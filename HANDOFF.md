# Handoff: `lake shake` non-idempotency bug

## What we're investigating

In `../../mathlib4` on branch
`shake-fix-2026-04-28-2-run2`, three commits demonstrate that
`lake shake --add-public --keep-implied --keep-prefix --fix` is **not
idempotent** when re-run after a build:

| Commit | What | # changes |
|---|---|---|
| `77e795cb` | first `lake shake --fix` | 355 files (+389 / −297) |
| `4bb39b3`  | test-only fix in MathlibTest | 1 file |
| `8dcfa7a`  | second `lake shake --fix` | 22 files (44 lines) |

Every one of the 22 second-run changes is identical in shape: replace
`(public)? meta import Mathlib.Tactic.Attr.Register` with
`(public)? import Mathlib.Tactic.Attr.Register`. After commit `8dcfa7a`,
`explain3.txt` shows shake is idempotent.

The original explain files live in mathlib4:
- `explain.txt` — first shake run output (had `add #[meta import …]`)
- `explain2.txt` — second shake run output (has `remove #[meta import …]` + `add #[import …]`)
- `explain3.txt` — third run, idempotent

## Mechanism (what shake is doing)

`shake` reads the `extraModUse` records persisted in each `.olean`
(populated by `recordExtraModUseFromDecl` during compilation). Each entry
has `(module, isExported, isMeta)`. shake's `calcNeeds` adds these
directly to `deps`, and the `toAdd` loop emits an `import`/`meta import`
matching the kind found.

Recording site:
`~/.elan/toolchains/leanprover--lean4---v4.30.0-rc2/src/lean/Lean/ExtraModUses.lean:111-118`

```lean
public def recordExtraModUseFromDecl (declName : Name) (isMeta : Bool) : m Unit := do
  let env ← getEnv
  if let some mod := env.getModuleIdxFor? declName |>.bind (env.header.modules[·]?) then
    -- If the declaration itself is already `meta`, no need to mark the import.
    let isMeta := isMeta && !isMarkedMeta (← getEnv) declName  -- <-- THE LINE
    recordExtraModUseCore mod.module isMeta (hint := declName)
    ...
```

For an attribute use like `@[mfld_simps]` or a tactic like `fin_omega`
expanding to `simp only [fin_omega]`, the `declName` passed in is the
SimpExtension `ext` declared inside `Mathlib/Tactic/Attr/Register.lean`.
`register_simp_attr` (`~/.elan/.../Lean/Meta/Tactic/Simp/RegisterCommand.lean:26`)
expands to `public meta initialize ext`, so `ext` SHOULD be marked in
`metaExt`, making `isMarkedMeta env ext` return true and the recorded
`isMeta` should be **false** (i.e. shake records `priv`, suggests regular
`import`).

That's what happens in steady state (second shake, third shake).

For the **first** shake, the recordings stored in those 22 modules' oleans
had `isMeta = true` (i.e. `metaPriv`/`metaPub`). That implies
`isMarkedMeta env ext` returned **false** at the time those oleans were
built.

## Olean timestamps that point at a rebuild between runs

```
.lake/build/lib/lean/Mathlib/Tactic/Attr/Register.olean       21:45  <-- between shakes
.lake/build/lib/lean/Mathlib/Init.olean                       21:45
.lake/build/lib/lean/Mathlib/Algebra/Group/Basic.olean        21:45
.lake/build/lib/lean/Mathlib/Algebra/Group/Fin/Basic.olean    23:42  <-- after second shake
.lake/build/lib/lean/Mathlib/Data/Bundle.olean                23:42
.lake/build/lib/lean/Mathlib/Data/Fin/Basic.olean             23:42
```
Commits: 77e795cb at 20:20, 8dcfa7a at 22:03.

So between the two shake runs `Tactic/Attr/Register.olean` (and others)
was rebuilt/refetched at 21:45. The 22 affected files were rebuilt later
(after the second shake commit).

## Hypothesis

Either:
1. **Stale-cache scenario.** The affected files' oleans were built
   against an `Attr/Register.olean` whose `metaExt` did not yet tag the
   `ext` decls (older toolchain bytecode, async timing, `lake exe cache get`
   pulling pre-`meta-initialize`-era artifacts, etc.). Hence
   `isMarkedMeta = false`, recording = `metaPriv`. After
   `Attr/Register.olean` was rebuilt and downstream files rebuilt against
   it, `isMarkedMeta = true`, recording = `priv`.

2. **`metaExt` not always visible cross-module.** `metaExt` is a
   `TagDeclarationExtension` with `asyncMode := .async .mainEnv`. The
   cross-module read goes through
   `getModuleEntries` → `env.base.private.extensions`
   (`~/.elan/.../Lean/Environment.lean:1645`). If a regular (non-meta,
   non-`importAll`) transitive import path doesn't surface those entries
   into `env.base.private.extensions` for the consumer's compilation
   environment, `isMarkedMeta` returns false and the recording is
   `metaPriv` — even though the source has `public meta initialize ext`.

   That would create a bootstrap loop: shake observes the wrong
   recording, suggests `meta import`, the user adds it, rebuild now sees
   the meta info, recording flips to `priv`, shake undoes its previous
   suggestion. This matches the user's observation exactly.

I lean toward (2) but don't have a clean repro of (2) yet — see below.

There's also a TODO in shake itself acknowledging the meta-inference is
fragile: `~/.elan/.../Lake/CLI/Shake.lean:225-227`:
```
-- TODO: It would be better to base the entire `meta` inference on the IR only and consider module
-- references from any other context as compatible with both phases.
```

## Minimization status

Repo: `../shake-minimization-examples/shake-bug-meta-import-flip/`

Structure:
- `ShakeBug3/Attr.lean` — `public meta initialize ext` via
  `register_simp_attr foo_simps`
- `ShakeBug3/Helper.lean` — `public import ShakeBug3.Attr`,
  `def helperVal := 17`
- `ShakeBug3/User.lean` — `public import ShakeBug3.Helper`,
  `@[foo_simps] theorem userSimpThm : helperVal = 17 := rfl`

Running `lake env lean -Dtrace.extraModUses=true ShakeBug3/User.lean`
produces:

```
[extraModUses] recording private regular extra mod use ShakeBug3.Attr
   of ext._@.ShakeBug3.Attr.1049198246._hygCtx._hyg.3
```

i.e. **`priv`** — correct. So `lake shake --add-public --keep-implied
--keep-prefix --fix --explain` correctly suggests adding
`public import ShakeBug3.Attr` (no `meta`) on the first try, and the
project is idempotent. The bug **does not reproduce** in this clean
setup.

## What I tried that did NOT reproduce the flip

1. Adding `register_label_attr foo_label` (since `register_label_attr`
   does NOT expand to `meta initialize ext` — see
   `~/.elan/.../Lean/LabelAttribute.lean:84-91`) and using `@[foo_label]`
   in User. Still recorded `priv`. (Possibly the surrounding
   `public meta section` propagates `meta` to the inner `initialize`?
   Worth checking.)
2. Putting `register_simp_attr` in plain `public section` instead of
   `public meta section`. The macro hardcodes `public meta initialize`,
   so the section doesn't matter.
3. Manually-defined `public initialize ext : SimpExtension ← ...` (no
   `meta`). Compiles, but the attribute isn't visible to consumers, so
   `@[foo_simps]` errors out — can't test the recording path.
4. Making the chain `User → Helper → Attr` regular `import` (non-public).
   Breaks attribute visibility.
5. **(Run 2026-04-29)** Replicating the `fin_omega` pattern more
   precisely: extra `Macro.lean` defining `macro "foo_macro" : tactic =>
   `(tactic| simp only [foo_simps])`, separate `Lemma.lean` providing a
   `@[foo_simps]`-tagged lemma, `Helper` re-exports both, `User` only
   calls `foo_macro`. Variants tried:
   - `Helper`: `public import Macro` and `public import Lemma`,
     `Macro`: `public import Attr`. → User recorded `priv`.
   - Same but `Macro` does `public meta import Attr`. → User recorded
     `priv`.
   In both cases `isMarkedMeta env ext` returns true at User compile
   time. Still no flip.
6. Tried writing a manually-inlined macro expansion in `Attr.lean` with
   `public initialize` (no `meta`). The error is
   `Unknown attribute [foo_simps]` in `User`, confirming HANDOFF #3.
   Restored.

The current minimization (`User → Helper → Attr`, `User` uses
`@[foo_simps]`) is the cleanest reproduction setup that compiles, but
the **bug does not reproduce on a clean rebuild** with toolchain
`v4.30.0-rc2`.

## Next things to try

**Highest leverage**: simulate the stale-olean scenario by hand.

```bash
cd shake-minimization-examples/shake-bug-meta-import-flip
# 1. Clean build, confirm `priv` recording
rm -rf .lake/build && lake build
lake env lean -Dtrace.extraModUses=true ShakeBug3/User.lean
# 2. Damage Attr.olean's metaExt: temporarily remove `meta` from `meta initialize`
#    (e.g. by manually inlining what the macro expands to, but with `public initialize` instead of
#    `public meta initialize`), rebuild Attr ONLY, then rebuild Helper and User.
#    User.olean should now record `metaPriv`.
# 3. Restore Attr.lean's `meta`, rebuild Attr ONLY (do NOT rebuild User).
# 4. Now User.olean still has `metaPriv` recording, but Attr.olean's metaExt
#    DOES tag `ext`. Run `lake shake --add-public --keep-implied
#    --keep-prefix --fix --explain` — expect it to suggest `meta import`.
# 5. Apply, rebuild User. Recording flips to `priv`. Run shake again —
#    expect it to remove the meta import and add a regular import.
```

If that produces the flip-flop, we have a deterministic repro.

**Alternative**: dump the `getExtraModUses` for one of the 22 mathlib
files **before** the user rebuilds at 21:45. The mathlib branch still
has those .olean files at this writing — but now it's been rebuilt at
23:42, so the original metaPriv state is gone. Without a fresh capture
that's lost, but checking the second-run state (currently on disk as of
23:42) and comparing entries should help.

A small inspector tool lives at
`shake-minimization-examples/shake-bug-meta-import-flip/PrintExtraUses.lean`.
**Fixed for 4.30.0-rc2** (uses `imports : Array Import` directly, no
`isModule` parameter; `loadExts := false` since it only needs to read
extensions, not run initializers). Usage:

```bash
# In the minimization repo:
cd shake-minimization-examples/shake-bug-meta-import-flip
lake build
lake env lean --run PrintExtraUses.lean ShakeBug3.User

# Or, against mathlib's olean tree:
LEAN_PATH=/path/to/mathlib4/.lake/build/lib/lean:\
/path/to/mathlib4/.lake/packages/aesop/.lake/build/lib/lean:\
/path/to/mathlib4/.lake/packages/batteries/.lake/build/lib/lean:\
/path/to/mathlib4/.lake/packages/Cli/.lake/build/lib/lean:\
/path/to/mathlib4/.lake/packages/proofwidgets/.lake/build/lib/lean:\
/path/to/mathlib4/.lake/packages/importGraph/.lake/build/lib/lean:\
/path/to/mathlib4/.lake/packages/LeanSearchClient/.lake/build/lib/lean:\
/path/to/mathlib4/.lake/packages/plausible/.lake/build/lib/lean:\
/path/to/mathlib4/.lake/packages/Qq/.lake/build/lib/lean:\
/path/to/shake-bug-meta-import-flip/.lake/build/lib/lean \
  lean --run PrintExtraUses.lean Mathlib.Algebra.Group.Fin.Basic
```

I ran this against `Mathlib.Algebra.Group.Fin.Basic` (one of the 22
flipped files) on the **current** mathlib state (post-`8dcfa7a`):
every recording involving `Mathlib.Tactic.Attr.Register` is
`private regular` — confirming idempotency matches `explain3.txt`.

## Key code references (toolchain v4.30.0-rc2)

- shake CLI: `~/.elan/toolchains/leanprover--lean4---v4.30.0-rc2/src/lean/lake/Lake/CLI/Shake.lean`
  - `calcNeeds`: line 247 — reads `getExtraModUses env i`
  - `visitModule.toAdd`: line 494 — emits import per kind
  - meta-inference TODO: line 225
- recording site: `~/.elan/.../Lean/ExtraModUses.lean:111-118`
- `isMarkedMeta`: `~/.elan/.../Lean/Compiler/MetaAttr.lean:26`
  - reads `metaExt` (line 16, `TagDeclarationExtension`, `asyncMode := .async .mainEnv`)
- `register_simp_attr` macro: `~/.elan/.../Lean/Meta/Tactic/Simp/RegisterCommand.lean:16-31`
  - expands to `public meta initialize ext : SimpExtension ← registerSimpAttr ...`
- `register_label_attr` macro: `~/.elan/.../Lean/LabelAttribute.lean:84-91`
  - expands to plain `initialize ext` (NOT `meta initialize`); the file
    `Mathlib/Tactic/Attr/Register.lean` even has a TODO comment
    "`registerLabelAttr` should be marked `meta`" on its `meta import`
    line.
- attribute application records use: `~/.elan/.../Lean/Elab/Attributes.lean:64-66`
- simp-set-name resolution records use: `~/.elan/.../Lean/Meta/Tactic/Simp/SimpTheorems.lean:684`
- `getModuleEntries`: `~/.elan/.../Lean/Environment.lean:1645-1651`
  - reads `env.base.private.extensions` for `level := .exported` (the default)

## Files in the working directory

- `../../mathlib4/explain.txt` — first shake's `--explain` output (486 changes)
- `../../mathlib4/explain2.txt` — second shake's output (44 lines = 22 changes, all the meta→non-meta flip)
- `../../mathlib4/explain3.txt` — third run, 0 changes (idempotent)
- `../../mathlib4/shake-explain-2026-04-28.txt` — earlier run from before the first shake commit (480 changes)

## To pick this back up

1. Read this file.
2. Try the "Next things to try" stale-olean experiment to get a deterministic repro.
3. Once repro'd, file an issue on `leanprover/lean4` referencing:
   - `Lake/CLI/Shake.lean` (the shake tool, lake/CLI)
   - `Lean/ExtraModUses.lean:115` (the `isMarkedMeta` check that's the proximate cause)
   - this directory (the minimization)

The user will be drafting the actual issue from this material.

## Status as of 2026-04-29

- `PrintExtraUses.lean` inspector is now working — used to verify the
  current mathlib state.
- Current mathlib oleans for `Mathlib.Algebra.Group.Fin.Basic` (sample of
  the 22 affected files) record `private regular` for
  `Mathlib.Tactic.Attr.Register`, matching the idempotent `explain3.txt`
  state.
- Several additional minimization variants attempted (see "What I tried
  that did NOT reproduce the flip" #5 and #6) — none triggered the flip.
- **Still no deterministic repro.** The bug appears to require either
  (a) a stale `Attr.Register.olean` (built in a state where `metaExt`
  did not tag `ext`), or (b) some specific cross-module visibility
  failure mode we have not yet pinpointed.
- The user's commits `77e795cb` and `8dcfa7a` remain the only known
  evidence of the flip. The intermediate olean rebuild at 21:45 (between
  the two shakes) for `Attr/Register.olean` etc. is suggestive of (a) —
  perhaps the `lake exe cache get` fetch pulled artifacts older than the
  current `metaExt` recording path.

### Suggested follow-ups

- Inspect mathlib's CI cache: do oleans in the cache include `metaExt`
  entries for `ext` decls in `Attr.Register`? If not, the flip-flop will
  recur for any user that runs `lake exe cache get` followed by
  `lake shake --fix`.
- Even without a deterministic repro, the proximate cause is clearly
  the `isMarkedMeta` check at `Lean/ExtraModUses.lean:115`. Filing an
  issue noting that shake's `meta` inference is non-idempotent across
  rebuilds (citing this minimization repo + the `explain*.txt` files in
  `mathlib4`) is reasonable now.
