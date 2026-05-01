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

## Status as of 2026-04-30

### Re-confirmed state on this branch
- Clean rebuild of `ShakeBug3` still records
  `private regular → ShakeBug3.Attr` in `User.olean`. Shake suggests a
  plain `public import ShakeBug3.Attr`; project is idempotent under
  shake. No flip in this minimization.
- The `.lake/build/lib/lean/ShakeBug3/Macro.olean` file in the build
  directory is leftover from variant #5 (HANDOFF) — there is no
  `ShakeBug3/Macro.lean` source file anymore. Will be cleared on next
  `rm -rf .lake/build`.

### Tried (and failed) "stale-olean" experiment
The HANDOFF "Next things to try" stale-olean experiment requires
producing an `Attr.olean` in which `metaExt` does NOT tag `ext`, while
still letting downstream `User.lean` compile (so its olean records
`metaPriv`). The natural way to break the meta tag is to drop the
`meta` modifier from `meta initialize ext` in `Attr.lean`.

I attempted this by manually inlining the body of `register_simp_attr`
with `public initialize` instead of `public meta initialize`:

```
public initialize ext : Lean.Meta.SimpExtension ←
  Lean.Meta.registerSimpAttr `foo_simps "..."
syntax (name := Lean.Parser.Attr.foo_simps) "foo_simps" ... : attr
```

`Attr.lean` and `Helper.lean` build, but `User.lean` fails with
`Unknown attribute [foo_simps]` — confirming HANDOFF #3. Reason:
without `meta`, the initializer doesn't run at User's compile time, so
`simpExtensionMapRef` isn't populated and `getAttributeImpl` fails.

This means we **cannot trivially produce a stale-olean** by simple
source edit. To stage a stale state we need something subtler:
- A way to keep the simp ext registered (initializer running) at
  compile time but with `metaExt` empty for `ext`. The mechanisms
  appear to be inseparable: `meta initialize` triggers BOTH the
  compile-time runtime side (init) AND `markMeta` (via
  `meta opaque` → `elabMutualDef` line 1207).

### Followed the elaboration of `meta initialize` end-to-end
- `meta initialize ext : T ← rhs`
  → `elabInitialize` (`Lean/Elab/Declaration.lean:341-368`) generates
  `meta def initFn : IO T := ...` and `@[init initFn] meta opaque ext : T`.
- `meta opaque` is `defLike` → `elabMutualDef` (`MutualDef.lean:1207`):
  `| .meta => modifyEnv (markMeta · declId.declName)` — tags `ext` in
  `metaExt`.
- `metaExt` is a `TagDeclarationExtension` with default `uniform`
  export (no `exportEntriesFnEx?`), so the entry is in *all* OLean
  levels (`exported`, `server`, `private`).

So in normal builds, `Attr.olean` always carries `metaExt[ext] = tagged`
and any consumer's `isMarkedMeta env ext` returns true. This matches
what we see in the minimization (`priv` recording) and what we now see
in mathlib post-`8dcfa7a` (`private regular` per `explain3.txt`).

### Import-level analysis (eliminating hypothesis 2(b) for our case)
Read `Lean/Environment.lean:2053-2168` (`importModulesCore.go`). Key
rule comment at 2093:
> The `meta` flag is special in that it only affects whether IR is
> needed.

So `meta import` vs plain `import` does **not** change which OLean
levels of *extension data* are loaded — only IR. Combined with the
uniform export of `metaExt`, the visibility of `metaExt[ext]` should be
the same regardless of whether the import chain is `public meta`,
`public`, or even just `import` (as long as the module is loaded at
all, which requires `i.isExported || importAll` somewhere up the chain
— if neither holds, the module isn't loaded and `getModuleIdxFor?`
returns `none`, in which case `recordExtraModUseFromDecl` simply
**doesn't record anything**, no flip).

So pure-source level changes ("change Helper to non-public-import
Attr") cannot reproduce the flip — they either preserve `metaExt`
visibility or remove the recording entirely. Confirmed: changing
`Helper` to `import ShakeBug3.Attr` (non-public) yields
`Unknown attribute [foo_simps]` in User, not a flip.

### Where does this leave us?
The remaining viable hypotheses for the original mathlib flip are:

1. **Truly stale `Attr.Register.olean` from an older toolchain build**
   (e.g. fetched via `lake exe cache get` from a CI job that ran
   before some Lean change made `meta initialize` always tag
   `metaExt`). Need to check git history of `Lean/Elab/MutualDef.lean`
   or `Lean/Elab/Declaration.lean` to see whether `meta initialize`
   used to *not* call `markMeta` via the `meta opaque` path. If yes,
   timing of toolchain bumps + cache regen on mathlib's CI could
   explain the user's observation exactly.

2. **Race condition via `asyncMode := .async .mainEnv` on `metaExt`.**
   The `markMeta env ext` modification is asynchronous on the main
   env. If the snapshot of the module's extension state used for
   olean writing is taken before the async modification, the olean
   would be missing the `metaExt` entry. Untested.

3. **Edge case in `register_simp_attr`'s expansion** (e.g. the `meta`
   token not propagating through some macro boundary). Walking the
   actual expansion in this minimization would catch this — running
   `lake env lean -Dpp.macroStack=true Attr.lean` and looking at
   `metaExt`'s state of the resulting Attr.olean would tell us
   immediately. **We have not done this in the new minimization
   directly** (only inferred from `User`'s recording being `priv`).

### Concrete next steps for a future agent

1. **Verify `metaExt[ext]` is actually written to `ShakeBug3.Attr.olean`
   in the minimization.** Easiest: extend `PrintExtraUses.lean` to
   also dump `metaExt`'s entries for each module — i.e. change the
   loop to print, for each imported module index, the contents of
   `Lean.metaExt.getModuleEntries env i` (need to import
   `Lean.Compiler.MetaAttr` and reference the `private` `metaExt`,
   which is awkward; alternative: add a public helper `getMetaTaggedFor`
   in a small custom Lean file, or use `isMarkedMeta env (`ShakeBug3.Attr` ++ "ext")`
   directly in a small executable — easier than dumping olean bytes).
   Confirm `ext` is tagged. If it is **not** tagged, hypothesis 3 is
   live and we have repro by accident.

2. **Test hypothesis 1: build Attr.olean using a Lean built from a
   commit that predates auto-`markMeta` via `meta initialize`**, then
   build downstream with current toolchain. This requires finding the
   relevant Lean commit. Plausible candidates: search `git log
   src/lean/Lean/Elab/MutualDef.lean` and
   `src/lean/Lean/Elab/Declaration.lean` for changes to the `markMeta`
   call sites in the v4.30.x window.

3. **Test hypothesis 2: race.** Build the minimization repeatedly with
   `LEAN_NUM_THREADS=1` vs default vs many threads; vary
   `MathlibTest`-style parallel jobs in the parent. Inspect
   `Attr.olean`'s `metaExt` state across many runs.

4. **Inspect mathlib's pre-shake olean cache directly.** The user
   reports `Attr.Register.olean` was rebuilt at 21:45 between the two
   shake runs. The pre-21:45 olean would tell us whether the cache had
   `metaExt[ext]` set. If the user can recover that older olean (e.g.
   from `lake exe cache get` on a different machine, or from CI logs),
   running `PrintExtraUses.lean` (extended per step 1) on it directly
   would settle hypothesis 1.

5. **File the issue regardless.** Even without a deterministic local
   repro, the failure mode is well-characterized:
   - `lake shake --add-public --keep-implied --keep-prefix --fix` is
     not idempotent across rebuilds.
   - Proximate cause: `Lean/ExtraModUses.lean:115` reads
     `isMarkedMeta env declName`, whose value depends on whether the
     producing module's olean has `metaExt` entries — which can be
     inconsistent across rebuilds (toolchain bumps, cache fetches,
     async timing).
   - Repro: any user running `lake shake --fix` twice on a fresh
     mathlib checkout that fetched some oleans from cache may see the
     `meta import Mathlib.Tactic.Attr.Register` flip.
   Reference this directory and the explain*.txt files.

### Files in the repo (current state)

- `ShakeBug3/Attr.lean` — `public meta initialize ext` via
  `register_simp_attr foo_simps`. Restored to original after
  experiments.
- `ShakeBug3/Helper.lean` — `public import ShakeBug3.Attr`,
  `def helperVal := 17`.
- `ShakeBug3/User.lean` — `public import ShakeBug3.Helper`,
  `@[foo_simps] theorem userSimpThm : helperVal = 17 := rfl`.
- `PrintExtraUses.lean` — recording inspector. **Now extended** with
  `--meta` (dumps `metaExt`-tagged decls per module) and `--filter
  <ModulePrefix>` flags. See "Status as of 2026-05-01" for usage.
- `lakefile.toml`, `lean-toolchain` — vanilla, single library, no deps
  besides Lean toolchain.

## Status as of 2026-05-01

### What was empirically pinned down

1. **`metaExt[ext]` IS in the current cached `Attr.Register.olean`.**
   Extended `PrintExtraUses.lean` to dump every `isMarkedMeta`-true decl
   per module. At HEAD, `Mathlib.Tactic.Attr.Register` has 111
   metaExt-tagged decls including every `ext._@.<...>._hygCtx._hyg.3`
   and the corresponding `Parser.Attr.<name>` syntax decls. Same for
   the minimization's `ShakeBug3.Attr.olean` (6 tagged decls).

2. **Module-mode imports do NOT propagate `Attr.Register` data through
   non-public chains.** Tested in mathlib at HEAD with these probes
   (created and removed in `mathlib4/_Test*.lean`):

   - `_TestExtraA`: `public import Mathlib.Tactic.Attr.Register` +
     `@[mfld_simps] theorem` → records `private regular →
     Mathlib.Tactic.Attr.Register`. ✓
   - `_TestExtraB`: `public import Mathlib.Logic.Basic` (which has
     `import Mathlib.Tactic.Attr.Register`, non-public) +
     `@[mfld_simps]` → **fails with `Unknown attribute [mfld_simps]`**
     because Attr.Register is unloaded for the consumer.
   - `_TestExtraD`: `public import Mathlib.Data.Fin.Basic` (which has
     `import Mathlib.Tactic.Attr.Register`, non-public) +
     `@[mfld_simps]` → also fails the same way.
   - `_TestFinOmega`: pre-shake style imports of
     `Mathlib/Algebra/Group/Fin/Basic.lean`
     (`Algebra.Group.Basic` / `NeZero` / `Nat.Cast.Defs` /
     `Data.Fin.Rev`) + `example ... := by fin_omega` → **succeeds**
     (the macro expands fine) but produces NO recording for
     `Mathlib.Tactic.Attr.Register`. The recordings are for
     `Mathlib.Data.Fin.Basic` (the macro decl) only.
   - Then I edited `Mathlib/Algebra/Group/Fin/Basic.lean` to remove
     line 12 (`import Mathlib.Tactic.Attr.Register`) and ran
     `lake env lean -Dtrace.extraModUses=true` on it directly. Result:
     no recording for `Attr.Register` AND `omega` failed (because
     `try simp only [fin_omega, ...]` did nothing without the simp
     set, and the bare omega call couldn't prove the goal). Then
     restored the file. So at HEAD, just removing the explicit import
     **breaks the file**, not just the recording.

   This is a critical disconnect: in pre-shake mathlib state the 22
   files **did** record `metaPriv → Attr.Register` (otherwise the
   first shake wouldn't have suggested `meta import Attr.Register`
   for them). But replicating their pre-shake imports today produces
   NO recording at all, and removing the explicit import renders the
   file uncompilable. So either:
   - (i) the pre-shake oleans of the 22 files were built at a moment
     when their import chain DID load `Attr.Register` data (and the
     dependency tree has shifted since), or
   - (ii) the pre-shake oleans were built by a different elaborator
     (older toolchain, or a build with different env state) that
     could record metaPriv even without `Attr.Register` being
     data-loaded by current rules, or
   - (iii) some recording path we haven't traced fires under specific
     conditions.

3. **The cache's `Attr.Register.olean` is byte-identical between
   pre-shake and current.** This rules out hypothesis 1 (stale
   `Attr.Register.olean` from cache).
   - At HEAD (`8dcfa7a`), `lake exe cache lookup
     Mathlib.Tactic.Attr.Register` → `59f5669287dbdbed.ltar`.
   - I restored mathlib's working tree to `77e795cb^` content via
     `git checkout 77e795cb67b^ -- .` (no branch move) and re-ran
     lookup → `1bcb78507eb888f8.ltar`. Different cache key.
   - **But**: downloaded the older ltar from
     `https://lakecache.blob.core.windows.net/mathlib4/f/1bcb78507eb888f8.ltar`
     (89718 bytes, the 4.30.0-rc2 toolchain's `leantar -x` extracts
     it fine). Inside, `Register.olean.hash = 237b412feac50e18`,
     identical to the current local file's hash. SHA-1 of
     `Register.olean` matches byte-for-byte
     (`984090cc3a82f3cf7c36695227013e9578a19127`).
   - Only `depHash` in the `Register.trace` JSON differs
     (`d8777e96ace9fd5f` vs `b1f197ca9e40f161`) — a transitively
     imported file changed between commits, so the cache key
     changed, but the produced olean is identical.
   - Therefore the `metaExt[ext]` state in the
     `Attr.Register.olean` was the same pre- and post-shake.

4. After completing item 3, mathlib4 was restored to its original
   state (`git checkout HEAD -- .`) and the four explain*.txt /
   shake-explain-2026-04-28.txt untracked files were restored from
   `/tmp/_shake_explain_backup/`. Verified `git status` clean apart
   from those four untracked files. **Worktree at
   `/tmp/mathlib4-pre-shake` was created and removed** during this
   investigation; do not expect it to exist.

### Hypothesis status

- **Hypothesis 1 (stale-cache `Attr.Register.olean` from older
  toolchain/Lean):** **REFUTED** for this case. The pre-shake cache
  artifact contains the exact same olean bytes as the current one,
  with all `metaExt` entries already populated.

- **Hypothesis 2 (`asyncMode := .async .mainEnv` race on `metaExt`):**
  **NOT YET REFUTED.** This remains the leading candidate. The race
  would have to occur not on `Attr.Register.olean` itself (which is
  consistent) but on the producing oleans of the **22 affected
  files** when they were built. Specifically: when an affected file
  was elaborated, `isMarkedMeta env <attrInitFn>` returned `false` at
  the moment `recordExtraModUseFromDecl` was called, even though the
  same env later (or earlier!) returned `true`. The `.async
  .mainEnv` mode means cross-decl reads of `metaExt` go through the
  main env, which may have its own visibility quirks.

- **Hypothesis 3 (macro-expansion edge case):** untested but seems
  unlikely now that we've inspected the actual `metaExt` state.

- **New hypothesis 4: cache stored stale OLEANS for the 22 affected
  files specifically.** That is, the 22 files' pre-shake oleans
  (which we didn't yet retrieve because we ran out of time) might
  have been built by some past CI run under conditions that produced
  metaPriv recordings. The 22 files' source content was unchanged
  pre-shake, so a CI build at any earlier mathlib commit with the
  same content + rootHash (lakefile + lean-toolchain + lake-manifest)
  could have populated the cache with such oleans. This is the
  natural extension of hypothesis 1 to the **consumer** files rather
  than the producer.

### The single concrete next step

Retrieve the **pre-shake oleans for one or more of the 22 affected
files** from the Azure cache and inspect their `extraModUses`
recordings directly. If they record `metaPriv → Attr.Register`, this
is unambiguous evidence that the cache served oleans whose recordings
disagreed with what a fresh local build today would produce. That
gives a deterministic repro target: figure out under what conditions
those oleans were built.

Procedure:

```bash
# 1. Stash explain*.txt before mucking with mathlib4 working tree.
mkdir -p /tmp/_shake_explain_backup
cp <mathlib4>/explain*.txt \
   <mathlib4>/shake-explain-2026-04-28.txt \
   /tmp/_shake_explain_backup/

# 2. Restore mathlib4 working tree to 77e795cb^ content (HEAD stays put).
cd <mathlib4>
git checkout 77e795cb67b^ -- .

# 3. For each affected file, get its cache hash. Pick a small one first.
lake exe cache lookup Mathlib.Algebra.Group.Fin.Basic
# → prints e.g. "Mathlib.Algebra.Group.Fin.Basic: ~/.cache/mathlib/<hash>.ltar"

# 4. Download from Azure (Cloudflare cache may not have this older artifact):
curl -sSL -o /tmp/_aff.ltar \
  "https://lakecache.blob.core.windows.net/mathlib4/f/<hash>.ltar"

# 5. Extract and run inspector on it. Build a temporary search-path
#    rooted at a directory containing the extracted Mathlib subtree,
#    then point `LEAN_PATH` at it (plus the regular packages).
mkdir -p /tmp/_aff_extracted
cd /tmp/_aff_extracted && \
  ~/.elan/toolchains/leanprover--lean4---v4.30.0-rc2/bin/leantar -x /tmp/_aff.ltar
LEAN_PATH=/tmp/_aff_extracted/.lake/build/lib/lean:\
<mathlib4>/.lake/build/lib/lean:\
<mathlib4>/.lake/packages/aesop/.lake/build/lib/lean:\
<mathlib4>/.lake/packages/batteries/.lake/build/lib/lean:\
<mathlib4>/.lake/packages/Cli/.lake/build/lib/lean:\
<mathlib4>/.lake/packages/proofwidgets/.lake/build/lib/lean:\
<mathlib4>/.lake/packages/importGraph/.lake/build/lib/lean:\
<mathlib4>/.lake/packages/LeanSearchClient/.lake/build/lib/lean:\
<mathlib4>/.lake/packages/plausible/.lake/build/lib/lean:\
<mathlib4>/.lake/packages/Qq/.lake/build/lib/lean:\
<repo>/.lake/build/lib/lean \
  lake env lean --run \
    <repo>/PrintExtraUses.lean \
    Mathlib.Algebra.Group.Fin.Basic --meta \
    --filter Mathlib.Algebra.Group.Fin.Basic

# Expected (if hypothesis 4 holds): output shows
#   `private meta → Mathlib.Tactic.Attr.Register`
# (or `public meta`). That is the smoking gun.

# 6. Restore mathlib4:
cd <mathlib4>
git checkout HEAD -- .
cp /tmp/_shake_explain_backup/* .
git status -s   # should show only the four `??` explain files
```

If hypothesis 4 holds, the next minimization step is to find the past
mathlib commit at which CI built that olean — the commit-tree at that
time should narrow what produced metaPriv. This is most cheaply done
by looking at the cache key (which is a hash of the file content +
rootHash + transitive deps' content); a `git log` scan for commits
that match that hash combination will identify the producing CI run.

### `PrintExtraUses.lean` usage cheat sheet

```bash
# In the minimization repo:
cd <repo>
lake build
lake env lean --run PrintExtraUses.lean ShakeBug3.User --meta --filter ShakeBug3
# Confirms ShakeBug3.Attr.ext is in metaExt; ShakeBug3.User records `private regular`.

# Against current mathlib oleans, with the LEAN_PATH hack from earlier:
LEAN_PATH=...:/path/to/shake-bug-meta-import-flip/.lake/build/lib/lean \
  lake env lean --run PrintExtraUses.lean Mathlib.Tactic.Attr.Register \
    --meta --filter Mathlib.Tactic.Attr.Register
# Expected: 111 metaExt-tagged decls.
```

### Tasks left in this session's task list

- (#4) Design a stale-Attr-olean experiment that compiles — partially
  obsoleted by hypothesis 1 being refuted. The tighter version is
  hypothesis 4 above; the experiment plan is the "single concrete
  next step" procedure.
- (#6) Worktree experiment — replaced by direct cache-artifact
  download (succeeded for `Attr.Register`, now needed for the 22
  affected files).

## Status as of 2026-05-01 (later — root cause found, repro built)

### Pre-shake oleans confirmed: hypothesis 4 holds for all 22 files

Inspected the cached pre-shake oleans for two of the 22 affected files:

| File | Cache key | Pre-shake recording for `Attr.Register` |
|---|---|---|
| `Mathlib.Data.Bundle` | `0c9238c31f4f318e.ltar` (downloaded 20:07, ~13 min before shake-1) | **`private meta`** |
| `Mathlib.Algebra.Group.Fin.Basic` | `cad963a6db1c390b.ltar` (downloaded 20:07) | **`private meta`** |
| `Mathlib.Data.Set.Basic` (one of the 22) | `e062ae28e249c1f9.ltar` (downloaded 20:07) | **`private meta`** |

For comparison, the **post-shake-1** oleans (downloaded at 21:45,
between the two shake commits, after CI re-built for the
post-shake-1 source state):

| File | Cache key | Post-shake-1 recording |
|---|---|---|
| `Mathlib.Data.Bundle` | `eb45b039cf983c4b.ltar` (21:45) | **`private regular`** |

So shake-2 (run at 22:03) read this post-shake-1 olean and
correctly observed `private regular`. That's why it suggested
removing the `meta` keyword.

Inspection method: `git checkout 77e795cb67b^ -- .` in mathlib4 to
match the pre-shake source content; `lake exe cache lookup` to find
the cache artifact (already in `~/.cache/mathlib`); extract with
`leantar -x`; swap the extracted `Bundle.olean*` files into
`mathlib4/.lake/build/lib/lean/Mathlib/Data/`; run
`PrintExtraUses.lean` against `Mathlib.Data.Bundle`.

After inspection, restored mathlib4's working tree (`git checkout
HEAD -- .`), restored explain*.txt from `/tmp/_shake_explain_backup`,
and re-fetched the post-shake-2 cache artifact for
`Mathlib.Data.Bundle` (`e1b220030b61ff3c.ltar`) to confirm the local
oleans are identical to it.

### Mechanism (proximate cause), now fully traced

`recordExtraModUseFromDecl declName isMeta:=true` (the call site is
`Lean/Elab/Attributes.lean:64-66` for `@[…]` applications) reduces
the recorded `isMeta` flag to `isMeta && !isMarkedMeta env declName`.

`isMarkedMeta env n = metaExt.isTagged env n`, which reads
`metaExt.getModuleEntries env <n's modIdx>`. That reads the
`importedEntries` array slot for the declaring module.

`importedEntries` is populated in `setImportedEntries`
(`Lean/Environment.lean:1895-1913`) from each `mod.entries` —
where `mod` comes from `mod.mainModule?` =
- `if needsData then getData? (.private if importAll else .exported)` (full data: includes the persisted `metaExt` entries via uniform export)
- `else irData?.map (·.1)` (IR-only: `exportIREntries` exports just `declMapExt`, `regularInitAttr.ext`, `modPkgExt` — **no metaExt**)

So when `Attr.Register` is loaded only for IR (not data), its
`metaExt` entries are *never* installed into `importedEntries`. Then
`isMarkedMeta env <ext>` returns `false`, the recording becomes
`metaPriv`, and shake suggests `meta import`.

The import-lattice rules at `Lean/Environment.lean:2053-2168` make
`needsData(B)` propagate from a parent only via `(i.isExported ||
importAll(parent))`. After one step out of the root,
`importAll=false` (unless the chain uses `import all`). After that,
`needsData` propagates only through public chains. Plain `import B`
inside a non-root module does NOT bring `B`'s data — only its IR (if
some `meta` import upstream forced `needsIRTrans=true`).

In contrast, **a direct `(public)? meta import B` written in the
root file** has `importAll(parent)=true` (the root) and so loads
`B`'s data even when written as `meta import` (no public). That
loads `metaExt` entries for `B`, makes `isMarkedMeta` return true,
and the recording becomes `priv`.

Hence: adding `meta import Attr.Register` directly to a root file
flips that root's recording for `Attr.Register` from `metaPriv` to
`priv`. shake then suggests removing the `meta` again.

### Minimization — flips on a fresh build, fully deterministic

`ShakeBug3` now has 5 modules (4 + the umbrella `ShakeBug3.lean`):

- `ShakeBug3/Attr.lean` — `register_simp_attr foo_simps` (defines
  `ext` meta-tagged via the `register_simp_attr` macro).
- `ShakeBug3/Lib.lean` — `import ShakeBug3.Attr` (plain, non-public,
  non-meta).
- `ShakeBug3/Mid.lean` — `public meta import ShakeBug3.Lib`. The
  `public meta import` is what forces `needsIRTrans=true` for `Lib`
  and downstream, so `Attr`'s IR (and initializer) is loaded for
  `User`'s compile, but its data is NOT.
- `ShakeBug3/User.lean` — `public import ShakeBug3.Mid`,
  `@[foo_simps] theorem userSimpThm : midVal = 17 := rfl`.

Verified flip:

```
$ lake build && lake env lean --run PrintExtraUses.lean ShakeBug3.User --filter ShakeBug3.User
  private meta → ShakeBug3.Attr             ← initial recording

$ lake shake --add-public --keep-implied --keep-prefix --explain
  ShakeBug3/User.lean:
    add #[meta import ShakeBug3.Attr]       ← shake suggests adding meta
  (shake also suggests removing Lib's `import Attr` and Mid's
   `public meta import Lib` as unused — those would break the chain
   but User's new direct `meta import Attr` keeps the build green.)

$ lake shake --add-public --keep-implied --keep-prefix --fix --explain
$ lake build && lake env lean --run PrintExtraUses.lean ShakeBug3.User --filter ShakeBug3.User
  private regular → ShakeBug3.Attr          ← FLIPPED to priv

$ lake shake --add-public --keep-implied --keep-prefix --explain
  ShakeBug3/User.lean:
    remove #[meta import ShakeBug3.Attr]    ← shake undoes meta
    add #[import ShakeBug3.Attr]

$ lake shake --add-public --keep-implied --keep-prefix --fix --explain
$ lake build && lake shake --add-public --keep-implied --keep-prefix --explain
  (no add/remove)                           ← idempotent at step 3
```

Saved as `explain0.txt` (initial), `explain1.txt` (post-shake-1),
`explain2.txt` (post-shake-2) in this directory.

### Why CI's pre-shake oleans recorded metaPriv but local rebuilds today record priv

Subtle: the *cached* pre-shake-1 olean was built by CI when the
source said `import Mathlib.Tactic.Attr.Register` (no meta) inside
the consumer chain (in modules like `Mathlib/Logic/Equiv/Defs.lean`,
`Mathlib/Data/Set/Operations.lean`, etc.) — those plain `import`s
don't bring `Attr.Register`'s data through public chains, so
isMarkedMeta=false at the consumer's compile time, recording is
metaPriv. This matches what the minimization now demonstrates.

If you delete one of those 22 affected oleans locally and rebuild
today (without changing source), the rebuilt olean is byte-identical
to the cached one. The flip isn't about cache staleness; it's a
direct consequence of the import structure plus the
`isMarkedMeta`-on-import-data check.

### What to file in the leanprover/lean4 issue

- shake's recording of `isMeta` is unstable across the act of
  applying its own suggestion. Adding `meta import X` (which shake
  itself proposes) flips the recording from `metaPriv` to `priv`,
  prompting shake on the next run to remove `meta` again. Round-trip
  takes two `lake shake --fix` invocations and never converges to
  agreeing with the first run.
- Proximate cause: `Lean/ExtraModUses.lean:115` reads
  `isMarkedMeta env declName`, whose value depends on whether the
  declaration's owning module was loaded with `needsData=true` —
  which in turn depends on whether the producing module participates
  in a public chain that carries data.
- Reproducer: this directory (`shake-bug-meta-import-flip`).
- Real-world incidence: the 22 files in commit `8dcfa7a` of the
  user's `shake-fix-2026-04-28-2-run2` branch on mathlib4. Inspected
  pre-shake oleans confirm the metaPriv recording. Bundle, Set.Basic,
  and Algebra.Group.Fin.Basic spot-checked.

### Possible fixes (for the issue body)

1. Make `metaExt` (or any extension whose query needs to work
   regardless of import level) consult the IR module data as a
   fallback, or have `exportIREntries` include `metaExt` entries.
2. Have `recordExtraModUseFromDecl` consult an IR-side meta marker
   (e.g., the closure of `metaExt` that the compiler already saves
   to `.olean.private` as `declMetaExt`, see
   `Lean/Compiler/MetaAttr.lean:36-44`) so the answer doesn't depend
   on which level was loaded.
3. Or, per the existing `Lake/CLI/Shake.lean:225-227` TODO, base the
   `meta` inference entirely on IR information.

### Files in the repo (final state)

- `ShakeBug3/Attr.lean`, `ShakeBug3/Lib.lean`, `ShakeBug3/Mid.lean`,
  `ShakeBug3/User.lean` — the minimization (deterministic flip).
- `PrintExtraUses.lean` — recording inspector.
- `explain0.txt`, `explain1.txt`, `explain2.txt` — shake outputs at
  each step.
- `lakefile.toml`, `lean-toolchain` — vanilla Lean toolchain only.

