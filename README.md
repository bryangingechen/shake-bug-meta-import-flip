# `lake shake` non-idempotency: meta-import flip

A minimal, self-contained reproduction of a bug in
`lake shake --add-public --keep-implied --keep-prefix --fix` where two
consecutive `--fix` runs disagree: the first adds `meta import X`, the
second undoes the `meta` keyword.

Toolchain: `leanprover/lean4:v4.30.0-rc2`.

## TL;DR

shake reads `extraModUse` records persisted in `.olean`s; the `isMeta`
flag of each record is computed at compile time from
`!isMarkedMeta env declName`
([`Lean/ExtraModUses.lean:115`](https://github.com/leanprover/lean4/blob/v4.30.0-rc2/src/Lean/ExtraModUses.lean#L115)).

`isMarkedMeta` reads `metaExt`'s entries for the declaration's owning
module. Those entries are populated only when the module is loaded
with `needsData=true`. When the module is loaded only via IR — for
example, when reached only through a non-public `meta import` chain —
`isMarkedMeta` returns `false`, and shake records `metaPriv`.

shake then proposes adding `meta import X` to fix the (apparent)
unrecorded meta dependency. Adding it to the root file makes the
import direct, and at the root `importAll=true`, so the import now
loads `X`'s data. `metaExt` is populated for `X`, `isMarkedMeta`
returns `true`, and the recording flips to `priv`. On the next run,
shake removes the `meta` keyword again.

Two consecutive `--fix` runs disagree: shake-1 adds `meta import X`,
shake-2 removes the `meta` keyword. After shake-2 the import is plain
but still direct from the root, so loading the root's data also loads
`X`'s data (`importAll=true`); `metaExt` is populated, the recording
stays `priv`, and a third `--fix` is idempotent.

This minimization compresses the structure: `User` itself does
`public meta import LibMid`. In the original mathlib4 occurrence the
`meta` modifier lived deeper in the import graph — see
[MATHLIB-EVIDENCE.md](MATHLIB-EVIDENCE.md). The mechanism is the same.

## Reproduce

```bash
# 0. Build the minimization. User.olean records `private meta → ShakeBug3.Attr`.
lake build
lake env lean --run PrintExtraUses.lean ShakeBug3.User --filter ShakeBug3.User
#   --- extraModUses for ShakeBug3.User ---
#     private meta → ShakeBug3.Attr      ← the suspect recording
#     ...

# 1. shake suggests adding `meta import ShakeBug3.Attr` to User.
lake shake --add-public --keep-implied --keep-prefix --explain
#   ShakeBug3/User.lean:
#     remove #[public meta import ShakeBug3.LibMid]
#     add #[public import ShakeBug3.LibMid, meta import ShakeBug3.Attr]
#   (also suggests removing LibMid's now-redundant `import ShakeBug3.Attr`)

lake shake --add-public --keep-implied --keep-prefix --fix --explain
lake build

# 2. The recording has FLIPPED: now `private regular → ShakeBug3.Attr`.
lake env lean --run PrintExtraUses.lean ShakeBug3.User --filter ShakeBug3.User
#     private regular → ShakeBug3.Attr

# 3. shake now wants to UNDO the meta keyword it just added.
lake shake --add-public --keep-implied --keep-prefix --explain
#   ShakeBug3/User.lean:
#     remove #[meta import ShakeBug3.Attr]
#     add #[import ShakeBug3.Attr]

lake shake --add-public --keep-implied --keep-prefix --fix --explain
lake build

# 4. Idempotent now (no add/remove).
lake shake --add-public --keep-implied --keep-prefix --explain
```

Saved expected outputs: [`explain0.txt`](explain0.txt) (initial),
[`explain1.txt`](explain1.txt) (after first `--fix`),
[`explain2.txt`](explain2.txt) (after second `--fix`).

To reset between runs:

```bash
git checkout -- ShakeBug3/
rm -rf .lake/build
```

## Why this minimization triggers it

| Module | Source |
|---|---|
| `ShakeBug3/Attr.lean` | `register_simp_attr foo_simps` (the macro defines a meta-tagged `ext` via `public meta initialize`) |
| `ShakeBug3/LibMid.lean` | `import ShakeBug3.Attr` (plain — non-public, non-meta) |
| `ShakeBug3/User.lean` | `public meta import ShakeBug3.LibMid` + `@[foo_simps] theorem ...` |

The chain `User → LibMid → Attr` loads `Attr` for IR (so its
`initialize` runs and `foo_simps` is registered), but does NOT load
`Attr`'s data — because `User`'s `meta import LibMid` propagates
`needsIRTrans` through `LibMid`'s transitive imports, but `needsData`
does NOT propagate through the plain `import ShakeBug3.Attr` in
`LibMid`. So `metaExt`'s entries for `Attr.ext` are absent in User's
compile-time environment, and `isMarkedMeta env <Attr.ext>` returns
`false`. The recording is `metaPriv`.

After shake's "fix" adds a direct `meta import ShakeBug3.Attr` to
User (and demotes `User`'s import of `LibMid` from `meta` to plain),
the `Attr` import is now from the root. Per `importModulesCore`'s rules
([`Lean/Environment.lean:2120-2168`](https://github.com/leanprover/lean4/blob/v4.30.0-rc2/src/Lean/Environment.lean#L2120-L2168)),
the root has `importAll=true`, so the meta import loads `Attr`'s data,
`metaExt` is populated, `isMarkedMeta` returns `true`, and the
recording flips to `priv`.

## Where the IR-vs-data divergence comes from

`metaExt`
([`Lean/Compiler/MetaAttr.lean:16-19`](https://github.com/leanprover/lean4/blob/v4.30.0-rc2/src/Lean/Compiler/MetaAttr.lean#L16-L19))
is a `TagDeclarationExtension`. Its persisted entries are uniform
across all OLean levels (`exported`, `server`, `private`) — but they
are persisted only into `.olean*` files, NOT into the `.ir` file.

`exportIREntries`
([`Lean/Compiler/IR/CompilerM.lean:120-140`](https://github.com/leanprover/lean4/blob/v4.30.0-rc2/src/Lean/Compiler/IR/CompilerM.lean#L120-L140))
exports just three extensions to `.ir`: `declMapExt`,
`regularInitAttr.ext`, `modPkgExt`. **`metaExt` is not included.**

When a module is loaded with `needsData=false` and `needsIR=true`,
`mainModule?` returns the IR data (no `metaExt` entries). Then
`setImportedEntries` leaves `metaExt.importedEntries[modIdx]` empty,
and `isMarkedMeta` returns false for any decl in that module.

There is also a related TODO in shake itself acknowledging the
fragility of the meta inference at
[`Lake/CLI/Shake.lean:225-227`](https://github.com/leanprover/lean4/blob/v4.30.0-rc2/src/lake/Lake/CLI/Shake.lean#L225-L227):

> TODO: It would be better to base the entire `meta` inference on the
> IR only and consider module references from any other context as
> compatible with both phases.

## Mathlib4 evidence

The bug surfaced in real mathlib4 work on
[`bryangingechen/mathlib4@shake-fix-2026-04-28-2-run2`](https://github.com/bryangingechen/mathlib4/tree/shake-fix-2026-04-28-2-run2):
two consecutive `lake shake --fix` commits flipped 22 files between
`(public)? meta import Mathlib.Tactic.Attr.Register` and
`(public)? import Mathlib.Tactic.Attr.Register`. The cached pre-shake
oleans (downloaded from Azure cache before the first `shake` ran)
record `private meta → Mathlib.Tactic.Attr.Register`; the post-shake-1
oleans record `private regular`.

See [MATHLIB-EVIDENCE.md](MATHLIB-EVIDENCE.md) for the full
cache-artifact inspection.

## Possible fixes

1. **Include `metaExt` in `exportIREntries`.** A consumer that loads
   only IR for a module would still see the meta tags, so
   `isMarkedMeta` would be stable across data-vs-IR-only loading.
2. **Use `declMetaExt` instead of `metaExt` in
   `recordExtraModUseFromDecl`.** `declMetaExt`
   ([`Lean/Compiler/MetaAttr.lean:36-44`](https://github.com/leanprover/lean4/blob/v4.30.0-rc2/src/Lean/Compiler/MetaAttr.lean#L36-L44))
   is the closure of `metaExt` saved to `.olean.private`; while
   shake-relevant, it's not currently exposed to the recording site.
3. **Implement the existing shake TODO** to base meta inference
   entirely on IR.

## Files

- `ShakeBug3/{Attr,LibMid,User}.lean`, `ShakeBug3.lean` — minimization.
- `PrintExtraUses.lean` — inspector. Dumps `extraModUse` records
  (always) and `metaExt`-tagged decls (with `--meta`) per imported
  module. Supports `--filter <ModulePrefix>`.
- `explain0.txt`, `explain1.txt`, `explain2.txt` — `lake shake
  --explain` outputs at each step of the round trip.
- [`MATHLIB-EVIDENCE.md`](MATHLIB-EVIDENCE.md) — cache-artifact
  evidence from the original mathlib4 occurrence.
- [`HANDOFF.md`](HANDOFF.md) — investigation log (historical;
  superseded by README + MATHLIB-EVIDENCE).
- `lakefile.toml`, `lean-toolchain` — vanilla, no dependencies beyond
  the Lean toolchain.
