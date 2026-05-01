/-
Inspector tool: dump `getExtraModUses` recordings for the given module's olean
and all its transitive imports. Optionally also dump `metaExt`-tagged decls per
module by passing `--meta` after the module name. Usage:

  lake env lean --run PrintExtraUses.lean Mathlib.Algebra.Group.Fin.Basic
  lake env lean --run PrintExtraUses.lean Mathlib.Algebra.Group.Fin.Basic --meta

Or, with a Mathlib search path:

  LEAN_PATH=/path/to/mathlib4/.lake/build/lib/lean:... \
    lake env lean --run PrintExtraUses.lean Mathlib.Algebra.Group.Fin.Basic
-/

import Lean.ExtraModUses
import Lean.Compiler.MetaAttr

open Lean

def main (args : List String) : IO Unit := do
  if args.isEmpty then
    IO.println "Usage: PrintExtraUses <ModuleName> [--meta] [--filter <ModulePrefix>]"
    return
  let modName := args[0]!.toName
  let dumpMeta := args.contains "--meta"
  let filter? : Option Name := Id.run do
    let mut prev := false
    for a in args do
      if prev then return some a.toName
      if a == "--filter" then prev := true
    return none
  initSearchPath (← findSysroot)
  let env ← importModules
    (imports := #[{ module := modName, importAll := true }])
    (opts := {})
  -- Header: total imported modules
  IO.println s!"# imported modules: {env.header.modules.size}"
  -- Pass 1: extraModUses recordings
  for h : i in [0:env.header.modules.size] do
    let name := env.header.modules[i].module
    if let some f := filter? then
      unless f.isPrefixOf name do continue
    let uses := getExtraModUses env i
    if uses.size > 0 then
      IO.println s!"--- extraModUses for {name} ---"
      for use in uses do
        let kind := s!"{if use.isExported then "public" else "private"} {if use.isMeta then "meta" else "regular"}"
        IO.println s!"  {kind} → {use.module}"
  -- Pass 2: metaExt-tagged decls per module (optional, slower)
  if dumpMeta then
    -- Build a per-module list of meta-tagged decls.
    let mut perMod : Std.HashMap Nat (Array Name) := {}
    for (declName, _) in env.constants.toList do
      if let some idx := env.getModuleIdxFor? declName then
        if isMarkedMeta env declName then
          perMod := perMod.insert idx.toNat
            ((perMod.getD idx.toNat #[]).push declName)
    for h : i in [0:env.header.modules.size] do
      let name := env.header.modules[i].module
      if let some f := filter? then
        unless f.isPrefixOf name do continue
      let tagged := perMod.getD i #[]
      if tagged.size > 0 then
        IO.println s!"--- metaExt-tagged decls in {name} ({tagged.size}) ---"
        for n in tagged.qsort Name.quickLt do
          IO.println s!"  {n}"
