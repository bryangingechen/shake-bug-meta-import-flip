/-
Inspector tool: dump `getExtraModUses` recordings for the given module's olean
and all its transitive imports. Usage:

  lake env lean --run PrintExtraUses.lean Mathlib.Algebra.Group.Fin.Basic

Or, with a Mathlib search path:

  LEAN_PATH=/path/to/mathlib4/.lake/build/lib/lean:... \
    lake env lean --run PrintExtraUses.lean Mathlib.Algebra.Group.Fin.Basic
-/

import Lean.ExtraModUses

open Lean

def main (args : List String) : IO Unit := do
  if args.isEmpty then
    IO.println "Usage: PrintExtraUses <ModuleName>"
    return
  let modName := args[0]!.toName
  initSearchPath (← findSysroot)
  let env ← importModules
    (imports := #[{ module := modName, importAll := true }])
    (opts := {})
  for h : i in [0:env.header.modules.size] do
    let name := env.header.modules[i].module
    let uses := getExtraModUses env i
    if uses.size > 0 then
      IO.println s!"--- {name} ---"
      for use in uses do
        let kind := s!"{if use.isExported then "public" else "private"} {if use.isMeta then "meta" else "regular"}"
        IO.println s!"  {kind} → {use.module}"
