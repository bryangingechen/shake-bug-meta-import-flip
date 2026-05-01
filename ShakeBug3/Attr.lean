module

public meta import Lean.Meta.Tactic.Simp.Attr
public import Lean.Meta.Tactic.Simp.RegisterCommand

/-! Defines a custom simp attribute, analogous to one of the entries in
`Mathlib/Tactic/Attr/Register.lean`. -/

public meta section

/-- Test simp set. -/
register_simp_attr foo_simps

end
