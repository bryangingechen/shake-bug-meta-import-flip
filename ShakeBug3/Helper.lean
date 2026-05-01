module

public import ShakeBug3.Attr

/-! Pass-through module — re-exports `Attr` so `User` can reach `foo_simps`
transitively without directly importing `Attr`. -/

@[expose] public section

def helperVal : Nat := 17

end
