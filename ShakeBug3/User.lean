module

public import ShakeBug3.Helper

/-! Uses `@[foo_simps]`. `Attr` is reached only transitively via `Helper`. -/

@[expose] public section

@[foo_simps]
theorem userSimpThm : helperVal = 17 := rfl

end
