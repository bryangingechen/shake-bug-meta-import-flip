module

public import ShakeBug3.Mid

/-! Uses `@[foo_simps]`. `Attr` is loaded only via IR (transitively
via `Mid` → `Lib` → `Attr`); its data — including the `metaExt`
entries — is NOT loaded for this compilation. -/

@[expose] public section

@[foo_simps]
theorem userSimpThm : midVal = 17 := rfl

end
