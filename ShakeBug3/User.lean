module

public meta import ShakeBug3.LibMid

/-! Uses `@[foo_simps]`. `User`'s meta import of `LibMid` propagates
`needsIRTrans` through `LibMid`'s plain `import ShakeBug3.Attr`, so
`Attr`'s IR is loaded (its `initialize` runs and `foo_simps` is
registered) — but `Attr`'s data, including the `metaExt` entries, is
NOT loaded for this compilation. -/

@[expose] public section

@[foo_simps]
theorem userSimpThm : libMidVal = 17 := rfl

end
