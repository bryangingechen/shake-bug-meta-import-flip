module

public meta import ShakeBug3.Lib

/-! `public meta import Lib` triggers `needsIRTrans` for `Lib`'s
transitive imports — including `Attr` (loaded for IR but not data). -/

@[expose] public section

def midVal : Nat := 17

end
