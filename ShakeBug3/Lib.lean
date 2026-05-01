module

import ShakeBug3.Attr

/-! Loads `Attr` non-publicly (plain `import`). This is enough for
`Attr`'s `initialize` to run when this module's IR is in scope, but does
NOT propagate `Attr`'s data through public chains. -/

@[expose] public section

def libVal : Nat := 42

end
