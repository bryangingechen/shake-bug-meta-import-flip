module

import ShakeBug3.Attr

/-! Plain `import ShakeBug3.Attr` (non-public, non-meta). This is what
blocks `needsData` propagation to `Attr` along this chain — even when
something upstream meta-imports this module, `Attr` ends up loaded for
IR only. -/

@[expose] public section

def libMidVal : Nat := 17

end
