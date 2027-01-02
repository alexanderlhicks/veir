module

import Lean
public import Lean.Meta.Tactic.Simp.SimpTheorems
public import Lean.Meta.Tactic.Simp.Simproc
public meta import Lean.Meta.Tactic.Simp.Attr

/-! # Simp set for prime-field arithmetic
Declares the opt-in `simp` set `prime_field`, which a proof uses as `simp [prime_field]`. -/

public section

/-- Simp set for the representatives and the casts of the prime-field operations on `Fin p`. -/
register_simp_attr prime_field
