module

import Veir.Data.PrimeField
import all Veir.Data.Felt

meta import Veir.Data.PrimeField

namespace UnitTest.PrimeField

open Veir.Data

/-! # `PrimeField`: values, laws and the `simp` and `grind` sets -/

/-! ## Canonical representatives wrap around modulo `p` -/

#guard ((3 : PrimeField 7) + 5).val = 1
#guard ((3 : PrimeField 7) - 5).val = 5
#guard ((3 : PrimeField 7) * 5).val = 1
#guard (-(3 : PrimeField 7)).val = 4
#guard (-(0 : PrimeField 7)).val = 0
#guard (7 : PrimeField 7).val = 0
#guard ((8 : Nat) : PrimeField 7).val = 1
#guard ((-8 : Int) : PrimeField 7).val = 6
#guard ((-7 : Int) : PrimeField 7).val = 0
#guard (PrimeField.ofInt 7 (-8)).val = 6
#guard (default : PrimeField 7) = 0
#guard hash (3 : PrimeField 7) = hash ((10 : Nat) : PrimeField 7)
#guard ((3 : Nat) • (5 : PrimeField 7)).val = 1
#guard ((-2 : Int) • (5 : PrimeField 7)).val = 4

/-! ## Inverse and division: `a * a⁻¹ = 1` for a unit `a`, and `0⁻¹ = 0` and `a / 0 = 0` -/

#guard ((3 : PrimeField 7)⁻¹).val = 5
#guard ((1 : PrimeField 7)⁻¹).val = 1
#guard ((6 : PrimeField 7)⁻¹).val = 6
#guard ((0 : PrimeField 7)⁻¹).val = 0
#guard ((6 : PrimeField 7) / 3).val = 2
#guard ((3 : PrimeField 7) / 5).val = 2
#guard ((3 : PrimeField 7) / 0).val = 0
-- An element that is not coprime to the modulus has no inverse. `⁻¹` returns its Bézout
-- coefficient reduced modulo 6.
#guard ((2 : PrimeField 6)⁻¹).val = 1
#guard ((4 : PrimeField 6)⁻¹).val = 5
-- For a composite modulus the Fermat power `a ^ (p - 2)` need not invert a unit. Modulo 9 it is 2
-- for `a = 2`, and `2 * 2 = 4`. `2⁻¹` is 5, an inverse of 2.
#guard (2 : PrimeField 9) ^ (9 - 2) = 2 ∧ (2 : PrimeField 9) * 2 ^ (9 - 2) = 4
#guard (2 : PrimeField 9)⁻¹ = 5 ∧ (2 : PrimeField 9) * 2⁻¹ = 1

/--
Checks every element `a` of `PrimeField p`. The inverse of zero is zero. For `a ≠ 0`,
`a * a⁻¹ = 1`, and for a prime `p` Fermat's little theorem gives `a⁻¹ = a ^ (p - 2)`.
-/
def checkInverses (p : Nat) : String :=
  if h : p = 0 then "the modulus is zero" else
    haveI : NeZero p := ⟨h⟩
    Id.run do
      for n in [0:p] do
        let a : PrimeField p := n
        if a = 0 ∧ a⁻¹ ≠ 0 then return s!"the inverse of zero is not zero modulo {p}"
        if a ≠ 0 ∧ a * a⁻¹ ≠ 1 then return s!"wrong inverse of {n} modulo {p}"
        if a ≠ 0 ∧ a⁻¹ ≠ a ^ (p - 2) then return s!"{n}⁻¹ is not the Fermat inverse modulo {p}"
      return "ok"

/--
info: ["ok", "ok", "ok", "ok", "ok", "ok", "ok"]
-/
#guard_msgs in
#eval! [2, 3, 5, 7, 11, 97, 257].map checkInverses

/-! ## Powers: `a ^ 0 = 1` also for `a = 0`, and negative `Int` exponents invert -/

#guard ((3 : PrimeField 7) ^ 0).val = 1
#guard ((0 : PrimeField 7) ^ 0).val = 1
#guard ((0 : PrimeField 7) ^ 5).val = 0
#guard ((3 : PrimeField 7) ^ 6).val = 1
#guard ((3 : PrimeField 7) ^ (0 : Int)).val = 1
#guard ((3 : PrimeField 7) ^ (2 : Int)).val = 2
#guard ((3 : PrimeField 7) ^ (-1 : Int)).val = 5
#guard ((3 : PrimeField 7) ^ (-2 : Int)).val = 4
#guard ((0 : PrimeField 7) ^ (-1 : Int)).val = 0

/-! ## The smallest field `p = 2` and the one-element ring `p = 1` -/

#guard ((1 : PrimeField 2) + 1).val = 0
#guard ((0 : PrimeField 2) - 1).val = 1
#guard (-(1 : PrimeField 2)).val = 1
#guard ((1 : PrimeField 2)⁻¹).val = 1
#guard ((0 : PrimeField 2)⁻¹).val = 0
#guard ((1 : PrimeField 2) / 0).val = 0
#guard ((0 : PrimeField 2) ^ 0).val = 1
#guard (1 : PrimeField 1).val = 0
#guard ((0 : PrimeField 1) ^ 0).val = 0
#guard (0 : PrimeField 1) ^ 0 = 1

/-! ## Moduli of 31, 64 and 254 bits: babybear, goldilocks and bn254 -/

/-- The babybear modulus `15 * 2^27 + 1`. -/
abbrev babybear : Nat := 2013265921

/-- The goldilocks modulus `2^64 - 2^32 + 1`. -/
abbrev goldilocks : Nat := 18446744069414584321

/-- The bn254 scalar-field modulus. -/
abbrev bn254 : Nat :=
  21888242871839275222246405745257275088548364400416034343698204186575808495617

#guard ((2013265920 : PrimeField babybear) + 2).val = 1
#guard ((3 : PrimeField babybear) - 10).val = 2013265914
#guard ((1006632961 : PrimeField babybear) * 2).val = 1
#guard (-(5 : PrimeField babybear)).val = 2013265916
#guard ((-3 : Int) : PrimeField babybear).val = 2013265918
#guard ((2 : PrimeField babybear) ^ 10).val = 1024
#guard ((6 : PrimeField babybear) / 2).val = 3
#guard ((18446744069414584320 : PrimeField goldilocks) * 18446744069414584320).val = 1
#guard ((5 : PrimeField bn254) * 5⁻¹).val = 1
#guard (5 : PrimeField bn254)⁻¹ = 5 ^ (bn254 - 2)
#guard (((bn254 - 1 : Nat) : PrimeField bn254) * ((bn254 - 1 : Nat) : PrimeField bn254)).val = 1

/--
info: 1006632961
-/
#guard_msgs in
#eval! ((2 : PrimeField babybear)⁻¹).val

/-! ## `IsPrime` accepts the primes and rejects 0, 1 and composite numbers -/

example : IsPrime 2 := by decide
example : IsPrime 7 := by decide
example : IsPrime 97 := by decide
example : ¬ IsPrime 0 := by decide
example : ¬ IsPrime 1 := by decide
example : ¬ IsPrime 4 := by decide
example : ¬ IsPrime 9 := by decide
example : ¬ IsPrime 6 := by decide
example : ¬ IsPrime 91 := by decide

/-! ## The laws need their hypotheses

Modulo 6 the element 2 has no inverse and the element 5 has one. `inv_inv` fails for 2 modulo 6.
`div_eq_iff` fails for the divisor 0, and for the divisor 2 modulo 6. -/

#guard (2 : PrimeField 6) * (2 : PrimeField 6)⁻¹ ≠ 1
#guard (5 : PrimeField 6) * (5 : PrimeField 6)⁻¹ = 1
#guard (2 : PrimeField 6)⁻¹⁻¹ ≠ 2
#guard (1 : PrimeField 7) / 0 = 0 ∧ (1 : PrimeField 7) ≠ 0 * 0
#guard (2 : PrimeField 6) ≠ 0 ∧ (2 : PrimeField 6) / 2 = 2 ∧ (2 : PrimeField 6) ≠ 2 * 2

/-! ## The instances give `grind` the ring laws, the characteristic and the field laws -/

example (p : Nat) [NeZero p] (a b c : PrimeField p) : a * (b + c) = c * a + a * b := by grind
example (p : Nat) [NeZero p] (a b : PrimeField p) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  grind
example (p : Nat) [NeZero p] (a b : PrimeField p) : a - b = a + -b := by grind
example (a : PrimeField 7) : a + a + a + a + a + a + a = 0 := by grind
example (a : PrimeField 7) : 10 * a = 3 * a := by grind
example (p : Nat) [IsPrime p] (a b : PrimeField p) (h : b ≠ 0) : a / b * b = a := by grind
example (p : Nat) [IsPrime p] (a : PrimeField p) (h : a ≠ 0) : a * a⁻¹ = 1 := by grind
example (a b : PrimeField 7) (h : 3 * a = b) : a = 5 * b := by grind

/-- `decide` proves the primality of a small modulus, which makes its field laws available. -/
local instance : IsPrime 7 := by decide

example (a b : PrimeField 7) (h : b ≠ 0) : a / b * b = a := by grind
example (a b c : PrimeField 7) (h : b ≠ 0) (h' : a / b = c) : a = c * b := by
  rwa [PrimeField.div_eq_iff h] at h'

/-! ## The `val` lemmas give `grind` the representatives and their bound -/

example (p : Nat) (a b : PrimeField p) : (a + b).val < p := by grind
example (p : Nat) (a b : PrimeField p) : (a * b).val = (b.val * a.val) % p := by grind
example (p : Nat) [NeZero p] (n : Nat) (h : n < p) : (n : PrimeField p).val = n := by
  grind [Nat.mod_eq_of_lt]
example : ((3 : PrimeField 7) + 5).val = 1 := by grind
example (p : Nat) (a b : PrimeField p) : (a - b).val = (p - b.val + a.val) % p := by grind
example (p : Nat) (a : PrimeField p) : (-a).val = (p - a.val) % p := by grind
example (p : Nat) (a : PrimeField p) (n : Nat) : (a ^ n).val = a.val ^ n % p := by grind
example (p : Nat) [NeZero p] (n : Nat) : (PrimeField.ofNat p n).val = n % p := by grind
example (p : Nat) [NeZero p] (i : Int) : (PrimeField.ofInt p i).val = (i % p).toNat := by grind

/-! ## `grind` rewrites the named operations to notation and knows the characteristic -/

example (p : Nat) (a b : PrimeField p) :
    ((a.add b).mul (a.sub b)).neg = -((a + b) * (a - b)) := by grind
example (p : Nat) (a : PrimeField p) (n : Nat) : a.pow n = a ^ n := by grind
example (p : Nat) [NeZero p] (a b : PrimeField p) : a.div b.inv = a / b⁻¹ := by grind
example (p : Nat) [NeZero p] (a : PrimeField p) : a / 0 = 0 := by grind
example (p : Nat) [NeZero p] (a : PrimeField p) : ((a.val : Nat) : PrimeField p) = a := by grind
example (p : Nat) [NeZero p] (a : PrimeField p) : ((p : Nat) : PrimeField p) * a = 0 := by grind
example (p : Nat) [NeZero p] (a : PrimeField p) (n : Nat) :
    a.zpow (-(n : Int)) = (a ^ n)⁻¹ := by grind
example (p : Nat) [NeZero p] (a : PrimeField p) (n : Nat) (h : a ^ n = 0) :
    a ^ (-(n : Int)) = 0 := by grind
example (p : Nat) [NeZero p] (a b : PrimeField p) (n : Nat) (h : a ^ n = b ^ n) :
    a ^ (-(n : Int)) = b ^ (-(n : Int)) := by grind
example (p : Nat) [NeZero p] (a : PrimeField p) (n : Nat) :
    a ^ Int.negSucc n = (a ^ (n + 1))⁻¹ := by grind
example (p : Nat) [NeZero p] (a : PrimeField p) (n : Nat) (h : a ^ (n + 1) = 0) :
    a ^ Int.negSucc n = 0 := by grind
example (p : Nat) [IsPrime p] (h : (1 : PrimeField p) = 0) : False := by grind

/-! ## `ofFin` and `toFin` have the representative `val` -/

example (p v : Nat) (h : v < p) : (PrimeField.ofFin ⟨v, h⟩ : PrimeField p).val = v := by simp
example (p : Nat) (x y : Fin p) :
    (PrimeField.ofFin x + PrimeField.ofFin y).val = (y.val + x.val) % p := by grind
example (p : Nat) (a b : PrimeField p) :
    (a + b).toFin.val = (a.toFin.val + b.toFin.val) % p := by simp
example (p : Nat) (a b : PrimeField p) :
    (a * b).toFin.val = (b.toFin.val * a.toFin.val) % p := by grind

/-! ## `simp` and `grind` compute the operations on `ofFin x` and the scalar multiples -/

section Constructor

open PrimeField

variable (p : Nat) (x y : Fin p) (n : Nat)

example : ofFin x + ofFin y = ofFin (x + y) := by simp
example : ofFin x + ofFin y = ofFin (x + y) := by grind
example : ofFin x - ofFin y = ofFin (x - y) := by simp
example : ofFin x - ofFin y = ofFin (x - y) := by grind
example : ofFin x * ofFin y = ofFin (x * y) := by simp
example : ofFin x * ofFin y = ofFin (x * y) := by grind
example : -ofFin x = ofFin (-x) := by simp
example : -ofFin x = ofFin (-x) := by grind
example : ofFin x ^ n = ofFin (x ^ n) := by simp
example : ofFin x ^ n = ofFin (x ^ n) := by grind
example : (ofFin x + ofFin y).toFin = x + y := by simp

variable [NeZero p]

example : (ofFin x)⁻¹ = ((Nat.extendedGcd x.val p).coeffA : PrimeField p) := by simp
example : (ofFin x)⁻¹ = ((Nat.extendedGcd x.val p).coeffA : PrimeField p) := by grind
example : ofFin x / ofFin y = ofFin x * ((Nat.extendedGcd y.val p).coeffA : PrimeField p) := by
  simp
example : ofFin x / ofFin y = ofFin x * ((Nat.extendedGcd y.val p).coeffA : PrimeField p) := by
  grind
example (a : PrimeField p) : (n • a).val = n * a.val % p := by simp
example (a : PrimeField p) : (n • a).val = n * a.val % p := by grind
example (i : Int) (a : PrimeField p) : (i • a).val = (i * a.val % p).toNat := by simp
example (i : Int) (a : PrimeField p) : (i • a).val = (i * a.val % p).toNat := by grind
example : n • ofFin x = ofFin (n • x) := by simp
example : n • ofFin x = ofFin (n • x) := by grind
example (i : Int) : i • ofFin x = ofFin (i • x) := by simp
example (i : Int) : i • ofFin x = ofFin (i • x) := by grind

end Constructor

/-! ## `simp` proves `a * a⁻¹ = 1` and `a⁻¹⁻¹ = a` for an element destructured by `cases`

`simp` rewrites `(ofFin x)⁻¹` with `inv_ofFin` and then applies `ofFin_mul_intCast_coeffA_eq_one`
and `inv_intCast_coeffA`. This also holds when `(ofFin x)⁻¹` appears only during simplification,
from a named operation or from a hypothesis.
-/

section Cases

variable (p : Nat) [IsPrime p]

example (a : PrimeField p) (h : a ≠ 0) : a * a⁻¹ = 1 := by
  cases a with | ofFin x => simp [h]
example (a : PrimeField p) : a⁻¹⁻¹ = a := by
  cases a with | ofFin x => simp
example (a : PrimeField p) (h : a ≠ 0) : a.mul a.inv = 1 := by
  cases a with | ofFin x => simp [h]
example (a : PrimeField p) : a.inv.inv = a := by
  cases a with | ofFin x => simp
example (a b : PrimeField p) (h : a ≠ 0) (hb : b = a) : a * b⁻¹ = 1 := by
  cases a with | ofFin x => simp [h, hb]
example (a b : PrimeField p) (hb : b = a⁻¹) : b⁻¹ = a := by
  cases a with | ofFin x => simp [hb]

end Cases

/-! ## `simp` rewrites the named operations to notation and computes their representatives -/

example : ((3 : PrimeField 7) + 5).val = 1 := by simp
example : ((3 : PrimeField 7) * 5 - 2).val = 6 := by simp
example : ((-8 : Int) : PrimeField 7).val = 6 := by simp
example (p : Nat) (a b : PrimeField p) : (a.add b).val = (a.val + b.val) % p := by simp
example (p : Nat) (a b : PrimeField p) : (a.sub b).val = (p - b.val + a.val) % p := by simp
example (p : Nat) (a b : PrimeField p) : (a.mul b).neg = -(a * b) := by simp
example (p : Nat) (a : PrimeField p) : (-a).val = (p - a.val) % p := by simp
example (p : Nat) (a : PrimeField p) (n : Nat) : (a.pow n).val = a.val ^ n % p := by simp
example (p : Nat) [NeZero p] (n : Nat) : (PrimeField.ofNat p n).val = n % p := by simp
example (p : Nat) [NeZero p] (a : PrimeField p) : ((a.val : Nat) : PrimeField p) = a := by simp
example (p : Nat) [NeZero p] (a : PrimeField p) (h : a ≠ 0) : a.val ≠ 0 := by simp [h]
example (p : Nat) [NeZero p] (a : PrimeField p) : a.div 0 = 0 := by simp
example (p : Nat) [NeZero p] : (0 : PrimeField p).inv = 0 := by simp

/-! ## `simp` applies the inverse laws, the integer powers and the characteristic -/

example (p : Nat) [NeZero p] : ((p : Nat) : PrimeField p) = 0 := by simp
example (p : Nat) [IsPrime p] : (0 : PrimeField p) ≠ 1 := by simp
example (p : Nat) [IsPrime p] (a : PrimeField p) (h : a ≠ 0) : a * a⁻¹ = 1 := by simp [h]
example (p : Nat) [IsPrime p] (a : PrimeField p) : a⁻¹⁻¹ = a := by simp
example (p : Nat) [NeZero p] : (1 : PrimeField p)⁻¹ = 1 := by simp
example (p : Nat) [NeZero p] (a : PrimeField p) (n : Nat) : a ^ (-(n : Int)) = (a ^ n)⁻¹ := by simp
example (p : Nat) [NeZero p] (a : PrimeField p) (n : Nat) :
    a.zpow (-(n : Int)) = (a ^ n)⁻¹ := by simp
example (p : Nat) [NeZero p] (a : PrimeField p) (n : Nat) :
    a ^ Int.negSucc n = (a ^ (n + 1))⁻¹ := by simp

/-! ## The operations agree with `FeltSemantics` for every modulus `p ≠ 0` and all arguments

`FeltSemantics` is the namespace of the functions in `Veir.Data.Felt`. -/

example (p : Nat) [NeZero p] (v : Int) :
    FeltSemantics.reduce p v = (PrimeField.ofInt p v).val := by
  simp [FeltSemantics.reduce]

example (p l r : Nat) [NeZero p] :
    FeltSemantics.add p l r = (PrimeField.ofNat p l + PrimeField.ofNat p r).val := by
  simp [FeltSemantics.add]

example (p l r : Nat) [NeZero p] :
    FeltSemantics.mul p l r = ((l : PrimeField p) * (r : PrimeField p)).val := by
  simp [FeltSemantics.mul, Nat.mul_mod]

open Lean.Grind in
example (p l r : Nat) [NeZero p] :
    FeltSemantics.sub p l r = ((l : PrimeField p) - (r : PrimeField p)).val := by
  have := PrimeField.val_intCast (p := p) (l - r)
  grind [FeltSemantics.sub, FeltSemantics.reduce, Ring.intCast_sub, Ring.intCast_natCast]

open Lean.Grind in
example (p v : Nat) [NeZero p] :
    FeltSemantics.neg p v = (-(v : PrimeField p)).val := by
  have := PrimeField.val_intCast (p := p) (-v)
  grind [FeltSemantics.neg, FeltSemantics.reduce, Ring.intCast_neg, Ring.intCast_natCast]

end UnitTest.PrimeField
