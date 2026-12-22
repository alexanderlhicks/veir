module

public import Veir.Data.PrimeField.Basic
import all Veir.Data.PrimeField.Basic

/-!
# Laws of `PrimeField`

The lemma API of the operations of `Veir.Data.PrimeField.Basic` and the instances
`Lean.Grind.CommRing` and `Lean.Grind.IsCharP` for `p ≠ 0` and `Lean.Grind.Field` for a prime `p`.
The instances give `grind` the ring and field laws.

The `val_*` lemmas give the canonical representative of a sum, difference, product, negation,
power with a natural exponent, cast, numeral and scalar multiple. The `ofFin` lemmas are `simp`
and `grind` lemmas. They compute the sum, difference, product, negation, power with a natural
exponent and scalar multiples of elements `ofFin x`. `inv_ofFin` and `ofFin_div_ofFin` rewrite
the inverse and the quotient of elements `ofFin x` to the integer cast of a Bézout coefficient.

No `val_*` lemma covers the inverse, the quotient or the power with an integer exponent. For
these operations the file proves laws: `inv_zero`, `inv_one`, `div_zero`, `div_eq_mul_inv` and
`mul_inv_cancel_of_coprime` for every `p ≠ 0`, and `mul_inv_cancel`, `inv_inv` and `div_eq_iff`
for a prime `p`. `ofFin_mul_intCast_coeffA_eq_one` and `inv_intCast_coeffA` state
`mul_inv_cancel` and `inv_inv` for an element `ofFin x` on the Bézout cast that `inv_ofFin`
gives. `zpow_natCast`, `zpow_negSucc` and `zpow_neg_natCast` rewrite a power with an integer
exponent to a power with a natural exponent or to the inverse of such a power.
-/

public section

open Fin.NatCast in
@[local grind hom] private theorem Lean.Grind.Fin.val_natCast (n : Nat) [NeZero n] (a : Nat) :
    (NatCast.natCast a : Fin n).val = a % n := rfl

open Fin.IntCast in
@[local grind hom] private theorem Lean.Grind.Fin.val_intCast (n : Nat) [NeZero n] (i : Int) :
    (IntCast.intCast i : Fin n).val = (i % n).toNat := by
  have hn : n ≠ 0 := NeZero.ne n
  change (Fin.intCast i : Fin n).val = _
  unfold Fin.intCast
  split
  next h => rw [Fin.val_ofNat, Int.emod_natAbs_of_nonneg h]
  next h =>
    have h : i < 0 := by omega
    change (n - i.natAbs % n) % n = _
    rw [Int.emod_natAbs_of_neg h hn]
    have h₁ := Int.emod_nonneg i (b := n) (by omega)
    have h₂ := Int.emod_lt_of_pos i (b := n) (by omega)
    split
    next hd => simp [Int.emod_eq_zero_of_dvd hd]
    next hd =>
      have : i % n ≠ 0 := fun h => hd (Int.dvd_of_emod_eq_zero h)
      rw [Nat.mod_eq_of_lt (by omega)]
      omega

namespace Veir.Data

open Lean.Grind

/-! # Primality -/

/-- A prime number is coprime to every number that it does not divide. -/
theorem IsPrime.coprime_of_not_dvd {p a : Nat} [IsPrime p] (h : ¬ p ∣ a) : Nat.Coprime a p := by
  have := IsPrime.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right a p)
  have := Nat.gcd_dvd_left a p
  grind

namespace PrimeField

variable {p : Nat}

/-! # Reduction to `Fin p`

`grind` moves `toFin` inside each operation. Inside this file it then proves an equation of
`PrimeField p` from the same equation of `Fin p` by extensionality of the structure. The lemmas
are not `simp` lemmas. The `simp` normal form of a representative is `val`, and the `val_*`
lemmas compute it.
-/

@[grind =]
theorem toFin_add (a b : PrimeField p) : (a + b).toFin = a.toFin + b.toFin := by rfl

@[grind =]
theorem toFin_sub (a b : PrimeField p) : (a - b).toFin = a.toFin - b.toFin := by rfl

@[grind =]
theorem toFin_mul (a b : PrimeField p) : (a * b).toFin = a.toFin * b.toFin := by rfl

@[grind =]
theorem toFin_neg (a : PrimeField p) : (-a).toFin = -a.toFin := by rfl

@[grind =]
theorem toFin_pow (a : PrimeField p) (n : Nat) : (a ^ n).toFin = a.toFin ^ n := by rfl

attribute [local grind ext] PrimeField

/-! # Canonical representatives -/

@[simp, grind =]
theorem val_ofFin (x : Fin p) : (ofFin x).val = x.val := by rfl

@[simp, grind =]
theorem val_toFin (a : PrimeField p) : a.toFin.val = a.val := by rfl

@[simp]
theorem val_lt (a : PrimeField p) : a.val < p := by
  grind [val]

grind_pattern val_lt => a.val

/-- Two elements with the same canonical representative are equal. -/
@[ext]
theorem ext {a b : PrimeField p} (h : a.val = b.val) : a = b := by
  grind [val]

/-! # Ring operations -/

@[simp, grind =]
theorem add_eq (a b : PrimeField p) : a.add b = a + b := by rfl

@[simp, grind =]
theorem val_add (a b : PrimeField p) : (a + b).val = (a.val + b.val) % p := by
  grind [val]

@[simp, grind =]
theorem ofFin_add_ofFin (x y : Fin p) : ofFin x + ofFin y = ofFin (x + y) := by rfl

@[simp, grind =]
theorem sub_eq (a b : PrimeField p) : a.sub b = a - b := by rfl

@[simp, grind =]
theorem val_sub (a b : PrimeField p) : (a - b).val = (p - b.val + a.val) % p := by
  grind [val]

@[simp, grind =]
theorem ofFin_sub_ofFin (x y : Fin p) : ofFin x - ofFin y = ofFin (x - y) := by rfl

@[simp, grind =]
theorem mul_eq (a b : PrimeField p) : a.mul b = a * b := by rfl

@[simp, grind =]
theorem val_mul (a b : PrimeField p) : (a * b).val = (a.val * b.val) % p := by
  grind [val]

@[simp, grind =]
theorem ofFin_mul_ofFin (x y : Fin p) : ofFin x * ofFin y = ofFin (x * y) := by rfl

@[simp, grind =]
theorem neg_eq (a : PrimeField p) : a.neg = -a := by rfl

@[simp, grind =]
theorem val_neg (a : PrimeField p) : (-a).val = (p - a.val) % p := by
  grind [val]

@[simp, grind =]
theorem neg_ofFin (x : Fin p) : -ofFin x = ofFin (-x) := by rfl

@[simp, grind =]
theorem pow_eq (a : PrimeField p) (n : Nat) : a.pow n = a ^ n := by rfl

/-- The power is the power of the representative modulo `p`, including `0 ^ 0 = 1 % p`. -/
@[simp, grind =]
theorem val_pow (a : PrimeField p) (n : Nat) : (a ^ n).val = a.val ^ n % p := by
  grind [val, Fin.val_pow]

/--
info: 'Veir.Data.PrimeField.val_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms val_pow

@[simp, grind =]
theorem ofFin_pow (x : Fin p) (n : Nat) : ofFin x ^ n = ofFin (x ^ n) := by rfl

/-! # Casts and literals -/

section NeZero

variable [NeZero p]

open Fin.NatCast in
private theorem toFin_natCast (n : Nat) : (n : PrimeField p).toFin = (n : Fin p) := by rfl

private theorem toFin_ofNat (n : Nat) :
    (OfNat.ofNat n : PrimeField p).toFin = (OfNat.ofNat n : Fin p) := by rfl

open Fin.IntCast in
private theorem toFin_intCast (i : Int) : (i : PrimeField p).toFin = (i : Fin p) := by rfl

private theorem toFin_nsmul (n : Nat) (a : PrimeField p) : (n • a).toFin = n • a.toFin := by rfl
private theorem toFin_zsmul (i : Int) (a : PrimeField p) : (i • a).toFin = i • a.toFin := by rfl
private theorem nsmul_def (n : Nat) (a : PrimeField p) : n • a = (n : PrimeField p) * a := by rfl
private theorem zsmul_def (i : Int) (a : PrimeField p) : i • a = (i : PrimeField p) * a := by rfl

attribute [local grind =] toFin_natCast toFin_ofNat toFin_intCast toFin_nsmul toFin_zsmul

@[simp, grind =]
theorem ofNat_eq_natCast (n : Nat) : ofNat p n = (n : PrimeField p) := by rfl

@[simp, grind =]
theorem ofInt_eq_intCast (i : Int) : ofInt p i = (i : PrimeField p) := by rfl

@[simp, grind =]
theorem val_natCast (n : Nat) : (n : PrimeField p).val = n % p := by
  grind [val]

-- `no_index` lets `simp` apply the lemma to numerals such as `(3 : PrimeField 7)`.
@[simp]
theorem val_ofNat (n : Nat) : (no_index (OfNat.ofNat n) : PrimeField p).val = n % p := by
  grind [val]

grind_pattern val_ofNat => (OfNat.ofNat n : PrimeField p).val

/-- The representative of an integer is its remainder in `[0, p)`, also for a negative integer. -/
@[simp, grind =]
theorem val_intCast (i : Int) : (i : PrimeField p).val = (i % p).toNat := by
  grind [val]

@[simp, grind =]
theorem natCast_val (a : PrimeField p) : (a.val : PrimeField p) = a := by
  ext
  simp [Nat.mod_eq_of_lt]

@[simp]
theorem val_eq_zero_iff {a : PrimeField p} : a.val = 0 ↔ a = 0 := by
  simp [PrimeField.ext_iff]

/-! # Ring laws -/

/-- `PrimeField p` is a commutative ring for every `p ≠ 0`. Each law is the law of `Fin p`. -/
instance instCommRing : CommRing (PrimeField p) where
  add_zero a := by grind
  add_comm a b := by grind
  add_assoc a b c := by grind
  mul_assoc a b c := by grind
  mul_one a := by grind
  one_mul a := by grind
  left_distrib a b c := by grind
  right_distrib a b c := by grind
  zero_mul a := by grind
  mul_zero a := by grind
  pow_zero a := by grind
  pow_succ a n := by grind
  ofNat_succ n := by grind [Semiring.ofNat_succ]
  neg_add_cancel a := by grind
  sub_eq_add_neg a b := by grind
  neg_zsmul i a := by grind
  zsmul_natCast_eq_nsmul n a := by grind [Ring.zsmul_natCast_eq_nsmul]
  intCast_ofNat n := by grind [Ring.intCast_ofNat]
  intCast_neg i := by grind [Ring.intCast_neg]
  mul_comm a b := by grind

/--
info: 'Veir.Data.PrimeField.instCommRing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms instCommRing

/-- `PrimeField p` has characteristic `p`: a numeral is zero exactly when `p` divides it. -/
instance instIsCharP : IsCharP (PrimeField p) p :=
  IsCharP.mk' _ _ fun x => by simp [PrimeField.ext_iff]

/--
info: 'Veir.Data.PrimeField.instIsCharP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms instIsCharP

@[simp, grind =]
theorem natCast_self : ((p : Nat) : PrimeField p) = 0 := by
  grind [Nat.mod_self]

/-! # Scalar multiples -/

@[simp, grind =]
theorem val_nsmul (n : Nat) (a : PrimeField p) : (n • a).val = n * a.val % p := by
  simp [nsmul_def, Nat.mod_mul_mod]

@[simp, grind =]
theorem nsmul_ofFin (n : Nat) (x : Fin p) : n • ofFin x = ofFin (n • x) := by rfl

@[simp, grind =]
theorem val_zsmul (i : Int) (a : PrimeField p) : (i • a).val = (i * a.val % p).toNat := by
  have h := val_intCast (p := p) (i * a.val)
  simp only [Ring.intCast_mul, Ring.intCast_natCast, natCast_val] at h
  simp [zsmul_def, h]

@[simp, grind =]
theorem zsmul_ofFin (i : Int) (x : Fin p) : i • ofFin x = ofFin (i • x) := by rfl

/-! # Inverse and division

`inv_ofFin` and `ofFin_div_ofFin` unfold `⁻¹` and `/` on the constructor `ofFin x` into the
integer cast of a Bézout coefficient. `simp` rewrites `(ofFin x)⁻¹` with `inv_ofFin` before it
visits the enclosing term, so `mul_inv_cancel` and `inv_inv` do not match `ofFin x * (ofFin x)⁻¹`
and `(ofFin x)⁻¹⁻¹`. The `simp` lemmas `ofFin_mul_intCast_coeffA_eq_one` and
`inv_intCast_coeffA` in the section "Field laws" state these two laws on the integer cast.
-/

@[simp, grind =]
theorem inv_eq (a : PrimeField p) : a.inv = a⁻¹ := by rfl

@[simp, grind =]
theorem div_eq (a b : PrimeField p) : a.div b = a / b := by rfl

private theorem inv_def (a : PrimeField p) :
    a⁻¹ = ((Nat.extendedGcd a.val p).coeffA : PrimeField p) := by rfl

@[grind =]
theorem div_eq_mul_inv (a b : PrimeField p) : a / b = a * b⁻¹ := by rfl

@[simp, grind =]
theorem inv_ofFin (x : Fin p) :
    (ofFin x)⁻¹ = ((Nat.extendedGcd x.val p).coeffA : PrimeField p) := by rfl

@[simp, grind =]
theorem ofFin_div_ofFin (x y : Fin p) :
    ofFin x / ofFin y = ofFin x * ((Nat.extendedGcd y.val p).coeffA : PrimeField p) := by rfl

@[simp, grind =]
theorem inv_zero : (0 : PrimeField p)⁻¹ = 0 := by
  simp [inv_def, Ring.intCast_zero]

@[simp]
theorem div_zero (a : PrimeField p) : a / 0 = 0 := by
  grind

/--
The inverse is correct for every modulus `p ≠ 0`, prime or not, on each element whose
representative is coprime to `p`. The proof maps Bézout's identity for `Nat.extendedGcd` into
`PrimeField p`, where the multiple of `p` vanishes.
-/
theorem mul_inv_cancel_of_coprime {a : PrimeField p} (h : Nat.Coprime a.val p) :
    a * a⁻¹ = 1 := by
  have hb := congrArg (Int.cast : Int → PrimeField p) (Nat.extendedGcd_bezout a.val p)
  simp only [h.gcd_eq_one, Ring.intCast_add, Ring.intCast_mul, Ring.intCast_natCast, natCast_val,
    natCast_self] at hb
  grind [inv_def]

/--
info: 'Veir.Data.PrimeField.mul_inv_cancel_of_coprime' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mul_inv_cancel_of_coprime

@[simp]
theorem inv_one : (1 : PrimeField p)⁻¹ = 1 := by
  have h : Nat.Coprime (1 : PrimeField p).val p := by
    simp [Nat.Coprime, ← Nat.gcd_rec]
  grind [mul_inv_cancel_of_coprime h]

/-! # Integer powers -/

@[simp, grind =]
theorem zpow_eq (a : PrimeField p) (n : Int) : a.zpow n = a ^ n := by rfl

@[simp, grind =]
theorem zpow_natCast (a : PrimeField p) (n : Nat) : a ^ (n : Int) = a ^ n := by rfl

@[simp, grind =]
theorem zpow_negSucc (a : PrimeField p) (n : Nat) : a ^ Int.negSucc n = (a ^ (n + 1))⁻¹ := by rfl

@[simp, grind =]
theorem zpow_neg_natCast (a : PrimeField p) (n : Nat) : a ^ (-(n : Int)) = (a ^ n)⁻¹ := by
  cases n with
  | zero => simpa [Semiring.pow_zero] using zpow_natCast a 0
  | succ n => exact zpow_negSucc a n

-- On Lean v4.35.0, `grind` rewrites `-(n : Int)` to `-1 * (n : Int)` before E-matching, so the
-- left side of `zpow_neg_natCast` never matches. The pattern `a ^ n` adds an instance for each
-- natural power, and `grind` normalizes the exponent of its left side.
grind_pattern zpow_neg_natCast => a ^ n

end NeZero

/-! # Field laws -/

section Prime

variable [IsPrime p]

/-- In a prime field every nonzero element times its inverse is one. -/
@[simp]
theorem mul_inv_cancel {a : PrimeField p} (h : a ≠ 0) : a * a⁻¹ = 1 := by
  refine mul_inv_cancel_of_coprime (IsPrime.coprime_of_not_dvd fun hdvd => ?_)
  exact h (val_eq_zero_iff.mp (Nat.eq_zero_of_dvd_of_lt hdvd a.val_lt))

/--
info: 'Veir.Data.PrimeField.mul_inv_cancel' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms mul_inv_cancel

@[simp]
theorem zero_ne_one : (0 : PrimeField p) ≠ 1 := by
  simp [PrimeField.ext_iff, Nat.mod_eq_of_lt (IsPrime.two_le (p := p))]

@[simp]
theorem inv_inv (a : PrimeField p) : a⁻¹⁻¹ = a := by
  -- `+splitImp` lets `grind` split on `a = 0` and on `a⁻¹ = 0`, the hypotheses of the two facts.
  grind +splitImp [mul_inv_cancel (a := a), mul_inv_cancel (a := a⁻¹)]

/-- `mul_inv_cancel` for `a = ofFin x`, with `(ofFin x)⁻¹` rewritten by `inv_ofFin`. -/
@[simp]
theorem ofFin_mul_intCast_coeffA_eq_one {x : Fin p} (h : ofFin x ≠ 0) :
    ofFin x * ((Nat.extendedGcd x.val p).coeffA : PrimeField p) = 1 :=
  mul_inv_cancel h

/-- `inv_inv` for `a = ofFin x`, with `(ofFin x)⁻¹` rewritten by `inv_ofFin`. -/
@[simp]
theorem inv_intCast_coeffA (x : Fin p) :
    ((Nat.extendedGcd x.val p).coeffA : PrimeField p)⁻¹ = ofFin x :=
  inv_inv (ofFin x)

/-- `PrimeField p` is a field for every prime `p`, with `0⁻¹ = 0` and `a / 0 = 0`. -/
instance instField : Field (PrimeField p) where
  div_eq_mul_inv := div_eq_mul_inv
  zero_ne_one := zero_ne_one
  inv_zero := inv_zero
  mul_inv_cancel := mul_inv_cancel
  zpow_zero a := by grind [zpow_natCast a 0]
  zpow_succ a n := by grind [zpow_natCast a (n + 1)]
  zpow_neg a n := by obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> simp

/--
info: 'Veir.Data.PrimeField.instField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms instField

/--
Division by a nonzero element undoes multiplication by it: `a / b` is the only `c` with
`c * b = a`.
-/
theorem div_eq_iff {a b c : PrimeField p} (hb : b ≠ 0) : a / b = c ↔ a = c * b := by
  grind

/--
info: 'Veir.Data.PrimeField.div_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms div_eq_iff

end Prime

end PrimeField

end Veir.Data

end
