module

public import Veir.Data.PrimeField.Basic
public import Veir.Data.PrimeField.Simp
import all Veir.Data.PrimeField.Basic

/-!
# Laws of the prime-field operations on `Fin p`

For `p ≠ 0`, Lean core gives `Fin p` instances of `Lean.Grind.CommRing` and `Lean.Grind.IsCharP`,
and the power lemmas `Fin.pow_zero`, `Fin.pow_succ` and `Fin.val_pow`. This file proves the laws of
`ofInt`, `inv` and `div`.

The `simp` set `prime_field` holds core's `Fin.val_add`, `Fin.val_sub`, `Fin.val_mul`,
`Fin.val_neg'` and `Fin.is_lt`, and the lemmas of this file tagged `prime_field`. Use it as
`simp [prime_field]`, and pass the lemmas to `grind`, for example `grind [ofInt_pow, val_ofInt]`.
-/

public section

/-! # Ring operations on `Fin`, with nothing specific to `PrimeField` -/

namespace Fin

variable {n : Nat} [NeZero n]

attribute [prime_field] val_add val_sub val_mul Fin.val_neg'
attribute [prime_field↓] is_lt

@[prime_field]
theorem ofNat_add_ofNat (x y : Nat) : Fin.ofNat n x + Fin.ofNat n y = Fin.ofNat n (x + y) := by
  simp [Fin.ext_iff, val_add]

@[prime_field]
theorem ofNat_mul_ofNat (x y : Nat) : Fin.ofNat n x * Fin.ofNat n y = Fin.ofNat n (x * y) := by
  simp [Fin.ext_iff, val_mul, Nat.mul_mod]

@[prime_field ←]
theorem ofNat_pow (x k : Nat) : Fin.ofNat n x ^ k = Fin.ofNat n (x ^ k) := by
  simp [Fin.ext_iff, Nat.pow_mod]

@[prime_field↓]
theorem val_ofNat_pow (x k : Nat) : (Fin.ofNat n (x ^ k)).val = x ^ k % n := rfl

end Fin

namespace Veir.Data

open Lean.Grind

/-! # Primality -/

/-- A prime number is coprime to every positive number below it. -/
theorem IsPrime.coprime_of_pos_of_lt {p a : Nat} [IsPrime p] (h0 : 0 < a) (hlt : a < p) :
    Nat.Coprime a p := by
  have := eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right a p)
  have := Nat.le_of_dvd h0 (Nat.gcd_dvd_left a p)
  grind

namespace PrimeField

variable {p : Nat} [NeZero p]

/-! # Integers -/

open Fin.IntCast in
@[grind =]
theorem ofInt_eq_intCast (i : Int) : ofInt p i = (i : Fin p) := by rfl

@[prime_field]
theorem val_ofInt (i : Int) : (ofInt p i).val = (i % p).toNat := by
  rw [ofInt_eq_intCast, Lean.Grind.Fin.val_intCast]

@[simp, grind =]
theorem ofInt_zero : ofInt p 0 = 0 := by simp [Fin.ext_iff, val_ofInt]

theorem ofInt_natCast (n : Nat) : ofInt p n = Fin.ofNat p n := by grind

@[simp, grind =]
theorem ofInt_add_ofInt (i j : Int) : ofInt p i + ofInt p j = ofInt p (i + j) := by
  simp only [ofInt_eq_intCast, Ring.intCast_add]

@[simp, grind =]
theorem ofInt_sub_ofInt (i j : Int) : ofInt p i - ofInt p j = ofInt p (i - j) := by
  simp only [ofInt_eq_intCast, Ring.intCast_sub]

@[simp, grind =]
theorem ofInt_mul_ofInt (i j : Int) : ofInt p i * ofInt p j = ofInt p (i * j) := by
  simp only [ofInt_eq_intCast, Ring.intCast_mul]

@[simp, grind =]
theorem neg_ofInt (i : Int) : -ofInt p i = ofInt p (-i) := by
  simp only [ofInt_eq_intCast, Ring.intCast_neg]

@[prime_field ←]
theorem ofInt_pow (i : Int) (k : Nat) : ofInt p i ^ k = ofInt p (i ^ k) := by
  simp only [ofInt_eq_intCast, Ring.intCast_pow]

@[prime_field↓]
theorem val_ofInt_pow (i : Int) (k : Nat) : (ofInt p (i ^ k)).val = (i ^ k % p).toNat := val_ofInt _

@[prime_field]
theorem ofNat_sub_ofNat (x y : Nat) : Fin.ofNat p x - Fin.ofNat p y = ofInt p (x - y) := by
  rw [← ofInt_natCast, ← ofInt_natCast, ofInt_sub_ofInt]

@[prime_field]
theorem neg_ofNat (x : Nat) : -Fin.ofNat p x = ofInt p (-x) := by rw [← ofInt_natCast, neg_ofInt]

/-! # Inverse and division -/

@[simp, grind =]
theorem inv_zero : inv (0 : Fin p) = 0 := by simp [inv, ofInt, Fin.intCast]

/-- info: 'Veir.Data.PrimeField.inv_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms inv_zero

@[prime_field]
theorem val_inv (a : Fin p) : (inv a).val = ((Nat.extendedGcd a.val p).coeffA % p).toNat := by
  rw [inv, val_ofInt]

@[simp, grind =]
theorem div_eq_mul_inv (a b : Fin p) : div a b = a * inv b := by rw [div]

open Fin.IntCast Fin.NatCast in
/-- For every modulus `p ≠ 0`, `a * inv a` is `Nat.gcd a.val p` reduced modulo `p`. The proof maps
Bézout's identity for `Nat.extendedGcd` into `Fin p`, where the multiple of `p` vanishes. -/
theorem mul_inv_eq_ofNat_gcd (a : Fin p) : a * inv a = Fin.ofNat p (a.val.gcd p) := by
  have hb := congrArg (Int.cast : Int → Fin p) (Nat.extendedGcd_bezout a.val p)
  have ha : ((a.val : Nat) : Fin p) = a := Fin.ofNat_val_eq_self a
  have hp : ((p : Nat) : Fin p) = 0 := Fin.ext (Nat.mod_self p)
  simp only [Ring.intCast_add, Ring.intCast_mul, Ring.intCast_natCast, ha, hp] at hb
  grind [inv]

/-- info: 'Veir.Data.PrimeField.mul_inv_eq_ofNat_gcd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mul_inv_eq_ofNat_gcd

/-- If the representative `a.val` is coprime to the modulus `p`, then `a * inv a = 1`. -/
theorem mul_inv_cancel_of_coprime {a : Fin p} (h : Nat.Coprime a.val p) : a * inv a = 1 := by
  grind [mul_inv_eq_ofNat_gcd]

/-- info: 'Veir.Data.PrimeField.mul_inv_cancel_of_coprime' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mul_inv_cancel_of_coprime

/-- For a prime modulus `p`, every nonzero `a : Fin p` satisfies `a * inv a = 1`. -/
@[simp]
theorem mul_inv_cancel [IsPrime p] {a : Fin p} (h : a ≠ 0) : a * inv a = 1 :=
  mul_inv_cancel_of_coprime <|
    IsPrime.coprime_of_pos_of_lt (Nat.pos_of_ne_zero fun h0 => h (Fin.ext h0)) a.isLt

grind_pattern mul_inv_cancel => inv a

/-- info: 'Veir.Data.PrimeField.mul_inv_cancel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mul_inv_cancel

end PrimeField

end Veir.Data

end
