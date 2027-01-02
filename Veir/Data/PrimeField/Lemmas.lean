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

The section on powers in `Fin r` proves facts for `IsPrime.of_pocklington`: the exponents `m` with
`y ^ m = 1` are closed under `Nat.gcd`, and for `1 < r` the least positive one is below `r`.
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

/-! # Powers in `Fin r`, with nothing specific to `PrimeField` -/

namespace Fin

open Lean.Grind

/-- A power to a product is a power of a power. -/
protected theorem pow_mul {r : Nat} (a : Fin r) (k m : Nat) : a ^ (k * m) = (a ^ k) ^ m := by
  simp [Fin.ext_iff, Nat.pow_mul, Nat.pow_mod]

variable {r : Nat} [NeZero r] {y : Fin r}

/-- The exponents that send `y` to 1 are closed under `Nat.gcd`. -/
theorem pow_gcd_eq_one {m n : Nat} (hm : y ^ m = 1) (hn : y ^ n = 1) : y ^ Nat.gcd m n = 1 := by
  induction m, n using Nat.gcd.induction with
  | H0 n => rwa [Nat.gcd_zero_left]
  | H1 m n _ ih =>
    rw [Nat.gcd_rec]
    refine ih ?_ hm
    rw [← Nat.div_add_mod n m, Semiring.pow_add, Fin.pow_mul, hm, Semiring.one_pow] at hn
    grind

/-- Let `y ^ m = 1` in `Fin r` with `1 < r`, and let no positive exponent below `m` send `y` to 1.
Then `0` and the powers `y ^ i` for `i < m` are `m + 1` distinct elements of `Fin r`, so `m < r`. -/
theorem lt_of_pow_eq_one_of_forall_pow_ne_one (hr : 1 < r) {m : Nat} (hy : y ^ m = 1)
    (hmin : ∀ d, 0 < d → d < m → y ^ d ≠ 1) : m < r := by
  -- `y ^ i` is a unit, with inverse `y ^ (m - i)`
  have unit (i : Nat) (hi : i ≤ m) : y ^ i * y ^ (m - i) = 1 := by
    rw [← Semiring.pow_add, Nat.add_sub_cancel' hi, hy]
  have h01 : (0 : Fin r) ≠ 1 := by grind [Fin.zero_eq_one_iff]
  let l : List (Fin r) := 0 :: (List.range m).map (y ^ ·)
  have hl : l.Nodup := by
    refine List.nodup_cons.mpr ⟨fun h0 => ?_, ?_⟩
    · obtain ⟨i, hi, hyi⟩ := List.mem_map.mp h0
      grind
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      refine List.pairwise_lt_range.imp_of_mem fun {i j} _ hj hij h => ?_
      have : y ^ j = y ^ i * y ^ (j - i) := by
        rw [← Semiring.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hij)]
      exact hmin (j - i) (by omega) (by grind) (by grind)
  have := hl.length_le_of_subset (l₂ := List.finRange r) fun x _ => List.mem_finRange x
  simp only [l, List.length_cons, List.length_map, List.length_range, List.length_finRange] at this
  omega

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
