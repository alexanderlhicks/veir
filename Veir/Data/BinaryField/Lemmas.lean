module

public import Veir.Data.BinaryField.Basic
import all Veir.Data.BinaryField.Basic

/-!
# Lemmas about the binary-field operations

The lemmas hold for every width `n` and every modulus `x^n + f`, irreducible or not.

* The operations have boundary equations such as `zero_mul`, `one_mul`, `pow_zero` and
  `inv_zero`, and the recursions `mulPoly'` and `pow'` have their unfolding equations.
-/

public section

namespace Veir.Data.BinaryField

variable {n m : Nat}

/-! # `add` -/

/-- The sum is the bitwise exclusive or. -/
@[simp, grind =]
theorem add_eq_xor (a b : BitVec n) : add a b = a ^^^ b := by rfl

/--
info: 'Veir.Data.BinaryField.add_eq_xor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms add_eq_xor

/-! # `mulX` -/

@[simp, grind =]
theorem mulX_zero (f : BitVec n) : mulX f 0#n = 0#n := by
  simp [mulX]

@[simp, grind =]
theorem zero_mulX (a : BitVec n) : mulX 0#n a = a <<< 1 := by
  simp [mulX]

/-! # `mulPoly` -/

@[simp, grind =]
theorem mulPoly'_zero (f a : BitVec n) (p : BitVec m) : mulPoly' f a 0 p = 0#n := by rfl

@[simp, grind =]
theorem mulPoly'_succ (f a : BitVec n) (k : Nat) (p : BitVec m) :
    mulPoly' f a (k + 1) p =
      (if p.getLsbD 0 then a else 0#n) ^^^ mulX f (mulPoly' f a k (p >>> 1)) := by rfl

@[simp, grind =]
theorem mulPoly'_zero_right (f a : BitVec n) (k : Nat) : mulPoly' f a k 0#m = 0#n := by
  induction k with
  | zero => rfl
  | succ k ih => simp [mulPoly'_succ, ih]

@[simp, grind =]
theorem zero_mulPoly (f a : BitVec n) : mulPoly f 0#m a = 0#n := by
  simp only [mulPoly, mulPoly'_zero_right]

@[simp, grind =]
theorem mulPoly_zero (f : BitVec n) (p : BitVec m) : mulPoly f p 0#n = 0#n := by
  suffices h : ∀ k (q : BitVec m), mulPoly' f 0#n k q = 0#n from h m p
  intro k
  induction k with
  | zero => intro q; rfl
  | succ k ih => intro q; simp [mulPoly'_succ, ih]

theorem one_mulPoly (f a : BitVec n) (h : 0 < m) : mulPoly f 1#m a = a := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have : (1#(m + 1)) >>> 1 = 0#(m + 1) := by
    apply BitVec.eq_of_getLsbD_eq
    simp
  simp [mulPoly, mulPoly'_succ, this]

/-! # `mul` -/

/-- `0#n` absorbs the product on the left. -/
@[simp, grind =]
theorem zero_mul (f a : BitVec n) : mul f 0#n a = 0#n := by
  simp only [mul, zero_mulPoly]

/--
info: 'Veir.Data.BinaryField.zero_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms zero_mul

@[simp, grind =]
theorem mul_zero (f a : BitVec n) : mul f a 0#n = 0#n := by simp only [mul, mulPoly_zero]

/-- `1#n` is a left identity of the product. -/
@[simp, grind =]
theorem one_mul (f a : BitVec n) : mul f 1#n a = a := by
  cases n with
  | zero => simp [BitVec.of_length_zero]
  | succ n => simp only [mul, one_mulPoly f a (Nat.succ_pos n)]

/--
info: 'Veir.Data.BinaryField.one_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms one_mul

/-! # `square` -/

/-- The square is the product of an element and itself. -/
@[grind =]
theorem square_eq_mul (f a : BitVec n) : square f a = mul f a a := by rfl

/--
info: 'Veir.Data.BinaryField.square_eq_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms square_eq_mul

@[simp, grind =]
theorem square_zero (f : BitVec n) : square f 0#n = 0#n := by rw [square_eq_mul, zero_mul]

@[simp, grind =]
theorem square_one (f : BitVec n) : square f 1#n = 1#n := by rw [square_eq_mul, one_mul]

/-! # `clmul` and `reduce` -/

@[simp, grind =]
theorem zero_clmul (a : BitVec n) : clmul 0#n a = 0#(2 * n) := by
  simp only [clmul, zero_mulPoly]

@[simp, grind =]
theorem clmul_zero (a : BitVec n) : clmul a 0#n = 0#(2 * n) := by
  simp only [clmul, BitVec.setWidth_zero, mulPoly_zero]

@[simp, grind =]
theorem reduce_zero (f : BitVec n) : reduce f 0#m = 0#n := by
  simp only [reduce, zero_mulPoly]

/-! # `pow` and `inv` -/

@[simp, grind =]
theorem pow'_zero (f a : BitVec n) (e : Nat) : pow' f a 0 e = 1#n := by rfl

@[simp, grind =]
theorem pow'_succ (f a : BitVec n) (k e : Nat) :
    pow' f a (k + 1) e =
      if e % 2 = 1 then mul f (square f (pow' f a k (e / 2))) a
      else square f (pow' f a k (e / 2)) := by
  simp only [pow']

/-- The power with exponent `0` is `1#n`, for every element, `0#n` included. -/
@[simp, grind =]
theorem pow_zero (f a : BitVec n) : pow f a 0 = 1#n := by
  simp [pow, pow'_succ, square_eq_mul]

/--
info: 'Veir.Data.BinaryField.pow_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms pow_zero

/-- `inv` maps `0#n` to `0#n`. -/
@[simp, grind =]
theorem inv_zero (f : BitVec n) : inv f 0#n = 0#n := by
  simp [inv]

/--
info: 'Veir.Data.BinaryField.inv_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms inv_zero

/-- `inv f a` is the power `a ^ (2 ^ n - 2)` for every `a ≠ 0#n`. -/
theorem inv_of_ne_zero (f : BitVec n) {a : BitVec n} (h : a ≠ 0#n) :
    inv f a = pow f a (2 ^ n - 2) := by
  simp [inv, h]

/--
info: 'Veir.Data.BinaryField.inv_of_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms inv_of_ne_zero

end Veir.Data.BinaryField

end
