module

public import Veir.Data.BinaryField.Basic
import all Veir.Data.BinaryField.Basic

/-!
# Lemmas about the binary-field operations

The lemmas hold for every width `n` and every modulus `x^n + f`, irreducible or not.

* The operations have boundary equations such as `zero_mul`, `one_mul`, `pow_zero` and
  `inv_zero`, and the recursions `mulPoly'` and `pow'` have their unfolding equations.
* `add` and `mul f` are commutative and associative, and `mul f` distributes over `add`:
  `add_comm`, `add_assoc`, `mul_comm`, `mul_assoc`, `mul_xor` and `xor_mul`. The sum appears as
  `^^^` in the laws of `mul f`, which is the form `add_eq_xor` gives it under `simp` and `grind`.
* `square_xor` is the Frobenius law: squaring is additive.
* `getLsbD_clmul` gives each coefficient of the carry-less product as a parity.

`grind` rewrites with `mul_xor`, `xor_mul` and `square_xor`, which carry `@[grind =]`. For
commutativity and associativity, `mul f` has `Std.Commutative` and `Std.Associative` instances,
which `grind` and `ac_rfl` use. None of these laws is a `simp` lemma. `grind` proves the
Frobenius law as `square f (a ^^^ b) = square f a ^^^ square f b`, but not as
`mul f (a ^^^ b) (a ^^^ b) = mul f a a ^^^ mul f b b`. Rewrite the second form with
`← square_eq_mul` first.

The laws of `mul f` rest on three facts about `mulPoly f p`: it is additive
(`mulPoly_xor`), it commutes with `mulX f` (`mulPoly_mulX`), and so it commutes with
`mulPoly f q` (`mulPoly_comm`). With `mul_one`, `mulPoly_comm` gives `mul_comm` and `mul_assoc`.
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

/-- The sum is commutative. -/
theorem add_comm (a b : BitVec n) : add a b = add b a := by
  simp only [add_eq_xor, BitVec.xor_comm a b]

/--
info: 'Veir.Data.BinaryField.add_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms add_comm

/-- The sum is associative. -/
theorem add_assoc (a b c : BitVec n) : add (add a b) c = add a (add b c) := by
  simp only [add_eq_xor, BitVec.xor_assoc]

/--
info: 'Veir.Data.BinaryField.add_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms add_assoc

/-! # `mulX` -/

@[simp, grind =]
theorem mulX_zero (f : BitVec n) : mulX f 0#n = 0#n := by
  simp [mulX]

@[simp, grind =]
theorem zero_mulX (a : BitVec n) : mulX 0#n a = a <<< 1 := by
  simp [mulX]

theorem mulX_xor (f a b : BitVec n) : mulX f (a ^^^ b) = mulX f a ^^^ mulX f b := by
  grind [mulX]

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

theorem mulPoly_xor (f a b : BitVec n) (p : BitVec m) :
    mulPoly f p (a ^^^ b) = mulPoly f p a ^^^ mulPoly f p b := by
  suffices h : ∀ k (q : BitVec m), mulPoly' f (a ^^^ b) k q = mulPoly' f a k q ^^^ mulPoly' f b k q
    from h m p
  intro k
  induction k with
  | zero => simp
  | succ k ih => grind [mulX_xor]

theorem mulPoly_mulX (f a : BitVec n) (p : BitVec m) :
    mulPoly f p (mulX f a) = mulX f (mulPoly f p a) := by
  suffices h : ∀ k (q : BitVec m), mulPoly' f (mulX f a) k q = mulX f (mulPoly' f a k q) from h m p
  intro k
  induction k with
  | zero => simp
  | succ k ih => grind [mulX_xor]

/-- The products with two polynomials commute. -/
theorem mulPoly_comm {l : Nat} (f a : BitVec n) (p : BitVec m) (q : BitVec l) :
    mulPoly f p (mulPoly f q a) = mulPoly f q (mulPoly f p a) := by
  suffices h : ∀ k (r : BitVec m),
      mulPoly' f (mulPoly f q a) k r = mulPoly f q (mulPoly' f a k r) from h m p
  intro k
  induction k with
  | zero => simp
  | succ k ih => grind [mulPoly_xor, mulPoly_mulX]

/--
Bit `i` of the product of `1#n` and the `k ≤ n` lowest coefficients of `p` is bit `i` of `p` if
`i < k`, and `false` otherwise.
-/
theorem getLsbD_mulPoly'_one_left_of_le (f : BitVec n) (p : BitVec m) (k i : Nat) (h : k ≤ n) :
    (mulPoly' f 1#n k p).getLsbD i = (decide (i < k) && p.getLsbD i) := by
  induction k generalizing p i with
  | zero => simp
  | succ k ih =>
    have hmsb : (mulPoly' f 1#n k (p >>> 1)).msb = false := by
      grind [BitVec.msb_eq_getLsbD_last]
    rw [mulPoly'_succ, mulX, hmsb, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
      BitVec.getLsbD_shiftLeft, ih _ _ (by omega)]
    grind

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

@[simp, grind =]
theorem mul_one (f a : BitVec n) : mul f a 1#n = a := by
  apply BitVec.eq_of_getLsbD_eq
  grind [mul, mulPoly, getLsbD_mulPoly'_one_left_of_le]

/-- The product distributes over a sum in the right factor. -/
@[grind =]
theorem mul_xor (f a b c : BitVec n) : mul f a (b ^^^ c) = mul f a b ^^^ mul f a c := by
  simp only [mul, mulPoly_xor]

/--
info: 'Veir.Data.BinaryField.mul_xor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mul_xor

theorem mul_left_comm (f a b c : BitVec n) : mul f a (mul f b c) = mul f b (mul f a c) := by
  simp only [mul, mulPoly_comm f c a b]

/-- The product is commutative. -/
theorem mul_comm (f a b : BitVec n) : mul f a b = mul f b a := by
  have h := mul_left_comm f a b 1#n
  rwa [mul_one, mul_one] at h

/--
info: 'Veir.Data.BinaryField.mul_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mul_comm

/-- The product is associative. -/
theorem mul_assoc (f a b c : BitVec n) : mul f (mul f a b) c = mul f a (mul f b c) := by
  rw [mul_comm f (mul f a b) c, mul_left_comm, mul_comm f c b]

/--
info: 'Veir.Data.BinaryField.mul_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mul_assoc

instance (f : BitVec n) : Std.Commutative (mul f) := ⟨mul_comm f⟩

instance (f : BitVec n) : Std.Associative (mul f) := ⟨mul_assoc f⟩

/-- The product distributes over a sum in the left factor. -/
@[grind =]
theorem xor_mul (f a b c : BitVec n) : mul f (a ^^^ b) c = mul f a c ^^^ mul f b c := by
  rw [mul_comm, mul_xor, mul_comm f c a, mul_comm f c b]

/--
info: 'Veir.Data.BinaryField.xor_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms xor_mul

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

/-- The Frobenius law: squaring is additive. -/
@[grind =]
theorem square_xor (f a b : BitVec n) : square f (a ^^^ b) = square f a ^^^ square f b := by
  simp only [square, mul_xor, xor_mul, mul_comm f b a]
  ext i
  simp

/--
info: 'Veir.Data.BinaryField.square_xor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms square_xor

/-! # `clmul` and `reduce` -/

@[simp, grind =]
theorem zero_clmul (a : BitVec n) : clmul 0#n a = 0#(2 * n) := by
  simp only [clmul, zero_mulPoly]

@[simp, grind =]
theorem clmul_zero (a : BitVec n) : clmul a 0#n = 0#(2 * n) := by
  simp only [clmul, BitVec.setWidth_zero, mulPoly_zero]

/--
Bit `j` of the product of `a` and the `k` lowest coefficients of `p` modulo `x^w` is `false` if
`w ≤ j`. Otherwise it is the parity of the number of positions `i ≤ j` with `i < k` at which
bit `i` of `p` and bit `j - i` of `a` are both set.
-/
theorem getLsbD_zero_mulPoly' {w : Nat} (a : BitVec w) (k : Nat) (p : BitVec m) (j : Nat) :
    (mulPoly' 0#w a k p).getLsbD j =
      (decide (j < w) && decide (((List.range (j + 1)).countP fun i =>
        decide (i < k) && p.getLsbD i && a.getLsbD (j - i)) % 2 = 1)) := by
  induction k generalizing p j with
  | zero => simp
  | succ k ih =>
    rw [mulPoly'_succ, BitVec.getLsbD_xor, zero_mulX, BitVec.getLsbD_shiftLeft]
    cases j with
    | zero => grind
    | succ j =>
      rw [Nat.add_sub_cancel, ih, List.range_succ_eq_map (n := j + 1), List.countP_cons,
        List.countP_map]
      simp only [Function.comp_def, Nat.succ_eq_add_one, Nat.add_lt_add_iff_right,
        Nat.add_sub_add_right, BitVec.getLsbD_ushiftRight, Nat.add_comm 1]
      grind

/--
Bit `k` of the carry-less product is the parity of the number of positions `i ≤ k` at which bit
`i` of `a` and bit `k - i` of `b` are both set.
-/
theorem getLsbD_clmul (a b : BitVec n) (k : Nat) :
    (clmul a b).getLsbD k =
      decide (((List.range (k + 1)).countP fun i => a.getLsbD i && b.getLsbD (k - i)) % 2 = 1) := by
  have hg : ((List.range (k + 1)).countP fun i =>
      decide (i < n) && a.getLsbD i && (b.setWidth (2 * n)).getLsbD (k - i)) =
      (List.range (k + 1)).countP fun i => a.getLsbD i && b.getLsbD (k - i) := by
    apply List.countP_congr
    grind
  simp only [clmul, mulPoly, getLsbD_zero_mulPoly', hg]
  by_cases hk : k < 2 * n
  · simp [hk]
  · have : ∀ i, (a.getLsbD i && b.getLsbD (k - i)) = false := by grind
    simp [hk, this]

/--
info: 'Veir.Data.BinaryField.getLsbD_clmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms getLsbD_clmul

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
