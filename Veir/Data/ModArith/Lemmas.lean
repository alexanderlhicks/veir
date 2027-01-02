module

public import Veir.Data.ModArith.Basic
import Veir.Data.LLVM.Int.Lemmas
import all Veir.Data.LLVM.Int.Basic

public section

/-!
# Lemmas about the `mod_arith` semantics

The equations of `add`, `sub` and `mul` on a poison operand, and their unsigned values on two
values. The value lemmas take a modulus `0 < n < 2 ^ w`, the condition that the verifier checks for
a `mod_arith` type. The values they give are not poison and are below `n`. The value lemma of `sub`
gives `(a + n - b) % n` in the natural numbers, and takes `b ≤ a + n` for this subtraction.
-/

namespace Veir.Data.ModArith

variable {w n : Nat} {modulus : Int}

/-! ## add -/

@[simp, grind =]
theorem poison_add (x : LLVM.Int w) : add modulus .poison x = .poison := by
  simp [add, LLVM.Int.toNat?]

@[simp, grind =]
theorem add_poison (x : LLVM.Int w) : add modulus x .poison = .poison := by
  cases x <;> simp [add, LLVM.Int.toNat?]

/-- `add` of two values has the unsigned value `(a + b) % n`. -/
theorem toNat?_add_val (hn : 0 < n) (hnw : n < 2 ^ w) (a b : BitVec w) :
    (add (n : Int) (.val a) (.val b)).toNat? = some ((a.toNat + b.toNat) % n) := by
  have := Nat.mod_lt (a.toNat + b.toNat) hn
  simp only [add, LLVM.Int.toNat?, ← Int.natCast_add, ← Int.natCast_emod]
  exact LLVM.Int.toNat?_constant_of_lt (by omega)

/-! ## sub -/

@[simp, grind =]
theorem poison_sub (x : LLVM.Int w) : sub modulus .poison x = .poison := by
  simp [sub, LLVM.Int.toNat?]

@[simp, grind =]
theorem sub_poison (x : LLVM.Int w) : sub modulus x .poison = .poison := by
  cases x <;> simp [sub, LLVM.Int.toNat?]

/-- `sub` of two values with `b ≤ a + n` has the unsigned value `(a + n - b) % n`. -/
theorem toNat?_sub_val (hn : 0 < n) (hnw : n < 2 ^ w) (a b : BitVec w)
    (hb : b.toNat ≤ a.toNat + n) :
    (sub (n : Int) (.val a) (.val b)).toNat? = some ((a.toNat + n - b.toNat) % n) := by
  have := Nat.mod_lt (a.toNat + n - b.toNat) hn
  have h : (Int.ofNat a.toNat - (b.toNat : Int)) % (n : Int) =
      ((a.toNat + n - b.toNat) % n : Nat) := by
    rw [Int.ofNat_eq_natCast, Int.natCast_emod, ← Int.add_emod_right]
    congr 1
    omega
  simp only [sub, LLVM.Int.toNat?, h]
  exact LLVM.Int.toNat?_constant_of_lt (by omega)

/-! ## mul -/

@[simp, grind =]
theorem poison_mul (x : LLVM.Int w) : mul modulus .poison x = .poison := by
  simp [mul, LLVM.Int.toNat?]

@[simp, grind =]
theorem mul_poison (x : LLVM.Int w) : mul modulus x .poison = .poison := by
  cases x <;> simp [mul, LLVM.Int.toNat?]

/-- `mul` of two values has the unsigned value `(a * b) % n`. -/
theorem toNat?_mul_val (hn : 0 < n) (hnw : n < 2 ^ w) (a b : BitVec w) :
    (mul (n : Int) (.val a) (.val b)).toNat? = some ((a.toNat * b.toNat) % n) := by
  have := Nat.mod_lt (a.toNat * b.toNat) hn
  simp only [mul, LLVM.Int.toNat?, ← Int.natCast_mul, ← Int.natCast_emod]
  exact LLVM.Int.toNat?_constant_of_lt (by omega)

end Veir.Data.ModArith

end
