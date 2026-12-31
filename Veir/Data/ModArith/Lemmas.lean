module

public import Veir.Data.ModArith.Basic
import Veir.Data.LLVM.Int.Lemmas
import all Veir.Data.LLVM.Int.Basic

public section

/-!
# Lemmas about the `mod_arith` semantics

The equations of `add` on a poison operand, and its unsigned value on two values. The value lemma
takes a modulus `0 < n < 2 ^ w`, the condition that the verifier checks for a `mod_arith` type.
The value it gives is not poison and is below `n`.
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

end Veir.Data.ModArith

end
