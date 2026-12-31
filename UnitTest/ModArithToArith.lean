import Veir.Data.ModArith

/-!
# Tests of the `mod_arith` semantics
-/

namespace UnitTest.ModArithToArith

open Veir.Data

/-! ## Poison operands -/

-- `add`, `sub` and `mul` give poison if an operand is poison. `simp` proves it for `add` with its
-- equations.
example (x : LLVM.Int 8) : ModArith.add 251 .poison x = .poison := by simp
example (x : LLVM.Int 8) : ModArith.add 251 x .poison = .poison := by simp
example (x : LLVM.Int 8) : ModArith.sub 251 .poison x = .poison := by cases x <;> rfl
example (x : LLVM.Int 8) : ModArith.sub 251 x .poison = .poison := by cases x <;> rfl
example (x : LLVM.Int 8) : ModArith.mul 251 .poison x = .poison := by cases x <;> rfl
example (x : LLVM.Int 8) : ModArith.mul 251 x .poison = .poison := by cases x <;> rfl

end UnitTest.ModArithToArith
