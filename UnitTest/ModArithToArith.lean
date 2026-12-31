import Veir.Data.ModArith
import Veir.Passes.ModArithToArith.Proofs

/-!
# Tests of the `mod_arith` semantics and of the `mod_arith` to `arith` lowering theorems

Most lowering tests use `!mod_arith.int<251 : i8>`, computed in `i9` by the identity legalization.
-/

namespace UnitTest.ModArithToArith

open Veir.Data Veir.ModArithToArith

/-! ## Poison operands -/

-- `add`, `sub` and `mul` give poison if an operand is poison. `simp` proves it for `add` with its
-- equations.
example (x : LLVM.Int 8) : ModArith.add 251 .poison x = .poison := by simp
example (x : LLVM.Int 8) : ModArith.add 251 x .poison = .poison := by simp
example (x : LLVM.Int 8) : ModArith.sub 251 .poison x = .poison := by cases x <;> rfl
example (x : LLVM.Int 8) : ModArith.sub 251 x .poison = .poison := by cases x <;> rfl
example (x : LLVM.Int 8) : ModArith.mul 251 .poison x = .poison := by cases x <;> rfl
example (x : LLVM.Int 8) : ModArith.mul 251 x .poison = .poison := by cases x <;> rfl

/-! ## Lowered terms -/

/-- The lowered term of `add_lowering_full` (`reduce`) and `add_lowering_none`. -/
def addLowered (reduce : Bool) (a b : BitVec 8) : LLVM.Int 8 :=
  let sum := LLVM.Int.add (unpack (.val a) 9 (by omega)) (unpack (.val b) 9 (by omega))
  pack (if reduce then LLVM.Int.urem sum (LLVM.Int.constant 9 251) else sum) 8 (by omega)

-- The hypotheses of each theorem hold for `q = 251` and `w = 8`, with `s = 8` and `m = 9` for the
-- `add` theorems and `s = 16` for `constant_lowering`. The term above is the lowered term of the
-- `add` theorems.
example (a b : BitVec 8) :
    (ModArith.add 251 (.val a) (.val b)).toNat? = (addLowered true a b).toNat? :=
  (add_lowering_full (by decide) (by decide) (by decide) (by decide) (by decide) a b).2
example (a b : BitVec 8) (hhi : a.toNat + b.toNat < (251 : Int)) :
    (ModArith.add 251 (.val a) (.val b)).toNat? = (addLowered false a b).toNat? :=
  add_lowering_none (by decide) (by decide) (by decide) (by decide) a b hhi
example := constant_lowering (q := 251) (w := 8) (s := 16) (by decide) (by decide) (by decide) 255

/-! ## Boundary values -/

-- `add_lowering_full` has no hypothesis on the operands, so it covers every boundary value.
-- Without reduction, 100 + 150 gives 250, at the bound `q - 1` of `hhi`.
#guard (addLowered false 100 150).toNat? == some 250

/-! ## Hypotheses that the theorems need -/

-- `add_lowering_none` fails without `hhi`. At `a + b = q` the lowering gives `q`, not 0. The
-- sum 250 + 250 = 500 does not fit `i8`, and the truncation with `nuw` gives poison.
#guard (addLowered false 250 1).toNat? == some 251
#guard addLowered false 250 250 == .poison
-- `add_lowering_full` fails without `hwm`. At `w = s = m = 3` and `q = 7`, the sum 6 + 6 wraps
-- around to 4 in `i3`, and 4 mod 7 = 4. Modulo 7 the source gives 5.
#guard (ModArith.add 7 (.val 6#3) (.val 6#3)).toNat? == some 5
#guard let six := unpack (.val 6#3) 3 (by omega)
  (pack (LLVM.Int.urem (LLVM.Int.add six six) (LLVM.Int.constant 3 7)) 3 (by omega)).toNat? ==
    some 4
-- The divisor conjunct of `add_lowering_full` fails without `hq`, and without the bound
-- `q < 2 ^ m` that `hqw` and `hwm` give: 512 = 2 ^ 9 wraps around to 0 in `i9`.
#guard LLVM.Int.isUnsignedDivisionUB (LLVM.Int.constant 9 0)
#guard LLVM.Int.isUnsignedDivisionUB (LLVM.Int.constant 9 512)
-- `constant_lowering` fails without `hqw`. With `w = 3` and `q = 9`, the constant 8 truncates to 0.
#guard (LLVM.Int.constant 3 (ModArith.constant 9 8)).toNat? == some 0
#guard (LLVM.Int.constant 4 (8 % 9)).toNat? == some 8
-- `constant_lowering` fails without `hws`. With `w = 8` and `s = 4`, the lowering gives 250 mod 16.
#guard (LLVM.Int.constant 8 (ModArith.constant 251 250)).toNat? == some 250
#guard (LLVM.Int.constant 4 (250 % 251)).toNat? == some 10

/-! ## Width legalization with `pow2-width` -/

-- The width hypotheses hold for every `w` with `s = w.nextPowerOfTwo` and
-- `m = (w + 1).nextPowerOfTwo`. These widths are equal unless `w` is a power of two.
example {w : Nat} {q : Int} (hq : 0 < q) (hqw : q < 2 ^ w) (a b : BitVec w) :=
  add_lowering_full hq hqw (Nat.le_nextPowerOfTwo w) (Nat.nextPowerOfTwo_le
    (Nat.le_trans (Nat.le_succ w) (Nat.le_nextPowerOfTwo _)) (Nat.isPowerOfTwo_nextPowerOfTwo _))
    (Nat.le_nextPowerOfTwo (w + 1)) a b
-- With `s = m`, as for `w = 3` and `s = m = 4`, an out-of-range result in `none` mode is a value
-- at or above `q`, not poison. For `q = 5`, 4 + 4 lowers to 8, and the source gives 3.
#guard (ModArith.add 5 (.val 4#3) (.val 4#3)).toNat? == some 3
#guard let four := unpack (.val 4#4) 4 (by omega)
  (pack (LLVM.Int.add four four) 4 (by omega)).toNat? == some 8

end UnitTest.ModArithToArith
