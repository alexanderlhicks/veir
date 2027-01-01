import Veir.Data.ModArith
import Veir.Passes.ModArithToArith.Proofs

/-!
# Tests of the `mod_arith` semantics and of the `mod_arith` to `arith` lowering theorems

Most lowering tests use `!mod_arith.int<251 : i8>`, computed in `i9` by the identity legalization.
-/

namespace UnitTest.ModArithToArith

open Veir.Data Veir.ModArithToArith

/-! ## Poison operands -/

-- `add`, `sub` and `mul` give poison if an operand is poison. `simp` proves it for `add` and
-- `sub` with their equations.
example (x : LLVM.Int 8) : ModArith.add 251 .poison x = .poison := by simp
example (x : LLVM.Int 8) : ModArith.add 251 x .poison = .poison := by simp
example (x : LLVM.Int 8) : ModArith.sub 251 .poison x = .poison := by simp
example (x : LLVM.Int 8) : ModArith.sub 251 x .poison = .poison := by simp
example (x : LLVM.Int 8) : ModArith.mul 251 .poison x = .poison := by cases x <;> rfl
example (x : LLVM.Int 8) : ModArith.mul 251 x .poison = .poison := by cases x <;> rfl

/-! ## Lowered terms -/

/-- The lowered term of `add_lowering_full` (`reduce`) and `add_lowering_none`. -/
def addLowered (reduce : Bool) (a b : BitVec 8) : LLVM.Int 8 :=
  let sum := LLVM.Int.add (unpack (.val a) 9 (by omega)) (unpack (.val b) 9 (by omega))
  pack (if reduce then LLVM.Int.urem sum (LLVM.Int.constant 9 251) else sum) 8 (by omega)

/-- The lowered term of `sub_lowering_full` (`reduce`) and `sub_lowering_none`. -/
def subLowered (reduce : Bool) (a b : BitVec 8) : LLVM.Int 8 :=
  let difference := LLVM.Int.sub
    (LLVM.Int.add (unpack (.val a) 9 (by omega)) (LLVM.Int.constant 9 251))
    (unpack (.val b) 9 (by omega))
  pack (if reduce then LLVM.Int.urem difference (LLVM.Int.constant 9 251) else difference) 8
    (by omega)

-- The hypotheses of each theorem hold for `q = 251` and `w = 8`. The `add` and `sub` theorems take
-- `s = 8` and `m = 9`, and `constant_lowering` takes `s = 16`. The terms above are the lowered
-- terms of the `add` and `sub` theorems. A subtrahend below 251 gives `hlo`, and with `a < b` it
-- gives `hhi`.
example (a b : BitVec 8) :
    (ModArith.add 251 (.val a) (.val b)).toNat? = (addLowered true a b).toNat? :=
  have ⟨_, hvalue⟩ :=
    add_lowering_full (by decide) (by decide) (by decide) (by decide) (by decide) a b
  hvalue
example (a b : BitVec 8) (hhi : a.toNat + b.toNat < (251 : Int)) :
    (ModArith.add 251 (.val a) (.val b)).toNat? = (addLowered false a b).toNat? :=
  add_lowering_none (by decide) (by decide) (by decide) (by decide) a b hhi
example (a b : BitVec 8) (hb : b.toNat < 251) :
    (ModArith.sub 251 (.val a) (.val b)).toNat? = (subLowered true a b).toNat? :=
  have ⟨_, hvalue⟩ :=
    sub_lowering_full (by decide) (by decide) (by decide) (by decide) (by decide) a b (by omega)
  hvalue
example (a b : BitVec 8) (hab : a.toNat < b.toNat) (hb : b.toNat < 251) :
    (ModArith.sub 251 (.val a) (.val b)).toNat? = (subLowered false a b).toNat? :=
  sub_lowering_none (by decide) (by decide) (by decide) (by decide) a b (by omega) (by omega)
example := constant_lowering (q := 251) (w := 8) (s := 16) (by decide) (by decide) (by decide) 255

/-! ## Boundary values -/

-- `add_lowering_full` has no hypothesis on the operands, so it covers every boundary value.
-- Without reduction, 100 + 150 gives 250, at the bound `q - 1` of `hhi`.
#guard (addLowered false 100 150).toNat? == some 250
-- `sub_lowering_full` covers every subtrahend up to the boundary `b = a + q` of `hlo`.
-- Without reduction, 0 - 1 gives 250, at the bound `q - 1` of `hhi`.
#guard (subLowered false 0 1).toNat? == some 250

/-! ## Hypotheses that the theorems need -/

-- `sub_lowering_full` fails without `hlo`. Modulo 251, `0 - 255` is 247. The lowering computes
-- `(0 + 251) - 255`, which wraps around to 508 in `i9`, and 508 mod 251 = 6.
#guard (ModArith.sub 251 (.val 0#8) (.val 255#8)).toNat? == some 247
#guard (subLowered true 0 255).toNat? == some 6
-- With `pow2-width`, `(0 + 251) - 255` wraps around to 65532 in `i16`, and 65532 mod 251 = 21.
#guard let difference := LLVM.Int.sub (LLVM.Int.add (unpack (.val 0#8) 16 (by omega))
    (LLVM.Int.constant 16 251)) (unpack (.val 255#8) 16 (by omega))
  (pack (LLVM.Int.urem difference (LLVM.Int.constant 16 251)) 8 (by omega)).toNat? == some 21
-- `add_lowering_none` fails without `hhi`. At `a + b = q` the lowering gives `q`, not 0. The
-- sum 250 + 250 = 500 does not fit `i8`, and the truncation with `nuw` gives poison.
#guard (addLowered false 250 1).toNat? == some 251
#guard addLowered false 250 250 == .poison
-- `add_lowering_none` fails without `hqw`. At `w = s = 3`, `m = 4` and `q = 9`, 4 + 4 is 8. The
-- source truncates 8 to 0 in `i3`. The lowering computes 8 in `i4`, and its truncation to `i3`
-- with `nuw` gives poison.
#guard (ModArith.add 9 (.val 4#3) (.val 4#3)).toNat? == some 0
#guard let four := unpack (.val 4#3) 4 (by omega)
  pack (LLVM.Int.add four four) 3 (by omega) == .poison
-- `add_lowering_none` fails without `hws`. At `w = 8`, `s = 4` and `m = 9`, the storage integer
-- of 100 is 100 mod 16 = 4, and the lowering gives 4 + 0 = 4. The source gives 100.
#guard (ModArith.add 251 (.val 100#8) (.val 0#8)).toNat? == some 100
#guard (pack (LLVM.Int.add (unpack (.val 4#4) 9 (by omega)) (unpack (.val 0#4) 9 (by omega))) 4
    (by omega)).toNat? == some 4
-- `sub_lowering_none` fails without `hhi` and without `hlo`. For `a = b` the lowering gives
-- `q`, not 0. For `b = a + q + 4` the wrapped difference 508 does not fit `i8`. The two
-- hypotheses give `0 < q`, so `hq` has no case of its own.
#guard (subLowered false 1 1).toNat? == some 251
#guard subLowered false 0 255 == .poison
-- `add_lowering_full` fails without `hwm`. At `w = s = m = 3` and `q = 7`, the sum 6 + 6 wraps
-- around to 4 in `i3`, and 4 mod 7 = 4. Modulo 7 the source gives 5.
#guard (ModArith.add 7 (.val 6#3) (.val 6#3)).toNat? == some 5
#guard let six := unpack (.val 6#3) 3 (by omega)
  (pack (LLVM.Int.urem (LLVM.Int.add six six) (LLVM.Int.constant 3 7)) 3 (by omega)).toNat? ==
    some 4
-- `sub_lowering_full` fails without `hwm`. At `w = s = m = 3` and `q = 7`, the sum 6 + 7 wraps
-- around to 5 in `i3`, and 5 - 0 = 5. Modulo 7 the source gives 6.
#guard (ModArith.sub 7 (.val 6#3) (.val 0#3)).toNat? == some 6
#guard let six := unpack (.val 6#3) 3 (by omega)
  (pack (LLVM.Int.urem (LLVM.Int.sub (LLVM.Int.add six (LLVM.Int.constant 3 7))
    (unpack (.val 0#3) 3 (by omega))) (LLVM.Int.constant 3 7)) 3 (by omega)).toNat? == some 5
-- `sub_lowering_full` and `sub_lowering_none` fail without `hqw`. At `w = s = 3`, `m = 4` and
-- `q = 9`, 0 - 1 is 8 modulo 9. The source truncates 8 to 0 in `i3`. Both lowerings compute 8 in
-- `i4`, and the truncation to `i3` with `nuw` gives poison.
#guard (ModArith.sub 9 (.val 0#3) (.val 1#3)).toNat? == some 0
#guard let difference := LLVM.Int.sub (LLVM.Int.add (unpack (.val 0#3) 4 (by omega))
    (LLVM.Int.constant 4 9)) (unpack (.val 1#3) 4 (by omega))
  pack (LLVM.Int.urem difference (LLVM.Int.constant 4 9)) 3 (by omega) == .poison &&
    pack difference 3 (by omega) == .poison
-- `sub_lowering_full` fails without `hws`. At `w = 8`, `s = 4` and `m = 9`, the storage integer
-- of 100 is 100 mod 16 = 4, and (4 + 251 - 0) mod 251 = 4. Modulo 251 the source gives 100.
#guard (ModArith.sub 251 (.val 100#8) (.val 0#8)).toNat? == some 100
#guard let difference := LLVM.Int.sub (LLVM.Int.add (unpack (.val 4#4) 9 (by omega))
    (LLVM.Int.constant 9 251)) (unpack (.val 0#4) 9 (by omega))
  (pack (LLVM.Int.urem difference (LLVM.Int.constant 9 251)) 4 (by omega)).toNat? == some 4
-- `sub_lowering_none` fails without `hws`. With the same widths, the storage integers of 100 and
-- 101 are 4 and 5. The lowering computes 4 + 251 - 5 = 250, and its truncation to `i4` with `nuw`
-- gives poison. Modulo 251 the source gives 250.
#guard (ModArith.sub 251 (.val 100#8) (.val 101#8)).toNat? == some 250
#guard pack (LLVM.Int.sub (LLVM.Int.add (unpack (.val 4#4) 9 (by omega))
    (LLVM.Int.constant 9 251)) (unpack (.val 5#4) 9 (by omega))) 4 (by omega) == .poison
-- The divisor conjunct of the theorems with full reduction fails without `hq`, and without the
-- bound `q < 2 ^ m` that `hqw` and `hwm` give: 512 = 2 ^ 9 wraps around to 0 in `i9`.
#guard LLVM.Int.isUnsignedDivisionUB (LLVM.Int.constant 9 0)
#guard LLVM.Int.isUnsignedDivisionUB (LLVM.Int.constant 9 512)
-- `constant_lowering` fails without `hq`. With `q = 0`, both sides keep the constant 8, which
-- truncates to 0 in `i3` and fits `i4`.
#guard (LLVM.Int.constant 3 (ModArith.constant 0 8)).toNat? == some 0
#guard (LLVM.Int.constant 4 (8 % 0)).toNat? == some 8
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
example {w : Nat} {q : Int} (hq : 0 < q) (hqw : q < 2 ^ w) (a b : BitVec w)
    (hlo : b.toNat ≤ a.toNat + q) :=
  sub_lowering_full hq hqw (Nat.le_nextPowerOfTwo w) (Nat.nextPowerOfTwo_le
    (Nat.le_trans (Nat.le_succ w) (Nat.le_nextPowerOfTwo _)) (Nat.isPowerOfTwo_nextPowerOfTwo _))
    (Nat.le_nextPowerOfTwo (w + 1)) a b hlo
-- With `s = m`, as for `w = 3` and `s = m = 4`, an out-of-range result in `none` mode is a value
-- at or above `q`, not poison. For `q = 5`, 4 + 4 lowers to 8, and the source gives 3.
#guard (ModArith.add 5 (.val 4#3) (.val 4#3)).toNat? == some 3
#guard let four := unpack (.val 4#4) 4 (by omega)
  (pack (LLVM.Int.add four four) 4 (by omega)).toNat? == some 8

end UnitTest.ModArithToArith
