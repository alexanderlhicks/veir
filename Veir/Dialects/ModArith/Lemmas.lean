module

public import Veir.Interpreter.Basic
import Veir.Data.LLVM.Int.Lemmas
import all Veir.Dialects.ModArith.OpInfo
import all Veir.Data.Felt

/-!
# Field arithmetic of `mod_arith` on integer constants

The theorems of this file evaluate `mod_arith.constant`, `add`, `sub` and `mul` on integer
constants to the field operations of `Veir.Data.FeltSemantics`. In a named field of prime `p`,
`felt.const` returns `FeltSemantics.reduce p` of its value. `felt.add`, `sub`, `mul` and `neg`
return `FeltSemantics.add p`, `sub p`, `mul p` and `neg p` of their operands. `mod_arith` has no
negation, so the theorem for `neg p` is about `mod_arith.sub` with the left operand zero.

Let `p` be a natural number and `storage` an integer type of width `w` and of any signedness. On
the result type `!mod_arith.int<p : storage>`, each operation returns `LLVM.Int.constant w` of
the `FeltSemantics` result. `mod_arith.constant` takes the attribute `FeltSemantics.reduce p c`
of type `storage`, for any `c : Int`. `add`, `sub` and `mul` take `LLVM.Int.constant w lhs` and
`LLVM.Int.constant w rhs` with `lhs < 2 ^ w` and `rhs < 2 ^ w`, and `sub` also needs `0 < p`.

Apart from `0 < p`, the theorems do not need the conditions of the `mod_arith` verifier, which
rejects a type with `p = 0` or `2 ^ w ≤ p`. For `2 ^ w < p` the equations still hold, but
`LLVM.Int.constant w` keeps the `FeltSemantics` result only modulo `2 ^ w`. If `0 < p ≤ 2 ^ w`,
that result is below `2 ^ w`, so the integer constant determines it.

The cast equation `interpretOp'_unrealized_conversion_cast_modArith_felt` needs `p < 2 ^ w` and
`FeltSemantics.smallPrime? fieldType = some p`. The second condition holds for BabyBear,
KoalaBear, Mersenne31 and Goldilocks, the named fields whose prime is below `2 ^ 64`. Then a cast
of the field element `value` of `fieldType` to `!mod_arith.int<p : storage>` returns
`LLVM.Int.constant w value`.
-/

public section

namespace Veir

open Veir.Data

variable {p lhs rhs value : Nat} {storage : IntegerType} {memory : MemoryState}
  {blockOperands : Array BlockPtr} {layout : DataLayout}

/- The simp set evaluates the interpreter of each operation to its value in `Veir.Data.ModArith`
and reads its result type, which the statements keep in the form `TypeAttr.of`. -/
attribute [local simp] interpretOp' ModArith.interpretOp' ModArith.binaryOperands
  Attribute.of_def
attribute [-simp] Attribute.modArithType_eq_of

/--
`mod_arith.constant` with the attribute `FeltSemantics.reduce p c` of type `storage` returns the
integer constant of that value at the width of `storage`.
-/
theorem interpretOp'_mod_arith_constant_reduce (c : Int) :
    interpretOp' (.mod_arith .constant)
        (⟨⟨FeltSemantics.reduce p c, storage⟩⟩ : ModArithConstantProperties)
        #[.of ModArithType ⟨⟨p, storage⟩⟩] #[] blockOperands memory layout =
      .ok (#[.int storage.bitwidth
        (LLVM.Int.constant storage.bitwidth (FeltSemantics.reduce p c))], memory, none) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [Data.ModArith.constant]
  · simp [Data.ModArith.constant, FeltSemantics.reduce,
      Int.toNat_of_nonneg (Int.emod_nonneg c (b := p) (by omega))]

/--
info: 'Veir.interpretOp'_mod_arith_constant_reduce' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms interpretOp'_mod_arith_constant_reduce

/--
`mod_arith.add` on the integer constants of `lhs` and `rhs`, both below `2 ^ storage.bitwidth`,
returns the integer constant of their sum modulo `p`.
-/
theorem interpretOp'_mod_arith_add_constant_of_lt
    (hlhs : lhs < 2 ^ storage.bitwidth) (hrhs : rhs < 2 ^ storage.bitwidth) :
    interpretOp' (.mod_arith .add) () #[.of ModArithType ⟨⟨p, storage⟩⟩]
        #[.int storage.bitwidth (LLVM.Int.constant storage.bitwidth lhs),
          .int storage.bitwidth (LLVM.Int.constant storage.bitwidth rhs)]
        blockOperands memory layout =
      .ok (#[.int storage.bitwidth
        (LLVM.Int.constant storage.bitwidth (FeltSemantics.add p lhs rhs))], memory, none) := by
  simp [Data.ModArith.add, FeltSemantics.add, hlhs, hrhs]

/--
info: 'Veir.interpretOp'_mod_arith_add_constant_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms interpretOp'_mod_arith_add_constant_of_lt

/--
If `0 < p`, `mod_arith.sub` on the integer constants of `lhs` and `rhs`, both below
`2 ^ storage.bitwidth`, returns the integer constant of their difference modulo `p`.
-/
theorem interpretOp'_mod_arith_sub_constant_of_lt (hp : 0 < p)
    (hlhs : lhs < 2 ^ storage.bitwidth) (hrhs : rhs < 2 ^ storage.bitwidth) :
    interpretOp' (.mod_arith .sub) () #[.of ModArithType ⟨⟨p, storage⟩⟩]
        #[.int storage.bitwidth (LLVM.Int.constant storage.bitwidth lhs),
          .int storage.bitwidth (LLVM.Int.constant storage.bitwidth rhs)]
        blockOperands memory layout =
      .ok (#[.int storage.bitwidth
        (LLVM.Int.constant storage.bitwidth (FeltSemantics.sub p lhs rhs))], memory, none) := by
  simp [Data.ModArith.sub, FeltSemantics.sub, FeltSemantics.reduce, hlhs, hrhs,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (b := p) (by omega))]

/--
info: 'Veir.interpretOp'_mod_arith_sub_constant_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms interpretOp'_mod_arith_sub_constant_of_lt

/--
`mod_arith.mul` on the integer constants of `lhs` and `rhs`, both below `2 ^ storage.bitwidth`,
returns the integer constant of their product modulo `p`.
-/
theorem interpretOp'_mod_arith_mul_constant_of_lt
    (hlhs : lhs < 2 ^ storage.bitwidth) (hrhs : rhs < 2 ^ storage.bitwidth) :
    interpretOp' (.mod_arith .mul) () #[.of ModArithType ⟨⟨p, storage⟩⟩]
        #[.int storage.bitwidth (LLVM.Int.constant storage.bitwidth lhs),
          .int storage.bitwidth (LLVM.Int.constant storage.bitwidth rhs)]
        blockOperands memory layout =
      .ok (#[.int storage.bitwidth
        (LLVM.Int.constant storage.bitwidth (FeltSemantics.mul p lhs rhs))], memory, none) := by
  simp [Data.ModArith.mul, FeltSemantics.mul, hlhs, hrhs]

/--
info: 'Veir.interpretOp'_mod_arith_mul_constant_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms interpretOp'_mod_arith_mul_constant_of_lt

/--
If `0 < p`, `mod_arith.sub` on the integer constants of zero and of `value`, below
`2 ^ storage.bitwidth`, returns the integer constant of the negation of `value` modulo `p`.
-/
theorem interpretOp'_mod_arith_zero_sub_constant_of_lt (hp : 0 < p)
    (hvalue : value < 2 ^ storage.bitwidth) :
    interpretOp' (.mod_arith .sub) () #[.of ModArithType ⟨⟨p, storage⟩⟩]
        #[.int storage.bitwidth (LLVM.Int.constant storage.bitwidth 0),
          .int storage.bitwidth (LLVM.Int.constant storage.bitwidth value)]
        blockOperands memory layout =
      .ok (#[.int storage.bitwidth
        (LLVM.Int.constant storage.bitwidth (FeltSemantics.neg p value))], memory, none) := by
  simpa [FeltSemantics.sub, FeltSemantics.neg] using
    interpretOp'_mod_arith_sub_constant_of_lt (lhs := 0) (blockOperands := blockOperands)
      (memory := memory) (layout := layout) hp (Nat.two_pow_pos _) hvalue

/--
info: 'Veir.interpretOp'_mod_arith_zero_sub_constant_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms interpretOp'_mod_arith_zero_sub_constant_of_lt

end Veir

end
