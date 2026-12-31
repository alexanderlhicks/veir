module

import Veir.Dialects.ModArith.Lemmas
import Veir.Interpreter.Lemmas
import all Veir.Data.Felt
import all Veir.Data.LLVM.Int.Basic
import all Veir.Dialects.LLZK.Felt.OpInfo

meta import Veir.Interpreter.Basic

/-!
# Tests of the field arithmetic of `mod_arith` on integer constants

The equations under test are in `Veir/Dialects/ModArith/Lemmas.lean`.
-/

open Veir Veir.Data

/-!
## Known answers
Each equation gives the known field element at the largest representative `p - 1`, at a
wraparound or at zero. So the hypotheses of each equation hold together.
-/

-- In Mersenne31 with storage `i32`, the constant `-1` reduces to `p - 1`.
example :
    interpretOp' (.mod_arith .constant)
        (⟨⟨FeltSemantics.reduce 2147483647 (-1), ⟨32, .signless⟩⟩⟩ : ModArithConstantProperties)
        #[.of ModArithType ⟨⟨(2147483647 : Nat), ⟨32, .signless⟩⟩⟩] #[] #[] .empty =
      .ok (#[.int 32 (LLVM.Int.constant 32 2147483646)], .empty, none) :=
  interpretOp'_mod_arith_constant_reduce (-1)

-- In BabyBear with storage `i32`, `(p - 1) + 2` wraps around to 1.
example :
    interpretOp' (.mod_arith .add) ()
        #[.of ModArithType ⟨⟨(2013265921 : Nat), ⟨32, .signless⟩⟩⟩]
        #[.int 32 (LLVM.Int.constant 32 2013265920), .int 32 (LLVM.Int.constant 32 2)] #[]
        .empty =
      .ok (#[.int 32 (LLVM.Int.constant 32 1)], .empty, none) :=
  interpretOp'_mod_arith_add_constant_of_lt (lhs := 2013265920) (rhs := 2) (by decide) (by decide)

-- In KoalaBear with storage `i32`, `3 - 5` wraps around to `p - 2`.
example :
    interpretOp' (.mod_arith .sub) ()
        #[.of ModArithType ⟨⟨(2130706433 : Nat), ⟨32, .signless⟩⟩⟩]
        #[.int 32 (LLVM.Int.constant 32 3), .int 32 (LLVM.Int.constant 32 5)] #[] .empty =
      .ok (#[.int 32 (LLVM.Int.constant 32 2130706431)], .empty, none) :=
  interpretOp'_mod_arith_sub_constant_of_lt (lhs := 3) (rhs := 5) (by decide) (by decide)
    (by decide)

-- In Goldilocks with storage `i64`, with operands above `2 ^ 63`, `(p - 1) * (p - 2)` is 2.
example :
    interpretOp' (.mod_arith .mul) ()
        #[.of ModArithType ⟨⟨(18446744069414584321 : Nat), ⟨64, .signless⟩⟩⟩]
        #[.int 64 (LLVM.Int.constant 64 18446744069414584320),
          .int 64 (LLVM.Int.constant 64 18446744069414584319)] #[] .empty =
      .ok (#[.int 64 (LLVM.Int.constant 64 2)], .empty, none) :=
  interpretOp'_mod_arith_mul_constant_of_lt (lhs := 18446744069414584320)
    (rhs := 18446744069414584319) (by decide) (by decide)

-- In Mersenne31 with storage `i32`, `0 - 7` is `p - 7`, and `0 - 0` is 0.
example :
    interpretOp' (.mod_arith .sub) ()
        #[.of ModArithType ⟨⟨(2147483647 : Nat), ⟨32, .signless⟩⟩⟩]
        #[.int 32 (LLVM.Int.constant 32 0), .int 32 (LLVM.Int.constant 32 7)] #[] .empty =
      .ok (#[.int 32 (LLVM.Int.constant 32 2147483640)], .empty, none) :=
  interpretOp'_mod_arith_zero_sub_constant_of_lt (value := 7) (by decide) (by decide)
example :
    interpretOp' (.mod_arith .sub) ()
        #[.of ModArithType ⟨⟨(2147483647 : Nat), ⟨32, .signless⟩⟩⟩]
        #[.int 32 (LLVM.Int.constant 32 0), .int 32 (LLVM.Int.constant 32 0)] #[] .empty =
      .ok (#[.int 32 (LLVM.Int.constant 32 0)], .empty, none) :=
  interpretOp'_mod_arith_zero_sub_constant_of_lt (value := 0) (by decide) (by decide)

/-!
## Storage types
The equations apply to storage types that are not signless machine words: BabyBear in `i31`, the
narrowest width that holds its prime, and in the signed `si32`.
-/

example :
    interpretOp' (.mod_arith .mul) ()
        #[.of ModArithType ⟨⟨(2013265921 : Nat), ⟨31, .signless⟩⟩⟩]
        #[.int 31 (LLVM.Int.constant 31 2013265920), .int 31 (LLVM.Int.constant 31 2013265920)]
        #[] .empty =
      .ok (#[.int 31 (LLVM.Int.constant 31 1)], .empty, none) :=
  interpretOp'_mod_arith_mul_constant_of_lt (lhs := 2013265920) (rhs := 2013265920) (by decide)
    (by decide)
example :
    interpretOp' (.mod_arith .add) ()
        #[.of ModArithType ⟨⟨(2013265921 : Nat), ⟨32, .signed⟩⟩⟩]
        #[.int 32 (LLVM.Int.constant 32 2013265920), .int 32 (LLVM.Int.constant 32 2013265920)]
        #[] .empty =
      .ok (#[.int 32 (LLVM.Int.constant 32 2013265919)], .empty, none) :=
  interpretOp'_mod_arith_add_constant_of_lt (lhs := 2013265920) (rhs := 2013265920) (by decide)
    (by decide)

/-!
## Each hypothesis is needed
Without one of the hypotheses, the interpreter and the field operation give different results.
The counterexamples use an operand that is not below `2 ^ w`, or the modulus zero.
-/

/-- `modArithOnConstants op p w lhs rhs properties` is the unsigned value of the only result of
the `mod_arith` operation `op` on the `w`-bit constants `lhs` and `rhs` with modulus `p`. -/
private meta def modArithOnConstants (op : Mod_Arith) (p : Nat) (w : Nat) (lhs rhs : Int)
    (properties : propertiesOf (OpCode.mod_arith op)) : Option Nat :=
  match interpretOp' (.mod_arith op) properties
      #[.of ModArithType ⟨⟨p, ⟨w, .signless⟩⟩⟩]
      #[.int w (LLVM.Int.constant w lhs), .int w (LLVM.Int.constant w rhs)] #[] .empty with
  | .ok (#[.int _ result], _, _) => result.toNat?
  | _ => none

-- 256 is not below `2 ^ 8`. Modulo 251, `256 + 1` and `1 + 256` are 6, and `mod_arith.add` in
-- `i8` gives 1 for both.
#guard FeltSemantics.add 251 256 1 == 6
#guard modArithOnConstants .add 251 8 256 1 () == some 1
#guard FeltSemantics.add 251 1 256 == 6
#guard modArithOnConstants .add 251 8 1 256 () == some 1
-- 272 is 16 in `i8`, so `mod_arith.mul` on 272 and 16, in either order, gives `16 * 16 % 251`,
-- which is 5. The field product of 272 and 16 is 85.
#guard FeltSemantics.mul 251 272 16 == 85
#guard modArithOnConstants .mul 251 8 272 16 () == some 5
#guard FeltSemantics.mul 251 16 272 == 85
#guard modArithOnConstants .mul 251 8 16 272 () == some 5
-- With the modulus 0, `0 - 1` is 0 in `FeltSemantics.sub` and in `FeltSemantics.neg`, and 255 in
-- `mod_arith.sub` in `i8`.
#guard FeltSemantics.sub 0 0 1 == 0
#guard FeltSemantics.neg 0 1 == 0
#guard modArithOnConstants .sub 0 8 0 1 () == some 255
-- 256 is 0 in `i8`, so `mod_arith.sub` gives 250 for `256 - 1`, 1 for `1 - 256` and 0 for
-- `0 - 256`. The field results are 4, 247 and 246.
#guard FeltSemantics.sub 251 256 1 == 4
#guard modArithOnConstants .sub 251 8 256 1 () == some 250
#guard FeltSemantics.sub 251 1 256 == 247
#guard modArithOnConstants .sub 251 8 1 256 () == some 1
#guard FeltSemantics.neg 251 256 == 246
#guard modArithOnConstants .sub 251 8 0 256 () == some 0

/-!
## Composition with the casts
The equation of `mod_arith.add` composes with the equations of the casts between `felt` and
`mod_arith`. In BabyBear with storage `i32`, for all `a` and `b` below the prime, casting `a`
and `b` to `mod_arith`, adding them and casting the sum back gives the result of `felt.add`.
-/
example {a b : Nat} (ha : a < 2013265921) (hb : b < 2013265921) :
    (do
      let (lhs, _) ← interpretOp' (.builtin .unrealized_conversion_cast) ()
        #[.of ModArithType ⟨⟨(2013265921 : Nat), ⟨32, .signless⟩⟩⟩]
        #[.felt ⟨some "babybear".toUTF8⟩ a] #[] .empty
      let (rhs, _) ← interpretOp' (.builtin .unrealized_conversion_cast) ()
        #[.of ModArithType ⟨⟨(2013265921 : Nat), ⟨32, .signless⟩⟩⟩]
        #[.felt ⟨some "babybear".toUTF8⟩ b] #[] .empty
      let (sum, _) ← interpretOp' (.mod_arith .add) ()
        #[.of ModArithType ⟨⟨(2013265921 : Nat), ⟨32, .signless⟩⟩⟩] (lhs ++ rhs) #[] .empty
      interpretOp' (.builtin .unrealized_conversion_cast) ()
        #[.of FeltType ⟨some "babybear".toUTF8⟩] sum #[] .empty) =
    interpretOp' (.felt .add) () #[.of FeltType ⟨some "babybear".toUTF8⟩]
      #[.felt ⟨some "babybear".toUTF8⟩ a, .felt ⟨some "babybear".toUTF8⟩ b] #[] .empty := by
  have hsum : FeltSemantics.add 2013265921 a b < 2013265921 := Nat.mod_lt _ (by decide)
  have h32 : FeltSemantics.add 2013265921 a b < 2 ^ 32 := Nat.lt_trans hsum (by decide)
  rw [interpretOp'_unrealized_conversion_cast_modArith_felt (by simp) (by decide),
    interpretOp'_unrealized_conversion_cast_modArith_felt (by simp) (by decide)]
  simp only [Interp.bind_ok, List.append_toArray, List.cons_append, List.nil_append]
  rw [interpretOp'_mod_arith_add_constant_of_lt (Nat.lt_trans ha (by decide))
    (Nat.lt_trans hb (by decide))]
  simp only [Interp.bind_ok]
  rw [interpretOp'_unrealized_conversion_cast_felt_int (prime := 2013265921) (by simp)]
  simp [LLVM.Int.constant, hsum, Nat.mod_eq_of_lt h32, interpretOp', Felt.interpretOp',
    Felt.resultField?, Felt.binaryOperands, FeltSemantics.prime?, Attribute.of_def, IsAttr.inject,
    TypeAttr.of_def, guard, -Attribute.feltType_eq_of]
