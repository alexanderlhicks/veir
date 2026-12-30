module

import Veir.Interpreter.Lemmas

meta import Veir.Data.Casting

/-! Tests for the casts between field elements and integers or `mod_arith` values. -/

open Veir Veir.Data

/-!
The cast to a field element reads the unsigned value of the integer, so an integer constant that
does not fit the width reads as its truncated value: 300 = 44 mod 2^8. A negative constant reads
as its unsigned value: -1 is 255 in 8 bits.
-/

#guard (LLVM.Int.constant 8 300).toFelt? 301 == some 44
#guard (LLVM.Int.constant 8 (-1)).toFelt? 257 == some 255

/-!
The cast is defined exactly on the values below the prime, here the BabyBear prime 2013265921,
and it is undefined on poison.
-/

#guard (LLVM.Int.constant 32 2013265920).toFelt? 2013265921 == some 2013265920
#guard (LLVM.Int.constant 32 2013265921).toFelt? 2013265921 == none
#guard (LLVM.Int.poison : LLVM.Int 32).toFelt? 2013265921 == none

/-! `simp` evaluates `smallPrime?` on a field written with `String.toUTF8`. -/

example : FeltSemantics.smallPrime? ⟨some "koalabear".toUTF8⟩ = some 2130706433 := by simp
example : FeltSemantics.smallPrime? ⟨none⟩ = none := by simp

/-!
The hypotheses of `interpretOp'_unrealized_conversion_cast_modArith_felt` hold together: in
Goldilocks, with storage width 64, the cast of `p - 1`, which is above `2 ^ 63`, to `mod_arith`
returns its integer constant.
-/

example :
    interpretOp' (.builtin .unrealized_conversion_cast) ()
        #[.of ModArithType ⟨⟨(18446744069414584321 : Nat), ⟨64, .signless⟩⟩⟩]
        #[.felt ⟨some "goldilocks".toUTF8⟩ 18446744069414584320] #[] .empty =
      .ok (#[.int 64 (LLVM.Int.constant 64 18446744069414584320)], .empty, none) :=
  interpretOp'_unrealized_conversion_cast_modArith_felt (by simp) (by decide)
