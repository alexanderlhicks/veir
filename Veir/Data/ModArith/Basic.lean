module

public import Veir.Data.LLVM.Int.Basic

namespace Veir.Data.ModArith

public section

/-!
# `mod_arith` Dialect Semantics

This file defines the values of the operations `mod_arith.constant`, `add`, `sub` and `mul`.
`constant` takes the integer attribute as an `Int` and gives its representative modulo the modulus.
`add`, `sub` and `mul` take `LLVM.Int w` operands, apply the operation to their unsigned values,
reduce the result modulo the modulus and return it as a `w`-bit integer. They give poison if an
operand is poison. `ModArith.interpretOp'` in `Veir/Dialects/ModArith/OpInfo.lean` computes the
four operations through these functions.
-/

/--
The value denoted by `mod_arith.constant` is the canonical representative of
its integer attribute modulo `modulus`.
-/
@[expose]
def constant (modulus value : Int) : Int :=
  value % modulus

/--
The value of `mod_arith.add`: `(x + y) % modulus` as a `w`-bit integer, modulo `2 ^ w`, where `x`
and `y` are the unsigned values of the operands. The result is poison if an operand is poison.
-/
@[expose]
def add {w : Nat} (modulus : Int) (x y : LLVM.Int w) : LLVM.Int w :=
  match x.toNat?, y.toNat? with
  | some x, some y => LLVM.Int.constant w ((x + y) % modulus)
  | _, _ => .poison

/--
The value of `mod_arith.sub`: `(x - y) % modulus` in `Int` as a `w`-bit integer, modulo `2 ^ w`,
where `x` and `y` are the unsigned values of the operands. The result is poison if an operand is
poison.
-/
@[expose]
def sub {w : Nat} (modulus : Int) (x y : LLVM.Int w) : LLVM.Int w :=
  match x.toNat?, y.toNat? with
  | some x, some y => LLVM.Int.constant w ((Int.ofNat x - y) % modulus)
  | _, _ => .poison

/--
The value of `mod_arith.mul`: `(x * y) % modulus` as a `w`-bit integer, modulo `2 ^ w`, where `x`
and `y` are the unsigned values of the operands. The result is poison if an operand is poison.
-/
@[expose]
def mul {w : Nat} (modulus : Int) (x y : LLVM.Int w) : LLVM.Int w :=
  match x.toNat?, y.toNat? with
  | some x, some y => LLVM.Int.constant w ((x * y) % modulus)
  | _, _ => .poison
