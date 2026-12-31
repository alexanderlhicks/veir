module

public import Veir.Data.LLVM.Int.Basic

namespace Veir.Data.ModArith

public section

/-! # `mod_arith` Dialect Semantics -/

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
