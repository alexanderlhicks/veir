module

/-!
# Prime-field values and their operations

Defines `IsPrime`, the type `PrimeField p` of integers modulo `p`, and its operations. Every
operation computes for every modulus `p ≠ 0` and takes no primality proof. The laws are in
`Veir.Data.PrimeField.Lemmas`.

## llzk-lib sources

The docstring of each operation states what llzk-lib at commit `77d393690` does. These are the
permalinks to that code, by operation.

`add`, `sub` and `mul`, the folds of `felt.add`, `felt.sub` and `felt.mul`:
https://github.com/project-llzk/llzk-lib/blob/77d393690/lib/Dialect/Felt/IR/Ops.cpp#L153-L161
https://github.com/project-llzk/llzk-lib/blob/77d393690/lib/Dialect/Felt/IR/Ops.cpp#L163-L171
https://github.com/project-llzk/llzk-lib/blob/77d393690/lib/Dialect/Felt/IR/Ops.cpp#L173-L181

`neg`, the fold of `felt.neg`:
https://github.com/project-llzk/llzk-lib/blob/77d393690/lib/Dialect/Felt/IR/Ops.cpp#L318-L326

`pow`, the function `modExp` and the fold of `felt.pow`:
https://github.com/project-llzk/llzk-lib/blob/77d393690/lib/Util/DynamicAPIntHelper.cpp#L224-L243
https://github.com/project-llzk/llzk-lib/blob/77d393690/lib/Dialect/Felt/IR/Ops.cpp#L183-L192

`ofInt`, the documentation of `felt.const` and the function `Field::reduce`:
https://github.com/project-llzk/llzk-lib/blob/77d393690/include/llzk/Dialect/Felt/IR/Ops.td#L96-L100
https://github.com/project-llzk/llzk-lib/blob/77d393690/lib/Util/Field.cpp#L151-L157

`inv`, the functions `Field::inv` and `modInversePrime` and the fold of `felt.inv`:
https://github.com/project-llzk/llzk-lib/blob/77d393690/lib/Util/Field.cpp#L161
https://github.com/project-llzk/llzk-lib/blob/77d393690/lib/Util/DynamicAPIntHelper.cpp#L245-L252
https://github.com/project-llzk/llzk-lib/blob/77d393690/lib/Dialect/Felt/IR/Ops.cpp#L328-L334

`div`, the fold of `felt.div` and its documentation:
https://github.com/project-llzk/llzk-lib/blob/77d393690/lib/Dialect/Felt/IR/Ops.cpp#L194-L203
https://github.com/project-llzk/llzk-lib/blob/77d393690/include/llzk/Dialect/Felt/IR/Ops.td#L178

The modulus, which `Field::addField` checks to be at least 2:
https://github.com/project-llzk/llzk-lib/blob/77d393690/lib/Util/Field.cpp#L98-L106
-/

public section

namespace Veir.Data

/--
`IsPrime p` states that `p` is a prime number: `p` is at least 2, and 1 and `p` are its only
divisors. `PrimeField p` is a field under this hypothesis.
-/
class IsPrime (p : Nat) : Prop where
  /-- A prime number is at least 2. -/
  two_le : 2 ≤ p
  /-- A divisor of a prime number is 1 or the number itself. -/
  eq_one_or_self_of_dvd : ∀ d, d ∣ p → d = 1 ∨ d = p

/-- A number is prime exactly when it is at least 2 and no smaller number except 1 divides it. -/
theorem isPrime_iff_forall_lt {p : Nat} :
    IsPrime p ↔ 2 ≤ p ∧ ∀ d, d < p → d ∣ p → d = 1 := by
  refine ⟨fun ⟨h2, h⟩ => by grind, fun ⟨h2, h⟩ => ⟨h2, fun d hdvd => ?_⟩⟩
  have := h d
  have := Nat.le_of_dvd (Nat.zero_lt_of_lt h2) hdvd
  grind

/--
Trial division by every `d < p`. `decide` evaluates it for small moduli only. It does not decide
`IsPrime p` for the moduli of the LLZK fields.
-/
instance (p : Nat) : Decidable (IsPrime p) :=
  decidable_of_iff _ isPrime_iff_forall_lt.symm

instance (priority := low) IsPrime.neZero {p : Nat} [IsPrime p] : NeZero p :=
  ⟨by grind [IsPrime.two_le (p := p)]⟩

/--
An integer modulo `p`, stored as its canonical representative in `[0, p)`. `PrimeField p` is a
commutative ring when `p ≠ 0` and a field when `IsPrime p`.
-/
structure PrimeField (p : Nat) where
  /-- The element with canonical representative `toFin`. -/
  ofFin ::
  /-- The canonical representative of the element. -/
  toFin : Fin p
deriving Repr, Hashable, DecidableEq

namespace PrimeField

variable {p : Nat}

/-- The canonical representative of `a`: the natural number below `p` that `a` stands for. -/
def val (a : PrimeField p) : Nat := a.toFin.val

/--
The sum `(a.val + b.val) % p`. `felt.add` folds to `reduce(lhs + rhs)`.
-/
def add (a b : PrimeField p) : PrimeField p := ⟨a.toFin + b.toFin⟩

instance : Add (PrimeField p) := ⟨add⟩

/--
The difference, with representative `(p - b.val + a.val) % p`. `felt.sub` folds to
`reduce(lhs - rhs)`.
-/
def sub (a b : PrimeField p) : PrimeField p := ⟨a.toFin - b.toFin⟩

instance : Sub (PrimeField p) := ⟨sub⟩

/--
The product `(a.val * b.val) % p`. `felt.mul` folds to `reduce(lhs * rhs)`.
-/
def mul (a b : PrimeField p) : PrimeField p := ⟨a.toFin * b.toFin⟩

instance : Mul (PrimeField p) := ⟨mul⟩

/--
The additive inverse, with representative `(p - a.val) % p`. The negation of zero is zero.
`felt.neg` folds to `reduce(-val)`.
-/
def neg (a : PrimeField p) : PrimeField p := ⟨-a.toFin⟩

instance : Neg (PrimeField p) := ⟨neg⟩

/--
The power `a.val ^ n % p` with a natural-number exponent, computed by `Nat.powMod`. As in
`modExp` of llzk-lib, `a ^ 0 = 1` for every `a`, zero included, unless `p = 1`.

`felt.pow` takes its exponent as a field element and folds to `modExp` on its representative.
The caller passes `b.val` as `n`.
-/
def pow (a : PrimeField p) (n : Nat) : PrimeField p := ⟨a.toFin ^ n⟩

instance : NatPow (PrimeField p) := ⟨pow⟩

variable [NeZero p]

/-- The element `n % p`. -/
def ofNat (p : Nat) [NeZero p] (n : Nat) : PrimeField p := ⟨Fin.ofNat p n⟩

/--
The element with representative `(i % p).toNat`, which lies in `[0, p)` also for negative `i`.
`felt.const N` "denotes `N mod p`", and `Field::reduce` returns this representative.
-/
def ofInt (p : Nat) [NeZero p] (i : Int) : PrimeField p := ⟨Fin.intCast i⟩

instance : NatCast (PrimeField p) := ⟨ofNat p⟩
instance : IntCast (PrimeField p) := ⟨ofInt p⟩
instance {n : Nat} : OfNat (PrimeField p) n := ⟨ofNat p n⟩
instance : Inhabited (PrimeField p) := ⟨0⟩
instance : SMul Nat (PrimeField p) := ⟨fun n a => ofNat p n * a⟩
instance : SMul Int (PrimeField p) := ⟨fun i a => ofInt p i * a⟩

/--
The multiplicative inverse, computed by the extended Euclidean algorithm: the Bézout coefficient
of `a.val` in `Nat.extendedGcd a.val p`, reduced modulo `p`. If `a.val` and `p` are coprime,
`a * a⁻¹ = 1`. In a prime field every `a ≠ 0` qualifies. If `a.val` and `p` are not coprime, `a`
has no inverse and `a⁻¹` is still this reduced coefficient. The inverse of zero is zero.

llzk-lib assigns no value to the inverse of zero: `modInversePrime`, which `Field::inv` calls,
asserts a nonzero argument, and `felt.inv` does not fold on zero. For a nonzero argument `f`,
`modInversePrime` computes `result = f^(p-2) mod p` and then asserts
`llvm::mod(f * result, p) == 1` with the message "inverse is incorrect". It returns `result` if
the assertion holds, and also if assertions are disabled, because then nothing checks `result`.

For a prime `p` and `a ≠ 0`, `a ^ (p - 2)` is the same element as `a⁻¹`. Fermat's little theorem
makes `a ^ (p - 2)` an inverse of `a`, and inverses are unique in every `Lean.Grind.Field`. This
module does not prove that equality. `UnitTest/PrimeField.lean` checks it on elements of some
prime fields.

llzk-lib accepts every modulus of at least 2 and does not check that it is prime. For a composite
modulus `a ^ (p - 2)` is in general not an inverse of `a`. In that case the llzk-lib assertion
fails if assertions are enabled. If they are disabled, llzk-lib returns `a ^ (p - 2)` unchecked.
This happens for every nonzero `a` without an inverse, and also for some `a` with one. Modulo 9,
for example, `2 ^ 7` is 2 and `2 * 2` is 4, but 2 has the inverse 5. For every `a` whose
representative is coprime to `p`, `a⁻¹` is an inverse of `a`. Modulo 9, `2⁻¹` is 5.
-/
def inv (a : PrimeField p) : PrimeField p := ofInt p (Nat.extendedGcd a.val p).coeffA

instance : Inv (PrimeField p) := ⟨inv⟩

/--
Field division `a * b⁻¹`. Division by zero gives zero.

`felt.div` folds to `reduce(lhs * inv(rhs))` and does not fold when the divisor is zero. Its
`inv` is `Field::inv`, the llzk-lib inverse that the docstring of `PrimeField.inv` describes. The
documentation of `felt.div` states "The divisor must be non-zero.", and llzk-lib assigns no value
to division by zero.
-/
def div (a b : PrimeField p) : PrimeField p := a * b⁻¹

instance : Div (PrimeField p) := ⟨div⟩

/--
The power with an integer exponent: `a ^ n` for `0 ≤ n`, and the inverse of `a ^ (-n)` for
`n < 0`. No LLZK operation uses it. `Lean.Grind.Field` requires it.
-/
def zpow (a : PrimeField p) : Int → PrimeField p
  | .ofNat n => a ^ n
  | .negSucc n => (a ^ (n + 1))⁻¹

instance : HPow (PrimeField p) Int (PrimeField p) := ⟨zpow⟩

end PrimeField

end Veir.Data

end
