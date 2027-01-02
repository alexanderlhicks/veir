module

/-!
# Prime-field operations on `Fin p`

This file defines `IsPrime`, and `PrimeField.ofInt`, `inv` and `div`.
`ofInt p` is core's `Fin.intCast`, whose `IntCast` instance is scoped, with an explicit modulus.
-/

public section

namespace Veir.Data

/-- `IsPrime p` states that `p` is a prime number: `p` is at least 2 and has no divisor but 1 and
`p`. It states primality itself, so any proof of primality discharges it. -/
class IsPrime (p : Nat) : Prop where
  /-- A prime number is at least 2. -/
  two_le : 2 ≤ p
  /-- A divisor of a prime number is 1 or the number itself. -/
  eq_one_or_self_of_dvd : ∀ d, d ∣ p → d = 1 ∨ d = p

namespace IsPrime

instance (priority := low) neZero {p : Nat} [IsPrime p] : NeZero p :=
  ⟨by have := two_le (p := p); omega⟩

end IsPrime

namespace PrimeField

variable {p : Nat} [NeZero p]

/-- `ofInt p i` is the element of `Fin p` with representative `(i % p).toNat`. The remainder `%`
on `Int` is Euclidean, so the representative lies in `[0, p)` also for negative `i`. -/
def ofInt (p : Nat) [NeZero p] (i : Int) : Fin p := Fin.intCast i

/-- `inv a` is the Bézout coefficient of `a.val` in `Nat.extendedGcd a.val p`, reduced modulo `p`.
So `a * inv a` is `Nat.gcd a.val p` reduced modulo `p`, which is 1 when `a.val` and `p` are
coprime, as for every `a ≠ 0` when `p` is prime. The inverse of zero is zero. -/
def inv (a : Fin p) : Fin p := ofInt p (Nat.extendedGcd a.val p).coeffA

/-- `div a b` is the quotient `a * inv b`, so division by zero gives zero. The notation `a / b` on
`Fin p` is a different operation: it divides the representatives and rounds down. -/
def div (a b : Fin p) : Fin p := a * inv b

end PrimeField

end Veir.Data

end
