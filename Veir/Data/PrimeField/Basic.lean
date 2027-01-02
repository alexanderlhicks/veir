module

/-!
# Prime-field operations on `Fin p`

This file defines `IsPrime` with its decision procedure, and `PrimeField.ofInt`, `inv` and `div`.
`ofInt p` is core's `Fin.intCast`, whose `IntCast` instance is scoped, with an explicit modulus.
-/

public section

namespace Veir.Data

/-- `IsPrime p` states that `p` is a prime number: `p` is at least 2 and has no divisor but 1 and
`p`. It states primality itself, so any proof of primality discharges it. The `Decidable` instance
below decides it by trial division, and `IsPrime.of_pocklington` proves it from a witness and prime
factors of `p - 1`. -/
class IsPrime (p : Nat) : Prop where
  /-- A prime number is at least 2. -/
  two_le : 2 ≤ p
  /-- A divisor of a prime number is 1 or the number itself. -/
  eq_one_or_self_of_dvd : ∀ d, d ∣ p → d = 1 ∨ d = p

namespace IsPrime

instance (priority := low) neZero {p : Nat} [IsPrime p] : NeZero p :=
  ⟨by have := two_le (p := p); omega⟩

/-- Trial division: `noDivisor p d fuel` tests that no `e` with `d ≤ e < d + fuel` and `e * e ≤ p`
divides `p`. The search stops at the first `e` with `p < e * e` or at the first divisor `e` of `p`.
So `noDivisor p 2 p` takes at most about `√p` steps, and a prime `p` takes that many. -/
@[expose]
def noDivisor (p : Nat) : (d fuel : Nat) → Bool
  | _, 0 => true
  | d, fuel + 1 => p < d * d || (p % d != 0 && noDivisor p (d + 1) fuel)

/-- `noDivisor p d fuel` is `true` exactly when no `e` in the range it searches divides `p`. -/
theorem noDivisor_eq_true_iff {p : Nat} (d fuel : Nat) :
    noDivisor p d fuel = true ↔ ∀ e, d ≤ e → e < d + fuel → e * e ≤ p → ¬ e ∣ p := by
  induction fuel generalizing d with
  | zero => simp only [noDivisor]; grind
  | succ fuel ih =>
    simp only [noDivisor, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ih,
      Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro (h | ⟨h₁, h₂⟩) e hde hlt hle
      · grind [Nat.mul_le_mul hde hde]
      · grind
    · grind

end IsPrime

/-- A number is prime exactly when it is at least 2 and trial division up to its square root finds
no divisor. -/
theorem isPrime_iff_noDivisor {p : Nat} : IsPrime p ↔ 2 ≤ p ∧ IsPrime.noDivisor p 2 p = true := by
  rw [IsPrime.noDivisor_eq_true_iff]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun e he _ hle hdvd => ?_⟩
    have := Nat.mul_le_mul_left e he
    grind
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun d ⟨k, hk⟩ => Classical.byContradiction fun hne => ?_⟩
    subst hk
    rcases Nat.le_total d k with hdk | hdk
    · have := Nat.mul_le_mul_left d hdk
      exact h d (by cases d <;> grind) (by grind [Nat.le_mul_self d]) this (Nat.dvd_mul_right d k)
    · have := Nat.mul_le_mul_right k hdk
      exact h k (by cases k <;> grind) (by grind [Nat.le_mul_self k]) this (Nat.dvd_mul_left k d)

/-- info: 'Veir.Data.isPrime_iff_noDivisor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isPrime_iff_noDivisor

/-- Decides `IsPrime p` by the trial division `noDivisor p 2 p`, which takes at most about `√p`
steps. That is fewer than `2 ^ 16` steps for a 31-bit prime and fewer than `2 ^ 32` for a 64-bit
prime. `IsPrime.of_pocklington` takes one modular power for `p - 1` and one for each entry of its
list of primes. -/
instance (p : Nat) : Decidable (IsPrime p) := decidable_of_iff _ isPrime_iff_noDivisor.symm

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
