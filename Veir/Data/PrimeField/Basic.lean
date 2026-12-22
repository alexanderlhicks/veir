module

/-!
# Prime-field values and their operations

Defines `IsPrime`, the type `PrimeField p` of integers modulo `p`, and its operations. Every
operation computes for every modulus `p ≠ 0` and takes no primality proof. The laws are in
`Veir.Data.PrimeField.Lemmas`.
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

/-- Trial division by every `d < p`. `decide` evaluates it for small moduli only. -/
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

/-- The sum, with representative `(a.val + b.val) % p`. -/
def add (a b : PrimeField p) : PrimeField p := ⟨a.toFin + b.toFin⟩

instance : Add (PrimeField p) := ⟨add⟩

/--
The difference. Its representative is the integer `((a.val : Int) - b.val) % p`, which lies in
`[0, p)`.
-/
def sub (a b : PrimeField p) : PrimeField p := ⟨a.toFin - b.toFin⟩

instance : Sub (PrimeField p) := ⟨sub⟩

/-- The product, with representative `(a.val * b.val) % p`. -/
def mul (a b : PrimeField p) : PrimeField p := ⟨a.toFin * b.toFin⟩

instance : Mul (PrimeField p) := ⟨mul⟩

/--
The additive inverse. Its representative is the integer `(-(a.val : Int)) % p`, which lies in
`[0, p)`.
-/
def neg (a : PrimeField p) : PrimeField p := ⟨-a.toFin⟩

instance : Neg (PrimeField p) := ⟨neg⟩

/--
The power with a natural-number exponent, with representative `a.val ^ n % p`, computed by
`Nat.powMod`. `a ^ 0 = 1` for every `a`, zero included.
-/
def pow (a : PrimeField p) (n : Nat) : PrimeField p := ⟨a.toFin ^ n⟩

instance : NatPow (PrimeField p) := ⟨pow⟩

variable [NeZero p]

/-- The element `n % p`. -/
def ofNat (p : Nat) [NeZero p] (n : Nat) : PrimeField p := ⟨Fin.ofNat p n⟩

/--
The element with representative `(i % p).toNat`. The remainder `%` on `Int` is Euclidean, so the
representative lies in `[0, p)` also for negative `i`.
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
-/
def inv (a : PrimeField p) : PrimeField p := ofInt p (Nat.extendedGcd a.val p).coeffA

instance : Inv (PrimeField p) := ⟨inv⟩

/-- Field division `a * b⁻¹`. Division by zero gives zero. -/
def div (a b : PrimeField p) : PrimeField p := a * b⁻¹

instance : Div (PrimeField p) := ⟨div⟩

/--
The power with an integer exponent: `a ^ n` for `0 ≤ n`, and the inverse of `a ^ (-n)` for
`n < 0`. `Lean.Grind.Field` requires it.
-/
def zpow (a : PrimeField p) : Int → PrimeField p
  | .ofNat n => a ^ n
  | .negSucc n => (a ^ (n + 1))⁻¹

instance : HPow (PrimeField p) Int (PrimeField p) := ⟨zpow⟩

end PrimeField

end Veir.Data

end
