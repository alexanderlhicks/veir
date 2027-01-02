module

public import Veir.Data.PrimeField.Basic
public import Veir.Data.PrimeField.Lemmas
public import Veir.Data.PrimeField.Pocklington
public import Veir.Data.PrimeField.Simp

/-!
# Prime fields

An integer modulo `p` is a value of `Fin p`: its canonical representative in `[0, p)`.
For `p ≠ 0`, Lean core makes `Fin p` a commutative ring of characteristic `p` for `grind`. For a
prime `p`, every nonzero `a : Fin p` satisfies `a * PrimeField.inv a = 1`. No operation takes a
primality proof, so a modulus that is read at run time needs only a proof of `p ≠ 0`.
The class `IsPrime p` states that `p` is at least 2 and has no divisor but 1 and `p`. Its
`Decidable` instance decides it by trial division in at most about `√p` steps.
`IsPrime.of_pocklington` proves it from a witness and prime factors of `p - 1`.

| Operation | Term |
|---|---|
| element of a natural number | `Fin.ofNat p n` |
| element of an integer | `PrimeField.ofInt p i` |
| sum, difference, product, negation | `a + b`, `a - b`, `a * b`, `-a` |
| power, computed by repeated squaring | `a ^ n` |
| inverse, with `inv 0 = 0` | `PrimeField.inv a` |
| quotient, with `div a 0 = 0` | `PrimeField.div a b` |

The notations `a / b` and `a % b` on `Fin p` divide the representatives and do not use `inv`.
-/
