module

public import Veir.Data.PrimeField.Basic
public import Veir.Data.PrimeField.Lemmas

/-!
# Prime fields

`PrimeField p` is the type of integers modulo `p`. It gives the values and the arithmetic of the
LLZK `felt` dialect a definition that does not depend on the IR. An element stores its canonical
representative in `[0, p)` as a `Fin p`, and `PrimeField.val` returns that representative.

The operations follow llzk-lib at commit `77d393690`. The docstring of each operation that
llzk-lib defines states what llzk-lib does. The module docstring of `Veir.Data.PrimeField.Basic`
links to that code. There are three differences.

* llzk-lib assigns no value to the inverse of zero and to division by zero. Here both are zero,
  as `Lean.Grind.Field` requires.
* llzk-lib computes the inverse of `a` as `a ^ (p - 2)` and asserts that its product with `a`
  is 1 modulo `p`. Here the extended Euclidean algorithm computes it.
* llzk-lib accepts every modulus of at least 2 and does not check that it is prime. Here every
  operation computes for every modulus `p ≠ 0`.

The docstring of `PrimeField.inv` states when the two inverses agree, for a prime and for a
composite modulus. It also states when the llzk-lib assertion fails.

The modulus is a parameter, and no operation takes a primality proof. A modulus that is read at
run time therefore needs only a proof of `p ≠ 0`. Primality is the class `IsPrime p`. Only the
field laws use it.

`grind` uses the instances to prove equations in `PrimeField p` that follow from the ring laws.
With an instance of `IsPrime p` it also uses the field laws.

## Where each part lives

* `Veir.Data.PrimeField.Basic` — `IsPrime`, the structure `PrimeField`, the named operations
  (`add`, `sub`, `mul`, `neg`, `pow`, `ofNat`, `ofInt`, `inv`, `div`, `zpow`) and their notation
  instances.
* `Veir.Data.PrimeField.Lemmas` — the lemma API of each operation, the instances
  `Lean.Grind.CommRing` and `Lean.Grind.IsCharP` for `p ≠ 0`, and `Lean.Grind.Field` for a prime
  `p`.
-/
