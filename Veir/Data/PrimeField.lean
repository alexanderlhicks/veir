module

public import Veir.Data.PrimeField.Basic
public import Veir.Data.PrimeField.Lemmas

/-!
# Prime fields

`PrimeField p` is the type of integers modulo `p`. An element stores its canonical representative
in `[0, p)` as a `Fin p`, and `PrimeField.val` returns that representative.

The modulus is a parameter, and no operation takes a primality proof. A modulus that is read at
run time therefore needs only a proof of `p ≠ 0`. Primality is the class `IsPrime p`. Only the
field laws use it. The inverse of zero and division by zero are zero, as `Lean.Grind.Field`
requires.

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
