module

public import Veir.Data.BinaryField.Basic
public import Veir.Data.BinaryField.Lemmas

/-!
# Binary fields in a polynomial basis

The ring `GF(2)[x]/(x^n + f)` on bitvectors of width `n`. Bit `i` of an element is the
coefficient of `x^i`. The bitvector `f` holds the coefficients of the modulus below `x^n`. The
ring is the field `GF(2^n)` exactly when `x^n + f` is irreducible. No definition or lemma of
this module assumes that.

Every product is an instance of one recursion. `mulPoly f p a` multiplies the element `a` by a
polynomial `p` of any width, with Horner's rule and one multiplication by `x` (`mulX`) for each
coefficient of `p`:

* `mul f a b` is `mulPoly f a b`.
* `reduce f p` is `mulPoly f p 1`, the remainder of the polynomial `p` modulo `x^n + f`.
* `clmul a b` is `mulPoly 0 a b` with `b` zero-extended to width `2 * n`, where no coefficient
  leaves the bitvector. It is the product in `GF(2)[x]`, the carry-less product.

## Where each part lives

* `Veir.Data.BinaryField.Basic` defines `add`, `mulX`, `mulPoly`, `mul`, `clmul`, `reduce`,
  `square`, `pow` and `inv`.
* `Veir.Data.BinaryField.Lemmas` proves the boundary and unfolding equations of the operations,
  commutativity and associativity of `add` and `mul f`, distributivity of `mul f` over `add`, the
  Frobenius law `square_xor`, and each coefficient of `clmul` as a parity (`getLsbD_clmul`).
-/
