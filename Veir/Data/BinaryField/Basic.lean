module

/-!
# Binary-field operations on bitvectors

The operations of the ring `GF(2)[x]/(x^n + f)` on `BitVec n`. Bit `i` of an element is the
coefficient of `x^i`, and `f : BitVec n` holds the coefficients of the modulus below `x^n`. The
lemmas about them are in `Veir.Data.BinaryField.Lemmas`.
-/

public section

namespace Veir.Data.BinaryField

variable {n m : Nat}

/-- The sum of two elements: the coefficients add modulo 2. -/
def add (a b : BitVec n) : BitVec n := a ^^^ b

/--
The product of `a` and `x`. The shift multiplies by `x`. If it moves a coefficient to `x^n`,
the sum with `f` reduces the result, because `x^n` equals `f` modulo `x^n + f`.
-/
def mulX (f a : BitVec n) : BitVec n := a <<< 1 ^^^ if a.msb then f else 0#n

/--
`mulPoly' f a k p` is the product of `a` and the polynomial of the `k` lowest coefficients of
`p` modulo `x^n + f`, by Horner's rule: `p₀ * a + x * (p₁ * a + x * (p₂ * a + ...))`.
-/
def mulPoly' (f a : BitVec n) : Nat → BitVec m → BitVec n
  | 0, _ => 0#n
  | k + 1, p => (if p.getLsbD 0 then a else 0#n) ^^^ mulX f (mulPoly' f a k (p >>> 1))

/--
The product of the element `a` and the polynomial `p` modulo `x^n + f`. The width `m` of `p` is
independent of `n`, so `p` need not be reduced.
-/
def mulPoly (f : BitVec n) (p : BitVec m) (a : BitVec n) : BitVec n := mulPoly' f a m p

/-- The product of two elements. -/
def mul (f a b : BitVec n) : BitVec n := mulPoly f a b

/--
The carry-less product: the product of `a` and `b` as polynomials over `GF(2)`, of degree at
most `2 * n - 2`. It is `mulPoly` with the modulus `x^(2 * n)`, which no coefficient reaches.
-/
def clmul (a b : BitVec n) : BitVec (2 * n) := mulPoly 0#(2 * n) a (b.setWidth (2 * n))

/-- The remainder of the polynomial `p` modulo `x^n + f`. -/
def reduce (f : BitVec n) (p : BitVec m) : BitVec n := mulPoly f p 1#n

/-- The square of an element. -/
def square (f a : BitVec n) : BitVec n := mul f a a

/--
`pow' f a k e` is `a` to the power `e % 2 ^ k`, by squaring: the power for `e / 2` is squared,
and multiplied by `a` if `e` is odd.
-/
def pow' (f a : BitVec n) : Nat → Nat → BitVec n
  | 0, _ => 1#n
  | k + 1, e =>
    let s := square f (pow' f a k (e / 2))
    if e % 2 = 1 then mul f s a else s

/--
The power `a ^ e` by squaring, with at most `2 * (e.log2 + 1)` products. `pow f a 0 = 1` for
every `a`, zero included.
-/
def pow (f a : BitVec n) (e : Nat) : BitVec n := pow' f a (e.log2 + 1) e

/--
The power `a ^ (2 ^ n - 2)`, and `0` at `0`. If `x^n + f` is irreducible, the ring is a field
with `2 ^ n` elements and `inv f a` is the multiplicative inverse of every `a ≠ 0`. This module
does not prove that. If `x^n + f` is reducible, `inv f a` is still this power, which need not be
an inverse even when `a` has one.
-/
def inv (f a : BitVec n) : BitVec n := if a = 0#n then 0#n else pow f a (2 ^ n - 2)

end Veir.Data.BinaryField

end
