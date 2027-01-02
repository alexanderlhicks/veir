module

meta import Veir.Data.BinaryField

/-!
# Tests of the binary-field operations

Known answers in `GF(2^8)` and `GF(2^64)` with the modulus `x^n + x^4 + x^3 + x + 1`, where
`f = 0x1b`, then `GF(2^8)` with a second modulus, the reducible modulus `x^2` and `inv 0` at
width 1. A product over 2000000 coefficients and a power over 2000000 bits of the exponent check
that `mulPoly'` and `pow'` fit in the stack of `lake test`. Examples check lemmas as `simp`,
`grind`, `ac_rfl` and `rw` use them.
-/

namespace UnitTest.BinaryField

open Veir.Data.BinaryField

/-! ## `GF(2^8)` -/

-- agreement with values computed independently in `GF(2)[x]` and modulo
-- `x^8 + x^4 + x^3 + x + 1`, first the examples of FIPS 197 (2001), sections 4.1 to 4.2.1.
-- The independent computation uses schoolbook carry-less products, long division by the
-- modulus, square-and-multiply for powers and the extended Euclidean algorithm for inverses.
-- `zero_mul`, `mul_zero`, `one_mul` and `mul_one` give the products with `0` and `1`, and
-- `mul_comm` gives the products with the factors exchanged.
#guard add 0x57#8 0x83#8 = 0xd4#8
#guard mul 0x1b#8 0x57#8 0x83#8 = 0xc1#8
#guard mul 0x1b#8 0x57#8 0x13#8 = 0xfe#8
#guard mul 0x1b#8 0x80#8 0x02#8 = 0x1b#8  -- `x^7 * x = x^8`, which equals `f` modulo `x^8 + f`
#guard mul 0x1b#8 0x80#8 0x80#8 = 0x9a#8
#guard mul 0x1b#8 0xff#8 0xff#8 = 0x13#8
#guard square 0x1b#8 0x57#8 = 0xa5#8
-- carry-less products, and the remainders of `x^8`, `x^15` and a carry-less product
#guard clmul 0x57#8 0x83#8 = 0x2b79#16
#guard clmul 0xff#8 0xff#8 = 0x5555#16
#guard reduce 0x1b#8 0x0100#16 = 0x1b#8
#guard reduce 0x1b#8 0x8000#16 = 0x2f#8
#guard reduce 0x1b#8 0x2b79#16 = 0xc1#8
#guard reduce 0x1b#8 0x5#4 = 0x05#8  -- narrower than `n`
#guard reduce 0x1b#8 (1#24 <<< 16) = 0x5e#8  -- `x^16`, wider than `2 * n`
-- powers, with `0 ^ 5 = 0`, and inverses. `pow_zero` gives `a ^ 0 = 1` for every `a`, `0`
-- included, and `inv_zero` gives `inv f 0 = 0`.
#guard pow 0x1b#8 0x00#8 5 = 0x00#8
#guard pow 0x1b#8 0x57#8 5 = 0x94#8
#guard pow 0x1b#8 0x57#8 255 = 0x01#8
#guard pow 0x1b#8 0x57#8 0xdeadbeefcafef00d = 0x26#8
#guard inv 0x1b#8 0x53#8 = 0xca#8
-- `inv` maps `0` to `0`, and the product of each nonzero element and its inverse is `1`
#guard (List.range 256).all fun a =>
  let x := BitVec.ofNat 8 a
  if a = 0 then inv 0x1b#8 x == 0#8 else mul 0x1b#8 x (inv 0x1b#8 x) == 1#8

/-! ## `GF(2^64)` -/

-- agreement of each operation with values computed independently in `GF(2)[x]`, by the methods
-- of the `GF(2^8)` section, and modulo `x^64 + x^4 + x^3 + x + 1`, with products whose
-- coefficients reach `x^126`, the remainders of `x^64` and `x^127`, powers with exponents up to
-- `2 ^ 64`, and inverses
#guard add 0x01090913877ed8ed#64 0x66ab35ac2768468f#64 = 0x67a23cbfa0169e62#64
#guard mul 0x1b#64 0x01090913877ed8ed#64 0x66ab35ac2768468f#64 = 0x50c4519dc383744a#64
#guard mul 0x1b#64 0xa7715ae18f12a3b5#64 0x05743059f43fa4f5#64 = 0xeb64cd9cd9cda6df#64
#guard mul 0x1b#64 0x8000000000000000#64 0x02#64 = 0x1b#64  -- `x^63 * x = x^64`
#guard mul 0x1b#64 0x8000000000000000#64 0x8000000000000000#64 = 0xc00000000000005a#64
#guard mul 0x1b#64 0xffffffffffffffff#64 0xffffffffffffffff#64 = 0x5555555555555513#64
#guard square 0x1b#64 0x01090913877ed8ed#64 = 0x400e138f579b4f26#64
#guard clmul 0x01090913877ed8ed#64 0x66ab35ac2768468f#64 = 0x0065fb9235492e27551a38996283956b#128
#guard reduce 0x1b#64 0x00000000000000010000000000000000#128 = 0x1b#64
#guard reduce 0x1b#64 0x80000000000000000000000000000000#128 = 0x80000000000000af#64
#guard reduce 0x1b#64 0x0065fb9235492e27551a38996283956b#128 = 0x50c4519dc383744a#64
#guard pow 0x1b#64 0x01090913877ed8ed#64 5 = 0x2922c969b96878ae#64
#guard pow 0x1b#64 0x01090913877ed8ed#64 (2 ^ 64 - 1) = 0x01#64
#guard pow 0x1b#64 0x01090913877ed8ed#64 (2 ^ 64) = 0x01090913877ed8ed#64
#guard pow 0x1b#64 0x01090913877ed8ed#64 0xdeadbeefcafef00d = 0xc35810fd3ec08baf#64
#guard inv 0x1b#64 0x02#64 = 0x800000000000000d#64
#guard inv 0x1b#64 0x01090913877ed8ed#64 = 0xe47675eda8faf6c1#64

/-! ## `GF(2^8)` with a second modulus -/

-- `mul` and `inv` depend on `f`: with `x^8 + x^4 + x^3 + x^2 + 1`, where `f = 0x1d`, the
-- product of `0x57` and `0x83` is `0x31`, not the `0xc1` of `f = 0x1b`
#guard mul 0x1d#8 0x57#8 0x83#8 = 0x31#8
#guard inv 0x1d#8 0x57#8 = 0x61#8
#guard mul 0x1d#8 0x57#8 0x61#8 = 0x01#8

/-! ## The reducible modulus `x^2` -/

-- the modulus `x^2`: `x` is a zero divisor, and `inv` of the unit `1 + x` is not its inverse
#guard mul 0#2 2#2 2#2 = 0#2
#guard mul 0#2 3#2 3#2 = 1#2
#guard inv 0#2 3#2 = 1#2

/-! ## The product in constant stack space -/

-- `mulPoly'` over 2000000 coefficients of an 8-bit polynomial is `0x57 * 0x83`. Without
-- `mulPoly'_eq_mulPolyTR'`, the recursion of `mulPoly'` exceeds the stack of `lake test`.
#guard mulPoly' 0x1b#8 0x57#8 2000000 0x83#8 = 0xc1#8

/-! ## The power in constant stack space -/

-- `pow'` over 2000000 bits of the exponent 5 is `0x57 ^ 5`. Without `pow'_eq_powTR'`, the
-- recursion of `pow'` exceeds the stack of `lake test`.
#guard pow' 0x1b#8 0x57#8 2000000 5 = 0x94#8

/-! ## `inv 0` at width 1 -/

-- the modulus `x + 1`: `inv 0` is `0`, not the power `0 ^ (2 ^ 1 - 2) = 1`
#guard inv 1#1 0#1 = 0#1

/-! ## The equations at zero and one, as `simp` uses them -/

example {n : Nat} (f a : BitVec n) :
    mul f (add (mul f 1#n a) (mul f (mul f a 0#n) a)) 1#n = a := by simp
example {n : Nat} (f : BitVec n) : add (square f 1#n) (square f 0#n) = 1#n := by simp

/-! ## The unfolding equations of the recursions, as `simp` uses them -/

example {n m : Nat} (f a : BitVec n) (p : BitVec m) :
    mulPoly' f a 1 p = if p.getLsbD 0 then a else 0#n := by simp
example {n : Nat} (f a : BitVec n) (e : Nat) :
    pow' f a 1 e = if e % 2 = 1 then mul f (square f 1#n) a else square f 1#n := by simp

/-! ## The ring laws and the Frobenius law, as `grind` and `ac_rfl` use them -/

example {n : Nat} (f a b c : BitVec n) : mul f a (mul f b c) = mul f c (mul f b a) := by grind
example {n : Nat} (f a b c : BitVec n) : mul f a (mul f b c) = mul f (mul f c a) b := by ac_rfl
example {n : Nat} (f a b c : BitVec n) : mul f a (add b c) = add (mul f c a) (mul f b a) := by
  grind
example {n : Nat} (f a b c : BitVec n) : mul f (add a b) c = add (mul f c a) (mul f b c) := by
  grind
example {n : Nat} (f a b : BitVec n) : square f (add a b) = add (square f a) (square f b) := by
  grind

/-! ## `getLsbD_clmul`, as a proof about the bits of `clmul` rewrites with it -/

-- bit 1 of the carry-less product is `a₀ b₁ + a₁ b₀` at every width
example {n : Nat} (a b : BitVec n) :
    (clmul a b).getLsbD 1 = (a.getLsbD 0 && b.getLsbD 1 ^^ a.getLsbD 1 && b.getLsbD 0) := by
  rw [getLsbD_clmul]
  grind [List.range_succ]

end UnitTest.BinaryField
