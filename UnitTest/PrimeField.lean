module

import Veir.Data.PrimeField
import all Veir.Data.PrimeField.Basic

namespace UnitTest.PrimeField

open Veir.Data Veir.Data.PrimeField

/-! # `PrimeField`: known answers, laws, primality proofs and the `simp` set `prime_field` -/

-- The moduli of BabyBear, KoalaBear, Mersenne31 and Goldilocks
abbrev babybear : Nat := 2013265921
abbrev koalabear : Nat := 2130706433
abbrev mersenne31 : Nat := 2147483647
abbrev goldilocks : Nat := 18446744069414584321

/-! ## Representatives wrap around modulo `p`, also for negative integers -/

#guard Fin.ofNat 7 10 = 3 ∧ ofInt 7 (-8) = 6 ∧ ofInt 7 (-7) = 0
#guard Fin.ofNat babybear (babybear - 1) + 2 = 1 ∧ (3 : Fin babybear) - 10 = 2013265914
#guard -(5 : Fin babybear) = 2013265916 ∧ Fin.ofNat mersenne31 (2 ^ 64) = 4
#guard Fin.ofNat goldilocks (2 ^ 64) = 4294967295 ∧ ofInt goldilocks (-3) = 18446744069414584318

/-! ## Powers with exponents near `2^64`, by compiled code and by the kernel -/

#guard (7 : Fin babybear) ^ (2 ^ 64 - 1 : Nat) = 1736329461
#guard (7 : Fin koalabear) ^ (2 ^ 64 - 1 : Nat) = 918213751
#guard (7 : Fin mersenne31) ^ (2 ^ 64 + 1 : Nat) = 52958638
#guard (7 : Fin goldilocks) ^ (2 ^ 64 - 1 : Nat) = 1753635133440165772
#guard (7 : Fin goldilocks) ^ (goldilocks - 1) = 1 ∧ (0 : Fin goldilocks) ^ 0 = 1
example : Fin.ofNat goldilocks 7 ^ (2 ^ 64 - 1 : Nat) = 1753635133440165772 := by decide +kernel

/-! ## `inv` and `div`: `a * inv a = 1` for `a ≠ 0` and prime `p`, `inv 0 = 0` and `div a 0 = 0` -/

#guard inv (7 : Fin babybear) = 862828252 ∧ inv (3 : Fin koalabear) = 710235478
#guard inv (3 : Fin mersenne31) = 1431655765 ∧ inv (2 : Fin goldilocks) = 9223372034707292161
#guard inv (7 : Fin goldilocks) = 7 ^ (goldilocks - 2) ∧ inv (7 : Fin babybear) = 7 ^ (babybear - 2)
#guard inv (0 : Fin goldilocks) = 0 ∧ div (5 : Fin goldilocks) 0 = 0
#guard inv (3 : Fin 7) = 5 ∧ inv (6 : Fin 7) = 6 ∧ inv (1 : Fin 2) = 1
-- `/` on `Fin p` divides the representatives and rounds down. `div` multiplies by `inv`.
#guard (6 : Fin 7) / 4 = 1 ∧ div (6 : Fin 7) 4 = 5
example : inv (7 : Fin goldilocks) = 2635249152773512046 := by decide +kernel

/-! ## Trial division decides `IsPrime`: 2 and 7 are prime, 0, 1, 6, 9 and `1009 * 1013` are not -/

example : IsPrime 2 ∧ IsPrime 7 ∧ ¬ IsPrime 0 ∧ ¬ IsPrime 1 ∧ ¬ IsPrime 6 ∧ ¬ IsPrime 9 := by decide
example : ¬ IsPrime (1009 * 1013) := by decide +kernel
-- `#guard` evaluates the instance in compiled code: Mersenne31 is prime, `1009 * 1013` is not
#guard decide (IsPrime mersenne31) && !decide (IsPrime (1009 * 1013))

/-! ## `IsPrime.of_pocklington` proves the four moduli prime, so `mul_inv_cancel` applies -/

-- `p = qs.prod * r + 1`: `qs.prod` is a power of 2 for the first three and `151 * 331` for
-- Mersenne31, whose `p - 1` is `2 * 3 ^ 2 * 7 * 11 * 31 * 151 * 331`
local instance : IsPrime goldilocks :=
  .of_pocklington (qs := List.replicate 32 2) (r := 2 ^ 32 - 1) (a := 7) rfl (by decide)
    (by decide) (by decide +kernel) (by decide +kernel)
example : IsPrime babybear ∧ IsPrime koalabear ∧ IsPrime mersenne31 :=
  ⟨.of_pocklington (qs := List.replicate 27 2) (r := 15) (a := 31) rfl (by decide) (by decide)
      (by decide +kernel) (by decide +kernel),
    .of_pocklington (qs := List.replicate 24 2) (r := 127) (a := 3) rfl (by decide) (by decide)
      (by decide +kernel) (by decide +kernel),
    .of_pocklington (qs := [151, 331]) (r := 42966) (a := 7) rfl (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)⟩
example (a : Fin goldilocks) (h : a ≠ 0) : a * inv a = 1 := mul_inv_cancel h
-- `hq` takes any proof of `IsPrime`. Here the prime in `qs` has its own certificate:
-- `2 ^ 64 - 59 = 5594472617641 * 3297316 + 1` and `5594472617641 = 2131 * 15331 * 171240 + 1`
example : IsPrime (2 ^ 64 - 59) :=
  have h : IsPrime 5594472617641 :=
    .of_pocklington (qs := [2131, 15331]) (r := 171240) (a := 13) rfl (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  .of_pocklington (qs := [5594472617641]) (r := 3297316) (a := 2) rfl (by decide)
    (by simp [h]) (by decide +kernel) (by decide +kernel)

/-! ## Hypotheses of `IsPrime.of_pocklington`: the bound on `r` is attained, and none is spare -/

-- The empty list has product 1: `2 = 1 * 1 + 1`, and `3 = 1 * 2 + 1` with `r = qs.prod + 1`
example : IsPrime 2 ∧ IsPrime 3 :=
  ⟨.of_pocklington (qs := []) (r := 1) (a := 1) rfl (by decide) (by decide) (by decide)
      (by decide),
    .of_pocklington (qs := []) (r := 2) (a := 2) rfl (by decide) (by decide) (by decide)
      (by decide)⟩
-- `qs` may repeat a prime, and `r` may share a factor with `qs.prod`: `17 = (2 * 2) * 4 + 1`
example : IsPrime 17 :=
  .of_pocklington (qs := [2, 2]) (r := 4) (a := 3) rfl (by decide) (by decide) (by decide)
    (by decide)
-- Each example below gives the criterion one false hypothesis. The other four hold at a number
-- that is not prime, so the criterion without that hypothesis would prove 1, 4 or 15 prime.
example : ¬ IsPrime 1 ∧ ¬ IsPrime 4 ∧ ¬ IsPrime 15 := by decide
example (hp : 15 = [2].prod * 3 + 1) : IsPrime 15 :=
  .of_pocklington (a := 14) hp (by decide) (by decide) (by decide) (by decide)
example (hr : 3 ≤ ([] : List Nat).prod + 1) : IsPrime 4 :=
  .of_pocklington (r := 3) (a := 1) rfl hr (by decide) (by decide) (by decide)
example (hq : ∀ q ∈ [14], IsPrime q) : IsPrime 15 :=
  .of_pocklington (r := 1) (a := 14) rfl (by decide) hq (by decide) (by decide)
example (ha : Nat.powMod 3 (15 - 1) 15 = 1) : IsPrime 15 :=
  .of_pocklington (qs := [2, 7]) (r := 1) rfl (by decide) (by decide) ha (by decide)
example (hg : ∀ q ∈ [2, 7], (Nat.powMod 4 ((15 - 1) / q) 15 - 1).Coprime 15) : IsPrime 15 :=
  .of_pocklington (r := 1) rfl (by decide) (by decide) (by decide) hg
-- `1 = 1 * 0 + 1` with the empty list: `ha` is false for every `a`, since `a ^ 0 % 1 = 0`
example (a : Nat) (ha : Nat.powMod a (1 - 1) 1 = 1) : IsPrime 1 :=
  .of_pocklington (qs := []) (r := 0) rfl (by decide) (by decide) ha (by simp)

/-! ## Composite moduli: `a * inv a` is `Fin.ofNat p (a.val.gcd p)`, which need not be 1 -/

#guard (2 : Fin 6) * inv 2 = 2 ∧ (3 : Fin 6) * inv 3 = 3 ∧ (4 : Fin 6) * inv 4 = 2
#guard (5 : Fin 6) * inv 5 = 1 ∧ (2 : Fin 9) * inv 2 = 1 ∧ (6 : Fin 9) * inv 6 = 3
-- The power `a ^ (p - 2)` does not invert the unit 2 modulo 9.
#guard (2 : Fin 9) ^ (9 - 2) = 2 ∧ inv (2 : Fin 9) = 5

/-! ## `simp [prime_field]` proves the bound `< p` of each operation's representative -/

section
variable {p : Nat} [NeZero p] (x y z k : Nat) (i j : Int) (a b : Fin p)

example : (Fin.ofNat p x + Fin.ofNat p y).val < p ∧ (Fin.ofNat p x - Fin.ofNat p y).val < p ∧
    (Fin.ofNat p x * Fin.ofNat p y).val < p ∧ (-Fin.ofNat p x).val < p ∧ (a ^ k).val < p := by
  simp [prime_field]

/-! ## `simp` combines operations on `ofInt` casts, and `simp [prime_field]` those on `Fin.ofNat` -/

example : (Fin.ofNat p x - Fin.ofNat p y).val = ((x - y : Int) % p).toNat := by simp [prime_field]
-- Operands that are numerals, casts of variables and nested casts
example : ofInt p 2 + ofInt p (-1) + ofInt p j = ofInt p (2 + -1 + j) := by simp
example : ofInt p x * ofInt p j - ofInt p 2 = ofInt p (x * j - 2) := by simp
example : -ofInt p (-1) = ofInt p 1 ∧ -ofInt p x = ofInt p (-x) ∧ ofInt p (i - i) = 0 := by simp
example : Fin.ofNat p y + Fin.ofNat p 2 * Fin.ofNat p x = Fin.ofNat p (y + 2 * x) ∧
    -Fin.ofNat p 2 = ofInt p (-2) := by simp [prime_field]
example : Fin.ofNat p 3 - Fin.ofNat p 1 = ofInt p 2 ∧ (Fin.ofNat p x - Fin.ofNat p y) * ofInt p j =
    ofInt p ((x - y : Int) * j) := by simp [prime_field]
-- `simp [prime_field]` leaves `ofInt p x` and `ofInt p (-1)` alone, and moves a power out of a cast
example : ofInt p x = Fin.ofNat p x ∧ ofInt p (-1) = -1 := by
  (fail_if_success simp [prime_field]); grind [=_ ofInt_natCast]
example : Fin.ofNat p x ^ k = Fin.ofNat p (x ^ k) ∧ ofInt p i ^ k = ofInt p (i ^ k) ∧
    (Fin.ofNat p (x ^ k)).val = x ^ k % p ∧ (Fin.ofNat p (2 ^ k)).val = 2 ^ k % p ∧
    (ofInt p (i ^ k)).val = (i ^ k % p).toNat ∧ (Fin.ofNat p (p ^ k)).val = p ^ k % p ∧
    (Fin.ofNat 7 (3 ^ k)).val = 3 ^ k % 7 := by simp [prime_field]
#guard_msgs in
example : (Fin.ofNat p 7 ^ (2 ^ 64 - 1 : Nat)).val = (7 % p) ^ (2 ^ 64 - 1) % p ∧
    (ofInt p 7 ^ (2 ^ 64 - 1 : Nat)).val = (7 % (p : Int)).toNat ^ (2 ^ 64 - 1) % p := by
  simp [prime_field]

/-! ## `grind` with the lemmas as arguments rewrites powers and combines casts of both kinds -/

example : (Fin.ofNat p x ^ k).val = x ^ k % p ∧ (ofInt p i ^ k).val = (i ^ k % p).toNat ∧
    -(ofInt p i + ofInt p j) * ofInt p i ^ k = ofInt p (-(i + j) * i ^ k) := by
  grind [Fin.ofNat_pow, ofInt_pow, val_ofInt]
example : -Fin.ofNat p x * (Fin.ofNat p y - Fin.ofNat p x) = ofInt p (-x * (y - x)) ∧
    ofInt p x + Fin.ofNat p y = Fin.ofNat p (x + y) ∧ ofInt p i + Fin.ofNat p y = ofInt p (i + y) ∧
    (Fin.ofNat p x - Fin.ofNat p y - Fin.ofNat p z).val = ((x - y - z : Int) % p).toNat ∧
    Fin.ofNat p x - Fin.ofNat p y + Fin.ofNat p y = Fin.ofNat p x := by
  grind [=_ ofInt_natCast, val_ofInt]
-- `grind` identifies a cast of a numeral or of `i + 1` with the ring expression
example : ofInt p 2 * a = 2 * a ∧ ofInt p (-3) * a = -(3 * a) ∧ ofInt p (-2) = -2 ∧
    ofInt p (i + 1) = ofInt p i + 1 ∧ Fin.ofNat p 2 * a = a + a := by grind

/-! ## `simp` and `grind` prove the laws of `inv` and `div` -/

example : div a b = a * inv b ∧ inv (0 : Fin p) = 0 ∧ (inv a).val < p ∧
    (inv a).val = ((Nat.extendedGcd a.val p).coeffA % p).toNat := by simp [prime_field]
example : div a 0 = 0 ∧ (inv a).val = ((Nat.extendedGcd a.val p).coeffA % p).toNat := by
  grind [val_inv]
example [IsPrime p] (h : a * b = 1) : inv a = b := by grind
example [IsPrime p] : inv (inv a) = a := by grind
example [IsPrime p] (h : a ≠ 0) : a * inv a = 1 := by simp [h]
-- With `IsPrime p` alone, the low-priority instance `IsPrime.neZero` supplies `NeZero p`
example {p : Nat} [IsPrime p] (a b : Fin p) (h : b ≠ 0) : div a b * b = a := by grind

/-! ## Plain `simp` uses no value equation of `+`, `-`, `*` or `-a` and moves no power into casts -/

example : (a + b).val = (a.val + b.val) % p ∧ (a - b).val = (p - b.val + a.val) % p ∧
    (a * b).val = a.val * b.val % p ∧ (-a).val = (p - a.val) % p ∧ (ofInt p i).val = (i % p).toNat ∧
    Fin.ofNat p x + Fin.ofNat p y = Fin.ofNat p (x + y) ∧ Fin.ofNat p x ^ k = Fin.ofNat p (x ^ k) ∧
    ofInt p i ^ k = ofInt p (i ^ k) := by (fail_if_success simp); simp [prime_field]
example : let x := (-(Fin.ofNat goldilocks 7 ^ (2 ^ 64 - 1 : Nat))).val; x + 0 = x := by simp
example : let x := (Fin.ofNat goldilocks 7 ^ (2 ^ 64 - 1 : Nat) + 1).val; x + 0 = x := by simp
#guard_msgs in
example (a b : Fin goldilocks) (ha : a = Fin.ofNat goldilocks 7 ^ (2 ^ 64 - 1 : Nat))
    (hb : b = ofInt goldilocks 7 ^ (2 ^ 64 - 1 : Nat)) : a + 0 = a ∧ b + 0 = b := by simp [ha, hb]
end

/-! ## In-build axiom guards of the headlines that live in core: the ring instance and power laws -/

/-- info: 'Lean.Grind.Fin.instCommRingFinOfNeZeroNat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lean.Grind.Fin.instCommRingFinOfNeZeroNat
/-- info: 'Fin.pow_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fin.pow_succ
/-- info: 'Fin.pow_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fin.pow_zero
/-- info: 'Fin.val_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fin.val_pow

end UnitTest.PrimeField
