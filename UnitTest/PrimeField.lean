module

import Veir.Data.PrimeField
import all Veir.Data.PrimeField.Basic

namespace UnitTest.PrimeField

open Veir.Data Veir.Data.PrimeField

/-! # `PrimeField`: known answers, laws and the `simp` and `grind` sets -/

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
example (p : Nat) (a : Fin p) (n : Nat) : (a ^ n).val = a.val ^ n % p := by grind

/-! ## `inv` and `div`: `a * inv a = 1` for `a ≠ 0` and prime `p`, `inv 0 = 0` and `div a 0 = 0` -/

#guard inv (7 : Fin babybear) = 862828252 ∧ inv (3 : Fin koalabear) = 710235478
#guard inv (3 : Fin mersenne31) = 1431655765 ∧ inv (2 : Fin goldilocks) = 9223372034707292161
#guard inv (7 : Fin goldilocks) = 7 ^ (goldilocks - 2) ∧ inv (7 : Fin babybear) = 7 ^ (babybear - 2)
#guard inv (0 : Fin goldilocks) = 0 ∧ div (5 : Fin goldilocks) 0 = 0 ∧ inv (0 : Fin 1) = 0
#guard inv (3 : Fin 7) = 5 ∧ inv (6 : Fin 7) = 6 ∧ inv (1 : Fin 2) = 1
-- `/` on `Fin p` divides the representatives and rounds down. `div` multiplies by `inv`.
#guard (6 : Fin 7) / 4 = 1 ∧ div (6 : Fin 7) 4 = 5
example : inv (7 : Fin goldilocks) = 2635249152773512046 := by decide +kernel

/-! ## A proof of `IsPrime 7` lets `mul_inv_cancel` apply in `Fin 7`, and 1 and 6 are not prime -/

local instance : IsPrime 7 where
  two_le := by decide
  eq_one_or_self_of_dvd d h := (by decide : ∀ d < 8, d ∣ 7 → d = 1 ∨ d = 7) d
    (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h)) h
example (a : Fin 7) (h : a ≠ 0) : a * inv a = 1 := mul_inv_cancel h
example : ¬ IsPrime 1 ∧ ¬ IsPrime 6 := ⟨(nomatch ·.two_le), fun ⟨_, h⟩ => nomatch h 2 ⟨3, rfl⟩⟩

/-! ## Composite moduli: `a * inv a` is `Fin.ofNat p (a.val.gcd p)`, which need not be 1 -/

#guard (2 : Fin 6) * inv 2 = 2 ∧ (3 : Fin 6) * inv 3 = 3 ∧ (4 : Fin 6) * inv 4 = 2
#guard (5 : Fin 6) * inv 5 = 1 ∧ (2 : Fin 9) * inv 2 = 1 ∧ (6 : Fin 9) * inv 6 = 3
-- The power `a ^ (p - 2)` does not invert the unit 2 modulo 9.
#guard (2 : Fin 9) ^ (9 - 2) = 2 ∧ inv (2 : Fin 9) = 5

/-! ## `simp` and `grind` give each operation's representative, and `simp` proves its bound `< p` -/

section
variable {p : Nat} [NeZero p] (x y z k : Nat) (i j : Int) (a b : Fin p)

example (hx : x < p) (hy : y < p) : ((⟨x, hx⟩ : Fin p) + ⟨y, hy⟩).val = (x + y) % p ∧
    ((⟨x, hx⟩ : Fin p) - ⟨y, hy⟩).val = (p - y + x) % p ∧
    ((⟨x, hx⟩ : Fin p) * ⟨y, hy⟩).val = x * y % p ∧ (-(⟨x, hx⟩ : Fin p)).val = (p - x) % p ∧
    ((⟨x, hx⟩ : Fin p) ^ k).val = x ^ k % p := and_self_iff.mp ⟨by simp, by grind⟩
example : (Fin.ofNat p x + Fin.ofNat p y).val < p ∧ (Fin.ofNat p x - Fin.ofNat p y).val < p ∧
    (Fin.ofNat p x * Fin.ofNat p y).val < p ∧ (-Fin.ofNat p x).val < p ∧ (a ^ k).val < p := by simp

/-! ## `simp` combines operations on casts of one kind, but `-` on `Fin.ofNat` gives `ofInt` -/

example : (Fin.ofNat p x - Fin.ofNat p y).val = ((x - y : Int) % p).toNat := by simp
-- Operands that are numerals, casts of variables and nested casts
example : ofInt p 2 + ofInt p (-1) + ofInt p j = ofInt p (2 + -1 + j) := by simp
example : ofInt p x * ofInt p j - ofInt p 2 = ofInt p (x * j - 2) := by simp
example : -ofInt p (-1) = ofInt p 1 ∧ -ofInt p x = ofInt p (-x) ∧ ofInt p (i - i) = 0 := by simp
example : Fin.ofNat p y + Fin.ofNat p 2 * Fin.ofNat p x = Fin.ofNat p (y + 2 * x) ∧
    -Fin.ofNat p 2 = ofInt p (-2) := by simp
example : Fin.ofNat p 3 - Fin.ofNat p 1 = ofInt p 2 ∧
    (Fin.ofNat p x - Fin.ofNat p y) * ofInt p j = ofInt p ((x - y : Int) * j) := by simp
-- `simp` does not turn a cast into the other cast, and it moves a power out of a cast
example : ofInt p x = Fin.ofNat p x ∧ ofInt p (-1) = -1 := by (fail_if_success simp); grind
example : Fin.ofNat p x ^ k = Fin.ofNat p (x ^ k) ∧ ofInt p i ^ k = ofInt p (i ^ k) := by simp
-- `simp` takes the value of a cast of a power to the power modulo `p`
example : (Fin.ofNat p (x ^ k)).val = x ^ k % p ∧ (Fin.ofNat p (2 ^ k)).val = 2 ^ k % p ∧
    (ofInt p (i ^ k)).val = (i ^ k % p).toNat ∧ (Fin.ofNat p (p ^ k)).val = p ^ k % p ∧
    (Fin.ofNat 7 (3 ^ k)).val = 3 ^ k % 7 := by simp
example (h : x ^ k < p) : (Fin.ofNat p (x ^ k)).val = x ^ k := by simp [Nat.mod_eq_of_lt h]
#guard_msgs in
example : (Fin.ofNat p 7 ^ (2 ^ 64 - 1 : Nat)).val = (7 % p) ^ (2 ^ 64 - 1) % p ∧
    (ofInt p 7 ^ (2 ^ 64 - 1 : Nat)).val = (7 % (p : Int)).toNat ^ (2 ^ 64 - 1) % p := by simp
#guard_msgs in
example (a b : Fin goldilocks) (ha : a = Fin.ofNat goldilocks 7 ^ (2 ^ 64 - 1 : Nat))
    (hb : b = ofInt goldilocks 7 ^ (2 ^ 64 - 1 : Nat)) : a + 0 = a ∧ b + 0 = b := by simp [ha, hb]

/-! ## `grind` also rewrites powers of casts and combines operations on casts of both kinds -/

example : (Fin.ofNat p x ^ k).val = x ^ k % p ∧ (ofInt p i ^ k).val = (i ^ k % p).toNat := by grind
example : -Fin.ofNat p x * (Fin.ofNat p y - Fin.ofNat p x) = ofInt p (-x * (y - x)) := by grind
example : -(ofInt p i + ofInt p j) * ofInt p i ^ k = ofInt p (-(i + j) * i ^ k) := by grind
example : ofInt p x + Fin.ofNat p y = Fin.ofNat p (x + y) := by grind
example : ofInt p i + Fin.ofNat p y = ofInt p (i + y) := by grind
-- `grind` identifies a cast of a numeral or of `i + 1` with the ring expression
example : ofInt p 2 * a = 2 * a ∧ ofInt p (-3) * a = -(3 * a) ∧ ofInt p (-2) = -2 ∧
    ofInt p (i + 1) = ofInt p i + 1 ∧ Fin.ofNat p 2 * a = a + a := by grind
example : (Fin.ofNat p x - Fin.ofNat p y - Fin.ofNat p z).val = ((x - y - z : Int) % p).toNat ∧
    Fin.ofNat p x - Fin.ofNat p y + Fin.ofNat p y = Fin.ofNat p x := by grind
-- Core's `simp` lemma `Fin.ofNat_zero` turns `Fin.ofNat p 0` into `0`, which leaves mixed operands
example : Fin.ofNat p x * Fin.ofNat p 0 = 0 ∧ -Fin.ofNat p 0 = 0 := by grind

/-! ## `simp` and `grind` prove the laws of `inv` and `div` -/

example : div a b = a * inv b ∧ inv (0 : Fin p) = 0 ∧ (inv a).val < p ∧
    (inv a).val = ((Nat.extendedGcd a.val p).coeffA % p).toNat := by simp
example : div a 0 = 0 ∧ (inv a).val = ((Nat.extendedGcd a.val p).coeffA % p).toNat := by grind
example [IsPrime p] (h : a * b = 1) : inv a = b := by grind
example [IsPrime p] : inv (inv a) = a := by grind
example [IsPrime p] (h : a ≠ 0) : a * inv a = 1 := by simp [h]
end
-- With `IsPrime p` alone, the low-priority instance `IsPrime.neZero` supplies `NeZero p`
example {p : Nat} [IsPrime p] (a b : Fin p) (h : b ≠ 0) : div a b * b = a := by grind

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
