module

public import Veir.Data.PrimeField.Basic
import Veir.Data.PrimeField.Lemmas

/-!
# Pocklington's primality criterion

`IsPrime.of_pocklington` proves `IsPrime p` from a witness `a` and a list `qs` of primes whose
product `F` divides `p - 1`, with `p ≤ F * (F + 1) + 1`. Its hypotheses on `a` use `Nat.powMod`,
which computes a modular power by repeated squaring: one power for `p - 1` and one for each entry
of `qs`.

The proof has two steps. `IsPrime.exists_mem_dvd_of_dvd_prod` shows that if `c ≠ 1` divides a
product of primes, one of those primes divides `c`. `IsPrime.prod_lt_of_dvd_of_ne_one` shows that
every divisor of `p` other than 1 exceeds `F`, so `p` is not a product of two such divisors.
-/

public section

namespace Veir.Data.IsPrime

open Lean.Grind

/-- If `c ≠ 1` divides the product of the primes `qs`, some prime in `qs` divides `c`. -/
theorem exists_mem_dvd_of_dvd_prod {qs : List Nat} (hq : ∀ q ∈ qs, IsPrime q) {c : Nat}
    (hc : c ∣ qs.prod) (h1 : c ≠ 1) : ∃ q ∈ qs, q ∣ c := by
  induction qs with
  | nil => simp_all
  | cons q qs ih =>
    rw [List.prod_cons] at hc
    rcases (hq q (.head _)).eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right c q) with hg | hg
    · have := Nat.Coprime.dvd_of_dvd_mul_left hg hc
      grind
    · exact ⟨q, .head _, Nat.gcd_eq_right_iff_dvd.mp hg⟩

/-- Let `qs` be a list of primes with product `F`, and let `p = F * r + 1`. Let `a` satisfy
`a ^ (p - 1) % p = 1`, and let `a ^ ((p - 1) / q) % p - 1` be coprime to `p` for each `q` in `qs`.
Then every divisor `e ≠ 1` of `p` exceeds `F`: modulo `e`, the powers of `a ^ r` are `F` distinct
units. -/
theorem prod_lt_of_dvd_of_ne_one {p a r e : Nat} {qs : List Nat} (hp : p = qs.prod * r + 1)
    (hq : ∀ q ∈ qs, IsPrime q) (ha : Nat.powMod a (p - 1) p = 1)
    (hg : ∀ q ∈ qs, Nat.Coprime (Nat.powMod a ((p - 1) / q) p - 1) p) (he : e ∣ p)
    (he1 : e ≠ 1) : qs.prod < e := by
  have : NeZero e := ⟨by rintro rfl; omega⟩
  have he2 : 1 < e := by have := NeZero.ne e; omega
  have hp1 : p - 1 = qs.prod * r := by omega
  simp only [hp1, Nat.powMod_def] at ha hg
  have hpow (k : Nat) : (Fin.ofNat e a ^ r) ^ k = 1 ↔ a ^ (r * k) % p % e = 1 := by
    rw [← Fin.pow_mul, Fin.ofNat_pow]
    grind [Nat.mod_mod_of_dvd, Nat.mod_eq_of_lt]
  have hyF : (Fin.ofNat e a ^ r) ^ qs.prod = 1 := by
    rw [hpow, Nat.mul_comm, ha, Nat.mod_eq_of_lt he2]
  refine Fin.lt_of_pow_eq_one_of_forall_pow_ne_one he2 hyF fun d hd0 hdF hyd => ?_
  -- `g = Nat.gcd d F` is a proper divisor of `F` with `(a ^ r) ^ g = 1`, and `q` divides `F / g`
  have hyg := Fin.pow_gcd_eq_one hyd hyF
  have hle := Nat.gcd_le_left qs.prod hd0
  obtain ⟨c, hc⟩ := Nat.gcd_dvd_right d qs.prod
  obtain ⟨q, hqm, u, rfl⟩ := exists_mem_dvd_of_dvd_prod hq (c := c) (by grind [Nat.dvd_mul_left])
    (by grind)
  have hq0 : 0 < q := by have := (hq q hqm).two_le; omega
  have hdiv : qs.prod * r / q = r * (d.gcd qs.prod * u) :=
    Nat.div_eq_of_eq_mul_right hq0 (by grind)
  -- So `a ^ ((p - 1) / q) % p` is 1 modulo `e`, and `e` divides both arguments of `Nat.Coprime`
  -- in `hg`
  have hx : a ^ (qs.prod * r / q) % p % e = 1 := by
    rw [hdiv, ← hpow, Fin.pow_mul, hyg, Semiring.one_pow]
  exact he1 (((hg q hqm).coprime_dvd_left (by grind [Nat.dvd_sub_mod])).eq_one_of_dvd he)

/-- Pocklington's criterion: let `qs` be a list of primes with product `F`, and let
`p = F * r + 1` with `r ≤ F + 1`. Let one witness `a` serve every `q` in `qs`:
`a ^ (p - 1) % p = 1`, and `a ^ ((p - 1) / q) % p - 1` is coprime to `p` for each `q` in `qs`.
Then `p` is prime. The hypotheses use `Nat.powMod`, which computes a modular power by repeated
squaring. -/
theorem of_pocklington {p a r : Nat} {qs : List Nat} (hp : p = qs.prod * r + 1)
    (hr : r ≤ qs.prod + 1) (hq : ∀ q ∈ qs, IsPrime q) (ha : Nat.powMod a (p - 1) p = 1)
    (hg : ∀ q ∈ qs, Nat.Coprime (Nat.powMod a ((p - 1) / q) p - 1) p) : IsPrime p := by
  have h1 : p ≠ 1 := by rintro rfl; simp [Nat.powMod_zero] at ha
  have hF0 : qs.prod ≠ 0 := by grind
  refine ⟨by omega, fun d ⟨c, hc⟩ => Classical.byContradiction fun h => ?_⟩
  -- Both factors of `p = d * c` exceed `F`, so `(F + 1) * (F + 1) ≤ p ≤ F * (F + 1) + 1`
  have h₁ := prod_lt_of_dvd_of_ne_one hp hq ha hg ⟨c, hc⟩ (by grind)
  have h₂ := prod_lt_of_dvd_of_ne_one hp hq ha hg ⟨d, by rw [hc, Nat.mul_comm]⟩
    (by rintro rfl; grind)
  have := Nat.mul_le_mul h₁ h₂
  have := Nat.mul_le_mul_left qs.prod hr
  grind

/-- info: 'Veir.Data.IsPrime.of_pocklington' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms of_pocklington

end Veir.Data.IsPrime

end
