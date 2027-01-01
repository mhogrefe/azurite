/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section15
public import Azurite.Texts.DLMF.Chapter10.Section9Products
public import Azurite.Texts.DLMF.Chapter10.Section12
public import Azurite.Texts.DLMF.Chapter10.Section14
public import Azurite.Texts.DLMF.Chapter10.Section22Fin
public import Azurite.Texts.DLMF.Chapter10.Section23Gegenbauer
public import Azurite.Texts.DLMF.Chapter11.Section4

@[expose] public section

/-!
# DLMF §11.4(iv) Expansions in Series of Bessel Functions

Source: <https://dlmf.nist.gov/11.4#iv>. All sums are absolutely convergent and are stated as `HasSum`.

* **11.4.19, 11.4.20**: both follow from one double series (`hasSum_struve_shift`) and `∑_k (−1)^k C(n,k)/(k + a) = n!Γ(a)/Γ(a+n+1)`.
* **11.4.18**: a double series (`geg_zero_core`) and the finite identity `sum_gegFin_alt_inv`, by telescoping.
* **11.4.21, 11.4.22**, first forms: 11.4.18 at `ν = 0, 1`. Second forms: the first forms give `𝐇₀(z) = (2/π)∫₀^{π/2} sin(z cos θ)dθ` and
  `𝐇₁(z) = (2/π)∫₀^{π/2} (1 − cos(z cos θ)) cos θ dθ` (termwise integration of 10.12.3); expand these integrands by 10.12.4 and 10.12.5 and integrate
  by 10.9.26.

The right-hand sides of 11.4.18 and 11.4.20 are undefined when `ν + ½ = 0, −1, −2, …` (a term with a zero denominator, and the factor
`1/Γ(ν + ½) = 0`), which the page does not exclude; the theorems do.
-/

open Complex Filter Topology Set Metric MeasureTheory
open scoped Real Nat Interval

namespace Azurite.DLMF

/-! ### 11.4.19 and 11.4.20 -/

/-- `∑_{k≤n} (−1)^k C(n,k)/(a + k) = n!Γ(a)/Γ(a + n + 1)`. -/
theorem sum_alt_choose_inv (n : ℕ) : ∀ {a : ℂ}, NonPole a →
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * ((-1) ^ k * (a + k)⁻¹) = (n ! : ℂ) * Gamma a / Gamma (a + n + 1) := by
  induction n with
  | zero =>
    intro a ha
    have h0 := ha.add_ne 0
    have h1 := ha.Gamma_succ 0
    have h2 := ha.Gamma_ne
    simp only [Nat.cast_zero, add_zero] at h0 h1
    simp only [zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, pow_zero, one_mul, Nat.cast_zero, add_zero, Nat.factorial_zero, h1]
    field_simp
  | succ n ih =>
    intro a ha
    have h := Finset.sum_choose_succ_mul (fun i _ => (-1 : ℂ) ^ i * (a + i)⁻¹) n
    have h1 := ih ha
    have h2 := ih (a := a + 1) (by simpa using ha.add 1)
    have e : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) * ((-1 : ℂ) ^ (i + 1) * (a + ((i + 1 : ℕ) : ℂ))⁻¹) =
        -∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) * ((-1) ^ i * (a + 1 + i)⁻¹) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show a + ((i + 1 : ℕ) : ℂ) = a + 1 + i by push_cast; ring, pow_succ]; ring
    have g1 := ha.Gamma_succ (n + 1)
    have g2 := ha.Gamma_succ 0
    have g3 := ha.Gamma_add_ne (n + 1)
    have g4 := ha.add_ne (n + 1)
    simp only [Nat.cast_zero, add_zero] at g2
    rw [h, h1, e, h2, g2, show a + 1 + (n : ℂ) + 1 = a + ((n + 1 : ℕ) : ℂ) + 1 by push_cast; ring, g1,
      show a + (n : ℂ) + 1 = a + ((n + 1 : ℕ) : ℂ) by push_cast; ring, Nat.factorial_succ]
    generalize Gamma (a + ((n + 1 : ℕ) : ℂ)) = G at *
    push_cast at g4 ⊢
    field_simp
    ring

/-- `∑_k u^k/(k!(a + k)) ∑_j (−u)^j/(j!Γ(c + k + j + 1)) = Γ(a)∑_n (−u)ⁿ/(Γ(a + n + 1)Γ(c + n + 1))`. -/
theorem hasSum_struve_shift {a : ℂ} (ha : NonPole a) (c u : ℂ) :
    HasSum (fun k : ℕ => u ^ k / ((k ! : ℂ) * (a + k)) * pseries (besselC (c + k)) u)
      (Gamma a * ∑' n : ℕ, (-1) ^ n * ((Gamma (a + n + 1))⁻¹ * (Gamma (c + n + 1))⁻¹) * u ^ n) := by
  obtain ⟨A, hA⟩ := exists_norm_inv_add_natCast_le a
  obtain ⟨C, hC0, hC⟩ := exists_norm_inv_Gamma_bound c
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  set F : ℕ × ℕ → ℂ := fun p => u ^ p.1 / ((p.1 ! : ℂ) * (a + p.1)) * (besselC (c + p.1) p.2 * u ^ p.2) with hF
  have hFs : Summable F := by
    have hr := Real.summable_pow_div_factorial ‖u‖
    refine Summable.of_norm_bounded ((hr.mul_of_nonneg hr (fun _ => by positivity) fun _ => by positivity).mul_left (A * C)) fun p => ?_
    have h1 := hA p.1
    have h2 := hC (p.1 + p.2)
    rw [Nat.cast_add, ← add_assoc] at h2
    have e : F p = (a + p.1)⁻¹ * (Gamma (c + p.1 + p.2 + 1))⁻¹ * (u ^ p.1 / (p.1 ! : ℂ) * ((-1) ^ p.2 * (u ^ p.2 / (p.2 ! : ℂ)))) := by
      simp only [hF, besselC, div_eq_mul_inv, mul_inv]; ring
    rw [e]
    simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_natCast]
    gcongr
  have h1 := hFs.hasSum.prod_fiberwise fun k => (hFs.prod_factor k).hasSum
  have e1 : ∀ k : ℕ, ∑' j, F (k, j) = u ^ k / ((k ! : ℂ) * (a + k)) * pseries (besselC (c + k)) u := fun k => by
    simp only [hF, pseries, tsum_mul_left]
  have e2 : ∑' p, F p = Gamma a * ∑' n : ℕ, (-1) ^ n * ((Gamma (a + n + 1))⁻¹ * (Gamma (c + n + 1))⁻¹) * u ^ n := by
    rw [hFs.tsum_prod' fun b => hFs.prod_factor b, tsum_tsum_eq_tsum_antidiagonal hFs, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hn : ((n ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have h3 : ∀ k ∈ Finset.range n.succ, F (k, n - k) =
        (-1) ^ n * (Gamma (c + n + 1))⁻¹ * u ^ n * ((n ! : ℂ))⁻¹ * ((n.choose k : ℂ) * ((-1) ^ k * (a + k)⁻¹)) := fun k hk => by
      have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have n1 : ((k ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
      have n2 : (((n - k)! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (n - k).factorial_ne_zero
      have s1 : (-1 : ℂ) ^ (n - k) = (-1) ^ n * (-1) ^ k := by
        have : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
        calc (-1 : ℂ) ^ (n - k) = (-1) ^ (n - k) * ((-1) ^ k * (-1) ^ k) := by rw [this, mul_one]
          _ = _ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk']
      have s2 : u ^ n = u ^ k * u ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hk']
      have s3 : c + (k : ℂ) + ((n - k : ℕ) : ℂ) + 1 = c + n + 1 := by rw [Nat.cast_sub hk']; ring
      simp only [hF, besselC]
      rw [s1, s2, s3, Nat.cast_choose ℂ hk']
      simp only [div_eq_mul_inv, mul_inv]
      field_simp
    rw [Finset.sum_congr rfl h3, ← Finset.mul_sum, sum_alt_choose_inv n ha]
    field_simp
  rw [← e2]
  exact h1.congr_fun fun k => (e1 k).symm

theorem half_pow_two_mul (z : ℂ) (k : ℕ) : (1 / 2 * z) ^ k * (1 / 2 * z) ^ k = (1 / 4 * z ^ 2) ^ k := by
  rw [← mul_pow]; congr 1; ring

theorem struve_sqrt_pi_ne_zero : (√π : ℂ) ≠ 0 := by
  have := Real.sqrt_pos.2 Real.pi_pos
  exact_mod_cast this.ne'

theorem Gamma_half_complex : Gamma (1 / 2 : ℂ) = √π := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal, Real.Gamma_one_half_eq]

/-- `(z/(2π))^½ = (½z)^½/√π` for every `z`. -/
theorem div_two_pi_cpow_half' (z : ℂ) : (z / (2 * π)) ^ (1 / 2 : ℂ) = (1 / 2 * z) ^ (1 / 2 : ℂ) / √π := by
  have hππ : (√π : ℂ) * √π = π := by exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
  have h3 : (((√π)⁻¹ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (√π : ℂ)⁻¹ := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by positivity), ofReal_inv]
  rw [show z / (2 * π) = (((√π)⁻¹ ^ 2 : ℝ) : ℂ) * (1 / 2 * z) by push_cast; rw [inv_pow, sq, hππ]; field_simp,
    ofReal_pos_mul_cpow (by positivity), h3]
  ring

theorem nonPole_one_half : NonPole (1 / 2) := fun n h => nat_half_not_int n 0 (by push_cast; linear_combination h)

/-- **DLMF 11.4.19**: `𝐇_ν(z) = (z/(2π))^½ ∑_k (½z)^k/(k!(k+½)) J_{k+ν+½}(z)`, `z ≠ 0`, every `ν`. -/
theorem dlmf_11_4_19 (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => (z / (2 * π)) ^ (1 / 2 : ℂ) * ((1 / 2 * z) ^ k / ((k ! : ℂ) * (k + 1 / 2)) * besselJ (k + ν + 1 / 2) z)) (struveH ν z) := by
  have hq := half_mul_ne_zero hz
  have hπ := struve_sqrt_pi_ne_zero
  have h := (hasSum_struve_shift nonPole_one_half (ν + 1 / 2) (1 / 4 * z ^ 2)).mul_left ((1 / 2 * z) ^ (ν + 1) / √π)
  have p1 : (1 / 2 * z) ^ (ν + 1) = (1 / 2 * z) ^ (1 / 2 : ℂ) * (1 / 2 * z) ^ (ν + 1 / 2) := by
    rw [← cpow_add _ _ hq]; congr 1; ring
  convert h using 1
  · funext k
    rw [show (k : ℂ) + ν + 1 / 2 = ν + 1 / 2 + k by ring, besselJ_eq_mul_besselE, cpow_add _ _ hq, cpow_natCast, div_two_pi_cpow_half', p1,
      ← half_pow_two_mul, add_comm (k : ℂ)]
    simp only [besselE, pseries]; ring
  · rw [struveH_eq, qser, Gamma_half_complex, pseries, ← mul_assoc, div_mul_cancel₀ _ hπ]
    congr 1
    refine tsum_congr fun n => ?_
    rw [struveC, show (1 / 2 : ℂ) + n + 1 = n + 3 / 2 by ring, show ν + 1 / 2 + (n : ℂ) + 1 = ν + n + 3 / 2 by ring]

/-- **DLMF 11.4.20**: `𝐇_ν(z) = (½z)^{ν+½}/Γ(ν+½) ∑_k (½z)^k/(k!(k+ν+½)) J_{k+½}(z)`, `z ≠ 0`, `ν ≠ −½, −3/2, …`. -/
theorem dlmf_11_4_20 {ν : ℂ} (hν : NonPole (ν + 1 / 2)) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => (1 / 2 * z) ^ (ν + 1 / 2) / Gamma (ν + 1 / 2) *
      ((1 / 2 * z) ^ k / ((k ! : ℂ) * (k + ν + 1 / 2)) * besselJ (k + 1 / 2) z)) (struveH ν z) := by
  have hq := half_mul_ne_zero hz
  have hG := hν.Gamma_ne
  have h := (hasSum_struve_shift hν (1 / 2) (1 / 4 * z ^ 2)).mul_left ((1 / 2 * z) ^ (ν + 1) / Gamma (ν + 1 / 2))
  have p1 : (1 / 2 * z) ^ (ν + 1) = (1 / 2 * z) ^ (1 / 2 : ℂ) * (1 / 2 * z) ^ (ν + 1 / 2) := by
    rw [← cpow_add _ _ hq]; congr 1; ring
  convert h using 1
  · funext k
    rw [show (k : ℂ) + ν + 1 / 2 = ν + 1 / 2 + k by ring, add_comm (k : ℂ), besselJ_eq_mul_besselE, cpow_add _ (k : ℂ) hq, cpow_natCast, p1,
      ← half_pow_two_mul]
    simp only [besselE, pseries]; ring
  · rw [struveH_eq, qser, pseries, ← mul_assoc, div_mul_cancel₀ _ hG]
    congr 1
    refine tsum_congr fun n => ?_
    rw [struveC, show (1 / 2 : ℂ) + n + 1 = n + 3 / 2 by ring, show ν + 1 / 2 + (n : ℂ) + 1 = ν + n + 3 / 2 by ring]; ring

/-! ### 11.4.18 -/

/-- `Γ(a+m)Γ(b+m)/(Γ(a+m+q+1)Γ(b+m+q+1)) = 1/((a+m)_{q+1}(b+m)_{q+1})`. -/
noncomputable def gegInv (a b : ℂ) (q m : ℕ) : ℂ :=
  Gamma (a + m) * Gamma (b + m) / (Gamma (a + (m + q : ℕ) + 1) * Gamma (b + (m + q : ℕ) + 1))

theorem gegInv_sub {a b : ℂ} (ha : NonPole a) (hb : NonPole b) (q m : ℕ) :
    gegInv a b q m - gegInv a b q (m + 1) = (q + 1) * (a + b + (q + 1 : ℕ) + 2 * m) * gegInv a b (q + 1) m := by
  have a1 := ha.Gamma_succ m
  have b1 := hb.Gamma_succ m
  have a2 := ha.Gamma_succ (m + q + 1)
  have b2 := hb.Gamma_succ (m + q + 1)
  have na := ha.Gamma_add_ne (m + q + 1)
  have nb := hb.Gamma_add_ne (m + q + 1)
  have ma := ha.add_ne (m + q + 1)
  have mb := hb.add_ne (m + q + 1)
  rw [gegInv, gegInv, gegInv, show a + ((m + 1 : ℕ) : ℂ) = a + m + 1 by push_cast; ring, show b + ((m + 1 : ℕ) : ℂ) = b + m + 1 by push_cast; ring,
    show m + 1 + q = m + q + 1 by ring, show m + (q + 1) = m + q + 1 by ring, a1, b1, a2, b2,
    show a + ((m + q : ℕ) : ℂ) + 1 = a + ((m + q + 1 : ℕ) : ℂ) by push_cast; ring,
    show b + ((m + q : ℕ) : ℂ) + 1 = b + ((m + q + 1 : ℕ) : ℂ) by push_cast; ring]
  generalize Gamma (a + ((m + q + 1 : ℕ) : ℂ)) = G1 at *
  generalize Gamma (b + ((m + q + 1 : ℕ) : ℂ)) = G2 at *
  generalize Gamma (a + (m : ℂ)) = G3 at *
  generalize Gamma (b + (m : ℂ)) = G4 at *
  push_cast at ma mb ⊢
  field_simp
  ring

theorem sum_gegFin_alt_inv {a b : ℂ} (ha : NonPole a) (hb : NonPole b) (hab : NonPole (a + b)) (n : ℕ) : ∀ q : ℕ,
    ∑ m ∈ Finset.range (n + 1), gegFin (a + b + q) n m * ((-1) ^ m * gegInv a b q m) =
      ((q + n)! : ℂ) / (q ! : ℂ) * (Gamma a * Gamma b / (Gamma (a + (q + n : ℕ) + 1) * Gamma (b + (q + n : ℕ) + 1))) := by
  induction n with
  | zero =>
    intro q
    have h1 := (hab.add q).Gamma_succ 0
    have h2 := (hab.add q).Gamma_ne
    have h3 := (hab.add q).add_ne 0
    have h4 : ((q ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast q.factorial_ne_zero
    simp only [Nat.cast_zero, add_zero] at h1 h3
    simp only [zero_add, Finset.sum_range_one, gegFin, gegInv, Nat.choose_self, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero, pow_zero, one_mul, h1]
    rw [div_self (mul_ne_zero h3 h2), div_self h4]
  | succ n ih =>
    intro q
    have h0 : ((q ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast q.factorial_ne_zero
    have hq1 : ((q : ℂ) + 1) ≠ 0 := by exact_mod_cast q.succ_ne_zero
    rw [show n + 1 + 1 = n + 2 from rfl, geg_telescope (hab.add q)]
    have e : ∀ m ∈ Finset.range (n + 1), (n.choose m : ℂ) * Gamma (a + b + q + 1 + m) / Gamma (a + b + q + 1 + (n + m : ℕ) + 1) *
        ((-1) ^ m * gegInv a b q m + (-1) ^ (m + 1) * gegInv a b q (m + 1)) =
        (q + 1) * (gegFin (a + b + (q + 1 : ℕ)) n m * ((-1) ^ m * gegInv a b (q + 1) m)) := fun m _ => by
      have h := gegInv_sub ha hb q m
      rw [show (-1 : ℂ) ^ m * gegInv a b q m + (-1) ^ (m + 1) * gegInv a b q (m + 1) = (-1) ^ m * (gegInv a b q m - gegInv a b q (m + 1)) by
        rw [pow_succ]; ring, h, gegFin, show a + b + (q : ℂ) + 1 = a + b + ((q + 1 : ℕ) : ℂ) by push_cast; ring]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ih (q + 1), show q + 1 + n = q + (n + 1) by ring, Nat.factorial_succ q]
    push_cast
    field_simp

/-- **DLMF 11.4.18**: `𝐇_ν(z) = 4/(√πΓ(ν+½)) ∑_k (2k+ν+1)Γ(k+ν+1)/(k!(2k+1)(2k+2ν+1)) J_{2k+ν+1}(z)`, `z ≠ 0`, `ν ≠ −1, −2, …` and
`ν ≠ −½, −3/2, …`. -/
theorem dlmf_11_4_18 {ν : ℂ} (hν : NonPole (ν + 1)) (hν2 : NonPole (ν + 1 / 2)) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => 4 / (√π * Gamma (ν + 1 / 2)) * ((2 * k + ν + 1) * Gamma (k + ν + 1) / ((k ! : ℂ) * (2 * k + 1) * (2 * k + 2 * ν + 1)) *
      besselJ (2 * k + ν + 1) z)) (struveH ν z) := by
  have hq := half_mul_ne_zero hz
  have hπ := struve_sqrt_pi_ne_zero
  have hG := hν2.Gamma_ne
  have hab : (1 / 2 : ℂ) + (ν + 1 / 2) = ν + 1 := by ring
  set r : ℕ → ℂ := fun m => (-1) ^ m * gegInv (1 / 2) (ν + 1 / 2) 0 m with hr
  have hr' : ∀ m : ℕ, r m = (-1) ^ m * (4 / ((2 * m + 1) * (2 * m + 2 * ν + 1))) := fun m => by
    have a1 := nonPole_one_half.Gamma_succ m
    have b1 := hν2.Gamma_succ m
    have n1 := nonPole_one_half.Gamma_add_ne m
    have n2 := hν2.Gamma_add_ne m
    have m1 := nonPole_one_half.add_ne m
    have m2 := hν2.add_ne m
    have m3 : (2 : ℂ) * m + 1 ≠ 0 := fun h => m1 (by linear_combination h / 2)
    have m4 : (2 : ℂ) * m + 2 * ν + 1 ≠ 0 := fun h => m2 (by linear_combination h / 2)
    simp only [hr, gegInv, add_zero]
    rw [a1, b1]
    generalize Gamma (1 / 2 + (m : ℂ)) = G1 at *
    generalize Gamma (ν + 1 / 2 + (m : ℂ)) = G2 at *
    congr 1
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero m1 n1) (mul_ne_zero m2 n2)) (mul_ne_zero m3 m4)]
    ring
  obtain ⟨A, hA⟩ := exists_norm_inv_add_natCast_le (1 / 2 : ℂ)
  obtain ⟨B, hB⟩ := exists_norm_inv_add_natCast_le (ν + 1 / 2)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hrb : ∀ m, ‖r m‖ ≤ A * B := fun m => by
    have e : r m = (-1) ^ m * ((1 / 2 + (m : ℂ))⁻¹ * (ν + 1 / 2 + (m : ℂ))⁻¹) := by
      rw [hr', show (2 * m + 1 : ℂ) * (2 * m + 2 * ν + 1) = 4 * ((1 / 2 + m) * (ν + 1 / 2 + m)) by ring, ← mul_inv]
      generalize ((1 / 2 : ℂ) + m) * (ν + 1 / 2 + m) = w
      rw [div_mul_eq_div_div, div_self (by norm_num), one_div]
    rw [e, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul]
    exact mul_le_mul (hA m) (hB m) (norm_nonneg _) hA0
  obtain ⟨M, hM0, hM⟩ := gegGrow_of_geom (q := fun k => (1 / 2 * z) ^ k) (B := 1) zero_le_one
    (norm_nonneg (1 / 2 * z)) (fun k => by rw [norm_pow, one_mul]) (1 / 2) (by norm_num)
  obtain ⟨T, h1, h2⟩ := geg_zero_core hν z (r := r) (M := M * (A * B)) (by positivity) (θ := 1 / 2) (by norm_num) (by norm_num) fun m => by
    have h3 := hM (2 * m)
    have e : ‖(1 / 4 * z ^ 2) ^ m‖ = ‖(1 / 2 * z) ^ (2 * m)‖ := by
      rw [pow_mul]; congr 2; ring
    rw [norm_mul, e]
    calc ‖(1 / 2 * z) ^ (2 * m)‖ * ‖r m‖ ≤ (M * ((2 * m)! : ℝ) * (1 / 2) ^ (2 * m)) * (A * B) :=
          mul_le_mul h3 (hrb m) (norm_nonneg _) ((norm_nonneg _).trans h3)
      _ = _ := by ring
  have hT : T = √π * Gamma (ν + 1 / 2) * pseries (struveC ν) (1 / 4 * z ^ 2) := by
    refine h2.unique (((struveC_entire ν).summable (1 / 4 * z ^ 2)).hasSum.mul_left (√π * Gamma (ν + 1 / 2)) |>.congr_fun fun n => ?_)
    have h3 := sum_gegFin_alt_inv nonPole_one_half hν2 (by rwa [hab]) n 0
    have hn : ((n ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [hab, Nat.cast_zero, add_zero, zero_add, Nat.factorial_zero, Nat.cast_one, div_one, Gamma_half_complex] at h3
    simp only [hr]
    rw [h3, struveC, neg_pow, show (1 / 2 : ℂ) + n + 1 = n + 3 / 2 by ring, show ν + 1 / 2 + (n : ℂ) + 1 = ν + n + 3 / 2 by ring,
      div_eq_mul_inv (_ * _) (Gamma _ * Gamma _), mul_inv]
    field_simp
  have h4 := h1.mul_left ((1 / 2 * z) ^ (ν + 1) / (√π * Gamma (ν + 1 / 2)))
  convert h4 using 1
  · funext k
    have hs : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    rw [show (2 * k + ν + 1 : ℂ) = ν + 1 + 2 * k by ring, show (k : ℂ) + ν + 1 = ν + 1 + k by ring, besselJ_eq_mul_besselE, cpow_add _ _ hq,
      show (1 / 2 * z) ^ (2 * (k : ℂ)) = (1 / 4 * z ^ 2) ^ k by
        rw [show 2 * (k : ℂ) = ((2 * k : ℕ) : ℂ) by push_cast; ring, cpow_natCast, pow_mul]; congr 1; ring, hr', neg_pow (1 / 4 * z ^ 2)]
    generalize besselE (ν + 1 + 2 * k) z = E
    generalize (1 / 4 * z ^ 2) ^ k = w
    generalize (1 / 2 * z) ^ (ν + 1) = p
    generalize Gamma (ν + 1 + k) = G1
    generalize Gamma (ν + 1 / 2) = G2
    generalize (-1 : ℂ) ^ k = e at *
    simp only [div_eq_mul_inv, mul_inv]
    linear_combination (-(4 * (√π : ℂ)⁻¹ * G2⁻¹ * (ν + 1 + 2 * k) * G1 * ((k ! : ℕ) : ℂ)⁻¹ * (2 * (k : ℂ) + 1)⁻¹ *
      (2 * (k : ℂ) + 2 * ν + 1)⁻¹ * p * w * E)) * hs
  · rw [hT, struveH_eq, qser]
    generalize Gamma (ν + 1 / 2) = G at *
    field_simp

/-! ### 11.4.21 and 11.4.22, first forms -/

/-- **DLMF 11.4.21** (first): `𝐇₀(z) = (4/π)∑_k J_{2k+1}(z)/(2k+1)`. -/
theorem dlmf_11_4_21_a (z : ℂ) : HasSum (fun k : ℕ => 4 / π * (besselJ (2 * k + 1) z / (2 * k + 1))) (struveH 0 z) := by
  have hππ : (√π : ℂ) * √π = π := by exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
  rcases eq_or_ne z 0 with rfl | hz
  · have e : struveH 0 0 = 0 := by simp [struveH]
    rw [e]
    refine hasSum_zero.congr_fun fun k => ?_
    have : besselJ (2 * k + 1) 0 = 0 := by
      have h : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (2 * k).succ_ne_zero
      rw [besselJ_eq_mul_besselE, mul_zero, zero_cpow h, zero_mul]
    rw [this]; simp
  have n1 : NonPole ((0 : ℂ) + 1) := fun n h => by
    have : ((n + 1 : ℕ) : ℂ) = 0 := by push_cast; linear_combination h
    exact absurd (Nat.cast_eq_zero.1 this) n.succ_ne_zero
  have h := dlmf_11_4_18 n1 (by rw [zero_add]; exact nonPole_one_half) hz
  refine h.congr_fun fun k => ?_
  have hk : ((k ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h2 : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (2 * k).succ_ne_zero
  simp only [add_zero, zero_add, mul_zero]
  rw [Gamma_half_complex, hππ, Complex.Gamma_nat_eq_factorial]
  field_simp

/-- **DLMF 11.4.22** (first): `𝐇₁(z) = (2/π)(1 − J₀(z)) + (4/π)∑_{k≥1} J_{2k}(z)/(4k²−1)`. -/
theorem dlmf_11_4_22_a (z : ℂ) :
    HasSum (fun k : ℕ => 4 / π * (besselJ (2 * (k + 1)) z / (4 * (k + 1) ^ 2 - 1))) (struveH 1 z - 2 / π * (1 - besselJ 0 z)) := by
  have hππ : (√π : ℂ) * √π = π := by exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hJ0 : ∀ k : ℕ, besselJ (2 * ((k : ℂ) + 1)) 0 = 0 := fun k => by
    have h : (2 * ((k : ℂ) + 1)) ≠ 0 := by exact_mod_cast (Nat.mul_ne_zero two_ne_zero k.succ_ne_zero)
    rw [besselJ_eq_mul_besselE, mul_zero, zero_cpow h, zero_mul]
  have h12 := (dlmf_10_12_4 z).mul_left (2 / π : ℂ)
  rcases eq_or_ne z 0 with rfl | hz
  · have e : struveH 1 0 = 0 := by simp [struveH]
    have e0 : 2 / (π : ℂ) * (1 - besselJ 0 0) = 0 := by
      refine h12.unique (hasSum_zero.congr_fun fun k => ?_)
      rw [hJ0]; simp
    rw [e, e0, sub_zero]
    refine hasSum_zero.congr_fun fun k => ?_
    rw [hJ0]; simp
  have n1 : NonPole ((1 : ℂ) + 1) := fun n h => by
    have : ((n + 2 : ℕ) : ℂ) = 0 := by push_cast; linear_combination h
    exact absurd (Nat.cast_eq_zero.1 this) (by omega)
  have n2 : NonPole ((1 : ℂ) + 1 / 2) := by simpa [add_comm] using nonPole_one_half.add 1
  have h := (dlmf_11_4_18 n1 n2 hz).sub h12
  refine h.congr_fun fun k => ?_
  have hk : ((k ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h2 : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (2 * k).succ_ne_zero
  have h3 : (2 * (k : ℂ) + 3) ≠ 0 := by exact_mod_cast (2 * k + 2).succ_ne_zero
  have g : (√π : ℂ) * Gamma (1 + 1 / 2) = π / 2 := by
    rw [show (1 + 1 / 2 : ℂ) = 1 / 2 + 1 by ring, Complex.Gamma_add_one _ (by norm_num), Gamma_half_complex, ← hππ]; ring
  rw [g, show (4 * ((k : ℂ) + 1) ^ 2 - 1) = (2 * k + 1) * (2 * k + 3) by ring, show (k : ℂ) + 1 + 1 = ((k + 1 : ℕ) : ℂ) + 1 by push_cast; ring, Complex.Gamma_nat_eq_factorial, Nat.factorial_succ,
    show (2 * k + 1 + 1 : ℂ) = 2 * (k + 1) by ring, show (2 * k + 2 * 1 + 1 : ℂ) = 2 * k + 3 by ring]
  push_cast
  generalize besselJ (2 * ((k : ℂ) + 1)) z = J
  field_simp
  ring

/-! ### Integrals over `θ` -/

/-- Termwise integration when the terms are bounded by a summable sequence of constants. -/
theorem hasSum_integral_of_const_bound {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ} {a b : ℝ} {B : ℕ → ℝ} (hB : Summable B) (hc : ∀ k, Continuous (F k))
    (hb : ∀ k t, ‖F k t‖ ≤ B k) (hs : ∀ t, HasSum (fun k => F k t) (f t)) :
    HasSum (fun k => ∫ t in a..b, F k t) (∫ t in a..b, f t) :=
  intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => B k) (fun k => (hc k).aestronglyMeasurable)
    (fun k => ae_of_all _ fun t _ => hb k t) (ae_of_all _ fun _ _ => hB) intervalIntegrable_const (ae_of_all _ fun t _ => hs t)

theorem norm_cos_mul_ofReal_le (n : ℕ) (t : ℝ) : ‖cos ((n : ℂ) * t)‖ ≤ 1 := by
  rw [show (n : ℂ) * t = ((n * t : ℝ) : ℂ) by push_cast; ring, ← ofReal_cos, norm_real]; exact Real.abs_cos_le_one _

/-- `∫₀^{π/2} cos(nθ)dθ = sin(nπ/2)/n`. -/
theorem integral_cos_nat_mul {n : ℕ} (hn : n ≠ 0) : ∫ θ in (0 : ℝ)..(π / 2), cos ((n : ℂ) * θ) = sin (n * (π / 2)) / n := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have h := integral_cos_mul_complex hn' 0 (π / 2)
  rw [h]; simp

theorem sin_odd_mul_pi_half (k : ℕ) : sin (((2 * k + 1 : ℕ) : ℂ) * (π / 2)) = (-1) ^ k := by
  rw [show ((2 * k + 1 : ℕ) : ℂ) * (π / 2) = k * π + π / 2 by push_cast; ring, Complex.sin_add_pi_div_two, cos_nat_mul_pi_complex]

/-- `𝐇₀(z) = (2/π)∫₀^{π/2} sin(z cos θ)dθ`. -/
theorem struveH_zero_eq_integral (z : ℂ) : struveH 0 z = 2 / π * ∫ θ in (0 : ℝ)..(π / 2), sin (z * Real.cos θ) := by
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hs := (dlmf_10_12_3 z 0).2.summable.norm
  have h := hasSum_integral_of_const_bound (a := 0) (b := π / 2) (F := fun k θ => 2 * (-1) ^ k * besselJ (2 * k + 1) z * cos ((2 * k + 1) * θ))
    (f := fun θ => sin (z * Real.cos θ)) hs (fun k => by fun_prop) (fun k t => ?_) fun t => by
      rw [ofReal_cos]; exact (dlmf_10_12_3 z t).2
  · have h2 := h.mul_left (2 / π : ℂ)
    refine (dlmf_11_4_21_a z).unique (h2.congr_fun fun k => ?_)
    have h3 := integral_cos_nat_mul (n := 2 * k + 1) (by omega)
    rw [sin_odd_mul_pi_half] at h3
    push_cast at h3
    have hk : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    have h5 : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (2 * k).succ_ne_zero
    rw [intervalIntegral.integral_const_mul, h3]
    generalize besselJ (2 * (k : ℂ) + 1) z = J
    generalize (-1 : ℂ) ^ k = e at *
    field_simp
    linear_combination (-4 * J) * hk
  · have h4 := norm_cos_mul_ofReal_le (2 * k + 1) t
    push_cast at h4
    simp only [mul_zero, Complex.cos_zero, mul_one]
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) h4

/-- `𝐇₁(z) = (2/π)∫₀^{π/2} (1 − cos(z cos θ)) cos θ dθ`. -/
theorem struveH_one_eq_integral (z : ℂ) :
    struveH 1 z = 2 / π * ∫ θ in (0 : ℝ)..(π / 2), (1 - cos (z * Real.cos θ)) * Real.cos θ := by
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hs := (dlmf_10_12_3 z 0).1.summable.norm
  have h := hasSum_integral_of_const_bound (a := 0) (b := π / 2)
    (F := fun k θ => 2 * (-1) ^ (k + 1) * besselJ (2 * (k + 1)) z * (cos (2 * (k + 1) * θ) * Real.cos θ))
    (f := fun θ => (cos (z * Real.cos θ) - besselJ 0 z) * Real.cos θ) hs (fun k => by fun_prop) (fun k t => ?_) fun t => by
      have h1 := (dlmf_10_12_3 z t).1.mul_right (Real.cos t : ℂ)
      rw [ofReal_cos] at h1 ⊢
      exact h1.congr_fun fun k => by ring
  · have c1 : ∫ θ in (0 : ℝ)..(π / 2), (Real.cos θ : ℂ) = 1 := by
      rw [intervalIntegral.integral_ofReal, integral_cos]; simp
    have hsplit : ∫ θ in (0 : ℝ)..(π / 2), (1 - cos (z * Real.cos θ)) * Real.cos θ =
        (1 - besselJ 0 z) - ∫ θ in (0 : ℝ)..(π / 2), (cos (z * Real.cos θ) - besselJ 0 z) * Real.cos θ := by
      rw [← mul_one (1 - besselJ 0 z), ← c1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
      exact intervalIntegral.integral_congr fun θ _ => by ring
    have h2 := (h.mul_left (2 / π : ℂ)).neg
    have h3 := (dlmf_11_4_22_a z).unique (h2.congr_fun fun k => ?_)
    · rw [hsplit]; linear_combination h3
    have e1 : ∫ θ in (0 : ℝ)..(π / 2), cos (2 * ((k : ℂ) + 1) * θ) * Real.cos θ =
        1 / 2 * (∫ θ in (0 : ℝ)..(π / 2), cos (((2 * (k + 1) + 1 : ℕ) : ℂ) * θ)) + 1 / 2 * ∫ θ in (0 : ℝ)..(π / 2), cos (((2 * k + 1 : ℕ) : ℂ) * θ) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [show ((2 * (k + 1) + 1 : ℕ) : ℂ) * θ = 2 * ((k : ℂ) + 1) * θ + θ by push_cast; ring,
        show ((2 * k + 1 : ℕ) : ℂ) * θ = 2 * ((k : ℂ) + 1) * θ - θ by push_cast; ring, Complex.cos_add, Complex.cos_sub, ofReal_cos]
      ring
    rw [intervalIntegral.integral_const_mul, e1, integral_cos_nat_mul (by omega), integral_cos_nat_mul (by omega), sin_odd_mul_pi_half,
      sin_odd_mul_pi_half]
    have hk : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    have h5 : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (2 * k).succ_ne_zero
    have h6 : (2 * ((k : ℂ) + 1) + 1) ≠ 0 := by exact_mod_cast (2 * (k + 1)).succ_ne_zero
    rw [show (4 * ((k : ℂ) + 1) ^ 2 - 1) = (2 * k + 1) * (2 * (k + 1) + 1) by ring, pow_succ (-1 : ℂ) k]
    push_cast
    generalize besselJ (2 * ((k : ℂ) + 1)) z = J
    generalize (-1 : ℂ) ^ k = e at *
    field_simp
    ring_nf
    ring_nf at hk
    rw [hk]; ring
  · have h4 := norm_cos_mul_ofReal_le (2 * (k + 1)) t
    push_cast at h4
    have h5 : ‖(Real.cos t : ℂ)‖ ≤ 1 := by rw [norm_real]; exact Real.abs_cos_le_one t
    simp only [mul_zero, Complex.cos_zero, mul_one]
    rw [norm_mul, norm_mul (cos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) ((mul_le_mul h4 h5 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

/-! ### 11.4.21 and 11.4.22, second forms -/

theorem continuous_besselJ_nat' (n : ℕ) : Continuous (besselJ (n : ℂ)) := by
  simpa using (dlmf_10_2_2_entire_int (n : ℤ)).continuous

theorem norm_besselJ_nat_mul_cos_le (n : ℕ) (z : ℂ) (θ : ℝ) :
    ‖besselJ n (z * Real.cos θ)‖ ≤ Real.exp ‖z‖ * (‖z‖ ^ n / (n ! : ℝ)) := by
  have h := dlmf_10_14_4 (ν := (n : ℝ)) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (z * Real.cos θ)
  rw [ofReal_natCast, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h
  have hc : ‖z * Real.cos θ‖ ≤ ‖z‖ := by
    rw [norm_mul, norm_real]; exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one θ)
  have h1 : ‖1 / 2 * (z * Real.cos θ)‖ ≤ ‖z‖ := by
    rw [norm_mul]; norm_num; norm_num at hc; linarith [norm_nonneg z]
  refine h.trans ?_
  rw [mul_comm (‖_‖ ^ n), mul_div_assoc]
  gcongr
  exact (abs_im_le_norm _).trans hc

theorem summable_exp_pow_factorial (z : ℂ) (a b : ℕ) (ha : a ≠ 0) :
    Summable fun k : ℕ => 4 * (Real.exp ‖z‖ * (‖z‖ ^ (a * k + b) / ((a * k + b)! : ℝ))) :=
  (((Real.summable_pow_div_factorial ‖z‖).comp_injective (i := fun k : ℕ => a * k + b) fun x y h =>
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha) (by simpa using h)).mul_left (Real.exp ‖z‖)).mul_left 4

/-- **DLMF 11.4.21** (second): `𝐇₀(z) = 2∑_k (−1)^k J²_{k+½}(½z)`, `z ≠ 0`. -/
theorem dlmf_11_4_21_b {z : ℂ} (hz : z ≠ 0) : HasSum (fun k : ℕ => 2 * ((-1) ^ k * besselJ (k + 1 / 2) (1 / 2 * z) ^ 2)) (struveH 0 z) := by
  have h := hasSum_integral_of_const_bound (a := 0) (b := π / 2) (F := fun k θ => 2 * (-1) ^ k * besselJ ((2 * k + 1 : ℕ) : ℂ) (z * Real.cos θ))
    (f := fun θ => sin (z * Real.cos θ)) (summable_exp_pow_factorial z 2 1 two_ne_zero)
    (fun k => continuous_const.mul ((continuous_besselJ_nat' _).comp (by fun_prop))) (fun k t => ?_) fun t => ?_
  · have h2 := h.mul_left (2 / π : ℂ)
    rw [← struveH_zero_eq_integral] at h2
    refine h2.congr_fun fun k => ?_
    have h3 := dlmf_10_9_26 (k + 1 / 2) (k + 1 / 2) (by
      rw [show (k : ℂ) + 1 / 2 + (k + 1 / 2) = ((2 * k + 1 : ℝ) : ℂ) by push_cast; ring, ofReal_re]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith) (half_mul_ne_zero hz)
    rw [sq, h3, intervalIntegral.integral_const_mul]
    have e : ∀ θ : ℝ, besselJ ((k : ℂ) + 1 / 2 + (k + 1 / 2)) (2 * (1 / 2 * z) * Real.cos θ) * cos (((k : ℂ) + 1 / 2 - (k + 1 / 2)) * θ) =
        besselJ ((2 * k + 1 : ℕ) : ℂ) (z * Real.cos θ) := fun θ => by
      rw [sub_self, zero_mul, Complex.cos_zero, mul_one]
      congr 1
      · push_cast; ring
      · ring
    simp only [e]; ring
  · refine (norm_mul_le _ _).trans ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
    refine mul_le_mul (by norm_num) (norm_besselJ_nat_mul_cos_le _ z t) (norm_nonneg _) (by norm_num)
  · have h1 := (dlmf_10_12_5 (z * Real.cos t)).2
    refine h1.congr_fun fun k => ?_
    push_cast; rfl

/-- `1 − cos w = 4∑_k J_{4k+2}(w)`. -/
theorem hasSum_one_sub_cos (w : ℂ) : HasSum (fun k : ℕ => 4 * besselJ ((4 * k + 2 : ℕ) : ℂ) w) (1 - cos w) := by
  have h := (dlmf_10_12_4 w).sub (dlmf_10_12_5 w).1
  rw [show 1 - besselJ 0 w - (cos w - besselJ 0 w) = 1 - cos w by ring] at h
  have h2 : Function.Injective fun k : ℕ => 2 * k := fun a b h => by simpa using h
  rw [← h2.hasSum_iff] at h
  · refine h.congr_fun fun k => ?_
    simp only [Function.comp]
    rw [show 2 * (((2 * k : ℕ) : ℂ) + 1) = ((4 * k + 2 : ℕ) : ℂ) by push_cast; ring, pow_succ, pow_mul]
    norm_num; ring
  · intro k hk
    have hodd : Odd k := by
      rw [← Nat.not_even_iff_odd]
      rintro ⟨m, hm⟩
      exact hk ⟨m, by simp only; omega⟩
    rw [(hodd.add_one).neg_one_pow]; ring

/-- **DLMF 11.4.22** (second): `𝐇₁(z) = 4∑_k J_{2k+½}(½z)J_{2k+3/2}(½z)`, `z ≠ 0`. -/
theorem dlmf_11_4_22_b {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => 4 * (besselJ (2 * k + 1 / 2) (1 / 2 * z) * besselJ (2 * k + 3 / 2) (1 / 2 * z))) (struveH 1 z) := by
  have h := hasSum_integral_of_const_bound (a := 0) (b := π / 2)
    (F := fun k θ => 4 * (besselJ ((4 * k + 2 : ℕ) : ℂ) (z * Real.cos θ) * Real.cos θ))
    (f := fun θ => (1 - cos (z * Real.cos θ)) * Real.cos θ) (summable_exp_pow_factorial z 4 2 four_ne_zero)
    (fun k => continuous_const.mul (((continuous_besselJ_nat' _).comp (by fun_prop)).mul (by fun_prop))) (fun k t => ?_) fun t => ?_
  · have h2 := h.mul_left (2 / π : ℂ)
    rw [← struveH_one_eq_integral] at h2
    refine h2.congr_fun fun k => ?_
    have h3 := dlmf_10_9_26 (2 * k + 1 / 2) (2 * k + 3 / 2) (by
      rw [show 2 * (k : ℂ) + 1 / 2 + (2 * k + 3 / 2) = ((4 * k + 2 : ℝ) : ℂ) by push_cast; ring, ofReal_re]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith) (half_mul_ne_zero hz)
    rw [h3, intervalIntegral.integral_const_mul]
    have e : ∀ θ : ℝ, besselJ (2 * (k : ℂ) + 1 / 2 + (2 * k + 3 / 2)) (2 * (1 / 2 * z) * Real.cos θ) *
        cos ((2 * (k : ℂ) + 1 / 2 - (2 * k + 3 / 2)) * θ) = besselJ ((4 * k + 2 : ℕ) : ℂ) (z * Real.cos θ) * Real.cos θ := fun θ => by
      rw [show (2 * (k : ℂ) + 1 / 2 - (2 * k + 3 / 2)) * θ = -θ by ring, Complex.cos_neg, ofReal_cos]
      congr 2
      · push_cast; ring
      · ring
    simp only [e]; ring
  · have h5 : ‖(Real.cos t : ℂ)‖ ≤ 1 := by rw [norm_real]; exact Real.abs_cos_le_one t
    rw [norm_mul, norm_mul (besselJ _ _), show ‖(4 : ℂ)‖ = 4 by norm_num]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (norm_nonneg _) h5).trans (norm_besselJ_nat_mul_cos_le _ z t)) (by norm_num)
  · exact ((hasSum_one_sub_cos _).mul_right (Real.cos t : ℂ)).congr_fun fun k => by ring

end Azurite.DLMF
