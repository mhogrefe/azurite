/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section18ThetaAsymp

@[expose] public section

/-!
# DLMF 10.18.18: the constant term of `θ_ν`

`C_ν = θ_ν(1) − 1 + ∫_1^∞(θ_ν′ − 1)` is continuous in `ν ≥ 0`. The function `θ_ν(1)` is
continuous by `continuousOn_besselTheta_one`. The integral is continuous by dominated
convergence: the bound `|θ_ν′(t) − 1| ≤ B/t²` is uniform for `ν ∈ [0, V]`
(`besselThetaD_uniform`). It comes from the explicit Hankel remainder bound of §10.17(iii) and
from `θ′ ≤ (πx/2)N²` (the Wronskian). Since `C_ν ≡ −(ν/2 + 1/4)π (mod 2π)`, and
`θ_{1/2}(x) = x − π/2`, we get `C_ν = −(ν/2 + 1/4)π` for all `ν ≥ 0`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- `∏_{j<k}(4V² + (2j+1)²)/(k! 8^k)` bounds `|a_k(ν)|` for `|ν| ≤ V`. -/
noncomputable def hankelABd (V : ℝ) (k : ℕ) : ℝ :=
  (∏ j ∈ Finset.range k, (4 * V ^ 2 + (2 * j + 1) ^ 2)) / (k.factorial * 8 ^ k)

theorem hankelABd_nonneg (V : ℝ) (k : ℕ) : 0 ≤ hankelABd V k := by
  unfold hankelABd
  exact div_nonneg (Finset.prod_nonneg fun j _ => by positivity) (by positivity)

theorem norm_hankelA_le {ν V : ℝ} (hν : |ν| ≤ V) (k : ℕ) : ‖hankelA ν k‖ ≤ hankelABd V k := by
  unfold hankelA hankelABd
  rw [norm_div, norm_prod, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_ofNat]
  gcongr with j _
  have h1 : ‖(4 * (ν : ℂ) ^ 2 - (2 * j + 1) ^ 2)‖ = |4 * ν ^ 2 - (2 * j + 1) ^ 2| := by
    rw [show (4 * (ν : ℂ) ^ 2 - (2 * j + 1) ^ 2) = ((4 * ν ^ 2 - (2 * j + 1) ^ 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
  rw [h1]
  have hν2 : ν ^ 2 ≤ V ^ 2 := by
    have := abs_nonneg ν
    rw [← sq_abs]; exact pow_le_pow_left₀ this hν 2
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg ν, sq_nonneg ((2 : ℝ) * j + 1)]

/-- **Uniform Hankel remainder**: `|N₁(x) − 1 − i a_1(ν)/x| ≤ D/x²` for `0 ≤ ν ≤ V`, `x ≥ 1`. -/
theorem hankNorm1_uniform {V : ℝ} (_hV : 0 ≤ V) : ∃ D : ℝ, 0 ≤ D ∧ ∀ ν : ℝ, 0 ≤ ν → ν ≤ V →
    ∀ x : ℝ, 1 ≤ x → ‖hankNorm1 ν x - 1 - I * hankelA ν 1 / x‖ ≤ D / x ^ 2 := by
  set m := ⌈V⌉₊
  set D := hankelABd V (m + 2) + ∑ k ∈ Finset.range m, hankelABd V (k + 2)
  refine ⟨D, add_nonneg (hankelABd_nonneg _ _) (Finset.sum_nonneg fun _ _ => hankelABd_nonneg _ _),
    fun ν hν0 hνV x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have habs : |ν| ≤ V := by rw [abs_of_nonneg hν0]; exact hνV
  have hm : V ≤ m := Nat.le_ceil V
  have hb := hankelH1_real_bound (ν := ν) (by linarith) hx0 (n := m + 1)
    (by push_cast; linarith)
  have hsplit : ∑ k ∈ Finset.range (m + 1 + 1), I ^ k * hankelA ν k * (x : ℂ) ^ (-(k : ℤ)) =
      ∑ k ∈ Finset.range m, I ^ (k + 2) * hankelA ν (k + 2) * (x : ℂ) ^ (-((k + 2 : ℕ) : ℤ)) +
        I * hankelA ν 1 / x + 1 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [pow_zero, hankelA_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one, zero_add,
      pow_one, Nat.cast_one]
    rw [zpow_neg_one, div_eq_mul_inv]
  rw [hsplit] at hb
  have e : hankNorm1 ν x - 1 - I * hankelA ν 1 / x =
      (hankNorm1 ν x - (∑ k ∈ Finset.range m, I ^ (k + 2) * hankelA ν (k + 2) *
        (x : ℂ) ^ (-((k + 2 : ℕ) : ℤ)) + I * hankelA ν 1 / x + 1)) +
      ∑ k ∈ Finset.range m, I ^ (k + 2) * hankelA ν (k + 2) * (x : ℂ) ^ (-((k + 2 : ℕ) : ℤ)) := by
    ring
  rw [e]
  have hx2 : ∀ j : ℕ, 2 ≤ j → x ^ 2 ≤ x ^ j := fun j hj => pow_le_pow_right₀ hx hj
  have h1 : ‖hankelA ν (m + 1 + 1)‖ * x ^ (-((m + 1 + 1 : ℕ) : ℝ)) ≤ hankelABd V (m + 2) / x ^ 2 := by
    rw [Real.rpow_neg hx0.le, Real.rpow_natCast, ← div_eq_mul_inv]
    gcongr <;> first | exact hankelABd_nonneg _ _ | exact norm_hankelA_le habs _ | omega
  have h2 : ‖∑ k ∈ Finset.range m, I ^ (k + 2) * hankelA ν (k + 2) *
      (x : ℂ) ^ (-((k + 2 : ℕ) : ℤ))‖ ≤ (∑ k ∈ Finset.range m, hankelABd V (k + 2)) / x ^ 2 := by
    rw [Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, norm_zpow,
      Complex.norm_real, Real.norm_of_nonneg hx0.le, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    gcongr <;> first | exact hankelABd_nonneg _ _ | exact norm_hankelA_le habs _ | omega
  calc _ ≤ ‖hankNorm1 ν x - (∑ k ∈ Finset.range m, I ^ (k + 2) * hankelA ν (k + 2) *
        (x : ℂ) ^ (-((k + 2 : ℕ) : ℤ)) + I * hankelA ν 1 / x + 1)‖ +
        ‖∑ k ∈ Finset.range m, I ^ (k + 2) * hankelA ν (k + 2) * (x : ℂ) ^ (-((k + 2 : ℕ) : ℤ))‖ :=
        norm_add_le _ _
    _ ≤ hankelABd V (m + 2) / x ^ 2 + (∑ k ∈ Finset.range m, hankelABd V (k + 2)) / x ^ 2 :=
        add_le_add (hb.trans h1) h2
    _ = D / x ^ 2 := by simp only [D]; ring

/-- `H⁽¹⁾_ν′ = (ν/z)H⁽¹⁾_ν − H⁽¹⁾_{ν+1}` (10.6.2). -/
theorem deriv_hankelH1_rec (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (hankelH1 ν) z = ν / z * hankelH1 ν z - hankelH1 (ν + 1) z := by
  have hJ := ((isODESolution_besselJ ν).hasDerivAt isOpen_slitPlane hz).1
  have hY := ((isODESolution_besselY ν).hasDerivAt isOpen_slitPlane hz).1
  have h := hJ.fun_add (hY.const_mul I)
  have e : (fun z => besselJ ν z + I * besselY ν z) = hankelH1 ν := rfl
  rw [e] at h
  rw [h.deriv, besselJ_deriv_add ν hz, besselY_deriv_rec ν hz, hankelH1, hankelH1]
  ring

/-- `(πx/2)M_μ(x)²` is `1 + O(x^{−2})` and bounded, uniformly for `0 ≤ μ ≤ V`, `x ≥ 1`. -/
theorem besselM_sq_uniform {V : ℝ} (hV : 0 ≤ V) : ∃ E Q : ℝ, 0 ≤ E ∧ 0 ≤ Q ∧
    ∀ μ : ℝ, 0 ≤ μ → μ ≤ V → ∀ x : ℝ, 1 ≤ x →
      |π / 2 * x * besselM μ x ^ 2 - 1| ≤ E / x ^ 2 ∧ π / 2 * x * besselM μ x ^ 2 ≤ Q := by
  obtain ⟨D, hD, hu⟩ := hankNorm1_uniform hV
  set A := hankelABd V 1
  have hA : 0 ≤ A := hankelABd_nonneg _ _
  refine ⟨2 * D + (A + D) ^ 2, (1 + (A + D)) ^ 2, by positivity, by positivity,
    fun μ hμ0 hμV x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have habs : |μ| ≤ V := by rw [abs_of_nonneg hμ0]; exact hμV
  have ha1 : hankelA (μ : ℂ) 1 = (((4 * μ ^ 2 - 1) / 8 : ℝ) : ℂ) := by
    simp [hankelA]
  have ha1b : |(4 * μ ^ 2 - 1) / 8| ≤ A := by
    have := norm_hankelA_le habs 1
    rwa [ha1, Complex.norm_real, Real.norm_eq_abs] at this
  set N := hankNorm1 μ x
  set w := N - 1
  set u := w - I * hankelA μ 1 / x
  have hub : ‖u‖ ≤ D / x ^ 2 := by simpa [u, w, sub_sub] using hu μ hμ0 hμV x hx
  have hv : ‖I * hankelA (μ : ℂ) 1 / x‖ ≤ A / x := by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, ha1, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg hx0.le]
    gcongr
  have hD2 : D / x ^ 2 ≤ D / x := by gcongr; nlinarith
  have hwb : ‖w‖ ≤ (A + D) / x := by
    have : w = u + I * hankelA μ 1 / x := by simp only [u]; ring
    rw [this, add_div]
    exact (norm_add_le _ _).trans (by linarith)
  have hre : w.re = u.re := by
    have : w = u + I * hankelA μ 1 / x := by simp only [u]; ring
    rw [this, add_re, ha1, show I * ((((4 * μ ^ 2 - 1) / 8 : ℝ)) : ℂ) / (x : ℂ) =
      ((((4 * μ ^ 2 - 1) / 8 / x : ℝ)) : ℂ) * I by push_cast; ring]
    rw [Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
  have hq : π / 2 * x * besselM μ x ^ 2 = ‖N‖ ^ 2 := (norm_hankNorm1_sq μ hx0).symm
  have hN : N = 1 + w := by simp only [w]; ring
  have hsq : ‖N‖ ^ 2 - 1 = 2 * w.re + ‖w‖ ^ 2 := by
    rw [hN, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp; ring
  rw [hq]
  constructor
  · rw [hsq, hre]
    have h1 : |2 * u.re| ≤ 2 * D / x ^ 2 := by
      rw [abs_mul, abs_two, mul_div_assoc]
      have := (Complex.abs_re_le_norm u).trans hub
      linarith
    have h2 : ‖w‖ ^ 2 ≤ (A + D) ^ 2 / x ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hwb 2
      rwa [div_pow] at this
    calc |2 * u.re + ‖w‖ ^ 2| ≤ |2 * u.re| + |‖w‖ ^ 2| := abs_add_le _ _
      _ = |2 * u.re| + ‖w‖ ^ 2 := by rw [abs_of_nonneg (sq_nonneg ‖w‖)]
      _ ≤ 2 * D / x ^ 2 + (A + D) ^ 2 / x ^ 2 := add_le_add h1 h2
      _ = _ := by ring
  · have : ‖N‖ ≤ 1 + (A + D) := by
      rw [hN]
      refine (norm_add_le _ _).trans ?_
      rw [norm_one]
      have : (A + D) / x ≤ A + D := div_le_self (by positivity) hx
      linarith
    exact pow_le_pow_left₀ (norm_nonneg _) this 2

/-- **The uniform bound** `|θ_ν′(t) − 1| ≤ B/t²` for `0 ≤ ν ≤ V`, `t ≥ 1`. -/
theorem besselThetaD_uniform {V : ℝ} (hV : 0 ≤ V) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ ν : ℝ, 0 ≤ ν → ν ≤ V → ∀ t : ℝ, 1 ≤ t → |besselThetaD ν t - 1| ≤ B / t ^ 2 := by
  obtain ⟨E, Q, hE, hQ, hu⟩ := besselM_sq_uniform (V := V + 1) (by linarith)
  refine ⟨2 * E * (2 * (V ^ 2 + 1) * Q + 2), by positivity, fun ν hν0 hνV t ht => ?_⟩
  have hπ := Real.pi_pos
  have ht0 : 0 < t := by linarith
  have hM := besselM_pos ν ht0
  obtain ⟨hq1, -⟩ := hu ν hν0 (by linarith) t ht
  set q := π / 2 * t * besselM ν t ^ 2
  have hθ : besselThetaD ν t = 1 / q := by simp only [besselThetaD, q]; field_simp
  by_cases hcase : 2 * E ≤ t ^ 2
  · have hq12 : 1 / 2 ≤ q := by
      have : E / t ^ 2 ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
      linarith [(abs_le.mp hq1).1]
    have hqpos : 0 < q := by linarith
    rw [hθ, show 1 / q - 1 = (1 - q) / q by field_simp, abs_div, abs_of_pos hqpos, abs_sub_comm,
      div_le_iff₀ hqpos]
    have hB : 2 * E ≤ 2 * E * (2 * (V ^ 2 + 1) * Q + 2) := by
      have : 1 ≤ 2 * (V ^ 2 + 1) * Q + 2 := by nlinarith [sq_nonneg V]
      nlinarith
    calc |q - 1| ≤ E / t ^ 2 := hq1
      _ ≤ 2 * E * (2 * (V ^ 2 + 1) * Q + 2) / t ^ 2 * (1 / 2) := by
          rw [div_mul_eq_mul_div, mul_one_div]; gcongr; linarith
      _ ≤ _ := by gcongr
  · push Not at hcase
    -- `θ′ ≤ (πt/2)N²` and `N ≤ (ν/t)M_ν + M_{ν+1}`
    have hL := besselM_sq_mul_besselN_sq ν ht0
    have hθN : besselThetaD ν t ≤ π / 2 * t * besselN ν t ^ 2 := by
      simp only [besselThetaD]
      rw [div_le_iff₀ (by positivity)]
      have : (2 / (π * t)) ^ 2 ≤ besselM ν t ^ 2 * besselN ν t ^ 2 := by
        rw [hL]; nlinarith [sq_nonneg (besselR ν t)]
      have e : π / 2 * t * besselN ν t ^ 2 * (π * t * besselM ν t ^ 2) =
          (π * t) ^ 2 / 2 * (besselM ν t ^ 2 * besselN ν t ^ 2) := by ring
      rw [e]
      calc (2 : ℝ) = (π * t) ^ 2 / 2 * (2 / (π * t)) ^ 2 := by field_simp
        _ ≤ _ := by gcongr
    have hNb : besselN ν t ≤ V * besselM ν t + besselM (ν + 1) t := by
      rw [besselN_eq_norm ν ht0, deriv_hankelH1_rec (ν : ℂ) (ofReal_mem_slitPlane_pos ht0),
        besselM_eq_norm ν ht0, besselM_eq_norm (ν + 1) ht0]
      push_cast
      refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
      rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hν0,
        Real.norm_of_nonneg ht0.le]
      gcongr
      calc ν / t ≤ ν := div_le_self hν0 ht
        _ ≤ V := hνV
    obtain ⟨-, hQν⟩ := hu ν hν0 (by linarith) t ht
    obtain ⟨-, hQν1⟩ := hu (ν + 1) (by linarith) (by linarith) t ht
    have hM1 := (besselM_pos (ν + 1) ht0).le
    have hθb : besselThetaD ν t ≤ 2 * (V ^ 2 + 1) * Q := by
      refine hθN.trans ?_
      have hN2 : besselN ν t ^ 2 ≤ 2 * (V ^ 2 * besselM ν t ^ 2 + besselM (ν + 1) t ^ 2) := by
        have := pow_le_pow_left₀ (besselN_pos ν ht0).le hNb 2
        nlinarith [sq_nonneg (V * besselM ν t - besselM (ν + 1) t)]
      calc π / 2 * t * besselN ν t ^ 2 ≤ π / 2 * t * (2 * (V ^ 2 * besselM ν t ^ 2 +
            besselM (ν + 1) t ^ 2)) := by gcongr
        _ = 2 * (V ^ 2 * (π / 2 * t * besselM ν t ^ 2) +
            π / 2 * t * besselM (ν + 1) t ^ 2) := by ring
        _ ≤ 2 * (V ^ 2 * Q + Q) := by gcongr
        _ = _ := by ring
    have hθ0 : 0 ≤ besselThetaD ν t := by simp only [besselThetaD]; positivity
    have hs : 1 ≤ 2 * E / t ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
    calc |besselThetaD ν t - 1| ≤ besselThetaD ν t + 1 := by
          rw [abs_le]; constructor <;> linarith
      _ ≤ 2 * (V ^ 2 + 1) * Q + 2 := by linarith
      _ ≤ (2 * (V ^ 2 + 1) * Q + 2) * (2 * E / t ^ 2) := le_mul_of_one_le_right (by positivity) hs
      _ = _ := by ring

theorem continuousOn_besselThetaD_nu {t : ℝ} (ht : 0 < t) :
    Continuous fun ν : ℝ => besselThetaD ν t := by
  have hH : Continuous fun ν : ℝ => hankelH1 (ν : ℂ) (t : ℂ) :=
    (dlmf_10_2_5_entire_nu (z := (t : ℂ)) (by exact_mod_cast ht.ne')).continuous.comp
      Complex.continuous_ofReal
  have e : (fun ν : ℝ => besselThetaD ν t) =
      fun ν : ℝ => 2 / (π * t * ‖hankelH1 (ν : ℂ) (t : ℂ)‖ ^ 2) := by
    funext ν; rw [besselThetaD, besselM_eq_norm ν ht]
  rw [e]
  refine continuous_const.div (continuous_const.mul (hH.norm.pow 2)) fun ν => ?_
  have := norm_pos_iff.mpr (hankelH1_ofReal_ne_zero ν ht)
  have := Real.pi_pos
  positivity

/-- `ν ↦ C_ν` is continuous on `[0, ∞)`. -/
theorem continuousOn_besselThetaC : ContinuousOn besselThetaC (Ici 0) := by
  have hI : ∀ V : ℝ, 0 ≤ V →
      ContinuousOn (fun ν => ∫ t in Ioi 1, (besselThetaD ν t - 1)) (Icc 0 V) := by
    intro V hV
    obtain ⟨B, hB, hb⟩ := besselThetaD_uniform hV
    refine continuousOn_of_dominated (bound := fun t => B * t ^ (-2 : ℝ)) ?_ ?_ ?_ ?_
    · intro ν _
      exact (((continuousOn_besselThetaD ν).sub continuousOn_const).mono
        fun t (ht : t ∈ Ioi 1) => show t ∈ Ioi 0 from lt_trans one_pos ht).aestronglyMeasurable
        measurableSet_Ioi
    · intro ν hν
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t (ht : 1 < t) => ?_)
      rw [Real.norm_eq_abs, Real.rpow_neg (by linarith), Real.rpow_two, ← div_eq_mul_inv]
      exact hb ν hν.1 hν.2 t ht.le
    · exact (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul B
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t (ht : 1 < t) => ?_)
      exact ((continuousOn_besselThetaD_nu (by linarith : (0 : ℝ) < t)).sub
        continuous_const).continuousOn
  intro ν₀ hν₀
  have hV : 0 ≤ ν₀ + 1 := by have : (0 : ℝ) ≤ ν₀ := hν₀; linarith
  have hc : ContinuousOn besselThetaC (Icc 0 (ν₀ + 1)) := by
    refine ((continuousOn_besselTheta_one.mono Icc_subset_Ici_self).sub continuousOn_const).add
      (hI _ hV) |>.congr fun ν _ => rfl
  have hmem : Icc 0 (ν₀ + 1) ∈ 𝓝[Ici 0] ν₀ := by
    refine mem_nhdsWithin.mpr ⟨Iio (ν₀ + 1), isOpen_Iio, by simp, fun ν hν => ⟨hν.2, hν.1.le⟩⟩
  exact (hc ν₀ ⟨hν₀, by linarith⟩).mono_of_mem_nhdsWithin hmem

/-- `M_{1/2}(x)² = 2/(πx)`. -/
theorem besselM_half_sq {x : ℝ} (hx : 0 < x) : besselM (1 / 2) x ^ 2 = 2 / (π * x) := by
  obtain ⟨⟨hJ, hJ'⟩, ⟨hY, hY'⟩⟩ := dlmf_10_16_1 (ofReal_mem_slitPlane_pos hx)
  have hs : ((2 / (π * x) : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (2 / (π * x)) : ℝ) : ℂ) := by
    rw [show ((2 : ℂ) / (π * x)) = ((2 / (π * x) : ℝ) : ℂ) by push_cast; ring,
      Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    norm_num
  rw [besselM_sq]
  have eJ : besselJr (1 / 2) x = Real.sqrt (2 / (π * x)) * Real.sin x := by
    rw [besselJr, show (((1 / 2 : ℝ)) : ℂ) = 1 / 2 by push_cast; ring, hJ, hJ', hs,
      ← Complex.ofReal_sin, ← Complex.ofReal_mul, Complex.ofReal_re]
  have eY : besselYr (1 / 2) x = -(Real.sqrt (2 / (π * x)) * Real.cos x) := by
    rw [besselYr, show (((1 / 2 : ℝ)) : ℂ) = 1 / 2 by push_cast; ring]
    rw [show besselY (1 / 2) (x : ℂ) = -(-besselY (1 / 2) (x : ℂ)) by ring, hY', hs,
      ← Complex.ofReal_cos, ← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_re]
  rw [eJ, eY]
  have : Real.sqrt (2 / (π * x)) ^ 2 = 2 / (π * x) := Real.sq_sqrt (by positivity)
  nlinarith [Real.sin_sq_add_cos_sq x]

/-- `C_{1/2} = −π/2`. -/
theorem besselThetaC_half : besselThetaC (1 / 2) = -(π / 2) := by
  have hD : ∀ t : ℝ, 0 < t → besselThetaD (1 / 2) t = 1 := fun t ht => by
    rw [besselThetaD, besselM_half_sq ht]
    have := Real.pi_pos
    field_simp
  have h1 : besselTheta (1 / 2) 1 = -(π / 2) + 1 := by
    rw [besselTheta]
    congr 1
    rw [setIntegral_congr_fun measurableSet_Ioc fun t ht => by
      show 2 / (π * t * besselM (1 / 2) t ^ 2) = 1
      exact hD t ht.1]
    simp
  rw [besselThetaC, h1, setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) => by
    show besselThetaD (1 / 2) t - 1 = 0
    rw [hD t (by linarith), sub_self]]
  simp

/-- **`C_ν = −(ν/2 + 1/4)π`** for `ν ≥ 0`. -/
theorem besselThetaC_eq {ν : ℝ} (hν : 0 ≤ ν) : besselThetaC ν = -((ν / 2 + 1 / 4) * π) := by
  set f : ℝ → ℝ := fun ν => (besselThetaC ν + ν * π / 2 + π / 4) / (2 * π)
  have hπ := Real.pi_pos
  have hf : ContinuousOn f (Ici 0) :=
    ((continuousOn_besselThetaC.add (continuousOn_id.mul continuousOn_const |>.div_const 2)).add
      continuousOn_const).div_const _
  have hint : ∀ μ ∈ Ici (0 : ℝ), ∃ k : ℤ, f μ = k := fun μ hμ => by
    obtain ⟨k, hk⟩ := besselThetaC_mod (ν := μ) hμ
    exact ⟨k, by simp only [f]; rw [hk]; field_simp⟩
  have hhalf : f (1 / 2) = 0 := by
    simp only [f]; rw [besselThetaC_half]; field_simp; ring
  -- an integer-valued continuous function on `[0, ∞)` is constant
  have hconst : f ν = 0 := by
    obtain ⟨k, hk⟩ := hint ν hν
    by_contra hne
    rw [hk] at hne
    have hk0 : k ≠ 0 := by exact_mod_cast hne
    have hpre : IsPreconnected (uIcc ν (1 / 2)) := isPreconnected_uIcc
    have hsub : uIcc ν (1 / 2) ⊆ Ici 0 := fun t ht => by
      rw [mem_uIcc] at ht; simp only [mem_Ici]
      rcases ht with h | h <;> linarith [h.1]
    have hfc := hf.mono hsub
    set c : ℝ := if 0 < k then 1 / 2 else -(1 / 2)
    have hc : c ∈ uIcc (f ν) (f (1 / 2)) := by
      rw [hk, hhalf, mem_uIcc]
      by_cases h : 0 < k
      · simp only [c, h, ite_true]
        have : (1 : ℝ) ≤ k := by exact_mod_cast h
        right; exact ⟨by norm_num, by linarith⟩
      · simp only [c, h, ite_false]
        left
        have : k ≤ -1 := by omega
        have : (k : ℝ) ≤ -1 := by exact_mod_cast this
        constructor <;> linarith
    obtain ⟨t, ht, hft⟩ := intermediate_value_uIcc hfc hc
    obtain ⟨j, hj⟩ := hint t (hsub ht)
    rw [hj] at hft
    by_cases h : 0 < k
    · simp only [c, h, ite_true] at hft
      have h1 : (j : ℝ) * 2 = 1 := by linarith
      have : (j * 2 : ℤ) = 1 := by exact_mod_cast h1
      omega
    · simp only [c, h, ite_false] at hft
      have h1 : (j : ℝ) * 2 = -1 := by linarith
      have : (j * 2 : ℤ) = -1 := by exact_mod_cast h1
      omega
  simp only [f] at hconst
  field_simp at hconst
  linarith

/-- DLMF's coefficient of `x^{−(2k+1)}` in 10.18.18: `−r_{k+1}/(2k+1)`. -/
noncomputable def besselThetaCoeff (ν : ℝ) (k : ℕ) : ℝ :=
  -(recipCoeffR (besselThetaA ν) (k + 1) / (2 * k + 1))

/-- **DLMF 10.18.18**: for `ν ≥ 0`,
`θ_ν(x) = x − (ν/2 + 1/4)π + ∑_{k<K} t_k/x^{2k+1} + O(x^{−2K−1})`, `t_k = besselThetaCoeff ν k`. -/
theorem dlmf_10_18_18 {ν : ℝ} (hν : 0 ≤ ν) (K : ℕ) : ∃ C R : ℝ, 1 ≤ R ∧ ∀ x, R ≤ x →
    |besselTheta ν x - (x - (ν / 2 + 1 / 4) * π +
      ∑ k ∈ Finset.range K, besselThetaCoeff ν k / x ^ (2 * k + 1))| ≤ C / x ^ (2 * K + 1) := by
  obtain ⟨C, R, hR, h⟩ := besselTheta_expansion hν K
  refine ⟨C, R, hR, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  refine le_of_eq_of_le ?_ (h x hx)
  congr 1
  rw [besselThetaC_eq hν]
  simp only [besselThetaCoeff, Finset.sum_neg_distrib, neg_div]
  have : ∀ k ∈ Finset.range K, recipCoeffR (besselThetaA ν) (k + 1) / (2 * (k : ℝ) + 1) /
      x ^ (2 * k + 1) = recipCoeffR (besselThetaA ν) (k + 1) / ((2 * k + 1) * x ^ (2 * k + 1)) :=
    fun k _ => by rw [div_div]
  rw [Finset.sum_congr rfl this]
  ring

/-- The printed coefficients of 10.18.18: with `μ = 4ν²`,
`(μ − 1)/(2·4)`, `(μ − 1)(μ − 25)/(6·4³)`, `(μ − 1)(μ² − 114μ + 1073)/(5·4⁵)`,
`(μ − 1)(5μ³ − 1535μ² + 54703μ − 375733)/(14·4⁷)`. -/
theorem dlmf_10_18_18_coeffs (ν : ℝ) :
    let μ := 4 * ν ^ 2
    besselThetaCoeff ν 0 = (μ - 1) / (2 * 4) ∧
      besselThetaCoeff ν 1 = (μ - 1) * (μ - 25) / (6 * 4 ^ 3) ∧
      besselThetaCoeff ν 2 = (μ - 1) * (μ ^ 2 - 114 * μ + 1073) / (5 * 4 ^ 5) ∧
      besselThetaCoeff ν 3 =
        (μ - 1) * (5 * μ ^ 3 - 1535 * μ ^ 2 + 54703 * μ - 375733) / (14 * 4 ^ 7) := by
  intro μ
  set a := besselThetaA ν
  set r := recipCoeffR a
  have ha0 : a 0 = 1 := besselThetaA_zero ν
  have hr0 : r 0 = 1 := recipCoeffR_zero ha0
  have ha : ∀ k, a k = besselM2CoeffR ν k / 4 ^ k := fun k => rfl
  have ha1 : a 1 = (μ - 1) / 8 := by
    rw [ha]; simp [besselM2CoeffR, μ]; ring
  have ha2 : a 2 = 3 * (μ - 1) * (μ - 9) / 128 := by
    rw [ha]; simp [besselM2CoeffR, Finset.prod_range_succ, μ]; ring
  have ha3 : a 3 = 15 * (μ - 1) * (μ - 9) * (μ - 25) / 3072 := by
    rw [ha]; simp [besselM2CoeffR, Finset.prod_range_succ, μ]; ring
  have ha4 : a 4 = 105 * (μ - 1) * (μ - 9) * (μ - 25) * (μ - 49) / 98304 := by
    rw [ha]; simp [besselM2CoeffR, Finset.prod_range_succ, μ]; ring
  have conv : ∀ s, 0 < s → ∑ k ∈ Finset.range (s + 1), a k * r (s - k) = 0 := fun s hs => by
    have := recipCoeffR_conv ha0 s
    rwa [ite_eq_right (by omega)] at this
  have e1 := conv 1 one_pos
  have e2 := conv 2 two_pos
  have e3 := conv 3 (by norm_num)
  have e4 := conv 4 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_self,
    Nat.sub_zero] at e1 e2 e3 e4
  norm_num at e1 e2 e3 e4
  rw [ha0, hr0, ha1] at e1
  have hr1 : r 1 = -((μ - 1) / 8) := by linear_combination e1
  rw [ha0, hr0, ha1, ha2, hr1] at e2
  have hr2 : r 2 = -((μ - 1) * (μ - 25) / 128) := by linear_combination e2
  rw [ha0, hr0, ha1, ha2, ha3, hr1, hr2] at e3
  have hr3 : r 3 = -((μ - 1) * (μ ^ 2 - 114 * μ + 1073) / 1024) := by linear_combination e3
  rw [ha0, hr0, ha1, ha2, ha3, ha4, hr1, hr2, hr3] at e4
  have hr4 : r 4 = -((μ - 1) * (5 * μ ^ 3 - 1535 * μ ^ 2 + 54703 * μ - 375733) / 32768) := by
    linear_combination e4
  refine ⟨?_, ?_, ?_, ?_⟩
  · show -(r 1 / (2 * ((0 : ℕ) : ℝ) + 1)) = _
    rw [hr1]; push_cast; ring
  · show -(r 2 / (2 * ((1 : ℕ) : ℝ) + 1)) = _
    rw [hr2]; push_cast; ring
  · show -(r 3 / (2 * ((2 : ℕ) : ℝ) + 1)) = _
    rw [hr3]; push_cast; ring
  · show -(r 4 / (2 * ((3 : ℕ) : ℝ) + 1)) = _
    rw [hr4]; push_cast; ring

end Azurite.DLMF
