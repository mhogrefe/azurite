/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21UnifJ
public import Azurite.Texts.DLMF.Chapter10.Section20YWr

@[expose] public section

/-!
# `J′_ν(j_{ν,m})` uniformly in `m` (DLMF 10.21.42)

At the zero `ζ*` of `W_J = q^{−1/2}J_ν(νz(ζ))`: `W_J′(ζ*) = −q^{1/2}zνJ′_ν(νz)`, and
`W_J = √2ν^{−1/3}(1 + δ)W`, so `J′_ν(j_{ν,m}) = −√2ν^{−1/3}(1 + δ)W′(ζ*)/(νz q^{1/2})`. Then
`W′(ζ*) = ν^{2/3}Ai′(a_m)(1 + O(ν⁻²))` (all terms of the derivative expansion, relative to
`ν^{2/3}|Ai′(a_m)| = ν^{2/3}/(πM(a_m))`, `ai_W'_at_zero`), `zq^{1/2}` moves by a factor
`1 + O(ν⁻²)` between `ζ*` and `ζ_m` (`log_zq_lip`), and `zh = √2zq^{1/2}`.
-/

open Set Filter Topology
open scoped Real

namespace Azurite.DLMF

/-- `|Ai′(a_m)|·M(a_m) = 1/π` (Wronskian at a zero of `Ai`). -/
theorem airyAiD_mul_airyM_zero {m : ℕ} (hm : 1 ≤ m) :
    |Airy.AiD (airyZeroA m)| * airyM (airyZeroA m) = 1 / π := by
  set a := airyZeroA m
  have h0 := airyAi_airyZeroA hm
  have hW := airy_wronskian_real a
  rw [h0, zero_mul, zero_sub] at hW
  have hM : airyM a = |Airy.Bi a| := by
    rw [dlmf_9_8_3, h0, sq, zero_mul, zero_add, Real.sqrt_sq_eq_abs]
  rw [hM, ← abs_mul, show Airy.AiD a * Airy.Bi a = -(1 / π) by linarith, abs_neg,
    abs_of_pos (by positivity)]

/-- At a zero of `J_ν(νz(ζ))`: `W_J′ = −q^{1/2}zνJ′_ν(νz)`. -/
theorem besselWJd_of_zero {ν ζ : ℝ} (hν : 0 < ν) (h0 : besselJs ν (unifZOf ζ) = 0) :
    besselWJd ν ζ = -(unifQ ζ ^ (1 / 2 : ℝ) * unifZOf ζ * ν *
      besselJrD ν (ν * unifZOf ζ)) := by
  have hq := unifQ_pos ζ
  rw [besselWJd, liouvilleWd, h0, mul_zero, zero_add, besselJsd_eq hν (unifZOf_pos ζ)]
  have e : unifQ ζ ^ (1 / 2 : ℝ) = unifQ ζ ^ (-(1 / 2 : ℝ)) * unifQ ζ := by
    rw [← Real.rpow_add_one hq.ne']; norm_num
  rw [e]; ring

/-- **`log(zq^{1/2})` is Lipschitz on `(−∞, 0]`.** -/
theorem log_zq_lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : ℝ, a ≤ 0 → b ≤ 0 →
    |Real.log (unifZOf b * unifQ b ^ (1 / 2 : ℝ)) -
      Real.log (unifZOf a * unifQ a ^ (1 / 2 : ℝ))| ≤ L * |b - a| := by
  obtain ⟨Cq, hCq, hq⟩ := unifQ_bound
  set G : ℝ → ℝ := fun ζ => -unifQ ζ + deriv unifQ ζ / (2 * unifQ ζ)
  have hGc : Continuous G := by
    have h1 := contDiff_unifQ.continuous
    have h2 := contDiff_unifQ.continuous_deriv (by simp)
    exact h1.neg.add (h2.div (continuous_const.mul h1) fun ζ => by have := unifQ_pos ζ; positivity)
  obtain ⟨C₂, h₂⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    hGc.continuousOn
  set L := max (Cq + 1 / 4 + Cq + Cq ^ 3 / 2) |C₂|
  have hGb : ∀ ζ ≤ 0, |G ζ| ≤ L := by
    intro ζ hζ
    rcases le_or_gt ζ (-1) with h | h
    · have hζ0 : ζ < 0 := by linarith
      have hode := unifQ_ode ζ
      have hq0 := unifQ_pos ζ
      have hqb := hq ζ hζ
      have hq' : deriv unifQ ζ = (unifQ ζ / 2 + ζ * unifQ ζ ^ 2 - unifQ ζ ^ 4) / ζ := by
        rw [eq_div_iff hζ0.ne]; linear_combination hode
      have e : G ζ = -unifQ ζ / 2 + 1 / (4 * ζ) - unifQ ζ ^ 3 / (2 * ζ) := by
        have hζne : ζ ≠ 0 := hζ0.ne
        simp only [G]; rw [hq']; field_simp; ring
      rw [e]
      have h1 : |1 / (4 * ζ)| ≤ 1 / 4 := by
        rw [abs_div, abs_one, abs_of_neg (by linarith : 4 * ζ < 0)]
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      have h2 : |unifQ ζ ^ 3 / (2 * ζ)| ≤ Cq ^ 3 / 2 := by
        rw [abs_div, abs_of_pos (pow_pos hq0 3), abs_of_neg (by linarith : 2 * ζ < 0)]
        exact div_le_div₀ (by positivity) (pow_le_pow_left₀ hq0.le hqb 3) (by norm_num)
          (by linarith)
      have h3 : |-unifQ ζ / 2| ≤ Cq := by
        rw [neg_div, abs_neg, abs_of_pos (by positivity)]; linarith
      calc _ ≤ |-unifQ ζ / 2 + 1 / (4 * ζ)| + |unifQ ζ ^ 3 / (2 * ζ)| := abs_sub _ _
        _ ≤ |-unifQ ζ / 2| + |1 / (4 * ζ)| + |unifQ ζ ^ 3 / (2 * ζ)| := by
            gcongr; exact abs_add_le _ _
        _ ≤ Cq + 1 / 4 + Cq ^ 3 / 2 := by linarith only [h1, h2, h3]
        _ ≤ Cq + 1 / 4 + Cq + Cq ^ 3 / 2 := by linarith
        _ ≤ L := le_max_left _ _
    · have := h₂ ζ ⟨h.le, hζ⟩
      rw [Real.norm_eq_abs] at this
      exact (this.trans (le_abs_self _)).trans (le_max_right _ _)
  refine ⟨L, le_max_of_le_right (abs_nonneg _), fun a b ha hb => ?_⟩
  set g : ℝ → ℝ := fun ζ => Real.log (unifZOf ζ * unifQ ζ ^ (1 / 2 : ℝ))
  have hg : ∀ ζ, HasDerivAt g (G ζ) ζ := by
    intro ζ
    have hz := unifZOf_pos ζ
    have hq0 := unifQ_pos ζ
    have e : g = fun ζ => Real.log (unifZOf ζ) + 1 / 2 * Real.log (unifQ ζ) := by
      funext t
      simp only [g]
      rw [Real.log_mul (unifZOf_pos t).ne' (Real.rpow_pos_of_pos (unifQ_pos t) _).ne',
        Real.log_rpow (unifQ_pos t)]
    rw [e]
    have h1 := (hasDerivAt_unifZOf ζ).log hz.ne'
    have h2 := ((contDiff_unifQ.differentiable (by simp) ζ).hasDerivAt.log hq0.ne').const_mul (1 / 2 : ℝ)
    refine (h1.add h2).congr_deriv ?_
    simp only [G]; field_simp
  have hsub : uIcc a b ⊆ Iic 0 := fun t ht => by
    rcases le_total a b with h | h
    · rw [uIcc_of_le h] at ht; exact ht.2.trans hb
    · rw [uIcc_of_ge h] at ht; exact ht.2.trans ha
  have := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (C := L)
    (fun t _ => (hg t).hasDerivWithinAt)
    (fun t ht => (Real.norm_eq_abs _).trans_le (hGb t (hsub ht))) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  exact this

set_option maxHeartbeats 4000000 in
/-- **`W′` at the zero**: `|W′(ζ*) − ν^{2/3}Ai′(a_m)|·M(a_m) ≤ K₄/ν^{4/3}`, given the location
`|ν^{2/3}ζ* − a_m| ≤ R/(ν^{4/3}√(1 − ζ_m))`. -/
theorem UnifJData.deriv_at_zero (C R : ℝ) (hR : 0 ≤ R) : ∃ K₄ : ℝ, 0 ≤ K₄ ∧
    ∀ ν : ℝ, 1 ≤ ν → ∀ W W' : ℝ → ℝ, UnifJData ν C W W' → ∀ m : ℕ, 1 ≤ m → ∀ ζ : ℝ,
      (ν ^ (1 / 3 : ℝ)) ^ 2 * ζ ∈ Icc (winL m) (winR m) →
      |(ν ^ (1 / 3 : ℝ)) ^ 2 * ζ - airyZeroA m| * ((ν ^ (1 / 3 : ℝ)) ^ 4 *
        √(1 - airyZeroA m / (ν ^ (1 / 3 : ℝ)) ^ 2)) ≤ R →
      |W' ζ - (ν ^ (1 / 3 : ℝ)) ^ 2 * Airy.AiD (airyZeroA m)| * airyM (airyZeroA m) ≤
        K₄ / (ν ^ (1 / 3 : ℝ)) ^ 4 := by
  obtain ⟨cA, hcA0, hcA⟩ := sumA_sub_one
  obtain ⟨cB, hcB0, hcB⟩ := sumB_scale
  obtain ⟨cA', hcA'0, hcA'⟩ := sumA_deriv_bound
  obtain ⟨cB', hcB'0, hcB'⟩ := sumB_deriv_bound
  obtain ⟨KMs, hKMs0, hKMs⟩ := airyM_sq_near
  obtain ⟨KNs, hKNs0, hKNs⟩ := airyN_sq_near
  set KPN := √(KMs * KNs)
  refine ⟨KPN * (2 * |C| + cA' + √2 * cB * R + cB' + cA + 2 * R ^ 2), by positivity,
    fun ν hν W W' hD m hm ζ hζw hloc => ?_⟩
  have hν0 : 0 < ν := by linarith
  set w := ν ^ (1 / 3 : ℝ) with hwdef
  have hw : 1 ≤ w := one_le_rpow_third hν
  have hw3 : w ^ 3 = ν := rpow_third_pow_three hν0.le
  have hw2pos : 0 < w ^ 2 := by positivity
  have hν43 : ν ^ (4 / 3 : ℝ) = w ^ 4 := rpow_four_thirds_eq hν0.le
  have hν2w : ν ^ 2 = w ^ 6 := by rw [← hw3]; ring
  have hν5w : ν ^ (2 * 3 - 1) = w ^ 15 := by rw [← hw3]; ring
  set x := w ^ 2 * ζ with hxdef
  set a := airyZeroA m
  have ha0 : Airy.Ai a = 0 := airyAi_airyZeroA hm
  have ha1 : a < -1 := (win_sub hm (airyZeroA_mem_win hm)).1
  have hxa1 : |x - a| ≤ 1 := (win_sub hm hζw).2.trans (windowTheta_le_pi_six.trans
    (by linarith [Real.pi_lt_four]))
  have hx0 : x ≤ 0 := by linarith [(abs_le.1 hxa1).2]
  have hζ0 : ζ ≤ 0 := by
    have : ζ = x / w ^ 2 := by simp only [x]; field_simp
    rw [this]; exact div_nonpos_of_nonpos_of_nonneg hx0 hw2pos.le
  set ζm := a / w ^ 2
  have hζm0 : ζm ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hw2pos.le
  set sk := √(1 - ζm)
  have hsk : 1 ≤ sk := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 - ζm by linarith); rwa [Real.sqrt_one] at this
  have ha_sk' : 1 - a ≤ w ^ 2 * sk ^ 2 := by
    rw [Real.sq_sqrt (by linarith)]
    have : a = w ^ 2 * ζm := by simp only [ζm]; field_simp
    rw [this]; nlinarith
  set D := |x - a|
  have hDb : D ≤ R / (w ^ 4 * sk) := by rw [le_div_iff₀ (by positivity)]; exact hloc
  have hDle : D ≤ 1 := hxa1
  have hζs : √(1 - ζ) ≤ √2 * sk := by
    rw [← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    have e : ζ - ζm = (x - a) / w ^ 2 := by simp only [x, ζm]; field_simp
    have h1 : |ζ - ζm| ≤ 1 := by
      rw [e, abs_div, abs_of_pos hw2pos, div_le_one hw2pos]; nlinarith
    linarith [(abs_le.1 h1).1]
  -- Airy at the zero
  set Ma := airyM a
  have hMa := airyM_pos a
  set Nb := √(KNs * √(1 - a))
  have hNb : ∀ t, |t - a| ≤ 1 → airyN t ≤ Nb := fun t ht => by
    rw [← Real.sqrt_sq (airyN_pos t).le]; exact Real.sqrt_le_sqrt (hKNs a t ha1.le ht)
  have hMN : Ma * Nb ≤ KPN := by
    rw [show Ma * Nb = √(Ma ^ 2 * (KNs * √(1 - a))) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hMa.le]]
    refine Real.sqrt_le_sqrt ?_
    calc Ma ^ 2 * (KNs * √(1 - a)) = (Ma ^ 2 * √(1 - a)) * KNs := by ring
      _ ≤ KMs * KNs := mul_le_mul_of_nonneg_right (hKMs a a ha1.le (by simp)) hKNs0
  have hYb : ∀ t ∈ uIcc a x, |t| ≤ 2 * (1 - a) := fun t ht => by
    have htd : |t - a| ≤ 1 := (abs_sub_left_of_mem_uIcc ht).trans hxa1
    obtain ⟨-, h2⟩ := near_one_sub ha1.le htd
    have : t ≤ 0 := by linarith [(abs_le.1 htd).2]
    rw [abs_of_nonpos this]; linarith
  obtain ⟨hAD, -⟩ := airy_second_order (y := x) ha0 hYb fun t ht =>
    hNb t ((abs_sub_left_of_mem_uIcc ht).trans hxa1)
  have hAix : |Airy.Ai x| ≤ D * Nb := by
    have := (convex_uIcc a x).norm_image_sub_le_of_norm_hasDerivWithin_le (f := Airy.Ai)
      (f' := Airy.AiD) (C := Nb) (fun s _ => (Airy.hasDerivAt_Ai s).hasDerivWithinAt)
      (fun s hs => (Real.norm_eq_abs _).trans_le ((airyN_envelope s).1.trans
        (hNb s ((abs_sub_left_of_mem_uIcc hs).trans hxa1)))) left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ha0, sub_zero] at this
    linarith
  have hADx : |Airy.AiD x| ≤ Nb := ((airyN_envelope x).1).trans (hNb x hxa1)
  -- the expansion of `W′`
  have h1 := hD.approxD ζ
  rw [rpow_two_thirds_eq hν0.le, hν43, hν5w] at h1
  set SA := sumA unifAc ν 3 ζ
  set SB := sumB unifBc ν 3 ζ
  set SA' := sumA (fun s => deriv (unifAc s)) ν 3 ζ
  set SB' := sumB (fun s => deriv (unifBc s)) ν 3 ζ
  set E := W' ζ - (Airy.Ai x * (SA' + w ^ 4 * ζ * SB) + Airy.AiD x * (w ^ 2 * SA + SB'))
  have hE : |E| * Ma ≤ 2 * |C| * KPN / w ^ 4 := by
    have hEnv := envAiD_le_two_airyN x
    have heBi : 0 < eBi x := lt_of_lt_of_le (eAi_pos x) (eAi_le_eBi x)
    have hE0 : 0 ≤ envAiD x := by
      unfold envAiD
      exact add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (div_nonneg (eAi_pos x).le heBi.le))
    have h2 : |E| ≤ |C| * w ^ 2 / w ^ 15 * (2 * Nb) :=
      h1.trans (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
        hw2pos.le) (by positivity)) (hEnv.trans (by linarith [hNb x hxa1])) hE0 (by positivity))
    calc |E| * Ma ≤ |C| * w ^ 2 / w ^ 15 * (2 * Nb) * Ma := mul_le_mul_of_nonneg_right h2 hMa.le
      _ = 2 * |C| * (Ma * Nb) / w ^ 13 := by field_simp
      _ ≤ 2 * |C| * KPN / w ^ 13 := by gcongr
      _ ≤ 2 * |C| * KPN / w ^ 4 := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ hw (by norm_num))
  have t1 : |Airy.Ai x * SA'| * Ma ≤ KPN * cA' / w ^ 4 := by
    have hS := (hcA' ν hν ζ hζ0).trans_eq (by rw [hν2w])
    rw [abs_mul]
    calc |Airy.Ai x| * |SA'| * Ma ≤ D * Nb * (cA' / w ^ 6) * Ma := by gcongr
      _ = D * (Ma * Nb) * cA' / w ^ 6 := by ring
      _ ≤ 1 * KPN * cA' / w ^ 6 := by gcongr
      _ ≤ KPN * cA' / w ^ 4 := by
          rw [one_mul]; exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ hw (by norm_num))
  have t2 : |Airy.Ai x * (w ^ 4 * ζ * SB)| * Ma ≤ √2 * cB * R * KPN / w ^ 4 := by
    have hSB := hcB ν hν ζ hζ0
    rw [hν43] at hSB
    have hζ1 : |ζ| ≤ 1 - ζ := by rw [abs_of_nonpos hζ0]; linarith
    have hs0 : 0 ≤ √(1 - ζ) := Real.sqrt_nonneg _
    have hsq : (1 - ζ) = √(1 - ζ) * √(1 - ζ) := (Real.mul_self_sqrt (by linarith)).symm
    have h3 : w ^ 4 * |ζ| * |SB| ≤ cB * √(1 - ζ) := by
      calc w ^ 4 * |ζ| * |SB| ≤ w ^ 4 * (1 - ζ) * |SB| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hζ1 (by positivity)) (abs_nonneg _)
        _ = w ^ 4 * √(1 - ζ) * (|SB| * √(1 - ζ)) := by
            rw [show w ^ 4 * (1 - ζ) * |SB| = w ^ 4 * (√(1 - ζ) * √(1 - ζ)) * |SB| by
              rw [Real.mul_self_sqrt (by linarith)]]
            ring
        _ ≤ w ^ 4 * √(1 - ζ) * (cB / w ^ 4) := mul_le_mul_of_nonneg_left hSB (by positivity)
        _ = cB * √(1 - ζ) := by field_simp
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < w ^ 4)]
    calc |Airy.Ai x| * (w ^ 4 * |ζ| * |SB|) * Ma ≤ D * Nb * (cB * (√2 * sk)) * Ma :=
          mul_le_mul_of_nonneg_right (mul_le_mul hAix
            (h3.trans (mul_le_mul_of_nonneg_left hζs hcB0)) (by positivity)
            (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))) hMa.le
      _ = √2 * cB * (Ma * Nb) * (D * sk) := by ring
      _ ≤ √2 * cB * KPN * (R / w ^ 4) := by
          gcongr
          calc D * sk ≤ R / (w ^ 4 * sk) * sk := mul_le_mul_of_nonneg_right hDb (by linarith)
            _ = R / w ^ 4 := by field_simp
      _ = √2 * cB * R * KPN / w ^ 4 := by ring
  have t3 : |Airy.AiD x * SB'| * Ma ≤ KPN * cB' / w ^ 4 := by
    have hS := hcB' ν hν ζ hζ0
    rw [hν43] at hS
    rw [abs_mul]
    calc |Airy.AiD x| * |SB'| * Ma ≤ Nb * (cB' / w ^ 4) * Ma := by gcongr
      _ = Ma * Nb * cB' / w ^ 4 := by ring
      _ ≤ KPN * cB' / w ^ 4 := by gcongr
  have t4 : |w ^ 2 * Airy.AiD x * (SA - 1)| * Ma ≤ KPN * cA / w ^ 4 := by
    have hS := (hcA ν hν ζ).trans_eq (by rw [hν2w])
    rw [abs_mul, abs_mul, abs_of_pos hw2pos]
    calc w ^ 2 * |Airy.AiD x| * |SA - 1| * Ma ≤ w ^ 2 * Nb * (cA / w ^ 6) * Ma := by gcongr
      _ = Ma * Nb * cA / w ^ 4 := by field_simp
      _ ≤ KPN * cA / w ^ 4 := by gcongr
  have t5 : |w ^ 2 * (Airy.AiD x - Airy.AiD a)| * Ma ≤ 2 * R ^ 2 * KPN / w ^ 4 := by
    rw [abs_mul, abs_of_pos hw2pos]
    have hD2 : D ^ 2 ≤ (R / (w ^ 4 * sk)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hDb 2
    have hNb0 : 0 ≤ Nb := Real.sqrt_nonneg _
    have hin : D ^ 2 * (2 * (1 - a) * Nb) ≤ (R / (w ^ 4 * sk)) ^ 2 * (2 * (w ^ 2 * sk ^ 2) * Nb) :=
      mul_le_mul hD2 (mul_le_mul_of_nonneg_right (by linarith) hNb0)
        (mul_nonneg (by linarith) hNb0) (by positivity)
    calc w ^ 2 * |Airy.AiD x - Airy.AiD a| * Ma ≤ w ^ 2 * (D ^ 2 * (2 * (1 - a) * Nb)) * Ma :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAD hw2pos.le) hMa.le
      _ ≤ w ^ 2 * ((R / (w ^ 4 * sk)) ^ 2 * (2 * (w ^ 2 * sk ^ 2) * Nb)) * Ma :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hin hw2pos.le) hMa.le
      _ = 2 * R ^ 2 * (Ma * Nb) / w ^ 4 := by field_simp
      _ ≤ 2 * R ^ 2 * KPN / w ^ 4 := by gcongr
  have e : W' ζ - w ^ 2 * Airy.AiD a = E + Airy.Ai x * SA' + Airy.Ai x * (w ^ 4 * ζ * SB) +
      Airy.AiD x * SB' + w ^ 2 * Airy.AiD x * (SA - 1) + w ^ 2 * (Airy.AiD x - Airy.AiD a) := by
    simp only [E]; ring
  rw [e]
  have a1 := abs_add_le (E + Airy.Ai x * SA' + Airy.Ai x * (w ^ 4 * ζ * SB) + Airy.AiD x * SB' +
    w ^ 2 * Airy.AiD x * (SA - 1)) (w ^ 2 * (Airy.AiD x - Airy.AiD a))
  have a2 := abs_add_le (E + Airy.Ai x * SA' + Airy.Ai x * (w ^ 4 * ζ * SB) + Airy.AiD x * SB')
    (w ^ 2 * Airy.AiD x * (SA - 1))
  have a3 := abs_add_le (E + Airy.Ai x * SA' + Airy.Ai x * (w ^ 4 * ζ * SB)) (Airy.AiD x * SB')
  have a4 := abs_add_le (E + Airy.Ai x * SA') (Airy.Ai x * (w ^ 4 * ζ * SB))
  have a5 := abs_add_le E (Airy.Ai x * SA')
  have hsum : |E + Airy.Ai x * SA' + Airy.Ai x * (w ^ 4 * ζ * SB) + Airy.AiD x * SB' +
      w ^ 2 * Airy.AiD x * (SA - 1) + w ^ 2 * (Airy.AiD x - Airy.AiD a)| * Ma ≤
      (|E| + |Airy.Ai x * SA'| + |Airy.Ai x * (w ^ 4 * ζ * SB)| + |Airy.AiD x * SB'| +
        |w ^ 2 * Airy.AiD x * (SA - 1)| + |w ^ 2 * (Airy.AiD x - Airy.AiD a)|) * Ma :=
    mul_le_mul_of_nonneg_right (by linarith only [a1, a2, a3, a4, a5]) hMa.le
  have e2 : KPN * (2 * |C| + cA' + √2 * cB * R + cB' + cA + 2 * R ^ 2) / w ^ 4 =
      2 * |C| * KPN / w ^ 4 + KPN * cA' / w ^ 4 + √2 * cB * R * KPN / w ^ 4 + KPN * cB' / w ^ 4 +
        KPN * cA / w ^ 4 + 2 * R ^ 2 * KPN / w ^ 4 := by ring
  rw [e2]
  have : (|E| + |Airy.Ai x * SA'| + |Airy.Ai x * (w ^ 4 * ζ * SB)| + |Airy.AiD x * SB'| +
      |w ^ 2 * Airy.AiD x * (SA - 1)| + |w ^ 2 * (Airy.AiD x - Airy.AiD a)|) * Ma =
      |E| * Ma + |Airy.Ai x * SA'| * Ma + |Airy.Ai x * (w ^ 4 * ζ * SB)| * Ma +
        |Airy.AiD x * SB'| * Ma + |w ^ 2 * Airy.AiD x * (SA - 1)| * Ma +
        |w ^ 2 * (Airy.AiD x - Airy.AiD a)| * Ma := by ring
  linarith only [hsum, this, hE, t1, t2, t3, t4, t5]

/-- `h(ζ) = √2·q(ζ)^{1/2}` (`ζ ≠ 0`). -/
theorem unifH_eq {ζ : ℝ} (hζ : ζ ≠ 0) : unifH ζ = √2 * unifQ ζ ^ (1 / 2 : ℝ) := by
  have hq := unifQ_pos ζ
  have h0 : 0 ≤ unifH ζ := by
    unfold unifH
    have hz1 : 1 - unifZOf ζ ^ 2 ≠ 0 := by
      intro h; have := unifQ_sq_mul ζ; rw [h, mul_zero] at this; exact hζ this.symm
    have e : 4 * ζ / (1 - unifZOf ζ ^ 2) = (2 * unifQ ζ) ^ 2 := by
      have hq2 : unifQ ζ ^ 2 = ζ / (1 - unifZOf ζ ^ 2) := by
        rw [eq_div_iff hz1]; exact unifQ_sq_mul ζ
      rw [show (2 * unifQ ζ) ^ 2 = 4 * unifQ ζ ^ 2 by ring, hq2]; ring
    rw [e]; exact Real.rpow_nonneg (sq_nonneg _) _
  have h1 := unifH_sq hζ
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]
  rw [← h1, Real.sqrt_sq h0]

theorem abs_prod_sub_one_le (a : ℝ) {b c : ℝ} (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |(1 + a) * (1 + b) * (1 + c) - 1| ≤ 4 * (|a| + |b| + |c|) := by
  have e : (1 + a) * (1 + b) * (1 + c) - 1 = a + b + c + a * b + a * c + b * c + a * b * c := by
    ring
  rw [e]
  have h1 : |a * b| ≤ |a| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hb
  have h2 : |a * c| ≤ |a| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hc
  have h3 : |b * c| ≤ |b| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hc
  have h4 : |a * b * c| ≤ |a| := by
    rw [abs_mul, abs_mul]
    calc |a| * |b| * |c| ≤ |a| * 1 * 1 := by gcongr
      _ = |a| := by ring
  have s1 := abs_add_le (a + b + c + a * b + a * c + b * c) (a * b * c)
  have s2 := abs_add_le (a + b + c + a * b + a * c) (b * c)
  have s3 := abs_add_le (a + b + c + a * b) (a * c)
  have s4 := abs_add_le (a + b + c) (a * b)
  have s5 := abs_add_le (a + b) c
  have s6 := abs_add_le a b
  have ha0 := abs_nonneg a
  have hb0 := abs_nonneg b
  have hc0 := abs_nonneg c
  linarith only [s1, s2, s3, s4, s5, s6, h1, h2, h3, h4, ha0, hb0, hc0]

set_option maxHeartbeats 4000000 in
/-- **DLMF 10.21.42**: `J′_ν(j_{ν,m}) = −(2/ν^{2/3}) Ai′(a_m)/(z(ζ)h(ζ)) (1 + O(ν⁻²))`,
`ζ = ν^{−2/3}a_m`, uniformly for `m = 1, 2, …`. -/
theorem dlmf_10_21_42 : ∃ C ν₀ : ℝ, ∀ ν ≥ ν₀, ∀ m : ℕ, 1 ≤ m →
    ‖deriv (besselJ ν) (besselJZero ν m) -
        ((-(2 / ν ^ (2 / 3 : ℝ)) * Airy.AiD (airyZeroA m) /
          (unifZOf (ν ^ (-(2 / 3) : ℝ) * airyZeroA m) *
            unifH (ν ^ (-(2 / 3) : ℝ) * airyZeroA m)) : ℝ) : ℂ)‖ ≤
      C / ν ^ 2 * |-(2 / ν ^ (2 / 3 : ℝ)) * Airy.AiD (airyZeroA m) /
          (unifZOf (ν ^ (-(2 / 3) : ℝ) * airyZeroA m) *
            unifH (ν ^ (-(2 / 3) : ℝ) * airyZeroA m))| := by
  obtain ⟨C, ν₃, K, hC0, hν₃, hK, hdata⟩ := unif_J_zeros_data
  obtain ⟨cB0, hB0⟩ := unifBc_decay 0
  set b := |cB0|
  set R := K + b
  have hR : 0 ≤ R := by positivity
  obtain ⟨K₄, hK₄0, hK₄⟩ := UnifJData.deriv_at_zero C R hR
  obtain ⟨L, hL0, hL⟩ := log_zq_lip
  set Q := C + π * K₄ + 2 * L * R
  have hQ : 0 ≤ Q := by positivity
  refine ⟨4 * Q, max ν₃ (Q + 1), fun ν hν m hm => ?_⟩
  have hν3 : ν₃ ≤ ν := (le_max_left _ _).trans hν
  have hνQ : Q + 1 ≤ ν := (le_max_right _ _).trans hν
  have hν1 : 1 ≤ ν := hν₃.trans hν3
  have hν0 : 0 < ν := by linarith
  have hν2 : Q ≤ ν ^ 2 := by nlinarith
  obtain ⟨W, W', δ, hδ, hrel, hD, hz⟩ := hdata ν hν3
  obtain ⟨ζs, hj, hwin, hW0, hloc⟩ := hz m hm
  set w := ν ^ (1 / 3 : ℝ) with hwdef
  have hw : 1 ≤ w := one_le_rpow_third hν1
  have hw0 : 0 < w := by linarith
  have hw3 : w ^ 3 = ν := rpow_third_pow_three hν0.le
  have hw2pos : 0 < w ^ 2 := by positivity
  set a := airyZeroA m
  have ha1 : a < -1 := (win_sub hm (airyZeroA_mem_win hm)).1
  set ζm := a / w ^ 2 with hζmdef
  have hζme : ν ^ (-(2 / 3) : ℝ) * a = ζm := by
    rw [rpow_neg_two_thirds_eq hν0]; simp only [ζm]; ring
  have hν23 : ν ^ (2 / 3 : ℝ) = w ^ 2 := rpow_two_thirds_eq hν0.le
  rw [hζme, hν23]
  have hζm0 : ζm < 0 := div_neg_of_neg_of_pos (by linarith) hw2pos
  set sk := √(1 - ζm)
  have hsk : 1 ≤ sk := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 - ζm by linarith); rwa [Real.sqrt_one] at this
  set x := w ^ 2 * ζs with hxdef
  -- (A) `|x* − a|·w⁴s ≤ R`
  have hxa : |x - a| * (w ^ 4 * sk) ≤ R := by
    have hB := hB0 ζm hζm0.le
    have h1 : |x - (a - unifBc 0 ζm / w ^ 4)| * (w ^ 4 * sk) ≤ K := by
      have h2 : |x - (a - unifBc 0 ζm / w ^ 4)| * (w ^ 4 * sk) ≤
          |x - (a - unifBc 0 ζm / w ^ 4)| * (w ^ 10 * sk) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hw (by norm_num)) (by linarith)) (abs_nonneg _)
      exact h2.trans hloc
    have h3 : |unifBc 0 ζm / w ^ 4| * (w ^ 4 * sk) ≤ b := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < w ^ 4)]
      calc |unifBc 0 ζm| / w ^ 4 * (w ^ 4 * sk) = |unifBc 0 ζm| * sk := by field_simp
        _ ≤ b := hB.trans (le_abs_self _)
    have h4 : |x - a| ≤ |x - (a - unifBc 0 ζm / w ^ 4)| + |unifBc 0 ζm / w ^ 4| := by
      have := abs_add_le (x - (a - unifBc 0 ζm / w ^ 4)) (-(unifBc 0 ζm / w ^ 4))
      rw [abs_neg] at this
      calc |x - a| = |x - (a - unifBc 0 ζm / w ^ 4) + -(unifBc 0 ζm / w ^ 4)| := by ring_nf
        _ ≤ _ := this
    calc |x - a| * (w ^ 4 * sk) ≤ (|x - (a - unifBc 0 ζm / w ^ 4)| + |unifBc 0 ζm / w ^ 4|) *
          (w ^ 4 * sk) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ ≤ K + b := by rw [add_mul]; exact add_le_add h1 h3
  -- (B) `W′` at the zero
  have hW'b := hK₄ ν hν1 W W' hD m hm ζs hwin hxa
  have hAM := airyAiD_mul_airyM_zero hm
  have hMa := airyM_pos a
  have hAD0 : Airy.AiD a ≠ 0 := by
    intro h; rw [h, abs_zero, zero_mul] at hAM; exact absurd hAM (by positivity)
  set e1 := W' ζs / (w ^ 2 * Airy.AiD a) - 1
  have he1 : |e1| ≤ π * K₄ / ν ^ 2 := by
    have e : e1 = (W' ζs - w ^ 2 * Airy.AiD a) / (w ^ 2 * Airy.AiD a) := by
      simp only [e1]; field_simp
    rw [e, abs_div, abs_mul, abs_of_pos hw2pos]
    have hA : |Airy.AiD a| = 1 / (π * airyM a) := by
      rw [eq_div_iff (by positivity)]
      calc |Airy.AiD a| * (π * airyM a) = π * (|Airy.AiD a| * airyM a) := by ring
        _ = π * (1 / π) := by rw [hAM]
        _ = 1 := by field_simp
    rw [hA, div_le_iff₀ (by positivity)]
    have : w ^ 6 = ν ^ 2 := by rw [← hw3]; ring
    calc |W' ζs - w ^ 2 * Airy.AiD a| = |W' ζs - w ^ 2 * Airy.AiD a| * airyM a / airyM a := by
          field_simp
      _ ≤ K₄ / w ^ 4 / airyM a := div_le_div_of_nonneg_right hW'b hMa.le
      _ = π * K₄ / ν ^ 2 * (w ^ 2 * (1 / (π * airyM a))) := by
          rw [← this]; field_simp
  -- (C) `J′(j)` from `W′`
  have hJs0 : besselJs ν (unifZOf ζs) = 0 := by
    have h1 := hrel ζs
    rw [hW0, mul_zero, besselWJ_eq_mul] at h1
    have hq : 0 < unifQ ζs ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (unifQ_pos _) _
    exact (mul_eq_zero.1 h1).resolve_left hq.ne'
  have hWd : besselWJd ν ζs = √2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δ) * W' ζs := by
    have h1 := (besselWJ_ode hν0 ζs).1
    have h2 : HasDerivAt (besselWJ ν) (√2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δ) * W' ζs) ζs := by
      have := (hD.hasDeriv ζs).const_mul (√2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δ))
      exact this.congr_of_eventuallyEq (Eventually.of_forall fun t => hrel t)
    exact h1.unique h2
  rw [besselWJd_of_zero hν0 hJs0, ← hj] at hWd
  set zs := unifZOf ζs
  set qs := unifQ ζs
  have hzs := unifZOf_pos ζs
  have hqs := unifQ_pos ζs
  have hqh : 0 < qs ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hqs _
  set j := besselJZero ν m
  have hjpos : 0 < j := by rw [hj]; positivity
  have hJ' : besselJrD ν j = -(√2 * (1 + δ) * W' ζs) / (w ^ 4 * (zs * qs ^ (1 / 2 : ℝ))) := by
    have hν13 : ν ^ (-(1 / 3 : ℝ)) = 1 / w := by rw [Real.rpow_neg hν0.le, ← hwdef, one_div]
    rw [hν13] at hWd
    have key : qs ^ (1 / 2 : ℝ) * zs * ν * besselJrD ν j = -(√2 * (1 / w) * (1 + δ) * W' ζs) := by
      linarith [hWd]
    rw [eq_div_iff (by positivity)]
    have : w ^ 4 = ν * w := by rw [← hw3]; ring
    rw [this]
    calc besselJrD ν j * (ν * w * (zs * qs ^ (1 / 2 : ℝ))) =
        w * (qs ^ (1 / 2 : ℝ) * zs * ν * besselJrD ν j) := by ring
      _ = w * (-(√2 * (1 / w) * (1 + δ) * W' ζs)) := by rw [key]
      _ = -(√2 * (1 + δ) * W' ζs) := by field_simp
  -- (D) the target
  set zm := unifZOf ζm
  set qm := unifQ ζm
  have hzm := unifZOf_pos ζm
  have hqm := unifQ_pos ζm
  have hqmh : 0 < qm ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hqm _
  rw [unifH_eq hζm0.ne]
  set P := -(2 / w ^ 2) * Airy.AiD a / (zm * (√2 * qm ^ (1 / 2 : ℝ)))
  have hP : P = -(√2 * Airy.AiD a) / (w ^ 2 * (zm * qm ^ (1 / 2 : ℝ))) := by
    have key : (2 : ℝ) / √2 = √2 := by
      rw [div_eq_iff (by positivity)]; exact (Real.mul_self_sqrt (by norm_num)).symm
    have h1 : P = -(2 / √2) * Airy.AiD a / (w ^ 2 * (zm * qm ^ (1 / 2 : ℝ))) := by
      simp only [P]; field_simp
    rw [h1, key]; ring
  -- (E) the factor `r = f(ζ_m)/f(ζ*)`
  set r := (zm * qm ^ (1 / 2 : ℝ)) / (zs * qs ^ (1 / 2 : ℝ))
  have hr : |r - 1| ≤ 2 * L * R / ν ^ 2 := by
    have hζs0 : ζs ≤ 0 := by
      have : ζs = x / w ^ 2 := by simp only [x]; field_simp
      rw [this]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [(win_sub hm hwin).1]) hw2pos.le
    have hlog := hL ζs ζm hζs0 hζm0.le
    have hΔ : |ζm - ζs| ≤ R / ν ^ 2 := by
      have e : ζm - ζs = -(x - a) / w ^ 2 := by simp only [x, ζm]; field_simp; ring
      rw [e, abs_div, abs_neg, abs_of_pos hw2pos, div_le_div_iff₀ hw2pos (by positivity)]
      have : ν ^ 2 = w ^ 6 := by rw [← hw3]; ring
      rw [this]
      have h2 : |x - a| * w ^ 4 ≤ |x - a| * (w ^ 4 * sk) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hsk) (abs_nonneg _)
      calc |x - a| * w ^ 6 = |x - a| * w ^ 4 * w ^ 2 := by ring
        _ ≤ R * w ^ 2 := mul_le_mul_of_nonneg_right (h2.trans hxa) hw2pos.le
    have hlr : Real.log r = Real.log (zm * qm ^ (1 / 2 : ℝ)) - Real.log (zs * qs ^ (1 / 2 : ℝ)) :=
      Real.log_div (by positivity) (by positivity)
    have hr0 : 0 < r := by positivity
    have hlb : |Real.log r| ≤ L * (R / ν ^ 2) := by
      rw [hlr]; exact hlog.trans (mul_le_mul_of_nonneg_left hΔ hL0)
    have hLR1 : L * (R / ν ^ 2) ≤ 1 := by
      rw [mul_div_assoc', div_le_one (by positivity)]
      have h1 := mul_nonneg hL0 hR
      have h2 := mul_nonneg Real.pi_pos.le hK₄0
      simp only [Q] at hν2
      linarith only [hν2, h1, h2, hC0]
    have := Real.abs_exp_sub_one_le (hlb.trans hLR1)
    rw [Real.exp_log hr0] at this
    calc |r - 1| ≤ 2 * |Real.log r| := this
      _ ≤ 2 * (L * (R / ν ^ 2)) := by linarith
      _ = 2 * L * R / ν ^ 2 := by ring
  -- combine
  have hfm : zm * qm ^ (1 / 2 : ℝ) ≠ 0 := (mul_pos hzm hqmh).ne'
  have hfs : zs * qs ^ (1 / 2 : ℝ) ≠ 0 := (mul_pos hzs hqh).ne'
  have hzm0 : zm ≠ 0 := hzm.ne'
  have hzs0 : zs ≠ 0 := hzs.ne'
  have hqm0 : qm ^ (1 / 2 : ℝ) ≠ 0 := hqmh.ne'
  have hqs0 : qs ^ (1 / 2 : ℝ) ≠ 0 := hqh.ne'
  have hdec : besselJrD ν j = P * ((1 + δ) * (1 + e1) * r) := by
    rw [hJ', hP]
    simp only [e1, r]
    field_simp
    ring
  have hJc : deriv (besselJ ν) (j : ℂ) = ((besselJrD ν j : ℝ) : ℂ) :=
    Complex.ext (by simp [besselJrD]) (by simp [deriv_besselJ_ofReal_im ν hjpos])
  rw [hJc, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hdec,
    show P * ((1 + δ) * (1 + e1) * r) - P = P * ((1 + δ) * (1 + e1) * (1 + (r - 1)) - 1) by ring,
    abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hδ' : |δ| ≤ C / ν ^ 2 := by
    refine hδ.trans (div_le_div_of_nonneg_left hC0 (by positivity) ?_)
    calc ν ^ 2 ≤ ν ^ 5 := pow_le_pow_right₀ hν1 (by norm_num)
      _ = ν ^ (2 * 3 - 1) := by norm_num
  have hQ1 : ∀ t : ℝ, 0 ≤ t → t ≤ Q → t / ν ^ 2 ≤ 1 := fun t ht htQ =>
    (div_le_one (by positivity)).2 (htQ.trans hν2)
  have hn1 := mul_nonneg hL0 hR
  have hn2 := mul_nonneg Real.pi_pos.le hK₄0
  have h1 : |δ| ≤ 1 := hδ'.trans (hQ1 C hC0 (by simp only [Q]; linarith only [hn1, hn2]))
  have h2 : |e1| ≤ 1 := he1.trans (hQ1 _ (by positivity) (by simp only [Q]; linarith only [hn1, hC0]))
  have h3 : |r - 1| ≤ 1 := hr.trans (hQ1 _ (by positivity) (by
    simp only [Q]; linarith only [hn1, hn2, hC0]))
  calc |(1 + δ) * (1 + e1) * (1 + (r - 1)) - 1| ≤ 4 * (|δ| + |e1| + |r - 1|) :=
        abs_prod_sub_one_le δ h2 h3
    _ ≤ 4 * (C / ν ^ 2 + π * K₄ / ν ^ 2 + 2 * L * R / ν ^ 2) := by gcongr
    _ = 4 * Q / ν ^ 2 := by simp only [Q]; ring

end Azurite.DLMF
