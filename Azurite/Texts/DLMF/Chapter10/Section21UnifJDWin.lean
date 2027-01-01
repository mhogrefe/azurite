/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21UnifDWindow
public import Azurite.Texts.DLMF.Chapter10.Section21UnifJWin

@[expose] public section

/-!
# The zeros of `W′ + χW` in the windows around `a′_k` (§10.21(viii))

`J′_ν(νz(ζ)) = 0` iff `U = W′ + χW = 0`, `χ = q′/(2q)`. With the data of 10.20.4:
`|U − ν^{2/3}Ai′(x)S_A| ≤ K(M(x)√(1 − ζ) + N(x)/ν^{4/3})` (`UnifJData.approx_U`), so `U ≠ 0` off
the windows `|ϕ(x) − jπ| ≤ ϑ′`, `U` changes sign across each window, and `W ≠ 0` in the windows
(`UnifJData.zerosD`). At a zero in the `j`-th window, `|x − a′| ≤ K s/(ν^{2/3}(1 − a′))`
(`UnifJData.locateD_crude`), then `x = a′ − C₀(ζ′)/(a′ν^{2/3}) + O(ν^{−4/3}/s)`
(`UnifJData.locateD`) and `W(ζ*) = Ai(a′)(1 + O(ν^{−4/3}))` (`UnifJData.valueD`); here
`ζ′ = a′/ν^{2/3}`, `s = √(1 − ζ′)`.
-/

open Set Filter Topology
open scoped Real

namespace Azurite.DLMF

theorem airyAiD_airyZeroAD (j : ℕ) : Airy.AiD (airyZeroAD (j + 1)) = 0 :=
  (airyAiD_eq_zero_iff _).2 ⟨j + 1, by omega, rfl⟩

/-- `|Ai(a′_k)|N(a′_k) = 1/π`. -/
theorem airyAi_mul_airyN_zeroD (j : ℕ) :
    |Airy.Ai (airyZeroAD (j + 1))| * airyN (airyZeroAD (j + 1)) = 1 / π := by
  set a := airyZeroAD (j + 1)
  have h0 := airyAiD_airyZeroAD j
  have hW := airy_wronskian_real a
  rw [h0, zero_mul, sub_zero] at hW
  have hN : airyN a = |Airy.BiD a| := by
    rw [dlmf_9_8_7, h0, sq, zero_mul, zero_add, Real.sqrt_sq_eq_abs]
  rw [hN, ← abs_mul, hW, abs_of_pos (by positivity)]

theorem one_le_pi_mul_airyM_airyN (x : ℝ) : 1 ≤ π * airyM x * airyN x := by
  have h := sin_airyTheta_sub_airyPhi x
  have h1 := Real.sin_le_one (airyTheta x - airyPhi x)
  rw [h] at h1
  have : 0 < π * airyM x * airyN x := by have := airyM_pos x; have := airyN_pos x; positivity
  rwa [div_le_one this] at h1

/-- `M(x)√(1 − x) ≤ K N(x)` on `x ≤ 0`. -/
theorem airyM_sqrt_le_airyN : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ≤ 0, airyM x * √(1 - x) ≤ K * airyN x := by
  obtain ⟨CM, hCM⟩ := airyM_sq_scale_upper
  refine ⟨π * |CM|, by positivity, fun x hx => ?_⟩
  have h1 := one_le_pi_mul_airyM_airyN x
  have hM := airyM_pos x
  have hN := airyN_pos x
  calc airyM x * √(1 - x) ≤ airyM x * √(1 - x) * (π * airyM x * airyN x) :=
        le_mul_of_one_le_right (by positivity) h1
    _ = π * (airyM x ^ 2 * √(1 - x)) * airyN x := by ring
    _ ≤ π * |CM| * airyN x := by
        gcongr; exact (hCM x hx).trans (le_abs_self _)

theorem near_half {a t : ℝ} (ha : a ≤ 0) (ht : |t - a| ≤ 1 / 2) :
    (1 - a) / 2 ≤ 1 - t ∧ 1 - t ≤ 2 * (1 - a) := by
  have := abs_le.1 ht
  constructor <;> linarith

theorem airyM_sq_near' : ∃ K : ℝ, 0 ≤ K ∧ ∀ a t : ℝ, a ≤ 0 → t ≤ 0 → |t - a| ≤ 1 / 2 →
    airyM t ^ 2 * √(1 - a) ≤ K := by
  obtain ⟨CM, hCM⟩ := airyM_sq_scale_upper
  refine ⟨√2 * |CM|, by positivity, fun a t ha ht hta => ?_⟩
  obtain ⟨h1, -⟩ := near_half ha hta
  have hs : √(1 - a) ≤ √2 * √(1 - t) := by
    rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
  calc airyM t ^ 2 * √(1 - a) ≤ airyM t ^ 2 * (√2 * √(1 - t)) :=
        mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = √2 * (airyM t ^ 2 * √(1 - t)) := by ring
    _ ≤ √2 * |CM| := mul_le_mul_of_nonneg_left ((hCM t ht).trans (le_abs_self _))
        (Real.sqrt_nonneg _)

theorem airyN_sq_near' : ∃ K : ℝ, 0 ≤ K ∧ ∀ a t : ℝ, a ≤ 0 → t ≤ 0 → |t - a| ≤ 1 / 2 →
    airyN t ^ 2 ≤ K * √(1 - a) := by
  obtain ⟨CN, hCN⟩ := airyN_sq_scale_upper
  refine ⟨√2 * |CN|, by positivity, fun a t ha ht hta => ?_⟩
  obtain ⟨-, h2⟩ := near_half ha hta
  have hs : √(1 - t) ≤ √2 * √(1 - a) := by
    rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
  calc airyN t ^ 2 ≤ CN * √(1 - t) := hCN t ht
    _ ≤ |CN| * √(1 - t) := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)
    _ ≤ |CN| * (√2 * √(1 - a)) := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    _ = √2 * |CN| * √(1 - a) := by ring

/-- Second-order steps for `Ai′` near a zero `a` of `Ai′`. -/
theorem airyD_second_order {a y Y Mb Nb : ℝ} (ha : Airy.AiD a = 0)
    (hY : ∀ t ∈ uIcc a y, |t| ≤ Y) (hM : ∀ t ∈ uIcc a y, airyM t ≤ Mb)
    (hN : ∀ t ∈ uIcc a y, airyN t ≤ Nb) :
    |Airy.AiD y| ≤ |y - a| * (Y * Mb) ∧ |Airy.Ai y - Airy.Ai a| ≤ |y - a| ^ 2 * (Y * Mb) ∧
      |Airy.AiD y - a * Airy.Ai a * (y - a)| ≤ |y - a| ^ 2 * (Mb + Y * Nb) := by
  have hY0 : 0 ≤ Y := (abs_nonneg _).trans (hY a left_mem_uIcc)
  have hMb0 : 0 ≤ Mb := (airyM_pos a).le.trans (hM a left_mem_uIcc)
  have hNb0 : 0 ≤ Nb := (airyN_pos a).le.trans (hN a left_mem_uIcc)
  have hdist : ∀ t ∈ uIcc a y, |t - a| ≤ |y - a| := fun t ht => abs_sub_left_of_mem_uIcc ht
  have hD1 : ∀ t ∈ uIcc a y, |Airy.AiD t| ≤ |t - a| * (Y * Mb) := by
    intro t ht
    have hsub : uIcc a t ⊆ uIcc a y := uIcc_subset_uIcc left_mem_uIcc ht
    have := (convex_uIcc a t).norm_image_sub_le_of_norm_hasDerivWithin_le (f := Airy.AiD)
      (f' := fun s => s * Airy.Ai s) (C := Y * Mb)
      (fun s _ => (Airy.hasDerivAt_AiD s).hasDerivWithinAt)
      (fun s hs => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hY s (hsub hs)) ((airyM_envelope s).1.trans (hM s (hsub hs)))
          (abs_nonneg _) hY0)
      left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ha, sub_zero] at this
    linarith
  refine ⟨hD1 y right_mem_uIcc, ?_, ?_⟩
  · have := (convex_uIcc a y).norm_image_sub_le_of_norm_hasDerivWithin_le (f := Airy.Ai)
      (f' := Airy.AiD) (C := |y - a| * (Y * Mb))
      (fun s _ => (Airy.hasDerivAt_Ai s).hasDerivWithinAt)
      (fun s hs => (Real.norm_eq_abs _).trans_le ((hD1 s hs).trans
        (mul_le_mul_of_nonneg_right (hdist s hs) (by positivity))))
      left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    calc _ ≤ _ := this
      _ = |y - a| ^ 2 * (Y * Mb) := by ring
  · -- `|tAi(t) − aAi(a)| ≤ |t − a|(Mb + Y Nb)`
    have hP : ∀ t ∈ uIcc a y, |t * Airy.Ai t - a * Airy.Ai a| ≤ |t - a| * (Mb + Y * Nb) := by
      intro t ht
      have hsub : uIcc a t ⊆ uIcc a y := uIcc_subset_uIcc left_mem_uIcc ht
      have := (convex_uIcc a t).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s => s * Airy.Ai s) (f' := fun s => Airy.Ai s + s * Airy.AiD s)
        (C := Mb + Y * Nb)
        (fun s _ => by
          have h := (hasDerivAt_id s).mul (Airy.hasDerivAt_Ai s)
          exact (h.congr_deriv (by simp)).hasDerivWithinAt)
        (fun s hs => by
          rw [Real.norm_eq_abs]
          calc |Airy.Ai s + s * Airy.AiD s| ≤ |Airy.Ai s| + |s| * |Airy.AiD s| := by
                rw [← abs_mul]; exact abs_add_le _ _
            _ ≤ Mb + Y * Nb := add_le_add ((airyM_envelope s).1.trans (hM s (hsub hs)))
                (mul_le_mul (hY s (hsub hs)) ((airyN_envelope s).1.trans (hN s (hsub hs)))
                  (abs_nonneg _) hY0))
        left_mem_uIcc right_mem_uIcc
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
      linarith
    have := (convex_uIcc a y).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => Airy.AiD t - a * Airy.Ai a * (t - a))
      (f' := fun t => t * Airy.Ai t - a * Airy.Ai a) (C := |y - a| * (Mb + Y * Nb))
      (fun s _ => by
        have h := (Airy.hasDerivAt_AiD s).fun_sub
          (((hasDerivAt_id s).sub_const a).const_mul (a * Airy.Ai a))
        exact (h.congr_deriv (by simp)).hasDerivWithinAt)
      (fun s hs => (Real.norm_eq_abs _).trans_le ((hP s hs).trans
        (mul_le_mul_of_nonneg_right (hdist s hs) (by positivity))))
      left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ha] at this
    simp only [sub_self, mul_zero, sub_zero] at this
    calc _ ≤ _ := this
      _ = |y - a| ^ 2 * (Mb + Y * Nb) := by ring

/-! ### `U = W′ + χW` -/

/-- `w⁴|ζ||S_B| ≤ c√(1 − ζ)`. -/
theorem sumB_zeta_bound {cB ν ζ : ℝ} (hν : 0 < ν) (hζ : ζ ≤ 0)
    (hSB : |sumB unifBc ν 3 ζ| * √(1 - ζ) ≤ cB / ν ^ (4 / 3 : ℝ)) :
    ν ^ (4 / 3 : ℝ) * |ζ| * |sumB unifBc ν 3 ζ| ≤ cB * √(1 - ζ) := by
  set SB := sumB unifBc ν 3 ζ
  have hp : 0 < ν ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hν _
  have hζ1 : |ζ| ≤ 1 - ζ := by rw [abs_of_nonpos hζ]; linarith
  calc ν ^ (4 / 3 : ℝ) * |ζ| * |SB| ≤ ν ^ (4 / 3 : ℝ) * (1 - ζ) * |SB| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hζ1 hp.le) (abs_nonneg _)
    _ = ν ^ (4 / 3 : ℝ) * √(1 - ζ) * (|SB| * √(1 - ζ)) := by
        rw [show ν ^ (4 / 3 : ℝ) * (1 - ζ) * |SB| =
          ν ^ (4 / 3 : ℝ) * (√(1 - ζ) * √(1 - ζ)) * |SB| by
          rw [Real.mul_self_sqrt (by linarith)]]
        ring
    _ ≤ ν ^ (4 / 3 : ℝ) * √(1 - ζ) * (cB / ν ^ (4 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hSB (by positivity)
    _ = cB * √(1 - ζ) := by field_simp

set_option maxHeartbeats 2000000 in
/-- **`U ≈ w²Ai′(x)S_A`**: `|W′ + χW − w²Ai′(x)S_A| ≤ (K + L|C|)(M(x)√(1 − ζ) + N(x)/w⁴)`. -/
theorem UnifJData.approx_U : ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ ∀ ν C : ℝ, 1 ≤ ν →
    ∀ W W' : ℝ → ℝ, UnifJData ν C W W' → ∀ ζ ≤ 0,
      |W' ζ + unifChi ζ * W ζ - (ν ^ (1 / 3 : ℝ)) ^ 2 *
          Airy.AiD ((ν ^ (1 / 3 : ℝ)) ^ 2 * ζ) * sumA unifAc ν 3 ζ| ≤
        (K + L * |C|) * (airyM ((ν ^ (1 / 3 : ℝ)) ^ 2 * ζ) * √(1 - ζ) +
          airyN ((ν ^ (1 / 3 : ℝ)) ^ 2 * ζ) / (ν ^ (1 / 3 : ℝ)) ^ 4) := by
  obtain ⟨cA, hcA0, hcA⟩ := sumA_sub_one
  obtain ⟨cB, hcB0, hcB⟩ := sumB_scale
  obtain ⟨cA', hcA'0, hcA'⟩ := sumA_deriv_bound
  obtain ⟨cB', hcB'0, hcB'⟩ := sumB_deriv_bound
  obtain ⟨Kχ, hKχ⟩ := unifChi_bound
  have hKχ0 : 0 ≤ Kχ := (abs_nonneg _).trans (hKχ 0)
  refine ⟨cA' + cB + Kχ * (1 + cA) + cB' + Kχ * cB, 2 + Kχ * √2, by positivity, by positivity,
    fun ν C hν W W' hD ζ hζ => ?_⟩
  have hν0 : 0 < ν := by linarith
  set w := ν ^ (1 / 3 : ℝ) with hwdef
  have hw : 1 ≤ w := one_le_rpow_third hν
  have hw3 : w ^ 3 = ν := rpow_third_pow_three hν0.le
  have hw2pos : 0 < w ^ 2 := by positivity
  have hν43 : ν ^ (4 / 3 : ℝ) = w ^ 4 := rpow_four_thirds_eq hν0.le
  have hν2w : ν ^ 2 = w ^ 6 := by rw [← hw3]; ring
  have hν5w : ν ^ (2 * 3 - 1) = w ^ 15 := by rw [← hw3]; ring
  set x := w ^ 2 * ζ with hxdef
  set M := airyM x
  set N := airyN x
  have hM := airyM_pos x
  have hN := airyN_pos x
  set s := √(1 - ζ)
  have hs : 1 ≤ s := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 - ζ by linarith); rwa [Real.sqrt_one] at this
  have h1 := hD.approxD ζ
  rw [rpow_two_thirds_eq hν0.le, hν43, hν5w] at h1
  have h0 := hD.approx ζ
  rw [rpow_two_thirds_eq hν0.le, hν5w] at h0
  set SA := sumA unifAc ν 3 ζ
  set SB := sumB unifBc ν 3 ζ
  set SA' := sumA (fun s => deriv (unifAc s)) ν 3 ζ
  set SB' := sumB (fun s => deriv (unifBc s)) ν 3 ζ
  set χ := unifChi ζ
  set E1 := W' ζ - (Airy.Ai x * (SA' + w ^ 4 * ζ * SB) + Airy.AiD x * (w ^ 2 * SA + SB'))
  set E0 := W ζ - (Airy.Ai x * SA + Airy.AiD x * SB)
  have hE1 : |E1| ≤ 2 * |C| * (N / w ^ 4) := by
    have hEnv := envAiD_le_two_airyN x
    have heBi : 0 < eBi x := lt_of_lt_of_le (eAi_pos x) (eAi_le_eBi x)
    have hE0 : 0 ≤ envAiD x := by
      unfold envAiD
      exact add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (div_nonneg (eAi_pos x).le heBi.le))
    calc |E1| ≤ |C| * w ^ 2 / w ^ 15 * (2 * N) :=
          h1.trans (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_abs_self _) hw2pos.le) (by positivity)) hEnv hE0 (by positivity))
      _ = 2 * |C| * (N / w ^ 13) := by field_simp
      _ ≤ 2 * |C| * (N / w ^ 4) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hN.le (by positivity)
            (pow_le_pow_right₀ hw (by norm_num))) (by positivity)
  have hE0b : |E0| ≤ √2 * |C| * M := by
    have he := eAi_le_sqrt_two_mul_airyM x
    calc |E0| ≤ C / w ^ 15 * eAi x := h0
      _ ≤ |C| / 1 * (√2 * M) := mul_le_mul (div_le_div₀ (abs_nonneg _) (le_abs_self _)
            one_pos (one_le_pow₀ hw)) he (eAi_pos x).le (by positivity)
      _ = √2 * |C| * M := by ring
  have hSA1 := hcA ν hν ζ
  have hSA : |SA| ≤ 1 + cA := by
    have : cA / ν ^ 2 ≤ cA := div_le_self hcA0 (one_le_pow₀ hν)
    have := abs_sub_abs_le_abs_sub SA 1
    rw [abs_one] at this; linarith
  have hSA' : |SA'| ≤ cA' := (hcA' ν hν ζ hζ).trans (div_le_self hcA'0 (one_le_pow₀ hν))
  have hSBs := hcB ν hν ζ hζ
  have hSB4 : |SB| ≤ cB / w ^ 4 := by
    rw [hν43] at hSBs
    exact (le_mul_of_one_le_right (abs_nonneg _) hs).trans hSBs
  have hSBζ : w ^ 4 * |ζ| * |SB| ≤ cB * s := by
    have := sumB_zeta_bound hν0 hζ hSBs; rwa [hν43] at this
  have hSB'4 : |SB'| ≤ cB' / w ^ 4 := by have := hcB' ν hν ζ hζ; rwa [hν43] at this
  have hχ : |χ| ≤ Kχ := hKχ ζ
  have hAi : |Airy.Ai x| ≤ M := (airyM_envelope x).1
  have hAiD : |Airy.AiD x| ≤ N := (airyN_envelope x).1
  -- the three pieces
  have hG : |SA' + w ^ 4 * ζ * SB + χ * SA| ≤ (cA' + cB + Kχ * (1 + cA)) * s := by
    have a1 := abs_add_le (SA' + w ^ 4 * ζ * SB) (χ * SA)
    have a2 := abs_add_le SA' (w ^ 4 * ζ * SB)
    have a3 : |w ^ 4 * ζ * SB| ≤ cB * s := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < w ^ 4)]; exact hSBζ
    have a4 : |χ * SA| ≤ Kχ * (1 + cA) := by
      rw [abs_mul]; exact mul_le_mul hχ hSA (abs_nonneg _) hKχ0
    have : (cA' + cB + Kχ * (1 + cA)) * s ≥ cA' + cB * s + Kχ * (1 + cA) := by
      nlinarith [mul_nonneg (by positivity : 0 ≤ cA' + Kχ * (1 + cA)) (by linarith : 0 ≤ s - 1)]
    linarith
  have hH : |SB' + χ * SB| ≤ (cB' + Kχ * cB) / w ^ 4 := by
    have a1 := abs_add_le SB' (χ * SB)
    have a2 : |χ * SB| ≤ Kχ * (cB / w ^ 4) := by
      rw [abs_mul]; exact mul_le_mul hχ hSB4 (abs_nonneg _) hKχ0
    have : (cB' + Kχ * cB) / w ^ 4 = cB' / w ^ 4 + Kχ * (cB / w ^ 4) := by ring
    linarith
  have e : W' ζ + χ * W ζ - w ^ 2 * Airy.AiD x * SA =
      E1 + Airy.Ai x * (SA' + w ^ 4 * ζ * SB + χ * SA) + Airy.AiD x * (SB' + χ * SB) +
        χ * E0 := by
    simp only [E1, E0]; ring
  rw [e]
  have b1 : |Airy.Ai x * (SA' + w ^ 4 * ζ * SB + χ * SA)| ≤ M * ((cA' + cB + Kχ * (1 + cA)) * s) := by
    rw [abs_mul]; exact mul_le_mul hAi hG (abs_nonneg _) hM.le
  have b2 : |Airy.AiD x * (SB' + χ * SB)| ≤ N * ((cB' + Kχ * cB) / w ^ 4) := by
    rw [abs_mul]; exact mul_le_mul hAiD hH (abs_nonneg _) hN.le
  have b3 : |χ * E0| ≤ Kχ * (√2 * |C| * M) := by
    rw [abs_mul]; exact mul_le_mul hχ hE0b (abs_nonneg _) hKχ0
  have hMs : M ≤ M * s := le_mul_of_one_le_right hM.le hs
  have c1 := abs_add_le (E1 + Airy.Ai x * (SA' + w ^ 4 * ζ * SB + χ * SA) +
    Airy.AiD x * (SB' + χ * SB)) (χ * E0)
  have c2 := abs_add_le (E1 + Airy.Ai x * (SA' + w ^ 4 * ζ * SB + χ * SA))
    (Airy.AiD x * (SB' + χ * SB))
  have c3 := abs_add_le E1 (Airy.Ai x * (SA' + w ^ 4 * ζ * SB + χ * SA))
  have hC0 := abs_nonneg C
  have hN4 : 0 ≤ N / w ^ 4 := by positivity
  have e2 : (cA' + cB + Kχ * (1 + cA) + cB' + Kχ * cB + (2 + Kχ * √2) * |C|) *
      (M * s + N / w ^ 4) = (cA' + cB + Kχ * (1 + cA)) * (M * s) +
        (cB' + Kχ * cB) * (N / w ^ 4) + 2 * |C| * (N / w ^ 4) + Kχ * √2 * |C| * (M * s) +
        ((cA' + cB + Kχ * (1 + cA)) * (N / w ^ 4) + (cB' + Kχ * cB) * (M * s) +
          2 * |C| * (M * s) + Kχ * √2 * |C| * (N / w ^ 4)) := by ring
  rw [e2]
  have p1 : 0 ≤ (cA' + cB + Kχ * (1 + cA)) * (N / w ^ 4) + (cB' + Kχ * cB) * (M * s) +
      2 * |C| * (M * s) + Kχ * √2 * |C| * (N / w ^ 4) := by positivity
  have q1 : M * ((cA' + cB + Kχ * (1 + cA)) * s) = (cA' + cB + Kχ * (1 + cA)) * (M * s) := by ring
  have q2 : N * ((cB' + Kχ * cB) / w ^ 4) = (cB' + Kχ * cB) * (N / w ^ 4) := by ring
  have q3 : Kχ * (√2 * |C| * M) ≤ Kχ * √2 * |C| * (M * s) := by
    have : Kχ * (√2 * |C| * M) = Kχ * √2 * |C| * M := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hMs (by positivity)
  linarith

set_option maxHeartbeats 2000000 in
/-- **The zeros of `U = W′ + χW`**: none off the windows, one at least in each, and `W ≠ 0` in the
windows. -/
theorem UnifJData.zerosD (C : ℝ) : ∃ ν₁ : ℝ, 1 ≤ ν₁ ∧ ∀ ν ≥ ν₁, ∀ W W' : ℝ → ℝ,
    UnifJData ν C W W' → Continuous W' →
      (∀ ζ ≤ 0, (∀ j : ℕ, windowPhi < |airyPhi ((ν ^ (1 / 3 : ℝ)) ^ 2 * ζ) - j * π|) →
        W' ζ + unifChi ζ * W ζ ≠ 0) ∧
      (∀ j : ℕ, ∃ ζ, (ν ^ (1 / 3 : ℝ)) ^ 2 * ζ ∈ Icc (winDL j) (winDR j) ∧
        W' ζ + unifChi ζ * W ζ = 0) ∧
      (∀ j : ℕ, ∀ ζ, (ν ^ (1 / 3 : ℝ)) ^ 2 * ζ ∈ Icc (winDL j) (winDR j) → W ζ ≠ 0) := by
  obtain ⟨K, L, hK0, hL0, hU⟩ := UnifJData.approx_U
  obtain ⟨K1, hK10, hK1⟩ := UnifJData.approx_Ai
  obtain ⟨cA, hcA0, hcA⟩ := sumA_sub_one
  obtain ⟨KMN, hKMN0, hKMN⟩ := airyM_sqrt_le_airyN
  obtain ⟨KP, hKP0, hKP⟩ := airyMN_le
  have hϑ := windowPhi_pos
  have hp := Real.pi_pos
  set E := (K + L * |C|) * (KMN + 1)
  have hE : 0 ≤ E := by positivity
  set E1 := K1 + √2 * |C|
  have hE1 : 0 ≤ E1 := by positivity
  set T := max 1 (π * E / windowPhi + 1)
  refine ⟨max (max (2 * cA + 1) (4 * π * E1 * KP + 1)) (T ^ 3), ?_, fun ν hν W W' hD hW'c => ?_⟩
  · exact le_max_of_le_left (le_max_of_le_left (by linarith))
  have hν1 : 2 * cA + 1 ≤ ν := (le_max_left _ _).trans ((le_max_left _ _).trans hν)
  have hν2 : 4 * π * E1 * KP + 1 ≤ ν := (le_max_right _ _).trans ((le_max_left _ _).trans hν)
  have hν3 : T ^ 3 ≤ ν := (le_max_right _ _).trans hν
  have hν : 1 ≤ ν := by linarith
  have hν0 : 0 < ν := by linarith
  set w := ν ^ (1 / 3 : ℝ) with hwdef
  have hw : 1 ≤ w := one_le_rpow_third hν
  have hw3 : w ^ 3 = ν := rpow_third_pow_three hν0.le
  have hwT : T ≤ w := by
    by_contra hc; push Not at hc
    have hT0 : 0 ≤ w := by linarith
    have := pow_lt_pow_left₀ hc hT0 (by norm_num : (3 : ℕ) ≠ 0)
    linarith
  have hw2pos : 0 < w ^ 2 := by positivity
  have hw2 : π * E / windowPhi < w ^ 2 := by
    have h1 : π * E / windowPhi + 1 ≤ w := (le_max_right _ _).trans hwT
    nlinarith
  have hw2' : E < w ^ 2 * windowPhi / π := by
    rw [div_lt_iff₀ hϑ] at hw2
    rw [lt_div_iff₀ hp]; linarith
  -- `S_A ≥ 1/2`
  have hSA : ∀ ζ, 1 / 2 ≤ sumA unifAc ν 3 ζ := by
    intro ζ
    have h := hcA ν hν ζ
    have : cA / ν ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith [(abs_le.1 (h.trans this)).1]
  -- the coarse form of `approx_U`
  have hUc : ∀ ζ ≤ 0, |W' ζ + unifChi ζ * W ζ - w ^ 2 * Airy.AiD (w ^ 2 * ζ) *
      sumA unifAc ν 3 ζ| ≤ E * airyN (w ^ 2 * ζ) := by
    intro ζ hζ
    have h1 := hU ν C hν W W' hD ζ hζ
    have hx : w ^ 2 * ζ ≤ 0 := by nlinarith
    have h2 : airyM (w ^ 2 * ζ) * √(1 - ζ) ≤ KMN * airyN (w ^ 2 * ζ) :=
      (mul_le_mul_of_nonneg_left (sqrt_one_sub_le_sq_mul hw hζ) (airyM_pos _).le).trans
        (hKMN _ hx)
    have h3 : airyN (w ^ 2 * ζ) / w ^ 4 ≤ airyN (w ^ 2 * ζ) :=
      div_le_self (airyN_pos _).le (one_le_pow₀ hw)
    calc _ ≤ _ := h1
      _ ≤ (K + L * |C|) * (KMN * airyN (w ^ 2 * ζ) + airyN (w ^ 2 * ζ)) := by gcongr
      _ = E * airyN (w ^ 2 * ζ) := by ring
  have hsin : 2 / π * windowPhi ≤ Real.sin windowPhi :=
    Real.mul_le_sin hϑ.le (by linarith [windowPhi_le_pi_twelve])
  -- a lower bound `σU > 0` where `σAi′(x) = N(x) sin ϑ′`
  have hpos : ∀ ζ ≤ 0, ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      σ * Airy.AiD (w ^ 2 * ζ) ≥ airyN (w ^ 2 * ζ) * (2 / π * windowPhi) →
      0 < σ * (W' ζ + unifChi ζ * W ζ) := by
    intro ζ hζ σ hσ hs
    set N := airyN (w ^ 2 * ζ)
    have hN := airyN_pos (w ^ 2 * ζ)
    have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    have h1 := hUc ζ hζ
    have h2 : σ * (w ^ 2 * Airy.AiD (w ^ 2 * ζ) * sumA unifAc ν 3 ζ) ≥
        w ^ 2 * (N * (2 / π * windowPhi)) * (1 / 2) := by
      rw [show σ * (w ^ 2 * Airy.AiD (w ^ 2 * ζ) * sumA unifAc ν 3 ζ) =
        w ^ 2 * (σ * Airy.AiD (w ^ 2 * ζ)) * sumA unifAc ν 3 ζ by ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hs hw2pos.le) (hSA ζ) (by norm_num)
        (mul_nonneg hw2pos.le (le_trans (mul_pos hN (by positivity)).le hs))
    have h3 : |σ * (W' ζ + unifChi ζ * W ζ - w ^ 2 * Airy.AiD (w ^ 2 * ζ) *
        sumA unifAc ν 3 ζ)| ≤ E * N := by rw [abs_mul, hσ1, one_mul]; exact h1
    have h4 : E * N < w ^ 2 * (N * (2 / π * windowPhi)) * (1 / 2) := by
      have : w ^ 2 * (N * (2 / π * windowPhi)) * (1 / 2) = w ^ 2 * windowPhi / π * N := by
        field_simp
      rw [this]; exact mul_lt_mul_of_pos_right hw2' hN
    have e : σ * (W' ζ + unifChi ζ * W ζ) =
        σ * (w ^ 2 * Airy.AiD (w ^ 2 * ζ) * sumA unifAc ν 3 ζ) +
        σ * (W' ζ + unifChi ζ * W ζ - w ^ 2 * Airy.AiD (w ^ 2 * ζ) * sumA unifAc ν 3 ζ) := by
      ring
    rw [e]; linarith [(abs_le.1 h3).1]
  refine ⟨fun ζ hζ hoff => ?_, fun j => ?_, fun j ζ hζw => ?_⟩
  · -- off the windows
    have hx : w ^ 2 * ζ ≤ 0 := by nlinarith
    have h2 := off_windowD_airyAiD hoff
    rcases le_or_gt 0 (Airy.AiD (w ^ 2 * ζ)) with h | h
    · have := hpos ζ hζ 1 (Or.inl rfl) (by rw [abs_of_nonneg h] at h2; linarith)
      intro h0; rw [h0, mul_zero] at this; exact lt_irrefl _ this
    · have := hpos ζ hζ (-1) (Or.inr rfl) (by rw [abs_of_neg h] at h2; linarith)
      intro h0; rw [h0, mul_zero] at this; exact lt_irrefl _ this
  · -- the `j`-th window: a sign change
    obtain ⟨hL0, -⟩ := winDL_spec j
    obtain ⟨hR0, -⟩ := winDR_spec j
    set l := winDL j
    set r := winDR j
    have hlr : l ≤ r := (airyZeroAD_mem_winD j).1.trans (airyZeroAD_mem_winD j).2
    have hWc : Continuous W := continuous_iff_continuousAt.2 fun t => (hD.hasDeriv t).continuousAt
    set g : ℝ → ℝ := fun x => W' (x / w ^ 2) + unifChi (x / w ^ 2) * W (x / w ^ 2)
    have hgc : Continuous g := by
      have hd : Continuous fun x : ℝ => x / w ^ 2 := continuous_id.div_const _
      exact (hW'c.comp hd).add ((contDiff_unifChi.continuous.comp hd).mul (hWc.comp hd))
    have hσj : ((-1 : ℝ) ^ j = 1 ∨ (-1 : ℝ) ^ j = -1) := by
      rcases neg_one_pow_eq_or ℝ j with h | h <;> simp [h]
    have hσ2 : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → σ * σ = 1 := by
      intro σ hσ; rcases hσ with rfl | rfl <;> norm_num
    have hend : ∀ x : ℝ, x ≤ 0 → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
        Real.sin (airyPhi x) = σ * Real.sin windowPhi → 0 < σ * g x := by
      intro x hx σ hσ hs
      have hζ : x / w ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx hw2pos.le
      have hxe : w ^ 2 * (x / w ^ 2) = x := by field_simp
      refine hpos (x / w ^ 2) hζ σ hσ ?_
      rw [hxe, dlmf_9_8_5, hs]
      have hN := airyN_pos x
      calc σ * (airyN x * (σ * Real.sin windowPhi)) = (σ * σ) * (airyN x * Real.sin windowPhi) := by
            ring
        _ ≥ airyN x * (2 / π * windowPhi) := by
            rw [hσ2 σ hσ, one_mul]; exact mul_le_mul_of_nonneg_left hsin hN.le
    have hgl : 0 < (-1) ^ j * g l := hend l hL0 _ hσj (sin_winDL j)
    have hgr : 0 < (-(-1) ^ j) * g r := hend r hR0 _ (by rcases hσj with h | h <;> simp [h])
      (by rw [sin_winDR j]; ring)
    have hf : ContinuousOn (fun x => (-1 : ℝ) ^ j * g x) (Icc l r) :=
      (continuous_const.mul hgc).continuousOn
    have hgr' : (-1 : ℝ) ^ j * g r < 0 := by rw [neg_mul] at hgr; linarith
    obtain ⟨x₀, hx₀, hgx₀⟩ := intermediate_value_Icc' hlr hf
      (show (0 : ℝ) ∈ Icc ((-1) ^ j * g r) ((-1) ^ j * g l) from ⟨hgr'.le, hgl.le⟩)
    have hg0 : g x₀ = 0 := by
      rcases hσj with h | h <;> rw [h] at hgx₀ <;> linarith
    exact ⟨x₀ / w ^ 2, by rw [show w ^ 2 * (x₀ / w ^ 2) = x₀ by field_simp]; exact hx₀, hg0⟩
  · -- `W ≠ 0` in the windows
    set x := w ^ 2 * ζ
    have hx0 : x ≤ 0 := winD_le_zero hζw
    have hζ : ζ ≤ 0 := by
      have : ζ = x / w ^ 2 := by simp only [x]; field_simp
      rw [this]; exact div_nonpos_of_nonpos_of_nonneg hx0 hw2pos.le
    have h1 := hK1 ν C hν W W' hD ζ hζ
    have h2 := windowD_airyAi hx0 (winD_phi hζw)
    have hM := airyM_pos x
    have hN := airyN_pos x
    have hMN := hKP x hx0
    intro h0
    rw [h0, zero_sub, abs_neg, abs_mul] at h1
    have h3 : 1 / (2 * π) * (1 / 2) ≤ |Airy.Ai x| * airyN x * |sumA unifAc ν 3 ζ| :=
      mul_le_mul h2 ((hSA ζ).trans (le_abs_self _)) (by norm_num) (by positivity)
    have h4 : |Airy.Ai x| * airyN x * |sumA unifAc ν 3 ζ| ≤ E1 / ν * (airyM x * airyN x) := by
      calc |Airy.Ai x| * airyN x * |sumA unifAc ν 3 ζ| =
            |Airy.Ai x| * |sumA unifAc ν 3 ζ| * airyN x := by ring
        _ ≤ E1 / ν * airyM x * airyN x := mul_le_mul_of_nonneg_right h1 hN.le
        _ = _ := by ring
    have h5 : E1 / ν * (airyM x * airyN x) ≤ E1 / ν * KP :=
      mul_le_mul_of_nonneg_left hMN (by positivity)
    have h6 : E1 / ν * KP < 1 / (2 * π) * (1 / 2) := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hν0]
      have : 1 / (2 * π) * (1 / 2) * ν = ν / (4 * π) := by field_simp; ring
      rw [this, lt_div_iff₀ (by positivity)]
      nlinarith
    linarith

/-! ### Locating the zero in the `j`-th window -/

/-- Comparing `√(1 − ζ)` with `√(1 − ζ′)` for `|ζ − ζ′| ≤ 1/2`, `ζ, ζ′ ≤ 0`. -/
theorem sqrt_one_sub_near {ζ ζ' : ℝ} (hζ' : ζ' ≤ 0) (h : |ζ - ζ'| ≤ 1 / 2) :
    √(1 - ζ) ≤ √2 * √(1 - ζ') := by
  rw [← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_le_sqrt (by linarith [(abs_le.1 h).1])

set_option maxHeartbeats 2000000 in
/-- **Coarse location**: `|x* − a′|·w²(1 − a′) ≤ K₀√(1 − a′/w²)`. -/
theorem UnifJData.locateD_crude (C : ℝ) : ∃ ν₂ K₀ : ℝ, 1 ≤ ν₂ ∧ 0 ≤ K₀ ∧ ∀ ν ≥ ν₂,
    ∀ W W' : ℝ → ℝ, UnifJData ν C W W' → ∀ j : ℕ, ∀ ζ,
      (ν ^ (1 / 3 : ℝ)) ^ 2 * ζ ∈ Icc (winDL j) (winDR j) → W' ζ + unifChi ζ * W ζ = 0 →
      |(ν ^ (1 / 3 : ℝ)) ^ 2 * ζ - airyZeroAD (j + 1)| *
          ((ν ^ (1 / 3 : ℝ)) ^ 2 * (1 - airyZeroAD (j + 1))) ≤
        K₀ * √(1 - airyZeroAD (j + 1) / (ν ^ (1 / 3 : ℝ)) ^ 2) := by
  obtain ⟨K, L, hK0, hL0, hU⟩ := UnifJData.approx_U
  obtain ⟨cA, hcA0, hcA⟩ := sumA_sub_one
  obtain ⟨KMs, hKMs0, hKMs⟩ := airyM_sq_near'
  have hp := Real.pi_pos
  have hφ := airyPhiSteep_pos
  set E := K + L * |C|
  have hE : 0 ≤ E := by positivity
  refine ⟨2 * cA + 1, √2 * π * E * (π * KMs * √2 + 1) / airyPhiSteep, by linarith, by positivity,
    fun ν hν W W' hD j ζ hζw hU0 => ?_⟩
  have hν1 : 1 ≤ ν := by linarith
  have hν0 : 0 < ν := by linarith
  set w := ν ^ (1 / 3 : ℝ) with hwdef
  have hw : 1 ≤ w := one_le_rpow_third hν1
  have hw2pos : 0 < w ^ 2 := by positivity
  set x := w ^ 2 * ζ with hxdef
  set a := airyZeroAD (j + 1)
  have ha := airyZeroAD_mem_winD j
  have ha0 : a ≤ 0 := winD_le_zero ha
  have hx0 : x ≤ 0 := winD_le_zero hζw
  have hζ0 : ζ ≤ 0 := by
    have : ζ = x / w ^ 2 := by simp only [x]; field_simp
    rw [this]; exact div_nonpos_of_nonpos_of_nonneg hx0 hw2pos.le
  obtain ⟨hdist, hxa⟩ := winD_dist hζw
  set D := |x - a|
  set Φ := |airyPhi x - j * π|
  set R1 := √(1 - a)
  have hR1 : 1 ≤ R1 := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 - a by linarith); rwa [Real.sqrt_one] at this
  have hR1sq : R1 * R1 = 1 - a := Real.mul_self_sqrt (by linarith)
  set ζm := a / w ^ 2
  have hζm0 : ζm ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha0 hw2pos.le
  set s := √(1 - ζm)
  have hs1 : 1 ≤ s := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 - ζm by linarith); rwa [Real.sqrt_one] at this
  -- `√(1 − ζ) ≤ √2 s`
  have hsζ : √(1 - ζ) ≤ √2 * s := by
    refine sqrt_one_sub_near hζm0 ?_
    have e : ζ - ζm = (x - a) / w ^ 2 := by simp only [x, ζm]; field_simp
    rw [e, abs_div, abs_of_pos hw2pos, div_le_iff₀ hw2pos]
    nlinarith [one_le_pow₀ (n := 2) hw]
  -- `R1/w⁴ ≤ s`
  have hR1s : R1 / w ^ 4 ≤ s := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : R1 ^ 2 ≤ (s * w ^ 4) ^ 2 := by
      rw [mul_pow, sq R1, hR1sq, Real.sq_sqrt (by linarith)]
      have : a = w ^ 2 * ζm := by simp only [ζm]; field_simp
      have hw8 : 1 ≤ (w ^ 4) ^ 2 := one_le_pow₀ (one_le_pow₀ hw)
      have hw6 : 1 ≤ w ^ 6 := one_le_pow₀ hw
      rw [this]
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 h1
  -- the zero equation
  have h1 := hU ν C hν1 W W' hD ζ hζ0
  rw [hU0, zero_sub, abs_neg] at h1
  have hSA : 1 / 2 ≤ sumA unifAc ν 3 ζ := by
    have h := hcA ν hν1 ζ
    have : cA / ν ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith [(abs_le.1 (h.trans this)).1]
  set Mx := airyM x
  set Nx := airyN x
  have hMx := airyM_pos x
  have hNx := airyN_pos x
  have A1 : w ^ 2 * |Airy.AiD x| * (1 / 2) ≤ E * (Mx * √(1 - ζ) + Nx / w ^ 4) := by
    rw [abs_mul, abs_mul, abs_of_pos hw2pos] at h1
    calc w ^ 2 * |Airy.AiD x| * (1 / 2) ≤ w ^ 2 * |Airy.AiD x| * |sumA unifAc ν 3 ζ| :=
          mul_le_mul_of_nonneg_left (hSA.trans (le_abs_self _)) (by positivity)
      _ ≤ _ := h1
  have A2 := windowD_airyAiD_lower (winD_phi hζw)
  have A3 : airyPhiSteep * D * R1 ≤ √2 * Φ := by
    have hm : (1 - a) / 2 ≤ 1 - max x a := by
      have := (near_half ha0 hxa).1
      rcases le_total x a with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; exact this
    have h2 : R1 ≤ √2 * √(1 - max x a) := by
      rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
    calc airyPhiSteep * D * R1 ≤ airyPhiSteep * D * (√2 * √(1 - max x a)) := by gcongr
      _ = √2 * (airyPhiSteep * D * √(1 - max x a)) := by ring
      _ ≤ √2 * Φ := by gcongr
  have A4 : Mx * R1 ≤ π * KMs * Nx := by
    have h2 := hKMs a x ha0 hx0 hxa
    have h3 := one_le_pi_mul_airyM_airyN x
    calc Mx * R1 ≤ Mx * R1 * (π * Mx * Nx) := le_mul_of_one_le_right (by positivity) h3
      _ = π * (Mx ^ 2 * R1) * Nx := by ring
      _ ≤ π * KMs * Nx := by gcongr
  -- combine
  have B1 : w ^ 2 * Φ * Nx ≤ π * E * (Mx * √(1 - ζ) + Nx / w ^ 4) := by
    have : 2 / π * Φ * Nx * (w ^ 2 * (1 / 2)) ≤ |Airy.AiD x| * (w ^ 2 * (1 / 2)) :=
      mul_le_mul_of_nonneg_right A2 (by positivity)
    have e : 2 / π * Φ * Nx * (w ^ 2 * (1 / 2)) = (w ^ 2 * Φ * Nx) / π := by field_simp
    rw [e] at this
    rw [div_le_iff₀ hp] at this
    nlinarith
  have B2 : airyPhiSteep * D * (1 - a) * w ^ 2 * Nx ≤ √2 * π * E * (π * KMs * √2 * s + s) * Nx := by
    calc airyPhiSteep * D * (1 - a) * w ^ 2 * Nx = (airyPhiSteep * D * R1) * R1 * w ^ 2 * Nx := by
          rw [← hR1sq]; ring
      _ ≤ √2 * Φ * R1 * w ^ 2 * Nx := by gcongr
      _ = √2 * R1 * (w ^ 2 * Φ * Nx) := by ring
      _ ≤ √2 * R1 * (π * E * (Mx * √(1 - ζ) + Nx / w ^ 4)) := by gcongr
      _ = √2 * π * E * ((Mx * R1) * √(1 - ζ) + Nx * (R1 / w ^ 4)) := by ring
      _ ≤ √2 * π * E * ((π * KMs * Nx) * (√2 * s) + Nx * s) := by gcongr
      _ = √2 * π * E * (π * KMs * √2 * s + s) * Nx := by ring
  have B3 : airyPhiSteep * (D * (w ^ 2 * (1 - a))) ≤ √2 * π * E * (π * KMs * √2 + 1) * s := by
    have h := le_of_mul_le_mul_right (show (airyPhiSteep * D * (1 - a) * w ^ 2) * Nx ≤
      (√2 * π * E * (π * KMs * √2 * s + s)) * Nx from B2) hNx
    calc airyPhiSteep * (D * (w ^ 2 * (1 - a))) = airyPhiSteep * D * (1 - a) * w ^ 2 := by ring
      _ ≤ _ := h
      _ = _ := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hφ]
  linarith only [B3, mul_comm airyPhiSteep (D * (w ^ 2 * (1 - a)))]

theorem unifCc_zero_eq (ζ : ℝ) : unifCc 0 ζ = ζ * unifBc 0 ζ + unifChi ζ := by
  rw [unifCc, show unifAc 0 = fun _ => 1 from funext unifAc_zero]; simp

set_option maxHeartbeats 8000000 in
/-- **Location and value at the zero in the `j`-th window**:
`|x* − (a′ − C₀(ζ′)/(a′w²))|·w⁴s ≤ K`, `|W(ζ*) − Ai(a′)|N(a′) ≤ K/w⁴`, `|x* − a′| ≤ K/w²`. -/
theorem UnifJData.locateD (C : ℝ) : ∃ ν₂ K : ℝ, 1 ≤ ν₂ ∧ 0 ≤ K ∧ ∀ ν ≥ ν₂,
    ∀ W W' : ℝ → ℝ, UnifJData ν C W W' → ∀ j : ℕ, ∀ ζ,
      (ν ^ (1 / 3 : ℝ)) ^ 2 * ζ ∈ Icc (winDL j) (winDR j) → W' ζ + unifChi ζ * W ζ = 0 →
      |(ν ^ (1 / 3 : ℝ)) ^ 2 * ζ - (airyZeroAD (j + 1) -
          unifCc 0 (airyZeroAD (j + 1) / (ν ^ (1 / 3 : ℝ)) ^ 2) /
            (airyZeroAD (j + 1) * (ν ^ (1 / 3 : ℝ)) ^ 2))| *
          ((ν ^ (1 / 3 : ℝ)) ^ 4 * √(1 - airyZeroAD (j + 1) / (ν ^ (1 / 3 : ℝ)) ^ 2)) ≤ K ∧
      |W ζ - Airy.Ai (airyZeroAD (j + 1))| * airyN (airyZeroAD (j + 1)) ≤
        K / (ν ^ (1 / 3 : ℝ)) ^ 4 ∧
      |(ν ^ (1 / 3 : ℝ)) ^ 2 * ζ - airyZeroAD (j + 1)| ≤ K / (ν ^ (1 / 3 : ℝ)) ^ 2 := by
  obtain ⟨ν₂, K₀, hν₂, hK₀, hcr⟩ := UnifJData.locateD_crude C
  obtain ⟨cA, hcA0, hcA⟩ := sumA_sub_one
  obtain ⟨cB, hcB0, hcB⟩ := sumB_scale
  obtain ⟨cA', hcA'0, hcA'⟩ := sumA_deriv_bound
  obtain ⟨cB', hcB'0, hcB'⟩ := sumB_deriv_bound
  obtain ⟨Kχ, hKχ⟩ := unifChi_bound
  have hKχ0 : 0 ≤ Kχ := (abs_nonneg _).trans (hKχ 0)
  obtain ⟨cB1, hcB1⟩ := unifBc_decay 1
  obtain ⟨Lc, hLc0, hLc⟩ := unifCc_lip 0
  obtain ⟨KMs, hKMs0, hKMs⟩ := airyM_sq_near'
  obtain ⟨KNs, hKNs0, hKNs⟩ := airyN_sq_near'
  have hp := Real.pi_pos
  set KPN := √(KMs * KNs)
  have hX := phiX0_spec.1
  set x₀ := -phiX0
  have hx₀ : 0 < x₀ := by simp only [x₀]; linarith
  set cG := cA' + cB + Kχ * (1 + cA)
  set cH := cB' + Kχ * cB
  set c4 := cA' + |cB1| + Kχ * cA
  set T := KPN * cA * K₀ + (1 + cA) * K₀ ^ 2 * (KPN + 2 * KNs) + 2 * √2 * cG * KPN * K₀ ^ 2 +
    KPN * (c4 * √2 + Lc * K₀) + 2 * cH * KPN * K₀ + 2 * |C| * KNs + Kχ * √2 * |C| * KPN
  have hT : 0 ≤ T := by positivity
  set Kf := T * π * (1 + 1 / x₀)
  set Kv := √2 * |C| * KPN + 2 * (1 + cA) * KPN * K₀ ^ 2 + KPN * cA + 2 * √2 * cB * KPN * K₀
  refine ⟨ν₂, max (max Kf Kv) K₀, hν₂, le_max_of_le_right hK₀,
    fun ν hν W W' hD j ζ hζw hU0 => ?_⟩
  have hν1 : 1 ≤ ν := hν₂.trans hν
  have hν0 : 0 < ν := by linarith
  have hcrude := hcr ν hν W W' hD j ζ hζw hU0
  set w := ν ^ (1 / 3 : ℝ) with hwdef
  have hw : 1 ≤ w := one_le_rpow_third hν1
  have hw3 : w ^ 3 = ν := rpow_third_pow_three hν0.le
  have hw2pos : 0 < w ^ 2 := by positivity
  have hw2 : 1 ≤ w ^ 2 := one_le_pow₀ hw
  have hw4 : 1 ≤ w ^ 4 := one_le_pow₀ hw
  have hν43 : ν ^ (4 / 3 : ℝ) = w ^ 4 := rpow_four_thirds_eq hν0.le
  have hν2w : ν ^ 2 = w ^ 6 := by rw [← hw3]; ring
  have hν5w : ν ^ (2 * 3 - 1) = w ^ 15 := by rw [← hw3]; ring
  set x := w ^ 2 * ζ with hxdef
  set a := airyZeroAD (j + 1)
  have ha := airyZeroAD_mem_winD j
  have ha0 : a ≤ 0 := winD_le_zero ha
  have hax : a ≤ -x₀ := by simp only [x₀, neg_neg]; exact winD_le_phiX0 ha
  have hx0 : x ≤ 0 := winD_le_zero hζw
  have hζ0 : ζ ≤ 0 := by
    have : ζ = x / w ^ 2 := by simp only [x]; field_simp
    rw [this]; exact div_nonpos_of_nonpos_of_nonneg hx0 hw2pos.le
  obtain ⟨-, hxa⟩ := winD_dist hζw
  set δ := x - a
  set D := |δ|
  set R := 1 - a
  have hR : 1 ≤ R := by simp only [R]; linarith
  set R1 := √R
  have hR1 : 1 ≤ R1 := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ R by linarith); rwa [Real.sqrt_one] at this
  have hR1sq : R1 ^ 2 = R := Real.sq_sqrt (by linarith)
  have hR1R : R1 ≤ R := by nlinarith
  have haR : |a| ≤ R := by rw [abs_of_nonpos ha0]; simp only [R]; linarith
  have hRa : R ≤ (1 + 1 / x₀) * |a| := by
    rw [abs_of_nonpos ha0]
    have : 1 ≤ -a / x₀ := by rw [le_div_iff₀ hx₀]; linarith
    have e : (1 + 1 / x₀) * -a = -a + -a / x₀ := by ring
    rw [e]; simp only [R]; linarith
  set ζm := a / w ^ 2
  have hζm0 : ζm ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha0 hw2pos.le
  set s := √(1 - ζm)
  have hs1 : 1 ≤ s := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 - ζm by linarith); rwa [Real.sqrt_one] at this
  have hs2 : s ^ 2 ≤ R := by
    rw [Real.sq_sqrt (by linarith)]
    have : ζm * w ^ 2 = a := by simp only [ζm]; field_simp
    simp only [R]; nlinarith
  have hsR1 : s ≤ R1 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ s)]; exact Real.sqrt_le_sqrt hs2
  have hsR : s ≤ R := hsR1.trans hR1R
  have hζζm : |ζ - ζm| = D / w ^ 2 := by
    have e : ζ - ζm = δ / w ^ 2 := by simp only [δ, x, ζm]; field_simp
    rw [e, abs_div, abs_of_pos hw2pos]
  have hζζm' : |ζ - ζm| ≤ 1 / 2 := by
    rw [hζζm, div_le_iff₀ hw2pos]; nlinarith
  set sζ := √(1 - ζ)
  have hsζ1 : 1 ≤ sζ := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 - ζ by linarith); rwa [Real.sqrt_one] at this
  have hsζ : sζ ≤ √2 * s := sqrt_one_sub_near hζm0 hζζm'
  have hssζ : s ≤ √2 * sζ := sqrt_one_sub_near hζ0 (by rw [abs_sub_comm]; exact hζζm')
  -- crude consequences
  have hDw : D * w ^ 2 * R ≤ K₀ * s := by linarith only [hcrude]
  have hDs : D * s * w ^ 2 ≤ K₀ := by
    have h1 : D * s * w ^ 2 * R ≤ K₀ * R := by
      calc D * s * w ^ 2 * R = (D * w ^ 2 * R) * s := by ring
        _ ≤ K₀ * s * s := mul_le_mul_of_nonneg_right hDw (by linarith)
        _ = K₀ * s ^ 2 := by ring
        _ ≤ K₀ * R := mul_le_mul_of_nonneg_left hs2 hK₀
    exact le_of_mul_le_mul_right h1 (by linarith)
  have hDw2 : D * w ^ 2 ≤ K₀ := by
    have := mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤ D * w ^ 2)
    nlinarith
  have hD2 : D ^ 2 * w ^ 4 * R ≤ K₀ ^ 2 := by
    have h1 : (D * w ^ 2 * R) ^ 2 ≤ (K₀ * s) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hDw 2
    have h2 : (K₀ * s) ^ 2 ≤ K₀ ^ 2 * R := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hs2 (by positivity)
    have h3 : D ^ 2 * w ^ 4 * R * R ≤ K₀ ^ 2 * R := by nlinarith
    exact le_of_mul_le_mul_right h3 (by linarith)
  -- the Airy envelopes near `a`
  set Mb := √(KMs / R1)
  set Nb := √(KNs * R1)
  have hR1pos : 0 < R1 := by linarith
  have hseg : ∀ t ∈ uIcc a x, t ≤ 0 ∧ |t - a| ≤ 1 / 2 ∧ |t| ≤ 2 * R := by
    intro t ht
    have h1 := abs_sub_left_of_mem_uIcc ht
    have h2 : |t - a| ≤ 1 / 2 := h1.trans hxa
    have ht0 : t ≤ 0 := by
      have := uIcc_subset_Icc ha hζw ht
      exact this.2.trans (winDR_spec j).1
    refine ⟨ht0, h2, ?_⟩
    rw [abs_of_nonpos ht0]; simp only [R]; linarith [(abs_le.1 h2).1]
  have hMb : ∀ t ∈ uIcc a x, airyM t ≤ Mb := fun t ht => by
    obtain ⟨ht0, h2, -⟩ := hseg t ht
    rw [← Real.sqrt_sq (airyM_pos t).le]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ hR1pos).2 (hKMs a t ha0 ht0 h2))
  have hNb : ∀ t ∈ uIcc a x, airyN t ≤ Nb := fun t ht => by
    obtain ⟨ht0, h2, -⟩ := hseg t ht
    rw [← Real.sqrt_sq (airyN_pos t).le]
    exact Real.sqrt_le_sqrt (hKNs a t ha0 ht0 h2)
  have hMN : Mb * Nb = KPN := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; field_simp
  have hNb2 : Nb ^ 2 = KNs * R1 := Real.sq_sqrt (by positivity)
  have hMb0 : 0 ≤ Mb := Real.sqrt_nonneg _
  have hNb0 : 0 ≤ Nb := Real.sqrt_nonneg _
  have hKPN0 : 0 ≤ KPN := Real.sqrt_nonneg _
  -- Taylor at `a′`
  set A := Airy.Ai a
  have hA : |A| * airyN a = 1 / π := airyAi_mul_airyN_zeroD j
  have hNa := hNb a left_mem_uIcc
  have hMa := hMb a left_mem_uIcc
  have hAM : |A| ≤ Mb := (airyM_envelope a).1.trans hMa
  have hANb : 1 ≤ π * (|A| * Nb) := by
    have : |A| * airyN a ≤ |A| * Nb := mul_le_mul_of_nonneg_left hNa (abs_nonneg _)
    rw [hA] at this
    have e : π * (1 / π) = 1 := by field_simp
    nlinarith
  have hA0 : A ≠ 0 := by
    intro h; rw [h, abs_zero, zero_mul] at hA; exact absurd hA (by positivity)
  obtain ⟨T1, T2, T3⟩ := airyD_second_order (airyAiD_airyZeroAD j)
    (fun t ht => (hseg t ht).2.2) hMb hNb
  -- the expansion
  have h1 := hD.approxD ζ
  rw [rpow_two_thirds_eq hν0.le, hν43, hν5w] at h1
  have h0 := hD.approx ζ
  rw [rpow_two_thirds_eq hν0.le, hν5w] at h0
  set SA := sumA unifAc ν 3 ζ
  set SB := sumB unifBc ν 3 ζ
  set SA' := sumA (fun s => deriv (unifAc s)) ν 3 ζ
  set SB' := sumB (fun s => deriv (unifBc s)) ν 3 ζ
  set χ := unifChi ζ
  set E1 := W' ζ - (Airy.Ai x * (SA' + w ^ 4 * ζ * SB) + Airy.AiD x * (w ^ 2 * SA + SB'))
  set E0 := W ζ - (Airy.Ai x * SA + Airy.AiD x * SB)
  have hxu : x ∈ uIcc a x := right_mem_uIcc
  have hNx := hNb x hxu
  have hMx := hMb x hxu
  have hE1 : |E1| ≤ 2 * |C| * (Nb / w ^ 4) := by
    have hEnv := envAiD_le_two_airyN x
    have heBi : 0 < eBi x := lt_of_lt_of_le (eAi_pos x) (eAi_le_eBi x)
    have hE0 : 0 ≤ envAiD x := by
      unfold envAiD
      exact add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (div_nonneg (eAi_pos x).le heBi.le))
    calc |E1| ≤ |C| * w ^ 2 / w ^ 15 * (2 * airyN x) :=
          h1.trans (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_abs_self _) hw2pos.le) (by positivity)) hEnv hE0 (by positivity))
      _ = 2 * |C| * (airyN x / w ^ 13) := by field_simp
      _ ≤ 2 * |C| * (Nb / w ^ 4) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ hNb0 hNx (by positivity)
            (pow_le_pow_right₀ hw (by norm_num))) (by positivity)
  have hE0b : |E0| ≤ √2 * |C| * (Mb / w ^ 4) := by
    have he := eAi_le_sqrt_two_mul_airyM x
    calc |E0| ≤ C / w ^ 15 * eAi x := h0
      _ ≤ |C| / w ^ 4 * (√2 * Mb) := mul_le_mul (div_le_div₀ (abs_nonneg _) (le_abs_self _)
            (by positivity) (pow_le_pow_right₀ hw (by norm_num))) (he.trans
              (mul_le_mul_of_nonneg_left hMx (Real.sqrt_nonneg _))) (eAi_pos x).le (by positivity)
      _ = √2 * |C| * (Mb / w ^ 4) := by ring
  have hSA1 : |SA - 1| ≤ cA / w ^ 6 := by have := hcA ν hν1 ζ; rwa [hν2w] at this
  have hSA : |SA| ≤ 1 + cA := by
    have : cA / w ^ 6 ≤ cA := div_le_self hcA0 (one_le_pow₀ hw)
    have := abs_sub_abs_le_abs_sub SA 1
    rw [abs_one] at this; linarith
  have hSA' : |SA'| ≤ cA' / w ^ 6 := by have := hcA' ν hν1 ζ hζ0; rwa [hν2w] at this
  have hSBs := hcB ν hν1 ζ hζ0
  rw [hν43] at hSBs
  have hSB4 : |SB| ≤ cB / w ^ 4 := (le_mul_of_one_le_right (abs_nonneg _) hsζ1).trans hSBs
  have hSBζ : w ^ 4 * |ζ| * |SB| ≤ cB * sζ := by
    have := sumB_zeta_bound hν0 hζ0 (hcB ν hν1 ζ hζ0); rwa [hν43] at this
  have hSB'4 : |SB'| ≤ cB' / w ^ 4 := by have := hcB' ν hν1 ζ hζ0; rwa [hν43] at this
  have hχ : |χ| ≤ Kχ := hKχ ζ
  set G := SA' + w ^ 4 * ζ * SB + χ * SA
  set H := SB' + χ * SB
  have hG : |G| ≤ cG * sζ := by
    have a1 := abs_add_le (SA' + w ^ 4 * ζ * SB) (χ * SA)
    have a2 := abs_add_le SA' (w ^ 4 * ζ * SB)
    have a3 : |w ^ 4 * ζ * SB| ≤ cB * sζ := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < w ^ 4)]; exact hSBζ
    have a4 : |χ * SA| ≤ Kχ * (1 + cA) := by
      rw [abs_mul]; exact mul_le_mul hχ hSA (abs_nonneg _) hKχ0
    have a5 : |SA'| ≤ cA' := hSA'.trans (div_le_self hcA'0 (one_le_pow₀ hw))
    have : cG * sζ ≥ cA' + cB * sζ + Kχ * (1 + cA) := by
      simp only [cG]
      nlinarith [mul_nonneg (by positivity : 0 ≤ cA' + Kχ * (1 + cA)) (by linarith : 0 ≤ sζ - 1)]
    linarith
  have hH : |H| ≤ cH / w ^ 4 := by
    have a1 := abs_add_le SB' (χ * SB)
    have a2 : |χ * SB| ≤ Kχ * (cB / w ^ 4) := by
      rw [abs_mul]; exact mul_le_mul hχ hSB4 (abs_nonneg _) hKχ0
    have : cH / w ^ 4 = cB' / w ^ 4 + Kχ * (cB / w ^ 4) := by simp only [cH]; ring
    linarith
  -- `G − C₀(ζ′)`
  have hSB3 : SB = unifBc 0 ζ / w ^ 4 + unifBc 1 ζ / (w ^ 6 * w ^ 4) := by
    simp only [SB]; rw [sumB_three, hν43, hν2w]
  have hGC : |G - unifCc 0 ζm| ≤ c4 * sζ / w ^ 6 + Lc * (D / w ^ 2) := by
    have e : G - unifCc 0 ζ = SA' + ζ * unifBc 1 ζ / w ^ 6 + χ * (SA - 1) := by
      simp only [G]; rw [unifCc_zero_eq, hSB3]; field_simp; ring
    have hB1 : |ζ * unifBc 1 ζ| ≤ |cB1| * sζ := by
      have hb := hcB1 ζ hζ0
      have hζ1 : |ζ| ≤ sζ * sζ := by
        rw [Real.mul_self_sqrt (by linarith), abs_of_nonpos hζ0]; linarith
      rw [abs_mul]
      calc |ζ| * |unifBc 1 ζ| ≤ sζ * sζ * |unifBc 1 ζ| :=
            mul_le_mul_of_nonneg_right hζ1 (abs_nonneg _)
        _ = sζ * (|unifBc 1 ζ| * sζ) := by ring
        _ ≤ sζ * |cB1| := mul_le_mul_of_nonneg_left (hb.trans (le_abs_self _)) (by linarith)
        _ = |cB1| * sζ := by ring
    have b1 : |G - unifCc 0 ζ| ≤ c4 * sζ / w ^ 6 := by
      rw [e]
      have q1 := abs_add_le (SA' + ζ * unifBc 1 ζ / w ^ 6) (χ * (SA - 1))
      have q2 := abs_add_le SA' (ζ * unifBc 1 ζ / w ^ 6)
      have q3 : |ζ * unifBc 1 ζ / w ^ 6| ≤ |cB1| * sζ / w ^ 6 := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < w ^ 6)]
        exact div_le_div_of_nonneg_right hB1 (by positivity)
      have q4 : |χ * (SA - 1)| ≤ Kχ * (cA / w ^ 6) := by
        rw [abs_mul]; exact mul_le_mul hχ hSA1 (abs_nonneg _) hKχ0
      have q5 : cA' / w ^ 6 + |cB1| * sζ / w ^ 6 + Kχ * (cA / w ^ 6) ≤ c4 * sζ / w ^ 6 := by
        rw [show cA' / w ^ 6 + |cB1| * sζ / w ^ 6 + Kχ * (cA / w ^ 6) =
          (cA' + |cB1| * sζ + Kχ * cA) / w ^ 6 by ring]
        apply div_le_div_of_nonneg_right _ (by positivity)
        simp only [c4]
        nlinarith [mul_nonneg (by positivity : 0 ≤ cA' + Kχ * cA) (by linarith : 0 ≤ sζ - 1)]
      linarith
    have b2 : |unifCc 0 ζ - unifCc 0 ζm| ≤ Lc * (D / w ^ 2) := by
      have := hLc ζm ζ hζm0 hζ0; rwa [hζζm] at this
    have := abs_add_le (G - unifCc 0 ζ) (unifCc 0 ζ - unifCc 0 ζm)
    rw [show G - unifCc 0 ζ + (unifCc 0 ζ - unifCc 0 ζm) = G - unifCc 0 ζm by ring] at this
    linarith
  -- the zero equation, rearranged
  set C0 := unifCc 0 ζm
  set Q := w ^ 2 * a * A * δ + A * C0
  have hzero : W' ζ + χ * W ζ =
      w ^ 2 * Airy.AiD x * SA + Airy.Ai x * G + Airy.AiD x * H + E1 + χ * E0 := by
    simp only [E1, E0, G, H]; ring
  have hQ : Q = -(w ^ 2 * a * A * δ * (SA - 1) + w ^ 2 * (Airy.AiD x - a * A * δ) * SA +
      (Airy.Ai x - A) * G + A * (G - C0) + Airy.AiD x * H + E1 + χ * E0) := by
    have := hzero
    rw [hU0] at this
    simp only [Q]; linear_combination (-1 : ℝ) * this
  -- the seven terms, times `w²sNb`
  set P := w ^ 2 * s * Nb
  have hP0 : 0 ≤ P := by positivity
  have t1 : |w ^ 2 * a * A * δ * (SA - 1)| * P ≤ KPN * cA * K₀ * R := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hw2pos]
    calc w ^ 2 * |a| * |A| * D * |SA - 1| * P ≤ w ^ 2 * R * Mb * D * (cA / w ^ 6) * P := by
          gcongr
      _ = R * (Mb * Nb) * cA * (D * s * w ^ 2) / w ^ 4 := by simp only [P]; field_simp
      _ ≤ R * KPN * cA * K₀ / 1 := by
          rw [hMN]; exact div_le_div₀ (by positivity) (by gcongr) one_pos hw4
      _ = KPN * cA * K₀ * R := by ring
  have t2 : |w ^ 2 * (Airy.AiD x - a * A * δ) * SA| * P ≤
      (1 + cA) * K₀ ^ 2 * (KPN + 2 * KNs) * R := by
    rw [abs_mul, abs_mul, abs_of_pos hw2pos]
    have hDw' : D * w ^ 2 ≤ K₀ * s / R := by rw [le_div_iff₀ (by linarith)]; exact hDw
    calc w ^ 2 * |Airy.AiD x - a * A * δ| * |SA| * P ≤
          w ^ 2 * (D ^ 2 * (Mb + 2 * R * Nb)) * (1 + cA) * P := by gcongr
      _ = (1 + cA) * (D * w ^ 2) * (D * s * w ^ 2) * (Mb * Nb + 2 * R * Nb ^ 2) := by
          simp only [P]; ring
      _ ≤ (1 + cA) * (K₀ * s / R) * K₀ * (KPN + 2 * R * (KNs * R1)) := by
          rw [hMN, hNb2]; gcongr
      _ = (1 + cA) * K₀ ^ 2 * (KPN * (s / R) + 2 * KNs * (s * R1)) := by field_simp
      _ ≤ (1 + cA) * K₀ ^ 2 * (KPN * R + 2 * KNs * R) := by
          gcongr
          · exact ((div_le_one (by linarith)).2 hsR).trans hR
          · calc s * R1 ≤ R1 * R1 := mul_le_mul_of_nonneg_right hsR1 (by linarith)
              _ = R := by rw [← sq, hR1sq]
      _ = (1 + cA) * K₀ ^ 2 * (KPN + 2 * KNs) * R := by ring
  have t3 : |(Airy.Ai x - A) * G| * P ≤ 2 * √2 * cG * KPN * K₀ ^ 2 * R := by
    rw [abs_mul]
    have hcG : 0 ≤ cG := by positivity
    calc |Airy.Ai x - A| * |G| * P ≤ (D ^ 2 * (2 * R * Mb)) * (cG * (√2 * s)) * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul T2 (hG.trans (mul_le_mul_of_nonneg_left hsζ hcG))
            (abs_nonneg _) (by positivity)) hP0
      _ = 2 * √2 * cG * (Mb * Nb) * R * (D * s * w ^ 2) ^ 2 / w ^ 2 := by
          simp only [P]; field_simp
      _ ≤ 2 * √2 * cG * KPN * R * K₀ ^ 2 / 1 := by
          rw [hMN]
          exact div_le_div₀ (by positivity)
            (by gcongr) one_pos hw2
      _ = 2 * √2 * cG * KPN * K₀ ^ 2 * R := by ring
  have t4 : |A * (G - C0)| * P ≤ KPN * (c4 * √2 + Lc * K₀) * R := by
    rw [abs_mul]
    have hc4 : 0 ≤ c4 := by positivity
    have hA1 : c4 * √2 * s ^ 2 / w ^ 4 ≤ c4 * √2 * R :=
      (div_le_self (by positivity) hw4).trans (mul_le_mul_of_nonneg_left hs2 (by positivity))
    have hA2 : Lc * (D * s) ≤ Lc * K₀ :=
      mul_le_mul_of_nonneg_left (le_trans (le_mul_of_one_le_right (by positivity) hw2) hDs) hLc0
    have hA3 : Lc * K₀ ≤ Lc * K₀ * R := le_mul_of_one_le_right (by positivity) hR
    calc |A| * |G - C0| * P ≤ Mb * (c4 * (√2 * s) / w ^ 6 + Lc * (D / w ^ 2)) * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul hAM (hGC.trans (by gcongr)) (abs_nonneg _) hMb0) hP0
      _ = (Mb * Nb) * (c4 * √2 * s ^ 2 / w ^ 4 + Lc * (D * s)) := by simp only [P]; field_simp
      _ ≤ KPN * (c4 * √2 * R + Lc * K₀) := by
          rw [hMN]; exact mul_le_mul_of_nonneg_left (add_le_add hA1 hA2) hKPN0
      _ ≤ KPN * (c4 * √2 + Lc * K₀) * R := by
          rw [show KPN * (c4 * √2 + Lc * K₀) * R = KPN * (c4 * √2 * R + Lc * K₀ * R) by ring]
          exact mul_le_mul_of_nonneg_left (by linarith) hKPN0
  have t5 : |Airy.AiD x * H| * P ≤ 2 * cH * KPN * K₀ * R := by
    rw [abs_mul]
    have hcH : 0 ≤ cH := by positivity
    calc |Airy.AiD x| * |H| * P ≤ (D * (2 * R * Mb)) * (cH / w ^ 4) * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul T1 hH (abs_nonneg _) (by positivity)) hP0
      _ = 2 * cH * (Mb * Nb) * R * (D * s * w ^ 2) / w ^ 4 := by simp only [P]; field_simp
      _ ≤ 2 * cH * KPN * R * K₀ / 1 := by
          rw [hMN]; exact div_le_div₀ (by positivity) (by gcongr) one_pos hw4
      _ = 2 * cH * KPN * K₀ * R := by ring
  have t6 : |E1| * P ≤ 2 * |C| * KNs * R := by
    calc |E1| * P ≤ 2 * |C| * (Nb / w ^ 4) * P := by gcongr
      _ = 2 * |C| * (s * Nb ^ 2) / w ^ 2 := by simp only [P]; field_simp
      _ ≤ 2 * |C| * (R1 * (KNs * R1)) / 1 := by
          rw [hNb2]; exact div_le_div₀ (by positivity) (by gcongr) one_pos hw2
      _ = 2 * |C| * KNs * R := by rw [div_one, ← hR1sq]; ring
  have t7 : |χ * E0| * P ≤ Kχ * √2 * |C| * KPN * R := by
    rw [abs_mul]
    calc |χ| * |E0| * P ≤ Kχ * (√2 * |C| * (Mb / w ^ 4)) * P := by gcongr
      _ = Kχ * √2 * |C| * (Mb * Nb) * s / w ^ 2 := by simp only [P]; field_simp
      _ ≤ Kχ * √2 * |C| * KPN * R / 1 := by
          rw [hMN]; exact div_le_div₀ (by positivity) (by gcongr) one_pos hw2
      _ = Kχ * √2 * |C| * KPN * R := by ring
  have hQb : |Q| * P ≤ T * R := by
    rw [hQ, abs_neg]
    have s1 := abs_add_le (w ^ 2 * a * A * δ * (SA - 1) + w ^ 2 * (Airy.AiD x - a * A * δ) * SA +
      (Airy.Ai x - A) * G + A * (G - C0) + Airy.AiD x * H + E1) (χ * E0)
    have s2 := abs_add_le (w ^ 2 * a * A * δ * (SA - 1) + w ^ 2 * (Airy.AiD x - a * A * δ) * SA +
      (Airy.Ai x - A) * G + A * (G - C0) + Airy.AiD x * H) E1
    have s3 := abs_add_le (w ^ 2 * a * A * δ * (SA - 1) + w ^ 2 * (Airy.AiD x - a * A * δ) * SA +
      (Airy.Ai x - A) * G + A * (G - C0)) (Airy.AiD x * H)
    have s4 := abs_add_le (w ^ 2 * a * A * δ * (SA - 1) + w ^ 2 * (Airy.AiD x - a * A * δ) * SA +
      (Airy.Ai x - A) * G) (A * (G - C0))
    have s5 := abs_add_le (w ^ 2 * a * A * δ * (SA - 1) + w ^ 2 * (Airy.AiD x - a * A * δ) * SA)
      ((Airy.Ai x - A) * G)
    have s6 := abs_add_le (w ^ 2 * a * A * δ * (SA - 1)) (w ^ 2 * (Airy.AiD x - a * A * δ) * SA)
    have hsum := mul_le_mul_of_nonneg_right (le_trans s1 (by linarith only [s2, s3, s4, s5, s6]) :
      |w ^ 2 * a * A * δ * (SA - 1) + w ^ 2 * (Airy.AiD x - a * A * δ) * SA +
        (Airy.Ai x - A) * G + A * (G - C0) + Airy.AiD x * H + E1 + χ * E0| ≤
        |w ^ 2 * a * A * δ * (SA - 1)| + |w ^ 2 * (Airy.AiD x - a * A * δ) * SA| +
        |(Airy.Ai x - A) * G| + |A * (G - C0)| + |Airy.AiD x * H| + |E1| + |χ * E0|) hP0
    have e : (|w ^ 2 * a * A * δ * (SA - 1)| + |w ^ 2 * (Airy.AiD x - a * A * δ) * SA| +
        |(Airy.Ai x - A) * G| + |A * (G - C0)| + |Airy.AiD x * H| + |E1| + |χ * E0|) * P =
        |w ^ 2 * a * A * δ * (SA - 1)| * P + |w ^ 2 * (Airy.AiD x - a * A * δ) * SA| * P +
        |(Airy.Ai x - A) * G| * P + |A * (G - C0)| * P + |Airy.AiD x * H| * P + |E1| * P +
        |χ * E0| * P := by ring
    have eT : T * R = KPN * cA * K₀ * R + (1 + cA) * K₀ ^ 2 * (KPN + 2 * KNs) * R +
        2 * √2 * cG * KPN * K₀ ^ 2 * R + KPN * (c4 * √2 + Lc * K₀) * R + 2 * cH * KPN * K₀ * R +
        2 * |C| * KNs * R + Kχ * √2 * |C| * KPN * R := by simp only [T]; ring
    linarith only [hsum, e, eT, t1, t2, t3, t4, t5, t6, t7]
  have ha0' : a ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · -- fine location
    refine le_trans ?_ ((le_max_left _ _).trans (le_max_left _ _))
    have e : x - (a - C0 / (a * w ^ 2)) = Q / (w ^ 2 * a * A) := by
      simp only [Q, δ]; field_simp; ring
    rw [e, abs_div, abs_mul, abs_mul, abs_of_pos hw2pos]
    have hAp : 0 < |A| := abs_pos.2 hA0
    have hap : 0 < |a| := abs_pos.2 ha0'
    have hNbp : 0 < Nb := lt_of_lt_of_le (airyN_pos a) hNa
    calc |Q| / (w ^ 2 * |a| * |A|) * (w ^ 4 * s) = |Q| * P / (|a| * (|A| * Nb)) := by
          simp only [P]; field_simp
      _ ≤ T * R / (|a| * (|A| * Nb)) := div_le_div_of_nonneg_right hQb (by positivity)
      _ ≤ Kf := by
          rw [div_le_iff₀ (by positivity)]
          simp only [Kf]
          calc T * R ≤ T * ((1 + 1 / x₀) * |a|) := mul_le_mul_of_nonneg_left hRa hT
            _ ≤ T * ((1 + 1 / x₀) * |a|) * (π * (|A| * Nb)) :=
                le_mul_of_one_le_right (by positivity) hANb
            _ = T * π * (1 + 1 / x₀) * (|a| * (|A| * Nb)) := by ring
  · -- the value
    refine le_trans ?_ (div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
      (by positivity))
    have e : W ζ - A = E0 + (Airy.Ai x - A) * SA + A * (SA - 1) + Airy.AiD x * SB := by
      simp only [E0]; ring
    rw [e]
    have hSBs' : |SB| * s ≤ √2 * cB / w ^ 4 := by
      calc |SB| * s ≤ |SB| * (√2 * sζ) := mul_le_mul_of_nonneg_left hssζ (abs_nonneg _)
        _ = √2 * (|SB| * sζ) := by ring
        _ ≤ √2 * (cB / w ^ 4) := mul_le_mul_of_nonneg_left hSBs (Real.sqrt_nonneg _)
        _ = √2 * cB / w ^ 4 := by ring
    have v1 : |E0| * airyN a ≤ √2 * |C| * KPN / w ^ 4 := by
      calc |E0| * airyN a ≤ √2 * |C| * (Mb / w ^ 4) * Nb :=
            mul_le_mul hE0b hNa (airyN_pos a).le (by positivity)
        _ = √2 * |C| * (Mb * Nb) / w ^ 4 := by ring
        _ = _ := by rw [hMN]
    have v2 : |(Airy.Ai x - A) * SA| * airyN a ≤ 2 * (1 + cA) * KPN * K₀ ^ 2 / w ^ 4 := by
      rw [abs_mul]
      calc |Airy.Ai x - A| * |SA| * airyN a ≤ D ^ 2 * (2 * R * Mb) * (1 + cA) * Nb :=
            mul_le_mul (mul_le_mul T2 hSA (abs_nonneg _) (by positivity)) hNa (airyN_pos a).le
              (by positivity)
        _ = 2 * (1 + cA) * (Mb * Nb) * (D ^ 2 * w ^ 4 * R) / w ^ 4 := by field_simp
        _ ≤ 2 * (1 + cA) * KPN * K₀ ^ 2 / w ^ 4 := by rw [hMN]; gcongr
    have v3 : |A * (SA - 1)| * airyN a ≤ KPN * cA / w ^ 4 := by
      rw [abs_mul]
      calc |A| * |SA - 1| * airyN a ≤ Mb * (cA / w ^ 6) * Nb :=
            mul_le_mul (mul_le_mul hAM hSA1 (abs_nonneg _) hMb0) hNa (airyN_pos a).le
              (by positivity)
        _ = (Mb * Nb) * cA / w ^ 6 := by ring
        _ ≤ KPN * cA / w ^ 4 := by
            rw [hMN]; exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_right₀ hw (by norm_num))
    have v4 : |Airy.AiD x * SB| * airyN a ≤ 2 * √2 * cB * KPN * K₀ / w ^ 4 := by
      rw [abs_mul]
      have hDR : D * R ≤ K₀ * s / w ^ 2 := by
        rw [le_div_iff₀ hw2pos]; linarith only [hDw]
      calc |Airy.AiD x| * |SB| * airyN a ≤ D * (2 * R * Mb) * |SB| * Nb :=
            mul_le_mul (mul_le_mul_of_nonneg_right T1 (abs_nonneg _)) hNa (airyN_pos a).le
              (by positivity)
        _ = 2 * (Mb * Nb) * (D * R) * |SB| := by ring
        _ ≤ 2 * KPN * (K₀ * s / w ^ 2) * |SB| := by rw [hMN]; gcongr
        _ = 2 * KPN * K₀ * (|SB| * s) / w ^ 2 := by ring
        _ ≤ 2 * KPN * K₀ * (√2 * cB / w ^ 4) / 1 := by
            exact div_le_div₀ (by positivity) (by gcongr) one_pos hw2
        _ = 2 * √2 * cB * KPN * K₀ / w ^ 4 := by ring
    have s1 := abs_add_le (E0 + (Airy.Ai x - A) * SA + A * (SA - 1)) (Airy.AiD x * SB)
    have s2 := abs_add_le (E0 + (Airy.Ai x - A) * SA) (A * (SA - 1))
    have s3 := abs_add_le E0 ((Airy.Ai x - A) * SA)
    have hNa0 := (airyN_pos a).le
    have hs := mul_le_mul_of_nonneg_right (le_trans s1 (by linarith only [s2, s3]) :
      |E0 + (Airy.Ai x - A) * SA + A * (SA - 1) + Airy.AiD x * SB| ≤
        |E0| + |(Airy.Ai x - A) * SA| + |A * (SA - 1)| + |Airy.AiD x * SB|) hNa0
    have eKv : Kv / w ^ 4 = √2 * |C| * KPN / w ^ 4 + 2 * (1 + cA) * KPN * K₀ ^ 2 / w ^ 4 +
        KPN * cA / w ^ 4 + 2 * √2 * cB * KPN * K₀ / w ^ 4 := by simp only [Kv]; ring
    have e2 : (|E0| + |(Airy.Ai x - A) * SA| + |A * (SA - 1)| + |Airy.AiD x * SB|) * airyN a =
        |E0| * airyN a + |(Airy.Ai x - A) * SA| * airyN a + |A * (SA - 1)| * airyN a +
          |Airy.AiD x * SB| * airyN a := by ring
    linarith only [hs, e2, eKv, v1, v2, v3, v4]
  · -- the crude bound
    refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_right _ _) hw2pos.le)
    rw [le_div_iff₀ hw2pos]; exact hDw2

end Azurite.DLMF
