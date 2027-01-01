/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter2.Section8Root
public import Azurite.Texts.DLMF.Chapter9.Section8Asym
public import Azurite.Texts.DLMF.Chapter9.Section8AsymN
public import Azurite.Texts.DLMF.Chapter9.Section8Mono
public import Azurite.Texts.DLMF.Chapter9.Section7StieltjesChi

@[expose] public section

/-!
# The envelopes of `Ai`, `Bi` (DLMF 2.8.19–2.8.21) for the error bounds of §2.8(iii)

With `c = −0.36604…` the root 2.8.19 of `Ai = Bi` (`airyC`), `env Ai` and `env Bi` of 2.8.20–2.8.21
(`envAi Airy.Ai Airy.Bi airyC`, abbreviated `eAi`, `eBi`) are Olver's `M/E` and `ME` up to a
factor `√2` on `[c, ∞)`:

* `|Ai| ≤ env Ai`, `|Bi| ≤ env Bi`, `|Ai| ≤ env Bi` (`abs_Ai_le_eAi`, `abs_Bi_le_eBi`,
  `abs_Ai_le_eBi`), both envelopes positive;
* the ratio `env Bi / env Ai` (Olver's `E²`) is nondecreasing (`eBi_mul_eAi_le`);
* `env Ai(x) env Bi(x) ≤ λ |x|^{−1/2}` (`eAi_mul_eBi_le`; Olver's `λ`), from 9.8.20 on `x < 0` and
  9.7.15–9.7.16 on `x ≥ 1`;
* an error `ε` with `|ε| ≤ K env Ai(x)` can be written `ε = Ai(x)η₁ + Ai′(x)η₂` with
  `|η₁|, |η₂| ≤ CK` (`exists_decomp_Ai`, `exists_decomp_Bi`), which turns 2.8.22–2.8.23 into the form
  2.8.15–2.8.16. On `x ≤ c` this uses the modulus functions of §9.8: `Ai = M sin θ`,
  `Ai′ = N sin ϕ`, `MN sin(θ − ϕ) = 1/π` (9.8.13), `MN` increasing (§9.8(iii)), `M² ≤ 1/(π|x|^{1/2})`
  (9.8.20) and `N² ≥ |x|^{1/2}/π` (9.8.21).
-/

open Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-- The root `c = −0.36604…` of 2.8.19. -/
noncomputable def airyC : ℝ := Classical.choose dlmf_2_8_19

theorem airyC_spec : Airy.Ai airyC = Airy.Bi airyC ∧ -0.36605 < airyC ∧ airyC < -0.36604 ∧
    (∀ x : ℝ, Airy.Ai x = Airy.Bi x → x ≠ airyC → |airyC| < |x|) ∧ 0 < Airy.Ai airyC :=
  Classical.choose_spec dlmf_2_8_19

theorem airyC_lt : airyC < -0.36604 := airyC_spec.2.2.1
theorem airyC_gt : -0.36605 < airyC := airyC_spec.2.1

/-- `env Ai` of 2.8.20–2.8.21 with `c = airyC`. -/
noncomputable abbrev eAi (x : ℝ) : ℝ := envAi Airy.Ai Airy.Bi airyC x

/-- `env Bi` of 2.8.20–2.8.21 with `c = airyC`. -/
noncomputable abbrev eBi (x : ℝ) : ℝ := envBi Airy.Ai Airy.Bi airyC x

theorem continuous_airyAi : Continuous Airy.Ai :=
  continuous_iff_continuousAt.2 fun x => (Airy.hasDerivAt_Ai x).continuousAt
theorem continuous_airyBi : Continuous Airy.Bi :=
  continuous_iff_continuousAt.2 fun x => (Airy.hasDerivAt_Bi x).continuousAt
theorem continuous_airyAiD : Continuous Airy.AiD :=
  continuous_iff_continuousAt.2 fun x => (Airy.hasDerivAt_AiD x).continuousAt
theorem continuous_airyBiD : Continuous Airy.BiD :=
  continuous_iff_continuousAt.2 fun x => (Airy.hasDerivAt_BiD x).continuousAt

theorem continuous_eAi : Continuous eAi :=
  (envAi_envBi_continuous continuous_airyAi continuous_airyBi airyC_spec.1
    airyC_spec.2.2.2.2.le).1
theorem continuous_eBi : Continuous eBi :=
  (envAi_envBi_continuous continuous_airyAi continuous_airyBi airyC_spec.1
    airyC_spec.2.2.2.2.le).2

/-- `Ai > 0` on `[−1, ∞)`: the phase `θ` (9.8.1–9.8.2) stays in `(0, π/2)` there, since `Bi ≠ 0`. -/
theorem airyAi_pos_of_ge {x : ℝ} (hx : -1 ≤ x) : 0 < Airy.Ai x := by
  rcases le_or_gt 0 x with h | h
  · exact airyAi_pos_of_nonneg h
  have hθ : airyTheta x < π / 2 := by
    by_contra hc
    push Not at hc
    obtain ⟨y, hy, hyθ⟩ := intermediate_value_Icc' h.le continuous_airyTheta.continuousOn
      ⟨by rw [airyTheta_zero]; linarith [Real.pi_pos], hc⟩
    have := dlmf_9_8_2 y
    rw [hyθ, Real.cos_pi_div_two, mul_zero] at this
    exact (airyBi_pos_of_ge (hx.trans hy.1)).ne' this
  rw [dlmf_9_8_1]
  exact mul_pos (airyM_pos x) (Real.sin_pos_of_pos_of_lt_pi (airyTheta_pos x)
    (by linarith [Real.pi_pos]))

theorem airyC_ge : -1 ≤ airyC := by linarith [airyC_gt]

theorem airyAi_pos_of_ge_c {x : ℝ} (hx : airyC ≤ x) : 0 < Airy.Ai x :=
  airyAi_pos_of_ge (airyC_ge.trans hx)

theorem airyBi_pos_of_ge_c {x : ℝ} (hx : airyC ≤ x) : 0 < Airy.Bi x :=
  airyBi_pos_of_ge (airyC_ge.trans hx)

/-- `Ai ≤ Bi` on `[c, ∞)` (`Ai − Bi` decreases on `[−1/2, ∞)`). -/
theorem airyAi_le_Bi {x : ℝ} (hx : airyC ≤ x) : Airy.Ai x ≤ Airy.Bi x := by
  have hc : (-1 / 2 : ℝ) ≤ airyC := by linarith [airyC_gt]
  have := airyAi_sub_Bi_strictAntiOn.antitoneOn (show airyC ∈ Ici (-1 / 2 : ℝ) from hc)
    (show x ∈ Ici (-1 / 2 : ℝ) from hc.trans hx) hx
  simp only [airyC_spec.1, sub_self] at this
  linarith

theorem eAi_of_le {x : ℝ} (hx : x ≤ airyC) : eAi x = airyM x := by
  simp [eAi, envAi, hx, airyM]

theorem eBi_of_le {x : ℝ} (hx : x ≤ airyC) : eBi x = airyM x := by
  simp [eBi, envBi, hx, airyM]

theorem eAi_of_gt {x : ℝ} (hx : airyC < x) : eAi x = Real.sqrt 2 * Airy.Ai x := by
  simp [eAi, envAi, not_le.2 hx]

theorem eBi_of_gt {x : ℝ} (hx : airyC < x) : eBi x = Real.sqrt 2 * Airy.Bi x := by
  simp [eBi, envBi, not_le.2 hx]

theorem eAi_pos (x : ℝ) : 0 < eAi x := by
  rcases le_or_gt x airyC with h | h
  · rw [eAi_of_le h]; exact airyM_pos x
  · rw [eAi_of_gt h]; exact mul_pos (by positivity) (airyAi_pos_of_ge_c h.le)

theorem eBi_pos (x : ℝ) : 0 < eBi x := by
  rcases le_or_gt x airyC with h | h
  · rw [eBi_of_le h]; exact airyM_pos x
  · rw [eBi_of_gt h]; exact mul_pos (by positivity) (airyBi_pos_of_ge_c h.le)

theorem one_le_sqrt_two : (1 : ℝ) ≤ Real.sqrt 2 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)

theorem abs_Ai_le_eAi (x : ℝ) : |Airy.Ai x| ≤ eAi x := by
  rcases le_or_gt x airyC with h | h
  · exact (abs_le_envAi h).1
  · rw [eAi_of_gt h, abs_of_pos (airyAi_pos_of_ge_c h.le)]
    exact le_mul_of_one_le_left (airyAi_pos_of_ge_c h.le).le one_le_sqrt_two

theorem abs_Bi_le_eBi (x : ℝ) : |Airy.Bi x| ≤ eBi x := by
  rcases le_or_gt x airyC with h | h
  · exact (abs_le_envAi h).2
  · rw [eBi_of_gt h, abs_of_pos (airyBi_pos_of_ge_c h.le)]
    exact le_mul_of_one_le_left (airyBi_pos_of_ge_c h.le).le one_le_sqrt_two

theorem eAi_le_eBi (x : ℝ) : eAi x ≤ eBi x := by
  rcases le_or_gt x airyC with h | h
  · rw [eAi_of_le h, eBi_of_le h]
  · rw [eAi_of_gt h, eBi_of_gt h]
    exact mul_le_mul_of_nonneg_left (airyAi_le_Bi h.le) (by positivity)

theorem abs_Ai_le_eBi (x : ℝ) : |Airy.Ai x| ≤ eBi x := (abs_Ai_le_eAi x).trans (eAi_le_eBi x)

/-- `Bi/Ai` increases on `[c, ∞)`: its derivative is `1/(π Ai²)` (Wronskian 9.2.7). -/
theorem airyBi_div_Ai_monotoneOn : MonotoneOn (fun x => Airy.Bi x / Airy.Ai x) (Ici airyC) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
  · exact (continuous_airyBi.continuousOn.div continuous_airyAi.continuousOn
      fun x hx => (airyAi_pos_of_ge_c hx).ne')
  · intro x hx
    rw [interior_Ici] at hx
    exact ((Airy.hasDerivAt_Bi x).div (Airy.hasDerivAt_Ai x)
      (airyAi_pos_of_ge_c hx.le).ne').differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hd : HasDerivAt (fun y => Airy.Bi y / Airy.Ai y)
        ((Airy.BiD x * Airy.Ai x - Airy.Bi x * Airy.AiD x) / Airy.Ai x ^ 2) x :=
      (Airy.hasDerivAt_Bi x).div (Airy.hasDerivAt_Ai x) (airyAi_pos_of_ge_c hx.le).ne'
    rw [hd.deriv]
    have hw := Airy.wronskian_Ai_Bi x
    have hp : 0 < 1 / Real.pi := one_div_pos.2 Real.pi_pos
    exact div_nonneg (by linarith) (sq_nonneg _)

/-- **The ratio `env Bi / env Ai` is nondecreasing**: `x ≤ y ⇒ eBi(x) eAi(y) ≤ eAi(x) eBi(y)`. -/
theorem eBi_mul_eAi_le {x y : ℝ} (hxy : x ≤ y) : eBi x * eAi y ≤ eAi x * eBi y := by
  rcases le_or_gt x airyC with hx | hx
  · rw [eAi_of_le hx, eBi_of_le hx]
    exact mul_le_mul_of_nonneg_left (eAi_le_eBi y) (airyM_pos x).le
  · have hy : airyC < y := hx.trans_le hxy
    rw [eAi_of_gt hx, eBi_of_gt hx, eAi_of_gt hy, eBi_of_gt hy]
    have hm := airyBi_div_Ai_monotoneOn (show x ∈ Ici airyC from hx.le)
      (show y ∈ Ici airyC from hy.le) hxy
    have ha := airyAi_pos_of_ge_c hx.le
    have hb := airyAi_pos_of_ge_c hy.le
    simp only at hm
    rw [div_le_div_iff₀ ha hb] at hm
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-! ### Olver's `λ`: `env Ai · env Bi ≤ λ |x|^{−1/2}` -/

theorem airyM_sq_le {x : ℝ} (hx : x < 0) : airyM x ^ 2 ≤ 1 / (π * Real.sqrt (-x)) := by
  have h := (dlmf_9_8_20 hx 1).1
  simp only [pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, mul_zero, div_one] at h
  have h0 : airyMCoeff 0 = 1 := by simp [airyMCoeff]
  rw [h0] at h
  linarith

theorem airyN_sq_ge {x : ℝ} (hx : x < 0) : Real.sqrt (-x) / π ≤ airyN x ^ 2 := by
  have h := (dlmf_9_8_21 hx le_rfl).1
  have h0 : airyMCoeff 0 = 1 := by simp [airyMCoeff]
  simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, mul_zero,
    add_zero, sub_zero, div_one, pow_zero, h0, mul_one] at h
  norm_num at h
  linarith

/-- On `x < 0`: `√|x| (Ai² + Bi²) ≤ 1/π`. -/
theorem sqrt_mul_airyM_sq_le {x : ℝ} (hx : x < 0) : Real.sqrt (-x) * airyM x ^ 2 ≤ 1 / π := by
  have hs : 0 < Real.sqrt (-x) := Real.sqrt_pos.2 (by linarith)
  have := airyM_sq_le hx
  rw [le_div_iff₀ (by positivity)] at this
  rw [le_div_iff₀ Real.pi_pos]
  nlinarith

theorem eAi_mul_eBi_le_M_sq (x : ℝ) : eAi x * eBi x ≤ airyM x ^ 2 := by
  rcases le_or_gt x airyC with h | h
  · rw [eAi_of_le h, eBi_of_le h]; ring_nf; exact le_rfl
  · rw [eAi_of_gt h, eBi_of_gt h, airyM, Real.sq_sqrt (by positivity)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sq_nonneg (Airy.Ai x - Airy.Bi x)]

/-- **Olver's `λ`**: `env Ai(x) env Bi(x) |x|^{1/2} ≤ λ` for all real `x`. -/
theorem exists_eAi_mul_eBi_le : ∃ L : ℝ, 0 < L ∧ ∀ x : ℝ,
    eAi x * eBi x * Real.sqrt |x| ≤ L := by
  -- `[0, 1]`
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_eAi.mul continuous_eBi).continuousOn (s := Icc (0 : ℝ) 1))
  -- `x ≥ 1`
  set K := |(airyChi (7 / 6) + 1) * (5 / 72)| with hK
  refine ⟨max (1 / π) (max |B₀| ((1 + 3 / 2 * K) / π)) + 1, by positivity, fun x => ?_⟩
  have hL1 : 1 / π ≤ max (1 / π) (max |B₀| ((1 + 3 / 2 * K) / π)) := le_max_left _ _
  have hL2 : |B₀| ≤ max (1 / π) (max |B₀| ((1 + 3 / 2 * K) / π)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hL3 : (1 + 3 / 2 * K) / π ≤ max (1 / π) (max |B₀| ((1 + 3 / 2 * K) / π)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
  rcases lt_or_ge x 0 with h0 | h0
  · rw [abs_of_neg h0]
    have := eAi_mul_eBi_le_M_sq x
    have hs := Real.sqrt_nonneg (-x)
    calc eAi x * eBi x * Real.sqrt (-x) ≤ Real.sqrt (-x) * airyM x ^ 2 := by nlinarith
      _ ≤ 1 / π := sqrt_mul_airyM_sq_le h0
      _ ≤ _ := hL1
  rw [abs_of_nonneg h0]
  have hc : airyC < x := by linarith [airyC_lt]
  rcases le_or_gt x 1 with h1 | h1
  · have hb := hB₀ x ⟨h0, h1⟩
    rw [Real.norm_eq_abs] at hb
    have hs1 : Real.sqrt x ≤ 1 := by rw [Real.sqrt_le_one]; exact h1
    have hp : 0 ≤ eAi x * eBi x := (mul_pos (eAi_pos x) (eBi_pos x)).le
    calc eAi x * eBi x * Real.sqrt x ≤ eAi x * eBi x * 1 :=
          mul_le_mul_of_nonneg_left hs1 hp
      _ ≤ |B₀| := by rw [mul_one]; exact (le_abs_self _).trans (hb.trans (le_abs_self _))
      _ ≤ _ := hL2
  · -- 9.7.15–9.7.16
    have hxp : 0 < x := by linarith
    rw [eAi_of_gt hc, eBi_of_gt hc]
    obtain ⟨hA0, hA⟩ := dlmf_9_7_15_Ai hxp
    have hB := dlmf_9_7_16_Bi hxp
    have hξ : 2 / 3 ≤ airyXi x := by
      unfold airyXi
      have : (1 : ℝ) ≤ x ^ (3 / 2 : ℝ) := Real.one_le_rpow h1.le (by norm_num)
      linarith
    have hξp : 0 < airyXi x := by linarith
    have hx4 : 0 < x ^ (1 / 4 : ℝ) := by positivity
    have hx44 : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = Real.sqrt x := by
      rw [← Real.rpow_add hxp, Real.sqrt_eq_rpow]; norm_num
    have hsπ : Real.sqrt π * Real.sqrt π = π := Real.mul_self_sqrt Real.pi_pos.le
    have hee : Real.exp (-airyXi x) * Real.exp (airyXi x) = 1 := by
      rw [← Real.exp_add]; simp
    have hfac : 1 + (airyChi (7 / 6) + 1) * (5 / (72 * airyXi x)) ≤ 1 + 3 / 2 * K := by
      have : (airyChi (7 / 6) + 1) * (5 / (72 * airyXi x)) =
          ((airyChi (7 / 6) + 1) * (5 / 72)) / airyXi x := by field_simp
      rw [this]
      have h2 := le_abs_self ((airyChi (7 / 6) + 1) * (5 / 72))
      rw [← hK] at h2
      have hK0 : 0 ≤ K := abs_nonneg _
      have h3 : K / airyXi x ≤ 3 / 2 * K := by
        rw [div_le_iff₀ hξp]; nlinarith
      have h4 : ((airyChi (7 / 6) + 1) * (5 / 72)) / airyXi x ≤ K / airyXi x :=
        div_le_div_of_nonneg_right h2 hξp.le
      linarith
    have hBi0 : 0 ≤ Airy.Bi x := (airyBi_pos_of_ge_c hc.le).le
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hxp
    -- `2 Ai Bi √x ≤ 2 · e^{−ξ}/(2√π x^{1/4}) · e^{ξ}/(√π x^{1/4}) · (1 + ⋯) · √x`
    have hAB : Airy.Ai x * Airy.Bi x ≤ airyAiPref x * (Real.exp (airyXi x) /
        (Real.sqrt π * x ^ (1 / 4 : ℝ)) * (1 + (airyChi (7 / 6) + 1) * (5 / (72 * airyXi x)))) :=
      mul_le_mul hA hB hBi0 (hA0.trans hA)
    have hprod : airyAiPref x * (Real.exp (airyXi x) / (Real.sqrt π * x ^ (1 / 4 : ℝ))) *
        Real.sqrt x = 1 / (2 * π) := by
      unfold airyAiPref
      have e : Real.exp (-airyXi x) / (2 * Real.sqrt π * x ^ (1 / 4 : ℝ)) *
          (Real.exp (airyXi x) / (Real.sqrt π * x ^ (1 / 4 : ℝ))) * Real.sqrt x =
          (Real.exp (-airyXi x) * Real.exp (airyXi x)) * Real.sqrt x /
            (2 * (Real.sqrt π * Real.sqrt π) * (x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ))) := by ring
      rw [e, hee, hsπ, hx44]
      field_simp
    have hpos : 0 ≤ airyAiPref x * (Real.exp (airyXi x) / (Real.sqrt π * x ^ (1 / 4 : ℝ))) := by
      unfold airyAiPref; positivity
    have hAB' : Airy.Ai x * Airy.Bi x ≤ airyAiPref x * (Real.exp (airyXi x) /
        (Real.sqrt π * x ^ (1 / 4 : ℝ))) * (1 + 3 / 2 * K) := by
      refine hAB.trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hfac hpos
    calc Real.sqrt 2 * Airy.Ai x * (Real.sqrt 2 * Airy.Bi x) * Real.sqrt x
        = 2 * (Airy.Ai x * Airy.Bi x) * Real.sqrt x := by
          linear_combination (Airy.Ai x * Airy.Bi x * Real.sqrt x) * hs2
      _ ≤ 2 * (airyAiPref x * (Real.exp (airyXi x) / (Real.sqrt π * x ^ (1 / 4 : ℝ))) *
          (1 + 3 / 2 * K)) * Real.sqrt x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAB' two_pos.le)
            (Real.sqrt_nonneg _)
      _ = (1 + 3 / 2 * K) / π := by
          rw [show 2 * (airyAiPref x * (Real.exp (airyXi x) / (Real.sqrt π * x ^ (1 / 4 : ℝ))) *
            (1 + 3 / 2 * K)) * Real.sqrt x = 2 * (1 + 3 / 2 * K) *
            (airyAiPref x * (Real.exp (airyXi x) / (Real.sqrt π * x ^ (1 / 4 : ℝ))) *
              Real.sqrt x) by ring, hprod]
          field_simp
      _ ≤ _ := hL3

/-! ### From `env` bounds to the form 2.8.15–2.8.16 -/

theorem airyM_mul_airyN_le {x : ℝ} (hx : x ≤ 0) : airyM x * airyN x ≤ airyM 0 * airyN 0 :=
  airyM_mul_airyN_strictMono.monotone hx

/-- `sin θ` and `sin ϕ` cannot both be small: `sin²θ + sin²ϕ ≥ ½ sin²(θ − ϕ)`. -/
theorem sin_sq_add_sin_sq_ge (θ ϕ : ℝ) :
    Real.sin (θ - ϕ) ^ 2 / 2 ≤ Real.sin θ ^ 2 + Real.sin ϕ ^ 2 := by
  rw [Real.sin_sub]
  nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq ϕ,
    sq_nonneg (Real.sin θ * Real.sin ϕ + Real.cos θ * Real.cos ϕ),
    sq_nonneg (Real.sin θ - Real.sin ϕ), sq_nonneg (Real.sin θ + Real.sin ϕ),
    sq_nonneg (Real.sin θ * Real.cos ϕ + Real.cos θ * Real.sin ϕ)]

theorem cos_sq_add_cos_sq_ge (θ ϕ : ℝ) :
    Real.sin (θ - ϕ) ^ 2 / 2 ≤ Real.cos θ ^ 2 + Real.cos ϕ ^ 2 := by
  rw [Real.sin_sub]
  nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq ϕ,
    sq_nonneg (Real.sin θ * Real.sin ϕ + Real.cos θ * Real.cos ϕ),
    sq_nonneg (Real.cos θ - Real.cos ϕ), sq_nonneg (Real.cos θ + Real.cos ϕ),
    sq_nonneg (Real.sin θ * Real.cos ϕ + Real.cos θ * Real.sin ϕ)]

/-- The constant `s₀ = 1/(π M(0) N(0))`: `|sin(θ − ϕ)| ≥ s₀` on `x ≤ 0`. -/
noncomputable def airyS0 : ℝ := 1 / (π * (airyM 0 * airyN 0))

theorem airyS0_pos : 0 < airyS0 := by
  unfold airyS0; have := airyM_pos 0; have := airyN_pos 0; positivity

theorem airyS0_le_sin {x : ℝ} (hx : x ≤ 0) : airyS0 ≤ Real.sin (airyTheta x - airyPhi x) := by
  have h := dlmf_9_8_13 x
  have hM := airyM_pos x
  have hN := airyN_pos x
  have hs : Real.sin (airyTheta x - airyPhi x) = 1 / (π * (airyM x * airyN x)) := by
    rw [eq_div_iff (by positivity)]
    have hπ : π * π⁻¹ = 1 := mul_inv_cancel₀ Real.pi_ne_zero
    linear_combination π * h + hπ
  rw [hs, airyS0]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (airyM_mul_airyN_le hx) Real.pi_pos.le)

/-- On `x ≤ c`: `M/N ≤ 2` (from 9.8.20–9.8.21, `|c| > 1/3`). -/
theorem airyM_le_two_mul_N {x : ℝ} (hx : x ≤ airyC) : airyM x ≤ 2 * airyN x := by
  have hx0 : x < 0 := by linarith [airyC_lt]
  have h1 := airyM_sq_le hx0
  have h2 := airyN_sq_ge hx0
  have hs : 0 < Real.sqrt (-x) := Real.sqrt_pos.2 (by linarith)
  have hss : Real.sqrt (-x) * Real.sqrt (-x) = -x := Real.mul_self_sqrt (by linarith)
  have hx3 : (1 : ℝ) / 3 ≤ -x := by linarith [airyC_lt]
  have hM := airyM_pos x
  have hN := airyN_pos x
  -- `M² ≤ 1/(π√|x|) ≤ 4√|x|/π ≤ 4N²`
  have : airyM x ^ 2 ≤ (2 * airyN x) ^ 2 := by
    have e1 : 1 / (π * Real.sqrt (-x)) ≤ 4 * (Real.sqrt (-x) / π) := by
      rw [div_le_iff₀ (by positivity)]
      field_simp
      nlinarith
    nlinarith
  exact (pow_le_pow_iff_left₀ hM.le (by positivity) two_ne_zero).1 this

/-- The constant of `exists_decomp_Ai`. -/
noncomputable def decompC : ℝ := max (Real.sqrt 2) (8 / airyS0 ^ 2)

/-- **From `env Ai` to the form 2.8.15**: `|ε| ≤ K env Ai(x)` ⇒ `ε = Ai(x)η₁ + Ai′(x)η₂` with
`|η₁|, |η₂| ≤ C K`. -/
theorem exists_decomp_Ai {x ε K : ℝ} (h : |ε| ≤ K * eAi x) :
    ∃ η₁ η₂ : ℝ, ε = Airy.Ai x * η₁ + Airy.AiD x * η₂ ∧ |η₁| ≤ decompC * K ∧
      |η₂| ≤ decompC * K := by
  have hK : 0 ≤ K := by
    by_contra hc; push Not at hc
    have := mul_neg_of_neg_of_pos hc (eAi_pos x); linarith [abs_nonneg ε]
  have hC1 : Real.sqrt 2 ≤ decompC := le_max_left _ _
  have hC2 : 8 / airyS0 ^ 2 ≤ decompC := le_max_right _ _
  have hs0 := airyS0_pos
  rcases le_or_gt x airyC with hx | hx
  · -- `x ≤ c`: weights `w = M²/N²`
    rw [eAi_of_le hx] at h
    have hM := airyM_pos x
    have hN := airyN_pos x
    set s := Real.sin (airyTheta x - airyPhi x)
    have hs : airyS0 ≤ s := airyS0_le_sin (hx.trans (by linarith [airyC_lt]))
    set a := Real.sin (airyTheta x)
    set b := Real.sin (airyPhi x)
    have hab : s ^ 2 / 2 ≤ a ^ 2 + b ^ 2 := sin_sq_add_sin_sq_ge _ _
    have hA : Airy.Ai x = airyM x * a := dlmf_9_8_1 x
    have hAD : Airy.AiD x = airyN x * b := dlmf_9_8_5 x
    have hs' : 0 < s := hs0.trans_le hs
    have hD : 0 < a ^ 2 + b ^ 2 := lt_of_lt_of_le (by positivity) hab
    refine ⟨ε * a / (airyM x * (a ^ 2 + b ^ 2)), ε * b / (airyN x * (a ^ 2 + b ^ 2)), ?_, ?_, ?_⟩
    · rw [hA, hAD]; field_simp
    · have ha1 : |a| ≤ 1 := Real.abs_sin_le_one _
      have hd : airyS0 ^ 2 / 2 ≤ a ^ 2 + b ^ 2 := le_trans (by gcongr) hab
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hM hD)]
      rw [div_le_iff₀ (mul_pos hM hD)]
      calc |ε| * |a| ≤ K * airyM x * 1 := mul_le_mul h ha1 (abs_nonneg _) (by positivity)
        _ ≤ decompC * K * (airyM x * (a ^ 2 + b ^ 2)) := by
          have : 2 / airyS0 ^ 2 * (a ^ 2 + b ^ 2) ≥ 1 := by
            rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
          have h8 : 2 / airyS0 ^ 2 ≤ decompC :=
            le_trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)) hC2
          have e : 1 ≤ decompC * (a ^ 2 + b ^ 2) :=
            le_trans this.le (mul_le_mul_of_nonneg_right h8 hD.le)
          calc K * airyM x * 1 ≤ K * airyM x * (decompC * (a ^ 2 + b ^ 2)) :=
                mul_le_mul_of_nonneg_left e (by positivity)
            _ = _ := by ring
    · have hb1 : |b| ≤ 1 := Real.abs_sin_le_one _
      have hd : airyS0 ^ 2 / 2 ≤ a ^ 2 + b ^ 2 := le_trans (by gcongr) hab
      have hMN := airyM_le_two_mul_N hx
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hN hD)]
      rw [div_le_iff₀ (mul_pos hN hD)]
      calc |ε| * |b| ≤ K * airyM x * 1 := mul_le_mul h hb1 (abs_nonneg _) (by positivity)
        _ ≤ K * (2 * airyN x) := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hMN hK
        _ ≤ decompC * K * (airyN x * (a ^ 2 + b ^ 2)) := by
          have : 4 / airyS0 ^ 2 * (a ^ 2 + b ^ 2) ≥ 2 := by
            rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
          have h8 : 4 / airyS0 ^ 2 ≤ decompC :=
            le_trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)) hC2
          have e : 2 ≤ decompC * (a ^ 2 + b ^ 2) :=
            le_trans this.le (mul_le_mul_of_nonneg_right h8 hD.le)
          calc K * (2 * airyN x) ≤ K * airyN x * (decompC * (a ^ 2 + b ^ 2)) := by
                rw [show K * (2 * airyN x) = K * airyN x * 2 by ring]
                exact mul_le_mul_of_nonneg_left e (by positivity)
            _ = _ := by ring
  · -- `x > c`: `η₁ = ε / Ai`
    have hA := airyAi_pos_of_ge_c hx.le
    rw [eAi_of_gt hx] at h
    refine ⟨ε / Airy.Ai x, 0, by rw [mul_zero, add_zero]; field_simp, ?_, by
      simp only [abs_zero]; exact mul_nonneg (le_trans (Real.sqrt_nonneg _) hC1) hK⟩
    rw [abs_div, abs_of_pos hA, div_le_iff₀ hA]
    calc |ε| ≤ K * (Real.sqrt 2 * Airy.Ai x) := h
      _ = Real.sqrt 2 * K * Airy.Ai x := by ring
      _ ≤ decompC * K * Airy.Ai x := by gcongr

/-- **From `env Bi` to the form 2.8.16**. -/
theorem exists_decomp_Bi {x ε K : ℝ} (h : |ε| ≤ K * eBi x) :
    ∃ η₁ η₂ : ℝ, ε = Airy.Bi x * η₁ + Airy.BiD x * η₂ ∧ |η₁| ≤ decompC * K ∧
      |η₂| ≤ decompC * K := by
  have hK : 0 ≤ K := by
    by_contra hc; push Not at hc
    have := mul_neg_of_neg_of_pos hc (eBi_pos x); linarith [abs_nonneg ε]
  have hC1 : Real.sqrt 2 ≤ decompC := le_max_left _ _
  have hC2 : 8 / airyS0 ^ 2 ≤ decompC := le_max_right _ _
  have hs0 := airyS0_pos
  rcases le_or_gt x airyC with hx | hx
  · rw [eBi_of_le hx] at h
    have hM := airyM_pos x
    have hN := airyN_pos x
    set s := Real.sin (airyTheta x - airyPhi x)
    have hs : airyS0 ≤ s := airyS0_le_sin (hx.trans (by linarith [airyC_lt]))
    set a := Real.cos (airyTheta x)
    set b := Real.cos (airyPhi x)
    have hab : s ^ 2 / 2 ≤ a ^ 2 + b ^ 2 := cos_sq_add_cos_sq_ge _ _
    have hA : Airy.Bi x = airyM x * a := dlmf_9_8_2 x
    have hAD : Airy.BiD x = airyN x * b := dlmf_9_8_6 x
    have hs' : 0 < s := hs0.trans_le hs
    have hD : 0 < a ^ 2 + b ^ 2 := lt_of_lt_of_le (by positivity) hab
    refine ⟨ε * a / (airyM x * (a ^ 2 + b ^ 2)), ε * b / (airyN x * (a ^ 2 + b ^ 2)), ?_, ?_, ?_⟩
    · rw [hA, hAD]; field_simp
    · have ha1 : |a| ≤ 1 := Real.abs_cos_le_one _
      have hd : airyS0 ^ 2 / 2 ≤ a ^ 2 + b ^ 2 := le_trans (by gcongr) hab
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hM hD)]
      rw [div_le_iff₀ (mul_pos hM hD)]
      calc |ε| * |a| ≤ K * airyM x * 1 := mul_le_mul h ha1 (abs_nonneg _) (by positivity)
        _ ≤ decompC * K * (airyM x * (a ^ 2 + b ^ 2)) := by
          have : 2 / airyS0 ^ 2 * (a ^ 2 + b ^ 2) ≥ 1 := by
            rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
          have h8 : 2 / airyS0 ^ 2 ≤ decompC :=
            le_trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)) hC2
          have e : 1 ≤ decompC * (a ^ 2 + b ^ 2) :=
            le_trans this.le (mul_le_mul_of_nonneg_right h8 hD.le)
          calc K * airyM x * 1 ≤ K * airyM x * (decompC * (a ^ 2 + b ^ 2)) :=
                mul_le_mul_of_nonneg_left e (by positivity)
            _ = _ := by ring
    · have hb1 : |b| ≤ 1 := Real.abs_cos_le_one _
      have hd : airyS0 ^ 2 / 2 ≤ a ^ 2 + b ^ 2 := le_trans (by gcongr) hab
      have hMN := airyM_le_two_mul_N hx
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hN hD)]
      rw [div_le_iff₀ (mul_pos hN hD)]
      calc |ε| * |b| ≤ K * airyM x * 1 := mul_le_mul h hb1 (abs_nonneg _) (by positivity)
        _ ≤ K * (2 * airyN x) := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hMN hK
        _ ≤ decompC * K * (airyN x * (a ^ 2 + b ^ 2)) := by
          have : 4 / airyS0 ^ 2 * (a ^ 2 + b ^ 2) ≥ 2 := by
            rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
          have h8 : 4 / airyS0 ^ 2 ≤ decompC :=
            le_trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)) hC2
          have e : 2 ≤ decompC * (a ^ 2 + b ^ 2) :=
            le_trans this.le (mul_le_mul_of_nonneg_right h8 hD.le)
          calc K * (2 * airyN x) ≤ K * airyN x * (decompC * (a ^ 2 + b ^ 2)) := by
                rw [show K * (2 * airyN x) = K * airyN x * 2 by ring]
                exact mul_le_mul_of_nonneg_left e (by positivity)
            _ = _ := by ring
  · have hA := airyBi_pos_of_ge_c hx.le
    rw [eBi_of_gt hx] at h
    refine ⟨ε / Airy.Bi x, 0, by rw [mul_zero, add_zero]; field_simp, ?_, by
      simp only [abs_zero]; exact mul_nonneg (le_trans (Real.sqrt_nonneg _) hC1) hK⟩
    rw [abs_div, abs_of_pos hA, div_le_iff₀ hA]
    calc |ε| ≤ K * (Real.sqrt 2 * Airy.Bi x) := h
      _ = Real.sqrt 2 * K * Airy.Bi x := by ring
      _ ≤ decompC * K * Airy.Bi x := by gcongr

end Azurite.DLMF
