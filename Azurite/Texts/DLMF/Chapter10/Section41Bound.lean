/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section40Prod
public import Azurite.Texts.DLMF.Chapter10.Section41Ray

@[expose] public section

/-!
# DLMF §10.41(ii), (iii): uniform expansions of `I_ν(νz)`, `K_ν(νz)`

10.41.3–10.41.6 uniformly for `|ph z| ≤ ½π − δ` (`dlmf_10_41_3`, …, `dlmf_10_41_6`), hence for `0 < z < ∞`; here
`η` (10.41.7) is `besselEta z`, `p = (1 + z²)^{−½}` (10.41.8), `U_k(p)`, `V_k(p)` are `debyeUC k p`, `debyeVC k p` (10.41.9).

`Y = (normalizing factor)·K_ν(νz)`, resp. `I_ν(νz)`, is compared with the truncated series along the ray through `z`
(`debye_compare`), starting at `z = ∞` for `K_ν` (where `Y → 1` by 10.40.2) and at `z = 0` for `I_ν`. There the limit of `Y`
is not that of the series; so `Y` is compared with `κ` times the series, and `κ = 1 + O(ν^{−n})` follows by letting
`z → +∞`, where `Y → 1` by 10.40.1.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### Bounds on the sector -/

theorem norm_debyeP_facts {δ : ℝ} (hδ : 0 < δ) {w : ℂ} (hwδ : |w.im| ≤ π / 2 - δ) :
    ‖(debyeQC w)⁻¹‖ ≤ 1 / √(Real.sin δ) ∧
    ‖(debyeQC w)⁻¹ * (1 - (debyeQC w)⁻¹ ^ 2)‖ ≤ 1 / √(Real.sin δ) ^ 3 * Real.exp (-|w.re|) := by
  have hπ := Real.pi_pos
  have hw : |w.im| < π / 2 := by linarith
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [abs_nonneg w.im])
  have hr : 0 < √(Real.sin δ) := Real.sqrt_pos.2 hs
  have hr2 : √(Real.sin δ) ^ 2 = Real.sin δ := Real.sq_sqrt hs.le
  obtain ⟨n1, _, _⟩ := debyeQC_ne hw
  obtain ⟨s1, _⟩ := debyeQC_sq hw
  have hge := norm_one_add_exp_ge hδ hwδ
  set ρ := Real.exp (2 * w.re) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hq0 : 0 < ‖debyeQC w‖ := norm_pos_iff.2 n1
  have hq2 : Real.sin δ * (1 + ρ) ≤ ‖debyeQC w‖ ^ 2 := by rw [← norm_pow, s1]; exact hge
  have h1 : √(Real.sin δ) ≤ ‖debyeQC w‖ := by
    refine le_of_sq_le_sq ?_ hq0.le
    rw [hr2]; nlinarith
  constructor
  · rw [norm_inv, ← one_div]; exact one_div_le_one_div_of_le hr h1
  · have e : (debyeQC w)⁻¹ * (1 - (debyeQC w)⁻¹ ^ 2) = cexp (2 * w) / debyeQC w ^ 3 := by
      rw [show cexp (2 * w) = debyeQC w ^ 2 - 1 by rw [s1]; ring]; field_simp
    have hn : ‖cexp (2 * w)‖ = ρ := by rw [norm_exp, hρ]; congr 1; simp
    rw [e, norm_div, norm_pow, hn, div_le_iff₀ (by positivity)]
    refine le_of_sq_le_sq ?_ (by positivity)
    have h6 : (Real.sin δ * (1 + ρ)) ^ 3 ≤ (‖debyeQC w‖ ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) hq2 3
    have hx : ρ ^ 2 ≤ Real.exp (-|w.re|) ^ 2 * (1 + ρ) ^ 3 := by
      have he2 : Real.exp (-|w.re|) ^ 2 = Real.exp (2 * -|w.re|) := by rw [← Real.exp_natCast_mul]; norm_num
      rw [he2]
      rcases le_total 0 w.re with h | h
      · rw [abs_of_nonneg h, show 2 * -w.re = -(2 * w.re) by ring, Real.exp_neg, ← hρ,
          inv_mul_eq_div, le_div_iff₀ hρ0]
        nlinarith [sq_nonneg ρ, pow_pos hρ0 3]
      · rw [abs_of_nonpos h, neg_neg, ← hρ]
        nlinarith [sq_nonneg ρ, pow_pos hρ0 3, pow_pos hρ0 4]
    have e2 : (1 / √(Real.sin δ) ^ 3 * Real.exp (-|w.re|) * ‖debyeQC w‖ ^ 3) ^ 2 =
        Real.exp (-|w.re|) ^ 2 * (‖debyeQC w‖ ^ 2) ^ 3 / Real.sin δ ^ 3 := by
      have e3 : Real.sin δ ^ 3 = √(Real.sin δ) ^ 6 := by
        rw [show √(Real.sin δ) ^ 6 = (√(Real.sin δ) ^ 2) ^ 3 by ring, hr2]
      rw [e3]; field_simp
    rw [e2, le_div_iff₀ (by positivity)]
    calc ρ ^ 2 * Real.sin δ ^ 3 ≤ Real.exp (-|w.re|) ^ 2 * (1 + ρ) ^ 3 * Real.sin δ ^ 3 := by gcongr
      _ = Real.exp (-|w.re|) ^ 2 * (Real.sin δ * (1 + ρ)) ^ 3 := by ring
      _ ≤ _ := by gcongr

theorem continuous_debyeUCD (k : ℕ) : Continuous (debyeUCD k) := Polynomial.continuous _

theorem continuous_debyeUC (k : ℕ) : Continuous (debyeUC k) := Polynomial.continuous _

theorem continuous_debyeHC : Continuous debyeHC := by unfold debyeHC; fun_prop

theorem exists_bound_ball {f : ℂ → ℂ} (hf : Continuous f) (B : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ p : ℂ, ‖p‖ ≤ B → ‖f p‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) B).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun p hp => (hM p (by simpa using hp)).trans (le_max_left _ _)⟩

/-- `T` and `dT/dη` are bounded for `|p| ≤ B`, `ν ≥ 1`. -/
theorem exists_debyeTC_bound (n : ℕ) (B : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (σ : ℂ) (ν : ℝ) (p : ℂ), ‖σ‖ = 1 → 1 ≤ ν → ‖p‖ ≤ B →
    ‖debyeTC σ n ν p‖ ≤ M ∧ ‖debyeT1C σ n ν p‖ ≤ M := by
  choose M hM0 hM using fun k => exists_bound_ball (continuous_debyeUC k) B
  choose M' hM0' hM' using fun k => exists_bound_ball ((continuous_debyeUCD k).mul continuous_debyeHC) B
  have key : ∀ (σ : ℂ) (ν : ℝ) (k : ℕ) (x : ℂ), ‖σ‖ = 1 → 1 ≤ ν → ‖(-σ) ^ k * x / (ν : ℂ) ^ k‖ ≤ ‖x‖ :=
    fun σ ν k x hσ hν => by
      rw [norm_div, norm_mul, norm_pow, norm_neg, hσ, one_pow, one_mul, norm_pow, norm_real,
        Real.norm_of_nonneg (by linarith)]
      exact div_le_self (norm_nonneg _) (one_le_pow₀ hν)
  refine ⟨∑ k ∈ Finset.range n, (M k + M' k), Finset.sum_nonneg fun k _ => add_nonneg (hM0 k) (hM0' k),
    fun σ ν p hσ hν hp => ⟨?_, ?_⟩⟩
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (key σ ν k _ hσ hν).trans
      ((hM k p hp).trans (le_add_of_nonneg_right (hM0' k))))
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (key σ ν k _ hσ hν).trans
      ((hM' k p hp).trans (le_add_of_nonneg_left (hM0 k))))

/-! ### Comparison along a ray -/

theorem setIntegral_exp_neg_abs_ray (x₀ : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IntegrableOn (fun t => Real.exp (-|x₀ + σ * t|)) (Ioi 0) ∧ ∫ t in Ioi (0 : ℝ), Real.exp (-|x₀ + σ * t|) ≤ 2 := by
  obtain ⟨h1, h2⟩ := integral_exp_neg_abs_facts
  have key : Integrable (fun t => Real.exp (-|x₀ + σ * t|)) ∧ ∫ t, Real.exp (-|x₀ + σ * t|) = 2 := by
    rcases hσ with rfl | rfl
    · simp only [one_mul]
      exact ⟨h1.comp_add_left x₀, by rw [integral_add_left_eq_self (fun x => Real.exp (-|x|)) x₀, h2]⟩
    · have e : ∀ t : ℝ, x₀ + -1 * t = x₀ - t := fun t => by ring
      simp only [e]
      exact ⟨h1.comp_sub_left x₀, by rw [integral_sub_left_eq_self (fun x => Real.exp (-|x|)) volume x₀, h2]⟩
  refine ⟨key.1.integrableOn, ?_⟩
  rw [← key.2]
  exact setIntegral_le_integral key.1 (Eventually.of_forall fun t => (Real.exp_pos _).le)

/-- The Bessel solutions in the variable `w = ln z`: `u″ = ν²q²u` on the strip `|ℑw| < ½π`. -/
def IsDebyeSol (ν : ℝ) (u u1 : ℂ → ℂ) : Prop := ∀ w : ℂ, |w.im| < π / 2 →
  HasDerivAt u (u1 w) w ∧ HasDerivAt u1 ((ν : ℂ) ^ 2 * debyeQC w ^ 2 * u w) w

/-- **Comparison along a ray, with majorants**: if `Y − κT` and its `η`-derivative tend to `0` along the ray `w₀ + σt`,
and `a`, `f` majorize the coefficient `ψ dη` and the residual, the Volterra bound holds. -/
theorem debye_compare_raw {N : ℕ} {ν σ : ℝ} {u u1 : ℂ → ℂ} {c κ w₀ : ℂ} {a f : ℝ → ℝ} (hν0 : 0 < ν)
    (hσ : σ = 1 ∨ σ = -1) (hu : IsDebyeSol ν u u1) (hw : |w₀.im| < π / 2)
    (ha : Continuous a) (ha0 : ∀ t, 0 ≤ a t) (hai : IntegrableOn a (Ioi 0)) (hf0 : ∀ t, 0 ≤ f t) (hfi : IntegrableOn f (Ioi 0))
    (hab : ∀ t : ℝ, ‖1 / 4 * (1 - 5 * (debyeQC (w₀ + σ * t))⁻¹ ^ 2)‖ *
      ‖(debyeQC (w₀ + σ * t))⁻¹ * (1 - (debyeQC (w₀ + σ * t))⁻¹ ^ 2)‖ ≤ a t)
    (hfb : ∀ t : ℝ, ‖κ‖ * (2 * (‖debyeUCD (N + 1) (debyeQC (w₀ + σ * t))⁻¹‖ *
      ‖(debyeQC (w₀ + σ * t))⁻¹ * (1 - (debyeQC (w₀ + σ * t))⁻¹ ^ 2)‖) / ν ^ N) ≤ f t)
    (hR0 : Tendsto (fun t : ℝ => debyeYC σ c ν u (w₀ + σ * t) - κ * debyeTC σ (N + 1) ν (debyeQC (w₀ + σ * t))⁻¹)
      atTop (𝓝 0))
    (hG0 : Tendsto (fun t : ℝ => debyeY1C σ c ν u u1 (w₀ + σ * t) - κ * debyeT1C σ (N + 1) ν (debyeQC (w₀ + σ * t))⁻¹)
      atTop (𝓝 0)) :
    ‖debyeYC σ c ν u w₀ - κ * debyeTC σ (N + 1) ν (debyeQC w₀)⁻¹‖ ≤
      (∫ t in Ioi 0, f t) / ν * Real.exp ((∫ t in Ioi 0, a t) / ν) ∧
    ‖debyeY1C σ c ν u u1 w₀ - κ * debyeT1C σ (N + 1) ν (debyeQC w₀)⁻¹‖ ≤
      (∫ t in Ioi 0, a t) * ((∫ t in Ioi 0, f t) / ν * Real.exp ((∫ t in Ioi 0, a t) / ν)) + ∫ t in Ioi 0, f t := by
  have hνc : (ν : ℂ) ≠ 0 := ofReal_ne_zero.2 hν0.ne'
  have hσ2 : (σ : ℂ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσn : ‖(σ : ℂ)‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  set ω : ℝ → ℂ := fun t => w₀ + σ * t with hω
  have him : ∀ t, (ω t).im = w₀.im := fun t => by simp [hω]
  have hst' : ∀ t, |(ω t).im| < π / 2 := fun t => by rw [him]; exact hw
  have hωd : ∀ t, HasDerivAt ω σ t := fun t =>
    ((((hasDerivAt_id' t).ofReal_comp).const_mul (σ : ℂ)).const_add w₀).congr_deriv (by simp)
  have hωc : Continuous ω := by fun_prop
  have hω0 : ω 0 = w₀ := by simp [hω]
  set p : ℝ → ℂ := fun t => (debyeQC (ω t))⁻¹ with hp
  have hqc : Continuous fun t => debyeQC (ω t) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_debyeQC (hst' t)).1.continuousAt.comp hωc.continuousAt
  have hpc : Continuous p := hqc.inv₀ fun t => (debyeQC_ne (hst' t)).1
  set R : ℝ → ℂ := fun t => debyeYC σ c ν u (ω t) - κ * debyeTC σ (N + 1) ν (p t) with hR
  set G : ℝ → ℂ := fun t => σ * (debyeY1C σ c ν u u1 (ω t) - κ * debyeT1C σ (N + 1) ν (p t)) with hG
  set g : ℝ → ℂ := fun t => debyeQC (ω t) * debyePsiC (p t) * R t +
    κ * (2 * (-(σ : ℂ)) ^ N * (debyeUCD (N + 1) (p t) * (debyeQC (ω t) * debyeHC (p t))) / (ν : ℂ) ^ N) with hg
  have hRd : ∀ t, HasDerivAt R (debyeQC (ω t) * G t) t := fun t => by
    have h1 := (hasDerivAt_debyeYC (c := c) hσ2 (hst' t) (hu _ (hst' t)).1 (hu _ (hst' t)).2).1
    have h2 := (hasDerivAt_debyeTC (σ : ℂ) (N + 1) (ν : ℂ) (hst' t)).1
    exact ((h1.sub (h2.const_mul κ)).scomp t (hωd t)).congr_deriv (by rw [smul_eq_mul]; ring)
  have hGd : ∀ t, HasDerivAt G (2 * ν * debyeQC (ω t) * G t + g t) t := fun t => by
    have h1 := (hasDerivAt_debyeYC (c := c) hσ2 (hst' t) (hu _ (hst' t)).1 (hu _ (hst' t)).2).2
    have h2 := (hasDerivAt_debyeTC (σ : ℂ) (N + 1) (ν : ℂ) (hst' t)).2
    refine (((h1.sub (h2.const_mul κ)).scomp t (hωd t)).const_mul (σ : ℂ)).congr_deriv ?_
    rw [debyeC_residual hσ2 hνc, smul_eq_mul]
    simp only [hg, hG, hR]
    linear_combination (debyeQC (ω t) * debyePsiC (p t) * (debyeYC σ c ν u (ω t) - κ * debyeTC σ (N + 1) ν (p t)) +
      κ * (2 * (-(σ : ℂ)) ^ N * (debyeUCD (N + 1) (p t) * (debyeQC (ω t) * debyeHC (p t))) / (ν : ℂ) ^ N)) * hσ2 +
      (2 * σ * ν * debyeQC (ω t) * (debyeY1C σ c ν u u1 (ω t) - κ * debyeT1C σ (N + 1) ν (p t))) * hσ2
  have hRc : Continuous R := continuous_iff_continuousAt.2 fun t => (hRd t).continuousAt
  have hψc : Continuous debyePsiC := by unfold debyePsiC; exact (by fun_prop : Continuous fun p : ℂ => 1 / 4 * (1 - 5 * p ^ 2)).mul continuous_debyeHC
  have hgc : Continuous g := ((hqc.mul (hψc.comp hpc)).mul hRc).add (continuous_const.mul (((continuous_const.mul
    (((continuous_debyeUCD _).comp hpc).mul (hqc.mul (continuous_debyeHC.comp hpc))))).div_const _))
  have hqh : ∀ t, debyeQC (ω t) * debyeHC (p t) = -(p t * (1 - p t ^ 2)) := fun t => by
    have := (debyeQC_ne (hst' t)).1
    simp only [hp, debyeHC]; field_simp
  have hgb : ∀ t, ‖g t‖ ≤ a t * ‖R t‖ + f t := fun t => by
    have c1 : ‖debyeQC (ω t) * debyePsiC (p t)‖ ≤ a t := by
      rw [debyePsiC, show debyeQC (ω t) * (1 / 4 * (1 - 5 * p t ^ 2) * debyeHC (p t)) =
        1 / 4 * (1 - 5 * p t ^ 2) * (debyeQC (ω t) * debyeHC (p t)) by ring, hqh, norm_mul, norm_neg]
      exact hab t
    have c2 : ‖κ * (2 * (-(σ : ℂ)) ^ N * (debyeUCD (N + 1) (p t) * (debyeQC (ω t) * debyeHC (p t))) / (ν : ℂ) ^ N)‖ ≤ f t := by
      rw [hqh, norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_neg, norm_pow, norm_neg, hσn, one_pow, mul_one,
        RCLike.norm_ofNat, norm_pow, norm_real, Real.norm_of_nonneg hν0.le]
      exact hfb t
    refine (norm_add_le _ _).trans (add_le_add ?_ c2)
    rw [norm_mul]; gcongr
  have hG0' : Tendsto G atTop (𝓝 0) := by simpa using hG0.const_mul (σ : ℂ)
  have hv := debye_ray_volterra hν0 hqc (fun t => (debyeQC_re_pos (hst' t)).le) hRd hGd hgc ha ha0 hai hf0 hfi hgb hR0 hG0'
  have hG0n : ‖G 0‖ = ‖debyeY1C σ c ν u u1 w₀ - κ * debyeT1C σ (N + 1) ν (debyeQC w₀)⁻¹‖ := by
    simp only [hG, hp, hω0]; rw [norm_mul, hσn, one_mul]
  have hR0n : R 0 = debyeYC σ c ν u w₀ - κ * debyeTC σ (N + 1) ν (debyeQC w₀)⁻¹ := by simp only [hR, hp, hω0]
  rwa [hG0n, hR0n] at hv

/-- **Comparison**: if `Y − κT` and its `η`-derivative tend to `0` along the ray in the direction `σ`, then
`|Y − κT| ≤ |κ|K/ν^{N+1}`, `|Y₁ − κT₁| ≤ |κ|K/ν^N` (`N + 1` terms), uniformly for `|ph z| ≤ ½π − δ`, `ν ≥ 1`. -/
theorem debye_compare {δ : ℝ} (hδ : 0 < δ) (N : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (ν σ : ℝ) (u u1 : ℂ → ℂ) (c κ w₀ : ℂ), 1 ≤ ν →
    (σ = 1 ∨ σ = -1) → IsDebyeSol ν u u1 → |w₀.im| ≤ π / 2 - δ →
    Tendsto (fun t : ℝ => debyeYC σ c ν u (w₀ + σ * t) - κ * debyeTC σ (N + 1) ν (debyeQC (w₀ + σ * t))⁻¹) atTop (𝓝 0) →
    Tendsto (fun t : ℝ => debyeY1C σ c ν u u1 (w₀ + σ * t) - κ * debyeT1C σ (N + 1) ν (debyeQC (w₀ + σ * t))⁻¹)
      atTop (𝓝 0) →
    ‖debyeYC σ c ν u w₀ - κ * debyeTC σ (N + 1) ν (debyeQC w₀)⁻¹‖ ≤ ‖κ‖ * K / ν ^ (N + 1) ∧
    ‖debyeY1C σ c ν u u1 w₀ - κ * debyeT1C σ (N + 1) ν (debyeQC w₀)⁻¹‖ ≤ ‖κ‖ * K / ν ^ N := by
  set B := 1 / √(Real.sin δ) with hB
  set L := 1 / √(Real.sin δ) ^ 3 with hL
  have hB0 : 0 ≤ B := by positivity
  have hL0 : 0 ≤ L := by positivity
  obtain ⟨M, hM0, hM⟩ := exists_bound_ball (continuous_debyeUCD (N + 1)) B
  set a₀ := 1 / 4 * (1 + 5 * B ^ 2) * L with ha₀
  set f₀ := 2 * M * L with hf₀
  have ha0 : 0 ≤ a₀ := by positivity
  have hf0 : 0 ≤ f₀ := by positivity
  refine ⟨2 * f₀ * Real.exp (2 * a₀) + (2 * a₀ * (2 * f₀ * Real.exp (2 * a₀)) + 2 * f₀), by positivity,
    fun ν σ u u1 c κ w₀ hν hσ hu hw hR0 hG0 => ?_⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨i1, i2⟩ := setIntegral_exp_neg_abs_ray w₀.re hσ
  have hst : ∀ t : ℝ, |(w₀ + σ * t).im| ≤ π / 2 - δ := fun t => by
    rwa [show (w₀ + σ * t).im = w₀.im by simp]
  have hb := fun t => norm_debyeP_facts hδ (hst t)
  have hre : ∀ t : ℝ, (w₀ + σ * t).re = w₀.re + σ * t := fun t => by simp
  simp only [hre] at hb
  set e : ℝ → ℝ := fun t => Real.exp (-|w₀.re + σ * t|) with he
  have hv := debye_compare_raw (a := fun t => a₀ * e t) (f := fun t => ‖κ‖ * f₀ / ν ^ N * e t) (N := N) (κ := κ) (c := c) hν0 hσ hu
    (by linarith) (by simp only [he]; fun_prop) (fun t => mul_nonneg ha0 (Real.exp_pos _).le) (i1.const_mul _)
    (fun t => mul_nonneg (by positivity) (Real.exp_pos _).le) (i1.const_mul _) (fun t => ?_) (fun t => ?_) hR0 hG0
  rotate_left
  · obtain ⟨b1, b2⟩ := hb t
    have h5 : ‖1 - 5 * (debyeQC (w₀ + σ * t))⁻¹ ^ 2‖ ≤ 1 + 5 * B ^ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul, norm_pow, RCLike.norm_ofNat]; gcongr
    have h4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rw [norm_mul, h4, ha₀, mul_assoc (1 / 4 * (1 + 5 * B ^ 2))]
    gcongr
  · obtain ⟨b1, b2⟩ := hb t
    have := hM _ b1
    calc _ ≤ ‖κ‖ * (2 * (M * (L * e t)) / ν ^ N) := by gcongr
      _ = _ := by rw [hf₀]; ring
  rw [integral_const_mul, integral_const_mul] at hv
  set J := ∫ t in Ioi (0 : ℝ), e t with hJ
  have hJ0 : 0 ≤ J := setIntegral_nonneg measurableSet_Ioi fun t _ => (Real.exp_pos _).le
  have hA : a₀ * J / ν ≤ 2 * a₀ := by
    rw [div_le_iff₀ hν0]; nlinarith [mul_nonneg ha0 hJ0, mul_le_mul_of_nonneg_left i2 ha0]
  have hF : ‖κ‖ * f₀ / ν ^ N * J ≤ ‖κ‖ * (2 * f₀) / ν ^ N := by
    calc ‖κ‖ * f₀ / ν ^ N * J ≤ ‖κ‖ * f₀ / ν ^ N * 2 := by gcongr
      _ = _ := by ring
  have b1 : ‖debyeYC σ c ν u w₀ - κ * debyeTC σ (N + 1) ν (debyeQC w₀)⁻¹‖ ≤ ‖κ‖ * (2 * f₀ * Real.exp (2 * a₀)) / ν ^ (N + 1) := by
    refine hv.1.trans ?_
    calc ‖κ‖ * f₀ / ν ^ N * J / ν * Real.exp (a₀ * J / ν) ≤ ‖κ‖ * (2 * f₀) / ν ^ N / ν * Real.exp (2 * a₀) := by gcongr
      _ = _ := by rw [pow_succ]; field_simp
  have b2 : ‖debyeY1C σ c ν u u1 w₀ - κ * debyeT1C σ (N + 1) ν (debyeQC w₀)⁻¹‖ ≤ ‖κ‖ * (2 * a₀ * (2 * f₀ * Real.exp (2 * a₀)) + 2 * f₀) / ν ^ N := by
    refine hv.2.trans ?_
    have h1 : ‖κ‖ * f₀ / ν ^ N * J / ν * Real.exp (a₀ * J / ν) ≤ ‖κ‖ * (2 * f₀) / ν ^ N * Real.exp (2 * a₀) := by
      refine mul_le_mul ((div_le_self (by positivity) hν).trans hF) (Real.exp_le_exp.2 hA) (Real.exp_pos _).le (by positivity)
    calc a₀ * J * (‖κ‖ * f₀ / ν ^ N * J / ν * Real.exp (a₀ * J / ν)) + ‖κ‖ * f₀ / ν ^ N * J
        ≤ a₀ * 2 * (‖κ‖ * (2 * f₀) / ν ^ N * Real.exp (2 * a₀)) + ‖κ‖ * (2 * f₀) / ν ^ N := by gcongr
      _ = _ := by ring
  constructor
  · refine b1.trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · refine b2.trans ?_
    have h0 : 0 ≤ 2 * f₀ * Real.exp (2 * a₀) := by positivity
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h0) (norm_nonneg _)) (by positivity)

/-! ### Behaviour of the coordinates as `z → ∞` and `z → 0` -/

section Limits

variable {α : Type*} {l : Filter α} {ω : α → ℂ} {δ : ℝ}

theorem debye_log_eq {w : ℂ} (hw : |w.im| < π / 2) :
    debyeMC w * cexp (-(w / 2)) = cexp (log (debyeQC w * cexp (-w)) / 2) ∧
    log (1 + debyeQC w) - w = log ((1 + debyeQC w) * cexp (-w)) := by
  have hπ := Real.pi_pos
  obtain ⟨l1, u1⟩ := abs_lt.1 hw
  have hs := one_add_exp_mem_slit hw
  have h0 := slitPlane_ne_zero hs
  obtain ⟨n1, _, n3⟩ := debyeQC_ne hw
  have hre := debyeQC_re_pos hw
  have key : ∀ x : ℂ, 0 < x.re → log x - w = log (x * cexp (-w)) := fun x hx => by
    have hx0 : x ≠ 0 := fun e => by rw [e, zero_re] at hx; exact lt_irrefl _ hx
    have ha := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hx))
    have hi : (log x - w).im = arg x - w.im := by rw [sub_im, log_im]
    rw [← Complex.log_exp (x := log x - w) (by rw [hi]; linarith) (by rw [hi]; linarith), Complex.exp_sub,
      Complex.exp_log hx0, Complex.exp_neg, div_eq_mul_inv]
  constructor
  · rw [← key _ hre]
    have hL : log (debyeQC w) = log (1 + cexp (2 * w)) / 2 := by
      have hi : (log (1 + cexp (2 * w)) / 2).im = arg (1 + cexp (2 * w)) / 2 := by
        rw [show log (1 + cexp (2 * w)) / 2 = ((1 / 2 : ℝ) : ℂ) * log (1 + cexp (2 * w)) by push_cast; ring, im_ofReal_mul,
          log_im]; ring
      have h1 := neg_pi_lt_arg (1 + cexp (2 * w))
      have h2 := arg_le_pi (1 + cexp (2 * w))
      rw [← Complex.log_exp (x := log (1 + cexp (2 * w)) / 2) (by rw [hi]; linarith) (by rw [hi]; linarith), debyeQC,
        cpow_def_of_ne_zero h0]
      congr 2; ring
    rw [debyeMC, cpow_def_of_ne_zero h0, ← Complex.exp_add, hL]
    congr 1; ring
  · exact key _ (by rw [add_re, one_re]; linarith)

/-- As `z → ∞` in the sector: `q/z → 1`, `mz^{−½} → 1`, `η − z → 0`, `p → 0`. -/
theorem debye_limits_top (hδ : 0 < δ) (hω : ∀ x, |(ω x).im| ≤ π / 2 - δ) (hre : Tendsto (fun x => (ω x).re) l atTop) :
    Tendsto (fun x => debyeQC (ω x) * cexp (-ω x)) l (𝓝 1) ∧
    Tendsto (fun x => debyeMC (ω x) * cexp (-(ω x / 2))) l (𝓝 1) ∧
    Tendsto (fun x => debyeEtaC (ω x) - cexp (ω x)) l (𝓝 0) ∧
    Tendsto (fun x => (debyeQC (ω x))⁻¹) l (𝓝 0) := by
  have hπ := Real.pi_pos
  have hst : ∀ x, |(ω x).im| < π / 2 := fun x => by linarith [hω x]
  have hE : Tendsto (fun x => cexp (-ω x)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_exp, neg_re]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hre
  have hs : ∀ x, 0 < Real.sin δ := fun x => Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [abs_nonneg (ω x).im, hω x])
  -- `q − z = 1/(q + z)`
  have hd : Tendsto (fun x => debyeQC (ω x) - cexp (ω x)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb : ∀ x, ‖debyeQC (ω x) - cexp (ω x)‖ ≤ 1 / Real.sin δ * ‖cexp (-ω x)‖ := fun x => by
      have hq := debyeQC_re_pos (hst x)
      have hc := cos_ge_sin_of_abs_le hδ.le (hω x)
      have h1 : Real.sin δ * Real.exp (ω x).re ≤ ‖debyeQC (ω x) + cexp (ω x)‖ := by
        refine le_trans ?_ (re_le_norm _)
        rw [add_re, exp_re]
        nlinarith [mul_le_mul_of_nonneg_left hc (Real.exp_pos (ω x).re).le]
      have h2 : (debyeQC (ω x) - cexp (ω x)) * (debyeQC (ω x) + cexp (ω x)) = 1 := by
        have e : cexp (2 * ω x) = cexp (ω x) ^ 2 := by rw [← Complex.exp_natCast_mul]; norm_num
        have := (debyeQC_sq (hst x)).1
        rw [e] at this; linear_combination this
      have h3 := congrArg norm h2
      rw [norm_mul, norm_one] at h3
      have hp : 0 < Real.sin δ * Real.exp (ω x).re := mul_pos (hs x) (Real.exp_pos _)
      rw [eq_div_of_mul_eq (hp.trans_le h1).ne' h3]
      refine (one_div_le_one_div_of_le hp h1).trans (le_of_eq ?_)
      rw [norm_exp, neg_re, Real.exp_neg]; field_simp
    refine squeeze_zero (fun x => norm_nonneg _) hb ?_
    simpa using hE.norm.const_mul (1 / Real.sin δ)
  have l1 : Tendsto (fun x => debyeQC (ω x) * cexp (-ω x)) l (𝓝 1) := by
    have h := (hd.mul hE).add_const (1 : ℂ)
    rw [mul_zero, zero_add] at h
    refine h.congr fun x => ?_
    have : cexp (ω x) * cexp (-ω x) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    linear_combination -this
  have hlog : Tendsto log (𝓝 (1 : ℂ)) (𝓝 0) := by
    have := (continuousAt_clog (x := 1) (by simp)).tendsto; rwa [Complex.log_one] at this
  have l2 : Tendsto (fun x => debyeMC (ω x) * cexp (-(ω x / 2))) l (𝓝 1) := by
    have h := Complex.continuous_exp.tendsto 0 |>.comp (((hlog.comp l1).div_const 2).trans (by rw [zero_div]))
    rw [Complex.exp_zero] at h
    exact h.congr fun x => ((debye_log_eq (hst x)).1).symm
  have l3 : Tendsto (fun x => log (1 + debyeQC (ω x)) - ω x) l (𝓝 0) := by
    have h : Tendsto (fun x => (1 + debyeQC (ω x)) * cexp (-ω x)) l (𝓝 1) := by
      have := hE.add l1; rw [zero_add] at this
      exact this.congr fun x => by ring
    exact (hlog.comp h).congr fun x => ((debye_log_eq (hst x)).2).symm
  refine ⟨l1, l2, ?_, ?_⟩
  · have := hd.sub l3; rw [sub_zero] at this
    exact this.congr fun x => by rw [debyeEtaC]; ring
  · have := hE.mul (l1.inv₀ one_ne_zero)
    rw [zero_mul] at this
    refine this.congr fun x => ?_
    have := (debyeQC_ne (hst x)).1
    have := Complex.exp_ne_zero (-ω x)
    field_simp

/-- As `z → 0`: `q → 1`, `m → 1`. -/
theorem debye_limits_bot (hre : Tendsto (fun x => (ω x).re) l atBot) :
    Tendsto (fun x => debyeQC (ω x)) l (𝓝 1) ∧ Tendsto (fun x => debyeMC (ω x)) l (𝓝 1) ∧
    Tendsto (fun x => cexp (ω x)) l (𝓝 0) := by
  have hE : Tendsto (fun x => cexp (ω x)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_exp]
    exact Real.tendsto_exp_atBot.comp hre
  have h2 : Tendsto (fun x => 1 + cexp (2 * ω x)) l (𝓝 1) := by
    have := (hE.mul hE).const_add (1 : ℂ)
    rw [mul_zero, add_zero] at this
    exact this.congr fun x => by rw [← Complex.exp_add]; congr 2; ring
  have hc : ∀ s : ℂ, Tendsto (fun x => (1 + cexp (2 * ω x)) ^ s) l (𝓝 1) := fun s => by
    have := (continuousAt_cpow_const (a := 1) (b := s) (by simp)).tendsto.comp h2
    simpa [Function.comp_def] using this
  exact ⟨hc _, hc _, hE⟩

theorem continuous_debyeTC (σ : ℂ) (n : ℕ) (c : ℂ) : Continuous (debyeTC σ n c) ∧ Continuous (debyeT1C σ n c) :=
  ⟨continuous_finsetSum _ fun k _ => (continuous_const.mul (continuous_debyeUC k)).div_const _,
    continuous_finsetSum _ fun k _ =>
      (continuous_const.mul ((continuous_debyeUCD k).mul continuous_debyeHC)).div_const _⟩

theorem debyeTC_zero (σ : ℂ) (N : ℕ) (c : ℂ) : debyeTC σ (N + 1) c 0 = 1 ∧ debyeT1C σ (N + 1) c 0 = 0 ∧
    debyeT1C σ (N + 1) c 1 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [debyeTC, Finset.sum_range_succ', Finset.sum_eq_zero fun k _ => by rw [debyeUC_succ_zero]; ring, debyeUC_zero]; simp
  · exact Finset.sum_eq_zero fun k _ => by simp [debyeHC]
  · exact Finset.sum_eq_zero fun k _ => by simp [debyeHC]

end Limits

end Azurite.DLMF
