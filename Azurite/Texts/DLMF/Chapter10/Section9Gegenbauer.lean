/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section9Products

@[expose] public section

/-!
# DLMF §10.9(iii): 10.9.27

With `E = ∑ c_k(2ν) wᵏ` (so `J_{2ν}(u) = (½u)^{2ν} E(¼u²)`), the right side of 10.9.27 is
`(2/π)(zζ)^ν Ψ(ζ)` with `Ψ(ζ) = ∫₀^{π/2} sin^{2ν}θ E(zζ sin²θ) cos((z − ζ) cos θ) dθ` entire. The Bessel
operator of the integrand is the exact derivative
`ζ ∂_θ[sin^{2ν+1}θ E(zζ sin²θ) sin((z − ζ) cos θ)]`, so `ζΨ'' + (2ν+1)Ψ' + ζΨ = 0`, the equation of
`Λ(ζ) = ∑ c_k(ν)(¼ζ²)ᵏ`; an entire solution vanishing at `0` vanishes (`eq_zero_of_bessel_ode`),
and the constants match by Poisson's integral 10.9.4.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat Interval

namespace Azurite.DLMF

/-- `u E″(u) + (μ + 1) E′(u) + E(u) = 0` for `E = ∑ c_k(μ) uᵏ`. -/
theorem pseries_besselC_ode (μ u : ℂ) :
    u * pseries (pshift (pshift (besselC μ))) u + (μ + 1) * pseries (pshift (besselC μ)) u +
      pseries (besselC μ) u = 0 := by
  have h0 : IsEntireCoeff (fun _ : ℕ => (0 : ℂ)) := fun R _ => by simp
  rw [pseries_ode_of_rec (besselC_entire μ) h0 μ u (fun k => by rw [besselC_rec]; ring)]
  simp [pseries]

/-- An entire solution of `ζΔ″ + aΔ′ + ζΔ = 0` with `Δ(0) = 0` vanishes (`a ∉ −ℕ`). -/
theorem eq_zero_of_bessel_ode {a : ℂ} (ha : ∀ k : ℕ, a + k ≠ 0) {Δ : ℂ → ℂ}
    (hΔ : Differentiable ℂ Δ)
    (hode : ∀ ζ, ζ * deriv (deriv Δ) ζ + a * deriv Δ ζ + ζ * Δ ζ = 0) (h0 : Δ 0 = 0) (ζ : ℂ) :
    Δ ζ = 0 := by
  set D : ℕ → ℂ → ℂ := fun n => iteratedDeriv n Δ
  have hD : ∀ m, Differentiable ℂ (D m) := fun m =>
    (hΔ.contDiff (n := ((m + 1 : ℕ) : WithTop ℕ∞))).differentiable_iteratedDeriv m
      (by exact_mod_cast Nat.lt_succ_self m)
  have hDs : ∀ m, deriv (D m) = D (m + 1) := fun m => by simp only [D, iteratedDeriv_succ]
  -- the differentiated equations
  have hQ : ∀ k : ℕ, ∀ ζ, ζ * D (k + 2) ζ + (a + k) * D (k + 1) ζ + ζ * D k ζ +
      k * D (k - 1) ζ = 0 := by
    intro k
    induction k with
    | zero =>
      intro ζ
      have h1 : D 1 = deriv Δ := by simp [D]
      have h2 : D 2 = deriv (deriv Δ) := by simp [D, iteratedDeriv_succ]
      simp only [h1, h2, Nat.cast_zero, add_zero, zero_mul, zero_add]
      simpa [D] using hode ζ
    | succ k ih =>
      intro ζ
      have hf : (fun ζ => ζ * D (k + 2) ζ + (a + k) * D (k + 1) ζ + ζ * D k ζ +
          k * D (k - 1) ζ) = fun _ => 0 := funext ih
      have hd : HasDerivAt (fun ζ => ζ * D (k + 2) ζ + (a + k) * D (k + 1) ζ + ζ * D k ζ +
          k * D (k - 1) ζ) (D (k + 2) ζ + ζ * D (k + 3) ζ + (a + k) * D (k + 2) ζ +
            (D k ζ + ζ * D (k + 1) ζ) + k * D (k - 1 + 1) ζ) ζ := by
        have e : ∀ m, HasDerivAt (D m) (D (m + 1) ζ) ζ := fun m => by
          rw [← hDs]; exact (hD m).differentiableAt.hasDerivAt
        exact (((((hasDerivAt_id ζ).mul (e (k + 2))).add ((e (k + 1)).const_mul _)).add
          ((hasDerivAt_id ζ).mul (e k))).add ((e (k - 1)).const_mul _)).congr_deriv (by simp)
      rw [hf] at hd
      have h0' := hd.unique (hasDerivAt_const ζ (0 : ℂ))
      rcases k with _ | k
      · simp at h0' ⊢; linear_combination h0'
      · simp only [Nat.add_sub_cancel] at h0' ⊢
        push_cast at h0' ⊢
        linear_combination h0'
  -- the derivatives at `0` vanish
  have hz : ∀ n, D n 0 = 0 ∧ D (n + 1) 0 = 0 := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simpa [D] using h0, ?_⟩
      have := hQ 0 0
      simp at this
      exact this.resolve_left (by simpa using ha 0)
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have := hQ (n + 1) 0
      simp only [zero_mul, zero_add, Nat.add_sub_cancel, ih.1, mul_zero, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (by have := ha (n + 1); push_cast at this ⊢; exact this)
  rw [← Complex.taylorSeries_eq_of_entire' (c := 0) (z := ζ) hΔ]
  have : ∀ n, iteratedDeriv n Δ 0 = 0 := fun n => (hz n).1
  simp [this]


theorem intervalIntegrable_sin_rpow {p : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun θ : ℝ => Real.sin θ ^ p) volume 0 (π / 2) := by
  have h := (intervalIntegrable_cos_rpow hp).comp_sub_left (π / 2)
  rw [sub_self, sub_zero] at h
  refine h.symm.congr (fun θ _ => ?_)
  simp only [Real.cos_pi_div_two_sub]

/-- Differentiation under `∫₀^{π/2}` with a bound `K sin^p θ`, `p > −1`. -/
theorem hasDerivAt_integral_sin_bound {G G' : ℂ → ℝ → ℂ} {ζ₀ : ℂ} {p K : ℝ} (hp : -1 < p)
    (hmeas : ∀ ζ, ContinuousOn (G ζ) (Ioc 0 (π / 2)))
    (hmeas' : ContinuousOn (G' ζ₀) (Ioc 0 (π / 2)))
    (hint : IntervalIntegrable (G ζ₀) volume 0 (π / 2))
    (hderiv : ∀ θ ∈ Ioc (0 : ℝ) (π / 2), ∀ ζ, HasDerivAt (fun ζ => G ζ θ) (G' ζ θ) ζ)
    (hbound : ∀ θ ∈ Ioc (0 : ℝ) (π / 2), ∀ ζ ∈ Metric.ball ζ₀ 1, ‖G' ζ θ‖ ≤ K * Real.sin θ ^ p) :
    HasDerivAt (fun ζ => ∫ θ in (0 : ℝ)..(π / 2), G ζ θ) (∫ θ in (0 : ℝ)..(π / 2), G' ζ₀ θ) ζ₀ := by
  have hπ := Real.pi_pos
  have hI : Ι (0 : ℝ) (π / 2) = Ioc 0 (π / 2) := uIoc_of_le (by linarith)
  have hd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := π / 2) (x₀ := ζ₀) (F := G) (F' := G') (bound := fun θ => K * Real.sin θ ^ p)
    (Metric.ball_mem_nhds ζ₀ one_pos)
    (Eventually.of_forall fun ζ => by rw [hI]; exact (hmeas ζ).aestronglyMeasurable measurableSet_Ioc)
    hint (by rw [hI]; exact hmeas'.aestronglyMeasurable measurableSet_Ioc)
    (Eventually.of_forall fun θ hθ ζ hζ => hbound θ (by rwa [hI] at hθ) ζ hζ)
    ((intervalIntegrable_sin_rpow hp).const_mul K)
    (Eventually.of_forall fun θ hθ ζ _ => hderiv θ (by rwa [hI] at hθ) ζ)
  exact hd.2


/-! ### The integrand and its `ζ`-derivatives -/

section Gegenbauer

variable (ν z : ℂ)

/-- `E = ∑ c_k(2ν) wᵏ` and its derivatives. -/
noncomputable abbrev gegE : ℂ → ℂ := pseries (besselC (2 * ν))
noncomputable abbrev gegE1 : ℂ → ℂ := pseries (pshift (besselC (2 * ν)))
noncomputable abbrev gegE2 : ℂ → ℂ := pseries (pshift (pshift (besselC (2 * ν))))

theorem hasDerivAt_gegE (w : ℂ) : HasDerivAt (gegE ν) (gegE1 ν w) w := (besselC_entire _).hasDerivAt w
theorem hasDerivAt_gegE1 (w : ℂ) : HasDerivAt (gegE1 ν) (gegE2 ν w) w :=
  (besselC_entire _).shift.hasDerivAt w
theorem continuous_gegE : Continuous (gegE ν) :=
  continuous_iff_continuousAt.2 fun w => (hasDerivAt_gegE ν w).continuousAt
theorem continuous_gegE1 : Continuous (gegE1 ν) :=
  continuous_iff_continuousAt.2 fun w => (hasDerivAt_gegE1 ν w).continuousAt
theorem continuous_gegE2 : Continuous (gegE2 ν) :=
  continuous_iff_continuousAt.2 fun w => ((besselC_entire _).shift.shift.hasDerivAt w).continuousAt

/-- `F(ζ, θ) = sin^{2ν}θ E(zζ sin²θ) cos((z − ζ) cos θ)`. -/
noncomputable def gegF (ζ : ℂ) (θ : ℝ) : ℂ :=
  (Real.sin θ : ℂ) ^ (2 * ν) * (gegE ν (z * ζ * (Real.sin θ : ℂ) ^ 2) * cos ((z - ζ) * Real.cos θ))

noncomputable def gegF1 (ζ : ℂ) (θ : ℝ) : ℂ :=
  (Real.sin θ : ℂ) ^ (2 * ν) * (z * (Real.sin θ : ℂ) ^ 2 * gegE1 ν (z * ζ * (Real.sin θ : ℂ) ^ 2) *
    cos ((z - ζ) * Real.cos θ) + gegE ν (z * ζ * (Real.sin θ : ℂ) ^ 2) *
      ((Real.cos θ : ℂ) * sin ((z - ζ) * Real.cos θ)))

noncomputable def gegF2 (ζ : ℂ) (θ : ℝ) : ℂ :=
  (Real.sin θ : ℂ) ^ (2 * ν) * (z ^ 2 * (Real.sin θ : ℂ) ^ 4 * gegE2 ν (z * ζ * (Real.sin θ : ℂ) ^ 2) *
    cos ((z - ζ) * Real.cos θ) + 2 * z * (Real.sin θ : ℂ) ^ 2 * (Real.cos θ : ℂ) *
      gegE1 ν (z * ζ * (Real.sin θ : ℂ) ^ 2) * sin ((z - ζ) * Real.cos θ) -
    (Real.cos θ : ℂ) ^ 2 * gegE ν (z * ζ * (Real.sin θ : ℂ) ^ 2) * cos ((z - ζ) * Real.cos θ))

theorem hasDerivAt_gegF (θ : ℝ) (ζ : ℂ) :
    HasDerivAt (fun ζ => gegF ν z ζ θ) (gegF1 ν z ζ θ) ζ := by
  have hw : HasDerivAt (fun ζ : ℂ => z * ζ * (Real.sin θ : ℂ) ^ 2) (z * (Real.sin θ : ℂ) ^ 2) ζ := by
    simpa using ((hasDerivAt_id ζ).const_mul z).mul_const ((Real.sin θ : ℂ) ^ 2)
  have hu : HasDerivAt (fun ζ : ℂ => (z - ζ) * (Real.cos θ : ℂ)) (-(Real.cos θ : ℂ)) ζ := by
    simpa using ((hasDerivAt_id ζ).const_sub z).mul_const (Real.cos θ : ℂ)
  have h := (((hasDerivAt_gegE ν _).comp ζ hw).mul hu.ccos).const_mul ((Real.sin θ : ℂ) ^ (2 * ν))
  unfold gegF gegF1
  exact h.congr_deriv (by simp only [Function.comp]; ring)

theorem hasDerivAt_gegF1 (θ : ℝ) (ζ : ℂ) :
    HasDerivAt (fun ζ => gegF1 ν z ζ θ) (gegF2 ν z ζ θ) ζ := by
  have hw : HasDerivAt (fun ζ : ℂ => z * ζ * (Real.sin θ : ℂ) ^ 2) (z * (Real.sin θ : ℂ) ^ 2) ζ := by
    simpa using ((hasDerivAt_id ζ).const_mul z).mul_const ((Real.sin θ : ℂ) ^ 2)
  have hu : HasDerivAt (fun ζ : ℂ => (z - ζ) * (Real.cos θ : ℂ)) (-(Real.cos θ : ℂ)) ζ := by
    simpa using ((hasDerivAt_id ζ).const_sub z).mul_const (Real.cos θ : ℂ)
  have h1 := ((((hasDerivAt_gegE1 ν _).comp ζ hw).const_mul (z * (Real.sin θ : ℂ) ^ 2)).mul hu.ccos)
  have h2 := (((hasDerivAt_gegE ν _).comp ζ hw).mul (hu.csin.const_mul (Real.cos θ : ℂ)))
  have h := (h1.add h2).const_mul ((Real.sin θ : ℂ) ^ (2 * ν))
  unfold gegF1 gegF2
  exact h.congr_deriv (by simp only [Function.comp]; ring)


theorem continuousOn_sin_cpow (q : ℂ) :
    ContinuousOn (fun θ : ℝ => (Real.sin θ : ℂ) ^ q) (Ioc 0 (π / 2)) := fun θ hθ => by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  exact ((continuousAt_ofReal_cpow_const _ _ (Or.inr hs.ne')).comp
    Real.continuous_sin.continuousAt).continuousWithinAt

theorem continuousOn_gegF (ζ : ℂ) : ContinuousOn (gegF ν z ζ) (Ioc 0 (π / 2)) := by
  have h0 := continuous_gegE ν
  unfold gegF
  exact (continuousOn_sin_cpow _).mul (Continuous.continuousOn (by fun_prop))

theorem continuousOn_gegF1 (ζ : ℂ) : ContinuousOn (gegF1 ν z ζ) (Ioc 0 (π / 2)) := by
  have h0 := continuous_gegE ν
  have h1 := continuous_gegE1 ν
  unfold gegF1
  exact (continuousOn_sin_cpow _).mul (Continuous.continuousOn (by fun_prop))

theorem continuousOn_gegF2 (ζ : ℂ) : ContinuousOn (gegF2 ν z ζ) (Ioc 0 (π / 2)) := by
  have h0 := continuous_gegE ν
  have h1 := continuous_gegE1 ν
  have h2 := continuous_gegE2 ν
  unfold gegF2
  exact (continuousOn_sin_cpow _).mul (Continuous.continuousOn (by fun_prop))

theorem norm_add_sub_le' (a b c : ℂ) : ‖a + b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  have := norm_sub_le (a + b) c; have := norm_add_le a b; linarith

/-- Uniform bounds `‖F‖, ‖F′‖, ‖F″‖ ≤ K sin^{2ℜν} θ` for `ζ` in the unit ball around `ζ₀`. -/
theorem exists_bound_gegF (ζ₀ : ℂ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ θ ∈ Ioc (0 : ℝ) (π / 2),
    ∀ ζ ∈ Metric.ball ζ₀ 1, ‖gegF ν z ζ θ‖ ≤ K * Real.sin θ ^ (2 * ν.re) ∧
      ‖gegF1 ν z ζ θ‖ ≤ K * Real.sin θ ^ (2 * ν.re) ∧ ‖gegF2 ν z ζ θ‖ ≤ K * Real.sin θ ^ (2 * ν.re) := by
  set R := ‖z‖ * (‖ζ₀‖ + 1)
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (continuous_gegE ν).continuousOn
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (continuous_gegE1 ν).continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (continuous_gegE2 ν).continuousOn
  set MB := max (max M0 M1) (max M2 0)
  set MC := Real.exp (‖z‖ + ‖ζ₀‖ + 1)
  have hMB : 0 ≤ MB := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨(‖z‖ ^ 2 + 2 * ‖z‖ + 1) * MB * MC + (‖z‖ + 1) * MB * MC + MB * MC, by positivity,
    fun θ hθ ζ hζ => ?_⟩
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hs1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have hc0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hθ.1, Real.pi_pos]) hθ.2
  have hc1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hζn : ‖ζ‖ ≤ ‖ζ₀‖ + 1 := by
    have := norm_sub_norm_le ζ ζ₀; rw [Metric.mem_ball, dist_eq_norm] at hζ; linarith
  have nS : ‖(Real.sin θ : ℂ) ^ (2 * ν)‖ = Real.sin θ ^ (2 * ν.re) := by
    rw [norm_cpow_eq_rpow_re_of_pos hs]; simp
  have ns : ‖(Real.sin θ : ℂ)‖ = Real.sin θ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  have nc : ‖(Real.cos θ : ℂ)‖ = Real.cos θ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
  have hw : z * ζ * (Real.sin θ : ℂ) ^ 2 ∈ Metric.closedBall (0 : ℂ) R := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_mul, norm_pow, ns]
    have : Real.sin θ ^ 2 ≤ 1 := by nlinarith
    calc ‖z‖ * ‖ζ‖ * Real.sin θ ^ 2 ≤ ‖z‖ * (‖ζ₀‖ + 1) * 1 := by gcongr
      _ = R := by ring
  have hu : ‖(z - ζ) * (Real.cos θ : ℂ)‖ ≤ ‖z‖ + ‖ζ₀‖ + 1 := by
    rw [norm_mul, nc]
    calc ‖z - ζ‖ * Real.cos θ ≤ (‖z‖ + ‖ζ‖) * 1 := by gcongr; exact norm_sub_le _ _
      _ ≤ _ := by linarith
  have hcos : ‖cos ((z - ζ) * Real.cos θ)‖ ≤ MC :=
    (norm_cos_le_exp _).trans (Real.exp_le_exp.2 hu)
  have hsin : ‖sin ((z - ζ) * Real.cos θ)‖ ≤ MC :=
    (norm_sin_le_exp _).trans (Real.exp_le_exp.2 ((abs_im_le_norm _).trans hu))
  have hE0 : ‖gegE ν (z * ζ * (Real.sin θ : ℂ) ^ 2)‖ ≤ MB :=
    (hM0 _ hw).trans (le_trans (le_max_left _ _) (le_max_left _ _))
  have hE1 : ‖gegE1 ν (z * ζ * (Real.sin θ : ℂ) ^ 2)‖ ≤ MB :=
    (hM1 _ hw).trans (le_trans (le_max_right _ _) (le_max_left _ _))
  have hE2 : ‖gegE2 ν (z * ζ * (Real.sin θ : ℂ) ^ 2)‖ ≤ MB :=
    (hM2 _ hw).trans (le_trans (le_max_left _ _) (le_max_right _ _))
  have hS0 : 0 ≤ Real.sin θ ^ (2 * ν.re) := Real.rpow_nonneg hs.le _
  have hs2 : Real.sin θ ^ 2 ≤ 1 := by nlinarith
  have hs4 : Real.sin θ ^ 4 ≤ 1 := by nlinarith
  have hc2 : Real.cos θ ^ 2 ≤ 1 := by nlinarith
  have hMC : 0 ≤ MC := (Real.exp_pos _).le
  have b0 : ‖gegF ν z ζ θ‖ ≤ MB * MC * Real.sin θ ^ (2 * ν.re) := by
    unfold gegF
    rw [norm_mul, norm_mul, nS]
    calc Real.sin θ ^ (2 * ν.re) * (‖gegE ν (z * ζ * (Real.sin θ : ℂ) ^ 2)‖ *
          ‖cos ((z - ζ) * Real.cos θ)‖) ≤ Real.sin θ ^ (2 * ν.re) * (MB * MC) := by gcongr
      _ = _ := by ring
  have b1 : ‖gegF1 ν z ζ θ‖ ≤ (‖z‖ + 1) * MB * MC * Real.sin θ ^ (2 * ν.re) := by
    unfold gegF1
    rw [norm_mul, nS]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hS0).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_pow, ns, norm_mul, norm_mul, nc]
    calc Real.sin θ ^ (2 * ν.re) * (‖z‖ * Real.sin θ ^ 2 * ‖gegE1 ν (z * ζ * (Real.sin θ : ℂ) ^ 2)‖ *
          ‖cos ((z - ζ) * Real.cos θ)‖ + ‖gegE ν (z * ζ * (Real.sin θ : ℂ) ^ 2)‖ *
            (Real.cos θ * ‖sin ((z - ζ) * Real.cos θ)‖))
        ≤ Real.sin θ ^ (2 * ν.re) * (‖z‖ * 1 * MB * MC + MB * (1 * MC)) := by gcongr
      _ = _ := by ring
  have b2 : ‖gegF2 ν z ζ θ‖ ≤ (‖z‖ ^ 2 + 2 * ‖z‖ + 1) * MB * MC * Real.sin θ ^ (2 * ν.re) := by
    unfold gegF2
    rw [norm_mul, nS]
    refine (mul_le_mul_of_nonneg_left (norm_add_sub_le' _ _ _) hS0).trans ?_
    simp only [norm_mul, norm_pow, ns, nc, RCLike.norm_ofNat]
    calc Real.sin θ ^ (2 * ν.re) * (‖z‖ ^ 2 * Real.sin θ ^ 4 * ‖gegE2 ν (z * ζ * (Real.sin θ : ℂ) ^ 2)‖ *
          ‖cos ((z - ζ) * Real.cos θ)‖ + 2 * ‖z‖ * Real.sin θ ^ 2 * Real.cos θ *
            ‖gegE1 ν (z * ζ * (Real.sin θ : ℂ) ^ 2)‖ * ‖sin ((z - ζ) * Real.cos θ)‖ +
          Real.cos θ ^ 2 * ‖gegE ν (z * ζ * (Real.sin θ : ℂ) ^ 2)‖ * ‖cos ((z - ζ) * Real.cos θ)‖)
        ≤ Real.sin θ ^ (2 * ν.re) * (‖z‖ ^ 2 * 1 * MB * MC + 2 * ‖z‖ * 1 * 1 * MB * MC +
            1 * MB * MC) := by gcongr
      _ = _ := by ring
  have hK : ∀ A : ℝ, 0 ≤ A → A * Real.sin θ ^ (2 * ν.re) ≤
      ((‖z‖ ^ 2 + 2 * ‖z‖ + 1) * MB * MC + (‖z‖ + 1) * MB * MC + MB * MC) * Real.sin θ ^ (2 * ν.re) →
      True := fun _ _ _ => trivial
  have h0' : 0 ≤ (‖z‖ + 1) * MB * MC := by positivity
  have h1' : 0 ≤ (‖z‖ ^ 2 + 2 * ‖z‖ + 1) * MB * MC := by positivity
  have h2' : 0 ≤ MB * MC := by positivity
  refine ⟨b0.trans ?_, b1.trans ?_, b2.trans ?_⟩ <;> gcongr <;> linarith


theorem intervalIntegrable_of_sin_bound {G : ℝ → ℂ} {K p : ℝ} (hp : -1 < p)
    (hc : ContinuousOn G (Ioc 0 (π / 2)))
    (hb : ∀ θ ∈ Ioc (0 : ℝ) (π / 2), ‖G θ‖ ≤ K * Real.sin θ ^ p) :
    IntervalIntegrable G volume 0 (π / 2) := by
  have hI : Ι (0 : ℝ) (π / 2) = Ioc 0 (π / 2) := uIoc_of_le (by linarith [Real.pi_pos])
  refine ((intervalIntegrable_sin_rpow hp).const_mul K).mono_fun' (by
    rw [hI]; exact hc.aestronglyMeasurable measurableSet_Ioc) ?_
  rw [hI]
  exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hb)

/-- `Ψ(ζ) = ∫₀^{π/2} F(ζ, θ) dθ` and its derivatives. -/
noncomputable def gegΨ (ζ : ℂ) : ℂ := ∫ θ in (0 : ℝ)..(π / 2), gegF ν z ζ θ
noncomputable def gegΨ1 (ζ : ℂ) : ℂ := ∫ θ in (0 : ℝ)..(π / 2), gegF1 ν z ζ θ
noncomputable def gegΨ2 (ζ : ℂ) : ℂ := ∫ θ in (0 : ℝ)..(π / 2), gegF2 ν z ζ θ

variable {ν} (hν : -1 / 2 < ν.re)
include hν

theorem intervalIntegrable_gegF (ζ : ℂ) :
    IntervalIntegrable (gegF ν z ζ) volume 0 (π / 2) ∧
      IntervalIntegrable (gegF1 ν z ζ) volume 0 (π / 2) ∧
      IntervalIntegrable (gegF2 ν z ζ) volume 0 (π / 2) := by
  obtain ⟨K, -, hK⟩ := exists_bound_gegF ν z ζ
  have hp : -1 < 2 * ν.re := by linarith
  exact ⟨intervalIntegrable_of_sin_bound hp (continuousOn_gegF ν z ζ) fun θ hθ =>
      (hK θ hθ ζ (Metric.mem_ball_self one_pos)).1,
    intervalIntegrable_of_sin_bound hp (continuousOn_gegF1 ν z ζ) fun θ hθ =>
      (hK θ hθ ζ (Metric.mem_ball_self one_pos)).2.1,
    intervalIntegrable_of_sin_bound hp (continuousOn_gegF2 ν z ζ) fun θ hθ =>
      (hK θ hθ ζ (Metric.mem_ball_self one_pos)).2.2⟩

theorem hasDerivAt_gegΨ (ζ₀ : ℂ) : HasDerivAt (gegΨ ν z) (gegΨ1 ν z ζ₀) ζ₀ := by
  obtain ⟨K, -, hK⟩ := exists_bound_gegF ν z ζ₀
  exact hasDerivAt_integral_sin_bound (p := 2 * ν.re) (K := K) (by linarith)
    (continuousOn_gegF ν z) (continuousOn_gegF1 ν z ζ₀) (intervalIntegrable_gegF z hν ζ₀).1
    (fun θ _ ζ => hasDerivAt_gegF ν z θ ζ) fun θ hθ ζ hζ => (hK θ hθ ζ hζ).2.1

theorem hasDerivAt_gegΨ1 (ζ₀ : ℂ) : HasDerivAt (gegΨ1 ν z) (gegΨ2 ν z ζ₀) ζ₀ := by
  obtain ⟨K, -, hK⟩ := exists_bound_gegF ν z ζ₀
  exact hasDerivAt_integral_sin_bound (p := 2 * ν.re) (K := K) (by linarith)
    (continuousOn_gegF1 ν z) (continuousOn_gegF2 ν z ζ₀) (intervalIntegrable_gegF z hν ζ₀).2.1
    (fun θ _ ζ => hasDerivAt_gegF1 ν z θ ζ) fun θ hθ ζ hζ => (hK θ hθ ζ hζ).2.2

omit hν in
/-- The exact `θ`-derivative: `ζF″ + (2ν+1)F′ + ζF = ∂_θ[sin^{2ν+1}θ E(zζ sin²θ) sin((z−ζ)cos θ)]`. -/
theorem hasDerivAt_gegH (ζ : ℂ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) :
    HasDerivAt (fun θ : ℝ => (Real.sin θ : ℂ) ^ (2 * ν + 1) * gegE ν (z * ζ * (Real.sin θ : ℂ) ^ 2) *
      sin ((z - ζ) * Real.cos θ))
      (ζ * gegF2 ν z ζ θ + (2 * ν + 1) * gegF1 ν z ζ θ + ζ * gegF ν z ζ θ) θ := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hs0 : (Real.sin θ : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hsin : HasDerivAt (fun θ : ℝ => (Real.sin θ : ℂ)) (Real.cos θ : ℂ) θ :=
    (Real.hasDerivAt_sin θ).ofReal_comp
  have hcos : HasDerivAt (fun θ : ℝ => (Real.cos θ : ℂ)) (-(Real.sin θ : ℂ)) θ := by
    have := (Real.hasDerivAt_cos θ).ofReal_comp; simpa using this
  have hA : HasDerivAt (fun θ : ℝ => (Real.sin θ : ℂ) ^ (2 * ν + 1))
      ((2 * ν + 1) * (Real.sin θ : ℂ) ^ (2 * ν + 1 - 1) * (Real.cos θ : ℂ)) θ :=
    HasDerivAt.comp (h₂ := fun w : ℂ => w ^ (2 * ν + 1)) θ
      (Complex.hasStrictDerivAt_cpow_const (c := 2 * ν + 1) (ofReal_mem_slitPlane.2 hs)).hasDerivAt hsin
  have hw : HasDerivAt (fun θ : ℝ => z * ζ * (Real.sin θ : ℂ) ^ 2)
      (z * ζ * (2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ))) θ := by
    have := (hsin.pow 2).const_mul (z * ζ)
    exact this.congr_deriv (by push_cast; ring)
  have hB := (hasDerivAt_gegE ν _).comp θ hw
  have hC := HasDerivAt.comp (h₂ := Complex.sin) θ (Complex.hasDerivAt_sin _) (hcos.const_mul (z - ζ))
  have h := (hA.mul hB).mul hC
  refine h.congr_deriv ?_
  have hode := pseries_besselC_ode (2 * ν) (z * ζ * (Real.sin θ : ℂ) ^ 2)
  have hpow : (Real.sin θ : ℂ) ^ (2 * ν + 1 - 1) = (Real.sin θ : ℂ) ^ (2 * ν) := by ring_nf
  have hpow1 : (Real.sin θ : ℂ) ^ (2 * ν + 1) = (Real.sin θ : ℂ) ^ (2 * ν) * (Real.sin θ : ℂ) := by
    rw [cpow_add _ _ hs0, cpow_one]
  have hpy : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    rw [← ofReal_pow, ← ofReal_pow, ← ofReal_add, Real.sin_sq_add_cos_sq, ofReal_one]
  simp only [Pi.mul_apply, Function.comp_apply, gegF, gegF1, gegF2, gegE, gegE1, gegE2] at hode ⊢
  rw [hpow, hpow1]
  linear_combination (-(Real.sin θ : ℂ) ^ (2 * ν) * cos ((z - ζ) * Real.cos θ) * z *
    (Real.sin θ : ℂ) ^ 2) * hode +
    ((Real.sin θ : ℂ) ^ (2 * ν) * cos ((z - ζ) * Real.cos θ) * ζ *
      pseries (besselC (2 * ν)) (z * ζ * (Real.sin θ : ℂ) ^ 2)) * hpy

/-- `ζΨ″ + (2ν + 1)Ψ′ + ζΨ = 0`. -/
theorem gegΨ_ode (ζ : ℂ) :
    ζ * gegΨ2 ν z ζ + (2 * ν + 1) * gegΨ1 ν z ζ + ζ * gegΨ ν z ζ = 0 := by
  obtain ⟨h0, h1, h2⟩ := intervalIntegrable_gegF z hν ζ
  have hπ := Real.pi_pos
  have hν1 : 0 < (2 * ν + 1).re := by simp; linarith
  have hne : 2 * ν + 1 ≠ 0 := fun h => by rw [h, zero_re] at hν1; exact lt_irrefl 0 hν1
  unfold gegΨ gegΨ1 gegΨ2
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (h2.const_mul _)
      (h1.const_mul _), ← intervalIntegral.integral_add ((h2.const_mul _).add (h1.const_mul _))
      (h0.const_mul _)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
    (f := fun θ : ℝ => (Real.sin θ : ℂ) ^ (2 * ν + 1) * gegE ν (z * ζ * (Real.sin θ : ℂ) ^ 2) *
      sin ((z - ζ) * Real.cos θ)) ?_ (fun θ hθ => hasDerivAt_gegH z ζ hθ)
    (((h2.const_mul _).add (h1.const_mul _)).add (h0.const_mul _))]
  · simp [Real.cos_pi_div_two, zero_cpow hne]
  · have hc := continuous_gegE ν
    refine ContinuousOn.mul (ContinuousOn.mul ?_ (Continuous.continuousOn (by fun_prop)))
      (Continuous.continuousOn (by fun_prop))
    exact fun θ _ => ((continuousAt_ofReal_cpow_const _ _ (Or.inl hν1)).comp
      Real.continuous_sin.continuousAt).continuousWithinAt


omit hν in
theorem pseries_at_zero (a : ℕ → ℂ) : pseries a 0 = a 0 := by
  rw [pseries, tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]; simp

omit hν in
/-- `Λ(ζ) = ∑ c_k(ν)(¼ζ²)ᵏ` satisfies `ζΛ″ + (2ν + 1)Λ′ + ζΛ = 0`. -/
theorem gegΛ_ode :
    (∀ ζ, HasDerivAt (fun ζ => pseries (besselC ν) (1 / 4 * ζ ^ 2))
      (pseries (pshift (besselC ν)) (1 / 4 * ζ ^ 2) * (ζ / 2)) ζ) ∧
    (∀ ζ, HasDerivAt (fun ζ => pseries (pshift (besselC ν)) (1 / 4 * ζ ^ 2) * (ζ / 2))
      (pseries (pshift (pshift (besselC ν))) (1 / 4 * ζ ^ 2) * (ζ / 2) * (ζ / 2) +
        pseries (pshift (besselC ν)) (1 / 4 * ζ ^ 2) * (1 / 2)) ζ) ∧
    ∀ ζ, ζ * (pseries (pshift (pshift (besselC ν))) (1 / 4 * ζ ^ 2) * (ζ / 2) * (ζ / 2) +
        pseries (pshift (besselC ν)) (1 / 4 * ζ ^ 2) * (1 / 2)) +
      (2 * ν + 1) * (pseries (pshift (besselC ν)) (1 / 4 * ζ ^ 2) * (ζ / 2)) +
      ζ * pseries (besselC ν) (1 / 4 * ζ ^ 2) = 0 := by
  have hu : ∀ ζ : ℂ, HasDerivAt (fun ζ : ℂ => 1 / 4 * ζ ^ 2) (ζ / 2) ζ := fun ζ => by
    have := ((hasDerivAt_id ζ).pow 2).const_mul (1 / 4 : ℂ)
    exact this.congr_deriv (by simp; ring)
  refine ⟨fun ζ => ((besselC_entire ν).hasDerivAt _).comp ζ (hu ζ), fun ζ => ?_, fun ζ => ?_⟩
  · have h := (((besselC_entire ν).shift.hasDerivAt _).comp ζ (hu ζ)).mul
      ((hasDerivAt_id ζ).div_const 2)
    exact h.congr_deriv (by simp only [Function.comp, id])
  · have := pseries_besselC_ode ν (1 / 4 * ζ ^ 2)
    linear_combination ζ * this

/-- `Ψ = κΛ` with `κ = Ψ(0) Γ(ν + 1)`. -/
theorem gegΨ_eq (ζ : ℂ) :
    gegΨ ν z ζ = gegΨ ν z 0 * Gamma (ν + 1) * pseries (besselC ν) (1 / 4 * ζ ^ 2) := by
  obtain ⟨hL1, hL2, hLode⟩ := gegΛ_ode (ν := ν)
  set κ := gegΨ ν z 0 * Gamma (ν + 1)
  set Δ : ℂ → ℂ := fun ζ => gegΨ ν z ζ - κ * pseries (besselC ν) (1 / 4 * ζ ^ 2)
  have hΓ : Gamma (ν + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hΔ1 : ∀ ζ, HasDerivAt Δ (gegΨ1 ν z ζ - κ * (pseries (pshift (besselC ν)) (1 / 4 * ζ ^ 2) *
      (ζ / 2))) ζ := fun ζ => (hasDerivAt_gegΨ z hν ζ).sub ((hL1 ζ).const_mul κ)
  have hd1 : deriv Δ = fun ζ => gegΨ1 ν z ζ - κ * (pseries (pshift (besselC ν)) (1 / 4 * ζ ^ 2) *
      (ζ / 2)) := funext fun ζ => (hΔ1 ζ).deriv
  have hd2 : ∀ ζ, deriv (deriv Δ) ζ = gegΨ2 ν z ζ - κ * (pseries (pshift (pshift (besselC ν)))
      (1 / 4 * ζ ^ 2) * (ζ / 2) * (ζ / 2) + pseries (pshift (besselC ν)) (1 / 4 * ζ ^ 2) * (1 / 2)) :=
    fun ζ => by rw [hd1]; exact ((hasDerivAt_gegΨ1 z hν ζ).sub ((hL2 ζ).const_mul κ)).deriv
  have h := eq_zero_of_bessel_ode (a := 2 * ν + 1) (fun k h => by
      have := congrArg re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    (Δ := Δ) (fun ζ => (hΔ1 ζ).differentiableAt) (fun ζ => by
      rw [hd2, hd1]
      have h1 := gegΨ_ode z hν ζ
      have h2 := hLode ζ
      linear_combination h1 - κ * h2)
    (by simp only [Δ, κ]; rw [show (1 / 4 : ℂ) * 0 ^ 2 = 0 by ring, pseries_at_zero, besselC]
        simp; field_simp; ring)
    ζ
  simp only [Δ] at h
  linear_combination h


omit hν in
/-- `(w^{1/2})^{2ν} = w^ν`. -/
theorem cpow_half_cpow_two_mul {w : ℂ} (hw : w ≠ 0) (ν : ℂ) :
    (w ^ (1 / 2 : ℂ)) ^ (2 * ν) = w ^ ν := by
  have hπ := Real.pi_pos
  have hx : w ^ (1 / 2 : ℂ) = cexp (log w / 2) := by rw [cpow_def_of_ne_zero hw]; ring_nf
  rw [hx, cpow_def_of_ne_zero (Complex.exp_ne_zero _), log_exp, cpow_def_of_ne_zero hw]
  · ring_nf
  · have := neg_pi_lt_arg w; simp [log_im]; linarith
  · have := arg_le_pi w; simp [log_im]; linarith

omit hν in
/-- The integral side: `∫₀^{π/2} J_{2ν}(2(zζ)^{1/2} sin θ) cos((z − ζ) cos θ) dθ = (zζ)^ν Ψ(ζ)`. -/
theorem integral_gegenbauer_eq {ζ : ℂ} (hz : z ≠ 0) (hζ : ζ ≠ 0) :
    ∫ θ in (0 : ℝ)..(π / 2), besselJ (2 * ν) (2 * (z * ζ) ^ (1 / 2 : ℂ) * Real.sin θ) *
      cos ((z - ζ) * Real.cos θ) = (z * ζ) ^ ν * gegΨ ν z ζ := by
  have hπ := Real.pi_pos
  have hw : z * ζ ≠ 0 := mul_ne_zero hz hζ
  set x := (z * ζ) ^ (1 / 2 : ℂ)
  have hx : x ≠ 0 := by
    simp only [x]; exact (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hw
  have hx2 : x ^ 2 = z * ζ := by
    rw [sq, ← cpow_add _ _ hw]; norm_num
  unfold gegΨ
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [volume.ae_ne 0] with θ hθ0 hθ
  rw [uIoc_of_le (by linarith)] at hθ
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2])
  rw [besselJ_eq_G, show 1 / 2 * (2 * x * (Real.sin θ : ℂ)) = (Real.sin θ : ℂ) * x by ring,
    cpow_ofReal_mul_of_pos hs hx, cexp_log_mul_cpow hs, cpow_half_cpow_two_mul hw,
    show 1 / 4 * (2 * x * (Real.sin θ : ℂ)) ^ 2 = x ^ 2 * (Real.sin θ : ℂ) ^ 2 by ring, hx2]
  unfold gegF
  ring

/-- `Ψ(0) Γ(2ν + 1) = ∫₀^{π/2} sin^{2ν}θ cos(z cos θ) dθ`, and Poisson: this is
`½√π Γ(ν + ½) (½z)^{−ν} J_ν(z)`. -/
theorem gegΨ_zero_poisson :
    (1 / 2 * z) ^ ν * (2 * (gegΨ ν z 0 * Gamma (2 * ν + 1))) =
      ((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2) * besselJ ν z := by
  have hπ := Real.pi_pos
  set f : ℝ → ℂ := fun θ => cos (z * Real.cos θ) * ((Real.sin θ : ℝ) : ℂ) ^ (2 * ν)
  have hΓ : Gamma (2 * ν + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hΓh : Gamma (ν + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hπ).ne'
  -- `Ψ(0)` as an integral of `f`
  have hΨ0 : gegΨ ν z 0 * Gamma (2 * ν + 1) = ∫ θ in (0 : ℝ)..(π / 2), f θ := by
    unfold gegΨ
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [gegF, f, mul_zero, zero_mul, sub_zero, gegE, pseries_at_zero, besselC, pow_zero,
      Nat.factorial_zero, Nat.cast_one, CharP.cast_eq_zero, add_zero, one_mul]
    field_simp
  -- `∫₀^π f = 2 ∫₀^{π/2} f`
  have hf1 : IntervalIntegrable f volume 0 (π / 2) := by
    obtain ⟨K, -, hK⟩ := exists_bound_gegF ν z 0
    have hi := (intervalIntegrable_gegF z hν 0).1
    have hi' := hi.mul_const (Gamma (2 * ν + 1))
    refine hi'.congr fun θ _ => ?_
    simp only [gegF, f, mul_zero, zero_mul, sub_zero, gegE, pseries_at_zero, besselC, pow_zero,
      Nat.factorial_zero, Nat.cast_one, CharP.cast_eq_zero, add_zero, one_mul]
    field_simp
  have hsym : ∀ θ : ℝ, f (π - θ) = f θ := fun θ => by
    simp only [f, Real.cos_pi_sub, Real.sin_pi_sub, ofReal_neg, mul_neg, Complex.cos_neg]
  have hf2 : IntervalIntegrable f volume (π / 2) π := by
    have := hf1.comp_sub_left π
    rw [sub_zero, show π - π / 2 = π / 2 by ring] at this
    exact (this.congr fun θ _ => hsym θ).symm
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hf1 hf2
  have hright : ∫ θ in (π / 2)..π, f θ = ∫ θ in (0 : ℝ)..(π / 2), f θ := by
    have := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := π / 2) f π
    rw [sub_zero, show π - π / 2 = π / 2 by ring] at this
    rw [← this]
    exact intervalIntegral.integral_congr fun θ _ => hsym θ
  have hP := dlmf_10_9_4_theta hν z
  rw [← hsplit, hright] at hP
  rw [hΨ0, hP]
  generalize ∫ θ in (0 : ℝ)..(π / 2), f θ = J
  generalize (1 / 2 * z) ^ ν = A
  generalize Gamma (ν + 1 / 2) = G at hΓh ⊢
  field_simp
  ring

/-- The identity behind 10.9.27, for all `z, ζ ≠ 0`:
`(2/π) ∫₀^{π/2} J_{2ν}(2(zζ)^{1/2} sin θ) cos((z − ζ) cos θ) dθ · z^ν ζ^ν = (zζ)^ν J_ν(z) J_ν(ζ)`.
So 10.9.27 holds exactly when `(zζ)^ν = z^ν ζ^ν` (or `J_ν(z) J_ν(ζ) = 0`). -/
theorem gegenbauer_general {ζ : ℂ} (hz : z ≠ 0) (hζ : ζ ≠ 0) :
    2 / π * (∫ θ in (0 : ℝ)..(π / 2), besselJ (2 * ν) (2 * (z * ζ) ^ (1 / 2 : ℂ) * Real.sin θ) *
      cos ((z - ζ) * Real.cos θ)) * (z ^ ν * ζ ^ ν) = (z * ζ) ^ ν * (besselJ ν z * besselJ ν ζ) := by
  have hπ := Real.pi_pos
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hπ).ne'
  have hsq : ((√π : ℝ) : ℂ) ^ 2 = π := by
    rw [← ofReal_pow, Real.sq_sqrt hπ.le]
  have hΓ : Gamma (2 * ν + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hΓh : Gamma (ν + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hΓ1 : Gamma (ν + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hh : ∀ u : ℂ, u ≠ 0 → (1 / 2 * u) ^ ν = cexp (ν * Real.log (1 / 2)) * u ^ ν := fun u hu => by
    rw [show (1 / 2 : ℂ) * u = ((1 / 2 : ℝ) : ℂ) * u by push_cast; ring,
      cpow_ofReal_mul_of_pos (by norm_num) hu]
  have hdup := Complex.Gamma_mul_Gamma_add_half (ν + 1 / 2)
  rw [show ν + 1 / 2 + 1 / 2 = ν + 1 by ring, show 2 * (ν + 1 / 2) = 2 * ν + 1 by ring,
    show (1 : ℂ) - (2 * ν + 1) = -(2 * ν) by ring] at hdup
  have h2 : (2 : ℂ) ^ (-(2 * ν)) = cexp (ν * Real.log (1 / 2)) * cexp (ν * Real.log (1 / 2)) := by
    rw [← Complex.exp_add, cpow_def_of_ne_zero two_ne_zero, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      ← ofReal_log (by norm_num), Real.log_div (by norm_num) (by norm_num), Real.log_one]
    push_cast; ring_nf
  rw [integral_gegenbauer_eq z hz hζ, gegΨ_eq z hν ζ, besselJ_eq_G ν ζ, hh ζ hζ]
  have hP := gegΨ_zero_poisson z hν
  rw [hh z hz] at hP
  have hJ : besselJ ν z = cexp (ν * Real.log (1 / 2)) * z ^ ν * (2 * (gegΨ ν z 0 * Gamma (2 * ν + 1))) /
      (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) := by
    rw [eq_div_iff (mul_ne_zero hsπ hΓh)]; linear_combination -hP
  rw [hJ]
  generalize gegΨ ν z 0 = P
  generalize pseries (besselC ν) (1 / 4 * ζ ^ 2) = L
  generalize cexp (ν * Real.log (1 / 2)) = h at h2 ⊢
  generalize (2 : ℂ) ^ (-(2 * ν)) = T at h2 hdup
  generalize Gamma (ν + 1 / 2) = Gh at hΓh hdup ⊢
  generalize Gamma (ν + 1) = G1 at hΓ1 hdup ⊢
  generalize Gamma (2 * ν + 1) = G2 at hΓ hdup ⊢
  generalize ((√π : ℝ) : ℂ) = r at hsπ hsq hdup ⊢
  generalize z ^ ν = Z
  generalize ζ ^ ν = W
  generalize (z * ζ) ^ ν = V
  rw [← hsq]
  field_simp
  linear_combination (Z * P * W * L * V) * hdup + (Z * P * W * L * G2 * r * V) * h2

/-- **DLMF 10.9.27** (corrected): for `ℜν > −½`, `z, ζ ≠ 0` and `ph z + ph ζ ∈ (−π, π]`
(e.g. `ℜz, ℜζ > 0`),
`J_ν(z) J_ν(ζ) = (2/π) ∫₀^{π/2} J_{2ν}(2(zζ)^{1/2} sin θ) cos((z − ζ) cos θ) dθ`, principal
square root. Without the condition on `ph z + ph ζ` the two sides differ by the factor
`(zζ)^ν / (z^ν ζ^ν) = e^{±2πiν}` (`gegenbauer_general`; see the errata). -/
theorem dlmf_10_9_27 {ζ : ℂ} (hz : z ≠ 0) (hζ : ζ ≠ 0) (harg : z.arg + ζ.arg ∈ Ioc (-π) π) :
    besselJ ν z * besselJ ν ζ = 2 / π * ∫ θ in (0 : ℝ)..(π / 2),
      besselJ (2 * ν) (2 * (z * ζ) ^ (1 / 2 : ℂ) * Real.sin θ) * cos ((z - ζ) * Real.cos θ) := by
  have hw : (z * ζ) ^ ν = z ^ ν * ζ ^ ν := by
    rw [cpow_def_of_ne_zero (mul_ne_zero hz hζ), (log_mul_eq_add_log_iff hz hζ).2 harg,
      cpow_def_of_ne_zero hz, cpow_def_of_ne_zero hζ, ← Complex.exp_add]
    ring_nf
  have hne : z ^ ν * ζ ^ ν ≠ 0 := mul_ne_zero (by simp [cpow_def_of_ne_zero hz])
    (by simp [cpow_def_of_ne_zero hζ])
  have h := gegenbauer_general z hν hz hζ
  rw [hw] at h
  exact (mul_right_cancel₀ hne (h.trans (mul_comm _ _))).symm

end Gegenbauer

end Azurite.DLMF
