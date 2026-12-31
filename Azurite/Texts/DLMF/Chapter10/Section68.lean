/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section18Joint
public import Azurite.Texts.DLMF.Chapter10.Section20CxZeta
public import Azurite.Texts.DLMF.Chapter10.Section68Phase

@[expose] public section

/-!
# DLMF §10.68: Modulus and phase functions of the Kelvin functions, continuity and (iii)

* `continuousOn_kelvinPhaseN₂`, `continuousOn_kelvinTheta₂`: `φ_ν(x)` is continuous in `(ν, x)`, `x > 0`; `θ_ν(x)` for `ν` in the set
  where `ber_ν + i bei_ν` has no positive zeros (which contains `[−1, ∞)` and the integers). The expansion 10.40.10–12 of
  `K_ν` with one term is uniform for bounded `ν` (`kelvin_uniform`), which gives the branch for large `x`; then `θ′` is integrated.
* **(iii)** 10.68.16–21: `ln(1 + ∑ a_k t^k) = ∑ ℓ_k t^k + O(t⁵)` (`log_expansion`) at `t = ±e^{3πi/4}/x`; the real part gives `ln M`,
  `ln N`, the imaginary part `θ`, `φ`.
* (iv) is in `Section68Branch`.
-/

open Complex Filter Topology Set
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### Uniformity in `ν` -/

/-- `K_ν` on the rays `ph z = α`, `|α| ≤ π`: `(2z/π)^{½}e^zK_ν(z) = 1 + O(1/x)` uniformly for `|ν| ≤ V`. -/
theorem besselKN_uniform (V : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ α : ℝ, |α| ≤ π → ∀ ν : ℝ, |ν| ≤ V → ∀ x : ℝ, 1 ≤ x →
    ∃ ρ : ℂ, ‖ρ‖ ≤ B / x ∧ besselKL ν (Real.log x + α * I) = besselKPre (Real.log x + α * I) * (1 + ρ) := by
  set χ := |olverChi ((1 : ℕ) : ℝ)| + 1
  have hχ : 1 ≤ χ := le_add_of_nonneg_left (abs_nonneg _)
  refine ⟨2 * ((4 * V ^ 2 + 1) / 8) * χ * Real.exp ((V ^ 2 + 1) * χ), by positivity, fun α hα ν hν x hx => ?_⟩
  have hx0 : 0 < x := one_pos.trans_le hx
  set w : ℂ := Real.log x + α * I
  have hw : ‖cexp w‖ = x := by
    rw [Complex.norm_exp, show w.re = Real.log x by simp [w], Real.exp_log hx0]
  have him : w.im = α := by simp [w]
  obtain ⟨P, hP⟩ : ∃ P : HankelPath (w + π / 2 * I), olverVar P.γ 1 ≤ χ / x := by
    have e : ‖cexp w‖ ^ (-((1 : ℕ) : ℝ)) = 1 / x := by rw [hw, Nat.cast_one, Real.rpow_neg_one, one_div]
    obtain ⟨h1, h2, -⟩ := dlmf_10_40_12 w
    rcases le_or_gt |w.im| (π / 2) with h | h
    · obtain ⟨P, hP⟩ := h1 h
      refine ⟨P, (hP 1 le_rfl).trans ?_⟩
      rw [e]; gcongr
    · obtain ⟨P, hP⟩ := h2 h.le (by rw [him]; exact hα)
      refine ⟨P, (hP 1 le_rfl).trans ?_⟩
      rw [e, mul_one_div]
      exact div_le_div_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) hx0.le
  have h := dlmf_10_40_11 (ν : ℂ) le_rfl P
  have hV : ν ^ 2 ≤ V ^ 2 := sq_le_sq' (by linarith [abs_le.1 hν]) (abs_le.1 hν).2
  have ha : ‖hankelA (ν : ℂ) 1‖ ≤ (4 * V ^ 2 + 1) / 8 := by
    rw [← hankelAr_ofReal, norm_real, Real.norm_eq_abs, show hankelAr ν 1 = (4 * ν ^ 2 - 1) / 8 by simp [hankelAr], abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    gcongr
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg ν]
  have hb : ‖(ν : ℂ) ^ 2 - 1 / 4‖ ≤ V ^ 2 + 1 := by
    rw [show (ν : ℂ) ^ 2 - 1 / 4 = ((ν ^ 2 - 1 / 4 : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg ν]
  have hO := olverVar_nonneg P.γ 1
  have hχx : χ / x ≤ χ := div_le_self (by positivity) hx
  refine ⟨besselKRem ν 1 w, h.trans ?_, by rw [dlmf_10_40_10 ν 1 w]; simp [hankelA_zero]⟩
  calc _ ≤ 2 * ((4 * V ^ 2 + 1) / 8) * (χ / x) * Real.exp ((V ^ 2 + 1) * χ) := by
        gcongr; exact hP.trans hχx
    _ = _ := by ring

/-- `ker_ν + i kei_ν` and `ber_ν + i bei_ν`: the leading behaviour, uniformly for `|ν| ≤ V`. -/
theorem kelvin_uniform (V : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ ν : ℝ, |ν| ≤ V → ∀ x : ℝ, 1 ≤ x → ∃ ρ σ : ℂ, ‖ρ‖ ≤ B / x ∧ ‖σ‖ ≤ B / x ∧
    kelvinJ ν x = ((Real.exp (x / √2) / √(2 * π * x) : ℝ) : ℂ) * cexp ((1 / √2 * x + (ν / 2 - 1 / 8) * π : ℝ) * I) * (1 + ρ) ∧
    kelvinK ν x = ((Real.exp (-(x / √2)) * √(π / (2 * x)) : ℝ) : ℂ) *
      cexp ((-(1 / √2) * x + -((ν / 2 + 1 / 8) * π) : ℝ) * I) * (1 + σ) := by
  have hp := Real.pi_pos
  obtain ⟨B₁, hB₁, h₀⟩ := besselKN_uniform V
  have h₁ := h₀ (π / 4) (by rw [abs_of_pos (by positivity)]; linarith)
  have h₂ := h₀ (-(3 * π / 4)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
  obtain ⟨c1, s1, c2, s2⟩ := cos_sin_quarter
  refine ⟨B₁ + B₁ + (1 + B₁), by positivity, fun ν hν x hx => ?_⟩
  have hx0 : 0 < x := one_pos.trans_le hx
  obtain ⟨σ, hσ, eσ⟩ := h₁ ν hν x hx
  obtain ⟨τ, hτ, eτ⟩ := h₂ ν hν x hx
  have eK : kelvinK ν x = ((Real.exp (-(x / √2)) * √(π / (2 * x)) : ℝ) : ℂ) *
      cexp ((-(1 / √2) * x + -((ν / 2 + 1 / 8) * π) : ℝ) * I) * (1 + σ) := by
    rw [(kelvinK_eq_ray ν hx0).1, eσ, besselKPre_ray _ hx0, c1, s1]
    have e : cexp ((-(ν * π / 2) : ℝ) * I) * cexp ((-(π / 4 / 2) - x * (1 / √2) : ℝ) * I) =
        cexp ((-(1 / √2) * x + -((ν / 2 + 1 / 8) * π) : ℝ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← e, mul_one_div, mul_comm (√(π / (2 * x)))]; ring
  set P : ℝ := Real.exp (x / √2) / √(2 * π * x) with hP
  have hPp : 0 < P := by positivity
  have hPc : (P : ℂ) ≠ 0 := ofReal_ne_zero.2 hPp.ne'
  have ePhi : kelvinPhi ν x = (P : ℂ) * cexp ((1 / √2 * x + (ν / 2 - 1 / 8) * π : ℝ) * I) * (1 + τ) := by
    rw [kelvinPhi_eq_ray ν hx0, eτ, besselKPre_ray _ hx0, c2, s2]
    have e : -(I * (cexp ((ν * π / 2 : ℝ) * I) * cexp ((-(-(3 * π / 4) / 2) - x * -(1 / √2) : ℝ) * I))) =
        cexp ((1 / √2 * x + (ν / 2 - 1 / 8) * π : ℝ) * I) := by
      rw [← Complex.exp_add, ← neg_mul, show -I = cexp ((-(π / 2) : ℝ) * I) by
        rw [ofReal_neg, neg_mul, Complex.exp_neg, show (((π / 2 : ℝ) : ℂ)) * I = π / 2 * I by push_cast; ring,
          Complex.exp_pi_div_two_mul_I, inv_I], ← Complex.exp_add]
      congr 1; push_cast; ring
    have e2 : P = √(π / (2 * x)) * Real.exp (-(x * -(1 / √2))) / π := by
      rw [hP, show -(x * -(1 / √2)) = x / √2 by ring, div_eq_mul_one_div, ← sqrt_pre_div_pi hx0]; ring
    rw [← e, e2, ofReal_div (√(π / (2 * x)) * Real.exp (-(x * -(1 / √2)))) π]; ring
  set E := cexp ((1 / √2 * x + (ν / 2 - 1 / 8) * π : ℝ) * I) with hE
  have hEn : ‖E‖ = 1 := norm_exp_ofReal_mul_I _
  set Φ : ℂ := I / π * cexp ((2 * ν * π : ℝ) * I) * kelvinK ν x with hΦ
  -- the exponentially small term
  have hsmall : ‖Φ‖ ≤ P * ((1 + B₁) / x) := by
    have n1 : ‖Φ‖ = 1 / π * (Real.exp (-(x / √2)) * √(π / (2 * x)) * ‖1 + σ‖) := by
      rw [hΦ, eK, norm_mul, norm_mul, norm_mul, norm_mul, norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I, norm_div, norm_I,
        norm_real, norm_real, Real.norm_of_nonneg hp.le, Real.norm_of_nonneg (by positivity)]; ring
    have n2 : ‖1 + σ‖ ≤ 1 + B₁ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one]; gcongr; exact hσ.trans (div_le_self hB₁ hx)
    have n3 : Real.exp (-(x / √2)) ≤ Real.exp (x / √2) / x := by
      rw [le_div_iff₀ hx0]
      have a : x ≤ Real.exp (x / √2) * Real.exp (x / √2) := by
        rw [← Real.exp_add]
        have hs : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have : x / 2 ≤ x / √2 := div_le_div_of_nonneg_left hx0.le (by positivity) hs
        have := Real.add_one_le_exp (x / √2 + x / √2)
        linarith
      calc _ ≤ Real.exp (-(x / √2)) * (Real.exp (x / √2) * Real.exp (x / √2)) := by gcongr
        _ = Real.exp (x / √2) := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [n1, hP, div_eq_mul_one_div (Real.exp (x / √2)) (√(2 * π * x)), ← sqrt_pre_div_pi hx0]
    calc _ ≤ 1 / π * (Real.exp (x / √2) / x * √(π / (2 * x)) * (1 + B₁)) := by gcongr
      _ = _ := by ring
  have h1 : kelvinJ ν x = kelvinPhi ν x + Φ := by rw [kelvinPhi]; ring
  clear_value Φ E P
  refine ⟨τ + Φ / ((P : ℂ) * E), σ, ?_, hσ.trans (div_le_div_of_nonneg_right (by linarith) hx0.le), ?_, eK⟩
  · refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_mul, hEn, mul_one, norm_real, Real.norm_of_nonneg hPp.le]
    have : ‖Φ‖ / P ≤ (1 + B₁) / x := by rw [div_le_iff₀ hPp]; exact hsmall.trans_eq (mul_comm _ _)
    calc _ ≤ B₁ / x + (1 + B₁) / x := add_le_add hτ this
      _ = (B₁ + (1 + B₁)) / x := by ring
      _ ≤ _ := by gcongr; linarith
  · have hE0 : E ≠ 0 := by rw [← norm_ne_zero_iff, hEn]; exact one_ne_zero
    rw [h1, ePhi]; field_simp; ring

/-! ### Joint continuity -/

theorem continuousOn_kelvinJ₂ : ContinuousOn (fun p : ℝ × ℝ => kelvinJ p.1 p.2) {p | 0 < p.2} := by
  have h : ContinuousOn (fun p : ℝ × ℝ => cexp (p.1 * π * I) * besselJ p.1 (p.2 * cexp (-π / 4 * I))) {p | 0 < p.2} := by
    refine (by fun_prop : Continuous fun p : ℝ × ℝ => cexp (p.1 * π * I)).continuousOn.mul ?_
    refine continuousOn_besselJ₂.comp (f := fun p : ℝ × ℝ => ((p.1 : ℂ), (p.2 : ℂ) * cexp (-π / 4 * I))) (by fun_prop) fun p hp => ?_
    rw [mem_ofPred_eq, show (-π / 4 * I : ℂ) = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring, re_ofReal_mul, exp_ofReal_mul_I_re,
      Real.cos_neg, Real.cos_pi_div_four]
    have : (0 : ℝ) < p.2 := hp
    positivity
  refine h.congr fun p hp => ?_
  rw [← kelvinBer_add_bei]
  exact (dlmf_10_61_1 p.1 (le_of_lt hp)).2.1

theorem continuousOn_kelvinK₂ : ContinuousOn (fun p : ℝ × ℝ => kelvinK p.1 p.2) {p | 0 < p.2} := by
  have hm : MapsTo (fun p : ℝ × ℝ => ((p.1 : ℂ), (p.2 : ℂ) * cexp (-π / 4 * I))) {p | 0 < p.2} {p | 0 < p.2.re} := fun p hp => by
    rw [mem_ofPred_eq, show (-π / 4 * I : ℂ) = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring, re_ofReal_mul, exp_ofReal_mul_I_re,
      Real.cos_neg, Real.cos_pi_div_four]
    have : (0 : ℝ) < p.2 := hp
    positivity
  have hf : Continuous fun p : ℝ × ℝ => ((p.1 : ℂ), (p.2 : ℂ) * cexp (-π / 4 * I)) := by fun_prop
  have h : ContinuousOn (fun p : ℝ × ℝ => -(1 / 2 * π * I * cexp (-(p.1 * π * I)) *
      hankelH2 p.1 (p.2 * cexp (-π / 4 * I)))) {p | 0 < p.2} := by
    refine ((by fun_prop : Continuous fun p : ℝ × ℝ => 1 / 2 * π * I * cexp (-(p.1 * π * I))).continuousOn.mul ?_).neg
    exact (continuousOn_besselJ₂.comp hf.continuousOn hm).sub (continuousOn_const.mul (continuousOn_besselY₂.comp hf.continuousOn hm))
  refine h.congr fun p hp => ?_
  rw [← kelvinKer_add_kei]
  exact (dlmf_10_61_2 p.1 hp).2.2

theorem KelvinFamily.continuousOn_deriv {F D : ℝ → ℝ → ℂ} {T : ℝ → ℝ → ℝ} (hF : KelvinFamily F D T)
    (hc : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) {p | 0 < p.2}) :
    ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) {p | 0 < p.2} := by
  have h : ContinuousOn (fun p : ℝ × ℝ => ((1 / √2 : ℝ) : ℂ) * (1 - I) * F (p.1 + 1) p.2 + ((p.1 / p.2 : ℝ) : ℂ) * F p.1 p.2)
      {p | 0 < p.2} := by
    refine (continuousOn_const.mul ?_).add (ContinuousOn.mul ?_ hc)
    · exact hc.comp (f := fun p : ℝ × ℝ => (p.1 + 1, p.2)) (by fun_prop) fun p hp => hp
    · exact continuous_ofReal.comp_continuousOn (continuousOn_fst.div continuousOn_snd fun p hp => ne_of_gt hp)
  exact h.congr fun p hp => hF.deriv_eq p.1 p.2 hp

/-- If the branch for large `x` is uniform in `ν`, the phase is jointly continuous. -/
theorem KelvinFamily.continuousOn_phase {F D : ℝ → ℝ → ℂ} {T : ℝ → ℝ → ℝ} (hF : KelvinFamily F D T) {U : Set ℝ} {s : ℝ}
    {c : ℝ → ℝ} (hcc : Continuous c) (hc : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) {p | 0 < p.2})
    (hne : ∀ ν ∈ U, ∀ x, 0 < x → F ν x ≠ 0) (hT : ∀ ν ∈ U, ∀ x, 0 < x → HasDerivAt (T ν) (D ν x / F ν x).im x)
    (hbr : ∀ V : ℝ, ∃ X : ℝ, 0 < X ∧ ∀ ν ∈ U, |ν| ≤ V → 0 < (F ν X * cexp (-((s * X + c ν : ℝ) * I))).re ∧
      T ν X = s * X + c ν + arg (F ν X * cexp (-((s * X + c ν : ℝ) * I)))) :
    ContinuousOn (fun p : ℝ × ℝ => T p.1 p.2) (U ×ˢ Ioi 0) := by
  have hD := hF.continuousOn_deriv hc
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  rintro ⟨⟨ν₀, x₀⟩, hν₀, hx₀⟩
  have hx₀' : (0 : ℝ) < x₀ := hx₀
  obtain ⟨X, hX, hb⟩ := hbr (|ν₀| + 1)
  set δ := min X x₀ / 2
  have hδ : 0 < δ := by positivity
  have hδX : δ < X := by have := min_le_left X x₀; simp only [δ]; linarith
  have hδx : δ < x₀ := by have := min_le_right X x₀; simp only [δ]; linarith
  -- the integrand, continued constantly to the left of `δ`
  set ω : U → ℝ → ℝ := fun ν t => (D ν (max t δ) / F ν (max t δ)).im
  have hω : Continuous ω.uncurry := by
    have m : ∀ p : U × ℝ, ((p.1 : ℝ), max p.2 δ) ∈ {p : ℝ × ℝ | 0 < p.2} := fun p => lt_max_of_lt_right hδ
    have g : Continuous fun p : U × ℝ => ((p.1 : ℝ), max p.2 δ) := by fun_prop
    exact continuous_im.comp ((hD.comp_continuous g m).div (hc.comp_continuous g m) fun p =>
      hne p.1 p.1.2 _ (lt_max_of_lt_right hδ))
  have hprim := intervalIntegral.continuous_parametric_primitive_of_continuous (μ := MeasureTheory.volume) (a₀ := X) hω
  have heq : ∀ ν : U, ∀ x, δ ≤ x → T ν x = T ν X + ∫ t in X..x, ω ν t := fun ν x hx => by
    have h1 : ∫ t in X..x, ω ν t = T ν x - T ν X := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_)
        ((hω.comp (by fun_prop : Continuous fun t : ℝ => (ν, t))).intervalIntegrable _ _)
      have ht' : δ ≤ t := (le_inf hδX.le hx).trans ht.1
      have := hT ν ν.2 t (hδ.trans_le ht')
      simp only [ω, max_eq_left ht']; exact this
    rw [h1]; ring
  -- `T_ν(X)` near `ν₀`
  have hTX : ContinuousAt (fun ν : U => T ν X) ⟨ν₀, hν₀⟩ := by
    have g : Continuous fun ν : U => F ν X * cexp (-((s * X + c ν : ℝ) * I)) :=
      (hc.comp_continuous (by fun_prop : Continuous fun ν : U => ((ν : ℝ), X)) fun _ => hX).mul (by fun_prop)
    have h1 : ContinuousAt (fun ν : U => s * X + c ν + arg (F ν X * cexp (-((s * X + c ν : ℝ) * I)))) ⟨ν₀, hν₀⟩ :=
      (by fun_prop : Continuous fun ν : U => s * X + c ν).continuousAt.add
        (ContinuousAt.comp (g := arg) (continuousAt_arg (Or.inl (hb ν₀ hν₀ (by linarith)).1)) g.continuousAt)
    refine h1.congr ?_
    have : ∀ᶠ ν : U in 𝓝 ⟨ν₀, hν₀⟩, |(ν : ℝ)| < |ν₀| + 1 :=
      (continuous_subtypeVal.abs.continuousAt).eventually (gt_mem_nhds (by simp))
    filter_upwards [this] with ν hν using (hb ν ν.2 hν.le).2.symm
  set q : (U ×ˢ Ioi (0 : ℝ) : Set (ℝ × ℝ)) → U × ℝ := fun p => (⟨p.1.1, p.2.1⟩, p.1.2)
  have hq : Continuous q := by fun_prop
  have h2 : ContinuousAt (fun p : (U ×ˢ Ioi (0 : ℝ) : Set (ℝ × ℝ)) => T (q p).1 X + ∫ t in X..(q p).2, ω (q p).1 t)
      ⟨(ν₀, x₀), hν₀, hx₀⟩ :=
    (ContinuousAt.comp (g := fun ν : U => T ν X) (f := fun p => (q p).1) hTX (by fun_prop)).add
      (hprim.comp hq).continuousAt
  refine h2.congr ?_
  have : ∀ᶠ p : (U ×ˢ Ioi (0 : ℝ) : Set (ℝ × ℝ)) in 𝓝 ⟨(ν₀, x₀), hν₀, hx₀⟩, δ < p.1.2 :=
    (by fun_prop : Continuous fun p : (U ×ˢ Ioi (0 : ℝ) : Set (ℝ × ℝ)) => p.1.2).continuousAt.eventually (lt_mem_nhds hδx)
  filter_upwards [this] with p hp using (heq (q p).1 _ hp.le).symm

/-- The branch from `W = P e^{i(st+c)}(1 + ρ)`, `|ρ| < 1` on `[X, ∞)`. -/
theorem phaseOf_eq_arg {W : ℝ → ℂ} {P : ℝ → ℝ} {s c C X : ℝ} (hX : 0 < X) (hc : ContinuousOn W (Ici X)) (hP : ∀ t, X ≤ t → 0 < P t)
    (h : ∀ t, X ≤ t → ∃ ρ : ℂ, ‖ρ‖ ≤ C / t ∧ W t = (P t : ℂ) * cexp ((s * t + c : ℝ) * I) * (1 + ρ)) (hCX : C < X) :
    ∀ t, X ≤ t → 0 < (W t * cexp (-((s * t + c : ℝ) * I))).re ∧
      phaseOf W s c t = s * t + c + arg (W t * cexp (-((s * t + c : ℝ) * I))) := by
  have hre : ∀ t, X ≤ t → 0 < (W t * cexp (-((s * t + c : ℝ) * I))).re := fun t ht => by
    obtain ⟨ρ, h1, h2⟩ := h t ht
    have hE : cexp ((s * t + c : ℝ) * I) * cexp (-((s * t + c : ℝ) * I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [h2, show (P t : ℂ) * cexp ((s * t + c : ℝ) * I) * (1 + ρ) * cexp (-((s * t + c : ℝ) * I)) = (P t : ℂ) * (1 + ρ) by
      linear_combination (P t : ℂ) * (1 + ρ) * hE, re_ofReal_mul, add_re, one_re]
    have h3 : ‖ρ‖ < 1 := h1.trans_lt (by rw [div_lt_one (hX.trans_le ht)]; linarith)
    have := neg_abs_le ρ.re
    have := abs_re_le_norm ρ
    exact mul_pos (hP t ht) (by linarith)
  exact fun t ht => ⟨hre t ht, phaseOf_eq (isPhaseAt_arg hc hre (tendsto_direction hP h)) ht⟩

/-- **§10.68(i)**: `φ_ν(x)` is continuous in `(ν, x)`, `ν` real, `x > 0`. -/
theorem continuousOn_kelvinPhaseN₂ : ContinuousOn (fun p : ℝ × ℝ => kelvinPhaseN p.1 p.2) (univ ×ˢ Ioi 0) := by
  refine kelvinFamily_K.continuousOn_phase (s := -(1 / √2)) (c := fun ν => -((ν / 2 + 1 / 8) * π)) (by fun_prop) continuousOn_kelvinK₂
    (fun ν _ x hx => kelvinK_ne_zero ν hx) (fun ν _ x hx => (kelvinPhaseN_spec ν hx).2) fun V => ?_
  obtain ⟨B, hB, h⟩ := kelvin_uniform V
  refine ⟨B + 1, by positivity, fun ν _ hν => ?_⟩
  have hc : ContinuousOn (kelvinK ν) (Ici (B + 1)) := fun x hx =>
    (kelvinJet_K ν x (lt_of_lt_of_le (by positivity) hx)).1.continuousAt.continuousWithinAt
  exact phaseOf_eq_arg (P := fun x => Real.exp (-(x / √2)) * √(π / (2 * x))) (C := B) (by positivity) hc
    (fun t ht => by have := Real.pi_pos; have : 0 < t := lt_of_lt_of_le (by positivity) ht; positivity)
    (fun t ht => by
      obtain ⟨-, σ, -, a, -, b⟩ := h ν hν t (by linarith)
      exact ⟨σ, a, b⟩) (by linarith) _ le_rfl

/-- **§10.68(i)**: `θ_ν(x)` is continuous in `(ν, x)`, `x > 0`, for `ν` such that `ber_ν + i bei_ν` has no positive zeros. -/
theorem continuousOn_kelvinTheta₂ :
    ContinuousOn (fun p : ℝ × ℝ => kelvinTheta p.1 p.2) ({ν | ∀ x, 0 < x → kelvinJ ν x ≠ 0} ×ˢ Ioi 0) := by
  refine kelvinFamily_J.continuousOn_phase (s := 1 / √2) (c := fun ν => (ν / 2 - 1 / 8) * π) (by fun_prop) continuousOn_kelvinJ₂
    (fun ν hν => hν) (fun ν hν x hx => (kelvinTheta_spec hx fun t ht => hν t (hx.trans_le ht)).2) fun V => ?_
  obtain ⟨B, hB, h⟩ := kelvin_uniform V
  refine ⟨B + 1, by positivity, fun ν _ hν => ?_⟩
  have hc : ContinuousOn (kelvinJ ν) (Ici (B + 1)) := fun x hx =>
    (hasDerivAt_kelvinJ ν (lt_of_lt_of_le (by positivity) hx)).continuousAt.continuousWithinAt
  exact phaseOf_eq_arg (P := fun x => Real.exp (x / √2) / √(2 * π * x)) (C := B) (by positivity) hc
    (fun t ht => by have := Real.pi_pos; have : 0 < t := lt_of_lt_of_le (by positivity) ht; positivity)
    (fun t ht => by
      obtain ⟨ρ, -, a, -, b, -⟩ := h ν hν t (by linarith)
      exact ⟨ρ, a, b⟩) (by linarith) _ le_rfl

/-- In particular on `[−1, ∞) × (0, ∞)`. -/
theorem continuousOn_kelvinTheta_Ici : ContinuousOn (fun p : ℝ × ℝ => kelvinTheta p.1 p.2) (Ici (-1) ×ˢ Ioi 0) :=
  continuousOn_kelvinTheta₂.mono (prod_mono (fun _ hν _ hx => kelvinJ_ne_zero hν hx) subset_rfl)

/-! ### (iii) Asymptotic expansions for large argument -/

/-- `∑_{m<5} L^m/m!` for `L = at + bt² + ct³ + dt⁴`, modulo `t⁵`. -/
theorem exp_poly_expansion (a b c d : ℂ) : ∃ R : ℂ → ℂ, Continuous R ∧ ∀ t : ℂ,
    ∑ m ∈ Finset.range 5, (a * t + b * t ^ 2 + c * t ^ 3 + d * t ^ 4) ^ m / (m.factorial : ℂ) =
      1 + a * t + (b + a ^ 2 / 2) * t ^ 2 + (c + a * b + a ^ 3 / 6) * t ^ 3 +
        (d + a * c + b ^ 2 / 2 + a ^ 2 * b / 2 + a ^ 4 / 24) * t ^ 4 + t ^ 5 * R t := by
  refine ⟨fun t => a^3 * b/6 + a^3 * c * t/6 + a^3 * d * t^2/6 + a^2 * b^2 * t/4 + a^2 * b * c * t^2/2 + a^2 * b * d * t^3/2 + a^2 * c^2 * t^3/4 +
      a^2 * c * d * t^4/2 + a^2 * c/2 + a^2 * d^2 * t^5/4 + a^2 * d * t/2 + a * b^3 * t^2/6 + a * b^2 * c * t^3/2 + a * b^2 * d * t^4/2 + a * b^2/2 +
      a * b * c^2 * t^4/2 + a * b * c * d * t^5 + a * b * c * t + a * b * d^2 * t^6/2 + a * b * d * t^2 + a * c^3 * t^5/6 + a * c^2 * d * t^6/2 + a * c^2 * t^2/2
      + a * c * d^2 * t^7/2 + a * c * d * t^3 + a * d^3 * t^8/6 + a * d^2 * t^4/2 + a * d + b^4 * t^3/24 + b^3 * c * t^4/6 + b^3 * d * t^5/6 +
      b^3 * t/6 + b^2 * c^2 * t^5/4 + b^2 * c * d * t^6/2 + b^2 * c * t^2/2 + b^2 * d^2 * t^7/4 + b^2 * d * t^3/2 + b * c^3 * t^6/6 +
      b * c^2 * d * t^7/2 + b * c^2 * t^3/2 + b * c * d^2 * t^8/2 + b * c * d * t^4 + b * c + b * d^3 * t^9/6 + b * d^2 * t^5/2 + b * d * t + c^4 * t^7/24
      + c^3 * d * t^8/6 + c^3 * t^4/6 + c^2 * d^2 * t^9/4 + c^2 * d * t^5/2 + c^2 * t/2 + c * d^3 * t^10/6 + c * d^2 * t^6/2 + c * d * t^2 +
      d^4 * t^11/24 + d^3 * t^7/6 + d^2 * t^3/2, by fun_prop, fun t => ?_⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast; ring

/-- `ln(1 + ∑_{k≤4} a_k t^k + O(t⁵)) = ∑_{k≤4} ℓ_k t^k + O(t⁵)`, with `a_k` in terms of `ℓ_k`. -/
theorem log_expansion (a b c d : ℂ) (A : ℝ) : ∃ C r : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 ≤ C ∧ ∀ t ρ : ℂ, ‖t‖ ≤ r → ‖ρ‖ ≤ A * ‖t‖ ^ 5 →
    ∃ z : ℂ, z = 1 + a * t + (b + a ^ 2 / 2) * t ^ 2 + (c + a * b + a ^ 3 / 6) * t ^ 3 +
      (d + a * c + b ^ 2 / 2 + a ^ 2 * b / 2 + a ^ 4 / 24) * t ^ 4 + ρ ∧ 0 < z.re ∧
      ‖log z - (a * t + b * t ^ 2 + c * t ^ 3 + d * t ^ 4)‖ ≤ C * ‖t‖ ^ 5 := by
  obtain ⟨R, hRc, hRe⟩ := exp_poly_expansion a b c d
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hRc.continuousOn
  set K := ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + 1
  have hK : 1 ≤ K := le_add_of_nonneg_left (by positivity)
  set G := |M| + |A| + K ^ 5 * 6
  have hG : 0 < G := by positivity
  refine ⟨3 / 2 * (G * 3), min (1 / K) (1 / (8 * (G * 3))), by positivity, ?_, by positivity, fun t ρ ht hρ => ?_⟩
  · exact (min_le_left _ _).trans (by rw [div_le_one (by positivity)]; exact hK)
  have ht1 : ‖t‖ ≤ 1 := (ht.trans (min_le_left _ _)).trans (by rw [div_le_one (by positivity)]; exact hK)
  have htK : K * ‖t‖ ≤ 1 := by
    have := ht.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have htG : G * 3 * ‖t‖ ≤ 1 / 8 := by
    have := ht.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hp (k : ℕ) (hk : k ≠ 0) : ‖t‖ ^ k ≤ ‖t‖ := pow_le_of_le_one (norm_nonneg _) ht1 hk
  set L := a * t + b * t ^ 2 + c * t ^ 3 + d * t ^ 4 with hL
  have hLn : ‖L‖ ≤ K * ‖t‖ := by
    calc ‖L‖ ≤ ‖a * t‖ + ‖b * t ^ 2‖ + ‖c * t ^ 3‖ + ‖d * t ^ 4‖ := norm_add₄_le ..
      _ ≤ ‖a‖ * ‖t‖ + ‖b‖ * ‖t‖ + ‖c‖ * ‖t‖ + ‖d‖ * ‖t‖ := by
        simp only [norm_mul, norm_pow]; gcongr
        · exact hp 2 (by norm_num)
        · exact hp 3 (by norm_num)
        · exact hp 4 (by norm_num)
      _ ≤ K * ‖t‖ := by
        have : 0 ≤ ‖t‖ := norm_nonneg t
        simp only [K]; nlinarith
  have hL1 : ‖L‖ ≤ 1 := hLn.trans htK
  have hex := Complex.exp_bound hL1 (n := 5) (by norm_num)
  set T := 1 + a * t + (b + a ^ 2 / 2) * t ^ 2 + (c + a * b + a ^ 3 / 6) * t ^ 3 +
      (d + a * c + b ^ 2 / 2 + a ^ 2 * b / 2 + a ^ 4 / 24) * t ^ 4 with hT
  have hpoly : ∑ m ∈ Finset.range 5, L ^ m / (m.factorial : ℂ) = T + t ^ 5 * R t := hRe t
  clear_value T L K
  -- `z = e^L(1 + ζ)`
  set η := T + ρ - cexp L with hη
  have hηn : ‖η‖ ≤ G * ‖t‖ ^ 5 := by
    have e : η = ρ - t ^ 5 * R t - (cexp L - ∑ m ∈ Finset.range 5, L ^ m / (m.factorial : ℂ)) := by rw [hpoly, hη]; ring
    have b1 : ‖t ^ 5 * R t‖ ≤ |M| * ‖t‖ ^ 5 := by
      rw [norm_mul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hM t (by simpa using ht1)).trans (le_abs_self M)) (by positivity)
    have b2 : ‖cexp L - ∑ m ∈ Finset.range 5, L ^ m / (m.factorial : ℂ)‖ ≤ K ^ 5 * 6 * ‖t‖ ^ 5 := by
      refine hex.trans ?_
      have h1 : ((Nat.succ 5 : ℕ) : ℝ) * ((Nat.factorial 5 : ℕ) * (5 : ℕ) : ℝ)⁻¹ ≤ 6 := by norm_num [Nat.factorial]
      calc _ ≤ (K * ‖t‖) ^ 5 * 6 := by gcongr
        _ = _ := by ring
    have b3 : ‖ρ‖ ≤ |A| * ‖t‖ ^ 5 := hρ.trans (by gcongr; exact le_abs_self A)
    rw [e]
    calc _ ≤ ‖ρ‖ + ‖t ^ 5 * R t‖ + ‖cexp L - ∑ m ∈ Finset.range 5, L ^ m / (m.factorial : ℂ)‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ |A| * ‖t‖ ^ 5 + |M| * ‖t‖ ^ 5 + K ^ 5 * 6 * ‖t‖ ^ 5 := by gcongr
      _ = _ := by simp only [G]; ring
  set ζ := η * cexp (-L) with hζ
  have he3 : ‖cexp (-L)‖ ≤ 3 := by
    rw [Complex.norm_exp]
    have : (-L).re ≤ 1 := by rw [neg_re]; linarith [neg_abs_le L.re, abs_re_le_norm L]
    exact (Real.exp_le_exp.2 this).trans (by linarith [Real.exp_one_lt_d9])
  have hζn : ‖ζ‖ ≤ G * 3 * ‖t‖ ^ 5 := by
    rw [hζ, norm_mul]
    calc _ ≤ G * ‖t‖ ^ 5 * 3 := by gcongr
      _ = _ := by ring
  have hζ8 : ‖ζ‖ ≤ 1 / 8 := hζn.trans ((mul_le_mul_of_nonneg_left (hp 5 (by norm_num)) (by positivity)).trans htG)
  have hz : T + ρ = cexp L * (1 + ζ) := by
    have : cexp L * cexp (-L) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [hζ, hη]; linear_combination (-(T + ρ - cexp L)) * this
  have hlog := Complex.norm_log_one_add_half_le_self (z := ζ) (by linarith)
  have h1ζ : (1 + ζ) ≠ 0 := fun h => by
    have : ζ = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hζ8; norm_num at hζ8
  have hexp : cexp (L + log (1 + ζ)) = T + ρ := by rw [Complex.exp_add, Complex.exp_log h1ζ, hz]
  have him : |(L + log (1 + ζ)).im| ≤ 1 + 3 / 16 := by
    rw [add_im]
    calc _ ≤ |L.im| + |(log (1 + ζ)).im| := abs_add_le _ _
      _ ≤ ‖L‖ + ‖log (1 + ζ)‖ := add_le_add (abs_im_le_norm _) (abs_im_le_norm _)
      _ ≤ 1 + 3 / 2 * (1 / 8) := by gcongr; exact hlog.trans (by gcongr)
      _ = _ := by norm_num
  obtain ⟨i1, i2⟩ := abs_le.1 him
  have hπ := Real.pi_gt_three
  refine ⟨T + ρ, rfl, ?_, ?_⟩
  · rw [← hexp, Complex.exp_re]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  · rw [← hexp, Complex.log_exp (by linarith) (by linarith), add_sub_cancel_left]
    refine hlog.trans ?_
    calc _ ≤ 3 / 2 * (G * 3 * ‖t‖ ^ 5) := by gcongr
      _ = _ := by ring

/-- `ℓ₁, …, ℓ₄` in 10.68.17–18, `μ = 4ν²`. -/
noncomputable def kelvinL (ν : ℝ) : Fin 4 → ℝ :=
  ![(4 * ν ^ 2 - 1) / 8, -(4 * ν ^ 2 - 1) / 16, -((4 * ν ^ 2 - 1) * (4 * ν ^ 2 - 25)) / 384,
    (4 * ν ^ 2 - 1) * (4 * ν ^ 2 - 13) / 128]

/-- `ln` of the series `∑ a_k(ν)t^k`, `t = e^{3πi/4}y`, `y` real. -/
theorem kelvin_log_series (ν A : ℝ) : ∃ C r : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (y : ℝ) (ρ : ℂ), |y| ≤ r → ‖ρ‖ ≤ A * |y| ^ 5 →
    ∃ z : ℂ, z = ∑ k ∈ Finset.range 5, (hankelAr ν k : ℂ) * (y : ℂ) ^ k * cexp ((k * (3 * π / 4) : ℝ) * I) + ρ ∧ 0 < z.re ∧
      |Real.log ‖z‖ - (-(kelvinL ν 0 / √2) * y + kelvinL ν 2 / √2 * y ^ 3 - kelvinL ν 3 * y ^ 4)| ≤ C * |y| ^ 5 ∧
      |arg z - (kelvinL ν 0 / √2 * y - kelvinL ν 1 * y ^ 2 + kelvinL ν 2 / √2 * y ^ 3)| ≤ C * |y| ^ 5 := by
  obtain ⟨C, r, hr, -, hC, h⟩ := log_expansion (kelvinL ν 0) (kelvinL ν 1) (kelvinL ν 2) (kelvinL ν 3) A
  refine ⟨C, r, hr, hC, fun y ρ hy hρ => ?_⟩
  obtain ⟨-, hu, -⟩ := cexp_quarter_pi
  set b : ℂ := ((1 / √2 : ℝ) : ℂ) * (-1 + I) with hb
  have hbn : ‖b‖ = 1 := by
    have := cexp_three_quarter_pow 1
    rw [pow_one, ← hb] at this
    rw [← this, norm_exp_ofReal_mul_I]
  have hbt : ‖b * y‖ = |y| := by rw [norm_mul, hbn, one_mul, norm_real, Real.norm_eq_abs]
  obtain ⟨z, hz, hz0, hlog⟩ := h (b * y) ρ (by rwa [hbt]) (by rwa [hbt])
  have p2 : b ^ 2 = -I := by rw [hb]; linear_combination (-1 + I) ^ 2 * hu + 1 / 2 * I_sq
  have p3 : b ^ 3 = ((1 / √2 : ℝ) : ℂ) * (1 + I) := by rw [pow_succ, p2, hb]; linear_combination -((1 / √2 : ℝ) : ℂ) * I_sq
  have p4 : b ^ 4 = -1 := by rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, p2]; linear_combination I_sq
  have eL : (kelvinL ν 0 : ℂ) * (b * y) + kelvinL ν 1 * (b * y) ^ 2 + kelvinL ν 2 * (b * y) ^ 3 + kelvinL ν 3 * (b * y) ^ 4 =
      ((-(kelvinL ν 0 / √2) * y + kelvinL ν 2 / √2 * y ^ 3 - kelvinL ν 3 * y ^ 4 : ℝ) : ℂ) +
        ((kelvinL ν 0 / √2 * y - kelvinL ν 1 * y ^ 2 + kelvinL ν 2 / √2 * y ^ 3 : ℝ) : ℂ) * I := by
    rw [mul_pow b (y : ℂ) 2, mul_pow b (y : ℂ) 3, mul_pow b (y : ℂ) 4, p2, p3, p4, hb]; push_cast; ring
  rw [eL, hbt] at hlog
  refine ⟨z, ?_, hz0, ?_, ?_⟩
  · rw [hz]
    congr 1
    simp only [cexp_three_quarter_pow, ← hb, Finset.sum_range_succ, Finset.sum_range_zero]
    have a0 : hankelAr ν 0 = 1 := by simp [hankelAr]
    have a1 : hankelAr ν 1 = kelvinL ν 0 := by simp [hankelAr, kelvinL]
    have a2 : hankelAr ν 2 = kelvinL ν 1 + kelvinL ν 0 ^ 2 / 2 := by
      simp only [hankelAr, kelvinL, Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial, Matrix.cons_val]
      push_cast; ring
    have a3 : hankelAr ν 3 = kelvinL ν 2 + kelvinL ν 0 * kelvinL ν 1 + kelvinL ν 0 ^ 3 / 6 := by
      simp only [hankelAr, kelvinL, Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial, Matrix.cons_val]
      push_cast; ring
    have a4 : hankelAr ν 4 = kelvinL ν 3 + kelvinL ν 0 * kelvinL ν 2 + kelvinL ν 1 ^ 2 / 2 + kelvinL ν 0 ^ 2 * kelvinL ν 1 / 2 +
        kelvinL ν 0 ^ 4 / 24 := by
      simp only [hankelAr, kelvinL, Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial, Matrix.cons_val]
      push_cast; ring
    rw [a0, a1, a2, a3, a4]; push_cast; ring
  · have := (abs_re_le_norm _).trans hlog
    rwa [sub_re, log_re, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero] at this
  · have := (abs_im_le_norm _).trans hlog
    rwa [sub_im, log_im, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add] at this

/-- `ln M_ν`, `θ_ν`, `ln N_ν`, `φ_ν` together; `y = 1/x`. -/
theorem kelvin_log_phase (ν : ℝ) : ∃ C X : ℝ, 1 ≤ X ∧ 0 ≤ C ∧ ∀ x : ℝ, X ≤ x →
    |Real.log (kelvinM ν x) - (Real.log (Real.exp (x / √2) / √(2 * π * x)) +
      (-(kelvinL ν 0 / √2) * x⁻¹ + kelvinL ν 2 / √2 * x⁻¹ ^ 3 - kelvinL ν 3 * x⁻¹ ^ 4))| ≤ C / x ^ 5 ∧
    |kelvinTheta ν x - (1 / √2 * x + (ν / 2 - 1 / 8) * π +
      (kelvinL ν 0 / √2 * x⁻¹ - kelvinL ν 1 * x⁻¹ ^ 2 + kelvinL ν 2 / √2 * x⁻¹ ^ 3))| ≤ C / x ^ 5 ∧
    |Real.log (kelvinN ν x) - (Real.log (Real.exp (-(x / √2)) * √(π / (2 * x))) +
      (-(kelvinL ν 0 / √2) * (-x⁻¹) + kelvinL ν 2 / √2 * (-x⁻¹) ^ 3 - kelvinL ν 3 * (-x⁻¹) ^ 4))| ≤ C / x ^ 5 ∧
    |kelvinPhaseN ν x - (-(1 / √2) * x + -((ν / 2 + 1 / 8) * π) +
      (kelvinL ν 0 / √2 * (-x⁻¹) - kelvinL ν 1 * (-x⁻¹) ^ 2 + kelvinL ν 2 / √2 * (-x⁻¹) ^ 3))| ≤ C / x ^ 5 ∧ 0 < kelvinM ν x := by
  have hp := Real.pi_pos
  obtain ⟨A, X₁, hX₁, h₁⟩ := kelvinJ_expansion ν 5
  obtain ⟨B, X₂, hX₂, h₂⟩ := kelvin_expansion ν 5
  obtain ⟨C, r, hr, hC, h⟩ := kelvin_log_series ν (|A| + |B|)
  set X := max X₁ (max X₂ (max 1 (1 / r)))
  have hX1 : 1 ≤ X := le_max_of_le_left hX₁
  have hX0 : 0 < X := one_pos.trans_le hX1
  have pw (x : ℝ) (hx : 0 < x) : |x⁻¹| ^ 5 = 1 / x ^ 5 := by rw [abs_of_pos (inv_pos.2 hx), inv_pow, one_div]
  have hyr (x : ℝ) (hx : X ≤ x) : |x⁻¹| ≤ r := by
    have hx0 := hX0.trans_le hx
    rw [abs_of_pos (inv_pos.2 hx0)]
    have : 1 / r ≤ x := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
    rw [div_le_iff₀ hr] at this
    rw [inv_le_iff_one_le_mul₀ hx0]; linarith
  -- the two families: `W = P e^{i(sx+c)} z(x)`, `z` in the right half plane
  have fam {W : ℝ → ℂ} {P : ℝ → ℝ} {s c : ℝ} {y : ℝ → ℝ} (hW : ContinuousOn W (Ici X)) (hP : ∀ x, X ≤ x → 0 < P x)
      (hy : ∀ x, X ≤ x → |y x| = |x⁻¹|)
      (hdir : Tendsto (fun t => W t * cexp (-((s * t + c : ℝ) * I)) / ‖W t‖) atTop (𝓝 1))
      (he : ∀ x, X ≤ x → ∃ ρ : ℂ, ‖ρ‖ ≤ (|A| + |B|) * |y x| ^ 5 ∧ W x = (P x : ℂ) * cexp ((s * x + c : ℝ) * I) *
        (∑ k ∈ Finset.range 5, (hankelAr ν k : ℂ) * (y x : ℂ) ^ k * cexp ((k * (3 * π / 4) : ℝ) * I) + ρ)) :
      ∀ x, X ≤ x → |Real.log ‖W x‖ - (Real.log (P x) +
          (-(kelvinL ν 0 / √2) * y x + kelvinL ν 2 / √2 * y x ^ 3 - kelvinL ν 3 * y x ^ 4))| ≤ C / x ^ 5 ∧
        |phaseOf W s c x - (s * x + c + (kelvinL ν 0 / √2 * y x - kelvinL ν 1 * y x ^ 2 + kelvinL ν 2 / √2 * y x ^ 3))| ≤
          C / x ^ 5 ∧ 0 < ‖W x‖ := by
    have key : ∀ x, X ≤ x → ∃ z : ℂ, 0 < z.re ∧ W x * cexp (-((s * x + c : ℝ) * I)) = (P x : ℂ) * z ∧ ‖W x‖ = P x * ‖z‖ ∧
        |Real.log ‖z‖ - (-(kelvinL ν 0 / √2) * y x + kelvinL ν 2 / √2 * y x ^ 3 - kelvinL ν 3 * y x ^ 4)| ≤ C * |y x| ^ 5 ∧
        |arg z - (kelvinL ν 0 / √2 * y x - kelvinL ν 1 * y x ^ 2 + kelvinL ν 2 / √2 * y x ^ 3)| ≤ C * |y x| ^ 5 := fun x hx => by
      obtain ⟨ρ, h1, h2⟩ := he x hx
      obtain ⟨z, hz, z0, z1, z2⟩ := h (y x) ρ (by rw [hy x hx]; exact hyr x hx) h1
      rw [← hz] at h2
      have hE : cexp ((s * x + c : ℝ) * I) * cexp (-((s * x + c : ℝ) * I)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      refine ⟨z, z0, ?_, ?_, z1, z2⟩
      · rw [h2]; linear_combination (P x : ℂ) * z * hE
      · rw [h2, norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg (hP x hx).le]
    have hph := isPhaseAt_arg hW (fun t ht => by
      obtain ⟨z, z0, e, -⟩ := key t ht
      rw [e, re_ofReal_mul]; exact mul_pos (hP t ht) z0) hdir
    intro x hx
    have hx0 := hX0.trans_le hx
    obtain ⟨z, z0, e, n, z1, z2⟩ := key x hx
    have hz : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 fun h0 => by rw [h0, zero_re] at z0; exact lt_irrefl _ z0
    rw [hy x hx, pw x hx0, mul_one_div] at z1 z2
    refine ⟨?_, ?_, ?_⟩
    · rw [n, Real.log_mul (hP x hx).ne' hz, add_sub_add_left_eq_sub]; exact z1
    · rw [phaseOf_eq hph hx, e, Complex.arg_ofReal_mul (hP x hx), add_sub_add_left_eq_sub]; exact z2
    · rw [n]; exact mul_pos (hP x hx) (lt_of_le_of_ne (norm_nonneg _) hz.symm)
  have hle {K x : ℝ} (hx : X ≤ x) (hK : K ≤ |A| + |B|) : K / x ^ 5 ≤ (|A| + |B|) * |x⁻¹| ^ 5 := by
    have hx0 := hX0.trans_le hx
    rw [pw x hx0, mul_one_div]; gcongr
  have hcJ : ContinuousOn (kelvinJ ν) (Ici X) := fun x hx =>
    (hasDerivAt_kelvinJ ν (hX0.trans_le hx)).continuousAt.continuousWithinAt
  have hcK : ContinuousOn (kelvinK ν) (Ici X) := fun x hx =>
    (kelvinJet_K ν x (hX0.trans_le hx)).1.continuousAt.continuousWithinAt
  have f1 := fam (P := fun x => Real.exp (x / √2) / √(2 * π * x)) (y := fun x => x⁻¹) hcJ
    (fun x hx => by have := hX0.trans_le hx; positivity) (fun _ _ => rfl) (kelvin_direction ν).1 (fun x hx => by
      obtain ⟨ρ, a, e⟩ := h₁ x ((le_max_left _ _).trans hx)
      refine ⟨ρ, a.trans (hle hx ((le_abs_self A).trans (le_add_of_nonneg_right (abs_nonneg _)))), e.trans ?_⟩
      congr 2
      exact Finset.sum_congr rfl fun k _ => by rw [div_eq_mul_inv, ← inv_pow]; push_cast; ring)
  have hk (k : ℕ) : cexp ((-(k * (π / 4)) : ℝ) * I) = (-1) ^ k * cexp ((k * (3 * π / 4) : ℝ) * I) := by
    rw [show (-1 : ℂ) ^ k = cexp ((-(k * π) : ℝ) * I) by
      rw [ofReal_neg, neg_mul, Complex.exp_neg, ← inv_inv ((-1 : ℂ) ^ k), inv_inj, ← inv_pow, inv_neg_one,
        ← Complex.exp_pi_mul_I, ← Complex.exp_natCast_mul]
      congr 1; push_cast; ring, ← Complex.exp_add]
    congr 1; push_cast; ring
  have f2 := fam (P := fun x => Real.exp (-(x / √2)) * √(π / (2 * x))) (y := fun x => -x⁻¹) hcK
    (fun x hx => by have := hX0.trans_le hx; positivity) (fun _ _ => abs_neg _) (kelvin_direction ν).2 (fun x hx => by
      obtain ⟨ρ, -, -, -, ⟨a, -, -, -⟩, e, -, -, -⟩ := h₂ x (((le_max_left _ _).trans (le_max_right _ _)).trans hx)
      refine ⟨ρ, ?_, e.trans ?_⟩
      · rw [abs_neg]; exact a.trans (hle hx ((le_abs_self B).trans (le_add_of_nonneg_left (abs_nonneg _))))
      · rw [show -(x / √2 + (ν / 2 + 1 / 8) * π) = -(1 / √2) * x + -((ν / 2 + 1 / 8) * π) by ring]
        congr 2
        exact Finset.sum_congr rfl fun k _ => by rw [hk, div_eq_mul_inv, ← inv_pow, ofReal_neg, neg_pow]; push_cast; ring)
  refine ⟨C, X, hX1, hC, fun x hx => ?_⟩
  rw [kelvinM_eq_norm, kelvinN_eq_norm]
  exact ⟨(f1 x hx).1, (f1 x hx).2.1, (f2 x hx).1, (f2 x hx).2.1, (f1 x hx).2.2⟩

/-- **DLMF 10.68.17**, `μ = 4ν²`. -/
theorem dlmf_10_68_17 (ν : ℝ) {μ : ℝ} (hμ : μ = 4 * ν ^ 2) : ∃ C X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∃ ρ : ℝ, |ρ| ≤ C / x ^ 5 ∧
    Real.log (kelvinM ν x) = x / √2 - 1 / 2 * Real.log (2 * π * x) - (μ - 1) / (8 * √2) * (1 / x) -
      (μ - 1) * (μ - 25) / (384 * √2) * (1 / x ^ 3) - (μ - 1) * (μ - 13) / 128 * (1 / x ^ 4) + ρ := by
  obtain ⟨C, X, hX, -, h⟩ := kelvin_log_phase ν
  refine ⟨C, X, hX, fun x hx => ⟨_, (h x hx).1, ?_⟩⟩
  have hx0 : 0 < x := one_pos.trans_le (hX.trans hx)
  have h2 : 0 < 2 * π * x := by have := Real.pi_pos; positivity
  rw [Real.log_div (Real.exp_pos _).ne' (Real.sqrt_pos.2 h2).ne', Real.log_exp, Real.log_sqrt h2.le, hμ]
  simp only [kelvinL, Matrix.cons_val]
  ring

/-- **DLMF 10.68.18**, `μ = 4ν²`. -/
theorem dlmf_10_68_18 (ν : ℝ) {μ : ℝ} (hμ : μ = 4 * ν ^ 2) : ∃ C X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∃ ρ : ℝ, |ρ| ≤ C / x ^ 5 ∧
    kelvinTheta ν x = x / √2 + (1 / 2 * ν - 1 / 8) * π + (μ - 1) / (8 * √2) * (1 / x) + (μ - 1) / 16 * (1 / x ^ 2) -
      (μ - 1) * (μ - 25) / (384 * √2) * (1 / x ^ 3) + ρ := by
  obtain ⟨C, X, hX, -, h⟩ := kelvin_log_phase ν
  refine ⟨C, X, hX, fun x hx => ⟨_, (h x hx).2.1, ?_⟩⟩
  simp only [kelvinL, Matrix.cons_val, hμ]
  ring

/-- **DLMF 10.68.20**, `μ = 4ν²`. -/
theorem dlmf_10_68_20 (ν : ℝ) {μ : ℝ} (hμ : μ = 4 * ν ^ 2) : ∃ C X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∃ ρ : ℝ, |ρ| ≤ C / x ^ 5 ∧
    Real.log (kelvinN ν x) = -(x / √2) + 1 / 2 * Real.log (π / (2 * x)) + (μ - 1) / (8 * √2) * (1 / x) +
      (μ - 1) * (μ - 25) / (384 * √2) * (1 / x ^ 3) - (μ - 1) * (μ - 13) / 128 * (1 / x ^ 4) + ρ := by
  obtain ⟨C, X, hX, -, h⟩ := kelvin_log_phase ν
  refine ⟨C, X, hX, fun x hx => ⟨_, (h x hx).2.2.1, ?_⟩⟩
  have hx0 : 0 < x := one_pos.trans_le (hX.trans hx)
  have h2 : 0 < π / (2 * x) := by have := Real.pi_pos; positivity
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.sqrt_pos.2 h2).ne', Real.log_exp, Real.log_sqrt h2.le, hμ]
  simp only [kelvinL, Matrix.cons_val]
  ring

/-- **DLMF 10.68.21**, `μ = 4ν²`. -/
theorem dlmf_10_68_21 (ν : ℝ) {μ : ℝ} (hμ : μ = 4 * ν ^ 2) : ∃ C X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∃ ρ : ℝ, |ρ| ≤ C / x ^ 5 ∧
    kelvinPhaseN ν x = -(x / √2) - (1 / 2 * ν + 1 / 8) * π - (μ - 1) / (8 * √2) * (1 / x) + (μ - 1) / 16 * (1 / x ^ 2) +
      (μ - 1) * (μ - 25) / (384 * √2) * (1 / x ^ 3) + ρ := by
  obtain ⟨C, X, hX, -, h⟩ := kelvin_log_phase ν
  refine ⟨C, X, hX, fun x hx => ⟨_, (h x hx).2.2.2.1, ?_⟩⟩
  simp only [kelvinL, Matrix.cons_val, hμ]
  ring

/-- `exp(−ℓ₁y/√2 + ℓ₃y³/√2 + O(y⁴))`, `y` real. -/
theorem exp_expansion (a b A : ℝ) : ∃ C r : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ y η : ℝ, |y| ≤ r → |η| ≤ A * |y| ^ 4 →
    |Real.exp (-(a / √2) * y + b / √2 * y ^ 3 + η) -
      (1 - a / √2 * y + a ^ 2 / 4 * y ^ 2 + (b / √2 - a ^ 3 / (12 * √2)) * y ^ 3)| ≤ C * |y| ^ 4 := by
  set u : ℝ := 1 / √2 with hu
  have hu2 : u ^ 2 = 1 / 2 := sqrt_two_eq.2
  set R : ℝ → ℝ := fun y => a ^ 2 * b * u * y / 4 - a * b ^ 2 * u * y ^ 3 / 4 - a * b / 2 + b ^ 3 * u * y ^ 5 / 12 + b ^ 2 * y ^ 2 / 4
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (by fun_prop : Continuous R).continuousOn
  set K := |a| * |u| + |b| * |u| + |A| + 1
  have hK : 1 ≤ K := le_add_of_nonneg_left (by positivity)
  refine ⟨K ^ 4 * 5 + |M| + 6 * |A|, 1 / K, by positivity, by positivity, fun y η hy hη => ?_⟩
  have hy1 : |y| ≤ 1 := hy.trans (by rw [div_le_one (by positivity)]; exact hK)
  rw [le_div_iff₀ (by positivity)] at hy
  have hη' : |η| ≤ |A| * |y| ^ 4 := hη.trans (by gcongr; exact le_abs_self A)
  have h4 : |y| ^ 4 ≤ |y| := pow_le_of_le_one (abs_nonneg _) hy1 (by norm_num)
  have h3 : |y| ^ 3 ≤ |y| := pow_le_of_le_one (abs_nonneg _) hy1 (by norm_num)
  have h41 : |y| ^ 4 ≤ 1 := h4.trans hy1
  set E := -a * u * y + b * u * y ^ 3 with hE
  have hy0 := abs_nonneg y
  have hEn : |E| ≤ (|a| * |u| + |b| * |u|) * |y| := by
    calc |E| ≤ |-a * u * y| + |b * u * y ^ 3| := abs_add_le _ _
      _ = |a| * |u| * |y| + |b| * |u| * |y| ^ 3 := by simp only [abs_mul, abs_neg, abs_pow]
      _ ≤ |a| * |u| * |y| + |b| * |u| * |y| := by gcongr
      _ = _ := by ring
  have hEK : |E| ≤ K * |y| := hEn.trans (by gcongr; simp only [K]; linarith [abs_nonneg A])
  have hE1 : |E| ≤ 1 := hEK.trans (by linarith)
  have hηe : |η| ≤ 1 := hη'.trans ((mul_le_mul_of_nonneg_left h4 (abs_nonneg _)).trans (by
    refine le_trans ?_ (show K * |y| ≤ 1 by linarith)
    gcongr; simp only [K]; nlinarith [mul_nonneg (abs_nonneg a) (abs_nonneg u), mul_nonneg (abs_nonneg b) (abs_nonneg u)]))
  have b1 := Real.exp_bound hE1 (n := 4) (by norm_num)
  have e1 : ∑ m ∈ Finset.range 4, E ^ m / (m.factorial : ℝ) = 1 - a * u * y + a ^ 2 / 4 * y ^ 2 +
      (b * u - a ^ 3 * u / 12) * y ^ 3 + y ^ 4 * R y := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, hE, R]
    push_cast
    linear_combination (-a ^ 3 * u * y ^ 3 / 6 + a ^ 2 * b * u * y ^ 5 / 2 + a ^ 2 * y ^ 2 / 2 - a * b ^ 2 * u * y ^ 7 / 2 -
      a * b * y ^ 4 + b ^ 3 * u * y ^ 9 / 6 + b ^ 2 * y ^ 6 / 2) * hu2
  have b2 : |Real.exp E - (1 - a * u * y + a ^ 2 / 4 * y ^ 2 + (b * u - a ^ 3 * u / 12) * y ^ 3)| ≤ (K ^ 4 * 5 + |M|) * |y| ^ 4 := by
    rw [e1] at b1
    have h5 : ((Nat.succ 4 : ℕ) : ℝ) / ((Nat.factorial 4 : ℕ) * (4 : ℕ) : ℝ) ≤ 5 := by norm_num [Nat.factorial]
    have c1 : |Real.exp E - (1 - a * u * y + a ^ 2 / 4 * y ^ 2 + (b * u - a ^ 3 * u / 12) * y ^ 3 + y ^ 4 * R y)| ≤
        K ^ 4 * 5 * |y| ^ 4 := b1.trans (by
      calc _ ≤ (K * |y|) ^ 4 * 5 := by gcongr
        _ = _ := by ring)
    have c2 : |y ^ 4 * R y| ≤ |M| * |y| ^ 4 := by
      rw [abs_mul, abs_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hM y (abs_le.1 hy1)).trans (le_abs_self M)) (by positivity)
    calc _ = |(Real.exp E - (1 - a * u * y + a ^ 2 / 4 * y ^ 2 + (b * u - a ^ 3 * u / 12) * y ^ 3 + y ^ 4 * R y)) + y ^ 4 * R y| := by
          congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have b3 : |Real.exp (E + η) - Real.exp E| ≤ 6 * |A| * |y| ^ 4 := by
    have c1 := Real.abs_exp_sub_one_le hηe
    have c2 : Real.exp E ≤ Real.exp 1 := Real.exp_le_exp.2 ((le_abs_self E).trans hE1)
    rw [Real.exp_add, ← mul_sub_one, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc _ ≤ 3 * (2 * (|A| * |y| ^ 4)) := by
          gcongr
          · linarith [Real.exp_one_lt_d9]
          · linarith
      _ = _ := by ring
  have e2 : -(a / √2) * y + b / √2 * y ^ 3 + η = E + η := by rw [hE, hu]; ring
  have e3 : 1 - a / √2 * y + a ^ 2 / 4 * y ^ 2 + (b / √2 - a ^ 3 / (12 * √2)) * y ^ 3 =
      1 - a * u * y + a ^ 2 / 4 * y ^ 2 + (b * u - a ^ 3 * u / 12) * y ^ 3 := by rw [hu]; field_simp
  rw [e2, e3]
  calc _ = |(Real.exp (E + η) - Real.exp E) + (Real.exp E -
        (1 - a * u * y + a ^ 2 / 4 * y ^ 2 + (b * u - a ^ 3 * u / 12) * y ^ 3))| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- 10.68.16, 10.68.19 from 10.68.17, 10.68.20: `y = ±1/x`. -/
theorem kelvin_modulus_expansion (ν : ℝ) : ∃ C X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∃ ρ σ : ℝ, |ρ| ≤ C / x ^ 4 ∧ |σ| ≤ C / x ^ 4 ∧
    kelvinM ν x = Real.exp (x / √2) / √(2 * π * x) * (1 - kelvinL ν 0 / √2 * x⁻¹ + kelvinL ν 0 ^ 2 / 4 * x⁻¹ ^ 2 +
      (kelvinL ν 2 / √2 - kelvinL ν 0 ^ 3 / (12 * √2)) * x⁻¹ ^ 3 + ρ) ∧
    kelvinN ν x = Real.exp (-(x / √2)) * √(π / (2 * x)) * (1 - kelvinL ν 0 / √2 * (-x⁻¹) + kelvinL ν 0 ^ 2 / 4 * (-x⁻¹) ^ 2 +
      (kelvinL ν 2 / √2 - kelvinL ν 0 ^ 3 / (12 * √2)) * (-x⁻¹) ^ 3 + σ) := by
  have hp := Real.pi_pos
  obtain ⟨C, X, hX, hC, h⟩ := kelvin_log_phase ν
  obtain ⟨D, r, hr, hD, h'⟩ := exp_expansion (kelvinL ν 0) (kelvinL ν 2) (|kelvinL ν 3| + C)
  refine ⟨D, max X (1 / r), le_max_of_le_left hX, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := hX.trans ((le_max_left _ _).trans hx)
  have hx0 : 0 < x := one_pos.trans_le hx1
  have hinv : |x⁻¹| = x⁻¹ := abs_of_pos (inv_pos.2 hx0)
  have hyr : |x⁻¹| ≤ r := by
    have : 1 / r ≤ x := (le_max_right _ _).trans hx
    rw [div_le_iff₀ hr] at this
    rw [hinv, inv_le_iff_one_le_mul₀ hx0]; linarith
  have h4 : |x⁻¹| ^ 4 = 1 / x ^ 4 := by rw [hinv, inv_pow, one_div]
  obtain ⟨l1, -, l2, -, hM0⟩ := h x ((le_max_left _ _).trans hx)
  -- `M = P e^{…}`
  have fam {m P y : ℝ} (hm : 0 < m) (hP : 0 < P) (hy : |y| = |x⁻¹|) (hl : |Real.log m - (Real.log P +
      (-(kelvinL ν 0 / √2) * y + kelvinL ν 2 / √2 * y ^ 3 - kelvinL ν 3 * y ^ 4))| ≤ C / x ^ 5) :
      ∃ ρ, |ρ| ≤ D / x ^ 4 ∧ m = P * (1 - kelvinL ν 0 / √2 * y + kelvinL ν 0 ^ 2 / 4 * y ^ 2 +
        (kelvinL ν 2 / √2 - kelvinL ν 0 ^ 3 / (12 * √2)) * y ^ 3 + ρ) := by
    set δ := Real.log m - (Real.log P + (-(kelvinL ν 0 / √2) * y + kelvinL ν 2 / √2 * y ^ 3 - kelvinL ν 3 * y ^ 4)) with hδ
    have hη : |-(kelvinL ν 3 * y ^ 4) + δ| ≤ (|kelvinL ν 3| + C) * |y| ^ 4 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_pow, add_mul]
      refine add_le_add_right (hl.trans ?_) _
      rw [hy, h4, mul_one_div]
      exact div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_right₀ hx1 (by norm_num))
    have h1 := h' y _ (by rw [hy]; exact hyr) hη
    rw [hy, h4, mul_one_div] at h1
    refine ⟨_, h1, ?_⟩
    rw [add_sub_cancel]
    calc m = Real.exp (Real.log m) := (Real.exp_log hm).symm
      _ = Real.exp (Real.log P + (-(kelvinL ν 0 / √2) * y + kelvinL ν 2 / √2 * y ^ 3 + (-(kelvinL ν 3 * y ^ 4) + δ))) := by
        congr 1; rw [hδ]; ring
      _ = _ := by rw [Real.exp_add, Real.exp_log hP]
  obtain ⟨ρ, a1, a2⟩ := fam hM0 (by positivity) rfl l1
  obtain ⟨σ, b1, b2⟩ := fam ((kelvinN_strictAntiOn ν).2 x hx0) (by positivity) (abs_neg _) l2
  exact ⟨ρ, σ, a1, b1, a2, b2⟩

/-- **DLMF 10.68.16**, `μ = 4ν²`. -/
theorem dlmf_10_68_16 (ν : ℝ) {μ : ℝ} (hμ : μ = 4 * ν ^ 2) : ∃ C X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∃ ρ : ℝ, |ρ| ≤ C / x ^ 4 ∧
    kelvinM ν x = Real.exp (x / √2) / √(2 * π * x) * (1 - (μ - 1) / (8 * √2) * (1 / x) + (μ - 1) ^ 2 / 256 * (1 / x ^ 2) -
      (μ - 1) * (μ ^ 2 + 14 * μ - 399) / (6144 * √2) * (1 / x ^ 3) + ρ) := by
  obtain ⟨C, X, hX, h⟩ := kelvin_modulus_expansion ν
  refine ⟨C, X, hX, fun x hx => ?_⟩
  obtain ⟨ρ, -, a, -, e, -⟩ := h x hx
  refine ⟨ρ, a, e.trans ?_⟩
  simp only [kelvinL, Matrix.cons_val, hμ]
  ring

/-- **DLMF 10.68.19**, `μ = 4ν²`. -/
theorem dlmf_10_68_19 (ν : ℝ) {μ : ℝ} (hμ : μ = 4 * ν ^ 2) : ∃ C X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∃ ρ : ℝ, |ρ| ≤ C / x ^ 4 ∧
    kelvinN ν x = Real.exp (-(x / √2)) * √(π / (2 * x)) * (1 + (μ - 1) / (8 * √2) * (1 / x) +
      (μ - 1) ^ 2 / 256 * (1 / x ^ 2) + (μ - 1) * (μ ^ 2 + 14 * μ - 399) / (6144 * √2) * (1 / x ^ 3) + ρ) := by
  obtain ⟨C, X, hX, h⟩ := kelvin_modulus_expansion ν
  refine ⟨C, X, hX, fun x hx => ?_⟩
  obtain ⟨-, σ, -, a, -, e⟩ := h x hx
  refine ⟨σ, a, e.trans ?_⟩
  simp only [kelvinL, Matrix.cons_val, hμ]
  ring

end Azurite.DLMF
