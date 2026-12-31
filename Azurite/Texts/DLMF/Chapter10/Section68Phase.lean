/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section18Lift
public import Azurite.Texts.DLMF.Chapter10.Section21Lommel
public import Azurite.Texts.DLMF.Chapter10.Section67

@[expose] public section

/-!
# DLMF §10.68(i), (ii): Modulus and phase functions of the Kelvin functions

`M_ν`, `N_ν` are `kelvinM`, `kelvinN` (§10.62). The phases `θ_ν = kelvinTheta ν`, `φ_ν = kelvinPhaseN ν` are defined as in
DLMF: the continuous phase of `ber_ν + i bei_ν` (`ker_ν + i kei_ν`) which behaves as in 10.68.18 (10.68.21) at `∞`
(`phaseOf`; unique by `phaseOf_eq`).

**Imprecision.** DLMF asserts `M_ν(x) > 0` and that `θ_ν(x)` is continuous in `x` and `ν`, for all real `ν`. But
`M_ν(x) = |J_ν(xe^{3πi/4})|`, and for `ν < −1`, not an integer, `J_ν` has zeros which are not real; one of them is on this ray
for `ν = −3.32227…`, `x = 2.61713…`, where `M_ν(x) = 0` and `θ_ν` is discontinuous (`docs/dlmf_errata.md`). The statements
on `θ_ν` which need it have the hypothesis that `ber_ν + i bei_ν` has no zeros on `[x, ∞)`; `kelvinJ_ne_zero`,
`kelvinJ_int_ne_zero`: this holds for `ν ≥ −1` and for all integers. `N_ν(x) > 0` always. Where there is a zero on
`[x, ∞)`, `kelvinTheta ν x` is the principal value of the phase, so that 10.68.1, 10.68.3, 10.68.8–10 hold for every real `ν`.
-/

open Complex Filter Topology Set
open Finset (sum_congr range)
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### Continuous phases -/

/-- `Θ` is a continuous phase of `W` on `[x, ∞)` with `Θ(t) = st + c + o(1)`. -/
def IsPhaseAt (W : ℝ → ℂ) (s c x : ℝ) (Θ : ℝ → ℝ) : Prop :=
  ContinuousOn Θ (Ici x) ∧ (∀ t, x ≤ t → W t = (‖W t‖ : ℂ) * cexp (Θ t * I)) ∧
    (∀ t, x ≤ t → W t ≠ 0) ∧ Tendsto (fun t => Θ t - (s * t + c)) atTop (𝓝 0)

open Classical in
/-- The phase of `W` at `x`, with the branch fixed at `∞`: `st + c + o(1)`. -/
noncomputable def phaseOf (W : ℝ → ℂ) (s c x : ℝ) : ℝ :=
  if h : ∃ Θ, IsPhaseAt W s c x Θ then h.choose x else arg (W x)

/-- A continuous function with `e^{if} = 1` between `t` and `T`, `|f(T)| < π`, is `0` at `t`. -/
theorem eq_zero_of_cexp_eq_one_uIcc {f : ℝ → ℝ} {t T : ℝ} (hc : ContinuousOn f (uIcc t T))
    (h1 : ∀ u ∈ uIcc t T, cexp (f u * I) = 1) (hT : |f T| < π) : f t = 0 := by
  have hp := Real.pi_pos
  -- the values are in `2πℤ`
  have hz : ∀ u ∈ uIcc t T, ∃ n : ℤ, f u = n * (2 * π) := fun u hu => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (h1 u hu)
    refine ⟨n, ?_⟩
    have : (f u : ℂ) * I = ((n * (2 * π) : ℝ) : ℂ) * I := by rw [hn]; push_cast; ring
    exact ofReal_injective (mul_right_cancel₀ I_ne_zero this)
  by_contra hne
  have ha : 2 * π ≤ |f t| := by
    obtain ⟨n, hn⟩ := hz t left_mem_uIcc
    have hn0 : n ≠ 0 := fun h => hne (by rw [hn, h]; simp)
    rw [hn, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    nlinarith
  -- the value `π` of `|f|` is not possible
  obtain ⟨u, hu, hfu⟩ := intermediate_value_uIcc hc.abs (show π ∈ uIcc |f t| |f T| by
    rw [uIcc_of_ge (by linarith)]; exact ⟨hT.le, by linarith⟩)
  obtain ⟨n, hn⟩ := hz u hu
  dsimp only at hfu
  rw [hn, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at hfu
  have h2 : |(n : ℝ)| * 2 = 1 := by nlinarith
  have h3 : |n| * 2 = 1 := by exact_mod_cast h2
  omega

/-- A continuous function with `e^{if} = 1`, which tends to `0`, is `0`. -/
theorem eq_zero_of_cexp_eq_one {f : ℝ → ℝ} {x : ℝ} (hc : ContinuousOn f (Ici x)) (h1 : ∀ t, x ≤ t → cexp (f t * I) = 1)
    (h0 : Tendsto f atTop (𝓝 0)) {t : ℝ} (ht : x ≤ t) : f t = 0 := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h0.abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < π by rw [abs_zero]; exact Real.pi_pos)))
  have hsub : uIcc t (max T t) ⊆ Ici x := by rw [uIcc_of_le (le_max_right _ _)]; exact fun u hu => ht.trans hu.1
  exact eq_zero_of_cexp_eq_one_uIcc (hc.mono hsub) (fun u hu => h1 u (hsub hu)) (hT _ (le_max_left _ _))

theorem IsPhaseAt.mono {W : ℝ → ℂ} {s c x y : ℝ} {Θ : ℝ → ℝ} (h : IsPhaseAt W s c x Θ) (hxy : x ≤ y) : IsPhaseAt W s c y Θ :=
  ⟨h.1.mono (Ici_subset_Ici.2 hxy), fun t ht => h.2.1 t (hxy.trans ht), fun t ht => h.2.2.1 t (hxy.trans ht), h.2.2.2⟩

/-- Uniqueness. -/
theorem IsPhaseAt.eq {W : ℝ → ℂ} {s c x : ℝ} {Θ Θ' : ℝ → ℝ} (h : IsPhaseAt W s c x Θ) (h' : IsPhaseAt W s c x Θ') {t : ℝ}
    (ht : x ≤ t) : Θ t = Θ' t := by
  have := eq_zero_of_cexp_eq_one (f := fun t => Θ t - Θ' t) (h.1.sub h'.1) (fun t ht => by
    have a := h.2.1 t ht
    have b := h'.2.1 t ht
    have hn : (‖W t‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h.2.2.1 t ht))
    have e := mul_left_cancel₀ hn (a.symm.trans b)
    rw [ofReal_sub, sub_mul, Complex.exp_sub, e, div_self (Complex.exp_ne_zero _)])
    (by simpa using h.2.2.2.sub h'.2.2.2) ht
  linarith

/-- `phaseOf` is the phase. -/
theorem phaseOf_eq {W : ℝ → ℂ} {s c x : ℝ} {Θ : ℝ → ℝ} (h : IsPhaseAt W s c x Θ) {t : ℝ} (ht : x ≤ t) :
    phaseOf W s c t = Θ t := by
  have he : ∃ Θ, IsPhaseAt W s c t Θ := ⟨Θ, h.mono ht⟩
  rw [phaseOf, dite_eq_left he]
  exact he.choose_spec.eq (h.mono ht) le_rfl

theorem isPhaseAt_phaseOf {W : ℝ → ℂ} {s c x : ℝ} {Θ : ℝ → ℝ} (h : IsPhaseAt W s c x Θ) : IsPhaseAt W s c x (phaseOf W s c) := by
  have e : ∀ t, x ≤ t → phaseOf W s c t = Θ t := fun t ht => phaseOf_eq h ht
  refine ⟨h.1.congr e, fun t ht => by rw [e t ht]; exact h.2.1 t ht, h.2.2.1, h.2.2.2.congr' ?_⟩
  filter_upwards [eventually_ge_atTop x] with t ht
  rw [e t ht]

/-- `W = |W|e^{iΘ}` always. -/
theorem norm_mul_cexp_phaseOf (W : ℝ → ℂ) (s c x : ℝ) : (‖W x‖ : ℂ) * cexp (phaseOf W s c x * I) = W x := by
  by_cases h : ∃ Θ, IsPhaseAt W s c x Θ
  · obtain ⟨Θ, h⟩ := h
    exact ((isPhaseAt_phaseOf h).2.1 x le_rfl).symm
  · rw [phaseOf, dite_eq_right h]; exact norm_mul_exp_arg_mul_I _

/-- If `ℜ(W e^{−i(st+c)}) > 0` on `[X, ∞)`, then the phase is `st + c + arg(We^{−i(st+c)})` there. -/
theorem isPhaseAt_arg {W : ℝ → ℂ} {s c X : ℝ} (hc : ContinuousOn W (Ici X))
    (hre : ∀ t, X ≤ t → 0 < (W t * cexp (-((s * t + c : ℝ) * I))).re)
    (hlim : Tendsto (fun t => W t * cexp (-((s * t + c : ℝ) * I)) / ‖W t‖) atTop (𝓝 1)) :
    IsPhaseAt W s c X fun t => s * t + c + arg (W t * cexp (-((s * t + c : ℝ) * I))) := by
  have hE (t : ℝ) : ‖cexp (-((s * t + c : ℝ) * I))‖ = 1 := by rw [← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I]
  have hs (t : ℝ) (ht : X ≤ t) : W t * cexp (-((s * t + c : ℝ) * I)) ∈ slitPlane := Or.inl (hre t ht)
  have hcE : Continuous fun t : ℝ => cexp (-((s * t + c : ℝ) * I)) := by fun_prop
  refine ⟨?_, fun t ht => ?_, fun t ht h0 => ?_, ?_⟩
  · exact (by fun_prop : Continuous fun t : ℝ => s * t + c).continuousOn.add
      fun t ht => ContinuousAt.comp_continuousWithinAt (g := arg) (f := fun t => W t * cexp (-((s * t + c : ℝ) * I)))
        (continuousAt_arg (hs t ht)) ((hc.mul hcE.continuousOn) t ht)
  · have h := norm_mul_exp_arg_mul_I (W t * cexp (-((s * t + c : ℝ) * I)))
    rw [norm_mul, hE, mul_one] at h
    rw [ofReal_add, add_mul, Complex.exp_add, mul_left_comm, h, mul_left_comm, ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero, mul_one]
  · have := hre t ht; rw [h0, zero_mul, zero_re] at this; exact lt_irrefl _ this
  · have h1 := (continuousAt_arg (show (1 : ℂ) ∈ slitPlane from one_mem_slitPlane)).tendsto.comp hlim
    rw [arg_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop X] with t ht
    have hn : 0 < ‖W t‖ := norm_pos_iff.2 fun h0 => by
      have := hre t ht; rw [h0, zero_mul, zero_re] at this; exact lt_irrefl _ this
    rw [Function.comp_apply, add_sub_cancel_left, div_eq_mul_inv, ← ofReal_inv, mul_comm, Complex.arg_ofReal_mul (inv_pos.2 hn)]

/-- Existence, with the derivative `ℑ(W′/W)`, when `W ≠ 0` on `[x, ∞)`. -/
theorem exists_isPhaseAt {W W' : ℝ → ℂ} {s c x : ℝ} (hx : 0 < x) (hd : ∀ t, 0 < t → HasDerivAt W (W' t) t)
    (hc' : ContinuousOn W' (Ioi 0)) (hne : ∀ t, x ≤ t → W t ≠ 0)
    (hlim : Tendsto (fun t => W t * cexp (-((s * t + c : ℝ) * I)) / ‖W t‖) atTop (𝓝 1)) :
    ∃ y, 0 < y ∧ y < x ∧ ∃ Θ : ℝ → ℝ, IsPhaseAt W s c y Θ ∧ ∀ t, y < t → HasDerivAt Θ (W' t / W t).im t := by
  have hcW : ContinuousOn W (Ioi 0) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  -- `W ≠ 0` a little to the left of `x`
  obtain ⟨z, hz0, hzx, hzne⟩ : ∃ z, 0 < z ∧ z < x ∧ ∀ t, z < t → W t ≠ 0 := by
    have h1 : ∀ᶠ t in 𝓝 x, W t ≠ 0 := (hd x hx).continuousAt.eventually_ne (hne x le_rfl)
    obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := (mem_nhds_iff_exists_Ioo_subset.1 h1)
    refine ⟨max l (x / 2), lt_max_of_lt_right (by positivity), max_lt hl (by linarith), fun t ht => ?_⟩
    rcases lt_or_ge t x with h | h
    · exact hlu ⟨(le_max_left _ _).trans_lt ht, h.trans hu⟩
    · exact hne t h
  -- the phase for large `t`
  have hre : ∀ᶠ t in atTop, 0 < (W t * cexp (-((s * t + c : ℝ) * I))).re := by
    filter_upwards [((continuous_re.tendsto 1).comp hlim).eventually (lt_mem_nhds (show (0 : ℝ) < (1 : ℂ).re by simp)),
      eventually_ge_atTop x] with t h1 h2
    have hn : 0 < ‖W t‖ := norm_pos_iff.2 (hne t h2)
    rw [Function.comp_apply, div_eq_mul_inv, ← ofReal_inv, mul_comm, re_ofReal_mul] at h1
    exact pos_of_mul_pos_right h1 (inv_pos.2 hn).le
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 hre
  set X := max X₀ x
  have hXx : x ≤ X := le_max_right _ _
  have hΘ₁ := isPhaseAt_arg (hcW.mono fun t (ht : X ≤ t) => hx.trans_le (hXx.trans ht))
    (fun t ht => hX₀ t ((le_max_left _ _).trans ht)) hlim
  set Θ₁ : ℝ → ℝ := fun t => s * t + c + arg (W t * cexp (-((s * t + c : ℝ) * I)))
  -- `W(t) = W(X) exp ∫_X^t W′/W`
  set Λ : ℝ → ℂ := fun t => ∫ u in X..t, W' u / W u
  have hci : ContinuousOn (fun u => W' u / W u) (Ioi z) :=
    (hc'.mono fun u hu => hz0.trans hu).div (hcW.mono fun u hu => hz0.trans hu) fun u hu => hzne u hu
  have hzX : z < X := hzx.trans_le hXx
  have hΛ : ∀ t, z < t → HasDerivAt Λ (W' t / W t) t := fun t ht =>
    intervalIntegral.integral_hasDerivAt_right
      ((hci.mono fun u (hu : u ∈ uIcc X t) => lt_of_lt_of_le (lt_inf_iff.2 ⟨hzX, ht⟩) hu.1).intervalIntegrable)
      (hci.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hci.continuousAt (isOpen_Ioi.mem_nhds ht))
  have hW : ∀ t, z < t → W t = W X * cexp (Λ t) := by
    have h1 : ∀ t ∈ Ioi z, HasDerivAt (fun t => W t * cexp (-Λ t)) 0 t := fun t ht => by
      refine ((hd t (hz0.trans ht)).mul (hΛ t ht).neg.cexp).congr_deriv ?_
      have := hzne t ht
      simp only [Pi.neg_apply]; field_simp; ring
    intro t ht
    have h2 := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun u hu => (h1 u hu).differentiableAt.differentiableWithinAt) (fun u hu => (h1 u hu).deriv) ht hzX
    have h3 : Λ X = 0 := intervalIntegral.integral_same
    simp only [h3, neg_zero, Complex.exp_zero, mul_one] at h2
    rw [← h2, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  set Θ : ℝ → ℝ := fun t => Θ₁ X + (Λ t).im
  have hΘd : ∀ t, z < t → HasDerivAt Θ (W' t / W t).im t := fun t ht =>
    (imCLM.hasFDerivAt.comp_hasDerivAt t (hΛ t ht)).const_add _
  have hpol : ∀ t, z < t → W t = (‖W t‖ : ℂ) * cexp (Θ t * I) := fun t ht => by
    have e : W t = ((‖W X‖ * Real.exp (Λ t).re : ℝ) : ℂ) * cexp (Θ t * I) := by
      have e1 : W X = (‖W X‖ : ℂ) * cexp ((Θ₁ X : ℝ) * I) := hΘ₁.2.1 X le_rfl
      have e2 : (Θ t : ℂ) = ((Θ₁ X : ℝ) : ℂ) + ((Λ t).im : ℝ) := ofReal_add _ _
      have e3 : cexp (Λ t) = ((Real.exp (Λ t).re : ℝ) : ℂ) * cexp ((Λ t).im * I) := by
        rw [ofReal_exp, ← Complex.exp_add, re_add_im]
      rw [hW t ht, e3, e2, add_mul, Complex.exp_add, ofReal_mul]
      nth_rw 1 [e1]
      ring
    have hn : ‖W t‖ = ‖W X‖ * Real.exp (Λ t).re := by
      conv_lhs => rw [e]
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hn]; exact e
  have hcΘ : ContinuousOn Θ (Ioi z) := fun t ht => (hΘd t ht).continuousAt.continuousWithinAt
  -- agreement with the phase for large `t`
  have heq : ∀ t, X ≤ t → Θ t = Θ₁ t := fun t ht => by
    have hsub : uIcc t X ⊆ Ici X := by rw [uIcc_of_ge ht]; exact fun u hu => hu.1
    have := eq_zero_of_cexp_eq_one_uIcc (f := fun t => Θ t - Θ₁ t) (t := t) (T := X)
      (((hcΘ.mono (show Ici X ⊆ Ioi z from fun u hu => hzX.trans_le hu)).sub hΘ₁.1).mono hsub) (fun u hu => by
        have a := hpol u (hzX.trans_le (hsub hu))
        have b := hΘ₁.2.1 u (hsub hu)
        have hn : (‖W u‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hΘ₁.2.2.1 u (hsub hu)))
        have e := mul_left_cancel₀ hn (a.symm.trans b)
        rw [ofReal_sub, sub_mul, Complex.exp_sub, e, div_self (Complex.exp_ne_zero _)])
      (by
        have : Θ X = Θ₁ X := by simp only [Θ, Λ, intervalIntegral.integral_same, zero_im, add_zero]
        rw [this, sub_self, abs_zero]; exact Real.pi_pos)
    linarith
  refine ⟨(z + x) / 2, by linarith, by linarith, Θ, ⟨hcΘ.mono fun t (ht : (z + x) / 2 ≤ t) => mem_Ioi.2 (by linarith),
    fun t ht => hpol t (by linarith), fun t ht => hzne t (by linarith), hΘ₁.2.2.2.congr' ?_⟩, fun t ht => hΘd t (by linarith)⟩
  filter_upwards [eventually_ge_atTop X] with t ht
  rw [heq t ht]

/-! ### Leading behaviour -/

/-- `ber_ν + i bei_ν` as `x → ∞`, without the exponentially small terms; every truncation. -/
theorem kelvinJ_expansion (ν : ℝ) (n : ℕ) : ∃ C X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∃ ρ : ℂ, ‖ρ‖ ≤ C / x ^ n ∧
    kelvinJ ν x = ((Real.exp (x / √2) / √(2 * π * x) : ℝ) : ℂ) * cexp ((1 / √2 * x + (ν / 2 - 1 / 8) * π : ℝ) * I) *
      (∑ k ∈ range n, ((hankelAr ν k / x ^ k : ℝ) : ℂ) * cexp ((k * (3 * π / 4) : ℝ) * I) + ρ) := by
  obtain ⟨C, X, hX, h⟩ := kelvin_expansion ν n
  obtain ⟨D, Y, hY, hD, h'⟩ := kelvin_small ν n
  refine ⟨C + D, max X Y, le_max_of_le_right hY, fun x hx => ?_⟩
  have hx0 : 0 < x := one_pos.trans_le (hY.trans ((le_max_right _ _).trans hx))
  obtain ⟨-, -, ρ, -, ⟨-, -, a, -⟩, -, -, e, -⟩ := h x ((le_max_left _ _).trans hx)
  have s1 := (h' x ((le_max_right _ _).trans hx)).1
  set P : ℝ := Real.exp (x / √2) / √(2 * π * x)
  have hPp : 0 < P := by have := Real.pi_pos; positivity
  have hPc : (P : ℂ) ≠ 0 := ofReal_ne_zero.2 hPp.ne'
  have hph : (x / √2 + (ν / 2 - 1 / 8) * π : ℝ) = 1 / √2 * x + (ν / 2 - 1 / 8) * π := by ring
  rw [hph] at e
  set Φ : ℂ := I / π * cexp ((2 * ν * π : ℝ) * I) * kelvinK ν x
  have hE := Complex.exp_ne_zero ((1 / √2 * x + (ν / 2 - 1 / 8) * π : ℝ) * I)
  set E := cexp ((1 / √2 * x + (ν / 2 - 1 / 8) * π : ℝ) * I)
  have hEn : ‖E‖ = 1 := norm_exp_ofReal_mul_I _
  have h1 : kelvinJ ν x = kelvinPhi ν x + Φ := by rw [kelvinPhi]; ring
  clear_value Φ E
  refine ⟨ρ + Φ / ((P : ℂ) * E), ?_, ?_⟩
  · refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_mul, hEn, mul_one, norm_real, Real.norm_of_nonneg hPp.le, add_div]
    refine add_le_add a ?_
    rw [div_le_iff₀ hPp]; exact s1.trans_eq (mul_comm _ _)
  · obtain ⟨S, hS⟩ : ∃ S : ℂ, S = ∑ k ∈ range n, ((hankelAr ν k / x ^ k : ℝ) : ℂ) * cexp ((k * (3 * π / 4) : ℝ) * I) :=
      ⟨_, rfl⟩
    have h2 : ∑ k ∈ range n, ((hankelAr ν k / x ^ k : ℝ) : ℂ) * cexp ((-(k * -(3 * π / 4)) : ℝ) * I) = S := by
      rw [hS]; exact sum_congr rfl fun k _ => by rw [show -((k : ℝ) * -(3 * π / 4)) = k * (3 * π / 4) by ring]
    rw [h1, e, h2, ← hS]
    field_simp
    ring

/-- If `W = P e^{i(st+c)}(1 + ρ)`, `P > 0`, `ρ = O(1/t)`, then `We^{−i(st+c)}/|W| → 1`. -/
theorem tendsto_direction {W : ℝ → ℂ} {P : ℝ → ℝ} {s c C X : ℝ} (hP : ∀ t, X ≤ t → 0 < P t)
    (h : ∀ t, X ≤ t → ∃ ρ : ℂ, ‖ρ‖ ≤ C / t ∧ W t = (P t : ℂ) * cexp ((s * t + c : ℝ) * I) * (1 + ρ)) :
    Tendsto (fun t => W t * cexp (-((s * t + c : ℝ) * I)) / ‖W t‖) atTop (𝓝 1) := by
  choose! ρ h1 h2 using h
  have h0 : Tendsto ρ atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t => C * t⁻¹) ?_ (by simpa using tendsto_inv_atTop_zero.const_mul C)
    filter_upwards [eventually_ge_atTop X] with t ht using (h1 t ht).trans_eq (div_eq_mul_inv _ _)
  have h3 : Tendsto (fun t => (1 + ρ t) / (‖1 + ρ t‖ : ℂ)) atTop (𝓝 1) := by
    have a : Tendsto (fun t => 1 + ρ t) atTop (𝓝 1) := by simpa using h0.const_add 1
    have b : Tendsto (fun t => ((‖1 + ρ t‖ : ℝ) : ℂ)) atTop (𝓝 1) := by
      have := (continuous_ofReal.tendsto _).comp a.norm
      rwa [norm_one, ofReal_one] at this
    have := a.div b one_ne_zero
    rwa [div_one] at this
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop X] with t ht
  have hp := hP t ht
  have hpc : (P t : ℂ) ≠ 0 := ofReal_ne_zero.2 hp.ne'
  have hn : ‖W t‖ = P t * ‖1 + ρ t‖ := by
    rw [h2 t ht, norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hp.le]
  have hE : cexp ((s * t + c : ℝ) * I) * cexp (-((s * t + c : ℝ) * I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [hn, h2 t ht, show (P t : ℂ) * cexp ((s * t + c : ℝ) * I) * (1 + ρ t) * cexp (-((s * t + c : ℝ) * I)) =
    (P t : ℂ) * (1 + ρ t) by linear_combination (P t : ℂ) * (1 + ρ t) * hE, ofReal_mul, mul_div_mul_left _ _ hpc]

/-- The directions of `ber_ν + i bei_ν`, `ker_ν + i kei_ν` as `x → ∞`. -/
theorem kelvin_direction (ν : ℝ) :
    Tendsto (fun t => kelvinJ ν t * cexp (-((1 / √2 * t + (ν / 2 - 1 / 8) * π : ℝ) * I)) / ‖kelvinJ ν t‖) atTop (𝓝 1) ∧
    Tendsto (fun t => kelvinK ν t * cexp (-((-(1 / √2) * t + -((ν / 2 + 1 / 8) * π) : ℝ) * I)) / ‖kelvinK ν t‖) atTop (𝓝 1) := by
  have hp := Real.pi_pos
  have ha : hankelAr ν 0 = 1 := by simp [hankelAr]
  obtain ⟨C, X, hX, h⟩ := kelvinJ_expansion ν 1
  obtain ⟨D, Y, hY, h'⟩ := kelvin_expansion ν 1
  constructor
  · refine tendsto_direction (P := fun x => Real.exp (x / √2) / √(2 * π * x)) (X := X) (C := C)
      (fun t ht => by have := one_pos.trans_le (hX.trans ht); positivity) fun t ht => ?_
    obtain ⟨ρ, a, e⟩ := h t ht
    refine ⟨ρ, by simpa using a, ?_⟩
    rw [e]; simp [ha]
  · refine tendsto_direction (P := fun x => Real.exp (-(x / √2)) * √(π / (2 * x))) (X := Y) (C := D)
      (fun t ht => by have := hY.trans_le ht; positivity) fun t ht => ?_
    obtain ⟨ρ, -, -, -, ⟨a, -, -, -⟩, e, -, -, -⟩ := h' t ht
    refine ⟨ρ, by simpa using a, ?_⟩
    rw [e, show -(t / √2 + (ν / 2 + 1 / 8) * π) = -(1 / √2) * t + -((ν / 2 + 1 / 8) * π) by ring]; simp [ha]

/-! ### (i) Definitions -/

/-- `θ_ν(x)`: the phase of `ber_ν x + i bei_ν x` with `θ_ν(x) = x/√2 + (½ν − ⅛)π + o(1)` as `x → ∞`. -/
noncomputable def kelvinTheta (ν x : ℝ) : ℝ := phaseOf (kelvinJ ν) (1 / √2) ((ν / 2 - 1 / 8) * π) x

/-- `φ_ν(x)`: the phase of `ker_ν x + i kei_ν x` with `φ_ν(x) = −x/√2 − (½ν + ⅛)π + o(1)` as `x → ∞`. -/
noncomputable def kelvinPhaseN (ν x : ℝ) : ℝ := phaseOf (kelvinK ν) (-(1 / √2)) (-((ν / 2 + 1 / 8) * π)) x

/-- **DLMF 10.68.1**, every real `ν` and `x`. -/
theorem dlmf_10_68_1 (ν x : ℝ) :
    (kelvinM ν x : ℂ) * cexp (kelvinTheta ν x * I) = kelvinBer ν x + I * kelvinBei ν x := by
  rw [kelvinM_eq_norm, kelvinBer_add_bei]; exact norm_mul_cexp_phaseOf _ _ _ _

/-- **DLMF 10.68.2**, every real `ν` and `x`. -/
theorem dlmf_10_68_2 (ν x : ℝ) :
    (kelvinN ν x : ℂ) * cexp (kelvinPhaseN ν x * I) = kelvinKer ν x + I * kelvinKei ν x := by
  rw [kelvinN_eq_norm, kelvinKer_add_kei]; exact norm_mul_cexp_phaseOf _ _ _ _

/-- `N_ν(x) > 0`: `ker_ν + i kei_ν` has no zeros. -/
theorem kelvinK_ne_zero (ν : ℝ) {x : ℝ} (hx : 0 < x) : kelvinK ν x ≠ 0 :=
  norm_pos_iff.1 (by rw [← kelvinN_eq_norm]; exact (kelvinN_strictAntiOn ν).2 x hx)

/-- `M_ν(x) > 0` for `ν ≥ −1`: `ber_ν + i bei_ν` has no zeros. -/
theorem kelvinJ_ne_zero {ν : ℝ} (hν : -1 ≤ ν) {x : ℝ} (hx : 0 < x) : kelvinJ ν x ≠ 0 := fun h => by
  have hz : (x : ℂ) * cexp (3 * π / 4 * I) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hx.ne') (Complex.exp_ne_zero _)
  have h1 := dlmf_10_21_i_real_J hν hz h
  rw [show (3 * π / 4 * I : ℂ) = ((3 * π / 4 : ℝ) : ℂ) * I by push_cast; rfl, im_ofReal_mul, exp_ofReal_mul_I_im] at h1
  have h2 : 0 < Real.sin (3 * π / 4) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  exact (mul_pos hx h2).ne' h1

/-- `M_n(x) > 0` for every integer `n`. -/
theorem kelvinJ_int_ne_zero (n : ℤ) {x : ℝ} (hx : 0 < x) : kelvinJ n x ≠ 0 := by
  rcases le_or_gt 0 n with h | h
  · exact kelvinJ_ne_zero (by have : (0 : ℝ) ≤ n := by exact_mod_cast h
                              linarith) hx
  · have h1 := kelvinJ_ne_zero (ν := ((-n : ℤ) : ℝ)) (by
      have : (0 : ℝ) ≤ ((-n : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ -n)
      linarith) hx
    have h2 := dlmf_10_4_1_J (-n) (x * cexp (3 * π / 4 * I))
    intro h0
    refine h1 ?_
    rw [kelvinJ] at h0 ⊢
    push_cast at h2 h0 ⊢
    rw [neg_neg] at h2
    rw [h2] at h0
    exact (mul_eq_zero.1 h0).resolve_left (zpow_ne_zero _ (by norm_num))

theorem continuousOn_kelvinJD (ν : ℝ) : ContinuousOn (kelvinJD ν) (Ioi 0) := by
  have h (μ : ℝ) : ContinuousOn (kelvinJ μ) (Ioi 0) := fun x hx => (hasDerivAt_kelvinJ μ hx).continuousAt.continuousWithinAt
  unfold kelvinJD
  refine (continuousOn_const.mul (h _)).add (ContinuousOn.mul ?_ (h _))
  exact continuous_ofReal.comp_continuousOn (continuousOn_const.div continuousOn_id fun x hx => ne_of_gt hx)

theorem continuousOn_kelvinKD (ν : ℝ) : ContinuousOn (kelvinKD ν) (Ioi 0) := fun x hx =>
  (kelvinJet_K ν x hx).2.continuousAt.continuousWithinAt

/-- `θ_ν` where `ber_ν + i bei_ν ≠ 0`: the phase and its derivative. -/
theorem kelvinTheta_spec {ν x : ℝ} (hx : 0 < x) (hne : ∀ t, x ≤ t → kelvinJ ν t ≠ 0) :
    IsPhaseAt (kelvinJ ν) (1 / √2) ((ν / 2 - 1 / 8) * π) x (kelvinTheta ν) ∧
    HasDerivAt (kelvinTheta ν) (kelvinJD ν x / kelvinJ ν x).im x := by
  obtain ⟨y, -, hyx, Θ, h1, h2⟩ := exists_isPhaseAt hx (fun t ht => hasDerivAt_kelvinJ ν ht) (continuousOn_kelvinJD ν) hne
    (kelvin_direction ν).1
  refine ⟨(isPhaseAt_phaseOf h1).mono hyx.le, (h2 x hyx).congr_of_eventuallyEq ?_⟩
  filter_upwards [lt_mem_nhds hyx] with t ht using phaseOf_eq h1 ht.le

theorem kelvinPhaseN_spec (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    IsPhaseAt (kelvinK ν) (-(1 / √2)) (-((ν / 2 + 1 / 8) * π)) x (kelvinPhaseN ν) ∧
    HasDerivAt (kelvinPhaseN ν) (kelvinKD ν x / kelvinK ν x).im x := by
  obtain ⟨y, -, hyx, Θ, h1, h2⟩ := exists_isPhaseAt hx (fun t ht => (kelvinJet_K ν t ht).1) (continuousOn_kelvinKD ν)
    (fun t ht => kelvinK_ne_zero ν (hx.trans_le ht)) (kelvin_direction ν).2
  refine ⟨(isPhaseAt_phaseOf h1).mono hyx.le, (h2 x hyx).congr_of_eventuallyEq ?_⟩
  filter_upwards [lt_mem_nhds hyx] with t ht using phaseOf_eq h1 ht.le

/-! ### (ii) Basic properties -/

/-- **DLMF 10.68.3**, every real `ν`, `x`. -/
theorem dlmf_10_68_3 (ν x : ℝ) : kelvinBer ν x = kelvinM ν x * Real.cos (kelvinTheta ν x) ∧
    kelvinBei ν x = kelvinM ν x * Real.sin (kelvinTheta ν x) := by
  have h := dlmf_10_68_1 ν x
  rw [kelvinBer_add_bei] at h
  exact ⟨by rw [kelvinBer, ← h, re_ofReal_mul, exp_ofReal_mul_I_re], by rw [kelvinBei, ← h, im_ofReal_mul, exp_ofReal_mul_I_im]⟩

/-- **DLMF 10.68.4**, every real `ν`, `x`. -/
theorem dlmf_10_68_4 (ν x : ℝ) : kelvinKer ν x = kelvinN ν x * Real.cos (kelvinPhaseN ν x) ∧
    kelvinKei ν x = kelvinN ν x * Real.sin (kelvinPhaseN ν x) := by
  have h := dlmf_10_68_2 ν x
  rw [kelvinKer_add_kei] at h
  exact ⟨by rw [kelvinKer, ← h, re_ofReal_mul, exp_ofReal_mul_I_re], by rw [kelvinKei, ← h, im_ofReal_mul, exp_ofReal_mul_I_im]⟩

/-- **DLMF 10.68.5**. -/
theorem dlmf_10_68_5 (ν x : ℝ) : kelvinM ν x = √(kelvinBer ν x ^ 2 + kelvinBei ν x ^ 2) ∧
    kelvinN ν x = √(kelvinKer ν x ^ 2 + kelvinKei ν x ^ 2) := ⟨rfl, rfl⟩

/-- **DLMF 10.68.6**: `Arctan` is the multivalued inverse of `tan`, so the statement is `tan θ_ν = bei_ν/ber_ν`,
`tan φ_ν = kei_ν/ker_ν`. -/
theorem dlmf_10_68_6 (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    (kelvinJ ν x ≠ 0 → Real.tan (kelvinTheta ν x) = kelvinBei ν x / kelvinBer ν x) ∧
    Real.tan (kelvinPhaseN ν x) = kelvinKei ν x / kelvinKer ν x := by
  constructor
  · intro h
    have hm : kelvinM ν x ≠ 0 := by rw [kelvinM_eq_norm]; exact norm_ne_zero_iff.2 h
    rw [(dlmf_10_68_3 ν x).1, (dlmf_10_68_3 ν x).2, mul_div_mul_left _ _ hm, Real.tan_eq_sin_div_cos]
  · have hm := ((kelvinN_strictAntiOn ν).2 x hx).ne'
    rw [(dlmf_10_68_4 ν x).1, (dlmf_10_68_4 ν x).2, mul_div_mul_left _ _ hm, Real.tan_eq_sin_div_cos]

/-- **DLMF 10.68.7**, `x > 0`, every integer `n`. -/
theorem dlmf_10_68_7 (n : ℤ) {x : ℝ} (hx : 0 < x) :
    kelvinM (-n) x = kelvinM n x ∧ kelvinTheta (-n) x = kelvinTheta n x - n * π := by
  have hW (t : ℝ) : kelvinJ (-n) t = (-1 : ℂ) ^ n * kelvinJ n t := by
    have := dlmf_10_4_1_J n (t * cexp (3 * π / 4 * I))
    rw [kelvinJ, kelvinJ]; push_cast; exact this
  have hn (t : ℝ) : ‖kelvinJ (-n) t‖ = ‖kelvinJ n t‖ := by rw [hW, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  refine ⟨by rw [kelvinM_eq_norm, kelvinM_eq_norm, hn], ?_⟩
  have h := (kelvinTheta_spec hx fun t ht => kelvinJ_int_ne_zero n (hx.trans_le ht)).1
  refine phaseOf_eq (Θ := fun t => kelvinTheta n t - n * π) (x := x) ⟨h.1.sub continuousOn_const, fun t ht => ?_, fun t ht => ?_, ?_⟩ le_rfl
  · have e : cexp (((kelvinTheta n t - n * π : ℝ) : ℂ) * I) = (-1 : ℂ) ^ n * cexp (kelvinTheta n t * I) := by
      rw [show ((kelvinTheta n t - n * π : ℝ) : ℂ) * I = kelvinTheta n t * I + ((-n : ℤ) : ℂ) * π * I by push_cast; ring,
        Complex.exp_add, cexp_int_mul_pi_I, neg_one_zpow_neg]; ring
    rw [hn, e, hW]
    nth_rw 1 [h.2.1 t ht]; ring
  · rw [← norm_ne_zero_iff, hn]; exact norm_ne_zero_iff.2 (h.2.2.1 t ht)
  · refine h.2.2.2.congr fun t => ?_
    ring

/-- **DLMF 10.68.15**, `x > 0`, every real `ν`. -/
theorem dlmf_10_68_15 (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    kelvinN (-ν) x = kelvinN ν x ∧ kelvinPhaseN (-ν) x = kelvinPhaseN ν x + ν * π := by
  have he : cexp (ν * π * I) = cexp ((ν * π : ℝ) * I) := by congr 1; push_cast; ring
  have hn (t : ℝ) (ht : 0 < t) : ‖kelvinK (-ν) t‖ = ‖kelvinK ν t‖ := by
    rw [kelvinK_neg ν ht, he, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  refine ⟨by rw [kelvinN_eq_norm, kelvinN_eq_norm, hn x hx], ?_⟩
  have h := (kelvinPhaseN_spec ν hx).1
  refine phaseOf_eq (Θ := fun t => kelvinPhaseN ν t + ν * π) (x := x) ⟨h.1.add continuousOn_const, fun t ht => ?_,
    fun t ht => kelvinK_ne_zero _ (hx.trans_le ht), ?_⟩ le_rfl
  · rw [hn t (hx.trans_le ht), kelvinK_neg ν (hx.trans_le ht), he, ofReal_add, add_mul, Complex.exp_add]
    nth_rw 1 [h.2.1 t ht]; ring
  · refine h.2.2.2.congr fun t => ?_
    ring

/-! #### Derivatives, for both families -/

/-- A family with the recurrences of 10.63 (`ber_ν + i bei_ν` or `ker_ν + i kei_ν`), with derivative `D`, and phases `T`. -/
structure KelvinFamily (F D : ℝ → ℝ → ℂ) (T : ℝ → ℝ → ℝ) : Prop where
  rec_ : ∀ (ν x : ℝ), 0 < x → F (ν - 1) x + F (ν + 1) x = -(ν * √2 / x : ℝ) * (1 + I) * F ν x
  deriv_ : ∀ (ν x : ℝ), 0 < x → HasDerivAt (F ν) (D ν x) x
  deriv_eq : ∀ (ν x : ℝ), 0 < x → D ν x = (1 / √2 : ℝ) * (1 - I) * F (ν + 1) x + (ν / x : ℝ) * F ν x
  jet : ∀ ν : ℝ, KelvinJet ν (F ν) (D ν)
  phase : ∀ ν x : ℝ, F ν x = (‖F ν x‖ : ℂ) * cexp (T ν x * I)

theorem kelvinFamily_J : KelvinFamily kelvinJ kelvinJD kelvinTheta where
  rec_ ν x hx := (kelvinJ_rec ν hx).1
  deriv_ ν _ hx := hasDerivAt_kelvinJ ν hx
  deriv_eq _ _ _ := rfl
  jet ν := by
    obtain ⟨w1, h⟩ := kelvinJet_kelvinJ ν
    have e : ∀ t, 0 < t → w1 t = kelvinJD ν t := fun t ht => (h t ht).1.unique (hasDerivAt_kelvinJ ν ht)
    intro t ht
    rw [← e t ht]
    exact ⟨(h t ht).1, (h t ht).2.congr_of_eventuallyEq (by filter_upwards [lt_mem_nhds ht] with s hs using (e s hs).symm)⟩
  phase _ _ := (norm_mul_cexp_phaseOf _ _ _ _).symm

theorem kelvinFamily_K : KelvinFamily kelvinK kelvinKD kelvinPhaseN where
  rec_ ν _ hx := (kelvinK_rec ν hx).1
  deriv_ ν _ hx := (kelvinJet_K ν _ hx).1
  deriv_eq ν x hx := (kelvinJet_K ν x hx).1.unique (kelvinK_rec ν hx).2
  jet ν := kelvinJet_K ν
  phase _ _ := (norm_mul_cexp_phaseOf _ _ _ _).symm

section Family
variable {F D : ℝ → ℝ → ℂ} {T : ℝ → ℝ → ℝ} (hF : KelvinFamily F D T)
include hF

/-- `e^{−πi/4}F_μ = |F_μ|e^{i(T_μ − π/4)}`. -/
theorem KelvinFamily.shift (μ x : ℝ) : ((1 / √2 : ℝ) : ℂ) * (1 - I) * F μ x = (‖F μ x‖ : ℂ) * cexp ((T μ x - 1 / 4 * π : ℝ) * I) := by
  have h : ((1 / √2 : ℝ) : ℂ) * (1 - I) = cexp ((-(1 / 4 * π) : ℝ) * I) := by
    have a := cexp_quarter_pi
    rw [show ((-(1 / 4 * π) : ℝ) : ℂ) * I = -(π / 4 * I) by push_cast; ring, Complex.exp_neg, a.1, eq_comm]
    refine inv_eq_of_mul_eq_one_left ?_
    linear_combination (1 - I ^ 2) * a.2.1 - 1 / 2 * I_sq
  rw [h, hF.phase μ x, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, norm_norm, sub_eq_add_neg, ofReal_add, add_mul,
    Complex.exp_add]
  ring

/-- The three forms of `F_ν′`. -/
theorem KelvinFamily.deriv_forms (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    D ν x = ((ν / x * ‖F ν x‖ : ℝ) : ℂ) * cexp (T ν x * I) + (‖F (ν + 1) x‖ : ℂ) * cexp ((T (ν + 1) x - 1 / 4 * π : ℝ) * I) ∧
    D ν x = -(((ν / x * ‖F ν x‖ : ℝ) : ℂ) * cexp (T ν x * I)) -
      (‖F (ν - 1) x‖ : ℂ) * cexp ((T (ν - 1) x - 1 / 4 * π : ℝ) * I) := by
  have h1 := hF.deriv_eq ν x hx
  have h2 := hF.rec_ ν x hx
  have e := hF.phase ν x
  obtain ⟨-, hu, hs⟩ := cexp_quarter_pi
  rw [← hF.shift, ← hF.shift, ofReal_mul, mul_assoc, ← e]
  refine ⟨by rw [h1]; ring, ?_⟩
  rw [show ((-(ν * √2 / x : ℝ) : ℂ)) = -((ν / x : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) by push_cast; ring, hs] at h2
  rw [h1]
  linear_combination ((1 / √2 : ℝ) : ℂ) * (1 - I) * h2 - 2 * ((ν / x : ℝ) : ℂ) * (1 - I ^ 2) * F ν x * hu +
    ((ν / x : ℝ) : ℂ) * F ν x * I_sq

/-- 10.68.8, 10.68.9. -/
theorem KelvinFamily.eq8_9 (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    (deriv (fun t => (F ν t).re) x = 1 / 2 * ‖F (ν + 1) x‖ * Real.cos (T (ν + 1) x - 1 / 4 * π) -
      1 / 2 * ‖F (ν - 1) x‖ * Real.cos (T (ν - 1) x - 1 / 4 * π) ∧
    deriv (fun t => (F ν t).re) x = ν / x * ‖F ν x‖ * Real.cos (T ν x) + ‖F (ν + 1) x‖ * Real.cos (T (ν + 1) x - 1 / 4 * π) ∧
    deriv (fun t => (F ν t).re) x = -(ν / x) * ‖F ν x‖ * Real.cos (T ν x) - ‖F (ν - 1) x‖ * Real.cos (T (ν - 1) x - 1 / 4 * π)) ∧
    (deriv (fun t => (F ν t).im) x = 1 / 2 * ‖F (ν + 1) x‖ * Real.sin (T (ν + 1) x - 1 / 4 * π) -
      1 / 2 * ‖F (ν - 1) x‖ * Real.sin (T (ν - 1) x - 1 / 4 * π) ∧
    deriv (fun t => (F ν t).im) x = ν / x * ‖F ν x‖ * Real.sin (T ν x) + ‖F (ν + 1) x‖ * Real.sin (T (ν + 1) x - 1 / 4 * π) ∧
    deriv (fun t => (F ν t).im) x = -(ν / x) * ‖F ν x‖ * Real.sin (T ν x) - ‖F (ν - 1) x‖ * Real.sin (T (ν - 1) x - 1 / 4 * π)) := by
  obtain ⟨h1, h2⟩ := hF.deriv_forms ν hx
  have d := hF.deriv_ ν x hx
  have dr : deriv (fun t => (F ν t).re) x = (D ν x).re := (reCLM.hasFDerivAt.comp_hasDerivAt x d).deriv
  have di : deriv (fun t => (F ν t).im) x = (D ν x).im := (imCLM.hasFDerivAt.comp_hasDerivAt x d).deriv
  have r1 := congrArg re h1
  have r2 := congrArg re h2
  have i1 := congrArg im h1
  have i2 := congrArg im h2
  rw [add_re, re_ofReal_mul, re_ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_re] at r1
  rw [sub_re, neg_re, re_ofReal_mul, re_ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_re] at r2
  rw [add_im, im_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_im, exp_ofReal_mul_I_im] at i1
  rw [sub_im, neg_im, im_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_im, exp_ofReal_mul_I_im] at i2
  rw [dr, di]
  exact ⟨⟨by linarith, r1, by linarith⟩, by linarith, i1, by linarith⟩

/-- `F̄_νF_ν′/|F_ν|`, in the two forms. -/
theorem KelvinFamily.conj_mul (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    conj (F ν x) * D ν x = (‖F ν x‖ : ℂ) * (((ν / x * ‖F ν x‖ : ℝ) : ℂ) +
      (‖F (ν + 1) x‖ : ℂ) * cexp ((T (ν + 1) x - T ν x - 1 / 4 * π : ℝ) * I)) ∧
    conj (F ν x) * D ν x = (‖F ν x‖ : ℂ) * (-((ν / x * ‖F ν x‖ : ℝ) : ℂ) -
      (‖F (ν - 1) x‖ : ℂ) * cexp ((T (ν - 1) x - T ν x - 1 / 4 * π : ℝ) * I)) := by
  obtain ⟨h1, h2⟩ := hF.deriv_forms ν hx
  have hc : conj (F ν x) = (‖F ν x‖ : ℂ) * cexp (-(T ν x * I)) := by
    conv_lhs => rw [hF.phase ν x]
    rw [map_mul, conj_ofReal, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
  have e0 : cexp (-(T ν x * I)) * cexp (T ν x * I) = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have e (μ : ℝ) : cexp (-(T ν x * I)) * cexp ((T μ x - 1 / 4 * π : ℝ) * I) = cexp ((T μ x - T ν x - 1 / 4 * π : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  constructor
  · rw [hc, h1, ← e]; linear_combination (‖F ν x‖ : ℂ) * ((ν / x * ‖F ν x‖ : ℝ) : ℂ) * e0
  · rw [hc, h2, ← e]; linear_combination -((‖F ν x‖ : ℂ) * ((ν / x * ‖F ν x‖ : ℝ) : ℂ)) * e0

/-- 10.68.11. -/
theorem KelvinFamily.eq11 (ν : ℝ) {x : ℝ} (hx : 0 < x) (h0 : F ν x ≠ 0) :
    deriv (fun t => ‖F ν t‖) x = ν / x * ‖F ν x‖ + ‖F (ν + 1) x‖ * Real.cos (T (ν + 1) x - T ν x - 1 / 4 * π) ∧
    deriv (fun t => ‖F ν t‖) x = -(ν / x) * ‖F ν x‖ - ‖F (ν - 1) x‖ * Real.cos (T (ν - 1) x - T ν x - 1 / 4 * π) := by
  have hn := norm_ne_zero_iff.2 h0
  obtain ⟨h1, h2⟩ := hF.conj_mul ν hx
  rw [(hasDerivAt_norm_of_ne (hF.deriv_ ν x hx) h0).deriv]
  constructor
  · rw [h1, re_ofReal_mul, add_re, ofReal_re, re_ofReal_mul, exp_ofReal_mul_I_re, mul_div_cancel_left₀ _ hn]
  · rw [h2, re_ofReal_mul, sub_re, neg_re, ofReal_re, re_ofReal_mul, exp_ofReal_mul_I_re, mul_div_cancel_left₀ _ hn]; ring

omit hF in
theorem im_div_eq (F D : ℝ → ℝ → ℂ) (ν x : ℝ) : (D ν x / F ν x).im = (conj (F ν x) * D ν x).im / ‖F ν x‖ ^ 2 := by
  rw [div_eq_mul_inv, Complex.inv_def, normSq_eq_norm_sq, ← mul_assoc, mul_comm _ (((‖F ν x‖ ^ 2)⁻¹ : ℝ) : ℂ), im_ofReal_mul,
    mul_comm (D ν x)]; ring

/-- 10.68.12. -/
theorem KelvinFamily.eq12 (ν : ℝ) {x : ℝ} (hx : 0 < x) (h0 : F ν x ≠ 0) (hT : HasDerivAt (T ν) (D ν x / F ν x).im x) :
    deriv (T ν) x = ‖F (ν + 1) x‖ / ‖F ν x‖ * Real.sin (T (ν + 1) x - T ν x - 1 / 4 * π) ∧
    deriv (T ν) x = -(‖F (ν - 1) x‖ / ‖F ν x‖) * Real.sin (T (ν - 1) x - T ν x - 1 / 4 * π) := by
  have hn := norm_ne_zero_iff.2 h0
  obtain ⟨h1, h2⟩ := hF.conj_mul ν hx
  rw [hT.deriv, im_div_eq]
  constructor
  · rw [h1, im_ofReal_mul, add_im, ofReal_im, im_ofReal_mul, exp_ofReal_mul_I_im]; field_simp; ring
  · rw [h2, im_ofReal_mul, sub_im, neg_im, ofReal_im, im_ofReal_mul, exp_ofReal_mul_I_im]; field_simp; ring

/-- 10.68.14. -/
theorem KelvinFamily.eq14 (ν : ℝ) {x : ℝ} (hx : 0 < x) (h0 : F ν x ≠ 0)
    (hT : ∀ᶠ t in 𝓝 x, HasDerivAt (T ν) (D ν t / F ν t).im t) :
    deriv (fun t => t * ‖F ν t‖ ^ 2 * deriv (T ν) t) x = x * ‖F ν x‖ ^ 2 ∧
    x ^ 2 * deriv (deriv fun t => ‖F ν t‖) x + x * deriv (fun t => ‖F ν t‖) x - ν ^ 2 * ‖F ν x‖ =
      x ^ 2 * ‖F ν x‖ * deriv (T ν) x ^ 2 := by
  have hd := hF.deriv_ ν x hx
  have hne : ∀ᶠ t in 𝓝 x, F ν t ≠ 0 := hd.continuousAt.eventually_ne h0
  have hpos : ∀ᶠ t in 𝓝 x, 0 < t := lt_mem_nhds hx
  have hn := norm_ne_zero_iff.2 h0
  constructor
  · have h := (hF.jet ν).hasDerivAt_wronskian hx
    rw [← h.deriv]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hT, hne] with t h1 h2
    have := norm_ne_zero_iff.2 h2
    rw [h1.deriv, im_div_eq, mul_im, conj_re, conj_im]; field_simp; ring
  · have e1 : deriv (fun t => ‖F ν t‖) =ᶠ[𝓝 x] fun t => (conj (F ν t) * D ν t).re / ‖F ν t‖ := by
      filter_upwards [hpos, hne] with t h1 h2 using (hasDerivAt_norm_of_ne (hF.deriv_ ν t h1) h2).deriv
    have hD := (hF.jet ν x hx).2
    have hR : HasDerivAt (fun t => (conj (F ν t) * D ν t).re)
        (‖D ν x‖ ^ 2 + ν ^ 2 / x ^ 2 * ‖F ν x‖ ^ 2 - (conj (F ν x) * D ν x).re / x) x := by
      have a : HasDerivAt (fun t => (F ν t).re) _ x := reCLM.hasFDerivAt.comp_hasDerivAt x hd
      have b : HasDerivAt (fun t => (F ν t).im) _ x := imCLM.hasFDerivAt.comp_hasDerivAt x hd
      have c : HasDerivAt (fun t => (D ν t).re) _ x := reCLM.hasFDerivAt.comp_hasDerivAt x hD
      have d : HasDerivAt (fun t => (D ν t).im) _ x := imCLM.hasFDerivAt.comp_hasDerivAt x hD
      refine (((a.mul c).add (b.mul d)).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      · have e : -(D ν x) / x + (I + ν ^ 2 / x ^ 2) * F ν x =
            ((-1 / x : ℝ) : ℂ) * D ν x + I * F ν x + ((ν ^ 2 / x ^ 2 : ℝ) : ℂ) * F ν x := by push_cast; ring
        rw [reCLM_apply, imCLM_apply, e, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply, mul_re, conj_re,
          conj_im]
        simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul, I_mul_re, I_mul_im, reCLM_apply, imCLM_apply]
        ring
      · dsimp only; rw [mul_re, conj_re, conj_im]; simp only [Pi.add_apply, Pi.mul_apply]; ring
    have hN := hasDerivAt_norm_of_ne hd h0
    have h2 := (hR.div hN hn)
    rw [e1.deriv_eq, e1.eq_of_nhds, hT.self_of_nhds.deriv, im_div_eq]
    rw [show deriv (fun t => (conj (F ν t) * D ν t).re / ‖F ν t‖) x = _ from h2.deriv]
    have hid : ‖D ν x‖ ^ 2 * ‖F ν x‖ ^ 2 = (conj (F ν x) * D ν x).re ^ 2 + (conj (F ν x) * D ν x).im ^ 2 := by
      have : ‖conj (F ν x) * D ν x‖ ^ 2 = ‖D ν x‖ ^ 2 * ‖F ν x‖ ^ 2 := by rw [norm_mul, RCLike.norm_conj]; ring
      rw [← this, ← normSq_eq_norm_sq, normSq_apply]; ring
    generalize (conj (F ν x) * D ν x).re = R at hid ⊢
    generalize (conj (F ν x) * D ν x).im = Q at hid ⊢
    generalize ‖F ν x‖ = m at hid hn ⊢
    generalize ‖D ν x‖ = d at hid ⊢
    have hx0 := hx.ne'
    field_simp
    linear_combination x ^ 2 * hid

end Family

/-! #### The statements for `ber`, `bei`, `M`, `θ` and for `ker`, `kei`, `N`, `φ` -/

theorem kelvinM_fun (ν : ℝ) : kelvinM ν = fun t => ‖kelvinJ ν t‖ := funext (kelvinM_eq_norm ν)
theorem kelvinN_fun (ν : ℝ) : kelvinN ν = fun t => ‖kelvinK ν t‖ := funext (kelvinN_eq_norm ν)

/-- **DLMF 10.68.8**, `x > 0`, every real `ν`. -/
theorem dlmf_10_68_8 (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (kelvinBer ν) x = 1 / 2 * kelvinM (ν + 1) x * Real.cos (kelvinTheta (ν + 1) x - 1 / 4 * π) -
      1 / 2 * kelvinM (ν - 1) x * Real.cos (kelvinTheta (ν - 1) x - 1 / 4 * π) ∧
    deriv (kelvinBer ν) x = ν / x * kelvinM ν x * Real.cos (kelvinTheta ν x) +
      kelvinM (ν + 1) x * Real.cos (kelvinTheta (ν + 1) x - 1 / 4 * π) ∧
    deriv (kelvinBer ν) x = -(ν / x) * kelvinM ν x * Real.cos (kelvinTheta ν x) -
      kelvinM (ν - 1) x * Real.cos (kelvinTheta (ν - 1) x - 1 / 4 * π) := by
  simp only [kelvinM_eq_norm]; exact (kelvinFamily_J.eq8_9 ν hx).1

/-- **DLMF 10.68.9**, `x > 0`, every real `ν`. -/
theorem dlmf_10_68_9 (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (kelvinBei ν) x = 1 / 2 * kelvinM (ν + 1) x * Real.sin (kelvinTheta (ν + 1) x - 1 / 4 * π) -
      1 / 2 * kelvinM (ν - 1) x * Real.sin (kelvinTheta (ν - 1) x - 1 / 4 * π) ∧
    deriv (kelvinBei ν) x = ν / x * kelvinM ν x * Real.sin (kelvinTheta ν x) +
      kelvinM (ν + 1) x * Real.sin (kelvinTheta (ν + 1) x - 1 / 4 * π) ∧
    deriv (kelvinBei ν) x = -(ν / x) * kelvinM ν x * Real.sin (kelvinTheta ν x) -
      kelvinM (ν - 1) x * Real.sin (kelvinTheta (ν - 1) x - 1 / 4 * π) := by
  simp only [kelvinM_eq_norm]; exact (kelvinFamily_J.eq8_9 ν hx).2

/-- **DLMF 10.68.8, 10.68.9** for `ker`, `kei`, `N`, `φ`. -/
theorem dlmf_10_68_8_9_ker (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    (deriv (kelvinKer ν) x = 1 / 2 * kelvinN (ν + 1) x * Real.cos (kelvinPhaseN (ν + 1) x - 1 / 4 * π) -
      1 / 2 * kelvinN (ν - 1) x * Real.cos (kelvinPhaseN (ν - 1) x - 1 / 4 * π) ∧
    deriv (kelvinKer ν) x = ν / x * kelvinN ν x * Real.cos (kelvinPhaseN ν x) +
      kelvinN (ν + 1) x * Real.cos (kelvinPhaseN (ν + 1) x - 1 / 4 * π) ∧
    deriv (kelvinKer ν) x = -(ν / x) * kelvinN ν x * Real.cos (kelvinPhaseN ν x) -
      kelvinN (ν - 1) x * Real.cos (kelvinPhaseN (ν - 1) x - 1 / 4 * π)) ∧
    (deriv (kelvinKei ν) x = 1 / 2 * kelvinN (ν + 1) x * Real.sin (kelvinPhaseN (ν + 1) x - 1 / 4 * π) -
      1 / 2 * kelvinN (ν - 1) x * Real.sin (kelvinPhaseN (ν - 1) x - 1 / 4 * π) ∧
    deriv (kelvinKei ν) x = ν / x * kelvinN ν x * Real.sin (kelvinPhaseN ν x) +
      kelvinN (ν + 1) x * Real.sin (kelvinPhaseN (ν + 1) x - 1 / 4 * π) ∧
    deriv (kelvinKei ν) x = -(ν / x) * kelvinN ν x * Real.sin (kelvinPhaseN ν x) -
      kelvinN (ν - 1) x * Real.sin (kelvinPhaseN (ν - 1) x - 1 / 4 * π)) := by
  simp only [kelvinN_eq_norm]; exact kelvinFamily_K.eq8_9 ν hx

/-- **DLMF 10.68.10**, `x > 0`. -/
theorem dlmf_10_68_10 {x : ℝ} (hx : 0 < x) :
    deriv (kelvinBer 0) x = kelvinM 1 x * Real.cos (kelvinTheta 1 x - 1 / 4 * π) ∧
    deriv (kelvinBei 0) x = kelvinM 1 x * Real.sin (kelvinTheta 1 x - 1 / 4 * π) := by
  have a := (dlmf_10_68_8 0 hx).2.1
  have b := (dlmf_10_68_9 0 hx).2.1
  simp only [zero_div, zero_mul, zero_add] at a b
  exact ⟨a, b⟩

/-- **DLMF 10.68.10** for `ker`, `kei`, `N`, `φ`. -/
theorem dlmf_10_68_10_ker {x : ℝ} (hx : 0 < x) :
    deriv (kelvinKer 0) x = kelvinN 1 x * Real.cos (kelvinPhaseN 1 x - 1 / 4 * π) ∧
    deriv (kelvinKei 0) x = kelvinN 1 x * Real.sin (kelvinPhaseN 1 x - 1 / 4 * π) := by
  have a := (dlmf_10_68_8_9_ker 0 hx).1.2.1
  have b := (dlmf_10_68_8_9_ker 0 hx).2.2.1
  simp only [zero_div, zero_mul, zero_add] at a b
  exact ⟨a, b⟩

/-- **DLMF 10.68.11**, where `M_ν(x) ≠ 0`. -/
theorem dlmf_10_68_11 (ν : ℝ) {x : ℝ} (hx : 0 < x) (h0 : kelvinJ ν x ≠ 0) :
    deriv (kelvinM ν) x = ν / x * kelvinM ν x +
      kelvinM (ν + 1) x * Real.cos (kelvinTheta (ν + 1) x - kelvinTheta ν x - 1 / 4 * π) ∧
    deriv (kelvinM ν) x = -(ν / x) * kelvinM ν x -
      kelvinM (ν - 1) x * Real.cos (kelvinTheta (ν - 1) x - kelvinTheta ν x - 1 / 4 * π) := by
  rw [kelvinM_fun ν]; simp only [kelvinM_eq_norm]; exact kelvinFamily_J.eq11 ν hx h0

/-- **DLMF 10.68.11** for `N`, `φ`. -/
theorem dlmf_10_68_11_ker (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (kelvinN ν) x = ν / x * kelvinN ν x +
      kelvinN (ν + 1) x * Real.cos (kelvinPhaseN (ν + 1) x - kelvinPhaseN ν x - 1 / 4 * π) ∧
    deriv (kelvinN ν) x = -(ν / x) * kelvinN ν x -
      kelvinN (ν - 1) x * Real.cos (kelvinPhaseN (ν - 1) x - kelvinPhaseN ν x - 1 / 4 * π) := by
  rw [kelvinN_fun ν]; simp only [kelvinN_eq_norm]; exact kelvinFamily_K.eq11 ν hx (kelvinK_ne_zero ν hx)

/-- **DLMF 10.68.12**, where `ber_ν + i bei_ν` has no zeros on `[x, ∞)`. -/
theorem dlmf_10_68_12 (ν : ℝ) {x : ℝ} (hx : 0 < x) (hne : ∀ t, x ≤ t → kelvinJ ν t ≠ 0) :
    deriv (kelvinTheta ν) x = kelvinM (ν + 1) x / kelvinM ν x *
      Real.sin (kelvinTheta (ν + 1) x - kelvinTheta ν x - 1 / 4 * π) ∧
    deriv (kelvinTheta ν) x = -(kelvinM (ν - 1) x / kelvinM ν x) *
      Real.sin (kelvinTheta (ν - 1) x - kelvinTheta ν x - 1 / 4 * π) := by
  simp only [kelvinM_eq_norm]; exact kelvinFamily_J.eq12 ν hx (hne x le_rfl) (kelvinTheta_spec hx hne).2

/-- **DLMF 10.68.12** for `N`, `φ`. -/
theorem dlmf_10_68_12_ker (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (kelvinPhaseN ν) x = kelvinN (ν + 1) x / kelvinN ν x *
      Real.sin (kelvinPhaseN (ν + 1) x - kelvinPhaseN ν x - 1 / 4 * π) ∧
    deriv (kelvinPhaseN ν) x = -(kelvinN (ν - 1) x / kelvinN ν x) *
      Real.sin (kelvinPhaseN (ν - 1) x - kelvinPhaseN ν x - 1 / 4 * π) := by
  simp only [kelvinN_eq_norm]; exact kelvinFamily_K.eq12 ν hx (kelvinK_ne_zero ν hx) (kelvinPhaseN_spec ν hx).2

/-- **DLMF 10.68.13**, `x > 0`. -/
theorem dlmf_10_68_13 {x : ℝ} (hx : 0 < x) :
    deriv (kelvinM 0) x = kelvinM 1 x * Real.cos (kelvinTheta 1 x - kelvinTheta 0 x - 1 / 4 * π) ∧
    deriv (kelvinTheta 0) x = kelvinM 1 x / kelvinM 0 x * Real.sin (kelvinTheta 1 x - kelvinTheta 0 x - 1 / 4 * π) := by
  have a := (dlmf_10_68_11 0 hx (kelvinJ_ne_zero (by norm_num) hx)).1
  have b := (dlmf_10_68_12 0 hx fun t ht => kelvinJ_ne_zero (by norm_num) (hx.trans_le ht)).1
  simp only [zero_div, zero_mul, zero_add] at a b
  exact ⟨a, b⟩

/-- **DLMF 10.68.13** for `N`, `φ`. -/
theorem dlmf_10_68_13_ker {x : ℝ} (hx : 0 < x) :
    deriv (kelvinN 0) x = kelvinN 1 x * Real.cos (kelvinPhaseN 1 x - kelvinPhaseN 0 x - 1 / 4 * π) ∧
    deriv (kelvinPhaseN 0) x = kelvinN 1 x / kelvinN 0 x *
      Real.sin (kelvinPhaseN 1 x - kelvinPhaseN 0 x - 1 / 4 * π) := by
  have a := (dlmf_10_68_11_ker 0 hx).1
  have b := (dlmf_10_68_12_ker 0 hx).1
  simp only [zero_div, zero_mul, zero_add] at a b
  exact ⟨a, b⟩

/-- **DLMF 10.68.14**, where `ber_ν + i bei_ν` has no zeros on `[x, ∞)`. -/
theorem dlmf_10_68_14 (ν : ℝ) {x : ℝ} (hx : 0 < x) (hne : ∀ t, x ≤ t → kelvinJ ν t ≠ 0) :
    deriv (fun t => t * kelvinM ν t ^ 2 * deriv (kelvinTheta ν) t) x = x * kelvinM ν x ^ 2 ∧
    x ^ 2 * deriv (deriv (kelvinM ν)) x + x * deriv (kelvinM ν) x - ν ^ 2 * kelvinM ν x =
      x ^ 2 * kelvinM ν x * deriv (kelvinTheta ν) x ^ 2 := by
  have hT : ∀ᶠ t in 𝓝 x, HasDerivAt (kelvinTheta ν) (kelvinJD ν t / kelvinJ ν t).im t := by
    obtain ⟨y, hy, hyx, Θ, h1, -⟩ := exists_isPhaseAt hx (fun t ht => hasDerivAt_kelvinJ ν ht) (continuousOn_kelvinJD ν) hne
      (kelvin_direction ν).1
    filter_upwards [lt_mem_nhds hyx] with t ht
    exact (kelvinTheta_spec (hy.trans ht) fun u hu => h1.2.2.1 u (ht.le.trans hu)).2
  rw [kelvinM_fun ν]; exact kelvinFamily_J.eq14 ν hx (hne x le_rfl) hT

/-- **DLMF 10.68.14** for `N`, `φ`. -/
theorem dlmf_10_68_14_ker (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (fun t => t * kelvinN ν t ^ 2 * deriv (kelvinPhaseN ν) t) x = x * kelvinN ν x ^ 2 ∧
    x ^ 2 * deriv (deriv (kelvinN ν)) x + x * deriv (kelvinN ν) x - ν ^ 2 * kelvinN ν x =
      x ^ 2 * kelvinN ν x * deriv (kelvinPhaseN ν) x ^ 2 := by
  have hT : ∀ᶠ t in 𝓝 x, HasDerivAt (kelvinPhaseN ν) (kelvinKD ν t / kelvinK ν t).im t := by
    filter_upwards [lt_mem_nhds hx] with t ht using (kelvinPhaseN_spec ν ht).2
  rw [kelvinN_fun ν]; exact kelvinFamily_K.eq14 ν hx (kelvinK_ne_zero ν hx) hT

end Azurite.DLMF
