/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21UnifYWin
public import Azurite.Texts.DLMF.Chapter10.Section21UnifJ
public import Azurite.Texts.DLMF.Chapter10.Section21Interlace
public import Azurite.Texts.DLMF.Chapter10.Section20CD

@[expose] public section

/-!
# The zeros `y_{ν,m}` uniformly in `m` (the `Y` analogue of DLMF 10.21.41)

With `W` from `besselWY_eq` (`n = 3`, `W_Y = −√2ν^{−1/3}W`, `W ≈ Bi·S_A + Bi′·S_B`): at `ζ = 0`
(`x = ν`) the expansion gives `Y_ν(ν) < 0 < Y′_ν(ν)` for large `ν`, and then
`(xY′_ν)′ = (ν²/x − x)Y_ν` gives `Y_ν < 0 < Y′_ν` on all of `(0, ν]`
(`besselYr_neg_deriv_pos_of`). So the zeros of `Y_ν` are `νz(ζ*_k)`, one in each window around
`b_k`, the `k`-th being `y_{ν,k}`; `UnifYData.locate` and Taylor's theorem for `z` give
`y_{ν,m} = νz(ζ) + z(ζ)h(ζ)²B₀(ζ)/(2ν) + O(ν⁻³)`, `ζ = ν^{−2/3}b_m` (**`dlmf_10_21_41_Y`**).
-/

open Set Filter Topology
open scoped Real

namespace Azurite.DLMF

theorem besselWY_eq_mul (ν ζ : ℝ) :
    besselWY ν ζ = unifQ ζ ^ (-(1 / 2 : ℝ)) * besselYr ν (ν * unifZOf ζ) := rfl

/-- `W_Y′ + χW_Y = −q^{1/2}zνY′_ν(νz)`. -/
theorem besselWYd_add_chi (ν ζ : ℝ) :
    besselWYd ν ζ + unifChi ζ * besselWY ν ζ = -(unifQ ζ ^ (1 / 2 : ℝ) * unifZOf ζ * ν *
      besselYrD ν (ν * unifZOf ζ)) := by
  have hq := unifQ_pos ζ
  rw [besselWYd, liouvilleWd, besselWY, liouvilleW, unifChi, besselYsd, besselYs]
  have e1 : unifQ ζ ^ (-(1 / 2 : ℝ) - 1) = unifQ ζ ^ (-(1 / 2 : ℝ)) / unifQ ζ := by
    rw [Real.rpow_sub_one hq.ne']
  have e2 : unifQ ζ ^ (1 / 2 : ℝ) = unifQ ζ ^ (-(1 / 2 : ℝ)) * unifQ ζ := by
    rw [← Real.rpow_add_one hq.ne']; norm_num
  rw [e1, e2]
  field_simp
  ring

theorem besselY_ofReal_eq {ν t : ℝ} (ht : 0 < t) :
    besselY ν (t : ℂ) = ((besselYr ν t : ℝ) : ℂ) :=
  Complex.ext (by simp [besselYr]) (by simp [besselY_ofReal_im ν ht])

theorem deriv_besselY_ofReal_eq {ν t : ℝ} (ht : 0 < t) :
    deriv (besselY ν) (t : ℂ) = ((besselYrD ν t : ℝ) : ℂ) :=
  Complex.ext (by simp [besselYrD]) (by simp [deriv_besselY_ofReal_im ν ht])

/-- **`Y_ν < 0 < Y′_ν` on `(0, ν]`** once `Y_ν(ν) < 0 < Y′_ν(ν)` (`ν > 0`): `(xY′)′ = (ν²/x − x)Y`. -/
theorem besselYr_neg_deriv_pos_of {ν : ℝ} (hν : 0 < ν) (h0 : besselYr ν ν < 0)
    (h1 : 0 < besselYrD ν ν) : ∀ x, 0 < x → x ≤ ν → besselYr ν x < 0 ∧ 0 < besselYrD ν x := by
  set g := fun x => x * besselYrD ν x
  have hg' : ∀ x, 0 < x → HasDerivAt g ((ν ^ 2 / x - x) * besselYr ν x) x := by
    intro x hx
    have h := (hasDerivAt_id x).mul (hasDerivAt_besselYrD (ν := ν) hx)
    refine h.congr_deriv ?_
    simp only [id]; field_simp; ring
  have hYc : ∀ x, 0 < x → ContinuousAt (besselYr ν) x := fun x hx =>
    (hasDerivAt_besselYr (ν := ν) hx).continuousAt
  -- `g` is antitone on `[a, ν]` wherever `Y ≤ 0` on `(a, ν)`
  have hanti : ∀ a, 0 < a → a ≤ ν → (∀ x ∈ Ioo a ν, besselYr ν x ≤ 0) → ∀ x ∈ Icc a ν,
      ν * besselYrD ν ν ≤ x * besselYrD ν x := by
    intro a ha haν hY x hx
    have : AntitoneOn g (Icc a ν) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc a ν)
        (fun y hy => (hg' y (by linarith [hy.1])).continuousAt.continuousWithinAt)
        (fun y hy => by
          rw [interior_Icc] at hy
          exact (hg' y (by linarith [hy.1])).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          rw [interior_Icc] at hy
          rw [(hg' y (by linarith [hy.1])).deriv]
          have hy0 : 0 < y := by linarith [hy.1]
          have : 0 ≤ ν ^ 2 / y - y := by
            rw [sub_nonneg, le_div_iff₀ hy0]; nlinarith [hy.2]
          exact mul_nonpos_of_nonneg_of_nonpos this (hY y hy))
    exact this hx ⟨haν, le_rfl⟩ hx.2
  have hneg : ∀ x, 0 < x → x ≤ ν → besselYr ν x < 0 := by
    intro x₀ hx₀ hx₀ν
    by_contra hc
    push Not at hc
    set S := {x | x ∈ Icc x₀ ν ∧ 0 ≤ besselYr ν x}
    have hS0 : x₀ ∈ S := ⟨⟨le_rfl, hx₀ν⟩, hc⟩
    have hSc : IsClosed S := by
      have hcont : ContinuousOn (besselYr ν) (Icc x₀ ν) := fun y hy =>
        (hYc y (by linarith [hy.1])).continuousWithinAt
      exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hSb : BddAbove S := ⟨ν, fun y hy => hy.1.2⟩
    set s := sSup S
    have hsS : s ∈ S := hSc.csSup_mem ⟨x₀, hS0⟩ hSb
    have hs0 : 0 < s := by linarith [hsS.1.1]
    have hsν : s < ν := by
      rcases eq_or_lt_of_le hsS.1.2 with h | h
      · rw [h] at hsS; linarith [hsS.2]
      · exact h
    have hY : ∀ x ∈ Ioo s ν, besselYr ν x ≤ 0 := by
      intro x hx
      by_contra h; push Not at h
      have : x ≤ s := le_csSup hSb ⟨⟨hsS.1.1.trans hx.1.le, hx.2.le⟩, h.le⟩
      linarith [hx.1]
    have hgpos := hanti s hs0 hsν.le hY
    -- `Y′ > 0` on `[s, ν]`, so `Y(s) < Y(ν) < 0`
    have hD : ∀ x ∈ Icc s ν, 0 < besselYrD ν x := by
      intro x hx
      have := hgpos x hx
      have hx0 : 0 < x := by linarith [hx.1]
      have : 0 < x * besselYrD ν x := lt_of_lt_of_le (mul_pos hν h1) this
      exact pos_of_mul_pos_right this hx0.le
    have hmono : StrictMonoOn (besselYr ν) (Icc s ν) :=
      strictMonoOn_of_deriv_pos (convex_Icc s ν)
        (fun y hy => (hYc y (by linarith [hy.1])).continuousWithinAt)
        (fun y hy => by
          rw [interior_Icc] at hy
          rw [(hasDerivAt_besselYr (ν := ν) (by linarith [hy.1])).deriv]
          exact hD y ⟨hy.1.le, hy.2.le⟩)
    have := hmono ⟨le_rfl, hsν.le⟩ ⟨hsν.le, le_rfl⟩ hsν
    linarith [hsS.2]
  intro x hx hxν
  refine ⟨hneg x hx hxν, ?_⟩
  have := hanti x hx hxν (fun y hy => (hneg y (by linarith [hy.1]) hy.2.le).le) x ⟨le_rfl, hxν⟩
  have : 0 < x * besselYrD ν x := lt_of_lt_of_le (mul_pos hν h1) this
  exact pos_of_mul_pos_right this hx.le

set_option maxHeartbeats 4000000 in
/-- **`y_{ν,m}` is the zero in the `m`-th window around `b_m`**, located as in
`UnifYData.locate`; with the data of 10.20.4 and the signs on `(0, ν]`. -/
theorem unif_Y_zeros_data : ∃ C ν₃ K : ℝ, 0 ≤ C ∧ 1 ≤ ν₃ ∧ 0 ≤ K ∧ ∀ ν ≥ ν₃,
    ∃ W W' : ℝ → ℝ, (∀ x, besselWY ν x = -(√2 * ν ^ (-(1 / 3 : ℝ))) * W x) ∧
      UnifYData ν C W W' ∧
      (∀ x, 0 < x → x ≤ ν → besselYr ν x < 0 ∧ 0 < besselYrD ν x) ∧
      ∀ m : ℕ, 1 ≤ m → ∃ ζ : ℝ, besselYZero ν m = ν * unifZOf ζ ∧
        (ν ^ (1 / 3 : ℝ)) ^ 2 * ζ ∈ Icc (winLY m) (winRY m) ∧ W ζ = 0 ∧
        |(ν ^ (1 / 3 : ℝ)) ^ 2 * ζ - (airyZeroB m -
            unifBc 0 (airyZeroB m / (ν ^ (1 / 3 : ℝ)) ^ 2) / (ν ^ (1 / 3 : ℝ)) ^ 4)| *
          ((ν ^ (1 / 3 : ℝ)) ^ 10 * √(1 - airyZeroB m / (ν ^ (1 / 3 : ℝ)) ^ 2)) ≤ K := by
  obtain ⟨C₀, hWY⟩ := besselWY_eq (n := 3) (by norm_num)
  set C := |C₀|
  obtain ⟨ν₁, hν₁, hzer⟩ := UnifYData.zeros C
  obtain ⟨ν₂, K, hν₂, hK, hloc⟩ := UnifYData.locate C
  obtain ⟨K1, hK10, hK1⟩ := UnifYData.approx_Bi
  obtain ⟨K2, L2, hK20, hL20, hK2⟩ := UnifYData.approx_BiD
  obtain ⟨cA, hcA0, hcA⟩ := sumA_sub_one
  obtain ⟨Kχ, hKχ⟩ := unifChi_bound
  have hKχ0 : 0 ≤ Kχ := (abs_nonneg _).trans (hKχ 0)
  set M0 := airyM 0
  have hM0 := airyM_pos 0
  have hB0 := airyBi_pos_of_nonneg (le_refl (0 : ℝ))
  have hBD0 := airyBiD_pos_of_nonneg (le_refl (0 : ℝ))
  set E1 := K1 + √2 * |C|
  set E2 := K2 + L2 * |C|
  set T := (E2 / M0 + Kχ * (M0 * (1 + cA + E1))) / Airy.BiD 0
  have hT : 0 ≤ T := by positivity
  refine ⟨C, max (max (max ν₁ ν₂) (2 * cA + 1)) (max (2 * E1 * M0 / Airy.Bi 0 + 1) ((T + 1) ^ 3)),
    K, abs_nonneg _, le_max_of_le_left (le_max_of_le_left (le_max_of_le_left hν₁)), hK,
    fun ν hν => ?_⟩
  have hν1' : ν₁ ≤ ν := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hν))
  have hν2' : ν₂ ≤ ν := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hν))
  have hνA : 2 * cA + 1 ≤ ν := (le_max_right _ _).trans ((le_max_left _ _).trans hν)
  have hνB : 2 * E1 * M0 / Airy.Bi 0 + 1 ≤ ν :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hν)
  have hνT : (T + 1) ^ 3 ≤ ν := (le_max_right _ _).trans ((le_max_right _ _).trans hν)
  have hν1 : 1 ≤ ν := hν₁.trans hν1'
  have hν0 : 0 < ν := by linarith
  obtain ⟨W, W', hrel, hap, hder, hapD⟩ := hWY ν hν1
  have hD : UnifYData ν C W W' := ⟨fun x => (hap x).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)) (eBi_pos _).le), hder,
    fun x => (hapD x).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (by positivity))
      (envBiD_nonneg _))⟩
  set w := ν ^ (1 / 3 : ℝ) with hwdef
  have hw : 1 ≤ w := one_le_rpow_third hν1
  have hw3 : w ^ 3 = ν := rpow_third_pow_three hν0.le
  have hw2pos : 0 < w ^ 2 := by positivity
  set fac := -(√2 * ν ^ (-(1 / 3 : ℝ)))
  have hfacneg : fac < 0 := by
    simp only [fac]; have := Real.rpow_pos_of_pos hν0 (-(1 / 3 : ℝ)); have : 0 < √2 := by positivity
    nlinarith
  have hfac : fac ≠ 0 := hfacneg.ne
  have hWeq : W = fun t => besselWY ν t / fac := by
    funext t; rw [hrel t]; field_simp
  have hW'eq : ∀ ζ, W' ζ = besselWYd ν ζ / fac := by
    intro ζ
    have h1 : HasDerivAt W (besselWYd ν ζ / fac) ζ := by
      rw [hWeq]; exact (besselWY_ode hν0 ζ).1.div_const fac
    exact (hD.hasDeriv ζ).unique h1
  -- the signs at `x = ν` (`ζ = 0`)
  have hSA0 : 1 / 2 ≤ sumA unifAc ν 3 0 := by
    have h := hcA ν hν1 0
    have : cA / ν ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith [(abs_le.1 (h.trans this)).1]
  have hSA0' : |sumA unifAc ν 3 0| ≤ 1 + cA := by
    have h := hcA ν hν1 0
    have : cA / ν ^ 2 ≤ cA := div_le_self hcA0 (one_le_pow₀ hν1)
    have := abs_sub_abs_le_abs_sub (sumA unifAc ν 3 0) 1
    rw [abs_one] at this; linarith
  have happ0 := hK1 ν C hν1 W W' hD 0 le_rfl
  rw [mul_zero] at happ0
  have hW0 : 0 < W 0 := by
    have h2 : Airy.Bi 0 * (1 / 2) ≤ Airy.Bi 0 * sumA unifAc ν 3 0 :=
      mul_le_mul_of_nonneg_left hSA0 hB0.le
    have h3 : E1 / ν * M0 < Airy.Bi 0 * (1 / 2) := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hν0]
      have : 2 * E1 * M0 / Airy.Bi 0 < ν := by linarith
      rw [div_lt_iff₀ hB0] at this; nlinarith
    linarith [(abs_le.1 happ0).1]
  have hW0b : |W 0| ≤ M0 * (1 + cA + E1) := by
    have h2 : |Airy.Bi 0 * sumA unifAc ν 3 0| ≤ M0 * (1 + cA) := by
      rw [abs_mul]
      exact mul_le_mul (airyM_envelope 0).2 hSA0' (abs_nonneg _) hM0.le
    have h3 : E1 / ν * M0 ≤ E1 * M0 := by
      gcongr; exact div_le_self (by positivity) hν1
    have := abs_sub_abs_le_abs_sub (W 0) (Airy.Bi 0 * sumA unifAc ν 3 0)
    nlinarith
  have hwT : T + 1 ≤ w := by
    by_contra hc; push Not at hc
    have := pow_lt_pow_left₀ hc (by linarith : (0 : ℝ) ≤ w) (by norm_num : (3 : ℕ) ≠ 0)
    linarith
  have hU0 : 0 < W' 0 + unifChi 0 * W 0 := by
    have h1 := hK2 ν C hν1 W W' hD 0 le_rfl
    rw [mul_zero] at h1
    have h2 : |unifChi 0 * W 0| ≤ Kχ * (M0 * (1 + cA + E1)) := by
      rw [abs_mul]; exact mul_le_mul (hKχ 0) hW0b (abs_nonneg _) hKχ0
    have hw2 : T < w ^ 2 := by nlinarith
    have h3 : E2 / M0 + Kχ * (M0 * (1 + cA + E1)) < w ^ 2 * Airy.BiD 0 := by
      have : T * Airy.BiD 0 = E2 / M0 + Kχ * (M0 * (1 + cA + E1)) := by
        simp only [T]; field_simp
      rw [← this]; exact mul_lt_mul_of_pos_right hw2 hBD0
    linarith [(abs_le.1 h1).1, (abs_le.1 h2).1]
  have hYν : besselYr ν ν < 0 ∧ 0 < besselYrD ν ν := by
    have hq0 := unifQ_pos 0
    have hqh : 0 < unifQ 0 ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hq0 _
    constructor
    · have h := hrel 0
      rw [besselWY_eq_mul, unifZOf_zero, mul_one] at h
      have hqn : 0 < unifQ 0 ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hq0 _
      have : unifQ 0 ^ (-(1 / 2 : ℝ)) * besselYr ν ν < 0 := by
        rw [h]; exact mul_neg_of_neg_of_pos hfacneg hW0
      exact neg_of_mul_neg_right this hqn.le
    · have h := besselWYd_add_chi ν 0
      rw [show besselWYd ν 0 = fac * W' 0 by rw [hW'eq]; field_simp, hrel 0, unifZOf_zero] at h
      have e : fac * (W' 0 + unifChi 0 * W 0) = -(unifQ 0 ^ (1 / 2 : ℝ) * ν * besselYrD ν ν) := by
        simp only [mul_one] at h; linear_combination h
      have : fac * (W' 0 + unifChi 0 * W 0) < 0 := mul_neg_of_neg_of_pos hfacneg hU0
      rw [e] at this
      have : 0 < unifQ 0 ^ (1 / 2 : ℝ) * ν * besselYrD ν ν := by linarith
      exact pos_of_mul_pos_right this (by positivity)
  have hsign := besselYr_neg_deriv_pos_of hν0 hYν.1 hYν.2
  refine ⟨W, W', hrel, hD, hsign, fun m hm => ?_⟩
  obtain ⟨hoff, hwin⟩ := hzer ν hν1' W W' hD
  have hYW : ∀ ζ, besselY ν ((ν * unifZOf ζ : ℝ) : ℂ) = 0 ↔ W ζ = 0 := by
    intro ζ
    have hpos : 0 < ν * unifZOf ζ := mul_pos hν0 (unifZOf_pos ζ)
    rw [besselY_ofReal_eq_zero_iff hpos]
    have hq : 0 < unifQ ζ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (unifQ_pos ζ) _
    have := hrel ζ
    rw [besselWY_eq_mul] at this
    constructor
    · intro h0
      rw [h0, mul_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hfac
    · intro h0
      rw [h0, mul_zero] at this
      exact (mul_eq_zero.1 this).resolve_left hq.ne'
  have hex : ∀ n : ℕ, ∃ ζ, w ^ 2 * ζ ∈ Icc (winLY (n + 1)) (winRY (n + 1)) ∧ W ζ = 0 :=
    fun n => (hwin (n + 1) (by omega)).exists
  choose ζs hζs using hex
  set Z : ℕ → ℝ := fun n => ν * unifZOf (ζs n)
  have hZmono : StrictMono Z := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    have h1 : w ^ 2 * ζs (n + 1) < w ^ 2 * ζs n :=
      lt_of_le_of_lt (hζs (n + 1)).1.2
        (lt_of_lt_of_le (winRY_succ_lt_winLY (by omega : 1 ≤ n + 1)) (hζs n).1.1)
    have h2 : ζs (n + 1) < ζs n := lt_of_mul_lt_mul_left h1 hw2pos.le
    exact mul_lt_mul_of_pos_left (strictAnti_unifZOf h2) hν0
  obtain ⟨hYpos, hYmono, hYall⟩ := dlmf_10_21_i_Y hν0.le
  set f : ℕ → ℝ := fun n => besselYZero ν (n + 1)
  have hrange : range f = range Z := by
    ext y; constructor
    · rintro ⟨n, rfl⟩
      obtain ⟨hyp, hy0⟩ := hYpos (n + 1) (by omega)
      have hyν : ν < f n := by
        by_contra hc; push Not at hc
        have := (hsign (f n) hyp hc).1
        rw [besselY_ofReal_eq_zero_iff hyp] at hy0
        linarith
      set ζ := unifZeta (f n / ν)
      have hzζ : unifZOf ζ = f n / ν := unifZOf_unifZeta (div_pos hyp hν0)
      have hyz : f n = ν * unifZOf ζ := by rw [hzζ]; field_simp
      have hζ0 : ζ < 0 := by
        by_contra hc; push Not at hc
        have := unifZOf_le_one_of_nonneg hc
        rw [hzζ, div_le_one hν0] at this; linarith
      have hW0' : W ζ = 0 := (hYW ζ).1 (by rw [← hyz]; exact hy0)
      have hwin' : ∃ k : ℕ, 1 ≤ k ∧ |airyTheta (w ^ 2 * ζ) - (k - 1 / 2) * π| ≤ windowThetaY := by
        by_contra hc
        push Not at hc
        exact hoff ζ hζ0.le hc hW0'
      obtain ⟨k, hk, hkθ⟩ := hwin'
      have hmem := (mem_winY_iff hk _).2 hkθ
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have huniq := (hwin (k' + 1) hk).unique ⟨hmem, hW0'⟩ (hζs k')
      exact ⟨k', by simp only [Z]; rw [← huniq, ← hyz]⟩
    · rintro ⟨n, rfl⟩
      have hZ0 : besselY ν ((Z n : ℝ) : ℂ) = 0 := (hYW (ζs n)).2 (hζs n).2
      obtain ⟨m', hm', hm'e⟩ := hYall (Z n) (mul_pos hν0 (unifZOf_pos _)) hZ0
      obtain ⟨p, rfl⟩ : ∃ p, m' = p + 1 := ⟨m' - 1, by omega⟩
      exact ⟨p, hm'e.symm⟩
  have hfZ := strictMono_eq_of_range_eq hYmono hZmono hrange
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  exact ⟨ζs p, congrFun hfZ p, (hζs p).1, (hζs p).2,
    hloc ν hν2' W W' hD (p + 1) hm (ζs p) (hζs p).1 (hζs p).2⟩

/-- **DLMF 10.21.41, `Y` form**: `y_{ν,m} = νz(ζ) + z(ζ)h(ζ)²B₀(ζ)/(2ν) + O(ν⁻³)`, `ζ = ν^{−2/3}b_m`,
uniformly for `m = 1, 2, …`. -/
theorem dlmf_10_21_41_Y : ∃ C ν₀ : ℝ, ∀ ν ≥ ν₀, ∀ m : ℕ, 1 ≤ m →
    |besselYZero ν m - (ν * unifZOf (ν ^ (-(2 / 3) : ℝ) * airyZeroB m) +
        unifZOf (ν ^ (-(2 / 3) : ℝ) * airyZeroB m) * unifH (ν ^ (-(2 / 3) : ℝ) * airyZeroB m) ^ 2 *
          unifBc 0 (ν ^ (-(2 / 3) : ℝ) * airyZeroB m) / (2 * ν))| ≤ C / ν ^ 3 := by
  obtain ⟨C, ν₃, K, -, hν₃, hK, hdata⟩ := unif_Y_zeros_data
  obtain ⟨Cz, hCz, hzt⟩ := unifZOf_taylor
  obtain ⟨Czq, hCzq, hzq⟩ := zq_bound
  obtain ⟨cB0, hB0⟩ := unifBc_bounded 0
  set b := |cB0|
  refine ⟨Cz * (b + K) ^ 2 + Czq * K, ν₃, fun ν hν m hm => ?_⟩
  have hν1 : 1 ≤ ν := hν₃.trans hν
  have hν0 : 0 < ν := by linarith
  obtain ⟨W, W', -, -, hsign, hz⟩ := hdata ν hν
  obtain ⟨ζs, hj, -, -, hb⟩ := hz m hm
  set w := ν ^ (1 / 3 : ℝ) with hwdef
  have hw : 1 ≤ w := one_le_rpow_third hν1
  have hw3 : w ^ 3 = ν := rpow_third_pow_three hν0.le
  set a := airyZeroB m
  have ha : a < -1 := (winY_sub hm (airyZeroB_mem_winY hm)).1
  set ζm := a / w ^ 2 with hζm
  have hζme : ν ^ (-(2 / 3) : ℝ) * a = ζm := by
    rw [rpow_neg_two_thirds_eq hν0]; simp only [ζm]; ring
  rw [hζme]
  have hζm0 : ζm < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  set sk := √(1 - ζm)
  have hsk : 1 ≤ sk := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 - ζm by linarith); rwa [Real.sqrt_one] at this
  -- `ζ*` is negative: `j_{ν,m} > ν`
  have hj1 : ν < besselYZero ν m := by
    obtain ⟨hyp, hy0⟩ := (dlmf_10_21_i_Y hν0.le).1 m hm
    by_contra hc; push Not at hc
    have := (hsign _ hyp hc).1
    rw [besselY_ofReal_eq_zero_iff hyp] at hy0
    linarith
  have hζs0 : ζs < 0 := by
    by_contra hc; push Not at hc
    have := unifZOf_le_one_of_nonneg hc
    rw [hj] at hj1; nlinarith
  -- `Δ = ζ* − ζ_m = −B₀(ζ_m)/ν² + ε`
  set B := unifBc 0 ζm
  set Δ := ζs - ζm
  have hw6 : w ^ 6 = ν ^ 2 := by rw [← hw3]; ring
  have hε : |Δ + B / w ^ 6| * (w ^ 12 * sk) ≤ K := by
    have e : |w ^ 2 * ζs - (a - B / w ^ 4)| * (w ^ 10 * sk) = |Δ + B / w ^ 6| * (w ^ 12 * sk) := by
      have hw0 : 0 < w := by linarith
      have e1 : w ^ 2 * ζs - (a - B / w ^ 4) = w ^ 2 * (Δ + B / w ^ 6) := by
        simp only [Δ, ζm]; field_simp; ring
      rw [e1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < w ^ 2)]; ring
    rw [← e]; exact hb
  have hεb : |Δ + B / w ^ 6| ≤ K / (w ^ 12 * sk) := by
    rw [le_div_iff₀ (by positivity)]; exact hε
  have hBb : |B| ≤ b := (hB0 ζm).trans (le_abs_self _)
  have hΔ : |Δ| ≤ (b + K) / w ^ 6 := by
    have h1 : K / (w ^ 12 * sk) ≤ K / w ^ 6 := by
      apply div_le_div_of_nonneg_left hK (by positivity)
      calc w ^ 6 ≤ w ^ 12 := pow_le_pow_right₀ hw (by norm_num)
        _ ≤ w ^ 12 * sk := le_mul_of_one_le_right (by positivity) hsk
    have h2 : |B / w ^ 6| ≤ b / w ^ 6 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < w ^ 6)]
      exact div_le_div_of_nonneg_right hBb (by positivity)
    have h3 := abs_sub_abs_le_abs_sub (Δ + B / w ^ 6) (B / w ^ 6)
    rw [add_sub_cancel_right] at h3
    have : |Δ| ≤ K / w ^ 6 + b / w ^ 6 := by
      have := abs_add_le (Δ + B / w ^ 6) (-(B / w ^ 6))
      rw [add_neg_cancel_right, abs_neg] at this
      linarith
    calc |Δ| ≤ K / w ^ 6 + b / w ^ 6 := this
      _ = (b + K) / w ^ 6 := by ring
  -- Taylor for `z`
  have hT := hzt ζm ζs hζm0.le hζs0.le
  have hzqm := hzq ζm hζm0.le
  rw [hj, unifH_sq hζm0.ne]
  set z := unifZOf ζm
  set q := unifQ ζm
  have e : ν * unifZOf ζs - (ν * z + z * (2 * q) * B / (2 * ν)) =
      ν * (unifZOf ζs - z + z * q * (ζs - ζm)) - ν * (z * q) * (Δ + B / w ^ 6) := by
    simp only [Δ]; rw [hw6]; field_simp; ring
  rw [e]
  have h1 : |ν * (unifZOf ζs - z + z * q * (ζs - ζm))| ≤ Cz * (b + K) ^ 2 / ν ^ 3 := by
    rw [abs_mul, abs_of_pos hν0]
    have hΔ2 : (ζs - ζm) ^ 2 ≤ ((b + K) / w ^ 6) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hΔ 2
    calc ν * |unifZOf ζs - z + z * q * (ζs - ζm)| ≤ ν * (Cz * ((b + K) / w ^ 6) ^ 2) :=
          mul_le_mul_of_nonneg_left (hT.trans (mul_le_mul_of_nonneg_left hΔ2 hCz)) hν0.le
      _ = Cz * (b + K) ^ 2 / ν ^ 3 := by rw [hw6]; field_simp
  have h2 : |ν * (z * q) * (Δ + B / w ^ 6)| ≤ Czq * K / ν ^ 3 := by
    have hzq0 : 0 ≤ z * q := (mul_pos (unifZOf_pos _) (unifQ_pos _)).le
    rw [abs_mul, abs_mul, abs_of_pos hν0, abs_of_nonneg hzq0]
    calc ν * (z * q) * |Δ + B / w ^ 6| ≤ ν * (Czq * sk) * (K / (w ^ 12 * sk)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hzqm hν0.le) hεb (abs_nonneg _) (by positivity)
      _ = Czq * K / ν ^ 3 := by
          have : w ^ 12 = ν ^ 4 := by rw [← hw3]; ring
          rw [this]; field_simp
  calc _ ≤ _ := abs_sub _ _
    _ ≤ Cz * (b + K) ^ 2 / ν ^ 3 + Czq * K / ν ^ 3 := add_le_add h1 h2
    _ = _ := by ring

end Azurite.DLMF
