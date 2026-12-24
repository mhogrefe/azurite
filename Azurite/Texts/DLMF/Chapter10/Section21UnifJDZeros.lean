/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21UnifJDWin
public import Azurite.Texts.DLMF.Chapter10.Section21UnifJD

@[expose] public section

/-!
# The zeros `j′_{ν,m}` uniformly in `m` (DLMF 10.21.43–44)

`W_J′ + χW_J = −q^{1/2}zνJ′_ν(νz)` (`besselWJd_add_chi`), so the zeros of `J′_ν` on `(ν, ∞)` are
`νz(ζ*)` with `U(ζ*) = 0`, `U = W′ + χW`. Off the windows around `a′_k` there are none; in each
there is one, and only one: `J_ν` keeps its sign there (`W ≠ 0`), and at a zero `t > ν` of `J′_ν`,
`J″_ν(t) = −(1 − ν²/t²)J_ν(t)`, so `J′_ν` crosses zero in one direction only
(`false_of_two_zeros_of_deriv_pos`). As for `j_{ν,m}`, the `m`-th zero is in the `m`-th window
(`unif_Jd_zeros_data`); `UnifJData.locateD` and Taylor's theorem for `z` give **10.21.43**, and
`W(ζ*) = Ai(a′_m)(1 + O(ν^{−4/3}))` gives **10.21.44**.
-/

open Set Filter Topology
open scoped Real

namespace Azurite.DLMF

/-- A function whose derivative is positive at each of its zeros in `[a, b]` cannot vanish at
both `a` and `b`. -/
theorem false_of_two_zeros_of_deriv_pos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ Icc a b, f x = 0 → 0 < f' x)
    (ha : f a = 0) (hb : f b = 0) : False := by
  have hloc : ∀ r ∈ Icc a b, f r = 0 → ∃ ε > 0, ∀ y, |y - r| < ε →
      SignType.sign (f y) = SignType.sign (y - r) := by
    intro r hr h0
    have hd : deriv f r > 0 := by rw [(hf r hr).deriv]; exact hpos r hr h0
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1
      (eventually_nhdsWithin_sign_eq_of_deriv_pos hd h0)
    exact ⟨ε, hε, fun y hy => h (by rwa [Real.dist_eq])⟩
  have hcont : ContinuousOn f (Icc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  obtain ⟨εa, hεa, hsa⟩ := hloc a ⟨le_rfl, hab.le⟩ ha
  set p := a + min (εa / 2) ((b - a) / 2)
  have hm1 : 0 < min (εa / 2) ((b - a) / 2) := lt_min (by linarith) (by linarith)
  have hm2 : min (εa / 2) ((b - a) / 2) ≤ εa / 2 := min_le_left _ _
  have hm3 : min (εa / 2) ((b - a) / 2) ≤ (b - a) / 2 := min_le_right _ _
  have hap : a < p := by simp only [p]; linarith
  have hpb : p < b := by simp only [p]; linarith
  have hfp : 0 < f p := by
    have h := hsa p (by rw [abs_of_pos (by linarith)]; simp only [p]; linarith)
    rw [sign_pos (by linarith : 0 < p - a)] at h
    exact sign_eq_one_iff.1 h
  set S := {y | y ∈ Icc p b ∧ f y ≤ 0}
  have hbS : b ∈ S := ⟨⟨hpb.le, le_rfl⟩, hb.le⟩
  have hSc : IsClosed S := by
    have : S = Icc p b ∩ f ⁻¹' Iic 0 := rfl
    rw [this]
    exact (hcont.mono (Icc_subset_Icc hap.le le_rfl)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Iic
  have hSb : BddBelow S := ⟨p, fun y hy => hy.1.1⟩
  set u := sInf S
  have huS : u ∈ S := hSc.csInf_mem ⟨b, hbS⟩ hSb
  have hpu : p < u := by
    rcases eq_or_lt_of_le huS.1.1 with h | h
    · rw [← h] at huS; linarith [huS.2]
    · exact h
  have hbelow : ∀ y, p ≤ y → y < u → 0 < f y := by
    intro y hy1 hy2
    by_contra hc
    push Not at hc
    have : u ≤ y := csInf_le hSb ⟨⟨hy1, hy2.le.trans huS.1.2⟩, hc⟩
    linarith
  -- `f(u) = 0`
  have hfu : f u = 0 := by
    obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc' hpu.le
      (hcont.mono (Icc_subset_Icc hap.le huS.1.2)) (show (0 : ℝ) ∈ Icc (f u) (f p) from
        ⟨huS.2, hfp.le⟩)
    rcases eq_or_lt_of_le hr.2 with h | h
    · rw [← h]; exact hfr
    · exact absurd hfr (hbelow r hr.1 h).ne'
  obtain ⟨εu, hεu, hsu⟩ := hloc u ⟨hap.le.trans hpu.le, huS.1.2⟩ hfu
  set y := max p (u - εu / 2)
  have hyu : y < u := max_lt hpu (by linarith)
  have hy := hsu y (by
    rw [abs_of_neg (by linarith)]
    have : u - εu / 2 ≤ y := le_max_right _ _
    linarith)
  rw [sign_neg (by linarith : y - u < 0)] at hy
  have := sign_eq_neg_one_iff.1 hy
  linarith [hbelow y (le_max_left _ _) hyu]

/-- `W_J′ + χW_J = −q^{1/2}zνJ′_ν(νz)`. -/
theorem besselWJd_add_chi {ν : ℝ} (hν : 0 < ν) (ζ : ℝ) :
    besselWJd ν ζ + unifChi ζ * besselWJ ν ζ = -(unifQ ζ ^ (1 / 2 : ℝ) * unifZOf ζ * ν *
      besselJrD ν (ν * unifZOf ζ)) := by
  have hq := unifQ_pos ζ
  rw [besselWJd, liouvilleWd, besselWJ, liouvilleW, unifChi, besselJsd_eq hν (unifZOf_pos ζ)]
  have e1 : unifQ ζ ^ (-(1 / 2 : ℝ) - 1) = unifQ ζ ^ (-(1 / 2 : ℝ)) / unifQ ζ := by
    rw [Real.rpow_sub_one hq.ne']
  have e2 : unifQ ζ ^ (1 / 2 : ℝ) = unifQ ζ ^ (-(1 / 2 : ℝ)) * unifQ ζ := by
    rw [← Real.rpow_add_one hq.ne']; norm_num
  rw [e1, e2]
  field_simp
  ring

theorem deriv_besselJ_ofReal_eq {ν t : ℝ} (ht : 0 < t) :
    deriv (besselJ ν) (t : ℂ) = ((besselJrD ν t : ℝ) : ℂ) :=
  Complex.ext (by simp [besselJrD]) (by simp [deriv_besselJ_ofReal_im ν ht])

theorem besselJ_ofReal_eq {ν t : ℝ} (ht : 0 < t) :
    besselJ ν (t : ℂ) = ((besselJr ν t : ℝ) : ℂ) :=
  Complex.ext (by simp [besselJr]) (by simp [besselJ_ofReal_im ν ht])

set_option maxHeartbeats 4000000 in
/-- **`j′_{ν,m}` is the zero in the `m`-th window around `a′_m`**, located as in
`UnifJData.locateD`; with the data of 10.20.4 used. -/
theorem unif_Jd_zeros_data : ∃ C ν₃ K : ℝ, 0 ≤ C ∧ 1 ≤ ν₃ ∧ 0 ≤ K ∧ ∀ ν ≥ ν₃,
    ∃ W W' : ℝ → ℝ, ∃ δ : ℝ, |δ| ≤ C / ν ^ (2 * 3 - 1) ∧
      (∀ x, besselWJ ν x = √2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δ) * W x) ∧ UnifJData ν C W W' ∧
      ∀ m : ℕ, 1 ≤ m → ∃ ζ : ℝ, besselJdZero ν m = ν * unifZOf ζ ∧
        |(ν ^ (1 / 3 : ℝ)) ^ 2 * ζ - (airyZeroAD m -
            unifCc 0 (airyZeroAD m / (ν ^ (1 / 3 : ℝ)) ^ 2) /
              (airyZeroAD m * (ν ^ (1 / 3 : ℝ)) ^ 2))| *
            ((ν ^ (1 / 3 : ℝ)) ^ 4 * √(1 - airyZeroAD m / (ν ^ (1 / 3 : ℝ)) ^ 2)) ≤ K ∧
        |W ζ - Airy.Ai (airyZeroAD m)| * airyN (airyZeroAD m) ≤ K / (ν ^ (1 / 3 : ℝ)) ^ 4 ∧
        |(ν ^ (1 / 3 : ℝ)) ^ 2 * ζ - airyZeroAD m| ≤ K / (ν ^ (1 / 3 : ℝ)) ^ 2 := by
  obtain ⟨C, ν₀, hC0, hν₀, hWJ⟩ := besselWJ_eq (n := 3) (by norm_num)
  obtain ⟨ν₁, hν₁, hzer⟩ := UnifJData.zerosD C
  obtain ⟨ν₂, K, hν₂, hK, hloc⟩ := UnifJData.locateD C
  refine ⟨C, max (max ν₀ ν₁) (max ν₂ (2 * C + 2)), K, hC0,
    le_max_of_le_left (le_max_of_le_left hν₀), hK, fun ν hν => ?_⟩
  have hν0' : ν₀ ≤ ν := (le_max_left _ _).trans ((le_max_left _ _).trans hν)
  have hν1' : ν₁ ≤ ν := (le_max_right _ _).trans ((le_max_left _ _).trans hν)
  have hν2' : ν₂ ≤ ν := (le_max_left _ _).trans ((le_max_right _ _).trans hν)
  have hνC : 2 * C + 2 ≤ ν := (le_max_right _ _).trans ((le_max_right _ _).trans hν)
  have hν1 : 1 ≤ ν := hν₀.trans hν0'
  have hν0 : 0 < ν := by linarith
  obtain ⟨W, W', δ, hδ, hrel, hap, hder, hapD⟩ := hWJ ν hν0'
  have hD : UnifJData ν C W W' := ⟨hap, hder, hapD⟩
  refine ⟨W, W', δ, hδ, hrel, hD, fun m hm => ?_⟩
  set w := ν ^ (1 / 3 : ℝ) with hwdef
  have hw : 1 ≤ w := one_le_rpow_third hν1
  have hw2pos : 0 < w ^ 2 := by positivity
  have hδ1 : 1 + δ ≠ 0 := by
    have h1 : C / ν ^ (2 * 3 - 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : ν ≤ ν ^ (2 * 3 - 1) := by
        calc ν = ν ^ 1 := (pow_one ν).symm
          _ ≤ ν ^ (2 * 3 - 1) := pow_le_pow_right₀ hν1 (by norm_num)
      norm_num at this ⊢
      linarith only [this, hνC, hC0]
    have := (abs_le.1 (hδ.trans h1)).1
    intro h; linarith
  set fac := √2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δ)
  have hfac : fac ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by positivity) (Real.rpow_pos_of_pos hν0 _).ne') hδ1
  -- `W′ = W_J′/fac`, continuous
  have hWeq : W = fun t => besselWJ ν t / fac := by
    funext t; rw [hrel t]; field_simp
  have hW'eq : ∀ ζ, W' ζ = besselWJd ν ζ / fac := by
    intro ζ
    have h1 : HasDerivAt W (besselWJd ν ζ / fac) ζ := by
      rw [hWeq]; exact (besselWJ_ode hν0 ζ).1.div_const fac
    exact (hD.hasDeriv ζ).unique h1
  have hW'c : Continuous W' := by
    rw [show W' = fun ζ => besselWJd ν ζ / fac from funext hW'eq]
    exact (continuous_iff_continuousAt.2 fun ζ => (besselWJ_ode hν0 ζ).2.continuousAt).div_const _
  obtain ⟨hoff, hwin, hWne⟩ := hzer ν hν1' W W' hD hW'c
  -- `U = 0` exactly where `J′_ν(νz) = 0`
  have hJU : ∀ ζ, besselJrD ν (ν * unifZOf ζ) = 0 ↔ W' ζ + unifChi ζ * W ζ = 0 := by
    intro ζ
    have h1 := besselWJd_add_chi hν0 ζ
    rw [show besselWJd ν ζ = fac * W' ζ by rw [hW'eq]; field_simp, hrel ζ] at h1
    have hpos : 0 < unifQ ζ ^ (1 / 2 : ℝ) * unifZOf ζ * ν :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos (unifQ_pos ζ) _) (unifZOf_pos ζ)) hν0
    have e : fac * (W' ζ + unifChi ζ * W ζ) =
        -(unifQ ζ ^ (1 / 2 : ℝ) * unifZOf ζ * ν * besselJrD ν (ν * unifZOf ζ)) := by
      rw [← h1]; ring
    constructor
    · intro h0; rw [h0, mul_zero, neg_zero] at e
      exact (mul_eq_zero.1 e).resolve_left hfac
    · intro h0; rw [h0, mul_zero] at e
      have := neg_eq_zero.1 e.symm
      exact (mul_eq_zero.1 this).resolve_left hpos.ne'
  -- `J_ν(νz) ≠ 0` where `W ≠ 0`
  have hJne : ∀ ζ, W ζ ≠ 0 → besselJr ν (ν * unifZOf ζ) ≠ 0 := by
    intro ζ hW h0
    have := hrel ζ
    rw [besselWJ_eq_mul, h0, mul_zero] at this
    exact (mul_eq_zero.1 this.symm).elim (fun h => hfac h) hW
  -- window points have `ζ < 0`
  have hwneg : ∀ j ζ, w ^ 2 * ζ ∈ Icc (winDL j) (winDR j) → ζ < 0 := by
    intro j ζ h
    have h1 := winD_le_phiX0 h
    have h2 := phiX0_spec.1
    by_contra hc; push Not at hc
    have : 0 ≤ w ^ 2 * ζ := mul_nonneg hw2pos.le hc
    linarith
  -- uniqueness in a window
  have huniq2 : ∀ j ζ₁ ζ₂, w ^ 2 * ζ₁ ∈ Icc (winDL j) (winDR j) →
      w ^ 2 * ζ₂ ∈ Icc (winDL j) (winDR j) → W' ζ₁ + unifChi ζ₁ * W ζ₁ = 0 →
      W' ζ₂ + unifChi ζ₂ * W ζ₂ = 0 → ζ₁ < ζ₂ → False := by
    intro j ζ₁ ζ₂ h1 h2 hU1 hU2 h12
    set ta := ν * unifZOf ζ₂
    set tb := ν * unifZOf ζ₁
    have htab : ta < tb := mul_lt_mul_of_pos_left (strictAnti_unifZOf h12) hν0
    have hta : ν < ta := by
      have := one_lt_unifZOf (hwneg j ζ₂ h2)
      simp only [ta]; nlinarith
    -- `J_ν ≠ 0` on `[ta, tb]`
    have hJ0 : ∀ s ∈ Icc ta tb, besselJr ν s ≠ 0 := by
      intro s hs
      have hs0 : 0 < s := by linarith [hs.1]
      set ζ := unifZeta (s / ν)
      have hzζ : unifZOf ζ = s / ν := unifZOf_unifZeta (div_pos hs0 hν0)
      have hsζ : s = ν * unifZOf ζ := by rw [hzζ]; field_simp
      have hζ1 : ζ₁ ≤ ζ := by
        by_contra hc; push Not at hc
        have := strictAnti_unifZOf hc
        have : tb < s := by simp only [tb]; rw [hsζ]; exact mul_lt_mul_of_pos_left this hν0
        linarith [hs.2]
      have hζ2 : ζ ≤ ζ₂ := by
        by_contra hc; push Not at hc
        have := strictAnti_unifZOf hc
        have : s < ta := by simp only [ta]; rw [hsζ]; exact mul_lt_mul_of_pos_left this hν0
        linarith [hs.1]
      have hmem : w ^ 2 * ζ ∈ Icc (winDL j) (winDR j) :=
        ⟨h1.1.trans (mul_le_mul_of_nonneg_left hζ1 hw2pos.le),
          (mul_le_mul_of_nonneg_left hζ2 hw2pos.le).trans h2.2⟩
      rw [hsζ]; exact hJne ζ (hWne j ζ hmem)
    have hJc : ContinuousOn (besselJr ν) (Icc ta tb) := fun s hs =>
      (hasDerivAt_besselJr (ν := ν) (by linarith [hs.1])).continuousAt.continuousWithinAt
    -- the sign `σ` of `J_ν` on `[ta, tb]`
    obtain ⟨σ, hσ, hσJ⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ s ∈ Icc ta tb, 0 < σ * besselJr ν s := by
      rcases lt_or_gt_of_ne (hJ0 ta ⟨le_rfl, htab.le⟩) with hneg | hpos
      · refine ⟨-1, Or.inr rfl, fun s hs => ?_⟩
        by_contra hc; push Not at hc
        have hs0 : 0 ≤ besselJr ν s := by linarith
        obtain ⟨r, hr, hJr⟩ := intermediate_value_Icc hs.1 (hJc.mono (Icc_subset_Icc le_rfl hs.2))
          (show (0 : ℝ) ∈ Icc (besselJr ν ta) (besselJr ν s) from ⟨hneg.le, hs0⟩)
        exact hJ0 r ⟨hr.1, hr.2.trans hs.2⟩ hJr
      · refine ⟨1, Or.inl rfl, fun s hs => ?_⟩
        by_contra hc; push Not at hc
        have hs0 : besselJr ν s ≤ 0 := by linarith
        obtain ⟨r, hr, hJr⟩ := intermediate_value_Icc' hs.1 (hJc.mono (Icc_subset_Icc le_rfl hs.2))
          (show (0 : ℝ) ∈ Icc (besselJr ν s) (besselJr ν ta) from ⟨hs0, hpos.le⟩)
        exact hJ0 r ⟨hr.1, hr.2.trans hs.2⟩ hJr
    refine false_of_two_zeros_of_deriv_pos (f := fun s => -σ * besselJrD ν s)
      (f' := fun s => -σ * -(besselJrD ν s / s + (1 - ν ^ 2 / s ^ 2) * besselJr ν s)) htab
      (fun s hs => (hasDerivAt_besselJrD (ν := ν) (by linarith [hs.1])).const_mul (-σ))
      (fun s hs h0 => ?_) ?_ ?_
    · have hs0 : 0 < s := by linarith [hs.1]
      have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
      have hJD : besselJrD ν s = 0 := by
        have := h0; simp only [neg_mul, neg_eq_zero, mul_eq_zero] at this
        exact this.resolve_left hσ0
      have h1 : 0 < 1 - ν ^ 2 / s ^ 2 := by
        rw [sub_pos, div_lt_one (by positivity)]
        exact pow_lt_pow_left₀ (by linarith [hs.1]) hν0.le (by norm_num)
      have := hσJ s hs
      simp only [hJD, zero_div, zero_add]
      nlinarith
    · show -σ * besselJrD ν (ν * unifZOf ζ₂) = 0; rw [(hJU ζ₂).2 hU2, mul_zero]
    · show -σ * besselJrD ν (ν * unifZOf ζ₁) = 0; rw [(hJU ζ₁).2 hU1, mul_zero]
  have huniq : ∀ j ζ₁ ζ₂, w ^ 2 * ζ₁ ∈ Icc (winDL j) (winDR j) →
      w ^ 2 * ζ₂ ∈ Icc (winDL j) (winDR j) → W' ζ₁ + unifChi ζ₁ * W ζ₁ = 0 →
      W' ζ₂ + unifChi ζ₂ * W ζ₂ = 0 → ζ₁ = ζ₂ := by
    intro j ζ₁ ζ₂ h1 h2 hU1 hU2
    rcases lt_trichotomy ζ₁ ζ₂ with h | h | h
    · exact (huniq2 j ζ₁ ζ₂ h1 h2 hU1 hU2 h).elim
    · exact h
    · exact (huniq2 j ζ₂ ζ₁ h2 h1 hU2 hU1 h).elim
  -- the windowed zeros
  choose ζs hζs using hwin
  set Z : ℕ → ℝ := fun n => ν * unifZOf (ζs n)
  have hZmono : StrictMono Z := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    have h1 : w ^ 2 * ζs (n + 1) < w ^ 2 * ζs n :=
      lt_of_le_of_lt (hζs (n + 1)).1.2 (lt_of_lt_of_le (winD_succ_lt n) (hζs n).1.1)
    have h2 : ζs (n + 1) < ζs n := lt_of_mul_lt_mul_left h1 hw2pos.le
    exact mul_lt_mul_of_pos_left (strictAnti_unifZOf h2) hν0
  obtain ⟨hJpos, hJmono, hJall, hj1⟩ := dlmf_10_21_i_Jd hν0
  set f : ℕ → ℝ := fun n => besselJdZero ν (n + 1)
  have hrange : range f = range Z := by
    ext y; constructor
    · rintro ⟨n, rfl⟩
      obtain ⟨hjp, hj0⟩ := hJpos (n + 1) (by omega)
      have hjν : ν < f n := lt_of_lt_of_le hj1 (hJmono.monotone (Nat.zero_le n))
      set ζ := unifZeta (f n / ν)
      have hzζ : unifZOf ζ = f n / ν := unifZOf_unifZeta (div_pos hjp hν0)
      have hjz : f n = ν * unifZOf ζ := by rw [hzζ]; field_simp
      have hζ0 : ζ < 0 := by
        by_contra hc; push Not at hc
        have := unifZOf_le_one_of_nonneg hc
        rw [hzζ, div_le_one hν0] at this; linarith
      have hU : W' ζ + unifChi ζ * W ζ = 0 := by
        refine (hJU ζ).1 ?_
        rw [← hjz]
        have := hj0
        rw [deriv_besselJ_ofReal_eq hjp] at this
        exact_mod_cast this
      have hwin' : ∃ k : ℕ, |airyPhi (w ^ 2 * ζ) - k * π| ≤ windowPhi := by
        by_contra hc
        push Not at hc
        exact hoff ζ hζ0.le hc hU
      obtain ⟨k, hkϕ⟩ := hwin'
      have hx0 : w ^ 2 * ζ ≤ 0 := by nlinarith
      have hmem := (mem_winD_iff k hx0).2 hkϕ
      have := huniq k ζ (ζs k) hmem (hζs k).1 hU (hζs k).2
      exact ⟨k, by simp only [Z]; rw [← this, ← hjz]⟩
    · rintro ⟨n, rfl⟩
      have hZp : 0 < Z n := mul_pos hν0 (unifZOf_pos _)
      have hZ0 : deriv (besselJ ν) ((Z n : ℝ) : ℂ) = 0 := by
        rw [deriv_besselJ_ofReal_eq hZp, (hJU (ζs n)).2 (hζs n).2]; simp
      obtain ⟨m', hm', hm'e⟩ := hJall (Z n) hZp hZ0
      obtain ⟨p, rfl⟩ : ∃ p, m' = p + 1 := ⟨m' - 1, by omega⟩
      exact ⟨p, hm'e.symm⟩
  have hfZ := strictMono_eq_of_range_eq hJmono hZmono hrange
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  obtain ⟨h1, h2, h3⟩ := hloc ν hν2' W W' hD p (ζs p) (hζs p).1 (hζs p).2
  exact ⟨ζs p, congrFun hfZ p, h1, h2, h3⟩

/-! ### DLMF 10.21.43 and 10.21.44 -/

theorem besselJdZero_gt {ν : ℝ} (hν : 0 < ν) {m : ℕ} (hm : 1 ≤ m) : ν < besselJdZero ν m := by
  obtain ⟨-, hmono, -, h1⟩ := dlmf_10_21_i_Jd hν
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  exact lt_of_lt_of_le h1 (hmono.monotone (Nat.zero_le p))

/-- **DLMF 10.21.43**: `j′_{ν,m} = νz(ζ) + z(ζ)h(ζ)²C₀(ζ)/(2ζν) + O(ν⁻¹)`, `ζ = ν^{−2/3}a′_m`,
uniformly for `m = 1, 2, …`. -/
theorem dlmf_10_21_43 : ∃ C ν₀ : ℝ, ∀ ν ≥ ν₀, ∀ m : ℕ, 1 ≤ m →
    |besselJdZero ν m - (ν * unifZOf (ν ^ (-(2 / 3) : ℝ) * airyZeroAD m) +
        unifZOf (ν ^ (-(2 / 3) : ℝ) * airyZeroAD m) *
          unifH (ν ^ (-(2 / 3) : ℝ) * airyZeroAD m) ^ 2 *
          unifCc 0 (ν ^ (-(2 / 3) : ℝ) * airyZeroAD m) /
            (2 * (ν ^ (-(2 / 3) : ℝ) * airyZeroAD m) * ν))| ≤ C / ν := by
  obtain ⟨C, ν₃, K, -, hν₃, hK, hdata⟩ := unif_Jd_zeros_data
  obtain ⟨Cz, hCz, hzt⟩ := unifZOf_taylor
  obtain ⟨Czq, hCzq, hzq⟩ := zq_bound
  refine ⟨Cz * K ^ 2 + Czq * K, ν₃, fun ν hν m hm => ?_⟩
  have hν1 : 1 ≤ ν := hν₃.trans hν
  have hν0 : 0 < ν := by linarith
  obtain ⟨W, W', δ, -, -, -, hz⟩ := hdata ν hν
  obtain ⟨ζs, hj, hfine, -, hcrude⟩ := hz m hm
  set w := ν ^ (1 / 3 : ℝ) with hwdef
  have hw : 1 ≤ w := one_le_rpow_third hν1
  have hw0 : 0 < w := by linarith
  have hw3 : w ^ 3 = ν := rpow_third_pow_three hν0.le
  set a := airyZeroAD m
  have ha : a < 0 := (airyZeroAD_spec hm).1
  set ζm := a / w ^ 2 with hζm
  have hζme : ν ^ (-(2 / 3) : ℝ) * a = ζm := by
    rw [rpow_neg_two_thirds_eq hν0]; simp only [ζm]; ring
  rw [hζme]
  have hζm0 : ζm < 0 := div_neg_of_neg_of_pos ha (by positivity)
  set sk := √(1 - ζm)
  have hsk : 1 ≤ sk := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 - ζm by linarith); rwa [Real.sqrt_one] at this
  have hj1 := besselJdZero_gt hν0 hm
  have hζs0 : ζs < 0 := by
    by_contra hc; push Not at hc
    have := unifZOf_le_one_of_nonneg hc
    rw [hj] at hj1; nlinarith
  set B := unifCc 0 ζm
  set Δ := ζs - ζm
  have hw6 : w ^ 6 = ν ^ 2 := by rw [← hw3]; ring
  have ha0 : a ≠ 0 := ha.ne
  have hε : |Δ + B / (ζm * w ^ 6)| ≤ K / (w ^ 6 * sk) := by
    have e1 : w ^ 2 * ζs - (a - B / (a * w ^ 2)) = w ^ 2 * (Δ + B / (ζm * w ^ 6)) := by
      simp only [Δ, ζm]; field_simp; ring
    rw [e1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < w ^ 2)] at hfine
    rw [le_div_iff₀ (by positivity)]
    calc |Δ + B / (ζm * w ^ 6)| * (w ^ 6 * sk) =
        w ^ 2 * |Δ + B / (ζm * w ^ 6)| * (w ^ 4 * sk) := by ring
      _ ≤ K := hfine
  have hΔ : |Δ| ≤ K / w ^ 4 := by
    have e : w ^ 2 * ζs - a = w ^ 2 * Δ := by simp only [Δ, ζm]; field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < w ^ 2)] at hcrude
    rw [le_div_iff₀ (by positivity)]
    have : w ^ 2 * |Δ| * w ^ 2 ≤ K / w ^ 2 * w ^ 2 :=
      mul_le_mul_of_nonneg_right hcrude (by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at this
    calc |Δ| * w ^ 4 = w ^ 2 * |Δ| * w ^ 2 := by ring
      _ ≤ K := this
  -- Taylor for `z`
  have hT := hzt ζm ζs hζm0.le hζs0.le
  have hzqm := hzq ζm hζm0.le
  rw [hj, unifH_sq hζm0.ne]
  set z := unifZOf ζm
  set q := unifQ ζm
  have e : ν * unifZOf ζs - (ν * z + z * (2 * q) * B / (2 * ζm * ν)) =
      ν * (unifZOf ζs - z + z * q * (ζs - ζm)) - ν * (z * q) * (Δ + B / (ζm * w ^ 6)) := by
    simp only [Δ]; rw [hw6]; field_simp; ring
  rw [e]
  have h1 : |ν * (unifZOf ζs - z + z * q * (ζs - ζm))| ≤ Cz * K ^ 2 / ν := by
    rw [abs_mul, abs_of_pos hν0]
    have hΔ2 : (ζs - ζm) ^ 2 ≤ (K / w ^ 4) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hΔ 2
    calc ν * |unifZOf ζs - z + z * q * (ζs - ζm)| ≤ ν * (Cz * (K / w ^ 4) ^ 2) :=
          mul_le_mul_of_nonneg_left (hT.trans (mul_le_mul_of_nonneg_left hΔ2 hCz)) hν0.le
      _ = Cz * K ^ 2 / ν / w ^ 2 := by
          rw [← hw3]; field_simp
      _ ≤ Cz * K ^ 2 / ν := div_le_self (by positivity) (one_le_pow₀ hw)
  have h2 : |ν * (z * q) * (Δ + B / (ζm * w ^ 6))| ≤ Czq * K / ν := by
    have hzq0 : 0 ≤ z * q := (mul_pos (unifZOf_pos _) (unifQ_pos _)).le
    rw [abs_mul, abs_mul, abs_of_pos hν0, abs_of_nonneg hzq0]
    calc ν * (z * q) * |Δ + B / (ζm * w ^ 6)| ≤ ν * (Czq * sk) * (K / (w ^ 6 * sk)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hzqm hν0.le) hε (abs_nonneg _) (by positivity)
      _ = Czq * K / ν := by rw [hw6]; field_simp
  calc _ ≤ _ := abs_sub _ _
    _ ≤ Cz * K ^ 2 / ν + Czq * K / ν := add_le_add h1 h2
    _ = _ := by ring

/-- `log q` is Lipschitz (`(log q)′ = 2χ`). -/
theorem log_unifQ_lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : ℝ,
    |Real.log (unifQ b) - Real.log (unifQ a)| ≤ L * |b - a| := by
  obtain ⟨Kχ, hKχ⟩ := unifChi_bound
  have hK0 : 0 ≤ Kχ := (abs_nonneg _).trans (hKχ 0)
  refine ⟨2 * Kχ, by positivity, fun a b => ?_⟩
  have hd : ∀ t, HasDerivAt (fun t => Real.log (unifQ t)) (2 * unifChi t) t := by
    intro t
    have hq := unifQ_pos t
    have h1 := ((contDiff_unifQ.differentiable (by simp) t).hasDerivAt).log hq.ne'
    refine h1.congr_deriv ?_
    rw [unifChi]; field_simp
  have := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => Real.log (unifQ t)) (C := 2 * Kχ) (fun t _ => (hd t).hasDerivWithinAt)
    (fun t _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (hKχ t) (by norm_num))
    left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs] using this

set_option maxHeartbeats 4000000 in
/-- **DLMF 10.21.44**: `J_ν(j′_{ν,m}) = h(ζ)Ai(a′_m)/ν^{1/3} (1 + O(ν^{−4/3}))`,
`ζ = ν^{−2/3}a′_m`, uniformly for `m = 1, 2, …`. -/
theorem dlmf_10_21_44 : ∃ C ν₀ : ℝ, ∀ ν ≥ ν₀, ∀ m : ℕ, 1 ≤ m →
    ‖besselJ ν (besselJdZero ν m) -
        ((unifH (ν ^ (-(2 / 3) : ℝ) * airyZeroAD m) * Airy.Ai (airyZeroAD m) /
          ν ^ (1 / 3 : ℝ) : ℝ) : ℂ)‖ ≤
      C / ν ^ (4 / 3 : ℝ) * |unifH (ν ^ (-(2 / 3) : ℝ) * airyZeroAD m) *
        Airy.Ai (airyZeroAD m) / ν ^ (1 / 3 : ℝ)| := by
  obtain ⟨C, ν₃, K, hC0, hν₃, hK, hdata⟩ := unif_Jd_zeros_data
  obtain ⟨L, hL0, hL⟩ := log_unifQ_lip
  set Q := C + π * K + L * K
  have hQ : 0 ≤ Q := by positivity
  refine ⟨4 * Q, max ν₃ (Q + 1), fun ν hν m hm => ?_⟩
  have hν3 : ν₃ ≤ ν := (le_max_left _ _).trans hν
  have hνQ : Q + 1 ≤ ν := (le_max_right _ _).trans hν
  have hν1 : 1 ≤ ν := hν₃.trans hν3
  have hν0 : 0 < ν := by linarith
  obtain ⟨W, W', δ, hδ, hrel, -, hz⟩ := hdata ν hν3
  obtain ⟨ζs, hj, -, hval, hcrude⟩ := hz m hm
  set w := ν ^ (1 / 3 : ℝ) with hwdef
  have hw : 1 ≤ w := one_le_rpow_third hν1
  have hw0 : 0 < w := by linarith
  have hw3 : w ^ 3 = ν := rpow_third_pow_three hν0.le
  have hw4 : ν ≤ w ^ 4 := by
    rw [← hw3]; nlinarith [pow_pos hw0 3]
  have hν43 : ν ^ (4 / 3 : ℝ) = w ^ 4 := rpow_four_thirds_eq hν0.le
  rw [hν43]
  set a := airyZeroAD m
  have ha : a < 0 := (airyZeroAD_spec hm).1
  set ζm := a / w ^ 2 with hζm
  have hζme : ν ^ (-(2 / 3) : ℝ) * a = ζm := by
    rw [rpow_neg_two_thirds_eq hν0]; simp only [ζm]; ring
  rw [hζme]
  have hζm0 : ζm < 0 := div_neg_of_neg_of_pos ha (by positivity)
  set A := Airy.Ai a
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  have hAN : |A| * airyN a = 1 / π := airyAi_mul_airyN_zeroD p
  have hA0 : A ≠ 0 := by
    intro h; rw [h, abs_zero, zero_mul] at hAN; exact absurd hAN (by positivity)
  -- `J_ν(j′) = q*^{1/2}·√2(1 + δ)W(ζ*)/w`
  have hj1 := besselJdZero_gt hν0 hm
  have hjpos : 0 < besselJdZero ν (p + 1) := by linarith
  rw [besselJ_ofReal_eq hjpos, hj]
  set qs := unifQ ζs
  set qm := unifQ ζm
  have hqs := unifQ_pos ζs
  have hqm := unifQ_pos ζm
  have hJ : besselJr ν (ν * unifZOf ζs) = qs ^ (1 / 2 : ℝ) * (√2 * (1 + δ) * W ζs / w) := by
    have h1 := hrel ζs
    rw [besselWJ_eq_mul] at h1
    have hν13 : ν ^ (-(1 / 3 : ℝ)) = 1 / w := by rw [Real.rpow_neg hν0.le, ← hwdef, one_div]
    rw [hν13] at h1
    have e : qs ^ (1 / 2 : ℝ) * qs ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hqs]; norm_num
    calc besselJr ν (ν * unifZOf ζs) =
        qs ^ (1 / 2 : ℝ) * (qs ^ (-(1 / 2 : ℝ)) * besselJr ν (ν * unifZOf ζs)) := by
          rw [← mul_assoc, e, one_mul]
      _ = qs ^ (1 / 2 : ℝ) * (√2 * (1 / w) * (1 + δ) * W ζs) := by rw [h1]
      _ = _ := by ring
  rw [hJ, unifH_eq hζm0.ne]
  set P := √2 * qm ^ (1 / 2 : ℝ) * A / w
  have hqmh : 0 < qm ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hqm _
  have hqsh : 0 < qs ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hqs _
  set e1 := W ζs / A - 1
  set e2 := qs ^ (1 / 2 : ℝ) / qm ^ (1 / 2 : ℝ) - 1
  have hdec : qs ^ (1 / 2 : ℝ) * (√2 * (1 + δ) * W ζs / w) = P * ((1 + δ) * (1 + e1) * (1 + e2)) := by
    simp only [P, e1, e2]; field_simp; ring
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hdec,
    show P * ((1 + δ) * (1 + e1) * (1 + e2)) - P = P * ((1 + δ) * (1 + e1) * (1 + e2) - 1) by ring,
    abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  -- the three relative errors
  have hδ' : |δ| ≤ C / w ^ 4 := by
    refine hδ.trans (div_le_div_of_nonneg_left hC0 (by positivity) ?_)
    calc w ^ 4 ≤ w ^ 15 := pow_le_pow_right₀ hw (by norm_num)
      _ = ν ^ (2 * 3 - 1) := by rw [← hw3]; ring
  have he1 : |e1| ≤ π * K / w ^ 4 := by
    have e : e1 = (W ζs - A) / A := by simp only [e1]; field_simp
    rw [e, abs_div]
    have hA : |A| = 1 / (π * airyN a) := by
      rw [eq_div_iff (by have := airyN_pos a; positivity)]
      calc |A| * (π * airyN a) = π * (|A| * airyN a) := by ring
        _ = 1 := by rw [hAN]; field_simp
    rw [hA, div_div_eq_mul_div, div_one]
    calc |W ζs - A| * (π * airyN a) = π * (|W ζs - A| * airyN a) := by ring
      _ ≤ π * (K / w ^ 4) := mul_le_mul_of_nonneg_left hval Real.pi_pos.le
      _ = π * K / w ^ 4 := by ring
  have hΔ : |ζs - ζm| ≤ K / w ^ 4 := by
    have e : w ^ 2 * ζs - a = w ^ 2 * (ζs - ζm) := by simp only [ζm]; field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < w ^ 2)] at hcrude
    rw [le_div_iff₀ (by positivity)]
    have : w ^ 2 * |ζs - ζm| * w ^ 2 ≤ K / w ^ 2 * w ^ 2 :=
      mul_le_mul_of_nonneg_right hcrude (by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at this
    calc |ζs - ζm| * w ^ 4 = w ^ 2 * |ζs - ζm| * w ^ 2 := by ring
      _ ≤ K := this
  have hQw : ∀ t, 0 ≤ t → t ≤ Q → t / w ^ 4 ≤ 1 := fun t ht htQ =>
    (div_le_one (by positivity)).2 (by linarith)
  have hn1 := mul_nonneg hL0 hK
  have hn2 := mul_nonneg Real.pi_pos.le hK
  have he2 : |e2| ≤ L * K / w ^ 4 := by
    set u := Real.log qs * (1 / 2) - Real.log qm * (1 / 2)
    have hu : |u| ≤ L * K / w ^ 4 / 2 := by
      have e : u = (Real.log qs - Real.log qm) / 2 := by simp only [u]; ring
      rw [e, abs_div, abs_two]
      have := (hL ζm ζs).trans (mul_le_mul_of_nonneg_left hΔ hL0)
      have e' : L * K / w ^ 4 / 2 = L * (K / w ^ 4) / 2 := by ring
      rw [e']; linarith
    have hu1 : |u| ≤ 1 := by
      refine hu.trans ?_
      have := hQw (L * K) hn1 (by simp only [Q]; linarith)
      linarith
    have e : e2 = Real.exp u - 1 := by
      simp only [e2, u]
      rw [Real.rpow_def_of_pos hqs, Real.rpow_def_of_pos hqm, ← Real.exp_sub]
    rw [e]
    calc |Real.exp u - 1| ≤ 2 * |u| := Real.abs_exp_sub_one_le hu1
      _ ≤ 2 * (L * K / w ^ 4 / 2) := by linarith
      _ = L * K / w ^ 4 := by ring
  have h2 : |e1| ≤ 1 := he1.trans (hQw _ hn2 (by simp only [Q]; linarith))
  have h3 : |e2| ≤ 1 := he2.trans (hQw _ hn1 (by simp only [Q]; linarith))
  calc |(1 + δ) * (1 + e1) * (1 + e2) - 1| ≤ 4 * (|δ| + |e1| + |e2|) :=
        abs_prod_sub_one_le δ h2 h3
    _ ≤ 4 * (C / w ^ 4 + π * K / w ^ 4 + L * K / w ^ 4) := by gcongr
    _ = 4 * Q / w ^ 4 := by simp only [Q]; ring

end Azurite.DLMF
