/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section3

@[expose] public section

/-!
# Continuous phases of plane curves on `(0, ∞)`

The modulus–phase decomposition of DLMF §10.18 for a general nonvanishing `C¹` curve
`h : (0, ∞) → ℂ` (`polar_lift`). Its angular speed is `ω = ℑ(h̄ h′)/|h|²`. Suppose `ω` has one
sign near `0` and `h/|h| → e^{ia}` as `x → 0+`. Then `ω` is integrable at `0`, and
`h(x) = |h(x)| e^{i(a + ∫₀ˣ ω)}`. Integrability holds because the phase cannot wind while
`h/|h|` converges (`exists_bound_of_tendsto_cexp`).
-/

open Complex Filter Topology Set MeasureTheory ComplexConjugate
open scoped Real

namespace Azurite.DLMF

/-- Every interval of length `2π` contains a point `s` with `e^{is} = −ℓ` (`|ℓ| = 1`). -/
theorem exists_cexp_eq_neg_in {ℓ : ℂ} (hℓ : ‖ℓ‖ = 1) {u v : ℝ} (huv : u + 2 * π ≤ v) :
    ∃ s ∈ Icc u v, cexp (s * I) = -ℓ := by
  set a := arg ℓ + π
  have ha : cexp (a * I) = -ℓ := by
    have h := Complex.norm_mul_exp_arg_mul_I ℓ
    rw [hℓ, ofReal_one, one_mul] at h
    simp only [a]; push_cast
    rw [add_mul, Complex.exp_add, h, Complex.exp_pi_mul_I]; ring
  set k := ⌈(u - a) / (2 * π)⌉
  have h2π : 0 < 2 * π := by positivity
  have hk1 : (u - a) / (2 * π) ≤ k := Int.le_ceil _
  have hk2 : (k : ℝ) < (u - a) / (2 * π) + 1 := Int.ceil_lt_add_one _
  refine ⟨a + k * (2 * π), ⟨?_, ?_⟩, ?_⟩
  · rw [div_le_iff₀ h2π] at hk1; linarith
  · rw [← sub_lt_iff_lt_add, lt_div_iff₀ h2π] at hk2; nlinarith
  · push_cast
    rw [add_mul, Complex.exp_add, ha, show (k : ℂ) * (2 * π) * I = k * (2 * π * I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- If `e^{iΦ(x)}` converges as `x → 0+` and `Φ` is continuous, then `Φ` is bounded near `0`. -/
theorem exists_bound_of_tendsto_cexp {Φ : ℝ → ℝ} (hΦ : ContinuousOn Φ (Ioi 0)) {ℓ : ℂ}
    (hℓ : ‖ℓ‖ = 1) (h : Tendsto (fun x => cexp (Φ x * I)) (𝓝[>] 0) (𝓝 ℓ)) :
    ∃ η > 0, ∃ B, ∀ x ∈ Ioo 0 η, |Φ x| ≤ B := by
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), ‖cexp (Φ x * I) - ℓ‖ < 1 := by
    have := (h.sub_const ℓ).norm
    rw [sub_self, norm_zero] at this
    exact this.eventually (gt_mem_nhds one_pos)
  obtain ⟨η, hη, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp hev
  have hη0 : (0 : ℝ) < η := hη
  set t₀ := Φ (η / 2)
  have himg : IsPreconnected (Φ '' Ioo 0 η) :=
    isPreconnected_Ioo.image Φ (hΦ.mono fun x hx => hx.1)
  have ht₀ : t₀ ∈ Φ '' Ioo 0 η := ⟨η / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hbad : ∀ s ∈ Φ '' Ioo 0 η, cexp (s * I) ≠ -ℓ := by
    rintro s ⟨y, hy, rfl⟩ he
    have := hsub hy
    simp only [mem_ofPred_eq] at this
    rw [he, show -ℓ - ℓ = -(2 * ℓ) by ring, norm_neg, norm_mul, hℓ] at this
    norm_num at this
  refine ⟨η, hη0, |t₀| + 2 * π, fun x hx => ?_⟩
  have hx' : Φ x ∈ Φ '' Ioo 0 η := ⟨x, hx, rfl⟩
  have hup : Φ x ≤ t₀ + 2 * π := by
    by_contra hc; push Not at hc
    obtain ⟨s, hs, he⟩ := exists_cexp_eq_neg_in hℓ (u := t₀) (v := Φ x) hc.le
    exact hbad s (himg.Icc_subset ht₀ hx' hs) he
  have hlo : t₀ - 2 * π ≤ Φ x := by
    by_contra hc; push Not at hc
    obtain ⟨s, hs, he⟩ := exists_cexp_eq_neg_in hℓ (u := Φ x) (v := t₀) (by linarith)
    exact hbad s (himg.Icc_subset hx' ht₀ hs) he
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (le_refl |t₀|), neg_abs_le t₀, le_abs_self t₀]

theorem hasDerivAt_norm_of_ne {h : ℝ → ℂ} {h' : ℂ} {x : ℝ} (hd : HasDerivAt h h' x)
    (hne : h x ≠ 0) :
    HasDerivAt (fun y => ‖h y‖) ((conj (h x) * h').re / ‖h x‖) x := by
  have h2 := hd.norm_sq
  have hn : ‖h x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have h3 := h2.sqrt hn
  have e1 : (fun y => √(‖h y‖ ^ 2)) = fun y => ‖h y‖ := funext fun y => Real.sqrt_sq (norm_nonneg _)
  rw [e1, Real.sqrt_sq (norm_nonneg _), Complex.inner, mul_comm h'] at h3
  convert h3 using 1
  field_simp

/-- **Polar lift.** For a nonvanishing `C¹` curve `h` on `(0, ∞)` with angular speed
`ω = ℑ(h̄h′)/|h|²` of one sign near `0` and `h/|h| → e^{ia}` as `x → 0+`, `ω` is integrable
at `0` and `h(x) = |h(x)| e^{i(a + ∫₀ˣ ω)}`. -/
theorem polar_lift {h h' : ℝ → ℂ} {ω : ℝ → ℝ} {a : ℝ}
    (hd : ∀ x, 0 < x → HasDerivAt h (h' x) x) (hne : ∀ x, 0 < x → h x ≠ 0)
    (hω : ∀ x, 0 < x → ω x = (conj (h x) * h' x).im / ‖h x‖ ^ 2)
    (hωc : ContinuousOn ω (Ioi 0))
    (hsign : ∃ η > 0, (∀ x ∈ Ioo 0 η, 0 ≤ ω x) ∨ (∀ x ∈ Ioo 0 η, ω x ≤ 0))
    (hlim : Tendsto (fun x => h x / ‖h x‖) (𝓝[>] 0) (𝓝 (cexp (a * I)))) :
    (∀ x, 0 < x → IntegrableOn ω (Ioc 0 x)) ∧
      ∀ x, 0 < x → h x = ‖h x‖ * cexp ((a + ∫ t in Ioc 0 x, ω t) * I) := by
  -- the phase relative to `x = 1`
  set Φ : ℝ → ℝ := fun x => ∫ t in (1 : ℝ)..x, ω t
  have hii : ∀ u v, 0 < u → 0 < v → IntervalIntegrable ω volume u v := fun u v hu hv =>
    (hωc.mono fun t (ht : t ∈ uIcc u v) => lt_of_lt_of_le (lt_inf_iff.mpr ⟨hu, hv⟩) ht.1).intervalIntegrable
  have hΦd : ∀ x, 0 < x → HasDerivAt Φ (ω x) x := fun x hx =>
    intervalIntegral.integral_hasDerivAt_right (hii 1 x one_pos hx)
      (hωc.stronglyMeasurableAtFilter isOpen_Ioi x hx)
      (hωc.continuousAt (isOpen_Ioi.mem_nhds hx))
  -- `k = (h/|h|) e^{−iΦ}` is constant
  set g : ℝ → ℂ := fun x => h x / (‖h x‖ : ℂ)
  set k : ℝ → ℂ := fun x => g x * cexp (-(Φ x : ℂ) * I)
  have hk : ∀ x, 0 < x → HasDerivAt k 0 x := by
    intro x hx
    have hr := (hasDerivAt_norm_of_ne (hd x hx) (hne x hx)).ofReal_comp
    have hrx : ((‖h x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (hne x hx)
    have hg := (hd x hx).div hr hrx
    have hE := (((hΦd x hx).ofReal_comp.neg).mul_const I).cexp
    have := hg.mul hE
    set r : ℂ := ((‖h x‖ : ℝ) : ℂ)
    set E := cexp (-(Φ x : ℂ) * I)
    set c := conj (h x) * h' x
    have hnorm : r ^ 2 = h x * conj (h x) := by
      simp only [r]; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    have hre : ((c.re : ℝ) : ℂ) + c.im * I = c := Complex.re_add_im c
    have hc : c = conj (h x) * h' x := rfl
    have hωx : ((ω x : ℝ) : ℂ) = (c.im : ℂ) / r ^ 2 := by
      rw [hω x hx]; push_cast; rfl
    have hcre : (((c.re / ‖h x‖ : ℝ)) : ℂ) = (c.re : ℂ) / r := by push_cast; rfl
    have key : (h' x * r - h x * (((c.re / ‖h x‖ : ℝ)) : ℂ)) / r ^ 2 * E +
        h x / r * (E * (-((ω x : ℝ) : ℂ) * I)) = 0 := by
      rw [hωx, hcre]
      field_simp
      linear_combination E * (h' x * hnorm - h x * hre - h x * hc)
    convert this using 1
    exact key.symm
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  set K := k 1
  have hkc : ∀ x, 0 < x → k x = K := fun x hx =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun y hy => (hk y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hk y hy).deriv) hx (show (1 : ℝ) ∈ Ioi 0 from one_pos)
  have hEn : ∀ t : ℝ, ‖cexp ((t : ℂ) * I)‖ = 1 := fun t => Complex.norm_exp_ofReal_mul_I t
  have hg1 : ∀ x, 0 < x → ‖g x‖ = 1 := fun x hx => by
    simp only [g]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (hne x hx))]
  have hK1 : ‖K‖ = 1 := by
    simp only [K, k]
    rw [norm_mul, hg1 1 one_pos, show -((Φ 1 : ℝ) : ℂ) * I = ((-Φ 1 : ℝ) : ℂ) * I by push_cast; ring,
      hEn, one_mul]
  have hK0 : K ≠ 0 := by intro h0; rw [h0, norm_zero] at hK1; norm_num at hK1
  have hgK : ∀ x, 0 < x → g x = K * cexp ((Φ x : ℂ) * I) := fun x hx => by
    rw [← hkc x hx]; simp only [k]
    rw [mul_assoc, ← Complex.exp_add, show -((Φ x : ℝ) : ℂ) * I + (Φ x : ℂ) * I = 0 by ring,
      Complex.exp_zero, mul_one]
  clear_value K
  have hlimΦ : Tendsto (fun x => cexp ((Φ x : ℂ) * I)) (𝓝[>] 0) (𝓝 (cexp (a * I) / K)) :=
    (hlim.div_const K).congr' (hpos.mono fun x hx => by
      simp only; rw [hgK x hx, mul_div_cancel_left₀ _ hK0])
  have hℓ : ‖cexp (a * I) / K‖ = 1 := by
    rw [norm_div, hEn, hK1, div_one]
  have hΦc : ContinuousOn Φ (Ioi 0) := fun x hx => (hΦd x hx).continuousAt.continuousWithinAt
  obtain ⟨η₁, hη₁, B, hB⟩ := exists_bound_of_tendsto_cexp hΦc hℓ hlimΦ
  obtain ⟨η, hη, hs⟩ := hsign
  set cc := min η η₁ / 2
  have hcc : 0 < cc := by positivity
  have hccη : cc < η := by have := min_le_left η η₁; simp only [cc]; linarith
  have hccη₁ : cc < η₁ := by have := min_le_right η η₁; simp only [cc]; linarith
  -- integrability at `0`
  have hdiff : ∀ u, 0 < u → u < cc → ∫ t in Ioc u cc, ω t = Φ cc - Φ u := fun u hu huc => by
    rw [← intervalIntegral.integral_of_le huc.le,
      intervalIntegral.integral_interval_sub_left (hii 1 cc one_pos hcc) (hii 1 u one_pos hu)]
  have hIoc : IntegrableOn ω (Ioc 0 cc) := by
    set an : ℕ → ℝ := fun n => cc / ((n : ℝ) + 2)
    have han : ∀ n, 0 < an n ∧ an n < cc := fun n => by
      have : (1 : ℝ) < (n : ℝ) + 2 := by have := n.cast_nonneg (α := ℝ); linarith
      exact ⟨by positivity, div_lt_self hcc this⟩
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded (I := 2 * B) (l := atTop)
      (a := an) (b := fun _ => cc) (fun n => (hii (an n) cc (han n).1 hcc).1) ?_
      tendsto_const_nhds (Eventually.of_forall fun n => ?_)
    · exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    · obtain ⟨h0, h1⟩ := han n
      have hsub : ∀ t ∈ Ioc (an n) cc, t ∈ Ioo 0 η := fun t ht =>
        ⟨h0.trans ht.1, lt_of_le_of_lt ht.2 hccη⟩
      have hb1 := hB (an n) ⟨h0, h1.trans hccη₁⟩
      have hb2 := hB cc ⟨hcc, hccη₁⟩
      rcases hs with hs | hs
      · rw [setIntegral_congr_fun measurableSet_Ioc (fun t ht =>
          Real.norm_of_nonneg (hs t (hsub t ht))), hdiff _ h0 h1]
        linarith [(abs_le.mp hb1).1, (abs_le.mp hb2).2]
      · rw [setIntegral_congr_fun measurableSet_Ioc (fun t ht =>
          Real.norm_of_nonpos (hs t (hsub t ht))), integral_neg, hdiff _ h0 h1]
        linarith [(abs_le.mp hb1).2, (abs_le.mp hb2).1]
  have hInt : ∀ x, 0 < x → IntegrableOn ω (Ioc 0 x) := fun x hx => by
    have : IntegrableOn ω (Ioc 0 (max cc x)) := by
      rw [← Ioc_union_Ioc_eq_Ioc hcc.le (le_max_left cc x)]
      exact hIoc.union (hii cc (max cc x) hcc (lt_max_of_lt_left hcc)).1
    exact this.mono_set (Ioc_subset_Ioc_right (le_max_right _ _))
  refine ⟨hInt, ?_⟩
  -- the phase from `0`
  set F : ℝ → ℝ := fun x => ∫ t in Ioc 0 x, ω t
  have hii01 : IntervalIntegrable ω volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (hInt 1 one_pos)
  have hFi : ∀ x, 0 < x → F x = ∫ t in (0 : ℝ)..x, ω t := fun x hx =>
    (intervalIntegral.integral_of_le hx.le).symm
  have hF : ∀ x, 0 < x → F x = F 1 + Φ x := fun x hx => by
    rw [hFi x hx, hFi 1 one_pos, intervalIntegral.integral_add_adjacent_intervals hii01
      (hii 1 x one_pos hx)]
  have hF0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hc := intervalIntegral.continuousOn_primitive_interval' hii01
      (show (0 : ℝ) ∈ uIcc 0 1 from left_mem_uIcc) 0 left_mem_uIcc
    have hct := hc.tendsto
    simp only [intervalIntegral.integral_same] at hct
    have hmem : uIcc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := by
      rw [uIcc_of_le zero_le_one]
      exact mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨1, one_pos, Ioo_subset_Icc_self⟩
    exact (hct.mono_left (nhdsWithin_le_of_mem hmem)).congr'
      (hpos.mono fun x hx => (hFi x hx).symm)
  -- the constant
  have hT : Tendsto (fun x => K * cexp ((((F x - F 1) : ℝ) : ℂ) * I)) (𝓝[>] 0)
      (𝓝 (K * cexp ((((0 - F 1) : ℝ) : ℂ) * I))) :=
    tendsto_const_nhds.mul ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).mul
        continuous_const)).continuousAt.tendsto.comp hF0)
  have hT' : Tendsto g (𝓝[>] 0) (𝓝 (K * cexp ((((0 - F 1) : ℝ) : ℂ) * I))) :=
    hT.congr' (hpos.mono fun x hx => by
      rw [hgK x hx, show F x - F 1 = Φ x by rw [hF x hx]; ring])
  have hKa : K * cexp ((((0 - F 1) : ℝ) : ℂ) * I) = cexp (a * I) := tendsto_nhds_unique hT' hlim
  intro x hx
  have hgx : g x = cexp ((a + F x) * I) := by
    rw [hgK x hx, show Φ x = F x - F 1 by rw [hF x hx]; ring]
    calc K * cexp ((((F x - F 1) : ℝ) : ℂ) * I)
        = (K * cexp ((((0 - F 1) : ℝ) : ℂ) * I)) * cexp ((F x : ℂ) * I) := by
          rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      _ = _ := by rw [hKa, ← Complex.exp_add]; congr 1; ring
  have hh : h x = (‖h x‖ : ℂ) * g x := by
    simp only [g]; rw [mul_div_cancel₀]
    exact_mod_cast norm_ne_zero_iff.mpr (hne x hx)
  calc h x = (‖h x‖ : ℂ) * g x := hh
    _ = _ := by rw [hgx]

end Azurite.DLMF
