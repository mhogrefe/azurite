/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section14
public import Azurite.Texts.DLMF.Chapter10.Section68Branch

@[expose] public section

/-!
# DLMF §10.70: Zeros of the Kelvin functions

* `kelvin_revert`: if `t = s + a/s + b/s² + c/s³ + O(s^{−5})` then `s = t − a/t − b/t² − (c + a²)/t³ − 3ab/t⁴ + O(t^{−5})`. Applied to
  10.68.18 and 10.68.21 this gives DLMF's `f(t)` (10.70.1, `kelvinZeroF`, the four printed terms).
* `phase_zeros`: the zeros of `|W|cos ψ` or `|W|sin ψ` for an increasing phase `ψ`.
* `dlmf_10_70_2_ber`, `_bei`, `_ker`, `_kei`: for every real `ν` all large zeros, in increasing order, are given by 10.70.2 for
  consecutive `m`, with error `O(t^{−5})`.
* `kelvin_zeros_ber`, `_bei`, `_ker`, `_kei`: for `ν ≥ 0` the index `m` in 10.70.2 is exact. The positive zeros in increasing order
  correspond to the integers `m > ¾ν + ½` (`ber_ν`, `ker_ν`), `m > ¾ν` (`bei_ν`, `kei_ν`): `θ_ν` increases from `¾νπ`, and `φ_ν`
  decreases from `−¾νπ`. For `ν = 0` this is `m ≥ 1` (`dlmf_10_70_nu_zero`): 10.70.2 is the `m`-th zero, which DLMF infers from
  numerical tables.
-/

open Complex Filter Topology Set
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### Reversion -/

theorem kelvin_revert (a b c A : ℝ) : ∃ C T : ℝ, 0 < T ∧ ∀ s t : ℝ, T ≤ s → |t - (s + a / s + b / s ^ 2 + c / s ^ 3)| ≤ A / s ^ 5 →
    0 < t ∧ |s - (t - a / t - b / t ^ 2 - (c + a ^ 2) / t ^ 3 - 3 * a * b / t ^ 4)| ≤ C / t ^ 5 := by
  set K := |a| + |b| + |c| + |A| + 1
  have hK : 1 ≤ K := le_add_of_nonneg_left (by positivity)
  set r₀ := 1 / (2 * K)
  have hr₀ : 0 < r₀ := by positivity
  have hr₀1 : r₀ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  -- `r = 1/s`, `t = G(s) + er⁵`, `t = V/r`
  set u : ℝ × ℝ → ℝ := fun p => a + b * p.1 + c * p.1 ^ 2 + p.2 * p.1 ^ 4 with hu
  set V : ℝ × ℝ → ℝ := fun p => 1 + p.1 ^ 2 * u p with hV
  set B : Set (ℝ × ℝ) := Icc 0 r₀ ×ˢ Icc (-|A|) |A|
  have hVb : ∀ p ∈ B, 1 / 2 ≤ V p ∧ V p ≤ 3 / 2 := fun p hp => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    have h3' : |p.2| ≤ |A| := abs_le.2 h3
    have hp1 : p.1 ≤ 1 := h2.trans hr₀1
    have q (k : ℕ) : p.1 ^ k ≤ 1 := pow_le_one₀ h1 hp1
    have hub : |u p| ≤ K := by
      calc |u p| ≤ |a| + |b * p.1| + |c * p.1 ^ 2| + |p.2 * p.1 ^ 4| :=
            (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
        _ ≤ |a| + |b| * 1 + |c| * 1 + |A| * 1 := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg (pow_nonneg h1 2), abs_of_nonneg (pow_nonneg h1 4)]
            gcongr
            · exact q 2
            · exact q 4
        _ ≤ K := by simp only [K]; linarith
    have h4 : |p.1 ^ 2 * u p| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg h1 2)]
      calc p.1 ^ 2 * |u p| ≤ p.1 * K := by gcongr; nlinarith
        _ ≤ r₀ * K := by gcongr
        _ = 1 / 2 := by simp only [r₀]; field_simp
    obtain ⟨h5, h6⟩ := abs_le.1 h4
    simp only [hV]; constructor <;> linarith
  have huc : Continuous u := by fun_prop
  have hVc : Continuous V := by fun_prop
  set H : ℝ × ℝ → ℝ := fun p => p.2 + a * (c + p.2 * p.1 ^ 2) - a * u p ^ 2 / V p + 2 * b * (b + c * p.1 + p.2 * p.1 ^ 3) -
    b * p.1 * u p ^ 2 * (3 + 2 * (p.1 ^ 2 * u p)) / V p ^ 2 +
    (c + a ^ 2) * u p * (3 + 3 * (p.1 ^ 2 * u p) + (p.1 ^ 2 * u p) ^ 2) / V p ^ 3 +
    3 * a * b * p.1 * u p * (4 + 6 * (p.1 ^ 2 * u p) + 4 * (p.1 ^ 2 * u p) ^ 2 + (p.1 ^ 2 * u p) ^ 3) / V p ^ 4 with hH
  have hHc : ContinuousOn H B := by
    have hV0 : ∀ p ∈ B, V p ≠ 0 := fun p hp => by linarith [(hVb p hp).1]
    have k1 := huc.continuousOn (s := B)
    have k2 := hVc.continuousOn (s := B)
    refine ((((((by fun_prop : ContinuousOn (fun p : ℝ × ℝ => p.2 + a * (c + p.2 * p.1 ^ 2)) B).sub
      (ContinuousOn.div (by fun_prop) k2 hV0)).add (by fun_prop)).sub
      (ContinuousOn.div (by fun_prop) (k2.pow 2) fun p hp => pow_ne_zero 2 (hV0 p hp))).add
      (ContinuousOn.div (by fun_prop) (k2.pow 3) fun p hp => pow_ne_zero 3 (hV0 p hp))).add
      (ContinuousOn.div (by fun_prop) (k2.pow 4) fun p hp => pow_ne_zero 4 (hV0 p hp)))
  obtain ⟨D, hD⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact B).exists_bound_of_continuousOn hHc
  refine ⟨|D| * (3 / 2) ^ 5, 1 / r₀, by positivity, fun s t hs ht => ?_⟩
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  set r := 1 / s with hr
  have hr0 : 0 < r := by positivity
  have hrr : r ≤ r₀ := by rw [hr, div_le_iff₀ hs0]; rw [div_le_iff₀ hr₀] at hs; linarith
  have hsr : s = 1 / r := by rw [hr]; field_simp
  set e := (t - (s + a / s + b / s ^ 2 + c / s ^ 3)) * s ^ 5 with he
  have heA : |e| ≤ |A| := by
    rw [he, abs_mul, abs_of_pos (pow_pos hs0 5)]
    rw [le_div_iff₀ (pow_pos hs0 5)] at ht
    exact ht.trans (le_abs_self A)
  have hpB : (r, e) ∈ B := ⟨⟨hr0.le, hrr⟩, abs_le.1 heA⟩
  obtain ⟨v1, v2⟩ := hVb _ hpB
  have hDb := hD _ hpB
  have hv0 : V (r, e) ≠ 0 := by linarith
  have htV : t = V (r, e) / r := by
    have : t = s + a / s + b / s ^ 2 + c / s ^ 3 + e / s ^ 5 := by rw [he]; field_simp; ring
    rw [this, hsr]; simp only [hV, hu]; field_simp; ring
  have hE : s - (t - a / t - b / t ^ 2 - (c + a ^ 2) / t ^ 3 - 3 * a * b / t ^ 4) = -(r ^ 5 * H (r, e)) := by
    have hVu : V (r, e) = 1 + r ^ 2 * u (r, e) := rfl
    have huu : u (r, e) = a + b * r + c * r ^ 2 + e * r ^ 4 := rfl
    rw [htV, hsr]; simp only [hH]
    generalize u (r, e) = U at *
    generalize V (r, e) = W at *
    have hr' := hr0.ne'
    field_simp
    subst hVu
    subst huu
    ring
  have ht0 : 0 < t := by rw [htV]; exact div_pos (by linarith) hr0
  refine ⟨ht0, ?_⟩
  rw [hE, abs_neg, abs_mul, abs_of_pos (pow_pos hr0 5), le_div_iff₀ (pow_pos ht0 5)]
  calc r ^ 5 * |H (r, e)| * t ^ 5 = |H (r, e)| * V (r, e) ^ 5 := by rw [htV]; field_simp
    _ ≤ |D| * (3 / 2) ^ 5 := 
        mul_le_mul (hDb.trans (le_abs_self D)) (by gcongr) (by positivity) (abs_nonneg D)

/-! ### Zeros from a phase -/

/-- The zeros of `f` in `(X₀, ∞)`, when `f(x) = 0` means `ψ(x) = (m + β)π` for a phase `ψ` which increases from `L` to `∞`: they are
`z(m)`, `(m + β)π > L`, in increasing order; and an expansion of `ψ` gives one of `z(m)`. -/
theorem phase_zeros {f ψ : ℝ → ℝ} {X₀ L β κ a b c A X₁ : ℝ} (hc : ContinuousOn ψ (Ioi X₀)) (hm : StrictMonoOn ψ (Ioi X₀))
    (hL : Tendsto ψ (𝓝[>] X₀) (𝓝 L)) (ht : Tendsto ψ atTop atTop)
    (hz : ∀ x, X₀ < x → (f x = 0 ↔ ∃ m : ℤ, ψ x = (m + β) * π))
    (he : ∀ x, X₁ ≤ x → |ψ x - κ - (x / √2 + a / (x / √2) + b / (x / √2) ^ 2 + c / (x / √2) ^ 3)| ≤ A / (x / √2) ^ 5) :
    ∃ z : ℤ → ℝ, StrictMonoOn z {m : ℤ | L < (m + β) * π} ∧ z '' {m : ℤ | L < (m + β) * π} = {x | X₀ < x ∧ f x = 0} ∧
      ∃ (C : ℝ) (M : ℤ), ∀ m : ℤ, M ≤ m → L < (m + β) * π ∧ 0 < (m + β) * π - κ ∧
        |z m - √2 * (((m + β) * π - κ) - a / ((m + β) * π - κ) - b / ((m + β) * π - κ) ^ 2 -
          (c + a ^ 2) / ((m + β) * π - κ) ^ 3 - 3 * a * b / ((m + β) * π - κ) ^ 4)| ≤ C / ((m + β) * π - κ) ^ 5 := by
  have hp := Real.pi_pos
  have h2 : 0 < √2 := by positivity
  have hsurj : ∀ y, L < y → ∃ x, X₀ < x ∧ ψ x = y := fun y hy => by
    obtain ⟨x₁, h1, h1'⟩ := ((hL.eventually (gt_mem_nhds hy)).and self_mem_nhdsWithin).exists
    obtain ⟨x₂, h3, h4⟩ := ((ht.eventually (eventually_gt_atTop y)).and (eventually_gt_atTop x₁)).exists
    obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc h4.le (hc.mono fun u hu => lt_of_lt_of_le h1' hu.1) ⟨h1.le, h3.le⟩
    exact ⟨x, lt_of_lt_of_le h1' hx.1, hx'⟩
  have hgt : ∀ x, X₀ < x → L < ψ x := fun x hx => by
    obtain ⟨y, h1, h1'⟩ := exists_between hx
    refine lt_of_le_of_lt (le_of_tendsto hL ?_) (hm h1 hx h1')
    filter_upwards [Ioo_mem_nhdsGT h1] with w hw using (hm hw.1 h1 hw.2).le
  choose! g hg0 hg using hsurj
  refine ⟨fun m => g ((m + β) * π), fun m hm' n hn' hmn => ?_, ?_, ?_⟩
  · refine (hm.lt_iff_lt (hg0 _ hm') (hg0 _ hn')).1 ?_
    rw [hg _ hm', hg _ hn']
    have : (m : ℝ) < n := by exact_mod_cast hmn
    gcongr
  · ext x; constructor
    · rintro ⟨m, hm', rfl⟩
      exact ⟨hg0 _ hm', (hz _ (hg0 _ hm')).2 ⟨m, hg _ hm'⟩⟩
    · rintro ⟨hx, hfx⟩
      obtain ⟨m, hm'⟩ := (hz x hx).1 hfx
      have hmL : L < (m + β) * π := hm' ▸ hgt x hx
      exact ⟨m, hmL, hm.injOn (hg0 _ hmL) hx ((hg _ hmL).trans hm'.symm)⟩
  · obtain ⟨C, T, hT, hrev⟩ := kelvin_revert a b c A
    set Y := max (X₀ + 1) (max X₁ (√2 * T))
    have hY : X₀ < Y := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    obtain ⟨M, hM⟩ := exists_int_gt (max L (ψ Y) / π - β)
    refine ⟨√2 * C, M, fun m hMm => ?_⟩
    have hmM : (M : ℝ) ≤ m := by exact_mod_cast hMm
    have h3 : max L (ψ Y) < (m + β) * π := by
      rw [← div_lt_iff₀ hp]; linarith
    have hLm := (le_max_left _ _).trans_lt h3
    have hx0 := hg0 _ hLm
    have hx1 := hg _ hLm
    set x := g ((m + β) * π)
    have hYx : Y < x := (hm.lt_iff_lt hY hx0).1 (by rw [hx1]; exact (le_max_right _ _).trans_lt h3)
    have hxT : T ≤ x / √2 := by
      rw [le_div_iff₀ h2, mul_comm]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans hYx.le
    have h4 := he x (((le_max_left _ _).trans (le_max_right _ _)).trans hYx.le)
    rw [hx1] at h4
    obtain ⟨t0, h5⟩ := hrev _ _ hxT h4
    refine ⟨hLm, t0, ?_⟩
    change |x - √2 * _| ≤ _
    rw [show x = √2 * (x / √2) by field_simp, ← mul_sub, abs_mul, abs_of_pos h2]
    exact (mul_le_mul_of_nonneg_left h5 h2.le).trans_eq (mul_div_assoc _ _ _).symm

/-- The large zeros, from the conclusion of `phase_zeros`. -/
theorem large_zeros_of_phase {f : ℝ → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀) {S : Set ℤ} {R : ℤ → Prop} {z : ℤ → ℝ} {M : ℤ}
    (h1 : StrictMonoOn z S) (h2 : z '' S = {x | X₀ < x ∧ f x = 0}) (h3 : ∀ m, M ≤ m → m ∈ S ∧ R m) :
    StrictMonoOn z (Ici M) ∧ (∀ m, M ≤ m → 0 < z m ∧ f (z m) = 0 ∧ R m) ∧ ∀ x, z M ≤ x → f x = 0 → ∃ m, M ≤ m ∧ z m = x := by
  have hz (m : ℤ) (hm : m ∈ S) : X₀ < z m ∧ f (z m) = 0 := by
    have : z m ∈ z '' S := ⟨m, hm, rfl⟩
    rwa [h2] at this
  refine ⟨h1.mono fun m hm => (h3 m hm).1, fun m hm => ?_, fun x hx hfx => ?_⟩
  · obtain ⟨a, b⟩ := hz m (h3 m hm).1
    exact ⟨hX₀.trans_lt a, b, (h3 m hm).2⟩
  · have hxS : x ∈ z '' S := by rw [h2]; exact ⟨(hz M (h3 M le_rfl).1).1.trans_le hx, hfx⟩
    obtain ⟨m, hm, rfl⟩ := hxS
    exact ⟨m, (h1.le_iff_le (h3 M le_rfl).1 hm).1 hx, rfl⟩

/-! ### `θ_ν` increases -/

theorem kelvinJet_J (ν : ℝ) : KelvinJet ν (kelvinJ ν) (kelvinJD ν) := by
  obtain ⟨w1, h⟩ := kelvinJet_kelvinJ ν
  have e : ∀ t, 0 < t → w1 t = kelvinJD ν t := fun t ht => (h t ht).1.unique (hasDerivAt_kelvinJ ν ht)
  intro t ht
  rw [← e t ht]
  refine ⟨(h t ht).1, (h t ht).2.congr_of_eventuallyEq ?_⟩
  filter_upwards [lt_mem_nhds ht] with s hs using (e s hs).symm

theorem im_kelvinJD_div (ν x : ℝ) : (kelvinJD ν x / kelvinJ ν x).im =
    ((kelvinJ ν x).re * (kelvinJD ν x).im - (kelvinJ ν x).im * (kelvinJD ν x).re) / ‖kelvinJ ν x‖ ^ 2 := by
  rw [im_div_eq, mul_im, conj_re, conj_im]; ring

/-- `x(ber_ν bei_ν′ − bei_ν ber_ν′) = x|ber_ν + i bei_ν|·O(|ber_{ν+1} + i bei_{ν+1}|)`. -/
theorem abs_kelvinJ_wronskian_le (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    |x * ((kelvinJ ν x).re * (kelvinJD ν x).im - (kelvinJ ν x).im * (kelvinJD ν x).re)| ≤
      2 * x * (‖kelvinJ ν x‖ * ‖kelvinJ (ν + 1) x‖) := by
  have e : (kelvinJ ν x).re * (kelvinJD ν x).im - (kelvinJ ν x).im * (kelvinJD ν x).re =
      1 / √2 * (conj (kelvinJ ν x) * ((1 - I) * kelvinJ (ν + 1) x)).im := by
    simp only [kelvinJD, add_re, add_im, mul_re, mul_im, sub_re, sub_im, one_re, one_im, I_re, I_im, ofReal_re, ofReal_im,
      conj_re, conj_im]
    ring
  have h1 : ‖(1 - I : ℂ)‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one, norm_I]; norm_num)
  have h2 : 1 / √2 ≤ 1 := by rw [div_le_one (by positivity)]; exact Real.one_le_sqrt.2 (by norm_num)
  rw [e, abs_mul, abs_mul, abs_of_pos hx, abs_of_pos (by positivity : 0 < 1 / √2)]
  have h3 : |(conj (kelvinJ ν x) * ((1 - I) * kelvinJ (ν + 1) x)).im| ≤ ‖kelvinJ ν x‖ * (2 * ‖kelvinJ (ν + 1) x‖) := by
    refine (abs_im_le_norm _).trans ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj]; gcongr
  calc _ ≤ x * (1 * (‖kelvinJ ν x‖ * (2 * ‖kelvinJ (ν + 1) x‖))) := by gcongr
    _ = _ := by ring

theorem norm_kelvinJ_le {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    ‖kelvinJ ν x‖ ≤ Real.exp 1 / Real.Gamma (ν + 1) := by
  have hG : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hn : ‖(x : ℂ) * cexp (3 * π / 4 * I)‖ = x := by
    rw [show (3 * π / 4 * I : ℂ) = ((3 * π / 4 : ℝ) : ℂ) * I by push_cast; rfl, norm_mul, norm_exp_ofReal_mul_I, norm_real, mul_one,
      Real.norm_of_nonneg hx.le]
  refine (dlmf_10_14_4 (by linarith) _).trans ?_
  have h1 : ‖1 / 2 * ((x : ℂ) * cexp (3 * π / 4 * I))‖ ≤ 1 := by
    rw [norm_mul, hn]; norm_num; linarith
  have h2 := Real.rpow_le_one (norm_nonneg _) h1 hν
  have h3 : |((x : ℂ) * cexp (3 * π / 4 * I)).im| ≤ 1 := (abs_im_le_norm _).trans (hn.le.trans hx1)
  gcongr
  calc _ ≤ 1 * Real.exp 1 := by gcongr
    _ = _ := one_mul _

/-- `θ_ν′ > 0`, `ν ≥ 0`. -/
theorem im_kelvinJD_div_pos {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : 0 < x) : 0 < (kelvinJD ν x / kelvinJ ν x).im := by
  have hne : ∀ t, 0 < t → 0 < ‖kelvinJ ν t‖ := fun t ht => norm_pos_iff.2 (kelvinJ_ne_zero (by linarith) ht)
  set G : ℝ → ℝ := fun t => t * ((kelvinJ ν t).re * (kelvinJD ν t).im - (kelvinJ ν t).im * (kelvinJD ν t).re) with hG
  have hd : ∀ t, 0 < t → HasDerivAt G (t * ‖kelvinJ ν t‖ ^ 2) t := fun t ht => (kelvinJet_J ν).hasDerivAt_wronskian ht
  have hmono : StrictMonoOn G (Ioi 0) := strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => by
      rw [interior_Ioi] at ht
      have ht' : (0 : ℝ) < t := ht
      have := hne t ht'
      rw [(hd t ht').deriv]; positivity
  set A := Real.exp 1 / Real.Gamma (ν + 1)
  set B := Real.exp 1 / Real.Gamma (ν + 1 + 1)
  have hA : 0 ≤ A := div_nonneg (Real.exp_pos _).le (Real.Gamma_pos_of_pos (by linarith)).le
  have hlim : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => 2 * t * (A * B)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => 2 * t * (A * B) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
    refine (abs_kelvinJ_wronskian_le ν ht.1).trans ?_
    have := ht.1
    gcongr
    · exact norm_kelvinJ_le hν ht.1 ht.2
    · exact norm_kelvinJ_le (by linarith) ht.1 ht.2
  have h3 : 0 ≤ G (x / 2) := le_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hx)] with t ht
    exact (hmono ht.1 (half_pos hx) ht.2).le)
  have h4 : 0 < G x := h3.trans_lt (hmono (half_pos hx) hx (half_lt_self hx))
  rw [im_kelvinJD_div]
  exact div_pos (pos_of_mul_pos_right h4 hx.le) (pow_pos (hne x hx) 2)

/-- `θ_ν′ > 0` for large `x`, every real `ν`. -/
theorem eventually_im_kelvinJD_div_pos (ν : ℝ) :
    ∀ᶠ x : ℝ in atTop, kelvinJ ν x ≠ 0 ∧ 0 < (kelvinJD ν x / kelvinJ ν x).im := by
  have hp := Real.pi_pos
  obtain ⟨B, hB, h⟩ := kelvin_uniform (|ν| + 1)
  filter_upwards [eventually_ge_atTop (1 + 16 * B)] with x hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := one_pos.trans_le hx1
  obtain ⟨ρ, -, r1, -, r2, -⟩ := h ν (by linarith) x hx1
  obtain ⟨σ, -, s1, -, s2, -⟩ := h (ν + 1) ((abs_add_le _ _).trans (by rw [abs_one])) x hx1
  have hBx : B / x ≤ 1 / 16 := by rw [div_le_iff₀ hx0]; linarith
  have h1ρ : 15 / 16 ≤ ‖1 + ρ‖ := by
    have h4 := norm_sub_norm_le (1 : ℂ) (-ρ)
    rw [norm_one, norm_neg, sub_neg_eq_add] at h4
    linarith
  have h1ρ0 : (1 + ρ) ≠ 0 := norm_pos_iff.1 (by linarith)
  have hP : (((Real.exp (x / √2) / √(2 * π * x) : ℝ)) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hE := Complex.exp_ne_zero ((1 / √2 * x + (ν / 2 - 1 / 8) * π : ℝ) * I)
  have hJ : kelvinJ ν x ≠ 0 := by rw [r2]; exact mul_ne_zero (mul_ne_zero hP hE) h1ρ0
  refine ⟨hJ, ?_⟩
  have hs : cexp ((1 / √2 * x + ((ν + 1) / 2 - 1 / 8) * π : ℝ) * I) =
      I * cexp ((1 / √2 * x + (ν / 2 - 1 / 8) * π : ℝ) * I) := by
    rw [show I * cexp ((1 / √2 * x + (ν / 2 - 1 / 8) * π : ℝ) * I) = cexp (π / 2 * I) *
      cexp ((1 / √2 * x + (ν / 2 - 1 / 8) * π : ℝ) * I) by rw [Complex.exp_pi_div_two_mul_I], ← Complex.exp_add]
    congr 1; push_cast; ring
  set δ := I * ((σ - ρ) / (1 + ρ)) with hδ
  have hq : kelvinJ (ν + 1) x / kelvinJ ν x = I + δ := by
    rw [s2, r2, hs, hδ]; field_simp; ring
  have hδn : ‖δ‖ ≤ 1 / 4 := by
    rw [hδ, norm_mul, norm_I, one_mul, norm_div, div_le_iff₀ (by linarith)]
    have := norm_sub_le σ ρ
    linarith
  have e : kelvinJD ν x / kelvinJ ν x = ((1 / √2 : ℝ) : ℂ) * ((1 - I) * (I + δ)) + ((ν / x : ℝ) : ℂ) := by
    rw [← hq, kelvinJD]; field_simp
  rw [e, add_im, im_ofReal_mul, ofReal_im, add_zero]
  refine mul_pos (by positivity) ?_
  have h5 : ((1 - I) * (I + δ)).im = 1 + δ.im - δ.re := by simp; ring
  rw [h5]
  have := abs_le.1 (abs_im_le_norm δ)
  have := abs_le.1 (abs_re_le_norm δ)
  linarith

/-! ### 10.70.2 -/

/-- **DLMF 10.70.1**, the four printed terms. -/
noncomputable def kelvinZeroF (μ t : ℝ) : ℝ :=
  (μ - 1) / (16 * t) + (μ - 1) / (32 * t ^ 2) + (μ - 1) * (5 * μ + 19) / (1536 * t ^ 3) + 3 * (μ - 1) ^ 2 / (512 * t ^ 4)

/-- 10.68.18 and 10.68.21 in the variable `s = x/√2`. -/
theorem kelvin_phase_s (ν : ℝ) : ∃ A X : ℝ, 0 < X ∧ ∀ x, X ≤ x →
    |kelvinTheta ν x - (ν / 2 - 1 / 8) * π - (x / √2 + (4 * ν ^ 2 - 1) / 16 / (x / √2) + (4 * ν ^ 2 - 1) / 32 / (x / √2) ^ 2 +
      -((4 * ν ^ 2 - 1) * (4 * ν ^ 2 - 25)) / 1536 / (x / √2) ^ 3)| ≤ A / (x / √2) ^ 5 ∧
    |-kelvinPhaseN ν x - (ν / 2 + 1 / 8) * π - (x / √2 + (4 * ν ^ 2 - 1) / 16 / (x / √2) + -(4 * ν ^ 2 - 1) / 32 / (x / √2) ^ 2 +
      -((4 * ν ^ 2 - 1) * (4 * ν ^ 2 - 25)) / 1536 / (x / √2) ^ 3)| ≤ A / (x / √2) ^ 5 := by
  obtain ⟨C, X, hX, hC, h⟩ := kelvin_log_phase ν
  refine ⟨C, X, by linarith, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have h2 : 0 < √2 := by positivity
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : √2 ^ 3 = 2 * √2 := by rw [pow_succ, hs]
  have hle : C / x ^ 5 ≤ C / (x / √2) ^ 5 := by
    gcongr; exact div_le_self hx0.le (Real.one_le_sqrt.2 (by norm_num))
  obtain ⟨-, a, -, b, -⟩ := h x hx
  have hinv : √2 / 2 = 1 / √2 := by rw [div_eq_div_iff (by norm_num) h2.ne']; nlinarith
  constructor
  · refine le_trans (le_of_eq ?_) (a.trans hle)
    congr 1
    simp only [kelvinL, Matrix.cons_val]
    simp only [div_pow, hs, hs3]
    field_simp
    rw [hs]; ring
  · rw [← abs_neg] at b
    refine le_trans (le_of_eq ?_) (b.trans hle)
    congr 1
    simp only [kelvinL, Matrix.cons_val]
    simp only [div_pow, hs, hs3]
    field_simp
    rw [hs]; ring

theorem kelvinTheta_atTop {ν X : ℝ} (hX : 0 < X) (hne : ∀ t, X ≤ t → kelvinJ ν t ≠ 0) : Tendsto (kelvinTheta ν) atTop atTop := by
  have h := (kelvinTheta_spec hX hne).1.2.2.2
  have h1 : Tendsto (fun t : ℝ => 1 / √2 * t + (ν / 2 - 1 / 8) * π) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (by positivity))
  exact (h.add_atTop h1).congr fun t => by ring

theorem neg_kelvinPhaseN_atTop (ν : ℝ) : Tendsto (fun x => -kelvinPhaseN ν x) atTop atTop := by
  have h := (kelvinPhaseN_spec ν one_pos).1.2.2.2.neg
  have h1 : Tendsto (fun t : ℝ => 1 / √2 * t + (ν / 2 + 1 / 8) * π) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (by positivity))
  rw [neg_zero] at h
  exact (h.add_atTop h1).congr fun t => by ring

theorem neg_kelvinPhaseN_mono (ν : ℝ) : StrictMonoOn (fun x => -kelvinPhaseN ν x) (Ioi 0) ∧
    ContinuousOn (fun x => -kelvinPhaseN ν x) (Ioi 0) := by
  have hd : ∀ x, 0 < x → HasDerivAt (fun x => -kelvinPhaseN ν x) (-(kelvinKD ν x / kelvinK ν x).im) x := fun x hx =>
    (kelvinPhaseN_spec ν hx).2.neg
  have hc : ContinuousOn (fun x => -kelvinPhaseN ν x) (Ioi 0) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  refine ⟨strictMonoOn_of_deriv_pos (convex_Ioi 0) hc fun x hx => ?_, hc⟩
  rw [interior_Ioi] at hx
  rw [(hd x hx).deriv, im_div_eq, mul_im, conj_re, conj_im, neg_pos]
  refine div_neg_of_neg_of_pos ?_ (pow_pos (norm_pos_iff.2 (kelvinK_ne_zero ν hx)) 2)
  linarith [kelvinK_wronskian_neg ν hx]

/-- `cos ψ = 0` and `sin ψ = 0`. -/
theorem cos_sin_zero_iff (ψ : ℝ) : (Real.cos ψ = 0 ↔ ∃ m : ℤ, ψ = (m + -(1 / 2 : ℝ)) * π) ∧
    (Real.sin ψ = 0 ↔ ∃ m : ℤ, ψ = (m + (0 : ℝ)) * π) := by
  constructor
  · rw [Real.cos_eq_zero_iff]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k + 1, by rw [hk]; push_cast; ring⟩
    · rintro ⟨m, hm⟩; exact ⟨m - 1, by rw [hm]; push_cast; ring⟩
  · rw [Real.sin_eq_zero_iff]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, by rw [← hk]; ring⟩
    · rintro ⟨m, hm⟩; exact ⟨m, by rw [hm]; ring⟩

/-- The zeros of `ber_ν`, `bei_ν` in terms of `θ_ν`. -/
theorem kelvinJ_zero_iff {ν x : ℝ} (h : kelvinJ ν x ≠ 0) : (kelvinBer ν x = 0 ↔ ∃ m : ℤ, kelvinTheta ν x = (m + -(1 / 2 : ℝ)) * π) ∧
    (kelvinBei ν x = 0 ↔ ∃ m : ℤ, kelvinTheta ν x = (m + (0 : ℝ)) * π) := by
  have hM : kelvinM ν x ≠ 0 := by rw [kelvinM_eq_norm]; exact norm_ne_zero_iff.2 h
  obtain ⟨a, b⟩ := dlmf_10_68_3 ν x
  obtain ⟨c, d⟩ := cos_sin_zero_iff (kelvinTheta ν x)
  exact ⟨by rw [a, mul_eq_zero, or_iff_right hM, c], by rw [b, mul_eq_zero, or_iff_right hM, d]⟩

/-- The zeros of `ker_ν`, `kei_ν` in terms of `−φ_ν`. -/
theorem kelvinK_zero_iff (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    (kelvinKer ν x = 0 ↔ ∃ m : ℤ, -kelvinPhaseN ν x = (m + -(1 / 2 : ℝ)) * π) ∧
    (kelvinKei ν x = 0 ↔ ∃ m : ℤ, -kelvinPhaseN ν x = (m + (0 : ℝ)) * π) := by
  have hM : kelvinN ν x ≠ 0 := ((kelvinN_strictAntiOn ν).2 x hx).ne'
  obtain ⟨a, b⟩ := dlmf_10_68_4 ν x
  obtain ⟨c, d⟩ := cos_sin_zero_iff (-kelvinPhaseN ν x)
  rw [Real.cos_neg] at c
  rw [Real.sin_neg, neg_eq_zero] at d
  exact ⟨by rw [a, mul_eq_zero, or_iff_right hM, c], by rw [b, mul_eq_zero, or_iff_right hM, d]⟩

/-- `θ_ν` on `(X, ∞)`, `X` large, every real `ν`. -/
theorem kelvinTheta_large (ν : ℝ) : ∃ X : ℝ, 0 < X ∧ (∀ x, X ≤ x → kelvinJ ν x ≠ 0) ∧ StrictMonoOn (kelvinTheta ν) (Ici X) ∧
    ContinuousOn (kelvinTheta ν) (Ici X) := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 (eventually_im_kelvinJD_div_pos ν)
  have hne : ∀ x, max X 1 ≤ x → kelvinJ ν x ≠ 0 := fun x hx => (hX x ((le_max_left _ _).trans hx)).1
  have hd : ∀ x, max X 1 ≤ x → HasDerivAt (kelvinTheta ν) (kelvinJD ν x / kelvinJ ν x).im x := fun x hx =>
    (kelvinTheta_spec (lt_of_lt_of_le (by positivity) hx) fun t ht => hne t (hx.trans ht)).2
  have hc : ContinuousOn (kelvinTheta ν) (Ici (max X 1)) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  refine ⟨max X 1, by positivity, hne, strictMonoOn_of_deriv_pos (convex_Ici _) hc fun x hx => ?_, hc⟩
  rw [interior_Ici] at hx
  rw [(hd x (le_of_lt hx)).deriv]
  exact (hX x ((le_max_left _ _).trans (le_of_lt hx))).2

/-! ### Large zeros, every real `ν` -/

/-- `phase_zeros` for `ber_ν`, in DLMF's form. -/
theorem kelvinBer_phase_zeros (ν : ℝ) {X₀ L : ℝ} (hX₀ : 0 ≤ X₀) (hc : ContinuousOn (kelvinTheta ν) (Ioi X₀))
    (hm : StrictMonoOn (kelvinTheta ν) (Ioi X₀)) (hL : Tendsto (kelvinTheta ν) (𝓝[>] X₀) (𝓝 L)) (hne : ∀ x, X₀ < x → kelvinJ ν x ≠ 0) :
    ∃ z : ℤ → ℝ, StrictMonoOn z {m : ℤ | L < (m + -(1 / 2 : ℝ)) * π} ∧
      z '' {m : ℤ | L < (m + -(1 / 2 : ℝ)) * π} = {x | X₀ < x ∧ kelvinBer ν x = 0} ∧ ∃ (C : ℝ) (M : ℤ), ∀ m : ℤ, M ≤ m →
        L < (m + -(1 / 2 : ℝ)) * π ∧ 0 < (m - 1 / 2 * ν - 3 / 8) * π ∧
        |z m - √2 * ((m - 1 / 2 * ν - 3 / 8) * π - kelvinZeroF (4 * ν ^ 2) ((m - 1 / 2 * ν - 3 / 8) * π))| ≤ C / ((m - 1 / 2 * ν - 3 / 8) * π) ^ 5 := by
  obtain ⟨A, X, -, h⟩ := kelvin_phase_s ν
  obtain ⟨z, h1, h2, C, M, h3⟩ := phase_zeros (f := kelvinBer ν) (ψ := kelvinTheta ν) (β := -(1 / 2 : ℝ)) (κ := (ν / 2 - 1 / 8) * π) hc hm hL
    (kelvinTheta_atTop (X := X₀ + 1) (by linarith) fun t ht => hne t (by linarith))
    (fun x hx => (kelvinJ_zero_iff (hne x hx)).1) (fun x hx => (h x hx).1)
  refine ⟨z, h1, h2, C, M, fun m hm' => ?_⟩
  obtain ⟨b0, b1, b2⟩ := h3 m hm'
  have e : (m + -(1 / 2 : ℝ)) * π - (ν / 2 - 1 / 8) * π = (m - 1 / 2 * ν - 3 / 8) * π := by ring
  rw [e] at b1 b2
  refine ⟨b0, b1, le_trans (le_of_eq ?_) b2⟩
  generalize (m - 1 / 2 * ν - 3 / 8) * π = t at *
  congr 1; rw [kelvinZeroF]; ring

/-- **DLMF 10.70.2**, `ber_ν`, every real `ν`: the large zeros in increasing order are `√2(t − f(t)) + O(t^{−5})`,
`t = (m − ½ν − ⅜)π`, for consecutive integers `m`; `f` is the sum of the printed terms of 10.70.1, `μ = 4ν²`. -/
theorem dlmf_10_70_2_ber (ν : ℝ) : ∃ (C : ℝ) (z : ℤ → ℝ) (M : ℤ), StrictMonoOn z (Ici M) ∧
    (∀ m : ℤ, M ≤ m → 0 < z m ∧ kelvinBer ν (z m) = 0 ∧ 0 < (m - 1 / 2 * ν - 3 / 8) * π ∧
        |z m - √2 * ((m - 1 / 2 * ν - 3 / 8) * π - kelvinZeroF (4 * ν ^ 2) ((m - 1 / 2 * ν - 3 / 8) * π))| ≤ C / ((m - 1 / 2 * ν - 3 / 8) * π) ^ 5) ∧
    ∀ x, z M ≤ x → kelvinBer ν x = 0 → ∃ m, M ≤ m ∧ z m = x := by
  obtain ⟨X, hX, hne, hm, hc⟩ := kelvinTheta_large ν
  obtain ⟨z, h1, h2, C, M, h3⟩ := kelvinBer_phase_zeros ν hX.le (hc.mono Ioi_subset_Ici_self) (hm.mono Ioi_subset_Ici_self)
    ((hc X self_mem_Ici).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)) fun x hx => hne x (le_of_lt hx)
  exact ⟨C, z, M, large_zeros_of_phase hX.le h1 h2 h3⟩

/-- `phase_zeros` for `bei_ν`, in DLMF's form. -/
theorem kelvinBei_phase_zeros (ν : ℝ) {X₀ L : ℝ} (hX₀ : 0 ≤ X₀) (hc : ContinuousOn (kelvinTheta ν) (Ioi X₀))
    (hm : StrictMonoOn (kelvinTheta ν) (Ioi X₀)) (hL : Tendsto (kelvinTheta ν) (𝓝[>] X₀) (𝓝 L)) (hne : ∀ x, X₀ < x → kelvinJ ν x ≠ 0) :
    ∃ z : ℤ → ℝ, StrictMonoOn z {m : ℤ | L < (m + (0 : ℝ)) * π} ∧
      z '' {m : ℤ | L < (m + (0 : ℝ)) * π} = {x | X₀ < x ∧ kelvinBei ν x = 0} ∧ ∃ (C : ℝ) (M : ℤ), ∀ m : ℤ, M ≤ m →
        L < (m + (0 : ℝ)) * π ∧ 0 < (m - 1 / 2 * ν + 1 / 8) * π ∧
        |z m - √2 * ((m - 1 / 2 * ν + 1 / 8) * π - kelvinZeroF (4 * ν ^ 2) ((m - 1 / 2 * ν + 1 / 8) * π))| ≤ C / ((m - 1 / 2 * ν + 1 / 8) * π) ^ 5 := by
  obtain ⟨A, X, -, h⟩ := kelvin_phase_s ν
  obtain ⟨z, h1, h2, C, M, h3⟩ := phase_zeros (f := kelvinBei ν) (ψ := kelvinTheta ν) (β := (0 : ℝ)) (κ := (ν / 2 - 1 / 8) * π) hc hm hL
    (kelvinTheta_atTop (X := X₀ + 1) (by linarith) fun t ht => hne t (by linarith))
    (fun x hx => (kelvinJ_zero_iff (hne x hx)).2) (fun x hx => (h x hx).1)
  refine ⟨z, h1, h2, C, M, fun m hm' => ?_⟩
  obtain ⟨b0, b1, b2⟩ := h3 m hm'
  have e : (m + (0 : ℝ)) * π - (ν / 2 - 1 / 8) * π = (m - 1 / 2 * ν + 1 / 8) * π := by ring
  rw [e] at b1 b2
  refine ⟨b0, b1, le_trans (le_of_eq ?_) b2⟩
  generalize (m - 1 / 2 * ν + 1 / 8) * π = t at *
  congr 1; rw [kelvinZeroF]; ring

/-- **DLMF 10.70.2**, `bei_ν`, every real `ν`: the large zeros in increasing order are `√2(t − f(t)) + O(t^{−5})`,
`t = (m − ½ν + ⅛)π`, for consecutive integers `m`; `f` is the sum of the printed terms of 10.70.1, `μ = 4ν²`. -/
theorem dlmf_10_70_2_bei (ν : ℝ) : ∃ (C : ℝ) (z : ℤ → ℝ) (M : ℤ), StrictMonoOn z (Ici M) ∧
    (∀ m : ℤ, M ≤ m → 0 < z m ∧ kelvinBei ν (z m) = 0 ∧ 0 < (m - 1 / 2 * ν + 1 / 8) * π ∧
        |z m - √2 * ((m - 1 / 2 * ν + 1 / 8) * π - kelvinZeroF (4 * ν ^ 2) ((m - 1 / 2 * ν + 1 / 8) * π))| ≤ C / ((m - 1 / 2 * ν + 1 / 8) * π) ^ 5) ∧
    ∀ x, z M ≤ x → kelvinBei ν x = 0 → ∃ m, M ≤ m ∧ z m = x := by
  obtain ⟨X, hX, hne, hm, hc⟩ := kelvinTheta_large ν
  obtain ⟨z, h1, h2, C, M, h3⟩ := kelvinBei_phase_zeros ν hX.le (hc.mono Ioi_subset_Ici_self) (hm.mono Ioi_subset_Ici_self)
    ((hc X self_mem_Ici).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)) fun x hx => hne x (le_of_lt hx)
  exact ⟨C, z, M, large_zeros_of_phase hX.le h1 h2 h3⟩

/-- `phase_zeros` for `ker_ν`, in DLMF's form. -/
theorem kelvinKer_phase_zeros (ν : ℝ) {X₀ L : ℝ} (hX₀ : 0 ≤ X₀) (hc : ContinuousOn (fun x => -kelvinPhaseN ν x) (Ioi X₀))
    (hm : StrictMonoOn (fun x => -kelvinPhaseN ν x) (Ioi X₀)) (hL : Tendsto (fun x => -kelvinPhaseN ν x) (𝓝[>] X₀) (𝓝 L)) :
    ∃ z : ℤ → ℝ, StrictMonoOn z {m : ℤ | L < (m + -(1 / 2 : ℝ)) * π} ∧
      z '' {m : ℤ | L < (m + -(1 / 2 : ℝ)) * π} = {x | X₀ < x ∧ kelvinKer ν x = 0} ∧ ∃ (C : ℝ) (M : ℤ), ∀ m : ℤ, M ≤ m →
        L < (m + -(1 / 2 : ℝ)) * π ∧ 0 < (m - 1 / 2 * ν - 5 / 8) * π ∧
        |z m - √2 * ((m - 1 / 2 * ν - 5 / 8) * π + kelvinZeroF (4 * ν ^ 2) (-((m - 1 / 2 * ν - 5 / 8) * π)))| ≤ C / ((m - 1 / 2 * ν - 5 / 8) * π) ^ 5 := by
  obtain ⟨A, X, -, h⟩ := kelvin_phase_s ν
  obtain ⟨z, h1, h2, C, M, h3⟩ := phase_zeros (f := kelvinKer ν) (ψ := fun x => -kelvinPhaseN ν x) (β := -(1 / 2 : ℝ)) (κ := (ν / 2 + 1 / 8) * π) hc hm hL
    (neg_kelvinPhaseN_atTop ν)
    (fun x hx => (kelvinK_zero_iff ν (hX₀.trans_lt hx)).1) (fun x hx => (h x hx).2)
  refine ⟨z, h1, h2, C, M, fun m hm' => ?_⟩
  obtain ⟨b0, b1, b2⟩ := h3 m hm'
  have e : (m + -(1 / 2 : ℝ)) * π - (ν / 2 + 1 / 8) * π = (m - 1 / 2 * ν - 5 / 8) * π := by ring
  rw [e] at b1 b2
  refine ⟨b0, b1, le_trans (le_of_eq ?_) b2⟩
  generalize (m - 1 / 2 * ν - 5 / 8) * π = t at *
  congr 1; rw [kelvinZeroF]; ring

/-- **DLMF 10.70.2**, `ker_ν`, every real `ν`: the large zeros in increasing order are `√2(t + f(−t)) + O(t^{−5})`,
`t = (m − ½ν − ⅝)π`, for consecutive integers `m`; `f` is the sum of the printed terms of 10.70.1, `μ = 4ν²`. -/
theorem dlmf_10_70_2_ker (ν : ℝ) : ∃ (C : ℝ) (z : ℤ → ℝ) (M : ℤ), StrictMonoOn z (Ici M) ∧
    (∀ m : ℤ, M ≤ m → 0 < z m ∧ kelvinKer ν (z m) = 0 ∧ 0 < (m - 1 / 2 * ν - 5 / 8) * π ∧
        |z m - √2 * ((m - 1 / 2 * ν - 5 / 8) * π + kelvinZeroF (4 * ν ^ 2) (-((m - 1 / 2 * ν - 5 / 8) * π)))| ≤ C / ((m - 1 / 2 * ν - 5 / 8) * π) ^ 5) ∧
    ∀ x, z M ≤ x → kelvinKer ν x = 0 → ∃ m, M ≤ m ∧ z m = x := by
  obtain ⟨hm, hc⟩ := neg_kelvinPhaseN_mono ν
  have hX : (0 : ℝ) < 1 := one_pos
  have hs : Ioi (1 : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  obtain ⟨z, h1, h2, C, M, h3⟩ := kelvinKer_phase_zeros ν hX.le (hc.mono hs) (hm.mono hs)
    ((hc.continuousAt (Ioi_mem_nhds hX)).tendsto.mono_left nhdsWithin_le_nhds)
  exact ⟨C, z, M, large_zeros_of_phase hX.le h1 h2 h3⟩

/-- `phase_zeros` for `kei_ν`, in DLMF's form. -/
theorem kelvinKei_phase_zeros (ν : ℝ) {X₀ L : ℝ} (hX₀ : 0 ≤ X₀) (hc : ContinuousOn (fun x => -kelvinPhaseN ν x) (Ioi X₀))
    (hm : StrictMonoOn (fun x => -kelvinPhaseN ν x) (Ioi X₀)) (hL : Tendsto (fun x => -kelvinPhaseN ν x) (𝓝[>] X₀) (𝓝 L)) :
    ∃ z : ℤ → ℝ, StrictMonoOn z {m : ℤ | L < (m + (0 : ℝ)) * π} ∧
      z '' {m : ℤ | L < (m + (0 : ℝ)) * π} = {x | X₀ < x ∧ kelvinKei ν x = 0} ∧ ∃ (C : ℝ) (M : ℤ), ∀ m : ℤ, M ≤ m →
        L < (m + (0 : ℝ)) * π ∧ 0 < (m - 1 / 2 * ν - 1 / 8) * π ∧
        |z m - √2 * ((m - 1 / 2 * ν - 1 / 8) * π + kelvinZeroF (4 * ν ^ 2) (-((m - 1 / 2 * ν - 1 / 8) * π)))| ≤ C / ((m - 1 / 2 * ν - 1 / 8) * π) ^ 5 := by
  obtain ⟨A, X, -, h⟩ := kelvin_phase_s ν
  obtain ⟨z, h1, h2, C, M, h3⟩ := phase_zeros (f := kelvinKei ν) (ψ := fun x => -kelvinPhaseN ν x) (β := (0 : ℝ)) (κ := (ν / 2 + 1 / 8) * π) hc hm hL
    (neg_kelvinPhaseN_atTop ν)
    (fun x hx => (kelvinK_zero_iff ν (hX₀.trans_lt hx)).2) (fun x hx => (h x hx).2)
  refine ⟨z, h1, h2, C, M, fun m hm' => ?_⟩
  obtain ⟨b0, b1, b2⟩ := h3 m hm'
  have e : (m + (0 : ℝ)) * π - (ν / 2 + 1 / 8) * π = (m - 1 / 2 * ν - 1 / 8) * π := by ring
  rw [e] at b1 b2
  refine ⟨b0, b1, le_trans (le_of_eq ?_) b2⟩
  generalize (m - 1 / 2 * ν - 1 / 8) * π = t at *
  congr 1; rw [kelvinZeroF]; ring

/-- **DLMF 10.70.2**, `kei_ν`, every real `ν`: the large zeros in increasing order are `√2(t + f(−t)) + O(t^{−5})`,
`t = (m − ½ν − ⅛)π`, for consecutive integers `m`; `f` is the sum of the printed terms of 10.70.1, `μ = 4ν²`. -/
theorem dlmf_10_70_2_kei (ν : ℝ) : ∃ (C : ℝ) (z : ℤ → ℝ) (M : ℤ), StrictMonoOn z (Ici M) ∧
    (∀ m : ℤ, M ≤ m → 0 < z m ∧ kelvinKei ν (z m) = 0 ∧ 0 < (m - 1 / 2 * ν - 1 / 8) * π ∧
        |z m - √2 * ((m - 1 / 2 * ν - 1 / 8) * π + kelvinZeroF (4 * ν ^ 2) (-((m - 1 / 2 * ν - 1 / 8) * π)))| ≤ C / ((m - 1 / 2 * ν - 1 / 8) * π) ^ 5) ∧
    ∀ x, z M ≤ x → kelvinKei ν x = 0 → ∃ m, M ≤ m ∧ z m = x := by
  obtain ⟨hm, hc⟩ := neg_kelvinPhaseN_mono ν
  have hX : (0 : ℝ) < 1 := one_pos
  have hs : Ioi (1 : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  obtain ⟨z, h1, h2, C, M, h3⟩ := kelvinKei_phase_zeros ν hX.le (hc.mono hs) (hm.mono hs)
    ((hc.continuousAt (Ioi_mem_nhds hX)).tendsto.mono_left nhdsWithin_le_nhds)
  exact ⟨C, z, M, large_zeros_of_phase hX.le h1 h2 h3⟩

/-! ### All positive zeros, `ν ≥ 0` -/

theorem kelvinTheta_mono {ν : ℝ} (hν : 0 ≤ ν) : StrictMonoOn (kelvinTheta ν) (Ioi 0) ∧ ContinuousOn (kelvinTheta ν) (Ioi 0) := by
  have hd : ∀ x, 0 < x → HasDerivAt (kelvinTheta ν) (kelvinJD ν x / kelvinJ ν x).im x := fun x hx =>
    (kelvinTheta_spec hx fun t ht => kelvinJ_ne_zero (by linarith) (hx.trans_le ht)).2
  have hc : ContinuousOn (kelvinTheta ν) (Ioi 0) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  refine ⟨strictMonoOn_of_deriv_pos (convex_Ioi 0) hc fun x hx => ?_, hc⟩
  rw [interior_Ioi] at hx
  rw [(hd x hx).deriv]; exact im_kelvinJD_div_pos hν hx

theorem tendsto_neg_kelvinPhaseN_zero {ν : ℝ} (hν : 0 ≤ ν) :
    Tendsto (fun x => -kelvinPhaseN ν x) (𝓝[>] 0) (𝓝 (3 / 4 * ν * π)) := by
  rcases hν.eq_or_lt with rfl | hν
  · simpa using tendsto_kelvinPhaseN_zero_zero.neg
  · simpa using (tendsto_kelvinPhaseN_zero hν).neg

/-- For `ν ≥ 0` the positive zeros of `ber_ν` in increasing order are `z(m)`, `m > ¾ν + ½`, with the `m` of 10.70.2. -/
theorem kelvin_zeros_ber {ν : ℝ} (hν : 0 ≤ ν) : ∃ z : ℤ → ℝ, StrictMonoOn z {m : ℤ | 3 / 4 * ν + 1 / 2 < m} ∧
    z '' {m : ℤ | 3 / 4 * ν + 1 / 2 < m} = {x | 0 < x ∧ kelvinBer ν x = 0} ∧ ∃ (C : ℝ) (M : ℤ), ∀ m : ℤ, M ≤ m →
      0 < (m - 1 / 2 * ν - 3 / 8) * π ∧
        |z m - √2 * ((m - 1 / 2 * ν - 3 / 8) * π - kelvinZeroF (4 * ν ^ 2) ((m - 1 / 2 * ν - 3 / 8) * π))| ≤ C / ((m - 1 / 2 * ν - 3 / 8) * π) ^ 5 := by
  have hS : {m : ℤ | 3 / 4 * ν * π < (m + -(1 / 2 : ℝ)) * π} = {m : ℤ | 3 / 4 * ν + 1 / 2 < m} := by
    ext m; rw [mem_ofPred_eq, mem_ofPred_eq, mul_lt_mul_iff_left₀ Real.pi_pos]; constructor <;> intro h <;> linarith
  obtain ⟨hm, hc⟩ := kelvinTheta_mono hν
  obtain ⟨z, h1, h2, C, M, h3⟩ := kelvinBer_phase_zeros ν le_rfl hc hm (tendsto_kelvinTheta_zero (by linarith))
    fun x hx => kelvinJ_ne_zero (by linarith) hx
  rw [hS] at h1 h2
  exact ⟨z, h1, h2, C, M, fun m hm => (h3 m hm).2⟩

/-- For `ν ≥ 0` the positive zeros of `bei_ν` in increasing order are `z(m)`, `m > ¾ν`, with the `m` of 10.70.2. -/
theorem kelvin_zeros_bei {ν : ℝ} (hν : 0 ≤ ν) : ∃ z : ℤ → ℝ, StrictMonoOn z {m : ℤ | 3 / 4 * ν < m} ∧
    z '' {m : ℤ | 3 / 4 * ν < m} = {x | 0 < x ∧ kelvinBei ν x = 0} ∧ ∃ (C : ℝ) (M : ℤ), ∀ m : ℤ, M ≤ m →
      0 < (m - 1 / 2 * ν + 1 / 8) * π ∧
        |z m - √2 * ((m - 1 / 2 * ν + 1 / 8) * π - kelvinZeroF (4 * ν ^ 2) ((m - 1 / 2 * ν + 1 / 8) * π))| ≤ C / ((m - 1 / 2 * ν + 1 / 8) * π) ^ 5 := by
  have hS : {m : ℤ | 3 / 4 * ν * π < (m + (0 : ℝ)) * π} = {m : ℤ | 3 / 4 * ν < m} := by
    ext m; rw [mem_ofPred_eq, mem_ofPred_eq, mul_lt_mul_iff_left₀ Real.pi_pos]; constructor <;> intro h <;> linarith
  obtain ⟨hm, hc⟩ := kelvinTheta_mono hν
  obtain ⟨z, h1, h2, C, M, h3⟩ := kelvinBei_phase_zeros ν le_rfl hc hm (tendsto_kelvinTheta_zero (by linarith))
    fun x hx => kelvinJ_ne_zero (by linarith) hx
  rw [hS] at h1 h2
  exact ⟨z, h1, h2, C, M, fun m hm => (h3 m hm).2⟩

/-- For `ν ≥ 0` the positive zeros of `ker_ν` in increasing order are `z(m)`, `m > ¾ν + ½`, with the `m` of 10.70.2. -/
theorem kelvin_zeros_ker {ν : ℝ} (hν : 0 ≤ ν) : ∃ z : ℤ → ℝ, StrictMonoOn z {m : ℤ | 3 / 4 * ν + 1 / 2 < m} ∧
    z '' {m : ℤ | 3 / 4 * ν + 1 / 2 < m} = {x | 0 < x ∧ kelvinKer ν x = 0} ∧ ∃ (C : ℝ) (M : ℤ), ∀ m : ℤ, M ≤ m →
      0 < (m - 1 / 2 * ν - 5 / 8) * π ∧
        |z m - √2 * ((m - 1 / 2 * ν - 5 / 8) * π + kelvinZeroF (4 * ν ^ 2) (-((m - 1 / 2 * ν - 5 / 8) * π)))| ≤ C / ((m - 1 / 2 * ν - 5 / 8) * π) ^ 5 := by
  have hS : {m : ℤ | 3 / 4 * ν * π < (m + -(1 / 2 : ℝ)) * π} = {m : ℤ | 3 / 4 * ν + 1 / 2 < m} := by
    ext m; rw [mem_ofPred_eq, mem_ofPred_eq, mul_lt_mul_iff_left₀ Real.pi_pos]; constructor <;> intro h <;> linarith
  obtain ⟨hm, hc⟩ := neg_kelvinPhaseN_mono ν
  obtain ⟨z, h1, h2, C, M, h3⟩ := kelvinKer_phase_zeros ν le_rfl hc hm (tendsto_neg_kelvinPhaseN_zero hν)
  rw [hS] at h1 h2
  exact ⟨z, h1, h2, C, M, fun m hm => (h3 m hm).2⟩

/-- For `ν ≥ 0` the positive zeros of `kei_ν` in increasing order are `z(m)`, `m > ¾ν`, with the `m` of 10.70.2. -/
theorem kelvin_zeros_kei {ν : ℝ} (hν : 0 ≤ ν) : ∃ z : ℤ → ℝ, StrictMonoOn z {m : ℤ | 3 / 4 * ν < m} ∧
    z '' {m : ℤ | 3 / 4 * ν < m} = {x | 0 < x ∧ kelvinKei ν x = 0} ∧ ∃ (C : ℝ) (M : ℤ), ∀ m : ℤ, M ≤ m →
      0 < (m - 1 / 2 * ν - 1 / 8) * π ∧
        |z m - √2 * ((m - 1 / 2 * ν - 1 / 8) * π + kelvinZeroF (4 * ν ^ 2) (-((m - 1 / 2 * ν - 1 / 8) * π)))| ≤ C / ((m - 1 / 2 * ν - 1 / 8) * π) ^ 5 := by
  have hS : {m : ℤ | 3 / 4 * ν * π < (m + (0 : ℝ)) * π} = {m : ℤ | 3 / 4 * ν < m} := by
    ext m; rw [mem_ofPred_eq, mem_ofPred_eq, mul_lt_mul_iff_left₀ Real.pi_pos]; constructor <;> intro h <;> linarith
  obtain ⟨hm, hc⟩ := neg_kelvinPhaseN_mono ν
  obtain ⟨z, h1, h2, C, M, h3⟩ := kelvinKei_phase_zeros ν le_rfl hc hm (tendsto_neg_kelvinPhaseN_zero hν)
  rw [hS] at h1 h2
  exact ⟨z, h1, h2, C, M, fun m hm => (h3 m hm).2⟩

theorem int_lt_iff_one_le : {m : ℤ | 3 / 4 * (0 : ℝ) + 1 / 2 < m} = Ici 1 ∧ {m : ℤ | 3 / 4 * (0 : ℝ) < m} = Ici 1 := by
  have key (m : ℤ) (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) : q < m ↔ m ∈ Ici (1 : ℤ) := by
    rw [mem_Ici]
    constructor
    · intro h
      have : (0 : ℝ) < m := h0.trans_lt h
      have : 0 < m := by exact_mod_cast this
      omega
    · intro h
      have : (1 : ℝ) ≤ m := by exact_mod_cast h
      linarith
  exact ⟨Set.ext fun m => key m _ (by norm_num) (by norm_num), Set.ext fun m => key m _ (by norm_num) (by norm_num)⟩

/-- **§10.70, `ν = 0`**: each of 10.70.2 corresponds to the `m`-th positive zero, `m = 1, 2, …` (DLMF: "numerical tabulations
indicate"). -/
theorem dlmf_10_70_nu_zero :
    (∃ z : ℤ → ℝ, StrictMonoOn z (Ici 1) ∧ z '' Ici 1 = {x | 0 < x ∧ kelvinBer 0 x = 0} ∧ ∃ (C : ℝ) (M : ℤ), ∀ m : ℤ, M ≤ m →
      0 < (m - 3 / 8) * π ∧
        |z m - √2 * ((m - 3 / 8) * π - kelvinZeroF 0 ((m - 3 / 8) * π))| ≤ C / ((m - 3 / 8) * π) ^ 5) ∧
    (∃ z : ℤ → ℝ, StrictMonoOn z (Ici 1) ∧ z '' Ici 1 = {x | 0 < x ∧ kelvinBei 0 x = 0} ∧ ∃ (C : ℝ) (M : ℤ), ∀ m : ℤ, M ≤ m →
      0 < (m + 1 / 8) * π ∧
        |z m - √2 * ((m + 1 / 8) * π - kelvinZeroF 0 ((m + 1 / 8) * π))| ≤ C / ((m + 1 / 8) * π) ^ 5) ∧
    (∃ z : ℤ → ℝ, StrictMonoOn z (Ici 1) ∧ z '' Ici 1 = {x | 0 < x ∧ kelvinKer 0 x = 0} ∧ ∃ (C : ℝ) (M : ℤ), ∀ m : ℤ, M ≤ m →
      0 < (m - 5 / 8) * π ∧
        |z m - √2 * ((m - 5 / 8) * π + kelvinZeroF 0 (-((m - 5 / 8) * π)))| ≤ C / ((m - 5 / 8) * π) ^ 5) ∧
    (∃ z : ℤ → ℝ, StrictMonoOn z (Ici 1) ∧ z '' Ici 1 = {x | 0 < x ∧ kelvinKei 0 x = 0} ∧ ∃ (C : ℝ) (M : ℤ), ∀ m : ℤ, M ≤ m →
      0 < (m - 1 / 8) * π ∧
        |z m - √2 * ((m - 1 / 8) * π + kelvinZeroF 0 (-((m - 1 / 8) * π)))| ≤ C / ((m - 1 / 8) * π) ^ 5) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hS : {m : ℤ | 3 / 4 * (0 : ℝ) + 1 / 2 < m} = Ici 1 := int_lt_iff_one_le.1
    have h := kelvin_zeros_ber le_rfl
    rw [hS] at h
    simpa only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using h
  · have hS : {m : ℤ | 3 / 4 * (0 : ℝ) < m} = Ici 1 := int_lt_iff_one_le.2
    have h := kelvin_zeros_bei le_rfl
    rw [hS] at h
    simpa only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using h
  · have hS : {m : ℤ | 3 / 4 * (0 : ℝ) + 1 / 2 < m} = Ici 1 := int_lt_iff_one_le.1
    have h := kelvin_zeros_ker le_rfl
    rw [hS] at h
    simpa only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using h
  · have hS : {m : ℤ | 3 / 4 * (0 : ℝ) < m} = Ici 1 := int_lt_iff_one_le.2
    have h := kelvin_zeros_kei le_rfl
    rw [hS] at h
    simpa only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using h

end Azurite.DLMF
