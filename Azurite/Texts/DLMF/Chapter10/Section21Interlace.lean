/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21Sigma

@[expose] public section

/-!
# DLMF 10.21.2: interlacing of the zeros of `J_ν, J_{ν+1}` and of `Y_ν, Y_{ν+1}`

With `c_ν(x) = 𝒞_ν(x)` on the positive axis (`cylR`, real-valued),
`(x^{−ν}c_ν)′ = −x^{−ν}c_{ν+1}` and `(x^{ν+1}c_{ν+1})′ = x^{ν+1}c_ν` (10.6.6–10.6.7 on the reals,
`hasDerivAt_rpow_neg_mul_cylR`, `hasDerivAt_rpow_succ_mul_cylR`). By Rolle, `c_{ν+1}` vanishes
between consecutive zeros of `c_ν` and vice versa. For `J`, `x^{ν+1}J_{ν+1} → 0` at `0+`, so `J_ν`
also vanishes in `(0, j_{ν+1,1})`; for `Y`, `x^{ν+1}Y_{ν+1}` decreases from a negative limit while
`Y_ν < 0`, so `y_{ν,1} < y_{ν+1,1}`. A counting induction (`interlace_of`) gives **10.21.2**.
-/

open Filter Topology Set Complex
open scoped Real

namespace Azurite.DLMF

/-! ### Real cylinder functions -/

/-- `𝒞_ν(x)` (10.21.4) on the positive axis. -/
noncomputable def cylR (ν t x : ℝ) : ℝ := (cylinderCt ν t x).re

theorem cylinderCt_ofReal_im (ν t : ℝ) {x : ℝ} (hx : 0 < x) : (cylinderCt ν t x).im = 0 := by
  rw [cylinderCt_re_ofReal ν t hx, ofReal_im]

theorem cylR_eq_zero_iff (ν t : ℝ) {x : ℝ} (hx : 0 < x) : cylR ν t x = 0 ↔ cylinderCt ν t x = 0 :=
  ⟨fun h => Complex.ext h (cylinderCt_ofReal_im ν t hx), fun h => by simp [cylR, h]⟩

theorem cylR_zero_eq_zero_iff (ν : ℝ) {x : ℝ} (hx : 0 < x) : cylR ν 0 x = 0 ↔ besselJ ν x = 0 := by
  rw [cylR_eq_zero_iff ν 0 hx, cylinderCt_zero]

theorem cylR_half_eq_zero_iff (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    cylR ν (1 / 2) x = 0 ↔ besselY ν x = 0 := by
  rw [cylR_eq_zero_iff ν _ hx, cylinderCt_half]

theorem cylR_zero (ν x : ℝ) : cylR ν 0 x = besselJr ν x := by
  rw [cylR, cylinderCt_zero]; rfl

theorem cylR_half (ν x : ℝ) : cylR ν (1 / 2) x = besselYr ν x := by
  rw [cylR, cylinderCt_half]; rfl

theorem hasDerivAt_cylR (ν t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (cylR ν t) (ν / x * cylR ν t x - cylR (ν + 1) t x) x := by
  have h : HasDerivAt (cylR ν t) _ x := hasDerivAt_re_comp (hasDerivAt_cylinderC
    (Real.cos (π * t) : ℂ) (Real.sin (π * t) : ℂ) ν (ofReal_mem_slitPlane_pos hx))
  refine h.congr_deriv ?_
  rw [← cylinderCt_add_one]
  have e : ((ν : ℂ) / (x : ℂ)) = ((ν / x : ℝ) : ℂ) := by push_cast; rfl
  rw [e, sub_re, re_ofReal_mul]; rfl

theorem cylinderCt_rec (ν t : ℝ) {z : ℂ} (hz : z ≠ 0) :
    cylinderCt ν t z + cylinderCt (ν + 2) t z = 2 * ((ν : ℂ) + 1) / z * cylinderCt (ν + 1) t z := by
  have h := cylinderC_rec (Real.cos (π * t) : ℂ) (Real.sin (π * t) : ℂ) ((ν : ℂ) + 1) hz
  rw [show (ν : ℂ) + 1 - 1 = ν by ring, show (ν : ℂ) + 1 + 1 = ((ν + 2 : ℝ) : ℂ) by push_cast; ring,
    show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring] at h
  rw [show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring]
  exact h

theorem cylR_rec (ν t : ℝ) {x : ℝ} (hx : 0 < x) :
    cylR ν t x + cylR (ν + 2) t x = 2 * (ν + 1) / x * cylR (ν + 1) t x := by
  have h := congrArg Complex.re (cylinderCt_rec ν t (ofReal_ne_zero.2 hx.ne'))
  rw [add_re, show 2 * ((ν : ℂ) + 1) / (x : ℂ) = ((2 * (ν + 1) / x : ℝ) : ℂ) by push_cast; ring,
    re_ofReal_mul] at h
  exact h

theorem hasDerivAt_cylR_succ (ν t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (cylR (ν + 1) t) (cylR ν t x - (ν + 1) / x * cylR (ν + 1) t x) x := by
  refine (hasDerivAt_cylR (ν + 1) t hx).congr_deriv ?_
  have h := cylR_rec ν t hx
  rw [show ν + 1 + 1 = ν + 2 by ring]
  have e : (ν + 1) / x * cylR (ν + 1) t x = 2 * (ν + 1) / x * cylR (ν + 1) t x -
      (ν + 1) / x * cylR (ν + 1) t x := by ring
  linarith

/-- `(x^{−ν}𝒞_ν)′ = −x^{−ν}𝒞_{ν+1}`. -/
theorem hasDerivAt_rpow_neg_mul_cylR (ν t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => y ^ (-ν) * cylR ν t y) (-(x ^ (-ν) * cylR (ν + 1) t x)) x := by
  have h1 := Real.hasDerivAt_rpow_const (p := -ν) (x := x) (Or.inl hx.ne')
  refine (h1.mul (hasDerivAt_cylR ν t hx)).congr_deriv ?_
  rw [Real.rpow_sub hx, Real.rpow_one]
  field_simp; ring

/-- `(x^{ν+1}𝒞_{ν+1})′ = x^{ν+1}𝒞_ν`. -/
theorem hasDerivAt_rpow_succ_mul_cylR (ν t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => y ^ (ν + 1) * cylR (ν + 1) t y) (x ^ (ν + 1) * cylR ν t x) x := by
  have h1 := Real.hasDerivAt_rpow_const (p := ν + 1) (x := x) (Or.inl hx.ne')
  refine (h1.mul (hasDerivAt_cylR_succ ν t hx)).congr_deriv ?_
  rw [Real.rpow_sub hx, Real.rpow_one]
  field_simp; ring

/-! ### Rolle -/

theorem exists_cylR_succ_zero_between (ν t : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (h_a : cylR ν t a = 0) (h_b : cylR ν t b = 0) : ∃ c ∈ Ioo a b, cylR (ν + 1) t c = 0 := by
  obtain ⟨c, hc, h0⟩ := exists_hasDerivAt_eq_zero (f := fun y => y ^ (-ν) * cylR ν t y) hab
    (fun y hy => (hasDerivAt_rpow_neg_mul_cylR ν t (ha.trans_le hy.1)).continuousAt.continuousWithinAt)
    (by simp only [h_a, h_b, mul_zero])
    (fun y hy => hasDerivAt_rpow_neg_mul_cylR ν t (ha.trans hy.1))
  have hp : 0 < c ^ (-ν) := Real.rpow_pos_of_pos (ha.trans hc.1) _
  refine ⟨c, hc, ?_⟩
  have := neg_eq_zero.1 h0
  exact (mul_eq_zero.1 this).resolve_left hp.ne'

theorem exists_cylR_zero_between (ν t : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (h_a : cylR (ν + 1) t a = 0) (h_b : cylR (ν + 1) t b = 0) : ∃ c ∈ Ioo a b, cylR ν t c = 0 := by
  obtain ⟨c, hc, h0⟩ := exists_hasDerivAt_eq_zero (f := fun y => y ^ (ν + 1) * cylR (ν + 1) t y) hab
    (fun y hy => (hasDerivAt_rpow_succ_mul_cylR ν t (ha.trans_le hy.1)).continuousAt.continuousWithinAt)
    (by simp only [h_a, h_b, mul_zero])
    (fun y hy => hasDerivAt_rpow_succ_mul_cylR ν t (ha.trans hy.1))
  have hp : 0 < c ^ (ν + 1) := Real.rpow_pos_of_pos (ha.trans hc.1) _
  exact ⟨c, hc, (mul_eq_zero.1 h0).resolve_left hp.ne'⟩

/-- `J_ν` vanishes in `(0, b)` if `J_{ν+1}(b) = 0` (`ν ≥ 0`). -/
theorem exists_besselJr_zero_before {ν : ℝ} (hν : 0 ≤ ν) {b : ℝ} (hb : 0 < b)
    (h_b : cylR (ν + 1) 0 b = 0) : ∃ c ∈ Ioo 0 b, cylR ν 0 c = 0 := by
  have hlim : Tendsto (fun y => y ^ (ν + 1) * cylR (ν + 1) 0 y) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => y ^ (ν + 1)) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (ν + 1) (Or.inr (by linarith))).tendsto
      rw [Real.zero_rpow (by linarith)] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 := h1.mul (tendsto_besselJr_zero (μ := ν + 1) (by linarith))
    rw [mul_zero] at h2
    refine h2.congr fun y => ?_
    rw [cylR_zero]
  have hlimb : Tendsto (fun y => y ^ (ν + 1) * cylR (ν + 1) 0 y) (𝓝[<] b) (𝓝 0) := by
    have := (hasDerivAt_rpow_succ_mul_cylR ν 0 hb).continuousAt.tendsto
    rw [h_b, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨c, hc, h0⟩ := exists_hasDerivAt_eq_zero' hb hlim hlimb
    (fun y hy => hasDerivAt_rpow_succ_mul_cylR ν 0 hy.1)
  have hp : 0 < c ^ (ν + 1) := Real.rpow_pos_of_pos hc.1 _
  exact ⟨c, hc, (mul_eq_zero.1 h0).resolve_left hp.ne'⟩

/-! ### `Y_ν < 0` before `y_{ν,1}`; `y_{ν,1} < y_{ν+1,1}` -/

section yneg

variable {ν : ℝ}

theorem besselY_ofReal_eq_zero_iff {x : ℝ} (hx : 0 < x) : besselY ν x = 0 ↔ besselYr ν x = 0 := by
  constructor
  · intro h; simp [besselYr, h]
  · intro h; exact Complex.ext h (besselY_ofReal_im ν hx)

theorem continuousOn_besselYr' (ν : ℝ) : ContinuousOn (besselYr ν) (Ioi 0) := fun _ hx =>
  (hasDerivAt_besselYr (ν := ν) hx).continuousAt.continuousWithinAt

theorem besselYZero_one_le (hν : 0 ≤ ν) {m : ℕ} (hm : 1 ≤ m) : besselYZero ν 1 ≤ besselYZero ν m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact (dlmf_10_21_i_Y hν).2.1.monotone (Nat.zero_le k)

theorem eventually_besselYr_neg (hν : 0 ≤ ν) : ∀ᶠ x in 𝓝[>] (0 : ℝ), besselYr ν x < 0 := by
  rcases hν.lt_or_eq with h | h
  · have hG : -Real.Gamma ν / π < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.2 (Real.Gamma_pos_of_pos h)) Real.pi_pos
    filter_upwards [(tendsto_besselY_re_mul h).eventually (eventually_lt_nhds hG),
      eventually_pos_nhdsGT] with x hr hx
    have hp : 0 < (x / 2) ^ ν := Real.rpow_pos_of_pos (by linarith) _
    exact neg_of_mul_neg_left hr hp.le
  · subst h
    have := tendsto_besselY_zero_re_atBot.eventually (eventually_lt_atBot 0)
    filter_upwards [this] with x hx
    simpa [besselYr] using hx

/-- `Y_ν < 0` on `(0, y_{ν,1})`. -/
theorem besselYr_neg_of_lt (hν : 0 ≤ ν) {x : ℝ} (hx : 0 < x) (hxy : x < besselYZero ν 1) :
    besselYr ν x < 0 := by
  have hnz : ∀ y, 0 < y → y < besselYZero ν 1 → besselYr ν y ≠ 0 := by
    intro y hy hyj h
    obtain ⟨m, hm, rfl⟩ := (dlmf_10_21_i_Y hν).2.2 y hy ((besselY_ofReal_eq_zero_iff hy).2 h)
    exact absurd (besselYZero_one_le hν hm) (not_le.2 hyj)
  obtain ⟨a, ⟨ha0, hax⟩, ha⟩ : ∃ a, a ∈ Ioo 0 x ∧ besselYr ν a < 0 :=
    ((Filter.eventually_mem_set.2 (Ioo_mem_nhdsGT hx)).and (eventually_besselYr_neg hν)).exists
  by_contra hle
  push Not at hle
  have hcont : ContinuousOn (besselYr ν) (Icc a x) :=
    (continuousOn_besselYr' ν).mono fun y hy => mem_Ioi.2 (ha0.trans_le hy.1)
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hax.le hcont ⟨ha.le, hle⟩
  exact hnz c (ha0.trans_le hc.1) (lt_of_le_of_lt hc.2 hxy) hc0

theorem tendsto_rpow_succ_mul_besselYr (hν : 0 ≤ ν) :
    Tendsto (fun x => x ^ (ν + 1) * besselYr (ν + 1) x) (𝓝[>] 0)
      (𝓝 (2 ^ (ν + 1) * (-Real.Gamma (ν + 1) / π))) := by
  have h := (tendsto_besselY_re_mul (μ := ν + 1) (by linarith)).const_mul (2 ^ (ν + 1))
  refine h.congr' ?_
  filter_upwards [eventually_pos_nhdsGT] with x hx
  rw [Real.div_rpow hx.le (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : 0 < (2 : ℝ) ^ (ν + 1) := by positivity
  simp only [besselYr]
  field_simp

/-- **`y_{ν,1} < y_{ν+1,1}`**. -/
theorem besselYZero_one_lt (hν : 0 ≤ ν) : besselYZero ν 1 < besselYZero (ν + 1) 1 := by
  set y₁ := besselYZero ν 1
  have hy₁ : 0 < y₁ := ((dlmf_10_21_i_Y hν).1 1 le_rfl).1
  set v := fun x => x ^ (ν + 1) * besselYr (ν + 1) x
  have hv' : ∀ x, 0 < x → HasDerivAt v (x ^ (ν + 1) * besselYr ν x) x := by
    intro x hx
    have h := hasDerivAt_rpow_succ_mul_cylR ν (1 / 2) hx
    simp only [cylR_half] at h
    exact h
  have hanti : StrictAntiOn v (Ioc 0 y₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 y₁)
      (fun x hx => (hv' x hx.1).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ioc] at hx
    rw [(hv' x hx.1).deriv]
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hx.1 _) (besselYr_neg_of_lt hν hx.1 hx.2)
  have hL : 2 ^ (ν + 1) * (-Real.Gamma (ν + 1) / π) < 0 :=
    mul_neg_of_pos_of_neg (by positivity)
      (div_neg_of_neg_of_pos (neg_lt_zero.2 (Real.Gamma_pos_of_pos (by linarith))) Real.pi_pos)
  have hvneg : ∀ x, 0 < x → x ≤ y₁ → v x < 0 := by
    intro x hx hxy
    have hle : v x ≤ 2 ^ (ν + 1) * (-Real.Gamma (ν + 1) / π) := by
      refine ge_of_tendsto (tendsto_rpow_succ_mul_besselYr hν) ?_
      filter_upwards [Ioo_mem_nhdsGT hx] with y hy
      exact (hanti ⟨hy.1, by linarith [hy.2]⟩ ⟨hx, hxy⟩ hy.2).le
    linarith
  by_contra h
  push Not at h
  have hz := ((dlmf_10_21_i_Y (by linarith : (0 : ℝ) ≤ ν + 1)).1 1 le_rfl)
  have hvz : v (besselYZero (ν + 1) 1) = 0 := by
    simp only [v]
    rw [(besselY_ofReal_eq_zero_iff hz.1).1 hz.2, mul_zero]
  exact (hvneg _ hz.1 h).ne hvz

end yneg

/-! ### Counting -/

theorem le_iff_of_strictMono {f : ℕ → ℝ} (hf : StrictMono fun m => f (m + 1)) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) : f i ≤ f j ↔ i ≤ j := by
  obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [hf.le_iff_le]; omega

theorem lt_succ_of_strictMono {f : ℕ → ℝ} (hf : StrictMono fun m => f (m + 1)) {m : ℕ}
    (hm : 1 ≤ m) : f m < f (m + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact hf (Nat.lt_succ_self k)

/-- **Interlacing by counting.** -/
theorem interlace_of {a b : ℕ → ℝ} (ha : StrictMono fun m => a (m + 1))
    (hb : StrictMono fun m => b (m + 1))
    (hA : ∀ m, 1 ≤ m → ∃ k, 1 ≤ k ∧ a m < b k ∧ b k < a (m + 1))
    (hB : ∀ m, 1 ≤ m → ∃ k, 1 ≤ k ∧ b m < a k ∧ a k < b (m + 1))
    (h1 : a 1 < b 1) : ∀ m, 1 ≤ m → a m < b m ∧ b m < a (m + 1) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨h1, ?_⟩
    obtain ⟨k, hk, -, hk2⟩ := hA 1 le_rfl
    exact lt_of_le_of_lt ((le_iff_of_strictMono hb le_rfl hk).2 hk) hk2
  | succ m hm ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · obtain ⟨k, hk, hk1, hk2⟩ := hB m hm
      have hkm : m + 1 ≤ k := by
        by_contra hc
        have := (le_iff_of_strictMono ha hk hm).2 (by omega)
        linarith
      exact lt_of_le_of_lt ((le_iff_of_strictMono ha (by omega) hk).2 hkm) hk2
    · obtain ⟨k, hk, hk1, hk2⟩ := hA (m + 1) (by omega)
      have hkm : m + 1 ≤ k := by
        by_contra hc
        have := (le_iff_of_strictMono hb hk hm).2 (by omega)
        linarith
      exact lt_of_le_of_lt ((le_iff_of_strictMono hb (by omega) hk).2 hkm) hk2

/-! ### 10.21.2 -/

/-- **DLMF 10.21.2**: `j_{ν,1} < j_{ν+1,1} < j_{ν,2} < j_{ν+1,2} < ⋯` and
`y_{ν,1} < y_{ν+1,1} < y_{ν,2} < y_{ν+1,2} < ⋯` (`ν ≥ 0`). -/
theorem dlmf_10_21_2 {ν : ℝ} (hν : 0 ≤ ν) :
    (∀ m : ℕ, 1 ≤ m → besselJZero ν m < besselJZero (ν + 1) m ∧
      besselJZero (ν + 1) m < besselJZero ν (m + 1)) ∧
    (∀ m : ℕ, 1 ≤ m → besselYZero ν m < besselYZero (ν + 1) m ∧
      besselYZero (ν + 1) m < besselYZero ν (m + 1)) := by
  have hν1 : 0 ≤ ν + 1 := by linarith
  obtain ⟨Ja, Jam, Jaz⟩ := dlmf_10_21_i_J hν
  obtain ⟨Jb, Jbm, Jbz⟩ := dlmf_10_21_i_J hν1
  obtain ⟨Ya, Yam, Yaz⟩ := dlmf_10_21_i_Y hν
  obtain ⟨Yb, Ybm, Ybz⟩ := dlmf_10_21_i_Y hν1
  constructor
  · refine interlace_of Jam Jbm (fun m hm => ?_) (fun m hm => ?_) ?_
    · obtain ⟨c, hc, h0⟩ := exists_cylR_succ_zero_between ν 0 (Ja m hm).1
        (lt_succ_of_strictMono Jam hm)
        ((cylR_zero_eq_zero_iff ν (Ja m hm).1).2 (Ja m hm).2)
        ((cylR_zero_eq_zero_iff ν (Ja (m + 1) (by omega)).1).2 (Ja (m + 1) (by omega)).2)
      have hc0 : 0 < c := (Ja m hm).1.trans hc.1
      obtain ⟨k, hk, rfl⟩ := Jbz c hc0 ((cylR_zero_eq_zero_iff (ν + 1) hc0).1 h0)
      exact ⟨k, hk, hc.1, hc.2⟩
    · obtain ⟨c, hc, h0⟩ := exists_cylR_zero_between ν 0 (Jb m hm).1
        (lt_succ_of_strictMono Jbm hm)
        ((cylR_zero_eq_zero_iff (ν + 1) (Jb m hm).1).2 (Jb m hm).2)
        ((cylR_zero_eq_zero_iff (ν + 1) (Jb (m + 1) (by omega)).1).2 (Jb (m + 1) (by omega)).2)
      have hc0 : 0 < c := (Jb m hm).1.trans hc.1
      obtain ⟨k, hk, rfl⟩ := Jaz c hc0 ((cylR_zero_eq_zero_iff ν hc0).1 h0)
      exact ⟨k, hk, hc.1, hc.2⟩
    · obtain ⟨c, hc, h0⟩ := exists_besselJr_zero_before hν (Jb 1 le_rfl).1
        ((cylR_zero_eq_zero_iff (ν + 1) (Jb 1 le_rfl).1).2 (Jb 1 le_rfl).2)
      obtain ⟨k, hk, rfl⟩ := Jaz c hc.1 ((cylR_zero_eq_zero_iff ν hc.1).1 h0)
      exact lt_of_le_of_lt ((le_iff_of_strictMono Jam le_rfl hk).2 hk) hc.2
  · refine interlace_of Yam Ybm (fun m hm => ?_) (fun m hm => ?_) (besselYZero_one_lt hν)
    · obtain ⟨c, hc, h0⟩ := exists_cylR_succ_zero_between ν (1 / 2) (Ya m hm).1
        (lt_succ_of_strictMono Yam hm)
        ((cylR_half_eq_zero_iff ν (Ya m hm).1).2 (Ya m hm).2)
        ((cylR_half_eq_zero_iff ν (Ya (m + 1) (by omega)).1).2 (Ya (m + 1) (by omega)).2)
      have hc0 : 0 < c := (Ya m hm).1.trans hc.1
      obtain ⟨k, hk, rfl⟩ := Ybz c hc0 ((cylR_half_eq_zero_iff (ν + 1) hc0).1 h0)
      exact ⟨k, hk, hc.1, hc.2⟩
    · obtain ⟨c, hc, h0⟩ := exists_cylR_zero_between ν (1 / 2) (Yb m hm).1
        (lt_succ_of_strictMono Ybm hm)
        ((cylR_half_eq_zero_iff (ν + 1) (Yb m hm).1).2 (Yb m hm).2)
        ((cylR_half_eq_zero_iff (ν + 1) (Yb (m + 1) (by omega)).1).2 (Yb (m + 1) (by omega)).2)
      have hc0 : 0 < c := (Yb m hm).1.trans hc.1
      obtain ⟨k, hk, rfl⟩ := Yaz c hc0 ((cylR_half_eq_zero_iff ν hc0).1 h0)
      exact ⟨k, hk, hc.1, hc.2⟩

end Azurite.DLMF
