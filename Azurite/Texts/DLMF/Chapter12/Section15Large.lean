/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section15
public import Azurite.Texts.DLMF.Chapter12.Section3
public import Azurite.Texts.DLMF.Chapter9.Section9Real
public import Azurite.Texts.DLMF.Chapter9.Section11
public import Azurite.Texts.DLMF.Chapter10.Section15Half
public import Azurite.Texts.DLMF.Chapter2.Section7LG
public import Azurite.Texts.DLMF.Chapter2.Section7LGExample

@[expose] public section

/-!
# DLMF §12.15: Generalized parabolic cylinder functions — the recessive solution for large `x`

12.15.1 for real `λ > 0`, `ν` and `x > 0`, by the Liouville–Green theorem 2.7.22 (Faierman's paper was not available).

* `dlmf_12_15_1_asymptotic`: with `f(x) = x^λ/λ² − ν − 1/λ` there is a solution on `(0, ∞)` equal to `f^{−¼}exp(−∫f^{½})(1 + O(x^{−½λ−1}))`.
* `dlmf_12_15_1_asymptotic_explicit`: for `λ > 2` it is `x^{−¼λ}exp(−2x^{½λ+1}/(λ(λ+2)))(1 + O(x^{1−½λ}))`, whatever `ν` is.
* `dlmf_12_15_1_recessive_unique`: the solutions that tend to `0` are multiples of one of them.
* `dlmf_12_15_1_recessive_sign`: beyond the turning point `f = 0` such a solution has no zero, and its modulus decreases; for `ν ≤ −1/λ` this holds on all of `(0, ∞)`.
* `dlmf_12_15_1_recessive_two`, `dlmf_12_15_1_recessive_one`: they are the multiples of `U(−ν − ½, x)` for `λ = 2`, and of `Ai(x − ν − 1)` for `λ = 1`.
-/

open Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- 12.15.1 on `D ⊆ (0, ∞)` with its derivative: `w₁ = w′`, `w″ = (x^λ/λ² − κ)w`. -/
def IsGWR (D : Set ℝ) (L κ : ℝ) (w w₁ : ℝ → ℝ) : Prop := ∀ x ∈ D, HasDerivAt w (w₁ x) x ∧ HasDerivAt w₁ ((x ^ L / L ^ 2 - κ) * w x) x

theorem IsGWR.comb {D : Set ℝ} {L κ : ℝ} {u u₁ v v₁ : ℝ → ℝ} (hu : IsGWR D L κ u u₁) (hv : IsGWR D L κ v v₁) (A B : ℝ) :
    IsGWR D L κ (fun x => A * u x + B * v x) (fun x => A * u₁ x + B * v₁ x) := fun x hx =>
  ⟨((hu x hx).1.const_mul A).add ((hv x hx).1.const_mul B), (((hu x hx).2.const_mul A).add ((hv x hx).2.const_mul B)).congr_deriv (by ring)⟩

theorem IsGWR.mono {D D' : Set ℝ} {L κ : ℝ} {u u₁ : ℝ → ℝ} (hu : IsGWR D L κ u u₁) (h : D' ⊆ D) : IsGWR D' L κ u u₁ := fun x hx => hu x (h hx)

theorem IsGWR.wronskian_const {b L κ : ℝ} {u u₁ v v₁ : ℝ → ℝ} (hu : IsGWR (Ioi b) L κ u u₁) (hv : IsGWR (Ioi b) L κ v v₁) {x y : ℝ} (hx : b < x)
    (hy : b < y) : u x * v₁ x - u₁ x * v x = u y * v₁ y - u₁ y * v y := by
  have hd : ∀ x ∈ Ioi b, HasDerivAt (fun x => u x * v₁ x - u₁ x * v x) 0 x := fun x hx =>
    (((hu x hx).1.mul (hv x hx).2).sub ((hu x hx).2.mul (hv x hx).1)).congr_deriv (by ring)
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hd x hx).deriv) hx hy

/-- Two real solutions on `(0, ∞)` with Wronskian `1`. -/
theorem exists_gwr_basis {L : ℝ} (hL : 0 < L) (κ : ℝ) : ∃ u u₁ v v₁ : ℝ → ℝ, IsGWR (Ioi 0) L κ u u₁ ∧ IsGWR (Ioi 0) L κ v v₁ ∧
    ∀ x, 0 < x → u x * v₁ x - u₁ x * v x = 1 := by
  have key {s : ℕ} (hs : s ≤ 1) : IsGWR (Ioi 0) L κ (fun x => (gw L κ s x).re) (fun x => (gwD L κ s x).re) := fun x hx => by
    obtain ⟨h1, h2⟩ := isGW_gw hL (κ : ℂ) hs (x : ℂ) (ofReal_mem_slitPlane hx)
    refine ⟨h1.real_of_complex, h2.real_of_complex.congr_deriv ?_⟩
    rw [← Complex.ofReal_cpow (le_of_lt hx), show (((x ^ L : ℝ) : ℂ) / (L : ℂ) ^ 2 - κ) = ((x ^ L / L ^ 2 - κ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  have h0 := key (s := 0) (by norm_num)
  have h1 := key (s := 1) le_rfl
  refine ⟨_, _, _, _, h0, h1, fun x hx => ?_⟩
  -- the limit at `0`
  have hlim : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝[Complex.slitPlane] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with y hy using ofReal_mem_slitPlane hy
  have re {g : ℂ → ℂ} {a : ℂ} (h : Tendsto g (𝓝[Complex.slitPlane] 0) (𝓝 a)) : Tendsto (fun x : ℝ => (g x).re) (𝓝[>] 0) (𝓝 a.re) :=
    (Complex.continuous_re.tendsto a).comp (h.comp hlim)
  obtain ⟨a, b⟩ := gw_tendsto_zero hL (κ : ℂ) (s := 0) (by norm_num)
  obtain ⟨c, d⟩ := gw_tendsto_zero hL (κ : ℂ) (s := 1) le_rfl
  have h := ((re a).mul (re d)).sub ((re b).mul (re c))
  simp only [↓reduceIte, one_ne_zero, Complex.one_re, Complex.zero_re, mul_one, mul_zero, sub_zero] at h
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h
  filter_upwards [self_mem_nhdsWithin] with y hy using h0.wronskian_const h1 hx hy

/-- A solution on `(b, ∞)`, `b ≥ 0`, extends to `(0, ∞)`. -/
theorem IsGWR.extend {b L κ : ℝ} (hb : 0 ≤ b) (hL : 0 < L) {w w₁ : ℝ → ℝ} (hw : IsGWR (Ioi b) L κ w w₁) :
    ∃ W W₁ : ℝ → ℝ, IsGWR (Ioi 0) L κ W W₁ ∧ ∀ x, b < x → W x = w x ∧ W₁ x = w₁ x := by
  obtain ⟨u, u₁, v, v₁, hu, hv, hW⟩ := exists_gwr_basis hL κ
  have hs : Ioi b ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hb
  refine ⟨_, _, hu.comb hv (w (b + 1) * v₁ (b + 1) - w₁ (b + 1) * v (b + 1)) (-(w (b + 1) * u₁ (b + 1) - w₁ (b + 1) * u (b + 1))), fun x hx => ?_⟩
  have h1 := hw.wronskian_const (hv.mono hs) hx (show b < b + 1 by linarith)
  have h2 := hw.wronskian_const (hu.mono hs) hx (show b < b + 1 by linarith)
  have h3 := hW x (hb.trans_lt hx)
  rw [← h1, ← h2]
  exact ⟨by linear_combination w x * h3, by linear_combination w₁ x * h3⟩

/-- A solution with a double zero vanishes. -/
theorem IsGWR.eq_zero {L κ : ℝ} (hL : 0 < L) {w w₁ : ℝ → ℝ} (hw : IsGWR (Ioi 0) L κ w w₁) {y : ℝ} (hy : 0 < y) (h0 : w y = 0) (h1 : w₁ y = 0) :
    ∀ x, 0 < x → w x = 0 := fun x hx => by
  obtain ⟨u, u₁, v, v₁, hu, hv, hW⟩ := exists_gwr_basis hL κ
  have a := hw.wronskian_const hv hx hy
  have b := hw.wronskian_const hu hx hy
  rw [h0, h1] at a b
  linear_combination -w x * hW x hx + u x * a - v x * b

/-! ### Recessive solutions -/

/-- Beyond the turning point a solution that tends to `0` satisfies `ww′ ≤ 0`. -/
theorem IsGWR.mul_deriv_nonpos {b L κ : ℝ} {w w₁ : ℝ → ℝ} (hw : IsGWR (Ioi b) L κ w w₁) (hf : ∀ x, b < x → 0 ≤ x ^ L / L ^ 2 - κ)
    (h0 : Tendsto w atTop (𝓝 0)) {x : ℝ} (hx : b < x) : w x * w₁ x ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hm : MonotoneOn (fun x => w x * w₁ x) (Ioi b) := by
    have hd : ∀ x ∈ Ioi b, HasDerivAt (fun x => w x * w₁ x) (w₁ x ^ 2 + (x ^ L / L ^ 2 - κ) * w x ^ 2) x := fun x hx =>
      ((hw x hx).1.mul (hw x hx).2).congr_deriv (by ring)
    refine monotoneOn_of_deriv_nonneg (convex_Ioi b) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    have hx' := interior_subset hx
    rw [(hd x hx').deriv]
    have := mul_nonneg (hf x hx') (sq_nonneg (w x))
    positivity
  have hd2 : ∀ y ∈ Ioi b, HasDerivAt (fun y => w y ^ 2 - 2 * (w x * w₁ x) * y) (2 * (w y * w₁ y) - 2 * (w x * w₁ x)) y := fun y hy => by
    have h := ((hw y hy).1.pow 2).sub ((hasDerivAt_id y).const_mul (2 * (w x * w₁ x)))
    refine h.congr_deriv ?_
    push_cast; ring
  have hm2 : MonotoneOn (fun y => w y ^ 2 - 2 * (w x * w₁ x) * y) (Ici x) := by
    have hsub : Ici x ⊆ Ioi b := fun y hy => lt_of_lt_of_le hx hy
    refine monotoneOn_of_deriv_nonneg (convex_Ici x) (fun y hy => (hd2 y (hsub hy)).continuousAt.continuousWithinAt)
      (fun y hy => (hd2 y (hsub (interior_subset hy))).differentiableAt.differentiableWithinAt) fun y hy => ?_
    have hy' := interior_subset hy
    rw [(hd2 y (hsub hy')).deriv]
    have := hm hx (hsub hy') hy'
    dsimp only at this; linarith
  have hlim : Tendsto (fun y => w y ^ 2) atTop (𝓝 0) := by simpa using h0.pow 2
  have hev : ∀ᶠ y in atTop, w y ^ 2 < 1 := hlim.eventually_lt_const one_pos
  obtain ⟨y, hy1, hy2, hy3⟩ := (hev.and ((eventually_ge_atTop x).and (eventually_ge_atTop (x + 1 / (2 * (w x * w₁ x)))))).exists
  have := hm2 self_mem_Ici hy2 hy2
  dsimp only at this
  have h2 : 1 ≤ 2 * (w x * w₁ x) * (y - x) := by
    have h3 : 1 / (2 * (w x * w₁ x)) ≤ y - x := by linarith
    rwa [div_le_iff₀' (by positivity)] at h3
  nlinarith [sq_nonneg (w x)]

/-- A solution that tends to `0` and has a zero beyond the turning point vanishes. -/
theorem IsGWR.eq_zero_of_zero {b L κ : ℝ} (hb : 0 ≤ b) (hL : 0 < L) {w w₁ : ℝ → ℝ} (hw : IsGWR (Ioi 0) L κ w w₁) (hf : ∀ x, b < x → 0 ≤ x ^ L / L ^ 2 - κ)
    (h0 : Tendsto w atTop (𝓝 0)) {y : ℝ} (hy : b < y) (hwy : w y = 0) : ∀ x, 0 < x → w x = 0 := by
  have hw' := hw.mono (Ioi_subset_Ioi hb)
  have hsub : Ici y ⊆ Ioi b := fun x hx => lt_of_lt_of_le hy hx
  have hd : ∀ x ∈ Ioi b, HasDerivAt (fun x => w x ^ 2) (2 * (w x * w₁ x)) x := fun x hx =>
    ((hw' x hx).1.pow 2).congr_deriv (by push_cast; ring)
  have ha : AntitoneOn (fun x => w x ^ 2) (Ici y) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici y) (fun x hx => (hd x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(hd x (hsub (interior_subset hx))).deriv]
    have := hw'.mul_deriv_nonpos hf h0 (hsub (interior_subset hx))
    linarith
  have hz : ∀ x, y ≤ x → w x = 0 := fun x hx => by
    have := ha self_mem_Ici hx hx
    dsimp only at this
    rw [hwy] at this
    nlinarith [sq_nonneg (w x)]
  have hy0 : 0 < y := hb.trans_lt hy
  refine hw.eq_zero hL (y := y + 1) (by linarith) (hz _ (by linarith)) ?_
  have he : w =ᶠ[𝓝 (y + 1)] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds (show y < y + 1 by linarith)] with x hx using hz x (le_of_lt hx)
  have h1 := (hw (y + 1) (by simp only [mem_Ioi]; linarith)).1.deriv
  rw [he.deriv_eq, deriv_const] at h1
  exact h1.symm

/-- Beyond some point `x^λ/λ² − c ≥ x^λ/(2λ²)`. -/
theorem gw_turning {L : ℝ} (hL : 0 < L) (c : ℝ) : ∃ a : ℝ, 1 ≤ a ∧ ∀ x, a < x → x ^ L / (2 * L ^ 2) ≤ x ^ L / L ^ 2 - c := by
  have h : Tendsto (fun x : ℝ => x ^ L / (2 * L ^ 2)) atTop atTop := (tendsto_rpow_atTop hL).atTop_div_const (by positivity)
  obtain ⟨a, ha⟩ := eventually_atTop.1 (h.eventually_ge_atTop c)
  refine ⟨max 1 a, le_max_left _ _, fun x hx => ?_⟩
  have := ha x ((le_max_right _ _).trans hx.le)
  have e : x ^ L / L ^ 2 = x ^ L / (2 * L ^ 2) + x ^ L / (2 * L ^ 2) := by field_simp; ring
  linarith

/-- **§12.15**: the solutions of 12.15.1 on `(0, ∞)` that tend to `0` as `x → ∞` are multiples of any nonzero one of them. -/
theorem dlmf_12_15_1_recessive_unique {L ν : ℝ} (hL : 0 < L) {u u₁ v v₁ : ℝ → ℝ} (hu : IsGWR (Ioi 0) L (ν + 1 / L) u u₁) (hv : IsGWR (Ioi 0) L (ν + 1 / L) v v₁)
    (hu0 : Tendsto u atTop (𝓝 0)) (hv0 : Tendsto v atTop (𝓝 0)) (hne : ∃ x, 0 < x ∧ u x ≠ 0) : ∃ C : ℝ, ∀ x, 0 < x → v x = C * u x := by
  obtain ⟨a, ha1, ha⟩ := gw_turning hL (ν + 1 / L)
  have hf : ∀ x, a < x → 0 ≤ x ^ L / L ^ 2 - (ν + 1 / L) := fun x hx =>
    (by have : 0 < x := by linarith
        positivity : (0 : ℝ) ≤ x ^ L / (2 * L ^ 2)).trans (ha x hx)
  have hux : u (a + 1) ≠ 0 := fun h => by
    obtain ⟨x, hx, hx'⟩ := hne
    exact hx' (hu.eq_zero_of_zero (by linarith) hL hf hu0 (show a < a + 1 by linarith) h x hx)
  have hlim : Tendsto (fun x => -(v (a + 1) / u (a + 1)) * u x + 1 * v x) atTop (𝓝 0) := by
    simpa using (hu0.const_mul (-(v (a + 1) / u (a + 1)))).add (hv0.const_mul 1)
  have h := (hu.comb hv (-(v (a + 1) / u (a + 1))) 1).eq_zero_of_zero (by linarith) hL hf hlim (show a < a + 1 by linarith) (by field_simp; ring)
  exact ⟨v (a + 1) / u (a + 1), fun x hx => by linarith [h x hx]⟩

/-- **§12.15**: a nonzero solution that tends to `0` has no zero beyond the turning point `b` (`x^λ/λ² ≥ ν + 1/λ` for `x > b ≥ 0`), and there `|w|` decreases. For `ν ≤ −1/λ` one may take `b = 0`. -/
theorem dlmf_12_15_1_recessive_sign {L ν b : ℝ} (hL : 0 < L) (hb : 0 ≤ b) (hf : ∀ x, b < x → ν + 1 / L ≤ x ^ L / L ^ 2) {w w₁ : ℝ → ℝ}
    (hw : IsGWR (Ioi 0) L (ν + 1 / L) w w₁) (h0 : Tendsto w atTop (𝓝 0)) (hne : ∃ x, 0 < x ∧ w x ≠ 0) :
    (∀ x, b < x → w x ≠ 0) ∧ StrictAntiOn (fun x => |w x|) (Ioi b) := by
  have hf' : ∀ x, b < x → 0 ≤ x ^ L / L ^ 2 - (ν + 1 / L) := fun x hx => by linarith [hf x hx]
  have hnz : ∀ x, b < x → w x ≠ 0 := fun x hx h => by
    obtain ⟨y, hy, hy'⟩ := hne
    exact hy' (hw.eq_zero_of_zero hb hL hf' h0 hx h y hy)
  refine ⟨hnz, ?_⟩
  have hw' := hw.mono (Ioi_subset_Ioi hb)
  have hd : ∀ x ∈ Ioi b, HasDerivAt (fun x => w x ^ 2) (2 * (w x * w₁ x)) x := fun x hx =>
    ((hw' x hx).1.pow 2).congr_deriv (by push_cast; ring)
  have hd2 : ∀ x ∈ Ioi b, HasDerivAt (fun x => w x * w₁ x) (w₁ x ^ 2 + (x ^ L / L ^ 2 - (ν + 1 / L)) * w x ^ 2) x := fun x hx =>
    ((hw' x hx).1.mul (hw' x hx).2).congr_deriv (by ring)
  -- `ww′ < 0`: it is nondecreasing and `≤ 0`, so a zero would make `w²` constant from there on
  have hneg : ∀ x, b < x → w x * w₁ x < 0 := fun x hx => by
    refine lt_of_le_of_ne (hw'.mul_deriv_nonpos hf' h0 hx) fun he => ?_
    have hm : MonotoneOn (fun x => w x * w₁ x) (Ioi b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioi b) (fun x hx => (hd2 x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hd2 x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [(hd2 x (interior_subset hx)).deriv]
      have := mul_nonneg (hf' x (interior_subset hx)) (sq_nonneg (w x))
      positivity
    have hz : ∀ y, x < y → w y * w₁ y = 0 := fun y hy =>
      le_antisymm (hw'.mul_deriv_nonpos hf' h0 (hx.trans hy)) (he ▸ hm hx (hx.trans hy) hy.le)
    have hc : ∀ y, x < y → w y ^ 2 = w (x + 1) ^ 2 := fun y hy =>
      isOpen_Ioi.is_const_of_deriv_eq_zero (s := Ioi x) isPreconnected_Ioi (fun z hz' => (hd z (hx.trans hz')).differentiableAt.differentiableWithinAt)
        (fun z hz' => by rw [(hd z (hx.trans hz')).deriv, hz z hz', mul_zero]; rfl) hy (show x < x + 1 by linarith)
    have hlim : Tendsto (fun y => w y ^ 2) atTop (𝓝 0) := by simpa using h0.pow 2
    have h2 := tendsto_nhds_unique (tendsto_const_nhds.congr' (by filter_upwards [eventually_gt_atTop x] with y hy using (hc y hy).symm)) hlim
    exact hnz (x + 1) (by linarith) (pow_eq_zero_iff two_ne_zero |>.1 h2)
  have hsq : StrictAntiOn (fun x => w x ^ 2) (Ioi b) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi b) (fun x hx => (hd x hx).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [(hd x (interior_subset hx)).deriv]
    have := hneg x (interior_subset hx)
    linarith
  exact fun x hx y hy hxy => sq_lt_sq.1 (hsq hx hy hxy)

/-! ### The Liouville–Green approximation -/

/-- `f(x) = x^λ/λ² − c`. -/
noncomputable def gwF (L c x : ℝ) : ℝ := x ^ L / L ^ 2 - c

theorem hasDerivAt_gwF {L : ℝ} (hL : 0 < L) (c : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (gwF L c) (x ^ (L - 1) / L) x :=
  (((Real.hasDerivAt_rpow_const (p := L) (Or.inl hx.ne')).div_const (L ^ 2)).sub_const c).congr_deriv (by field_simp)

/-- The integrand of the error-control function of 2.7.22: `|F′| ≤ K(x^{−½λ−2} + |g|x^{−½λ})`. -/
theorem gwControl_bound {L : ℝ} (hL : 0 < L) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (c g a : ℝ), 1 ≤ a → (∀ x, a < x → x ^ L / (2 * L ^ 2) ≤ gwF L c x) →
    ∀ x, a < x → |lgControl (gwF L c) (fun _ => g) x| ≤ K * (x ^ (-(L / 2) - 2) + |g| * x ^ (-(L / 2))) := by
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = 1 / (2 * L ^ 2) := ⟨_, rfl⟩
  have hc0 : 0 < c₀ := by rw [hc₀]; positivity
  refine ⟨5 / 16 * (1 / L ^ 2 * c₀ ^ (-(5 / 2) : ℝ)) + 1 / 4 * (|L - 1| / L * c₀ ^ (-(3 / 2) : ℝ)) + c₀ ^ (-(1 / 2) : ℝ), by positivity, fun c g a ha hf x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hpos : ∀ y, a < y → 0 < gwF L c y := fun y hy => by
    have : 0 < y := by linarith
    exact lt_of_lt_of_le (by positivity) (hf y hy)
  set φ1 : ℝ → ℝ := fun y => y ^ (L - 1) / L * (-(1 / 4 : ℝ)) * gwF L c y ^ (-(1 / 4 : ℝ) - 1) with hφ1
  have hφ : ∀ y, a < y → HasDerivAt (lgPhi (gwF L c)) (φ1 y) y := fun y hy =>
    (hasDerivAt_gwF hL c (by linarith)).rpow_const (Or.inl (hpos y hy).ne')
  have hev : deriv (lgPhi (gwF L c)) =ᶠ[𝓝 x] φ1 := Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => (hφ y hy).deriv
  have hφ2 := ((((Real.hasDerivAt_rpow_const (p := L - 1) (Or.inl hx0.ne')).div_const L).mul_const (-(1 / 4 : ℝ))).mul
    ((hasDerivAt_gwF hL c hx0).rpow_const (p := -(1 / 4 : ℝ) - 1) (Or.inl (hpos x hx).ne')))
  have hdd : deriv (deriv (lgPhi (gwF L c))) x = _ := hev.deriv_eq.trans hφ2.deriv
  obtain ⟨F, hF⟩ : ∃ F, F = gwF L c x := ⟨_, rfl⟩
  have hFpos : 0 < F := hF ▸ hpos x hx
  have hFx : c₀ * x ^ L ≤ F := by
    have := hf x hx
    rw [hF, hc₀, one_div_mul_eq_div]; exact this
  have hA : F ^ (-(1 / 4 : ℝ)) * F ^ (-(1 / 4 : ℝ) - 1) = F ^ (-(3 / 2) : ℝ) := by rw [← Real.rpow_add hFpos]; norm_num
  have hB : F ^ (-(1 / 4 : ℝ)) * F ^ (-(1 / 4 : ℝ) - 1 - 1) = F ^ (-(5 / 2) : ℝ) := by rw [← Real.rpow_add hFpos]; norm_num
  have hC : g / Real.sqrt F = g * F ^ (-(1 / 2) : ℝ) := by rw [Real.sqrt_eq_rpow, Real.rpow_neg hFpos.le]; rfl
  have hval : lgControl (gwF L c) (fun _ => g) x = 5 / 16 * (x ^ (L - 1) / L) ^ 2 * F ^ (-(5 / 2) : ℝ) -
      1 / 4 * ((L - 1) * x ^ (L - 1 - 1) / L) * F ^ (-(3 / 2) : ℝ) - g * F ^ (-(1 / 2) : ℝ) := by
    rw [lgControl, hdd, ← hF, hC, ← hA, ← hB]
    simp only [lgPhi]
    rw [← hF]; ring
  -- powers of `F` against powers of `x`
  have hpw {r : ℝ} (hr : 0 < r) : F ^ (-r) ≤ c₀ ^ (-r) * x ^ (L * -r) := by
    rw [Real.rpow_mul hx0.le, ← Real.mul_rpow hc0.le (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hFx (by linarith)
  have t1 : (x ^ (L - 1) / L) ^ 2 * F ^ (-(5 / 2) : ℝ) ≤ 1 / L ^ 2 * c₀ ^ (-(5 / 2) : ℝ) * x ^ (-(L / 2) - 2) := by
    calc _ ≤ (x ^ (L - 1) / L) ^ 2 * (c₀ ^ (-(5 / 2) : ℝ) * x ^ (L * -(5 / 2))) := by gcongr; exact hpw (by norm_num)
      _ = 1 / L ^ 2 * c₀ ^ (-(5 / 2) : ℝ) * ((x ^ (L - 1)) ^ 2 * x ^ (L * -(5 / 2))) := by ring
      _ = _ := by
        have e : (x ^ (L - 1)) ^ 2 = x ^ ((L - 1) * 2) := by rw [Real.rpow_mul hx0.le, Real.rpow_two]
        rw [e, ← Real.rpow_add hx0]; congr 2; ring
  have t2 : |(L - 1) * x ^ (L - 1 - 1) / L| * F ^ (-(3 / 2) : ℝ) ≤ |L - 1| / L * c₀ ^ (-(3 / 2) : ℝ) * x ^ (-(L / 2) - 2) := by
    rw [abs_div, abs_mul, abs_of_pos hL, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
    calc _ ≤ |L - 1| * x ^ (L - 1 - 1) / L * (c₀ ^ (-(3 / 2) : ℝ) * x ^ (L * -(3 / 2))) := by gcongr; exact hpw (by norm_num)
      _ = |L - 1| / L * c₀ ^ (-(3 / 2) : ℝ) * (x ^ (L - 1 - 1) * x ^ (L * -(3 / 2))) := by ring
      _ = _ := by rw [← Real.rpow_add hx0]; congr 2; ring
  have t3 : |g * F ^ (-(1 / 2) : ℝ)| ≤ c₀ ^ (-(1 / 2) : ℝ) * (|g| * x ^ (-(L / 2))) := by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hFpos _)]
    calc _ ≤ |g| * (c₀ ^ (-(1 / 2) : ℝ) * x ^ (L * -(1 / 2))) := by gcongr; exact hpw (by norm_num)
      _ = _ := by rw [show L * -(1 / 2) = -(L / 2) by ring]; ring
  have hX := Real.rpow_pos_of_pos hx0 (-(L / 2) - 2)
  have hY : 0 ≤ |g| * x ^ (-(L / 2)) := by positivity
  have p1 : 0 ≤ 1 / L ^ 2 * c₀ ^ (-(5 / 2) : ℝ) := by positivity
  have p2 : 0 ≤ |L - 1| / L * c₀ ^ (-(3 / 2) : ℝ) := by positivity
  have p3 : 0 ≤ c₀ ^ (-(1 / 2) : ℝ) := by positivity
  have hF3 : |1 / 4 * ((L - 1) * x ^ (L - 1 - 1) / L) * F ^ (-(3 / 2) : ℝ)| = 1 / 4 * (|(L - 1) * x ^ (L - 1 - 1) / L| * F ^ (-(3 / 2) : ℝ)) := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hFpos _), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; ring
  have hF5 : |5 / 16 * (x ^ (L - 1) / L) ^ 2 * F ^ (-(5 / 2) : ℝ)| = 5 / 16 * ((x ^ (L - 1) / L) ^ 2 * F ^ (-(5 / 2) : ℝ)) := by
    rw [abs_of_nonneg (by positivity)]; ring
  rw [hval]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  rw [hF3, hF5]
  nlinarith [mul_nonneg p1 hY, mul_nonneg p2 hY, mul_nonneg p3 hX.le]

theorem exp_sub_one_le_mul {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) : Real.exp t - 1 ≤ t * Real.exp T := by
  have h1 := Real.add_one_le_exp (-t)
  have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 := Real.exp_le_exp.2 hT
  have h4 := Real.exp_pos t
  nlinarith

/-- **The Liouville–Green solution**: `w″ = (x^λ/λ² − κ)w` split as `f = x^λ/λ² − c`, `g = c − κ`; either `c = κ`, or `λ > 2` and `c` is free. -/
theorem gw_LG {L : ℝ} (hL : 0 < L) {c κ : ℝ} (hc : c = κ ∨ 2 < L) : ∃ a C : ℝ, 1 ≤ a ∧ 0 ≤ C ∧ (∀ x, a < x → x ^ L / (2 * L ^ 2) ≤ gwF L c x) ∧
    ∀ ξ : ℝ → ℝ, (∀ x, a < x → HasDerivAt ξ (Real.sqrt (gwF L c x)) x) → ∃ ε : ℝ → ℝ,
      IsLGSolution (Ioi a) (gwF L c) (fun _ => c - κ) (fun x => lgPhi (gwF L c) x * Real.exp (-ξ x) * (1 + ε x)) ∧
      ∀ x, a < x → |ε x| ≤ C * (x ^ (-(L / 2) - 1) + |c - κ| * x ^ (1 - L / 2)) := by
  obtain ⟨K, hK, hKb⟩ := gwControl_bound hL
  obtain ⟨a, ha1, ha⟩ := gw_turning hL c
  obtain ⟨g, hg⟩ : ∃ g, g = c - κ := ⟨_, rfl⟩
  have hgL : g = 0 ∨ 2 < L := hc.imp_left fun h => by rw [hg, h, sub_self]
  rw [← hg]
  obtain ⟨M, hM⟩ : ∃ M, M = K * (1 + 1 / |L / 2 - 1|) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  refine ⟨a, M * Real.exp (M * (1 + |g|)), ha1, by positivity, ha, fun ξ hξ => ?_⟩
  have hb := hKb c g a ha1 ha
  have S : LGSetup (Ioi a) (gwF L c) (fun _ => g) ξ := by
    refine ⟨isOpen_Ioi, ordConnected_Ioi, nonempty_Ioi, fun x hx => ?_, ?_, continuousOn_const, hξ⟩
    · have : 0 < x := by have := mem_Ioi.1 hx; linarith
      exact lt_of_lt_of_le (by positivity) (ha x hx)
    · exact ((contDiffOn_id.rpow_const_of_ne fun x hx => by have := mem_Ioi.1 hx; simp only [id]; linarith).div_const _).sub contDiffOn_const
  have hset {x : ℝ} (hx : a < x) : Ioi a ∩ Ici x = Ici x := inter_eq_right.2 fun y hy => lt_of_lt_of_le hx hy
  -- the majorant and its integral
  have hi1 {x : ℝ} (hx : 0 < x) : IntegrableOn (fun t : ℝ => t ^ (-(L / 2) - 2)) (Ioi x) := integrableOn_Ioi_rpow_of_lt (by linarith) hx
  have hi2 {x : ℝ} (hx : 0 < x) : IntegrableOn (fun t : ℝ => |g| * t ^ (-(L / 2))) (Ioi x) := by
    rcases hgL with h | h
    · simp [h]
    · exact (integrableOn_Ioi_rpow_of_lt (by linarith) hx).const_mul _
  have hiB {x : ℝ} (hx : 0 < x) : IntegrableOn (fun t : ℝ => K * (t ^ (-(L / 2) - 2) + |g| * t ^ (-(L / 2)))) (Ici x) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact ((hi1 hx).add (hi2 hx)).const_mul K
  have hV : ∀ x ∈ Ioi a, IntegrableOn (lgControl (gwF L c) (fun _ => g)) (Ioi a ∩ Ici x) := fun x hx => by
    have hx' := mem_Ioi.1 hx
    rw [hset hx']
    refine Integrable.mono' (hiB (by linarith)) ((S.control_cont.mono fun y hy => lt_of_lt_of_le hx' hy).aestronglyMeasurable measurableSet_Ici) ?_
    exact (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht => by rw [Real.norm_eq_abs]; exact hb t (lt_of_lt_of_le hx' ht))
  obtain ⟨ε, hsol, hε⟩ := S.dlmf_2_7_22 hV
  refine ⟨ε, hsol, fun x hx => (hε x hx).2.1.trans ?_⟩
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  obtain ⟨h, hh⟩ : ∃ h, h = x ^ (-(L / 2) - 1) + |g| * x ^ (1 - L / 2) := ⟨_, rfl⟩
  have hp1 := Real.rpow_pos_of_pos hx0 (-(L / 2) - 1)
  have hp2 : 0 ≤ |g| * x ^ (1 - L / 2) := by positivity
  have hVle : lgVarUpper (Ioi a) (gwF L c) (fun _ => g) x ≤ M * h := by
    unfold lgVarUpper
    have h1 := hV x hx
    rw [hset hx] at h1 ⊢
    calc ∫ t in Ici x, |lgControl (gwF L c) (fun _ => g) t| ≤ ∫ t in Ici x, K * (t ^ (-(L / 2) - 2) + |g| * t ^ (-(L / 2))) :=
          setIntegral_mono_on h1.abs (hiB hx0) measurableSet_Ici fun t ht => hb t (lt_of_lt_of_le hx ht)
      _ = K * ((∫ t in Ioi x, t ^ (-(L / 2) - 2)) + ∫ t in Ioi x, |g| * t ^ (-(L / 2))) := by
          rw [integral_Ici_eq_integral_Ioi, integral_const_mul, integral_add (hi1 hx0) (hi2 hx0)]
      _ ≤ M * h := by
          have e1 : ∫ t in Ioi x, t ^ (-(L / 2) - 2) ≤ x ^ (-(L / 2) - 1) := by
            rw [integral_Ioi_rpow_of_lt (by linarith) hx0, show -(L / 2) - 2 + 1 = -(L / 2) - 1 by ring, neg_div, ← div_neg, div_le_iff₀ (by linarith)]
            nlinarith
          have e2 : ∫ t in Ioi x, |g| * t ^ (-(L / 2)) ≤ |g| * x ^ (1 - L / 2) * (1 / |L / 2 - 1|) := by
            rcases hgL with h | h
            · simp [h]
            · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hx0, abs_of_pos (by linarith : 0 < L / 2 - 1),
                show -(L / 2) + 1 = 1 - L / 2 by ring, neg_div, ← div_neg, show -(1 - L / 2) = L / 2 - 1 by ring]
              apply le_of_eq; ring
          have h0 : 0 ≤ 1 / |L / 2 - 1| := by positivity
          rw [hM, hh, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hK
          nlinarith [mul_nonneg hp1.le h0]
  have hh1 : h ≤ 1 + |g| := by
    have h1 : x ^ (-(L / 2) - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    have h2 : |g| * x ^ (1 - L / 2) ≤ |g| := by
      rcases hgL with h | h
      · simp [h]
      · exact mul_le_of_le_one_right (abs_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith))
    linarith
  have hh0 : 0 ≤ h := by rw [hh]; linarith
  have hV0 : 0 ≤ lgVarUpper (Ioi a) (gwF L c) (fun _ => g) x := integral_nonneg fun _ => abs_nonneg _
  have hMh : M * h ≤ M * (1 + |g|) := mul_le_mul_of_nonneg_left hh1 hM0
  rw [← hh]
  calc _ ≤ lgVarUpper (Ioi a) (gwF L c) (fun _ => g) x / 2 * Real.exp (M * (1 + |g|)) := exp_sub_one_le_mul (by linarith) (by linarith)
    _ ≤ M * h * Real.exp (M * (1 + |g|)) := by gcongr; linarith
    _ = _ := by ring

theorem IsLGSolution.isGWR {L c κ a : ℝ} {w : ℝ → ℝ} (h : IsLGSolution (Ioi a) (gwF L c) (fun _ => c - κ) w) : IsGWR (Ioi a) L κ w (deriv w) := fun x hx => by
  obtain ⟨h1, h2⟩ := h
  have h3 : DifferentiableOn ℝ w (Ioi a) := h1.differentiableOn (by norm_num)
  have h4 : ContDiffOn ℝ 1 (deriv w) (Ioi a) := ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).1 (show ContDiffOn ℝ (1 + 1) w (Ioi a) from h1)).2.2
  have h5 := (h4.differentiableOn one_ne_zero x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)
  refine ⟨((h3 x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt, h5.hasDerivAt.congr_deriv ?_⟩
  rw [h2 x hx, gwF]; ring

/-- The Liouville–Green solution tends to `0`. -/
theorem gwLG_tendsto {L c a M : ℝ} (hL : 0 < L) {ξ ε w : ℝ → ℝ} (hξ : ∀ x, a < x → 0 ≤ ξ x) (hε : ∀ x, a < x → |ε x| ≤ M)
    (hw : ∀ x, a < x → w x = lgPhi (gwF L c) x * Real.exp (-ξ x) * (1 + ε x)) : Tendsto w atTop (𝓝 0) := by
  have hF : Tendsto (gwF L c) atTop atTop := tendsto_atTop_add_const_right _ (-c) ((tendsto_rpow_atTop hL).atTop_div_const (by positivity))
  have hφ : Tendsto (lgPhi (gwF L c)) atTop (𝓝 0) := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hF
  have h2 := (hφ.abs).mul_const (1 + M)
  rw [abs_zero, zero_mul] at h2
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [eventually_gt_atTop a] with x hx
  have e1 : Real.exp (-ξ x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hξ x hx])
  have e2 : |1 + ε x| ≤ 1 + M := (abs_add_le _ _).trans (by rw [abs_one]; linarith [hε x hx])
  rw [hw x hx, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc Real.exp (-ξ x) * |1 + ε x| ≤ 1 * (1 + M) := mul_le_mul e1 e2 (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

/-! ### The expansions -/

/-- **§12.15**, asymptotic form of a solution of 12.15.1 for real `λ > 0`, `ν`: with `f(x) = x^λ/λ² − ν − 1/λ`, positive for `x > a`, there is a solution on `(0, ∞)` that
tends to `0` and equals `f(x)^{−¼}exp(−∫_a^x f^{½})(1 + O(x^{−½λ−1}))`. -/
theorem dlmf_12_15_1_asymptotic {L : ℝ} (hL : 0 < L) (ν : ℝ) : ∃ w w₁ : ℝ → ℝ, ∃ a C : ℝ, IsGWR (Ioi 0) L (ν + 1 / L) w w₁ ∧ Tendsto w atTop (𝓝 0) ∧ 1 ≤ a ∧
    (∀ x, a < x → 0 < x ^ L / L ^ 2 - (ν + 1 / L)) ∧
    ∀ x, a < x → |w x / ((x ^ L / L ^ 2 - (ν + 1 / L)) ^ (-(1 / 4 : ℝ)) * Real.exp (-∫ t in a..x, Real.sqrt (t ^ L / L ^ 2 - (ν + 1 / L)))) - 1| ≤
      C * x ^ (-(L / 2) - 1) := by
  obtain ⟨a, C, ha1, hC, ha, H⟩ := gw_LG hL (c := ν + 1 / L) (κ := ν + 1 / L) (Or.inl rfl)
  have hcont : ContinuousOn (fun t => Real.sqrt (gwF L (ν + 1 / L) t)) (Ioi 0) := fun t ht =>
    (Real.continuous_sqrt.continuousAt.comp (hasDerivAt_gwF hL _ ht).continuousAt).continuousWithinAt
  have hsub {x : ℝ} (hx : a < x) : uIcc a x ⊆ Ioi 0 := fun t ht => by
    rw [uIcc_of_le hx.le] at ht; exact lt_of_lt_of_le (by linarith) ht.1
  obtain ⟨ε, hsol, hε⟩ := H (fun x => ∫ t in a..x, Real.sqrt (gwF L (ν + 1 / L) t)) fun x hx =>
    intervalIntegral.integral_hasDerivAt_right ((hcont.mono (hsub hx)).intervalIntegrable)
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi x (by simp only [mem_Ioi]; linarith)) (hcont.continuousAt (Ioi_mem_nhds (by linarith)))
  obtain ⟨W, W₁, hW, hWe⟩ := hsol.isGWR.extend (by linarith) hL
  simp only [sub_self, abs_zero, zero_mul, add_zero] at hε
  have hpos : ∀ x, a < x → 0 < gwF L (ν + 1 / L) x := fun x hx => by
    have : 0 < x := by linarith
    exact lt_of_lt_of_le (by positivity) (ha x hx)
  refine ⟨W, W₁, a, C, hW, ?_, ha1, hpos, fun x hx => ?_⟩
  · refine gwLG_tendsto hL (M := C) (fun x hx => intervalIntegral.integral_nonneg hx.le fun t _ => Real.sqrt_nonneg _) (fun x hx => ?_) fun x hx => (hWe x hx).1
    exact (hε x hx).trans (mul_le_of_le_one_right hC (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)))
  · have h1 : gwF L (ν + 1 / L) x ^ (-(1 / 4 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (hpos x hx) _).ne'
    have e : W x / (gwF L (ν + 1 / L) x ^ (-(1 / 4 : ℝ)) * Real.exp (-∫ t in a..x, Real.sqrt (gwF L (ν + 1 / L) t))) - 1 = ε x := by
      rw [(hWe x hx).1, lgPhi, mul_div_cancel_left₀ _ (mul_ne_zero h1 (Real.exp_pos _).ne')]; ring
    have := hε x hx
    rw [← e] at this
    exact this

/-- **§12.15**, `λ > 2`: whatever `ν` is, there is a solution of 12.15.1 on `(0, ∞)` with `w(x) = x^{−¼λ}exp(−2x^{½λ+1}/(λ(λ+2)))(1 + O(x^{1−½λ}))`. -/
theorem dlmf_12_15_1_asymptotic_explicit {L : ℝ} (hL : 2 < L) (ν : ℝ) : ∃ w w₁ : ℝ → ℝ, ∃ a C : ℝ, IsGWR (Ioi 0) L (ν + 1 / L) w w₁ ∧ Tendsto w atTop (𝓝 0) ∧
    ∀ x, a < x → |w x / (x ^ (-(L / 4)) * Real.exp (-(2 * x ^ (L / 2 + 1) / (L * (L + 2))))) - 1| ≤ C * x ^ (1 - L / 2) := by
  have hL0 : 0 < L := by linarith
  obtain ⟨a, C, ha1, hC, ha, H⟩ := gw_LG hL0 (c := 0) (κ := ν + 1 / L) (Or.inr hL)
  have hf {x : ℝ} : gwF L 0 x = x ^ L / L ^ 2 := by rw [gwF, sub_zero]
  have hsq {x : ℝ} (hx : 0 < x) : Real.sqrt (gwF L 0 x) = x ^ (L / 2) / L := by
    rw [hf, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), div_mul_div_comm, ← Real.rpow_add hx]
    congr 2 <;> ring
  obtain ⟨ε, hsol, hε⟩ := H (fun x => 2 * x ^ (L / 2 + 1) / (L * (L + 2))) fun x hx => by
    have hx0 : 0 < x := by linarith
    rw [hsq hx0]
    refine (((Real.hasDerivAt_rpow_const (p := L / 2 + 1) (Or.inl hx0.ne')).const_mul 2).div_const (L * (L + 2))).congr_deriv ?_
    rw [add_sub_cancel_right]; field_simp
  have hφ {x : ℝ} (hx : 0 < x) : lgPhi (gwF L 0) x = Real.sqrt L * x ^ (-(L / 4)) := by
    rw [lgPhi, hf, Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hx.le, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le, div_eq_mul_inv,
      ← Real.rpow_neg hL0.le, Real.sqrt_eq_rpow, mul_comm]
    congr 2
    · push_cast; ring
    · ring
  obtain ⟨W, W₁, hW, hWe⟩ := hsol.isGWR.extend (by linarith) hL0
  have hs : Real.sqrt L ≠ 0 := (Real.sqrt_pos.2 hL0).ne'
  have hε' : ∀ x, a < x → |ε x| ≤ C * (1 + |0 - (ν + 1 / L)|) * x ^ (1 - L / 2) := fun x hx => by
    refine (hε x hx).trans ?_
    have h1 : x ^ (-(L / 2) - 1) ≤ x ^ (1 - L / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [mul_assoc, add_mul, one_mul]
    gcongr
  have hW0 : Tendsto W atTop (𝓝 0) := by
    refine gwLG_tendsto hL0 (M := C * (1 + |0 - (ν + 1 / L)|)) (fun x hx => ?_) (fun x hx => ?_) fun x hx => (hWe x hx).1
    · have : 0 < x := by linarith
      positivity
    · exact (hε' x hx).trans (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)))
  refine ⟨fun x => (Real.sqrt L)⁻¹ * W x + 0 * W x, fun x => (Real.sqrt L)⁻¹ * W₁ x + 0 * W₁ x, a, C * (1 + |0 - (ν + 1 / L)|), hW.comb hW _ _, ?_, fun x hx => ?_⟩
  · simpa using hW0.const_mul (Real.sqrt L)⁻¹
  · have hx0 : 0 < x := by linarith
    have h1 : x ^ (-(L / 4)) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
    have h2 : Real.exp (-(2 * x ^ (L / 2 + 1) / (L * (L + 2)))) ≠ 0 := (Real.exp_pos _).ne'
    have e : ((Real.sqrt L)⁻¹ * W x + 0 * W x) / (x ^ (-(L / 4)) * Real.exp (-(2 * x ^ (L / 2 + 1) / (L * (L + 2))))) - 1 = ε x := by
      rw [(hWe x hx).1, hφ hx0]; field_simp; ring
    rw [e]; exact hε' x hx

/-! ### `λ = 2` and `λ = 1` -/

/-- **§12.15**, `λ = 2`: the solutions of 12.15.1 on `(0, ∞)` that tend to `0` are the multiples of `U(−ν − ½, x) = D_ν(x)`. -/
theorem dlmf_12_15_1_recessive_two {ν : ℝ} {w w₁ : ℝ → ℝ} (hw : IsGWR (Ioi 0) 2 (ν + 1 / 2) w w₁) (h0 : Tendsto w atTop (𝓝 0)) :
    ∃ C : ℝ, ∀ x, 0 < x → w x = C * pcfUr (-(1 / 2) - ν) x := by
  have hU : IsGWR (Ioi 0) 2 (ν + 1 / 2) (pcfUr (-(1 / 2) - ν)) (pcfUDr (-(1 / 2) - ν)) := fun x _ => by
    obtain ⟨⟨h1, h2⟩, -⟩ := hasDerivAt_pcf_real (-(1 / 2) - ν) x
    refine ⟨h1, h2.congr_deriv ?_⟩
    rw [Real.rpow_two]; ring
  refine dlmf_12_15_1_recessive_unique two_pos hU hw (tendsto_pcfUr_atTop _).1 h0 ?_
  by_contra h
  push Not at h
  have h1 : pcfUDr (-(1 / 2) - ν) 1 = 0 := by
    have he : pcfUr (-(1 / 2) - ν) =ᶠ[𝓝 1] fun _ => 0 := by filter_upwards [Ioi_mem_nhds one_pos] with x hx using h x hx
    rw [← (hU 1 one_pos).1.deriv, he.deriv_eq, deriv_const]
  have := pcf_wronskian_real (-(1 / 2) - ν) 1
  rw [h 1 one_pos, h1, zero_mul, zero_mul, sub_zero] at this
  exact (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 2 / π)).ne this

/-- **§12.15**, `λ = 1`: the solutions of 12.15.1 on `(0, ∞)` that tend to `0` are the multiples of `Ai(x − ν − 1)`. -/
theorem dlmf_12_15_1_recessive_one {ν : ℝ} {w w₁ : ℝ → ℝ} (hw : IsGWR (Ioi 0) 1 (ν + 1 / 1) w w₁) (h0 : Tendsto w atTop (𝓝 0)) :
    ∃ C : ℝ, ∀ x, 0 < x → w x = C * Airy.Ai (x - ν - 1) := by
  have hs (x : ℝ) : HasDerivAt (fun x : ℝ => x - ν - 1) 1 x := ((hasDerivAt_id x).sub_const ν).sub_const 1
  have hA : IsGWR (Ioi 0) 1 (ν + 1 / 1) (fun x => Airy.Ai (x - ν - 1)) (fun x => Airy.AiD (x - ν - 1)) := fun x _ => by
    refine ⟨((Airy.hasDerivAt_Ai _).comp x (hs x)).congr_deriv (mul_one _), ((Airy.hasDerivAt_AiD _).comp x (hs x)).congr_deriv ?_⟩
    rw [Real.rpow_one]; ring
  have ht : Tendsto (fun x : ℝ => x - ν - 1) atTop atTop := by
    exact (tendsto_atTop_add_const_right atTop (-ν + -1) tendsto_id).congr fun x => by simp only [id]; ring
  refine dlmf_12_15_1_recessive_unique one_pos hA hw (tendsto_airyAi_atTop.comp ht) h0 ⟨max 1 (ν + 1), lt_max_of_lt_left one_pos, ?_⟩
  exact (airyAi_pos_of_nonneg (by linarith [le_max_right 1 (ν + 1)])).ne'

end Azurite.DLMF
