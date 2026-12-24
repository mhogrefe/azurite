/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21Rho

@[expose] public section

/-!
# Reverting a phase expansion (McMahon-type)

If `g(x) = F(x) + κ + O(x^{−9})` with `F(x) = x + c₀/x + c₁/x³ + c₂/x⁵ + c₃/x⁷` and `g(ρ) = a + κ`,
then `ρ = S(a) + O(a^{−9})` for the reverted `S(y) = y + d₀/y + d₁/y³ + d₂/y⁵ + d₃/y⁷`, provided
`S(F(x)) = x + O(x^{−9})`. The latter is reduced to a polynomial identity: with `r = 1/x`,
`w = c₀r² + ⋯ + c₃r⁸ = r²u`, `V = 1 + w`, `F(1/r) = V/r` and
`1/Vⁿ = (truncated binomial series)(w) + w^L Q_n(w)/Vⁿ` exactly, so
`S(F(1/r)) − 1/r = P(r) + r⁹(⋯)`; the hypothesis is `P(r) = r⁹N(r)` (`mcmP`), checked by `ring`
for the concrete coefficients. Then `S(F(x)) − x = r⁹M(r)` with `M` continuous near `0`
(`mcmSF_eq`, `mcmSF_bound`), and the mean value theorem for `S` gives `mcmahon_rev`.
-/

open Filter Topology Set

namespace Azurite.DLMF

section rev

variable (c0 c1 c2 c3 d0 d1 d2 d3 : ℝ)

/-- `u(r) = c₀ + c₁r² + c₂r⁴ + c₃r⁶`. -/
def mcmU (r : ℝ) : ℝ := c0 + c1 * r ^ 2 + c2 * r ^ 4 + c3 * r ^ 6

/-- `w(r) = r²u(r)`. -/
def mcmW (r : ℝ) : ℝ := r ^ 2 * mcmU c0 c1 c2 c3 r

/-- `F(x) = x + c₀/x + c₁/x³ + c₂/x⁵ + c₃/x⁷`. -/
noncomputable def mcmF (x : ℝ) : ℝ := x + c0 / x + c1 / x ^ 3 + c2 / x ^ 5 + c3 / x ^ 7

/-- `S(y) = y + d₀/y + d₁/y³ + d₂/y⁵ + d₃/y⁷`. -/
noncomputable def mcmS (y : ℝ) : ℝ := y + d0 / y + d1 / y ^ 3 + d2 / y ^ 5 + d3 / y ^ 7

/-- The polynomial part of `S(F(1/r)) − 1/r`. -/
def mcmP (r : ℝ) : ℝ :=
  c0 * r + c1 * r ^ 3 + c2 * r ^ 5 + c3 * r ^ 7 +
    d0 * r * (1 - mcmW c0 c1 c2 c3 r + mcmW c0 c1 c2 c3 r ^ 2 - mcmW c0 c1 c2 c3 r ^ 3) +
    d1 * r ^ 3 * (1 - 3 * mcmW c0 c1 c2 c3 r + 6 * mcmW c0 c1 c2 c3 r ^ 2) +
    d2 * r ^ 5 * (1 - 5 * mcmW c0 c1 c2 c3 r) + d3 * r ^ 7

/-- `M(r) = N(r) + (binomial remainders)/r⁹`. -/
noncomputable def mcmM (N : ℝ → ℝ) (r : ℝ) : ℝ :=
  let u := mcmU c0 c1 c2 c3 r
  let w := mcmW c0 c1 c2 c3 r
  let V := 1 + w
  N r + d0 * u ^ 4 / V + d1 * u ^ 3 * (-10 - 15 * w - 6 * w ^ 2) / V ^ 3 +
    d2 * u ^ 2 * (15 + 40 * w + 45 * w ^ 2 + 24 * w ^ 3 + 5 * w ^ 4) / V ^ 5 +
    d3 * u * (-7 - 21 * w - 35 * w ^ 2 - 35 * w ^ 3 - 21 * w ^ 4 - 7 * w ^ 5 - w ^ 6) / V ^ 7

variable {c0 c1 c2 c3 d0 d1 d2 d3}

theorem mcmSF_eq {N : ℝ → ℝ} (hP : ∀ r, mcmP c0 c1 c2 c3 d0 d1 d2 d3 r = r ^ 9 * N r) {r : ℝ}
    (hr : r ≠ 0) (hV : 1 + mcmW c0 c1 c2 c3 r ≠ 0) :
    mcmS d0 d1 d2 d3 (mcmF c0 c1 c2 c3 (1 / r)) - 1 / r =
      r ^ 9 * mcmM c0 c1 c2 c3 d0 d1 d2 d3 N r := by
  have hPr := hP r
  simp only [mcmP] at hPr
  simp only [mcmM]
  set u := mcmU c0 c1 c2 c3 r with hu
  have hw : mcmW c0 c1 c2 c3 r = r ^ 2 * u := rfl
  rw [hw] at hPr hV ⊢
  have hF : mcmF c0 c1 c2 c3 (1 / r) = (1 + r ^ 2 * u) / r := by
    simp only [mcmF, hu, mcmU]; field_simp; ring
  rw [hF]
  simp only [mcmS]
  have e1 : d0 / ((1 + r ^ 2 * u) / r) = d0 * r * (1 - r ^ 2 * u + (r ^ 2 * u) ^ 2 - (r ^ 2 * u) ^ 3) +
      r ^ 9 * (d0 * u ^ 4 / (1 + r ^ 2 * u)) := by
    field_simp; ring
  have e3 : d1 / ((1 + r ^ 2 * u) / r) ^ 3 = d1 * r ^ 3 * (1 - 3 * (r ^ 2 * u) + 6 * (r ^ 2 * u) ^ 2) +
      r ^ 9 * (d1 * u ^ 3 * (-10 - 15 * (r ^ 2 * u) - 6 * (r ^ 2 * u) ^ 2) / (1 + r ^ 2 * u) ^ 3) := by
    field_simp; ring
  have e5 : d2 / ((1 + r ^ 2 * u) / r) ^ 5 = d2 * r ^ 5 * (1 - 5 * (r ^ 2 * u)) +
      r ^ 9 * (d2 * u ^ 2 * (15 + 40 * (r ^ 2 * u) + 45 * (r ^ 2 * u) ^ 2 + 24 * (r ^ 2 * u) ^ 3 +
        5 * (r ^ 2 * u) ^ 4) / (1 + r ^ 2 * u) ^ 5) := by
    field_simp; ring
  have e7 : d3 / ((1 + r ^ 2 * u) / r) ^ 7 = d3 * r ^ 7 +
      r ^ 9 * (d3 * u * (-7 - 21 * (r ^ 2 * u) - 35 * (r ^ 2 * u) ^ 2 - 35 * (r ^ 2 * u) ^ 3 -
        21 * (r ^ 2 * u) ^ 4 - 7 * (r ^ 2 * u) ^ 5 - (r ^ 2 * u) ^ 6) / (1 + r ^ 2 * u) ^ 7) := by
    field_simp; ring
  rw [e1, e3, e5, e7]
  have hfr : (1 + r ^ 2 * u) / r - 1 / r = c0 * r + c1 * r ^ 3 + c2 * r ^ 5 + c3 * r ^ 7 := by
    simp only [hu, mcmU]; field_simp; ring
  linear_combination hfr + hPr

theorem continuous_mcmW : Continuous (mcmW c0 c1 c2 c3) := by
  unfold mcmW mcmU; fun_prop

/-- `|S(F(x)) − x| ≤ B/x⁹` for large `x`. -/
theorem mcmSF_bound {N : ℝ → ℝ} (hN : Continuous N)
    (hP : ∀ r, mcmP c0 c1 c2 c3 d0 d1 d2 d3 r = r ^ 9 * N r) :
    ∃ B X : ℝ, 0 < X ∧ ∀ x, X ≤ x → |mcmS d0 d1 d2 d3 (mcmF c0 c1 c2 c3 x) - x| ≤ B / x ^ 9 := by
  have hV0 : Tendsto (fun r => 1 + mcmW c0 c1 c2 c3 r) (𝓝 0) (𝓝 1) := by
    have hc : Continuous (fun r => 1 + mcmW c0 c1 c2 c3 r) := continuous_const.add continuous_mcmW
    have := hc.tendsto 0
    rwa [show 1 + mcmW c0 c1 c2 c3 0 = 1 by simp [mcmW]] at this
  obtain ⟨ε, hε, hεV⟩ := Metric.eventually_nhds_iff.1 (hV0.eventually (eventually_gt_nhds
    (by norm_num : (1 / 2 : ℝ) < 1)))
  set r0 := min (ε / 2) 1
  have hr0 : 0 < r0 := lt_min (by linarith) one_pos
  have hVpos : ∀ r ∈ Icc 0 r0, 1 / 2 < 1 + mcmW c0 c1 c2 c3 r := fun r hr => hεV (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
    exact lt_of_le_of_lt hr.2 ((min_le_left _ _).trans_lt (by linarith)))
  have hMc : ContinuousOn (mcmM c0 c1 c2 c3 d0 d1 d2 d3 N) (Icc 0 r0) := by
    have hu : Continuous (mcmU c0 c1 c2 c3) := by unfold mcmU; fun_prop
    have hw : Continuous (mcmW c0 c1 c2 c3) := continuous_mcmW
    have hne : ∀ r ∈ Icc 0 r0, 1 + mcmW c0 c1 c2 c3 r ≠ 0 := fun r hr => by
      linarith [hVpos r hr]
    unfold mcmM
    refine ContinuousOn.add (ContinuousOn.add (ContinuousOn.add (ContinuousOn.add
      hN.continuousOn ?_) ?_) ?_) ?_
    · exact ((continuous_const.mul (hu.pow 4)).continuousOn).div
        (continuous_const.add hw).continuousOn hne
    · exact (((continuous_const.mul (hu.pow 3)).mul (by fun_prop)).continuousOn).div
        ((continuous_const.add hw).pow 3).continuousOn fun r hr => pow_ne_zero 3 (hne r hr)
    · exact (((continuous_const.mul (hu.pow 2)).mul (by fun_prop)).continuousOn).div
        ((continuous_const.add hw).pow 5).continuousOn fun r hr => pow_ne_zero 5 (hne r hr)
    · exact (((continuous_const.mul hu).mul (by fun_prop)).continuousOn).div
        ((continuous_const.add hw).pow 7).continuousOn fun r hr => pow_ne_zero 7 (hne r hr)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hMc
  refine ⟨B, 1 / r0, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hr : 1 / x ∈ Icc 0 r0 := ⟨by positivity, by
    rw [div_le_iff₀ hx0]; rw [div_le_iff₀ hr0] at hx; linarith⟩
  have := mcmSF_eq hP (r := 1 / x) (by positivity) (by linarith [hVpos _ hr])
  rw [one_div_one_div] at this
  rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / x) ^ 9)]
  have hb := hB _ hr
  rw [Real.norm_eq_abs] at hb
  calc (1 / x) ^ 9 * |mcmM c0 c1 c2 c3 d0 d1 d2 d3 N (1 / x)| ≤ (1 / x) ^ 9 * B :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = B / x ^ 9 := by field_simp

/-- The derivative of `S`. -/
theorem hasDerivAt_mcmS {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (mcmS d0 d1 d2 d3)
      (1 - d0 / y ^ 2 - 3 * d1 / y ^ 4 - 5 * d2 / y ^ 6 - 7 * d3 / y ^ 8) y := by
  have h := ((((hasDerivAt_id y).add ((hasDerivAt_inv hy).const_mul d0)).add
    (((hasDerivAt_pow 3 y).inv (pow_ne_zero 3 hy)).const_mul d1)).add
    (((hasDerivAt_pow 5 y).inv (pow_ne_zero 5 hy)).const_mul d2)).add
    (((hasDerivAt_pow 7 y).inv (pow_ne_zero 7 hy)).const_mul d3)
  have e : mcmS d0 d1 d2 d3 = fun y => id y + d0 * y⁻¹ + d1 * (y ^ 3)⁻¹ + d2 * (y ^ 5)⁻¹ +
      d3 * (y ^ 7)⁻¹ := by
    funext y; simp only [mcmS, id, div_eq_mul_inv]
  rw [e]
  refine h.congr_deriv ?_
  field_simp; ring

/-- **The reversion.** If `g = F + κ + O(x^{−9})` and `g(ρ(t)) = a(t) + κ` with `ρ → ∞`, then
`ρ(t) = S(a(t)) + O(a(t)^{−9})`. -/
theorem mcmahon_rev {N : ℝ → ℝ} (hN : Continuous N)
    (hP : ∀ r, mcmP c0 c1 c2 c3 d0 d1 d2 d3 r = r ^ 9 * N r) {g : ℝ → ℝ} {κ C0 R0 : ℝ}
    (hg : ∀ x, R0 ≤ x → |g x - (mcmF c0 c1 c2 c3 x + κ)| ≤ C0 / x ^ 9)
    {ρ a : ℝ → ℝ} (hρ : ∀ᶠ t in atTop, g (ρ t) = a t + κ) (hρinf : Tendsto ρ atTop atTop) :
    ∃ C T : ℝ, ∀ t, T ≤ t → 0 < a t ∧ |ρ t - mcmS d0 d1 d2 d3 (a t)| ≤ C / a t ^ 9 := by
  obtain ⟨B, X, hX, hSF⟩ := mcmSF_bound hN hP
  -- `|F(x) − x| ≤ x/4`
  have hF : ∀ᶠ x in atTop, |mcmF c0 c1 c2 c3 x - x| ≤ x / 4 := by
    have ht : Tendsto (fun x : ℝ => c0 / x ^ 2 + c1 / x ^ 4 + c2 / x ^ 6 + c3 / x ^ 8) atTop (𝓝 0) := by
      have h := fun (c : ℝ) (n : ℕ) (hn : n ≠ 0) =>
        (tendsto_pow_atTop (α := ℝ) hn).inv_tendsto_atTop.const_mul c
      simpa [div_eq_mul_inv] using
        (((h c0 2 (by norm_num)).add (h c1 4 (by norm_num))).add (h c2 6 (by norm_num))).add
          (h c3 8 (by norm_num))
    filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4)),
      eventually_gt_atTop 0] with x hx hx0
    rw [Real.dist_eq, sub_zero] at hx
    have e : mcmF c0 c1 c2 c3 x - x = x * (c0 / x ^ 2 + c1 / x ^ 4 + c2 / x ^ 6 + c3 / x ^ 8) := by
      simp only [mcmF]; field_simp; ring
    rw [e, abs_mul, abs_of_pos hx0]; nlinarith
  -- `C₀/x⁹ ≤ x/4`
  have hC : ∀ᶠ x in atTop, C0 / x ^ 9 ≤ x / 4 := by
    have h1 : Tendsto (fun x : ℝ => C0 / x ^ 9) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_pow_atTop (α := ℝ) (by norm_num : (9 : ℕ) ≠ 0)).inv_tendsto_atTop.const_mul C0
    filter_upwards [h1.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
      eventually_ge_atTop 4] with x hx hx4
    linarith
  -- `|S′ − 1| ≤ 1`
  obtain ⟨Z, hZ⟩ : ∃ Z, ∀ z, Z ≤ z →
      |d0 / z ^ 2 + 3 * d1 / z ^ 4 + 5 * d2 / z ^ 6 + 7 * d3 / z ^ 8| ≤ 1 := by
    have ht : Tendsto (fun z : ℝ => d0 / z ^ 2 + 3 * d1 / z ^ 4 + 5 * d2 / z ^ 6 + 7 * d3 / z ^ 8)
        atTop (𝓝 0) := by
      have h := fun (c : ℝ) (n : ℕ) (hn : n ≠ 0) =>
        (tendsto_pow_atTop (α := ℝ) hn).inv_tendsto_atTop.const_mul c
      simpa [div_eq_mul_inv] using
        (((h d0 2 (by norm_num)).add (h (3 * d1) 4 (by norm_num))).add
          (h (5 * d2) 6 (by norm_num))).add (h (7 * d3) 8 (by norm_num))
    obtain ⟨Z, hZ⟩ := eventually_atTop.1 (ht.eventually (eventually_abs_sub_lt 0 one_pos))
    exact ⟨Z, fun z hz => by have := hZ z hz; rw [sub_zero] at this; exact this.le⟩
  obtain ⟨X1, hX1⟩ := eventually_atTop.1 (hF.and hC)
  set Xs := max (max (max R0 X) X1) (max (2 * Z) 1)
  obtain ⟨T1, hT1⟩ := eventually_atTop.1 (hρ.and (hρinf.eventually (eventually_ge_atTop Xs)))
  refine ⟨(B + 2 * C0) * 2 ^ 9, T1, fun t ht => ?_⟩
  obtain ⟨hgt, hxX⟩ := hT1 t ht
  set x := ρ t
  have hxR0 : R0 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans
    (le_max_left _ _) hxX)
  have hxX0 : X ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans
    (le_max_left _ _) hxX)
  have hxX1 : X1 ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hxX)
  have hxZ : 2 * Z ≤ x := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hxX)
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hxX)
  have hx0 : 0 < x := by linarith
  obtain ⟨hFx, hCx⟩ := hX1 x hxX1
  set y := mcmF c0 c1 c2 c3 x
  have hya : |y - a t| ≤ C0 / x ^ 9 := by
    have := hg x hxR0
    rw [hgt] at this
    rw [abs_sub_comm]; convert this using 2; ring
  have hy : 3 * x / 4 ≤ y := by have := (abs_le.1 hFx).1; linarith
  have ha1 : x / 2 ≤ a t := by have := (abs_le.1 hya).2; linarith
  have ha2 : a t ≤ 2 * x := by
    have := (abs_le.1 hya).1; have := (abs_le.1 hFx).2; linarith
  have hapos : 0 < a t := by linarith
  refine ⟨hapos, ?_⟩
  -- mean value theorem on `[x/2, ∞)`
  have hS : |mcmS d0 d1 d2 d3 (a t) - mcmS d0 d1 d2 d3 y| ≤ 2 * |a t - y| := by
    have hs : Convex ℝ (Ici (x / 2)) := convex_Ici _
    have hd : ∀ z ∈ Ici (x / 2), HasDerivWithinAt (mcmS d0 d1 d2 d3)
        (1 - d0 / z ^ 2 - 3 * d1 / z ^ 4 - 5 * d2 / z ^ 6 - 7 * d3 / z ^ 8) (Ici (x / 2)) z :=
      fun z hz => (hasDerivAt_mcmS (by
        have h' : x / 2 ≤ z := hz
        exact (show (0 : ℝ) < z by linarith).ne')).hasDerivWithinAt
    have hb : ∀ z ∈ Ici (x / 2),
        ‖1 - d0 / z ^ 2 - 3 * d1 / z ^ 4 - 5 * d2 / z ^ 6 - 7 * d3 / z ^ 8‖ ≤ 2 := by
      intro z hz
      have hz' : Z ≤ z := by have : x / 2 ≤ z := hz; linarith
      have := hZ z hz'
      rw [Real.norm_eq_abs]
      have e : 1 - d0 / z ^ 2 - 3 * d1 / z ^ 4 - 5 * d2 / z ^ 6 - 7 * d3 / z ^ 8 =
          1 - (d0 / z ^ 2 + 3 * d1 / z ^ 4 + 5 * d2 / z ^ 6 + 7 * d3 / z ^ 8) := by ring
      rw [e]
      calc |1 - (d0 / z ^ 2 + 3 * d1 / z ^ 4 + 5 * d2 / z ^ 6 + 7 * d3 / z ^ 8)| ≤
          |1| + |d0 / z ^ 2 + 3 * d1 / z ^ 4 + 5 * d2 / z ^ 6 + 7 * d3 / z ^ 8| := abs_sub _ _
        _ ≤ 2 := by rw [abs_one]; linarith
    have := hs.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
      (mem_Ici.2 (show x / 2 ≤ y by linarith)) (mem_Ici.2 ha1)
    simpa [Real.norm_eq_abs] using this
  have hSF' := hSF x hxX0
  have hx9 : C0 / x ^ 9 * 2 + B / x ^ 9 = (B + 2 * C0) / x ^ 9 := by ring
  have hpow : 1 / x ^ 9 ≤ 2 ^ 9 / a t ^ 9 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : a t ^ 9 ≤ (2 * x) ^ 9 := pow_le_pow_left₀ hapos.le ha2 9
    nlinarith [this]
  have hBC : 0 ≤ B + 2 * C0 := by
    have h1 : 0 ≤ C0 / x ^ 9 := le_trans (abs_nonneg _) hya
    have h2 : 0 ≤ B / x ^ 9 := le_trans (abs_nonneg _) hSF'
    have h3 : 0 ≤ C0 := by
      by_contra h; push Not at h; have : C0 / x ^ 9 < 0 := div_neg_of_neg_of_pos h (by positivity)
      linarith
    have h4 : 0 ≤ B := by
      by_contra h; push Not at h; have : B / x ^ 9 < 0 := div_neg_of_neg_of_pos h (by positivity)
      linarith
    linarith
  calc |x - mcmS d0 d1 d2 d3 (a t)|
      ≤ |mcmS d0 d1 d2 d3 (a t) - mcmS d0 d1 d2 d3 y| + |mcmS d0 d1 d2 d3 y - x| := by
        rw [abs_sub_comm x]; exact abs_sub_le _ _ _
    _ ≤ 2 * (C0 / x ^ 9) + B / x ^ 9 := by
        have := hS.trans (mul_le_mul_of_nonneg_left (by rwa [abs_sub_comm]) (by norm_num))
        linarith
    _ = (B + 2 * C0) * (1 / x ^ 9) := by ring
    _ ≤ (B + 2 * C0) * (2 ^ 9 / a t ^ 9) := mul_le_mul_of_nonneg_left hpow hBC
    _ = (B + 2 * C0) * 2 ^ 9 / a t ^ 9 := by ring

end rev

end Azurite.DLMF
