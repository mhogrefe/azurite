/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section9Real

@[expose] public section

/-!
# DLMF §9.9(iv): asymptotic expansions of the real zeros

Generic machinery. With `v = |x|^{3/2}` the phase relations 9.8.22, 9.8.23 read
`t = G(v) + O(v^{−9})`, `G(w) = w + a₁/w + a₃/w³ + a₅/w⁵ + a₇/w⁷`. A polynomial `p(s)` with
`p⁸ + a₁sp⁶ + a₃s²p⁴ + a₅s³p² + a₇s⁴ − p⁷ = s⁵R(s)` gives `v = t p(t^{−2}) + O(t^{−9})`
(`inv_asymp`; `G` increases with slope `≥ ½`). Fractional powers are compared through integer
powers (`abs_sub_le_of_pow`: `|f − g| ≤ |fⁿ − gⁿ|/c^{n−1}` for `g ≥ c > 0`), so every step is a
polynomial identity checked by `ring`, and no Taylor expansion of a radical is needed.
-/

open Filter Topology Set Finset
open scoped Real

namespace Azurite.DLMF

/-- `|f − g| ≤ |fⁿ − gⁿ|/c^{n−1}` for `f ≥ 0`, `g ≥ c > 0`, `n ≥ 1`. -/
theorem abs_sub_le_of_pow {f g c : ℝ} (hf : 0 ≤ f) (hc : 0 < c) (hg : c ≤ g) {n : ℕ} (hn : 1 ≤ n) :
    |f - g| ≤ |f ^ n - g ^ n| / c ^ (n - 1) := by
  have hS : c ^ (n - 1) ≤ ∑ i ∈ range n, f ^ i * g ^ (n - 1 - i) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [sum_range_succ', pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero]
    have : 0 ≤ ∑ i ∈ range m, f ^ (i + 1) * g ^ (m - (i + 1)) :=
      sum_nonneg fun i _ => mul_nonneg (pow_nonneg hf _) (pow_nonneg (hc.le.trans hg) _)
    have := pow_le_pow_left₀ hc.le hg m
    linarith
  have hgeom : f ^ n - g ^ n = (f - g) * ∑ i ∈ range n, f ^ i * g ^ (n - 1 - i) := by
    rw [mul_comm, geom_sum₂_mul]
  rw [le_div_iff₀ (pow_pos hc _), hgeom, abs_mul, abs_of_nonneg (le_trans (pow_pos hc _).le hS)]
  exact mul_le_mul_of_nonneg_left hS (abs_nonneg _)

/-- A continuous function is eventually bounded along `1/t² → 0`. -/
theorem eventually_abs_le_of_continuous {R : ℝ → ℝ} (hR : Continuous R) :
    ∃ C, ∀ᶠ t : ℝ in atTop, |R (1 / t ^ 2)| ≤ C := by
  have hs : Tendsto (fun t : ℝ => 1 / t ^ 2) atTop (𝓝 0) := by
    have : Tendsto (fun t : ℝ => (t ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) two_ne_zero)
    simpa [one_div] using this
  refine ⟨|R 0| + 1, ?_⟩
  have h := ((hR.tendsto 0).comp hs).abs
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_one (|R 0|)))] with t ht
  exact ht.le

theorem eventually_between_of_continuous {p : ℝ → ℝ} (hp : Continuous p) (hp0 : p 0 = 1) :
    ∀ᶠ t : ℝ in atTop, 1 / 2 ≤ p (1 / t ^ 2) ∧ p (1 / t ^ 2) ≤ 2 := by
  have hs : Tendsto (fun t : ℝ => 1 / t ^ 2) atTop (𝓝 0) := by
    have : Tendsto (fun t : ℝ => (t ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) two_ne_zero)
    simpa [one_div] using this
  have h := (hp.tendsto 0).comp hs
  rw [hp0] at h
  filter_upwards [h.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    h.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with t h1 h2
  exact ⟨h1.le, h2.le⟩

/-- `G(w) = w + a₁/w + a₃/w³ + a₅/w⁵ + a₇/w⁷`. -/
noncomputable def phaseG (a₁ a₃ a₅ a₇ w : ℝ) : ℝ := w + a₁ / w + a₃ / w ^ 3 + a₅ / w ^ 5 + a₇ / w ^ 7

theorem hasDerivAt_inv_pow {w : ℝ} (hw : w ≠ 0) (j : ℕ) :
    HasDerivAt (fun w : ℝ => 1 / w ^ j) (-(j : ℝ) / w ^ (j + 1)) w := by
  have h := ((hasDerivAt_pow j w).inv (pow_ne_zero j hw))
  simp only [one_div]
  convert h using 1
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    field_simp
    push_cast
    ring

theorem hasDerivAt_phaseG (a₁ a₃ a₅ a₇ : ℝ) {w : ℝ} (hw : w ≠ 0) :
    HasDerivAt (phaseG a₁ a₃ a₅ a₇)
      (1 - a₁ / w ^ 2 - 3 * a₃ / w ^ 4 - 5 * a₅ / w ^ 6 - 7 * a₇ / w ^ 8) w := by
  have h := (((((hasDerivAt_id w).add ((hasDerivAt_inv_pow hw 1).const_mul a₁)).add
    ((hasDerivAt_inv_pow hw 3).const_mul a₃)).add ((hasDerivAt_inv_pow hw 5).const_mul a₅)).add
    ((hasDerivAt_inv_pow hw 7).const_mul a₇))
  have hf : phaseG a₁ a₃ a₅ a₇ = fun w => id w + a₁ * (1 / w ^ 1) + a₃ * (1 / w ^ 3) +
      a₅ * (1 / w ^ 5) + a₇ * (1 / w ^ 7) := by
    funext w; simp [phaseG, div_eq_mul_inv]
  rw [hf]
  convert h using 1
  push_cast
  ring

/-- `G(b) − G(a) ≥ (b − a)/2` for `W₀ ≤ a ≤ b`, `W₀ = 1 + 2(|a₁| + 3|a₃| + 5|a₅| + 7|a₇|)`. -/
theorem phaseG_sub_ge (a₁ a₃ a₅ a₇ : ℝ) {a b : ℝ}
    (ha : 1 + 2 * (|a₁| + 3 * |a₃| + 5 * |a₅| + 7 * |a₇|) ≤ a) (hab : a ≤ b) :
    (b - a) / 2 ≤ phaseG a₁ a₃ a₅ a₇ b - phaseG a₁ a₃ a₅ a₇ a := by
  set S := |a₁| + 3 * |a₃| + 5 * |a₅| + 7 * |a₇| with hS
  have hS0 : 0 ≤ S := by positivity
  set D := Ici (1 + 2 * S) with hD
  have hpos : ∀ w ∈ D, 0 < w := fun w hw => by simp [hD] at hw; linarith
  have hmono : MonotoneOn (fun w => phaseG a₁ a₃ a₅ a₇ w - w / 2) D := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
    · exact fun w hw => ((hasDerivAt_phaseG a₁ a₃ a₅ a₇ (hpos w hw).ne').sub
        ((hasDerivAt_id w).div_const 2)).continuousAt.continuousWithinAt
    · intro w hw
      rw [interior_Ici] at hw
      exact ((hasDerivAt_phaseG a₁ a₃ a₅ a₇ (hpos w (Ioi_subset_Ici_self hw)).ne').sub
        ((hasDerivAt_id w).div_const 2)).differentiableAt.differentiableWithinAt
    · intro w hw
      rw [interior_Ici] at hw
      have hw1 : 1 + 2 * S < w := hw
      have hw0 : 0 < w := by linarith
      have hd : HasDerivAt (fun w => phaseG a₁ a₃ a₅ a₇ w - w / 2)
          (1 - a₁ / w ^ 2 - 3 * a₃ / w ^ 4 - 5 * a₅ / w ^ 6 - 7 * a₇ / w ^ 8 - 1 / 2) w :=
        (hasDerivAt_phaseG a₁ a₃ a₅ a₇ hw0.ne').sub ((hasDerivAt_id' w).div_const 2)
      rw [hd.deriv]
      have h1 : (1 : ℝ) ≤ w := by linarith
      have hw2 : 2 * S ≤ w ^ 2 := by nlinarith
      have b : ∀ j : ℕ, 2 ≤ j → ∀ c : ℝ, |c / w ^ j| ≤ |c| / w ^ 2 := fun j hj c => by
        rw [abs_div, abs_of_pos (pow_pos hw0 j)]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          (pow_le_pow_right₀ h1 hj)
      have h2 := b 2 (le_refl _) a₁
      have h4 := b 4 (by norm_num) (3 * a₃)
      have h6 := b 6 (by norm_num) (5 * a₅)
      have h8 := b 8 (by norm_num) (7 * a₇)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h4
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)] at h6
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7)] at h8
      have hsum : |a₁| / w ^ 2 + 3 * |a₃| / w ^ 2 + 5 * |a₅| / w ^ 2 + 7 * |a₇| / w ^ 2 ≤ 1 / 2 := by
        rw [show |a₁| / w ^ 2 + 3 * |a₃| / w ^ 2 + 5 * |a₅| / w ^ 2 + 7 * |a₇| / w ^ 2 = S / w ^ 2 by
          rw [hS]; ring, div_le_iff₀ (by positivity)]
        linarith
      have := le_abs_self (a₁ / w ^ 2); have := le_abs_self (3 * a₃ / w ^ 4)
      have := le_abs_self (5 * a₅ / w ^ 6); have := le_abs_self (7 * a₇ / w ^ 8)
      linarith
  have := hmono ha (ha.trans hab) hab
  simp only at this
  linarith

theorem abs_le_two_mul_phaseG (a₁ a₃ a₅ a₇ : ℝ) {a b : ℝ}
    (ha : 1 + 2 * (|a₁| + 3 * |a₃| + 5 * |a₅| + 7 * |a₇|) ≤ a)
    (hb : 1 + 2 * (|a₁| + 3 * |a₃| + 5 * |a₅| + 7 * |a₇|) ≤ b) :
    |b - a| ≤ 2 * |phaseG a₁ a₃ a₅ a₇ b - phaseG a₁ a₃ a₅ a₇ a| := by
  rcases le_total a b with h | h
  · have := phaseG_sub_ge a₁ a₃ a₅ a₇ ha h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · have := phaseG_sub_ge a₁ a₃ a₅ a₇ hb h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

theorem phaseG_le_two_mul (a₁ a₃ a₅ a₇ : ℝ) {w : ℝ}
    (hw : 1 + 2 * (|a₁| + 3 * |a₃| + 5 * |a₅| + 7 * |a₇|) ≤ w) :
    phaseG a₁ a₃ a₅ a₇ w ≤ 2 * w := by
  have hw1 : 1 ≤ w := by have : (0 : ℝ) ≤ |a₁| + 3 * |a₃| + 5 * |a₅| + 7 * |a₇| := by positivity
                         linarith
  have hw0 : 0 < w := by linarith
  have b : ∀ j : ℕ, 1 ≤ j → ∀ c : ℝ, c / w ^ j ≤ |c| := fun j hj c => by
    calc c / w ^ j ≤ |c / w ^ j| := le_abs_self _
      _ = |c| / w ^ j := by rw [abs_div, abs_of_pos (pow_pos hw0 j)]
      _ ≤ |c| := div_le_self (abs_nonneg _) (one_le_pow₀ hw1)
  have h1 := b 1 le_rfl a₁; have h3 := b 3 (by norm_num) a₃
  have h5 := b 5 (by norm_num) a₅; have h7 := b 7 (by norm_num) a₇
  rw [pow_one] at h1
  unfold phaseG
  have : |a₃| ≤ 3 * |a₃| := by linarith [abs_nonneg a₃]
  have : |a₅| ≤ 5 * |a₅| := by linarith [abs_nonneg a₅]
  have : |a₇| ≤ 7 * |a₇| := by linarith [abs_nonneg a₇]
  linarith

theorem phaseG_mul_eq (a₁ a₃ a₅ a₇ : ℝ) {t P : ℝ} (ht : t ≠ 0) (hP : P ≠ 0) :
    phaseG a₁ a₃ a₅ a₇ (t * P) - t = t * (P ^ 8 + a₁ * (1 / t ^ 2) * P ^ 6 +
      a₃ * (1 / t ^ 2) ^ 2 * P ^ 4 + a₅ * (1 / t ^ 2) ^ 3 * P ^ 2 + a₇ * (1 / t ^ 2) ^ 4 - P ^ 7) /
        P ^ 7 := by
  unfold phaseG
  field_simp

/-- **Asymptotic inversion**: if `t = G(v) + O(v^{−9})` and `p` solves the formal inversion to
order `s⁴`, then `v = t p(t^{−2}) + O(t^{−9})`. -/
theorem inv_asymp {v : ℝ → ℝ} {a₁ a₃ a₅ a₇ K : ℝ} (hv : Tendsto v atTop atTop)
    (herr : ∀ᶠ t in atTop, |t - phaseG a₁ a₃ a₅ a₇ (v t)| ≤ K / v t ^ 9)
    {p R : ℝ → ℝ} (hp : Continuous p) (hp0 : p 0 = 1) (hR : Continuous R)
    (hid : ∀ s, p s ^ 8 + a₁ * s * p s ^ 6 + a₃ * s ^ 2 * p s ^ 4 + a₅ * s ^ 3 * p s ^ 2 +
      a₇ * s ^ 4 - p s ^ 7 = s ^ 5 * R s) :
    ∃ C, ∀ᶠ t in atTop, |v t - t * p (1 / t ^ 2)| ≤ C / t ^ 9 := by
  set W₀ := 1 + 2 * (|a₁| + 3 * |a₃| + 5 * |a₅| + 7 * |a₇|) with hW₀
  have hW₀1 : 1 ≤ W₀ := by have : (0 : ℝ) ≤ |a₁| + 3 * |a₃| + 5 * |a₅| + 7 * |a₇| := by positivity
                           linarith
  obtain ⟨CR, hCR⟩ := eventually_abs_le_of_continuous hR
  have hpb := eventually_between_of_continuous hp hp0
  refine ⟨2 * (|K| * 3 ^ 9 + 128 * |CR|), ?_⟩
  filter_upwards [herr, hCR, hpb, hv.eventually_ge_atTop W₀, eventually_ge_atTop (2 * W₀),
    eventually_ge_atTop (3 * |K| + 3)] with t he hR' ⟨hp1, hp2⟩ hvW ht1 ht2
  have ht0 : 0 < t := by linarith
  set P := p (1 / t ^ 2) with hP
  have hP0 : 0 < P := by linarith
  have hvP : W₀ ≤ t * P := by nlinarith
  -- `G(ṽ) − t`
  have hGt : |phaseG a₁ a₃ a₅ a₇ (t * P) - t| ≤ 128 * |CR| / t ^ 9 := by
    rw [phaseG_mul_eq a₁ a₃ a₅ a₇ ht0.ne' hP0.ne', hid, abs_div, abs_mul, abs_mul,
      abs_of_pos ht0, abs_of_pos (pow_pos hP0 7), abs_of_pos (pow_pos (by positivity) 5)]
    have hP7 : (1 / 2 : ℝ) ^ 7 ≤ P ^ 7 := pow_le_pow_left₀ (by norm_num) hp1 7
    rw [div_le_div_iff₀ (pow_pos hP0 7) (pow_pos ht0 9)]
    have e : t * (1 / t ^ 2) ^ 5 * t ^ 9 = 1 := by field_simp
    have hR0 : |R (1 / t ^ 2)| ≤ |CR| := hR'.trans (le_abs_self _)
    calc t * ((1 / t ^ 2) ^ 5 * |R (1 / t ^ 2)|) * t ^ 9 = |R (1 / t ^ 2)| := by
          rw [show t * ((1 / t ^ 2) ^ 5 * |R (1 / t ^ 2)|) * t ^ 9 =
            (t * (1 / t ^ 2) ^ 5 * t ^ 9) * |R (1 / t ^ 2)| by ring, e, one_mul]
      _ ≤ 128 * |CR| * (1 / 2) ^ 7 := by linarith
      _ ≤ 128 * |CR| * P ^ 7 := by gcongr
  -- `v ≥ t/3`
  have hv0 : 0 < v t := by linarith
  have hG2 := phaseG_le_two_mul a₁ a₃ a₅ a₇ hvW
  have hK : K / v t ^ 9 ≤ |K| := by
    calc K / v t ^ 9 ≤ |K| / v t ^ 9 := div_le_div_of_nonneg_right (le_abs_self K) (by positivity)
      _ ≤ |K| := div_le_self (abs_nonneg _) (one_le_pow₀ (by linarith))
  have hvt : t / 3 ≤ v t := by
    have := (abs_le.1 he).2
    linarith
  have hv9 : K / v t ^ 9 ≤ |K| * 3 ^ 9 / t ^ 9 := by
    calc K / v t ^ 9 ≤ |K| / v t ^ 9 := div_le_div_of_nonneg_right (le_abs_self K) (by positivity)
      _ ≤ |K| / (t / 3) ^ 9 := by
          gcongr
      _ = |K| * 3 ^ 9 / t ^ 9 := by field_simp
  have hmain := abs_le_two_mul_phaseG a₁ a₃ a₅ a₇ hvP hvW
  calc |v t - t * P| ≤ 2 * |phaseG a₁ a₃ a₅ a₇ (v t) - phaseG a₁ a₃ a₅ a₇ (t * P)| := hmain
    _ ≤ 2 * (|t - phaseG a₁ a₃ a₅ a₇ (v t)| + |phaseG a₁ a₃ a₅ a₇ (t * P) - t|) := by
        gcongr
        rw [abs_sub_comm t (phaseG a₁ a₃ a₅ a₇ (v t)), abs_sub_comm (phaseG a₁ a₃ a₅ a₇ (t * P)) t]
        exact abs_sub_le (phaseG a₁ a₃ a₅ a₇ (v t)) t (phaseG a₁ a₃ a₅ a₇ (t * P))
    _ ≤ 2 * (|K| * 3 ^ 9 / t ^ 9 + 128 * |CR| / t ^ 9) := by gcongr; exact he.trans hv9
    _ = _ := by ring

theorem rpow_two_thirds_cube {t : ℝ} (ht : 0 ≤ t) : (t ^ (2 / 3 : ℝ)) ^ 3 = t ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; norm_num

/-- **The `2/3` power**: from `v = t p(t^{−2}) + O(t^{−9})` and `P³ − p² = O(s⁵)`,
`v^{2/3} = t^{2/3} P(t^{−2}) + O(t^{2/3 − 10})`. -/
theorem twothirds_asymp {v : ℝ → ℝ} (hv : Tendsto v atTop atTop) {p P R : ℝ → ℝ}
    (hp : Continuous p) (hp0 : p 0 = 1) (hP : Continuous P) (hP0 : P 0 = 1) (hR : Continuous R)
    (hid : ∀ s, P s ^ 3 - p s ^ 2 = s ^ 5 * R s) {C₀ : ℝ}
    (hd : ∀ᶠ t in atTop, |v t - t * p (1 / t ^ 2)| ≤ C₀ / t ^ 9) :
    ∃ C, ∀ᶠ t in atTop, |v t ^ (2 / 3 : ℝ) - t ^ (2 / 3 : ℝ) * P (1 / t ^ 2)| ≤
      C * t ^ (2 / 3 : ℝ) / t ^ 10 := by
  obtain ⟨CR, hCR⟩ := eventually_abs_le_of_continuous hR
  refine ⟨4 * (5 * |C₀| + |CR|), ?_⟩
  filter_upwards [hd, hCR, eventually_between_of_continuous hp hp0,
    eventually_between_of_continuous hP hP0, hv.eventually_ge_atTop 0,
    eventually_ge_atTop (|C₀| + 1)] with t hdt hRt ⟨hp1, hp2⟩ ⟨hP1, hP2⟩ hv0 ht
  have ht1 : 1 ≤ t := by linarith [abs_nonneg C₀]
  have ht0 : 0 < t := by linarith
  set A := t ^ (2 / 3 : ℝ) with hA
  have hA0 : 0 < A := by positivity
  have hA3 : A ^ 3 = t ^ 2 := rpow_two_thirds_cube ht0.le
  set q := p (1 / t ^ 2)
  set Q := P (1 / t ^ 2)
  have hf3 : (v t ^ (2 / 3 : ℝ)) ^ 3 = v t ^ 2 := rpow_two_thirds_cube hv0
  have hc : A / 2 ≤ A * Q := by nlinarith
  have hb := abs_sub_le_of_pow (f := v t ^ (2 / 3 : ℝ)) (Real.rpow_nonneg hv0 _)
    (by positivity : 0 < A / 2) hc (n := 3) (by norm_num)
  rw [hf3, mul_pow, hA3] at hb
  have hsum : |v t + t * q| ≤ 5 * t := by
    have h1 : |v t - t * q| ≤ t := by
      refine hdt.trans ?_
      calc C₀ / t ^ 9 ≤ |C₀| / t ^ 9 := div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |C₀| := div_le_self (abs_nonneg _) (one_le_pow₀ ht1)
        _ ≤ t := by linarith
    calc |v t + t * q| = |(v t - t * q) + 2 * (t * q)| := by ring_nf
      _ ≤ |v t - t * q| + |2 * (t * q)| := abs_add_le _ _
      _ ≤ t + 4 * t := by
          rw [abs_of_pos (by positivity : 0 < 2 * (t * q))]; nlinarith
      _ = 5 * t := by ring
  have hR0 : |R (1 / t ^ 2)| ≤ |CR| := hRt.trans (le_abs_self _)
  have hnum : |v t ^ 2 - t ^ 2 * Q ^ 3| ≤ (5 * |C₀| + |CR|) / t ^ 8 := by
    have e : v t ^ 2 - t ^ 2 * Q ^ 3 = (v t - t * q) * (v t + t * q) -
        t ^ 2 * ((1 / t ^ 2) ^ 5 * R (1 / t ^ 2)) := by
      rw [← hid]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < t ^ 2),
      abs_of_pos (by positivity : 0 < (1 / t ^ 2) ^ 5)]
    have h1 : |v t - t * q| * |v t + t * q| ≤ |C₀| / t ^ 9 * (5 * t) := by
      gcongr
      exact hdt.trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
    have h2 : t ^ 2 * ((1 / t ^ 2) ^ 5 * |R (1 / t ^ 2)|) ≤ |CR| / t ^ 8 := by
      rw [show t ^ 2 * ((1 / t ^ 2) ^ 5 * |R (1 / t ^ 2)|) = |R (1 / t ^ 2)| / t ^ 8 by
        field_simp]
      gcongr
    have h3 : |C₀| / t ^ 9 * (5 * t) = 5 * |C₀| / t ^ 8 := by field_simp
    rw [h3] at h1
    have : 5 * |C₀| / t ^ 8 + |CR| / t ^ 8 = (5 * |C₀| + |CR|) / t ^ 8 := by ring
    linarith
  refine hb.trans ?_
  have hA2 : (A / 2) ^ (3 - 1) = A ^ 2 / 4 := by norm_num; ring
  rw [hA2, div_le_iff₀ (by positivity)]
  calc |v t ^ 2 - t ^ 2 * Q ^ 3| ≤ (5 * |C₀| + |CR|) / t ^ 8 := hnum
    _ = 4 * (5 * |C₀| + |CR|) * A / t ^ 10 * (A ^ 2 / 4) := by
        rw [show 4 * (5 * |C₀| + |CR|) * A / t ^ 10 * (A ^ 2 / 4) =
          (5 * |C₀| + |CR|) * A ^ 3 / t ^ 10 by ring, hA3]
        field_simp

/-! ### The zeros of `Ai` and `Bi`: `T(t)` -/

/-- The inversion polynomial for `θ`. -/
noncomputable def zeroPTheta (s : ℝ) : ℝ :=
  1 + 5 / 32 * s - 1255 / 6144 * s ^ 2 + 272075 / 196608 * s ^ 3 - 4084035425 / 176160768 * s ^ 4

/-- `T(t)/t^{2/3}` to order `t^{−8}` (9.9.18). -/
noncomputable def zeroT (s : ℝ) : ℝ :=
  1 + 5 / 48 * s - 5 / 36 * s ^ 2 + 77125 / 82944 * s ^ 3 - 108056875 / 6967296 * s ^ 4

noncomputable def zeroRTheta (s : ℝ) : ℝ := (-7968092875/264241152:ℝ) + (20333210055625/541165879296:ℝ) * s ^ 1 + (-307510192379375/962072674304:ℝ) * s ^ 2 + (130034391512443991875/39899077948735488:ℝ) * s ^ 3 + (632868230806819259375/139646772820574208:ℝ) * s ^ 4 + (-10928815672996529321621875/1715979544419215867904:ℝ) * s ^ 5 + (347081135115287966760859375/9151890903569151295488:ℝ) * s ^ 6 + (-71993223388514034998353609375/334697724473386104520704:ℝ) * s ^ 7 + (-18568299805701786729213393359375/65600753996783676486057984:ℝ) * s ^ 8 + (96359757550987276788597590916953125/226716205812884385935816392704:ℝ) * s ^ 9 + (-14498222599039997419957782806601953125/7254918586012300349946124566528:ℝ) * s ^ 10 + (90317505362988783869859491011969223828125/11143554948114893337517247334187008:ℝ) * s ^ 11 + (1478556977541887395415111185717427884765625/156009769273608506725241462678618112:ℝ) * s ^ 12 + (-171123181334247236534917099473633715755859375/11411000266869650777617661270207496192:ℝ) * s ^ 13 + (100972795294088151336470886734976305563720703125/1704042706519201182790904083017652764672:ℝ) * s ^ 14 + (-123444878093140122244769486714165492221367978515625/654352399303373254191707167878778661634048:ℝ) * s ^ 15 + (-825208778094747003068434429468796893497706396484375/4580466795123612779341950175151450631438336:ℝ) * s ^ 16 + (1401009531007486485745150472552872948087509612939453125/4690397998206579486046156979355085446592856064:ℝ) * s ^ 17 + (-12866737271234726416459527724247834114658461390380859375/12507727995217545296123085278280227857580949504:ℝ) * s ^ 18 + (104633392718224315348973803907539862544617170760373291015625/38423740401308299149690117974876859978488676876288:ℝ) * s ^ 19 + (441021981925022732832388405228291239536961614781944580078125/239081051385918305820294067399233795421707322785792:ℝ) * s ^ 20 + (-250617197820178135203250794758585951176674571664058441162109375/78691820341879396658565361612547809235944810242637824:ℝ) * s ^ 21 + (24682781669167362910526938896127278726912256687234219085693359375/2518138250940140693074091571601529895550233927764410368:ℝ) * s ^ 22 + (-51040685681235052722937651942676795574326422593008699849334716796875/2256251872842366060994386048154970786413009599276911689728:ℝ) * s ^ 23 + (-55813906082053599337405093555736614084475619178295109600982666015625/7019450271065138856426978816482131335507140975528169701376:ℝ) * s ^ 24 + (57445230800241083015733145267683501519852573402820883501013580322265625/4043203356133519981301939798293707649252113201904225747992576:ℝ) * s ^ 25 + (-5156026507335777787092775004517708280360884785516937966363961639404296875/129382507396272639401662073545398644776067622460935223935762432:ℝ) * s ^ 26 + (77395552359453602324414227253532502643791914907267119699192787939605712890625/927413813016482279231113743173417485754852717799983685171545112576:ℝ) * s ^ 27

noncomputable def zeroR2Theta (s : ℝ) : ℝ := (-598520377625/228304355328:ℝ) + (66572562620375/18786186952704:ℝ) * s ^ 1 + (-29023832002793125/1402701959135232:ℝ) * s ^ 2 + (11799101146878770723125/67868331590799065088:ℝ) * s ^ 3 + (2460233424637890625/27960891005730816:ℝ) * s ^ 4 + (-15708493671126953125/111843564022923264:ℝ) * s ^ 5 + (900533730106298828125/1342122768275079168:ℝ) * s ^ 6 + (-1261703218248039794921875/338214937605319950336:ℝ) * s ^ 7

theorem zeroPTheta_id (s : ℝ) : zeroPTheta s ^ 8 + -(5 / 32) * s * zeroPTheta s ^ 6 +
    1105 / 6144 * s ^ 2 * zeroPTheta s ^ 4 + -(82825 / 65536) * s ^ 3 * zeroPTheta s ^ 2 +
    1282031525 / 58720256 * s ^ 4 - zeroPTheta s ^ 7 = s ^ 5 * zeroRTheta s := by
  unfold zeroPTheta zeroRTheta; ring

theorem zeroT_id (s : ℝ) : zeroT s ^ 3 - zeroPTheta s ^ 2 = s ^ 5 * zeroR2Theta s := by
  unfold zeroT zeroPTheta zeroR2Theta; ring

theorem neg_rpow_three_halves_sq {x : ℝ} (hx : x ≤ 0) : ((-x) ^ (3 / 2 : ℝ)) ^ 2 = (-x) ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num

theorem neg_rpow_three_halves_two_thirds {x : ℝ} (hx : x ≤ 0) :
    ((-x) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) = -x := by
  rw [← Real.rpow_mul (by linarith)]; norm_num

/-- `x(t) = θ⁻¹(⅔t + π/4)`, so `t = (3/2)(θ(x) − π/4)`. -/
noncomputable def airyThetaX (t : ℝ) : ℝ := invIic airyTheta (2 / 3 * t + π / 4)

theorem airyThetaX_spec {t : ℝ} (ht : 0 ≤ t) :
    airyThetaX t < 0 ∧ airyTheta (airyThetaX t) = 2 / 3 * t + π / 4 := by
  have hs : airyTheta 0 < 2 / 3 * t + π / 4 := by rw [airyTheta_zero]; nlinarith [Real.pi_pos]
  exact ⟨invIic_neg continuous_airyTheta exists_airyTheta_ge hs,
    (invIic_spec continuous_airyTheta exists_airyTheta_ge hs.le).2⟩

/-- `θ(x) ≤ π/4 + ⅔|x|^{3/2}` (9.8.22 with no terms). -/
theorem airyTheta_le {x : ℝ} (hx : x < 0) : airyTheta x ≤ π / 4 + 2 / 3 * (-x) ^ (3 / 2 : ℝ) := by
  have h := (dlmf_9_8_22_bound hx 0).1
  simp only [Finset.range_zero, Finset.sum_empty, add_zero, mul_one, zero_add, pow_one] at h
  linarith

theorem airyThetaV_ge {t : ℝ} (ht : 0 ≤ t) : t ≤ (-airyThetaX t) ^ (3 / 2 : ℝ) := by
  obtain ⟨hx, hθ⟩ := airyThetaX_spec ht
  have := airyTheta_le hx
  linarith

theorem tendsto_airyThetaV : Tendsto (fun t => (-airyThetaX t) ^ (3 / 2 : ℝ)) atTop atTop := by
  have h : ∀ᶠ t in atTop, id t ≤ (-airyThetaX t) ^ (3 / 2 : ℝ) := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact airyThetaV_ge ht
  exact tendsto_atTop_mono' atTop h tendsto_id

/-- `t = G(v) + O(v^{−9})` for `θ`. -/
theorem airyThetaV_err : ∀ᶠ t in atTop, |t - phaseG (-(5 / 32)) (1105 / 6144) (-(82825 / 65536))
    (1282031525 / 58720256) ((-airyThetaX t) ^ (3 / 2 : ℝ))| ≤
      airyThetaCoeff 4 / ((-airyThetaX t) ^ (3 / 2 : ℝ)) ^ 9 := by
  filter_upwards [eventually_ge_atTop 0] with t ht
  obtain ⟨hx, hθ⟩ := airyThetaX_spec ht
  set x := airyThetaX t
  set v := (-x) ^ (3 / 2 : ℝ) with hv
  have hx' : 0 < -x := by linarith
  have hv0 : 0 < v := by positivity
  have hv2 : v ^ 2 = (-x) ^ 3 := neg_rpow_three_halves_sq hx.le
  have h3 : x ^ 3 = -v ^ 2 := by rw [hv2]; ring
  have h := dlmf_9_8_22_bound hx 4
  obtain ⟨c0, c1, c2, c3⟩ := airyThetaCoeff_vals
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c0, c1, c2, c3]
    at h
  have e3 : x ^ (3 * (0 + 1)) = -v ^ 2 := by simpa using h3
  have e6 : x ^ (3 * (1 + 1)) = v ^ 4 := by
    rw [show 3 * (1 + 1) = 3 * 2 by norm_num, pow_mul, h3]; ring
  have e9 : x ^ (3 * (2 + 1)) = -v ^ 6 := by
    rw [show 3 * (2 + 1) = 3 * 3 by norm_num, pow_mul, h3]; ring
  have e12 : x ^ (3 * (3 + 1)) = v ^ 8 := by
    rw [show 3 * (3 + 1) = 3 * 4 by norm_num, pow_mul, h3]; ring
  have e15 : (-x) ^ (3 * (4 + 1)) = v ^ 10 := by
    rw [show 3 * (4 + 1) = 3 * 5 by norm_num, pow_mul, ← hv2]; ring
  rw [e3, e6, e9, e12, e15, ← hv] at h
  rw [hθ] at h
  have hG : 2 / 3 * v * (1 + (5 / 32 / -v ^ 2 + 1105 / 6144 / v ^ 4 + 82825 / 65536 / -v ^ 6 +
      1282031525 / 58720256 / v ^ 8)) = 2 / 3 * phaseG (-(5 / 32)) (1105 / 6144) (-(82825 / 65536))
        (1282031525 / 58720256) v := by
    unfold phaseG; field_simp; ring
  rw [hG] at h
  have hc4 : 2 / 3 * v * airyThetaCoeff 4 / v ^ 10 = 2 / 3 * (airyThetaCoeff 4 / v ^ 9) := by
    field_simp
  rw [hc4] at h
  obtain ⟨h1, h2⟩ := h
  rw [abs_le]
  constructor <;> nlinarith

/-- **T expansion of the `θ`-inverse**: `x(t) = −T(t) + O(t^{2/3−10})`. -/
theorem airyThetaX_asymp : ∃ C, ∀ᶠ t in atTop,
    |airyThetaX t + t ^ (2 / 3 : ℝ) * zeroT (1 / t ^ 2)| ≤ C * t ^ (2 / 3 : ℝ) / t ^ 10 := by
  have hp : Continuous zeroPTheta := by unfold zeroPTheta; fun_prop
  have hR : Continuous zeroRTheta := by unfold zeroRTheta; fun_prop
  have hR2 : Continuous zeroR2Theta := by unfold zeroR2Theta; fun_prop
  have hT : Continuous zeroT := by unfold zeroT; fun_prop
  obtain ⟨C₀, hC₀⟩ := inv_asymp tendsto_airyThetaV airyThetaV_err hp (by simp [zeroPTheta]) hR
    zeroPTheta_id
  obtain ⟨C, hC⟩ := twothirds_asymp tendsto_airyThetaV hp (by simp [zeroPTheta]) hT
    (by simp [zeroT]) hR2 zeroT_id hC₀
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 0] with t h ht
  rw [neg_rpow_three_halves_two_thirds (airyThetaX_spec ht).1.le] at h
  rw [show airyThetaX t + t ^ (2 / 3 : ℝ) * zeroT (1 / t ^ 2) =
    -(-airyThetaX t - t ^ (2 / 3 : ℝ) * zeroT (1 / t ^ 2)) by ring, abs_neg]
  exact h

theorem tendsto_zero_t (c : ℝ) : Tendsto (fun k : ℕ => 3 / 8 * π * (4 * k - c)) atTop atTop := by
  have := tendsto_natCast_atTop_atTop (R := ℝ)
  have h : Tendsto (fun k : ℕ => 4 * (k : ℝ) - c) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (this.const_mul_atTop (by norm_num))
  exact h.const_mul_atTop (by positivity)

/-- **DLMF 9.9.6**: `a_k = −T((3π/8)(4k − 1))`, with `T(t) = t^{2/3}(1 + (5/48)t^{−2} − (5/36)t^{−4}
+ (77125/82944)t^{−6} − (108056875/6967296)t^{−8} + O(t^{−10}))` (9.9.18). -/
theorem dlmf_9_9_6 : ∃ C, ∀ᶠ k : ℕ in atTop,
    |airyZeroA k + (3 / 8 * π * (4 * k - 1)) ^ (2 / 3 : ℝ) *
      zeroT (1 / (3 / 8 * π * (4 * k - 1)) ^ 2)| ≤
        C * (3 / 8 * π * (4 * k - 1)) ^ (2 / 3 : ℝ) / (3 / 8 * π * (4 * k - 1)) ^ 10 := by
  obtain ⟨C, hC⟩ := airyThetaX_asymp
  refine ⟨C, ?_⟩
  filter_upwards [(tendsto_zero_t 1).eventually hC, eventually_ge_atTop 1] with k h hk
  have e : airyZeroA k = airyThetaX (3 / 8 * π * (4 * k - 1)) := by
    rw [airyZeroA, airyThetaX]; congr 1; ring
  rw [e]; exact h

/-- **DLMF 9.9.10**: `b_k = −T((3π/8)(4k − 3))`. -/
theorem dlmf_9_9_10 : ∃ C, ∀ᶠ k : ℕ in atTop,
    |airyZeroB k + (3 / 8 * π * (4 * k - 3)) ^ (2 / 3 : ℝ) *
      zeroT (1 / (3 / 8 * π * (4 * k - 3)) ^ 2)| ≤
        C * (3 / 8 * π * (4 * k - 3)) ^ (2 / 3 : ℝ) / (3 / 8 * π * (4 * k - 3)) ^ 10 := by
  obtain ⟨C, hC⟩ := airyThetaX_asymp
  refine ⟨C, ?_⟩
  filter_upwards [(tendsto_zero_t 3).eventually hC] with k h
  have e : airyZeroB k = airyThetaX (3 / 8 * π * (4 * k - 3)) := by
    rw [airyZeroB, airyThetaX]; congr 1; ring
  rw [e]; exact h

/-! ### The zeros of `Ai′` and `Bi′`: `U(t)` -/

/-- The inversion polynomial for `ϕ`. -/
noncomputable def zeroPPhi (s : ℝ) : ℝ :=
  1 - 7 / 32 * s + 1169 / 6144 * s ^ 2 - 1301573 / 983040 * s ^ 3 + 2847001661 / 125829120 * s ^ 4

/-- `U(t)/t^{2/3}` to order `t^{−8}` (9.9.19). -/
noncomputable def zeroU (s : ℝ) : ℝ :=
  1 - 7 / 48 * s + 35 / 288 * s ^ 2 - 181223 / 207360 * s ^ 3 + 18683371 / 1244160 * s ^ 4

noncomputable def zeroRPhi (s : ℝ) : ℝ := (-8252818973/188743680:ℝ) + (6844984776679/77309411328:ℝ) * s ^ 1 + (-1615048938834653/3435973836800:ℝ) * s ^ 2 + (618009139444084791613/142496706959769600:ℝ) * s ^ 3 + (-469373314588549406749/71248353479884800:ℝ) * s ^ 4 + (55415963949224141008819969/4377498837804122112000:ℝ) * s ^ 5 + (-1280918066808637143983820073/23346660468288651264000:ℝ) * s ^ 6 + (1853053982200913130433613546539/5976745079881894723584000:ℝ) * s ^ 7 + (-9584769108027180637369225964713/23906980319527578894336000:ℝ) * s ^ 8 + (298034501515771036771488895818401899/413112619921436563294126080000:ℝ) * s ^ 9 + (-7258909671799093323663788544890915051/2643920767497194005082406912000:ℝ) * s ^ 10 + (241314896225150007209659047090620241563707/20305311494378449959032885084160000:ℝ) * s ^ 11 + (-2590271449353736685413405854529922719462559/203053114943784499590328850841600000:ℝ) * s ^ 12 + (11182331380170854582642591250432686547654893399/519815974256088318951241858154496000000:ℝ) * s ^ 13 + (-829140696815211406620312534409124324510756352119/11089407450796550804293159640629248000000:ℝ) * s ^ 14 + (1128840323783965657743096323147451297400807217145727/4258332461105875508848573302001631232000000:ℝ) * s ^ 15 + (-4789060378344481973190525241857364946905654877324581/21291662305529377544242866510008156160000000:ℝ) * s ^ 16 + (7776372862676889494013151800862254368220332900676102703/21802662200862082605304695306248351907840000000:ℝ) * s ^ 17 + (-67124682357449773051437421645870377645945671478208155073/58140432535632220280812520816662271754240000000:ℝ) * s ^ 18 + (3070868909584506932481772201683284888314397341643237184166159/893037043747310903513280319743932494145126400000000:ℝ) * s ^ 19 + (-1657059210136581962026701125823080324615897008653465659851951/793810705553165247567360284216828883684556800000000:ℝ) * s ^ 20 + (5700744066755694471687804229447266466310472852368649671139373151/1828939865594492730395198094835573748009218867200000000:ℝ) * s ^ 21 + (-554932603660766405900919966471726402633587728721496970625444725931/58526075699023767372646339034738359936295003750400000000:ℝ) * s ^ 22 + (7176697939771570125995745615180558463780098918024128319538863217693/299653507579001688947949255857860402873830419202048000000:ℝ) * s ^ 23 + (-26555270542061791130368163775065680754384384857608768847414427631083/3329483417544463210532769509531782254153671324467200000000:ℝ) * s ^ 24 + (21490975903840183351822857189762266679664281590973896945094763621447111/1917782448505610809266875237490306578392514682893107200000000:ℝ) * s ^ 25 + (-1973252104348113586369182941222585979922014494251080783641408068916194633/61369038352179545896540007599689810508560469852579430400000000:ℝ) * s ^ 26 + (4316202025280813832654588557747869428417221251208270256122607337877482546081/62841895272631854998056967782082365960765921129041336729600000000:ℝ) * s ^ 27

noncomputable def zeroR2Phi (s : ℝ) : ℝ := (-560412672631/163074539520:ℝ) + (1846223494555223/469654673817600:ℝ) * s ^ 1 + (-104196501092820031/5009649854054400:ℝ) * s ^ 2 + (6129348441095413722013/34626699791224012800:ℝ) * s ^ 3 + (-970927516847383487/8916100448256000:ℝ) * s ^ 4 + (2079682158322994659/17832200896512000:ℝ) * s ^ 5 + (-63259213940657992943/106993205379072000:ℝ) * s ^ 6 + (6521773523347948473811/1925877696823296000:ℝ) * s ^ 7

theorem zeroPPhi_id (s : ℝ) : zeroPPhi s ^ 8 + 7 / 32 * s * zeroPPhi s ^ 6 +
    -(1463 / 6144) * s ^ 2 * zeroPPhi s ^ 4 + 495271 / 327680 * s ^ 3 * zeroPPhi s ^ 2 +
    -(206530429 / 8388608) * s ^ 4 - zeroPPhi s ^ 7 = s ^ 5 * zeroRPhi s := by
  unfold zeroPPhi zeroRPhi; ring

theorem zeroU_id (s : ℝ) : zeroU s ^ 3 - zeroPPhi s ^ 2 = s ^ 5 * zeroR2Phi s := by
  unfold zeroU zeroPPhi zeroR2Phi; ring

/-- `x(t) = ϕ⁻¹(⅔t − π/4)`. -/
noncomputable def airyPhiX (t : ℝ) : ℝ := invIic airyPhi (2 / 3 * t - π / 4)

theorem airyPhiX_spec {t : ℝ} (ht : 1 ≤ t) :
    airyPhiX t < 0 ∧ airyPhi (airyPhiX t) = 2 / 3 * t - π / 4 := by
  have hs : airyPhi 0 < 2 / 3 * t - π / 4 := by rw [airyPhi_zero]; nlinarith [Real.pi_lt_four]
  exact ⟨invIic_neg continuous_airyPhi exists_airyPhi_ge hs,
    (invIic_spec continuous_airyPhi exists_airyPhi_ge hs.le).2⟩

/-- `ϕ(x) ≤ −π/4 + ⅔|x|^{3/2}(1 + (7/32)|x|^{−3})` (9.8.23 with one term). -/
theorem airyPhi_le {x : ℝ} (hx : x < 0) :
    airyPhi x ≤ -(π / 4) + 2 / 3 * (-x) ^ (3 / 2 : ℝ) * (1 + 7 / 32 / (-x) ^ 3) := by
  have h := (dlmf_9_8_23_bound hx 1).1
  simp only [Finset.sum_range_one, pow_one, airyPhiCoeff_vals.1] at h
  have e : -(7 / 32 : ℝ) / x ^ (3 * (0 + 1)) = 7 / 32 / (-x) ^ 3 := by
    rw [show 3 * (0 + 1) = 3 by norm_num, show (-x) ^ 3 = -x ^ 3 by ring, div_neg, neg_div]
  rw [e] at h
  linarith

theorem tendsto_airyPhiV : Tendsto (fun t => (-airyPhiX t) ^ (3 / 2 : ℝ)) atTop atTop := by
  have hbd : ∀ᶠ t in atTop, t / 2 ≤ (-airyPhiX t) ^ (3 / 2 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1,
      eventually_ge_atTop (3 / 2 * (airyPhi (-1) + π / 4) + 1)] with t ht ht'
    obtain ⟨hx, hϕ⟩ := airyPhiX_spec ht
    have hx1 : airyPhiX t ≤ -1 := by
      by_contra hc; push Not at hc
      have := airyPhi_strictAntiOn.antitoneOn (show (-1 : ℝ) ∈ Set.Iic 0 by norm_num)
        (show airyPhiX t ∈ Set.Iic 0 from hx.le) hc.le
      rw [hϕ] at this; linarith
    have h := airyPhi_le hx
    rw [hϕ] at h
    have h1 : (1 : ℝ) ≤ (-airyPhiX t) ^ 3 := one_le_pow₀ (by linarith)
    have hv1 : (1 : ℝ) ≤ (-airyPhiX t) ^ (3 / 2 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have he : 7 / 32 / (-airyPhiX t) ^ 3 ≤ 7 / 32 := div_le_self (by norm_num) h1
    have : (-airyPhiX t) ^ (3 / 2 : ℝ) * (1 + 7 / 32 / (-airyPhiX t) ^ 3) ≤
        (-airyPhiX t) ^ (3 / 2 : ℝ) * (39 / 32) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
    nlinarith
  exact tendsto_atTop_mono' atTop hbd (tendsto_id.atTop_div_const two_pos)

/-- `t = G(v) + O(v^{−9})` for `ϕ`. -/
theorem airyPhiV_err : ∀ᶠ t in atTop, |t - phaseG (7 / 32) (-(1463 / 6144)) (495271 / 327680)
    (-(206530429 / 8388608)) ((-airyPhiX t) ^ (3 / 2 : ℝ))| ≤
      -airyPhiCoeff 4 / ((-airyPhiX t) ^ (3 / 2 : ℝ)) ^ 9 := by
  filter_upwards [eventually_ge_atTop 1] with t ht
  obtain ⟨hx, hϕ⟩ := airyPhiX_spec ht
  set x := airyPhiX t
  set v := (-x) ^ (3 / 2 : ℝ) with hv
  have hx' : 0 < -x := by linarith
  have hv0 : 0 < v := by positivity
  have hv2 : v ^ 2 = (-x) ^ 3 := neg_rpow_three_halves_sq hx.le
  have h3 : x ^ 3 = -v ^ 2 := by rw [hv2]; ring
  have h := dlmf_9_8_23_bound hx 4
  obtain ⟨c0, c1, c2, c3⟩ := airyPhiCoeff_vals
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c0, c1, c2, c3]
    at h
  have e3 : x ^ (3 * (0 + 1)) = -v ^ 2 := by simpa using h3
  have e6 : x ^ (3 * (1 + 1)) = v ^ 4 := by
    rw [show 3 * (1 + 1) = 3 * 2 by norm_num, pow_mul, h3]; ring
  have e9 : x ^ (3 * (2 + 1)) = -v ^ 6 := by
    rw [show 3 * (2 + 1) = 3 * 3 by norm_num, pow_mul, h3]; ring
  have e12 : x ^ (3 * (3 + 1)) = v ^ 8 := by
    rw [show 3 * (3 + 1) = 3 * 4 by norm_num, pow_mul, h3]; ring
  have e15 : (-x) ^ (3 * (4 + 1)) = v ^ 10 := by
    rw [show 3 * (4 + 1) = 3 * 5 by norm_num, pow_mul, ← hv2]; ring
  rw [e3, e6, e9, e12, e15, ← hv, hϕ] at h
  have hG : 2 / 3 * v * (1 + (-(7 / 32) / -v ^ 2 + -(1463 / 6144) / v ^ 4 +
      -(495271 / 327680) / -v ^ 6 + -(206530429 / 8388608) / v ^ 8)) =
      2 / 3 * phaseG (7 / 32) (-(1463 / 6144)) (495271 / 327680) (-(206530429 / 8388608)) v := by
    unfold phaseG; field_simp; ring
  rw [hG] at h
  have hc4 : 2 / 3 * v * -airyPhiCoeff 4 / v ^ 10 = 2 / 3 * (-airyPhiCoeff 4 / v ^ 9) := by
    field_simp
  rw [hc4] at h
  obtain ⟨h1, h2⟩ := h
  rw [abs_le]
  constructor <;> nlinarith

/-- **U expansion of the `ϕ`-inverse**: `x(t) = −U(t) + O(t^{2/3−10})`. -/
theorem airyPhiX_asymp : ∃ C, ∀ᶠ t in atTop,
    |airyPhiX t + t ^ (2 / 3 : ℝ) * zeroU (1 / t ^ 2)| ≤ C * t ^ (2 / 3 : ℝ) / t ^ 10 := by
  have hp : Continuous zeroPPhi := by unfold zeroPPhi; fun_prop
  have hR : Continuous zeroRPhi := by unfold zeroRPhi; fun_prop
  have hR2 : Continuous zeroR2Phi := by unfold zeroR2Phi; fun_prop
  have hU : Continuous zeroU := by unfold zeroU; fun_prop
  obtain ⟨C₀, hC₀⟩ := inv_asymp tendsto_airyPhiV airyPhiV_err hp (by simp [zeroPPhi]) hR
    zeroPPhi_id
  obtain ⟨C, hC⟩ := twothirds_asymp tendsto_airyPhiV hp (by simp [zeroPPhi]) hU
    (by simp [zeroU]) hR2 zeroU_id hC₀
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with t h ht
  rw [neg_rpow_three_halves_two_thirds (airyPhiX_spec ht).1.le] at h
  rw [show airyPhiX t + t ^ (2 / 3 : ℝ) * zeroU (1 / t ^ 2) =
    -(-airyPhiX t - t ^ (2 / 3 : ℝ) * zeroU (1 / t ^ 2)) by ring, abs_neg]
  exact h

/-- **DLMF 9.9.8**: `a′_k = −U((3π/8)(4k − 3))` (9.9.19 to `t^{−8}`). -/
theorem dlmf_9_9_8 : ∃ C, ∀ᶠ k : ℕ in atTop,
    |airyZeroAD k + (3 / 8 * π * (4 * k - 3)) ^ (2 / 3 : ℝ) *
      zeroU (1 / (3 / 8 * π * (4 * k - 3)) ^ 2)| ≤
        C * (3 / 8 * π * (4 * k - 3)) ^ (2 / 3 : ℝ) / (3 / 8 * π * (4 * k - 3)) ^ 10 := by
  obtain ⟨C, hC⟩ := airyPhiX_asymp
  refine ⟨C, ?_⟩
  filter_upwards [(tendsto_zero_t 3).eventually hC] with k h
  have e : airyZeroAD k = airyPhiX (3 / 8 * π * (4 * k - 3)) := by
    rw [airyZeroAD, airyPhiX]; congr 1; ring
  rw [e]; exact h

/-- **DLMF 9.9.12**: `b′_k = −U((3π/8)(4k − 1))`. -/
theorem dlmf_9_9_12 : ∃ C, ∀ᶠ k : ℕ in atTop,
    |airyZeroBD k + (3 / 8 * π * (4 * k - 1)) ^ (2 / 3 : ℝ) *
      zeroU (1 / (3 / 8 * π * (4 * k - 1)) ^ 2)| ≤
        C * (3 / 8 * π * (4 * k - 1)) ^ (2 / 3 : ℝ) / (3 / 8 * π * (4 * k - 1)) ^ 10 := by
  obtain ⟨C, hC⟩ := airyPhiX_asymp
  refine ⟨C, ?_⟩
  filter_upwards [(tendsto_zero_t 1).eventually hC] with k h
  have e : airyZeroBD k = airyPhiX (3 / 8 * π * (4 * k - 1)) := by
    rw [airyZeroBD, airyPhiX]; congr 1; ring
  rw [e]; exact h

/-! ### Moduli: `V(t)`, `W(t)` -/

/-- `|a^{−m} − b^{−m}| ≤ m|a − b|/c^{m+1}` for `a, b ≥ c > 0`. -/
theorem abs_inv_pow_sub_le {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) (m : ℕ) :
    |1 / a ^ m - 1 / b ^ m| ≤ m * |a - b| / c ^ (m + 1) := by
  have ha0 : 0 < a := hc.trans_le ha
  have hb0 : 0 < b := hc.trans_le hb
  have e : 1 / a ^ m - 1 / b ^ m =
      (b - a) * ∑ i ∈ range m, 1 / (b ^ (m - i) * a ^ (i + 1)) := by
    rw [Finset.mul_sum]
    have hg : b ^ m - a ^ m = (b - a) * ∑ i ∈ range m, b ^ i * a ^ (m - 1 - i) := by
      rw [mul_comm, geom_sum₂_mul]
    have h1 : 1 / a ^ m - 1 / b ^ m = (b ^ m - a ^ m) / (a ^ m * b ^ m) := by
      field_simp
    rw [h1, hg, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have e1 : b ^ m = b ^ (m - i) * b ^ i := by rw [← pow_add]; congr 1; omega
    have e2 : a ^ m = a ^ (m - 1 - i) * a ^ (i + 1) := by rw [← pow_add]; congr 1; omega
    rw [e1, e2]
    field_simp
  rw [e, abs_mul, abs_sub_comm]
  have hS : |∑ i ∈ range m, 1 / (b ^ (m - i) * a ^ (i + 1))| ≤ m / c ^ (m + 1) := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => by positivity)]
    calc ∑ i ∈ range m, 1 / (b ^ (m - i) * a ^ (i + 1)) ≤ ∑ _i ∈ range m, 1 / c ^ (m + 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' := Finset.mem_range.1 hi
          have : c ^ (m + 1) ≤ b ^ (m - i) * a ^ (i + 1) := by
            rw [show c ^ (m + 1) = c ^ (m - i) * c ^ (i + 1) by rw [← pow_add]; congr 1; omega]
            exact mul_le_mul (pow_le_pow_left₀ hc.le hb _) (pow_le_pow_left₀ hc.le ha _)
              (by positivity) (by positivity)
          exact one_div_le_one_div_of_le (by positivity) this
      _ = m / c ^ (m + 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  calc |a - b| * |∑ i ∈ range m, 1 / (b ^ (m - i) * a ^ (i + 1))| ≤ |a - b| * (m / c ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left hS (abs_nonneg _)
    _ = _ := by ring

/-- `D(w) = 1 + d₁/w² + d₂/w⁴ + d₃/w⁶ + d₄/w⁸`. -/
noncomputable def modD (d₁ d₂ d₃ d₄ w : ℝ) : ℝ := 1 + d₁ / w ^ 2 + d₂ / w ^ 4 + d₃ / w ^ 6 + d₄ / w ^ 8

theorem abs_modD_sub_le (d₁ d₂ d₃ d₄ : ℝ) {a b c : ℝ} (hc : 1 ≤ c) (ha : c ≤ a) (hb : c ≤ b) :
    |modD d₁ d₂ d₃ d₄ a - modD d₁ d₂ d₃ d₄ b| ≤
      (2 * |d₁| + 4 * |d₂| + 6 * |d₃| + 8 * |d₄|) * |a - b| / c ^ 3 := by
  have hc0 : 0 < c := by linarith
  have h : ∀ (d : ℝ) (m : ℕ), 2 ≤ m → |d / a ^ m - d / b ^ m| ≤ |d| * (m * |a - b| / c ^ 3) := by
    intro d m hm
    rw [show d / a ^ m - d / b ^ m = d * (1 / a ^ m - 1 / b ^ m) by ring, abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_inv_pow_sub_le hc0 ha hb m).trans ?_) (abs_nonneg _)
    gcongr; omega
  have h2 := h d₁ 2 le_rfl; have h4 := h d₂ 4 (by norm_num)
  have h6 := h d₃ 6 (by norm_num); have h8 := h d₄ 8 (by norm_num)
  unfold modD
  calc |1 + d₁ / a ^ 2 + d₂ / a ^ 4 + d₃ / a ^ 6 + d₄ / a ^ 8 -
        (1 + d₁ / b ^ 2 + d₂ / b ^ 4 + d₃ / b ^ 6 + d₄ / b ^ 8)|
      = |(d₁ / a ^ 2 - d₁ / b ^ 2) + (d₂ / a ^ 4 - d₂ / b ^ 4) + (d₃ / a ^ 6 - d₃ / b ^ 6) +
          (d₄ / a ^ 8 - d₄ / b ^ 8)| := by ring_nf
    _ ≤ |d₁ / a ^ 2 - d₁ / b ^ 2| + |d₂ / a ^ 4 - d₂ / b ^ 4| + |d₃ / a ^ 6 - d₃ / b ^ 6| +
          |d₄ / a ^ 8 - d₄ / b ^ 8| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ _ := by
        push_cast at h2 h4 h6 h8
        have e : |d₁| * (2 * |a - b| / c ^ 3) + |d₂| * (4 * |a - b| / c ^ 3) +
            |d₃| * (6 * |a - b| / c ^ 3) + |d₄| * (8 * |a - b| / c ^ 3) =
            (2 * |d₁| + 4 * |d₂| + 6 * |d₃| + 8 * |d₄|) * |a - b| / c ^ 3 := by ring
        linarith

theorem modD_mul_eq (d₁ d₂ d₃ d₄ : ℝ) {t q : ℝ} (ht : t ≠ 0) (hq : q ≠ 0) :
    modD d₁ d₂ d₃ d₄ (t * q) = (q ^ 8 + d₁ * (1 / t ^ 2) * q ^ 6 + d₂ * (1 / t ^ 2) ^ 2 * q ^ 4 +
      d₃ * (1 / t ^ 2) ^ 3 * q ^ 2 + d₄ * (1 / t ^ 2) ^ 4) / q ^ 8 := by
  unfold modD; field_simp

theorem rpow_sixth_pow {t : ℝ} (ht : 0 ≤ t) : (t ^ (1 / 6 : ℝ)) ^ 6 = t := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; norm_num

/-- The perturbation `δ = D − D_p(s)` is `O(t^{−10})`. -/
theorem modD_pert {v D : ℝ → ℝ} {d₁ d₂ d₃ d₄ K C₀ : ℝ}
    (hD : ∀ᶠ t in atTop, |D t - modD d₁ d₂ d₃ d₄ (v t)| ≤ K / v t ^ 10)
    {p Dp R₃ : ℝ → ℝ} (hp : Continuous p) (hp0 : p 0 = 1) (hR₃ : Continuous R₃)
    (hd : ∀ᶠ t in atTop, |v t - t * p (1 / t ^ 2)| ≤ C₀ / t ^ 9)
    (hid₃ : ∀ s, p s ^ 8 * Dp s - (p s ^ 8 + d₁ * s * p s ^ 6 + d₂ * s ^ 2 * p s ^ 4 +
      d₃ * s ^ 3 * p s ^ 2 + d₄ * s ^ 4) = s ^ 5 * R₃ s) :
    ∃ B, ∀ᶠ t in atTop, |D t - Dp (1 / t ^ 2)| ≤ B / t ^ 10 ∧ t / 4 ≤ v t := by
  obtain ⟨CR, hCR⟩ := eventually_abs_le_of_continuous hR₃
  set L := 2 * |d₁| + 4 * |d₂| + 6 * |d₃| + 8 * |d₄|
  refine ⟨|K| * 4 ^ 10 + 64 * L * |C₀| + 256 * |CR|, ?_⟩
  filter_upwards [hD, hd, hCR, eventually_between_of_continuous hp hp0,
    eventually_ge_atTop (4 * (|C₀| + 1))] with t hDt hdt hRt ⟨hq1, hq2⟩ ht
  have ht4 : 4 ≤ t := by nlinarith [abs_nonneg C₀]
  have ht0 : 0 < t := by linarith
  set q := p (1 / t ^ 2)
  have hq0 : 0 < q := by linarith
  have hC₀t : |v t - t * q| ≤ |C₀| / t ^ 9 :=
    hdt.trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
  have hsmall : |C₀| / t ^ 9 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : t ≤ t ^ 9 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith [abs_nonneg C₀]
  have hvt : t / 4 ≤ v t := by
    have := (abs_le.1 (hC₀t.trans hsmall)).1
    nlinarith
  refine ⟨?_, hvt⟩
  have hc1 : 1 ≤ t / 4 := by linarith
  have hvq : t / 4 ≤ t * q := by nlinarith
  -- three pieces
  have ha : |modD d₁ d₂ d₃ d₄ (v t) - modD d₁ d₂ d₃ d₄ (t * q)| ≤ 64 * L * |C₀| / t ^ 10 := by
    refine (abs_modD_sub_le d₁ d₂ d₃ d₄ hc1 hvt hvq).trans ?_
    have hL : 0 ≤ L := by positivity
    calc L * |v t - t * q| / (t / 4) ^ 3 ≤ L * (|C₀| / t ^ 9) / (t / 4) ^ 3 := by gcongr
      _ = 64 * L * |C₀| / t ^ 12 := by field_simp; ring
      _ ≤ 64 * L * |C₀| / t ^ 10 := by
          have : t ^ 10 ≤ t ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
          gcongr
  have hb : |modD d₁ d₂ d₃ d₄ (t * q) - Dp (1 / t ^ 2)| ≤ 256 * |CR| / t ^ 10 := by
    rw [modD_mul_eq d₁ d₂ d₃ d₄ ht0.ne' hq0.ne']
    have h3 := hid₃ (1 / t ^ 2)
    have e : (q ^ 8 + d₁ * (1 / t ^ 2) * q ^ 6 + d₂ * (1 / t ^ 2) ^ 2 * q ^ 4 +
        d₃ * (1 / t ^ 2) ^ 3 * q ^ 2 + d₄ * (1 / t ^ 2) ^ 4) / q ^ 8 - Dp (1 / t ^ 2) =
        -((1 / t ^ 2) ^ 5 * R₃ (1 / t ^ 2)) / q ^ 8 := by
      rw [← h3]; field_simp; ring
    rw [e, abs_div, abs_neg, abs_mul, abs_of_pos (pow_pos hq0 8),
      abs_of_pos (by positivity : (0 : ℝ) < (1 / t ^ 2) ^ 5)]
    have hq8 : (1 / 2 : ℝ) ^ 8 ≤ q ^ 8 := pow_le_pow_left₀ (by norm_num) hq1 8
    rw [div_le_div_iff₀ (pow_pos hq0 8) (by positivity)]
    have hR0 : |R₃ (1 / t ^ 2)| ≤ |CR| := hRt.trans (le_abs_self _)
    calc (1 / t ^ 2) ^ 5 * |R₃ (1 / t ^ 2)| * t ^ 10 = |R₃ (1 / t ^ 2)| := by field_simp
      _ ≤ 256 * |CR| * (1 / 2) ^ 8 := by linarith
      _ ≤ 256 * |CR| * q ^ 8 := by gcongr
  have hc : |D t - modD d₁ d₂ d₃ d₄ (v t)| ≤ |K| * 4 ^ 10 / t ^ 10 := by
    refine hDt.trans ?_
    calc K / v t ^ 10 ≤ |K| / v t ^ 10 :=
          div_le_div_of_nonneg_right (le_abs_self K) (by positivity)
      _ ≤ |K| / (t / 4) ^ 10 := by gcongr
      _ = |K| * 4 ^ 10 / t ^ 10 := by field_simp
  calc |D t - Dp (1 / t ^ 2)| ≤ |D t - modD d₁ d₂ d₃ d₄ (v t)| +
        |modD d₁ d₂ d₃ d₄ (v t) - modD d₁ d₂ d₃ d₄ (t * q)| +
          |modD d₁ d₂ d₃ d₄ (t * q) - Dp (1 / t ^ 2)| := by
        refine (abs_sub_le _ (modD d₁ d₂ d₃ d₄ (t * q)) _).trans ?_
        gcongr
        exact abs_sub_le _ _ _
    _ ≤ |K| * 4 ^ 10 / t ^ 10 + 64 * L * |C₀| / t ^ 10 + 256 * |CR| / t ^ 10 := by
        gcongr
    _ = _ := by ring

theorem rpow_neg_half_pow_six {D : ℝ} (hD : 0 < D) : (D ^ (-(1 / 2) : ℝ)) ^ 6 = 1 / D ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hD.le, show (-(1 / 2) : ℝ) * ((6 : ℕ) : ℝ) = -3 by
    norm_num, Real.rpow_neg hD.le, one_div]
  norm_cast

/-- **The `V` step**: `v^{1/6} D^{−1/2} = t^{1/6} V_p(t^{−2}) + O(t^{1/6−10})`. -/
theorem sixth_asymp_V {v D : ℝ → ℝ} {d₁ d₂ d₃ d₄ K C₀ : ℝ}
    (hD : ∀ᶠ t in atTop, |D t - modD d₁ d₂ d₃ d₄ (v t)| ≤ K / v t ^ 10)
    {p Dp Vp R₃ R₄ : ℝ → ℝ} (hp : Continuous p) (hp0 : p 0 = 1) (hDp : Continuous Dp)
    (hDp0 : Dp 0 = 1) (hVp : Continuous Vp) (hVp0 : Vp 0 = 1) (hR₃ : Continuous R₃)
    (hR₄ : Continuous R₄)
    (hd : ∀ᶠ t in atTop, |v t - t * p (1 / t ^ 2)| ≤ C₀ / t ^ 9)
    (hid₃ : ∀ s, p s ^ 8 * Dp s - (p s ^ 8 + d₁ * s * p s ^ 6 + d₂ * s ^ 2 * p s ^ 4 +
      d₃ * s ^ 3 * p s ^ 2 + d₄ * s ^ 4) = s ^ 5 * R₃ s)
    (hid₄ : ∀ s, p s - Vp s ^ 6 * Dp s ^ 3 = s ^ 5 * R₄ s) :
    ∃ C, ∀ᶠ t in atTop, |v t ^ (1 / 6 : ℝ) * D t ^ (-(1 / 2) : ℝ) - t ^ (1 / 6 : ℝ) * Vp (1 / t ^ 2)| ≤
      C * t ^ (1 / 6 : ℝ) / t ^ 10 := by
  obtain ⟨B, hB⟩ := modD_pert hD hp hp0 hR₃ hd hid₃
  obtain ⟨CR, hCR⟩ := eventually_abs_le_of_continuous hR₄
  set B₂ := |C₀| + |CR| + 896 * |B|
  refine ⟨2048 * B₂, ?_⟩
  filter_upwards [hB, hd, hCR, eventually_between_of_continuous hp hp0,
    eventually_between_of_continuous hDp hDp0, eventually_between_of_continuous hVp hVp0,
    eventually_ge_atTop (4 * |B| + 4)] with t ⟨hδ, hvt⟩ hdt hRt ⟨hq1, hq2⟩ ⟨hD1, hD2⟩ ⟨hV1, hV2⟩ ht
  have ht1 : 1 ≤ t := by linarith [abs_nonneg B]
  have ht0 : 0 < t := by linarith
  set q := p (1 / t ^ 2)
  set Dq := Dp (1 / t ^ 2)
  set Vq := Vp (1 / t ^ 2)
  set Dt := D t
  have ht10 : t ≤ t ^ 10 := le_self_pow₀ ht1 (by norm_num)
  have hδ' : |Dt - Dq| ≤ |B| / t ^ 10 := hδ.trans (div_le_div_of_nonneg_right (le_abs_self _)
    (by positivity))
  have hδs : |B| / t ^ 10 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg B]
  have hDt1 : 1 / 4 ≤ Dt := by have := (abs_le.1 (hδ'.trans hδs)).1; linarith
  have hDt2 : Dt ≤ 9 / 4 := by have := (abs_le.1 (hδ'.trans hδs)).2; linarith
  have hv0 : 0 ≤ v t := by linarith
  set A := t ^ (1 / 6 : ℝ) with hA
  have hA0 : 0 < A := by positivity
  have hA6 : A ^ 6 = t := rpow_sixth_pow ht0.le
  have hf6 : (v t ^ (1 / 6 : ℝ) * Dt ^ (-(1 / 2) : ℝ)) ^ 6 = v t / Dt ^ 3 := by
    rw [mul_pow, rpow_sixth_pow hv0, rpow_neg_half_pow_six (by linarith)]; ring
  have hc : A / 2 ≤ A * Vq := by nlinarith
  have hb := abs_sub_le_of_pow (f := v t ^ (1 / 6 : ℝ) * Dt ^ (-(1 / 2) : ℝ))
    (by positivity) (by positivity : 0 < A / 2) hc (n := 6) (by norm_num)
  rw [hf6, mul_pow, hA6] at hb
  -- the numerator
  have hN : |v t - t * Vq ^ 6 * Dt ^ 3| ≤ B₂ / t ^ 9 := by
    have e : v t - t * Vq ^ 6 * Dt ^ 3 = (v t - t * q) + t * ((1 / t ^ 2) ^ 5 * R₄ (1 / t ^ 2)) +
        t * Vq ^ 6 * ((Dq - Dt) * (Dq ^ 2 + Dq * Dt + Dt ^ 2)) := by
      rw [← hid₄]; ring
    rw [e]
    have h1 : |v t - t * q| ≤ |C₀| / t ^ 9 :=
      hdt.trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
    have h2 : |t * ((1 / t ^ 2) ^ 5 * R₄ (1 / t ^ 2))| ≤ |CR| / t ^ 9 := by
      rw [abs_mul, abs_mul, abs_of_pos ht0, abs_of_pos (by positivity : (0 : ℝ) < (1 / t ^ 2) ^ 5)]
      rw [show t * ((1 / t ^ 2) ^ 5 * |R₄ (1 / t ^ 2)|) = |R₄ (1 / t ^ 2)| / t ^ 9 by field_simp]
      exact div_le_div_of_nonneg_right (hRt.trans (le_abs_self _)) (by positivity)
    have h3 : |t * Vq ^ 6 * ((Dq - Dt) * (Dq ^ 2 + Dq * Dt + Dt ^ 2))| ≤ 896 * |B| / t ^ 9 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos ht0, abs_of_pos (by positivity : (0 : ℝ) < Vq ^ 6),
        abs_sub_comm, abs_of_pos (by positivity : (0 : ℝ) < Dq ^ 2 + Dq * Dt + Dt ^ 2)]
      have hV6 : Vq ^ 6 ≤ 64 := by
        calc Vq ^ 6 ≤ 2 ^ 6 := pow_le_pow_left₀ (by linarith) hV2 6
          _ = 64 := by norm_num
      have hsq : Dq ^ 2 + Dq * Dt + Dt ^ 2 ≤ 14 := by nlinarith
      calc t * Vq ^ 6 * (|Dt - Dq| * (Dq ^ 2 + Dq * Dt + Dt ^ 2))
          ≤ t * 64 * (|B| / t ^ 10 * 14) := by gcongr
        _ = 896 * |B| / t ^ 9 := by field_simp; ring
    calc _ ≤ |v t - t * q| + |t * ((1 / t ^ 2) ^ 5 * R₄ (1 / t ^ 2))| +
          |t * Vq ^ 6 * ((Dq - Dt) * (Dq ^ 2 + Dq * Dt + Dt ^ 2))| := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          exact abs_add_le _ _
      _ ≤ |C₀| / t ^ 9 + |CR| / t ^ 9 + 896 * |B| / t ^ 9 := by gcongr
      _ = B₂ / t ^ 9 := by ring
  have hf6g6 : |v t / Dt ^ 3 - t * Vq ^ 6| ≤ 64 * B₂ / t ^ 9 := by
    have hD3 : (1 / 64 : ℝ) ≤ Dt ^ 3 := by
      calc (1 / 64 : ℝ) = (1 / 4) ^ 3 := by norm_num
        _ ≤ Dt ^ 3 := pow_le_pow_left₀ (by norm_num) hDt1 3
    rw [show v t / Dt ^ 3 - t * Vq ^ 6 = (v t - t * Vq ^ 6 * Dt ^ 3) / Dt ^ 3 by
      field_simp, abs_div, abs_of_pos (pow_pos (by linarith : (0 : ℝ) < Dt) 3),
      div_le_iff₀ (pow_pos (by linarith : (0 : ℝ) < Dt) 3)]
    calc |v t - t * Vq ^ 6 * Dt ^ 3| ≤ B₂ / t ^ 9 := hN
      _ = 64 * B₂ / t ^ 9 * (1 / 64) := by ring
      _ ≤ 64 * B₂ / t ^ 9 * Dt ^ 3 := by
          have : 0 ≤ B₂ := by positivity
          gcongr
  refine hb.trans ?_
  rw [show (6 : ℕ) - 1 = 5 by norm_num, div_le_iff₀ (by positivity)]
  calc |v t / Dt ^ 3 - t * Vq ^ 6| ≤ 64 * B₂ / t ^ 9 := hf6g6
    _ = 2048 * B₂ * A / t ^ 10 * (A / 2) ^ 5 := by
        rw [show 2048 * B₂ * A / t ^ 10 * (A / 2) ^ 5 = 64 * B₂ * A ^ 6 / t ^ 10 by ring, hA6]
        field_simp

theorem rpow_neg_sixth_pow {t : ℝ} (ht : 0 < t) : (t ^ (-(1 / 6) : ℝ)) ^ 6 = 1 / t := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, show (-(1 / 6) : ℝ) * ((6 : ℕ) : ℝ) = -1 by
    norm_num, Real.rpow_neg_one, one_div]

/-- **The `W` step**: `v^{−1/6} E^{−1/2} = t^{−1/6} W_p(t^{−2}) + O(t^{−1/6−10})`. -/
theorem sixth_asymp_W {v D : ℝ → ℝ} {d₁ d₂ d₃ d₄ K C₀ : ℝ}
    (hD : ∀ᶠ t in atTop, |D t - modD d₁ d₂ d₃ d₄ (v t)| ≤ K / v t ^ 10)
    {p Dp Wp R₃ R₄ : ℝ → ℝ} (hp : Continuous p) (hp0 : p 0 = 1) (hDp : Continuous Dp)
    (hDp0 : Dp 0 = 1) (hWp : Continuous Wp) (hWp0 : Wp 0 = 1) (hR₃ : Continuous R₃)
    (hR₄ : Continuous R₄)
    (hd : ∀ᶠ t in atTop, |v t - t * p (1 / t ^ 2)| ≤ C₀ / t ^ 9)
    (hid₃ : ∀ s, p s ^ 8 * Dp s - (p s ^ 8 + d₁ * s * p s ^ 6 + d₂ * s ^ 2 * p s ^ 4 +
      d₃ * s ^ 3 * p s ^ 2 + d₄ * s ^ 4) = s ^ 5 * R₃ s)
    (hid₄ : ∀ s, 1 - p s * Dp s ^ 3 * Wp s ^ 6 = s ^ 5 * R₄ s) :
    ∃ C, ∀ᶠ t in atTop, |v t ^ (-(1 / 6) : ℝ) * D t ^ (-(1 / 2) : ℝ) -
      t ^ (-(1 / 6) : ℝ) * Wp (1 / t ^ 2)| ≤ C * t ^ (-(1 / 6) : ℝ) / t ^ 10 := by
  obtain ⟨B, hB⟩ := modD_pert hD hp hp0 hR₃ hd hid₃
  obtain ⟨CR, hCR⟩ := eventually_abs_le_of_continuous hR₄
  set B₂ := |CR| + 512 * |C₀| + 2688 * |B|
  refine ⟨8192 * B₂, ?_⟩
  filter_upwards [hB, hd, hCR, eventually_between_of_continuous hp hp0,
    eventually_between_of_continuous hDp hDp0, eventually_between_of_continuous hWp hWp0,
    eventually_ge_atTop (4 * |B| + 4 * |C₀| + 4)] with t ⟨hδ, hvt⟩ hdt hRt ⟨hq1, hq2⟩ ⟨hD1, hD2⟩
      ⟨hW1, hW2⟩ ht
  have ht1 : 1 ≤ t := by linarith [abs_nonneg B, abs_nonneg C₀]
  have ht0 : 0 < t := by linarith
  set q := p (1 / t ^ 2)
  set Dq := Dp (1 / t ^ 2)
  set Wq := Wp (1 / t ^ 2)
  set Dt := D t
  have ht10 : t ≤ t ^ 10 := le_self_pow₀ ht1 (by norm_num)
  have ht9 : t ≤ t ^ 9 := le_self_pow₀ ht1 (by norm_num)
  have hδ' : |Dt - Dq| ≤ |B| / t ^ 10 := hδ.trans (div_le_div_of_nonneg_right (le_abs_self _)
    (by positivity))
  have hδs : |B| / t ^ 10 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg B, abs_nonneg C₀]
  have hDt1 : 1 / 4 ≤ Dt := by have := (abs_le.1 (hδ'.trans hδs)).1; linarith
  have hDt2 : Dt ≤ 9 / 4 := by have := (abs_le.1 (hδ'.trans hδs)).2; linarith
  have hv0 : 0 < v t := by linarith
  have h1 : |v t - t * q| ≤ |C₀| / t ^ 9 :=
    hdt.trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
  have hC1 : |C₀| / t ^ 9 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [abs_nonneg B, abs_nonneg C₀]
  have hv3 : v t ≤ 3 * t := by
    have := (abs_le.1 (h1.trans hC1)).2
    have : t * q ≤ t * 2 := mul_le_mul_of_nonneg_left hq2 ht0.le
    linarith
  set A := t ^ (1 / 6 : ℝ) with hA
  have hA0 : 0 < A := by positivity
  have hA6 : A ^ 6 = t := rpow_sixth_pow ht0.le
  have hAinv : t ^ (-(1 / 6) : ℝ) = 1 / A := by rw [Real.rpow_neg ht0.le, hA, inv_eq_one_div]
  rw [hAinv]
  have hf6 : (v t ^ (-(1 / 6) : ℝ) * Dt ^ (-(1 / 2) : ℝ)) ^ 6 = 1 / (v t * Dt ^ 3) := by
    rw [mul_pow, rpow_neg_sixth_pow hv0, rpow_neg_half_pow_six (by linarith)]; field_simp
  have hc : 1 / (2 * A) ≤ 1 / A * Wq := by
    rw [show 1 / A * Wq = Wq / A by ring, div_le_div_iff₀ (by positivity) hA0]
    have : A * 1 ≤ A * (2 * Wq) := mul_le_mul_of_nonneg_left (by linarith) hA0.le
    linarith
  have hb := abs_sub_le_of_pow (f := v t ^ (-(1 / 6) : ℝ) * Dt ^ (-(1 / 2) : ℝ))
    (by positivity) (by positivity : 0 < 1 / (2 * A)) hc (n := 6) (by norm_num)
  rw [hf6, mul_pow, show (1 / A) ^ 6 = 1 / t by rw [div_pow, one_pow, hA6]] at hb
  have hN : |t - v t * Dt ^ 3 * Wq ^ 6| ≤ B₂ / t ^ 9 := by
    have e : t - v t * Dt ^ 3 * Wq ^ 6 = t * ((1 / t ^ 2) ^ 5 * R₄ (1 / t ^ 2)) -
        (v t - t * q) * Dq ^ 3 * Wq ^ 6 - v t * Wq ^ 6 * ((Dt - Dq) * (Dt ^ 2 + Dt * Dq + Dq ^ 2)) := by
      rw [← hid₄]; ring
    rw [e]
    have hV6 : Wq ^ 6 ≤ 64 := by
      calc Wq ^ 6 ≤ 2 ^ 6 := pow_le_pow_left₀ (by linarith) hW2 6
        _ = 64 := by norm_num
    have hD3 : Dq ^ 3 ≤ 8 := by
      calc Dq ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (by linarith) hD2 3
        _ = 8 := by norm_num
    have e1 : |t * ((1 / t ^ 2) ^ 5 * R₄ (1 / t ^ 2))| ≤ |CR| / t ^ 9 := by
      rw [abs_mul, abs_mul, abs_of_pos ht0, abs_of_pos (by positivity : (0 : ℝ) < (1 / t ^ 2) ^ 5)]
      rw [show t * ((1 / t ^ 2) ^ 5 * |R₄ (1 / t ^ 2)|) = |R₄ (1 / t ^ 2)| / t ^ 9 by field_simp]
      exact div_le_div_of_nonneg_right (hRt.trans (le_abs_self _)) (by positivity)
    have e2 : |(v t - t * q) * Dq ^ 3 * Wq ^ 6| ≤ 512 * |C₀| / t ^ 9 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Dq ^ 3),
        abs_of_pos (by positivity : (0 : ℝ) < Wq ^ 6)]
      calc |v t - t * q| * Dq ^ 3 * Wq ^ 6 ≤ |C₀| / t ^ 9 * 8 * 64 := by gcongr
        _ = 512 * |C₀| / t ^ 9 := by ring
    have e3 : |v t * Wq ^ 6 * ((Dt - Dq) * (Dt ^ 2 + Dt * Dq + Dq ^ 2))| ≤ 2688 * |B| / t ^ 9 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hv0, abs_of_pos (by positivity : (0 : ℝ) < Wq ^ 6),
        abs_of_pos (by positivity : (0 : ℝ) < Dt ^ 2 + Dt * Dq + Dq ^ 2)]
      have hsq : Dt ^ 2 + Dt * Dq + Dq ^ 2 ≤ 14 := by nlinarith
      calc v t * Wq ^ 6 * (|Dt - Dq| * (Dt ^ 2 + Dt * Dq + Dq ^ 2))
          ≤ 3 * t * 64 * (|B| / t ^ 10 * 14) := by gcongr
        _ = 2688 * |B| / t ^ 9 := by field_simp; ring
    calc _ ≤ |t * ((1 / t ^ 2) ^ 5 * R₄ (1 / t ^ 2))| + |(v t - t * q) * Dq ^ 3 * Wq ^ 6| +
          |v t * Wq ^ 6 * ((Dt - Dq) * (Dt ^ 2 + Dt * Dq + Dq ^ 2))| := by
          refine (abs_sub _ _).trans ?_
          gcongr
          exact abs_sub _ _
      _ ≤ |CR| / t ^ 9 + 512 * |C₀| / t ^ 9 + 2688 * |B| / t ^ 9 := by gcongr
      _ = B₂ / t ^ 9 := by ring
  have hden : t ^ 2 / 256 ≤ t * (v t * Dt ^ 3) := by
    have hD3 : (1 / 64 : ℝ) ≤ Dt ^ 3 := by
      calc (1 / 64 : ℝ) = (1 / 4) ^ 3 := by norm_num
        _ ≤ Dt ^ 3 := pow_le_pow_left₀ (by norm_num) hDt1 3
    have : t / 4 * (1 / 64) ≤ v t * Dt ^ 3 := mul_le_mul hvt hD3 (by norm_num) hv0.le
    calc t ^ 2 / 256 = t * (t / 4 * (1 / 64)) := by ring
      _ ≤ t * (v t * Dt ^ 3) := mul_le_mul_of_nonneg_left this ht0.le
  have hf6g6 : |1 / (v t * Dt ^ 3) - 1 / t * Wq ^ 6| ≤ 256 * B₂ / t ^ 11 := by
    have hpos : 0 < t * (v t * Dt ^ 3) := by positivity
    rw [show 1 / (v t * Dt ^ 3) - 1 / t * Wq ^ 6 = (t - v t * Dt ^ 3 * Wq ^ 6) / (t * (v t * Dt ^ 3))
      by field_simp, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    calc |t - v t * Dt ^ 3 * Wq ^ 6| ≤ B₂ / t ^ 9 := hN
      _ = 256 * B₂ / t ^ 11 * (t ^ 2 / 256) := by field_simp
      _ ≤ 256 * B₂ / t ^ 11 * (t * (v t * Dt ^ 3)) := by
          have : 0 ≤ B₂ := by positivity
          gcongr
  refine hb.trans ?_
  rw [show (6 : ℕ) - 1 = 5 by norm_num, div_le_iff₀ (by positivity)]
  calc |1 / (v t * Dt ^ 3) - 1 / t * Wq ^ 6| ≤ 256 * B₂ / t ^ 11 := hf6g6
    _ = 8192 * B₂ * (1 / A) / t ^ 10 * (1 / (2 * A)) ^ 5 := by
        have e1 : (1 / (2 * A)) ^ 5 = 1 / (32 * A ^ 5) := by
          rw [div_pow, one_pow, mul_pow]; norm_num
        have e2 : 8192 * B₂ * (1 / A) / t ^ 10 * (1 / (32 * A ^ 5)) = 256 * B₂ / (t ^ 10 * A ^ 6) := by
          ring
        rw [e1, e2, hA6, ← pow_succ]

/-! ### `V(t)`: 9.9.7, 9.9.11 -/

/-- `π^{1/2} t^{−1/6} V(t)` to order `t^{−8}` (9.9.20). -/
noncomputable def zeroV (s : ℝ) : ℝ :=
  1 + 5 / 48 * s - 1525 / 4608 * s ^ 2 + 2397875 / 663552 * s ^ 3 - 74898940625 / 891813888 * s ^ 4

noncomputable def zeroDTheta (s : ℝ) : ℝ := (1:ℝ) + (-5/32:ℝ) * s ^ 1 + (1255/2048:ℝ) * s ^ 2 + (-1360375/196608:ℝ) * s ^ 3 + (4084035425/25165824:ℝ) * s ^ 4

noncomputable def zeroR3Theta (s : ℝ) : ℝ := (50782623375/234881024:ℝ) + (-21870597078625/90194313216:ℝ) * s ^ 1 + (120744551998281875/51951924412416:ℝ) * s ^ 2 + (-14662023847865721875/554153860399104:ℝ) * s ^ 3 + (-111556691853383293196875/2979131153505583104:ℝ) * s ^ 4 + (4675394999903114507328125/95332196912178659328:ℝ) * s ^ 5 + (-1977049659539762999283078125/6101260602379434196992:ℝ) * s ^ 6 + (394855486412740294209357828125/195240339276141894303744:ℝ) * s ^ 7 + (205515412227799711003674021484375/73800848246381636046815232:ℝ) * s ^ 8 + (-25260089269135145852984457824609375/6297672383691232942661566464:ℝ) * s ^ 9 + (24976018557677582255292745468076171875/1209153097668716724991020761088:ℝ) * s ^ 10 + (-13959668459678039623653429895021562890625/154771596501595740798850657419264:ℝ) * s ^ 11 + (-96513386082043187990170722233820997783203125/832052102792578702534621134285963264:ℝ) * s ^ 12 + (9578715180234971277787652773007556080322265625/53251334578725036962215752594301648896:ℝ) * s ^ 13 + (-5882233325609478869175167410417136046158251953125/7668192179336405322559068373579437441024:ℝ) * s ^ 14 + (280664203280572242439922349672867111799654091796875/109058733217228875698617861313129776939008:ℝ) * s ^ 15 + (20123773362809261632710585597261294169799089501953125/6870700192685419169012925262727175947157504:ℝ) * s ^ 16 + (-33933044313768234856892298539895097034504322710400390625/7035596997309869229069235469032628169889284096:ℝ) * s ^ 17 + (7955339891188233671683763250021090879070820720894775390625/450278207827831630660431070018088202872914182144:ℝ) * s ^ 18 + (-8594983206513387753650751375423125265739131027999267578125/177887687043093977544861657291096573974484615168:ℝ) * s ^ 19 + (-1157248887268646139457331940026812792937355043167905440673828125/25820753549679177028591759279117249905544390860865536:ℝ) * s ^ 20 + (652727606103121805973366671371342658143606505472020106201171875/8431266465201363927703431601344408132422658240282624:ℝ) * s ^ 21 + (-9642573693690066029887187407508874605479595630041586505126953125/38542932412349092240929973034717294319646437669863424:ℝ) * s ^ 22 + (20203691529956590661226113482193504580747121119619052315142822265625/34534467441464786647873255839106695710403208152197627904:ℝ) * s ^ 23 + (72885732156124308824739101396188657531288744538331412223388214111328125/189525157318758749123528428045017546058692806339260581937152:ℝ) * s ^ 24 + (-1394172456074904853417663693031417352054128666844425575091140472412109375/2021601678066759990650969899146853824626056600952112873996288:ℝ) * s ^ 25 + (194961141369171931387976719622825191881075025851057180672310422210693359375/97036880547204479551246555159048983582050716845701417951821824:ℝ) * s ^ 26 + (-51985869502641780835090865077967922950735761868747394596137463436431884765625/12420720710042173382559559060358269898502491756249781497833193472:ℝ) * s ^ 27 + (-126972365500143334349700968799144850546725629530341560481319772988912200927734375/89031726049582298806186919344648078632465860908798433776468330807296:ℝ) * s ^ 28 + (5000209100280642843812066067600024524201748282020529322271417292654177093505859375/1899343489057755707865320946019159010825938366054366587231324390555648:ℝ) * s ^ 29 + (-1284501089400098669997315053680296195065390800152076797121630544498761684417724609375/182336974949544547955070810817839265039290083141219192374207141493342208:ℝ) * s ^ 30 + (316086177573450845536770046477427197186152336809864506789218689849862491977691650390625/23339132793541702138249063784683425925029130642076056623898514111147802624:ℝ) * s ^ 31

noncomputable def zeroR4Theta (s : ℝ) : ℝ := (-16454054406625/114152177664:ℝ) + (70790544614037875/131503308668928:ℝ) * s ^ 1 + (-20889236941973921875/4208105877405696:ℝ) * s ^ 2 + (3966996668675369629725625/67868331590799065088:ℝ) * s ^ 3 + (1477781427131258758517234375/58638238494450392236032:ℝ) * s ^ 4 + (-6587050970197288763628915625/76588719666220920471552:ℝ) * s ^ 5 + (24850224946136440296293613265625/40030370812211467766464512:ℝ) * s ^ 6 + (-14163683584767712106763702190297484375/2905244192067059484618928422912:ℝ) * s ^ 7 + (159593178527053958241598292865125078125/23241953536536475876951427383296:ℝ) * s ^ 8 + (-22284284578881910042871663096158359765625/836710327315313131570251385798656:ℝ) * s ^ 9 + (6034985293250685968901663390576782310546875/34424653466687168841747485587144704:ℝ) * s ^ 10 + (-52881347293780489464382914887791798877294921875/53977856635765480743860057400642895872:ℝ) * s ^ 11 + (-91301072221251644295646026194387737299248095703125/62182490844401833816926786125540616044544:ℝ) * s ^ 12 + (299435735139475710565122983277486542894312150146484375/53725672089563184417824743212467092262486016:ℝ) * s ^ 13 + (-121535185451932728876979636805313567940060526123046875/3837548006397370315558910229461935161606144:ℝ) * s ^ 14 + (343772256488960753897695476622599293877534947818280029296875/2310633705227933435441806556081784704024998576128:ℝ) * s ^ 15 + (-237738011686484064298419442385255685231852525689239501953125/11883259055457943382272148002706321334985706962944:ℝ) * s ^ 16 + (39422818311625345206647207998177487246619081320037841796875/649865729595356278718008093898001948007030849536:ℝ) * s ^ 17 + (-15774786976770380331715328022514893578256381727446726226806640625/63884400682141903623095067662549183496883160632786944:ℝ) * s ^ 18 + (-132402954539147812980578916413408299594088294874096565471649169921875/257581903550396155408319312815398307859432903671396958208:ℝ) * s ^ 19 + (60519360989813340172900782793679207530275970221860949019184112548828125/2747540304537558991022072670030915283833950972494900887552:ℝ) * s ^ 20 + (-1158958111686268006726568835539290626546169966346463047252178192138671875/14653548290866981285451054240164881513781071853306138066944:ℝ) * s ^ 21 + (2967449531347338616284808268090356319188233541098137358906489849090576171875/8440443815539381220419807242334971751937897387504335526559744:ℝ) * s ^ 22 + (-123222443363466744462943680600202413457352897295607534352598841190338134765625/120041867598782310690415036335430709360894540622283883044405248:ℝ) * s ^ 23 + (-15107337813443510818561997368841413977974774245336797281787522065639495849609375/8643014467112326369709882616151011073984406924804439579197177856:ℝ) * s ^ 24 + (80507406727256705479589987328435206633121580820343524099983209788799285888671875/12964521700668489554564823924226516610976610387206659368795766784:ℝ) * s ^ 25 + (-57937044192144845311965294527778756882638305305548973865828166902065277099609375/2276349489280612706425648096434834192325111288837383263656869888:ℝ) * s ^ 26 + (14858124288964735943060563407627955405467918043866674363328900130651891231536865234375/212410723543752532861990075174527248154240784583993907098349842989056:ℝ) * s ^ 27 + (5314674927037174185238160768087313041506664034898062693653144474285654723644256591796875/122348576761201458928506283300527694936842691920380490488649509561696256:ℝ) * s ^ 28 + (-198119903159393636941194938151259641104107664570153021556750759128597564995288848876953125/1305051485452815561904067021872295412659655380484058565212261435324760064:ℝ) * s ^ 29 + (6045529308762372075022696924879857771770661760330662100031649346968042664229869842529296875/10440411883622524495232536174978363301277243043872468521698091482598080512:ℝ) * s ^ 30 + (-12026037448043057916508890333873656850313845355490842835157280679125586175359785556793212890625/8018236326622098812338587782383383015380922657694055824664134258635325833216:ℝ) * s ^ 31

theorem zeroDTheta_id (s : ℝ) : zeroPTheta s ^ 8 * zeroDTheta s - (zeroPTheta s ^ 8 +
    -(5 / 32) * s * zeroPTheta s ^ 6 + 1155 / 2048 * s ^ 2 * zeroPTheta s ^ 4 +
    -(425425 / 65536) * s ^ 3 * zeroPTheta s ^ 2 + 1301375075 / 8388608 * s ^ 4) =
      s ^ 5 * zeroR3Theta s := by
  unfold zeroPTheta zeroDTheta zeroR3Theta; ring

theorem zeroV_id (s : ℝ) : zeroPTheta s - zeroV s ^ 6 * zeroDTheta s ^ 3 = s ^ 5 * zeroR4Theta s := by
  unfold zeroPTheta zeroV zeroDTheta zeroR4Theta; ring

/-- `D = πM²|x|^{1/2}` along `x(t)`. -/
noncomputable def airyThetaD' (t : ℝ) : ℝ :=
  π * airyM (airyThetaX t) ^ 2 * Real.sqrt (-airyThetaX t)

theorem airyThetaD'_err : ∀ᶠ t in atTop, |airyThetaD' t - modD (-(5 / 32)) (1155 / 2048)
    (-(425425 / 65536)) (1301375075 / 8388608) ((-airyThetaX t) ^ (3 / 2 : ℝ))| ≤
      airyMCoeff 5 / ((-airyThetaX t) ^ (3 / 2 : ℝ)) ^ 10 := by
  filter_upwards [eventually_ge_atTop 0] with t ht
  obtain ⟨hx, -⟩ := airyThetaX_spec ht
  set x := airyThetaX t
  set v := (-x) ^ (3 / 2 : ℝ) with hv
  have hx' : 0 < -x := by linarith
  have hv0 : 0 < v := by positivity
  have hv2 : v ^ 2 = (-x) ^ 3 := neg_rpow_three_halves_sq hx.le
  have h3 : x ^ 3 = -v ^ 2 := by rw [hv2]; ring
  have h := dlmf_9_8_20 hx 5
  obtain ⟨m0, m1, m2, m3, m4⟩ := airyMCoeff_vals
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, m0, m1, m2, m3,
    m4] at h
  have e3 : x ^ (3 * 1) = -v ^ 2 := by simpa using h3
  have e6 : x ^ (3 * 2) = v ^ 4 := by rw [pow_mul, h3]; ring
  have e9 : x ^ (3 * 3) = -v ^ 6 := by rw [pow_mul, h3]; ring
  have e12 : x ^ (3 * 4) = v ^ 8 := by rw [pow_mul, h3]; ring
  have e15 : (-x) ^ (3 * 5) = v ^ 10 := by rw [pow_mul, ← hv2]; ring
  rw [e3, e6, e9, e12, e15] at h
  simp only [mul_zero, pow_zero, div_one] at h
  have hs : 0 < Real.sqrt (-x) := Real.sqrt_pos.2 hx'
  have hπs : 0 < π * Real.sqrt (-x) := by positivity
  obtain ⟨h1, h2⟩ := h
  have hmod : modD (-(5 / 32)) (1155 / 2048) (-(425425 / 65536)) (1301375075 / 8388608) v =
      1 + 5 / 32 / -v ^ 2 + 1155 / 2048 / v ^ 4 + 425425 / 65536 / -v ^ 6 +
        1301375075 / 8388608 / v ^ 8 := by
    unfold modD; ring
  have hD : airyThetaD' t = π * Real.sqrt (-x) * airyM x ^ 2 := by unfold airyThetaD'; ring
  rw [hD, hmod]
  set S := 1 + 5 / 32 / -v ^ 2 + 1155 / 2048 / v ^ 4 + 425425 / 65536 / -v ^ 6 +
    1301375075 / 8388608 / v ^ 8
  have e : π * Real.sqrt (-x) * airyM x ^ 2 - S =
      π * Real.sqrt (-x) * (airyM x ^ 2 - 1 / (π * Real.sqrt (-x)) * S) := by
    field_simp
  rw [e, abs_mul, abs_of_pos hπs]
  set E := airyM x ^ 2 - 1 / (π * Real.sqrt (-x)) * S
  norm_num at h1 h2
  rw [abs_of_nonpos h1]
  calc π * Real.sqrt (-x) * -E ≤ π * Real.sqrt (-x) * (1 / (π * Real.sqrt (-x)) *
        (airyMCoeff 5 / v ^ 10)) := by
          gcongr
          rw [show 1 / (π * Real.sqrt (-x)) = (Real.sqrt (-x))⁻¹ * π⁻¹ by
            rw [one_div, mul_inv, mul_comm]]
          linarith
    _ = airyMCoeff 5 / v ^ 10 := by field_simp

theorem neg_rpow_three_halves_sixth {x : ℝ} (hx : x ≤ 0) :
    ((-x) ^ (3 / 2 : ℝ)) ^ (1 / 6 : ℝ) = (-x) ^ (1 / 4 : ℝ) := by
  rw [← Real.rpow_mul (by linarith)]; norm_num

theorem neg_rpow_three_halves_neg_sixth {x : ℝ} (hx : x ≤ 0) :
    ((-x) ^ (3 / 2 : ℝ)) ^ (-(1 / 6) : ℝ) = (-x) ^ (-(1 / 4) : ℝ) := by
  rw [← Real.rpow_mul (by linarith)]; norm_num

/-- `1/(πM) = π^{−1/2} |x|^{1/4} (πM²|x|^{1/2})^{−1/2}`. -/
theorem inv_pi_mul_eq {x m : ℝ} (hx : x < 0) (hm : 0 < m) :
    1 / (π * m) = π ^ (-(1 / 2) : ℝ) * (-x) ^ (1 / 4 : ℝ) *
      (π * m ^ 2 * Real.sqrt (-x)) ^ (-(1 / 2) : ℝ) := by
  have hu : 0 < -x := by linarith
  have hπ := Real.pi_pos
  rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg _), Real.mul_rpow hπ.le (by positivity),
    Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le, ← Real.rpow_natCast m 2, ← Real.rpow_mul hm.le]
  have e1 : π ^ (-(1 / 2) : ℝ) * π ^ (-(1 / 2) : ℝ) = 1 / π := by
    rw [← Real.rpow_add hπ]; norm_num; rw [Real.rpow_neg_one]
  have e2 : (-x) ^ (1 / 4 : ℝ) * (-x) ^ ((1 / 2 : ℝ) * (-(1 / 2))) = 1 := by
    rw [← Real.rpow_add hu]; norm_num
  have e3 : m ^ (((2 : ℕ) : ℝ) * (-(1 / 2))) = 1 / m := by
    rw [show ((2 : ℕ) : ℝ) * (-(1 / 2)) = -1 by norm_num, Real.rpow_neg_one, one_div]
  rw [e3]
  calc 1 / (π * m) = (π ^ (-(1 / 2) : ℝ) * π ^ (-(1 / 2) : ℝ)) *
        ((-x) ^ (1 / 4 : ℝ) * (-x) ^ ((1 / 2 : ℝ) * (-(1 / 2)))) * (1 / m) := by
        rw [e1, e2]; field_simp
    _ = _ := by ring

theorem inv_pi_airyM_eq {x : ℝ} (hx : x < 0) :
    1 / (π * airyM x) = π ^ (-(1 / 2) : ℝ) * (((-x) ^ (3 / 2 : ℝ)) ^ (1 / 6 : ℝ) *
      (π * airyM x ^ 2 * Real.sqrt (-x)) ^ (-(1 / 2) : ℝ)) := by
  rw [neg_rpow_three_halves_sixth hx.le, inv_pi_mul_eq hx (airyM_pos x)]; ring

/-- **V expansion**: `1/(πM(x(t))) = π^{−1/2} t^{1/6} V(t) + O(t^{1/6−10})`. -/
theorem airyThetaX_V_asymp : ∃ C, ∀ᶠ t in atTop,
    |1 / (π * airyM (airyThetaX t)) - π ^ (-(1 / 2) : ℝ) * t ^ (1 / 6 : ℝ) * zeroV (1 / t ^ 2)| ≤
      C * t ^ (1 / 6 : ℝ) / t ^ 10 := by
  have hp : Continuous zeroPTheta := by unfold zeroPTheta; fun_prop
  have hR : Continuous zeroRTheta := by unfold zeroRTheta; fun_prop
  have hDp : Continuous zeroDTheta := by unfold zeroDTheta; fun_prop
  have hV : Continuous zeroV := by unfold zeroV; fun_prop
  have hR3 : Continuous zeroR3Theta := by unfold zeroR3Theta; fun_prop
  have hR4 : Continuous zeroR4Theta := by unfold zeroR4Theta; fun_prop
  obtain ⟨C₀, hC₀⟩ := inv_asymp tendsto_airyThetaV airyThetaV_err hp (by simp [zeroPTheta]) hR
    zeroPTheta_id
  obtain ⟨C, hC⟩ := sixth_asymp_V airyThetaD'_err hp (by simp [zeroPTheta]) hDp
    (by simp [zeroDTheta]) hV (by simp [zeroV]) hR3 hR4 hC₀ zeroDTheta_id zeroV_id
  refine ⟨π ^ (-(1 / 2) : ℝ) * C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 0] with t h ht
  have hx := (airyThetaX_spec ht).1
  rw [inv_pi_airyM_eq hx]
  have hπ : 0 < π ^ (-(1 / 2) : ℝ) := by positivity
  rw [show π ^ (-(1 / 2) : ℝ) * (((-airyThetaX t) ^ (3 / 2 : ℝ)) ^ (1 / 6 : ℝ) *
      (π * airyM (airyThetaX t) ^ 2 * Real.sqrt (-airyThetaX t)) ^ (-(1 / 2) : ℝ)) -
      π ^ (-(1 / 2) : ℝ) * t ^ (1 / 6 : ℝ) * zeroV (1 / t ^ 2) =
      π ^ (-(1 / 2) : ℝ) * (((-airyThetaX t) ^ (3 / 2 : ℝ)) ^ (1 / 6 : ℝ) *
      airyThetaD' t ^ (-(1 / 2) : ℝ) - t ^ (1 / 6 : ℝ) * zeroV (1 / t ^ 2)) by
    unfold airyThetaD'; ring, abs_mul, abs_of_pos hπ]
  calc _ ≤ π ^ (-(1 / 2) : ℝ) * (C * t ^ (1 / 6 : ℝ) / t ^ 10) := by gcongr
    _ = _ := by ring

/-- **DLMF 9.9.7**: `Ai′(a_k) = (−1)^{k−1} V((3π/8)(4k − 1))`, `V(t) = π^{−1/2} t^{1/6}(1 + (5/48)t^{−2}
− (1525/4608)t^{−4} + (2397875/663552)t^{−6} − (74898940625/891813888)t^{−8} + O(t^{−10}))`. -/
theorem dlmf_9_9_7 : ∃ C, ∀ᶠ k : ℕ in atTop,
    |Airy.AiD (airyZeroA k) - (-1) ^ (k - 1) * (π ^ (-(1 / 2) : ℝ) *
      (3 / 8 * π * (4 * k - 1)) ^ (1 / 6 : ℝ) * zeroV (1 / (3 / 8 * π * (4 * k - 1)) ^ 2))| ≤
        C * (3 / 8 * π * (4 * k - 1)) ^ (1 / 6 : ℝ) / (3 / 8 * π * (4 * k - 1)) ^ 10 := by
  obtain ⟨C, hC⟩ := airyThetaX_V_asymp
  refine ⟨C, ?_⟩
  filter_upwards [(tendsto_zero_t 1).eventually hC, eventually_ge_atTop 1] with k h hk
  have e : airyZeroA k = airyThetaX (3 / 8 * π * (4 * k - 1)) := by
    rw [airyZeroA, airyThetaX]; congr 1; ring
  rw [(dlmf_9_9_3 hk).1, e, div_eq_mul_one_div, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]
  exact h

/-- **DLMF 9.9.11**: `Bi′(b_k) = (−1)^{k−1} V((3π/8)(4k − 3))`. -/
theorem dlmf_9_9_11 : ∃ C, ∀ᶠ k : ℕ in atTop,
    |Airy.BiD (airyZeroB k) - (-1) ^ (k - 1) * (π ^ (-(1 / 2) : ℝ) *
      (3 / 8 * π * (4 * k - 3)) ^ (1 / 6 : ℝ) * zeroV (1 / (3 / 8 * π * (4 * k - 3)) ^ 2))| ≤
        C * (3 / 8 * π * (4 * k - 3)) ^ (1 / 6 : ℝ) / (3 / 8 * π * (4 * k - 3)) ^ 10 := by
  obtain ⟨C, hC⟩ := airyThetaX_V_asymp
  refine ⟨C, ?_⟩
  filter_upwards [(tendsto_zero_t 3).eventually hC, eventually_ge_atTop 1] with k h hk
  have e : airyZeroB k = airyThetaX (3 / 8 * π * (4 * k - 3)) := by
    rw [airyZeroB, airyThetaX]; congr 1; ring
  rw [(dlmf_9_9_3 hk).2, e, div_eq_mul_one_div, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]
  exact h

/-! ### `W(t)`: 9.9.9, 9.9.13 -/

/-- `π^{1/2} t^{1/6} W(t)` to order `t^{−8}` (9.9.21). -/
noncomputable def zeroW (s : ℝ) : ℝ :=
  1 - 7 / 96 * s + 1673 / 6144 * s ^ 2 - 84394709 / 26542080 * s ^ 3 +
    780277135421 / 10192158720 * s ^ 4

noncomputable def zeroEPhi (s : ℝ) : ℝ := (1:ℝ) + (7/32:ℝ) * s ^ 1 + (-1169/2048:ℝ) * s ^ 2 + (1301573/196608:ℝ) * s ^ 3 + (-19929011627/125829120:ℝ) * s ^ 4

noncomputable def zeroR3Phi (s : ℝ) : ℝ := (51794372049/167772160:ℝ) + (-39011160409739/64424509440:ℝ) * s ^ 1 + (616033480059417161/185542587187200:ℝ) * s ^ 2 + (-13486372699357971721/395824185999360:ℝ) * s ^ 3 + (82271040910614292080113/1519964874237542400:ℝ) * s ^ 4 + (-5008843577211064206074179/48638875975601356800:ℝ) * s ^ 5 + (7244853653452744632606987803/15564440312192434176000:ℝ) * s ^ 6 + (-57287233710215660515208836943/19922483599606315745280:ℝ) * s ^ 7 + (534142232394836716335121766281057/134476764297342631280640000:ℝ) * s ^ 8 + (-83202897771819319126508887359017873/11475350553373237869281280000:ℝ) * s ^ 9 + (63680121371505091855440515316181035169/2203267306247661670902005760000:ℝ) * s ^ 10 + (-37920962156757932061431704406655689194487/282018215199700693875456737280000:ℝ) * s ^ 11 + (34546839825440414854737931730296118848949959/216589989273370132896350774231040000:ℝ) * s ^ 12 + (-3873325236650361362373257151820046708812434847/13861759313495688505366449550786560000:ℝ) * s ^ 13 + (10125148556782861877506368340311333607606212632987/9980466705716895723863843676566323200000:ℝ) * s ^ 14 + (-2714501160774099789365470571887189289663822873774701/709722076850979251474762217000271872000000:ℝ) * s ^ 15 + (24253558392041401997646446053775051747471142254737511/6387498691658813263272859953002446848000000:ℝ) * s ^ 16 + (-208992349438422740865478496238718740953069948593711243331/32703993301293123907957042959372527861760000000:ℝ) * s ^ 17 + (1796009090764309944265795989827422207256766275034782980583/83722222851310397204370029975993671326105600000:ℝ) * s ^ 18 + (-56032006772156815185656873830500505125805401571032991323887/826886151617880466216000296059196753838080000000:ℝ) * s ^ 19 + (919625239867288647565686766297348408825300404839381714295807187/17146311239948369347454982139083503887586426880000000:ℝ) * s ^ 20 + (-118879281579452563056416799772793071696957567247904859283242595029/1371704899195869547796398571126680311006914150400000000:ℝ) * s ^ 21 + (2378783750902571201415242348107581468050518075847018581002864667573/8778911354853565105896950855210753990444250562560000000:ℝ) * s ^ 22 + (-20481460378876861342476924244814946844716388542919530286596317989946867/28092516335531408338870242736674412769421601800192000000000:ℝ) * s ^ 23 + (187163761626242630316419777285955061490732660062066506778546789635570659/449480261368502533421923883786790604310745628803072000000000:ℝ) * s ^ 24 + (-3090967969140734852282829481281516137318182985137972599408508420054610549/4794456121264027023167188093725766445981286707232768000000000:ℝ) * s ^ 25 + (433649875889001431527914056072465691985426100406066689050759931481779591281/230133893820673297112025028498836789407101761947172864000000000:ℝ) * s ^ 26 + (-25570280514894941206536692681987109029929137457780076597346409755988694408783/5891427681809236406067840729570221808821805105847625318400000000:ℝ) * s ^ 27 + (41348444009600872532730828124439510270716133524466653390996714594589914181368177/30164109730863290399067344535399535661167642141939841630208000000000:ℝ) * s ^ 28 + (-1304322979204330604498040692910038579629911660105680579242832088738707927150413517/643501007591750195180103350088523427438243032361383288111104000000000:ℝ) * s ^ 29 + (342688973137700306859193578365287626988750562851533018466408494435575723986967410193/61776096728808018737289921608498249034071331106692795658665984000000000:ℝ) * s ^ 30 + (-86017640346302286810995727642258450773404646522361105732825709574115867162337812283787/7907340381287426398373109965887775876361130381656677844309245952000000000:ℝ) * s ^ 31

noncomputable def zeroR4Phi (s : ℝ) : ℝ := (-2176280791741/13589544960:ℝ) + (244829799443784149/469654673817600:ℝ) * s ^ 1 + (-35850426920756215663/7514474781081600:ℝ) * s ^ 2 + (72910743072801602212027/1282470362637926400:ℝ) * s ^ 3 + (-1020041679573880222074781/58432555897690521600:ℝ) * s ^ 4 + (283157155863933419059273667/6232805962420322304000:ℝ) * s ^ 5 + (-1129817925613905662468669921327/3191196652759205019648000:ℝ) * s ^ 6 + (173856156974070378104439296099099861/66172653791614875287420928000:ℝ) * s ^ 7 + (7913912024990841749695138213310309617/1058762460665838004598734848000:ℝ) * s ^ 8 + (-116613204798433850593990752136795770909401/4065647848956817937659141816320000:ℝ) * s ^ 9 + (1662736774564775065479688077635614162616760671/8781799353746726745343746323251200000:ℝ) * s ^ 10 + (-2115927558794752558217269171087346995540102006007/1798512507647329637446399247001845760000:ℝ) * s ^ 11 + (293337560690957228467159803500896356069705499939/224814063455916204680799905875230720000:ℝ) * s ^ 12 + (-48651700049311182392556036090840015259009302281315621/11188186607572508208626560435749082103808000:ℝ) * s ^ 13 + (14880338492180652075310245880157820730782134779058718889/596703285737200437793416556573284378869760000:ℝ) * s ^ 14 + (-444230162292743771060704298181027264205957645652993997387533/3818901028718082801877865962069020024766464000000:ℝ) * s ^ 15 + (-1590943545312819343751292457507407490818233384420421176714415613/49492957332186353112337142868414499520973373440000000:ℝ) * s ^ 16 + (2443785965814302195056033412976909430595042632558962333391724462971/12670197077039706396758308574314111877369183600640000000:ℝ) * s ^ 17 + (-662618955887924067035431460693181505531073839096782470264236541260703/608169459697905907044398811567077370113720812830720000000:ℝ) * s ^ 18 + (16439899405967099898364126385199481543624917920058105058732242327590950871/2802444870287950419660589723701092521484025505523957760000000:ℝ) * s ^ 19 + (-37415015413744467715373251229493018363378283673694314417571460257155221969/1751528043929969012287868577313182825927515940952473600000000:ℝ) * s ^ 20 + (211933324753307100515120703632062902123569557641245630262769569138739084877077/2690347075476432402874166134753048820624664485302999449600000000:ℝ) * s ^ 21 + (-64697822616168768911667073623829114105443323852904944053725712241499277428907093/172182212830491673783946632624195124519978527059391964774400000000:ℝ) * s ^ 22 + (63019133148510639937675078586620417284861893175820008362109787461729283570187859179/44078646484605868488690337951793951877114502927204342982246400000000:ℝ) * s ^ 23 + (-6473680555920516747851468520704466737755644239708093057082162005604729687614898014767/3526291718768469479095227036143516150169160234176347438579712000000000:ℝ) * s ^ 24 + (1853371504192847201026275110826255121911492086874595026075457536613177322433976660542571/300910226668242728882792707084246711481101673316381648092135424000000000:ℝ) * s ^ 25 + (-76083175798833783323556779052440579750958124428549402435671466207856935057787073505066841/2888738176015130197274809988008768430218576063837263821684500070400000000:ℝ) * s ^ 26 + (7462991983273672875494644594658638294803995676812566954371326118825688821186102360065969081479/88742036767184799660282162831629366176314656681080744602147842162688000000000:ℝ) * s ^ 27 + (-5367719655657770382374803861632363643655257512186423523984976556636626723920900317306932173571/83195659469235749681514527654652530790294990638513198064513602027520000000000:ℝ) * s ^ 28 + (3385903656783649736775108165298434303633956540155527068184263412985924815542972246866365226486169/17038471059299481534774175263672838305852414082767502963612385695236096000000000:ℝ) * s ^ 29 + (-6267113892376160188777377676630631493415143673639554617297771914158398177271087241530902830151394571/8178466108463751136691604126562962386809158759728401422533945133713326080000000000:ℝ) * s ^ 30 + (873619522351111570891932839189743462189364928882979306768035365186803020209630310981335560613388690719/418737464753344058198610131280023674204628928498094152833737990846122295296000000000:ℝ) * s ^ 31 + (-21810398942978755488319158295477280502034190935185256764210244503856950470456903802690712516296059401861/26799197744214019724711048401921515149096251423878025781359231414151826898944000000000:ℝ) * s ^ 32 + (77505203745971719171537534101341183132810957385245361543316746593572667339555273671390292644384337370727351/34302973112593945247630141954459539390843201822563873000139816210114338430648320000000000:ℝ) * s ^ 33 + (-172080339543692998980866397805415124253027692001434110546918676620962447302475330430024605057863432994792261/21953902792060124958483290850854105210139649166440878720089482374473176595614924800000000:ℝ) * s ^ 34 + (5085554203984280413590171264997546829720123600268715317688350115152688350130572202966995122912400293574907453423/281009955738369599468586122890932546689787509330443247617145374393256660423871037440000000000:ℝ) * s ^ 35

theorem zeroEPhi_id (s : ℝ) : zeroPPhi s ^ 8 * zeroEPhi s - (zeroPPhi s ^ 8 +
    7 / 32 * s * zeroPPhi s ^ 6 + -(1365 / 2048) * s ^ 2 * zeroPPhi s ^ 4 +
    475475 / 65536 * s ^ 3 * zeroPPhi s ^ 2 + -(1414538125 / 8388608) * s ^ 4) =
      s ^ 5 * zeroR3Phi s := by
  unfold zeroPPhi zeroEPhi zeroR3Phi; ring

theorem zeroW_id (s : ℝ) : 1 - zeroPPhi s * zeroEPhi s ^ 3 * zeroW s ^ 6 = s ^ 5 * zeroR4Phi s := by
  unfold zeroPPhi zeroEPhi zeroW zeroR4Phi; ring

/-- `E = πN²|x|^{−1/2}` along `x(t)`. -/
noncomputable def airyPhiE (t : ℝ) : ℝ :=
  π * airyN (airyPhiX t) ^ 2 / Real.sqrt (-airyPhiX t)

theorem airyPhiE_err : ∀ᶠ t in atTop, |airyPhiE t - modD (7 / 32) (-(1365 / 2048))
    (475475 / 65536) (-(1414538125 / 8388608)) ((-airyPhiX t) ^ (3 / 2 : ℝ))| ≤
      airyMCoeff 5 * (31 / 29) / ((-airyPhiX t) ^ (3 / 2 : ℝ)) ^ 10 := by
  filter_upwards [eventually_ge_atTop 1] with t ht
  obtain ⟨hx, -⟩ := airyPhiX_spec ht
  set x := airyPhiX t
  set v := (-x) ^ (3 / 2 : ℝ) with hv
  have hx' : 0 < -x := by linarith
  have hv0 : 0 < v := by positivity
  have hv2 : v ^ 2 = (-x) ^ 3 := neg_rpow_three_halves_sq hx.le
  have h3 : x ^ 3 = -v ^ 2 := by rw [hv2]; ring
  have h := dlmf_9_8_21 hx (n := 5) (by norm_num)
  obtain ⟨m0, m1, m2, m3, m4⟩ := airyMCoeff_vals
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, m0, m1, m2, m3,
    m4] at h
  have e3 : x ^ (3 * 1) = -v ^ 2 := by simpa using h3
  have e6 : x ^ (3 * 2) = v ^ 4 := by rw [pow_mul, h3]; ring
  have e9 : x ^ (3 * 3) = -v ^ 6 := by rw [pow_mul, h3]; ring
  have e12 : x ^ (3 * 4) = v ^ 8 := by rw [pow_mul, h3]; ring
  have e15 : (-x) ^ (3 * 5) = v ^ 10 := by rw [pow_mul, ← hv2]; ring
  rw [e3, e6, e9, e12, e15] at h
  norm_num at h
  set S := 1 + 7 / 32 / v ^ 2 + -(1365 / 2048) / v ^ 4 + 475475 / 65536 / v ^ 6 +
    -(1414538125 / 8388608) / v ^ 8 with hS
  have hmod : modD (7 / 32) (-(1365 / 2048)) (475475 / 65536) (-(1414538125 / 8388608)) v = S := by
    unfold modD; ring
  have hs : 0 < Real.sqrt (-x) := Real.sqrt_pos.2 hx'
  have hk : 0 < Real.sqrt (-x) / π := by positivity
  obtain ⟨h1, h2⟩ := h
  have hE : airyPhiE t = airyN x ^ 2 / (Real.sqrt (-x) / π) := by
    change π * airyN x ^ 2 / Real.sqrt (-x) = _; field_simp
  rw [hmod, hE]
  have l1 : S ≤ airyN x ^ 2 / (Real.sqrt (-x) / π) := by rw [le_div_iff₀ hk]; linarith
  have l2 : airyN x ^ 2 / (Real.sqrt (-x) / π) ≤ airyMCoeff 5 * (31 / 29) / v ^ 10 + S := by
    rw [div_le_iff₀ hk]; linarith
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- `1/(πN) = π^{−1/2} |x|^{−1/4} (πN²|x|^{−1/2})^{−1/2}`. -/
theorem inv_pi_mul_eq' {x m : ℝ} (hx : x < 0) (hm : 0 < m) :
    1 / (π * m) = π ^ (-(1 / 2) : ℝ) * (-x) ^ (-(1 / 4) : ℝ) *
      (π * m ^ 2 / Real.sqrt (-x)) ^ (-(1 / 2) : ℝ) := by
  have hu : 0 < -x := by linarith
  have hπ := Real.pi_pos
  rw [Real.div_rpow (by positivity) (Real.sqrt_nonneg _), Real.mul_rpow hπ.le (by positivity),
    Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le, ← Real.rpow_natCast m 2, ← Real.rpow_mul hm.le]
  have e1 : π ^ (-(1 / 2) : ℝ) * π ^ (-(1 / 2) : ℝ) = 1 / π := by
    rw [← Real.rpow_add hπ]; norm_num; rw [Real.rpow_neg_one]
  have e2 : (-x) ^ (-(1 / 4) : ℝ) / (-x) ^ ((1 / 2 : ℝ) * (-(1 / 2))) = 1 := by
    rw [← Real.rpow_sub hu]; norm_num
  have e3 : m ^ (((2 : ℕ) : ℝ) * (-(1 / 2))) = 1 / m := by
    rw [show ((2 : ℕ) : ℝ) * (-(1 / 2)) = -1 by norm_num, Real.rpow_neg_one, one_div]
  rw [e3]
  have hx4 : 0 < (-x) ^ ((1 / 2 : ℝ) * (-(1 / 2))) := by positivity
  calc 1 / (π * m) = (π ^ (-(1 / 2) : ℝ) * π ^ (-(1 / 2) : ℝ)) *
        ((-x) ^ (-(1 / 4) : ℝ) / (-x) ^ ((1 / 2 : ℝ) * (-(1 / 2)))) * (1 / m) := by
        rw [e1, e2]; field_simp
    _ = _ := by field_simp

theorem inv_pi_airyN_eq {x : ℝ} (hx : x < 0) :
    1 / (π * airyN x) = π ^ (-(1 / 2) : ℝ) * (((-x) ^ (3 / 2 : ℝ)) ^ (-(1 / 6) : ℝ) *
      (π * airyN x ^ 2 / Real.sqrt (-x)) ^ (-(1 / 2) : ℝ)) := by
  rw [neg_rpow_three_halves_neg_sixth hx.le, inv_pi_mul_eq' hx (airyN_pos x)]; ring

/-- **W expansion**: `1/(πN(x(t))) = π^{−1/2} t^{−1/6} W(t) + O(t^{−1/6−10})`. -/
theorem airyPhiX_W_asymp : ∃ C, ∀ᶠ t in atTop,
    |1 / (π * airyN (airyPhiX t)) - π ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 6) : ℝ) * zeroW (1 / t ^ 2)| ≤
      C * t ^ (-(1 / 6) : ℝ) / t ^ 10 := by
  have hp : Continuous zeroPPhi := by unfold zeroPPhi; fun_prop
  have hR : Continuous zeroRPhi := by unfold zeroRPhi; fun_prop
  have hEp : Continuous zeroEPhi := by unfold zeroEPhi; fun_prop
  have hW : Continuous zeroW := by unfold zeroW; fun_prop
  have hR3 : Continuous zeroR3Phi := by unfold zeroR3Phi; fun_prop
  have hR4 : Continuous zeroR4Phi := by unfold zeroR4Phi; fun_prop
  obtain ⟨C₀, hC₀⟩ := inv_asymp tendsto_airyPhiV airyPhiV_err hp (by simp [zeroPPhi]) hR
    zeroPPhi_id
  obtain ⟨C, hC⟩ := sixth_asymp_W airyPhiE_err hp (by simp [zeroPPhi]) hEp
    (by simp [zeroEPhi]) hW (by simp [zeroW]) hR3 hR4 hC₀ zeroEPhi_id zeroW_id
  refine ⟨π ^ (-(1 / 2) : ℝ) * C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with t h ht
  have hx := (airyPhiX_spec ht).1
  rw [inv_pi_airyN_eq hx]
  have hπ : 0 < π ^ (-(1 / 2) : ℝ) := by positivity
  rw [show π ^ (-(1 / 2) : ℝ) * (((-airyPhiX t) ^ (3 / 2 : ℝ)) ^ (-(1 / 6) : ℝ) *
      (π * airyN (airyPhiX t) ^ 2 / Real.sqrt (-airyPhiX t)) ^ (-(1 / 2) : ℝ)) -
      π ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 6) : ℝ) * zeroW (1 / t ^ 2) =
      π ^ (-(1 / 2) : ℝ) * (((-airyPhiX t) ^ (3 / 2 : ℝ)) ^ (-(1 / 6) : ℝ) *
      airyPhiE t ^ (-(1 / 2) : ℝ) - t ^ (-(1 / 6) : ℝ) * zeroW (1 / t ^ 2)) by
    unfold airyPhiE; ring, abs_mul, abs_of_pos hπ]
  calc _ ≤ π ^ (-(1 / 2) : ℝ) * (C * t ^ (-(1 / 6) : ℝ) / t ^ 10) := by gcongr
    _ = _ := by ring

/-- **DLMF 9.9.9**: `Ai(a′_k) = (−1)^{k−1} W((3π/8)(4k − 3))`, `W(t) = π^{−1/2} t^{−1/6}(1 − (7/96)t^{−2}
+ (1673/6144)t^{−4} − (84394709/26542080)t^{−6} + (780277135421/10192158720)t^{−8} + O(t^{−10}))`. -/
theorem dlmf_9_9_9 : ∃ C, ∀ᶠ k : ℕ in atTop,
    |Airy.Ai (airyZeroAD k) - (-1) ^ (k - 1) * (π ^ (-(1 / 2) : ℝ) *
      (3 / 8 * π * (4 * k - 3)) ^ (-(1 / 6) : ℝ) * zeroW (1 / (3 / 8 * π * (4 * k - 3)) ^ 2))| ≤
        C * (3 / 8 * π * (4 * k - 3)) ^ (-(1 / 6) : ℝ) / (3 / 8 * π * (4 * k - 3)) ^ 10 := by
  obtain ⟨C, hC⟩ := airyPhiX_W_asymp
  refine ⟨C, ?_⟩
  filter_upwards [(tendsto_zero_t 3).eventually hC, eventually_ge_atTop 1] with k h hk
  have e : airyZeroAD k = airyPhiX (3 / 8 * π * (4 * k - 3)) := by
    rw [airyZeroAD, airyPhiX]; congr 1; ring
  rw [(dlmf_9_9_4 hk).1, e, div_eq_mul_one_div, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]
  exact h

/-- **DLMF 9.9.13**: `Bi(b′_k) = (−1)^k W((3π/8)(4k − 1))`. -/
theorem dlmf_9_9_13 : ∃ C, ∀ᶠ k : ℕ in atTop,
    |Airy.Bi (airyZeroBD k) - (-1) ^ k * (π ^ (-(1 / 2) : ℝ) *
      (3 / 8 * π * (4 * k - 1)) ^ (-(1 / 6) : ℝ) * zeroW (1 / (3 / 8 * π * (4 * k - 1)) ^ 2))| ≤
        C * (3 / 8 * π * (4 * k - 1)) ^ (-(1 / 6) : ℝ) / (3 / 8 * π * (4 * k - 1)) ^ 10 := by
  obtain ⟨C, hC⟩ := airyPhiX_W_asymp
  refine ⟨C, ?_⟩
  filter_upwards [(tendsto_zero_t 1).eventually hC, eventually_ge_atTop 1] with k h hk
  have e : airyZeroBD k = airyPhiX (3 / 8 * π * (4 * k - 1)) := by
    rw [airyZeroBD, airyPhiX]; congr 1; ring
  rw [(dlmf_9_9_4 hk).2, e, div_eq_mul_one_div, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]
  exact h

end Azurite.DLMF
