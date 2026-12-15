/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section18Large
public import Azurite.Texts.DLMF.Chapter8.Section11Uniform

@[expose] public section

/-!
# DLMF §8.18(iii): the symmetric case — `x₀`, `η`, `c₀` (8.18.8, 8.18.10–8.18.12)

* `symX0 a b = a/(a + b)` (8.18.8).
* `symPsi p x = p ln(x/p) + (1 − p) ln((1 − x)/(1 − p)) ≤ 0` (`symPsi_nonpos`, `= 0` only at
  `x = p`); `symEta p x` is the solution of 8.18.10, `−η²/2 = symPsi p x`, with the sign of
  `x − p` (**`dlmf_8_18_10`**, unique: `dlmf_8_18_10_unique`).
* `symC0 p x = 1/η − √(p(1 − p))/(x − p)` (8.18.11) and its limiting value at `x = p`
  (**`dlmf_8_18_12`**), from the expansion `−symPsi = v²/(2p(1 − p)) + κ v³ + O(v⁴)`, `v = x − p`,
  `κ = (1/(1 − p)² − 1/p²)/3`.
-/

open Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-- **DLMF 8.18.8**: `x₀ = a/(a + b)`. -/
noncomputable def symX0 (a b : ℝ) : ℝ := a / (a + b)

/-- The right side of 8.18.10: `x₀ ln(x/x₀) + (1 − x₀) ln((1 − x)/(1 − x₀))`. -/
noncomputable def symPsi (p x : ℝ) : ℝ := p * Real.log (x / p) + (1 - p) * Real.log ((1 - x) / (1 - p))

/-- The `η` of 8.18.10: `−η²/2 = symPsi p x` with `η/(x − p) > 0`. -/
noncomputable def symEta (p x : ℝ) : ℝ :=
  if x < p then -Real.sqrt (-2 * symPsi p x) else Real.sqrt (-2 * symPsi p x)

/-- **DLMF 8.18.11**: `c₀(η) = 1/η − √(x₀(1 − x₀))/(x − x₀)`. -/
noncomputable def symC0 (p x : ℝ) : ℝ := 1 / symEta p x - Real.sqrt (p * (1 - p)) / (x - p)

theorem symPsi_nonpos {p x : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    symPsi p x ≤ 0 := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < x / p from div_pos hx.1 hp.1)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < (1 - x) / (1 - p) from
    div_pos (by linarith [hx.2]) (by linarith [hp.2]))
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  calc symPsi p x ≤ p * (x / p - 1) + (1 - p) * ((1 - x) / (1 - p) - 1) := by
        unfold symPsi
        exact add_le_add (mul_le_mul_of_nonneg_left h1 hp.1.le)
          (mul_le_mul_of_nonneg_left h2 hp1.le)
    _ = 0 := by have := hp.1.ne'; have := hp1.ne'; field_simp; ring

theorem symPsi_neg {p x : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) (hxp : x ≠ p) :
    symPsi p x < 0 := by
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  have h1 := Real.log_lt_sub_one_of_pos (show 0 < x / p from div_pos hx.1 hp.1)
    (by rw [Ne, div_eq_one_iff_eq hp.1.ne']; exact hxp)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < (1 - x) / (1 - p) from
    div_pos (by linarith [hx.2]) hp1)
  calc symPsi p x < p * (x / p - 1) + (1 - p) * ((1 - x) / (1 - p) - 1) := by
        unfold symPsi
        exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 hp.1)
          (mul_le_mul_of_nonneg_left h2 hp1.le)
    _ = 0 := by have := hp.1.ne'; have := hp1.ne'; field_simp; ring

/-- **DLMF 8.18.10**: `−η²/2 = x₀ ln(x/x₀) + (1 − x₀) ln((1 − x)/(1 − x₀))` with `η/(x − x₀) > 0`. -/
theorem dlmf_8_18_10 {p x : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    -(1 / 2) * symEta p x ^ 2 = symPsi p x ∧ (x ≠ p → 0 < symEta p x / (x - p)) := by
  have h0 : 0 ≤ -2 * symPsi p x := by linarith [symPsi_nonpos hp hx]
  have hsq : symEta p x ^ 2 = -2 * symPsi p x := by
    unfold symEta; split_ifs
    · rw [neg_sq, Real.sq_sqrt h0]
    · rw [Real.sq_sqrt h0]
  refine ⟨by rw [hsq]; ring, fun hxp => ?_⟩
  have hpos : 0 < Real.sqrt (-2 * symPsi p x) :=
    Real.sqrt_pos.2 (by linarith [symPsi_neg hp hx hxp])
  unfold symEta
  split_ifs with h
  · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  · exact div_pos hpos (by rcases lt_or_gt_of_ne hxp with h' | h' <;> [exact absurd h' h; linarith])

/-- The solution of 8.18.10 is unique. -/
theorem dlmf_8_18_10_unique {p x e : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1)
    (he : -(1 / 2) * e ^ 2 = symPsi p x) (hs : x ≠ p → 0 < e / (x - p)) : e = symEta p x := by
  obtain ⟨h1, h2⟩ := dlmf_8_18_10 hp hx
  have hsq : e ^ 2 = symEta p x ^ 2 := by linarith
  rcases eq_or_ne x p with rfl | hxp
  · have : symEta x x = 0 := by
      simp [symEta, symPsi, div_self hp.1.ne', div_self (show 1 - x ≠ 0 by linarith [hp.2])]
    rw [this] at hsq ⊢; nlinarith [sq_nonneg e]
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · exact h
    · exfalso
      have a1 := hs hxp
      have a2 := h2 hxp
      rw [h, neg_div] at a1
      linarith

/-- `κ = (1/(1 − p)² − 1/p²)/3`, the cubic coefficient of `−symPsi`. -/
noncomputable def symKappa (p : ℝ) : ℝ := (1 / (1 - p) ^ 2 - 1 / p ^ 2) / 3

/-- `−symPsi(p, p + v) = v²/(2p(1 − p)) + κ v³ + E`, `|E| ≤ 2(1/p³ + 1/(1 − p)³) v⁴`
(`|v| ≤ min(p, 1 − p)/2`). -/
theorem symPsi_expand {p v : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hv1 : |v| ≤ p / 2)
    (hv2 : |v| ≤ (1 - p) / 2) :
    |-symPsi p (p + v) - v ^ 2 / (2 * (p * (1 - p))) - symKappa p * v ^ 3| ≤
      2 * (1 / p ^ 3 + 1 / (1 - p) ^ 3) * v ^ 4 := by
  have hp0 := hp.1
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  have hu1 : |v / p| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hp0, div_le_iff₀ hp0]; linarith
  have hu2 : |-v / (1 - p)| ≤ 1 / 2 := by
    rw [abs_div, abs_neg, abs_of_pos hp1, div_le_iff₀ hp1]; linarith
  have r1 := abs_log_one_add_sub_le hu1
  have r2 := abs_log_one_add_sub_le hu2
  have e1 : (p + v) / p = 1 + v / p := by field_simp
  have e2 : (1 - (p + v)) / (1 - p) = 1 + -v / (1 - p) := by field_simp; ring
  set R1 := Real.log (1 + v / p) - v / p + (v / p) ^ 2 / 2 - (v / p) ^ 3 / 3
  set R2 := Real.log (1 + -v / (1 - p)) - -v / (1 - p) + (-v / (1 - p)) ^ 2 / 2 -
    (-v / (1 - p)) ^ 3 / 3
  have hE : -symPsi p (p + v) - v ^ 2 / (2 * (p * (1 - p))) - symKappa p * v ^ 3 =
      -(p * R1) - (1 - p) * R2 := by
    simp only [symPsi, symKappa, e1, e2, R1, R2]
    field_simp
    ring
  rw [hE]
  calc |-(p * R1) - (1 - p) * R2| ≤ p * |R1| + (1 - p) * |R2| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos hp0, abs_of_pos hp1]
    _ ≤ p * (2 * (v / p) ^ 4) + (1 - p) * (2 * (-v / (1 - p)) ^ 4) := by gcongr
    _ = 2 * (1 / p ^ 3 + 1 / (1 - p) ^ 3) * v ^ 4 := by field_simp

/-- **DLMF 8.18.12**: the limiting value `c₀(0) = (1 − 2x₀)/(3√(x₀(1 − x₀)))`, i.e.
`c₀(η) → (1 − 2x₀)/(3√(x₀(1 − x₀)))` as `x → x₀`. -/
theorem dlmf_8_18_12 {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (symC0 p) (𝓝[≠] p) (𝓝 ((1 - 2 * p) / (3 * Real.sqrt (p * (1 - p))))) := by
  have hp0 := hp.1
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  set s := Real.sqrt (p * (1 - p)) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = p * (1 - p) := Real.sq_sqrt (by positivity)
  clear_value s
  set κ := symKappa p
  set C := 2 * (1 / p ^ 3 + 1 / (1 - p) ^ 3)
  -- the remainder `E(x)`
  set E : ℝ → ℝ := fun x => -symPsi p x - (x - p) ^ 2 / (2 * (p * (1 - p))) - κ * (x - p) ^ 3
  set Q : ℝ → ℝ := fun x => 2 * (-symPsi p x) / (x - p) ^ 2
  set F : ℝ → ℝ := fun x => Real.sqrt (Q x)
  -- near `p`
  have hnear : ∀ᶠ x in 𝓝[≠] p, |x - p| ≤ p / 2 ∧ |x - p| ≤ (1 - p) / 2 ∧ x ≠ p := by
    have h1 : ∀ᶠ x in 𝓝 p, |x - p| ≤ min (p / 2) ((1 - p) / 2) := by
      have := Metric.closedBall_mem_nhds p (show 0 < min (p / 2) ((1 - p) / 2) by positivity)
      filter_upwards [this] with x hx; rwa [Metric.mem_closedBall, Real.dist_eq] at hx
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds h1, self_mem_nhdsWithin] with x hx hne
    exact ⟨hx.trans (min_le_left _ _), hx.trans (min_le_right _ _), hne⟩
  have hEb : ∀ᶠ x in 𝓝[≠] p, |E x| ≤ C * (x - p) ^ 4 := by
    filter_upwards [hnear] with x ⟨h1, h2, _⟩
    have := symPsi_expand (v := x - p) hp h1 h2
    rwa [show p + (x - p) = x by ring] at this
  -- `E/(x − p)² → 0`, `E/(x − p)³ → 0`
  have hlim0 : Tendsto (fun x : ℝ => C * (x - p) ^ 2) (𝓝[≠] p) (𝓝 0) := by
    have : Tendsto (fun x : ℝ => C * (x - p) ^ 2) (𝓝 p) (𝓝 (C * (p - p) ^ 2)) :=
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).tendsto p)
    rw [sub_self, zero_pow two_ne_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim1 : Tendsto (fun x : ℝ => C * |x - p|) (𝓝[≠] p) (𝓝 0) := by
    have : Tendsto (fun x : ℝ => C * |x - p|) (𝓝 p) (𝓝 (C * |p - p|)) :=
      ((continuous_const.mul ((continuous_id.sub continuous_const).abs)).tendsto p)
    rw [sub_self, abs_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hE2 : Tendsto (fun x => E x / (x - p) ^ 2) (𝓝[≠] p) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [hEb, hnear] with x hx ⟨_, _, hne⟩
    have hv : 0 < (x - p) ^ 2 := by have : x - p ≠ 0 := sub_ne_zero.2 hne; positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hv, div_le_iff₀ hv]
    nlinarith [hx]
  have hE3 : Tendsto (fun x => E x / (x - p) ^ 3) (𝓝[≠] p) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim1
    filter_upwards [hEb, hnear] with x hx ⟨_, _, hne⟩
    have hv : 0 < |x - p| := abs_pos.2 (sub_ne_zero.2 hne)
    rw [Real.norm_eq_abs, abs_div, abs_pow, div_le_iff₀ (by positivity)]
    calc |E x| ≤ C * (x - p) ^ 4 := hx
      _ = C * |x - p| * |x - p| ^ 3 := by
          rw [show (x - p) ^ 4 = |x - p| ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)]]
          ring
  -- `Q → 1/s²`, `F → 1/s`
  have hQeq : ∀ᶠ x in 𝓝[≠] p, Q x = 1 / s ^ 2 + 2 * κ * (x - p) + 2 * (E x / (x - p) ^ 2) := by
    filter_upwards [hnear] with x ⟨_, _, hne⟩
    have hv : x - p ≠ 0 := sub_ne_zero.2 hne
    simp only [Q, E, hs2]
    field_simp
    ring
  have hQ : Tendsto Q (𝓝[≠] p) (𝓝 (1 / s ^ 2)) := by
    have h1 : Tendsto (fun x : ℝ => 1 / s ^ 2 + 2 * κ * (x - p)) (𝓝[≠] p) (𝓝 (1 / s ^ 2)) := by
      have : Tendsto (fun x : ℝ => 1 / s ^ 2 + 2 * κ * (x - p)) (𝓝 p)
          (𝓝 (1 / s ^ 2 + 2 * κ * (p - p))) :=
        ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).tendsto p)
      rw [sub_self, mul_zero, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have := h1.add (hE2.const_mul 2)
    rw [mul_zero, add_zero] at this
    exact this.congr' (hQeq.mono fun x hx => hx.symm)
  have hF : Tendsto F (𝓝[≠] p) (𝓝 (1 / s)) := by
    have := hQ.sqrt
    rwa [Real.sqrt_div' _ (by positivity), Real.sqrt_one, Real.sqrt_sq hs0.le] at this
  -- the formula for `c₀`
  have hpos : ∀ᶠ x in 𝓝[≠] p, 0 < F x := by
    have := hF.eventually (lt_mem_nhds (show (0 : ℝ) < 1 / s by positivity))
    exact this
  have hx01 : ∀ᶠ x in 𝓝[≠] p, x ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [hnear] with x ⟨h1, h2, _⟩
    have := (abs_le.1 h1); have := (abs_le.1 h2)
    exact ⟨by linarith, by linarith⟩
  have hc0 : ∀ᶠ x in 𝓝[≠] p, symC0 p x =
      -(2 * s ^ 2 * κ + 2 * s ^ 2 * (E x / (x - p) ^ 3)) / (F x * (1 + s * F x)) := by
    filter_upwards [hnear, hpos, hx01] with x ⟨_, _, hne⟩ hF0 hx
    have hv : x - p ≠ 0 := sub_ne_zero.2 hne
    have hQ0 : 0 ≤ Q x := by
      simp only [Q]; exact div_nonneg (by linarith [symPsi_nonpos hp hx]) (by positivity)
    have hF2 : F x ^ 2 = Q x := Real.sq_sqrt hQ0
    have hEta : symEta p x = (x - p) * F x := by
      have hsq : Real.sqrt (-2 * symPsi p x) = |x - p| * F x := by
        simp only [F, Q]
        rw [show 2 * -symPsi p x = -2 * symPsi p x by ring, Real.sqrt_div' _ (by positivity),
          Real.sqrt_sq_eq_abs]
        have : |x - p| ≠ 0 := abs_ne_zero.2 hv
        field_simp
      unfold symEta
      split_ifs with h
      · rw [hsq, abs_of_neg (by linarith)]; ring
      · have hgt : 0 < x - p := by
          rcases lt_or_gt_of_ne hne with h' | h'
          · exact absurd h' h
          · linarith
        rw [hsq, abs_of_pos hgt]
    have hkey : s ^ 2 * F x ^ 2 = 1 + 2 * s ^ 2 * κ * (x - p) + 2 * s ^ 2 * (E x / (x - p) ^ 2) := by
      rw [hF2]; simp only [Q, E, hs2]; field_simp; ring
    have h1sF : 0 < 1 + s * F x := by positivity
    rw [symC0, hEta, ← hs]
    have : s ^ 2 * F x ^ 2 * (x - p) ^ 2 = (x - p) ^ 2 + 2 * s ^ 2 * κ * (x - p) ^ 3 +
        2 * s ^ 2 * E x := by
      rw [hkey]; field_simp
    have hF0' := hF0.ne'
    have h1sF' := h1sF.ne'
    have h1sF'' : 1 + F x * s ≠ 0 := by rw [mul_comm]; exact h1sF'
    have hs0' := hs0.ne'
    generalize E x = e at this ⊢
    generalize F x = f at this hF0' h1sF' h1sF'' ⊢
    field_simp
    linear_combination (-1 : ℝ) * this
  have hlim := ((tendsto_const_nhds (x := 2 * s ^ 2 * κ)).add (hE3.const_mul (2 * s ^ 2))).neg.div
    (hF.mul ((tendsto_const_nhds (x := (1 : ℝ))).add (hF.const_mul s)))
    (ne_of_gt (by positivity))
  have hval : -(2 * s ^ 2 * κ + 2 * s ^ 2 * 0) / (1 / s * (1 + s * (1 / s))) =
      (1 - 2 * p) / (3 * s) := by
    simp only [κ, symKappa]
    have := hs0.ne'
    have hp0' := hp0.ne'
    have hp1' := hp1.ne'
    field_simp
    have hs4 : s ^ 4 = p ^ 2 * (1 - p) ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]; ring
    linear_combination (2 - 4 * p) * hs4
  rw [hval] at hlim
  exact hlim.congr' (hc0.mono fun x hx => hx.symm)

end Azurite.DLMF
