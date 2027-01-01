/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section2
public import Azurite.Texts.DLMF.Chapter9.Section2
public import Azurite.Texts.DLMF.Chapter10.Section13
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

/-!
# DLMF §12.15: Generalized parabolic cylinder functions — the equation and its power series

12.15.1 is `w″ + (ν + 1/λ − z^λ/λ²)w = 0`. DLMF states the equation, notes that it contains 12.2.4 (`λ = 2`), and refers to Faierman (1992) for power series and asymptotic expansions of a
solution. That paper was not available; what follows is derived from the equation, for every real `λ > 0`, complex `ν` and `z` in the plane cut along `(−∞, 0]` (principal branch of `z^λ`).

* `dlmf_12_15_1_series`: two solutions `gw λ κ s`, `s = 0, 1`, `κ = ν + 1/λ`, given by double power series `z^s ∑ c_{jk} z^{2j + k(λ+2)}`, with Wronskian `1`; `w₀ → 1`, `w₀′ → 0`, `w₁ → 0`,
  `w₁′ → 1` as `z → 0`.
* `dlmf_12_15_1_general`: on a connected open set every solution is `Aw₀ + Bw₁`.
* `dlmf_12_15_1_two`: for `λ = 2` they are the even and the odd solution of 12.2.2 with `a = −ν − ½`. `dlmf_12_15_1_one`: for `λ = 1` the solutions are Airy functions of `z − ν − 1`.
  `dlmf_12_15_1_bessel`: for `ν = −1/λ` they are cylinder functions of order `1/(λ + 2)`.
-/

open Complex Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

/-- `w₁ = w′` and `w″ = (z^λ/λ² − κ)w` on `D`. With `κ = ν + 1/λ` this is **DLMF 12.15.1**. -/
def IsGW (D : Set ℂ) (L : ℝ) (κ : ℂ) (w w₁ : ℂ → ℂ) : Prop :=
  ∀ z ∈ D, HasDerivAt w (w₁ z) z ∧ HasDerivAt w₁ ((z ^ (L : ℂ) / (L : ℂ) ^ 2 - κ) * w z) z

/-! ### The coefficients -/

/-- The exponent `s + 2j + k(λ + 2)`. -/
noncomputable def gwE (L : ℝ) (s : ℕ) (p : ℕ × ℕ) : ℝ := s + 2 * p.1 + p.2 * (L + 2)

/-- The coefficients: `e(e − 1)c_{jk} = −κc_{j−1,k} + λ^{−2}c_{j,k−1}`, `e = s + 2j + k(λ + 2)`. -/
noncomputable def gwC (L : ℝ) (κ : ℂ) (s : ℕ) : ℕ → ℕ → ℂ
  | 0, 0 => 1
  | j + 1, 0 => -κ * gwC L κ s j 0 / (gwE L s (j + 1, 0) * (gwE L s (j + 1, 0) - 1))
  | 0, k + 1 => gwC L κ s 0 k / (L : ℂ) ^ 2 / (gwE L s (0, k + 1) * (gwE L s (0, k + 1) - 1))
  | j + 1, k + 1 => (-κ * gwC L κ s j (k + 1) + gwC L κ s (j + 1) k / (L : ℂ) ^ 2) /
      (gwE L s (j + 1, k + 1) * (gwE L s (j + 1, k + 1) - 1))
  termination_by j k => j + k

section
variable {L : ℝ} (hL : 0 < L) (κ : ℂ) {s : ℕ} (hs : s ≤ 1)
include hL

theorem gwE_ge (s : ℕ) (p : ℕ × ℕ) : 2 * ((p.1 : ℝ) + p.2) ≤ gwE L s p := by
  have h1 : (0 : ℝ) ≤ s := s.cast_nonneg
  have h2 := mul_nonneg (p.2.cast_nonneg : (0 : ℝ) ≤ p.2) hL.le
  unfold gwE; linarith

theorem gwE_mul_ge (s : ℕ) {p : ℕ × ℕ} (hp : p.1 + p.2 ≠ 0) : ((p.1 : ℝ) + p.2) ≤ gwE L s p * (gwE L s p - 1) ∧ 2 ≤ gwE L s p := by
  have h := gwE_ge hL s p
  have h1 : (1 : ℝ) ≤ (p.1 : ℝ) + p.2 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
  exact ⟨by nlinarith, by linarith⟩

theorem gwC_bound (s : ℕ) : ∀ n j k : ℕ, j + k = n → ‖gwC L κ s j k‖ ≤ ‖κ‖ ^ j / j ! * ((1 / L ^ 2) ^ k / k !) := by
  have hb : 0 ≤ 1 / L ^ 2 := by positivity
  -- one step of the recursion
  have step {j k : ℕ} (hn : j + k ≠ 0) {x : ℂ} (hx : ‖x‖ ≤ ((j : ℝ) + k) * (‖κ‖ ^ j / j ! * ((1 / L ^ 2) ^ k / k !))) :
      ‖x / (gwE L s (j, k) * (gwE L s (j, k) - 1))‖ ≤ ‖κ‖ ^ j / j ! * ((1 / L ^ 2) ^ k / k !) := by
    obtain ⟨h1, h2⟩ := gwE_mul_ge hL s (p := (j, k)) hn
    have hpos : 0 < gwE L s (j, k) * (gwE L s (j, k) - 1) := mul_pos (by linarith) (by linarith)
    rw [show ((gwE L s (j, k) : ℂ) * (gwE L s (j, k) - 1)) = ((gwE L s (j, k) * (gwE L s (j, k) - 1) : ℝ) : ℂ) by push_cast; ring,
      norm_div, norm_real, Real.norm_of_nonneg hpos.le, div_le_iff₀ hpos]
    refine hx.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have fj (j : ℕ) (a : ℝ) : ((j : ℝ) + 1) * (a ^ (j + 1) / ((j + 1)! : ℕ)) = a * (a ^ j / j !) := by
    rw [Nat.factorial_succ]; push_cast; field_simp; ring
  have hdiv (x : ℂ) : ‖x / (L : ℂ) ^ 2‖ = 1 / L ^ 2 * ‖x‖ := by
    rw [norm_div, norm_pow, norm_real, Real.norm_of_nonneg hL.le]; ring
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j k hjk
    match j, k with
    | 0, 0 => simp [gwC]
    | j + 1, 0 =>
      rw [gwC]
      refine step (by omega) ?_
      have h := ih (j + 0) (by omega) j 0 rfl
      rw [norm_mul, norm_neg]
      calc ‖κ‖ * ‖gwC L κ s j 0‖ ≤ ‖κ‖ * (‖κ‖ ^ j / j ! * ((1 / L ^ 2) ^ 0 / 0 !)) := by gcongr
        _ = (((j + 1 : ℕ) : ℝ) + (0 : ℕ)) * (‖κ‖ ^ (j + 1) / (j + 1)! * ((1 / L ^ 2) ^ 0 / 0 !)) := by
          have := fj j ‖κ‖; push_cast at this ⊢
          linear_combination -((1 / L ^ 2) ^ 0 / 0 !) * this
    | 0, k + 1 =>
      rw [gwC]
      refine step (by omega) ?_
      have h := ih (0 + k) (by omega) 0 k rfl
      rw [hdiv]
      calc 1 / L ^ 2 * ‖gwC L κ s 0 k‖ ≤ 1 / L ^ 2 * (‖κ‖ ^ 0 / 0 ! * ((1 / L ^ 2) ^ k / k !)) := by gcongr
        _ = (((0 : ℕ) : ℝ) + (k + 1 : ℕ)) * (‖κ‖ ^ 0 / 0 ! * ((1 / L ^ 2) ^ (k + 1) / (k + 1)!)) := by
          have := fj k (1 / L ^ 2); push_cast at this ⊢
          linear_combination -(‖κ‖ ^ 0 / 0 !) * this
    | j + 1, k + 1 =>
      rw [gwC]
      refine step (by omega) ?_
      have h1 := ih (j + (k + 1)) (by omega) j (k + 1) rfl
      have h2 := ih (j + 1 + k) (by omega) (j + 1) k rfl
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_neg, hdiv]
      calc ‖κ‖ * ‖gwC L κ s j (k + 1)‖ + 1 / L ^ 2 * ‖gwC L κ s (j + 1) k‖
          ≤ ‖κ‖ * (‖κ‖ ^ j / j ! * ((1 / L ^ 2) ^ (k + 1) / (k + 1)!)) + 1 / L ^ 2 * (‖κ‖ ^ (j + 1) / (j + 1)! * ((1 / L ^ 2) ^ k / k !)) := by gcongr
        _ = (((j + 1 : ℕ) : ℝ) + (k + 1 : ℕ)) * (‖κ‖ ^ (j + 1) / (j + 1)! * ((1 / L ^ 2) ^ (k + 1) / (k + 1)!)) := by
          have a1 := fj j ‖κ‖; have a2 := fj k (1 / L ^ 2); push_cast at a1 a2 ⊢
          linear_combination -((1 / L ^ 2) ^ (k + 1) / (k + 1)!) * a1 - (‖κ‖ ^ (j + 1) / (j + 1)!) * a2

/-! ### Convergence -/

/-- The growth factor of the majorant on `|z| ≤ R`. -/
noncomputable def gwT (L R : ℝ) : ℝ := (L + 3) ^ 2 * R ^ (L + 2)
/-- The majorant on `|z| ≤ R`, `R ≥ 1`. -/
noncomputable def gwU (L : ℝ) (κ : ℂ) (R : ℝ) (p : ℕ × ℕ) : ℝ := R * ((‖κ‖ * gwT L R) ^ p.1 / p.1 ! * ((1 / L ^ 2 * gwT L R) ^ p.2 / p.2 !))

theorem summable_gwU {R : ℝ} (hR : 1 ≤ R) : Summable (gwU L κ R) := by
  have hT : 0 ≤ gwT L R := by unfold gwT; positivity
  exact ((Real.summable_pow_div_factorial _).mul_of_nonneg (Real.summable_pow_div_factorial _) (fun _ => by positivity) (fun _ => by positivity)).mul_left R

include hs in
/-- A polynomial factor `q ≤ (1 + (λ+2)n)²` and a power `|z|^t`, `0 ≤ t ≤ e`. -/
theorem gw_term_bound {R : ℝ} (hR : 1 ≤ R) (p : ℕ × ℕ) {z : ℂ} (hz : ‖z‖ ≤ R) (hz0 : z ≠ 0) {q t : ℝ} (hq : |q| ≤ gwE L s p ^ 2 ∨ |q| ≤ 1)
    (ht : 0 ≤ t) (hte : t ≤ gwE L s p) : ‖gwC L κ s p.1 p.2 * (q * z ^ (t : ℂ))‖ ≤ gwU L κ R p := by
  obtain ⟨j, k⟩ := p
  have hb := gwC_bound hL κ s (j + k) j k rfl
  have hzp := norm_pos_iff.mpr hz0
  obtain ⟨n, hn⟩ : ∃ n, n = j + k := ⟨_, rfl⟩
  have hs1 : (s : ℝ) ≤ 1 := by exact_mod_cast hs
  have hE : gwE L s (j, k) ≤ 1 + n * (L + 2) := by
    have := mul_nonneg (j.cast_nonneg : (0 : ℝ) ≤ j) hL.le
    rw [hn]; unfold gwE; push_cast; nlinarith
  have hE0 : 0 ≤ gwE L s (j, k) := le_trans (by positivity) (gwE_ge hL s (j, k))
  have hbern : 1 + n * (L + 2) ≤ (L + 3) ^ n := by
    have := one_add_mul_le_pow (show -2 ≤ L + 2 by linarith) n
    rwa [show 1 + (L + 2) = L + 3 by ring] at this
  have h3 : 1 ≤ (L + 3) ^ n := one_le_pow₀ (by linarith)
  have hq' : |q| ≤ ((L + 3) ^ n) ^ 2 := by
    rcases hq with h | h
    · exact h.trans (pow_le_pow_left₀ hE0 (hE.trans hbern) 2)
    · exact h.trans (one_le_pow₀ h3)
  have hpow : ‖z ^ (t : ℂ)‖ ≤ R * (R ^ (L + 2)) ^ n := by
    rw [norm_cpow_real z t]
    calc ‖z‖ ^ t ≤ R ^ t := Real.rpow_le_rpow hzp.le hz ht
      _ ≤ R ^ (1 + n * (L + 2)) := Real.rpow_le_rpow_of_exponent_le hR (hte.trans hE)
      _ = R * (R ^ (L + 2)) ^ n := by
        rw [Real.rpow_add (by linarith), Real.rpow_one, mul_comm (n : ℝ), Real.rpow_mul (by linarith), Real.rpow_natCast]
  rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs]
  have hR0 : 0 ≤ R := by linarith
  calc ‖gwC L κ s j k‖ * (|q| * ‖z ^ (t : ℂ)‖)
      ≤ (‖κ‖ ^ j / j ! * ((1 / L ^ 2) ^ k / k !)) * (((L + 3) ^ n) ^ 2 * (R * (R ^ (L + 2)) ^ n)) := by gcongr
    _ = gwU L κ R (j, k) := by
      unfold gwU gwT
      dsimp only
      generalize L + 3 = T
      rw [hn]; ring

end

/-! ### The solutions -/

/-- The solution `w_s(z) = ∑ c_{jk} z^{s + 2j + k(λ+2)}`. -/
noncomputable def gw (L : ℝ) (κ : ℂ) (s : ℕ) (z : ℂ) : ℂ := ∑' p : ℕ × ℕ, gwC L κ s p.1 p.2 * z ^ (gwE L s p : ℂ)
/-- `w_s′`. -/
noncomputable def gwD (L : ℝ) (κ : ℂ) (s : ℕ) (z : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, gwC L κ s p.1 p.2 * (gwE L s p * z ^ ((gwE L s p - 1 : ℝ) : ℂ))

section
variable {L : ℝ} (hL : 0 < L) (κ : ℂ) {s : ℕ} (hs : s ≤ 1)
include hL hs

/-- An exponent is `0`, `1` or at least `2`. -/
theorem gwE_cases (p : ℕ × ℕ) : gwE L s p = 0 ∨ gwE L s p = 1 ∨ 2 ≤ gwE L s p := by
  by_cases h : p.1 + p.2 = 0
  · have h1 : p.1 = 0 := by omega
    have h2 : p.2 = 0 := by omega
    interval_cases s <;> simp [gwE, h1, h2]
  · exact Or.inr (Or.inr (gwE_mul_ge hL s h).2)

theorem gw_b0 {R : ℝ} (hR : 1 ≤ R) (p : ℕ × ℕ) {z : ℂ} (hz : ‖z‖ ≤ R) (hz0 : z ≠ 0) :
    ‖gwC L κ s p.1 p.2 * z ^ (gwE L s p : ℂ)‖ ≤ gwU L κ R p := by
  have h := gw_term_bound hL κ hs hR p hz hz0 (q := 1) (t := gwE L s p) (Or.inr (by simp)) (le_trans (by positivity) (gwE_ge hL s p)) le_rfl
  simpa using h

theorem gw_b1 {R : ℝ} (hR : 1 ≤ R) (p : ℕ × ℕ) {z : ℂ} (hz : ‖z‖ ≤ R) (hz0 : z ≠ 0) :
    ‖gwC L κ s p.1 p.2 * (gwE L s p * z ^ ((gwE L s p - 1 : ℝ) : ℂ))‖ ≤ gwU L κ R p := by
  have hU : 0 ≤ gwU L κ R p := (norm_nonneg _).trans (gw_b0 hL κ hs hR p hz hz0)
  rcases gwE_cases hL hs p with h | h | h
  · rw [h]; simpa using hU
  · exact gw_term_bound hL κ hs hR p hz hz0 (Or.inr (by rw [h]; simp)) (by linarith) (by linarith)
  · exact gw_term_bound hL κ hs hR p hz hz0 (Or.inl (by rw [abs_of_nonneg (by linarith)]; nlinarith)) (by linarith) (by linarith)

theorem gw_b2 {R : ℝ} (hR : 1 ≤ R) (p : ℕ × ℕ) {z : ℂ} (hz : ‖z‖ ≤ R) (hz0 : z ≠ 0) :
    ‖gwC L κ s p.1 p.2 * (((gwE L s p * (gwE L s p - 1) : ℝ) : ℂ) * z ^ ((gwE L s p - 2 : ℝ) : ℂ))‖ ≤ gwU L κ R p := by
  have hU : 0 ≤ gwU L κ R p := (norm_nonneg _).trans (gw_b0 hL κ hs hR p hz hz0)
  rcases gwE_cases hL hs p with h | h | h
  · rw [h]; simpa using hU
  · rw [h]; simpa using hU
  · exact gw_term_bound hL κ hs hR p hz hz0 (Or.inl (by rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]; nlinarith)) (by linarith) (by linarith)

theorem summable_gw {z : ℂ} (hz0 : z ≠ 0) : Summable fun p : ℕ × ℕ => gwC L κ s p.1 p.2 * z ^ (gwE L s p : ℂ) :=
  Summable.of_norm_bounded (summable_gwU hL κ (le_max_left 1 ‖z‖)) fun p => gw_b0 hL κ hs (le_max_left _ _) p (le_max_right _ _) hz0

/-- Termwise differentiation. -/
theorem hasDerivAt_gw_aux {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (gw L κ s) (gwD L κ s z) z ∧
      HasDerivAt (gwD L κ s) (∑' p : ℕ × ℕ, gwC L κ s p.1 p.2 * (((gwE L s p * (gwE L s p - 1) : ℝ) : ℂ) * z ^ ((gwE L s p - 2 : ℝ) : ℂ))) z := by
  obtain ⟨R, hR⟩ : ∃ R, R = ‖z‖ + 2 := ⟨_, rfl⟩
  have hR1 : 1 < R := by have := norm_nonneg z; linarith
  have hUo : IsOpen (slitPlane ∩ Metric.ball 0 R) := isOpen_slitPlane.inter Metric.isOpen_ball
  have h1m : (1 : ℂ) ∈ slitPlane ∩ Metric.ball 0 R := ⟨one_mem_slitPlane, by simpa using hR1⟩
  have hUc : IsPreconnected (slitPlane ∩ Metric.ball 0 R) :=
    ((starConvex_one_slitPlane.inter ((convex_ball (0 : ℂ) R).starConvex h1m.2)).isPathConnected h1m).isConnected.isPreconnected
  have hzm : z ∈ slitPlane ∩ Metric.ball 0 R := ⟨hz, by rw [Metric.mem_ball, dist_zero_right]; linarith⟩
  have hbd {y : ℂ} (hy : y ∈ slitPlane ∩ Metric.ball 0 R) : ‖y‖ ≤ R ∧ y ≠ 0 :=
    ⟨by have := hy.2; rw [Metric.mem_ball, dist_zero_right] at this; exact this.le, slitPlane_ne_zero hy.1⟩
  have hp (r : ℝ) {y : ℂ} (hy : y ∈ slitPlane ∩ Metric.ball 0 R) : HasDerivAt (fun y : ℂ => y ^ (r : ℂ)) (r * y ^ ((r - 1 : ℝ) : ℂ)) y := by
    have h := (hasDerivAt_id y).cpow_const (c := (r : ℂ)) hy.1
    simpa using h
  have hS := summable_gwU hL κ hR1.le
  constructor
  · exact hasDerivAt_tsum_of_isPreconnected hS hUo hUc (fun p y hy => (hp _ hy).const_mul _)
      (fun p y hy => gw_b1 hL κ hs hR1.le p (hbd hy).1 (hbd hy).2) hzm (summable_gw hL κ hs (hbd hzm).2) hzm
  · refine hasDerivAt_tsum_of_isPreconnected hS hUo hUc (fun p y hy => ?_)
      (fun p y hy => gw_b2 hL κ hs hR1.le p (hbd hy).1 (hbd hy).2) hzm
      (Summable.of_norm_bounded hS fun p => gw_b1 hL κ hs hR1.le p (hbd hzm).1 (hbd hzm).2) hzm
    refine (((hp _ hy).const_mul _).const_mul _).congr_deriv ?_
    rw [show gwE L s p - 1 - 1 = gwE L s p - 2 by ring]
    push_cast; ring

/-- The recursion, multiplied out. -/
theorem gwC_rec (p : ℕ × ℕ) :
    gwC L κ s p.1 p.2 * ((gwE L s p * (gwE L s p - 1) : ℝ) : ℂ) =
      -κ * (if p.1 = 0 then 0 else gwC L κ s (p.1 - 1) p.2) + (if p.2 = 0 then 0 else gwC L κ s p.1 (p.2 - 1)) / (L : ℂ) ^ 2 := by
  have hne {p : ℕ × ℕ} (h : p.1 + p.2 ≠ 0) : ((gwE L s p : ℂ) * (gwE L s p - 1)) ≠ 0 := by
    obtain ⟨-, h2⟩ := gwE_mul_ge hL s h
    have : gwE L s p * (gwE L s p - 1) ≠ 0 := (mul_pos (by linarith) (by linarith)).ne'
    exact_mod_cast this
  obtain ⟨j, k⟩ := p
  match j, k with
  | 0, 0 => interval_cases s <;> simp [gwE]
  | j + 1, 0 =>
    have := hne (p := (j + 1, 0)) (by simp)
    dsimp only; push_cast
    rw [gwC, div_mul_cancel₀ _ this]; simp
  | 0, k + 1 =>
    have := hne (p := (0, k + 1)) (by simp)
    dsimp only; push_cast
    rw [gwC, div_mul_cancel₀ _ this]; simp
  | j + 1, k + 1 =>
    have := hne (p := (j + 1, k + 1)) (by simp)
    dsimp only; push_cast
    rw [gwC, div_mul_cancel₀ _ this]

/-- **The double series solve 12.15.1.** -/
theorem isGW_gw : IsGW slitPlane L κ (gw L κ s) (gwD L κ s) := fun z hz => by
  obtain ⟨h1, h2⟩ := hasDerivAt_gw_aux hL κ hs hz
  refine ⟨h1, h2.congr_deriv ?_⟩
  have hz0 := slitPlane_ne_zero hz
  have hw := (summable_gw hL κ hs hz0).hasSum
  -- the two shifted series
  have hA : HasSum (fun p : ℕ × ℕ => (if p.1 = 0 then 0 else gwC L κ s (p.1 - 1) p.2) * z ^ ((gwE L s p - 2 : ℝ) : ℂ)) (gw L κ s z) := by
    have hinj : Function.Injective fun p : ℕ × ℕ => (p.1 + 1, p.2) := fun p q h => by
      simp only [Prod.mk.injEq, add_left_inj] at h; exact Prod.ext h.1 h.2
    refine (hinj.hasSum_iff fun p hp => ?_).1 (hw.congr_fun fun p => ?_)
    · have : p.1 = 0 := by
        by_contra h
        exact hp ⟨(p.1 - 1, p.2), by ext <;> simp; omega⟩
      simp [this]
    · simp only [Function.comp_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      congr 3
      unfold gwE; push_cast; ring
  have hB : HasSum (fun p : ℕ × ℕ => (if p.2 = 0 then 0 else gwC L κ s p.1 (p.2 - 1)) * z ^ ((gwE L s p - 2 : ℝ) : ℂ)) (gw L κ s z * z ^ (L : ℂ)) := by
    have hinj : Function.Injective fun p : ℕ × ℕ => (p.1, p.2 + 1) := fun p q h => by
      simp only [Prod.mk.injEq, add_left_inj] at h; exact Prod.ext h.1 h.2
    refine (hinj.hasSum_iff fun p hp => ?_).1 ((hw.mul_right (z ^ (L : ℂ))).congr_fun fun p => ?_)
    · have : p.2 = 0 := by
        by_contra h
        exact hp ⟨(p.1, p.2 - 1), by ext <;> simp; omega⟩
      simp [this]
    · simp only [Function.comp_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [mul_assoc, ← cpow_add _ _ hz0]
      congr 2
      unfold gwE; push_cast; ring
  refine (((hA.mul_left (-κ)).add (hB.div_const ((L : ℂ) ^ 2))).congr_fun fun p => ?_).tsum_eq.trans (by ring)
  rw [← mul_assoc, gwC_rec hL κ hs p]; ring

end

/-! ### Behaviour at `0`, Wronskian, general solution -/

/-- `w₀ → 1`, `w₀′ → 0`, `w₁ → 0`, `w₁′ → 1` as `z → 0` in the cut plane. -/
theorem gw_tendsto_zero {L : ℝ} (hL : 0 < L) (κ : ℂ) {s : ℕ} (hs : s ≤ 1) :
    Tendsto (gw L κ s) (𝓝[slitPlane] 0) (𝓝 (if s = 0 then 1 else 0)) ∧
      Tendsto (gwD L κ s) (𝓝[slitPlane] 0) (𝓝 (if s = 0 then 0 else 1)) := by
  have hpow {r : ℝ} (hr : 0 < r) : Tendsto (fun z : ℂ => z ^ (r : ℂ)) (𝓝[slitPlane] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h : Tendsto (fun z : ℂ => ‖z‖ ^ r) (𝓝 0) (𝓝 0) := by
      have := (continuous_norm (E := ℂ)).tendsto 0
      rw [norm_zero] at this
      simpa [Real.zero_rpow hr.ne'] using this.rpow_const (Or.inr hr.le)
    exact (h.mono_left nhdsWithin_le_nhds).congr fun z => (norm_cpow_real z r).symm
  have hmem : ∀ᶠ z : ℂ in 𝓝[slitPlane] 0, ‖z‖ ≤ 1 ∧ z ≠ 0 := by
    have h1 : ∀ᶠ z : ℂ in 𝓝[slitPlane] 0, z ∈ Metric.ball (0 : ℂ) 1 := nhdsWithin_le_nhds (Metric.ball_mem_nhds _ one_pos)
    filter_upwards [h1, self_mem_nhdsWithin] with z hz hz'
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact ⟨hz.le, slitPlane_ne_zero hz'⟩
  have hE0 : gwE L s (0, 0) = s := by simp [gwE]
  have hE2 {p : ℕ × ℕ} (hp : p ≠ (0, 0)) : 2 ≤ gwE L s p := by
    refine (gwE_mul_ge hL s fun h => hp ?_).2
    exact Prod.ext (by simpa using (by omega : p.1 = 0)) (by simpa using (by omega : p.2 = 0))
  constructor
  · have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[slitPlane] (0 : ℂ))
      (f := fun z p => gwC L κ s p.1 p.2 * z ^ (gwE L s p : ℂ)) (g := fun p => if p = (0, 0) then (if s = 0 then (1 : ℂ) else 0) else 0)
      (summable_gwU hL κ le_rfl) (fun p => ?_) (hmem.mono fun z hz p => gw_b0 hL κ hs le_rfl p hz.1 hz.2)
    · rwa [tsum_ite_eq] at h
    · by_cases hp : p = (0, 0)
      · rw [hp, ite_eq_left rfl, hE0]
        interval_cases s
        · simpa [gwC] using tendsto_const_nhds
        · have := (hpow one_pos).const_mul (gwC L κ 1 0 0)
          simpa using this
      · rw [ite_eq_right hp]
        have := (hpow (lt_of_lt_of_le two_pos (hE2 hp))).const_mul (gwC L κ s p.1 p.2)
        rwa [mul_zero] at this
  · have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[slitPlane] (0 : ℂ))
      (f := fun z p => gwC L κ s p.1 p.2 * (gwE L s p * z ^ ((gwE L s p - 1 : ℝ) : ℂ)))
      (g := fun p => if p = (0, 0) then (if s = 0 then (0 : ℂ) else 1) else 0)
      (summable_gwU hL κ le_rfl) (fun p => ?_) (hmem.mono fun z hz p => gw_b1 hL κ hs le_rfl p hz.1 hz.2)
    · rwa [tsum_ite_eq] at h
    · by_cases hp : p = (0, 0)
      · rw [hp, ite_eq_left rfl, hE0]
        interval_cases s <;> simpa [gwC] using tendsto_const_nhds
      · rw [ite_eq_right hp]
        have h2 := hE2 hp
        have := ((hpow (show 0 < gwE L s p - 1 by linarith)).const_mul (gwE L s p : ℂ)).const_mul (gwC L κ s p.1 p.2)
        rwa [mul_zero, mul_zero] at this

instance nhdsWithin_slitPlane_neBot : (𝓝[slitPlane] (0 : ℂ)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ⟨((ε / 2 : ℝ) : ℂ), ?_, ?_⟩)
  · exact ofReal_mem_slitPlane (by linarith)
  · rw [dist_zero_left, norm_real, Real.norm_of_nonneg (by linarith)]; linarith

theorem IsGW.comb {D : Set ℂ} {L : ℝ} {κ : ℂ} {u u₁ v v₁ : ℂ → ℂ} (hu : IsGW D L κ u u₁) (hv : IsGW D L κ v v₁) (A B : ℂ) :
    IsGW D L κ (fun z => A * u z + B * v z) (fun z => A * u₁ z + B * v₁ z) := fun z hz =>
  ⟨((hu z hz).1.const_mul A).add ((hv z hz).1.const_mul B), (((hu z hz).2.const_mul A).add ((hv z hz).2.const_mul B)).congr_deriv (by ring)⟩

theorem IsGW.mono {D D' : Set ℂ} {L : ℝ} {κ : ℂ} {u u₁ : ℂ → ℂ} (hu : IsGW D L κ u u₁) (h : D' ⊆ D) : IsGW D' L κ u u₁ := fun z hz => hu z (h hz)

/-- The Wronskian of two solutions is constant on a connected open set. -/
theorem IsGW.wronskian_const {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D) {L : ℝ} {κ : ℂ} {u u₁ v v₁ : ℂ → ℂ} (hu : IsGW D L κ u u₁)
    (hv : IsGW D L κ v v₁) {z z' : ℂ} (hz : z ∈ D) (hz' : z' ∈ D) : u z * v₁ z - u₁ z * v z = u z' * v₁ z' - u₁ z' * v z' := by
  have hd : ∀ z ∈ D, HasDerivAt (fun z => u z * v₁ z - u₁ z * v z) 0 z := fun z hz =>
    (((hu z hz).1.mul (hv z hz).2).sub ((hu z hz).2.mul (hv z hz).1)).congr_deriv (by ring)
  exact hD.is_const_of_deriv_eq_zero hc (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hd z hz).deriv) hz hz'

theorem gw_wronskian {L : ℝ} (hL : 0 < L) (κ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) : gw L κ 0 z * gwD L κ 1 z - gwD L κ 0 z * gw L κ 1 z = 1 := by
  obtain ⟨a, b⟩ := gw_tendsto_zero hL κ (s := 0) (by norm_num)
  obtain ⟨c, d⟩ := gw_tendsto_zero hL κ (s := 1) le_rfl
  have h := (a.mul d).sub (b.mul c)
  simp only [↓reduceIte, one_ne_zero, mul_one, mul_zero, sub_zero] at h
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h
  filter_upwards [self_mem_nhdsWithin] with z' hz'
  exact (isGW_gw hL κ (by norm_num)).wronskian_const isOpen_slitPlane isPreconnected_slitPlane (isGW_gw hL κ le_rfl) hz hz'

/-- Every solution on a connected open subset of the cut plane is `Aw₀ + Bw₁`. -/
theorem IsGW.eq_comb {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D) (hDs : D ⊆ slitPlane) {L : ℝ} (hL : 0 < L) {κ : ℂ} {w w₁ : ℂ → ℂ} (hw : IsGW D L κ w w₁) :
    ∃ A B : ℂ, ∀ z ∈ D, w z = A * gw L κ 0 z + B * gw L κ 1 z ∧ w₁ z = A * gwD L κ 0 z + B * gwD L κ 1 z := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, 0, fun z hz => absurd hz (notMem_empty z)⟩
  refine ⟨w z₀ * gwD L κ 1 z₀ - w₁ z₀ * gw L κ 1 z₀, -(w z₀ * gwD L κ 0 z₀ - w₁ z₀ * gw L κ 0 z₀), fun z hz => ?_⟩
  have h1 := hw.wronskian_const hD hc ((isGW_gw hL κ le_rfl).mono hDs) hz₀ hz
  have h2 := hw.wronskian_const hD hc ((isGW_gw hL κ (s := 0) (by norm_num)).mono hDs) hz₀ hz
  have h3 := gw_wronskian hL κ (hDs hz)
  rw [h1, h2]
  exact ⟨by linear_combination -w z * h3, by linear_combination -w₁ z * h3⟩

/-- A solution with the limits of `w_s` at `0` is `w_s`. -/
theorem IsGW.eq_gw {L : ℝ} (hL : 0 < L) {κ : ℂ} {w w₁ : ℂ → ℂ} (hw : IsGW slitPlane L κ w w₁) {a b : ℂ} (h0 : Tendsto w (𝓝[slitPlane] 0) (𝓝 a))
    (h1 : Tendsto w₁ (𝓝[slitPlane] 0) (𝓝 b)) {z : ℂ} (hz : z ∈ slitPlane) : w z = a * gw L κ 0 z + b * gw L κ 1 z := by
  obtain ⟨A, B, h⟩ := hw.eq_comb isOpen_slitPlane isPreconnected_slitPlane Subset.rfl hL
  obtain ⟨a0, b0⟩ := gw_tendsto_zero hL κ (s := 0) (by norm_num)
  obtain ⟨c0, d0⟩ := gw_tendsto_zero hL κ (s := 1) le_rfl
  have e1 := (a0.const_mul A).add (c0.const_mul B)
  have e2 := (b0.const_mul A).add (d0.const_mul B)
  simp only [↓reduceIte, one_ne_zero, mul_one, mul_zero, add_zero, zero_add] at e1 e2
  have hA : a = A := tendsto_nhds_unique h0 (e1.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz using (h z hz).1.symm))
  have hB : b = B := tendsto_nhds_unique h1 (e2.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz using (h z hz).2.symm))
  rw [hA, hB]; exact (h z hz).1

/-! ### The statements -/

/-- **DLMF 12.15.1**, `w″ + (ν + 1/λ − z^λ/λ²)w = 0`: `AW₀ + BW₁`, with the double series `W_s = gw λ (ν + 1/λ) s`, solves it in the plane cut along `(−∞, 0]`; the Wronskian is `1`. -/
theorem dlmf_12_15_1_series {L : ℝ} (hL : 0 < L) (ν A B : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (deriv fun z => A * gw L (ν + 1 / L) 0 z + B * gw L (ν + 1 / L) 1 z) z +
        (ν + 1 / L - z ^ (L : ℂ) / (L : ℂ) ^ 2) * (A * gw L (ν + 1 / L) 0 z + B * gw L (ν + 1 / L) 1 z) = 0 ∧
      gw L (ν + 1 / L) 0 z * deriv (gw L (ν + 1 / L) 1) z - deriv (gw L (ν + 1 / L) 0) z * gw L (ν + 1 / L) 1 z = 1 := by
  have h0 := isGW_gw hL (ν + 1 / L) (s := 0) (by norm_num)
  have h1 := isGW_gw hL (ν + 1 / L) (s := 1) le_rfl
  have h := h0.comb h1 A B
  have e : deriv (fun z => A * gw L (ν + 1 / L) 0 z + B * gw L (ν + 1 / L) 1 z) =ᶠ[𝓝 z] fun z => A * gwD L (ν + 1 / L) 0 z + B * gwD L (ν + 1 / L) 1 z := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with y hy using (h y hy).1.deriv
  refine ⟨?_, ?_⟩
  · rw [e.deriv_eq, (h z hz).2.deriv]; ring
  · rw [(h0 z hz).1.deriv, (h1 z hz).1.deriv]; exact gw_wronskian hL _ hz

/-- **DLMF 12.15.1**, the general solution: a holomorphic solution on a connected open subset of the cut plane is `AW₀ + BW₁`. -/
theorem dlmf_12_15_1_general {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D) (hDs : D ⊆ slitPlane) {L : ℝ} (hL : 0 < L) (ν : ℂ) {w : ℂ → ℂ}
    (hw : DifferentiableOn ℂ w D) (hode : ∀ z ∈ D, deriv (deriv w) z + (ν + 1 / L - z ^ (L : ℂ) / (L : ℂ) ^ 2) * w z = 0) :
    ∃ A B : ℂ, ∀ z ∈ D, w z = A * gw L (ν + 1 / L) 0 z + B * gw L (ν + 1 / L) 1 z := by
  have h : IsGW D L (ν + 1 / L) w (deriv w) := fun z hz => by
    refine ⟨((hw z hz).differentiableAt (hD.mem_nhds hz)).hasDerivAt, ?_⟩
    have := (((hw.deriv hD) z hz).differentiableAt (hD.mem_nhds hz)).hasDerivAt
    exact this.congr_deriv (by linear_combination hode z hz)
  obtain ⟨A, B, hAB⟩ := h.eq_comb hD hc hDs hL
  exact ⟨A, B, fun z hz => (hAB z hz).1⟩

/-- **§12.15**: for `λ = 2`, 12.15.1 is 12.2.4, and the two series are the even and the odd solution (`a = −ν − ½`). -/
theorem dlmf_12_15_1_two (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    (ν + 1 / (2 : ℝ) - z ^ ((2 : ℝ) : ℂ) / ((2 : ℝ) : ℂ) ^ 2 = ν + 1 / 2 - 1 / 4 * z ^ 2) ∧
      gw 2 (ν + 1 / (2 : ℝ)) 0 z = pcu1 (-(1 / 2) - ν) z ∧ gw 2 (ν + 1 / (2 : ℝ)) 1 z = pcu2 (-(1 / 2) - ν) z := by
  have hsq (z : ℂ) : z ^ ((2 : ℝ) : ℂ) = z ^ 2 := by
    rw [show ((2 : ℝ) : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]
  have key {w w₁ : ℂ → ℂ} (h : IsPCFOn univ (-(1 / 2) - ν) w w₁) : IsGW slitPlane 2 (ν + 1 / (2 : ℝ)) w w₁ := fun z _ => by
    refine ⟨(h z (mem_univ z)).1, (h z (mem_univ z)).2.congr_deriv ?_⟩
    rw [hsq]; push_cast; ring
  have lim {w w₁ : ℂ → ℂ} (h : IsPCFOn univ (-(1 / 2) - ν) w w₁) : Tendsto w (𝓝[slitPlane] 0) (𝓝 (w 0)) ∧ Tendsto w₁ (𝓝[slitPlane] 0) (𝓝 (w₁ 0)) :=
    ⟨(h 0 (mem_univ 0)).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, (h 0 (mem_univ 0)).2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
  obtain ⟨⟨v1, v2⟩, v3, v4⟩ := pcu_zero (-(1 / 2) - ν)
  have h1 := isPCFOn_pcu1 (-(1 / 2) - ν)
  have h2 := isPCFOn_pcu2 (-(1 / 2) - ν)
  have e1 := (key h1).eq_gw two_pos (lim h1).1 (lim h1).2 hz
  have e2 := (key h2).eq_gw two_pos (lim h2).1 (lim h2).2 hz
  rw [v1, v2, one_mul, zero_mul, add_zero] at e1
  rw [v3, v4, one_mul, zero_mul, zero_add] at e2
  exact ⟨by rw [hsq]; push_cast; ring, e1.symm, e2.symm⟩

/-- **§12.15**: for `λ = 1` the solutions of 12.15.1 are the Airy functions of `z − ν − 1`. -/
theorem dlmf_12_15_1_one (ν : ℂ) :
    IsGW slitPlane 1 (ν + 1 / (1 : ℝ)) (fun z => airyAi (z - ν - 1)) (fun z => airyAiD (z - ν - 1)) ∧
      IsGW slitPlane 1 (ν + 1 / (1 : ℝ)) (fun z => airyBi (z - ν - 1)) fun z => airyBiD (z - ν - 1) := by
  have hs (z : ℂ) : HasDerivAt (fun z : ℂ => z - ν - 1) 1 z := ((hasDerivAt_id z).sub_const ν).sub_const 1
  constructor <;> intro z _ <;> constructor
  · exact ((hasDerivAt_airyAi _).comp z (hs z)).congr_deriv (mul_one _)
  · refine ((hasDerivAt_airyAiD _).comp z (hs z)).congr_deriv ?_
    rw [ofReal_one, cpow_one]; ring
  · exact ((hasDerivAt_airyBi _).comp z (hs z)).congr_deriv (mul_one _)
  · refine ((hasDerivAt_airyBiD _).comp z (hs z)).congr_deriv ?_
    rw [ofReal_one, cpow_one]; ring

/-- **§12.15**: for `ν = −1/λ`, 12.15.1 is 10.13.3 with `p = λ + 2`, and `z^{½}𝒞_{1/p}(2iz^{p/2}/(λp))` solves it. -/
theorem dlmf_12_15_1_bessel {L : ℝ} (hL : 0 < L) (A B : ℂ) {z : ℂ} (hz : z ∈ slitPlane)
    (hw : 2 * (I / L) * z ^ (((L : ℂ) + 2) / 2) / ((L : ℂ) + 2) ∈ slitPlane) :
    deriv (deriv fun z : ℂ => z ^ (1 / 2 : ℂ) * cylinderC A B (1 / ((L : ℂ) + 2)) (2 * (I / L) * z ^ (((L : ℂ) + 2) / 2) / ((L : ℂ) + 2))) z +
      (-(1 / L) + 1 / L - z ^ (L : ℂ) / (L : ℂ) ^ 2) *
        (z ^ (1 / 2 : ℂ) * cylinderC A B (1 / ((L : ℂ) + 2)) (2 * (I / L) * z ^ (((L : ℂ) + 2) / 2) / ((L : ℂ) + 2))) = 0 := by
  have hp : ((L : ℂ) + 2) ≠ 0 := by
    have : L + 2 ≠ 0 := by linarith
    exact_mod_cast this
  have h := dlmf_10_13_3 A B (I / L) ((L : ℂ) + 2) hp hz hw
  rw [add_sub_cancel_right, div_pow, I_sq] at h
  rw [← h]; ring

end Azurite.DLMF
