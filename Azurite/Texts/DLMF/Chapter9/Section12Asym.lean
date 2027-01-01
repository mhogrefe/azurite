/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section12Series
public import Azurite.Texts.DLMF.Chapter5.Section11BoydRotate
public import Azurite.Texts.DLMF.Chapter1.Section14TableLaplace
public import Azurite.Texts.DLMF.Chapter9.Section7Rot

@[expose] public section

/-!
# DLMF §9.12(viii): asymptotic expansions of the Scorer functions

Watson's lemma on a rotated ray. With `z = −re^{iφ}`, `|φ| ≤ 2π/3 − δ`, rotate `t = se^{iθ}`,
`θ = −φ/4` (`|3θ| < π/2`, so `e^{−t³/3}` still decays): with `w = −ze^{iθ} = re^{3iφ/4}`,
`ℜw ≥ r sin(3δ/4)`,

  `∫_0^∞ t^m e^{−t³/3+zt} dt = e^{i(m+1)θ} ∫_0^∞ s^m e^{−ws} e^{−x(s)} ds`, `x(s) = s³e^{3iθ}/3`,

with `ℜx ≥ 0`. Expanding `e^{−x}` with the remainder bound `|e^{−x} − ∑_{k<n}(−x)^k/k!| ≤ |x|ⁿ/n!`
(`norm_expNegRem_le`, `ℜx ≥ 0`) and `∫_0^∞ s^j e^{−ws} ds = j!/w^{j+1}` gives an explicit bound
(`scorerMoment_asym`):

  `|∫_0^∞ t^m e^{−t³/3+zt} dt − ∑_{k<n} (−1)^k (3k+m)!/(3^k k! (−z)^{3k+m+1})|
    ≤ (3n+m)!/(3^n n! (r sin(3δ/4))^{3n+m+1})`.

`m = 0, 1` give 9.12.27, 9.12.28; 9.12.25, 9.12.26 follow by 9.12.12.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat Interval

namespace Azurite.DLMF

/-! ### Taylor remainder of `e^{−x}` on `ℜx ≥ 0` -/

/-- `e^{−x} − ∑_{k<n} (−x)^k/k!`. -/
noncomputable def expNegRem (n : ℕ) (x : ℂ) : ℂ :=
  cexp (-x) - ∑ k ∈ Finset.range n, (-x) ^ k / (k ! : ℂ)

theorem expNegRem_succ (n : ℕ) (x : ℂ) :
    expNegRem (n + 1) x = expNegRem n x - (-x) ^ n / (n ! : ℂ) := by
  simp only [expNegRem, Finset.sum_range_succ]; ring

theorem expNegRem_succ_zero (n : ℕ) : expNegRem (n + 1) 0 = 0 := by
  induction n with
  | zero => simp [expNegRem]
  | succ n ih => rw [expNegRem_succ, ih]; simp

theorem continuous_expNegRem (n : ℕ) : Continuous (expNegRem n) := by
  unfold expNegRem
  fun_prop

theorem hasDerivAt_expNegRem (n : ℕ) (y : ℂ) :
    HasDerivAt (expNegRem (n + 1)) (-expNegRem n y) y := by
  induction n with
  | zero =>
    have hf : expNegRem 1 = fun x => cexp (-x) - 1 := by funext x; simp [expNegRem]
    rw [hf]
    have h := ((hasDerivAt_id y).neg.cexp).sub_const (1 : ℂ)
    refine h.congr_deriv ?_
    simp [expNegRem]
  | succ n ih =>
    have hf : expNegRem (n + 2) = fun x => expNegRem (n + 1) x - (-x) ^ (n + 1) / ((n + 1)! : ℂ) :=
      funext (expNegRem_succ (n + 1))
    rw [hf]
    have hp : HasDerivAt (fun x : ℂ => (-x) ^ (n + 1) / ((n + 1)! : ℂ)) (-((-y) ^ n / (n ! : ℂ))) y := by
      have := (((hasDerivAt_id y).neg).pow (n + 1)).div_const ((n + 1)! : ℂ)
      refine this.congr_deriv ?_
      simp only [Nat.add_sub_cancel, Pi.neg_apply, id]
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    refine (ih.sub hp).congr_deriv ?_
    rw [expNegRem_succ]; ring

/-- `|e^{−x} − ∑_{k<n} (−x)^k/k!| ≤ |x|ⁿ/n!` for `ℜx ≥ 0`. -/
theorem norm_expNegRem_le (n : ℕ) {x : ℂ} (hx : 0 ≤ x.re) :
    ‖expNegRem n x‖ ≤ ‖x‖ ^ n / n ! := by
  induction n generalizing x with
  | zero =>
    simp only [expNegRem, Finset.range_zero, Finset.sum_empty, sub_zero, Complex.norm_exp,
      neg_re, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact Real.exp_le_one_iff.2 (by linarith)
  | succ n ih =>
    have hg : ∀ s ∈ [[(0 : ℝ), 1]], HasDerivAt (fun s : ℝ => expNegRem (n + 1) (s * x))
        (-expNegRem n (s * x) * x) s := by
      intro s _
      have h1 := (hasDerivAt_expNegRem n ((s : ℂ) * x)).comp (s : ℂ)
        ((hasDerivAt_id (s : ℂ)).mul_const x)
      simpa using h1.comp_ofReal
    have hc : Continuous fun s : ℝ => -expNegRem n (s * x) * x :=
      ((continuous_expNegRem n).comp (by fun_prop)).neg.mul continuous_const
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hg (hc.intervalIntegrable 0 1)
    simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, expNegRem_succ_zero, sub_zero] at hint
    rw [← hint]
    have hb : ∀ᵐ s ∂volume, s ∈ Ioc (0 : ℝ) 1 →
        ‖-expNegRem n (s * x) * x‖ ≤ ‖x‖ ^ (n + 1) / n ! * s ^ n := by
      refine Eventually.of_forall fun s hs => ?_
      have hre : 0 ≤ ((s : ℂ) * x).re := by
        rw [re_ofReal_mul]; exact mul_nonneg hs.1.le hx
      have h := ih hre
      rw [norm_mul, norm_neg]
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hs.1] at h
      calc ‖expNegRem n (s * x)‖ * ‖x‖ ≤ (s * ‖x‖) ^ n / n ! * ‖x‖ :=
            mul_le_mul_of_nonneg_right h (norm_nonneg _)
        _ = ‖x‖ ^ (n + 1) / n ! * s ^ n := by ring
    refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one hb
      ((by fun_prop : Continuous fun s : ℝ => ‖x‖ ^ (n + 1) / n ! * s ^ n).intervalIntegrable 0 1)
      ).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-! ### Rotation of the integration ray -/

theorem cos_le_cos_of_abs_le {α β : ℝ} (h : |α| ≤ β) (hβ : β ≤ π) : Real.cos β ≤ Real.cos α := by
  rw [← Real.cos_abs α]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hβ h

/-- The bound `−σρ³/3 + Bρ ≤ B(1 + 3B/σ)` for `ρ ≥ 0`. -/
theorem neg_cube_add_le {σ B ρ : ℝ} (hσ : 0 < σ) (hB : 0 ≤ B) (hρ : 0 ≤ ρ) :
    -(σ * ρ ^ 3) / 3 + B * ρ ≤ B * (1 + 3 * B / σ) := by
  set M := 1 + 3 * B / σ with hM
  have hM1 : 1 ≤ M := by rw [hM]; linarith [show 0 ≤ 3 * B / σ by positivity]
  rcases le_or_gt ρ M with h | h
  · have : 0 ≤ σ * ρ ^ 3 := by positivity
    nlinarith
  · have hσM : 3 * B ≤ σ * M := by
      rw [hM, mul_add, mul_one, mul_div_cancel₀ _ hσ.ne']; linarith [mul_nonneg hσ.le zero_le_one]
    have hρ2 : M ≤ ρ ^ 2 := by nlinarith
    have : 3 * B * ρ ≤ σ * ρ ^ 3 := by
      calc 3 * B * ρ ≤ σ * M * ρ := by nlinarith
        _ ≤ σ * ρ ^ 2 * ρ := by
          have : σ * M ≤ σ * ρ ^ 2 := mul_le_mul_of_nonneg_left hρ2 hσ.le
          exact mul_le_mul_of_nonneg_right this hρ
        _ = σ * ρ ^ 3 := by ring
    have : 0 ≤ B * M := by positivity
    linarith

/-- `∫_0^∞ t^m e^{−t³/3+zt} dt = e^{i(m+1)θ} ∫_0^∞ s^m e^{−ws} e^{−s³e^{3iθ}/3} ds`, `w = −ze^{iθ}`,
when `cos 3ψ ≥ σ > 0` between `0` and `θ`. -/
theorem scorer_rotate (m : ℕ) (z : ℂ) {θ σ : ℝ} (hσ : 0 < σ)
    (hcos : ∀ ψ ∈ [[(0 : ℝ), θ]], σ ≤ Real.cos (3 * ψ)) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ m * cexp (-(t : ℂ) ^ 3 / 3 + z * t) =
      cexp (θ * I) ^ (m + 1) * ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ m *
        cexp (-((-z * cexp (θ * I)) * s)) * cexp (-((s : ℂ) ^ 3 * cexp (θ * I) ^ 3 / 3)) := by
  set F : ℂ → ℂ := fun t => t ^ m * cexp (-t ^ 3 / 3 + z * t) with hF
  set B := ‖z‖ + 1 with hBdef
  have hB : 0 ≤ B := by positivity
  have hb : ∀ r ψ : ℝ, 0 < r → ψ ∈ [[(0 : ℝ), θ]] →
      ‖F (r * cexp (ψ * I))‖ ≤ Real.exp (B * (1 + 3 * B / σ)) *
        ((1 + r ^ m) * Real.exp (-(1 * r))) := by
    intro r ψ hr hψ
    have hu : ‖cexp (ψ * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I ψ
    have hcube : ((r : ℂ) * cexp (ψ * I)) ^ 3 = ((r ^ 3 : ℝ) : ℂ) * cexp (((3 * ψ : ℝ)) * I) := by
      rw [mul_pow, ← Complex.exp_natCast_mul]; push_cast; ring_nf
    have hre : (-((r : ℂ) * cexp (ψ * I)) ^ 3 / 3 + z * (r * cexp (ψ * I))).re ≤
        -(σ * r ^ 3) / 3 + B * r - r := by
      have h1 : (-((r : ℂ) * cexp (ψ * I)) ^ 3 / 3).re = -(r ^ 3 * Real.cos (3 * ψ)) / 3 := by
        rw [neg_div, neg_re, hcube, div_ofNat_re, re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
        ring
      have h2 : (z * (r * cexp (ψ * I))).re ≤ ‖z‖ * r := by
        refine (re_le_norm _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, hu, norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_one]
      rw [add_re, h1]
      have := hcos ψ hψ
      have : σ * r ^ 3 ≤ r ^ 3 * Real.cos (3 * ψ) := by nlinarith [pow_pos hr 3]
      rw [hBdef]; linarith
    rw [hF]
    simp only
    rw [norm_mul, norm_pow, norm_mul, hu, norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_one,
      Complex.norm_exp]
    calc r ^ m * Real.exp (-((r : ℂ) * cexp (ψ * I)) ^ 3 / 3 + z * (r * cexp (ψ * I))).re
        ≤ (1 + r ^ m) * Real.exp (B * (1 + 3 * B / σ) - r) := by
          refine mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
          have := neg_cube_add_le hσ hB hr.le
          linarith
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add, one_mul]; ring
  have hd : ∀ r ψ : ℝ, 0 < r → ψ ∈ [[(0 : ℝ), θ]] → DifferentiableAt ℂ F (r * cexp (ψ * I)) :=
    fun _ _ _ _ => by rw [hF]; fun_prop
  have h := integral_rotRay_eq hd one_pos hb
  simp only [rotRay, ofReal_zero, zero_mul, Complex.exp_zero, one_mul, mul_one] at h
  rw [show (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ m * cexp (-(t : ℂ) ^ 3 / 3 + z * t)) =
    ∫ t in Ioi (0 : ℝ), F t from rfl, h,
    integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  congr 1; funext s
  have he : cexp (-((-z * cexp (θ * I)) * s)) * cexp (-((s : ℂ) ^ 3 * cexp (θ * I) ^ 3 / 3)) =
      cexp (-((s : ℂ) * cexp (θ * I)) ^ 3 / 3 + z * (s * cexp (θ * I))) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hF, mul_assoc ((s : ℂ) ^ m), he]
  ring

/-! ### The explicit Watson bound -/

/-- `∫_0^∞ s^N e^{−as} ds = N!/a^{N+1}` (real form). -/
theorem integral_pow_mul_rexp_neg {a : ℝ} (ha : 0 < a) (N : ℕ) :
    IntegrableOn (fun s : ℝ => s ^ N * Real.exp (-(a * s))) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), s ^ N * Real.exp (-(a * s)) = N ! / a ^ (N + 1) := by
  have hc : 0 < (a : ℂ).re := by simpa using ha
  have e : ∀ s : ℝ, (s : ℂ) ^ N * cexp (-((a : ℂ) * s)) = ((s ^ N * Real.exp (-(a * s)) : ℝ) : ℂ) := by
    intro s; push_cast; rfl
  constructor
  · refine (integrableOn_Ioi_pow_mul_cexp_neg hc N).re.congr_fun (fun s _ => ?_) measurableSet_Ioi
    show Complex.re ((s : ℂ) ^ N * cexp (-((a : ℂ) * s))) = _
    rw [e s, ofReal_re]
  · have h := integral_Ioi_pow_mul_cexp_neg hc N
    simp only [e, integral_complex_ofReal] at h
    exact_mod_cast h

/-- **Watson's lemma for the Scorer moments**, with an explicit bound: for `z = −re^{iφ}`,
`|φ| ≤ 2π/3 − δ`,
`|∫_0^∞ t^m e^{−t³/3+zt} dt − ∑_{k<n} (−1)^k (3k+m)!/(3^k k! (−z)^{3k+m+1})|
  ≤ (3n+m)!/(3^n n! (r sin(3δ/4))^{3n+m+1})`. -/
theorem scorerMoment_asym (m n : ℕ) {δ ph r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hph : |ph| ≤ 2 * π / 3 - δ) {z : ℂ} (hz : z = -(r * cexp (ph * I))) :
    ‖(∫ t in Ioi (0 : ℝ), (t : ℂ) ^ m * cexp (-(t : ℂ) ^ 3 / 3 + z * t)) -
        ∑ k ∈ Finset.range n, (-1) ^ k * ((3 * k + m)! : ℂ) /
          (3 ^ k * (k ! : ℂ) * (-z) ^ (3 * k + m + 1))‖ ≤
      (3 * n + m)! / (3 ^ n * n ! * (r * Real.sin (3 * δ / 4)) ^ (3 * n + m + 1)) := by
  set σ := Real.sin (3 * δ / 4) with hσdef
  have hδ2 : 3 * δ / 4 ≤ π / 2 := by linarith [abs_nonneg ph]
  have hσ : 0 < σ := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcosσ : ∀ α : ℝ, |α| ≤ π / 2 - 3 * δ / 4 → σ ≤ Real.cos α := by
    intro α hα
    rw [hσdef, ← Real.cos_pi_div_two_sub]
    exact cos_le_cos_of_abs_le hα (by linarith [Real.pi_pos])
  set θ := -ph / 4 with hθ
  have hθabs : |θ| = |ph| / 4 := by rw [hθ, neg_div, abs_neg, abs_div]; norm_num
  have hcos : ∀ ψ ∈ [[(0 : ℝ), θ]], σ ≤ Real.cos (3 * ψ) := by
    intro ψ hψ
    have h := Set.abs_sub_left_of_mem_uIcc hψ
    rw [sub_zero, sub_zero] at h
    refine hcosσ _ ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hrot := scorer_rotate m z hσ hcos
  set u := cexp (θ * I) with hu
  have hun : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  set w := -z * u with hw
  have hwe : w = r * cexp (((3 * ph / 4 : ℝ)) * I) := by
    rw [hw, hz, hu, neg_neg, mul_assoc, ← Complex.exp_add, hθ]; push_cast; ring_nf
  have hwre : r * σ ≤ w.re := by
    rw [hwe, re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    refine mul_le_mul_of_nonneg_left (hcosσ _ ?_) hr.le
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hrσ : 0 < r * σ := mul_pos hr hσ
  have hwpos : 0 < w.re := hrσ.trans_le hwre
  have hz0 : -z ≠ 0 := by
    rw [hz, neg_neg]; exact mul_ne_zero (ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)
  have hw0 : w ≠ 0 := fun h => by rw [h] at hwpos; simp at hwpos
  have hu3 : 0 ≤ (u ^ 3).re := by
    rw [hu, ← Complex.exp_natCast_mul, show ((3 : ℕ) : ℂ) * (θ * I) = ((3 * θ : ℝ) : ℂ) * I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re]
    exact hσ.le.trans (hcos θ right_mem_uIcc)
  -- the pieces
  set H : ℝ → ℂ := fun s => (s : ℂ) ^ m * cexp (-(w * s)) * cexp (-((s : ℂ) ^ 3 * u ^ 3 / 3))
    with hH
  set G : ℕ → ℝ → ℂ := fun k s => (s : ℂ) ^ (3 * k + m) * cexp (-(w * s)) *
    ((-1) ^ k * u ^ (3 * k) / (3 ^ k * (k ! : ℂ))) with hG
  set Rr : ℝ → ℂ := fun s => (s : ℂ) ^ m * cexp (-(w * s)) *
    expNegRem n ((s : ℂ) ^ 3 * u ^ 3 / 3) with hRr
  have hGi : ∀ k, IntegrableOn (G k) (Ioi 0) := fun k =>
    (integrableOn_Ioi_pow_mul_cexp_neg hwpos (3 * k + m)).mul_const _
  have hGint : ∀ k, ∫ s in Ioi (0 : ℝ), G k s =
      (3 * k + m)! / w ^ (3 * k + m + 1) * ((-1) ^ k * u ^ (3 * k) / (3 ^ k * (k ! : ℂ))) := by
    intro k
    rw [integral_mul_const, integral_Ioi_pow_mul_cexp_neg hwpos]
  have hHi : IntegrableOn H (Ioi 0) := by
    refine (integrableOn_Ioi_pow_mul_cexp_neg hwpos m).norm.mono'
      (Continuous.aestronglyMeasurable (by rw [hH]; fun_prop)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s (hs : 0 < s) => ?_)
    rw [hH]; simp only
    rw [norm_mul (_ * _)]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [Complex.norm_exp, Real.exp_le_one_iff, neg_re, neg_nonpos, div_ofNat_re,
      show ((s : ℂ) ^ 3 * u ^ 3) = ((s ^ 3 : ℝ) : ℂ) * u ^ 3 by push_cast; ring, re_ofReal_mul]
    positivity
  have hpt : ∀ s : ℝ, H s - ∑ k ∈ Finset.range n, G k s = Rr s := by
    intro s
    simp only [hH, hG, hRr, expNegRem]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (-((s : ℂ) ^ 3 * u ^ 3 / 3)) ^ k = (-1) ^ k * (s : ℂ) ^ (3 * k) * u ^ (3 * k) / 3 ^ k by
      rw [neg_eq_neg_one_mul, mul_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul]; ring]
    ring
  have hsplit : ∫ s in Ioi (0 : ℝ), Rr s =
      (∫ s in Ioi (0 : ℝ), H s) - ∑ k ∈ Finset.range n, ∫ s in Ioi (0 : ℝ), G k s := by
    rw [← integral_finsetSum _ fun k _ => hGi k, ← integral_sub hHi
      (integrable_finsetSum _ fun k _ => hGi k)]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    rw [← hpt s]
  -- the main terms
  have hmain : ∀ k, u ^ (m + 1) * ∫ s in Ioi (0 : ℝ), G k s =
      (-1) ^ k * ((3 * k + m)! : ℂ) / (3 ^ k * (k ! : ℂ) * (-z) ^ (3 * k + m + 1)) := by
    intro k
    rw [hGint, hw, mul_pow]
    field_simp
    ring
  have hdiff : (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ m * cexp (-(t : ℂ) ^ 3 / 3 + z * t)) -
      ∑ k ∈ Finset.range n, (-1) ^ k * ((3 * k + m)! : ℂ) /
        (3 ^ k * (k ! : ℂ) * (-z) ^ (3 * k + m + 1)) = u ^ (m + 1) * ∫ s in Ioi (0 : ℝ), Rr s := by
    rw [hrot, hsplit, mul_sub, Finset.mul_sum]
    simp_rw [hmain]
  rw [hdiff, norm_mul, norm_pow, hun, one_pow, one_mul]
  -- the remainder bound
  obtain ⟨hbi, hbint⟩ := integral_pow_mul_rexp_neg hrσ (3 * n + m)
  have hb : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ‖Rr s‖ ≤
      s ^ (3 * n + m) * Real.exp (-(r * σ * s)) / (3 ^ n * n !) := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s (hs : 0 < s) => ?_)
    have hx : 0 ≤ ((s : ℂ) ^ 3 * u ^ 3 / 3).re := by
      rw [div_ofNat_re, show ((s : ℂ) ^ 3 * u ^ 3) = ((s ^ 3 : ℝ) : ℂ) * u ^ 3 by push_cast; ring,
        re_ofReal_mul]
      positivity
    have hR := norm_expNegRem_le n hx
    have hxn : ‖(s : ℂ) ^ 3 * u ^ 3 / 3‖ = s ^ 3 / 3 := by
      rw [norm_div, norm_mul, norm_pow, norm_pow, hun, norm_real, Real.norm_eq_abs, abs_of_pos hs]
      norm_num
    rw [hxn] at hR
    have he : ‖cexp (-(w * s))‖ ≤ Real.exp (-(r * σ * s)) := by
      rw [Complex.norm_exp, Real.exp_le_exp, neg_re, re_mul_ofReal]
      nlinarith
    rw [hRr]; simp only
    rw [norm_mul, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hs]
    calc s ^ m * ‖cexp (-(w * s))‖ * ‖expNegRem n ((s : ℂ) ^ 3 * u ^ 3 / 3)‖
        ≤ s ^ m * Real.exp (-(r * σ * s)) * ((s ^ 3 / 3) ^ n / n !) := by
          gcongr
      _ = s ^ (3 * n + m) * Real.exp (-(r * σ * s)) / (3 ^ n * n !) := by
          rw [div_pow, pow_add, pow_mul]; field_simp
  refine (norm_integral_le_of_norm_le (hbi.div_const _) hb).trans (le_of_eq ?_)
  rw [integral_div, hbint, mul_pow]
  field_simp

/-! ### 9.12.25–9.12.28 -/

theorem neg_one_pow_three_mul_add (k j : ℕ) :
    (-1 : ℂ) ^ (3 * k + j) = (-1) ^ k * (-1) ^ j := by
  rw [show 3 * k + j = 2 * k + k + j by ring, pow_add, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

/-- The partial sum `∑_{k<n} (3k+j)!/(k!(3z³)^k)` of 9.12.25–9.12.28. -/
noncomputable def scorerAsymSum (j n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range n, ((3 * k + j)! : ℂ) / ((k ! : ℂ) * (3 * z ^ 3) ^ k)

theorem scorerAsymSum_rot {c : ℂ} (hc : c ^ 3 = 1) (j n : ℕ) (z : ℂ) :
    scorerAsymSum j n (c * z) = scorerAsymSum j n z := by
  simp only [scorerAsymSum, mul_pow, hc, one_mul]

/-- 9.12.27 in the parametrization `z = −re^{iφ}`. -/
theorem scorerHi_asym_param (n : ℕ) {δ ph r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hph : |ph| ≤ 2 * π / 3 - δ) {z : ℂ} (hz : z = -(r * cexp (ph * I))) :
    ‖scorerHi z - -(1 / (π * z)) * scorerAsymSum 0 n z‖ ≤
      (3 * n)! / (π * (3 ^ n * n ! * (r * Real.sin (3 * δ / 4)) ^ (3 * n + 1))) := by
  have h := scorerMoment_asym 0 n hδ hr hph hz
  simp only [pow_zero, one_mul, add_zero] at h
  have hz0 : z ≠ 0 := by
    rw [hz, neg_ne_zero]; exact mul_ne_zero (ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have he : scorerHi z - -(1 / (π * z)) * scorerAsymSum 0 n z = 1 / π *
      ((∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 3 / 3 + z * t)) -
        ∑ k ∈ Finset.range n, (-1) ^ k * ((3 * k)! : ℂ) / (3 ^ k * (k ! : ℂ) * (-z) ^ (3 * k + 1))) := by
    rw [dlmf_9_12_20, mul_sub, scorerAsymSum, Finset.mul_sum, Finset.mul_sum, sub_eq_sub_iff_sub_eq_sub,
      sub_self, ← Finset.sum_sub_distrib]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [neg_pow z, neg_one_pow_three_mul_add, add_zero, mul_pow, ← pow_mul, pow_succ]
    field_simp
    ring
  rw [he, norm_mul, norm_div, norm_one, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc 1 / π * ‖_‖ ≤ 1 / π * ((3 * n)! / (3 ^ n * n ! * (r * Real.sin (3 * δ / 4)) ^ (3 * n + 1))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

/-- 9.12.28 in the parametrization `z = −re^{iφ}`. -/
theorem scorerHiD_asym_param (n : ℕ) {δ ph r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hph : |ph| ≤ 2 * π / 3 - δ) {z : ℂ} (hz : z = -(r * cexp (ph * I))) :
    ‖scorerHiD z - 1 / (π * z ^ 2) * scorerAsymSum 1 n z‖ ≤
      (3 * n + 1)! / (π * (3 ^ n * n ! * (r * Real.sin (3 * δ / 4)) ^ (3 * n + 2))) := by
  have h := scorerMoment_asym 1 n hδ hr hph hz
  simp only [pow_one] at h
  have hz0 : z ≠ 0 := by
    rw [hz, neg_ne_zero]; exact mul_ne_zero (ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have he : scorerHiD z - 1 / (π * z ^ 2) * scorerAsymSum 1 n z = 1 / π *
      ((∫ t in Ioi (0 : ℝ), (t : ℂ) * cexp (-(t : ℂ) ^ 3 / 3 + z * t)) -
        ∑ k ∈ Finset.range n, (-1) ^ k * ((3 * k + 1)! : ℂ) /
          (3 ^ k * (k ! : ℂ) * (-z) ^ (3 * k + 1 + 1))) := by
    rw [scorerHiD_eq_integral, mul_sub, scorerAsymSum, Finset.mul_sum, Finset.mul_sum,
      sub_eq_sub_iff_sub_eq_sub, sub_self, ← Finset.sum_sub_distrib]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [neg_pow z, show 3 * k + 1 + 1 = 3 * k + 2 by ring, neg_one_pow_three_mul_add, mul_pow,
      ← pow_mul, show 3 * k + 2 = 3 * k + 2 from rfl, pow_add z (3 * k) 2]
    have h1 : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    field_simp
    ring
  rw [he, norm_mul, norm_div, norm_one, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc 1 / π * ‖_‖ ≤ 1 / π * ((3 * n + 1)! / (3 ^ n * n ! *
        (r * Real.sin (3 * δ / 4)) ^ (3 * n + 1 + 1))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

theorem eq_neg_norm_mul_exp_arg_neg {z : ℂ} : z = -((‖z‖ : ℂ) * cexp ((arg (-z) : ℂ) * I)) := by
  rw [← norm_neg z, norm_mul_exp_arg_mul_I, neg_neg]

/-- **DLMF 9.12.27**: `Hi(z) ∼ −(πz)⁻¹ ∑ (3k)!/(k!(3z³)^k)` for `|ph(−z)| ≤ 2π/3 − δ`, with the
explicit bound `(3n)!/(π 3ⁿ n! (|z| sin(3δ/4))^{3n+1})` after `n` terms. -/
theorem dlmf_9_12_27 (n : ℕ) {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ≠ 0)
    (harg : |arg (-z)| ≤ 2 * π / 3 - δ) :
    ‖scorerHi z - -(1 / (π * z)) * scorerAsymSum 0 n z‖ ≤
      (3 * n)! / (π * (3 ^ n * n ! * (‖z‖ * Real.sin (3 * δ / 4)) ^ (3 * n + 1))) :=
  scorerHi_asym_param n hδ (norm_pos_iff.2 hz) harg eq_neg_norm_mul_exp_arg_neg

/-- **DLMF 9.12.28**: `Hi′(z) ∼ (πz²)⁻¹ ∑ (3k+1)!/(k!(3z³)^k)` for `|ph(−z)| ≤ 2π/3 − δ`. -/
theorem dlmf_9_12_28 (n : ℕ) {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ≠ 0)
    (harg : |arg (-z)| ≤ 2 * π / 3 - δ) :
    ‖scorerHiD z - 1 / (π * z ^ 2) * scorerAsymSum 1 n z‖ ≤
      (3 * n + 1)! / (π * (3 ^ n * n ! * (‖z‖ * Real.sin (3 * δ / 4)) ^ (3 * n + 2))) :=
  scorerHiD_asym_param n hδ (norm_pos_iff.2 hz) harg eq_neg_norm_mul_exp_arg_neg

theorem zeta12_six : zeta12 ^ 6 = -1 := by
  linear_combination (zeta12 ^ 2 + 1) * zeta12_cyclotomic

theorem zeta12_eight_eq : zeta12 ^ 8 = -zeta12 ^ 2 := by
  linear_combination zeta12 ^ 2 * zeta12_six

theorem zeta12_ten_eq : zeta12 ^ 10 = -zeta12 ^ 4 := by
  linear_combination zeta12 ^ 4 * zeta12_six

/-- `ζ⁸z = −|z|e^{i(ph z + π/3)}` and `ζ⁴z = −|z|e^{i(ph z − π/3)}`. -/
theorem zeta12_rot_param (z : ℂ) :
    zeta12 ^ 8 * z = -((‖z‖ : ℂ) * cexp (((arg z + π / 3 : ℝ) : ℂ) * I)) ∧
      zeta12 ^ 4 * z = -((‖z‖ : ℂ) * cexp (((arg z - π / 3 : ℝ) : ℂ) * I)) := by
  obtain ⟨-, e2, -, -, e10, -⟩ := cexp_eq_zeta12_pow
  have h6 := zeta12_six
  have hz := (norm_mul_exp_arg_mul_I z).symm
  constructor
  · rw [show (((arg z + π / 3 : ℝ) : ℂ) * I) = (arg z : ℂ) * I + π * I / 3 by push_cast; ring,
      Complex.exp_add, e2, ← mul_assoc, ← hz]
    linear_combination (zeta12 ^ 2 * z) * h6
  · rw [show (((arg z - π / 3 : ℝ) : ℂ) * I) = (arg z : ℂ) * I + -(π * I / 3) by push_cast; ring,
      Complex.exp_add, e10, ← mul_assoc, ← hz]
    linear_combination (zeta12 ^ 4 * z) * h6

/-- **DLMF 9.12.25**: `Gi(z) ∼ (πz)⁻¹ ∑ (3k)!/(k!(3z³)^k)` for `|ph z| ≤ π/3 − δ`. -/
theorem dlmf_9_12_25 (n : ℕ) {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ≠ 0)
    (harg : |arg z| ≤ π / 3 - δ) :
    ‖scorerGi z - 1 / (π * z) * scorerAsymSum 0 n z‖ ≤
      (3 * n)! / (π * (3 ^ n * n ! * (‖z‖ * Real.sin (3 * δ / 4)) ^ (3 * n + 1))) := by
  obtain ⟨h8, h4⟩ := zeta12_rot_param z
  have hr := norm_pos_iff.2 hz
  have b8 := scorerHi_asym_param n hδ hr (ph := arg z + π / 3) (by
    rw [abs_le] at harg ⊢; constructor <;> linarith [Real.pi_pos]) h8
  have b4 := scorerHi_asym_param n hδ hr (ph := arg z - π / 3) (by
    rw [abs_le] at harg ⊢; constructor <;> linarith [Real.pi_pos]) h4
  rw [scorerAsymSum_rot zeta12_eight_cube] at b8
  rw [scorerAsymSum_rot zeta12_four_cube] at b4
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hζ : zeta12 ≠ 0 := Complex.exp_ne_zero _
  have he : scorerGi z - 1 / (π * z) * scorerAsymSum 0 n z =
      1 / 2 * zeta12 ^ 2 * (scorerHi (zeta12 ^ 8 * z) -
        -(1 / (π * (zeta12 ^ 8 * z))) * scorerAsymSum 0 n z) +
      1 / 2 * zeta12 ^ 10 * (scorerHi (zeta12 ^ 4 * z) -
        -(1 / (π * (zeta12 ^ 4 * z))) * scorerAsymSum 0 n z) := by
    have hk : 1 / 2 * zeta12 ^ 2 * (1 / (π * (zeta12 ^ 8 * z))) +
        1 / 2 * zeta12 ^ 10 * (1 / (π * (zeta12 ^ 4 * z))) = -(1 / (π * z)) := by
      rw [zeta12_eight_eq, zeta12_ten_eq]
      field_simp
      ring
    rw [scorerGi_eq_zeta]
    linear_combination (-scorerAsymSum 0 n z) * hk
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_zeta12_pow, norm_zeta12_pow, h2]
  linarith

/-- **DLMF 9.12.26**: `Gi′(z) ∼ −(πz²)⁻¹ ∑ (3k+1)!/(k!(3z³)^k)` for `|ph z| ≤ π/3 − δ`. -/
theorem dlmf_9_12_26 (n : ℕ) {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ≠ 0)
    (harg : |arg z| ≤ π / 3 - δ) :
    ‖scorerGiD z - -(1 / (π * z ^ 2)) * scorerAsymSum 1 n z‖ ≤
      (3 * n + 1)! / (π * (3 ^ n * n ! * (‖z‖ * Real.sin (3 * δ / 4)) ^ (3 * n + 2))) := by
  obtain ⟨h8, h4⟩ := zeta12_rot_param z
  have hr := norm_pos_iff.2 hz
  have b8 := scorerHiD_asym_param n hδ hr (ph := arg z + π / 3) (by
    rw [abs_le] at harg ⊢; constructor <;> linarith [Real.pi_pos]) h8
  have b4 := scorerHiD_asym_param n hδ hr (ph := arg z - π / 3) (by
    rw [abs_le] at harg ⊢; constructor <;> linarith [Real.pi_pos]) h4
  rw [scorerAsymSum_rot zeta12_eight_cube] at b8
  rw [scorerAsymSum_rot zeta12_four_cube] at b4
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hζ : zeta12 ≠ 0 := Complex.exp_ne_zero _
  have he : scorerGiD z - -(1 / (π * z ^ 2)) * scorerAsymSum 1 n z =
      1 / 2 * zeta12 ^ 10 * (scorerHiD (zeta12 ^ 8 * z) -
        1 / (π * (zeta12 ^ 8 * z) ^ 2) * scorerAsymSum 1 n z) +
      1 / 2 * zeta12 ^ 2 * (scorerHiD (zeta12 ^ 4 * z) -
        1 / (π * (zeta12 ^ 4 * z) ^ 2) * scorerAsymSum 1 n z) := by
    have hk : 1 / 2 * zeta12 ^ 10 * (1 / (π * (zeta12 ^ 8 * z) ^ 2)) +
        1 / 2 * zeta12 ^ 2 * (1 / (π * (zeta12 ^ 4 * z) ^ 2)) = -(1 / (π * z ^ 2)) := by
      rw [zeta12_eight_eq, zeta12_ten_eq]
      field_simp
      linear_combination zeta12_six
    rw [scorerGiD_eq_zeta]
    linear_combination (scorerAsymSum 1 n z) * hk
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_zeta12_pow, norm_zeta12_pow, h2]
  linarith

/-! ### 9.12.29 -/

theorem cpow_quarter_ne_zero {z : ℂ} (hz : z ≠ 0) : z ^ (1 / 4 : ℂ) ≠ 0 := by
  rw [cpow_def_of_ne_zero hz]; exact Complex.exp_ne_zero _

/-- The two halves of 9.12.29: `Hi(z) = e^{−iα}Hi(e^{−iα}z) + 2e^{iα/4}Ai(ze^{iα})`, `α = ∓2π/3`. -/
theorem scorerHi_asym_two {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) (n : ℕ) {z : ℂ} (hz : z ≠ 0) {α ph : ℝ}
    (hconn : scorerHi z = cexp (-(α * I)) * scorerHi (cexp (-(α * I)) * z) +
      2 * cexp (1 / 4 * α * I) * airyAi (z * cexp (α * I)))
    (hc3 : cexp (-(α * I)) ^ 3 = 1) (hm1 : cexp (3 / 2 * α * I) = -1)
    (hHi : cexp (-(α * I)) * z = -((‖z‖ : ℂ) * cexp (ph * I))) (hph : |ph| ≤ 2 * π / 3 - δ)
    (hAi : |arg z + α| ≤ π - δ) :
    ‖scorerHi z - -(1 / (π * z)) * scorerAsymSum 0 n z -
        cexp (airyZeta z) / (Real.sqrt π * z ^ (1 / 4 : ℂ)) *
          ∑ k ∈ Finset.range n, (airyU k : ℂ) / airyZeta z ^ k‖ ≤
      (3 * n)! / (π * (3 ^ n * n ! * (‖z‖ * Real.sin (3 * δ / 4)) ^ (3 * n + 1))) +
        ‖cexp (airyZeta z) / (Real.sqrt π * z ^ (1 / 4 : ℂ))‖ *
          (airyU n / (‖airyZeta z‖ ^ n * Real.sin (δ / 2) ^ (3 * n) *
            Real.sqrt (Real.sin (δ / 2)))) := by
  obtain ⟨r, hr, he⟩ := airyAi_rot_eq hz hδ hδπ hAi n
  rw [hm1] at he
  have hb := scorerHi_asym_param n hδ (norm_pos_iff.2 hz) hph hHi
  rw [scorerAsymSum_rot hc3] at hb
  set c := cexp (-(α * I)) with hcdef
  set A := cexp (airyZeta z) / (Real.sqrt π * z ^ (1 / 4 : ℂ)) with hA
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hs : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hq := cpow_quarter_ne_zero hz
  have hc0 : c ≠ 0 := Complex.exp_ne_zero _
  have hsum : ∑ k ∈ Finset.range n, (-1) ^ k * (airyU k : ℂ) / (airyZeta z * -1) ^ k =
      ∑ k ∈ Finset.range n, (airyU k : ℂ) / airyZeta z ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_neg_one, neg_pow (airyZeta z), mul_div_mul_left _ _ (pow_ne_zero k (by norm_num : (-1 : ℂ) ≠ 0))]
  rw [hsum] at he
  have hXY : cexp (-airyZeta z) * cexp (airyZeta z) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hAi' : 2 * cexp (1 / 4 * α * I) * airyAi (z * cexp (α * I)) =
      A * (∑ k ∈ Finset.range n, (airyU k : ℂ) / airyZeta z ^ k + r) := by
    rw [← he, hA]
    field_simp
    linear_combination (-airyAi (z * cexp (α * I))) * hXY
  have hM : c * (-(1 / (π * (c * z))) * scorerAsymSum 0 n z) = -(1 / (π * z)) * scorerAsymSum 0 n z := by
    field_simp
  have heq : scorerHi z - -(1 / (π * z)) * scorerAsymSum 0 n z -
      A * ∑ k ∈ Finset.range n, (airyU k : ℂ) / airyZeta z ^ k =
      c * (scorerHi (c * z) - -(1 / (π * (c * z))) * scorerAsymSum 0 n z) + A * r := by
    rw [hconn, hAi', ← hM]; ring
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hcn : ‖c‖ = 1 := by
      rw [hcdef, show -((α : ℂ) * I) = ((-α : ℝ) : ℂ) * I by push_cast; ring]
      exact norm_cexp_real_mul_I _
    rw [norm_mul, hcn, one_mul]
    exact hb
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hr (norm_nonneg _)

/-- **DLMF 9.12.29**: for `|ph z| ≤ π − δ` (`δ ≤ π/3`),
`Hi(z) = −(πz)⁻¹ ∑_{k<n} (3k)!/(k!(3z³)^k) + e^{ζ}/(√π z^{1/4}) ∑_{k<n} u_k/ζ^k + O(…)` with the
explicit bound: the 9.12.27 bound plus `|e^{ζ}/(√π z^{1/4})|` times the 9.7.5 bound. -/
theorem dlmf_9_12_29 (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ3 : δ ≤ π / 3) {z : ℂ} (hz : z ≠ 0)
    (harg : |arg z| ≤ π - δ) :
    ‖scorerHi z - -(1 / (π * z)) * scorerAsymSum 0 n z -
        cexp (airyZeta z) / (Real.sqrt π * z ^ (1 / 4 : ℂ)) *
          ∑ k ∈ Finset.range n, (airyU k : ℂ) / airyZeta z ^ k‖ ≤
      (3 * n)! / (π * (3 ^ n * n ! * (‖z‖ * Real.sin (3 * δ / 4)) ^ (3 * n + 1))) +
        ‖cexp (airyZeta z) / (Real.sqrt π * z ^ (1 / 4 : ℂ))‖ *
          (airyU n / (‖airyZeta z‖ ^ n * Real.sin (δ / 2) ^ (3 * n) *
            Real.sqrt (Real.sin (δ / 2)))) := by
  have hδπ : δ ≤ π := by linarith [Real.pi_pos]
  obtain ⟨-, -, e4, e8, -, e11⟩ := cexp_eq_zeta12_pow
  have e1 : cexp (π * I / 6) = zeta12 := rfl
  have hpol := (norm_mul_exp_arg_mul_I z).symm
  obtain ⟨ha1, ha2⟩ := abs_le.1 harg
  rcases le_or_gt 0 (arg z) with h0 | h0
  · -- upper half: `α = −2π/3`
    refine scorerHi_asym_two hδ hδπ n hz (α := -(2 * π / 3)) (ph := arg z - π / 3) ?_ ?_ ?_ ?_ ?_ ?_
    · have h := dlmf_9_12_14_upper z
      convert h using 3
      · push_cast; ring_nf
      · rw [mul_comm]; push_cast; ring_nf
      · push_cast; ring_nf
      · push_cast; ring_nf
    · rw [show -(((-(2 * π / 3) : ℝ) : ℂ) * I) = 2 * π * I / 3 by push_cast; ring, e4]
      exact zeta12_four_cube
    · rw [show 3 / 2 * ((-(2 * π / 3) : ℝ) : ℂ) * I = -(π * I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    · rw [show (((arg z - π / 3 : ℝ) : ℂ) * I) = (2 * π * I / 3 + arg z * I) - π * I by
          push_cast; ring, Complex.exp_sub, Complex.exp_add, Complex.exp_pi_mul_I,
        show -(((-(2 * π / 3) : ℝ) : ℂ) * I) = 2 * π * I / 3 by push_cast; ring]
      conv_lhs => rw [hpol]
      field_simp
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
  · -- lower half: `α = 2π/3`
    refine scorerHi_asym_two hδ hδπ n hz (α := 2 * π / 3) (ph := arg z + π / 3) ?_ ?_ ?_ ?_ ?_ ?_
    · have h := dlmf_9_12_14_lower z
      convert h using 3
      · push_cast; ring_nf
      · rw [mul_comm]; push_cast; ring_nf
      · push_cast; ring_nf
      · push_cast; ring_nf
    · rw [show -(((2 * π / 3 : ℝ) : ℂ) * I) = -(2 * π * I / 3) by push_cast; ring, e8]
      exact zeta12_eight_cube
    · rw [show 3 / 2 * ((2 * π / 3 : ℝ) : ℂ) * I = π * I by push_cast; ring, Complex.exp_pi_mul_I]
    · rw [show (((arg z + π / 3 : ℝ) : ℂ) * I) = (-(2 * π * I / 3) + arg z * I) + π * I by
          push_cast; ring, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I,
        show -(((2 * π / 3 : ℝ) : ℂ) * I) = -(2 * π * I / 3) by push_cast; ring]
      conv_lhs => rw [hpol]
      ring
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith

end Azurite.DLMF
