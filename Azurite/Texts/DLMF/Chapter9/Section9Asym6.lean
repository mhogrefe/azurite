/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section9Asym
public import Azurite.Texts.DLMF.Chapter9.Section8Phase5
public import Azurite.Texts.DLMF.Chapter9.Section9Asym6Poly

@[expose] public section

/-!
# DLMF §9.9(iv): the `t^{−10}` terms of 9.9.18–9.9.21

The machinery of `Section9Asym` with one more term: `G₆(w) = G(w) + a₉/w⁹`, `D₆(w) = D(w) + d₅/w¹⁰`,
inversion identities to order `s⁵` (remainders `s⁶R(s)`), and the fifth coefficients of 9.8.22,
9.8.23 (`Section8Phase5`). The results are the six-term expansions of `T`, `U`, `V`, `W` exactly as
printed in 9.9.18–9.9.21, with errors `O(t^{α−12})`.
-/

open Filter Topology Set Finset
open scoped Real

namespace Azurite.DLMF

/-- `G₆(w) = G(w) + a₉/w⁹`. -/
noncomputable def phaseG6 (a₁ a₃ a₅ a₇ a₉ w : ℝ) : ℝ := phaseG a₁ a₃ a₅ a₇ w + a₉ / w ^ 9

theorem phaseG6_sub_ge (a₁ a₃ a₅ a₇ a₉ : ℝ) {a b : ℝ}
    (ha : 1 + 2 * (|a₁| + 3 * |a₃| + 5 * |a₅| + 7 * |a₇|) + 36 * |a₉| ≤ a) (hab : a ≤ b) :
    (b - a) / 4 ≤ phaseG6 a₁ a₃ a₅ a₇ a₉ b - phaseG6 a₁ a₃ a₅ a₇ a₉ a := by
  have h9 : 0 ≤ 36 * |a₉| := by positivity
  have hS : (0 : ℝ) ≤ |a₁| + 3 * |a₃| + 5 * |a₅| + 7 * |a₇| := by positivity
  have ha' : 1 + 2 * (|a₁| + 3 * |a₃| + 5 * |a₅| + 7 * |a₇|) ≤ a := by linarith
  have hG := phaseG_sub_ge a₁ a₃ a₅ a₇ ha' hab
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hinv := abs_inv_pow_sub_le ha0 (le_refl a) hab 9
  have h10 : 36 * |a₉| ≤ a ^ 10 := by
    have : a ≤ a ^ 10 := le_self_pow₀ ha1 (by norm_num)
    linarith
  have hterm : |a₉ / b ^ 9 - a₉ / a ^ 9| ≤ (b - a) / 4 := by
    rw [show a₉ / b ^ 9 - a₉ / a ^ 9 = -(a₉ * (1 / a ^ 9 - 1 / b ^ 9)) by ring, abs_neg, abs_mul]
    rw [abs_sub_comm a b, abs_of_nonneg (show (0 : ℝ) ≤ b - a by linarith)] at hinv
    push_cast at hinv
    calc |a₉| * |1 / a ^ 9 - 1 / b ^ 9| ≤ |a₉| * (9 * (b - a) / a ^ (9 + 1)) := by
          gcongr
      _ ≤ (b - a) / 4 := by
          rw [show |a₉| * (9 * (b - a) / a ^ (9 + 1)) = 9 * |a₉| * (b - a) / a ^ 10 by ring,
            div_le_div_iff₀ (by positivity) (by norm_num)]
          have hba : 0 ≤ b - a := by linarith
          nlinarith [mul_le_mul_of_nonneg_right h10 hba]
  unfold phaseG6
  have := (abs_le.1 hterm).1
  linarith

theorem abs_le_four_mul_phaseG6 (a₁ a₃ a₅ a₇ a₉ : ℝ) {a b : ℝ}
    (ha : 1 + 2 * (|a₁| + 3 * |a₃| + 5 * |a₅| + 7 * |a₇|) + 36 * |a₉| ≤ a)
    (hb : 1 + 2 * (|a₁| + 3 * |a₃| + 5 * |a₅| + 7 * |a₇|) + 36 * |a₉| ≤ b) :
    |b - a| ≤ 4 * |phaseG6 a₁ a₃ a₅ a₇ a₉ b - phaseG6 a₁ a₃ a₅ a₇ a₉ a| := by
  rcases le_total a b with h | h
  · have := phaseG6_sub_ge a₁ a₃ a₅ a₇ a₉ ha h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · have := phaseG6_sub_ge a₁ a₃ a₅ a₇ a₉ hb h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

theorem phaseG6_le_three_mul (a₁ a₃ a₅ a₇ a₉ : ℝ) {w : ℝ}
    (hw : 1 + 2 * (|a₁| + 3 * |a₃| + 5 * |a₅| + 7 * |a₇|) + 36 * |a₉| ≤ w) :
    phaseG6 a₁ a₃ a₅ a₇ a₉ w ≤ 3 * w := by
  have h9 : 0 ≤ 36 * |a₉| := by positivity
  have hw' : 1 + 2 * (|a₁| + 3 * |a₃| + 5 * |a₅| + 7 * |a₇|) ≤ w := by linarith
  have hG := phaseG_le_two_mul a₁ a₃ a₅ a₇ hw'
  have hw1 : 1 ≤ w := by
    have : (0 : ℝ) ≤ |a₁| + 3 * |a₃| + 5 * |a₅| + 7 * |a₇| := by positivity
    linarith
  have h : a₉ / w ^ 9 ≤ |a₉| := by
    calc a₉ / w ^ 9 ≤ |a₉ / w ^ 9| := le_abs_self _
      _ = |a₉| / w ^ 9 := by rw [abs_div, abs_of_pos (pow_pos (by linarith : (0 : ℝ) < w) 9)]
      _ ≤ |a₉| := div_le_self (abs_nonneg _) (one_le_pow₀ hw1)
  have hS : (0 : ℝ) ≤ |a₁| + 3 * |a₃| + 5 * |a₅| + 7 * |a₇| := by positivity
  have : |a₉| ≤ 36 * |a₉| := by linarith [abs_nonneg a₉]
  unfold phaseG6
  linarith

theorem phaseG6_mul_eq (a₁ a₃ a₅ a₇ a₉ : ℝ) {t P : ℝ} (ht : t ≠ 0) (hP : P ≠ 0) :
    phaseG6 a₁ a₃ a₅ a₇ a₉ (t * P) - t = t * (P ^ 10 + a₁ * (1 / t ^ 2) * P ^ 8 +
      a₃ * (1 / t ^ 2) ^ 2 * P ^ 6 + a₅ * (1 / t ^ 2) ^ 3 * P ^ 4 + a₇ * (1 / t ^ 2) ^ 4 * P ^ 2 +
        a₉ * (1 / t ^ 2) ^ 5 - P ^ 9) / P ^ 9 := by
  unfold phaseG6 phaseG
  field_simp

/-- **Asymptotic inversion with six terms**: `v = t p(t^{−2}) + O(t^{−11})`. -/
theorem inv_asymp6 {v : ℝ → ℝ} {a₁ a₃ a₅ a₇ a₉ K : ℝ} (hv : Tendsto v atTop atTop)
    (herr : ∀ᶠ t in atTop, |t - phaseG6 a₁ a₃ a₅ a₇ a₉ (v t)| ≤ K / v t ^ 11)
    {p R : ℝ → ℝ} (hp : Continuous p) (hp0 : p 0 = 1) (hR : Continuous R)
    (hid : ∀ s, p s ^ 10 + a₁ * s * p s ^ 8 + a₃ * s ^ 2 * p s ^ 6 + a₅ * s ^ 3 * p s ^ 4 +
      a₇ * s ^ 4 * p s ^ 2 + a₉ * s ^ 5 - p s ^ 9 = s ^ 6 * R s) :
    ∃ C, ∀ᶠ t in atTop, |v t - t * p (1 / t ^ 2)| ≤ C / t ^ 11 := by
  set W₀ := 1 + 2 * (|a₁| + 3 * |a₃| + 5 * |a₅| + 7 * |a₇|) + 36 * |a₉| with hW₀
  have hW₀1 : 1 ≤ W₀ := by
    have : (0 : ℝ) ≤ |a₁| + 3 * |a₃| + 5 * |a₅| + 7 * |a₇| := by positivity
    have : (0 : ℝ) ≤ 36 * |a₉| := by positivity
    linarith
  obtain ⟨CR, hCR⟩ := eventually_abs_le_of_continuous hR
  have hpb := eventually_between_of_continuous hp hp0
  refine ⟨4 * (|K| * 4 ^ 11 + 512 * |CR|), ?_⟩
  filter_upwards [herr, hCR, hpb, hv.eventually_ge_atTop W₀, eventually_ge_atTop (2 * W₀),
    eventually_ge_atTop (4 * |K| + 4)] with t he hR' ⟨hp1, hp2⟩ hvW ht1 ht2
  have ht0 : 0 < t := by linarith
  set P := p (1 / t ^ 2) with hP
  have hP0 : 0 < P := by linarith
  have hvP : W₀ ≤ t * P := by nlinarith
  have hGt : |phaseG6 a₁ a₃ a₅ a₇ a₉ (t * P) - t| ≤ 512 * |CR| / t ^ 11 := by
    rw [phaseG6_mul_eq a₁ a₃ a₅ a₇ a₉ ht0.ne' hP0.ne', hid, abs_div, abs_mul, abs_mul,
      abs_of_pos ht0, abs_of_pos (pow_pos hP0 9), abs_of_pos (pow_pos (by positivity) 6)]
    have hP9 : (1 / 2 : ℝ) ^ 9 ≤ P ^ 9 := pow_le_pow_left₀ (by norm_num) hp1 9
    rw [div_le_div_iff₀ (pow_pos hP0 9) (pow_pos ht0 11)]
    have e : t * (1 / t ^ 2) ^ 6 * t ^ 11 = 1 := by field_simp
    have hR0 : |R (1 / t ^ 2)| ≤ |CR| := hR'.trans (le_abs_self _)
    calc t * ((1 / t ^ 2) ^ 6 * |R (1 / t ^ 2)|) * t ^ 11 = |R (1 / t ^ 2)| := by
          rw [show t * ((1 / t ^ 2) ^ 6 * |R (1 / t ^ 2)|) * t ^ 11 =
            (t * (1 / t ^ 2) ^ 6 * t ^ 11) * |R (1 / t ^ 2)| by ring, e, one_mul]
      _ ≤ 512 * |CR| * (1 / 2) ^ 9 := by linarith
      _ ≤ 512 * |CR| * P ^ 9 := by gcongr
  have hv0 : 0 < v t := by linarith
  have hG3 := phaseG6_le_three_mul a₁ a₃ a₅ a₇ a₉ hvW
  have hK : K / v t ^ 11 ≤ |K| := by
    calc K / v t ^ 11 ≤ |K| / v t ^ 11 := div_le_div_of_nonneg_right (le_abs_self K) (by positivity)
      _ ≤ |K| := div_le_self (abs_nonneg _) (one_le_pow₀ (by linarith))
  have hvt : t / 4 ≤ v t := by
    have := (abs_le.1 he).2
    linarith
  have hv11 : K / v t ^ 11 ≤ |K| * 4 ^ 11 / t ^ 11 := by
    calc K / v t ^ 11 ≤ |K| / v t ^ 11 :=
          div_le_div_of_nonneg_right (le_abs_self K) (by positivity)
      _ ≤ |K| / (t / 4) ^ 11 := by gcongr
      _ = |K| * 4 ^ 11 / t ^ 11 := by field_simp
  have hmain := abs_le_four_mul_phaseG6 a₁ a₃ a₅ a₇ a₉ hvP hvW
  calc |v t - t * P| ≤ 4 * |phaseG6 a₁ a₃ a₅ a₇ a₉ (v t) - phaseG6 a₁ a₃ a₅ a₇ a₉ (t * P)| := hmain
    _ ≤ 4 * (|t - phaseG6 a₁ a₃ a₅ a₇ a₉ (v t)| + |phaseG6 a₁ a₃ a₅ a₇ a₉ (t * P) - t|) := by
        gcongr
        rw [abs_sub_comm t (phaseG6 a₁ a₃ a₅ a₇ a₉ (v t)),
          abs_sub_comm (phaseG6 a₁ a₃ a₅ a₇ a₉ (t * P)) t]
        exact abs_sub_le (phaseG6 a₁ a₃ a₅ a₇ a₉ (v t)) t (phaseG6 a₁ a₃ a₅ a₇ a₉ (t * P))
    _ ≤ 4 * (|K| * 4 ^ 11 / t ^ 11 + 512 * |CR| / t ^ 11) := by gcongr; exact he.trans hv11
    _ = _ := by ring

/-- **The `2/3` power, six terms**: `v^{2/3} = t^{2/3} P(t^{−2}) + O(t^{2/3 − 12})`. -/
theorem twothirds_asymp6 {v : ℝ → ℝ} (hv : Tendsto v atTop atTop) {p P R : ℝ → ℝ}
    (hp : Continuous p) (hp0 : p 0 = 1) (hP : Continuous P) (hP0 : P 0 = 1) (hR : Continuous R)
    (hid : ∀ s, P s ^ 3 - p s ^ 2 = s ^ 6 * R s) {C₀ : ℝ}
    (hd : ∀ᶠ t in atTop, |v t - t * p (1 / t ^ 2)| ≤ C₀ / t ^ 11) :
    ∃ C, ∀ᶠ t in atTop, |v t ^ (2 / 3 : ℝ) - t ^ (2 / 3 : ℝ) * P (1 / t ^ 2)| ≤
      C * t ^ (2 / 3 : ℝ) / t ^ 12 := by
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
      calc C₀ / t ^ 11 ≤ |C₀| / t ^ 11 := div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |C₀| := div_le_self (abs_nonneg _) (one_le_pow₀ ht1)
        _ ≤ t := by linarith
    calc |v t + t * q| = |(v t - t * q) + 2 * (t * q)| := by ring_nf
      _ ≤ |v t - t * q| + |2 * (t * q)| := abs_add_le _ _
      _ ≤ t + 4 * t := by
          rw [abs_of_pos (by positivity : 0 < 2 * (t * q))]; nlinarith
      _ = 5 * t := by ring
  have hnum : |v t ^ 2 - t ^ 2 * Q ^ 3| ≤ (5 * |C₀| + |CR|) / t ^ 10 := by
    have e : v t ^ 2 - t ^ 2 * Q ^ 3 = (v t - t * q) * (v t + t * q) -
        t ^ 2 * ((1 / t ^ 2) ^ 6 * R (1 / t ^ 2)) := by
      rw [← hid]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < t ^ 2),
      abs_of_pos (by positivity : 0 < (1 / t ^ 2) ^ 6)]
    have h1 : |v t - t * q| * |v t + t * q| ≤ |C₀| / t ^ 11 * (5 * t) := by
      gcongr
      exact hdt.trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
    have h2 : t ^ 2 * ((1 / t ^ 2) ^ 6 * |R (1 / t ^ 2)|) ≤ |CR| / t ^ 10 := by
      rw [show t ^ 2 * ((1 / t ^ 2) ^ 6 * |R (1 / t ^ 2)|) = |R (1 / t ^ 2)| / t ^ 10 by
        field_simp]
      exact div_le_div_of_nonneg_right (hRt.trans (le_abs_self _)) (by positivity)
    have h3 : |C₀| / t ^ 11 * (5 * t) = 5 * |C₀| / t ^ 10 := by field_simp
    rw [h3] at h1
    have : 5 * |C₀| / t ^ 10 + |CR| / t ^ 10 = (5 * |C₀| + |CR|) / t ^ 10 := by ring
    linarith
  refine hb.trans ?_
  have hA2 : (A / 2) ^ (3 - 1) = A ^ 2 / 4 := by norm_num; ring
  rw [hA2, div_le_iff₀ (by positivity)]
  calc |v t ^ 2 - t ^ 2 * Q ^ 3| ≤ (5 * |C₀| + |CR|) / t ^ 10 := hnum
    _ = 4 * (5 * |C₀| + |CR|) * A / t ^ 12 * (A ^ 2 / 4) := by
        rw [show 4 * (5 * |C₀| + |CR|) * A / t ^ 12 * (A ^ 2 / 4) =
          (5 * |C₀| + |CR|) * A ^ 3 / t ^ 12 by ring, hA3]
        field_simp


/-- `D₆(w) = D(w) + d₅/w¹⁰`. -/
noncomputable def modD6 (d₁ d₂ d₃ d₄ d₅ w : ℝ) : ℝ := modD d₁ d₂ d₃ d₄ w + d₅ / w ^ 10

theorem abs_modD6_sub_le (d₁ d₂ d₃ d₄ d₅ : ℝ) {a b c : ℝ} (hc : 1 ≤ c) (ha : c ≤ a) (hb : c ≤ b) :
    |modD6 d₁ d₂ d₃ d₄ d₅ a - modD6 d₁ d₂ d₃ d₄ d₅ b| ≤
      (2 * |d₁| + 4 * |d₂| + 6 * |d₃| + 8 * |d₄| + 10 * |d₅|) * |a - b| / c ^ 3 := by
  have hc0 : 0 < c := by linarith
  have h1 := abs_modD_sub_le d₁ d₂ d₃ d₄ hc ha hb
  have h2 : |d₅ / a ^ 10 - d₅ / b ^ 10| ≤ |d₅| * (10 * |a - b| / c ^ 3) := by
    rw [show d₅ / a ^ 10 - d₅ / b ^ 10 = d₅ * (1 / a ^ 10 - 1 / b ^ 10) by ring, abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_inv_pow_sub_le hc0 ha hb 10).trans ?_) (abs_nonneg _)
    push_cast
    gcongr; omega
  unfold modD6
  calc |modD d₁ d₂ d₃ d₄ a + d₅ / a ^ 10 - (modD d₁ d₂ d₃ d₄ b + d₅ / b ^ 10)|
      = |(modD d₁ d₂ d₃ d₄ a - modD d₁ d₂ d₃ d₄ b) + (d₅ / a ^ 10 - d₅ / b ^ 10)| := by ring_nf
    _ ≤ |modD d₁ d₂ d₃ d₄ a - modD d₁ d₂ d₃ d₄ b| + |d₅ / a ^ 10 - d₅ / b ^ 10| := abs_add_le _ _
    _ ≤ (2 * |d₁| + 4 * |d₂| + 6 * |d₃| + 8 * |d₄|) * |a - b| / c ^ 3 +
          |d₅| * (10 * |a - b| / c ^ 3) := add_le_add h1 h2
    _ = _ := by ring

theorem modD6_mul_eq (d₁ d₂ d₃ d₄ d₅ : ℝ) {t q : ℝ} (ht : t ≠ 0) (hq : q ≠ 0) :
    modD6 d₁ d₂ d₃ d₄ d₅ (t * q) = (q ^ 10 + d₁ * (1 / t ^ 2) * q ^ 8 +
      d₂ * (1 / t ^ 2) ^ 2 * q ^ 6 + d₃ * (1 / t ^ 2) ^ 3 * q ^ 4 + d₄ * (1 / t ^ 2) ^ 4 * q ^ 2 +
        d₅ * (1 / t ^ 2) ^ 5) / q ^ 10 := by
  unfold modD6 modD; field_simp

/-- The perturbation `δ = D − D_p(s)` is `O(t^{−12})`. -/
theorem modD6_pert {v D : ℝ → ℝ} {d₁ d₂ d₃ d₄ d₅ K C₀ : ℝ}
    (hD : ∀ᶠ t in atTop, |D t - modD6 d₁ d₂ d₃ d₄ d₅ (v t)| ≤ K / v t ^ 12)
    {p Dp R₃ : ℝ → ℝ} (hp : Continuous p) (hp0 : p 0 = 1) (hR₃ : Continuous R₃)
    (hd : ∀ᶠ t in atTop, |v t - t * p (1 / t ^ 2)| ≤ C₀ / t ^ 11)
    (hid₃ : ∀ s, p s ^ 10 * Dp s - (p s ^ 10 + d₁ * s * p s ^ 8 + d₂ * s ^ 2 * p s ^ 6 +
      d₃ * s ^ 3 * p s ^ 4 + d₄ * s ^ 4 * p s ^ 2 + d₅ * s ^ 5) = s ^ 6 * R₃ s) :
    ∃ B, ∀ᶠ t in atTop, |D t - Dp (1 / t ^ 2)| ≤ B / t ^ 12 ∧ t / 4 ≤ v t := by
  obtain ⟨CR, hCR⟩ := eventually_abs_le_of_continuous hR₃
  set L := 2 * |d₁| + 4 * |d₂| + 6 * |d₃| + 8 * |d₄| + 10 * |d₅|
  refine ⟨|K| * 4 ^ 12 + 64 * L * |C₀| + 1024 * |CR|, ?_⟩
  filter_upwards [hD, hd, hCR, eventually_between_of_continuous hp hp0,
    eventually_ge_atTop (4 * (|C₀| + 1))] with t hDt hdt hRt ⟨hq1, hq2⟩ ht
  have ht4 : 4 ≤ t := by nlinarith [abs_nonneg C₀]
  have ht0 : 0 < t := by linarith
  set q := p (1 / t ^ 2)
  have hq0 : 0 < q := by linarith
  have hC₀t : |v t - t * q| ≤ |C₀| / t ^ 11 :=
    hdt.trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
  have hsmall : |C₀| / t ^ 11 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : t ≤ t ^ 11 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith [abs_nonneg C₀]
  have hvt : t / 4 ≤ v t := by
    have := (abs_le.1 (hC₀t.trans hsmall)).1
    nlinarith
  refine ⟨?_, hvt⟩
  have hc1 : 1 ≤ t / 4 := by linarith
  have hvq : t / 4 ≤ t * q := by nlinarith
  -- three pieces
  have ha : |modD6 d₁ d₂ d₃ d₄ d₅ (v t) - modD6 d₁ d₂ d₃ d₄ d₅ (t * q)| ≤ 64 * L * |C₀| / t ^ 12 := by
    refine (abs_modD6_sub_le d₁ d₂ d₃ d₄ d₅ hc1 hvt hvq).trans ?_
    have hL : 0 ≤ L := by positivity
    calc L * |v t - t * q| / (t / 4) ^ 3 ≤ L * (|C₀| / t ^ 11) / (t / 4) ^ 3 := by gcongr
      _ = 64 * L * |C₀| / t ^ 14 := by field_simp; ring
      _ ≤ 64 * L * |C₀| / t ^ 12 := by
          have : t ^ 12 ≤ t ^ 14 := pow_le_pow_right₀ (by linarith) (by norm_num)
          gcongr
  have hb : |modD6 d₁ d₂ d₃ d₄ d₅ (t * q) - Dp (1 / t ^ 2)| ≤ 1024 * |CR| / t ^ 12 := by
    rw [modD6_mul_eq d₁ d₂ d₃ d₄ d₅ ht0.ne' hq0.ne']
    have h3 := hid₃ (1 / t ^ 2)
    have e : (q ^ 10 + d₁ * (1 / t ^ 2) * q ^ 8 + d₂ * (1 / t ^ 2) ^ 2 * q ^ 6 +
        d₃ * (1 / t ^ 2) ^ 3 * q ^ 4 + d₄ * (1 / t ^ 2) ^ 4 * q ^ 2 + d₅ * (1 / t ^ 2) ^ 5) /
          q ^ 10 - Dp (1 / t ^ 2) =
        -((1 / t ^ 2) ^ 6 * R₃ (1 / t ^ 2)) / q ^ 10 := by
      rw [← h3]; field_simp; ring
    rw [e, abs_div, abs_neg, abs_mul, abs_of_pos (pow_pos hq0 10),
      abs_of_pos (by positivity : (0 : ℝ) < (1 / t ^ 2) ^ 6)]
    have hq8 : (1 / 2 : ℝ) ^ 10 ≤ q ^ 10 := pow_le_pow_left₀ (by norm_num) hq1 10
    rw [div_le_div_iff₀ (pow_pos hq0 10) (by positivity)]
    have hR0 : |R₃ (1 / t ^ 2)| ≤ |CR| := hRt.trans (le_abs_self _)
    calc (1 / t ^ 2) ^ 6 * |R₃ (1 / t ^ 2)| * t ^ 12 = |R₃ (1 / t ^ 2)| := by field_simp
      _ ≤ 1024 * |CR| * (1 / 2) ^ 10 := by linarith
      _ ≤ 1024 * |CR| * q ^ 10 := by gcongr
  have hc : |D t - modD6 d₁ d₂ d₃ d₄ d₅ (v t)| ≤ |K| * 4 ^ 12 / t ^ 12 := by
    refine hDt.trans ?_
    calc K / v t ^ 12 ≤ |K| / v t ^ 12 :=
          div_le_div_of_nonneg_right (le_abs_self K) (by positivity)
      _ ≤ |K| / (t / 4) ^ 12 := by gcongr
      _ = |K| * 4 ^ 12 / t ^ 12 := by field_simp
  calc |D t - Dp (1 / t ^ 2)| ≤ |D t - modD6 d₁ d₂ d₃ d₄ d₅ (v t)| +
        |modD6 d₁ d₂ d₃ d₄ d₅ (v t) - modD6 d₁ d₂ d₃ d₄ d₅ (t * q)| +
          |modD6 d₁ d₂ d₃ d₄ d₅ (t * q) - Dp (1 / t ^ 2)| := by
        refine (abs_sub_le _ (modD6 d₁ d₂ d₃ d₄ d₅ (t * q)) _).trans ?_
        gcongr
        exact abs_sub_le _ _ _
    _ ≤ |K| * 4 ^ 12 / t ^ 12 + 64 * L * |C₀| / t ^ 12 + 1024 * |CR| / t ^ 12 := by
        gcongr
    _ = _ := by ring

/-- **The `V` step**: `v^{1/6} D^{−1/2} = t^{1/6} V_p(t^{−2}) + O(t^{1/6−10})`. -/
theorem sixth_asymp_V6 {v D : ℝ → ℝ} {d₁ d₂ d₃ d₄ d₅ K C₀ : ℝ}
    (hD : ∀ᶠ t in atTop, |D t - modD6 d₁ d₂ d₃ d₄ d₅ (v t)| ≤ K / v t ^ 12)
    {p Dp Vp R₃ R₄ : ℝ → ℝ} (hp : Continuous p) (hp0 : p 0 = 1) (hDp : Continuous Dp)
    (hDp0 : Dp 0 = 1) (hVp : Continuous Vp) (hVp0 : Vp 0 = 1) (hR₃ : Continuous R₃)
    (hR₄ : Continuous R₄)
    (hd : ∀ᶠ t in atTop, |v t - t * p (1 / t ^ 2)| ≤ C₀ / t ^ 11)
    (hid₃ : ∀ s, p s ^ 10 * Dp s - (p s ^ 10 + d₁ * s * p s ^ 8 + d₂ * s ^ 2 * p s ^ 6 +
      d₃ * s ^ 3 * p s ^ 4 + d₄ * s ^ 4 * p s ^ 2 + d₅ * s ^ 5) = s ^ 6 * R₃ s)
    (hid₄ : ∀ s, p s - Vp s ^ 6 * Dp s ^ 3 = s ^ 6 * R₄ s) :
    ∃ C, ∀ᶠ t in atTop, |v t ^ (1 / 6 : ℝ) * D t ^ (-(1 / 2) : ℝ) - t ^ (1 / 6 : ℝ) * Vp (1 / t ^ 2)| ≤
      C * t ^ (1 / 6 : ℝ) / t ^ 12 := by
  obtain ⟨B, hB⟩ := modD6_pert hD hp hp0 hR₃ hd hid₃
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
  have ht10 : t ≤ t ^ 12 := le_self_pow₀ ht1 (by norm_num)
  have hδ' : |Dt - Dq| ≤ |B| / t ^ 12 := hδ.trans (div_le_div_of_nonneg_right (le_abs_self _)
    (by positivity))
  have hδs : |B| / t ^ 12 ≤ 1 / 4 := by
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
  have hN : |v t - t * Vq ^ 6 * Dt ^ 3| ≤ B₂ / t ^ 11 := by
    have e : v t - t * Vq ^ 6 * Dt ^ 3 = (v t - t * q) + t * ((1 / t ^ 2) ^ 6 * R₄ (1 / t ^ 2)) +
        t * Vq ^ 6 * ((Dq - Dt) * (Dq ^ 2 + Dq * Dt + Dt ^ 2)) := by
      rw [← hid₄]; ring
    rw [e]
    have h1 : |v t - t * q| ≤ |C₀| / t ^ 11 :=
      hdt.trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
    have h2 : |t * ((1 / t ^ 2) ^ 6 * R₄ (1 / t ^ 2))| ≤ |CR| / t ^ 11 := by
      rw [abs_mul, abs_mul, abs_of_pos ht0, abs_of_pos (by positivity : (0 : ℝ) < (1 / t ^ 2) ^ 6)]
      rw [show t * ((1 / t ^ 2) ^ 6 * |R₄ (1 / t ^ 2)|) = |R₄ (1 / t ^ 2)| / t ^ 11 by field_simp]
      exact div_le_div_of_nonneg_right (hRt.trans (le_abs_self _)) (by positivity)
    have h3 : |t * Vq ^ 6 * ((Dq - Dt) * (Dq ^ 2 + Dq * Dt + Dt ^ 2))| ≤ 896 * |B| / t ^ 11 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos ht0, abs_of_pos (by positivity : (0 : ℝ) < Vq ^ 6),
        abs_sub_comm, abs_of_pos (by positivity : (0 : ℝ) < Dq ^ 2 + Dq * Dt + Dt ^ 2)]
      have hV6 : Vq ^ 6 ≤ 64 := by
        calc Vq ^ 6 ≤ 2 ^ 6 := pow_le_pow_left₀ (by linarith) hV2 6
          _ = 64 := by norm_num
      have hsq : Dq ^ 2 + Dq * Dt + Dt ^ 2 ≤ 14 := by nlinarith
      calc t * Vq ^ 6 * (|Dt - Dq| * (Dq ^ 2 + Dq * Dt + Dt ^ 2))
          ≤ t * 64 * (|B| / t ^ 12 * 14) := by gcongr
        _ = 896 * |B| / t ^ 11 := by field_simp; ring
    calc _ ≤ |v t - t * q| + |t * ((1 / t ^ 2) ^ 6 * R₄ (1 / t ^ 2))| +
          |t * Vq ^ 6 * ((Dq - Dt) * (Dq ^ 2 + Dq * Dt + Dt ^ 2))| := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          exact abs_add_le _ _
      _ ≤ |C₀| / t ^ 11 + |CR| / t ^ 11 + 896 * |B| / t ^ 11 := by gcongr
      _ = B₂ / t ^ 11 := by ring
  have hf6g6 : |v t / Dt ^ 3 - t * Vq ^ 6| ≤ 64 * B₂ / t ^ 11 := by
    have hD3 : (1 / 64 : ℝ) ≤ Dt ^ 3 := by
      calc (1 / 64 : ℝ) = (1 / 4) ^ 3 := by norm_num
        _ ≤ Dt ^ 3 := pow_le_pow_left₀ (by norm_num) hDt1 3
    rw [show v t / Dt ^ 3 - t * Vq ^ 6 = (v t - t * Vq ^ 6 * Dt ^ 3) / Dt ^ 3 by
      field_simp, abs_div, abs_of_pos (pow_pos (by linarith : (0 : ℝ) < Dt) 3),
      div_le_iff₀ (pow_pos (by linarith : (0 : ℝ) < Dt) 3)]
    calc |v t - t * Vq ^ 6 * Dt ^ 3| ≤ B₂ / t ^ 11 := hN
      _ = 64 * B₂ / t ^ 11 * (1 / 64) := by ring
      _ ≤ 64 * B₂ / t ^ 11 * Dt ^ 3 := by
          have : 0 ≤ B₂ := by positivity
          gcongr
  refine hb.trans ?_
  rw [show (6 : ℕ) - 1 = 5 by norm_num, div_le_iff₀ (by positivity)]
  calc |v t / Dt ^ 3 - t * Vq ^ 6| ≤ 64 * B₂ / t ^ 11 := hf6g6
    _ = 2048 * B₂ * A / t ^ 12 * (A / 2) ^ 5 := by
        rw [show 2048 * B₂ * A / t ^ 12 * (A / 2) ^ 5 = 64 * B₂ * A ^ 6 / t ^ 12 by ring, hA6]
        field_simp

/-- **The `W` step**: `v^{−1/6} E^{−1/2} = t^{−1/6} W_p(t^{−2}) + O(t^{−1/6−10})`. -/
theorem sixth_asymp_W6 {v D : ℝ → ℝ} {d₁ d₂ d₃ d₄ d₅ K C₀ : ℝ}
    (hD : ∀ᶠ t in atTop, |D t - modD6 d₁ d₂ d₃ d₄ d₅ (v t)| ≤ K / v t ^ 12)
    {p Dp Wp R₃ R₄ : ℝ → ℝ} (hp : Continuous p) (hp0 : p 0 = 1) (hDp : Continuous Dp)
    (hDp0 : Dp 0 = 1) (hWp : Continuous Wp) (hWp0 : Wp 0 = 1) (hR₃ : Continuous R₃)
    (hR₄ : Continuous R₄)
    (hd : ∀ᶠ t in atTop, |v t - t * p (1 / t ^ 2)| ≤ C₀ / t ^ 11)
    (hid₃ : ∀ s, p s ^ 10 * Dp s - (p s ^ 10 + d₁ * s * p s ^ 8 + d₂ * s ^ 2 * p s ^ 6 +
      d₃ * s ^ 3 * p s ^ 4 + d₄ * s ^ 4 * p s ^ 2 + d₅ * s ^ 5) = s ^ 6 * R₃ s)
    (hid₄ : ∀ s, 1 - p s * Dp s ^ 3 * Wp s ^ 6 = s ^ 6 * R₄ s) :
    ∃ C, ∀ᶠ t in atTop, |v t ^ (-(1 / 6) : ℝ) * D t ^ (-(1 / 2) : ℝ) -
      t ^ (-(1 / 6) : ℝ) * Wp (1 / t ^ 2)| ≤ C * t ^ (-(1 / 6) : ℝ) / t ^ 12 := by
  obtain ⟨B, hB⟩ := modD6_pert hD hp hp0 hR₃ hd hid₃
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
  have ht10 : t ≤ t ^ 12 := le_self_pow₀ ht1 (by norm_num)
  have ht9 : t ≤ t ^ 11 := le_self_pow₀ ht1 (by norm_num)
  have hδ' : |Dt - Dq| ≤ |B| / t ^ 12 := hδ.trans (div_le_div_of_nonneg_right (le_abs_self _)
    (by positivity))
  have hδs : |B| / t ^ 12 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg B, abs_nonneg C₀]
  have hDt1 : 1 / 4 ≤ Dt := by have := (abs_le.1 (hδ'.trans hδs)).1; linarith
  have hDt2 : Dt ≤ 9 / 4 := by have := (abs_le.1 (hδ'.trans hδs)).2; linarith
  have hv0 : 0 < v t := by linarith
  have h1 : |v t - t * q| ≤ |C₀| / t ^ 11 :=
    hdt.trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
  have hC1 : |C₀| / t ^ 11 ≤ 1 := by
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
  have hN : |t - v t * Dt ^ 3 * Wq ^ 6| ≤ B₂ / t ^ 11 := by
    have e : t - v t * Dt ^ 3 * Wq ^ 6 = t * ((1 / t ^ 2) ^ 6 * R₄ (1 / t ^ 2)) -
        (v t - t * q) * Dq ^ 3 * Wq ^ 6 - v t * Wq ^ 6 * ((Dt - Dq) * (Dt ^ 2 + Dt * Dq + Dq ^ 2)) := by
      rw [← hid₄]; ring
    rw [e]
    have hV6 : Wq ^ 6 ≤ 64 := by
      calc Wq ^ 6 ≤ 2 ^ 6 := pow_le_pow_left₀ (by linarith) hW2 6
        _ = 64 := by norm_num
    have hD3 : Dq ^ 3 ≤ 8 := by
      calc Dq ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (by linarith) hD2 3
        _ = 8 := by norm_num
    have e1 : |t * ((1 / t ^ 2) ^ 6 * R₄ (1 / t ^ 2))| ≤ |CR| / t ^ 11 := by
      rw [abs_mul, abs_mul, abs_of_pos ht0, abs_of_pos (by positivity : (0 : ℝ) < (1 / t ^ 2) ^ 6)]
      rw [show t * ((1 / t ^ 2) ^ 6 * |R₄ (1 / t ^ 2)|) = |R₄ (1 / t ^ 2)| / t ^ 11 by field_simp]
      exact div_le_div_of_nonneg_right (hRt.trans (le_abs_self _)) (by positivity)
    have e2 : |(v t - t * q) * Dq ^ 3 * Wq ^ 6| ≤ 512 * |C₀| / t ^ 11 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Dq ^ 3),
        abs_of_pos (by positivity : (0 : ℝ) < Wq ^ 6)]
      calc |v t - t * q| * Dq ^ 3 * Wq ^ 6 ≤ |C₀| / t ^ 11 * 8 * 64 := by gcongr
        _ = 512 * |C₀| / t ^ 11 := by ring
    have e3 : |v t * Wq ^ 6 * ((Dt - Dq) * (Dt ^ 2 + Dt * Dq + Dq ^ 2))| ≤ 2688 * |B| / t ^ 11 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hv0, abs_of_pos (by positivity : (0 : ℝ) < Wq ^ 6),
        abs_of_pos (by positivity : (0 : ℝ) < Dt ^ 2 + Dt * Dq + Dq ^ 2)]
      have hsq : Dt ^ 2 + Dt * Dq + Dq ^ 2 ≤ 14 := by nlinarith
      calc v t * Wq ^ 6 * (|Dt - Dq| * (Dt ^ 2 + Dt * Dq + Dq ^ 2))
          ≤ 3 * t * 64 * (|B| / t ^ 12 * 14) := by gcongr
        _ = 2688 * |B| / t ^ 11 := by field_simp; ring
    calc _ ≤ |t * ((1 / t ^ 2) ^ 6 * R₄ (1 / t ^ 2))| + |(v t - t * q) * Dq ^ 3 * Wq ^ 6| +
          |v t * Wq ^ 6 * ((Dt - Dq) * (Dt ^ 2 + Dt * Dq + Dq ^ 2))| := by
          refine (abs_sub _ _).trans ?_
          gcongr
          exact abs_sub _ _
      _ ≤ |CR| / t ^ 11 + 512 * |C₀| / t ^ 11 + 2688 * |B| / t ^ 11 := by gcongr
      _ = B₂ / t ^ 11 := by ring
  have hden : t ^ 2 / 256 ≤ t * (v t * Dt ^ 3) := by
    have hD3 : (1 / 64 : ℝ) ≤ Dt ^ 3 := by
      calc (1 / 64 : ℝ) = (1 / 4) ^ 3 := by norm_num
        _ ≤ Dt ^ 3 := pow_le_pow_left₀ (by norm_num) hDt1 3
    have : t / 4 * (1 / 64) ≤ v t * Dt ^ 3 := mul_le_mul hvt hD3 (by norm_num) hv0.le
    calc t ^ 2 / 256 = t * (t / 4 * (1 / 64)) := by ring
      _ ≤ t * (v t * Dt ^ 3) := mul_le_mul_of_nonneg_left this ht0.le
  have hf6g6 : |1 / (v t * Dt ^ 3) - 1 / t * Wq ^ 6| ≤ 256 * B₂ / t ^ 13 := by
    have hpos : 0 < t * (v t * Dt ^ 3) := by positivity
    rw [show 1 / (v t * Dt ^ 3) - 1 / t * Wq ^ 6 = (t - v t * Dt ^ 3 * Wq ^ 6) / (t * (v t * Dt ^ 3))
      by field_simp, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    calc |t - v t * Dt ^ 3 * Wq ^ 6| ≤ B₂ / t ^ 11 := hN
      _ = 256 * B₂ / t ^ 13 * (t ^ 2 / 256) := by field_simp
      _ ≤ 256 * B₂ / t ^ 13 * (t * (v t * Dt ^ 3)) := by
          have : 0 ≤ B₂ := by positivity
          gcongr
  refine hb.trans ?_
  rw [show (6 : ℕ) - 1 = 5 by norm_num, div_le_iff₀ (by positivity)]
  calc |1 / (v t * Dt ^ 3) - 1 / t * Wq ^ 6| ≤ 256 * B₂ / t ^ 13 := hf6g6
    _ = 8192 * B₂ * (1 / A) / t ^ 12 * (1 / (2 * A)) ^ 5 := by
        have e1 : (1 / (2 * A)) ^ 5 = 1 / (32 * A ^ 5) := by
          rw [div_pow, one_pow, mul_pow]; norm_num
        have e2 : 8192 * B₂ * (1 / A) / t ^ 12 * (1 / (32 * A ^ 5)) = 256 * B₂ / (t ^ 12 * A ^ 6) := by
          ring
        rw [e1, e2, hA6, ← pow_succ]


/-! ### `T(t)` and `V(t)` through `t^{−10}` -/

/-- `t = G₆(v) + O(v^{−11})` for `θ`. -/
theorem airyThetaV6_err : ∀ᶠ t in atTop, |t - phaseG6 (-(5 / 32)) (1105 / 6144)
    (-(82825 / 65536)) (1282031525 / 58720256) (-(1683480621875 / 2415919104))
      ((-airyThetaX t) ^ (3 / 2 : ℝ))| ≤
      airyThetaCoeff 5 / ((-airyThetaX t) ^ (3 / 2 : ℝ)) ^ 11 := by
  filter_upwards [eventually_ge_atTop 0] with t ht
  obtain ⟨hx, hθ⟩ := airyThetaX_spec ht
  set x := airyThetaX t
  set v := (-x) ^ (3 / 2 : ℝ) with hv
  have hx' : 0 < -x := by linarith
  have hv0 : 0 < v := by positivity
  have hv2 : v ^ 2 = (-x) ^ 3 := neg_rpow_three_halves_sq hx.le
  have h3 : x ^ 3 = -v ^ 2 := by rw [hv2]; ring
  have h := dlmf_9_8_22_bound hx 5
  obtain ⟨c0, c1, c2, c3⟩ := airyThetaCoeff_vals
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c0, c1, c2, c3,
    airyThetaCoeff_four] at h
  have e3 : x ^ (3 * (0 + 1)) = -v ^ 2 := by simpa using h3
  have e6 : x ^ (3 * (1 + 1)) = v ^ 4 := by
    rw [show 3 * (1 + 1) = 3 * 2 by norm_num, pow_mul, h3]; ring
  have e9 : x ^ (3 * (2 + 1)) = -v ^ 6 := by
    rw [show 3 * (2 + 1) = 3 * 3 by norm_num, pow_mul, h3]; ring
  have e12 : x ^ (3 * (3 + 1)) = v ^ 8 := by
    rw [show 3 * (3 + 1) = 3 * 4 by norm_num, pow_mul, h3]; ring
  have e15 : x ^ (3 * (4 + 1)) = -v ^ 10 := by
    rw [show 3 * (4 + 1) = 3 * 5 by norm_num, pow_mul, h3]; ring
  have e18 : (-x) ^ (3 * (5 + 1)) = v ^ 12 := by
    rw [show 3 * (5 + 1) = 3 * 6 by norm_num, pow_mul, ← hv2]; ring
  rw [e3, e6, e9, e12, e15, e18, ← hv, hθ] at h
  have hG : 2 / 3 * v * (1 + (5 / 32 / -v ^ 2 + 1105 / 6144 / v ^ 4 + 82825 / 65536 / -v ^ 6 +
      1282031525 / 58720256 / v ^ 8 + 1683480621875 / 2415919104 / -v ^ 10)) =
      2 / 3 * phaseG6 (-(5 / 32)) (1105 / 6144) (-(82825 / 65536)) (1282031525 / 58720256)
        (-(1683480621875 / 2415919104)) v := by
    unfold phaseG6 phaseG; field_simp; ring
  rw [hG] at h
  have hc : 2 / 3 * v * airyThetaCoeff 5 / v ^ 12 = 2 / 3 * (airyThetaCoeff 5 / v ^ 11) := by
    field_simp
  rw [hc] at h
  obtain ⟨h1, h2⟩ := h
  rw [abs_le]
  constructor <;> nlinarith

/-- `x(t) = −T(t) + O(t^{2/3−12})`. -/
theorem airyThetaX_asymp6 : ∃ C, ∀ᶠ t in atTop,
    |airyThetaX t + t ^ (2 / 3 : ℝ) * zeroT6 (1 / t ^ 2)| ≤ C * t ^ (2 / 3 : ℝ) / t ^ 12 := by
  have hp : Continuous zeroPTheta6 := by unfold zeroPTheta6; fun_prop
  have hR : Continuous zeroRTheta6 := by unfold zeroRTheta6; fun_prop
  have hR2 : Continuous zeroR2Theta6 := by unfold zeroR2Theta6; fun_prop
  have hT : Continuous zeroT6 := by unfold zeroT6; fun_prop
  obtain ⟨C₀, hC₀⟩ := inv_asymp6 tendsto_airyThetaV airyThetaV6_err hp (by simp [zeroPTheta6]) hR
    zeroPTheta6_id
  obtain ⟨C, hC⟩ := twothirds_asymp6 tendsto_airyThetaV hp (by simp [zeroPTheta6]) hT
    (by simp [zeroT6]) hR2 zeroT6_id hC₀
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 0] with t h ht
  rw [neg_rpow_three_halves_two_thirds (airyThetaX_spec ht).1.le] at h
  rw [show airyThetaX t + t ^ (2 / 3 : ℝ) * zeroT6 (1 / t ^ 2) =
    -(-airyThetaX t - t ^ (2 / 3 : ℝ) * zeroT6 (1 / t ^ 2)) by ring, abs_neg]
  exact h

/-- **DLMF 9.9.6 through `t^{−10}`**: `a_k = −T((3π/8)(4k − 1))` with `T(t) = t^{2/3}(1 + (5/48)t^{−2}
− (5/36)t^{−4} + (77125/82944)t^{−6} − (108056875/6967296)t^{−8} + (162375596875/334430208)t^{−10}
+ O(t^{−12}))` (9.9.18). -/
theorem dlmf_9_9_6_t10 : ∃ C, ∀ᶠ k : ℕ in atTop,
    |airyZeroA k + (3 / 8 * π * (4 * k - 1)) ^ (2 / 3 : ℝ) *
      zeroT6 (1 / (3 / 8 * π * (4 * k - 1)) ^ 2)| ≤
        C * (3 / 8 * π * (4 * k - 1)) ^ (2 / 3 : ℝ) / (3 / 8 * π * (4 * k - 1)) ^ 12 := by
  obtain ⟨C, hC⟩ := airyThetaX_asymp6
  refine ⟨C, ?_⟩
  filter_upwards [(tendsto_zero_t 1).eventually hC] with k h
  have e : airyZeroA k = airyThetaX (3 / 8 * π * (4 * k - 1)) := by
    rw [airyZeroA, airyThetaX]; congr 1; ring
  rw [e]; exact h

/-- **DLMF 9.9.10 through `t^{−10}`**: `b_k = −T((3π/8)(4k − 3))`. -/
theorem dlmf_9_9_10_t10 : ∃ C, ∀ᶠ k : ℕ in atTop,
    |airyZeroB k + (3 / 8 * π * (4 * k - 3)) ^ (2 / 3 : ℝ) *
      zeroT6 (1 / (3 / 8 * π * (4 * k - 3)) ^ 2)| ≤
        C * (3 / 8 * π * (4 * k - 3)) ^ (2 / 3 : ℝ) / (3 / 8 * π * (4 * k - 3)) ^ 12 := by
  obtain ⟨C, hC⟩ := airyThetaX_asymp6
  refine ⟨C, ?_⟩
  filter_upwards [(tendsto_zero_t 3).eventually hC] with k h
  have e : airyZeroB k = airyThetaX (3 / 8 * π * (4 * k - 3)) := by
    rw [airyZeroB, airyThetaX]; congr 1; ring
  rw [e]; exact h

theorem airyThetaD6_err : ∀ᶠ t in atTop, |airyThetaD' t - modD6 (-(5 / 32)) (1155 / 2048)
    (-(425425 / 65536)) (1301375075 / 8388608) (-(1698294472875 / 268435456))
      ((-airyThetaX t) ^ (3 / 2 : ℝ))| ≤
      airyMCoeff 6 / ((-airyThetaX t) ^ (3 / 2 : ℝ)) ^ 12 := by
  filter_upwards [eventually_ge_atTop 0] with t ht
  obtain ⟨hx, -⟩ := airyThetaX_spec ht
  set x := airyThetaX t
  set v := (-x) ^ (3 / 2 : ℝ) with hv
  have hx' : 0 < -x := by linarith
  have hv0 : 0 < v := by positivity
  have hv2 : v ^ 2 = (-x) ^ 3 := neg_rpow_three_halves_sq hx.le
  have h3 : x ^ 3 = -v ^ 2 := by rw [hv2]; ring
  have h := dlmf_9_8_20 hx 6
  obtain ⟨m0, m1, m2, m3, m4⟩ := airyMCoeff_vals
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, m0, m1, m2, m3,
    m4, airyMCoeff_five] at h
  have e3 : x ^ (3 * 1) = -v ^ 2 := by simpa using h3
  have e6 : x ^ (3 * 2) = v ^ 4 := by rw [pow_mul, h3]; ring
  have e9 : x ^ (3 * 3) = -v ^ 6 := by rw [pow_mul, h3]; ring
  have e12 : x ^ (3 * 4) = v ^ 8 := by rw [pow_mul, h3]; ring
  have e15 : x ^ (3 * 5) = -v ^ 10 := by rw [pow_mul, h3]; ring
  have e18 : (-x) ^ (3 * 6) = v ^ 12 := by rw [pow_mul, ← hv2]; ring
  rw [e3, e6, e9, e12, e15, e18] at h
  simp only [mul_zero, pow_zero, div_one] at h
  have hs : 0 < Real.sqrt (-x) := Real.sqrt_pos.2 hx'
  have hπs : 0 < π * Real.sqrt (-x) := by positivity
  set S := 1 + 5 / 32 / -v ^ 2 + 1155 / 2048 / v ^ 4 + 425425 / 65536 / -v ^ 6 +
    1301375075 / 8388608 / v ^ 8 + 1698294472875 / 268435456 / -v ^ 10 with hS
  have hmod : modD6 (-(5 / 32)) (1155 / 2048) (-(425425 / 65536)) (1301375075 / 8388608)
      (-(1698294472875 / 268435456)) v = S := by
    unfold modD6 modD; rw [hS]; ring
  have hD : airyThetaD' t = π * Real.sqrt (-x) * airyM x ^ 2 := by unfold airyThetaD'; ring
  rw [hD, hmod]
  have e : π * Real.sqrt (-x) * airyM x ^ 2 - S =
      π * Real.sqrt (-x) * ((-1) ^ 6 * (airyM x ^ 2 - 1 / (π * Real.sqrt (-x)) * S)) := by
    field_simp
  rw [e, abs_mul, abs_of_pos hπs, abs_of_nonneg h.1]
  calc π * Real.sqrt (-x) * ((-1) ^ 6 * (airyM x ^ 2 - 1 / (π * Real.sqrt (-x)) * S))
      ≤ π * Real.sqrt (-x) * (1 / (π * Real.sqrt (-x)) * (airyMCoeff 6 / v ^ 12)) :=
        mul_le_mul_of_nonneg_left h.2 hπs.le
    _ = airyMCoeff 6 / v ^ 12 := by field_simp

/-- `1/(πM(x(t))) = π^{−1/2} t^{1/6} V(t) + O(t^{1/6−12})`. -/
theorem airyThetaX_V_asymp6 : ∃ C, ∀ᶠ t in atTop,
    |1 / (π * airyM (airyThetaX t)) - π ^ (-(1 / 2) : ℝ) * t ^ (1 / 6 : ℝ) * zeroV6 (1 / t ^ 2)| ≤
      C * t ^ (1 / 6 : ℝ) / t ^ 12 := by
  have hp : Continuous zeroPTheta6 := by unfold zeroPTheta6; fun_prop
  have hR : Continuous zeroRTheta6 := by unfold zeroRTheta6; fun_prop
  have hDp : Continuous zeroDTheta6 := by unfold zeroDTheta6; fun_prop
  have hV : Continuous zeroV6 := by unfold zeroV6; fun_prop
  have hR3 : Continuous zeroR3Theta6 := by unfold zeroR3Theta6; fun_prop
  have hR4 : Continuous zeroR4Theta6 := by unfold zeroR4Theta6; fun_prop
  obtain ⟨C₀, hC₀⟩ := inv_asymp6 tendsto_airyThetaV airyThetaV6_err hp (by simp [zeroPTheta6]) hR
    zeroPTheta6_id
  obtain ⟨C, hC⟩ := sixth_asymp_V6 airyThetaD6_err hp (by simp [zeroPTheta6]) hDp
    (by simp [zeroDTheta6]) hV (by simp [zeroV6]) hR3 hR4 hC₀ zeroDTheta6_id zeroV6_id
  refine ⟨π ^ (-(1 / 2) : ℝ) * C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 0] with t h ht
  have hx := (airyThetaX_spec ht).1
  rw [inv_pi_airyM_eq hx]
  have hπ : 0 < π ^ (-(1 / 2) : ℝ) := by positivity
  rw [show π ^ (-(1 / 2) : ℝ) * (((-airyThetaX t) ^ (3 / 2 : ℝ)) ^ (1 / 6 : ℝ) *
      (π * airyM (airyThetaX t) ^ 2 * Real.sqrt (-airyThetaX t)) ^ (-(1 / 2) : ℝ)) -
      π ^ (-(1 / 2) : ℝ) * t ^ (1 / 6 : ℝ) * zeroV6 (1 / t ^ 2) =
      π ^ (-(1 / 2) : ℝ) * (((-airyThetaX t) ^ (3 / 2 : ℝ)) ^ (1 / 6 : ℝ) *
      airyThetaD' t ^ (-(1 / 2) : ℝ) - t ^ (1 / 6 : ℝ) * zeroV6 (1 / t ^ 2)) by
    unfold airyThetaD'; ring, abs_mul, abs_of_pos hπ]
  calc _ ≤ π ^ (-(1 / 2) : ℝ) * (C * t ^ (1 / 6 : ℝ) / t ^ 12) := by gcongr
    _ = _ := by ring

/-- **DLMF 9.9.7 through `t^{−10}`**: `Ai′(a_k) = (−1)^{k−1} V((3π/8)(4k − 1))` with `V(t) =
π^{−1/2} t^{1/6}(1 + (5/48)t^{−2} − (1525/4608)t^{−4} + (2397875/663552)t^{−6}
− (74898940625/891813888)t^{−8} + (144198303734375/42807066624)t^{−10} + O(t^{−12}))` (9.9.20). -/
theorem dlmf_9_9_7_t10 : ∃ C, ∀ᶠ k : ℕ in atTop,
    |Airy.AiD (airyZeroA k) - (-1) ^ (k - 1) * (π ^ (-(1 / 2) : ℝ) *
      (3 / 8 * π * (4 * k - 1)) ^ (1 / 6 : ℝ) * zeroV6 (1 / (3 / 8 * π * (4 * k - 1)) ^ 2))| ≤
        C * (3 / 8 * π * (4 * k - 1)) ^ (1 / 6 : ℝ) / (3 / 8 * π * (4 * k - 1)) ^ 12 := by
  obtain ⟨C, hC⟩ := airyThetaX_V_asymp6
  refine ⟨C, ?_⟩
  filter_upwards [(tendsto_zero_t 1).eventually hC, eventually_ge_atTop 1] with k h hk
  have e : airyZeroA k = airyThetaX (3 / 8 * π * (4 * k - 1)) := by
    rw [airyZeroA, airyThetaX]; congr 1; ring
  rw [(dlmf_9_9_3 hk).1, e, div_eq_mul_one_div, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]
  exact h

/-- **DLMF 9.9.11 through `t^{−10}`**: `Bi′(b_k) = (−1)^{k−1} V((3π/8)(4k − 3))`. -/
theorem dlmf_9_9_11_t10 : ∃ C, ∀ᶠ k : ℕ in atTop,
    |Airy.BiD (airyZeroB k) - (-1) ^ (k - 1) * (π ^ (-(1 / 2) : ℝ) *
      (3 / 8 * π * (4 * k - 3)) ^ (1 / 6 : ℝ) * zeroV6 (1 / (3 / 8 * π * (4 * k - 3)) ^ 2))| ≤
        C * (3 / 8 * π * (4 * k - 3)) ^ (1 / 6 : ℝ) / (3 / 8 * π * (4 * k - 3)) ^ 12 := by
  obtain ⟨C, hC⟩ := airyThetaX_V_asymp6
  refine ⟨C, ?_⟩
  filter_upwards [(tendsto_zero_t 3).eventually hC, eventually_ge_atTop 1] with k h hk
  have e : airyZeroB k = airyThetaX (3 / 8 * π * (4 * k - 3)) := by
    rw [airyZeroB, airyThetaX]; congr 1; ring
  rw [(dlmf_9_9_3 hk).2, e, div_eq_mul_one_div, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]
  exact h

/-! ### `U(t)` and `W(t)` through `t^{−10}` -/

/-- `t = G₆(v) + O(v^{−11})` for `ϕ`. -/
theorem airyPhiV6_err : ∀ᶠ t in atTop, |t - phaseG6 (7 / 32) (-(1463 / 6144)) (495271 / 327680)
    (-(206530429 / 8388608)) (1838183317201 / 2415919104) ((-airyPhiX t) ^ (3 / 2 : ℝ))| ≤
      -airyPhiCoeff 5 / ((-airyPhiX t) ^ (3 / 2 : ℝ)) ^ 11 := by
  filter_upwards [eventually_ge_atTop 1] with t ht
  obtain ⟨hx, hϕ⟩ := airyPhiX_spec ht
  set x := airyPhiX t
  set v := (-x) ^ (3 / 2 : ℝ) with hv
  have hx' : 0 < -x := by linarith
  have hv0 : 0 < v := by positivity
  have hv2 : v ^ 2 = (-x) ^ 3 := neg_rpow_three_halves_sq hx.le
  have h3 : x ^ 3 = -v ^ 2 := by rw [hv2]; ring
  have h := dlmf_9_8_23_bound hx 5
  obtain ⟨c0, c1, c2, c3⟩ := airyPhiCoeff_vals
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c0, c1, c2, c3,
    airyPhiCoeff_four] at h
  have e3 : x ^ (3 * (0 + 1)) = -v ^ 2 := by simpa using h3
  have e6 : x ^ (3 * (1 + 1)) = v ^ 4 := by
    rw [show 3 * (1 + 1) = 3 * 2 by norm_num, pow_mul, h3]; ring
  have e9 : x ^ (3 * (2 + 1)) = -v ^ 6 := by
    rw [show 3 * (2 + 1) = 3 * 3 by norm_num, pow_mul, h3]; ring
  have e12 : x ^ (3 * (3 + 1)) = v ^ 8 := by
    rw [show 3 * (3 + 1) = 3 * 4 by norm_num, pow_mul, h3]; ring
  have e15 : x ^ (3 * (4 + 1)) = -v ^ 10 := by
    rw [show 3 * (4 + 1) = 3 * 5 by norm_num, pow_mul, h3]; ring
  have e18 : (-x) ^ (3 * (5 + 1)) = v ^ 12 := by
    rw [show 3 * (5 + 1) = 3 * 6 by norm_num, pow_mul, ← hv2]; ring
  rw [e3, e6, e9, e12, e15, e18, ← hv, hϕ] at h
  have hG : 2 / 3 * v * (1 + (-(7 / 32) / -v ^ 2 + -(1463 / 6144) / v ^ 4 +
      -(495271 / 327680) / -v ^ 6 + -(206530429 / 8388608) / v ^ 8 +
      -(1838183317201 / 2415919104) / -v ^ 10)) =
      2 / 3 * phaseG6 (7 / 32) (-(1463 / 6144)) (495271 / 327680) (-(206530429 / 8388608))
        (1838183317201 / 2415919104) v := by
    unfold phaseG6 phaseG; field_simp; ring
  rw [hG] at h
  have hc : 2 / 3 * v * -airyPhiCoeff 5 / v ^ 12 = 2 / 3 * (-airyPhiCoeff 5 / v ^ 11) := by
    field_simp
  rw [hc] at h
  obtain ⟨h1, h2⟩ := h
  rw [abs_le]
  constructor <;> nlinarith

/-- `x(t) = −U(t) + O(t^{2/3−12})`. -/
theorem airyPhiX_asymp6 : ∃ C, ∀ᶠ t in atTop,
    |airyPhiX t + t ^ (2 / 3 : ℝ) * zeroU6 (1 / t ^ 2)| ≤ C * t ^ (2 / 3 : ℝ) / t ^ 12 := by
  have hp : Continuous zeroPPhi6 := by unfold zeroPPhi6; fun_prop
  have hR : Continuous zeroRPhi6 := by unfold zeroRPhi6; fun_prop
  have hR2 : Continuous zeroR2Phi6 := by unfold zeroR2Phi6; fun_prop
  have hU : Continuous zeroU6 := by unfold zeroU6; fun_prop
  obtain ⟨C₀, hC₀⟩ := inv_asymp6 tendsto_airyPhiV airyPhiV6_err hp (by simp [zeroPPhi6]) hR
    zeroPPhi6_id
  obtain ⟨C, hC⟩ := twothirds_asymp6 tendsto_airyPhiV hp (by simp [zeroPPhi6]) hU
    (by simp [zeroU6]) hR2 zeroU6_id hC₀
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with t h ht
  rw [neg_rpow_three_halves_two_thirds (airyPhiX_spec ht).1.le] at h
  rw [show airyPhiX t + t ^ (2 / 3 : ℝ) * zeroU6 (1 / t ^ 2) =
    -(-airyPhiX t - t ^ (2 / 3 : ℝ) * zeroU6 (1 / t ^ 2)) by ring, abs_neg]
  exact h

/-- **DLMF 9.9.8 through `t^{−10}`**: `a′_k = −U((3π/8)(4k − 3))` with `U(t) = t^{2/3}(1 − (7/48)t^{−2}
+ (35/288)t^{−4} − (181223/207360)t^{−6} + (18683371/1244160)t^{−8} − (91145884361/191102976)t^{−10}
+ O(t^{−12}))` (9.9.19). -/
theorem dlmf_9_9_8_t10 : ∃ C, ∀ᶠ k : ℕ in atTop,
    |airyZeroAD k + (3 / 8 * π * (4 * k - 3)) ^ (2 / 3 : ℝ) *
      zeroU6 (1 / (3 / 8 * π * (4 * k - 3)) ^ 2)| ≤
        C * (3 / 8 * π * (4 * k - 3)) ^ (2 / 3 : ℝ) / (3 / 8 * π * (4 * k - 3)) ^ 12 := by
  obtain ⟨C, hC⟩ := airyPhiX_asymp6
  refine ⟨C, ?_⟩
  filter_upwards [(tendsto_zero_t 3).eventually hC] with k h
  have e : airyZeroAD k = airyPhiX (3 / 8 * π * (4 * k - 3)) := by
    rw [airyZeroAD, airyPhiX]; congr 1; ring
  rw [e]; exact h

/-- **DLMF 9.9.12 through `t^{−10}`**: `b′_k = −U((3π/8)(4k − 1))`. -/
theorem dlmf_9_9_12_t10 : ∃ C, ∀ᶠ k : ℕ in atTop,
    |airyZeroBD k + (3 / 8 * π * (4 * k - 1)) ^ (2 / 3 : ℝ) *
      zeroU6 (1 / (3 / 8 * π * (4 * k - 1)) ^ 2)| ≤
        C * (3 / 8 * π * (4 * k - 1)) ^ (2 / 3 : ℝ) / (3 / 8 * π * (4 * k - 1)) ^ 12 := by
  obtain ⟨C, hC⟩ := airyPhiX_asymp6
  refine ⟨C, ?_⟩
  filter_upwards [(tendsto_zero_t 1).eventually hC] with k h
  have e : airyZeroBD k = airyPhiX (3 / 8 * π * (4 * k - 1)) := by
    rw [airyZeroBD, airyPhiX]; congr 1; ring
  rw [e]; exact h

theorem airyPhiE6_err : ∀ᶠ t in atTop, |airyPhiE t - modD6 (7 / 32) (-(1365 / 2048))
    (475475 / 65536) (-(1414538125 / 8388608)) (1815418229625 / 268435456)
      ((-airyPhiX t) ^ (3 / 2 : ℝ))| ≤
      airyMCoeff 6 * (37 / 35) / ((-airyPhiX t) ^ (3 / 2 : ℝ)) ^ 12 := by
  filter_upwards [eventually_ge_atTop 1] with t ht
  obtain ⟨hx, -⟩ := airyPhiX_spec ht
  set x := airyPhiX t
  set v := (-x) ^ (3 / 2 : ℝ) with hv
  have hx' : 0 < -x := by linarith
  have hv0 : 0 < v := by positivity
  have hv2 : v ^ 2 = (-x) ^ 3 := neg_rpow_three_halves_sq hx.le
  have h3 : x ^ 3 = -v ^ 2 := by rw [hv2]; ring
  have h := dlmf_9_8_21 hx (n := 6) (by norm_num)
  obtain ⟨m0, m1, m2, m3, m4⟩ := airyMCoeff_vals
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, m0, m1, m2, m3,
    m4, airyMCoeff_five] at h
  have e3 : x ^ (3 * 1) = -v ^ 2 := by simpa using h3
  have e6 : x ^ (3 * 2) = v ^ 4 := by rw [pow_mul, h3]; ring
  have e9 : x ^ (3 * 3) = -v ^ 6 := by rw [pow_mul, h3]; ring
  have e12 : x ^ (3 * 4) = v ^ 8 := by rw [pow_mul, h3]; ring
  have e15 : x ^ (3 * 5) = -v ^ 10 := by rw [pow_mul, h3]; ring
  have e18 : (-x) ^ (3 * 6) = v ^ 12 := by rw [pow_mul, ← hv2]; ring
  rw [e3, e6, e9, e12, e15, e18] at h
  norm_num at h
  set S := 1 + 7 / 32 / v ^ 2 + -(1365 / 2048) / v ^ 4 + 475475 / 65536 / v ^ 6 +
    -(1414538125 / 8388608) / v ^ 8 + 1815418229625 / 268435456 / v ^ 10 with hS
  have hmod : modD6 (7 / 32) (-(1365 / 2048)) (475475 / 65536) (-(1414538125 / 8388608))
      (1815418229625 / 268435456) v = S := by
    unfold modD6 modD; rw [hS]
  have hs : 0 < Real.sqrt (-x) := Real.sqrt_pos.2 hx'
  have hk : 0 < Real.sqrt (-x) / π := by positivity
  obtain ⟨h1, h2⟩ := h
  have hE : airyPhiE t = airyN x ^ 2 / (Real.sqrt (-x) / π) := by
    change π * airyN x ^ 2 / Real.sqrt (-x) = _; field_simp
  rw [hmod, hE]
  have l1 : airyN x ^ 2 / (Real.sqrt (-x) / π) ≤ S := by
    rw [div_le_iff₀ hk]; linarith
  have l2 : S ≤ airyMCoeff 6 * (37 / 35) / v ^ 12 + airyN x ^ 2 / (Real.sqrt (-x) / π) := by
    have e : airyMCoeff 6 * (37 / 35) / v ^ 12 + airyN x ^ 2 / (Real.sqrt (-x) / π) =
        (Real.sqrt (-x) / π * (airyMCoeff 6 * (37 / 35) / v ^ 12) + airyN x ^ 2) /
          (Real.sqrt (-x) / π) := by field_simp
    rw [e, le_div_iff₀ hk]; linarith
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- `1/(πN(x(t))) = π^{−1/2} t^{−1/6} W(t) + O(t^{−1/6−12})`. -/
theorem airyPhiX_W_asymp6 : ∃ C, ∀ᶠ t in atTop,
    |1 / (π * airyN (airyPhiX t)) - π ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 6) : ℝ) *
      zeroW6 (1 / t ^ 2)| ≤ C * t ^ (-(1 / 6) : ℝ) / t ^ 12 := by
  have hp : Continuous zeroPPhi6 := by unfold zeroPPhi6; fun_prop
  have hR : Continuous zeroRPhi6 := by unfold zeroRPhi6; fun_prop
  have hEp : Continuous zeroEPhi6 := by unfold zeroEPhi6; fun_prop
  have hW : Continuous zeroW6 := by unfold zeroW6; fun_prop
  have hR3 : Continuous zeroR3Phi6 := by unfold zeroR3Phi6; fun_prop
  have hR4 : Continuous zeroR4Phi6 := by unfold zeroR4Phi6; fun_prop
  obtain ⟨C₀, hC₀⟩ := inv_asymp6 tendsto_airyPhiV airyPhiV6_err hp (by simp [zeroPPhi6]) hR
    zeroPPhi6_id
  obtain ⟨C, hC⟩ := sixth_asymp_W6 airyPhiE6_err hp (by simp [zeroPPhi6]) hEp
    (by simp [zeroEPhi6]) hW (by simp [zeroW6]) hR3 hR4 hC₀ zeroEPhi6_id zeroW6_id
  refine ⟨π ^ (-(1 / 2) : ℝ) * C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with t h ht
  have hx := (airyPhiX_spec ht).1
  rw [inv_pi_airyN_eq hx]
  have hπ : 0 < π ^ (-(1 / 2) : ℝ) := by positivity
  rw [show π ^ (-(1 / 2) : ℝ) * (((-airyPhiX t) ^ (3 / 2 : ℝ)) ^ (-(1 / 6) : ℝ) *
      (π * airyN (airyPhiX t) ^ 2 / Real.sqrt (-airyPhiX t)) ^ (-(1 / 2) : ℝ)) -
      π ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 6) : ℝ) * zeroW6 (1 / t ^ 2) =
      π ^ (-(1 / 2) : ℝ) * (((-airyPhiX t) ^ (3 / 2 : ℝ)) ^ (-(1 / 6) : ℝ) *
      airyPhiE t ^ (-(1 / 2) : ℝ) - t ^ (-(1 / 6) : ℝ) * zeroW6 (1 / t ^ 2)) by
    unfold airyPhiE; ring, abs_mul, abs_of_pos hπ]
  calc _ ≤ π ^ (-(1 / 2) : ℝ) * (C * t ^ (-(1 / 6) : ℝ) / t ^ 12) := by gcongr
    _ = _ := by ring

/-- **DLMF 9.9.9 through `t^{−10}`**: `Ai(a′_k) = (−1)^{k−1} W((3π/8)(4k − 3))` with `W(t) =
π^{−1/2} t^{−1/6}(1 − (7/96)t^{−2} + (1673/6144)t^{−4} − (84394709/26542080)t^{−6}
+ (780277135421/10192158720)t^{−8} − (204449051051945/65229815808)t^{−10} + O(t^{−12}))`
(9.9.21). -/
theorem dlmf_9_9_9_t10 : ∃ C, ∀ᶠ k : ℕ in atTop,
    |Airy.Ai (airyZeroAD k) - (-1) ^ (k - 1) * (π ^ (-(1 / 2) : ℝ) *
      (3 / 8 * π * (4 * k - 3)) ^ (-(1 / 6) : ℝ) * zeroW6 (1 / (3 / 8 * π * (4 * k - 3)) ^ 2))| ≤
        C * (3 / 8 * π * (4 * k - 3)) ^ (-(1 / 6) : ℝ) / (3 / 8 * π * (4 * k - 3)) ^ 12 := by
  obtain ⟨C, hC⟩ := airyPhiX_W_asymp6
  refine ⟨C, ?_⟩
  filter_upwards [(tendsto_zero_t 3).eventually hC, eventually_ge_atTop 1] with k h hk
  have e : airyZeroAD k = airyPhiX (3 / 8 * π * (4 * k - 3)) := by
    rw [airyZeroAD, airyPhiX]; congr 1; ring
  rw [(dlmf_9_9_4 hk).1, e, div_eq_mul_one_div, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]
  exact h

/-- **DLMF 9.9.13 through `t^{−10}`**: `Bi(b′_k) = (−1)^k W((3π/8)(4k − 1))`. -/
theorem dlmf_9_9_13_t10 : ∃ C, ∀ᶠ k : ℕ in atTop,
    |Airy.Bi (airyZeroBD k) - (-1) ^ k * (π ^ (-(1 / 2) : ℝ) *
      (3 / 8 * π * (4 * k - 1)) ^ (-(1 / 6) : ℝ) * zeroW6 (1 / (3 / 8 * π * (4 * k - 1)) ^ 2))| ≤
        C * (3 / 8 * π * (4 * k - 1)) ^ (-(1 / 6) : ℝ) / (3 / 8 * π * (4 * k - 1)) ^ 12 := by
  obtain ⟨C, hC⟩ := airyPhiX_W_asymp6
  refine ⟨C, ?_⟩
  filter_upwards [(tendsto_zero_t 1).eventually hC, eventually_ge_atTop 1] with k h hk
  have e : airyZeroBD k = airyPhiX (3 / 8 * π * (4 * k - 1)) := by
    rw [airyZeroBD, airyPhiX]; congr 1; ring
  rw [(dlmf_9_9_4 hk).2, e, div_eq_mul_one_div, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]
  exact h

end Azurite.DLMF
