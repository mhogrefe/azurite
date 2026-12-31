/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter11.Section11TransReal

@[expose] public section

/-!
# `𝐀_{−ν}(ν)`, `𝐀_{−ν}′(ν)` in the sector `|ph ν| ≤ 2π − δ`

Boundedness of `angT0`, `angT1` on single rays `ph ν = −b`, `b ∈ [0, 2π) ∖ {½π, π}` (`angT_ray`), by a path `0 → q → p → p + ∞` with
`H(t) = ℜ(e^{−ib}(sinh t − t)) ≥ 0`, `H(p + x) ≥ cx` (`exists_transPath`), and interpolation (`angT_expansion`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate Nat

namespace Azurite.DLMF

/-- `ℜ(e^{−ib}(sinh t − t))`. -/
noncomputable def transH (b : ℝ) (t : ℂ) : ℝ := (Real.sinh t.re * Real.cos t.im - t.re) * Real.cos b + (Real.cosh t.re * Real.sin t.im - t.im) * Real.sin b

/-- `|e^{−(−ν+ε)t − ν sinh t}| = e^{−|ν|H(t) − ε ℜt}`, `ph ν = −b`. -/
theorem norm_angerInt_trans {b : ℝ} {L : ℂ} (him : L.im = -b) (ε : ℝ) (t : ℂ) :
    ‖angerInt (-cexp L + ε) (cexp L) t‖ = Real.exp (-(Real.exp L.re * transH b t) - ε * t.re) := by
  have h1 := norm_angerInt_eq (-1) (-1) L t.re t.im
  rw [re_add_im, show ((-1 : ℝ) : ℂ) * cexp L = -cexp L by push_cast; ring, show ((-1 : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) * cexp L = cexp L by push_cast; ring, him,
    Real.cos_neg, Real.sin_neg] at h1
  have h2 : angerInt (-cexp L + ε) (cexp L) t = angerInt (-cexp L) (cexp L) t * cexp (-(ε * t)) := by
    rw [angerInt, angerInt, ← Complex.exp_add]; congr 1; ring
  rw [h2, norm_mul, h1, Complex.norm_exp, ← Real.exp_add]
  congr 1
  rw [neg_re, re_ofReal_mul, transH]; ring

/-- Boundedness from a path. -/
theorem angerAL_trans_bound {b c Y : ℝ} (hbY : |b| ≤ Y) {q p : ℂ} (hc : 0 < c) (hp : 0 ≤ p.re) (hy : |-b + p.im| < π / 2) (h1 : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ transH b (u * q))
    (h2 : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ transH b (q + u * (p - q))) (h3 : ∀ x : ℝ, 0 ≤ x → c * x ≤ transH b (p + x)) :
    ∃ K : ℝ, ∀ (L : ℂ) (ε : ℝ), |ε| ≤ 1 → 0 ≤ L.re → L.im = -b → ‖angerAL (-cexp L + ε) L‖ ≤ K := by
  have hY : 0 ≤ Y := (abs_nonneg b).trans hbY
  obtain ⟨A, B, hA, hB, hg⟩ := exists_angerAL_shift_growth hY
  set M := |q.re| + |(p - q).re| with hM
  have hM0 : 0 ≤ M := by positivity
  set E := Real.exp M with hE
  refine ⟨A * Real.exp (B * (2 / c)) + (‖q‖ * E + ‖p - q‖ * E + Real.exp p.re * 1), fun L ε hε hL him => ?_⟩
  set r := Real.exp L.re with hr
  have hr0 : 0 < r := Real.exp_pos _
  rcases le_total r (2 / c) with hrc | hrc
  · refine (hg L ε hε hL (by rw [him, abs_neg]; exact hbY)).trans ?_
    have : 0 ≤ ‖q‖ * E + ‖p - q‖ * E + Real.exp p.re * 1 := by positivity
    calc _ ≤ A * Real.exp (B * (2 / c)) := by gcongr
      _ ≤ _ := by linarith
  · have h4 : 2 ≤ r * c := by rwa [div_le_iff₀ hc] at hrc
    refine (norm_le_of_pi_mul ?_).trans (le_add_of_nonneg_left (by positivity))
    obtain ⟨G, hG⟩ := exists_angerPrim (-cexp L + ε) (cexp L)
    rw [angerAL_eq_path hG hp (by rwa [him])]
    have hεt : ∀ t : ℂ, -(ε * t.re) ≤ |t.re| := fun t => by
      calc -(ε * t.re) ≤ |ε * t.re| := neg_le_abs _
        _ = |ε| * |t.re| := abs_mul _ _
        _ ≤ 1 * |t.re| := by gcongr
        _ = _ := one_mul _
    have seg : ∀ (s d : ℂ), (∀ u : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ transH b (s + u * d) ∧ |(s + u * d : ℂ).re| ≤ M) → ‖G (s + d) - G s‖ ≤ ‖d‖ * E := fun s d h => by
      have h5 := integral_segment_primitive (differentiable_angerInt (-cexp L + ε) (cexp L)).continuous hG s d 0 1
      rw [ofReal_zero, zero_mul, add_zero, ofReal_one, one_mul] at h5
      rw [← h5]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖d‖ * E) fun u hu => ?_).trans (by simp)
      rw [uIoc_of_le zero_le_one] at hu
      obtain ⟨a1, a2⟩ := h u hu.1.le hu.2
      rw [norm_mul, mul_comm, norm_angerInt_trans him]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      have := mul_nonneg hr0.le a1
      linarith [hεt (s + u * d)]
    have s1 := seg 0 q fun u h0 h1' => by
      rw [zero_add]
      refine ⟨h1 u h0 h1', ?_⟩
      rw [re_ofReal_mul, abs_mul, abs_of_nonneg h0]
      calc u * |q.re| ≤ 1 * |q.re| := by gcongr
        _ ≤ M := by rw [one_mul, hM]; linarith [abs_nonneg (p - q).re]
    have s2 := seg q (p - q) fun u h0 h1' => by
      refine ⟨h2 u h0 h1', ?_⟩
      rw [add_re, re_ofReal_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg h0, hM]
      have : u * |(p - q).re| ≤ 1 * |(p - q).re| := by gcongr
      linarith
    rw [zero_add] at s1
    rw [add_sub_cancel] at s2
    have s3 : ‖∫ x in Ioi (0 : ℝ), angerInt (-cexp L + ε) (cexp L) (p + x)‖ ≤ Real.exp p.re * 1 := by
      have hi : IntegrableOn (fun x : ℝ => Real.exp p.re * Real.exp (-1 * x)) (Ioi 0) := (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul _
      refine (norm_integral_le_of_norm_le hi ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_))).trans (le_of_eq ?_)
      · have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
        rw [norm_angerInt_trans him, ← Real.exp_add, Real.exp_le_exp]
        have h5 := h3 x hx0
        have h6 := hεt (p + x)
        rw [add_re, ofReal_re, abs_of_nonneg (by linarith)] at h6
        have h7 : r * (c * x) ≤ r * transH b (p + x) := by gcongr
        have h8 : 2 * x ≤ r * c * x := by gcongr
        rw [add_re, ofReal_re]
        nlinarith
      · rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0]; simp
    calc _ ≤ ‖G q - G 0‖ + ‖G p - G q‖ + ‖∫ x in Ioi (0 : ℝ), angerInt (-cexp L + ε) (cexp L) (p + x)‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          calc ‖G p - G 0‖ = ‖(G q - G 0) + (G p - G q)‖ := by congr 1; ring
            _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add (add_le_add s1 s2) s3

/-- For every `b ∈ [0, 2π)`, `b ≠ ½π, π`, there is a path. -/
theorem exists_transPath {b : ℝ} (hb0 : 0 ≤ b) (hb2 : b < 2 * π) (hne1 : b ≠ π / 2) (hne2 : b ≠ π) : ∃ (q p : ℂ) (c : ℝ), 0 < c ∧ 0 ≤ p.re ∧ |-b + p.im| < π / 2 ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ transH b (u * q)) ∧ (∀ u : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ transH b (q + u * (p - q))) ∧ ∀ x : ℝ, 0 ≤ x → c * x ≤ transH b (p + x) := by
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  rcases lt_or_gt_of_ne hne1 with h1 | h1
  · -- the real axis
    have hcos : 0 < Real.cos b := cos_pos_of_abs (by rwa [abs_of_nonneg hb0])
    have hH : ∀ x : ℝ, transH b (x : ℂ) = (Real.sinh x - x) * Real.cos b := fun x => by simp [transH]
    refine ⟨3, 3, Real.cos b, hcos, by norm_num, by rw [show (3 : ℂ).im = 0 by simp, add_zero, abs_neg, abs_of_nonneg hb0]; exact h1, fun u h0 _ => ?_, fun u _ _ => ?_, fun x hx => ?_⟩
    · rw [show (u : ℂ) * 3 = ((u * 3 : ℝ) : ℂ) by push_cast; ring, hH]
      exact mul_nonneg (sub_nonneg.2 (Real.self_le_sinh_iff.2 (by positivity))) hcos.le
    · rw [sub_self, mul_zero, add_zero, show (3 : ℂ) = ((3 : ℝ) : ℂ) by push_cast; rfl, hH]
      exact mul_nonneg (sub_nonneg.2 (Real.self_le_sinh_iff.2 (by norm_num))) hcos.le
    · rw [show (3 : ℂ) + x = ((3 + x : ℝ) : ℂ) by push_cast; rfl, hH, mul_comm]
      gcongr
      have := sinh_ge_cubic (show 0 ≤ 3 + x by linarith)
      have h2 : 9 * (3 + x) ≤ (3 + x) ^ 3 := by nlinarith [sq_nonneg x]
      linarith
  rcases lt_or_gt_of_ne hne2 with h2 | h2
  · -- the diagonal to the height `½π`
    have hcos : Real.cos b < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt h1 (by linarith)
    obtain ⟨-, p2, p3⟩ := anger_neg_path (lam := 1) (y := 0) h1 h2 le_rfl (by positivity) (by simp) (by simp)
    have hq : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ transH b (u * ((π / 2 : ℝ) * (1 + I))) := fun u h0 h1' => by
      have := p2 (u * (π / 2)) (by positivity) (by rw [sub_zero]; exact mul_le_of_le_one_left (by positivity) h1')
      have e1 : ((u : ℂ) * ((π / 2 : ℝ) * (1 + I))).re = u * (π / 2) := by rw [re_ofReal_mul, re_ofReal_mul]; simp
      have e2 : ((u : ℂ) * ((π / 2 : ℝ) * (1 + I))).im = u * (π / 2) := by rw [im_ofReal_mul, im_ofReal_mul]; simp
      rw [transH, e1, e2]
      simpa only [zero_add, one_mul] using this
    have e1 : (((π / 2 : ℝ) : ℂ) * (1 + I)).re = π / 2 := by rw [re_ofReal_mul]; simp
    have e2 : (((π / 2 : ℝ) : ℂ) * (1 + I)).im = π / 2 := by rw [im_ofReal_mul]; simp
    refine ⟨(π / 2 : ℝ) * (1 + I), (π / 2 : ℝ) * (1 + I), -Real.cos b, by linarith, by rw [e1]; positivity, by rw [e2, abs_lt]; constructor <;> linarith, hq, fun u _ _ => ?_, fun x hx => ?_⟩
    · rw [sub_self, mul_zero, add_zero]; simpa only [ofReal_one, one_mul] using hq 1 zero_le_one le_rfl
    · have := p3 x hx
      rw [transH, add_re, add_im, e1, e2, ofReal_re, ofReal_im, add_zero]
      simpa only [sub_zero, one_mul] using this
  · -- vertically to a height `y`, then horizontally
    have hsin : Real.sin b < 0 := by
      have : Real.sin (b - π) = -Real.sin b := Real.sin_sub_pi b
      have h3 : 0 < Real.sin (b - π) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      linarith
    have hv : ∀ y : ℝ, 0 ≤ y → ∀ u : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ transH b (u * (y * I)) := fun y hy u h0 _ => by
      have e1 : ((u : ℂ) * (y * I)).re = 0 := by rw [re_ofReal_mul, re_ofReal_mul]; simp
      have e2 : ((u : ℂ) * (y * I)).im = u * y := by rw [im_ofReal_mul, im_ofReal_mul]; simp
      rw [transH, e1, e2, Real.sinh_zero, Real.cosh_zero, zero_mul, sub_zero, zero_mul, zero_add, one_mul]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (Real.sin_le (by positivity))) hsin.le
    have hv1 : ∀ y : ℝ, 0 ≤ y → 0 ≤ transH b (y * I) := fun y hy => by simpa only [ofReal_one, one_mul] using hv y hy 1 zero_le_one le_rfl
    have hr : ∀ y x : ℝ, transH b (y * I + x) = (Real.sinh x * Real.cos y - x) * Real.cos b + (Real.cosh x * Real.sin y - y) * Real.sin b := fun y x => by simp [transH]
    have hch : ∀ x : ℝ, 0 ≤ x → x ≤ Real.cosh x := fun x hx => (Real.self_le_sinh_iff.2 hx).trans (Real.sinh_lt_cosh x).le
    by_cases h3 : b ≤ 3 * π / 2
    · have hs : Real.sin (3 * π / 2) = -1 := by rw [show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
      have hc : Real.cos (3 * π / 2) = 0 := by rw [show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
      have hcos : Real.cos b ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le h1.le (by linarith)
      refine ⟨(3 * π / 2 : ℝ) * I, (3 * π / 2 : ℝ) * I, -Real.sin b, by linarith, by simp, ?_, hv _ (by positivity), fun u _ _ => ?_, fun x hx => ?_⟩
      · rw [im_ofReal_mul, I_im, mul_one, abs_lt]; constructor <;> linarith
      · rw [sub_self, mul_zero, add_zero]; exact hv1 _ (by positivity)
      · rw [hr, hs, hc]
        have := hch x hx
        have h4 : 0 ≤ -Real.cos b * x := mul_nonneg (by linarith) hx
        have h5 : -Real.sin b * x ≤ -Real.sin b * (Real.cosh x + 3 * π / 2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        nlinarith
    · push Not at h3
      set ε := min (1 / 2) (-Real.sin b) with hε
      have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
      have hε1 : ε ≤ 1 / 2 := min_le_left _ _
      have hε2 : ε ≤ -Real.sin b := min_le_right _ _
      set y := 2 * π - Real.arccos (1 - ε) with hy
      have a1 : 0 < Real.arccos (1 - ε) := Real.arccos_pos.2 (by linarith)
      have a2 : Real.arccos (1 - ε) < π / 2 := Real.arccos_lt_pi_div_two.2 (by linarith)
      have hcy : Real.cos y = 1 - ε := by rw [hy, Real.cos_two_pi_sub, Real.cos_arccos (by linarith) (by linarith)]
      have hsy : Real.sin y < 0 := by
        rw [hy, Real.sin_two_pi_sub]; have := Real.sin_pos_of_pos_of_lt_pi a1 (by linarith); linarith
      have hcos1 : Real.cos b ≤ 1 := Real.cos_le_one b
      have hcos0 : 0 ≤ Real.cos b := by
        rw [← Real.cos_two_pi_sub]; exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      have hy4 : 4 ≤ y := by simp only [hy]; linarith
      refine ⟨(y : ℝ) * I, (y : ℝ) * I, Real.sin b * Real.sin y, mul_pos_of_neg_of_neg hsin hsy, by simp, ?_, hv _ (by linarith), fun u _ _ => ?_, fun x hx => ?_⟩
      · rw [im_ofReal_mul, I_im, mul_one, abs_lt]; constructor <;> simp only [hy] <;> linarith
      · rw [sub_self, mul_zero, add_zero]; exact hv1 _ (by linarith)
      · rw [hr, hcy]
        have h4 : x - (1 - ε) * Real.sinh x ≤ 4 * ε := by
          have h3 := sinh_ge_cubic hx
          have h4 : (1 - ε) * (x + x ^ 3 / 6) ≤ (1 - ε) * Real.sinh x := mul_le_mul_of_nonneg_left h3 (by linarith)
          have h5 : ε * x - x ^ 3 / 12 ≤ 4 * ε := by
            rcases le_total x 4 with h6 | h6
            · have : 0 ≤ x ^ 3 := by positivity
              nlinarith
            · have : 16 * x ≤ x ^ 3 := by nlinarith [mul_nonneg hx (by nlinarith : 0 ≤ x ^ 2 - 16)]
              nlinarith
          have h6 : 0 ≤ x ^ 3 := by positivity
          nlinarith
        have h5 : (x - (1 - ε) * Real.sinh x) * Real.cos b ≤ 4 * -Real.sin b := by
          calc _ ≤ 4 * ε * Real.cos b := mul_le_mul_of_nonneg_right h4 hcos0
            _ ≤ 4 * ε * 1 := by gcongr
            _ ≤ _ := by linarith
        have h6 : Real.sin b * Real.sin y * x ≤ Real.sin b * Real.sin y * Real.cosh x := mul_le_mul_of_nonneg_left (hch x hx) (mul_pos_of_neg_of_neg hsin hsy).le
        have h7 : 4 * -Real.sin b ≤ y * -Real.sin b := mul_le_mul_of_nonneg_right hy4 (by linarith)
        nlinarith

theorem angT_ray {b : ℝ} (hb0 : 0 ≤ b) (hb2 : b < 2 * π) (hne1 : b ≠ π / 2) (hne2 : b ≠ π) : ∃ K : ℝ, ∀ L : ℂ, 0 ≤ L.re → L.im = -b → ‖angT0 L‖ ≤ K ∧ ‖angT1 L‖ ≤ K := by
  obtain ⟨q, p, c, h1, h2, h3, h4, h5, h6⟩ := exists_transPath hb0 hb2 hne1 hne2
  obtain ⟨K, hK⟩ := angerAL_trans_bound le_rfl h1 h2 h3 h4 h5 h6
  refine ⟨K, fun L h0 him => ⟨?_, ?_⟩⟩
  · have := hK L 0 (by simp) h0 him
    rwa [ofReal_zero, add_zero] at this
  · have a1 := hK L 1 (by simp) h0 him
    have a2 := hK L (-1) (by simp) h0 him
    rw [ofReal_one] at a1
    rw [ofReal_neg, ofReal_one, ← sub_eq_add_neg] at a2
    have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    rw [angT1, norm_mul, hh]
    linarith [norm_sub_le (angerAL (-cexp L - 1) L) (angerAL (-cexp L + 1) L)]

/-- The chain of interpolations. -/
theorem trans_chain {h : ℂ → ℂ} {c : ℕ → ℂ} (hd : Differentiable ℂ h) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg : ∀ L : ℂ, 0 ≤ L.re → |L.im| ≤ 2 * π → ‖h L‖ ≤ A * Real.exp (B * Real.exp L.re)) (H : IsLogExp h c (1 / 3) 0 0)
    (hK : ∀ b : ℝ, 0 ≤ b → b < 2 * π → b ≠ π / 2 → b ≠ π → ∃ K : ℝ, ∀ L : ℂ, 0 ≤ L.re → L.im = -b → ‖h L‖ ≤ K) {a : ℝ} (ha : a < 2 * π) : IsLogExp h c (1 / 3) (-a) 0 := by
  have hπ := Real.pi_pos
  have step : ∀ {a b a' : ℝ}, IsLogExp h c (1 / 3) (-a) 0 → 0 ≤ a → 0 ≤ b → b < a + π / 2 → b < 2 * π → b ≠ π / 2 → b ≠ π → a' < b → IsLogExp h c (1 / 3) (-a') 0 :=
    fun {a b a'} H h0 h1 h2 h3 h4 h5 h6 => by
      obtain ⟨K, hK⟩ := hK b h1 h3 h4 h5
      exact H.extend_neg (by norm_num) hd hA hB hg h0 h2 h3.le (M := 0) le_rfl (fun L h0 h3 => by simpa using hK L h0 h3) h6
  have s0 : IsLogExp h c (1 / 3) (-0) 0 := by rwa [neg_zero]
  have s1 := step (b := 7 * π / 16) (a' := 6 * π / 16) s0 le_rfl (by positivity) (by linarith) (by linarith) (by intro e; linarith) (by intro e; linarith) (by linarith)
  have s2 := step (b := 13 * π / 16) (a' := 12 * π / 16) s1 (by positivity) (by positivity) (by linarith) (by linarith) (by intro e; linarith) (by intro e; linarith) (by linarith)
  have s3 := step (b := 19 * π / 16) (a' := 18 * π / 16) s2 (by positivity) (by positivity) (by linarith) (by linarith) (by intro e; linarith) (by intro e; linarith) (by linarith)
  have s4 := step (b := 25 * π / 16) (a' := 24 * π / 16) s3 (by positivity) (by positivity) (by linarith) (by linarith) (by intro e; linarith) (by intro e; linarith) (by linarith)
  have m1 := le_max_left a (3 * π / 2)
  have m2 := le_max_right a (3 * π / 2)
  have m3 : max a (3 * π / 2) < 2 * π := max_lt ha (by linarith)
  exact step (b := (max a (3 * π / 2) + 2 * π) / 2) s4 (by positivity) (by linarith) (by linarith) (by linarith) (by intro e; linarith) (by intro e; linarith) (by linarith)

/-! ### The first coefficients -/

theorem rpow_six (r : ℝ) : (1 / 6 : ℝ) ^ r = (2 : ℝ) ^ (-r) * (3 : ℝ) ^ (-r) := by
  rw [← Real.mul_rpow two_pos.le three_pos.le, one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; norm_num

theorem scorerHi_zero_coeff : scorerHi 0 = 1 / π * ((scorerCoeff 0 : ℝ) : ℂ) := by
  have h := scorerHi_hasSum 0
  have h2 := hasSum_ite_eq (0 : ℕ) (1 / (π : ℂ) * ((scorerCoeff 0 : ℝ) : ℂ))
  refine h.unique (h2.congr_fun fun k => ?_)
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right hk, zero_pow hk]; simp

theorem scorerHiD_zero_coeff : scorerHiD 0 = 1 / π * ((scorerCoeff 1 : ℝ) : ℂ) := by
  have h := scorerHiD_hasSum 0
  have h2 := hasSum_ite_eq (0 : ℕ) (1 / (π : ℂ) * ((scorerCoeff 1 : ℝ) : ℂ))
  refine h.unique (h2.congr_fun fun k => ?_)
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right hk, zero_pow hk]; simp

/-- `c₀ = 0`, `c₁ = 2^{1/3}Hi(0)`, `c₂ = 0`. -/
theorem angT0_coeff : transLapC laplaceQs 1 0 = 0 ∧ transLapC laplaceQs 1 1 = ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * scorerHi 0 ∧ transLapC laplaceQs 1 2 = 0 := by
  have hv := transPs_values
  obtain ⟨b0, b1, -⟩ := dlmf_2_3_17 (ps := transPs) laplaceQs (lam := ((1 : ℕ) : ℝ)) (μ := 3) three_pos (by rw [hv.1]; norm_num)
  refine ⟨by simp [transLapC], ?_, ?_⟩
  · have e : (2 : ℝ) ^ (1 / 3 : ℝ) * scorerCoeff 0 = Real.Gamma (watsonExp ((1 : ℕ) : ℝ) 3 0) * (1 / (3 * (1 / 6 : ℝ) ^ (((1 : ℕ) : ℝ) / 3))) := by
      have h2 : (0 : ℝ) < 2 ^ (1 / 3 : ℝ) := by positivity
      have h3 : (0 : ℝ) < 3 ^ (1 / 3 : ℝ) := by positivity
      rw [scorerCoeff, watsonExp, rpow_six, Real.rpow_neg two_pos.le, Real.rpow_neg three_pos.le]
      simp only [Nat.cast_zero, Nat.cast_one, zero_add]
      rw [Real.rpow_sub_one three_pos.ne']
      field_simp
    rw [transLapC, ite_eq_right (by norm_num), Nat.sub_self, b0, hv.1, scorerHi_zero_coeff]
    have e2 := congrArg (fun x : ℝ => (x : ℂ)) e
    simp only [laplaceQs, ↓reduceIte]
    push_cast at e2 ⊢
    linear_combination (-(1 / π : ℂ)) * e2
  · rw [transLapC, ite_eq_right (by norm_num), show 2 - 1 = 1 by norm_num, b1, hv.2]; simp [laplaceQs]

/-- `d₀ = d₁ = 0`, `d₂ = 2^{2/3}Hi′(0)`, `d₃ = 0`. -/
theorem angT1_coeff : transLapC (fun s => ((sinhCoeff (s + 1) : ℝ) : ℂ)) 2 0 = 0 ∧ transLapC (fun s => ((sinhCoeff (s + 1) : ℝ) : ℂ)) 2 1 = 0 ∧
    transLapC (fun s => ((sinhCoeff (s + 1) : ℝ) : ℂ)) 2 2 = ((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) * scorerHiD 0 ∧ transLapC (fun s => ((sinhCoeff (s + 1) : ℝ) : ℂ)) 2 3 = 0 := by
  have hv := transPs_values
  obtain ⟨b0, b1, -⟩ := dlmf_2_3_17 (ps := transPs) (fun s => ((sinhCoeff (s + 1) : ℝ) : ℂ)) (lam := ((2 : ℕ) : ℝ)) (μ := 3) three_pos (by rw [hv.1]; norm_num)
  have q0 : sinhCoeff 1 = 1 := by rw [sinhCoeff, ite_eq_left (by norm_num)]; simp
  have q1 : sinhCoeff 2 = 0 := by rw [sinhCoeff, ite_eq_right (by norm_num)]
  refine ⟨by simp [transLapC], by simp [transLapC], ?_, ?_⟩
  · have e : (2 : ℝ) ^ (2 / 3 : ℝ) * scorerCoeff 1 = Real.Gamma (watsonExp ((2 : ℕ) : ℝ) 3 0) * (1 / (3 * (1 / 6 : ℝ) ^ (((2 : ℕ) : ℝ) / 3))) := by
      have h2 : (0 : ℝ) < 2 ^ (2 / 3 : ℝ) := by positivity
      have h3 : (0 : ℝ) < 3 ^ (2 / 3 : ℝ) := by positivity
      rw [scorerCoeff, watsonExp, rpow_six, Real.rpow_neg two_pos.le, Real.rpow_neg three_pos.le]
      simp only [Nat.cast_zero, Nat.cast_one, zero_add, Nat.cast_ofNat]
      rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_sub_one three_pos.ne']
      field_simp
    rw [transLapC, ite_eq_right (by norm_num), Nat.sub_self, b0, hv.1, scorerHiD_zero_coeff]
    have e2 := congrArg (fun x : ℝ => (x : ℂ)) e
    simp only [zero_add, q0]
    push_cast at e2 ⊢
    linear_combination (-(1 / π : ℂ)) * e2
  · rw [transLapC, ite_eq_right (by norm_num), show 3 - 2 = 1 by norm_num, b1, hv.2, show 1 + 1 = 2 by norm_num, q1]; simp

/-- `𝐀_{−ν}(ν) = 2^{1/3}Hi(0)ν^{−1/3} + O(ν^{−1})` and `−𝐀_{−ν}′(ν) = 2^{2/3}Hi′(0)ν^{−2/3} + O(ν^{−4/3})`, `ν = e^L`, `|ph ν| ≤ 2π − δ`. -/
theorem angT_expansion {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℂ, 0 ≤ L.re → |L.im| ≤ 2 * π - δ →
    ‖angT0 L - ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * scorerHi 0 * cexp (-(L / 3))‖ ≤ C * Real.exp (-L.re) ∧
    ‖angT1 L - ((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) * scorerHiD 0 * cexp (-(2 * L / 3))‖ ≤ C * Real.exp (-(4 / 3 * L.re)) := by
  obtain ⟨A, B, hA, hB, hg⟩ := exists_angT_growth (Y := 2 * π) (by positivity)
  have H0 := trans_chain differentiable_angT0 hA hB (fun L h0 h1 => (hg L h0 h1).1) angT0_real (fun b h0 h1 h2 h3 => by
    obtain ⟨K, hK⟩ := angT_ray h0 h1 h2 h3; exact ⟨K, fun L a b => (hK L a b).1⟩) (a := 2 * π - δ) (by linarith)
  have H1 := trans_chain differentiable_angT1 hA hB (fun L h0 h1 => (hg L h0 h1).2) angT1_real (fun b h0 h1 h2 h3 => by
    obtain ⟨K, hK⟩ := angT_ray h0 h1 h2 h3; exact ⟨K, fun L a b => (hK L a b).2⟩) (a := 2 * π - δ) (by linarith)
  obtain ⟨C₀, hC₀, h0⟩ := H0 3
  obtain ⟨C₁, hC₁, h1⟩ := H1 4
  obtain ⟨c0, c1, c2⟩ := angT0_coeff
  obtain ⟨d0, d1, d2, d3⟩ := angT1_coeff
  -- negative `ℑL`
  have neg : ∀ L : ℂ, 0 ≤ L.re → -(2 * π - δ) ≤ L.im → L.im ≤ 0 →
      ‖angT0 L - ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * scorerHi 0 * cexp (-(L / 3))‖ ≤ C₀ * Real.exp (-L.re) ∧
      ‖angT1 L - ((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) * scorerHiD 0 * cexp (-(2 * L / 3))‖ ≤ C₁ * Real.exp (-(4 / 3 * L.re)) := fun L a1 a2 a3 => by
    have b0 := h0 L a1 a2 a3
    have b1 := h1 L a1 a2 a3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, c0, c1, c2, zero_mul, zero_add, add_zero] at b0
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, d0, d1, d2, d3, zero_mul, zero_add, add_zero] at b1
    constructor
    · convert b0 using 4 <;> push_cast <;> ring
    · convert b1 using 4 <;> push_cast <;> ring
  have k0 : conj (scorerHi 0) = scorerHi 0 := by simp only [scorerHi_zero_coeff, map_mul, map_div₀, map_one, conj_ofReal]
  have k1 : conj (scorerHiD 0) = scorerHiD 0 := by simp only [scorerHiD_zero_coeff, map_mul, map_div₀, map_one, conj_ofReal]
  refine ⟨max C₀ C₁, le_max_of_le_left hC₀, fun L a1 a2 => ?_⟩
  obtain ⟨a3, a4⟩ := abs_le.1 a2
  have fin : ‖angT0 L - ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * scorerHi 0 * cexp (-(L / 3))‖ ≤ C₀ * Real.exp (-L.re) ∧
      ‖angT1 L - ((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) * scorerHiD 0 * cexp (-(2 * L / 3))‖ ≤ C₁ * Real.exp (-(4 / 3 * L.re)) := by
    rcases le_total L.im 0 with h | h
    · exact neg L a1 a3 h
    · have h2 := neg (conj L) (by simpa using a1) (by rw [conj_im]; linarith) (by rw [conj_im]; linarith)
      rw [angT0_conj, angT1_conj, conj_re] at h2
      constructor
      · refine le_trans (le_of_eq ?_) h2.1
        rw [← Complex.norm_conj, map_sub, map_mul, map_mul, conj_ofReal, k0, ← Complex.exp_conj, map_neg, map_div₀, map_ofNat]
      · refine le_trans (le_of_eq ?_) h2.2
        rw [← Complex.norm_conj, map_sub, map_mul, map_mul, conj_ofReal, k1, ← Complex.exp_conj, map_neg, map_div₀, map_mul, map_ofNat, map_ofNat]
  exact ⟨fin.1.trans (by gcongr; exact le_max_left _ _), fin.2.trans (by gcongr; exact le_max_right _ _)⟩

end Azurite.DLMF
