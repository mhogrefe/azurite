/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section14Elem
public import Azurite.Texts.DLMF.Chapter12.Section10AiryExact

@[expose] public section

/-!
# DLMF §12.14(ix): half-lines for complex `t`, and the three normalized solutions near the turning point

For `t` in the closed upper half plane, real or with `|t − 1| ≤ ½`, and `|t − 1| ≥ ρ₀` (`WReg`), the horizontal half-lines that start at `te^{−πi/4}`, at `t̄e^{−πi/4}`
(for `ℑt ≤ (3/2)ℜ(t − 1)`) and at `−te^{−πi/4}` (for `ℑt > (3/2)ℜ(t − 1)`) satisfy `LGLineSlit` with `c = −i`, and the functions of §12.10 for `c = −i` at these points are those
for `c = 1` at `t` (`lgW_of`, `WReg.data`).

With `U = 2k^{½}W(a, −x)/λ`, `V = 2k^{−½}W(a, x)/λ`, `a = ½μ²`, `x = μt√2`, `ℜl(μ)` this gives the expansions of `V + iU`, `V − iU` and `U` (`exists_wreg_bound`).
-/

open Complex Set Filter Topology Polynomial
open scoped Real ComplexConjugate Nat

namespace Azurite.DLMF

/-! ### Half-lines -/

/-- `2|e^{−πi/4}σ + v|²` and the lower bound `(|σ|² + v²)/100` when `σ` does not point to the left after the rotation. -/
theorem norm_ray_sq_ge {σ : ℂ} {v : ℝ} (hv : 0 ≤ v) (h : -(7 / 5) * ‖σ‖ ≤ σ.re + σ.im) : (‖σ‖ ^ 2 + v ^ 2) / 100 ≤ ‖pcwω * σ + v‖ ^ 2 := by
  have h2 := Real.sq_sqrt (two_pos.le : (0 : ℝ) ≤ 2)
  have h20 := Real.sqrt_pos.2 two_pos
  have hs : √2 ≤ 1.4143 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have e : ‖pcwω * σ + v‖ ^ 2 = ‖σ‖ ^ 2 + v ^ 2 + √2 * v * (σ.re + σ.im) := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply, pcwω_eq]
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    linear_combination ((σ.re ^ 2 + σ.im ^ 2) / 2) * h2
  rw [e]
  have h3 : √2 * v * (-(7 / 5) * ‖σ‖) ≤ √2 * v * (σ.re + σ.im) := mul_le_mul_of_nonneg_left h (by positivity)
  have h4 : √2 * (v * ‖σ‖) ≤ 1.4143 * (v * ‖σ‖) := mul_le_mul_of_nonneg_right hs (by positivity)
  nlinarith [sq_nonneg (v - ‖σ‖), norm_nonneg σ]

theorem lgq_ray_factor (τ : ℂ) (v : ℝ) : lgq (-I) (pcwω * τ + v) = (pcwω * (τ - 1) + v) * (pcwω * (τ + 1) + v) := by
  rw [lgq]; linear_combination pcwω_facts.2.1

/-- `c = −i`: the half-line from `τe^{−πi/4}`. -/
theorem lgLineSlit_of {τ : ℂ} {ρ₀ δ : ℝ} (hρ : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h1 : ρ₀ ≤ ‖τ - 1‖) (h2 : δ ≤ ‖τ + 1‖) (h3 : -(7 / 5) * ‖τ - 1‖ ≤ (τ - 1).re + (τ - 1).im)
    (h4 : -(7 / 5) * ‖τ + 1‖ ≤ (τ + 1).re + (τ + 1).im) (hs : ∀ v : ℝ, 0 ≤ v → lgq (-I) (pcwω * τ + v) ∈ slitPlane) :
    LGLineSlit (-I) (ρ₀ * δ / 900) (pcwω * τ).im (pcwω * τ).re := fun x hx => by
  obtain ⟨v, hv, rfl⟩ : ∃ v, 0 ≤ v ∧ x = (pcwω * τ).re + v := ⟨x - (pcwω * τ).re, by linarith, by ring⟩
  have e : (((pcwω * τ).re + v : ℝ) : ℂ) + (pcwω * τ).im * I = pcwω * τ + v := by
    rw [ofReal_add]; linear_combination re_add_im (pcwω * τ)
  rw [e]
  refine ⟨hs v hv, lg_sum_mem_slitPlane (by simp) (neg_ne_zero.2 I_ne_zero) (hs v hv), ?_⟩
  have n1 := norm_ray_sq_ge hv h3
  have n2 := norm_ray_sq_ge hv h4
  have hτ : |(pcwω * τ).re| ≤ ‖τ‖ := (abs_re_le_norm _).trans_eq (by rw [norm_mul, pcwω_facts.2.2.2.2.2, one_mul])
  have t1 : ‖τ‖ ≤ ‖τ - 1‖ + 1 := by have := norm_add_le (τ - 1) 1; rwa [sub_add_cancel, norm_one] at this
  have t2 : ‖τ‖ ≤ ‖τ + 1‖ + 1 := by have := norm_sub_le (τ + 1) 1; rwa [add_sub_cancel_right, norm_one] at this
  have hx2 : ((pcwω * τ).re + v) ^ 2 ≤ 2 * ‖τ‖ ^ 2 + 2 * v ^ 2 := by
    have := sq_le_sq' (by linarith [(abs_le.1 hτ).1]) (abs_le.1 hτ).2
    nlinarith [sq_nonneg ((pcwω * τ).re - v)]
  have gen {N r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hN : r ≤ N) (ht : ‖τ‖ ≤ N + 1) : r ^ 2 * (1 + ((pcwω * τ).re + v) ^ 2) ≤ 9 * (N ^ 2 + v ^ 2) := by
    have a1 : ‖τ‖ ^ 2 ≤ 2 * N ^ 2 + 2 := by nlinarith [norm_nonneg τ, sq_nonneg (N - 1)]
    have a2 : r ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hr.le hN 2
    have a3 : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
    have a4 : r ^ 2 * (1 + ((pcwω * τ).re + v) ^ 2) ≤ r ^ 2 * (5 + 4 * N ^ 2 + 2 * v ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg r)
    nlinarith [mul_le_mul_of_nonneg_right a3 (sq_nonneg N), mul_le_mul_of_nonneg_right a3 (sq_nonneg v)]
  have g1 := gen hρ hρ1 h1 t1
  have g2 := gen hδ hδ1 h2 t2
  set X := 1 + ((pcwω * τ).re + v) ^ 2 with hX
  have hX0 : 0 < X := by positivity
  rw [lgq_ray_factor, norm_mul]
  set a := ‖pcwω * (τ - 1) + v‖
  set b := ‖pcwω * (τ + 1) + v‖
  have ha : ρ₀ ^ 2 * X ≤ 900 * a ^ 2 := by linarith
  have hb : δ ^ 2 * X ≤ 900 * b ^ 2 := by linarith
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  have := mul_le_mul ha hb (by positivity) (by positivity)
  nlinarith

/-- `t² − c` on the half-line, in coordinates, multiplied by `2`. -/
theorem ray_coords (τ : ℂ) (v : ℝ) : 2 * (lgq (-I) (pcwω * τ + v)).re = (τ.re - 1 + τ.im + √2 * v) * (τ.re + 1 + τ.im + √2 * v) - (τ.im - τ.re + 1) * (τ.im - τ.re - 1) ∧
    2 * (lgq (-I) (pcwω * τ + v)).im = (τ.re - 1 + τ.im + √2 * v) * (τ.im - τ.re - 1) + (τ.im - τ.re + 1) * (τ.re + 1 + τ.im + √2 * v) := by
  have h2 := Real.sq_sqrt (two_pos.le : (0 : ℝ) ≤ 2)
  rw [lgq_ray_factor, pcwω_eq]
  simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, one_re, one_im]
  constructor
  · linear_combination (2 * τ.re * τ.im - v ^ 2) * h2
  · linear_combination (τ.im ^ 2 - τ.re ^ 2 + 1) * h2

/-- The half-line from `te^{−πi/4}`. -/
theorem ray_slit_one {τ : ℂ} (h1 : τ ≠ 1) (him : 0 ≤ τ.im) (h : τ.im < τ.re + 1) {v : ℝ} (hv : 0 ≤ v) : lgq (-I) (pcwω * τ + v) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra hcon
  push Not at hcon
  obtain ⟨c1, c2⟩ := ray_coords τ v
  rw [hcon.2, mul_zero] at c2
  have c3 := hcon.1
  have hV : 0 ≤ √2 * v := by positivity
  generalize √2 * v = V at *
  set e1 := τ.re - 1 + τ.im + V with he1
  set e2 := τ.im - τ.re + 1 with he2
  set a := τ.re + 1 + τ.im + V with ha
  set b := τ.re + 1 - τ.im with hb
  have hb0 : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  have c1' : e1 * a + e2 * b ≤ 0 := by nlinarith
  have c2' : e2 * a = e1 * b := by linear_combination -c2
  have k1 : e1 * (a ^ 2 + b ^ 2) ≤ 0 := by
    have : e1 * (a ^ 2 + b ^ 2) = a * (e1 * a + e2 * b) := by linear_combination (-b) * c2'
    rw [this]; exact mul_nonpos_of_nonneg_of_nonpos ha0.le c1'
  have k2 : e1 ≤ 0 := by by_contra hh; push Not at hh; have := mul_pos hh (show 0 < a ^ 2 + b ^ 2 by positivity); linarith
  have k3 : e2 ≤ 0 := by by_contra hh; push Not at hh; have := mul_pos hh ha0; nlinarith
  have k4 : e1 + e2 = 2 * τ.im + V := by rw [he1, he2]; ring
  have k5 : τ.im = 0 := by linarith
  have k6 : V = 0 := by linarith
  exact h1 (Complex.ext (by rw [one_re]; linarith) (by rw [one_im]; exact k5))

/-- The half-line from `t̄e^{−πi/4}`. -/
theorem ray_slit_conj {τ : ℂ} (h1 : τ.im ^ 2 < τ.re ^ 2 - 1) (h2 : 0 ≤ τ.re) (him : 0 ≤ τ.im) {v : ℝ} (hv : 0 ≤ v) : lgq (-I) (pcwω * conj τ + v) ∈ slitPlane := by
  rw [mem_slitPlane_iff]; right
  have c2 := (ray_coords (conj τ) v).2
  rw [conj_re, conj_im] at c2
  have hV : 0 ≤ √2 * v := by positivity
  intro h0
  rw [h0, mul_zero] at c2
  nlinarith [mul_nonneg hV (add_nonneg h2 him)]

/-- The half-line from `−te^{−πi/4}`. -/
theorem ray_slit_neg {τ : ℂ} (h1 : τ.im < τ.re + 1) (h2 : τ.re - 1 < τ.im) {v : ℝ} : lgq (-I) (pcwω * -τ + v) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra hcon
  push Not at hcon
  obtain ⟨c1, c2⟩ := ray_coords (-τ) v
  rw [hcon.2, mul_zero, neg_re, neg_im] at c2
  rw [neg_re, neg_im] at c1
  have c3 := hcon.1
  generalize √2 * v = V at *
  set e1 := -τ.re - 1 + -τ.im + V
  set e2 := -τ.im - -τ.re + 1 with he2
  set w1 := -τ.re + 1 + -τ.im + V
  set w2 := -τ.im - -τ.re - 1 with hw2
  have h3 : 0 < e2 := by linarith
  have h4 : w2 < 0 := by linarith
  have h5 : e2 * (e1 * w1 - e2 * w2) = -w2 * (e1 ^ 2 + e2 ^ 2) := by linear_combination (-e1) * c2
  have h6 : 0 < -w2 * (e1 ^ 2 + e2 ^ 2) := mul_pos (by linarith) (by positivity)
  have h7 : e2 * (e1 * w1 - e2 * w2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h3.le (by linarith)
  linarith

/-! ### The region -/

/-- `t` in the closed upper half plane, real `≥ −1 + δ` or in a disk around `1`, `|t − 1| ≥ ρ₀`. -/
structure WReg (ρ₀ δ : ℝ) (t : ℂ) : Prop where
  im_nonneg : 0 ≤ t.im
  far : ρ₀ ≤ ‖t - 1‖
  shape : t.im = 0 ∧ -1 + δ ≤ t.re ∨ ‖t - 1‖ ≤ 1 / 2

section
variable {ρ₀ δ : ℝ} {t : ℂ}

theorem wreg_disk_coords (h2 : ‖t - 1‖ ≤ 1 / 2) : 1 / 2 ≤ t.re ∧ t.re ≤ 3 / 2 ∧ t.im ≤ 1 / 2 := by
  have h3 := abs_le.1 ((abs_re_le_norm (t - 1)).trans h2)
  have h4 := abs_le.1 ((abs_im_le_norm (t - 1)).trans h2)
  rw [sub_re, one_re] at h3; rw [sub_im, one_im, sub_zero] at h4
  exact ⟨by linarith [h3.1], by linarith [h3.2], h4.2⟩

variable (h : WReg ρ₀ δ t) (hρ : 0 < ρ₀) (hδ : 0 < δ)
include h

include hρ in
theorem WReg.ne_one : t ≠ 1 := fun h0 => by have := h.far; rw [h0, sub_self, norm_zero] at this; linarith

include hδ in
theorem WReg.basic (hδ1 : δ ≤ 1) : t.im < t.re + 1 ∧ 3 * t.im ≤ t.re + 1 ∧ δ ≤ ‖t + 1‖ ∧ 0 ≤ (lgq 1 t).im := by
  have hq : (lgq 1 t).im = 2 * t.re * t.im := by rw [lgq, sub_im, one_im, sq, mul_im]; ring
  have h0 := h.im_nonneg
  have hn : t.re + 1 ≤ ‖t + 1‖ := by have := re_le_norm (t + 1); rwa [add_re, one_re] at this
  rw [hq]
  rcases h.shape with ⟨h1, h2⟩ | h2
  · rw [h1]; exact ⟨by linarith, by linarith, by linarith, by simp⟩
  · obtain ⟨a, b, c⟩ := wreg_disk_coords h2
    exact ⟨by linarith, by linarith, by linarith, by positivity⟩

include hρ hδ in
/-- The three half-lines. -/
theorem WReg.lines (hρ1 : ρ₀ ≤ 1) (hδ1 : δ ≤ 1) : LGLineSlit (-I) (ρ₀ * δ / 900) (pcwω * t).im (pcwω * t).re ∧
    (t.im ≤ 3 / 2 * (t.re - 1) → 1 < t.re ∧ t.im ^ 2 < t.re ^ 2 - 1 ∧ LGLineSlit (-I) (ρ₀ * δ / 900) (pcwω * conj t).im (pcwω * conj t).re) ∧
    (3 / 2 * (t.re - 1) < t.im → LGLineSlit (-I) (ρ₀ * δ / 900) (pcwω * -t).im (pcwω * -t).re) := by
  obtain ⟨b1, b2, b3, -⟩ := h.basic hδ hδ1
  have h1 := h.ne_one hρ
  have h0 := h.im_nonneg
  have nsq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
  have ab (z : ℂ) := abs_le.1 (abs_re_le_norm z)
  have ai (z : ℂ) := abs_le.1 (abs_im_le_norm z)
  have n0 (z : ℂ) := norm_nonneg z
  refine ⟨lgLineSlit_of hρ hρ1 hδ hδ1 h.far b3 ?_ ?_ fun v hv => ray_slit_one h1 h0 b1 hv, fun hA => ?_, fun hB => ?_⟩
  · have := (ab (t - 1)).1; have := n0 (t - 1)
    have e : (t - 1).im = t.im := by simp
    rw [e]; linarith
  · have := (ab (t + 1)).1; have := n0 (t + 1)
    have e : (t + 1).im = t.im := by simp
    rw [e]; linarith
  · have hr : 1 < t.re := by
      by_contra hle; push Not at hle
      have h3 : t.im = 0 := by linarith
      have h4 : t.re = 1 := by linarith
      exact h1 (Complex.ext (by rw [h4, one_re]) (by rw [h3, one_im]))
    have hq : t.im ^ 2 < t.re ^ 2 - 1 := by
      rcases h.shape with ⟨h3, -⟩ | h3
      · rw [h3]; nlinarith
      · obtain ⟨-, b, -⟩ := wreg_disk_coords h3; nlinarith
    have e1 : conj t - 1 = conj (t - 1) := by simp
    have e2 : conj t + 1 = conj (t + 1) := by simp
    refine ⟨hr, hq, lgLineSlit_of hρ hρ1 hδ hδ1 (by rw [e1, RCLike.norm_conj]; exact h.far) (by rw [e2, RCLike.norm_conj]; exact b3) ?_ ?_ fun v hv => ray_slit_conj hq (by linarith) h0 hv⟩
    · rw [e1, RCLike.norm_conj, conj_re, conj_im, sub_re, one_re]; have := (ai (t - 1)).2; have := n0 (t - 1); linarith
    · rw [e2, RCLike.norm_conj, conj_re, conj_im, add_re, one_re]; have := (ai (t + 1)).2; have := n0 (t + 1); linarith
  · have e1 : -t - 1 = -(t + 1) := by ring
    have e2 : -t + 1 = -(t - 1) := by ring
    have hlt : t.re - 1 < t.im := by
      rcases le_or_gt t.re 1 with h3 | h3
      · rcases h3.lt_or_eq with h4 | h4
        · linarith
        · rcases h0.lt_or_eq with h5 | h5
          · linarith
          · exact absurd (Complex.ext (by rw [h4, one_re]) (by rw [← h5, one_im])) h1
      · linarith
    have key {p q N : ℝ} (hN : 0 ≤ N) (hpq : (p + q) ^ 2 ≤ (7 / 5) ^ 2 * (p ^ 2 + q ^ 2)) (hNs : N ^ 2 = p ^ 2 + q ^ 2) : -(7 / 5) * N ≤ -p + -q := by
      have : p + q ≤ 7 / 5 * N := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, hNs]; exact hpq
      linarith
    rw [mul_comm ρ₀]
    refine lgLineSlit_of hδ hδ1 hρ hρ1 (by rw [e1, norm_neg]; exact b3) (by rw [e2, norm_neg]; exact h.far) ?_ ?_ fun v _ => ray_slit_neg b1 hlt
    · rw [e1, norm_neg, neg_re, neg_im]
      refine key (n0 _) ?_ (nsq _)
      rw [add_re, add_im, one_re, one_im, add_zero]; nlinarith
    · rw [e2, norm_neg, neg_re, neg_im]
      refine key (n0 _) ?_ (nsq _)
      rw [sub_re, sub_im, one_re, one_im, sub_zero]
      rcases le_or_gt t.re 1 with h3 | h3
      · nlinarith [mul_nonneg h0 (sub_nonneg.2 h3), sq_nonneg (t.re - 1), sq_nonneg t.im]
      · nlinarith [mul_pos (sub_pos.2 h3) (sub_pos.2 hB), sq_nonneg (t.im - 3 / 2 * (t.re - 1))]

end

/-! ### The functions at the three points -/

theorem log_neg_I_mul_complex {z : ℂ} (hz : z ≠ 0) (h : -(π / 2) < arg z) : log (-I * z) = log z - π / 2 * I := by
  have hπ := Real.pi_pos
  have h1 := (log_mul_eq_add_log_iff (neg_ne_zero.2 I_ne_zero) hz).2 (by rw [arg_neg_I]; exact ⟨by linarith, by linarith [arg_le_pi z]⟩)
  rw [h1, log_neg_I]; ring

theorem log_pcwω_mul_complex {z : ℂ} (hz : z ≠ 0) (h : -(3 * π / 4) < arg z) : log (pcwω * z) = log z - π / 4 * I := by
  have hπ := Real.pi_pos
  have hl : log pcwω = -(π / 4 * I) := by rw [pcwω, Complex.log_exp] <;> simp <;> linarith
  have ha : arg pcwω = -(π / 4) := by rw [← log_im, hl]; simp
  have h1 := (log_mul_eq_add_log_iff pcwω_facts.1 hz).2 (by rw [ha]; exact ⟨by linarith, by linarith [arg_le_pi z]⟩)
  rw [h1, hl]; ring

/-- The functions for `c = −i` at `τe^{−πi/4}` and for `c = 1` at `τ`. -/
theorem lgW_of {τ : ℂ} (hq : lgq 1 τ ≠ 0) (ha : -(π / 2) < arg (lgq 1 τ)) (hw0 : τ + lgr 1 τ ≠ 0) (hw : -(3 * π / 4) < arg (τ + lgr 1 τ)) :
    lgρ (-I) (pcwω * τ) = pcwε * lgρ 1 τ ∧ lgξ (-I) (pcwω * τ) = -(I * lgξ 1 τ) + π / 8 ∧ lgp (-I) (pcwω * τ) = lgp 1 τ := by
  have hω2 := pcwω_facts.2.1
  have hω0 := pcwω_facts.1
  have e : lgq (-I) (pcwω * τ) = -I * lgq 1 τ := by rw [lgq, lgq, mul_pow, hω2]; ring
  have hq' : -I * lgq 1 τ ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hq
  have hr : lgr (-I) (pcwω * τ) = pcwω * lgr 1 τ := by
    rw [lgr, lgr, e, cpow_def_of_ne_zero hq', cpow_def_of_ne_zero hq, log_neg_I_mul_complex hq ha, pcwω, ← Complex.exp_add]; congr 1; ring
  refine ⟨?_, ?_, by rw [lgp, lgp, hr, mul_div_mul_left _ _ hω0]⟩
  · rw [lgρ, lgρ, e, cpow_def_of_ne_zero hq', cpow_def_of_ne_zero hq, log_neg_I_mul_complex hq ha, pcwε, ← Complex.exp_add]; congr 1; ring
  · rw [lgξ, lgξ, hr, ← mul_add, log_pcwω_mul_complex hw0 hw]
    linear_combination (1 / 2 * τ * lgr 1 τ) * hω2 - (π / 8 : ℂ) * I_sq

section
variable {ρ₀ δ : ℝ} {t : ℂ} (h : WReg ρ₀ δ t) (hρ : 0 < ρ₀) (hδ : 0 < δ)
include h hρ hδ

theorem WReg.up (hδ1 : δ ≤ 1) : lgq 1 t ≠ 0 ∧ 0 ≤ arg (lgq 1 t) ∧ t + lgr 1 t ≠ 0 ∧ 0 ≤ (t + lgr 1 t).im := by
  have hπ := Real.pi_pos
  obtain ⟨-, -, b3, b4⟩ := h.basic hδ hδ1
  have hq : lgq 1 t ≠ 0 := by
    rw [show lgq 1 t = (t - 1) * (t + 1) by rw [lgq]; ring]
    exact mul_ne_zero (sub_ne_zero.2 (h.ne_one hρ)) (norm_pos_iff.1 (by linarith))
  have ha := arg_nonneg_iff.2 b4
  refine ⟨hq, ha, fun h0 => ?_, ?_⟩
  · have h1 : (t + lgr 1 t) * (t - lgr 1 t) = 1 := by have := lgr_sq 1 t; rw [lgq] at this; linear_combination -this
    rw [h0, zero_mul] at h1; exact zero_ne_one h1
  · have : 0 ≤ (lgr 1 t).im := by
      rw [lgr, cpow_def_of_ne_zero hq, exp_im]
      have e : (log (lgq 1 t) * (1 / 2)).im = arg (lgq 1 t) / 2 := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, im_mul_ofReal, log_im]; ring
      rw [e]
      exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [arg_le_pi (lgq 1 t)]))
    rw [Complex.add_im]; linarith [h.im_nonneg]

theorem WReg.data (hδ1 : δ ≤ 1) : (lgρ (-I) (pcwω * t) = pcwε * lgρ 1 t ∧ lgξ (-I) (pcwω * t) = -(I * lgξ 1 t) + π / 8 ∧ lgp (-I) (pcwω * t) = lgp 1 t) ∧
    (1 < t.re → t.im ^ 2 < t.re ^ 2 - 1 → lgρ (-I) (pcwω * conj t) = pcwε * conj (lgρ 1 t) ∧ lgξ (-I) (pcwω * conj t) = -(I * conj (lgξ 1 t)) + π / 8 ∧ lgp (-I) (pcwω * conj t) = conj (lgp 1 t)) ∧
    lgρ (-I) (pcwω * -t) = pcwε * lgρ 1 t ∧ lgξ (-I) (pcwω * -t) = I * lgξ 1 t - 3 * π / 8 ∧ lgp (-I) (pcwω * -t) = -lgp 1 t := by
  have hπ := Real.pi_pos
  obtain ⟨hq, ha, hw0, hw⟩ := h.up hρ hδ hδ1
  have haw := arg_nonneg_iff.2 hw
  have h1 : (t + lgr 1 t) * (-t + lgr 1 t) = -1 := by have := lgr_sq 1 t; rw [lgq] at this; linear_combination this
  refine ⟨lgW_of hq (by linarith) hw0 (by linarith), fun hr hi => ?_, ?_⟩
  · have hre : 0 < (lgq 1 t).re := by rw [lgq, sub_re, one_re, sq, mul_re]; nlinarith
    have hs : lgq 1 t ∈ slitPlane := Or.inl hre
    have hne := (mem_slitPlane_iff_arg.1 hs).1
    have cq : lgq 1 (conj t) = conj (lgq 1 t) := by rw [lgq, lgq, map_sub, map_pow, map_one]
    have cr : lgr 1 (conj t) = conj (lgr 1 t) := by rw [lgr, lgr, cq, conj_cpow _ _ hne]; simp [map_ofNat]
    have cρ : lgρ 1 (conj t) = conj (lgρ 1 t) := by rw [lgρ, lgρ, cq, conj_cpow _ _ hne]; simp [map_ofNat]
    have hwre : 0 < (t + lgr 1 t).re := by rw [add_re]; have := lgr_re_pos hs; linarith
    have hwn := (mem_slitPlane_iff_arg.1 (show t + lgr 1 t ∈ slitPlane from Or.inl hwre)).1
    have cw : conj t + lgr 1 (conj t) = conj (t + lgr 1 t) := by rw [cr, map_add]
    have cξ : lgξ 1 (conj t) = conj (lgξ 1 t) := by
      rw [lgξ, lgξ, cw, log_conj _ hwn, cr]; simp [map_ofNat]
    have cp : lgp 1 (conj t) = conj (lgp 1 t) := by rw [lgp, lgp, cr, map_div₀]
    have k := lgW_of (τ := conj t) (by rw [cq]; exact (_root_.map_ne_zero _).2 hq) (by
      rw [cq, arg_conj, ite_eq_right hne]; have := (abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))).2; linarith) (by rw [cw]; exact (_root_.map_ne_zero _).2 hw0) (by
      rw [cw, arg_conj, ite_eq_right hwn]; have := (abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hwre))).2; linarith)
    rwa [cρ, cξ, cp] at k
  · obtain ⟨nr, nρ⟩ := lgr_neg_arg 1 t
    have nq : lgq 1 (-t) = lgq 1 t := by rw [lgq, lgq, neg_sq]
    have hw1 : -t + lgr 1 t = -(t + lgr 1 t)⁻¹ := by
      have : -t + lgr 1 t = -1 / (t + lgr 1 t) := by rw [eq_div_iff hw0]; linear_combination h1
      rw [this]; ring
    have hlog : log (-t + lgr 1 t) = π * I - log (t + lgr 1 t) := by
      have e : -t + lgr 1 t = cexp (π * I - log (t + lgr 1 t)) := by
        rw [Complex.exp_sub, Complex.exp_log hw0, exp_pi_mul_I, hw1]; ring
      have him : (π * I - log (t + lgr 1 t)).im = π - arg (t + lgr 1 t) := by rw [sub_im, log_im]; simp
      rw [e, Complex.log_exp] <;> rw [him] <;> linarith [arg_le_pi (t + lgr 1 t)]
    have hne : -t + lgr 1 t ≠ 0 := by rw [hw1]; exact neg_ne_zero.2 (inv_ne_zero hw0)
    obtain ⟨k1, k2, k3⟩ := lgW_of (τ := -t) (by rw [nq]; exact hq) (by rw [nq]; linarith) (by rw [nr]; exact hne) (by
      rw [nr, ← log_im, hlog, sub_im, log_im]; simp; linarith [arg_le_pi (t + lgr 1 t)])
    refine ⟨by rw [k1, nρ], ?_, by rw [k3, lgp, lgp, nr, neg_div]⟩
    rw [k2, lgξ, lgξ, nr, hlog]
    linear_combination (π / 2 : ℂ) * I_sq

end

/-! ### `U`, `V` -/

/-- `ℜl(μ)`. -/
noncomputable def pcflr (μ : ℝ) : ℝ := (pcfl μ).re

theorem pcflr_bound : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → pcflr μ ≠ 0 ∧ ‖pcfl μ / pcflr μ - 1‖ ≤ 2 * Real.exp (-(π * μ ^ 2)) ∧ ‖pcflr μ / pcfl μ - 1‖ ≤ 2 * Real.exp (-(π * μ ^ 2)) := by
  obtain ⟨u₀, hu, h⟩ := pcfl_conj_bound
  refine ⟨u₀, hu, fun μ hμ hu' => ?_⟩
  obtain ⟨h1, h2⟩ := h μ hμ hu'
  have hm : 1 ≤ μ ^ 2 := hu.trans hu'
  set e := Real.exp (-(π * μ ^ 2)) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 / 2 := by
    have h3 := exp_neg_le_div_pow (u := π * μ ^ 2) (by positivity) 1
    rw [Nat.factorial_one, Nat.cast_one, pow_one] at h3
    refine h3.trans (one_div_le_one_div_of_le two_pos ?_)
    nlinarith [Real.pi_gt_three]
  have hl := norm_pos_iff.2 h1
  rw [div_sub_one h1, norm_div, div_le_iff₀ hl] at h2
  have h3 : pcfl μ - pcflr μ = -(conj (pcfl μ) - pcfl μ) / 2 := by
    have : ((pcflr μ : ℝ) : ℂ) = (pcfl μ + conj (pcfl μ)) / 2 := by rw [add_conj, pcflr]; push_cast; ring
    rw [this]; ring
  have h4 : ‖pcfl μ - pcflr μ‖ ≤ e * ‖pcfl μ‖ := by rw [h3, norm_div, norm_neg, Complex.norm_ofNat]; linarith
  have h5 : ‖pcfl μ‖ / 2 ≤ ‖(pcflr μ : ℂ)‖ := by
    have := norm_sub_norm_le (pcfl μ) (pcfl μ - pcflr μ)
    rw [sub_sub_cancel] at this; nlinarith
  have h6 : (pcflr μ : ℂ) ≠ 0 := norm_pos_iff.1 (by linarith)
  refine ⟨ofReal_ne_zero.1 h6, ?_, ?_⟩
  · rw [div_sub_one h6, norm_div, div_le_iff₀ (norm_pos_iff.2 h6)]; nlinarith
  · rw [div_sub_one h1, norm_div, div_le_iff₀ hl, norm_sub_rev]; nlinarith

/-- `U = 2k^{½}W(a, −x)/λ`, `V = 2k^{−½}W(a, x)/λ`, `a = ½μ²`, `x = μt√2`. -/
noncomputable def pcfWUc (μ : ℝ) (t : ℂ) : ℂ := 2 * (√(pcfk (1 / 2 * μ ^ 2)) : ℝ) * pcfWz (1 / 2 * μ ^ 2) (-(μ * t * (√2 : ℝ))) / pcflr μ
noncomputable def pcfWVc (μ : ℝ) (t : ℂ) : ℂ := 2 * (√(pcfk (1 / 2 * μ ^ 2))⁻¹ : ℝ) * pcfWz (1 / 2 * μ ^ 2) (μ * t * (√2 : ℝ)) / pcflr μ

theorem pcfWz_conj (a : ℝ) (z : ℂ) : conj (pcfWz a z) = pcfWz a (conj z) := by
  obtain ⟨⟨h1, -⟩, h3, -⟩ := pcw_conj a z
  rw [conj_ofReal] at h1 h3
  rw [pcfWz, pcfWz, map_add, map_mul, map_mul, conj_ofReal, conj_ofReal, h1, h3]

theorem pcfZW_eq_UV {μ : ℝ} (hlr : pcflr μ ≠ 0) (t : ℂ) : pcfZW (1 / 2 * μ ^ 2) (μ * t * (√2 : ℝ)) = pcflr μ * (pcfWVc μ t + I * pcfWUc μ t) / 2 ∧
    conj (pcfZW (1 / 2 * μ ^ 2) (μ * conj t * (√2 : ℝ))) = pcflr μ * (pcfWVc μ t - I * pcfWUc μ t) / 2 ∧
    pcfZW (1 / 2 * μ ^ 2) (μ * -t * (√2 : ℝ)) = pcflr μ * ((pcfk (1 / 2 * μ ^ 2) : ℂ)⁻¹ * pcfWUc μ t + I * pcfk (1 / 2 * μ ^ 2) * pcfWVc μ t) / 2 := by
  have hlc : (pcflr μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hlr
  have hk := (dlmf_12_14_5 (1 / 2 * μ ^ 2)).1
  have hkc : (pcfk (1 / 2 * μ ^ 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 hk.ne'
  have s1 : ((√(pcfk (1 / 2 * μ ^ 2)) : ℝ) : ℂ) ^ 2 = pcfk (1 / 2 * μ ^ 2) := by rw [← ofReal_pow, Real.sq_sqrt hk.le]
  have s2 : ((√(pcfk (1 / 2 * μ ^ 2))⁻¹ : ℝ) : ℂ) * (√(pcfk (1 / 2 * μ ^ 2)) : ℝ) = 1 := by rw [← ofReal_mul, (pcfk_facts (1 / 2 * μ ^ 2)).2.2, ofReal_one]
  have s0 : ((√(pcfk (1 / 2 * μ ^ 2)) : ℝ) : ℂ) ≠ 0 := right_ne_zero_of_mul_eq_one s2
  have s3 : ((√(pcfk (1 / 2 * μ ^ 2))⁻¹ : ℝ) : ℂ) = ((√(pcfk (1 / 2 * μ ^ 2)) : ℝ) : ℂ)⁻¹ := eq_inv_of_mul_eq_one_left s2
  refine ⟨?_, ?_, ?_⟩
  · rw [(pcfZW_eq _ _).1, pcfWUc, pcfWVc]; field_simp
  · have e1 : conj ((μ : ℂ) * conj t * (√2 : ℝ)) = μ * t * (√2 : ℝ) := by simp
    rw [(pcfZW_eq _ _).1, pcfWUc, pcfWVc, map_add, map_mul, map_mul, map_mul, conj_ofReal, conj_ofReal, conj_I, pcfWz_conj, pcfWz_conj, map_neg, e1]; field_simp; ring
  · rw [(pcfZW_eq _ _).1, pcfWUc, pcfWVc, show (μ : ℂ) * -t * (√2 : ℝ) = -(μ * t * (√2 : ℝ)) by ring, neg_neg, ← s1, s3]; field_simp

theorem norm_scaled_sub_le {α Y S₀ : ℂ} {a b M : ℝ} (h1 : ‖α - 1‖ ≤ a) (h2 : ‖Y - S₀‖ ≤ b) (h3 : ‖S₀‖ ≤ M) : ‖α * Y - S₀‖ ≤ a * (M + b) + b := by
  have hY : ‖Y‖ ≤ M + b := by have := norm_add_le S₀ (Y - S₀); rw [add_sub_cancel] at this; linarith
  rw [show α * Y - S₀ = (α - 1) * Y + (Y - S₀) by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ h2)
  rw [norm_mul]; exact mul_le_mul h1 hY (norm_nonneg _) ((norm_nonneg _).trans h1)

theorem wreg_U_step {α E Y₁ Y₃ T : ℂ} {K d b M M' : ℝ} (hα : ‖α - 1‖ ≤ 2 * d) (hα' : ‖α‖ ≤ 2) (hK : K ^ 2 ≤ d) (hE : ‖(K : ℂ) ^ 2 * E ^ 2‖ ≤ d) (q1 : ‖Y₃ - T‖ ≤ b) (q2 : ‖T‖ ≤ M) (hY : ‖Y₁‖ ≤ M') :
    ‖α * (((1 - K ^ 2) / (1 + K ^ 2) : ℝ) : ℂ) * Y₃ - α * (2 * I / (1 + K ^ 2)) * (K ^ 2 * E ^ 2) * Y₁ - T‖ ≤ 6 * d * (M + b) + b + 4 * d * M' := by
  have hd : 0 ≤ d := (sq_nonneg K).trans hK
  have h1 : ‖α * (((1 - K ^ 2) / (1 + K ^ 2) : ℝ) : ℂ) - 1‖ ≤ 6 * d := by
    have h3 : α * (((1 - K ^ 2) / (1 + K ^ 2) : ℝ) : ℂ) - 1 = (α - 1) - α * ((2 * K ^ 2 / (1 + K ^ 2) : ℝ) : ℂ) := by
      have : (((1 - K ^ 2) / (1 + K ^ 2) : ℝ) : ℂ) = 1 - ((2 * K ^ 2 / (1 + K ^ 2) : ℝ) : ℂ) := by rw [← ofReal_one, ← ofReal_sub]; congr 1; field_simp; ring
      rw [this]; ring
    rw [h3]
    refine (norm_sub_le _ _).trans ((add_le_add hα (?_ : _ ≤ 2 * (2 * d))).trans_eq (by ring))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul hα' ((div_le_self (by positivity) (by nlinarith [sq_nonneg K])).trans (by linarith)) (by positivity) zero_le_two
  have h4 : ‖2 * I / ((1 : ℂ) + K ^ 2)‖ ≤ 2 := by
    rw [show (1 : ℂ) + K ^ 2 = ((1 + K ^ 2 : ℝ) : ℂ) by push_cast; rfl, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_I, mul_one, Complex.norm_ofNat]
    exact div_le_self zero_le_two (by nlinarith [sq_nonneg K])
  have h5 : ‖α * (2 * I / (1 + K ^ 2)) * (K ^ 2 * E ^ 2) * Y₁‖ ≤ 4 * d * M' := by
    rw [norm_mul, norm_mul, norm_mul]
    calc _ ≤ 2 * 2 * d * M' := by gcongr
      _ = _ := by ring
  rw [sub_right_comm]
  exact (norm_sub_le _ _).trans (add_le_add (norm_scaled_sub_le h1 q1 q2) h5)

/-- `qₛ = (−i)ˢQₛ(p)`. -/
noncomputable def lgcW (t : ℂ) (s : ℕ) : ℂ := (-I) ^ s * lgcQ t s

/-- The expansions of the three normalized solutions. -/
theorem exists_wreg_bound {ρ₀ δ c₀ : ℝ} (hρ : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc₀ : 0 < c₀) (n : ℕ) : ∃ C R₀ u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → pcflr μ ≠ 0 ∧
    ∀ t : ℂ, WReg ρ₀ δ t → -(lgξ 1 t).im ≤ π / 2 - c₀ → ‖lgp 1 t‖ ≤ R₀ ∧
    ‖pcwω * lgρ 1 t * cexp (-(((μ ^ 2 : ℝ) : ℂ) * (I * lgξ 1 t))) * ((pcfWVc μ t + I * pcfWUc μ t) / 2) - ∑ s ∈ Finset.range n, (-1) ^ s * lgcW t s / ((μ ^ 2 : ℝ) : ℂ) ^ s‖ ≤ C / (μ ^ 2) ^ n ∧
    (t.im ≤ 3 / 2 * (t.re - 1) → ‖I * (pcwω * lgρ 1 t * cexp (((μ ^ 2 : ℝ) : ℂ) * (I * lgξ 1 t))) * ((pcfWVc μ t - I * pcfWUc μ t) / 2) - ∑ s ∈ Finset.range n, lgcW t s / ((μ ^ 2 : ℝ) : ℂ) ^ s‖ ≤ C / (μ ^ 2) ^ n) ∧
    (3 / 2 * (t.re - 1) < t.im → ‖pcwω * lgρ 1 t * cexp (((μ ^ 2 : ℝ) : ℂ) * (I * lgξ 1 t)) * pcfWUc μ t - ∑ s ∈ Finset.range n, lgcW t s / ((μ ^ 2 : ℝ) : ℂ) ^ s‖ ≤ C / (μ ^ 2) ^ n) := by
  have hπ := Real.pi_gt_three
  have hm : 0 < ρ₀ * δ / 900 := by positivity
  obtain ⟨C₀, M, u₁, hC₀, hM, hu₁, h⟩ := exists_ray_bound_complex (c := -I) (Or.inr rfl) hm n
  obtain ⟨u₂, hu₂, h'⟩ := pcflr_bound
  -- a common bound for the exponentially small quantities
  set c := min (2 * c₀) π with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  set D := (n ! : ℝ) / c ^ n with hD
  have hD0 : 0 < D := by positivity
  refine ⟨2 * D * (M + C₀) + C₀ + (6 * D * (M + C₀) + C₀ + 4 * D * (M + C₀)), 1 + 1 / (ρ₀ * δ / 900), max u₁ u₂, by positivity, hu₁.trans (le_max_left _ _), fun μ hμ hu => ?_⟩
  obtain ⟨g1, g2, -, -, g5⟩ := h μ hμ ((le_max_left _ _).trans hu)
  obtain ⟨l0, l1, -⟩ := h' μ hμ ((le_max_right _ _).trans hu)
  have hu1 : 1 ≤ μ ^ 2 := hu₁.trans ((le_max_left _ _).trans hu)
  refine ⟨l0, fun t ht hξ => ?_⟩
  set u := μ ^ 2 with hudef
  have hu0 : 0 < u := by positivity
  have hsmall : Real.exp (-(c * u)) ≤ D / u ^ n := by
    have h3 := exp_neg_le_div_pow (u := c * u) (by positivity) n
    rwa [mul_pow, ← div_div] at h3
  have hb0 : 0 ≤ C₀ / u ^ n := by positivity
  have hb1 : C₀ / u ^ n ≤ C₀ := div_le_self hC₀ (one_le_pow₀ hu1)
  have hexp1 : Real.exp (-(π * u)) ≤ D / u ^ n := (Real.exp_le_exp.2 (by nlinarith [min_le_right (2 * c₀) π])).trans hsmall
  have hl1 : ‖pcfl μ / pcflr μ - 1‖ ≤ 2 * (D / u ^ n) := l1.trans (by linarith)
  have hl1' : ‖pcfl μ / pcflr μ‖ ≤ 2 := by
    have h3 := norm_add_le (pcfl μ / pcflr μ - 1) 1
    rw [sub_add_cancel, norm_one] at h3
    have h4 := exp_neg_le_div_pow (u := π * u) (by positivity) 1
    rw [Nat.factorial_one, Nat.cast_one, pow_one] at h4
    have h5 : 1 / (π * u) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by nlinarith)
    linarith
  obtain ⟨L1, L2, L3⟩ := ht.lines hρ hδ hρ1 hδ1
  obtain ⟨⟨d1, d2, d3⟩, D2, e1, e2, e3⟩ := ht.data hρ hδ hδ1
  obtain ⟨hq, -⟩ := ht.up hρ hδ hδ1
  have hρ0 : lgρ 1 t ≠ 0 := fun h0 => hq (by rw [← lgr_sq, ← lgρ_sq, h0]; ring)
  obtain ⟨n0, n1, n2⟩ := pcwε_facts
  have n3 : cexp (π / 8 * I) = pcwε⁻¹ := eq_inv_of_mul_eq_one_right n2
  have hlc : (pcflr μ : ℂ) ≠ 0 := ofReal_ne_zero.2 l0
  obtain ⟨v1, v2, v3⟩ := pcfZW_eq_UV l0 t
  have hp : ‖lgp 1 t‖ ≤ 1 + 1 / (ρ₀ * δ / 900) := by
    have h7 := L1 _ le_rfl
    rw [re_add_im] at h7
    have := lgp_norm_sq_le (by simp) h7.1 hm ((le_mul_of_one_le_right hm.le (by nlinarith [sq_nonneg (pcwω * t).re])).trans h7.2.2)
    rwa [d3] at this
  have sgn (s : ℕ) : (-1 : ℂ) ^ s * (-I) ^ s = I ^ s := by rw [← mul_pow]; congr 1; ring
  have hE8 : cexp (-((u : ℂ) * (π / 8))) * (Real.exp (π * u / 8) : ℝ) = 1 := by rw [ofReal_exp, ← Complex.exp_add]; push_cast; rw [show -((u : ℂ) * (π / 8)) + π * u / 8 = 0 by ring, Complex.exp_zero]
  have hEE : cexp ((u : ℂ) * (I * lgξ 1 t)) * cexp (-((u : ℂ) * (I * lgξ 1 t))) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hzc := pcfZc_pos_a (μ := μ)
  rw [← hudef, n3] at hzc
  -- `Z(t)`
  obtain ⟨⟨k1, -⟩, k2, -⟩ := g5 (pcwω * t) L1
  rw [d3, neg_neg] at k1 k2
  have S1 : lgS lgQ I n u (lgp 1 t) = ∑ s ∈ Finset.range n, (-1) ^ s * lgcW t s / (u : ℂ) ^ s :=
    Finset.sum_congr rfl fun s _ => by rw [lgcW, ← mul_assoc, sgn]; rfl
  rw [S1] at k1 k2
  have z1 := (pcfZW_eq_lg_complex (c := -I) (a := 1 / 2 * μ ^ 2) hμ (by push_cast; ring) t (by rw [d1]; exact mul_ne_zero n0 hρ0) _ g1).1
  rw [v1, ← hudef, hzc, d1, d2] at z1
  generalize lgY (-I) u (pcfLG (-I) μ) (pcwω * t) / (lgH (-I) μ * pcfgc (-I) μ) = Y₁ at k1 z1
  have E1 : cexp (-((u : ℂ) * (-(I * lgξ 1 t) + π / 8))) = cexp ((u : ℂ) * (I * lgξ 1 t)) * cexp (-((u : ℂ) * (π / 8))) := by rw [← Complex.exp_add]; congr 1; ring
  have f1 : pcwω * lgρ 1 t * cexp (-((u : ℂ) * (I * lgξ 1 t))) * ((pcfWVc μ t + I * pcfWUc μ t) / 2) = pcfl μ / pcflr μ * Y₁ := by
    rw [div_mul_eq_mul_div, eq_div_iff hlc]
    have : pcwω * lgρ 1 t * cexp (-((u : ℂ) * (I * lgξ 1 t))) * ((pcfWVc μ t + I * pcfWUc μ t) / 2) * pcflr μ = pcwω * lgρ 1 t * cexp (-((u : ℂ) * (I * lgξ 1 t))) * (pcflr μ * (pcfWVc μ t + I * pcfWUc μ t) / 2) := by ring
    rw [this, z1, E1, ← n1]
    generalize cexp ((u : ℂ) * (I * lgξ 1 t)) = A at *
    generalize cexp (-((u : ℂ) * (I * lgξ 1 t))) = B at *
    generalize cexp (-((u : ℂ) * (π / 8))) = A' at *
    generalize ((Real.exp (π * u / 8) : ℝ) : ℂ) = B' at *
    field_simp
    linear_combination (Y₁ * A' * B') * hEE + Y₁ * hE8
  have w {a : ℝ} (ha : a ≤ 2 * D * (M + C₀) + C₀ + (6 * D * (M + C₀) + C₀ + 4 * D * (M + C₀))) : a / u ^ n ≤ (2 * D * (M + C₀) + C₀ + (6 * D * (M + C₀) + C₀ + 4 * D * (M + C₀))) / u ^ n :=
    div_le_div_of_nonneg_right ha (by positivity)
  have hMC : 0 ≤ M + C₀ := by positivity
  have hDM : 0 ≤ D * (M + C₀) := by positivity
  have gen {Y T : ℂ} (h1 : ‖Y - T‖ ≤ C₀ / u ^ n) (h2 : ‖T‖ ≤ M) {α : ℂ} (hα : ‖α - 1‖ ≤ 2 * (D / u ^ n)) : ‖α * Y - T‖ ≤ (2 * D * (M + C₀) + C₀) / u ^ n := by
    refine (norm_scaled_sub_le hα h1 h2).trans ?_
    have : 2 * (D / u ^ n) * (M + C₀ / u ^ n) ≤ 2 * (D / u ^ n) * (M + C₀) := by gcongr
    refine (add_le_add_left this _).trans_eq ?_
    ring
  refine ⟨hp, ?_, fun hA => ?_, fun hB => ?_⟩
  · rw [f1]; exact (gen k1 k2 hl1).trans (w (by linarith))
  · -- `Z̄`
    obtain ⟨a1, a2, L⟩ := L2 hA
    obtain ⟨b1, b2, b3⟩ := D2 a1 a2
    obtain ⟨⟨q1, -⟩, q2, -⟩ := g5 (pcwω * conj t) L
    rw [b3, neg_neg] at q1 q2
    have S2 : conj (lgS lgQ I n u (conj (lgp 1 t))) = ∑ s ∈ Finset.range n, lgcW t s / (u : ℂ) ^ s := by
      rw [lgS, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have : conj (aeval (conj (lgp 1 t)) (lgQ s)) = aeval (lgp 1 t) (lgQ s) := by
        have h9 := Polynomial.aeval_algHom_apply (conjAe.toAlgHom.restrictScalars ℚ) (conj (lgp 1 t)) (lgQ s)
        have h10 : (conjAe.toAlgHom.restrictScalars ℚ) (conj (lgp 1 t)) = lgp 1 t := conj_conj _
        rw [h10] at h9; exact h9.symm
      rw [map_div₀, map_mul, map_pow, map_pow, conj_I, conj_ofReal, this, lgcW, lgcQ]
    have z2 := (pcfZW_eq_lg_complex (c := -I) (a := 1 / 2 * μ ^ 2) hμ (by push_cast; ring) (conj t) (by rw [b1]; exact mul_ne_zero n0 ((_root_.map_ne_zero _).2 hρ0)) _ g1).1
    rw [← hudef, hzc, b1, b2] at z2
    generalize lgY (-I) u (pcfLG (-I) μ) (pcwω * conj t) / (lgH (-I) μ * pcfgc (-I) μ) = Y₂ at q1 z2
    have cε : conj pcwε = pcwε⁻¹ := by rw [← n3, pcwε, ← Complex.exp_conj]; congr 1; simp [map_ofNat]
    have z3 := congrArg conj z2
    rw [v2] at z3
    have E2 : conj (cexp (-((u : ℂ) * (-(I * conj (lgξ 1 t)) + π / 8)))) = cexp (-((u : ℂ) * (I * lgξ 1 t))) * cexp (-((u : ℂ) * (π / 8))) := by
      rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1; simp [map_ofNat]; ring
    simp only [map_mul, map_div₀, conj_ofReal, map_inv₀, cε, inv_inv, conj_conj, E2] at z3
    have f2 : I * (pcwω * lgρ 1 t * cexp ((u : ℂ) * (I * lgξ 1 t))) * ((pcfWVc μ t - I * pcfWUc μ t) / 2) = conj (pcfl μ / pcflr μ * Y₂) := by
      rw [map_mul, map_div₀, conj_ofReal, div_mul_eq_mul_div, eq_div_iff hlc]
      have : I * (pcwω * lgρ 1 t * cexp ((u : ℂ) * (I * lgξ 1 t))) * ((pcfWVc μ t - I * pcfWUc μ t) / 2) * pcflr μ = I * (pcwω * lgρ 1 t * cexp ((u : ℂ) * (I * lgξ 1 t))) * (pcflr μ * (pcfWVc μ t - I * pcfWUc μ t) / 2) := by ring
      rw [this, z3]
      have hωε : pcwε ^ 4 = -I := by rw [show pcwε ^ 4 = (pcwε ^ 2) ^ 2 by ring, n1, pcwω_facts.2.1]
      rw [← n1]
      generalize cexp ((u : ℂ) * (I * lgξ 1 t)) = A at *
      generalize cexp (-((u : ℂ) * (I * lgξ 1 t))) = B at *
      generalize cexp (-((u : ℂ) * (π / 8))) = A' at *
      generalize ((Real.exp (π * u / 8) : ℝ) : ℂ) = B' at *
      generalize conj Y₂ = Y' at *
      generalize conj (pcfl μ) = l' at *
      field_simp
      linear_combination (I * A * l' * B' * B * A' * Y') * hωε - (A * l' * B' * B * A' * Y') * I_sq + (l' * Y' * A' * B') * hEE + l' * Y' * hE8
    rw [f2, ← S2, ← map_sub, RCLike.norm_conj]
    exact (gen q1 q2 hl1).trans (w (by linarith))
  · -- `U` from `Z(−t)`
    obtain ⟨⟨q1, -⟩, q2, -⟩ := g5 (pcwω * -t) (L3 hB)
    rw [e3, neg_neg] at q1 q2
    have S3 : lgS lgQ I n u (-lgp 1 t) = ∑ s ∈ Finset.range n, lgcW t s / (u : ℂ) ^ s := by
      refine Finset.sum_congr rfl fun s _ => ?_
      have h5 := congrArg (Polynomial.aeval (lgp 1 t)) (lgQ_comp_neg s)
      rw [Polynomial.aeval_comp] at h5
      simp only [map_neg, aeval_X, map_mul, map_pow, map_one] at h5
      rw [h5, lgcW, lgcQ, ← mul_assoc, ← mul_pow]; congr 3; ring
    rw [S3] at q1 q2
    have z2 := (pcfZW_eq_lg_complex (c := -I) (a := 1 / 2 * μ ^ 2) hμ (by push_cast; ring) (-t) (by rw [e1]; exact mul_ne_zero n0 hρ0) _ g1).1
    rw [v3, ← hudef, hzc, e1, e2] at z2
    generalize lgY (-I) u (pcfLG (-I) μ) (pcwω * -t) / (lgH (-I) μ * pcfgc (-I) μ) = Y₃ at q1 z2
    obtain ⟨k0, -⟩ := dlmf_12_14_5 (1 / 2 * u)
    obtain ⟨kk, -, -⟩ := pcfk_facts (1 / 2 * u)
    have hEh : Real.exp (π * (1 / 2 * u)) = Real.exp (π * u / 2) := by congr 1; ring
    rw [hEh] at kk
    have hEp := Real.exp_pos (π * u / 2)
    set K := pcfk (1 / 2 * u) with hK
    have hkc : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 k0.ne'
    have k2' : 1 - K ^ 2 = 2 * Real.exp (π * u / 2) * K := by rw [← kk]; field_simp
    have hKsq : K ^ 2 ≤ Real.exp (-(π * u)) := by
      have h3 : K * Real.exp (π * u / 2) ≤ 1 := by nlinarith [sq_nonneg K]
      have h4 : Real.exp (-(π * u)) = (Real.exp (π * u / 2))⁻¹ ^ 2 := by rw [← Real.exp_neg, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
      rw [h4]
      exact pow_le_pow_left₀ k0.le (by rw [← one_div, le_div_iff₀ hEp]; exact h3) 2
    have hK1 : (1 : ℂ) + K ^ 2 ≠ 0 := by
      rw [show (1 : ℂ) + K ^ 2 = ((1 + K ^ 2 : ℝ) : ℂ) by push_cast; rfl]; exact ofReal_ne_zero.2 (by positivity)
    have E3 : cexp (-((u : ℂ) * (I * lgξ 1 t - 3 * π / 8))) = cexp (-((u : ℂ) * (I * lgξ 1 t))) * (cexp (-((u : ℂ) * (π / 8))) * (Real.exp (π * u / 2) : ℝ)) := by
      rw [ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have f3 : pcwω * lgρ 1 t * cexp ((u : ℂ) * (I * lgξ 1 t)) * pcfWUc μ t = (pcfl μ / pcflr μ * (((1 - K ^ 2) / (1 + K ^ 2) : ℝ) : ℂ)) * Y₃ -
        pcfl μ / pcflr μ * (2 * I / (1 + K ^ 2)) * (K ^ 2 * cexp ((u : ℂ) * (I * lgξ 1 t)) ^ 2) * Y₁ := by
      have hU : pcfWUc μ t * (1 + K ^ 2) = 2 * K / pcflr μ * (pcflr μ * ((K : ℂ)⁻¹ * pcfWUc μ t + I * K * pcfWVc μ t) / 2) - 2 * I * K ^ 2 / pcflr μ * (pcflr μ * (pcfWVc μ t + I * pcfWUc μ t) / 2) := by
        field_simp; linear_combination (pcfWUc μ t * K ^ 2) * I_sq
      rw [z2, z1, E1, E3] at hU
      have k2c : (1 : ℂ) - K ^ 2 = 2 * (Real.exp (π * u / 2) : ℝ) * K := by exact_mod_cast congrArg Complex.ofReal k2'
      have hU2 : pcfWUc μ t = (2 * K / pcflr μ * (pcfl μ * (Real.exp (π * u / 8) : ℝ) * pcwε⁻¹ * (cexp (-((u : ℂ) * (I * lgξ 1 t))) * (cexp (-((u : ℂ) * (π / 8))) * (Real.exp (π * u / 2) : ℝ)) / (pcwε * lgρ 1 t)) * Y₃) -
          2 * I * K ^ 2 / pcflr μ * (pcfl μ * (Real.exp (π * u / 8) : ℝ) * pcwε⁻¹ * (cexp ((u : ℂ) * (I * lgξ 1 t)) * cexp (-((u : ℂ) * (π / 8))) / (pcwε * lgρ 1 t)) * Y₁)) / (1 + K ^ 2) := by
        rw [eq_div_iff hK1]; exact hU
      rw [hU2, ofReal_div, show ((1 - K ^ 2 : ℝ) : ℂ) = 2 * (Real.exp (π * u / 2) : ℝ) * K by push_cast at k2c ⊢; exact k2c, show ((1 + K ^ 2 : ℝ) : ℂ) = 1 + K ^ 2 by push_cast; rfl, ← n1]
      generalize cexp ((u : ℂ) * (I * lgξ 1 t)) = A at *
      generalize cexp (-((u : ℂ) * (I * lgξ 1 t))) = B at *
      generalize cexp (-((u : ℂ) * (π / 8))) = A' at *
      generalize ((Real.exp (π * u / 8) : ℝ) : ℂ) = B' at *
      generalize ((Real.exp (π * u / 2) : ℝ) : ℂ) = G at *
      field_simp
      linear_combination (G * Y₃ * A' * B') * hEE + (G * Y₃ - I * K * A ^ 2 * Y₁) * hE8
    have hK2 : K ^ 2 ≤ D / u ^ n := hKsq.trans hexp1
    have h3 : ‖(K : ℂ) ^ 2 * cexp ((u : ℂ) * (I * lgξ 1 t)) ^ 2‖ ≤ D / u ^ n := by
      rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg k0.le, Complex.norm_exp, re_ofReal_mul, I_mul_re, ← Real.exp_natCast_mul]
      refine (mul_le_mul_of_nonneg_right hKsq (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      refine (Real.exp_le_exp.2 ?_).trans hsmall
      have h4 := min_le_left (2 * c₀) π
      have h5 := mul_le_mul_of_nonneg_left hξ hu0.le
      have h6 := mul_le_mul_of_nonneg_right h4 hu0.le
      push_cast; rw [hc]; nlinarith
    have hY₁n : ‖Y₁‖ ≤ M + C₀ := by have := norm_add_le (Y₁ - _) _ |>.trans (add_le_add k1 k2); rw [sub_add_cancel] at this; linarith
    rw [f3]
    have r1 := wreg_U_step hl1 hl1' hK2 h3 q1 q2 hY₁n
    have r3 : 6 * (D / u ^ n) * (M + C₀ / u ^ n) ≤ 6 * (D / u ^ n) * (M + C₀) := by gcongr
    refine r1.trans (le_trans (?_ : _ ≤ (6 * D * (M + C₀) + C₀ + 4 * D * (M + C₀)) / u ^ n) (w (by linarith)))
    have e9 : (6 * D * (M + C₀) + C₀ + 4 * D * (M + C₀)) / u ^ n = 6 * (D / u ^ n) * (M + C₀) + C₀ / u ^ n + 4 * (D / u ^ n) * (M + C₀) := by ring
    rw [e9]; linarith

end Azurite.DLMF
