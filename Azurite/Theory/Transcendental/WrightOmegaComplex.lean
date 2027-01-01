/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Transcendental.LambertWComplex
public import Azurite.AzComplexBigExpFloat.LambertWSeries

@[expose] public section

/-!
# The complex Wright `ω` function: one real equation, irrationality, and bounds

For `b > 0`, `b ≠ π`, the value `w = ω(a + bi)` is the number in the upper half-plane with `w + ln w = a + bi`, so it is a point `LamPt` for
`e^(a + bi)` and the argument `b` (`lamPt_wrightOmega`), and `v = Im w` is the zero of the increasing function

`H(m) = m cos δ/sin δ + ln (m/sin δ) − a`, `δ = b − m` (`lamH_exp`).

* `irrational_wrightOmega`: both parts are irrational for rational `a` and `b ≠ 0`, by Schanuel's theorem.
* `wrightOmega_conj`: `ω(conj z) = conj ω(z)` off the lines `Im z = ±π`.
* `norm_wrightOmega_le`: `|ω(z)| ≤ 6 e^(Re z)` for `|Im z| < π` and small `e^(Re z)`.
* `ω(1) = 1` is the only algebraic value at an algebraic number; `wrightOmega_one_re`, `wrightOmega_one_im` are the bounds next to it.
-/

namespace Azurite

open Complex DLMF Set
open scoped Real ComplexConjugate

theorem exp_mk (a b : ℝ) : (⟨Real.exp a * Real.cos b, Real.exp a * Real.sin b⟩ : ℂ) = cexp ⟨a, b⟩ := by
  apply Complex.ext
  · rw [exp_re]
  · rw [exp_im]

theorem norm_exp_mk (a b : ℝ) : ‖(⟨Real.exp a * Real.cos b, Real.exp a * Real.sin b⟩ : ℂ)‖ = Real.exp a := by
  rw [exp_mk, norm_exp]

/-- The point `ω(a + bi)`. -/
theorem lamPt_wrightOmega {a b : ℝ} (hb : 0 < b) (hp : b ≠ π) :
    LamPt (Real.exp a * Real.cos b) (Real.exp a * Real.sin b) b (wrightOmega ⟨a, b⟩) := by
  have hL : ¬omegaLm (⟨a, b⟩ : ℂ) := fun h => by have : b = -π := h.1; linarith [Real.pi_pos]
  obtain ⟨h1, h2, -⟩ := wrightOmega_spec hL
  have hn := norm_exp_mk a b
  refine ⟨im_pos_of_add_log h1 h2 hb (Or.inl hp), by rw [hn]; exact Real.exp_pos a, ?_, by rw [hn], by rw [hn]⟩
  rw [hn, Real.log_exp]; exact h2

theorem wrightOmega_conj {a b : ℝ} (hb : 0 < b) (hp : b ≠ π) : wrightOmega ⟨a, -b⟩ = conj (wrightOmega ⟨a, b⟩) := by
  have h := lamPt_wrightOmega (a := a) hb hp
  have hL : ¬omegaLm (⟨a, -b⟩ : ℂ) := fun h' => hp (by have : -b = -π := h'.1; linarith)
  refine wrightOmega_eq hL ⟨?_, ?_, fun h' => ?_⟩
  · intro h'
    have := congrArg im h'
    have h2 := h.hw
    simp at this; linarith
  · rw [conj_add_log h.hw.ne', h.eq, norm_exp_mk, Real.log_exp]; rfl
  · have : -b = π := h'; linarith [Real.pi_pos]

theorem lamS_exp (a b m : ℝ) : lamS (Real.exp a * Real.cos b) (Real.exp a * Real.sin b) m = Real.exp a * Real.sin (b - m) := by
  unfold lamS; rw [Real.sin_sub]; ring

theorem lamC_exp (a b m : ℝ) : lamC (Real.exp a * Real.cos b) (Real.exp a * Real.sin b) m = Real.exp a * Real.cos (b - m) := by
  unfold lamC; rw [Real.cos_sub]; ring

theorem lamH_exp {a b m : ℝ} (hm : 0 < m) (hs : 0 < Real.sin (b - m)) :
    lamH (Real.exp a * Real.cos b) (Real.exp a * Real.sin b) m
      = m * Real.cos (b - m) / Real.sin (b - m) + Real.log (m / Real.sin (b - m)) - a := by
  have he := Real.exp_pos a
  unfold lamH
  rw [lamS_exp, lamC_exp, mul_left_comm, mul_div_mul_left _ _ he.ne', mul_comm (Real.exp a), ← div_div,
    Real.log_div (by positivity) he.ne', Real.log_exp]
  ring

/-- The parts of `ω(a + bi)`, from the imaginary part. -/
theorem LamPt.omega_re {a b : ℝ} {w : ℂ} (h : LamPt (Real.exp a * Real.cos b) (Real.exp a * Real.sin b) b w) :
    w.re = w.im * Real.cos (b - w.im) / Real.sin (b - w.im) ∧ w.re = a - Real.log (w.im / Real.sin (b - w.im)) := by
  have hs : 0 < Real.sin (b - w.im) := Real.sin_pos_of_pos_of_lt_pi h.im_mem.1 h.im_mem.2
  have h1 := h.re_eq
  rw [lamS_exp, lamC_exp, mul_left_comm, mul_div_mul_left _ _ (Real.exp_pos a).ne'] at h1
  refine ⟨h1, ?_⟩
  have h2 : ‖w‖ = w.im / Real.sin (b - w.im) := by
    rw [eq_div_iff hs.ne', ← h.arg_eq]; exact norm_mul_sin_arg w
  have h3 := congrArg re h.eq
  rw [add_log_re, norm_exp_mk, Real.log_exp, h2] at h3
  simp only at h3
  linarith

/-! ### Irrationality -/

theorem irrational_wrightOmega_aux {a b : ℚ} {w : ℂ} (hw : 0 < w.im) (h : w + log w = ⟨a, b⟩) (hα : 0 < (b : ℝ) - w.im) :
    Irrational w.im ∧ Irrational w.re := by
  have hw0 : w ≠ 0 := fun h' => by rw [h'] at hw; simp at hw
  -- `s = ln |w|` and `α = arg w`
  set s : ℝ := a - w.re with hs
  set α : ℝ := b - w.im with hα'
  have hl : log w = s + α * I := by
    have h1 : log w = ⟨a, b⟩ - w := by rw [← h]; ring
    rw [h1]; apply Complex.ext <;> simp [hs, hα']
  have he : cexp s * cexp (α * I) = w := by rw [← Complex.exp_add, ← hl, exp_log hw0]
  have hn : cexp s * cexp s = (w.re : ℂ) * w.re + w.im * w.im := by
    have h1 : Real.exp s = ‖w‖ := by
      have := congrArg re hl
      rw [log_re] at this
      simp at this
      rw [← this, Real.exp_log (norm_pos_iff.mpr hw0)]
    rw [← ofReal_exp, h1]
    have h2 : ‖w‖ * ‖w‖ = w.re * w.re + w.im * w.im := by rw [← _root_.sq, ← normSq_eq_norm_sq, normSq_apply]
    exact_mod_cast h2
  have hα0 : α ≠ 0 := hα.ne'
  have hsne : cexp s ≠ 0 := Complex.exp_ne_zero _
  have hw' : w = w.re + w.im * I := (re_add_im w).symm
  -- everything is algebraic over the field of the parts
  have key : ∀ T : Set ℂ, AlgOver T (w.re : ℂ) → AlgOver T (w.im : ℂ) →
      AlgOver T (s : ℂ) ∧ AlgOver T (α : ℂ) ∧ AlgOver T (cexp s) ∧ AlgOver T (cexp (α * I)) := fun T h1 h2 => by
    have e1 : AlgOver T (cexp s) := .of_pow two_pos (by rw [_root_.sq, hn]; exact (h1.mul h1).add (h2.mul h2))
    refine ⟨?_, ?_, e1, ?_⟩
    · have : (s : ℂ) = (a : ℂ) + -(w.re : ℂ) := by rw [hs]; push_cast; ring
      rw [this]; exact (AlgOver.rat a).add h1.neg
    · have : (α : ℂ) = (b : ℂ) + -(w.im : ℂ) := by rw [hα']; push_cast; ring
      rw [this]; exact (AlgOver.rat b).add h2.neg
    · have : cexp (α * I) = w * (cexp s)⁻¹ := by rw [eq_mul_inv_iff_mul_eq₀ hsne, mul_comm]; exact he
      rw [this, hw']; exact (h1.add (h2.mul .I)).mul (by simpa using e1.inv)
  have final : ∀ t : ℂ, AlgOver {t} (w.re : ℂ) → AlgOver {t} (w.im : ℂ) →
      (AlgOver ∅ (w.re : ℂ) ∨ AlgOver ∅ (w.im : ℂ)) → False := fun t h1 h2 h3 => by
    by_cases hs0 : s = 0
    · -- `|w| = 1`, so both parts are algebraic
      have h4 : (w.re : ℂ) * w.re + w.im * w.im = 1 := by rw [← hn, hs0]; simp
      have hre : (w.re : ℂ) = a := by have : w.re = a := by linarith
                                      rw [this]; simp
      have g1 : AlgOver ∅ (w.re : ℂ) := by rw [hre]; exact .rat a
      have g2 : AlgOver ∅ (w.im : ℂ) := .of_pow two_pos (by
        rw [show (w.im : ℂ) ^ 2 = (1 : ℚ) + -((w.re : ℂ) * w.re) by push_cast; linear_combination h4]
        exact (AlgOver.rat 1).add (g1.mul g1).neg)
      obtain ⟨-, k2, -, k4⟩ := key ∅ g1 g2
      have h := le_card_of_schanuel (n := 1) (z := ![(α : ℂ) * I]) (by
          rw [linearIndependent_unique_iff]
          simpa using hα0) ∅
        (fun i => by fin_cases i; exact k2.mul .I) (fun i => by fin_cases i; exact k4)
      simp at h
    · obtain ⟨k1, k2, k3, k4⟩ := key {t} h1 h2
      have h := le_card_of_schanuel (linearIndependent_real_I hs0 hα0) {t}
        (fun i => by fin_cases i; exacts [k1, k2.mul .I]) (fun i => by fin_cases i; exacts [k3, k4])
      rw [Cardinal.mk_singleton] at h
      norm_num at h
  constructor
  · rintro ⟨q, hq⟩
    have : ∀ T : Set ℂ, AlgOver T (w.im : ℂ) := fun T => by rw [← hq]; simpa using AlgOver.rat q
    exact final w.re (.of_mem rfl) (this _) (Or.inr (this _))
  · rintro ⟨q, hq⟩
    have : ∀ T : Set ℂ, AlgOver T (w.re : ℂ) := fun T => by rw [← hq]; simpa using AlgOver.rat q
    exact final w.im (this _) (.of_mem rfl) (Or.inl (this _))

/-- **The parts of `ω(a + bi)` are irrational** for rational `a` and `b > 0`. -/
theorem irrational_wrightOmega {a b : ℚ} {w : ℂ} (h : LamPt (Real.exp a * Real.cos b) (Real.exp a * Real.sin b) b w) :
    Irrational w.im ∧ Irrational w.re :=
  irrational_wrightOmega_aux h.hw (by rw [h.eq, norm_exp_mk, Real.log_exp]) h.im_mem.1

/-! ### Tiny values -/

/-- `ω(z)` is about `e^z` for `|Im z| < π` and a very negative `Re z`. -/
theorem norm_wrightOmega_le {a b : ℝ} (hb : |b| < π) (ha : 3 * Real.exp a ≤ 1 / 2) : ‖wrightOmega ⟨a, b⟩‖ ≤ 6 * Real.exp a := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hb
  have hp := Real.pi_pos
  have hu : unwinding ⟨a, b⟩ = 0 := by
    unfold unwinding
    rw [Int.ceil_eq_iff]
    simp only
    constructor
    · rw [Int.cast_zero, zero_sub, lt_div_iff₀ (by positivity)]; linarith
    · rw [Int.cast_zero, div_le_iff₀ (by positivity)]; linarith
  have hn : ‖cexp ⟨a, b⟩‖ = Real.exp a := norm_exp _
  have h := norm_lambertW_sub_le (z := cexp ⟨a, b⟩) (by rw [hn]; exact ha) 1
  rw [wrightOmega_eq_lambertW, hu]
  simp only [Finset.range_one, Finset.sum_singleton, dWc, ↓reduceIte, mul_zero, zero_sub, norm_neg, hn, pow_one] at h
  linarith

/-! ### Next to `ω(1) = 1` -/

/-- `1 − b² ≤ Re ω(1 + bi) ≤ 1 − b²/32` for `0 < b ≤ 1/4`, if `Im ω(1 + bi) ≥ b/2`. -/
theorem wrightOmega_one_re {b : ℝ} {w : ℂ} (h : LamPt (Real.exp 1 * Real.cos b) (Real.exp 1 * Real.sin b) b w) (hb1 : b ≤ 1 / 4)
    (hv : b / 2 ≤ w.im) : 1 - b ^ 2 ≤ w.re ∧ w.re ≤ 1 - b ^ 2 / 32 := by
  have hvb : w.im < b := by linarith [h.im_mem.1]
  have hv0 := h.hw
  have h3 := congrArg re h.eq
  rw [add_log_re, norm_exp_mk, Real.log_exp] at h3
  simp only at h3
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr fun h' => by rw [h'] at hv0; simp at hv0
  have hsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
  have hre : w.re ≤ ‖w‖ := re_le_norm w
  have hL0 : w.re ≤ 1 := by
    by_contra hc
    have := Real.log_nonneg (show 1 ≤ ‖w‖ by linarith)
    linarith
  have hL2 : Real.log ‖w‖ ≤ w.im ^ 2 / 2 := by
    have h4 : 2 * Real.log ‖w‖ = Real.log (‖w‖ ^ 2) := by rw [Real.log_pow]; push_cast; ring
    have h5 := Real.log_le_sub_one_of_pos (show 0 < ‖w‖ ^ 2 by positivity)
    have h6 : -1 < w.re := by
      by_contra hc
      have h7 : Real.log ‖w‖ ≤ ‖w‖ - 1 := Real.log_le_sub_one_of_pos hw0
      have h8 : ‖w‖ ≤ |w.re| + |w.im| := norm_le_abs_re_add_abs_im w
      rw [abs_of_neg (by linarith), abs_of_pos hv0] at h8
      linarith
    nlinarith
  refine ⟨by nlinarith, ?_⟩
  set L := Real.log ‖w‖ with hL
  have hL1 : 0 ≤ L := by linarith
  have h9 : L ≤ 1 / 32 := by nlinarith
  have e1 : Real.exp (2 * L) = ‖w‖ ^ 2 := by rw [two_mul, Real.exp_add, hL, Real.exp_log hw0]; ring
  have e2 : Real.exp (2 * L) ≤ 1 + 2 * L + (2 * L) ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := 2 * L) (by rw [abs_of_nonneg (by linarith)]; linarith)
    linarith [(abs_le.mp this).2]
  have e3 : w.re = 1 - L := by linarith
  rw [e1, hsq, e3] at e2
  nlinarith

/-- `b/2 + b³/1024 ≤ Im ω(1 + bi) ≤ b/2 + b³` for `0 < b ≤ 1/4`. -/
theorem wrightOmega_one_im {b : ℝ} {w : ℂ} (h : LamPt (Real.exp 1 * Real.cos b) (Real.exp 1 * Real.sin b) b w) (hb0 : 0 < b)
    (hb1 : b ≤ 1 / 4) : b / 2 + b ^ 3 / 1024 ≤ w.im ∧ w.im ≤ b / 2 + b ^ 3 := by
  have hp := Real.pi_gt_three
  obtain ⟨x, rfl⟩ : ∃ x, b = 2 * x := ⟨b / 2, by ring⟩
  have hx0 : 0 < x := by linarith
  have hx1 : x ≤ 1 / 8 := by linarith
  have x2 : x ^ 2 ≤ 1 / 64 := by nlinarith
  have x3 : 0 < x ^ 3 := by positivity
  have x31 : x ^ 3 ≤ x / 64 := by nlinarith
  constructor
  · -- `H < 0`
    set m := x + x ^ 3 / 128 with hm
    have hm' : 2 * x / 2 + (2 * x) ^ 3 / 1024 = m := by rw [hm]; ring
    rw [hm']
    set δ := x - x ^ 3 / 128 with hδ
    have hδ' : 2 * x - m = δ := by rw [hm, hδ]; ring
    have d0 : 0 < δ := by rw [hδ]; linarith
    have d1 : δ ≤ x := by rw [hδ]; linarith
    have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi d0 (by linarith)
    refine (h.lt_of_neg (by positivity) (by rw [hδ']; exact d0) (by rw [hδ']; linarith) ?_).le
    rw [lamH_exp (by positivity) (by rw [hδ']; exact hs), hδ']
    have hl := Real.log_le_sub_one_of_pos (show 0 < m / Real.sin δ by positivity)
    have b1 := Real.sin_bound (x := δ) (by rw [abs_of_pos d0]; linarith)
    have b2 := Real.cos_bound (x := δ) (by rw [abs_of_pos d0]; linarith)
    rw [abs_of_pos d0] at b1 b2
    have key : m * (1 + Real.cos δ) < 2 * Real.sin δ := by
      have c1 := (abs_le.mp b1).1
      have c2 := (abs_le.mp b2).2
      have hd4 : δ ^ 4 ≤ x ^ 3 / 8 := by
        calc δ ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ d0.le d1 4
          _ = x ^ 3 * x := by ring
          _ ≤ x ^ 3 * (1 / 8) := by gcongr
          _ = x ^ 3 / 8 := by ring
      have hd3 : (9 / 10) * x ^ 3 ≤ δ ^ 3 := by
        have h1 : (99 / 100) * x ≤ δ := by rw [hδ]; nlinarith
        calc (9 / 10) * x ^ 3 ≤ (99 / 100 * x) ^ 3 := by nlinarith
          _ ≤ δ ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
      have hmδ : m = δ + x ^ 3 / 64 := by rw [hm, hδ]; ring
      have hc : 1 + Real.cos δ ≤ 2 - δ ^ 2 / 2 + δ ^ 4 * (5 / 96) := by linarith
      have hm0 : 0 < m := by positivity
      have hm8 : m ≤ 1 / 7 := by rw [hm]; linarith
      calc m * (1 + Real.cos δ) ≤ m * (2 - δ ^ 2 / 2 + δ ^ 4 * (5 / 96)) := mul_le_mul_of_nonneg_left hc hm0.le
        _ ≤ 2 * δ + x ^ 3 / 32 - δ ^ 3 / 2 + δ ^ 4 * (5 / 96) := by
            have t1 : m * δ ^ 2 ≥ δ ^ 3 := by rw [hmδ]; nlinarith [sq_nonneg δ]
            have t2 : m * δ ^ 4 ≤ δ ^ 4 := by nlinarith [pow_pos d0 4]
            rw [hmδ] at t1 t2 ⊢
            nlinarith
        _ < 2 * Real.sin δ := by
            have hd5 : δ ^ 5 ≤ x ^ 3 / 64 := by
              calc δ ^ 5 = δ ^ 4 * δ := by ring
                _ ≤ x ^ 3 / 8 * (1 / 8) := by gcongr; linarith
                _ = x ^ 3 / 64 := by ring
            linarith
    have e : m * Real.cos δ / Real.sin δ + m / Real.sin δ < 2 := by
      rw [← add_div, div_lt_iff₀ hs]; linarith
    linarith
  · set m := x + 8 * x ^ 3 with hm
    have hm' : 2 * x / 2 + (2 * x) ^ 3 = m := by rw [hm]; ring
    rw [hm']
    set δ := x - 8 * x ^ 3 with hδ
    have hδ' : 2 * x - m = δ := by rw [hm, hδ]; ring
    have d0 : 0 < δ := by rw [hδ]; linarith
    have d1 : δ ≤ x := by rw [hδ]; linarith
    have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi d0 (by linarith)
    have hm0 : 0 < m := by positivity
    refine (h.gt_of_pos hm0 (by rw [hδ']; exact d0) (by rw [hδ']; linarith) ?_).le
    rw [lamH_exp hm0 (by rw [hδ']; exact hs), hδ']
    have hl := Real.one_sub_inv_le_log_of_pos (show 0 < m / Real.sin δ by positivity)
    rw [inv_div] at hl
    have hsl : Real.sin δ ≤ δ := Real.sin_le d0.le
    have hc : 1 - δ ^ 2 / 2 ≤ Real.cos δ := Real.one_sub_sq_div_two_le_cos
    have key : Real.sin δ ^ 2 < m ^ 2 * Real.cos δ := by
      have h1 : Real.sin δ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hs.le hsl 2
      have h2 : m ^ 2 * (1 - δ ^ 2 / 2) ≤ m ^ 2 * Real.cos δ := mul_le_mul_of_nonneg_left hc (by positivity)
      have h3 : m ^ 2 = δ ^ 2 + 32 * x ^ 4 := by rw [hm, hδ]; ring
      have h4 : m ≤ 9 / 8 * x := by rw [hm]; linarith
      have h5 : m ^ 2 * δ ^ 2 ≤ (9 / 8 * x) ^ 2 * x ^ 2 := by gcongr
      have h6 : 0 < x ^ 4 := by positivity
      nlinarith
    have e : Real.sin δ / m < m * Real.cos δ / Real.sin δ := by
      rw [div_lt_div_iff₀ hm0 hs]; nlinarith
    linarith

end Azurite
