/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter4.Section13Branch
public import Azurite.Theory.Transcendental.CpowGaussian

@[expose] public section

/-!
# The complex Lambert `W` function: one real equation, and irrationality

`LamPt x y b w`: `w` is in the upper half-plane and `w + ln w = ln |x + yi| + bi`, where `b > 0` is an argument of `x + yi`
(not necessarily the principal one).  All values `W_k(x + yi)` that are not real are such points, or their conjugates
(`lamPt_lambertW`, `lamPt_conj_lambertW`).

With `S(m) = y cos m − x sin m` and `C(m) = x cos m + y sin m`, the imaginary part `v` of `w` is the zero of

`H(m) = m C(m)/S(m) + ln (m/S(m))`,

which increases on the interval `max (0, b − π) < m < b`, where `S` is positive (`LamPt.lt_of_neg`, `LamPt.gt_of_pos`), and the real
part is `v C(v)/S(v)` (`LamPt.re_eq`).  Neither the logarithm nor the argument of `x + yi` appears in `H`.

For rational `x` and `y` both parts of `w` are irrational, by Schanuel's theorem (`LamPt.irrational_im`, `LamPt.irrational_re`).
-/

namespace Azurite

open Complex DLMF Set
open scoped Real ComplexConjugate

/-- `w` is in the upper half-plane, and `w + ln w = ln |x + yi| + bi`, where `b` is an argument of `x + yi ≠ 0`. -/
structure LamPt (x y b : ℝ) (w : ℂ) : Prop where
  hw : 0 < w.im
  hz : 0 < ‖(⟨x, y⟩ : ℂ)‖
  eq : w + log w = ⟨Real.log ‖(⟨x, y⟩ : ℂ)‖, b⟩
  hx : x = ‖(⟨x, y⟩ : ℂ)‖ * Real.cos b
  hy : y = ‖(⟨x, y⟩ : ℂ)‖ * Real.sin b

/-- `y cos m − x sin m`. -/
noncomputable def lamS (x y m : ℝ) : ℝ := y * Real.cos m - x * Real.sin m

/-- `x cos m + y sin m`. -/
noncomputable def lamC (x y m : ℝ) : ℝ := x * Real.cos m + y * Real.sin m

/-- `m C(m)/S(m) + ln (m/S(m))`. -/
noncomputable def lamH (x y m : ℝ) : ℝ := m * lamC x y m / lamS x y m + Real.log (m / lamS x y m)

namespace LamPt

variable {x y b : ℝ} {w : ℂ}

theorem lamS_eq (h : LamPt x y b w) (m : ℝ) : lamS x y m = ‖(⟨x, y⟩ : ℂ)‖ * Real.sin (b - m) := by
  unfold lamS
  rw [Real.sin_sub]
  linear_combination Real.cos m * h.hy - Real.sin m * h.hx

theorem lamC_eq (h : LamPt x y b w) (m : ℝ) : lamC x y m = ‖(⟨x, y⟩ : ℂ)‖ * Real.cos (b - m) := by
  unfold lamC
  rw [Real.cos_sub]
  linear_combination Real.cos m * h.hx + Real.sin m * h.hy

theorem arg_eq (h : LamPt x y b w) : arg w = b - w.im := by
  have := congrArg im h.eq
  rw [add_log_im] at this
  simp only at this
  linarith

/-- The interval that contains the imaginary part. -/
theorem im_mem (h : LamPt x y b w) : 0 < b - w.im ∧ b - w.im < π := by
  have := arg_mem_Ioo_of_im_pos h.hw
  rwa [h.arg_eq] at this

theorem lamH_eq (h : LamPt x y b w) {m : ℝ} (h0 : 0 < m) (h1 : 0 < b - m) (h2 : b - m < π) :
    lamH x y m = omegaG b (b - m) - Real.log ‖(⟨x, y⟩ : ℂ)‖ := by
  have hs : 0 < Real.sin (b - m) := Real.sin_pos_of_pos_of_lt_pi h1 h2
  have hz := h.hz
  unfold lamH omegaG
  rw [h.lamS_eq, h.lamC_eq, Real.log_div h0.ne' (by positivity), Real.log_mul hz.ne' hs.ne', sub_sub_cancel]
  have : m * (‖(⟨x, y⟩ : ℂ)‖ * Real.cos (b - m)) / (‖(⟨x, y⟩ : ℂ)‖ * Real.sin (b - m))
      = m * Real.cos (b - m) / Real.sin (b - m) := by field_simp
  rw [this]
  ring

theorem omegaG_eq (h : LamPt x y b w) :
    b - w.im ∈ omegaDom b ∧ omegaG b (b - w.im) = Real.log ‖(⟨x, y⟩ : ℂ)‖ := by
  have := omegaG_arg_of_upper h.hw h.eq
  rwa [h.arg_eq] at this

theorem lt_of_neg (h : LamPt x y b w) {m : ℝ} (h0 : 0 < m) (h1 : 0 < b - m) (h2 : b - m < π) (hH : lamH x y m < 0) :
    m < w.im := by
  rw [h.lamH_eq h0 h1 h2, sub_neg, ← h.omegaG_eq.2] at hH
  have := (strictAntiOn_omegaG b).lt_iff_gt (show b - m ∈ omegaDom b from ⟨h1, lt_min (by linarith) h2⟩) h.omegaG_eq.1
  linarith [this.mp hH]

theorem gt_of_pos (h : LamPt x y b w) {m : ℝ} (h0 : 0 < m) (h1 : 0 < b - m) (h2 : b - m < π) (hH : 0 < lamH x y m) :
    w.im < m := by
  rw [h.lamH_eq h0 h1 h2, sub_pos, ← h.omegaG_eq.2] at hH
  have := (strictAntiOn_omegaG b).lt_iff_gt h.omegaG_eq.1 (show b - m ∈ omegaDom b from ⟨h1, lt_min (by linarith) h2⟩)
  linarith [this.mp hH]

theorem lamH_ne_zero (h : LamPt x y b w) {m : ℝ} (h0 : 0 < m) (h1 : 0 < b - m) (h2 : b - m < π) (hm : m ≠ w.im) :
    lamH x y m ≠ 0 := fun hH => hm (by
  rw [h.lamH_eq h0 h1 h2, sub_eq_zero, ← h.omegaG_eq.2] at hH
  have := (strictAntiOn_omegaG b).injOn (show b - m ∈ omegaDom b from ⟨h1, lt_min (by linarith) h2⟩) h.omegaG_eq.1 hH
  linarith)

theorem lamS_pos (h : LamPt x y b w) : 0 < lamS x y w.im := by
  rw [h.lamS_eq]
  exact mul_pos h.hz (Real.sin_pos_of_pos_of_lt_pi h.im_mem.1 h.im_mem.2)

/-- **The real part.** -/
theorem re_eq (h : LamPt x y b w) : w.re = w.im * lamC x y w.im / lamS x y w.im := by
  have hs : 0 < Real.sin (b - w.im) := Real.sin_pos_of_pos_of_lt_pi h.im_mem.1 h.im_mem.2
  have hz := h.hz
  have h1 := norm_mul_cos_arg w
  have h2 := norm_mul_sin_arg w
  rw [h.arg_eq] at h1 h2
  rw [h.lamS_eq, h.lamC_eq, eq_div_iff (by positivity)]
  linear_combination (‖(⟨x, y⟩ : ℂ)‖ * Real.cos (b - w.im)) * h2 - (‖(⟨x, y⟩ : ℂ)‖ * Real.sin (b - w.im)) * h1

theorem mul_exp (h : LamPt x y b w) : w * exp w = ⟨x, y⟩ := by
  have hw0 : w ≠ 0 := fun h' => by have := h.hw; rw [h'] at this; simp at this
  have h1 := congrArg exp h.eq
  rw [Complex.exp_add, exp_log hw0] at h1
  rw [mul_comm, h1]
  have h2 : (⟨Real.log ‖(⟨x, y⟩ : ℂ)‖, b⟩ : ℂ) = (Real.log ‖(⟨x, y⟩ : ℂ)‖ : ℝ) + b * I := by
    apply Complex.ext <;> simp
  rw [h2, Complex.exp_add, ← ofReal_exp, Real.exp_log h.hz, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  apply Complex.ext
  · simpa [← ofReal_cos, ← ofReal_sin, -ofReal_cos, -ofReal_sin] using h.hx.symm
  · simpa [← ofReal_cos, ← ofReal_sin, -ofReal_cos, -ofReal_sin] using h.hy.symm

end LamPt

/-! ### Irrationality -/

/-- If `w e^w` is algebraic and `w` is not real, neither part of `w` is rational. -/
theorem irrational_of_mul_exp {w z : ℂ} (hw : w * exp w = z) (hz : z ≠ 0) (hza : IsAlgebraic ℚ z) (hzc : IsAlgebraic ℚ (conj z))
    (hi : w.im ≠ 0) : Irrational w.im ∧ Irrational w.re := by
  set u : ℂ := (w.re : ℂ) with hu
  set v : ℂ := (w.im : ℂ) with hv
  have hwe : w = u + v * I := (re_add_im w).symm
  have hvI : conj w = u - v * I := by apply Complex.ext <;> simp [hu, hv]
  have hv0 : v ≠ 0 := by rw [hv]; exact_mod_cast hi
  have hcz : conj w * exp (conj w) = conj z := by rw [← hw, map_mul, exp_conj]
  have hc0 : conj z ≠ 0 := by simpa using hz
  have hw0 : w ≠ 0 := fun h => hz (by rw [← hw, h, zero_mul])
  have hcw0 : conj w ≠ 0 := by simpa using hw0
  -- the exponentials of both parts, up to the factors `w` and `conj w`
  have e1 : exp u * exp u = z * conj z * (w⁻¹ * (conj w)⁻¹) := by
    rw [← hcz, ← hw, ← Complex.exp_add]
    have : exp w * exp (conj w) = exp (u + u) := by rw [← Complex.exp_add]; congr 1; rw [hvI, hwe]; ring
    rw [← this]
    field_simp
  have e2 : exp (v * I) * exp (v * I) = z * w⁻¹ * (conj w * (conj z)⁻¹) := by
    have h1 : exp (v * I) * exp (v * I) = exp w * (exp (conj w))⁻¹ := by
      rw [← Complex.exp_add, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; rw [hvI, hwe]; ring
    rw [h1, ← hcz, ← hw]
    field_simp
  -- if one of the parts is algebraic, all four numbers are algebraic over the field of the other one
  have key : ∀ T : Set ℂ, AlgOver T u → AlgOver T v → AlgOver T (exp u) ∧ AlgOver T (exp (v * I)) := fun T h1 h2 => by
    have hW : AlgOver T w := by rw [hwe]; exact h1.add (h2.mul .I)
    have hC : AlgOver T (conj w) := by rw [hvI, sub_eq_add_neg]; exact h1.add (h2.mul .I).neg
    have hZ : AlgOver T z := .of_isAlgebraic hza
    have hZ' : AlgOver T (conj z) := .of_isAlgebraic hzc
    refine ⟨.of_pow two_pos ?_, .of_pow two_pos ?_⟩ <;> rw [_root_.sq]
    · rw [e1]; exact (hZ.mul hZ').mul (hW.inv.mul hC.inv)
    · rw [e2]; exact (hZ.mul hW.inv).mul (hC.mul hZ'.inv)
  have two : ∀ t : ℂ, w.re ≠ 0 → AlgOver {t} u → AlgOver {t} v → False := fun t hr h1 h2 => by
    obtain ⟨k1, k2⟩ := key {t} h1 h2
    have h := le_card_of_schanuel (linearIndependent_real_I hr hi) {t}
      (fun i => by fin_cases i; exacts [h1, h2.mul .I]) (fun i => by fin_cases i; exacts [k1, k2])
    rw [Cardinal.mk_singleton] at h
    norm_num at h
  -- if `u = 0`, then `v² = |z|²`
  have hr : w.re ≠ 0 := fun h0 => by
    have hu0 : u = 0 := by rw [hu, h0, ofReal_zero]
    have hvv : AlgOver ∅ v := by
      refine .of_pow two_pos ?_
      have : v ^ 2 = z * conj z := by
        rw [hu0, Complex.exp_zero] at e1
        have h2 : w * conj w = v ^ 2 := by
          rw [hvI, hwe, hu0]; linear_combination (-v ^ 2) * I_sq
        field_simp at e1
        rw [← h2]; linear_combination e1
      rw [this]
      exact (AlgOver.of_isAlgebraic hza).mul (.of_isAlgebraic hzc)
    have huu : AlgOver ∅ u := by rw [hu0]; simpa using AlgOver.rat (T := ∅) 0
    obtain ⟨-, k2⟩ := key ∅ huu hvv
    have hvI0 : v * I ≠ 0 := mul_ne_zero hv0 I_ne_zero
    have h := le_card_of_schanuel (n := 1) (z := ![v * I]) (by
        rw [linearIndependent_unique_iff]; simpa using hvI0) ∅
      (fun i => by fin_cases i; exact hvv.mul .I) (fun i => by fin_cases i; exact k2)
    simp at h
  constructor
  · rintro ⟨q, hq⟩
    exact two u hr (.of_mem rfl) (by rw [hv, ← hq]; simpa using AlgOver.rat q)
  · rintro ⟨q, hq⟩
    exact two v hr (by rw [hu, ← hq]; simpa using AlgOver.rat q) (.of_mem rfl)

theorem LamPt.irrational {q r : ℚ} {b : ℝ} {w : ℂ} (h : LamPt q r b w) : Irrational w.im ∧ Irrational w.re := by
  refine irrational_of_mul_exp h.mul_exp (norm_pos_iff.mp h.hz) isAlgebraic_mk ?_ h.hw.ne'
  have : conj (⟨q, r⟩ : ℂ) = ⟨q, ((-r : ℚ) : ℝ)⟩ := by apply Complex.ext <;> simp
  rw [this]
  exact isAlgebraic_mk

/-- `y cos m − x sin m ≠ 0` for rational numbers with `x + yi ≠ 0` and `m ≠ 0`. -/
theorem lamS_ne_zero {q r m : ℚ} (hz : (⟨q, r⟩ : ℂ) ≠ 0) (hm : m ≠ 0) : lamS q r m ≠ 0 := fun h => by
  unfold lamS at h
  have hcz : (⟨q, -r⟩ : ℂ) ≠ 0 := fun h' => hz (by
    have h1 := congrArg re h'
    have h2 := congrArg im h'
    simp only [zero_re, zero_im] at h1 h2
    apply Complex.ext <;> simp only [zero_re, zero_im] <;> linarith)
  have h1 : Complex.exp (m * I) * Complex.exp (m * I) = ⟨q, r⟩ * (⟨q, -r⟩ : ℂ)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hcz]
    have h2 : (⟨q, -r⟩ : ℂ) * Complex.exp (m * I) = ⟨q, r⟩ * Complex.exp (-(m * I)) := by
      rw [show ((m : ℂ) * I) = ((m : ℝ) : ℂ) * I by push_cast; rfl, ← neg_mul, ← ofReal_neg, exp_mul_I, exp_mul_I,
        ← ofReal_cos, ← ofReal_sin, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
      refine Complex.ext (by simp [-ofReal_cos, -ofReal_sin]) ?_
      simp [-ofReal_cos, -ofReal_sin]
      linarith
    calc _ = Complex.exp (m * I) * ((⟨q, -r⟩ : ℂ) * Complex.exp (m * I)) := by ring
      _ = ⟨q, r⟩ * (Complex.exp (m * I) * Complex.exp (-(m * I))) := by rw [h2]; ring
      _ = ⟨q, r⟩ := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have e : (⟨q, -r⟩ : ℂ) = ⟨q, ((-r : ℚ) : ℝ)⟩ := by apply Complex.ext <;> simp
  have halg : AlgOver ∅ (Complex.exp (m * I)) := by
    refine .of_pow two_pos ?_
    rw [_root_.sq, h1, e]
    exact (AlgOver.of_isAlgebraic isAlgebraic_mk).mul (AlgOver.of_isAlgebraic isAlgebraic_mk).inv
  have h := le_card_of_schanuel (n := 1) (z := ![(m : ℂ) * I]) (by
      rw [linearIndependent_unique_iff]
      simpa using hm) ∅
    (fun i => by fin_cases i; exact (AlgOver.rat m).mul .I) (fun i => by fin_cases i; exact halg)
  simp at h

/-! ### The branches -/

/-- `t + ln (−t) ≤ −1` for `t < 0`. -/
theorem add_log_neg_le {t : ℝ} (ht : t < 0) : t + Real.log (-t) ≤ -1 := by
  have := Real.log_le_sub_one_of_pos (by linarith : 0 < -t)
  linarith

/-- The solutions of `w + ln w = a + bi` with `b > 0` are in the upper half-plane, unless `b = π` and `a ≤ −1`. -/
theorem im_pos_of_add_log {w : ℂ} {a b : ℝ} (hw0 : w ≠ 0) (h : w + log w = ⟨a, b⟩) (hb : 0 < b) (hab : b ≠ π ∨ -1 < a) :
    0 < w.im := by
  have hI := congrArg im h
  have hR := congrArg re h
  simp only at hI hR
  rcases lt_trichotomy w.im 0 with h1 | h1 | h1
  · have := add_log_im_neg h1; rw [hI] at this; linarith
  · have hw' : w = (w.re : ℂ) := Complex.ext rfl (by simp [h1])
    rcases lt_or_gt_of_ne (fun h' : w.re = 0 => hw0 (by rw [hw', h', ofReal_zero])) with hr | hr
    · rw [hw', add_log_of_neg_real hr] at hI hR
      simp only at hI hR
      have := add_log_neg_le hr
      rcases hab with h' | h'
      · exact absurd hI.symm h'
      · linarith
    · rw [hw', add_log_of_pos_real hr] at hI
      simp at hI; linarith
  · exact h1

theorem log_add_two_pi (z : ℂ) (k : ℤ) : log z + 2 * π * k * I = ⟨Real.log ‖z‖, arg z + 2 * π * k⟩ := by
  apply Complex.ext <;> simp [log_re, log_im]

theorem norm_mul_trig_arg (z : ℂ) (k : ℤ) :
    z.re = ‖z‖ * Real.cos (arg z + 2 * π * k) ∧ z.im = ‖z‖ * Real.sin (arg z + 2 * π * k) := by
  rw [show arg z + 2 * π * k = arg z + k * (2 * π) by ring, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  exact ⟨(norm_mul_cos_arg z).symm, (norm_mul_sin_arg z).symm⟩

/-- **`W_k(z)` is in the upper half-plane** if `arg z + 2πk > 0`, unless it is real. -/
theorem lamPt_lambertW {x y : ℝ} (hz : (⟨x, y⟩ : ℂ) ≠ 0) (k : ℤ) (hb : 0 < arg ⟨x, y⟩ + 2 * π * k)
    (hr : arg ⟨x, y⟩ + 2 * π * k ≠ π ∨ -1 < Real.log ‖(⟨x, y⟩ : ℂ)‖) :
    LamPt x y (arg ⟨x, y⟩ + 2 * π * k) (lambertW k ⟨x, y⟩) := by
  have hL : ¬omegaLm (log (⟨x, y⟩ : ℂ) + 2 * π * k * I) := fun h => by
    have := h.1
    rw [log_add_two_pi] at this
    simp only at this
    linarith [Real.pi_pos]
  obtain ⟨h1, h2, -⟩ := wrightOmega_spec hL
  rw [← lambertW_of_ne hz] at h1 h2
  rw [log_add_two_pi] at h2
  obtain ⟨t1, t2⟩ := norm_mul_trig_arg ⟨x, y⟩ k
  exact ⟨im_pos_of_add_log h1 h2 hb hr, norm_pos_iff.mpr hz, h2, t1, t2⟩

/-- **`W_k(z)` is in the lower half-plane** if `arg z + 2πk < 0`, unless it is real; its conjugate belongs to the conjugate of `z`. -/
theorem lamPt_conj_lambertW {x y : ℝ} (hz : (⟨x, y⟩ : ℂ) ≠ 0) (k : ℤ) (hb : arg ⟨x, y⟩ + 2 * π * k < 0)
    (hr : arg ⟨x, y⟩ + 2 * π * k ≠ -π ∨ -1 < Real.log ‖(⟨x, y⟩ : ℂ)‖) :
    LamPt x (-y) (-(arg ⟨x, y⟩ + 2 * π * k)) (conj (lambertW k ⟨x, y⟩)) := by
  have hn : ‖(⟨x, -y⟩ : ℂ)‖ = ‖(⟨x, y⟩ : ℂ)‖ := by
    rw [show (⟨x, -y⟩ : ℂ) = conj ⟨x, y⟩ from rfl, norm_conj]
  have hL : ¬omegaLm (log (⟨x, y⟩ : ℂ) + 2 * π * k * I) := fun h => by
    have h1 := h.1
    have h2 := h.2
    rw [log_add_two_pi] at h1 h2
    simp only at h1 h2
    rcases hr with h' | h'
    · exact h' h1
    · linarith
  obtain ⟨h1, h2, -⟩ := wrightOmega_spec hL
  rw [← lambertW_of_ne hz] at h1 h2
  rw [log_add_two_pi] at h2
  set w := lambertW k ⟨x, y⟩ with hw
  -- `w` is not real
  have hi : w.im ≠ 0 := fun h0 => by
    have hI := congrArg im h2
    have hw' : w = (w.re : ℂ) := Complex.ext rfl (by simp [h0])
    rcases lt_or_gt_of_ne (fun h' : w.re = 0 => h1 (by rw [hw', h', ofReal_zero])) with hr | hr
    · rw [hw', add_log_of_neg_real hr] at hI
      simp only at hI; linarith [Real.pi_pos]
    · rw [hw', add_log_of_pos_real hr] at hI
      simp at hI; linarith
  have h3 : conj w + log (conj w) = ⟨Real.log ‖(⟨x, -y⟩ : ℂ)‖, -(arg ⟨x, y⟩ + 2 * π * k)⟩ := by
    rw [conj_add_log hi, h2, hn]; rfl
  obtain ⟨t1, t2⟩ := norm_mul_trig_arg ⟨x, y⟩ k
  refine ⟨im_pos_of_add_log (by simpa using h1) h3 (by linarith) ?_, by rw [hn]; exact norm_pos_iff.mpr hz, h3, ?_, ?_⟩
  · rw [hn]; exact hr.imp (fun h h' => h (by linarith)) id
  · rw [hn, Real.cos_neg]; exact t1
  · rw [hn, Real.sin_neg, mul_neg]; exact congrArg Neg.neg t2

end Azurite
