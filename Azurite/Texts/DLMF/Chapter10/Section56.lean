/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section51

@[expose] public section

/-!
# DLMF §10.56: Generating functions of the spherical Bessel functions

`2|t| < |z|` throughout. The sums over `n = 1, 2, …` are written with `n + 1`, `n = 0, 1, …`.

* The square root: `sphRoot c z t = z(1 + 2ct/z)^{1/2}`, `c = −1` or `c = i`, is the root of `z² + 2czt` that is holomorphic in `t` for
  `2|t| < |z|` and equal to `z` at `t = 0`. **10.56.1** and **10.56.3** (`cos`, `cosh`) hold for either root and are stated with the
  principal value (`dlmf_10_56_1`, `dlmf_10_56_3`).
* **10.56.2**, **10.56.4**, **10.56.5** hold for `sphRoot` (`dlmf_10_56_2`, `dlmf_10_56_4`, `dlmf_10_56_5`). DLMF does not say which root is
  meant. With the principal value they are wrong in general, for example for `z = −1`, `t = 0` (`dlmf_10_56_2_false`,
  `dlmf_10_56_4_false`, `dlmf_10_56_5_false`); they are right with it if `ℜ(sphRoot c z t) > 0`, in particular if `|ph z| ≤ ¼π`
  (`sphRoot_eq_sqrt`, `sphRoot_re_pos`; `dlmf_10_56_2_sqrt`, `dlmf_10_56_4_sqrt`, `dlmf_10_56_5_sqrt`).
* Method: with `w = sphRoot c z t`, `w dw/dt = cz`, so by 10.51.2 the derivatives in `t` are
  `d^{n+1}/dt^{n+1} G(w) = (εcz)^{n+1}w^{−n}f_n(w)` if `G′(w) = εwf_0(w)` (`iteratedDeriv_comp_sphRoot`). This gives the Taylor series at
  `t = 0`. (DLMF: a differential equation in `t`.)
-/

open Complex Filter Topology
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The square root -/

/-- `z(1 + 2ct/z)^{1/2}`, the branch of `√(z² + 2czt)` equal to `z` at `t = 0`. -/
noncomputable def sphRoot (c z t : ℂ) : ℂ := z * (1 + 2 * c * t / z) ^ (1 / 2 : ℂ)

variable {c z t : ℂ}

theorem sphRoot_zero (c z : ℂ) : sphRoot c z 0 = z := by simp [sphRoot]

theorem norm_sphRoot_arg_lt (hc : ‖c‖ = 1) (h : 2 * ‖t‖ < ‖z‖) : ‖2 * c * t / z‖ < 1 := by
  have hz : 0 < ‖z‖ := (by positivity : (0 : ℝ) ≤ 2 * ‖t‖).trans_lt h
  rw [norm_div, norm_mul, norm_mul, hc, RCLike.norm_ofNat, mul_one, div_lt_one hz]
  exact h

theorem ne_zero_of_two_mul_norm_lt (h : 2 * ‖t‖ < ‖z‖) : z ≠ 0 :=
  norm_pos_iff.1 ((by positivity : (0 : ℝ) ≤ 2 * ‖t‖).trans_lt h)

theorem half_cpow_pow_two (x : ℂ) : (x ^ (1 / 2 : ℂ)) ^ 2 = x := by
  rw [← cpow_nat_mul]; norm_num

theorem sphRoot_sq (hz : z ≠ 0) (c t : ℂ) : sphRoot c z t ^ 2 = z ^ 2 + 2 * c * z * t := by
  rw [sphRoot, mul_pow, half_cpow_pow_two]; field_simp

theorem sphRoot_ne_zero (hc : ‖c‖ = 1) (h : 2 * ‖t‖ < ‖z‖) : sphRoot c z t ≠ 0 :=
  mul_ne_zero (ne_zero_of_two_mul_norm_lt h) fun h0 =>
    slitPlane_ne_zero (mem_slitPlane_of_norm_lt_one (norm_sphRoot_arg_lt hc h)) (by
      rw [← half_cpow_pow_two (1 + 2 * c * t / z), h0]; norm_num)

theorem hasDerivAt_sphRoot (hc : ‖c‖ = 1) (h : 2 * ‖t‖ < ‖z‖) : HasDerivAt (sphRoot c z) (c * z / sphRoot c z t) t := by
  have hz := ne_zero_of_two_mul_norm_lt h
  have hs := mem_slitPlane_of_norm_lt_one (norm_sphRoot_arg_lt hc h)
  have h1 : HasDerivAt (fun t : ℂ => 1 + 2 * c * t / z) (2 * c / z) t := by
    simpa using (((hasDerivAt_id t).const_mul (2 * c)).div_const z).const_add 1
  have hr := sphRoot_ne_zero hc h
  have hp : (1 + 2 * c * t / z) ^ (1 / 2 : ℂ) ≠ 0 := right_ne_zero_of_mul hr
  refine ((h1.cpow_const (c := (1 / 2 : ℂ)) hs).const_mul z).congr_deriv ?_
  rw [sphRoot, show (1 / 2 - 1 : ℂ) = -(1 / 2) by norm_num, cpow_neg]
  field_simp

/-- The principal value of `√(z² + 2czt)` is `sphRoot c z t` if that has positive real part. -/
theorem sphRoot_eq_sqrt (hz : z ≠ 0) (h : 0 < (sphRoot c z t).re) : (z ^ 2 + 2 * c * z * t) ^ (1 / 2 : ℂ) = sphRoot c z t := by
  rw [← sphRoot_sq hz, one_div]; exact sq_cpow_two_inv h

theorem sphRoot_re_pos (hc : ‖c‖ = 1) (h : 2 * ‖t‖ < ‖z‖) (hz : |arg z| ≤ π / 4) : 0 < (sphRoot c z t).re := by
  have hπ := Real.pi_pos
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (ne_zero_of_two_mul_norm_lt h)
  have hv := norm_sphRoot_arg_lt hc h
  set v := 2 * c * t / z
  set p := (1 + v) ^ (1 / 2 : ℂ) with hp
  -- the factor `z`
  have a1 : Real.sin (π / 4) ≤ Real.cos (arg z) := by
    rw [Real.sin_pi_div_four, ← Real.cos_pi_div_four, ← Real.cos_abs (arg z)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hz
  have a2 : |Real.sin (arg z)| ≤ Real.sin (π / 4) := by
    obtain ⟨b1, b2⟩ := abs_le.1 hz
    refine abs_le.2 ⟨?_, Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) b2⟩
    rw [← Real.sin_neg]; exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) b1
  have a3 : |z.im| ≤ z.re := by
    rw [← norm_mul_sin_arg z, ← norm_mul_cos_arg z, abs_mul, abs_of_pos hz0]
    exact mul_le_mul_of_nonneg_left (a2.trans a1) hz0.le
  have a4 : 0 < z.re := by
    rw [← norm_mul_cos_arg z]
    exact mul_pos hz0 ((Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).trans_le a1)
  -- the square root
  have b1 : p ^ 2 = 1 + v := half_cpow_pow_two _
  have b2 : 0 < (1 + v).re := by
    have := neg_abs_le v.re
    have := abs_re_le_norm v
    simp only [add_re, one_re]; linarith
  have b3 : p.im ^ 2 < p.re ^ 2 := by
    have := congrArg re b1
    rw [pow_two, mul_re] at this
    nlinarith
  have b4 : 0 ≤ p.re := by
    have := Complex.abs_arg_le_pi (1 + v)
    rw [hp, cpow_def_of_ne_zero (slitPlane_ne_zero (mem_slitPlane_of_norm_lt_one hv)), Complex.exp_re]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
    have e : (log (1 + v) * (1 / 2)).im = arg (1 + v) / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, im_mul_ofReal, log_im]; ring
    rw [e]
    obtain ⟨c1, c2⟩ := abs_le.1 this
    exact ⟨by linarith, by linarith⟩
  have b5 : |p.im| < p.re := abs_lt_of_sq_lt_sq b3 b4
  rw [sphRoot, mul_re, sub_pos]
  calc z.im * p.im ≤ |z.im| * |p.im| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ z.re * |p.im| := mul_le_mul_of_nonneg_right a3 (abs_nonneg _)
    _ < z.re * p.re := mul_lt_mul_of_pos_left b5 a4

/-! ### The Taylor series -/

variable {ε : ℂ} {f : ℕ → ℂ → ℂ} {G : ℂ → ℂ}

/-- If `G′(w) = εwf_0(w)`, then `d^{n+1}/dt^{n+1} G(w) = (εcz)^{n+1}w^{−n}f_n(w)`, `w = sphRoot c z t`. -/
theorem iteratedDeriv_comp_sphRoot (hf : IsSphRec ε f) (hG : ∀ w ≠ 0, HasDerivAt G (ε * w * f 0 w) w) (hc : ‖c‖ = 1) (n : ℕ)
    (h : 2 * ‖t‖ < ‖z‖) : iteratedDeriv (n + 1) (fun t => G (sphRoot c z t)) t =
      (ε * c * z) ^ (n + 1) * ((sphRoot c z t ^ n)⁻¹ * f n (sphRoot c z t)) := by
  have hopen : IsOpen {t : ℂ | 2 * ‖t‖ < ‖z‖} := isOpen_lt (by fun_prop) continuous_const
  induction n generalizing t with
  | zero =>
    have hw := sphRoot_ne_zero hc h
    have h1 : HasDerivAt (fun t => G (sphRoot c z t)) _ t := (hG _ hw).comp t (hasDerivAt_sphRoot hc h)
    rw [zero_add, iteratedDeriv_one, h1.deriv]
    field_simp
  | succ n ih =>
    have hw := sphRoot_ne_zero hc h
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hopen.mem_nhds h) fun s hs => ih hs)]
    have h1 : HasDerivAt (fun w : ℂ => (w ^ n)⁻¹ * f n w) (ε * (sphRoot c z t ^ n)⁻¹ * f (n + 1) (sphRoot c z t))
        (sphRoot c z t) := by
      have hp : HasDerivAt (fun w : ℂ => (w ^ n)⁻¹) _ (sphRoot c z t) :=
        (hasDerivAt_pow n (sphRoot c z t)).fun_inv (pow_ne_zero n hw)
      refine (hp.fun_mul (hf.hasDerivAt n hw)).congr_deriv ?_
      rcases n with _ | n
      · simp
      · rw [Nat.add_sub_cancel]; push_cast; field_simp; ring
    have h2 : HasDerivAt (fun s => (sphRoot c z s ^ n)⁻¹ * f n (sphRoot c z s)) _ t := h1.comp t (hasDerivAt_sphRoot hc h)
    rw [(h2.const_mul ((ε * c * z) ^ (n + 1))).deriv, pow_succ _ (n + 1),
      pow_succ (sphRoot c z t) n]
    field_simp

/-- `(G(w) − G(z))/z = ∑_{n ≥ 0} (εct)^{n+1}f_n(z)/(n + 1)!`. -/
theorem hasSum_sphGen (hf : IsSphRec ε f) (hG : ∀ w ≠ 0, HasDerivAt G (ε * w * f 0 w) w) (hc : ‖c‖ = 1)
    (h : 2 * ‖t‖ < ‖z‖) : HasSum (fun n : ℕ => (ε * c * t) ^ (n + 1) / ((n + 1)! : ℂ) * f n z)
      ((G (sphRoot c z t) - G z) / z) := by
  have hz := ne_zero_of_two_mul_norm_lt h
  have hb : ∀ s ∈ Metric.ball (0 : ℂ) (‖z‖ / 2), 2 * ‖s‖ < ‖z‖ := fun s hs => by
    have := mem_ball_zero_iff.1 hs; linarith
  have hd : DifferentiableOn ℂ (fun t => G (sphRoot c z t)) (Metric.ball 0 (‖z‖ / 2)) := fun s hs =>
    ((hG _ (sphRoot_ne_zero hc (hb s hs))).comp s (hasDerivAt_sphRoot hc (hb s hs))).differentiableAt.differentiableWithinAt
  have hs := Complex.hasSum_taylorSeries_on_ball hd (mem_ball_zero_iff.2 (by linarith : ‖t‖ < ‖z‖ / 2))
  rw [← hasSum_nat_add_iff' 1] at hs
  simp only [Finset.sum_range_one, iteratedDeriv_zero, sphRoot_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero,
    sub_zero] at hs
  refine (hs.div_const z).congr_fun fun n => ?_
  have h0 : 2 * ‖(0 : ℂ)‖ < ‖z‖ := by simpa using hz
  have hn : ((n + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [iteratedDeriv_comp_sphRoot hf hG hc n h0, sphRoot_zero, smul_eq_mul, smul_eq_mul, mul_pow (ε * c) z, mul_pow (ε * c) t,
    pow_succ z]
  field_simp

/-! ### The unmodified functions -/

theorem hasSum_sphGen_cos (h : 2 * ‖t‖ < ‖z‖) :
    HasSum (fun n : ℕ => t ^ (n + 1) / ((n + 1)! : ℂ) * sphJ n z) ((Complex.cos (sphRoot (-1) z t) - Complex.cos z) / z) := by
  have := hasSum_sphGen (c := -1) (G := Complex.cos) (isSphRec_unmodified (f := sphJ) (by simp)) (fun w hw =>
    (Complex.hasDerivAt_cos w).congr_deriv (by rw [sphJ_zero_eq hw]; field_simp)) (by simp) h
  simpa using this

/-- The value for either square root. -/
theorem cos_eq_of_sq_eq {a b : ℂ} (h : a ^ 2 = b ^ 2) : Complex.cos a = Complex.cos b ∧ Complex.cosh a = Complex.cosh b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with rfl | rfl <;> simp

/-- **DLMF 10.56.1**, `2|t| < |z|`. -/
theorem dlmf_10_56_1 (h : 2 * ‖t‖ < ‖z‖) :
    Summable (fun n : ℕ => t ^ (n + 1) / ((n + 1)! : ℂ) * sphJ n z) ∧
    Complex.cos ((z ^ 2 - 2 * z * t) ^ (1 / 2 : ℂ)) / z =
      Complex.cos z / z + ∑' n : ℕ, t ^ (n + 1) / ((n + 1)! : ℂ) * sphJ n z := by
  have hs := hasSum_sphGen_cos h
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq, (cos_eq_of_sq_eq (b := sphRoot (-1) z t) (by
    rw [half_cpow_pow_two, sphRoot_sq (ne_zero_of_two_mul_norm_lt h)]; ring)).1]
  ring

/-- **DLMF 10.56.2**, `2|t| < |z|`, with the square root that is `z` at `t = 0`. -/
theorem dlmf_10_56_2 (h : 2 * ‖t‖ < ‖z‖) :
    Summable (fun n : ℕ => t ^ (n + 1) / ((n + 1)! : ℂ) * sphY n z) ∧
    Complex.sin (sphRoot (-1) z t) / z = Complex.sin z / z + ∑' n : ℕ, t ^ (n + 1) / ((n + 1)! : ℂ) * sphY n z := by
  have hs := hasSum_sphGen (c := -1) (G := Complex.sin) (isSphRec_unmodified (f := sphY) (by simp)) (fun w hw =>
    (Complex.hasDerivAt_sin w).congr_deriv (by rw [sphY_zero_eq hw]; field_simp)) (by simp) h
  simp only [mul_neg, mul_one, neg_neg, one_mul] at hs
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq]; ring

/-- **DLMF 10.56.2** as printed, with the principal value of the square root, `|ph z| ≤ ¼π`. -/
theorem dlmf_10_56_2_sqrt (h : 2 * ‖t‖ < ‖z‖) (hz : |arg z| ≤ π / 4) :
    Complex.sin ((z ^ 2 - 2 * z * t) ^ (1 / 2 : ℂ)) / z =
      Complex.sin z / z + ∑' n : ℕ, t ^ (n + 1) / ((n + 1)! : ℂ) * sphY n z := by
  rw [← (dlmf_10_56_2 h).2, ← sphRoot_eq_sqrt (ne_zero_of_two_mul_norm_lt h) (sphRoot_re_pos (by simp) h hz)]
  congr 4; ring

/-! ### The modified functions -/

/-- **DLMF 10.56.3**, `2|t| < |z|`. -/
theorem dlmf_10_56_3 (h : 2 * ‖t‖ < ‖z‖) :
    Summable (fun n : ℕ => (I * t) ^ (n + 1) / ((n + 1)! : ℂ) * sphI1 n z) ∧
    Complex.cosh ((z ^ 2 + 2 * I * z * t) ^ (1 / 2 : ℂ)) / z =
      Complex.cosh z / z + ∑' n : ℕ, (I * t) ^ (n + 1) / ((n + 1)! : ℂ) * sphI1 n z := by
  have hs := hasSum_sphGen (c := I) (G := Complex.cosh) (isSphRec_modified (g := sphI1) (by simp)) (fun w hw =>
    (Complex.hasDerivAt_cosh w).congr_deriv (by rw [(dlmf_10_49_9 hw).1]; field_simp)) (by simp) h
  simp only [one_mul] at hs
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq, (cos_eq_of_sq_eq (b := sphRoot I z t) (by
    rw [half_cpow_pow_two, sphRoot_sq (ne_zero_of_two_mul_norm_lt h)])).2]
  ring

/-- **DLMF 10.56.4**, `2|t| < |z|`, with the square root that is `z` at `t = 0`. -/
theorem dlmf_10_56_4 (h : 2 * ‖t‖ < ‖z‖) :
    Summable (fun n : ℕ => (I * t) ^ (n + 1) / ((n + 1)! : ℂ) * sphI2 n z) ∧
    Complex.sinh (sphRoot I z t) / z =
      Complex.sinh z / z + ∑' n : ℕ, (I * t) ^ (n + 1) / ((n + 1)! : ℂ) * sphI2 n z := by
  have hs := hasSum_sphGen (c := I) (G := Complex.sinh) (isSphRec_modified (g := sphI2) (by simp)) (fun w hw =>
    (Complex.hasDerivAt_sinh w).congr_deriv (by rw [(dlmf_10_49_11 hw).1]; field_simp)) (by simp) h
  simp only [one_mul] at hs
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq]; ring

/-- **DLMF 10.56.4** as printed, with the principal value of the square root, `|ph z| ≤ ¼π`. -/
theorem dlmf_10_56_4_sqrt (h : 2 * ‖t‖ < ‖z‖) (hz : |arg z| ≤ π / 4) :
    Complex.sinh ((z ^ 2 + 2 * I * z * t) ^ (1 / 2 : ℂ)) / z =
      Complex.sinh z / z + ∑' n : ℕ, (I * t) ^ (n + 1) / ((n + 1)! : ℂ) * sphI2 n z := by
  rw [← (dlmf_10_56_4 h).2, sphRoot_eq_sqrt (ne_zero_of_two_mul_norm_lt h) (sphRoot_re_pos (by simp) h hz)]

/-- **DLMF 10.56.5**, `2|t| < |z|`, with the square root that is `z` at `t = 0`. -/
theorem dlmf_10_56_5 (h : 2 * ‖t‖ < ‖z‖) :
    Summable (fun n : ℕ => (-(I * t)) ^ (n + 1) / ((n + 1)! : ℂ) * sphK n z) ∧
    cexp (-sphRoot I z t) / z =
      cexp (-z) / z + 2 / π * ∑' n : ℕ, (-(I * t)) ^ (n + 1) / ((n + 1)! : ℂ) * sphK n z := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hs := (hasSum_sphGen (c := I) (G := fun w => -(π / 2) * cexp (-w))
    (isSphRec_modified (g := fun n z => (-1) ^ n * sphK n z) (by simp)) (fun w hw =>
      (((hasDerivAt_id w).neg.cexp).const_mul (-(π / 2 : ℂ))).congr_deriv (by
        rw [(dlmf_10_49_13 hw).1]; field_simp; rfl)) (by simp) h).neg
  have hs2 : HasSum (fun n : ℕ => (-(I * t)) ^ (n + 1) / ((n + 1)! : ℂ) * sphK n z)
      (π / 2 * ((cexp (-sphRoot I z t) - cexp (-z)) / z)) := by
    have e : (π / 2 : ℂ) * ((cexp (-sphRoot I z t) - cexp (-z)) / z) =
        -((-(π / 2) * cexp (-sphRoot I z t) - -(π / 2) * cexp (-z)) / z) := by ring
    rw [e]
    refine hs.congr_fun fun n => ?_
    rw [one_mul, neg_pow (I * t), pow_succ (-1 : ℂ)]; ring
  refine ⟨hs2.summable, ?_⟩
  rw [hs2.tsum_eq]
  field_simp
  ring

/-- **DLMF 10.56.5** as printed, with the principal value of the square root, `|ph z| ≤ ¼π`. -/
theorem dlmf_10_56_5_sqrt (h : 2 * ‖t‖ < ‖z‖) (hz : |arg z| ≤ π / 4) :
    cexp (-(z ^ 2 + 2 * I * z * t) ^ (1 / 2 : ℂ)) / z =
      cexp (-z) / z + 2 / π * ∑' n : ℕ, (-(I * t)) ^ (n + 1) / ((n + 1)! : ℂ) * sphK n z := by
  rw [← (dlmf_10_56_5 h).2, sphRoot_eq_sqrt (ne_zero_of_two_mul_norm_lt h) (sphRoot_re_pos (by simp) h hz)]

/-! ### The principal value is wrong in general -/

/-- 10.56.2 with the principal value of the square root fails for `z = −1`, `t = 0`. -/
theorem dlmf_10_56_2_false : ¬∀ z t : ℂ, 2 * ‖t‖ < ‖z‖ → Complex.sin ((z ^ 2 - 2 * z * t) ^ (1 / 2 : ℂ)) / z =
    Complex.sin z / z + ∑' n : ℕ, t ^ (n + 1) / ((n + 1)! : ℂ) * sphY n z := fun H => by
  have h := H (-1) 0 (by simp)
  simp only [mul_zero, sub_zero, neg_sq, one_pow, one_cpow, Complex.sin_neg, div_neg, div_one, neg_neg, zero_pow (Nat.succ_ne_zero _),
    zero_div, zero_mul, tsum_zero, add_zero] at h
  have h2 : Real.sin 1 = 0 := by
    have : (Real.sin 1 : ℂ) = 0 := by push_cast; linear_combination (-(1 / 2) : ℂ) * h
    exact_mod_cast this
  exact (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])).ne' h2

/-- 10.56.4 with the principal value of the square root fails for `z = −1`, `t = 0`. -/
theorem dlmf_10_56_4_false : ¬∀ z t : ℂ, 2 * ‖t‖ < ‖z‖ → Complex.sinh ((z ^ 2 + 2 * I * z * t) ^ (1 / 2 : ℂ)) / z =
    Complex.sinh z / z + ∑' n : ℕ, (I * t) ^ (n + 1) / ((n + 1)! : ℂ) * sphI2 n z := fun H => by
  have h := H (-1) 0 (by simp)
  simp only [mul_zero, add_zero, neg_sq, one_pow, one_cpow, Complex.sinh_neg, div_neg, div_one, neg_neg,
    zero_pow (Nat.succ_ne_zero _), zero_div, zero_mul, tsum_zero] at h
  have h2 : Real.sinh 1 = 0 := by
    have : (Real.sinh 1 : ℂ) = 0 := by push_cast; linear_combination (-(1 / 2) : ℂ) * h
    exact_mod_cast this
  exact (Real.sinh_pos_iff.2 one_pos).ne' h2

/-- 10.56.5 with the principal value of the square root fails for `z = −1`, `t = 0`. -/
theorem dlmf_10_56_5_false : ¬∀ z t : ℂ, 2 * ‖t‖ < ‖z‖ → cexp (-(z ^ 2 + 2 * I * z * t) ^ (1 / 2 : ℂ)) / z =
    cexp (-z) / z + 2 / π * ∑' n : ℕ, (-(I * t)) ^ (n + 1) / ((n + 1)! : ℂ) * sphK n z := fun H => by
  have h := H (-1) 0 (by simp)
  simp only [mul_zero, add_zero, neg_sq, one_pow, one_cpow, div_neg, div_one, neg_neg, neg_zero,
    zero_pow (Nat.succ_ne_zero _), zero_div, zero_mul, tsum_zero, neg_inj] at h
  have h2 : Real.exp (-1) = Real.exp 1 := by
    have : (Real.exp (-1) : ℂ) = Real.exp 1 := by push_cast; exact h
    exact_mod_cast this
  linarith [Real.exp_injective h2]

end Azurite.DLMF
