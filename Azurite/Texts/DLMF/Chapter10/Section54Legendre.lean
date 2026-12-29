/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter3.Section5GaussLegendre
public import Azurite.Texts.DLMF.Chapter10.Section53
public import Azurite.Texts.DLMF.Chapter10.Section22WeberMix

@[expose] public section

/-!
# Legendre functions of integer degree, for DLMF §10.54

* `P_n` for complex argument (`legendreC`, from `legendrePoly`): Bonnet's recurrence, `P′_{n+2} − P′_n = (2n + 3)P_{n+1}`,
  `P_n(±1) = (±1)ⁿ`.
* `legendreS w n`: the polynomial `S_n` with `(e^{wt}S_n(t))′ = e^{wt}P_n(t)`; its values at `±1` are the finite sums of §10.49.
* `Q_n(z) = ½P_n(z)ln((z + 1)/(z − 1)) − W_{n−1}(z)` (`legendreQ`), holomorphic in `ℂ ∖ [−1, 1]` (`differentiableAt_legendreQ`). It is
  the function that DLMF defines in 14.3.7 and §14.21(i) with `μ = 0`, `ν = n`: `legendreQ_eq_hypRegSeries` for `|z| > 1`,
  `legendreQ_eq_assocLegendreQ` on `(1, ∞)`.
-/

open Complex Filter Topology Polynomial
open scoped Real Nat

namespace Azurite.DLMF

/-! ### `P_n` for complex argument -/

/-- The Legendre polynomial `P_n` over `ℂ`. -/
noncomputable def legendreC (n : ℕ) : ℂ[X] := (legendrePoly n).map ofRealHom

theorem legendreC_eval_ofReal (n : ℕ) (x : ℝ) : (legendreC n).eval (x : ℂ) = ((legendrePoly n).eval x : ℝ) := by
  rw [legendreC, eval_map, show (x : ℂ) = ofRealHom x from rfl, eval₂_at_apply]; rfl

theorem legendreC_zero : legendreC 0 = 1 := by
  rw [legendreC, show legendrePoly 0 = 1 from Polynomial.funext fun x => by rw [eval_legendreP_zero, eval_one], Polynomial.map_one]

theorem legendreC_one : legendreC 1 = X := by
  rw [legendreC, show legendrePoly 1 = X from Polynomial.funext fun x => by rw [eval_legendreP_one, eval_X], map_X]

/-- Bonnet's recurrence. -/
theorem legendreC_rec (n : ℕ) :
    ((n : ℂ[X]) + 2) * legendreC (n + 2) =
      (2 * (n : ℂ[X]) + 3) * X * legendreC (n + 1) - ((n : ℂ[X]) + 1) * legendreC n := by
  have h : ((n : ℝ[X]) + 2) * legendrePoly (n + 2) =
      (2 * (n : ℝ[X]) + 3) * X * legendrePoly (n + 1) - ((n : ℝ[X]) + 1) * legendrePoly n :=
    Polynomial.funext fun x => by simpa using eval_legendreP_succ_succ n x
  simpa [legendreC] using congrArg (Polynomial.map ofRealHom) h

/-- `P′_{n+1} = xP′_n + (n + 1)P_n` and `xP′_{n+1} = P′_n + (n + 1)P_{n+1}`. -/
theorem derivative_legendreC (n : ℕ) :
    derivative (legendreC (n + 1)) = X * derivative (legendreC n) + ((n : ℂ[X]) + 1) * legendreC n ∧
    X * derivative (legendreC (n + 1)) = derivative (legendreC n) + ((n : ℂ[X]) + 1) * legendreC (n + 1) := by
  induction n with
  | zero => simp [legendreC_zero, legendreC_one]
  | succ n ih =>
    obtain ⟨hA, hB⟩ := ih
    have hr := legendreC_rec n
    have hd := congrArg derivative hr
    simp only [derivative_mul, derivative_sub, derivative_add, derivative_natCast, derivative_X, derivative_ofNat, derivative_one,
      zero_mul, mul_zero, zero_add, add_zero, mul_one] at hd
    have hn : ((n : ℂ[X]) + 2) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 1))
    have h1 : derivative (legendreC (n + 1 + 1)) =
        X * derivative (legendreC (n + 1)) + (((n + 1 : ℕ) : ℂ[X]) + 1) * legendreC (n + 1) := by
      refine mul_left_cancel₀ hn ?_
      push_cast
      linear_combination hd + ((n : ℂ[X]) + 1) * hB
    refine ⟨h1, ?_⟩
    rw [h1]
    push_cast
    linear_combination X * hB - hA - hr

/-- `P′_{n+2} − P′_n = (2n + 3)P_{n+1}`. -/
theorem derivative_legendreC_sub (n : ℕ) :
    derivative (legendreC (n + 2)) - derivative (legendreC n) = (2 * (n : ℂ[X]) + 3) * legendreC (n + 1) := by
  have h1 := (derivative_legendreC (n + 1)).1
  have h2 := (derivative_legendreC n).2
  push_cast at h1
  linear_combination h1 + h2

/-- `P_n(1) = 1`, `P_n(−1) = (−1)ⁿ`. -/
theorem legendreC_eval_one (n : ℕ) : (legendreC n).eval 1 = 1 ∧ (legendreC n).eval (-1) = (-1) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [legendreC_zero]
  | one => simp [legendreC_one]
  | more n h0 h1 =>
    have hn : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 1))
    have ha := congrArg (eval 1) (legendreC_rec n)
    have hb := congrArg (eval (-1)) (legendreC_rec n)
    simp only [eval_mul, eval_add, eval_sub, eval_natCast, eval_ofNat, eval_X, eval_one, h0, h1] at ha hb
    exact ⟨mul_left_cancel₀ hn (by linear_combination ha), mul_left_cancel₀ hn (by rw [hb]; ring)⟩

/-! ### The primitive of `e^{wt}P_n(t)` -/

/-- `S_n` with `(e^{wt}S_n(t))′ = e^{wt}P_n(t)`. -/
noncomputable def legendreS (w : ℂ) : ℕ → ℂ[X]
  | 0 => C w⁻¹
  | 1 => C w⁻¹ * X - C (w⁻¹ ^ 2)
  | n + 2 => legendreS w n + C w⁻¹ * (legendreC (n + 2) - legendreC n - (2 * (n : ℂ[X]) + 3) * legendreS w (n + 1))

theorem legendreS_ode {w : ℂ} (hw : w ≠ 0) (n : ℕ) : derivative (legendreS w n) + C w * legendreS w n = legendreC n := by
  have hC : (C w : ℂ[X]) * C w⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hw, C_1]
  induction n using Nat.twoStepInduction with
  | zero => simp [legendreS, legendreC_zero, hC]
  | one =>
    simp only [legendreS, legendreC_one, derivative_sub, derivative_C_mul, derivative_X, derivative_C]
    rw [C_pow]
    linear_combination (X - C w⁻¹) * hC
  | more n h0 h1 =>
    simp only [legendreS, derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_natCast, derivative_ofNat,
      zero_mul, mul_zero, zero_add, add_zero]
    linear_combination h0 + C w⁻¹ * derivative_legendreC_sub n - C w⁻¹ * (2 * (n : ℂ[X]) + 3) * h1 +
      (legendreC (n + 2) - legendreC n) * hC

/-- `S_n(1) = T_n(−1/w)/w`, `S_n(−1) = (−1)ⁿT_n(1/w)/w`. -/
theorem legendreS_eval (w : ℂ) (n : ℕ) :
    (legendreS w n).eval 1 = w⁻¹ * sphT n (-w⁻¹) ∧ (legendreS w n).eval (-1) = (-1) ^ n * (w⁻¹ * sphT n w⁻¹) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [legendreS, sphT_zero]
  | one =>
    simp only [legendreS, sphT_one, eval_sub, eval_mul, eval_C, eval_X]
    constructor <;> ring
  | more n h0 h1 =>
    simp only [legendreS, eval_add, eval_sub, eval_mul, eval_C, eval_natCast, eval_ofNat, h0, h1, legendreC_eval_one, sphT_rec]
    constructor <;> ring

/-- `F(t) = e^{wt}S_n(t)` is a primitive of `e^{wt}P_n(t)`. -/
theorem hasDerivAt_exp_mul_legendreS {w : ℂ} (hw : w ≠ 0) (n : ℕ) (t : ℂ) :
    HasDerivAt (fun t => cexp (w * t) * (legendreS w n).eval t) (cexp (w * t) * (legendreC n).eval t) t := by
  have h := congrArg (eval t) (legendreS_ode hw n)
  simp only [eval_add, eval_mul, eval_C] at h
  refine ((((hasDerivAt_id t).const_mul w).cexp).mul ((legendreS w n).hasDerivAt t)).congr_deriv ?_
  simp only [id, mul_one]
  linear_combination cexp (w * t) * h

/-! ### `Q_n` -/

/-- `W_{n−1}`, the polynomial part of `Q_n`. -/
noncomputable def legendreW : ℕ → ℂ[X]
  | 0 => 0
  | 1 => 1
  | n + 2 => C ((n : ℂ) + 2)⁻¹ * ((2 * (n : ℂ[X]) + 3) * X * legendreW (n + 1) - ((n : ℂ[X]) + 1) * legendreW n)

theorem legendreW_rec (n : ℕ) (t : ℂ) : ((n : ℂ) + 2) * (legendreW (n + 2)).eval t =
    (2 * n + 3) * t * (legendreW (n + 1)).eval t - (n + 1) * (legendreW n).eval t := by
  have hn : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 1))
  simp only [legendreW, eval_add, eval_sub, eval_mul, eval_C, eval_natCast, eval_ofNat, eval_X, eval_one]
  field_simp

/-- The Legendre function of the second kind `Q_n(z) = Q⁰_n(z)`, `n = 0, 1, …`, for `z ∉ [−1, 1]`:
`½P_n(z) ln((z + 1)/(z − 1)) − W_{n−1}(z)`. For DLMF's definition 14.3.7 see `legendreQ_eq_hypRegSeries`. -/
noncomputable def legendreQ (n : ℕ) (z : ℂ) : ℂ :=
  1 / 2 * (legendreC n).eval z * log ((z + 1) / (z - 1)) - (legendreW n).eval z

theorem legendreQ_rec (n : ℕ) (z : ℂ) : ((n : ℂ) + 2) * legendreQ (n + 2) z =
    (2 * n + 3) * z * legendreQ (n + 1) z - (n + 1) * legendreQ n z := by
  have h := congrArg (eval z) (legendreC_rec n)
  simp only [eval_mul, eval_add, eval_sub, eval_natCast, eval_ofNat, eval_X, eval_one] at h
  simp only [legendreQ]
  linear_combination (1 / 2 * log ((z + 1) / (z - 1))) * h - legendreW_rec n z

/-- Off `[−1, 1]`, `(z + 1)/(z − 1)` is off the cut of the logarithm. -/
theorem add_one_div_sub_one_mem_slitPlane {z : ℂ} (hz : ¬(z.im = 0 ∧ -1 ≤ z.re ∧ z.re ≤ 1)) : (z + 1) / (z - 1) ∈ slitPlane := by
  have h1 : z - 1 ≠ 0 := fun h => hz (by rw [sub_eq_zero.1 h]; simp)
  by_contra h
  rw [mem_slitPlane_iff_not_le_zero, not_not, Complex.le_def] at h
  obtain ⟨hr, hi⟩ := h
  set u := (z + 1) / (z - 1) with hu
  have hu' : u = (u.re : ℂ) := Complex.ext (by simp) (by simpa using hi)
  have e : z * (u - 1) = u + 1 := by rw [hu]; field_simp; ring
  have hr' : u.re ≤ 0 := hr
  have e1 := congrArg re e
  have e2 := congrArg im e
  rw [hu'] at e1 e2
  simp only [mul_re, mul_im, sub_re, add_re, sub_im, add_im, one_re, one_im, ofReal_re, ofReal_im, sub_zero, mul_zero, zero_add,
    add_zero] at e1 e2
  have hz0 : z.im = 0 := by
    rcases mul_eq_zero.1 e2 with h | h
    · exact h
    · linarith
  exact hz ⟨hz0, by nlinarith, by nlinarith⟩

theorem differentiableAt_legendreQ (n : ℕ) {z : ℂ} (hz : ¬(z.im = 0 ∧ -1 ≤ z.re ∧ z.re ≤ 1)) :
    DifferentiableAt ℂ (legendreQ n) z := by
  have h1 : z - 1 ≠ 0 := fun h => hz (by rw [sub_eq_zero.1 h]; simp)
  unfold legendreQ
  have h2 : DifferentiableAt ℂ (fun z : ℂ => (z + 1) / (z - 1)) z := by fun_prop (disch := exact h1)
  exact (((legendreC n).differentiableAt.const_mul _).mul
    (h2.clog (add_one_div_sub_one_mem_slitPlane hz))).sub (legendreW n).differentiableAt

theorem legendreQ_zero_one (z : ℂ) : legendreQ 0 z = 1 / 2 * log ((z + 1) / (z - 1)) ∧
    legendreQ 1 z = z * legendreQ 0 z - 1 := by
  simp only [legendreQ, legendreC_zero, legendreC_one, legendreW, eval_one, eval_X, eval_zero]
  constructor <;> ring

/-! ### `Q_n` as a hypergeometric series -/

/-- `(n + 2k)!/(2ᵏk!(2n + 2k + 1)!!)`. -/
noncomputable def legendreQCoeff (n k : ℕ) : ℂ := ((n + 2 * k)! : ℂ) / (2 ^ k * (k ! : ℂ) * ((2 * n + 2 * k + 1)‼ : ℂ))

theorem legendreQCoeff_rec (n k : ℕ) : (2 * n + 3) * legendreQCoeff (n + 1) (k + 1) - (n + 1) * legendreQCoeff n (k + 1) =
    (n + 2) * legendreQCoeff (n + 2) k := by
  have hd := doubleFactorial_cast_ne_zero (2 * n + 2 * k + 3)
  have hk : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have hk1 : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
  have h5 : (2 * n + 2 * k + 5 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * n + 2 * k + 4))
  rw [legendreQCoeff, legendreQCoeff, legendreQCoeff, show n + 1 + 2 * (k + 1) = (n + 2 + 2 * k) + 1 by ring,
    show n + 2 * (k + 1) = n + 2 + 2 * k by ring, show 2 * (n + 1) + 2 * (k + 1) + 1 = (2 * n + 2 * k + 3) + 2 by ring,
    show 2 * (n + 2) + 2 * k + 1 = (2 * n + 2 * k + 3) + 2 by ring, show 2 * n + 2 * (k + 1) + 1 = 2 * n + 2 * k + 3 by ring,
    Nat.doubleFactorial_add_two, Nat.factorial_succ (n + 2 + 2 * k), Nat.factorial_succ k, pow_succ]
  push_cast
  rw [show (2 * n + 2 * k + 3 + 2 : ℂ) = 2 * n + 2 * k + 5 by ring]
  generalize hD : (2 * n + 2 * k + 5 : ℂ) = D at h5 ⊢
  field_simp
  rw [← hD]
  ring

theorem hasSum_legendreQ (n : ℕ) {z : ℂ} (hz : 1 < ‖z‖) :
    HasSum (fun k : ℕ => legendreQCoeff n k * z⁻¹ ^ (n + 2 * k + 1)) (legendreQ n z) := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hz)
  have hz1 : z ≠ 1 := fun h => by rw [h, norm_one] at hz; exact lt_irrefl _ hz
  have hs1 : z - 1 ≠ 0 := sub_ne_zero.2 hz1
  have h0 : HasSum (fun k : ℕ => z⁻¹ ^ (2 * k + 1) / (2 * k + 1)) (legendreQ 0 z) := by
    have h := (Complex.hasSum_arctan (z := -I * z⁻¹) (by simpa using inv_lt_one_of_one_lt₀ hz)).mul_left I
    rw [Complex.arctan, show -I * z⁻¹ * I = z⁻¹ by linear_combination (-z⁻¹) * I_sq,
      show (1 + z⁻¹) / (1 - z⁻¹) = (z + 1) / (z - 1) by field_simp,
      show I * (-I / 2 * log ((z + 1) / (z - 1))) = legendreQ 0 z by
        rw [(legendreQ_zero_one z).1]; linear_combination (-(1 / 2) * log ((z + 1) / (z - 1))) * I_sq] at h
    refine h.congr_fun fun k => ?_
    have e : (-I) ^ (2 * k + 1) = (-1) ^ k * -I := by rw [pow_succ, pow_mul, neg_sq, I_sq]
    have e2 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := neg_one_pow_sq k
    rw [mul_pow, e]
    push_cast
    linear_combination (z⁻¹ ^ (2 * k + 1) / (2 * k + 1)) * ((-1) ^ k * (-1) ^ k * I_sq - e2)
  induction n using Nat.twoStepInduction with
  | zero =>
    refine h0.congr_fun fun k => ?_
    have hd : (((2 * k + 1)‼ : ℕ) : ℂ) ≠ 0 := doubleFactorial_cast_ne_zero _
    have hk : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
    have h2k : (2 * k + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * k))
    have h1 : ((2 * k + 1)! : ℂ) = ((2 * k + 1)‼ : ℂ) * (2 ^ k * (k ! : ℂ)) := by
      rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]; push_cast; ring
    have h2 : ((2 * k + 1)! : ℂ) = (2 * k + 1) * ((2 * k)! : ℂ) := by rw [Nat.factorial_succ]; push_cast; ring
    rw [legendreQCoeff, show 0 + 2 * k = 2 * k by ring]
    have h3 : ((2 * k)! : ℂ) / (2 ^ k * (k ! : ℂ) * ((2 * k + 1)‼ : ℂ)) = 1 / (2 * k + 1) := by
      rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) hk) hd) h2k]
      linear_combination h1 - h2
    rw [h3]; ring
  | one =>
    have h := h0.mul_left z
    rw [← hasSum_nat_add_iff' 1] at h
    rw [(legendreQ_zero_one z).2]
    have e : z * legendreQ 0 z - ∑ i ∈ Finset.range 1, z * (z⁻¹ ^ (2 * i + 1) / (2 * i + 1)) = z * legendreQ 0 z - 1 := by
      simp [hz0]
    rw [e] at h
    refine h.congr_fun fun k => ?_
    have hd : (((2 * k + 1)‼ : ℕ) : ℂ) ≠ 0 := doubleFactorial_cast_ne_zero _
    have hk : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
    have h2k : (2 * k + 3 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * k + 2))
    have h1 : ((2 * k + 1)! : ℂ) = ((2 * k + 1)‼ : ℂ) * (2 ^ k * (k ! : ℂ)) := by
      rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]; push_cast; ring
    rw [legendreQCoeff, show 1 + 2 * k = 2 * k + 1 by ring, show 2 * 1 + 2 * k + 1 = 2 * k + 1 + 2 by ring,
      Nat.doubleFactorial_add_two, h1, show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, pow_succ _ (2 * k + 1 + 1)]
    push_cast
    rw [show (2 * k + 1 + 2 : ℂ) = 2 * k + 3 by ring, show (2 * (k + 1) + 1 : ℂ) = 2 * k + 3 by ring]
    generalize z⁻¹ ^ (2 * k + 1 + 1) = X
    field_simp
  | more n h1 h2 =>
    have hn : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 1))
    have h := ((h2.mul_left ((2 * n + 3) * z)).sub (h1.mul_left ((n : ℂ) + 1))).div_const ((n : ℂ) + 2)
    rw [← legendreQ_rec, mul_div_cancel_left₀ _ hn, ← hasSum_nat_add_iff' 1] at h
    have hd := doubleFactorial_cast_ne_zero (2 * n + 1)
    have h3 : (2 * n + 3 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * n + 2))
    have e0 : (2 * n + 3) * z * (legendreQCoeff (n + 1) 0 * z⁻¹ ^ (n + 1 + 2 * 0 + 1)) -
        (n + 1) * (legendreQCoeff n 0 * z⁻¹ ^ (n + 2 * 0 + 1)) = 0 := by
      rw [legendreQCoeff, legendreQCoeff, show 2 * (n + 1) + 2 * 0 + 1 = 2 * n + 1 + 2 by ring, Nat.doubleFactorial_add_two,
        show n + 1 + 2 * 0 = n + 1 by ring, show n + 2 * 0 = n by ring, show 2 * n + 2 * 0 + 1 = 2 * n + 1 by ring,
        Nat.factorial_succ, pow_succ _ (n + 1)]
      push_cast
      rw [show (2 * n + 1 + 2 : ℂ) = 2 * n + 3 by ring]
      field_simp
      ring
    rw [Finset.sum_range_one, e0, zero_div, sub_zero] at h
    refine h.congr_fun fun k => ?_
    have hr := legendreQCoeff_rec n k
    rw [eq_div_iff hn, show n + 1 + 2 * (k + 1) + 1 = n + 2 + 2 * k + 1 + 1 by ring, pow_succ _ (n + 2 + 2 * k + 1),
      show n + 2 * (k + 1) + 1 = n + 2 + 2 * k + 1 by ring]
    have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
    linear_combination (-(z⁻¹ ^ (n + 2 + 2 * k + 1))) * hr -
      ((2 * n + 3) * legendreQCoeff (n + 1) (k + 1) * z⁻¹ ^ (n + 2 + 2 * k + 1)) * hzz

theorem riseProd_mul_half (n k : ℕ) : riseProd ((n : ℂ) / 2 + 1) k * riseProd ((n : ℂ) / 2 + 1 / 2) k * (4 ^ k * (n ! : ℂ)) =
    ((n + 2 * k)! : ℂ) := by
  induction k with
  | zero => simp [riseProd]
  | succ k ih =>
    rw [riseProd_succ, riseProd_succ, show n + 2 * (k + 1) = n + 2 * k + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    rw [← ih, pow_succ]
    ring

/-- **DLMF 14.3.7** for `μ = 0`, `ν = n`, `|z| > 1`:
`Q_n(z) = π^{1/2}n!/(2^{n+1}z^{n+1})·𝐅(½n + 1, ½n + ½; n + 3/2; 1/z²)`. By `differentiableAt_legendreQ`, `Q_n` is its analytic
continuation to `ℂ ∖ [−1, 1]`. -/
theorem legendreQ_eq_hypRegSeries (n : ℕ) {z : ℂ} (hz : 1 < ‖z‖) :
    legendreQ n z = ((√π : ℝ) : ℂ) * (n ! : ℂ) / (2 ^ (n + 1) * z ^ (n + 1)) *
      hypRegSeries (n / 2 + 1) (n / 2 + 1 / 2) (n + 3 / 2) (1 / z ^ 2) := by
  rw [← (hasSum_legendreQ n hz).tsum_eq, hypRegSeries, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hs := sqrt_pi_ne_zero_complex
  have hd := doubleFactorial_cast_ne_zero (2 * n + 2 * k + 1)
  have hk : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have hG := cGamma_nat_add_half (n + k + 1)
  rw [show 2 * (n + k + 1) - 1 = 2 * n + 2 * k + 1 by omega,
    show (((n + k + 1 : ℕ) : ℂ) + 1 / 2) = n + 3 / 2 + k by push_cast; ring] at hG
  rw [legendreQCoeff, hypRegCoeff, hG, ← riseProd_mul_half, show n + 2 * k + 1 = n + 1 + 2 * k by ring, pow_add, pow_mul,
    show n + k + 1 = n + 1 + k by ring, pow_add (2 : ℂ), show (4 : ℂ) = 2 * 2 by norm_num, mul_pow]
  generalize riseProd ((n : ℂ) / 2 + 1) k * riseProd ((n : ℂ) / 2 + 1 / 2) k = A
  rw [inv_pow, inv_pow, inv_pow, one_div_pow]
  field_simp
  ring

/-- `Q_n` on `(1, ∞)` is the function `Q^μ_ν` of §10.22 with `μ = 0`, `ν = n`. -/
theorem legendreQ_eq_assocLegendreQ (n : ℕ) {x : ℝ} (hx : 1 < x) : legendreQ n x = assocLegendreQ 0 n x := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  rw [legendreQ_eq_hypRegSeries n (by rw [norm_real, Real.norm_of_nonneg (by linarith)]; exact hx), assocLegendreQ]
  simp only [zero_mul, Complex.exp_zero, one_mul, add_zero, zero_div, cpow_zero, mul_one, Complex.Gamma_nat_eq_factorial]
  rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, cpow_natCast, cpow_natCast]
  push_cast
  rfl

end Azurite.DLMF
