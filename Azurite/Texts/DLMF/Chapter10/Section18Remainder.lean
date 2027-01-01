/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section18Asymp
public import Azurite.Texts.DLMF.Chapter10.Section22WSK
public import Azurite.Texts.DLMF.Chapter10.Section37

@[expose] public section

/-!
# DLMF §10.18(iii): the remainder of 10.18.17

"In (10.18.17) the remainder after `n` terms does not exceed the `(n + 1)`th term in absolute value and is of the same sign, provided that
`n > ν − ½`" (`dlmf_10_18_iii_M`, for every real `ν`, `n > |ν| − ½`, and every `x > 0`).

Proof from Nicholson's integral 10.9.30 (Watson §13.75 uses the same integral). With `c_k` defined by
`c_{k+1} = c_k(4ν² − (2k + 1)²)/((2k + 1)(2k + 2))`, the function `G_n(t) = cosh 2νt − cosh t∑_{k<n}c_k sinh^{2k}t` satisfies
`G_n″ − 4ν²G_n = 2n(2n − 1)c_n cosh t sinh^{2n−2}t`, `G_n(0) = G_n′(0) = 0` (`n ≥ 1`), so it has the sign of `c_n` (`nichG_sign`).
Integration against `K₀(2x sinh t)` turns `cosh t sinh^{2k}t` into the terms of 10.18.17 (10.43.19), and the remainder after `n` terms has the
sign of `c_n`, that after `n + 1` terms the sign of `c_{n+1}`, which is the opposite one for `n > |ν| − ½`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- The coefficients of `cosh 2νt/cosh t` in powers of `sinh²t`. -/
noncomputable def nichC (ν : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => nichC ν k * ((4 * ν ^ 2 - (2 * k + 1) ^ 2) / ((2 * k + 1) * (2 * k + 2)))

/-- `G_n(t) = cosh 2νt − cosh t∑_{k<n}c_k sinh^{2k}t`. -/
noncomputable def nichG (ν : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.cosh (2 * ν * t) - Real.cosh t * ∑ k ∈ Finset.range n, nichC ν k * Real.sinh t ^ (2 * k)

/-- If `G″ − a²G = f ≥ 0`, `G(0) = G′(0) = 0`, then `G ≥ 0` on `[0, ∞)`. -/
theorem nonneg_of_ode {G G' f : ℝ → ℝ} {a : ℝ} (h1 : ∀ t, HasDerivAt G (G' t) t) (h2 : ∀ t, HasDerivAt G' (a ^ 2 * G t + f t) t)
    (h0 : G 0 = 0) (h0' : G' 0 = 0) (hf : ∀ t, 0 ≤ t → 0 ≤ f t) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ G t := by
  have hexp (b s : ℝ) : HasDerivAt (fun s => Real.exp (b * s)) (b * Real.exp (b * s)) s := by
    have := ((hasDerivAt_id s).const_mul b).exp
    exact this.congr_deriv (by simp only [id, mul_one]; ring)
  -- `H = G′ + aG`
  have hH (s : ℝ) (hs : 0 ≤ s) : 0 ≤ G' s + a * G s := by
    have hd (s : ℝ) : HasDerivAt (fun s => (G' s + a * G s) * Real.exp (-a * s)) (f s * Real.exp (-a * s)) s :=
      (((h2 s).add ((h1 s).const_mul a)).mul (hexp (-a) s)).congr_deriv (by simp only [Pi.add_apply]; ring)
    have hm : MonotoneOn (fun s => (G' s + a * G s) * Real.exp (-a * s)) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun s _ => (hd s).continuousAt.continuousWithinAt)
        (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs => by
          rw [interior_Ici] at hs
          rw [(hd s).deriv]; exact mul_nonneg (hf s (le_of_lt hs)) (Real.exp_pos _).le
    have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hs) hs
    simp only [h0, h0', mul_zero, add_zero, zero_mul] at this
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hd (s : ℝ) : HasDerivAt (fun s => G s * Real.exp (a * s)) ((G' s + a * G s) * Real.exp (a * s)) s :=
    ((h1 s).mul (hexp a s)).congr_deriv (by ring)
  have hm : MonotoneOn (fun s => G s * Real.exp (a * s)) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs => by
        rw [interior_Ici] at hs
        rw [(hd s).deriv]; exact mul_nonneg (hH s (le_of_lt hs)) (Real.exp_pos _).le
  have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only [h0, zero_mul] at this
  exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)

/-- The equation of `G_{n+1}`. -/
theorem nichG_ode (ν : ℝ) (n : ℕ) : ∃ G' : ℝ → ℝ, (∀ t, HasDerivAt (nichG ν (n + 1)) (G' t) t) ∧
    (∀ t, HasDerivAt G' ((2 * ν) ^ 2 * nichG ν (n + 1) t + (2 * n + 1) * (2 * n + 2) * nichC ν (n + 1) * (Real.cosh t * Real.sinh t ^ (2 * n))) t) ∧
    nichG ν (n + 1) 0 = 0 ∧ G' 0 = 0 := by
  have hcs (t : ℝ) := Real.cosh_sq t
  induction n with
  | zero =>
    refine ⟨fun t => 2 * ν * Real.sinh (2 * ν * t) - Real.sinh t, fun t => ?_, fun t => ?_, by simp [nichG, nichC], by simp⟩
    · have h := (((hasDerivAt_id t).const_mul (2 * ν)).cosh).sub (Real.hasDerivAt_cosh t)
      refine (h.congr_deriv (by simp only [id, mul_one]; ring)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      simp [nichG, nichC]
    · have h := ((((hasDerivAt_id t).const_mul (2 * ν)).sinh).const_mul (2 * ν)).sub (Real.hasDerivAt_sinh t)
      refine h.congr_deriv ?_
      have hc1 : nichC ν (0 + 1) = (4 * ν ^ 2 - 1) / 2 := by simp [nichC]
      rw [hc1]
      simp only [nichG, nichC, id, zero_add, Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero, Nat.cast_zero]
      ring
  | succ n ih =>
    obtain ⟨G', h1, h2, h3, h4⟩ := ih
    set c := nichC ν (n + 1) with hc
    have hS (m : ℕ) (t : ℝ) : HasDerivAt (fun t => Real.sinh t ^ (m + 1)) ((m + 1) * Real.sinh t ^ m * Real.cosh t) t :=
      ((Real.hasDerivAt_sinh t).pow (m + 1)).congr_deriv (by push_cast; rfl)
    have e (t : ℝ) : nichG ν (n + 1 + 1) t = nichG ν (n + 1) t - c * (Real.cosh t * Real.sinh t ^ (2 * n + 1 + 1)) := by
      rw [nichG, Finset.sum_range_succ, nichG, ← hc, show 2 * (n + 1) = 2 * n + 1 + 1 by ring]; ring
    -- `(cosh t sinh^{2n+2} t)′ = sinh^{2n+3} t + (2n + 2)cosh² t sinh^{2n+1} t = (2n + 3)sinh^{2n+3} + (2n + 2)sinh^{2n+1}`
    refine ⟨fun t => G' t - c * ((2 * n + 3) * Real.sinh t ^ (2 * n + 2 + 1) + (2 * n + 2) * Real.sinh t ^ (2 * n + 1)), fun t => ?_, fun t => ?_,
      by rw [e, h3]; simp, by simp [h4]⟩
    · refine (((h1 t).sub (((Real.hasDerivAt_cosh t).mul (hS (2 * n + 1) t)).const_mul c)).congr_deriv ?_).congr_of_eventuallyEq
        (Eventually.of_forall e)
      push_cast
      linear_combination -(c * (2 * n + 2) * Real.sinh t ^ (2 * n + 1)) * hcs t
    · refine ((h2 t).sub ((((hS (2 * n + 2) t).const_mul (2 * (n : ℝ) + 3)).add ((hS (2 * n) t).const_mul (2 * (n : ℝ) + 2))).const_mul c)).congr_deriv ?_
      have hrec : nichC ν (n + 1 + 1) * ((2 * (n + 1 : ℕ) + 1) * (2 * (n + 1 : ℕ) + 2)) = c * (4 * ν ^ 2 - (2 * (n + 1 : ℕ) + 1) ^ 2) := by
        rw [show nichC ν (n + 1 + 1) = c * _ from rfl]; field_simp
      rw [e]
      push_cast at hrec ⊢
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
      linear_combination -(Real.cosh t * Real.sinh t ^ (2 * n + 1 + 1)) * hrec

/-- `G_n` has the sign of `c_n`: `c_nG_n(t) ≥ 0`, `t ≥ 0`. -/
theorem nichG_sign (ν : ℝ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ nichC ν n * nichG ν n t := by
  rcases n with _ | n
  · simp only [nichC, nichG, Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero, one_mul]; exact (Real.cosh_pos _).le
  obtain ⟨G', h1, h2, h3, h4⟩ := nichG_ode ν n
  set c := nichC ν (n + 1)
  refine nonneg_of_ode (G := fun t => c * nichG ν (n + 1) t) (G' := fun t => c * G' t) (a := 2 * ν)
    (f := fun t => (2 * n + 1) * (2 * n + 2) * c ^ 2 * (Real.cosh t * Real.sinh t ^ (2 * n))) (fun t => (h1 t).const_mul c)
    (fun t => ((h2 t).const_mul c).congr_deriv (by ring)) (by simp [h3]) (by simp [h4]) (fun t _ => ?_) ht
  have := (Real.cosh_pos t).le
  have h5 : 0 ≤ Real.sinh t ^ (2 * n) := by rw [pow_mul]; positivity
  positivity

/-! ### Integration against `K₀(2x sinh t)` -/

/-- `∫₀^∞ u^{2k}K₀(u)du = ½π((2k − 1)!!)²`, in the form `m_{k+1} = (2k + 1)²m_k`, `m_0 = ½π`. -/
noncomputable def k0Moment : ℕ → ℝ
  | 0 => π / 2
  | k + 1 => (2 * k + 1) ^ 2 * k0Moment k

theorem integral_besselKr_zero_pow (k : ℕ) : IntegrableOn (fun u : ℝ => u ^ (2 * k) * besselKr 0 u) (Ioi 0) ∧
    ∫ u in Ioi (0 : ℝ), u ^ (2 * k) * besselKr 0 u = k0Moment k := by
  obtain ⟨h1, h2⟩ := integral_besselK_mellin (s := ((2 * k + 1 : ℕ) : ℂ)) (ν := 0) (by simp; positivity) one_pos
  have e : ∀ u ∈ Ioi (0 : ℝ), besselK 0 ((1 : ℝ) * u) * (u : ℂ) ^ (((2 * k + 1 : ℕ) : ℂ) - 1) = ((u ^ (2 * k) * besselKr 0 u : ℝ) : ℂ) :=
    fun u hu => by
      have := besselKr_eq 0 hu
      rw [ofReal_zero] at this
      rw [ofReal_one, one_mul, ← this, show ((2 * k + 1 : ℕ) : ℂ) - 1 = ((2 * k : ℕ) : ℂ) by push_cast; ring, cpow_natCast]
      push_cast; ring
  have h1' := (h1.congr_fun e measurableSet_Ioi).re
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_complex_ofReal] at h2
  refine ⟨h1'.congr (Eventually.of_forall fun u => ?_), ?_⟩
  · simp only [RCLike.re_to_complex, ofReal_re]
  have hm : ((k0Moment k : ℝ) : ℂ) = 1 / 4 * ((1 / 2 : ℝ) : ℂ) ^ (-((2 * k + 1 : ℕ) : ℂ)) *
      (Gamma ((((2 * k + 1 : ℕ) : ℂ) + 0) / 2) * Gamma ((((2 * k + 1 : ℕ) : ℂ) - 0) / 2)) := by
    clear h1 h2 h1' e
    have e2 (k : ℕ) : ((1 / 2 : ℝ) : ℂ) ^ (-((2 * k + 1 : ℕ) : ℂ)) = 2 ^ (2 * k + 1) := by
      rw [cpow_neg, cpow_natCast, ← inv_pow]; congr 1; push_cast; norm_num
    rw [e2, add_zero, sub_zero]
    induction k with
    | zero =>
      have hG : Gamma ((1 : ℂ) / 2) * Gamma ((1 : ℂ) / 2) = π := by
        rw [Complex.Gamma_one_half_eq, ← cpow_add _ _ (ofReal_ne_zero.2 Real.pi_ne_zero)]; norm_num
      simp only [k0Moment, mul_zero, zero_add, Nat.cast_one, pow_one]
      rw [hG]; push_cast; ring
    | succ k ih =>
      have hk : (((2 * k + 1 : ℕ) : ℂ) / 2) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.2 (by omega)) two_ne_zero
      rw [show ((2 * (k + 1) + 1 : ℕ) : ℂ) / 2 = ((2 * k + 1 : ℕ) : ℂ) / 2 + 1 by push_cast; ring, Complex.Gamma_add_one _ hk,
        show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, pow_add, k0Moment, ofReal_mul, ih]
      push_cast; ring
  have : (((∫ u in Ioi (0 : ℝ), u ^ (2 * k) * besselKr 0 u) : ℝ) : ℂ) = (k0Moment k : ℂ) := by rw [h2, hm]
  exact_mod_cast this

/-- `∫₀^∞ cosh t sinh^{2k}t K₀(2x sinh t)dt = m_k/(2x)^{2k+1}`. -/
theorem integral_cosh_sinh_pow (k : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.cosh t * Real.sinh t ^ (2 * k) * besselKr 0 (2 * x * Real.sinh t)) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), Real.cosh t * Real.sinh t ^ (2 * k) * besselKr 0 (2 * x * Real.sinh t) = k0Moment k / (2 * x) ^ (2 * k + 1) := by
  obtain ⟨h1, h2⟩ := integral_besselKr_zero_pow k
  have h2x : 0 < 2 * x := by positivity
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t => 2 * x * Real.sinh t) (2 * x * Real.cosh t) (Ioi 0) t := fun t _ =>
    ((Real.hasDerivAt_sinh t).const_mul (2 * x)).hasDerivWithinAt
  have hinj : InjOn (fun t => 2 * x * Real.sinh t) (Ioi 0) := fun a _ b _ h => Real.sinh_injective (mul_left_cancel₀ h2x.ne' h)
  have himg : (fun t => 2 * x * Real.sinh t) '' Ioi 0 = Ioi 0 := by
    ext u; constructor
    · rintro ⟨t, ht, rfl⟩; exact mul_pos h2x (Real.sinh_pos_iff.2 ht)
    · intro hu
      refine ⟨Real.arsinh (u / (2 * x)), Real.arsinh_pos_iff.2 (div_pos hu h2x), ?_⟩
      simp only [Real.sinh_arsinh]; field_simp
  have key : ∀ t ∈ Ioi (0 : ℝ), |2 * x * Real.cosh t| • ((2 * x * Real.sinh t) ^ (2 * k) * besselKr 0 (2 * x * Real.sinh t)) =
      (2 * x) ^ (2 * k + 1) * (Real.cosh t * Real.sinh t ^ (2 * k) * besselKr 0 (2 * x * Real.sinh t)) := fun t _ => by
    rw [abs_of_pos (mul_pos h2x (Real.cosh_pos t)), smul_eq_mul, mul_pow, pow_succ]; ring
  have hp : (2 * x) ^ (2 * k + 1) ≠ 0 := by positivity
  constructor
  · have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj (fun u => u ^ (2 * k) * besselKr 0 u)).1 (by rwa [himg])
    have h' := (h.congr_fun key measurableSet_Ioi).const_mul ((2 * x) ^ (2 * k + 1))⁻¹
    refine h'.congr (Eventually.of_forall fun t => ?_)
    simp only; rw [inv_mul_cancel_left₀ hp]
  · have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj (fun u => u ^ (2 * k) * besselKr 0 u)
    rw [himg, h2, setIntegral_congr_fun measurableSet_Ioi key, integral_const_mul] at h
    rw [h, mul_div_cancel_left₀ _ hp]

theorem besselM2CoeffR_eq_moment (ν : ℝ) (k : ℕ) : besselM2CoeffR ν k = 2 / π * (nichC ν k * k0Moment k) := by
  induction k with
  | zero => simp only [besselM2CoeffR, Finset.range_zero, Finset.prod_empty, nichC, k0Moment, one_mul]; field_simp
  | succ k ih =>
    have h : besselM2CoeffR ν (k + 1) = besselM2CoeffR ν k * ((2 * (k : ℝ) + 1) / (2 * k + 2) * (4 * ν ^ 2 - (2 * k + 1) ^ 2)) := by
      rw [besselM2CoeffR, Finset.prod_range_succ]; rfl
    rw [h, ih, nichC, k0Moment]; field_simp

/-- The remainder of 10.18.17 as an integral. -/
theorem besselM_sq_sub_sum (ν : ℝ) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    IntegrableOn (fun t : ℝ => nichG ν n t * besselKr 0 (2 * x * Real.sinh t)) (Ioi 0) ∧
    besselM ν x ^ 2 - 2 / (π * x) * ∑ k ∈ Finset.range n, besselM2CoeffR ν k / (2 * x) ^ (2 * k) =
      8 / π ^ 2 * ∫ t in Ioi (0 : ℝ), nichG ν n t * besselKr 0 (2 * x * Real.sinh t) := by
  obtain ⟨i1, e1⟩ := norm_sq_hankelH1_ofReal ν hx
  have hi : IntegrableOn (fun t : ℝ => ∑ k ∈ Finset.range n, nichC ν k * (Real.cosh t * Real.sinh t ^ (2 * k) * besselKr 0 (2 * x * Real.sinh t)))
      (Ioi 0) := integrable_finsetSum _ fun k _ => (integral_cosh_sinh_pow k hx).1.const_mul _
  have e : (fun t : ℝ => nichG ν n t * besselKr 0 (2 * x * Real.sinh t)) = fun t => Real.cosh (2 * ν * t) * besselKr 0 (2 * x * Real.sinh t) -
      ∑ k ∈ Finset.range n, nichC ν k * (Real.cosh t * Real.sinh t ^ (2 * k) * besselKr 0 (2 * x * Real.sinh t)) := funext fun t => by
    rw [nichG, sub_mul, Finset.mul_sum, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  refine ⟨i1.sub hi, ?_⟩
  rw [integral_sub i1 hi, integral_finsetSum _ fun k _ => (integral_cosh_sinh_pow k hx).1.const_mul _, besselM_eq_norm ν hx, e1, mul_sub,
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, (integral_cosh_sinh_pow k hx).2, besselM2CoeffR_eq_moment, pow_succ]
  have := Real.pi_ne_zero
  field_simp
  ring

/-- The remainder after `n` terms has the sign of the coefficient of the next term, for every `n`, real `ν` and `x > 0`. -/
theorem besselM_rem_sign (ν : ℝ) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 ≤ nichC ν n * (besselM ν x ^ 2 - 2 / (π * x) * ∑ k ∈ Finset.range n, besselM2CoeffR ν k / (2 * x) ^ (2 * k)) := by
  rw [(besselM_sq_sub_sum ν hx n).2, mul_left_comm, ← integral_const_mul]
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t ht => ?_)
  rw [← mul_assoc]
  exact mul_nonneg (nichG_sign ν n (le_of_lt ht)) (besselKr_pos 0 (mul_pos (by positivity) (Real.sinh_pos_iff.2 ht))).le

theorem k0Moment_pos (k : ℕ) : 0 < k0Moment k := by
  induction k with
  | zero => exact div_pos Real.pi_pos two_pos
  | succ k ih => rw [k0Moment]; positivity

/-- **DLMF §10.18(iii)**, remainder of 10.18.17: for real `ν`, `n > |ν| − ½` and `x > 0`, the remainder after `n` terms is `θ` times the next
term, `0 ≤ θ ≤ 1`. -/
theorem dlmf_10_18_iii_M {ν : ℝ} {n : ℕ} (hn : |ν| - 1 / 2 < n) {x : ℝ} (hx : 0 < x) : ∃ θ ∈ Icc (0 : ℝ) 1,
    besselM ν x ^ 2 = 2 / (π * x) * (∑ k ∈ Finset.range n, besselM2CoeffR ν k / (2 * x) ^ (2 * k) +
      θ * (besselM2CoeffR ν n / (2 * x) ^ (2 * n))) := by
  have hπ := Real.pi_pos
  set S := 2 / (π * x) * ∑ k ∈ Finset.range n, besselM2CoeffR ν k / (2 * x) ^ (2 * k) with hS
  set T := 2 / (π * x) * (besselM2CoeffR ν n / (2 * x) ^ (2 * n)) with hT
  set R := besselM ν x ^ 2 - S with hR
  have h1 : 0 ≤ nichC ν n * R := besselM_rem_sign ν hx n
  have h2 := besselM_rem_sign ν hx (n + 1)
  rw [Finset.sum_range_succ, mul_add, ← hS, ← hT, ← sub_sub, ← hR] at h2
  -- `T = c_n·(positive)`, `c_{n+1} = −c_n·(positive)`
  obtain ⟨p, hp, hTp⟩ : ∃ p : ℝ, 0 < p ∧ T = nichC ν n * p := by
    refine ⟨2 / (π * x) * (2 / π * k0Moment n / (2 * x) ^ (2 * n)), by have := k0Moment_pos n; positivity, ?_⟩
    rw [hT, besselM2CoeffR_eq_moment]; ring
  obtain ⟨q, hq, hcq⟩ : ∃ q : ℝ, 0 < q ∧ nichC ν (n + 1) = -(nichC ν n * q) := by
    refine ⟨((2 * n + 1) ^ 2 - 4 * ν ^ 2) / ((2 * n + 1) * (2 * n + 2)), ?_, by rw [nichC]; ring⟩
    have h3 : |2 * ν| < 2 * n + 1 := by rw [abs_mul, abs_two]; linarith
    have h4 : (2 * ν) ^ 2 < (2 * n + 1) ^ 2 := by
      rw [← sq_abs]; exact pow_lt_pow_left₀ h3 (abs_nonneg _) two_ne_zero
    exact div_pos (by linarith) (by positivity)
  have h5 : 0 ≤ nichC ν n * (T - R) := by
    rw [hcq] at h2
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ q * (nichC ν n * (T - R))) hq
  have hM : besselM ν x ^ 2 = S + R := by rw [hR]; ring
  rcases eq_or_ne (nichC ν n) 0 with h0 | h0
  · -- the series terminates: then `R = 0`
    have hG0 : R = 0 := by
      rw [hR, hS, (besselM_sq_sub_sum ν hx n).2]
      have hz : ∀ t ∈ Ioi (0 : ℝ), nichG ν n t * besselKr 0 (2 * x * Real.sinh t) = 0 := fun t ht => by
        rcases n with _ | n
        · simp [nichC] at h0
        obtain ⟨G', g1, g2, g3, g4⟩ := nichG_ode ν n
        rw [h0] at g2
        have a := nonneg_of_ode (a := 2 * ν) (f := fun _ => 0) g1 (fun t => (g2 t).congr_deriv (by ring)) g3 g4 (fun _ _ => le_rfl) (le_of_lt ht)
        have b := nonneg_of_ode (G := fun t => -nichG ν (n + 1) t) (G' := fun t => -G' t) (a := 2 * ν) (f := fun _ => 0) (fun t => (g1 t).neg)
          (fun t => ((g2 t).neg).congr_deriv (by ring)) (by simp [g3]) (by simp [g4]) (fun _ _ => le_rfl) (le_of_lt ht)
        rw [le_antisymm (by linarith) a, zero_mul]
      rw [setIntegral_congr_fun measurableSet_Ioi hz]; simp
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [hM, hG0, zero_mul, add_zero, add_zero]
  · have hc2 : 0 < nichC ν n ^ 2 := by positivity
    have hTne : T ≠ 0 := by rw [hTp]; exact mul_ne_zero h0 hp.ne'
    have e : R / T = nichC ν n * R / (nichC ν n ^ 2 * p) := by rw [hTp]; field_simp
    refine ⟨R / T, ⟨by rw [e]; positivity, ?_⟩, ?_⟩
    · rw [e, div_le_one (by positivity)]
      rw [mul_sub, hTp] at h5
      linarith
    · rw [mul_add, ← hS, hM, mul_left_comm, ← hT, div_mul_cancel₀ _ hTne]

end Azurite.DLMF
