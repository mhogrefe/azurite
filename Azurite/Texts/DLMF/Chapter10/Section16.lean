/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section15Half
public import Azurite.Texts.DLMF.Chapter8.Section5

@[expose] public section

/-!
# DLMF §10.16: Relations to Other Functions

* 10.16.1, 10.16.2 (`z ∉ (−∞, 0]`, principal powers): `J_{±1/2}`, `Y_{±1/2}`, `H_{±1/2}^{(1,2)}`
  from the series.
* 10.16.9: `J_ν = (½z)^ν/Γ(ν+1) ₀F₁(−; ν+1; −¼z²)` (`ν ≠ −1, −2, …`).
* 10.16.5 (`2ν ≠ −1, −2, …`): Kummer's second transformation
  `Γ(ν+1)E_ν(z) = e^{−iz} M(ν+½, 2ν+1, 2iz)`, proved by an ODE argument: both sides satisfy
  `zy″ + (2ν+1)y′ + zy = 0` (from 10.2.1, resp. Kummer's equation 13.2.1 for `M`) with `y(0) = 1`,
  and such a solution is unique among entire functions (`eq_zero_of_ode`, all Taylor coefficients at
  `0` vanish by the differentiated equation).
* 10.16.7 (`2ν ≠ −1, −2, …`, `z ≠ 0`, upper sign `ph z ≤ ½π`, lower sign `ph z > −½π`): via
  Whittaker's `M_{0,ν}` (13.14.2).

Deferred: 10.16.3, 10.16.4 (parabolic cylinder `W(a, x)`, §12.14), 10.16.6 (Kummer's `U`),
10.16.8 (Whittaker's `W_{0,ν}`); the Airy relations point to §9.6.
-/

open Complex Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

/-! ### 10.16.1, 10.16.2 -/

theorem besselE_half_eq {z : ℂ} (hz : z ≠ 0) :
    besselE (1 / 2) z = 2 / ((√π : ℝ) : ℂ) * Complex.sin z / z := by
  have hE := (hasSum_besselE_half z).tsum_eq
  rw [tsum_mul_left] at hE
  rw [eq_div_iff hz, mul_comm]; exact hE

theorem besselE_neg_half_eq (z : ℂ) :
    besselE (-1 / 2) z = 1 / ((√π : ℝ) : ℂ) * Complex.cos z :=
  (hasSum_besselE_neg_half z).tsum_eq

theorem half_mul_cpow_half (z : ℂ) :
    (1 / 2 * z) ^ (1 / 2 : ℂ) = ((√(1 / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) := by
  rw [mul_cpow (by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, arg_ofReal_of_nonneg (by norm_num),
      zero_add]
    exact ⟨neg_pi_lt_arg z, arg_le_pi z⟩),
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow (by norm_num),
    ← Real.sqrt_eq_rpow]

/-- `(2/(πz))^{1/2} = √(2/π) / z^{1/2}` off the negative axis. -/
theorem two_div_pi_cpow_half {z : ℂ} (hz : z ∈ slitPlane) :
    (2 / (π * z)) ^ (1 / 2 : ℂ) = ((√(2 / π) : ℝ) : ℂ) * (z ^ (1 / 2 : ℂ))⁻¹ := by
  have hπ := Real.pi_pos
  rw [show 2 / (π * z) = ((2 / π : ℝ) : ℂ) * z⁻¹ by push_cast; field_simp, mul_cpow (by
    rw [arg_ofReal_of_nonneg (by positivity), zero_add]
    exact ⟨neg_pi_lt_arg _, arg_le_pi _⟩),
    inv_cpow _ _ (slitPlane_arg_ne_pi hz), show ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]

theorem sqrt_consts : √(1 / 2) * 2 = √(2 / π) * √π ∧ √(1 / 2) * √π * √(2 / π) = 1 := by
  have hπ := Real.pi_pos
  constructor
  · have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h2p : 0 < √2 := by positivity
    rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hπ.ne',
      Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_one]
    field_simp
    linarith
  · rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      show 1 / 2 * π * (2 / π) = 1 by field_simp, Real.sqrt_one]

theorem besselJ_half_eq {z : ℂ} (hz : z ∈ slitPlane) :
    besselJ (1 / 2) z = (2 / (π * z)) ^ (1 / 2 : ℂ) * Complex.sin z := by
  have hz0 := slitPlane_ne_zero hz
  have hs : z ^ (1 / 2 : ℂ) ≠ 0 := (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hz0
  have hss : z ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ) = z := by
    rw [← cpow_add _ _ hz0]; norm_num
  rw [besselJ_eq_mul_besselE, besselE_half_eq hz0, half_mul_cpow_half, two_div_pi_cpow_half hz]
  have hsp : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have k := congrArg (fun x : ℝ => (x : ℂ)) sqrt_consts.1
  push_cast at k
  field_simp
  linear_combination ((z ^ (1 / 2 : ℂ)) ^ 2 * Complex.sin z) * k +
    (((√(2 / π) : ℝ) : ℂ) * ((√π : ℝ) : ℂ) * Complex.sin z) * hss

theorem besselJ_neg_half_eq {z : ℂ} (hz : z ∈ slitPlane) :
    besselJ (-1 / 2) z = (2 / (π * z)) ^ (1 / 2 : ℂ) * Complex.cos z := by
  have hz0 := slitPlane_ne_zero hz
  have hs : z ^ (1 / 2 : ℂ) ≠ 0 := (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hz0
  rw [besselJ_eq_mul_besselE, besselE_neg_half_eq, show (-1 / 2 : ℂ) = -(1 / 2) by ring, cpow_neg,
    half_mul_cpow_half, two_div_pi_cpow_half hz]
  have hsp : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hh : ((√(1 / 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have k := congrArg (fun x : ℝ => (x : ℂ)) sqrt_consts.2
  push_cast at k
  field_simp
  linear_combination (-Complex.cos z) * k

theorem besselY_half_eq (z : ℂ) : besselY (1 / 2) z = -besselJ (-1 / 2) z := by
  rw [besselY_eq_of_not_int not_int_half, show (1 / 2 : ℂ) * π = π / 2 by ring,
    Complex.cos_pi_div_two, Complex.sin_pi_div_two, show -(1 / 2 : ℂ) = -1 / 2 by ring]
  ring

theorem besselY_neg_half_eq (z : ℂ) : besselY (-1 / 2) z = besselJ (1 / 2) z := by
  rw [besselY_eq_of_not_int not_int_neg_half, show (-1 / 2 : ℂ) * π = -(π / 2) by ring,
    Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two, Complex.sin_pi_div_two,
    show -(-1 / 2 : ℂ) = 1 / 2 by ring]
  ring

/-- **DLMF 10.16.1** (`z ∉ (−∞, 0]`). -/
theorem dlmf_10_16_1 {z : ℂ} (hz : z ∈ slitPlane) :
    (besselJ (1 / 2) z = besselY (-1 / 2) z ∧
      besselY (-1 / 2) z = (2 / (π * z)) ^ (1 / 2 : ℂ) * Complex.sin z) ∧
    (besselJ (-1 / 2) z = -besselY (1 / 2) z ∧
      -besselY (1 / 2) z = (2 / (π * z)) ^ (1 / 2 : ℂ) * Complex.cos z) := by
  refine ⟨⟨(besselY_neg_half_eq z).symm, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [besselY_neg_half_eq, besselJ_half_eq hz]
  · rw [besselY_half_eq, neg_neg]
  · rw [besselY_half_eq, neg_neg, besselJ_neg_half_eq hz]

/-- **DLMF 10.16.2** (`z ∉ (−∞, 0]`). -/
theorem dlmf_10_16_2 {z : ℂ} (hz : z ∈ slitPlane) :
    (hankelH1 (1 / 2) z = -I * hankelH1 (-1 / 2) z ∧
      -I * hankelH1 (-1 / 2) z = -I * (2 / (π * z)) ^ (1 / 2 : ℂ) * cexp (I * z)) ∧
    (hankelH2 (1 / 2) z = I * hankelH2 (-1 / 2) z ∧
      I * hankelH2 (-1 / 2) z = I * (2 / (π * z)) ^ (1 / 2 : ℂ) * cexp (-I * z)) := by
  have e1 : cexp (I * z) = Complex.cos z + Complex.sin z * I := by
    rw [mul_comm, Complex.exp_mul_I]
  have e2 : cexp (-I * z) = Complex.cos z - Complex.sin z * I := by
    rw [show -I * z = -z * I by ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  simp only [hankelH1, hankelH2, besselY_half_eq, besselY_neg_half_eq, besselJ_half_eq hz,
    besselJ_neg_half_eq hz, e1, e2]
  refine ⟨⟨?_, by ring⟩, ⟨?_, by ring⟩⟩
  · linear_combination ((2 / (π * z)) ^ (1 / 2 : ℂ) * Complex.sin z) * I_sq
  · linear_combination ((2 / (π * z)) ^ (1 / 2 : ℂ) * Complex.sin z) * I_sq


/-! ### 10.16.9 -/

/-- **DLMF 10.16.9**: `J_ν(z) = (½z)^ν/Γ(ν+1) · ₀F₁(−; ν+1; −¼z²)`, `ν ≠ −1, −2, …`. -/
theorem dlmf_10_16_9 {ν : ℂ} (hν : ∀ n : ℕ, ν + 1 ≠ -n) (z : ℂ) :
    besselJ ν z = (1 / 2 * z) ^ ν / Gamma (ν + 1) * hypergeomPFQ [] [ν + 1] (-1 / 4 * z ^ 2) := by
  rw [besselJ_eq_mul_besselE, besselE, hypergeomPFQ, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hG := Gamma_add_natCast_eq hν k
  rw [besselC, show ν + k + 1 = ν + 1 + k by ring, hG]
  simp only [List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one]
  rw [show (-1 / 4 * z ^ 2) ^ k = (-1) ^ k * (1 / 4 * z ^ 2) ^ k by rw [← mul_pow]; ring]
  ring

/-! ### Uniqueness for `zy″ + py′ + zy = 0` -/

/-- An entire solution of `zy″ + py′ + zy = 0` with `y(0) = 0` vanishes when
`p ≠ 0, −1, −2, …`: the equation differentiated `n` times reads
`zy⁽ⁿ⁺²⁾ + (p+n)y⁽ⁿ⁺¹⁾ + zy⁽ⁿ⁾ + ny⁽ⁿ⁻¹⁾ = 0`, so all Taylor coefficients at `0` vanish. -/
theorem eq_zero_of_ode {h h1 h2 : ℂ → ℂ} {p : ℂ} (hp : ∀ n : ℕ, p + n ≠ 0)
    (hd : ∀ z, HasDerivAt h (h1 z) z) (hd1 : ∀ z, HasDerivAt h1 (h2 z) z)
    (hode : ∀ z, z * h2 z + p * h1 z + z * h z = 0) (h0 : h 0 = 0) (z : ℂ) : h z = 0 := by
  have hdiff : Differentiable ℂ h := fun z => (hd z).differentiableAt
  have hcd : ContDiff ℂ ⊤ h := hdiff.contDiff
  set D : ℕ → ℂ → ℂ := fun n => iteratedDeriv n h with hDdef
  have hD : ∀ n w, HasDerivAt (D n) (D (n + 1) w) w := fun n w => by
    have := ((hcd.differentiable_iteratedDeriv n (by exact_mod_cast WithTop.coe_lt_top _)) w).hasDerivAt
    simpa [hDdef, iteratedDeriv_succ] using this
  have hD0 : D 0 = h := iteratedDeriv_zero
  have hD1 : D 1 = h1 := by
    simp only [hDdef, iteratedDeriv_one]; exact funext fun w => (hd w).deriv
  have hD2 : D 2 = h2 := by
    simp only [hDdef, iteratedDeriv_succ, iteratedDeriv_zero]
    funext w
    rw [show deriv h = h1 from funext fun w => (hd w).deriv]; exact (hd1 w).deriv
  have claim : ∀ n w, w * D (n + 2) w + (p + n) * D (n + 1) w + w * D n w +
      n * D (n - 1) w = 0 := by
    intro n
    induction n with
    | zero => intro w; simp only [hD0, hD1, hD2, Nat.cast_zero, add_zero, zero_mul]; exact hode w
    | succ n ih =>
      intro w
      have hf : HasDerivAt (fun w => w * D (n + 2) w + (p + n) * D (n + 1) w + w * D n w +
          (n : ℂ) * D (n - 1) w) (1 * D (n + 2) w + w * D (n + 2 + 1) w + (p + n) * D (n + 1 + 1) w +
          (1 * D n w + w * D (n + 1) w) + n * D (n - 1 + 1) w) w :=
        ((((hasDerivAt_id w).mul (hD (n + 2) w)).add ((hD (n + 1) w).const_mul (p + n))).add
          ((hasDerivAt_id w).mul (hD n w))).add ((hD (n - 1) w).const_mul (n : ℂ))
      have e : (fun w => w * D (n + 2) w + (p + n) * D (n + 1) w + w * D n w +
          (n : ℂ) * D (n - 1) w) = fun _ => 0 := funext fun w => ih w
      rw [e] at hf
      have hz := (hasDerivAt_const w (0 : ℂ)).unique hf
      have hn : (n : ℂ) * D (n - 1 + 1) w = n * D n w := by
        rcases n with _ | n <;> simp
      rw [show n + 1 + 2 = n + 3 by ring, show n + 1 + 1 = n + 2 by ring,
        show n + 1 - 1 = n by omega]
      push_cast
      linear_combination -hz - hn
  have hv : ∀ n, D n 0 = 0 ∧ D (n + 1) 0 = 0 := by
    intro n
    induction n with
    | zero =>
      refine ⟨by rw [hD0]; exact h0, ?_⟩
      have := claim 0 0
      simp only [zero_mul, zero_add, Nat.cast_zero, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (by simpa using hp 0)
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have := claim (n + 1) 0
      simp only [zero_mul, zero_add, show n + 1 - 1 = n by omega, ih.1, mul_zero, add_zero] at this
      have hp' : p + ((n + 1 : ℕ) : ℂ) ≠ 0 := hp (n + 1)
      exact (mul_eq_zero.1 this).resolve_left hp'
  rw [← Complex.taylorSeries_eq_of_entire' 0 z hdiff]
  simp [show ∀ n, iteratedDeriv n h 0 = 0 from fun n => (hv n).1]


/-! ### Kummer's `M` as a power series -/

theorem pochEval_ne_zero {b : ℂ} (hb : ∀ n : ℕ, b ≠ -n) : ∀ k : ℕ, (ascPochhammer ℂ k).eval b ≠ 0
  | 0 => by simp
  | k + 1 => by
    rw [ascPochhammer_succ_eval]
    exact mul_ne_zero (pochEval_ne_zero hb k) (add_natCast_ne_zero_of_ne_neg hb k)

/-- The coefficients `(a)ₛ/((b)ₛ s!)` of `M(a, b, ·)`. -/
noncomputable def kmC (a b : ℂ) (s : ℕ) : ℂ :=
  (ascPochhammer ℂ s).eval a / (ascPochhammer ℂ s).eval b / s !

theorem kummerM_eq_pseries (a b w : ℂ) : kummerM a b w = pseries (kmC a b) w :=
  tsum_congr fun s => by unfold kmC; ring

theorem kmC_rec (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b ≠ -n) (k : ℕ) :
    ((k : ℂ) + 1) * (b + k) * kmC a b (k + 1) = (a + k) * kmC a b k := by
  have h1 := pochEval_ne_zero hb k
  have h2 := add_natCast_ne_zero_of_ne_neg hb k
  have h3 : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  unfold kmC
  rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp

theorem kmC_entire (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b ≠ -n) : IsEntireCoeff (kmC a b) := by
  intro R hR
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  rw [eventually_atTop]
  refine ⟨⌈2 * R * ‖a‖ + 2 * R + ‖b‖ + 1⌉₊, fun k hk => ?_⟩
  have hk' : 2 * R * ‖a‖ + 2 * R + ‖b‖ + 1 ≤ k := (Nat.ceil_le).1 hk
  have hrec := congrArg norm (kmC_rec a hb k)
  rw [norm_mul, norm_mul, norm_mul] at hrec
  have hk1 : ‖(k : ℂ) + 1‖ = k + 1 := by
    rw [show (k : ℂ) + 1 = ((k + 1 : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_of_nonneg
      (by positivity)]
  have hbk : (k : ℝ) - ‖b‖ ≤ ‖b + k‖ := by
    have := norm_sub_norm_le ((k : ℂ)) (-b)
    simp only [sub_neg_eq_add, norm_neg, Complex.norm_natCast] at this
    rw [add_comm] at this; linarith
  have hak : ‖a + k‖ ≤ ‖a‖ + k := by
    have := norm_add_le a (k : ℂ); simpa using this
  set N1 := ‖kmC a b (k + 1)‖
  set N0 := ‖kmC a b k‖
  have hN1 : 0 ≤ N1 := norm_nonneg _
  have hN0 : 0 ≤ N0 := norm_nonneg _
  rw [hk1] at hrec
  simp only [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg hR, abs_of_nonneg hN1,
    abs_of_nonneg hN0, pow_succ]
  have hRa := mul_nonneg hR (norm_nonneg a)
  have hd : 2 * R ≤ (k : ℝ) - ‖b‖ := by linarith
  have hd2 : 2 * R * ‖a‖ ≤ (k : ℝ) - ‖b‖ := by linarith
  have hpos : 0 < (k + 1 : ℝ) * (k - ‖b‖) := by
    have : 0 < (k : ℝ) - ‖b‖ := by linarith
    positivity
  have hmain : N1 * R * ((k + 1) * (k - ‖b‖)) ≤ 1 / 2 * N0 * ((k + 1) * (k - ‖b‖)) := by
    have e1 : N1 * R * ((k + 1) * (k - ‖b‖)) ≤ N1 * R * ((k + 1) * ‖b + k‖) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hbk (by positivity)
    have e2 : N1 * R * ((k + 1) * ‖b + k‖) = R * (‖a + k‖ * N0) := by rw [← hrec]; ring
    have e3 : R * (‖a + k‖ * N0) ≤ R * ((‖a‖ + k) * N0) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hak hN0) hR
    have e4 : 2 * R * (‖a‖ + k) ≤ (k + 1) * (k - ‖b‖) := by
      have := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      nlinarith
    have e5 := mul_le_mul_of_nonneg_right e4 hN0
    nlinarith
  have := le_of_mul_le_mul_right hmain hpos
  calc N1 * (R ^ k * R) = (N1 * R) * R ^ k := by ring
    _ ≤ (1 / 2 * N0) * R ^ k := mul_le_mul_of_nonneg_right this (by positivity)
    _ = 1 / 2 * (N0 * R ^ k) := by ring

theorem pseries_zero' (c : ℕ → ℂ) : pseries c 0 = c 0 := by
  simp only [pseries]
  rw [tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]
  simp

theorem hasSum_mul_pseries_pshift {c : ℕ → ℂ} (hc : IsEntireCoeff c) (w : ℂ) :
    HasSum (fun k : ℕ => (k : ℂ) * c k * w ^ k) (w * pseries (pshift c) w) := by
  have hs := (hc.shift.summable w).hasSum.mul_left w
  have := (hasSum_nat_add_iff (f := fun k : ℕ => (k : ℂ) * c k * w ^ k) 1).1 (by
    refine hs.congr_fun fun k => ?_
    simp only [pshift]; push_cast; ring)
  simpa [pseries] using this

/-- Kummer's equation 13.2.1 for the series: `wM″ + (b − w)M′ − aM = 0`. -/
theorem kummer_pseries_ode (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b ≠ -n) (w : ℂ) :
    w * pseries (pshift (pshift (kmC a b))) w + (b - w) * pseries (pshift (kmC a b)) w -
      a * pseries (kmC a b) w = 0 := by
  have hc := kmC_entire a hb
  have h2 := hasSum_mul_pseries_pshift hc.shift w
  have h1 := hasSum_mul_pseries_pshift hc w
  have hP1 : HasSum (fun k => pshift (kmC a b) k * w ^ k) (pseries (pshift (kmC a b)) w) :=
    (hc.shift.summable w).hasSum
  have hP0 : HasSum (fun k => kmC a b k * w ^ k) (pseries (kmC a b) w) := (hc.summable w).hasSum
  have hall := ((h2.add (hP1.mul_left b)).sub h1).sub (hP0.mul_left a)
  have h0 : (fun k : ℕ => (k : ℂ) * pshift (kmC a b) k * w ^ k + b * (pshift (kmC a b) k * w ^ k) -
      (k : ℂ) * kmC a b k * w ^ k - a * (kmC a b k * w ^ k)) = fun _ => 0 := by
    funext k
    have := kmC_rec a hb k
    simp only [pshift]
    linear_combination (w ^ k) * this
  rw [h0] at hall
  have := hasSum_zero.unique hall
  linear_combination -this

/-! ### Kummer's second transformation and 10.16.5 -/

/-- `e^{−iz} M(a, 2a, 2iz)` and its first two derivatives (with `P_j = M^{(j)}`). -/
noncomputable def kumPhi (a b : ℂ) (z : ℂ) : ℂ := cexp (-I * z) * pseries (kmC a b) (2 * I * z)

noncomputable def kumPhi1 (a b : ℂ) (z : ℂ) : ℂ :=
  cexp (-I * z) * (-I * pseries (kmC a b) (2 * I * z) + 2 * I * pseries (pshift (kmC a b)) (2 * I * z))

noncomputable def kumPhi2 (a b : ℂ) (z : ℂ) : ℂ :=
  cexp (-I * z) * (-pseries (kmC a b) (2 * I * z) + 4 * pseries (pshift (kmC a b)) (2 * I * z) -
    4 * pseries (pshift (pshift (kmC a b))) (2 * I * z))

theorem hasDerivAt_pseries_two_I {c : ℕ → ℂ} (hc : IsEntireCoeff c) (z : ℂ) :
    HasDerivAt (fun z => pseries c (2 * I * z)) (pseries (pshift c) (2 * I * z) * (2 * I)) z := by
  exact ((hc.hasDerivAt (2 * I * z)).comp z ((hasDerivAt_id z).const_mul (2 * I))).congr_deriv
    (by simp)

theorem hasDerivAt_exp_neg_I (z : ℂ) :
    HasDerivAt (fun z => cexp (-I * z)) (cexp (-I * z) * -I) z := by
  have := ((hasDerivAt_id z).const_mul (-I)).cexp
  simpa using this

theorem hasDerivAt_kumPhi (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b ≠ -n) (z : ℂ) :
    HasDerivAt (kumPhi a b) (kumPhi1 a b z) z := by
  have hc := kmC_entire a hb
  refine ((hasDerivAt_exp_neg_I z).mul (hasDerivAt_pseries_two_I hc z)).congr_deriv ?_
  unfold kumPhi1; ring

theorem hasDerivAt_kumPhi1 (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b ≠ -n) (z : ℂ) :
    HasDerivAt (kumPhi1 a b) (kumPhi2 a b z) z := by
  have hc := kmC_entire a hb
  refine ((hasDerivAt_exp_neg_I z).mul
    (((hasDerivAt_pseries_two_I hc z).const_mul (-I)).add
      ((hasDerivAt_pseries_two_I hc.shift z).const_mul (2 * I)))).congr_deriv ?_
  unfold kumPhi2
  simp only [Pi.add_apply]
  linear_combination (cexp (-I * z) * (pseries (kmC a b) (2 * I * z) -
    4 * pseries (pshift (kmC a b)) (2 * I * z) +
    4 * pseries (pshift (pshift (kmC a b))) (2 * I * z))) * I_sq

theorem kumPhi_ode (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b ≠ -n) (hab : b = 2 * a) (z : ℂ) :
    z * kumPhi2 a b z + b * kumPhi1 a b z + z * kumPhi a b z = 0 := by
  have hK := kummer_pseries_ode a hb (2 * I * z)
  unfold kumPhi kumPhi1 kumPhi2
  subst hab
  set e := cexp (-I * z)
  set P0 := pseries (kmC a (2 * a)) (2 * I * z)
  set P1 := pseries (pshift (kmC a (2 * a))) (2 * I * z)
  set P2 := pseries (pshift (pshift (kmC a (2 * a)))) (2 * I * z)
  linear_combination (2 * I * e) * hK + (4 * e * z * (P1 - P2)) * I_sq

theorem besselE_ode (ν z : ℂ) :
    z * qser2 (besselC ν) z + (2 * ν + 1) * qser1 (besselC ν) z + z * qser (besselC ν) z = 0 := by
  have h := besselG_ode ν (1 / 4 * z ^ 2)
  unfold qser qser1 qser2
  linear_combination z * h

theorem two_mul_add_one_ne {ν : ℂ} (hν : ∀ n : ℕ, 2 * ν + 1 ≠ -n) (m : ℕ) : ν + 1 ≠ -m := by
  intro h
  exact hν (2 * m + 1) (by push_cast; linear_combination 2 * h)

/-- Kummer's second transformation in Bessel form:
`Γ(ν+1) E_ν(z) = e^{−iz} M(ν+½, 2ν+1, 2iz)`, `2ν ≠ −1, −2, …`. -/
theorem gamma_mul_besselE_eq {ν : ℂ} (hν : ∀ n : ℕ, 2 * ν + 1 ≠ -n) (z : ℂ) :
    Gamma (ν + 1) * besselE ν z = cexp (-I * z) * kummerM (ν + 1 / 2) (2 * ν + 1) (2 * I * z) := by
  have hc := besselC_entire ν
  have hG : Gamma (ν + 1) ≠ 0 := Complex.Gamma_ne_zero (two_mul_add_one_ne hν)
  have h := eq_zero_of_ode (h := fun z => Gamma (ν + 1) * qser (besselC ν) z - kumPhi (ν + 1 / 2) (2 * ν + 1) z)
    (h1 := fun z => Gamma (ν + 1) * qser1 (besselC ν) z - kumPhi1 (ν + 1 / 2) (2 * ν + 1) z)
    (h2 := fun z => Gamma (ν + 1) * qser2 (besselC ν) z - kumPhi2 (ν + 1 / 2) (2 * ν + 1) z)
    (p := 2 * ν + 1) (fun n h => hν n (by linear_combination h))
    (fun z => ((hc.hasDerivAt_qser z).const_mul _).sub (hasDerivAt_kumPhi _ hν z))
    (fun z => ((hc.hasDerivAt_qser1 z).const_mul _).sub (hasDerivAt_kumPhi1 _ hν z))
    (fun z => by
      have h1 := besselE_ode ν z
      have h2 := kumPhi_ode (ν + 1 / 2) hν (by ring) z
      linear_combination Gamma (ν + 1) * h1 - h2)
    (by
      simp only [kumPhi, qser_zero', mul_zero, Complex.exp_zero, one_mul, pseries_zero', kmC,
        besselC]
      simp
      field_simp
      ring)
    z
  rw [besselE_eq_qser, kummerM_eq_pseries]
  exact sub_eq_zero.1 h

theorem besselE_neg (ν z : ℂ) : besselE ν (-z) = besselE ν z := by simp [besselE]

/-- **DLMF 10.16.5** (`2ν ≠ −1, −2, …`):
`J_ν(z) = (½z)^ν e^{∓iz}/Γ(ν+1) · M(ν+½, 2ν+1, ±2iz)`. -/
theorem dlmf_10_16_5 {ν : ℂ} (hν : ∀ n : ℕ, 2 * ν + 1 ≠ -n) (z : ℂ) :
    besselJ ν z = (1 / 2 * z) ^ ν * cexp (-I * z) / Gamma (ν + 1) *
        kummerM (ν + 1 / 2) (2 * ν + 1) (2 * I * z) ∧
      besselJ ν z = (1 / 2 * z) ^ ν * cexp (I * z) / Gamma (ν + 1) *
        kummerM (ν + 1 / 2) (2 * ν + 1) (-2 * I * z) := by
  have hG : Gamma (ν + 1) ≠ 0 := Complex.Gamma_ne_zero (two_mul_add_one_ne hν)
  have h1 := gamma_mul_besselE_eq hν z
  have h2 := gamma_mul_besselE_eq hν (-z)
  rw [besselE_neg, show -I * -z = I * z by ring, show 2 * I * -z = -2 * I * z by ring] at h2
  rw [besselJ_eq_mul_besselE]
  constructor
  · rw [show besselE ν z = cexp (-I * z) * kummerM (ν + 1 / 2) (2 * ν + 1) (2 * I * z) /
      Gamma (ν + 1) by rw [eq_div_iff hG, mul_comm]; exact h1]
    ring
  · rw [show besselE ν z = cexp (I * z) * kummerM (ν + 1 / 2) (2 * ν + 1) (-2 * I * z) /
      Gamma (ν + 1) by rw [eq_div_iff hG, mul_comm]; exact h2]
    ring


/-! ### 10.16.7 -/

theorem arg_two_mul (z : ℂ) : arg (2 * z) = arg z := by
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, arg_ofReal_mul two_pos _]

theorem two_cpow_two_mul (ν : ℂ) : (2 : ℂ) ^ (2 * ν) = 2 ^ ν * 2 ^ ν := by
  rw [two_mul, cpow_add _ _ two_ne_zero]

theorem two_mul_cpow (z ν : ℂ) : (2 * z) ^ ν = 2 ^ ν * z ^ ν :=
  mul_cpow (by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, arg_ofReal_of_nonneg (by norm_num), zero_add]
    exact ⟨neg_pi_lt_arg z, arg_le_pi z⟩) ν

theorem half_mul_cpow (z ν : ℂ) : (1 / 2 * z) ^ ν = (2 ^ ν)⁻¹ * z ^ ν := by
  rw [mul_cpow (by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, arg_ofReal_of_nonneg (by norm_num),
      zero_add]
    exact ⟨neg_pi_lt_arg z, arg_le_pi z⟩), one_div, inv_cpow _ _ (by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, arg_ofReal_of_nonneg (by norm_num)]
      exact Real.pi_pos.ne)]

/-- The common algebra of 10.16.7: if `(ε·2z)^s = c^s (2z)^s` with `e^{∓(2ν+1)πi/4} c^{½+ν} = 1`. -/
theorem whittaker_core {ν z c E : ℂ} (hz : z ≠ 0) (hcpow : (c * (2 * z)) ^ (1 / 2 + ν) =
      c ^ (1 / 2 + ν) * (2 * z) ^ (1 / 2 + ν)) (hE : E * c ^ (1 / 2 + ν) = 1) :
    E / (2 ^ (2 * ν) * Gamma (ν + 1)) * (2 * z) ^ (-1 / 2 : ℂ) * (c * (2 * z)) ^ (1 / 2 + ν) =
      (1 / 2 * z) ^ ν / Gamma (ν + 1) := by
  have h2z : (2 : ℂ) * z ≠ 0 := mul_ne_zero two_ne_zero hz
  have hX : (2 : ℂ) ^ ν ≠ 0 := by
    rw [cpow_def_of_ne_zero two_ne_zero]; exact Complex.exp_ne_zero _
  rw [hcpow, two_cpow_two_mul, half_mul_cpow]
  have hadd : (2 * z) ^ (-1 / 2 : ℂ) * (2 * z) ^ (1 / 2 + ν) = 2 ^ ν * z ^ ν := by
    rw [← cpow_add _ _ h2z, show (-1 / 2 : ℂ) + (1 / 2 + ν) = ν by ring, two_mul_cpow]
  calc E / (2 ^ ν * 2 ^ ν * Gamma (ν + 1)) * (2 * z) ^ (-1 / 2 : ℂ) *
        (c ^ (1 / 2 + ν) * (2 * z) ^ (1 / 2 + ν))
      = (E * c ^ (1 / 2 + ν)) * ((2 * z) ^ (-1 / 2 : ℂ) * (2 * z) ^ (1 / 2 + ν)) /
          (2 ^ ν * 2 ^ ν * Gamma (ν + 1)) := by ring
    _ = (2 ^ ν)⁻¹ * z ^ ν / Gamma (ν + 1) := by
      rw [hE, hadd, one_mul]; field_simp


/-- **DLMF 10.16.7** (`2ν ≠ −1, −2, …`, `z ≠ 0`):
`J_ν(z) = e^{∓(2ν+1)πi/4}/(2^{2ν}Γ(ν+1)) (2z)^{−1/2} M_{0,ν}(±2iz)`, with principal powers; the upper
sign holds for `ph z ≤ ½π`, the lower for `ph z > −½π` (where `ph(±2iz) = ph z ± ½π`). -/
theorem dlmf_10_16_7 {ν : ℂ} (hν : ∀ n : ℕ, 2 * ν + 1 ≠ -n) {z : ℂ} (hz : z ≠ 0) :
    (arg z ≤ π / 2 → besselJ ν z = cexp (-(2 * ν + 1) * π * I / 4) / (2 ^ (2 * ν) * Gamma (ν + 1)) *
      (2 * z) ^ (-1 / 2 : ℂ) * whittakerM 0 ν (2 * I * z)) ∧
    (-(π / 2) < arg z → besselJ ν z = cexp ((2 * ν + 1) * π * I / 4) / (2 ^ (2 * ν) * Gamma (ν + 1)) *
      (2 * z) ^ (-1 / 2 : ℂ) * whittakerM 0 ν (-2 * I * z)) := by
  have hπ := Real.pi_pos
  constructor
  · intro harg
    have hcpow : (I * (2 * z)) ^ (1 / 2 + ν) = I ^ (1 / 2 + ν) * (2 * z) ^ (1 / 2 + ν) :=
      mul_cpow (by
        rw [arg_I, arg_two_mul]
        exact ⟨by linarith [neg_pi_lt_arg z], by linarith⟩) _
    have hE : cexp (-(2 * ν + 1) * π * I / 4) * I ^ (1 / 2 + ν) = 1 := by
      rw [cpow_def_of_ne_zero I_ne_zero, log_I, ← Complex.exp_add]
      rw [show -(2 * ν + 1) * π * I / 4 + π / 2 * I * (1 / 2 + ν) = 0 by ring, Complex.exp_zero]
    have hc := whittaker_core hz hcpow hE
    rw [(dlmf_10_16_5 hν z).1, whittakerM, show (1 / 2 + ν - 0 : ℂ) = ν + 1 / 2 by ring,
      show (1 + 2 * ν : ℂ) = 2 * ν + 1 by ring, show -(2 * I * z) / 2 = -I * z by ring,
      show (2 * I * z) ^ (1 / 2 + ν) = (I * (2 * z)) ^ (1 / 2 + ν) by ring_nf]
    linear_combination (-(cexp (-I * z) * kummerM (ν + 1 / 2) (2 * ν + 1) (2 * I * z))) * hc
  · intro harg
    have hcpow : (-I * (2 * z)) ^ (1 / 2 + ν) = (-I) ^ (1 / 2 + ν) * (2 * z) ^ (1 / 2 + ν) :=
      mul_cpow (by
        rw [arg_neg_I, arg_two_mul]
        exact ⟨by linarith, by linarith [arg_le_pi z]⟩) _
    have hE : cexp ((2 * ν + 1) * π * I / 4) * (-I) ^ (1 / 2 + ν) = 1 := by
      rw [cpow_def_of_ne_zero (neg_ne_zero.2 I_ne_zero), log_neg_I, ← Complex.exp_add]
      rw [show (2 * ν + 1) * π * I / 4 + -(π / 2) * I * (1 / 2 + ν) = 0 by ring, Complex.exp_zero]
    have hc := whittaker_core hz hcpow hE
    rw [(dlmf_10_16_5 hν z).2, whittakerM, show (1 / 2 + ν - 0 : ℂ) = ν + 1 / 2 by ring,
      show (1 + 2 * ν : ℂ) = 2 * ν + 1 by ring, show -(-2 * I * z) / 2 = I * z by ring,
      show (-2 * I * z) ^ (1 / 2 + ν) = (-I * (2 * z)) ^ (1 / 2 + ν) by ring_nf]
    linear_combination (-(cexp (I * z) * kummerM (ν + 1 / 2) (2 * ν + 1) (-2 * I * z))) * hc


/-! ### 10.16.10 -/

/-- **DLMF 15.2.2**: Olver's hypergeometric function `𝐅(a, b; c; z) = ∑ (a)ₛ(b)ₛ zˢ/(Γ(c+s) s!)`
(`|z| < 1`). -/
noncomputable def olverF (a b c z : ℂ) : ℂ :=
  ∑' s : ℕ, (ascPochhammer ℂ s).eval a * (ascPochhammer ℂ s).eval b / (Gamma (c + s) * s !) * z ^ s

/-- `(λ)ₛ/λˢ = ∏_{j<s} (1 + j/λ)`. -/
noncomputable def pochRatio (s : ℕ) (l : ℂ) : ℂ := ∏ j ∈ Finset.range s, (1 + j / l)

theorem pochRatio_eq {l : ℂ} (hl : l ≠ 0) (s : ℕ) :
    (ascPochhammer ℂ s).eval l = pochRatio s l * l ^ s := by
  induction s with
  | zero => simp [pochRatio]
  | succ s ih =>
    rw [ascPochhammer_succ_eval, ih, pochRatio, pochRatio, Finset.prod_range_succ]
    field_simp
    ring

theorem tendsto_pochRatio (s : ℕ) : Tendsto (pochRatio s) (Bornology.cobounded ℂ) (𝓝 1) := by
  have h : ∀ j ∈ Finset.range s, Tendsto (fun l : ℂ => 1 + (j : ℂ) / l)
      (Bornology.cobounded ℂ) (𝓝 1) := fun j _ => by
    have := (tendsto_inv₀_cobounded (α := ℂ)).const_mul (j : ℂ)
    simpa [div_eq_mul_inv] using this.const_add 1
  have := tendsto_finsetProd (Finset.range s) h
  simp only [Finset.prod_const_one] at this
  exact this

theorem norm_pochRatio_le {L : ℝ} (hL : 0 < L) {l : ℂ} (hl : L ≤ ‖l‖) (s : ℕ) :
    ‖pochRatio s l‖ ≤ ∏ j ∈ Finset.range s, (1 + j / L) := by
  rw [pochRatio, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  calc ‖1 + (j : ℂ) / l‖ ≤ 1 + j / ‖l‖ := by
        refine (norm_add_le _ _).trans ?_; simp
    _ ≤ 1 + j / L := by gcongr

/-- The dominating series `∑ (∏_{j<s}(1 + j/L))² |c_s(ν)| Wˢ`, `L = 32W + 1`. -/
theorem summable_olver_bound (ν : ℂ) (W : ℝ) (hW : 0 ≤ W) :
    Summable fun s : ℕ => (∏ j ∈ Finset.range s, (1 + j / (32 * W + 1))) ^ 2 *
      ‖besselC ν s‖ * W ^ s := by
  set L := 32 * W + 1 with hLdef
  have hL : 1 ≤ L := by linarith
  have hL2 : 32 * W ≤ L ^ 2 := by nlinarith
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  rw [eventually_atTop]
  refine ⟨⌈L + 2 * ‖ν‖⌉₊ + 1, fun s hs => ?_⟩
  have hs' : L + 2 * ‖ν‖ + 1 ≤ s := by
    have := (Nat.ceil_le).1 (Nat.le_of_succ_le hs)
    have h2 : (⌈L + 2 * ‖ν‖⌉₊ : ℝ) + 1 ≤ s := by exact_mod_cast hs
    linarith [Nat.le_ceil (L + 2 * ‖ν‖)]
  set q := ∏ j ∈ Finset.range s, (1 + j / L)
  have hq : 0 ≤ q := Finset.prod_nonneg fun j _ => by positivity
  have hrec := congrArg norm (besselC_rec ν s)
  set C1 := ‖besselC ν (s + 1)‖
  set C0 := ‖besselC ν s‖
  have hC1 : 0 ≤ C1 := norm_nonneg _
  have hC0 : 0 ≤ C0 := norm_nonneg _
  have hn : ‖ν + ((s + 1 : ℕ) : ℂ)‖ ≥ s + 1 - ‖ν‖ := by
    have := norm_sub_norm_le (((s + 1 : ℕ) : ℂ)) (-ν)
    simp only [sub_neg_eq_add, norm_neg, Complex.norm_natCast] at this
    push_cast at this ⊢; rw [add_comm]; linarith
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_natCast] at hrec
  -- `(s+1)|ν+s+1| C1 = C0`
  rw [Finset.prod_range_succ]
  simp only [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg hC1, abs_of_nonneg hC0,
    abs_of_nonneg hW, abs_of_nonneg hq]
  have hfac : 0 ≤ 1 + (s : ℝ) / L := by positivity
  rw [abs_of_nonneg (Finset.prod_nonneg fun j _ => by positivity), abs_of_nonneg hfac]
  have key : 2 * (L + s) ^ 2 * W ≤ L ^ 2 * ((s + 1) * (s + 1 - ‖ν‖)) := by
    have hLs : L ≤ s := by linarith [norm_nonneg ν]
    have h1 : (L + s) ^ 2 ≤ 4 * s ^ 2 := by nlinarith
    have h2 : (s : ℝ) / 2 ≤ s + 1 - ‖ν‖ := by linarith
    have h3 : (s : ℝ) * (s / 2) ≤ (s + 1) * (s + 1 - ‖ν‖) := by
      have := mul_le_mul (by linarith : (s : ℝ) ≤ s + 1) h2 (by positivity) (by positivity)
      linarith
    nlinarith
  have hfac2 : (1 + (s : ℝ) / L) ^ 2 * L ^ 2 = (L + s) ^ 2 := by field_simp
  have hC : C1 * ((s + 1) * (s + 1 - ‖ν‖)) ≤ C0 := by
    have h1 : C1 * ((s + 1) * (s + 1 - ‖ν‖)) ≤ C1 * ((s + 1) * ‖ν + ((s + 1 : ℕ) : ℂ)‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (by positivity)) hC1
    have e : C1 * ((s + 1) * ‖ν + ((s + 1 : ℕ) : ℂ)‖) = C0 := by
      show _ = ‖besselC ν s‖
      rw [← hrec]; push_cast; ring
    linarith
  have : (1 + (s : ℝ) / L) ^ 2 * W * C1 ≤ 1 / 2 * C0 := by
    have hL0 : 0 < L ^ 2 := by positivity
    have e : (1 + (s : ℝ) / L) ^ 2 * W * C1 * (2 * L ^ 2) =
        2 * (L + s) ^ 2 * W * C1 := by rw [← hfac2]; ring
    have e2 : 2 * (L + s) ^ 2 * W * C1 ≤ L ^ 2 * C0 := by
      calc 2 * (L + s) ^ 2 * W * C1 ≤ L ^ 2 * ((s + 1) * (s + 1 - ‖ν‖)) * C1 :=
            mul_le_mul_of_nonneg_right key hC1
        _ = L ^ 2 * (C1 * ((s + 1) * (s + 1 - ‖ν‖))) := by ring
        _ ≤ L ^ 2 * C0 := mul_le_mul_of_nonneg_left hC hL0.le
    nlinarith
  calc (q * (1 + s / L)) ^ 2 * C1 * W ^ (s + 1)
      = ((1 + (s : ℝ) / L) ^ 2 * W * C1) * (q ^ 2 * W ^ s) := by ring
    _ ≤ (1 / 2 * C0) * (q ^ 2 * W ^ s) := mul_le_mul_of_nonneg_right this (by positivity)
    _ = 1 / 2 * (q ^ 2 * C0 * W ^ s) := by ring

/-- **DLMF 10.16.10**: `J_ν(z) = (½z)^ν lim_{λ,μ→∞} 𝐅(λ, μ; ν+1; −z²/(4λμ))` (all `ν`, `z`). -/
theorem dlmf_10_16_10 (ν z : ℂ) :
    Tendsto (fun p : ℂ × ℂ => (1 / 2 * z) ^ ν * olverF p.1 p.2 (ν + 1) (-z ^ 2 / (4 * p.1 * p.2)))
      (Bornology.cobounded ℂ ×ˢ Bornology.cobounded ℂ) (𝓝 (besselJ ν z)) := by
  rw [besselJ_eq_mul_besselE]
  refine Tendsto.const_mul _ ?_
  set W := ‖z‖ ^ 2 / 4
  have hW : 0 ≤ W := by positivity
  set L := 32 * W + 1
  have hL : 0 < L := by positivity
  have hterm : ∀ p : ℂ × ℂ, p.1 ≠ 0 → p.2 ≠ 0 → ∀ s : ℕ,
      (ascPochhammer ℂ s).eval p.1 * (ascPochhammer ℂ s).eval p.2 / (Gamma (ν + 1 + s) * s !) *
        (-z ^ 2 / (4 * p.1 * p.2)) ^ s =
      pochRatio s p.1 * pochRatio s p.2 * (besselC ν s * (1 / 4 * z ^ 2) ^ s) := by
    intro p h1 h2 s
    rw [pochRatio_eq h1, pochRatio_eq h2, besselC, show ν + 1 + s = ν + s + 1 by ring,
      div_pow, show -z ^ 2 = (-1) * (z ^ 2) by ring, mul_pow, mul_pow, mul_pow]
    field_simp
    rw [div_pow]
    field_simp
  have hev : ∀ᶠ p : ℂ × ℂ in Bornology.cobounded ℂ ×ˢ Bornology.cobounded ℂ,
      L ≤ ‖p.1‖ ∧ L ≤ ‖p.2‖ := by
    have h := (tendsto_norm_cobounded_atTop (E := ℂ)).eventually_ge_atTop L
    exact (h.prod_inl _).and (h.prod_inr _)
  refine tendsto_tsum_of_dominated_convergence (summable_olver_bound ν W hW) (fun s => ?_) ?_
  · have hlim : Tendsto (fun p : ℂ × ℂ => pochRatio s p.1 * pochRatio s p.2 *
        (besselC ν s * (1 / 4 * z ^ 2) ^ s)) (Bornology.cobounded ℂ ×ˢ Bornology.cobounded ℂ)
        (𝓝 (1 * 1 * (besselC ν s * (1 / 4 * z ^ 2) ^ s))) :=
      (((tendsto_pochRatio s).comp tendsto_fst).mul ((tendsto_pochRatio s).comp tendsto_snd)).mul
        tendsto_const_nhds
    rw [one_mul, one_mul] at hlim
    refine hlim.congr' (hev.mono fun p hp => ?_)
    have h1 : p.1 ≠ 0 := fun h => by rw [h, norm_zero] at hp; linarith [hp.1]
    have h2 : p.2 ≠ 0 := fun h => by rw [h, norm_zero] at hp; linarith [hp.2]
    exact (hterm p h1 h2 s).symm
  · refine hev.mono fun p hp s => ?_
    have h1 : p.1 ≠ 0 := fun h => by rw [h, norm_zero] at hp; linarith [hp.1]
    have h2 : p.2 ≠ 0 := fun h => by rw [h, norm_zero] at hp; linarith [hp.2]
    rw [hterm p h1 h2 s, norm_mul, norm_mul, norm_mul, norm_pow]
    have n1 := norm_pochRatio_le hL hp.1 s
    have n2 := norm_pochRatio_le hL hp.2 s
    have hz4 : ‖(1 / 4 : ℂ) * z ^ 2‖ = W := by simp [W, norm_pow]; ring
    rw [hz4, sq]
    have := mul_le_mul n1 n2 (norm_nonneg _) (Finset.prod_nonneg fun j _ => by positivity)
    have hb : 0 ≤ ‖besselC ν s‖ * W ^ s := by positivity
    nlinarith [mul_le_mul_of_nonneg_right this hb]

end Azurite.DLMF
