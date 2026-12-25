/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section16
public import Azurite.Texts.DLMF.Chapter10.Section27

@[expose] public section

/-!
# DLMF §10.39: Relations to other functions

As §10.16, from `I_ν(z) = (½z)^ν E_ν(iz)` (`besselI_eq_mul_besselE`), which holds for all `z`, so that no restriction on
`ph z` comes from replacing `z` by `iz`.

* 10.39.1, 10.39.2 for `z ∉ (−∞, 0]` (principal powers), as 10.16.1.
* 10.39.5 and 10.39.7 for `2ν ≠ −1, −2, …`, where `M(ν + ½, 2ν + 1, ·)` is defined.

Deferred: 10.39.3, 10.39.4 (parabolic cylinder `U(a, z)`, §12.2), 10.39.6 (Kummer's `U`, 13.2.6), 10.39.8 (Whittaker's
`W_{0,ν}`, 13.14.3). The Airy relations point to §9.6.
-/

open Complex Filter Topology
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Elementary functions -/

/-- **DLMF 10.39.1**: `I_{1/2}(z) = (2/(πz))^{1/2} sinh z`, `I_{−1/2}(z) = (2/(πz))^{1/2} cosh z`, `z ∉ (−∞, 0]`. -/
theorem dlmf_10_39_1 {z : ℂ} (hz : z ∈ slitPlane) :
    besselI (1 / 2) z = (2 / (π * z)) ^ (1 / 2 : ℂ) * Complex.sinh z ∧
    besselI (-1 / 2) z = (2 / (π * z)) ^ (1 / 2 : ℂ) * Complex.cosh z := by
  have hz0 := slitPlane_ne_zero hz
  have hI := I_ne_zero
  have hs : z ^ (1 / 2 : ℂ) ≠ 0 := (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hz0
  have hss : z ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ) = z := by rw [← cpow_add _ _ hz0]; norm_num
  have hsp : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  constructor
  · have k := congrArg (fun x : ℝ => (x : ℂ)) sqrt_consts.1
    push_cast at k
    rw [besselI_eq_mul_besselE, besselE_half_eq (mul_ne_zero hI hz0), half_mul_cpow_half, two_div_pi_cpow_half hz,
      show 2 / ((√π : ℝ) : ℂ) * Complex.sin (I * z) / (I * z) = 2 / ((√π : ℝ) : ℂ) * Complex.sinh z / z by
        rw [mul_comm I z, Complex.sin_mul_I]; field_simp]
    field_simp
    linear_combination ((z ^ (1 / 2 : ℂ)) ^ 2 * Complex.sinh z) * k +
      (((√(2 / π) : ℝ) : ℂ) * ((√π : ℝ) : ℂ) * Complex.sinh z) * hss
  · have hh : ((√(1 / 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
    have k := congrArg (fun x : ℝ => (x : ℂ)) sqrt_consts.2
    push_cast at k
    rw [besselI_eq_mul_besselE, besselE_neg_half_eq, show (-1 / 2 : ℂ) = -(1 / 2) by ring, cpow_neg,
      half_mul_cpow_half, two_div_pi_cpow_half hz, mul_comm I z, Complex.cos_mul_I]
    field_simp
    linear_combination (-Complex.cosh z) * k

theorem pi_div_two_mul_cpow_half {z : ℂ} (hz : z ∈ slitPlane) :
    (π / (2 * z)) ^ (1 / 2 : ℂ) = π / 2 * (2 / (π * z)) ^ (1 / 2 : ℂ) := by
  have hπ := Real.pi_pos
  have h : √(π / 2) = π / 2 * √(2 / π) := by
    rw [show π / 2 = (π / 2) ^ 2 * (2 / π) by field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    congr 2; field_simp
  rw [two_div_pi_cpow_half hz, show (π : ℂ) / (2 * z) = ((π / 2 : ℝ) : ℂ) * z⁻¹ by push_cast; field_simp, mul_cpow (by
    rw [arg_ofReal_of_nonneg (by positivity), zero_add]
    exact ⟨neg_pi_lt_arg _, arg_le_pi _⟩),
    inv_cpow _ _ (slitPlane_arg_ne_pi hz), show ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, h]
  push_cast; ring

/-- **DLMF 10.39.2**: `K_{1/2}(z) = K_{−1/2}(z) = (π/(2z))^{1/2} e^{−z}`, `z ∉ (−∞, 0]`. -/
theorem dlmf_10_39_2 {z : ℂ} (hz : z ∈ slitPlane) :
    besselK (1 / 2) z = besselK (-1 / 2) z ∧ besselK (-1 / 2) z = (π / (2 * z)) ^ (1 / 2 : ℂ) * cexp (-z) := by
  have hz0 := slitPlane_ne_zero hz
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : besselK (1 / 2) z = besselK (-1 / 2) z := by
    rw [show (-1 / 2 : ℂ) = -(1 / 2) by ring, dlmf_10_27_3 _ hz0]
  refine ⟨h1, ?_⟩
  obtain ⟨a, b⟩ := dlmf_10_39_1 hz
  have h := dlmf_10_27_2 (1 / 2) hz0
  rw [show -(1 / 2 : ℂ) = -1 / 2 by ring, a, b, show (1 / 2 : ℂ) * π = π / 2 by ring, Complex.sin_pi_div_two, h1] at h
  rw [pi_div_two_mul_cpow_half hz, ← Complex.cosh_sub_sinh]
  field_simp at h ⊢
  linear_combination -h

/-! ### Confluent hypergeometric functions -/

/-- **DLMF 10.39.5**: `I_ν(z) = (½z)^ν e^{±z}/Γ(ν+1) M(ν+½, 2ν+1, ∓2z)` (upper signs, then lower), `2ν ≠ −1, −2, …`. -/
theorem dlmf_10_39_5 {ν : ℂ} (hν : ∀ n : ℕ, 2 * ν + 1 ≠ -n) (z : ℂ) :
    besselI ν z = (1 / 2 * z) ^ ν * cexp z / Gamma (ν + 1) * kummerM (ν + 1 / 2) (2 * ν + 1) (-2 * z) ∧
    besselI ν z = (1 / 2 * z) ^ ν * cexp (-z) / Gamma (ν + 1) * kummerM (ν + 1 / 2) (2 * ν + 1) (2 * z) := by
  have hG : Gamma (ν + 1) ≠ 0 := Complex.Gamma_ne_zero (two_mul_add_one_ne hν)
  have h1 := gamma_mul_besselE_eq hν (I * z)
  have h2 := gamma_mul_besselE_eq hν (-(I * z))
  rw [show -I * (I * z) = z by linear_combination (-z) * I_sq,
    show 2 * I * (I * z) = -2 * z by linear_combination (2 * z) * I_sq] at h1
  rw [besselE_neg, show -I * -(I * z) = -z by linear_combination z * I_sq,
    show 2 * I * -(I * z) = 2 * z by linear_combination (-2 * z) * I_sq] at h2
  rw [besselI_eq_mul_besselE]
  constructor
  · rw [show besselE ν (I * z) = cexp z * kummerM (ν + 1 / 2) (2 * ν + 1) (-2 * z) / Gamma (ν + 1) by
      rw [eq_div_iff hG, mul_comm]; exact h1]
    ring
  · rw [show besselE ν (I * z) = cexp (-z) * kummerM (ν + 1 / 2) (2 * ν + 1) (2 * z) / Gamma (ν + 1) by
      rw [eq_div_iff hG, mul_comm]; exact h2]
    ring

/-- **DLMF 10.39.7**: `I_ν(z) = (2z)^{−1/2} M_{0,ν}(2z)/(2^{2ν}Γ(ν+1))`, `2ν ≠ −1, −2, …` (principal values, `z ≠ 0`). -/
theorem dlmf_10_39_7 {ν : ℂ} (hν : ∀ n : ℕ, 2 * ν + 1 ≠ -n) {z : ℂ} (hz : z ≠ 0) :
    besselI ν z = (2 * z) ^ (-1 / 2 : ℂ) * whittakerM 0 ν (2 * z) / (2 ^ (2 * ν) * Gamma (ν + 1)) := by
  have hc := whittaker_core (ν := ν) (c := 1) (E := 1) hz (by rw [one_mul, one_cpow, one_mul]) (by rw [one_cpow, one_mul])
  rw [one_mul] at hc
  rw [(dlmf_10_39_5 hν z).2, whittakerM, show (1 / 2 + ν - 0 : ℂ) = ν + 1 / 2 by ring,
    show (1 + 2 * ν : ℂ) = 2 * ν + 1 by ring, show -(2 * z) / 2 = -z by ring]
  linear_combination (-(cexp (-z) * kummerM (ν + 1 / 2) (2 * ν + 1) (2 * z))) * hc

/-! ### Generalized hypergeometric functions -/

/-- **DLMF 10.39.9**: `I_ν(z) = (½z)^ν/Γ(ν+1) ₀F₁(−; ν+1; ¼z²)`, `ν ≠ −1, −2, …`. -/
theorem dlmf_10_39_9 {ν : ℂ} (hν : ∀ n : ℕ, ν + 1 ≠ -n) (z : ℂ) :
    besselI ν z = (1 / 2 * z) ^ ν / Gamma (ν + 1) * hypergeomPFQ [] [ν + 1] (1 / 4 * z ^ 2) := by
  rw [besselI_eq_mul_besselE, besselE, hypergeomPFQ, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hG := Gamma_add_natCast_eq hν k
  have h1 : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [besselC, show ν + k + 1 = ν + 1 + k by ring, hG]
  simp only [List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one]
  rw [show (1 / 4 * (I * z) ^ 2) ^ k = (-1) ^ k * (1 / 4 * z ^ 2) ^ k by
    rw [← mul_pow, mul_pow I, I_sq]; congr 1; ring]
  linear_combination ((1 / 2 * z) ^ ν / (k ! * (Gamma (ν + 1) * (ascPochhammer ℂ k).eval (ν + 1))) *
    (1 / 4 * z ^ 2) ^ k) * h1

/-- `𝐅(λ, μ; ν+1; −z²/(4λμ)) → E_ν(z)`, `z ≠ 0` (10.16.10 without the power). -/
theorem tendsto_olverF_besselE (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun p : ℂ × ℂ => olverF p.1 p.2 (ν + 1) (-z ^ 2 / (4 * p.1 * p.2)))
      (Bornology.cobounded ℂ ×ˢ Bornology.cobounded ℂ) (𝓝 (besselE ν z)) := by
  have hp : (1 / 2 * z) ^ ν ≠ 0 := by
    rw [cpow_def_of_ne_zero (mul_ne_zero (by norm_num) hz)]; exact Complex.exp_ne_zero _
  have h := (dlmf_10_16_10 ν z).const_mul ((1 / 2 * z) ^ ν)⁻¹
  rw [besselJ_eq_mul_besselE, inv_mul_cancel_left₀ hp] at h
  exact h.congr fun p => inv_mul_cancel_left₀ hp _

/-- **DLMF 10.39.10**: `I_ν(z) = (½z)^ν lim 𝐅(λ, μ; ν+1; z²/(4λμ))` as `λ, μ → ∞` in `ℂ`, `z`, `ν` fixed (joint limit). -/
theorem dlmf_10_39_10 (ν z : ℂ) :
    Tendsto (fun p : ℂ × ℂ => (1 / 2 * z) ^ ν * olverF p.1 p.2 (ν + 1) (z ^ 2 / (4 * p.1 * p.2)))
      (Bornology.cobounded ℂ ×ˢ Bornology.cobounded ℂ) (𝓝 (besselI ν z)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · have h := dlmf_10_16_10 ν 0
    rw [besselJ_eq_mul_besselE] at h
    rw [besselI_eq_mul_besselE, mul_zero I]
    refine h.congr fun p => ?_
    rw [show (-(0 : ℂ) ^ 2) = 0 ^ 2 by norm_num]
  · rw [besselI_eq_mul_besselE]
    refine ((tendsto_olverF_besselE ν (mul_ne_zero I_ne_zero hz)).const_mul _).congr fun p => ?_
    rw [show -(I * z) ^ 2 = z ^ 2 by rw [mul_pow, I_sq]; ring]

end Azurite.DLMF
