/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12

@[expose] public section

/-!
# DLMF §8.12: the coefficients `c_k(η)` as holomorphic functions of `λ`

DLMF 8.12.9–8.12.10 define `c₀ = 1/μ − 1/η`, `c_k = η⁻¹ dc_{k−1}/dη + (−1)^k g_k/μ`
(`μ = λ − 1`), and note that the singularities at `η = 0` are removable. We build the `c_k`
holomorphically from the start (functions of `λ`, `d/dη = (dη/dλ)⁻¹ d/dλ`, `etaD`):

* `h₀ = η/μ = (2φ)^{1/2}` (`etaH0`), `q_k = (h_k − h_k(1))/η` — a `dslope` at `λ = 1` divided
  by `h₀`, holomorphic on `etaDom'` — and `h_{k+1} = d q_k/dη` (`etaQ`, `etaH`); the
  constants `γ_k = h_k(1)` (`etaGam`, `γ₀ = 1`);
* `c_k = ∑_{j ≤ k} ε_{k−j} q_j` (`etaC`) with `ε` the coefficients of `(∑ γ_k x^k)⁻¹`
  (`etaEps`).

`etaC_zero_eq`, `etaC_succ_eq`: off `λ = 1`, `c₀ = 1/μ − 1/η` and
`c_{k+1} = η⁻¹ dc_k/dη + ε_{k+1}/μ`. The asymptotic expansion (`Section12Uniform.lean`) shows
`γ_k = g_k`, hence `ε_k = (−1)^k g_k`, which is DLMF's recursion.
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-- `d/dη = (dη/dλ)⁻¹ d/dλ` on functions of `λ`. -/
noncomputable def etaD (f : ℂ → ℂ) (l : ℂ) : ℂ := deriv f l / deriv etaFun l

/-- `q₀ = (h₀ − 1)/η`, `q_{k+1} = (dq_k/dη − (dq_k/dη)(1))/η`, as `dslope`s at `λ = 1` divided
by `h₀ = η/(λ − 1)`. -/
noncomputable def etaQ : ℕ → ℂ → ℂ
  | 0 => fun l => dslope etaH0 1 l / etaH0 l
  | k + 1 => fun l => dslope (etaD (etaQ k)) 1 l / etaH0 l

/-- `h₀ = η/μ`, `h_{k+1} = dq_k/dη`. -/
noncomputable def etaH : ℕ → ℂ → ℂ
  | 0 => etaH0
  | k + 1 => etaD (etaQ k)

/-- `γ_k = h_k(1)`. -/
noncomputable def etaGam (k : ℕ) : ℂ := etaH k 1

/-- The coefficients of `(∑ γ_k x^k)⁻¹`. -/
noncomputable def etaEps (k : ℕ) : ℂ := PowerSeries.coeff k (PowerSeries.mk etaGam)⁻¹

/-- `c_k = ∑_{j ≤ k} ε_{k−j} q_j`. -/
noncomputable def etaC (k : ℕ) (l : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1), etaEps (k - j) * etaQ j l

theorem etaQ_eq (k : ℕ) (l : ℂ) : etaQ k l = dslope (etaH k) 1 l / etaH0 l := by
  cases k <;> rfl

theorem etaGam_zero : etaGam 0 = 1 := etaH0_one

theorem etaEps_zero : etaEps 0 = 1 := by
  rw [etaEps, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, etaGam_zero, inv_one]

/-- `∑_{i ≤ k} ε_{k−i} γ_i = 0` for `k ≥ 1`. -/
theorem sum_etaEps_mul_etaGam (k : ℕ) :
    ∑ i ∈ Finset.range (k + 2), etaEps (k + 1 - i) * etaGam i = 0 := by
  have h : (PowerSeries.mk etaGam)⁻¹ * PowerSeries.mk etaGam = 1 :=
    PowerSeries.inv_mul_cancel _ (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, etaGam_zero]
      exact one_ne_zero)
  have hc := congrArg (PowerSeries.coeff (k + 1)) h
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, ite_eq_right (by omega),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (PowerSeries.mk etaGam)⁻¹ *
        PowerSeries.coeff j (PowerSeries.mk etaGam))] at hc
  rw [← Finset.sum_range_reflect]
  rw [← hc]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [etaEps, PowerSeries.coeff_mk, show k + 1 - (k + 1 + 1 - 1 - i) = i by omega,
    show k + 1 + 1 - 1 - i = k + 1 - i by omega, mul_comm]

/-! ### Holomorphy -/

theorem etaDom'_mem_nhds_one : etaDom' ∈ 𝓝 (1 : ℂ) :=
  isOpen_etaDom'.mem_nhds one_mem_etaDom'

theorem differentiableOn_etaD {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f etaDom') :
    DifferentiableOn ℂ (etaD f) etaDom' := by
  have h1 := hf.deriv isOpen_etaDom'
  have h2 := (differentiableOn_etaFun.mono etaDom'_subset).deriv isOpen_etaDom'
  exact h1.div h2 fun l hl => hl.2

theorem differentiableOn_dslope_div {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f etaDom') :
    DifferentiableOn ℂ (fun l => dslope f 1 l / etaH0 l) etaDom' := by
  have h1 : DifferentiableOn ℂ (dslope f 1) etaDom' :=
    (Complex.differentiableOn_dslope etaDom'_mem_nhds_one).mpr hf
  exact h1.div (differentiableOn_etaH0.mono etaDom'_subset)
    fun l hl => etaH0_ne_zero hl.1

theorem differentiableOn_etaQ : ∀ k : ℕ, DifferentiableOn ℂ (etaQ k) etaDom'
  | 0 => differentiableOn_dslope_div (differentiableOn_etaH0.mono etaDom'_subset)
  | k + 1 => differentiableOn_dslope_div (differentiableOn_etaD (differentiableOn_etaQ k))

theorem differentiableOn_etaH : ∀ k : ℕ, DifferentiableOn ℂ (etaH k) etaDom'
  | 0 => differentiableOn_etaH0.mono etaDom'_subset
  | k + 1 => differentiableOn_etaD (differentiableOn_etaQ k)

theorem differentiableOn_etaC (k : ℕ) : DifferentiableOn ℂ (etaC k) etaDom' := by
  unfold etaC
  exact DifferentiableOn.fun_sum fun j _ => (differentiableOn_etaQ j).const_mul _

/-! ### Off `λ = 1` -/

/-- `q_k = (h_k − γ_k)/η` off `λ = 1`. -/
theorem etaQ_of_ne (k : ℕ) {l : ℂ} (hl : l ∈ etaDom') (h1 : l ≠ 1) :
    etaQ k l = (etaH k l - etaGam k) / etaFun l := by
  rw [etaQ_eq, dslope_of_ne _ h1, slope_def_field, etaFun_eq, etaGam]
  have h0 := etaH0_ne_zero hl.1
  have hs : l - 1 ≠ 0 := sub_ne_zero.mpr h1
  field_simp

/-- `h_{k+1} = γ_{k+1} + η q_{k+1}` off `λ = 1`. -/
theorem etaD_etaQ_of_ne (k : ℕ) {l : ℂ} (hl : l ∈ etaDom') (h1 : l ≠ 1) :
    etaD (etaQ k) l = etaGam (k + 1) + etaFun l * etaQ (k + 1) l := by
  rw [etaQ_of_ne (k + 1) hl h1, mul_div_cancel₀ _ (etaFun_ne_zero hl.1 h1)]
  simp [etaH]

theorem etaH0_eq_of_ne {l : ℂ} (h1 : l ≠ 1) : etaH0 l = etaFun l / (l - 1) := by
  rw [etaFun_eq, mul_div_cancel_left₀ _ (sub_ne_zero.mpr h1)]

/-- **DLMF 8.12.9**: `c₀ = 1/μ − 1/η` (`μ = λ − 1`). -/
theorem etaC_zero_eq {l : ℂ} (hl : l ∈ etaDom') (h1 : l ≠ 1) :
    etaC 0 l = 1 / (l - 1) - 1 / etaFun l := by
  rw [etaC, Finset.sum_range_one, Nat.sub_zero, etaEps_zero, one_mul,
    etaQ_of_ne 0 hl h1, etaGam_zero]
  simp only [etaH]
  rw [etaH0_eq_of_ne h1]
  have hη := etaFun_ne_zero hl.1 h1
  have hs : l - 1 ≠ 0 := sub_ne_zero.mpr h1
  field_simp

theorem hasDerivAt_etaC (k : ℕ) {l : ℂ} (hl : l ∈ etaDom') :
    HasDerivAt (etaC k) (∑ j ∈ Finset.range (k + 1), etaEps (k - j) * deriv (etaQ j) l) l := by
  unfold etaC
  have := HasDerivAt.fun_sum (u := Finset.range (k + 1)) (A := fun j l => etaEps (k - j) * etaQ j l)
    (A' := fun j => etaEps (k - j) * deriv (etaQ j) l) (x := l) fun j _ =>
      (((differentiableOn_etaQ j).differentiableAt (isOpen_etaDom'.mem_nhds hl)).hasDerivAt).const_mul _
  exact this

/-- **DLMF 8.12.10** (with `ε_{k+1}` for `(−1)^{k+1} g_{k+1}`): off `λ = 1`,
`c_{k+1} = η⁻¹ dc_k/dη + ε_{k+1}/μ`. -/
theorem etaC_succ_eq (k : ℕ) {l : ℂ} (hl : l ∈ etaDom') (h1 : l ≠ 1) :
    etaC (k + 1) l = etaD (etaC k) l / etaFun l + etaEps (k + 1) / (l - 1) := by
  have hη := etaFun_ne_zero hl.1 h1
  have hs : l - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hD : etaD (etaC k) l =
      ∑ j ∈ Finset.range (k + 1), etaEps (k - j) * etaD (etaQ j) l := by
    rw [etaD, (hasDerivAt_etaC k hl).deriv, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [etaD, mul_div_assoc]
  rw [hD]
  simp_rw [etaD_etaQ_of_ne _ hl h1]
  have hsum := sum_etaEps_mul_etaGam k
  rw [Finset.sum_range_succ'] at hsum
  rw [etaC, Finset.sum_range_succ', Nat.sub_zero, etaQ_of_ne 0 hl h1, etaGam_zero]
  simp only [etaH]
  rw [etaH0_eq_of_ne h1]
  simp only [Nat.add_sub_add_right] at hsum ⊢
  rw [etaGam_zero, mul_one, Nat.sub_zero] at hsum
  have hA : ∑ x ∈ Finset.range (k + 1), etaEps (k - x) * (etaGam (x + 1) + etaFun l * etaQ (x + 1) l)
      = ∑ x ∈ Finset.range (k + 1), etaEps (k - x) * etaGam (x + 1) +
        etaFun l * ∑ x ∈ Finset.range (k + 1), etaEps (k - x) * etaQ (x + 1) l := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hB : ∑ x ∈ Finset.range (k + 1), etaEps (k - x) * etaGam (x + 1) = -etaEps (k + 1) := by
    linear_combination hsum
  rw [hA, hB]
  field_simp
  ring

end Azurite.DLMF
