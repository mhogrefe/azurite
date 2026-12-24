/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Fin
public import Azurite.Texts.DLMF.Chapter10.Section22Indef
public import Azurite.Texts.DLMF.Chapter10.Section21Rho

@[expose] public section

/-!
# DLMF §10.22(ii): orthogonality on `[0, 1]`

The definite Lommel integrals `∫₀¹ tJ_ν(at)J_ν(bt)dt` (`ℜν > −1`, `a, b > 0`) follow from the
antiderivatives 10.22.4 (`a ≠ b`) and 10.22.5 (`a = b`): the boundary terms at `0` are
`O(t^{2ℜν+2})`. Evaluating them at zeros of `J_ν` gives **10.22.37**, and at zeros of
`aJ_ν(x) + bxJ′_ν(x)` gives **10.22.38**.
-/

open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped Real

namespace Azurite.DLMF

/-! ### Behaviour at the origin -/

theorem ofReal_mul_ofReal_mem_slitPlane {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (a : ℂ) * (t : ℂ) ∈ slitPlane := by
  rw [← ofReal_mul]; exact Complex.ofReal_mem_slitPlane.2 (mul_pos ha ht)

/-- `‖J_μ(at)‖ ≤ Ct^{ℜμ}` on `(0, 1]`. -/
theorem exists_norm_besselJ_mul_le (μ : ℂ) {a : ℝ} (ha : 0 < a) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ Ioc (0 : ℝ) 1, ‖besselJ μ ((a : ℂ) * t)‖ ≤ C * t ^ μ.re := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_inv_Gamma_bound μ
  refine ⟨C * (a / 2) ^ μ.re * Real.exp (a ^ 2 / 4), by positivity, fun t ht => ?_⟩
  have h := norm_besselJ_ofReal_le hC (mul_pos ha ht.1)
  rw [ofReal_mul] at h
  refine h.trans ?_
  have h1 : (a * t) ^ 2 / 4 ≤ a ^ 2 / 4 := by
    have : a * t ≤ a := by nlinarith [ht.2]
    have h0 : 0 ≤ a * t := (mul_pos ha ht.1).le
    gcongr
  rw [show a * t / 2 = a / 2 * t by ring, Real.mul_rpow (by positivity) ht.1.le]
  have ht0 := ht.1.le
  calc C * ((a / 2) ^ μ.re * t ^ μ.re) * Real.exp ((a * t) ^ 2 / 4)
      ≤ C * ((a / 2) ^ μ.re * t ^ μ.re) * Real.exp (a ^ 2 / 4) := by gcongr
    _ = _ := by ring

/-- `‖J_μ(at)J_ρ(bt)‖ ≤ Ct^{ℜμ+ℜρ}` on `(0, 1]`. -/
theorem exists_norm_besselJ_mul_mul_le (μ ρ : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖besselJ μ ((a : ℂ) * t) * besselJ ρ ((b : ℂ) * t)‖ ≤ C * t ^ (μ.re + ρ.re) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_besselJ_mul_le μ ha
  obtain ⟨D, hD0, hD⟩ := exists_norm_besselJ_mul_le ρ hb
  refine ⟨C * D, by positivity, fun t ht => ?_⟩
  have ht0 := ht.1.le
  rw [norm_mul, Real.rpow_add ht.1]
  calc _ ≤ (C * t ^ μ.re) * (D * t ^ ρ.re) :=
        mul_le_mul (hC t ht) (hD t ht) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- `t^kJ_μ(at)J_ρ(bt) → 0` as `t → 0+` when `ℜμ + ℜρ + k > 0`. -/
theorem tendsto_pow_mul_besselJ_mul (k : ℕ) {μ ρ : ℂ} (h : 0 < μ.re + ρ.re + k) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ k * (besselJ μ ((a : ℂ) * t) * besselJ ρ ((b : ℂ) * t)))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_besselJ_mul_mul_le μ ρ ha hb
  refine squeeze_zero_norm' (a := fun t : ℝ => C * t ^ (μ.re + ρ.re + k)) ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have ht0 := ht.1.le
    rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg ht0, Real.rpow_add ht.1,
      Real.rpow_natCast]
    calc _ ≤ t ^ k * (C * t ^ (μ.re + ρ.re)) := by gcongr; exact hC t ht
      _ = _ := by ring
  · have : Tendsto (fun t : ℝ => C * t ^ (μ.re + ρ.re + k)) (𝓝 0)
        (𝓝 (C * 0 ^ (μ.re + ρ.re + k))) :=
      ((continuous_id.rpow_const fun _ => Or.inr h.le).tendsto 0).const_mul C
    rw [Real.zero_rpow h.ne', mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds

theorem continuousAt_besselJ_mul (μ : ℂ) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ContinuousAt (fun t : ℝ => besselJ μ ((a : ℂ) * t)) t := by
  have h := (hasDerivAt_besselJ μ (ofReal_mul_ofReal_mem_slitPlane ha ht)).continuousAt
  exact ContinuousAt.comp (f := fun t : ℝ => (a : ℂ) * t) h (by fun_prop)

/-- `tJ_ν(at)J_ν(bt)` is integrable on `[0, 1]` for `ℜν > −1`. -/
theorem intervalIntegrable_mul_besselJ_mul {ν : ℂ} (hν : -1 < ν.re) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ) * besselJ ν ((a : ℂ) * t) * besselJ ν ((b : ℂ) * t))
      volume 0 1 := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_besselJ_mul_mul_le ν ν ha hb
  have hg : IntervalIntegrable (fun t : ℝ => C * t ^ (ν.re + ν.re + 1)) volume 0 1 :=
    (intervalIntegrable_rpow' (by linarith)).const_mul _
  refine hg.mono_fun ?_ ?_
  · rw [uIoc_of_le zero_le_one]
    exact ContinuousOn.aestronglyMeasurable (fun t ht => ((continuous_ofReal.continuousAt.mul
      (continuousAt_besselJ_mul ν ha ht.1)).mul
      (continuousAt_besselJ_mul ν hb ht.1)).continuousWithinAt) measurableSet_Ioc
  · rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 := ht.1.le
    rw [Real.norm_of_nonneg (by positivity), mul_assoc, norm_mul, norm_real,
      Real.norm_of_nonneg ht0, Real.rpow_add_one ht.1.ne']
    calc _ ≤ t * (C * t ^ (ν.re + ν.re)) := by gcongr; exact hC t ht
      _ = _ := by ring

/-! ### The Lommel integrals -/

/-- **Lommel's first integral**: for `ℜν > −1` and `a ≠ b` positive,
`∫₀¹ tJ_ν(at)J_ν(bt)dt = (aJ_{ν+1}(a)J_ν(b) − bJ_ν(a)J_{ν+1}(b))/(a² − b²)`. -/
theorem integral_mul_besselJ_mul_of_ne {ν : ℂ} (hν : -1 < ν.re) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hab : a ≠ b) :
    ∫ t in (0 : ℝ)..1, (t : ℂ) * besselJ ν ((a : ℂ) * t) * besselJ ν ((b : ℂ) * t) =
      (a * besselJ (ν + 1) a * besselJ ν b - b * besselJ ν a * besselJ (ν + 1) b) /
        ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) := by
  have hne : (a : ℂ) ^ 2 - (b : ℂ) ^ 2 ≠ 0 := by
    rw [← ofReal_pow, ← ofReal_pow, ← ofReal_sub, ofReal_ne_zero, sub_ne_zero]
    exact fun h => hab ((sq_eq_sq₀ ha.le hb.le).1 h)
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun t : ℝ => (t : ℂ) *
      (a * besselJ (ν + 1) (a * t) * besselJ ν (b * t) -
        b * besselJ ν (a * t) * besselJ (ν + 1) (b * t)) / ((a : ℂ) ^ 2 - (b : ℂ) ^ 2))
      ((t : ℂ) * besselJ ν ((a : ℂ) * t) * besselJ ν ((b : ℂ) * t)) t := fun t ht => by
    have h := (dlmf_10_22_4 1 0 1 0 ν a b hne (ofReal_mul_ofReal_mem_slitPlane ha ht)
      (ofReal_mul_ofReal_mem_slitPlane hb ht)).comp_ofReal
    simpa only [← cylinderC_besselJ] using h
  have h0 : Tendsto (fun t : ℝ => (t : ℂ) *
      (a * besselJ (ν + 1) (a * t) * besselJ ν (b * t) -
        b * besselJ ν (a * t) * besselJ (ν + 1) (b * t)) / ((a : ℂ) ^ 2 - (b : ℂ) ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 := (tendsto_pow_mul_besselJ_mul 1 (μ := ν + 1) (ρ := ν) (by simp; linarith)
      ha hb).const_mul (a / ((a : ℂ) ^ 2 - (b : ℂ) ^ 2))
    have h2 := (tendsto_pow_mul_besselJ_mul 1 (μ := ν) (ρ := ν + 1) (by simp; linarith)
      ha hb).const_mul (b / ((a : ℂ) ^ 2 - (b : ℂ) ^ 2))
    have h3 := h1.sub h2
    simp only [mul_zero, sub_zero] at h3
    refine h3.congr fun t => ?_
    ring
  have h1 := (hd 1 one_pos).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  rw [integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one (fun t ht => hd t ht.1)
    (intervalIntegrable_mul_besselJ_mul hν ha hb) h0 h1]
  simp

/-- **Lommel's second integral**: for `ℜν > −1` and `a > 0`,
`∫₀¹ tJ_ν(at)²dt = ½(J_ν(a)² − J_{ν−1}(a)J_{ν+1}(a))`. -/
theorem integral_mul_besselJ_mul_self {ν : ℂ} (hν : -1 < ν.re) {a : ℝ} (ha : 0 < a) :
    ∫ t in (0 : ℝ)..1, (t : ℂ) * besselJ ν ((a : ℂ) * t) * besselJ ν ((a : ℂ) * t) =
      1 / 2 * (besselJ ν a ^ 2 - besselJ (ν - 1) a * besselJ (ν + 1) a) := by
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun t : ℝ => 1 / 4 * (t : ℂ) ^ 2 *
      (2 * besselJ ν (a * t) * besselJ ν (a * t) -
        besselJ (ν - 1) (a * t) * besselJ (ν + 1) (a * t) -
        besselJ (ν + 1) (a * t) * besselJ (ν - 1) (a * t)))
      ((t : ℂ) * besselJ ν ((a : ℂ) * t) * besselJ ν ((a : ℂ) * t)) t := fun t ht => by
    have h := (dlmf_10_22_5 1 0 1 0 ν a (ofReal_mul_ofReal_mem_slitPlane ha ht)).comp_ofReal
    simpa only [← cylinderC_besselJ] using h
  have h0 : Tendsto (fun t : ℝ => 1 / 4 * (t : ℂ) ^ 2 *
      (2 * besselJ ν (a * t) * besselJ ν (a * t) -
        besselJ (ν - 1) (a * t) * besselJ (ν + 1) (a * t) -
        besselJ (ν + 1) (a * t) * besselJ (ν - 1) (a * t))) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (tendsto_pow_mul_besselJ_mul 2 (μ := ν) (ρ := ν) (by push_cast; linarith)
      ha ha).const_mul (1 / 2 : ℂ)
    have h2 := (tendsto_pow_mul_besselJ_mul 2 (μ := ν - 1) (ρ := ν + 1) (by simp; linarith)
      ha ha).const_mul (1 / 2 : ℂ)
    have h3 := h1.sub h2
    simp only [mul_zero, sub_zero] at h3
    refine h3.congr fun t => ?_
    ring
  have h1 := (hd 1 one_pos).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  rw [integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one (fun t ht => hd t ht.1)
    (intervalIntegrable_mul_besselJ_mul hν ha ha) h0 h1]
  simp only [ofReal_one, mul_one]
  ring

/-- `J_{ν+1}(a) = (ν/a)J_ν(a) − J′_ν(a)`, `J_{ν−1}(a) = (ν/a)J_ν(a) + J′_ν(a)`. -/
theorem besselJ_shift_eq_deriv (ν : ℂ) {a : ℝ} (ha : 0 < a) :
    besselJ (ν + 1) a = ν / a * besselJ ν a - deriv (besselJ ν) a ∧
      besselJ (ν - 1) a = ν / a * besselJ ν a + deriv (besselJ ν) a := by
  have hs : (a : ℂ) ∈ slitPlane := Complex.ofReal_mem_slitPlane.2 ha
  have h0 := slitPlane_ne_zero hs
  rw [deriv_besselJ ν hs]
  have h1 := besselJ1_eq_sub ν h0
  have h2 := besselJ1_eq_add ν h0
  constructor
  · linear_combination h2
  · linear_combination -h1

/-- The first Lommel integral in terms of `J_ν` and `J′_ν`. -/
theorem integral_mul_besselJ_mul_of_ne_deriv {ν : ℂ} (hν : -1 < ν.re) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hab : a ≠ b) :
    ∫ t in (0 : ℝ)..1, (t : ℂ) * besselJ ν ((a : ℂ) * t) * besselJ ν ((b : ℂ) * t) =
      (besselJ ν a * (b * deriv (besselJ ν) b) - a * deriv (besselJ ν) a * besselJ ν b) /
        ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) := by
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  rw [integral_mul_besselJ_mul_of_ne hν ha hb hab, (besselJ_shift_eq_deriv ν ha).1,
    (besselJ_shift_eq_deriv ν hb).1]
  congr 1
  field_simp
  ring

/-- The second Lommel integral in terms of `J_ν` and `J′_ν`:
`∫₀¹ tJ_ν(at)²dt = ½(J′_ν(a)² + (1 − ν²/a²)J_ν(a)²)`. -/
theorem integral_mul_besselJ_mul_self_deriv {ν : ℂ} (hν : -1 < ν.re) {a : ℝ} (ha : 0 < a) :
    ∫ t in (0 : ℝ)..1, (t : ℂ) * besselJ ν ((a : ℂ) * t) * besselJ ν ((a : ℂ) * t) =
      1 / 2 * (deriv (besselJ ν) a ^ 2 + (1 - ν ^ 2 / a ^ 2) * besselJ ν a ^ 2) := by
  rw [integral_mul_besselJ_mul_self hν ha, (besselJ_shift_eq_deriv ν ha).1,
    (besselJ_shift_eq_deriv ν ha).2]
  ring

/-! ### DLMF 10.22.37 and 10.22.38 -/

/-- **DLMF 10.22.37**: `∫₀¹ tJ_ν(j_{ν,ℓ}t)J_ν(j_{ν,m}t)dt = ½(J′_ν(j_{ν,ℓ}))²δ_{ℓ,m}`, for `ℜν > −1`
and any family `j` of distinct positive zeros of `J_ν`. -/
theorem dlmf_10_22_37 {ν : ℂ} (hν : -1 < ν.re) {ι : Type*} [DecidableEq ι] {j : ι → ℝ}
    (hinj : Function.Injective j) (hpos : ∀ m, 0 < j m) (hj : ∀ m, besselJ ν (j m) = 0)
    (l m : ι) :
    ∫ t in (0 : ℝ)..1, (t : ℂ) * besselJ ν ((j l : ℂ) * t) * besselJ ν ((j m : ℂ) * t) =
      if l = m then 1 / 2 * deriv (besselJ ν) (j l) ^ 2 else 0 := by
  split_ifs with h
  · subst h
    rw [integral_mul_besselJ_mul_self_deriv hν (hpos l), hj l]; ring
  · rw [integral_mul_besselJ_mul_of_ne_deriv hν (hpos l) (hpos m) (hinj.ne h), hj l, hj m]
    simp

/-- **DLMF 10.22.37** for the enumeration `j_{ν,1} < j_{ν,2} < ⋯` of §10.21 (`ν ≥ 0`). -/
theorem dlmf_10_22_37_besselJZero {ν : ℝ} (hν : 0 ≤ ν) {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) :
    ∫ t in (0 : ℝ)..1, (t : ℂ) * besselJ ν ((besselJZero ν l : ℂ) * t) *
        besselJ ν ((besselJZero ν m : ℂ) * t) =
      if l = m then 1 / 2 * deriv (besselJ ν) (besselJZero ν l) ^ 2 else 0 := by
  obtain ⟨hz, hmono, -⟩ := dlmf_10_21_i_J hν
  obtain ⟨l, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h := dlmf_10_22_37 (ν := (ν : ℂ)) (by rw [ofReal_re]; linarith)
    (j := fun m : ℕ => besselJZero ν (m + 1)) hmono.injective
    (fun m => (hz _ (by omega)).1) (fun m => (hz _ (by omega)).2) l m
  simpa only [add_left_inj] using h

/-- **DLMF 10.22.38**: for `b ≠ 0`, `ℜν > −1` and any family `α` of distinct positive zeros of
`aJ_ν(x) + bxJ′_ν(x)`,
`∫₀¹ tJ_ν(α_ℓt)J_ν(α_mt)dt = (a²/b² + α_ℓ² − ν²)(J_ν(α_ℓ))²/(2α_ℓ²)·δ_{ℓ,m}`. -/
theorem dlmf_10_22_38 {ν : ℂ} (hν : -1 < ν.re) {a b : ℂ} (hb : b ≠ 0) {ι : Type*} [DecidableEq ι]
    {α : ι → ℝ} (hinj : Function.Injective α) (hpos : ∀ m, 0 < α m)
    (hα : ∀ m, a * besselJ ν (α m) + b * α m * deriv (besselJ ν) (α m) = 0) (l m : ι) :
    ∫ t in (0 : ℝ)..1, (t : ℂ) * besselJ ν ((α l : ℂ) * t) * besselJ ν ((α m : ℂ) * t) =
      if l = m then (a ^ 2 / b ^ 2 + (α l : ℂ) ^ 2 - ν ^ 2) * besselJ ν (α l) ^ 2 /
        (2 * (α l : ℂ) ^ 2) else 0 := by
  have hd : ∀ m, (α m : ℂ) * deriv (besselJ ν) (α m) = -(a / b) * besselJ ν (α m) := fun m => by
    field_simp
    linear_combination hα m
  split_ifs with h
  · subst h
    have h0 : (α l : ℂ) ≠ 0 := ofReal_ne_zero.2 (hpos l).ne'
    have e : deriv (besselJ ν) (α l) = -(a / b) * besselJ ν (α l) / α l := by
      rw [← hd l]; field_simp
    rw [integral_mul_besselJ_mul_self_deriv hν (hpos l), e]
    field_simp
    ring
  · rw [integral_mul_besselJ_mul_of_ne_deriv hν (hpos l) (hpos m) (hinj.ne h), hd l, hd m]
    rw [show besselJ ν (α l) * (-(a / b) * besselJ ν (α m)) -
      -(a / b) * besselJ ν (α l) * besselJ ν (α m) = 0 by ring, zero_div]

end Azurite.DLMF
