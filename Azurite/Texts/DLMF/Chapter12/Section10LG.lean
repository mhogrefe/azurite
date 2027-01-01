/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section10Compare

@[expose] public section

/-!
# DLMF §12.10: Liouville–Green solutions in the complex plane

12.10.2 is `w″ = u²(t² − c)w`, `u = μ²`, `c = 1` for `a = −½μ²`, `c = −1` for `a = ½μ²`. Both cases are treated together, `c² = 1`:

* `lgq c t = t² − c`, `lgr c t = (t² − c)^{½}`, `lgξ c t = ½t(t² − c)^{½} − ½c ln(t + (t² − c)^{½})` (12.10.7, 12.10.26), `ξ′ = (t² − c)^{½}`;
* `lgp c t = t/(t² − c)^{½}`;
* `lgS c P n u t = ∑_{s<n}cˢPₛ(p)u^{−s}`, the truncated expansion, and `lgSD`, its derivative with respect to `ξ`.

For a family `P` with the differential recurrence, `lgS` satisfies the transformed equation up to a residual with one term (`lgS_ode`).
-/

open Complex Set Filter Topology Polynomial
open scoped Real

namespace Azurite.DLMF

noncomputable def lgq (c t : ℂ) : ℂ := t ^ 2 - c
noncomputable def lgr (c t : ℂ) : ℂ := lgq c t ^ (1 / 2 : ℂ)
noncomputable def lgρ (c t : ℂ) : ℂ := lgq c t ^ (1 / 4 : ℂ)
noncomputable def lgξ (c t : ℂ) : ℂ := 1 / 2 * t * lgr c t - 1 / 2 * c * log (t + lgr c t)
noncomputable def lgp (c t : ℂ) : ℂ := t / lgr c t

theorem lgr_sq (c t : ℂ) : lgr c t ^ 2 = lgq c t := by rw [lgr, ← cpow_nat_mul]; norm_num
theorem lgρ_sq (c t : ℂ) : lgρ c t ^ 2 = lgr c t := by rw [lgρ, lgr, ← cpow_nat_mul]; norm_num

section
variable {c t : ℂ}

theorem lgq_ne_zero (h : lgq c t ∈ slitPlane) : lgq c t ≠ 0 := slitPlane_ne_zero h
theorem lgr_ne_zero (h : lgq c t ∈ slitPlane) : lgr c t ≠ 0 := fun h0 => lgq_ne_zero h (by rw [← lgr_sq, h0]; ring)
theorem lgρ_ne_zero (h : lgq c t ∈ slitPlane) : lgρ c t ≠ 0 := fun h0 => lgr_ne_zero h (by rw [← lgρ_sq, h0]; ring)

/-- `ℜ(t² − c)^{½} > 0`. -/
theorem lgr_re_pos (h : lgq c t ∈ slitPlane) : 0 < (lgr c t).re := by
  have hπ := Real.pi_pos
  have h1 := mem_slitPlane_iff_arg.1 h
  rw [lgr, cpow_def_of_ne_zero h1.2, exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have e : (log (lgq c t) * (1 / 2)).im = arg (lgq c t) / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, im_mul_ofReal, log_im]; ring
  have h2 := neg_pi_lt_arg (lgq c t)
  have h3 := lt_of_le_of_ne (arg_le_pi (lgq c t)) h1.1
  rw [e]; constructor <;> linarith

theorem hasDerivAt_lgq (c t : ℂ) : HasDerivAt (lgq c) (2 * t) t := ((hasDerivAt_pow 2 t).sub_const c).congr_deriv (by push_cast; ring)

theorem hasDerivAt_lgr (h : lgq c t ∈ slitPlane) : HasDerivAt (lgr c) (t / lgr c t) t := by
  refine ((hasDerivAt_lgq c t).cpow_const (c := 1 / 2) h).congr_deriv ?_
  rw [cpow_sub _ _ (lgq_ne_zero h), cpow_one, show lgq c t ^ (1 / 2 : ℂ) = lgr c t from rfl, ← lgr_sq]
  have := lgr_ne_zero h
  field_simp

theorem hasDerivAt_lgρ (h : lgq c t ∈ slitPlane) : HasDerivAt (lgρ c) (t / (2 * lgq c t) * lgρ c t) t := by
  refine ((hasDerivAt_lgq c t).cpow_const (c := 1 / 4) h).congr_deriv ?_
  rw [cpow_sub _ _ (lgq_ne_zero h), cpow_one, show lgq c t ^ (1 / 4 : ℂ) = lgρ c t from rfl]
  have := lgq_ne_zero h
  field_simp; ring

theorem hasDerivAt_lgξ_slit (h : lgq c t ∈ slitPlane) (hs : t + lgr c t ∈ slitPlane) : HasDerivAt (lgξ c) (lgr c t) t := by
  have hr := hasDerivAt_lgr h
  have h0 := slitPlane_ne_zero hs
  have hr0 := lgr_ne_zero h
  refine ((((hasDerivAt_id t).const_mul (1 / 2)).mul hr).sub ((((hasDerivAt_id t).add hr).clog hs).const_mul (1 / 2 * c))).congr_deriv ?_
  have hq := lgr_sq c t
  rw [lgq] at hq
  have e : (1 + t / lgr c t) / (t + lgr c t) = 1 / lgr c t := by field_simp; ring
  simp only [id, Pi.add_apply]
  rw [e]
  field_simp
  linear_combination -hq

theorem hasDerivAt_lgξ (h : lgq c t ∈ slitPlane) (h2 : 0 < (t + lgr c t).re) : HasDerivAt (lgξ c) (lgr c t) t := hasDerivAt_lgξ_slit h (Or.inl h2)

theorem lgp_sq (h : lgq c t ∈ slitPlane) : lgp c t ^ 2 - 1 = c / lgq c t := by
  have h0 := lgq_ne_zero h
  rw [lgp, div_pow, lgr_sq]
  field_simp
  rw [lgq]; ring

/-- `dp/dξ = −b(p² − 1)²`, `bc = 1`. -/
theorem hasDerivAt_lgp_mul {b : ℂ} (h : lgq c t ∈ slitPlane) (hbc : b * c = 1) : HasDerivAt (lgp c) (lgr c t * (-b * (lgp c t ^ 2 - 1) ^ 2)) t := by
  have hr0 := lgr_ne_zero h
  refine ((hasDerivAt_id t).div (hasDerivAt_lgr h) hr0).congr_deriv ?_
  have hq := lgr_sq c t
  rw [lgp_sq h, ← hq]
  rw [lgq] at hq
  simp only [id]
  have hc3 : b * c ^ 2 = c := by linear_combination c * hbc
  field_simp
  rw [hc3]
  linear_combination hq

/-- `dp/dξ = −c(p² − 1)²`, `c² = 1`. -/
theorem hasDerivAt_lgp (h : lgq c t ∈ slitPlane) (hc : c ^ 2 = 1) : HasDerivAt (lgp c) (lgr c t * (-c * (lgp c t ^ 2 - 1) ^ 2)) t :=
  hasDerivAt_lgp_mul h (by rw [← sq, hc])

end

/-! ### The truncated expansion -/

/-- `½`-free form of the potential: `κ = ¼(5p² − 2)(p² − 1)²`. -/
noncomputable def lgκ (p : ℂ) : ℂ := 1 / 4 * (5 * p ^ 2 - 2) * (p ^ 2 - 1) ^ 2

/-- `∑_{s<n}cˢPₛ(p)u^{−s}`. -/
noncomputable def lgS (P : ℕ → ℚ[X]) (c : ℂ) (n : ℕ) (u : ℝ) (p : ℂ) : ℂ := ∑ s ∈ Finset.range n, c ^ s * aeval p (P s) / (u : ℂ) ^ s
/-- Its derivative with respect to `ξ`. -/
noncomputable def lgSD (P : ℕ → ℚ[X]) (c : ℂ) (n : ℕ) (u : ℝ) (p : ℂ) : ℂ := ∑ s ∈ Finset.range n, c ^ s * (-c * (p ^ 2 - 1) ^ 2 * aeval p (derivative (P s))) / (u : ℂ) ^ s

theorem hasDerivAt_lgS_mul (P : ℕ → ℚ[X]) {b c t : ℂ} (h : lgq c t ∈ slitPlane) (hbc : b * c = 1) (n : ℕ) (u : ℝ) :
    HasDerivAt (fun t => lgS P b n u (lgp c t)) (lgr c t * lgSD P b n u (lgp c t)) t := by
  unfold lgS lgSD
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum fun s _ => ?_
  have h1 := HasDerivAt.comp (h₂ := fun x : ℂ => aeval x (P s)) t (Polynomial.hasDerivAt_aeval (P s) (lgp c t)) (hasDerivAt_lgp_mul h hbc)
  exact ((h1.const_mul (b ^ s)).div_const _).congr_deriv (by ring)

theorem hasDerivAt_lgS (P : ℕ → ℚ[X]) {c t : ℂ} (h : lgq c t ∈ slitPlane) (hc : c ^ 2 = 1) (n : ℕ) (u : ℝ) :
    HasDerivAt (fun t => lgS P c n u (lgp c t)) (lgr c t * lgSD P c n u (lgp c t)) t := hasDerivAt_lgS_mul P h (by rw [← sq, hc]) n u

/-- The recurrence, evaluated: `2c P_{s+1,ξ}·c = …`. -/
theorem lgFamily_aeval {P : ℕ → ℚ[X]} (hP : IsLGFamily P) (s : ℕ) (p : ℂ) : aeval p (derivative (P (s + 1))) =
    -(1 / 2) * aeval p (derivative ((X ^ 2 - 1) ^ 2 * derivative (P s))) - 1 / 8 * ((5 * p ^ 2 - 2) * aeval p (P s)) := by
  rw [hP s]
  simp only [map_sub, map_mul, aeval_C, map_pow, aeval_X, map_ofNat, eq_ratCast]; push_cast; ring

/-- `S_ξξ − 2uS_ξ + b²κS = 2bⁿ(Pₙ)_ξu^{1−n}`. -/
theorem lgS_ode_mul {P : ℕ → ℚ[X]} (hP : IsLGFamily P) (hP0 : derivative (P 0) = 0) {b c t : ℂ} (h : lgq c t ∈ slitPlane) (hbc : b * c = 1) (n : ℕ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun t => lgSD P b n u (lgp c t)) (lgr c t * (2 * u * lgSD P b n u (lgp c t) - b ^ 2 * lgκ (lgp c t) * lgS P b n u (lgp c t) +
      2 * (b ^ n * (-b * (lgp c t ^ 2 - 1) ^ 2 * aeval (lgp c t) (derivative (P n)))) * u / (u : ℂ) ^ n)) t := by
  have huc : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu
  set D : ℕ → ℂ := fun s => -b * (lgp c t ^ 2 - 1) ^ 2 * aeval (lgp c t) (derivative (P s)) with hD
  have hterm (s : ℕ) : HasDerivAt (fun t => b ^ s * (-b * (lgp c t ^ 2 - 1) ^ 2 * aeval (lgp c t) (derivative (P s))) / (u : ℂ) ^ s)
      (lgr c t * (b ^ s * (2 * b * D (s + 1) - b ^ 2 * lgκ (lgp c t) * aeval (lgp c t) (P s)) / (u : ℂ) ^ s)) t := by
    have h1 := HasDerivAt.comp (h₂ := fun x : ℂ => aeval x ((X ^ 2 - 1) ^ 2 * derivative (P s))) t (Polynomial.hasDerivAt_aeval _ (lgp c t)) (hasDerivAt_lgp_mul h hbc)
    have h2 := ((h1.const_mul (-b)).const_mul (b ^ s)).div_const ((u : ℂ) ^ s)
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_deriv ?_
    · simp [Function.comp_apply]; ring
    · simp only [hD]
      rw [lgFamily_aeval hP s, lgκ]
      ring
  have hsum := HasDerivAt.fun_sum (u := Finset.range n) fun s _ => hterm s
  refine hsum.congr_deriv ?_
  rw [← Finset.mul_sum]
  congr 1
  have key : ∑ s ∈ Finset.range n, b ^ s * (2 * b * D (s + 1)) / (u : ℂ) ^ s = 2 * u * ∑ s ∈ Finset.range n, b ^ s * D s / (u : ℂ) ^ s + 2 * (b ^ n * D n) * u / (u : ℂ) ^ n := by
    have h1 := Finset.sum_range_succ (fun s => b ^ s * D s / (u : ℂ) ^ s) n
    have h2 := Finset.sum_range_succ' (fun s => b ^ s * D s / (u : ℂ) ^ s) n
    have h0 : D 0 = 0 := by simp only [hD, hP0, map_zero, mul_zero]
    rw [h0, mul_zero, zero_div, add_zero, h1] at h2
    have h3 : ∑ s ∈ Finset.range n, b ^ s * (2 * b * D (s + 1)) / (u : ℂ) ^ s = 2 * u * ∑ s ∈ Finset.range n, b ^ (s + 1) * D (s + 1) / (u : ℂ) ^ (s + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [pow_succ, pow_succ]; field_simp
    rw [h3, ← h2]; ring
  rw [lgS, lgSD, Finset.mul_sum (a := b ^ 2 * lgκ (lgp c t))]
  have e : ∑ s ∈ Finset.range n, b ^ s * (2 * b * D (s + 1) - b ^ 2 * lgκ (lgp c t) * aeval (lgp c t) (P s)) / (u : ℂ) ^ s =
      ∑ s ∈ Finset.range n, b ^ s * (2 * b * D (s + 1)) / (u : ℂ) ^ s - ∑ s ∈ Finset.range n, b ^ 2 * lgκ (lgp c t) * (b ^ s * aeval (lgp c t) (P s) / (u : ℂ) ^ s) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ => by ring
  rw [e, key]; ring

/-- The case `c² = 1`. -/
theorem lgS_ode {P : ℕ → ℚ[X]} (hP : IsLGFamily P) (hP0 : derivative (P 0) = 0) {c t : ℂ} (h : lgq c t ∈ slitPlane) (hc : c ^ 2 = 1) (n : ℕ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun t => lgSD P c n u (lgp c t)) (lgr c t * (2 * u * lgSD P c n u (lgp c t) - lgκ (lgp c t) * lgS P c n u (lgp c t) +
      2 * (c ^ n * (-c * (lgp c t ^ 2 - 1) ^ 2 * aeval (lgp c t) (derivative (P n)))) * u / (u : ℂ) ^ n)) t := by
  simpa [hc] using lgS_ode_mul hP hP0 h (b := c) (by rw [← sq, hc]) n hu

/-! ### Exact solutions -/

/-- `w(t² − c)^{¼}e^{uξ}`. -/
noncomputable def lgY (c : ℂ) (u : ℝ) (w : ℂ → ℂ) (t : ℂ) : ℂ := lgρ c t * cexp (u * lgξ c t) * w t
/-- Its derivative with respect to `ξ`. -/
noncomputable def lgZ (c : ℂ) (u : ℝ) (w w' : ℂ → ℂ) (t : ℂ) : ℂ := cexp (u * lgξ c t) * (w' t / lgρ c t + (t / (2 * lgq c t * lgρ c t) + u * lgρ c t) * w t)

theorem hasDerivAt_lgY_slit {c t : ℂ} (h : lgq c t ∈ slitPlane) (h2 : t + lgr c t ∈ slitPlane) (u : ℝ) {w w' : ℂ → ℂ} (hw : HasDerivAt w (w' t) t) :
    HasDerivAt (lgY c u w) (lgr c t * lgZ c u w w' t) t := by
  have hρ := hasDerivAt_lgρ h
  have hρ0 := lgρ_ne_zero h
  have hq0 := lgq_ne_zero h
  have he := ((hasDerivAt_lgξ_slit h h2).const_mul (u : ℂ)).cexp
  refine ((hρ.mul he).mul hw).congr_deriv ?_
  rw [lgZ, ← lgρ_sq c t]
  field_simp
  simp only [Pi.mul_apply]
  ring

theorem hasDerivAt_lgY {c t : ℂ} (h : lgq c t ∈ slitPlane) (h2 : 0 < (t + lgr c t).re) (u : ℝ) {w w' : ℂ → ℂ} (hw : HasDerivAt w (w' t) t) :
    HasDerivAt (lgY c u w) (lgr c t * lgZ c u w w' t) t := hasDerivAt_lgY_slit h (Or.inl h2) u hw

theorem hasDerivAt_lgZ_mul {b c t : ℂ} (h : lgq c t ∈ slitPlane) (h2 : t + lgr c t ∈ slitPlane) (hbc : b * c = 1) (u : ℝ) {w w' : ℂ → ℂ} (hw : HasDerivAt w (w' t) t)
    (hw' : HasDerivAt w' ((u : ℂ) ^ 2 * lgq c t * w t) t) :
    HasDerivAt (lgZ c u w w') (lgr c t * (2 * u * lgZ c u w w' t - b ^ 2 * lgκ (lgp c t) * lgY c u w t)) t := by
  have hρ := hasDerivAt_lgρ h
  have hρ0 := lgρ_ne_zero h
  have hq0 := lgq_ne_zero h
  have hr0 := lgr_ne_zero h
  have he := ((hasDerivAt_lgξ_slit h h2).const_mul (u : ℂ)).cexp
  have hq := hasDerivAt_lgq c t
  have h3 : HasDerivAt (fun t => t / (2 * lgq c t * lgρ c t) + u * lgρ c t) _ t :=
    ((hasDerivAt_id t).div ((hq.const_mul 2).mul hρ) (mul_ne_zero (mul_ne_zero two_ne_zero hq0) hρ0)).add (hρ.const_mul (u : ℂ))
  refine (he.mul ((hw'.div hρ hρ0).add (h3.mul hw))).congr_deriv ?_
  have hκ : b ^ 2 * lgκ (lgp c t) = 1 / 4 * (3 * t ^ 2 + 2 * c) / lgq c t ^ 3 := by
    have e1 := lgp_sq h
    rw [lgκ, e1, show 5 * lgp c t ^ 2 - 2 = 5 * (lgp c t ^ 2 - 1) + 3 by ring, e1]
    field_simp
    rw [lgq]
    linear_combination ((5 * c + 3 * (t ^ 2 - c)) * (b * c + 1)) * hbc
  have hρ4 : lgρ c t ^ 4 = lgq c t := by rw [← lgr_sq, ← lgρ_sq]; ring
  have ht : t ^ 2 = lgq c t + c := by rw [lgq]; ring
  rw [hκ, lgZ, lgY, ← lgρ_sq c t, ht]
  simp only [Pi.mul_apply, Pi.add_apply, Pi.div_apply, id]
  rw [← hρ4]
  have ht4 : t ^ 2 = lgρ c t ^ 4 + c := by rw [hρ4, ht]
  generalize lgρ c t = ρ at *
  generalize cexp (u * lgξ c t) = e
  field_simp
  simp only [ht4]
  ring

theorem hasDerivAt_lgZ {c t : ℂ} (h : lgq c t ∈ slitPlane) (h2 : 0 < (t + lgr c t).re) (hc : c ^ 2 = 1) (u : ℝ) {w w' : ℂ → ℂ} (hw : HasDerivAt w (w' t) t)
    (hw' : HasDerivAt w' ((u : ℂ) ^ 2 * lgq c t * w t) t) :
    HasDerivAt (lgZ c u w w') (lgr c t * (2 * u * lgZ c u w w' t - lgκ (lgp c t) * lgY c u w t)) t := by
  simpa [hc] using hasDerivAt_lgZ_mul (b := c) h (Or.inl h2) (by rw [← sq, hc]) u hw hw'

end Azurite.DLMF
