/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter2.Section4Watson
public import Azurite.Texts.DLMF.Chapter11.Section5Real

@[expose] public section

/-!
# DLMF §11.6(iii) Large `|ν|`, fixed `z/ν`: 11.6.6–11.6.8

Source: <https://dlmf.nist.gov/11.6#iii>. With `s = 1 + σt²`, `w = λs − 2σt` (`σ = 1` for `𝐊_ν(λν)`, `σ = −1` for `𝐌_ν(λν)`), 11.5.2 and 11.5.4 are
`∫ e^{−λνt}s^{ν−½}dt`, and `(e^{−λνt}s^ν)′ = −νe^{−λνt}s^ν w/s`. Integrating by parts `n` times,
`∫ e^{−λνt}s^{ν−½}dt = ∑_{k<n} N_k(0)/(λ^{2k+1}ν^{k+1}) + ν^{−n}∫ e^{−λνt}s^{ν−½}N_n(t)/w^{2n}dt`,
with the polynomials `N_0 = 1`, `N_{k+1} = (N_k′s + σtN_k)w − (2k+1)N_k s w′` (`struveNP`). The last integral is `O(1/ν)` in `|ph ν| ≤ ½π − δ`.

* **The coefficients** `c_k(λ) = N_k(0)/(k!λ^{2k})` (`struveCk`, `σ = 1`); **11.6.8** (`dlmf_11_6_8`): the page gives `c_0, …, c_4` only.
* **11.6.6** (`dlmf_11_6_6`), `λ > 1`: then `w ≥ (λ − 1)(1 + t²)` and `|e^{−λt}(1 + t²)| ≤ e^{−(λ−1)t}`.
* **11.6.7** (`dlmf_11_6_7`), `λ > 0`: `c_k(iλ)` belongs to `σ = −1` (`struveNP_neg`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat Interval

namespace Azurite.DLMF

/-! ### The polynomials -/

section Poly
open Polynomial

/-- `s = 1 + σX²`. -/
noncomputable def struveSP (σ : ℂ) : ℂ[X] := 1 + C σ * X ^ 2
/-- `w = λs − 2σX`. -/
noncomputable def struveWP (σ lam : ℂ) : ℂ[X] := C lam * struveSP σ - C (2 * σ) * X

/-- `N_0 = 1`, `N_{k+1} = (N_k′s + σXN_k)w − (2k+1)N_k s w′`. -/
noncomputable def struveNP (σ lam : ℂ) : ℕ → ℂ[X]
  | 0 => 1
  | k + 1 => (derivative (struveNP σ lam k) * struveSP σ + C σ * X * struveNP σ lam k) * struveWP σ lam -
      C (2 * (k : ℂ) + 1) * struveNP σ lam k * struveSP σ * (C (2 * σ * lam) * X - C (2 * σ))

theorem natDegree_struveNP_le (σ lam : ℂ) (k : ℕ) : (struveNP σ lam k).natDegree ≤ 4 * k := by
  have hS : (struveSP σ).natDegree ≤ 2 := by unfold struveSP; compute_degree
  have hW : (struveWP σ lam).natDegree ≤ 2 := by
    unfold struveWP
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hS) (by compute_degree!))
  induction k with
  | zero => simp [struveNP]
  | succ k ih =>
    rw [struveNP]
    have h1 : (derivative (struveNP σ lam k) * struveSP σ).natDegree ≤ 4 * k + 2 :=
      natDegree_mul_le_of_le ((natDegree_derivative_le _).trans (by omega)) hS
    have h2 : (C σ * X * struveNP σ lam k).natDegree ≤ 4 * k + 2 := by
      have h3 := natDegree_mul_le_of_le (show (C σ * X : ℂ[X]).natDegree ≤ 1 by compute_degree) ih
      omega
    have h4 : ((derivative (struveNP σ lam k) * struveSP σ + C σ * X * struveNP σ lam k) * struveWP σ lam).natDegree ≤ 4 * (k + 1) := by
      have h3 := natDegree_mul_le_of_le (natDegree_add_le_of_degree_le h1 h2) hW
      omega
    have h5 : (C (2 * (k : ℂ) + 1) * struveNP σ lam k * struveSP σ * (C (2 * σ * lam) * X - C (2 * σ))).natDegree ≤ 4 * (k + 1) := by
      have h3 := natDegree_mul_le_of_le (natDegree_mul_le_of_le ((natDegree_C_mul_le (2 * (k : ℂ) + 1) _).trans ih) hS)
        (show (C (2 * σ * lam) * X - C (2 * σ) : ℂ[X]).natDegree ≤ 1 by compute_degree)
      omega
    exact (natDegree_sub_le _ _).trans (max_le h4 h5)

/-- `c_k(λ) = N_k(0)/(k!λ^{2k})`. -/
noncomputable def struveCk (lam : ℂ) (k : ℕ) : ℂ := (struveNP 1 lam k).eval 0 / ((k ! : ℂ) * lam ^ (2 * k))

theorem eval_zero_struveNP_succ (σ lam : ℂ) (k : ℕ) : (struveNP σ lam (k + 1)).eval 0 =
    (derivative (struveNP σ lam k)).eval 0 * lam + 2 * σ * (2 * k + 1) * (struveNP σ lam k).eval 0 := by
  simp [struveNP, struveWP, struveSP]; ring

theorem struveNP_explicit (lam : ℂ) :
    struveNP 1 lam 1 = C 2 - C lam * X - C lam * X ^ 3 ∧
    struveNP 1 lam 2 = C (12 - lam ^ 2) - C (14 * lam) * X + C 8 * X ^ 2 - C (12 * lam) * X ^ 3 + C (3 * lam ^ 2) * X ^ 4 + C (2 * lam) * X ^ 5 +
      C (2 * lam ^ 2) * X ^ 6 ∧
    struveNP 1 lam 3 = C (120 - 24 * lam ^ 2) + C (9 * lam ^ 3 - 204 * lam) * X + C (54 * lam ^ 2 + 144) * X ^ 2 + C (21 * lam ^ 3 - 280 * lam) * X ^ 3 +
      C (164 * lam ^ 2 + 32) * X ^ 4 + C (9 * lam ^ 3 - 80 * lam) * X ^ 5 + C (70 * lam ^ 2) * X ^ 6 - C (9 * lam ^ 3 + 4 * lam) * X ^ 7 -
      C (16 * lam ^ 2) * X ^ 8 - C (6 * lam ^ 3) * X ^ 9 := by
  have h1 : struveNP 1 lam 1 = C 2 - C lam * X - C lam * X ^ 3 := by
    simp only [struveNP, struveWP, struveSP, derivative_one]
    simp only [map_ofNat, map_one, map_mul, map_add, Nat.cast_zero, map_zero]; ring
  have h2 : struveNP 1 lam 2 = C (12 - lam ^ 2) - C (14 * lam) * X + C 8 * X ^ 2 - C (12 * lam) * X ^ 3 + C (3 * lam ^ 2) * X ^ 4 + C (2 * lam) * X ^ 5 +
      C (2 * lam ^ 2) * X ^ 6 := by
    rw [struveNP, h1]
    simp only [struveWP, struveSP, derivative_sub, derivative_mul, derivative_C, derivative_X, derivative_X_pow]
    simp only [map_ofNat, map_one, map_mul, map_add, map_sub, map_pow, Nat.cast_one, Nat.cast_ofNat]
    norm_num; ring
  refine ⟨h1, h2, ?_⟩
  rw [struveNP, h2]
  simp only [struveWP, struveSP, derivative_sub, derivative_add, derivative_mul, derivative_C, derivative_X, derivative_X_pow]
  simp only [map_ofNat, map_one, map_mul, map_add, map_sub, map_pow, Nat.cast_ofNat]
  norm_num; ring

/-- **DLMF 11.6.8**. -/
theorem dlmf_11_6_8 {lam : ℂ} (hl : lam ≠ 0) : struveCk lam 0 = 1 ∧ struveCk lam 1 = 2 * lam ^ (-2 : ℤ) ∧
    struveCk lam 2 = 6 * lam ^ (-4 : ℤ) - 1 / 2 * lam ^ (-2 : ℤ) ∧ struveCk lam 3 = 20 * lam ^ (-6 : ℤ) - 4 * lam ^ (-4 : ℤ) ∧
    struveCk lam 4 = 70 * lam ^ (-8 : ℤ) - 45 / 2 * lam ^ (-6 : ℤ) + 3 / 8 * lam ^ (-4 : ℤ) := by
  obtain ⟨h1, h2, h3⟩ := struveNP_explicit lam
  have e4 : (struveNP 1 lam 4).eval 0 = 9 * lam ^ 4 - 540 * lam ^ 2 + 1680 := by
    rw [eval_zero_struveNP_succ, h3]
    simp only [derivative_sub, derivative_add, derivative_mul, derivative_C, derivative_X, derivative_X_pow, eval_add, eval_sub, eval_mul, eval_C, eval_X,
      eval_pow, eval_one, eval_zero, Nat.cast_ofNat]
    norm_num; ring
  have z : ∀ n : ℕ, lam ^ (-(n : ℤ)) = (lam ^ n)⁻¹ := fun n => by rw [zpow_neg, zpow_natCast]
  have z2 := z 2; have z4 := z 4; have z6 := z 6; have z8 := z 8
  push_cast at z2 z4 z6 z8
  rw [z2, z4, z6, z8]
  refine ⟨by simp [struveCk, struveNP], ?_, ?_, ?_, ?_⟩
  · rw [struveCk, h1]; simp; ring
  · rw [struveCk, h2]; simp [Nat.factorial]; field_simp; ring
  · rw [struveCk, h3]; simp [Nat.factorial]; field_simp; ring
  · rw [struveCk, e4]; simp only [Nat.factorial]; push_cast; field_simp; ring

/-- `N_k` for `σ = 1`, `iλ` at `τ` is `(−1)^k` times `N_k` for `σ = −1`, `λ` at `iτ`. -/
theorem struveNP_neg (lam : ℂ) (k : ℕ) : struveNP 1 (I * lam) k = (-1) ^ k * (struveNP (-1) lam k).comp (C I * X) := by
  have hI : (C I : ℂ[X]) * C I = -1 := by rw [← C_mul, I_mul_I, map_neg, map_one]
  induction k with
  | zero => simp [struveNP]
  | succ k ih =>
    rw [struveNP, ih, struveNP]
    have hd : derivative ((-1) ^ k * (struveNP (-1) lam k).comp (C I * X)) = (-1) ^ k * (C I * (derivative (struveNP (-1) lam k)).comp (C I * X)) := by
      rw [show ((-1 : ℂ[X]) ^ k) = C ((-1) ^ k) by simp, derivative_C_mul, derivative_comp]
      simp only [derivative_mul, derivative_C, derivative_X, zero_mul, zero_add, mul_one]
    rw [hd]
    simp only [struveWP, struveSP, mul_comp, add_comp, sub_comp, neg_comp, C_comp, X_comp, one_comp, pow_comp, map_mul, map_neg, map_one, map_add, map_natCast,
      map_ofNat, natCast_comp, ofNat_comp]
    generalize (derivative (struveNP (-1) lam k)).comp (C I * X) = D
    generalize (struveNP (-1) lam k).comp (C I * X) = N
    rw [pow_succ (-1 : ℂ[X]) k]
    generalize (-1 : ℂ[X]) ^ k = e
    generalize (C lam : ℂ[X]) = L
    generalize (C I : ℂ[X]) = i at *
    generalize (k : ℂ[X]) = κ
    have h3 : i ^ 2 = -1 := by rw [sq, hI]
    have h4 : i ^ 3 = -i := by rw [pow_succ, h3]; ring
    have h5 : i ^ 4 = 1 := by rw [show 4 = 2 + 2 from rfl, pow_add, h3]; ring
    ring_nf
    simp only [h3, h4, h5]
    ring

theorem struveCk_I_mul (lam : ℂ) (k : ℕ) : (k ! : ℂ) * struveCk (I * lam) k = (struveNP (-1) lam k).eval 0 / lam ^ (2 * k) := by
  have hk : ((k ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h1 : ((-1 : ℂ) ^ k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : (I * lam) ^ (2 * k) = (-1) ^ k * lam ^ (2 * k) := by rw [mul_pow, pow_mul, I_sq]
  rw [struveCk, struveNP_neg, h2]
  simp only [eval_mul, eval_pow, eval_neg, eval_one, eval_comp, eval_C, eval_X, mul_zero]
  field_simp

end Poly

/-! ### Integration by parts -/

/-- `e^{−λνt}s^{ν−½}N_k(t)/w^{2k}`, `s = 1 + σt²`, `w = λs − 2σt`. -/
noncomputable def struveLapF (σ lam : ℝ) (ν : ℂ) (k : ℕ) (t : ℝ) : ℂ :=
  cexp (-(lam * ν * t)) * ((1 + σ * t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * ((struveNP σ lam k).eval (t : ℂ) / ((lam * (1 + σ * t ^ 2) - 2 * σ * t : ℝ) : ℂ) ^ (2 * k))

/-- `−ν^{−1}e^{−λνt}s^{ν+½}N_k(t)/w^{2k+1}`. -/
noncomputable def struveLapG (σ lam : ℝ) (ν : ℂ) (k : ℕ) (t : ℝ) : ℂ :=
  -(1 / ν * (cexp (-(lam * ν * t)) * ((1 + σ * t ^ 2 : ℝ) : ℂ) ^ (ν + 1 / 2) *
    ((struveNP σ lam k).eval (t : ℂ) / ((lam * (1 + σ * t ^ 2) - 2 * σ * t : ℝ) : ℂ) ^ (2 * k + 1))))

theorem hasDerivAt_struveLapG {σ lam : ℝ} {ν : ℂ} (hν : ν ≠ 0) (k : ℕ) {t : ℝ} (hs : 0 < 1 + σ * t ^ 2) (hw : 0 < lam * (1 + σ * t ^ 2) - 2 * σ * t) :
    HasDerivAt (struveLapG σ lam ν k) (struveLapF σ lam ν k t - 1 / ν * struveLapF σ lam ν (k + 1) t) t := by
  have hs0 : ((1 + σ * t ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hw0 : ((lam * (1 + σ * t ^ 2) - 2 * σ * t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hw.ne'
  have d1 : HasDerivAt (fun t : ℝ => cexp (-(lam * ν * t))) (cexp (-(lam * ν * t)) * (-(lam * ν))) t := by
    have h : HasDerivAt (fun t : ℝ => -((lam : ℂ) * ν * t)) (-(lam * ν)) t := by
      have h1 := (((hasDerivAt_id t).ofReal_comp).const_mul ((lam : ℂ) * ν)).neg
      rw [ofReal_one, mul_one] at h1; exact h1
    exact h.cexp
  have ds : HasDerivAt (fun t : ℝ => ((1 + σ * t ^ 2 : ℝ) : ℂ)) (2 * σ * t) t := by
    refine ((((hasDerivAt_pow 2 t).const_mul σ).const_add 1).ofReal_comp).congr_deriv ?_
    push_cast; ring
  have d2 : HasDerivAt (fun t : ℝ => ((1 + σ * t ^ 2 : ℝ) : ℂ) ^ (ν + 1 / 2)) ((ν + 1 / 2) * ((1 + σ * t ^ 2 : ℝ) : ℂ) ^ (ν + 1 / 2 - 1) * (2 * σ * t)) t := by
    have h := ((hasDerivAt_id ((1 + σ * t ^ 2 : ℝ) : ℂ)).cpow_const (c := ν + 1 / 2) (ofReal_mem_slitPlane hs)).comp t ds
    refine h.congr_deriv ?_
    simp only [id]; ring
  have d3 : HasDerivAt (fun t : ℝ => (struveNP σ lam k).eval (t : ℂ)) ((Polynomial.derivative (struveNP σ lam k)).eval (t : ℂ)) t :=
    ((struveNP σ lam k).hasDerivAt (t : ℂ)).comp_ofReal
  have dw : HasDerivAt (fun t : ℝ => ((lam * (1 + σ * t ^ 2) - 2 * σ * t : ℝ) : ℂ)) (2 * σ * lam * t - 2 * σ) t := by
    refine (((((((hasDerivAt_pow 2 t).const_mul σ).const_add 1).const_mul lam).sub ((hasDerivAt_id t).const_mul (2 * σ)))).ofReal_comp).congr_deriv ?_
    push_cast; ring
  have h := (((d1.mul d2).mul (d3.div (dw.pow (2 * k + 1)) (pow_ne_zero _ hw0))).const_mul (1 / ν)).neg
  refine h.congr_deriv ?_
  have p1 : ((1 + σ * t ^ 2 : ℝ) : ℂ) ^ (ν + 1 / 2) = ((1 + σ * t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * ((1 + σ * t ^ 2 : ℝ) : ℂ) := by
    rw [show ν + 1 / 2 = ν - 1 / 2 + 1 by ring, cpow_add _ _ hs0, cpow_one]
  have eN : (struveNP (σ : ℂ) lam (k + 1)).eval (t : ℂ) =
      ((Polynomial.derivative (struveNP σ lam k)).eval (t : ℂ) * ((1 + σ * t ^ 2 : ℝ) : ℂ) + σ * t * (struveNP σ lam k).eval (t : ℂ)) *
        ((lam * (1 + σ * t ^ 2) - 2 * σ * t : ℝ) : ℂ) -
      (2 * k + 1) * (struveNP σ lam k).eval (t : ℂ) * ((1 + σ * t ^ 2 : ℝ) : ℂ) * (2 * σ * lam * t - 2 * σ) := by
    simp only [struveNP, struveWP, struveSP, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, Polynomial.eval_one]
    push_cast; ring
  simp only [struveLapF, Pi.div_apply, Pi.pow_apply, Pi.mul_apply]
  rw [show ν + 1 / 2 - 1 = ν - 1 / 2 by ring, p1, eN, show 2 * k + 1 - 1 = 2 * k by omega, show 2 * (k + 1) = 2 * k + 1 + 1 by ring, pow_succ _ (2 * k + 1),
    pow_succ _ (2 * k)]
  have ew : ((lam * (1 + σ * t ^ 2) - 2 * σ * t : ℝ) : ℂ) = lam * ((1 + σ * t ^ 2 : ℝ) : ℂ) - 2 * σ * t := by push_cast; ring
  generalize hW : ((lam * (1 + σ * t ^ 2) - 2 * σ * t : ℝ) : ℂ) = W at *
  generalize ((1 + σ * t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) = q
  generalize ((1 + σ * t ^ 2 : ℝ) : ℂ) = s at *
  generalize cexp (-(lam * ν * t)) = E
  generalize (struveNP σ lam k).eval (t : ℂ) = N
  generalize (Polynomial.derivative (struveNP σ lam k)).eval (t : ℂ) = N'
  have hWk : W ^ (2 * k) ≠ 0 := pow_ne_zero _ hw0
  generalize W ^ (2 * k) = Wk at *
  push_cast
  field_simp
  rw [ew]
  ring

/-- `N_k(0)/(λ^{2k+1}ν^{k+1})`. -/
theorem struveLapG_zero (σ lam : ℝ) (ν : ℂ) (k : ℕ) : struveLapG σ lam ν k 0 = -(1 / ν * ((struveNP σ lam k).eval 0 / (lam : ℂ) ^ (2 * k + 1))) := by
  simp [struveLapG]

/-- Iterating `I_k = N_k(0)/(λ^{2k+1}ν) + ν^{−1}I_{k+1}`. -/
theorem laplace_iterate {ν : ℂ} (hν : ν ≠ 0) {J a : ℕ → ℂ} (h : ∀ k, J k = 1 / ν * a k + 1 / ν * J (k + 1)) (n : ℕ) :
    J 0 = ∑ k ∈ Finset.range n, a k / ν ^ (k + 1) + J n / ν ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, Finset.sum_range_succ, h n, pow_succ]; field_simp; ring

/-- The conclusion for `C(ν)·J₀`. -/
theorem laplace_conclude {lam : ℝ} (hl : 0 < lam) {ν : ℂ} (hν : ν ≠ 0) {J b : ℕ → ℂ} {P K : ℂ}
    (h : ∀ k, J k = 1 / ν * (b k / (lam : ℂ) ^ (2 * k + 1)) + 1 / ν * J (k + 1)) (hK : K = P * (lam * ν) * J 0) (n : ℕ) :
    K - P * ∑ k ∈ Finset.range n, b k / (lam : ℂ) ^ (2 * k) / ν ^ k = P * (lam * ν) * (J n / ν ^ n) := by
  have hl0 : (lam : ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'
  rw [hK, laplace_iterate hν h n, mul_add, Finset.mul_sum, Finset.mul_sum]
  have e : ∀ k ∈ Finset.range n, P * (lam * ν) * (b k / (lam : ℂ) ^ (2 * k + 1) / ν ^ (k + 1)) = P * (b k / (lam : ℂ) ^ (2 * k) / ν ^ k) := fun k _ => by
    rw [pow_succ, pow_succ]; field_simp
  rw [Finset.sum_congr rfl e, add_sub_cancel_left]

/-- The prefactor `(½λν)^{ν−1}/(√πΓ(ν+½))`. -/
noncomputable def struveLargeP (lam : ℝ) (ν : ℂ) : ℂ := (1 / 2 * (lam * ν)) ^ (ν - 1) / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2))

theorem struveLargeP_eq {lam : ℝ} (hl : 0 < lam) {ν : ℂ} (hν : ν ≠ 0) :
    2 * (1 / 2 * (lam * ν)) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) = struveLargeP lam ν * (lam * ν) := by
  have hq : 1 / 2 * ((lam : ℂ) * ν) ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero (ofReal_ne_zero.2 hl.ne') hν)
  have h : (1 / 2 * ((lam : ℂ) * ν)) ^ ν = (1 / 2 * (lam * ν)) ^ (ν - 1) * (1 / 2 * (lam * ν)) := by
    nth_rewrite 3 [← cpow_one (1 / 2 * ((lam : ℂ) * ν))]
    rw [← cpow_add _ _ hq, sub_add_cancel]
  rw [struveLargeP, h]; ring

/-- `|ν|sin δ ≤ ℜν` in `|ph ν| ≤ ½π − δ`; `ν` large. -/
theorem order_re_facts {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) {ν : ℂ} (h : |arg ν| ≤ π / 2 - δ) (hR : 1 / Real.sin δ ≤ ‖ν‖) :
    ν ≠ 0 ∧ 1 ≤ ν.re ∧ Real.sin δ * ‖ν‖ ≤ ν.re := by
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  have h1 := re_ge_of_mem_watsonSector hδ.le (show ν ∈ watsonSector δ from h)
  have h2 : 1 ≤ Real.sin δ * ‖ν‖ := by rw [div_le_iff₀ hs] at hR; linarith
  refine ⟨fun h0 => ?_, h2.trans h1, h1⟩
  rw [h0, norm_zero, mul_zero] at h2; linarith

theorem exists_poly_bound (P : Polynomial ℂ) {m : ℕ} (hP : P.natDegree ≤ 2 * m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ‖P.eval (t : ℂ)‖ ≤ C * (1 + t ^ 2) ^ m := by
  refine ⟨∑ i ∈ Finset.range (2 * m + 1), ‖P.coeff i‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun t ht => ?_⟩
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg ht]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hi' : i ≤ 2 * m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 : t ^ i ≤ max 1 t ^ (2 * m) := (pow_le_pow_left₀ ht (le_max_right 1 t) i).trans (pow_le_pow_right₀ (le_max_left 1 t) hi')
  refine h1.trans ?_
  rw [pow_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  rcases max_cases 1 t with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [sq_nonneg t]

/-! ### 11.6.6 -/

theorem one_add_sq_le_exp {t : ℝ} (ht : 0 ≤ t) : 1 + t ^ 2 ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg ht 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.factorial] at h
  nlinarith [mul_nonneg ht (sq_nonneg (t - 3 / 2))]

theorem w_one_ge (lam t : ℝ) : (lam - 1) * (1 + t ^ 2) ≤ lam * (1 + 1 * t ^ 2) - 2 * 1 * t := by nlinarith [sq_nonneg (t - 1)]

theorem exists_struveLapF_bound {lam : ℝ} (hl : 1 < lam) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : ℂ, 0 < ν.re → ∀ t : ℝ, 0 ≤ t →
    ‖struveLapF 1 lam ν k t‖ ≤ C * Real.exp (-((lam - 1) * ν.re * t)) ∧ ‖struveLapG 1 lam ν k t‖ ≤ ‖1 / ν‖ * C * Real.exp (-((lam - 1) * ν.re * t)) := by
  have hl1 : 0 < lam - 1 := by linarith
  obtain ⟨C, hC, hP⟩ := exists_poly_bound (struveNP ((1 : ℝ) : ℂ) lam k) (m := 2 * k) (by have := natDegree_struveNP_le ((1 : ℝ) : ℂ) lam k; omega)
  set C₁ := C / (lam - 1) ^ (2 * k)
  set C₂ := C / (lam - 1) ^ (2 * k + 1)
  refine ⟨max C₁ C₂, le_max_of_le_left (by positivity), fun ν hν t ht => ?_⟩
  have hs : 0 < 1 + 1 * t ^ 2 := by positivity
  have hs' : 1 + 1 * t ^ 2 = 1 + t ^ 2 := by ring
  have hwp : 0 < (lam - 1) * (1 + t ^ 2) := by positivity
  have hwn : ‖((lam * (1 + 1 * t ^ 2) - 2 * 1 * t : ℝ) : ℂ)‖ = lam * (1 + 1 * t ^ 2) - 2 * 1 * t := by
    rw [norm_real, Real.norm_of_nonneg (hwp.le.trans (w_one_ge lam t))]
  have hE : ‖cexp (-(lam * ν * t))‖ * (1 + 1 * t ^ 2) ^ ν.re ≤ Real.exp (-((lam - 1) * ν.re * t)) := by
    have h1 : (1 + 1 * t ^ 2) ^ ν.re ≤ Real.exp (ν.re * t) := by
      rw [hs', mul_comm, Real.exp_mul]
      exact Real.rpow_le_rpow (by positivity) (one_add_sq_le_exp ht) hν.le
    rw [Complex.norm_exp, show (-((lam : ℂ) * ν * t)).re = -(lam * ν.re * t) by simp]
    calc _ ≤ Real.exp (-(lam * ν.re * t)) * Real.exp (ν.re * t) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hQ : ∀ j : ℕ, 2 * k ≤ j → ‖(struveNP ((1 : ℝ) : ℂ) lam k).eval (t : ℂ) / ((lam * (1 + 1 * t ^ 2) - 2 * 1 * t : ℝ) : ℂ) ^ j‖ ≤
      C / (lam - 1) ^ j * ((1 + t ^ 2) ^ (j - 2 * k))⁻¹ := fun j hj => by
    rw [norm_div, norm_pow, hwn]
    calc _ ≤ C * (1 + t ^ 2) ^ (2 * k) / ((lam - 1) * (1 + t ^ 2)) ^ j :=
          div_le_div₀ (by positivity) (hP t ht) (by positivity) (pow_le_pow_left₀ hwp.le (w_one_ge lam t) j)
      _ = _ := by
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
        rw [mul_pow, pow_add (1 + t ^ 2), Nat.add_sub_cancel_left]; field_simp
  have hr1 : (ν - 1 / 2).re = ν.re - 1 / 2 := by simp
  have hr2 : (ν + 1 / 2).re = ν.re + 1 / 2 := by simp
  have hsq : ∀ r : ℝ, r ≤ 0 → (1 + 1 * t ^ 2) ^ r ≤ 1 := fun r hr => Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg t]) hr
  constructor
  · rw [struveLapF, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hs, hr1, sub_eq_add_neg, Real.rpow_add hs]
    have h1 := hQ (2 * k) le_rfl
    rw [Nat.sub_self, pow_zero, inv_one, mul_one (C / (lam - 1) ^ (2 * k))] at h1
    have hQn := norm_nonneg ((struveNP ((1 : ℝ) : ℂ) lam k).eval (t : ℂ) / ((lam * (1 + 1 * t ^ 2) - 2 * 1 * t : ℝ) : ℂ) ^ (2 * k))
    generalize ‖(struveNP ((1 : ℝ) : ℂ) lam k).eval (t : ℂ) / ((lam * (1 + 1 * t ^ 2) - 2 * 1 * t : ℝ) : ℂ) ^ (2 * k)‖ = Q at *
    have h3 : (1 + 1 * t ^ 2) ^ (-(1 / 2) : ℝ) ≤ 1 := hsq _ (by norm_num)
    have h4 : Q ≤ max C₁ C₂ := h1.trans (le_max_left _ _)
    have hQ0 : 0 ≤ max C₁ C₂ := le_max_of_le_left (by positivity)
    calc _ = ‖cexp (-(lam * ν * t))‖ * (1 + 1 * t ^ 2) ^ ν.re * ((1 + 1 * t ^ 2) ^ (-(1 / 2) : ℝ) * Q) := by ring
      _ ≤ Real.exp (-((lam - 1) * ν.re * t)) * ((1 + 1 * t ^ 2) ^ (-(1 / 2) : ℝ) * max C₁ C₂) := by gcongr
      _ ≤ Real.exp (-((lam - 1) * ν.re * t)) * (1 * max C₁ C₂) := by gcongr
      _ = _ := by ring
  · rw [struveLapG, norm_neg, norm_mul, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hs, hr2, Real.rpow_add hs]
    have h1 := hQ (2 * k + 1) (by omega)
    rw [Nat.add_sub_cancel_left, pow_one, ← hs'] at h1
    generalize ‖(struveNP ((1 : ℝ) : ℂ) lam k).eval (t : ℂ) / ((lam * (1 + 1 * t ^ 2) - 2 * 1 * t : ℝ) : ℂ) ^ (2 * k + 1)‖ = Q at *
    have h2 : (1 + 1 * t ^ 2) ^ (1 / 2 : ℝ) * (1 + 1 * t ^ 2)⁻¹ ≤ 1 := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hs]; exact hsq _ (by norm_num)
    have h4 : C₂ ≤ max C₁ C₂ := le_max_right _ _
    have hC2 : 0 ≤ C₂ := by positivity
    have h5 : (1 + 1 * t ^ 2) ^ (1 / 2 : ℝ) * Q ≤ max C₁ C₂ := by
      calc _ ≤ (1 + 1 * t ^ 2) ^ (1 / 2 : ℝ) * (C₂ * (1 + 1 * t ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = C₂ * ((1 + 1 * t ^ 2) ^ (1 / 2 : ℝ) * (1 + 1 * t ^ 2)⁻¹) := by ring
        _ ≤ C₂ * 1 := mul_le_mul_of_nonneg_left h2 hC2
        _ ≤ _ := by rw [mul_one]; exact h4
    calc _ = ‖1 / ν‖ * (‖cexp (-(lam * ν * t))‖ * (1 + 1 * t ^ 2) ^ ν.re * ((1 + 1 * t ^ 2) ^ (1 / 2 : ℝ) * Q)) := by ring
      _ ≤ ‖1 / ν‖ * (Real.exp (-((lam - 1) * ν.re * t)) * max C₁ C₂) := by
          have hQ0 : 0 ≤ max C₁ C₂ := hC2.trans h4
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans (mul_le_mul_of_nonneg_right hE hQ0)
      _ = _ := by ring

theorem continuous_struveLapF_one {lam : ℝ} (hl : 1 < lam) (ν : ℂ) (k : ℕ) : Continuous (struveLapF 1 lam ν k) := by
  unfold struveLapF
  refine ((by fun_prop : Continuous fun t : ℝ => cexp (-(lam * ν * t))).mul ?_).mul (Continuous.div ?_ (by fun_prop) fun t => ?_)
  · exact Continuous.cpow (by fun_prop) continuous_const fun t => ofReal_mem_slitPlane (show (0 : ℝ) < 1 + 1 * t ^ 2 by positivity)
  · exact (struveNP _ _ k).continuous.comp continuous_ofReal
  · refine pow_ne_zero _ (ofReal_ne_zero.2 (ne_of_gt (lt_of_lt_of_le ?_ (w_one_ge lam t))))
    have : 0 < lam - 1 := by linarith
    positivity

/-- **DLMF 11.6.6**: `𝐊_ν(λν) ∼ (½λν)^{ν−1}/(√πΓ(ν+½)) ∑_k k!c_k(λ)/ν^k`, `λ > 1` fixed, `|ph ν| ≤ ½π − δ`. -/
theorem dlmf_11_6_6 {lam : ℝ} (hl : 1 < lam) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (n : ℕ) : ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ →
    R ≤ ‖ν‖ → ‖struveK ν (lam * ν) - struveLargeP lam ν * ∑ k ∈ Finset.range n, (k ! : ℂ) * struveCk lam k / ν ^ k‖ ≤ C * ‖struveLargeP lam ν‖ / ‖ν‖ ^ n := by
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  have hl0 : 0 < lam := by linarith
  have hl1 : 0 < lam - 1 := by linarith
  choose C hC hb using exists_struveLapF_bound hl
  refine ⟨lam * (C n / ((lam - 1) * Real.sin δ)), 1 / Real.sin δ, by have := hC n; positivity, by positivity, fun ν ha hR => ?_⟩
  obtain ⟨hν, hν1, hνs⟩ := order_re_facts hδ hδ' ha hR
  have hre : 0 < ν.re := by linarith
  have hc : 0 < (lam - 1) * ν.re := by positivity
  have hexpI : IntegrableOn (fun t : ℝ => Real.exp (-((lam - 1) * ν.re * t))) (Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (a := -((lam - 1) * ν.re)) (by linarith) 0
  have hexp : ∫ t in Ioi (0 : ℝ), Real.exp (-((lam - 1) * ν.re * t)) = ((lam - 1) * ν.re)⁻¹ := by
    have h := integral_exp_mul_Ioi (a := -((lam - 1) * ν.re)) (by linarith) 0
    simp only [neg_mul, mul_zero, Real.exp_zero] at h
    rw [h]; field_simp
  have hI : ∀ k, IntegrableOn (struveLapF 1 lam ν k) (Ioi 0) := fun k => (hexpI.const_mul (C k)).mono' (continuous_struveLapF_one hl ν k).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => (hb k ν hre t (le_of_lt ht)).1))
  set J : ℕ → ℂ := fun k => ∫ t in Ioi (0 : ℝ), struveLapF 1 lam ν k t with hJ
  have hw : ∀ t : ℝ, 0 < lam * (1 + 1 * t ^ 2) - 2 * 1 * t := fun t => lt_of_lt_of_le (by positivity) (w_one_ge lam t)
  have hstep : ∀ k, J k = 1 / ν * ((struveNP ((1 : ℝ) : ℂ) lam k).eval 0 / (lam : ℂ) ^ (2 * k + 1)) + 1 / ν * J (k + 1) := fun k => by
    have hlim : Tendsto (struveLapG 1 lam ν k) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun t ht => (hb k ν hre t ht).2) ?_
      have h1 : Tendsto (fun t : ℝ => Real.exp (-((lam - 1) * ν.re * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
      simpa using h1.const_mul (‖1 / ν‖ * C k)
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun t _ => hasDerivAt_struveLapG hν k (by positivity) (hw t))
      ((hI k).sub ((hI (k + 1)).const_mul (1 / ν))) hlim
    rw [integral_sub (hI k) ((hI (k + 1)).const_mul _), integral_const_mul, struveLapG_zero] at h
    simp only [hJ]; linear_combination h
  have hK : struveK ν (lam * ν) = struveLargeP lam ν * (lam * ν) * J 0 := by
    rw [dlmf_11_5_2 ν (by simpa using mul_pos hl0 hre), struveLargeP_eq hl0 hν]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp [struveLapF, struveNP]
  have hsum : ∑ k ∈ Finset.range n, (k ! : ℂ) * struveCk lam k / ν ^ k =
      ∑ k ∈ Finset.range n, (struveNP ((1 : ℝ) : ℂ) lam k).eval 0 / (lam : ℂ) ^ (2 * k) / ν ^ k := Finset.sum_congr rfl fun k _ => by
    have hk : ((k ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have : (lam : ℂ) ^ (2 * k) ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 hl0.ne')
    rw [struveCk, ofReal_one]; field_simp
  rw [hsum, laplace_conclude hl0 hν hstep hK n]
  have hJn : ‖J n‖ ≤ C n * ((lam - 1) * ν.re)⁻¹ := by
    rw [← hexp, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hexpI.const_mul (C n)) ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun t ht => (hb n ν hre t (le_of_lt ht)).1))
  have hν0 : 0 < ‖ν‖ := norm_pos_iff.2 hν
  have hCn := hC n
  rw [norm_mul, norm_mul, norm_mul, norm_div, norm_pow, norm_real, Real.norm_of_nonneg hl0.le]
  calc _ ≤ ‖struveLargeP lam ν‖ * (lam * ‖ν‖) * (C n * ((lam - 1) * (Real.sin δ * ‖ν‖))⁻¹ / ‖ν‖ ^ n) := by
        gcongr
        exact hJn.trans (by gcongr)
    _ = _ := by field_simp

/-! ### 11.6.7 -/

/-- **DLMF 11.6.7**: `𝐌_ν(λν) ∼ −(½λν)^{ν−1}/(√πΓ(ν+½)) ∑_k k!c_k(iλ)/ν^k`, `λ > 0` fixed, `|ph ν| ≤ ½π − δ`. -/
theorem dlmf_11_6_7 {lam : ℝ} (hl : 0 < lam) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (n : ℕ) : ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ →
    R ≤ ‖ν‖ → ‖struveM ν (lam * ν) - -(struveLargeP lam ν * ∑ k ∈ Finset.range n, (k ! : ℂ) * struveCk (I * lam) k / ν ^ k)‖ ≤
      C * ‖struveLargeP lam ν‖ / ‖ν‖ ^ n := by
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  have hw : ∀ t ∈ Icc (0 : ℝ) 1, 0 < lam * (1 + -1 * t ^ 2) - 2 * -1 * t := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]; simpa using hl
    · have : 0 ≤ lam * (1 + -1 * t ^ 2) := mul_nonneg hl.le (by nlinarith [ht.1, ht.2])
      linarith
  -- the rational factors are bounded
  have hQc : ∀ j k : ℕ, ContinuousOn (fun t : ℝ => (struveNP ((-1 : ℝ) : ℂ) lam k).eval (t : ℂ) / ((lam * (1 + -1 * t ^ 2) - 2 * -1 * t : ℝ) : ℂ) ^ j) (Icc 0 1) :=
    fun j k => ((struveNP _ _ k).continuous.comp continuous_ofReal).continuousOn.div (by fun_prop) fun t ht => pow_ne_zero _ (ofReal_ne_zero.2 (hw t ht).ne')
  have hB : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(struveNP ((-1 : ℝ) : ℂ) lam k).eval (t : ℂ) / ((lam * (1 + -1 * t ^ 2) - 2 * -1 * t : ℝ) : ℂ) ^ (2 * k)‖ ≤ C := fun k => by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hQc (2 * k) k)
    exact ⟨max C 0, le_max_right _ _, fun t ht => (hC t ht).trans (le_max_left _ _)⟩
  choose C hC hb using hB
  refine ⟨lam * (C n / (lam * Real.sin δ)), 1 / Real.sin δ, by have := hC n; positivity, by positivity, fun ν ha hR => ?_⟩
  obtain ⟨hν, hν1, hνs⟩ := order_re_facts hδ hδ' ha hR
  have hre : 0 < ν.re := by linarith
  have hr1 : (ν - 1 / 2).re = ν.re - 1 / 2 := by simp
  have hr2 : (ν + 1 / 2).re = ν.re + 1 / 2 := by simp
  have hpc : ∀ w : ℂ, 0 < w.re → Continuous fun t : ℝ => ((1 + -1 * t ^ 2 : ℝ) : ℂ) ^ w := fun w hw0 =>
    (continuous_ofReal_cpow_const hw0).comp (by fun_prop : Continuous fun t : ℝ => 1 + -1 * t ^ 2)
  have hFc : ∀ k, ContinuousOn (struveLapF (-1) lam ν k) (Icc 0 1) := fun k =>
    ((by fun_prop : Continuous fun t : ℝ => cexp (-(lam * ν * t))).mul (hpc _ (by rw [hr1]; linarith))).continuousOn.mul (hQc (2 * k) k)
  have hGc : ∀ k, ContinuousOn (struveLapG (-1) lam ν k) (Icc 0 1) := fun k =>
    (continuousOn_const.mul (((by fun_prop : Continuous fun t : ℝ => cexp (-(lam * ν * t))).mul (hpc _ (by rw [hr2]; linarith))).continuousOn.mul (hQc (2 * k + 1) k))).neg
  have hI : ∀ k, IntervalIntegrable (struveLapF (-1) lam ν k) volume 0 1 := fun k => ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact hFc k)
  set J : ℕ → ℂ := fun k => ∫ t in (0 : ℝ)..1, struveLapF (-1) lam ν k t with hJ
  have hstep : ∀ k, J k = 1 / ν * ((struveNP ((-1 : ℝ) : ℂ) lam k).eval 0 / (lam : ℂ) ^ (2 * k + 1)) + 1 / ν * J (k + 1) := fun k => by
    have h1 : struveLapG (-1) lam ν k 1 = 0 := by
      have h0 : ν + 1 / 2 ≠ 0 := fun h => by rw [h, zero_re] at hr2; linarith
      rw [struveLapG, show (1 + -1 * (1 : ℝ) ^ 2 : ℝ) = 0 by norm_num, ofReal_zero, zero_cpow h0]; simp
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (hGc k) (fun t ht => hasDerivAt_struveLapG hν k (by nlinarith [ht.1, ht.2])
      (hw t ⟨ht.1.le, ht.2.le⟩)) ((hI k).sub ((hI (k + 1)).const_mul (1 / ν)))
    rw [intervalIntegral.integral_sub (hI k) ((hI (k + 1)).const_mul _), intervalIntegral.integral_const_mul, struveLapG_zero, h1] at h
    simp only [hJ]; linear_combination h
  have hz0 : (lam : ℂ) * ν ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hl.ne') hν
  have hM : -struveM ν (lam * ν) = struveLargeP lam ν * (lam * ν) * J 0 := by
    rw [dlmf_11_5_4 (by linarith) hz0, neg_neg, struveLargeP_eq hl hν]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp [struveLapF, struveNP, sub_eq_add_neg]
  have hsum : ∑ k ∈ Finset.range n, (k ! : ℂ) * struveCk (I * lam) k / ν ^ k =
      ∑ k ∈ Finset.range n, (struveNP ((-1 : ℝ) : ℂ) lam k).eval 0 / (lam : ℂ) ^ (2 * k) / ν ^ k := Finset.sum_congr rfl fun k _ => by
    rw [struveCk_I_mul, ofReal_neg, ofReal_one]
  rw [hsum, show ∀ a b : ℂ, a - -b = -(-a - b) from fun a b => by ring, norm_neg, laplace_conclude hl hν hstep hM n]
  have hc : 0 < lam * ν.re := by positivity
  have hJn : ‖J n‖ ≤ C n * (lam * ν.re)⁻¹ := by
    have hexp : ∫ t in (0 : ℝ)..1, Real.exp (-(lam * ν.re * t)) ≤ (lam * ν.re)⁻¹ := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => -(Real.exp (-(lam * ν.re * t)) / (lam * ν.re))) (Real.exp (-(lam * ν.re * t))) t := fun t _ => by
        have h1 : HasDerivAt (fun t : ℝ => -(lam * ν.re * t)) (-(lam * ν.re)) t := by
          have h := ((hasDerivAt_id t).const_mul (lam * ν.re)).neg
          rw [mul_one] at h; exact h
        refine ((h1.exp.div_const (lam * ν.re)).neg).congr_deriv ?_
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _), mul_zero, neg_zero, Real.exp_zero]
      have : 0 < Real.exp (-(lam * ν.re * 1)) / (lam * ν.re) := by positivity
      rw [inv_eq_one_div]; linarith
    refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one (g := fun t => C n * Real.exp (-(lam * ν.re * t))) (Eventually.of_forall fun t ht => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)).trans ?_
    · have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have hs0 : 0 ≤ 1 + -1 * t ^ 2 := by nlinarith [ht.1, ht.2]
      rw [struveLapF, norm_mul, norm_mul, Complex.norm_exp, show (-((lam : ℂ) * ν * t)).re = -(lam * ν.re * t) by simp,
        norm_cpow_eq_rpow_re_of_nonneg hs0 (by rw [hr1]; linarith), hr1]
      have h2 : (1 + -1 * t ^ 2) ^ (ν.re - 1 / 2) ≤ 1 := Real.rpow_le_one hs0 (by nlinarith [sq_nonneg t]) (by linarith)
      calc _ ≤ Real.exp (-(lam * ν.re * t)) * 1 * C n := by gcongr; exact hb n t ht'
        _ = _ := by ring
    · rw [intervalIntegral.integral_const_mul]; exact mul_le_mul_of_nonneg_left hexp (hC n)
  have hν0 : 0 < ‖ν‖ := norm_pos_iff.2 hν
  have hCn := hC n
  rw [norm_mul, norm_mul, norm_mul, norm_div, norm_pow, norm_real, Real.norm_of_nonneg hl.le]
  calc _ ≤ ‖struveLargeP lam ν‖ * (lam * ‖ν‖) * (C n * (lam * (Real.sin δ * ‖ν‖))⁻¹ / ‖ν‖ ^ n) := by
        gcongr
        exact hJn.trans (by gcongr)
    _ = _ := by field_simp

end Azurite.DLMF
