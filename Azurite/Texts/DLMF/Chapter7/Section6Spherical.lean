/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section6
public import Azurite.Texts.DLMF.Chapter10.Section47Rec
public import Mathlib.RingTheory.Polynomial.Chebyshev

@[expose] public section

/-!
# DLMF §7.6(ii): expansions of `erf`, `C`, `S` in series of spherical Bessel functions

**7.6.8–7.6.11**, for all complex `z` (and `a`). With `u = cz²` the recurrence relations give
`d/dz(z𝗃_n(u)) = u(𝗃_{n−1}(u) − 𝗃_{n+1}(u))` and `d/dz(z𝗂⁽¹⁾_n(u)) = u(𝗂⁽¹⁾_{n−1}(u) + 𝗂⁽¹⁾_{n+1}(u))`, so the derivatives of
the partial sums telescope. For 7.6.9 the variable is `a`: `T′_{2n+1} = (2n + 1)U_{2n}` and
`U_{n+2} − U_n = 2T_{n+2}` make the derivative telescope. Then `hasSum_of_telescope`.
-/

open Complex Filter Topology
open scoped Real Nat

namespace Azurite.DLMF

/-! ### `z𝗃_n(cz²)`, `z𝗂⁽¹⁾_n(cz²)` -/

theorem hasDerivAt_const_mul_sq (c z : ℂ) : HasDerivAt (fun z : ℂ => c * z ^ 2) (2 * c * z) z :=
  ((hasDerivAt_pow 2 z).const_mul c).congr_deriv (by push_cast; ring)

theorem hasDerivAt_mul_sphJ_zero_sq (c z : ℂ) : HasDerivAt (fun z => z * sphJ 0 (c * z ^ 2))
    (Complex.cos (c * z ^ 2) - c * z ^ 2 * sphJ 1 (c * z ^ 2)) z := by
  have h := (hasDerivAt_id z).mul ((hasDerivAt_sphJ_zero (c * z ^ 2)).comp z (hasDerivAt_const_mul_sq c z))
  refine h.congr_deriv ?_
  simp only [Function.comp, id]
  linear_combination -mul_sphJ_one (c * z ^ 2)

theorem hasDerivAt_mul_sphJ_succ_sq (n : ℕ) (c z : ℂ) : HasDerivAt (fun z => z * sphJ (n + 1) (c * z ^ 2))
    (c * z ^ 2 * (sphJ n (c * z ^ 2) - sphJ (n + 2) (c * z ^ 2))) z := by
  have h := (hasDerivAt_id z).mul ((hasDerivAt_sphJ_succ n (c * z ^ 2)).comp z (hasDerivAt_const_mul_sq c z))
  refine h.congr_deriv ?_
  have h3 : (2 * n + 3 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * n + 2))
  have hr := sphJ_rec n (c * z ^ 2)
  simp only [Function.comp, id]
  refine mul_left_cancel₀ h3 ?_
  field_simp
  linear_combination hr

theorem hasDerivAt_mul_sphI1_zero_sq (c z : ℂ) : HasDerivAt (fun z => z * sphI1 0 (c * z ^ 2))
    (Complex.cosh (c * z ^ 2) + c * z ^ 2 * sphI1 1 (c * z ^ 2)) z := by
  have h := (hasDerivAt_id z).mul ((hasDerivAt_sphI1_zero (c * z ^ 2)).comp z (hasDerivAt_const_mul_sq c z))
  refine h.congr_deriv ?_
  simp only [Function.comp, id]
  linear_combination mul_sphI1_one (c * z ^ 2)

theorem hasDerivAt_mul_sphI1_succ_sq (n : ℕ) (c z : ℂ) : HasDerivAt (fun z => z * sphI1 (n + 1) (c * z ^ 2))
    (c * z ^ 2 * (sphI1 n (c * z ^ 2) + sphI1 (n + 2) (c * z ^ 2))) z := by
  have h := (hasDerivAt_id z).mul ((hasDerivAt_sphI1_succ n (c * z ^ 2)).comp z (hasDerivAt_const_mul_sq c z))
  refine h.congr_deriv ?_
  have h3 : (2 * n + 3 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * n + 2))
  have hr := sphI1_rec n (c * z ^ 2)
  simp only [Function.comp, id]
  refine mul_left_cancel₀ h3 ?_
  field_simp
  linear_combination hr

theorem norm_const_mul_sq_le (c : ℂ) {R : ℝ} {w : ℂ} (hw : ‖w‖ ≤ R) : ‖c * w ^ 2‖ ≤ ‖c‖ * R ^ 2 := by
  rw [norm_mul, norm_pow]; gcongr

/-- `𝗃_n(cw²)` is small. -/
theorem sphSmall_sphJ_sq (R : ℝ) (c : ℂ) : SphSmall R fun n w => sphJ n (c * w ^ 2) :=
  (sphSmall_sphJ (‖c‖ * R ^ 2)).comp fun _ hw => norm_const_mul_sq_le c hw

theorem sphSmall_sphI1_sq (R : ℝ) (c : ℂ) : SphSmall R fun n w => sphI1 n (c * w ^ 2) :=
  (sphSmall_sphI1 (‖c‖ * R ^ 2)).comp fun _ hw => norm_const_mul_sq_le c hw

/-! ### Fresnel integrals -/

/-- **DLMF 7.6.10**: `C(z) = z∑_{n=0}^∞ 𝗃_{2n}(½πz²)`. -/
theorem dlmf_7_6_10 (z : ℂ) : HasSum (fun n : ℕ => z * sphJ (2 * n) (π / 2 * z ^ 2)) (fresnelC z) := by
  refine hasSum_of_telescope (R := ‖z‖) (t := fun n w => w * sphJ (2 * n) (π / 2 * w ^ 2))
    (r := fun N w => -(π / 2 * w ^ 2) * sphJ (2 * N + 1) (π / 2 * w ^ 2)) (fun N => by simp [fresnelC])
    (fun N w => ?_) hasDerivAt_fresnelC ?_ ?_ le_rfl
  · induction N with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, mul_zero]
      exact (hasDerivAt_mul_sphJ_zero_sq (π / 2) w).congr_deriv (by ring)
    | succ N ih =>
      simp only [Finset.sum_range_succ _ (N + 1)]
      exact (ih.add (hasDerivAt_mul_sphJ_succ_sq (2 * N + 1) (π / 2) w)).congr_deriv (by
        rw [show 2 * N + 1 + 2 = 2 * (N + 1) + 1 by ring]; ring)
  · exact ((sphSmall_sphJ_sq ‖z‖ (π / 2)).shift.double).const_mul (f := fun w => -(π / 2 * w ^ 2)) (by fun_prop)
  · exact (sphSmall_sphJ_sq ‖z‖ (π / 2)).double.const_mul continuous_id

/-- **DLMF 7.6.11**: `S(z) = z∑_{n=0}^∞ 𝗃_{2n+1}(½πz²)`. -/
theorem dlmf_7_6_11 (z : ℂ) : HasSum (fun n : ℕ => z * sphJ (2 * n + 1) (π / 2 * z ^ 2)) (fresnelS z) := by
  refine hasSum_of_telescope (R := ‖z‖) (t := fun n w => w * sphJ (2 * n + 1) (π / 2 * w ^ 2))
    (r := fun N w => -(π / 2 * w ^ 2) * sphJ (2 * N + 2) (π / 2 * w ^ 2)) (fun N => by simp [fresnelS])
    (fun N w => ?_) hasDerivAt_fresnelS ?_ ?_ le_rfl
  · induction N with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, mul_zero]
      exact (hasDerivAt_mul_sphJ_succ_sq 0 (π / 2) w).congr_deriv (by rw [← mul_sphJ_zero]; ring)
    | succ N ih =>
      simp only [Finset.sum_range_succ _ (N + 1)]
      exact (ih.add (hasDerivAt_mul_sphJ_succ_sq (2 * N + 2) (π / 2) w)).congr_deriv (by
        rw [show 2 * N + 2 + 2 = 2 * (N + 1) + 2 by ring]; ring)
  · exact ((sphSmall_sphJ_sq ‖z‖ (π / 2)).shift.shift.double).const_mul (f := fun w => -(π / 2 * w ^ 2)) (by fun_prop)
  · exact (sphSmall_sphJ_sq ‖z‖ (π / 2)).shift.double.const_mul continuous_id

/-! ### Error function -/

/-- **DLMF 7.6.8**: `erf z = (2z/√π)∑_{n=0}^∞ (−1)ⁿ(𝗂⁽¹⁾_{2n}(z²) − 𝗂⁽¹⁾_{2n+1}(z²))`. -/
theorem dlmf_7_6_8 (z : ℂ) : HasSum (fun n : ℕ => 2 * z / ((√π : ℝ) : ℂ) *
    ((-1) ^ n * (sphI1 (2 * n) (z ^ 2) - sphI1 (2 * n + 1) (z ^ 2)))) (erf z) := by
  have hF : ∀ w, HasDerivAt (fun w => ((√π : ℝ) : ℂ) / 2 * erf w) (cexp (-w ^ 2)) w := fun w => by
    have h2 : ((√π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
    exact ((hasDerivAt_erf w).const_mul (((√π : ℝ) : ℂ) / 2)).congr_deriv (by field_simp)
  have hsgn : SphGeom ‖z‖ fun n _ => (-1 : ℂ) ^ n := sphGeom_coef (C := 1) (K := 1) zero_le_one zero_le_one (by simp)
  have hs := sphSmall_sphI1_sq ‖z‖ 1
  have hneg : SphGeom ‖z‖ fun _ _ => (-1 : ℂ) := sphGeom_const continuous_const
  have h := hasSum_of_telescope (R := ‖z‖) (F := fun w => ((√π : ℝ) : ℂ) / 2 * erf w)
    (t := fun n w => (-1) ^ n * (w * sphI1 (2 * n) (1 * w ^ 2) - w * sphI1 (2 * n + 1) (1 * w ^ 2)))
    (r := fun N w => (-1) ^ N * (1 * w ^ 2 * (sphI1 (2 * N + 1) (1 * w ^ 2) + -1 * sphI1 (2 * N + 2) (1 * w ^ 2))))
    (fun N => by simp [erf_eq, erfPrim_zero]) (fun N w => ?_) hF ?_ ?_ (le_refl ‖z‖)
  · have h2 : ((√π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
    have e : 2 / ((√π : ℝ) : ℂ) * (((√π : ℝ) : ℂ) / 2 * erf z) = erf z := by field_simp
    rw [← e]
    exact (h.mul_left (2 / ((√π : ℝ) : ℂ))).congr_fun fun n => by rw [one_mul]; ring
  · induction N with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero, one_mul (_ - _)]
      refine ((hasDerivAt_mul_sphI1_zero_sq 1 w).sub (hasDerivAt_mul_sphI1_succ_sq 0 1 w)).congr_deriv ?_
      have h1 := mul_sphI1_zero (1 * w ^ 2)
      have h2 : cexp (-w ^ 2) = Complex.cosh (1 * w ^ 2) - Complex.sinh (1 * w ^ 2) := by
        rw [one_mul, Complex.cosh_sub_sinh]
      rw [h2, ← h1]; ring
    | succ N ih =>
      simp only [Finset.sum_range_succ _ (N + 1)]
      refine (ih.add (((hasDerivAt_mul_sphI1_succ_sq (2 * N + 1) 1 w).sub
        (hasDerivAt_mul_sphI1_succ_sq (2 * N + 2) 1 w)).const_mul ((-1) ^ (N + 1)))).congr_deriv ?_
      rw [show 2 * N + 1 + 2 = 2 * (N + 1) + 1 by ring, show 2 * N + 2 + 2 = 2 * (N + 1) + 2 by ring, pow_succ]
      ring
  · exact hsgn.mul_small ((hs.shift.double.add (hneg.mul_small hs.shift.shift.double)).const_mul
      (f := fun w => 1 * w ^ 2) (by fun_prop))
  · refine (hsgn.mul_small ((hs.double.const_mul continuous_id).add
      (hneg.mul_small (hs.shift.double.const_mul continuous_id)))).congr fun n w => ?_
    simp only [id]; ring

/-- A sequence with `p_{n+2} = 2ap_{n+1} − p_n`, `|p_0| ≤ 1`, `|p_1| ≤ K`, `K = 2R + 1`, `|a| ≤ R`, is `≤ Kⁿ`. -/
theorem norm_cheb_le {p : ℕ → ℂ} {a : ℂ} {R : ℝ} (ha : ‖a‖ ≤ R) (h0 : ‖p 0‖ ≤ 1) (h1 : ‖p 1‖ ≤ 2 * R + 1)
    (hr : ∀ n, p (n + 2) = 2 * a * p (n + 1) - p n) (n : ℕ) : ‖p n‖ ≤ (2 * R + 1) ^ n := by
  have hR : 0 ≤ R := (norm_nonneg a).trans ha
  suffices h : ‖p n‖ ≤ (2 * R + 1) ^ n ∧ ‖p (n + 1)‖ ≤ (2 * R + 1) ^ (n + 1) from h.1
  induction n with
  | zero => simpa using ⟨h0, h1⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [hr n]
    have h2 : ‖2 * a * p (n + 1)‖ ≤ 2 * R * (2 * R + 1) ^ (n + 1) := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      gcongr; exact ih.2
    calc ‖2 * a * p (n + 1) - p n‖ ≤ 2 * R * (2 * R + 1) ^ (n + 1) + (2 * R + 1) ^ n :=
          (norm_sub_le _ _).trans (add_le_add h2 ih.1)
      _ ≤ 2 * R * (2 * R + 1) ^ (n + 1) + (2 * R + 1) ^ (n + 1) := by
          gcongr
          exacts [by linarith, Nat.le_succ n]
      _ = _ := by ring

/-- `T_n(a)`, `U_n(a)`. -/
noncomputable def chebTv (n : ℕ) (a : ℂ) : ℂ := (Polynomial.Chebyshev.T ℂ n).eval a

@[inherit_doc chebTv] noncomputable def chebUv (n : ℕ) (a : ℂ) : ℂ := (Polynomial.Chebyshev.U ℂ n).eval a

theorem chebTv_rec (n : ℕ) (a : ℂ) : chebTv (n + 2) a = 2 * a * chebTv (n + 1) a - chebTv n a := by
  have h := congr_arg (Polynomial.eval a) (Polynomial.Chebyshev.T_add_two ℂ n)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat] at h
  simp only [chebTv]; push_cast; exact h

theorem chebUv_rec (n : ℕ) (a : ℂ) : chebUv (n + 2) a = 2 * a * chebUv (n + 1) a - chebUv n a := by
  have h := congr_arg (Polynomial.eval a) (Polynomial.Chebyshev.U_add_two ℂ n)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat] at h
  simp only [chebUv]; push_cast; exact h

theorem two_mul_chebTv (n : ℕ) (a : ℂ) : 2 * chebTv (n + 2) a = chebUv (n + 2) a - chebUv n a := by
  have h := congr_arg (Polynomial.eval a) (Polynomial.Chebyshev.two_mul_T_eq_U_sub_U ℂ n)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat] at h
  simp only [chebTv, chebUv]; push_cast; exact h

theorem hasDerivAt_chebTv (n : ℕ) (a : ℂ) : HasDerivAt (chebTv (n + 1)) ((n + 1) * chebUv n a) a := by
  have h := (Polynomial.Chebyshev.T ℂ ((n + 1 : ℕ) : ℤ)).hasDerivAt a
  rw [Polynomial.Chebyshev.T_derivative_eq_U] at h
  refine h.congr_deriv ?_
  simp [chebUv]

theorem sphGeom_cheb (R : ℝ) : SphGeom R chebTv ∧ SphGeom R chebUv := by
  have hK : 0 ≤ 2 * |R| + 1 := by positivity
  constructor
  · refine ⟨1, 2 * |R| + 1, zero_le_one, hK, fun n w hw => ?_⟩
    have hw' := hw.trans (le_abs_self R)
    rw [one_mul]
    refine norm_cheb_le (p := fun n => chebTv n w) hw' (by simp [chebTv]) ?_ (fun n => chebTv_rec n w) n
    simp only [chebTv, Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.eval_X]
    linarith [abs_nonneg R]
  · refine ⟨1, 2 * |R| + 1, zero_le_one, hK, fun n w hw => ?_⟩
    have hw' := hw.trans (le_abs_self R)
    rw [one_mul]
    refine norm_cheb_le (p := fun n => chebUv n w) hw' (by simp [chebUv]) ?_ (fun n => chebUv_rec n w) n
    simp only [chebUv, Nat.cast_one, Polynomial.Chebyshev.U_one, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, norm_mul, Complex.norm_ofNat]
    linarith [abs_nonneg R]

theorem SphGeom.shift {R : ℝ} {t : ℕ → ℂ → ℂ} (ht : SphGeom R t) : SphGeom R fun n w => t (n + 1) w := by
  obtain ⟨C, K, hC, hK, h⟩ := ht
  exact ⟨C * K, K, by positivity, hK, fun n w hw => (h _ w hw).trans_eq (by rw [pow_succ]; ring)⟩

theorem SphGeom.double {R : ℝ} {t : ℕ → ℂ → ℂ} (ht : SphGeom R t) : SphGeom R fun n w => t (2 * n) w := by
  obtain ⟨C, K, hC, hK, h⟩ := ht
  exact ⟨C, K ^ 2, hC, by positivity, fun n w hw => (h _ w hw).trans_eq (by rw [pow_mul])⟩

/-- `∑_{n ≤ N} (T′_{2n+1}(a) − 4waT_{2n+1}(a))𝗂⁽¹⁾_n(w) = e^{−w} − w(U_{2N}𝗂⁽¹⁾_{N+1} + U_{2N+2}𝗂⁽¹⁾_N)`. -/
theorem sum_cheb_sphI1 (a w : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), ((2 * n + 1) * chebUv (2 * n) a - 4 * w * a * chebTv (2 * n + 1) a) * sphI1 n w =
      cexp (-w) - w * (chebUv (2 * N) a * sphI1 (N + 1) w + chebUv (2 * N + 2) a * sphI1 N w) := by
  induction N with
  | zero =>
    have h1 := mul_sphI1_zero w
    have h2 := mul_sphI1_one w
    have hU := chebUv_rec 0 a
    have hU0 : chebUv 0 a = 1 := by simp [chebUv]
    have hU1 : chebUv 1 a = 2 * a := by simp [chebUv]
    have hT1 : chebTv 1 a = a := by simp [chebTv]
    rw [← Complex.cosh_sub_sinh]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, mul_zero, Nat.cast_zero] at hU ⊢
    rw [hU, hU0, hU1, hT1]
    linear_combination h2 - h1
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hr := sphI1_rec N w
    have h1 := two_mul_chebTv (2 * N) a
    have h2 := two_mul_chebTv (2 * N + 2) a
    have h3 := chebTv_rec (2 * N + 2) a
    rw [show 2 * (N + 1) = 2 * N + 2 by ring, show N + 1 + 1 = N + 2 by ring]
    push_cast
    linear_combination chebUv (2 * N + 2) a * hr - 2 * w * sphI1 (N + 1) w * h3 * (-1) -
      w * sphI1 (N + 1) w * h1 - w * sphI1 (N + 1) w * h2

/-- **DLMF 7.6.9**: `erf(az) = (2z/√π)e^{(½−a²)z²}∑_{n=0}^∞ T_{2n+1}(a)𝗂⁽¹⁾_n(½z²)`, all complex `a`, `z`
(DLMF: `−1 ≤ a ≤ 1`). -/
theorem dlmf_7_6_9 (a z : ℂ) : HasSum (fun n : ℕ => 2 * z / ((√π : ℝ) : ℂ) * cexp ((1 / 2 - a ^ 2) * z ^ 2) *
    ((Polynomial.Chebyshev.T ℂ (2 * n + 1)).eval a * sphI1 n (1 / 2 * z ^ 2))) (erf (a * z)) := by
  have h2 : ((√π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  set u := 1 / 2 * z ^ 2 with hu
  set E : ℂ → ℂ := fun b => z * cexp ((1 / 2 - b ^ 2) * z ^ 2) with hE
  have hEc : Continuous E := by fun_prop
  have hEd : ∀ b, HasDerivAt E (-(4 * u * b) * E b) b := fun b => by
    have h := ((((hasDerivAt_pow 2 b).const_sub (1 / 2)).mul_const (z ^ 2)).cexp).const_mul z
    exact h.congr_deriv (by simp only [hE, hu]; push_cast; ring)
  have hF : ∀ b, HasDerivAt (fun b => ((√π : ℝ) : ℂ) / 2 * erf (b * z)) (E b * cexp (-u)) b := fun b => by
    have h := ((hasDerivAt_erf (b * z)).comp b ((hasDerivAt_id b).mul_const z)).const_mul (((√π : ℝ) : ℂ) / 2)
    refine h.congr_deriv ?_
    have : cexp ((1 / 2 - b ^ 2) * z ^ 2) * cexp (-u) = cexp (-(b * z) ^ 2) := by
      rw [← Complex.exp_add]; congr 1; rw [hu]; ring
    simp only [hE]
    rw [mul_assoc z, this]; field_simp
  have hI : SphSmall ‖a‖ fun n _ => sphI1 n u := by
    obtain ⟨C, K, hC, hK, h⟩ := sphSmall_sphI1 ‖u‖
    exact ⟨C, K, hC, hK, fun n _ _ => h n u le_rfl⟩
  have hT := (sphGeom_cheb ‖a‖).1
  have hU := (sphGeom_cheb ‖a‖).2
  have h := hasSum_of_telescope (R := ‖a‖) (F := fun b => ((√π : ℝ) : ℂ) / 2 * erf (b * z))
    (t := fun n b => E b * (chebTv (2 * n + 1) b * sphI1 n u))
    (r := fun N b => E b * -u * (chebUv (2 * N) b * sphI1 (N + 1) u + chebUv (2 * N + 2) b * sphI1 N u))
    (fun N => ?_) (fun N b => ?_) hF ?_ ?_ (le_refl ‖a‖)
  · have e : 2 / ((√π : ℝ) : ℂ) * (((√π : ℝ) : ℂ) / 2 * erf (a * z)) = erf (a * z) := by field_simp
    rw [← e]
    exact (h.mul_left (2 / ((√π : ℝ) : ℂ))).congr_fun fun n => by simp only [hE, chebTv]; push_cast; ring
  · rw [zero_mul, show erf 0 = 0 by simp [erf_eq, erfPrim_zero], mul_zero]
    refine Finset.sum_eq_zero fun n _ => ?_
    have : chebTv (2 * n + 1) 0 = 0 := by
      rw [chebTv]; exact Polynomial.Chebyshev.T_eval_zero_of_odd ℂ ⟨n, by push_cast; ring⟩
    rw [this]; ring
  · have h1 : HasDerivAt (fun b => ∑ n ∈ Finset.range (N + 1), E b * (chebTv (2 * n + 1) b * sphI1 n u))
        (∑ n ∈ Finset.range (N + 1), E b * (((2 * n + 1) * chebUv (2 * n) b -
          4 * u * b * chebTv (2 * n + 1) b) * sphI1 n u)) b := by
      refine HasDerivAt.fun_sum fun n _ => ?_
      refine ((hEd b).mul ((hasDerivAt_chebTv (2 * n) b).mul_const (sphI1 n u))).congr_deriv ?_
      push_cast; ring
    refine h1.congr_deriv ?_
    rw [← Finset.mul_sum, sum_cheb_sphI1]; ring
  · exact ((hU.double.mul_small hI.shift).add (hU.shift.shift.double.mul_small hI)).const_mul
      (f := fun b => E b * -u) (by fun_prop)
  · exact (hT.shift.double.mul_small hI).const_mul hEc

end Azurite.DLMF
