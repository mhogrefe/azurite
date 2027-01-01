/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12TAsymp

@[expose] public section

/-!
# DLMF §8.12: `T(a, 0)` — exact formulas

* `saddleA_even`: `Γ(j + ½) a_{2j} = (2π)^{1/2} g_j/2` (5.11.4 and the reciprocal of Stirling's
  series).
* `saddleSum_two_mul`: the expansion of `Γ(z + 1, z)` (8.11.12, every order) split into its
  half-integer and integer powers of `z = e^w`.
* `incGammaQ_self_eq`: `Q(a, a) = (a G(ln a) − 1)/((2πa)^{1/2} Γ*(a))`, `G = saddleG`.
* `etaT_one`: `T(a, 0) = −Γ*(a)(1 + a G(ln a + πi))/(2πa)^{1/2} − i/2`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

theorem saddleA_even (j : ℕ) :
    saddleA (2 * j) = Real.sqrt (2 * π) / 2 * (BZ.stirlingCoeff j : ℝ) := by
  have h := (invStirlingC_eq j).symm.trans (invStirlingC_eq_alt j)
  rw [invStirlingA] at h
  have hpm : ((-1 : ℂ) ^ j) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h' : ((2 * saddleA (2 * j) / Real.sqrt (2 * π) : ℝ) : ℂ) = (BZ.stirlingCoeff j : ℂ) := by
    apply mul_left_cancel₀ hpm
    rw [← h]; push_cast; ring
  have h'' : 2 * saddleA (2 * j) / Real.sqrt (2 * π) = (BZ.stirlingCoeff j : ℝ) := by
    exact_mod_cast h'
  have hs : 0 < Real.sqrt (2 * π) := by positivity
  rw [← h'']; field_simp

theorem sum_range_even_odd_pair {M : Type*} [AddCommMonoid M] (f : ℕ → M) (J : ℕ) :
    ∑ s ∈ Finset.range (2 * J), f s = ∑ j ∈ Finset.range J, (f (2 * j) + f (2 * j + 1)) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [show 2 * (J + 1) = 2 * J + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

/-- The even and odd parts of the expansion of `Γ(z + 1, z) z^{−z−1} e^z`, `z = e^w`. -/
theorem saddleSum_two_mul (J : ℕ) (w : ℂ) :
    saddleSum (2 * J) w =
      cexp (-(w / 2)) * ((Real.sqrt (2 * π) / 2 : ℝ) : ℂ) *
        ∑ j ∈ Finset.range J, (BZ.stirlingCoeff j : ℂ) * cexp (-w) ^ j +
      cexp (-w) * ∑ j ∈ Finset.range J, (saddleA (2 * j + 1) : ℂ) * cexp (-w) ^ j := by
  rw [saddleSum, sum_range_even_odd_pair, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [saddleA_even, ← Complex.exp_natCast_mul, show cexp (-(w / 2)) * _ * _ =
      ((Real.sqrt (2 * π) / 2 : ℝ) : ℂ) * (BZ.stirlingCoeff j : ℂ) *
        (cexp (-(w / 2)) * cexp (j * -w)) by ring, ← Complex.exp_add]
    push_cast
    congr 2
    ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.exp_natCast_mul, show cexp (-w) * ((saddleA (2 * j + 1) : ℂ) * cexp (j * -w)) =
      (saddleA (2 * j + 1) : ℂ) * (cexp (-w) * cexp (j * -w)) by ring, ← Complex.exp_add]
    push_cast
    congr 2
    ring

/-- `Γ(a) = Γ*(a) (2π)^{1/2} e^{−a} a^{a−1/2}`. -/
theorem Gamma_eq_gammaStarR {a : ℝ} (ha : 0 < a) :
    Real.Gamma a = gammaStarR a * (Real.sqrt (2 * π) * Real.exp (-a) * a ^ (a - 1 / 2)) := by
  rw [gammaStarR, div_mul_cancel₀ _ (by positivity)]

theorem sqrt_two_pi_mul (a : ℝ) : Real.sqrt (2 * π * a) = Real.sqrt (2 * π) * Real.sqrt a :=
  Real.sqrt_mul (by positivity) a

/-- `saddleG` on the positive axis: `G(ln a) = Γ(a + 1, a) a^{−a−1} e^a`. -/
theorem saddleG_log {a : ℝ} (ha : 0 < a) :
    saddleG (Real.log a : ℝ) =
      incGammaUpper (a + 1) a * ((a ^ (-(a + 1)) * Real.exp a : ℝ) : ℂ) := by
  have hexp : cexp ((Real.log a : ℝ)) = (a : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log ha]
  have hlog : ((Real.log a : ℝ) : ℂ) = Complex.log a := Complex.ofReal_log ha.le
  rw [saddleG, hexp, hlog, incGammaUpperW_log _ (ofReal_mem_slitPlane.mpr ha), mul_assoc]
  congr 1
  rw [← hlog, Real.rpow_def_of_pos ha]
  push_cast
  rw [show -(((a : ℂ) + 1) * (Real.log a : ℂ)) = (Real.log a : ℂ) * (-(a : ℂ) + -1) by ring]
  congr 2; ring

/-- **`Q(a, a) = (a G(ln a) − 1)/((2πa)^{1/2} Γ*(a))`.** -/
theorem incGammaQ_self_eq {a : ℝ} (ha : 0 < a) :
    incGammaQ a a = ((a : ℂ) * saddleG (Real.log a : ℝ) - 1) /
      ((Real.sqrt (2 * π * a) : ℝ) * (gammaStarR a : ℝ)) := by
  have hrec := dlmf_8_8_2 (a : ℂ) (z := (a : ℂ)) (ofReal_mem_slitPlane.mpr ha)
  have hG := Gamma_eq_gammaStarR ha
  have hgs := (gammaStarR_pos ha).ne'
  have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hpow : ((a : ℂ)) ^ (a : ℂ) = ((a ^ a : ℝ) : ℂ) := (Complex.ofReal_cpow ha.le a).symm
  have hE : cexp (-(a : ℂ)) = ((Real.exp (-a) : ℝ) : ℂ) := by push_cast; rfl
  have hp1 : a ^ (-(a + 1)) = (a ^ a)⁻¹ * a⁻¹ := by
    rw [Real.rpow_neg ha.le, Real.rpow_add ha, Real.rpow_one, mul_inv]
  have hp2 : a ^ (a - 1 / 2) = a ^ a / Real.sqrt a := by
    rw [Real.rpow_sub ha, Real.sqrt_eq_rpow]
  have hea : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
  have hapos : 0 < a ^ a := Real.rpow_pos_of_pos ha a
  rw [saddleG_log ha, incGammaQ, hrec, hpow, hE, Complex.Gamma_ofReal, hG, hp1, hp2,
    sqrt_two_pi_mul]
  have h2pi : 0 < Real.sqrt (2 * π) := by positivity
  have c1 : ((Real.sqrt a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsa.ne'
  have c2 : ((a ^ a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hapos.ne'
  have c3 : ((Real.sqrt (2 * π) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2pi.ne'
  have c4 : ((gammaStarR a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hgs
  have c5 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have c6 : ((Real.exp (-a) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have hsqC : ((Real.sqrt a : ℝ) : ℂ) * (Real.sqrt a : ℝ) = a := by exact_mod_cast hsq
  have heaC : cexp (-(a : ℂ)) * cexp (a : ℂ) = 1 := by rw [← Complex.exp_add]; simp
  have hs2 : ((Real.sqrt a : ℝ) : ℂ) ^ 2 = a := by rw [sq]; exact hsqC
  push_cast
  field_simp
  linear_combination incGammaUpper (a : ℂ) (a : ℂ) * hs2 -
    (incGammaUpper (a : ℂ) (a : ℂ) * a + cexp (-(a : ℂ)) * ((a ^ a : ℝ) : ℂ)) * heaC

theorem erfc_zero : erfc 0 = 1 := by
  rw [dlmf_7_2_2, show erf 0 = 0 by simp [erf]]; ring

/-- **`T(a, 0) = −Γ*(a)(1 + a G(ln a + πi))/(2πa)^{1/2} − i/2`**, `G = saddleG`. -/
theorem etaT_one {a : ℝ} (ha : 0 < a) :
    etaT a 1 = -((gammaStarR a : ℂ) * (1 + a * saddleG ((Real.log a : ℝ) + π * I))) /
      (Real.sqrt (2 * π * a) : ℝ) - I / 2 := by
  set w : ℂ := (Real.log a : ℝ) + π * I with hw
  have hneg : negArg 1 a 1 = w := by rw [negArg, mul_one, hw]; push_cast; ring
  have hU0 : etaU a 1 = 0 := by
    have h0 : etaR 1 = 0 := by rw [etaR_eq one_pos]; ring
    rw [etaU, h0]; simp
  have hexpw : cexp w = -(a : ℂ) := by
    rw [hw, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log ha]; ring
  have hrec := incGammaUpperW_add_one (-(a : ℂ)) w
  rw [hexpw, neg_neg, show -(a : ℂ) + 1 = 1 - (a : ℂ) by ring] at hrec
  have hself := tricomiU_self ha
  rw [tricomiU, ← hw] at hself
  set p := a ^ a with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos ha a
  have hE : cexp (π * I * a) ≠ 0 := Complex.exp_ne_zero _
  have hpw : cexp (-(a : ℂ) * w) * cexp (π * I * a) = ((p⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.exp_add, hw, hp, ← Real.rpow_neg ha.le, Real.rpow_def_of_pos ha,
      Complex.ofReal_exp]
    congr 1; push_cast; ring
  have h1a : a ^ (1 - a) = a * p⁻¹ := by
    rw [Real.rpow_sub ha, Real.rpow_one, div_eq_mul_inv]
  have hG : Real.Gamma (a + 1) = a * (gammaStarR a *
      (Real.sqrt (2 * π) * Real.exp (-a) * (p / Real.sqrt a))) := by
    rw [Real.Gamma_add_one ha.ne', Gamma_eq_gammaStarR ha, Real.rpow_sub ha,
      ← Real.sqrt_eq_rpow]
  have hGC : Gamma ((a : ℂ) + 1) = ((Real.Gamma (a + 1) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsqC : ((Real.sqrt a : ℝ) : ℂ) ^ 2 = a := by
    have := Real.sq_sqrt ha.le
    exact_mod_cast this
  have heaC : cexp (-(a : ℂ)) * cexp (a : ℂ) = 1 := by rw [← Complex.exp_add]; simp
  have c1 : ((Real.sqrt a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsa.ne'
  have c2 : ((p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have c3 : ((Real.sqrt (2 * π) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt (2 * π) := by positivity
    exact_mod_cast this.ne'
  have c5 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have h2pi : ((Real.sqrt (2 * π) : ℝ) : ℂ) ^ 2 = 2 * π := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * π by positivity)
    exact_mod_cast this
  rw [etaT, etaTW, hneg, hU0, mul_zero, erfc_zero, hGC, hG, sqrt_two_pi_mul,
    show ((1 : ℝ) : ℂ) * π * I * a = π * I * a by push_cast; ring]
  rw [h1a] at hself
  push_cast at hself hpw ⊢
  generalize incGammaUpperW (-(a : ℂ)) w = U at *
  generalize incGammaUpperW (1 - (a : ℂ)) w = U1 at *
  generalize saddleG w = G at *
  generalize cexp (π * I * a) = E at *
  generalize cexp (-(a : ℂ) * w) = F at *
  have hpp : (p : ℂ) * (p : ℂ)⁻¹ = 1 := mul_inv_cancel₀ c2
  have key : (a : ℂ) * (E * U) * p = cexp (a : ℂ) * (1 + a * G) := by
    linear_combination (-(p : ℂ)) * hself + ((p : ℂ) * E) * hrec + ((p : ℂ) * cexp (a : ℂ)) * hpw +
      ((a : ℂ) * cexp (a : ℂ) * G + cexp (a : ℂ)) * hpp
  have hEU : E * U = cexp (a : ℂ) * (1 + a * G) / (a * p) := by
    rw [eq_div_iff (mul_ne_zero c5 c2)]; linear_combination key
  rw [show (a : ℂ) * ((gammaStarR a : ℂ) * (((Real.sqrt (2 * π) : ℝ) : ℂ) * cexp (-(a : ℂ)) *
      ((p : ℂ) / ((Real.sqrt a : ℝ) : ℂ)))) * E / (2 * π * I) * U =
    (a : ℂ) * ((gammaStarR a : ℂ) * (((Real.sqrt (2 * π) : ℝ) : ℂ) * cexp (-(a : ℂ)) *
      ((p : ℂ) / ((Real.sqrt a : ℝ) : ℂ)))) / (2 * π * I) * (E * U) by ring, hEU]
  generalize ((Real.sqrt (2 * π) : ℝ) : ℂ) = s2 at *
  generalize cexp (-(a : ℂ)) = e1 at *
  generalize cexp (a : ℂ) = e2 at *
  field_simp
  linear_combination (-((gammaStarR a : ℂ) * (1 + a * G) * e1 * e2)) * h2pi +
    (-((gammaStarR a : ℂ) * (1 + a * G) * (2 * π))) * heaC

end Azurite.DLMF
