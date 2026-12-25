/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section47
public import Azurite.Texts.DLMF.Chapter10.Section22Fin

@[expose] public section

/-!
# Recurrences and bounds for `𝗃_n`, `𝗂⁽¹⁾_n`

Tools for the series of spherical Bessel functions in §6.10(ii) and §7.6(ii).

* `sphJ_rec`, `hasDerivAt_sphJ_zero`, `hasDerivAt_sphJ_succ`, `mul_sphJ_zero`, `mul_sphJ_one`, and the same for
  `𝗂⁽¹⁾_n`: the recurrence relations and `z𝗃_0 = sin z`, `z𝗃_1 = 𝗃_0 − cos z`, in forms valid for every `z`.
* `norm_sphJ_le`: `|𝗃_n(z)| ≤ |z|ⁿe^{|z|²/4}/n!`.
* `SphSmall R t`: `|t_n(w)| ≤ CKⁿ/n!` for `|w| ≤ R`, with closure properties (`SphGeom R t`: `≤ CKⁿ`).
* `hasSum_of_telescope`: if the partial sums of `∑ t_n` have the derivatives `F′ + r_N` with small `r_N`, and
  `t_n(0) = 0` or `F(0) = ∑ t_n(0)`, then `F = ∑ t_n`.
-/

open Complex Filter Topology
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Recurrences -/

theorem sphW_rec (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    z * (sphW (m - 1) z + sphW (m + 1) z) = (2 * m + 1) * sphW m z := by
  have h := besselJ_rec (m + 1 / 2) hz
  have h1 := sphPre_mul_besselJ hz (m - 1)
  have h2 := sphPre_mul_besselJ hz (m + 1)
  have h3 := sphPre_mul_besselJ hz m
  push_cast at h1 h2
  rw [show (m : ℂ) - 1 + 1 / 2 = m + 1 / 2 - 1 by ring] at h1
  rw [show (m : ℂ) + 1 + 1 / 2 = m + 1 / 2 + 1 by ring] at h2
  rw [← h1, ← h2, ← h3, ← mul_add, h]
  field_simp

theorem sphW1_eq (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    sphW1 m z = m / z * sphW m z - sphW (m + 1) z := by
  have hq : (1 / 2 * z : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hz
  have h := besselG_deriv_eq ((m : ℂ) + 1 / 2) (1 / 4 * z ^ 2)
  rw [sphW1, sphW, sphW, qser1, h, zpow_sub_one₀ hq, zpow_add_one₀ hq,
    show ((m + 1 : ℤ) : ℂ) + 1 / 2 = m + 1 / 2 + 1 by push_cast; ring,
    show besselE (m + 1 / 2 + 1) z = pseries (besselC (m + 1 / 2 + 1)) (1 / 4 * z ^ 2) from rfl]
  field_simp
  ring

/-- An identity between continuous functions on `ℂ` extends from `z ≠ 0` to `z = 0`. -/
theorem eq_of_eq_off_zero {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ z ≠ 0, f z = g z) (z : ℂ) : f z = g z :=
  congr_fun (hf.ext_on (dense_compl_singleton (0 : ℂ)) hg fun w hw => h w hw) z

/-- A derivative formula with continuous right side extends from `z ≠ 0` to `z = 0`. -/
theorem hasDerivAt_of_off_zero {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Continuous g)
    (h : ∀ z ≠ 0, HasDerivAt f (g z) z) (z : ℂ) : HasDerivAt f (g z) z := by
  have h1 : Continuous (deriv f) := (hf.contDiff (n := 1)).continuous_deriv le_rfl
  rw [← eq_of_eq_off_zero h1 hg (fun w hw => (h w hw).deriv) z]
  exact (hf z).hasDerivAt

theorem continuous_sphJ (n : ℕ) : Continuous (sphJ n) := (sphJ_entire n).continuous

theorem continuous_sphI1 (n : ℕ) : Continuous (sphI1 n) := (sphI1_entire n).continuous

/-- `(2n + 3)𝗃_{n+1} = z(𝗃_n + 𝗃_{n+2})`. -/
theorem sphJ_rec (n : ℕ) (z : ℂ) : (2 * n + 3) * sphJ (n + 1) z = z * (sphJ n z + sphJ (n + 2) z) := by
  refine eq_of_eq_off_zero (f := fun z => (2 * n + 3) * sphJ (n + 1) z)
    (g := fun z => z * (sphJ n z + sphJ (n + 2) z)) (continuous_const.mul (continuous_sphJ _))
    (continuous_id.mul ((continuous_sphJ n).add (continuous_sphJ (n + 2)))) (fun z hz => ?_) z
  have h := sphW_rec (n + 1) hz
  simp only [sphJ_eq]
  push_cast at h ⊢
  rw [show (n : ℤ) + 1 - 1 = n by ring, show (n : ℤ) + 1 + 1 = n + 2 by ring] at h
  linear_combination -h

/-- `𝗃_0′ = −𝗃_1`. -/
theorem hasDerivAt_sphJ_zero (z : ℂ) : HasDerivAt (sphJ 0) (-sphJ 1 z) z := by
  refine hasDerivAt_of_off_zero (g := fun z => -sphJ 1 z) (sphJ_entire 0) (continuous_sphJ 1).neg (fun z hz => ?_) z
  have h := hasDerivAt_sphW 0 hz
  rw [sphW1_eq 0 hz] at h
  rw [show sphJ 0 = sphW 0 from funext (sphJ_eq 0), sphJ_eq]
  exact h.congr_deriv (by push_cast; ring_nf)

/-- `𝗃_{n+1}′ = ((n + 1)𝗃_n − (n + 2)𝗃_{n+2})/(2n + 3)`. -/
theorem hasDerivAt_sphJ_succ (n : ℕ) (z : ℂ) :
    HasDerivAt (sphJ (n + 1)) (((n + 1) * sphJ n z - (n + 2) * sphJ (n + 2) z) / (2 * n + 3)) z := by
  refine hasDerivAt_of_off_zero
    (g := fun z => ((n + 1) * sphJ n z - (n + 2) * sphJ (n + 2) z) / (2 * n + 3)) (sphJ_entire (n + 1)) (((continuous_const.mul (continuous_sphJ n)).sub
    (continuous_const.mul (continuous_sphJ (n + 2)))).div_const _) (fun z hz => ?_) z
  have h3 : (2 * n + 3 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * n + 2))
  have h := hasDerivAt_sphW (n + 1) hz
  rw [sphW1_eq _ hz] at h
  rw [show sphJ (n + 1) = sphW ((n + 1 : ℕ) : ℤ) from funext (sphJ_eq (n + 1))]
  push_cast
  refine h.congr_deriv ?_
  have hr := sphJ_rec n z
  have e1 := sphJ_eq (n + 1) z
  have e2 := sphJ_eq (n + 2) z
  push_cast at e1 e2
  rw [show (n : ℤ) + 1 + 1 = n + 2 by ring, ← e1, ← e2]
  push_cast
  rw [eq_div_iff h3]
  field_simp
  linear_combination (n + 1 : ℂ) * hr

/-- `z𝗃_0 = sin z`. -/
theorem mul_sphJ_zero (z : ℂ) : z * sphJ 0 z = Complex.sin z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have h2 : ((√π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [sphJ_eq, sphW, Nat.cast_zero, Int.cast_zero, zero_add, besselE_half_eq hz]
  field_simp

/-- `z𝗃_1 = 𝗃_0 − cos z`. -/
theorem mul_sphJ_one (z : ℂ) : z * sphJ 1 z = sphJ 0 z - Complex.cos z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [sphJ]
  have h2 : ((√π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h := sphW_rec 0 hz
  have h1 : z * sphW (-1) z = Complex.cos z := by
    rw [sphW, show ((-1 : ℤ) : ℂ) + 1 / 2 = -1 / 2 by push_cast; ring, besselE_neg_half_eq, zpow_neg_one]
    field_simp
  rw [sphJ_eq, sphJ_eq]
  push_cast at h ⊢
  linear_combination h - h1

theorem sphI1_eq_sphJ (n : ℕ) (z : ℂ) : sphI1 n z = (I ^ n)⁻¹ * sphJ n (I * z) := by
  rw [(dlmf_10_47_12 n z).1, zpow_neg, zpow_natCast]

/-- `(2n + 3)𝗂⁽¹⁾_{n+1} = z(𝗂⁽¹⁾_n − 𝗂⁽¹⁾_{n+2})`. -/
theorem sphI1_rec (n : ℕ) (z : ℂ) :
    (2 * n + 3) * sphI1 (n + 1) z = z * (sphI1 n z - sphI1 (n + 2) z) := by
  have h := sphJ_rec n (I * z)
  have hI : (I : ℂ) ^ n ≠ 0 := pow_ne_zero _ I_ne_zero
  rw [sphI1_eq_sphJ, sphI1_eq_sphJ, sphI1_eq_sphJ, pow_add, pow_add, I_sq, pow_one]
  field_simp
  linear_combination h

theorem hasDerivAt_sphI1_zero (z : ℂ) : HasDerivAt (sphI1 0) (sphI1 1 z) z := by
  have h := (hasDerivAt_sphJ_zero (I * z)).comp z ((hasDerivAt_id z).const_mul I)
  rw [show sphI1 0 = sphJ 0 ∘ fun w => I * w from funext fun w => by simp [sphI1_eq_sphJ]]
  refine h.congr_deriv ?_
  rw [sphI1_eq_sphJ, pow_one, inv_I]; ring

/-- `𝗂⁽¹⁾_{n+1}′ = ((n + 1)𝗂⁽¹⁾_n + (n + 2)𝗂⁽¹⁾_{n+2})/(2n + 3)`. -/
theorem hasDerivAt_sphI1_succ (n : ℕ) (z : ℂ) :
    HasDerivAt (sphI1 (n + 1)) (((n + 1) * sphI1 n z + (n + 2) * sphI1 (n + 2) z) / (2 * n + 3)) z := by
  have h := ((hasDerivAt_sphJ_succ n (I * z)).comp z ((hasDerivAt_id z).const_mul I)).const_mul (I ^ (n + 1))⁻¹
  rw [show sphI1 (n + 1) = fun w => (I ^ (n + 1))⁻¹ * (sphJ (n + 1) ∘ fun w => I * w) w from
    funext fun w => sphI1_eq_sphJ _ _]
  refine h.congr_deriv ?_
  have hI : (I : ℂ) ^ n ≠ 0 := pow_ne_zero _ I_ne_zero
  have h3 : (2 * n + 3 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * n + 2))
  rw [sphI1_eq_sphJ, sphI1_eq_sphJ, pow_add, pow_add, I_sq, pow_one]
  field_simp
  ring

/-- `z𝗂⁽¹⁾_0 = sinh z`. -/
theorem mul_sphI1_zero (z : ℂ) : z * sphI1 0 z = Complex.sinh z := by
  have h := mul_sphJ_zero (I * z)
  rw [sphI1_eq_sphJ, pow_zero, inv_one, one_mul]
  rw [mul_comm I z, Complex.sin_mul_I, mul_comm z I] at h
  refine mul_left_cancel₀ I_ne_zero ?_
  linear_combination h

/-- `z𝗂⁽¹⁾_1 = cosh z − 𝗂⁽¹⁾_0`. -/
theorem mul_sphI1_one (z : ℂ) : z * sphI1 1 z = Complex.cosh z - sphI1 0 z := by
  have h := mul_sphJ_one (I * z)
  rw [sphI1_eq_sphJ, sphI1_eq_sphJ, pow_zero, inv_one, one_mul, pow_one, inv_I]
  rw [mul_comm I z, Complex.cos_mul_I, mul_comm z I] at h
  linear_combination -h

/-- `𝗃_n′` in the forms `z𝗃_n′ = n𝗃_n − z𝗃_{n+1}`, `z𝗃_{n+1}′ = z𝗃_n − (n + 2)𝗃_{n+1}`. -/
theorem exists_hasDerivAt_sphJ (n : ℕ) (z : ℂ) : ∃ d, HasDerivAt (sphJ n) d z ∧
    z * d = n * sphJ n z - z * sphJ (n + 1) z ∧ ∀ m, n = m + 1 → z * d = z * sphJ m z - (m + 2) * sphJ n z := by
  rcases n with _ | n
  · exact ⟨_, hasDerivAt_sphJ_zero z, by push_cast; ring, fun m h => by omega⟩
  have h3 : (2 * n + 3 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * n + 2))
  have hr := sphJ_rec n z
  refine ⟨_, hasDerivAt_sphJ_succ n z, ?_, fun m h => ?_⟩
  · push_cast
    rw [← mul_div_assoc, div_eq_iff h3]
    linear_combination (-(n + 1 : ℂ)) * hr
  · obtain rfl : n = m := by omega
    rw [← mul_div_assoc, div_eq_iff h3]
    linear_combination (n + 2 : ℂ) * hr

/-! ### Bounds -/

/-- `½√π/(2ⁿΓ(n + 3/2)) = 1/(2n + 1)‼ ≤ 1/n!`. -/
theorem half_sqrt_pi_div_le (n : ℕ) : √π / 2 * (1 / 2) ^ n * (Real.Gamma (n + 3 / 2))⁻¹ ≤ 1 / n ! := by
  induction n with
  | zero =>
    rw [show ((0 : ℕ) : ℝ) + 3 / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    have := Real.sqrt_pos.2 Real.pi_pos
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one]
    field_simp; norm_num
  | succ n ih =>
    have hp : (0 : ℝ) < n + 3 / 2 := by positivity
    have hG := Real.Gamma_pos_of_pos hp
    rw [show ((n + 1 : ℕ) : ℝ) + 3 / 2 = (n + 3 / 2) + 1 by push_cast; ring, Real.Gamma_add_one hp.ne',
      mul_inv, Nat.factorial_succ]
    push_cast
    have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    calc √π / 2 * (1 / 2) ^ (n + 1) * ((n + 3 / 2 : ℝ)⁻¹ * (Real.Gamma (n + 3 / 2))⁻¹)
        = (2 * n + 3 : ℝ)⁻¹ * (√π / 2 * (1 / 2) ^ n * (Real.Gamma (n + 3 / 2))⁻¹) := by
          rw [pow_succ]; field_simp
      _ ≤ (n + 1 : ℝ)⁻¹ * (1 / n !) := by
          refine mul_le_mul (inv_anti₀ (by positivity) (by linarith)) ih (by positivity) (by positivity)
      _ = 1 / ((n + 1) * n !) := by field_simp

/-- `1/Γ(n + 3/2 + k) ≤ 1/Γ(n + 3/2)`. -/
theorem inv_Gamma_add_nat_le (n k : ℕ) :
    ‖(Gamma ((n : ℂ) + 1 / 2 + k + 1))⁻¹‖ ≤ (Real.Gamma (n + 3 / 2))⁻¹ := by
  have e : (n : ℂ) + 1 / 2 + k + 1 = ((n + 3 / 2 + k : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.Gamma_ofReal, ← ofReal_inv, Complex.norm_real, norm_inv]
  have hp : ∀ k : ℕ, (0 : ℝ) < n + 3 / 2 + k := fun k => by positivity
  rw [Real.norm_of_nonneg (Real.Gamma_pos_of_pos (hp k)).le]
  refine inv_anti₀ (Real.Gamma_pos_of_pos (by positivity)) ?_
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (n : ℝ) + 3 / 2 + ((k + 1 : ℕ) : ℝ) = n + 3 / 2 + k + 1 by push_cast; ring,
      Real.Gamma_add_one (hp k).ne']
    refine (ih (by push_cast; ring)).trans (le_mul_of_one_le_left (Real.Gamma_pos_of_pos (hp k)).le ?_)
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith

/-- `|𝗃_n(z)| ≤ |z|ⁿe^{|z|²/4}/n!`. -/
theorem norm_sphJ_le (n : ℕ) (z : ℂ) : ‖sphJ n z‖ ≤ Real.exp (‖z‖ ^ 2 / 4) * (‖z‖ ^ n / n !) := by
  have h := norm_besselE_le (μ := (n : ℂ) + 1 / 2) (inv_Gamma_add_nat_le n) z
  rw [sphJ_eq, sphW_eq_mul]
  simp only [zpow_natCast, Int.cast_natCast, norm_mul, norm_pow, norm_div, norm_one, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg π)]
  calc ‖z‖ ^ n * (√π / 2 * (1 / 2) ^ n * ‖besselE (n + 1 / 2) z‖)
      ≤ ‖z‖ ^ n * (√π / 2 * (1 / 2) ^ n * ((Real.Gamma (n + 3 / 2))⁻¹ * Real.exp (‖z‖ ^ 2 / 4))) := by
        gcongr
    _ = ‖z‖ ^ n * Real.exp (‖z‖ ^ 2 / 4) * (√π / 2 * (1 / 2) ^ n * (Real.Gamma (n + 3 / 2))⁻¹) := by ring
    _ ≤ ‖z‖ ^ n * Real.exp (‖z‖ ^ 2 / 4) * (1 / n !) :=
        mul_le_mul_of_nonneg_left (half_sqrt_pi_div_le n) (by positivity)
    _ = _ := by ring

theorem norm_sphI1_le (n : ℕ) (z : ℂ) : ‖sphI1 n z‖ ≤ Real.exp (‖z‖ ^ 2 / 4) * (‖z‖ ^ n / n !) := by
  have h := norm_sphJ_le n (I * z)
  rw [norm_mul, norm_I, one_mul] at h
  rwa [sphI1_eq_sphJ, norm_mul, norm_inv, norm_pow, norm_I, one_pow, inv_one, one_mul]

/-! ### Small sequences of functions -/

/-- `|t_n(w)| ≤ CKⁿ/n!` for `|w| ≤ R`. -/
def SphSmall (R : ℝ) (t : ℕ → ℂ → ℂ) : Prop :=
  ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ (n : ℕ) (w : ℂ), ‖w‖ ≤ R → ‖t n w‖ ≤ C * (K ^ n / n !)

/-- `|t_n(w)| ≤ CKⁿ` for `|w| ≤ R`. -/
def SphGeom (R : ℝ) (t : ℕ → ℂ → ℂ) : Prop :=
  ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ (n : ℕ) (w : ℂ), ‖w‖ ≤ R → ‖t n w‖ ≤ C * K ^ n

variable {R : ℝ} {s t : ℕ → ℂ → ℂ}

theorem SphSmall.geom (ht : SphSmall R t) : SphGeom R t := by
  obtain ⟨C, K, hC, hK, h⟩ := ht
  refine ⟨C, K, hC, hK, fun n w hw => (h n w hw).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  exact div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos n)

theorem SphGeom.mul_small (hs : SphGeom R s) (ht : SphSmall R t) : SphSmall R fun n w => s n w * t n w := by
  obtain ⟨C, K, hC, hK, h⟩ := hs
  obtain ⟨C', K', hC', hK', h'⟩ := ht
  refine ⟨C * C', K * K', by positivity, by positivity, fun n w hw => ?_⟩
  rw [norm_mul]
  refine (mul_le_mul (h n w hw) (h' n w hw) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow]; ring

theorem SphSmall.mul (hs : SphSmall R s) (ht : SphSmall R t) : SphSmall R fun n w => s n w * t n w :=
  hs.geom.mul_small ht

theorem SphGeom.mul (hs : SphGeom R s) (ht : SphGeom R t) : SphGeom R fun n w => s n w * t n w := by
  obtain ⟨C, K, hC, hK, h⟩ := hs
  obtain ⟨C', K', hC', hK', h'⟩ := ht
  refine ⟨C * C', K * K', by positivity, by positivity, fun n w hw => ?_⟩
  rw [norm_mul]
  refine (mul_le_mul (h n w hw) (h' n w hw) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow]; ring

theorem SphSmall.add (hs : SphSmall R s) (ht : SphSmall R t) : SphSmall R fun n w => s n w + t n w := by
  obtain ⟨C, K, hC, hK, h⟩ := hs
  obtain ⟨C', K', hC', hK', h'⟩ := ht
  refine ⟨C + C', max K K', by positivity, le_max_of_le_left hK, fun n w hw => ?_⟩
  refine (norm_add_le _ _).trans ((add_le_add (h n w hw) (h' n w hw)).trans ?_)
  rw [add_mul]
  have h1 : K ^ n ≤ max K K' ^ n := pow_le_pow_left₀ hK (le_max_left _ _) n
  have h2 : K' ^ n ≤ max K K' ^ n := pow_le_pow_left₀ hK' (le_max_right _ _) n
  gcongr

/-- A continuous factor. -/
theorem sphGeom_const {f : ℂ → ℂ} (hf : Continuous f) : SphGeom R fun _ w => f w := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, 1, le_max_right _ _, zero_le_one, fun n w hw => ?_⟩
  rw [one_pow, mul_one]
  exact (hC w (by simpa using hw)).trans (le_max_left _ _)

/-- A coefficient `|c_n| ≤ CKⁿ`. -/
theorem sphGeom_coef {c : ℕ → ℂ} {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (h : ∀ n, ‖c n‖ ≤ C * K ^ n) :
    SphGeom R fun n _ => c n := ⟨C, K, hC, hK, fun n _ _ => h n⟩

theorem SphSmall.const_mul {f : ℂ → ℂ} (hf : Continuous f) (ht : SphSmall R t) :
    SphSmall R fun n w => f w * t n w := (sphGeom_const hf).mul_small ht

theorem SphSmall.shift (ht : SphSmall R t) : SphSmall R fun n w => t (n + 1) w := by
  obtain ⟨C, K, hC, hK, h⟩ := ht
  refine ⟨C * K, K, by positivity, hK, fun n w hw => (h _ w hw).trans ?_⟩
  have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  rw [Nat.factorial_succ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [← mul_div_assoc, ← pow_succ']
  refine div_le_div_of_nonneg_left (by positivity) hf ?_
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem SphSmall.double (ht : SphSmall R t) : SphSmall R fun n w => t (2 * n) w := by
  obtain ⟨C, K, hC, hK, h⟩ := ht
  refine ⟨C, K ^ 2, hC, by positivity, fun n w hw => (h _ w hw).trans ?_⟩
  have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  rw [pow_mul]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hf ?_) hC
  exact_mod_cast Nat.factorial_le (by omega : n ≤ 2 * n)

theorem SphSmall.congr (ht : SphSmall R t) (h : ∀ n w, s n w = t n w) : SphSmall R s := by
  obtain ⟨C, K, hC, hK, h'⟩ := ht
  exact ⟨C, K, hC, hK, fun n w hw => by rw [h]; exact h' n w hw⟩

/-- Substitution `w ↦ f(w)`. -/
theorem SphSmall.comp {R' : ℝ} {f : ℂ → ℂ} (ht : SphSmall R' t) (hf : ∀ w, ‖w‖ ≤ R → ‖f w‖ ≤ R') :
    SphSmall R fun n w => t n (f w) := by
  obtain ⟨C, K, hC, hK, h⟩ := ht
  exact ⟨C, K, hC, hK, fun n w hw => h n _ (hf w hw)⟩

theorem SphSmall.summable (ht : SphSmall R t) {w : ℂ} (hw : ‖w‖ ≤ R) : Summable fun n => t n w := by
  obtain ⟨C, K, hC, hK, h⟩ := ht
  exact Summable.of_norm_bounded ((Real.summable_pow_div_factorial K).mul_left C) fun n => h n w hw

theorem sphSmall_sphJ (R : ℝ) : SphSmall R sphJ := by
  refine ⟨Real.exp (R ^ 2 / 4), |R|, (Real.exp_pos _).le, abs_nonneg _, fun n w hw => (norm_sphJ_le n w).trans ?_⟩
  have h : ‖w‖ ≤ |R| := hw.trans (le_abs_self R)
  have h2 : ‖w‖ ^ 2 ≤ R ^ 2 := by rw [← sq_abs R]; exact pow_le_pow_left₀ (norm_nonneg _) h 2
  gcongr

theorem sphSmall_sphI1 (R : ℝ) : SphSmall R sphI1 := by
  refine ⟨Real.exp (R ^ 2 / 4), |R|, (Real.exp_pos _).le, abs_nonneg _, fun n w hw => (norm_sphI1_le n w).trans ?_⟩
  have h : ‖w‖ ≤ |R| := hw.trans (le_abs_self R)
  have h2 : ‖w‖ ^ 2 ≤ R ^ 2 := by rw [← sq_abs R]; exact pow_le_pow_left₀ (norm_nonneg _) h 2
  gcongr

/-- `|2n + 1| ≤ 2·2ⁿ`. -/
theorem sphGeom_two_mul_add_one (R : ℝ) : SphGeom R fun n _ => (2 * n + 1 : ℂ) := by
  refine sphGeom_coef (C := 2) (K := 2) (by norm_num) (by norm_num) fun n => ?_
  have h : 2 * n + 1 ≤ 2 * 2 ^ n := by have := Nat.lt_two_pow_self (n := n); omega
  rw [show (2 * n + 1 : ℂ) = ((2 * n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
  exact_mod_cast h

/-! ### Telescoping -/

/-- If `f_N(0) = F(0)` and `f_N′ = F′ + r_N` with `r_N` small, then `|f_N(w) − F(w)| ≤ ε_N|w|`, `ε_N → 0`. -/
theorem exists_sub_le_of_deriv {f : ℕ → ℂ → ℂ} {F F' : ℂ → ℂ} {r : ℕ → ℂ → ℂ} (h0 : ∀ N, f N 0 = F 0)
    (hf : ∀ N w, HasDerivAt (f N) (F' w + r N w) w) (hF : ∀ w, HasDerivAt F (F' w) w) (hr : SphSmall R r) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ (N : ℕ) (w : ℂ), ‖w‖ ≤ R → ‖f N w - F w‖ ≤ C * (K ^ N / N !) * ‖w‖ := by
  obtain ⟨C, K, hC, hK, h⟩ := hr
  refine ⟨C, K, hC, hK, fun N w hw => ?_⟩
  have hR : (0 : ℝ) ≤ R := (norm_nonneg w).trans hw
  have h1 := (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun w => f N w - F w) (f' := r N) (C := C * (K ^ N / N !))
    (fun x _ => (((hf N x).sub (hF x)).congr_deriv (by ring)).hasDerivWithinAt)
    (fun x hx => h N x (by simpa using hx)) (Metric.mem_closedBall_self hR) (by simpa using hw)
  simpa [h0] using h1

theorem tendsto_of_deriv {f : ℕ → ℂ → ℂ} {F F' : ℂ → ℂ} {r : ℕ → ℂ → ℂ} (h0 : ∀ N, f N 0 = F 0)
    (hf : ∀ N w, HasDerivAt (f N) (F' w + r N w) w) (hF : ∀ w, HasDerivAt F (F' w) w) (hr : SphSmall R r)
    {w : ℂ} (hw : ‖w‖ ≤ R) : Tendsto (fun N => f N w) atTop (𝓝 (F w)) := by
  obtain ⟨C, K, -, -, h⟩ := exists_sub_le_of_deriv h0 hf hF hr
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := ((FloorSemiring.tendsto_pow_div_factorial_atTop K).const_mul C).mul_const ‖w‖
  rw [mul_zero, zero_mul] at h1
  exact squeeze_zero (fun _ => norm_nonneg _) (fun N => h N w hw) h1

/-- If the partial sums of `∑ t_n` have the value `F(0)` at `0` and the derivatives `F′ + r_N` with small `r_N`,
then `∑ t_n = F`. -/
theorem hasSum_of_telescope {F F' : ℂ → ℂ} {r : ℕ → ℂ → ℂ}
    (h0 : ∀ N, ∑ n ∈ Finset.range (N + 1), t n 0 = F 0)
    (hf : ∀ N w, HasDerivAt (fun w => ∑ n ∈ Finset.range (N + 1), t n w) (F' w + r N w) w)
    (hF : ∀ w, HasDerivAt F (F' w) w) (hr : SphSmall R r) (ht : SphSmall R t) {w : ℂ} (hw : ‖w‖ ≤ R) :
    HasSum (fun n => t n w) (F w) := by
  rw [(ht.summable hw).hasSum_iff_tendsto_nat, ← tendsto_add_atTop_iff_nat 1]
  exact tendsto_of_deriv (f := fun N w => ∑ n ∈ Finset.range (N + 1), t n w) h0 hf hF hr hw

end Azurite.DLMF
