/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter1.Section13Inhomogeneous
public import Azurite.Texts.DLMF.Chapter7.Section6
public import Azurite.Texts.DLMF.Chapter9.HalfPlaneLog
public import Azurite.Texts.DLMF.Chapter10.Section22SonineY
public import Azurite.Texts.DLMF.Chapter10.Section22Struve
public import Azurite.Texts.DLMF.Chapter10.Section28
public import Azurite.Texts.DLMF.Chapter10.Section43Struve

@[expose] public section

/-!
# DLMF §11.2 Definitions (of the Struve functions)

Formalizations of <https://dlmf.nist.gov/11.2>. `𝐇_ν` (`struveH`, 11.2.1) and `𝐋_ν` (`struveL`, 11.2.2) were defined in §10.22(i) and §10.43(i).

* (i) The series converge absolutely (`dlmf_11_2_1`, `dlmf_11_2_2`); 11.2.2 as `−ie^{−πiν/2}𝐇_ν(iz)` for `ph z ≤ ½π` (`dlmf_11_2_2_struveH`; all
  `ph z` in `Section2Surface.lean`); `z^{−ν−1}𝐇_ν(z)`, `z^{−ν−1}𝐋_ν(z)` are entire functions of `(ν, z) ∈ ℂ²` (`dlmf_11_2_i_entire`);
  11.2.3, 11.2.4; `𝐊_ν` (`struveK`, 11.2.5), `𝐌_ν` (`struveM`, 11.2.6).
* (ii) Struve's equation 11.2.7–11.2.8 (`dlmf_11_2_7`) and the modified equation 11.2.9–11.2.10 (`dlmf_11_2_9`) on `|ph z| < π`.
-/

open Complex Set Filter Topology Metric
open scoped Real Nat

namespace Azurite.DLMF

/-! ### (i) Power series -/

/-- **DLMF 11.2.1**, with absolute convergence for every `z`. -/
theorem dlmf_11_2_1 (ν z : ℂ) :
    Summable (fun k : ℕ => ‖(-1) ^ k * (1 / 2 * z) ^ (2 * k) / (Gamma ((k : ℂ) + 3 / 2) * Gamma (k + ν + 3 / 2))‖) ∧
    struveH ν z = (1 / 2 * z) ^ (ν + 1) * ∑' k : ℕ, (-1) ^ k * (1 / 2 * z) ^ (2 * k) / (Gamma ((k : ℂ) + 3 / 2) * Gamma (k + ν + 3 / 2)) := by
  have e (k : ℕ) : (1 / 2 * z) ^ (2 * k) = (1 / 4 * z ^ 2) ^ k := by rw [pow_mul]; congr 1; ring
  simp only [e]
  refine ⟨?_, rfl⟩
  refine (struveC_entire ν ‖1 / 4 * z ^ 2‖ (norm_nonneg _)).congr fun k => ?_
  rw [← norm_pow, ← norm_mul, struveC, show (k : ℂ) + ν + 3 / 2 = ν + k + 3 / 2 by ring,
    div_eq_mul_inv _ (Gamma ((k : ℂ) + 3 / 2) * Gamma (ν + k + 3 / 2)), mul_inv (Gamma ((k : ℂ) + 3 / 2))]
  congr 1; ring

/-- **DLMF 11.2.2** (series), with absolute convergence for every `z`. -/
theorem dlmf_11_2_2 (ν z : ℂ) :
    Summable (fun k : ℕ => ‖(1 / 2 * z) ^ (2 * k) / (Gamma ((k : ℂ) + 3 / 2) * Gamma (k + ν + 3 / 2))‖) ∧
    struveL ν z = (1 / 2 * z) ^ (ν + 1) * ∑' k : ℕ, (1 / 2 * z) ^ (2 * k) / (Gamma ((k : ℂ) + 3 / 2) * Gamma (k + ν + 3 / 2)) := by
  have h := (dlmf_11_2_1 ν z).1
  refine ⟨h.congr fun k => ?_, ?_⟩
  · rw [norm_div, norm_div, norm_mul, norm_pow (-1 : ℂ), norm_neg, norm_one, one_pow, one_mul]
  · have e (k : ℕ) : (1 / 2 * z) ^ (2 * k) = (1 / 4 * z ^ 2) ^ k := by rw [pow_mul]; congr 1; ring
    simp only [e]; rfl

/-- **DLMF 11.2.2** (first equality): `𝐋_ν(z) = −ie^{−πiν/2}𝐇_ν(iz)`, principal values, `ph z ≤ ½π`. -/
theorem dlmf_11_2_2_struveH (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (h : arg z ≤ π / 2) :
    struveL ν z = -I * cexp (-(1 / 2 * π * I * ν)) * struveH ν (I * z) := by
  have hq := half_mul_ne_zero hz
  have hq' := half_mul_ne_zero (mul_ne_zero I_ne_zero hz)
  have hl : log (1 / 2 * (I * z)) = log (1 / 2 * z) + π / 2 * I := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, log_ofReal_mul (by norm_num) (mul_ne_zero I_ne_zero hz),
      log_ofReal_mul (by norm_num) hz, log_I_mul_of_arg hz h]
    ring
  rw [struveL_eq, struveH_eq, qser, cpow_def_of_ne_zero hq', cpow_def_of_ne_zero hq, hl,
    show 1 / 4 * (I * z) ^ 2 = -(1 / 4 * z ^ 2) by rw [mul_pow, I_sq]; ring,
    show (log (1 / 2 * z) + π / 2 * I) * (ν + 1) = log (1 / 2 * z) * (ν + 1) + (1 / 2 * π * I * ν + π / 2 * I) by ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  have e : cexp (-(1 / 2 * π * I * ν)) * cexp (1 / 2 * π * I * ν) = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  generalize pseries (struveC ν) (-(1 / 4 * z ^ 2)) = P
  generalize cexp (log (1 / 2 * z) * (ν + 1)) = Q
  linear_combination (-(Q * P)) * e + (cexp (-(1 / 2 * π * I * ν)) * cexp (1 / 2 * π * I * ν) * Q * P) * I_sq

/-- `z^{−ν−1}𝐇_ν(z)` as an entire function. -/
noncomputable def struveHE (ν z : ℂ) : ℂ := (1 / 2) ^ (ν + 1) * pseries (struveC ν) (1 / 4 * z ^ 2)

/-- `z^{−ν−1}𝐋_ν(z)` as an entire function. -/
noncomputable def struveLE (ν z : ℂ) : ℂ := (1 / 2) ^ (ν + 1) * pseries (struveC ν) (-(1 / 4 * z ^ 2))

theorem cpow_mul_struve (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    z ^ (-ν - 1) * struveH ν z = struveHE ν z ∧ z ^ (-ν - 1) * struveL ν z = struveLE ν z := by
  have h : z ^ (-ν - 1) * (1 / 2 * z) ^ (ν + 1) = (1 / 2) ^ (ν + 1) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ofReal_pos_mul_cpow (by norm_num), mul_left_comm, ← cpow_add _ _ hz,
      show -ν - 1 + (ν + 1) = 0 by ring, cpow_zero, mul_one]
  constructor
  · rw [struveH_eq, qser, ← mul_assoc, h, struveHE]
  · rw [struveL_eq, ← mul_assoc, h, struveLE]

/-- `(ν, u) ↦ ∑ c_k(ν)uᵏ` is differentiable on `ℂ²`. -/
theorem differentiable_pseries_struveC : Differentiable ℂ fun p : ℂ × ℂ => pseries (struveC p.1) p.2 := by
  intro p₀
  set R : ℝ := ‖p₀‖ + 1
  have hR1 : 1 ≤ R := le_add_of_nonneg_left (norm_nonneg _)
  have hR0 : 0 < R := by linarith
  obtain ⟨B, hB0, hB⟩ := exists_norm_inv_Gamma_le_ball (1 / 2) (R + 1)
  set g : ℕ → ℂ → ℂ := fun k ν => (Gamma (ν + k + 3 / 2))⁻¹ with hg
  set a : ℕ → ℂ := fun k => (-1) ^ k * (Gamma ((k : ℂ) + 3 / 2))⁻¹ with ha
  have hgd (k : ℕ) : Differentiable ℂ (g k) :=
    Complex.differentiable_one_div_Gamma.comp ((differentiable_id.add_const (k : ℂ)).add_const (3 / 2))
  have hgb (k : ℕ) (ν : ℂ) (hν : ‖ν‖ ≤ R + 1) : ‖g k ν‖ ≤ B := by
    have := hB (ν + 1 / 2) (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]; exact hν) k
    simp only [hg]; rwa [show ν + 1 / 2 + k + 1 = ν + k + 3 / 2 by ring] at this
  have hgb' (k : ℕ) (ν : ℂ) (hν : ‖ν‖ ≤ R) : ‖deriv (g k) ν‖ ≤ B := by
    have h := norm_deriv_le_of_forall_mem_sphere_norm_le (c := ν) (R := 1) (C := B) one_pos (hgd k).diffContOnCl fun x hx => hgb k x (by
      have h1 : ‖x - ν‖ = 1 := by rw [← dist_eq_norm]; exact mem_sphere.1 hx
      have h2 := norm_le_norm_add_norm_sub' x ν
      linarith)
    rwa [div_one] at h
  have hab (k : ℕ) : ‖a k‖ ≤ 2 / k ! := by
    have e : ‖a k‖ = ‖(Gamma ((k : ℂ) + 3 / 2))⁻¹‖ := by
      simp only [ha]; rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rw [e]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hsπ : 1 ≤ √π := Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three])
      rw [Nat.cast_zero, zero_add, Gamma_three_halves, norm_inv, norm_div, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_two,
        inv_div, Nat.factorial_zero, Nat.cast_one, div_one]
      exact div_le_self (by norm_num) hsπ
    · refine (norm_inv_Gamma_three_halves_le hk).trans ?_
      gcongr; norm_num
  set f : ℕ → ℂ × ℂ → ℂ := fun k p => g k p.1 * (a k * p.2 ^ k) with hf
  set f' : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ := fun k p =>
    g k p.1 • ((a k * (k * p.2 ^ (k - 1))) • ContinuousLinearMap.snd ℂ ℂ ℂ) + (a k * p.2 ^ k) • (deriv (g k) p.1 • ContinuousLinearMap.fst ℂ ℂ ℂ) with hf'
  have hderiv (k : ℕ) (p : ℂ × ℂ) : HasFDerivAt (f k) (f' k p) p := by
    have h1 : HasFDerivAt (fun p : ℂ × ℂ => g k p.1) (deriv (g k) p.1 • ContinuousLinearMap.fst ℂ ℂ ℂ) p :=
      ((hgd k p.1).hasDerivAt).comp_hasFDerivAt p hasFDerivAt_fst
    have h2 : HasFDerivAt (fun p : ℂ × ℂ => a k * p.2 ^ k) ((a k * (k * p.2 ^ (k - 1))) • ContinuousLinearMap.snd ℂ ℂ ℂ) p :=
      ((hasDerivAt_pow k p.2).const_mul (a k)).comp_hasFDerivAt p hasFDerivAt_snd
    exact h1.mul h2
  have hmem {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ × ℂ) R) : ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ R := by
    rw [mem_ball_zero_iff] at hp
    exact ⟨(norm_fst_le p).trans hp.le, (norm_snd_le p).trans hp.le⟩
  have hbound (k : ℕ) (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) R) : ‖f' k p‖ ≤ 4 * B * ((2 * R) ^ k / k !) := by
    obtain ⟨h1, h2⟩ := hmem hp
    have hf0 : (0 : ℝ) < k ! := by positivity
    have n1 : ‖p.2 ^ k‖ ≤ R ^ k := by rw [norm_pow]; gcongr
    have n2 : ‖(k : ℂ) * p.2 ^ (k - 1)‖ ≤ 2 ^ k * R ^ k := by
      rw [norm_mul, norm_natCast, norm_pow]
      have : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
      have h3 : ‖p.2‖ ^ (k - 1) ≤ R ^ k := (pow_le_pow_left₀ (norm_nonneg _) h2 _).trans (pow_le_pow_right₀ hR1 (Nat.sub_le k 1))
      gcongr
    have n3 : R ^ k ≤ 2 ^ k * R ^ k := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    have m1 : ‖g k p.1 • ((a k * (k * p.2 ^ (k - 1))) • ContinuousLinearMap.snd ℂ ℂ ℂ)‖ ≤ B * (2 / k ! * (2 ^ k * R ^ k) * 1) := by
      rw [norm_smul, norm_smul, norm_mul (a k)]
      have := ContinuousLinearMap.norm_snd_le (𝕜 := ℂ) (E := ℂ) (F := ℂ)
      have := hgb k p.1 (by linarith)
      have := hab k
      gcongr
    have m2 : ‖(a k * p.2 ^ k) • (deriv (g k) p.1 • ContinuousLinearMap.fst ℂ ℂ ℂ)‖ ≤ 2 / k ! * (2 ^ k * R ^ k) * (B * 1) := by
      rw [norm_smul, norm_smul, norm_mul (a k)]
      have := ContinuousLinearMap.norm_fst_le (𝕜 := ℂ) (E := ℂ) (F := ℂ)
      have := hgb' k p.1 h1
      have := hab k
      have := n1.trans n3
      gcongr
    refine (norm_add_le _ _).trans ((add_le_add m1 m2).trans (le_of_eq ?_))
    rw [mul_pow]; ring
  have hu : Summable fun k : ℕ => 4 * B * ((2 * R) ^ k / k !) := (Real.summable_pow_div_factorial (2 * R)).mul_left _
  have h0 : (0 : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) R := mem_ball_self hR0
  have hs0 : Summable fun k => f k 0 := by
    refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
    have : k ≠ 0 := by simpa using hk
    simp [hf, zero_pow this]
  have hp₀ : p₀ ∈ ball (0 : ℂ × ℂ) R := by rw [mem_ball_zero_iff]; exact lt_add_one _
  have h := hasFDerivAt_tsum_of_isPreconnected hu isOpen_ball (convex_ball _ _).isPreconnected (fun k p _ => hderiv k p) hbound h0 hs0 hp₀
  refine (h.differentiableAt).congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
  simp only [pseries]
  exact tsum_congr fun k => by simp only [hf, hg, ha, struveC]; ring

/-- **DLMF §11.2(i)**: `z^{−ν−1}𝐇_ν(z)` and `z^{−ν−1}𝐋_ν(z)` are entire functions of `z` and `ν` (jointly). -/
theorem dlmf_11_2_i_entire :
    (Differentiable ℂ (fun p : ℂ × ℂ => struveHE p.1 p.2) ∧ ∀ ν z : ℂ, z ≠ 0 → z ^ (-ν - 1) * struveH ν z = struveHE ν z) ∧
    (Differentiable ℂ (fun p : ℂ × ℂ => struveLE p.1 p.2) ∧ ∀ ν z : ℂ, z ≠ 0 → z ^ (-ν - 1) * struveL ν z = struveLE ν z) := by
  have hc : Differentiable ℂ fun p : ℂ × ℂ => (1 / 2 : ℂ) ^ (p.1 + 1) := fun p =>
    (differentiableAt_fst.add_const 1).const_cpow (Or.inl (by norm_num))
  refine ⟨⟨hc.mul (differentiable_pseries_struveC.comp (by fun_prop : Differentiable ℂ fun p : ℂ × ℂ => (p.1, 1 / 4 * p.2 ^ 2))),
    fun ν z hz => (cpow_mul_struve ν hz).1⟩,
    hc.mul (differentiable_pseries_struveC.comp (by fun_prop : Differentiable ℂ fun p : ℂ × ℂ => (p.1, -(1 / 4 * p.2 ^ 2)))),
    fun ν z hz => (cpow_mul_struve ν hz).2⟩

/-- `Γ(n + 3/2) = √π(2n + 1)!!/2^{n+1}`. -/
theorem Gamma_nat_add_three_halves (n : ℕ) : Gamma ((n : ℂ) + 3 / 2) = √π * ((2 * n + 1)‼ : ℕ) / 2 ^ (n + 1) := by
  have h := congrArg (fun x : ℝ => (x : ℂ)) (Gamma_half_odd n)
  simp only [← Complex.Gamma_ofReal] at h
  rw [show (((2 * (n : ℝ) + 1) / 2 + 1 : ℝ) : ℂ) = n + 3 / 2 by push_cast; ring] at h
  rw [h]; push_cast; rfl

/-- The general term of 11.2.3, 11.2.4. -/
theorem struve_zero_term (n : ℕ) (z : ℂ) : 1 / 2 * z * ((1 / 4 * z ^ 2) ^ n / (Gamma ((n : ℂ) + 3 / 2) * Gamma (n + 0 + 3 / 2))) =
    2 / π * (z ^ (2 * n + 1) / ((2 * n + 1)‼ : ℂ) ^ 2) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hs : ((√π : ℝ) : ℂ) ^ 2 = π := by rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hs0 : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hf : (((2 * n + 1)‼ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne'
  have h2 : (2 : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h4 : (1 / 4 * z ^ 2) ^ n = 4 * z ^ (2 * n) / (2 ^ (n + 1)) ^ 2 := by
    have e1 : ((2 : ℂ) ^ (n + 1)) ^ 2 = 4 * 4 ^ n := by rw [← pow_mul, mul_comm (n + 1) 2, pow_mul, pow_succ]; norm_num [mul_comm]
    have e2 : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [e1, mul_pow, ← pow_mul, one_div, inv_pow]; field_simp
  rw [add_zero, Gamma_nat_add_three_halves, h4, pow_succ z, ← hs]
  generalize (((2 * n + 1)‼ : ℕ) : ℂ) = d at *
  generalize (2 : ℂ) ^ (n + 1) = t at *
  generalize z ^ (2 * n) = w at *
  field_simp
  ring

/-- **DLMF 11.2.3**: `𝐇₀(z) = (2/π)(z − z³/(1²·3²) + z⁵/(1²·3²·5²) − ⋯)`. -/
theorem dlmf_11_2_3 (z : ℂ) : HasSum (fun n : ℕ => 2 / π * ((-1) ^ n * z ^ (2 * n + 1) / ((2 * n + 1)‼ : ℂ) ^ 2)) (struveH 0 z) := by
  obtain ⟨h1, h2⟩ := dlmf_11_2_1 0 z
  have h := (h1.of_norm.hasSum).mul_left ((1 / 2 * z) ^ ((0 : ℂ) + 1))
  rw [← h2] at h
  refine h.congr_fun fun n => ?_
  have := struve_zero_term n z
  rw [zero_add, cpow_one, show (1 / 2 * z) ^ (2 * n) = (1 / 4 * z ^ 2) ^ n by rw [pow_mul]; congr 1; ring]
  linear_combination (-(-1) ^ n) * this

/-- **DLMF 11.2.4**: `𝐋₀(z) = (2/π)(z + z³/(1²·3²) + z⁵/(1²·3²·5²) + ⋯)`. -/
theorem dlmf_11_2_4 (z : ℂ) : HasSum (fun n : ℕ => 2 / π * (z ^ (2 * n + 1) / ((2 * n + 1)‼ : ℂ) ^ 2)) (struveL 0 z) := by
  obtain ⟨h1, h2⟩ := dlmf_11_2_2 0 z
  have h := (h1.of_norm.hasSum).mul_left ((1 / 2 * z) ^ ((0 : ℂ) + 1))
  rw [← h2] at h
  refine h.congr_fun fun n => ?_
  have := struve_zero_term n z
  rw [zero_add, cpow_one, show (1 / 2 * z) ^ (2 * n) = (1 / 4 * z ^ 2) ^ n by rw [pow_mul]; congr 1; ring]
  exact this.symm

/-- **DLMF 11.2.5**: `𝐊_ν(z) = 𝐇_ν(z) − Y_ν(z)`. -/
noncomputable def struveK (ν z : ℂ) : ℂ := struveH ν z - besselY ν z

/-- **DLMF 11.2.6**: `𝐌_ν(z) = 𝐋_ν(z) − I_ν(z)`. -/
noncomputable def struveM (ν z : ℂ) : ℂ := struveL ν z - besselI ν z

/-! ### (ii) Differential equations -/

/-- The right-hand side `(½z)^{ν−1}/(√πΓ(ν + ½))` of 11.2.7 and 11.2.9. -/
noncomputable def struveRhs (ν z : ℂ) : ℂ := (1 / 2 * z) ^ (ν - 1) / (√π * Gamma (ν + 1 / 2))

/-- **DLMF 11.2.7–11.2.8**: `𝐇_ν` and `𝐊_ν` solve Struve's equation. -/
theorem dlmf_11_2_7 (ν : ℂ) :
    IsInhomSolution slitPlane (fun z => 1 / z) (fun z => 1 - ν ^ 2 / z ^ 2) (struveRhs ν) (struveH ν) ∧
    IsInhomSolution slitPlane (fun z => 1 / z) (fun z => 1 - ν ^ 2 / z ^ 2) (struveRhs ν) (struveK ν) := by
  have h : IsInhomSolution slitPlane (fun z => 1 / z) (fun z => 1 - ν ^ 2 / z ^ 2) (struveRhs ν) (struveH ν) := by
    refine isInhomSolution_of_hasDerivAt isOpen_slitPlane (w' := fun z => struveH (ν - 1) z - ν / z * struveH ν z) fun z hz => ?_
    have hz0 := slitPlane_ne_zero hz
    have h1 := hasDerivAt_struveH_sub ν hz
    refine ⟨h1, ((hasDerivAt_struveH_pred ν hz).sub (((hasDerivAt_const z ν).div (hasDerivAt_id z) hz0).mul h1)).congr_deriv ?_⟩
    simp only [struveRhs, Pi.div_apply, id]
    field_simp; ring
  refine ⟨h, ?_⟩
  have h2 := h.add_hom isOpen_slitPlane ((isODESolution_besselY ν).linearCombo isOpen_slitPlane (isODESolution_besselY ν) (-1) 0)
  have e : (fun z => struveH ν z + (-1 * besselY ν z + 0 * besselY ν z)) = struveK ν := by funext z; rw [struveK]; ring
  rwa [e] at h2

/-- **DLMF 11.2.9–11.2.10**: `𝐋_ν` and `𝐌_ν` solve the modified Struve equation. -/
theorem dlmf_11_2_9 (ν : ℂ) :
    IsInhomSolution slitPlane (fun z => 1 / z) (fun z => -(1 + ν ^ 2 / z ^ 2)) (struveRhs ν) (struveL ν) ∧
    IsInhomSolution slitPlane (fun z => 1 / z) (fun z => -(1 + ν ^ 2 / z ^ 2)) (struveRhs ν) (struveM ν) := by
  have h : IsInhomSolution slitPlane (fun z => 1 / z) (fun z => -(1 + ν ^ 2 / z ^ 2)) (struveRhs ν) (struveL ν) := by
    refine isInhomSolution_of_hasDerivAt isOpen_slitPlane (w' := fun z => struveL (ν - 1) z - ν / z * struveL ν z) fun z hz => ?_
    have hz0 := slitPlane_ne_zero hz
    have h1 := hasDerivAt_struveL_sub ν hz
    refine ⟨h1, ((hasDerivAt_struveL_pred ν hz).sub (((hasDerivAt_const z ν).div (hasDerivAt_id z) hz0).mul h1)).congr_deriv ?_⟩
    simp only [struveRhs, Pi.div_apply, id]
    field_simp; ring
  refine ⟨h, ?_⟩
  have hI : IsODESolution slitPlane (fun z => 1 / z) (fun z => -(1 + ν ^ 2 / z ^ 2)) (besselI ν) := isModBesselSol_besselI ν
  have h2 := h.add_hom isOpen_slitPlane (hI.linearCombo isOpen_slitPlane hI (-1) 0)
  have e : (fun z => struveL ν z + (-1 * besselI ν z + 0 * besselI ν z)) = struveM ν := by funext z; rw [struveM]; ring
  rwa [e] at h2

end Azurite.DLMF
