/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section25
public import Azurite.Texts.DLMF.Chapter10.Section16
public import Azurite.Texts.DLMF.Chapter8.Section7

@[expose] public section

/-!
# DLMF §10.47: Spherical Bessel functions — definitions and basic properties

`n` is a nonnegative integer throughout.

* (ii) `sphJ`, `sphY`, `sphH1`, `sphH2`, `sphI1`, `sphI2`, `sphK` are `√(½π/z)` times the Bessel functions
  of order `±(n + ½)` (**10.47.3–10.47.9**). The factor is `sphPre z = √(½π) z^{−1/2}`, principal
  `z^{−1/2}`. It equals the principal `(½π/z)^{1/2}` except on the cut (`sphPre_eq`), where the latter has
  the opposite sign (`half_pi_div_cpow_neg`); with `z^{−1/2}` the two cuts cancel and the functions are
  one-valued. `𝗃_n` and `𝗂⁽¹⁾_n` get their limits as values at the removable singularity `z = 0`.
* All of them are combinations of `sphW m z = ½√π (½z)^m E_{m+½}(z)`, `m ∈ ℤ` (`E_ν` the entire `besselE`), at
  `z` or `iz`, `m = n` or `−n−1`. This gives the entire functions of (ii) (`dlmf_10_47_entire`), the
  differential equations **10.47.1–2** in the whole punctured plane, the interrelations
  **10.47.10–13** and the reflection formulas **10.47.14–17**, all for every `z ≠ 0`.
* (i) Singularities: `dlmf_10_47_1_singularities`, `dlmf_10_47_2_singularities` (regular at `0` with indices
  `n`, `−n−1`; irregular of rank `1` at `∞`).
* (iii) The facts behind the numerically satisfactory pairs: behaviour at `0` (`sphJ_sphI1_at_zero`,
  `sphY_sphK_at_zero`) and at
  `∞` (`sphK_at_infty` in all directions, `sphH1_at_infty`, `sphH2_at_infty`, `sphI1_at_infty`), and linear
  independence of `𝗂⁽¹⁾_n(z), 𝗄_n(z)` and `𝗂⁽¹⁾_n(z), 𝗄_n(−z)` (`sph_linearIndependent`).
-/

open Complex Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The factor `√(½π/z)` -/

/-- `√(½π/z)`, read as `√(½π) z^{−1/2}` with the principal `z^{−1/2}`. -/
noncomputable def sphPre (z : ℂ) : ℂ := ((√(π / 2) : ℝ) : ℂ) * z ^ (-(1 / 2) : ℂ)

/-- Off the cut, `sphPre z` is the principal `(½π/z)^{1/2}`. -/
theorem sphPre_eq {z : ℂ} (hz : arg z ≠ π) : sphPre z = (1 / 2 * π / z) ^ (1 / 2 : ℂ) := by
  have h2 : (0 : ℝ) ≤ π / 2 := by positivity
  rw [sphPre, show (1 / 2 * π / z : ℂ) = ((π / 2 : ℝ) : ℂ) * z⁻¹ by push_cast; ring,
    ofReal_pos_mul_cpow (by positivity), inv_cpow _ _ hz, ← cpow_neg, Real.sqrt_eq_rpow, ofReal_cpow h2]
  norm_num

/-- On the cut, the principal `(½π/z)^{1/2}` is `−sphPre z`. -/
theorem half_pi_div_cpow_neg {x : ℝ} (hx : 0 < x) :
    (1 / 2 * π / (-(x : ℂ))) ^ (1 / 2 : ℂ) = -sphPre (-(x : ℂ)) := by
  have hπ := Real.pi_pos
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hneg : ∀ {t : ℝ}, 0 < t → log (-(t : ℂ)) = Real.log t + π * I := fun {t} ht => by
    rw [Complex.log, norm_neg, norm_real, Real.norm_of_nonneg ht.le, ← ofReal_neg,
      arg_ofReal_of_neg (by linarith)]
  have ht : 0 < 1 / 2 * π / x := by positivity
  have h2 : (0 : ℝ) < π / 2 := by positivity
  rw [show (1 / 2 * π / (-(x : ℂ))) = -((1 / 2 * π / x : ℝ) : ℂ) by push_cast; field_simp,
    sphPre, cpow_def_of_ne_zero (neg_ne_zero.2 (by exact_mod_cast ht.ne')),
    cpow_def_of_ne_zero (neg_ne_zero.2 hx0), hneg ht, hneg hx, Real.sqrt_eq_rpow, Real.rpow_def_of_pos h2,
    ofReal_exp, ← Complex.exp_add, ← neg_one_mul, ← Complex.exp_pi_mul_I, ← Complex.exp_add,
    show 1 / 2 * π / x = π / 2 / x by ring, Real.log_div h2.ne' hx.ne']
  congr 1
  push_cast
  ring

theorem sphPre_mul_half {z : ℂ} (hz : z ≠ 0) :
    sphPre z * (1 / 2 * z) ^ (1 / 2 : ℂ) = ((√π : ℝ) : ℂ) / 2 := by
  have h1 : z ^ (-(1 / 2) : ℂ) * z ^ (1 / 2 : ℂ) = 1 := by
    rw [← cpow_add _ _ hz, neg_add_cancel, cpow_zero]
  have h2 : (1 / 2 * z) ^ (1 / 2 : ℂ) = ((√(1 / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) := by
    rw [show (1 / 2 * z : ℂ) = ((1 / 2 : ℝ) : ℂ) * z by push_cast; ring,
      ofReal_pos_mul_cpow (by norm_num), Real.sqrt_eq_rpow, ofReal_cpow (by norm_num)]
    norm_num
  have h3 : √(π / 2) * √(1 / 2) = √π / 2 := by
    rw [← Real.sqrt_mul (by positivity), show π / 2 * (1 / 2) = π / 2 ^ 2 by ring,
      Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq (by norm_num)]
  have h4 : ((√(π / 2) : ℝ) : ℂ) * ((√(1 / 2) : ℝ) : ℂ) = ((√π : ℝ) : ℂ) / 2 := by exact_mod_cast h3
  rw [sphPre, h2]
  linear_combination (((√(π / 2) : ℝ) : ℂ) * ((√(1 / 2) : ℝ) : ℂ)) * h1 + h4

theorem sphPre_mul {z : ℂ} (hz : z ≠ 0) (m : ℤ) :
    sphPre z * (1 / 2 * z) ^ ((m : ℂ) + 1 / 2) = ((√π : ℝ) : ℂ) / 2 * (1 / 2 * z) ^ m := by
  rw [cpow_add _ _ (mul_ne_zero (by norm_num) hz), cpow_intCast, ← sphPre_mul_half hz]
  ring

/-! ### The building block -/

/-- `½√π (½z)^m E_{m+½}(z) = √(½π/z) J_{m+½}(z)`, `m ∈ ℤ`. -/
noncomputable def sphW (m : ℤ) (z : ℂ) : ℂ :=
  ((√π : ℝ) : ℂ) / 2 * (1 / 2 * z) ^ m * besselE (m + 1 / 2) z

theorem sphPre_mul_besselJ {z : ℂ} (hz : z ≠ 0) (m : ℤ) :
    sphPre z * besselJ (m + 1 / 2) z = sphW m z := by
  rw [besselJ_eq_mul_besselE, ← mul_assoc, sphPre_mul hz, sphW]

theorem sphPre_mul_besselI {z : ℂ} (hz : z ≠ 0) (m : ℤ) :
    sphPre z * besselI (m + 1 / 2) z = I ^ (-m) * sphW m (I * z) := by
  rw [besselI_eq_mul_besselE, ← mul_assoc, sphPre_mul hz, sphW,
    show 1 / 2 * (I * z) = I * (1 / 2 * z) by ring, mul_zpow I, zpow_neg]
  field_simp

theorem sphW_neg (m : ℤ) (z : ℂ) : sphW m (-z) = (-1) ^ m * sphW m z := by
  rw [sphW, sphW, besselE, besselE, neg_sq, show 1 / 2 * -z = (-1) * (1 / 2 * z) by ring, mul_zpow (-1 : ℂ)]
  ring

/-- `d/dz sphW`. -/
noncomputable def sphW1 (m : ℤ) (z : ℂ) : ℂ := ((√π : ℝ) : ℂ) / 2 *
  (m * (1 / 2 * z) ^ (m - 1) * (1 / 2) * besselE (m + 1 / 2) z +
    (1 / 2 * z) ^ m * qser1 (besselC (m + 1 / 2)) z)

/-- `d²/dz² sphW`. -/
noncomputable def sphW2 (m : ℤ) (z : ℂ) : ℂ := ((√π : ℝ) : ℂ) / 2 *
  (m * ((m - 1 : ℤ) * (1 / 2 * z) ^ (m - 1 - 1) * (1 / 2)) * (1 / 2) * besselE (m + 1 / 2) z +
    2 * (m * (1 / 2 * z) ^ (m - 1) * (1 / 2)) * qser1 (besselC (m + 1 / 2)) z +
    (1 / 2 * z) ^ m * qser2 (besselC (m + 1 / 2)) z)

theorem hasDerivAt_half_zpow (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun w : ℂ => (1 / 2 * w) ^ m) (m * (1 / 2 * z) ^ (m - 1) * (1 / 2)) z := by
  have h := (hasDerivAt_zpow m (1 / 2 * z) (Or.inl (mul_ne_zero (by norm_num) hz))).comp z
    ((hasDerivAt_id z).const_mul (1 / 2 : ℂ))
  exact h.congr_deriv (by ring)

theorem hasDerivAt_sphW (m : ℤ) {z : ℂ} (hz : z ≠ 0) : HasDerivAt (sphW m) (sphW1 m z) z := by
  have h := ((hasDerivAt_half_zpow m hz).mul
    ((besselC_entire (m + 1 / 2)).hasDerivAt_qser z)).const_mul (((√π : ℝ) : ℂ) / 2)
  have e : sphW m = fun w => ((√π : ℝ) : ℂ) / 2 * ((1 / 2 * w) ^ m * qser (besselC (m + 1 / 2)) w) :=
    funext fun w => by rw [sphW, besselE_eq_qser]; ring
  rw [e]; exact h

theorem hasDerivAt_sphW1 (m : ℤ) {z : ℂ} (hz : z ≠ 0) : HasDerivAt (sphW1 m) (sphW2 m z) z := by
  have h1 := ((hasDerivAt_half_zpow (m - 1) hz).const_mul (m : ℂ)).mul_const (1 / 2 : ℂ)
  have h := ((h1.mul ((besselC_entire (m + 1 / 2)).hasDerivAt_qser z)).add
    ((hasDerivAt_half_zpow m hz).mul ((besselC_entire (m + 1 / 2)).hasDerivAt_qser1 z))).const_mul
      (((√π : ℝ) : ℂ) / 2)
  exact h.congr_deriv (by simp only [sphW2, besselE_eq_qser]; ring)

theorem sphW_ode (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    z ^ 2 * sphW2 m z + 2 * z * sphW1 m z + (z ^ 2 - m * (m + 1)) * sphW m z = 0 := by
  have hG := besselG_ode (m + 1 / 2) (1 / 4 * z ^ 2)
  have hq : (1 / 2 * z : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hz
  simp only [sphW2, sphW1, sphW, qser1, qser2, zpow_sub_one₀ hq]
  rw [show besselE (m + 1 / 2) z = pseries (besselC (m + 1 / 2)) (1 / 4 * z ^ 2) from rfl]
  generalize (1 / 2 * z) ^ m = p
  generalize pseries (besselC (m + 1 / 2)) (1 / 4 * z ^ 2) = G0 at hG ⊢
  generalize pseries (pshift (besselC (m + 1 / 2))) (1 / 4 * z ^ 2) = G1 at hG ⊢
  generalize pseries (pshift (pshift (besselC (m + 1 / 2)))) (1 / 4 * z ^ 2) = G2 at hG ⊢
  generalize ((√π : ℝ) : ℂ) = s
  push_cast
  field_simp
  linear_combination (4 * s * p * z ^ 2) * hG

/-- `sphW m` is `z^m` times an entire function. -/
theorem sphW_eq_mul (m : ℤ) (z : ℂ) :
    sphW m z = z ^ m * (((√π : ℝ) : ℂ) / 2 * (1 / 2) ^ m * besselE (m + 1 / 2) z) := by
  rw [sphW, mul_zpow]; ring

theorem besselE_zero_arg (ν : ℂ) : besselE ν 0 = (Gamma (ν + 1))⁻¹ := by
  rw [besselE, tsum_eq_single 0 fun k hk => by simp [hk]]
  simp [besselC]

/-- `sphW n(0) = δ_{n0}`, `n ≥ 0`. -/
theorem sphW_nat_zero (n : ℕ) : sphW n 0 = if n = 0 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h1 : Gamma ((1 : ℂ) / 2 + 1) = 1 / 2 * ((√π : ℝ) : ℂ) := by
      rw [Complex.Gamma_add_one _ (by norm_num), Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow,
        ofReal_cpow Real.pi_pos.le]
      norm_num
    have h2 : ((√π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
    simp only [sphW, besselE_zero_arg, Nat.cast_zero, Int.cast_zero, zero_add, zpow_zero, ite_true, h1]
    field_simp
  · simp [sphW, hn]

/-! ### (ii) Standard solutions -/

/-- **DLMF 10.47.3** (definition): the spherical Bessel function of the first kind
`𝗃_n(z) = √(½π/z) J_{n+½}(z)`, with its limit at `z = 0`. -/
noncomputable def sphJ (n : ℕ) (z : ℂ) : ℂ :=
  if z = 0 then (if n = 0 then 1 else 0) else sphPre z * besselJ (n + 1 / 2) z

/-- **DLMF 10.47.4** (definition): the spherical Bessel function of the second kind
`𝗒_n(z) = √(½π/z) Y_{n+½}(z)`. -/
noncomputable def sphY (n : ℕ) (z : ℂ) : ℂ := sphPre z * besselY (n + 1 / 2) z

/-- **DLMF 10.47.5** (definition): `𝗁⁽¹⁾_n(z) = √(½π/z) H⁽¹⁾_{n+½}(z)`. -/
noncomputable def sphH1 (n : ℕ) (z : ℂ) : ℂ := sphPre z * hankelH1 (n + 1 / 2) z

/-- **DLMF 10.47.6** (definition): `𝗁⁽²⁾_n(z) = √(½π/z) H⁽²⁾_{n+½}(z)`. -/
noncomputable def sphH2 (n : ℕ) (z : ℂ) : ℂ := sphPre z * hankelH2 (n + 1 / 2) z

/-- **DLMF 10.47.7** (definition): the modified spherical Bessel function
`𝗂⁽¹⁾_n(z) = √(½π/z) I_{n+½}(z)`, with its limit at `z = 0`. -/
noncomputable def sphI1 (n : ℕ) (z : ℂ) : ℂ :=
  if z = 0 then (if n = 0 then 1 else 0) else sphPre z * besselI (n + 1 / 2) z

/-- **DLMF 10.47.8** (definition): `𝗂⁽²⁾_n(z) = √(½π/z) I_{−n−½}(z)`. -/
noncomputable def sphI2 (n : ℕ) (z : ℂ) : ℂ := sphPre z * besselI (-n - 1 / 2) z

/-- **DLMF 10.47.9** (definition): `𝗄_n(z) = √(½π/z) K_{n+½}(z)`. -/
noncomputable def sphK (n : ℕ) (z : ℂ) : ℂ := sphPre z * besselK (n + 1 / 2) z

theorem half_odd_not_int (n : ℕ) : ∀ m : ℤ, (n : ℂ) + 1 / 2 ≠ m := fun m h => by
  have h1 : ((2 * n + 1 : ℤ) : ℂ) = ((2 * m : ℤ) : ℂ) := by push_cast; linear_combination 2 * h
  have h2 : (2 * n + 1 : ℤ) = 2 * m := by exact_mod_cast h1
  omega

theorem neg_half_odd_not_int (n : ℕ) : ∀ m : ℤ, -((n : ℂ) + 1 / 2) ≠ m := fun m h =>
  half_odd_not_int n (-m) (by push_cast; linear_combination -h)

theorem sin_half_odd (n : ℕ) : sin (((n : ℂ) + 1 / 2) * π) = (-1) ^ n := by
  have := cos_int_mul_pi_complex n
  rw [show ((n : ℂ) + 1 / 2) * π = (n : ℂ) * π + π / 2 by ring, Complex.sin_add_pi_div_two]
  simpa using this

theorem cos_half_odd (n : ℕ) : cos (((n : ℂ) + 1 / 2) * π) = 0 := by
  have := sin_int_mul_pi_complex n
  rw [show ((n : ℂ) + 1 / 2) * π = (n : ℂ) * π + π / 2 by ring, Complex.cos_add_pi_div_two]
  simpa using this

/-- `Y_{n+½} = (−1)^{n+1} J_{−n−½}`. -/
theorem besselY_half_odd (n : ℕ) (z : ℂ) :
    besselY (n + 1 / 2) z = (-1) ^ (n + 1) * besselJ (-(n + 1 / 2)) z := by
  rw [dlmf_10_2_3 (half_odd_not_int n), sin_half_odd, cos_half_odd]
  rcases neg_one_pow_eq_or ℂ n with h | h <;> simp [pow_succ, h]

/-- `Y_{−n−½} = (−1)^n J_{n+½}`. -/
theorem besselY_neg_half_odd (n : ℕ) (z : ℂ) :
    besselY (-(n + 1 / 2)) z = (-1) ^ n * besselJ (n + 1 / 2) z := by
  rw [dlmf_10_2_3 (neg_half_odd_not_int n), neg_neg, neg_mul, sin_neg, cos_neg, sin_half_odd,
    cos_half_odd]
  rcases neg_one_pow_eq_or ℂ n with h | h <;> simp [h]

theorem neg_one_pow_sq (n : ℕ) : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by
  rw [← mul_pow]; norm_num

/-- **DLMF 10.47.3**. -/
theorem dlmf_10_47_3 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphJ n z = sphPre z * besselJ (n + 1 / 2) z ∧
      sphJ n z = (-1) ^ n * sphPre z * besselY (-n - 1 / 2) z := by
  have h : sphJ n z = sphPre z * besselJ (n + 1 / 2) z := by rw [sphJ, ite_eq_right hz]
  refine ⟨h, ?_⟩
  rw [h, show (-n - 1 / 2 : ℂ) = -(n + 1 / 2) by ring, besselY_neg_half_odd]
  linear_combination (-(sphPre z * besselJ (n + 1 / 2) z)) * neg_one_pow_sq n

/-- **DLMF 10.47.4**. -/
theorem dlmf_10_47_4 (n : ℕ) (z : ℂ) :
    sphY n z = sphPre z * besselY (n + 1 / 2) z ∧
      sphY n z = (-1) ^ (n + 1) * sphPre z * besselJ (-n - 1 / 2) z := by
  refine ⟨rfl, ?_⟩
  rw [sphY, besselY_half_odd, show (-n - 1 / 2 : ℂ) = -(n + 1 / 2) by ring]
  ring

theorem cexp_half_odd (n : ℕ) : cexp (((n : ℂ) + 1 / 2) * π * I) = (-1) ^ n * I := by
  rw [Complex.exp_mul_I, sin_half_odd, cos_half_odd, zero_add]

theorem cexp_neg_half_odd (n : ℕ) : cexp (-(((n : ℂ) + 1 / 2) * π * I)) = -((-1) ^ n * I) := by
  rw [show -(((n : ℂ) + 1 / 2) * π * I) = -(((n : ℂ) + 1 / 2) * π) * I by ring, Complex.exp_mul_I,
    sin_neg, cos_neg, sin_half_odd, cos_half_odd]
  ring

/-- **DLMF 10.47.5**. -/
theorem dlmf_10_47_5 (n : ℕ) (z : ℂ) :
    sphH1 n z = sphPre z * hankelH1 (n + 1 / 2) z ∧
      sphH1 n z = (-1) ^ (n + 1) * I * sphPre z * hankelH1 (-n - 1 / 2) z := by
  refine ⟨rfl, ?_⟩
  rw [show (-n - 1 / 2 : ℂ) = -(n + 1 / 2) by ring, dlmf_10_4_6_H1, cexp_half_odd, sphH1, pow_succ]
  linear_combination (-(sphPre z * hankelH1 (n + 1 / 2) z)) * neg_one_pow_sq n +
    (-1) ^ n * (-1) ^ n * sphPre z * hankelH1 (n + 1 / 2) z * I_sq

/-- **DLMF 10.47.6**. -/
theorem dlmf_10_47_6 (n : ℕ) (z : ℂ) :
    sphH2 n z = sphPre z * hankelH2 (n + 1 / 2) z ∧
      sphH2 n z = (-1) ^ n * I * sphPre z * hankelH2 (-n - 1 / 2) z := by
  refine ⟨rfl, ?_⟩
  rw [show (-n - 1 / 2 : ℂ) = -(n + 1 / 2) by ring, dlmf_10_4_6_H2, cexp_neg_half_odd, sphH2]
  linear_combination (-(sphPre z * hankelH2 (n + 1 / 2) z)) * neg_one_pow_sq n +
    (-1) ^ n * (-1) ^ n * sphPre z * hankelH2 (n + 1 / 2) z * I_sq

/-- **DLMF 10.47.7**. -/
theorem dlmf_10_47_7 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphI1 n z = sphPre z * besselI (n + 1 / 2) z := by rw [sphI1, ite_eq_right hz]

/-- **DLMF 10.47.8**. -/
theorem dlmf_10_47_8 (n : ℕ) (z : ℂ) : sphI2 n z = sphPre z * besselI (-n - 1 / 2) z := rfl

/-- **DLMF 10.47.9**. -/
theorem dlmf_10_47_9 (n : ℕ) (z : ℂ) :
    sphK n z = sphPre z * besselK (n + 1 / 2) z ∧ sphK n z = sphPre z * besselK (-n - 1 / 2) z := by
  refine ⟨rfl, ?_⟩
  rw [sphK, show (-n - 1 / 2 : ℂ) = -(n + 1 / 2) by ring, dlmf_10_27_4 (half_odd_not_int n),
    dlmf_10_27_4 (neg_half_odd_not_int n), neg_neg, neg_mul, sin_neg, div_neg, ← neg_div]
  ring

/-! ### Reduction to `sphW` -/

theorem sphJ_eq (n : ℕ) (z : ℂ) : sphJ n z = sphW n z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [sphW_nat_zero, sphJ, ite_eq_left rfl]
  · rw [sphJ, ite_eq_right hz, ← sphPre_mul_besselJ hz]; push_cast; rfl

theorem sphPre_zero : sphPre 0 = 0 := by
  rw [sphPre, zero_cpow (by norm_num), mul_zero]

theorem sphW_neg_zero (n : ℕ) : sphW (-n - 1) 0 = 0 := by
  rw [sphW, mul_zero, zero_zpow _ (by omega)]; ring

theorem sphY_eq (n : ℕ) (z : ℂ) : sphY n z = (-1) ^ (n + 1) * sphW (-n - 1) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [sphW_neg_zero, sphY, sphPre_zero]; ring
  · rw [(dlmf_10_47_4 n z).2, ← sphPre_mul_besselJ hz, mul_assoc]
    congr 3; push_cast; ring

theorem sphI1_eq (n : ℕ) (z : ℂ) : sphI1 n z = I ^ (-(n : ℤ)) * sphW n (I * z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [mul_zero, sphW_nat_zero, sphI1, ite_eq_left rfl]
    split_ifs with h
    · simp [h]
    · simp
  · rw [dlmf_10_47_7 n hz, ← sphPre_mul_besselI hz]; push_cast; rfl

theorem sphI2_eq (n : ℕ) (z : ℂ) : sphI2 n z = I ^ (n + 1) * sphW (-n - 1) (I * z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [mul_zero, sphW_neg_zero, sphI2, sphPre_zero]; ring
  · have h := sphPre_mul_besselI hz (-n - 1)
    rw [show -(-(n : ℤ) - 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast] at h
    rw [← h, sphI2]
    congr 2; push_cast; ring

/-! ### (iv) Interrelations -/

/-- **DLMF 10.47.10**. -/
theorem dlmf_10_47_10 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphH1 n z = sphJ n z + I * sphY n z ∧ sphH2 n z = sphJ n z - I * sphY n z := by
  rw [(dlmf_10_47_3 n hz).1, sphY, sphH1, sphH2, hankelH1, hankelH2]
  constructor <;> ring

/-- **DLMF 10.47.11**. -/
theorem dlmf_10_47_11 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphK n z = (-1) ^ (n + 1) * (1 / 2) * π * (sphI1 n z - sphI2 n z) := by
  rw [dlmf_10_47_7 n hz, sphI2, sphK, dlmf_10_27_4 (half_odd_not_int n), sin_half_odd,
    show (-n - 1 / 2 : ℂ) = -(n + 1 / 2) by ring]
  rcases neg_one_pow_eq_or ℂ n with h | h <;> rw [pow_succ, h] <;> ring

/-- **DLMF 10.47.12**, for every `z`. -/
theorem dlmf_10_47_12 (n : ℕ) (z : ℂ) :
    sphI1 n z = I ^ (-(n : ℤ)) * sphJ n (I * z) ∧ sphI2 n z = I ^ (-(n : ℤ) - 1) * sphY n (I * z) := by
  refine ⟨by rw [sphI1_eq, sphJ_eq], ?_⟩
  rw [sphI2_eq, sphY_eq, ← mul_assoc]
  congr 1
  have h : (I : ℂ) ^ (n + 1) * I ^ (n + 1) = (-1) ^ (n + 1) := by rw [← mul_pow, I_mul_I]
  rw [← h, show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    inv_mul_cancel_left₀ (pow_ne_zero _ I_ne_zero)]

/-! ### (v) Reflection formulas -/

theorem neg_one_zpow_neg_sub (n : ℕ) : (-1 : ℂ) ^ (-(n : ℤ) - 1) = (-1) ^ (n + 1) := by
  rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    ← inv_pow]
  norm_num

/-- **DLMF 10.47.14**, for every `z`. -/
theorem dlmf_10_47_14 (n : ℕ) (z : ℂ) :
    sphJ n (-z) = (-1) ^ n * sphJ n z ∧ sphY n (-z) = (-1) ^ (n + 1) * sphY n z := by
  rw [sphJ_eq, sphJ_eq, sphY_eq, sphY_eq, sphW_neg, sphW_neg, neg_one_zpow_neg_sub, zpow_natCast]
  exact ⟨rfl, rfl⟩

/-- **DLMF 10.47.15**. -/
theorem dlmf_10_47_15 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphH1 n (-z) = (-1) ^ n * sphH2 n z ∧ sphH2 n (-z) = (-1) ^ n * sphH1 n z := by
  have h := dlmf_10_47_10 n hz
  have h' := dlmf_10_47_10 n (neg_ne_zero.2 hz)
  have hr := dlmf_10_47_14 n z
  rw [h.1, h.2, h'.1, h'.2, hr.1, hr.2]
  constructor <;> ring

/-- **DLMF 10.47.16**, for every `z`. -/
theorem dlmf_10_47_16 (n : ℕ) (z : ℂ) :
    sphI1 n (-z) = (-1) ^ n * sphI1 n z ∧ sphI2 n (-z) = (-1) ^ (n + 1) * sphI2 n z := by
  have h := dlmf_10_47_12 n z
  have h' := dlmf_10_47_12 n (-z)
  have hr := dlmf_10_47_14 n (I * z)
  rw [mul_neg] at h'
  rw [h.1, h.2, h'.1, h'.2, hr.1, hr.2]
  constructor <;> ring

/-- **DLMF 10.47.17**. -/
theorem dlmf_10_47_17 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphK n (-z) = -(1 / 2) * π * (sphI1 n z + sphI2 n z) := by
  rw [dlmf_10_47_11 n (neg_ne_zero.2 hz), (dlmf_10_47_16 n z).1, (dlmf_10_47_16 n z).2, pow_succ]
  linear_combination (-(1 / 2) * π * (sphI1 n z + sphI2 n z)) * neg_one_pow_sq n

/-- **DLMF 10.47.13**. -/
theorem dlmf_10_47_13 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphK n z = -(1 / 2) * π * I ^ n * sphH1 n (I * z) ∧
      sphK n z = -(1 / 2) * π * I ^ (-(n : ℤ)) * sphH2 n (-(I * z)) := by
  have hiz : I * z ≠ 0 := mul_ne_zero I_ne_zero hz
  have hI : (I : ℂ) ^ n ≠ 0 := pow_ne_zero _ I_ne_zero
  have hsq : (I : ℂ) ^ n * I ^ n = (-1) ^ n := by rw [← mul_pow, I_mul_I]
  have h := dlmf_10_47_12 n z
  have e : sphK n z = -(1 / 2) * π * I ^ n * sphH1 n (I * z) := by
    rw [dlmf_10_47_11 n hz, (dlmf_10_47_10 n hiz).1, h.1, h.2, zpow_sub₀ I_ne_zero, zpow_neg,
      zpow_natCast, zpow_one, pow_succ, ← hsq]
    field_simp
    linear_combination (sphY n (I * z)) * I_sq
  refine ⟨e, ?_⟩
  rw [e, (dlmf_10_47_15 n hiz).2, zpow_neg, zpow_natCast, ← hsq]
  field_simp

/-! ### (ii) Entire functions -/

/-- `sphW n`, `n ≥ 0`, is entire. -/
theorem differentiable_sphW_nat (n : ℕ) : Differentiable ℂ (sphW n) := by
  have e : sphW n = fun z => z ^ n * (((√π : ℝ) : ℂ) / 2 * (1 / 2) ^ n * besselE (n + 1 / 2) z) :=
    funext fun z => by rw [sphW_eq_mul]; simp
  rw [e]
  exact (differentiable_pow n).mul ((differentiable_besselE_z _).const_mul _)

theorem sphJ_entire (n : ℕ) : Differentiable ℂ (sphJ n) := by
  rw [show sphJ n = sphW n from funext (sphJ_eq n)]; exact differentiable_sphW_nat n

theorem sphI1_entire (n : ℕ) : Differentiable ℂ (sphI1 n) := by
  rw [show sphI1 n = fun z => I ^ (-(n : ℤ)) * sphW n (I * z) from funext (sphI1_eq n)]
  exact ((differentiable_sphW_nat n).comp (differentiable_id.const_mul I)).const_mul _

/-- **DLMF §10.47(ii)**: `z^{−n}𝗃_n`, `z^{n+1}𝗒_n`, `z^{n+1}𝗁⁽¹⁾_n`, `z^{n+1}𝗁⁽²⁾_n`, `z^{−n}𝗂⁽¹⁾_n`,
`z^{n+1}𝗂⁽²⁾_n`, `z^{n+1}𝗄_n` are entire functions of `z` (after removing the singularity at `0`). -/
theorem dlmf_10_47_entire (n : ℕ) :
    ∀ f ∈ [fun z => z ^ (-(n : ℤ)) * sphJ n z, fun z => z ^ (n + 1) * sphY n z,
      fun z => z ^ (n + 1) * sphH1 n z, fun z => z ^ (n + 1) * sphH2 n z,
      fun z => z ^ (-(n : ℤ)) * sphI1 n z, fun z => z ^ (n + 1) * sphI2 n z,
      fun z => z ^ (n + 1) * sphK n z],
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ z ≠ 0, f z = F z := by
  -- `c^m ½√π 2^{-m} E_{m+½}(cz)`
  set A : ℤ → ℂ → ℂ → ℂ := fun m c z =>
    c ^ m * (((√π : ℝ) : ℂ) / 2 * (1 / 2) ^ m * besselE (m + 1 / 2) (c * z)) with hA
  have hd : ∀ m c, Differentiable ℂ (A m c) := fun m c =>
    (((differentiable_besselE_z _).comp (differentiable_id.const_mul c)).const_mul _).const_mul _
  have hp : Differentiable ℂ fun z : ℂ => z ^ (2 * n + 1) := differentiable_pow _
  have key : ∀ m c (z : ℂ), sphW m (c * z) = z ^ m * A m c z := fun m c z => by
    rw [sphW_eq_mul, mul_zpow, hA]; ring
  have key1 : ∀ m (z : ℂ), sphW m z = z ^ m * A m 1 z := fun m z => by simpa using key m 1 z
  have hz1 : ∀ z : ℂ, z ≠ 0 → z ^ (-(n : ℤ)) * z ^ (n : ℤ) = 1 := fun z hz => by
    rw [← zpow_add₀ hz, neg_add_cancel, zpow_zero]
  have hz2 : ∀ z : ℂ, z ≠ 0 → z ^ (n + 1) * z ^ (-(n : ℤ) - 1) = 1 := fun z hz => by
    rw [← zpow_natCast, ← zpow_add₀ hz]; push_cast; rw [show (n : ℤ) + 1 + (-n - 1) = 0 by ring, zpow_zero]
  have hz3 : ∀ z : ℂ, z ^ (n + 1) * z ^ (n : ℤ) = z ^ (2 * n + 1) := fun z => by
    rw [zpow_natCast, ← pow_add]; congr 1; ring
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨A n 1, hd _ _, fun z hz => ?_⟩
    beta_reduce
    rw [sphJ_eq, key1]; linear_combination (A n 1 z) * hz1 z hz
  · refine ⟨fun z => (-1) ^ (n + 1) * A (-n - 1) 1 z, (hd _ _).const_mul _, fun z hz => ?_⟩
    beta_reduce
    rw [sphY_eq, key1]; linear_combination ((-1) ^ (n + 1) * A (-n - 1) 1 z) * hz2 z hz
  · refine ⟨fun z => z ^ (2 * n + 1) * A n 1 z + I * ((-1) ^ (n + 1) * A (-n - 1) 1 z),
      (hp.mul (hd _ _)).add (((hd _ _).const_mul _).const_mul _), fun z hz => ?_⟩
    beta_reduce
    rw [(dlmf_10_47_10 n hz).1, sphJ_eq, sphY_eq, key1, key1]
    linear_combination (I * (-1) ^ (n + 1) * A (-n - 1) 1 z) * hz2 z hz + A n 1 z * hz3 z
  · refine ⟨fun z => z ^ (2 * n + 1) * A n 1 z - I * ((-1) ^ (n + 1) * A (-n - 1) 1 z),
      (hp.mul (hd _ _)).sub (((hd _ _).const_mul _).const_mul _), fun z hz => ?_⟩
    beta_reduce
    rw [(dlmf_10_47_10 n hz).2, sphJ_eq, sphY_eq, key1, key1]
    linear_combination (-(I * (-1) ^ (n + 1) * A (-n - 1) 1 z)) * hz2 z hz + A n 1 z * hz3 z
  · refine ⟨fun z => I ^ (-(n : ℤ)) * A n I z, (hd _ _).const_mul _, fun z hz => ?_⟩
    beta_reduce
    rw [sphI1_eq, key]; linear_combination (I ^ (-(n : ℤ)) * A n I z) * hz1 z hz
  · refine ⟨fun z => I ^ (n + 1) * A (-n - 1) I z, (hd _ _).const_mul _, fun z hz => ?_⟩
    beta_reduce
    rw [sphI2_eq, key]; linear_combination (I ^ (n + 1) * A (-n - 1) I z) * hz2 z hz
  · refine ⟨fun z => (-1) ^ (n + 1) * (1 / 2) * π * (z ^ (2 * n + 1) * (I ^ (-(n : ℤ)) * A n I z) -
      I ^ (n + 1) * A (-n - 1) I z), ((hp.mul ((hd _ _).const_mul _)).sub ((hd _ _).const_mul _)).const_mul _,
      fun z hz => ?_⟩
    beta_reduce
    rw [dlmf_10_47_11 n hz, sphI1_eq, sphI2_eq, key, key]
    linear_combination ((-1) ^ (n + 1) * (1 / 2) * π * (I ^ (-(n : ℤ)) * A n I z)) * hz3 z -
      ((-1) ^ (n + 1) * (1 / 2) * π * (I ^ (n + 1) * A (-n - 1) I z)) * hz2 z hz

/-! ### (i) Differential equations -/

/-- `A·sphW n(cz) + B·sphW (−n−1)(cz)` solves `w″ + (2/z)w′ + (c² − n(n+1)/z²)w = 0` for `z ≠ 0`. -/
theorem sph_isODESolution (n : ℕ) {c : ℂ} (hc : c ≠ 0) (A B : ℂ) {f : ℂ → ℂ}
    (hf : ∀ z ≠ 0, f z = A * sphW n (c * z) + B * sphW (-n - 1) (c * z)) :
    IsODESolution {0}ᶜ (fun z => 2 / z) (fun z => c ^ 2 - n * (n + 1) / z ^ 2) f := by
  have hl : ∀ z : ℂ, HasDerivAt (fun w => c * w) c z := fun z => by
    simpa using (hasDerivAt_id z).const_mul c
  have hne : ∀ z : ℂ, z ≠ 0 → c * z ≠ 0 := fun z hz => mul_ne_zero hc hz
  set f1 : ℂ → ℂ := fun z => A * (sphW1 n (c * z) * c) + B * (sphW1 (-n - 1) (c * z) * c) with hf1
  set f2 : ℂ → ℂ := fun z => A * (sphW2 n (c * z) * c * c) + B * (sphW2 (-n - 1) (c * z) * c * c) with hf2
  have hev : ∀ z : ℂ, z ≠ 0 → ∀ᶠ w in 𝓝 z, w ≠ 0 := fun z hz => isOpen_ne.mem_nhds hz
  have h1 : ∀ z : ℂ, z ≠ 0 → HasDerivAt f (f1 z) z := fun z hz => by
    refine HasDerivAt.congr_of_eventuallyEq ?_ ((hev z hz).mono fun w hw => hf w hw)
    exact (((hasDerivAt_sphW n (hne z hz)).comp z (hl z)).const_mul A).add
      (((hasDerivAt_sphW (-n - 1) (hne z hz)).comp z (hl z)).const_mul B)
  have h2 : ∀ z : ℂ, z ≠ 0 → HasDerivAt f1 (f2 z) z := fun z hz =>
    ((((hasDerivAt_sphW1 n (hne z hz)).comp z (hl z)).mul_const c).const_mul A).add
      ((((hasDerivAt_sphW1 (-n - 1) (hne z hz)).comp z (hl z)).mul_const c).const_mul B)
  refine ⟨fun z hz => (h1 z hz).differentiableAt.differentiableWithinAt, fun z (hz : z ≠ 0) => ?_⟩
  have e1 : deriv f =ᶠ[𝓝 z] f1 := (hev z hz).mono fun w hw => (h1 w hw).deriv
  rw [e1.deriv_eq, (h2 z hz).deriv, (h1 z hz).deriv, hf z hz]
  have o1 := sphW_ode n (hne z hz)
  have o2 := sphW_ode (-n - 1) (hne z hz)
  simp only [hf1, hf2]
  push_cast at o1 o2 ⊢
  field_simp
  linear_combination A * o1 + B * o2

/-- 10.47.1 divided by `z²`: `w″ + (2/z)w′ + (1 − n(n+1)/z²)w = 0`, `z ≠ 0`. -/
def IsSphBesselSol (n : ℕ) (w : ℂ → ℂ) : Prop :=
  IsODESolution {0}ᶜ (fun z => 2 / z) (fun z => 1 - n * (n + 1) / z ^ 2) w

/-- 10.47.2 divided by `z²`: `w″ + (2/z)w′ − (1 + n(n+1)/z²)w = 0`, `z ≠ 0`. -/
def IsModSphBesselSol (n : ℕ) (w : ℂ → ℂ) : Prop :=
  IsODESolution {0}ᶜ (fun z => 2 / z) (fun z : ℂ => -(1 + n * (n + 1) / z ^ 2)) w

theorem IsSphBesselSol.eq {n : ℕ} {w : ℂ → ℂ} (h : IsSphBesselSol n w) {z : ℂ} (hz : z ≠ 0) :
    z ^ 2 * deriv (deriv w) z + 2 * z * deriv w z + (z ^ 2 - n * (n + 1)) * w z = 0 := by
  have h1 := h.2 z hz
  field_simp at h1
  linear_combination h1

theorem IsModSphBesselSol.eq {n : ℕ} {w : ℂ → ℂ} (h : IsModSphBesselSol n w) {z : ℂ} (hz : z ≠ 0) :
    z ^ 2 * deriv (deriv w) z + 2 * z * deriv w z - (z ^ 2 + n * (n + 1)) * w z = 0 := by
  have h1 := h.2 z hz
  field_simp at h1
  linear_combination h1

theorem isSphBesselSol_of (n : ℕ) (A B : ℂ) {f : ℂ → ℂ}
    (hf : ∀ z ≠ 0, f z = A * sphW n z + B * sphW (-n - 1) z) : IsSphBesselSol n f := by
  have h := sph_isODESolution n one_ne_zero A B (f := f) fun z hz => by rw [one_mul]; exact hf z hz
  rwa [one_pow] at h

theorem isModSphBesselSol_of (n : ℕ) (A B : ℂ) {f : ℂ → ℂ}
    (hf : ∀ z ≠ 0, f z = A * sphW n (I * z) + B * sphW (-n - 1) (I * z)) : IsModSphBesselSol n f := by
  have h := sph_isODESolution n I_ne_zero A B hf
  rwa [show (fun z : ℂ => I ^ 2 - n * (n + 1) / z ^ 2) = fun z : ℂ => -(1 + n * (n + 1) / z ^ 2) from
    funext fun z => by rw [I_sq]; ring] at h

theorem isSphBesselSol_sph (n : ℕ) : IsSphBesselSol n (sphJ n) ∧ IsSphBesselSol n (sphY n) ∧
    IsSphBesselSol n (sphH1 n) ∧ IsSphBesselSol n (sphH2 n) := by
  refine ⟨isSphBesselSol_of n 1 0 fun z _ => by rw [sphJ_eq]; ring,
    isSphBesselSol_of n 0 ((-1) ^ (n + 1)) fun z _ => by rw [sphY_eq]; ring,
    isSphBesselSol_of n 1 (I * (-1) ^ (n + 1)) fun z hz => ?_,
    isSphBesselSol_of n 1 (-(I * (-1) ^ (n + 1))) fun z hz => ?_⟩
  · rw [(dlmf_10_47_10 n hz).1, sphJ_eq, sphY_eq]; ring
  · rw [(dlmf_10_47_10 n hz).2, sphJ_eq, sphY_eq]; ring

theorem isModSphBesselSol_sph (n : ℕ) : IsModSphBesselSol n (sphI1 n) ∧ IsModSphBesselSol n (sphI2 n) ∧
    IsModSphBesselSol n (sphK n) ∧ IsModSphBesselSol n (fun z => sphK n (-z)) := by
  refine ⟨isModSphBesselSol_of n (I ^ (-(n : ℤ))) 0 fun z _ => by rw [sphI1_eq]; ring,
    isModSphBesselSol_of n 0 (I ^ (n + 1)) fun z _ => by rw [sphI2_eq]; ring,
    isModSphBesselSol_of n ((-1) ^ (n + 1) * (1 / 2) * π * I ^ (-(n : ℤ)))
      (-((-1) ^ (n + 1) * (1 / 2) * π * I ^ (n + 1))) fun z hz => ?_,
    isModSphBesselSol_of n (-(1 / 2) * π * I ^ (-(n : ℤ))) (-(1 / 2) * π * I ^ (n + 1)) fun z hz => ?_⟩
  · rw [dlmf_10_47_11 n hz, sphI1_eq, sphI2_eq]; ring
  · rw [dlmf_10_47_17 n hz, sphI1_eq, sphI2_eq]; ring

/-- **DLMF 10.47.1**: `z²w″ + 2zw′ + (z² − n(n+1))w = 0` for `w = 𝗃_n, 𝗒_n, 𝗁⁽¹⁾_n, 𝗁⁽²⁾_n`, `z ≠ 0`. -/
theorem dlmf_10_47_1 (n : ℕ) {w : ℂ → ℂ} (hw : w ∈ [sphJ n, sphY n, sphH1 n, sphH2 n]) {z : ℂ}
    (hz : z ≠ 0) : z ^ 2 * deriv (deriv w) z + 2 * z * deriv w z + (z ^ 2 - n * (n + 1)) * w z = 0 := by
  have h := isSphBesselSol_sph n
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  exacts [h.1.eq hz, h.2.1.eq hz, h.2.2.1.eq hz, h.2.2.2.eq hz]

/-- **DLMF 10.47.2**: `z²w″ + 2zw′ − (z² + n(n+1))w = 0` for `w = 𝗂⁽¹⁾_n, 𝗂⁽²⁾_n, 𝗄_n`, `z ≠ 0`. -/
theorem dlmf_10_47_2 (n : ℕ) {w : ℂ → ℂ} (hw : w ∈ [sphI1 n, sphI2 n, sphK n]) {z : ℂ}
    (hz : z ≠ 0) : z ^ 2 * deriv (deriv w) z + 2 * z * deriv w z - (z ^ 2 + n * (n + 1)) * w z = 0 := by
  have h := isModSphBesselSol_sph n
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  exacts [h.1.eq hz, h.2.1.eq hz, h.2.2.1.eq hz]

/-! ### (i) Singularities -/

/-- `z = 0` is a regular singularity of `w″ + (2/z)w′ + (s − N/z²)w = 0`. -/
theorem sph_regular (s N : ℂ) : IsRegularSingularity (fun z => 2 / z) (fun z => s - N / z ^ 2) 0 := by
  refine ⟨fun h => ?_, ⟨fun _ => 2, analyticAt_const, ?_⟩, fun z => s * z ^ 2 - N, by fun_prop, ?_⟩
  · have ht : Tendsto (fun z : ℂ => z * (2 / z)) (𝓝[≠] 0) (𝓝 (0 * (2 / 0))) :=
      (continuousAt_id.mul h.1.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun z : ℂ => z * (2 / z)) (𝓝[≠] 0) (𝓝 2) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z (hz : z ≠ 0) => by
        field_simp)
    have := tendsto_nhds_unique ht h1
    norm_num at this
  · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    field_simp; ring
  · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    field_simp; ring

/-- The indicial polynomial of `w″ + (2/z)w′ + (s − n(n+1)/z²)w = 0` at `0` is `(α − n)(α + n + 1)`. -/
theorem sph_indices (s : ℂ) (n : ℕ) :
    ∃ fc gc : ℕ → ℂ, FrobeniusData (fun z => 2 / z) (fun z => s - n * (n + 1) / z ^ 2) 0 1 fc gc ∧
      ∀ α, indicial fc gc α = (α - n) * (α - (-n - 1)) := by
  set fc : ℕ → ℂ := fun k => if k = 0 then 2 else 0
  set gc : ℕ → ℂ := fun k => if k = 0 then -(n * (n + 1)) else if k = 2 then s else 0
  have hf : ∀ z : ℂ, ∀ k ∉ ({0} : Finset ℕ), fc k * (z - 0) ^ k = 0 := fun z k hk => by
    simp only [Finset.mem_singleton] at hk; simp [fc, hk]
  have hg : ∀ z : ℂ, ∀ k ∉ ({0, 2} : Finset ℕ), gc k * (z - 0) ^ k = 0 := fun z k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [gc, hk.1, hk.2]
  refine ⟨fc, gc, ⟨one_pos, fun z _ => ?_, fun z _ => ?_, fun z _ hz => ?_, fun z _ hz => ?_⟩,
    fun α => ?_⟩
  · exact summable_of_ne_finset_zero (s := {0}) fun k hk => by rw [hf z k hk, norm_zero]
  · exact summable_of_ne_finset_zero (s := {0, 2}) fun k hk => by rw [hg z k hk, norm_zero]
  · rw [tsum_eq_sum (s := {0}) (hf z)]
    simp [fc]
  · rw [tsum_eq_sum (s := {0, 2}) (hg z), Finset.sum_pair (by norm_num)]
    simp only [gc, sub_zero, pow_zero, mul_one, ↓reduceIte, OfNat.ofNat_ne_zero]
    field_simp
    ring
  · simp only [indicial, fc, gc, ↓reduceIte]; ring

/-- `z = ∞` is an irregular singularity of rank `1` of `w″ + (2/z)w′ + (s − N/z²)w = 0`, `s ≠ 0`. -/
theorem sph_infinity {s : ℂ} (hs : s ≠ 0) (N : ℂ) :
    HasRank (infinityF fun z => 2 / z) (infinityG fun z => s - N / z ^ 2) 0 1 ∧
      IsIrregularSingularity (infinityF fun z => 2 / z) (infinityG fun z => s - N / z ^ 2) 0 := by
  set fc : ℕ → ℂ := fun k => if k = 1 then 2 else 0
  set gc : ℕ → ℂ := fun k => if k = 0 then s else if k = 2 then -N else 0
  have hf : ∀ k ∉ ({1} : Finset ℕ), fc k = 0 := fun k hk => by
    simp only [Finset.mem_singleton] at hk; simp [fc, hk]
  have hg : ∀ k ∉ ({0, 2} : Finset ℕ), gc k = 0 := fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [gc, hk.1, hk.2]
  have D : RankOneData (fun z => 2 / z) (fun z => s - N / z ^ 2) 1 fc gc := by
    refine ⟨one_pos, hasRadiusGE_of_finite _ hf _, hasRadiusGE_of_finite _ hg _,
      fun z _ => ?_, fun z _ => ?_⟩
    · rw [powerSeriesSum, tsum_eq_sum (s := {1}) fun k hk => by rw [hf k hk, zero_mul]]
      simp [fc, div_eq_mul_inv]
    · rw [powerSeriesSum, tsum_eq_sum (s := {0, 2}) fun k hk => by rw [hg k hk, zero_mul],
        Finset.sum_pair (by norm_num)]
      simp only [gc, pow_zero, mul_one, ↓reduceIte, OfNat.ofNat_ne_zero]
      field_simp
      ring
  have h : fc 0 ≠ 0 ∨ gc 0 ≠ 0 ∨ gc 1 ≠ 0 := Or.inr (Or.inl (by simp [gc, hs]))
  exact ⟨D.hasRank_one_iff.mpr h, D.isIrregularSingularity h⟩

/-- **DLMF §10.47(i)**, 10.47.1: `z = 0` is a regular singularity with indices `n`, `−n−1`; `z = ∞` is an
irregular singularity of rank `1`. -/
theorem dlmf_10_47_1_singularities (n : ℕ) :
    IsRegularSingularity (fun z => 2 / z) (fun z => 1 - n * (n + 1) / z ^ 2) 0 ∧
    (∃ fc gc : ℕ → ℂ, FrobeniusData (fun z => 2 / z) (fun z => 1 - n * (n + 1) / z ^ 2) 0 1 fc gc ∧
      ∀ α, indicial fc gc α = (α - n) * (α - (-n - 1))) ∧
    HasRank (infinityF fun z => 2 / z) (infinityG fun z => 1 - n * (n + 1) / z ^ 2) 0 1 ∧
    IsIrregularSingularity (infinityF fun z => 2 / z) (infinityG fun z => 1 - n * (n + 1) / z ^ 2) 0 :=
  ⟨sph_regular 1 _, sph_indices 1 n, sph_infinity one_ne_zero _⟩

/-- **DLMF §10.47(i)**, 10.47.2: the same singularities. -/
theorem dlmf_10_47_2_singularities (n : ℕ) :
    IsRegularSingularity (fun z => 2 / z) (fun z : ℂ => -(1 + n * (n + 1) / z ^ 2)) 0 ∧
    (∃ fc gc : ℕ → ℂ, FrobeniusData (fun z => 2 / z) (fun z : ℂ => -(1 + n * (n + 1) / z ^ 2)) 0 1 fc gc ∧
      ∀ α, indicial fc gc α = (α - n) * (α - (-n - 1))) ∧
    HasRank (infinityF fun z => 2 / z) (infinityG fun z : ℂ => -(1 + n * (n + 1) / z ^ 2)) 0 1 ∧
    IsIrregularSingularity (infinityF fun z => 2 / z) (infinityG fun z : ℂ => -(1 + n * (n + 1) / z ^ 2)) 0 := by
  have e : (fun z : ℂ => -(1 + n * (n + 1) / z ^ 2)) = fun z : ℂ => -1 - n * (n + 1) / z ^ 2 :=
    funext fun z => by ring
  rw [e]
  exact ⟨sph_regular (-1) _, sph_indices (-1) n, sph_infinity (neg_ne_zero.2 one_ne_zero) _⟩

/-! ### (iii) Numerically satisfactory pairs -/

/-- `z e^z 𝗄_n(z) → ½π` as `z → ∞` in any manner. -/
theorem sphK_at_infty (n : ℕ) :
    Tendsto (fun z : ℂ => z * cexp z * sphK n z) (Bornology.cobounded ℂ) (𝓝 (π / 2)) := by
  have h := (dlmf_10_25_3_principal (n + 1 / 2)).const_mul (π / 2 : ℂ)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop 0] with z hz
  have hz0 : z ≠ 0 := norm_pos_iff.1 hz
  have h1 : z * z ^ (-(1 / 2) : ℂ) = z ^ (1 / 2 : ℂ) := by
    nth_rewrite 1 [← cpow_one z]
    rw [← cpow_add _ _ hz0]; norm_num
  rw [sphK, sphPre, ← sqrt_two_div_pi_mul, ← h1]
  ring

/-- `z e^{−iz} 𝗁⁽¹⁾_n(z) → i^{−n−1}` as `z → ∞` in any manner. -/
theorem sphH1_at_infty (n : ℕ) :
    Tendsto (fun z : ℂ => z * cexp (-(I * z)) * sphH1 n z) (Bornology.cobounded ℂ)
      (𝓝 (I ^ (-(n : ℤ) - 1))) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : (I : ℂ) ^ n ≠ 0 := pow_ne_zero _ I_ne_zero
  have ht : Tendsto (fun z : ℂ => -(I * z)) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa using tendsto_norm_cobounded_atTop (E := ℂ)
  have h := ((sphK_at_infty n).comp ht).const_mul (2 / π * (I ^ n)⁻¹ * I⁻¹)
  have e : (2 / π * (I ^ n)⁻¹ * I⁻¹ : ℂ) * (π / 2) = I ^ (-(n : ℤ) - 1) := by
    rw [zpow_sub₀ I_ne_zero, zpow_neg, zpow_natCast, zpow_one]; field_simp
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop 0] with z hz
  have hz0 : z ≠ 0 := norm_pos_iff.1 hz
  have h1 := (dlmf_10_47_13 n (z := -(I * z)) (neg_ne_zero.2 (mul_ne_zero I_ne_zero hz0))).1
  rw [show I * -(I * z) = z by linear_combination (-z) * I_sq] at h1
  rw [Function.comp, h1]
  field_simp

/-- `z e^{iz} 𝗁⁽²⁾_n(z) → i^{n+1}` as `z → ∞` in any manner. -/
theorem sphH2_at_infty (n : ℕ) :
    Tendsto (fun z : ℂ => z * cexp (I * z) * sphH2 n z) (Bornology.cobounded ℂ) (𝓝 (I ^ (n + 1))) := by
  have ht : Tendsto (fun z : ℂ => -z) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa using tendsto_norm_cobounded_atTop (E := ℂ)
  have h := ((sphH1_at_infty n).comp ht).const_mul (-(-1) ^ n)
  have hsq : (I : ℂ) ^ (n + 1) * I ^ (n + 1) = (-1) ^ (n + 1) := by rw [← mul_pow, I_mul_I]
  have e : (-(-1) ^ n : ℂ) * I ^ (-(n : ℤ) - 1) = I ^ (n + 1) := by
    rw [show (-(-1) ^ n : ℂ) = (-1) ^ (n + 1) by rw [pow_succ]; ring, ← hsq,
      show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ I_ne_zero), mul_one]
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop 0] with z hz
  have hz0 : z ≠ 0 := norm_pos_iff.1 hz
  rw [Function.comp, (dlmf_10_47_15 n hz0).1, show -(I * -z) = I * z by ring]
  linear_combination (z * cexp (I * z) * sphH2 n z) * neg_one_pow_sq n

/-- `𝗂⁽¹⁾_n(z) = −(𝗄_n(−z) + (−1)^n 𝗄_n(z))/π`. -/
theorem sphI1_eq_sphK (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphI1 n z = -(sphK n (-z) + (-1) ^ n * sphK n z) / π := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [dlmf_10_47_17 n hz, dlmf_10_47_11 n hz, pow_succ]
  field_simp
  linear_combination (sphI2 n z - sphI1 n z) * neg_one_pow_sq n

/-- `z e^{−z} 𝗂⁽¹⁾_n(z) → ½` as `z → ∞` with `ℜz → +∞`: there `𝗂⁽¹⁾_n` is dominant and `𝗄_n` recessive. -/
theorem sphI1_at_infty (n : ℕ) :
    Tendsto (fun z : ℂ => z * cexp (-z) * sphI1 n z) (comap re atTop) (𝓝 (1 / 2)) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hc : comap re atTop ≤ Bornology.cobounded ℂ := by
    rw [← tendsto_id', ← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_atTop_mono (fun z => (le_abs_self _).trans (abs_re_le_norm z)) tendsto_comap
  have hn : Tendsto (fun z : ℂ => -z) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa using tendsto_norm_cobounded_atTop (E := ℂ)
  have h1 := ((sphK_at_infty n).comp hn).mono_left hc
  have h2 := (sphK_at_infty n).mono_left hc
  have h3 : Tendsto (fun z : ℂ => cexp (-(2 * z))) (comap re atTop) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Complex.norm_exp, neg_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_comap.const_mul_atTop two_pos)
  have h := (h1.sub ((h3.mul h2).const_mul ((-1) ^ n))).const_mul (1 / π : ℂ)
  have e : (1 / π : ℂ) * (π / 2 - (-1) ^ n * (0 * (π / 2))) = 1 / 2 := by field_simp; ring
  rw [e] at h
  refine h.congr' ?_
  have hne : ∀ᶠ z : ℂ in comap re atTop, z ≠ 0 :=
    (tendsto_comap.eventually_gt_atTop 0).mono fun z hz h0 => by rw [h0] at hz; simp at hz
  filter_upwards [hne] with z hz
  have he : cexp (-(2 * z)) * cexp z = cexp (-z) := by rw [← Complex.exp_add]; congr 1; ring
  rw [sphI1_eq_sphK n hz, Function.comp, ← he]
  field_simp
  ring_nf

/-- `z^{−n}`-behaviour at `0`: `𝗃_n(z)/z^n → ½√π 2^{−n}/Γ(n + 3/2)`, `𝗂⁽¹⁾_n(z)/z^n →` the same. -/
theorem sphJ_sphI1_at_zero (n : ℕ) :
    Tendsto (fun z : ℂ => sphJ n z / z ^ n) (𝓝[≠] 0)
      (𝓝 (((√π : ℝ) : ℂ) / 2 * (1 / 2) ^ n * (Gamma (n + 3 / 2))⁻¹)) ∧
    Tendsto (fun z : ℂ => sphI1 n z / z ^ n) (𝓝[≠] 0)
      (𝓝 (((√π : ℝ) : ℂ) / 2 * (1 / 2) ^ n * (Gamma (n + 3 / 2))⁻¹)) := by
  have hE : ∀ c : ℂ, Tendsto (fun z : ℂ => ((√π : ℝ) : ℂ) / 2 * (1 / 2) ^ n * besselE (n + 1 / 2) (c * z))
      (𝓝[≠] 0) (𝓝 (((√π : ℝ) : ℂ) / 2 * (1 / 2) ^ n * (Gamma (n + 3 / 2))⁻¹)) := fun c => by
    have h := (((differentiable_besselE_z (n + 1 / 2)).comp (differentiable_id.const_mul c)).const_mul
      (((√π : ℝ) : ℂ) / 2 * (1 / 2) ^ n)).continuous.tendsto 0
    simp only [Function.comp, id, mul_zero, besselE_zero_arg] at h
    rw [show (n : ℂ) + 1 / 2 + 1 = n + 3 / 2 by ring] at h
    exact h.mono_left nhdsWithin_le_nhds
  constructor
  · refine (hE 1).congr' (eventually_nhdsWithin_of_forall fun z (hz : z ≠ 0) => ?_)
    have := pow_ne_zero n hz
    beta_reduce
    rw [sphJ_eq, sphW_eq_mul]
    simp only [zpow_natCast, one_mul, Int.cast_natCast]
    field_simp
  · refine (hE I).congr' (eventually_nhdsWithin_of_forall fun z (hz : z ≠ 0) => ?_)
    have := pow_ne_zero n hz
    have hI : (I : ℂ) ^ n ≠ 0 := pow_ne_zero _ I_ne_zero
    beta_reduce
    rw [sphI1_eq, sphW_eq_mul]
    simp only [zpow_neg, zpow_natCast, mul_pow, Int.cast_natCast]
    field_simp

/-- `1/Γ(½ − n) = (−1)^n Γ(n + ½)/π`. -/
theorem inv_Gamma_half_sub (n : ℕ) :
    (Gamma (1 / 2 - n))⁻¹ = (-1) ^ n * Gamma (n + 1 / 2) / π := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h := Complex.Gamma_mul_Gamma_one_sub ((n : ℂ) + 1 / 2)
  rw [show (1 : ℂ) - (n + 1 / 2) = 1 / 2 - n by ring, mul_comm (π : ℂ), sin_half_odd] at h
  have hG : Gamma (1 / 2 - (n : ℂ)) ≠ 0 := Complex.Gamma_ne_zero fun m hm =>
    half_odd_not_int 0 (n - m) (by push_cast; linear_combination hm)
  have h1 : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [eq_div_iff h1] at h
  rw [eq_div_iff hπ, inv_mul_eq_iff_eq_mul₀ hG]
  linear_combination -h

theorem Gamma_nat_half_ne (n : ℕ) : Gamma ((n : ℂ) + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero fun m hm =>
  half_odd_not_int n (-m) (by push_cast; exact hm)

/-- `z^{n+1}𝗒_n(z) → −2^n Γ(n + ½)/√π` and `z^{n+1}𝗄_n(z) → 2^{n−1}√π Γ(n + ½)` as `z → 0`. -/
theorem sphY_sphK_at_zero (n : ℕ) :
    Tendsto (fun z : ℂ => z ^ (n + 1) * sphY n z) (𝓝[≠] 0)
      (𝓝 (-(2 ^ n * Gamma (n + 1 / 2) / ((√π : ℝ) : ℂ)))) ∧
    Tendsto (fun z : ℂ => z ^ (n + 1) * sphK n z) (𝓝[≠] 0)
      (𝓝 (2 ^ n / 2 * ((√π : ℝ) : ℂ) * Gamma (n + 1 / 2))) := by
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hs2 : ((√π : ℝ) : ℂ) * ((√π : ℝ) : ℂ) = π := by exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
  have hE : ∀ c : ℂ, Tendsto (fun z : ℂ => ((√π : ℝ) : ℂ) * 2 ^ n * besselE (-n - 1 / 2) (c * z))
      (𝓝[≠] 0) (𝓝 ((-1) ^ n * (2 ^ n * Gamma (n + 1 / 2) / ((√π : ℝ) : ℂ)))) := fun c => by
    have h := (((differentiable_besselE_z (-n - 1 / 2)).comp (differentiable_id.const_mul c)).const_mul
      (((√π : ℝ) : ℂ) * 2 ^ n)).continuous.tendsto 0
    simp only [Function.comp, id, mul_zero, besselE_zero_arg] at h
    rw [show -(n : ℂ) - 1 / 2 + 1 = 1 / 2 - n by ring, inv_Gamma_half_sub, ← hs2] at h
    rw [show ((-1) ^ n * (2 ^ n * Gamma (n + 1 / 2) / ((√π : ℝ) : ℂ)) : ℂ) = ((√π : ℝ) : ℂ) * 2 ^ n *
      ((-1) ^ n * Gamma (n + 1 / 2) / (((√π : ℝ) : ℂ) * ((√π : ℝ) : ℂ))) by field_simp]
    exact h.mono_left nhdsWithin_le_nhds
  have hW : ∀ c z : ℂ, z ≠ 0 → z ^ (n + 1) * sphW (-n - 1) (c * z) =
      (c ^ (n + 1))⁻¹ * (((√π : ℝ) : ℂ) * 2 ^ n * besselE (-n - 1 / 2) (c * z)) := fun c z hz => by
    rw [sphW_eq_mul, show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_neg,
      zpow_natCast, zpow_natCast, mul_pow, show ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℂ) + 1 / 2 = -n - 1 / 2 by
        push_cast; ring, div_pow, one_pow, one_div, inv_inv, pow_succ (2 : ℂ)]
    have := pow_ne_zero (n + 1) hz
    field_simp
  constructor
  · have h := (hE 1).const_mul ((-1) ^ (n + 1))
    have e : ((-1) ^ (n + 1) : ℂ) * ((-1) ^ n * (2 ^ n * Gamma (n + 1 / 2) / ((√π : ℝ) : ℂ))) =
        -(2 ^ n * Gamma (n + 1 / 2) / ((√π : ℝ) : ℂ)) := by
      rw [pow_succ]
      linear_combination (-(2 ^ n * Gamma (n + 1 / 2) / ((√π : ℝ) : ℂ))) * neg_one_pow_sq n
    rw [e] at h
    refine h.congr' (eventually_nhdsWithin_of_forall fun z (hz : z ≠ 0) => ?_)
    have := hW 1 z hz
    rw [one_mul, one_pow, inv_one, one_mul] at this
    beta_reduce
    rw [sphY_eq, one_mul, ← this]; ring
  · have h0 : Tendsto (fun z : ℂ => z ^ (n + 1) * sphI1 n z) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous fun z : ℂ => z ^ (n + 1) * sphI1 n z :=
        (continuous_pow (n + 1)).mul (sphI1_entire n).continuous
      have := hc.tendsto 0
      rw [zero_pow n.succ_ne_zero, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h := (h0.sub (hE I)).const_mul ((-1) ^ (n + 1) * (1 / 2) * (π : ℂ))
    have e : ((-1) ^ (n + 1) * (1 / 2) * π : ℂ) *
        (0 - (-1) ^ n * (2 ^ n * Gamma (n + 1 / 2) / ((√π : ℝ) : ℂ))) =
        2 ^ n / 2 * ((√π : ℝ) : ℂ) * Gamma (n + 1 / 2) := by
      rw [pow_succ, ← hs2]
      generalize Gamma ((n : ℂ) + 1 / 2) = G
      field_simp
      linear_combination (G * 2 ^ n) * neg_one_pow_sq n
    rw [e] at h
    refine h.congr' (eventually_nhdsWithin_of_forall fun z (hz : z ≠ 0) => ?_)
    have h2 := hW I z hz
    have hI : (I : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ I_ne_zero
    have h3 : ((√π : ℝ) : ℂ) * 2 ^ n * besselE (-n - 1 / 2) (I * z) =
        I ^ (n + 1) * (z ^ (n + 1) * sphW (-n - 1) (I * z)) := by rw [h2]; field_simp
    beta_reduce
    rw [h3, dlmf_10_47_11 n hz, sphI2_eq]; ring

/-- Functions of the orders `z^n` and `z^{−n−1}` at `0` are linearly independent. -/
theorem linearIndependent_of_orders {n : ℕ} {f g : ℂ → ℂ} {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hf : Tendsto (fun z : ℂ => f z / z ^ n) (𝓝[≠] 0) (𝓝 p))
    (hg : Tendsto (fun z : ℂ => z ^ (n + 1) * g z) (𝓝[≠] 0) (𝓝 q)) {a b : ℂ}
    (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), a * f z + b * g z = 0) : a = 0 ∧ b = 0 := by
  have hpow : Tendsto (fun z : ℂ => z ^ (2 * n + 1)) (𝓝[≠] 0) (𝓝 0) := by
    have := (continuous_pow (M := ℂ) (2 * n + 1)).tendsto 0
    rw [zero_pow (by omega)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 := ((hpow.mul hf).const_mul a).add (hg.const_mul b)
  have h2 : Tendsto (fun _ : ℂ => (0 : ℂ)) (𝓝[≠] 0) (𝓝 (a * (0 * p) + b * q)) := by
    refine h1.congr' ?_
    filter_upwards [h, self_mem_nhdsWithin] with z hz (hz0 : z ≠ 0)
    have h3 : z ^ (2 * n + 1) * (f z / z ^ n) = z ^ (n + 1) * f z := by
      rw [show 2 * n + 1 = n + 1 + n by ring, pow_add _ (n + 1)]
      have := pow_ne_zero n hz0
      field_simp
    rw [h3]; linear_combination z ^ (n + 1) * hz
  have hb : b = 0 := by
    have := tendsto_nhds_unique h2 tendsto_const_nhds
    simpa [hq] using this
  refine ⟨?_, hb⟩
  have h4 : Tendsto (fun _ : ℂ => (0 : ℂ)) (𝓝[≠] 0) (𝓝 (a * p)) := by
    refine (hf.const_mul a).congr' ?_
    filter_upwards [h] with z hz
    rw [hb, zero_mul, add_zero] at hz
    rw [← mul_div_assoc, hz, zero_div]
  have := tendsto_nhds_unique h4 tendsto_const_nhds
  simpa [hp] using this

/-- `𝗃_n, 𝗒_n` are linearly independent, and so are the pairs of §10.47(iii) for 10.47.2:
`𝗂⁽¹⁾_n(z), 𝗄_n(z)` and `𝗂⁽¹⁾_n(z), 𝗄_n(−z)`. -/
theorem sph_linearIndependent (n : ℕ) {a b : ℂ} :
    ((∀ z ≠ 0, a * sphJ n z + b * sphY n z = 0) → a = 0 ∧ b = 0) ∧
    ((∀ z ≠ 0, a * sphI1 n z + b * sphK n z = 0) → a = 0 ∧ b = 0) ∧
    ((∀ z ≠ 0, a * sphI1 n z + b * sphK n (-z) = 0) → a = 0 ∧ b = 0) := by
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hG := Gamma_nat_half_ne n
  have hG' : Gamma ((n : ℂ) + 3 / 2) ≠ 0 := by
    have := Gamma_nat_half_ne (n + 1)
    rwa [show ((n + 1 : ℕ) : ℂ) + 1 / 2 = n + 3 / 2 by push_cast; ring] at this
  have hp : ((√π : ℝ) : ℂ) / 2 * (1 / 2) ^ n * (Gamma ((n : ℂ) + 3 / 2))⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero hs two_ne_zero) (pow_ne_zero _ (by norm_num))) (inv_ne_zero hG')
  have hk : (2 : ℂ) ^ n / 2 * ((√π : ℝ) : ℂ) * Gamma (n + 1 / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero (pow_ne_zero _ two_ne_zero) two_ne_zero) hs) hG
  have hy : -((2 : ℂ) ^ n * Gamma (n + 1 / 2) / ((√π : ℝ) : ℂ)) ≠ 0 :=
    neg_ne_zero.2 (div_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) hG) hs)
  have hz := sphJ_sphI1_at_zero n
  have hy' := sphY_sphK_at_zero n
  refine ⟨fun h => linearIndependent_of_orders hp hy hz.1 hy'.1 (eventually_nhdsWithin_of_forall h),
    fun h => linearIndependent_of_orders hp hk hz.2 hy'.2 (eventually_nhdsWithin_of_forall h),
    fun h => ?_⟩
  have h1 := linearIndependent_of_orders (a := (-1) ^ n * a) (b := b) hp hk hz.2 hy'.2
    (eventually_nhdsWithin_of_forall fun z (hz0 : z ≠ 0) => by
      have h2 := h (-z) (neg_ne_zero.2 hz0)
      rw [neg_neg, (dlmf_10_47_16 n z).1] at h2
      linear_combination h2)
  exact ⟨(mul_eq_zero.1 h1.1).resolve_left (pow_ne_zero _ (by norm_num)), h1.2⟩

end Azurite.DLMF
