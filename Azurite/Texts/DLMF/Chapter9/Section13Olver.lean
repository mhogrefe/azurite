/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section13GenAsym
public import Azurite.Texts.DLMF.Chapter10.Section18Identities

@[expose] public section

/-!
# DLMF 9.13.13–9.13.24: Olver's `U_m`, `V_m`, `V̄_m`, `W_m` and Smirnov's `U₁`, `U₂`

Throughout `m = n + 2`, `z = βt`, `β = (½m)^{2/m}` (`olverScale`, 9.13.14).

* `U_m`, `V_m`, `V̄_m` are defined by 9.13.15 and (for `V̄_m`) 9.13.16: `olverAiryU n`, `olverAiryVbar n`
  (`U_m` for `m` even and `V_m` for `m` odd are the same formula). They solve 9.13.13, and
  `U_m(t) = t^{−(m−2)/4}e^{−t^{m/2}}(1 + O(t^{−m/2}))` for `|ph t| ≤ 3π/m − δ` (`olverAiryU_asymp`),
  `V̄_m(t) = csc(π/m)t^{−(m−2)/4}e^{t^{m/2}}(1 + O(t^{−m/2}))` (`olverAiryVbar_asymp`). For `m` even, 9.13.16 is then a
  theorem.
* DLMF does not define `W_m`; here it is defined by solving 9.13.23–9.13.24 for `W_m(t)` (`olverAiryW`, an entire
  function). It solves 9.13.17, is real on `ℝ`, and
  `W_m(±t) = (½π)^{1/2} csc(π/m)t^{1/2}(J_{−1/m}(t^{m/2}) ∓ J_{1/m}(t^{m/2}))`, `t > 0` (`olverAiryW_eq_besselJ`).
* **Sign error after 9.13.18**: `U_m(te^{−2jπi/m})` is recessive for `(2j − 1)π/m ≤ ph t ≤ (2j + 1)π/m`
  (`dlmf_9_13_18_recessive`), not for `−(2j − 1)π/m ≤ ph z ≤ (2j + 1)π/m`: for `j = 1` the latter contains
  `ph t = 0`, where the function tends to `∞` (`dlmf_9_13_18_misprint`).
-/

open Complex Filter Topology
open scoped Real

namespace Azurite.DLMF

/-! ### The scaling 9.13.14 -/

/-- `β = (½m)^{2/m}`, `m = n + 2`. -/
noncomputable def olverScale (n : ℕ) : ℝ := (((n : ℝ) + 2) / 2) ^ (2 / ((n : ℝ) + 2))

theorem olverScale_pos (n : ℕ) : 0 < olverScale n := by unfold olverScale; positivity

theorem olverScale_pow (n : ℕ) : olverScale n ^ (n + 2) = (((n : ℝ) + 2) / 2) ^ 2 := by
  rw [olverScale, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
  congr 1; push_cast; field_simp

/-- `ζ = t^{m/2}` for `z = βt`. -/
theorem genAiryZeta_scale (n : ℕ) {t : ℂ} (ht : t ≠ 0) :
    genAiryZeta n (olverScale n * t) = t ^ (((n : ℂ) + 2) / 2) := by
  have hβ := olverScale_pos n
  have hn : (0 : ℝ) < n + 2 := by positivity
  have h1 : ((olverScale n : ℝ) : ℂ) ^ (((n : ℂ) + 2) / 2) = ((((n : ℝ) + 2) / 2 : ℝ) : ℂ) := by
    rw [show ((n : ℂ) + 2) / 2 = ((((n : ℝ) + 2) / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow hβ.le, olverScale,
      ← Real.rpow_mul (by positivity), show 2 / ((n : ℝ) + 2) * ((n + 2) / 2) = 1 by field_simp, Real.rpow_one]
  have h2 : ((olverScale n : ℂ) * t) ^ (((n : ℂ) + 2) / 2) =
      (olverScale n : ℂ) ^ (((n : ℂ) + 2) / 2) * t ^ (((n : ℂ) + 2) / 2) := by
    have hβc : ((olverScale n : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hβ.ne'
    rw [cpow_def_of_ne_zero (mul_ne_zero hβc ht), cpow_def_of_ne_zero hβc, cpow_def_of_ne_zero ht,
      log_ofReal_mul hβ ht, ← ofReal_log hβ.le, ← Complex.exp_add]
    congr 1; ring
  have hc : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast hn.ne'
  rw [genAiryZeta, h2, h1]
  push_cast; field_simp

/-- **DLMF 9.13.14**: `m = n + 2 = 1/p` and `t = (½m)^{−2/m}z = ζ^{2/m}`, `z > 0`, `ζ = (2/m)z^{m/2}`. -/
theorem dlmf_9_13_14 (n : ℕ) {z : ℝ} (hz : 0 < z) : ((n : ℝ) + 2 = 1 / genAiryP n) ∧
    (((n : ℝ) + 2) / 2) ^ (-(2 / ((n : ℝ) + 2))) * z =
      (2 / ((n : ℝ) + 2) * z ^ (((n : ℝ) + 2) / 2)) ^ (2 / ((n : ℝ) + 2)) := by
  have hn : (0 : ℝ) < n + 2 := by positivity
  refine ⟨by rw [genAiryP]; field_simp, ?_⟩
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hz.le,
    show ((n : ℝ) + 2) / 2 * (2 / (n + 2)) = 1 by field_simp, Real.rpow_one, Real.rpow_neg (by positivity),
    ← Real.inv_rpow (by positivity), inv_div]

theorem hasDerivAt_comp_mul_scale (β : ℂ) {f f' : ℂ → ℂ} (h : ∀ z, HasDerivAt f (f' z) z) (t : ℂ) :
    HasDerivAt (fun t => f (β * t)) (β * f' (β * t)) t := by
  have h1 : HasDerivAt (fun t => β * t) β t := by simpa using (hasDerivAt_id t).const_mul β
  exact ((h (β * t)).comp t h1).congr_deriv (mul_comm _ _)

/-- A solution of `w″ = zⁿw` composed with `t ↦ βt` solves `w″ = β^{n+2}tⁿw`. -/
theorem genAiry_scale_ode {n : ℕ} {f f' : ℂ → ℂ} (h : ∀ z, HasDerivAt f (f' z) z)
    (h' : ∀ z, HasDerivAt f' (z ^ n * f z) z) (c β t : ℂ) :
    deriv (deriv fun t => c * f (β * t)) t = β ^ (n + 2) * t ^ n * (c * f (β * t)) := by
  have e : (deriv fun t => c * f (β * t)) = fun t => c * (β * f' (β * t)) :=
    funext fun t => ((hasDerivAt_comp_mul_scale β h t).const_mul c).deriv
  rw [e, (((hasDerivAt_comp_mul_scale β h' t).const_mul β).const_mul c).deriv, mul_pow]
  ring

/-! ### `U_m`, `V_m`, `V̄_m` -/

/-- **DLMF 9.13.15**, as a definition: `U_m` (`m` even), `V_m` (`m` odd), `m = n + 2`. -/
noncomputable def olverAiryU (n : ℕ) (t : ℂ) : ℂ :=
  ((√(2 * π) * (((n : ℝ) + 2) / 2) ^ (((n : ℝ) + 1) / (n + 2)) / Real.sin (π / (n + 2)) : ℝ) : ℂ) *
    genAiryA n (olverScale n * t)

/-- **DLMF 9.13.16**, `m` odd, as a definition: `V̄_m`, `m = n + 2`. -/
noncomputable def olverAiryVbar (n : ℕ) (t : ℂ) : ℂ :=
  ((√π * (((n : ℝ) + 2) / 2) ^ ((n : ℝ) / (2 * (n + 2))) / Real.sin (π / (n + 2)) : ℝ) : ℂ) *
    genAiryB n (olverScale n * t)

theorem olverScale_pow_cast (n : ℕ) : ((olverScale n : ℝ) : ℂ) ^ (n + 2) = 1 / 4 * ((n : ℂ) + 2) ^ 2 := by
  rw [← ofReal_pow, olverScale_pow]; push_cast; ring

/-- **DLMF 9.13.13**: `w″ = ¼m²t^{m−2}w` for `U_m`, `V_m`, `V̄_m`. -/
theorem dlmf_9_13_13 (n : ℕ) (t : ℂ) :
    deriv (deriv (olverAiryU n)) t = 1 / 4 * ((n : ℂ) + 2) ^ 2 * t ^ n * olverAiryU n t ∧
    deriv (deriv (olverAiryVbar n)) t = 1 / 4 * ((n : ℂ) + 2) ^ 2 * t ^ n * olverAiryVbar n t := by
  rw [← olverScale_pow_cast]
  exact ⟨genAiry_scale_ode (fun z => (hasDerivAt_genAiryA n z).1) (fun z => (hasDerivAt_genAiryA n z).2) _ _ t,
    genAiry_scale_ode (fun z => (hasDerivAt_genAiryB n z).1) (fun z => (hasDerivAt_genAiryB n z).2) _ _ t⟩

theorem sin_pi_div_pos (n : ℕ) : 0 < Real.sin (π / (n + 2)) := by
  have h := sin_genAiryP_pos n
  rwa [genAiryP, one_div_mul_eq_div] at h

/-- `(½m)^{1/2}` and `p^{1/2}`: `√p·√2·(½m)^{(m−1)/m} = (½m)^{(m−2)/(2m)}`. -/
theorem olver_const_rel (n : ℕ) :
    √(2 * π) * (((n : ℝ) + 2) / 2) ^ (((n : ℝ) + 1) / (n + 2)) * √(genAiryP n) =
      √π * (((n : ℝ) + 2) / 2) ^ ((n : ℝ) / (2 * (n + 2))) := by
  have hn : (0 : ℝ) < n + 2 := by positivity
  set q : ℝ := ((n : ℝ) + 2) / 2 with hq
  have hq0 : 0 < q := by positivity
  have h1 : √(2 * π) * √(genAiryP n) = √π * q ^ (-(1 / 2) : ℝ) := by
    rw [Real.rpow_neg hq0.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity)]
    congr 1; rw [genAiryP, hq]; field_simp
  calc _ = √(2 * π) * √(genAiryP n) * q ^ (((n : ℝ) + 1) / (n + 2)) := by ring
    _ = √π * (q ^ (-(1 / 2) : ℝ) * q ^ (((n : ℝ) + 1) / (n + 2))) := by rw [h1]; ring
    _ = _ := by rw [← Real.rpow_add hq0]; congr 2; field_simp; ring

/-- **DLMF 9.13.15** and **9.13.16**. For `m` odd both, and for `m` even the first, are the definitions; for `m` even
9.13.16 says that the right side of the definition of `V̄_m` is `U_m(−t)`. -/
theorem dlmf_9_13_15_16 (n : ℕ) (t : ℂ) :
    ((√(2 * π) * (((n : ℝ) + 2) / 2) ^ (((n : ℝ) + 1) / (n + 2)) / Real.sin (π / (n + 2)) : ℝ) : ℂ) *
      genAiryA n (olverScale n * t) = olverAiryU n t ∧
    (Odd n → ((√π * (((n : ℝ) + 2) / 2) ^ ((n : ℝ) / (2 * (n + 2))) / Real.sin (π / (n + 2)) : ℝ) : ℂ) *
      genAiryB n (olverScale n * t) = olverAiryVbar n t) ∧
    (Even n → ((√π * (((n : ℝ) + 2) / 2) ^ ((n : ℝ) / (2 * (n + 2))) / Real.sin (π / (n + 2)) : ℝ) : ℂ) *
      genAiryB n (olverScale n * t) = olverAiryU n (-t)) := by
  refine ⟨rfl, fun _ => rfl, fun hn => ?_⟩
  rw [olverAiryU, mul_neg, (dlmf_9_13_6_L n).2 hn, genAiryP_half_eq, ← olver_const_rel]
  push_cast; ring

/-! ### Asymptotics: the normalization of `U_m`, `V̄_m` -/

/-- `(βt)^{−n/4} = (½m)^{−(m−2)/(2m)}t^{−n/4}`. -/
theorem olverScale_cpow (n : ℕ) {t : ℂ} (ht : t ≠ 0) : ((olverScale n : ℂ) * t) ^ (-(n / 4) : ℂ) =
    (((((n : ℝ) + 2) / 2) ^ (-((n : ℝ) / (2 * (n + 2)))) : ℝ) : ℂ) * t ^ (-(n / 4) : ℂ) := by
  have hβ := olverScale_pos n
  have hβc : ((olverScale n : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hβ.ne'
  have h1 : ((((n : ℝ) + 2) / 2) ^ (-((n : ℝ) / (2 * (n + 2)))) : ℝ) = olverScale n ^ (-((n : ℝ) / 4)) := by
    rw [olverScale, ← Real.rpow_mul (by positivity)]; congr 1; field_simp; norm_num
  rw [h1, ofReal_cpow hβ.le, cpow_def_of_ne_zero (mul_ne_zero hβc ht), cpow_def_of_ne_zero hβc,
    cpow_def_of_ne_zero ht, log_ofReal_mul hβ ht, ← ofReal_log hβ.le, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem two_mul_genAiryP_mul (n : ℕ) (c : ℝ) : c * genAiryP n * π = c * π / (n + 2) := by
  rw [genAiryP]; field_simp

/-- `U_m(t) = t^{−(m−2)/4}e^{−t^{m/2}}(1 + O(t^{−m/2}))`, `|ph t| ≤ 3π/m − δ`: `U_m` (and `V_m`) is the solution of 9.13.13
recessive at `+∞`, normalized to leading coefficient `1`. -/
theorem olverAiryU_asymp (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ C R : ℝ, ∀ t : ℂ, |arg t| ≤ 3 * π / (n + 2) - δ → R ≤ ‖t‖ →
    ∃ E : ℂ, ‖E‖ ≤ C / ‖t ^ (((n : ℂ) + 2) / 2)‖ ∧ olverAiryU n t =
      t ^ (-(n / 4) : ℂ) * cexp (-t ^ (((n : ℂ) + 2) / 2)) * (1 + E) := by
  obtain ⟨C, R, h⟩ := dlmf_9_13_9 n hδ
  have hβ := olverScale_pos n
  refine ⟨C, max 1 (R / olverScale n), fun t h1 h2 => ?_⟩
  have ht : t ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le one_pos ((le_max_left _ _).trans h2))
  have h3 : R ≤ ‖(olverScale n : ℂ) * t‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hβ.le, mul_comm]
    exact (div_le_iff₀ hβ).1 ((le_max_right _ _).trans h2)
  obtain ⟨E, hE, hA⟩ := h (olverScale n * t) (by
    rw [arg_ofReal_mul hβ _, two_mul_genAiryP_mul]; exact h1) h3
  rw [genAiryZeta_scale n ht] at hE hA
  refine ⟨E, hE, ?_⟩
  have hs := sin_pi_div_pos n
  have hsc : ((Real.sin (π / (n + 2)) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have e1 : sin (genAiryP n * π : ℂ) = ((Real.sin (π / (n + 2)) : ℝ) : ℂ) := by
    rw [← ofReal_mul, ← ofReal_sin, genAiryP, one_div_mul_eq_div]
  have hπ := Real.pi_pos
  have hq : (0 : ℝ) < ((n : ℝ) + 2) / 2 := by positivity
  have e2 : √(2 * π) * (((n : ℝ) + 2) / 2) ^ (((n : ℝ) + 1) / (n + 2)) * √(genAiryP n / π) *
      (((n : ℝ) + 2) / 2) ^ (-((n : ℝ) / (2 * (n + 2)))) = 1 := by
    have h4 := olver_const_rel n
    rw [Real.sqrt_div (genAiryP_pos n).le]
    calc _ = √(2 * π) * (((n : ℝ) + 2) / 2) ^ (((n : ℝ) + 1) / (n + 2)) * √(genAiryP n) / √π *
          (((n : ℝ) + 2) / 2) ^ (-((n : ℝ) / (2 * (n + 2)))) := by ring
      _ = (((n : ℝ) + 2) / 2) ^ ((n : ℝ) / (2 * (n + 2))) * (((n : ℝ) + 2) / 2) ^ (-((n : ℝ) / (2 * (n + 2)))) := by
          rw [h4]; field_simp
      _ = 1 := by rw [← Real.rpow_add hq, add_neg_cancel, Real.rpow_zero]
  have e2' := congrArg (fun x : ℝ => (x : ℂ)) e2
  simp only [ofReal_mul, ofReal_one] at e2'
  rw [olverAiryU, hA, olverScale_cpow n ht, e1, ofReal_div, ofReal_mul]
  field_simp
  linear_combination (t ^ (-(n / 4) : ℂ) * (1 + E)) * e2'

/-- `V̄_m(t) = csc(π/m)t^{−(m−2)/4}e^{t^{m/2}}(1 + O(t^{−m/2}))`, `|ph t| ≤ π/m − δ`. -/
theorem olverAiryVbar_asymp (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ C R : ℝ, ∀ t : ℂ, |arg t| ≤ π / (n + 2) - δ → R ≤ ‖t‖ →
    ∃ E : ℂ, ‖E‖ ≤ C / ‖t ^ (((n : ℂ) + 2) / 2)‖ ∧ olverAiryVbar n t =
      ((1 / Real.sin (π / (n + 2)) : ℝ) : ℂ) * t ^ (-(n / 4) : ℂ) * cexp (t ^ (((n : ℂ) + 2) / 2)) * (1 + E) := by
  obtain ⟨C, R, h⟩ := dlmf_9_13_11 n hδ
  have hβ := olverScale_pos n
  refine ⟨C, max 1 (R / olverScale n), fun t h1 h2 => ?_⟩
  have ht : t ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le one_pos ((le_max_left _ _).trans h2))
  have h3 : R ≤ ‖(olverScale n : ℂ) * t‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hβ.le, mul_comm]
    exact (div_le_iff₀ hβ).1 ((le_max_right _ _).trans h2)
  obtain ⟨E, hE, hB⟩ := h (olverScale n * t) (by
    have := two_mul_genAiryP_mul n 1
    rw [one_mul, one_mul] at this
    rw [arg_ofReal_mul hβ _, this]; exact h1) h3
  rw [genAiryZeta_scale n ht] at hE hB
  refine ⟨E, hE, ?_⟩
  have hπ := Real.pi_pos
  have hq : (0 : ℝ) < ((n : ℝ) + 2) / 2 := by positivity
  have e2 : √π * (((n : ℝ) + 2) / 2) ^ ((n : ℝ) / (2 * (n + 2))) / Real.sin (π / (n + 2)) * (1 / √π) *
      (((n : ℝ) + 2) / 2) ^ (-((n : ℝ) / (2 * (n + 2)))) = 1 / Real.sin (π / (n + 2)) := by
    have hs := sin_pi_div_pos n
    have h5 : (((n : ℝ) + 2) / 2) ^ ((n : ℝ) / (2 * (n + 2))) * (((n : ℝ) + 2) / 2) ^ (-((n : ℝ) / (2 * (n + 2)))) = 1 := by
      rw [← Real.rpow_add hq, add_neg_cancel, Real.rpow_zero]
    have hsπ := Real.sqrt_pos.2 hπ
    calc _ = (((n : ℝ) + 2) / 2) ^ ((n : ℝ) / (2 * (n + 2))) * (((n : ℝ) + 2) / 2) ^ (-((n : ℝ) / (2 * (n + 2)))) /
          Real.sin (π / (n + 2)) := by field_simp
      _ = _ := by rw [h5]
  rw [olverAiryVbar, hB, olverScale_cpow n ht, ← e2]
  simp only [ofReal_mul]; ring

/-! ### 9.13.18 -/

/-- `ω_j = e^{−2jπi/m}`. -/
noncomputable def olverRot (n : ℕ) (j : ℤ) : ℂ := cexp (((-(2 * j * π / (n + 2)) : ℝ) : ℂ) * I)

theorem olverRot_pow (n : ℕ) (j : ℤ) : olverRot n j ^ (n + 2) = 1 := by
  have hc : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast (by positivity : (n + 2 : ℕ) ≠ 0)
  rw [olverRot, ← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
  exact ⟨-j, by push_cast; field_simp⟩

/-- **DLMF 9.13.18**: `w = U_m(te^{−2jπi/m})`, `j ∈ ℤ`, solves 9.13.13. -/
theorem dlmf_9_13_18 (n : ℕ) (j : ℤ) (t : ℂ) :
    deriv (deriv fun t => olverAiryU n (olverRot n j * t)) t =
      1 / 4 * ((n : ℂ) + 2) ^ 2 * t ^ n * olverAiryU n (olverRot n j * t) := by
  have h := genAiry_scale_ode (fun z => (hasDerivAt_genAiryA n z).1) (fun z => (hasDerivAt_genAiryA n z).2)
    ((√(2 * π) * (((n : ℝ) + 2) / 2) ^ (((n : ℝ) + 1) / (n + 2)) / Real.sin (π / (n + 2)) : ℝ) : ℂ)
    (olverScale n * olverRot n j) t
  rw [mul_pow, olverRot_pow, mul_one, olverScale_pow_cast] at h
  simp only [olverAiryU, ← mul_assoc] at h ⊢
  exact h

theorem arg_mul_cexp_I {r θ : ℝ} (hr : 0 < r) (h1 : -π < θ) (h2 : θ ≤ π) : arg ((r : ℂ) * cexp (θ * I)) = θ := by
  rw [arg_ofReal_mul hr _, ← log_im, Complex.log_exp] <;> simp [h1, h2]

theorem cpow_mul_cexp_I {r θ : ℝ} (hr : 0 < r) (h1 : -π < θ) (h2 : θ ≤ π) (a : ℝ) :
    ((r : ℂ) * cexp (θ * I)) ^ (a : ℂ) = ((r ^ a : ℝ) : ℂ) * cexp ((a * θ : ℝ) * I) := by
  have h0 : (r : ℂ) * cexp (θ * I) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)
  have hl : log ((r : ℂ) * cexp (θ * I)) = Real.log r + θ * I := by
    rw [log_ofReal_mul hr (Complex.exp_ne_zero _), Complex.log_exp] <;> simp [h1, h2]
  rw [cpow_def_of_ne_zero h0, hl, Real.rpow_def_of_pos hr, ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- **DLMF 9.13.18**, corrected sector: `U_m(te^{−2jπi/m})` is recessive (exponentially small) for
`(2j − 1)π/m < ph t < (2j + 1)π/m`, uniformly in `(2j − 1)π/m + δ ≤ ph t ≤ (2j + 1)π/m − δ`. (DLMF prints
`−(2j − 1)π/m ≤ ph z ≤ (2j + 1)π/m`; see `dlmf_9_13_18_misprint`.) -/
theorem dlmf_9_13_18_recessive (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ C R : ℝ, ∀ (j : ℤ) (r φ : ℝ), R ≤ r →
    (2 * j - 1) * π / (n + 2) + δ ≤ φ → φ ≤ (2 * j + 1) * π / (n + 2) - δ →
    ‖olverAiryU n (olverRot n j * ((r : ℂ) * cexp (φ * I)))‖ ≤
      C * Real.exp (-(r ^ (((n : ℝ) + 2) / 2) * Real.sin ((n + 2) / 2 * δ))) := by
  obtain ⟨C, R, h⟩ := olverAiryU_asymp n (δ := 2 * π / (n + 2)) (by positivity)
  have hn : (0 : ℝ) < n + 2 := by positivity
  have hπ := Real.pi_pos
  refine ⟨1 + |C|, max 1 R, fun j r φ hr h1 h2 => ?_⟩
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr0 : 0 < r := by linarith
  set θ := φ - 2 * j * π / (n + 2) with hθ
  have t1 : -(π / (n + 2)) + δ ≤ θ := by
    rw [hθ, show -(π / ((n : ℝ) + 2)) = (2 * j - 1) * π / (n + 2) - 2 * j * π / (n + 2) by ring]; linarith
  have t2 : θ ≤ π / (n + 2) - δ := by
    rw [hθ, show π / ((n : ℝ) + 2) = (2 * j + 1) * π / (n + 2) - 2 * j * π / (n + 2) by ring]; linarith
  have t3 : π / (n + 2) ≤ π / 2 := div_le_div_of_nonneg_left hπ.le two_pos (by linarith [n.cast_nonneg (α := ℝ)])
  have e : olverRot n j * ((r : ℂ) * cexp (φ * I)) = (r : ℂ) * cexp (θ * I) := by
    rw [olverRot, mul_left_comm, ← Complex.exp_add, hθ]; congr 2; push_cast; ring
  have ha := arg_mul_cexp_I hr0 (θ := θ) (by linarith) (by linarith)
  have hnorm : ‖(r : ℂ) * cexp (θ * I)‖ = r := by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr0.le]
  obtain ⟨E, hE, hU⟩ := h ((r : ℂ) * cexp (θ * I)) (by
    rw [ha, show 3 * π / ((n : ℝ) + 2) - 2 * π / (n + 2) = π / (n + 2) by ring, abs_le]
    constructor <;> linarith) (by rw [hnorm]; exact (le_max_right _ _).trans hr)
  have p1 := cpow_mul_cexp_I hr0 (θ := θ) (by linarith) (by linarith) (((n : ℝ) + 2) / 2)
  have p2 := cpow_mul_cexp_I hr0 (θ := θ) (by linarith) (by linarith) (-((n : ℝ) / 4))
  rw [show ((((n : ℝ) + 2) / 2 : ℝ) : ℂ) = ((n : ℂ) + 2) / 2 by push_cast; rfl] at p1
  rw [show ((-((n : ℝ) / 4) : ℝ) : ℂ) = -((n : ℂ) / 4) by push_cast; rfl] at p2
  have hr2 : 1 ≤ r ^ (((n : ℝ) + 2) / 2) := Real.one_le_rpow hr1 (by positivity)
  have hE1 : ‖E‖ ≤ |C| := by
    refine hE.trans ?_
    rw [p1, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
    exact (div_le_div_of_nonneg_right (le_abs_self C) (by positivity)).trans (div_le_self (abs_nonneg _) hr2)
  have hcos : Real.sin ((n + 2) / 2 * δ) ≤ Real.cos (((n : ℝ) + 2) / 2 * θ) := by
    rw [← Real.cos_pi_div_two_sub, ← Real.cos_abs (((n : ℝ) + 2) / 2 * θ)]
    have hq : (0 : ℝ) < (n + 2) / 2 := by positivity
    have hab : |((n : ℝ) + 2) / 2 * θ| ≤ π / 2 - (n + 2) / 2 * δ := by
      rw [abs_mul, abs_of_pos hq]
      have : |θ| ≤ π / (n + 2) - δ := abs_le.2 ⟨by linarith, t2⟩
      calc _ ≤ ((n : ℝ) + 2) / 2 * (π / (n + 2) - δ) := mul_le_mul_of_nonneg_left this hq.le
        _ = _ := by field_simp
    have hδq : 0 < ((n : ℝ) + 2) / 2 * δ := by positivity
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hab
  rw [e, hU, norm_mul, norm_mul, p1, p2, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
    Real.norm_of_nonneg (by positivity), Complex.norm_exp, neg_re, re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have b1 : r ^ (-((n : ℝ) / 4)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr1 (by
    have := n.cast_nonneg (α := ℝ); linarith)
  have b2 : Real.exp (-(r ^ (((n : ℝ) + 2) / 2) * Real.cos (((n : ℝ) + 2) / 2 * θ))) ≤
      Real.exp (-(r ^ (((n : ℝ) + 2) / 2) * Real.sin ((n + 2) / 2 * δ))) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hcos (by positivity)))
  have b3 : ‖1 + E‖ ≤ 1 + |C| := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  calc _ ≤ 1 * Real.exp (-(r ^ (((n : ℝ) + 2) / 2) * Real.sin ((n + 2) / 2 * δ))) * (1 + |C|) := by gcongr
    _ = _ := by ring

/-- **Misprint after DLMF 9.13.18**: for `j = 1`, `ph t = 0` lies in the printed sector
`−(2j − 1)π/m ≤ ph z ≤ (2j + 1)π/m`, but `|U_m(te^{−2πi/m})| → ∞` as `t → +∞` (`m ≥ 3`). -/
theorem dlmf_9_13_18_misprint {n : ℕ} (hn : 1 ≤ n) :
    (-((2 * (1 : ℤ) - 1) * π / ((n : ℝ) + 2)) ≤ 0 ∧ 0 ≤ (2 * (1 : ℤ) + 1) * π / ((n : ℝ) + 2)) ∧
    Tendsto (fun r : ℝ => ‖olverAiryU n (olverRot n 1 * (r : ℂ))‖) atTop atTop := by
  have hπ := Real.pi_pos
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : (0 : ℝ) < n + 2 := by positivity
  refine ⟨⟨by push_cast; rw [neg_nonpos]; positivity, by positivity⟩, ?_⟩
  obtain ⟨C, R, h⟩ := olverAiryU_asymp n (δ := π / (n + 2)) (by positivity)
  set q : ℝ := ((n : ℝ) + 2) / 2 with hq
  have hq0 : 0 < q := by positivity
  set θ : ℝ := -(2 * π / (n + 2)) with hθ
  have hθ1 : 2 * π / ((n : ℝ) + 2) < π := by rw [div_lt_iff₀ hm]; nlinarith
  have hqθ : q * θ = -π := by rw [hq, hθ]; field_simp
  -- `s = r^{m/2}`; the norm is `r^{−n/4}e^{s}|1 + E|`
  have hsT : Tendsto (fun r : ℝ => r ^ q) atTop atTop := tendsto_rpow_atTop hq0
  have hlow : Tendsto (fun r : ℝ => (r ^ q)⁻¹ * Real.exp (r ^ q) * (1 / 2)) atTop atTop := by
    have h1 := (Real.tendsto_exp_div_pow_atTop 1).comp hsT
    refine Tendsto.atTop_mul_const (by norm_num) (h1.congr fun r => ?_)
    simp only [Function.comp, pow_one]; rw [div_eq_inv_mul]
  refine tendsto_atTop_mono' _ ?_ hlow
  filter_upwards [eventually_ge_atTop (max 1 R), hsT.eventually_ge_atTop (2 * |C| + 1)] with r hr hs
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr0 : 0 < r := by linarith
  have e : olverRot n 1 * (r : ℂ) = (r : ℂ) * cexp (θ * I) := by
    rw [olverRot, mul_comm, hθ]; congr 3; push_cast; ring
  have ha := arg_mul_cexp_I hr0 (θ := θ) (by rw [hθ]; linarith) (by rw [hθ]; have : 0 < 2 * π / ((n : ℝ) + 2) := by positivity
                                                                    linarith)
  have hθ2 : 0 < 2 * π / ((n : ℝ) + 2) := by positivity
  have hnorm : ‖(r : ℂ) * cexp (θ * I)‖ = r := by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr0.le]
  obtain ⟨E, hE, hU⟩ := h ((r : ℂ) * cexp (θ * I)) (by
    rw [ha, hθ, abs_neg, abs_of_pos hθ2]; exact le_of_eq (by ring)) (by rw [hnorm]; exact (le_max_right _ _).trans hr)
  have p1 := cpow_mul_cexp_I hr0 (θ := θ) (by rw [hθ]; linarith) (by rw [hθ]; linarith) q
  have p2 := cpow_mul_cexp_I hr0 (θ := θ) (by rw [hθ]; linarith) (by rw [hθ]; linarith) (-((n : ℝ) / 4))
  rw [show ((q : ℝ) : ℂ) = ((n : ℂ) + 2) / 2 by rw [hq]; push_cast; rfl, hqθ,
    show ((-π : ℝ) : ℂ) * I = -(π * I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I] at p1
  rw [show ((-((n : ℝ) / 4) : ℝ) : ℂ) = -((n : ℂ) / 4) by push_cast; rfl] at p2
  have hrq : 0 < r ^ q := by positivity
  have p1' : ((r : ℂ) * cexp (θ * I)) ^ (((n : ℂ) + 2) / 2) = ((-(r ^ q) : ℝ) : ℂ) := by
    rw [p1]; push_cast; ring
  have hE1 : ‖E‖ ≤ 1 / 2 := by
    refine hE.trans ?_
    rw [p1', norm_real, norm_neg, Real.norm_of_nonneg hrq.le, div_le_iff₀ hrq]
    linarith [le_abs_self C]
  have hE2 : 1 / 2 ≤ ‖1 + E‖ := by
    have := norm_sub_le (1 + E) E
    rw [add_sub_cancel_right, norm_one] at this; linarith
  have hr4 : (r ^ q)⁻¹ ≤ r ^ (-((n : ℝ) / 4)) := by
    rw [← Real.rpow_neg hr0.le]
    exact Real.rpow_le_rpow_of_exponent_le hr1 (by rw [hq]; linarith)
  rw [e, hU, norm_mul, norm_mul, p1', p2, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
    Real.norm_of_nonneg (by positivity), ← ofReal_neg, neg_neg, ← ofReal_exp, norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  gcongr

/-! ### Smirnov's functions -/

/-- **DLMF 9.13.20**. -/
noncomputable def smirnovU1 (x α : ℝ) : ℝ := 1 / (α + 2) ^ (1 / (α + 2)) * Real.Gamma ((α + 1) / (α + 2)) *
  x ^ (1 / 2 : ℝ) * besselJr (-(1 / (α + 2))) (2 / (α + 2) * x ^ ((α + 2) / 2))

/-- **DLMF 9.13.21**. -/
noncomputable def smirnovU2 (x α : ℝ) : ℝ := (α + 2) ^ (1 / (α + 2)) * Real.Gamma ((α + 3) / (α + 2)) *
  x ^ (1 / 2 : ℝ) * besselJr (1 / (α + 2)) (2 / (α + 2) * x ^ ((α + 2) / 2))

/-- `x^{1/2}J_ν((2/(α+2))x^{(α+2)/2})`, `ν² = 1/(α+2)²`, solves `w″ + x^αw = 0`. -/
theorem smirnov_ode {α ν : ℝ} (hα : -2 < α) (hν : ν ^ 2 = (1 / (α + 2)) ^ 2) (c : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (deriv fun x => c * x ^ (1 / 2 : ℝ) * besselJr ν (2 / (α + 2) * x ^ ((α + 2) / 2))) x +
      x ^ α * (c * x ^ (1 / 2 : ℝ) * besselJr ν (2 / (α + 2) * x ^ ((α + 2) / 2))) = 0 := by
  have ha : 0 < α + 2 := by linarith
  set Z : ℝ → ℝ := fun x => 2 / (α + 2) * x ^ ((α + 2) / 2) with hZ
  have hZ0 : ∀ y : ℝ, 0 < y → 0 < Z y := fun y hy => by simp only [hZ]; positivity
  have dZ : ∀ y : ℝ, 0 < y → HasDerivAt Z (y ^ (α / 2)) y := fun y hy => by
    refine ((Real.hasDerivAt_rpow_const (p := (α + 2) / 2) (Or.inl hy.ne')).const_mul (2 / (α + 2))).congr_deriv ?_
    rw [show (α + 2) / 2 - 1 = α / 2 by ring]; field_simp
  have dr : ∀ (a : ℝ) (y : ℝ), 0 < y → HasDerivAt (fun y : ℝ => y ^ a) (a * (y ^ a / y)) y := fun a y hy => by
    refine (Real.hasDerivAt_rpow_const (p := a) (Or.inl hy.ne')).congr_deriv ?_
    rw [Real.rpow_sub_one hy.ne']
  set f1 : ℝ → ℝ := fun y => c * (1 / 2 * (y ^ (1 / 2 : ℝ) / y) * besselJr ν (Z y) +
    y ^ (1 / 2 : ℝ) * (besselJrD ν (Z y) * y ^ (α / 2))) with hf1
  have d1 : ∀ y : ℝ, 0 < y → HasDerivAt (fun x => c * x ^ (1 / 2 : ℝ) * besselJr ν (Z x)) (f1 y) y := fun y hy => by
    have h1 := (hasDerivAt_besselJr (ν := ν) (hZ0 y hy)).comp y (dZ y hy)
    refine (((dr (1 / 2) y hy).const_mul c).mul h1).congr_deriv ?_
    simp only [hf1, Function.comp]; ring
  have e1 : deriv (fun x => c * x ^ (1 / 2 : ℝ) * besselJr ν (Z x)) =ᶠ[𝓝 x] f1 := by
    filter_upwards [eventually_gt_nhds hx] with y hy using (d1 y hy).deriv
  have h1 := (hasDerivAt_besselJr (ν := ν) (hZ0 x hx)).comp x (dZ x hx)
  have h2 := (hasDerivAt_besselJrD (ν := ν) (hZ0 x hx)).comp x (dZ x hx)
  have d2 := (((((dr (1 / 2) x hx).div (hasDerivAt_id' x) hx.ne').const_mul (1 / 2)).mul h1).add
    ((dr (1 / 2) x hx).mul (h2.mul (dr (α / 2) x hx)))).const_mul c
  have e2 : deriv f1 x = _ := d2.deriv
  rw [e1.deriv_eq, e2]
  have r1 : x ^ α = x ^ (α / 2) * x ^ (α / 2) := by rw [← Real.rpow_add hx]; ring_nf
  have r2 : Z x = 2 / (α + 2) * (x ^ (α / 2) * x) := by
    simp only [hZ]; rw [show (α + 2) / 2 = α / 2 + 1 by ring, Real.rpow_add_one hx.ne']
  have hX := Real.rpow_pos_of_pos hx (α / 2)
  have hS := Real.rpow_pos_of_pos hx (1 / 2)
  simp only [Function.comp, Pi.mul_apply, Pi.div_apply]
  rw [r1, hν]
  generalize besselJr ν (Z x) = J
  generalize besselJrD ν (Z x) = J'
  rw [r2]
  generalize x ^ (α / 2) = X at *
  generalize x ^ (1 / 2 : ℝ) = s at *
  field_simp
  ring

/-- **DLMF 9.13.19**: `U₁(x, α)`, `U₂(x, α)` solve `w″ + x^αw = 0`, `α > −2`, `x > 0`. -/
theorem dlmf_9_13_19 {α : ℝ} (hα : -2 < α) {x : ℝ} (hx : 0 < x) :
    deriv (deriv fun x => smirnovU1 x α) x + x ^ α * smirnovU1 x α = 0 ∧
    deriv (deriv fun x => smirnovU2 x α) x + x ^ α * smirnovU2 x α = 0 :=
  ⟨smirnov_ode hα (by ring) _ hx, smirnov_ode hα rfl _ hx⟩

/-! ### `W_m` -/

/-- `Γ(1−p)Φ_{−p}(−p²x^{n+2})` and `Γ(1+p)xΦ_p(−p²x^{n+2})`: the entire functions which are `U₁(x, n)`, `U₂(x, n)`
for `x > 0`. -/
noncomputable def smirnovF1 (n : ℕ) (x : ℂ) : ℂ :=
  Gamma (1 - genAiryP n) * genAiryPhi (-genAiryP n) (-(genAiryP n ^ 2 * x ^ (n + 2)))

noncomputable def smirnovF2 (n : ℕ) (x : ℂ) : ℂ :=
  Gamma (1 + genAiryP n) * (x * genAiryPhi (genAiryP n) (-(genAiryP n ^ 2 * x ^ (n + 2))))

/-- `W_m(t)`, `m = n + 2`: defined by solving 9.13.23–9.13.24. -/
noncomputable def olverAiryW (n : ℕ) (t : ℂ) : ℂ :=
  1 / 2 * (smirnovF1 n (olverScale n * t) /
      (((√π / (2 ^ (((n : ℝ) + 4) / (2 * (n + 2))) * Real.Gamma (1 / (n + 2))) : ℝ)) : ℂ) +
    smirnovF2 n (olverScale n * t) /
      ((√π * ((n : ℝ) + 2) ^ (2 / ((n : ℝ) + 2)) /
        (2 ^ (((n : ℝ) + 4) / (2 * (n + 2))) * Real.Gamma (-(1 / (n + 2)))) : ℝ) : ℂ))

theorem smirnovF_eq (n : ℕ) (w : ℂ) :
    smirnovF1 n (cexp w) = Gamma (1 - genAiryP n) * (genAiryP n : ℂ) ^ (genAiryP n : ℂ) * cexp (w / 2) *
      besselJL (-genAiryP n) (genAiryLogZeta n w) ∧
    smirnovF2 n (cexp w) = Gamma (1 + genAiryP n) * (genAiryP n : ℂ) ^ (-(genAiryP n : ℂ)) * cexp (w / 2) *
      besselJL (genAiryP n) (genAiryLogZeta n w) := by
  obtain ⟨h1, h2⟩ := cexp_genAiryP_mul n w
  have q1 : cexp (w / 2) * cexp (-(w / 2)) = 1 := by rw [← Complex.exp_add]; simp
  have q2 : cexp (w / 2) * cexp (w / 2) = cexp w := by rw [← Complex.exp_add]; ring_nf
  have q3 : (genAiryP n : ℂ) ^ (genAiryP n : ℂ) * (genAiryP n : ℂ) ^ (-(genAiryP n : ℂ)) = 1 := by
    rw [← cpow_add _ _ (genAiryP_ne n), add_neg_cancel, cpow_zero]
  rw [besselJL_eq_genAiryPhi, besselJL_eq_genAiryPhi, h1, h2, genAiryLogZeta_sq, smirnovF1, smirnovF2, ← q2]
  generalize genAiryPhi _ _ = a
  generalize genAiryPhi _ _ = b
  constructor
  · linear_combination (-(Gamma (1 - genAiryP n) * a * (cexp (w / 2) * cexp (-(w / 2))))) * q3 -
      (Gamma (1 - genAiryP n) * a) * q1
  · linear_combination (-(Gamma (1 + genAiryP n) * b * (cexp (w / 2) * cexp (w / 2)))) * q3

theorem genAiryLogZeta_real (n : ℕ) {x : ℝ} (hx : 0 < x) :
    genAiryLogZeta n (Real.log x) = Real.log (2 / ((n : ℝ) + 2) * x ^ (((n : ℝ) + 2) / 2)) := by
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hx, genAiryLogZeta, genAiryP,
    show (2 : ℝ) * (1 / ((n : ℝ) + 2)) = 2 / (n + 2) by ring]
  push_cast; ring

theorem cexp_half_log_real {x : ℝ} (hx : 0 < x) : cexp (Real.log x / 2) = ((x ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
  rw [Real.rpow_def_of_pos hx, ofReal_exp]; congr 1; push_cast; ring

theorem besselJL_real_log (ν : ℝ) {y : ℝ} (hy : 0 < y) : besselJL ν (Real.log y) = (besselJr ν y : ℂ) := by
  rw [ofReal_log hy.le, besselJL_log _ (ofReal_ne_zero.2 hy.ne')]
  exact Complex.ext (by simp [besselJr]) (by simp [besselJ_ofReal_im ν hy])

/-- `U₁(x, n)`, `U₂(x, n)` are the restrictions of entire functions. -/
theorem smirnovU_eq (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ((smirnovU1 x n : ℝ) : ℂ) = smirnovF1 n x ∧ ((smirnovU2 x n : ℝ) : ℂ) = smirnovF2 n x := by
  have hm : (0 : ℝ) < n + 2 := by positivity
  obtain ⟨h1, h2⟩ := smirnovF_eq n (Real.log x)
  have hy : 0 < 2 / ((n : ℝ) + 2) * x ^ (((n : ℝ) + 2) / 2) := by positivity
  have hex : cexp (Real.log x) = x := by rw [← ofReal_exp, Real.exp_log hx]
  have hp0 := (genAiryP_pos n).le
  have g1 : Gamma (1 - genAiryP n) = ((Real.Gamma (((n : ℝ) + 1) / (n + 2)) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal, ← ofReal_one, ← ofReal_sub]; congr 2; rw [genAiryP]; field_simp; ring
  have g2 : Gamma (1 + genAiryP n) = ((Real.Gamma (((n : ℝ) + 3) / (n + 2)) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal, ← ofReal_one, ← ofReal_add]; congr 2; rw [genAiryP]; field_simp; ring
  have c1 : (genAiryP n : ℂ) ^ (genAiryP n : ℂ) = ((1 / ((n : ℝ) + 2) ^ (1 / ((n : ℝ) + 2)) : ℝ) : ℂ) := by
    rw [← ofReal_cpow hp0, genAiryP, Real.div_rpow zero_le_one hm.le, Real.one_rpow]
  have c2 : (genAiryP n : ℂ) ^ (-(genAiryP n : ℂ)) = ((((n : ℝ) + 2) ^ (1 / ((n : ℝ) + 2)) : ℝ) : ℂ) := by
    rw [← ofReal_neg, ← ofReal_cpow hp0, genAiryP, one_div, Real.inv_rpow hm.le, Real.rpow_neg hm.le, inv_inv]
  rw [hex, genAiryLogZeta_real n hx, cexp_half_log_real hx] at h1 h2
  rw [← ofReal_neg, besselJL_real_log _ hy, g1, c1] at h1
  rw [besselJL_real_log _ hy, g2, c2] at h2
  rw [h1, h2, smirnovU1, smirnovU2, genAiryP]
  constructor <;> · push_cast; ring

theorem hasDerivAt_smirnovF (n : ℕ) : ∃ g1 g2 : ℂ → ℂ, (∀ x, HasDerivAt (smirnovF1 n) (g1 x) x) ∧
    (∀ x, HasDerivAt g1 (-(x ^ n * smirnovF1 n x)) x) ∧ (∀ x, HasDerivAt (smirnovF2 n) (g2 x) x) ∧
    ∀ x, HasDerivAt g2 (-(x ^ n * smirnovF2 n x)) x := by
  -- `c^{n+2} = −1`
  have hc : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast (by positivity : (n + 2 : ℕ) ≠ 0)
  set c := cexp (π * I / (n + 2)) with hcdef
  have hc0 : c ≠ 0 := Complex.exp_ne_zero _
  have hcp : c ^ (n + 2) = -1 := by
    rw [hcdef, ← Complex.exp_natCast_mul, ← Complex.exp_pi_mul_I]; congr 1; push_cast; field_simp
  have hcc : c * c * c ^ n = -1 := by rw [← hcp]; ring
  have e1 : smirnovF1 n = fun x => Gamma (1 - genAiryP n) * genAiryF n (c * x) := funext fun x => by
    rw [smirnovF1, genAiryF, mul_pow, hcp]; ring_nf
  have e2 : smirnovF2 n = fun x => Gamma (1 + genAiryP n) / c * genAiryG n (c * x) := funext fun x => by
    rw [smirnovF2, genAiryG, mul_pow, hcp, show (genAiryP n : ℂ) ^ 2 * (-1 * x ^ (n + 2)) =
      -(genAiryP n ^ 2 * x ^ (n + 2)) by ring]
    field_simp
  refine ⟨fun x => Gamma (1 - genAiryP n) * (c * genAiryFD n (c * x)),
    fun x => Gamma (1 + genAiryP n) / c * (c * genAiryGD n (c * x)), fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [e1]; exact (hasDerivAt_comp_mul_scale c (hasDerivAt_genAiryF n) x).const_mul _
  · refine (((hasDerivAt_comp_mul_scale c (hasDerivAt_genAiryFD n) x).const_mul c).const_mul _).congr_deriv ?_
    simp only [e1]; rw [mul_pow]
    linear_combination (Gamma (1 - genAiryP n) * x ^ n * genAiryF n (c * x)) * hcc
  · rw [e2]; exact (hasDerivAt_comp_mul_scale c (hasDerivAt_genAiryG n) x).const_mul _
  · refine (((hasDerivAt_comp_mul_scale c (hasDerivAt_genAiryGD n) x).const_mul c).const_mul _).congr_deriv ?_
    simp only [e2]; rw [mul_pow]
    linear_combination (Gamma (1 + genAiryP n) / c * x ^ n * genAiryG n (c * x)) * hcc

/-- **DLMF 9.13.17**: `W_m(t)`, `W_m(−t)` solve `w″ = −¼m²t^{m−2}w`, `m` even. (`W_m(t)` does so for every `m`.) -/
theorem dlmf_9_13_17 (n : ℕ) (t : ℂ) :
    deriv (deriv (olverAiryW n)) t = -(1 / 4 * ((n : ℂ) + 2) ^ 2 * t ^ n * olverAiryW n t) ∧
    (Even n → deriv (deriv fun t => olverAiryW n (-t)) t =
      -(1 / 4 * ((n : ℂ) + 2) ^ 2 * t ^ n * olverAiryW n (-t))) := by
  obtain ⟨g1, g2, h1, h1', h2, h2'⟩ := hasDerivAt_smirnovF n
  set β : ℂ := (olverScale n : ℂ) with hβ
  have hβp : β ^ (n + 2) = 1 / 4 * ((n : ℂ) + 2) ^ 2 := olverScale_pow_cast n
  -- the common computation for `t ↦ W_m(st)`, `s^{n+2} = 1`
  have key : ∀ s : ℂ, s ^ (n + 2) = 1 → deriv (deriv fun t => olverAiryW n (s * t)) t =
      -(1 / 4 * ((n : ℂ) + 2) ^ 2 * t ^ n * olverAiryW n (s * t)) := fun s hs => by
    set k1 : ℂ := ((√π / (2 ^ (((n : ℝ) + 4) / (2 * (n + 2))) * Real.Gamma (1 / (n + 2))) : ℝ) : ℂ) with hk1
    set k2 : ℂ := ((√π * ((n : ℝ) + 2) ^ (2 / ((n : ℝ) + 2)) /
        (2 ^ (((n : ℝ) + 4) / (2 * (n + 2))) * Real.Gamma (-(1 / (n + 2)))) : ℝ) : ℂ) with hk2
    have eW : (fun t => olverAiryW n (s * t)) = fun t =>
        1 / 2 * (smirnovF1 n (β * s * t) / k1 + smirnovF2 n (β * s * t) / k2) := funext fun t => by
      rw [olverAiryW, ← hk1, ← hk2, ← hβ, mul_assoc β s t]
    have d1 : ∀ t, HasDerivAt (fun t => 1 / 2 * (smirnovF1 n (β * s * t) / k1 + smirnovF2 n (β * s * t) / k2))
        (1 / 2 * (β * s * g1 (β * s * t) / k1 + β * s * g2 (β * s * t) / k2)) t := fun t =>
      (((hasDerivAt_comp_mul_scale (β * s) h1 t).div_const k1).add ((hasDerivAt_comp_mul_scale (β * s) h2 t).div_const k2)).const_mul _
    have d2 := ((((hasDerivAt_comp_mul_scale (β * s) h1' t).const_mul (β * s)).div_const k1).add
      (((hasDerivAt_comp_mul_scale (β * s) h2' t).const_mul (β * s)).div_const k2)).const_mul (1 / 2 : ℂ)
    have eW' : olverAiryW n (s * t) = 1 / 2 * (smirnovF1 n (β * s * t) / k1 + smirnovF2 n (β * s * t) / k2) :=
      congrFun eW t
    have e2 : deriv (fun t => 1 / 2 * (β * s * g1 (β * s * t) / k1 + β * s * g2 (β * s * t) / k2)) t = _ := d2.deriv
    rw [eW, funext fun t => (d1 t).deriv, e2, eW', ← hβp]
    have hb : (β * s) * ((β * s) * (β * s * t) ^ n) = β ^ (n + 2) * t ^ n := by
      calc _ = β ^ (n + 2) * s ^ (n + 2) * t ^ n := by ring
        _ = _ := by rw [hs, mul_one]
    rw [← hb]; ring
  constructor
  · simpa only [one_mul] using key 1 (one_pow _)
  · intro hn
    simpa only [neg_one_mul] using key (-1) ((hn.add even_two).neg_one_pow)

/-- **DLMF 9.13.23**, **9.13.24** with 9.13.22 (`α = m − 2 = n`, `x = (½m)^{2/m}t`), `m` even, `t > 0`. Since `W_m` is
defined by solving these, the content is that `W_m(−t)` is the value of the same function at `−t`. -/
theorem dlmf_9_13_23_24 {n : ℕ} (hn : Even n) {t : ℝ} (ht : 0 < t) :
    ((smirnovU1 (olverScale n * t) n : ℝ) : ℂ) =
      ((√π / (2 ^ (((n : ℝ) + 4) / (2 * (n + 2))) * Real.Gamma (1 / (n + 2))) : ℝ) : ℂ) *
        (olverAiryW n t + olverAiryW n (-t)) ∧
    ((smirnovU2 (olverScale n * t) n : ℝ) : ℂ) =
      ((√π * ((n : ℝ) + 2) ^ (2 / ((n : ℝ) + 2)) /
        (2 ^ (((n : ℝ) + 4) / (2 * (n + 2))) * Real.Gamma (-(1 / (n + 2)))) : ℝ) : ℂ) *
        (olverAiryW n t - olverAiryW n (-t)) := by
  have hm : (0 : ℝ) < n + 2 := by positivity
  have hx : 0 < olverScale n * t := mul_pos (olverScale_pos n) ht
  obtain ⟨u1, u2⟩ := smirnovU_eq n hx
  have hπ := Real.pi_pos
  have hp : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have hG1 : Real.Gamma (1 / ((n : ℝ) + 2)) ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  have hG2 : Real.Gamma (-(1 / ((n : ℝ) + 2))) ≠ 0 := by
    have h1 := Real.Gamma_add_one (s := -(1 / ((n : ℝ) + 2))) (by linarith)
    have h2 : 0 < Real.Gamma (-(1 / ((n : ℝ) + 2)) + 1) := Real.Gamma_pos_of_pos (by
      have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := genAiryP_le n
      linarith)
    intro h; rw [h, mul_zero] at h1; linarith
  have k1 : ((√π / (2 ^ (((n : ℝ) + 4) / (2 * (n + 2))) * Real.Gamma (1 / (n + 2))) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (div_ne_zero (by positivity) (mul_ne_zero (by positivity) hG1))
  have k2 : ((√π * ((n : ℝ) + 2) ^ (2 / ((n : ℝ) + 2)) /
      (2 ^ (((n : ℝ) + 4) / (2 * (n + 2))) * Real.Gamma (-(1 / (n + 2)))) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (div_ne_zero (by positivity) (mul_ne_zero (by positivity) hG2))
  have he : ∀ x : ℂ, (-x) ^ (n + 2) = x ^ (n + 2) := fun x => (hn.add even_two).neg_pow x
  have f1 : ∀ x, smirnovF1 n (-x) = smirnovF1 n x := fun x => by rw [smirnovF1, he, smirnovF1]
  have f2 : ∀ x, smirnovF2 n (-x) = -smirnovF2 n x := fun x => by rw [smirnovF2, he, smirnovF2]; ring
  rw [u1, u2, olverAiryW, olverAiryW, mul_neg, f1, f2, ofReal_mul]
  generalize ((√π / (2 ^ (((n : ℝ) + 4) / (2 * (n + 2))) * Real.Gamma (1 / (n + 2))) : ℝ) : ℂ) = K1 at *
  generalize ((√π * ((n : ℝ) + 2) ^ (2 / ((n : ℝ) + 2)) /
    (2 ^ (((n : ℝ) + 4) / (2 * (n + 2))) * Real.Gamma (-(1 / (n + 2)))) : ℝ) : ℂ) = K2 at *
  constructor
  · field_simp; ring
  · field_simp; ring

/-- For `t > 0` and `m` even, `W_m(±t) = (½π)^{1/2} csc(π/m)t^{1/2}(J_{−1/m}(t^{m/2}) ∓ J_{1/m}(t^{m/2}))`; in particular
`W_m(±t)` is real. -/
theorem olverAiryW_eq_besselJ {n : ℕ} (hn : Even n) {t : ℝ} (ht : 0 < t) :
    olverAiryW n t = ((√(π / 2) / Real.sin (π / (n + 2)) * t ^ (1 / 2 : ℝ) *
      (besselJr (-(1 / ((n : ℝ) + 2))) (t ^ (((n : ℝ) + 2) / 2)) -
        besselJr (1 / ((n : ℝ) + 2)) (t ^ (((n : ℝ) + 2) / 2))) : ℝ) : ℂ) ∧
    olverAiryW n (-t) = ((√(π / 2) / Real.sin (π / (n + 2)) * t ^ (1 / 2 : ℝ) *
      (besselJr (-(1 / ((n : ℝ) + 2))) (t ^ (((n : ℝ) + 2) / 2)) +
        besselJr (1 / ((n : ℝ) + 2)) (t ^ (((n : ℝ) + 2) / 2))) : ℝ) : ℂ) := by
  have hm : (0 : ℝ) < n + 2 := by positivity
  have hβ := olverScale_pos n
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := dlmf_9_13_23_24 hn ht
  set p : ℝ := 1 / ((n : ℝ) + 2) with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 / 2 := genAiryP_le n
  -- `ζ(βt) = t^{m/2}`
  have hz : 2 / ((n : ℝ) + 2) * (olverScale n * t) ^ (((n : ℝ) + 2) / 2) = t ^ (((n : ℝ) + 2) / 2) := by
    rw [Real.mul_rpow hβ.le ht.le, olverScale, ← Real.rpow_mul (by positivity),
      show 2 / ((n : ℝ) + 2) * ((n + 2) / 2) = 1 by field_simp, Real.rpow_one]
    field_simp
  have hs := sin_pi_div_pos n
  have hsp : Real.sin (π * p) = Real.sin (π / (n + 2)) := by rw [hp, mul_one_div]
  have hG := Real.Gamma_mul_Gamma_one_sub p
  rw [hsp] at hG
  have hG1 := Real.Gamma_pos_of_pos hp0
  have g1 : Real.Gamma (((n : ℝ) + 1) / (n + 2)) = Real.Gamma (1 - p) := by congr 1; rw [hp]; field_simp; ring
  have g2 : Real.Gamma (((n : ℝ) + 3) / (n + 2)) = p * Real.Gamma p := by
    rw [← Real.Gamma_add_one hp0.ne']; congr 1; rw [hp]; field_simp; ring
  have g3 : Real.Gamma (1 - p) = -p * Real.Gamma (-p) := by
    rw [← Real.Gamma_add_one (by linarith : -p ≠ 0)]; congr 1; ring
  have hG1p : 0 < Real.Gamma (1 - p) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : Real.Gamma (-p) ≠ 0 := fun h => by rw [h, mul_zero] at g3; linarith
  -- powers of `m` and `2`: `b = m^p`, `d = 2^p`
  set b := ((n : ℝ) + 2) ^ p with hb
  set d := (2 : ℝ) ^ p with hd
  have hb0 : 0 < b := by positivity
  have hd0 : 0 < d := by positivity
  have p1 : ((n : ℝ) + 2) ^ (2 / ((n : ℝ) + 2)) = b ^ 2 := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hm.le]; congr 1; rw [hp]; push_cast; ring
  have p2 : (2 : ℝ) ^ (((n : ℝ) + 4) / (2 * (n + 2))) = √2 * d := by
    rw [Real.sqrt_eq_rpow, hd, ← Real.rpow_add two_pos]; congr 1; rw [hp]; field_simp; ring
  have p3 : (olverScale n * t) ^ (1 / 2 : ℝ) = b / d * t ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow hβ.le ht.le, olverScale, ← Real.rpow_mul (by positivity), hb, hd,
      ← Real.div_rpow hm.le two_pos.le]
    congr 2; rw [hp]; ring
  have p4 : √(π / 2) = √π / √2 := Real.sqrt_div hπ.le 2
  have s2 : √2 * √2 = 2 := Real.mul_self_sqrt two_pos.le
  have sπ : √π * √π = π := Real.mul_self_sqrt hπ.le
  have s20 : 0 < √2 := by positivity
  have sπ0 := Real.sqrt_pos.2 hπ
  set T := t ^ (((n : ℝ) + 2) / 2)
  -- solve for the sum and the difference
  have hsum : olverAiryW n t + olverAiryW n (-t) =
      ((2 * (√(π / 2) / Real.sin (π / (n + 2)) * t ^ (1 / 2 : ℝ)) * besselJr (-p) T : ℝ) : ℂ) := by
    have k1 : ((√π / (2 ^ (((n : ℝ) + 4) / (2 * (n + 2))) * Real.Gamma p) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (by positivity)
    refine mul_left_cancel₀ k1 ?_
    rw [← h1, ← ofReal_mul, smirnovU1, hz, g1, p2, p3, p4]
    congr 1
    have hG' : Real.Gamma (1 - p) = π / (Real.sin (π / (n + 2)) * Real.Gamma p) := by
      rw [eq_div_iff (by positivity)]; field_simp at hG; linarith
    rw [hG']
    change 1 / b * _ * _ * besselJr (-p) T = _
    generalize besselJr (-p) T = J
    generalize Real.sin (π / (n + 2)) = s at *
    generalize Real.Gamma p = G at *
    generalize t ^ (1 / 2 : ℝ) = τ at *
    field_simp
    linear_combination (-J * τ) * 2 * sπ + J * τ * π * s2
  have hdiff : olverAiryW n t - olverAiryW n (-t) =
      ((-(2 * (√(π / 2) / Real.sin (π / (n + 2)) * t ^ (1 / 2 : ℝ))) * besselJr p T : ℝ) : ℂ) := by
    have k2 : ((√π * ((n : ℝ) + 2) ^ (2 / ((n : ℝ) + 2)) /
        (2 ^ (((n : ℝ) + 4) / (2 * (n + 2))) * Real.Gamma (-p)) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (div_ne_zero (by positivity) (mul_ne_zero (by positivity) hG2))
    refine mul_left_cancel₀ k2 ?_
    rw [← h2, ← ofReal_mul, smirnovU2, hz, g2, p1, p2, p3, p4]
    congr 1
    have hG' : p * Real.Gamma p = -(π / (Real.sin (π / (n + 2)) * Real.Gamma (-p))) := by
      rw [g3] at hG
      field_simp at hG ⊢; linarith
    rw [hG']
    change b * _ * _ * besselJr p T = _
    generalize besselJr p T = J
    generalize Real.sin (π / (n + 2)) = s at *
    generalize Real.Gamma (-p) = G at *
    generalize t ^ (1 / 2 : ℝ) = τ at *
    field_simp
    linear_combination (J * τ) * 2 * sπ - J * τ * π * s2
  constructor
  · push_cast at hsum hdiff ⊢; linear_combination (hsum + hdiff) / 2
  · push_cast at hsum hdiff ⊢; linear_combination (hsum - hdiff) / 2

end Azurite.DLMF
