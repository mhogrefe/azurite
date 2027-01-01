/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section5

@[expose] public section

/-!
# §8.6: integral representations of `γ(a, z)`

* 8.6.1 and 8.6.8 come from the series `F(a, z) = ∑ (−z)ᵏ/(k!(a + k))` of §8.5
  (`incGammaLowerCont_eq_series`). Integrating the exponential series termwise
  (`integral_tsum_of_summable_integral_norm`) gives
  `∫_{−π}^{π} e^{iaθ} e^{z e^{iθ}} dθ = 2 sin(πa) F(a, z)` (`integral_loop_eq`), with
  `∫_{−π}^{π} e^{i(a+k)θ} dθ = 2(−1)ᵏ sin(πa)/(a + k)`.
  - The integrand of 8.6.1 is the even part of `e^{iat + z e^{it}}` (`integral_half_loop`).
  - The loop `∫_{−1}^{(0+)}` of 8.6.8 is taken as the unit circle from `−1`, `t = e^{iθ}`, with
    `t^{a−1} = e^{i(a−1)θ}` (`loopIntegralUnit`): continuous along the path, the principal value
    on the open arc (`loop_cpow_eq`). DLMF's loop is any deformation of it.
* 8.6.3 is `J_{a−1}(z) = ∫₀¹ s^{a−1} e^{−zs} ds` with `s = e^{−t}` (`integral_comp_exp`,
  `integral_comp_neg_Ioi`).

The representations of `Γ(a, z)` along rays (8.6.4, 8.6.5, 8.6.7) are in `Section6Ray.lean`.

**Deferred.**
* 8.6.2 and 8.6.6 need the Bessel functions `J_a` and `K_a` (Chapter 10).
* 8.6.9 needs the general values `Γ(−a, z e^{±πi})` on an indented path around the pole `t = 1`.
* The Mellin–Barnes integrals 8.6.10–8.6.12 need residue sums over infinitely many poles of `Γ`.
-/

open Complex Filter Topology Set MeasureTheory Finset intervalIntegral
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The principal `γ` through the series -/

/-- `γ(a, z) = z^a F(a, z)` for the principal `γ`, `ℜa > 0`, every `z`. -/
theorem incGammaLower_eq_series {a : ℂ} (ha : 0 < a.re) (z : ℂ) :
    incGammaLower a z = z ^ a * incGammaSeries a z := by
  by_cases hz0 : z = 0
  · have ha0 : a ≠ 0 := fun h => by rw [h, zero_re] at ha; exact lt_irrefl _ ha
    subst hz0
    simp [incGammaLower, zero_cpow ha0]
  · rw [incGammaLower_eq_cpow_mul hz0, incGammaJ_eq_series ha]

/-! ### The loop on the unit circle -/

/-- `∫_{−π}^{π} e^{icθ} dθ = 2 sin(πc)/c`, `c ≠ 0`. -/
theorem integral_exp_mul_I {c : ℂ} (hc : c ≠ 0) :
    ∫ θ in (-π)..π, cexp (c * I * θ) = 2 * Complex.sin (c * π) / c := by
  have hcI : c * I ≠ 0 := mul_ne_zero hc I_ne_zero
  rw [integral_exp_mul_complex hcI, Complex.sin]
  rw [show c * I * ((-π : ℝ) : ℂ) = -(c * π) * I by push_cast; ring,
    show c * I * ((π : ℝ) : ℂ) = c * π * I by ring, div_eq_div_iff hcI hc]
  ring_nf
  rw [I_sq]
  ring

/-- `∫_{−π}^{π} e^{iaθ} e^{z e^{iθ}} dθ = 2 sin(πa) F(a, z)`, `a ≠ 0, −1, −2, …`. -/
theorem integral_loop_eq {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) (z : ℂ) :
    ∫ θ in (-π)..π, cexp (a * I * θ) * cexp (z * cexp (I * θ)) =
      2 * Complex.sin (a * π) * incGammaSeries a z := by
  set F : ℕ → ℝ → ℂ := fun k θ => z ^ k / k ! * cexp ((a + k) * I * θ) with hF
  have hexp : ∀ w : ℂ, cexp w = ∑' k : ℕ, w ^ k / k ! := fun w => by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have hterm : ∀ θ : ℝ, cexp (a * I * θ) * cexp (z * cexp (I * θ)) = ∑' k, F k θ := by
    intro θ
    rw [hexp (z * cexp (I * θ)), ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    show _ = z ^ k / k ! * cexp ((a + k) * I * θ)
    rw [mul_pow, ← Complex.exp_natCast_mul,
      show (a + k) * I * θ = a * I * θ + k * (I * θ) by ring, Complex.exp_add]
    ring
  have hnorm : ∀ k : ℕ, ∀ θ : ℝ,
      ‖F k θ‖ = ‖z‖ ^ k / k ! * Real.exp (-(a.im * θ)) := by
    intro k θ
    rw [hF]
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_exp]
    congr 2
    simp [mul_re, mul_im]
  have hle : -π ≤ π := by linarith [Real.pi_pos]
  have hcont : ∀ k, Continuous (F k) := fun k => by rw [hF]; fun_prop
  have hint : ∀ k, Integrable (F k) (volume.restrict (Ioc (-π) π)) := fun k =>
    (hcont k).integrableOn_Ioc
  have hsum : Summable fun k => ∫ θ, ‖F k θ‖ ∂(volume.restrict (Ioc (-π) π)) := by
    simp only [hnorm, MeasureTheory.integral_const_mul]
    exact (Real.summable_pow_div_factorial ‖z‖).mul_right _
  have hk : ∀ k : ℕ, ∫ θ in (-π)..π, F k θ =
      2 * Complex.sin (a * π) * ((-z) ^ k / (k ! * (a + k))) := by
    intro k
    have hak := add_natCast_ne_zero_of_ne_neg ha k
    have hk0 : (k ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    rw [hF, intervalIntegral.integral_const_mul, integral_exp_mul_I hak,
      show (a + k) * π = a * π + k * π by ring, Complex.sin_antiperiodic.add_nat_mul_eq k,
      neg_pow z k]
    field_simp
  rw [intervalIntegral.integral_of_le hle]
  simp only [hterm]
  rw [← integral_tsum_of_summable_integral_norm hint hsum, incGammaSeries, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [← hk k, intervalIntegral.integral_of_le hle]

/-- The integrand of 8.6.1 is the even part of `e^{iat} e^{z e^{it}}`:
`∫₀^π e^{z cos t} cos(at + z sin t) dt = ½ ∫_{−π}^{π} e^{iat} e^{z e^{it}} dt`. -/
theorem integral_half_loop (a z : ℂ) :
    ∫ t in (0 : ℝ)..π, cexp (z * Real.cos t) * Complex.cos (a * t + z * Real.sin t) =
      1 / 2 * ∫ θ in (-π)..π, cexp (a * I * θ) * cexp (z * cexp (I * θ)) := by
  set g : ℝ → ℂ := fun θ => cexp (a * I * θ) * cexp (z * cexp (I * θ)) with hg
  have heI : ∀ t : ℝ, cexp (I * t) = Real.cos t + Real.sin t * I := fun t => by
    rw [show I * (t : ℂ) = t * I by ring, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
  have hpos : ∀ t : ℝ, g t = cexp (z * Real.cos t + (a * t + z * Real.sin t) * I) := by
    intro t
    rw [hg]
    dsimp only
    rw [heI, ← Complex.exp_add]
    congr 1
    ring
  have hneg : ∀ t : ℝ, g (-t) = cexp (z * Real.cos t - (a * t + z * Real.sin t) * I) := by
    intro t
    rw [hg]
    dsimp only
    rw [heI, Real.cos_neg, Real.sin_neg, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hpt : ∀ t : ℝ, cexp (z * Real.cos t) * Complex.cos (a * t + z * Real.sin t) =
      (g t + g (-t)) / 2 := by
    intro t
    rw [hpos, hneg, Complex.cos, sub_eq_add_neg, Complex.exp_add, Complex.exp_add,
      show -((a * t + z * Real.sin t) * I) = -(a * t + z * Real.sin t) * I by ring]
    ring
  have hgc : Continuous g := by rw [hg]; fun_prop
  simp only [hpt]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (f := g) (g := fun x => g (-x))
      (hgc.intervalIntegrable _ _) ((hgc.comp continuous_neg).intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg (f := g), neg_zero,
    add_comm (∫ x in (0 : ℝ)..π, g x),
    intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable _ _)
      (hgc.intervalIntegrable _ _)]
  ring

theorem sin_pi_mul_ne_zero_of_ne_int {a : ℂ} (ha : ∀ n : ℤ, a ≠ n) : Complex.sin (π * a) ≠ 0 := by
  rw [Ne, Complex.sin_eq_zero_iff]
  rintro ⟨k, hk⟩
  exact ha k (mul_left_cancel₀ (by exact_mod_cast Real.pi_ne_zero : (π : ℂ) ≠ 0)
    (by rw [hk]; ring))

theorem ne_neg_of_ne_int {a : ℂ} (ha : ∀ n : ℤ, a ≠ n) : ∀ n : ℕ, a ≠ -n := fun n h =>
  ha (-n) (by rw [h]; push_cast; ring)

/-! ### 8.6.1 -/

/-- `z^a F(a, z) = (z^a/sin(πa)) ∫₀^π e^{z cos t} cos(at + z sin t) dt`, `a ∉ ℤ`. -/
theorem cpow_mul_incGammaSeries_eq_integral {a : ℂ} (ha : ∀ n : ℤ, a ≠ n) (z : ℂ) :
    z ^ a * incGammaSeries a z = z ^ a / Complex.sin (π * a) *
      ∫ t in (0 : ℝ)..π, cexp (z * Real.cos t) * Complex.cos (a * t + z * Real.sin t) := by
  have hs := sin_pi_mul_ne_zero_of_ne_int ha
  rw [integral_half_loop, integral_loop_eq (ne_neg_of_ne_int ha), mul_comm a]
  field_simp

/-- **DLMF 8.6.1**: `γ(a, z) = (z^a/sin(πa)) ∫₀^π e^{z cos t} cos(at + z sin t) dt`, `a ∉ ℤ`, for
the continued `γ`, `z ∉ (−∞, 0]`. -/
theorem dlmf_8_6_1 {a : ℂ} (ha : ∀ n : ℤ, a ≠ n) {z : ℂ} (hz : z ∈ slitPlane) :
    incGammaLowerCont a z = z ^ a / Complex.sin (π * a) *
      ∫ t in (0 : ℝ)..π, cexp (z * Real.cos t) * Complex.cos (a * t + z * Real.sin t) := by
  rw [incGammaLowerCont_eq_series (ne_neg_of_ne_int ha) hz]
  exact cpow_mul_incGammaSeries_eq_integral ha z

/-- **DLMF 8.6.1** for the principal `γ`: `ℜa > 0`, `a ∉ ℤ`, every `z`. -/
theorem dlmf_8_6_1_principal {a : ℂ} (ha : 0 < a.re) (ha' : ∀ n : ℤ, a ≠ n) (z : ℂ) :
    incGammaLower a z = z ^ a / Complex.sin (π * a) *
      ∫ t in (0 : ℝ)..π, cexp (z * Real.cos t) * Complex.cos (a * t + z * Real.sin t) := by
  rw [incGammaLower_eq_series ha]
  exact cpow_mul_incGammaSeries_eq_integral ha' z

/-! ### 8.6.8 -/

/-- The loop integral `∫_{−1}^{(0+)} t^{a−1} e^{zt} dt` of 8.6.8 on the unit circle from `−1`:
`t = e^{iθ}`, `−π ≤ θ ≤ π`, with `t^{a−1} = e^{i(a−1)θ}` (continuous along the path, principal on
the positive axis). -/
noncomputable def loopIntegralUnit (a z : ℂ) : ℂ :=
  ∫ θ in (-π)..π, cexp ((a - 1) * I * θ) * cexp (z * cexp (I * θ)) * (I * cexp (I * θ))

/-- On the open arc `−π < θ < π` the power along the loop is the principal one. -/
theorem loop_cpow_eq (a : ℂ) {θ : ℝ} (hθ : θ ∈ Ioo (-π) π) :
    cexp (I * θ) ^ (a - 1) = cexp ((a - 1) * I * θ) := by
  rw [cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp]
  · ring_nf
  · simp [hθ.1]
  · simp [hθ.2.le]

theorem loopIntegralUnit_eq (a z : ℂ) :
    loopIntegralUnit a z = I * ∫ θ in (-π)..π, cexp (a * I * θ) * cexp (z * cexp (I * θ)) := by
  rw [loopIntegralUnit, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [show cexp (a * I * θ) = cexp ((a - 1) * I * θ) * cexp (I * θ) by
    rw [← Complex.exp_add]; ring_nf]
  ring

/-- `z^a F(a, z) = (−i z^a/(2 sin(πa))) ∫_{−1}^{(0+)} t^{a−1} e^{zt} dt`, `a ∉ ℤ`. -/
theorem cpow_mul_incGammaSeries_eq_loop {a : ℂ} (ha : ∀ n : ℤ, a ≠ n) (z : ℂ) :
    z ^ a * incGammaSeries a z =
      -I * z ^ a / (2 * Complex.sin (π * a)) * loopIntegralUnit a z := by
  have hs := sin_pi_mul_ne_zero_of_ne_int ha
  rw [loopIntegralUnit_eq, integral_loop_eq (ne_neg_of_ne_int ha), mul_comm a]
  field_simp
  rw [I_sq]
  ring

/-- **DLMF 8.6.8**: `γ(a, z) = (−i z^a/(2 sin(πa))) ∫_{−1}^{(0+)} t^{a−1} e^{zt} dt`, `a ∉ ℤ`, the
loop on the unit circle (`loopIntegralUnit`), for the continued `γ`, `z ∉ (−∞, 0]`. -/
theorem dlmf_8_6_8 {a : ℂ} (ha : ∀ n : ℤ, a ≠ n) {z : ℂ} (hz : z ∈ slitPlane) :
    incGammaLowerCont a z = -I * z ^ a / (2 * Complex.sin (π * a)) * loopIntegralUnit a z := by
  rw [incGammaLowerCont_eq_series (ne_neg_of_ne_int ha) hz]
  exact cpow_mul_incGammaSeries_eq_loop ha z

/-- **DLMF 8.6.8** for the principal `γ`: `ℜa > 0`, `a ∉ ℤ`, every `z`. -/
theorem dlmf_8_6_8_principal {a : ℂ} (ha : 0 < a.re) (ha' : ∀ n : ℤ, a ≠ n) (z : ℂ) :
    incGammaLower a z = -I * z ^ a / (2 * Complex.sin (π * a)) * loopIntegralUnit a z := by
  rw [incGammaLower_eq_series ha]
  exact cpow_mul_incGammaSeries_eq_loop ha' z

/-! ### 8.6.3 -/

/-- `J_{a−1}(z) = ∫₀^∞ e^{−at − z e^{−t}} dt` (`s = e^{−t}`). -/
theorem incGammaJ_eq_integral_exp (a z : ℂ) :
    incGammaJ (a - 1) z = ∫ t in Ioi (0 : ℝ), cexp (-(a * t) - z * Real.exp (-t)) := by
  set h : ℝ → ℂ := fun s => (s : ℂ) ^ (a - 1) * cexp (-(z * s)) with hh
  have h1 : incGammaJ (a - 1) z = ∫ y in Ioi (0 : ℝ), (Set.Iic (1 : ℝ)).indicator h y := by
    rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, incGammaJ,
      intervalIntegral.integral_of_le zero_le_one]
  have h2 : (fun x : ℝ => Real.exp x • (Set.Iic (1 : ℝ)).indicator h (Real.exp x)) =
      (Set.Iic (0 : ℝ)).indicator (fun x => cexp (a * x - z * Real.exp x)) := by
    funext x
    by_cases hx : x ≤ 0
    · have hx1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx
      rw [indicator_of_mem (by exact hx1 : Real.exp x ∈ Set.Iic 1),
        indicator_of_mem (by exact hx : x ∈ Set.Iic 0), hh]
      dsimp only
      rw [Complex.real_smul, cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos x).ne'),
        ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp, Complex.ofReal_exp,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    · have hx1 : ¬ Real.exp x ≤ 1 := fun h => hx (Real.exp_le_one_iff.mp h)
      rw [indicator_of_notMem (by exact hx1 : Real.exp x ∉ Set.Iic 1),
        indicator_of_notMem (by exact hx : x ∉ Set.Iic 0), smul_zero]
  have hneg := integral_comp_neg_Ioi (0 : ℝ) (fun x : ℝ => cexp (a * x - z * Real.exp x))
  rw [neg_zero] at hneg
  rw [h1, ← integral_comp_exp, h2, MeasureTheory.integral_indicator measurableSet_Iic, ← hneg]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  push_cast
  ring_nf

/-- **DLMF 8.6.3**: `γ(a, z) = z^a ∫₀^∞ exp(−at − z e^{−t}) dt`, `ℜa > 0`, every `z`. -/
theorem dlmf_8_6_3 {a : ℂ} (ha : 0 < a.re) (z : ℂ) :
    incGammaLower a z = z ^ a * ∫ t in Ioi (0 : ℝ), cexp (-(a * t) - z * Real.exp (-t)) := by
  rw [← incGammaJ_eq_integral_exp]
  by_cases hz0 : z = 0
  · have ha0 : a ≠ 0 := fun h => by rw [h, zero_re] at ha; exact lt_irrefl _ ha
    subst hz0
    simp [incGammaLower, zero_cpow ha0]
  · exact incGammaLower_eq_cpow_mul hz0

end Azurite.DLMF
