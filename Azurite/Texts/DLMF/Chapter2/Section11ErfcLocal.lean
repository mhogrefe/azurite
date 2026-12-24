/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter2.Section11ErfcW
public import Azurite.Texts.DLMF.Chapter7.Section7Analytic

@[expose] public section

/-!
# DLMF 2.11.15 near the Stokes line: the erfc term

Olver (1991a, §3). Near `θ = π` the pole `τ₀ = −e^{iθ}` of the integrand of 2.11.12 approaches
the saddle point `τ = 1`. In the variable `w` of `Section11ErfcW` (`w(τ₀) = −ic(θ)`) the pole
part integrates to the complementary error function (Olver's (3.10), from the Faddeeva
representation 7.7.2: `integral_gauss_div_left`, `integral_gauss_div_right`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- Olver (1991a, (3.10)), `ℜc < 0`: `∫_ℝ e^{−ay²}/(y + ic) dy = πi e^{ac²} erfc(−√a c)`. -/
theorem integral_gauss_div_left {a : ℝ} (ha : 0 < a) {c : ℂ} (hc : c.re < 0) :
    ∫ y : ℝ, cexp (-(a * (y : ℂ) ^ 2)) / (y + I * c) =
      π * I * cexp (a * c ^ 2) * erfc (-((Real.sqrt a : ℂ) * c)) := by
  set sa := Real.sqrt a
  have hsa : 0 < sa := Real.sqrt_pos.mpr ha
  have hsac : (sa : ℂ) ≠ 0 := by exact_mod_cast hsa.ne'
  set z : ℂ := -(I * c * sa)
  have hz : 0 < z.im := by
    simp only [z, neg_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul,
      mul_zero, zero_add]
    nlinarith
  have h72 := dlmf_7_7_2 hz
  rw [dlmf_7_2_3] at h72
  set g : ℝ → ℂ := fun t => cexp (-(t : ℂ) ^ 2) / (t - z)
  have hscale := MeasureTheory.Measure.integral_comp_mul_left g sa
  have hpt : ∀ y : ℝ, g (sa * y) = (sa : ℂ)⁻¹ * (cexp (-(a * (y : ℂ) ^ 2)) / (y + I * c)) := by
    intro y
    simp only [g, z]
    have hyc : (y : ℂ) + I * c ≠ 0 := fun h => by
      have := congrArg Complex.im h; simp at this; linarith
    have hsq : ((sa : ℂ)) ^ 2 = a := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt ha.le]
    push_cast
    rw [show ((sa : ℂ) * y) ^ 2 = a * (y : ℂ) ^ 2 by rw [mul_pow, hsq]]
    rw [show (sa : ℂ) * y - -(I * c * sa) = sa * (y + I * c) by ring]
    field_simp
  simp_rw [hpt] at hscale
  rw [integral_const_mul, abs_inv, abs_of_pos hsa, Complex.real_smul] at hscale
  have hint : ∫ t : ℝ, g t = π * I * (cexp (-z ^ 2) * erfc (-I * z)) := by
    have hπ : (π : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
    rw [h72]; field_simp
  have e1 : -z ^ 2 = a * c ^ 2 := by
    simp only [z]
    rw [neg_sq, mul_pow, mul_pow, I_sq, ← Complex.ofReal_pow, Real.sq_sqrt ha.le]; ring
  have e2 : -I * z = -((sa : ℂ) * c) := by
    simp only [z]; ring_nf; rw [I_sq]; ring
  rw [hint, e1, e2] at hscale
  have hs2 : (∫ y : ℝ, cexp (-(a * (y : ℂ) ^ 2)) / (y + I * c)) =
      (sa : ℂ) * ((sa : ℂ)⁻¹ * ∫ y : ℝ, cexp (-(a * (y : ℂ) ^ 2)) / (y + I * c)) := by
    field_simp
  rw [hs2, hscale]
  push_cast
  field_simp

/-- Olver (1991a, (3.10)), `ℜc > 0`: `∫_ℝ e^{−ay²}/(y + ic) dy = −πi e^{ac²} erfc(√a c)`. -/
theorem integral_gauss_div_right {a : ℝ} (ha : 0 < a) {c : ℂ} (hc : 0 < c.re) :
    ∫ y : ℝ, cexp (-(a * (y : ℂ) ^ 2)) / (y + I * c) =
      -(π * I * cexp (a * c ^ 2) * erfc ((Real.sqrt a : ℂ) * c)) := by
  have hneg := MeasureTheory.Measure.integral_comp_mul_left
    (fun y : ℝ => cexp (-(a * (y : ℂ) ^ 2)) / (y + I * c)) (-1)
  simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul] at hneg
  rw [← hneg]
  have hpt : ∀ y : ℝ, cexp (-(a * ((-1 * y : ℝ) : ℂ) ^ 2)) / (((-1 * y : ℝ) : ℂ) + I * c) =
      -(cexp (-(a * (y : ℂ) ^ 2)) / (y + I * (-c))) := by
    intro y
    have h1 : (y : ℂ) + I * (-c) ≠ 0 := fun h => by
      have := congrArg Complex.im h; simp at this; linarith
    have h2 : ((-1 * y : ℝ) : ℂ) + I * c = -((y : ℂ) + I * (-c)) := by push_cast; ring
    rw [h2, div_neg]
    congr 2; push_cast; ring_nf
  simp_rw [hpt]
  rw [integral_neg, integral_gauss_div_left ha (by simpa using hc)]
  simp

/-! ### The pole and the regular part -/

/-- The pole `τ₀ = −e^{iθ} = e^{i(θ−π)}` of `1/(e^{iθ} + τ)`. -/
noncomputable def stokesTau0 (θ : ℝ) : ℂ := cexp (((θ - π : ℝ) : ℂ) * I)

theorem stokesTau0_eq (θ : ℝ) : stokesTau0 θ = -cexp (θ * I) := by
  rw [stokesTau0, show ((θ - π : ℝ) : ℂ) * I = θ * I - π * I by push_cast; ring, Complex.exp_sub,
    Complex.exp_pi_mul_I]; ring

theorem stokesTau0_ne_zero (θ : ℝ) : stokesTau0 θ ≠ 0 := Complex.exp_ne_zero _

theorem stokesTau0_cpow {θ : ℝ} (hθ : |θ - π| < π) (s : ℂ) :
    stokesTau0 θ ^ s = cexp (s * (((θ - π : ℝ) : ℂ) * I)) := by
  rw [Complex.cpow_def_of_ne_zero (stokesTau0_ne_zero θ), stokesTau0, Complex.log_exp]
  · ring_nf
  · simp; linarith [(abs_lt.mp hθ).1]
  · simp; linarith [(abs_lt.mp hθ).2]

/-- The regular part `G(τ) = τ^α/(τ − τ₀) − τ₀^{α−1} τ w′(τ)/(w(τ) − w(τ₀))` of the integrand
(the two simple poles at `τ₀` cancel). -/
noncomputable def stokesG (θ : ℝ) (α u : ℂ) : ℂ :=
  u ^ α / (u - stokesTau0 θ) -
    stokesTau0 θ ^ (α - 1) * u * deriv stokesW u / (stokesW u - stokesW (stokesTau0 θ))

/-- `P τ₀^{α−1} e^{−ρ} e^{ρc²/2} = −e^{−πiq}/(2π)`, `P = e^{−z} e^{(1−q)iθ}/(2π)`. -/
theorem stokes_gauss_coef {ρ θ : ℝ} (hθ : |θ - π| < π) (α : ℂ) :
    cexp (-(ρ * cexp (θ * I))) * cexp ((1 - ((ρ : ℂ) + α)) * (θ * I)) / (2 * π) *
        stokesTau0 θ ^ (α - 1) * cexp (-(ρ : ℂ)) * cexp ((ρ / 2 : ℝ) * stokesC θ ^ 2) =
      -cexp (-(π * I * ((ρ : ℂ) + α))) / (2 * π) := by
  rw [stokesTau0_cpow hθ, stokesC_sq, stokesQ]
  have hπ : (2 * π : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero two_ne_zero this
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_left_inj₀ hπ]
  simp only [← Complex.exp_add]
  rw [show -(π * I * ((ρ : ℂ) + α)) = -(π * I * ((ρ : ℂ) + α)) + π * I - π * I by ring,
    Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one, neg_neg]
  congr 1
  push_cast
  ring

theorem stokes_pole_pt {ρ u : ℝ} (hu : 0 < u) :
    cexp (-(ρ * u)) * (u : ℂ) ^ ((ρ : ℂ) - 1) * u =
      cexp (-(ρ : ℂ)) * cexp (-((ρ / 2 : ℝ) * (realW u : ℂ) ^ 2)) := by
  have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have h1 : (u : ℂ) ^ ((ρ : ℂ) - 1) * u = cexp (Real.log u * ρ) := by
    rw [Complex.cpow_sub _ _ hu0, Complex.cpow_one, div_mul_cancel₀ _ hu0,
      Complex.cpow_def_of_ne_zero hu0, ← Complex.ofReal_log hu.le]
  have hsq := realW_sq hu
  rw [mul_assoc, h1, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [show ((realW u : ℝ) : ℂ) ^ 2 = ((realW u ^ 2 : ℝ) : ℂ) by push_cast; ring, hsq]
  push_cast; ring

theorem integrable_gauss_div {a : ℝ} (ha : 0 < a) {c : ℂ} (hc : c.re ≠ 0) :
    Integrable fun y : ℝ => cexp (-(a * (y : ℂ) ^ 2)) / (y + I * c) := by
  have hne : ∀ y : ℝ, (y : ℂ) + I * c ≠ 0 := fun y h => hc (by
    have := congrArg Complex.im h; simpa using this)
  refine ((integrable_exp_neg_mul_sq ha).div_const |c.re|).mono'
    (Continuous.div (by fun_prop) (by fun_prop) hne).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [norm_div, Complex.norm_exp]
  have hre : (-(a * (y : ℂ) ^ 2)).re = -a * y ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_re]; ring
  rw [hre]
  refine div_le_div_of_nonneg_left (Real.exp_pos _).le (abs_pos.mpr hc) ?_
  have := Complex.abs_im_le_norm ((y : ℂ) + I * c)
  simpa using this

/-- **The representation near the Stokes line** (Olver 1991a, (3.9)–(3.13) in the variable `τ`):
for `0 < |θ − π| < r₁`,
`F_q(ρe^{iθ}) − i e^{−πiq} ½ erfc(√(ρ/2) c(θ)) = P ∫_0^∞ e^{−ρτ} τ^{ρ−1} G(τ) dτ`,
`P = e^{−z} e^{(1−q)iθ}/(2π)`. -/
theorem stokes_repr {r₁ : ℝ} (hr₁ : r₁ ≤ 1) (hsub : Metric.ball (1 : ℂ) r₁ ⊆ stokesU)
    (hd : ∀ τ ∈ Metric.ball (1 : ℂ) r₁, ‖deriv stokesW τ - 1‖ ≤ 1 / 2) {ρ θ : ℝ} (hρ : 0 < ρ)
    (hθ : |θ - π| < r₁) (hθπ : θ ≠ π) {α : ℂ} (hq : 0 < ((ρ : ℂ) + α).re) :
    terminant ((ρ : ℂ) + α) (polarW ρ θ) -
        I * cexp (-(π * I * ((ρ : ℂ) + α))) * (erfc ((Real.sqrt (ρ / 2) : ℂ) * stokesC θ) / 2) =
      cexp (-(ρ * cexp (θ * I))) * cexp ((1 - ((ρ : ℂ) + α)) * (θ * I)) / (2 * π) *
        ∫ u in Ioi (0 : ℝ), cexp (-(ρ * u)) * (u : ℂ) ^ ((ρ : ℂ) - 1) * stokesG θ α u := by
  set q : ℂ := (ρ : ℂ) + α with hqdef
  set c := stokesC θ
  set τ₀ := stokesTau0 θ
  set P := cexp (-(ρ * cexp (θ * I))) * cexp ((1 - q) * (θ * I)) / (2 * π)
  set R := τ₀ ^ (α - 1)
  have hθπ' : |θ - π| < π := lt_of_lt_of_le hθ (hr₁.trans (by linarith [Real.pi_gt_three]))
  have hw0 : stokesW τ₀ = -I * c := stokesW_tau0 hr₁ hsub hd hθ
  have hcre : c.re ≠ 0 := by
    rcases lt_or_gt_of_ne hθπ with h | h
    · exact (stokesC_re_pos (by linarith [(abs_lt.mp hθπ').1, Real.pi_pos]) h).ne'
    · exact (stokesC_re_neg h (by linarith [(abs_lt.mp hθπ').2, Real.pi_pos])).ne
  -- the integral `J` of 2.11.12
  set J := ∫ u in Ioi (0 : ℝ), cexp (-(ρ * u)) * (u : ℂ) ^ (q - 1) / (cexp (θ * I) + u)
  set θ' : ℝ := if θ < π then θ else θ - 2 * π
  have hθ'abs : |θ'| < π := by
    simp only [θ']; split_ifs with h
    · rw [abs_lt]; constructor <;> linarith [(abs_lt.mp hθ).1, (abs_lt.mp hθ).2, hr₁,
        Real.pi_gt_three]
    · have h' : π < θ := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hθπ)
      rw [abs_lt]; constructor <;> linarith [(abs_lt.mp hθ).1, (abs_lt.mp hθ).2, hr₁,
        Real.pi_gt_three]
  have hcexp' : cexp (θ' * I) = cexp (θ * I) := by
    simp only [θ']; split_ifs
    · rfl
    · exact cexp_sub_two_pi_mul_I θ
  have hJint : IntegrableOn (fun u : ℝ => cexp (-(ρ * u)) * (u : ℂ) ^ (q - 1) / (cexp (θ * I) + u))
      (Ioi 0) := by
    have := integrableOn_Jint hρ hθ'abs hq
    simpa only [hcexp'] using this
  -- `F = P J` (plus the residue `i e^{−πiq}` when `θ > π`)
  have hF : terminant q (polarW ρ θ) = P * J + if θ < π then 0 else I * cexp (-(π * I * q)) := by
    have hΓ : Complex.Gamma q ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hq
    have hJ' : Jint ρ θ' α = J := by
      simp only [Jint, J, hcexp', ← hqdef]
    split_ifs with h
    · have := terminant_eq_Jint hρ (show |θ| < π by simpa [θ', h] using hθ'abs) hq
      rw [← hqdef] at this
      rw [show θ' = θ by simp [θ', h]] at hJ'
      rw [this, hJ', cexp_polarW hρ, add_zero]; simp only [P]; ring
    · have hθ'd : θ' = θ - 2 * π := by simp [θ', h]
      have h1 := terminant_eq_Jint hρ hθ'abs hq
      rw [← hqdef] at h1
      rw [polarW_sub_two_pi ρ θ, terminant_add_two_pi_I hΓ, ← hθ'd, h1, hJ', cexp_polarW hρ,
        hcexp', hθ'd]
      simp only [P]
      rw [mul_add]
      congr 1
      · have e : cexp (-(2 * π * I * q)) * cexp ((1 - q) * (((θ - 2 * π : ℝ) : ℂ) * I)) =
            cexp ((1 - q) * (θ * I)) := by
          rw [← Complex.exp_add]
          rw [show -(2 * π * I * q) + (1 - q) * (((θ - 2 * π : ℝ) : ℂ) * I) =
            (1 - q) * (θ * I) + (-1 : ℤ) * (2 * π * I) by push_cast; ring,
            Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        rw [← e]; ring
      · rw [← mul_assoc, mul_comm (cexp _) I, mul_assoc, ← Complex.exp_add]
        congr 2; ring
  -- the pole part, in the variable `w`
  set g : ℝ → ℂ := fun y => cexp (-(((ρ / 2 : ℝ) : ℂ) * (y : ℂ) ^ 2)) / (y + I * c)
  have hg : Integrable g := integrable_gauss_div (by positivity) hcre
  set pole : ℝ → ℂ := fun u => R * cexp (-(ρ : ℂ)) * ((deriv stokesW u).re • g (realW u))
  have hpole : IntegrableOn pole (Ioi 0) := by
    have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul (f := realW)
      (f' := fun x => (deriv stokesW x).re) measurableSet_Ioi
      (fun x hx => (hasDerivAt_realW hx).hasDerivWithinAt) strictMonoOn_realW.injOn g).mp
      (by rw [image_realW]; exact hg.integrableOn)
    have h2 : IntegrableOn (fun x : ℝ => (deriv stokesW x).re • g (realW x)) (Ioi 0) :=
      h.congr_fun (fun x hx => by simp only; rw [abs_of_pos (deriv_stokesW_ofReal hx).2])
        measurableSet_Ioi
    exact h2.const_mul _
  have hpole_int : ∫ u in Ioi (0 : ℝ), pole u = R * cexp (-(ρ : ℂ)) * ∫ y, g y := by
    simp only [pole]
    rw [integral_const_mul, integral_comp_realW g]
  have hpt : ∀ u ∈ Ioi (0 : ℝ), cexp (-(ρ * u)) * (u : ℂ) ^ (q - 1) / (cexp (θ * I) + u) =
      pole u + cexp (-(ρ * u)) * (u : ℂ) ^ ((ρ : ℂ) - 1) * stokesG θ α u := by
    intro u hu
    have hu0 : (0 : ℝ) < u := hu
    have huc : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
    have hden : (u : ℂ) - τ₀ ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp only [τ₀, stokesTau0, sub_im, ofReal_im, Complex.exp_ofReal_mul_I_im,
        zero_sub] at this
      have hs : Real.sin (θ - π) ≠ 0 := by
        rw [Real.sin_sub_pi]; refine neg_ne_zero.mpr ?_
        intro h0
        obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h0
        have h1 := abs_lt.mp hθπ'
        have : (k : ℝ) = 1 := by
          have hk1 : (k : ℝ) * π < 2 * π := by linarith
          have hk0 : 0 < (k : ℝ) * π := by linarith
          have : (0 : ℝ) < k := by nlinarith [Real.pi_pos]
          have : (k : ℝ) < 2 := by nlinarith [Real.pi_pos]
          have hk' : k = 1 := by
            have : 0 < k := by exact_mod_cast ‹(0 : ℝ) < k›
            have : k < 2 := by exact_mod_cast ‹(k : ℝ) < 2›
            omega
          simp [hk']
        rw [this, one_mul] at hk
        exact hθπ (by linarith)
      exact hs (by simpa using this)
    have hW : stokesW u = (realW u : ℂ) := stokesW_ofReal hu0
    have hW' := (deriv_stokesW_ofReal hu0).1
    have hden2 : stokesW u - stokesW τ₀ = (realW u : ℂ) + I * c := by rw [hW, hw0]; ring
    have hden2' : (realW u : ℂ) + I * c ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; exact hcre this
    have hsplit : (u : ℂ) ^ (q - 1) = (u : ℂ) ^ ((ρ : ℂ) - 1) * (u : ℂ) ^ α := by
      rw [← Complex.cpow_add _ _ huc]; congr 1; simp only [q]; ring
    have hpp := stokes_pole_pt (ρ := ρ) hu0
    simp only [pole, g, stokesG]
    rw [show stokesTau0 θ = τ₀ from rfl, show τ₀ ^ (α - 1) = R from rfl]
    rw [hsplit, show cexp (θ * I) + (u : ℂ) = (u : ℂ) - τ₀ by
      simp only [τ₀]; rw [stokesTau0_eq]; ring, hden2, Complex.real_smul, ← hW']
    rw [show R * cexp (-(ρ : ℂ)) * (deriv stokesW u *
        (cexp (-(((ρ / 2 : ℝ) : ℂ) * ((realW u : ℝ) : ℂ) ^ 2)) / ((realW u : ℂ) + I * c))) =
        R * deriv stokesW u / ((realW u : ℂ) + I * c) *
          (cexp (-(ρ : ℂ)) * cexp (-(((ρ / 2 : ℝ) : ℂ) * ((realW u : ℝ) : ℂ) ^ 2))) by ring,
      ← hpp]
    ring
  set rest : ℝ → ℂ := fun u => cexp (-(ρ * u)) * (u : ℂ) ^ ((ρ : ℂ) - 1) * stokesG θ α u
  have hrestI : IntegrableOn rest (Ioi 0) :=
    (hJint.sub hpole).congr_fun (fun u hu => by simp only [Pi.sub_apply]; rw [hpt u hu]; ring)
      measurableSet_Ioi
  have hJ : J = R * cexp (-(ρ : ℂ)) * (∫ y, g y) + ∫ u in Ioi (0 : ℝ), rest u := by
    rw [← hpole_int, ← integral_add hpole hrestI]
    exact setIntegral_congr_fun measurableSet_Ioi hpt
  have hcoef := stokes_gauss_coef (ρ := ρ) hθπ' α
  rw [← hqdef] at hcoef
  have hρ2 : (0 : ℝ) < ρ / 2 := by positivity
  have hπ0 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  show terminant q (polarW ρ θ) - I * cexp (-(π * I * q)) *
      (erfc ((Real.sqrt (ρ / 2) : ℂ) * c) / 2) = P * ∫ u in Ioi (0 : ℝ), rest u
  rw [hF, hJ]
  have hPR : P * (R * cexp (-(ρ : ℂ))) * cexp (((ρ / 2 : ℝ) : ℂ) * c ^ 2) =
      -cexp (-(π * I * q)) / (2 * π) := by
    rw [← hcoef]; simp only [P, R, τ₀, c]; ring
  split_ifs with h
  · have hc : 0 < c.re := stokesC_re_pos (by linarith [(abs_lt.mp hθπ').1, Real.pi_pos]) h
    rw [integral_gauss_div_right hρ2 hc]
    linear_combination (norm := (field_simp; ring)) (-(π * I * erfc ((Real.sqrt (ρ / 2) : ℂ) * c))) * hPR
  · have h' : π < θ := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hθπ)
    have hc : c.re < 0 := stokesC_re_neg h' (by linarith [(abs_lt.mp hθπ').2, Real.pi_pos])
    rw [integral_gauss_div_left hρ2 hc, dlmf_7_4_2]
    linear_combination (norm := (field_simp; ring)) (π * I * (2 - erfc ((Real.sqrt (ρ / 2) : ℂ) * c))) * hPR

/-! ### Laplace's method by moments -/

theorem cexp_mul_cpow_eq_ofReal {ρ u : ℝ} (hu : 0 < u) :
    cexp (-(ρ * u)) * (u : ℂ) ^ ((ρ : ℂ) - 1) =
      ((Real.exp (-(ρ * u)) * u ^ (ρ - 1) : ℝ) : ℂ) := by
  rw [show (ρ : ℂ) - 1 = ((ρ - 1 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hu.le]
  push_cast; ring

/-- **Laplace's method by moments.** If `f(u) = ∑_{k<2K} gₖ (u − 1)^k + O((u − 1)^{2K}(u^M + u^{−M}))`
on `u > 0`, then `∫_0^∞ e^{−ρu} u^{ρ−1} f(u) du = μ_0 ∑_{s<K} λₛ/ρˢ + O(μ_0 ρ^{−K})` with
`λₛ = ∑_{k≤2s} gₖ [xˢ] mₖ(x)`, `μ_0 = gMom ρ 0 0`; the constants depend only on the bounds. -/
theorem laplace_moments (K M : ℕ) {B C₀ : ℝ} (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀) :
    ∃ C ρ₀ : ℝ, 1 ≤ ρ₀ ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ∀ (f : ℝ → ℂ) (g : ℕ → ℂ),
      ContinuousOn f (Ioi 0) → (∀ k < 2 * K, ‖g k‖ ≤ B) →
      (∀ u : ℝ, 0 < u → ‖f u - ∑ k ∈ Finset.range (2 * K), g k * ((u : ℂ) - 1) ^ k‖ ≤
        C₀ * ((u - 1) ^ (2 * K) * (u ^ (M : ℝ) + u ^ (-(M : ℝ))))) →
      ‖(∫ u in Ioi (0 : ℝ), cexp (-(ρ * u)) * (u : ℂ) ^ ((ρ : ℂ) - 1) * f u) -
          (gMom ρ 0 0 : ℂ) * ∑ s ∈ Finset.range K,
            (∑ k ∈ Finset.range (2 * s + 1), g k * (mPoly k).coeff s) / (ρ : ℂ) ^ s‖ ≤
        C * gMom ρ 0 0 / ρ ^ K := by
  set N := 2 * K with hNdef
  obtain ⟨C₂, hC₂, hmom⟩ := gMom_bound (M : ℝ) N
  set D : ℝ := ∑ k ∈ Finset.range N,
    ∑ s ∈ Finset.range ((mPoly k).natDegree + 1 + K), |(mPoly k).coeff s|
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨N * B * D + C₀ * C₂ * (2 * 2 ^ M), max 1 (2 * M + 2), le_max_left _ _,
    fun ρ hρ f g hf hg hrem => ?_⟩
  have hρ1 : 1 ≤ ρ := le_trans (le_max_left _ _) hρ
  have hρ0 : 0 < ρ := by linarith
  have hM0 : (0 : ℝ) ≤ M := M.cast_nonneg
  have hρ2 : 2 * (M : ℝ) + 2 ≤ ρ := le_trans (le_max_right _ _) hρ
  have hρM : 2 * (M : ℝ) ≤ ρ := by linarith
  have hρp : 0 < ρ + (M : ℝ) := by linarith
  have hρm : 0 < ρ + -(M : ℝ) := by linarith
  have hρz : 0 < ρ + 0 := by linarith
  set μ0 := gMom ρ 0 0
  have hμ0 : 0 ≤ μ0 := gMom_nonneg_zero
  set w : ℝ → ℝ := fun u => Real.exp (-(ρ * u)) * u ^ (ρ - 1)
  set T : ℝ → ℂ := fun u => ∑ k ∈ Finset.range N, g k * ((u : ℂ) - 1) ^ k
  set mainF : ℝ → ℂ := fun u => ∑ k ∈ Finset.range N, g k * ((w u * (u - 1) ^ k : ℝ) : ℂ)
  set remF : ℝ → ℂ := fun u => ((w u : ℝ) : ℂ) * (f u - T u)
  set F : ℝ → ℂ := fun u => cexp (-(ρ * u)) * (u : ℂ) ^ ((ρ : ℂ) - 1) * f u
  have hdec : ∀ u : ℝ, 0 < u → F u = mainF u + remF u := by
    intro u hu
    have hm : mainF u = ((w u : ℝ) : ℂ) * T u := by
      simp only [mainF, T, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    rw [hm]; simp only [F, remF, w]; rw [cexp_mul_cpow_eq_ofReal hu]; ring
  -- integrability
  have hgk : ∀ k : ℕ, IntegrableOn (fun u : ℝ => ((w u * (u - 1) ^ k : ℝ) : ℂ)) (Ioi 0) := by
    intro k
    refine (integrableOn_gMom hρ0 hρz k).ofReal.congr_fun (fun u _ => ?_) measurableSet_Ioi
    simp only [w]; congr 2; ring_nf
  have hmainI : IntegrableOn mainF (Ioi 0) := by
    simp only [mainF]
    exact integrable_finsetSum _ fun k _ => (hgk k).const_mul _
  set Gb : ℝ → ℝ := fun u => C₀ * (Real.exp (-(ρ * u)) * u ^ (ρ + (M : ℝ) - 1) * (u - 1) ^ N +
    Real.exp (-(ρ * u)) * u ^ (ρ + -(M : ℝ) - 1) * (u - 1) ^ N)
  have hGi : IntegrableOn Gb (Ioi 0) :=
    ((integrableOn_gMom hρ0 hρp N).add (integrableOn_gMom hρ0 hρm N)).const_mul C₀
  have hremB : ∀ u : ℝ, 0 < u → ‖remF u‖ ≤ Gb u := by
    intro u hu
    have hw0 : 0 ≤ w u := by simp only [w]; positivity
    simp only [remF]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0]
    refine (mul_le_mul_of_nonneg_left (hrem u hu) hw0).trans (le_of_eq ?_)
    simp only [w, Gb]
    rw [show ρ + (M : ℝ) - 1 = (ρ - 1) + M by ring,
      show ρ + -(M : ℝ) - 1 = (ρ - 1) + -(M : ℝ) by ring, Real.rpow_add hu, Real.rpow_add hu]
    ring
  have hFc : ContinuousOn F (Ioi 0) := by
    intro u hu
    have hu0 : (0 : ℝ) < u := hu
    have h1 : ContinuousWithinAt (fun u : ℝ => cexp (-(ρ * u))) (Ioi 0) u := by
      fun_prop
    have h2 : ContinuousWithinAt (fun u : ℝ => (u : ℂ) ^ ((ρ : ℂ) - 1)) (Ioi 0) u :=
      ((continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr hu0)).comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
    exact (h1.mul h2).mul (hf u hu)
  have hremm : AEStronglyMeasurable remF (volume.restrict (Ioi 0)) := by
    refine ((hFc.aestronglyMeasurable measurableSet_Ioi).sub
      hmainI.aestronglyMeasurable).congr ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
    simp only [Pi.sub_apply]
    rw [hdec u hu]; ring
  have hremI : IntegrableOn remF (Ioi 0) :=
    hGi.mono' hremm ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun u hu => hremB u hu))
  have hJ : ∫ u in Ioi (0 : ℝ), F u = (∫ u in Ioi (0 : ℝ), mainF u) + ∫ u in Ioi (0 : ℝ), remF u := by
    rw [← integral_add hmainI hremI]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu => hdec u hu
  have hmainInt : ∫ u in Ioi (0 : ℝ), mainF u =
      ∑ k ∈ Finset.range N, g k * (gMom ρ 0 k : ℂ) := by
    simp only [mainF]
    rw [integral_finsetSum _ fun k _ => (hgk k).const_mul _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MeasureTheory.integral_const_mul, integral_complex_ofReal]
    congr 2
    unfold gMom
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [w]; ring_nf
  -- the main term
  set x : ℝ := 1 / ρ
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [div_le_one hρ0]; exact hρ1
  have hxK : x ^ K = 1 / ρ ^ K := by simp only [x]; rw [div_pow, one_pow]
  have hreidx : ∑ s ∈ Finset.range K,
      (∑ k ∈ Finset.range (2 * s + 1), g k * (mPoly k).coeff s) / (ρ : ℂ) ^ s =
      ∑ k ∈ Finset.range N, g k * ((∑ s ∈ Finset.range K, (mPoly k).coeff s * x ^ s : ℝ) : ℂ) := by
    have h1 : ∀ s ∈ Finset.range K,
        (∑ k ∈ Finset.range (2 * s + 1), g k * (mPoly k).coeff s) / (ρ : ℂ) ^ s =
        ∑ k ∈ Finset.range N, g k * (((mPoly k).coeff s * x ^ s : ℝ) : ℂ) := by
      intro s hs
      have hsK := Finset.mem_range.mp hs
      rw [Finset.sum_div]
      refine Finset.sum_subset_zero_on_sdiff
        (Finset.range_subset_range.mpr (by omega)) (fun k hk => ?_) (fun k _ => ?_)
      · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hk
        rw [mPoly_coeff_eq_zero k s (by omega)]; simp
      · simp only [x]; push_cast; rw [one_div_pow]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]; push_cast; rfl
  have hmainDiff : ‖∑ k ∈ Finset.range N, g k * (gMom ρ 0 k : ℂ) -
      (μ0 : ℂ) * ∑ s ∈ Finset.range K,
        (∑ k ∈ Finset.range (2 * s + 1), g k * (mPoly k).coeff s) / (ρ : ℂ) ^ s‖ ≤
        N * B * D * μ0 / ρ ^ K := by
    rw [hreidx, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have e : ∀ k ∈ Finset.range N, g k * (gMom ρ 0 k : ℂ) -
        (μ0 : ℂ) * (g k * ((∑ s ∈ Finset.range K, (mPoly k).coeff s * x ^ s : ℝ) : ℂ)) =
        (μ0 : ℂ) * (g k * (((mPoly k).eval x -
          ∑ s ∈ Finset.range K, (mPoly k).coeff s * x ^ s : ℝ) : ℂ)) := by
      intro k _
      rw [(gMom_eq_mPoly hρ0 k).1]
      push_cast; ring
    rw [Finset.sum_congr rfl e]
    calc ‖∑ k ∈ Finset.range N, (μ0 : ℂ) * (g k * (((mPoly k).eval x -
          ∑ s ∈ Finset.range K, (mPoly k).coeff s * x ^ s : ℝ) : ℂ))‖
        ≤ ∑ k ∈ Finset.range N, μ0 * (B * (D * x ^ K)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hμ0,
            Complex.norm_real, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left (mul_le_mul (hg k (Finset.mem_range.mp hk)) ?_
            (abs_nonneg _) hB) hμ0
          refine (poly_eval_split _ K hx0 hx1).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
          exact Finset.single_le_sum
            (f := fun k => ∑ s ∈ Finset.range ((mPoly k).natDegree + 1 + K), |(mPoly k).coeff s|)
            (fun k _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hk
      _ = N * B * D * μ0 / ρ ^ K := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hxK]
          field_simp
  -- the remainder
  have hremInt : ‖∫ u in Ioi (0 : ℝ), remF u‖ ≤ C₀ * C₂ * (2 * 2 ^ M) * μ0 / ρ ^ K := by
    have hK : (N + 1) / 2 = K := by omega
    have hp := hmom ρ hρ1 M (by rw [abs_of_nonneg hM0]) hρp
    have hm := hmom ρ hρ1 (-(M : ℝ)) (by rw [abs_neg, abs_of_nonneg hM0]) hρm
    rw [hK] at hp hm
    have sp := gMom_shift_pos hρ1 M (by linarith)
    have sm := gMom_shift_neg hρ1 M hρM
    have hρK : 0 < ρ ^ K := by positivity
    calc ‖∫ u in Ioi (0 : ℝ), remF u‖ ≤ ∫ u in Ioi (0 : ℝ), Gb u :=
          norm_integral_le_of_norm_le hGi ((ae_restrict_iff' measurableSet_Ioi).mpr
            (Eventually.of_forall fun u hu => hremB u hu))
      _ = C₀ * (gMom ρ M N + gMom ρ (-(M : ℝ)) N) := by
          simp only [Gb]
          rw [MeasureTheory.integral_const_mul,
            integral_add (integrableOn_gMom hρ0 hρp N) (integrableOn_gMom hρ0 hρm N)]
          rfl
      _ ≤ C₀ * (C₂ / ρ ^ K * (2 ^ M * μ0) + C₂ / ρ ^ K * (2 ^ M * μ0)) := by
          gcongr
          · exact (le_abs_self _).trans (hp.trans (by gcongr))
          · exact (le_abs_self _).trans (hm.trans (by gcongr))
      _ = _ := by field_simp; ring
  show ‖(∫ u in Ioi (0 : ℝ), F u) - _‖ ≤ _
  rw [hJ, hmainInt]
  calc ‖(∑ k ∈ Finset.range N, g k * (gMom ρ 0 k : ℂ)) + (∫ u in Ioi (0 : ℝ), remF u) -
        (μ0 : ℂ) * ∑ s ∈ Finset.range K,
          (∑ k ∈ Finset.range (2 * s + 1), g k * (mPoly k).coeff s) / (ρ : ℂ) ^ s‖
      ≤ ‖∑ k ∈ Finset.range N, g k * (gMom ρ 0 k : ℂ) - (μ0 : ℂ) * ∑ s ∈ Finset.range K,
          (∑ k ∈ Finset.range (2 * s + 1), g k * (mPoly k).coeff s) / (ρ : ℂ) ^ s‖ +
        ‖∫ u in Ioi (0 : ℝ), remF u‖ := by
        rw [show ∀ a b c : ℂ, a + b - c = (a - c) + b from fun a b c => by ring]
        exact norm_add_le _ _
    _ ≤ N * B * D * μ0 / ρ ^ K + C₀ * C₂ * (2 * 2 ^ M) * μ0 / ρ ^ K :=
        add_le_add hmainDiff hremInt
    _ = _ := by ring

end Azurite.DLMF
