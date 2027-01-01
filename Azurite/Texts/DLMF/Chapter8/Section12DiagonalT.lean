/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12Diagonal

@[expose] public section

/-!
# DLMF §8.12: 8.12.16 in the full sector `|ph a| ≤ π − δ`

`e^{±πia}/(2i sin πa) Q(−a, ae^{±πi}) = ±½ − i (2πa)^{−1/2} (∑_{k<K} c_k(0) (−a)^{−k} + O(a^{−K}))`
as `a → ∞` in `|ph a| ≤ π − δ` (`dlmf_8_12_16_complex`), with `ae^{±πi}` on the Riemann surface
of the logarithm (`ln a ± πi`):

* `negDiag_eq`: the left side is `i Γ*(a) (1 + a G(ln a ± πi))/(2πa)^{1/2}`
  (`G(w) = Γ(z + 1, z) z^{−z−1} e^z` at `z = e^w`), by the recurrence 8.8.2 on the surface and the
  reflection formula;
* `hasPowExpansion_saddle_sector_pi`: `−a G(ln a ± πi) ∓ ½ i (2πa)^{1/2}/Γ*(a) ∼
  ∑ Γ(j+1) a_{2j+1} (−a)^{−j}`, from `saddleG_bound_ext` (`|ℑw| ≤ 2π − δ`).
-/

open Complex Filter Topology Set MeasureTheory PowerSeries
open scoped Real

namespace Azurite.DLMF

theorem cexp_sign_pi_I {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : cexp (σ * π * I) = -1 := by
  rcases hσ with rfl | rfl
  · rw [ofReal_one, one_mul, Complex.exp_pi_mul_I]
  · rw [show ((-1 : ℝ) : ℂ) * π * I = -(π * I) by push_cast; ring, Complex.exp_neg,
      Complex.exp_pi_mul_I]; norm_num

theorem cexp_neg_sign_half_pi_I {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    cexp (-(σ * π * I / 2)) = -(σ * I) := by
  rcases hσ with rfl | rfl
  · rw [show -(((1 : ℝ) : ℂ) * π * I / 2) = -(π / 2 * I) by push_cast; ring, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I]
    push_cast; rw [Complex.inv_I]; ring
  · rw [show -(((-1 : ℝ) : ℂ) * π * I / 2) = π / 2 * I by push_cast; ring,
      Complex.exp_pi_div_two_mul_I]
    push_cast; ring

/-- `1/Γ(−a) = −sin(πa) a Γ(a)/π` off the negative axis. -/
theorem inv_Gamma_neg_complex {a : ℂ} (ha : a ∈ slitPlane) :
    (Gamma (-a))⁻¹ = -(Complex.sin (π * a) * (a * Gamma a)) / π := by
  have ha0 := slitPlane_ne_zero ha
  have hrefl := inv_Gamma_mul_inv_Gamma_one_sub (-a)
  rw [show (1 : ℂ) - -a = a + 1 by ring, show (π : ℂ) * -a = -(π * a) by ring,
    Complex.sin_neg, Complex.Gamma_add_one a ha0] at hrefl
  have hG : Gamma a ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm => ?_
    rw [hm] at ha
    rcases ha with h | h
    · simp at h; linarith [Nat.cast_nonneg (α := ℝ) m]
    · simp at h
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp at hrefl ⊢
  linear_combination hrefl

/-- **The left side of 8.12.16**:
`e^{σπia}/(2i sin πa) Q(−a, ae^{σπi}) = i Γ*(a) (1 + a G(ln a + σπi))/(2πa)^{1/2}`, `σ = ±1`. -/
theorem negDiag_eq {a : ℂ} (ha : a ∈ slitPlane) (hs : Complex.sin (π * a) ≠ 0) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    cexp (σ * π * I * a) / (2 * I * Complex.sin (π * a)) *
        (incGammaUpperW (-a) (Complex.log a + σ * π * I) / Gamma (-a)) =
      I * scaledGamma a * (1 + a * saddleG (Complex.log a + σ * π * I)) /
        (2 * (Real.sqrt π : ℂ) * halfSqrt a) := by
  have ha0 := slitPlane_ne_zero ha
  set L := Complex.log a with hL
  set w := L + σ * π * I with hw
  have hexpw : cexp w = -a := by
    rw [hw, Complex.exp_add, hL, Complex.exp_log ha0, cexp_sign_pi_I hσ]; ring
  have hrec := incGammaUpperW_add_one (-a) w
  rw [hexpw, neg_neg] at hrec
  have hG : saddleG w = incGammaUpperW (-a + 1) w * cexp (-((-a + 1) * w)) * cexp (-a) := by
    rw [saddleG, hexpw]
  have h2π : (0 : ℝ) < Real.sqrt (2 * π) := by positivity
  have hpow0 : a ^ (a - 1 / 2) ≠ 0 := by
    rw [cpow_def_of_ne_zero ha0]; exact Complex.exp_ne_zero _
  have hden : (Real.sqrt (2 * π) : ℂ) * cexp (-a) * a ^ (a - 1 / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast h2π.ne') (Complex.exp_ne_zero _)) hpow0
  have hGam : Gamma a = scaledGamma a * ((Real.sqrt (2 * π) : ℂ) * cexp (-a) * a ^ (a - 1 / 2)) := by
    rw [scaledGamma, div_mul_cancel₀ _ hden]
  -- the exponentials in terms of `P = a^{a−1/2}`, `X = e^{L/2}`, `c = e^{σπia}`
  have hF2 : cexp (-a * w) * (a ^ (a - 1 / 2) * cexp (L / 2) * cexp (σ * π * I * a)) = 1 := by
    rw [cpow_def_of_ne_zero ha0, ← hL, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      hw]
    rw [show -a * (L + σ * π * I) + (L * (a - 1 / 2) + L / 2 + σ * π * I * a) = 0 by ring,
      Complex.exp_zero]
  have hF1 : cexp (-((-a + 1) * w)) * a =
      -(a ^ (a - 1 / 2) * cexp (L / 2) * cexp (σ * π * I * a)) := by
    have h1 : cexp (-((-a + 1) * w)) = cexp (L * (a - 1 / 2)) * cexp (L / 2) *
        cexp (σ * π * I * a) * cexp (-w) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, hw]; congr 1; ring
    rw [h1, Complex.exp_neg, hexpw, cpow_def_of_ne_zero ha0, ← hL]
    field_simp
  have hXX : cexp (L / 2) * cexp (L / 2) = a := by
    rw [← Complex.exp_add, add_halves, hL, Complex.exp_log ha0]
  have hEE : cexp (-a) * cexp a = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hX0 : cexp (L / 2) ≠ 0 := Complex.exp_ne_zero _
  have hc0 : cexp (σ * π * I * a) ≠ 0 := Complex.exp_ne_zero _
  have hE0 : cexp (-a) ≠ 0 := Complex.exp_ne_zero _
  -- `1 + a G = a U P X c e^{−a}`
  have key : 1 + a * saddleG w = a * incGammaUpperW (-a) w *
      (a ^ (a - 1 / 2) * cexp (L / 2) * cexp (σ * π * I * a)) * cexp (-a) := by
    rw [hG, hrec]
    linear_combination (-(incGammaUpperW (-a) w * a * cexp (-a)) +
      cexp (-a * w) * cexp a * cexp (-a)) * hF1 - (cexp (-a) * cexp a) * hF2 - hEE
  have hpi : (0 : ℝ) < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hπC : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have h2C : (Real.sqrt 2 : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 2 := by positivity
    exact_mod_cast this.ne'
  have hs2π : (Real.sqrt (2 * π) : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt π : ℂ) := by
    rw [Real.sqrt_mul (by norm_num)]; push_cast; ring
  have hs22 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hππ : (Real.sqrt π : ℂ) * (Real.sqrt π : ℂ) = π := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hπ0 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [key, div_eq_mul_inv (incGammaUpperW (-a) w), inv_Gamma_neg_complex ha, hGam,
    halfSqrt_eq_exp ha0, ← hL, hs2π]
  generalize a ^ (a - 1 / 2) = P at hpow0 ⊢
  generalize cexp (L / 2) = X at hX0 hXX ⊢
  generalize cexp (σ * π * I * a) = c at hc0 ⊢
  generalize cexp (-a) = E at hE0 ⊢
  generalize incGammaUpperW (-a) w = U
  generalize Complex.sin (π * a) = S at hs ⊢
  generalize (Real.sqrt 2 : ℂ) = s2 at h2C hs22 ⊢
  generalize (Real.sqrt π : ℂ) = sp at hπC hππ ⊢
  rw [← hππ, ← hs22]
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  field_simp
  linear_combination (-(U * scaledGamma a)) * Complex.I_sq

/-! ### The expansions on the sector -/

theorem rescale_neg_one_oddSer :
    PowerSeries.mk (fun j => (-1 : ℂ) ^ j * (saddleA (2 * j + 1) : ℂ)) =
      PowerSeries.rescale (-1) oddSer := by
  ext j; simp [oddSer, PowerSeries.coeff_rescale]

/-- `−a G(ln a + σπi) − σ i π^{1/2} (a/2)^{1/2}/Γ*(a) ∼ ∑ Γ(j+1) a_{2j+1} (−a)^{−j}` in
`|ph a| ≤ π − δ` (`σ = ±1`). -/
theorem hasPowExpansion_saddle_sector_pi {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    HasPowExpansion (Bornology.cobounded ℂ ⊓ 𝓟 (closedSectorDLMF 0 (π - δ))) (fun x => x⁻¹)
      (fun a => -(a * saddleG (Complex.log a + σ * π * I)) -
        σ * I * ((Real.sqrt π : ℂ) * halfSqrt a) * (scaledGamma a)⁻¹)
      (PowerSeries.rescale (-1) oddSer) := by
  rw [← rescale_neg_one_oddSer]
  refine hasPowExpansion_atInf_of_bound fun n => ?_
  obtain ⟨C1, R1, h1⟩ := saddleG_bound_ext hδ hδπ (2 * (n + 1))
  obtain ⟨C2, R2, h2⟩ := inv_scaledGamma_expansion hδ hδπ (n + 1)
  refine ⟨|C1| + Real.sqrt π * |C2| + ‖(saddleA (2 * n + 1) : ℂ)‖,
    max (max (Real.exp R1) R2) 1, fun a haX ha => ?_⟩
  obtain ⟨ha0, harg⟩ := mem_closedSectorDLMF_zero.mp haX
  have hn1 : 1 ≤ ‖a‖ := le_trans (le_max_right _ _) ha
  have hn0 : 0 < ‖a‖ := by linarith
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  set L := Complex.log a with hL
  set w := L + σ * π * I with hw
  have hre : w.re = Real.log ‖a‖ := by
    rw [hw, add_re, hL, log_re]; simp
  have himw : w.im = arg a + σ * π := by
    rw [hw, add_im, hL, log_im]; simp
  have hR1 : R1 ≤ w.re := by
    rw [hre, ← Real.log_exp R1]
    exact Real.log_le_log (Real.exp_pos R1)
      (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha)
  have him : |w.im| ≤ 2 * π - δ := by
    rw [himw]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, hσabs, one_mul, abs_of_pos Real.pi_pos]
    linarith
  have herr := h1 w him hR1
  have hG := h2 a harg (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha)
  have hexpw : cexp w = -a := by
    rw [hw, Complex.exp_add, hL, Complex.exp_log ha0, cexp_sign_pi_I hσ]; ring
  have hy : cexp (-w) = -a⁻¹ := by rw [Complex.exp_neg, hexpw, neg_inv]
  have h2C : (Real.sqrt 2 : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 2 := by positivity
    exact_mod_cast this.ne'
  have hhalf : a * cexp (-(w / 2)) = -(σ * I) * ((Real.sqrt 2 : ℂ) * halfSqrt a) := by
    have h1 : cexp (-(w / 2)) = cexp (-(L / 2)) * cexp (-(σ * π * I / 2)) := by
      rw [← Complex.exp_add, hw]; congr 1; ring
    have h3 : a * cexp (-(L / 2)) = cexp (L / 2) := by
      nth_rewrite 1 [← Complex.exp_log ha0]
      rw [← hL, ← Complex.exp_add]; congr 1; ring
    rw [h1, cexp_neg_sign_half_pi_I hσ, ← mul_assoc, h3, halfSqrt_eq_exp ha0, ← hL,
      mul_div_cancel₀ _ h2C]
    ring
  have hs2 : (Real.sqrt 2 : ℂ) * ((Real.sqrt (2 * π) / 2 : ℝ) : ℂ) = (Real.sqrt π : ℂ) := by
    rw [← ofReal_mul, Real.sqrt_mul (by norm_num)]
    congr 1
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    linear_combination Real.sqrt π / 2 * this
  have e1 : ∑ j ∈ Finset.range (n + 1), (BZ.stirlingCoeff j : ℂ) * (-a⁻¹) ^ j =
      ∑ j ∈ Finset.range (n + 1), invStirlingC j * a⁻¹ ^ j :=
    Finset.sum_congr rfl fun j _ => by rw [invStirlingC_eq_alt, neg_pow]; ring
  have e2 : ∀ m : ℕ, ∑ j ∈ Finset.range m, (saddleA (2 * j + 1) : ℂ) * (-a⁻¹) ^ j =
      ∑ j ∈ Finset.range m, (-1 : ℂ) ^ j * (saddleA (2 * j + 1) : ℂ) * a⁻¹ ^ j := fun m =>
    Finset.sum_congr rfl fun j _ => by rw [neg_pow]; ring
  -- `a · saddleSum`
  have hsum : a * saddleSum (2 * (n + 1)) w =
      -(σ * I * ((Real.sqrt π : ℂ) * halfSqrt a) *
        ∑ j ∈ Finset.range (n + 1), invStirlingC j * a⁻¹ ^ j) -
      ∑ j ∈ Finset.range (n + 1), (-1 : ℂ) ^ j * (saddleA (2 * j + 1) : ℂ) * a⁻¹ ^ j := by
    rw [saddleSum_two_mul, hy, e1, e2, mul_add, ← mul_assoc, ← mul_assoc, hhalf, ← hs2,
      ← mul_assoc a, mul_neg, mul_inv_cancel₀ ha0]
    ring
  have hs1 := Finset.sum_range_succ
    (fun j => (-1 : ℂ) ^ j * (saddleA (2 * j + 1) : ℂ) * a⁻¹ ^ j) n
  have hsplit : -(a * saddleG w) - σ * I * ((Real.sqrt π : ℂ) * halfSqrt a) * (scaledGamma a)⁻¹ -
      ∑ j ∈ Finset.range n, (-1 : ℂ) ^ j * (saddleA (2 * j + 1) : ℂ) * a⁻¹ ^ j =
      -(a * (saddleG w - saddleSum (2 * (n + 1)) w)) -
        σ * I * ((Real.sqrt π : ℂ) * halfSqrt a) * ((scaledGamma a)⁻¹ -
          ∑ j ∈ Finset.range (n + 1), invStirlingC j * a⁻¹ ^ j) +
        (-1 : ℂ) ^ n * (saddleA (2 * n + 1) : ℂ) * a⁻¹ ^ n := by
    rw [mul_sub, hsum, hs1]; ring
  rw [hsplit]
  have hpow : 0 ≤ ‖a‖⁻¹ ^ n := by positivity
  have b1 : ‖-(a * (saddleG w - saddleSum (2 * (n + 1)) w))‖ ≤ |C1| * ‖a‖⁻¹ ^ n := by
    have hexp : Real.exp (-(((2 * (n + 1) + 1 : ℕ) : ℝ) / 2 * w.re)) ≤ ‖a‖⁻¹ ^ (n + 1) := by
      rw [hre, ← Real.exp_log (inv_pos.mpr hn0), Real.log_inv, ← Real.exp_natCast_mul]
      apply Real.exp_le_exp.mpr
      have := Real.log_nonneg hn1
      push_cast
      nlinarith
    rw [norm_neg, norm_mul]
    calc ‖a‖ * ‖saddleG w - saddleSum (2 * (n + 1)) w‖ ≤ ‖a‖ * (|C1| * ‖a‖⁻¹ ^ (n + 1)) := by
          apply mul_le_mul_of_nonneg_left _ hn0.le
          exact herr.trans ((mul_le_mul_of_nonneg_right (le_abs_self C1) (Real.exp_pos _).le).trans
            (mul_le_mul_of_nonneg_left hexp (abs_nonneg C1)))
      _ = |C1| * ‖a‖⁻¹ ^ n := by rw [pow_succ]; field_simp
  have b2 : ‖σ * I * ((Real.sqrt π : ℂ) * halfSqrt a) * ((scaledGamma a)⁻¹ -
      ∑ j ∈ Finset.range (n + 1), invStirlingC j * a⁻¹ ^ j)‖ ≤
      Real.sqrt π * |C2| * ‖a‖⁻¹ ^ n := by
    have hG' := hG.trans (mul_le_mul_of_nonneg_right (le_abs_self C2)
      (by positivity : (0 : ℝ) ≤ ‖a‖⁻¹ ^ (n + 1)))
    have hhs : ‖halfSqrt a‖ ≤ ‖a‖ := by
      rw [norm_halfSqrt, Real.sqrt_le_iff]
      exact ⟨hn0.le, by nlinarith⟩
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, hσabs,
      abs_of_nonneg (Real.sqrt_nonneg _), one_mul, one_mul]
    calc Real.sqrt π * ‖halfSqrt a‖ * ‖(scaledGamma a)⁻¹ -
          ∑ j ∈ Finset.range (n + 1), invStirlingC j * a⁻¹ ^ j‖
        ≤ Real.sqrt π * ‖a‖ * (|C2| * ‖a‖⁻¹ ^ (n + 1)) := by gcongr
      _ = Real.sqrt π * |C2| * ‖a‖⁻¹ ^ n := by rw [pow_succ]; field_simp
  have b3 : ‖(-1 : ℂ) ^ n * (saddleA (2 * n + 1) : ℂ) * a⁻¹ ^ n‖ =
      ‖(saddleA (2 * n + 1) : ℂ)‖ * ‖a‖⁻¹ ^ n := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, norm_neg, norm_one, one_pow, one_mul]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
  rw [b3]
  linarith

/-- `−Γ*(a)(1 + a G(ln a + σπi)) − σ i π^{1/2}(a/2)^{1/2} ∼ ∑ c_k(0) (−a)^{−k}`. -/
theorem hasPowExpansion_negDiag_sector {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    HasPowExpansion (Bornology.cobounded ℂ ⊓ 𝓟 (closedSectorDLMF 0 (π - δ))) (fun x => x⁻¹)
      (fun a => -(scaledGamma a * (1 + a * saddleG (Complex.log a + σ * π * I))) -
        σ * I * ((Real.sqrt π : ℂ) * halfSqrt a))
      (PowerSeries.rescale (-1) cZeroSer) := by
  have hy := tendsto_inv_atInf (closedSectorDLMF 0 (π - δ))
  have hΓ : HasPowExpansion (Bornology.cobounded ℂ ⊓ 𝓟 (closedSectorDLMF 0 (π - δ)))
      (fun x => x⁻¹) scaledGamma stirlingSer := isAsympExpansionDLMF_iff.mp (dlmf_5_11_3 hδ hδπ)
  have h1 := hΓ.mul hy ((hasPowExpansion_saddle_sector_pi hδ hδπ hσ).sub
    (hasPowExpansion_one_atInf _))
  have hser : stirlingSer * (PowerSeries.rescale (-1) oddSer - 1) =
      PowerSeries.rescale (-1) cZeroSer := by
    rw [oddSer_eq, map_add, map_one, add_sub_cancel_left, map_mul, ← mul_assoc,
      mul_comm stirlingSer, rescale_stirlingSer_mul, one_mul]
  rw [hser] at h1
  refine h1.congr' ?_
  have hmem : ∀ᶠ a in Bornology.cobounded ℂ ⊓ 𝓟 (closedSectorDLMF 0 (π - δ)),
      a ∈ closedSectorDLMF 0 (π - δ) := mem_inf_of_right (mem_principal_self _)
  filter_upwards [hmem] with a haX
  have hsg := scaledGamma_ne_zero_of_mem_slitPlane (mem_slitPlane_of_sector hδ haX)
  simp only [Pi.mul_apply, Pi.sub_apply]
  field_simp
  ring

/-- **DLMF 8.12.16** in the full sector: as `a → ∞` in `|ph a| ≤ π − δ` (`sin πa ≠ 0`),
`e^{±πia}/(2i sin πa) Q(−a, ae^{±πi}) = ±½ − i (2πa)^{−1/2} (∑_{k<K} c_k(0) (−a)^{−k} +
O(a^{−K}))`; `σ = ±1` is the sign, and `ae^{σπi}` is the point `ln a + σπi` of the Riemann surface
of the logarithm. -/
theorem dlmf_8_12_16_complex {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) (K : ℕ) :
    ∃ C R : ℝ, ∀ a : ℂ, |arg a| ≤ π - δ → R ≤ ‖a‖ → Complex.sin (π * a) ≠ 0 →
      ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      ‖cexp (σ * π * I * a) / (2 * I * Complex.sin (π * a)) *
          (incGammaUpperW (-a) (Complex.log a + σ * π * I) / Gamma (-a)) -
        (σ / 2 - I / (2 * π * a) ^ (1 / 2 : ℂ) *
          ∑ k ∈ Finset.range K, etaC k 1 * (-a)⁻¹ ^ k)‖ ≤
        C * ‖1 / (2 * π * a) ^ (1 / 2 : ℂ)‖ * ‖a‖⁻¹ ^ K := by
  obtain ⟨C1, R1, h1⟩ :=
    (hasPowExpansion_negDiag_sector hδ hδπ (σ := 1) (Or.inl rfl)).exists_bound_atInf K
  obtain ⟨C2, R2, h2⟩ :=
    (hasPowExpansion_negDiag_sector hδ hδπ (σ := -1) (Or.inr rfl)).exists_bound_atInf K
  refine ⟨max C1 C2, max (max R1 R2) 1, fun a harg ha hsin σ hσ => ?_⟩
  have hn0 : 0 < ‖a‖ := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) ha)
  have ha0 : a ≠ 0 := norm_pos_iff.mp hn0
  have haX : a ∈ closedSectorDLMF 0 (π - δ) := mem_closedSectorDLMF_zero.mpr ⟨ha0, harg⟩
  have hslit := mem_slitPlane_of_sector hδ haX
  have hb : ‖-(scaledGamma a * (1 + a * saddleG (Complex.log a + σ * π * I))) -
      σ * I * ((Real.sqrt π : ℂ) * halfSqrt a) -
      ∑ j ∈ Finset.range K, PowerSeries.coeff j (PowerSeries.rescale (-1) cZeroSer) * a⁻¹ ^ j‖ ≤
      max C1 C2 * ‖a‖⁻¹ ^ K := by
    have hpow : (0 : ℝ) ≤ ‖a‖⁻¹ ^ K := by positivity
    rcases hσ with rfl | rfl
    · exact (h1 a haX (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow)
    · exact (h2 a haX (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow)
  have hcoef : ∀ j, PowerSeries.coeff j (PowerSeries.rescale (-1) cZeroSer) * a⁻¹ ^ j =
      etaC j 1 * (-a)⁻¹ ^ j := fun j => by
    rw [PowerSeries.coeff_rescale, cZeroSer, PowerSeries.coeff_mk, ← neg_inv, neg_pow]; ring
  simp only [hcoef] at hb
  have hr0 := halfSqrt_ne_zero ha0
  have hpi : (0 : ℝ) < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hπC : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hq0 : 2 * (Real.sqrt π : ℂ) * halfSqrt a ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hπC) hr0
  rw [negDiag_eq hslit hsin hσ, two_pi_mul_cpow_half ha0]
  set q := 2 * (Real.sqrt π : ℂ) * halfSqrt a with hq
  set G := saddleG (Complex.log a + σ * π * I) with hG
  set S := ∑ k ∈ Finset.range K, etaC k 1 * (-a)⁻¹ ^ k with hS
  have hfac : I * scaledGamma a * (1 + a * G) / q - (σ / 2 - I / q * S) =
      -(I * (1 / q)) * (-(scaledGamma a * (1 + a * G)) -
        σ * I * ((Real.sqrt π : ℂ) * halfSqrt a) - S) := by
    rw [hq]
    field_simp
    linear_combination (-(σ * (Real.sqrt π : ℂ) * halfSqrt a) : ℂ) * Complex.I_sq
  rw [hfac, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul]
  calc ‖1 / q‖ * ‖-(scaledGamma a * (1 + a * G)) -
        σ * I * ((Real.sqrt π : ℂ) * halfSqrt a) - S‖
      ≤ ‖1 / q‖ * (max C1 C2 * ‖a‖⁻¹ ^ K) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = max C1 C2 * ‖1 / q‖ * ‖a‖⁻¹ ^ K := by ring

end Azurite.DLMF
