/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19OscDebye
public import Azurite.Texts.DLMF.Chapter10.Section19OscU

@[expose] public section

/-!
# DLMF 10.19.6–10.19.7: Debye's expansions in the oscillatory region

For fixed `0 < β < ½π`, with `ξ = ν(tan β − β) − ¼π`, `J_ν(ν sec β)` and `Y_ν(ν sec β)` are the real
and imaginary parts of `H⁽¹⁾_ν(ν sec β)`, whose expansion `osc_hankel_expansion` gives. The real and
imaginary parts of `e^{iξ} ∑ C_k/(iν)ᵏ` split into DLMF's even and odd sums (`osc_parity_re`,
`osc_parity_im`), with `U_k(i cot β) = iᵏ C_k(cot β)` (`debyeUo_eq_debyeUC`).
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-! ### Real and imaginary parts -/

theorem I_pow_mul_self_even {k : ℕ} (hk : Even k) : I ^ k * I ^ k = 1 := by
  rw [← mul_pow, I_mul_I, hk.neg_one_pow]

theorem I_pow_mul_self_odd {k : ℕ} (hk : Odd k) : I ^ k * I ^ k = -1 := by
  rw [← mul_pow, I_mul_I, hk.neg_one_pow]

/-- One term: `(a/(iν)ᵏ) e + (a/(−iν)ᵏ) ē`. -/
theorem osc_term (a : ℝ) (k : ℕ) {ν : ℝ} (hν : ν ≠ 0) (e f : ℂ) :
    (a : ℂ) / (I * ν) ^ k * e + (a : ℂ) / (-I * ν) ^ k * f =
      if Even k then (e + f) * (I ^ k * a / ν ^ k) else (e - f) * (-(I ^ k) * a / ν ^ k) := by
  have hν' : (ν : ℂ) ≠ 0 := by exact_mod_cast hν
  have hI : I ^ k ≠ 0 := pow_ne_zero _ I_ne_zero
  rcases Nat.even_or_odd k with he | ho
  · rw [ite_eq_left he, neg_mul, he.neg_pow, mul_pow]
    have h2 := I_pow_mul_self_even he
    field_simp
    linear_combination -((a : ℂ) * (e + f)) * h2
  · rw [ite_eq_right (Nat.not_even_iff_odd.2 ho), neg_mul, ho.neg_pow, mul_pow]
    have h2 := I_pow_mul_self_odd ho
    field_simp
    linear_combination (a : ℂ) * (e - f) * h2

theorem conj_osc_sum (a : ℕ → ℝ) (n : ℕ) (ν θ : ℝ) :
    (starRingEnd ℂ) ((∑ k ∈ Finset.range n, (a k : ℂ) / (I * ν) ^ k) * cexp (θ * I)) =
      (∑ k ∈ Finset.range n, (a k : ℂ) / (-I * ν) ^ k) * cexp (-θ * I) := by
  rw [map_mul, ← Complex.exp_conj, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp [map_div₀, map_pow, conj_ofReal]
  · congr 1; simp [conj_ofReal]

/-- **The real part**: `ℜ(e^{iθ} ∑ a_k/(iν)ᵏ) = cos θ ∑_even iᵏa_k/νᵏ − i sin θ ∑_odd iᵏa_k/νᵏ`. -/
theorem osc_parity_re (a : ℕ → ℝ) (n : ℕ) {ν : ℝ} (hν : ν ≠ 0) (θ : ℝ) :
    ((((∑ k ∈ Finset.range n, (a k : ℂ) / (I * ν) ^ k) * cexp (θ * I)).re : ℝ) : ℂ) =
      Real.cos θ * ∑ k ∈ (Finset.range n).filter Even, I ^ k * a k / ν ^ k -
        I * Real.sin θ * ∑ k ∈ (Finset.range n).filter Odd, I ^ k * a k / ν ^ k := by
  rw [Complex.re_eq_add_conj, conj_osc_sum, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc : (Real.cos θ : ℂ) = (cexp (θ * I) + cexp (-θ * I)) / 2 := by
    rw [ofReal_cos, ← two_cos]; ring
  have hs : (Real.sin θ : ℂ) = (cexp (-θ * I) - cexp (θ * I)) * I / 2 := by
    rw [ofReal_sin, ← two_sin]; ring
  rw [osc_term (a k) k hν, hc, hs]
  rcases Nat.even_or_odd k with he | ho
  · rw [ite_eq_left he, ite_eq_left he, ite_eq_right (Nat.not_odd_iff_even.2 he)]; ring
  · rw [ite_eq_right (Nat.not_even_iff_odd.2 ho), ite_eq_right (Nat.not_even_iff_odd.2 ho), ite_eq_left ho]
    linear_combination (-(cexp (θ * I) - cexp (-θ * I)) * (I ^ k * a k / ν ^ k) / 2) * I_sq

/-- **The imaginary part**: `ℑ(e^{iθ} ∑ a_k/(iν)ᵏ) = sin θ ∑_even iᵏa_k/νᵏ + i cos θ ∑_odd iᵏa_k/νᵏ`. -/
theorem osc_parity_im (a : ℕ → ℝ) (n : ℕ) {ν : ℝ} (hν : ν ≠ 0) (θ : ℝ) :
    ((((∑ k ∈ Finset.range n, (a k : ℂ) / (I * ν) ^ k) * cexp (θ * I)).im : ℝ) : ℂ) =
      Real.sin θ * ∑ k ∈ (Finset.range n).filter Even, I ^ k * a k / ν ^ k +
        I * Real.cos θ * ∑ k ∈ (Finset.range n).filter Odd, I ^ k * a k / ν ^ k := by
  rw [Complex.im_eq_sub_conj, conj_osc_sum, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc : (Real.cos θ : ℂ) = (cexp (θ * I) + cexp (-θ * I)) / 2 := by
    rw [ofReal_cos, ← two_cos]; ring
  have hs : (Real.sin θ : ℂ) = (cexp (-θ * I) - cexp (θ * I)) * I / 2 := by
    rw [ofReal_sin, ← two_sin]; ring
  have ht := osc_term (a k) k hν (cexp (θ * I)) (-cexp (-θ * I))
  rw [show (a k : ℂ) / (I * ν) ^ k * cexp (θ * I) - (a k : ℂ) / (-I * ν) ^ k * cexp (-θ * I) =
    (a k : ℂ) / (I * ν) ^ k * cexp (θ * I) + (a k : ℂ) / (-I * ν) ^ k * -cexp (-θ * I) by ring,
    ht, hc, hs]
  rcases Nat.even_or_odd k with he | ho
  · rw [ite_eq_left he, ite_eq_left he, ite_eq_right (Nat.not_odd_iff_even.2 he)]
    rw [div_eq_iff (mul_ne_zero two_ne_zero I_ne_zero)]
    linear_combination ((cexp (θ * I) - cexp (-θ * I)) * (I ^ k * a k / ν ^ k)) * I_sq
  · rw [ite_eq_right (Nat.not_even_iff_odd.2 ho), ite_eq_right (Nat.not_even_iff_odd.2 ho), ite_eq_left ho]
    rw [div_eq_iff (mul_ne_zero two_ne_zero I_ne_zero)]
    linear_combination (-(cexp (θ * I) + cexp (-θ * I)) * (I ^ k * a k / ν ^ k)) * I_sq

/-! ### The `β` coordinates -/

section beta

variable {β : ℝ} (hβ : 0 < β) (hβ' : β < π / 2)
include hβ hβ'

theorem sin_pos_beta : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith)

theorem cos_pos_beta : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith, hβ'⟩

theorem cot_pos_beta : 0 < Real.cot β := by
  rw [Real.cot_eq_cos_div_sin]; exact div_pos (cos_pos_beta hβ hβ') (sin_pos_beta hβ hβ')

theorem oscRho_cot : oscRho (Real.cot β) = (Real.sin β)⁻¹ := by
  have hs := sin_pos_beta hβ hβ'
  rw [oscRho, show 1 + Real.cot β ^ 2 = ((Real.sin β)⁻¹) ^ 2 by
    rw [Real.cot_eq_cos_div_sin]; field_simp; linarith [Real.sin_sq_add_cos_sq β],
    Real.sqrt_sq (by positivity)]

theorem oscX_cot (ν : ℝ) : oscX ν (Real.cot β) = ν / Real.cos β := by
  have hs := sin_pos_beta hβ hβ'
  have hc := cos_pos_beta hβ hβ'
  rw [oscX, oscRho_cot hβ hβ', Real.cot_eq_cos_div_sin]
  field_simp

theorem oscXi_cot : oscXi (Real.cot β) = Real.tan β - β := by
  have hs := sin_pos_beta hβ hβ'
  have hc := cos_pos_beta hβ hβ'
  have ha : Real.arctan (Real.cot β) = π / 2 - β := by
    rw [show Real.cot β = Real.tan (π / 2 - β) by
      rw [Real.tan_pi_div_two_sub, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, inv_div]]
    exact Real.arctan_tan (by linarith) (by linarith)
  rw [oscXi, ha, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos]
  field_simp
  ring

/-- `Y = H⁽¹⁾_ν(ν sec β) (½πν tan β)^{1/2} e^{−iξ}`, `ξ = ν(tan β − β) − ¼π`. -/
theorem oscY_cot {ν : ℝ} (hν : 0 < ν) :
    oscY ν (Real.cot β) = hankelH1 ν ((ν / Real.cos β : ℝ) : ℂ) *
      ((√(π * ν * Real.tan β / 2) : ℝ) : ℂ) *
        cexp (-((ν * (Real.tan β - β) - π / 4 : ℝ) : ℂ) * I) := by
  have hs := sin_pos_beta hβ hβ'
  have hc := cos_pos_beta hβ hβ'
  have ht := cot_pos_beta hβ hβ'
  have htan : 0 < Real.tan β := by rw [Real.tan_eq_sin_div_cos]; positivity
  have hreal : (√(Real.cot β))⁻¹ = √(π * ν * Real.tan β / 2) * √(2 / (π * ν)) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_inv]
    congr 1
    rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos]
    field_simp
  have hq : (√(2 / (π * ν)) : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hexp : oscE ν (Real.cot β) = cexp (-((ν * (Real.tan β - β) - π / 4 : ℝ) : ℂ) * I) *
      cexp (-((π / 4 : ℝ) : ℂ) * I) := by
    rw [oscE, oscXi_cot hβ hβ', ← Complex.exp_add]
    congr 1; push_cast; ring
  have hq' : ((√(2 / (π * ν)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq
  simp only [oscY, oscW, oscC, oscX_cot hβ hβ', hreal, hexp]
  push_cast
  field_simp

end beta

/-! ### 10.19.6 -/

theorem hankelH1_re_of_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    (hankelH1 ν x).re = (besselJ ν x).re := by
  simp [hankelH1, besselY_ofReal_im ν hx]

theorem hankelH1_im_of_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    (hankelH1 ν x).im = (besselY ν x).re := by
  simp [hankelH1, besselJ_ofReal_im ν hx]

/-- `U_k(it) = iᵏ C_k(t)`. -/
theorem debyeUC_I_mul (k : ℕ) (t : ℝ) : debyeUC k (I * t) = I ^ k * (debyeUo k t : ℂ) := by
  rw [debyeUo_eq_debyeUC, ← mul_assoc, ← mul_pow, mul_neg, I_mul_I, neg_neg, one_pow, one_mul]

/-- The common core of 10.19.6: `H⁽¹⁾_ν(ν sec β) (½πν tan β)^{1/2} = e^{iξ}(T + R)` with
`|R| ≤ K/νⁿ`. -/
theorem osc_core {β : ℝ} (hβ : 0 < β) (hβ' : β < π / 2) {n : ℕ} (hn : 1 ≤ n) :
    ∃ K : ℝ, ∀ᶠ ν : ℝ in atTop, 0 < ν ∧
      ‖hankelH1 ν ((ν / Real.cos β : ℝ) : ℂ) * ((√(π * ν * Real.tan β / 2) : ℝ) : ℂ) -
          oscT n ν (Real.cot β) * cexp ((ν * (Real.tan β - β) - π / 4 : ℝ) * I)‖ ≤ K / ν ^ n := by
  obtain ⟨K, hK⟩ := osc_hankel_expansion (cot_pos_beta hβ hβ') hn
  refine ⟨K, ?_⟩
  filter_upwards [hK, eventually_gt_atTop 0] with ν h1 hν
  refine ⟨hν, ?_⟩
  have hY := oscY_cot hβ hβ' hν
  set e := cexp ((ν * (Real.tan β - β) - π / 4 : ℝ) * I)
  have he : cexp (-((ν * (Real.tan β - β) - π / 4 : ℝ) : ℂ) * I) * e = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
  have hHA : hankelH1 ν ((ν / Real.cos β : ℝ) : ℂ) * ((√(π * ν * Real.tan β / 2) : ℝ) : ℂ) =
      oscY ν (Real.cot β) * e := by
    rw [hY, mul_assoc _ (cexp _), he, mul_one]
  rw [hHA, ← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact h1.1

/-- **DLMF 10.19.6** (first line): for fixed `0 < β < ½π`, as `ν → ∞` through positive reals,
`J_ν(ν sec β) = (2/(πν tan β))^{1/2} (cos ξ ∑ U_{2k}(i cot β)/ν^{2k} − i sin ξ ∑ U_{2k+1}(i cot β)/ν^{2k+1}
+ O(ν^{−n}))`, `ξ = ν(tan β − β) − ¼π`, the sums over indices `< n`. -/
theorem dlmf_10_19_6_J {β : ℝ} (hβ : 0 < β) (hβ' : β < π / 2) {n : ℕ} (hn : 1 ≤ n) :
    ∃ K : ℝ, ∀ᶠ ν : ℝ in atTop,
      ‖(((besselJ ν ((ν / Real.cos β : ℝ) : ℂ)).re * √(π * ν * Real.tan β / 2) : ℝ) : ℂ) -
        (Real.cos (ν * (Real.tan β - β) - π / 4) *
            ∑ k ∈ (Finset.range n).filter Even, debyeUC k (I * Real.cot β) / ν ^ k -
          I * Real.sin (ν * (Real.tan β - β) - π / 4) *
            ∑ k ∈ (Finset.range n).filter Odd, debyeUC k (I * Real.cot β) / ν ^ k)‖ ≤
        K / ν ^ n := by
  obtain ⟨K, hK⟩ := osc_core hβ hβ' hn
  refine ⟨K, ?_⟩
  filter_upwards [hK] with ν hνh
  obtain ⟨hν, h⟩ := hνh
  have hx : 0 < ν / Real.cos β := div_pos hν (cos_pos_beta hβ hβ')
  set θ := ν * (Real.tan β - β) - π / 4
  have hD := osc_parity_re (fun k => debyeUo k (Real.cot β)) n hν.ne' θ
  simp only [debyeUC_I_mul]
  rw [← hD, ← hankelH1_re_of_pos ν hx, ← Complex.re_mul_ofReal, ← ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans h

/-- **DLMF 10.19.6** (second line): `Y_ν(ν sec β) = (2/(πν tan β))^{1/2} (sin ξ ∑ U_{2k}(i cot β)/ν^{2k}
+ i cos ξ ∑ U_{2k+1}(i cot β)/ν^{2k+1} + O(ν^{−n}))`. -/
theorem dlmf_10_19_6_Y {β : ℝ} (hβ : 0 < β) (hβ' : β < π / 2) {n : ℕ} (hn : 1 ≤ n) :
    ∃ K : ℝ, ∀ᶠ ν : ℝ in atTop,
      ‖(((besselY ν ((ν / Real.cos β : ℝ) : ℂ)).re * √(π * ν * Real.tan β / 2) : ℝ) : ℂ) -
        (Real.sin (ν * (Real.tan β - β) - π / 4) *
            ∑ k ∈ (Finset.range n).filter Even, debyeUC k (I * Real.cot β) / ν ^ k +
          I * Real.cos (ν * (Real.tan β - β) - π / 4) *
            ∑ k ∈ (Finset.range n).filter Odd, debyeUC k (I * Real.cot β) / ν ^ k)‖ ≤
        K / ν ^ n := by
  obtain ⟨K, hK⟩ := osc_core hβ hβ' hn
  refine ⟨K, ?_⟩
  filter_upwards [hK] with ν hνh
  obtain ⟨hν, h⟩ := hνh
  have hx : 0 < ν / Real.cos β := div_pos hν (cos_pos_beta hβ hβ')
  set θ := ν * (Real.tan β - β) - π / 4
  have hD := osc_parity_im (fun k => debyeUo k (Real.cot β)) n hν.ne' θ
  simp only [debyeUC_I_mul]
  rw [← hD, ← hankelH1_im_of_pos ν hx, ← Complex.im_mul_ofReal, ← ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, ← Complex.sub_im]
  exact (Complex.abs_im_le_norm _).trans h

/-! ### 10.19.7 -/

/-- A function real on `(0, ∞)` has a real derivative there. -/
theorem deriv_im_eq_zero_of_real {f : ℂ → ℂ} {x : ℝ} (hx : 0 < x) (hd : DifferentiableAt ℂ f x)
    (hr : ∀ y : ℝ, 0 < y → (f y).im = 0) : (deriv f x).im = 0 := by
  have h := hd.hasDerivAt.comp_ofReal
  have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h
  have h2 : HasDerivAt (fun y : ℝ => Complex.imCLM (f y)) 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => by simpa using hr y hy)
  simpa using h1.unique h2

theorem differentiableAt_besselJ (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℂ (besselJ ν) x :=
  (isODESolution_besselJ ν).1.differentiableAt (isOpen_slitPlane.mem_nhds (ofReal_mem_slitPlane_pos hx))

theorem differentiableAt_besselY (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℂ (besselY ν) x :=
  (isODESolution_besselY ν).1.differentiableAt (isOpen_slitPlane.mem_nhds (ofReal_mem_slitPlane_pos hx))

theorem deriv_hankelH1_re (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    (deriv (hankelH1 ν) x).re = (deriv (besselJ ν) x).re := by
  have hJ := differentiableAt_besselJ ν hx
  have hY := differentiableAt_besselY ν hx
  have : deriv (hankelH1 ν) x = deriv (besselJ ν) x + I * deriv (besselY ν) x :=
    (hJ.hasDerivAt.add (hY.hasDerivAt.const_mul I)).deriv
  rw [this]
  simp [deriv_im_eq_zero_of_real hx hY fun y hy => besselY_ofReal_im ν hy]

theorem deriv_hankelH1_im (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    (deriv (hankelH1 ν) x).im = (deriv (besselY ν) x).re := by
  have hJ := differentiableAt_besselJ ν hx
  have hY := differentiableAt_besselY ν hx
  have : deriv (hankelH1 ν) x = deriv (besselJ ν) x + I * deriv (besselY ν) x :=
    (hJ.hasDerivAt.add (hY.hasDerivAt.const_mul I)).deriv
  rw [this]
  simp [deriv_im_eq_zero_of_real hx hJ fun y hy => besselJ_ofReal_im ν hy]

/-- `H′ e^{−iνξ} ρ/(c√t) = i(Y + (Y_ξ − ½tρ²Y)/(iν))`. -/
theorem deriv_hankelH1_oscX {ν t : ℝ} (hν : 0 < ν) (_ht : 0 < t) :
    deriv (hankelH1 ν) (oscX ν t) * (oscE ν t * (((√t)⁻¹ * oscRho t : ℝ) : ℂ) / oscC ν) =
      I * (oscY ν t + (oscYξ ν t - ((t * oscRho t ^ 2 / 2 : ℝ) : ℂ) * oscY ν t) / (I * ν)) := by
  have hν' : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have hc : oscC ν ≠ 0 := by
    simp only [oscC]
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'
  simp only [oscY, oscYξ, oscW, oscG]
  push_cast
  field_simp
  ring_nf

/-- `D_k = V_k` rotated: `V_k(it) = iᵏ D_k(t)`. -/
theorem debyeVC_I_mul (k : ℕ) (t : ℝ) : debyeVC k (I * t) = I ^ k * (oscV k t : ℂ) := by
  rw [oscV_eq_debyeVC, ← mul_assoc, ← mul_pow, mul_neg, I_mul_I, neg_neg, one_pow, one_mul]

/-- `∑_{k<n} D_k/(iν)ᵏ`. -/
noncomputable def oscVT (n : ℕ) (ν t : ℝ) : ℂ := ∑ k ∈ Finset.range n, (oscV k t : ℂ) / (I * ν) ^ k

/-- **The regrouping into `V_k`** (oscillatory form). -/
theorem oscVT_identity {n : ℕ} (hn : 1 ≤ n) {ν : ℝ} (hν : ν ≠ 0) (t : ℝ) :
    oscT n ν t + (oscTξ n ν t - ((t * (1 + t ^ 2) / 2 : ℝ) : ℂ) * oscT n ν t) / (I * ν) -
        oscVT n ν t =
      ((oscA' (n - 1) t - t * (1 + t ^ 2) / 2 * debyeUo (n - 1) t : ℝ) : ℂ) / (I * ν) ^ n := by
  have hu : I * (ν : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hν)
  induction n, hn using Nat.le_induction with
  | base =>
    simp [oscT, oscTξ, oscVT, oscV, debyeUo, oscA']
  | succ m hm ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    simp only [oscT, oscTξ, oscVT, Finset.sum_range_succ] at ih ⊢
    simp only [show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega] at ih ⊢
    have hV : (oscV (k + 1) t : ℂ) = debyeUo (k + 1) t + oscH t * deriv (debyeUo k) t -
        1 / 2 * t * (1 + t ^ 2) * debyeUo k t := by
      simp only [oscV]; push_cast; ring
    rw [hV]
    simp only [oscA'] at ih ⊢
    push_cast at ih ⊢
    linear_combination ih

/-- The prefactor of `H′`: `e^{−iνξ}ρ/(c√t) = (πν/sin 2β)^{1/2} e^{−iξ}`. -/
theorem oscPre_cot {β : ℝ} (hβ : 0 < β) (hβ' : β < π / 2) {ν : ℝ} (hν : 0 < ν) :
    oscE ν (Real.cot β) * (((√(Real.cot β))⁻¹ * oscRho (Real.cot β) : ℝ) : ℂ) / oscC ν =
      ((√(π * ν / Real.sin (2 * β)) : ℝ) : ℂ) *
        cexp (-((ν * (Real.tan β - β) - π / 4 : ℝ) : ℂ) * I) := by
  have hs := sin_pos_beta hβ hβ'
  have hc := cos_pos_beta hβ hβ'
  have h2 : 0 < Real.sin (2 * β) := by rw [Real.sin_two_mul]; positivity
  have hreal : (√(Real.cot β))⁻¹ * oscRho (Real.cot β) =
      √(π * ν / Real.sin (2 * β)) * √(2 / (π * ν)) := by
    have ht := cot_pos_beta hβ hβ'
    rw [oscRho_cot hβ hβ', ← Real.sqrt_mul (div_pos (by positivity) h2).le, ← Real.sqrt_inv,
      show (Real.sin β)⁻¹ = √((Real.sin β ^ 2)⁻¹) by
        rw [Real.sqrt_inv, Real.sqrt_sq hs.le], ← Real.sqrt_mul (inv_pos.2 ht).le]
    congr 1
    rw [Real.cot_eq_cos_div_sin, Real.sin_two_mul]
    field_simp
  have hq : ((√(2 / (π * ν)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'
  have hexp : oscE ν (Real.cot β) = cexp (-((ν * (Real.tan β - β) - π / 4 : ℝ) : ℂ) * I) *
      cexp (-((π / 4 : ℝ) : ℂ) * I) := by
    rw [oscE, oscXi_cot hβ hβ', ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hreal, hexp, oscC]
  push_cast
  field_simp

/-- The final estimate for `H′`. -/
theorem osc_deriv_bound {a b K s r ν : ℝ} {n : ℕ} (hn : 1 ≤ n) (hν : 1 ≤ ν) (ha0 : 0 ≤ a)
    (ha : a ≤ K / ν ^ n) (hb : b ≤ K / ν ^ (n - 1)) (hs : 0 ≤ s) :
    a + (b + s * a) / ν + |r| / ν ^ n ≤ (2 * K + s * K + |r|) / ν ^ n := by
  have hν0 : 0 < ν := by linarith
  have hpos : 0 < ν ^ n := by positivity
  have hK : 0 ≤ K := by
    have := ha0.trans ha; rwa [le_div_iff₀ hpos, zero_mul] at this
  have hpow : ν ^ n = ν * ν ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have h1 : b / ν ≤ K / ν ^ n := by
    rw [div_le_iff₀ hν0, hpow]
    calc b ≤ K / ν ^ (n - 1) := hb
      _ = K / (ν * ν ^ (n - 1)) * ν := by field_simp
  have h2 : s * a / ν ≤ s * K / ν ^ n := by
    calc s * a / ν ≤ s * a := div_le_self (mul_nonneg hs ha0) hν
      _ ≤ s * (K / ν ^ n) := mul_le_mul_of_nonneg_left ha hs
      _ = s * K / ν ^ n := by ring
  rw [add_div b]
  calc a + (b / ν + s * a / ν) + |r| / ν ^ n ≤ K / ν ^ n + (K / ν ^ n + s * K / ν ^ n) +
      |r| / ν ^ n := by gcongr
    _ = _ := by ring

/-- The common core of 10.19.7: `H′(ν sec β)(πν/sin 2β)^{1/2} = i e^{iξ}(∑ D_k/(iν)ᵏ + O(ν^{−n}))`. -/
theorem osc_deriv_core {β : ℝ} (hβ : 0 < β) (hβ' : β < π / 2) {n : ℕ} (hn : 1 ≤ n) :
    ∃ K : ℝ, ∀ᶠ ν : ℝ in atTop, 0 < ν ∧
      ‖deriv (hankelH1 ν) ((ν / Real.cos β : ℝ) : ℂ) * ((√(π * ν / Real.sin (2 * β)) : ℝ) : ℂ) -
          I * (oscVT n ν (Real.cot β) * cexp ((ν * (Real.tan β - β) - π / 4 : ℝ) * I))‖ ≤
        K / ν ^ n := by
  have ht₀ := cot_pos_beta hβ hβ'
  set t₀ := Real.cot β
  obtain ⟨K, hK⟩ := osc_hankel_expansion ht₀ hn
  set s := t₀ * (1 + t₀ ^ 2) / 2
  set r := oscA' (n - 1) t₀ - t₀ * (1 + t₀ ^ 2) / 2 * debyeUo (n - 1) t₀
  refine ⟨2 * K + s * K + |r|, ?_⟩
  filter_upwards [hK, eventually_ge_atTop 1] with ν h1 hν1
  have hν : 0 < ν := by linarith
  refine ⟨hν, ?_⟩
  set e := cexp ((ν * (Real.tan β - β) - π / 4 : ℝ) * I)
  have hD := deriv_hankelH1_oscX hν ht₀
  rw [oscX_cot hβ hβ', oscPre_cot hβ hβ' hν, oscRho_sq] at hD
  have he : cexp (-((ν * (Real.tan β - β) - π / 4 : ℝ) : ℂ) * I) * e = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
  set Z := oscY ν t₀ + (oscYξ ν t₀ - ((t₀ * (1 + t₀ ^ 2) / 2 : ℝ) : ℂ) * oscY ν t₀) / (I * ν)
  have hHB : deriv (hankelH1 ν) ((ν / Real.cos β : ℝ) : ℂ) * ((√(π * ν / Real.sin (2 * β)) : ℝ) : ℂ) =
      I * (Z * e) := by
    have := congrArg (fun w => w * e) hD
    rw [mul_assoc, mul_assoc, he, mul_one] at this
    rw [this]; ring
  have hid := oscVT_identity hn hν.ne' t₀
  have hZ : Z - oscVT n ν t₀ = (oscY ν t₀ - oscT n ν t₀) +
      ((oscYξ ν t₀ - oscTξ n ν t₀) - (s : ℂ) * (oscY ν t₀ - oscT n ν t₀)) / (I * ν) +
      (r : ℂ) / (I * ν) ^ n := by
    rw [← hid]; simp only [Z, s]; push_cast; ring
  have hnI : ‖I * (ν : ℂ)‖ = ν := by simp [abs_of_pos hν]
  rw [hHB, ← mul_sub, ← sub_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I,
    one_mul, mul_one, hZ]
  have hs0 : 0 ≤ s := by positivity
  calc _ ≤ ‖oscY ν t₀ - oscT n ν t₀‖ + (‖oscYξ ν t₀ - oscTξ n ν t₀‖ +
        s * ‖oscY ν t₀ - oscT n ν t₀‖) / ν + |r| / ν ^ n := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_))
          ?_)
        · rw [norm_div, hnI]
          gcongr
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
        · rw [norm_div, norm_pow, hnI, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ _ := osc_deriv_bound hn hν1 (norm_nonneg _) h1.1 h1.2 hs0

/-- **DLMF 10.19.7** (first line): `J_ν′(ν sec β) = (sin(2β)/(πν))^{1/2} (−sin ξ ∑ V_{2k}(i cot β)/ν^{2k}
− i cos ξ ∑ V_{2k+1}(i cot β)/ν^{2k+1} + O(ν^{−n}))`. -/
theorem dlmf_10_19_7_J {β : ℝ} (hβ : 0 < β) (hβ' : β < π / 2) {n : ℕ} (hn : 1 ≤ n) :
    ∃ K : ℝ, ∀ᶠ ν : ℝ in atTop,
      ‖(((deriv (besselJ ν) ((ν / Real.cos β : ℝ) : ℂ)).re * √(π * ν / Real.sin (2 * β)) : ℝ) : ℂ) -
        (-(Real.sin (ν * (Real.tan β - β) - π / 4)) *
            ∑ k ∈ (Finset.range n).filter Even, debyeVC k (I * Real.cot β) / ν ^ k -
          I * Real.cos (ν * (Real.tan β - β) - π / 4) *
            ∑ k ∈ (Finset.range n).filter Odd, debyeVC k (I * Real.cot β) / ν ^ k)‖ ≤
        K / ν ^ n := by
  obtain ⟨K, hK⟩ := osc_deriv_core hβ hβ' hn
  refine ⟨K, ?_⟩
  filter_upwards [hK] with ν hνh
  obtain ⟨hν, h⟩ := hνh
  have hx : 0 < ν / Real.cos β := div_pos hν (cos_pos_beta hβ hβ')
  set θ := ν * (Real.tan β - β) - π / 4
  have hD := osc_parity_im (fun k => oscV k (Real.cot β)) n hν.ne' θ
  have hre : ∀ w : ℂ, ((I * w).re : ℂ) = -((w.im : ℝ) : ℂ) := fun w => by simp [Complex.mul_re]
  simp only [debyeVC_I_mul]
  rw [show -(Real.sin θ : ℂ) * ∑ k ∈ (Finset.range n).filter Even,
      I ^ k * (oscV k (Real.cot β) : ℂ) / ν ^ k -
      I * Real.cos θ * ∑ k ∈ (Finset.range n).filter Odd, I ^ k * (oscV k (Real.cot β) : ℂ) / ν ^ k =
      -(Real.sin θ * ∑ k ∈ (Finset.range n).filter Even,
        I ^ k * (oscV k (Real.cot β) : ℂ) / ν ^ k +
      I * Real.cos θ * ∑ k ∈ (Finset.range n).filter Odd, I ^ k * (oscV k (Real.cot β) : ℂ) / ν ^ k)
      by ring, ← hD, ← hre, ← deriv_hankelH1_re ν hx, ← Complex.re_mul_ofReal, ← ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans h

/-- **DLMF 10.19.7** (second line): `Y_ν′(ν sec β) = (sin(2β)/(πν))^{1/2} (cos ξ ∑ V_{2k}(i cot β)/ν^{2k}
− i sin ξ ∑ V_{2k+1}(i cot β)/ν^{2k+1} + O(ν^{−n}))`. -/
theorem dlmf_10_19_7_Y {β : ℝ} (hβ : 0 < β) (hβ' : β < π / 2) {n : ℕ} (hn : 1 ≤ n) :
    ∃ K : ℝ, ∀ᶠ ν : ℝ in atTop,
      ‖(((deriv (besselY ν) ((ν / Real.cos β : ℝ) : ℂ)).re * √(π * ν / Real.sin (2 * β)) : ℝ) : ℂ) -
        (Real.cos (ν * (Real.tan β - β) - π / 4) *
            ∑ k ∈ (Finset.range n).filter Even, debyeVC k (I * Real.cot β) / ν ^ k -
          I * Real.sin (ν * (Real.tan β - β) - π / 4) *
            ∑ k ∈ (Finset.range n).filter Odd, debyeVC k (I * Real.cot β) / ν ^ k)‖ ≤
        K / ν ^ n := by
  obtain ⟨K, hK⟩ := osc_deriv_core hβ hβ' hn
  refine ⟨K, ?_⟩
  filter_upwards [hK] with ν hνh
  obtain ⟨hν, h⟩ := hνh
  have hx : 0 < ν / Real.cos β := div_pos hν (cos_pos_beta hβ hβ')
  set θ := ν * (Real.tan β - β) - π / 4
  have hD := osc_parity_re (fun k => oscV k (Real.cot β)) n hν.ne' θ
  have him : ∀ w : ℂ, ((I * w).im : ℂ) = ((w.re : ℝ) : ℂ) := fun w => by simp [Complex.mul_im]
  simp only [debyeVC_I_mul]
  rw [← hD, ← him, ← deriv_hankelH1_im ν hx, ← Complex.im_mul_ofReal, ← ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, ← Complex.sub_im]
  exact (Complex.abs_im_le_norm _).trans h

end Azurite.DLMF
