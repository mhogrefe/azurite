/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section14Connection
public import Azurite.Texts.DLMF.Chapter12.Section9Growth
public import Azurite.Texts.DLMF.Chapter2.Section11Terminant

@[expose] public section

/-!
# DLMF §12.14(viii), (x), (i), (iii): `W(a, x)` for large `x`, modulus and phase

* `pcfS a x` is the exact function `s₁(a, x) + is₂(a, x)`; 12.14.17, 12.14.18 are then identities (`dlmf_12_14_17`), and 12.14.20–12.14.23 are the expansions of `pcfS`
  (`dlmf_12_14_23`, `dlmf_12_14_20_21`), with errors `O(x^{−2N})` for `x ≥ 1`.
* `W(a, x)`, `W(a, −x)` are numerically satisfactory at both ends of the real line (`dlmf_12_14_i_pair`, also promised in §12.2(i)).
* 12.14.37, 12.14.38: `F̃`, `G̃` are moduli, `θ̃(a, x) = arctan k + ∫₀ˣF̃^{−2}`, `ψ̃(a, x) = −arctan k + ∫₀ˣ(¼t² − a)G̃^{−2}`; `θ̃′ = F̃^{−2}`, `F̃″ + (¼x² − a)F̃ = F̃^{−3}` (`hasDerivAt_pcfFt`).
  In 12.14.38 `W′(a, −x)` has to be read as `d/dx W(a, −x)`, as in 12.14.14, for `ψ̃` to be the increasing phase of `(F̃e^{iθ̃})′`; with the other reading `ψ̃` changes its sign (`dlmf_12_14_38'`).
* Figures 12.14.1–12.14.4: `W(a, −x)` is positive, increasing and convex on `0 ≤ x ≤ 2√a`; beyond the turning point the amplitudes of `W` decrease and those of `W′` increase;
  `W(a, x)`, `W(a, −x)` have arbitrarily large zeros.
-/

open Complex Set Filter Topology
open scoped Real Nat ComplexConjugate

namespace Azurite.DLMF

/-! ### `s₁ + is₂` -/

/-- `ln x − ¼πi`. -/
noncomputable def pcwlog (x : ℝ) : ℂ := (Real.log x : ℝ) - π / 4 * I

theorem exp_pcwlog {x : ℝ} (hx : 0 < x) : cexp (pcwlog x) = pcwω * x := by
  rw [pcwlog, sub_eq_add_neg, Complex.exp_add, ← ofReal_exp, Real.exp_log hx, pcwω, mul_comm]

/-- **`s₁(a, x) + is₂(a, x)`**, the function `e^{¼z²}z^{ia+½}U(ia, z)` at `z = xe^{−πi/4}`. -/
noncomputable def pcfS (a x : ℝ) : ℂ := pcfUN (I * a) (pcwlog x)
/-- The corresponding function for the derivative. -/
noncomputable def pcfSD (a x : ℝ) : ℂ := 2 * pcfUN (I * a - 1) (pcwlog x) - pcfUN (I * a) (pcwlog x)
/-- **DLMF 12.14.19**: `ω = ¼x² − a ln x + ¼π + ½φ₂`. -/
noncomputable def pcfω (a x : ℝ) : ℝ := 1 / 4 * x ^ 2 - a * Real.log x + 1 / 4 * π + 1 / 2 * pcfφ₂ a

theorem pcfZc_mul (a : ℝ) {x : ℝ} (hx : 0 < x) : pcfZc a * (cexp (-(1 / 4 * cexp (pcwlog x) ^ 2)) * cexp (-((I * a + 1 / 2) * pcwlog x))) = (√(2 / x) : ℝ) * cexp (pcfω a x * I) := by
  have h1 : cexp (pcwlog x) ^ 2 = -(I * x ^ 2) := by rw [exp_pcwlog hx, mul_pow, pcwω_facts.2.1]; ring
  have h2 : ((√(2 / x) : ℝ) : ℂ) = (√2 : ℝ) * cexp (-(1 / 2 * (Real.log x : ℝ))) := by
    rw [Real.sqrt_div two_pos.le, Real.sqrt_eq_rpow x, Real.rpow_def_of_pos hx, div_eq_mul_inv, ← Real.exp_neg, ofReal_mul, ofReal_exp]; congr 2; push_cast; ring
  rw [h1, h2, pcfZc, ofReal_exp, pcwlog, pcfω]
  simp only [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  linear_combination (π * a / 4 : ℂ) * I_sq

theorem pcfZW_eq_S (a : ℝ) {x : ℝ} (hx : 0 < x) : pcfZW a x = (√(2 / x) : ℝ) * cexp (pcfω a x * I) * pcfS a x ∧
    2 / (x : ℂ) * pcfZWD a x = (√(2 / x) : ℝ) * cexp (pcfω a x * I) * (I * pcfSD a x) := by
  have hj := jetP_pcfU (I * a) (pcwlog x)
  rw [jetP, Prod.smul_mk, smul_eq_mul, smul_eq_mul, Complex.exp_neg, exp_pcwlog hx, deriv_pcfU] at hj
  obtain ⟨h1, h2⟩ := Prod.mk.inj hj
  have hc := pcfZc_mul a hx
  rw [exp_pcwlog hx] at hc
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hω := pcwω_facts.1
  constructor
  · rw [pcfZW, h1, ← hc, pcfS]; ring
  · rw [← hc, pcfZWD, pcfSD]
    have e : 2 / (x : ℂ) * (pcfZc a * (pcwω * pcfUD (I * a) (pcwω * x))) = pcfZc a * pcwω ^ 2 * (2 * (pcwω * x)⁻¹ * pcfUD (I * a) (pcwω * x)) := by field_simp
    rw [e, h2, pcwω_facts.2.1]; ring

theorem tendsto_pcwlog {δ : ℝ} (hδ : δ ≤ π / 2) : Tendsto pcwlog atTop (sectorInf (-(3 / 4 * π - δ)) (3 / 4 * π - δ)) := by
  have hr (x : ℝ) : (pcwlog x).re = Real.log x ∧ (pcwlog x).im = -(π / 4) := by
    rw [pcwlog, show ((Real.log x : ℝ) : ℂ) - π / 4 * I = (Real.log x : ℝ) + ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring]; simp
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 (Real.tendsto_log_atTop.congr fun x => (hr x).1.symm), tendsto_principal.2 (Eventually.of_forall fun x => ?_)⟩
  have hπ := Real.pi_pos
  constructor <;> rw [(hr x).2] <;> linarith

theorem tendsto_pcfS (a : ℝ) : Tendsto (pcfS a) atTop (𝓝 1) ∧ Tendsto (pcfSD a) atTop (𝓝 1) := by
  have hπ := Real.pi_pos
  have h1 := (tendsto_pcfUN (I * a) (δ := π / 4) (by positivity)).comp (tendsto_pcwlog (by linarith))
  have h2 := (tendsto_pcfUN (I * a - 1) (δ := π / 4) (by positivity)).comp (tendsto_pcwlog (by linarith))
  refine ⟨h1, ?_⟩
  have := (h2.const_mul 2).sub h1
  rwa [show (2 : ℂ) * 1 - 1 = 1 by norm_num] at this

/-- **DLMF 12.14.23** (and 12.14.22): `s₁ + is₂ ∼ ∑(−i)ʳ(½ + ia)₂ᵣ/(2ʳr!x^{2r})`. -/
theorem dlmf_12_14_23 (a : ℝ) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
    ‖pcfS a x - ∑ r ∈ Finset.range N, (-I) ^ r * ((ascPochhammer ℂ (2 * r)).eval (1 / 2 + I * a) / (2 ^ r * r ! * (x : ℂ) ^ (2 * r)))‖ ≤ C * x ^ (-(2 * N : ℤ)) := by
  have hπ := Real.pi_pos
  obtain ⟨C, hC, h⟩ := exists_pcfUN_bound (I * a) (δ := π / 4) (by positivity) N
  refine ⟨C, hC, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hr : (pcwlog x).re = Real.log x ∧ (pcwlog x).im = -(π / 4) := by
    rw [pcwlog, show ((Real.log x : ℝ) : ℂ) - π / 4 * I = (Real.log x : ℝ) + ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring]; simp
  have h1 := h (pcwlog x) (by rw [hr.2, abs_neg, abs_of_pos (by positivity)]; linarith) (by rw [hr.1]; exact Real.log_nonneg hx)
  have e1 : Real.exp (-(2 * N * (pcwlog x).re)) = x ^ (-(2 * N : ℤ)) := by
    rw [hr.1, ← Real.rpow_intCast, Real.rpow_def_of_pos hx0]; congr 1; push_cast; ring
  have e2 : pcfAs (I * a) N (cexp (pcwlog x)) = ∑ r ∈ Finset.range N, (-I) ^ r * ((ascPochhammer ℂ (2 * r)).eval (1 / 2 + I * a) / (2 ^ r * r ! * (x : ℂ) ^ (2 * r))) := by
    unfold pcfAs
    refine Finset.sum_congr rfl fun r _ => ?_
    have hz : cexp (pcwlog x) ^ 2 = -I * (x : ℂ) ^ 2 := by rw [exp_pcwlog hx0, mul_pow, pcwω_facts.2.1]
    rw [hz]
    have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx0.ne'
    have hf : ((r ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 r.factorial_ne_zero
    have hI : (-I : ℂ) ^ r * I ^ r = 1 := by rw [← mul_pow, show -I * I = 1 by rw [neg_mul, I_mul_I, neg_neg], one_pow]
    have hp : (2 * (-I * (x : ℂ) ^ 2)) ^ r = (-1) ^ r * I ^ r * (2 ^ r * (x : ℂ) ^ (2 * r)) := by rw [pow_mul, ← mul_pow, ← mul_pow, ← mul_pow]; congr 1; ring
    have hm : ((-1 : ℂ) ^ r) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hI0 : (I : ℂ) ^ r ≠ 0 := pow_ne_zero _ I_ne_zero
    rw [hp]
    have h3 : (-I : ℂ) ^ r = (I ^ r)⁻¹ := eq_inv_of_mul_eq_one_left hI
    rw [h3]; field_simp
  rw [e1, e2] at h1
  exact h1

/-- **DLMF 12.14.22**: `c₂ᵣ + id₂ᵣ = Γ(2r + ½ + ia)/Γ(½ + ia)`. -/
noncomputable def pcfc (a : ℝ) (r : ℕ) : ℝ := (Gamma (2 * r + 1 / 2 + I * a) / Gamma (1 / 2 + I * a)).re
noncomputable def pcfd (a : ℝ) (r : ℕ) : ℝ := (Gamma (2 * r + 1 / 2 + I * a) / Gamma (1 / 2 + I * a)).im

theorem dlmf_12_14_22 (a : ℝ) (r : ℕ) : (pcfc a r : ℂ) + I * pcfd a r = Gamma (2 * r + 1 / 2 + I * a) / Gamma (1 / 2 + I * a) ∧
    (pcfc a r : ℂ) + I * pcfd a r = (ascPochhammer ℂ (2 * r)).eval (1 / 2 + I * a) := by
  have h1 : (pcfc a r : ℂ) + I * pcfd a r = Gamma (2 * r + 1 / 2 + I * a) / Gamma (1 / 2 + I * a) := by rw [mul_comm I]; exact re_add_im _
  have hne (n : ℕ) : (1 / 2 + I * a : ℂ) ≠ -n := fun h => by
    have := congrArg re h
    rw [show (1 / 2 + I * a : ℂ) = ((1 / 2 : ℝ) : ℂ) + (a : ℂ) * I by push_cast; ring] at this
    simp at this; have h2 : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
  refine ⟨h1, h1.trans ?_⟩
  have hG : Gamma (1 / 2 + I * a) ≠ 0 := Complex.Gamma_ne_zero hne
  rw [ascPochhammer_eval_eq_Gamma hne]
  congr 2; push_cast; ring

/-- The signs in 12.14.20: `+c, +d, −c, −d`. -/
noncomputable def pcfs1c (a : ℝ) (r : ℕ) : ℝ := if r % 4 = 0 then pcfc a r else if r % 4 = 1 then pcfd a r else if r % 4 = 2 then -pcfc a r else -pcfd a r
/-- The signs in 12.14.21: `+d, −c, −d, +c`. -/
noncomputable def pcfs2c (a : ℝ) (r : ℕ) : ℝ := if r % 4 = 0 then pcfd a r else if r % 4 = 1 then -pcfc a r else if r % 4 = 2 then -pcfd a r else pcfc a r

theorem pcfs_signs (a : ℝ) (r : ℕ) : (-I) ^ r * ((pcfc a r : ℂ) + I * pcfd a r) = pcfs1c a r + I * pcfs2c a r := by
  have h4 : (-I : ℂ) ^ 4 = 1 := by rw [neg_pow, I_pow_four]; norm_num
  have h : (-I : ℂ) ^ r = (-I) ^ (r % 4) := by conv_lhs => rw [← Nat.div_add_mod r 4, pow_add, pow_mul, h4, one_pow, one_mul]
  have hlt := Nat.mod_lt r (show 0 < 4 by norm_num)
  rw [h, pcfs1c, pcfs2c]
  interval_cases hr : r % 4
  · simp
  · simp; linear_combination (-(pcfd a r : ℂ)) * I_sq
  · simp; ring
  · simp; ring_nf
    linear_combination (-(pcfc a r : ℂ) * I) * I_sq + (-(pcfd a r : ℂ) * (I ^ 2 - 1)) * I_sq

/-- **DLMF 12.14.20, 12.14.21**: `s₁ ∼ 1 + d₂/(1!2x²) − c₄/(2!2²x⁴) − d₆/(3!2³x⁶) + c₈/(4!2⁴x⁸) + ⋯`, `s₂ ∼ −c₂/(1!2x²) − d₄/(2!2²x⁴) + c₆/(3!2³x⁶) + d₈/(4!2⁴x⁸) − ⋯`. -/
theorem dlmf_12_14_20_21 (a : ℝ) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
    |(pcfS a x).re - ∑ r ∈ Finset.range N, pcfs1c a r / (r ! * 2 ^ r * x ^ (2 * r))| ≤ C * x ^ (-(2 * N : ℤ)) ∧
    |(pcfS a x).im - ∑ r ∈ Finset.range N, pcfs2c a r / (r ! * 2 ^ r * x ^ (2 * r))| ≤ C * x ^ (-(2 * N : ℤ)) := by
  obtain ⟨C, hC, h⟩ := dlmf_12_14_23 a N
  refine ⟨C, hC, fun x hx => ?_⟩
  have h1 := h x hx
  have e : ∑ r ∈ Finset.range N, (-I) ^ r * ((ascPochhammer ℂ (2 * r)).eval (1 / 2 + I * a) / (2 ^ r * r ! * (x : ℂ) ^ (2 * r))) =
      ((∑ r ∈ Finset.range N, pcfs1c a r / (r ! * 2 ^ r * x ^ (2 * r)) : ℝ) : ℂ) + ((∑ r ∈ Finset.range N, pcfs2c a r / (r ! * 2 ^ r * x ^ (2 * r)) : ℝ) : ℂ) * I := by
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← (dlmf_12_14_22 a r).2, ← mul_div_assoc, pcfs_signs, mul_comm (2 ^ r : ℂ)]; ring
  rw [e] at h1
  generalize ∑ r ∈ Finset.range N, pcfs1c a r / (r ! * 2 ^ r * x ^ (2 * r)) = T1 at *
  generalize ∑ r ∈ Finset.range N, pcfs2c a r / (r ! * 2 ^ r * x ^ (2 * r)) = T2 at *
  constructor
  · refine le_trans ?_ ((abs_re_le_norm _).trans h1); rw [sub_re]; simp
  · refine le_trans ?_ ((abs_im_le_norm _).trans h1); rw [sub_im]; simp

/-- **DLMF 12.14.17, 12.14.18**, with the exact `s₁ = ℜS`, `s₂ = ℑS`, `x > 0`. -/
theorem dlmf_12_14_17 (a : ℝ) {x : ℝ} (hx : 0 < x) :
    pcfWr a x = √(2 * pcfk a / x) * ((pcfS a x).re * Real.cos (pcfω a x) - (pcfS a x).im * Real.sin (pcfω a x)) ∧
    pcfWr a (-x) = √(2 / (pcfk a * x)) * ((pcfS a x).re * Real.sin (pcfω a x) + (pcfS a x).im * Real.cos (pcfω a x)) := by
  have hk := (dlmf_12_14_5 a).1
  have h := (pcfZW_eq_S a hx).1
  rw [(pcfZW_real a x).1, mul_assoc] at h
  have h1 := congrArg re h
  have h2 := congrArg im h
  rw [re_ofReal_mul, mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero] at h1
  rw [im_ofReal_mul, mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add] at h2
  have k1 := (pcfk_facts a).2.2
  have s1 : √(2 * pcfk a / x) = √(pcfk a) * √(2 / x) := by rw [← Real.sqrt_mul hk.le]; congr 1; ring
  have s2 : √(2 / (pcfk a * x)) = √(pcfk a)⁻¹ * √(2 / x) := by rw [← Real.sqrt_mul (inv_nonneg.2 hk.le)]; congr 1; field_simp
  rw [s1, s2]
  constructor
  · linear_combination √(pcfk a) * h1 - pcfWr a x * k1
  · linear_combination √(pcfk a)⁻¹ * h2 - pcfWr a (-x) * k1

/-! ### Numerically satisfactory pair -/

theorem NumSat.smul_fun {α : Type*} {l : Filter α} {u v : α → ℂ × ℂ} (h : NumSat l u v) (c : α → ℂ) : NumSat l (fun x => c x • u x) (fun x => c x • v x) := fun A B hAB => by
  obtain ⟨C, hC, he⟩ := h A B hAB
  refine ⟨C, hC, he.mono fun x hx => ?_⟩
  have e1 : A • c x • u x = c x • A • u x := smul_comm _ _ _
  have e2 : B • c x • v x = c x • B • v x := smul_comm _ _ _
  have := mul_le_mul_of_nonneg_left hx (norm_nonneg (c x))
  rw [e1, e2, ← smul_add, norm_smul (c x), norm_smul (c x), norm_smul (c x)]
  linarith

theorem hasDerivAt_pcfWr_neg (a x : ℝ) : HasDerivAt (fun x => pcfWr a (-x)) (-pcfWDr a (-x)) x ∧ HasDerivAt (fun x => -pcfWDr a (-x)) ((a - 1 / 4 * x ^ 2) * pcfWr a (-x)) x :=
  ⟨((hasDerivAt_pcfWr a (-x)).1.comp x (hasDerivAt_neg x)).congr_deriv (by ring), ((hasDerivAt_pcfWr a (-x)).2.comp x (hasDerivAt_neg x)).neg.congr_deriv (by ring)⟩

theorem pcfWr_wronskian (a x : ℝ) : pcfWr a x * -pcfWDr a (-x) - pcfWDr a x * pcfWr a (-x) = 1 := by
  have h := dlmf_12_14_3 a x
  rwa [(hasDerivAt_pcfWr_neg a x).1.deriv, (hasDerivAt_pcfWr a x).1.deriv] at h

/-- `|W(a, ±x)| = O(x^{−½})`, `|W′(a, ±x)| = O(x^{½})`. -/
theorem exists_pcfW_bound (a : ℝ) : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, |√(x / 2) * pcfWr a x| ≤ C ∧ |√(x / 2) * (2 / x * pcfWDr a x)| ≤ C := by
  obtain ⟨h1, h2⟩ := tendsto_pcfS a
  have b1 := h1.norm.eventually_le_const (u := 2) (by norm_num)
  have b2 := h2.norm.eventually_le_const (u := 2) (by norm_num)
  refine ⟨√(pcfk a) * 2, ?_⟩
  filter_upwards [b1, b2, eventually_gt_atTop 0] with x c1 c2 hx
  obtain ⟨e1, e2⟩ := pcfZW_eq_S a hx
  have hk := (dlmf_12_14_5 a).1
  have k1 := (pcfk_facts a).2.2
  have hs : √(x / 2) * √(2 / x) = 1 := by rw [← Real.sqrt_mul (by positivity), show x / 2 * (2 / x) = 1 by field_simp, Real.sqrt_one]
  have n1 : √(x / 2) * ‖pcfZW a x‖ = ‖pcfS a x‖ := by
    rw [e1, norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc, hs, one_mul]
  have n2 : √(x / 2) * ‖2 / (x : ℂ) * pcfZWD a x‖ = ‖pcfSD a x‖ := by
    rw [e2, norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc, hs, one_mul]
  have m1 : √(pcfk a)⁻¹ * |pcfWr a x| ≤ ‖pcfZW a x‖ := by
    refine le_trans (le_of_eq ?_) (abs_re_le_norm _)
    rw [(pcfZW_real a x).1]; simp [abs_mul, abs_of_nonneg]
  have m2 : √(pcfk a)⁻¹ * (2 / x * |pcfWDr a x|) ≤ ‖2 / (x : ℂ) * pcfZWD a x‖ := by
    rw [norm_mul, show (2 / (x : ℂ)) = ((2 / x : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have : √(pcfk a)⁻¹ * |pcfWDr a x| ≤ ‖pcfZWD a x‖ := by
      refine le_trans (le_of_eq ?_) (abs_re_le_norm _)
      rw [(pcfZW_real a x).2]; simp [abs_mul, abs_of_nonneg]
    calc _ = 2 / x * (√(pcfk a)⁻¹ * |pcfWDr a x|) := by ring
      _ ≤ _ := by gcongr
  have hsx := Real.sqrt_nonneg (x / 2)
  have hsk := Real.sqrt_nonneg (pcfk a)
  constructor
  · rw [abs_mul, abs_of_nonneg hsx]
    calc √(x / 2) * |pcfWr a x| = √(pcfk a) * (√(x / 2) * (√(pcfk a)⁻¹ * |pcfWr a x|)) := by linear_combination (-(√(x / 2) * |pcfWr a x|)) * k1
      _ ≤ √(pcfk a) * (√(x / 2) * ‖pcfZW a x‖) := by gcongr
      _ ≤ √(pcfk a) * 2 := by rw [n1]; gcongr
  · rw [abs_mul, abs_mul, abs_of_nonneg hsx, abs_of_nonneg (show 0 ≤ 2 / x by positivity)]
    calc √(x / 2) * (2 / x * |pcfWDr a x|) = √(pcfk a) * (√(x / 2) * (√(pcfk a)⁻¹ * (2 / x * |pcfWDr a x|))) := by linear_combination (-(√(x / 2) * (2 / x * |pcfWDr a x|))) * k1
      _ ≤ √(pcfk a) * (√(x / 2) * ‖2 / (x : ℂ) * pcfZWD a x‖) := by gcongr
      _ ≤ √(pcfk a) * 2 := by rw [n2]; gcongr

/-- **§12.14(i)**: `W(a, x)`, `W(a, −x)` are a numerically satisfactory pair as `x → ±∞` (vectors `(w, 2w′/x)`; the solutions oscillate, with `w′` of the size of `½xw`). On compact
intervals this holds for every fundamental pair, 12.14.3. -/
theorem dlmf_12_14_i_pair (a : ℝ) :
    NumSat atTop (fun x : ℝ => ((pcfWr a x : ℂ), 2 / (x : ℂ) * (deriv (pcfWr a) x : ℝ))) (fun x : ℝ => ((pcfWr a (-x) : ℂ), 2 / (x : ℂ) * (deriv (fun x => pcfWr a (-x)) x : ℝ))) ∧
    NumSat atBot (fun x : ℝ => ((pcfWr a x : ℂ), 2 / (x : ℂ) * (deriv (pcfWr a) x : ℝ))) (fun x : ℝ => ((pcfWr a (-x) : ℂ), 2 / (x : ℂ) * (deriv (fun x => pcfWr a (-x)) x : ℝ))) := by
  obtain ⟨C, hC⟩ := exists_pcfW_bound a
  have h1 : NumSat atTop (fun x : ℝ => ((pcfWr a x : ℂ), 2 / (x : ℂ) * (deriv (pcfWr a) x : ℝ))) (fun x : ℝ => ((pcfWr a (-x) : ℂ), 2 / (x : ℂ) * (deriv (fun x => pcfWr a (-x)) x : ℝ))) := by
    have key := (numSat_of_det (l := atTop) (u := fun x : ℝ => ((√(x / 2) : ℝ) : ℂ) • ((pcfWr a x : ℂ), 2 / (x : ℂ) * (deriv (pcfWr a) x : ℝ)))
      (v := fun x : ℝ => ((√(x / 2) : ℝ) : ℂ) • ((pcfWr a (-x) : ℂ), 2 / (x : ℂ) * (deriv (fun x => pcfWr a (-x)) x : ℝ))) (d := 1) one_ne_zero (C := C) ?_ ?_).1
    · refine (key.smul_fun fun x => (((√(x / 2) : ℝ) : ℂ))⁻¹).congr' ?_ ?_ <;>
      · filter_upwards [eventually_gt_atTop 0] with x hx
        rw [smul_smul, inv_mul_cancel₀ (ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'), one_smul]
    · filter_upwards [hC] with x hx
      rw [Prod.smul_mk, Prod.norm_mk, (hasDerivAt_pcfWr a x).1.deriv, smul_eq_mul, smul_eq_mul, ← ofReal_mul, show ((√(x / 2) : ℝ) : ℂ) * (2 / (x : ℂ) * (pcfWDr a x : ℝ)) = ((√(x / 2) * (2 / x * pcfWDr a x) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Complex.norm_real]
      exact max_le hx.1 hx.2
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have hw := congrArg Complex.ofReal (pcfWr_wronskian a x)
      have hs : ((√(x / 2) : ℝ) : ℂ) ^ 2 = x / 2 := by rw [← ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
      have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
      simp only [Prod.smul_mk, smul_eq_mul]
      rw [(hasDerivAt_pcfWr a x).1.deriv, (hasDerivAt_pcfWr_neg a x).1.deriv]
      push_cast at hw ⊢
      calc _ = ((√(x / 2) : ℝ) : ℂ) ^ 2 * (2 / x) * (pcfWr a x * -pcfWDr a (-x) - pcfWDr a x * pcfWr a (-x)) := by ring
        _ = 1 := by rw [hs, hw]; field_simp
  refine ⟨h1, ?_⟩
  have h2 := (h1.symm.comp tendsto_neg_atBot_atTop)
  refine h2.congr' (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · simp only [Function.comp_apply, neg_neg]
    rw [(hasDerivAt_pcfWr_neg a (-x)).1.deriv, (hasDerivAt_pcfWr a x).1.deriv, neg_neg]; congr 1; push_cast; rw [div_neg]; ring
  · simp only [Function.comp_apply]
    rw [(hasDerivAt_pcfWr a (-x)).1.deriv, (hasDerivAt_pcfWr_neg a x).1.deriv]; congr 1; push_cast; rw [div_neg]; ring

/-! ### Modulus and phase -/

/-- `F̃(a, x)`, `G̃(a, x)`. -/
noncomputable def pcfFt (a x : ℝ) : ℝ := ‖pcfZW a x‖
noncomputable def pcfGt (a x : ℝ) : ℝ := ‖pcfZWD a x‖
/-- `θ̃(a, x)`, `ψ̃(a, x)`. -/
noncomputable def pcfθt (a x : ℝ) : ℝ := Real.arctan (pcfk a) + ∫ t in (0 : ℝ)..x, 1 / pcfFt a t ^ 2
noncomputable def pcfψt (a x : ℝ) : ℝ := -Real.arctan (pcfk a) + ∫ t in (0 : ℝ)..x, (1 / 4 * t ^ 2 - a) / pcfGt a t ^ 2

theorem pcfFt_sq (a x : ℝ) : pcfFt a x ^ 2 = (pcfk a)⁻¹ * pcfWr a x ^ 2 + pcfk a * pcfWr a (-x) ^ 2 ∧ pcfGt a x ^ 2 = (pcfk a)⁻¹ * pcfWDr a x ^ 2 + pcfk a * pcfWDr a (-x) ^ 2 := by
  have hk := (dlmf_12_14_5 a).1
  have s1 := Real.sq_sqrt hk.le
  have s2 := Real.sq_sqrt (inv_nonneg.2 hk.le)
  rw [pcfFt, pcfGt, (pcfZW_real a x).1, (pcfZW_real a x).2, Complex.norm_add_mul_I, Complex.norm_add_mul_I, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  constructor
  · linear_combination pcfWr a x ^ 2 * s2 + pcfWr a (-x) ^ 2 * s1
  · linear_combination pcfWDr a x ^ 2 * s2 + pcfWDr a (-x) ^ 2 * s1

/-- `ℑ(Z̄Z′) = 1`. -/
theorem pcfZW_wronskian (a x : ℝ) : (pcfZW a x).re * (pcfZWD a x).im - (pcfZWD a x).re * (pcfZW a x).im = 1 := by
  have h := pcfWr_wronskian a x
  have k1 := (pcfk_facts a).2.2
  rw [(pcfZW_real a x).1, (pcfZW_real a x).2]
  simp only [add_re, add_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul, I_re, I_im, mul_zero, mul_one, add_zero, zero_add]
  linear_combination (√(pcfk a)⁻¹ * √(pcfk a)) * h + k1

theorem pcfFt_pos (a x : ℝ) : 0 < pcfFt a x ∧ 0 < pcfGt a x := by
  have h := pcfZW_wronskian a x
  constructor
  · refine norm_pos_iff.2 fun h0 => ?_
    rw [h0] at h; simp at h
  · refine norm_pos_iff.2 fun h0 => ?_
    rw [h0] at h; simp at h

theorem hasDerivAt_pcfZW_real (a x : ℝ) : HasDerivAt (fun x : ℝ => pcfZW a x) (pcfZWD a x) x ∧ HasDerivAt (fun x : ℝ => pcfZWD a x) ((a - 1 / 4 * (x : ℂ) ^ 2) * pcfZW a x) x :=
  ⟨(isPCW_pcfZW a x).1.comp_ofReal, (isPCW_pcfZW a x).2.comp_ofReal⟩

theorem im_div_normSq (u v : ℂ) : (v / u).im = (u.re * v.im - v.re * u.im) / ‖u‖ ^ 2 := by
  rw [div_im, ← normSq_eq_norm_sq]; ring

theorem arctan_polar {k : ℝ} (hk : 0 < k) : ∃ c : ℝ, 0 < c ∧ ((√k⁻¹ : ℝ) : ℂ) + I * (√k : ℝ) = c * cexp (Real.arctan k * I) ∧ ((√k⁻¹ : ℝ) : ℂ) - I * (√k : ℝ) = c * cexp ((-Real.arctan k : ℝ) * I) := by
  have h1 : 0 < √(1 + k ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hs : √k⁻¹ * k = √k := by
    have h2 := Real.mul_self_sqrt hk.le
    have h3 : √k⁻¹ * √k = 1 := by rw [← Real.sqrt_mul (inv_nonneg.2 hk.le), inv_mul_cancel₀ hk.ne', Real.sqrt_one]
    linear_combination √k * h3 - √k⁻¹ * h2
  have hsc : ((√k⁻¹ : ℝ) : ℂ) * k = (√k : ℝ) := by exact_mod_cast hs
  have h1c : ((√(1 + k ^ 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h1.ne'
  refine ⟨√k⁻¹ * √(1 + k ^ 2), mul_pos (Real.sqrt_pos.2 (inv_pos.2 hk)) h1, ?_, ?_⟩
  · rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arctan, Real.sin_arctan]
    simp only [ofReal_mul, ofReal_div, ofReal_one]
    generalize ((√k⁻¹ : ℝ) : ℂ) = m at *
    field_simp
    linear_combination (-I) * hsc
  · rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_arctan, Real.sin_arctan]
    simp only [ofReal_mul, ofReal_div, ofReal_one, ofReal_neg]
    generalize ((√k⁻¹ : ℝ) : ℂ) = m at *
    field_simp
    linear_combination I * hsc

/-- **DLMF 12.14.37**: `k^{−½}W(a, x) + ik^{½}W(a, −x) = F̃(a, x)e^{iθ̃(a, x)}`, every real `a`, `x`. -/
theorem dlmf_12_14_37 (a x : ℝ) : ((pcfk a ^ (-(1 / 2) : ℝ) * pcfWr a x : ℝ) : ℂ) + I * ((pcfk a ^ (1 / 2 : ℝ) * pcfWr a (-x) : ℝ) : ℂ) = pcfFt a x * cexp (I * pcfθt a x) := by
  have hk := (dlmf_12_14_5 a).1
  obtain ⟨c, hc, e1, -⟩ := arctan_polar hk
  have hW := (pcfW0_pos a).1
  have hz : pcfZW a ((0 : ℝ) : ℂ) = ((c * pcfW0 a : ℝ) : ℂ) * cexp (Real.arctan (pcfk a) * I) := by
    rw [ofReal_zero, (pcfZW_zero a).1, pcfkp, e1]; push_cast; ring
  have h := polar_integral (Z := fun x : ℝ => pcfZW a x) (Z' := fun x : ℝ => pcfZWD a x) (fun x => (hasDerivAt_pcfZW_real a x).1)
    (continuous_iff_continuousAt.2 fun x => (hasDerivAt_pcfZW_real a x).2.continuousAt) (fun x => norm_pos_iff.1 (pcfFt_pos a x).1) (mul_pos hc hW) hz x
  have hi (t : ℝ) : (pcfZWD a t / pcfZW a t).im = 1 / pcfFt a t ^ 2 := by rw [im_div_normSq, pcfZW_wronskian, pcfFt]
  simp only [hi] at h
  rw [Real.rpow_neg hk.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, mul_comm I, mul_comm I, ← (pcfZW_real a x).1, h]
  rfl

/-- **DLMF 12.14.38**: `k^{−½}dW(a, x)/dx + ik^{½}dW(a, −x)/dx = −G̃(a, x)e^{iψ̃(a, x)}`. -/
theorem dlmf_12_14_38 (a x : ℝ) : ((pcfk a ^ (-(1 / 2) : ℝ) * deriv (pcfWr a) x : ℝ) : ℂ) + I * ((pcfk a ^ (1 / 2 : ℝ) * deriv (fun x => pcfWr a (-x)) x : ℝ) : ℂ) = -pcfGt a x * cexp (I * pcfψt a x) := by
  have hk := (dlmf_12_14_5 a).1
  obtain ⟨c, hc, -, e1⟩ := arctan_polar hk
  have hW := (pcfW0_pos a).2.1
  have hz : -pcfZWD a ((0 : ℝ) : ℂ) = ((c * -pcfW1 a : ℝ) : ℂ) * cexp ((-Real.arctan (pcfk a) : ℝ) * I) := by
    rw [ofReal_zero, (pcfZW_zero a).2, e1]; push_cast; ring
  have h := polar_integral (Z := fun x : ℝ => -pcfZWD a x) (Z' := fun x : ℝ => -((a - 1 / 4 * (x : ℂ) ^ 2) * pcfZW a x)) (fun x => (hasDerivAt_pcfZW_real a x).2.neg)
    (by
      have : Continuous fun x : ℝ => pcfZW a x := continuous_iff_continuousAt.2 fun x => (hasDerivAt_pcfZW_real a x).1.continuousAt
      fun_prop) (fun x => neg_ne_zero.2 (norm_pos_iff.1 (pcfFt_pos a x).2)) (mul_pos hc (neg_pos.2 hW)) hz x
  have hi (t : ℝ) : (-((a - 1 / 4 * (t : ℂ) ^ 2) * pcfZW a t) / -pcfZWD a t).im = (1 / 4 * t ^ 2 - a) / pcfGt a t ^ 2 := by
    rw [neg_div_neg_eq, show (a - 1 / 4 * (t : ℂ) ^ 2) * pcfZW a t / pcfZWD a t = ((a - 1 / 4 * t ^ 2 : ℝ) : ℂ) * (pcfZW a t / pcfZWD a t) by push_cast; ring, im_ofReal_mul, im_div_normSq, pcfGt]
    have hw := pcfZW_wronskian a t
    have hn := (pcfFt_pos a t).2
    rw [pcfGt] at hn
    field_simp
    linear_combination (-(4 * a - t ^ 2)) * hw
  simp only [hi, norm_neg] at h
  rw [Real.rpow_neg hk.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, (hasDerivAt_pcfWr a x).1.deriv, (hasDerivAt_pcfWr_neg a x).1.deriv, mul_neg, mul_comm I, mul_comm I, ← (pcfZW_real a x).2, neg_mul, ← neg_eq_iff_eq_neg, h]
  rfl

/-- 12.14.38 with `W′(a, −x)` the value of `W′(a, ·)` at `−x`. -/
theorem dlmf_12_14_38' (a x : ℝ) : ((pcfk a ^ (-(1 / 2) : ℝ) * pcfWDr a x : ℝ) : ℂ) + I * ((pcfk a ^ (1 / 2 : ℝ) * pcfWDr a (-x) : ℝ) : ℂ) = -pcfGt a x * cexp (I * (-pcfψt a x : ℝ)) := by
  have h := congrArg conj (dlmf_12_14_38 a x)
  rw [(hasDerivAt_pcfWr a x).1.deriv, (hasDerivAt_pcfWr_neg a x).1.deriv] at h
  simp only [map_add, map_mul, map_neg, conj_ofReal, conj_I, ← Complex.exp_conj] at h
  rw [show I * ((-pcfψt a x : ℝ) : ℂ) = -I * pcfψt a x by push_cast; ring, ← h]
  push_cast; ring

/-- `θ̃′ = F̃^{−2}`, `ψ̃′ = (¼x² − a)G̃^{−2}`, `F̃″ + (¼x² − a)F̃ = F̃^{−3}`, `F̃²G̃² = (F̃F̃′)² + 1`. -/
theorem hasDerivAt_pcfFt (a x : ℝ) : HasDerivAt (pcfθt a) (1 / pcfFt a x ^ 2) x ∧ HasDerivAt (pcfψt a) ((1 / 4 * x ^ 2 - a) / pcfGt a x ^ 2) x ∧
    ∃ F₁ : ℝ → ℝ, (∀ x, HasDerivAt (pcfFt a) (F₁ x) x) ∧ HasDerivAt F₁ (-(1 / 4 * x ^ 2 - a) * pcfFt a x + 1 / pcfFt a x ^ 3) x ∧ pcfFt a x ^ 2 * pcfGt a x ^ 2 = (pcfFt a x * F₁ x) ^ 2 + 1 := by
  have cZ : Continuous fun x : ℝ => pcfZW a x := continuous_iff_continuousAt.2 fun x => (hasDerivAt_pcfZW_real a x).1.continuousAt
  have cZ' : Continuous fun x : ℝ => pcfZWD a x := continuous_iff_continuousAt.2 fun x => (hasDerivAt_pcfZW_real a x).2.continuousAt
  have c1 : Continuous fun t => 1 / pcfFt a t ^ 2 := continuous_const.div (cZ.norm.pow 2) fun t => (pow_pos (pcfFt_pos a t).1 2).ne'
  have c2 : Continuous fun t => (1 / 4 * t ^ 2 - a) / pcfGt a t ^ 2 := Continuous.div (by fun_prop) (cZ'.norm.pow 2) fun t => (pow_pos (pcfFt_pos a t).2 2).ne'
  refine ⟨(intervalIntegral.integral_hasDerivAt_right (c1.intervalIntegrable _ _) (c1.stronglyMeasurableAtFilter _ _) c1.continuousAt).const_add _,
    (intervalIntegral.integral_hasDerivAt_right (c2.intervalIntegrable _ _) (c2.stronglyMeasurableAtFilter _ _) c2.continuousAt).const_add _, ?_⟩
  set P : ℝ → ℝ := fun x => (pcfk a)⁻¹ * (pcfWr a x * pcfWDr a x) + pcfk a * (pcfWr a (-x) * -pcfWDr a (-x)) with hP
  have hk := (dlmf_12_14_5 a).1
  have dF2 (x : ℝ) : HasDerivAt (fun x => pcfFt a x ^ 2) (2 * P x) x := by
    have e : (fun x => pcfFt a x ^ 2) = fun x => (pcfk a)⁻¹ * pcfWr a x ^ 2 + pcfk a * pcfWr a (-x) ^ 2 := funext fun x => (pcfFt_sq a x).1
    rw [e]
    refine ((((hasDerivAt_pcfWr a x).1.pow 2).const_mul _).add (((hasDerivAt_pcfWr_neg a x).1.pow 2).const_mul _)).congr_deriv ?_
    simp only [hP]; push_cast; ring
  have dP (x : ℝ) : HasDerivAt P (pcfGt a x ^ 2 + (a - 1 / 4 * x ^ 2) * pcfFt a x ^ 2) x := by
    refine ((((hasDerivAt_pcfWr a x).1.mul (hasDerivAt_pcfWr a x).2).const_mul _).add (((hasDerivAt_pcfWr_neg a x).1.mul (hasDerivAt_pcfWr_neg a x).2).const_mul _)).congr_deriv ?_
    rw [(pcfFt_sq a x).1, (pcfFt_sq a x).2]; ring
  have dF (x : ℝ) : HasDerivAt (pcfFt a) (P x / pcfFt a x) x := by
    have h0 := (pcfFt_pos a x).1
    have h := (dF2 x).sqrt (pow_pos h0 2).ne'
    have e : (fun x => √(pcfFt a x ^ 2)) = pcfFt a := funext fun x => Real.sqrt_sq (pcfFt_pos a x).1.le
    rw [e, Real.sqrt_sq h0.le] at h
    exact h.congr_deriv (by field_simp)
  have hLag : pcfFt a x ^ 2 * pcfGt a x ^ 2 = P x ^ 2 + 1 := by
    have hw := pcfWr_wronskian a x
    have hkk : (pcfk a)⁻¹ * pcfk a = 1 := inv_mul_cancel₀ hk.ne'
    rw [(pcfFt_sq a x).1, (pcfFt_sq a x).2]
    simp only [hP]
    generalize (pcfk a)⁻¹ = m at *
    generalize pcfk a = n at *
    linear_combination (m * n) * (pcfWr a x * -pcfWDr a (-x) - pcfWDr a x * pcfWr a (-x) + 1) * hw + hkk
  have h0 := (pcfFt_pos a x).1
  refine ⟨fun x => P x / pcfFt a x, dF, ((dP x).div (dF x) h0.ne').congr_deriv ?_, ?_⟩
  · field_simp
    linear_combination 4 * hLag
  · rw [mul_div_cancel₀ _ h0.ne', hLag]

theorem pcfθt_strictMono (a : ℝ) : StrictMono (pcfθt a) := strictMono_of_deriv_pos fun x => by
  rw [(hasDerivAt_pcfFt a x).1.deriv]; have := (pcfFt_pos a x).1; positivity

/-- `F̃(a, x) ∼ √(2/x)`, `G̃(a, x) ∼ √(x/2)`. -/
theorem tendsto_pcfFt (a : ℝ) : Tendsto (fun x => √(x / 2) * pcfFt a x) atTop (𝓝 1) ∧ Tendsto (fun x => √(x / 2) * (2 / x * pcfGt a x)) atTop (𝓝 1) := by
  obtain ⟨h1, h2⟩ := tendsto_pcfS a
  have h1 := h1.norm
  have h2 := h2.norm
  rw [norm_one] at h1 h2
  have hs {x : ℝ} (hx : 0 < x) : √(x / 2) * √(2 / x) = 1 := by rw [← Real.sqrt_mul (by positivity), show x / 2 * (2 / x) = 1 by field_simp, Real.sqrt_one]
  constructor
  · refine h1.congr' ((eventually_gt_atTop 0).mono fun x hx => ?_)
    simp only [pcfFt]; rw [(pcfZW_eq_S a hx).1, norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc, hs hx, one_mul]
  · refine h2.congr' ((eventually_gt_atTop 0).mono fun x hx => ?_)
    have e : 2 / x * pcfGt a x = ‖2 / (x : ℂ) * pcfZWD a x‖ := by
      rw [norm_mul, show (2 / (x : ℂ)) = ((2 / x : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity), pcfGt]
    simp only [e]; rw [(pcfZW_eq_S a hx).2, norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc, hs hx, one_mul]

/-! ### Graphs -/

/-- Figures 12.14.1, 12.14.2: for `a > 0`, `W(a, −x)` is positive, increasing and convex on `0 ≤ x ≤ 2√a`. -/
theorem pcfW_neg_pos {a x : ℝ} (ha : 0 ≤ a) (h0 : 0 ≤ x) (hx : x ≤ 2 * √a) : 0 < pcfWr a (-x) ∧ 0 < deriv (fun x => pcfWr a (-x)) x ∧ 0 ≤ deriv (deriv fun x => pcfWr a (-x)) x := by
  obtain ⟨p0, p1, -⟩ := pcfW0_pos a
  have e1 : deriv (fun x => pcfWr a (-x)) = fun x => -pcfWDr a (-x) := funext fun x => (hasDerivAt_pcfWr_neg a x).1.deriv
  have hq {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ 2 * √a) : 0 ≤ a - 1 / 4 * t ^ 2 := by nlinarith [Real.sq_sqrt ha, Real.sqrt_nonneg a]
  have v0 : pcfWr a (-0) = pcfW0 a ∧ pcfWDr a (-0) = pcfW1 a := by
    rw [neg_zero, pcfWr, pcfWDr, ofReal_zero, (pcfW_zero a).1, (pcfW_zero a).2]; simp
  -- `(ff′)′ = f′² + qf² ≥ 0`
  have hmono : MonotoneOn (fun x => pcfWr a (-x) * -pcfWDr a (-x)) (Icc 0 (2 * √a)) := by
    have hd (t : ℝ) := (hasDerivAt_pcfWr_neg a t).1.mul (hasDerivAt_pcfWr_neg a t).2
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    have hdt := (hd t).deriv
    have hgoal : deriv (fun x => pcfWr a (-x) * -pcfWDr a (-x)) t = pcfWDr a (-t) ^ 2 + (a - 1 / 4 * t ^ 2) * pcfWr a (-t) ^ 2 := by
      refine hdt.trans ?_; ring
    rw [hgoal]
    have := hq ht.1.le ht.2.le
    positivity
  have hprod {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ 2 * √a) : 0 < pcfWr a (-t) * -pcfWDr a (-t) := by
    have := hmono ⟨le_rfl, by positivity⟩ ⟨h0, ht⟩ h0
    simp only [v0.1, v0.2] at this
    exact lt_of_lt_of_le (mul_pos p0 (neg_pos.2 p1)) this
  have hf : 0 < pcfWr a (-x) := by
    by_contra hneg
    push Not at hneg
    have hc : ContinuousOn (fun x => pcfWr a (-x)) (Icc 0 x) := fun t _ => (hasDerivAt_pcfWr_neg a t).1.continuousAt.continuousWithinAt
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' h0 hc (show (0 : ℝ) ∈ Icc (pcfWr a (-x)) (pcfWr a (-0)) from ⟨hneg, by rw [v0.1]; exact p0.le⟩)
    have := hprod hy.1 (hy.2.trans hx)
    simp only at hy0
    rw [hy0, zero_mul] at this; exact lt_irrefl _ this
  rw [e1]
  refine ⟨hf, (pos_iff_pos_of_mul_pos (hprod h0 hx)).1 hf, ?_⟩
  rw [(hasDerivAt_pcfWr_neg a x).2.deriv]
  exact mul_nonneg (hq h0 hx) hf.le

/-- Figures 12.14.1–12.14.4, beyond the turning point `x = 2√a` (`x > 0` if `a ≤ 0`): `w² + w′²/(¼x² − a)` decreases and `w′² + (¼x² − a)w²` increases for every real solution `w`, so the
successive maxima of `|W(a, ±x)|` decrease and those of `|W′(a, ±x)|` increase. -/
theorem pcfW_amplitudes (a : ℝ) {w w₁ : ℝ → ℝ} (h1 : ∀ x, HasDerivAt w (w₁ x) x) (h2 : ∀ x, HasDerivAt w₁ ((a - 1 / 4 * x ^ 2) * w x) x) :
    AntitoneOn (fun x => w x ^ 2 + w₁ x ^ 2 / (1 / 4 * x ^ 2 - a)) (Ioi (2 * √a)) ∧ MonotoneOn (fun x => w₁ x ^ 2 + (1 / 4 * x ^ 2 - a) * w x ^ 2) (Ici 0) := by
  have hq (x : ℝ) : HasDerivAt (fun x : ℝ => 1 / 4 * x ^ 2 - a) (x / 2) x := (((hasDerivAt_pow 2 x).const_mul (1 / 4)).sub_const a).congr_deriv (by push_cast; ring)
  have hp {x : ℝ} (hx : 2 * √a < x) : 0 < x ∧ 0 < 1 / 4 * x ^ 2 - a := by
    have h0 := Real.sqrt_nonneg a
    have hx0 : 0 < x := by linarith
    refine ⟨hx0, ?_⟩
    rcases le_total 0 a with ha | ha
    · nlinarith [Real.sq_sqrt ha]
    · nlinarith [pow_pos hx0 2]
  constructor
  · have hd {x : ℝ} (hx : 2 * √a < x) : HasDerivAt (fun x => w x ^ 2 + w₁ x ^ 2 / (1 / 4 * x ^ 2 - a)) (-(w₁ x ^ 2 * (x / 2)) / (1 / 4 * x ^ 2 - a) ^ 2) x := by
      have := (hp hx).2
      refine (((h1 x).pow 2).add (((h2 x).pow 2).div (hq x) this.ne')).congr_deriv ?_
      have h3 : 1 / 4 * x ^ 2 - a ≠ 0 := this.ne'
      generalize hQ : 1 / 4 * x ^ 2 - a = Q at *
      rw [show a - 1 / 4 * x ^ 2 = -Q by rw [← hQ]; ring]
      simp only [Pi.pow_apply]; push_cast; field_simp; ring
    refine antitoneOn_of_deriv_nonpos (convex_Ioi _) (fun x hx => (hd hx).continuousAt.continuousWithinAt) (fun x hx => (hd (by rwa [interior_Ioi] at hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ioi] at hx
    rw [(hd hx).deriv]
    have := (hp hx).1
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (w₁ x), mul_nonneg (sq_nonneg (w₁ x)) this.le]) (sq_nonneg _)
  · have hd (x : ℝ) : HasDerivAt (fun x => w₁ x ^ 2 + (1 / 4 * x ^ 2 - a) * w x ^ 2) (x / 2 * w x ^ 2) x :=
      (((h2 x).pow 2).add ((hq x).mul ((h1 x).pow 2))).congr_deriv (by simp only [Pi.pow_apply]; push_cast; ring)
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    have : 0 < x := hx
    positivity

/-- `W(a, x) = k^{½}F̃ cos θ̃`, `W(a, −x) = k^{−½}F̃ sin θ̃`. -/
theorem pcfWr_eq_modulus (a x : ℝ) : pcfWr a x = √(pcfk a) * pcfFt a x * Real.cos (pcfθt a x) ∧ pcfWr a (-x) = √(pcfk a)⁻¹ * pcfFt a x * Real.sin (pcfθt a x) := by
  have hk := (dlmf_12_14_5 a).1
  have kk := (pcfk_facts a).2.2
  have h := dlmf_12_14_37 a x
  rw [Real.rpow_neg hk.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, mul_comm I, mul_comm I] at h
  have h1 := congrArg re h
  have h2 := congrArg im h
  rw [re_ofReal_mul, exp_ofReal_mul_I_re] at h1
  rw [im_ofReal_mul, exp_ofReal_mul_I_im] at h2
  simp only [add_re, add_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul, I_re, I_im, mul_zero, mul_one, add_zero, zero_add] at h1 h2
  constructor
  · linear_combination √(pcfk a) * h1 - pcfWr a x * kk
  · linear_combination √(pcfk a)⁻¹ * h2 - pcfWr a (-x) * kk

theorem tendsto_pcfθt (a : ℝ) : Tendsto (pcfθt a) atTop atTop := by
  have h1 := (tendsto_pcfFt a).1.eventually_le_const (u := 2) (by norm_num)
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (h1.and (eventually_ge_atTop 8))
  have hd (x : ℝ) := (hasDerivAt_pcfFt a x).1
  have hm : MonotoneOn (fun x => pcfθt a x - x) (Ici x₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun x _ => ((hd x).sub (hasDerivAt_id x)).continuousAt.continuousWithinAt) (fun x _ => ((hd x).sub (hasDerivAt_id x)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    obtain ⟨h2, h3⟩ := hx₀ x hx.le
    have hF := (pcfFt_pos a x).1
    have h4 : (√(x / 2) * pcfFt a x) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    rw [mul_pow, Real.sq_sqrt (by linarith)] at h4
    have h5 : pcfFt a x ^ 2 ≤ 1 := by nlinarith [sq_nonneg (pcfFt a x)]
    have h6 : 1 ≤ 1 / pcfFt a x ^ 2 := (one_le_div (by positivity)).2 h5
    have h7 : deriv (fun x => pcfθt a x - x) x = 1 / pcfFt a x ^ 2 - 1 := ((hd x).sub (hasDerivAt_id x)).deriv
    rw [h7]; linarith
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_left _ (pcfθt a x₀ - x₀) tendsto_id)
  filter_upwards [eventually_ge_atTop x₀] with x hx
  have := hm (mem_Ici.2 le_rfl) hx hx
  simp only [id] at this ⊢; linarith

/-- The oscillation in Figures 12.14.1–12.14.4: `W(a, x)` and `W(a, −x)` have arbitrarily large zeros. -/
theorem pcfW_zeros (a R : ℝ) : (∃ x > R, pcfWr a x = 0) ∧ ∃ x > R, pcfWr a (-x) = 0 := by
  have hc : Continuous (pcfθt a) := continuous_iff_continuousAt.2 fun x => (hasDerivAt_pcfFt a x).1.continuousAt
  have key (v : ℝ) : ∃ x > R, ∃ n : ℕ, pcfθt a x = v + n * π := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((pcfθt a (R + 1) - v) / π)
    rw [div_lt_iff₀ Real.pi_pos] at hn
    obtain ⟨y, hy⟩ := ((tendsto_pcfθt a).eventually_ge_atTop (v + n * π)).and (eventually_ge_atTop (R + 1)) |>.exists
    obtain ⟨x, hx, e⟩ := intermediate_value_Icc hy.2 hc.continuousOn (show v + n * π ∈ Icc (pcfθt a (R + 1)) (pcfθt a y) from ⟨by linarith, hy.1⟩)
    exact ⟨x, by linarith [hx.1], n, e⟩
  constructor
  · obtain ⟨x, hx, n, e⟩ := key (π / 2)
    refine ⟨x, hx, ?_⟩
    rw [(pcfWr_eq_modulus a x).1, e, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two]; simp
  · obtain ⟨x, hx, n, e⟩ := key 0
    refine ⟨x, hx, ?_⟩
    rw [(pcfWr_eq_modulus a x).2, e, Real.sin_add_nat_mul_pi, Real.sin_zero]; simp

end Azurite.DLMF
