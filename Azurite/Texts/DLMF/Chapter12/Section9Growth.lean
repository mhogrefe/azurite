/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section9Sectors
public import Azurite.Texts.DLMF.Chapter10.Section25Table

@[expose] public section

/-!
# DLMF §12.9 applied: growth of `U`, `V`; numerically satisfactory pairs (§12.2(i))

`z = eʷ`; `sectorInf α β` is `z → ∞` in `α ≤ ph z ≤ β`.

* Growth (deferred from §12.3): `U(a, z) → 0` for `|ph z| ≤ ¼π − δ`, `|U(a, z)| → ∞` for `¼π + δ ≤ |ph z| ≤ ¾π − δ`, `|V(a, z)| → ∞` for `|ph z| ≤ ¼π − δ`,
  and `|U(a, −z)|, |V(a, −z)| → ∞` there apart from the exceptional `a`.
* Numerically satisfactory pairs (deferred from §12.2(i)), in the sense of `NumSat` (§2.7(iv)) for the vectors `(w, 2w′/z)` (`jetP`; the solutions behave like
  `e^{∓¼z²}`, so `w′` has the size of `½zw`): `U(a, x)`, `V(a, x)` as `x → +∞`, `U(a, −x)`, `V(a, −x)` as `x → −∞` (`dlmf_12_2_i_pair_real`); for
  `j = 0, 1, 2, 3` the pairs `U((−1)^{j−1}a, (−i)^{j−1}z)`, `U((−1)ʲa, (−i)ʲz)` in every closed subsector `¼(2j − 3)π + δ ≤ ph z ≤ ¼(2j + 1)π − δ` of DLMF's
  half-plane (`dlmf_12_2_i_pair_complex`).
* DLMF includes the boundary rays. There both `e^{±¼z²}` have modulus `1`, the sizes are the powers `|z|^{±ℜa}`, and for `ℜa > 0` a combination of the pair is smaller than
  its terms by the factor `|z|^{−2ℜa}`: `not_numSat_boundary`. So `NumSat` fails on a boundary ray (`j = 1`: `ph z = ¾π` for `ℜa > 0`; `ph z = −¼π` for
  `ℜa < 0`, by exchanging the two functions).
-/

open Complex Set Filter Topology
open scoped Real

namespace Azurite.DLMF

/-! ### Limits -/

theorem sectorInf_eventually (α β R : ℝ) : ∀ᶠ w in sectorInf α β, R ≤ w.re ∧ α ≤ w.im ∧ w.im ≤ β := by
  have h1 : ∀ᶠ w : ℂ in comap re atTop, R ≤ w.re := (eventually_ge_atTop R).comap re
  filter_upwards [mem_inf_of_left h1, mem_inf_of_right (mem_principal_self _)] with w h h' using ⟨h, h'.1, h'.2⟩

theorem tendsto_exp_neg_two_re (α β C : ℝ) : Tendsto (fun w : ℂ => C * Real.exp (-(2 * w.re))) (sectorInf α β) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => C * Real.exp (-(2 * x))) atTop (𝓝 (C * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)).const_mul C
  rw [mul_zero] at h
  exact h.comp (tendsto_comap.mono_left inf_le_left)

/-- `e^{¼z²}z^{a+½}U(a, z) → 1`, `|ph z| ≤ ¾π − δ`. -/
theorem tendsto_pcfUN (a : ℂ) {δ : ℝ} (hδ : 0 < δ) : Tendsto (pcfUN a) (sectorInf (-(3 / 4 * π - δ)) (3 / 4 * π - δ)) (𝓝 1) := by
  obtain ⟨C, -, h⟩ := exists_pcfUN_bound a hδ 1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (tendsto_exp_neg_two_re _ _ C)
  filter_upwards [sectorInf_eventually _ _ 0] with w hw
  simpa [pcfAs] using h w (abs_le.2 hw.2) hw.1

/-- `|e^{¼z²}z^κ| → ∞`, `|ph z| ≤ ¼π − δ`. -/
theorem tendsto_norm_dominant (κ : ℂ) {δ : ℝ} (hδ : 0 < δ) : Tendsto (fun w => ‖cexp (1 / 4 * cexp w ^ 2) * cexp (κ * w)‖) (sectorInf (-(π / 4 - δ)) (π / 4 - δ)) atTop := by
  obtain ⟨C, -, h⟩ := exists_gauss_small (-2 * κ) hδ 1
  have hf (w : ℂ) : ‖cexp (-(1 / 2 * cexp w ^ 2)) * cexp (-2 * κ * w)‖ = (‖cexp (1 / 4 * cexp w ^ 2) * cexp (κ * w)‖ ^ 2)⁻¹ := by
    rw [← norm_pow, ← norm_inv]; congr 1
    generalize cexp w ^ 2 = Z
    rw [mul_pow, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_neg]; congr 1; push_cast; ring
  have h0 : Tendsto (fun w => (‖cexp (1 / 4 * cexp w ^ 2) * cexp (κ * w)‖ ^ 2)⁻¹) (sectorInf (-(π / 4 - δ)) (π / 4 - δ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ (tendsto_exp_neg_two_re _ _ C), Eventually.of_forall fun w => ?_⟩
    · filter_upwards [sectorInf_eventually _ _ 0] with w hw
      rw [← hf]; simpa using h w (abs_le.2 hw.2) hw.1
    · have : 0 < ‖cexp (1 / 4 * cexp w ^ 2) * cexp (κ * w)‖ := norm_pos_iff.2 (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
      exact mem_Ioi.2 (by positivity)
  have h1 := h0.inv_tendsto_nhdsGT_zero
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [h1.eventually_ge_atTop (max b 1 ^ 2)] with w hw
  simp only [Pi.inv_apply, inv_inv] at hw
  exact (le_max_left b 1).trans ((pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 hw)

theorem tendsto_norm_mul_atTop {α : Type*} {l : Filter α} {f g : α → ℂ} {c : ℂ} (hf : Tendsto (fun x => ‖f x‖) l atTop) (hg : Tendsto g l (𝓝 c)) (hc : c ≠ 0) :
    Tendsto (fun x => ‖f x * g x‖) l atTop := by
  simp only [norm_mul]
  exact hf.atTop_mul_pos (norm_pos_iff.2 hc) hg.norm

/-- `U(a, z) → 0` as `z → ∞`, `|ph z| ≤ ¼π − δ`. -/
theorem tendsto_pcfU_zero (a : ℂ) {δ : ℝ} (hδ : 0 < δ) : Tendsto (fun w => pcfU a (cexp w)) (sectorInf (-(π / 4 - δ)) (π / 4 - δ)) (𝓝 0) := by
  have hπ := Real.pi_pos
  have h1 := tendsto_norm_dominant (a + 1 / 2) hδ
  have h2 := (tendsto_pcfUN a hδ).mono_left (show sectorInf (-(π / 4 - δ)) (π / 4 - δ) ≤ _ from
    inf_le_inf_left _ (principal_mono.2 fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩))
  have h3 : Tendsto (fun w => (cexp (1 / 4 * cexp w ^ 2) * cexp ((a + 1 / 2) * w))⁻¹) (sectorInf (-(π / 4 - δ)) (π / 4 - δ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_inv]
    exact h1.inv_tendsto_atTop
  have h4 := h3.mul h2
  rw [zero_mul] at h4
  refine h4.congr fun w => ?_
  rw [pcfU_eq_pcfUN, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]

/-- `|U(a, z)| → ∞` as `z → ∞`, `¼π + δ ≤ ±ph z ≤ ¾π − δ`. -/
theorem tendsto_norm_pcfU_atTop (a : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun w => ‖pcfU a (cexp w)‖) (sectorInf (π / 4 + δ) (3 / 4 * π - δ) ⊔ sectorInf (-(3 / 4 * π - δ)) (-(π / 4 + δ))) atTop := by
  have hπ := Real.pi_pos
  have key (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) {α β : ℝ} (h1 : -(3 / 4 * π - δ) ≤ α) (h2 : β ≤ 3 / 4 * π - δ) (h3 : -(π / 4 - δ) ≤ α + -(σ * (π / 2))) (h4 : β + -(σ * (π / 2)) ≤ π / 4 - δ) :
      Tendsto (fun w => ‖pcfU a (cexp w)‖) (sectorInf α β) atTop := by
    have hσ' : (σ : ℂ) = 1 ∨ (σ : ℂ) = -1 := by rcases hσ with rfl | rfl <;> simp
    have hs : (σ : ℂ) ^ 2 = 1 := by rcases hσ' with h | h <;> rw [h] <;> norm_num
    have t1 := (tendsto_norm_dominant (-(a + 1 / 2)) hδ).comp ((tendsto_shift_logSector atTop α β (-(σ * (π / 2)))).mono_right
      (inf_le_inf_left _ (principal_mono.2 fun w hw => ⟨h3.trans hw.1, hw.2.trans h4⟩)))
    have t2 := (tendsto_pcfUN a hδ).mono_left (show sectorInf α β ≤ _ from inf_le_inf_left _ (principal_mono.2 fun w hw => ⟨h1.trans hw.1, hw.2.trans h2⟩))
    have t3 := t1.atTop_mul_pos (Real.exp_pos (-(a + 1 / 2) * (σ * (π / 2) * I)).re) (tendsto_const_nhds (x := Real.exp (-(a + 1 / 2) * (σ * (π / 2) * I)).re))
    refine (tendsto_norm_mul_atTop (f := fun w => cexp (-(1 / 4 * cexp w ^ 2)) * cexp (-((a + 1 / 2) * w))) (t3.congr fun w => ?_) t2 one_ne_zero).congr fun w => by rw [pcfU_eq_pcfUN]
    simp only [Function.comp_apply]
    rw [← norm_exp, ← norm_mul]
    have e : w + ((-(σ * (π / 2)) : ℝ) : ℂ) * I = w - σ * π / 2 * I := by push_cast; ring
    have e1 : cexp (w - σ * π / 2 * I) = -σ * I * cexp w := by rw [sub_eq_add_neg, Complex.exp_add, (exp_sigma hσ').2.1]; ring
    rw [e, e1, mul_assoc, ← Complex.exp_add]
    congr 3
    · linear_combination (1 / 4 * cexp w ^ 2 * I ^ 2) * hs + (1 / 4 * cexp w ^ 2) * I_sq
    · ring
  refine Tendsto.sup (key 1 (Or.inl rfl) ?_ le_rfl ?_ ?_) (key (-1) (Or.inr rfl) le_rfl ?_ ?_ ?_) <;> linarith

/-- `V(a, z)/(√(2/π)e^{¼z²}z^{a−½})`. -/
noncomputable def pcfVN (a w : ℂ) : ℂ := pcfV a (cexp w) / (√(2 / π) * (cexp (1 / 4 * cexp w ^ 2) * cexp ((a - 1 / 2) * w)))

theorem pcfV_scale_ne_zero (a w : ℂ) : √(2 / π) * (cexp (1 / 4 * cexp w ^ 2) * cexp ((a - 1 / 2) * w)) ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne') (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))

theorem pcfV_eq_pcfVN (a w : ℂ) : pcfV a (cexp w) = √(2 / π) * (cexp (1 / 4 * cexp w ^ 2) * cexp ((a - 1 / 2) * w)) * pcfVN a w :=
  (mul_div_cancel₀ _ (pcfV_scale_ne_zero a w)).symm

/-- `V(a, z) ~ √(2/π)e^{¼z²}z^{a−½}`, `|ph z| ≤ ¼π − δ`. -/
theorem tendsto_pcfVN (a : ℂ) {δ : ℝ} (hδ : 0 < δ) : Tendsto (pcfVN a) (sectorInf (-(π / 4 - δ)) (π / 4 - δ)) (𝓝 1) := by
  obtain ⟨C, h⟩ := dlmf_12_9_2_L a hδ 1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (tendsto_exp_neg_two_re _ _ C)
  filter_upwards [sectorInf_eventually _ _ 0] with w hw
  obtain ⟨ρ, hρ, e⟩ := h w (abs_le.2 hw.2) hw.1
  rw [pcfVN, e, mul_div_cancel_left₀ _ (pcfV_scale_ne_zero a w)]
  simpa using hρ

/-- `|V(a, z)| → ∞`, `|ph z| ≤ ¼π − δ`. -/
theorem tendsto_norm_pcfV_atTop (a : ℂ) {δ : ℝ} (hδ : 0 < δ) : Tendsto (fun w => ‖pcfV a (cexp w)‖) (sectorInf (-(π / 4 - δ)) (π / 4 - δ)) atTop := by
  have hs0 : ((√(2 / π) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  refine (tendsto_norm_mul_atTop (tendsto_norm_dominant (a - 1 / 2) hδ) ((tendsto_pcfVN a hδ).const_mul ((√(2 / π) : ℝ) : ℂ)) (by simpa using hs0)).congr fun w => ?_
  rw [pcfV_eq_pcfVN]; congr 1; ring

/-- `|U(a, −z)| → ∞` (`a ≠ −½, −3/2, …`) and `|V(a, −z)| → ∞` (`a ∉ ℤ`), `|ph z| ≤ ¼π − δ`. -/
theorem tendsto_norm_pcf_neg_atTop (a : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ((∀ n : ℕ, 1 / 2 + a ≠ -n) → Tendsto (fun w => ‖pcfU a (-cexp w)‖) (sectorInf (-(π / 4 - δ)) (π / 4 - δ)) atTop) ∧
    (Complex.sin (π * a) ≠ 0 → Tendsto (fun w => ‖pcfV a (-cexp w)‖) (sectorInf (-(π / 4 - δ)) (π / 4 - δ)) atTop) := by
  have key {f : ℂ → ℂ} {k : ℂ} (hk : k ≠ 0) (h : ∃ C : ℝ, ∀ w : ℂ, |w.im| ≤ π / 4 - δ → 0 ≤ w.re → ∃ ρ : ℂ, ‖ρ‖ ≤ C * Real.exp (-(2 * (1 : ℕ) * w.re)) ∧
      f w = k * (cexp (1 / 4 * cexp w ^ 2) * cexp ((a - 1 / 2) * w)) * (pcfBs a 1 (cexp w) + ρ)) :
      Tendsto (fun w => ‖f w‖) (sectorInf (-(π / 4 - δ)) (π / 4 - δ)) atTop := by
    obtain ⟨C, h⟩ := h
    have h1 := (tendsto_norm_dominant (a - 1 / 2) hδ).atTop_mul_const (show 0 < ‖k‖ / 2 from half_pos (norm_pos_iff.2 hk))
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [sectorInf_eventually _ _ 0, (tendsto_exp_neg_two_re (-(π / 4 - δ)) (π / 4 - δ) C).eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)] with w hw hC
    obtain ⟨ρ, hρ, e⟩ := h w (abs_le.2 hw.2) hw.1
    have hρ' : ‖ρ‖ ≤ 1 / 2 := by refine hρ.trans ?_; simpa using hC
    have h2 : 1 / 2 ≤ ‖1 + ρ‖ := by
      have := norm_sub_le (1 + ρ) ρ
      rw [add_sub_cancel_right, norm_one] at this; linarith
    rw [e, show pcfBs a 1 (cexp w) = 1 by simp [pcfBs], norm_mul (k * _) (1 + ρ), norm_mul k]
    have h3 := norm_nonneg (cexp (1 / 4 * cexp w ^ 2) * cexp ((a - 1 / 2) * w))
    calc _ = ‖k‖ * ‖cexp (1 / 4 * cexp w ^ 2) * cexp ((a - 1 / 2) * w)‖ * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hr (x : ℝ) (hx : 0 < x) : ((√x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hx).ne'
  exact ⟨fun ha => key (div_ne_zero (hr _ (by positivity)) (Complex.Gamma_ne_zero ha)) ((dlmf_12_9_neg a hδ 1).1 ha),
    fun ha => key (mul_ne_zero (hr _ (by positivity)) ha) ((dlmf_12_9_neg a hδ 1).2 ha)⟩

/-! ### Numerically satisfactory pairs -/

/-- `(f(z), 2f′(z)/z)`, `z = eʷ`. -/
noncomputable def jetP (f : ℂ → ℂ) (w : ℂ) : ℂ × ℂ := (f (cexp w), 2 * cexp (-w) * deriv f (cexp w))

/-- Multiplication of the second components by a number of modulus `1`. -/
theorem NumSat.snd_scale {α : Type*} {l : Filter α} {u v : α → ℂ × ℂ} (h : NumSat l u v) {ε : ℂ} (hε : ‖ε‖ = 1) :
    NumSat l (fun x => ((u x).1, ε * (u x).2)) (fun x => ((v x).1, ε * (v x).2)) := fun A B hAB => by
  have hn (p q : ℂ) : ‖((p, ε * q) : ℂ × ℂ)‖ = ‖((p, q) : ℂ × ℂ)‖ := by rw [Prod.norm_mk, Prod.norm_mk, norm_mul, hε, one_mul]
  obtain ⟨c, hc, he⟩ := h A B hAB
  refine ⟨c, hc, he.mono fun x hx => ?_⟩
  have e (C : ℂ) (p : ℂ × ℂ) : ‖C • ((p.1, ε * p.2) : ℂ × ℂ)‖ = ‖C • p‖ := by rw [norm_smul, norm_smul, hn]
  have e2 : A • (((u x).1, ε * (u x).2) : ℂ × ℂ) + B • (((v x).1, ε * (v x).2) : ℂ × ℂ) = ((A • u x + B • v x).1, ε * (A • u x + B • v x).2) := by
    ext
    · simp
    · simp; ring
  rw [e, e, e2, hn]; exact hx

theorem jetP_comp_mul {f : ℂ → ℂ} {c : ℂ} {s : ℝ} (hc : c = cexp (s * I)) (w : ℂ) :
    jetP (fun z => f (c * z)) w = ((jetP f (w + s * I)).1, c ^ 2 * (jetP f (w + s * I)).2) := by
  have e : cexp (w + s * I) = c * cexp w := by rw [Complex.exp_add, hc]; ring
  have e2 : cexp (-w) = c * cexp (-(w + s * I)) := by rw [hc, ← Complex.exp_add]; congr 1; ring
  have hd := deriv_comp_mul_left c f (cexp w)
  rw [smul_eq_mul] at hd
  simp only [jetP]
  rw [hd, e, e2]; congr 1; ring

theorem jetP_pcfU (a w : ℂ) : jetP (pcfU a) w =
    (cexp (-(1 / 4 * cexp w ^ 2)) * cexp (-((a + 1 / 2) * w))) • ((pcfUN a w, pcfUN a w - 2 * pcfUN (a - 1) w) : ℂ × ℂ) := by
  have h := pcfU_lower a (cexp w)
  have e : cexp (-((a - 1 + 1 / 2) * w)) = cexp (-((a + 1 / 2) * w)) * cexp w := by rw [← Complex.exp_add]; congr 1; ring
  have hw : cexp (-w) * cexp w = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [pcfU_eq_pcfUN (a - 1), e, pcfU_eq_pcfUN a] at h
  rw [jetP, deriv_pcfU, pcfU_eq_pcfUN a, Prod.smul_mk, smul_eq_mul, smul_eq_mul]
  congr 1
  linear_combination (2 * cexp (-w)) * h + (cexp (-(1 / 4 * cexp w ^ 2)) * cexp (-((a + 1 / 2) * w)) * (pcfUN a w - 2 * pcfUN (a - 1) w)) * hw

theorem jetP_pcfV (a w : ℂ) : jetP (pcfV a) w =
    (√(2 / π) * (cexp (1 / 4 * cexp w ^ 2) * cexp ((a - 1 / 2) * w))) • ((pcfVN a w, 2 * pcfVN (a + 1) w - pcfVN a w) : ℂ × ℂ) := by
  have h := pcfV_raise a (cexp w)
  have e : cexp ((a + 1 - 1 / 2) * w) = cexp ((a - 1 / 2) * w) * cexp w := by rw [← Complex.exp_add]; congr 1; ring
  have hw : cexp (-w) * cexp w = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [pcfV_eq_pcfVN (a + 1), e, pcfV_eq_pcfVN a] at h
  rw [jetP, deriv_pcfV, pcfV_eq_pcfVN a, Prod.smul_mk, smul_eq_mul, smul_eq_mul]
  congr 1
  linear_combination (2 * cexp (-w)) * h + (√(2 / π) * (cexp (1 / 4 * cexp w ^ 2) * cexp ((a - 1 / 2) * w)) * (2 * pcfVN (a + 1) w - pcfVN a w)) * hw

theorem tendsto_dirU (a : ℂ) {δ : ℝ} (hδ : 0 < δ) : Tendsto (fun w => ((pcfUN a w, pcfUN a w - 2 * pcfUN (a - 1) w) : ℂ × ℂ)) (sectorInf (-(3 / 4 * π - δ)) (3 / 4 * π - δ)) (𝓝 (1, -1)) := by
  have h := (tendsto_pcfUN a hδ).prodMk_nhds ((tendsto_pcfUN a hδ).sub ((tendsto_pcfUN (a - 1) hδ).const_mul 2))
  rwa [show (1 : ℂ) - 2 * 1 = -1 by norm_num] at h

/-- `U(a, z)`, `V(a, z)` near `∞` in `|ph z| ≤ ¼π − δ`. -/
theorem numSat_U_V (a : ℂ) {δ : ℝ} (hδ : 0 < δ) : NumSat (sectorInf (-(π / 4 - δ)) (π / 4 - δ)) (jetP (pcfU a)) (jetP (pcfV a)) := by
  have hπ := Real.pi_pos
  have h1 := (tendsto_dirU a hδ).mono_left (show sectorInf (-(π / 4 - δ)) (π / 4 - δ) ≤ _ from
    inf_le_inf_left _ (principal_mono.2 fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩))
  have h2 := (tendsto_pcfVN a hδ).prodMk_nhds (((tendsto_pcfVN (a + 1) hδ).const_mul 2).sub (tendsto_pcfVN a hδ))
  rw [show (2 : ℂ) * 1 - 1 = 1 by norm_num] at h2
  exact (numSat_of_directions h1 h2 _ _).congr' (Eventually.of_forall fun w => (jetP_pcfU a w).symm) (Eventually.of_forall fun w => (jetP_pcfV a w).symm)

theorem tendsto_log_sectorInf {α β : ℝ} (hα : α ≤ 0) (hβ : 0 ≤ β) : Tendsto (fun x : ℝ => ((Real.log x : ℝ) : ℂ)) atTop (sectorInf α β) :=
  tendsto_inf.2 ⟨tendsto_comap_iff.2 Real.tendsto_log_atTop, tendsto_principal.2 (Eventually.of_forall fun x => ⟨by simpa using hα, by simpa using hβ⟩)⟩

/-- **§12.2(i)**: `U(a, x)`, `V(a, x)` are numerically satisfactory as `x → +∞`, `U(a, −x)`, `V(a, −x)` as `x → −∞`; vectors `(w, 2w′/x)`. -/
theorem dlmf_12_2_i_pair_real (a : ℂ) :
    NumSat atTop (fun x : ℝ => (pcfU a x, 2 / (x : ℂ) * deriv (pcfU a) x)) (fun x : ℝ => (pcfV a x, 2 / (x : ℂ) * deriv (pcfV a) x)) ∧
    NumSat atBot (fun x : ℝ => (pcfU a (-x), 2 / (x : ℂ) * deriv (fun z => pcfU a (-z)) x)) (fun x : ℝ => (pcfV a (-x), 2 / (x : ℂ) * deriv (fun z => pcfV a (-z)) x)) := by
  have hπ := Real.pi_pos
  have h := (numSat_U_V a (δ := π / 8) (by positivity)).comp (tendsto_log_sectorInf (by linarith) (by linarith))
  have e (f : ℂ → ℂ) {x : ℝ} (hx : 0 < x) : jetP f (Real.log x) = (f x, 2 / (x : ℂ) * deriv f x) := by
    rw [jetP, Complex.exp_neg, ← ofReal_exp, Real.exp_log hx, div_eq_mul_inv]
  have h1 := h.congr' ((eventually_gt_atTop 0).mono fun x hx => e (pcfU a) hx) ((eventually_gt_atTop 0).mono fun x hx => e (pcfV a) hx)
  refine ⟨h1, ?_⟩
  have h2 := h1.comp tendsto_neg_atBot_atTop
  have e2 (f : ℂ → ℂ) (x : ℝ) : ((fun x : ℝ => ((f x, 2 / (x : ℂ) * deriv f x) : ℂ × ℂ)) ∘ Neg.neg) x = (f (-x), 2 / (x : ℂ) * deriv (fun z => f (-z)) x) := by
    simp only [Function.comp_apply]
    rw [deriv_comp_neg, ofReal_neg]; congr 1; rw [div_neg]; ring
  exact h2.congr' (Eventually.of_forall fun x => e2 (pcfU a) x) (Eventually.of_forall fun x => e2 (pcfV a) x)

/-- The case `j = 1` and its mirror image: `U(a, z)`, `U(−a, ∓iz)` for `−¼π + δ ≤ ±ph z ≤ ¾π − δ`. -/
theorem numSat_U_U (a : ℂ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {δ α β : ℝ} (hδ : 0 < δ) (h1 : -(3 / 4 * π - δ) ≤ α) (h2 : β ≤ 3 / 4 * π - δ)
    (h3 : -(3 / 4 * π - δ) ≤ α + -(σ * (π / 2))) (h4 : β + -(σ * (π / 2)) ≤ 3 / 4 * π - δ) :
    NumSat (sectorInf α β) (jetP (pcfU a)) (jetP fun z => pcfU (-a) (-σ * I * z)) := by
  have hσ' : (σ : ℂ) = 1 ∨ (σ : ℂ) = -1 := by rcases hσ with rfl | rfl <;> simp
  have hs : (σ : ℂ) ^ 2 = 1 := by rcases hσ' with h | h <;> rw [h] <;> norm_num
  have t1 := (tendsto_dirU a hδ).mono_left (show sectorInf α β ≤ _ from inf_le_inf_left _ (principal_mono.2 fun w hw => ⟨h1.trans hw.1, hw.2.trans h2⟩))
  have t2 := (tendsto_dirU (-a) hδ).comp ((tendsto_shift_logSector atTop α β (-(σ * (π / 2)))).mono_right
      (inf_le_inf_left _ (principal_mono.2 fun w hw => ⟨h3.trans hw.1, hw.2.trans h4⟩)))
  have t3 := t2.fst_nhds.prodMk_nhds t2.snd_nhds.neg
  rw [neg_neg] at t3
  refine (numSat_of_directions t1 t3 _ (fun w => cexp (-(1 / 4 * cexp (w + ((-(σ * (π / 2)) : ℝ) : ℂ) * I) ^ 2)) * cexp (-((-a + 1 / 2) * (w + ((-(σ * (π / 2)) : ℝ) : ℂ) * I))))).congr'
    (Eventually.of_forall fun w => (jetP_pcfU a w).symm) (Eventually.of_forall fun w => ?_)
  have hc : -(σ : ℂ) * I = cexp (((-(σ * (π / 2)) : ℝ) : ℂ) * I) := by rw [← (exp_sigma hσ').2.1]; congr 1; push_cast; ring
  rw [jetP_comp_mul (f := pcfU (-a)) hc, jetP_pcfU, show (-(σ : ℂ) * I) ^ 2 = -1 by linear_combination I ^ 2 * hs + I_sq]
  simp only [Function.comp_apply, Prod.smul_mk, smul_eq_mul]
  congr 1; ring

/-- **§12.2(i)**: for `j = 0, 1, 2, 3` (here any `j ∈ ℤ`), `U((−1)^{j−1}a, (−i)^{j−1}z)` and `U((−1)ʲa, (−i)ʲz)` are numerically satisfactory near `∞` in
`¼(2j − 3)π + δ ≤ ph z ≤ ¼(2j + 1)π − δ`. -/
theorem dlmf_12_2_i_pair_complex (a : ℂ) (j : ℤ) {δ : ℝ} (hδ : 0 < δ) :
    NumSat (sectorInf (1 / 4 * (2 * j - 3) * π + δ) (1 / 4 * (2 * j + 1) * π - δ)) (jetP fun z => pcfU ((-1) ^ (j - 1) * a) ((-I) ^ (j - 1) * z))
      (jetP fun z => pcfU ((-1) ^ j * a) ((-I) ^ j * z)) := by
  have hπ := Real.pi_pos
  have h0 := numSat_U_U ((-1) ^ (j - 1) * a) (σ := 1) (Or.inl rfl) (α := -(π / 4) + δ) (β := 3 / 4 * π - δ) hδ (by linarith) le_rfl (by linarith) (by linarith)
  have h1 := (h0.comp (f := fun w : ℂ => w + ((-((j - 1) * (π / 2)) : ℝ) : ℂ) * I) (m := sectorInf (1 / 4 * (2 * j - 3) * π + δ) (1 / 4 * (2 * j + 1) * π - δ)) ?_).snd_scale
    (ε := ((-I) ^ (j - 1)) ^ 2) (by simp)
  · have hc : (-I) ^ (j - 1) = cexp (((-((j - 1) * (π / 2)) : ℝ) : ℂ) * I) := by
      have : -I = cexp (-(π / 2 * I)) := by rw [Complex.exp_neg, exp_pi_div_two_mul_I, inv_I]
      rw [this, ← Complex.exp_intCast_mul]; congr 1; push_cast; ring
    refine h1.congr' (Eventually.of_forall fun w => (jetP_comp_mul (f := pcfU ((-1) ^ (j - 1) * a)) hc w).symm) (Eventually.of_forall fun w => ?_)
    have e1 : (-1 : ℂ) ^ j = (-1) ^ (j - 1) * -1 := by rw [← zpow_add_one₀ (by norm_num), sub_add_cancel]
    have e2 : (-I) ^ j = -I * (-I) ^ (j - 1) := by rw [mul_comm, ← zpow_add_one₀ (neg_ne_zero.2 I_ne_zero), sub_add_cancel]
    have h := jetP_comp_mul (f := fun z => pcfU (-((-1) ^ (j - 1) * a)) (-((1 : ℝ) : ℂ) * I * z)) hc w
    rw [show (fun z => pcfU ((-1) ^ j * a) ((-I) ^ j * z)) = fun z => pcfU (-((-1) ^ (j - 1) * a)) (-((1 : ℝ) : ℂ) * I * ((-I) ^ (j - 1) * z)) from funext fun z => by
      rw [e1, e2, ofReal_one]; congr 1 <;> ring]
    exact h.symm
  · refine (tendsto_shift_logSector atTop _ _ (-((j - 1) * (π / 2)))).mono_right (inf_le_inf_left _ (principal_mono.2 fun w hw => ⟨le_trans (le_of_eq ?_) hw.1, hw.2.trans (le_of_eq ?_)⟩)) <;> ring

/-- On the boundary ray `ph z = ±¾π` the pair `U(a, z)`, `U(−a, ∓iz)` is not numerically satisfactory for `ℜa > 0`: the combination `U(a, z) − cU(−a, ∓iz)` of
12.2.19, a multiple of `U(a, −z)`, is `O(|z|^{−2ℜa})` relative to its terms. -/
theorem not_numSat_boundary {a : ℂ} (ha : 0 < a.re) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ¬ NumSat (sectorInf (σ * (3 / 4 * π)) (σ * (3 / 4 * π))) (jetP (pcfU a)) (jetP fun z => pcfU (-a) (-σ * I * z)) := by
  have hπ := Real.pi_pos
  have hσ' : (σ : ℂ) = 1 ∨ (σ : ℂ) = -1 := by rcases hσ with rfl | rfl <;> simp
  have hs : (σ : ℂ) ^ 2 = 1 := by rcases hσ' with h | h <;> rw [h] <;> norm_num
  have hsr : σ ^ 2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hG : Gamma (1 / 2 + a) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by rw [add_re]; norm_num; linarith)
  set k : ℂ := √(2 * π) / Gamma (1 / 2 + a) * cexp (-σ * (π * (a / 2 - 1 / 4) * I)) with hk
  have hk0 : k ≠ 0 := mul_ne_zero (div_ne_zero (ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne') hG) (Complex.exp_ne_zero _)
  set κ : ℂ := -σ * I * cexp (-σ * (π * a * I)) with hκ
  have hrel (z : ℂ) : pcfU a z + -k * pcfU (-a) (-σ * I * z) = κ * pcfU a (-1 * z) := by
    have h := dlmf_12_2_19 a z (σ := -σ) (by rcases hσ' with h | h <;> rw [h]; exacts [Or.inr rfl, Or.inl (neg_neg 1)])
    rw [neg_one_mul]; linear_combination h
  set L := sectorInf (σ * (3 / 4 * π)) (σ * (3 / 4 * π)) with hL
  have : L.NeBot := by
    have : Tendsto (fun x : ℝ => (x : ℂ) + ((σ * (3 / 4 * π) : ℝ) : ℂ) * I) atTop L :=
      tendsto_inf.2 ⟨tendsto_comap_iff.2 (tendsto_id.congr fun x => by simp), tendsto_principal.2 (Eventually.of_forall fun x => by simp)⟩
    exact this.neBot
  intro hN
  obtain ⟨c, hc, he⟩ := hN 1 (-k) (Or.inl one_ne_zero)
  -- the jets of `U(a, −z)` and `U(−a, ∓iz)`
  have hc1 : (-1 : ℂ) = cexp (((-(σ * π) : ℝ) : ℂ) * I) := by rw [← (exp_sigma hσ').1]; congr 1; push_cast; ring
  have hc2 : -(σ : ℂ) * I = cexp (((-(σ * (π / 2)) : ℝ) : ℂ) * I) := by rw [← (exp_sigma hσ').2.1]; congr 1; push_cast; ring
  have t1 := (tendsto_dirU a (δ := π / 4) (by positivity)).comp ((tendsto_shift_logSector atTop (σ * (3 / 4 * π)) (σ * (3 / 4 * π)) (-(σ * π))).mono_right
      (show _ ≤ sectorInf (-(3 / 4 * π - π / 4)) (3 / 4 * π - π / 4) from inf_le_inf_left _ (principal_mono.2 fun w hw => by
        rcases hσ with rfl | rfl <;> exact ⟨by linarith [hw.1], by linarith [hw.2]⟩)))
  have t2 := (tendsto_pcfUN (-a) (δ := π / 4) (by positivity)).comp ((tendsto_shift_logSector atTop (σ * (3 / 4 * π)) (σ * (3 / 4 * π)) (-(σ * (π / 2)))).mono_right
      (show _ ≤ sectorInf (-(3 / 4 * π - π / 4)) (3 / 4 * π - π / 4) from inf_le_inf_left _ (principal_mono.2 fun w hw => by
        rcases hσ with rfl | rfl <;> exact ⟨by linarith [hw.1], by linarith [hw.2]⟩)))
  have b1 := t1.norm.eventually_le_const (show ‖((1, -1) : ℂ × ℂ)‖ < 2 by simp [Prod.norm_mk])
  have b2 := t2.norm.eventually_const_le (show (1 / 2 : ℝ) < ‖(1 : ℂ)‖ by norm_num)
  set K₁ := Real.exp ((3 / 4 * π + π) * |a.im|)
  -- the size of the scale factors on the ray
  have hsize (b : ℂ) (s : ℝ) {w : ℂ} (hw : w.im = σ * (3 / 4 * π)) (hq : (cexp (w + s * I) ^ 2).re = 0) :
      ‖cexp (-(1 / 4 * cexp (w + s * I) ^ 2)) * cexp (-((b + 1 / 2) * (w + s * I)))‖ = Real.exp (-((b.re + 1 / 2) * w.re) + b.im * (σ * (3 / 4 * π) + s)) := by
    rw [norm_mul, norm_exp, norm_exp, ← Real.exp_add]; congr 1
    rw [neg_re, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul, hq, neg_re, mul_re]
    simp [hw]; ring
  have hsq0 (s : ℝ) (hs2 : s = -(σ * π) ∨ s = -(σ * (π / 2))) {w : ℂ} (hw : w.im = σ * (3 / 4 * π)) : (cexp (w + s * I) ^ 2).re = 0 := by
    have him : (((2 : ℕ) : ℂ) * (w + s * I)).im = 2 * (σ * (3 / 4 * π) + s) := by simp [hw]
    rw [← Complex.exp_natCast_mul, exp_re, him]
    have : Real.cos (2 * (σ * (3 / 4 * π) + s)) = 0 := by
      rcases hs2 with rfl | rfl <;> rcases hσ with rfl | rfl
      · rw [show 2 * (1 * (3 / 4 * π) + -(1 * π)) = -(π / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
      · rw [show 2 * (-1 * (3 / 4 * π) + -(-1 * π)) = π / 2 by ring, Real.cos_pi_div_two]
      · rw [show 2 * (1 * (3 / 4 * π) + -(1 * (π / 2))) = π / 2 by ring, Real.cos_pi_div_two]
      · rw [show 2 * (-1 * (3 / 4 * π) + -(-1 * (π / 2))) = -(π / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
    rw [this, mul_zero]
  set A₁ := ‖κ‖ * 2 * Real.exp (a.im * (σ * (3 / 4 * π) + -(σ * π))) with hA₁
  set A₂ := c * ‖k‖ * (1 / 2) * Real.exp ((-a).im * (σ * (3 / 4 * π) + -(σ * (π / 2)))) with hA₂
  have hA₂0 : 0 < A₂ := by have := norm_pos_iff.2 hk0; positivity
  -- `A₂|z|^{ℜa−½} ≤ A₁|z|^{−ℜa−½}`
  have key : ∀ᶠ w in L, A₂ ≤ A₁ * Real.exp (-(2 * a.re) * w.re) := by
    filter_upwards [he, b1, b2, sectorInf_eventually (σ * (3 / 4 * π)) (σ * (3 / 4 * π)) 0] with w h1 h2 h3 h4
    have hw : w.im = σ * (3 / 4 * π) := le_antisymm h4.2.2 h4.2.1
    have hd1 : Differentiable ℂ (pcfU a) := (dlmf_12_2_i_entire a 0 0).1.1
    have hd2 : Differentiable ℂ (pcfU (-a)) := (dlmf_12_2_i_entire (-a) 0 0).1.1
    have hd3 : Differentiable ℂ fun z => pcfU (-a) (-σ * I * z) := hd2.comp (by fun_prop)
    have hj : (1 : ℂ) • jetP (pcfU a) w + -k • jetP (fun z => pcfU (-a) (-σ * I * z)) w = κ • jetP (fun z => pcfU a (-1 * z)) w := by
      have e1 := hrel (cexp w)
      have e2 := (((hd1 (cexp w)).hasDerivAt.add ((hd3 (cexp w)).hasDerivAt.const_mul (-k))).congr_of_eventuallyEq (Eventually.of_forall fun z => (hrel z).symm)).unique
        (((hd1.comp (by fun_prop : Differentiable ℂ fun z : ℂ => -1 * z)) (cexp w)).hasDerivAt.const_mul κ)
      ext
      · simpa [jetP] using e1
      · simp only [jetP, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        simp only [Function.comp_def] at e2
        linear_combination (2 * cexp (-w)) * e2
    rw [hj] at h1
    -- upper bound
    have u1 : ‖κ • jetP (fun z => pcfU a (-1 * z)) w‖ ≤ A₁ * Real.exp (-((a.re + 1 / 2) * w.re)) := by
      have hn (p q : ℂ) : ‖((p, (-1) ^ 2 * q) : ℂ × ℂ)‖ = ‖((p, q) : ℂ × ℂ)‖ := by norm_num
      rw [norm_smul, jetP_comp_mul (f := pcfU a) hc1, hn, jetP_pcfU, norm_smul, hsize a _ hw (hsq0 _ (Or.inl rfl) hw), Real.exp_add]
      simp only [Function.comp_apply] at h2
      calc _ ≤ ‖κ‖ * (Real.exp (-((a.re + 1 / 2) * w.re)) * Real.exp (a.im * (σ * (3 / 4 * π) + -(σ * π))) * 2) := by gcongr
        _ = _ := by rw [hA₁]; ring
    -- lower bound
    have u2 : A₂ * Real.exp (-(((-a).re + 1 / 2) * w.re)) ≤ c * (‖(1 : ℂ) • jetP (pcfU a) w‖ + ‖-k • jetP (fun z => pcfU (-a) (-σ * I * z)) w‖) := by
      have g1 : ‖pcfU (-a) (-σ * I * cexp w)‖ ≤ ‖jetP (fun z => pcfU (-a) (-σ * I * z)) w‖ := norm_fst_le (jetP (fun z => pcfU (-a) (-σ * I * z)) w)
      have g2 : pcfU (-a) (-σ * I * cexp w) = pcfU (-a) (cexp (w + ((-(σ * (π / 2)) : ℝ) : ℂ) * I)) := by rw [Complex.exp_add, ← hc2]; congr 1; ring
      rw [g2, pcfU_eq_pcfUN, norm_mul, hsize (-a) _ hw (hsq0 _ (Or.inr rfl) hw), Real.exp_add] at g1
      simp only [Function.comp_apply] at h3
      rw [norm_smul (-k), norm_neg]
      calc _ = c * (‖k‖ * (Real.exp (-(((-a).re + 1 / 2) * w.re)) * Real.exp ((-a).im * (σ * (3 / 4 * π) + -(σ * (π / 2)))) * (1 / 2))) := by rw [hA₂]; ring
        _ ≤ c * (‖k‖ * ‖jetP (fun z => pcfU (-a) (-σ * I * z)) w‖) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_trans ?_ g1) (norm_nonneg _)) hc.le
          exact mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hc.le
    have h5 := u2.trans (h1.trans u1)
    have hp := Real.exp_pos (-(((-a).re + 1 / 2) * w.re))
    refine le_of_mul_le_mul_right (h5.trans_eq ?_) hp
    rw [mul_assoc A₁, ← Real.exp_add, show -(2 * a.re) * w.re + -(((-a).re + 1 / 2) * w.re) = -((a.re + 1 / 2) * w.re) by rw [neg_re]; ring]
  have hlim : Tendsto (fun w : ℂ => A₁ * Real.exp (-(2 * a.re) * w.re)) L (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => A₁ * Real.exp (-(2 * a.re) * x)) atTop (𝓝 (A₁ * 0)) :=
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))).const_mul A₁
    rw [mul_zero] at h
    exact h.comp (tendsto_comap.mono_left inf_le_left)
  exact absurd (ge_of_tendsto hlim key) (not_le.2 hA₂0)

end Azurite.DLMF
