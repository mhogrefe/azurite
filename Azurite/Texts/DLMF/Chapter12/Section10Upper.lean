/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section10Series

@[expose] public section

/-!
# DLMF §12.10: `U` and `Γ(½ + ½μ²)V ∓ iU` in the closed upper half of the `t`-plane

With `a = −½μ²`, `z = μt√2`, `u = μ²`, `q = t² − 1`, principal values, `g = g(μ)`:

* `pcfN0 = q^{¼}e^{uξ}U/g`, `pcfNp = q^{¼}e^{−uξ}(ΓV − iU)/(2g)`, `pcfNm = −iq^{¼}e^{uξ}(ΓV + iU)/(2g)`, and the corresponding functions for the derivatives, `pcfN0D`, `pcfNpD`,
  `pcfNmD`.
* By 12.2.20, `ΓV ∓ iU` is a multiple of `U(½μ², ∓iz)`, and the constants fit exactly (`gamma_mul_gbar`): `pcfNp`, `pcfNm` are the normalized functions of
  `Section10Series` for `c = −1` at `∓it` (`pcfNp_eq`, `pcfNm_eq`).
* So `pcfN0 ~ ∑Qₛ(p)u^{−s}`, `pcfNp ~ ∑(−1)ˢQₛ(p)u^{−s}`, `pcfNm ~ ∑Qₛ(p)u^{−s}`, `p = t/q^{½}`, each uniformly in its region (`exists_pcfN0_bound`, `exists_pcfNp_bound`,
  `exists_pcfNm_bound`).
-/

open Complex Set Filter Topology Polynomial
open scoped Real

namespace Azurite.DLMF

/-! ### Constants -/

/-- **`h(μ)`** of DLMF 12.10.15. -/
noncomputable def pcfh (μ : ℝ) : ℝ := 2 ^ (-(1 / 4 * μ ^ 2) - 1 / 4) * Real.exp (-(1 / 4 * μ ^ 2)) * μ ^ (1 / 2 * μ ^ 2 - 1 / 2)
/-- **`g(μ)`** of DLMF 12.10.3–12.10.14, in closed form: `½h(μ)(1 + Γ(½ + ½μ²)/(√(2π)e^{−½μ²}(½μ²)^{½μ²}))`. -/
noncomputable def pcfg (μ : ℝ) : ℝ := pcfh μ * ((1 + pcfGr μ) / 2)
/-- **`ḡ(μ)`** of DLMF 12.10.25–12.10.28, in closed form. -/
noncomputable def pcfgb (μ : ℝ) : ℝ := 1 / (μ * √2 * pcfh μ) * ((1 + (pcfGr μ)⁻¹) / 2)

theorem pcfh_pos {μ : ℝ} (hμ : 0 < μ) : 0 < pcfh μ := by unfold pcfh; positivity
theorem pcfg_pos {μ : ℝ} (hμ : 0 < μ) : 0 < pcfg μ := by have := pcfGr_pos hμ; have := pcfh_pos hμ; unfold pcfg; positivity
theorem pcfgb_pos {μ : ℝ} (hμ : 0 < μ) : 0 < pcfgb μ := by have := pcfGr_pos hμ; have := pcfh_pos hμ; unfold pcfgb; positivity

theorem lgH_one {μ : ℝ} (hμ : 0 < μ) : lgH 1 μ = pcfh μ := by
  have hl : Real.log (μ * √2) = Real.log μ + Real.log 2 / 2 := by rw [Real.log_mul hμ.ne' (by positivity), Real.log_sqrt two_pos.le]
  rw [pcfh, Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos hμ, ← Real.exp_add, ← Real.exp_add, lgH, hl]; push_cast; congr 1; ring

theorem lgH_neg_one {μ : ℝ} (hμ : 0 < μ) : lgH (-1) μ = (1 / (μ * √2 * pcfh μ) : ℝ) := by
  have h : lgH (-1) μ * (((μ * √2 : ℝ) : ℂ) * lgH 1 μ) = 1 := by
    have e : ((μ * √2 : ℝ) : ℂ) = cexp (Real.log (μ * √2)) := by rw [← ofReal_exp, Real.exp_log (by positivity)]
    rw [e, lgH, lgH, ← Complex.exp_add, ← Complex.exp_add,
      show (-1 * (μ : ℂ) ^ 2 / 2 - 1 / 2) * Real.log (μ * √2) - μ ^ 2 * (-1 / 4 + -1 / 2 * Real.log 2) + (Real.log (μ * √2) + ((1 * (μ : ℂ) ^ 2 / 2 - 1 / 2) * Real.log (μ * √2) - μ ^ 2 * (1 / 4 + 1 / 2 * Real.log 2))) = 0 by ring,
      Complex.exp_zero]
  rw [lgH_one hμ, ← ofReal_mul] at h
  have h0 : ((μ * √2 * pcfh μ : ℝ) : ℂ) ≠ 0 := by have := pcfh_pos hμ; exact ofReal_ne_zero.2 (by positivity)
  rw [ofReal_div, ofReal_one]; exact eq_div_of_mul_eq h0 h

theorem lgH_mul_lgG {μ : ℝ} (hμ : 0 < μ) : lgH 1 μ * pcfgr 1 μ = pcfg μ ∧ lgH (-1) μ * pcfgr (-1) μ = pcfgb μ := by
  rw [lgH_one hμ, lgH_neg_one hμ, lgG_one, lgG_neg_one, pcfg, pcfgb]; push_cast; exact ⟨rfl, rfl⟩

/-- `Γ(½ + ½μ²)ḡ(μ) = √(2π)g(μ)`. -/
theorem gamma_mul_gbar {μ : ℝ} (hμ : 0 < μ) : Real.Gamma (1 / 2 + μ ^ 2 / 2) * pcfgb μ = √(2 * π) * pcfg μ := by
  have hG := pcfGr_pos hμ
  have hh := pcfh_pos hμ
  have hs : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  set E := Real.exp (-(μ ^ 2 / 2)) * (μ ^ 2 / 2) ^ (μ ^ 2 / 2) with hE
  have hE0 : 0 < E := by positivity
  have e1 : Real.Gamma (1 / 2 + μ ^ 2 / 2) = √(2 * π) * E * pcfGr μ := by
    rw [pcfGr, hE]; field_simp
  have e2 : μ * √2 * pcfh μ ^ 2 = E := by
    have hs2 : √2 = Real.exp (Real.log 2 / 2) := by rw [← Real.log_sqrt two_pos.le, Real.exp_log (by positivity)]
    have hm : μ = Real.exp (Real.log μ) := (Real.exp_log hμ).symm
    rw [hE, pcfh, Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos hμ, Real.rpow_def_of_pos (by positivity), Real.log_div (by positivity) two_ne_zero, Real.log_pow, hs2]
    nth_rw 1 [hm]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  rw [e1, pcfg, pcfgb, ← e2]
  field_simp
  ring

/-! ### The normalized functions -/

/-- `U`, `V` at `a = −½μ²`, `z = μt√2`, with the factor `Γ(½ + ½μ²)` for `V`. -/
noncomputable def pcfUμ (μ : ℝ) (t : ℂ) : ℂ := pcfU (-(μ ^ 2 / 2)) (μ * (√2 : ℝ) * t)
noncomputable def pcfVμ (μ : ℝ) (t : ℂ) : ℂ := Real.Gamma (1 / 2 + μ ^ 2 / 2) * pcfV (-(μ ^ 2 / 2)) (μ * (√2 : ℝ) * t)
/-- `U′`, `ΓV′` (derivatives with respect to `z`). -/
noncomputable def pcfUDμ (μ : ℝ) (t : ℂ) : ℂ := pcfUD (-(μ ^ 2 / 2)) (μ * (√2 : ℝ) * t)
noncomputable def pcfVDμ (μ : ℝ) (t : ℂ) : ℂ := Real.Gamma (1 / 2 + μ ^ 2 / 2) * pcfVD (-(μ ^ 2 / 2)) (μ * (√2 : ℝ) * t)

noncomputable def pcfN0 (μ : ℝ) (t : ℂ) : ℂ := lgρ 1 t * cexp (((μ ^ 2 : ℝ) : ℂ) * lgξ 1 t) * pcfUμ μ t / pcfg μ
noncomputable def pcfNp (μ : ℝ) (t : ℂ) : ℂ := lgρ 1 t * cexp (-(((μ ^ 2 : ℝ) : ℂ) * lgξ 1 t)) * (pcfVμ μ t - I * pcfUμ μ t) / (2 * pcfg μ)
noncomputable def pcfNm (μ : ℝ) (t : ℂ) : ℂ := -I * (lgρ 1 t * cexp (((μ ^ 2 : ℝ) : ℂ) * lgξ 1 t) * (pcfVμ μ t + I * pcfUμ μ t) / (2 * pcfg μ))
noncomputable def pcfN0D (μ : ℝ) (t : ℂ) : ℂ := -((√2 : ℝ) / μ * cexp (((μ ^ 2 : ℝ) : ℂ) * lgξ 1 t) * pcfUDμ μ t / (lgρ 1 t * pcfg μ))
noncomputable def pcfNpD (μ : ℝ) (t : ℂ) : ℂ := (√2 : ℝ) / μ * cexp (-(((μ ^ 2 : ℝ) : ℂ) * lgξ 1 t)) * (pcfVDμ μ t - I * pcfUDμ μ t) / (lgρ 1 t * (2 * pcfg μ))
noncomputable def pcfNmD (μ : ℝ) (t : ℂ) : ℂ := I * ((√2 : ℝ) / μ * cexp (((μ ^ 2 : ℝ) : ℂ) * lgξ 1 t) * (pcfVDμ μ t + I * pcfUDμ μ t) / (lgρ 1 t * (2 * pcfg μ)))

theorem pcfLG_one (μ : ℝ) (t : ℂ) : pcfLG 1 μ t = pcfUμ μ t ∧ pcfLGD 1 μ t = μ * (√2 : ℝ) * pcfUDμ μ t := by
  rw [pcfLG, pcfLGD, pcfUμ, pcfUDμ, one_mul]; exact ⟨rfl, rfl⟩

theorem pcfN0_eq {μ : ℝ} (hμ : 0 < μ) (t : ℂ) : pcfN0 μ t = lgY 1 (μ ^ 2) (pcfLG 1 μ) t / (lgH 1 μ * pcfgr 1 μ) ∧
    pcfN0D μ t = lgX 1 (μ ^ 2) (pcfLGD 1 μ) t / (lgH 1 μ * pcfgr 1 μ) := by
  have hμc : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ.ne'
  have hg : (pcfg μ : ℂ) ≠ 0 := ofReal_ne_zero.2 (pcfg_pos hμ).ne'
  rw [(lgH_mul_lgG hμ).1, pcfN0, pcfN0D, lgY, lgX, (pcfLG_one μ t).1, (pcfLG_one μ t).2]
  refine ⟨rfl, ?_⟩
  rcases eq_or_ne (lgρ 1 t) 0 with h | h
  · simp [h]
  · push_cast; field_simp

/-- 12.2.20 for `ΓV ± iU` and the derivatives, `σ = ±1`. -/
theorem pcfV_add_mul_I {μ : ℝ} (hμ : 0 < μ) (t : ℂ) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) :
    (pcfVμ μ t + σ * I * pcfUμ μ t) / (2 * pcfg μ) = cexp (σ * (π * (μ ^ 2 + 1) / 4 * I)) * pcfLG (-1) μ (σ * I * t) / pcfgb μ ∧
    μ * (√2 : ℝ) * (pcfVDμ μ t + σ * I * pcfUDμ μ t) / (2 * pcfg μ) = cexp (σ * (π * (μ ^ 2 + 1) / 4 * I)) * (σ * I * pcfLGD (-1) μ (σ * I * t)) / pcfgb μ := by
  have hg : (pcfg μ : ℂ) ≠ 0 := ofReal_ne_zero.2 (pcfg_pos hμ).ne'
  have hgb : (pcfgb μ : ℂ) ≠ 0 := ofReal_ne_zero.2 (pcfgb_pos hμ).ne'
  have hΓ := Real.Gamma_pos_of_pos (show 0 < 1 / 2 + μ ^ 2 / 2 by positivity)
  have hΓc : ((Real.Gamma (1 / 2 + μ ^ 2 / 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hΓ.ne'
  have hb := congrArg (fun x : ℝ => (x : ℂ)) (gamma_mul_gbar hμ)
  push_cast at hb
  have eΓ : Gamma (1 / 2 - -((μ : ℂ) ^ 2 / 2)) = (Real.Gamma (1 / 2 + μ ^ 2 / 2) : ℝ) := by rw [← Complex.Gamma_ofReal]; congr 1; push_cast; ring
  have hss : ((√(2 / π) : ℝ) : ℂ) * (√(2 * π) : ℝ) = 2 := by
    rw [← ofReal_mul, ← Real.sqrt_mul (by positivity), show 2 / π * (2 * π) = 2 ^ 2 by field_simp, Real.sqrt_sq two_pos.le]; norm_num
  have hs : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have eE : cexp (-σ * (π * (-((μ : ℂ) ^ 2 / 2) / 2 - 1 / 4) * I)) = cexp (σ * (π * (μ ^ 2 + 1) / 4 * I)) := by congr 1; ring
  -- the relation as an identity of functions of `z`
  have hf (z : ℂ) : Real.Gamma (1 / 2 + μ ^ 2 / 2) * pcfV (-(μ ^ 2 / 2)) z + σ * I * pcfU (-(μ ^ 2 / 2)) z =
      Real.Gamma (1 / 2 + μ ^ 2 / 2) * √(2 / π) * cexp (σ * (π * (μ ^ 2 + 1) / 4 * I)) * pcfU (μ ^ 2 / 2) (σ * I * z) := by
    rw [dlmf_12_2_20 (-((μ : ℂ) ^ 2 / 2)) z hσ, eΓ, eE, neg_neg]; field_simp; ring
  have hfd (z : ℂ) : Real.Gamma (1 / 2 + μ ^ 2 / 2) * pcfVD (-(μ ^ 2 / 2)) z + σ * I * pcfUD (-(μ ^ 2 / 2)) z =
      Real.Gamma (1 / 2 + μ ^ 2 / 2) * √(2 / π) * cexp (σ * (π * (μ ^ 2 + 1) / 4 * I)) * (σ * I * pcfUD (μ ^ 2 / 2) (σ * I * z)) := by
    have h1 := ((isPCFOn_pcfV (-((μ : ℂ) ^ 2 / 2)) z (mem_univ _)).1.const_mul ((Real.Gamma (1 / 2 + μ ^ 2 / 2) : ℝ) : ℂ)).add
      ((isPCFOn_pcfU (-((μ : ℂ) ^ 2 / 2)) z (mem_univ _)).1.const_mul (σ * I))
    have hm : HasDerivAt (fun z : ℂ => σ * I * z) (σ * I) z := by simpa using (hasDerivAt_id z).const_mul (σ * I)
    have h2 := (((isPCFOn_pcfU ((μ : ℂ) ^ 2 / 2) (σ * I * z) (mem_univ _)).1.comp z hm).const_mul
      (Real.Gamma (1 / 2 + μ ^ 2 / 2) * √(2 / π) * cexp (σ * (π * (μ ^ 2 + 1) / 4 * I)) : ℂ))
    rw [h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall hf))]; ring
  have harg : pcfLG (-1) μ (σ * I * t) = pcfU (μ ^ 2 / 2) (σ * I * (μ * (√2 : ℝ) * t)) ∧ pcfLGD (-1) μ (σ * I * t) = μ * (√2 : ℝ) * pcfUD (μ ^ 2 / 2) (σ * I * (μ * (√2 : ℝ) * t)) := by
    rw [pcfLG, pcfLGD, show -(-1 * (μ : ℂ) ^ 2 / 2) = μ ^ 2 / 2 by ring, show (μ : ℂ) * (√2 : ℝ) * (σ * I * t) = σ * I * (μ * (√2 : ℝ) * t) by ring]; exact ⟨rfl, rfl⟩
  constructor
  · rw [harg.1, pcfVμ, pcfUμ, hf, div_eq_div_iff (mul_ne_zero two_ne_zero hg) hgb]
    linear_combination (√(2 / π) * cexp (σ * (π * (μ ^ 2 + 1) / 4 * I)) * pcfU (μ ^ 2 / 2) (σ * I * (μ * (√2 : ℝ) * t))) * hb +
      (cexp (σ * (π * (μ ^ 2 + 1) / 4 * I)) * pcfU (μ ^ 2 / 2) (σ * I * (μ * (√2 : ℝ) * t)) * pcfg μ) * hss
  · rw [harg.2, pcfVDμ, pcfUDμ, hfd, div_eq_div_iff (mul_ne_zero two_ne_zero hg) hgb]
    linear_combination (μ * (√2 : ℝ) * √(2 / π) * cexp (σ * (π * (μ ^ 2 + 1) / 4 * I)) * (σ * I * pcfUD (μ ^ 2 / 2) (σ * I * (μ * (√2 : ℝ) * t)))) * hb +
      (μ * (√2 : ℝ) * cexp (σ * (π * (μ ^ 2 + 1) / 4 * I)) * (σ * I * pcfUD (μ ^ 2 / 2) (σ * I * (μ * (√2 : ℝ) * t))) * pcfg μ) * hss

/-! ### Branches -/

/-- `ℑt ≥ 0` and `ln(1 − t²) = ln(t² − 1) − πi`. -/
def LGUp (t : ℂ) : Prop := 0 ≤ t.im ∧ (0 < (lgq 1 t).im ∨ (lgq 1 t).im = 0 ∧ (lgq 1 t).re < 0)

theorem lgUp_of_quadrant {t : ℂ} (h1 : 0 < t.im) (h2 : 0 < t.re) : LGUp t :=
  ⟨h1.le, Or.inl (by simp only [lgq, sub_im, one_im, sub_zero, sq, mul_im]; positivity)⟩

theorem lgUp_of_real {x : ℝ} (hx : |x| < 1) : LGUp x := by
  refine ⟨by simp, Or.inr ?_⟩
  have e : lgq 1 (x : ℂ) = ((x ^ 2 - 1 : ℝ) : ℂ) := by rw [lgq]; push_cast; rfl
  have h : x ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  rw [e, ofReal_im, ofReal_re]; exact ⟨rfl, by linarith⟩

section
variable {t : ℂ} (h : LGUp t)
include h

theorem LGUp.log_neg : log (-lgq 1 t) = log (lgq 1 t) - π * I := by
  have h1 := (arg_neg_eq_arg_sub_pi_iff (x := lgq 1 t)).2 h.2
  rw [log, log, norm_neg, h1]; push_cast; ring

theorem LGUp.q_ne : lgq 1 t ≠ 0 := fun h0 => by have := h.2; rw [h0] at this; simp at this

theorem LGUp.r_im : 0 < (lgr 1 t).im := by
  have hπ := Real.pi_pos
  rw [lgr, cpow_def_of_ne_zero h.q_ne, exp_im]
  refine mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
  all_goals rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, im_mul_ofReal, log_im]
  · have : 0 < arg (lgq 1 t) := by
      rcases h.2 with h1 | ⟨h1, h2⟩
      · exact lt_of_le_of_ne (arg_nonneg_iff.2 h1.le) fun h0 => by
          have := (arg_eq_zero_iff.1 h0.symm).2; linarith
      · rw [arg_eq_pi_iff.2 ⟨h2, h1⟩]; exact hπ
    linarith
  · have := arg_le_pi (lgq 1 t); linarith

omit h in
theorem lgUp_q (σ : ℂ) (hσ : σ = 1 ∨ σ = -1) : lgq (-1) (σ * I * t) = -lgq 1 t := by
  have hs : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [lgq, lgq]; linear_combination (I ^ 2 * t ^ 2) * hs + t ^ 2 * I_sq

theorem LGUp.r (σ : ℂ) (hσ : σ = 1 ∨ σ = -1) : lgr (-1) (σ * I * t) = -I * lgr 1 t ∧ lgρ (-1) (σ * I * t) = cexp (-(π / 4 * I)) * lgρ 1 t := by
  have h0 := h.q_ne
  have e : -I = cexp (-(π / 2 * I)) := by rw [Complex.exp_neg, exp_pi_div_two_mul_I, inv_I]
  rw [lgr, lgr, lgρ, lgρ, lgUp_q σ hσ, cpow_def_of_ne_zero (neg_ne_zero.2 h0), cpow_def_of_ne_zero (neg_ne_zero.2 h0), cpow_def_of_ne_zero h0, cpow_def_of_ne_zero h0, h.log_neg, e,
    ← Complex.exp_add, ← Complex.exp_add]
  constructor <;> congr 1 <;> ring

theorem LGUp.add_im : 0 < (t + lgr 1 t).im := by rw [Complex.add_im]; have := h.r_im; have := h.1; linarith

theorem LGUp.ξ_neg : lgξ (-1) (-1 * I * t) = -lgξ 1 t - π / 4 * I := by
  have hπ := Real.pi_pos
  have h2 := h.add_im
  have h0 : t + lgr 1 t ≠ 0 := fun h0 => by rw [h0] at h2; simp at h2
  have ha1 : 0 < arg (t + lgr 1 t) := lt_of_le_of_ne (arg_nonneg_iff.2 h2.le) fun h0 => by have := (arg_eq_zero_iff.1 h0.symm).2; linarith
  have ha2 := arg_le_pi (t + lgr 1 t)
  have e : -I = cexp (-(π / 2 * I)) := by rw [Complex.exp_neg, exp_pi_div_two_mul_I, inv_I]
  have hl : log (-I * (t + lgr 1 t)) = log (t + lgr 1 t) - π / 2 * I := by
    have him : (log (t + lgr 1 t) - π / 2 * I).im = arg (t + lgr 1 t) - π / 2 := by
      rw [sub_im, log_im, show (π / 2 * I : ℂ) = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, re_ofReal_mul_I_im]
    nth_rw 1 [← Complex.exp_log h0]
    rw [e, ← Complex.exp_add, show -(π / 2 * I) + log (t + lgr 1 t) = log (t + lgr 1 t) - π / 2 * I by ring, Complex.log_exp] <;> rw [him] <;> linarith
  rw [lgξ, (h.r (-1) (Or.inr rfl)).1, show -1 * I * t + -I * lgr 1 t = -I * (t + lgr 1 t) by ring, hl, lgξ]
  linear_combination (1 / 2 * t * lgr 1 t) * I_sq
where re_ofReal_mul_I_im (x : ℝ) : ((x : ℂ) * I).im = x := by simp

theorem LGUp.ξ_pos : lgξ (-1) (1 * I * t) = lgξ 1 t + π / 4 * I := by
  have hπ := Real.pi_pos
  have h2 := h.add_im
  have h0 : t + lgr 1 t ≠ 0 := fun h0 => by rw [h0] at h2; simp at h2
  have ha1 : 0 < arg (t + lgr 1 t) := lt_of_le_of_ne (arg_nonneg_iff.2 h2.le) fun h0 => by have := (arg_eq_zero_iff.1 h0.symm).2; linarith
  have ha2 := arg_le_pi (t + lgr 1 t)
  have hr := lgr_sq 1 t
  rw [lgq] at hr
  have e1 : 1 * I * t + -I * lgr 1 t = cexp (π / 2 * I - log (t + lgr 1 t)) := by
    rw [Complex.exp_sub, exp_pi_div_two_mul_I, Complex.exp_log h0, eq_div_iff h0]; linear_combination (-I) * hr
  have hl : log (1 * I * t + -I * lgr 1 t) = π / 2 * I - log (t + lgr 1 t) := by
    have him : (π / 2 * I - log (t + lgr 1 t)).im = π / 2 - arg (t + lgr 1 t) := by
      rw [sub_im, log_im, show (π / 2 * I : ℂ) = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring]; simp
    rw [e1, Complex.log_exp] <;> rw [him] <;> linarith
  rw [lgξ, (h.r 1 (Or.inl rfl)).1, hl, lgξ]
  linear_combination (-(1 / 2) * t * lgr 1 t) * I_sq

theorem LGUp.p (σ : ℂ) (hσ : σ = 1 ∨ σ = -1) : lgp (-1) (σ * I * t) = -σ * lgp 1 t := by
  have hr0 : lgr 1 t ≠ 0 := fun h0 => by have := h.r_im; rw [h0] at this; simp at this
  rw [lgp, lgp, (h.r σ hσ).1]
  have := I_ne_zero
  field_simp

end

/-! ### `pcfNp`, `pcfNm` as solutions for `c = −1` -/

theorem pcfNp_eq {μ : ℝ} (hμ : 0 < μ) {t : ℂ} (h : LGUp t) : pcfNp μ t = lgY (-1) (μ ^ 2) (pcfLG (-1) μ) (-1 * I * t) / (lgH (-1) μ * pcfgr (-1) μ) ∧
    pcfNpD μ t = lgX (-1) (μ ^ 2) (pcfLGD (-1) μ) (-1 * I * t) / (lgH (-1) μ * pcfgr (-1) μ) := by
  obtain ⟨k1, k2⟩ := pcfV_add_mul_I hμ t (σ := -1) (Or.inr rfl)
  have hμc : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ.ne'
  have hρ0 : lgρ 1 t ≠ 0 := fun h0 => h.q_ne (by rw [← lgr_sq, ← lgρ_sq, h0]; ring)
  have hs := sqrt_two_sq_c
  have hs0 := sqrt_two_ne_zero_c
  have hE2 : (cexp (-(π / 4 * I)))⁻¹ = I * cexp (-(π / 4 * I)) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [mul_left_comm, ← Complex.exp_add, show -(π / 4 * I) + -(π / 4 * I) = -(π / 2 * I) by ring, Complex.exp_neg, exp_pi_div_two_mul_I, mul_inv_cancel₀ I_ne_zero]
  have e1 : cexp (-1 * (π * (μ ^ 2 + 1) / 4 * I)) = cexp (-(((μ ^ 2 : ℝ) : ℂ) * (π / 4 * I))) * cexp (-(π / 4 * I)) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : cexp (((μ ^ 2 : ℝ) : ℂ) * (-lgξ 1 t - π / 4 * I)) = cexp (-(((μ ^ 2 : ℝ) : ℂ) * lgξ 1 t)) * cexp (-(((μ ^ 2 : ℝ) : ℂ) * (π / 4 * I))) := by rw [← Complex.exp_add]; congr 1; ring
  rw [(lgH_mul_lgG hμ).2, lgY, lgX, h.ξ_neg, (h.r (-1) (Or.inr rfl)).2, e2]
  rw [e1] at k1 k2
  constructor
  · rw [pcfNp, mul_div_assoc, show pcfVμ μ t - I * pcfUμ μ t = pcfVμ μ t + -1 * I * pcfUμ μ t by ring, k1]; ring
  · have k3 : pcfNpD μ t = cexp (-(((μ ^ 2 : ℝ) : ℂ) * lgξ 1 t)) / (lgρ 1 t * μ ^ 2) * (μ * (√2 : ℝ) * (pcfVDμ μ t + -1 * I * pcfUDμ μ t) / (2 * pcfg μ)) := by
      rw [pcfNpD, show pcfVDμ μ t - I * pcfUDμ μ t = pcfVDμ μ t + -1 * I * pcfUDμ μ t by ring]; field_simp
    rw [k3, k2]
    push_cast
    simp only [div_eq_mul_inv, mul_inv] at *
    simp only [hE2]
    ring

theorem pcfNm_eq {μ : ℝ} (hμ : 0 < μ) {t : ℂ} (h : LGUp t) : pcfNm μ t = lgY (-1) (μ ^ 2) (pcfLG (-1) μ) (1 * I * t) / (lgH (-1) μ * pcfgr (-1) μ) ∧
    pcfNmD μ t = lgX (-1) (μ ^ 2) (pcfLGD (-1) μ) (1 * I * t) / (lgH (-1) μ * pcfgr (-1) μ) := by
  obtain ⟨k1, k2⟩ := pcfV_add_mul_I hμ t (σ := 1) (Or.inl rfl)
  have hμc : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ.ne'
  have hρ0 : lgρ 1 t ≠ 0 := fun h0 => h.q_ne (by rw [← lgr_sq, ← lgρ_sq, h0]; ring)
  have hE2 : (cexp (-(π / 4 * I)))⁻¹ = cexp (π / 4 * I) := by rw [← Complex.exp_neg, neg_neg]
  have hE3 : -I * cexp (π / 4 * I) = cexp (-(π / 4 * I)) := by
    rw [show -I = cexp (-(π / 2 * I)) by rw [Complex.exp_neg, exp_pi_div_two_mul_I, inv_I], ← Complex.exp_add]; congr 1; ring
  have e1 : cexp (1 * (π * (μ ^ 2 + 1) / 4 * I)) = cexp (((μ ^ 2 : ℝ) : ℂ) * (π / 4 * I)) * cexp (π / 4 * I) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : cexp (((μ ^ 2 : ℝ) : ℂ) * (lgξ 1 t + π / 4 * I)) = cexp (((μ ^ 2 : ℝ) : ℂ) * lgξ 1 t) * cexp (((μ ^ 2 : ℝ) : ℂ) * (π / 4 * I)) := by rw [← Complex.exp_add]; congr 1; ring
  rw [(lgH_mul_lgG hμ).2, lgY, lgX, h.ξ_pos, (h.r 1 (Or.inl rfl)).2, e2]
  rw [e1] at k1 k2
  constructor
  · rw [pcfNm, mul_div_assoc (lgρ 1 t * _), show pcfVμ μ t + I * pcfUμ μ t = pcfVμ μ t + 1 * I * pcfUμ μ t by ring, k1, ← hE3]; ring
  · have k3 : pcfNmD μ t = I * (cexp (((μ ^ 2 : ℝ) : ℂ) * lgξ 1 t) / (lgρ 1 t * μ ^ 2)) * (μ * (√2 : ℝ) * (pcfVDμ μ t + 1 * I * pcfUDμ μ t) / (2 * pcfg μ)) := by
      rw [pcfNmD, show pcfVDμ μ t + I * pcfUDμ μ t = pcfVDμ μ t + 1 * I * pcfUDμ μ t by ring]; field_simp
    rw [k3, k2]
    push_cast
    simp only [div_eq_mul_inv, mul_inv] at *
    simp only [hE2]
    linear_combination (cexp (μ ^ 2 * lgξ 1 t) * (lgρ 1 t)⁻¹ * ((μ : ℂ) ^ 2)⁻¹ * cexp (μ ^ 2 * (π * 4⁻¹ * I)) * cexp (π * 4⁻¹ * I) * pcfLGD (-1) μ (1 * I * t) * (pcfgb μ : ℂ)⁻¹) * I_sq

/-! ### The admissible lines -/

theorem lgLine_neg {δ y x₁ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h0 : 0 ≤ x₁) (h1 : δ ^ 2 ≤ x₁ ^ 2 + (y - 1) ^ 2) (h2 : δ ^ 2 ≤ x₁ ^ 2 + (y + 1) ^ 2) (h3 : 0 < x₁ ∨ |y| < 1) :
    LGLine (-1) (δ ^ 2 / 2) y x₁ := fun x hx => by
  have hx0 : 0 ≤ x := h0.trans hx
  have hre : (lgq (-1) ((x : ℂ) + y * I)).re = 1 + x ^ 2 - y ^ 2 := by simp [lgq, sq]; ring
  have him : (lgq (-1) ((x : ℂ) + y * I)).im = 2 * x * y := by simp [lgq, sq]; ring
  have hslit : lgq (-1) ((x : ℂ) + y * I) ∈ slitPlane := by
    rw [mem_slitPlane_iff, hre, him]
    rcases eq_or_ne y 0 with rfl | hy
    · left; nlinarith [sq_nonneg x]
    · rcases h3 with h3 | h3
      · right; have : 0 < x := h3.trans_le hx; positivity
      · left; have : y ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
        nlinarith [sq_nonneg x]
  refine ⟨hslit, ?_, ?_⟩
  · rw [Complex.add_re]; have := lgr_re_pos hslit
    have e : ((x : ℂ) + y * I).re = x := by simp
    rw [e]; linarith
  · have hxx : x₁ ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h0 hx 2
    have hd2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
    have k (c : ℝ) (hc : δ ^ 2 ≤ x₁ ^ 2 + c ^ 2) : δ ^ 2 / 2 * (1 + x ^ 2) ≤ x ^ 2 + c ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg c]
    have hn : ‖lgq (-1) ((x : ℂ) + y * I)‖ ^ 2 = (x ^ 2 + (y - 1) ^ 2) * (x ^ 2 + (y + 1) ^ 2) := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (norm_nonneg _))
    rw [hn, sq]
    exact mul_le_mul (k _ h1) (k _ h2) (by positivity) (by positivity)

theorem lgLine_strip {δ y : ℝ} (hδ : 0 < δ) (hy : |y| ≤ 1 - δ) (x₁ : ℝ) : LGLine (-1) δ y x₁ := fun x _ => by
  have hre : (lgq (-1) ((x : ℂ) + y * I)).re = 1 + x ^ 2 - y ^ 2 := by simp [lgq, sq]; ring
  have hy2 : y ^ 2 ≤ (1 - δ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
  have hδ1 : δ ≤ 1 := by linarith [abs_nonneg y]
  have h1 : δ * (1 + x ^ 2) ≤ 1 + x ^ 2 - y ^ 2 := by nlinarith [sq_nonneg x]
  have h2 : 0 < δ * (1 + x ^ 2) := by positivity
  have hslit : lgq (-1) ((x : ℂ) + y * I) ∈ slitPlane := Or.inl (by rw [hre]; linarith)
  refine ⟨hslit, ?_, by rw [← hre] at h1; exact h1.trans (re_le_norm _)⟩
  have hr := lgr_re_pos hslit
  have e : ((x : ℂ) + y * I).re = x := by simp
  rcases le_or_gt 0 x with h | h
  · rw [Complex.add_re, e]; linarith
  · -- `(r + T)(r − T) = 1`
    have h3 : 0 < (lgr (-1) (x + y * I) - ((x : ℂ) + y * I)).re := by rw [Complex.sub_re, e]; linarith
    have h4 : ((x : ℂ) + y * I + lgr (-1) (x + y * I)) = (lgr (-1) (x + y * I) - ((x : ℂ) + y * I))⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      have := lgr_sq (-1) ((x : ℂ) + y * I); rw [lgq] at this; linear_combination this
    rw [h4, Complex.inv_re]
    have : lgr (-1) (x + y * I) - ((x : ℂ) + y * I) ≠ 0 := fun h0 => by rw [h0] at h3; simp at h3
    exact div_pos h3 (Complex.normSq_pos.2 this)

theorem lgLine_pos {δ y x₁ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : 1 + δ ≤ x₁ ∨ 0 < x₁ ∧ δ ≤ |y|) : LGLine 1 (δ / 3) y x₁ := fun x hx => by
  have hx0 : 0 < x := by rcases h with h | h; exacts [by linarith, h.1.trans_le hx]
  have hre : (lgq 1 ((x : ℂ) + y * I)).re = x ^ 2 - y ^ 2 - 1 := by simp [lgq, sq]
  have him : (lgq 1 ((x : ℂ) + y * I)).im = 2 * x * y := by simp [lgq, sq]; ring
  have hslit : lgq 1 ((x : ℂ) + y * I) ∈ slitPlane := by
    rw [mem_slitPlane_iff, hre, him]
    rcases eq_or_ne y 0 with rfl | hy
    · left
      rcases h with h | h
      · nlinarith
      · rw [abs_zero] at h; linarith [h.2]
    · right; positivity
  refine ⟨hslit, ?_, ?_⟩
  · rw [Complex.add_re]; have := lgr_re_pos hslit
    have e : ((x : ℂ) + y * I).re = x := by simp
    rw [e]; linarith
  · have hn : ‖lgq 1 ((x : ℂ) + y * I)‖ ^ 2 = ((x - 1) ^ 2 + y ^ 2) * ((x + 1) ^ 2 + y ^ 2) := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
    have hd2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
    have k1 : δ ^ 2 / 9 * (1 + x ^ 2) ≤ (x - 1) ^ 2 + y ^ 2 := by
      rcases h with h | h
      · have h5 : δ * x ≤ 2 * (x - 1) := by nlinarith
        have h6 : (δ * x) ^ 2 ≤ (2 * (x - 1)) ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
        have h7 : 1 ≤ x ^ 2 := by nlinarith
        nlinarith [sq_nonneg y, sq_nonneg δ]
      · have h5 : δ ^ 2 ≤ y ^ 2 := by rw [← sq_abs y]; exact pow_le_pow_left₀ hδ.le h.2 2
        nlinarith [sq_nonneg (x - 2), sq_nonneg (x - 1), mul_nonneg (sq_nonneg δ) (sq_nonneg (x - 2))]
    have k2 : 1 + x ^ 2 ≤ (x + 1) ^ 2 + y ^ 2 := by nlinarith [sq_nonneg y]
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (norm_nonneg _))
    rw [hn]
    calc (δ / 3 * (1 + x ^ 2)) ^ 2 = δ ^ 2 / 9 * (1 + x ^ 2) * (1 + x ^ 2) := by ring
      _ ≤ _ := mul_le_mul k1 k2 (by positivity) (by positivity)

/-! ### The expansions -/

/-- `U` in `ℜt ≥ 1 + δ` or `ℜt > 0`, `|ℑt| ≥ δ`. -/
theorem exists_pcfN0_bound {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (n : ℕ) : ∃ C u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ∀ t : ℂ, (1 + δ ≤ t.re ∨ 0 < t.re ∧ δ ≤ |t.im|) →
    ‖pcfN0 μ t - lgS lgQ 1 n (μ ^ 2) (lgp 1 t)‖ ≤ C / (μ ^ 2) ^ n ∧ ‖pcfN0D μ t - lgS (lgDer lgQ) 1 n (μ ^ 2) (lgp 1 t)‖ ≤ C / (μ ^ 2) ^ n := by
  obtain ⟨C, u₀, hC, hu, h⟩ := exists_lgQ_bound (c := 1) (Or.inl rfl) (m := δ / 3) (by positivity) n
  refine ⟨C, u₀, hC, hu, fun μ hμ hu' t ht => ?_⟩
  have := h μ hμ hu' t.im t.re (lgLine_pos hδ hδ1 ht) t.re le_rfl
  rwa [re_add_im, ← (pcfN0_eq hμ t).1, ← (pcfN0_eq hμ t).2] at this

theorem lgDer_comp_neg (s : ℕ) : (lgDer lgQ s).comp (-X) = (-1) ^ s * lgDer lgQ s := by
  cases s with
  | zero => exact lgQ_comp_neg 0
  | succ s =>
    have hd : (derivative (lgQ s)).comp (-X) = -((-1) ^ s * derivative (lgQ s)) := by
      have h1 := congrArg derivative (lgQ_comp_neg s)
      rw [derivative_comp, derivative_neg, derivative_X, show ((-1 : ℚ[X]) ^ s) = C ((-1) ^ s) by simp, derivative_C_mul] at h1
      rw [show ((-1 : ℚ[X]) ^ s) = C ((-1) ^ s) by simp]; linear_combination -h1
    rw [lgDer]
    simp only [add_comp, mul_comp, sub_comp, pow_comp, X_comp, one_comp, C_comp, hd, lgQ_comp_neg]
    rw [pow_succ]; ring

/-- `ΓV + iU` in `|ℜt| ≤ 1 − δ`. -/
theorem exists_pcfNm_bound {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : ∃ C u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ∀ t : ℂ, LGUp t → |t.re| ≤ 1 - δ →
    ‖pcfNm μ t - lgS lgQ 1 n (μ ^ 2) (lgp 1 t)‖ ≤ C / (μ ^ 2) ^ n ∧ ‖pcfNmD μ t - lgS (lgDer lgQ) 1 n (μ ^ 2) (lgp 1 t)‖ ≤ C / (μ ^ 2) ^ n := by
  obtain ⟨C, u₀, hC, hu, h⟩ := exists_lgQ_bound (c := -1) (Or.inr rfl) hδ n
  refine ⟨C, u₀, hC, hu, fun μ hμ hu' t ht hr => ?_⟩
  have h1 := h μ hμ hu' t.re (-t.im) (lgLine_strip hδ hr _) (-t.im) le_rfl
  have e : ((-t.im : ℝ) : ℂ) + t.re * I = 1 * I * t := by nth_rw 3 [← re_add_im t]; push_cast; linear_combination (-(t.im : ℂ)) * I_sq
  have hS (P : ℕ → ℚ[X]) (hP : ∀ s, (P s).comp (-X) = (-1) ^ s * P s) : lgS P (-1) n (μ ^ 2) (-1 * lgp 1 t) = lgS P 1 n (μ ^ 2) (lgp 1 t) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    have h5 := congrArg (Polynomial.aeval (lgp 1 t)) (hP s)
    rw [Polynomial.aeval_comp] at h5
    simp only [map_neg, aeval_X, map_mul, map_pow, map_one] at h5
    rw [neg_one_mul, h5, one_pow, ← mul_assoc, ← mul_pow]; norm_num
  rw [e, ← (pcfNm_eq hμ ht).1, ← (pcfNm_eq hμ ht).2, ht.p 1 (Or.inl rfl), hS lgQ lgQ_comp_neg, hS (lgDer lgQ) lgDer_comp_neg] at h1
  exact h1

theorem continuousAt_pcfNp {t : ℂ} (h : lgq 1 t ∈ slitPlane) (h2 : 0 < (t + lgr 1 t).re) (μ : ℝ) (P : ℕ → ℚ[X]) (n : ℕ) :
    ContinuousAt (pcfNp μ) t ∧ ContinuousAt (pcfNpD μ) t ∧ ContinuousAt (fun t => lgS P (-1) n (μ ^ 2) (lgp 1 t)) t := by
  have c1 := (hasDerivAt_lgρ h).continuousAt
  have c2 := (hasDerivAt_lgξ h h2).continuousAt
  have c3 := (hasDerivAt_lgp h (one_pow 2)).continuousAt
  have hd (a : ℂ) : Continuous (pcfU a) ∧ Continuous (pcfUD a) ∧ Continuous (pcfV a) ∧ Continuous (pcfVD a) :=
    ⟨continuous_iff_continuousAt.2 fun z => (isPCFOn_pcfU a z (mem_univ z)).1.continuousAt, continuous_iff_continuousAt.2 fun z => (isPCFOn_pcfU a z (mem_univ z)).2.continuousAt,
      continuous_iff_continuousAt.2 fun z => (isPCFOn_pcfV a z (mem_univ z)).1.continuousAt, continuous_iff_continuousAt.2 fun z => (isPCFOn_pcfV a z (mem_univ z)).2.continuousAt⟩
  obtain ⟨u1, u2, v1, v2⟩ := hd (-(μ ^ 2 / 2))
  have hl : Continuous fun t : ℂ => (μ : ℂ) * (√2 : ℝ) * t := by fun_prop
  have e : ContinuousAt (fun t => cexp (-(((μ ^ 2 : ℝ) : ℂ) * lgξ 1 t))) t := ((continuousAt_const.mul c2).neg).cexp
  refine ⟨?_, ?_, ?_⟩
  · unfold pcfNp pcfVμ pcfUμ
    exact ((c1.mul e).mul ((continuous_const.mul (v1.comp hl)).sub (continuous_const.mul (u1.comp hl))).continuousAt).div_const _
  · unfold pcfNpD pcfVDμ pcfUDμ
    rcases eq_or_ne (pcfg μ) 0 with hg | hg
    · simp only [hg, ofReal_zero, mul_zero, div_zero]; exact continuousAt_const
    · exact ((continuousAt_const.mul e).mul ((continuous_const.mul (v2.comp hl)).sub (continuous_const.mul (u2.comp hl))).continuousAt).div (c1.mul continuousAt_const)
        (mul_ne_zero (lgρ_ne_zero h) (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 hg)))
  · have hcont : Continuous (lgS P (-1) n (μ ^ 2)) := by
      unfold lgS; exact continuous_finsetSum _ fun s _ => (continuous_const.mul (Polynomial.continuous_aeval _)).div_const _
    exact hcont.continuousAt.comp c3

/-- `ΓV − iU` in `ℑt ≥ 0`, `ℜt > 0`, `|t − 1| ≥ δ`, and on `[−1 + δ, 1 − δ]`. -/
theorem exists_pcfNp_bound {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (n : ℕ) : ∃ C u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ∀ t : ℂ, 0 ≤ t.im →
    (0 < t.re ∧ δ ≤ ‖t - 1‖ ∨ t.im = 0 ∧ |t.re| ≤ 1 - δ) →
    ‖pcfNp μ t - lgS lgQ (-1) n (μ ^ 2) (lgp 1 t)‖ ≤ C / (μ ^ 2) ^ n ∧ ‖pcfNpD μ t - lgS (lgDer lgQ) (-1) n (μ ^ 2) (lgp 1 t)‖ ≤ C / (μ ^ 2) ^ n := by
  obtain ⟨C, u₀, hC, hu, h⟩ := exists_lgQ_bound (c := -1) (Or.inr rfl) (m := δ ^ 2 / 2) (by positivity) n
  obtain ⟨C', u₀', hC', hu0', h'⟩ := exists_lgQ_bound (c := -1) (Or.inr rfl) hδ n
  have conv (t : ℂ) : ((t.im : ℝ) : ℂ) + ((-t.re : ℝ) : ℂ) * I = -1 * I * t := by nth_rw 3 [← re_add_im t]; push_cast; linear_combination (t.im : ℂ) * I_sq
  -- off the real axis
  have key (μ : ℝ) (hμ : 0 < μ) (hu' : u₀ ≤ μ ^ 2) (t : ℂ) (h1 : 0 < t.im) (h2 : 0 < t.re) (h3 : δ ≤ ‖t - 1‖) :
      ‖pcfNp μ t - lgS lgQ (-1) n (μ ^ 2) (lgp 1 t)‖ ≤ C / (μ ^ 2) ^ n ∧ ‖pcfNpD μ t - lgS (lgDer lgQ) (-1) n (μ ^ 2) (lgp 1 t)‖ ≤ C / (μ ^ 2) ^ n := by
    have hup := lgUp_of_quadrant h1 h2
    have h4 : δ ^ 2 ≤ t.im ^ 2 + (t.re - 1) ^ 2 := by
      have := pow_le_pow_left₀ hδ.le h3 2
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      simp only [sub_re, one_re, sub_im, one_im, sub_zero] at this; linarith
    have := h μ hμ hu' (-t.re) t.im (lgLine_neg hδ hδ1 h1.le (by nlinarith) (by nlinarith) (Or.inl h1)) t.im le_rfl
    rwa [conv, ← (pcfNp_eq hμ hup).1, ← (pcfNp_eq hμ hup).2, hup.p (-1) (Or.inr rfl), neg_neg, one_mul] at this
  refine ⟨C + C', max u₀ u₀', by positivity, hu.trans (le_max_left _ _), fun μ hμ hu' t him ht => ?_⟩
  have hP : 0 ≤ ((μ ^ 2) ^ n)⁻¹ := by positivity
  have w1 : C / (μ ^ 2) ^ n ≤ (C + C') / (μ ^ 2) ^ n := by rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (by linarith) hP
  have w2 : C' / (μ ^ 2) ^ n ≤ (C + C') / (μ ^ 2) ^ n := by rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (by linarith) hP
  have hu1 := (le_max_left _ _).trans hu'
  have strip (hr : |t.re| ≤ 1 - δ) (h0 : t.im = 0) :
      ‖pcfNp μ t - lgS lgQ (-1) n (μ ^ 2) (lgp 1 t)‖ ≤ C' / (μ ^ 2) ^ n ∧ ‖pcfNpD μ t - lgS (lgDer lgQ) (-1) n (μ ^ 2) (lgp 1 t)‖ ≤ C' / (μ ^ 2) ^ n := by
    have et : t = (t.re : ℂ) := Complex.ext (by simp) (by simp [h0])
    have hup : LGUp t := by rw [et]; exact lgUp_of_real (by linarith)
    have := h' μ hμ ((le_max_right _ _).trans hu') (-t.re) t.im (lgLine_strip hδ (by rwa [abs_neg]) _) t.im le_rfl
    rwa [conv, ← (pcfNp_eq hμ hup).1, ← (pcfNp_eq hμ hup).2, hup.p (-1) (Or.inr rfl), neg_neg, one_mul] at this
  rcases ht with ⟨h2, h3⟩ | ⟨h0, hr⟩
  · rcases him.eq_or_lt with h0 | h1
    · -- the real axis
      have et : t = (t.re : ℂ) := Complex.ext (by simp) (by simp [← h0])
      have h3' : δ ≤ |t.re - 1| := by
        rw [et, ← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h3; simpa using h3
      rcases le_abs.1 h3' with h4 | h4
      · -- `t > 1`: limit from above
        obtain ⟨g1, g2, -⟩ := lgLine_pos hδ hδ1 (y := 0) (x₁ := t.re) (Or.inl (by linarith)) t.re le_rfl
        rw [ofReal_zero, zero_mul, add_zero, ← et] at g1 g2
        obtain ⟨c1, c2, c3⟩ := continuousAt_pcfNp g1 g2 μ lgQ n
        obtain ⟨-, -, c4⟩ := continuousAt_pcfNp g1 g2 μ (lgDer lgQ) n
        have hl : Tendsto (fun ε : ℝ => t + ε * I) (𝓝[>] 0) (𝓝 t) := by
          have : Continuous fun ε : ℝ => t + ε * I := by fun_prop
          have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
          simpa using h
        have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖pcfNp μ (t + ε * I) - lgS lgQ (-1) n (μ ^ 2) (lgp 1 (t + ε * I))‖ ≤ C / (μ ^ 2) ^ n ∧
            ‖pcfNpD μ (t + ε * I) - lgS (lgDer lgQ) (-1) n (μ ^ 2) (lgp 1 (t + ε * I))‖ ≤ C / (μ ^ 2) ^ n := by
          filter_upwards [self_mem_nhdsWithin] with ε hε
          have hε : 0 < ε := hε
          refine key μ hμ hu1 _ (by simp [← h0, hε]) (by simpa using h2) (le_trans ?_ (abs_re_le_norm _))
          simpa using h3'
        exact ⟨(le_of_tendsto ((c1.sub c3).norm.tendsto.comp hl) (hev.mono fun _ h => h.1)).trans w1, (le_of_tendsto ((c2.sub c4).norm.tendsto.comp hl) (hev.mono fun _ h => h.2)).trans w1⟩
      · have := strip (by rw [abs_of_pos h2]; linarith) h0.symm
        exact ⟨this.1.trans w2, this.2.trans w2⟩
    · have := key μ hμ hu1 t h1 h2 h3
      exact ⟨this.1.trans w1, this.2.trans w1⟩
  · have := strip hr h0
    exact ⟨this.1.trans w2, this.2.trans w2⟩

end Azurite.DLMF
