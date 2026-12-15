/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section17Hyp
public import Azurite.Texts.DLMF.Chapter5.Section12Fourier

@[expose] public section

/-!
# DLMF §8.17(iii): the integral representation 8.17.10

`I_x(a, b) = x^a(1 − x)^b/(2πi) ∫_{c−i∞}^{c+i∞} s^{−a}(1 − s)^{−b} ds/(s − x)`, `0 < x < c < 1`.
With `s = c + it` this is `x^a(1 − x)^b/(2π) ∫ (c + it)^{−a}(1 − c − it)^{−b}/(c + it − x) dt`.

Proof: on the line, `1/(s − x) = ∑ₖ xᵏ/s^{k+1}` (`|s| ≥ c > x`), and each term is the integral 5.12.8
(`fourierBeta_eq`): `(1/2π) ∫ (c + it)^{−(a+k+1)}(1 − c − it)^{−b} dt = Γ(a + b + k)/(Γ(a + k + 1)Γ(b))`.
The resulting series is that of 8.17.8.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

theorem norm_line_ge (c t : ℝ) : c ≤ ‖(c : ℂ) + t * I‖ := by
  have := re_le_norm ((c : ℂ) + t * I); simpa using this

/-- The integrand of 8.17.10 on the line `s = c + it`. -/
noncomputable def lineIntegrand (a b x c : ℝ) (t : ℝ) : ℂ :=
  ((c : ℂ) + t * I) ^ (-(a : ℂ)) * (1 - ((c : ℂ) + t * I)) ^ (-(b : ℂ)) / (((c : ℂ) + t * I) - x)

theorem line_term_eq {a : ℂ} {s : ℂ} (hs : s ≠ 0) (k : ℕ) :
    s ^ (-a) * s⁻¹ ^ (k + 1) = s ^ (-(a + k + 1)) := by
  rw [show -(a + k + 1) = -a + -((k + 1 : ℕ) : ℂ) by push_cast; ring, cpow_add _ _ hs,
    cpow_neg s ((k + 1 : ℕ) : ℂ), cpow_natCast, inv_pow]

theorem geom_line {s x A B : ℂ} (hs : s ≠ 0) (hsx : s - x ≠ 0) (hn : ‖x / s‖ < 1) :
    HasSum (fun k : ℕ => x ^ k * (A * s⁻¹ ^ (k + 1) * B)) (A * B / (s - x)) := by
  have hg := (hasSum_geometric_of_norm_lt_one hn).mul_left (A * B * s⁻¹)
  convert hg using 1
  · funext k; rw [div_eq_mul_inv, mul_pow, pow_succ]; ring
  · rw [show (1 : ℂ) - x / s = (s - x) / s by field_simp]
    field_simp

/-- `(a + b)_k/(a (a + 1)_k B(a, b)) = Γ(a + b + k)/(Γ(a + k + 1) Γ(b))`. -/
theorem poch_ratio_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    (ascPochhammer ℂ k).eval ((a : ℂ) + b) * ((ascPochhammer ℂ k).eval ((a : ℂ) + 1))⁻¹ /
      ((a : ℂ) * (betaR a b : ℂ)) =
      Gamma ((a : ℂ) + b + k) / (Gamma ((a : ℂ) + k + 1) * Gamma b) := by
  have hp : ∀ p : ℂ, 0 < p.re → ∀ m : ℕ, p ≠ -m := fun p hp m h => by
    have := congrArg re h; simp at this; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  rw [ascPochhammer_eval_eq_Gamma (hp _ (by simp; linarith)) k,
    ascPochhammer_eval_eq_Gamma (hp _ (by simp; linarith)) k, betaR]
  push_cast
  rw [← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal]
  push_cast
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hG : ∀ p : ℂ, 0 < p.re → Gamma p ≠ 0 := fun p hp => Gamma_ne_zero_of_re_pos hp
  have h1 := Gamma_add_one (a : ℂ) ha0
  have g1 := hG (a : ℂ) (by simpa using ha)
  have g2 := hG (b : ℂ) (by simpa using hb)
  have g3 := hG ((a : ℂ) + b) (by simp; linarith)
  have g4 := hG ((a : ℂ) + 1 + k) (by simp; positivity)
  have g5 := hG ((a : ℂ) + b + k) (by simp; positivity)
  rw [show (a : ℂ) + k + 1 = (a : ℂ) + 1 + k by ring, h1]
  field_simp

/-- **DLMF 8.17.10**: `I_x(a, b) = x^a(1 − x)^b/(2πi) ∫_{c−i∞}^{c+i∞} s^{−a}(1 − s)^{−b} ds/(s − x)`
(`0 < x < c < 1`), with `s = c + it` (`ds = i dt`). -/
theorem dlmf_8_17_10 {a b x c : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hxc : x < c)
    (hc1 : c < 1) :
    (regIncBeta a b x : ℂ) = (x : ℂ) ^ (a : ℂ) * ((1 - x : ℝ) : ℂ) ^ (b : ℂ) / (2 * π) *
      ∫ t : ℝ, lineIntegrand a b x c t := by
  have hc0 : 0 < c := by linarith
  have hw : 0 < ((c : ℂ)).re := by simpa using hc0
  have hz : 0 < (1 - (c : ℂ)).re := by simp; linarith
  have hq : x / c < 1 := (div_lt_one hc0).2 hxc
  set F : ℕ → ℝ → ℂ := fun k t => (x : ℂ) ^ k * fourierBetaF c (1 - c) ((a : ℂ) + k + 1) b t
    with hF
  have hs0 : ∀ t : ℝ, (c : ℂ) + t * I ≠ 0 := fun t h => by
    have := norm_line_ge c t; rw [h, norm_zero] at this; linarith
  have hfb : ∀ (p : ℂ) (t : ℝ), fourierBetaF c (1 - c) p b t =
      ((c : ℂ) + t * I) ^ (-p) * (1 - ((c : ℂ) + t * I)) ^ (-(b : ℂ)) := fun p t => by
    rw [fourierBetaF, show (1 - (c : ℂ)) - t * I = 1 - ((c : ℂ) + t * I) by ring]
  have hpt : ∀ t : ℝ, HasSum (fun k => F k t) (lineIntegrand a b x c t) := by
    intro t
    have hs := hs0 t
    have hn : ‖(x : ℂ) / ((c : ℂ) + t * I)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx,
        div_lt_one (lt_of_lt_of_le hc0 (norm_line_ge c t))]
      exact lt_of_lt_of_le hxc (norm_line_ge c t)
    have hsx : (c : ℂ) + t * I - x ≠ 0 := fun h => by
      have := congrArg re h; simp at this; linarith
    have e : (fun k => F k t) = fun k : ℕ => (x : ℂ) ^ k * (((c : ℂ) + t * I) ^ (-(a : ℂ)) *
        ((c : ℂ) + t * I)⁻¹ ^ (k + 1) * (1 - ((c : ℂ) + t * I)) ^ (-(b : ℂ))) := by
      funext k; simp only [F, hfb]; rw [← line_term_eq hs k]
    rw [e, lineIntegrand]
    exact geom_line hs hsx hn
  have hint : ∀ k, Integrable (F k) := fun k =>
    (integrable_fourierBetaF hw hz (by simp; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])).const_mul _
  have hbound : ∀ k t, ‖F k t‖ ≤ (x / c) ^ k * ‖fourierBetaF c (1 - c) ((a : ℂ) + 1) b t‖ := by
    intro k t
    have hs := hs0 t
    have e1 : ((c : ℂ) + t * I) ^ (-((a : ℂ) + k + 1)) =
        ((c : ℂ) + t * I) ^ (-((a : ℂ) + 1)) * ((c : ℂ) + t * I)⁻¹ ^ k := by
      rw [show (a : ℂ) + 1 = (a : ℂ) + ((0 : ℕ) : ℂ) + 1 by simp, ← line_term_eq hs k,
        ← line_term_eq hs 0]
      ring
    simp only [F, hfb]
    rw [e1, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx, div_pow]
    have h1 : ‖(c : ℂ) + t * I‖⁻¹ ^ k ≤ c⁻¹ ^ k :=
      pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg _)) (inv_anti₀ hc0 (norm_line_ge c t)) k
    calc x ^ k * (‖((c : ℂ) + t * I) ^ (-((a : ℂ) + 1))‖ * ‖(c : ℂ) + t * I‖⁻¹ ^ k *
          ‖(1 - ((c : ℂ) + t * I)) ^ (-(b : ℂ))‖)
        ≤ x ^ k * (‖((c : ℂ) + t * I) ^ (-((a : ℂ) + 1))‖ * c⁻¹ ^ k *
          ‖(1 - ((c : ℂ) + t * I)) ^ (-(b : ℂ))‖) := by gcongr
      _ = _ := by rw [div_eq_mul_inv, inv_pow]; ring
  set M := ∫ t, ‖fourierBetaF c (1 - c) ((a : ℂ) + 1) b t‖
  have hsumN : Summable fun k => ∫ t, ‖F k t‖ := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
      (fun k => ?_) ((summable_geometric_of_lt_one (div_nonneg hx.le hc0.le) hq).mul_right M)
    rw [← integral_const_mul]
    exact integral_mono (hint k).norm
      ((integrable_fourierBetaF hw hz (by simp; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])).norm.const_mul _) (hbound k)
  have hswap := integral_tsum_of_summable_integral_norm hint hsumN
  rw [show (fun t => ∑' k, F k t) = lineIntegrand a b x c from funext fun t => (hpt t).tsum_eq]
    at hswap
  set G : ℕ → ℂ := fun k => (x : ℂ) ^ k * (Gamma ((a : ℂ) + b + k) / (Gamma ((a : ℂ) + k + 1) *
    Gamma b)) with hG
  have hIk : ∀ k, ∫ t, F k t = 2 * π * G k := by
    intro k
    simp only [F, G]
    rw [integral_const_mul, fourierBeta_eq hw hz (by simp; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]), fourierBetaG,
      show (c : ℂ) + (1 - c) = 1 by ring, one_cpow,
      show (a : ℂ) + k + 1 + b - 1 = (a : ℂ) + b + k by ring]
    ring
  have hR : HasSum (fun k => 2 * (π : ℂ) * G k) (∫ t, lineIntegrand a b x c t) := by
    rw [← hswap]
    have hs : Summable fun k => ∫ t, F k t :=
      Summable.of_norm_bounded hsumN fun k => norm_integral_le_integral_norm _
    simp_rw [← hIk]
    exact hs.hasSum
  -- the left side, from 8.17.8
  have hxI : x ∈ Ico (0 : ℝ) 1 := ⟨hx.le, by linarith⟩
  have h8 := dlmf_8_17_8 (b := b) ha hxI
  have hzx : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]; linarith
  have hS := summable_hyp (a := (a : ℂ) + b) (b := 1) (c := (a : ℂ) + 1) (fun k =>
    ⟨natCast_ne_neg_of_re_pos (by simp; linarith) k, natCast_ne_neg_of_re_pos (by simp) k,
      natCast_ne_neg_of_re_pos (by simp; linarith) k⟩) hzx
  have hFs : HasSum (fun k : ℕ => ((k !⁻¹ : ℂ) * (ascPochhammer ℂ k).eval ((a : ℂ) + b) *
      (ascPochhammer ℂ k).eval 1 * ((ascPochhammer ℂ k).eval ((a : ℂ) + 1))⁻¹) • (x : ℂ) ^ k)
      (₂F₁ ((a : ℂ) + b) 1 ((a : ℂ) + 1) (x : ℂ)) := by
    rw [ordinaryHypergeometric_eq_tsum]; exact hS.hasSum
  have hB : (betaR a b : ℂ) ≠ 0 := ofReal_ne_zero.2 (betaR_pos ha hb).ne'
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hL : HasSum G (₂F₁ ((a : ℂ) + b) 1 ((a : ℂ) + 1) (x : ℂ) / ((a : ℂ) * (betaR a b : ℂ))) := by
    have := hFs.div_const ((a : ℂ) * (betaR a b : ℂ))
    convert this using 1
    funext k
    simp only [G]
    rw [← poch_ratio_eq ha hb k, ascPochhammer_eval_one, smul_eq_mul]
    have hf : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    field_simp
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [← hR.tsum_eq, tsum_mul_left, hL.tsum_eq, regIncBeta, ofReal_div, h8]
  field_simp

end Azurite.DLMF
