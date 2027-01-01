/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section13
public import Azurite.Texts.DLMF.Chapter12.Section5Real

@[expose] public section

/-!
# DLMF 12.13.5, `|t| < ¼π`

The printed formula lacks a factor `(cos t)^{−a−½}`. With `τ = tan t`, `κ = cos t`, `X = κ(x + τy)`, `Dₘ(y) = U(−m − ½, y)`:
`∑ₘC(−a − ½, m)τᵐU(a + m, x)Dₘ(y) = κ^{a+½}e^{¼(X² − x² − y²)}U(a, X)` for all complex `a`, `x`, `y` (`pcf_add_hasSum`).

* `ℜa > −½`: 12.5.1 and the generating function `∑wᵐDₘ(y)/m! = e^{−¼y² + yw − ½w²}` (12.13.1), termwise integration (`pcf_add_base`).
* Both sides satisfy the recurrence 12.8.1 in `a` (`pcf_add_step`). Convergence: `|Dₘ(y)| ≤ Cρᵐ√m!`, `|C(−a − ½, m)U(a + m, x)| ≤ Cρᵐ/√m!` for every `ρ > 1`.
-/

open Complex Set MeasureTheory Filter Topology
open scoped Real Nat

namespace Azurite.DLMF

/-- Growth of a sequence with `d_{m+2} ≤ εd_{m+1} + (1 + ε)d_m` for large `m`, every `ε > 0`. -/
theorem growth_of_rec {d : ℕ → ℝ} (h0 : ∀ m, 0 ≤ d m) (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, d (m + 2) ≤ ε * d (m + 1) + (1 + ε) * d m) {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m, d m ≤ C * ρ ^ m := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (h (ρ - 1) (by linarith))
  set C := ∑ k ∈ Finset.range (M + 2), d k with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun k _ => h0 k
  refine ⟨C, hC0, fun m => ?_⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m (M + 2) with hm | hm
    · have h1 : d m ≤ C := Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_range.2 hm)
      exact h1.trans (le_mul_of_one_le_right hC0 (one_le_pow₀ hρ.le))
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      have h1 := ih (k + 1) (by omega)
      have h2 := ih k (by omega)
      have h3 := hM k (by omega)
      have hρ0 : 0 < ρ := by linarith
      calc d (k + 2) ≤ (ρ - 1) * (C * ρ ^ (k + 1)) + (1 + (ρ - 1)) * (C * ρ ^ k) := h3.trans (add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith)) (mul_le_mul_of_nonneg_left h2 (by linarith)))
        _ = C * ρ ^ (k + 2) := by ring

theorem sqrt_factorial_succ (m : ℕ) : √((m + 1)! : ℝ) = √(m + 1) * √(m ! : ℝ) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]; push_cast; rfl

/-- Normalization by `√m!`. -/
theorem growth_sqrt_factorial {u : ℕ → ℝ} {r s : ℝ} (hu : ∀ m, 0 ≤ u m) (h : ∀ m, u (m + 2) ≤ r * u (m + 1) + (m + s) * u m) {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m, u m ≤ C * ρ ^ m * √(m ! : ℝ) := by
  have hf (m : ℕ) : 0 < √(m ! : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast m.factorial_pos)
  have hrec : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, (fun m => u m / √(m ! : ℝ)) (m + 2) ≤ ε * (fun m => u m / √(m ! : ℝ)) (m + 1) + (1 + ε) * (fun m => u m / √(m ! : ℝ)) m := by
    intro ε hε
    have l1 : Tendsto (fun m : ℕ => r / √((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
    have l2 : Tendsto (fun m : ℕ => |s| / ((m : ℝ) + 1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    filter_upwards [l1.eventually (gt_mem_nhds hε), l2.eventually (gt_mem_nhds hε)] with m h1 h2
    have hm1 : (0 : ℝ) < m + 1 := by positivity
    have hm2 : (0 : ℝ) < √((m : ℝ) + 2) := by positivity
    have e2 : √((m + 2)! : ℝ) = √((m : ℝ) + 2) * √((m + 1)! : ℝ) := by rw [sqrt_factorial_succ (m + 1)]; push_cast; ring_nf
    have h3 : (m + s) / (√((m : ℝ) + 2) * √((m : ℝ) + 1)) ≤ 1 + ε := by
      have h4 : (m : ℝ) + 1 ≤ √((m : ℝ) + 2) * √((m : ℝ) + 1) := by
        have := Real.sqrt_le_sqrt (show (m : ℝ) + 1 ≤ m + 2 by linarith)
        nlinarith [Real.mul_self_sqrt hm1.le, Real.sqrt_nonneg ((m : ℝ) + 1)]
      have h5 : m + s ≤ (1 + ε) * (m + 1) := by rw [div_lt_iff₀ hm1] at h2; linarith [le_abs_self s]
      rw [div_le_iff₀ (by positivity)]
      exact h5.trans (mul_le_mul_of_nonneg_left h4 (by linarith))
    calc u (m + 2) / √((m + 2)! : ℝ) ≤ (r * u (m + 1) + (m + s) * u m) / √((m + 2)! : ℝ) := div_le_div_of_nonneg_right (h m) (hf _).le
      _ = r / √((m : ℝ) + 2) * (u (m + 1) / √((m + 1)! : ℝ)) + (m + s) / (√((m : ℝ) + 2) * √((m : ℝ) + 1)) * (u m / √(m ! : ℝ)) := by
        rw [e2, sqrt_factorial_succ m]; have := hf m; field_simp
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right h1.le (div_nonneg (hu _) (hf _).le)) (mul_le_mul_of_nonneg_right h3 (div_nonneg (hu _) (hf _).le))
  obtain ⟨C, hC, hb⟩ := growth_of_rec (d := fun m => u m / √(m ! : ℝ)) (fun m => div_nonneg (hu m) (hf m).le) hrec hρ
  exact ⟨C, hC, fun m => (div_le_iff₀ (hf m)).1 (hb m)⟩

/-- `Dₘ(y) = U(−m − ½, y)`. -/
noncomputable def pcfDn (m : ℕ) (y : ℂ) : ℂ := pcfU (-(m : ℂ) - 1 / 2) y

theorem exists_pcfDn_bound (y : ℂ) {ρ : ℝ} (hρ : 1 < ρ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m, ‖pcfDn m y‖ ≤ C * ρ ^ m * √(m ! : ℝ) := by
  refine growth_sqrt_factorial (r := ‖y‖) (s := 1) (fun m => norm_nonneg _) (fun m => ?_) hρ
  have h : pcfDn (m + 2) y = y * pcfDn (m + 1) y - (m + 1) * pcfDn m y := (pcfD_rec y).1 m
  rw [h]
  refine (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) ?_)
  rw [norm_mul, show ((m : ℂ) + 1) = ((m + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- `∫₀^∞t^{σ−1}e^{−½t²+rt}dt`. -/
noncomputable def pcfMr (σ r : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), t ^ (σ - 1) * Real.exp (-(1 / 2 * t ^ 2) + r * t)

theorem pcfMr_ofReal (σ r : ℝ) : ((pcfMr σ r : ℝ) : ℂ) = pcfJ σ (-r) := by
  rw [pcfMr, pcfJ]
  refine (integral_ofReal (𝕜 := ℂ)).symm.trans (setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_)
  have ht0 : 0 < t := ht
  show (((t ^ (σ - 1) * Real.exp (-(1 / 2 * t ^ 2) + r * t) : ℝ)) : ℂ) = _
  rw [ofReal_mul, ofReal_cpow ht0.le, ofReal_exp]; push_cast; ring_nf

theorem pcfMr_nonneg (σ r : ℝ) : 0 ≤ pcfMr σ r := setIntegral_nonneg measurableSet_Ioi fun t ht => by have ht0 : 0 < t := ht; positivity

theorem pcfMr_rec {σ : ℝ} (hσ : 0 < σ) (r : ℝ) : pcfMr (σ + 2) r = σ * pcfMr σ r + r * pcfMr (σ + 1) r := by
  have h := pcfJ_rec (s := (σ : ℂ)) (by rwa [ofReal_re]) (-r)
  have e2 := pcfMr_ofReal (σ + 2) r
  have e1 := pcfMr_ofReal (σ + 1) r
  push_cast at e1 e2
  rw [← e1, ← e2, ← pcfMr_ofReal] at h
  have h' : pcfMr (σ + 2) r + -r * pcfMr (σ + 1) r = σ * pcfMr σ r := by exact_mod_cast h
  linarith

theorem norm_integrand_le_Mr (s x : ℂ) {t : ℝ} (ht : 0 < t) : ‖(t : ℂ) ^ (s - 1) * cexp (-(1 / 2 * (t : ℂ) ^ 2 + x * t))‖ ≤ t ^ (s.re - 1) * Real.exp (-(1 / 2 * t ^ 2) + ‖x‖ * t) := by
  have h1 : (-(1 / 2 * (t : ℂ) ^ 2 + x * t)).re = -(1 / 2 * t ^ 2) - x.re * t := by
    rw [neg_re, add_re, re_mul_ofReal, show (1 / 2 * (t : ℂ) ^ 2) = ((1 / 2 * t ^ 2 : ℝ) : ℂ) by push_cast; ring, ofReal_re]; ring
  rw [norm_mul, norm_cpow_ofReal_pos ht, norm_exp, h1, sub_re, one_re]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have := (abs_le.1 (abs_re_le_norm x)).1
  nlinarith

theorem integrableOn_Mr {σ : ℝ} (hσ : 0 < σ) (r : ℝ) : IntegrableOn (fun t : ℝ => t ^ (σ - 1) * Real.exp (-(1 / 2 * t ^ 2) + r * t)) (Ioi 0) := by
  have h := (integrableOn_pcfJ (s := (σ : ℂ)) (by rwa [ofReal_re]) (-r)).re
  refine IntegrableOn.congr_fun h (fun t ht => ?_) measurableSet_Ioi
  have ht0 : 0 < t := ht
  have e : (t : ℂ) ^ ((σ : ℂ) - 1) * cexp (-(1 / 2 * (t : ℂ) ^ 2 + -(r : ℂ) * t)) = ((t ^ (σ - 1) * Real.exp (-(1 / 2 * t ^ 2) + r * t) : ℝ) : ℂ) := by
    rw [ofReal_mul, ofReal_cpow ht0.le, ofReal_exp]; push_cast; ring_nf
  show ((t : ℂ) ^ ((σ : ℂ) - 1) * cexp (-(1 / 2 * (t : ℂ) ^ 2 + -(r : ℂ) * t))).re = _
  rw [e, ofReal_re]

theorem norm_pcfJ_le_Mr {s : ℂ} (hs : 0 < s.re) (x : ℂ) : ‖pcfJ s x‖ ≤ pcfMr s.re ‖x‖ :=
  norm_integral_le_of_norm_le (integrableOn_Mr hs _) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun _ ht => norm_integrand_le_Mr s x ht))

theorem exists_Mr_bound {σ : ℝ} (hσ : 0 < σ) (r : ℝ) {ρ : ℝ} (hρ : 1 < ρ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, pcfMr (σ + m) r ≤ C * ρ ^ m * √(m ! : ℝ) := by
  refine growth_sqrt_factorial (r := r) (s := σ) (fun m => pcfMr_nonneg _ _) (fun m => ?_) hρ
  have h := pcfMr_rec (σ := σ + m) (by positivity) r
  rw [show σ + ((m + 2 : ℕ) : ℝ) = σ + m + 2 by push_cast; ring, show σ + ((m + 1 : ℕ) : ℝ) = σ + m + 1 by push_cast; ring, h]; linarith

/-- `C(−a − ½, m)U(a + m, x) = (−1)ᵐe^{−¼x²}J_{a+½+m}(x)/(m!Γ(½ + a))` for `ℜa + ½ + m > 0`. -/
theorem choose_mul_pcfU {a : ℂ} {m : ℕ} (hm : 0 < a.re + 1 / 2 + m) (x : ℂ) :
    Ring.choose (-a - 1 / 2) m * pcfU (a + m) x = (-1) ^ m * cexp (-(1 / 4 * x ^ 2)) / (m ! * Gamma (1 / 2 + a)) * pcfJ (a + 1 / 2 + m) x := by
  have hre : (a + 1 / 2 + m).re = a.re + 1 / 2 + m := by rw [show (a + 1 / 2 + m : ℂ) = a + ((1 / 2 + m : ℝ) : ℂ) by push_cast; ring, add_re, ofReal_re]; ring
  have hU : pcfU (a + m) x = cexp (-(1 / 4 * x ^ 2)) / Gamma (1 / 2 + a + m) * pcfJ (a + 1 / 2 + m) x := by
    rw [dlmf_12_5_1 (by rw [add_re, natCast_re]; linarith), pcfJ, show a + m - 1 / 2 = a + 1 / 2 + m - 1 by ring, show 1 / 2 + (a + m) = 1 / 2 + a + m by ring]
  have hG : Gamma (1 / 2 + a + m) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by rw [show 1 / 2 + a + m = a + 1 / 2 + m by ring, hre]; exact hm)
  have hasc : (ascPochhammer ℂ m).eval (1 / 2 + a) / Gamma (1 / 2 + a + m) = (Gamma (1 / 2 + a))⁻¹ := by
    by_cases h : ∃ k : ℕ, 1 / 2 + a = -k
    · obtain ⟨k, hk⟩ := h
      have hkm : k < m := by
        have h1 := congrArg re hk
        rw [show (1 / 2 + a : ℂ) = ((1 / 2 : ℝ) : ℂ) + a by push_cast; rfl, add_re, ofReal_re, neg_re, natCast_re] at h1
        have : (k : ℝ) < m := by linarith
        exact_mod_cast this
      rw [hk, Complex.Gamma_neg_nat_eq_zero, ascPochhammer_eval_neg_natCast_of_lt hkm]; simp
    · push Not at h
      have hG0 := Complex.Gamma_ne_zero h
      have hs : ∀ m : ℕ, Gamma (1 / 2 + a + m) = (ascPochhammer ℂ m).eval (1 / 2 + a) * Gamma (1 / 2 + a) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have : 1 / 2 + a + m ≠ 0 := fun h0 => h m (by linear_combination h0)
          rw [show 1 / 2 + a + ((m + 1 : ℕ) : ℂ) = 1 / 2 + a + m + 1 by push_cast; ring, Complex.Gamma_add_one _ this, ih, ascPochhammer_succ_eval]; ring
      rw [div_eq_iff hG, hs m, mul_left_comm, inv_mul_cancel₀ hG0, mul_one]
  rw [choose_eq_ascPochhammer, hU, show -(-a - 1 / 2) = 1 / 2 + a by ring]
  calc _ = (-1) ^ m * cexp (-(1 / 4 * x ^ 2)) / m ! * ((ascPochhammer ℂ m).eval (1 / 2 + a) / Gamma (1 / 2 + a + m)) * pcfJ (a + 1 / 2 + m) x := by ring
    _ = _ := by rw [hasc]; ring

theorem exists_choose_pcfU_bound (a x : ℂ) {ρ : ℝ} (hρ : 1 < ρ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ‖Ring.choose (-a - 1 / 2) m * pcfU (a + m) x‖ ≤ C * ρ ^ m / √(m ! : ℝ) := by
  have hf (m : ℕ) : 0 < √(m ! : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast m.factorial_pos)
  obtain ⟨M, hM⟩ := exists_nat_gt (-(a.re + 1 / 2))
  have hσ : 0 < a.re + 1 / 2 + M := by linarith
  obtain ⟨C₁, hC₁, h1⟩ := exists_Mr_bound hσ ‖x‖ hρ
  set K := ‖cexp (-(1 / 4 * x ^ 2)) / Gamma (1 / 2 + a)‖ with hK
  set C₂ := ∑ k ∈ Finset.range M, ‖Ring.choose (-a - 1 / 2) k * pcfU (a + k) x‖ * √(k ! : ℝ) with hC₂
  have hC₂0 : 0 ≤ C₂ := Finset.sum_nonneg fun k _ => by positivity
  refine ⟨C₂ + K * C₁, by positivity, fun m => ?_⟩
  have hρm : 1 ≤ ρ ^ m := one_le_pow₀ hρ.le
  rcases Nat.lt_or_ge m M with hm | hm
  · rw [le_div_iff₀ (hf m)]
    have h2 : ‖Ring.choose (-a - 1 / 2) m * pcfU (a + m) x‖ * √(m ! : ℝ) ≤ C₂ :=
      Finset.single_le_sum (f := fun k : ℕ => ‖Ring.choose (-a - 1 / 2) k * pcfU (a + k) x‖ * √(k ! : ℝ)) (fun k _ => by positivity) (Finset.mem_range.2 hm)
    exact (h2.trans (le_mul_of_one_le_right hC₂0 hρm)).trans (mul_le_mul_of_nonneg_right (by have : 0 ≤ K * C₁ := by positivity
                                                                                             linarith) (by positivity))
  · obtain ⟨j, rfl⟩ : ∃ j, m = M + j := ⟨m - M, by omega⟩
    have hre : (a + 1 / 2 + ((M + j : ℕ) : ℂ)).re = a.re + 1 / 2 + M + j := by
      rw [show (a + 1 / 2 + ((M + j : ℕ) : ℂ)) = a + ((1 / 2 + M + j : ℝ) : ℂ) by push_cast; ring, add_re, ofReal_re]; ring
    have hpos : 0 < a.re + 1 / 2 + M + j := by positivity
    rw [choose_mul_pcfU (by push_cast; linarith) x, norm_mul]
    have h2 := (norm_pcfJ_le_Mr (s := a + 1 / 2 + ((M + j : ℕ) : ℂ)) (by rw [hre]; exact hpos) x)
    rw [hre] at h2
    have hF : (0 : ℝ) < ((M + j)! : ℝ) := by exact_mod_cast (M + j).factorial_pos
    have n1 : ‖(-1) ^ (M + j) * cexp (-(1 / 4 * x ^ 2)) / (((M + j)! : ℂ) * Gamma (1 / 2 + a))‖ = K / ((M + j)! : ℝ) := by
      rw [hK, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_div, Complex.norm_natCast]; field_simp
    have h3 : √(j ! : ℝ) ≤ √((M + j)! : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.factorial_le (by omega))
    have h4 : √((M + j)! : ℝ) * √((M + j)! : ℝ) = ((M + j)! : ℝ) := Real.mul_self_sqrt hF.le
    have h5 : ρ ^ j ≤ ρ ^ (M + j) := pow_le_pow_right₀ hρ.le (by omega)
    rw [n1, le_div_iff₀ (hf _)]
    calc K / ((M + j)! : ℝ) * ‖pcfJ (a + 1 / 2 + ((M + j : ℕ) : ℂ)) x‖ * √((M + j)! : ℝ) ≤ K / ((M + j)! : ℝ) * (C₁ * ρ ^ (M + j) * √((M + j)! : ℝ)) * √((M + j)! : ℝ) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((h2.trans (h1 j)).trans ?_) (by positivity)) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left h5 hC₁) h3 (by positivity) (by positivity)
      _ = K * C₁ * ρ ^ (M + j) * (√((M + j)! : ℝ) * √((M + j)! : ℝ)) / ((M + j)! : ℝ) := by ring
      _ = K * C₁ * ρ ^ (M + j) := by rw [h4]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The terms. -/
noncomputable def pcfAddT (a x y τ : ℂ) (m : ℕ) : ℂ := Ring.choose (-a - 1 / 2) m * τ ^ m * pcfU (a + m) x * pcfDn m y

theorem exists_rho {τ : ℂ} (hτ : ‖τ‖ < 1) : ∃ ρ : ℝ, 1 < ρ ∧ ρ * ρ * ‖τ‖ < 1 := by
  have h : ContinuousAt (fun ρ : ℝ => ρ * ρ * ‖τ‖) 1 := by fun_prop
  have h1 := h.eventually (gt_mem_nhds (by simpa using hτ : (1 : ℝ) * 1 * ‖τ‖ < 1))
  obtain ⟨ρ, h2, h3⟩ := ((h1.filter_mono (nhdsWithin_le_nhds (s := Ioi 1))).and self_mem_nhdsWithin).exists
  exact ⟨ρ, h3, h2⟩

theorem summable_pcfAdd (a x y : ℂ) {τ : ℂ} (hτ : ‖τ‖ < 1) : (Summable fun m => ‖pcfAddT a x y τ m‖) ∧ Summable fun m => Ring.choose (-a - 1 / 2) m * τ ^ (m + 1) * pcfU (a + m) x * pcfDn (m + 1) y := by
  obtain ⟨ρ, hρ, hq⟩ := exists_rho hτ
  have hf (m : ℕ) : 0 < √(m ! : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast m.factorial_pos)
  obtain ⟨C₁, hC₁, h1⟩ := exists_choose_pcfU_bound a x hρ
  obtain ⟨C₂, hC₂, h2⟩ := exists_pcfDn_bound y hρ
  have hρ0 : 0 < ρ := by linarith
  have hq0 : 0 ≤ ρ * ρ * ‖τ‖ := by positivity
  constructor
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) ((summable_geometric_of_lt_one hq0 hq).mul_left (C₁ * C₂))
    rw [pcfAddT, show Ring.choose (-a - 1 / 2) m * τ ^ m * pcfU (a + m) x * pcfDn m y = (Ring.choose (-a - 1 / 2) m * pcfU (a + m) x) * τ ^ m * pcfDn m y by ring, norm_mul, norm_mul, norm_pow]
    calc _ ≤ C₁ * ρ ^ m / √(m ! : ℝ) * ‖τ‖ ^ m * (C₂ * ρ ^ m * √(m ! : ℝ)) := mul_le_mul (mul_le_mul_of_nonneg_right (h1 m) (by positivity)) (h2 m) (norm_nonneg _) (by positivity)
      _ = _ := by have := hf m; rw [mul_pow, mul_pow]; field_simp
  · refine Summable.of_norm_bounded (g := fun m : ℕ => C₁ * C₂ * ρ * ‖τ‖ * (((m : ℝ) + 1) * (ρ * ρ * ‖τ‖) ^ m)) ?_ fun m => ?_
    · refine Summable.mul_left _ ?_
      have s1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := ρ * ρ * ‖τ‖) (by rwa [Real.norm_of_nonneg hq0])
      refine (s1.add (summable_geometric_of_lt_one hq0 hq)).congr fun m => ?_
      ring
    · have hs : √((m : ℝ) + 1) ≤ m + 1 := by rw [Real.sqrt_le_left (by positivity)]; nlinarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
      have h3 := h2 (m + 1)
      rw [sqrt_factorial_succ] at h3
      rw [show Ring.choose (-a - 1 / 2) m * τ ^ (m + 1) * pcfU (a + m) x * pcfDn (m + 1) y = (Ring.choose (-a - 1 / 2) m * pcfU (a + m) x) * τ ^ (m + 1) * pcfDn (m + 1) y by ring, norm_mul, norm_mul, norm_pow]
      calc _ ≤ C₁ * ρ ^ m / √(m ! : ℝ) * ‖τ‖ ^ (m + 1) * (C₂ * ρ ^ (m + 1) * ((m + 1) * √(m ! : ℝ))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (h1 m) (by positivity)) (h3.trans ?_) (norm_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (hf m).le) (by positivity)
        _ = _ := by have := hf m; rw [mul_pow, mul_pow]; field_simp; ring

/-- `∑wᵐ/m! Dₘ(y) = e^{−¼y² + yw − ½w²}`. -/
theorem hasSum_pcfDn_gen (y w : ℂ) : HasSum (fun m : ℕ => w ^ m / m ! * pcfDn m y) (cexp (-(1 / 4 * y ^ 2) + y * w - 1 / 2 * w ^ 2)) := by
  have hm (z : ℂ) : pcfU (-(1 / 2)) z = cexp (-(1 / 4 * z ^ 2)) := by rw [(dlmf_12_7_1 z).1, (dlmf_12_7_1 z).2]
  have h := (dlmf_12_13_1 (-(1 / 2)) y (-w)).mul_left (cexp (-(1 / 2 * y * -w + 1 / 4 * (-w) ^ 2)))
  rw [hm, ← Complex.exp_add] at h
  have e : -(1 / 2 * y * -w + 1 / 4 * (-w) ^ 2) + -(1 / 4 * (y + -w) ^ 2) = -(1 / 4 * y ^ 2) + y * w - 1 / 2 * w ^ 2 := by ring
  rw [e] at h
  refine h.congr_fun fun m => ?_
  rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul, neg_neg, pcfDn, show -(1 / 2 : ℂ) - m = -(m : ℂ) - 1 / 2 by ring]

/-- `∫₀^∞s^{c−1}e^{−½s²/κ² − zs}ds = κ^cJ_c(κz)`. -/
theorem pcfJ_kappa (c z : ℂ) {κ : ℝ} (hκ : 0 < κ) : ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (c - 1) * cexp (-(1 / 2 * (s : ℂ) ^ 2 / (κ : ℂ) ^ 2 + z * s)) = (κ : ℂ) ^ c * pcfJ c (κ * z) := by
  have hκ' : (κ : ℂ) ≠ 0 := ofReal_ne_zero.2 hκ.ne'
  have h := integral_comp_mul_left_Ioi (fun s : ℝ => (s : ℂ) ^ (c - 1) * cexp (-(1 / 2 * (s : ℂ) ^ 2 / (κ : ℂ) ^ 2 + z * s))) 0 hκ
  rw [mul_zero, Complex.real_smul, ofReal_inv] at h
  have h2 : (∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (c - 1) * cexp (-(1 / 2 * (s : ℂ) ^ 2 / (κ : ℂ) ^ 2 + z * s))) =
      (κ : ℂ) * ∫ s in Ioi (0 : ℝ), ((κ * s : ℝ) : ℂ) ^ (c - 1) * cexp (-(1 / 2 * ((κ * s : ℝ) : ℂ) ^ 2 / (κ : ℂ) ^ 2 + z * ((κ * s : ℝ) : ℂ))) := by rw [h]; field_simp
  have hc : (κ : ℂ) ^ c = κ * (κ : ℂ) ^ (c - 1) := by nth_rw 1 [show c = 1 + (c - 1) by ring]; rw [cpow_add _ _ hκ', cpow_one]
  have h3 : (∫ s in Ioi (0 : ℝ), ((κ * s : ℝ) : ℂ) ^ (c - 1) * cexp (-(1 / 2 * ((κ * s : ℝ) : ℂ) ^ 2 / (κ : ℂ) ^ 2 + z * ((κ * s : ℝ) : ℂ)))) = (κ : ℂ) ^ (c - 1) * pcfJ c (κ * z) := by
    rw [pcfJ, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have e : (1 / 2 * ((κ * s : ℝ) : ℂ) ^ 2 / (κ : ℂ) ^ 2 + z * ((κ * s : ℝ) : ℂ)) = 1 / 2 * (s : ℂ) ^ 2 + κ * z * s := by push_cast; field_simp
    show ((κ * s : ℝ) : ℂ) ^ (c - 1) * cexp (-(1 / 2 * ((κ * s : ℝ) : ℂ) ^ 2 / (κ : ℂ) ^ 2 + z * ((κ * s : ℝ) : ℂ))) = _
    rw [e, ofReal_mul, Complex.ofReal_mul_cpow hκ.le]; ring
  rw [h2, h3, hc]; ring

/-- The right-hand side. -/
noncomputable def pcfAddR (a x y τ : ℂ) (κ : ℝ) : ℂ := (κ : ℂ) ^ (a + 1 / 2) * cexp (1 / 4 * ((κ * (x + τ * y)) ^ 2 - x ^ 2 - y ^ 2)) * pcfU a (κ * (x + τ * y))

theorem pcf_add_base {a : ℂ} (ha : -1 / 2 < a.re) (x y : ℂ) {τ : ℂ} (hτ : ‖τ‖ < 1) {κ : ℝ} (hκ : 0 < κ) (hκτ : (κ : ℂ) ^ 2 * (1 + τ ^ 2) = 1) : HasSum (pcfAddT a x y τ) (pcfAddR a x y τ κ) := by
  have hκ' : (κ : ℂ) ≠ 0 := ofReal_ne_zero.2 hκ.ne'
  have hσ : 0 < a.re + 1 / 2 := by linarith
  have hre (m : ℕ) : (a + 1 / 2 + m).re = a.re + 1 / 2 + m := by rw [show (a + 1 / 2 + m : ℂ) = a + ((1 / 2 + m : ℝ) : ℂ) by push_cast; ring, add_re, ofReal_re]; ring
  have hrem (m : ℕ) : 0 < (a + 1 / 2 + m).re := by rw [hre]; positivity
  set F : ℕ → ℝ → ℂ := fun m s => (-τ) ^ m / m ! * pcfDn m y * ((s : ℂ) ^ (a + 1 / 2 + m - 1) * cexp (-(1 / 2 * (s : ℂ) ^ 2 + x * s))) with hF
  have hFi (m : ℕ) : Integrable (F m) (volume.restrict (Ioi 0)) := (integrableOn_pcfJ (hrem m) x).const_mul _
  obtain ⟨ρ, hρ, hq⟩ := exists_rho hτ
  obtain ⟨C₁, hC₁, h1⟩ := exists_Mr_bound hσ ‖x‖ hρ
  obtain ⟨C₂, hC₂, h2⟩ := exists_pcfDn_bound y hρ
  have hsum : Summable fun m => ∫ s in Ioi (0 : ℝ), ‖F m s‖ := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _) (fun m => ?_) ((summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ ρ * ρ * ‖τ‖) hq).mul_left (C₂ * C₁))
    have hfm : (0 : ℝ) < (m ! : ℝ) := by exact_mod_cast m.factorial_pos
    have n1 : ‖(-τ) ^ m / m ! * pcfDn m y‖ ≤ ‖τ‖ ^ m / (m ! : ℝ) * (C₂ * ρ ^ m * √(m ! : ℝ)) := by
      rw [norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_natCast]; exact mul_le_mul_of_nonneg_left (h2 m) (by positivity)
    have n2 : ∫ s in Ioi (0 : ℝ), ‖(s : ℂ) ^ (a + 1 / 2 + m - 1) * cexp (-(1 / 2 * (s : ℂ) ^ 2 + x * s))‖ ≤ C₁ * ρ ^ m * √(m ! : ℝ) := by
      refine le_trans ?_ (h1 m)
      rw [← hre m]
      exact setIntegral_mono_on (μ := volume) (f := fun s : ℝ => ‖(s : ℂ) ^ (a + 1 / 2 + m - 1) * cexp (-(1 / 2 * (s : ℂ) ^ 2 + x * s))‖) (integrableOn_pcfJ (hrem m) x).norm (integrableOn_Mr (hrem m) _) measurableSet_Ioi fun s hs => norm_integrand_le_Mr _ x hs
    have hsq : √(m ! : ℝ) * √(m ! : ℝ) = (m ! : ℝ) := Real.mul_self_sqrt hfm.le
    simp only [hF, norm_mul ((-τ) ^ m / m ! * pcfDn m y)]
    rw [integral_const_mul]
    calc _ ≤ ‖τ‖ ^ m / (m ! : ℝ) * (C₂ * ρ ^ m * √(m ! : ℝ)) * (C₁ * ρ ^ m * √(m ! : ℝ)) := mul_le_mul n1 n2 (integral_nonneg fun _ => norm_nonneg _) (by positivity)
      _ = ‖τ‖ ^ m / (m ! : ℝ) * (C₂ * ρ ^ m * (C₁ * ρ ^ m)) * (√(m ! : ℝ) * √(m ! : ℝ)) := by ring
      _ = _ := by rw [hsq, mul_pow, mul_pow]; field_simp
  have hS := hasSum_integral_of_summable_integral_norm hFi hsum
  have hval : ∫ s in Ioi (0 : ℝ), ∑' m, F m s = cexp (-(1 / 4 * y ^ 2)) * ((κ : ℂ) ^ (a + 1 / 2) * pcfJ (a + 1 / 2) (κ * (x + τ * y))) := by
    rw [← pcfJ_kappa _ _ hκ, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hs)
    have h3 := (hasSum_pcfDn_gen y (-τ * s)).mul_left ((s : ℂ) ^ (a + 1 / 2 - 1) * cexp (-(1 / 2 * (s : ℂ) ^ 2 + x * s)))
    have h4 : HasSum (fun m => F m s) ((s : ℂ) ^ (a + 1 / 2 - 1) * cexp (-(1 / 2 * (s : ℂ) ^ 2 + x * s)) * cexp (-(1 / 4 * y ^ 2) + y * (-τ * s) - 1 / 2 * (-τ * s) ^ 2)) := by
      refine h3.congr_fun fun m => ?_
      simp only [hF]
      rw [show a + 1 / 2 + (m : ℂ) - 1 = (a + 1 / 2 - 1) + m by ring, cpow_add _ _ hs', cpow_natCast, mul_pow]; ring
    show ∑' m, F m s = _
    rw [h4.tsum_eq, mul_assoc, ← Complex.exp_add, mul_left_comm (cexp (-(1 / 4 * y ^ 2))), ← Complex.exp_add]
    congr 2
    have hq2 : (1 : ℂ) / (κ : ℂ) ^ 2 = 1 + τ ^ 2 := by rw [div_eq_iff (pow_ne_zero 2 hκ')]; linear_combination -hκτ
    rw [show 1 / 2 * (s : ℂ) ^ 2 / (κ : ℂ) ^ 2 = 1 / 2 * (s : ℂ) ^ 2 * (1 / (κ : ℂ) ^ 2) by ring, hq2]; ring
  rw [hval] at hS
  have hG : Gamma (1 / 2 + a) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by rw [show (1 / 2 + a : ℂ) = ((1 / 2 : ℝ) : ℂ) + a by push_cast; rfl, add_re, ofReal_re]; linarith)
  have hS2 := hS.mul_left (cexp (-(1 / 4 * x ^ 2)) / Gamma (1 / 2 + a))
  have hUX : pcfU a (κ * (x + τ * y)) = cexp (-(1 / 4 * (κ * (x + τ * y)) ^ 2)) / Gamma (1 / 2 + a) * pcfJ (a + 1 / 2) (κ * (x + τ * y)) := by
    rw [dlmf_12_5_1 ha, pcfJ, show a - 1 / 2 = a + 1 / 2 - 1 by ring]
  have hR : cexp (-(1 / 4 * x ^ 2)) / Gamma (1 / 2 + a) * (cexp (-(1 / 4 * y ^ 2)) * ((κ : ℂ) ^ (a + 1 / 2) * pcfJ (a + 1 / 2) (κ * (x + τ * y)))) = pcfAddR a x y τ κ := by
    have e : cexp (1 / 4 * ((κ * (x + τ * y)) ^ 2 - x ^ 2 - y ^ 2)) * cexp (-(1 / 4 * (κ * (x + τ * y)) ^ 2)) = cexp (-(1 / 4 * x ^ 2)) * cexp (-(1 / 4 * y ^ 2)) := by rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [pcfAddR, hUX]; linear_combination (-((κ : ℂ) ^ (a + 1 / 2) / Gamma (1 / 2 + a) * pcfJ (a + 1 / 2) (κ * (x + τ * y)))) * e
  rw [hR] at hS2
  refine hS2.congr_fun fun m => ?_
  simp only [hF]
  rw [integral_const_mul, pcfAddT, show Ring.choose (-a - 1 / 2) m * τ ^ m * pcfU (a + m) x * pcfDn m y = (Ring.choose (-a - 1 / 2) m * pcfU (a + m) x) * τ ^ m * pcfDn m y by ring, choose_mul_pcfU (by positivity) x, neg_pow τ m]
  show _ = _ / _ * (_ * pcfJ (a + 1 / 2 + m) x)
  field_simp

/-- `(m + 1)C(c, m + 1) = (c − m)C(c, m)`, `(c − m)C(c, m) = cC(c − 1, m)`, Pascal's rule. -/
theorem choose_rules (c : ℂ) (m : ℕ) : ((m : ℂ) + 1) * Ring.choose c (m + 1) = (c - m) * Ring.choose c m ∧ (c - m) * Ring.choose c m = c * Ring.choose (c - 1) m ∧ Ring.choose (c + 1) (m + 1) = Ring.choose c (m + 1) + Ring.choose c m := by
  have hm : (m ! : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast m.succ_ne_zero
  have r1 (c : ℂ) (m : ℕ) : ((m : ℂ) + 1) * Ring.choose c (m + 1) = (c - m) * Ring.choose c m := by
    have hm : (m ! : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast m.succ_ne_zero
    rw [choose_eq_ascPochhammer, choose_eq_ascPochhammer, ascPochhammer_succ_eval, Nat.factorial_succ, pow_succ]; push_cast; field_simp; ring
  have r2 (c : ℂ) (m : ℕ) : (c - m) * Ring.choose c m = c * Ring.choose (c - 1) m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast m.succ_ne_zero
      have h1 := r1 c m
      have h2 := r1 (c - 1) m
      refine mul_left_cancel₀ hm1 ?_
      push_cast
      linear_combination (c - m - 1) * h1 - c * h2 + (c - m - 1) * ih
  refine ⟨r1 c m, r2 c m, ?_⟩
  have h1 := r2 (c + 1) m
  have h2 := r1 (c + 1) m
  have h3 := r1 c m
  rw [add_sub_cancel_right] at h1
  refine mul_left_cancel₀ hm1 ?_
  linear_combination h2 + h1 - h3

theorem pcf_add_step {a x y τ : ℂ} (hτ : ‖τ‖ < 1) {κ : ℝ} (hκ : 0 < κ) (hκτ : (κ : ℂ) ^ 2 * (1 + τ ^ 2) = 1) (h0 : HasSum (pcfAddT a x y τ) (pcfAddR a x y τ κ))
    (h1 : HasSum (pcfAddT (a + 1) x y τ) (pcfAddR (a + 1) x y τ κ)) : HasSum (pcfAddT (a - 1) x y τ) (pcfAddR (a - 1) x y τ κ) := by
  have hκ' : (κ : ℂ) ≠ 0 := ofReal_ne_zero.2 hκ.ne'
  set c := -a - 1 / 2 with hc
  set g : ℕ → ℂ := fun m => Ring.choose c m * τ ^ (m + 1) * pcfU (a + m) x * pcfDn (m + 1) y with hg
  obtain ⟨G, hG⟩ := (summable_pcfAdd a x y hτ).2
  change HasSum g G at hG
  -- `τyS_a = G + cτ²S_{a+1}`
  have shift {f : ℕ → ℂ} {f' : ℕ → ℂ} {s : ℂ} (h : HasSum f s) (hz : f' 0 = 0) (he : ∀ m, f' (m + 1) = f m) : HasSum f' s := by
    have := (hasSum_nat_add_iff (f := f') 1).1 (h.congr_fun he)
    simpa [hz] using this
  have hch1 (m : ℕ) : Ring.choose (-(a + 1) - 1 / 2) m = Ring.choose (c - 1) m := by congr 1; rw [hc]; ring
  have hch2 (m : ℕ) : Ring.choose (-(a - 1) - 1 / 2) m = Ring.choose (c + 1) m := by congr 1; rw [hc]; ring
  have hDrec (m : ℕ) : y * pcfDn (m + 1) y = pcfDn (m + 2) y + (m + 1) * pcfDn m y := by
    have h : pcfDn (m + 2) y = y * pcfDn (m + 1) y - (m + 1) * pcfDn m y := (pcfD_rec y).1 m
    rw [h]; ring
  have hD0 : y * pcfDn 0 y = pcfDn 1 y := ((pcfD_rec y).2).symm
  have e1 : τ * y * pcfAddR a x y τ κ = G + c * τ ^ 2 * pcfAddR (a + 1) x y τ κ := by
    set l : ℕ → ℂ := fun m => τ * y * pcfAddT a x y τ m - g m with hl
    have hl0 : l 0 = 0 := by
      simp only [hl, hg, pcfAddT, ← hc]; push_cast
      linear_combination (Ring.choose c 0 * τ * pcfU (a + 0) x) * hD0
    have hl1 (m : ℕ) : l (m + 1) = c * τ ^ 2 * pcfAddT (a + 1) x y τ m := by
      obtain ⟨r1, r2, -⟩ := choose_rules c m
      simp only [hl, hg, pcfAddT, hch1, ← hc]
      rw [show a + 1 + (m : ℂ) = a + ((m + 1 : ℕ) : ℂ) by push_cast; ring]
      linear_combination (Ring.choose c (m + 1) * τ ^ (m + 2) * pcfU (a + ((m + 1 : ℕ) : ℂ)) x) * hDrec m + (τ ^ (m + 2) * pcfU (a + ((m + 1 : ℕ) : ℂ)) x * pcfDn m y) * (r1 + r2)
    have h2 := shift (h1.mul_left (c * τ ^ 2)) hl0 hl1
    have h3 := (h0.mul_left (τ * y)).sub hG
    linear_combination h3.unique h2
  -- `S_{a−1} = xS_a + G − cS_{a+1}`
  have h2 : HasSum (pcfAddT (a - 1) x y τ) (x * pcfAddR a x y τ κ + G - c * pcfAddR (a + 1) x y τ κ) := by
    set h : ℕ → ℂ := fun m => pcfAddT (a - 1) x y τ m - x * pcfAddT a x y τ m + c * pcfAddT (a + 1) x y τ m with hh
    have hU (m : ℕ) : x * pcfU (a + m) x = pcfU (a - 1 + m) x - (a + m + 1 / 2) * pcfU (a + 1 + m) x := by
      have := pcfU_three_term (a + m) x
      rw [show a + m - 1 = a - 1 + m by ring, show a + m + 1 = a + 1 + m by ring] at this; linear_combination this
    have hh0 : h 0 = 0 := by
      have r2 := (choose_rules c 0).2.1
      have := hU 0
      simp only [hh, pcfAddT, hch1, hch2, ← hc, Ring.choose_zero_right, pow_zero, one_mul] at this ⊢
      push_cast at this ⊢
      rw [hc]
      linear_combination (-pcfDn 0 y) * this
    have hh1 (m : ℕ) : h (m + 1) = g m := by
      obtain ⟨-, -, r3⟩ := choose_rules c m
      have r2 := (choose_rules c (m + 1)).2.1
      have := hU (m + 1)
      simp only [hh, hg, pcfAddT, hch1, hch2, ← hc]
      rw [r3, show a + (m : ℂ) = a - 1 + ((m + 1 : ℕ) : ℂ) by push_cast; ring]
      have hc' : -(a + ((m + 1 : ℕ) : ℂ) + 1 / 2) = c - ((m + 1 : ℕ) : ℂ) := by rw [hc]; ring
      linear_combination (-(Ring.choose c (m + 1) * τ ^ (m + 1) * pcfDn (m + 1) y)) * this - (Ring.choose c (m + 1) * τ ^ (m + 1) * pcfDn (m + 1) y * pcfU (a + 1 + ((m + 1 : ℕ) : ℂ)) x) * hc' -
        (τ ^ (m + 1) * pcfDn (m + 1) y * pcfU (a + 1 + ((m + 1 : ℕ) : ℂ)) x) * r2
    have h3 := shift hG hh0 hh1
    have h4 := (h3.add (h0.mul_left x)).sub (h1.mul_left c)
    rw [show G + x * pcfAddR a x y τ κ - c * pcfAddR (a + 1) x y τ κ = x * pcfAddR a x y τ κ + G - c * pcfAddR (a + 1) x y τ κ by ring] at h4
    refine h4.congr_fun fun m => ?_
    simp only [hh]; ring
  -- the right-hand side
  have hX := pcfU_three_term a (κ * (x + τ * y))
  have p1 : (κ : ℂ) ^ (a + 1 / 2) = (κ : ℂ) ^ (a - 1 + 1 / 2) * κ := by rw [show a + 1 / 2 = (a - 1 + 1 / 2) + 1 by ring, cpow_add _ _ hκ', cpow_one]
  have p2 : (κ : ℂ) ^ (a + 1 + 1 / 2) = (κ : ℂ) ^ (a - 1 + 1 / 2) * κ ^ 2 := by rw [show a + 1 + 1 / 2 = (a - 1 + 1 / 2) + 1 + 1 by ring, cpow_add _ _ hκ', cpow_add _ _ hκ', cpow_one]; ring
  have hR : x * pcfAddR a x y τ κ + G - c * pcfAddR (a + 1) x y τ κ = pcfAddR (a - 1) x y τ κ := by
    have e2 : G = τ * y * pcfAddR a x y τ κ - c * τ ^ 2 * pcfAddR (a + 1) x y τ κ := by linear_combination -e1
    rw [e2]; simp only [pcfAddR]; rw [p1, p2, hc]
    generalize (κ : ℂ) ^ (a - 1 + 1 / 2) = P
    generalize cexp (1 / 4 * ((κ * (x + τ * y)) ^ 2 - x ^ 2 - y ^ 2)) = E
    linear_combination P * E * hX + ((a + 1 / 2) * P * E * pcfU (a + 1) (κ * (x + τ * y))) * hκτ
  rwa [hR] at h2

/-- 12.13.5 in the variables `τ = tan t`, `κ = cos t`; all complex `a`, `x`, `y`. -/
theorem pcf_add_hasSum (a x y : ℂ) {τ : ℂ} (hτ : ‖τ‖ < 1) {κ : ℝ} (hκ : 0 < κ) (hκτ : (κ : ℂ) ^ 2 * (1 + τ ^ 2) = 1) : HasSum (pcfAddT a x y τ) (pcfAddR a x y τ κ) := by
  have key : ∀ n : ℕ, ∀ a : ℂ, -1 / 2 - n < a.re → HasSum (pcfAddT a x y τ) (pcfAddR a x y τ κ) := by
    intro n
    induction n with
    | zero => intro a ha; exact pcf_add_base (by simpa using ha) x y hτ hκ hκτ
    | succ n ih =>
      intro a ha
      push_cast at ha
      have h := pcf_add_step hτ hκ hκτ (ih (a + 1) (by rw [add_re, one_re]; linarith)) (ih (a + 1 + 1) (by rw [add_re, add_re, one_re]; linarith))
      rwa [add_sub_cancel_right] at h
  obtain ⟨n, hn⟩ := exists_nat_gt (-1 / 2 - a.re)
  exact key n a (by linarith)

/-- **DLMF 12.13.5** (corrected: the factor `(cos t)^{−a−½}` is missing in DLMF), `|t| < ¼π`, all complex `a`, `x`, `y`:
`U(a, x cos t + y sin t) = (cos t)^{−a−½}e^{¼(x sin t − y cos t)²}∑ₘC(−a − ½, m)(tan t)ᵐU(m + a, x)U(−m − ½, y)`. -/
theorem dlmf_12_13_5 (a x y : ℂ) {t : ℝ} (ht : |t| < π / 4) : HasSum (fun m : ℕ => (Real.cos t : ℂ) ^ (-a - 1 / 2) * cexp (1 / 4 * (x * Real.sin t - y * Real.cos t) ^ 2) *
      (Ring.choose (-a - 1 / 2) m * (Real.tan t : ℂ) ^ m * pcfU (m + a) x * pcfU (-m - 1 / 2) y)) (pcfU a (x * Real.cos t + y * Real.sin t)) := by
  have hπ := Real.pi_pos
  obtain ⟨t1, t2⟩ := abs_lt.1 ht
  have hκ : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hκ' : ((Real.cos t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hκ.ne'
  have hτ : ‖((Real.tan t : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt, ← Real.tan_pi_div_four, ← Real.tan_neg]
    exact ⟨Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) t1, Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) t2⟩
  have hts : Real.cos t * Real.tan t = Real.sin t := by rw [mul_comm]; exact Real.tan_mul_cos hκ.ne'
  have hts' : ((Real.cos t : ℝ) : ℂ) * ((Real.tan t : ℝ) : ℂ) = ((Real.sin t : ℝ) : ℂ) := by exact_mod_cast hts
  have hsc : ((Real.sin t : ℝ) : ℂ) ^ 2 + ((Real.cos t : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq t
  have hκτ : ((Real.cos t : ℝ) : ℂ) ^ 2 * (1 + ((Real.tan t : ℝ) : ℂ) ^ 2) = 1 := by rw [mul_add, ← mul_pow, hts']; linear_combination hsc
  have h := (pcf_add_hasSum a x y hτ hκ hκτ).mul_left ((Real.cos t : ℂ) ^ (-a - 1 / 2) * cexp (1 / 4 * (x * Real.sin t - y * Real.cos t) ^ 2))
  have hX : ((Real.cos t : ℝ) : ℂ) * (x + ((Real.tan t : ℝ) : ℂ) * y) = x * Real.cos t + y * Real.sin t := by linear_combination y * hts'
  have e : (Real.cos t : ℂ) ^ (-a - 1 / 2) * cexp (1 / 4 * (x * Real.sin t - y * Real.cos t) ^ 2) * pcfAddR a x y (Real.tan t : ℝ) (Real.cos t) = pcfU a (x * Real.cos t + y * Real.sin t) := by
    have p : (Real.cos t : ℂ) ^ (-a - 1 / 2) * (Real.cos t : ℂ) ^ (a + 1 / 2) = 1 := by rw [← cpow_add _ _ hκ', show -a - 1 / 2 + (a + 1 / 2) = 0 by ring, cpow_zero]
    have q : cexp (1 / 4 * (x * Real.sin t - y * Real.cos t) ^ 2) * cexp (1 / 4 * ((x * Real.cos t + y * Real.sin t) ^ 2 - x ^ 2 - y ^ 2)) = 1 := by
      have e0 : 1 / 4 * (x * Real.sin t - y * Real.cos t) ^ 2 + 1 / 4 * ((x * Real.cos t + y * Real.sin t) ^ 2 - x ^ 2 - y ^ 2) = 0 := by linear_combination (1 / 4 * (x ^ 2 + y ^ 2)) * hsc
      rw [← Complex.exp_add, e0, Complex.exp_zero]
    rw [pcfAddR, hX]
    calc _ = ((Real.cos t : ℂ) ^ (-a - 1 / 2) * (Real.cos t : ℂ) ^ (a + 1 / 2)) * (cexp (1 / 4 * (x * Real.sin t - y * Real.cos t) ^ 2) * cexp (1 / 4 * ((x * Real.cos t + y * Real.sin t) ^ 2 - x ^ 2 - y ^ 2))) *
        pcfU a (x * Real.cos t + y * Real.sin t) := by ring
      _ = _ := by rw [p, q, one_mul, one_mul]
  rw [e] at h
  refine h.congr_fun fun m => ?_
  rw [pcfAddT, pcfDn, add_comm a (m : ℂ)]

end Azurite.DLMF
