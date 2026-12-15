/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12WConj

@[expose] public section

/-!
# DLMF 8.12.7 for complex `a` and complex `λ`

**`dlmf_8_12_7_surface`**: for `δ ∈ (0, π/2]` and `K` there are `C`, `A₀` such that for all `a`
with `|a| ≥ A₀`, `|ph a| ≤ π − δ` and all `w = ln λ` with `|ph a + ℑw| ≤ π` (that is, `z = λa`
with principal phase, `ph λ = ph z − ph a`, including both sides of the cut),

`|S(a, η) − e^{−aη²/2}/(2πa)^{1/2} ∑_{k<K} c_k(η) a^{−k}| ≤ C |a|^{−K} |e^{−aη²/2}/(2πa)^{1/2}|`.

**`dlmf_8_12_7_complex`** is the same statement for `Q(a, z)`, `z` in the cut plane.

DLMF states the expansion "uniformly with respect to `λ` in the sector `|ph λ| ≤ 2π − δ`". With
`|ph a| ≤ π − δ` and principal `z` this is the range of `ph λ = ph z − ph a`; for a fixed `a` the
expansion does *not* hold on the whole sector `|ph λ| ≤ 2π − δ` (see `docs/dlmf_errata.md`).

`etaCW_ofReal`, `etaW_ofReal`: for real `w` the functions are `c_k(λ)`, `η(λ)` of
`Section12.lean`, `Section12Coeff.lean` at `λ = e^w`.
-/

open Complex Filter Topology Set Metric
open scoped Real Nat ComplexConjugate

namespace Azurite.DLMF

/-! ### The functions on the real axis -/

theorem etaQW_ofReal (k : ℕ) (t : ℝ) : etaQW k t = etaQ k (cexp t) := by
  by_cases h0 : t = 0
  · subst h0; simp [etaQW]
  · have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast h0
    have hmem : cexp (t : ℂ) ∈ etaDom' := by
      rw [← Complex.ofReal_exp]; exact ofReal_mem_etaDom' (Real.exp_pos t)
    have hne : cexp (t : ℂ) ≠ 1 := by
      rw [← Complex.ofReal_exp]
      intro h
      have : Real.exp t = 1 := by exact_mod_cast h
      exact h0 ((Real.exp_eq_one_iff t).mp this)
    rw [etaQW_of_ne k ht0, evalEW_eq_evalE _ (etaW_ofReal t), etaQ_eq_evalE k ⟨hmem, hne⟩]

/-- For real `w`, `etaCW k w = c_k(e^w)`. -/
theorem etaCW_ofReal (k : ℕ) (t : ℝ) : etaCW k t = etaC k (cexp t) := by
  unfold etaCW etaC
  exact Finset.sum_congr rfl fun j _ => by rw [etaQW_ofReal]

/-! ### The standing hypotheses hold in the sector -/

theorem exists_remCtx {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (K : ℕ) :
    ∃ (C₀ R : ℝ) (N : ℕ), 0 ≤ C₀ ∧ ∀ a : ℂ, |arg a| ≤ π - δ → 1 ≤ ‖a‖ → R ≤ ‖a‖ →
      RemCtx a K δ (C₀ * ‖a‖⁻¹ ^ K) N := by
  obtain ⟨Cρ, R, hCρ0, hρ⟩ := cRho_bound_sector hδ (by linarith [Real.pi_pos]) K
  obtain ⟨M, hM0, hM⟩ := etaCW_bound_strip K hδ
  obtain ⟨C₂, N, hC₂0, hC₂⟩ := etaCW_bound_left K
  refine ⟨Cρ + M + 2 * C₂, R, N, by positivity, fun a harg hA hR => ?_⟩
  have ha : a ≠ 0 := fun h => by rw [h] at hA; simp at hA; linarith
  have hA0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
  set P := ‖a‖⁻¹ ^ K with hP
  have hP0 : 0 ≤ P := by positivity
  have hinv : ‖a‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA
  have hρ' : ‖cRho a K‖ ≤ Cρ * P := by
    refine (hρ a harg hR).trans ?_
    rw [pow_succ, hP]
    have : ‖a‖⁻¹ ^ K * ‖a‖⁻¹ ≤ ‖a‖⁻¹ ^ K * 1 := mul_le_mul_of_nonneg_left hinv hP0
    nlinarith
  have hnorm : ∀ w : ℂ, ‖remB a K w‖ ≤ Cρ * P + ‖(cexp w - 1) * etaCW K w‖ * P := by
    intro w
    rw [remB]
    refine (norm_add_le _ _).trans (add_le_add hρ' (le_of_eq ?_))
    rw [norm_mul, norm_pow, norm_inv]
  refine ⟨ha, gamma_ne_zero_of_arg ha (by linarith), hA, by positivity, hδ, fun w hw => ?_,
    fun w hw => ?_⟩
  · have h1 := (hM w hw).2
    have hs1 : 1 ≤ Real.sqrt (1 + Real.exp w.re) :=
      Real.one_le_sqrt.mpr (by linarith [Real.exp_pos w.re])
    calc ‖remB a K w‖ ≤ Cρ * P + ‖(cexp w - 1) * etaCW K w‖ * P := hnorm w
      _ ≤ Cρ * P * Real.sqrt (1 + Real.exp w.re) +
          M * Real.sqrt (1 + Real.exp w.re) * P := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_right h1 hP0)
          exact le_mul_of_one_le_right (by positivity) hs1
      _ ≤ (Cρ + M + 2 * C₂) * P * Real.sqrt (1 + Real.exp w.re) := by
          have : 0 ≤ 2 * C₂ * P * Real.sqrt (1 + Real.exp w.re) := by positivity
          nlinarith
  · have h1 := hC₂ w hw
    have hx3 : Real.exp w.re ≤ 1 / 3 := (Real.exp_le_exp.mpr hw).trans exp_neg_two_le
    have hμ : ‖cexp w - 1‖ ≤ 2 := (norm_exp_sub_one_le w).trans (by linarith)
    have hv1 : 1 ≤ (1 + |w.im|) ^ N := one_le_pow₀ (by linarith [abs_nonneg w.im])
    have h2 : ‖(cexp w - 1) * etaCW K w‖ ≤ 2 * (C₂ * (1 + |w.im|) ^ N) := by
      rw [norm_mul]
      exact mul_le_mul hμ h1 (norm_nonneg _) (by norm_num)
    calc ‖remB a K w‖ ≤ Cρ * P + ‖(cexp w - 1) * etaCW K w‖ * P := hnorm w
      _ ≤ Cρ * P * (1 + |w.im|) ^ N + 2 * (C₂ * (1 + |w.im|) ^ N) * P := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_right h2 hP0)
          exact le_mul_of_one_le_right (by positivity) hv1
      _ ≤ (Cρ + M + 2 * C₂) * P * (1 + |w.im|) ^ N := by
          have : 0 ≤ M * P * (1 + |w.im|) ^ N := by positivity
          nlinarith

/-! ### The main bound -/

theorem remC_mul_inv {a : ℂ} (ha : a ≠ 0) :
    remC a * ‖a‖⁻¹ = 1 / ‖2 * (Real.sqrt π : ℂ) * halfSqrt a‖ := by
  have hA0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hpi : (0 : ℝ) < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hs : 0 < Real.sqrt (‖a‖ / 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (‖a‖ / 2) ^ 2 = ‖a‖ / 2 := Real.sq_sqrt (by positivity)
  rw [remC, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg hpi.le, norm_halfSqrt]
  field_simp
  nlinarith

theorem exp_neg_le_pow {s : ℝ} (hs : 0 < s) (n : ℕ) {A : ℝ} (hA : 0 < A) :
    Real.exp (-(s * A)) ≤ n ! / s ^ n * A⁻¹ ^ n := by
  have h := Real.pow_div_factorial_le_exp (s * A) (by positivity) n
  rw [div_le_iff₀ (by positivity)] at h
  have hpos : 0 < (s * A) ^ n := by positivity
  have e : (n ! : ℝ) / s ^ n * A⁻¹ ^ n = n ! / (s * A) ^ n := by
    rw [mul_pow, inv_pow]; field_simp
  rw [e, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hpos, one_mul]
  linarith

/-- **The remainder bound for `ph a ≥ 0`.** -/
theorem remainder_bound_nonneg {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (K : ℕ) :
    ∃ C A₀ : ℝ, 0 ≤ C ∧ 1 ≤ A₀ ∧ ∀ a w : ℂ, A₀ ≤ ‖a‖ → 0 ≤ arg a → arg a ≤ π - δ →
      |arg a + w.im| ≤ π →
      ‖etaRW a K w‖ ≤ C * ‖a‖⁻¹ ^ K * ‖gaussEW a w‖ / ‖2 * (Real.sqrt π : ℂ) * halfSqrt a‖ := by
  obtain ⟨C₀, R, N, hC₀0, hctx⟩ := exists_remCtx hδ hδ' (K + 1)
  obtain ⟨M₀, hM₀0, hM₀⟩ := etaCW_bound_strip K hδ
  have hσ := sig_pos hδ hδ'
  have hpi : (0 : ℝ) < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hJ0 : 0 ≤ Jm δ N + 2 := by
    have hup : 0 ≤ upJ (sig δ) N := by unfold upJ; positivity
    have hlen := lenH_nonneg hδ hδ'
    unfold Jm
    positivity
  set Cσ := ((K + 2)! : ℝ) / (3 * sig δ) ^ (K + 2) with hCσ
  have hCσ0 : 0 ≤ Cσ := by positivity
  refine ⟨C₀ * (Jm δ N + 2) + 2 * Real.sqrt π * Cσ + M₀, max 1 R, by positivity, le_max_left _ _,
    fun a w hA hθ0 hθ hw => ?_⟩
  have hA1 : 1 ≤ ‖a‖ := le_trans (le_max_left _ _) hA
  have hAR : R ≤ ‖a‖ := le_trans (le_max_right _ _) hA
  have ha : a ≠ 0 := fun h => by rw [h] at hA1; simp at hA1; linarith
  have hA0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have h := hctx a (by rw [abs_of_nonneg hθ0]; exact hθ) hA1 hAR
  have hz := zoneL h hδ' hθ0 hθ (u := w.re) (ψ := arg a + w.im) hw
  have hwOf : wOf (arg a) w.re (arg a + w.im) = w := by
    apply Complex.ext <;> simp [wOf]
  unfold Bd at hz
  rw [hwOf, ← norm_gaussEW_wOf ha, hwOf] at hz
  set G := ‖gaussEW a w‖ with hG
  have hG0 : 0 ≤ G := norm_nonneg _
  set qn := ‖2 * (Real.sqrt π : ℂ) * halfSqrt a‖ with hqn
  have hqn0 : 0 < qn := by
    rw [hqn]
    exact norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero two_ne_zero
      (by exact_mod_cast hpi.ne')) (halfSqrt_ne_zero ha))
  set P := ‖a‖⁻¹ ^ K with hP
  have hP0 : 0 ≤ P := by positivity
  have hinv : ‖a‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA1
  have hkey := remC_mul_inv ha
  rw [← hqn] at hkey
  -- the three contributions
  have h1 : remC a * (C₀ * ‖a‖⁻¹ ^ (K + 1)) * (Jm δ N + 2) = C₀ * (Jm δ N + 2) * P / qn := by
    rw [pow_succ, ← hP]
    have : remC a * (C₀ * (P * ‖a‖⁻¹)) * (Jm δ N + 2) =
        C₀ * (Jm δ N + 2) * P * (remC a * ‖a‖⁻¹) := by ring
    rw [this, hkey]; ring
  have h2 : Real.exp (-(3 * sig δ * ‖a‖)) ≤ 2 * Real.sqrt π * Cσ * P / qn := by
    have hb := exp_neg_le_pow (by positivity : 0 < 3 * sig δ) (K + 2) hA0
    rw [← hCσ] at hb
    have hqle : qn ≤ 2 * Real.sqrt π * ‖a‖ := by
      rw [hqn, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hpi.le, norm_halfSqrt]
      have : Real.sqrt (‖a‖ / 2) ≤ ‖a‖ := by
        rw [Real.sqrt_le_iff]; constructor
        · linarith
        · nlinarith
      nlinarith
    have hpow : ‖a‖⁻¹ ^ (K + 2) = P * ‖a‖⁻¹ * ‖a‖⁻¹ := by rw [hP]; ring
    have hle1 : ‖a‖⁻¹ * ‖a‖⁻¹ ≤ ‖a‖⁻¹ := by
      have := mul_le_mul_of_nonneg_left hinv (inv_nonneg.mpr hA0.le)
      linarith
    have hinvq : ‖a‖⁻¹ ≤ 2 * Real.sqrt π / qn := by
      rw [le_div_iff₀ hqn0, inv_mul_le_iff₀ hA0]
      linarith
    calc Real.exp (-(3 * sig δ * ‖a‖)) ≤ Cσ * ‖a‖⁻¹ ^ (K + 2) := hb
      _ = Cσ * P * (‖a‖⁻¹ * ‖a‖⁻¹) := by rw [hpow]; ring
      _ ≤ Cσ * P * ‖a‖⁻¹ := mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ ≤ Cσ * P * (2 * Real.sqrt π / qn) := mul_le_mul_of_nonneg_left hinvq (by positivity)
      _ = _ := by ring
  have hstrip : |w.im| ≤ 2 * π - δ := by
    have h1 : |w.im| ≤ |arg a + w.im| + |arg a| := by
      have := abs_sub (arg a + w.im) (arg a)
      simpa using this
    rw [abs_of_nonneg hθ0] at h1
    linarith
  have h3 : ‖gaussEW a w / (2 * (Real.sqrt π : ℂ) * halfSqrt a) * (etaCW K w * a⁻¹ ^ K)‖ ≤
      M₀ * P * G / qn := by
    rw [norm_mul, norm_div, ← hqn, ← hG, norm_mul, norm_pow, norm_inv, ← hP]
    have := (hM₀ w hstrip).1
    calc G / qn * (‖etaCW K w‖ * P) ≤ G / qn * (M₀ * P) := by gcongr
      _ = _ := by ring
  have hsplit : etaRW a K w = etaRW a (K + 1) w +
      gaussEW a w / (2 * (Real.sqrt π : ℂ) * halfSqrt a) * (etaCW K w * a⁻¹ ^ K) := by
    rw [etaRW, etaRW, Finset.sum_range_succ]; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hz' : ‖etaRW a (K + 1) w‖ ≤
      (C₀ * (Jm δ N + 2) * P / qn + 2 * Real.sqrt π * Cσ * P / qn) * G := by
    refine hz.trans (mul_le_mul_of_nonneg_right ?_ hG0)
    rw [h1]
    linarith
  calc ‖etaRW a (K + 1) w‖ +
        ‖gaussEW a w / (2 * (Real.sqrt π : ℂ) * halfSqrt a) * (etaCW K w * a⁻¹ ^ K)‖
      ≤ (C₀ * (Jm δ N + 2) * P / qn + 2 * Real.sqrt π * Cσ * P / qn) * G + M₀ * P * G / qn :=
        add_le_add hz' h3
    _ = _ := by ring

/-- **DLMF 8.12.7 on the Riemann surface**, for complex `a` in `|ph a| ≤ π − δ` and
`w = ln λ` with `|ph a + ℑw| ≤ π`. -/
theorem dlmf_8_12_7_surface {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (K : ℕ) :
    ∃ C A₀ : ℝ, 0 ≤ C ∧ 1 ≤ A₀ ∧ ∀ a w : ℂ, A₀ ≤ ‖a‖ → |arg a| ≤ π - δ →
      |arg a + w.im| ≤ π →
      ‖etaSW a w - gaussEW a w / (2 * (Real.sqrt π : ℂ) * halfSqrt a) *
          ∑ k ∈ Finset.range K, etaCW k w * a⁻¹ ^ k‖ ≤
        C * ‖a‖⁻¹ ^ K * ‖gaussEW a w / (2 * (Real.sqrt π : ℂ) * halfSqrt a)‖ := by
  obtain ⟨C, A₀, hC0, hA₀, hmain⟩ := remainder_bound_nonneg hδ hδ' K
  refine ⟨C, A₀, hC0, hA₀, fun a w hA harg hw => ?_⟩
  have hA1 : 1 ≤ ‖a‖ := hA₀.trans hA
  have ha : a ≠ 0 := fun h => by rw [h] at hA1; simp at hA1; linarith
  have hπ : arg a ≠ π := fun h => by
    rw [h, abs_of_pos Real.pi_pos] at harg; linarith
  rw [norm_div]
  show ‖etaRW a K w‖ ≤ _
  rw [← mul_div_assoc]
  rcases le_total 0 (arg a) with h0 | h0
  · exact hmain a w hA h0 (by rwa [abs_of_nonneg h0] at harg) hw
  · have hwΩ : w ∈ etaOm := by
      left
      have h1 : |w.im| ≤ |arg a + w.im| + |arg a| := by
        have := abs_sub (arg a + w.im) (arg a)
        simpa using this
      linarith
    have hargc : arg (conj a) = -arg a := by simp [Complex.arg_conj, hπ]
    have := hmain (conj a) (conj w) (by rwa [Complex.norm_conj]) (by rw [hargc]; linarith)
      (by rw [hargc]; rwa [abs_of_nonpos h0] at harg)
      (by rw [hargc, Complex.conj_im, ← neg_add, abs_neg]; exact hw)
    rwa [etaRW_conj ha hπ K hwΩ, gaussEW_conj, halfSqrt_conj ha hπ, Complex.norm_conj,
      Complex.norm_conj, Complex.norm_conj, ← Complex.conj_ofReal, ← conj_two, ← map_mul,
      ← map_mul, Complex.norm_conj] at this

/-- **DLMF 8.12.7** for complex `a` (`|ph a| ≤ π − δ`) and `z` in the cut plane, with
`ln λ = ln z − ln a`: `Q(a, z) = ½ erfc(η(a/2)^{1/2}) + S`,
`S = e^{−aη²/2}/(2πa)^{1/2} (∑_{k<K} c_k(η) a^{−k} + O(a^{−K}))` uniformly in `z`. -/
theorem dlmf_8_12_7_complex {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (K : ℕ) :
    ∃ C A₀ : ℝ, 0 ≤ C ∧ 1 ≤ A₀ ∧ ∀ a z : ℂ, A₀ ≤ ‖a‖ → |arg a| ≤ π - δ → z ∈ slitPlane →
      ‖incGammaQ a z - erfc (etaW (Complex.log z - Complex.log a) * halfSqrt a) / 2 -
          gaussEW a (Complex.log z - Complex.log a) / (2 * (Real.sqrt π : ℂ) * halfSqrt a) *
            ∑ k ∈ Finset.range K, etaCW k (Complex.log z - Complex.log a) * a⁻¹ ^ k‖ ≤
        C * ‖a‖⁻¹ ^ K *
          ‖gaussEW a (Complex.log z - Complex.log a) / (2 * (Real.sqrt π : ℂ) * halfSqrt a)‖ := by
  obtain ⟨C, A₀, hC0, hA₀, hmain⟩ := dlmf_8_12_7_surface hδ hδ' K
  refine ⟨C, A₀, hC0, hA₀, fun a z hA harg hz => ?_⟩
  set w := Complex.log z - Complex.log a with hw
  have him : arg a + w.im = arg z := by
    rw [hw, sub_im, log_im, log_im]; ring
  have h := hmain a w hA harg (by rw [him]; exact abs_arg_le_pi z)
  have hQ : etaQU a w = incGammaQ a z := by
    rw [etaQU, incGammaQ, hw, add_sub_cancel, incGammaUpperW_log a hz]
  rwa [etaSW, hQ] at h

end Azurite.DLMF
