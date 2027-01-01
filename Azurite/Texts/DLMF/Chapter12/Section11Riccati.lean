/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section11Revert
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section

/-!
# The Riccati equation for `Ai/Ai′`, `Ai′/Ai` near a zero, and the scaled zero equation (for DLMF 12.11.4, 12.11.7)

`ρ′ = 1 + W(kθ − (x + mWθ)ρ²)`, `ρ(0) = 0`: the Picard iterates `ric k m j` are polynomials in `x`, `W`, `θ`, and `ρ − ric k m j = O(W^j)` (`ric_error`).
With them the equation `ρ𝒜 + ℬ = 0`, `𝒜 ∼ ∑a_s(Z)om^s`, `ℬ ∼ ∑b_s(Z)om^s` is of the type of `revert_expansion` (`zero_revert`).
-/

open Filter Topology Set
open scoped ContDiff

namespace Azurite.DLMF

/-- Evaluation of a polynomial in `θ` with coefficients in `ℝ[x, W]`. -/
noncomputable def ricEval (p : Polynomial (MvPolynomial (Fin 2) ℝ)) (q : (ℝ × ℝ) × ℝ) : ℝ := (p.map (MvPolynomial.eval ![q.1.1, q.1.2])).eval q.2

theorem contDiff_ricEval (p : Polynomial (MvPolynomial (Fin 2) ℝ)) : ContDiff ℝ ∞ (ricEval p) := by
  have hc (c : MvPolynomial (Fin 2) ℝ) : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => MvPolynomial.eval ![q.1.1, q.1.2] c := by
    induction c using MvPolynomial.induction_on with
    | C a => simpa using contDiff_const
    | add p q hp hq => simpa using hp.add hq
    | mul_X p i hp =>
      have h1 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => (![q.1.1, q.1.2] : Fin 2 → ℝ) i := by
        fin_cases i
        · show ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => q.1.1
          fun_prop
        · show ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => q.1.2
          fun_prop
      simpa using hp.mul h1
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have : ricEval (p + q) = fun x => ricEval p x + ricEval q x := by ext x; simp [ricEval]
    rw [this]; exact hp.add hq
  | monomial n c =>
    have : ricEval (Polynomial.monomial n c) = fun q => MvPolynomial.eval ![q.1.1, q.1.2] c * q.2 ^ n := by ext x; simp [ricEval]
    rw [this]; exact (hc c).mul (contDiff_snd.pow n)

theorem exists_poly_anti (p : Polynomial (MvPolynomial (Fin 2) ℝ)) : ∃ q : Polynomial (MvPolynomial (Fin 2) ℝ), Polynomial.derivative q = p ∧ q.coeff 0 = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, h1, h2⟩ := hp
    obtain ⟨Q, h3, h4⟩ := hq
    exact ⟨P + Q, by simp [h1, h3], by simp [h2, h4]⟩
  | monomial n c =>
    refine ⟨Polynomial.monomial (n + 1) (c * MvPolynomial.C (1 / ((n : ℝ) + 1))), ?_, by simp [Polynomial.coeff_monomial]⟩
    rw [Polynomial.derivative_monomial, Nat.add_sub_cancel, mul_assoc, show ((n + 1 : ℕ) : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C ((n + 1 : ℕ) : ℝ) by simp, ← MvPolynomial.C_mul]
    rw [show (1 / ((n : ℝ) + 1) * ((n + 1 : ℕ) : ℝ)) = 1 by push_cast; field_simp, MvPolynomial.C_1, mul_one]

noncomputable def polyAnti (p : Polynomial (MvPolynomial (Fin 2) ℝ)) : Polynomial (MvPolynomial (Fin 2) ℝ) := (exists_poly_anti p).choose

/-- The Picard iterates as polynomials. -/
noncomputable def ricP (k m : ℝ) : ℕ → Polynomial (MvPolynomial (Fin 2) ℝ)
  | 0 => 0
  | j + 1 => polyAnti (1 + Polynomial.C (MvPolynomial.X 1) * (Polynomial.C (MvPolynomial.C k) * Polynomial.X -
      (Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C m * MvPolynomial.X 1) * Polynomial.X) * ricP k m j ^ 2))

noncomputable def ric (k m : ℝ) (j : ℕ) : (ℝ × ℝ) × ℝ → ℝ := ricEval (ricP k m j)

theorem ric_zero (k m : ℝ) (q : (ℝ × ℝ) × ℝ) : ric k m 0 q = 0 := by simp [ric, ricP, ricEval]
theorem ric_at_zero (k m : ℝ) (j : ℕ) (q : ℝ × ℝ) : ric k m j (q, 0) = 0 := by
  rcases j with _ | j
  · exact ric_zero _ _ _
  · have h := (exists_poly_anti (1 + Polynomial.C (MvPolynomial.X 1) * (Polynomial.C (MvPolynomial.C k) * Polynomial.X -
      (Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C m * MvPolynomial.X 1) * Polynomial.X) * ricP k m j ^ 2))).choose_spec.2
    rw [ric, ricEval, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, ricP, polyAnti, h, map_zero]

theorem hasDerivAt_ric (k m : ℝ) (j : ℕ) (x W θ : ℝ) :
    HasDerivAt (fun θ => ric k m (j + 1) ((x, W), θ)) (1 + W * (k * θ - (x + m * W * θ) * ric k m j ((x, W), θ) ^ 2)) θ := by
  have h := (exists_poly_anti (1 + Polynomial.C (MvPolynomial.X 1) * (Polynomial.C (MvPolynomial.C k) * Polynomial.X -
      (Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C m * MvPolynomial.X 1) * Polynomial.X) * ricP k m j ^ 2))).choose_spec.1
  have h2 := ((ricP k m (j + 1)).map (MvPolynomial.eval ![x, W])).hasDerivAt θ
  refine h2.congr_deriv ?_
  rw [Polynomial.derivative_map, ricP, polyAnti, h]
  simp [ric, ricEval]

theorem ric_W_zero (k m : ℝ) {j : ℕ} (hj : 1 ≤ j) (x θ : ℝ) : ric k m j ((x, 0), θ) = θ := by
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hd (τ : ℝ) : HasDerivAt (fun θ => ric k m (j + 1) ((x, 0), θ) - θ) 0 τ := ((hasDerivAt_ric k m j x 0 τ).sub (hasDerivAt_id τ)).congr_deriv (by ring)
  have := is_const_of_deriv_eq_zero (fun τ => (hd τ).differentiableAt) (fun τ => (hd τ).deriv) θ 0
  simp only [ric_at_zero, sub_zero] at this; linarith

theorem ric_bound (k m : ℝ) (j : ℕ) (M : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x W θ : ℝ, |x| ≤ M → |W| ≤ M → |θ| ≤ M → |ric k m j ((x, W), θ)| ≤ B := by
  have hc : ContinuousOn (ric k m j) ((Icc (-M) M ×ˢ Icc (-M) M) ×ˢ Icc (-M) M) := (contDiff_ricEval _).continuous.continuousOn
  obtain ⟨B, hB⟩ := ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).exists_bound_of_continuousOn hc
  exact ⟨max B 0, le_max_right _ _, fun x W θ h1 h2 h3 => (hB ((x, W), θ) ⟨⟨abs_le.1 h1, abs_le.1 h2⟩, abs_le.1 h3⟩).trans (le_max_left _ _)⟩

/-- One Picard step: two functions `u`, `v` with `u′ = 1 + W(kτ − (x + mWτ)r²)`, `v′ = 1 + W(kτ − (x + mWτ)s²)`. -/
theorem picard_step {k m x W θ M B E : ℝ} {u v r s : ℝ → ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E) (hx : |x| ≤ M) (hW : |W| ≤ 1) (hθ : |θ| ≤ M) (h0 : u 0 = v 0)
    (hu : ∀ τ ∈ uIcc 0 θ, HasDerivAt u (1 + W * (k * τ - (x + m * W * τ) * r τ ^ 2)) τ) (hv : ∀ τ ∈ uIcc 0 θ, HasDerivAt v (1 + W * (k * τ - (x + m * W * τ) * s τ ^ 2)) τ)
    (hr : ∀ τ ∈ uIcc 0 θ, |r τ| ≤ B) (hs : ∀ τ ∈ uIcc 0 θ, |s τ| ≤ B) (hrs : ∀ τ ∈ uIcc 0 θ, |r τ - s τ| ≤ E) :
    ∀ τ ∈ uIcc 0 θ, |u τ - v τ| ≤ (M + |m| * M) * (2 * B) * M * E * |W| := by
  intro τ hτ
  have hsub : uIcc 0 τ ⊆ uIcc 0 θ := uIcc_subset_uIcc_left hτ
  have hB : 0 ≤ B := (abs_nonneg _).trans (hr 0 left_mem_uIcc)
  have habs (σ : ℝ) (hσ : σ ∈ uIcc 0 θ) : |σ| ≤ M := by have := abs_sub_left_of_mem_uIcc hσ; rw [sub_zero, sub_zero] at this; exact this.trans hθ
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun σ => u σ - v σ) (s := uIcc 0 τ) (C := (M + |m| * M) * (2 * B) * E * |W|) (x := 0) (y := τ)
    (fun σ hσ => ((hu σ (hsub hσ)).sub (hv σ (hsub hσ))).hasDerivWithinAt) (fun σ hσ => ?_) (convex_uIcc 0 τ) left_mem_uIcc right_mem_uIcc
  · simp only [h0, sub_self, sub_zero, Real.norm_eq_abs] at hmv
    refine hmv.trans ((mul_le_mul_of_nonneg_left (habs τ hτ) (by positivity)).trans_eq (by ring))
  · have e : 1 + W * (k * σ - (x + m * W * σ) * r σ ^ 2) - (1 + W * (k * σ - (x + m * W * σ) * s σ ^ 2)) = -((x + m * W * σ) * (r σ + s σ) * (r σ - s σ) * W) := by ring
    have hσ' := hsub hσ
    rw [e, Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_mul]
    have b1 : |x + m * W * σ| ≤ M + |m| * M := by
      refine (abs_add_le _ _).trans (add_le_add hx ?_)
      rw [abs_mul, abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg m)
      exact (mul_le_mul hW (habs σ hσ') (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
    have b2 : |r σ + s σ| ≤ 2 * B := (abs_add_le _ _).trans (by linarith [hr σ hσ', hs σ hσ'])
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul b1 b2 (abs_nonneg _) (by positivity)) (hrs σ hσ') (abs_nonneg _) (by positivity)) (abs_nonneg W)

theorem ric_cons (k m : ℝ) (j : ℕ) (M : ℝ) (hM : 1 ≤ M) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x W θ : ℝ, |x| ≤ M → |W| ≤ 1 → |θ| ≤ M → |ric k m (j + 1) ((x, W), θ) - ric k m j ((x, W), θ)| ≤ C * |W| ^ j := by
  induction j with
  | zero =>
    obtain ⟨B, hB, h⟩ := ric_bound k m 1 M
    exact ⟨B, hB, fun x W θ h1 h2 h3 => by rw [ric_zero, sub_zero, pow_zero, mul_one]; exact h x W θ h1 (h2.trans hM) h3⟩
  | succ j ih =>
    obtain ⟨C, hC, h⟩ := ih
    obtain ⟨B₁, hB₁, h1⟩ := ric_bound k m j M
    obtain ⟨B₂, hB₂, h2⟩ := ric_bound k m (j + 1) M
    refine ⟨(M + |m| * M) * (2 * (B₁ + B₂)) * M * C, by positivity, fun x W θ hx hW hθ => ?_⟩
    have habs (σ : ℝ) (hσ : σ ∈ uIcc 0 θ) : |σ| ≤ M := by have := abs_sub_left_of_mem_uIcc hσ; rw [sub_zero, sub_zero] at this; exact this.trans hθ
    have := picard_step (k := k) (m := m) (x := x) (W := W) (θ := θ) (M := M) (B := B₁ + B₂) (E := C * |W| ^ j) (u := fun τ => ric k m (j + 1 + 1) ((x, W), τ)) (v := fun τ => ric k m (j + 1) ((x, W), τ))
      (r := fun τ => ric k m (j + 1) ((x, W), τ)) (s := fun τ => ric k m j ((x, W), τ)) (by linarith) (by positivity) hx hW hθ (by simp only [ric_at_zero]) (fun τ _ => hasDerivAt_ric k m (j + 1) x W τ)
      (fun τ _ => hasDerivAt_ric k m j x W τ) (fun τ hτ => (h2 x W τ hx (hW.trans hM) (habs τ hτ)).trans (by linarith)) (fun τ hτ => (h1 x W τ hx (hW.trans hM) (habs τ hτ)).trans (by linarith))
      (fun τ hτ => h x W τ hx hW (habs τ hτ)) θ right_mem_uIcc
    exact this.trans_eq (by ring)

/-- A solution of the Riccati equation bounded by `M` is `ric k m j + O(W^j)`. -/
theorem ric_error (k m : ℝ) (j : ℕ) (M : ℝ) (hM : 1 ≤ M) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x W θ : ℝ) (r : ℝ → ℝ), |x| ≤ M → |W| ≤ 1 → |θ| ≤ M → r 0 = 0 →
    (∀ τ ∈ uIcc 0 θ, |r τ| ≤ M ∧ HasDerivAt r (1 + W * (k * τ - (x + m * W * τ) * r τ ^ 2)) τ) → ∀ τ ∈ uIcc 0 θ, |r τ - ric k m j ((x, W), τ)| ≤ C * |W| ^ j := by
  induction j with
  | zero => exact ⟨M, by linarith, fun x W θ r _ _ _ _ h τ hτ => by rw [ric_zero, sub_zero, pow_zero, mul_one]; exact (h τ hτ).1⟩
  | succ j ih =>
    obtain ⟨C, hC, h⟩ := ih
    obtain ⟨B, hB, h1⟩ := ric_bound k m j M
    refine ⟨(M + |m| * M) * (2 * (B + M)) * M * C, by positivity, fun x W θ r hx hW hθ h0 hr τ hτ => ?_⟩
    have habs (σ : ℝ) (hσ : σ ∈ uIcc 0 θ) : |σ| ≤ M := by have := abs_sub_left_of_mem_uIcc hσ; rw [sub_zero, sub_zero] at this; exact this.trans hθ
    have := picard_step (k := k) (m := m) (x := x) (W := W) (θ := θ) (M := M) (B := B + M) (E := C * |W| ^ j) (u := r) (v := fun τ => ric k m (j + 1) ((x, W), τ))
      (r := r) (s := fun τ => ric k m j ((x, W), τ)) (by linarith) (by positivity) hx hW hθ (by simp only [ric_at_zero, h0]) (fun τ hτ => (hr τ hτ).2)
      (fun τ _ => hasDerivAt_ric k m j x W τ) (fun τ hτ => (hr τ hτ).1.trans (by linarith)) (fun τ hτ => (h1 x W τ hx (hW.trans hM) (habs τ hτ)).trans (by linarith))
      (fun τ hτ => h x W θ r hx hW hθ h0 hr τ hτ) τ hτ
    exact this.trans_eq (by ring)

/-! ### The zero equation -/

/-- `F_n = ric_n·∑_{s<n}a_s(Z)om^s + ∑_{s<n}b_s(Z)om^s`. -/
noncomputable def zeroF (k m : ℝ) (a b : ℕ → ℝ → ℝ) (Z om : (ℝ × ℝ) × ℝ → ℝ) (n : ℕ) (p : (ℝ × ℝ) × ℝ) : ℝ :=
  ric k m n p * ∑ s ∈ Finset.range n, a s (Z p) * om p ^ s + ∑ s ∈ Finset.range n, b s (Z p) * om p ^ s

/-- The reversion for `Z = x + Wz(x)θ`, `om = Wo(x)`. -/
theorem zero_revert (k m : ℝ) {a b : ℕ → ℝ → ℝ} {z o G : ℝ → ℝ} (ha : ∀ s, ContDiffAt ℝ ∞ (a s) 0) (hb : ∀ s, ContDiffAt ℝ ∞ (b s) 0) (hG : ContDiffAt ℝ ∞ G 0) (ha0 : a 0 0 = 1)
    (hz : ContDiff ℝ ∞ z) (ho : ContDiff ℝ ∞ o) (ho1 : ∀ x, |x| ≤ 1 → |o x| ≤ 1) :
    ∃ P : ℕ → ℝ → ℝ, (∀ j, ContDiffAt ℝ ∞ (P j) 0) ∧ P 0 =ᶠ[𝓝 0] G ∧ (∀ᶠ x in 𝓝 (0 : ℝ), P 1 x = deriv G x * (z x * (-b 0 x / a 0 x))) ∧
      ∀ n, 1 ≤ n → ∀ M : ℝ, 1 ≤ M → ∃ C : ℝ, ∀ᶠ p in 𝓝 (((0 : ℝ), (0 : ℝ)), -b 0 0), ∀ (r : ℝ → ℝ) (A B : ℝ), r 0 = 0 →
        (∀ τ ∈ uIcc 0 p.2, |r τ| ≤ M ∧ HasDerivAt r (1 + p.1.2 * (k * τ - (p.1.1 + m * p.1.2 * τ) * r τ ^ 2)) τ) →
        |A - ∑ s ∈ Finset.range n, a s (p.1.1 + p.1.2 * z p.1.1 * p.2) * (p.1.2 * o p.1.1) ^ s| ≤ M * |p.1.2| ^ n →
        |B - ∑ s ∈ Finset.range n, b s (p.1.1 + p.1.2 * z p.1.1 * p.2) * (p.1.2 * o p.1.1) ^ s| ≤ M * |p.1.2| ^ n → r p.2 * A + B = 0 →
        |G (p.1.1 + p.1.2 * z p.1.1 * p.2) - ∑ j ∈ Finset.range n, P j p.1.1 * p.1.2 ^ j| ≤ C * |p.1.2| ^ n := by
  set Z : (ℝ × ℝ) × ℝ → ℝ := fun p => p.1.1 + p.1.2 * z p.1.1 * p.2 with hZ
  set om : (ℝ × ℝ) × ℝ → ℝ := fun p => p.1.2 * o p.1.1 with hom
  set θ₀ := -b 0 0 with hθ₀
  have hZs : ContDiff ℝ ∞ Z := by simp only [hZ]; fun_prop
  have homs : ContDiff ℝ ∞ om := by simp only [hom]; fun_prop
  have hZ0 (x θ : ℝ) : Z ((x, 0), θ) = x := by simp [hZ]
  have hom0 (x θ : ℝ) : om ((x, 0), θ) = 0 := by simp [hom]
  have hcZ {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) : ContDiffAt ℝ ∞ (fun p => f (Z p)) ((0, 0), θ₀) := by
    have h1 : ContDiffAt ℝ ∞ f (Z ((0, 0), θ₀)) := by rw [hZ0]; exact hf
    exact h1.comp ((0, 0), θ₀) hZs.contDiffAt
  have hsum {f : ℕ → ℝ → ℝ} (hf : ∀ s, ContDiffAt ℝ ∞ (f s) 0) (n : ℕ) : ContDiffAt ℝ ∞ (fun p => ∑ s ∈ Finset.range n, f s (Z p) * om p ^ s) ((0, 0), θ₀) :=
    ContDiffAt.sum fun s _ => (hcZ (hf s)).mul (homs.contDiffAt.pow s)
  have hsum0 (f : ℕ → ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) (x θ : ℝ) : ∑ s ∈ Finset.range n, f s (Z ((x, 0), θ)) * om ((x, 0), θ) ^ s = f 0 x := by
    obtain ⟨n, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ']; simp [hZ0, hom0]
  have hF0 {n : ℕ} (hn : 1 ≤ n) (x θ : ℝ) : zeroF k m a b Z om n ((x, 0), θ) = θ * a 0 x + b 0 x := by rw [zeroF, hsum0 a hn, hsum0 b hn, ric_W_zero k m hn]
  have near : Tendsto (fun p : (ℝ × ℝ) × ℝ => p.1.1) (𝓝 ((0, 0), θ₀)) (𝓝 0) ∧ Tendsto (fun p : (ℝ × ℝ) × ℝ => p.1.2) (𝓝 ((0, 0), θ₀)) (𝓝 0) ∧ Tendsto (fun p : (ℝ × ℝ) × ℝ => p.2) (𝓝 ((0, 0), θ₀)) (𝓝 θ₀) :=
    ⟨Continuous.tendsto (by fun_prop) ((0, 0), θ₀), Continuous.tendsto (by fun_prop) ((0, 0), θ₀), Continuous.tendsto (by fun_prop) ((0, 0), θ₀)⟩
  set M₀ := |θ₀| + 1 with hM₀
  have hbox : ∀ᶠ p in 𝓝 (((0 : ℝ), (0 : ℝ)), θ₀), |p.1.1| ≤ 1 ∧ |p.1.2| ≤ 1 ∧ |p.2| ≤ M₀ := by
    have b (c : ℝ) (e : |c| < M₀) {f : (ℝ × ℝ) × ℝ → ℝ} (hf : Tendsto f (𝓝 ((0, 0), θ₀)) (𝓝 c)) : ∀ᶠ p in 𝓝 (((0 : ℝ), (0 : ℝ)), θ₀), |f p| < M₀ := hf.abs.eventually (gt_mem_nhds e)
    have h1 := near.1.abs.eventually (gt_mem_nhds (by simp : |(0 : ℝ)| < 1))
    have h2 := near.2.1.abs.eventually (gt_mem_nhds (by simp : |(0 : ℝ)| < 1))
    filter_upwards [h1, h2, b θ₀ (by rw [hM₀]; linarith) near.2.2] with p a1 a2 a3 using ⟨a1.le, a2.le, a3.le⟩
  have homb {p : (ℝ × ℝ) × ℝ} (h : |p.1.1| ≤ 1) : |om p| ≤ |p.1.2| := by
    simp only [hom, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (ho1 _ h)
  have hbdd {f : (ℝ × ℝ) × ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f ((0, 0), θ₀)) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ p in 𝓝 (((0 : ℝ), (0 : ℝ)), θ₀), |f p| ≤ B :=
    ⟨|f ((0, 0), θ₀)| + 1, by positivity, (hf.continuousAt.abs.eventually (gt_mem_nhds (by linarith : |f ((0, 0), θ₀)| < |f ((0, 0), θ₀)| + 1))).mono fun _ h => h.le⟩
  have hM₀1 : 1 ≤ M₀ := by rw [hM₀]; linarith [abs_nonneg θ₀]
  have hF1 (n : ℕ) (hn : 1 ≤ n) : ContDiffAt ℝ ∞ (zeroF k m a b Z om n) ((0, 0), θ₀) ∧ zeroF k m a b Z om n ((0, 0), θ₀) = 0 ∧ HasDerivAt (fun θ => zeroF k m a b Z om n ((0, 0), θ)) 1 θ₀ := by
    refine ⟨((contDiff_ricEval _).contDiffAt.mul (hsum ha n)).add (hsum hb n), by rw [hF0 hn, ha0, hθ₀]; ring, ?_⟩
    have e : (fun θ => zeroF k m a b Z om n ((0, 0), θ)) = fun θ => θ * a 0 0 + b 0 0 := funext fun θ => hF0 hn 0 θ
    rw [e, ha0]; exact (((hasDerivAt_id θ₀).mul_const 1).add_const _).congr_deriv (by ring)
  have hF2 (n : ℕ) (hn : 1 ≤ n) : ∃ C : ℝ, ∀ᶠ p in 𝓝 (((0 : ℝ), (0 : ℝ)), θ₀), |zeroF k m a b Z om (n + 1) p - zeroF k m a b Z om n p| ≤ C * |p.1.2| ^ n := by
    obtain ⟨C₁, hC₁, e1⟩ := ric_cons k m n M₀ hM₀1
    obtain ⟨B₁, hB₁, e2⟩ := hbdd (hsum ha n)
    obtain ⟨B₂, hB₂, e3⟩ := hbdd (hcZ (ha n))
    obtain ⟨B₃, hB₃, e4⟩ := hbdd (hcZ (hb n))
    obtain ⟨B₄, hB₄, e5⟩ := ric_bound k m (n + 1) M₀
    refine ⟨C₁ * B₁ + B₄ * B₂ + B₃, ?_⟩
    filter_upwards [hbox, e2, e3, e4] with p ⟨a1, a2, a3⟩ k2 k3 k4
    have r1 := e1 p.1.1 p.1.2 p.2 (by linarith) a2 a3
    have r2 := e5 p.1.1 p.1.2 p.2 (by linarith) (by linarith) a3
    have hw : |om p ^ n| ≤ |p.1.2| ^ n := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (homb a1) n
    have e : zeroF k m a b Z om (n + 1) p - zeroF k m a b Z om n p = (ric k m (n + 1) ((p.1.1, p.1.2), p.2) - ric k m n ((p.1.1, p.1.2), p.2)) * (∑ s ∈ Finset.range n, a s (Z p) * om p ^ s) +
        ric k m (n + 1) ((p.1.1, p.1.2), p.2) * (a n (Z p) * om p ^ n) + b n (Z p) * om p ^ n := by
      simp only [zeroF, Finset.sum_range_succ]; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (b := C₁ * |p.1.2| ^ n * B₁) (d := B₄ * (B₂ * |p.1.2| ^ n)) ?_ ?_)) (b := _) (d := B₃ * |p.1.2| ^ n) ?_).trans_eq (by ring))
    · rw [abs_mul]; exact mul_le_mul r1 k2 (abs_nonneg _) (by positivity)
    · rw [abs_mul, abs_mul]; exact mul_le_mul r2 (mul_le_mul k3 hw (abs_nonneg _) hB₂) (by positivity) hB₄
    · rw [abs_mul]; exact mul_le_mul k4 hw (abs_nonneg _) hB₃
  obtain ⟨P, hP, hPn, ψ, hψ, hψ0, hψe, hP01⟩ := revert_expansion (F := zeroF k m a b Z om) (g := fun p => G (Z p)) (θ₀ := θ₀) (d := 1) one_ne_zero hF1 hF2 (hcZ hG)
  refine ⟨P, hP, hP01.mono fun x hx => by rw [hx.1, hZ0], ?_, fun n hn M hM => ?_⟩
  · have t0 : Tendsto (fun x : ℝ => (x, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) := Continuous.tendsto (by fun_prop) 0
    filter_upwards [hP01, t0.eventually hψe, t0.eventually (eventually_differentiableAt hψ), eventually_differentiableAt hG, (ha 0).continuousAt.eventually_ne (by rw [ha0]; exact one_ne_zero)] with x h1 h2 h3 h4 h5
    rw [hF0 (by omega)] at h2
    have hψx : ψ (x, 0) = -b 0 x / a 0 x := by rw [eq_div_iff h5]; linarith
    have d1 : HasDerivAt (fun W => x + W * z x * ψ (x, W)) (z x * ψ (x, 0)) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const (z x)).mul (hasDerivAt_W h3)).const_add x
      exact this.congr_deriv (by simp)
    have d2 : HasDerivAt G (deriv G x) (x + 0 * z x * ψ (x, 0)) := by simpa using h4.hasDerivAt
    rw [← hψx]
    exact h1.2.unique (d2.comp (0 : ℝ) d1)
  · obtain ⟨C₁, hC₁, e1⟩ := ric_error k m n (M + M₀) (by linarith)
    obtain ⟨B₁, hB₁, e2⟩ := hbdd (hsum ha n)
    obtain ⟨C, hC⟩ := hPn n hn ((M + M₀) * M + C₁ * B₁ + M)
    refine ⟨C, ?_⟩
    filter_upwards [hC, e2, hbox] with p k1 k2 k3 r A B hr0 hr hA hB hE
    refine k1 ?_
    obtain ⟨a1, a2, a3⟩ := k3
    have r1 := (hr p.2 right_mem_uIcc).1
    have r2 := e1 p.1.1 p.1.2 p.2 r (by linarith) a2 (by linarith) hr0 (fun τ hτ => ⟨(hr τ hτ).1.trans (by linarith), (hr τ hτ).2⟩) p.2 right_mem_uIcc
    have e : zeroF k m a b Z om n p = -(r p.2 * (A - ∑ s ∈ Finset.range n, a s (Z p) * om p ^ s)) - (r p.2 - ric k m n ((p.1.1, p.1.2), p.2)) * (∑ s ∈ Finset.range n, a s (Z p) * om p ^ s) - (B - ∑ s ∈ Finset.range n, b s (Z p) * om p ^ s) := by
      rw [zeroF]; linear_combination hE
    have hWn : 0 ≤ |p.1.2| ^ n := by positivity
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add (b := (M + M₀) * (M * |p.1.2| ^ n)) (d := C₁ * |p.1.2| ^ n * B₁) ?_ ?_)) hB).trans_eq (by ring))
    · rw [abs_neg, abs_mul]; exact mul_le_mul (r1.trans (by linarith)) hA (abs_nonneg _) (by positivity)
    · rw [abs_mul]; exact mul_le_mul r2 k2 (abs_nonneg _) (by positivity)

end Azurite.DLMF
