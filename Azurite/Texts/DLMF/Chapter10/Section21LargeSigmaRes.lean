/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21LargeSigmaAiry
public import Azurite.Texts.DLMF.Chapter10.Section21LargeDeriv

@[expose] public section

/-!
# The residual at the formal zero of `Ψ` (large-order `σ_ν`)

At a fixed `α` with `B′(α) = 0`, the `Δ`-Taylor coefficients of the chain `∑ εʲ (B u_j + B′ v_j)`
are `B(α)` times the first components, so a formal identity `F_N(d) ≡ T (mod ε^{N+1})` in `ℝ[ε]`
gives `chain(α + d(ε)) = B(α) T(ε) + O(ε^{N+1})` (`fixed_residual_gen`). Specializations:
`Ψ(α′ + δ_N) = O(ε^{N+1})` and `Φ(α′ + δ_N) = B(α′) ∑ β′_k εᵏ + O(ε^{N+1})` (`sigma_residual`).
-/

open Filter Topology Set Complex Polynomial
open scoped Real

namespace Azurite.DLMF

theorem zChain_zero_of_D {B B' : ℝ → ℂ} {α : ℝ} (h0 : B' α = 0) (inp : ℕ → QPoly × QPoly) (N : ℕ)
    (ε : ℝ) (m : ℕ) :
    zChain B B' inp N ε m α =
      B α * ∑ j ∈ Finset.range (N + 1), tlEval (zpDPow m (inp j)).1 α * (ε : ℂ) ^ j := by
  simp only [zChain, pairEval, h0, zero_mul, add_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem eval_zFP (w : ℕ → ℝ) (z : ℕ → ℕ → ℝ) (N : ℕ) (d : ℝ[X]) (ε : ℝ) :
    (zFP w z N d).eval ε = ∑ m ∈ Finset.range (N + 1),
      w m * ((∑ j ∈ Finset.range (N + 1), z m j * ε ^ j) * d.eval ε ^ m) := by
  simp [zFP, zColP, eval_finsetSum]

theorem poly_bound (H : ℝ[X]) : ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, |ε| ≤ 1 → |H.eval ε| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    H.continuous.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun ε hε => ?_⟩
  have := hK ε (abs_le.1 hε)
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

/-- **The residual at a fixed `α` with `B′(α) = 0`.** -/
theorem fixed_residual_gen (inp : ℕ → QPoly × QPoly) (N : ℕ) {α A : ℝ} (hαA : |α| ≤ A)
    (d : ℝ[X]) (hd : X ∣ d) (T : ℝ[X])
    (hT : X ^ (N + 1) ∣ zFP zw (fun m j => (tlEval (zpDPow m (inp j)).1 α).re) N d - T)
    {B B' : ℝ → ℂ} (hB : ∀ x, HasDerivAt B (B' x) x) (hB' : ∀ x, HasDerivAt B' (-2 * x * B x) x)
    (h0 : B' α = 0) {L : ℝ} (hL : ∀ x : ℝ, |x| ≤ A + 1 → ‖B x‖ ≤ L ∧ ‖B' x‖ ≤ L) :
    ∃ K Kd ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, |ε| ≤ ε₀ →
      |d.eval ε| ≤ Kd * |ε| ∧ |d.eval ε| ≤ 1 ∧
      ‖zChain B B' inp N ε 0 (α + d.eval ε) - B α * ((T.eval ε : ℝ) : ℂ)‖ ≤ K * |ε| ^ (N + 1) := by
  obtain ⟨Hd, hHd⟩ := hd
  obtain ⟨H, hH⟩ := hT
  obtain ⟨Kd, hKd0, hKd⟩ := poly_bound Hd
  obtain ⟨KH, hKH0, hKH⟩ := poly_bound H
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL α (by linarith)).1
  set K2 := ∑ j ∈ Finset.range (N + 1),
    (tlAbs (zpDPow (N + 1) (inp j)).1 (A + 1) + tlAbs (zpDPow (N + 1) (inp j)).2 (A + 1))
  have hA0 : 0 ≤ A := (abs_nonneg α).trans hαA
  have hK2 : 0 ≤ K2 := Finset.sum_nonneg fun j _ =>
    add_nonneg (tlAbs_nonneg _ (by linarith)) (tlAbs_nonneg _ (by linarith))
  refine ⟨L * K2 * Kd ^ (N + 1) + ‖B α‖ * KH, Kd, min 1 (1 / (Kd + 1)),
    lt_min one_pos (by positivity), fun ε hε => ?_⟩
  have hε1 : |ε| ≤ 1 := hε.trans (min_le_left _ _)
  have hεd : |ε| * (Kd + 1) ≤ 1 := (le_div_iff₀ (by positivity)).1 (hε.trans (min_le_right _ _))
  set δ := d.eval ε
  have hδ : |δ| ≤ Kd * |ε| := by
    simp only [δ, hHd, eval_mul, eval_X, abs_mul]
    rw [mul_comm Kd]; exact mul_le_mul_of_nonneg_left (hKd ε hε1) (abs_nonneg _)
  have hδ1 : |δ| ≤ 1 := by nlinarith [abs_nonneg ε]
  refine ⟨hδ, hδ1, ?_⟩
  have hseg : ∀ x ∈ uIcc α (α + δ), |x| ≤ A + 1 := by
    intro x hx
    have h1 := abs_sub_left_of_mem_uIcc hx
    rw [add_sub_cancel_left] at h1
    have := abs_sub_abs_le_abs_sub x α
    linarith
  have ht := taylor_chain (mul_nonneg hL0 hK2) N (zChain B B' inp N ε) δ
    (fun m _ x _ => hasDerivAt_zChain hB hB' inp N ε m x)
    (fun x hx => norm_zChain_le inp N (N + 1) (hseg x hx) hε1 (hL x (hseg x hx)).1
      (hL x (hseg x hx)).2)
  have hsum : ∑ m ∈ Finset.range (N + 1), zChain B B' inp N ε m α * (((δ ^ m / m.factorial : ℝ)) : ℂ) =
      B α * (((zFP zw (fun m j => (tlEval (zpDPow m (inp j)).1 α).re) N d).eval ε : ℝ) : ℂ) := by
    rw [eval_zFP, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [zChain_zero_of_D h0]
    simp only [zw]
    push_cast
    simp only [← tlEval_ofReal_eq]
    ring
  have hF : (zFP zw (fun m j => (tlEval (zpDPow m (inp j)).1 α).re) N d).eval ε =
      T.eval ε + ε ^ (N + 1) * H.eval ε := by
    have : zFP zw (fun m j => (tlEval (zpDPow m (inp j)).1 α).re) N d = T + X ^ (N + 1) * H := by
      rw [← hH]; ring
    rw [this, eval_add, eval_mul, eval_pow, eval_X]
  rw [hsum, hF] at ht
  have e : zChain B B' inp N ε 0 (α + δ) - B α * ((T.eval ε : ℝ) : ℂ) =
      (zChain B B' inp N ε 0 (α + δ) - B α * (((T.eval ε + ε ^ (N + 1) * H.eval ε : ℝ)) : ℂ)) +
        B α * (((ε ^ (N + 1) * H.eval ε : ℝ)) : ℂ) := by push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h2 : ‖B α * (((ε ^ (N + 1) * H.eval ε : ℝ)) : ℂ)‖ ≤ ‖B α‖ * KH * |ε| ^ (N + 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow]
    have := hKH ε hε1
    calc ‖B α‖ * (|ε| ^ (N + 1) * |H.eval ε|) ≤ ‖B α‖ * (|ε| ^ (N + 1) * KH) := by gcongr
      _ = _ := by ring
  have h1 : L * K2 * |δ| ^ (N + 1) ≤ L * K2 * Kd ^ (N + 1) * |ε| ^ (N + 1) := by
    rw [mul_assoc (L * K2), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hδ _) (by positivity)
  calc _ ≤ L * K2 * |δ| ^ (N + 1) + ‖B α‖ * KH * |ε| ^ (N + 1) := add_le_add ht h2
    _ ≤ L * K2 * Kd ^ (N + 1) * |ε| ^ (N + 1) + ‖B α‖ * KH * |ε| ^ (N + 1) := by linarith
    _ = _ := by ring

/-- **The residuals at the formal zero of `Ψ`** (`t ≥ 0`, `α′ = α′(t)`, `δ = δ_N(ε)`):
`Ψ(α′ + δ) = O(ε^{N+1})`, `Φ(α′ + δ) = B(α′) ∑_{k ≤ N} β′_k εᵏ + O(ε^{N+1})`. -/
theorem sigma_residual {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    ∃ K Kd ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, |ε| ≤ ε₀ →
      |(sDelta (besselZeroAlphaD t) N).eval ε| ≤ Kd * |ε| ∧
      |(sDelta (besselZeroAlphaD t) N).eval ε| ≤ 1 ∧
      ‖zChain (zB t) (zBD t) zInD N ε 0
          (besselZeroAlphaD t + (sDelta (besselZeroAlphaD t) N).eval ε)‖ ≤ K * |ε| ^ (N + 1) ∧
      ‖zChain (zB t) (zBD t) zIn N ε 0
          (besselZeroAlphaD t + (sDelta (besselZeroAlphaD t) N).eval ε) -
        zB t (besselZeroAlphaD t) * ((∑ k ∈ Finset.range (N + 1),
          besselZeroBD (besselZeroAlphaD t) k * ε ^ k : ℝ) : ℂ)‖ ≤ K * |ε| ^ (N + 1) := by
  set α := besselZeroAlphaD t
  have hα := besselZeroAlphaD_pos ht
  obtain ⟨L, hL⟩ := zB_bound (|α| + 1)
  have hLb : ∀ x : ℝ, |x| ≤ |α| + 1 → ‖zB t x‖ ≤ L ∧ ‖zBD t x‖ ≤ L := fun x hx => hL t x hx
  have hz : (fun m j => (tlEval (zpDPow m (zInD j)).1 (α : ℂ)).re) =
      fun m j => (-2 * α) * zcS α m j := by
    have hα0 : α ≠ 0 := hα.ne'
    funext m j; rw [zcS]; field_simp
  have hTΨ : X ^ (N + 1) ∣ zFP zw (fun m j => (tlEval (zpDPow m (zInD j)).1 (α : ℂ)).re) N
      (sDelta α N) - 0 := by
    rw [sub_zero, hz, zFP_C_mul]; exact Dvd.dvd.mul_left (sDelta_dvd hα.ne' N).2 _
  obtain ⟨K₁, Kd, e₁, he₁, h₁⟩ := fixed_residual_gen zInD N le_rfl (sDelta α N)
    (sDelta_dvd hα.ne' N).1 0 hTΨ (hasDerivAt_zB t) (hasDerivAt_zBD t)
    (zBD_besselZeroAlphaD ht) hLb
  have hTΦ : X ^ (N + 1) ∣ zFP zw (fun m j => (tlEval (zpDPow m (zIn j)).1 (α : ℂ)).re) N
      (sDelta α N) - ∑ k ∈ Finset.range (N + 1), C (besselZeroBD α k) * X ^ k :=
    zFPI_sDelta_sub_dvd hα.ne' N
  obtain ⟨K₂, _Kd₂, e₂, he₂, h₂⟩ := fixed_residual_gen zIn N le_rfl (sDelta α N)
    (sDelta_dvd hα.ne' N).1 _ hTΦ (hasDerivAt_zB t) (hasDerivAt_zBD t)
    (zBD_besselZeroAlphaD ht) hLb
  refine ⟨max K₁ K₂, Kd, min e₁ e₂, lt_min he₁ he₂, fun ε hε => ?_⟩
  obtain ⟨hδ, hδ1, r₁⟩ := h₁ ε (hε.trans (min_le_left _ _))
  obtain ⟨-, -, r₂⟩ := h₂ ε (hε.trans (min_le_right _ _))
  have hm : ∀ K, K ≤ max K₁ K₂ → K * |ε| ^ (N + 1) ≤ max K₁ K₂ * |ε| ^ (N + 1) :=
    fun K hK => mul_le_mul_of_nonneg_right hK (by positivity)
  refine ⟨hδ, hδ1, ?_, ?_⟩
  · have := r₁.trans (hm _ (le_max_left _ _))
    simpa using this
  · have := r₂.trans (hm _ (le_max_right _ _))
    simpa [eval_finsetSum] using this

end Azurite.DLMF
