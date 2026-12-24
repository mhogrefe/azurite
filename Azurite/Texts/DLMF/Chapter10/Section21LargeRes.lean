/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21LargeCoeff
public import Azurite.Texts.DLMF.Chapter10.Section19TransH1

@[expose] public section

/-!
# The residual of the formal zero (large-order zeros, DLMF 10.21.22–10.21.26)

For `B″ = −2aB` with `B(α) = 0`, `|α| ≤ A`, and `δ = ∑_{k<N} α_{k+2}(α) ε^{k+1}`:
`Φ(α + δ, ε) = B ∑_{k ≤ N} P_k εᵏ − ε B′ ∑_{k < N} Q_k εᵏ = O(ε^{N+1})` and
`Ψ(α + δ, ε) = B′ ∑_{k ≤ N} R_k εᵏ + ε B ∑_{k < N} S_k εᵏ = B′(α) ∑_{k ≤ N} β_k εᵏ + O(ε^{N+1})`,
with constants `L K` where `L` bounds `|B|, |B′|` on `[−A−1, A+1]` (`zero_residual`). The proof is
Taylor's theorem in `a` for the derivative chain `B u + B′ v ↦ B u₁ + B′ v₁` (`zpD`,
`taylor_chain`) together with the formal solvability of `Section21LargeCoeff`.
-/

open Complex Set Polynomial

namespace Azurite.DLMF

/-! ### Taylor's theorem along a derivative chain -/

theorem hasDerivAt_taylor_term (x₀ x : ℝ) (m : ℕ) :
    HasDerivAt (fun y : ℝ => (((y - x₀) ^ (m + 1) / ((m + 1).factorial : ℝ) : ℝ) : ℂ))
      ((((x - x₀) ^ m / (m.factorial : ℝ) : ℝ) : ℂ)) x := by
  have h1 : HasDerivAt (fun y : ℝ => (y - x₀) ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * (x - x₀) ^ m) x := by
    have := ((hasDerivAt_id x).sub_const x₀).fun_pow (m + 1)
    refine this.congr_deriv ?_
    simp
  have h2 := (h1.div_const ((m + 1).factorial : ℝ)).ofReal_comp
  refine h2.congr_deriv ?_
  have : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  congr 1
  push_cast [Nat.factorial_succ]
  field_simp

/-- **Taylor with a derivative chain**: `g₀ ↦ g₁ ↦ ⋯ ↦ g_{n+1}` on the segment, `‖g_{n+1}‖ ≤ K`. -/
theorem taylor_chain {x₀ K : ℝ} (hK : 0 ≤ K) : ∀ (n : ℕ) (g : ℕ → ℝ → ℂ) (h : ℝ),
    (∀ m ≤ n, ∀ x ∈ uIcc x₀ (x₀ + h), HasDerivAt (g m) (g (m + 1) x) x) →
    (∀ x ∈ uIcc x₀ (x₀ + h), ‖g (n + 1) x‖ ≤ K) →
    ‖g 0 (x₀ + h) - ∑ m ∈ Finset.range (n + 1), g m x₀ * (((h ^ m / m.factorial : ℝ)) : ℂ)‖ ≤
      K * |h| ^ (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro g h hd hb
    have := (convex_uIcc x₀ (x₀ + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g 0) (fun x hx => (hd 0 le_rfl x hx).hasDerivWithinAt) hb left_mem_uIcc right_mem_uIcc
    simpa [Real.norm_eq_abs] using this
  | succ n ih =>
    intro g h hd hb
    set Rf : ℝ → ℂ := fun x => g 0 x - ∑ m ∈ Finset.range (n + 2),
      g m x₀ * ((((x - x₀) ^ m / m.factorial : ℝ)) : ℂ)
    set Rd : ℝ → ℂ := fun x => g 1 x - ∑ m ∈ Finset.range (n + 1),
      g (m + 1) x₀ * ((((x - x₀) ^ m / m.factorial : ℝ)) : ℂ)
    have hR : ∀ x ∈ uIcc x₀ (x₀ + h), HasDerivWithinAt Rf (Rd x) (uIcc x₀ (x₀ + h)) x := by
      intro x hx
      refine HasDerivAt.hasDerivWithinAt ?_
      have hs : HasDerivAt (fun y => ∑ m ∈ Finset.range (n + 2),
          g m x₀ * ((((y - x₀) ^ m / m.factorial : ℝ)) : ℂ))
          (∑ m ∈ Finset.range (n + 1), g (m + 1) x₀ * ((((x - x₀) ^ m / m.factorial : ℝ)) : ℂ)) x := by
        have e : ∀ y, ∑ m ∈ Finset.range (n + 2), g m x₀ * ((((y - x₀) ^ m / m.factorial : ℝ)) : ℂ) =
            (∑ m ∈ Finset.range (n + 1),
              g (m + 1) x₀ * ((((y - x₀) ^ (m + 1) / (m + 1).factorial : ℝ)) : ℂ)) + g 0 x₀ := by
          intro y; rw [Finset.sum_range_succ']; simp
        simp_rw [e]
        exact (HasDerivAt.fun_sum fun m _ => (hasDerivAt_taylor_term x₀ x m).const_mul _).add_const _
      exact (hd 0 (Nat.zero_le _) x hx).sub hs
    have hRb : ∀ x ∈ uIcc x₀ (x₀ + h), ‖Rd x‖ ≤ K * |h| ^ (n + 1) := by
      intro x hx
      have hsub : uIcc x₀ (x₀ + (x - x₀)) ⊆ uIcc x₀ (x₀ + h) := by
        rw [add_sub_cancel]; exact uIcc_subset_uIcc left_mem_uIcc hx
      have := ih (fun m => g (m + 1)) (x - x₀) (fun m hm y hy => hd (m + 1) (by omega) y (hsub hy))
        (fun y hy => hb y (hsub hy))
      rw [add_sub_cancel] at this
      refine this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ _) hK)
      have := abs_sub_left_of_mem_uIcc hx
      rwa [add_sub_cancel_left] at this
    have hmv := (convex_uIcc x₀ (x₀ + h)).norm_image_sub_le_of_norm_hasDerivWithin_le hR hRb
      left_mem_uIcc right_mem_uIcc
    have h0 : Rf x₀ = 0 := by
      simp only [Rf, sub_self, Finset.sum_range_succ', zero_pow (Nat.succ_ne_zero _), zero_div,
        ofReal_zero, mul_zero, Finset.sum_const_zero, zero_add, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, ofReal_one, mul_one]
    rw [h0, sub_zero, add_sub_cancel_left, Real.norm_eq_abs] at hmv
    simp only [Rf, add_sub_cancel_left] at hmv
    calc _ ≤ _ := hmv
      _ = _ := by ring

/-! ### Evaluation -/

/-- Evaluation of `H ∈ (ℚ[α])[ε]` at `(a, s)`. -/
noncomputable def evPP (H : (ℚ[X])[X]) (a s : ℂ) : ℂ := H.eval₂ (aeval a).toRingHom s

theorem tlEval_eq_aeval (p : QPoly) (a : ℂ) : tlEval p a = aeval a (tlP p) := by
  induction p with
  | nil => simp
  | cons c p ih => simp [ih]

theorem bEval_eq_evPP (e : BPoly) (a s : ℂ) : bEval e a s = evPP (tlPP e) a s := by
  induction e with
  | nil => simp [evPP]
  | cons c e ih => simp [evPP, ih, tlEval_eq_aeval] at *

theorem evPP_add (H G : (ℚ[X])[X]) (a s : ℂ) : evPP (H + G) a s = evPP H a s + evPP G a s :=
  eval₂_add _ _

theorem evPP_mul (H G : (ℚ[X])[X]) (a s : ℂ) : evPP (H * G) a s = evPP H a s * evPP G a s :=
  eval₂_mul _ _

theorem evPP_X_pow (n : ℕ) (a s : ℂ) : evPP (X ^ n) a s = s ^ n := by simp [evPP]

theorem evPP_C_mul_X_pow (p : QPoly) (n : ℕ) (a s : ℂ) :
    evPP (C (tlP p) * X ^ n) a s = tlEval p a * s ^ n := by
  simp [evPP, tlEval_eq_aeval]

theorem evPP_sum {ι : Type*} (t : Finset ι) (f : ι → (ℚ[X])[X]) (a s : ℂ) :
    evPP (∑ i ∈ t, f i) a s = ∑ i ∈ t, evPP (f i) a s := eval₂_finsetSum _ _ _ _

theorem continuous_evPP (H : (ℚ[X])[X]) : Continuous fun p : ℂ × ℂ => evPP H p.1 p.2 := by
  simp only [evPP, eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ =>
    ((Polynomial.continuous_aeval _).comp continuous_fst).mul (continuous_snd.pow i)

/-- A uniform bound on `[−A, A] × [−1, 1]`. -/
theorem evPP_bound (H : (ℚ[X])[X]) (A : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a s : ℝ, |a| ≤ A → |s| ≤ 1 → ‖evPP H a s‖ ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (-A) A ×ˢ Icc (-1 : ℝ) 1)).exists_bound_of_continuousOn
    (f := fun p : ℝ × ℝ => evPP H p.1 p.2)
    ((continuous_evPP H).comp (continuous_ofReal.prodMap continuous_ofReal)).continuousOn
  refine ⟨max K 0, le_max_right _ _, fun a s ha hs => ?_⟩
  exact (hK (a, s) ⟨abs_le.1 ha, abs_le.1 hs⟩).trans (le_max_left _ _)

theorem tlEval_ofReal_im (p : QPoly) (x : ℝ) : (tlEval p x).im = 0 := by
  induction p with
  | nil => simp
  | cons c p ih => simp [ih]

theorem bEval_ofReal_im (e : BPoly) (x y : ℝ) : (bEval e x y).im = 0 := by
  induction e with
  | nil => simp
  | cons c e ih => simp [ih, tlEval_ofReal_im]

theorem bEval_ofReal (e : BPoly) (x y : ℝ) : (((bEval e x y).re : ℝ) : ℂ) = bEval e x y :=
  Complex.ext (by simp) (by simp [bEval_ofReal_im])

theorem bEval_append (e f : BPoly) (a s : ℂ) :
    bEval (e ++ f) a s = bEval e a s + s ^ e.length * bEval f a s := by
  induction e with
  | nil => simp
  | cons c e ih => simp only [List.cons_append, bEval_cons, ih, List.length_cons]; ring

theorem bEval_range (n : ℕ) (f : ℕ → QPoly) (a s : ℂ) :
    bEval ((List.range n).map f) a s = ∑ j ∈ Finset.range n, tlEval (f j) a * s ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, bEval_append, ih, Finset.sum_range_succ]
    simp; ring

theorem bEval_pow (d : BPoly) (m : ℕ) (a s : ℂ) : bEval (tlBPow d m) a s = bEval d a s ^ m := by
  induction m with
  | zero => simp [tlBPow]
  | succ m ih => rw [tlBPow, bEval_mul, ih, pow_succ]

theorem bEval_zF (inp : ℕ → QPoly × QPoly) (N : ℕ) (d : BPoly) (a s : ℂ) :
    bEval (zF inp N d) a s = ∑ m ∈ Finset.range (N + 1), ((1 / (m.factorial : ℚ) : ℚ) : ℂ) *
      ((∑ j ∈ Finset.range (N + 1), tlEval (zpDPow m (inp j)).2 a * s ^ j) * bEval d a s ^ m) := by
  rw [zF, bEval_foldr_add, List.map_map, list_sum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Function.comp_apply, bEval_scale, bEval_mul, bEval_pow, zCol, bEval_range]

/-! ### The derivative chain `B u + B′ v` -/

/-- `B u + B′ v`. -/
noncomputable def pairEval (B B' : ℝ → ℂ) (uv : QPoly × QPoly) (x : ℝ) : ℂ :=
  B x * tlEval uv.1 x + B' x * tlEval uv.2 x

theorem hasDerivAt_tlEval_real (p : QPoly) (x : ℝ) :
    HasDerivAt (fun y : ℝ => tlEval p y) (tlEval (tlDeriv p) x) x :=
  (hasDerivAt_tlEval p x).comp_ofReal

theorem hasDerivAt_pairEval {B B' : ℝ → ℂ} (hB : ∀ x, HasDerivAt B (B' x) x)
    (hB' : ∀ x, HasDerivAt B' (-2 * x * B x) x) (uv : QPoly × QPoly) (x : ℝ) :
    HasDerivAt (pairEval B B' uv) (pairEval B B' (zpD uv) x) x := by
  have h := ((hB x).mul (hasDerivAt_tlEval_real uv.1 x)).add
    ((hB' x).mul (hasDerivAt_tlEval_real uv.2 x))
  refine h.congr_deriv ?_
  simp only [pairEval, zpD, tlEval_add, tlEval_mul, tlEval_cons, tlEval_nil]
  push_cast
  ring

/-- `g_m(x) = ∑_{j ≤ N} εʲ (Dᵐ inp_j)(x)`. -/
noncomputable def zChain (B B' : ℝ → ℂ) (inp : ℕ → QPoly × QPoly) (N : ℕ) (ε : ℝ) (m : ℕ)
    (x : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (N + 1), (ε : ℂ) ^ j * pairEval B B' (zpDPow m (inp j)) x

theorem hasDerivAt_zChain {B B' : ℝ → ℂ} (hB : ∀ x, HasDerivAt B (B' x) x)
    (hB' : ∀ x, HasDerivAt B' (-2 * x * B x) x) (inp : ℕ → QPoly × QPoly) (N : ℕ) (ε : ℝ)
    (m : ℕ) (x : ℝ) :
    HasDerivAt (zChain B B' inp N ε m) (zChain B B' inp N ε (m + 1) x) x :=
  HasDerivAt.fun_sum fun _ _ => (hasDerivAt_pairEval hB hB' _ x).const_mul _

theorem zChain_zero_of {B B' : ℝ → ℂ} {α : ℝ} (h0 : B α = 0) (inp : ℕ → QPoly × QPoly) (N : ℕ)
    (ε : ℝ) (m : ℕ) :
    zChain B B' inp N ε m α =
      B' α * ∑ j ∈ Finset.range (N + 1), tlEval (zpDPow m (inp j)).2 α * (ε : ℂ) ^ j := by
  simp only [zChain, pairEval, h0, zero_mul, zero_add, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ### The residual -/

/-- `δ_N(α, ε) = ∑_{k<N} α_{k+2}(α) ε^{k+1}` (`zDeltaR_eq`). -/
noncomputable def zDeltaR (N : ℕ) (α ε : ℝ) : ℝ := (bEval (zDelta N) α ε).re

theorem zDeltaR_eq (N : ℕ) (α ε : ℝ) :
    zDeltaR N α ε = ∑ k ∈ Finset.range N, (tlEval (besselZeroA (k + 2)) α).re * ε ^ (k + 1) := by
  have h := bEval_eq_evPP (zDelta N) α ε
  rw [tlPP_zDelta, evPP_sum] at h
  simp only [evPP_C_mul_X_pow] at h
  rw [zDeltaR, h, re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← ofReal_pow, re_mul_ofReal]

/-- **The residual, generic form**: if `F_N(Δ_N) ≡ T (mod ε^{N+1})` formally, then the chain
`∑ εʲ (B u_j + B′ v_j)` at `α + δ` is `B′(α) T(α, ε) + O(L ε^{N+1})`, uniformly in `B`. -/
theorem zero_residual_gen (inp : ℕ → QPoly × QPoly) (N : ℕ) (T : (ℚ[X])[X])
    (hT : X ^ (N + 1) ∣ tlPP (zF inp N (zDelta N)) - T) {A : ℝ} (hA : 0 ≤ A) :
    ∃ K ε₀ : ℝ, 0 < ε₀ ∧ ∀ (B B' : ℝ → ℂ) (L : ℝ), (∀ x, HasDerivAt B (B' x) x) →
      (∀ x, HasDerivAt B' (-2 * x * B x) x) →
      (∀ x : ℝ, |x| ≤ A + 1 → ‖B x‖ ≤ L ∧ ‖B' x‖ ≤ L) →
      ∀ α ε : ℝ, |α| ≤ A → B α = 0 → |ε| ≤ ε₀ →
      |zDeltaR N α ε| ≤ 1 ∧
      ‖zChain B B' inp N ε 0 (α + zDeltaR N α ε) - B' α * evPP T α ε‖ ≤ L * K * |ε| ^ (N + 1) := by
  obtain ⟨Hd, hHd⟩ := (zF_zDelta_dvd N).1
  obtain ⟨H, hH⟩ := hT
  obtain ⟨Kd, hKd0, hKd⟩ := evPP_bound Hd A
  obtain ⟨KH, hKH0, hKH⟩ := evPP_bound H A
  set K2 := ∑ j ∈ Finset.range (N + 1),
    (tlAbs (zpDPow (N + 1) (inp j)).1 (A + 1) + tlAbs (zpDPow (N + 1) (inp j)).2 (A + 1))
  have hK2 : 0 ≤ K2 := Finset.sum_nonneg fun j _ =>
    add_nonneg (tlAbs_nonneg _ (by linarith)) (tlAbs_nonneg _ (by linarith))
  refine ⟨K2 * Kd ^ (N + 1) + KH, min 1 (1 / (Kd + 1)), by positivity,
    fun B B' L hB hB' hL α ε hα h0 hε => ?_⟩
  have hε1 : |ε| ≤ 1 := hε.trans (min_le_left _ _)
  have hεd : Kd * |ε| ≤ 1 := by
    have h1 : |ε| ≤ 1 / (Kd + 1) := hε.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [abs_nonneg ε]
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 (by simp; linarith)).1
  set δ := zDeltaR N α ε
  have hδc : (δ : ℂ) = bEval (zDelta N) α ε := bEval_ofReal _ _ _
  have hδ : |δ| ≤ Kd * |ε| := by
    have e : (δ : ℂ) = ε * evPP Hd α ε := by
      rw [hδc, bEval_eq_evPP, hHd, evPP_mul]
      simp [evPP]
    have := congrArg norm e
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at this
    rw [this, mul_comm Kd]
    exact mul_le_mul_of_nonneg_left (hKd α ε hα hε1) (abs_nonneg _)
  have hδ1 : |δ| ≤ 1 := hδ.trans hεd
  refine ⟨hδ1, ?_⟩
  have hseg : ∀ x ∈ uIcc α (α + δ), |x| ≤ A + 1 := by
    intro x hx
    have h1 := abs_sub_left_of_mem_uIcc hx
    rw [add_sub_cancel_left] at h1
    have := abs_sub_abs_le_abs_sub x α
    linarith
  have hbd : ∀ x ∈ uIcc α (α + δ), ‖zChain B B' inp N ε (N + 1) x‖ ≤ L * K2 := by
    intro x hx
    have hx' : ‖(x : ℂ)‖ ≤ A + 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hseg x hx
    obtain ⟨hBx, hB'x⟩ := hL x (hseg x hx)
    rw [zChain, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, pairEval]
    have hp : ‖B x * tlEval (zpDPow (N + 1) (inp j)).1 x + B' x * tlEval (zpDPow (N + 1) (inp j)).2 x‖
        ≤ L * (tlAbs (zpDPow (N + 1) (inp j)).1 (A + 1) + tlAbs (zpDPow (N + 1) (inp j)).2 (A + 1)) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, mul_add]
      exact add_le_add (mul_le_mul hBx (norm_tlEval_le _ hx') (norm_nonneg _) hL0)
        (mul_le_mul hB'x (norm_tlEval_le _ hx') (norm_nonneg _) hL0)
    calc |ε| ^ j * ‖_‖ ≤ 1 * (L * (tlAbs (zpDPow (N + 1) (inp j)).1 (A + 1) +
          tlAbs (zpDPow (N + 1) (inp j)).2 (A + 1))) :=
          mul_le_mul (pow_le_one₀ (abs_nonneg _) hε1) hp (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have ht := taylor_chain (mul_nonneg hL0 hK2) N (zChain B B' inp N ε) δ
    (fun m _ x _ => hasDerivAt_zChain hB hB' inp N ε m x) hbd
  have hsum : ∑ m ∈ Finset.range (N + 1), zChain B B' inp N ε m α * (((δ ^ m / m.factorial : ℝ)) : ℂ) =
      B' α * bEval (zF inp N (zDelta N)) α ε := by
    rw [bEval_zF, ← hδc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [zChain_zero_of h0]
    push_cast
    ring
  have hF : bEval (zF inp N (zDelta N)) α ε = evPP T α ε + (ε : ℂ) ^ (N + 1) * evPP H α ε := by
    rw [bEval_eq_evPP]
    have : tlPP (zF inp N (zDelta N)) = T + X ^ (N + 1) * H := by rw [← hH]; ring
    rw [this, evPP_add, evPP_mul, evPP_X_pow]
  rw [hsum, hF] at ht
  have e : zChain B B' inp N ε 0 (α + δ) - B' α * evPP T α ε =
      (zChain B B' inp N ε 0 (α + δ) - B' α * (evPP T α ε + (ε : ℂ) ^ (N + 1) * evPP H α ε)) +
        B' α * (ε : ℂ) ^ (N + 1) * evPP H α ε := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have hB'α : ‖B' α‖ ≤ L := (hL α (by linarith)).2
  have h2 : ‖B' α * (ε : ℂ) ^ (N + 1) * evPP H α ε‖ ≤ L * KH * |ε| ^ (N + 1) := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have := hKH α ε hα hε1
    calc ‖B' α‖ * |ε| ^ (N + 1) * ‖evPP H α ε‖ ≤ L * |ε| ^ (N + 1) * KH := by gcongr
      _ = _ := by ring
  have h1 : L * K2 * |δ| ^ (N + 1) ≤ L * K2 * Kd ^ (N + 1) * |ε| ^ (N + 1) := by
    rw [mul_assoc (L * K2), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hδ _) (by positivity)
  calc _ ≤ L * K2 * |δ| ^ (N + 1) + L * KH * |ε| ^ (N + 1) := add_le_add ht h2
    _ ≤ L * K2 * Kd ^ (N + 1) * |ε| ^ (N + 1) + L * KH * |ε| ^ (N + 1) := by linarith
    _ = _ := by ring

theorem zChain_zIn (B B' : ℝ → ℂ) (N : ℕ) (ε a : ℝ) :
    zChain B B' zIn N ε 0 a =
      B a * ∑ k ∈ Finset.range (N + 1), tlEval (transPq k) a * (ε : ℂ) ^ k -
        ε * B' a * ∑ k ∈ Finset.range N, tlEval (transQq k) a * (ε : ℂ) ^ k := by
  simp only [zChain, zpDPow, pairEval, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' (fun j => (ε : ℂ) ^ j * (B' a * tlEval (zIn j).2 a))]
  simp only [zIn, tlEval_scale, tlEval_nil, mul_zero, add_zero, Finset.mul_sum, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by ring
  · exact Finset.sum_congr rfl fun k _ => by push_cast; ring

theorem zChain_zInD (B B' : ℝ → ℂ) (N : ℕ) (ε a : ℝ) :
    zChain B B' zInD N ε 0 a =
      B' a * ∑ k ∈ Finset.range (N + 1), tlEval (transRq k) a * (ε : ℂ) ^ k +
        ε * B a * ∑ k ∈ Finset.range N, tlEval (transSq k) a * (ε : ℂ) ^ k := by
  simp only [zChain, zpDPow, pairEval, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' (fun j => (ε : ℂ) ^ j * (B a * tlEval (zInD j).1 a))]
  simp only [zInD, tlEval_nil, mul_zero, add_zero, Finset.mul_sum]
  rw [add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by ring
  · exact Finset.sum_congr rfl fun k _ => by ring

/-- **The residual of the formal zero** (`B″ = −2aB`, `B(α) = 0`, `|α| ≤ A`,
`a = α + δ_N(α, ε)`, `δ_N = ∑_{k<N} α_{k+2}(α) ε^{k+1}`):
`B(a) ∑_{k ≤ N} P_k(a) εᵏ − ε B′(a) ∑_{k<N} Q_k(a) εᵏ = O(L ε^{N+1})` and
`B′(a) ∑_{k ≤ N} R_k(a) εᵏ + ε B(a) ∑_{k<N} S_k(a) εᵏ = B′(α) ∑_{k ≤ N} β_k(α) εᵏ + O(L ε^{N+1})`,
uniformly in `B` with `|B|, |B′| ≤ L` on `[−A−1, A+1]`. -/
theorem zero_residual (N : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ K ε₀ : ℝ, 0 < ε₀ ∧ ∀ (B B' : ℝ → ℂ) (L : ℝ), (∀ x, HasDerivAt B (B' x) x) →
      (∀ x, HasDerivAt B' (-2 * x * B x) x) →
      (∀ x : ℝ, |x| ≤ A + 1 → ‖B x‖ ≤ L ∧ ‖B' x‖ ≤ L) →
      ∀ α ε : ℝ, |α| ≤ A → B α = 0 → |ε| ≤ ε₀ →
      |zDeltaR N α ε| ≤ 1 ∧
      ‖B (α + zDeltaR N α ε) *
          ∑ k ∈ Finset.range (N + 1), tlEval (transPq k) (α + zDeltaR N α ε : ℝ) * (ε : ℂ) ^ k -
        ε * B' (α + zDeltaR N α ε) *
          ∑ k ∈ Finset.range N, tlEval (transQq k) (α + zDeltaR N α ε : ℝ) * (ε : ℂ) ^ k‖ ≤
        L * K * |ε| ^ (N + 1) ∧
      ‖B' (α + zDeltaR N α ε) *
          ∑ k ∈ Finset.range (N + 1), tlEval (transRq k) (α + zDeltaR N α ε : ℝ) * (ε : ℂ) ^ k +
        ε * B (α + zDeltaR N α ε) *
          ∑ k ∈ Finset.range N, tlEval (transSq k) (α + zDeltaR N α ε : ℝ) * (ε : ℂ) ^ k -
        B' α * ∑ k ∈ Finset.range (N + 1), tlEval (besselZeroB k) α * (ε : ℂ) ^ k‖ ≤
        L * K * |ε| ^ (N + 1) := by
  obtain ⟨K₁, e₁, he₁, h₁⟩ := zero_residual_gen zIn N 0 (by simpa using (zF_zDelta_dvd N).2) hA
  obtain ⟨K₂, e₂, he₂, h₂⟩ := zero_residual_gen zInD N _ (zFD_zDelta_sub_dvd N) hA
  refine ⟨max K₁ K₂, min e₁ e₂, lt_min he₁ he₂, fun B B' L hB hB' hL α ε hα h0 hε => ?_⟩
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 (by simp; linarith)).1
  obtain ⟨hδ, r₁⟩ := h₁ B B' L hB hB' hL α ε hα h0 (hε.trans (min_le_left _ _))
  obtain ⟨-, r₂⟩ := h₂ B B' L hB hB' hL α ε hα h0 (hε.trans (min_le_right _ _))
  have hm : ∀ K, K ≤ max K₁ K₂ → L * K * |ε| ^ (N + 1) ≤ L * max K₁ K₂ * |ε| ^ (N + 1) :=
    fun K hK => by gcongr
  refine ⟨hδ, ?_, ?_⟩
  · have := r₁.trans (hm _ (le_max_left _ _))
    rwa [zChain_zIn, show evPP 0 α ε = 0 by simp [evPP], mul_zero, sub_zero] at this
  · have := r₂.trans (hm _ (le_max_right _ _))
    simp only [zChain_zInD, evPP_sum, evPP_C_mul_X_pow] at this
    exact this

/-! ### Auxiliary bounds for the sign change -/

theorem norm_pairEval_le {B B' : ℝ → ℂ} {L A : ℝ} (uv : QPoly × QPoly) {x : ℝ} (hx : |x| ≤ A)
    (hB : ‖B x‖ ≤ L) (hB' : ‖B' x‖ ≤ L) :
    ‖pairEval B B' uv x‖ ≤ L * (tlAbs uv.1 A + tlAbs uv.2 A) := by
  have hx' : ‖(x : ℂ)‖ ≤ A := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hL : 0 ≤ L := (norm_nonneg _).trans hB
  rw [pairEval, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
  · exact mul_le_mul hB (norm_tlEval_le _ hx') (norm_nonneg _) hL
  · exact mul_le_mul hB' (norm_tlEval_le _ hx') (norm_nonneg _) hL

/-- `Φ′ = B′ + O(ε)`. -/
theorem zChain_one_sub {B B' : ℝ → ℂ} {L A : ℝ} (N : ℕ) {x ε : ℝ} (hx : |x| ≤ A) (hε : |ε| ≤ 1)
    (hB : ‖B x‖ ≤ L) (hB' : ‖B' x‖ ≤ L) :
    ‖zChain B B' zIn N ε 1 x - B' x‖ ≤ |ε| * (L * ∑ j ∈ Finset.range N,
      (tlAbs (zpDPow 1 (zIn (j + 1))).1 A + tlAbs (zpDPow 1 (zIn (j + 1))).2 A)) := by
  have hL : 0 ≤ L := (norm_nonneg _).trans hB
  have h0 : pairEval B B' (zpDPow 1 (zIn 0)) x = B' x := by
    simp [pairEval, zpDPow, zpD, zIn, transPq_vals.1, tlEval_add, tlEval_mul, tlDeriv,
      tlDerivAux]
  rw [zChain, Finset.sum_range_succ', pow_zero, one_mul, h0, add_sub_cancel_right,
    Finset.mul_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_succ]
  have hp := norm_pairEval_le (zpDPow 1 (zIn (j + 1))) hx hB hB'
  have hj : |ε| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg _) hε
  calc |ε| ^ j * |ε| * ‖pairEval B B' (zpDPow 1 (zIn (j + 1))) x‖
      ≤ 1 * |ε| * (L * (tlAbs (zpDPow 1 (zIn (j + 1))).1 A + tlAbs (zpDPow 1 (zIn (j + 1))).2 A)) := by
        gcongr
    _ = _ := by ring

/-- `B′` is Lipschitz: `|B′(x) − B′(y)| ≤ 2AL|x − y|` on `[−A, A]`. -/
theorem norm_sub_le_of_deriv {B B' : ℝ → ℂ} {L A : ℝ} (hB' : ∀ x, HasDerivAt B' (-2 * x * B x) x)
    (hL : ∀ x : ℝ, |x| ≤ A → ‖B x‖ ≤ L) {x y : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ A) :
    ‖B' y - B' x‖ ≤ 2 * A * L * |y - x| := by
  have hconv : Convex ℝ (Icc (-A) A) := convex_Icc _ _
  have := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := B') (C := 2 * A * L)
    (fun z _ => (hB' z).hasDerivWithinAt) (fun z hz => ?_) (abs_le.1 hx) (abs_le.1 hy)
  · simpa [Real.norm_eq_abs] using this
  · have hz' : |z| ≤ A := abs_le.2 hz
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL z hz')
    norm_num
    have hA0 : 0 ≤ A := (abs_nonneg z).trans hz'
    calc 2 * |z| * ‖B z‖ ≤ 2 * A * L :=
          mul_le_mul (by linarith) (hL z hz') (norm_nonneg _) (by positivity)
      _ = _ := rfl

end Azurite.DLMF
