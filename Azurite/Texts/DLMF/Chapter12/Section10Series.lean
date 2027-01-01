/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section10Olver

@[expose] public section

/-!
# DLMF §12.10: the expansions with Olver's coefficients

`pcfgr 1 μ = ½(1 + pcfGr μ)`, `pcfgr (−1) μ = ½(1 + 1/pcfGr μ)`: the functions `g(μ)/h(μ)` and `ḡ(μ)μ√2h(μ)` of 12.10.14, 12.10.28 in closed form. The parity of the `Qₛ`
(`Qₛ(1) = 0` for even `s ≥ 2`) and `1/pcfGr ~ ∑(−1)ˢTₛ(−1)μ^{−2s}` give `pcfgr c μ·∑cˢQₛ(1)μ^{−2s} ~ 1` (`exists_lgG_bound`), and so the expansions of `U`, `U′` in the
`Qₛ`, `Vₛ`, uniformly for all half-lines `LGLine c m y x₁` (`exists_lgQ_bound`).
-/

open Complex Set Filter Topology Polynomial
open scoped Real

namespace Azurite.DLMF

/-! ### Products of truncated series -/

/-- `(∑_{i<n}aᵢu^{−i})(∑_{j<n}bⱼu^{−j}) = ∑_{s<n}(∑_{i+j=s}aᵢbⱼ)u^{−s} + O(u^{−n})`. -/
theorem trunc_mul_le (a b : ℕ → ℂ) (n : ℕ) {A B u : ℝ} (hu : 1 ≤ u) (hA : ∀ i < n, ‖a i‖ ≤ A) (hB : ∀ i < n, ‖b i‖ ≤ B) :
    ‖(∑ i ∈ Finset.range n, a i / (u : ℂ) ^ i) * (∑ j ∈ Finset.range n, b j / (u : ℂ) ^ j) -
      ∑ s ∈ Finset.range n, (∑ p ∈ Finset.antidiagonal s, a p.1 * b p.2) / (u : ℂ) ^ s‖ ≤ n ^ 2 * (A * B) / u ^ n := by
  classical
  have hu0 : 0 < u := by linarith
  have huc : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu0.ne'
  set f : ℕ × ℕ → ℂ := fun p => a p.1 * b p.2 / (u : ℂ) ^ (p.1 + p.2) with hf
  have h1 : (∑ i ∈ Finset.range n, a i / (u : ℂ) ^ i) * (∑ j ∈ Finset.range n, b j / (u : ℂ) ^ j) = ∑ p ∈ Finset.range n ×ˢ Finset.range n, f p := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun p _ => by simp only [hf]; rw [pow_add]; field_simp
  have h2 : ∑ s ∈ Finset.range n, (∑ p ∈ Finset.antidiagonal s, a p.1 * b p.2) / (u : ℂ) ^ s =
      ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 < n), f p := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2) (t := Finset.range n) (fun p hp => Finset.mem_range.2 (Finset.mem_filter.1 hp).2)]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' := Finset.mem_range.1 hs
    rw [Finset.sum_div]
    refine Finset.sum_congr ?_ fun p hp => ?_
    · ext p
      simp only [Finset.mem_antidiagonal, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · simp only [hf]; rw [(Finset.mem_filter.1 hp).2]
  rw [h1, h2, ← Finset.sum_filter_add_sum_filter_not (Finset.range n ×ˢ Finset.range n) (fun p => p.1 + p.2 < n), add_sub_cancel_left]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 hn)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 hn)
  have hb : ∀ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => ¬p.1 + p.2 < n), ‖f p‖ ≤ A * B / u ^ n := fun p hp => by
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    obtain ⟨h3, h4⟩ := Finset.mem_product.1 hp1
    simp only [hf]
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu0.le]
    exact div_le_div₀ (by positivity) (mul_le_mul (hA _ (Finset.mem_range.1 h3)) (hB _ (Finset.mem_range.1 h4)) (norm_nonneg _) hA0) (by positivity)
      (pow_le_pow_right₀ hu (not_lt.1 hp2))
  refine ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ (A * B / u ^ n) hb)).trans ?_
  · rw [nsmul_eq_mul, mul_div_assoc ((n : ℝ) ^ 2)]
    refine mul_le_mul_of_nonneg_right ?_ (show 0 ≤ A * B / u ^ n by positivity)
    have := Finset.card_filter_le (Finset.range n ×ˢ Finset.range n) (fun p => ¬p.1 + p.2 < n)
    rw [Finset.card_product, Finset.card_range] at this
    rw [sq]; exact_mod_cast this

/-- `∑_{s<n}cˢQₛ(1)u^{−s}`. -/
noncomputable def lgL (c : ℂ) (n : ℕ) (u : ℝ) : ℂ := ∑ s ∈ Finset.range n, c ^ s * (((lgQ s).eval 1 : ℚ) : ℂ) / (u : ℂ) ^ s

/-- `L·S_T = S_Q + O(u^{−n})` for the coefficients evaluated by any linear map. -/
theorem exists_lgL_mul (φ : ℂ → ℚ[X] →ₗ[ℚ] ℂ) (r : ℝ) (hφ : ∀ P : ℚ[X], ∃ B : ℝ, ∀ p : ℂ, ‖p‖ ≤ r → ‖φ p P‖ ≤ B) {c : ℂ} (hc : ‖c‖ = 1) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ℝ) (p : ℂ), 1 ≤ u → ‖p‖ ≤ r →
      ‖lgL c n u * (∑ s ∈ Finset.range n, c ^ s * φ p (lgT s) / (u : ℂ) ^ s) - ∑ s ∈ Finset.range n, c ^ s * φ p (lgQ s) / (u : ℂ) ^ s‖ ≤ C / u ^ n := by
  choose B hB using fun s => hφ (lgT s)
  set A := ∑ s ∈ Finset.range n, ‖(((lgQ s).eval 1 : ℚ) : ℂ)‖
  set B' := ∑ s ∈ Finset.range n, |B s|
  refine ⟨n ^ 2 * (A * B'), by positivity, fun u p hu hp => ?_⟩
  have h := trunc_mul_le (fun s => c ^ s * (((lgQ s).eval 1 : ℚ) : ℂ)) (fun s => c ^ s * φ p (lgT s)) n (A := A) (B := B') hu (fun i hi => ?_) fun i hi => ?_
  · refine (le_of_eq ?_).trans h
    congr 2
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    rw [lgQ_eq_sum s, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← smul_eq_C_mul, map_smul, ← Finset.mem_antidiagonal.1 hi, pow_add, Rat.smul_def]; ring
  · rw [norm_mul, norm_pow, hc, one_pow, one_mul]
    exact Finset.single_le_sum (f := fun s => ‖(((lgQ s).eval 1 : ℚ) : ℂ)‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.2 hi)
  · rw [norm_mul, norm_pow, hc, one_pow, one_mul]
    exact ((hB i p hp).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun s => |B s|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hi))

/-! ### `g(μ)` -/

/-- `½(1 + pcfGr μ)` for `c = 1`, `½(1 + 1/pcfGr μ)` for `c = −1`. -/
noncomputable def pcfgr (c : ℂ) (μ : ℝ) : ℝ := by classical exact if c = 1 then (1 + pcfGr μ) / 2 else (1 + (pcfGr μ)⁻¹) / 2

theorem lgG_one (μ : ℝ) : pcfgr 1 μ = (1 + pcfGr μ) / 2 := by simp [pcfgr]
theorem lgG_neg_one (μ : ℝ) : pcfgr (-1) μ = (1 + (pcfGr μ)⁻¹) / 2 := by
  rw [pcfgr]; exact ite_eq_right (by norm_num)

theorem half_le_lgG (c : ℂ) {μ : ℝ} (hμ : 0 < μ) : 1 / 2 ≤ pcfgr c μ := by
  have h := pcfGr_pos hμ
  have h' := inv_pos.2 h
  unfold pcfgr; split_ifs <;> linarith

theorem exists_pcfGr_two_sided : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → 1 / 2 ≤ (pcfGr μ)⁻¹ ∧ (pcfGr μ)⁻¹ ≤ 2 ∧ pcfGr μ ≤ 2 := by
  obtain ⟨C, u₀, hC, hu, h⟩ := exists_pcfGr_bound 1
  refine ⟨max u₀ (2 * C), hu.trans (le_max_left _ _), fun μ hμ hu' => ?_⟩
  have hu1 : 0 < μ ^ 2 := by positivity
  have h1 := h μ hμ ((le_max_left _ _).trans hu')
  have h2 : C / μ ^ 2 ≤ 1 / 2 := by rw [div_le_iff₀ hu1]; linarith [(le_max_right u₀ (2 * C)).trans hu']
  have e : lgS lgT (-1) 1 (μ ^ 2) (-1) = ((1 : ℝ) : ℂ) := by simp [lgS, lgT_zero]
  rw [e, pow_one, ← ofReal_sub, Complex.norm_real] at h1
  obtain ⟨l, r⟩ := abs_le.1 (h1.trans h2)
  have hp := pcfGr_pos hμ
  refine ⟨by linarith, by linarith, ?_⟩
  have h3 : 1 / 2 ≤ (pcfGr μ)⁻¹ := by linarith
  have := one_div_le_one_div_of_le (by norm_num) h3
  rw [one_div, inv_inv] at this
  linarith

theorem norm_lgL_le {c : ℂ} (hc : ‖c‖ = 1) (n : ℕ) {u : ℝ} (hu : 1 ≤ u) : ‖lgL c n u‖ ≤ ∑ s ∈ Finset.range n, ‖(((lgQ s).eval 1 : ℚ) : ℂ)‖ := by
  refine norm_sum_le_of_le _ fun s _ => ?_
  rw [norm_div, norm_mul, norm_pow, hc, one_pow, one_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact div_le_self (norm_nonneg _) (one_le_pow₀ hu)

theorem lgL_add {n : ℕ} (hn : n ≠ 0) (u : ℝ) : lgL 1 n u + lgL (-1) n u = 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [lgL, lgL, ← Finset.sum_add_distrib, Finset.sum_range_succ', Finset.sum_eq_zero fun s _ => ?_]
  · simp [lgQ_zero]; norm_num
  · rcases Nat.even_or_odd (s + 1) with h | h
    · rw [lgQ_eval_one_even h (Nat.succ_ne_zero s)]; simp
    · rw [h.neg_one_pow, one_pow]; ring

/-- `pcfgr c μ·∑_{s<n}cˢQₛ(1)μ^{−2s} = 1 + O(μ^{−2n})`. -/
theorem exists_lgG_bound {c : ℂ} (hc : c = 1 ∨ c = -1) (n : ℕ) : ∃ C u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ‖pcfgr c μ * lgL c n (μ ^ 2) - 1‖ ≤ C / (μ ^ 2) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, 1, zero_le_one, le_rfl, fun μ _ _ => by simp [lgL]⟩
  obtain ⟨C₁, u₁, hC₁, hu₁, h1⟩ := exists_pcfGr_bound n
  obtain ⟨C₂, hC₂, h2⟩ := exists_lgL_mul (fun p => (Polynomial.aeval p).toLinearMap) 1 (fun P => by
    obtain ⟨B, -, hB⟩ := exists_aeval_bound P 1; exact ⟨B, hB⟩) (c := -1) (by simp) n
  obtain ⟨u₃, hu₃, h3⟩ := exists_pcfGr_two_sided
  set A := ∑ s ∈ Finset.range n, ‖(((lgQ s).eval 1 : ℚ) : ℂ)‖ with hA
  have hA0 : 0 ≤ A := by positivity
  -- `L₋/pcfGr = L₊ + O`
  have key (μ : ℝ) (hμ : 0 < μ) (hu : max u₁ u₃ ≤ μ ^ 2) : ‖lgL (-1) n (μ ^ 2) * ((pcfGr μ)⁻¹ : ℝ) - lgL 1 n (μ ^ 2)‖ ≤ (A * C₁ + C₂) / (μ ^ 2) ^ n := by
    have hu1 : 1 ≤ μ ^ 2 := hu₁.trans ((le_max_left _ _).trans hu)
    have k1 := h1 μ hμ ((le_max_left _ _).trans hu)
    have k2 := h2 (μ ^ 2) (-1) hu1 (by simp)
    have e : ∑ s ∈ Finset.range n, (-1 : ℂ) ^ s * (Polynomial.aeval (-1 : ℂ)).toLinearMap (lgQ s) / ((μ ^ 2 : ℝ) : ℂ) ^ s = lgL 1 n (μ ^ 2) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      have h5 := congrArg (Polynomial.aeval (1 : ℂ)) (lgQ_comp_neg s)
      rw [Polynomial.aeval_comp] at h5
      simp only [map_neg, aeval_X, map_mul, map_pow, map_one] at h5
      have h6 : Polynomial.aeval (1 : ℂ) (lgQ s) = (((lgQ s).eval 1 : ℚ) : ℂ) := by
        rw [show (1 : ℂ) = algebraMap ℚ ℂ 1 by simp, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval]; rfl
      rw [AlgHom.toLinearMap_apply, h5, h6, one_pow, ← mul_assoc, ← mul_pow]; norm_num
    rw [e] at k2
    have e2 : lgL (-1) n (μ ^ 2) * ((pcfGr μ)⁻¹ : ℝ) - lgL 1 n (μ ^ 2) = lgL (-1) n (μ ^ 2) * (((pcfGr μ)⁻¹ : ℝ) - lgS lgT (-1) n (μ ^ 2) (-1)) +
      (lgL (-1) n (μ ^ 2) * lgS lgT (-1) n (μ ^ 2) (-1) - lgL 1 n (μ ^ 2)) := by ring
    rw [e2, add_div]
    refine (norm_add_le _ _).trans (add_le_add ?_ k2)
    rw [norm_mul, mul_div_assoc]
    exact mul_le_mul (norm_lgL_le (by simp) n hu1) k1 (norm_nonneg _) hA0
  refine ⟨A * C₁ + C₂, max u₁ u₃, by positivity, hu₁.trans (le_max_left _ _), fun μ hμ hu => ?_⟩
  have k := key μ hμ hu
  have hsum := lgL_add hn.ne' (μ ^ 2)
  have hK0 : 0 ≤ (A * C₁ + C₂) / (μ ^ 2) ^ n := by positivity
  rcases hc with rfl | rfl
  · -- `½(1 + G)L₊ − 1 = −½G(L₋/G − L₊)`
    have hG := pcfGr_pos hμ
    have e : (pcfgr 1 μ : ℂ) * lgL 1 n (μ ^ 2) - 1 = -(pcfGr μ / 2 : ℝ) * (lgL (-1) n (μ ^ 2) * ((pcfGr μ)⁻¹ : ℝ) - lgL 1 n (μ ^ 2)) := by
      have hGc : (pcfGr μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hG.ne'
      rw [lgG_one]
      push_cast
      field_simp
      linear_combination hsum
    rw [e, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have := (h3 μ hμ ((le_max_right _ _).trans hu)).2.2
    calc _ ≤ 1 * ((A * C₁ + C₂) / (μ ^ 2) ^ n) := mul_le_mul (by linarith) k (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  · have e : (pcfgr (-1) μ : ℂ) * lgL (-1) n (μ ^ 2) - 1 = 1 / 2 * (lgL (-1) n (μ ^ 2) * ((pcfGr μ)⁻¹ : ℝ) - lgL 1 n (μ ^ 2)) := by
      rw [lgG_neg_one]; push_cast; linear_combination (1 / 2) * hsum
    rw [e, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linarith [norm_nonneg (lgL (-1) n (μ ^ 2) * ((pcfGr μ)⁻¹ : ℝ) - lgL 1 n (μ ^ 2))]

/-! ### The expansions -/

/-- `−w′e^{uξ}(t² − c)^{−¼}/u`. -/
noncomputable def lgX (c : ℂ) (u : ℝ) (w' : ℂ → ℂ) (t : ℂ) : ℂ := -(cexp (u * lgξ c t) * w' t / (lgρ c t * u))

theorem lgX_eq_mul {b c t : ℂ} (h : lgq c t ∈ slitPlane) (hbc : b * c = 1) {u : ℝ} (hu : u ≠ 0) (w w' : ℂ → ℂ) :
    lgX c u w' t = lgY c u w t + (1 / 2 * b * lgp c t * (lgp c t ^ 2 - 1) * lgY c u w t - lgZ c u w w' t) / u := by
  have hρ0 := lgρ_ne_zero h
  have huc : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu
  have hq0 := lgq_ne_zero h
  rw [lgp_sq h, lgX, lgY, lgZ, lgp]
  have hq : lgq c t = lgρ c t ^ 4 := by rw [← lgr_sq, ← lgρ_sq]; ring
  rw [hq, ← lgρ_sq]
  generalize lgρ c t = ρ at *
  field_simp
  linear_combination (-(t * w t)) * hbc

theorem lgX_eq {c t : ℂ} (h : lgq c t ∈ slitPlane) (hc : c ^ 2 = 1) {u : ℝ} (hu : u ≠ 0) (w w' : ℂ → ℂ) :
    lgX c u w' t = lgY c u w t + (1 / 2 * c * lgp c t * (lgp c t ^ 2 - 1) * lgY c u w t - lgZ c u w w' t) / u :=
  lgX_eq_mul (b := c) h (by rw [← sq, hc]) hu w w'

/-- `S_V = S_Q + (½cp(p² − 1)S_Q − S_{Q,ξ})/u + O(u^{−n})`. -/
theorem exists_lgDer_bound (c : ℂ) (n : ℕ) (r : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ℝ) (p : ℂ), 1 ≤ u → ‖p‖ ≤ r →
    ‖lgS lgQ c n u p + (1 / 2 * c * p * (p ^ 2 - 1) * lgS lgQ c n u p - lgSD lgQ c n u p) / u - lgS (lgDer lgQ) c n u p‖ ≤ C / u ^ n := by
  -- the last term
  set D : ℕ → ℂ → ℂ := fun s p => c ^ s * (1 / 2 * c * p * (p ^ 2 - 1) * aeval p (lgQ s) - -c * (p ^ 2 - 1) ^ 2 * aeval p (derivative (lgQ s))) with hD
  have hexact (u : ℝ) (hu : 1 ≤ u) (p : ℂ) : lgS lgQ c n u p + (1 / 2 * c * p * (p ^ 2 - 1) * lgS lgQ c n u p - lgSD lgQ c n u p) / u - lgS (lgDer lgQ) c n u p =
      if n = 0 then 0 else D (n - 1) p / (u : ℂ) ^ n := by
    have huc : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
    have h1 : (1 / 2 * c * p * (p ^ 2 - 1) * lgS lgQ c n u p - lgSD lgQ c n u p) / u = ∑ s ∈ Finset.range n, D s p / (u : ℂ) ^ (s + 1) := by
      rw [lgS, lgSD, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [hD]; rw [pow_succ (u : ℂ) s]; field_simp
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [lgS, lgSD]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [h1, ite_eq_right (Nat.succ_ne_zero j), Nat.succ_eq_add_one, Nat.add_sub_cancel, Finset.sum_range_succ, lgS, lgS, Finset.sum_range_succ', Finset.sum_range_succ' _ j]
      have h2 : ∀ s ∈ Finset.range j, c ^ (s + 1) * aeval p (lgDer lgQ (s + 1)) / (u : ℂ) ^ (s + 1) = c ^ (s + 1) * aeval p (lgQ (s + 1)) / (u : ℂ) ^ (s + 1) + D s p / (u : ℂ) ^ (s + 1) := fun s _ => by
        rw [← add_div]; congr 1
        simp only [hD, lgDer, map_add, map_mul, map_sub, map_pow, aeval_X, aeval_C, map_one, eq_ratCast]; push_cast; rw [pow_succ]; ring
      rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, lgDer]
      ring
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℂ, ‖p‖ ≤ r → ‖D (n - 1) p‖ ≤ B := by
    have hcont : Continuous (D (n - 1)) := by
      simp only [hD]
      exact continuous_const.mul (((by fun_prop : Continuous fun p : ℂ => 1 / 2 * c * p * (p ^ 2 - 1)).mul (Polynomial.continuous_aeval _)).sub
        ((by fun_prop : Continuous fun p : ℂ => -c * (p ^ 2 - 1) ^ 2).mul (Polynomial.continuous_aeval _)))
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨max B 0, le_max_right _ _, fun p hp => (hB p (by simpa using hp)).trans (le_max_left _ _)⟩
  refine ⟨B, hB0, fun u p hu hp => ?_⟩
  rw [hexact u hu p]
  split_ifs with h0
  · rw [norm_zero]; positivity
  · rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact div_le_div_of_nonneg_right (hB p hp) (by positivity)

/-- The uniform expansion with a general normalization `G`. -/
theorem exists_lgQ_bound_mul {b c : ℂ} (hbc : b * c = 1) (hcn : ‖c‖ = 1) {G : ℝ → ℂ} {u₃ : ℝ} (hG2 : ∀ μ : ℝ, 0 < μ → u₃ ≤ μ ^ 2 → 1 / 2 ≤ ‖G μ‖ ∧ ‖G μ‖ ≤ 2)
    (hGL : ∀ n : ℕ, ∃ C u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ‖G μ * lgL b n (μ ^ 2) - 1‖ ≤ C / (μ ^ 2) ^ n) {m : ℝ} (hm : 0 < m) (n : ℕ) : ∃ C u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 →
    ∀ y x₁ : ℝ, LGLineSlit c m y x₁ → ∀ x, x₁ ≤ x →
    ‖lgY c (μ ^ 2) (pcfLG c μ) (x + y * I) / (lgH c μ * G μ) - lgS lgQ b n (μ ^ 2) (lgp c (x + y * I))‖ ≤ C / (μ ^ 2) ^ n ∧
    ‖lgX c (μ ^ 2) (pcfLGD c μ) (x + y * I) / (lgH c μ * G μ) - lgS (lgDer lgQ) b n (μ ^ 2) (lgp c (x + y * I))‖ ≤ C / (μ ^ 2) ^ n := by
  have hbn : ‖b‖ = 1 := by have := congrArg norm hbc; rwa [norm_mul, hcn, mul_one, norm_one] at this
  set r := 1 + 1 / m with hr
  obtain ⟨C₁, u₁, hC₁, hu₁, h1⟩ := exists_lg_bound_mul hbc hcn hm n
  obtain ⟨C₂, hC₂, h2⟩ := exists_lgL_mul (fun p => (Polynomial.aeval p).toLinearMap) r (fun P => by
    obtain ⟨B, -, hB⟩ := exists_aeval_bound P r; exact ⟨B, hB⟩) hbn n
  obtain ⟨C₃, hC₃, h3⟩ := exists_lgL_mul (fun p => (LinearMap.mulLeft ℚ (-b * (p ^ 2 - 1) ^ 2)).comp ((Polynomial.aeval p).toLinearMap.comp Polynomial.derivative)) r (fun P => by
    obtain ⟨B, hB0, hB⟩ := exists_aeval_bound (derivative P) r
    refine ⟨(r ^ 2 + 1) ^ 2 * B, fun p hp => ?_⟩
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
    rw [norm_mul, norm_mul, norm_neg, hbn, one_mul, norm_pow]
    have : ‖p ^ 2 - 1‖ ≤ r ^ 2 + 1 := (norm_sub_le _ _).trans (by rw [norm_pow, norm_one]; gcongr)
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) this 2) (hB p hp) (norm_nonneg _) (by positivity)) hbn n
  obtain ⟨C₄, u₄, hC₄, hu₄, h4⟩ := hGL n
  obtain ⟨C₅, hC₅, h5⟩ := exists_lgDer_bound b n r
  -- bounds for the truncated series in the `Tₛ`
  obtain ⟨B₁, hB₁0, hB₁⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : ℝ) (p : ℂ), 1 ≤ u → ‖p‖ ≤ r → ‖lgS lgT b n u p‖ ≤ B ∧ ‖lgSD lgT b n u p‖ ≤ B := by
    choose B hB0 hB using fun s => exists_aeval_bound (lgT s) r
    choose B' hB'0 hB' using fun s => exists_aeval_bound (derivative (lgT s)) r
    have hs1 : 0 ≤ ∑ s ∈ Finset.range n, B s := Finset.sum_nonneg fun s _ => hB0 s
    have hs2 : 0 ≤ ∑ s ∈ Finset.range n, (r ^ 2 + 1) ^ 2 * B' s := Finset.sum_nonneg fun s _ => mul_nonneg (by positivity) (hB'0 s)
    refine ⟨∑ s ∈ Finset.range n, B s + ∑ s ∈ Finset.range n, (r ^ 2 + 1) ^ 2 * B' s, add_nonneg hs1 hs2, fun u p hu hp => ⟨?_, ?_⟩⟩
    · refine (norm_sum_le_of_le _ fun s _ => ?_).trans (le_add_of_nonneg_right hs2)
      rw [norm_div, norm_mul, norm_pow, hbn, one_pow, one_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact (div_le_self (norm_nonneg _) (one_le_pow₀ hu)).trans (hB s p hp)
    · refine (norm_sum_le_of_le _ fun s _ => ?_).trans (le_add_of_nonneg_left hs1)
      rw [norm_div, norm_mul, norm_pow, hbn, one_pow, one_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      refine (div_le_self (norm_nonneg _) (one_le_pow₀ hu)).trans ?_
      rw [norm_mul, norm_mul, norm_neg, hbn, one_mul, norm_pow]
      have : ‖p ^ 2 - 1‖ ≤ r ^ 2 + 1 := (norm_sub_le _ _).trans (by rw [norm_pow, norm_one]; gcongr)
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) this 2) (hB' s p hp) (norm_nonneg _) (by positivity)
  -- the general step: `X = S_T + E₁`, `L S_T = S_Q + E₂`, `G L = 1 + E₃`
  have step {G X ST SQ L : ℂ} {ε₁ ε₂ ε₃ B : ℝ} (hG : 1 / 2 ≤ ‖G‖) (a1 : ‖X - ST‖ ≤ ε₁) (a2 : ‖L * ST - SQ‖ ≤ ε₂) (a3 : ‖G * L - 1‖ ≤ ε₃) (hST : ‖ST‖ ≤ B) (hB : 0 ≤ B) :
      ‖X / G - SQ‖ ≤ 2 * (ε₁ + ε₃ * B) + ε₂ := by
    have hG0 : 0 < ‖G‖ := by linarith
    have hGc : G ≠ 0 := norm_pos_iff.1 hG0
    have e : X / G - SQ = G⁻¹ * ((X - ST) - (G * L - 1) * ST) + (L * ST - SQ) := by field_simp; ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ a2)
    rw [norm_mul, norm_inv]
    refine mul_le_mul ?_ ((norm_sub_le _ _).trans (add_le_add a1 ?_)) (norm_nonneg _) zero_le_two
    · have := one_div_le_one_div_of_le (by norm_num) hG; rw [one_div] at this; linarith
    · rw [norm_mul]; exact mul_le_mul a3 hST (norm_nonneg _) ((norm_nonneg _).trans a3)
  set K := 2 * (C₁ + C₄ * B₁) + C₂ with hK
  set K' := 2 * (C₁ + C₄ * B₁) + C₃ with hK'
  have hK0 : 0 ≤ K := by positivity
  have hK'0 : 0 ≤ K' := by positivity
  have hr0 : 0 ≤ r := by positivity
  refine ⟨K + (1 / 2 * r * (r ^ 2 + 1) * K + K') + C₅, max (max u₁ u₄) u₃, by positivity, hu₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun μ hμ hu y x₁ hL x hx => ?_⟩
  have hu1 : u₁ ≤ μ ^ 2 := ((le_max_left _ _).trans (le_max_left _ _)).trans hu
  have hu4 : u₄ ≤ μ ^ 2 := ((le_max_right _ _).trans (le_max_left _ _)).trans hu
  have h1u : 1 ≤ μ ^ 2 := hu₁.trans hu1
  have hu0 : 0 < μ ^ 2 := by positivity
  have hp : ‖lgp c (x + y * I)‖ ≤ r :=
    lgp_norm_sq_le hcn (hL x hx).1 hm ((le_mul_of_one_le_right hm.le (by nlinarith [sq_nonneg x])).trans (hL x hx).2.2)
  obtain ⟨k1, k2⟩ := h1 μ hμ hu1 y x₁ hL x hx
  have k3 := h2 (μ ^ 2) _ h1u hp
  have k4 := h3 (μ ^ 2) _ h1u hp
  have k5 := h4 μ hμ hu4
  have k6 := h5 (μ ^ 2) _ h1u hp
  have hG := (hG2 μ hμ ((le_max_right _ _).trans hu)).1
  obtain ⟨b1, b2⟩ := hB₁ (μ ^ 2) _ h1u hp
  set P := ((μ ^ 2) ^ n)⁻¹ with hP
  have hP0 : 0 < P := by positivity
  have s1 := step hG k1 k3 k5 b1 hB₁0
  have s2 := step hG k2 (SQ := lgSD lgQ b n (μ ^ 2) (lgp c (x + y * I))) (ε₂ := C₃ / (μ ^ 2) ^ n) k4 k5 b2 hB₁0
  have s1' : ‖lgY c (μ ^ 2) (pcfLG c μ) (x + y * I) / (lgH c μ * G μ) - lgS lgQ b n (μ ^ 2) (lgp c (x + y * I))‖ ≤ K * P := by
    rw [← div_div]; refine s1.trans_eq ?_; rw [hK, hP]; ring
  have s2' : ‖lgZ c (μ ^ 2) (pcfLG c μ) (pcfLGD c μ) (x + y * I) / (lgH c μ * G μ) - lgSD lgQ b n (μ ^ 2) (lgp c (x + y * I))‖ ≤ K' * μ ^ 2 * P := by
    rw [← div_div]; refine s2.trans ?_
    rw [hK', hP, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    have hh : ((μ ^ 2) ^ n)⁻¹ ≤ μ ^ 2 * ((μ ^ 2) ^ n)⁻¹ := le_mul_of_one_le_left hP0.le h1u
    have q1 := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * (C₄ * B₁) by positivity)
    have q2 := mul_le_mul_of_nonneg_left hh hC₃
    linarith
  constructor
  · refine s1'.trans ?_
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ hP0.le
    have : 0 ≤ 1 / 2 * r * (r ^ 2 + 1) * K + K' := by positivity
    linarith
  · rw [lgX_eq_mul (hL x hx).1 hbc hu0.ne' (pcfLG c μ)]
    set Y' := lgY c (μ ^ 2) (pcfLG c μ) (x + y * I) / (lgH c μ * G μ)
    set Z' := lgZ c (μ ^ 2) (pcfLG c μ) (pcfLGD c μ) (x + y * I) / (lgH c μ * G μ)
    set p := lgp c (x + y * I)
    have hμc : ((μ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hu0.ne'
    have e : (lgY c (μ ^ 2) (pcfLG c μ) (x + y * I) + (1 / 2 * b * p * (p ^ 2 - 1) * lgY c (μ ^ 2) (pcfLG c μ) (x + y * I) -
        lgZ c (μ ^ 2) (pcfLG c μ) (pcfLGD c μ) (x + y * I)) / ((μ ^ 2 : ℝ) : ℂ)) / (lgH c μ * G μ) - lgS (lgDer lgQ) b n (μ ^ 2) p =
      (Y' - lgS lgQ b n (μ ^ 2) p) + (1 / 2 * b * p * (p ^ 2 - 1) * (Y' - lgS lgQ b n (μ ^ 2) p) - (Z' - lgSD lgQ b n (μ ^ 2) p)) / ((μ ^ 2 : ℝ) : ℂ) +
      (lgS lgQ b n (μ ^ 2) p + (1 / 2 * b * p * (p ^ 2 - 1) * lgS lgQ b n (μ ^ 2) p - lgSD lgQ b n (μ ^ 2) p) / ((μ ^ 2 : ℝ) : ℂ) - lgS (lgDer lgQ) b n (μ ^ 2) p) := by
      simp only [Y', Z']; ring
    rw [e, div_eq_mul_inv _ ((μ ^ 2) ^ n), add_mul _ C₅, add_mul K]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add s1' ?_)) (k6.trans_eq (div_eq_mul_inv _ _)))
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hu0.le, div_le_iff₀ hu0]
    have hpp : ‖1 / 2 * b * p * (p ^ 2 - 1)‖ ≤ 1 / 2 * r * (r ^ 2 + 1) := by
      rw [norm_mul, norm_mul, norm_mul, hbn, mul_one, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      have : ‖p ^ 2 - 1‖ ≤ r ^ 2 + 1 := (norm_sub_le _ _).trans (by rw [norm_pow, norm_one]; gcongr)
      gcongr
    have q1 : ‖1 / 2 * b * p * (p ^ 2 - 1) * (Y' - lgS lgQ b n (μ ^ 2) p)‖ ≤ 1 / 2 * r * (r ^ 2 + 1) * (K * P) := by
      rw [norm_mul]; exact mul_le_mul hpp s1' (norm_nonneg _) (by positivity)
    refine (norm_sub_le _ _).trans ((add_le_add q1 s2').trans ?_)
    have q2 : 1 / 2 * r * (r ^ 2 + 1) * (K * P) ≤ 1 / 2 * r * (r ^ 2 + 1) * (K * P) * μ ^ 2 := le_mul_of_one_le_right (by positivity) h1u
    linarith

/-- **The uniform expansion of `U(−½cμ², μt√2)` and its derivative in Olver's normalization.** -/
theorem exists_lgQ_bound {c : ℂ} (hc : c = 1 ∨ c = -1) {m : ℝ} (hm : 0 < m) (n : ℕ) : ∃ C u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 →
    ∀ y x₁ : ℝ, LGLine c m y x₁ → ∀ x, x₁ ≤ x →
    ‖lgY c (μ ^ 2) (pcfLG c μ) (x + y * I) / (lgH c μ * pcfgr c μ) - lgS lgQ c n (μ ^ 2) (lgp c (x + y * I))‖ ≤ C / (μ ^ 2) ^ n ∧
    ‖lgX c (μ ^ 2) (pcfLGD c μ) (x + y * I) / (lgH c μ * pcfgr c μ) - lgS (lgDer lgQ) c n (μ ^ 2) (lgp c (x + y * I))‖ ≤ C / (μ ^ 2) ^ n := by
  have hc2 : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hcn : ‖c‖ = 1 := by rcases hc with rfl | rfl <;> simp
  obtain ⟨u₃, -, h3⟩ := exists_pcfGr_two_sided
  have h1 (μ : ℝ) (hμ : 0 < μ) (hu : u₃ ≤ μ ^ 2) : 1 / 2 ≤ ‖((pcfgr c μ : ℝ) : ℂ)‖ ∧ ‖((pcfgr c μ : ℝ) : ℂ)‖ ≤ 2 := by
    have h0 := half_le_lgG c hμ
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    obtain ⟨a, b, d⟩ := h3 μ hμ hu
    refine ⟨h0, ?_⟩
    rcases hc with rfl | rfl
    · rw [lgG_one]; linarith
    · rw [lgG_neg_one]; linarith
  obtain ⟨C, u₀, hC, hu, h⟩ := exists_lgQ_bound_mul (b := c) (c := c) (by rw [← sq, hc2]) hcn (G := fun μ => (pcfgr c μ : ℝ)) h1 (exists_lgG_bound hc) hm n
  exact ⟨C, u₀, hC, hu, fun μ hμ hu y x₁ hL => h μ hμ hu y x₁ hL.slit⟩

end Azurite.DLMF
