/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Transcendental.ReciprocalGammaNear
public import Azurite.Theory.Transcendental.DigammaComplex
public import Azurite.Texts.DLMF.Chapter5.Section15
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section

/-!
# Second-order expansions of quotients of complex gamma functions

The estimates behind the paths of `AzComplexBigExpFloat/GammaTaylor.lean` and `BetaTaylor.lean`.

* `taylor_three`: for `F` holomorphic and bounded by `M` on `|z| ≤ ρ`, the remainder of its Maclaurin polynomial of degree `2` is at most
  `2M(|z|/ρ)³` for `|z| ≤ ρ/4`, and its difference at `z` and `z̄` at most `12M|Im z||z|²/ρ³`.
* `expansion_of_logDeriv`: for `F′ = FD`, `F(0) = 1`, with `|D| ≤ Λ` and `ρΛ ≤ 1`: `F(z) = 1 + D(0)z + ½(D(0)² + D′(0))z² + R`.
-/

open Complex Filter Topology Finset Metric
open scoped Nat

namespace Azurite.CGamma

theorem norm_pow_sub_pow_le' {z w : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) : ∀ n : ℕ, ‖z ^ (n + 1) - w ^ (n + 1)‖ ≤ (n + 1) * ‖z - w‖ * r ^ n
  | 0 => by simp
  | n + 1 => by
    have hr : 0 ≤ r := (norm_nonneg z).trans hz
    have ih := norm_pow_sub_pow_le' hz hw n
    have e : z ^ (n + 1 + 1) - w ^ (n + 1 + 1) = z * (z ^ (n + 1) - w ^ (n + 1)) + (z - w) * w ^ (n + 1) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 : ‖z‖ * ‖z ^ (n + 1) - w ^ (n + 1)‖ ≤ r * ((n + 1) * ‖z - w‖ * r ^ n) := mul_le_mul hz ih (norm_nonneg _) hr
    have h2 : ‖z - w‖ * ‖w‖ ^ (n + 1) ≤ ‖z - w‖ * r ^ (n + 1) := by gcongr
    calc _ ≤ r * ((n + 1) * ‖z - w‖ * r ^ n) + ‖z - w‖ * r ^ (n + 1) := add_le_add h1 h2
      _ = _ := by push_cast; ring

/-- The Maclaurin polynomial of degree `2`. -/
noncomputable def poly2 (c₀ c₁ c₂ z : ℂ) : ℂ := c₀ + c₁ * z + c₂ * z ^ 2

/-- **Cauchy's estimates for the remainder of degree `3`.** -/
theorem taylor_three {F : ℂ → ℂ} {ρ M : ℝ} (hρ : 0 < ρ) (hF : DiffContOnCl ℂ F (ball 0 ρ)) (hM : ∀ z, ‖z‖ ≤ ρ → ‖F z‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ ρ / 4) :
    ‖F z - poly2 (F 0) (deriv F 0) (deriv (deriv F) 0 / 2) z‖ ≤ 2 * M * (‖z‖ / ρ) ^ 3 ∧
      ‖(F z - poly2 (F 0) (deriv F 0) (deriv (deriv F) 0 / 2) z) -
        (F ((starRingEnd ℂ) z) - poly2 (F 0) (deriv F 0) (deriv (deriv F) 0 / 2) ((starRingEnd ℂ) z))‖ ≤ 12 * M * |z.im| * ‖z‖ ^ 2 / ρ ^ 3 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simpa using hρ.le))
  set c : ℕ → ℂ := fun n => (n ! : ℂ)⁻¹ * iteratedDeriv n F 0 with hc
  have hcb (n : ℕ) : ‖c n‖ ≤ M / ρ ^ n := by
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := ρ) (C := M) n hρ hF fun z hz => hM z (by rw [mem_sphere_zero_iff_norm] at hz; exact hz.le)
    have hf : (0 : ℝ) < (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
    rw [hc]; dsimp only
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hf]
    calc _ ≤ _ := h
      _ = _ := by ring
  have hS {w : ℂ} (hw : ‖w‖ ≤ ρ / 4) : HasSum (fun n => c (n + 3) * w ^ (n + 3)) (F w - poly2 (F 0) (deriv F 0) (deriv (deriv F) 0 / 2) w) := by
    have h := Complex.hasSum_taylorSeries_on_ball (f := F) (c := 0) (r := ρ) hF.differentiableOn (z := w) (by rw [mem_ball_zero_iff]; linarith)
    have h' : HasSum (fun n => c n * w ^ n) (F w) := by
      refine h.congr_fun fun n => ?_
      simp only [hc, sub_zero, smul_eq_mul]; ring
    have h3 := (hasSum_nat_add_iff' 3).mpr h'
    have e : ∑ i ∈ range 3, c i * w ^ i = poly2 (F 0) (deriv F 0) (deriv (deriv F) 0 / 2) w := by
      have f2 : ((2 ! : ℕ) : ℂ)⁻¹ = 1 / 2 := by norm_num [Nat.factorial]
      rw [sum_range_succ, sum_range_succ, sum_range_one]
      simp only [hc, poly2, iteratedDeriv_zero, iteratedDeriv_succ, f2, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one]
      ring
    rwa [e] at h3
  have hzn := norm_nonneg z
  obtain ⟨q, hq⟩ : ∃ q, q = ‖z‖ / ρ := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hq4 : q ≤ 1 / 4 := by rw [hq, div_le_iff₀ hρ]; linarith
  have hqz : ‖z‖ = q * ρ := by rw [hq]; field_simp
  have hzc : ‖(starRingEnd ℂ) z‖ ≤ ρ / 4 := by rw [Complex.norm_conj]; exact hz
  constructor
  · have hg := (hasSum_geometric_of_lt_one hq0 (by linarith)).mul_left (M * q ^ 3)
    have hle := (hS hz).norm_le_of_bounded hg fun n => by
      rw [norm_mul, norm_pow, hqz]
      calc ‖c (n + 3)‖ * (q * ρ) ^ (n + 3) ≤ M / ρ ^ (n + 3) * (q * ρ) ^ (n + 3) := mul_le_mul_of_nonneg_right (hcb _) (by positivity)
        _ = M * q ^ 3 * q ^ n := by rw [mul_pow, pow_add q]; field_simp
    have hinv : (1 - q)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    rw [← hq]
    calc _ ≤ M * q ^ 3 * (1 - q)⁻¹ := hle
      _ ≤ M * q ^ 3 * 2 := by gcongr
      _ = _ := by ring
  · have hg := (hasSum_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)).mul_left (6 * M * |z.im| * q ^ 2 / ρ)
    have hle := ((hS hz).sub (hS hzc)).norm_le_of_bounded hg fun n => by
      have h1 := norm_pow_sub_pow_le' (z := z) (w := (starRingEnd ℂ) z) le_rfl (Complex.norm_conj z).le (n + 2)
      have h2 : ‖z - (starRingEnd ℂ) z‖ = 2 * |z.im| := by
        rw [Complex.sub_conj]; simp
      rw [h2] at h1
      have h3 : ((n + 2 : ℕ) : ℝ) + 1 ≤ 3 * 2 ^ n := by
        have : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
        push_cast; nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := n)]
      have h4 : q ^ n ≤ (1 / 4) ^ n := pow_le_pow_left₀ hq0 hq4 n
      rw [← mul_sub, norm_mul]
      calc ‖c (n + 3)‖ * ‖z ^ (n + 3) - (starRingEnd ℂ) z ^ (n + 3)‖ ≤ M / ρ ^ (n + 3) * (3 * 2 ^ n * (2 * |z.im|) * ‖z‖ ^ (n + 2)) :=
            mul_le_mul (hcb _) (h1.trans (by gcongr)) (norm_nonneg _) (by positivity)
        _ = 6 * M * |z.im| * q ^ 2 / ρ * (2 ^ n * q ^ n) := by rw [hqz, mul_pow, pow_add q, pow_add ρ n 3, pow_add ρ n 2]; field_simp; ring
        _ ≤ 6 * M * |z.im| * q ^ 2 / ρ * (2 ^ n * (1 / 4) ^ n) := by gcongr
        _ = _ := by rw [← mul_pow]; norm_num
    refine hle.trans_eq ?_
    rw [hqz]; field_simp; ring

/-- **Growth from the logarithmic derivative** (Grönwall on rays). -/
theorem norm_le_of_logDeriv {F D : ℂ → ℂ} {ρ Λ : ℝ} (hF0 : F 0 = 1) (hF : ∀ z, ‖z‖ ≤ ρ → HasDerivAt F (F z * D z) z) (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ z, ‖z‖ ≤ ρ → ‖D z‖ ≤ Λ) (hρΛ : ρ * Λ ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ ρ) : ‖F z‖ ≤ 3 := by
  have hray (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖(t : ℂ) * z‖ ≤ ρ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans hz
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt (fun t : ℝ => F (t * z)) (F (t * z) * D (t * z) * z) t := by
    have h1 : HasDerivAt (fun s : ℂ => s * z) z (t : ℂ) := by simpa using (hasDerivAt_id (t : ℂ)).mul_const z
    exact ((hF _ (hray t ht)).comp (t : ℂ) h1).comp_ofReal
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun t : ℝ => F (t * z)) (f' := fun t => F (t * z) * D (t * z) * z) (δ := 1) (K := 1) (ε := 0)
    (a := 0) (b := 1) (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (fun t ht => (hd t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [hF0]) (fun t ht => by
      have ht' := Set.Ico_subset_Icc_self ht
      rw [norm_mul, norm_mul, one_mul, add_zero, mul_assoc]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      calc ‖D (t * z)‖ * ‖z‖ ≤ Λ * ρ := mul_le_mul (hΛ _ (hray t ht')) hz (norm_nonneg z) hΛ0
        _ ≤ 1 := by linarith) 1 (by simp)
  rw [gronwallBound_ε0] at h
  simp only [ofReal_one, one_mul, sub_zero, mul_one] at h
  exact h.trans (by linarith [Real.exp_one_lt_d9])

/-- **The expansion of a function from its logarithmic derivative.** -/
theorem expansion_of_logDeriv {F D : ℂ → ℂ} {D₁ : ℂ} {ρ Λ : ℝ} (hρ : 0 < ρ) (hF0 : F 0 = 1) (hF : ∀ z, ‖z‖ ≤ ρ → HasDerivAt F (F z * D z) z)
    (hD : HasDerivAt D D₁ 0) (hΛ : ∀ z, ‖z‖ ≤ ρ → ‖D z‖ ≤ Λ) (hρΛ : ρ * Λ ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ ρ / 4) :
    ‖F z - poly2 1 (D 0) ((D 0 ^ 2 + D₁) / 2) z‖ ≤ 6 * (‖z‖ / ρ) ^ 3 ∧
      ‖(F z - poly2 1 (D 0) ((D 0 ^ 2 + D₁) / 2) z) - (F ((starRingEnd ℂ) z) - poly2 1 (D 0) ((D 0 ^ 2 + D₁) / 2) ((starRingEnd ℂ) z))‖ ≤
        36 * |z.im| * ‖z‖ ^ 2 / ρ ^ 3 := by
  have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans (hΛ 0 (by simpa using hρ.le))
  have hM : ∀ z, ‖z‖ ≤ ρ → ‖F z‖ ≤ 3 := fun z hz => norm_le_of_logDeriv hF0 hF hΛ0 hΛ hρΛ hz
  have hdiff : DiffContOnCl ℂ F (ball 0 ρ) := by
    refine DifferentiableOn.diffContOnCl fun z hz => ?_
    rw [closure_ball 0 hρ.ne', mem_closedBall_zero_iff] at hz
    exact (hF z hz).differentiableAt.differentiableWithinAt
  have hd1 : deriv F 0 = D 0 := by rw [(hF 0 (by simpa using hρ.le)).deriv, hF0, one_mul]
  have hd2 : deriv (deriv F) 0 = D 0 ^ 2 + D₁ := by
    have he : deriv F =ᶠ[𝓝 0] fun z => F z * D z := by
      filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with z hz
      exact (hF z (by rw [mem_ball_zero_iff] at hz; exact hz.le)).deriv
    rw [he.deriv_eq]
    have h := ((hF 0 (by simpa using hρ.le)).mul hD).deriv
    refine Eq.trans h ?_
    rw [hF0]; ring
  have h := taylor_three hρ hdiff hM hz
  rw [hF0, hd1, hd2] at h
  exact ⟨h.1.trans_eq (by ring), h.2.trans_eq (by ring)⟩

/-! ### `ψ` and `ψ′` -/

/-- **`∑_k 1/|w + k|²`** for a `w` at the distance at least `δ` from the nonpositive integers. -/
theorem sum_inv_norm_sq_le {w : ℂ} {δ : ℝ} (hδ : 0 < δ) (hw : ∀ k : ℕ, δ ≤ ‖w + k‖) :
    Summable (fun k : ℕ => 1 / ‖w + k‖ ^ 2) ∧ ∑' k : ℕ, 1 / ‖w + k‖ ^ 2 ≤ 1 / δ ^ 2 + 16 := by
  -- compared with a function of `k − k₀` on the integers, `k₀` next to `−Re w`
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℤ, k₀ = round (-w.re) := ⟨_, rfl⟩
  have hr : |-w.re - k₀| ≤ 1 / 2 := by rw [hk₀]; exact abs_sub_round _
  set f : ℤ → ℝ := fun j => if j = 0 then 1 / δ ^ 2 else 4 * (1 / (j : ℝ) ^ 2) with hf
  have hbasel := hasSum_zeta_two
  have hpos : HasSum (fun n : ℕ => f ((n : ℤ) + 1)) (4 * (Real.pi ^ 2 / 6)) := by
    have h := ((hasSum_nat_add_iff' 1).mpr hbasel).mul_left 4
    simp only [sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, sub_zero] at h
    refine h.congr_fun fun n => ?_
    have : ((n : ℤ) + 1) ≠ 0 := by omega
    simp only [hf, this, ↓reduceIte]; push_cast; rfl
  have hneg : HasSum (fun n : ℕ => f (-((n : ℤ) + 1))) (4 * (Real.pi ^ 2 / 6)) := by
    refine hpos.congr_fun fun n => ?_
    have h1 : ((n : ℤ) + 1) ≠ 0 := by omega
    have h2 : -((n : ℤ) + 1) ≠ 0 := by omega
    simp only [hf, h1, h2, ↓reduceIte]; push_cast; rw [neg_sq]
  have hn0 : HasSum (fun n : ℕ => f n) (f 0 + 4 * (Real.pi ^ 2 / 6)) := by
    have h := (hasSum_nat_add_iff (f := fun n : ℕ => f n) 1).mp (by simpa only [Nat.cast_add, Nat.cast_one] using hpos)
    simpa only [sum_range_one, Nat.cast_zero, add_comm] using h
  have hall := HasSum.of_nat_of_neg_add_one hn0 hneg
  have hf0 : ∀ j, 0 ≤ f j := fun j => by simp only [hf]; split_ifs <;> positivity
  have hle (k : ℕ) : 1 / ‖w + k‖ ^ 2 ≤ f ((k : ℤ) - k₀) := by
    have hwk := hw k
    by_cases h0 : (k : ℤ) - k₀ = 0
    · simp only [hf, h0, ↓reduceIte]
      exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    · simp only [hf, h0, ↓reduceIte]
      have h1 : (1 : ℝ) ≤ |(((k : ℤ) - k₀ : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      have h2 : |(((k : ℤ) - k₀ : ℤ) : ℝ)| / 2 ≤ ‖w + k‖ := by
        have h3 : |w.re + k| ≤ ‖w + k‖ := by simpa using Complex.abs_re_le_norm (w + k)
        have h4 : |(((k : ℤ) - k₀ : ℤ) : ℝ)| ≤ |w.re + k| + 1 / 2 := by
          have e : (((k : ℤ) - k₀ : ℤ) : ℝ) = (w.re + k) + (-w.re - k₀) := by push_cast; ring
          rw [e]; exact (abs_add_le _ _).trans (by linarith)
        linarith
      have h5 : (((k : ℤ) - k₀ : ℤ) : ℝ) ^ 2 / 4 ≤ ‖w + k‖ ^ 2 := by
        rw [← sq_abs]; calc _ = (|(((k : ℤ) - k₀ : ℤ) : ℝ)| / 2) ^ 2 := by ring
          _ ≤ _ := by gcongr
      have h6 : 0 < (((k : ℤ) - k₀ : ℤ) : ℝ) ^ 2 := by rw [← sq_abs]; positivity
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by have := hδ.trans_le hwk; positivity) h6]
      linarith
  have hinj : Function.Injective fun k : ℕ => (k : ℤ) - k₀ := fun a b h => by simpa using h
  have hs1 : Summable fun k : ℕ => f ((k : ℤ) - k₀) := hall.summable.comp_injective hinj
  have hs2 : Summable fun k : ℕ => 1 / ‖w + k‖ ^ 2 := Summable.of_nonneg_of_le (fun k => by positivity) hle hs1
  refine ⟨hs2, (hs2.tsum_le_tsum hle hs1).trans ((hs1.tsum_le_tsum_of_inj _ hinj (fun c _ => hf0 c) (fun _ => le_rfl) hall.summable).trans ?_)⟩
  rw [hall.tsum_eq]
  have : f 0 = 1 / δ ^ 2 := by simp [hf]
  rw [this]
  nlinarith [Real.pi_lt_d2, Real.pi_pos]

theorem not_pole_of_dist {c : ℂ} {δ : ℝ} (hδ : 0 < δ) (hc : ∀ k : ℕ, δ ≤ ‖c + k‖) : c ∉ DLMF.gammaPoles := by
  rw [DLMF.not_mem_gammaPoles]
  intro m h
  have := hc m
  rw [h, neg_add_cancel, norm_zero] at this; linarith

/-- **`ψ` is Lipschitz** away from the poles. -/
theorem digamma_lip {c z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hc : ∀ k : ℕ, δ ≤ ‖c + k‖) (hz : ‖z‖ ≤ δ / 2) :
    ‖Complex.digamma (c + z) - Complex.digamma c‖ ≤ ‖z‖ * (5 / (2 * δ ^ 2) + 16) := by
  have hc' : ∀ k : ℕ, δ / 2 ≤ ‖c + z + k‖ := fun k => by
    have h := norm_sub_norm_le (c + k) (-z)
    rw [norm_neg, sub_neg_eq_add, show c + k + z = c + z + k by ring] at h
    linarith [hc k]
  obtain ⟨s1, b1⟩ := sum_inv_norm_sq_le hδ hc
  obtain ⟨s2, b2⟩ := sum_inv_norm_sq_le (half_pos hδ) hc'
  have h1 := (DLMF.dlmf_5_7_6 (not_pole_of_dist (half_pos hδ) hc')).sub (DLMF.dlmf_5_7_6 (not_pole_of_dist hδ hc))
  rw [show Complex.digamma (c + z) + Real.eulerMascheroniConstant - (Complex.digamma c + Real.eulerMascheroniConstant) =
    Complex.digamma (c + z) - Complex.digamma c by ring] at h1
  have hb : HasSum (fun k : ℕ => ‖z‖ * ((1 / ‖c + k‖ ^ 2 + 1 / ‖c + z + k‖ ^ 2) / 2)) (‖z‖ * ((∑' k : ℕ, 1 / ‖c + k‖ ^ 2 + ∑' k : ℕ, 1 / ‖c + z + k‖ ^ 2) / 2)) :=
    ((s1.hasSum.add s2.hasSum).div_const 2).mul_left _
  have h := h1.norm_le_of_bounded hb fun k => by
    have n1 : (0 : ℝ) < ‖c + k‖ := hδ.trans_le (hc k)
    have n2 : (0 : ℝ) < ‖c + z + k‖ := (half_pos hδ).trans_le (hc' k)
    have e1 : (k : ℂ) + c ≠ 0 := by rw [add_comm]; exact norm_pos_iff.1 n1
    have e2 : (k : ℂ) + (c + z) ≠ 0 := by rw [add_comm]; exact norm_pos_iff.1 n2
    have e : 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + (c + z)) - (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + c)) = z / ((c + k) * (c + z + k)) := by
      rw [show c + (k : ℂ) = k + c by ring, show c + z + (k : ℂ) = k + (c + z) by ring]
      rw [sub_sub_sub_cancel_left, div_sub_div _ _ e1 e2]; congr 1; ring
    rw [e, norm_div, norm_mul, div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
    have h3 := sq_nonneg (1 / ‖c + k‖ - 1 / ‖c + z + k‖)
    have h4 : 1 / (‖c + k‖ * ‖c + z + k‖) = 1 / ‖c + k‖ * (1 / ‖c + z + k‖) := by field_simp
    have h5 : 1 / ‖c + k‖ ^ 2 = (1 / ‖c + k‖) ^ 2 := by rw [div_pow, one_pow]
    have h6 : 1 / ‖c + z + k‖ ^ 2 = (1 / ‖c + z + k‖) ^ 2 := by rw [div_pow, one_pow]
    rw [h4, h5, h6]; nlinarith
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg z))
  have e3 : 1 / (δ / 2) ^ 2 = 4 * (1 / δ ^ 2) := by field_simp; norm_num
  have e4 : 5 / (2 * δ ^ 2) = 5 / 2 * (1 / δ ^ 2) := by field_simp
  rw [e3] at b2; rw [e4]; linarith

theorem one_add_dist {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) (k : ℕ) : 7 / 8 ≤ ‖1 + z + k‖ := by
  have h1 := Complex.abs_re_le_norm (1 + z + k)
  have h2 := abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
  have h3 : (0 : ℝ) ≤ k := k.cast_nonneg
  have e : (1 + z + k).re = 1 + z.re + k := by simp
  rw [e] at h1
  exact le_trans (by linarith [h2.1]) ((le_abs_self _).trans h1)

theorem one_dist (k : ℕ) : (1 : ℝ) ≤ ‖(1 : ℂ) + k‖ := by
  have h3 : (0 : ℝ) ≤ k := k.cast_nonneg
  have : ‖(1 : ℂ) + k‖ = 1 + k := by rw [show (1 : ℂ) + k = ((1 + k : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [this]; linarith

theorem hasDerivAt_Gamma_shift {c z : ℂ} (h : c + z ∉ DLMF.gammaPoles) :
    HasDerivAt (fun z => Gamma (c + z)) (Gamma (c + z) * Complex.digamma (c + z)) z := by
  have h1 := (Complex.differentiableAt_Gamma (c + z) (DLMF.not_mem_gammaPoles.mp h)).hasDerivAt
  rw [DLMF.deriv_Gamma_eq_mul_digamma h] at h1
  have h2 := h1.comp z ((hasDerivAt_id z).const_add c)
  exact h2.congr_deriv (mul_one _)

theorem hasDerivAt_digamma_shift {c : ℂ} (h : c ∉ DLMF.gammaPoles) :
    HasDerivAt (fun z => Complex.digamma (c + z)) (DLMF.polygamma 1 c) 0 := by
  have h1 := DLMF.hasDerivAt_digamma h
  rw [← DLMF.polygamma_one_eq_deriv] at h1
  have h2 : HasDerivAt (fun z : ℂ => c + z) 1 0 := (hasDerivAt_id (0 : ℂ)).const_add c
  have h3 := HasDerivAt.comp (0 : ℂ) (h₂ := Complex.digamma) (by rw [add_zero]; exact h1) h2
  exact h3.congr_deriv (mul_one _)

theorem digamma_one : Complex.digamma 1 = -(Real.eulerMascheroniConstant : ℂ) := Complex.digamma_one

/-- **`Γ(1 + z)Γ(c)/Γ(c + z)` to the second order.** -/
theorem quot_expansion {c : ℂ} {δ ρ : ℝ} (hδ : 0 < δ) (hc : ∀ k : ℕ, δ ≤ ‖c + k‖) (hρ : 0 < ρ) (hρδ : ρ ≤ δ / 2) (hρ8 : ρ ≤ 1 / 8)
    (hΛ : ρ * (‖Complex.digamma 1 - Complex.digamma c‖ + 2 / δ + 9) ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ ρ / 4) :
    ‖Gamma (1 + z) * Gamma c / Gamma (c + z) -
        poly2 1 (Complex.digamma 1 - Complex.digamma c) (((Complex.digamma 1 - Complex.digamma c) ^ 2 + (DLMF.polygamma 1 1 - DLMF.polygamma 1 c)) / 2) z‖ ≤
        6 * (‖z‖ / ρ) ^ 3 ∧
      ‖(Gamma (1 + z) * Gamma c / Gamma (c + z) -
          poly2 1 (Complex.digamma 1 - Complex.digamma c) (((Complex.digamma 1 - Complex.digamma c) ^ 2 + (DLMF.polygamma 1 1 - DLMF.polygamma 1 c)) / 2) z) -
        (Gamma (1 + (starRingEnd ℂ) z) * Gamma c / Gamma (c + (starRingEnd ℂ) z) -
          poly2 1 (Complex.digamma 1 - Complex.digamma c) (((Complex.digamma 1 - Complex.digamma c) ^ 2 + (DLMF.polygamma 1 1 - DLMF.polygamma 1 c)) / 2)
            ((starRingEnd ℂ) z))‖ ≤ 36 * |z.im| * ‖z‖ ^ 2 / ρ ^ 3 := by
  have hcp := not_pole_of_dist hδ hc
  have hGc : Gamma c ≠ 0 := Complex.Gamma_ne_zero (DLMF.not_mem_gammaPoles.mp hcp)
  have hp1 {z : ℂ} (hz : ‖z‖ ≤ ρ) : 1 + z ∉ DLMF.gammaPoles := not_pole_of_dist (by norm_num : (0 : ℝ) < 7 / 8) (one_add_dist (hz.trans hρ8))
  have hpc {z : ℂ} (hz : ‖z‖ ≤ ρ) : c + z ∉ DLMF.gammaPoles := not_pole_of_dist (half_pos hδ) fun k => by
    have h := norm_sub_norm_le (c + k) (-z)
    rw [norm_neg, sub_neg_eq_add, show c + k + z = c + z + k by ring] at h
    linarith [hc k]
  have h := expansion_of_logDeriv (F := fun z => Gamma (1 + z) * Gamma c / Gamma (c + z)) (D := fun z => Complex.digamma (1 + z) - Complex.digamma (c + z))
    (D₁ := DLMF.polygamma 1 1 - DLMF.polygamma 1 c) (Λ := ‖Complex.digamma 1 - Complex.digamma c‖ + 2 / δ + 9) hρ (by simp [hGc]) (fun z hz => ?_)
    ((hasDerivAt_digamma_shift (not_pole_of_dist one_pos one_dist)).sub (hasDerivAt_digamma_shift hcp)) (fun z hz => ?_) hΛ hz
  · simpa only [add_zero] using h
  · have g1 := (hasDerivAt_Gamma_shift (hp1 hz)).mul_const (Gamma c)
    have g2 := hasDerivAt_Gamma_shift (hpc hz)
    have hne : Gamma (c + z) ≠ 0 := Complex.Gamma_ne_zero (DLMF.not_mem_gammaPoles.mp (hpc hz))
    refine (g1.div g2 hne).congr_deriv ?_
    field_simp
  · have l1 := digamma_lip (c := 1) (z := z) one_pos one_dist (by linarith)
    have l2 := digamma_lip (c := c) (z := z) hδ hc (by linarith)
    have hzn := norm_nonneg z
    have m1 : ‖z‖ * (5 / (2 * 1 ^ 2) + 16) ≤ 3 := by nlinarith
    have m2 : ‖z‖ * (5 / (2 * δ ^ 2) + 16) ≤ 2 / δ + 2 := by
      have : ‖z‖ * (5 / (2 * δ ^ 2)) ≤ 5 / (4 * δ) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hδ hδ]
      have h2 : 5 / (4 * δ) ≤ 2 / δ := by rw [div_le_div_iff₀ (by positivity) hδ]; linarith
      nlinarith
    have e : Complex.digamma (1 + z) - Complex.digamma (c + z) = (Complex.digamma 1 - Complex.digamma c) + (Complex.digamma (1 + z) - Complex.digamma 1) -
      (Complex.digamma (c + z) - Complex.digamma c) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    linarith

/-! ### The specializations -/

theorem polygamma_one_one : DLMF.polygamma 1 1 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
  have h := DLMF.hasSum_polygamma le_rfl (not_pole_of_dist one_pos one_dist)
  have hb := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp only [sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, sub_zero] at hb
  refine h.unique ((Complex.hasSum_ofReal.mpr hb).congr_fun fun k => ?_)
  push_cast; simp

theorem norm_polygamma_one_le {c : ℂ} {δ : ℝ} (hδ : 0 < δ) (hc : ∀ k : ℕ, δ ≤ ‖c + k‖) : ‖DLMF.polygamma 1 c‖ ≤ 1 / δ ^ 2 + 16 := by
  obtain ⟨s, b⟩ := sum_inv_norm_sq_le hδ hc
  refine ((DLMF.hasSum_polygamma le_rfl (not_pole_of_dist hδ hc)).norm_le_of_bounded s.hasSum fun k => ?_).trans b
  rw [norm_div, norm_pow, add_comm (k : ℂ) c]; simp

/-- The coefficients of `Γ(1 + z)` (`recip = false`) and `1/Γ(1 + z)`. -/
noncomputable def gTay1 (recip : Bool) : ℝ := if recip then Real.eulerMascheroniConstant else -Real.eulerMascheroniConstant
/-- The second coefficient. -/
noncomputable def gTay2 (recip : Bool) : ℝ :=
  (Real.eulerMascheroniConstant ^ 2 + if recip then -(Real.pi ^ 2 / 6) else Real.pi ^ 2 / 6) / 2

/-- `Γ(1 + z)` or its reciprocal. -/
noncomputable def gTayF (recip : Bool) (z : ℂ) : ℂ := if recip then (Gamma (1 + z))⁻¹ else Gamma (1 + z)

theorem gTayF_conj (recip : Bool) (z : ℂ) : gTayF recip ((starRingEnd ℂ) z) = (starRingEnd ℂ) (gTayF recip z) := by
  have e : (1 : ℂ) + (starRingEnd ℂ) z = (starRingEnd ℂ) (1 + z) := by simp
  unfold gTayF
  cases recip <;> simp only [Bool.false_eq_true, ↓reduceIte, e, Complex.Gamma_conj, map_inv₀]

theorem poly2_conj (a b : ℝ) (z : ℂ) : poly2 1 a b ((starRingEnd ℂ) z) = (starRingEnd ℂ) (poly2 1 a b z) := by
  unfold poly2; simp

/-- The imaginary part of a remainder that is real on the real line. -/
theorem abs_im_le_of_conj {R R' : ℂ} {B : ℝ} (h : R' = (starRingEnd ℂ) R) (hb : ‖R - R'‖ ≤ B) : |R.im| ≤ B / 2 := by
  rw [h, Complex.sub_conj] at hb
  have : ‖((2 * R.im : ℝ) : ℂ) * I‖ = 2 * |R.im| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
  rw [this] at hb; linarith

/-- **`Γ(1 + z)` and `1/Γ(1 + z)` to the second order**, `|z| ≤ 1/32`. -/
theorem gamma_expansion (recip : Bool) {z : ℂ} (hz : ‖z‖ ≤ 1 / 32) :
    ‖gTayF recip z - poly2 1 (gTay1 recip) (gTay2 recip) z‖ ≤ 3072 * ‖z‖ ^ 3 ∧
      |(gTayF recip z - poly2 1 (gTay1 recip) (gTay2 recip) z).im| ≤ 9216 * |z.im| * ‖z‖ ^ 2 := by
  have hp {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) : 1 + z ∉ DLMF.gammaPoles := not_pole_of_dist (by norm_num : (0 : ℝ) < 7 / 8) (one_add_dist hz)
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  have hγ0 := Real.one_half_lt_eulerMascheroniConstant
  have hL {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) : ‖Complex.digamma (1 + z)‖ ≤ 4 := by
    have l := digamma_lip (c := 1) (z := z) one_pos one_dist (by linarith)
    have e : Complex.digamma (1 + z) = (Complex.digamma (1 + z) - Complex.digamma 1) + Complex.digamma 1 := by ring
    have h1 : ‖Complex.digamma 1‖ ≤ 1 := by
      rw [digamma_one, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    rw [e]; refine (norm_add_le _ _).trans ?_
    have := norm_nonneg z
    nlinarith
  have key : ‖gTayF recip z - poly2 1 (gTay1 recip) (gTay2 recip) z‖ ≤ 6 * (‖z‖ / (1 / 8)) ^ 3 ∧
      ‖(gTayF recip z - poly2 1 (gTay1 recip) (gTay2 recip) z) -
        (gTayF recip ((starRingEnd ℂ) z) - poly2 1 (gTay1 recip) (gTay2 recip) ((starRingEnd ℂ) z))‖ ≤ 36 * |z.im| * ‖z‖ ^ 2 / (1 / 8) ^ 3 := by
    have hD1 := hasDerivAt_digamma_shift (not_pole_of_dist one_pos one_dist)
    rw [polygamma_one_one] at hD1
    cases recip with
    | false =>
      have h := expansion_of_logDeriv (F := gTayF false) (D := fun z => Complex.digamma (1 + z)) (Λ := 4) (by norm_num : (0 : ℝ) < 1 / 8)
        (by simp [gTayF]) (fun z hz => hasDerivAt_Gamma_shift (hp hz)) hD1 (fun z hz => hL hz)
        (by norm_num) (z := z) (by linarith)
      have e1 : Complex.digamma (1 + 0) = ((gTay1 false : ℝ) : ℂ) := by rw [add_zero, digamma_one]; simp [gTay1]
      have e2 : ((((gTay1 false : ℝ) : ℂ)) ^ 2 + ((Real.pi ^ 2 / 6 : ℝ) : ℂ)) / 2 = ((gTay2 false : ℝ) : ℂ) := by simp [gTay1, gTay2]
      rwa [e1, e2] at h
    | true =>
      have h := expansion_of_logDeriv (F := gTayF true) (D := fun z => -Complex.digamma (1 + z)) (Λ := 4) (by norm_num : (0 : ℝ) < 1 / 8)
        (by simp [gTayF]) (fun z hz => ?_) hD1.neg (fun z hz => by rw [norm_neg]; exact hL hz) (by norm_num) (z := z) (by linarith)
      · have e1 : -Complex.digamma (1 + 0) = ((gTay1 true : ℝ) : ℂ) := by rw [add_zero, digamma_one]; simp [gTay1]
        have e2 : ((((gTay1 true : ℝ) : ℂ)) ^ 2 + -((Real.pi ^ 2 / 6 : ℝ) : ℂ)) / 2 = ((gTay2 true : ℝ) : ℂ) := by simp [gTay1, gTay2]
        rwa [e1, e2] at h
      · have hne : Gamma (1 + z) ≠ 0 := Complex.Gamma_ne_zero (DLMF.not_mem_gammaPoles.mp (hp hz))
        have h1 := (hasDerivAt_Gamma_shift (hp hz)).inv hne
        simp only [gTayF, ↓reduceIte]
        refine h1.congr_deriv ?_
        field_simp
  refine ⟨key.1.trans_eq (by ring), ?_⟩
  have h := abs_im_le_of_conj (by rw [gTayF_conj, poly2_conj, map_sub]) key.2
  exact h.trans_eq (by ring)

/-- The hypotheses on the radius in `quot_expansion`. -/
def QuotRadius (c : ℂ) (δ ρ : ℝ) : Prop :=
  0 < δ ∧ (∀ k : ℕ, δ ≤ ‖c + k‖) ∧ 0 < ρ ∧ ρ ≤ δ / 2 ∧ ρ ≤ 1 / 8 ∧ ρ * (‖Complex.digamma 1 - Complex.digamma c‖ + 2 / δ + 9) ≤ 1

/-- **`Γ(1 + z)Γ(c)/Γ(c + z)` to the first order**: `1 + (ψ(1) − ψ(c))z` up to `3(|z|/ρ)²`. -/
theorem quot_expansion_one {c : ℂ} {δ ρ : ℝ} (h : QuotRadius c δ ρ) {z : ℂ} (hz : ‖z‖ ≤ ρ / 4) :
    ‖Gamma (1 + z) * Gamma c / Gamma (c + z) - (1 + (Complex.digamma 1 - Complex.digamma c) * z)‖ ≤ 3 * (‖z‖ / ρ) ^ 2 := by
  obtain ⟨hδ, hc, hρ, h1, h2, h3⟩ := h
  have hE := (quot_expansion hδ hc hρ h1 h2 h3 hz).1
  have p1 := norm_polygamma_one_le one_pos one_dist
  have p2 := norm_polygamma_one_le hδ hc
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = Complex.digamma 1 - Complex.digamma c := ⟨_, rfl⟩
  rw [← hΔ] at hE h3 ⊢
  have hδ2 : 0 < 2 / δ := by positivity
  have hΔρ : ρ * ‖Δ‖ ≤ 1 := by nlinarith
  obtain ⟨q, hq⟩ : ∃ q, q = ‖z‖ / ρ := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hq4 : q ≤ 1 / 4 := by rw [hq, div_le_iff₀ hρ]; linarith
  have hqz : ‖z‖ = q * ρ := by rw [hq]; field_simp
  rw [← hq] at hE ⊢
  have hg2 : ‖(Δ ^ 2 + (DLMF.polygamma 1 1 - DLMF.polygamma 1 c)) / 2 * z ^ 2‖ ≤ q ^ 2 := by
    rw [norm_mul, norm_div, norm_pow, hqz]
    have n1 : ‖Δ ^ 2 + (DLMF.polygamma 1 1 - DLMF.polygamma 1 c)‖ ≤ ‖Δ‖ ^ 2 + (1 / 1 ^ 2 + 16 + (1 / δ ^ 2 + 16)) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_pow]
      exact add_le_add_right ((norm_sub_le _ _).trans (add_le_add p1 p2)) _
    have n2 : ρ ^ 2 * (‖Δ‖ ^ 2 + (1 / 1 ^ 2 + 16 + (1 / δ ^ 2 + 16))) ≤ 2 := by
      have a1 : ρ ^ 2 * ‖Δ‖ ^ 2 ≤ 1 := by rw [← mul_pow]; exact pow_le_one₀ (by positivity) hΔρ
      have a2 : ρ ^ 2 * (1 / δ ^ 2) ≤ 1 / 4 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have a3 : ρ ^ 2 ≤ 1 / 64 := by nlinarith
      nlinarith
    have h22 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h22]
    calc _ ≤ (‖Δ‖ ^ 2 + (1 / 1 ^ 2 + 16 + (1 / δ ^ 2 + 16))) / 2 * (q * ρ) ^ 2 := by gcongr
      _ = q ^ 2 / 2 * (ρ ^ 2 * (‖Δ‖ ^ 2 + (1 / 1 ^ 2 + 16 + (1 / δ ^ 2 + 16)))) := by ring
      _ ≤ q ^ 2 / 2 * 2 := by gcongr
      _ = _ := by ring
  have e : Gamma (1 + z) * Gamma c / Gamma (c + z) - (1 + Δ * z) = (Gamma (1 + z) * Gamma c / Gamma (c + z) -
      poly2 1 Δ ((Δ ^ 2 + (DLMF.polygamma 1 1 - DLMF.polygamma 1 c)) / 2) z) + (Δ ^ 2 + (DLMF.polygamma 1 1 - DLMF.polygamma 1 c)) / 2 * z ^ 2 := by
    unfold poly2; ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add hE hg2).trans ?_)
  nlinarith [sq_nonneg q]

/-- **The same for a real `c`, to the second order**, with the bound for the imaginary part. -/
theorem quot_expansion_real {c δ ρ : ℝ} (h : QuotRadius (c : ℂ) δ ρ) {z : ℂ} (hz : ‖z‖ ≤ ρ / 4) :
    ‖Gamma (1 + z) * Gamma c / Gamma (c + z) - poly2 1 ((-Real.eulerMascheroniConstant - DLMF.psiR c : ℝ) : ℂ)
        ((((-Real.eulerMascheroniConstant - DLMF.psiR c) ^ 2 + (Real.pi ^ 2 / 6 - polygammaR 1 c)) / 2 : ℝ) : ℂ) z‖ ≤ 6 * (‖z‖ / ρ) ^ 3 ∧
      |(Gamma (1 + z) * Gamma c / Gamma (c + z) - poly2 1 ((-Real.eulerMascheroniConstant - DLMF.psiR c : ℝ) : ℂ)
        ((((-Real.eulerMascheroniConstant - DLMF.psiR c) ^ 2 + (Real.pi ^ 2 / 6 - polygammaR 1 c)) / 2 : ℝ) : ℂ) z).im| ≤
        18 * |z.im| * ‖z‖ ^ 2 / ρ ^ 3 := by
  obtain ⟨hδ, hc, hρ, h1, h2, h3⟩ := h
  have hcp := not_pole_of_dist hδ hc
  have hE := quot_expansion hδ hc hρ h1 h2 h3 hz
  have hψ : Complex.digamma (c : ℂ) = ((DLMF.psiR c : ℝ) : ℂ) := DLMF.digamma_ofReal c
  have hψ' : DLMF.polygamma 1 (c : ℂ) = ((polygammaR 1 c : ℝ) : ℂ) := (polygamma_ofReal le_rfl fun m hm => DLMF.not_mem_gammaPoles.mp hcp m (by rw [hm]; push_cast; rfl))
  have e1 : Complex.digamma 1 - Complex.digamma (c : ℂ) = ((-Real.eulerMascheroniConstant - DLMF.psiR c : ℝ) : ℂ) := by
    rw [digamma_one, hψ]; push_cast; ring
  have e2 : (((-Real.eulerMascheroniConstant - DLMF.psiR c : ℝ) : ℂ) ^ 2 + (DLMF.polygamma 1 1 - DLMF.polygamma 1 (c : ℂ))) / 2 =
      ((((-Real.eulerMascheroniConstant - DLMF.psiR c) ^ 2 + (Real.pi ^ 2 / 6 - polygammaR 1 c)) / 2 : ℝ) : ℂ) := by
    rw [polygamma_one_one, hψ']; push_cast; ring
  rw [e1, e2] at hE
  refine ⟨hE.1, (abs_im_le_of_conj ?_ hE.2).trans_eq (by ring)⟩
  have f1 : (1 : ℂ) + (starRingEnd ℂ) z = (starRingEnd ℂ) (1 + z) := by simp
  have f2 : (c : ℂ) + (starRingEnd ℂ) z = (starRingEnd ℂ) (c + z) := by simp
  have f3 : Gamma (c : ℂ) = (starRingEnd ℂ) (Gamma c) := by rw [← Complex.Gamma_conj, Complex.conj_ofReal]
  rw [poly2_conj, map_sub, map_div₀, map_mul, f1, f2, Complex.Gamma_conj, Complex.Gamma_conj, ← f3]

/-- `ζ(3) = ∑ 1/(k + 1)³`, as `−ψ″(1)/2`. -/
noncomputable def zeta3C : ℝ := -(polygammaR 2 1) / 2

theorem hasSum_zeta3C : HasSum (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ 3) zeta3C := by
  have h := (hasSum_polygammaR (n := 2) (by norm_num) (x := 1) (fun m hm => by
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith)).mul_left (-1 / 2)
  rw [show -1 / 2 * polygammaR 2 1 = zeta3C by unfold zeta3C; ring] at h
  refine h.congr_fun fun k => ?_
  have h2 : ((2 ! : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [h2]; push_cast; ring

/-- **`Γ(1 + x)Γ(1 + y)/Γ(1 + x + y) = 1 − (π²/6)xy + ζ(3)xy(x + y) + …`**, for small `x`, `y`. -/
theorem triple_expansion {x y : ℂ} (hx : ‖x‖ ≤ 1 / 32) (hy : ‖y‖ ≤ 1 / 32) :
    ‖Gamma (1 + x) * Gamma (1 + y) / Gamma (1 + x + y) -
        (1 - ((Real.pi ^ 2 / 6 : ℝ) : ℂ) * (x * y) + (zeta3C : ℂ) * (x * y * (x + y)))‖ ≤ 310 * (‖x‖ * ‖y‖) * (‖x‖ + ‖y‖) ^ 2 := by
  have hxn := norm_nonneg x
  have hyn := norm_nonneg y
  have hp {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) : 1 + z ∉ DLMF.gammaPoles := not_pole_of_dist (by norm_num : (0 : ℝ) < 7 / 8) (one_add_dist hz)
  have hG0 {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) : Gamma (1 + z) ≠ 0 := Complex.Gamma_ne_zero (DLMF.not_mem_gammaPoles.mp (hp hz))
  have hxy {w : ℂ} (hw : ‖w‖ ≤ 1 / 32) : ‖x + w‖ ≤ 1 / 8 := (norm_add_le _ _).trans (by linarith)
  set F : ℂ → ℂ := fun w => Gamma (1 + x) * Gamma (1 + w) / Gamma (1 + x + w) with hF
  set D : ℂ → ℂ := fun w => Complex.digamma (1 + w) - Complex.digamma (1 + x + w) with hD
  have hF0 : F 0 = 1 := by simp [hF, hG0 (show ‖x‖ ≤ 1 / 8 by linarith)]
  have hFd : ∀ w, ‖w‖ ≤ 1 / 32 → HasDerivAt F (F w * D w) w := fun w hw => by
    have g1 := (hasDerivAt_Gamma_shift (c := 1) (hp (show ‖w‖ ≤ 1 / 8 by linarith))).const_mul (Gamma (1 + x))
    have g2 := hasDerivAt_Gamma_shift (c := 1 + x) (z := w) (by rw [add_assoc]; exact hp (hxy hw))
    have hne : Gamma (1 + x + w) ≠ 0 := by rw [add_assoc]; exact hG0 (hxy hw)
    refine (g1.div g2 hne).congr_deriv ?_
    simp only [hF, hD]; field_simp
  have hDb : ∀ w, ‖w‖ ≤ 1 / 32 → ‖D w‖ ≤ 20 * ‖x‖ := fun w hw => by
    have l := digamma_lip (c := 1 + w) (z := x) (by norm_num : (0 : ℝ) < 7 / 8) (one_add_dist (by linarith)) (by linarith)
    simp only [hD]
    rw [← norm_neg, neg_sub, show 1 + x + w = 1 + w + x by ring]
    refine l.trans ?_
    norm_num; nlinarith
  have hM : ∀ w, ‖w‖ ≤ 1 / 32 → ‖F w‖ ≤ 3 := fun w hw =>
    norm_le_of_logDeriv hF0 hFd (by positivity) hDb (by nlinarith) hw
  -- the mean value inequality on the ball of radius `‖y‖`
  have mv {H H' : ℂ → ℂ} {B : ℝ} (hH : ∀ w, ‖w‖ ≤ ‖y‖ → HasDerivAt H (H' w) w) (hB : ∀ w, ‖w‖ ≤ ‖y‖ → ‖H' w‖ ≤ B) {w : ℂ} (hw : ‖w‖ ≤ ‖y‖) :
      ‖H w - H 0‖ ≤ B * ‖w‖ := by
    have h := (convex_closedBall (0 : ℂ) ‖y‖).norm_image_sub_le_of_norm_hasDerivWithin_le (f := H) (f' := H') (C := B)
      (fun w hw => (hH w (mem_closedBall_zero_iff.1 hw)).hasDerivWithinAt) (fun w hw => hB w (mem_closedBall_zero_iff.1 hw))
      (mem_closedBall_self (norm_nonneg y)) (mem_closedBall_zero_iff.2 hw)
    simpa using h
  have hF1 : ∀ w, ‖w‖ ≤ ‖y‖ → ‖F w - 1‖ ≤ 60 * ‖x‖ * ‖w‖ := fun w hw => by
    have h := mv (fun w hw => hFd w (hw.trans hy)) (B := 60 * ‖x‖) (fun w hw => by
      rw [norm_mul]
      calc ‖F w‖ * ‖D w‖ ≤ 3 * (20 * ‖x‖) := mul_le_mul (hM w (hw.trans hy)) (hDb w (hw.trans hy)) (norm_nonneg _) (by norm_num)
        _ = _ := by ring) hw
    rwa [hF0] at h
  obtain ⟨s, hs⟩ : ∃ s, s = ‖x‖ + ‖y‖ := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hs16 : s ≤ 1 / 16 := by rw [hs]; linarith
  -- `D(w) = −(π²/6)x + ζ(3)((x + w)² − w²) + …`
  have hD1 : ∀ w, ‖w‖ ≤ ‖y‖ → ‖D w + ((Real.pi ^ 2 / 6 : ℝ) : ℂ) * x - (zeta3C : ℂ) * (x * (x + 2 * w))‖ ≤ 7 * ‖x‖ * s ^ 2 := fun w hw => by
    have hw32 := hw.trans hy
    have s1 := DLMF.dlmf_5_7_6 (hp (show ‖w‖ ≤ 1 / 8 by linarith))
    have s2 := DLMF.dlmf_5_7_6 (show 1 + x + w ∉ DLMF.gammaPoles by rw [add_assoc]; exact hp (hxy hw32))
    have hb := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simp only [sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, sub_zero] at hb
    have s3 := (Complex.hasSum_ofReal.mpr hb).mul_right x
    have s4 := (Complex.hasSum_ofReal.mpr hasSum_zeta3C).mul_right (x * (x + 2 * w))
    have hsum := ((s1.sub s2).add s3).sub s4
    have hbd : HasSum (fun k : ℕ => 4 * ‖x‖ * s ^ 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) (4 * ‖x‖ * s ^ 2 * (Real.pi ^ 2 / 6)) := hb.mul_left _
    have h := hsum.norm_le_of_bounded hbd fun k => ?_
    · have e : Complex.digamma (1 + w) + Real.eulerMascheroniConstant - (Complex.digamma (1 + x + w) + Real.eulerMascheroniConstant) +
          ((Real.pi ^ 2 / 6 : ℝ) : ℂ) * x - (zeta3C : ℂ) * (x * (x + 2 * w)) =
          D w + ((Real.pi ^ 2 / 6 : ℝ) : ℂ) * x - (zeta3C : ℂ) * (x * (x + 2 * w)) := by simp only [hD]; ring
      rw [e] at h
      refine h.trans ?_
      have : Real.pi ^ 2 / 6 ≤ 5 / 3 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
      have h0 : 0 ≤ ‖x‖ * s ^ 2 := by positivity
      nlinarith
    · have hk : (0 : ℝ) ≤ k := k.cast_nonneg
      obtain ⟨K, hK⟩ : ∃ K : ℂ, K = (k : ℂ) + 1 := ⟨_, rfl⟩
      have hKn : ‖K‖ = (k : ℝ) + 1 := by rw [hK, show (k : ℂ) + 1 = ((k + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hK1 : (1 : ℝ) ≤ ‖K‖ := by rw [hKn]; linarith
      have lowb {u : ℂ} (hu : ‖u‖ ≤ 1 / 16) : 15 / 16 * ‖K‖ ≤ ‖K + u‖ := by
        have h := norm_sub_norm_le K (-u)
        rw [norm_neg, sub_neg_eq_add] at h; linarith
      obtain ⟨u, hu⟩ : ∃ u, u = x + w := ⟨_, rfl⟩
      have hus : ‖u‖ ≤ s := by rw [hu, hs]; exact (norm_add_le _ _).trans (by linarith)
      have hws : ‖w‖ ≤ s := by rw [hs]; linarith
      have n1 := lowb (hws.trans hs16)
      have n2 := lowb (hus.trans hs16)
      have hK0 : K ≠ 0 := norm_pos_iff.1 (by linarith)
      have h1 : K + w ≠ 0 := norm_pos_iff.1 (by linarith)
      have h2 : K + u ≠ 0 := norm_pos_iff.1 (by linarith)
      have hx' : x = u - w := by rw [hu]; ring
      have e : 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + (1 + w)) - (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + (1 + x + w))) + ((1 / ((k + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * x -
          ((1 / ((k + 1 : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) * (x * (x + 2 * w)) =
          -(x * ((K * (u ^ 2 + u * w + w ^ 2) + u * w * (u + w)) / (K ^ 3 * ((K + w) * (K + u))))) := by
        rw [show (k : ℂ) + (1 + w) = K + w by rw [hK]; ring, show (k : ℂ) + (1 + x + w) = K + u by rw [hK, hu]; ring, ← hK]
        have t2 : ((1 / ((k + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) = 1 / K ^ 2 := by rw [hK]; push_cast; rfl
        have t3 : ((1 / ((k + 1 : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) = 1 / K ^ 3 := by rw [hK]; push_cast; rfl
        rw [t2, t3, hx']; field_simp; ring
      rw [e, norm_neg, norm_mul, norm_div, norm_mul, norm_mul, norm_pow]
      have hu0 := norm_nonneg u
      have hw0 := norm_nonneg w
      have q1 : ‖u‖ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hu0 hus 2
      have q2 : ‖w‖ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hw0 hws 2
      have q3 : ‖u‖ * ‖w‖ ≤ s ^ 2 := by rw [sq]; exact mul_le_mul hus hws hw0 hs0
      have hnum : ‖K * (u ^ 2 + u * w + w ^ 2) + u * w * (u + w)‖ ≤ 25 / 8 * (‖K‖ * s ^ 2) := by
        have a1 : ‖u ^ 2 + u * w + w ^ 2‖ ≤ 3 * s ^ 2 := by
          refine (norm_add₃_le).trans ?_
          rw [norm_pow, norm_mul, norm_pow]; linarith
        have a2 : ‖u + w‖ ≤ 1 / 8 := (norm_add_le _ _).trans (by linarith)
        have a3 : ‖u * w * (u + w)‖ ≤ s ^ 2 * (1 / 8) := by rw [norm_mul, norm_mul]; exact mul_le_mul q3 a2 (norm_nonneg _) (by positivity)
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]
        have a4 := mul_le_mul_of_nonneg_left a1 (norm_nonneg K)
        have a5 : s ^ 2 ≤ ‖K‖ * s ^ 2 := le_mul_of_one_le_left (by positivity) hK1
        linarith
      have hden : 7 / 8 * (‖K‖ ^ 3 * ‖K‖ ^ 2) ≤ ‖K‖ ^ 3 * (‖K + w‖ * ‖K + u‖) := by
        have := mul_le_mul n1 n2 (by positivity) (norm_nonneg _)
        have h3 : 0 ≤ ‖K‖ ^ 3 := by positivity
        have h4 : 7 / 8 * ‖K‖ ^ 2 ≤ ‖K + w‖ * ‖K + u‖ := by nlinarith [sq_nonneg ‖K‖]
        calc _ = ‖K‖ ^ 3 * (7 / 8 * ‖K‖ ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h4 h3
      have hKc : ((k + 1 : ℕ) : ℝ) = ‖K‖ := by rw [hKn]; push_cast; rfl
      have hKp : 0 < ‖K‖ := by linarith
      rw [hKc, show 4 * ‖x‖ * s ^ 2 * (1 / ‖K‖ ^ 2) = ‖x‖ * (4 * s ^ 2 * (1 / ‖K‖ ^ 2)) by ring]
      refine mul_le_mul_of_nonneg_left ?_ hxn
      rw [div_le_iff₀ (by have := norm_pos_iff.2 h1; have := norm_pos_iff.2 h2; positivity)]
      calc _ ≤ 25 / 8 * (‖K‖ * s ^ 2) := hnum
        _ ≤ 7 / 2 * (‖K‖ ^ 3 * s ^ 2) := by
          have : ‖K‖ * s ^ 2 ≤ ‖K‖ ^ 3 * s ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact le_self_pow₀ hK1 (by norm_num)
          have h0 : 0 ≤ ‖K‖ * s ^ 2 := by positivity
          linarith
        _ = 4 * s ^ 2 * (1 / ‖K‖ ^ 2) * (7 / 8 * (‖K‖ ^ 3 * ‖K‖ ^ 2)) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
  have hfin := mv (H := fun w => F w - 1 + ((Real.pi ^ 2 / 6 : ℝ) : ℂ) * (x * w) - (zeta3C : ℂ) * (x * (x * w + w ^ 2)))
    (H' := fun w => F w * D w + ((Real.pi ^ 2 / 6 : ℝ) : ℂ) * x - (zeta3C : ℂ) * (x * (x + 2 * w)))
    (B := 310 * ‖x‖ * s ^ 2) (fun w hw => by
      have h1 := ((hFd w (hw.trans hy)).sub_const 1).add ((((hasDerivAt_id w).const_mul x)).const_mul ((Real.pi ^ 2 / 6 : ℝ) : ℂ))
      have h2 := ((((hasDerivAt_id w).const_mul x).add ((hasDerivAt_id w).pow 2)).const_mul x).const_mul (zeta3C : ℂ)
      exact (h1.sub h2).congr_deriv (by simp)) (fun w hw => by
      have e : F w * D w + ((Real.pi ^ 2 / 6 : ℝ) : ℂ) * x - (zeta3C : ℂ) * (x * (x + 2 * w)) =
          (F w - 1) * D w + (D w + ((Real.pi ^ 2 / 6 : ℝ) : ℂ) * x - (zeta3C : ℂ) * (x * (x + 2 * w))) := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have a1 := mul_le_mul (hF1 w hw) (hDb w (hw.trans hy)) (norm_nonneg _) (by positivity)
      have a2 := hD1 w hw
      have hw0 := norm_nonneg w
      have a4 : ‖x‖ * ‖w‖ ≤ s ^ 2 / 4 := by
        have : ‖x‖ * ‖w‖ ≤ ‖x‖ * ‖y‖ := mul_le_mul_of_nonneg_left hw hxn
        rw [hs]; nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
      have a3 : 60 * ‖x‖ * ‖w‖ * (20 * ‖x‖) ≤ 300 * ‖x‖ * s ^ 2 := by
        have := mul_le_mul_of_nonneg_left a4 hxn
        nlinarith
      have h0 : 0 ≤ ‖x‖ * s ^ 2 := by positivity
      linarith) le_rfl
  simp only [hF0, mul_zero, sub_self, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hfin
  have e : Gamma (1 + x) * Gamma (1 + y) / Gamma (1 + x + y) - (1 - ((Real.pi ^ 2 / 6 : ℝ) : ℂ) * (x * y) + (zeta3C : ℂ) * (x * y * (x + y))) =
      F y - 1 + ((Real.pi ^ 2 / 6 : ℝ) : ℂ) * (x * y) - (zeta3C : ℂ) * (x * (x * y + y ^ 2)) := by
    simp only [hF]; ring
  rw [e, ← hs]; exact hfin.trans_eq (by ring)

/-- **The imaginary part of a function that is real on the real line**, from a bound on the disc of twice the radius: Cauchy's estimate
for the derivative, along the vertical segment to the real line. -/
theorem abs_im_le_of_real {g : ℂ → ℂ} {r M : ℝ} (hr : 0 < r) (hg : DifferentiableOn ℂ g (ball 0 (3 * r))) (hM : ∀ z, ‖z‖ ≤ 2 * r → ‖g z‖ ≤ M)
    (hreal : ∀ t : ℝ, |t| ≤ r → (g t).im = 0) {x : ℂ} (hx : ‖x‖ ≤ r) : |(g x).im| ≤ |x.im| * (M / r) := by
  have hd : ∀ z ∈ closedBall (0 : ℂ) r, ‖deriv g z‖ ≤ M / r := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (DifferentiableOn.diffContOnCl (hg.mono fun w hw => ?_)) fun w hw => hM w ?_
    · have h1 := closure_ball_subset_closedBall hw
      rw [mem_closedBall, dist_eq_norm] at h1
      rw [mem_ball_zero_iff]
      calc ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ < 3 * r := by linarith
    · rw [mem_sphere, dist_eq_norm] at hw
      calc ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ 2 * r := by linarith
  have hre : |x.re| ≤ r := (Complex.abs_re_le_norm x).trans hx
  have h := (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_deriv_le (f := g) (C := M / r) (x := (x.re : ℂ)) (y := x)
    (fun z hz => (hg z (by rw [mem_closedBall_zero_iff] at hz; rw [mem_ball_zero_iff]; linarith)).differentiableAt
      (isOpen_ball.mem_nhds (by rw [mem_closedBall_zero_iff] at hz; rw [mem_ball_zero_iff]; linarith))) hd
    (by rw [mem_closedBall_zero_iff, Complex.norm_real]; exact hre) (by rw [mem_closedBall_zero_iff]; exact hx)
  have e : ‖x - (x.re : ℂ)‖ = |x.im| := by
    rw [show x - (x.re : ℂ) = (x.im : ℂ) * I by apply Complex.ext <;> simp, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [e] at h
  have h2 : (g x).im = (g x - g x.re).im := by rw [Complex.sub_im, hreal _ hre, sub_zero]
  rw [h2, mul_comm]
  exact (Complex.abs_im_le_norm _).trans h

/-- **The imaginary part of the remainder of `triple_expansion`** for a real `y`: proportional to `Im x`. -/
theorem triple_expansion_im {x : ℂ} {y : ℝ} (hx : ‖x‖ ≤ 1 / 128) (hy : |y| ≤ 1 / 128) :
    |(Gamma (1 + x) * Gamma (1 + y) / Gamma (1 + x + y) -
        (1 - ((Real.pi ^ 2 / 6 : ℝ) : ℂ) * (x * y) + (zeta3C : ℂ) * (x * y * (x + y)))).im| ≤ |x.im| * (5580 * |y| * (‖x‖ + |y|) ^ 2) := by
  have hyn : ‖(y : ℂ)‖ = |y| := by rw [Complex.norm_real, Real.norm_eq_abs]
  rcases eq_or_ne y 0 with rfl | hy0
  · have hG : Gamma (1 + x) ≠ 0 := Complex.Gamma_ne_zero (DLMF.not_mem_gammaPoles.mp (not_pole_of_dist (by norm_num : (0 : ℝ) < 7 / 8) (one_add_dist (hx.trans (by norm_num)))))
    simp [hG]
  obtain ⟨s, hs⟩ : ∃ s, s = ‖x‖ + |y| := ⟨_, rfl⟩
  have hypos : 0 < |y| := abs_pos.mpr hy0
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs64 : s ≤ 1 / 64 := by rw [hs]; linarith
  have hp {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) : 1 + z ∉ DLMF.gammaPoles := not_pole_of_dist (by norm_num : (0 : ℝ) < 7 / 8) (one_add_dist hz)
  have hbd {z : ℂ} (hz : ‖z‖ < 3 * s) : ‖z‖ ≤ 1 / 8 ∧ ‖z + y‖ ≤ 1 / 8 := by
    have h1 : ‖z + y‖ ≤ ‖z‖ + |y| := by rw [← hyn]; exact norm_add_le _ _
    constructor <;> linarith
  have h := abs_im_le_of_real (r := s) (M := 310 * (2 * s * |y|) * (3 * s) ^ 2) (x := x)
    (g := fun z => Gamma (1 + z) * Gamma (1 + y) / Gamma (1 + z + y) - (1 - ((Real.pi ^ 2 / 6 : ℝ) : ℂ) * (z * y) + (zeta3C : ℂ) * (z * y * (z + y)))) hs0
    (fun z hz => ?_) (fun z hz => ?_) (fun t _ => ?_) (by rw [hs]; linarith)
  · rw [← hs]
    refine h.trans_eq ?_
    field_simp; ring
  · rw [mem_ball_zero_iff] at hz
    obtain ⟨b1, b2⟩ := hbd hz
    have g1 := (hasDerivAt_Gamma_shift (c := 1) (hp b1)).mul_const (Gamma (1 + y))
    have g2 : HasDerivAt (fun z : ℂ => Gamma (1 + z + y)) (Gamma (1 + y + z) * Complex.digamma (1 + y + z)) z := by
      have h3 := hasDerivAt_Gamma_shift (c := 1 + y) (z := z) (by rw [add_assoc, add_comm (y : ℂ)]; exact hp b2)
      exact h3.congr_of_eventuallyEq (Eventually.of_forall fun w => by show Gamma _ = Gamma _; congr 1; ring)
    have hne : Gamma (1 + z + y) ≠ 0 := by rw [add_assoc]; exact Complex.Gamma_ne_zero (DLMF.not_mem_gammaPoles.mp (hp b2))
    exact ((g1.div g2 hne).differentiableAt.sub (by fun_prop)).differentiableWithinAt
  · have h1 := triple_expansion (x := z) (y := y) (by linarith) (by rw [hyn]; linarith)
    refine h1.trans ?_
    rw [hyn]
    have h2 : ‖z‖ + |y| ≤ 3 * s := by linarith [norm_nonneg x]
    have h3 : ‖z‖ * |y| ≤ 2 * s * |y| := mul_le_mul_of_nonneg_right hz hypos.le
    gcongr
  · have e : Gamma (1 + (t : ℂ)) * Gamma (1 + y) / Gamma (1 + t + y) - (1 - ((Real.pi ^ 2 / 6 : ℝ) : ℂ) * (t * y) + (zeta3C : ℂ) * (t * y * (t + y))) =
        ((Real.Gamma (1 + t) * Real.Gamma (1 + y) / Real.Gamma (1 + t + y) - (1 - Real.pi ^ 2 / 6 * (t * y) + zeta3C * (t * y * (t + y))) : ℝ) : ℂ) := by
      push_cast [← Complex.Gamma_ofReal]; rfl
    show (Gamma (1 + (t : ℂ)) * Gamma (1 + y) / Gamma (1 + t + y) - _).im = 0
    rw [e, Complex.ofReal_im]

/-! ### With the leading factors divided out -/

/-- `(Γ(1 + x)Γ(1 + y)/Γ(1 + x + y) − 1)/(xy) = −π²/6 + ζ(3)(x + y) + …`. -/
theorem triple_div {x y : ℂ} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx : ‖x‖ ≤ 1 / 32) (hy : ‖y‖ ≤ 1 / 32) :
    ‖(Gamma (1 + x) * Gamma (1 + y) / Gamma (1 + x + y) - 1) / (x * y) - (-((Real.pi ^ 2 / 6 : ℝ) : ℂ) + (zeta3C : ℂ) * (x + y))‖ ≤ 310 * (‖x‖ + ‖y‖) ^ 2 := by
  have h := triple_expansion hx hy
  have e : (Gamma (1 + x) * Gamma (1 + y) / Gamma (1 + x + y) - 1) / (x * y) - (-((Real.pi ^ 2 / 6 : ℝ) : ℂ) + (zeta3C : ℂ) * (x + y)) =
      (Gamma (1 + x) * Gamma (1 + y) / Gamma (1 + x + y) - (1 - ((Real.pi ^ 2 / 6 : ℝ) : ℂ) * (x * y) + (zeta3C : ℂ) * (x * y * (x + y)))) / (x * y) := by
    generalize Gamma (1 + x) * Gamma (1 + y) / Gamma (1 + x + y) = G
    field_simp; ring
  have h1 : 0 < ‖x‖ * ‖y‖ := mul_pos (norm_pos_iff.2 hx0) (norm_pos_iff.2 hy0)
  rw [e, norm_div, norm_mul, div_le_iff₀ h1]
  exact h.trans_eq (by ring)

/-- **The imaginary part of `triple_div`** for a real `y`: the error is proportional to `Im x`. -/
theorem triple_div_im {x : ℂ} {y : ℝ} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx : ‖x‖ ≤ 1 / 128) (hy : |y| ≤ 1 / 128) :
    |((Gamma (1 + x) * Gamma (1 + y) / Gamma (1 + x + y) - 1) / (x * y) - (-((Real.pi ^ 2 / 6 : ℝ) : ℂ) + (zeta3C : ℂ) * (x + y))).im| ≤
      |x.im| * (2790 * (‖x‖ + |y|)) := by
  have hyn : ‖(y : ℂ)‖ = |y| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy0
  obtain ⟨s, hs⟩ : ∃ s, s = ‖x‖ + |y| := ⟨_, rfl⟩
  have hypos : 0 < |y| := abs_pos.mpr hy0
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs64 : s ≤ 1 / 64 := by rw [hs]; linarith
  have hp {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) : 1 + z ∉ DLMF.gammaPoles := not_pole_of_dist (by norm_num : (0 : ℝ) < 7 / 8) (one_add_dist hz)
  have hbd {z : ℂ} (hz : ‖z‖ < 3 * s) : ‖z‖ ≤ 1 / 8 ∧ ‖z + y‖ ≤ 1 / 8 := by
    have h1 : ‖z + y‖ ≤ ‖z‖ + |y| := by rw [← hyn]; exact norm_add_le _ _
    constructor <;> linarith
  set G : ℂ → ℂ := fun z => Gamma (1 + z) * Gamma (1 + y) / Gamma (1 + z + y) with hG
  have hGd : DifferentiableOn ℂ G (ball 0 (3 * s)) := fun z hz => by
    rw [mem_ball_zero_iff] at hz
    obtain ⟨b1, b2⟩ := hbd hz
    have g1 := (hasDerivAt_Gamma_shift (c := 1) (hp b1)).mul_const (Gamma (1 + y))
    have g2 : HasDerivAt (fun z : ℂ => Gamma (1 + z + y)) (Gamma (1 + y + z) * Complex.digamma (1 + y + z)) z := by
      have h3 := hasDerivAt_Gamma_shift (c := 1 + y) (z := z) (by rw [add_assoc, add_comm (y : ℂ)]; exact hp b2)
      exact h3.congr_of_eventuallyEq (Eventually.of_forall fun w => by show Gamma _ = Gamma _; congr 1; ring)
    have hne : Gamma (1 + z + y) ≠ 0 := by rw [add_assoc]; exact Complex.Gamma_ne_zero (DLMF.not_mem_gammaPoles.mp (hp b2))
    exact (g1.div g2 hne).differentiableAt.differentiableWithinAt
  have hG0 : G 0 = 1 := by
    have : Gamma (1 + (y : ℂ)) ≠ 0 := Complex.Gamma_ne_zero (DLMF.not_mem_gammaPoles.mp (hp (by rw [hyn]; linarith)))
    simp [hG, this]
  -- the quotient is analytic at `0` as well
  have hnb : ball (0 : ℂ) (3 * s) ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ (by linarith)
  have hQ := (Complex.differentiableOn_dslope hnb).mpr hGd
  set g : ℂ → ℂ := fun z => dslope G 0 z / y - (-((Real.pi ^ 2 / 6 : ℝ) : ℂ) + (zeta3C : ℂ) * (z + y)) with hg
  have hgd : DifferentiableOn ℂ g (ball 0 (3 * s)) := (hQ.div_const _).sub (by fun_prop)
  have hgz : ∀ z : ℂ, z ≠ 0 → g z = (Gamma (1 + z) * Gamma (1 + y) / Gamma (1 + z + y) - 1) / (z * y) - (-((Real.pi ^ 2 / 6 : ℝ) : ℂ) + (zeta3C : ℂ) * (z + y)) := fun z hz => by
    simp only [hg]
    rw [dslope_of_ne _ hz, slope_def_field, hG0, sub_zero, div_div]
  have hb1 : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 2 * s → ‖g z‖ ≤ 310 * (3 * s) ^ 2 := fun z hz0 hz => by
    rw [hgz z hz0]
    refine (triple_div hz0 hyc (by linarith) (by rw [hyn]; linarith)).trans ?_
    rw [hyn]
    have h2 : ‖z‖ + |y| ≤ 3 * s := by linarith [norm_nonneg x]
    gcongr
  have hb0 : ‖g 0‖ ≤ 310 * (3 * s) ^ 2 := by
    have hc : Tendsto (fun z => ‖g z‖) (𝓝[≠] 0) (𝓝 ‖g 0‖) :=
      ((hgd.differentiableAt hnb).continuousAt.norm.tendsto).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hc ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (show 0 < 2 * s by linarith))] with z h1 h2
    exact hb1 z h1 (by rw [mem_ball_zero_iff] at h2; exact h2.le)
  have hreal0 : ∀ t : ℝ, t ≠ 0 → (g t).im = 0 := fun t ht => by
    rw [hgz t (by exact_mod_cast ht)]
    have e : (Gamma (1 + (t : ℂ)) * Gamma (1 + y) / Gamma (1 + t + y) - 1) / (t * y) - (-((Real.pi ^ 2 / 6 : ℝ) : ℂ) + (zeta3C : ℂ) * (t + y)) =
        (((Real.Gamma (1 + t) * Real.Gamma (1 + y) / Real.Gamma (1 + t + y) - 1) / (t * y) - (-(Real.pi ^ 2 / 6) + zeta3C * (t + y)) : ℝ) : ℂ) := by
      push_cast [← Complex.Gamma_ofReal]; rfl
    rw [e, Complex.ofReal_im]
  have hreal : ∀ t : ℝ, (g t).im = 0 := fun t => by
    rcases eq_or_ne t 0 with rfl | ht
    · have hc : Tendsto (fun t : ℝ => (g t).im) (𝓝[≠] 0) (𝓝 (g ((0 : ℝ) : ℂ)).im) := by
        have h1 : ContinuousAt (fun t : ℝ => (g t).im) 0 := by
          have h2 : ContinuousAt g ((0 : ℝ) : ℂ) := by rw [Complex.ofReal_zero]; exact (hgd.differentiableAt hnb).continuousAt
          exact Complex.continuous_im.continuousAt.comp (h2.comp Complex.continuous_ofReal.continuousAt)
        exact h1.tendsto.mono_left nhdsWithin_le_nhds
      refine tendsto_nhds_unique hc (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hreal0 t ht).symm
    · exact hreal0 t ht
  have h := abs_im_le_of_real (r := s) (M := 310 * (3 * s) ^ 2) (x := x) hs0 hgd (fun z hz => ?_) (fun t _ => hreal t) (by rw [hs]; linarith)
  · rw [hgz x hx0] at h
    rw [← hs]
    refine h.trans_eq ?_
    field_simp; ring
  · rcases eq_or_ne z 0 with rfl | hz0
    · exact hb0
    · exact hb1 z hz0 hz

/-- **The imaginary part of `(Γ(1 + x)Γ(c)/Γ(c + x) − 1)/x`** for a real `c`: `a₂ Im x + …`. -/
theorem quot_div_im {c δ ρ : ℝ} (h : QuotRadius (c : ℂ) δ ρ) {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ ρ / 4) :
    |((Gamma (1 + x) * Gamma c / Gamma (c + x) - 1) / x).im -
        x.im * (((-Real.eulerMascheroniConstant - DLMF.psiR c) ^ 2 + (Real.pi ^ 2 / 6 - polygammaR 1 c)) / 2)| ≤ |x.im| * (24 * ‖x‖ / ρ ^ 3) := by
  obtain ⟨h1, h2⟩ := quot_expansion_real h hx
  have hρ : 0 < ρ := h.2.2.1
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  generalize (-Real.eulerMascheroniConstant - DLMF.psiR c : ℝ) = A₁ at h1 h2 ⊢
  generalize (A₁ ^ 2 + (Real.pi ^ 2 / 6 - polygammaR 1 c)) / 2 = A₂ at h1 h2 ⊢
  generalize hR : Gamma (1 + x) * Gamma c / Gamma (c + x) - poly2 1 (A₁ : ℂ) (A₂ : ℂ) x = R at h1 h2
  have e : (Gamma (1 + x) * Gamma c / Gamma (c + x) - 1) / x = A₁ + A₂ * x + R / x := by
    rw [← hR]; unfold poly2; field_simp; ring
  have e2 : ((Gamma (1 + x) * Gamma c / Gamma (c + x) - 1) / x).im - x.im * A₂ = (R.im * x.re - R.re * x.im) / ‖x‖ ^ 2 := by
    rw [e, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero, Complex.div_im]
    ring
  rw [e2, abs_div, abs_of_pos (by positivity : 0 < ‖x‖ ^ 2), div_le_iff₀ (by positivity)]
  have hre := Complex.abs_re_le_norm x
  have hRre := (Complex.abs_re_le_norm R).trans h1
  calc |R.im * x.re - R.re * x.im| ≤ |R.im| * |x.re| + |R.re| * |x.im| := by rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
    _ ≤ 18 * |x.im| * ‖x‖ ^ 2 / ρ ^ 3 * ‖x‖ + 6 * (‖x‖ / ρ) ^ 3 * |x.im| :=
      add_le_add (mul_le_mul h2 hre (abs_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_right hRre (abs_nonneg _))
    _ = _ := by rw [div_pow]; ring

/-- **`(Γ(1 + x)Γ(c)/Γ(c + x) − 1)/x = ψ(1) − ψ(c) + …`.** -/
theorem quot_div {c : ℂ} {δ ρ : ℝ} (h : QuotRadius c δ ρ) {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ ρ / 4) :
    ‖(Gamma (1 + x) * Gamma c / Gamma (c + x) - 1) / x - (Complex.digamma 1 - Complex.digamma c)‖ ≤ 3 * ‖x‖ / ρ ^ 2 := by
  have h1 := quot_expansion_one h hx
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have e : (Gamma (1 + x) * Gamma c / Gamma (c + x) - 1) / x - (Complex.digamma 1 - Complex.digamma c) =
      (Gamma (1 + x) * Gamma c / Gamma (c + x) - (1 + (Complex.digamma 1 - Complex.digamma c) * x)) / x := by field_simp; ring
  rw [e, norm_div, div_le_iff₀ hn]
  exact h1.trans_eq (by rw [div_pow]; ring)

end Azurite.CGamma
