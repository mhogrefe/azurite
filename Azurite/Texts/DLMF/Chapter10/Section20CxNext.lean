/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxCoefBd

@[expose] public section

/-!
# One more term: `|E_n| = O(Pν^{1−2n})` in closed sectors

`W_{n+1} − W_n = Ai(u)A_n/ν^{2n} + Ai′(u)B_{n−1}/(ν^{2n−2}c²)` (`apprW_succ_sub`) with
`u = cζ`, `c = ν^{2/3}`. Since `A_n` and `(1 + |ζ|^{1/2})B_{n−1}` are bounded on the sector and
`|Ai′(u)| ≤ C(1+|u|)^{1/2}P` with `(1+|u|)^{1/2} ≤ ν^{1/3}(1 + |ζ|^{1/2})`, the difference is
`O(P/ν^{2n−1})` (`apprW_succ_sub_bound`). With `errE_sector_bound` for `n + 1` terms
(`O(P/ν^{2n+2/3})`) this gives `|E_n(z₀)| ≤ KP(z₀)/ν^{2n−1}` (`errE_sector_bound_sharp`).
-/

open Filter Topology Set Complex MvPolynomial
open scoped Real

namespace Azurite.DLMF

/-- **`W_{n+1} − W_n`.** -/
theorem apprW_succ_sub (ν : ℝ) {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    apprW ν (n + 1) z - apprW ν n z =
      airyAi (cN ν * zetaCut z) * (ucAh n z / (cN ν ^ 3) ^ n) +
        airyAiD (cN ν * zetaCut z) * (ucBh (n - 1) z / ((cN ν ^ 3) ^ (n - 1) * cN ν ^ 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [apprW, sumAc, sumBc, Nat.add_sub_cancel, Finset.sum_range_succ]
  ring

/-- `B_k` itself is bounded on closed sectors. -/
theorem ucBh_sector_bound0 (k : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, UpPt z →
    arg z ≤ π - δ → ‖ucBh k z‖ ≤ K := by
  obtain ⟨K, hK, h⟩ := sector_bound_of_wt (k := 0) (differentiableOn_ucBh k).continuousOn
    (by norm_num) (by simpa using UfWt.bkPoly (c := -3) (by norm_num) k)
    (by simpa using (UfWt.bkPoly (c := 0) le_rfl k).pi)
    (fun z hz => ucBh_eq_aeval k hz.mem_slitPlane hz.ne_one) hδ
  exact ⟨K, hK, fun z hz ha => by simpa using h z hz ha⟩

theorem sqrt_one_add_le {a : ℝ} (ha : 0 ≤ a) : Real.sqrt (1 + a) ≤ 1 + Real.sqrt a := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt ha, Real.sqrt_nonneg a]

/-- **`|W_{n+1} − W_n| ≤ KP/ν^{2n−1}`** on the sector. -/
theorem apprW_succ_sub_bound {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ν : ℝ, 1 ≤ ν → ∀ z, UpPt z → arg z ≤ π - δ →
      ‖apprW ν (n + 1) z - apprW ν n z‖ ≤
        K * ((1 + ‖cN ν * zetaCut z‖) ^ (-(1 / 4 : ℝ)) * kapF z ^ ν) / ν ^ (2 * n - 1) := by
  obtain ⟨C₁, hC₁, hAi⟩ := airyAi_weighted
  obtain ⟨C₂, hC₂, hAiD⟩ := airyAiD_weighted
  obtain ⟨KA, hKA, hA⟩ := ucAh_sector_bound n hδ
  obtain ⟨KB, hKB, hB⟩ := ucBh_sector_bound0 (n - 1) hδ
  obtain ⟨KB', hKB', hB'⟩ := ucBh_sector_bound (n - 1) hδ
  refine ⟨C₁ * KA + C₂ * (KB + KB'), by positivity, fun ν hν z hz ha => ?_⟩
  have hνp : 0 < ν := by linarith
  set c₀ : ℝ := ν ^ (2 / 3 : ℝ)
  have hc₀ : 0 < c₀ := by positivity
  have hc₀1 : 1 ≤ c₀ := Real.one_le_rpow hν (by norm_num)
  have hcube : c₀ ^ 3 = ν ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hνp.le]; norm_num
  have hsc : Real.sqrt c₀ * c₀ = ν := by
    have h1 : (Real.sqrt c₀ * c₀) ^ 2 = ν ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc₀.le, ← hcube]; ring
    exact (pow_left_inj₀ (by positivity) hνp.le two_ne_zero).1 h1
  set u := cN ν * zetaCut z
  set ζn := ‖zetaCut z‖
  have hu : ‖u‖ = c₀ * ζn := by
    simp only [u, cN, norm_mul, Complex.norm_real, ζn]
    rw [Real.norm_of_nonneg hc₀.le]
  set F := kapF z ^ ν
  have he : Real.exp (-(airyZeta u).re) = F := exp_neg_re_airyZeta_scaled hνp hz
  have hF : 0 < F := kapF_rpow_pos hz
  set w := (1 + ‖u‖) ^ (-(1 / 4 : ℝ))
  have hw0 : 0 < w := by positivity
  set P := w * F
  have hP : 0 ≤ P := by positivity
  -- Airy bounds
  have h1 : ‖airyAi u‖ ≤ C₁ * P := by
    have := hAi u; rw [he] at this
    calc _ ≤ _ := this
      _ = C₁ * P := by simp only [P, w]; ring
  have hq : (1 + ‖u‖) ^ (1 / 4 : ℝ) = w * Real.sqrt (1 + ‖u‖) := by
    simp only [w]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]; norm_num
  have hsq : Real.sqrt (1 + ‖u‖) ≤ Real.sqrt c₀ * (1 + Real.sqrt ζn) := by
    refine (sqrt_one_add_le (norm_nonneg _)).trans ?_
    rw [hu, Real.sqrt_mul hc₀.le]
    have : 1 ≤ Real.sqrt c₀ := by rw [Real.one_le_sqrt]; exact hc₀1
    nlinarith [Real.sqrt_nonneg ζn]
  have h2 : ‖airyAiD u‖ ≤ C₂ * P * (Real.sqrt c₀ * (1 + Real.sqrt ζn)) := by
    have := hAiD u; rw [he, hq] at this
    calc _ ≤ _ := this
      _ = C₂ * (w * F) * Real.sqrt (1 + ‖u‖) := by ring
      _ ≤ C₂ * (w * F) * (Real.sqrt c₀ * (1 + Real.sqrt ζn)) := by gcongr
  -- coefficient bounds
  have hAn := hA z hz ha
  have hBn : ‖ucBh (n - 1) z‖ * (1 + Real.sqrt ζn) ≤ KB + KB' := by
    have := hB z hz ha; have := hB' z hz ha; simp only [ζn]; nlinarith
  -- norms of the powers of `c`
  have hc3 : ‖cN ν ^ 3‖ = ν ^ 2 := by
    rw [norm_pow, cN, Complex.norm_real, Real.norm_of_nonneg hc₀.le, hcube]
  have hc2 : ‖cN ν ^ 2‖ = c₀ ^ 2 := by
    rw [norm_pow, cN, Complex.norm_real, Real.norm_of_nonneg hc₀.le]
  have hNn : ν ^ (2 * n - 1) * ν = ν ^ (2 * n) := by rw [← pow_succ]; congr 1; omega
  have hNm : ν ^ (2 * (n - 1)) * ν = ν ^ (2 * n - 1) := by rw [← pow_succ]; congr 1; omega
  have hν1 : ν ^ (2 * n - 1) ≤ ν ^ (2 * n) := pow_le_pow_right₀ hν (by omega)
  have hpos : 0 < ν ^ (2 * n - 1) := by positivity
  have hpA : ‖(cN ν ^ 3) ^ n‖ = ν ^ (2 * n) := by rw [norm_pow, hc3, ← pow_mul]
  have hpB : ‖(cN ν ^ 3) ^ (n - 1)‖ = ν ^ (2 * (n - 1)) := by rw [norm_pow, hc3, ← pow_mul]
  rw [apprW_succ_sub ν hn]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_div, hpA, hpB, hc2]
  have tA : ‖airyAi u‖ * (‖ucAh n z‖ / ν ^ (2 * n)) ≤ C₁ * KA * P / ν ^ (2 * n - 1) := by
    calc ‖airyAi u‖ * (‖ucAh n z‖ / ν ^ (2 * n)) ≤ C₁ * P * (KA / ν ^ (2 * n)) := by gcongr
      _ ≤ C₁ * P * (KA / ν ^ (2 * n - 1)) := by gcongr
      _ = _ := by ring
  have tB : ‖airyAiD u‖ * (‖ucBh (n - 1) z‖ / (ν ^ (2 * (n - 1)) * c₀ ^ 2)) ≤
      C₂ * (KB + KB') * P / ν ^ (2 * n - 1) := by
    calc ‖airyAiD u‖ * (‖ucBh (n - 1) z‖ / (ν ^ (2 * (n - 1)) * c₀ ^ 2))
        ≤ C₂ * P * (Real.sqrt c₀ * (1 + Real.sqrt ζn)) *
          (‖ucBh (n - 1) z‖ / (ν ^ (2 * (n - 1)) * c₀ ^ 2)) := by gcongr
      _ = C₂ * P * (‖ucBh (n - 1) z‖ * (1 + Real.sqrt ζn)) *
          (Real.sqrt c₀ / (ν ^ (2 * (n - 1)) * c₀ ^ 2)) := by ring
      _ ≤ C₂ * P * (KB + KB') * (Real.sqrt c₀ / (ν ^ (2 * (n - 1)) * c₀ ^ 2)) := by gcongr
      _ = C₂ * (KB + KB') * P / ν ^ (2 * n - 1) := by
          rw [← hNm, ← hsc]; field_simp; rw [Real.sq_sqrt hc₀.le]
  calc _ ≤ C₁ * KA * P / ν ^ (2 * n - 1) + C₂ * (KB + KB') * P / ν ^ (2 * n - 1) :=
        add_le_add tA tB
    _ = _ := by ring

/-- **The sharp sector bound**: with `Λ` normalized for `n + 1` terms,
`|E_n(z₀)| ≤ K P(z₀)/ν^{2n−1}` along every `radArc` in `0 ≤ ph z ≤ π − δ`. -/
theorem errE_sector_bound_sharp {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K Cδ ν₀ : ℝ, 0 ≤ K ∧ 1 ≤ ν₀ ∧ ∀ ν ≥ ν₀, ∃ δΛ : ℝ, |δΛ| ≤ Cδ / ν ^ (2 * n + 1) ∧
      |δΛ| ≤ 1 / 2 ∧ ∀ {r₀ r₁ θ₀ : ℝ}, 0 < r₁ → r₁ ≤ r₀ → r₁ < 1 → ν * r₁ ^ 2 ≤ 1 → 0 < θ₀ →
        θ₀ ≤ π - δ →
        ‖errE ν n ((√2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δΛ) : ℝ) : ℂ) (radArc r₀ r₁ θ₀ 0)‖ ≤
          K * pathP ν (radArc r₀ r₁ θ₀) 0 / ν ^ (2 * n - 1) := by
  obtain ⟨K₁, Cδ, ν₀, hK₁, hν₀, hE⟩ := errE_sector_bound (n := n + 1) (by omega) hδ
  obtain ⟨K₂, hK₂, hD⟩ := apprW_succ_sub_bound hn hδ
  refine ⟨K₁ + K₂, Cδ, ν₀, by positivity, hν₀, fun ν hν => ?_⟩
  have hν1 : 1 ≤ ν := le_trans hν₀ hν
  have hνp : 0 < ν := by linarith
  obtain ⟨δΛ, hδ1, hδ2, hb⟩ := hE ν hν
  rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega] at hδ1
  refine ⟨δΛ, hδ1, hδ2, fun {r₀ r₁ θ₀} h0 h h1 hνr hθ0 hθδ => ?_⟩
  set Λ : ℂ := ((√2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δΛ) : ℝ) : ℂ)
  set z₀ := radArc r₀ r₁ θ₀ 0
  have hb' := hb h0 h h1 hνr hθ0 hθδ
  rw [show 2 * (n + 1) - 2 = 2 * n by omega] at hb'
  obtain ⟨hz, ha, -⟩ := radArc_sector h0 h h1 hθ0 hθδ hδ 0
  have hd := hD ν hν1 z₀ hz ha
  have hP : pathP ν (radArc r₀ r₁ θ₀) 0 =
      (1 + ‖cN ν * zetaCut z₀‖) ^ (-(1 / 4 : ℝ)) * kapF z₀ ^ ν := rfl
  rw [← hP] at hd
  have hP0 := pathP_nonneg (ν := ν) (fun t => (radArc_sector h0 h h1 hθ0 hθδ hδ t).1) 0
  have hsplit : errE ν n Λ z₀ = errE ν (n + 1) Λ z₀ + (apprW ν (n + 1) z₀ - apprW ν n z₀) := by
    simp only [errE]; ring
  have hpow : ν ^ (2 * n - 1) ≤ ν ^ (2 * n) * ν ^ (2 / 3 : ℝ) := by
    calc ν ^ (2 * n - 1) ≤ ν ^ (2 * n) := pow_le_pow_right₀ hν1 (by omega)
      _ ≤ ν ^ (2 * n) * ν ^ (2 / 3 : ℝ) :=
        le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hν1 (by norm_num))
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  calc _ ≤ pathP ν (radArc r₀ r₁ θ₀) 0 * K₁ / (ν ^ (2 * n) * ν ^ (2 / 3 : ℝ)) +
        K₂ * pathP ν (radArc r₀ r₁ θ₀) 0 / ν ^ (2 * n - 1) := add_le_add hb' hd
    _ ≤ pathP ν (radArc r₀ r₁ θ₀) 0 * K₁ / ν ^ (2 * n - 1) +
        K₂ * pathP ν (radArc r₀ r₁ θ₀) 0 / ν ^ (2 * n - 1) := by
        gcongr
    _ = _ := by ring

end Azurite.DLMF
