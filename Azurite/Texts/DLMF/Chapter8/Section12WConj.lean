/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12WZone

@[expose] public section

/-!
# DLMF §8.12: symmetry under complex conjugation

`η(w̄) = \overline{η(w)}` on `Ω` (`etaW_conj`), the coefficients `ε_k`, `γ_k` and those of the
monomial representation `qRep` are real, hence `c_k(w̄) = \overline{c_k(w)}` (`etaCW_conj`), and
for `ph a ≠ π`

`R_K(ā, w̄) = \overline{R_K(a, w)}` (`etaRW_conj`).

This reduces `ph a < 0` to `ph a > 0`.
-/

open Complex Filter Topology Set Metric
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### `η` -/

theorem conj_two : conj (2 : ℂ) = 2 := by
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]

theorem gW_conj (w : ℂ) : gW (conj w) = conj (gW w) := by
  by_cases h0 : w = 0
  · simp [h0, gW_zero]
  · have h0' : conj w ≠ 0 := by simpa using h0
    rw [gW_of_ne h0, gW_of_ne h0', phiW_conj]
    simp [map_div₀, conj_two]

theorem continuous_conj' : Continuous (conj : ℂ → ℂ) := Complex.continuous_conj

/-- `η(w̄) = \overline{η(w)}` on `Ω`. -/
theorem etaW_conj {w : ℂ} (hw : w ∈ etaOm) : etaW (conj w) = conj (etaW w) := by
  set U : ℂ → ℂ := fun w => cexp (etaLog w / 2) with hU
  set V : ℂ → ℂ := fun w => conj (U (conj w)) with hV
  have hUc : ContinuousOn U etaOm := fun z hz =>
    (((hasDerivAt_etaLog hz).continuousAt.div_const 2).cexp).continuousWithinAt
  have hVc : ContinuousOn V etaOm :=
    continuous_conj'.comp_continuousOn (hUc.comp continuous_conj'.continuousOn
      fun z hz => conj_mem_etaOm hz)
  have hUsq : ∀ z ∈ etaOm, U z ^ 2 = gW z := fun z hz => by
    rw [hU]
    simp only
    rw [← Complex.exp_natCast_mul, ← exp_etaLog hz]
    congr 1; push_cast; ring
  have hsq : EqOn (U ^ 2) (V ^ 2) etaOm := fun z hz => by
    simp only [Pi.pow_apply, hV]
    rw [← map_pow, hUsq _ (conj_mem_etaOm hz), hUsq z hz, gW_conj, Complex.conj_conj]
  have hV0 : ∀ {z : ℂ}, z ∈ etaOm → V z ≠ 0 := fun {z} _ => by
    simp only [hV, hU, ne_eq, map_eq_zero]
    exact Complex.exp_ne_zero _
  have hUV := isConnected_etaOm.isPreconnected.eq_of_sq_eq hUc hVc hsq hV0 zero_mem_etaOm
    (by simp [hU, hV, etaLog_zero])
  have h1 := hUV (conj_mem_etaOm hw)
  simp only [hV, Complex.conj_conj] at h1
  rw [etaW, etaW, map_mul]
  exact congrArg (conj w * ·) h1

/-! ### The coefficients are real -/

theorem etaEps_conj (k : ℕ) : conj (etaEps k) = etaEps k := by
  rw [etaEps_eq]
  simp [map_mul, map_pow]

theorem etaGam_conj : ∀ k : ℕ, conj (etaGam k) = etaGam k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, etaGam_zero]; simp
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hsum := sum_etaEps_mul_etaGam j
      rw [Finset.sum_range_succ, Nat.sub_self, etaEps_zero, one_mul] at hsum
      have hγ : etaGam (j + 1) = -∑ i ∈ Finset.range (j + 1), etaEps (j + 1 - i) * etaGam i := by
        linear_combination hsum
      rw [hγ, map_neg, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [map_mul, etaEps_conj, ih i (by have := Finset.mem_range.mp hi; omega)]

/-- All coefficients of a combination of monomials are real. -/
def RealCoeffs (p : List (ℂ × EMon)) : Prop := ∀ x ∈ p, conj x.1 = x.1

theorem realCoeffs_dE {p : List (ℂ × EMon)} (hp : RealCoeffs p) : RealCoeffs (dE p) := by
  intro x hx
  simp only [dE, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  have hz' : conj z.1 = z.1 := by
    simp only [dMon, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with hz | hz | hz
    · split_ifs at hz with ha
      · simp at hz
      · simp only [List.mem_singleton] at hz
        subst hz; simp
    · subst hz; simp
    · subst hz; simp
  simp only [map_mul, hp y hy, hz']

theorem realCoeffs_shiftE {p : List (ℂ × EMon)} (hp : RealCoeffs p) :
    RealCoeffs (shiftE p) := by
  intro x hx
  simp only [shiftE, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact hp y hy

theorem realCoeffs_qRep : ∀ k : ℕ, RealCoeffs (qRep k)
  | 0 => by
    intro x hx
    simp only [qRep, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp
  | k + 1 => by
    intro x hx
    simp only [qRep, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact realCoeffs_shiftE (realCoeffs_dE (realCoeffs_qRep k)) x hx
    · simp [etaGam_conj]

/-! ### `c_k` -/

theorem evalMonW_conj (m : EMon) {w : ℂ} (hw : w ∈ etaOm) :
    evalMonW m (conj w) = conj (evalMonW m w) := by
  rw [evalMonW, evalMonW, etaW_conj hw, Complex.exp_conj]
  simp [map_mul, map_pow, map_zpow₀]

theorem evalEW_conj {p : List (ℂ × EMon)} (hp : RealCoeffs p) {w : ℂ} (hw : w ∈ etaOm) :
    evalEW p (conj w) = conj (evalEW p w) := by
  induction p with
  | nil => simp [evalEW]
  | cons x p ih =>
    rw [evalEW_cons, evalEW_cons, map_add, map_mul, evalMonW_conj _ hw,
      hp x List.mem_cons_self, ih fun y hy => hp y (List.mem_cons_of_mem _ hy)]

theorem etaQW_conj (k : ℕ) {w : ℂ} (hw : w ∈ etaOm) :
    etaQW k (conj w) = conj (etaQW k w) := by
  by_cases h0 : w = 0
  · -- the value at `0` is real: a limit of real values
    subst h0
    rw [map_zero]
    have hcont : Tendsto (fun t : ℝ => etaQW k (t : ℂ)) (𝓝[≠] 0) (𝓝 (etaQW k 0)) := by
      have h1 : ContinuousAt (etaQW k) 0 := (differentiableAt_etaQW k zero_mem_etaOm).continuousAt
      have h2 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝 (0 : ℂ)) := by
        have := (Complex.continuous_ofReal.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
        simpa using this
      exact h1.tendsto.comp h2
    have hclosed : IsClosed {z : ℂ | conj z = z} :=
      isClosed_eq continuous_conj' continuous_id
    have hmem : ∀ᶠ t : ℝ in 𝓝[≠] 0, etaQW k (t : ℂ) ∈ {z : ℂ | conj z = z} := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht
      show conj (etaQW k (t : ℂ)) = etaQW k (t : ℂ)
      rw [etaQW_of_ne k ht0, ← evalEW_conj (realCoeffs_qRep k) (ofReal_mem_etaOm t),
        Complex.conj_ofReal]
    exact (hclosed.mem_of_tendsto hcont hmem).symm
  · have h0' : conj w ≠ 0 := by simpa using h0
    rw [etaQW_of_ne k h0, etaQW_of_ne k h0', evalEW_conj (realCoeffs_qRep k) hw]

/-- `c_k(w̄) = \overline{c_k(w)}` on `Ω`. -/
theorem etaCW_conj (k : ℕ) {w : ℂ} (hw : w ∈ etaOm) :
    etaCW k (conj w) = conj (etaCW k w) := by
  unfold etaCW
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, etaEps_conj, etaQW_conj j hw]

/-! ### The remainder -/

theorem gaussEW_conj (a w : ℂ) : gaussEW (conj a) (conj w) = conj (gaussEW a w) := by
  rw [gaussEW, gaussEW, ← Complex.exp_conj, phiW_conj]
  simp [map_mul]

theorem halfSqrt_conj {a : ℂ} (ha : a ≠ 0) (harg : arg a ≠ π) :
    halfSqrt (conj a) = conj (halfSqrt a) := by
  have ha' : conj a ≠ 0 := by simpa using ha
  rw [halfSqrt_eq_exp ha, halfSqrt_eq_exp ha', Complex.log_conj a harg, map_div₀,
    ← Complex.exp_conj, map_div₀, Complex.conj_ofReal, conj_two]

theorem etaQU_conj {a : ℂ} (harg : arg a ≠ π) (w : ℂ) :
    etaQU (conj a) (conj w) = conj (etaQU a w) := by
  rw [etaQU, etaQU, map_div₀, ← incGammaUpperW_conj, map_add, Complex.log_conj a harg,
    Complex.Gamma_conj]

/-- `R_K(ā, w̄) = \overline{R_K(a, w)}`. -/
theorem etaRW_conj {a : ℂ} (ha : a ≠ 0) (harg : arg a ≠ π) (K : ℕ) {w : ℂ} (hw : w ∈ etaOm) :
    etaRW (conj a) K (conj w) = conj (etaRW a K w) := by
  rw [etaRW, etaRW, etaSW, etaSW, etaQU_conj harg, etaW_conj hw, halfSqrt_conj ha harg,
    gaussEW_conj, ← map_mul, erfc_conj]
  simp only [map_sub, map_mul, map_div₀, map_sum, map_pow, map_inv₀, Complex.conj_ofReal,
    map_ofNat]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [etaCW_conj k hw]

end Azurite.DLMF
