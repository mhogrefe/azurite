/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20Eval
public import Azurite.Texts.DLMF.Chapter2.Section8CaseII

@[expose] public section

/-!
# DLMF §10.20(i): `A_k`, `B_k` are `C^∞` on `−∞ < ζ < ∞`

The functions of 10.20.10–10.20.11 are only defined off `ζ = 0` by their formulas. Every element
of `ℝ[ζ, ζ⁻¹, q]` is `ζ^{−N}` times a `C^∞` function (`ueFun_mul_pow`). With that:

* a solution of `B + 2ζB′ = g` (`g ∈ C^∞`) of this form is `regB g` of 2.8.17 on both sides of `0`:
  the other solutions add `K|ζ|^{−1/2}`, and `ζ^N K|ζ|^{−1/2}` is never `C^∞` (`eq_zero_of_half_power`);
* a function with `C^∞` derivative of this form has the same constant of integration on both sides
  (`eq_of_jump`).

By induction over 2.8.17–2.8.18 (`unifAB_rec1`, `unifAB_rec2`) every `A_k`, `B_k` extends to a
`C^∞` function on `ℝ` (`unifA_smooth`, `unifB_smooth`); `ψ` itself is `C^∞` (`unifPsi_smooth`, via
Hadamard's lemma `hadamard`, since `16ζ²ψ` vanishes to second order at `0`).
-/

open Filter Topology Set intervalIntegral
open scoped ContDiff Real

namespace Azurite.DLMF

/-! ### Hadamard's lemma and two removable-singularity lemmas -/

theorem regPhi_smooth_univ (m : ℕ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (regPhi m h) :=
  contDiffOn_univ.1 (regPhi_smooth isOpen_univ ordConnected_univ (mem_univ 0) m hh.contDiffOn)

/-- **Hadamard's lemma**: `f(ζ) = ζ · 2∫₀¹ σ f′(ζσ²) dσ` when `f(0) = 0`. -/
theorem hadamard {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0) (ζ : ℝ) :
    f ζ = ζ * (2 * regPhi 1 (deriv f) ζ) := by
  have hd : ∀ x, HasDerivAt f (deriv f x) x :=
    fun x => (hf.differentiable (by simp) x).hasDerivAt
  have hc : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hcont : Continuous fun σ => deriv f (ζ * σ ^ 2) * (ζ * (2 * σ)) :=
    (hc.comp (continuous_const.mul (continuous_pow 2))).mul
      (continuous_const.mul (continuous_const.mul continuous_id))
  have hFTC := integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun σ => f (ζ * σ ^ 2)) (f' := fun σ => deriv f (ζ * σ ^ 2) * (ζ * (2 * σ)))
    (fun σ _ => by
      have h2 : HasDerivAt (fun σ => ζ * σ ^ 2) (ζ * (2 * σ)) σ := by
        simpa using (hasDerivAt_pow 2 σ).const_mul ζ
      exact (hd (ζ * σ ^ 2)).comp σ h2)
    (hcont.intervalIntegrable 0 1)
  simp only [one_pow, mul_one, zero_pow two_ne_zero, mul_zero, h0, sub_zero] at hFTC
  rw [← hFTC, regPhi, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr fun σ _ => ?_
  simp only [pow_one]; ring

theorem hadamard_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun ζ => 2 * regPhi 1 (deriv f) ζ :=
  contDiff_const.mul (regPhi_smooth_univ 1 (hf.iterate_deriv 1))

/-- A `C^∞` function cannot equal `K ζ^{m − 1/2}` on `(0, ε)` unless `K = 0`. -/
theorem eq_zero_of_half_power (m : ℕ) :
    ∀ {h : ℝ → ℝ}, ContDiff ℝ ∞ h → ∀ {K ε : ℝ}, 0 < ε →
      (∀ ζ ∈ Ioo 0 ε, h ζ = K * ζ ^ ((m : ℝ) - 1 / 2)) → K = 0 := by
  induction m with
  | zero =>
    intro h hh K ε hε hK
    by_contra hK0
    obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.1 hh.continuous.continuousAt 1 one_pos
    set M := |h 0| + 1
    set ζ := min (min δ ε / 2) ((|K| / (M + 1)) ^ 2)
    have hm : 0 < min δ ε := lt_min hδ hε
    have hζ0 : 0 < ζ := lt_min (by positivity) (by positivity)
    have hζδ : ζ < δ := (min_le_left _ _).trans_lt (by linarith [min_le_left δ ε])
    have hζε : ζ < ε := (min_le_left _ _).trans_lt (by linarith [min_le_right δ ε])
    have h1 := hb (show dist ζ 0 < δ by rw [Real.dist_eq, sub_zero, abs_of_pos hζ0]; exact hζδ)
    rw [Real.dist_eq] at h1
    have h2 : |h ζ| ≤ M := by
      have := abs_sub_abs_le_abs_sub (h ζ) (h 0); simp only [M]; linarith
    rw [hK ζ ⟨hζ0, hζε⟩, abs_mul, CharP.cast_eq_zero, zero_sub,
      abs_of_pos (Real.rpow_pos_of_pos hζ0 _)] at h2
    -- `ζ^{−1/2} ≥ (M + 1)/|K|`
    have hKp : 0 < |K| := abs_pos.2 hK0
    have hle : ζ ≤ (|K| / (M + 1)) ^ 2 := min_le_right _ _
    have hM : 0 < M + 1 := by positivity
    have hge : (M + 1) / |K| ≤ ζ ^ (-(1 / 2) : ℝ) := by
      rw [Real.rpow_neg hζ0.le, ← Real.sqrt_eq_rpow, le_inv_comm₀ (by positivity)
        (Real.sqrt_pos.2 hζ0), inv_div]
      calc √ζ ≤ √((|K| / (M + 1)) ^ 2) := Real.sqrt_le_sqrt hle
        _ = |K| / (M + 1) := Real.sqrt_sq (by positivity)
    have : M + 1 ≤ |K| * ζ ^ (-(1 / 2) : ℝ) := by
      rw [div_le_iff₀ hKp] at hge; linarith
    linarith
  | succ m ih =>
    intro h hh K ε hε hK
    -- `h(0) = 0`
    have h0 : h 0 = 0 := by
      have ht : Tendsto h (𝓝[>] 0) (𝓝 (h 0)) := hh.continuous.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
      have ht2 : Tendsto (fun ζ => K * ζ ^ (((m + 1 : ℕ) : ℝ) - 1 / 2)) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun ζ : ℝ => ζ ^ (((m + 1 : ℕ) : ℝ) - 1 / 2)) (𝓝[>] 0) (𝓝 0) := by
          have hp : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) - 1 / 2 := by push_cast; linarith [m.cast_nonneg (α := ℝ)]
          have := (Real.continuousAt_rpow_const 0 _ (Or.inr hp.le)).tendsto
          rw [Real.zero_rpow hp.ne'] at this
          exact this.mono_left nhdsWithin_le_nhds
        simpa using this.const_mul K
      have heq : h =ᶠ[𝓝[>] 0] fun ζ => K * ζ ^ (((m + 1 : ℕ) : ℝ) - 1 / 2) := by
        filter_upwards [Ioo_mem_nhdsGT hε] with ζ hζ using hK ζ hζ
      exact tendsto_nhds_unique ht (ht2.congr' heq.symm)
    refine ih (hadamard_smooth hh) hε fun ζ hζ => ?_
    have e := hadamard hh h0 ζ
    rw [hK ζ hζ] at e
    have hζ0 := hζ.1
    rw [show ((m : ℕ) : ℝ) - 1 / 2 = (((m + 1 : ℕ) : ℝ) - 1 / 2) - 1 by push_cast; ring,
      Real.rpow_sub_one hζ0.ne', mul_div_assoc', e]
    field_simp

/-- A `C^∞` function equal to `c₊ζᵐ` on `(0, ε)` and `c₋ζᵐ` on `(−ε, 0)` has `c₊ = c₋`. -/
theorem eq_of_jump (m : ℕ) :
    ∀ {h : ℝ → ℝ}, ContDiff ℝ ∞ h → ∀ {c₁ c₂ ε : ℝ}, 0 < ε →
      (∀ ζ ∈ Ioo 0 ε, h ζ = c₁ * ζ ^ m) → (∀ ζ ∈ Ioo (-ε) 0, h ζ = c₂ * ζ ^ m) → c₁ = c₂ := by
  induction m with
  | zero =>
    intro h hh c₁ c₂ ε hε h1 h2
    have hc := hh.continuous.continuousAt (x := 0)
    have t1 : Tendsto h (𝓝[>] 0) (𝓝 c₁) := tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsGT hε] with ζ hζ; rw [h1 ζ hζ, pow_zero, mul_one])
    have t2 : Tendsto h (𝓝[<] 0) (𝓝 c₂) := tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsLT (show -ε < 0 by linarith)] with ζ hζ
      rw [h2 ζ hζ, pow_zero, mul_one])
    rw [tendsto_nhds_unique t1 (hc.tendsto.mono_left nhdsWithin_le_nhds),
      tendsto_nhds_unique t2 (hc.tendsto.mono_left nhdsWithin_le_nhds)]
  | succ m ih =>
    intro h hh c₁ c₂ ε hε h1 h2
    have h0 : h 0 = 0 := by
      have ht : Tendsto h (𝓝[>] 0) (𝓝 (h 0)) := hh.continuous.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
      have ht2 : Tendsto (fun ζ : ℝ => c₁ * ζ ^ (m + 1)) (𝓝[>] 0) (𝓝 0) := by
        have := ((continuous_pow (m + 1)).const_mul c₁).continuousAt (x := (0 : ℝ)) |>.tendsto
        simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
          zero_pow, mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique ht (ht2.congr' (by
        filter_upwards [Ioo_mem_nhdsGT hε] with ζ hζ using (h1 ζ hζ).symm))
    refine ih (hadamard_smooth hh) hε (fun ζ hζ => ?_) fun ζ hζ => ?_
    · have e := hadamard hh h0 ζ
      rw [h1 ζ hζ, pow_succ] at e
      have := hζ.1.ne'
      exact mul_left_cancel₀ this (by linear_combination -e)
    · have e := hadamard hh h0 ζ
      rw [h2 ζ hζ, pow_succ] at e
      have := hζ.2.ne
      exact mul_left_cancel₀ this (by linear_combination -e)

/-! ### Elements of `ℝ[ζ, ζ⁻¹, q]` are `ζ^{−N}` times `C^∞` functions -/

theorem eval_mul_pow (f : UfPoly) : ∃ N : ℕ, ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧
    ∀ ζ ≠ 0, ζ ^ N * MvPolynomial.eval ![ζ, ζ⁻¹, unifQ ζ] f = G ζ := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun _ => a, contDiff_const, fun ζ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨N₁, G₁, hG₁, h₁⟩ := hp
    obtain ⟨N₂, G₂, hG₂, h₂⟩ := hq
    refine ⟨N₁ + N₂, fun ζ => ζ ^ N₂ * G₁ ζ + ζ ^ N₁ * G₂ ζ,
      ((contDiff_id.pow N₂).mul hG₁).add ((contDiff_id.pow N₁).mul hG₂), fun ζ hζ => ?_⟩
    simp only [map_add, ← h₁ ζ hζ, ← h₂ ζ hζ]; ring
  | mul_X p i hp =>
    obtain ⟨N, G, hG, h⟩ := hp
    fin_cases i
    · refine ⟨N, fun ζ => ζ * G ζ, contDiff_id.mul hG, fun ζ hζ => ?_⟩
      simp only [map_mul, MvPolynomial.eval_X, ← h ζ hζ]; simp; ring
    · refine ⟨N + 1, G, hG, fun ζ hζ => ?_⟩
      simp only [map_mul, MvPolynomial.eval_X, ← h ζ hζ]; simp; field_simp; ring
    · refine ⟨N, fun ζ => G ζ * unifQ ζ, hG.mul contDiff_unifQ, fun ζ hζ => ?_⟩
      simp only [map_mul, MvPolynomial.eval_X, ← h ζ hζ]; simp; ring

theorem ueFun_mul_pow (F : UfQ) : ∃ N : ℕ, ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧
    ∀ ζ ≠ 0, ζ ^ N * ueFun F ζ = G ζ := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective F
  obtain ⟨N, G, hG, h⟩ := eval_mul_pow f
  exact ⟨N, G, hG, fun ζ hζ => by rw [ueFun_mk hζ, h ζ hζ]⟩

/-! ### The two regularity lemmas -/

theorem regB_smooth_univ {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (regB g) :=
  regPhi_smooth_univ 0 hg

theorem regB_ode_univ {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (ζ : ℝ) :
    regB g ζ + 2 * ζ * deriv (regB g) ζ = g ζ :=
  regB_ode isOpen_univ ordConnected_univ (mem_univ 0)
    (fun x _ => (hg.differentiable (by simp) x).hasDerivAt)
    (hg.continuous_deriv (by simp)).continuousOn (mem_univ ζ)

theorem rpow_half_mul_pow {ζ : ℝ} (hζ : 0 < ζ) (N : ℕ) (K : ℝ) :
    ζ ^ N * (K * ζ ^ (-(1 / 2) : ℝ)) = K * ζ ^ ((N : ℝ) - 1 / 2) := by
  rw [Real.rpow_sub hζ, Real.rpow_natCast, Real.rpow_neg hζ.le, Real.rpow_div_two_eq_sqrt,
    Real.rpow_one]
  · field_simp
  · exact hζ.le

/-- **A solution of `B + 2ζB′ = g` of the form `ζ^{−N}·(C^∞)` is `regB g`** (2.8.17). -/
theorem eq_regB {B B' g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hB : ∀ ζ ≠ 0, HasDerivAt B (B' ζ) ζ) (hode : ∀ ζ ≠ 0, B ζ + 2 * ζ * B' ζ = g ζ)
    {N : ℕ} {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hNG : ∀ ζ ≠ 0, ζ ^ N * B ζ = G ζ) :
    ∀ ζ ≠ 0, B ζ = regB g ζ := by
  set R := regB g
  have hR := regB_smooth_univ hg
  have hRd : ∀ ζ, HasDerivAt R (deriv R ζ) ζ := fun ζ => (hR.differentiable (by simp) ζ).hasDerivAt
  have hRode := regB_ode_univ hg
  have hh : ContDiff ℝ ∞ fun ζ => G ζ - ζ ^ N * R ζ := hG.sub ((contDiff_id.pow N).mul hR)
  -- positive side
  have hpos : ∀ ζ, 0 < ζ → B ζ = R ζ := by
    set E : ℝ → ℝ := fun ζ => √ζ * (B ζ - R ζ)
    have hE : ∀ ζ ∈ Ioi (0 : ℝ), HasDerivAt E 0 ζ := fun ζ hζ => by
      have hζ' : (0 : ℝ) < ζ := hζ
      have hs := Real.sqrt_pos.2 hζ'
      have := (Real.hasDerivAt_sqrt hζ'.ne').mul ((hB ζ hζ'.ne').sub (hRd ζ))
      refine this.congr_deriv ?_
      have h1 := hode ζ hζ'.ne'
      have h2 := hRode ζ
      have hss : √ζ * √ζ = ζ := Real.mul_self_sqrt hζ'.le
      have key : (2 * √ζ) * (1 / (2 * √ζ) * (B ζ - R ζ) + √ζ * (B' ζ - deriv R ζ)) = 0 := by
        rw [mul_add, ← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
        linear_combination h1 - h2 + 2 * (B' ζ - deriv R ζ) * hss
      exact (mul_eq_zero.1 key).resolve_left (by positivity)
    set K := E 1
    have hK : ∀ ζ, 0 < ζ → B ζ - R ζ = K * ζ ^ (-(1 / 2) : ℝ) := fun ζ hζ => by
      have := eq_of_hasDerivAt_zero ordConnected_Ioi hE (show ζ ∈ Ioi (0 : ℝ) from hζ)
        (show (1 : ℝ) ∈ Ioi 0 from one_pos)
      have hs := Real.sqrt_pos.2 hζ
      rw [Real.rpow_neg hζ.le, ← Real.sqrt_eq_rpow, show K = E ζ from this.symm]
      simp only [E]; field_simp
    have hK0 : K = 0 := eq_zero_of_half_power N hh one_pos fun ζ hζ => by
      rw [← hNG ζ hζ.1.ne', show ζ ^ N * B ζ - ζ ^ N * R ζ = ζ ^ N * (B ζ - R ζ) by ring,
        hK ζ hζ.1, rpow_half_mul_pow hζ.1]
    intro ζ hζ
    have := hK ζ hζ; rw [hK0, zero_mul] at this; linarith
  -- negative side
  have hneg : ∀ ζ, ζ < 0 → B ζ = R ζ := by
    set E : ℝ → ℝ := fun ζ => √(-ζ) * (B ζ - R ζ)
    have hE : ∀ ζ ∈ Iio (0 : ℝ), HasDerivAt E 0 ζ := fun ζ hζ => by
      have hζ' : ζ < 0 := hζ
      have hs := Real.sqrt_pos.2 (neg_pos.2 hζ')
      have hsq := ((Real.hasDerivAt_sqrt (neg_pos.2 hζ').ne').comp ζ (hasDerivAt_neg ζ))
      have := hsq.mul ((hB ζ hζ'.ne).sub (hRd ζ))
      refine this.congr_deriv ?_
      have h1 := hode ζ hζ'.ne
      have h2 := hRode ζ
      have hss : √(-ζ) * √(-ζ) = -ζ := Real.mul_self_sqrt (neg_pos.2 hζ').le
      have key : (2 * √(-ζ)) * (1 / (2 * √(-ζ)) * -1 * (B ζ - R ζ) +
          √(-ζ) * (B' ζ - deriv R ζ)) = 0 := by
        rw [mul_add, show 2 * √(-ζ) * (1 / (2 * √(-ζ)) * -1 * (B ζ - R ζ)) =
          (2 * √(-ζ) * (1 / (2 * √(-ζ)))) * -1 * (B ζ - R ζ) by ring,
          mul_one_div_cancel (by positivity)]
        linear_combination -(h1 - h2) + 2 * (B' ζ - deriv R ζ) * hss
      simp only [Function.comp_apply]
      exact (mul_eq_zero.1 key).resolve_left (by positivity)
    set K := E (-1)
    have hK : ∀ ζ, ζ < 0 → B ζ - R ζ = K * (-ζ) ^ (-(1 / 2) : ℝ) := fun ζ hζ => by
      have := eq_of_hasDerivAt_zero ordConnected_Iio hE (show ζ ∈ Iio (0 : ℝ) from hζ)
        (show (-1 : ℝ) ∈ Iio 0 by norm_num)
      have hs := Real.sqrt_pos.2 (neg_pos.2 hζ)
      rw [Real.rpow_neg (neg_pos.2 hζ).le, ← Real.sqrt_eq_rpow, show K = E ζ from this.symm]
      simp only [E]; field_simp
    have hh' : ContDiff ℝ ∞ fun t => (-1) ^ N * (G (-t) - (-t) ^ N * R (-t)) :=
      contDiff_const.mul (hh.comp contDiff_neg)
    have hK0 : K = 0 := eq_zero_of_half_power N hh' one_pos fun t ht => by
      have ht0 := ht.1
      rw [← hNG (-t) (by linarith), show (-t) ^ N * B (-t) - (-t) ^ N * R (-t) =
        (-t) ^ N * (B (-t) - R (-t)) by ring, hK (-t) (by linarith), neg_neg,
        ← rpow_half_mul_pow ht0, ← mul_assoc, ← mul_pow, show (-1 : ℝ) * -t = t by ring]
    intro ζ hζ
    have := hK ζ hζ; rw [hK0, zero_mul] at this; linarith
  intro ζ hζ
  rcases lt_or_gt_of_ne hζ with h | h
  · exact hneg ζ h
  · exact hpos ζ h

/-- **A function with `C^∞` derivative, of the form `ζ^{−N}·(C^∞)`, extends to a `C^∞` function.** -/
theorem exists_smooth_of_deriv {A h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hA : ∀ ζ ≠ 0, HasDerivAt A (h ζ) ζ) {N : ℕ} {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    (hNG : ∀ ζ ≠ 0, ζ ^ N * A ζ = G ζ) :
    ∃ Â : ℝ → ℝ, ContDiff ℝ ∞ Â ∧ ∀ ζ ≠ 0, A ζ = Â ζ := by
  set H : ℝ → ℝ := fun ζ => ∫ t in (0 : ℝ)..ζ, h t
  have hH : ContDiff ℝ ∞ H := contDiff_integral_zero hh
  have hHd : ∀ ζ, HasDerivAt H (h ζ) ζ := hasDerivAt_integral_zero hh.continuous
  have hconst : ∀ {S : Set ℝ}, S.OrdConnected → (∀ ζ ∈ S, ζ ≠ 0) → ∀ {a b}, a ∈ S → b ∈ S →
      A a - H a = A b - H b := fun hS hS0 a b ha hb =>
    eq_of_hasDerivAt_zero hS (D := fun ζ => A ζ - H ζ)
      (fun ζ hζ => ((hA ζ (hS0 ζ hζ)).sub (hHd ζ)).congr_deriv (sub_self _)) ha hb
  set c₁ := A 1 - H 1
  set c₂ := A (-1) - H (-1)
  have h1 : ∀ ζ, 0 < ζ → A ζ = H ζ + c₁ := fun ζ hζ => by
    have := hconst ordConnected_Ioi (fun ζ hζ => (show (0 : ℝ) < ζ from hζ).ne')
      (show ζ ∈ Ioi (0 : ℝ) from hζ) (show (1 : ℝ) ∈ Ioi 0 from one_pos)
    linarith
  have h2 : ∀ ζ, ζ < 0 → A ζ = H ζ + c₂ := fun ζ hζ => by
    have := hconst ordConnected_Iio (fun ζ hζ => (show ζ < (0 : ℝ) from hζ).ne)
      (show ζ ∈ Iio (0 : ℝ) from hζ) (show (-1 : ℝ) ∈ Iio 0 by norm_num)
    linarith
  have hc : c₁ = c₂ := eq_of_jump N (hG.sub ((contDiff_id.pow N).mul hH)) one_pos
    (fun ζ hζ => by simp only [id];
                    rw [← hNG ζ hζ.1.ne', h1 ζ hζ.1]; ring)
    (fun ζ hζ => by simp only [id];
                    rw [← hNG ζ hζ.2.ne, h2 ζ hζ.2]; ring)
  refine ⟨fun ζ => H ζ + c₁, hH.add contDiff_const, fun ζ hζ => ?_⟩
  rcases lt_or_gt_of_ne hζ with h | h
  · rw [h2 ζ h, hc]
  · exact h1 ζ h

/-! ### `ψ` is `C^∞` -/

/-- `16ζ²ψ = 5 + 4q²(ζ − q²)(5q² − ζ)`. -/
noncomputable def unifPsiNum (ζ : ℝ) : ℝ :=
  5 + 4 * unifQ ζ ^ 2 * (ζ - unifQ ζ ^ 2) * (5 * unifQ ζ ^ 2 - ζ)

theorem contDiff_unifPsiNum : ContDiff ℝ ∞ unifPsiNum := by
  unfold unifPsiNum
  have hq := contDiff_unifQ
  fun_prop

theorem ueFun_uePsi16 {ζ : ℝ} (hζ : ζ ≠ 0) :
    ζ ^ 2 * ueFun uePsi16 ζ = unifPsiNum ζ := by
  rw [ueFun_eq hζ]
  simp only [uePsi16, map_add, map_mul, map_sub, map_pow, map_ofNat, map_one]
  simp only [ueEv, ufY, ufP, Ideal.Quotient.lift_mk, MvPolynomial.eval_X]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, unifPsiNum]
  field_simp

theorem unifQ_zero_cube : unifQ 0 ^ 3 = 1 / 2 := by
  have h := unifQ_ode 0
  have hq := unifQ_pos 0
  simp only [zero_mul] at h
  have : unifQ 0 * (1 / 2 - unifQ 0 ^ 3) = 0 := by linear_combination -h
  rcases mul_eq_zero.1 this with h1 | h1
  · linarith
  · linarith

theorem deriv_unifQ_zero : 5 * deriv unifQ 0 = 2 * unifQ 0 ^ 2 := by
  have hq1 := hasDerivAt_unifQ 0
  have hq2 : HasDerivAt (deriv unifQ) (deriv (deriv unifQ) 0) 0 :=
    ((contDiff_unifQ.iterate_deriv 1).differentiable (by simp) 0).hasDerivAt
  have hF : HasDerivAt (fun ζ => ζ * deriv unifQ ζ - (unifQ ζ / 2 + ζ * unifQ ζ ^ 2 - unifQ ζ ^ 4))
      (1 * deriv unifQ 0 + 0 * deriv (deriv unifQ) 0 -
        (deriv unifQ 0 / 2 + (1 * unifQ 0 ^ 2 + 0 * (2 * unifQ 0 * deriv unifQ 0)) -
          4 * unifQ 0 ^ 3 * deriv unifQ 0)) 0 := by
    have := ((hasDerivAt_id 0).mul hq2).sub (((hq1.div_const 2).add ((hasDerivAt_id 0).mul
      (hq1.pow 2))).sub (hq1.pow 4))
    refine this.congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Nat.reduceSub, pow_one, one_mul, zero_mul, Pi.pow_apply]
  have h0 : HasDerivAt (fun ζ => ζ * deriv unifQ ζ - (unifQ ζ / 2 + ζ * unifQ ζ ^ 2 - unifQ ζ ^ 4))
      0 0 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun ζ => by
          show ζ * deriv unifQ ζ - (unifQ ζ / 2 + ζ * unifQ ζ ^ 2 - unifQ ζ ^ 4) = 0
          rw [unifQ_ode ζ]; ring)
  have h := hF.unique h0
  have h3 := unifQ_zero_cube
  linear_combination 2 * h - 8 * deriv unifQ 0 * h3

theorem unifPsiNum_zero : unifPsiNum 0 = 0 := by
  have h3 := unifQ_zero_cube
  simp only [unifPsiNum, zero_sub]
  linear_combination -20 * (unifQ 0 ^ 3 + 1 / 2) * h3

theorem deriv_unifPsiNum_zero : deriv unifPsiNum 0 = 0 := by
  have hq1 := hasDerivAt_unifQ 0
  have hd : HasDerivAt unifPsiNum
      (4 * (2 * unifQ 0 * deriv unifQ 0) * (0 - unifQ 0 ^ 2) * (5 * unifQ 0 ^ 2 - 0) +
        4 * unifQ 0 ^ 2 * (1 - 2 * unifQ 0 * deriv unifQ 0) * (5 * unifQ 0 ^ 2 - 0) +
        4 * unifQ 0 ^ 2 * (0 - unifQ 0 ^ 2) * (5 * (2 * unifQ 0 * deriv unifQ 0) - 1)) 0 := by
    have hq2 := hq1.pow 2
    have := (((hq2.const_mul 4).mul ((hasDerivAt_id 0).sub hq2)).mul
      ((hq2.const_mul 5).sub (hasDerivAt_id 0))).const_add 5
    refine this.congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply, Pi.sub_apply,
      Pi.mul_apply]
    ring
  rw [hd.deriv]
  have h3 := unifQ_zero_cube
  have h5 := deriv_unifQ_zero
  linear_combination (-24 * unifQ 0 ^ 5) * h5 - 48 * unifQ 0 ^ 4 * h3

theorem regPhi_one_zero (h : ℝ → ℝ) : regPhi 1 h 0 = h 0 / 2 := by
  simp only [regPhi, zero_mul, pow_one]
  rw [intervalIntegral.integral_mul_const, integral_id]; ring

/-- **`ψ` is `C^∞` on `ℝ`** (the singular parts of `5/(16ζ²)` and `ζq²(…)` cancel). -/
theorem unifPsi_smooth : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ ∀ ζ ≠ 0, unifPsi ζ = ψ ζ := by
  set N₁ := fun ζ => 2 * regPhi 1 (deriv unifPsiNum) ζ
  have hN₁ : ContDiff ℝ ∞ N₁ := hadamard_smooth contDiff_unifPsiNum
  have e1 := hadamard contDiff_unifPsiNum unifPsiNum_zero
  have hN₁0 : N₁ 0 = 0 := by
    simp only [N₁, regPhi_one_zero, deriv_unifPsiNum_zero]; ring
  set N₂ := fun ζ => 2 * regPhi 1 (deriv N₁) ζ
  have e2 := hadamard hN₁ hN₁0
  refine ⟨fun ζ => N₂ ζ / 16, (hadamard_smooth hN₁).div_const _, fun ζ hζ => ?_⟩
  have h := ueFun_uePsi16 hζ
  have hN1 : N₁ ζ = ζ * N₂ ζ := e2 ζ
  have hP : unifPsiNum ζ = ζ * N₁ ζ := e1 ζ
  have : ueFun uePsi16 ζ = N₂ ζ :=
    mul_left_cancel₀ (pow_ne_zero 2 hζ) (by linear_combination h + hP + ζ * hN1)
  simp only [unifPsi, this]

/-! ### `A_k`, `B_k` are `C^∞` -/

theorem deriv_deriv_eq_ueFun {F : UfQ} {Â : ℝ → ℝ} (hF : ∀ ζ ≠ 0, ueFun F ζ = Â ζ) {ζ : ℝ}
    (hζ : ζ ≠ 0) : deriv (deriv Â) ζ = ueFun (ueD (ueD F)) ζ := by
  have e1 : ∀ t, t ≠ 0 → deriv Â t = ueFun (ueD F) t := fun t ht => by
    have : Â =ᶠ[𝓝 t] ueFun F := by
      filter_upwards [isOpen_ne.mem_nhds ht] with s hs using (hF s hs).symm
    rw [this.deriv_eq, (hasDerivAt_ueFun F ht).deriv]
  have : deriv Â =ᶠ[𝓝 ζ] ueFun (ueD F) := by
    filter_upwards [isOpen_ne.mem_nhds hζ] with t ht using e1 t ht
  rw [this.deriv_eq, (hasDerivAt_ueFun _ hζ).deriv]

theorem unifA_zero_eq {ζ : ℝ} (hζ : ζ ≠ 0) : unifA 0 ζ = 1 := by
  rw [unifA, ueFun_eq hζ]
  simp [ueA, ueSum, debyeUPoly_zero, airyV, airyU]

theorem unifB_smooth_of {k : ℕ} (hA : ∃ Â : ℝ → ℝ, ContDiff ℝ ∞ Â ∧ ∀ ζ ≠ 0, unifA k ζ = Â ζ) :
    ∃ Bh : ℝ → ℝ, ContDiff ℝ ∞ Bh ∧ ∀ ζ ≠ 0, unifB k ζ = Bh ζ := by
  obtain ⟨Â, hÂ, hAe⟩ := hA
  obtain ⟨ψ, hψ, hψe⟩ := unifPsi_smooth
  set g := fun ζ => ψ ζ * Â ζ - deriv (deriv Â) ζ
  have hg : ContDiff ℝ ∞ g := (hψ.mul hÂ).sub (hÂ.iterate_deriv 2)
  obtain ⟨N, G, hG, hNG⟩ := ueFun_mul_pow (ueB k)
  refine ⟨regB g, regB_smooth_univ hg, eq_regB hg (B' := ueFun (ueD (ueB k)))
    (fun ζ hζ => hasDerivAt_ueFun _ hζ) (fun ζ hζ => ?_) hG hNG⟩
  have h := unifAB_rec1 k hζ
  rw [hψe ζ hζ, hAe ζ hζ, ← deriv_deriv_eq_ueFun (fun t ht => hAe t ht) hζ] at h
  exact h

theorem unifA_succ_smooth_of {k : ℕ}
    (hB : ∃ Bh : ℝ → ℝ, ContDiff ℝ ∞ Bh ∧ ∀ ζ ≠ 0, unifB k ζ = Bh ζ) :
    ∃ Â : ℝ → ℝ, ContDiff ℝ ∞ Â ∧ ∀ ζ ≠ 0, unifA (k + 1) ζ = Â ζ := by
  obtain ⟨Bh, hBh, hBe⟩ := hB
  obtain ⟨ψ, hψ, hψe⟩ := unifPsi_smooth
  obtain ⟨N, G, hG, hNG⟩ := ueFun_mul_pow (ueA (k + 1))
  refine exists_smooth_of_deriv (h := fun ζ => (-deriv (deriv Bh) ζ + ψ ζ * Bh ζ) / 2)
    (((hBh.iterate_deriv 2).neg.add (hψ.mul hBh)).div_const _) (fun ζ hζ => ?_) hG hNG
  refine (hasDerivAt_ueFun _ hζ).congr_deriv ?_
  have h := unifAB_rec2 k hζ
  rw [hψe ζ hζ, hBe ζ hζ, ← deriv_deriv_eq_ueFun (fun t ht => hBe t ht) hζ] at h
  linarith

/-- **DLMF §10.20(i)**: `A_k` (10.20.10) is real and `C^∞` on `−∞ < ζ < ∞` (it extends across
`ζ = 0`). -/
theorem unifA_smooth (k : ℕ) :
    ∃ Â : ℝ → ℝ, ContDiff ℝ ∞ Â ∧ ∀ ζ ≠ 0, unifA k ζ = Â ζ := by
  induction k with
  | zero => exact ⟨fun _ => 1, contDiff_const, fun ζ hζ => unifA_zero_eq hζ⟩
  | succ k ih => exact unifA_succ_smooth_of (unifB_smooth_of ih)

/-- **DLMF §10.20(i)**: `B_k` (10.20.11) is real and `C^∞` on `−∞ < ζ < ∞`. -/
theorem unifB_smooth (k : ℕ) :
    ∃ Bh : ℝ → ℝ, ContDiff ℝ ∞ Bh ∧ ∀ ζ ≠ 0, unifB k ζ = Bh ζ :=
  unifB_smooth_of (unifA_smooth k)

end Azurite.DLMF
