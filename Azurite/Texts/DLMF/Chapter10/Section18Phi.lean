/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section18ThetaC

@[expose] public section

/-!
# DLMF 10.18.21: the phase `φ_ν` for large `x`

`φ_ν′ = (1 − ν²/x²)/((πx/2)N_ν²)` has an asymptotic series in `x^{−2}` (from 10.18.19), so
`φ_ν(x) − x` tends to a constant `D_ν` and `φ_ν` has the expansion 10.18.21 (`phase_expansion`,
a generic form of the argument for `θ_ν`). The constant: `ψ = φ_ν − θ_ν` has
`sin ψ = (2/(πx))/(M N) > 0` (the Wronskian) and `ψ → π` at `0+`, so `ψ ∈ (0, π)`; and
`e^{iψ} = (H′/H)/|H′/H| → i` since `H′/H = ν/x − H_{ν+1}/H_ν → i`. So `D_ν = C_ν + π/2`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### A generic phase expansion -/

section engine

variable {f g : ℝ → ℝ} {r : ℕ → ℝ}

/-- The limit of `f(x) − x` for a phase with `f′ = g → 1`. -/
noncomputable def phaseConst (f g : ℝ → ℝ) : ℝ := f 1 - 1 + ∫ t in Ioi 1, (g t - 1)

theorem integrableOn_phase_sub (hgc : ContinuousOn g (Ioi 0)) {C R : ℝ} (hR : 1 ≤ R)
    (hb : ∀ x, R ≤ x → |g x - 1| ≤ C / x ^ 2) :
    IntegrableOn (fun t => g t - 1) (Ioi 1) := by
  have hc : ContinuousOn (fun t => g t - 1) (Ioi 0) := hgc.sub continuousOn_const
  have h1 : IntegrableOn (fun t => g t - 1) (Ioc 1 R) :=
    ((hc.mono fun t (ht : t ∈ Icc 1 R) => show t ∈ Ioi 0 from
      lt_of_lt_of_le one_pos ht.1).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun t => g t - 1) (Ioi R) := by
    refine ((integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num)
      (by linarith : (0 : ℝ) < R)).const_mul |C|).mono'
      ((hc.mono fun t (ht : t ∈ Ioi R) => show t ∈ Ioi 0 from
        lt_of_lt_of_le (by linarith) (le_of_lt ht)).aestronglyMeasurable
        measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t (ht : R < t) => ?_)
    have ht0 : 0 < t := by linarith
    rw [Real.norm_eq_abs, Real.rpow_neg ht0.le, Real.rpow_two, ← div_eq_mul_inv]
    refine (hb t ht.le).trans ?_
    gcongr
    exact le_abs_self _
  rw [← Ioc_union_Ioi_eq_Ioi hR]
  exact h1.union h2

theorem tendsto_phase_sub (hd : ∀ t, 0 < t → HasDerivAt f (g t) t)
    (hgc : ContinuousOn g (Ioi 0)) (hint : IntegrableOn (fun t => g t - 1) (Ioi 1)) :
    Tendsto (fun x => f x - x) atTop (𝓝 (phaseConst f g)) := by
  have h := (intervalIntegral_tendsto_integral_Ioi 1 hint tendsto_id).const_add (f 1 - 1)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hd' : ∀ t ∈ uIcc 1 x, HasDerivAt (fun t => f t - t) (g t - 1) t := by
    intro t ht
    rw [uIcc_of_le hx] at ht
    exact (hd t (by linarith [ht.1])).sub (hasDerivAt_id t)
  have hi : IntervalIntegrable (fun t => g t - 1) volume 1 x :=
    (hgc.sub continuousOn_const |>.mono fun t ht => by
      rw [uIcc_of_le hx] at ht; exact lt_of_lt_of_le one_pos ht.1).intervalIntegrable
  simp only [id]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd' hi]
  ring

/-- **Generic phase expansion**: if `f′ = g ∼ ∑ r_k x^{−2k}` with `r_0 = 1`, then
`f(x) = x + L − ∑_{k<K} r_{k+1}/((2k+1)x^{2k+1}) + O(x^{−2K−1})`, `L = phaseConst f g`. -/
theorem phase_expansion (hr0 : r 0 = 1) (hd : ∀ t, 0 < t → HasDerivAt f (g t) t)
    (hgc : ContinuousOn g (Ioi 0))
    (hg : ∀ K : ℕ, ∃ C R : ℝ, 1 ≤ R ∧ ∀ x, R ≤ x →
      |g x - ∑ k ∈ Finset.range (K + 1), r k / x ^ (2 * k)| ≤ C / x ^ (2 * K + 2)) :
    Tendsto (fun x => f x - x) atTop (𝓝 (phaseConst f g)) ∧
    ∀ K : ℕ, ∃ C R : ℝ, 1 ≤ R ∧ ∀ x, R ≤ x →
      |f x - x - phaseConst f g + ∑ k ∈ Finset.range K,
        r (k + 1) / ((2 * k + 1) * x ^ (2 * k + 1))| ≤ C / x ^ (2 * K + 1) := by
  have hint : IntegrableOn (fun t => g t - 1) (Ioi 1) := by
    obtain ⟨C, R, hR, h⟩ := hg 0
    refine integrableOn_phase_sub hgc hR (C := C) fun x hx => ?_
    have := h x hx
    simpa [hr0] using this
  have hlim0 := tendsto_phase_sub hd hgc hint
  refine ⟨hlim0, fun K => ?_⟩
  obtain ⟨C, R, hR, h⟩ := hg K
  set L := phaseConst f g
  set hf : ℝ → ℝ := fun x => f x - x - L +
    ∑ k ∈ Finset.range K, r (k + 1) / (2 * k + 1) * (x ^ (2 * k + 1))⁻¹
  have hd2 : ∀ t, R ≤ t → HasDerivAt hf
      (g t - ∑ k ∈ Finset.range (K + 1), r k / t ^ (2 * k)) t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have h1 := ((hd t ht0).sub (hasDerivAt_id t)).sub_const L
    have h2 := HasDerivAt.fun_sum (u := Finset.range K) (x := t)
      (A := fun k y => r (k + 1) / (2 * k + 1) * (y ^ (2 * k + 1))⁻¹)
      (fun k _ => ((hasDerivAt_pow (2 * k + 1) t).inv (pow_ne_zero _ ht0.ne')).const_mul _)
    convert h1.add h2 using 1
    · funext y; simp only [hf, Pi.sub_apply, id, Pi.add_apply]
    rw [Finset.sum_range_succ', hr0]
    simp only [id, mul_zero, pow_zero, div_one]
    have hT : ∑ i ∈ Finset.range K, r (i + 1) / (2 * (i : ℝ) + 1) *
        (-(((2 * i + 1 : ℕ) : ℝ) * t ^ (2 * i + 1 - 1)) / (t ^ (2 * i + 1)) ^ 2) =
        -∑ k ∈ Finset.range K, r (k + 1) / t ^ (2 * (k + 1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      rw [show 2 * k + 1 - 1 = 2 * k by omega]
      push_cast
      field_simp
      ring
    rw [hT]
    ring
  have hlim : Tendsto hf atTop (𝓝 0) := by
    have h1 := hlim0.sub_const L
    rw [sub_self] at h1
    have h2 : Tendsto (fun x : ℝ => ∑ k ∈ Finset.range K, r (k + 1) / (2 * k + 1) *
        (x ^ (2 * k + 1))⁻¹) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.range K) (fun k _ =>
        ((tendsto_pow_atTop (show 2 * k + 1 ≠ 0 by omega)).inv_tendsto_atTop).const_mul
          (r (k + 1) / (2 * k + 1)))
      simpa using this
    simpa using h1.add h2
  have hb : ∀ t, R ≤ t → |g t - ∑ k ∈ Finset.range (K + 1), r k / t ^ (2 * k)| ≤
      |C| / t ^ (2 * K + 2) := fun t ht => (h t ht).trans
        (div_le_div_of_nonneg_right (le_abs_self _) (pow_nonneg (by linarith) _))
  have htail := abs_le_of_deriv_tail (m := 2 * K) (by linarith : (0 : ℝ) < R) hd2 hb hlim
  refine ⟨|C| / (2 * K + 1), R, hR, fun x hx => ?_⟩
  have e : f x - x - L + ∑ k ∈ Finset.range K,
      r (k + 1) / ((2 * k + 1) * x ^ (2 * k + 1)) = hf x := by
    simp only [hf]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_mul_eq_div_div, div_eq_mul_inv]
  rw [e]
  refine (htail x hx).trans (le_of_eq ?_)
  push_cast
  field_simp

end engine

/-! ### `φ_ν′` -/

/-- `b_k = e_k/4^k`, the coefficients of `(πx/2)N²` in powers of `x^{−2}`. -/
noncomputable def besselPhiA (ν : ℝ) (k : ℕ) : ℝ := besselN2CoeffR ν k / 4 ^ k

theorem besselPhiA_zero (ν : ℝ) : besselPhiA ν 0 = 1 := by
  simp [besselPhiA, besselN2CoeffR]

/-- The coefficients of `(1 − ν²y)/∑ b_k yᵏ`. -/
noncomputable def besselPhiP (ν : ℝ) : ℕ → ℝ
  | 0 => recipCoeffR (besselPhiA ν) 0
  | k + 1 => recipCoeffR (besselPhiA ν) (k + 1) - ν ^ 2 * recipCoeffR (besselPhiA ν) k

theorem besselPhiP_zero (ν : ℝ) : besselPhiP ν 0 = 1 :=
  recipCoeffR_zero (besselPhiA_zero ν)

/-- `φ_ν′(x) = 2(x² − ν²)/(πx³N_ν(x)²)`. -/
noncomputable def besselPhiDD (ν x : ℝ) : ℝ := 2 * (x ^ 2 - ν ^ 2) / (π * x ^ 3 * besselN ν x ^ 2)

theorem continuousOn_besselPhiDD (ν : ℝ) : ContinuousOn (besselPhiDD ν) (Ioi 0) := by
  refine ((continuousOn_const.mul ((continuousOn_id.pow 2).sub continuousOn_const))).div
    ((continuousOn_const.mul (continuousOn_id.pow 3)).mul ((continuousOn_besselN ν).pow 2))
    fun y hy => ?_
  have := besselN_pos ν hy
  have hy' : (0 : ℝ) < y := hy
  positivity

/-- `(1 − ν²y) ∑_{k≤K} s_k yᵏ − ∑_{k≤K} p_k yᵏ = −ν² s_K y^{K+1}`. -/
theorem besselPhiP_sum (ν : ℝ) {x : ℝ} (hx : x ≠ 0) (K : ℕ) :
    (1 - ν ^ 2 / x ^ 2) * ∑ k ∈ Finset.range (K + 1), recipCoeffR (besselPhiA ν) k / x ^ (2 * k) -
      ∑ k ∈ Finset.range (K + 1), besselPhiP ν k / x ^ (2 * k) =
        -(ν ^ 2 * recipCoeffR (besselPhiA ν) K / x ^ (2 * K + 2)) := by
  induction K with
  | zero => simp [besselPhiP]; field_simp; ring
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ _ (K + 1), mul_add,
      show ∀ a b c d : ℝ, a + b - (c + d) = (a - c) + (b - d) by intros; ring, ih, besselPhiP]
    rw [show 2 * (K + 1) + 2 = 2 * (K + 1) + 2 by rfl, show 2 * (K + 1) = 2 * K + 2 by ring,
      pow_add x (2 * K + 2) 2]
    field_simp
    ring

/-- `φ_ν′ ∼ ∑ p_k x^{−2k}`, all real `ν`. -/
theorem besselPhiDD_asymp (ν : ℝ) (K : ℕ) : ∃ C R : ℝ, 1 ≤ R ∧ ∀ x, R ≤ x →
    |besselPhiDD ν x - ∑ k ∈ Finset.range (K + 1), besselPhiP ν k / x ^ (2 * k)| ≤
      C / x ^ (2 * K + 2) := by
  obtain ⟨C, R, hR, h⟩ := dlmf_10_18_19 ν K
  have hπ := Real.pi_pos
  have hf : ∀ x, R ≤ x → |π / 2 * x * besselN ν x ^ 2 -
      ∑ k ∈ Finset.range (K + 1), besselPhiA ν k / x ^ (2 * k)| ≤ π / 2 * |C| / x ^ (2 * K + 2) := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have e : ∑ k ∈ Finset.range (K + 1), besselPhiA ν k / x ^ (2 * k) =
        ∑ k ∈ Finset.range (K + 1), besselN2CoeffR ν k / (2 * x) ^ (2 * k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [besselPhiA, mul_pow, pow_mul, pow_mul]
      norm_num
      field_simp
    rw [e, show π / 2 * x * besselN ν x ^ 2 - ∑ k ∈ Finset.range (K + 1),
        besselN2CoeffR ν k / (2 * x) ^ (2 * k) = π / 2 * x * (besselN ν x ^ 2 - 2 / (π * x) *
          ∑ k ∈ Finset.range (K + 1), besselN2CoeffR ν k / (2 * x) ^ (2 * k)) by field_simp,
      abs_mul, abs_of_pos (by positivity : 0 < π / 2 * x)]
    calc π / 2 * x * |_| ≤ π / 2 * x * (|C| / x ^ (2 * K + 3)) := by
          gcongr; exact (h x hx).trans (by gcongr; exact le_abs_self _)
      _ = _ := by rw [show 2 * K + 3 = 2 * K + 2 + 1 by ring, pow_succ]; field_simp
  obtain ⟨C', R', hR', h'⟩ := recip_asymp (besselPhiA_zero ν) K hR hf
  set s := recipCoeffR (besselPhiA ν)
  refine ⟨(1 + ν ^ 2) * |C'| + ν ^ 2 * |s K|, R', hR', fun x hx => ?_⟩
  have hx1 : 1 ≤ x := hR'.trans hx
  have hx0 : 0 < x := by linarith
  have hN := (besselN_pos ν hx0).ne'
  have hq : besselPhiDD ν x = (1 - ν ^ 2 / x ^ 2) * (1 / (π / 2 * x * besselN ν x ^ 2)) := by
    simp only [besselPhiDD]; field_simp
  have hid := besselPhiP_sum ν hx0.ne' K
  have e : besselPhiDD ν x - ∑ k ∈ Finset.range (K + 1), besselPhiP ν k / x ^ (2 * k) =
      (1 - ν ^ 2 / x ^ 2) * (1 / (π / 2 * x * besselN ν x ^ 2) -
        ∑ k ∈ Finset.range (K + 1), s k / x ^ (2 * k)) -
        ν ^ 2 * s K / x ^ (2 * K + 2) := by
    rw [hq]; linear_combination hid
  rw [e]
  have hy : |1 - ν ^ 2 / x ^ 2| ≤ 1 + ν ^ 2 := by
    have h1 : ν ^ 2 / x ^ 2 ≤ ν ^ 2 := div_le_self (sq_nonneg ν) (by nlinarith)
    have h2 : 0 ≤ ν ^ 2 / x ^ 2 := by positivity
    rw [abs_le]; constructor <;> linarith
  calc _ ≤ |(1 - ν ^ 2 / x ^ 2) * (1 / (π / 2 * x * besselN ν x ^ 2) -
        ∑ k ∈ Finset.range (K + 1), s k / x ^ (2 * k))| + |ν ^ 2 * s K / x ^ (2 * K + 2)| :=
        abs_sub _ _
    _ ≤ (1 + ν ^ 2) * (|C'| / x ^ (2 * K + 2)) + ν ^ 2 * |s K| / x ^ (2 * K + 2) := by
        have h2 : |ν ^ 2 * s K / x ^ (2 * K + 2)| = ν ^ 2 * |s K| / x ^ (2 * K + 2) := by
          rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg ν), abs_of_pos (pow_pos hx0 _)]
        rw [h2, abs_mul]
        gcongr
        exact (h' x hx).trans (by gcongr; exact le_abs_self _)
    _ = _ := by ring

/-! ### The constant: `φ_ν − θ_ν → π/2` -/

/-- `√(πx/2) e^{−iω} H⁽¹⁾_ν(x) → 1` for real `ν`. -/
theorem tendsto_hankNorm1 (ν : ℝ) : Tendsto (fun x : ℝ => hankNorm1 ν x) atTop (𝓝 1) := by
  obtain ⟨C1, R1, hR1, h1⟩ := hankNorm1_real_expansion ν 1
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
    norm_nonneg _) ?_ ((tendsto_const_nhds (x := C1)).div_atTop tendsto_id))
  filter_upwards [eventually_ge_atTop R1] with x hx
  have := h1 x hx
  simpa [hankelA_zero] using this

/-- `H_ν N1_{ν+1} = i H_{ν+1} N1_ν`, since `ω_{ν+1} = ω_ν − π/2`. -/
theorem hankelH1_mul_hankNorm1_succ (ν x : ℝ) :
    hankelH1 ν x * hankNorm1 ((ν + 1 : ℝ) : ℂ) x =
      I * (hankelH1 ((ν + 1 : ℝ) : ℂ) x * hankNorm1 ν x) := by
  have e : -(I * hankelOmega ((ν + 1 : ℝ) : ℂ) (x : ℂ)) =
      -(I * hankelOmega (ν : ℂ) (x : ℂ)) + ((π / 2 : ℝ) : ℂ) * I := by
    simp only [hankelOmega]; push_cast; ring
  simp only [hankNorm1]
  rw [e, Complex.exp_add, cexp_ofReal_pi_div_two_mul_I]
  ring

/-- `H⁽¹⁾_ν′(x)/H⁽¹⁾_ν(x) → i` as `x → ∞`. -/
theorem tendsto_deriv_div_hankelH1 (ν : ℝ) :
    Tendsto (fun x : ℝ => deriv (hankelH1 ν) x / hankelH1 ν x) atTop (𝓝 I) := by
  have h0 := tendsto_hankNorm1 ν
  have h1 := tendsto_hankNorm1 (ν + 1)
  have hq : Tendsto (fun x : ℝ => (ν : ℂ) / x + I * (hankNorm1 ((ν + 1 : ℝ) : ℂ) x /
      hankNorm1 ν x)) atTop (𝓝 (0 + I * (1 / 1))) := by
    refine Tendsto.add ?_ ((h1.div h0 one_ne_zero).const_mul I)
    have : Tendsto (fun x : ℝ => ((ν / x : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp
        ((tendsto_const_nhds (x := ν)).div_atTop tendsto_id)
    simpa using this
  rw [div_one, mul_one, zero_add] at hq
  refine hq.congr' ?_
  filter_upwards [eventually_gt_atTop 0, h0.eventually_ne one_ne_zero] with x hx hN
  have hH := hankelH1_ofReal_ne_zero ν hx
  have hrel := hankelH1_mul_hankNorm1_succ ν x
  rw [deriv_hankelH1_rec (ν : ℂ) (ofReal_mem_slitPlane_pos hx)]
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  push_cast at hrel ⊢
  field_simp
  linear_combination (I * x) * hrel + (hankNorm1 (ν : ℂ) x * x * hankelH1 ((ν : ℂ) + 1) x) * I_sq

/-- `e^{i(φ − θ)} = (H′/H)/|H′/H|`. -/
theorem cexp_phi_sub_theta {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : 0 < x) :
    cexp (((besselPhiD ν x - besselTheta ν x : ℝ) : ℂ) * I) =
      (deriv (hankelH1 ν) x / hankelH1 ν x) /
        ((‖deriv (hankelH1 ν) x / hankelH1 ν x‖ : ℝ) : ℂ) := by
  have hM := besselM_pos ν hx
  have hN := besselN_pos ν hx
  rw [← dlmf_10_18_1 hν hx, ← dlmf_10_18_2 hν hx]
  have hn : ‖(besselN ν x : ℂ) * cexp (besselPhiD ν x * I) /
      ((besselM ν x : ℂ) * cexp (besselTheta ν x * I))‖ = besselN ν x / besselM ν x := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hM.le, Real.norm_of_nonneg hN.le, mul_one, mul_one]
  rw [hn, show (besselPhiD ν x : ℂ) * I = (besselTheta ν x : ℂ) * I +
      ((besselPhiD ν x - besselTheta ν x : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_add]
  have hM' : (besselM ν x : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hN' : (besselN ν x : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have he : cexp ((besselTheta ν x : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
  push_cast
  field_simp

/-- `0 < φ_ν(x) − θ_ν(x) < π` for `ν ≥ 0`, `x > 0`. -/
theorem besselPhiD_sub_mem {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : 0 < x) :
    besselPhiD ν x - besselTheta ν x ∈ Ioo 0 π := by
  set ψ := fun t => besselPhiD ν t - besselTheta ν t
  have hπ := Real.pi_pos
  have hφc : ContinuousOn (besselPhiD ν) (Ioi 0) := fun t ht =>
    (hasDerivAt_besselPhiD hν ht).continuousAt.continuousWithinAt
  have hc : ContinuousOn ψ (Ioi 0) := hφc.sub (continuousOn_besselTheta ν hν)
  have hsin : ∀ t, 0 < t → 0 < Real.sin (ψ t) := fun t ht => by
    have h := dlmf_10_18_12 hν ht
    have hM := besselM_pos ν ht
    have hN := besselN_pos ν ht
    have : 0 < besselM ν t * besselN ν t * Real.sin (ψ t) := by rw [h]; positivity
    exact pos_of_mul_pos_right this (by positivity)
  have hlim : Tendsto ψ (𝓝[>] 0) (𝓝 (π / 2 - -(π / 2))) :=
    (dlmf_10_18_3 hν).2.sub (dlmf_10_18_3 hν).1
  rw [show π / 2 - -(π / 2) = π by ring] at hlim
  obtain ⟨s, hs, hsx⟩ : ∃ s, (π / 2 < ψ s ∧ ψ s < 3 * π / 2) ∧ 0 < s ∧ s < x := by
    have h1 := hlim.eventually (Ioo_mem_nhds (show π / 2 < π by linarith)
      (show π < 3 * π / 2 by linarith))
    obtain ⟨s, hs⟩ := (h1.and (Ioo_mem_nhdsGT hx)).exists
    exact ⟨s, hs.1, hs.2⟩
  have hsπ : ψ s < π := by
    by_contra h
    push Not at h
    have : 0 ≤ Real.sin (ψ s - π) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at this
    linarith [hsin s hsx.1]
  have hsub : uIcc s x ⊆ Ioi 0 := fun t ht => by
    rw [uIcc_of_le hsx.2.le] at ht; exact lt_of_lt_of_le hsx.1 ht.1
  have hcs := hc.mono hsub
  have hne : ∀ t ∈ uIcc s x, ψ t ≠ 0 ∧ ψ t ≠ π := fun t ht => by
    have := hsin t (hsub ht)
    constructor <;> intro h <;> rw [h] at this <;> simp at this
  by_contra hout
  simp only [mem_Ioo, not_and_or, not_lt] at hout
  rcases hout with h | h
  · obtain ⟨t, ht, hft⟩ := intermediate_value_uIcc hcs
      (show (0 : ℝ) ∈ uIcc (ψ s) (ψ x) by rw [mem_uIcc]; right; constructor <;> linarith)
    exact (hne t ht).1 hft
  · obtain ⟨t, ht, hft⟩ := intermediate_value_uIcc hcs
      (show π ∈ uIcc (ψ s) (ψ x) by rw [mem_uIcc]; left; constructor <;> linarith)
    exact (hne t ht).2 hft

/-- `D_ν = lim (φ_ν(x) − x)`. -/
noncomputable def besselPhiC (ν : ℝ) : ℝ := phaseConst (besselPhiD ν) (besselPhiDD ν)

theorem besselPhiD_expansion {ν : ℝ} (hν : 0 ≤ ν) :
    Tendsto (fun x => besselPhiD ν x - x) atTop (𝓝 (besselPhiC ν)) ∧
    ∀ K : ℕ, ∃ C R : ℝ, 1 ≤ R ∧ ∀ x, R ≤ x →
      |besselPhiD ν x - x - besselPhiC ν + ∑ k ∈ Finset.range K,
        besselPhiP ν (k + 1) / ((2 * k + 1) * x ^ (2 * k + 1))| ≤ C / x ^ (2 * K + 1) :=
  phase_expansion (besselPhiP_zero ν) (fun _ ht => hasDerivAt_besselPhiD hν ht)
    (continuousOn_besselPhiDD ν) (besselPhiDD_asymp ν)

/-- **`D_ν = C_ν + π/2 = −(ν/2 − 1/4)π`** for `ν ≥ 0`. -/
theorem besselPhiC_eq {ν : ℝ} (hν : 0 ≤ ν) : besselPhiC ν = -((ν / 2 - 1 / 4) * π) := by
  have hπ := Real.pi_pos
  set Δ := besselPhiC ν - besselThetaC ν
  have hψ : Tendsto (fun x => besselPhiD ν x - besselTheta ν x) atTop (𝓝 Δ) :=
    ((besselPhiD_expansion hν).1.sub (tendsto_besselTheta_sub hν)).congr fun x => by ring
  have hΔ : Δ ∈ Icc 0 π := isClosed_Icc.mem_of_tendsto hψ <| by
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact Ioo_subset_Icc_self (besselPhiD_sub_mem hν hx)
  have h1 : Tendsto (fun x => cexp (((besselPhiD ν x - besselTheta ν x : ℝ) : ℂ) * I)) atTop
      (𝓝 (cexp ((Δ : ℂ) * I))) :=
    ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).tendsto
      _).comp hψ
  have h2 : Tendsto (fun x => cexp (((besselPhiD ν x - besselTheta ν x : ℝ) : ℂ) * I)) atTop
      (𝓝 I) := by
    have hq := tendsto_deriv_div_hankelH1 ν
    have hn := (Complex.continuous_ofReal.comp continuous_norm).tendsto _ |>.comp hq
    have := hq.div hn (by simp)
    simp only [Function.comp_def, Complex.norm_I, Complex.ofReal_one, div_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact (cexp_phi_sub_theta hν hx).symm
  have heq := tendsto_nhds_unique h1 h2
  have hcos : Real.cos Δ = 0 := by
    have := congrArg Complex.re heq
    rwa [Complex.exp_ofReal_mul_I_re, Complex.I_re] at this
  have hΔ2 : Δ = π / 2 := Real.injOn_cos hΔ ⟨by linarith, by linarith⟩ (by
    rw [hcos, Real.cos_pi_div_two])
  have := besselThetaC_eq hν
  simp only [Δ] at hΔ2
  linarith

/-- DLMF's coefficient of `x^{−(2k+1)}` in 10.18.21: `−p_{k+1}/(2k+1)`. -/
noncomputable def besselPhiCoeff (ν : ℝ) (k : ℕ) : ℝ := -(besselPhiP ν (k + 1) / (2 * k + 1))

/-- **DLMF 10.18.21**: for `ν ≥ 0`,
`φ_ν(x) = x − (ν/2 − 1/4)π + ∑_{k<K} u_k/x^{2k+1} + O(x^{−2K−1})`, `u_k = besselPhiCoeff ν k`. -/
theorem dlmf_10_18_21 {ν : ℝ} (hν : 0 ≤ ν) (K : ℕ) : ∃ C R : ℝ, 1 ≤ R ∧ ∀ x, R ≤ x →
    |besselPhiD ν x - (x - (ν / 2 - 1 / 4) * π +
      ∑ k ∈ Finset.range K, besselPhiCoeff ν k / x ^ (2 * k + 1))| ≤ C / x ^ (2 * K + 1) := by
  obtain ⟨C, R, hR, h⟩ := (besselPhiD_expansion hν).2 K
  refine ⟨C, R, hR, fun x hx => ?_⟩
  refine le_of_eq_of_le ?_ (h x hx)
  congr 1
  rw [besselPhiC_eq hν]
  simp only [besselPhiCoeff, Finset.sum_neg_distrib, neg_div]
  have : ∀ k ∈ Finset.range K, besselPhiP ν (k + 1) / (2 * (k : ℝ) + 1) /
      x ^ (2 * k + 1) = besselPhiP ν (k + 1) / ((2 * k + 1) * x ^ (2 * k + 1)) :=
    fun k _ => by rw [div_div]
  rw [Finset.sum_congr rfl this]
  ring

/-- The printed coefficients of 10.18.21: with `μ = 4ν²`, `(μ + 3)/(2·4)`,
`(μ² + 46μ − 63)/(6·4³)`, `(μ³ + 185μ² − 2053μ + 1899)/(5·4⁵)`. -/
theorem dlmf_10_18_21_coeffs (ν : ℝ) :
    let μ := 4 * ν ^ 2
    besselPhiCoeff ν 0 = (μ + 3) / (2 * 4) ∧
      besselPhiCoeff ν 1 = (μ ^ 2 + 46 * μ - 63) / (6 * 4 ^ 3) ∧
      besselPhiCoeff ν 2 = (μ ^ 3 + 185 * μ ^ 2 - 2053 * μ + 1899) / (5 * 4 ^ 5) := by
  intro μ
  set b := besselPhiA ν
  set r := recipCoeffR b
  have hb0 : b 0 = 1 := besselPhiA_zero ν
  have hr0 : r 0 = 1 := recipCoeffR_zero hb0
  have hb1 : b 1 = (3 - μ) / 8 := by
    simp [b, besselPhiA, besselN2CoeffR, besselM2CoeffR, μ]; ring
  have hb2 : b 2 = (-μ ^ 2 + 46 * μ - 45) / 128 := by
    simp [b, besselPhiA, besselN2CoeffR, besselM2CoeffR, Finset.prod_range_succ, μ]; ring
  have hb3 : b 3 = (-μ ^ 3 + 185 * μ ^ 2 - 1759 * μ + 1575) / 1024 := by
    simp [b, besselPhiA, besselN2CoeffR, besselM2CoeffR, Finset.prod_range_succ, μ]; ring
  have conv : ∀ s, 0 < s → ∑ k ∈ Finset.range (s + 1), b k * r (s - k) = 0 := fun s hs => by
    have := recipCoeffR_conv hb0 s
    rwa [if_neg (by omega)] at this
  have e1 := conv 1 one_pos
  have e2 := conv 2 two_pos
  have e3 := conv 3 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_self,
    Nat.sub_zero] at e1 e2 e3
  norm_num at e1 e2 e3
  rw [hb0, hr0, hb1] at e1
  have hr1 : r 1 = (μ - 3) / 8 := by linear_combination e1
  rw [hb0, hr0, hb1, hb2, hr1] at e2
  have hr2 : r 2 = (3 * μ ^ 2 - 58 * μ + 63) / 128 := by linear_combination e2
  rw [hb0, hr0, hb1, hb2, hb3, hr1, hr2] at e3
  have hr3 : r 3 = (5 * μ ^ 3 - 301 * μ ^ 2 + 2179 * μ - 1899) / 1024 := by
    linear_combination e3
  have hν2 : ν ^ 2 = μ / 4 := by simp only [μ]; ring
  refine ⟨?_, ?_, ?_⟩
  · show -((r 1 - ν ^ 2 * r 0) / (2 * ((0 : ℕ) : ℝ) + 1)) = _
    rw [hr1, hr0, hν2]; push_cast; ring
  · show -((r 2 - ν ^ 2 * r 1) / (2 * ((1 : ℕ) : ℝ) + 1)) = _
    rw [hr2, hr1, hν2]; push_cast; ring
  · show -((r 3 - ν ^ 2 * r 2) / (2 * ((2 : ℕ) : ℝ) + 1)) = _
    rw [hr3, hr2, hν2]; push_cast; ring

end Azurite.DLMF
