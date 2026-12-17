/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section8Asym

@[expose] public section

/-!
# DLMF 9.8.21: the expansion of `N²`

  `N²(x) ∼ ((−x)^{1/2}/π) ∑_k a_k (1 + 6k)/(1 − 6k) x^{−3k}`,  `x → −∞`,

with the remainder after `n ≥ 1` terms bounded by the next term and of its sign
(`dlmf_9_8_21`).

`N² = ½(M²)″ − xM²` and one integration by parts (`airyN_sq_integral`) give, for `x < 0`,

  `π^{3/2} N²(x) = π^{1/2}(−x)^{1/2} + ∫_0^∞ e^{xt} t^{−3/2} h(t³/12) dt`,
  `h(s) = ½(1 − e^{−s}) + 3s e^{−s} = ∑_{k ≥ 1} (−1)^{k+1}(3k + ½) s^k/k!`,

and the remainder of `h` after the terms `k < n` is `3sR_{n−1}(s) − ½R_n(s)`, of sign
`(−1)^{n+1}` and at most `(3n + ½)sⁿ/n!` (`expRem_bounds`).
-/

open Filter Topology Set MeasureTheory Finset
open scoped Real Nat

namespace Azurite.DLMF

/-- `h(s) = ½(1 − e^{−s}) + 3s e^{−s}`. -/
noncomputable def airyNH (s : ℝ) : ℝ := 1 / 2 * (1 - Real.exp (-s)) + 3 * s * Real.exp (-s)

/-- `t^{−3/2}(t³/12)^k = t^{3k−1/2−1}/12^k`. -/
theorem rpow_neg_three_halves_mul_cube_pow {t : ℝ} (ht : 0 < t) (k : ℕ) :
    t ^ (-3 / 2 : ℝ) * (t ^ 3 / 12) ^ k = t ^ ((3 * k : ℝ) - 1 / 2 - 1) / 12 ^ k := by
  rw [div_pow, ← pow_mul, mul_div_assoc', ← Real.rpow_natCast t (3 * k), ← Real.rpow_add ht]
  congr 2; push_cast; ring

theorem one_sub_exp_neg_le {s : ℝ} : 1 - Real.exp (-s) ≤ s := by
  linarith [Real.add_one_le_exp (-s)]

theorem one_sub_exp_neg_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ 1 - Real.exp (-s) := by
  linarith [Real.exp_le_one_iff.2 (by linarith : -s ≤ 0)]

/-! ### The integral for `N²` -/

theorem continuousOn_rpow_mul {p : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    ContinuousOn (fun t : ℝ => t ^ p * f t) (Ioi 0) :=
  (continuousOn_id.rpow_const fun _ ht => Or.inl (ne_of_gt ht)).mul hf.continuousOn

/-- An integrand bounded by `C t^p e^{xt}` (`p > −1`, `x < 0`) and continuous on `t > 0` is
integrable there. -/
theorem integrableOn_of_le_rpow_exp {f : ℝ → ℝ} {p x C : ℝ} (hp : -1 < p) (hx : x < 0)
    (hc : ContinuousOn f (Ioi 0)) (hle : ∀ t, 0 < t → |f t| ≤ C * (t ^ p * Real.exp (x * t))) :
    IntegrableOn f (Ioi 0) :=
  ((integrableOn_rpow_mul_exp_mul hp hx).const_mul C).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
      rw [Real.norm_eq_abs]; exact hle t ht)

/-- `t^a tⁿ = t^b` when `a + n = b`. -/
theorem rpow_mul_pow_eq {t : ℝ} (ht : 0 < t) {a b : ℝ} {n : ℕ} (h : a + n = b) :
    t ^ a * t ^ n = t ^ b := by
  rw [← Real.rpow_natCast, ← Real.rpow_add ht, h]

/-- **The `N²` integral**: `π^{3/2} N² = π^{1/2} |x|^{1/2} + ∫_0^∞ e^{xt} t^{−3/2} h(t³/12) dt`. -/
theorem airyN_sq_integral {x : ℝ} (hx : x < 0) :
    π * Real.sqrt π * airyN x ^ 2 = Real.sqrt π * Real.sqrt (-x) +
      ∫ t in Ioi (0 : ℝ), Real.exp (x * t) * (t ^ (-3 / 2 : ℝ) * airyNH (t ^ 3 / 12)) := by
  have hy : 0 < -x := by linarith
  set E : ℝ → ℝ := fun t => Real.exp (-(t ^ 3 / 12)) with hE
  have hEc : Continuous E := by simp only [hE]; fun_prop
  have hE1 : ∀ t, 0 ≤ t → 0 ≤ 1 - E t ∧ 1 - E t ≤ t ^ 3 / 12 ∧ E t ≤ 1 := fun t ht =>
    ⟨one_sub_exp_neg_nonneg (by positivity), one_sub_exp_neg_le,
      Real.exp_le_one_iff.2 (by have := pow_nonneg ht 3; linarith)⟩
  have hEp : ∀ t, 0 < E t := fun t => Real.exp_pos _
  have hexl : ∀ t, 0 ≤ t → Real.exp (x * t) ≤ 1 := fun t ht =>
    Real.exp_le_one_iff.2 (by nlinarith)
  -- the integrands
  set g : ℝ → ℝ := fun t => t ^ (-1 / 2 : ℝ) * (1 - E t) with hg
  set g' : ℝ → ℝ := fun t => -(1 / 2) * (t ^ (-3 / 2 : ℝ) * (1 - E t)) +
    1 / 4 * (t ^ (3 / 2 : ℝ) * E t) with hg'
  set F : ℝ → ℝ := fun t => -(g t * Real.exp (x * t)) with hF
  set F' : ℝ → ℝ := fun t => -(g' t * Real.exp (x * t)) + -x * (g t * Real.exp (x * t)) with hF'
  have hgd : ∀ t, 0 < t → HasDerivAt g (g' t) t := fun t ht => by
    have h1 : HasDerivAt (fun t : ℝ => t ^ (-1 / 2 : ℝ)) (-1 / 2 * t ^ (-3 / 2 : ℝ)) t := by
      have := Real.hasDerivAt_rpow_const (x := t) (p := -1 / 2) (Or.inl ht.ne')
      rwa [show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num] at this
    have h2 : HasDerivAt (fun t => 1 - E t) (E t * (t ^ 2 / 4)) t := by
      have h : HasDerivAt (fun t : ℝ => -(t ^ 3 / 12)) (-((3 : ℕ) * t ^ (3 - 1) / 12)) t :=
        ((hasDerivAt_pow 3 t).div_const 12).neg
      have := (h.exp).const_sub 1
      refine this.congr_deriv ?_
      simp only [hE]; norm_num; ring
    refine (h1.mul h2).congr_deriv ?_
    simp only [hg']
    rw [show t ^ (-1 / 2 : ℝ) * (E t * (t ^ 2 / 4)) = 1 / 4 * ((t ^ (-1 / 2 : ℝ) * t ^ 2) * E t) by
      ring, rpow_mul_pow_eq ht (by norm_num : (-1 / 2 : ℝ) + ((2 : ℕ) : ℝ) = 3 / 2)]
    ring
  have hFd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (F' t) t := fun t ht => by
    have h := ((hgd t ht).mul ((hasDerivAt_id t).const_mul x).exp).neg
    refine h.congr_deriv ?_
    simp only [hF', id]; ring
  -- continuity on `t > 0`
  have hgc : ContinuousOn g (Ioi 0) := continuousOn_rpow_mul (continuous_const.sub hEc)
  have hK1c : ContinuousOn (fun t => t ^ (-3 / 2 : ℝ) * (1 - E t) * Real.exp (x * t)) (Ioi 0) :=
    (continuousOn_rpow_mul (continuous_const.sub hEc)).mul (by fun_prop)
  have hJc : ContinuousOn (fun t => t ^ (3 / 2 : ℝ) * E t * Real.exp (x * t)) (Ioi 0) :=
    (continuousOn_rpow_mul hEc).mul (by fun_prop)
  -- integrability
  have hA : IntegrableOn (fun t => g t * Real.exp (x * t)) (Ioi 0) :=
    integrableOn_of_le_rpow_exp (p := -1 / 2) (C := 1) (by norm_num) hx
      (hgc.mul (by fun_prop)) fun t ht => by
        obtain ⟨h0, -, -⟩ := hE1 t ht.le
        have h1 : 1 - E t ≤ 1 := by linarith [hEp t]
        simp only [hg]
        rw [abs_of_nonneg (by positivity)]
        have : t ^ (-1 / 2 : ℝ) * (1 - E t) ≤ t ^ (-1 / 2 : ℝ) :=
          mul_le_of_le_one_right (by positivity) h1
        nlinarith [Real.exp_pos (x * t)]
  have hK1 : IntegrableOn (fun t => t ^ (-3 / 2 : ℝ) * (1 - E t) * Real.exp (x * t)) (Ioi 0) :=
    integrableOn_of_le_rpow_exp (p := 3 / 2) (C := 1 / 12) (by norm_num) hx hK1c fun t ht => by
      obtain ⟨h0, h1, -⟩ := hE1 t ht.le
      rw [abs_of_nonneg (by positivity)]
      have : t ^ (-3 / 2 : ℝ) * (1 - E t) ≤ 1 / 12 * t ^ (3 / 2 : ℝ) := by
        calc t ^ (-3 / 2 : ℝ) * (1 - E t) ≤ t ^ (-3 / 2 : ℝ) * (t ^ 3 / 12) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 1 / 12 * t ^ (3 / 2 : ℝ) := by
              rw [← rpow_mul_pow_eq ht (by norm_num : (-3 / 2 : ℝ) + ((3 : ℕ) : ℝ) = 3 / 2)]
              ring
      nlinarith [Real.exp_pos (x * t)]
  have hJ : IntegrableOn (fun t => t ^ (3 / 2 : ℝ) * E t * Real.exp (x * t)) (Ioi 0) :=
    integrableOn_of_le_rpow_exp (p := 3 / 2) (C := 1) (by norm_num) hx hJc fun t ht => by
      obtain ⟨-, -, h2⟩ := hE1 t ht.le
      rw [abs_of_nonneg (by have := hEp t; positivity)]
      have : t ^ (3 / 2 : ℝ) * E t ≤ t ^ (3 / 2 : ℝ) := mul_le_of_le_one_right (by positivity) h2
      nlinarith [Real.exp_pos (x * t)]
  have hg'e : ∀ t, g' t * Real.exp (x * t) = -(1 / 2) * (t ^ (-3 / 2 : ℝ) * (1 - E t) *
      Real.exp (x * t)) + 1 / 4 * (t ^ (3 / 2 : ℝ) * E t * Real.exp (x * t)) := fun t => by
    simp only [hg']; ring
  have hB : IntegrableOn (fun t => g' t * Real.exp (x * t)) (Ioi 0) := by
    simp only [hg'e]
    exact (hK1.const_mul _).add (hJ.const_mul _)
  have hF'i : IntegrableOn F' (Ioi 0) := by
    simp only [hF']
    exact hB.neg.add (hA.const_mul _)
  -- the boundary values
  have hF0 : F 0 = 0 := by simp [hF, hg, hE]
  have hcont : ContinuousWithinAt F (Ici 0) 0 := by
    rw [ContinuousWithinAt, hF0]
    have hlim : Tendsto (fun t : ℝ => t ^ (5 / 2 : ℝ) / 12) (𝓝[Ici 0] 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 (5 / 2) (Or.inr (by norm_num))).tendsto.div_const
        12).mono_left (nhdsWithin_le_nhds (s := Ici 0))
      simpa [Real.zero_rpow (by norm_num : (5 / 2 : ℝ) ≠ 0)] using this
    refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun t (ht : 0 ≤ t) => ?_) hlim
    rcases ht.lt_or_eq with ht | rfl
    · obtain ⟨h0, h1, -⟩ := hE1 t ht.le
      simp only [hF, hg, norm_neg, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity)]
      calc t ^ (-1 / 2 : ℝ) * (1 - E t) * Real.exp (x * t) ≤ t ^ (-1 / 2 : ℝ) * (t ^ 3 / 12) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) (hexl t ht.le)
              (by positivity) (by positivity)
        _ = t ^ (5 / 2 : ℝ) / 12 := by
            rw [← rpow_mul_pow_eq ht (by norm_num : (-1 / 2 : ℝ) + ((3 : ℕ) : ℝ) = 5 / 2)]
            ring
    · simp [hF, hg, hE]
  have htop : Tendsto F atTop (𝓝 0) := by
    have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-1 / 2) (-x) hy
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with t ht
    obtain ⟨h0, -, -⟩ := hE1 t ht.le
    have h1 : 1 - E t ≤ 1 := by linarith [hEp t]
    simp only [hF, hg, norm_neg, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity), show -(-x) * t = x * t by ring]
    have : t ^ (-1 / 2 : ℝ) * (1 - E t) ≤ t ^ (-1 / 2 : ℝ) :=
      mul_le_of_le_one_right (by positivity) h1
    nlinarith [Real.exp_pos (x * t)]
  have hibp := integral_Ioi_of_hasDerivAt_of_tendsto hcont hFd hF'i htop
  rw [hF0, sub_zero] at hibp
  -- `y ∫ g e^{xt} = ∫ g′ e^{xt}`
  have hyA : -x * ∫ t in Ioi (0 : ℝ), g t * Real.exp (x * t) =
      ∫ t in Ioi (0 : ℝ), g' t * Real.exp (x * t) := by
    simp only [hF'] at hibp
    have hsplit := integral_add (μ := volume.restrict (Ioi 0))
      (f := fun t => -(g' t * Real.exp (x * t))) (g := fun t => -x * (g t * Real.exp (x * t)))
      hB.neg (hA.const_mul (-x))
    rw [hsplit, integral_neg, integral_const_mul] at hibp
    linarith
  -- `J_{−1/2} = G₀ − A`
  have hJm : airyNichJ (-1 / 2) x = (∫ t in Ioi (0 : ℝ), t ^ ((1 / 2 : ℝ) - 1) * Real.exp (x * t)) -
      ∫ t in Ioi (0 : ℝ), g t * Real.exp (x * t) := by
    rw [← integral_sub (integrableOn_rpow_mul_exp_mul (p := (1 / 2 : ℝ) - 1) (by norm_num) hx) hA]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [airyNichF, hg, hE]
    rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num, show x * t - t ^ 3 / 12 = x * t + -(t ^ 3 / 12) by
      ring, Real.exp_add]
    ring
  have hG0 : ∫ t in Ioi (0 : ℝ), t ^ ((1 / 2 : ℝ) - 1) * Real.exp (x * t) =
      Real.sqrt π / Real.sqrt (-x) := by
    rw [integral_rpow_mul_exp_mul (by norm_num) hx, Real.Gamma_one_half_eq,
      Real.div_rpow (by norm_num) hy.le, Real.one_rpow, ← Real.sqrt_eq_rpow]
    ring
  have hJ32 : airyNichJ (3 / 2) x = ∫ t in Ioi (0 : ℝ), t ^ (3 / 2 : ℝ) * E t * Real.exp (x * t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [airyNichF, hE]
    rw [show x * t - t ^ 3 / 12 = x * t + -(t ^ 3 / 12) by ring, Real.exp_add]
    ring
  have hT : ∫ t in Ioi (0 : ℝ), Real.exp (x * t) * (t ^ (-3 / 2 : ℝ) * airyNH (t ^ 3 / 12)) =
      1 / 2 * (∫ t in Ioi (0 : ℝ), t ^ (-3 / 2 : ℝ) * (1 - E t) * Real.exp (x * t)) +
      1 / 4 * ∫ t in Ioi (0 : ℝ), t ^ (3 / 2 : ℝ) * E t * Real.exp (x * t) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hK1.const_mul _)
      (hJ.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    simp only [airyNH, hE]
    rw [show t ^ (-3 / 2 : ℝ) * (1 / 2 * (1 - Real.exp (-(t ^ 3 / 12))) +
      3 * (t ^ 3 / 12) * Real.exp (-(t ^ 3 / 12))) = 1 / 2 * (t ^ (-3 / 2 : ℝ) *
      (1 - Real.exp (-(t ^ 3 / 12)))) + 1 / 4 * ((t ^ (-3 / 2 : ℝ) * t ^ 3) *
      Real.exp (-(t ^ 3 / 12))) by ring,
      rpow_mul_pow_eq ht0 (by norm_num : (-3 / 2 : ℝ) + ((3 : ℕ) : ℝ) = 3 / 2)]
    ring
  have hB' : ∫ t in Ioi (0 : ℝ), g' t * Real.exp (x * t) =
      -(1 / 2) * (∫ t in Ioi (0 : ℝ), t ^ (-3 / 2 : ℝ) * (1 - E t) * Real.exp (x * t)) +
      1 / 4 * ∫ t in Ioi (0 : ℝ), t ^ (3 / 2 : ℝ) * E t * Real.exp (x * t) := by
    simp only [hg'e]
    rw [integral_add (hK1.const_mul _) (hJ.const_mul _), integral_const_mul, integral_const_mul]
  -- assemble
  have hN := two_airyN_sq_add x
  have hM := airyM_sq_eq_integral x
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have hsy : 0 < Real.sqrt (-x) := Real.sqrt_pos.2 hy
  have hsy2 : Real.sqrt (-x) ^ 2 = -x := Real.sq_sqrt hy.le
  have hp := Real.pi_pos
  have hN' : π * Real.sqrt π * airyN x ^ 2 = airyNichJ (3 / 2) x / 2 - x * airyNichJ (-1 / 2) x := by
    rw [hM] at hN
    field_simp at hN ⊢
    linarith
  rw [hN', hT, hJm, hG0, hJ32]
  rw [hB'] at hyA
  have : -x * (Real.sqrt π / Real.sqrt (-x)) = Real.sqrt π * Real.sqrt (-x) := by
    field_simp; linarith
  linear_combination (-1 : ℝ) * hyA + this

/-! ### The expansion of `h` -/

/-- `(−1)^{k+1}(3k + ½)/k!`, the coefficients of `h`. -/
noncomputable def airyNHCoeff (k : ℕ) : ℝ := (-1) ^ (k + 1) * (3 * k + 1 / 2) / (k ! : ℝ)

/-- `½ + 3s P_m(s) − ½ P_{m+1}(s) = ∑_{j<m} c_{j+1} s^{j+1}`. -/
theorem airyNH_poly (m : ℕ) (s : ℝ) :
    1 / 2 + 3 * s * (∑ k ∈ range m, (-s) ^ k / (k ! : ℝ)) -
      1 / 2 * ∑ k ∈ range (m + 1), (-s) ^ k / (k ! : ℝ) =
      ∑ j ∈ range m, airyNHCoeff (j + 1) * s ^ (j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e1 := sum_range_succ (fun k => (-s) ^ k / (k ! : ℝ)) m
    have e2 := sum_range_succ (fun k => (-s) ^ k / (k ! : ℝ)) (m + 1)
    rw [sum_range_succ (fun j => airyNHCoeff (j + 1) * s ^ (j + 1)) m, ← ih, e2, e1]
    generalize ∑ k ∈ range m, (-s) ^ k / (k ! : ℝ) = P
    simp only [airyNHCoeff]
    have hf : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
    rw [Nat.factorial_succ, neg_pow s, neg_pow s, pow_succ (-1 : ℝ) (m + 1)]
    push_cast
    field_simp
    ring

/-- `h(s) − ∑_{j<m} c_{j+1}s^{j+1} = 3sR_m(s) − ½R_{m+1}(s)`. -/
theorem airyNH_sub_poly (m : ℕ) (s : ℝ) :
    airyNH s - ∑ j ∈ range m, airyNHCoeff (j + 1) * s ^ (j + 1) =
      3 * s * expRem m s - 1 / 2 * expRem (m + 1) s := by
  rw [← airyNH_poly, airyNH, expRem, expRem]; ring

/-- `0 ≤ (−1)^m (3sR_m − ½R_{m+1}) ≤ (3(m+1) + ½) s^{m+1}/(m+1)!`. -/
theorem airyNH_rem_bounds (m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ (-1) ^ m * (3 * s * expRem m s - 1 / 2 * expRem (m + 1) s) ∧
      (-1) ^ m * (3 * s * expRem m s - 1 / 2 * expRem (m + 1) s) ≤
        (3 * (m + 1) + 1 / 2) * s ^ (m + 1) / ((m + 1)! : ℝ) := by
  have h1 := expRem_bounds m s hs
  have h2 := expRem_bounds (m + 1) s hs
  have e : (-1) ^ m * (3 * s * expRem m s - 1 / 2 * expRem (m + 1) s) =
      3 * s * ((-1) ^ m * expRem m s) + 1 / 2 * ((-1) ^ (m + 1) * expRem (m + 1) s) := by
    rw [pow_succ]; ring
  rw [e]
  have hf : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
  constructor
  · have := mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * s) h1.1
    linarith [h2.1]
  · have hb : 3 * s * ((-1) ^ m * expRem m s) ≤ 3 * s * (s ^ m / (m ! : ℝ)) :=
      mul_le_mul_of_nonneg_left h1.2 (by positivity)
    have e2 : (3 * (m + 1) + 1 / 2) * s ^ (m + 1) / ((m + 1)! : ℝ) =
        3 * s * (s ^ m / (m ! : ℝ)) + 1 / 2 * (s ^ (m + 1) / ((m + 1)! : ℝ)) := by
      rw [Nat.factorial_succ]; push_cast; field_simp; ring
    rw [e2]
    linarith [h2.2]

/-! ### The terms -/

/-- The unsigned terms of 9.8.21, `k = j + 1`:
`π^{−3/2}(3k + ½)Γ(3k − ½)|x|^{−3k+1/2}/(12^k k!) = (|x|^{1/2}/π) a_k (6k+1)/(6k−1) |x|^{−3k}`. -/
theorem airyN_term_eq_abs {x : ℝ} (hx : x < 0) (j : ℕ) :
    1 / (π * Real.sqrt π) * ((3 * ((j : ℝ) + 1) + 1 / 2) / (((j + 1)! : ℝ) * 12 ^ (j + 1)) *
      ((1 / -x) ^ ((3 * ((j + 1 : ℕ) : ℝ)) - 1 / 2) *
        Real.Gamma ((3 * ((j + 1 : ℕ) : ℝ)) - 1 / 2))) =
      Real.sqrt (-x) / π * (airyMCoeff (j + 1) * ((6 * ((j + 1 : ℕ) : ℝ) + 1) /
        (6 * ((j + 1 : ℕ) : ℝ) - 1)) / (-x) ^ (3 * (j + 1))) := by
  have hy : 0 < -x := by linarith
  have he : (3 * ((j + 1 : ℕ) : ℝ)) - 1 / 2 = ((3 * j + 2 : ℕ) : ℝ) + 1 / 2 := by push_cast; ring
  rw [he, Real.Gamma_nat_add_half, Real.rpow_add (by positivity), Real.rpow_natCast,
    ← Real.sqrt_eq_rpow, Real.sqrt_div' 1 hy.le, Real.sqrt_one]
  unfold airyMCoeff
  rw [show 6 * (j + 1) - 1 = (6 * j + 3) + 2 by omega, Nat.doubleFactorial_add_two,
    show (2 * (3 * j + 2) - 1 : ℕ) = 6 * j + 3 by omega]
  have h96 : (96 : ℝ) ^ (j + 1) = 12 ^ (j + 1) * (2 * 2 ^ (3 * j + 2)) := by
    have : (2 : ℝ) * 2 ^ (3 * j + 2) = 8 ^ (j + 1) := by
      rw [pow_add, pow_mul, pow_succ]; norm_num; ring
    rw [this, ← mul_pow]; norm_num
  rw [h96, show (-x) ^ (3 * (j + 1)) = (-x) * (-x) ^ (3 * j + 2) by ring]
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have hp := Real.pi_pos
  have hf : (0 : ℝ) < (j + 1)! := by exact_mod_cast Nat.factorial_pos _
  generalize -x = y at hy ⊢
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 < r ∧ y = r ^ 2 := ⟨Real.sqrt y, Real.sqrt_pos.2 hy,
    (Real.sq_sqrt hy.le).symm⟩
  rw [Real.sqrt_sq hr.le]
  push_cast
  have hr0 := hr.ne'
  have h5 : (6 * ((j : ℝ) + 1) - 1) ≠ 0 := by
    have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith
  have h5' : (6 * (j : ℝ) + 3 + 2) ≠ 0 := by
    have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith
  have h6 : ((j : ℝ) + 1) * 6 - 1 ≠ 0 := by
    have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith
  have hpow : (1 / r ^ 2) ^ (3 * j + 2) * (r ^ 2) ^ (3 * j + 2) = 1 := by
    rw [← mul_pow, show 1 / r ^ 2 * r ^ 2 = 1 by field_simp, one_pow]
  field_simp
  linear_combination ((3 * ((j : ℝ) + 1) * 2 + 1) * (((j : ℝ) + 1) * 6 - 1)) * hpow

/-- The signed terms of 9.8.21, `k = j + 1`. -/
theorem airyN_term_eq {x : ℝ} (hx : x < 0) (j : ℕ) :
    1 / (π * Real.sqrt π) * (airyNHCoeff (j + 1) / 12 ^ (j + 1) *
      ((1 / -x) ^ ((3 * ((j + 1 : ℕ) : ℝ)) - 1 / 2) *
        Real.Gamma ((3 * ((j + 1 : ℕ) : ℝ)) - 1 / 2))) =
      Real.sqrt (-x) / π * (airyMCoeff (j + 1) * ((1 + 6 * ((j + 1 : ℕ) : ℝ)) /
        (1 - 6 * ((j + 1 : ℕ) : ℝ))) / x ^ (3 * (j + 1))) := by
  have h := airyN_term_eq_abs hx j
  have hy : 0 < -x := by linarith
  have hx3 : x ^ (3 * (j + 1)) = (-1) ^ (j + 1) * (-x) ^ (3 * (j + 1)) := by
    rw [show x = -1 * -x by ring, mul_pow, pow_mul]; norm_num
  have hfrac : (1 + 6 * ((j + 1 : ℕ) : ℝ)) / (1 - 6 * ((j + 1 : ℕ) : ℝ)) =
      -((6 * ((j + 1 : ℕ) : ℝ) + 1) / (6 * ((j + 1 : ℕ) : ℝ) - 1)) := by
    have hd1 : (1 - 6 * ((j + 1 : ℕ) : ℝ)) ≠ 0 := by push_cast; nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    have hd2 : (6 * ((j + 1 : ℕ) : ℝ) - 1) ≠ 0 := by push_cast; nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    field_simp
    ring
  have h1 : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hL : 1 / (π * Real.sqrt π) * (airyNHCoeff (j + 1) / 12 ^ (j + 1) *
      ((1 / -x) ^ ((3 * ((j + 1 : ℕ) : ℝ)) - 1 / 2) *
        Real.Gamma ((3 * ((j + 1 : ℕ) : ℝ)) - 1 / 2))) =
      (-1) ^ j * (1 / (π * Real.sqrt π) * ((3 * ((j : ℝ) + 1) + 1 / 2) /
        (((j + 1)! : ℝ) * 12 ^ (j + 1)) * ((1 / -x) ^ ((3 * ((j + 1 : ℕ) : ℝ)) - 1 / 2) *
          Real.Gamma ((3 * ((j + 1 : ℕ) : ℝ)) - 1 / 2)))) := by
    unfold airyNHCoeff
    push_cast
    ring
  rw [hL, h, hx3, hfrac]
  have hyk : (0 : ℝ) < (-x) ^ (3 * (j + 1)) := pow_pos hy _
  have hne : ((-1 : ℝ) ^ (j + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hd2 : (6 * ((j + 1 : ℕ) : ℝ) - 1) ≠ 0 := by push_cast; nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  field_simp
  rw [pow_succ]
  linear_combination (-airyMCoeff (j + 1)) * h1

/-- **DLMF 9.8.21**: for `x < 0` and `n ≥ 1`, the remainder after `n` terms of
`N²(x) ∼ ((−x)^{1/2}/π) ∑ a_k (1 + 6k)/(1 − 6k) x^{−3k}` has the sign `(−1)^{n+1}` of the next
term and does not exceed it in absolute value. -/
theorem dlmf_9_8_21 {x : ℝ} (hx : x < 0) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (-1) ^ (n + 1) * (airyN x ^ 2 - Real.sqrt (-x) / π *
        ∑ k ∈ range n, airyMCoeff k * ((1 + 6 * k) / (1 - 6 * k)) / x ^ (3 * k)) ∧
      (-1) ^ (n + 1) * (airyN x ^ 2 - Real.sqrt (-x) / π *
        ∑ k ∈ range n, airyMCoeff k * ((1 + 6 * k) / (1 - 6 * k)) / x ^ (3 * k)) ≤
        Real.sqrt (-x) / π * (airyMCoeff n * ((6 * n + 1) / (6 * n - 1)) / (-x) ^ (3 * n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hy : 0 < -x := by linarith
  set q : ℕ → ℝ → ℝ := fun j t => airyNHCoeff (j + 1) / 12 ^ (j + 1) *
    (t ^ ((3 * ((j + 1 : ℕ) : ℝ)) - 1 / 2 - 1) * Real.exp (x * t)) with hq
  set r : ℝ → ℝ := fun t => Real.exp (x * t) * (t ^ (-3 / 2 : ℝ) *
    (3 * (t ^ 3 / 12) * expRem m (t ^ 3 / 12) - 1 / 2 * expRem (m + 1) (t ^ 3 / 12))) with hr
  have hexp : ∀ j : ℕ, -1 < (3 * ((j + 1 : ℕ) : ℝ)) - 1 / 2 - 1 := fun j => by
    push_cast; have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith
  have hq_int : ∀ j, IntegrableOn (q j) (Ioi 0) := fun j =>
    (integrableOn_rpow_mul_exp_mul (hexp j) hx).const_mul _
  have hq_val : ∀ j, ∫ t in Ioi (0 : ℝ), q j t = airyNHCoeff (j + 1) / 12 ^ (j + 1) *
      ((1 / -x) ^ ((3 * ((j + 1 : ℕ) : ℝ)) - 1 / 2) *
        Real.Gamma ((3 * ((j + 1 : ℕ) : ℝ)) - 1 / 2)) := by
    intro j
    simp only [hq]
    rw [integral_const_mul, integral_rpow_mul_exp_mul (by have := hexp j; linarith) hx]
  have hpt : ∀ t ∈ Ioi (0 : ℝ), Real.exp (x * t) * (t ^ (-3 / 2 : ℝ) * airyNH (t ^ 3 / 12)) =
      (∑ j ∈ range m, q j t) + r t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have hh := airyNH_sub_poly m (t ^ 3 / 12)
    rw [sub_eq_iff_eq_add'] at hh
    rw [hh]
    simp only [hq, hr]
    rw [mul_add, mul_add, mul_sum, mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [show Real.exp (x * t) * (t ^ (-3 / 2 : ℝ) * (airyNHCoeff (j + 1) * (t ^ 3 / 12) ^ (j + 1))) =
      airyNHCoeff (j + 1) * (t ^ (-3 / 2 : ℝ) * (t ^ 3 / 12) ^ (j + 1)) * Real.exp (x * t) by ring,
      rpow_neg_three_halves_mul_cube_pow ht0 (j + 1)]
    ring
  -- the remainder
  have hrb : ∀ t, 0 < t → 0 ≤ (-1) ^ m * r t ∧ (-1) ^ m * r t ≤
      (3 * (m + 1) + 1 / 2) / (((m + 1)! : ℝ) * 12 ^ (m + 1)) *
        (t ^ ((3 * ((m + 1 : ℕ) : ℝ)) - 1 / 2 - 1) * Real.exp (x * t)) := by
    intro t ht
    have hb := airyNH_rem_bounds m (s := t ^ 3 / 12) (by positivity)
    have e : (-1) ^ m * r t = Real.exp (x * t) * t ^ (-3 / 2 : ℝ) *
        ((-1) ^ m * (3 * (t ^ 3 / 12) * expRem m (t ^ 3 / 12) -
          1 / 2 * expRem (m + 1) (t ^ 3 / 12))) := by simp only [hr]; ring
    rw [e]
    have hpos : 0 ≤ Real.exp (x * t) * t ^ (-3 / 2 : ℝ) := by positivity
    refine ⟨mul_nonneg hpos hb.1, ?_⟩
    calc Real.exp (x * t) * t ^ (-3 / 2 : ℝ) * ((-1) ^ m * (3 * (t ^ 3 / 12) *
          expRem m (t ^ 3 / 12) - 1 / 2 * expRem (m + 1) (t ^ 3 / 12)))
        ≤ Real.exp (x * t) * t ^ (-3 / 2 : ℝ) *
          ((3 * (m + 1) + 1 / 2) * (t ^ 3 / 12) ^ (m + 1) / ((m + 1)! : ℝ)) :=
          mul_le_mul_of_nonneg_left hb.2 hpos
      _ = (3 * (m + 1) + 1 / 2) / ((m + 1)! : ℝ) * (t ^ (-3 / 2 : ℝ) * (t ^ 3 / 12) ^ (m + 1)) *
          Real.exp (x * t) := by ring
      _ = _ := by
          rw [rpow_neg_three_halves_mul_cube_pow ht (m + 1)]
          have hf : (0 : ℝ) < (m + 1)! := by exact_mod_cast Nat.factorial_pos _
          field_simp
  have hrc : ContinuousOn r (Ioi 0) := by
    have h1 := continuous_expRem m
    have h2 := continuous_expRem (m + 1)
    have : ContinuousOn (fun t : ℝ => t ^ (-3 / 2 : ℝ) * (3 * (t ^ 3 / 12) * expRem m (t ^ 3 / 12) -
        1 / 2 * expRem (m + 1) (t ^ 3 / 12))) (Ioi 0) := continuousOn_rpow_mul (by fun_prop)
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul this
  have hr_int : IntegrableOn r (Ioi 0) := by
    refine integrableOn_of_le_rpow_exp
      (C := (3 * (m + 1) + 1 / 2) / (((m + 1)! : ℝ) * 12 ^ (m + 1))) (hexp m) hx hrc fun t ht => ?_
    have hb := hrb t ht
    have : |r t| = (-1) ^ m * r t := by
      rw [show |r t| = |(-1) ^ m * r t| by
        rw [abs_mul ((-1 : ℝ) ^ m), abs_pow, abs_neg, abs_one, one_pow, one_mul],
        abs_of_nonneg hb.1]
    rw [this]; exact hb.2
  have hsum_int : IntegrableOn (fun t => ∑ j ∈ range m, q j t) (Ioi 0) :=
    integrable_finsetSum (range m) fun j _ => hq_int j
  have hI : ∫ t in Ioi (0 : ℝ), Real.exp (x * t) * (t ^ (-3 / 2 : ℝ) * airyNH (t ^ 3 / 12)) =
      (∑ j ∈ range m, ∫ t in Ioi (0 : ℝ), q j t) + ∫ t in Ioi (0 : ℝ), r t := by
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_add hsum_int hr_int,
      integral_finsetSum _ fun j _ => hq_int j]
  have hr1 : 0 ≤ (-1) ^ m * ∫ t in Ioi (0 : ℝ), r t := by
    rw [← integral_const_mul]
    exact setIntegral_nonneg measurableSet_Ioi fun t ht => (hrb t ht).1
  have hr2 : (-1) ^ m * ∫ t in Ioi (0 : ℝ), r t ≤
      (3 * (m + 1) + 1 / 2) / (((m + 1)! : ℝ) * 12 ^ (m + 1)) *
        ((1 / -x) ^ ((3 * ((m + 1 : ℕ) : ℝ)) - 1 / 2) *
          Real.Gamma ((3 * ((m + 1 : ℕ) : ℝ)) - 1 / 2)) := by
    rw [← integral_rpow_mul_exp_mul (by have := hexp m; linarith) hx, ← integral_const_mul,
      ← integral_const_mul]
    exact setIntegral_mono_on (hr_int.const_mul _)
      ((integrableOn_rpow_mul_exp_mul (hexp m) hx).const_mul _) measurableSet_Ioi
      fun t ht => (hrb t ht).2
  -- assemble
  have hrep := airyN_sq_integral hx
  rw [hI] at hrep
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have hp := Real.pi_pos
  have hN : airyN x ^ 2 = 1 / (π * Real.sqrt π) * (Real.sqrt π * Real.sqrt (-x) +
      ((∑ j ∈ range m, ∫ t in Ioi (0 : ℝ), q j t) + ∫ t in Ioi (0 : ℝ), r t)) := by
    rw [← hrep]; field_simp
  have hS : Real.sqrt (-x) / π *
      ∑ k ∈ range (m + 1), airyMCoeff k * ((1 + 6 * k) / (1 - 6 * k)) / x ^ (3 * k) =
      1 / (π * Real.sqrt π) * (Real.sqrt π * Real.sqrt (-x) +
        ∑ j ∈ range m, ∫ t in Ioi (0 : ℝ), q j t) := by
    rw [sum_range_succ', mul_add, mul_add, mul_sum, mul_sum]
    have h0 : airyMCoeff 0 = 1 := by simp [airyMCoeff]
    rw [add_comm]
    congr 1
    · rw [h0]; field_simp; simp
    · refine sum_congr rfl fun j _ => ?_
      rw [hq_val, airyN_term_eq hx j]
  have habs := airyN_term_eq_abs hx m
  have hc := airy_c_pos
  have e : (-1) ^ (m + 1 + 1) * (airyN x ^ 2 - Real.sqrt (-x) / π *
      ∑ k ∈ range (m + 1), airyMCoeff k * ((1 + 6 * k) / (1 - 6 * k)) / x ^ (3 * k)) =
      1 / (π * Real.sqrt π) * ((-1) ^ m * ∫ t in Ioi (0 : ℝ), r t) := by
    rw [hS, hN]; ring
  rw [e]
  constructor
  · positivity
  · have := mul_le_mul_of_nonneg_left hr2 hc.le
    rw [← habs]
    exact this

end Azurite.DLMF
