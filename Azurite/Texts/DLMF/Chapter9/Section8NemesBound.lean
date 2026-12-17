/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section8NemesRepr

@[expose] public section

/-!
# Error bounds for the phase expansion 9.8.22 (Nemes 2021, Theorem 2.1)

Expanding `1/(ξ² + s²)` geometrically in Nemes's representation `nemes_theta_repr` gives, for
every `N`, `θ(x) − ⅔(−x)^{3/2} − π/4 = −∑_{k<N} (−1)^k m_k/(π ξ^{2k+1}) + R_N` with
`m_k = ∫₀^∞ s^{2k} α(s) ds > 0` and `0 ≤ (−1)^{N+1} R_N ≤ m_N/(π ξ^{2N+1})`: the remainder is
bounded by the first neglected term and has its sign.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### The weight `α` -/

theorem nemesAlpha_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ nemesAlpha s :=
  Real.arctan_nonneg.2 (div_nonneg (airyAi_nemesR_pos hs).le (airyBi_nemesR_pos hs).le)

theorem nemesAlpha_le_pi_div_two (s : ℝ) : nemesAlpha s ≤ π / 2 :=
  (Real.arctan_lt_pi_div_two _).le

theorem airyXi_nemesR {s : ℝ} (hs : 0 ≤ s) : airyXi (nemesR s) = s := by
  rw [airyXi, nemesR, ← Real.rpow_mul (by positivity)]; norm_num; ring

theorem one_le_nemesR {s : ℝ} (hs : 1 ≤ s) : 1 ≤ nemesR s :=
  Real.one_le_rpow (by linarith) (by norm_num)

/-- `α(s) ≤ e^{−s}/(2√π Bi(0))` for `s ≥ 1`. -/
theorem nemesAlpha_le_exp {s : ℝ} (hs : 1 ≤ s) :
    nemesAlpha s ≤ Real.exp (-s) / (2 * Real.sqrt π * Airy.Bi 0) := by
  have hs0 : 0 ≤ s := by linarith
  have hA := airyAi_nemesR_pos hs0
  have hB := airyBi_nemesR_pos hs0
  have hr := one_le_nemesR hs
  have hB0 := airyBi_zero_pos
  have hBge : Airy.Bi 0 ≤ Airy.Bi (nemesR s) := by
    have := airyBi_ge (nemesR_nonneg hs0)
    have := Airy.c₂_pos
    have : 0 ≤ Real.sqrt 3 * Airy.c₂ * nemesR s := by positivity
    linarith
  have hAle := (dlmf_9_7_15_Ai (by linarith : 0 < nemesR s)).2
  rw [airyAiPref, airyXi_nemesR hs0] at hAle
  have hr4 : 1 ≤ nemesR s ^ (1 / 4 : ℝ) := Real.one_le_rpow hr (by norm_num)
  have hsp := Real.sqrt_pos.2 Real.pi_pos
  calc nemesAlpha s ≤ Airy.Ai (nemesR s) / Airy.Bi (nemesR s) :=
        Real.arctan_le_self (div_nonneg hA.le hB.le)
    _ ≤ Airy.Ai (nemesR s) / Airy.Bi 0 := div_le_div_of_nonneg_left hA.le hB0 hBge
    _ ≤ Real.exp (-s) / (2 * Real.sqrt π * nemesR s ^ (1 / 4 : ℝ)) / Airy.Bi 0 := by gcongr
    _ ≤ Real.exp (-s) / (2 * Real.sqrt π) / Airy.Bi 0 := by
        gcongr _ / ?_ / _; exact le_mul_of_one_le_right (by positivity) hr4
    _ = Real.exp (-s) / (2 * Real.sqrt π * Airy.Bi 0) := by rw [div_div]

/-- The constant in `α(s) ≤ K e^{−s}`. -/
noncomputable def nemesKα : ℝ := max (π / 2 * Real.exp 1) (1 / (2 * Real.sqrt π * Airy.Bi 0))

theorem nemesAlpha_le (s : ℝ) : nemesAlpha s ≤ nemesKα * Real.exp (-s) := by
  rcases le_or_gt 1 s with h | h
  · calc nemesAlpha s ≤ Real.exp (-s) / (2 * Real.sqrt π * Airy.Bi 0) := nemesAlpha_le_exp h
      _ = 1 / (2 * Real.sqrt π * Airy.Bi 0) * Real.exp (-s) := by ring
      _ ≤ nemesKα * Real.exp (-s) := by gcongr; exact le_max_right _ _
  · calc nemesAlpha s ≤ π / 2 := nemesAlpha_le_pi_div_two s
      _ = π / 2 * Real.exp 1 * Real.exp (-1) := by
          simp [mul_assoc, ← Real.exp_add]
      _ ≤ π / 2 * Real.exp 1 * Real.exp (-s) := by
          gcongr
      _ ≤ nemesKα * Real.exp (-s) := by gcongr; exact le_max_left _ _

theorem nemes_integrableOn_pow_mul_exp (n : ℕ) :
    IntegrableOn (fun s : ℝ => s ^ n * Real.exp (-s)) (Ioi 0) := by
  have := Real.GammaIntegral_convergent (s := (n : ℝ) + 1) (by positivity)
  refine this.congr_fun (fun x hx => ?_) measurableSet_Ioi
  simp only [add_sub_cancel_right, Real.rpow_natCast]; ring

theorem integrableOn_pow_mul_nemesAlpha (n : ℕ) :
    IntegrableOn (fun s : ℝ => s ^ n * nemesAlpha s) (Ioi 0) := by
  refine ((nemes_integrableOn_pow_mul_exp n).const_mul nemesKα).mono' ?_ ?_
  · exact ((continuous_pow n).continuousOn.mul (continuousOn_nemesAlpha.mono
      Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hs0 n) (nemesAlpha_nonneg hs0))]
    calc s ^ n * nemesAlpha s ≤ s ^ n * (nemesKα * Real.exp (-s)) := by
          gcongr; exact nemesAlpha_le s
      _ = nemesKα * (s ^ n * Real.exp (-s)) := by ring

/-! ### Moments and the expansion -/

/-- `m_k = ∫₀^∞ s^{2k} α(s) ds`. -/
noncomputable def nemesMoment (k : ℕ) : ℝ := ∫ s in Ioi (0 : ℝ), s ^ (2 * k) * nemesAlpha s

theorem nemesMoment_nonneg (k : ℕ) : 0 ≤ nemesMoment k :=
  setIntegral_nonneg measurableSet_Ioi fun _ hs =>
    mul_nonneg (pow_nonneg (le_of_lt hs) _) (nemesAlpha_nonneg (le_of_lt hs))

/-- `1/(ξ² + s²) = ∑_{k<N} (−1)^k s^{2k}/ξ^{2k+2} + (−1)^N s^{2N}/(ξ^{2N}(ξ² + s²))`. -/
theorem inv_sq_add_sq_expand {ξ : ℝ} (hξ : 0 < ξ) (s : ℝ) (N : ℕ) :
    1 / (ξ ^ 2 + s ^ 2) = ∑ k ∈ Finset.range N, (-1) ^ k * s ^ (2 * k) / ξ ^ (2 * k + 2) +
      (-1) ^ N * s ^ (2 * N) / (ξ ^ (2 * N) * (ξ ^ 2 + s ^ 2)) := by
  have hd : 0 < ξ ^ 2 + s ^ 2 := by positivity
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    field_simp
    ring

/-- `I_N(ξ) = ∫₀^∞ s^{2N} α(s)/(ξ² + s²) ds`. -/
noncomputable def nemesRemInt (N : ℕ) (ξ : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), s ^ (2 * N) * nemesAlpha s / (ξ ^ 2 + s ^ 2)

theorem integrableOn_nemesRem {ξ : ℝ} (hξ : 0 < ξ) (N : ℕ) :
    IntegrableOn (fun s : ℝ => s ^ (2 * N) * nemesAlpha s / (ξ ^ 2 + s ^ 2)) (Ioi 0) := by
  refine ((integrableOn_pow_mul_nemesAlpha (2 * N)).div_const (ξ ^ 2)).mono' ?_ ?_
  · refine (ContinuousOn.div ((continuous_pow _).continuousOn.mul (continuousOn_nemesAlpha.mono
      Ioi_subset_Ici_self)) (by fun_prop) fun s _ => by positivity).aestronglyMeasurable
      measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
    have hn : 0 ≤ s ^ (2 * N) * nemesAlpha s := mul_nonneg (pow_nonneg hs0 _) (nemesAlpha_nonneg hs0)
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left hn (by positivity) (by nlinarith)

theorem nemesRemInt_nonneg {ξ : ℝ} (hξ : 0 < ξ) (N : ℕ) : 0 ≤ nemesRemInt N ξ :=
  setIntegral_nonneg measurableSet_Ioi fun s hs => by
    have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
    have := nemesAlpha_nonneg hs0
    positivity

theorem nemesRemInt_le {ξ : ℝ} (hξ : 0 < ξ) (N : ℕ) : nemesRemInt N ξ ≤ nemesMoment N / ξ ^ 2 := by
  rw [nemesMoment, ← integral_div]
  refine setIntegral_mono_on (integrableOn_nemesRem hξ N)
    ((integrableOn_pow_mul_nemesAlpha (2 * N)).div_const _) measurableSet_Ioi fun s hs => ?_
  have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
  have hn : 0 ≤ s ^ (2 * N) * nemesAlpha s := mul_nonneg (pow_nonneg hs0 _) (nemesAlpha_nonneg hs0)
  exact div_le_div_of_nonneg_left hn (by positivity) (by nlinarith)

/-- **The expansion with exact remainder**: `θ(x) − ⅔(−x)^{3/2} − π/4 =
−∑_{k<N} (−1)^k m_k/(π ξ^{2k+1}) − (−1)^N ξ I_N(ξ)/(π ξ^{2N})`. -/
theorem nemes_theta_expand {ξ : ℝ} (hξ : 0 < ξ) (N : ℕ) :
    airyThetaD (nemesX ξ) - π / 4 =
      -∑ k ∈ Finset.range N, (-1) ^ k * nemesMoment k / (π * ξ ^ (2 * k + 1)) -
        (-1) ^ N * ξ * nemesRemInt N ξ / (π * ξ ^ (2 * N)) := by
  rw [nemes_theta_repr hξ]
  have hpt : ∀ s : ℝ, nemesAlpha s / (ξ ^ 2 + s ^ 2) =
      ∑ k ∈ Finset.range N, (-1) ^ k / ξ ^ (2 * k + 2) * (s ^ (2 * k) * nemesAlpha s) +
        (-1) ^ N / ξ ^ (2 * N) * (s ^ (2 * N) * nemesAlpha s / (ξ ^ 2 + s ^ 2)) := fun s => by
    rw [div_eq_mul_one_div, inv_sq_add_sq_expand hξ s N, mul_add, Finset.mul_sum]
    have hd : 0 < ξ ^ 2 + s ^ 2 := by positivity
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · field_simp
  simp_rw [hpt]
  rw [integral_add (integrable_finsetSum _ fun k _ =>
      (integrableOn_pow_mul_nemesAlpha (2 * k)).const_mul _)
      ((integrableOn_nemesRem hξ N).const_mul _),
    integral_finsetSum _ fun k _ => (integrableOn_pow_mul_nemesAlpha (2 * k)).const_mul _,
    integral_const_mul]
  simp_rw [integral_const_mul]
  rw [nemesRemInt]
  unfold nemesMoment
  have hp := Real.pi_pos
  rw [mul_add, Finset.mul_sum, ← Finset.sum_neg_distrib, sub_eq_add_neg]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
    ring
  · field_simp

/-- **Nemes 2021, Theorem 2.1 for `θ`** (in `ξ`): the remainder after `N` terms has the sign of
the first neglected term `−(−1)^N m_N/(π ξ^{2N+1})` and is at most it in absolute value. -/
theorem nemes_theta_bound {ξ : ℝ} (hξ : 0 < ξ) (N : ℕ) :
    0 ≤ (-1) ^ (N + 1) * (airyThetaD (nemesX ξ) - π / 4 +
        ∑ k ∈ Finset.range N, (-1) ^ k * nemesMoment k / (π * ξ ^ (2 * k + 1))) ∧
      (-1) ^ (N + 1) * (airyThetaD (nemesX ξ) - π / 4 +
        ∑ k ∈ Finset.range N, (-1) ^ k * nemesMoment k / (π * ξ ^ (2 * k + 1))) ≤
        nemesMoment N / (π * ξ ^ (2 * N + 1)) := by
  rw [nemes_theta_expand hξ N]
  have hp := Real.pi_pos
  have h0 := nemesRemInt_nonneg hξ N
  have h1 := nemesRemInt_le hξ N
  have hsq : ((-1 : ℝ) ^ N) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have he : (-1) ^ (N + 1) * (-∑ k ∈ Finset.range N, (-1) ^ k * nemesMoment k /
      (π * ξ ^ (2 * k + 1)) - (-1) ^ N * ξ * nemesRemInt N ξ / (π * ξ ^ (2 * N)) +
      ∑ k ∈ Finset.range N, (-1) ^ k * nemesMoment k / (π * ξ ^ (2 * k + 1))) =
      ξ * nemesRemInt N ξ / (π * ξ ^ (2 * N)) := by
    rw [pow_succ]; field_simp; linear_combination (ξ * nemesRemInt N ξ) * hsq
  rw [he]
  constructor
  · positivity
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [le_div_iff₀ (by positivity)] at h1
    have : 0 < π * ξ ^ (2 * N) := by positivity
    calc ξ * nemesRemInt N ξ * (π * ξ ^ (2 * N + 1)) =
        (nemesRemInt N ξ * ξ ^ 2) * (π * ξ ^ (2 * N)) := by ring
      _ ≤ nemesMoment N * (π * ξ ^ (2 * N)) := by gcongr

/-! ### Back to `x` -/

theorem neg_nemesX_cube {ξ : ℝ} (hξ : 0 ≤ ξ) : (-nemesX ξ) ^ 3 = 9 / 4 * ξ ^ 2 := by
  rw [nemesX, neg_neg, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num
  ring

theorem nemesX_pow {ξ : ℝ} (hξ : 0 ≤ ξ) (k : ℕ) :
    nemesX ξ ^ (3 * k) = (-1) ^ k * (9 / 4) ^ k * ξ ^ (2 * k) := by
  have h : nemesX ξ ^ 3 = -(9 / 4 * ξ ^ 2) := by
    rw [← neg_nemesX_cube hξ]; ring
  rw [pow_mul, h, neg_pow, mul_pow, ← pow_mul, mul_assoc]

theorem neg_nemesX_pow {ξ : ℝ} (hξ : 0 ≤ ξ) (k : ℕ) :
    (-nemesX ξ) ^ (3 * k) = (9 / 4) ^ k * ξ ^ (2 * k) := by
  rw [pow_mul, neg_nemesX_cube hξ, mul_pow, ← pow_mul]

theorem nemesX_neg_rpow {x : ℝ} (hx : x < 0) : nemesX (2 / 3 * (-x) ^ (3 / 2 : ℝ)) = x := by
  rw [nemesX, show 3 / 2 * (2 / 3 * (-x) ^ (3 / 2 : ℝ)) = (-x) ^ (3 / 2 : ℝ) by ring,
    ← Real.rpow_mul (by linarith)]
  norm_num

/-- `ξ c/x^{3(k+1)} = (−1)^{k+1}(4/9)^{k+1} c/ξ^{2k+1}`. -/
theorem xi_div_nemesX_pow {ξ : ℝ} (hξ : 0 < ξ) (c : ℝ) (k : ℕ) :
    ξ * c / nemesX ξ ^ (3 * (k + 1)) = (-1) ^ (k + 1) * (4 / 9) ^ (k + 1) * c / ξ ^ (2 * k + 1) := by
  rw [nemesX_pow hξ.le]
  have hu : (-1 : ℝ) ^ (k + 1) * (-1) ^ (k + 1) = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  have hab : (9 / 4 : ℝ) ^ (k + 1) * (4 / 9) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
  have h2 : ((-1 : ℝ) ^ (k + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3 : ((9 / 4 : ℝ) ^ (k + 1)) ≠ 0 := by positivity
  generalize (-1 : ℝ) ^ (k + 1) = u at *
  generalize (9 / 4 : ℝ) ^ (k + 1) = a at *
  generalize (4 / 9 : ℝ) ^ (k + 1) = b at *
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-(c * ξ ^ (2 * (k + 1))) * hu) - (c * ξ ^ (2 * (k + 1)) * u * u) * hab

/-- The coefficient of `x^{−3(k+1)}` in 9.8.22: `c_{k+1} = (9/4)^{k+1} m_k/π`. -/
noncomputable def airyThetaCoeff (k : ℕ) : ℝ := (9 / 4) ^ (k + 1) * nemesMoment k / π

theorem airyThetaCoeff_nonneg (k : ℕ) : 0 ≤ airyThetaCoeff k := by
  have := nemesMoment_nonneg k; have := Real.pi_pos; unfold airyThetaCoeff; positivity

theorem xi_mul_airyThetaCoeff {ξ : ℝ} (hξ : 0 < ξ) (k : ℕ) :
    ξ * airyThetaCoeff k / nemesX ξ ^ (3 * (k + 1)) =
      -((-1) ^ k * nemesMoment k / (π * ξ ^ (2 * k + 1))) := by
  rw [xi_div_nemesX_pow hξ, airyThetaCoeff]
  have := Real.pi_pos
  have hab : (4 / 9 : ℝ) ^ (k + 1) * (9 / 4) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
  field_simp
  linear_combination (-((-1) ^ k * nemesMoment k)) * hab

/-- **DLMF §9.8(iv), 9.8.22 error bound** (Nemes 2021, Theorem 2.1): for `x < 0` and every `n`,
with `ζ = ⅔(−x)^{3/2}` and `θ(x) = π/4 + ζ(1 + ∑_{k<n} c_{k+1} x^{−3(k+1)}) + ε_n(x)`, the remainder
`ε_n` has the sign of the first neglected term `ζ c_{n+1} x^{−3(n+1)}` and does not exceed it in
absolute value. The `c_k` are all positive (`airyThetaCoeff_nonneg`) and the first four are the
listed ones (`airyThetaCoeff_vals`). -/
theorem dlmf_9_8_22_bound {x : ℝ} (hx : x < 0) (n : ℕ) :
    0 ≤ (-1) ^ (n + 1) * (airyTheta x - (π / 4 + 2 / 3 * (-x) ^ (3 / 2 : ℝ) *
        (1 + ∑ k ∈ Finset.range n, airyThetaCoeff k / x ^ (3 * (k + 1))))) ∧
      (-1) ^ (n + 1) * (airyTheta x - (π / 4 + 2 / 3 * (-x) ^ (3 / 2 : ℝ) *
        (1 + ∑ k ∈ Finset.range n, airyThetaCoeff k / x ^ (3 * (k + 1))))) ≤
        2 / 3 * (-x) ^ (3 / 2 : ℝ) * airyThetaCoeff n / (-x) ^ (3 * (n + 1)) := by
  set ξ := 2 / 3 * (-x) ^ (3 / 2 : ℝ) with hξdef
  have hξ : 0 < ξ := by have : 0 < -x := by linarith
                        positivity
  have hX := nemesX_neg_rpow hx
  rw [← hξdef] at hX
  have hD : airyTheta x = airyThetaD x + ξ := by rw [airyThetaD]; ring
  have hsum : airyTheta x - (π / 4 + ξ * (1 + ∑ k ∈ Finset.range n,
      airyThetaCoeff k / x ^ (3 * (k + 1)))) = airyThetaD (nemesX ξ) - π / 4 +
      ∑ k ∈ Finset.range n, (-1) ^ k * nemesMoment k / (π * ξ ^ (2 * k + 1)) := by
    rw [hD, hX, mul_add, mul_one, Finset.mul_sum]
    have : ∀ k ∈ Finset.range n, ξ * (airyThetaCoeff k / x ^ (3 * (k + 1))) =
        -((-1) ^ k * nemesMoment k / (π * ξ ^ (2 * k + 1))) := fun k _ => by
      rw [← mul_div_assoc, ← hX, xi_mul_airyThetaCoeff hξ]
    rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib]; ring
  have hlast : ξ * airyThetaCoeff n / (-x) ^ (3 * (n + 1)) = nemesMoment n / (π * ξ ^ (2 * n + 1)) := by
    rw [← hX, neg_nemesX_pow hξ.le, airyThetaCoeff]
    have := Real.pi_pos
    field_simp
    ring
  rw [hsum, hlast]
  exact nemes_theta_bound hξ n

/-! ### The first coefficients, by uniqueness -/

/-- If `|∑_{j<n} e_j ξ^{−(2j+1)}| ≤ C ξ^{−(2n+1)}` for all large `ξ`, then all `e_j = 0`. -/
theorem odd_coeffs_eq_zero : ∀ (n : ℕ) (e : ℕ → ℝ) (C ξ0 : ℝ), 0 < ξ0 →
    (∀ ξ, ξ0 ≤ ξ → |∑ j ∈ Finset.range n, e j / ξ ^ (2 * j + 1)| ≤ C / ξ ^ (2 * n + 1)) →
    ∀ j < n, e j = 0 := by
  intro n
  induction n with
  | zero => intro e C ξ0 _ _ j hj; omega
  | succ n ih =>
    intro e C ξ0 hξ0 h
    have hsplit : ∀ ξ : ℝ, 0 < ξ → ∑ j ∈ Finset.range (n + 1), e j / ξ ^ (2 * j + 1) =
        e 0 / ξ + (∑ j ∈ Finset.range n, e (j + 1) / ξ ^ (2 * j + 1)) / ξ ^ 2 := fun ξ hξ => by
      rw [Finset.sum_range_succ', Finset.sum_div, add_comm]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun j _ => ?_
        field_simp; ring
    set S : ℝ → ℝ := fun ξ => ∑ j ∈ Finset.range n, e (j + 1) / ξ ^ (2 * j + 1) with hSdef
    have hS0 : Tendsto S atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.range n) fun j _ =>
        (tendsto_const_nhds (x := e (j + 1))).div_atTop
          (tendsto_pow_atTop (α := ℝ) (by omega : 2 * j + 1 ≠ 0))
      simpa using this
    have he0 : e 0 = 0 := by
      have hlim : Tendsto (fun ξ : ℝ => e 0 + S ξ / ξ) atTop (𝓝 (e 0)) := by
        have := (hS0.div_atTop tendsto_id).const_add (e 0)
        simpa using this
      have hlim0 : Tendsto (fun ξ : ℝ => e 0 + S ξ / ξ) atTop (𝓝 0) := by
        have hb : Tendsto (fun ξ : ℝ => |C| / ξ ^ (2 * n + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
        refine squeeze_zero_norm' ?_ hb
        filter_upwards [eventually_ge_atTop ξ0] with ξ hξ
        have hξp : 0 < ξ := lt_of_lt_of_le hξ0 hξ
        have h1 := h ξ hξ
        rw [hsplit ξ hξp] at h1
        have he : e 0 + S ξ / ξ = ξ * (e 0 / ξ + S ξ / ξ ^ 2) := by field_simp
        rw [Real.norm_eq_abs, he, abs_mul, abs_of_pos hξp]
        calc ξ * |e 0 / ξ + S ξ / ξ ^ 2| ≤ ξ * (C / ξ ^ (2 * (n + 1) + 1)) := by gcongr
          _ = C / ξ ^ (2 * n + 2) := by field_simp; ring
          _ ≤ |C| / ξ ^ (2 * n + 2) := by gcongr; exact le_abs_self C
      exact tendsto_nhds_unique hlim hlim0
    have hrest := ih (fun j => e (j + 1)) C ξ0 hξ0 fun ξ hξ => by
      have hξp : 0 < ξ := lt_of_lt_of_le hξ0 hξ
      have h1 := h ξ hξ
      rw [hsplit ξ hξp, he0, zero_div, zero_add, abs_div, abs_of_pos (by positivity : 0 < ξ ^ 2),
        div_le_iff₀ (by positivity)] at h1
      calc |S ξ| ≤ C / ξ ^ (2 * (n + 1) + 1) * ξ ^ 2 := h1
        _ = C / ξ ^ (2 * n + 1) := by field_simp; ring
    intro j hj
    cases j with
    | zero => exact he0
    | succ j => exact hrest j (by omega)

/-- DLMF's printed coefficients of 9.8.22. -/
noncomputable def airyThetaCoeffDLMF : ℕ → ℝ
  | 0 => 5 / 32
  | 1 => 1105 / 6144
  | 2 => 82825 / 65536
  | 3 => 1282031525 / 58720256
  | _ => 0

theorem nemesX_le_neg_one {ξ : ℝ} (hξ : 2 / 3 ≤ ξ) : nemesX ξ ≤ -1 := by
  have : 1 ≤ (3 / 2 * ξ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  unfold nemesX; linarith

theorem neg_nemesX_rpow_27 {ξ : ℝ} (hξ : 0 < ξ) :
    (-nemesX ξ) ^ (-27 / 2 : ℝ) = (2 / 3) ^ 9 / ξ ^ 9 := by
  rw [nemesX, neg_neg, ← Real.rpow_mul (by positivity)]
  rw [show (2 / 3 : ℝ) * (-27 / 2) = -((9 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_natCast]
  field_simp

/-- **The coefficients of 9.8.22**: `c_k = (9/4)^k m_{k−1}/π` are DLMF's
`5/32, 1105/6144, 82825/65536, 1282031525/58720256` (uniqueness against `dlmf_9_8_22`). -/
theorem airyThetaCoeff_eq_dlmf : ∀ k < 4, airyThetaCoeff k = airyThetaCoeffDLMF k := by
  obtain ⟨-, K, hK⟩ := dlmf_9_8_22
  set e : ℕ → ℝ := fun k =>
    (-1) ^ (k + 1) * (4 / 9) ^ (k + 1) * (airyThetaCoeffDLMF k - airyThetaCoeff k) with hedef
  have hb : ∀ ξ, 2 / 3 ≤ ξ → |∑ j ∈ Finset.range 4, e j / ξ ^ (2 * j + 1)| ≤
      (|K| * (2 / 3) ^ 9 + nemesMoment 4 / π) / ξ ^ (2 * 4 + 1) := by
    intro ξ hξ
    have hξp : 0 < ξ := by linarith
    have hp := Real.pi_pos
    have hB := hK (nemesX ξ) (nemesX_le_neg_one hξ)
    rw [nemesX_rpow hξp.le, neg_nemesX_rpow_27 hξp] at hB
    have hA := nemes_theta_bound hξp 4
    have hx3 : nemesX ξ ^ 3 = -(9 / 4 * ξ ^ 2) := by rw [← neg_nemesX_cube hξp.le]; ring
    have hθ : airyTheta (nemesX ξ) = airyThetaD (nemesX ξ) + ξ := by
      rw [airyThetaD, nemesX_rpow hξp.le]; ring
    set EA := airyThetaD (nemesX ξ) - π / 4 +
      ∑ k ∈ Finset.range 4, (-1) ^ k * nemesMoment k / (π * ξ ^ (2 * k + 1)) with hEA
    set EB := airyTheta (nemesX ξ) - (π / 4 + ξ * (1 + 5 / 32 / nemesX ξ ^ 3 +
      1105 / 6144 / nemesX ξ ^ 6 + 82825 / 65536 / nemesX ξ ^ 9 +
      1282031525 / 58720256 / nemesX ξ ^ 12)) with hEB
    have hS : ∑ j ∈ Finset.range 4, e j / ξ ^ (2 * j + 1) = EA - EB := by
      rw [hEA, hEB, hθ, hedef]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, airyThetaCoeffDLMF, airyThetaCoeff]
      rw [show nemesX ξ ^ 6 = (nemesX ξ ^ 3) ^ 2 by ring, show nemesX ξ ^ 9 = (nemesX ξ ^ 3) ^ 3 by ring,
        show nemesX ξ ^ 12 = (nemesX ξ ^ 3) ^ 4 by ring, hx3]
      field_simp
      ring
    rw [hS]
    have hEA' : |EA| ≤ nemesMoment 4 / (π * ξ ^ (2 * 4 + 1)) := by
      rw [abs_le]; norm_num at hA ⊢; constructor <;> linarith [hA.1, hA.2]
    have hEB' : |EB| ≤ |K| * ((2 / 3) ^ 9 / ξ ^ 9) :=
      hB.trans (by gcongr; exact le_abs_self K)
    calc |EA - EB| ≤ |EA| + |EB| := abs_sub _ _
      _ ≤ nemesMoment 4 / (π * ξ ^ (2 * 4 + 1)) + |K| * ((2 / 3) ^ 9 / ξ ^ 9) := add_le_add hEA' hEB'
      _ = (|K| * (2 / 3) ^ 9 + nemesMoment 4 / π) / ξ ^ (2 * 4 + 1) := by field_simp; ring
  have hz := odd_coeffs_eq_zero 4 e _ (2 / 3) (by norm_num) hb
  intro k hk
  have := hz k hk
  simp only [hedef, mul_eq_zero, pow_eq_zero_iff', neg_eq_zero, one_ne_zero, false_and,
    false_or] at this
  rcases this with h | h
  · norm_num at h
  · linarith

theorem airyThetaCoeff_vals : airyThetaCoeff 0 = 5 / 32 ∧ airyThetaCoeff 1 = 1105 / 6144 ∧
    airyThetaCoeff 2 = 82825 / 65536 ∧ airyThetaCoeff 3 = 1282031525 / 58720256 :=
  ⟨airyThetaCoeff_eq_dlmf 0 (by norm_num), airyThetaCoeff_eq_dlmf 1 (by norm_num),
    airyThetaCoeff_eq_dlmf 2 (by norm_num), airyThetaCoeff_eq_dlmf 3 (by norm_num)⟩

end Azurite.DLMF
