/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section8NemesQD
public import Azurite.Texts.DLMF.Chapter9.Section8NemesBound

@[expose] public section

/-!
# Error bounds for the phase expansion 9.8.23 (Nemes 2021, Theorem 2.1)

From `nemes_phi_repr`: `ϕ(x) − ⅔(−x)^{3/2} + π/4 = ∑_{k<N} (−1)^k μ_k/(π ξ^{2k+1}) + R_N`,
`μ_k = ∫₀^∞ s^{2k} β(s) ds`, `0 ≤ (−1)^N R_N ≤ μ_N/(π ξ^{2N+1})`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### The weight `β` -/

theorem nemesBeta_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ nemesBeta s :=
  Real.arctan_nonneg.2 (div_nonneg (by linarith [airyAiD_nemesR_neg hs])
    (airyBiD_nemesR_pos hs).le)

theorem nemesBeta_le_pi_div_two (s : ℝ) : nemesBeta s ≤ π / 2 :=
  (Real.arctan_lt_pi_div_two _).le

theorem nemesR_le {s : ℝ} (hs : 1 ≤ s) : nemesR s ≤ 3 / 2 * s :=
  Real.rpow_le_self_of_one_le (by linarith) (by norm_num)

/-- `β(s) ≤ 3s e^{−s}/(2√π Bi′(0))` for `s ≥ 1`. -/
theorem nemesBeta_le_exp {s : ℝ} (hs : 1 ≤ s) :
    nemesBeta s ≤ 3 * s * Real.exp (-s) / (2 * Real.sqrt π * Airy.BiD 0) := by
  have hs0 : 0 ≤ s := by linarith
  have hA := airyAiD_nemesR_neg hs0
  have hB := airyBiD_nemesR_pos hs0
  have hr := one_le_nemesR hs
  have hB0 := airyBiD_zero_pos
  have hBge : Airy.BiD 0 ≤ Airy.BiD (nemesR s) := airyBiD_ge (nemesR_nonneg hs0)
  have hAle := dlmf_9_7_15_AiD (by linarith : 0 < nemesR s)
  rw [airyAiDPref, airyXi_nemesR hs0, abs_of_neg hA] at hAle
  have hr4 : nemesR s ^ (1 / 4 : ℝ) ≤ nemesR s := Real.rpow_le_self_of_one_le hr (by norm_num)
  have hrs := nemesR_le hs
  have h7 : 1 + 7 / (72 * s) ≤ 2 := by
    have : 7 / (72 * s) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hsp := Real.sqrt_pos.2 Real.pi_pos
  have hP : 0 ≤ -Airy.AiD (nemesR s) := by linarith
  calc nemesBeta s ≤ -Airy.AiD (nemesR s) / Airy.BiD (nemesR s) :=
        Real.arctan_le_self (div_nonneg hP hB.le)
    _ ≤ -Airy.AiD (nemesR s) / Airy.BiD 0 := div_le_div_of_nonneg_left hP hB0 hBge
    _ ≤ nemesR s ^ (1 / 4 : ℝ) * Real.exp (-s) / (2 * Real.sqrt π) * 2 / Airy.BiD 0 := by
        gcongr
        exact hAle.trans (mul_le_mul_of_nonneg_left h7 (by positivity))
    _ ≤ 3 / 2 * s * Real.exp (-s) / (2 * Real.sqrt π) * 2 / Airy.BiD 0 := by
        gcongr; exact hr4.trans hrs
    _ = 3 * s * Real.exp (-s) / (2 * Real.sqrt π * Airy.BiD 0) := by field_simp

/-- The constant in `β(s) ≤ K(1 + s)e^{−s}`. -/
noncomputable def nemesKβ : ℝ := max (π / 2 * Real.exp 1) (3 / (2 * Real.sqrt π * Airy.BiD 0))

theorem nemesBeta_le {s : ℝ} (hs : 0 ≤ s) : nemesBeta s ≤ nemesKβ * ((1 + s) * Real.exp (-s)) := by
  have he := Real.exp_pos (-s)
  rcases le_or_gt 1 s with h | h
  · calc nemesBeta s ≤ 3 * s * Real.exp (-s) / (2 * Real.sqrt π * Airy.BiD 0) := nemesBeta_le_exp h
      _ = 3 / (2 * Real.sqrt π * Airy.BiD 0) * (s * Real.exp (-s)) := by ring
      _ ≤ nemesKβ * (s * Real.exp (-s)) := by gcongr; exact le_max_right _ _
      _ ≤ nemesKβ * ((1 + s) * Real.exp (-s)) := by
          have hK : 0 ≤ nemesKβ := le_trans (by positivity) (le_max_left _ _)
          gcongr; linarith
  · calc nemesBeta s ≤ π / 2 := nemesBeta_le_pi_div_two s
      _ = π / 2 * Real.exp 1 * Real.exp (-1) := by simp [mul_assoc, ← Real.exp_add]
      _ ≤ π / 2 * Real.exp 1 * ((1 + s) * Real.exp (-s)) := by
          gcongr
          calc Real.exp (-1) ≤ Real.exp (-s) := Real.exp_le_exp.2 (by linarith)
            _ ≤ (1 + s) * Real.exp (-s) := le_mul_of_one_le_left he.le (by linarith)
      _ ≤ nemesKβ * ((1 + s) * Real.exp (-s)) := by gcongr; exact le_max_left _ _

theorem integrableOn_pow_mul_nemesBeta (n : ℕ) :
    IntegrableOn (fun s : ℝ => s ^ n * nemesBeta s) (Ioi 0) := by
  have hi : IntegrableOn (fun s : ℝ => nemesKβ * (s ^ n * Real.exp (-s) +
      s ^ (n + 1) * Real.exp (-s))) (Ioi 0) :=
    ((nemes_integrableOn_pow_mul_exp n).add (nemes_integrableOn_pow_mul_exp (n + 1))).const_mul _
  refine hi.mono' ?_ ?_
  · exact ((continuous_pow n).continuousOn.mul (continuousOn_nemesBeta.mono
      Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hs0 n) (nemesBeta_nonneg hs0))]
    calc s ^ n * nemesBeta s ≤ s ^ n * (nemesKβ * ((1 + s) * Real.exp (-s))) := by
          gcongr; exact nemesBeta_le hs0
      _ = nemesKβ * (s ^ n * Real.exp (-s) + s ^ (n + 1) * Real.exp (-s)) := by ring

/-! ### Moments and the expansion -/

/-- `μ_k = ∫₀^∞ s^{2k} β(s) ds`. -/
noncomputable def nemesMomentD (k : ℕ) : ℝ := ∫ s in Ioi (0 : ℝ), s ^ (2 * k) * nemesBeta s

theorem nemesMomentD_nonneg (k : ℕ) : 0 ≤ nemesMomentD k :=
  setIntegral_nonneg measurableSet_Ioi fun _ hs =>
    mul_nonneg (pow_nonneg (le_of_lt hs) _) (nemesBeta_nonneg (le_of_lt hs))

/-- `J_N(ξ) = ∫₀^∞ s^{2N} β(s)/(ξ² + s²) ds`. -/
noncomputable def nemesRemIntD (N : ℕ) (ξ : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), s ^ (2 * N) * nemesBeta s / (ξ ^ 2 + s ^ 2)

theorem integrableOn_nemesRemD {ξ : ℝ} (hξ : 0 < ξ) (N : ℕ) :
    IntegrableOn (fun s : ℝ => s ^ (2 * N) * nemesBeta s / (ξ ^ 2 + s ^ 2)) (Ioi 0) := by
  refine ((integrableOn_pow_mul_nemesBeta (2 * N)).div_const (ξ ^ 2)).mono' ?_ ?_
  · refine (ContinuousOn.div ((continuous_pow _).continuousOn.mul (continuousOn_nemesBeta.mono
      Ioi_subset_Ici_self)) (by fun_prop) fun s _ => by positivity).aestronglyMeasurable
      measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
    have hn : 0 ≤ s ^ (2 * N) * nemesBeta s := mul_nonneg (pow_nonneg hs0 _) (nemesBeta_nonneg hs0)
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left hn (by positivity) (by nlinarith)

theorem nemesRemIntD_nonneg {ξ : ℝ} (hξ : 0 < ξ) (N : ℕ) : 0 ≤ nemesRemIntD N ξ :=
  setIntegral_nonneg measurableSet_Ioi fun s hs => by
    have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
    have := nemesBeta_nonneg hs0
    positivity

theorem nemesRemIntD_le {ξ : ℝ} (hξ : 0 < ξ) (N : ℕ) :
    nemesRemIntD N ξ ≤ nemesMomentD N / ξ ^ 2 := by
  rw [nemesMomentD, ← integral_div]
  refine setIntegral_mono_on (integrableOn_nemesRemD hξ N)
    ((integrableOn_pow_mul_nemesBeta (2 * N)).div_const _) measurableSet_Ioi fun s hs => ?_
  have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
  have hn : 0 ≤ s ^ (2 * N) * nemesBeta s := mul_nonneg (pow_nonneg hs0 _) (nemesBeta_nonneg hs0)
  exact div_le_div_of_nonneg_left hn (by positivity) (by nlinarith)

/-- **The expansion with exact remainder**: `ϕ(x) − ⅔(−x)^{3/2} + π/4 =
∑_{k<N} (−1)^k μ_k/(π ξ^{2k+1}) + (−1)^N ξ J_N(ξ)/(π ξ^{2N})`. -/
theorem nemes_phi_expand {ξ : ℝ} (hξ : 0 < ξ) (N : ℕ) :
    airyPhiD (nemesX ξ) + π / 4 =
      ∑ k ∈ Finset.range N, (-1) ^ k * nemesMomentD k / (π * ξ ^ (2 * k + 1)) +
        (-1) ^ N * ξ * nemesRemIntD N ξ / (π * ξ ^ (2 * N)) := by
  rw [nemes_phi_repr hξ]
  have hpt : ∀ s : ℝ, nemesBeta s / (ξ ^ 2 + s ^ 2) =
      ∑ k ∈ Finset.range N, (-1) ^ k / ξ ^ (2 * k + 2) * (s ^ (2 * k) * nemesBeta s) +
        (-1) ^ N / ξ ^ (2 * N) * (s ^ (2 * N) * nemesBeta s / (ξ ^ 2 + s ^ 2)) := fun s => by
    rw [div_eq_mul_one_div, inv_sq_add_sq_expand hξ s N, mul_add, Finset.mul_sum]
    have hd : 0 < ξ ^ 2 + s ^ 2 := by positivity
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · field_simp
  simp_rw [hpt]
  rw [integral_add (integrable_finsetSum _ fun k _ =>
      (integrableOn_pow_mul_nemesBeta (2 * k)).const_mul _)
      ((integrableOn_nemesRemD hξ N).const_mul _),
    integral_finsetSum _ fun k _ => (integrableOn_pow_mul_nemesBeta (2 * k)).const_mul _,
    integral_const_mul]
  simp_rw [integral_const_mul]
  rw [nemesRemIntD]
  unfold nemesMomentD
  have hp := Real.pi_pos
  rw [mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
    ring
  · field_simp

/-- **Nemes 2021, Theorem 2.1 for `ϕ`** (in `ξ`). -/
theorem nemes_phi_bound {ξ : ℝ} (hξ : 0 < ξ) (N : ℕ) :
    0 ≤ (-1) ^ N * (airyPhiD (nemesX ξ) + π / 4 -
        ∑ k ∈ Finset.range N, (-1) ^ k * nemesMomentD k / (π * ξ ^ (2 * k + 1))) ∧
      (-1) ^ N * (airyPhiD (nemesX ξ) + π / 4 -
        ∑ k ∈ Finset.range N, (-1) ^ k * nemesMomentD k / (π * ξ ^ (2 * k + 1))) ≤
        nemesMomentD N / (π * ξ ^ (2 * N + 1)) := by
  rw [nemes_phi_expand hξ N]
  have hp := Real.pi_pos
  have h0 := nemesRemIntD_nonneg hξ N
  have h1 := nemesRemIntD_le hξ N
  have hsq : ((-1 : ℝ) ^ N) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have he : (-1) ^ N * (∑ k ∈ Finset.range N, (-1) ^ k * nemesMomentD k / (π * ξ ^ (2 * k + 1)) +
      (-1) ^ N * ξ * nemesRemIntD N ξ / (π * ξ ^ (2 * N)) -
      ∑ k ∈ Finset.range N, (-1) ^ k * nemesMomentD k / (π * ξ ^ (2 * k + 1))) =
      ξ * nemesRemIntD N ξ / (π * ξ ^ (2 * N)) := by
    field_simp; linear_combination (ξ * nemesRemIntD N ξ) * hsq
  rw [he]
  constructor
  · positivity
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [le_div_iff₀ (by positivity)] at h1
    have : 0 < π * ξ ^ (2 * N) := by positivity
    calc ξ * nemesRemIntD N ξ * (π * ξ ^ (2 * N + 1)) =
        (nemesRemIntD N ξ * ξ ^ 2) * (π * ξ ^ (2 * N)) := by ring
      _ ≤ nemesMomentD N * (π * ξ ^ (2 * N)) := by gcongr

/-! ### Back to `x` -/

/-- The coefficient of `x^{−3(k+1)}` in 9.8.23: `c̃_{k+1} = −(9/4)^{k+1} μ_k/π`. -/
noncomputable def airyPhiCoeff (k : ℕ) : ℝ := -((9 / 4) ^ (k + 1) * nemesMomentD k / π)

theorem airyPhiCoeff_nonpos (k : ℕ) : airyPhiCoeff k ≤ 0 := by
  have := nemesMomentD_nonneg k; have := Real.pi_pos; unfold airyPhiCoeff
  have : 0 ≤ (9 / 4 : ℝ) ^ (k + 1) * nemesMomentD k / π := by positivity
  linarith

theorem xi_mul_airyPhiCoeff {ξ : ℝ} (hξ : 0 < ξ) (k : ℕ) :
    ξ * airyPhiCoeff k / nemesX ξ ^ (3 * (k + 1)) =
      (-1) ^ k * nemesMomentD k / (π * ξ ^ (2 * k + 1)) := by
  rw [xi_div_nemesX_pow hξ, airyPhiCoeff]
  have := Real.pi_pos
  have hab : (4 / 9 : ℝ) ^ (k + 1) * (9 / 4) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
  field_simp
  linear_combination ((-1) ^ k * nemesMomentD k) * hab

/-- **DLMF §9.8(iv), 9.8.23 error bound** (Nemes 2021, Theorem 2.1): for `x < 0` and every `n`,
with `ζ = ⅔(−x)^{3/2}` and `ϕ(x) = −π/4 + ζ(1 + ∑_{k<n} c̃_{k+1} x^{−3(k+1)}) + ε_n(x)`, the
remainder `ε_n` has the sign of the first neglected term `ζ c̃_{n+1} x^{−3(n+1)}` and does not
exceed it in absolute value. The `c̃_k` are all negative (`airyPhiCoeff_nonpos`) and the first
four are the listed ones (`airyPhiCoeff_vals`). -/
theorem dlmf_9_8_23_bound {x : ℝ} (hx : x < 0) (n : ℕ) :
    0 ≤ (-1) ^ n * (airyPhi x - (-(π / 4) + 2 / 3 * (-x) ^ (3 / 2 : ℝ) *
        (1 + ∑ k ∈ Finset.range n, airyPhiCoeff k / x ^ (3 * (k + 1))))) ∧
      (-1) ^ n * (airyPhi x - (-(π / 4) + 2 / 3 * (-x) ^ (3 / 2 : ℝ) *
        (1 + ∑ k ∈ Finset.range n, airyPhiCoeff k / x ^ (3 * (k + 1))))) ≤
        2 / 3 * (-x) ^ (3 / 2 : ℝ) * (-airyPhiCoeff n) / (-x) ^ (3 * (n + 1)) := by
  set ξ := 2 / 3 * (-x) ^ (3 / 2 : ℝ) with hξdef
  have hξ : 0 < ξ := by have : 0 < -x := by linarith
                        positivity
  have hX := nemesX_neg_rpow hx
  rw [← hξdef] at hX
  have hD : airyPhi x = airyPhiD x + ξ := by rw [airyPhiD]; ring
  have hsum : airyPhi x - (-(π / 4) + ξ * (1 + ∑ k ∈ Finset.range n,
      airyPhiCoeff k / x ^ (3 * (k + 1)))) = airyPhiD (nemesX ξ) + π / 4 -
      ∑ k ∈ Finset.range n, (-1) ^ k * nemesMomentD k / (π * ξ ^ (2 * k + 1)) := by
    rw [hD, hX, mul_add, mul_one, Finset.mul_sum]
    have : ∀ k ∈ Finset.range n, ξ * (airyPhiCoeff k / x ^ (3 * (k + 1))) =
        (-1) ^ k * nemesMomentD k / (π * ξ ^ (2 * k + 1)) := fun k _ => by
      rw [← mul_div_assoc, ← hX, xi_mul_airyPhiCoeff hξ]
    rw [Finset.sum_congr rfl this]; ring
  have hlast : ξ * (-airyPhiCoeff n) / (-x) ^ (3 * (n + 1)) =
      nemesMomentD n / (π * ξ ^ (2 * n + 1)) := by
    rw [← hX, neg_nemesX_pow hξ.le, airyPhiCoeff, neg_neg]
    have := Real.pi_pos
    field_simp
    ring
  rw [hsum, hlast]
  exact nemes_phi_bound hξ n

/-! ### The first coefficients, by uniqueness -/

/-- DLMF's printed coefficients of 9.8.23. -/
noncomputable def airyPhiCoeffDLMF : ℕ → ℝ
  | 0 => -(7 / 32)
  | 1 => -(1463 / 6144)
  | 2 => -(495271 / 327680)
  | 3 => -(206530429 / 8388608)
  | _ => 0

/-- **The coefficients of 9.8.23**: `c̃_k = −(9/4)^k μ_{k−1}/π` are DLMF's
`−7/32, −1463/6144, −495271/327680, −206530429/8388608`. -/
theorem airyPhiCoeff_eq_dlmf : ∀ k < 4, airyPhiCoeff k = airyPhiCoeffDLMF k := by
  obtain ⟨-, K, hK⟩ := dlmf_9_8_23
  set e : ℕ → ℝ := fun k =>
    (-1) ^ (k + 1) * (4 / 9) ^ (k + 1) * (airyPhiCoeffDLMF k - airyPhiCoeff k) with hedef
  have hb : ∀ ξ, 2 / 3 ≤ ξ → |∑ j ∈ Finset.range 4, e j / ξ ^ (2 * j + 1)| ≤
      (|K| * (2 / 3) ^ 9 + nemesMomentD 4 / π) / ξ ^ (2 * 4 + 1) := by
    intro ξ hξ
    have hξp : 0 < ξ := by linarith
    have hp := Real.pi_pos
    have hB := hK (nemesX ξ) (nemesX_le_neg_one hξ)
    rw [nemesX_rpow hξp.le, neg_nemesX_rpow_27 hξp] at hB
    have hA := nemes_phi_bound hξp 4
    have hx3 : nemesX ξ ^ 3 = -(9 / 4 * ξ ^ 2) := by rw [← neg_nemesX_cube hξp.le]; ring
    have hθ : airyPhi (nemesX ξ) = airyPhiD (nemesX ξ) + ξ := by
      rw [airyPhiD, nemesX_rpow hξp.le]; ring
    set EA := airyPhiD (nemesX ξ) + π / 4 -
      ∑ k ∈ Finset.range 4, (-1) ^ k * nemesMomentD k / (π * ξ ^ (2 * k + 1)) with hEA
    set EB := airyPhi (nemesX ξ) - (-(π / 4) + ξ * (1 - 7 / 32 / nemesX ξ ^ 3 -
      1463 / 6144 / nemesX ξ ^ 6 - 495271 / 327680 / nemesX ξ ^ 9 -
      206530429 / 8388608 / nemesX ξ ^ 12)) with hEB
    have hS : ∑ j ∈ Finset.range 4, e j / ξ ^ (2 * j + 1) = EA - EB := by
      rw [hEA, hEB, hθ, hedef]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, airyPhiCoeffDLMF, airyPhiCoeff]
      rw [show nemesX ξ ^ 6 = (nemesX ξ ^ 3) ^ 2 by ring,
        show nemesX ξ ^ 9 = (nemesX ξ ^ 3) ^ 3 by ring,
        show nemesX ξ ^ 12 = (nemesX ξ ^ 3) ^ 4 by ring, hx3]
      field_simp
      ring
    rw [hS]
    have hEA' : |EA| ≤ nemesMomentD 4 / (π * ξ ^ (2 * 4 + 1)) := by
      rw [abs_le]; norm_num at hA ⊢; constructor <;> linarith [hA.1, hA.2]
    have hEB' : |EB| ≤ |K| * ((2 / 3) ^ 9 / ξ ^ 9) :=
      hB.trans (by gcongr; exact le_abs_self K)
    calc |EA - EB| ≤ |EA| + |EB| := abs_sub _ _
      _ ≤ nemesMomentD 4 / (π * ξ ^ (2 * 4 + 1)) + |K| * ((2 / 3) ^ 9 / ξ ^ 9) :=
          add_le_add hEA' hEB'
      _ = (|K| * (2 / 3) ^ 9 + nemesMomentD 4 / π) / ξ ^ (2 * 4 + 1) := by field_simp; ring
  have hz := odd_coeffs_eq_zero 4 e _ (2 / 3) (by norm_num) hb
  intro k hk
  have := hz k hk
  simp only [hedef, mul_eq_zero, pow_eq_zero_iff', neg_eq_zero, one_ne_zero, false_and,
    false_or] at this
  rcases this with h | h
  · norm_num at h
  · linarith

theorem airyPhiCoeff_vals : airyPhiCoeff 0 = -(7 / 32) ∧ airyPhiCoeff 1 = -(1463 / 6144) ∧
    airyPhiCoeff 2 = -(495271 / 327680) ∧ airyPhiCoeff 3 = -(206530429 / 8388608) :=
  ⟨airyPhiCoeff_eq_dlmf 0 (by norm_num), airyPhiCoeff_eq_dlmf 1 (by norm_num),
    airyPhiCoeff_eq_dlmf 2 (by norm_num), airyPhiCoeff_eq_dlmf 3 (by norm_num)⟩

end Azurite.DLMF
