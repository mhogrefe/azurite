/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section9ComplexZeros
public import Azurite.Texts.DLMF.Chapter9.Section8Phase5

@[expose] public section

/-!
# The phase expansion for complex `ζ`

On the sector `|ℑζ| ≤ ℜζ`, Nemes's expansion of `Φ = nemesPhi` holds with the same moments
`m_k = ∫₀^∞ s^{2k} α(s) ds` as on the real axis, and the remainder after `N` terms is at most
`2m_N/(π|ζ|^{2N+1})` (from `|ζ² + s²| ≥ (|ζ|² + s²)/2`). In `v = 3ζ/2` this reads
`(3/2)(ζ + Φ(ζ)) = G₆(v) + O(|v|^{−11})`, the complex form of 9.8.22 to five terms.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- `1/(ζ² + s²) = ∑_{k<N} (−1)^k s^{2k}/ζ^{2k+2} + (−1)^N s^{2N}/(ζ^{2N}(ζ² + s²))`. -/
theorem inv_sq_add_sq_expandC {ζ : ℂ} (hζ : ζ ≠ 0) {s : ℝ} (hd : ζ ^ 2 + (s : ℂ) ^ 2 ≠ 0)
    (N : ℕ) :
    1 / (ζ ^ 2 + (s : ℂ) ^ 2) = ∑ k ∈ Finset.range N, (-1) ^ k * (s : ℂ) ^ (2 * k) / ζ ^ (2 * k + 2) +
      (-1) ^ N * (s : ℂ) ^ (2 * N) / (ζ ^ (2 * N) * (ζ ^ 2 + (s : ℂ) ^ 2)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    field_simp
    ring

theorem sector_ne_zero_denom {ζ : ℂ} (h : ζ ∈ nemesSector) (s : ℝ) : ζ ^ 2 + (s : ℂ) ^ 2 ≠ 0 := by
  have := sector_N_pos h.1 h.2 s
  intro h0; rw [h0, norm_zero] at this; norm_num at this

/-- `1/|ζ² + s²| ≤ 2/(|ζ|² + s²)` on the sector. -/
theorem norm_inv_sq_add_le {ζ : ℂ} (h : ζ ∈ nemesSector) (s : ℝ) :
    1 / ‖ζ ^ 2 + (s : ℂ) ^ 2‖ ≤ 2 / (‖ζ‖ ^ 2 + s ^ 2) := by
  have hD := sector_D_pos h.2 s
  have hN := sector_N_pos h.1 h.2 s
  have hn : 0 < ‖ζ ^ 2 + (s : ℂ) ^ 2‖ := by
    rcases (norm_nonneg (ζ ^ 2 + (s : ℂ) ^ 2)).lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at hN; norm_num at hN
  have h2 := two_normSq_sq_add_ge h.1 s
  rw [div_le_div_iff₀ hn hD]
  -- `D² ≤ 2N²` gives `D ≤ √2 N ≤ 2N`
  nlinarith [sq_nonneg (‖ζ ^ 2 + (s : ℂ) ^ 2‖ - (‖ζ‖ ^ 2 + s ^ 2))]

/-- The complex remainder integral `∫₀^∞ s^{2N} α(s)/(ζ² + s²) ds`. -/
noncomputable def nemesRemIntC (N : ℕ) (ζ : ℂ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), ((s ^ (2 * N) * nemesAlpha s : ℝ) : ℂ) / (ζ ^ 2 + (s : ℂ) ^ 2)

theorem integrableOn_nemesRemC {ζ : ℂ} (h : ζ ∈ nemesSector) (N : ℕ) :
    IntegrableOn (fun s : ℝ => ((s ^ (2 * N) * nemesAlpha s : ℝ) : ℂ) / (ζ ^ 2 + (s : ℂ) ^ 2))
      (Ioi 0) := by
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 h.2
  refine (((integrableOn_pow_mul_nemesAlpha (2 * N)).const_mul (2 / ‖ζ‖ ^ 2))).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.div ?_ (by fun_prop) fun s _ => sector_ne_zero_denom h s
    exact continuous_ofReal.comp_continuousOn ((continuous_pow _).continuousOn.mul
      (continuousOn_nemesAlpha.mono Ioi_subset_Ici_self))
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s (hs : 0 < s) => ?_)
    have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
    have hm : 0 ≤ s ^ (2 * N) * nemesAlpha s := mul_nonneg (pow_nonneg hs0 _) (nemesAlpha_nonneg hs0)
    rw [norm_div, norm_real, Real.norm_of_nonneg hm, div_eq_mul_one_div]
    calc s ^ (2 * N) * nemesAlpha s * (1 / ‖ζ ^ 2 + (s : ℂ) ^ 2‖) ≤
        s ^ (2 * N) * nemesAlpha s * (2 / (‖ζ‖ ^ 2 + s ^ 2)) :=
          mul_le_mul_of_nonneg_left (norm_inv_sq_add_le h s) hm
      _ ≤ s ^ (2 * N) * nemesAlpha s * (2 / ‖ζ‖ ^ 2) := by
          gcongr; nlinarith [sq_nonneg s]
      _ = 2 / ‖ζ‖ ^ 2 * (s ^ (2 * N) * nemesAlpha s) := by ring

theorem norm_nemesRemIntC_le {ζ : ℂ} (h : ζ ∈ nemesSector) (N : ℕ) :
    ‖nemesRemIntC N ζ‖ ≤ 2 * nemesMoment N / ‖ζ‖ ^ 2 := by
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 h.2
  have hb := norm_integral_le_of_norm_le
    (f := fun s : ℝ => ((s ^ (2 * N) * nemesAlpha s : ℝ) : ℂ) / (ζ ^ 2 + (s : ℂ) ^ 2))
    ((integrableOn_pow_mul_nemesAlpha (2 * N)).const_mul (2 / ‖ζ‖ ^ 2))
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s (hs : 0 < s) => by
      have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
      have hm : 0 ≤ s ^ (2 * N) * nemesAlpha s :=
        mul_nonneg (pow_nonneg hs0 _) (nemesAlpha_nonneg hs0)
      rw [norm_div, norm_real, Real.norm_of_nonneg hm, div_eq_mul_one_div]
      calc s ^ (2 * N) * nemesAlpha s * (1 / ‖ζ ^ 2 + (s : ℂ) ^ 2‖) ≤
          s ^ (2 * N) * nemesAlpha s * (2 / (‖ζ‖ ^ 2 + s ^ 2)) :=
            mul_le_mul_of_nonneg_left (norm_inv_sq_add_le h s) hm
        _ ≤ s ^ (2 * N) * nemesAlpha s * (2 / ‖ζ‖ ^ 2) := by
            gcongr; nlinarith [sq_nonneg s]
        _ = 2 / ‖ζ‖ ^ 2 * (s ^ (2 * N) * nemesAlpha s) := by ring))
  rw [integral_const_mul] at hb
  rw [nemesRemIntC]
  refine hb.trans_eq ?_
  rw [nemesMoment]; ring

/-- **The expansion with exact remainder, complex form**. -/
theorem nemesPhi_expand {ζ : ℂ} (h : ζ ∈ nemesSector) (N : ℕ) :
    nemesPhi ζ = -∑ k ∈ Finset.range N, (-1) ^ k * (nemesMoment k : ℂ) / (π * ζ ^ (2 * k + 1)) -
      (-1) ^ N * ζ * nemesRemIntC N ζ / (π * ζ ^ (2 * N)) := by
  have hζ := h.2
  rw [nemesPhi_eq_integral h]
  have hpt : ∀ s : ℝ, (nemesAlpha s : ℂ) * nemesK ζ s =
      ∑ k ∈ Finset.range N, ζ * (-1) ^ k / ζ ^ (2 * k + 2) * ((s ^ (2 * k) * nemesAlpha s : ℝ) : ℂ) +
        (-1) ^ N * ζ / ζ ^ (2 * N) *
          (((s ^ (2 * N) * nemesAlpha s : ℝ) : ℂ) / (ζ ^ 2 + (s : ℂ) ^ 2)) := fun s => by
    have hd := sector_ne_zero_denom h s
    rw [nemesK, div_eq_mul_one_div ζ, inv_sq_add_sq_expandC hζ hd N, mul_add, mul_add,
      Finset.mul_sum, Finset.mul_sum]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · field_simp
  simp_rw [hpt]
  have hint : ∀ k, Integrable (fun s : ℝ => ((s ^ (2 * k) * nemesAlpha s : ℝ) : ℂ))
      (volume.restrict (Ioi 0)) := fun k => (integrableOn_pow_mul_nemesAlpha (2 * k)).ofReal
  rw [integral_add (integrable_finsetSum _ fun k _ => (hint k).const_mul _)
      ((integrableOn_nemesRemC h N).const_mul _),
    integral_finsetSum _ fun k _ => (hint k).const_mul _, integral_const_mul]
  simp_rw [integral_const_mul, integral_complex_ofReal]
  rw [← nemesRemIntC]
  unfold nemesMoment
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [mul_add, Finset.mul_sum, ← Finset.sum_neg_distrib, sub_eq_add_neg]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
    ring
  · field_simp

/-- **Remainder bound**: `|Φ(ζ) + ∑_{k<N} (−1)^k m_k/(πζ^{2k+1})| ≤ 2m_N/(π|ζ|^{2N+1})`. -/
theorem norm_nemesPhi_rem_le {ζ : ℂ} (h : ζ ∈ nemesSector) (N : ℕ) :
    ‖nemesPhi ζ + ∑ k ∈ Finset.range N, (-1) ^ k * (nemesMoment k : ℂ) / (π * ζ ^ (2 * k + 1))‖ ≤
      2 * nemesMoment N / (π * ‖ζ‖ ^ (2 * N + 1)) := by
  have hζ := h.2
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  have hp := Real.pi_pos
  rw [nemesPhi_expand h N, show ∀ a b : ℂ, -a - b + a = -b from fun a b => by ring,
    norm_neg, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_real, Real.norm_eq_abs, abs_of_pos hp, norm_pow]
  have hb := norm_nemesRemIntC_le h N
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc ‖ζ‖ * ‖nemesRemIntC N ζ‖ * (π * ‖ζ‖ ^ (2 * N + 1)) ≤
      ‖ζ‖ * (2 * nemesMoment N / ‖ζ‖ ^ 2) * (π * ‖ζ‖ ^ (2 * N + 1)) := by gcongr
    _ = 2 * nemesMoment N * (π * ‖ζ‖ ^ (2 * N)) := by field_simp; ring

/-! ### `t = G₆(v) + O(|v|^{−11})` -/

/-- `G₆(w) = w + a₁/w + a₃/w³ + a₅/w⁵ + a₇/w⁷ + a₉/w⁹` over `ℂ`. -/
noncomputable def phaseG6C (a₁ a₃ a₅ a₇ a₉ w : ℂ) : ℂ :=
  w + a₁ / w + a₃ / w ^ 3 + a₅ / w ^ 5 + a₇ / w ^ 7 + a₉ / w ^ 9

theorem nemesMoment_eq (k : ℕ) : nemesMoment k = π * (4 / 9) ^ (k + 1) * airyThetaCoeff k := by
  have := Real.pi_pos
  have hab : (4 / 9 : ℝ) ^ (k + 1) * (9 / 4) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
  calc nemesMoment k = π * ((4 / 9) ^ (k + 1) * (9 / 4) ^ (k + 1)) * nemesMoment k / π := by
        rw [hab]; field_simp
    _ = _ := by rw [airyThetaCoeff]; ring

/-- **9.8.22 to five terms, complex form**: `(3/2)(ζ + Φ(ζ)) = G₆(3ζ/2) + O(|ζ|^{−11})`. -/
theorem norm_airyThetaC_G_le {ζ : ℂ} (h : ζ ∈ nemesSector) :
    ‖3 / 2 * (ζ + nemesPhi ζ) - phaseG6C (-(5 / 32)) (1105 / 6144) (-(82825 / 65536))
      (1282031525 / 58720256) (-(1683480621875 / 2415919104)) (3 / 2 * ζ)‖ ≤
      3 * nemesMoment 5 / (π * ‖ζ‖ ^ 11) := by
  have hζ := h.2
  have hb := norm_nemesPhi_rem_le h 5
  obtain ⟨c0, c1, c2, c3⟩ := airyThetaCoeff_vals
  have c4 := airyThetaCoeff_four
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e : 3 / 2 * (ζ + nemesPhi ζ) - phaseG6C (-(5 / 32)) (1105 / 6144) (-(82825 / 65536))
      (1282031525 / 58720256) (-(1683480621875 / 2415919104)) (3 / 2 * ζ) =
      3 / 2 * (nemesPhi ζ + ∑ k ∈ Finset.range 5,
        (-1) ^ k * (nemesMoment k : ℂ) / (π * ζ ^ (2 * k + 1))) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, nemesMoment_eq, c0, c1, c2, c3, c4]
    unfold phaseG6C
    push_cast
    field_simp
    ring
  rw [e, norm_mul]
  calc ‖(3 / 2 : ℂ)‖ * ‖nemesPhi ζ + ∑ k ∈ Finset.range 5,
        (-1) ^ k * (nemesMoment k : ℂ) / (π * ζ ^ (2 * k + 1))‖ ≤
      3 / 2 * (2 * nemesMoment 5 / (π * ‖ζ‖ ^ (2 * 5 + 1))) := by
        gcongr
        · norm_num
    _ = 3 * nemesMoment 5 / (π * ‖ζ‖ ^ 11) := by ring

end Azurite.DLMF

