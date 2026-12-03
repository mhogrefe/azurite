/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schneider.Rectangular

@[expose] public section

/-!
# The lattice of a modulus

For `0 < b < 1` let `t = AGM(1, b) / AGM(1, √(1 − b²))` (`modT b`).  The rectangular lattice
`ℤ + itℤ` then has, with `a = π / AGM(1, b)`,

  `e₁ = a²(1 + b²)/3`, `e₂ = a²(1 − 2b²)/3`, `e₃ = a²(b² − 2)/3`   (`rect_invariants`).

Proof: by `AGM_real`, `AGM_imag` and homogeneity the lattice has
`t = AGM(1, β)/AGM(1, √(1 − β²))` for `β = √(e₁ − e₂)/√(e₁ − e₃) ∈ (0, 1)`, and
`x ↦ AGM(1, x)/AGM(1, √(1 − x²))` is strictly increasing on `(0, 1)` (`modT_strictMono`; the
AGM is strictly increasing by Gauss's integral, `AGM_one_lt`), so `β = b`.
-/

namespace Azurite.Schneider

open Set MeasureTheory Azurite.Chudnovsky

theorem AGM_one_pos' {x : ℝ} (hx : 0 < x) : 0 < BZ.AGM 1 x :=
  lt_of_lt_of_le (lt_min one_pos hx) (BZ.min_le_AGM one_pos hx)

/-- **The AGM is strictly increasing** (in its second argument). -/
theorem AGM_one_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) : BZ.AGM 1 x < BZ.AGM 1 y := by
  have hy : 0 < y := hx.trans hxy
  have hJ : BZ.agmIntegral 1 y < BZ.agmIntegral 1 x := by
    have hix := (BZ.integrable_agmKernel one_pos hx).integrableOn (s := Ioi (0 : ℝ))
    have hiy := (BZ.integrable_agmKernel one_pos hy).integrableOn (s := Ioi (0 : ℝ))
    have hpos : ∀ s : ℝ, 0 < BZ.agmKernel 1 x s - BZ.agmKernel 1 y s := by
      intro s
      rw [sub_pos]
      unfold BZ.agmKernel
      have h1 : 0 < (s ^ 2 + 1 ^ 2) * (s ^ 2 + x ^ 2) := by positivity
      have h2 : (s ^ 2 + 1 ^ 2) * (s ^ 2 + x ^ 2) < (s ^ 2 + 1 ^ 2) * (s ^ 2 + y ^ 2) := by
        have : x ^ 2 < y ^ 2 := by nlinarith
        have h3 : (0 : ℝ) < s ^ 2 + 1 ^ 2 := by positivity
        nlinarith
      exact inv_strictAnti₀ (Real.sqrt_pos.mpr h1) (Real.sqrt_lt_sqrt h1.le h2)
    have h := (setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun s => (hpos s).le) (hix.sub hiy)).mpr (by
        have : Function.support (fun s => BZ.agmKernel 1 x s - BZ.agmKernel 1 y s) = univ := by
          ext s
          simp [(hpos s).ne']
        rw [this, univ_inter, Real.volume_Ioi]
        exact ENNReal.zero_lt_top)
    rw [integral_sub hix hiy] at h
    unfold BZ.agmIntegral
    linarith
  rw [BZ.agmIntegral_eq_pi_div_AGM one_pos hx, BZ.agmIntegral_eq_pi_div_AGM one_pos hy] at hJ
  have h1 := AGM_one_pos' hx
  have h2 := AGM_one_pos' hy
  have hπ := Real.pi_pos
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hJ
  nlinarith

/-- `AGM(1, x) / AGM(1, √(1 − x²))`. -/
noncomputable def modT (x : ℝ) : ℝ := BZ.AGM 1 x / BZ.AGM 1 (√(1 - x ^ 2))

theorem modT_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < modT x :=
  div_pos (AGM_one_pos' hx0) (AGM_one_pos' (Real.sqrt_pos.mpr (by nlinarith)))

theorem modT_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1) : modT x < modT y := by
  have hsx : 0 < 1 - x ^ 2 := by nlinarith
  have hsy : 0 < 1 - y ^ 2 := by nlinarith
  have hs : √(1 - y ^ 2) < √(1 - x ^ 2) := Real.sqrt_lt_sqrt hsy.le (by nlinarith)
  have hN := AGM_one_lt hx hxy
  have hD := AGM_one_lt (Real.sqrt_pos.mpr hsy) hs
  have hDy := AGM_one_pos' (Real.sqrt_pos.mpr hsy)
  have hNx := AGM_one_pos' hx
  unfold modT
  rw [div_lt_div_iff₀ (hDy.trans hD) hDy]
  calc BZ.AGM 1 x * BZ.AGM 1 (√(1 - y ^ 2)) < BZ.AGM 1 y * BZ.AGM 1 (√(1 - y ^ 2)) :=
        mul_lt_mul_of_pos_right hN hDy
    _ < BZ.AGM 1 y * BZ.AGM 1 (√(1 - x ^ 2)) := mul_lt_mul_of_pos_left hD (hNx.trans hN)

theorem modT_injOn {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (h : modT x = modT y) : x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exact absurd h (modT_lt hx0 hlt hy1).ne
  · exact heq
  · exact absurd h (modT_lt hy0 hgt hx1).ne'

/-- **The invariants of the lattice of the modulus `b`.** -/
theorem rect_invariants {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (ht : 0 < modT b) :
    e1 ht = (Real.pi / BZ.AGM 1 b) ^ 2 * (1 + b ^ 2) / 3 ∧
    e2 ht = (Real.pi / BZ.AGM 1 b) ^ 2 * (1 - 2 * b ^ 2) / 3 ∧
    e3 ht = (Real.pi / BZ.AGM 1 b) ^ 2 * (b ^ 2 - 2) / 3 := by
  obtain ⟨h32, h21⟩ := e_lt ht
  have hsum := e_sum ht
  set A := √(e1 ht - e3 ht) with hA
  set B := √(e1 ht - e2 ht) with hB
  set C := √(e2 ht - e3 ht) with hC
  have hA0 : 0 < A := Real.sqrt_pos.mpr (by linarith)
  have hB0 : 0 < B := Real.sqrt_pos.mpr (by linarith)
  have hC0 : 0 < C := Real.sqrt_pos.mpr (by linarith)
  have hA2 : A ^ 2 = e1 ht - e3 ht := Real.sq_sqrt (by linarith)
  have hB2 : B ^ 2 = e1 ht - e2 ht := Real.sq_sqrt (by linarith)
  have hC2 : C ^ 2 = e2 ht - e3 ht := Real.sq_sqrt (by linarith)
  set β := B / A with hβ
  set β' := C / A with hβ'
  have hβ0 : 0 < β := div_pos hB0 hA0
  have hβ'0 : 0 < β' := div_pos hC0 hA0
  have hβ2 : β ^ 2 + β' ^ 2 = 1 := by
    rw [hβ, hβ', div_pow, div_pow, ← add_div, hB2, hC2]
    rw [div_eq_one_iff_eq (by positivity), hA2]
    ring
  have hβ1 : β < 1 := by nlinarith
  have hβ's : √(1 - β ^ 2) = β' := by
    have : 1 - β ^ 2 = β' ^ 2 := by linarith
    rw [this, Real.sqrt_sq hβ'0.le]
  -- the two periods
  have hreal : A * BZ.AGM 1 β = Real.pi := by
    have h := AGM_real ht
    rw [← hB, ← hA] at h
    have e : BZ.AGM B A = A * BZ.AGM 1 β := by
      rw [BZ.AGM_comm B A, ← BZ.AGM_smul hA0 one_pos hβ0, mul_one, hβ, mul_div_cancel₀ _ hA0.ne']
    rw [e] at h
    exact h
  have himag : modT b * (A * BZ.AGM 1 β') = Real.pi := by
    have h := AGM_imag ht
    rw [← hC, ← hA] at h
    have e : BZ.AGM C A = A * BZ.AGM 1 β' := by
      rw [BZ.AGM_comm C A, ← BZ.AGM_smul hA0 one_pos hβ'0, mul_one, hβ',
        mul_div_cancel₀ _ hA0.ne']
    rw [e] at h
    exact h
  have hM' := AGM_one_pos' hβ'0
  have hT : modT b = modT β := by
    show modT b = BZ.AGM 1 β / BZ.AGM 1 (√(1 - β ^ 2))
    rw [hβ's, eq_div_iff hM'.ne']
    have h1 : modT b * BZ.AGM 1 β' * A = BZ.AGM 1 β * A := by
      rw [mul_assoc, mul_comm (BZ.AGM 1 β') A, himag, mul_comm, hreal]
    exact mul_right_cancel₀ hA0.ne' h1
  have hbβ : b = β := modT_injOn hb0 hb1 hβ0 hβ1 hT
  have hM := AGM_one_pos' hb0
  have hAa : A = Real.pi / BZ.AGM 1 b := by
    rw [hbβ, eq_div_iff (AGM_one_pos' hβ0).ne']
    exact hreal
  have hBA : B = b * A := by
    rw [hbβ, hβ, div_mul_cancel₀ _ hA0.ne']
  rw [← hAa]
  have hB2' : b ^ 2 * A ^ 2 = e1 ht - e2 ht := by rw [← hB2, hBA]; ring
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end Azurite.Schneider
