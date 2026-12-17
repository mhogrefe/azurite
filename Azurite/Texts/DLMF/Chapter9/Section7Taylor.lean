/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-!
# Alternating Taylor bounds for `cos` and `sin`

For `y ≥ 0` and `n ≥ 1` the Taylor remainders alternate in sign and are bounded by the first
omitted term (`cos_taylor_bound`, `sin_taylor_bound`):
`0 ≤ (−1)ⁿ (cos y − ∑_{m<n} (−1)^m y^{2m}/(2m)!) ≤ y^{2n}/(2n)!`, and the same for `sin` with odd
powers. Proof: `g_{n+1}′ = h_n`, `h_n′ = g_n`, both vanish at `0` (monotonicity).
-/

open Finset
open scoped Nat

namespace Azurite.DLMF

/-- `∑_{m<n} (−1)^m y^{2m}/(2m)!`. -/
noncomputable def cosPoly (n : ℕ) (y : ℝ) : ℝ :=
  ∑ m ∈ range n, (-1) ^ m * y ^ (2 * m) / ((2 * m)! : ℝ)

/-- `∑_{m<n} (−1)^m y^{2m+1}/(2m + 1)!`. -/
noncomputable def sinPoly (n : ℕ) (y : ℝ) : ℝ :=
  ∑ m ∈ range n, (-1) ^ m * y ^ (2 * m + 1) / ((2 * m + 1)! : ℝ)

/-- `(−1)ⁿ (cos y − ∑_{m<n} …)`. -/
noncomputable def cosRem (n : ℕ) (y : ℝ) : ℝ := (-1) ^ n * (Real.cos y - cosPoly n y)

/-- `(−1)ⁿ (sin y − ∑_{m<n} …)`. -/
noncomputable def sinRem (n : ℕ) (y : ℝ) : ℝ := (-1) ^ n * (Real.sin y - sinPoly n y)

@[fun_prop] theorem continuous_cosPoly (n : ℕ) : Continuous (cosPoly n) := by
  unfold cosPoly; fun_prop

@[fun_prop] theorem continuous_sinPoly (n : ℕ) : Continuous (sinPoly n) := by
  unfold sinPoly; fun_prop

theorem hasDerivAt_cosPoly (n : ℕ) (y : ℝ) :
    HasDerivAt (cosPoly (n + 1)) (-sinPoly n y) y := by
  induction n with
  | zero =>
    have : cosPoly 1 = fun _ => 1 := by funext y; simp [cosPoly]
    rw [this]; simpa [sinPoly] using hasDerivAt_const y (1 : ℝ)
  | succ n ih =>
    have e : cosPoly (n + 1 + 1) = fun y => cosPoly (n + 1) y +
        (-1) ^ (n + 1) * y ^ (2 * (n + 1)) / ((2 * (n + 1))! : ℝ) := by
      funext y; rw [cosPoly, sum_range_succ, ← cosPoly]
    rw [e]
    have h := ih.add (((hasDerivAt_pow (2 * (n + 1)) y).const_mul ((-1 : ℝ) ^ (n + 1))).div_const
      ((2 * (n + 1))! : ℝ))
    refine h.congr_deriv ?_
    simp only [sinPoly, sum_range_succ]
    have hf : ((2 * (n + 1))! : ℝ) = (2 * n + 2) * ((2 * n + 1)! : ℝ) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Nat.factorial_succ]; push_cast; ring
    have hf0 : (0 : ℝ) < ((2 * n + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [hf, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
    push_cast
    field_simp
    ring

theorem hasDerivAt_sinPoly (n : ℕ) (y : ℝ) : HasDerivAt (sinPoly n) (cosPoly n y) y := by
  induction n with
  | zero =>
    have e : sinPoly 0 = fun _ => 0 := by funext y; simp [sinPoly]
    rw [e]; simpa [cosPoly] using hasDerivAt_const y (0 : ℝ)
  | succ n ih =>
    have e : sinPoly (n + 1) = fun y => sinPoly n y +
        (-1) ^ n * y ^ (2 * n + 1) / ((2 * n + 1)! : ℝ) := by
      funext y; rw [sinPoly, sum_range_succ, ← sinPoly]
    rw [e]
    have h := ih.add (((hasDerivAt_pow (2 * n + 1) y).const_mul ((-1 : ℝ) ^ n)).div_const
      ((2 * n + 1)! : ℝ))
    refine h.congr_deriv ?_
    simp only [cosPoly, sum_range_succ]
    have hf : ((2 * n + 1)! : ℝ) = (2 * n + 1) * ((2 * n)! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hf0 : (0 : ℝ) < ((2 * n)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [hf, show 2 * n + 1 - 1 = 2 * n by omega]
    push_cast
    field_simp

theorem hasDerivAt_cosRem (n : ℕ) (y : ℝ) : HasDerivAt (cosRem (n + 1)) (sinRem n y) y := by
  have h := ((Real.hasDerivAt_cos y).sub (hasDerivAt_cosPoly n y)).const_mul ((-1 : ℝ) ^ (n + 1))
  refine h.congr_deriv ?_
  rw [sinRem, pow_succ]; ring

theorem hasDerivAt_sinRem (n : ℕ) (y : ℝ) : HasDerivAt (sinRem n) (cosRem n y) y := by
  have h := ((Real.hasDerivAt_sin y).sub (hasDerivAt_sinPoly n y)).const_mul ((-1 : ℝ) ^ n)
  exact h.congr_deriv (by rw [cosRem])

/-- A function vanishing at `0` with nonnegative derivative on `[0, ∞)` is nonnegative there. -/
theorem nonneg_of_hasDerivAt {F F' : ℝ → ℝ} (h0 : F 0 = 0) (hd : ∀ y, HasDerivAt F (F' y) y)
    (hpos : ∀ y, 0 ≤ y → 0 ≤ F' y) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ F y := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [interior_Ici] at hx
      rw [(hd x).deriv]
      exact hpos x (le_of_lt hx))
  have := hm (Set.mem_Ici.2 le_rfl) hy hy
  rwa [h0] at this

theorem cosRem_zero_at (n : ℕ) : cosRem (n + 1) 0 = 0 := by
  simp [cosRem, cosPoly, sum_range_succ', Finset.sum_eq_zero]

theorem sinRem_zero_at (n : ℕ) : sinRem n 0 = 0 := by
  simp [sinRem, sinPoly]

/-- **Alternating Taylor bounds**: for `y ≥ 0`, `0 ≤ cosRem (n+1) y ≤ y^{2n+2}/(2n+2)!` and
`0 ≤ sinRem (n+1) y ≤ y^{2n+3}/(2n+3)!`. -/
theorem hasDerivAt_pow_div_factorial (k : ℕ) (y : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ (k + 1) / ((k + 1)! : ℝ)) (y ^ k / (k ! : ℝ)) y := by
  have h := (hasDerivAt_pow (k + 1) y).div_const ((k + 1)! : ℝ)
  refine h.congr_deriv ?_
  have hf0 : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [Nat.factorial_succ, Nat.add_sub_cancel]
  push_cast
  field_simp

theorem taylor_bounds (n : ℕ) : ∀ y : ℝ, 0 ≤ y →
    (0 ≤ cosRem (n + 1) y ∧ cosRem (n + 1) y ≤ y ^ (2 * n + 2) / ((2 * n + 2)! : ℝ)) ∧
      (0 ≤ sinRem (n + 1) y ∧ sinRem (n + 1) y ≤ y ^ (2 * n + 3) / ((2 * n + 3)! : ℝ)) := by
  -- the cosine bounds at level `n` from the sine bounds at level `n − 1`
  have hcosHi : ∀ n : ℕ, (∀ y : ℝ, 0 ≤ y →
      sinRem n y ≤ y ^ (2 * n + 1) / ((2 * n + 1)! : ℝ)) →
      ∀ y : ℝ, 0 ≤ y → cosRem (n + 1) y ≤ y ^ (2 * n + 2) / ((2 * n + 2)! : ℝ) := by
    intro n hs y hy
    have := nonneg_of_hasDerivAt (F := fun y => y ^ (2 * n + 2) / ((2 * n + 2)! : ℝ) -
      cosRem (n + 1) y) (by simp [cosRem_zero_at])
      (fun y => (hasDerivAt_pow_div_factorial (2 * n + 1) y).sub (hasDerivAt_cosRem n y))
      (fun y hy => sub_nonneg.2 (hs y hy)) hy
    simpa using this
  have hcos : ∀ n : ℕ, (∀ y : ℝ, 0 ≤ y → 0 ≤ sinRem n y ∧
      sinRem n y ≤ y ^ (2 * n + 1) / ((2 * n + 1)! : ℝ)) →
      ∀ y : ℝ, 0 ≤ y → 0 ≤ cosRem (n + 1) y ∧
        cosRem (n + 1) y ≤ y ^ (2 * n + 2) / ((2 * n + 2)! : ℝ) := fun n hs y hy =>
    ⟨nonneg_of_hasDerivAt (cosRem_zero_at n) (hasDerivAt_cosRem n) (fun y hy => (hs y hy).1) hy,
      hcosHi n (fun y hy => (hs y hy).2) y hy⟩
  have hsin : ∀ n : ℕ, (∀ y : ℝ, 0 ≤ y → 0 ≤ cosRem n y ∧
      cosRem n y ≤ y ^ (2 * n) / ((2 * n)! : ℝ)) →
      ∀ y : ℝ, 0 ≤ y → 0 ≤ sinRem n y ∧
        sinRem n y ≤ y ^ (2 * n + 1) / ((2 * n + 1)! : ℝ) := by
    intro n hc y hy
    refine ⟨nonneg_of_hasDerivAt (sinRem_zero_at n) (hasDerivAt_sinRem n)
      (fun y hy => (hc y hy).1) hy, ?_⟩
    have := nonneg_of_hasDerivAt (F := fun y => y ^ (2 * n + 1) / ((2 * n + 1)! : ℝ) -
      sinRem n y) (by simp [sinRem_zero_at])
      (fun y => (hasDerivAt_pow_div_factorial (2 * n) y).sub (hasDerivAt_sinRem n y))
      (fun y hy => sub_nonneg.2 (hc y hy).2) hy
    simpa using this
  induction n with
  | zero =>
    have hc : ∀ y : ℝ, 0 ≤ y → 0 ≤ cosRem 1 y ∧ cosRem 1 y ≤ y ^ 2 / ((2 : ℕ)! : ℝ) := by
      intro y hy
      refine ⟨?_, by simpa using hcosHi 0 (fun y hy => by
        simpa [sinRem, sinPoly] using Real.sin_le hy) y hy⟩
      simp [cosRem, cosPoly, Real.cos_le_one]
    intro y hy
    refine ⟨by simpa using hc y hy, hsin 1 (fun y hy => by simpa using hc y hy) y hy⟩
  | succ n ih =>
    have hc := hcos (n + 1) (fun y hy => (ih y hy).2)
    intro y hy
    refine ⟨hc y hy, hsin (n + 1 + 1) (fun y hy => ?_) y hy⟩
    have := hc y hy
    rwa [show 2 * (n + 1 + 1) = 2 * (n + 1) + 2 by ring]

/-- `|cos y − ∑_{m<n} (−1)^m y^{2m}/(2m)!| ≤ y^{2n}/(2n)!` for `y ≥ 0`. -/
theorem abs_cos_sub_cosPoly_le (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    |Real.cos y - cosPoly n y| ≤ y ^ (2 * n) / ((2 * n)! : ℝ) := by
  cases n with
  | zero => simpa [cosPoly] using Real.abs_cos_le_one y
  | succ n =>
    have h := (taylor_bounds n y hy).1
    have e : |Real.cos y - cosPoly (n + 1) y| = cosRem (n + 1) y := by
      have h0 := h.1
      rw [cosRem] at h0 ⊢
      rcases neg_one_pow_eq_or ℝ (n + 1) with h1 | h1 <;> rw [h1] at h0 ⊢
      · rw [one_mul] at h0 ⊢; exact abs_of_nonneg h0
      · rw [abs_of_nonpos (by linarith)]; ring
    rw [e, show 2 * (n + 1) = 2 * n + 2 by ring]
    exact h.2

theorem neg_le_sin {y : ℝ} (hy : 0 ≤ y) : -y ≤ Real.sin y := by
  have h := nonneg_of_hasDerivAt (F := fun y => Real.sin y + y) (F' := fun y => Real.cos y + 1)
    (by simp) (fun y => (Real.hasDerivAt_sin y).add (hasDerivAt_id y))
    (fun y _ => by linarith [Real.neg_one_le_cos y]) hy
  linarith

/-- `|sin y − ∑_{m<n} (−1)^m y^{2m+1}/(2m + 1)!| ≤ y^{2n+1}/(2n + 1)!` for `y ≥ 0`. -/
theorem abs_sin_sub_sinPoly_le (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    |Real.sin y - sinPoly n y| ≤ y ^ (2 * n + 1) / ((2 * n + 1)! : ℝ) := by
  cases n with
  | zero =>
    simp only [sinPoly, Finset.range_zero, Finset.sum_empty, sub_zero, mul_zero, zero_add, pow_one,
      Nat.factorial_one, Nat.cast_one, div_one]
    exact abs_le.2 ⟨neg_le_sin hy, Real.sin_le hy⟩
  | succ n =>
    have h := (taylor_bounds n y hy).2
    have e : |Real.sin y - sinPoly (n + 1) y| = sinRem (n + 1) y := by
      have h0 := h.1
      rw [sinRem] at h0 ⊢
      rcases neg_one_pow_eq_or ℝ (n + 1) with h1 | h1 <;> rw [h1] at h0 ⊢
      · rw [one_mul] at h0 ⊢; exact abs_of_nonneg h0
      · rw [abs_of_nonpos (by linarith)]; ring
    rw [e, show 2 * (n + 1) + 1 = 2 * n + 3 by ring]
    exact h.2

end Azurite.DLMF
