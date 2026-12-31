/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter2.Section7Frobenius
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

/-!
# DLMF §2.7(i): the logarithmic solution 2.7.6

Let `α₁ − α₂ = n ∈ ℕ`, `w₁` the solution 2.7.4 for `α₁`, `t = z − z₀`. The second solution is
`w₂ = t^{α₂} ∑ bₛ tˢ + c w₁ ln t` with `bₙ = 0` (`frobLogSolution`). "Equating coefficients": with
`hₘ = (2α₁ − 1 + 2m)aₘ + ∑_{r ≤ m} f_{m−r}aᵣ` (`frobLogH`, the coefficients of `2t w₁′ + (F − 1)w₁`),

`Q(α₂ + m)bₘ + ∑_{r<m}((α₂ + r)f_{m−r} + g_{m−r})bᵣ = −c h_{m−n}` (`0` for `m < n`),

(`frobLogCoeff_rec`), where `c = 1`, `b₀ = 0` if `n = 0`, and `b₀ = 1`, `c = −n⁻¹∑_{r<n}((α₂ + r)f_{n−r} + g_{n−r})bᵣ` if `n ≥ 1`
(`frobLogC`; this is the equation for `m = n`, since `Q(α₂ + n) = 0`, `h₀ = n`).

* `FrobeniusData.forced_radius`: every solution of a forced recurrence of this type has radius of convergence at least `R`, if the forcing has.
* `FrobeniusData.dlmf_2_7_6`: `w₂` solves 2.7.1 on the slit ball, its series converges on the whole ball, and `w₁`, `w₂` are linearly independent.
-/

open Filter Topology Set Complex Metric Finset

namespace Azurite.DLMF

variable {f g : ℂ → ℂ} {z₀ : ℂ} {R : ℝ} {fc gc : ℕ → ℂ}

/-! ### Forced recurrences -/

/-- Convergence for a forced recurrence `Q(α + s)aₛ = pₛ − ∑_{r<s}((α + r)f_{s−r} + g_{s−r})aᵣ`, `s ≥ N₁`. -/
theorem FrobeniusData.forced_radius (F : FrobeniusData f g z₀ R fc gc) {α : ℂ} {a p : ℕ → ℂ} {N₁ : ℕ}
    (hrec : ∀ s, N₁ ≤ s → indicial fc gc (α + s) * a s = p s - ∑ r ∈ range s, ((α + r) * fc (s - r) + gc (s - r)) * a r)
    (hp : HasRadiusGE p R) : HasRadiusGE a R := by
  intro ρ hρ hρR
  obtain ⟨P, hP⟩ := hp ρ hρ hρR
  have hP0 : 0 ≤ P := le_trans (by positivity) (hP 0)
  set ρ₁ := (ρ + R) / 2 with hρ₁
  have hρ₁0 : 0 < ρ₁ := by linarith
  have hρ₁R : ρ₁ < R := by linarith
  have hρρ₁ : ρ < ρ₁ := by linarith
  clear_value ρ₁
  obtain ⟨M₁, hM₁⟩ := F.hasRadiusGE_fc ρ₁ hρ₁0 hρ₁R
  obtain ⟨M₂, hM₂⟩ := F.hasRadiusGE_gc ρ₁ hρ₁0 hρ₁R
  have hM₁0 : 0 ≤ M₁ := le_trans (by positivity) (hM₁ 0)
  have hM₂0 : 0 ≤ M₂ := le_trans (by positivity) (hM₂ 0)
  obtain ⟨M, hM0, hfM, hgM⟩ : ∃ M : ℝ, 0 ≤ M ∧ (∀ s, ‖fc s‖ ≤ M / ρ₁ ^ s) ∧ ∀ s, ‖gc s‖ ≤ M / ρ₁ ^ s :=
    ⟨M₁ + M₂, by linarith, fun s => (le_div_iff₀ (pow_pos hρ₁0 s)).mpr ((hM₁ s).trans (by linarith)),
      fun s => (le_div_iff₀ (pow_pos hρ₁0 s)).mpr ((hM₂ s).trans (by linarith))⟩
  obtain ⟨q, hq, hq0, hq1⟩ : ∃ q : ℝ, q = ρ / ρ₁ ∧ 0 < q ∧ q < 1 := ⟨ρ / ρ₁, rfl, by positivity, (div_lt_one hρ₁0).mpr hρρ₁⟩
  obtain ⟨A, hA, hA0⟩ : ∃ A : ℝ, A = 1 - q ∧ 0 < A := ⟨1 - q, rfl, by linarith⟩
  set C₁ := ‖2 * α - 1 + fc 0‖ with hC₁
  set C₂ := ‖indicial fc gc α‖ with hC₂
  obtain ⟨B, hB, hB0⟩ : ∃ B : ℝ, B = A * C₁ + M * q ∧ 0 ≤ B := ⟨_, rfl, by positivity⟩
  obtain ⟨C, hC, hC0⟩ : ∃ C : ℝ, C = A * C₂ + M * q * ‖α‖ + A ∧ 0 ≤ C := ⟨_, rfl, by positivity⟩
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge ((B + C + 1) / A)
  set N₀ := max N₁ N₂
  have hN₀ : (B + C + 1) / A ≤ N₀ := hN₂.trans (by exact_mod_cast le_max_right N₁ N₂)
  have hkey : ∀ s : ℕ, N₀ + 1 ≤ s → M * q * (‖α‖ + s) + A ≤ A * ‖indicial fc gc (α + s)‖ := by
    intro s hs
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    have hsN : (N₀ : ℝ) + 1 ≤ s := by exact_mod_cast hs
    have hAs : B + C + 1 ≤ A * s := by
      have := (div_le_iff₀ hA0).mp hN₀
      nlinarith
    have hQ := norm_indicial_add_ge fc gc α s
    have h1 : B * s + C ≤ A * s ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hAs (by linarith : (0 : ℝ) ≤ s), mul_le_mul_of_nonneg_left hs1 hC0]
    have h2 := mul_le_mul_of_nonneg_left hQ hA0.le
    rw [← hC₁, ← hC₂] at h2
    nlinarith
  set K := ∑ r ∈ range (N₀ + 1), ‖a r‖ * ρ ^ r + P with hK
  have hK1 : 0 ≤ ∑ r ∈ range (N₀ + 1), ‖a r‖ * ρ ^ r := sum_nonneg fun r _ => by positivity
  have hKP : P ≤ K := by rw [hK]; linarith
  have hK0 : 0 ≤ K := hP0.trans hKP
  refine ⟨K, fun s => ?_⟩
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  rcases lt_or_ge s (N₀ + 1) with hsN | hsN
  · have := single_le_sum (f := fun r => ‖a r‖ * ρ ^ r) (fun r _ => by positivity) (mem_range.mpr hsN)
    rw [hK]; linarith
  clear_value K
  have hN1 : N₁ ≤ s := (le_max_left N₁ N₂).trans (by omega)
  have h1 : ‖indicial fc gc (α + s)‖ * ‖a s‖ ≤ ‖p s‖ + ∑ r ∈ range s, (‖α‖ + r + 1) * (M / ρ₁ ^ (s - r)) * ‖a r‖ := by
    rw [← norm_mul, hrec s hN1]
    refine (norm_sub_le _ _).trans (add_le_add_right ((norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)) _)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hαr : ‖α + (r : ℂ)‖ ≤ ‖α‖ + r := by
      have := norm_add_le α (r : ℂ)
      rwa [Complex.norm_natCast] at this
    calc ‖(α + r) * fc (s - r) + gc (s - r)‖ ≤ ‖α + (r : ℂ)‖ * ‖fc (s - r)‖ + ‖gc (s - r)‖ := by rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ (‖α‖ + r) * (M / ρ₁ ^ (s - r)) + M / ρ₁ ^ (s - r) := add_le_add (mul_le_mul hαr (hfM _) (norm_nonneg _) (by positivity)) (hgM _)
      _ = (‖α‖ + r + 1) * (M / ρ₁ ^ (s - r)) := by ring
  have h2 : ∀ r ∈ range s, (‖α‖ + r + 1) * (M / ρ₁ ^ (s - r)) * ‖a r‖ * ρ ^ s ≤ (‖α‖ + s) * M * K * q ^ (s - r) := by
    intro r hr
    have hr' : r < s := mem_range.mp hr
    have har : ‖a r‖ ≤ K / ρ ^ r := (le_div_iff₀ (pow_pos hρ r)).mpr (ih r hr')
    have hr1 : ‖α‖ + r + 1 ≤ ‖α‖ + s := by
      have : (r : ℝ) + 1 ≤ s := by exact_mod_cast hr'
      linarith
    calc (‖α‖ + r + 1) * (M / ρ₁ ^ (s - r)) * ‖a r‖ * ρ ^ s ≤ (‖α‖ + s) * (M / ρ₁ ^ (s - r)) * (K / ρ ^ r) * ρ ^ s := by gcongr
      _ = (‖α‖ + s) * M * K * q ^ (s - r) := by
          rw [hq, div_pow, ← pow_sub_mul_pow ρ hr'.le]
          field_simp
  have h3 : ∑ r ∈ range s, q ^ (s - r) ≤ q / (1 - q) := by
    have : ∑ r ∈ range s, q ^ (s - r) = ∑ j ∈ range s, q ^ (j + 1) := by
      rw [← sum_range_reflect (fun j => q ^ (j + 1)) s]
      refine sum_congr rfl fun r hr => ?_
      have := mem_range.mp hr
      congr 1; omega
    rw [this]
    calc ∑ j ∈ range s, q ^ (j + 1) = q * ∑ j ∈ range s, q ^ j := by
          rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      _ ≤ q * (1 / (1 - q)) := by
          gcongr
          have := geom_sum_Ico_le_of_lt_one hq0.le hq1 (m := 0) (n := s)
          rwa [pow_zero, ← range_eq_Ico] at this
      _ = q / (1 - q) := by ring
  have h4 : ‖indicial fc gc (α + s)‖ * (‖a s‖ * ρ ^ s) ≤ P + (‖α‖ + s) * M * K * (q / (1 - q)) := by
    calc ‖indicial fc gc (α + s)‖ * (‖a s‖ * ρ ^ s) = ‖indicial fc gc (α + s)‖ * ‖a s‖ * ρ ^ s := by ring
      _ ≤ (‖p s‖ + ∑ r ∈ range s, (‖α‖ + r + 1) * (M / ρ₁ ^ (s - r)) * ‖a r‖) * ρ ^ s := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ‖p s‖ * ρ ^ s + ∑ r ∈ range s, (‖α‖ + r + 1) * (M / ρ₁ ^ (s - r)) * ‖a r‖ * ρ ^ s := by rw [add_mul, sum_mul]
      _ ≤ P + ∑ r ∈ range s, (‖α‖ + s) * M * K * q ^ (s - r) := add_le_add (hP s) (sum_le_sum h2)
      _ = P + (‖α‖ + s) * M * K * ∑ r ∈ range s, q ^ (s - r) := by rw [mul_sum]
      _ ≤ _ := by gcongr
  have hk := hkey s hsN
  have hpos : 0 < A * ‖indicial fc gc (α + s)‖ := lt_of_lt_of_le (by positivity) hk
  have h5 : A * ‖indicial fc gc (α + s)‖ * (‖a s‖ * ρ ^ s) ≤ A * ‖indicial fc gc (α + s)‖ * K := by
    calc A * ‖indicial fc gc (α + s)‖ * (‖a s‖ * ρ ^ s) = A * (‖indicial fc gc (α + s)‖ * (‖a s‖ * ρ ^ s)) := by ring
      _ ≤ A * (P + (‖α‖ + s) * M * K * (q / (1 - q))) := mul_le_mul_of_nonneg_left h4 hA0.le
      _ = A * P + M * q * (‖α‖ + s) * K := by
          have : (1 : ℝ) - q ≠ 0 := by linarith
          rw [hA]; field_simp
      _ ≤ (M * q * (‖α‖ + s) + A) * K := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hk hK0
  exact le_of_mul_le_mul_left h5 hpos

/-- The recurrence as a differential equation: `t²v″ + (2α + F)tv′ + (α(α − 1) + αF + G)v = ∑ pₘtᵐ`. -/
theorem FrobeniusData.forced_ode (F : FrobeniusData f g z₀ R fc gc) {α : ℂ} {a p : ℕ → ℂ} (ha : HasRadiusGE a R)
    (hrec : ∀ m : ℕ, indicial fc gc (α + m) * a m = p m - ∑ r ∈ range m, ((α + r) * fc (m - r) + gc (m - r)) * a r) {z : ℂ} (hz : z ∈ ball z₀ R) :
    HasSum (fun m => p m * (z - z₀) ^ m) ((z - z₀) ^ 2 * powerSeriesSum (shiftDeriv (shiftDeriv a)) z₀ z +
      (2 * α + powerSeriesSum fc z₀ z) * ((z - z₀) * powerSeriesSum (shiftDeriv a) z₀ z) +
      (α * (α - 1) + α * powerSeriesSum fc z₀ z + powerSeriesSum gc z₀ z) * powerSeriesSum a z₀ z) := by
  have hu : HasSum (fun n => a n * (z - z₀) ^ n) (powerSeriesSum a z₀ z) := (ha.summable hz).hasSum
  have hu₁ := ha.hasSum_natCast_mul hz
  have hu₂ := ha.hasSum_natCast_mul_sub_one hz
  have hb : HasSum (fun n : ℕ => ((n : ℂ) + α) * a n * (z - z₀) ^ n)
      ((z - z₀) * powerSeriesSum (shiftDeriv a) z₀ z + α * powerSeriesSum a z₀ z) := by
    refine (hu₁.add (hu.mul_left α)).congr_fun fun n => ?_
    ring
  have hF := hasSum_mul_powerSeriesSum (F.f_summable z hz) hb.summable.norm
  rw [show powerSeriesSum (fun s : ℕ => ((s : ℂ) + α) * a s) z₀ z =
    (z - z₀) * powerSeriesSum (shiftDeriv a) z₀ z + α * powerSeriesSum a z₀ z from hb.tsum_eq] at hF
  have hG := hasSum_mul_powerSeriesSum (F.g_summable z hz) (ha.summable_norm hz)
  have htot := (((hu₂.add (hu₁.mul_left (2 * α))).add (hu.mul_left (α * (α - 1)))).add hF).add hG
  have e : (z - z₀) ^ 2 * powerSeriesSum (shiftDeriv (shiftDeriv a)) z₀ z + 2 * α * ((z - z₀) * powerSeriesSum (shiftDeriv a) z₀ z) +
      α * (α - 1) * powerSeriesSum a z₀ z + powerSeriesSum fc z₀ z * ((z - z₀) * powerSeriesSum (shiftDeriv a) z₀ z + α * powerSeriesSum a z₀ z) +
      powerSeriesSum gc z₀ z * powerSeriesSum a z₀ z = (z - z₀) ^ 2 * powerSeriesSum (shiftDeriv (shiftDeriv a)) z₀ z +
      (2 * α + powerSeriesSum fc z₀ z) * ((z - z₀) * powerSeriesSum (shiftDeriv a) z₀ z) +
      (α * (α - 1) + α * powerSeriesSum fc z₀ z + powerSeriesSum gc z₀ z) * powerSeriesSum a z₀ z := by ring
  rw [e] at htot
  refine htot.congr_fun fun n => ?_
  have h := hrec n
  rw [sum_range_succ _ n, sum_range_succ _ n, Nat.sub_self]
  have hS : ∑ r ∈ range n, ((α + r) * fc (n - r) + gc (n - r)) * a r =
      ∑ r ∈ range n, fc (n - r) * (((r : ℂ) + α) * a r) + ∑ r ∈ range n, gc (n - r) * a r := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun r _ => by ring
  rw [hS, show indicial fc gc (α + n) = (α + n) * (α + n - 1) + fc 0 * (α + n) + gc 0 from rfl] at h
  linear_combination -(z - z₀) ^ n * h

/-! ### The coefficients of 2.7.6 -/

/-- `hₘ = (2α − 1 + 2m)aₘ + ∑_{r ≤ m} f_{m−r}aᵣ`. -/
noncomputable def frobLogH (fc : ℕ → ℂ) (α : ℂ) (a : ℕ → ℂ) (m : ℕ) : ℂ := (2 * α - 1 + 2 * m) * a m + ∑ r ∈ range (m + 1), fc (m - r) * a r

/-- The constant `c` of 2.7.6: `1` for `n = 0`, else `−n⁻¹∑_{r<n}((α₂ + r)f_{n−r} + g_{n−r})bᵣ` (`bᵣ`, `r < n`, are given by 2.7.5). -/
noncomputable def frobLogC (fc gc : ℕ → ℂ) (α₂ : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 1 else -(∑ r ∈ range n, ((α₂ + r) * fc (n - r) + gc (n - r)) * frobCoeff fc gc α₂ r) / n

/-- The right side of the recurrence, `−c h_{m−n}`, `0` for `m < n`. -/
noncomputable def frobLogRhs (fc gc : ℕ → ℂ) (α₂ : ℂ) (n m : ℕ) : ℂ :=
  if n ≤ m then -(frobLogC fc gc α₂ n * frobLogH fc (α₂ + n) (frobCoeff fc gc (α₂ + n)) (m - n)) else 0

/-- The coefficients `bₛ` of 2.7.6, with `bₙ = 0`; `b₀ = 1` for `n ≥ 1`. -/
noncomputable def frobLogCoeff (fc gc : ℕ → ℂ) (α₂ : ℂ) (n : ℕ) : ℕ → ℂ
  | 0 => if n = 0 then 0 else 1
  | s + 1 => if s + 1 = n then 0 else
      (frobLogRhs fc gc α₂ n (s + 1) - ∑ r : Fin (s + 1), ((α₂ + (r : ℕ)) * fc (s + 1 - r) + gc (s + 1 - r)) * frobLogCoeff fc gc α₂ n r) /
        indicial fc gc (α₂ + (s + 1 : ℕ))

theorem frobLogCoeff_zero (fc gc : ℕ → ℂ) (α₂ : ℂ) {n : ℕ} (hn : n ≠ 0) : frobLogCoeff fc gc α₂ n 0 = 1 := by rw [frobLogCoeff]; simp [hn]

theorem frobLogCoeff_self (fc gc : ℕ → ℂ) (α₂ : ℂ) (n : ℕ) : frobLogCoeff fc gc α₂ n n = 0 := by
  cases n <;> simp [frobLogCoeff]

theorem frobLogCoeff_lt (fc gc : ℕ → ℂ) (α₂ : ℂ) {n : ℕ} : ∀ s < n, frobLogCoeff fc gc α₂ n s = frobCoeff fc gc α₂ s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro hs
  cases s with
  | zero => rw [frobLogCoeff_zero _ _ _ (by omega), frobCoeff_zero]
  | succ s =>
    rw [frobLogCoeff, frobCoeff, frobLogRhs]
    simp only [show s + 1 ≠ n by omega, show ¬ n ≤ s + 1 by omega, ite_false, zero_sub]
    congr 2
    exact Finset.sum_congr rfl fun r _ => by rw [ih r r.2 (by omega)]

section
variable {α₁ α₂ : ℂ} {n : ℕ} (hQ : ∀ α, indicial fc gc α = (α - α₁) * (α - α₂)) (hn : α₁ - α₂ = n)
include hQ hn

theorem indicial_lower_ne {s : ℕ} (hs : s ≠ 0) (hsn : s ≠ n) : indicial fc gc (α₂ + s) ≠ 0 := by
  rw [hQ, show α₂ + s - α₁ = (s : ℂ) - n by linear_combination -hn, show α₂ + (s : ℂ) - α₂ = s by ring]
  exact mul_ne_zero (sub_ne_zero.2 (Nat.cast_injective.ne hsn)) (Nat.cast_ne_zero.2 hs)

theorem indicial_upper_ne (s : ℕ) (hs : 1 ≤ s) : indicial fc gc (α₁ + s) ≠ 0 := by
  have e : α₁ + (s : ℂ) - α₂ = ((s + n : ℕ) : ℂ) := by push_cast; linear_combination hn
  rw [hQ, e, show α₁ + (s : ℂ) - α₁ = s by ring]
  exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (Nat.cast_ne_zero.2 (by omega))

/-- **DLMF 2.7.6**, "equating coefficients in the differential equation". -/
theorem frobLogCoeff_rec (m : ℕ) : indicial fc gc (α₂ + m) * frobLogCoeff fc gc α₂ n m =
    frobLogRhs fc gc α₂ n m - ∑ r ∈ range m, ((α₂ + r) * fc (m - r) + gc (m - r)) * frobLogCoeff fc gc α₂ n r := by
  have h0 : frobLogH fc (α₂ + n) (frobCoeff fc gc (α₂ + n)) 0 = n := by
    have a := hQ 0
    have b := hQ 1
    simp only [indicial] at a b
    simp only [frobLogH, zero_add, range_one, sum_singleton, Nat.sub_zero, frobCoeff_zero, Nat.cast_zero]
    linear_combination b - a - hn
  by_cases hmn : m = n
  · subst hmn
    rw [frobLogCoeff_self, mul_zero, frobLogRhs, ite_eq_left le_rfl, Nat.sub_self, h0]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hs : ∑ r ∈ range m, ((α₂ + r) * fc (m - r) + gc (m - r)) * frobLogCoeff fc gc α₂ m r =
          ∑ r ∈ range m, ((α₂ + r) * fc (m - r) + gc (m - r)) * frobCoeff fc gc α₂ r :=
        Finset.sum_congr rfl fun r hr => by rw [frobLogCoeff_lt fc gc α₂ r (Finset.mem_range.1 hr)]
      rw [frobLogC, ite_eq_right hm.ne', hs]
      have : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
      field_simp; ring
  · cases m with
    | zero =>
      rw [Nat.cast_zero, add_zero, hQ, sub_self, mul_zero, zero_mul, frobLogRhs, ite_eq_right (by omega)]; simp
    | succ s =>
      rw [frobLogCoeff, ite_eq_right hmn, mul_div_cancel₀ _ (indicial_lower_ne hQ hn (by omega) hmn), Finset.sum_range]

/-! ### Convergence -/

theorem FrobeniusData.frobLogH_hasSum (F : FrobeniusData f g z₀ R fc gc) {z : ℂ} (hz : z ∈ ball z₀ R) :
    HasSum (fun m => frobLogRhs fc gc α₂ n m * (z - z₀) ^ m) (-(frobLogC fc gc α₂ n * (z - z₀) ^ n *
      ((2 * α₁ - 1 + powerSeriesSum fc z₀ z) * powerSeriesSum (frobCoeff fc gc α₁) z₀ z +
        2 * ((z - z₀) * powerSeriesSum (shiftDeriv (frobCoeff fc gc α₁)) z₀ z)))) := by
  have e1 : α₂ + n = α₁ := by linear_combination -hn
  have ha := F.hasRadiusGE_frobCoeff (indicial_upper_ne hQ hn)
  have h := (((ha.summable hz).hasSum.mul_left (2 * α₁ - 1)).add ((ha.hasSum_natCast_mul hz).mul_left 2)).add
    (hasSum_mul_powerSeriesSum (F.f_summable z hz) (ha.summable_norm hz))
  have h2 := h.mul_left (-(frobLogC fc gc α₂ n * (z - z₀) ^ n))
  rw [← hasSum_nat_add_iff' n]
  have h3 : ∑ i ∈ range n, frobLogRhs fc gc α₂ n i * (z - z₀) ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [frobLogRhs, ite_eq_right (by have := Finset.mem_range.1 hi; omega), zero_mul]
  rw [h3, sub_zero]
  convert h2 using 1
  · funext m
    rw [frobLogRhs, ite_eq_left (by omega), Nat.add_sub_cancel, frobLogH, e1, pow_add]; ring
  · unfold powerSeriesSum; ring

theorem FrobeniusData.hasRadiusGE_frobLogCoeff (F : FrobeniusData f g z₀ R fc gc) : HasRadiusGE (frobLogCoeff fc gc α₂ n) R :=
  F.forced_radius (N₁ := 0) (fun s _ => frobLogCoeff_rec hQ hn s)
    (hasRadiusGE_of_summable (z₀ := z₀) fun _ hz => (F.frobLogH_hasSum hQ hn hz).summable.norm)
end

/-! ### The solution -/

/-- **DLMF 2.7.6**: `w₂(z) = (z − z₀)^{α₂}∑ bₛ(z − z₀)ˢ + c w₁(z) ln(z − z₀)`, `α₁ = α₂ + n`. -/
noncomputable def frobLogSolution (fc gc : ℕ → ℂ) (α₂ : ℂ) (n : ℕ) (z₀ z : ℂ) : ℂ :=
  (z - z₀) ^ α₂ * ∑' s, frobLogCoeff fc gc α₂ n s * (z - z₀) ^ s + frobLogC fc gc α₂ n * frobSolution fc gc (α₂ + n) z₀ z * log (z - z₀)

theorem hasDerivAt_cpow_mul_series {a : ℕ → ℂ} (ha : HasRadiusGE a R) (α : ℂ) {z : ℂ} (hz : z ∈ slitBall z₀ R) :
    HasDerivAt (fun z => (z - z₀) ^ α * powerSeriesSum a z₀ z)
      (α * (z - z₀) ^ (α - 1) * powerSeriesSum a z₀ z + (z - z₀) ^ α * powerSeriesSum (shiftDeriv a) z₀ z) z := by
  have hp : HasDerivAt (fun z => (z - z₀) ^ α) (α * (z - z₀) ^ (α - 1) * 1) z := ((hasDerivAt_id z).sub_const z₀).cpow_const hz.2
  exact (hp.mul (ha.hasDerivAt hz.1)).congr_deriv (by ring)

/-- `w₂` solves 2.7.1 on the slit ball. -/
theorem FrobeniusData.frobLogSolution_ode (F : FrobeniusData f g z₀ R fc gc) {α₁ α₂ : ℂ} {n : ℕ}
    (hQ : ∀ α, indicial fc gc α = (α - α₁) * (α - α₂)) (hn : α₁ - α₂ = n) :
    IsODESolution (slitBall z₀ R) f g (frobLogSolution fc gc α₂ n z₀) := by
  have hα : α₂ + n = α₁ := by linear_combination -hn
  have ha := F.hasRadiusGE_frobCoeff (indicial_upper_ne hQ hn)
  have hb := F.hasRadiusGE_frobLogCoeff hQ hn
  have hQ1 : indicial fc gc α₁ = 0 := by rw [hQ, sub_self, zero_mul]
  set b := frobLogCoeff fc gc α₂ n with hbdef
  set c := frobLogC fc gc α₂ n with hcdef
  have hw (z : ℂ) : frobLogSolution fc gc α₂ n z₀ z = (z - z₀) ^ α₂ * powerSeriesSum b z₀ z + c * frobSolution fc gc α₁ z₀ z * log (z - z₀) := by
    rw [frobLogSolution, hα]; rfl
  have hlog {z : ℂ} (hz : z ∈ slitBall z₀ R) : HasDerivAt (fun z => log (z - z₀)) (1 / (z - z₀)) z :=
    ((hasDerivAt_id z).sub_const z₀).clog hz.2
  refine isODESolution_of_hasDerivAt (isOpen_slitBall z₀ R)
    (w' := fun z => (α₂ * (z - z₀) ^ (α₂ - 1) * powerSeriesSum b z₀ z + (z - z₀) ^ α₂ * powerSeriesSum (shiftDeriv b) z₀ z) +
      c * (frobDeriv fc gc α₁ z₀ z * log (z - z₀) + frobSolution fc gc α₁ z₀ z / (z - z₀))) fun z hz => ⟨?_, ?_⟩
  · have h := (hasDerivAt_cpow_mul_series hb α₂ hz).add (((hasDerivAt_frobSolution ha hz).const_mul c).mul (hlog hz))
    exact (h.congr_of_eventuallyEq (Eventually.of_forall hw)).congr_deriv (by ring)
  have hne : z - z₀ ≠ 0 := slitPlane_ne_zero hz.2
  have hz₀ : z ≠ z₀ := sub_ne_zero.mp hne
  have hd1 := ((hasDerivAt_cpow_mul_series hb (α₂ - 1) hz).const_mul α₂).add (hasDerivAt_cpow_mul_series hb.shift α₂ hz)
  have hd2 := (((hasDerivAt_frobDeriv ha hz).mul (hlog hz)).add ((hasDerivAt_frobSolution ha hz).div ((hasDerivAt_id z).sub_const z₀) hne)).const_mul c
  refine ((hd1.add hd2).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, Pi.mul_apply, Pi.div_apply, id]; ring
  have hU := F.frobU_ode hQ1 (indicial_upper_ne hQ hn) hz.1
  have hV := (F.forced_ode hb (frobLogCoeff_rec hQ hn) hz.1).unique (F.frobLogH_hasSum hQ hn hz.1)
  rw [hw, F.f_eq z hz.1 hz₀, F.g_eq z hz.1 hz₀]
  have t1 (α : ℂ) : (z - z₀) ^ (α - 1) = (z - z₀) ^ α / (z - z₀) := by rw [cpow_sub _ _ hne, cpow_one]
  have t2 (α : ℂ) : (z - z₀) ^ (α - 1 - 1) = (z - z₀) ^ α / (z - z₀) ^ 2 := by rw [t1, t1]; field_simp
  have t3 : (z - z₀) ^ α₁ = (z - z₀) ^ α₂ * (z - z₀) ^ n := by rw [← hα, cpow_add _ _ hne, cpow_natCast]
  simp only [frobDeriv, frobSolution_eq, t2, t1, t3, id]
  rw [show (∑' s, fc s * (z - z₀) ^ s) = powerSeriesSum fc z₀ z from rfl, show (∑' s, gc s * (z - z₀) ^ s) = powerSeriesSum gc z₀ z from rfl]
  generalize powerSeriesSum (shiftDeriv (shiftDeriv b)) z₀ z = V2 at *
  generalize powerSeriesSum (shiftDeriv b) z₀ z = V1 at *
  generalize powerSeriesSum b z₀ z = V0 at *
  generalize powerSeriesSum (shiftDeriv (shiftDeriv (frobCoeff fc gc α₁))) z₀ z = U2 at *
  generalize powerSeriesSum (shiftDeriv (frobCoeff fc gc α₁)) z₀ z = U1 at *
  generalize powerSeriesSum (frobCoeff fc gc α₁) z₀ z = U0 at *
  generalize powerSeriesSum fc z₀ z = Fz at *
  generalize powerSeriesSum gc z₀ z = Gz at *
  generalize (z - z₀) ^ α₂ = T at *
  generalize (z - z₀) ^ n = P at *
  generalize log (z - z₀) = L at *
  generalize z - z₀ = t at *
  linear_combination (norm := skip) (T / t ^ 2) * hV + (c * L * T * P / t ^ 2) * hU
  field_simp
  ring

/-- `w₁`, `w₂` are linearly independent: behaviour as `z − z₀ → 0+`. -/
theorem FrobeniusData.frobLogSolution_independent (F : FrobeniusData f g z₀ R fc gc) {α₁ α₂ : ℂ} {n : ℕ}
    (hQ : ∀ α, indicial fc gc α = (α - α₁) * (α - α₂)) (hn : α₁ - α₂ = n) (A B : ℂ)
    (hAB : ∀ z ∈ slitBall z₀ R, A * frobSolution fc gc α₁ z₀ z + B * frobLogSolution fc gc α₂ n z₀ z = 0) : A = 0 ∧ B = 0 := by
  have hα : α₂ + n = α₁ := by linear_combination -hn
  have hR := F.R_pos
  have ha := F.hasRadiusGE_frobCoeff (indicial_upper_ne hQ hn)
  have hb := F.hasRadiusGE_frobLogCoeff hQ hn
  set c := frobLogC fc gc α₂ n with hcdef
  set u : ℝ → ℂ := fun x => powerSeriesSum (frobCoeff fc gc α₁) z₀ (z₀ + x) with hu
  set v : ℝ → ℂ := fun x => powerSeriesSum (frobLogCoeff fc gc α₂ n) z₀ (z₀ + x) with hv
  have hz : Tendsto (fun x : ℝ => z₀ + (x : ℂ)) (𝓝[>] 0) (𝓝 z₀) :=
    ((by fun_prop : Continuous fun x : ℝ => z₀ + (x : ℂ)).tendsto' 0 z₀ (by simp)).mono_left nhdsWithin_le_nhds
  have hu0 : Tendsto u (𝓝[>] 0) (𝓝 1) := by
    have h := (ha.continuousAt (mem_ball_self hR)).tendsto.comp hz
    rwa [powerSeriesSum_self, frobCoeff_zero] at h
  have hv0 : Tendsto v (𝓝[>] 0) (𝓝 (frobLogCoeff fc gc α₂ n 0)) := by
    have h := (hb.continuousAt (mem_ball_self hR)).tendsto.comp hz
    rwa [powerSeriesSum_self] at h
  have hsmall : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioo 0 R := Ioo_mem_nhdsGT hR
  -- divide by `x^{α₂}`
  have key : ∀ᶠ x : ℝ in 𝓝[>] 0, A * ((x : ℂ) ^ n * u x) + B * (v x + c * ((x : ℂ) ^ n * u x) * (Real.log x : ℂ)) = 0 := by
    filter_upwards [hsmall] with x hx
    have hsub : z₀ + (x : ℂ) - z₀ = x := by ring
    have hm : z₀ + (x : ℂ) ∈ slitBall z₀ R := by
      refine ⟨?_, by rw [hsub]; exact Complex.ofReal_mem_slitPlane.2 hx.1⟩
      rw [mem_ball, dist_eq_norm, hsub, norm_real, Real.norm_of_nonneg hx.1.le]; exact hx.2
    have h := hAB _ hm
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.1.ne'
    rw [frobLogSolution, hα, frobSolution_eq, hsub, ← hα, cpow_add _ _ hx0, cpow_natCast, hα, ← ofReal_log hx.1.le] at h
    have hT : (x : ℂ) ^ α₂ ≠ 0 := fun h => hx0 ((cpow_eq_zero_iff _ _).mp h).1
    have hvx : v x = ∑' s, frobLogCoeff fc gc α₂ n s * (x : ℂ) ^ s := by simp only [hv, powerSeriesSum, hsub]
    refine mul_left_cancel₀ hT ?_
    rw [mul_zero, hvx, ← h]; simp only [hu]; ring
  have hB : B = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · -- divide by `ln x`
      have hc : c = 1 := by rw [hcdef, frobLogC, ite_eq_left rfl]
      have hL : Tendsto (fun x : ℝ => ((Real.log x : ℝ) : ℂ)⁻¹) (𝓝[>] 0) (𝓝 0) := by
        have := (tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero)
        have h2 := (continuous_ofReal.tendsto' (0 : ℝ) 0 ofReal_zero).comp this
        refine h2.congr fun x => ?_
        simp
      have h1 := (((hu0.const_mul A).add (hv0.const_mul B)).mul hL).add ((hu0.const_mul B))
      rw [mul_zero, zero_add, mul_one] at h1
      refine (tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_))
      filter_upwards [key, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx hx1
      have hl : ((Real.log x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.log_neg hx1.1 hx1.2).ne
      rw [hc, pow_zero] at hx
      field_simp
      linear_combination -hx
    · have hp : Tendsto (fun x : ℝ => (x : ℂ) ^ n) (𝓝[>] 0) (𝓝 0) :=
        ((by fun_prop : Continuous fun x : ℝ => (x : ℂ) ^ n).tendsto' 0 0 (by simp [hn0.ne'])).mono_left nhdsWithin_le_nhds
      have hpl : Tendsto (fun x : ℝ => (x : ℂ) ^ n * (Real.log x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        have h := tendsto_log_mul_rpow_nhdsGT_zero (r := n) (by exact_mod_cast hn0)
        refine ((continuous_ofReal.tendsto' (0 : ℝ) 0 ofReal_zero).comp h).congr fun x => ?_
        simp [mul_comm]
      have h1 := ((hp.mul hu0).const_mul A).add ((hv0.add ((hpl.mul hu0).const_mul c)).const_mul B)
      rw [frobLogCoeff_zero _ _ _ hn0.ne'] at h1
      simp only [mul_zero, zero_add, add_zero, mul_one] at h1
      refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
      filter_upwards [key] with x hx
      linear_combination -hx
  refine ⟨?_, hB⟩
  have h1 := hu0.const_mul A
  rw [mul_one] at h1
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [key, self_mem_nhdsWithin] with x hx hx0
  have hx1 : (x : ℂ) ^ n ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 (ne_of_gt hx0))
  rw [hB, zero_mul, add_zero] at hx
  refine mul_left_cancel₀ hx1 ?_
  linear_combination -hx

/-- **DLMF 2.7.6**: if `α₁ − α₂ = n = 0, 1, 2, …`, then 2.7.1 has the solution `w₂ = (z − z₀)^{α₂}∑_{s≠n} bₛ(z − z₀)ˢ + c w₁ ln(z − z₀)` on the slit ball
`|z − z₀| < R`; `bₙ = 0`; `c = 1` for `n = 0`, `b₀ = 1` for `n ≥ 1`; the series converges for `|z − z₀| < R`; `w₁`, `w₂` are linearly independent. -/
theorem FrobeniusData.dlmf_2_7_6 (F : FrobeniusData f g z₀ R fc gc) {α₁ α₂ : ℂ} {n : ℕ}
    (hQ : ∀ α, indicial fc gc α = (α - α₁) * (α - α₂)) (hn : α₁ - α₂ = n) :
    (frobLogCoeff fc gc α₂ n n = 0 ∧ (n = 0 → frobLogC fc gc α₂ n = 1) ∧ (n ≠ 0 → frobLogCoeff fc gc α₂ n 0 = 1)) ∧
    (∀ z ∈ ball z₀ R, Summable fun s => ‖frobLogCoeff fc gc α₂ n s * (z - z₀) ^ s‖) ∧
    IsODESolution (slitBall z₀ R) f g (frobSolution fc gc α₁ z₀) ∧ IsODESolution (slitBall z₀ R) f g (frobLogSolution fc gc α₂ n z₀) ∧
    ∀ A B : ℂ, (∀ z ∈ slitBall z₀ R, A * frobSolution fc gc α₁ z₀ z + B * frobLogSolution fc gc α₂ n z₀ z = 0) → A = 0 ∧ B = 0 :=
  ⟨⟨frobLogCoeff_self _ _ _ _, fun h => by rw [frobLogC, ite_eq_left h], fun h => frobLogCoeff_zero _ _ _ h⟩,
    fun _ hz => (F.hasRadiusGE_frobLogCoeff hQ hn).summable_norm hz,
    F.dlmf_2_7_4 (by rw [hQ, sub_self, zero_mul]) (indicial_upper_ne hQ hn), F.frobLogSolution_ode hQ hn, F.frobLogSolution_independent hQ hn⟩

end Azurite.DLMF
