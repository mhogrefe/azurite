/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# Asymptotic expansions in `1/ν` to a fixed order

`AsympTo N F f`: `F(ν) = ∑_{i<N} fᵢ ν^{−i} + O(ν^{−N})` as `ν → ∞`, for a real power series `f`.
It is closed under sums and products (`AsympTo.add`, `AsympTo.mul`): the product of the expansions
is the expansion of the product, which is how DLMF's matching of Airy and Debye series is used
analytically.
-/

open Filter Topology Finset

namespace Azurite.DLMF

/-- The truncation `∑_{i<N} fᵢ ν^{−i}`. -/
noncomputable def psTrunc (N : ℕ) (f : PowerSeries ℝ) (ν : ℝ) : ℝ :=
  ∑ i ∈ range N, PowerSeries.coeff i f / ν ^ i

/-- `F(ν) = ∑_{i<N} fᵢ ν^{−i} + O(ν^{−N})`. -/
def AsympTo (N : ℕ) (F : ℝ → ℝ) (f : PowerSeries ℝ) : Prop :=
  ∃ C ν₀ : ℝ, 1 ≤ ν₀ ∧ ∀ ν ≥ ν₀, |F ν - psTrunc N f ν| ≤ C / ν ^ N

theorem abs_psTrunc_le (N : ℕ) (f : PowerSeries ℝ) {ν : ℝ} (hν : 1 ≤ ν) :
    |psTrunc N f ν| ≤ ∑ i ∈ range N, |PowerSeries.coeff i f| := by
  unfold psTrunc
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_div, abs_of_pos (pow_pos (show (0 : ℝ) < ν by linarith) i)]
  exact div_le_self (abs_nonneg _) (one_le_pow₀ hν)

namespace AsympTo

variable {N : ℕ} {F G : ℝ → ℝ} {f g : PowerSeries ℝ}

theorem add (hF : AsympTo N F f) (hG : AsympTo N G g) : AsympTo N (F + G) (f + g) := by
  obtain ⟨C₁, ν₁, h₁, hF⟩ := hF
  obtain ⟨C₂, ν₂, h₂, hG⟩ := hG
  refine ⟨C₁ + C₂, max ν₁ ν₂, le_max_of_le_left h₁, fun ν hν => ?_⟩
  have e : psTrunc N (f + g) ν = psTrunc N f ν + psTrunc N g ν := by
    simp [psTrunc, add_div, sum_add_distrib]
  rw [Pi.add_apply, e, show F ν + G ν - (psTrunc N f ν + psTrunc N g ν) =
    (F ν - psTrunc N f ν) + (G ν - psTrunc N g ν) by ring, add_div]
  exact (abs_add_le _ _).trans (add_le_add (hF ν (le_of_max_le_left hν))
    (hG ν (le_of_max_le_right hν)))

theorem const_mul (hF : AsympTo N F f) (c : ℝ) :
    AsympTo N (fun ν => c * F ν) (PowerSeries.C c * f) := by
  obtain ⟨C, ν₀, h₀, hF⟩ := hF
  refine ⟨|c| * C, ν₀, h₀, fun ν hν => ?_⟩
  have e : psTrunc N (PowerSeries.C c * f) ν = c * psTrunc N f ν := by
    simp [psTrunc, PowerSeries.coeff_C_mul, mul_sum, mul_div_assoc]
  rw [e, ← mul_sub, abs_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hF ν hν) (abs_nonneg _)

/-- The product of two truncations, up to `O(ν^{−N})`. -/
theorem trunc_mul (f g : PowerSeries ℝ) :
    ∃ C : ℝ, ∀ ν ≥ 1, |psTrunc N f ν * psTrunc N g ν - psTrunc N (f * g) ν| ≤ C / ν ^ N := by
  classical
  set S := (range N ×ˢ range N).filter fun p : ℕ × ℕ => N ≤ p.1 + p.2
  refine ⟨∑ p ∈ S, |PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g|, fun ν hν => ?_⟩
  have hν0 : 0 < ν := by linarith
  -- the product as a double sum, split by `i + j < N`
  have hprod : psTrunc N f ν * psTrunc N g ν = ∑ p ∈ range N ×ˢ range N,
      PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g / ν ^ (p.1 + p.2) := by
    rw [psTrunc, psTrunc, sum_mul_sum, sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [pow_add]; field_simp
  have hfg : psTrunc N (f * g) ν = ∑ p ∈ (range N ×ˢ range N).filter fun p => p.1 + p.2 < N,
      PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g / ν ^ (p.1 + p.2) := by
    rw [psTrunc]
    simp_rw [PowerSeries.coeff_mul, sum_div]
    rw [sum_sigma']
    refine sum_bij' (fun x _ => x.2) (fun p _ => ⟨p.1 + p.2, p⟩) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_sigma, mem_range, mem_antidiagonal] at hx
      simp only [mem_filter, mem_product, mem_range]
      omega
    · intro p hp
      simp only [mem_filter, mem_product, mem_range] at hp
      simp only [mem_sigma, mem_range, mem_antidiagonal]
      exact ⟨hp.2, trivial⟩
    · intro x hx
      simp only [mem_sigma, mem_range, mem_antidiagonal] at hx
      ext <;> simp [hx.2]
    · intro p hp; rfl
    · intro x hx
      simp only [mem_sigma, mem_range, mem_antidiagonal] at hx
      rw [hx.2]
  rw [hprod, hfg, ← sum_filter_add_sum_filter_not (range N ×ˢ range N)
    (fun p : ℕ × ℕ => p.1 + p.2 < N), add_sub_cancel_left, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [show ((range N ×ˢ range N).filter fun p : ℕ × ℕ => ¬p.1 + p.2 < N) = S by
    simp only [S, not_lt]]
  refine sum_le_sum fun p hp => ?_
  simp only [S, mem_filter] at hp
  rw [abs_div, abs_of_pos (pow_pos hν0 _)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hν0 _)
    (pow_le_pow_right₀ hν hp.2)

theorem mul (hF : AsympTo N F f) (hG : AsympTo N G g) : AsympTo N (F * G) (f * g) := by
  obtain ⟨C₁, ν₁, h₁, hF⟩ := hF
  obtain ⟨C₂, ν₂, h₂, hG⟩ := hG
  obtain ⟨C₃, hC₃⟩ := trunc_mul (N := N) f g
  set Bf := ∑ i ∈ range N, |PowerSeries.coeff i f|
  set Bg := ∑ i ∈ range N, |PowerSeries.coeff i g|
  have hBf : 0 ≤ Bf := sum_nonneg fun _ _ => abs_nonneg _
  have hBg : 0 ≤ Bg := sum_nonneg fun _ _ => abs_nonneg _
  have hC₁ : 0 ≤ C₁ := by
    have := hF ν₁ le_rfl
    have hp : 0 < ν₁ ^ N := pow_pos (by linarith) _
    exact (div_nonneg_iff.1 ((abs_nonneg _).trans this)).elim (fun h => h.1)
      (fun h => absurd h.2 (not_le.2 hp))
  refine ⟨Bf * C₂ + C₁ * Bg + C₁ * C₂ + C₃, max ν₁ ν₂, le_max_of_le_left h₁, fun ν hν => ?_⟩
  have hν1 : 1 ≤ ν := h₁.trans (le_of_max_le_left hν)
  have hpow : 1 ≤ ν ^ N := one_le_pow₀ hν1
  have e1 := hF ν (le_of_max_le_left hν)
  have e2 := hG ν (le_of_max_le_right hν)
  have t1 := abs_psTrunc_le N f hν1
  have t2 := abs_psTrunc_le N g hν1
  have e3 := hC₃ ν hν1
  set rf := F ν - psTrunc N f ν
  set rg := G ν - psTrunc N g ν
  have hsplit : (F * G) ν - psTrunc N (f * g) ν =
      psTrunc N f ν * rg + rf * psTrunc N g ν + rf * rg +
        (psTrunc N f ν * psTrunc N g ν - psTrunc N (f * g) ν) := by
    simp only [Pi.mul_apply, rf, rg]; ring
  rw [hsplit]
  have hq : 0 < ν ^ N := by positivity
  have hrf : |rf| ≤ C₁ / ν ^ N := e1
  have hrg : |rg| ≤ C₂ / ν ^ N := e2
  have hC₂ : 0 ≤ C₂ := by
    have := (abs_nonneg rg).trans hrg
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 hq))
  have hrg1 : |rg| ≤ C₂ := hrg.trans (div_le_self hC₂ hpow)
  calc |psTrunc N f ν * rg + rf * psTrunc N g ν + rf * rg +
        (psTrunc N f ν * psTrunc N g ν - psTrunc N (f * g) ν)|
      ≤ Bf * (C₂ / ν ^ N) + C₁ / ν ^ N * Bg + C₁ / ν ^ N * C₂ + C₃ / ν ^ N := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) e3)
        · rw [abs_mul]; exact mul_le_mul t1 hrg (abs_nonneg _) hBf
        · rw [abs_mul]; exact mul_le_mul hrf t2 (abs_nonneg _) (by positivity)
        · rw [abs_mul]; exact mul_le_mul hrf hrg1 (abs_nonneg _) (by positivity)
    _ = (Bf * C₂ + C₁ * Bg + C₁ * C₂ + C₃) / ν ^ N := by ring

theorem of_eq (hF : AsympTo N F f) (hFG : ∀ᶠ ν in atTop, F ν = G ν) : AsympTo N G f := by
  obtain ⟨C, ν₀, h₀, hF⟩ := hF
  obtain ⟨ν₁, h₁⟩ := eventually_atTop.1 hFG
  refine ⟨C, max ν₀ ν₁, le_max_of_le_left h₀, fun ν hν => ?_⟩
  rw [← h₁ ν (le_of_max_le_right hν)]
  exact hF ν (le_of_max_le_left hν)

end AsympTo

end Azurite.DLMF
