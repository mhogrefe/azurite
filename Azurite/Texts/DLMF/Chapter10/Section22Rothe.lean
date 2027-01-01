/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Square
public import Azurite.Texts.DLMF.Chapter10.Section22SonineY

@[expose] public section

/-!
# DLMF §10.22(ii): 10.22.24 (and 10.22.23 at `α = 0`)

The antidiagonal sums of `J_μ(z sin²θ) J_ν(z cos²θ) cot θ` are the Hagen–Rothe convolution
`∑_j A_j(x) B_{n−j}(y) = B_n(x + y)`, with `A_j(x) = x/(x + 2j) C(x + 2j, j)` and
`B_k(y) = C(y + 2k, k)` (generalized binomials). Both families satisfy
`T_n(x) = T_n(x − 1) + T_{n−1}(x + 1)`, so the difference of the two sides is a `1`-periodic
polynomial in `x`, hence constant, and it vanishes at `x = 0`.

DLMF 10.22.23 is false for `α ≠ 0` (see the errata); at `α = 0` it is 10.22.24 plus its mirror image,
since `csc θ sec θ = cot θ + tan θ`.
-/

open Complex Filter Topology Set MeasureTheory Finset
open scoped Real Nat Interval

namespace Azurite.DLMF

/-! ### The Hagen–Rothe convolution -/

/-- `B_k(y) = C(y + 2k, k) = (y + k + 1)_k/k!`. -/
noncomputable def rotheB (k : ℕ) (y : ℂ) : ℂ := riseProd (y + k + 1) k / k !

/-- `A_j(x) = x/(x + 2j) C(x + 2j, j) = x (x + j + 1)_{j−1}/j!` (`A_0 = 1`). -/
noncomputable def rotheA (j : ℕ) (x : ℂ) : ℂ :=
  if j = 0 then 1 else x * riseProd (x + j + 1) (j - 1) / j !

theorem riseProd_succ' (a : ℂ) (k : ℕ) : riseProd a (k + 1) = a * riseProd (a + 1) k := by
  rw [add_comm k 1, riseProd_add]; simp [riseProd]

theorem rotheB_rec (n : ℕ) (y : ℂ) :
    rotheB (n + 1) y = rotheB (n + 1) (y - 1) + rotheB n (y + 1) := by
  unfold rotheB
  push_cast
  rw [show y - 1 + (n + 1 : ℂ) + 1 = y + n + 1 by ring, show y + 1 + (n : ℂ) + 1 = y + n + 2 by ring,
    riseProd_succ, riseProd_succ', show y + (n + 1 : ℂ) + 1 = y + n + 2 by ring,
    show y + (n : ℂ) + 1 + 1 = y + n + 2 by ring, Nat.factorial_succ]
  have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  push_cast
  field_simp
  ring

theorem rotheA_rec (n : ℕ) (x : ℂ) :
    rotheA (n + 1) x = rotheA (n + 1) (x - 1) + rotheA n (x + 1) := by
  rcases n with _ | m
  · simp [rotheA, riseProd]
  unfold rotheA
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  push_cast
  rw [show x - 1 + (m + 1 + 1 : ℂ) + 1 = x + m + 2 by ring,
    show x + 1 + (m + 1 : ℂ) + 1 = x + m + 3 by ring,
    show x + (m + 1 + 1 : ℂ) + 1 = x + m + 3 by ring,
    riseProd_succ, riseProd_succ', show x + (m : ℂ) + 2 + 1 = x + m + 3 by ring,
    Nat.factorial_succ (m + 1)]
  have hf : ((m + 1) ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hn : (m : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
  push_cast
  field_simp
  ring

/-- Polynomial functions `ℂ → ℂ`. -/
def IsPolyFunC (f : ℂ → ℂ) : Prop := ∃ p : Polynomial ℂ, ∀ x, f x = p.eval x

theorem IsPolyFunC.const (c : ℂ) : IsPolyFunC fun _ => c := ⟨Polynomial.C c, fun _ => by simp⟩

theorem IsPolyFunC.id : IsPolyFunC fun x => x := ⟨Polynomial.X, fun _ => by simp⟩

theorem IsPolyFunC.add {f g : ℂ → ℂ} (hf : IsPolyFunC f) (hg : IsPolyFunC g) :
    IsPolyFunC fun x => f x + g x := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg; exact ⟨p + q, fun x => by simp [hp, hq]⟩

theorem IsPolyFunC.sub {f g : ℂ → ℂ} (hf : IsPolyFunC f) (hg : IsPolyFunC g) :
    IsPolyFunC fun x => f x - g x := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg; exact ⟨p - q, fun x => by simp [hp, hq]⟩

theorem IsPolyFunC.mul {f g : ℂ → ℂ} (hf : IsPolyFunC f) (hg : IsPolyFunC g) :
    IsPolyFunC fun x => f x * g x := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg; exact ⟨p * q, fun x => by simp [hp, hq]⟩

theorem IsPolyFunC.sum {f : ℕ → ℂ → ℂ} (s : Finset ℕ) (hf : ∀ i ∈ s, IsPolyFunC (f i)) :
    IsPolyFunC fun x => ∑ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ => by simp⟩
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem IsPolyFunC.congr_left {f g : ℂ → ℂ} (hf : IsPolyFunC f) (h : ∀ x, f x = g x) :
    IsPolyFunC g := by
  obtain ⟨p, hp⟩ := hf; exact ⟨p, fun x => by rw [← h, hp]⟩

theorem IsPolyFunC.riseProd (c : ℂ) (k : ℕ) : IsPolyFunC fun x => riseProd (x + c) k := by
  induction k with
  | zero => exact (IsPolyFunC.const 1).congr_left fun _ => by simp [Azurite.DLMF.riseProd]
  | succ k ih =>
    refine (ih.mul ((IsPolyFunC.id.add (IsPolyFunC.const c)).add (IsPolyFunC.const k))).congr_left ?_
    intro x; rw [riseProd_succ]

/-- A `1`-periodic polynomial function is constant. -/
theorem IsPolyFunC.eq_of_periodic {G : ℂ → ℂ} (hG : IsPolyFunC G) (hper : ∀ x, G x = G (x - 1))
    (x : ℂ) : G x = G 0 := by
  obtain ⟨p, hp⟩ := hG
  have hnat : ∀ m : ℕ, G m = G 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [hper]; push_cast; rw [add_sub_cancel_right, ih]
  have hq : p - Polynomial.C (G 0) = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (m : ℂ)) Nat.cast_injective
      fun m => ?_
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C]
    rw [← hp, hnat, sub_self]
  rw [hp, sub_eq_zero.1 hq, Polynomial.eval_C]

theorem isPolyFunC_rotheA (j : ℕ) : IsPolyFunC (rotheA j) := by
  unfold rotheA
  split_ifs
  · exact IsPolyFunC.const 1
  · refine ((IsPolyFunC.id.mul (IsPolyFunC.riseProd ((j : ℂ) + 1) (j - 1))).mul
      (IsPolyFunC.const ((j ! : ℂ))⁻¹)).congr_left fun x => ?_
    rw [show x + (j : ℂ) + 1 = x + ((j : ℂ) + 1) by ring]; ring

theorem isPolyFunC_rotheB_add (k : ℕ) (y : ℂ) : IsPolyFunC fun x => rotheB k (x + y) := by
  unfold rotheB
  refine ((IsPolyFunC.riseProd (y + k + 1) k).mul
    (IsPolyFunC.const ((k ! : ℂ))⁻¹)).congr_left fun x => ?_
  rw [show x + y + (k : ℂ) + 1 = x + (y + k + 1) by ring]; ring

theorem rotheA_zero_arg {j : ℕ} (hj : j ≠ 0) : rotheA j 0 = 0 := by simp [rotheA, hj]

/-- **Hagen–Rothe**: `∑_j A_j(x) B_{n−j}(y) = B_n(x + y)`. -/
theorem rothe_hagen (n : ℕ) (x y : ℂ) :
    ∑ j ∈ range (n + 1), rotheA j x * rotheB (n - j) y = rotheB n (x + y) := by
  induction n generalizing x y with
  | zero => simp [rotheA, rotheB, riseProd]
  | succ n ih =>
    set G : ℂ → ℂ := fun x => ∑ j ∈ range (n + 2), rotheA j x * rotheB (n + 1 - j) y -
      rotheB (n + 1) (x + y)
    have hG : IsPolyFunC G :=
      (IsPolyFunC.sum _ fun j _ => (isPolyFunC_rotheA j).mul (IsPolyFunC.const _)).sub
        (isPolyFunC_rotheB_add (n + 1) y)
    have hper : ∀ x, G x = G (x - 1) := by
      intro x
      simp only [G]
      rw [sum_range_succ' (fun j => rotheA j x * rotheB (n + 1 - j) y) (n + 1),
        sum_range_succ' (fun j => rotheA j (x - 1) * rotheB (n + 1 - j) y) (n + 1)]
      have h1 : ∑ i ∈ range (n + 1), rotheA (i + 1) x * rotheB (n + 1 - (i + 1)) y =
          ∑ i ∈ range (n + 1), rotheA (i + 1) (x - 1) * rotheB (n + 1 - (i + 1)) y +
            ∑ i ∈ range (n + 1), rotheA i (x + 1) * rotheB (n - i) y := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [rotheA_rec, show n + 1 - (i + 1) = n - i by omega]; ring
      have h2 := rotheB_rec n (x + y)
      rw [h1, ih (x + 1) y, show x + 1 + y = x + y + 1 by ring, h2,
        show x + y - 1 = x - 1 + y by ring]
      have ha0 : ∀ w, rotheA 0 w = 1 := fun w => by simp [rotheA]
      simp only [ha0]
      ring
    have h0 : G 0 = 0 := by
      simp only [G]
      rw [sum_range_succ']
      simp only [Nat.add_one_ne_zero, ne_eq, not_false_eq_true, rotheA_zero_arg, zero_mul,
        sum_const_zero, zero_add]
      simp [rotheA]
    have := hG.eq_of_periodic hper x
    rw [h0] at this
    exact sub_eq_zero.1 this

theorem rotheB_eq_Gamma (k : ℕ) {y : ℂ} (hy : 0 < (y + k + 1).re) :
    rotheB k y = Gamma (y + 2 * k + 1) / (k ! * Gamma (y + k + 1)) := by
  unfold rotheB
  have h := Gamma_add_nat_eq_riseProd hy k
  rw [show y + (k : ℂ) + 1 + k = y + 2 * k + 1 by ring] at h
  have hG := Complex.Gamma_ne_zero_of_re_pos hy
  have hf : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [h]; field_simp

theorem rotheA_eq_Gamma (j : ℕ) {x : ℂ} (hx : 0 < x.re) :
    rotheA j x = x * Gamma (x + 2 * j) / (j ! * Gamma (x + j + 1)) := by
  have hx0 : x ≠ 0 := fun h => by rw [h, zero_re] at hx; exact lt_irrefl 0 hx
  have hG0 := Complex.Gamma_ne_zero_of_re_pos hx
  rcases j with _ | m
  · simp only [rotheA, ↓reduceIte, Nat.cast_zero, mul_zero, add_zero, Nat.factorial_zero,
      Nat.cast_one, one_mul, Complex.Gamma_add_one x hx0]
    field_simp
  · have hy : 0 < (x + (m + 1 : ℕ) + 1).re := by simp; positivity
    have h := Gamma_add_nat_eq_riseProd hy m
    rw [show x + ((m + 1 : ℕ) : ℂ) + 1 + m = x + 2 * ((m + 1 : ℕ) : ℂ) by push_cast; ring] at h
    have hG := Complex.Gamma_ne_zero_of_re_pos hy
    have hf : ((m + 1) ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    simp only [rotheA, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [h]; field_simp

/-! ### 10.22.24 -/

theorem intervalIntegrable_besselJ_sq_cot {μ ν : ℂ} (hμ : 0 < μ.re) (hν : -1 < ν.re) {z : ℂ}
    (hz : z ≠ 0) :
    IntervalIntegrable (fun θ : ℝ => besselJ μ (z * (Real.sin θ : ℂ) ^ 2) *
      besselJ ν (z * (Real.cos θ : ℂ) ^ 2) * (Real.cot θ : ℂ)) volume 0 (π / 2) := by
  have hπ := Real.pi_pos
  obtain ⟨A, hA0, hA⟩ := exists_besselJ_mul_ofReal_bound hz (ρ := ‖μ‖) (norm_nonneg μ)
  obtain ⟨B, hB0, hB⟩ := exists_besselJ_mul_ofReal_bound hz (ρ := ‖ν‖) (norm_nonneg ν)
  have hF0 := intervalIntegrable_sin_cos_cpow (a := μ) (b := ν + 1) hμ (by simp; linarith)
  refine (hF0.norm.const_mul (A * B)).mono_fun ?_ ?_
  · have hJ : ∀ l : ℂ, Measurable fun t : ℂ => besselJ l t := fun l => by
      have : (fun t : ℂ => besselJ l t) = fun t => (1 / 2 * t) ^ l * besselE l t :=
        funext fun t => besselJ_eq_mul_besselE l t
      rw [this]
      have hE := (continuous_besselE l).measurable
      fun_prop
    refine Measurable.aestronglyMeasurable ?_
    have h1 := hJ μ; have h2 := hJ ν
    have hcot : (fun θ : ℝ => Real.cot θ) = fun θ => Real.cos θ / Real.sin θ :=
      funext Real.cot_eq_cos_div_sin
    simp only [hcot]
    fun_prop
  · rw [uIoc_of_le (by linarith)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (volume.ae_ne (π / 2))]
      with θ hθ hne
    have hθ2 : θ ∈ Ioo (0 : ℝ) (π / 2) := ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ2.1 (by linarith [hθ2.2])
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ2.1], hθ2.2⟩
    have hs1 := Real.sin_le_one θ
    have hc1 := Real.cos_le_one θ
    have h1 := hA μ le_rfl (Real.sin θ ^ 2) (by positivity) (by nlinarith)
    have h2 := hB ν le_rfl (Real.cos θ ^ 2) (by positivity) (by nlinarith)
    push_cast at h1 h2
    have hp : ∀ t : ℝ, 0 < t → ∀ a : ℝ, (t ^ 2) ^ a = t ^ (2 * a) := fun t ht a => by
      rw [Real.rpow_mul ht.le, Real.rpow_two]
    rw [hp _ hs] at h1
    rw [hp _ hc] at h2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, norm_mul, norm_mul,
      norm_cpow_eq_rpow_re_of_pos hs, norm_cpow_eq_rpow_re_of_pos hc, Real.cot_eq_cos_div_sin,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hc hs)]
    have e1 : Real.sin θ ^ (2 * μ - 1).re = Real.sin θ ^ (2 * μ.re) / Real.sin θ := by
      rw [← Real.rpow_sub_one hs.ne']; congr 1; simp
    have e2 : Real.cos θ ^ (2 * (ν + 1) - 1).re = Real.cos θ ^ (2 * ν.re) * Real.cos θ := by
      rw [← Real.rpow_add_one hc.ne']; congr 1; simp; ring
    rw [e1, e2]
    have := Real.rpow_nonneg hs.le (2 * μ.re)
    have := Real.rpow_nonneg hc.le (2 * ν.re)
    calc ‖besselJ μ (z * (Real.sin θ : ℂ) ^ 2)‖ * ‖besselJ ν (z * (Real.cos θ : ℂ) ^ 2)‖ *
        (Real.cos θ / Real.sin θ) ≤ A * Real.sin θ ^ (2 * μ.re) *
          (B * Real.cos θ ^ (2 * ν.re)) * (Real.cos θ / Real.sin θ) := by
          gcongr
          · simpa using h1
          · simpa using h2
      _ = _ := by ring

set_option maxHeartbeats 1600000 in
/-- **DLMF 10.22.24**: for `ℜμ > 0`, `ℜν > −1` (`z ≠ 0`),
`∫_0^{π/2} J_μ(z sin²θ) J_ν(z cos²θ) cot θ dθ = ½μ^{−1} J_{μ+ν}(z)`. -/
theorem dlmf_10_22_24 {μ ν : ℂ} (hμ : 0 < μ.re) (hν : -1 < ν.re) {z : ℂ} (hz : z ≠ 0) :
    ∫ θ in (0 : ℝ)..(π / 2), besselJ μ (z * (Real.sin θ : ℂ) ^ 2) *
      besselJ ν (z * (Real.cos θ : ℂ) ^ 2) * (Real.cot θ : ℂ) =
      1 / 2 * μ⁻¹ * besselJ (μ + ν) z := by
  have hπ := Real.pi_pos
  set u : ℂ := 1 / 4 * z ^ 2
  have hS := hasSum_integral_sin_cos_series (besselC_entire μ) (besselC_entire ν) 2
    (a := μ) (b := ν + 1) hμ (by simp; linarith) u u
  have hint : ∫ θ in (0 : ℝ)..(π / 2), besselJ μ (z * (Real.sin θ : ℂ) ^ 2) *
      besselJ ν (z * (Real.cos θ : ℂ) ^ 2) * (Real.cot θ : ℂ) =
      (1 / 2 * z) ^ μ * (1 / 2 * z) ^ ν * ∫ θ in (0 : ℝ)..(π / 2),
        pseries (besselC μ) (u * (Real.sin θ : ℂ) ^ (2 * 2)) * (Real.sin θ : ℂ) ^ (2 * μ - 1) *
          (pseries (besselC ν) (u * (Real.cos θ : ℂ) ^ (2 * 2)) *
            (Real.cos θ : ℂ) ^ (2 * (ν + 1) - 1)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [volume.ae_ne (π / 2)] with θ hne hθ
    rw [uIoc_of_le (by linarith)] at hθ
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2])
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], lt_of_le_of_ne hθ.2 hne⟩
    have hs0 : (Real.sin θ : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
    have hc0 : (Real.cos θ : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
    have e1 : (Real.sin θ : ℂ) ^ (2 * μ - 1) =
        (Real.sin θ : ℂ) ^ μ * (Real.sin θ : ℂ) ^ μ / (Real.sin θ : ℂ) := by
      rw [← cpow_add _ _ hs0, show μ + μ = 2 * μ - 1 + 1 by ring, cpow_add _ _ hs0, cpow_one]
      field_simp
    have e2 : (Real.cos θ : ℂ) ^ (2 * (ν + 1) - 1) =
        (Real.cos θ : ℂ) ^ ν * (Real.cos θ : ℂ) ^ ν * (Real.cos θ : ℂ) := by
      rw [← cpow_add _ _ hc0, show 2 * (ν + 1) - 1 = ν + ν + 1 by ring, cpow_add _ _ hc0, cpow_one]
    rw [besselJ_eq_mul_besselE, besselJ_eq_mul_besselE,
      show 1 / 2 * (z * (Real.sin θ : ℂ) ^ 2) = (Real.sin θ : ℂ) * ((Real.sin θ : ℂ) * (1 / 2 * z)) by
        ring,
      show 1 / 2 * (z * (Real.cos θ : ℂ) ^ 2) = (Real.cos θ : ℂ) * ((Real.cos θ : ℂ) * (1 / 2 * z)) by
        ring,
      ofReal_pos_mul_cpow hs, ofReal_pos_mul_cpow hs, ofReal_pos_mul_cpow hc, ofReal_pos_mul_cpow hc,
      e1, e2, Real.cot_eq_cos_div_sin, ofReal_div]
    unfold besselE pseries
    rw [show 1 / 4 * (z * (Real.sin θ : ℂ) ^ 2) ^ 2 = u * (Real.sin θ : ℂ) ^ (2 * 2) by
        simp only [u]; ring,
      show 1 / 4 * (z * (Real.cos θ : ℂ) ^ 2) ^ 2 = u * (Real.cos θ : ℂ) ^ (2 * 2) by
        simp only [u]; ring]
    field_simp
  rw [hint, ← hS.tsum_eq, hS.summable.tsum_prod' fun j => hS.summable.prod_factor j,
    tsum_tsum_eq_tsum_antidiagonal hS.summable]
  have hμ0 : μ ≠ 0 := fun h => by rw [h, zero_re] at hμ; exact lt_irrefl 0 hμ
  have hdiag : ∀ n : ℕ, ∑ x ∈ antidiagonal n, besselC μ x.1 * u ^ x.1 * (besselC ν x.2 * u ^ x.2) *
      (1 / 2 * dlmfBeta (μ + ((2 : ℕ) : ℂ) * x.1) (ν + 1 + ((2 : ℕ) : ℂ) * x.2)) =
      1 / 2 * μ⁻¹ * (besselC (μ + ν) n * u ^ n) := by
    intro n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hGD : Gamma (μ + ν + 2 * n + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    set C : ℂ := u ^ n * (-1) ^ n / (2 * μ * Gamma (μ + ν + 2 * n + 1))
    have hterm : ∀ j ∈ range (n + 1),
        besselC μ j * u ^ j * (besselC ν (n - j) * u ^ (n - j)) *
          (1 / 2 * dlmfBeta (μ + ((2 : ℕ) : ℂ) * j) (ν + 1 + ((2 : ℕ) : ℂ) * ((n - j : ℕ) : ℂ))) =
        C * (rotheA j μ * rotheB (n - j) ν) := by
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hk0 : (0 : ℝ) ≤ ((n - j : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [rotheA_eq_Gamma j hμ, rotheB_eq_Gamma (n - j) (by simp; linarith)]
      unfold besselC dlmfBeta
      have hG1 : Gamma (μ + j + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
      have hG2 : Gamma (ν + ((n - j : ℕ) : ℂ) + 1) ≠ 0 :=
        Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
      rw [show μ + ((2 : ℕ) : ℂ) * j = μ + 2 * (j : ℂ) by push_cast; ring,
        show ν + 1 + ((2 : ℕ) : ℂ) * ((n - j : ℕ) : ℂ) = ν + 2 * ((n - j : ℕ) : ℂ) + 1 by
          push_cast; ring,
        show μ + 2 * (j : ℂ) + (ν + 2 * ((n - j : ℕ) : ℂ) + 1) = μ + ν + 2 * n + 1 by
          push_cast [Nat.cast_sub hjn]; ring]
      have hsign : (-1 : ℂ) ^ j * (-1) ^ (n - j) = (-1) ^ n := by
        rw [← pow_add, Nat.add_sub_cancel' hjn]
      have hupow : u ^ j * u ^ (n - j) = u ^ n := by rw [← pow_add, Nat.add_sub_cancel' hjn]
      have hfj : (j ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hfk : ((n - j) ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      simp only [C]
      rw [← hsign, ← hupow]
      field_simp
    rw [sum_congr rfl hterm, ← mul_sum, rothe_hagen, rotheB_eq_Gamma n (by simp; linarith)]
    have hG3 : Gamma (μ + ν + n + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hfn : (n ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    simp only [C]
    unfold besselC
    field_simp
  simp only [hdiag]
  have hz2 : (1 / 2 : ℂ) * z ≠ 0 := mul_ne_zero (by norm_num) hz
  rw [tsum_mul_left, besselJ_eq_mul_besselE, cpow_add _ _ hz2]
  unfold besselE
  rw [show (1 / 4 : ℂ) * z ^ 2 = u from rfl]
  ring

/-- `θ ↦ J_μ(z sin²θ) J_ν(z cos²θ) tan θ` is 10.22.24's integrand reflected (`μ ↔ ν`). -/
theorem integral_besselJ_sq_tan {μ ν : ℂ} (hμ : -1 < μ.re) (hν : 0 < ν.re) {z : ℂ} (hz : z ≠ 0) :
    ∫ θ in (0 : ℝ)..(π / 2), besselJ μ (z * (Real.sin θ : ℂ) ^ 2) *
      besselJ ν (z * (Real.cos θ : ℂ) ^ 2) * (Real.tan θ : ℂ) =
      1 / 2 * ν⁻¹ * besselJ (μ + ν) z := by
  set F : ℝ → ℂ := fun θ => besselJ μ (z * (Real.sin θ : ℂ) ^ 2) *
    besselJ ν (z * (Real.cos θ : ℂ) ^ 2) * (Real.tan θ : ℂ)
  have h : ∫ θ in (0 : ℝ)..(π / 2), F θ = ∫ t in (0 : ℝ)..(π / 2), F (π / 2 - t) := by
    rw [intervalIntegral.integral_comp_sub_left F (π / 2), sub_self, sub_zero]
  rw [h, intervalIntegral.integral_congr (g := fun θ : ℝ =>
      besselJ ν (z * (Real.sin θ : ℂ) ^ 2) * besselJ μ (z * (Real.cos θ : ℂ) ^ 2) * (Real.cot θ : ℂ))
      (fun θ _ => by
        simp only [F, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, Real.tan_eq_sin_div_cos,
          Real.cot_eq_cos_div_sin]
        ring),
    dlmf_10_22_24 hν hμ hz, add_comm]

/-- **DLMF 10.22.23 at `α = 0`** (`ℜμ, ℜν > 0`, `z ≠ 0`), stated literally with `α = 0`:
`∫_0^{π/2} J_μ(z sin²θ) J_ν(z cos²θ) (sin θ)^{2α−1} sec θ dθ =
(μ + ν + α)Γ(μ + α)2^{α−1}/(νΓ(μ + 1)z^α) J_{μ+ν+α}(z)`. For `α ≠ 0` the formula is false (errata). -/
theorem dlmf_10_22_23_alpha_zero {μ ν : ℂ} (hμ : 0 < μ.re) (hν : 0 < ν.re) {z : ℂ} (hz : z ≠ 0) :
    ∫ θ in (0 : ℝ)..(π / 2), besselJ μ (z * (Real.sin θ : ℂ) ^ 2) *
      besselJ ν (z * (Real.cos θ : ℂ) ^ 2) * (Real.sin θ : ℂ) ^ (2 * (0 : ℂ) - 1) *
        (Real.cos θ : ℂ)⁻¹ =
      (μ + ν + 0) * Gamma (μ + 0) * 2 ^ ((0 : ℂ) - 1) / (ν * Gamma (μ + 1) * z ^ (0 : ℂ)) *
        besselJ (μ + ν + 0) z := by
  have hπ := Real.pi_pos
  have h1 := intervalIntegrable_besselJ_sq_cot hμ (by linarith) hz
  have h2 : IntervalIntegrable (fun θ : ℝ => besselJ μ (z * (Real.sin θ : ℂ) ^ 2) *
      besselJ ν (z * (Real.cos θ : ℂ) ^ 2) * (Real.tan θ : ℂ)) volume 0 (π / 2) := by
    have := (intervalIntegrable_besselJ_sq_cot hν (by linarith : -1 < μ.re) hz).comp_sub_left (π / 2)
    rw [sub_self, sub_zero] at this
    convert this.symm using 1
    funext θ
    simp only [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, Real.tan_eq_sin_div_cos,
      Real.cot_eq_cos_div_sin]
    ring
  rw [intervalIntegral.integral_congr_ae (g := fun θ : ℝ =>
      besselJ μ (z * (Real.sin θ : ℂ) ^ 2) * besselJ ν (z * (Real.cos θ : ℂ) ^ 2) * (Real.cot θ : ℂ) +
        besselJ μ (z * (Real.sin θ : ℂ) ^ 2) * besselJ ν (z * (Real.cos θ : ℂ) ^ 2) * (Real.tan θ : ℂ))
      (by
        filter_upwards [volume.ae_ne (π / 2)] with θ hne hθ
        rw [uIoc_of_le (by linarith)] at hθ
        have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2])
        have hc : 0 < Real.cos θ :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], lt_of_le_of_ne hθ.2 hne⟩
        have hs0 : (Real.sin θ : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
        have hc0 : (Real.cos θ : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
        have hsc : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
          rw [← ofReal_pow, ← ofReal_pow, ← ofReal_add, Real.sin_sq_add_cos_sq, ofReal_one]
        rw [show (2 : ℂ) * 0 - 1 = -1 by ring, cpow_neg_one, Real.cot_eq_cos_div_sin,
          Real.tan_eq_sin_div_cos, ofReal_div, ofReal_div]
        field_simp
        linear_combination (-besselJ μ (z * (Real.sin θ : ℂ) ^ 2) *
          besselJ ν (z * (Real.cos θ : ℂ) ^ 2)) * hsc),
    intervalIntegral.integral_add h1 h2, dlmf_10_22_24 hμ (by linarith) hz,
    integral_besselJ_sq_tan (by linarith) hν hz]
  have hμ0 : μ ≠ 0 := fun h => by rw [h, zero_re] at hμ; exact lt_irrefl 0 hμ
  have hν0 : ν ≠ 0 := fun h => by rw [h, zero_re] at hν; exact lt_irrefl 0 hν
  have hG := Complex.Gamma_ne_zero_of_re_pos hμ
  rw [Complex.Gamma_add_one μ hμ0]
  simp only [add_zero, cpow_zero, zero_sub, cpow_neg_one]
  field_simp
  ring

end Azurite.DLMF
