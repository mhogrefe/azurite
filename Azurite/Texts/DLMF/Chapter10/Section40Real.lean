/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section32
public import Azurite.Texts.DLMF.Chapter10.Section40

@[expose] public section

/-!
# DLMF §10.40(ii): error bounds for real argument and order

For `x > 0`, `ν` real and `ℓ ≥ |ν| − ½` the remainder of 10.40.2 after `ℓ` terms is `θa_ℓ(ν)x^{−ℓ}` with `0 ≤ θ ≤ 1`: it has the
sign of the first neglected term and does not exceed it (`dlmf_10_40_ii`). From 10.32.8,
`K_ν(x) = (π/(2x))^{½}e^{−x} x^{ν+½}/Γ(ν+½) ∫₀^∞ s^{ν−½}(1 + ½s)^{ν−½}e^{−xs}ds`, and the binomial series of `(1 + y)^α`, `y ≥ 0`,
has that property when `ℓ ≥ α` (`binR_mem`, by induction on `ℓ`: the remainder is an integral of the one for `α − 1`, `ℓ − 1`).
DLMF's condition `ℓ ≥ 1` is not needed.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The binomial series -/

/-- The binomial coefficient `\binom{α}{k}`. -/
noncomputable def binC : ℝ → ℕ → ℝ
  | _, 0 => 1
  | α, k + 1 => α / (k + 1) * binC (α - 1) k

theorem binC_succ (α : ℝ) (k : ℕ) : binC α (k + 1) = binC α k * (α - k) / (k + 1) := by
  induction k generalizing α with
  | zero => simp [binC]
  | succ k ih =>
    have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((k : ℝ) + 1 + 1) ≠ 0 := by positivity
    rw [binC, ih (α - 1), binC]
    push_cast; field_simp; ring

/-- `(1 + y)^α − ∑_{k<ℓ}\binom{α}{k}y^k`. -/
noncomputable def binR (α : ℝ) (ℓ : ℕ) (y : ℝ) : ℝ := (1 + y) ^ α - ∑ k ∈ Finset.range ℓ, binC α k * y ^ k

theorem hasDerivAt_binR (α : ℝ) (ℓ : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt (binR α (ℓ + 1)) (α * binR (α - 1) ℓ y) y := by
  have h1 : HasDerivAt (fun y : ℝ => (1 + y) ^ α) (α * (1 + y) ^ (α - 1)) y :=
    (((hasDerivAt_id' y).const_add 1).rpow_const (Or.inl (by positivity))).congr_deriv (by ring)
  have h2 : HasDerivAt (fun y : ℝ => ∑ k ∈ Finset.range ℓ, binC α (k + 1) * y ^ (k + 1))
      (∑ k ∈ Finset.range ℓ, binC α (k + 1) * (((k + 1 : ℕ) : ℝ) * y ^ k)) y :=
    HasDerivAt.fun_sum fun k _ => by simpa using ((hasDerivAt_id' y).pow (k + 1)).const_mul (binC α (k + 1))
  have h3 := h1.sub (h2.add_const (binC α 0))
  refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · simp only [binR]
    rw [Finset.sum_range_succ', pow_zero, mul_one]; rfl
  · rw [binR, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [binC]; push_cast; field_simp

theorem binR_succ_zero (α : ℝ) (ℓ : ℕ) : binR α (ℓ + 1) 0 = 0 := by
  rw [binR, Finset.sum_range_succ']; simp [binC]

theorem le_of_deriv_le_Ici {f g f' g' : ℝ → ℝ} (hf : ∀ y, 0 ≤ y → HasDerivAt f (f' y) y)
    (hg : ∀ y, 0 ≤ y → HasDerivAt g (g' y) y) (h0 : f 0 = g 0) (h : ∀ y, 0 ≤ y → f' y ≤ g' y) {y : ℝ} (hy : 0 ≤ y) :
    f y ≤ g y := by
  have hd : ∀ y, 0 ≤ y → HasDerivAt (fun y => g y - f y) (g' y - f' y) y := fun y hy => (hg y hy).sub (hf y hy)
  have hm : MonotoneOn (fun y => g y - f y) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      fun y hy => by rw [(hd y (interior_subset hy)).deriv]; exact sub_nonneg.2 (h y (interior_subset hy))
  have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy
  simp only at this
  linarith

/-- The remainder of the binomial series lies between `0` and the first neglected term, `ℓ ≥ α`, `y ≥ 0`. -/
theorem binR_mem (ℓ : ℕ) : ∀ α : ℝ, α ≤ ℓ → ∀ y : ℝ, 0 ≤ y →
    (0 ≤ binC α ℓ → 0 ≤ binR α ℓ y ∧ binR α ℓ y ≤ binC α ℓ * y ^ ℓ) ∧
    (binC α ℓ ≤ 0 → binC α ℓ * y ^ ℓ ≤ binR α ℓ y ∧ binR α ℓ y ≤ 0) := by
  induction ℓ with
  | zero =>
    intro α hα y hy
    have e : binR α 0 y = (1 + y) ^ α := by simp [binR]
    have h1 : 0 < (1 + y) ^ α := Real.rpow_pos_of_pos (by linarith) _
    have h2 : (1 + y) ^ α ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by simpa using hα)
    rw [e]; simp only [binC, pow_zero, mul_one]
    exact ⟨fun _ => ⟨h1.le, h2⟩, fun h => absurd h (by norm_num)⟩
  | succ ℓ ih =>
    intro α hα y hy
    have hα' : α - 1 ≤ ℓ := by push_cast at hα; linarith
    have hl : (0 : ℝ) < ℓ + 1 := by positivity
    set c := binC (α - 1) ℓ with hc
    have hC : binC α (ℓ + 1) * (ℓ + 1) = α * c := by rw [binC, hc]; field_simp
    have h0 : ∀ t : ℝ, HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := fun t => hasDerivAt_const t 0
    have hp : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun t : ℝ => binC α (ℓ + 1) * t ^ (ℓ + 1)) (α * c * t ^ ℓ) t := fun t _ =>
      (((hasDerivAt_id' t).pow (ℓ + 1)).const_mul _).congr_deriv (by
        push_cast; linear_combination t ^ ℓ * hC)
    have hz : binC α (ℓ + 1) * (0 : ℝ) ^ (ℓ + 1) = 0 := by simp
    constructor
    · intro hs
      have hac : 0 ≤ α * c := by rw [← hC]; positivity
      have key : ∀ t, 0 ≤ t → 0 ≤ α * binR (α - 1) ℓ t ∧ α * binR (α - 1) ℓ t ≤ α * c * t ^ ℓ := fun t ht => by
        obtain ⟨a, b⟩ := ih (α - 1) hα' t ht
        rcases lt_trichotomy α 0 with h | h | h
        · obtain ⟨b1, b2⟩ := b (nonpos_of_mul_nonneg_right hac h)
          exact ⟨mul_nonneg_of_nonpos_of_nonpos h.le b2, by rw [mul_assoc]; exact mul_le_mul_of_nonpos_left b1 h.le⟩
        · simp [h]
        · obtain ⟨a1, a2⟩ := a (nonneg_of_mul_nonneg_right hac h)
          exact ⟨mul_nonneg h.le a1, by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left a2 h.le⟩
      exact ⟨le_of_deriv_le_Ici (fun t _ => h0 t) (fun t ht => hasDerivAt_binR α ℓ ht) (binR_succ_zero α ℓ).symm
          (fun t ht => (key t ht).1) hy,
        le_of_deriv_le_Ici (fun t ht => hasDerivAt_binR α ℓ ht) hp (by rw [binR_succ_zero, hz])
          (fun t ht => (key t ht).2) hy⟩
    · intro hs
      have hac : α * c ≤ 0 := by rw [← hC]; exact mul_nonpos_of_nonpos_of_nonneg hs hl.le
      have key : ∀ t, 0 ≤ t → α * c * t ^ ℓ ≤ α * binR (α - 1) ℓ t ∧ α * binR (α - 1) ℓ t ≤ 0 := fun t ht => by
        obtain ⟨a, b⟩ := ih (α - 1) hα' t ht
        rcases lt_trichotomy α 0 with h | h | h
        · obtain ⟨a1, a2⟩ := a (by by_contra hn; push Not at hn; linarith [mul_pos_of_neg_of_neg h hn])
          exact ⟨by rw [mul_assoc]; exact mul_le_mul_of_nonpos_left a2 h.le, mul_nonpos_of_nonpos_of_nonneg h.le a1⟩
        · simp [h]
        · obtain ⟨b1, b2⟩ := b (by by_contra hn; push Not at hn; linarith [mul_pos h hn])
          exact ⟨by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left b1 h.le, mul_nonpos_of_nonneg_of_nonpos h.le b2⟩
      exact ⟨le_of_deriv_le_Ici hp (fun t ht => hasDerivAt_binR α ℓ ht) (by rw [binR_succ_zero, hz])
          (fun t ht => (key t ht).1) hy,
        le_of_deriv_le_Ici (fun t ht => hasDerivAt_binR α ℓ ht) (fun t _ => h0 t) (binR_succ_zero α ℓ)
          (fun t ht => (key t ht).2) hy⟩

/-! ### The Laplace integral -/

/-- `a_k(ν)` as a real number. -/
noncomputable def hankelAr (ν : ℝ) (k : ℕ) : ℝ :=
  (∏ j ∈ Finset.range k, (4 * ν ^ 2 - (2 * (j : ℝ) + 1) ^ 2)) / (k ! * 8 ^ k)

theorem hankelAr_ofReal (ν : ℝ) (k : ℕ) : ((hankelAr ν k : ℝ) : ℂ) = hankelA ν k := by
  rw [hankelAr, hankelA]; push_cast; rfl

theorem hankelAr_abs (ν : ℝ) (k : ℕ) : hankelAr |ν| k = hankelAr ν k := by simp [hankelAr]

/-- `Γ(ν+½+k)\binom{ν−½}{k}2^{−k}/Γ(ν+½) = a_k(ν)`. -/
theorem gamma_mul_binC {ν : ℝ} (hν : -1 / 2 < ν) (k : ℕ) :
    Real.Gamma (ν + 1 / 2 + k) * binC (ν - 1 / 2) k / 2 ^ k = Real.Gamma (ν + 1 / 2) * hankelAr ν k := by
  induction k with
  | zero => simp [binC, hankelAr]
  | succ k ih =>
    have hp : ν + 1 / 2 + k ≠ 0 := by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hr : hankelAr ν (k + 1) = hankelAr ν k * (4 * ν ^ 2 - (2 * k + 1) ^ 2) / (8 * (k + 1)) := by
      have := hankelA_succ ν k
      rw [← hankelAr_ofReal, ← hankelAr_ofReal] at this
      exact_mod_cast this
    rw [show ν + 1 / 2 + ((k + 1 : ℕ) : ℝ) = ν + 1 / 2 + k + 1 by push_cast; ring, Real.Gamma_add_one hp, binC_succ, hr,
      pow_succ]
    field_simp at ih ⊢
    linear_combination (8 * (2 * ν + 1 + 2 * k) * (2 * ν - 1 - 2 * k)) * ih

/-- `x^{ν+½}/Γ(ν+½)∫₀^∞ s^{ν−½}(1+½s)^{ν−½}e^{−xs}ds = (2x/π)^{½}e^xK_ν(x)`. -/
theorem besselKr_eq_laplace {ν : ℝ} (hν : -1 / 2 < ν) {x : ℝ} (hx : 0 < x) :
    besselKr ν x = √(π / (2 * x)) * Real.exp (-x) * (x ^ (ν + 1 / 2) / Real.Gamma (ν + 1 / 2) *
      ∫ s in Ioi (0 : ℝ), s ^ (ν - 1 / 2) * Real.exp (-(x * s)) * (1 + s / 2) ^ (ν - 1 / 2)) := by
  have hπ := Real.pi_pos
  have h := dlmf_10_32_8_t (ν := (ν : ℂ)) (by simpa using hν) (z := (x : ℂ)) (by simpa using hx)
  have e : ∫ t in Ioi (1 : ℝ), cexp (-((x : ℂ) * t)) * ((t : ℂ) ^ 2 - 1) ^ ((ν : ℂ) - 1 / 2) =
      ((Real.exp (-x) * 2 ^ (ν - 1 / 2) *
        ∫ s in Ioi (0 : ℝ), s ^ (ν - 1 / 2) * Real.exp (-(x * s)) * (1 + s / 2) ^ (ν - 1 / 2) : ℝ) : ℂ) := by
    have h1 := (measurePreserving_add_right volume (1 : ℝ)).setIntegral_preimage_emb (measurableEmbedding_addRight 1)
      (fun t : ℝ => cexp (-((x : ℂ) * t)) * ((t : ℂ) ^ 2 - 1) ^ ((ν : ℂ) - 1 / 2)) (Ioi 1)
    rw [show (fun s : ℝ => s + 1) ⁻¹' Ioi 1 = Ioi 0 by ext s; simp] at h1
    rw [← h1, ← integral_const_mul, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs' : (0 : ℝ) < s := hs
    have e1 : (((s + 1 : ℝ) : ℂ) ^ 2 - 1) = ((2 * s * (1 + s / 2) : ℝ) : ℂ) := by push_cast; ring
    have e2 : ((ν : ℂ) - 1 / 2) = ((ν - 1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    have e3 : -((x : ℂ) * ((s + 1 : ℝ) : ℂ)) = ((-x + -(x * s) : ℝ) : ℂ) := by push_cast; ring
    rw [e1, e2, e3, ← ofReal_cpow (by positivity), ← ofReal_exp, ← ofReal_mul, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by norm_num) hs'.le, Real.exp_add]
    congr 1; ring
  rw [e] at h
  have e4 : (1 / 2 * (x : ℂ)) ^ (ν : ℂ) = (((x / 2) ^ ν : ℝ) : ℂ) := by
    rw [ofReal_cpow (by positivity)]; push_cast; congr 1; ring
  have e5 : Complex.Gamma ((ν : ℂ) + 1 / 2) = ((Real.Gamma (ν + 1 / 2) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  rw [e4, e5, ← besselKr_eq ν hx] at h
  have h' : besselKr ν x = √π * (x / 2) ^ ν / Real.Gamma (ν + 1 / 2) * (Real.exp (-x) * 2 ^ (ν - 1 / 2) *
      ∫ s in Ioi (0 : ℝ), s ^ (ν - 1 / 2) * Real.exp (-(x * s)) * (1 + s / 2) ^ (ν - 1 / 2)) := by
    exact_mod_cast h
  have hc : √π * (x / 2) ^ ν * 2 ^ (ν - 1 / 2) = √(π / (2 * x)) * x ^ (ν + 1 / 2) := by
    have h2 : (0 : ℝ) < 2 ^ ν := by positivity
    rw [Real.div_rpow hx.le (by norm_num), Real.rpow_sub (by norm_num), Real.rpow_add hx, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow, Real.sqrt_div hπ.le, Real.sqrt_mul (by norm_num)]
    have := Real.sqrt_pos.2 hx
    field_simp
  rw [h']
  linear_combination (Real.exp (-x) / Real.Gamma (ν + 1 / 2) *
    ∫ s in Ioi (0 : ℝ), s ^ (ν - 1 / 2) * Real.exp (-(x * s)) * (1 + s / 2) ^ (ν - 1 / 2)) * hc

/-- **DLMF §10.40(ii)** for `ν > −½`. -/
theorem dlmf_10_40_ii_aux {ν : ℝ} (hν : -1 / 2 < ν) {x : ℝ} (hx : 0 < x) {ℓ : ℕ} (hℓ : ν - 1 / 2 ≤ ℓ) :
    ∃ θ ∈ Icc (0 : ℝ) 1, besselKr ν x = √(π / (2 * x)) * Real.exp (-x) *
      (∑ k ∈ Finset.range ℓ, hankelAr ν k / x ^ k + θ * (hankelAr ν ℓ / x ^ ℓ)) := by
  have hΓ : 0 < Real.Gamma (ν + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hxp : 0 < x ^ (ν + 1 / 2) := Real.rpow_pos_of_pos hx _
  set w : ℝ → ℝ := fun s => s ^ (ν - 1 / 2) * Real.exp (-(x * s)) with hw
  have hw0 : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ w s := fun s hs =>
    mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_pos _).le
  -- moments
  have hmom : ∀ k : ℕ, ∀ s ∈ Ioi (0 : ℝ), w s * (s / 2) ^ k =
      1 / 2 ^ k * (s ^ (ν + 1 / 2 + k - 1) * Real.exp (-(x * s))) := fun k s hs => by
    have hs' : (0 : ℝ) < s := hs
    simp only [hw]
    rw [show ν + 1 / 2 + (k : ℝ) - 1 = ν - 1 / 2 + k by ring, Real.rpow_add hs', Real.rpow_natCast, div_pow]; ring
  have hpk : ∀ k : ℕ, 0 < ν + 1 / 2 + k := fun k => by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
  have hI : ∀ k : ℕ, IntegrableOn (fun s => w s * (s / 2) ^ k) (Ioi 0) := fun k => by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := ν + 1 / 2 + k - 1) (p := 1) (b := x)
      (by linarith [hpk k]) one_pos hx
    refine IntegrableOn.congr_fun (h.const_mul (1 / 2 ^ k)) (fun s hs => ?_) measurableSet_Ioi
    rw [hmom k s hs, Real.rpow_one, neg_mul]
  have hV : ∀ k : ℕ, ∫ s in Ioi (0 : ℝ), w s * (s / 2) ^ k =
      Real.Gamma (ν + 1 / 2 + k) / (2 ^ k * (x ^ (ν + 1 / 2) * x ^ k)) := fun k => by
    rw [setIntegral_congr_fun measurableSet_Ioi (hmom k), integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (hpk k) hx, one_div x, Real.inv_rpow hx.le, Real.rpow_add hx,
      Real.rpow_natCast]
    field_simp
  have hK := besselKr_eq_laplace hν hx
  have hf : IntegrableOn (fun s => w s * (1 + s / 2) ^ (ν - 1 / 2)) (Ioi 0) := by
    by_contra hn
    have h0 := besselKr_pos ν hx
    rw [hK, integral_undef hn, mul_zero, mul_zero] at h0
    exact lt_irrefl _ h0
  set J := ∫ s in Ioi (0 : ℝ), w s * binR (ν - 1 / 2) ℓ (s / 2) with hJ
  have hS : IntegrableOn (fun s => ∑ k ∈ Finset.range ℓ, binC (ν - 1 / 2) k * (w s * (s / 2) ^ k)) (Ioi 0) :=
    integrable_finsetSum _ fun k _ => (hI k).const_mul _
  have hR : ∀ s, w s * binR (ν - 1 / 2) ℓ (s / 2) = w s * (1 + s / 2) ^ (ν - 1 / 2) -
      ∑ k ∈ Finset.range ℓ, binC (ν - 1 / 2) k * (w s * (s / 2) ^ k) := fun s => by
    rw [binR, mul_sub, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun k _ => by ring
  have hRi : IntegrableOn (fun s => w s * binR (ν - 1 / 2) ℓ (s / 2)) (Ioi 0) := by
    simp only [hR]; exact hf.sub hS
  set c := x ^ (ν + 1 / 2) / Real.Gamma (ν + 1 / 2) with hc
  have hterm : ∀ k : ℕ, c * (binC (ν - 1 / 2) k *
      ∫ s in Ioi (0 : ℝ), w s * (s / 2) ^ k) = hankelAr ν k / x ^ k := fun k => by
    rw [hV]
    have := gamma_mul_binC hν k
    have e : c * (binC (ν - 1 / 2) k * (Real.Gamma (ν + 1 / 2 + k) / (2 ^ k * (x ^ (ν + 1 / 2) * x ^ k)))) =
        (Real.Gamma (ν + 1 / 2 + k) * binC (ν - 1 / 2) k / 2 ^ k) / Real.Gamma (ν + 1 / 2) / x ^ k := by
      rw [hc]; field_simp
    rw [e, this, mul_div_cancel_left₀ _ hΓ.ne']
  have hsplit : c * ∫ s in Ioi (0 : ℝ), w s * (1 + s / 2) ^ (ν - 1 / 2) =
      ∑ k ∈ Finset.range ℓ, hankelAr ν k / x ^ k + c * J := by
    have h1 : J = (∫ s in Ioi (0 : ℝ), w s * (1 + s / 2) ^ (ν - 1 / 2)) -
        ∑ k ∈ Finset.range ℓ, binC (ν - 1 / 2) k * ∫ s in Ioi (0 : ℝ), w s * (s / 2) ^ k := by
      simp only [hJ, hR]
      rw [integral_sub hf hS, integral_finsetSum _ fun k _ => (hI k).const_mul _]
      simp only [integral_const_mul]
    rw [h1, mul_sub, Finset.mul_sum]
    simp only [hterm]; ring
  -- the remainder lies between `0` and the first neglected term
  have hc0 : 0 < c := div_pos hxp hΓ
  set M := ∫ s in Ioi (0 : ℝ), w s * (s / 2) ^ ℓ with hM
  have hCM : ∫ s in Ioi (0 : ℝ), binC (ν - 1 / 2) ℓ * (w s * (s / 2) ^ ℓ) = binC (ν - 1 / 2) ℓ * M := integral_const_mul _ _
  have hmem := fun s (hs : s ∈ Ioi (0 : ℝ)) => binR_mem ℓ _ hℓ (s / 2) (by have : (0 : ℝ) < s := hs; positivity)
  have hfin : ∃ θ ∈ Icc (0 : ℝ) 1, c * J = θ * (hankelAr ν ℓ / x ^ ℓ) := by
    rw [← hterm ℓ]
    have h0 : ∀ {f : ℝ → ℝ}, (∀ s ∈ Ioi (0 : ℝ), 0 ≤ f s) → 0 ≤ ∫ s in Ioi (0 : ℝ), f s :=
      fun h => setIntegral_nonneg measurableSet_Ioi h
    rcases le_total 0 (binC (ν - 1 / 2) ℓ) with hs | hs
    · have j1 : 0 ≤ J := h0 fun s hs' => mul_nonneg (hw0 s hs') ((hmem s hs').1 hs).1
      have j2 : J ≤ binC (ν - 1 / 2) ℓ * M := by
        rw [← hCM]
        refine setIntegral_mono_on hRi ((hI ℓ).const_mul _) measurableSet_Ioi fun s hs' => ?_
        have := mul_le_mul_of_nonneg_left ((hmem s hs').1 hs).2 (hw0 s hs')
        linarith
      rcases eq_or_lt_of_le (j1.trans j2) with he | he
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [show J = 0 by linarith]; ring⟩
      · exact ⟨J / (binC (ν - 1 / 2) ℓ * M), ⟨div_nonneg j1 he.le, (div_le_one he).2 j2⟩, by
          change c * J = J / (binC (ν - 1 / 2) ℓ * M) * (c * (binC (ν - 1 / 2) ℓ * M))
          linear_combination (-c) * div_mul_cancel₀ J he.ne'⟩
    · have j1 : J ≤ 0 := by
        have := h0 (f := fun s => -(w s * binR (ν - 1 / 2) ℓ (s / 2))) fun s hs' =>
          neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (hw0 s hs') ((hmem s hs').2 hs).2)
        rw [integral_neg] at this; linarith
      have j2 : binC (ν - 1 / 2) ℓ * M ≤ J := by
        rw [← hCM]
        refine setIntegral_mono_on ((hI ℓ).const_mul _) hRi measurableSet_Ioi fun s hs' => ?_
        have := mul_le_mul_of_nonneg_left ((hmem s hs').2 hs).1 (hw0 s hs')
        linarith
      rcases eq_or_lt_of_le (j2.trans j1) with he | he
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [show J = 0 by linarith]; ring⟩
      · exact ⟨J / (binC (ν - 1 / 2) ℓ * M), ⟨div_nonneg_of_nonpos j1 he.le, (div_le_one_of_neg he).2 j2⟩, by
          change c * J = J / (binC (ν - 1 / 2) ℓ * M) * (c * (binC (ν - 1 / 2) ℓ * M))
          linear_combination (-c) * div_mul_cancel₀ J he.ne⟩
  obtain ⟨θ, hθ, h⟩ := hfin
  exact ⟨θ, hθ, by rw [hK, ← h, ← hsplit]⟩

/-- **DLMF §10.40(ii)**: for `z = x > 0` and `ν` real, the remainder of 10.40.2 truncated at `k = ℓ − 1`, `ℓ ≥ |ν| − ½`, is
`θa_ℓ(ν)x^{−ℓ}` with `0 ≤ θ ≤ 1`: it "does not exceed the first neglected term in absolute value and has the same sign". -/
theorem dlmf_10_40_ii (ν : ℝ) {x : ℝ} (hx : 0 < x) {ℓ : ℕ} (hℓ : |ν| - 1 / 2 ≤ ℓ) :
    ∃ θ ∈ Icc (0 : ℝ) 1, besselKr ν x = √(π / (2 * x)) * Real.exp (-x) *
      (∑ k ∈ Finset.range ℓ, hankelAr ν k / x ^ k + θ * (hankelAr ν ℓ / x ^ ℓ)) := by
  have e : besselKr |ν| x = besselKr ν x := by
    rcases abs_choice ν with h | h <;> rw [h]
    rw [besselKr, besselKr, ofReal_neg, dlmf_10_27_3 _ (ofReal_ne_zero.2 hx.ne')]
  have h := dlmf_10_40_ii_aux (ν := |ν|) (by linarith [abs_nonneg ν]) hx hℓ
  simpa only [e, hankelAr_abs] using h

end Azurite.DLMF
