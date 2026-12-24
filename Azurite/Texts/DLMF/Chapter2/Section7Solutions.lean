/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter2.Section7RankOne
public import Azurite.Texts.DLMF.Chapter1.Section13
public import Azurite.Texts.DLMF.Chapter8.Section12W

@[expose] public section

/-!
# DLMF §2.7(ii): the solutions of Olver's Theorem 2.1 in the logarithmic variable

With `u = e^{iθ₀} z`, where `e^{iθ₀} = (λ₂ − λ₁)/|λ₂ − λ₁|` (so `u` is `(λ₂ − λ₁)z` up to a positive
factor), the regions `ℜu > b`, `{ℑu > 0, |u| > b}`, `{ℑu < 0, |u| > b}` (`uRegion`, `rotRegion`)
are ray regions for the directions `u ↦ u + τ`, `u + iτ`, `u − iτ`, and they cover the slit plane
outside `|u| ≤ b`. On each of them `exists_ray_solution` gives a solution of the normalized
equation; any two such solutions coincide where both are defined (`RankOneData.eqOn_of_bounds`,
via `eqOn_of_ray` along the rays `u + s`, on which `e^{(λ₂−λ₁)z}` grows), which also shows that
they do not depend on the truncation order `N` (Olver 1997b, Ch. 7, end of §2.3).

In the logarithmic variable `z = e^ζ` (`logF`, `logG`; `rkW = e^{λz}(cz)^μ u`) the glued solution
extends to `ℜζ > ln a` (`logHalf`) by §1.13, with its expansion uniform in
`|ph((λ₂ − λ₁)z)| < π` (`RankOneData.exists_log_solution_open`) and, by continuity, in the closed
sector `|ph| ≤ π` (`RankOneData.exists_log_solution`).
-/

open Complex Filter Topology Set Metric Finset
open scoped Real

namespace Azurite.DLMF

/-! ### Rotated ray regions -/

/-- A ray region in the `u = zw` plane gives one in the `z` plane. -/
theorem RayRegion.rot {R' : Set ℂ} {d w : ℂ} (h : RayRegion R' d) (hw : ‖w‖ = 1) :
    RayRegion {z | z * w ∈ R'} (d * (starRingEnd ℂ) w) := by
  have hww : (starRingEnd ℂ) w * w = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; simp
  refine ⟨h.isOpen.preimage (continuous_id.mul continuous_const), fun z hz τ hτ => ?_,
    fun z hz => ?_, fun z hz h0 => h.ne_zero _ hz (by rw [h0, zero_mul])⟩
  · show (z + τ * (d * (starRingEnd ℂ) w)) * w ∈ R'
    have : (z + τ * (d * (starRingEnd ℂ) w)) * w = z * w + τ * d := by
      linear_combination (τ * d) * hww
    rw [this]
    exact h.add_mem _ hz τ hτ
  · have := h.recede _ hz
    have e : (starRingEnd ℂ) z * (d * (starRingEnd ℂ) w) = (starRingEnd ℂ) (z * w) * d := by
      rw [map_mul]; ring
    rwa [e]

theorem rayRegion_re {b : ℝ} (hb : 0 < b) : RayRegion {u : ℂ | b < u.re} 1 :=
  ⟨isOpen_lt continuous_const continuous_re, fun u hu τ hτ => by
    simp only [mem_ofPred_eq, add_re, mul_one, ofReal_re] at hu ⊢; linarith,
    fun u hu => by simp only [mem_ofPred_eq] at hu; simp; linarith,
    fun u hu h0 => by rw [h0] at hu; simp at hu; linarith⟩

theorem rayRegion_upper {b : ℝ} (hb : 0 < b) :
    RayRegion {u : ℂ | 0 < u.im ∧ b < ‖u‖} I where
  isOpen := (isOpen_lt continuous_const continuous_im).inter
    (isOpen_lt continuous_const continuous_norm)
  add_mem u hu τ hτ := by
    obtain ⟨h1, h2⟩ := hu
    have hsq := norm_add_ofReal_mul_sq u I τ (by simp)
    have hre : ((starRingEnd ℂ) u * I).re = u.im := by simp
    rw [hre] at hsq
    refine ⟨by simp; linarith, ?_⟩
    have : ‖u‖ ^ 2 ≤ ‖u + τ * I‖ ^ 2 := by nlinarith
    nlinarith [norm_nonneg (u + τ * I), norm_nonneg u]
  recede u hu := by simp; linarith [hu.1]
  ne_zero u hu h0 := by rw [h0] at hu; simp at hu

theorem rayRegion_lower {b : ℝ} (hb : 0 < b) :
    RayRegion {u : ℂ | u.im < 0 ∧ b < ‖u‖} (-I) where
  isOpen := (isOpen_lt continuous_im continuous_const).inter
    (isOpen_lt continuous_const continuous_norm)
  add_mem u hu τ hτ := by
    obtain ⟨h1, h2⟩ := hu
    have hsq := norm_add_ofReal_mul_sq u (-I) τ (by simp)
    have hre : ((starRingEnd ℂ) u * -I).re = -u.im := by simp
    rw [hre] at hsq
    refine ⟨by simp; linarith, ?_⟩
    have : ‖u‖ ^ 2 ≤ ‖u + τ * -I‖ ^ 2 := by nlinarith
    nlinarith [norm_nonneg (u + τ * -I), norm_nonneg u]
  recede u hu := by simp; linarith [hu.1]
  ne_zero u hu h0 := by rw [h0] at hu; simp at hu

/-- The `u`-plane regions: `ℜu > b`, `{ℑu > 0, |u| > b}`, `{ℑu < 0, |u| > b}`. -/
def uRegion (b : ℝ) : Fin 3 → Set ℂ
  | 0 => {u | b < u.re}
  | 1 => {u | 0 < u.im ∧ b < ‖u‖}
  | 2 => {u | u.im < 0 ∧ b < ‖u‖}

/-- The ray directions `1`, `i`, `−i` of the `u`-plane regions. -/
def uDir : Fin 3 → ℂ
  | 0 => 1
  | 1 => I
  | 2 => -I

theorem rayRegion_uRegion {b : ℝ} (hb : 0 < b) (k : Fin 3) : RayRegion (uRegion b k) (uDir k) := by
  fin_cases k
  · exact rayRegion_re hb
  · exact rayRegion_upper hb
  · exact rayRegion_lower hb

/-- The regions in the `z` plane (`u = zw`). -/
def rotRegion (w : ℂ) (b : ℝ) (k : Fin 3) : Set ℂ := {z | z * w ∈ uRegion b k}

/-- The ray direction of `rotRegion w b k` in the `z` plane. -/
def rotDir (w : ℂ) (k : Fin 3) : ℂ := uDir k * (starRingEnd ℂ) w

theorem mem_rotRegion_iff {w : ℂ} {b : ℝ} {k : Fin 3} {z : ℂ} :
    z ∈ rotRegion w b k ↔ z * w ∈ uRegion b k := Iff.rfl

theorem rayRegion_rotRegion {w : ℂ} (hw : ‖w‖ = 1) {b : ℝ} (hb : 0 < b) (k : Fin 3) :
    RayRegion (rotRegion w b k) (rotDir w k) :=
  (rayRegion_uRegion hb k).rot hw

theorem norm_rotDir {w : ℂ} (hw : ‖w‖ = 1) (k : Fin 3) : ‖rotDir w k‖ = 1 := by
  fin_cases k <;> simp [rotDir, uDir, hw]

theorem le_norm_of_mem_uRegion {b : ℝ} {k : Fin 3} {u : ℂ} (hu : u ∈ uRegion b k) : b ≤ ‖u‖ := by
  fin_cases k
  · exact le_trans (le_of_lt (show b < u.re from hu)) (re_le_norm _)
  · exact (show 0 < u.im ∧ b < ‖u‖ from hu).2.le
  · exact (show u.im < 0 ∧ b < ‖u‖ from hu).2.le

theorem le_norm_of_mem_rotRegion {w : ℂ} (hw : ‖w‖ = 1) {b : ℝ} {k : Fin 3} {z : ℂ}
    (hz : z ∈ rotRegion w b k) : b ≤ ‖z‖ := by
  have hn : ‖z‖ = ‖z * w‖ := by rw [norm_mul, hw, mul_one]
  rw [hn]
  exact le_norm_of_mem_uRegion hz

theorem isOpen_uRegion (b : ℝ) (k : Fin 3) : IsOpen (uRegion b k) := by
  fin_cases k
  · exact isOpen_lt continuous_const continuous_re
  · exact (isOpen_lt continuous_const continuous_im).inter
      (isOpen_lt continuous_const continuous_norm)
  · exact (isOpen_lt continuous_im continuous_const).inter
      (isOpen_lt continuous_const continuous_norm)

theorem isOpen_rotRegion (w : ℂ) (b : ℝ) (k : Fin 3) : IsOpen (rotRegion w b k) :=
  (isOpen_uRegion b k).preimage (continuous_id.mul continuous_const)

theorem uRegion_subset_slitPlane {b : ℝ} (hb : 0 < b) (k : Fin 3) : uRegion b k ⊆ slitPlane := by
  intro u hu
  rw [mem_slitPlane_iff]
  fin_cases k
  · left; have hu' : b < u.re := hu; exact lt_trans hb hu'
  · right; have hu' : 0 < u.im ∧ b < ‖u‖ := hu; exact ne_of_gt hu'.1
  · right; have hu' : u.im < 0 ∧ b < ‖u‖ := hu; exact ne_of_lt hu'.1

/-- Every point of the slit plane with `|u| > b` lies in one of the three regions. -/
theorem exists_mem_uRegion {b : ℝ} {u : ℂ} (hu : u ∈ slitPlane) (hb : b < ‖u‖) :
    ∃ k, u ∈ uRegion b k := by
  rcases lt_trichotomy u.im 0 with h | h | h
  · exact ⟨2, show u.im < 0 ∧ b < ‖u‖ from ⟨h, hb⟩⟩
  · refine ⟨0, show b < u.re from ?_⟩
    have hre : 0 < u.re := by
      rcases mem_slitPlane_iff.mp hu with h' | h'
      · exact h'
      · exact absurd h h'
    have : ‖u‖ = u.re := by
      rw [← Complex.re_add_im u, h]; simp [abs_of_pos hre]
    linarith
  · exact ⟨1, show 0 < u.im ∧ b < ‖u‖ from ⟨h, hb⟩⟩

/-- `{ℑu > 0, |u| > b}` is the image of a convex strip under `exp`. -/
theorem uRegion_eq_image {b : ℝ} (hb : 0 < b) (k : Fin 3) (hk : k ≠ 0) :
    uRegion b k = cexp '' {ξ : ℂ | Real.log b < ξ.re ∧
      (if k = 1 then 0 < ξ.im ∧ ξ.im < π else -π < ξ.im ∧ ξ.im < 0)} := by
  ext u
  constructor
  · intro hu
    have hu0 : u ≠ 0 := slitPlane_ne_zero (uRegion_subset_slitPlane hb k hu)
    refine ⟨Complex.log u, ⟨?_, ?_⟩, Complex.exp_log hu0⟩
    · rw [Complex.log_re]
      refine Real.log_lt_log hb ?_
      fin_cases k
      · exact absurd rfl hk
      · exact (show 0 < u.im ∧ b < ‖u‖ from hu).2
      · exact (show u.im < 0 ∧ b < ‖u‖ from hu).2
    · rw [Complex.log_im]
      fin_cases k
      · exact absurd rfl hk
      · have hu' : 0 < u.im ∧ b < ‖u‖ := hu
        refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hu'.1.le) fun h => ?_,
          lt_of_le_of_ne (Complex.arg_le_pi u) fun h => ?_⟩
        · have := Complex.norm_mul_sin_arg u
          rw [← h, Real.sin_zero, mul_zero] at this; linarith [hu'.1]
        · rw [Complex.arg_eq_pi_iff] at h; linarith [h.2, hu'.1]
      · have hu' : u.im < 0 ∧ b < ‖u‖ := hu
        exact ⟨Complex.neg_pi_lt_arg u, Complex.arg_neg_iff.mpr hu'.1⟩
  · rintro ⟨ξ, ⟨h1, h2⟩, rfl⟩
    have hn : b < ‖cexp ξ‖ := by
      rw [Complex.norm_exp]; exact (Real.log_lt_iff_lt_exp hb).mp h1
    have him : (cexp ξ).im = Real.exp ξ.re * Real.sin ξ.im := Complex.exp_im ξ
    fin_cases k
    · exact absurd rfl hk
    · exact show 0 < (cexp ξ).im ∧ b < ‖cexp ξ‖ from ⟨by
        rw [him]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h2.1 h2.2), hn⟩
    · exact show (cexp ξ).im < 0 ∧ b < ‖cexp ξ‖ from ⟨by
        rw [him]; exact mul_neg_of_pos_of_neg (Real.exp_pos _)
          (Real.sin_neg_of_neg_of_neg_pi_lt h2.2 h2.1), hn⟩

theorem isPreconnected_uRegion {b : ℝ} (hb : 0 < b) (k : Fin 3) :
    IsPreconnected (uRegion b k) := by
  by_cases hk : k = 0
  · subst hk; exact (convex_halfSpace_re_gt b).isPreconnected
  · rw [uRegion_eq_image hb k hk]
    refine IsPreconnected.image (Convex.isPreconnected ?_) _ continuous_exp.continuousOn
    split_ifs
    · convert ((convex_halfSpace_re_gt (Real.log b)).inter (convex_halfSpace_im_gt 0)).inter
        (convex_halfSpace_im_lt π) using 1
      ext; simp [and_assoc]
    · convert ((convex_halfSpace_re_gt (Real.log b)).inter (convex_halfSpace_im_gt (-π))).inter
        (convex_halfSpace_im_lt 0) using 1
      ext; simp [and_assoc]

/-- `uRegion b 0 ∩ uRegion b k` is convex. -/
theorem convex_uRegion_inter {b : ℝ} (_hb : 0 < b) (k : Fin 3) :
    Convex ℝ (uRegion b 0 ∩ uRegion b k) := by
  have hre : ∀ u : ℂ, b < u.re → b < ‖u‖ := fun u h => lt_of_lt_of_le h (re_le_norm u)
  fin_cases k
  · exact (convex_halfSpace_re_gt b).inter (convex_halfSpace_re_gt b)
  · convert (convex_halfSpace_re_gt b).inter (convex_halfSpace_im_gt (0 : ℝ)) using 1
    ext u
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hre u h.1⟩⟩
  · convert (convex_halfSpace_re_gt b).inter (convex_halfSpace_im_lt (0 : ℝ)) using 1
    ext u
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hre u h.1⟩⟩

/-- `uRegion b 0 ∩ uRegion b k` is closed under `u ↦ u + s`. -/
theorem add_mem_uRegion_inter {b : ℝ} {k : Fin 3} {u : ℂ} (hu : u ∈ uRegion b 0 ∩ uRegion b k)
    {s : ℝ} (hs : 0 ≤ s) : u + s ∈ uRegion b 0 ∩ uRegion b k := by
  obtain ⟨h0, hk⟩ := hu
  have h0' : b < u.re := h0
  have h1 : b < (u + s).re := by simp; linarith
  refine ⟨h1, ?_⟩
  have hn : b < ‖u + s‖ := lt_of_lt_of_le h1 (re_le_norm _)
  fin_cases k
  · exact h1
  · exact show 0 < (u + s).im ∧ b < ‖u + s‖ from ⟨by simpa using (show 0 < u.im ∧ _ from hk).1, hn⟩
  · exact show (u + s).im < 0 ∧ b < ‖u + s‖ from ⟨by simpa using (show u.im < 0 ∧ _ from hk).1, hn⟩

theorem rotRegion_eq_image {w : ℂ} (hw : ‖w‖ = 1) (X : Set ℂ) :
    {z | z * w ∈ X} = (fun u => u * (starRingEnd ℂ) w) '' X := by
  have hww : w * (starRingEnd ℂ) w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; simp
  ext z
  constructor
  · intro hz; exact ⟨z * w, hz, show z * w * (starRingEnd ℂ) w = z by rw [mul_assoc, hww, mul_one]⟩
  · rintro ⟨u, hu, rfl⟩
    show u * (starRingEnd ℂ) w * w ∈ X
    rwa [mul_assoc, mul_comm ((starRingEnd ℂ) w), hww, mul_one]

theorem isPreconnected_rot {w : ℂ} (hw : ‖w‖ = 1) {X : Set ℂ} (hX : IsPreconnected X) :
    IsPreconnected {z | z * w ∈ X} := by
  rw [rotRegion_eq_image hw]
  exact hX.image _ (continuous_id.mul continuous_const).continuousOn

/-- The rays `u ↦ u + s` in the `z` plane. -/
theorem add_mem_rot {w : ℂ} (hw : ‖w‖ = 1) {X : Set ℂ} (hX : ∀ u ∈ X, ∀ s : ℝ, 0 ≤ s → u + s ∈ X)
    {z : ℂ} (hz : z * w ∈ X) {s : ℝ} (hs : 0 ≤ s) :
    (z + s * (starRingEnd ℂ) w) * w ∈ X := by
  have hww : (starRingEnd ℂ) w * w = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; simp
  have e : (z + s * (starRingEnd ℂ) w) * w = z * w + s := by linear_combination s * hww
  rw [e]; exact hX _ hz s hs

/-! ### Uniqueness -/

section Unique

variable {f g : ℂ → ℂ} {a : ℝ} {fc gc : ℕ → ℂ} (D : RankOneData f g a fc gc) (lam : ℂ)
include D

/-- `u` solves the normalized equation `u″ + (κ + P) u′ + Q u = 0` on `Ω`, with `u′ = du`. -/
def IsRkSolution (fc gc : ℕ → ℂ) (f g : ℂ → ℂ) (lam : ℂ) (Ω : Set ℂ) (u du : ℂ → ℂ) : Prop :=
  ∀ z ∈ Ω, HasDerivAt u (du z) z ∧
    HasDerivAt du (-((fc 0 + 2 * lam + rkP fc f (rankOneMu fc gc lam) z) * du z) -
      rkQ f g lam (rankOneMu fc gc lam) z * u z) z

/-- `|u − v_N|, |u′ − v_N′| ≤ C |z|^{−N−1}` on `Ω`. -/
def IsRkClose (fc gc : ℕ → ℂ) (lam : ℂ) (N : ℕ) (C : ℝ) (Ω : Set ℂ) (u du : ℂ → ℂ) : Prop :=
  ∀ z ∈ Ω, ‖u z - rkV fc gc lam N z‖ ≤ C * ‖z‖ ^ (-((N + 1 : ℕ) : ℝ)) ∧
    ‖du z - rkV1 fc gc lam N z‖ ≤ C * ‖z‖ ^ (-((N + 1 : ℕ) : ℝ))

omit D in
theorem rpow_neg_succ_le_inv {x : ℝ} (hx : 1 ≤ x) (N : ℕ) :
    x ^ (-((N + 1 : ℕ) : ℝ)) ≤ x⁻¹ := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith [(N.cast_nonneg : (0:ℝ) ≤ N)])

omit D in
theorem rpow_neg_le_one {x : ℝ} (hx : 1 ≤ x) {p : ℝ} (hp : 0 ≤ p) : x ^ (-p) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)

/-- Bounds `|u − 1| ≤ K/|z|`, `|u′| ≤ K` for a solution close to `v_N`. -/
theorem RankOneData.exists_close_bounds (N : ℕ) (C : ℝ) :
    ∃ K B : ℝ, 0 ≤ K ∧ 1 ≤ B ∧ a < B ∧ ∀ (Ω : Set ℂ) (u du : ℂ → ℂ),
      IsRkClose fc gc lam N C Ω u du → ∀ z ∈ Ω, B ≤ ‖z‖ →
        ‖u z - 1‖ ≤ K * ‖z‖⁻¹ ∧ ‖du z‖ ≤ K := by
  obtain ⟨M₁, R₁, hM₁, hR₁, h₁⟩ := exists_rkV_sub_bound fc gc lam N 1 (by omega)
  obtain ⟨M₂, R₂, hM₂, hR₂, h₂⟩ := D.exists_rkV1_bound lam N
  refine ⟨max C 0 + M₁ + M₂, max (max R₁ R₂) (max 1 (a + 1)), by positivity,
    le_trans (le_max_left _ _) (le_max_right _ _),
    by have := le_trans (le_max_right 1 (a + 1)) (le_max_right (max R₁ R₂) _); linarith,
    fun Ω u du hc z hz hB => ?_⟩
  have hz1 : 1 ≤ ‖z‖ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB
  have hz0 : 0 < ‖z‖ := by linarith
  obtain ⟨c1, c2⟩ := hc z hz
  have v1 := h₁ z (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hB)
  have v2 := h₂ z (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hB)
  simp only [Finset.range_one, Finset.sum_singleton, rankOneCoeff_zero, pow_zero, mul_one,
    Nat.cast_one, Real.rpow_neg_one] at v1
  have hpow := rpow_neg_succ_le_inv hz1 N
  have hC : C * ‖z‖ ^ (-((N + 1 : ℕ) : ℝ)) ≤ max C 0 * ‖z‖⁻¹ :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (mul_le_mul_of_nonneg_left hpow (le_max_right _ _))
  have hinv1 : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz1
  have h2 : ‖z‖ ^ (-(2 : ℝ)) ≤ 1 := rpow_neg_le_one hz1 (by norm_num)
  constructor
  · calc ‖u z - 1‖ ≤ ‖u z - rkV fc gc lam N z‖ + ‖rkV fc gc lam N z - 1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ max C 0 * ‖z‖⁻¹ + M₁ * ‖z‖⁻¹ := add_le_add (c1.trans hC) v1
      _ ≤ (max C 0 + M₁ + M₂) * ‖z‖⁻¹ := by nlinarith [inv_nonneg.mpr hz0.le]
  · calc ‖du z‖ ≤ ‖du z - rkV1 fc gc lam N z‖ + ‖rkV1 fc gc lam N z‖ := norm_le_norm_sub_add _ _
      _ ≤ max C 0 * ‖z‖⁻¹ + M₂ * ‖z‖ ^ (-(2 : ℝ)) := add_le_add (c2.trans hC) v2
      _ ≤ max C 0 * 1 + M₂ * 1 := by gcongr
      _ ≤ max C 0 + M₁ + M₂ := by linarith

/-- **Uniqueness** (Olver 1997b, Ch. 7, end of §2.3): two solutions of the normalized
equation that are close to `v_{N₁}`, `v_{N₂}` coincide on any preconnected open `Ω` far enough
out that contains, from some open `U`, the rays `u + s` (`u = zw`, `w|κ| = −κ`). -/
theorem RankOneData.eqOn_of_bounds (hne : fc 0 + 2 * lam ≠ 0) {w : ℂ} (hw : ‖w‖ = 1)
    (hwκ : w * ‖fc 0 + 2 * lam‖ = -(fc 0 + 2 * lam)) (N₁ N₂ : ℕ) (C₁ C₂ : ℝ) :
    ∃ B : ℝ, a < B ∧ ∀ (Ω U : Set ℂ) (u₁ du₁ u₂ du₂ : ℂ → ℂ), IsOpen Ω → IsPreconnected Ω →
      IsOpen U → U.Nonempty → U ⊆ Ω → (∀ z ∈ U, ∀ s : ℝ, 0 ≤ s → z + s * (starRingEnd ℂ) w ∈ Ω) →
      (∀ z ∈ Ω, B ≤ ‖z‖) → IsRkSolution fc gc f g lam Ω u₁ du₁ →
      IsRkSolution fc gc f g lam Ω u₂ du₂ → IsRkClose fc gc lam N₁ C₁ Ω u₁ du₁ →
      IsRkClose fc gc lam N₂ C₂ Ω u₂ du₂ → ∀ z ∈ Ω, u₂ z = u₁ z := by
  set κ := fc 0 + 2 * lam with hκ
  have hκ0 : 0 < ‖κ‖ := norm_pos_iff.mpr hne
  obtain ⟨K₁, B₁, hK₁, hB₁, hB₁a, hb₁⟩ := D.exists_close_bounds lam N₁ C₁
  obtain ⟨K₂, B₂, hK₂, hB₂, hB₂a, hb₂⟩ := D.exists_close_bounds lam N₂ C₂
  obtain ⟨βP, RP, hβP, hRP, hP⟩ := D.exists_rkP_bound (rankOneMu fc gc lam)
  set B := max (max B₁ B₂) (max RP (max (2 * K₁ + 1) (4 * βP / ‖κ‖ + 1))) with hB
  have hBB₁ : B₁ ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
  have hBB₂ : B₂ ≤ B := le_trans (le_max_right _ _) (le_max_left _ _)
  have hBP : RP ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hBK : 2 * K₁ + 1 ≤ B :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hBβ : 4 * βP / ‖κ‖ + 1 ≤ B :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  refine ⟨B, by linarith, fun Ω U u₁ du₁ u₂ du₂ hΩ hΩc hU hUn hUΩ hray hΩB h₁ h₂ c₁ c₂ => ?_⟩
  have hκe : (κ * (starRingEnd ℂ) w).re = -‖κ‖ := by
    have hww : w * (starRingEnd ℂ) w = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; simp
    have : κ * (starRingEnd ℂ) w = -‖κ‖ := by
      linear_combination (starRingEnd ℂ w) * hwκ - (‖κ‖ : ℂ) * hww
    rw [this]; simp
  have hsub : Ω ⊆ {z : ℂ | a < ‖z‖} := fun z hz => by
    have := hΩB z hz; simp only [mem_ofPred_eq]; linarith
  have hb1 := fun z hz => hb₁ Ω u₁ du₁ c₁ z hz (le_trans hBB₁ (hΩB z hz))
  have hb2 := fun z hz => hb₂ Ω u₂ du₂ c₂ z hz (le_trans hBB₂ (hΩB z hz))
  refine eqOn_of_ray hΩ hΩc hU hUn hUΩ (κ := κ) (ê := (starRingEnd ℂ) w)
    (by rw [Complex.norm_conj, hw]) ((D.differentiableOn_rkP _).mono hsub).continuousOn
    h₁ h₂ (η := ‖κ‖ / 4) (by rw [hκe]; linarith) (fun z hz s hs => ⟨hray z hz s hs, ?_⟩)
    (fun z hz => ⟨(1 + K₁) * K₂ + K₁ * (1 + K₂), fun s hs => ?_⟩) (fun z hz => ?_)
    (fun z hz => ?_)
  · have ht := hray z hz s hs
    have htB := hΩB _ ht
    have ht0 : 0 < ‖z + s * (starRingEnd ℂ) w‖ := by linarith
    refine (hP _ (le_trans hBP htB)).trans ?_
    rw [div_le_iff₀ ht0]
    have : 4 * βP / ‖κ‖ ≤ ‖z + s * (starRingEnd ℂ) w‖ := by linarith
    rw [div_le_iff₀ hκ0] at this
    nlinarith
  · have ht := hray z hz s hs
    obtain ⟨a1, a2⟩ := hb1 _ ht
    obtain ⟨b1, b2⟩ := hb2 _ ht
    set t := z + s * (starRingEnd ℂ) w
    have htB := hΩB _ ht
    have hinv : ‖t‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hu1 : ‖u₁ t‖ ≤ 1 + K₁ := by
      have := norm_le_norm_sub_add (u₁ t) 1
      rw [norm_one] at this; nlinarith
    have hu2 : ‖u₂ t‖ ≤ 1 + K₂ := by
      have := norm_le_norm_sub_add (u₂ t) 1
      rw [norm_one] at this; nlinarith
    calc ‖u₁ t * du₂ t - du₁ t * u₂ t‖ ≤ ‖u₁ t‖ * ‖du₂ t‖ + ‖du₁ t‖ * ‖u₂ t‖ := by
          refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ (1 + K₁) * K₂ + K₁ * (1 + K₂) := by gcongr
  · obtain ⟨a1, -⟩ := hb1 z hz
    have hzB := hΩB z hz
    have hz0 : 0 < ‖z‖ := by linarith
    calc ‖u₁ z - 1‖ ≤ K₁ * ‖z‖⁻¹ := a1
      _ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hz0]; linarith
  · -- `u₂ − u₁ → 0` along the ray
    have hnorm : Tendsto (fun s : ℝ => ‖z + s * (starRingEnd ℂ) w‖) atTop atTop := by
      refine tendsto_atTop_mono (fun s => ?_) (tendsto_atTop_add_const_right _ (-‖z‖) tendsto_id)
      have := norm_sub_norm_le (s * (starRingEnd ℂ) w : ℂ) (-z)
      simp only [norm_mul, norm_real, Complex.norm_conj, hw, mul_one, norm_neg, sub_neg_eq_add]
        at this
      rw [add_comm] at this
      have hs := le_abs_self s
      rw [Real.norm_eq_abs] at this
      simp only [id]; linarith
    have hlim : Tendsto (fun s : ℝ => (K₁ + K₂) * ‖z + s * (starRingEnd ℂ) w‖⁻¹) atTop (𝓝 0) := by
      simpa using (hnorm.inv_tendsto_atTop).const_mul (K₁ + K₂)
    refine squeeze_zero_norm' (eventually_atTop.mpr ⟨0, fun s hs => ?_⟩) hlim
    have ht := hray z (hz) s hs
    obtain ⟨a1, -⟩ := hb1 _ ht
    obtain ⟨b1, -⟩ := hb2 _ ht
    calc ‖u₂ (z + s * (starRingEnd ℂ) w) - u₁ (z + s * (starRingEnd ℂ) w)‖
        ≤ ‖u₂ (z + s * (starRingEnd ℂ) w) - 1‖ + ‖u₁ (z + s * (starRingEnd ℂ) w) - 1‖ := by
          have := norm_sub_le (u₂ (z + s * (starRingEnd ℂ) w) - 1)
            (u₁ (z + s * (starRingEnd ℂ) w) - 1)
          rwa [sub_sub_sub_cancel_right] at this
      _ ≤ K₂ * ‖z + s * (starRingEnd ℂ) w‖⁻¹ + K₁ * ‖z + s * (starRingEnd ℂ) w‖⁻¹ :=
          add_le_add b1 a1
      _ = (K₁ + K₂) * ‖z + s * (starRingEnd ℂ) w‖⁻¹ := by ring

end Unique


/-! ### The equation in the logarithmic variable -/

/-- With `z = e^ζ`, 2.7.1 becomes `W″ + (e^ζ f(e^ζ) − 1) W′ + e^{2ζ} g(e^ζ) W = 0` for
`W(ζ) = w(e^ζ)`; this is how solutions on the Riemann surface of `ln z` (sectors wider than
`2π`, as in 2.7.15–2.7.16) are expressed. -/
noncomputable def logF (f : ℂ → ℂ) (ζ : ℂ) : ℂ := cexp ζ * f (cexp ζ) - 1

/-- See `logF`. -/
noncomputable def logG (g : ℂ → ℂ) (ζ : ℂ) : ℂ := cexp ζ ^ 2 * g (cexp ζ)

/-- `e^{λz} (cz)^μ` on the logarithmic surface: `exp(λe^ζ + μ(c + ζ))`. -/
noncomputable def rkE (lam mu c ζ : ℂ) : ℂ := cexp (lam * cexp ζ + mu * (c + ζ))

/-- `W(ζ) = e^{λz} (cz)^μ u(z)`, `z = e^ζ`. -/
noncomputable def rkW (lam mu c : ℂ) (u : ℂ → ℂ) (ζ : ℂ) : ℂ := rkE lam mu c ζ * u (cexp ζ)

/-- `W′(ζ)`. -/
noncomputable def rkWd (lam mu c : ℂ) (u du : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  rkE lam mu c ζ * ((lam * cexp ζ + mu) * u (cexp ζ) + cexp ζ * du (cexp ζ))

theorem hasDerivAt_rkE (lam mu c ζ : ℂ) :
    HasDerivAt (rkE lam mu c) (rkE lam mu c ζ * (lam * cexp ζ + mu)) ζ := by
  have h1 : HasDerivAt (fun ζ => lam * cexp ζ + mu * (c + ζ)) (lam * cexp ζ + mu) ζ := by
    have := ((Complex.hasDerivAt_exp ζ).const_mul lam).fun_add
      (((hasDerivAt_id ζ).const_add c).const_mul mu)
    simpa using this
  exact h1.cexp

/-- **The substitution `w = e^{λz} (cz)^μ u`** in the logarithmic variable: a solution of the
normalized equation gives a solution of the `ζ`-form of 2.7.1. -/
theorem IsRkSolution.log {fc gc : ℕ → ℂ} {f g : ℂ → ℂ} {lam : ℂ} {X : Set ℂ} {u du : ℂ → ℂ}
    (hu : IsRkSolution fc gc f g lam X u du) (c : ℂ) {ζ : ℂ} (hζ : cexp ζ ∈ X) :
    HasDerivAt (rkW lam (rankOneMu fc gc lam) c u) (rkWd lam (rankOneMu fc gc lam) c u du ζ) ζ ∧
    HasDerivAt (rkWd lam (rankOneMu fc gc lam) c u du)
      (-(logF f ζ * rkWd lam (rankOneMu fc gc lam) c u du ζ +
        logG g ζ * rkW lam (rankOneMu fc gc lam) c u ζ)) ζ := by
  set mu := rankOneMu fc gc lam
  obtain ⟨h0, h1⟩ := hu _ hζ
  have hz := Complex.hasDerivAt_exp ζ
  have hE := hasDerivAt_rkE lam mu c ζ
  have hU : HasDerivAt (fun ζ => u (cexp ζ)) (du (cexp ζ) * cexp ζ) ζ := h0.comp ζ hz
  have hdU : HasDerivAt (fun ζ => du (cexp ζ))
      ((-((fc 0 + 2 * lam + rkP fc f mu (cexp ζ)) * du (cexp ζ)) -
        rkQ f g lam mu (cexp ζ) * u (cexp ζ)) * cexp ζ) ζ := h1.comp ζ hz
  constructor
  · refine (hE.mul hU).congr_deriv ?_
    simp only [rkWd]; ring
  · have hY : HasDerivAt (fun ζ => (lam * cexp ζ + mu) * u (cexp ζ) + cexp ζ * du (cexp ζ))
        ((lam * cexp ζ) * u (cexp ζ) + (lam * cexp ζ + mu) * (du (cexp ζ) * cexp ζ) +
          (cexp ζ * du (cexp ζ) + cexp ζ * ((-((fc 0 + 2 * lam + rkP fc f mu (cexp ζ)) *
            du (cexp ζ)) - rkQ f g lam mu (cexp ζ) * u (cexp ζ)) * cexp ζ))) ζ := by
      have := (((hz.const_mul lam).add_const mu).fun_mul hU).fun_add (hz.fun_mul hdU)
      simpa using this
    refine (hE.mul hY).congr_deriv ?_
    have hz0 : cexp ζ ≠ 0 := Complex.exp_ne_zero ζ
    simp only [rkWd, rkW, logF, logG, rkP, rkQ]
    field_simp
    ring

theorem IsRkSolution.isODESolution_log {fc gc : ℕ → ℂ} {f g : ℂ → ℂ} {lam : ℂ} {X : Set ℂ}
    {u du : ℂ → ℂ} (hu : IsRkSolution fc gc f g lam X u du) (c : ℂ) {S : Set ℂ}
    (hS : IsOpen S) (hmap : ∀ ζ ∈ S, cexp ζ ∈ X) :
    IsODESolution S (logF f) (logG g) (rkW lam (rankOneMu fc gc lam) c u) :=
  isODESolution_of_hasDerivAt hS fun ζ hζ => hu.log c (hmap ζ hζ)


/-! ### Domains in the logarithmic variable -/

/-- `ℜζ > ln a`, i.e. `|e^ζ| > a`: the Riemann surface of `ln z` over the annulus `|z| > a`. -/
def logHalf (a : ℝ) : Set ℂ := {ζ : ℂ | Real.log a < ζ.re}

theorem isOpen_logHalf (a : ℝ) : IsOpen (logHalf a) := isOpen_lt continuous_const continuous_re

theorem isSCDomain_logHalf (a : ℝ) : IsSCDomain (logHalf a) := by
  have hconv : Convex ℝ (logHalf a) := convex_halfSpace_re_gt _
  have hne : (logHalf a).Nonempty := ⟨Real.log a + 1, by simp [logHalf]⟩
  refine ⟨isOpen_logHalf a, hconv.isConnected hne, isSimplyConnectedDLMF_of_rays
    (isOpen_logHalf a) fun p hp => ⟨p + 1, by simp, fun t ht hmem => hp ?_⟩⟩
  simp only [logHalf, mem_ofPred_eq, real_smul, add_re, mul_re, ofReal_re, ofReal_im, sub_re,
    one_re, sub_im, add_im, one_im, zero_mul, sub_zero] at hmem ⊢
  nlinarith

theorem cexp_mem_annulus {a : ℝ} (ha : 0 < a) {ζ : ℂ} (hζ : ζ ∈ logHalf a) : a < ‖cexp ζ‖ := by
  rw [Complex.norm_exp]
  exact (Real.log_lt_iff_lt_exp ha).mp hζ

/-- The part of the strip `|ℑζ + θ₀| < π` over a set `X` of the `u = e^{ζ + iθ₀}` plane is the
image of `X` under `u ↦ ln u − iθ₀`. -/
theorem logRegion_eq_image (X : Set ℂ) (hX : X ⊆ slitPlane) (θ₀ : ℝ) :
    {ζ : ℂ | |ζ.im + θ₀| < π ∧ cexp ζ * cexp (θ₀ * I) ∈ X} =
      (fun u => Complex.log u - θ₀ * I) '' X := by
  ext ζ
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨_, h2, ?_⟩
    show Complex.log (cexp ζ * cexp (θ₀ * I)) - θ₀ * I = ζ
    rw [← Complex.exp_add, Complex.log_exp]
    · ring
    · simp; linarith [(abs_lt.mp h1).1]
    · simp; linarith [(abs_lt.mp h1).2]
  · rintro ⟨u, hu, rfl⟩
    have hu0 : u ≠ 0 := slitPlane_ne_zero (hX hu)
    refine ⟨?_, ?_⟩
    · simp only [sub_im, log_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
        add_zero, sub_add_cancel]
      rw [abs_lt]
      exact ⟨Complex.neg_pi_lt_arg u, lt_of_le_of_ne (Complex.arg_le_pi u)
        (fun h => (Complex.mem_slitPlane_iff_arg.mp (hX hu)).1 h)⟩
    · rw [← Complex.exp_add, sub_add_cancel, Complex.exp_log hu0]
      exact hu

theorem isPreconnected_logRegion {X : Set ℂ} (hX : IsPreconnected X) (hXs : X ⊆ slitPlane)
    (θ₀ : ℝ) : IsPreconnected {ζ : ℂ | |ζ.im + θ₀| < π ∧ cexp ζ * cexp (θ₀ * I) ∈ X} := by
  rw [logRegion_eq_image X hXs θ₀]
  exact hX.image _ fun u hu => ((continuousAt_clog (hXs hu)).sub
    continuousAt_const).continuousWithinAt

theorem isOpen_logRegion {X : Set ℂ} (hX : IsOpen X) (θ₀ : ℝ) :
    IsOpen {ζ : ℂ | |ζ.im + θ₀| < π ∧ cexp ζ * cexp (θ₀ * I) ∈ X} :=
  (isOpen_lt (continuous_abs.comp (continuous_im.add continuous_const)) continuous_const).inter
    (hX.preimage (Complex.continuous_exp.mul continuous_const))

/-! ### Solutions of the logarithmic equation -/

theorem IsODESolution.mono' {D E : Set ℂ} {F G w : ℂ → ℂ} (hw : IsODESolution D F G w)
    (h : E ⊆ D) : IsODESolution E F G w :=
  ⟨hw.1.mono h, fun z hz => hw.2 z (h hz)⟩

/-- Two solutions on a preconnected open set that agree on a nonempty open subset agree. -/
theorem IsODESolution.eqOn_of_eqOn {S T : Set ℂ} {F G V₁ V₂ : ℂ → ℂ} (hS : IsOpen S)
    (hSc : IsPreconnected S) (h₁ : IsODESolution S F G V₁) (h₂ : IsODESolution S F G V₂)
    (hT : IsOpen T) (hTS : T ⊆ S) {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ T) (hTe : ∀ ζ ∈ T, V₁ ζ = V₂ ζ) :
    ∀ ζ ∈ S, V₁ ζ = V₂ ζ := by
  have ha : AnalyticOnNhd ℂ (fun ζ => V₁ ζ - V₂ ζ) S := (h₁.1.sub h₂.1).analyticOnNhd hS
  have := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hSc (hTS hζ₀)
    (by filter_upwards [hT.mem_nhds hζ₀] with ζ hζ using sub_eq_zero.mpr (hTe ζ hζ))
  exact fun ζ hζ => sub_eq_zero.mp (this hζ)

theorem RankOneData.differentiableOn_logF {f g : ℂ → ℂ} {a : ℝ} {fc gc : ℕ → ℂ}
    (D : RankOneData f g a fc gc) : DifferentiableOn ℂ (logF f) (logHalf a) := by
  intro ζ hζ
  have hz := cexp_mem_annulus D.a_pos hζ
  have hf := (D.differentiableOn_f.differentiableAt ((isOpen_normGt a).mem_nhds hz))
  exact (((differentiableAt_exp).mul (hf.comp ζ differentiableAt_exp)).sub_const 1)
    |>.differentiableWithinAt

theorem RankOneData.differentiableOn_logG {f g : ℂ → ℂ} {a : ℝ} {fc gc : ℕ → ℂ}
    (D : RankOneData f g a fc gc) : DifferentiableOn ℂ (logG g) (logHalf a) := by
  intro ζ hζ
  have hz := cexp_mem_annulus D.a_pos hζ
  have hg := (D.differentiableOn_g.differentiableAt ((isOpen_normGt a).mem_nhds hz))
  exact (((differentiableAt_exp).pow 2).mul (hg.comp ζ differentiableAt_exp))
    |>.differentiableWithinAt

/-- Two solutions with the same data at `ζ₀` agree near `ζ₀`. -/
theorem RankOneData.eventuallyEq_of_data {f g : ℂ → ℂ} {a : ℝ} {fc gc : ℕ → ℂ}
    (D : RankOneData f g a fc gc) {S : Set ℂ} (hS : IsOpen S) (hSH : S ⊆ logHalf a)
    {V₁ V₂ : ℂ → ℂ} (h₁ : IsODESolution S (logF f) (logG g) V₁)
    (h₂ : IsODESolution S (logF f) (logG g) V₂) {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ S)
    (e0 : V₁ ζ₀ = V₂ ζ₀) (e1 : deriv V₁ ζ₀ = deriv V₂ ζ₀) :
    ∃ r > 0, ball ζ₀ r ⊆ S ∧ ∀ ζ ∈ ball ζ₀ r, V₁ ζ = V₂ ζ := by
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.mp hS ζ₀ hζ₀
  refine ⟨r, hr, hrS, ?_⟩
  exact dlmf_1_13_i_unique (isSCDomain_ball ζ₀ hr)
    (D.differentiableOn_logF.mono (hrS.trans hSH)) (D.differentiableOn_logG.mono (hrS.trans hSH))
    (mem_ball_self hr) (h₁.mono' hrS) (h₂.mono' hrS) e0 e1

/-- The region `{|ℑζ + θ₀| < π, e^{ζ + iθ₀} ∈ X}` of the logarithmic variable. -/
def logRegion (θ₀ : ℝ) (X : Set ℂ) : Set ℂ := {ζ : ℂ | |ζ.im + θ₀| < π ∧ cexp ζ * cexp (θ₀ * I) ∈ X}

theorem arg_cexp_mul {ζ : ℂ} {θ₀ : ℝ} (h : |ζ.im + θ₀| < π) :
    (cexp ζ * cexp (θ₀ * I)).arg = ζ.im + θ₀ := by
  rw [← Complex.exp_add, ← Complex.log_im, Complex.log_exp]
  · simp
  · simp; linarith [(abs_lt.mp h).1]
  · simp; linarith [(abs_lt.mp h).2]

theorem norm_cexp_mul {ζ : ℂ} {θ₀ : ℝ} : ‖cexp ζ * cexp (θ₀ * I)‖ = ‖cexp ζ‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]


section LogSolution

variable {f g : ℂ → ℂ} {a : ℝ} {fc gc : ℕ → ℂ} (D : RankOneData f g a fc gc) (lam : ℂ)
include D

omit D in
theorem conj_mul_eq_one {w : ℂ} (hw : ‖w‖ = 1) : (starRingEnd ℂ) w * w = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; simp

/-- Gluing: two solutions (orders `N₁`, `N₂`) agree on any preconnected open `Ω` inside both
domains that contains the rays `u ↦ u + s` from a nonempty open part. -/
theorem RankOneData.glue (hne : fc 0 + 2 * lam ≠ 0) {w : ℂ} (hw : ‖w‖ = 1)
    (hwκ : w * ‖fc 0 + 2 * lam‖ = -(fc 0 + 2 * lam)) (N₁ N₂ : ℕ) (C₁ C₂ : ℝ) :
    ∃ B : ℝ, a < B ∧ ∀ (X₁ X₂ Ω U : Set ℂ) (u₁ du₁ u₂ du₂ : ℂ → ℂ), (∀ z ∈ X₁, B ≤ ‖z‖) →
      IsRkSolution fc gc f g lam X₁ u₁ du₁ → IsRkClose fc gc lam N₁ C₁ X₁ u₁ du₁ →
      IsRkSolution fc gc f g lam X₂ u₂ du₂ → IsRkClose fc gc lam N₂ C₂ X₂ u₂ du₂ →
      IsOpen Ω → IsPreconnected Ω → Ω ⊆ X₁ ∩ X₂ → IsOpen U → U.Nonempty → U ⊆ Ω →
      (∀ z ∈ U, ∀ s : ℝ, 0 ≤ s → z + s * (starRingEnd ℂ) w ∈ Ω) →
      ∀ z ∈ Ω, u₂ z = u₁ z := by
  obtain ⟨B, hBa, hB⟩ := D.eqOn_of_bounds lam hne hw hwκ N₁ N₂ C₁ C₂
  refine ⟨B, hBa, fun X₁ X₂ Ω U u₁ du₁ u₂ du₂ hX₁ s₁ c₁ s₂ c₂ hΩo hΩc hΩ hU hUn hUΩ hray => ?_⟩
  exact hB Ω U u₁ du₁ u₂ du₂ hΩo hΩc hU hUn hUΩ hray (fun z hz => hX₁ z (hΩ hz).1)
    (fun z hz => s₁ z (hΩ hz).1) (fun z hz => s₂ z (hΩ hz).2) (fun z hz => c₁ z (hΩ hz).1)
    (fun z hz => c₂ z (hΩ hz).2)

theorem logRegion_subset_logHalf {θ₀ b : ℝ} (hab : a < b) (k : Fin 3) :
    logRegion θ₀ (uRegion b k) ⊆ logHalf a := by
  intro ζ hζ
  have hz : cexp ζ ∈ rotRegion (cexp (θ₀ * I)) b k := mem_rotRegion_iff.mpr hζ.2
  have := le_norm_of_mem_rotRegion (Complex.norm_exp_ofReal_mul_I θ₀) hz
  rw [Complex.norm_exp] at this
  exact (Real.log_lt_iff_lt_exp D.a_pos).mpr (lt_of_lt_of_le hab this)


omit D in
/-- The ray directions of the three regions satisfy `ℜ(κe) ≤ 0`. -/
theorem re_mul_rotDir_nonpos {κ w : ℂ} (hw : ‖w‖ = 1) (hwκ : w * ‖κ‖ = -κ) (k : Fin 3) :
    (κ * rotDir w k).re ≤ 0 := by
  have hc : κ * (starRingEnd ℂ) w = -‖κ‖ := by
    linear_combination (starRingEnd ℂ w) * hwκ - (‖κ‖ : ℂ) * (conj_mul_eq_one hw)
  fin_cases k
  · show (κ * (1 * (starRingEnd ℂ) w)).re ≤ 0
    rw [one_mul, hc]; simp
  · show (κ * (I * (starRingEnd ℂ) w)).re ≤ 0
    rw [mul_left_comm, hc]; simp
  · show (κ * (-I * (starRingEnd ℂ) w)).re ≤ 0
    rw [mul_left_comm, hc]; simp

/-- **Existence with asymptotics in `|ph((λ₂ − λ₁)z)| ≤ π − δ`** (Olver 1997b, Ch. 7,
Theorem 2.1). Here `λ = λ₁`, `e^{iθ₀} = (λ₂ − λ₁)/|λ₂ − λ₁|` and `c = ln|λ₂ − λ₁| + iθ₀`, so
`rkE λ μ c ζ = e^{λz} ((λ₂ − λ₁)z)^μ` with `ph((λ₂ − λ₁)z) = ℑζ + θ₀`. The solution `W` of the
logarithmic form of 2.7.1 on all of `ℜζ > ln a` satisfies, for every `δ` and `K`,
`W = e^{λz}((λ₂ − λ₁)z)^μ (∑_{s<K} aₛ z^{−s} + O(z^{−K}))` and
`W′ = e^{λz}((λ₂ − λ₁)z)^μ (λz + O(1))` as `ℜζ → ∞` with `|ℑζ + θ₀| ≤ π − δ`. -/
theorem RankOneData.exists_log_solution_open (hchar : rankOneChar fc gc lam = 0)
    (hne : fc 0 + 2 * lam ≠ 0) {θ₀ : ℝ}
    (hθ : cexp (θ₀ * I) * ‖fc 0 + 2 * lam‖ = -(fc 0 + 2 * lam)) :
    ∃ W : ℂ → ℂ, IsODESolution (logHalf a) (logF f) (logG g) W ∧
      ∀ K : ℕ, ∃ C R₀ : ℝ, ∀ ζ : ℂ, |ζ.im + θ₀| < π → R₀ ≤ ζ.re →
        ‖W ζ - rkE lam (rankOneMu fc gc lam) (Real.log ‖fc 0 + 2 * lam‖ + θ₀ * I) ζ *
            ∑ s ∈ range K, rankOneCoeff fc gc lam (rankOneMu fc gc lam) s * (cexp ζ)⁻¹ ^ s‖ ≤
          C * ‖rkE lam (rankOneMu fc gc lam) (Real.log ‖fc 0 + 2 * lam‖ + θ₀ * I) ζ‖ *
            ‖cexp ζ‖ ^ (-(K : ℝ)) ∧
        ‖deriv W ζ - rkE lam (rankOneMu fc gc lam) (Real.log ‖fc 0 + 2 * lam‖ + θ₀ * I) ζ *
            (lam * cexp ζ)‖ ≤
          C * ‖rkE lam (rankOneMu fc gc lam) (Real.log ‖fc 0 + 2 * lam‖ + θ₀ * I) ζ‖ := by
  set κ := fc 0 + 2 * lam with hκ
  set mu := rankOneMu fc gc lam with hmu
  set c : ℂ := Real.log ‖κ‖ + θ₀ * I with hc
  set w := cexp (θ₀ * I) with hw_def
  have hw : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I θ₀
  have hwκ : w * ‖κ‖ = -κ := hθ
  have hκe := re_mul_rotDir_nonpos hw hwκ
  obtain ⟨N₀, hN₀⟩ := D.exists_ray_solution lam hchar hne
  choose! b₀ Cf hb₀a hb₀1 hC0 hsol using hN₀
  -- solutions on the three regions, for any order `N ≥ N₀` and `b ≥ b₀ N`
  have hreg : ∀ N, N₀ ≤ N → ∀ b, b₀ N ≤ b → ∀ k : Fin 3, ∃ u du : ℂ → ℂ,
      IsRkSolution fc gc f g lam (rotRegion w b k) u du ∧
        IsRkClose fc gc lam N (Cf N) (rotRegion w b k) u du := fun N hN b hb k => by
    have hb0 : 0 < b := by linarith [hb₀1 N hN]
    obtain ⟨u, du, h1, h2⟩ := hsol N hN (rotDir w k) (rotRegion w b k) (norm_rotDir hw k)
      (hκe k) (rayRegion_rotRegion hw hb0 k)
      (fun z hz => le_trans hb (le_norm_of_mem_rotRegion hw hz))
    exact ⟨u, du, h1, h2⟩
  -- order `N₀`
  obtain ⟨Bg, hBga, hBg⟩ := D.glue lam hne hw hwκ N₀ N₀ (Cf N₀) (Cf N₀)
  set b := max (b₀ N₀) Bg + 1 with hb
  have hbb₀ : b₀ N₀ ≤ b := by have := le_max_left (b₀ N₀) Bg; linarith
  have hbBg : Bg ≤ b := by have := le_max_right (b₀ N₀) Bg; linarith
  have hb0 : 0 < b := by linarith [hb₀1 N₀ le_rfl]
  have hab : a < b := by linarith [hb₀a N₀ le_rfl]
  choose u du hu hcu using hreg N₀ le_rfl b hbb₀
  set Wk : Fin 3 → ℂ → ℂ := fun k => rkW lam mu c (u k) with hWk
  set Sk : Fin 3 → Set ℂ := fun k => logRegion θ₀ (uRegion b k) with hSk
  have hSko : ∀ k, IsOpen (Sk k) := fun k => isOpen_logRegion (isOpen_uRegion b k) θ₀
  have hSkc : ∀ k, IsPreconnected (Sk k) := fun k =>
    isPreconnected_logRegion (isPreconnected_uRegion hb0 k) (uRegion_subset_slitPlane hb0 k) θ₀
  have hSkH : ∀ k, Sk k ⊆ logHalf a := fun k => logRegion_subset_logHalf D hab k
  have hmap : ∀ k, ∀ ζ ∈ Sk k, cexp ζ ∈ rotRegion w b k := fun k ζ hζ => mem_rotRegion_iff.mpr hζ.2
  have hWsol : ∀ k, IsODESolution (Sk k) (logF f) (logG g) (Wk k) := fun k =>
    (hu k).isODESolution_log c (hSko k) (hmap k)
  -- the base point `u = b + 1`
  set ζs : ℂ := Real.log (b + 1) - θ₀ * I with hζs
  have hζsS : ζs ∈ Sk 0 := by
    refine ⟨by simp [hζs, Real.pi_pos], ?_⟩
    show b < (cexp ζs * cexp (θ₀ * I)).re
    rw [← Complex.exp_add, hζs, sub_add_cancel, ← Complex.ofReal_exp, Real.exp_log (by linarith)]
    simp
  obtain ⟨W, hW, hW0, hW1⟩ := dlmf_1_13_i_exists (isSCDomain_logHalf a) D.differentiableOn_logF
    D.differentiableOn_logG (hSkH 0 hζsS) (Wk 0 ζs) (deriv (Wk 0) ζs)
  -- `W = W₀` on `S₀`
  have hWS0 : ∀ ζ ∈ Sk 0, W ζ = Wk 0 ζ := by
    obtain ⟨r, hr, hrS, hball⟩ := D.eventuallyEq_of_data (hSko 0) (hSkH 0)
      ((hW.mono' (hSkH 0))) (hWsol 0) hζsS hW0 hW1
    exact IsODESolution.eqOn_of_eqOn (hSko 0) (hSkc 0) (hW.mono' (hSkH 0)) (hWsol 0) isOpen_ball
      hrS (mem_ball_self hr) hball
  -- the other regions
  have hWS : ∀ k, ∀ ζ ∈ Sk k, W ζ = Wk k ζ := by
    intro k
    -- a point of `S₀ ∩ S_k`
    set v : ℂ := (b + 1) * (1 + (match k with | 0 => 0 | 1 => I | 2 => -I)) with hv
    have hv0 : v ∈ uRegion b 0 := by
      show b < v.re
      fin_cases k <;> simp [hv]
    have hvn : b < ‖v‖ := lt_of_lt_of_le hv0 (re_le_norm v)
    have hvk : v ∈ uRegion b k := by
      fin_cases k
      · exact hv0
      · exact show 0 < v.im ∧ b < ‖v‖ from ⟨by simp [hv]; linarith, hvn⟩
      · exact show v.im < 0 ∧ b < ‖v‖ from ⟨by simp [hv]; linarith, hvn⟩
    set ζk := Complex.log v - θ₀ * I
    have hmem : ∀ j, v ∈ uRegion b j → ζk ∈ Sk j := fun j hj => by
      show ζk ∈ logRegion θ₀ (uRegion b j)
      rw [logRegion, logRegion_eq_image _ (uRegion_subset_slitPlane hb0 j)]
      exact ⟨v, hj, rfl⟩
    refine IsODESolution.eqOn_of_eqOn (hSko k) (hSkc k) (hW.mono' (hSkH k)) (hWsol k)
      ((hSko 0).inter (hSko k)) inter_subset_right (⟨hmem 0 hv0, hmem k hvk⟩ : ζk ∈ Sk 0 ∩ Sk k)
      fun ζ hζ => ?_
    rw [hWS0 ζ hζ.1]
    simp only [hWk, rkW]
    congr 1
    have hz : cexp ζ ∈ rotRegion w b 0 ∩ rotRegion w b k := ⟨hmap 0 ζ hζ.1, hmap k ζ hζ.2⟩
    have hww : (starRingEnd ℂ) w * w = 1 := conj_mul_eq_one hw
    have hΩo : IsOpen (rotRegion w b 0 ∩ rotRegion w b k) :=
      (isOpen_rotRegion w b 0).inter (isOpen_rotRegion w b k)
    exact (hBg (rotRegion w b 0) (rotRegion w b k) (rotRegion w b 0 ∩ rotRegion w b k)
      (rotRegion w b 0 ∩ rotRegion w b k) (u 0) (du 0) (u k) (du k)
      (fun y hy => le_trans hbBg (le_norm_of_mem_rotRegion hw hy)) (hu 0) (hcu 0) (hu k) (hcu k)
      hΩo (isPreconnected_rot hw (convex_uRegion_inter hb0 k).isPreconnected) subset_rfl hΩo
      ⟨v * (starRingEnd ℂ) w, show v * (starRingEnd ℂ) w * w ∈ uRegion b 0 from by
          rw [mul_assoc, hww, mul_one]; exact hv0,
        show v * (starRingEnd ℂ) w * w ∈ uRegion b k from by
          rw [mul_assoc, hww, mul_one]; exact hvk⟩ subset_rfl
      (fun y hy s hs => add_mem_rot hw (fun u hu s hs => add_mem_uRegion_inter hu hs) hy hs)
      _ hz).symm
  refine ⟨W, hW, fun K => ?_⟩
  -- order `N ≥ K`, on smaller regions
  set N := max (max N₀ K) 1 with hN
  have hN₀N : N₀ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKN : K ≤ N + 1 := by have := le_trans (le_max_right N₀ K) (le_max_left _ 1); omega
  have hN1 : 1 ≤ N := le_max_right _ _
  obtain ⟨Bg', hBga', hBg'⟩ := D.glue lam hne hw hwκ N₀ N (Cf N₀) (Cf N)
  set b' := max (max (b₀ N) Bg') b + 1 with hb'
  have hb'b₀ : b₀ N ≤ b' := by
    have := le_trans (le_max_left (b₀ N) Bg') (le_max_left _ b); linarith
  have hb'B : Bg' ≤ b' := by
    have := le_trans (le_max_right (b₀ N) Bg') (le_max_left _ b); linarith
  have hb'b : b ≤ b' := by have := le_max_right (max (b₀ N) Bg') b; linarith
  have hb'0 : 0 < b' := by linarith
  choose u' du' hu' hcu' using hreg N hN₀N b' hb'b₀
  -- `u'_k = u_k` on the smaller region
  have hsub : ∀ k, rotRegion w b' k ⊆ rotRegion w b k := fun k z hz => by
    rw [mem_rotRegion_iff] at hz ⊢
    fin_cases k
    · show b < (z * w).re; have : b' < (z * w).re := hz; linarith
    · have : 0 < (z * w).im ∧ b' < ‖z * w‖ := hz
      exact show 0 < (z * w).im ∧ b < ‖z * w‖ from ⟨this.1, by linarith [this.2]⟩
    · have : (z * w).im < 0 ∧ b' < ‖z * w‖ := hz
      exact show (z * w).im < 0 ∧ b < ‖z * w‖ from ⟨this.1, by linarith [this.2]⟩
  have hagree : ∀ k, ∀ z ∈ rotRegion w b' k, u' k z = u k z := fun k z hz => by
    have hww : (starRingEnd ℂ) w * w = 1 := conj_mul_eq_one hw
    set v : ℂ := (b' + 1) * (1 + (match k with | 0 => 0 | 1 => I | 2 => -I)) with hv
    have hv0 : v ∈ uRegion b' 0 := by
      show b' < v.re
      fin_cases k <;> simp [hv]
    have hvn : b' < ‖v‖ := lt_of_lt_of_le hv0 (re_le_norm v)
    have hvk : v ∈ uRegion b' k := by
      fin_cases k
      · exact hv0
      · exact show 0 < v.im ∧ b' < ‖v‖ from ⟨by simp [hv]; linarith, hvn⟩
      · exact show v.im < 0 ∧ b' < ‖v‖ from ⟨by simp [hv]; linarith, hvn⟩
    exact hBg' (rotRegion w b' k) (rotRegion w b' k) (rotRegion w b' k)
      (rotRegion w b' 0 ∩ rotRegion w b' k) (u k) (du k) (u' k) (du' k)
      (fun y hy => le_trans hb'B (le_norm_of_mem_rotRegion hw hy))
      (fun y hy => hu k y (hsub k hy)) (fun y hy => hcu k y (hsub k hy)) (hu' k) (hcu' k)
      (isOpen_rotRegion w b' k) (isPreconnected_rot hw (isPreconnected_uRegion hb'0 k))
      (fun y hy => ⟨hy, hy⟩) ((isOpen_rotRegion w b' 0).inter (isOpen_rotRegion w b' k))
      ⟨v * (starRingEnd ℂ) w, show v * (starRingEnd ℂ) w * w ∈ uRegion b' 0 from by
          rw [mul_assoc, hww, mul_one]; exact hv0,
        show v * (starRingEnd ℂ) w * w ∈ uRegion b' k from by
          rw [mul_assoc, hww, mul_one]; exact hvk⟩ inter_subset_right
      (fun y hy s hs => (add_mem_rot hw (X := uRegion b' 0 ∩ uRegion b' k)
        (fun u hu s hs => add_mem_uRegion_inter hu hs) hy hs).2) z hz
  have hagree' : ∀ k, ∀ z ∈ rotRegion w b' k, du' k z = du k z := fun k z hz => by
    have e : u' k =ᶠ[𝓝 z] u k := by
      filter_upwards [(isOpen_rotRegion w b' k).mem_nhds hz] with y hy using hagree k y hy
    exact ((hu' k) z hz).1.unique (((hu k) z (hsub k hz)).1.congr_of_eventuallyEq e)
  -- bounds at order `N`
  obtain ⟨MK, RK, hMK, hRK, hvK⟩ := exists_rkV_sub_bound fc gc lam N K hKN
  obtain ⟨M1, R1, hM1, hR1, hv1⟩ := D.exists_rkV1_bound lam N
  obtain ⟨K1, B1, hK1, hB11, hB1a, hcb⟩ := D.exists_close_bounds lam N (Cf N)
  set Rz := max (max b' RK) (max R1 B1) + 1 with hRz
  have hRzb : b' < Rz := by
    have := le_trans (le_max_left b' RK) (le_max_left _ (max R1 B1)); linarith
  have hRzK : RK ≤ Rz := by
    have := le_trans (le_max_right b' RK) (le_max_left _ (max R1 B1)); linarith
  have hRz1 : R1 ≤ Rz := by
    have := le_trans (le_max_left R1 B1) (le_max_right (max b' RK) _); linarith
  have hRzB : B1 ≤ Rz := by
    have := le_trans (le_max_right R1 B1) (le_max_right (max b' RK) _); linarith
  have hRz0 : 0 < Rz := by linarith
  refine ⟨(Cf N + MK) + ‖lam‖ * K1 + ‖mu‖ * (1 + K1) + (M1 + Cf N), Real.log Rz,
    fun ζ hζ hζr => ?_⟩
  set z := cexp ζ with hz
  have hzn : Rz ≤ ‖z‖ := by
    rw [hz, Complex.norm_exp]; exact (Real.log_le_iff_le_exp hRz0).mp hζr
  have hz1 : 1 ≤ ‖z‖ := by linarith
  have hz0 : 0 < ‖z‖ := by linarith
  have hlt : |ζ.im + θ₀| < π := hζ
  -- the region containing `z`
  set v := z * w with hvdef
  have hv0 : v ≠ 0 := mul_ne_zero (Complex.exp_ne_zero ζ) (Complex.exp_ne_zero _)
  have hvslit : v ∈ slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨?_, hv0⟩
    rw [hvdef, hz, arg_cexp_mul hlt]
    intro h; rw [h] at hlt; simp [abs_of_pos Real.pi_pos] at hlt
  have hvn : ‖v‖ = ‖z‖ := by rw [hvdef, hz, norm_cexp_mul]
  obtain ⟨k, hk⟩ := exists_mem_uRegion (b := b') hvslit (by rw [hvn]; linarith)
  have hzk' : z ∈ rotRegion w b' k := mem_rotRegion_iff.mpr hk
  have hzk : z ∈ rotRegion w b k := hsub k hzk'
  have hζk : ζ ∈ Sk k := ⟨hlt, mem_rotRegion_iff.mp hzk⟩
  have hWζ : W ζ = rkE lam mu c ζ * u' k z := by
    rw [hWS k ζ hζk, hagree k z hzk']; rfl
  have hdW : deriv W ζ = rkWd lam mu c (u k) (du k) ζ := by
    have e : W =ᶠ[𝓝 ζ] Wk k := by
      filter_upwards [(hSko k).mem_nhds hζk] with y hy using hWS k y hy
    rw [e.deriv_eq]
    exact ((hu k).log c hzk).1.deriv
  rw [hdW, rkWd, ← hz, ← hagree k z hzk', ← hagree' k z hzk']
  rw [hWζ]
  obtain ⟨c1, c2⟩ := hcu' k z hzk'
  obtain ⟨d1, -⟩ := hcb _ (u' k) (du' k) (hcu' k) z hzk' (by linarith)
  have hvK' := hvK z (by linarith)
  have hv1' := hv1 z (by linarith)
  have hpowK : ‖z‖ ^ (-((N + 1 : ℕ) : ℝ)) ≤ ‖z‖ ^ (-(K : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hz1 (by
      have : (K : ℝ) ≤ N + 1 := by exact_mod_cast hKN
      push_cast; linarith)
  have hE0 : 0 ≤ ‖rkE lam mu c ζ‖ := norm_nonneg _
  constructor
  · rw [← mul_sub, norm_mul]
    have : ‖u' k z - ∑ s ∈ range K, rankOneCoeff fc gc lam mu s * z⁻¹ ^ s‖ ≤
        (Cf N + MK) * ‖z‖ ^ (-(K : ℝ)) := by
      calc _ ≤ ‖u' k z - rkV fc gc lam N z‖ +
            ‖rkV fc gc lam N z - ∑ s ∈ range K, rankOneCoeff fc gc lam mu s * z⁻¹ ^ s‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ Cf N * ‖z‖ ^ (-(K : ℝ)) + MK * ‖z‖ ^ (-(K : ℝ)) :=
            add_le_add (c1.trans (mul_le_mul_of_nonneg_left hpowK (hC0 N hN₀N))) hvK'
        _ = (Cf N + MK) * ‖z‖ ^ (-(K : ℝ)) := by ring
    have hpos : 0 ≤ ‖z‖ ^ (-(K : ℝ)) := by positivity
    calc ‖rkE lam mu c ζ‖ * _ ≤ ‖rkE lam mu c ζ‖ * ((Cf N + MK) * ‖z‖ ^ (-(K : ℝ))) :=
          mul_le_mul_of_nonneg_left this hE0
      _ ≤ _ := by
        rw [← mul_assoc, mul_comm ‖rkE lam mu c ζ‖]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hE0) hpos
        have := mul_nonneg (norm_nonneg lam) hK1
        have := mul_nonneg (norm_nonneg mu) (by linarith : (0 : ℝ) ≤ 1 + K1)
        linarith [hC0 N hN₀N]
  · -- `(λz + μ)u + z u′ − λz = λz(u − 1) + μu + z u′`
    have e : rkE lam mu c ζ * ((lam * z + mu) * u' k z + z * du' k z) -
        rkE lam mu c ζ * (lam * z) =
          rkE lam mu c ζ * (lam * z * (u' k z - 1) + mu * u' k z + z * du' k z) := by ring
    rw [e, norm_mul, mul_comm (_ + _ + _ + _)]
    refine mul_le_mul_of_nonneg_left ?_ hE0
    have t1 : ‖lam * z * (u' k z - 1)‖ ≤ ‖lam‖ * K1 := by
      rw [norm_mul, norm_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc ‖z‖ * ‖u' k z - 1‖ ≤ ‖z‖ * (K1 * ‖z‖⁻¹) := mul_le_mul_of_nonneg_left d1 hz0.le
        _ = K1 := by field_simp
    have t2 : ‖mu * u' k z‖ ≤ ‖mu‖ * (1 + K1) := by
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have := norm_le_norm_sub_add (u' k z) 1
      rw [norm_one] at this
      have : K1 * ‖z‖⁻¹ ≤ K1 := by
        have := inv_le_one_of_one_le₀ hz1; nlinarith
      linarith
    have t3 : ‖z * du' k z‖ ≤ M1 + Cf N := by
      have h2 : ‖z‖ ^ (-(2 : ℝ)) = (‖z‖ ^ 2)⁻¹ := by
        rw [Real.rpow_neg hz0.le]; norm_cast
      have hN2 : ‖z‖ ^ (-((N + 1 : ℕ) : ℝ)) ≤ (‖z‖ ^ 2)⁻¹ := by
        rw [← h2]
        exact Real.rpow_le_rpow_of_exponent_le hz1 (by push_cast; linarith [(show (1 : ℝ) ≤ N by exact_mod_cast hN1)])
      have hdu : ‖du' k z‖ ≤ (M1 + Cf N) * (‖z‖ ^ 2)⁻¹ := by
        rw [h2] at hv1'
        calc ‖du' k z‖ ≤ ‖du' k z - rkV1 fc gc lam N z‖ + ‖rkV1 fc gc lam N z‖ :=
              norm_le_norm_sub_add _ _
          _ ≤ Cf N * (‖z‖ ^ 2)⁻¹ + M1 * (‖z‖ ^ 2)⁻¹ :=
              add_le_add (c2.trans (mul_le_mul_of_nonneg_left hN2 (hC0 N hN₀N))) hv1'
          _ = (M1 + Cf N) * (‖z‖ ^ 2)⁻¹ := by ring
      rw [norm_mul]
      calc ‖z‖ * ‖du' k z‖ ≤ ‖z‖ * ((M1 + Cf N) * (‖z‖ ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left hdu hz0.le
        _ = (M1 + Cf N) * ‖z‖⁻¹ := by field_simp
        _ ≤ M1 + Cf N := mul_le_of_le_one_right (add_nonneg hM1 (hC0 N hN₀N))
            (inv_le_one_of_one_le₀ hz1)
    calc _ ≤ ‖lam * z * (u' k z - 1)‖ + ‖mu * u' k z‖ + ‖z * du' k z‖ := norm_add₃_le
      _ ≤ ‖lam‖ * K1 + ‖mu‖ * (1 + K1) + (M1 + Cf N) := add_le_add (add_le_add t1 t2) t3
      _ ≤ _ := by linarith [hMK, hC0 N hN₀N]


omit D in
theorem le_of_tendsto_seq {F G : ℂ → ℝ} {ζ : ℂ} (hF : ContinuousAt F ζ) (hG : ContinuousAt G ζ)
    {ζs : ℕ → ℂ} (hζs : Tendsto ζs atTop (𝓝 ζ)) (h : ∀ n, F (ζs n) ≤ G (ζs n)) : F ζ ≤ G ζ :=
  le_of_tendsto_of_tendsto' (hF.tendsto.comp hζs) (hG.tendsto.comp hζs) h

omit D in
/-- Points on the edge `|ℑζ + θ₀| = π` are limits of points inside, with the same real part. -/
theorem exists_seq_inside {ζ : ℂ} {θ₀ : ℝ} (h : |ζ.im + θ₀| ≤ π) :
    ∃ ζs : ℕ → ℂ, Tendsto ζs atTop (𝓝 ζ) ∧ ∀ n, |(ζs n).im + θ₀| < π ∧ (ζs n).re = ζ.re := by
  set σ : ℝ := if 0 ≤ ζ.im + θ₀ then 1 else -1 with hσ
  set t : ℕ → ℝ := fun n => σ * ((n : ℝ) + 2)⁻¹ with ht
  refine ⟨fun n => ζ - Complex.ofReal (t n) * I, ?_, fun n => ⟨?_, by simp⟩⟩
  · have h1 : Tendsto t atTop (𝓝 0) := by
      have := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
      simpa [ht] using this.inv_tendsto_atTop.const_mul σ
    have h2 := ((continuous_ofReal.tendsto 0).comp h1).mul_const I
    simpa using (tendsto_const_nhds (x := ζ)).sub h2
  · have him : (ζ - Complex.ofReal (t n) * I).im = ζ.im - t n := by simp
    rw [him]
    have hn : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    have hn1 : ((n : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
    have hpi := Real.pi_gt_three
    rw [abs_le] at h
    rw [abs_lt]
    by_cases hs : 0 ≤ ζ.im + θ₀
    · have : t n = ((n : ℝ) + 2)⁻¹ := by simp [ht, hσ, hs]
      rw [this]; constructor <;> linarith
    · have : t n = -((n : ℝ) + 2)⁻¹ := by simp [ht, hσ, hs]
      push Not at hs
      rw [this]; constructor <;> linarith

/-- **Existence with asymptotics in the closed sector `|ph((λ₂ − λ₁)z)| ≤ π`** (Olver 1997b,
Ch. 7, Theorem 2.1): as `exists_log_solution_open`, with the bounds extended to the edges by
continuity. -/
theorem RankOneData.exists_log_solution (hchar : rankOneChar fc gc lam = 0)
    (hne : fc 0 + 2 * lam ≠ 0) {θ₀ : ℝ}
    (hθ : cexp (θ₀ * I) * ‖fc 0 + 2 * lam‖ = -(fc 0 + 2 * lam)) :
    ∃ W : ℂ → ℂ, IsODESolution (logHalf a) (logF f) (logG g) W ∧
      ∀ K : ℕ, ∃ C R₀ : ℝ, ∀ ζ : ℂ, |ζ.im + θ₀| ≤ π → R₀ ≤ ζ.re →
        ‖W ζ - rkE lam (rankOneMu fc gc lam) (Real.log ‖fc 0 + 2 * lam‖ + θ₀ * I) ζ *
            ∑ s ∈ range K, rankOneCoeff fc gc lam (rankOneMu fc gc lam) s * (cexp ζ)⁻¹ ^ s‖ ≤
          C * ‖rkE lam (rankOneMu fc gc lam) (Real.log ‖fc 0 + 2 * lam‖ + θ₀ * I) ζ‖ *
            ‖cexp ζ‖ ^ (-(K : ℝ)) ∧
        ‖deriv W ζ - rkE lam (rankOneMu fc gc lam) (Real.log ‖fc 0 + 2 * lam‖ + θ₀ * I) ζ *
            (lam * cexp ζ)‖ ≤
          C * ‖rkE lam (rankOneMu fc gc lam) (Real.log ‖fc 0 + 2 * lam‖ + θ₀ * I) ζ‖ := by
  obtain ⟨W, hW, hbd⟩ := D.exists_log_solution_open lam hchar hne hθ
  refine ⟨W, hW, fun K => ?_⟩
  obtain ⟨C, R₀, h⟩ := hbd K
  refine ⟨C, max R₀ (Real.log a + 1), fun ζ hζ hζr => ?_⟩
  have hR₀ : R₀ ≤ ζ.re := le_trans (le_max_left _ _) hζr
  have hH : ζ ∈ logHalf a := by
    show Real.log a < ζ.re; linarith [le_max_right R₀ (Real.log a + 1)]
  obtain ⟨ζs, hζs, hin⟩ := exists_seq_inside hζ
  have hWc : ContinuousAt W ζ := (hW.1.differentiableAt ((isOpen_logHalf a).mem_nhds hH)).continuousAt
  have hdWc : ContinuousAt (deriv W) ζ :=
    ((hW.1.deriv (isOpen_logHalf a)).differentiableAt
      ((isOpen_logHalf a).mem_nhds hH)).continuousAt
  have hEc : Continuous (rkE lam (rankOneMu fc gc lam) (Real.log ‖fc 0 + 2 * lam‖ + θ₀ * I)) := by
    unfold rkE; fun_prop
  have hpow : ContinuousAt (fun ζ : ℂ => ‖cexp ζ‖ ^ (-(K : ℝ))) ζ :=
    ((Complex.continuous_exp.norm).continuousAt).rpow_const (Or.inl (by
      rw [Complex.norm_exp]; exact (Real.exp_pos _).ne'))
  have hsum : Continuous fun ζ : ℂ => ∑ s ∈ range K,
      rankOneCoeff fc gc lam (rankOneMu fc gc lam) s * (cexp ζ)⁻¹ ^ s := by
    refine continuous_finsetSum _ fun s _ => continuous_const.mul ?_
    exact (Complex.continuous_exp.inv₀ fun ζ => Complex.exp_ne_zero ζ).pow s
  set E := rkE lam (rankOneMu fc gc lam) (Real.log ‖fc 0 + 2 * lam‖ + θ₀ * I)
  set S := fun ζ : ℂ => ∑ s ∈ range K,
      rankOneCoeff fc gc lam (rankOneMu fc gc lam) s * (cexp ζ)⁻¹ ^ s with hS
  have hR : ∀ n, R₀ ≤ (ζs n).re := fun n => by rw [(hin n).2]; exact hR₀
  constructor
  · exact le_of_tendsto_seq (F := fun ζ => ‖W ζ - E ζ * S ζ‖)
      (G := fun ζ => C * ‖E ζ‖ * ‖cexp ζ‖ ^ (-(K : ℝ)))
      (hWc.sub (hEc.continuousAt.mul hsum.continuousAt)).norm
      ((continuousAt_const.mul hEc.continuousAt.norm).mul hpow) hζs
      fun n => (h (ζs n) (hin n).1 (hR n)).1
  · exact le_of_tendsto_seq (F := fun ζ => ‖deriv W ζ - E ζ * (lam * cexp ζ)‖)
      (G := fun ζ => C * ‖E ζ‖)
      (hdWc.sub (hEc.continuousAt.mul (continuousAt_const.mul
        Complex.continuous_exp.continuousAt))).norm
      (continuousAt_const.mul hEc.continuousAt.norm) hζs
      fun n => (h (ζs n) (hin n).1 (hR n)).2

end LogSolution

end Azurite.DLMF
