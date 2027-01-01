/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.LogDeriv
public import Azurite.Theory.SchneiderBeta.Directional

@[expose] public section

/-!
# Quotients of theta functions

`docs/schneider_beta_plan.md`, F7.3.  For points `a_j` and vectors `v_j` (`j` in a finite type):

* `Den a z = ∏_j θ(a_j − z)`, the common denominator;
* `Num a v c z = c·Den a z − Σ_j dθ(a_j − z)(v_j)·∏_{j' ≠ j} θ(a_{j'} − z)`.

Both are entire of order two (`exists_growth`), and where `Den ≠ 0`
`Num/Den = c − Σ_j ld(a_j − z)(v_j)` (`Num_div_Den`); under a period `λ` the quotient changes by
`2πi·ell λ (Σ_j v_j)` (`quot_add`).
-/

namespace Azurite.Fermat

open Complex Set Filter Azurite.SchneiderBeta
open scoped Real Topology ContDiff

variable {N : ℕ} [NeZero N]

namespace FermatTheta

variable (T : FermatTheta N) {J : Type*} [Fintype J]

/-- The common denominator `∏_j θ(a_j − z)`. -/
noncomputable def Den (a : J → Idx N → ℂ) (z : Idx N → ℂ) : ℂ := ∏ j, T.θ (a j - z)

/-- The numerator `c·Den − Σ_j dθ(a_j − z)(v_j)·∏_{j' ≠ j} θ(a_{j'} − z)`. -/
noncomputable def Num [DecidableEq J] (a v : J → Idx N → ℂ) (c : ℂ) (z : Idx N → ℂ) : ℂ :=
  c * T.Den a z
    - ∑ j, fderiv ℂ T.θ (a j - z) (v j) * ∏ j' ∈ Finset.univ.erase j, T.θ (a j' - z)

theorem contDiffAt_theta_sub (a z : Idx N → ℂ) :
    ContDiffAt ℂ ω (fun z => T.θ (a - z)) z :=
  (T.hθ (a - z)).comp z (contDiffAt_const.sub contDiffAt_id)

theorem contDiffAt_Den (a : J → Idx N → ℂ) (z : Idx N → ℂ) : ContDiffAt ℂ ω (T.Den a) z := by
  unfold Den
  exact contDiffAt_prod fun j _ => T.contDiffAt_theta_sub (a j) z

theorem contDiffAt_Num [DecidableEq J] (a v : J → Idx N → ℂ) (c : ℂ) (z : Idx N → ℂ) :
    ContDiffAt ℂ ω (T.Num a v c) z := by
  unfold Num
  refine (contDiffAt_const.mul (T.contDiffAt_Den a z)).sub (ContDiffAt.sum fun j _ => ?_)
  have h1 : ContDiffAt ℂ ω (fun z => dd (v j) T.θ (a j - z)) z :=
    (contDiffAt_dd (T.hθ (a j - z)) (v j)).comp z (contDiffAt_const.sub contDiffAt_id)
  exact h1.mul (contDiffAt_prod fun j' _ => T.contDiffAt_theta_sub (a j') z)

theorem Den_ne_zero_iff {a : J → Idx N → ℂ} {z : Idx N → ℂ} :
    T.Den a z ≠ 0 ↔ ∀ j, T.θ (a j - z) ≠ 0 := by
  unfold Den
  rw [Finset.prod_ne_zero_iff]
  simp

/-- **The quotient is a sum of logarithmic derivatives.** -/
theorem Num_div_Den [DecidableEq J] (a v : J → Idx N → ℂ) (c : ℂ) {z : Idx N → ℂ}
    (hz : T.Den a z ≠ 0) :
    T.Num a v c z / T.Den a z = c - ∑ j, T.ld (a j - z) (v j) := by
  have hne := T.Den_ne_zero_iff.mp hz
  unfold Num
  rw [sub_div, mul_div_assoc, div_self hz, mul_one, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : T.Den a z = T.θ (a j - z) * ∏ j' ∈ Finset.univ.erase j, T.θ (a j' - z) :=
    (Finset.mul_prod_erase Finset.univ (fun j => T.θ (a j - z)) (Finset.mem_univ j)).symm
  have h2 : ∏ j' ∈ Finset.univ.erase j, T.θ (a j' - z) ≠ 0 := fun h0 =>
    hz (by rw [h1, h0, mul_zero])
  rw [h1, ld]
  simp only [smul_apply, smul_eq_mul]
  field_simp [hne j]

theorem Den_add_ne_zero {a : J → Idx N → ℂ} {z x : Idx N → ℂ} (hx : x ∈ (PD N).Λ)
    (hz : T.Den a z ≠ 0) : T.Den a (z + x) ≠ 0 := by
  rw [Den_ne_zero_iff] at hz ⊢
  intro j
  rw [show a j - (z + x) = a j - z - x by abel]
  exact T.theta_sub_ne_zero hx (hz j)

/-- **The quasi-periodicity of the quotient.** -/
theorem quot_add [DecidableEq J] (a v : J → Idx N → ℂ) (c : ℂ) {z x : Idx N → ℂ}
    (hx : x ∈ (PD N).Λ) (hz : T.Den a z ≠ 0) :
    T.Num a v c (z + x) / T.Den a (z + x)
      = T.Num a v c z / T.Den a z + 2 * π * I * T.ell x (∑ j, v j) := by
  have hne := T.Den_ne_zero_iff.mp hz
  rw [T.Num_div_Den a v c (T.Den_add_ne_zero hx hz), T.Num_div_Den a v c hz, map_sum,
    Finset.mul_sum, sub_add, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show a j - (z + x) = a j - z - x by abel, T.ld_sub hx (hne j)]
  simp only [sub_apply, smul_apply, smul_eq_mul]

theorem norm_fderiv_theta_le {C : ℝ} (hC : ∀ z, ‖T.θ z‖ ≤ C * Real.exp (C * ‖z‖ ^ 2))
    (hC1 : 1 ≤ C) (w v : Idx N → ℂ) :
    ‖fderiv ℂ T.θ w v‖ ≤ C * Real.exp (C * (‖w‖ + ‖v‖) ^ 2) := by
  have h := norm_dd_le (F := T.θ) T.hθ (z := w) (v := v) one_pos
    (M := C * Real.exp (C * (‖w‖ + ‖v‖) ^ 2)) fun x hx => by
      refine (hC _).trans ?_
      have h1 : ‖w + x • v‖ ≤ ‖w‖ + ‖v‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, hx, one_mul]
      have h2 : ‖w + x • v‖ ^ 2 ≤ (‖w‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : C * ‖w + x • v‖ ^ 2 ≤ C * (‖w‖ + ‖v‖) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3) (by linarith)
  rwa [div_one] at h

/-- **The growth of numerators and denominator.** -/
theorem exists_growth [DecidableEq J] (a v : J → Idx N → ℂ) (c : ℂ) :
    ∃ cg : ℕ, ∀ z, ‖T.Den a z‖ ≤ Real.exp (cg * (1 + ‖z‖ ^ 2)) ∧
      ‖T.Num a v c z‖ ≤ Real.exp (cg * (1 + ‖z‖ ^ 2)) := by
  obtain ⟨C₀, hC₀⟩ := T.hgrow
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max |C₀| 1 := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := hCdef ▸ le_max_right _ _
  have hC : ∀ z, ‖T.θ z‖ ≤ C * Real.exp (C * ‖z‖ ^ 2) := fun z => by
    have h1 : C₀ ≤ C := hCdef ▸ (le_abs_self C₀).trans (le_max_left _ _)
    have h2 : |C₀| ≤ C := hCdef ▸ le_max_left _ _
    have h3 : (0 : ℝ) ≤ ‖z‖ ^ 2 := by positivity
    calc ‖T.θ z‖ ≤ C₀ * Real.exp (C₀ * ‖z‖ ^ 2) := hC₀ z
      _ ≤ |C₀| * Real.exp (C₀ * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
      _ ≤ C * Real.exp (C * ‖z‖ ^ 2) :=
          mul_le_mul h2 (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h1 h3))
            (Real.exp_pos _).le (by linarith)
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = ∑ j, ‖a j‖ + ∑ j, ‖v j‖ := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := hRdef ▸ add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have haR : ∀ j, ‖a j‖ + ‖v j‖ ≤ R := fun j => hRdef ▸ add_le_add
    (Finset.single_le_sum (f := fun j => ‖a j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j))
    (Finset.single_le_sum (f := fun j => ‖v j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j))
  -- the common bound of the factors
  obtain ⟨β, hβdef⟩ : ∃ β : (Idx N → ℂ) → ℝ, β = fun z => C * Real.exp (C * (R + ‖z‖) ^ 2) :=
    ⟨_, rfl⟩
  have hβ1 : ∀ z, 1 ≤ β z := fun z => by
    rw [hβdef]
    have : (1 : ℝ) ≤ Real.exp (C * (R + ‖z‖) ^ 2) := Real.one_le_exp (by positivity)
    nlinarith
  have hmono : ∀ {x : ℝ} (z : Idx N → ℂ), 0 ≤ x → x ≤ R + ‖z‖ →
      C * Real.exp (C * x ^ 2) ≤ β z := fun {x} z hx0 hx => by
    rw [hβdef]
    have h2 : x ^ 2 ≤ (R + ‖z‖) ^ 2 := pow_le_pow_left₀ hx0 hx 2
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left h2 (by linarith))) (by linarith)
  have hθ : ∀ j z, ‖T.θ (a j - z)‖ ≤ β z := fun j z =>
    (hC _).trans (hmono z (norm_nonneg _) (by
      have := norm_sub_le (a j) z
      linarith [haR j, norm_nonneg (v j)]))
  have hdθ : ∀ j z, ‖fderiv ℂ T.θ (a j - z) (v j)‖ ≤ β z := fun j z =>
    (T.norm_fderiv_theta_le hC hC1 _ _).trans (hmono z (by positivity) (by
      have := norm_sub_le (a j) z
      linarith [haR j]))
  obtain ⟨n, hn⟩ : ∃ n, n = Fintype.card J := ⟨_, rfl⟩
  have hDen : ∀ z, ‖T.Den a z‖ ≤ β z ^ n := fun z => by
    unfold Den
    rw [norm_prod, hn, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => hθ j z
  have hNum : ∀ z, ‖T.Num a v c z‖ ≤ (‖c‖ + n) * β z ^ n := fun z => by
    unfold Num
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul, norm_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left (hDen z) (norm_nonneg c)) ?_
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j ∈ (Finset.univ : Finset J),
        ‖fderiv ℂ T.θ (a j - z) (v j) * ∏ j' ∈ Finset.univ.erase j, T.θ (a j' - z)‖
          ≤ β z ^ n := fun j _ => by
      rw [norm_mul, norm_prod]
      have h1 : ∏ j' ∈ Finset.univ.erase j, ‖T.θ (a j' - z)‖ ≤ β z ^ (n - 1) := by
        have hcard : (Finset.univ.erase j).card = n - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, hn]
        rw [← hcard, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j' _ => hθ j' z
      have hn1 : 1 ≤ n := hn ▸ Fintype.card_pos_iff.mpr ⟨j⟩
      calc ‖fderiv ℂ T.θ (a j - z) (v j)‖ * ∏ j' ∈ Finset.univ.erase j, ‖T.θ (a j' - z)‖
          ≤ β z * β z ^ (n - 1) :=
            mul_le_mul (hdθ j z) h1 (Finset.prod_nonneg fun _ _ => norm_nonneg _)
              (by linarith [hβ1 z])
        _ = β z ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn1]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_univ, ← hn, nsmul_eq_mul]
  -- the exponent
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = (‖c‖ + n + 1) * C ^ n := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by
    rw [hGdef]
    positivity
  refine ⟨⌈G + 2 * n * C * R ^ 2 + 2 * n * C⌉₊, fun z => ?_⟩
  have hcg := Nat.le_ceil (G + 2 * n * C * R ^ 2 + 2 * n * C)
  have hz2 : (0 : ℝ) ≤ ‖z‖ ^ 2 := by positivity
  have hpow : β z ^ n = C ^ n * Real.exp (n * (C * (R + ‖z‖) ^ 2)) := by
    rw [hβdef, mul_pow, ← Real.exp_natCast_mul]
  have hsq : (R + ‖z‖) ^ 2 ≤ 2 * R ^ 2 + 2 * ‖z‖ ^ 2 := by nlinarith [sq_nonneg (R - ‖z‖)]
  have hmain : (‖c‖ + n + 1) * β z ^ n
      ≤ Real.exp ((⌈G + 2 * n * C * R ^ 2 + 2 * n * C⌉₊ : ℝ) * (1 + ‖z‖ ^ 2)) := by
    rw [hpow, ← mul_assoc, ← hGdef]
    have h1 : G ≤ Real.exp G := by linarith [Real.add_one_le_exp G]
    have hnC : (0 : ℝ) ≤ n * C := by positivity
    have hR2 : (0 : ℝ) ≤ n * C * R ^ 2 := by positivity
    calc G * Real.exp (n * (C * (R + ‖z‖) ^ 2))
        ≤ Real.exp G * Real.exp (n * (C * (R + ‖z‖) ^ 2)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (G + n * (C * (R + ‖z‖) ^ 2)) := (Real.exp_add _ _).symm
      _ ≤ _ := by
          refine Real.exp_le_exp.mpr ?_
          have h2 : (n : ℝ) * (C * (R + ‖z‖) ^ 2) ≤ n * C * (2 * R ^ 2 + 2 * ‖z‖ ^ 2) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left hsq hnC
          have h3 : (G + 2 * n * C * R ^ 2 + 2 * n * C) * (1 + ‖z‖ ^ 2)
              ≤ (⌈G + 2 * n * C * R ^ 2 + 2 * n * C⌉₊ : ℝ) * (1 + ‖z‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hcg (by positivity)
          nlinarith [mul_nonneg hG0 hz2, mul_nonneg hR2 hz2]
  have hβn : (0 : ℝ) ≤ β z ^ n := pow_nonneg (by linarith [hβ1 z]) n
  constructor
  · refine (hDen z).trans (le_trans ?_ hmain)
    have : (1 : ℝ) ≤ ‖c‖ + n + 1 := by linarith [norm_nonneg c, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact le_mul_of_one_le_left hβn this
  · refine (hNum z).trans (le_trans ?_ hmain)
    exact mul_le_mul_of_nonneg_right (by linarith) hβn

end FermatTheta

end Azurite.Fermat
