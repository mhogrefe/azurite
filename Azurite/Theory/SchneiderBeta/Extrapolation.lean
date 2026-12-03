/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.SchneiderBeta.Directional
public import Azurite.Theory.Chudnovsky.Schwarz

@[expose] public section

/-!
# The extrapolation step in several variables

`docs/schneider_beta_plan.md`, part T.  An entire function `F` on `E` that vanishes to order `s`
at the `m^p` points `Σ g_l·ϖ_l`, `g_l < m`, of a grid spanned by `p` vectors has small
derivatives of order `s` at these points.  No Schwarz lemma in several variables is needed: a
derivative of order `s` along the grid directions has one direction `ϖ_k` occurring `c ≥ s/p`
times; taking the other derivatives first, the restriction to the line through the point in the
direction `ϖ_k` is a function of one variable with `m` zeros of order `c`.

* `exists_count_ge`: the direction occurring most often.
* `norm_iteratedDeriv_le_of_zeros`: the one-variable estimate at the zeros `0, …, m − 1`.
* **`extrapolate`**: the estimate, as a bound for the `p`-th power.
-/

namespace Azurite.SchneiderBeta

open scoped ContDiff Topology
open Filter Metric Azurite.Chudnovsky

/-! ### Words -/

theorem sum_count_eq_length {p : ℕ} (u : List (Fin p)) : ∑ k, u.count k = u.length := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.count_cons, List.length_cons, Finset.sum_add_distrib, ih]
    simp

theorem exists_count_ge {p : ℕ} [NeZero p] (u : List (Fin p)) :
    ∃ k, u.length ≤ p * u.count k := by
  by_contra hcon
  push Not at hcon
  have h1 : ∑ k : Fin p, p * u.count k < ∑ _k : Fin p, u.length :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => hcon k
  rw [← Finset.mul_sum, sum_count_eq_length, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at h1
  exact lt_irrefl _ h1

/-! ### One variable -/

/-- **The one-variable estimate**: zeros of order `c` at `0, …, m − 1`. -/
theorem norm_iteratedDeriv_le_of_zeros {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) {m c : ℕ}
    {R M : ℝ} (hm : 0 < m) (hR : 3 * (m : ℝ) ≤ R)
    (hz : ∀ j < m, ∀ i < c, iteratedDeriv i φ (j : ℂ) = 0)
    (hM : ∀ y : ℂ, ‖y‖ = R → ‖φ y‖ ≤ M) {j0 : ℕ} (hj0 : j0 < m) :
    ‖iteratedDeriv c φ (j0 : ℂ)‖ ≤ c.factorial * 2 ^ c * ((3 * m / R) ^ (m * c) * M) := by
  classical
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hRpos : 0 < R := by linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (R : ℂ) (by simp [abs_of_pos hRpos]))
  set Z : Finset ℂ := (Finset.range m).image fun j : ℕ => (j : ℂ) with hZdef
  have hZcard : Z.card = m := by
    rw [hZdef, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hsph : ∀ z ∈ sphere (j0 : ℂ) (1 / 2), ‖φ z‖ ≤ (3 * m / R) ^ (m * c) * M := by
    intro z hzs
    have hzd : ‖z - j0‖ = 1 / 2 := by simpa [dist_eq_norm] using hzs
    have hj0' : (j0 : ℝ) + 1 ≤ m := by exact_mod_cast hj0
    have hznorm : ‖z‖ ≤ m := by
      have : z = (z - j0) + j0 := by ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [hzd, Complex.norm_natCast]
      linarith
    have key := norm_le_of_zeros_finset (U := ball (0 : ℂ) R) (V := Set.univ) isBounded_ball
      isOpen_univ (Set.subset_univ _) hφ.differentiableOn Z c (fun _ _ => Set.mem_univ _)
      (fun b hb => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
          (hφ.analyticAt _)).mpr fun i hi => hz j (Finset.mem_range.mp hj) i hi)
      (M := M) (d := R - m) (by linarith)
      (fun w hw => by
        rw [frontier_ball _ hRpos.ne', mem_sphere_zero_iff_norm] at hw
        exact hM w hw)
      (fun w hw b hb => by
        rw [frontier_ball _ hRpos.ne', mem_sphere_zero_iff_norm] at hw
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        have hj' : (j : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.mp hj).le
        have := norm_sub_norm_le w (j : ℂ)
        rw [hw, Complex.norm_natCast] at this
        linarith)
      (z := z) (by
        rw [closure_ball _ hRpos.ne', mem_closedBall_zero_iff]
        linarith)
    have hprod : ∏ b ∈ Z, ‖z - b‖ ≤ (m : ℝ) ^ m := by
      have hconst : ∏ _b ∈ Z, (m : ℝ) = (m : ℝ) ^ m := by rw [Finset.prod_const, hZcard]
      rw [← hconst]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun b hb => ?_
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      have hj' : (j : ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.mp hj
      have : z - (j : ℂ) = (z - j0) + ((j0 : ℂ) - j) := by ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      have h2 : ‖(j0 : ℂ) - j‖ ≤ m - 1 := by
        have : ((j0 : ℂ) - j) = (((j0 : ℝ) - j : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
        have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        have h0' : (0 : ℝ) ≤ j0 := Nat.cast_nonneg j0
        constructor <;> linarith
      rw [hzd]
      linarith
    rw [hZcard] at key
    have hd : 0 < R - m := by linarith
    have h1 : ‖φ z‖ * (R - m) ^ (c * m) ≤ ((m : ℝ) ^ m) ^ c * M :=
      key.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _) hprod _) hM0)
    have h2 : ‖φ z‖ ≤ ((m : ℝ) ^ m) ^ c * M / (R - m) ^ (c * m) := by
      rw [le_div_iff₀ (pow_pos hd _)]
      exact h1
    refine h2.trans ?_
    rw [← pow_mul, mul_comm m c, mul_div_right_comm, ← div_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) hM0
    rw [div_le_div_iff₀ hd hRpos]
    nlinarith
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le c
    (by norm_num : (0 : ℝ) < 1 / 2) hφ.diffContOnCl hsph
  refine hC.trans (le_of_eq ?_)
  rw [one_div, inv_pow, div_inv_eq_mul]
  ring

/-! ### The grid -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {p : ℕ}

/-- The grid point `Σ g_l·ϖ_l`. -/
noncomputable def gridPt (per : Fin p → E) (g : Fin p → ℕ) : E := ∑ l, (g l : ℂ) • per l

theorem gridPt_update (per : Fin p → E) (g : Fin p → ℕ) (k : Fin p) (j : ℕ) :
    gridPt per (Function.update g k j)
      = gridPt per (Function.update g k 0) + (j : ℂ) • per k := by
  have h : ∀ j : ℕ, gridPt per (Function.update g k j)
      = (j : ℂ) • per k + ∑ l ∈ Finset.univ.erase k, (g l : ℂ) • per l := by
    intro j
    rw [gridPt, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [h j, h 0]
  simp [add_comm]

theorem norm_gridPt_le (per : Fin p → E) {V : ℝ} (hV : ∀ l, ‖per l‖ ≤ V) {g : Fin p → ℕ} {m : ℕ}
    (hg : ∀ l, g l ≤ m) : ‖gridPt per g‖ ≤ p * m * V := by
  calc ‖gridPt per g‖ ≤ ∑ l, ‖(g l : ℂ) • per l‖ := norm_sum_le _ _
    _ ≤ ∑ _l : Fin p, (m : ℝ) * V := Finset.sum_le_sum fun l _ => by
        rw [norm_smul, Complex.norm_natCast]
        exact mul_le_mul (by exact_mod_cast hg l) (hV l) (norm_nonneg _) (Nat.cast_nonneg _)
    _ = p * m * V := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **The extrapolation step.** -/
theorem extrapolate [NeZero p] (per : Fin p → E) {F : E → ℂ} (hF : ∀ z, ContDiffAt ℂ ω F z)
    {m s : ℕ} (hm : 0 < m) (hs : 0 < s)
    (hvan : ∀ g : Fin p → ℕ, (∀ l, g l < m) → ∀ u : List (Fin p), u.length < s →
      ddw (u.map per) F (gridPt per g) = 0)
    {V R M : ℝ} (hV : ∀ l, ‖per l‖ ≤ V) (hR : 3 * (m : ℝ) ≤ R)
    (hM : ∀ z, ‖z‖ ≤ (p * m + R + 1) * V → ‖F z‖ ≤ M)
    {g : Fin p → ℕ} (hg : ∀ l, g l < m) {u : List (Fin p)} (hu : u.length = s) :
    ‖ddw (u.map per) F (gridPt per g)‖ ^ p
      ≤ ((2 * (s : ℝ)) ^ s * M) ^ p * (3 * m / R) ^ (m * s) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hRpos : 0 < R := by linarith
  have hV0 : 0 ≤ V := (norm_nonneg _).trans (hV 0)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by rw [norm_zero]; positivity))
  obtain ⟨k, hk⟩ := exists_count_ge u
  set c := u.count k with hc
  set u' := u.filter (fun x => !(x == k)) with hu'
  have hperm : (u' ++ List.replicate c k).Perm u := by
    have h1 := List.filter_append_perm (fun x => x == k) u
    rw [List.filter_beq] at h1
    exact List.perm_append_comm.trans h1
  have hlen : u'.length + c = s := by
    have := hperm.length_eq
    rw [List.length_append, List.length_replicate, hu] at this
    exact this
  set H := ddw (u'.map per) F with hH
  have hHan : ∀ z, ContDiffAt ℂ ω H z := fun z => contDiffAt_ddw _ (hF z)
  set t0 := gridPt per (Function.update g k 0) with ht0
  have hline : ∀ (i j : ℕ), ddw ((u' ++ List.replicate i k).map per) F
      (gridPt per (Function.update g k j))
        = iteratedDeriv i (fun y : ℂ => H (t0 + y • per k)) (j : ℂ) := by
    intro i j
    rw [iteratedDeriv_line i hHan, List.map_append, ddw_append, List.map_replicate,
      gridPt_update]
  -- the derivative as a derivative on the line
  have hmain : ddw (u.map per) F (gridPt per g)
      = iteratedDeriv c (fun y : ℂ => H (t0 + y • per k)) ((g k : ℕ) : ℂ) := by
    rw [← hline c (g k), Function.update_eq_self]
    exact ddw_perm (hperm.map per).symm (hF _)
  have ht0n : ‖t0‖ ≤ p * m * V :=
    norm_gridPt_le per hV fun l => by
      by_cases hl : l = k
      · subst hl; simp
      · rw [Function.update_of_ne hl]; exact (hg l).le
  -- the size on the circle
  have hsize : ∀ y : ℂ, ‖y‖ = R → ‖H (t0 + y • per k)‖ ≤ (s : ℝ) ^ u'.length * M := by
    intro y hy
    have hsp : (0 : ℝ) < 1 / s := by positivity
    have := norm_ddw_le (u'.map per) hF (z := t0 + y • per k) (ρ := 1 / s) (V := V) (M := M)
      hsp (fun v hv => by
        obtain ⟨l, _, rfl⟩ := List.mem_map.mp hv
        exact hV l)
      (fun z' hz' => hM z' (by
        rw [List.length_map] at hz'
        have h1 : ((u'.length : ℕ) : ℝ) ≤ s := by exact_mod_cast (by omega : u'.length ≤ s)
        have h2 : (u'.length : ℝ) * (1 / s * V) ≤ V := by
          rw [← mul_assoc, mul_one_div]
          exact mul_le_of_le_one_left hV0 ((div_le_one (by linarith)).mpr h1)
        have h3 : ‖t0 + y • per k‖ ≤ p * m * V + R * V := by
          refine (norm_add_le _ _).trans (add_le_add ht0n ?_)
          rw [norm_smul, hy]
          exact mul_le_mul_of_nonneg_left (hV k) hRpos.le
        have h4 : ‖z'‖ ≤ ‖z' - (t0 + y • per k)‖ + ‖t0 + y • per k‖ := by
          have := norm_add_le (z' - (t0 + y • per k)) (t0 + y • per k)
          rwa [sub_add_cancel] at this
        nlinarith))
    rw [List.length_map, one_div, inv_pow, div_inv_eq_mul, mul_comm] at this
    exact this
  have hbound := norm_iteratedDeriv_le_of_zeros
    (φ := fun y : ℂ => H (t0 + y • per k)) (fun y => (hasDerivAt_line (hHan _)).differentiableAt)
    (c := c) hm hR
    (fun j hj i hi => by
      rw [← hline i j]
      exact hvan _ (fun l => by
        by_cases hl : l = k
        · subst hl; simpa using hj
        · rw [Function.update_of_ne hl]; exact hg l) _ (by
        rw [List.length_append, List.length_replicate]; omega))
    hsize (hg k)
  rw [← hmain] at hbound
  -- arithmetic
  have hq0 : 0 ≤ 3 * (m : ℝ) / R := by positivity
  have hq1 : 3 * (m : ℝ) / R ≤ 1 := (div_le_one hRpos).mpr hR
  have hfac : (c.factorial : ℝ) * 2 ^ c * (s : ℝ) ^ u'.length ≤ (2 * (s : ℝ)) ^ s := by
    have h1 : (c.factorial : ℝ) ≤ (s : ℝ) ^ c := by
      have : c.factorial ≤ s ^ c :=
        (Nat.factorial_le_pow c).trans (Nat.pow_le_pow_left (by omega) c)
      exact_mod_cast this
    have h2 : (2 : ℝ) ^ c ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) (by omega)
    calc (c.factorial : ℝ) * 2 ^ c * (s : ℝ) ^ u'.length
        ≤ (s : ℝ) ^ c * 2 ^ s * (s : ℝ) ^ u'.length := by gcongr
      _ = (2 * (s : ℝ)) ^ s := by
        have h3 : (s : ℝ) ^ s = (s : ℝ) ^ c * (s : ℝ) ^ u'.length := by
          rw [← pow_add]
          congr 1
          omega
        rw [mul_pow, h3]
        ring
  have hX : ‖ddw (u.map per) F (gridPt per g)‖
      ≤ (2 * (s : ℝ)) ^ s * M * (3 * m / R) ^ (m * c) := by
    refine hbound.trans ?_
    calc (c.factorial : ℝ) * 2 ^ c * ((3 * m / R) ^ (m * c) * ((s : ℝ) ^ u'.length * M))
        = (c.factorial * 2 ^ c * (s : ℝ) ^ u'.length) * (M * (3 * m / R) ^ (m * c)) := by ring
      _ ≤ (2 * (s : ℝ)) ^ s * (M * (3 * m / R) ^ (m * c)) :=
        mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = (2 * (s : ℝ)) ^ s * M * (3 * m / R) ^ (m * c) := by ring
  calc ‖ddw (u.map per) F (gridPt per g)‖ ^ p
      ≤ ((2 * (s : ℝ)) ^ s * M * (3 * m / R) ^ (m * c)) ^ p :=
        pow_le_pow_left₀ (norm_nonneg _) hX p
    _ = ((2 * (s : ℝ)) ^ s * M) ^ p * (3 * m / R) ^ (m * c * p) := by
        rw [mul_pow, ← pow_mul]
    _ ≤ ((2 * (s : ℝ)) ^ s * M) ^ p * (3 * m / R) ^ (m * s) := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1 ?_) (by positivity)
        rw [mul_assoc]
        exact Nat.mul_le_mul_left m (by rw [mul_comm, ← hu]; exact hk)

end Azurite.SchneiderBeta
