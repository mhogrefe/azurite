/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.Lattice
public import Azurite.Theory.Fermat.StripEnds
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# The sheets of the Fermat curve

`docs/schneider_beta_plan.md`, F5.  For the index `k = (r, s)` the differential of the first kind
is `sF (eα k) (eβ k)` on the strip (`eα = 2r/N − 1`, `eβ = 2s/N − 1`), with constants `Lc k`,
`Bc k`, `Bc' k` (`exists_strip_constants`) forming the `PeriodData` `PD N`.

On the sheet `g ∈ (ℤ/N)²`:

* `U g φ k = χ_k(g)·u_k(φ) + (1 − χ_k(0, g₂))·B_k` — the vector of integrals of the first kind;
  `dU g φ k = χ_k(g)·s_k(φ)` — its derivative (`hasDerivAt_U`); `continuousOn_U`.
* Gluing: **`U_left`**: `U g (iy) = U (g + (1,0)) (−iy)`;
  **`U_right`**: `U g (π/2 + iy) − U (g − (0,1)) (π/2 − iy) = cj g` (`y ≥ 0`);
  `dU_left`, `dU_right`: the derivatives change sign.
* Ends: `Lp g`, `Lm g`; `norm_U_sub_Lp_le`, `norm_U_sub_Lm_le` (exponential convergence);
  **`Lp_sub`**: `Lp g − U g (π/2) = Dv g`.
-/

namespace Azurite.Fermat

open Complex Set Filter
open scoped Real Topology

variable {N : ℕ} [NeZero N]

/-- The exponent of `sin`. -/
noncomputable def eα (k : Idx N) : ℝ := 2 * ea k - 1

/-- The exponent of `cos`. -/
noncomputable def eβ (k : Idx N) : ℝ := 2 * eb k - 1

/-- The uniform bound `1 − 1/N` for the singularities at the corners. -/
noncomputable def κN (N : ℕ) : ℝ := 1 - 1 / N

theorem natCast_pos' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)

theorem one_le_natCast' : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)

theorem κN_nonneg : 0 ≤ κN N := by
  have h := one_le_natCast' (N := N)
  have : 1 / (N : ℝ) ≤ 1 := by
    rw [div_le_one (natCast_pos' (N := N))]
    exact h
  unfold κN
  linarith

theorem κN_lt_one : κN N < 1 := by
  have : 0 < 1 / (N : ℝ) := by
    have := natCast_pos' (N := N)
    positivity
  unfold κN
  linarith

theorem inv_le_ea (k : Idx N) : 1 / (N : ℝ) ≤ ea k := by
  have hN := natCast_pos' (N := N)
  have h : (1 : ℝ) ≤ k.1.1.val := by exact_mod_cast k.2.1
  unfold ea
  gcongr

theorem inv_le_eb (k : Idx N) : 1 / (N : ℝ) ≤ eb k := by
  have hN := natCast_pos' (N := N)
  have h : (1 : ℝ) ≤ k.1.2.val := by exact_mod_cast k.2.2.1
  unfold eb
  gcongr

theorem ea_add_eb_le (k : Idx N) : ea k + eb k ≤ 1 - 1 / (N : ℝ) := by
  have hN := natCast_pos' (N := N)
  have h : (k.1.1.val : ℝ) + k.1.2.val ≤ N - 1 := by
    have := k.2.2.2
    have h2 : k.1.1.val + k.1.2.val + 1 ≤ N := this
    have h3 : ((k.1.1.val + k.1.2.val + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast h2
    push_cast at h3
    linarith
  unfold ea eb
  rw [← add_div, one_sub_div hN.ne']
  gcongr

theorem neg_κN_le_eα (k : Idx N) : -κN N ≤ eα k := by
  have := inv_le_ea k
  have hN : 0 < 1 / (N : ℝ) := by
    have := natCast_pos' (N := N)
    positivity
  unfold κN eα
  linarith

theorem neg_κN_le_eβ (k : Idx N) : -κN N ≤ eβ k := by
  have := inv_le_eb k
  have hN : 0 < 1 / (N : ℝ) := by
    have := natCast_pos' (N := N)
    positivity
  unfold κN eβ
  linarith

theorem eα_le_one (k : Idx N) : eα k ≤ 1 := by
  have := ea_add_eb_lt_one k
  have := eb_pos k
  unfold eα
  linarith

theorem eβ_le_one (k : Idx N) : eβ k ≤ 1 := by
  have := ea_add_eb_lt_one k
  have := ea_pos k
  unfold eβ
  linarith

theorem eα_add_eβ_le (k : Idx N) : eα k + eβ k ≤ -(2 / (N : ℝ)) := by
  have := ea_add_eb_le k
  have h2 : 2 / (N : ℝ) = 2 * (1 / N) := by ring
  unfold eα eβ
  linarith

theorem eα_add_eβ_neg (k : Idx N) : eα k + eβ k < 0 := by
  have hN : 0 < 2 / (N : ℝ) := by
    have := natCast_pos' (N := N)
    positivity
  linarith [eα_add_eβ_le k]

/-- The constant of the exponential convergence at the ends. -/
noncomputable def Kend (N : ℕ) : ℝ := 32 * (π / 2 + N / 2)

theorem Kend_pos : 0 < Kend N := by
  have := natCast_pos' (N := N)
  have := Real.pi_pos
  unfold Kend
  positivity

theorem exists_consts (k : Idx N) :
    ∃ (L : ℂ) (B B' : ℝ), 0 < B ∧ uF (eα k) (eβ k) (vl (π / 2) 0) = B ∧
      L - B = -(cexp (-(π * I * eb k)) * B') ∧
      B' * Real.sin (π * (ea k + eb k)) = B * Real.sin (π * ea k) ∧
      (∀ t ∈ Icc (0 : ℝ) (π / 2), ∀ y : ℝ, 1 ≤ y →
        ‖uF (eα k) (eβ k) (vl t y) - L‖ ≤ Kend N * Real.exp (-(2 / (N : ℝ)) * y)) ∧
      (∀ t ∈ Icc (0 : ℝ) (π / 2), ∀ y : ℝ, y ≤ -1 →
        ‖uF (eα k) (eβ k) (vl t y) - (starRingEnd ℂ) L‖
          ≤ Kend N * Real.exp (-(2 / (N : ℝ)) * |y|)) := by
  obtain ⟨L, B, B', h1, h2, h3, h4, h5, h6⟩ := exists_strip_constants κN_nonneg κN_lt_one
    (neg_κN_le_eα k) (neg_κN_le_eβ k) (eα_le_one k) (eβ_le_one k) (eα_add_eβ_neg k)
  have ea' : (eα k + 1) / 2 = ea k := by unfold eα; ring
  have eb' : (eβ k + 1) / 2 = eb k := by unfold eβ; ring
  rw [ea', eb'] at h4
  rw [eb'] at h3
  have hN := natCast_pos' (N := N)
  have hπ := Real.pi_pos
  have hneg := eα_add_eβ_neg k
  have hle := eα_add_eβ_le k
  have hK : 32 * (π / 2 + 1 / (-(eα k + eβ k))) ≤ Kend N := by
    have : 1 / (-(eα k + eβ k)) ≤ N / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      have : 2 / (N : ℝ) * N = 2 := by field_simp
      nlinarith
    unfold Kend
    linarith
  have hK0 : 0 ≤ 32 * (π / 2 + 1 / (-(eα k + eβ k))) := by
    have : 0 < 1 / (-(eα k + eβ k)) := by
      have : 0 < -(eα k + eβ k) := by linarith
      positivity
    positivity
  have hexp : ∀ y : ℝ, 0 ≤ y →
      32 * (π / 2 + 1 / (-(eα k + eβ k))) * Real.exp ((eα k + eβ k) * y)
        ≤ Kend N * Real.exp (-(2 / (N : ℝ)) * y) := fun y hy =>
    mul_le_mul hK (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle hy))
      (Real.exp_pos _).le Kend_pos.le
  exact ⟨L, B, B', h1, h2, h3, h4,
    fun t ht y hy => (h5 t ht y hy).trans (hexp y (by linarith)),
    fun t ht y hy => (h6 t ht y hy).trans (hexp |y| (abs_nonneg y))⟩

/-- The limit of the `k`-th integral at the upper end. -/
noncomputable def Lc (k : Idx N) : ℂ := (exists_consts k).choose

/-- `B(a, b)`. -/
noncomputable def Bc (k : Idx N) : ℝ := (exists_consts k).choose_spec.choose

/-- `B(b, 1 − a − b)`. -/
noncomputable def Bc' (k : Idx N) : ℝ := (exists_consts k).choose_spec.choose_spec.choose

theorem consts_spec (k : Idx N) :
    0 < Bc k ∧ uF (eα k) (eβ k) (vl (π / 2) 0) = Bc k ∧
      Lc k - Bc k = -(cexp (-(π * I * eb k)) * Bc' k) ∧
      Bc' k * Real.sin (π * (ea k + eb k)) = Bc k * Real.sin (π * ea k) ∧
      (∀ t ∈ Icc (0 : ℝ) (π / 2), ∀ y : ℝ, 1 ≤ y →
        ‖uF (eα k) (eβ k) (vl t y) - Lc k‖ ≤ Kend N * Real.exp (-(2 / (N : ℝ)) * y)) ∧
      (∀ t ∈ Icc (0 : ℝ) (π / 2), ∀ y : ℝ, y ≤ -1 →
        ‖uF (eα k) (eβ k) (vl t y) - (starRingEnd ℂ) (Lc k)‖
          ≤ Kend N * Real.exp (-(2 / (N : ℝ)) * |y|)) :=
  (exists_consts k).choose_spec.choose_spec.choose_spec

variable (N) in
/-- The Beta values of the Fermat curve. -/
noncomputable def PD : PeriodData N :=
  ⟨Bc, Bc', fun k => (consts_spec k).1, fun k => (consts_spec k).2.2.2.1⟩

/-! ### The integrals on the sheets -/

/-- The integrals of the first kind on the sheet `g`. -/
noncomputable def U (g : Grp N) (φ : ℂ) : Idx N → ℂ :=
  fun k => chi k g * uF (eα k) (eβ k) φ + (1 - chi k (0, g.2)) * Bc k

/-- The differentials of the first kind on the sheet `g`. -/
noncomputable def dU (g : Grp N) (φ : ℂ) : Idx N → ℂ :=
  fun k => chi k g * sF (eα k) (eβ k) φ

theorem hasDerivAt_U (g : Grp N) {φ : ℂ} (hφ : φ ∈ Sdom) : HasDerivAt (U g) (dU g φ) φ :=
  hasDerivAt_pi.mpr fun k =>
    ((hasDerivAt_uF (eα k) (eβ k) hφ).const_mul (chi k g)).add_const _

theorem continuousOn_U (g : Grp N) : ContinuousOn (U g) cS :=
  continuousOn_pi.mpr fun k =>
    (continuousOn_const.mul (continuousOn_uF κN_nonneg κN_lt_one (neg_κN_le_eα k)
      (neg_κN_le_eβ k) (eα_le_one k) (eβ_le_one k))).add continuousOn_const

theorem norm_psi (t : ZMod N) : ‖psi t‖ = 1 := by
  rw [psi_eq]
  convert Complex.norm_exp_ofReal_mul_I (2 * π * ((t.val : ℝ) / N)) using 2
  push_cast
  ring

theorem norm_chi (k : Idx N) (g : Grp N) : ‖chi k g‖ = 1 := norm_psi _

theorem psi_fst_mul (k : Idx N) : psi k.1.1 * -cexp (-(π * I * eα k)) = 1 := by
  rw [psi_fst, ← Complex.exp_natCast_mul]
  have hm : cexp (-(π * I)) = -1 := by
    rw [Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have : -cexp (-(π * I * eα k)) = cexp (-(2 * (π * I * ea k))) := by
    rw [show -(2 * ((π : ℂ) * I * ea k)) = -(π * I * eα k) + -(π * I) by
      unfold eα; push_cast; ring, Complex.exp_add, hm]
    ring
  rw [this, ← Complex.exp_add]
  simp

theorem psi_neg_snd_mul (k : Idx N) : psi (-k.1.2) * -cexp (π * I * eβ k) = 1 := by
  rw [psi_neg, psi_conj, psi_snd, ← Complex.exp_natCast_mul, ← Complex.exp_neg]
  have : -cexp (π * I * eβ k) = cexp (2 * (π * I * eb k)) := by
    rw [show 2 * ((π : ℂ) * I * eb k) = π * I * eβ k + π * I by
      unfold eβ; push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [this, ← Complex.exp_add]
  simp

theorem chi_add_one_zero (k : Idx N) (g : Grp N) :
    chi k (g + (1, 0)) = chi k g * psi k.1.1 := by
  rw [chi_add]
  congr 1
  simp [chi]

theorem chi_sub_zero_one (k : Idx N) (g : Grp N) :
    chi k (g - (0, 1)) = chi k g * psi (-k.1.2) := by
  rw [sub_eq_add_neg, chi_add]
  congr 1
  simp [chi]

theorem chi_zero_snd (k : Idx N) (j : ZMod N) : chi k (0, j) = psi (k.1.2 * j) := by
  simp [chi]

/-- **Gluing across the left cut.** -/
theorem U_left (g : Grp N) {y : ℝ} (hy : 0 ≤ y) : U g (vl 0 y) = U (g + (1, 0)) (vl 0 (-y)) := by
  funext k
  have h := uF_left_reflect κN_nonneg κN_lt_one (neg_κN_le_eα k) (neg_κN_le_eβ k)
    (eα_le_one k) (eβ_le_one k) hy
  have h2 := psi_fst_mul k
  simp only [U, chi_add_one_zero, Prod.snd_add, add_zero, h]
  linear_combination (-(chi k g) * uF (eα k) (eβ k) (vl 0 y)) * h2

/-- **Gluing across the right cut.** -/
theorem U_right (g : Grp N) {y : ℝ} (hy : 0 ≤ y) :
    U g (vl (π / 2) y) - U (g - (0, 1)) (vl (π / 2) (-y)) = (PD N).cj g := by
  funext k
  have h := uF_right_reflect κN_nonneg κN_lt_one (neg_κN_le_eα k) (neg_κN_le_eβ k)
    (eα_le_one k) (eβ_le_one k) hy
  have h2 := psi_neg_snd_mul k
  have hB := (consts_spec k).2.1
  rw [hB] at h
  have h3 : chi k (0, g.2 - 1) = chi k (0, g.2) * psi (-k.1.2) := by
    rw [chi_zero_snd, chi_zero_snd, ← psi_add]
    congr 1
    ring
  have h4 : uF (eα k) (eβ k) (vl (π / 2) (-y))
      = Bc k + -cexp (π * I * eβ k) * (uF (eα k) (eβ k) (vl (π / 2) y) - Bc k) := by
    linear_combination h
  simp only [Pi.sub_apply, U, PeriodData.cj, PD, chi_sub_zero_one, Prod.snd_sub, h3, h4]
  linear_combination
    (-(chi k g) * (uF (eα k) (eβ k) (vl (π / 2) y) - Bc k)) * h2

theorem dU_left (g : Grp N) {y : ℝ} (hy : 0 < y) :
    dU (g + (1, 0)) (vl 0 (-y)) = -dU g (vl 0 y) := by
  funext k
  have h2 := psi_fst_mul k
  simp only [dU, chi_add_one_zero, sF_left_reflect _ _ hy, Pi.neg_apply]
  linear_combination (-(chi k g) * sF (eα k) (eβ k) (vl 0 y)) * h2

theorem dU_right (g : Grp N) {y : ℝ} (hy : 0 < y) :
    dU (g - (0, 1)) (vl (π / 2) (-y)) = -dU g (vl (π / 2) y) := by
  funext k
  have h2 := psi_neg_snd_mul k
  simp only [dU, chi_sub_zero_one, sF_right_reflect _ _ hy, Pi.neg_apply]
  linear_combination (-(chi k g) * sF (eα k) (eβ k) (vl (π / 2) y)) * h2

/-! ### The ends -/

/-- The value at the upper end of the sheet `g`. -/
noncomputable def Lp (g : Grp N) : Idx N → ℂ :=
  fun k => chi k g * Lc k + (1 - chi k (0, g.2)) * Bc k

/-- The value at the lower end of the sheet `g`. -/
noncomputable def Lm (g : Grp N) : Idx N → ℂ :=
  fun k => chi k g * (starRingEnd ℂ) (Lc k) + (1 - chi k (0, g.2)) * Bc k

theorem norm_U_sub_Lp_le (g : Grp N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (π / 2)) {y : ℝ}
    (hy : 1 ≤ y) : ‖U g (vl t y) - Lp g‖ ≤ Kend N * Real.exp (-(2 / (N : ℝ)) * y) := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg Kend_pos.le (Real.exp_pos _).le)]
  intro k
  have h := (consts_spec k).2.2.2.2.1 t ht y hy
  have e : (U g (vl t y) - Lp g) k = chi k g * (uF (eα k) (eβ k) (vl t y) - Lc k) := by
    simp only [Pi.sub_apply, U, Lp]
    ring
  rw [e, norm_mul, norm_chi, one_mul]
  exact h

theorem norm_U_sub_Lm_le (g : Grp N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (π / 2)) {y : ℝ}
    (hy : y ≤ -1) : ‖U g (vl t y) - Lm g‖ ≤ Kend N * Real.exp (-(2 / (N : ℝ)) * |y|) := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg Kend_pos.le (Real.exp_pos _).le)]
  intro k
  have h := (consts_spec k).2.2.2.2.2 t ht y hy
  have e : (U g (vl t y) - Lm g) k
      = chi k g * (uF (eα k) (eβ k) (vl t y) - (starRingEnd ℂ) (Lc k)) := by
    simp only [Pi.sub_apply, U, Lm]
    ring
  rw [e, norm_mul, norm_chi, one_mul]
  exact h

/-- **The increment along the right boundary line.** -/
theorem Lp_sub (g : Grp N) : Lp g - U g (vl (π / 2) 0) = (PD N).Dv g := by
  funext k
  have h1 := (consts_spec k).2.1
  have h2 := (consts_spec k).2.2.1
  simp only [Pi.sub_apply, Lp, U, PeriodData.Dv, PD, h1]
  linear_combination (chi k g) * h2

end Azurite.Fermat
