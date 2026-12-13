/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section13Erfc

@[expose] public section

/-!
# §7.13: the phase of `erfc v − c` on the right edge of the counting square

On the right edge `u = X + iy`, `0 ≤ y ≤ X`, of the square in `u = e^{−iπ/4} v`, with
`X² = 2πN − 5π/4`, we have `e^{−v²}/v = −e^{2Xy} e^{iy²} ū/|u|²`. Write `Q = erfc v/c`.
- **Near `y = 0`** (`y ≤ y_s = (ln X)/X`): `ℜQ < 0`, so the phase is `π + ph(1 − Q)`.
- **Beyond** (`y ≥ y_s`): `|erfc v| ≥ 8`, and the phase follows `e^{−v²}/v`.

The two phases agree at `y_s` (`HasPhase.eq`).
-/

open Complex Filter Topology Set
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-- The hypotheses on the side `X` of the counting square. -/
structure SquareSide (X : ℝ) (N : ℕ) : Prop where
  big : 64 ≤ X
  eta : ∀ v : ℂ, v ≠ 0 → |arg v| ≤ π / 2 → X ≤ ‖v‖ → ‖erfcEta v‖ ≤ 1 / 8
  side : X ^ 2 = 2 * π * N - 5 * π / 4

namespace SquareSide

variable {X : ℝ} {N : ℕ} (hS : SquareSide X N)
include hS

theorem pos : 0 < X := by linarith [hS.big]

theorem ys_le : Real.log X / X ≤ X := by
  have h := hS.big
  rw [div_le_iff₀ (by linarith)]
  nlinarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < X)]

theorem ys_nonneg : 0 ≤ Real.log X / X :=
  div_nonneg (Real.log_nonneg (by linarith [hS.big])) hS.pos.le

theorem ys_sq_le : (Real.log X / X) ^ 2 ≤ 1 / 16 := by
  have h := log_div_sq_le (X := X) (by linarith [hS.big])
  have : 4 / X ≤ 1 / 16 := by rw [div_le_div_iff₀ hS.pos (by norm_num)]; linarith [hS.big]
  linarith

theorem ys_div_le : Real.log X / X / X ≤ 1 / 8 := by
  have h1 := hS.ys_sq_le
  have h0 := hS.ys_nonneg
  have hys : Real.log X / X ≤ 1 / 4 := by nlinarith
  rw [div_le_iff₀ hS.pos]
  nlinarith [hS.big]

end SquareSide

/-! ### The right edge -/

theorem norm_right_ge {X y : ℝ} : X ≤ ‖(X : ℂ) + y * I‖ := by
  have := re_le_norm ((X : ℂ) + y * I)
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
    add_zero] at this
  exact this

theorem norm_right_le {X y : ℝ} (hy : y ∈ Icc 0 X) : ‖(X : ℂ) + y * I‖ ≤ 2 * X := by
  calc ‖(X : ℂ) + y * I‖ ≤ ‖(X : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
    _ = X + y := by simp [abs_of_nonneg (hy.1.trans hy.2), abs_of_nonneg hy.1]
    _ ≤ 2 * X := by linarith [hy.2]

theorem ω8_mul_re (u : ℂ) : (ω8 * u).re = √2 / 2 * (u.re - u.im) := by
  rw [ω8_eq]; simp [mul_re]; ring

theorem abs_arg_ω8_right {X y : ℝ} (hy : y ∈ Icc 0 X) : |arg (ω8 * ((X : ℂ) + y * I))| ≤ π / 2 :=
  abs_arg_le_pi_div_two_iff.2 (by
    rw [ω8_mul_re]
    have : ((X : ℂ) + y * I).re - ((X : ℂ) + y * I).im = X - y := by simp
    rw [this]
    exact mul_nonneg (by positivity) (by linarith [hy.2]))

theorem right_ne_zero {X y : ℝ} (hX : 0 < X) : ω8 * ((X : ℂ) + y * I) ≠ 0 :=
  mul_ne_zero ω8_ne_zero fun h => by
    have := congrArg Complex.re h; simp at this; linarith

theorem right_mem_slitPlane {X y : ℝ} (hX : 0 < X) : (X : ℂ) + y * I ∈ slitPlane :=
  mem_slitPlane_of_re_pos (by simpa using hX)

/-- `e^{−v²} = −e^{2Xy} e^{iy²} ω` on the right edge, `X² = 2πN − 5π/4`. -/
theorem cexp_neg_sq_right {X y : ℝ} {N : ℕ} (hN : X ^ 2 = 2 * π * N - 5 * π / 4) :
    cexp (-(ω8 * ((X : ℂ) + y * I)) ^ 2) =
      -((Real.exp (2 * X * y) : ℝ) * cexp ((y ^ 2 : ℝ) * I) * ω8) := by
  have hX2 : ((X : ℂ)) ^ 2 = 2 * π * N - 5 * π / 4 := by exact_mod_cast hN
  have e : -(ω8 * ((X : ℂ) + y * I)) ^ 2 =
      ((2 * X * y : ℝ) : ℂ) + (y ^ 2 : ℝ) * I +
        ((5 * π / 4 : ℝ) * I + ((-(N : ℤ) : ℤ) : ℂ) * (2 * π * I)) := by
    rw [mul_pow, ω8_sq]
    push_cast
    linear_combination (-I) * hX2 + (-(2 * (X : ℂ) * y) - I * y ^ 2) * I_sq
  rw [e, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
    mul_one, ← ofReal_exp]
  have h5 : cexp (((5 * π / 4 : ℝ) : ℂ) * I) = -ω8 := by
    rw [ω8, show ((5 * π / 4 : ℝ) : ℂ) * I = π * I + ((π / 4 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [h5]
  ring

/-- `|ph z| ≤ (π/2)|ℑz|/|z|` for `ℜz > 0`. -/
theorem abs_arg_le_of_re_pos {z : ℂ} (hz : 0 < z.re) : |arg z| ≤ π / 2 * (|z.im| / ‖z‖) := by
  have hπ := Real.pi_pos
  have hlt : |arg z| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hz)
  have hsa : Real.sin |arg z| = |Real.sin (arg z)| := by
    rcases abs_cases (arg z) with ⟨e, h0⟩ | ⟨e, h0⟩
    · rw [e, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by
        rw [abs_lt] at hlt; linarith))]
    · rw [e, Real.sin_neg, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h0.le (by
        rw [abs_lt] at hlt; linarith))]
  have hj := Real.mul_le_sin (abs_nonneg (arg z)) hlt.le
  rw [hsa, sin_arg, abs_div, abs_norm] at hj
  rw [div_mul_eq_mul_div, div_le_iff₀ hπ] at hj
  linarith

theorem norm_cexp_neg_sq_right {X y : ℝ} {N : ℕ} (hN : X ^ 2 = 2 * π * N - 5 * π / 4) :
    ‖cexp (-(ω8 * ((X : ℂ) + y * I)) ^ 2)‖ = Real.exp (2 * X * y) := by
  rw [cexp_neg_sq_right hN, norm_neg, norm_mul, norm_mul, norm_ω8, mul_one,
    norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

theorem im_neg_sq_right (X y : ℝ) : (-(ω8 * ((X : ℂ) + y * I)) ^ 2).im = y ^ 2 - X ^ 2 := by
  rw [mul_pow, ω8_sq]; simp [sq]

variable {X : ℝ} {N : ℕ}

theorem SquareSide.eta_right (hS : SquareSide X N) {y : ℝ} (hy : y ∈ Icc 0 X) :
    ‖erfcEta (ω8 * ((X : ℂ) + y * I))‖ ≤ 1 / 8 :=
  hS.eta _ (right_ne_zero hS.pos) (abs_arg_ω8_right hy)
    (by rw [norm_mul, norm_ω8, one_mul]; exact norm_right_ge)

/-- Near the corner `y = 0` of the right edge: `ℜ(1 − erfc v/c) > 0`. -/
theorem right_regionI (hS : SquareSide X N) {c : ℝ} (hc : 0 < c) {y : ℝ} (hy0 : 0 ≤ y)
    (hys : y ≤ Real.log X / X) :
    0 < (1 - erfc (ω8 * ((X : ℂ) + y * I)) / c).re := by
  have hX := hS.pos
  set u : ℂ := (X : ℂ) + y * I with hu
  have hyX : y ∈ Icc 0 X := ⟨hy0, hys.trans hS.ys_le⟩
  have hv : ω8 * u ≠ 0 := right_ne_zero hX
  have hu0 : u ≠ 0 := fun h0 => hv (by rw [h0, mul_zero])
  have hη := hS.eta_right hyX
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have hcc : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  have hX0 : (X : ℂ) ≠ 0 := ofReal_ne_zero.2 hX.ne'
  have hnu : (0 : ℝ) < ‖u‖ := norm_pos_iff.2 hu0
  have hconj : u * conj u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_conj, normSq_eq_norm_sq]
  have hcu : conj u = X * (1 + (-(y / X) : ℝ) * I) := by
    rw [hu]; simp [map_add, Complex.conj_ofReal]; field_simp
  set a := cexp ((y ^ 2 : ℝ) * I) - 1
  set b : ℂ := (-(y / X) : ℝ) * I
  have key : 1 - erfc (ω8 * u) / c =
      1 + ((Real.exp (2 * X * y) * X / (c * √π * ‖u‖ ^ 2) : ℝ) : ℂ) *
        ((1 + a) * (1 + b) * (1 + erfcEta (ω8 * u))) := by
    rw [erfc_eq_eta hv, cexp_neg_sq_right hS.side]
    have h1a : 1 + a = cexp ((y ^ 2 : ℝ) * I) := by simp [a]
    rw [h1a, show (1 + b) = conj u / X by rw [hcu]; field_simp]
    have hn2 : ((‖u‖ : ℝ) : ℂ) ^ 2 = u * conj u := by rw [hconj]; push_cast; ring
    have hcu0 : conj u ≠ 0 := (map_ne_zero _).2 hu0
    have hω := ω8_ne_zero
    push_cast
    rw [hn2]
    field_simp
    ring
  rw [key, add_re, one_re, re_ofReal_mul]
  have hpos : 0 < ((1 + a) * (1 + b) * (1 + erfcEta (ω8 * u))).re := by
    refine re_prod_three_pos ?_ ?_ hη
    · have hy2 : |y ^ 2| ≤ 1 / 16 := by
        rw [abs_of_nonneg (sq_nonneg y)]
        have := hS.ys_sq_le
        nlinarith [hS.ys_nonneg]
      have := norm_exp_I_mul_sub_one_le (x := y ^ 2) (by linarith)
      simp only [a]
      linarith
    · simp only [b]
      rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (div_nonneg hy0 hX.le)]
      calc y / X ≤ Real.log X / X / X := by gcongr
        _ ≤ 1 / 8 := hS.ys_div_le
  have : 0 ≤ Real.exp (2 * X * y) * X / (c * √π * ‖u‖ ^ 2) := by positivity
  nlinarith

/-- Beyond `y_s` on the right edge: `|erfc v| ≥ 8`. -/
theorem right_regionII (hS : SquareSide X N) {y : ℝ} (hys : Real.log X / X ≤ y) (hyX : y ≤ X) :
    8 ≤ ‖erfc (ω8 * ((X : ℂ) + y * I))‖ := by
  have hX := hS.pos
  have hy0 : 0 ≤ y := hS.ys_nonneg.trans hys
  have hy : y ∈ Icc 0 X := ⟨hy0, hyX⟩
  have hv := right_ne_zero (X := X) (y := y) hX
  have hη := hS.eta_right hy
  have h1η : 7 / 8 ≤ ‖1 + erfcEta (ω8 * ((X : ℂ) + y * I))‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-erfcEta (ω8 * ((X : ℂ) + y * I)))
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have hE : X ^ 2 ≤ Real.exp (2 * X * y) := by
    have h1 : Real.exp (2 * X * (Real.log X / X)) = X ^ 2 := by
      rw [show 2 * X * (Real.log X / X) = 2 * Real.log X by field_simp, ← Real.log_rpow hX,
        Real.exp_log (by positivity)]
      norm_num
    rw [← h1]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hs : √π ≤ 2 := by
    nlinarith [Real.sq_sqrt Real.pi_pos.le, Real.pi_lt_four, Real.sqrt_nonneg π]
  have hs0 : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hnv : ‖ω8 * ((X : ℂ) + y * I)‖ ≤ 2 * X := by
    rw [norm_mul, norm_ω8, one_mul]; exact norm_right_le hy
  have hnv0 : 0 < ‖ω8 * ((X : ℂ) + y * I)‖ := norm_pos_iff.2 hv
  rw [erfc_eq_eta hv, norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hs0, norm_cexp_neg_sq_right hS.side]
  calc (8 : ℝ) ≤ X ^ 2 / (2 * (2 * X)) * (7 / 8) := by
        rw [show X ^ 2 / (2 * (2 * X)) = X / 4 by
          rw [div_eq_div_iff (by positivity) (by norm_num)]; ring]
        nlinarith [hS.big]
    _ ≤ Real.exp (2 * X * y) / (√π * ‖ω8 * ((X : ℂ) + y * I)‖) *
        ‖1 + erfcEta (ω8 * ((X : ℂ) + y * I))‖ := by
        gcongr

theorem SquareSide.ys_lt (hS : SquareSide X N) : Real.log X / X < X := by
  have h1 := hS.ys_sq_le
  have h0 := hS.ys_nonneg
  have : Real.log X / X ≤ 1 / 4 := by nlinarith
  linarith [hS.big]

/-- The phase of `erfc v` on the right edge beyond the corner:
`y² − X² − (π/4 + ph u) + ph(1 + η)`. -/
theorem hasPhase_erfc_right {X y : ℝ} (hX : 0 < X) :
    HasPhase (erfc (ω8 * ((X : ℂ) + y * I)))
      ((y ^ 2 - X ^ 2) + -(π / 4 + arg ((X : ℂ) + y * I)) +
        arg (1 + erfcEta (ω8 * ((X : ℂ) + y * I)))) := by
  have hv := right_ne_zero (X := X) (y := y) hX
  have e : erfc (ω8 * ((X : ℂ) + y * I)) = cexp (-(ω8 * ((X : ℂ) + y * I)) ^ 2) *
      (((√π : ℝ) : ℂ) * (ω8 * ((X : ℂ) + y * I)))⁻¹ * (1 + erfcEta (ω8 * ((X : ℂ) + y * I))) := by
    rw [erfc_eq_eta hv, div_eq_mul_inv]
  rw [e]
  refine ((((hasPhase_exp _).congr (im_neg_sq_right X y)).mul
    ((((hasPhase_ω8.mul (hasPhase_arg _)).mul_ofReal_pos
      (Real.sqrt_pos.2 Real.pi_pos))).inv)).mul (hasPhase_arg _))

theorem SquareSide.arg_one_add_eta_right (hS : SquareSide X N) {y : ℝ} (hy : y ∈ Icc 0 X) :
    0 < (1 + erfcEta (ω8 * ((X : ℂ) + y * I))).re ∧
      |arg (1 + erfcEta (ω8 * ((X : ℂ) + y * I)))| ≤ π / 14 := by
  have h := re_pos_abs_arg_one_add_le (hS.eta_right hy) (by norm_num)
  refine ⟨h.1, h.2.trans (le_of_eq (by ring))⟩

theorem SquareSide.arg_one_sub_right (hS : SquareSide X N) {c : ℝ} (hc : 0 < c) (hc2 : c ≤ 2)
    {y : ℝ} (hys : Real.log X / X ≤ y) (hyX : y ≤ X) :
    0 < (1 - c / erfc (ω8 * ((X : ℂ) + y * I))).re ∧
      |arg (1 - c / erfc (ω8 * ((X : ℂ) + y * I)))| ≤ π / 6 := by
  have h8 := right_regionII hS hys hyX
  have hw : ‖-(c / erfc (ω8 * ((X : ℂ) + y * I)))‖ ≤ 1 / 4 := by
    rw [norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
      div_le_iff₀ (by linarith)]
    linarith
  have h := re_pos_abs_arg_one_add_le hw (by norm_num)
  rw [← sub_eq_add_neg] at h
  exact ⟨h.1, h.2.trans (le_of_eq (by ring))⟩

/-- **The phase on the right edge** `u = X + iy`, `0 ≤ y ≤ X`, of `erfc v − c`, `0 < c ≤ 2`. -/
theorem right_edge_phase (hS : SquareSide X N) {c : ℝ} (hc : 0 < c) (hc2 : c ≤ 2) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 X) ∧
      (∀ y ∈ Icc 0 X, erfc (ω8 * ((X : ℂ) + y * I)) - c ≠ 0 ∧
        HasPhase (erfc (ω8 * ((X : ℂ) + y * I)) - c) (θ y)) ∧
      θ 0 = arg (1 - erfc (ω8 * X) / c) + π ∧
      |θ X - (2 * π * N - π / 4 - arg ((X : ℂ) + X * I))| ≤ π / 14 + π / 6 := by
  have hX := hS.pos
  have hπ := Real.pi_pos
  set ys := Real.log X / X with hys_def
  have hys0 : 0 ≤ ys := hS.ys_nonneg
  have hysX : ys < X := hS.ys_lt
  set v : ℝ → ℂ := fun y => ω8 * ((X : ℂ) + y * I) with hv_def
  have hvc : Continuous v := by fun_prop
  have hv0 : ∀ y, v y ≠ 0 := fun y => right_ne_zero hX
  set θI : ℝ → ℝ := fun y => arg (1 - erfc (v y) / c) + π
  set θII : ℝ → ℝ := fun y => (y ^ 2 - X ^ 2) + -(π / 4 + arg ((X : ℂ) + y * I)) +
    arg (1 + erfcEta (v y)) + arg (1 - c / erfc (v y)) + 2 * π * ((N : ℤ) : ℝ)
  have hcc : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  -- region I
  have hI : ∀ y ∈ Icc 0 ys, 0 < (1 - erfc (v y) / c).re := fun y hy =>
    right_regionI hS hc hy.1 hy.2
  have pI : ∀ y ∈ Icc 0 ys, erfc (v y) - c ≠ 0 ∧ HasPhase (erfc (v y) - c) (θI y) := by
    intro y hy
    have e : erfc (v y) - c = -((c : ℂ) * (1 - erfc (v y) / c)) := by field_simp; ring
    have hre := hI y hy
    refine ⟨?_, ?_⟩
    · rw [e]
      refine neg_ne_zero.2 (mul_ne_zero hcc fun h => ?_)
      rw [h, zero_re] at hre; exact lt_irrefl _ hre
    · rw [e]; exact ((hasPhase_arg _).mul_ofReal_pos hc).neg
  -- region II
  have pII : ∀ y ∈ Icc ys X, erfc (v y) - c ≠ 0 ∧ HasPhase (erfc (v y) - c) (θII y) := by
    intro y hy
    have h8 := right_regionII hS hy.1 hy.2
    have hne : erfc (v y) ≠ 0 := fun h => by rw [h, norm_zero] at h8; norm_num at h8
    obtain ⟨hre, -⟩ := hS.arg_one_sub_right hc hc2 hy.1 hy.2
    have e : erfc (v y) - c = erfc (v y) * (1 - c / erfc (v y)) := by field_simp
    refine ⟨?_, ?_⟩
    · rw [e]
      refine mul_ne_zero hne fun h => ?_
      rw [h, zero_re] at hre; exact lt_irrefl _ hre
    · rw [e]
      exact (((hasPhase_erfc_right hX).mul (hasPhase_arg _)).add_int N)
  have cI : ContinuousOn θI (Icc 0 ys) := by
    refine ContinuousOn.add (ContinuousOn.arg_comp ?_ fun y hy => mem_slitPlane_of_re_pos
      (hI y hy)) continuousOn_const
    exact (continuous_const.sub ((dlmf_7_2_i_erfc_entire.continuous.comp hvc).div_const _))
      |>.continuousOn
  have cII : ContinuousOn θII (Icc ys X) := by
    have hyI : ∀ y ∈ Icc ys X, y ∈ Icc 0 X := fun y hy => ⟨hys0.trans hy.1, hy.2⟩
    have c1 : ContinuousOn (fun y : ℝ => arg ((X : ℂ) + y * I)) (Icc ys X) :=
      ContinuousOn.arg_comp (by fun_prop) fun y _ => right_mem_slitPlane hX
    have c2 : ContinuousOn (fun y : ℝ => arg (1 + erfcEta (v y))) (Icc ys X) := by
      refine ContinuousOn.arg_comp ?_ fun y hy => mem_slitPlane_of_re_pos
        (hS.arg_one_add_eta_right (hyI y hy)).1
      exact continuousOn_const.add (continuousOn_erfcEta.comp hvc.continuousOn
        fun y _ => hv0 y)
    have c3 : ContinuousOn (fun y : ℝ => arg (1 - c / erfc (v y))) (Icc ys X) := by
      refine ContinuousOn.arg_comp ?_ fun y hy => mem_slitPlane_of_re_pos
        (hS.arg_one_sub_right hc hc2 hy.1 hy.2).1
      refine continuousOn_const.sub (continuousOn_const.div
        (dlmf_7_2_i_erfc_entire.continuous.comp hvc).continuousOn fun y hy => ?_)
      have h8 := right_regionII hS hy.1 hy.2
      intro h; rw [h, norm_zero] at h8; norm_num at h8
    exact ((((continuousOn_id.pow 2).sub continuousOn_const).add
      (continuousOn_const.add c1).neg).add c2 |>.add c3).add continuousOn_const
  -- matching at `y_s`
  have hm : θI ys = θII ys := by
    have h1 := (pI ys ⟨hys0, le_rfl⟩).2
    have h2 := (pII ys ⟨le_rfl, hysX.le⟩).2
    refine h1.eq h2 (pI ys ⟨hys0, le_rfl⟩).1 ?_
    have a1 : |arg (1 - erfc (v ys) / c)| < π / 2 :=
      abs_arg_lt_pi_div_two_iff.2 (Or.inl (hI ys ⟨hys0, le_rfl⟩))
    have a2 := (hS.arg_one_add_eta_right ⟨hys0, hysX.le⟩).2
    have a3 := (hS.arg_one_sub_right hc hc2 le_rfl hysX.le).2
    have a4 : |arg ((X : ℂ) + ys * I)| ≤ π / 2 * (1 / 8) := by
      have hn := norm_right_ge (X := X) (y := ys)
      have h8 := hS.ys_div_le
      rw [div_le_iff₀ hX, ← hys_def] at h8
      have hq : |((X : ℂ) + ys * I).im| / ‖(X : ℂ) + ys * I‖ ≤ 1 / 8 := by
        rw [show ((X : ℂ) + ys * I).im = ys by simp, abs_of_nonneg hys0,
          div_le_iff₀ (by linarith)]
        linarith
      calc |arg ((X : ℂ) + ys * I)| ≤ π / 2 * (|((X : ℂ) + ys * I).im| / ‖(X : ℂ) + ys * I‖) :=
            abs_arg_le_of_re_pos (by simpa using hX)
        _ ≤ π / 2 * (1 / 8) := by gcongr
    have a5 := hS.ys_sq_le
    have hside := hS.side
    simp only [θI, θII]
    push_cast
    rw [abs_lt] at a1 ⊢
    rw [abs_le] at a2 a3 a4
    have : 0 ≤ ys ^ 2 := sq_nonneg _
    constructor <;> nlinarith [Real.pi_gt_three]
  set θ : ℝ → ℝ := fun y => if y ≤ ys then θI y else θII y with hθ
  have eI : EqOn θ θI (Icc 0 ys) := fun y hy => by simp [hθ, hy.2]
  have eII : EqOn θ θII (Icc ys X) := fun y hy => by
    rcases eq_or_lt_of_le hy.1 with h | h
    · subst h; simp [hθ, hm]
    · simp [hθ, not_le.2 h]
  refine ⟨θ, ?_, ?_, ?_, ?_⟩
  · have hu : Icc 0 X = Icc 0 ys ∪ Icc ys X := (Icc_union_Icc_eq_Icc hys0 hysX.le).symm
    rw [hu]
    exact ContinuousOn.union_of_isClosed (cI.congr eI) (cII.congr eII) isClosed_Icc isClosed_Icc
  · intro y hy
    by_cases h : y ≤ ys
    · rw [eI ⟨hy.1, h⟩]; exact pI y ⟨hy.1, h⟩
    · rw [eII ⟨(not_le.1 h).le, hy.2⟩]; exact pII y ⟨(not_le.1 h).le, hy.2⟩
  · rw [eI ⟨le_rfl, hys0⟩]; simp [θI, v]
  · rw [eII ⟨hysX.le, le_rfl⟩]
    have a2 := (hS.arg_one_add_eta_right ⟨hX.le, le_rfl⟩).2
    have a3 := (hS.arg_one_sub_right hc hc2 hysX.le le_rfl).2
    simp only [θII]
    push_cast
    rw [abs_le] at a2 a3 ⊢
    constructor <;> nlinarith

end Azurite.DLMF
