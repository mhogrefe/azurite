/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section9MellinBarnes
public import Azurite.Texts.DLMF.Chapter2.Section5LaplaceShift
public import Azurite.Texts.DLMF.Chapter2.Section5Residues
public import Azurite.Texts.DLMF.Chapter5.Section13Bounds
public import Azurite.Texts.DLMF.Chapter4.Section18
public import Azurite.Texts.DLMF.Chapter5.Section11Modulus
public import Azurite.Texts.DLMF.Chapter2.Section5Laplace

@[expose] public section

/-!
# DLMF §10.9(ii): the Mellin–Barnes loop for `J_ν` (10.9.23)

`f(t) = Γ(t) (½z)^{ν−2t} / Γ(ν − t + 1)` has simple poles at `t = −k` with residues
`(−1)^k (½z)^{ν+2k} / (k! Γ(ν + k + 1))`, the terms of 10.2.2. The residue theorem on the
rectangles `[−N − ½, d] × [−c, c]` and the factorial decay of `f` to the left (reflection, and
`|Γ(w)| ≥ m · (⌊ℜw⌋ − 1)!` for `ℜw ≥ 1`, `|ℑw| ≤ C`) give 10.9.23.
-/

open Complex Filter Topology Set MeasureTheory Metric
open scoped Real Nat

namespace Azurite.DLMF

/-- `|Γ(w)| ≥ m · (⌊ℜw⌋₊ − 1)!` for `ℜw ≥ 1`, `|ℑw| ≤ C`. -/
theorem exists_norm_Gamma_ge_factorial (C : ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ w : ℂ, 1 ≤ w.re → |w.im| ≤ C →
      m * ((⌊w.re⌋₊ - 1).factorial : ℝ) ≤ ‖Gamma w‖ := by
  have hK : IsCompact (Icc (1 : ℝ) 2 ×ℂ Icc (-C) C) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨B, hB⟩ := exists_bound_inv_Gamma_compact hK
  set B' := max B 1
  refine ⟨1 / B', by positivity, fun w hw hC => ?_⟩
  set n := ⌊w.re⌋₊ - 1
  have hfl : 1 ≤ ⌊w.re⌋₊ := Nat.le_floor (by simpa using hw)
  have hn1 : n + 1 = ⌊w.re⌋₊ := by omega
  have hle : ((n + 1 : ℕ) : ℝ) ≤ w.re := by rw [hn1]; exact Nat.floor_le (by linarith)
  have hlt : w.re < ((n + 1 : ℕ) : ℝ) + 1 := by rw [hn1]; exact Nat.lt_floor_add_one _
  push_cast at hle hlt
  set w₀ := w - n
  have hw₀re : w₀.re = w.re - n := by simp [w₀]
  have hw₀ : w₀ ∈ Icc (1 : ℝ) 2 ×ℂ Icc (-C) C := by
    refine ⟨⟨by rw [hw₀re]; linarith, by rw [hw₀re]; linarith⟩, ?_⟩
    have : w₀.im = w.im := by simp [w₀]
    show w₀.im ∈ Icc (-C) C
    rw [this]; exact abs_le.1 hC
  have h0 : 0 < w₀.re := by rw [hw₀re]; linarith
  have hprod := Gamma_add_nat_eq_prod h0 n
  rw [show w₀ + n = w by simp [w₀]] at hprod
  rw [hprod, norm_mul, Complex.norm_prod]
  have hG : 1 / B' ≤ ‖Gamma w₀‖ := by
    have h1 := hB w₀ hw₀
    have hG0 : Gamma w₀ ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h0
    rw [norm_inv] at h1
    rw [div_le_iff₀ (by positivity)]
    have : ‖Gamma w₀‖⁻¹ ≤ B' := h1.trans (le_max_left _ _)
    have hpos : 0 < ‖Gamma w₀‖ := norm_pos_iff.2 hG0
    rw [inv_le_iff_one_le_mul₀' hpos] at this
    linarith
  have hP : ((n.factorial : ℕ) : ℝ) ≤ ∏ k ∈ Finset.range n, ‖w₀ + k‖ := by
    rw [← Finset.prod_range_add_one_eq_factorial]
    push_cast
    refine Finset.prod_le_prod₀ (fun k _ => by positivity) (fun k _ => ?_)
    refine le_trans ?_ (re_le_norm _)
    simp only [add_re, natCast_re]; rw [hw₀re]; linarith
  exact mul_le_mul hG hP (by positivity) (by positivity)


/-- The integrand `f(t) = Γ(t) (½z)^{ν−2t} / Γ(ν − t + 1)`. -/
noncomputable def mbJ (ν z t : ℂ) : ℂ := Gamma t * (z / 2) ^ (ν - 2 * t) * (Gamma (ν - t + 1))⁻¹

theorem norm_sin_ge_sinh (w : ℂ) : |Real.sinh w.im| ≤ ‖sin w‖ := by
  have h := norm_sin_sq_eq w
  have : Real.sinh w.im ^ 2 ≤ ‖sin w‖ ^ 2 := by rw [h]; nlinarith [sq_nonneg (Real.sin w.re)]
  exact abs_le_of_sq_le_sq' this (norm_nonneg _) |> fun h => abs_le.2 ⟨h.1, h.2⟩

theorem norm_sin_ge_sin (w : ℂ) : |Real.sin w.re| ≤ ‖sin w‖ := by
  have h := norm_sin_sq_eq w
  have : Real.sin w.re ^ 2 ≤ ‖sin w‖ ^ 2 := by rw [h]; nlinarith [sq_nonneg (Real.sinh w.im)]
  exact abs_le_of_sq_le_sq' this (norm_nonneg _) |> fun h => abs_le.2 ⟨h.1, h.2⟩

/-- `‖f(t)‖ ≤ K ρ^{−2ℜt} / (‖sin πt‖ (⌊1 − ℜt⌋₊ − 1)!)` for `ℜt ≤ min(0, ℜν)`, `|ℑt| ≤ C`. -/
theorem exists_bound_mbJ (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (C : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℂ, t.re ≤ min 0 ν.re → |t.im| ≤ C → sin (π * t) ≠ 0 →
      ‖mbJ ν z t‖ ≤ K / ‖sin (π * t)‖ * ‖z / 2‖ ^ (-2 * t.re) /
        ((⌊1 - t.re⌋₊ - 1).factorial : ℝ) := by
  obtain ⟨m, hm, hG⟩ := exists_norm_Gamma_ge_factorial C
  obtain ⟨m', hm', hG'⟩ := exists_norm_Gamma_ge_factorial (|ν.im| + C)
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  set ρ := ‖z / 2‖
  have hρ : 0 < ρ := norm_pos_iff.2 hz2
  refine ⟨π * ρ ^ ν.re * Real.exp (π * (|ν.im| + 2 * C)) / (m * m'), by positivity, fun t ht hC hs => ?_⟩
  have h1 : 1 ≤ (1 - t).re := by simp; linarith [min_le_left 0 ν.re]
  have h2 : 1 ≤ (ν - t + 1).re := by simp; linarith [min_le_right 0 ν.re]
  have hG1 : Gamma (1 - t) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  -- reflection
  have hrefl : ‖Gamma t‖ = π / (‖sin (π * t)‖ * ‖Gamma (1 - t)‖) := by
    have := Complex.Gamma_mul_Gamma_one_sub t
    rw [eq_div_iff hs] at this
    have hn : ‖Gamma t‖ * ‖Gamma (1 - t)‖ * ‖sin (π * t)‖ = π := by
      rw [← norm_mul, ← norm_mul, this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [eq_div_iff (mul_ne_zero (norm_ne_zero_iff.2 hs) (norm_ne_zero_iff.2 hG1))]
    linarith [hn]
  have hb1 := hG (1 - t) h1 (by simpa using hC)
  have hb2 := hG' (ν - t + 1) h2 (by
    simp only [add_im, sub_im, one_im, add_zero]
    exact (abs_sub _ _).trans (by linarith))
  have hfl : ⌊(1 - t).re⌋₊ = ⌊1 - t.re⌋₊ := by simp
  rw [hfl] at hb1
  have hf2 : (1 : ℝ) ≤ ((⌊(ν - t + 1).re⌋₊ - 1).factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have hcp : ‖(z / 2) ^ (ν - 2 * t)‖ ≤ ρ ^ ν.re * Real.exp (π * (|ν.im| + 2 * C)) * ρ ^ (-2 * t.re) := by
    rw [norm_cpow_of_ne_zero hz2, div_eq_mul_inv, ← Real.exp_neg]
    have hre : (ν - 2 * t).re = ν.re + -2 * t.re := by simp; ring
    rw [hre, Real.rpow_add hρ]
    have : Real.exp (-(arg (z / 2) * (ν - 2 * t).im)) ≤ Real.exp (π * (|ν.im| + 2 * C)) := by
      apply Real.exp_le_exp.2
      have ha := abs_arg_le_pi (z / 2)
      have him : |(ν - 2 * t).im| ≤ |ν.im| + 2 * C := by
        simp only [sub_im, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]
        refine (abs_sub _ _).trans ?_; rw [abs_mul]; norm_num; linarith
      have := neg_abs_le (arg (z / 2) * (ν - 2 * t).im)
      rw [abs_mul] at this
      nlinarith [abs_nonneg (arg (z / 2)), abs_nonneg ((ν - 2 * t).im)]
    calc ρ ^ ν.re * ρ ^ (-2 * t.re) * Real.exp (-(arg (z / 2) * (ν - 2 * t).im))
        ≤ ρ ^ ν.re * ρ ^ (-2 * t.re) * Real.exp (π * (|ν.im| + 2 * C)) := by gcongr
      _ = _ := by ring
  have hF := Nat.factorial_pos (⌊1 - t.re⌋₊ - 1)
  rw [mbJ, norm_mul, norm_mul, norm_inv, hrefl]
  have hsn : 0 < ‖sin (π * t)‖ := norm_pos_iff.2 hs
  have hGn : 0 < ‖Gamma (1 - t)‖ := norm_pos_iff.2 hG1
  have hGn2 : m' * 1 ≤ ‖Gamma (ν - t + 1)‖ := le_trans (mul_le_mul_of_nonneg_left hf2 hm'.le) hb2
  have hfac : (0 : ℝ) < ((⌊1 - t.re⌋₊ - 1).factorial : ℝ) := by exact_mod_cast hF
  have hmF : 0 < m * ((⌊1 - t.re⌋₊ - 1).factorial : ℝ) := by positivity
  have hG2 : ‖Gamma (ν - t + 1)‖⁻¹ ≤ 1 / m' := by
    rw [one_div]; exact inv_anti₀ hm' (by linarith)
  calc π / (‖sin (π * t)‖ * ‖Gamma (1 - t)‖) * ‖(z / 2) ^ (ν - 2 * t)‖ * ‖Gamma (ν - t + 1)‖⁻¹
      ≤ π / (‖sin (π * t)‖ * (m * ((⌊1 - t.re⌋₊ - 1).factorial : ℝ))) *
        (ρ ^ ν.re * Real.exp (π * (|ν.im| + 2 * C)) * ρ ^ (-2 * t.re)) * (1 / m') := by
        gcongr
    _ = _ := by field_simp

/-- `ρ^{2u} / ⌊u⌋₊! ≤ A e^{−u}` for `u ≥ 0`. -/
theorem exists_pow_div_factorial_le_exp (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u : ℝ, 0 ≤ u → ρ ^ (2 * u) / (⌊u⌋₊.factorial : ℝ) ≤ A * Real.exp (-u) := by
  set R := max (ρ ^ 2) 1
  have hR : 1 ≤ R := le_max_right _ _
  refine ⟨R * Real.exp 1 * Real.exp (R * Real.exp 1), by positivity, fun u hu => ?_⟩
  set n := ⌊u⌋₊
  have hn : u < n + 1 := Nat.lt_floor_add_one u
  have hF : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have h1 : ρ ^ (2 * u) ≤ R ^ (n + 1) := by
    rw [Real.rpow_mul hρ.le]
    calc (ρ ^ (2 : ℝ)) ^ u ≤ R ^ u := Real.rpow_le_rpow (by positivity)
          (by rw [Real.rpow_two]; exact le_max_left _ _) hu
      _ ≤ R ^ ((n : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_le hR hn.le
      _ = R ^ (n + 1) := by rw [← Real.rpow_natCast]; push_cast; rfl
  have h2 : Real.exp u ≤ Real.exp 1 ^ (n + 1) := by
    rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
  have h3 := Real.pow_div_factorial_le_exp (x := R * Real.exp 1) (by positivity) n
  calc ρ ^ (2 * u) / (n.factorial : ℝ) = ρ ^ (2 * u) * Real.exp u / n.factorial * Real.exp (-u) := by
        rw [Real.exp_neg]; field_simp
    _ ≤ R ^ (n + 1) * Real.exp 1 ^ (n + 1) / n.factorial * Real.exp (-u) := by gcongr
    _ = R * Real.exp 1 * ((R * Real.exp 1) ^ n / n.factorial) * Real.exp (-u) := by ring
    _ ≤ R * Real.exp 1 * Real.exp (R * Real.exp 1) * Real.exp (-u) := by gcongr


theorem continuousAt_mbJ (ν : ℂ) {z : ℂ} (hz : z ≠ 0) {t : ℂ} (ht : ∀ m : ℕ, t ≠ -m) :
    ContinuousAt (mbJ ν z) t := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have h1 : ContinuousAt Gamma t := (differentiableAt_Gamma _ ht).continuousAt
  have h2 : ContinuousAt (fun t : ℂ => (z / 2) ^ (ν - 2 * t)) t :=
    ((by fun_prop : Continuous fun t : ℂ => ν - 2 * t).const_cpow (Or.inl hz2)).continuousAt
  have h3 : ContinuousAt (fun t : ℂ => (Gamma (ν - t + 1))⁻¹) t := by
    have := (Complex.differentiable_one_div_Gamma.continuous.comp
      (by fun_prop : Continuous fun t : ℂ => ν - t + 1)).continuousAt (x := t)
    exact this
  exact (h1.mul h2).mul h3

theorem continuous_mbJ_line (ν : ℂ) {z : ℂ} (hz : z ≠ 0) {b : ℝ} (hb : b ≠ 0) :
    Continuous fun x : ℝ => mbJ ν z (x + b * I) := by
  refine continuous_iff_continuousAt.2 fun x => (continuousAt_mbJ ν hz fun m h => ?_).comp
    (by fun_prop)
  have := congrArg im h; simp at this; exact hb this

theorem floor_one_sub (u : ℝ) (hu : 0 ≤ u) : ⌊1 - -u⌋₊ - 1 = ⌊u⌋₊ := by
  rw [sub_neg_eq_add, add_comm, Nat.floor_add_one hu]; simp

/-- The horizontal rays are integrable. -/
theorem integrableOn_mbJ_Iic (ν : ℂ) {z : ℂ} (hz : z ≠ 0) {b : ℝ} (hb : b ≠ 0) (d : ℝ) :
    IntegrableOn (fun x : ℝ => mbJ ν z (x + b * I)) (Iic d) := by
  obtain ⟨K, hK, hbd⟩ := exists_bound_mbJ ν hz |b|
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  obtain ⟨A, hA, hdec⟩ := exists_pow_div_factorial_le_exp ‖z / 2‖ (norm_pos_iff.2 hz2)
  set x₀ := min (min 0 ν.re) d
  have hs : 0 < |Real.sinh (π * b)| := abs_pos.2 (by
    rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero Real.pi_ne_zero hb)
  have hcont := continuous_mbJ_line ν hz hb
  have hleft : IntegrableOn (fun x : ℝ => mbJ ν z (x + b * I)) (Iic x₀) := by
    refine ((integrableOn_exp_Iic x₀).const_mul (K / |Real.sinh (π * b)| * A)).mono'
      hcont.aestronglyMeasurable.restrict ((ae_restrict_iff' measurableSet_Iic).2
        (Eventually.of_forall fun x (hx : x ≤ x₀) => ?_))
    have hx0 : x ≤ min 0 ν.re := hx.trans (min_le_left _ _)
    have hxle : x ≤ 0 := hx0.trans (min_le_left _ _)
    set t : ℂ := x + b * I
    have hre : t.re = x := by simp [t]
    have him : t.im = b := by simp [t]
    have hsin : |Real.sinh (π * b)| ≤ ‖sin (π * t)‖ := by
      have := norm_sin_ge_sinh (π * t)
      simpa [t, mul_im] using this
    have hsin0 : sin (π * t) ≠ 0 := fun h => by rw [h, norm_zero] at hsin; linarith
    have h1 := hbd t (by rw [hre]; exact hx0) (by rw [him]) hsin0
    rw [hre, show -2 * x = 2 * (-x) by ring, show (1 : ℝ) - x = 1 - -(-x) by ring,
      floor_one_sub (-x) (by linarith)] at h1
    have h2 := hdec (-x) (by linarith)
    rw [neg_neg] at h2
    refine h1.trans ?_
    calc K / ‖sin (π * t)‖ * ‖z / 2‖ ^ (2 * -x) / (⌊-x⌋₊.factorial : ℝ)
        = K / ‖sin (π * t)‖ * (‖z / 2‖ ^ (2 * -x) / (⌊-x⌋₊.factorial : ℝ)) := by ring
      _ ≤ K / |Real.sinh (π * b)| * (A * Real.exp x) := by
          gcongr
      _ = _ := by ring
  have hmid : IntegrableOn (fun x : ℝ => mbJ ν z (x + b * I)) (Icc x₀ d) :=
    hcont.integrableOn_Icc
  refine (hleft.union hmid).mono_set fun x (hx : x ≤ d) => ?_
  by_cases h : x ≤ x₀
  · left; exact h
  · right; exact ⟨(lt_of_not_ge h).le, hx⟩

theorem abs_sin_half_int (N : ℕ) : |Real.sin (π * (-((N : ℝ) + 1 / 2)))| = 1 := by
  rw [show π * (-((N : ℝ) + 1 / 2)) = -((N : ℝ) * π + π / 2) by ring, Real.sin_neg,
    Real.sin_add_pi_div_two, abs_neg, Real.cos_nat_mul_pi, abs_pow, abs_neg, abs_one, one_pow]

theorem floor_half_int (N : ℕ) : ⌊1 - -((N : ℝ) + 1 / 2)⌋₊ - 1 = N := by
  have : ⌊1 - -((N : ℝ) + 1 / 2)⌋₊ = N + 1 := by
    rw [Nat.floor_eq_iff (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])]; push_cast
    constructor <;> linarith
  omega

/-- The left side `ℜt = −N − ½` of the rectangles vanishes. -/
theorem tendsto_mbJ_left (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (c : ℝ) :
    Tendsto (fun N : ℕ => ∫ y in (-c)..c, mbJ ν z ((-((N : ℝ) + 1 / 2) : ℝ) + y * I)) atTop (𝓝 0) := by
  obtain ⟨K, hK, hbd⟩ := exists_bound_mbJ ν hz |c|
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  set ρ := ‖z / 2‖
  have hρ : 0 < ρ := norm_pos_iff.2 hz2
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (|ν.re| + 1)
  refine squeeze_zero_norm' (a := fun N : ℕ => K * ρ * ((ρ ^ 2) ^ N / N.factorial) * |c - -c|) ?_ ?_
  · filter_upwards [eventually_ge_atTop N₀] with N hN
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    have hy' : |y| ≤ |c| := by
      have hy2 := uIoc_subset_uIcc hy
      rw [mem_uIcc] at hy2
      rw [abs_le]
      rcases hy2 with h | h <;> constructor <;> linarith [h.1, h.2, le_abs_self c, neg_abs_le c]
    set t : ℂ := ((-((N : ℝ) + 1 / 2) : ℝ) : ℂ) + y * I
    have hre : t.re = -((N : ℝ) + 1 / 2) := by simp [t]
    have him : t.im = y := by simp [t]
    have hNr : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    have hx0 : t.re ≤ min 0 ν.re := by
      rw [hre]
      exact le_min (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) (by linarith [neg_abs_le ν.re])
    have hsin : 1 ≤ ‖sin (π * t)‖ := by
      have := norm_sin_ge_sin (π * t)
      have hr : (π * t).re = π * (-((N : ℝ) + 1 / 2)) := by simp [t]
      rw [hr, abs_sin_half_int] at this; exact this
    have hsin0 : sin (π * t) ≠ 0 := fun h => by rw [h, norm_zero] at hsin; linarith
    have h1 := hbd t hx0 (by rw [him]; exact hy') hsin0
    rw [hre, floor_half_int] at h1
    refine h1.trans ?_
    have hpow : ρ ^ (-2 * -((N : ℝ) + 1 / 2)) = ρ * (ρ ^ 2) ^ N := by
      rw [show -2 * -((N : ℝ) + 1 / 2) = 1 + 2 * (N : ℝ) by ring, Real.rpow_add hρ, Real.rpow_one,
        Real.rpow_mul hρ.le, Real.rpow_two, Real.rpow_natCast]
    rw [hpow]
    have hF : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast N.factorial_pos
    calc K / ‖sin (π * t)‖ * (ρ * (ρ ^ 2) ^ N) / (N.factorial : ℝ)
        ≤ K / 1 * (ρ * (ρ ^ 2) ^ N) / (N.factorial : ℝ) := by
          have := div_le_div_of_nonneg_left hK one_pos hsin
          have hp : 0 ≤ ρ * (ρ ^ 2) ^ N := by positivity
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this hp) hF.le
      _ = K * ρ * ((ρ ^ 2) ^ N / N.factorial) := by ring
  · have := ((FloorSemiring.tendsto_pow_div_factorial_atTop (ρ ^ 2)).const_mul (K * ρ)).mul_const
      |c - -c|
    simpa using this


theorem differentiableAt_mbJ (ν : ℂ) {z : ℂ} (hz : z ≠ 0) {t : ℂ} (ht : ∀ m : ℕ, t ≠ -m) :
    DifferentiableAt ℂ (mbJ ν z) t := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have h2 : DifferentiableAt ℂ (fun t : ℂ => (z / 2) ^ (ν - 2 * t)) t :=
    ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)).const_cpow
      (Or.inl hz2)
  have h3 : DifferentiableAt ℂ (fun t : ℂ => (Gamma (ν - t + 1))⁻¹) t := by
    have := (Complex.differentiable_one_div_Gamma (ν - t + 1)).comp t
      (((differentiableAt_const ν).sub differentiableAt_id).add_const 1)
    exact this
  exact ((differentiableAt_Gamma t ht).mul h2).mul h3

theorem one_le_norm_natCast_sub {j k : ℕ} (h : j ≠ k) : 1 ≤ ‖(k : ℂ) - j‖ := by
  have hne : (k : ℤ) - j ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h.symm)
  have h1 : (1 : ℝ) ≤ |(((k : ℤ) - j : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
  rw [show (k : ℂ) - j = (((k : ℤ) - j : ℤ) : ℂ) by push_cast; ring, Complex.norm_intCast]
  exact h1

/-- `res_{t=−k} f = (½z)^ν c_k(ν) (¼z²)^k`, the `k`-th term of 10.2.2. -/
theorem residue_mbJ (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    residue (mbJ ν z) (-(k : ℂ)) (1 / 2) = (1 / 2 * z) ^ ν * (besselC ν k * (1 / 4 * z ^ 2) ^ k) := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  set A : ℂ → ℂ := fun t => GammaNum k t * ((z / 2) ^ (ν - 2 * t) * (Gamma (ν - t + 1))⁻¹)
  have hA : DifferentiableOn ℂ A (ball (-(k : ℂ)) (1 / 2)) := by
    refine ((differentiableOn_GammaNum k).mono (ball_subset_ball (by norm_num))).mul ?_
    intro t _
    refine DifferentiableAt.differentiableWithinAt ?_
    have h2 : DifferentiableAt ℂ (fun t : ℂ => (z / 2) ^ (ν - 2 * t)) t :=
      ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)).const_cpow
        (Or.inl hz2)
    have h3 : DifferentiableAt ℂ (fun t : ℂ => (Gamma (ν - t + 1))⁻¹) t := by
      have := (Complex.differentiable_one_div_Gamma (ν - t + 1)).comp t
        (((differentiableAt_const ν).sub differentiableAt_id).add_const 1)
      exact this
    exact h2.mul h3
  have hF : ∀ t ∈ annulus (-(k : ℂ)) 0 (1 / 2), mbJ ν z t = A t / (t - -(k : ℂ)) + 0 := by
    intro t ht
    have hpos := ht.1
    have hlt := ht.2
    have hw : ∀ j ≤ k, t + j ≠ 0 := by
      intro j _ hj
      have htj : t = -(j : ℂ) := by linear_combination hj
      have : ‖((k : ℂ) - j)‖ < 1 / 2 := by
        rw [htj, show -(j : ℂ) - -(k : ℂ) = (k : ℂ) - j by ring] at hlt; exact hlt
      have hjk : j = k := by
        by_contra hne
        have := one_le_norm_natCast_sub hne
        linarith
      rw [htj, hjk, sub_self, norm_zero] at hpos
      exact lt_irrefl 0 hpos
    rw [mbJ, Gamma_eq_GammaNum_div hw, add_zero, sub_neg_eq_add]
    simp only [A]
    ring
  rw [residue_eq_of_eq_div_add (by norm_num) hA (differentiableOn_const 0) hF]
  simp only [A]
  rw [GammaNum_neg_nat, besselC, show ν - -(k : ℂ) + 1 = ν + k + 1 by ring,
    show ν - 2 * -(k : ℂ) = ν + ((2 * k : ℕ) : ℂ) by push_cast; ring, cpow_add _ _ hz2, cpow_natCast,
    show z / 2 = 1 / 2 * z by ring, pow_mul]
  have hG : Gamma (ν + k + 1) = Gamma (ν + k + 1) := rfl
  have hk : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [show (1 / 2 * z) ^ 2 = 1 / 4 * z ^ 2 by ring]
  by_cases h0 : Gamma (ν + k + 1) = 0
  · simp [h0]
  · field_simp

/-- The residue theorem on `[−N − ½, d] × [−c, c]`. -/
theorem rect_mbJ (ν : ℂ) {z : ℂ} (hz : z ≠ 0) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (N : ℕ) :
    rectBoundary (mbJ ν z) ⟨-((N : ℝ) + 1 / 2), -c⟩ ⟨d, c⟩ =
      2 * π * I * ∑ k ∈ Finset.range (N + 1), (1 / 2 * z) ^ ν * (besselC ν k * (1 / 4 * z ^ 2) ^ k) := by
    set X : ℕ → ℝ := fun N => -((N : ℝ) + 1 / 2)
    set S : Finset ℂ := (Finset.range (N + 1)).image fun k : ℕ => -(k : ℂ)
    set U : Set ℂ := {t | X N - 1 / 2 < t.re}
    have hXN : X N = -((N : ℝ) + 1 / 2) := rfl
    have hinj : Set.InjOn (fun k : ℕ => -(k : ℂ)) (Finset.range (N + 1)) := fun a _ b _ h => by
      simpa using h
    rw [rectBoundary_eq_sum_residues (p := ⟨X N, -c⟩) (q := ⟨d, c⟩) (by simp; linarith)
      (by simp; linarith) (U := U) (isOpen_lt continuous_const continuous_re)
      (fun t ht => by simp only [U, mem_ofPred_eq]; linarith [ht.1.1]) (S := S)
      (fun s hs => by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hs
        have hkN : (k : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        simp only [neg_re, natCast_re, neg_im, natCast_im, neg_zero]
        exact ⟨by rw [hXN]; linarith, by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)],
          by linarith, hc⟩)
      (fun t ht => (differentiableAt_mbJ ν hz fun m hm => ht.2 (by
        have hre := ht.1
        simp only [U, mem_ofPred_eq, hm, neg_re, natCast_re] at hre
        have : m < N + 1 := by
          have : (m : ℝ) < N + 1 := by rw [hXN] at hre; linarith
          exact_mod_cast this
        exact Finset.mem_image.2 ⟨m, Finset.mem_range.2 this, hm.symm⟩)).differentiableWithinAt)
      (fun _ => 1 / 2) (fun s hs => by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hs
        have hkN : (k : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        refine ⟨by norm_num, fun t ht => ?_, fun t ht hne => ?_⟩
        · simp only [U, mem_ofPred_eq]
          have := (abs_re_le_norm (t - -(k : ℂ))).trans
            (show ‖t - -(k : ℂ)‖ ≤ 1 / 2 from by rw [← dist_eq_norm]; exact (mem_ball.1 ht).le)
          rw [abs_le] at this
          simp only [sub_re, neg_re, natCast_re] at this
          rw [hXN]; linarith [this.1]
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
          have hjk : j ≠ k := fun h => hne (by rw [h])
          rw [dist_eq_norm, show -(j : ℂ) - -(k : ℂ) = (k : ℂ) - j by ring]
          linarith [one_le_norm_natCast_sub hjk])]
    rw [Finset.sum_image hinj]
    congr 1
    exact Finset.sum_congr rfl fun k _ => residue_mbJ ν hz k

/-- **DLMF 10.9.23**: for `z ≠ 0`, `c > 0`, `d > 0`,
`J_ν(z) = (2πi)⁻¹ ∫_{−∞−ic}^{−∞+ic} Γ(t) (½z)^{ν−2t} / Γ(ν − t + 1) dt`, along
`−∞ − ic → d − ic → d + ic → −∞ + ic` (enclosing `t = 0, −1, −2, …`). -/
theorem dlmf_10_9_23 (ν : ℂ) {z : ℂ} (hz : z ≠ 0) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    besselJ ν z = 1 / (2 * π * I) *
      ((∫ x in Iic d, Gamma (x - c * I) * (z / 2) ^ (ν - 2 * (x - c * I)) *
          (Gamma (ν - (x - c * I) + 1))⁻¹) +
        I * (∫ y in (-c)..c, Gamma (d + y * I) * (z / 2) ^ (ν - 2 * (d + y * I)) *
          (Gamma (ν - (d + y * I) + 1))⁻¹) -
        ∫ x in Iic d, Gamma (x + c * I) * (z / 2) ^ (ν - 2 * (x + c * I)) *
          (Gamma (ν - (x + c * I) + 1))⁻¹) := by
  set F := mbJ ν z
  have h0 : (2 * π * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero
  set X : ℕ → ℝ := fun N => -((N : ℝ) + 1 / 2)
  have hrect : ∀ N : ℕ, rectBoundary F ⟨X N, -c⟩ ⟨d, c⟩ =
      2 * π * I * ∑ k ∈ Finset.range (N + 1), (1 / 2 * z) ^ ν * (besselC ν k * (1 / 4 * z ^ 2) ^ k) :=
    fun N => rect_mbJ ν hz hc hd N
  -- the residue sums tend to `2πi J`
  have hsum : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1),
      (1 / 2 * z) ^ ν * (besselC ν k * (1 / 4 * z ^ 2) ^ k)) atTop (𝓝 (besselJ ν z)) := by
    have hs := ((besselC_entire ν).summable (1 / 4 * z ^ 2)).hasSum.mul_left ((1 / 2 * z) ^ ν)
    rw [← pseries, ← besselJ_eq_G] at hs
    exact hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hR1 : Tendsto (fun N : ℕ => rectBoundary F ⟨X N, -c⟩ ⟨d, c⟩) atTop
      (𝓝 (2 * π * I * besselJ ν z)) := by
    simp_rw [hrect]; exact hsum.const_mul _
  -- the rectangles tend to the loop
  have hX : Tendsto X atTop atBot := by
    show Tendsto (fun N : ℕ => -((N : ℝ) + 1 / 2)) atTop atBot
    exact tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hb := (intervalIntegral_tendsto_integral_Iic d
    (integrableOn_mbJ_Iic ν hz (b := -c) (by linarith) d) hX)
  have ht := (intervalIntegral_tendsto_integral_Iic d
    (integrableOn_mbJ_Iic ν hz (b := c) hc.ne' d) hX)
  have hl := tendsto_mbJ_left ν hz c
  have hR2 : Tendsto (fun N : ℕ => rectBoundary F ⟨X N, -c⟩ ⟨d, c⟩) atTop
      (𝓝 ((∫ x in Iic d, F (x + ((-c : ℝ) : ℂ) * I)) - (∫ x in Iic d, F (x + c * I)) +
        I * (∫ y in (-c)..c, F (d + y * I)) - I * 0)) := by
    simp_rw [rectBoundary_strip]
    refine ((hb.sub ht).add tendsto_const_nhds).sub (hl.const_mul I) |>.congr fun N => ?_
    simp only [X]
    congr 3
    refine intervalIntegral.integral_congr fun x _ => ?_
    congr 1; push_cast; ring
  have he := tendsto_nhds_unique hR2 hR1
  rw [mul_zero, sub_zero] at he
  have e1 : ∫ x in Iic d, F (x + ((-c : ℝ) : ℂ) * I) = ∫ x in Iic d, F (x - c * I) :=
    setIntegral_congr_fun measurableSet_Iic fun x _ => by
      congr 1; push_cast; ring
  rw [e1] at he
  simp only [F, mbJ] at he
  rw [eq_comm, one_div_mul_eq_div, div_eq_iff h0]
  linear_combination he


/-! ### 10.9.22 -/

/-- 5.11.9 as two-sided bounds: for `x ∈ [−X, X]` and `|y| ≥ T₀`,
`½φ ≤ |Γ(x + iy)| ≤ 2φ` with `φ = √(2π) |y|^{x−½} e^{−π|y|/2}`. -/
theorem exists_Gamma_vertical_bounds (X : ℝ) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ x ∈ Icc (-X) X, ∀ y : ℝ, T₀ ≤ |y| →
      ‖Gamma (x + y * I)‖ ≤ 2 * (Real.sqrt (2 * π) * |y| ^ (x - 1 / 2) * Real.exp (-(π * |y|) / 2)) ∧
      1 / 2 * (Real.sqrt (2 * π) * |y| ^ (x - 1 / 2) * Real.exp (-(π * |y|) / 2)) ≤
        ‖Gamma (x + y * I)‖ := by
  have h := dlmf_5_11_9 X
  have hev := h.eventually (Ioo_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num))
  have hb := (hasBasis_principal (Icc (-X) X)).prod (Metric.hasBasis_cobounded_compl_closedBall (0 : ℝ))
  obtain ⟨⟨_, r⟩, _, hr⟩ := hb.eventually_iff.1 hev
  refine ⟨max r 0 + 1, by positivity, fun x hx y hy => ?_⟩
  have hy' : y ∈ (closedBall (0 : ℝ) r)ᶜ := by
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le]
    linarith [le_max_left r 0]
  have hq := hr (show (x, y) ∈ Icc (-X) X ×ˢ (closedBall (0 : ℝ) r)ᶜ from ⟨hx, hy'⟩)
  have hy0 : 0 < |y| := by linarith [le_max_right r 0]
  have hφ : 0 < Real.sqrt (2 * π) * |y| ^ (x - 1 / 2) * Real.exp (-(π * |y|) / 2) := by
    have := Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 2 * π)
    positivity
  rw [lt_div_iff₀ hφ, div_lt_iff₀ hφ] at hq
  constructor <;> linarith [hq.1, hq.2]

/-- The bound `|f(σ + iy)| ≤ C |y|^{2σ − ℜν − 1}` for `σ ∈ [σ₁, σ₂]`, `|y| ≥ T`, `x > 0`. -/
theorem exists_bound_mbJ_vertical (ν : ℂ) {x : ℝ} (hx : 0 < x) (σ₁ σ₂ : ℝ) :
    ∃ T C : ℝ, 1 ≤ T ∧ 0 ≤ C ∧ ∀ σ ∈ Icc σ₁ σ₂, ∀ y : ℝ, T ≤ |y| →
      ‖mbJ ν x (σ + y * I)‖ ≤ C * |y| ^ (2 * σ - ν.re - 1) := by
  set X := |σ₁| + |σ₂| + |ν.re| + 1
  obtain ⟨T₀, hT₀, hG⟩ := exists_Gamma_vertical_bounds X
  set T := max (T₀ + |ν.im|) (max (2 * |ν.im|) 1)
  set E := |σ₁| + |σ₂| + |ν.re| + 1
  set C := 4 * ((x / 2) ^ (ν.re - 2 * σ₁) + (x / 2) ^ (ν.re - 2 * σ₂)) * 2 ^ E *
    Real.exp (π * |ν.im| / 2)
  have hx2 : 0 < x / 2 := by positivity
  refine ⟨T, C, le_trans (le_max_right _ _) (le_max_right _ _), by positivity, fun σ hσ y hy => ?_⟩
  have hT1 : 1 ≤ |y| := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy
  have hTν : 2 * |ν.im| ≤ |y| := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy
  have hT0 : T₀ + |ν.im| ≤ |y| := le_trans (le_max_left _ _) hy
  set y' := ν.im - y
  have hy'1 : |y| / 2 ≤ |y'| := by
    have := abs_sub_abs_le_abs_sub y ν.im; rw [abs_sub_comm] at this; simp only [y']; linarith
  have hy'2 : |y'| ≤ 2 * |y| := by
    have := abs_sub ν.im y; simp only [y']; linarith
  have hy'3 : |y'| - |y| ≤ |ν.im| := by
    have := abs_sub ν.im y; simp only [y']; linarith
  have hy'T : T₀ ≤ |y'| := by
    have := abs_sub_abs_le_abs_sub y ν.im; rw [abs_sub_comm] at this; simp only [y']; linarith
  set u := ν.re - σ + 1
  have hσX : σ ∈ Icc (-X) X := by
    constructor
    · linarith [hσ.1, neg_abs_le σ₁, abs_nonneg σ₂, abs_nonneg ν.re]
    · linarith [hσ.2, le_abs_self σ₂, abs_nonneg σ₁, abs_nonneg ν.re]
  have huX : u ∈ Icc (-X) X := by
    constructor
    · simp only [u, X]; linarith [hσ.2, le_abs_self σ₂, neg_abs_le ν.re, abs_nonneg σ₁]
    · simp only [u, X]; linarith [hσ.1, neg_abs_le σ₁, le_abs_self ν.re, abs_nonneg σ₂]
  have hG1 := (hG σ hσX y (by linarith [abs_nonneg ν.im])).1
  have hG2 := (hG u huX y' hy'T).2
  have hden : ν - (σ + y * I) + 1 = u + y' * I := by
    apply Complex.ext <;> simp [u, y']
  have hcp : ‖((x : ℂ) / 2) ^ (ν - 2 * (σ + y * I))‖ = (x / 2) ^ (ν.re - 2 * σ) := by
    rw [show ((x : ℂ) / 2) = ((x / 2 : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_eq_rpow_re_of_pos hx2]
    congr 1; simp
  have hsq : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.2 (by positivity)
  have hy0 : 0 < |y| := by linarith
  have hy'0 : 0 < |y'| := by linarith
  have hpos2 : 0 < 1 / 2 * (Real.sqrt (2 * π) * |y'| ^ (u - 1 / 2) * Real.exp (-(π * |y'|) / 2)) := by
    positivity
  rw [mbJ, norm_mul, norm_mul, norm_inv, hden, hcp]
  have hstep : ‖Gamma (σ + y * I)‖ * (x / 2) ^ (ν.re - 2 * σ) * ‖Gamma (u + y' * I)‖⁻¹ ≤
      2 * (Real.sqrt (2 * π) * |y| ^ (σ - 1 / 2) * Real.exp (-(π * |y|) / 2)) *
        (x / 2) ^ (ν.re - 2 * σ) *
        (1 / 2 * (Real.sqrt (2 * π) * |y'| ^ (u - 1 / 2) * Real.exp (-(π * |y'|) / 2)))⁻¹ := by
    gcongr
  refine hstep.trans ?_
  -- simplify the right side
  have he1 : |y'| ^ (-(u - 1 / 2)) ≤ 2 ^ E * |y| ^ (-(u - 1 / 2)) := by
    rcases le_total 0 (-(u - 1 / 2)) with hp | hp
    · calc |y'| ^ (-(u - 1 / 2)) ≤ (2 * |y|) ^ (-(u - 1 / 2)) := Real.rpow_le_rpow (by positivity) hy'2 hp
        _ = 2 ^ (-(u - 1 / 2)) * |y| ^ (-(u - 1 / 2)) := Real.mul_rpow (by norm_num) hy0.le
        _ ≤ 2 ^ E * |y| ^ (-(u - 1 / 2)) := by
            gcongr
            · norm_num
            · simp only [u, E]; linarith [hσ.2, le_abs_self σ₂, neg_abs_le ν.re, abs_nonneg σ₁]
    · calc |y'| ^ (-(u - 1 / 2)) ≤ (|y| / 2) ^ (-(u - 1 / 2)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hy'1 hp
        _ = 2 ^ (u - 1 / 2) * |y| ^ (-(u - 1 / 2)) := by
            rw [Real.div_rpow hy0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
            field_simp
        _ ≤ 2 ^ E * |y| ^ (-(u - 1 / 2)) := by
            gcongr
            · norm_num
            · simp only [u, E]; linarith [hσ.1, neg_abs_le σ₁, le_abs_self ν.re, abs_nonneg σ₂]
  have hxσ : (x / 2) ^ (ν.re - 2 * σ) ≤ (x / 2) ^ (ν.re - 2 * σ₁) + (x / 2) ^ (ν.re - 2 * σ₂) := by
    rcases le_total (x / 2) 1 with h1 | h1
    · have := Real.rpow_le_rpow_of_exponent_ge hx2 h1 (show ν.re - 2 * σ₂ ≤ ν.re - 2 * σ by linarith [hσ.2])
      linarith [Real.rpow_nonneg hx2.le (ν.re - 2 * σ₁)]
    · have := Real.rpow_le_rpow_of_exponent_le h1 (show ν.re - 2 * σ ≤ ν.re - 2 * σ₁ by linarith [hσ.1])
      linarith [Real.rpow_nonneg hx2.le (ν.re - 2 * σ₂)]
  have hexp : Real.exp (-(π * |y|) / 2) * (Real.exp (-(π * |y'|) / 2))⁻¹ ≤ Real.exp (π * |ν.im| / 2) := by
    rw [← Real.exp_neg, ← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [Real.pi_pos]
  have hpow : |y| ^ (σ - 1 / 2) * |y| ^ (-(u - 1 / 2)) = |y| ^ (2 * σ - ν.re - 1) := by
    rw [← Real.rpow_add hy0]; congr 1; simp only [u]; ring
  calc 2 * (Real.sqrt (2 * π) * |y| ^ (σ - 1 / 2) * Real.exp (-(π * |y|) / 2)) *
        (x / 2) ^ (ν.re - 2 * σ) *
        (1 / 2 * (Real.sqrt (2 * π) * |y'| ^ (u - 1 / 2) * Real.exp (-(π * |y'|) / 2)))⁻¹
      = 4 * (x / 2) ^ (ν.re - 2 * σ) * |y| ^ (σ - 1 / 2) * |y'| ^ (-(u - 1 / 2)) *
          (Real.exp (-(π * |y|) / 2) * (Real.exp (-(π * |y'|) / 2))⁻¹) := by
        rw [Real.rpow_neg hy'0.le]; field_simp; norm_num
    _ ≤ 4 * ((x / 2) ^ (ν.re - 2 * σ₁) + (x / 2) ^ (ν.re - 2 * σ₂)) * |y| ^ (σ - 1 / 2) *
          (2 ^ E * |y| ^ (-(u - 1 / 2))) * Real.exp (π * |ν.im| / 2) := by
        gcongr
    _ = C * |y| ^ (2 * σ - ν.re - 1) := by rw [← hpow]; simp only [C]; ring


/-- The vertical lines `ℜt = σ < ½ℜν` (`σ` not a pole) are integrable, for `x > 0`. -/
theorem integrable_mbJ_vertical (ν : ℂ) {x : ℝ} (hx : 0 < x) {σ : ℝ} (hσ : 2 * σ - ν.re - 1 < -1)
    (hpole : ∀ m : ℕ, σ ≠ -m) :
    Integrable fun y : ℝ => mbJ ν x (σ + y * I) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  obtain ⟨T, C, hT, hC, hb⟩ := exists_bound_mbJ_vertical ν hx σ σ
  set p := 2 * σ - ν.re - 1
  have hcont : Continuous fun y : ℝ => mbJ ν x (σ + y * I) :=
    continuous_iff_continuousAt.2 fun y => (continuousAt_mbJ ν hx0 fun m h => hpole m (by
      have := congrArg re h; simpa using this)).comp (by fun_prop)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn hcont.continuousOn
  set M := max (C * 2 ^ (-p)) (max B 0 * (1 + T) ^ (-p))
  refine ((integrable_one_add_norm (E := ℝ) (r := -p) (by simp; linarith)).const_mul M).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have h1y : 0 < 1 + |y| := by positivity
  rw [Real.norm_eq_abs, Real.rpow_neg h1y.le]
  rcases le_or_gt T |y| with hy | hy
  · have hy1 : 1 ≤ |y| := hT.trans hy
    refine (hb σ ⟨le_rfl, le_rfl⟩ y hy).trans ?_
    have : |y| ^ p ≤ 2 ^ (-p) * (1 + |y|) ^ p := by
      calc |y| ^ p ≤ ((1 + |y|) / 2) ^ p :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        _ = 2 ^ (-p) * (1 + |y|) ^ p := by
            rw [Real.div_rpow h1y.le (by norm_num), Real.rpow_neg (by norm_num)]; ring
    calc C * |y| ^ p ≤ C * (2 ^ (-p) * (1 + |y|) ^ p) := mul_le_mul_of_nonneg_left this hC
      _ = C * 2 ^ (-p) * ((1 + |y|) ^ (-p))⁻¹ := by
          rw [Real.rpow_neg h1y.le, inv_inv]; ring
      _ ≤ M * ((1 + |y|) ^ (-p))⁻¹ := by
          gcongr; exact le_max_left _ _
  · have hyI : y ∈ Icc (-T) T := abs_le.1 hy.le
    have h1 := (hB y hyI).trans (le_max_left B 0)
    have h2 : 1 ≤ (1 + T) ^ (-p) * ((1 + |y|) ^ (-p))⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    calc ‖mbJ ν x (σ + y * I)‖ ≤ max B 0 * 1 := by rw [mul_one]; exact h1
      _ ≤ max B 0 * ((1 + T) ^ (-p) * ((1 + |y|) ^ (-p))⁻¹) :=
          mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
      _ = max B 0 * (1 + T) ^ (-p) * ((1 + |y|) ^ (-p))⁻¹ := by ring
      _ ≤ M * ((1 + |y|) ^ (-p))⁻¹ := by gcongr; exact le_max_right _ _


theorem prod_range_nat_sub_real (N : ℕ) : ∏ j ∈ Finset.range N, ((N : ℝ) - j) = N.factorial := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ', Nat.factorial_succ]
    push_cast
    simp only [add_sub_add_right_eq_sub, sub_zero]
    rw [ih]; ring

/-- Moving the line `ℜt = −½` left by `N`: `|f(t − N)| ≤ |f(t)| (x/2)^{2N}/(N!)²` (`ℜν > 0`). -/
theorem norm_mbJ_shift_le (ν : ℂ) (hν : 0 < ν.re) {x : ℝ} (hx : 0 < x) (N : ℕ) (y : ℝ) :
    ‖mbJ ν x (((-((N : ℝ) + 1 / 2) : ℝ) : ℂ) + y * I)‖ ≤
      ‖mbJ ν x (((-(1 / 2) : ℝ) : ℂ) + y * I)‖ * (((x / 2) ^ 2) ^ N / ((N.factorial : ℝ) ^ 2)) := by
  set t : ℂ := ((-(1 / 2) : ℝ) : ℂ) + y * I
  have ht : ((-((N : ℝ) + 1 / 2) : ℝ) : ℂ) + y * I = t - N := by simp only [t]; push_cast; ring
  rw [ht]
  have hx2 : 0 < x / 2 := by positivity
  -- `Γ(t) = P₁ Γ(t − N)`
  have hP1ne : ∀ j < N, t - N + j ≠ 0 := fun j hj h => by
    have h1 := congrArg re h
    have h2 : (t - N + j).re = -(1 / 2) - N + j := by simp [t]
    rw [h2, zero_re] at h1
    have hj' : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
    linarith
  have hΓ1 := Gamma_add_nat_eq_prod_mul (t - N) N hP1ne
  rw [sub_add_cancel] at hΓ1
  -- `Γ(ν − (t − N) + 1) = P₂ Γ(ν − t + 1)`
  have hre2 : ∀ j : ℕ, 0 < (ν - t + 1 + j).re := fun j => by
    simp [t]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hΓ2 := Gamma_add_nat_eq_prod_mul (ν - t + 1) N fun j _ h => by
    have := hre2 j; rw [h, zero_re] at this; exact lt_irrefl 0 this
  rw [show ν - t + 1 + N = ν - (t - N) + 1 by ring] at hΓ2
  have hP1 : (N.factorial : ℝ) ≤ ‖∏ j ∈ Finset.range N, (t - N + j)‖ := by
    rw [norm_prod, ← prod_range_nat_sub_real]
    refine Finset.prod_le_prod₀ (fun j hj => by
      have : (j : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hj
      linarith) fun j hj => ?_
    refine le_trans ?_ (abs_re_le_norm _)
    have : (j : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hj
    have hre : (t - N + j).re = -(1 / 2) - N + j := by simp [t]
    rw [hre, abs_of_neg (by linarith)]; linarith
  have hP2 : (N.factorial : ℝ) ≤ ‖∏ j ∈ Finset.range N, (ν - t + 1 + j)‖ := by
    rw [norm_prod, ← Finset.prod_range_add_one_eq_factorial]
    push_cast
    refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
    refine le_trans ?_ (re_le_norm _)
    simp [t]; linarith
  have hG1 : Gamma (ν - t + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hre2 0)
  have hF : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have hcp : ∀ w : ℂ, ‖((x : ℂ) / 2) ^ w‖ = (x / 2) ^ w.re := fun w => by
    rw [show ((x : ℂ) / 2) = ((x / 2 : ℝ) : ℂ) by push_cast; ring, norm_cpow_eq_rpow_re_of_pos hx2]
  have hP1pos : 0 < ‖∏ j ∈ Finset.range N, (t - N + j)‖ := lt_of_lt_of_le hF hP1
  have hP2pos : 0 < ‖∏ j ∈ Finset.range N, (ν - t + 1 + j)‖ := lt_of_lt_of_le hF hP2
  have hG1n : 0 < ‖Gamma (ν - t + 1)‖ := norm_pos_iff.2 hG1
  have hre : (ν - 2 * (t - N)).re = (ν - 2 * t).re + 2 * N := by simp; ring
  have hG0 : Gamma (t - N) = Gamma t / ∏ j ∈ Finset.range N, (t - N + j) := by
    rw [hΓ1, mul_div_cancel_left₀ _ (norm_pos_iff.1 hP1pos)]
  unfold mbJ
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, hcp, hcp, hΓ2, norm_mul, hG0,
    norm_div, hre, Real.rpow_add hx2, show (x / 2) ^ (2 * (N : ℝ)) = ((x / 2) ^ 2) ^ N by
      rw [Real.rpow_mul hx2.le, Real.rpow_two, Real.rpow_natCast]]
  have hxN : 0 ≤ ((x / 2) ^ 2) ^ N := by positivity
  calc ‖Gamma t‖ / ‖∏ j ∈ Finset.range N, (t - N + j)‖ * ((x / 2) ^ (ν - 2 * t).re * ((x / 2) ^ 2) ^ N) *
        (‖∏ j ∈ Finset.range N, (ν - t + 1 + j)‖ * ‖Gamma (ν - t + 1)‖)⁻¹
      = ‖Gamma t‖ * (x / 2) ^ (ν - 2 * t).re * ‖Gamma (ν - t + 1)‖⁻¹ *
          (((x / 2) ^ 2) ^ N / (‖∏ j ∈ Finset.range N, (t - N + j)‖ *
            ‖∏ j ∈ Finset.range N, (ν - t + 1 + j)‖)) := by
        field_simp
    _ ≤ ‖Gamma t‖ * (x / 2) ^ (ν - 2 * t).re * ‖Gamma (ν - t + 1)‖⁻¹ *
          (((x / 2) ^ 2) ^ N / ((N.factorial : ℝ) ^ 2)) := by
        gcongr
        rw [sq]; exact mul_le_mul hP1 hP2 hF.le hP1pos.le

/-- The horizontal sides `ℑt = ±T` of `[σ₁, σ₂] × [−T, T]` vanish as `T → ∞` (`2σ₂ < ℜν`). -/
theorem tendsto_mbJ_horizontal (ν : ℂ) {x : ℝ} (hx : 0 < x) {σ₁ σ₂ : ℝ} (h12 : σ₁ ≤ σ₂)
    (hσ : 2 * σ₂ - ν.re - 1 < 0) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    Tendsto (fun T : ℝ => ∫ σ in σ₁..σ₂, mbJ ν x (σ + (s * T : ℝ) * I)) atTop (𝓝 0) := by
  obtain ⟨T₁, C, hT₁, hC, hb⟩ := exists_bound_mbJ_vertical ν hx σ₁ σ₂
  set q := 2 * σ₂ - ν.re - 1
  refine squeeze_zero_norm' (a := fun T : ℝ => C * T ^ q * |σ₂ - σ₁|) ?_ ?_
  · filter_upwards [eventually_ge_atTop T₁] with T hT
    have hT1 : 1 ≤ T := hT₁.trans hT
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ' => ?_
    have hσI : σ ∈ Icc σ₁ σ₂ := by
      rw [uIoc_of_le h12] at hσ'; exact ⟨hσ'.1.le, hσ'.2⟩
    have habs : |s * T| = T := by
      rcases hs with rfl | rfl <;> simp [abs_of_pos (by linarith : (0 : ℝ) < T)]
    have := hb σ hσI (s * T) (by rw [habs]; exact hT)
    rw [habs] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith [hσI.2])
  · have := ((tendsto_rpow_neg_atTop (y := -q) (by linarith)).const_mul C).mul_const |σ₂ - σ₁|
    simp only [neg_neg, mul_zero, zero_mul] at this
    exact this


/-- **DLMF 10.9.22**: for `ℜν > 0`, `x > 0`,
`J_ν(x) = (2πi)⁻¹ ∫_{−i∞}^{i∞} Γ(−t) (½x)^{ν+2t} / Γ(ν + t + 1) dt`, along the line
`ℜt = −a` (`0 < a < ½ℜν`), which passes to the left of `t = 0, 1, 2, …`. -/
theorem dlmf_10_9_22 (ν : ℂ) (hν : 0 < ν.re) {x : ℝ} (hx : 0 < x) {a : ℝ} (ha : 0 < a)
    (haν : 2 * a < ν.re) :
    besselJ ν x = 1 / (2 * π * I) * (I * ∫ τ : ℝ, Gamma (-((-a : ℝ) + τ * I)) *
      ((x : ℂ) / 2) ^ (ν + 2 * ((-a : ℝ) + τ * I)) / Gamma (ν + ((-a : ℝ) + τ * I) + 1)) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  set F := mbJ ν (x : ℂ)
  have h0 : (2 * π * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero
  set S : ℕ → ℂ := fun N => ∑ k ∈ Finset.range (N + 1),
    (1 / 2 * (x : ℂ)) ^ ν * (besselC ν k * (1 / 4 * (x : ℂ) ^ 2) ^ k)
  set X : ℕ → ℝ := fun N => -((N : ℝ) + 1 / 2)
  have hIA : Integrable fun y : ℝ => F (a + y * I) :=
    integrable_mbJ_vertical ν hx (by linarith) fun m h => by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have hIH : Integrable fun y : ℝ => F (((-(1 / 2) : ℝ) : ℂ) + y * I) :=
    integrable_mbJ_vertical ν hx (by linarith) fun m h => by
      have hm : (m : ℝ) = 1 / 2 := by linarith
      rcases Nat.lt_or_ge m 1 with h1 | h1
      · have : m = 0 := by omega
        rw [this] at hm; norm_num at hm
      · have : (1 : ℝ) ≤ m := by exact_mod_cast h1
        linarith
  have hIL : ∀ N : ℕ, Integrable fun y : ℝ => F (((X N : ℝ) : ℂ) + y * I) := fun N =>
    (hIH.norm.mul_const (((x / 2) ^ 2) ^ N / ((N.factorial : ℝ) ^ 2))).mono'
      (continuous_iff_continuousAt.2 fun y => (continuousAt_mbJ ν hx0 fun m h => by
        have := congrArg re h; simp [X] at this
        have : (m : ℝ) = N + 1 / 2 := by linarith
        have h3 : ((m : ℤ) : ℝ) - N = 1 / 2 := by push_cast; linarith
        have h4 : ((m : ℤ) - N : ℤ) = ((m : ℤ) - N : ℤ) := rfl
        have : (0 : ℝ) < ((m : ℤ) - N : ℤ) ∧ (((m : ℤ) - N : ℤ) : ℝ) < 1 := by
          push_cast; constructor <;> linarith
        obtain ⟨h5, h6⟩ := this
        have h7 : (0 : ℤ) < (m : ℤ) - N := by exact_mod_cast h5
        have h8 : (m : ℤ) - N < 1 := by exact_mod_cast h6
        omega).comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun y => norm_mbJ_shift_le ν hν hx N y)
  -- step 1: for each `N`, `2πi S_N = i ∫ f(a + iy) − i ∫ f(X_N + iy)`
  have hstep : ∀ N : ℕ, 2 * π * I * S N =
      I * (∫ y : ℝ, F (a + y * I)) - I * ∫ y : ℝ, F (((X N : ℝ) : ℂ) + y * I) := by
    intro N
    have hR : ∀ᶠ T : ℝ in atTop, rectBoundary F ⟨X N, -T⟩ ⟨a, T⟩ = 2 * π * I * S N := by
      filter_upwards [eventually_gt_atTop 0] with T hT
      exact rect_mbJ ν hx0 hT ha N
    have hXa : X N ≤ a := by simp only [X]; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have hb := tendsto_mbJ_horizontal ν hx (σ₁ := X N) (σ₂ := a) hXa (by linarith) (-1) (Or.inr rfl)
    have ht := tendsto_mbJ_horizontal ν hx (σ₁ := X N) (σ₂ := a) hXa (by linarith) 1 (Or.inl rfl)
    have hr := intervalIntegral_tendsto_integral hIA tendsto_neg_atTop_atBot tendsto_id
    have hl := intervalIntegral_tendsto_integral (hIL N) tendsto_neg_atTop_atBot tendsto_id
    have hlim : Tendsto (fun T : ℝ => rectBoundary F ⟨X N, -T⟩ ⟨a, T⟩) atTop
        (𝓝 (0 - 0 + I * (∫ y : ℝ, F (a + y * I)) - I * ∫ y : ℝ, F (((X N : ℝ) : ℂ) + y * I))) := by
      refine (((hb.sub ht).add (hr.const_mul I)).sub (hl.const_mul I)).congr fun T => ?_
      rw [rectBoundary_strip]
      simp only [id]
      congr 3 <;> refine intervalIntegral.integral_congr fun σ _ => ?_ <;> congr 1 <;> push_cast <;>
        ring
    have := tendsto_nhds_unique (tendsto_const_nhds.congr' (hR.mono fun T h => h.symm)) hlim
    rw [this]; ring
  -- step 2: `N → ∞`
  have hsum : Tendsto S atTop (𝓝 (besselJ ν x)) := by
    have hs := ((besselC_entire ν).summable (1 / 4 * (x : ℂ) ^ 2)).hasSum.mul_left
      ((1 / 2 * (x : ℂ)) ^ ν)
    rw [← pseries, ← besselJ_eq_G] at hs
    exact hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hL0 : Tendsto (fun N : ℕ => ∫ y : ℝ, F (((X N : ℝ) : ℂ) + y * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun N : ℕ => ((x / 2) ^ 2) ^ N / N.factorial *
      ∫ y : ℝ, ‖F (((-(1 / 2) : ℝ) : ℂ) + y * I)‖) (Eventually.of_forall fun N => ?_) ?_
    · refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      refine integral_mono (hIL N).norm (hIH.norm.const_mul _) fun y => ?_
      refine (norm_mbJ_shift_le ν hν hx N y).trans ?_
      rw [mul_comm]
      gcongr
      · have : (1 : ℝ) ≤ N.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 N.factorial_ne_zero
        nlinarith
    · have := (FloorSemiring.tendsto_pow_div_factorial_atTop ((x / 2) ^ 2)).mul_const
        (∫ y : ℝ, ‖F (((-(1 / 2) : ℝ) : ℂ) + y * I)‖)
      simpa using this
  have hlim2 : Tendsto (fun N => 2 * π * I * S N) atTop
      (𝓝 (I * (∫ y : ℝ, F (a + y * I)) - I * 0)) := by
    simp_rw [hstep]; exact tendsto_const_nhds.sub (hL0.const_mul I)
  have he := tendsto_nhds_unique (hsum.const_mul (2 * π * I)) hlim2
  rw [mul_zero, sub_zero] at he
  -- step 3: back to the DLMF variable
  have hconv : ∫ τ : ℝ, Gamma (-((-a : ℝ) + τ * I)) * ((x : ℂ) / 2) ^ (ν + 2 * ((-a : ℝ) + τ * I)) /
      Gamma (ν + ((-a : ℝ) + τ * I) + 1) = ∫ y : ℝ, F (a + y * I) := by
    rw [← integral_neg_eq_self (fun y : ℝ => F (a + y * I))]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    simp only [F, mbJ]
    rw [div_eq_mul_inv]
    congr 2 <;> [congr 1; congr 1; congr 2] <;> push_cast <;> ring
  rw [hconv, eq_comm, one_div_mul_eq_div, div_eq_iff h0]
  linear_combination he.symm

end Azurite.DLMF
