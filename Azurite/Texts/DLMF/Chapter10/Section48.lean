/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section47Rec
public import Azurite.Texts.DLMF.Chapter10.Section26
public import Azurite.Texts.DLMF.Chapter10.Section21Chain
public import Azurite.Texts.DLMF.Chapter10.Section21Interlace

@[expose] public section

/-!
# DLMF §10.48: Graphs of the spherical Bessel functions

The section consists of seven figures. Formalized is what they display, for every `n` where possible
(real-valued `sphJr`, `sphYr`, `sphI1r`, `sphI2r`, `sphKr` on `x > 0`):

* **Figures 10.48.1–2** (`𝗃_n`, `𝗒_n`): values and limits at `0`, sign before the first zero, the zeros and their
  interlacing for consecutive `n`, decay, and the decreasing heights of successive extrema (`sph_extrema_lt`,
  Sonin's function `w² + w′²x²/(x² − n(n+1))`).
* **Figure 10.48.3**: `√(𝗃_n² + 𝗒_n²)` is an envelope, strictly decreasing from `∞`, and `∼ 1/x`.
* **Figure 10.48.4**: `√(𝗃_n′² + 𝗒_n′²)` is an envelope; for `n = 5` its square is a polynomial in `1/x²`
  (`sphN_five_sq`), and it is strictly decreasing from `∞`.
* **Figures 10.48.5–7**: `𝗂⁽¹⁾_n` increases, `𝗄_n` decreases from `∞` to `0`; `𝗂⁽²⁾_n = 𝗂⁽¹⁾_n + (−1)ⁿ(2/π)𝗄_n` has for even `n`
  exactly one minimum (it lies above `𝗂⁽¹⁾_n`), and for odd `n` increases from `−∞` to `∞` below `𝗂⁽¹⁾_n`, with one zero.
-/

open Complex Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Real-valued functions -/

/-- `𝗃_n(x)`, `x > 0`, as a real function. -/
noncomputable def sphJr (n : ℕ) (x : ℝ) : ℝ := (sphJ n x).re
/-- `𝗒_n(x)`. -/
noncomputable def sphYr (n : ℕ) (x : ℝ) : ℝ := (sphY n x).re
/-- `𝗂⁽¹⁾_n(x)`. -/
noncomputable def sphI1r (n : ℕ) (x : ℝ) : ℝ := (sphI1 n x).re
/-- `𝗂⁽²⁾_n(x)`. -/
noncomputable def sphI2r (n : ℕ) (x : ℝ) : ℝ := (sphI2 n x).re
/-- `𝗄_n(x)`. -/
noncomputable def sphKr (n : ℕ) (x : ℝ) : ℝ := (sphK n x).re

/-- `√(½π/x)`. -/
noncomputable def sphPreR (x : ℝ) : ℝ := √(π / 2 / x)

theorem sphPreR_pos {x : ℝ} (hx : 0 < x) : 0 < sphPreR x := Real.sqrt_pos.2 (by positivity)

theorem sphPre_ofReal {x : ℝ} (hx : 0 < x) : sphPre x = (sphPreR x : ℂ) := by
  rw [sphPre_eq (by rw [arg_ofReal_of_nonneg hx.le]; exact Real.pi_pos.ne), sphPreR, Real.sqrt_eq_rpow,
    ofReal_cpow (by positivity)]
  push_cast; ring_nf

theorem sphPreR_strictAntiOn : StrictAntiOn sphPreR (Ioi 0) := fun x (hx : 0 < x) y (hy : 0 < y) h =>
  Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_left (by positivity) hx h)

theorem cast_half (n : ℕ) : (n : ℂ) + 1 / 2 = ((n + 1 / 2 : ℝ) : ℂ) := by push_cast; ring

theorem half_nonneg (n : ℕ) : (0 : ℝ) ≤ n + 1 / 2 := by positivity

theorem sphJ_ofReal (n : ℕ) {x : ℝ} (hx : 0 < x) : sphJ n x = ((sphPreR x * besselJr (n + 1 / 2) x : ℝ) : ℂ) := by
  have h : besselJ ((n + 1 / 2 : ℝ) : ℂ) x = (besselJr (n + 1 / 2) x : ℂ) :=
    Complex.ext rfl (by rw [ofReal_im]; exact besselJ_ofReal_im _ hx)
  rw [(dlmf_10_47_3 n (ofReal_ne_zero.2 hx.ne')).1, sphPre_ofReal hx, cast_half, h, ofReal_mul]

theorem sphY_ofReal (n : ℕ) {x : ℝ} (hx : 0 < x) : sphY n x = ((sphPreR x * besselYr (n + 1 / 2) x : ℝ) : ℂ) := by
  have h : besselY ((n + 1 / 2 : ℝ) : ℂ) x = (besselYr (n + 1 / 2) x : ℂ) :=
    Complex.ext rfl (by rw [ofReal_im]; exact besselY_ofReal_im _ hx)
  rw [sphY, sphPre_ofReal hx, cast_half, h, ofReal_mul]

theorem sphI1_ofReal (n : ℕ) {x : ℝ} (hx : 0 < x) :
    sphI1 n x = ((sphPreR x * besselIr (n + 1 / 2) x : ℝ) : ℂ) := by
  rw [dlmf_10_47_7 n (ofReal_ne_zero.2 hx.ne'), sphPre_ofReal hx, cast_half, ← besselIr_eq _ hx, ofReal_mul]

theorem sphK_ofReal (n : ℕ) {x : ℝ} (hx : 0 < x) :
    sphK n x = ((sphPreR x * besselKr (n + 1 / 2) x : ℝ) : ℂ) := by
  rw [sphK, sphPre_ofReal hx, cast_half, ← besselKr_eq _ hx, ofReal_mul]

theorem sphJr_eq (n : ℕ) {x : ℝ} (hx : 0 < x) : sphJr n x = sphPreR x * besselJr (n + 1 / 2) x := by
  rw [sphJr, sphJ_ofReal n hx, ofReal_re]

theorem sphYr_eq (n : ℕ) {x : ℝ} (hx : 0 < x) : sphYr n x = sphPreR x * besselYr (n + 1 / 2) x := by
  rw [sphYr, sphY_ofReal n hx, ofReal_re]

theorem sphI1r_eq (n : ℕ) {x : ℝ} (hx : 0 < x) : sphI1r n x = sphPreR x * besselIr (n + 1 / 2) x := by
  rw [sphI1r, sphI1_ofReal n hx, ofReal_re]

theorem sphKr_eq (n : ℕ) {x : ℝ} (hx : 0 < x) : sphKr n x = sphPreR x * besselKr (n + 1 / 2) x := by
  rw [sphKr, sphK_ofReal n hx, ofReal_re]

theorem sphJ_eq_sphJr (n : ℕ) {x : ℝ} (hx : 0 < x) : sphJ n x = (sphJr n x : ℂ) := by
  rw [sphJr_eq n hx, sphJ_ofReal n hx]

theorem sphY_eq_sphYr (n : ℕ) {x : ℝ} (hx : 0 < x) : sphY n x = (sphYr n x : ℂ) := by
  rw [sphYr_eq n hx, sphY_ofReal n hx]

theorem sphI1_eq_sphI1r (n : ℕ) {x : ℝ} (hx : 0 < x) : sphI1 n x = (sphI1r n x : ℂ) := by
  rw [sphI1r_eq n hx, sphI1_ofReal n hx]

theorem sphK_eq_sphKr (n : ℕ) {x : ℝ} (hx : 0 < x) : sphK n x = (sphKr n x : ℂ) := by
  rw [sphKr_eq n hx, sphK_ofReal n hx]

/-- `𝗂⁽²⁾_n = 𝗂⁽¹⁾_n + (−1)ⁿ(2/π)𝗄_n` (10.47.11). -/
theorem sphI2_eq_add (n : ℕ) {z : ℂ} (hz : z ≠ 0) : sphI2 n z = sphI1 n z + (-1) ^ n * (2 / π) * sphK n z := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [dlmf_10_47_11 n hz, pow_succ]
  field_simp
  linear_combination (sphI1 n z - sphI2 n z) * neg_one_pow_sq n

theorem sphI2r_eq (n : ℕ) {x : ℝ} (hx : 0 < x) :
    sphI2r n x = sphI1r n x + (-1) ^ n * (2 / π) * sphKr n x := by
  have h : sphI2 n x = ((sphI1r n x + (-1) ^ n * (2 / π) * sphKr n x : ℝ) : ℂ) := by
    rw [sphI2_eq_add n (ofReal_ne_zero.2 hx.ne'), sphI1_eq_sphI1r n hx, sphK_eq_sphKr n hx]; push_cast; rfl
  rw [sphI2r, h, ofReal_re]

/-! ### Derivatives of real parts -/

/-- For a solution `w` of `w″ + (2/z)w′ + g w = 0`, `g(x)` real, the real part on `x > 0` solves the same equation. -/
theorem re_sph_ode {g w : ℂ → ℂ} {γ : ℝ → ℝ} (hg : ∀ x : ℝ, 0 < x → g x = γ x)
    (hw : IsODESolution {0}ᶜ (fun z => 2 / z) g w) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => (w x).re) (deriv w x).re x ∧
    HasDerivAt (fun x : ℝ => (deriv w x).re) (-(2 / x * (deriv w x).re + γ x * (w x).re)) x := by
  have h := hw.hasDerivAt isOpen_compl_singleton (z := (x : ℂ)) (ofReal_ne_zero.2 hx.ne')
  refine ⟨hasDerivAt_re_comp h.1, (hasDerivAt_re_comp h.2).congr_deriv ?_⟩
  rw [hg x hx, show (2 / (x : ℂ)) = ((2 / x : ℝ) : ℂ) by push_cast; rfl, neg_re, add_re, re_ofReal_mul, re_ofReal_mul]

theorem re_sphBessel {n : ℕ} {w : ℂ → ℂ} (hw : IsSphBesselSol n w) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => (w x).re) (deriv w x).re x ∧
    HasDerivAt (fun x : ℝ => (deriv w x).re)
      (-(2 / x * (deriv w x).re + (1 - n * (n + 1) / x ^ 2) * (w x).re)) x :=
  re_sph_ode (γ := fun x => 1 - n * (n + 1) / x ^ 2) (fun x _ => by push_cast; rfl) hw hx

theorem hasDerivAt_sphJr (n : ℕ) {x : ℝ} (hx : 0 < x) : HasDerivAt (sphJr n) (deriv (sphJ n) x).re x :=
  (re_sphBessel (isSphBesselSol_sph n).1 hx).1

theorem hasDerivAt_sphYr (n : ℕ) {x : ℝ} (hx : 0 < x) : HasDerivAt (sphYr n) (deriv (sphY n) x).re x :=
  (re_sphBessel (isSphBesselSol_sph n).2.1 hx).1

/-! ### Figures 10.48.1, 10.48.2 -/

/-- **Figure 10.48.1**: `𝗃_0(0) = 1`, `𝗃_n(0) = 0` for `n ≥ 1`. -/
theorem dlmf_figure_10_48_1_zero : sphJr 0 0 = 1 ∧ ∀ n : ℕ, sphJr (n + 1) 0 = 0 := by simp [sphJr, sphJ]

/-- **Figure 10.48.1**: `𝗃_n > 0` before its first positive zero `j_{n+½,1}`. -/
theorem sphJr_pos_of_lt (n : ℕ) {x : ℝ} (hx : 0 < x) (h : x < besselJZero (n + 1 / 2) 1) : 0 < sphJr n x := by
  rw [sphJr_eq n hx]; exact mul_pos (sphPreR_pos hx) (besselJr_pos_of_lt (half_nonneg n) hx h)

/-- **Figure 10.48.2**: `𝗒_n < 0` before its first positive zero `y_{n+½,1}`. -/
theorem sphYr_neg_of_lt (n : ℕ) {x : ℝ} (hx : 0 < x) (h : x < besselYZero (n + 1 / 2) 1) : sphYr n x < 0 := by
  rw [sphYr_eq n hx]; exact mul_neg_of_pos_of_neg (sphPreR_pos hx) (besselYr_neg_of_lt (half_nonneg n) hx h)

/-- **Figures 10.48.1, 10.48.2**: the positive zeros of `𝗃_n`, `𝗒_n` are `j_{n+½,m}`, `y_{n+½,m}`, `m ≥ 1`. -/
theorem sphJr_sphYr_zeros (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (sphJr n x = 0 ↔ ∃ m : ℕ, 1 ≤ m ∧ x = besselJZero (n + 1 / 2) m) ∧
    (sphYr n x = 0 ↔ ∃ m : ℕ, 1 ≤ m ∧ x = besselYZero (n + 1 / 2) m) := by
  have hJ := dlmf_10_21_i_J (half_nonneg n)
  have hY := dlmf_10_21_i_Y (half_nonneg n)
  rw [sphJr_eq n hx, sphYr_eq n hx, mul_eq_zero, mul_eq_zero, or_iff_right (sphPreR_pos hx).ne',
    or_iff_right (sphPreR_pos hx).ne', ← besselJ_ofReal_eq_zero_iff hx, ← besselY_ofReal_eq_zero_iff hx]
  exact ⟨⟨hJ.2.2 x hx, fun ⟨m, hm, h⟩ => h ▸ (hJ.1 m hm).2⟩, ⟨hY.2.2 x hx, fun ⟨m, hm, h⟩ => h ▸ (hY.1 m hm).2⟩⟩

/-- **Figures 10.48.1, 10.48.2**: the zeros of `𝗃_n` and `𝗃_{n+1}`, and of `𝗒_n` and `𝗒_{n+1}`, interlace. -/
theorem sph_zeros_interlace (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (besselJZero (n + 1 / 2) m < besselJZero ((n + 1 : ℕ) + 1 / 2) m ∧
      besselJZero ((n + 1 : ℕ) + 1 / 2) m < besselJZero (n + 1 / 2) (m + 1)) ∧
    (besselYZero (n + 1 / 2) m < besselYZero ((n + 1 : ℕ) + 1 / 2) m ∧
      besselYZero ((n + 1 : ℕ) + 1 / 2) m < besselYZero (n + 1 / 2) (m + 1)) := by
  have h := dlmf_10_21_2 (half_nonneg n)
  rw [show ((n + 1 : ℕ) : ℝ) + 1 / 2 = n + 1 / 2 + 1 by push_cast; ring]
  exact ⟨h.1 m hm, h.2 m hm⟩

/-- `x → 0+` on the real axis, in `ℂ`. -/
theorem tendsto_ofReal_nhdsGT_punctured : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun x (hx : 0 < x) =>
    ofReal_ne_zero.2 hx.ne'⟩
  exact (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds

/-- **Figure 10.48.2**: `𝗒_n(x) → −∞` as `x → 0+`. -/
theorem tendsto_sphYr_zero (n : ℕ) : Tendsto (sphYr n) (𝓝[>] 0) atBot := by
  have h := (continuous_re.tendsto _).comp ((sphY_sphK_at_zero n).1.comp tendsto_ofReal_nhdsGT_punctured)
  have hc : (-(2 ^ n * Gamma (n + 1 / 2) / ((√π : ℝ) : ℂ))).re < 0 := by
    have e : -(2 ^ n * Gamma (n + 1 / 2) / ((√π : ℝ) : ℂ)) =
        ((-(2 ^ n * Real.Gamma (n + 1 / 2) / √π) : ℝ) : ℂ) := by
      rw [cast_half, Complex.Gamma_ofReal]; push_cast; rfl
    rw [e, ofReal_re, neg_lt_zero]
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < n + 1 / 2 by positivity)
    have := Real.sqrt_pos.2 Real.pi_pos
    positivity
  have hp : Tendsto (fun x : ℝ => (x ^ (n + 1))⁻¹) (𝓝[>] 0) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall
      fun x (hx : 0 < x) => pow_pos hx _⟩)
    exact ((continuous_pow (n + 1)).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine (h.neg_mul_atTop hc hp).congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) => ?_)
  have := pow_pos hx (n + 1)
  simp only [Function.comp, sphYr]
  rw [← ofReal_pow, re_ofReal_mul]
  field_simp

/-- Sonin's function `w² + w′²x²/(x² − N)` is nonincreasing for `x² > N ≥ 0` when `x²w″ + 2xw′ + (x² − N)w = 0`, so the
values of `|w|` at successive critical points decrease. -/
theorem sonin_lt {u u1 : ℝ → ℝ} {N : ℝ} (hN : 0 ≤ N) (h1 : ∀ x, 0 < x → HasDerivAt u (u1 x) x)
    (h2 : ∀ x, 0 < x → HasDerivAt u1 (-(2 / x * u1 x + (1 - N / x ^ 2) * u x)) x) {x y : ℝ} (hx : 0 < x)
    (hxN : N < x ^ 2) (hxy : x < y) (hcx : u1 x = 0) (hcy : u1 y = 0) (hux : u x ≠ 0) : |u y| < |u x| := by
  have hq : ∀ t, x ≤ t → 0 < t ^ 2 - N := fun t ht => by nlinarith
  set E : ℝ → ℝ := fun t => u t ^ 2 + u1 t ^ 2 * (t ^ 2 / (t ^ 2 - N)) with hE
  have hd : ∀ t, x ≤ t → HasDerivAt E (-(u1 t ^ 2 * (4 * t / (t ^ 2 - N) + 2 * t * N / (t ^ 2 - N) ^ 2))) t := by
    intro t ht
    have ht0 : 0 < t := hx.trans_le ht
    have hqt := (hq t ht).ne'
    have h := ((h1 t ht0).pow 2).add (((h2 t ht0).pow 2).mul (((hasDerivAt_id t).pow 2).div
      (((hasDerivAt_id t).pow 2).sub_const N) hqt))
    refine h.congr_deriv ?_
    simp only [Pi.div_apply, Pi.pow_apply, id]
    push_cast
    field_simp
    ring
  have hanti : AntitoneOn E (Icc x y) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc x y) (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht).1).differentiableAt.differentiableWithinAt) fun t ht => ?_
    have ht' := (interior_subset ht).1
    rw [(hd t ht').deriv, neg_nonpos]
    have := hq t ht'
    have : 0 < t := hx.trans_le ht'
    positivity
  have hEx : E x = u x ^ 2 := by simp [hE, hcx]
  have hEy : E y = u y ^ 2 := by simp [hE, hcy]
  have hle : u y ^ 2 ≤ u x ^ 2 := by
    rw [← hEx, ← hEy]; exact hanti (left_mem_Icc.2 hxy.le) (right_mem_Icc.2 hxy.le) hxy.le
  refine sq_lt_sq.1 (lt_of_le_of_ne hle fun heq => hux ?_)
  -- equality forces `E` constant, `w′ = 0` and then `w = 0`
  have hconst : ∀ t ∈ Icc x y, E t = E x := fun t ht => le_antisymm (hanti (left_mem_Icc.2 hxy.le) ht ht.1)
    (by rw [hEx, ← heq, ← hEy]; exact hanti ht (right_mem_Icc.2 hxy.le) ht.2)
  have hu1 : ∀ t ∈ Ioo x y, u1 t = 0 := fun t ht => by
    have he : E =ᶠ[𝓝 t] fun _ => E x := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs =>
      hconst s (Ioo_subset_Icc_self hs)
    have h0 := (hd t ht.1.le).deriv
    rw [he.deriv_eq, deriv_const] at h0
    have hqt := hq t ht.1.le
    have ht0 : 0 < t := hx.trans ht.1
    have hp : 0 < 4 * t / (t ^ 2 - N) + 2 * t * N / (t ^ 2 - N) ^ 2 := by positivity
    have h3 : u1 t ^ 2 * (4 * t / (t ^ 2 - N) + 2 * t * N / (t ^ 2 - N) ^ 2) = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h3).resolve_right hp.ne')
  set m := (x + y) / 2
  have hm : m ∈ Ioo x y := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  have hm0 : 0 < m := hx.trans hm.1
  have he : u1 =ᶠ[𝓝 m] fun _ => 0 := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hm) hu1
  have h0 := (h2 m hm0).deriv
  rw [he.deriv_eq, deriv_const, hu1 m hm] at h0
  have hqm := hq m hm.1.le
  have hum : u m = 0 := by
    have h3 : (1 - N / m ^ 2) * u m = 0 := by linarith
    refine (mul_eq_zero.1 h3).resolve_left fun h4 => hqm.ne' ?_
    field_simp at h4; linarith
  have h5 := hconst m (Ioo_subset_Icc_self hm)
  rw [hEx] at h5
  simp only [hE, hum, hu1 m hm] at h5
  exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith : u x ^ 2 = 0)

/-- `𝗃_n′ > 0` on `0 < x ≤ n + ½`, `n ≥ 1`: the first maximum lies beyond the turning point `√(n(n + 1))`. -/
theorem deriv_sphJ_pos {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) (hxn : x ^ 2 ≤ n * (n + 1)) :
    0 < (deriv (sphJ n) x).re := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hz1 : (n : ℝ) + 1 / 2 < besselJZero (n + 1 / 2) 1 := by
    have h := dlmf_10_21_3 (half_nonneg n)
    have h1 := h.2 1 le_rfl
    linarith [h.1, h1.1, h1.2.1, h1.2.2.1]
  have hlt : x < n + 1 / 2 := by nlinarith
  set g : ℝ → ℝ := fun t => t ^ 2 * (deriv (sphJ n) t).re with hg
  have hgd : ∀ t, 0 < t → HasDerivAt g ((n * (n + 1) - t ^ 2) * sphJr n t) t := fun t ht => by
    refine (((hasDerivAt_id t).pow 2).mul (re_sphBessel (isSphBesselSol_sph n).1 ht).2).congr_deriv ?_
    simp only [Pi.pow_apply, id, sphJr]
    push_cast; field_simp; ring
  have hdc : Continuous fun t : ℝ => (deriv (sphJ n) (t : ℂ)).re :=
    continuous_re.comp ((((sphJ_entire n).contDiff (n := 1)).continuous_deriv le_rfl).comp continuous_ofReal)
  have hgc : Continuous g := (continuous_pow 2).mul hdc
  have hmono : StrictMonoOn g (Icc 0 x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x) hgc.continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hgd t ht.1).deriv]
    have h1 := sphJr_pos_of_lt n ht.1 (ht.2.trans (hlt.trans hz1))
    have : t ^ 2 < x ^ 2 := pow_lt_pow_left₀ ht.2 ht.1.le two_ne_zero
    exact mul_pos (by linarith) h1
  have h := hmono (left_mem_Icc.2 hx.le) (right_mem_Icc.2 hx.le) hx
  simp only [hg] at h
  rw [zero_pow two_ne_zero, zero_mul] at h
  exact (mul_pos_iff_of_pos_left (by positivity)).1 h

/-- `𝗃_n` and `𝗃_n′` have no common positive zero; likewise `𝗒_n`. -/
theorem sphJr_sphYr_ne_zero_of_critical (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (deriv (sphJr n) x = 0 → sphJr n x ≠ 0) ∧ (deriv (sphYr n) x = 0 → sphYr n x ≠ 0) := by
  have hzs : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane hx
  have hp := sphPreR_pos hx
  have hpd : HasDerivAt sphPreR (deriv sphPreR x) x := by
    refine DifferentiableAt.hasDerivAt ?_
    exact ((differentiableAt_const _).div differentiableAt_id hx.ne').sqrt (div_pos (by positivity) hx).ne'
  have key : ∀ {f : ℝ → ℝ} {s : ℝ → ℝ} {d : ℝ}, (∀ t, 0 < t → s t = sphPreR t * f t) → HasDerivAt f d x → d ≠ 0 ∨ f x ≠ 0 →
      deriv s x = 0 → s x ≠ 0 := by
    intro f s d hs hf hne h0 h1
    have hfx : f x = 0 := by
      rw [hs x hx] at h1; exact (mul_eq_zero.1 h1).resolve_left hp.ne'
    have he : s =ᶠ[𝓝 x] fun t => sphPreR t * f t := (eventually_gt_nhds hx).mono hs
    have hm : HasDerivAt (fun t => sphPreR t * f t) _ x := hpd.mul hf
    rw [he.deriv_eq, hm.deriv, hfx, mul_zero, zero_add] at h0
    exact hne.elim (fun h => h ((mul_eq_zero.1 h0).resolve_left hp.ne')) fun h => h hfx
  constructor
  · refine key (fun t ht => sphJr_eq n ht) (hasDerivAt_besselJr (n + 1 / 2) hx) ?_
    by_contra h
    push Not at h
    have h1 := (dlmf_10_21_i_simple (A := 1) (B := 0) (Or.inl one_ne_zero) ((n + 1 / 2 : ℝ) : ℂ) hzs).1
    rw [show cylinderC 1 0 ((n + 1 / 2 : ℝ) : ℂ) = besselJ ((n + 1 / 2 : ℝ) : ℂ) from
      funext fun z => (cylinderC_besselJ _ z).symm] at h1
    refine h1 ((besselJ_ofReal_eq_zero_iff hx).2 h.2) (Complex.ext h.1 ?_)
    exact deriv_besselJ_ofReal_im _ hx
  · refine key (fun t ht => sphYr_eq n ht) (hasDerivAt_besselYr (n + 1 / 2) hx) ?_
    by_contra h
    push Not at h
    have h1 := (dlmf_10_21_i_simple (A := 0) (B := 1) (Or.inr one_ne_zero) ((n + 1 / 2 : ℝ) : ℂ) hzs).1
    rw [show cylinderC 0 1 ((n + 1 / 2 : ℝ) : ℂ) = besselY ((n + 1 / 2 : ℝ) : ℂ) from
      funext fun z => (cylinderC_besselY _ z).symm] at h1
    refine h1 ((besselY_ofReal_eq_zero_iff hx).2 h.2) (Complex.ext h.1 ?_)
    exact deriv_besselY_ofReal_im _ hx

/-- **Figures 10.48.1, 10.48.2**: the heights `|𝗃_n|` at successive positive extrema decrease; so do those of `𝗒_n`
beyond the turning point, `x² > n(n + 1)`. -/
theorem sph_extrema_lt (n : ℕ) {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    (deriv (sphJr n) x = 0 → deriv (sphJr n) y = 0 → |sphJr n y| < |sphJr n x|) ∧
    (n * (n + 1) < x ^ 2 → deriv (sphYr n) x = 0 → deriv (sphYr n) y = 0 → |sphYr n y| < |sphYr n x|) := by
  have hy := hx.trans hxy
  have hN : (0 : ℝ) ≤ n * (n + 1) := by positivity
  have hne := sphJr_sphYr_ne_zero_of_critical n hx
  refine ⟨fun h1 h2 => ?_, fun hxN h1 h2 => ?_⟩
  · have hxN : (n * (n + 1) : ℝ) < x ^ 2 := by
      by_contra hle
      push Not at hle
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [Nat.cast_zero, zero_mul] at hle; nlinarith [pow_pos hx 2]
      · have := deriv_sphJ_pos hn hx hle
        rw [(hasDerivAt_sphJr n hx).deriv] at h1; linarith
    refine sonin_lt hN (fun t ht => hasDerivAt_sphJr n ht)
      (fun t ht => (re_sphBessel (isSphBesselSol_sph n).1 ht).2) hx hxN hxy ?_ ?_ (hne.1 h1)
    · rw [← (hasDerivAt_sphJr n hx).deriv]; exact h1
    · rw [← (hasDerivAt_sphJr n hy).deriv]; exact h2
  · refine sonin_lt hN (fun t ht => hasDerivAt_sphYr n ht)
      (fun t ht => (re_sphBessel (isSphBesselSol_sph n).2.1 ht).2) hx hxN hxy ?_ ?_ (hne.2 h1)
    · rw [← (hasDerivAt_sphYr n hx).deriv]; exact h1
    · rw [← (hasDerivAt_sphYr n hy).deriv]; exact h2

/-! ### Figure 10.48.3 -/

/-- `√(𝗃_n²(x) + 𝗒_n²(x))`. -/
noncomputable def sphM (n : ℕ) (x : ℝ) : ℝ := √(sphJr n x ^ 2 + sphYr n x ^ 2)

theorem sphM_eq (n : ℕ) {x : ℝ} (hx : 0 < x) : sphM n x = sphPreR x * besselM (n + 1 / 2) x := by
  rw [sphM, sphJr_eq n hx, sphYr_eq n hx, besselM, ← Real.sqrt_sq (sphPreR_pos hx).le,
    ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sphPreR_pos hx).le, besselJr, besselYr]
  congr 1; ring

theorem sphM_eq_norm (n : ℕ) {x : ℝ} (hx : 0 < x) : sphM n x = ‖sphH1 n x‖ := by
  rw [(dlmf_10_47_10 n (ofReal_ne_zero.2 hx.ne')).1, sphJ_eq_sphJr n hx, sphY_eq_sphYr n hx, mul_comm I,
    Complex.norm_add_mul_I, sphM]

/-- **Figure 10.48.3**: `±√(𝗃_n² + 𝗒_n²)` is an envelope of `𝗃_n`, `𝗒_n`. -/
theorem sphM_envelope (n : ℕ) (x : ℝ) : |sphJr n x| ≤ sphM n x ∧ |sphYr n x| ≤ sphM n x :=
  ⟨Real.abs_le_sqrt (by nlinarith [sq_nonneg (sphYr n x)]), Real.abs_le_sqrt (by nlinarith [sq_nonneg (sphJr n x)])⟩

/-- **Figure 10.48.3**: `√(𝗃_n² + 𝗒_n²)` is strictly decreasing. -/
theorem sphM_strictAntiOn (n : ℕ) : StrictAntiOn (sphM n) (Ioi 0) := fun x (hx : 0 < x) y (hy : 0 < y) h => by
  rw [sphM_eq n hx, sphM_eq n hy]
  exact mul_lt_mul'' (sphPreR_strictAntiOn hx hy h) (strictAntiOn_besselM _ hx hy h) (sphPreR_pos hy).le
    (besselM_pos _ hy).le

theorem tendsto_ofReal_cobounded : Tendsto (fun x : ℝ => (x : ℂ)) atTop (Bornology.cobounded ℂ) :=
  tendsto_norm_atTop_iff_cobounded.1 (tendsto_abs_atTop_atTop.congr fun x => by rw [norm_real, Real.norm_eq_abs])

/-- **Figure 10.48.3**: `√(𝗃_n² + 𝗒_n²) → ∞` as `x → 0+`; `x√(𝗃_n² + 𝗒_n²) → 1` as `x → ∞`. -/
theorem sphM_limits (n : ℕ) :
    Tendsto (sphM n) (𝓝[>] 0) atTop ∧ Tendsto (fun x => x * sphM n x) atTop (𝓝 1) := by
  constructor
  · exact tendsto_atTop_mono (fun x => (sphM_envelope n x).2) (tendsto_abs_atBot_atTop.comp (tendsto_sphYr_zero n))
  · have h := ((sphH1_at_infty n).comp tendsto_ofReal_cobounded).norm
    rw [norm_zpow, norm_I, one_zpow] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have he : ‖cexp (-(I * x))‖ = 1 := by
      rw [show -(I * (x : ℂ)) = ((-x : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
    rw [Function.comp, norm_mul, norm_mul, he, mul_one, norm_real, Real.norm_of_nonneg hx.le, sphM_eq_norm n hx]

/-- **Figures 10.48.1–10.48.3**: `𝗃_n(x), 𝗒_n(x), √(𝗃_n² + 𝗒_n²) → 0` as `x → ∞`. -/
theorem tendsto_sph_atTop (n : ℕ) :
    Tendsto (sphM n) atTop (𝓝 0) ∧ Tendsto (sphJr n) atTop (𝓝 0) ∧ Tendsto (sphYr n) atTop (𝓝 0) := by
  have h : Tendsto (sphM n) atTop (𝓝 0) := by
    have h1 := (sphM_limits n).2.mul tendsto_inv_atTop_zero
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    field_simp
  exact ⟨h, squeeze_zero_norm (fun x => (sphM_envelope n x).1) h, squeeze_zero_norm (fun x => (sphM_envelope n x).2) h⟩

/-! ### Figure 10.48.4 -/

/-- `√(𝗃_n′²(x) + 𝗒_n′²(x))`. -/
noncomputable def sphN (n : ℕ) (x : ℝ) : ℝ := √(deriv (sphJr n) x ^ 2 + deriv (sphYr n) x ^ 2)

/-- **Figure 10.48.4**: `±√(𝗃_n′² + 𝗒_n′²)` is an envelope of `𝗃_n′`, `𝗒_n′`. -/
theorem sphN_envelope (n : ℕ) (x : ℝ) : |deriv (sphJr n) x| ≤ sphN n x ∧ |deriv (sphYr n) x| ≤ sphN n x :=
  ⟨Real.abs_le_sqrt (by nlinarith [sq_nonneg (deriv (sphYr n) x)]),
    Real.abs_le_sqrt (by nlinarith [sq_nonneg (deriv (sphJr n) x)])⟩

/-- `(2n + 3)𝗒_{n+1} = z(𝗒_n + 𝗒_{n+2})`, `z ≠ 0`. -/
theorem sphY_rec (n : ℕ) {z : ℂ} (hz : z ≠ 0) : (2 * n + 3) * sphY (n + 1) z = z * (sphY n z + sphY (n + 2) z) := by
  have h := sphW_rec (-n - 2) hz
  simp only [sphY_eq]
  push_cast at h ⊢
  rw [show -(n : ℤ) - 2 - 1 = -((n : ℤ) + 2) - 1 by ring, show -(n : ℤ) - 2 + 1 = -(n : ℤ) - 1 by ring] at h
  rw [show -((n : ℤ) + 1) - 1 = -(n : ℤ) - 2 by ring]
  linear_combination ((-1) ^ n) * h

/-- `𝗒_{n+1}′ = 𝗒_n − (n + 2)𝗒_{n+1}/z`, `z ≠ 0`. -/
theorem hasDerivAt_sphY_succ (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (sphY (n + 1)) (sphY n z - (n + 2) / z * sphY (n + 1) z) z := by
  have h := (hasDerivAt_sphW (-(n + 1 : ℕ) - 1) hz).const_mul ((-1 : ℂ) ^ (n + 1 + 1))
  rw [sphW1_eq _ hz] at h
  rw [show sphY (n + 1) = fun z => (-1) ^ (n + 1 + 1) * sphW (-(n + 1 : ℕ) - 1) z from funext (sphY_eq (n + 1))]
  refine h.congr_deriv ?_
  rw [sphY_eq, show -((n + 1 : ℕ) : ℤ) - 1 + 1 = -(n : ℤ) - 1 by push_cast; ring]
  push_cast; ring

theorem mul_sphY_zero (z : ℂ) (hz : z ≠ 0) : z * sphY 0 z = -Complex.cos z := by
  have h1 := mul_sphJ_one z
  have h := sphW_rec 0 hz
  have h2 := sphJ_eq 1 z
  have h3 := sphJ_eq 0 z
  rw [sphY_eq]
  push_cast at h h2 h3 ⊢
  rw [h2, h3] at h1
  simp only [zero_add, mul_zero, one_mul, pow_one] at h ⊢
  linear_combination h1 - h

theorem mul_sphY_one {z : ℂ} (hz : z ≠ 0) : z * sphY 1 z = sphY 0 z - Complex.sin z := by
  have h := sphW_rec (-1) hz
  have h1 := mul_sphJ_zero z
  rw [sphJ_eq] at h1
  rw [sphY_eq, sphY_eq]
  push_cast at h h1 ⊢
  simp only [pow_one] at h ⊢
  linear_combination h - h1

/-- `𝗃_5′² + 𝗒_5′²` as a polynomial in `t = 1/x²`. -/
noncomputable def sphN5poly (t : ℝ) : ℝ :=
  32148900 * t ^ 7 + 2381400 * t ^ 6 + 86625 * t ^ 5 + 1575 * t ^ 4 - 45 * t ^ 3 - 14 * t ^ 2 + t

/-- `(𝗃_4 − (6/z)𝗃_5)² + (𝗒_4 − (6/z)𝗒_5)²` in closed form. -/
theorem sphN_five_complex {z : ℂ} (hz : z ≠ 0) :
    (sphJ 4 z - 6 / z * sphJ 5 z) ^ 2 + (sphY 4 z - 6 / z * sphY 5 z) ^ 2 =
      32148900 / z ^ 14 + 2381400 / z ^ 12 + 86625 / z ^ 10 + 1575 / z ^ 8 - 45 / z ^ 6 - 14 / z ^ 4 + 1 / z ^ 2 := by
  have hsc := Complex.sin_sq_add_cos_sq z
  have j0 : sphJ 0 z = Complex.sin z / z := by rw [eq_div_iff hz, mul_comm]; exact mul_sphJ_zero z
  have j1 : sphJ 1 z = (sphJ 0 z - Complex.cos z) / z := by rw [eq_div_iff hz, mul_comm]; exact mul_sphJ_one z
  have y0 : sphY 0 z = -Complex.cos z / z := by rw [eq_div_iff hz, mul_comm]; exact mul_sphY_zero z hz
  have y1 : sphY 1 z = (sphY 0 z - Complex.sin z) / z := by rw [eq_div_iff hz, mul_comm]; exact mul_sphY_one hz
  have jr : ∀ n : ℕ, sphJ (n + 2) z = (2 * n + 3) * sphJ (n + 1) z / z - sphJ n z := fun n => by
    rw [sphJ_rec n z]; field_simp; ring
  have yr : ∀ n : ℕ, sphY (n + 2) z = (2 * n + 3) * sphY (n + 1) z / z - sphY n z := fun n => by
    rw [sphY_rec n hz]; field_simp; ring
  have j2 := jr 0
  have j3 := jr 1
  have j4 := jr 2
  have j5 := jr 3
  have y2 := yr 0
  have y3 := yr 1
  have y4 := yr 2
  have y5 := yr 3
  norm_num at j2 j3 j4 j5 y2 y3 y4 y5
  rw [j5, j4, j3, j2, j1, j0, y5, y4, y3, y2, y1, y0]
  generalize Complex.sin z = s at hsc ⊢
  generalize Complex.cos z = c at hsc ⊢
  field_simp
  linear_combination (32148900 + 2381400 * z ^ 2 + 86625 * z ^ 4 + 1575 * z ^ 6 - 45 * z ^ 8 - 14 * z ^ 10 + z ^ 12) * hsc

/-- **Figure 10.48.4**: the exact value of `𝗃_5′² + 𝗒_5′²`. -/
theorem sphN_five_sq {x : ℝ} (hx : 0 < x) :
    deriv (sphJr 5) x ^ 2 + deriv (sphYr 5) x ^ 2 = sphN5poly (1 / x ^ 2) := by
  have hz : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hJ : deriv (sphJr 5) x = sphJr 4 x - 6 / x * sphJr 5 x := by
    obtain ⟨d, h1, -, h2⟩ := exists_hasDerivAt_sphJ 5 (x : ℂ)
    have h3 := h2 4 rfl
    have e : d = ((sphJr 4 x - 6 / x * sphJr 5 x : ℝ) : ℂ) := by
      refine mul_left_cancel₀ hz ?_
      rw [h3, sphJ_eq_sphJr 4 hx, sphJ_eq_sphJr 5 hx]; push_cast; field_simp; ring
    rw [(hasDerivAt_sphJr 5 hx).deriv, h1.deriv, e, ofReal_re]
  have hY : deriv (sphYr 5) x = sphYr 4 x - 6 / x * sphYr 5 x := by
    have h1 := hasDerivAt_sphY_succ 4 hz
    rw [show 4 + 1 = 5 from rfl, sphY_eq_sphYr 4 hx, sphY_eq_sphYr 5 hx] at h1
    rw [(hasDerivAt_sphYr 5 hx).deriv, h1.deriv,
      show (sphYr 4 x : ℂ) - ((4 : ℕ) + 2) / x * sphYr 5 x = ((sphYr 4 x - 6 / x * sphYr 5 x : ℝ) : ℂ) by
        push_cast; ring, ofReal_re]
  have h := sphN_five_complex hz
  rw [sphJ_eq_sphJr 4 hx, sphJ_eq_sphJr 5 hx, sphY_eq_sphYr 4 hx, sphY_eq_sphYr 5 hx] at h
  have h' : (sphJr 4 x - 6 / x * sphJr 5 x) ^ 2 + (sphYr 4 x - 6 / x * sphYr 5 x) ^ 2 =
      32148900 / x ^ 14 + 2381400 / x ^ 12 + 86625 / x ^ 10 + 1575 / x ^ 8 - 45 / x ^ 6 - 14 / x ^ 4 + 1 / x ^ 2 := by
    exact_mod_cast h
  rw [hJ, hY, h', sphN5poly]
  field_simp

theorem sphN5poly_strictMonoOn : StrictMonoOn sphN5poly (Ici 0) := by
  have hd : ∀ t, HasDerivAt sphN5poly (225042300 * t ^ 6 + 14288400 * t ^ 5 + 433125 * t ^ 4 + 6300 * t ^ 3 -
      135 * t ^ 2 - 28 * t + 1) t := fun t => by
    have h := ((((((((hasDerivAt_pow 7 t).const_mul (32148900 : ℝ)).add ((hasDerivAt_pow 6 t).const_mul 2381400)).add
      ((hasDerivAt_pow 5 t).const_mul 86625)).add ((hasDerivAt_pow 4 t).const_mul 1575)).sub
      ((hasDerivAt_pow 3 t).const_mul 45)).sub ((hasDerivAt_pow 2 t).const_mul 14)).add (hasDerivAt_id t))
    exact h.congr_deriv (by push_cast; ring)
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Ici] at ht
  have ht0 : 0 < t := ht
  rw [(hd t).deriv]
  have h1 : 0 ≤ 433125 * (t ^ 2 - 1 / 1000) ^ 2 := by positivity
  have h2 : 0 < 225042300 * t ^ 6 + 14288400 * t ^ 5 + 6300 * t ^ 3 := by positivity
  nlinarith [sq_nonneg (t - 28 / 1462)]

/-- **Figure 10.48.4**: `√(𝗃_5′² + 𝗒_5′²)` is strictly decreasing, from `∞` at `x = 0+` to `0`. -/
theorem sphN_five : StrictAntiOn (sphN 5) (Ioi 0) ∧ Tendsto (sphN 5) (𝓝[>] 0) atTop ∧
    Tendsto (sphN 5) atTop (𝓝 0) := by
  have he : ∀ x, 0 < x → sphN 5 x = √(sphN5poly (1 / x ^ 2)) := fun x hx => by rw [sphN, sphN_five_sq hx]
  refine ⟨fun x (hx : 0 < x) y (hy : 0 < y) h => ?_, ?_, ?_⟩
  · rw [he x hx, he y hy]
    refine Real.sqrt_lt_sqrt ?_ (sphN5poly_strictMonoOn (by simp only [mem_Ici]; positivity)
      (by simp only [mem_Ici]; positivity)
      (one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_left₀ h hx.le two_ne_zero)))
    rw [← sphN_five_sq hy]; positivity
  · have hi : Tendsto (fun x : ℝ => 1 / x ^ 2) (𝓝[>] 0) atTop := by
      simp only [one_div]
      refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall
        fun x (hx : 0 < x) => pow_pos hx _⟩)
      exact ((continuous_pow 2).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    refine tendsto_atTop_mono' _ ?_ (Real.tendsto_sqrt_atTop.comp hi)
    filter_upwards [hi.eventually_ge_atTop 1, self_mem_nhdsWithin] with x h1 (hx : 0 < x)
    rw [he x hx]
    refine Real.sqrt_le_sqrt ?_
    beta_reduce at h1 ⊢
    generalize 1 / x ^ 2 = t at h1 ⊢
    have h2 : t ^ 2 ≤ t ^ 6 := pow_le_pow_right₀ h1 (by norm_num)
    have h3 : t ^ 3 ≤ t ^ 6 := pow_le_pow_right₀ h1 (by norm_num)
    have h4 : 0 ≤ 32148900 * t ^ 7 + 86625 * t ^ 5 + 1575 * t ^ 4 := by positivity
    have h5 : 0 ≤ t ^ 6 := by positivity
    rw [sphN5poly]; linarith
  · have hi : Tendsto (fun x : ℝ => 1 / x ^ 2) atTop (𝓝 0) := by
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
    have hc : Continuous sphN5poly := by unfold sphN5poly; fun_prop
    have h := (Real.continuous_sqrt.comp hc).tendsto 0 |>.comp hi
    rw [show (Real.sqrt ∘ sphN5poly) 0 = 0 by simp [sphN5poly]] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [he x hx]; rfl

/-! ### Figures 10.48.5–10.48.7 -/

theorem sphI1r_pos (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 < sphI1r n x := by
  rw [sphI1r_eq n hx]
  exact mul_pos (sphPreR_pos hx) (besselIr_pos (by have := half_nonneg n; linarith) hx)

/-- **Figures 10.48.5–10.48.7**: `𝗂⁽¹⁾_0(0) = 1`, `𝗂⁽¹⁾_n(0) = 0` for `n ≥ 1`. -/
theorem dlmf_figure_10_48_5_zero : sphI1r 0 0 = 1 ∧ ∀ n : ℕ, sphI1r (n + 1) 0 = 0 := by simp [sphI1r, sphI1]

theorem deriv_sphI1r_pos (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 < deriv (sphI1r n) x := by
  rcases n with _ | n
  · rw [show sphI1r 0 = fun t : ℝ => (sphI1 0 t).re from rfl, (hasDerivAt_re_comp (hasDerivAt_sphI1_zero (x : ℂ))).deriv]
    exact sphI1r_pos 1 hx
  · have h := hasDerivAt_sphI1_succ n (x : ℂ)
    rw [sphI1_eq_sphI1r n hx, sphI1_eq_sphI1r (n + 2) hx, show (((n : ℂ) + 1) * (sphI1r n x : ℂ) +
      (n + 2) * (sphI1r (n + 2) x : ℂ)) / (2 * n + 3) =
      ((((n + 1) * sphI1r n x + (n + 2) * sphI1r (n + 2) x) / (2 * n + 3) : ℝ) : ℂ) by push_cast; ring] at h
    rw [show sphI1r (n + 1) = fun t : ℝ => (sphI1 (n + 1) t).re from rfl, (hasDerivAt_re_comp h).deriv, ofReal_re]
    have := sphI1r_pos n hx
    have := sphI1r_pos (n + 2) hx
    positivity

/-- **Figures 10.48.5–10.48.7**: `𝗂⁽¹⁾_n` is strictly increasing on `[0, ∞)`. -/
theorem sphI1r_strictMonoOn (n : ℕ) : StrictMonoOn (sphI1r n) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (continuous_re.comp ((continuous_sphI1 n).comp continuous_ofReal)).continuousOn fun x hx => ?_
  rw [interior_Ici] at hx
  exact deriv_sphI1r_pos n hx

theorem sphKr_pos (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 < sphKr n x := by
  rw [sphKr_eq n hx]; exact mul_pos (sphPreR_pos hx) (besselKr_pos _ hx)

/-- **Figures 10.48.5–10.48.7**: `𝗄_n` is strictly decreasing. -/
theorem sphKr_strictAntiOn (n : ℕ) : StrictAntiOn (sphKr n) (Ioi 0) := fun x (hx : 0 < x) y (hy : 0 < y) h => by
  rw [sphKr_eq n hx, sphKr_eq n hy]
  exact mul_lt_mul'' (sphPreR_strictAntiOn hx hy h) (besselKr_strictAntiOn _ hx hy h) (sphPreR_pos hy).le
    (besselKr_pos _ hy).le

/-- **Figures 10.48.5–10.48.7**: `𝗄_n → ∞` as `x → 0+`, `𝗄_n → 0` and `𝗂⁽¹⁾_n → ∞` as `x → ∞`. -/
theorem sphI1r_sphKr_limits (n : ℕ) : Tendsto (sphKr n) (𝓝[>] 0) atTop ∧ Tendsto (sphKr n) atTop (𝓝 0) ∧
    Tendsto (sphI1r n) atTop atTop := by
  have hπ := Real.pi_gt_three
  refine ⟨?_, ?_, ?_⟩
  · refine tendsto_atTop_mono' _ ?_ (tendsto_besselKr_zero (n + 1 / 2))
    filter_upwards [Ioc_mem_nhdsGT one_pos] with x hx
    rw [sphKr_eq n hx.1]
    refine le_mul_of_one_le_left (besselKr_pos _ hx.1).le ?_
    rw [sphPreR, Real.one_le_sqrt, le_div_iff₀ hx.1]
    linarith [hx.2]
  · refine squeeze_zero' (eventually_gt_atTop 0 |>.mono fun x hx => (sphKr_pos n hx).le) ?_
      (tendsto_besselIr_besselKr_atTop (n + 1 / 2)).2
    filter_upwards [eventually_ge_atTop 2] with x hx
    have hx0 : 0 < x := by linarith
    rw [sphKr_eq n hx0]
    refine mul_le_of_le_one_left (besselKr_pos _ hx0).le ?_
    refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
    rw [one_pow, div_le_one hx0]
    linarith [Real.pi_lt_four]
  · have hre : Tendsto (fun x : ℝ => (x : ℂ)) atTop (comap re atTop) := tendsto_comap_iff.2
      (tendsto_id.congr fun x => by simp)
    have h := (continuous_re.tendsto _).comp ((sphI1_at_infty n).comp hre)
    have h1 : Tendsto (fun x : ℝ => Real.exp x / x) atTop atTop := by
      simpa using Real.tendsto_exp_div_pow_atTop 1
    have hc : (0 : ℝ) < ((1 : ℂ) / 2).re := by norm_num
    refine (h.pos_mul_atTop hc h1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have he : cexp (-(x : ℂ)) = (Real.exp (-x) : ℂ) := by push_cast; rfl
    have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    simp only [Function.comp]
    rw [he, sphI1_eq_sphI1r n hx, ← ofReal_mul, ← ofReal_mul, ofReal_re]
    field_simp
    linear_combination (sphI1r n x) * h2

/-- For fixed `x`, `𝗂⁽¹⁾_n(x)` decreases and `𝗄_n(x)` increases with `n`. -/
theorem sphI1r_sphKr_lt_order {m n : ℕ} (h : m < n) {x : ℝ} (hx : 0 < x) :
    sphI1r n x < sphI1r m x ∧ sphKr m x < sphKr n x := by
  have h' : (m : ℝ) + 1 / 2 < n + 1 / 2 := by have : (m : ℝ) < n := by exact_mod_cast h
                                              linarith
  rw [sphI1r_eq n hx, sphI1r_eq m hx, sphKr_eq n hx, sphKr_eq m hx]
  exact ⟨mul_lt_mul_of_pos_left (besselIr_lt_order (half_nonneg m) h' hx) (sphPreR_pos hx),
    mul_lt_mul_of_pos_left (besselKr_lt_order (half_nonneg m) h' hx) (sphPreR_pos hx)⟩

/-- **Figures 10.48.5–10.48.7**: `𝗂⁽²⁾_n − 𝗂⁽¹⁾_n → 0` as `x → ∞`: the two graphs merge. -/
theorem tendsto_sphI2r_sub (n : ℕ) : Tendsto (fun x => sphI2r n x - sphI1r n x) atTop (𝓝 0) := by
  have h := (sphI1r_sphKr_limits n).2.1.const_mul ((-1) ^ n * (2 / π))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [sphI2r_eq n hx]; ring

theorem tendsto_sphI2r_atTop (n : ℕ) : Tendsto (sphI2r n) atTop atTop :=
  ((tendsto_sphI2r_sub n).add_atTop (sphI1r_sphKr_limits n).2.2).congr fun x => by ring

theorem hasDerivAt_sphI2r (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (sphI2r n) (deriv (sphI2 n) x).re x ∧
    HasDerivAt (fun x : ℝ => (deriv (sphI2 n) x).re)
      (-(2 / x * (deriv (sphI2 n) x).re + -(1 + n * (n + 1) / x ^ 2) * sphI2r n x)) x :=
  re_sph_ode (γ := fun x => -(1 + n * (n + 1) / x ^ 2)) (fun x _ => by push_cast; rfl) (isModSphBesselSol_sph n).2.1 hx

/-- `𝗂⁽¹⁾_n → δ_{n0}` as `x → 0+`. -/
theorem tendsto_sphI1r_zero (n : ℕ) : Tendsto (sphI1r n) (𝓝[>] 0) (𝓝 (sphI1r n 0)) :=
  ((continuous_re.comp ((continuous_sphI1 n).comp continuous_ofReal)).tendsto 0).mono_left nhdsWithin_le_nhds

/-- **Figure 10.48.5** (`n = 0`; every even `n`): `𝗂⁽²⁾_n > 𝗂⁽¹⁾_n > 0`, `𝗂⁽²⁾_n → ∞` as `x → 0+`, and `𝗂⁽²⁾_n` has exactly one
minimum: it decreases on `(0, x₀]` and increases on `[x₀, ∞)`. -/
theorem sphI2r_even {n : ℕ} (hn : Even n) :
    (∀ x, 0 < x → sphI1r n x < sphI2r n x) ∧ Tendsto (sphI2r n) (𝓝[>] 0) atTop ∧
    ∃ x₀, 0 < x₀ ∧ StrictAntiOn (sphI2r n) (Ioc 0 x₀) ∧ StrictMonoOn (sphI2r n) (Ici x₀) := by
  have hπ := Real.pi_pos
  have e : ∀ x, 0 < x → sphI2r n x = sphI1r n x + 2 / π * sphKr n x := fun x hx => by
    rw [sphI2r_eq n hx, hn.neg_one_pow, one_mul]
  have hlt : ∀ x, 0 < x → sphI1r n x < sphI2r n x := fun x hx => by
    have := sphKr_pos n hx
    rw [e x hx]; exact lt_add_of_pos_right _ (by positivity)
  have h0 : Tendsto (sphI2r n) (𝓝[>] 0) atTop := by
    refine ((tendsto_sphI1r_zero n).add_atTop ((sphI1r_sphKr_limits n).1.const_mul_atTop
      (show 0 < 2 / π by positivity))).congr' (eventually_nhdsWithin_of_forall fun x hx => (e x hx).symm)
  refine ⟨hlt, h0, ?_⟩
  set f1 : ℝ → ℝ := fun x => (deriv (sphI2 n) x).re with hf1
  have hd : ∀ x, 0 < x → HasDerivAt (sphI2r n) (f1 x) x := fun x hx => (hasDerivAt_sphI2r n hx).1
  set g : ℝ → ℝ := fun x => x ^ 2 * f1 x with hg
  have hgd : ∀ x, 0 < x → HasDerivAt g ((x ^ 2 + n * (n + 1)) * sphI2r n x) x := fun x hx => by
    refine (((hasDerivAt_id x).pow 2).mul (hasDerivAt_sphI2r n hx).2).congr_deriv ?_
    simp only [Pi.pow_apply, id]
    push_cast; field_simp; ring
  have hgm : StrictMonoOn g (Ioi 0) := strictMonoOn_of_deriv_Ioi hgd fun x hx =>
    mul_pos (by positivity) ((sphI1r_pos n hx).trans (hlt x hx))
  have hsub : ∀ {a b : ℝ}, 0 < a → a < b → ∃ c ∈ Ioo a b, f1 c = (sphI2r n b - sphI2r n a) / (b - a) :=
    fun {a b} ha hab => exists_hasDerivAt_eq_slope (sphI2r n) f1 hab
      (fun t ht => (hd t (ha.trans_le ht.1)).continuousAt.continuousWithinAt) fun t ht => hd t (ha.trans ht.1)
  -- a point with `g < 0` and one with `g > 0`
  obtain ⟨a, ⟨ha0, ha1⟩, ha⟩ : ∃ a, a ∈ Ioo (0 : ℝ) 1 ∧ sphI2r n 1 < sphI2r n a :=
    ((Filter.eventually_mem_set.2 (Ioo_mem_nhdsGT one_pos)).and (h0.eventually_gt_atTop _)).exists
  obtain ⟨b, hb1, hb⟩ : ∃ b, (1 : ℝ) < b ∧ sphI2r n 1 < sphI2r n b :=
    ((eventually_gt_atTop 1).and ((tendsto_sphI2r_atTop n).eventually_gt_atTop _)).exists
  obtain ⟨c, hc, hc'⟩ := hsub ha0 ha1
  obtain ⟨d, hd', hd''⟩ := hsub one_pos hb1
  have hc0 : 0 < c := ha0.trans hc.1
  have hd0 : 0 < d := one_pos.trans hd'.1
  have hgc : g c < 0 := mul_neg_of_pos_of_neg (by positivity) (by
    rw [hc']; exact div_neg_of_neg_of_pos (by linarith) (by linarith))
  have hgd' : 0 < g d := mul_pos (by positivity) (by rw [hd'']; exact div_pos (by linarith) (by linarith))
  obtain ⟨x₀, hx₀, hg0⟩ : ∃ x₀ ∈ Icc c d, g x₀ = 0 :=
    intermediate_value_Icc (hc.2.le.trans hd'.1.le)
      (fun t ht => (hgd t (hc0.trans_le ht.1)).continuousAt.continuousWithinAt) ⟨hgc.le, hgd'.le⟩
  have hx00 : 0 < x₀ := hc0.trans_le hx₀.1
  refine ⟨x₀, hx00, ?_, ?_⟩
  · refine strictAntiOn_of_deriv_neg (convex_Ioc 0 x₀)
      (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Ioc] at ht
    have h1 := hgm ht.1 hx00 ht.2
    rw [hg0] at h1
    rw [(hd t ht.1).deriv]
    by_contra hge
    push Not at hge
    exact absurd h1 (not_lt.2 (mul_nonneg (pow_pos ht.1 2).le hge))
  · refine strictMonoOn_of_deriv_pos (convex_Ici x₀)
      (fun t ht => (hd t (hx00.trans_le ht)).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    have ht0 : 0 < t := hx00.trans ht
    have h1 := hgm hx00 ht0 ht
    rw [hg0] at h1
    rw [(hd t ht0).deriv]
    exact (mul_pos_iff_of_pos_left (pow_pos ht0 2)).1 h1

/-- **Figures 10.48.6, 10.48.7** (`n = 1, 5`; every odd `n`): `𝗂⁽²⁾_n < 𝗂⁽¹⁾_n`, and `𝗂⁽²⁾_n` increases strictly from `−∞` to `∞`,
with exactly one zero. -/
theorem sphI2r_odd {n : ℕ} (hn : Odd n) :
    (∀ x, 0 < x → sphI2r n x < sphI1r n x) ∧ Tendsto (sphI2r n) (𝓝[>] 0) atBot ∧
    StrictMonoOn (sphI2r n) (Ioi 0) ∧ ∃! x, 0 < x ∧ sphI2r n x = 0 := by
  have hπ := Real.pi_pos
  have e : ∀ x, 0 < x → sphI2r n x = sphI1r n x - 2 / π * sphKr n x := fun x hx => by
    rw [sphI2r_eq n hx, hn.neg_one_pow]; ring
  have h0 : Tendsto (sphI2r n) (𝓝[>] 0) atBot := by
    refine ((tendsto_sphI1r_zero n).add_atBot (tendsto_neg_atTop_atBot.comp ((sphI1r_sphKr_limits n).1.const_mul_atTop
      (show 0 < 2 / π by positivity)))).congr' (eventually_nhdsWithin_of_forall fun x hx => ?_)
    rw [e x hx]; simp only [Function.comp]; ring
  have hm : StrictMonoOn (sphI2r n) (Ioi 0) := fun x (hx : 0 < x) y (hy : 0 < y) h => by
    rw [e x hx, e y hy]
    have h1 := sphI1r_strictMonoOn n hx.le hy.le h
    have h2 := mul_lt_mul_of_pos_left (sphKr_strictAntiOn n hx hy h) (show 0 < 2 / π by positivity)
    linarith
  refine ⟨fun x hx => ?_, h0, hm, ?_⟩
  · have := sphKr_pos n hx
    rw [e x hx]; exact sub_lt_self _ (by positivity)
  obtain ⟨a, ⟨ha0, ha1⟩, ha⟩ : ∃ a, a ∈ Ioo (0 : ℝ) 1 ∧ sphI2r n a < 0 :=
    ((Filter.eventually_mem_set.2 (Ioo_mem_nhdsGT one_pos)).and (h0.eventually_lt_atBot _)).exists
  obtain ⟨b, hb1, hb⟩ : ∃ b, (1 : ℝ) < b ∧ 0 < sphI2r n b :=
    ((eventually_gt_atTop 1).and ((tendsto_sphI2r_atTop n).eventually_gt_atTop _)).exists
  obtain ⟨x₀, hx₀, hz⟩ : ∃ x₀ ∈ Icc a b, sphI2r n x₀ = 0 :=
    intermediate_value_Icc (ha1.le.trans hb1.le)
      (fun t ht => (hasDerivAt_sphI2r n (ha0.trans_le ht.1)).1.continuousAt.continuousWithinAt) ⟨ha.le, hb.le⟩
  exact ⟨x₀, ⟨ha0.trans_le hx₀.1, hz⟩, fun y hy => hm.injOn hy.1 (ha0.trans_le hx₀.1) (hy.2.trans hz.symm)⟩

end Azurite.DLMF
