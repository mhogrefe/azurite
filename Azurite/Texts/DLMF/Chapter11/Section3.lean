/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section26
public import Azurite.Texts.DLMF.Chapter10.Section37
public import Azurite.Texts.DLMF.Chapter11.Section3KM

@[expose] public section

/-!
# DLMF §11.3 Graphics (of the Struve functions)

Facts shown by the figures of <https://dlmf.nist.gov/11.3>; `𝐊_ν(x)` and `𝐌_ν(x)`, `ν > −½`, are in `Section3KM.lean`.

* Caption of Figure 11.3.4: `𝐊_ν ≡ 0` for `ν = −½, −3/2, …` (`struveK_neg_half_odd`), from `𝐇_{−n−½} = (−1)ⁿJ_{n+½}`; also `𝐋_{−n−½} = I_{n+½}`.
* Figures 11.3.1, 11.3.3, 11.3.13, 11.3.15: behavior at `0` (`tendsto_struve_zero_scaled`, `struveHr_zero`, `struveLr_zero`); `𝐇_ν(x) > 0` for `ν > ½`
  (`struveHr_pos`), `𝐇_{1/2}(x) = √(2/(πx))(1 − cos x)` touches `0` exactly at `2π, 4π, …` (`struveH_half_ofReal`, `struveH_half_eq_zero_iff`);
  `𝐋_ν(x) > 0` for `ν ≥ −3/2`, `𝐋_ν` increases from its limit at `0` to `∞` for `ν ≥ −1` and for `−5/2 ≤ ν ≤ −3/2` (`struveLr_pos`,
  `struveLr_strictMonoOn`, `tendsto_struveLr_atTop`).
* Figure 11.3.16: `𝐌_{−n−½} = (−1)^{n+1}(2/π)K_{n+½}` (`struveM_neg_half_odd`), `𝐌_{−1} = 2/π + 𝐌_1` (`struveM_neg_one`). **Erratum**
  (`dlmf_figure_11_3_16_erratum`): `𝐌_{−1/2}(x) < 0 < 𝐌_{−1}(x)`, but the curve labeled `−.5` is the positive one: the labels `−.5` and `−1` are
  interchanged.
* Figures 11.3.7, 11.3.8, 11.3.11, 11.3.12: `𝐇_n(−z) = (−1)^{n+1}𝐇_n(z)`, `𝐇_ν(z̄) = conj 𝐇_ν(z)`; the cut of `𝐊_n` along the negative axis
  (`struveK_nat_not_continuousAt_cut`).
-/

open Complex Filter Topology Set MeasureTheory ComplexConjugate
open scoped Real Nat

namespace Azurite.DLMF

/-! ### `ν = −½, −3/2, …` -/

theorem struveC_neg_half_odd (n : ℕ) : (∀ k < n, struveC (-(n : ℂ) - 1 / 2) k = 0) ∧
    ∀ j, struveC (-(n : ℂ) - 1 / 2) (j + n) = (-1) ^ n * besselC (n + 1 / 2) j := by
  constructor
  · intro k hk
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hk
    rw [struveC, show -(n : ℂ) - 1 / 2 + k + 3 / 2 = -(m : ℂ) by rw [hm]; push_cast; ring, Complex.Gamma_neg_nat_eq_zero, inv_zero, mul_zero, mul_zero]
  · intro j
    rw [struveC, besselC, show -(n : ℂ) - 1 / 2 + (j + n : ℕ) + 3 / 2 = j + 1 by push_cast; ring, Complex.Gamma_nat_eq_factorial,
      show ((j + n : ℕ) : ℂ) + 3 / 2 = n + 1 / 2 + j + 1 by push_cast; ring, pow_add]
    generalize Gamma ((n : ℂ) + 1 / 2 + j + 1) = A
    generalize ((j ! : ℕ) : ℂ) = B
    rw [div_eq_mul_inv _ (B * A), mul_inv]; ring

theorem pseries_struveC_neg_half_odd (n : ℕ) (u : ℂ) :
    pseries (struveC (-(n : ℂ) - 1 / 2)) u = (-1) ^ n * u ^ n * pseries (besselC (n + 1 / 2)) u := by
  obtain ⟨h1, h2⟩ := struveC_neg_half_odd n
  have hs := (struveC_entire (-(n : ℂ) - 1 / 2)).summable u
  rw [pseries, ← hs.sum_add_tsum_nat_add n, Finset.sum_eq_zero fun k hk => by rw [h1 k (Finset.mem_range.1 hk), zero_mul], zero_add, pseries,
    ← tsum_mul_left]
  exact tsum_congr fun j => by rw [h2, pow_add]; ring

theorem half_cpow_shift_nat (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (1 / 2 * z) ^ (-(n : ℂ) - 1 / 2 + 1) * (1 / 4 * z ^ 2) ^ n = (1 / 2 * z) ^ ((n : ℂ) + 1 / 2) := by
  have hq := half_mul_ne_zero hz
  rw [show (1 / 4 * z ^ 2) ^ n = (1 / 2 * z) ^ (2 * n) by rw [pow_mul]; congr 1; ring, ← cpow_natCast, ← cpow_add _ _ hq]
  congr 1; push_cast; ring

/-- `𝐇_{−n−½}(z) = (−1)ⁿJ_{n+½}(z)`, `𝐋_{−n−½}(z) = I_{n+½}(z)` (11.4.3, 11.4.4). -/
theorem struve_neg_half_odd (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    struveH (-(n : ℂ) - 1 / 2) z = (-1) ^ n * besselJ (n + 1 / 2) z ∧ struveL (-(n : ℂ) - 1 / 2) z = besselI (n + 1 / 2) z := by
  have h := half_cpow_shift_nat n hz
  constructor
  · rw [struveH_eq, qser, pseries_struveC_neg_half_odd, besselJ_eq_mul_besselE, ← h]
    change _ = (-1) ^ n * (_ * pseries (besselC (n + 1 / 2)) (1 / 4 * z ^ 2)); ring
  · rw [struveL_eq, pseries_struveC_neg_half_odd, besselI_eq_mul_besselE, ← h]
    have e : besselE ((n : ℂ) + 1 / 2) (I * z) = pseries (besselC (n + 1 / 2)) (-(1 / 4 * z ^ 2)) := by
      rw [show -(1 / 4 * z ^ 2) = 1 / 4 * (I * z) ^ 2 by rw [mul_pow, I_sq]; ring]; rfl
    have h1 : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    rw [e, neg_pow (1 / 4 * z ^ 2)]
    linear_combination ((1 / 2 * z) ^ (-(n : ℂ) - 1 / 2 + 1) * (1 / 4 * z ^ 2) ^ n * pseries (besselC (n + 1 / 2)) (-(1 / 4 * z ^ 2))) * h1

theorem nat_half_not_int (n : ℕ) (m : ℤ) : (n : ℂ) + 1 / 2 ≠ m := fun h => by
  have h1 : (((2 * n + 1 : ℤ)) : ℂ) = ((2 * m : ℤ) : ℂ) := by push_cast; linear_combination 2 * h
  have h2 : (2 * n + 1 : ℤ) = 2 * m := by exact_mod_cast h1
  omega

theorem sin_nat_half (n : ℕ) : sin (((n : ℂ) + 1 / 2) * π) = (-1) ^ n ∧ cos (((n : ℂ) + 1 / 2) * π) = 0 := by
  have hcos : cos ((n : ℂ) * π) = (-1) ^ n := by
    have h := congrArg (fun x : ℝ => (x : ℂ)) (Real.cos_nat_mul_pi n)
    push_cast at h; exact h
  rw [show ((n : ℂ) + 1 / 2) * π = n * π + π / 2 by ring, Complex.sin_add_pi_div_two, Complex.cos_add_pi_div_two, hcos,
    Complex.sin_nat_mul_pi]
  exact ⟨rfl, neg_zero⟩

/-- **Figure 11.3.4 (caption)**: "If `ν = −½, −3/2, …`, then `𝐊_ν(x)` is identically zero"; for every complex `z ≠ 0`. -/
theorem struveK_neg_half_odd (n : ℕ) {z : ℂ} (hz : z ≠ 0) : struveK (-(n : ℂ) - 1 / 2) z = 0 := by
  have hne : ∀ m : ℤ, -(n : ℂ) - 1 / 2 ≠ m := fun m h => nat_half_not_int n (-m) (by push_cast; linear_combination -h)
  obtain ⟨hs, hc⟩ := sin_nat_half n
  have e : (-(n : ℂ) - 1 / 2) * π = -(((n : ℂ) + 1 / 2) * π) := by ring
  rw [struveK, (struve_neg_half_odd n hz).1, dlmf_10_2_3 hne, e, Complex.cos_neg, Complex.sin_neg, hs, hc,
    show -(-(n : ℂ) - 1 / 2) = n + 1 / 2 by ring]
  have h1 : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  have h2 : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  generalize besselJ ((n : ℂ) + 1 / 2) z = J
  generalize (-1 : ℂ) ^ n = e at *
  field_simp
  linear_combination J * h1

/-- `𝐌_{−n−½}(z) = (−1)^{n+1}(2/π)K_{n+½}(z)`. -/
theorem struveM_neg_half_odd (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    struveM (-(n : ℂ) - 1 / 2) z = (-1) ^ (n + 1) * (2 / π * besselK (n + 1 / 2) z) := by
  have h := dlmf_10_27_2 ((n : ℂ) + 1 / 2) hz
  rw [(sin_nat_half n).1, show -((n : ℂ) + 1 / 2) = -(n : ℂ) - 1 / 2 by ring] at h
  rw [struveM, (struve_neg_half_odd n hz).2, h, pow_succ]; ring

/-! ### Integer order -/

/-- `𝐇_n(z) = (½z)^{n+1}∑…` is entire. -/
theorem struveH_nat_eq (n : ℕ) (z : ℂ) : struveH n z = (1 / 2 * z) ^ (n + 1) * pseries (struveC n) (1 / 4 * z ^ 2) ∧
    struveL n z = (1 / 2 * z) ^ (n + 1) * pseries (struveC n) (-(1 / 4 * z ^ 2)) := by
  rw [struveH_eq, struveL_eq, show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, cpow_natCast]
  exact ⟨rfl, rfl⟩

theorem continuous_pseries_struveC (ν : ℂ) : Continuous (pseries (struveC ν)) :=
  continuous_iff_continuousAt.2 fun u => ((struveC_entire ν).hasDerivAt u).continuousAt

theorem continuous_struveH_nat (n : ℕ) : Continuous (struveH n) ∧ Continuous (struveL n) := by
  have hc := continuous_pseries_struveC n
  constructor
  · rw [show struveH n = fun z => (1 / 2 * z) ^ (n + 1) * pseries (struveC n) (1 / 4 * z ^ 2) from funext fun z => (struveH_nat_eq n z).1]
    exact (by fun_prop : Continuous fun z : ℂ => (1 / 2 * z) ^ (n + 1)).mul (hc.comp (by fun_prop))
  · rw [show struveL n = fun z => (1 / 2 * z) ^ (n + 1) * pseries (struveC n) (-(1 / 4 * z ^ 2)) from funext fun z => (struveH_nat_eq n z).2]
    exact (by fun_prop : Continuous fun z : ℂ => (1 / 2 * z) ^ (n + 1)).mul (hc.comp (by fun_prop))

/-- **Figures 11.3.7, 11.3.11** (symmetry about both axes): `𝐇_n(−z) = (−1)^{n+1}𝐇_n(z)`. -/
theorem struveH_nat_neg (n : ℕ) (z : ℂ) : struveH n (-z) = (-1) ^ (n + 1) * struveH n z := by
  rw [(struveH_nat_eq n _).1, (struveH_nat_eq n _).1, neg_sq, show 1 / 2 * -z = -1 * (1 / 2 * z) by ring, mul_pow, mul_assoc]

/-- **Figures 11.3.8, 11.3.12**: `𝐊_n` (`n = 0, 1, …`) is discontinuous along the negative real axis, where `J_n(x) ≠ 0`. -/
theorem struveK_nat_not_continuousAt_cut (n : ℕ) {x : ℝ} (hx : 0 < x) (hJ : besselJ n x ≠ 0) : ¬ContinuousAt (struveK n) (-(x : ℂ)) := by
  intro h
  refine besselY_int_not_continuousAt_cut (n : ℤ) hx (by simpa using hJ) ?_
  have h1 := (continuous_struveH_nat n).1.continuousAt.sub h
  refine h1.congr (Eventually.of_forall fun z => ?_)
  simp [struveK]

theorem struveC_neg_one : struveC (-1) 0 = 2 / π ∧ ∀ k, struveC (-1) (k + 1) = -struveC 1 k := by
  constructor
  · have h := struveC_zero (-1)
    rw [show (-1 : ℂ) + 3 / 2 = 1 / 2 by norm_num, Complex.Gamma_one_half_eq] at h
    have hs : (π : ℂ) ^ (1 / 2 : ℂ) = ((√π : ℝ) : ℂ) := by rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]; push_cast; ring_nf
    have hs2 : ((√π : ℝ) : ℂ) * ((√π : ℝ) : ℂ) = π := by rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
    rw [hs, hs2] at h
    linear_combination 2 * h
  · intro k
    rw [struveC, struveC, show (-1 : ℂ) + (k + 1 : ℕ) + 3 / 2 = k + 3 / 2 by push_cast; ring, show ((k + 1 : ℕ) : ℂ) + 3 / 2 = 1 + k + 3 / 2 by push_cast; ring,
      pow_succ]
    ring

/-- `𝐋_{−1} = 2/π + 𝐋_1`, `𝐌_{−1} = 2/π + 𝐌_1`. -/
theorem struveM_neg_one (z : ℂ) : struveL (-1) z = 2 / π + struveL 1 z ∧ struveM (-1) z = 2 / π + struveM 1 z := by
  obtain ⟨h0, h1⟩ := struveC_neg_one
  have hL : struveL (-1) z = 2 / π + struveL 1 z := by
    have hs := (struveC_entire (-1)).summable (-(1 / 4 * z ^ 2))
    have e := (struveH_nat_eq 1 z).2
    rw [Nat.cast_one] at e
    rw [struveL_eq, e, neg_add_cancel, cpow_zero, one_mul, pseries, hs.tsum_eq_zero_add, h0, pow_zero, mul_one, pseries, ← tsum_mul_left]
    congr 1
    exact tsum_congr fun k => by rw [h1, pow_succ]; ring
  refine ⟨hL, ?_⟩
  have hI := dlmf_10_27_1 1 z
  rw [Int.cast_one] at hI
  rw [struveM, struveM, hL, hI]; ring

/-- **Figure 11.3.14** at `x = 0`: `𝐌_0(0) = −1`, `𝐌_n(0) = 0` for `n = 1, 2, …`, and `𝐌_n` is continuous. -/
theorem struveM_nat_zero (n : ℕ) : Continuous (struveM n) ∧ struveM n 0 = if n = 0 then -1 else 0 := by
  have hI (z : ℂ) : besselI n z = (1 / 2 * z) ^ n * besselE n (I * z) := by rw [besselI_eq_mul_besselE, cpow_natCast]
  have hIc : Continuous (besselI n) := by
    rw [show besselI n = fun z => (1 / 2 * z) ^ n * besselE n (I * z) from funext hI]
    exact (by fun_prop : Continuous fun z : ℂ => (1 / 2 * z) ^ n).mul ((differentiable_besselE_z n).continuous.comp (by fun_prop))
  refine ⟨(continuous_struveH_nat n).2.sub hIc, ?_⟩
  rw [struveM, (struveH_nat_eq n 0).2, hI, mul_zero, mul_zero, zero_pow n.succ_ne_zero, zero_mul, zero_sub]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, one_mul, besselE_zero]; simp
  · rw [zero_pow (by omega), zero_mul, neg_zero, ite_eq_right (by omega)]

/-! ### Figure 11.3.16 -/

/-- **Figure 11.3.16**, `ν = −½, −3/2, …`: `(−1)^{n+1}𝐌_{−n−½}(x) = (2/π)K_{n+½}(x)` is positive and strictly decreasing from `∞` to `0`. -/
theorem struveMr_neg_half_odd (n : ℕ) : (∀ x : ℝ, 0 < x → struveMr (-(n : ℝ) - 1 / 2) x = (-1) ^ (n + 1) * (2 / π * besselKr (n + 1 / 2) x)) ∧
    (∀ x : ℝ, 0 < x → 0 < (-1) ^ (n + 1) * struveMr (-(n : ℝ) - 1 / 2) x) ∧
    StrictAntiOn (fun x => (-1) ^ (n + 1) * struveMr (-(n : ℝ) - 1 / 2) x) (Ioi 0) ∧
    Tendsto (fun x => (-1) ^ (n + 1) * struveMr (-(n : ℝ) - 1 / 2) x) (𝓝[>] 0) atTop ∧
    Tendsto (fun x => (-1) ^ (n + 1) * struveMr (-(n : ℝ) - 1 / 2) x) atTop (𝓝 0) := by
  have hπ := Real.pi_pos
  have h1 (x : ℝ) (hx : 0 < x) : struveMr (-(n : ℝ) - 1 / 2) x = (-1) ^ (n + 1) * (2 / π * besselKr (n + 1 / 2) x) := by
    have h := struveM_neg_half_odd n (ofReal_ne_zero.2 hx.ne')
    have hK := besselKr_eq (n + 1 / 2) hx
    rw [show (((n : ℝ) + 1 / 2 : ℝ) : ℂ) = n + 1 / 2 by push_cast; rfl] at hK
    rw [struveMr, show ((-(n : ℝ) - 1 / 2 : ℝ) : ℂ) = -(n : ℂ) - 1 / 2 by push_cast; rfl, h, ← hK,
      show (-1 : ℂ) ^ (n + 1) * (2 / π * (besselKr (n + 1 / 2) x : ℂ)) = (((-1) ^ (n + 1) * (2 / π * besselKr (n + 1 / 2) x) : ℝ) : ℂ) by push_cast; rfl,
      ofReal_re]
  have hs : (-1 : ℝ) ^ (n + 1) * (-1) ^ (n + 1) = 1 := by rw [← mul_pow]; simp
  have h2 (x : ℝ) (hx : 0 < x) : (-1) ^ (n + 1) * struveMr (-(n : ℝ) - 1 / 2) x = 2 / π * besselKr (n + 1 / 2) x := by rw [h1 x hx, ← mul_assoc, hs, one_mul]
  have hc : 0 < 2 / π := by positivity
  refine ⟨h1, fun x hx => by rw [h2 x hx]; have := besselKr_pos (n + 1 / 2) hx; positivity, fun x hx y hy hxy => ?_, ?_, ?_⟩
  · simp only [h2 x hx, h2 y hy]
    exact mul_lt_mul_of_pos_left (besselKr_strictAntiOn _ hx hy hxy) hc
  · refine ((tendsto_besselKr_zero (n + 1 / 2)).const_mul_atTop hc).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using (h2 x hx).symm
  · have h := (tendsto_besselIr_besselKr_atTop (n + 1 / 2)).2.const_mul (2 / π)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx using (h2 x hx).symm

/-- **Figure 11.3.16**, `ν = −1`: `𝐌_{−1}(x)` is positive and strictly decreasing from `2/π` to `0`. -/
theorem struveMr_neg_one : (∀ x : ℝ, 0 < x → struveMr (-1) x = 2 / π + struveMr 1 x) ∧ (∀ x : ℝ, 0 < x → 0 < struveMr (-1) x) ∧
    StrictAntiOn (struveMr (-1)) (Ioi 0) ∧ Tendsto (struveMr (-1)) (𝓝[>] 0) (𝓝 (2 / π)) ∧ Tendsto (struveMr (-1)) atTop (𝓝 0) := by
  have h1 (x : ℝ) (hx : 0 < x) : struveMr (-1) x = 2 / π + struveMr 1 x := by
    have h := (struveM_neg_one (x : ℂ)).2
    have e := congrArg re h
    rw [add_re, show (2 / π : ℂ) = ((2 / π : ℝ) : ℂ) by push_cast; rfl, ofReal_re] at e
    simpa [struveMr] using e
  have hanti : StrictAntiOn (struveMr (-1)) (Ioi 0) := fun x hx y hy hxy => by
    rw [h1 x hx, h1 y hy]; linarith [(struveMr_mono (ν := 1) (by norm_num)).2 le_rfl hx hy hxy]
  have hlim : Tendsto (struveMr (-1)) atTop (𝓝 0) := by
    have h := (tendsto_struveKr_atTop 1).2.2.1.const_add (2 / π)
    rw [add_neg_cancel] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx using (h1 x hx).symm
  refine ⟨h1, fun x hx => ?_, hanti, ?_, hlim⟩
  · have h2 : struveMr (-1) (x + 1) < struveMr (-1) x := hanti hx (show (0 : ℝ) < x + 1 by linarith) (by linarith)
    refine lt_of_le_of_lt ?_ h2
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (x + 1)] with y hy
    exact hanti.antitoneOn (show (0 : ℝ) < x + 1 by linarith) (show (0 : ℝ) < y by linarith) hy
  · obtain ⟨hc, h0⟩ := struveM_nat_zero 1
    rw [Nat.cast_one] at hc h0
    have h := (continuous_re.tendsto _).comp ((hc.tendsto 0).comp (continuous_ofReal.tendsto' 0 0 ofReal_zero))
    rw [h0, ite_eq_right one_ne_zero, zero_re] at h
    have h2 := (h.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_add (2 / π)
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [h1 x hx, struveMr, ofReal_one]; rfl

/-- **Erratum to Figure 11.3.16**: `𝐌_{−1/2}(x) = −√(2/(πx))e^{−x} < 0 < 𝐌_{−1}(x)` for all `x > 0`. In the figure the curve labeled `−.5` is above the axis and
the curve labeled `−1` below it: the two labels are interchanged. -/
theorem dlmf_figure_11_3_16_erratum {x : ℝ} (hx : 0 < x) : struveMr (-(1 / 2)) x < 0 ∧ 0 < struveMr (-1) x := by
  refine ⟨?_, struveMr_neg_one.2.1 x hx⟩
  have h := (struveMr_neg_half_odd 0).2.1 x hx
  rw [Nat.cast_zero, neg_zero, zero_sub, zero_add, pow_one] at h
  linarith

/-! ### Real order and argument -/

/-- `𝐇_ν(x)`, `x > 0`, `ν` real. -/
noncomputable def struveHr (ν x : ℝ) : ℝ := (struveH ν x).re
/-- `𝐋_ν(x)`, `x > 0`, `ν` real. -/
noncomputable def struveLr (ν x : ℝ) : ℝ := (struveL ν x).re

/-- `1/(Γ(k + 3/2)Γ(ν + k + 3/2))`. -/
noncomputable def struveD (ν : ℝ) (k : ℕ) : ℝ := (Real.Gamma (k + 3 / 2))⁻¹ * (Real.Gamma (ν + k + 3 / 2))⁻¹

theorem struveC_ofReal (ν : ℝ) (k : ℕ) : struveC ν k = (((-1) ^ k * struveD ν k : ℝ) : ℂ) := by
  rw [struveC, struveD, show (k : ℂ) + 3 / 2 = ((k + 3 / 2 : ℝ) : ℂ) by push_cast; rfl, show (ν : ℂ) + k + 3 / 2 = ((ν + k + 3 / 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  push_cast; rfl

theorem struve_hasSum_real (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => struveD ν k * (x / 2) ^ (ν + 1 + 2 * k)) (struveLr ν x) ∧ struveL ν x = ((struveLr ν x : ℝ) : ℂ) ∧
    struveH ν x = ((struveHr ν x : ℝ) : ℂ) := by
  have hx2 : 0 < x / 2 := by positivity
  have hp : (1 / 2 * (x : ℂ)) ^ ((ν : ℂ) + 1) = (((x / 2) ^ (ν + 1) : ℝ) : ℂ) := by
    have := struve_half_cpow (ν + 1) hx; rwa [show ((ν + 1 : ℝ) : ℂ) = ν + 1 by push_cast; rfl] at this
  have hs (s : ℝ) : HasSum (fun k : ℕ => (((-1) ^ k * struveD ν k * s ^ k : ℝ) : ℂ)) (pseries (struveC ν) s) := by
    refine ((struveC_entire ν).summable (s : ℂ)).hasSum.congr_fun fun k => ?_
    rw [struveC_ofReal]; push_cast; rfl
  have hre (s : ℝ) : HasSum (fun k : ℕ => (-1) ^ k * struveD ν k * s ^ k) (pseries (struveC ν) s).re ∧
      pseries (struveC ν) s = (((pseries (struveC ν) s).re : ℝ) : ℂ) := by
    have h := Complex.hasSum_re (hs s)
    simp only [ofReal_re] at h
    exact ⟨h, (hs s).unique ((Complex.hasSum_ofReal).2 h)⟩
  have hL := struveL_eq (ν : ℂ) x
  have hH := struveH_eq (ν : ℂ) x
  rw [hp, show -(1 / 4 * (x : ℂ) ^ 2) = ((-(x / 2) ^ 2 : ℝ) : ℂ) by push_cast; ring, (hre _).2, ← ofReal_mul] at hL
  rw [hp, qser, show 1 / 4 * (x : ℂ) ^ 2 = (((x / 2) ^ 2 : ℝ) : ℂ) by push_cast; ring, (hre _).2, ← ofReal_mul] at hH
  have eL : struveLr ν x = (x / 2) ^ (ν + 1) * (pseries (struveC ν) ((-(x / 2) ^ 2 : ℝ) : ℂ)).re := by rw [struveLr, hL, ofReal_re]
  have eH : struveHr ν x = (x / 2) ^ (ν + 1) * (pseries (struveC ν) (((x / 2) ^ 2 : ℝ) : ℂ)).re := by rw [struveHr, hH, ofReal_re]
  refine ⟨?_, by rw [eL]; exact hL, by rw [eH]; exact hH⟩
  rw [eL]
  refine ((hre _).1.mul_left ((x / 2) ^ (ν + 1))).congr_fun fun k => ?_
  have h1 : (-1 : ℝ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  rw [Real.rpow_add hx2 (ν + 1), show (2 : ℝ) * k = ((2 * k : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast, neg_pow ((x / 2) ^ 2), ← pow_mul]
  linear_combination (-((x / 2) ^ (ν + 1) * struveD ν k * (x / 2) ^ (2 * k))) * h1

/-- **Figures 11.3.7–11.3.12** (symmetry about the real axis): `𝐇_ν(z̄) = conj 𝐇_ν(z)`, `ν` real, off the cut. -/
theorem struveH_conj (ν : ℝ) {z : ℂ} (hz : arg z ≠ π) : struveH ν (conj z) = conj (struveH ν z) := by
  have harg : arg (1 / 2 * z) ≠ π := by
    rwa [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, arg_ofReal_mul (by norm_num)]
  have hP (u : ℂ) : pseries (struveC ν) (conj u) = conj (pseries (struveC ν) u) := by
    rw [pseries, pseries, Complex.conj_tsum]
    exact tsum_congr fun k => by rw [map_mul, map_pow, struveC_ofReal, conj_ofReal]
  have hc2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  have hc4 : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by push_cast; rfl
  have e1 : 1 / 2 * conj z = conj (1 / 2 * z) := by rw [map_mul, hc2, conj_ofReal]
  have e2 : 1 / 4 * conj z ^ 2 = conj (1 / 4 * z ^ 2) := by rw [map_mul, map_pow, hc4, conj_ofReal]
  rw [struveH_eq, struveH_eq, qser, qser, map_mul, e1, e2, hP, conj_cpow _ _ harg, map_add, conj_ofReal, map_one]

/-! ### Behavior at `0` -/

/-- **Figures 11.3.1, 11.3.3, 11.3.13, 11.3.15** near `0`: `𝐇_ν(z) ∼ 𝐋_ν(z) ∼ 2(½z)^{ν+1}/(√πΓ(ν + 3/2))`. -/
theorem tendsto_struve_zero_scaled (ν : ℂ) :
    Tendsto (fun z => struveH ν z / (1 / 2 * z) ^ (ν + 1)) (𝓝[≠] 0) (𝓝 (2 / (√π * Gamma (ν + 3 / 2)))) ∧
    Tendsto (fun z => struveL ν z / (1 / 2 * z) ^ (ν + 1)) (𝓝[≠] 0) (𝓝 (2 / (√π * Gamma (ν + 3 / 2)))) := by
  have hc := continuous_pseries_struveC ν
  have h0 : pseries (struveC ν) 0 = 2 / (√π * Gamma (ν + 3 / 2)) := by
    have h1 : pseries (struveC ν) 0 = struveC ν 0 := by
      rw [pseries, tsum_eq_single 0 fun k hk => by rw [zero_pow hk, mul_zero], pow_zero, mul_one]
    have h2 := struveC_zero ν
    rw [h1, show (2 : ℂ) / (√π * Gamma (ν + 3 / 2)) = 2 * (1 / (√π * Gamma (ν + 3 / 2))) by ring, ← h2]; ring
  have hq : ∀ᶠ z : ℂ in 𝓝[≠] 0, (1 / 2 * z) ^ (ν + 1) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with z hz using cpow_ne_zero_iff.2 (Or.inl (mul_ne_zero (by norm_num) hz))
  constructor
  · have h := ((hc.comp (by fun_prop : Continuous fun z : ℂ => 1 / 4 * z ^ 2)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simp only [Function.comp_apply, zero_pow two_ne_zero, mul_zero, h0] at h
    refine h.congr' ?_
    filter_upwards [hq] with z hz
    rw [struveH_eq, mul_div_cancel_left₀ _ hz]; rfl
  · have h := ((hc.comp (by fun_prop : Continuous fun z : ℂ => -(1 / 4 * z ^ 2))).tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simp only [Function.comp_apply, zero_pow two_ne_zero, mul_zero, neg_zero, h0] at h
    refine h.congr' ?_
    filter_upwards [hq] with z hz
    rw [struveL_eq, mul_div_cancel_left₀ _ hz]; rfl

/-- The limits at `0+` that follow from `f(x) ∼ c(½x)^{ν+1}`. -/
theorem struve_zero_cases {f : ℝ → ℝ} {ν : ℝ} (h : Tendsto (fun x => f x / (x / 2) ^ (ν + 1)) (𝓝[>] 0) (𝓝 (2 / (√π * Real.Gamma (ν + 3 / 2))))) :
    (-1 < ν → Tendsto f (𝓝[>] 0) (𝓝 0)) ∧ (ν = -1 → Tendsto f (𝓝[>] 0) (𝓝 (2 / π))) ∧
    (ν < -1 → (∀ n : ℕ, ν + 3 / 2 ≠ -n) → Tendsto (fun x => Real.Gamma (ν + 3 / 2) * f x) (𝓝[>] 0) atTop) := by
  have hπ := Real.pi_pos
  have hback : ∀ᶠ x : ℝ in 𝓝[>] 0, f x / (x / 2) ^ (ν + 1) * (x / 2) ^ (ν + 1) = f x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : (0 : ℝ) < x := hx
    exact div_mul_cancel₀ _ (by positivity : 0 < (x / 2) ^ (ν + 1)).ne'
  have hhalf : Tendsto (fun x : ℝ => x / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with x hx; exact half_pos hx⟩
    have : Tendsto (fun x : ℝ => x / 2) (𝓝 0) (𝓝 (0 / 2)) := tendsto_id.div_const 2
    rw [zero_div] at this; exact this.mono_left nhdsWithin_le_nhds
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 h2 => ?_⟩
  · have hp : Tendsto (fun x : ℝ => (x / 2) ^ (ν + 1)) (𝓝[>] 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 (ν + 1) (Or.inr (by linarith))).tendsto.mono_left nhdsWithin_le_nhds).comp hhalf
      rwa [Real.zero_rpow (by linarith)] at this
    have := h.mul hp
    rw [mul_zero] at this; exact this.congr' hback
  · subst h1
    have e : 2 / (√π * Real.Gamma (-1 + 3 / 2)) = 2 / π := by
      rw [show (-1 : ℝ) + 3 / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq, Real.mul_self_sqrt hπ.le]
    rw [e] at h
    simpa using h
  · have hG := Real.Gamma_ne_zero h2
    have hp : Tendsto (fun x : ℝ => (x / 2) ^ (ν + 1)) (𝓝[>] 0) atTop := (tendsto_rpow_neg_nhdsGT_zero (by linarith)).comp hhalf
    have h3 := h.const_mul (Real.Gamma (ν + 3 / 2))
    have e : Real.Gamma (ν + 3 / 2) * (2 / (√π * Real.Gamma (ν + 3 / 2))) = 2 / √π := by
      generalize Real.Gamma (ν + 3 / 2) = G at hG ⊢; field_simp
    rw [e] at h3
    refine (h3.pos_mul_atTop (by positivity) hp).congr' ?_
    filter_upwards [hback] with x hx
    rw [mul_assoc, hx]

theorem struve_zero_real (ν : ℝ) : Tendsto (fun x => struveHr ν x / (x / 2) ^ (ν + 1)) (𝓝[>] 0) (𝓝 (2 / (√π * Real.Gamma (ν + 3 / 2)))) ∧
    Tendsto (fun x => struveLr ν x / (x / 2) ^ (ν + 1)) (𝓝[>] 0) (𝓝 (2 / (√π * Real.Gamma (ν + 3 / 2)))) := by
  obtain ⟨h1, h2⟩ := tendsto_struve_zero_scaled ν
  have hx : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx using ofReal_ne_zero.2 (ne_of_gt hx)
  have e : (2 / (√π * Gamma ((ν : ℂ) + 3 / 2)) : ℂ) = ((2 / (√π * Real.Gamma (ν + 3 / 2)) : ℝ) : ℂ) := by
    rw [show (ν : ℂ) + 3 / 2 = ((ν + 3 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]; push_cast; rfl
  have hp {x : ℝ} (hx : 0 < x) : (1 / 2 * (x : ℂ)) ^ ((ν : ℂ) + 1) = (((x / 2) ^ (ν + 1) : ℝ) : ℂ) := by
    have := struve_half_cpow (ν + 1) hx; rwa [show ((ν + 1 : ℝ) : ℂ) = ν + 1 by push_cast; rfl] at this
  rw [e] at h1 h2
  constructor
  · refine ((continuous_re.tendsto _).comp (h1.comp hx)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [Function.comp_apply]
    rw [(struve_hasSum_real ν hx).2.2, hp hx, ← ofReal_div, ofReal_re]
  · refine ((continuous_re.tendsto _).comp (h2.comp hx)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [Function.comp_apply]
    rw [(struve_hasSum_real ν hx).2.1, hp hx, ← ofReal_div, ofReal_re]

/-- **Figures 11.3.1, 11.3.3** at `0+`: `𝐇_ν → 0` for `ν > −1`, `𝐇_{−1} → 2/π`, `|𝐇_ν| → ∞` with the sign of `Γ(ν + 3/2)` for `ν < −1`, `ν ≠ −3/2, −5/2, …`
(so `𝐇_{−2} → −∞`, `𝐇_{−3} → ∞`). -/
theorem struveHr_zero (ν : ℝ) : (-1 < ν → Tendsto (struveHr ν) (𝓝[>] 0) (𝓝 0)) ∧ (ν = -1 → Tendsto (struveHr ν) (𝓝[>] 0) (𝓝 (2 / π))) ∧
    (ν < -1 → (∀ n : ℕ, ν + 3 / 2 ≠ -n) → Tendsto (fun x => Real.Gamma (ν + 3 / 2) * struveHr ν x) (𝓝[>] 0) atTop) :=
  struve_zero_cases (struve_zero_real ν).1

/-- **Figures 11.3.13, 11.3.15** at `0+`: the same for `𝐋_ν`. -/
theorem struveLr_zero (ν : ℝ) : (-1 < ν → Tendsto (struveLr ν) (𝓝[>] 0) (𝓝 0)) ∧ (ν = -1 → Tendsto (struveLr ν) (𝓝[>] 0) (𝓝 (2 / π))) ∧
    (ν < -1 → (∀ n : ℕ, ν + 3 / 2 ≠ -n) → Tendsto (fun x => Real.Gamma (ν + 3 / 2) * struveLr ν x) (𝓝[>] 0) atTop) :=
  struve_zero_cases (struve_zero_real ν).2

/-! ### `𝐋_ν` -/

theorem struveD_pos {ν : ℝ} {k : ℕ} (h : 0 < ν + k + 3 / 2) : 0 < struveD ν k :=
  mul_pos (inv_pos.2 (Real.Gamma_pos_of_pos (by positivity))) (inv_pos.2 (Real.Gamma_pos_of_pos h))

/-- `d_0 ≤ 0` for `−5/2 ≤ ν ≤ −3/2`, `d_0 ≥ 0` for `ν ≥ −3/2`. -/
theorem struveD_zero_sign {ν : ℝ} : (-(5 / 2) ≤ ν → ν ≤ -(3 / 2) → struveD ν 0 ≤ 0) ∧ (-(3 / 2) ≤ ν → 0 ≤ struveD ν 0) := by
  have h0 : 0 ≤ (Real.Gamma ((0 : ℕ) + 3 / 2))⁻¹ := (inv_pos.2 (Real.Gamma_pos_of_pos (by norm_num))).le
  constructor
  · intro h1 h2
    refine mul_nonpos_of_nonneg_of_nonpos h0 (inv_nonpos.2 ?_)
    rw [Nat.cast_zero, add_zero]
    rcases h2.eq_or_lt with h | h
    · rw [h]; norm_num [Real.Gamma_zero]
    · have h3 : Real.Gamma (ν + 3 / 2) = Real.Gamma (ν + 3 / 2 + 1) / (ν + 3 / 2) := by
        have hne : ν + 3 / 2 ≠ 0 := by linarith
        rw [eq_div_iff hne, Real.Gamma_add_one hne, mul_comm]
      rw [h3]
      exact div_nonpos_of_nonneg_of_nonpos (Real.Gamma_nonneg_of_nonneg (by linarith)) (by linarith)
  · intro h1
    exact mul_nonneg h0 (inv_nonneg.2 (Real.Gamma_nonneg_of_nonneg (by rw [Nat.cast_zero]; linarith)))

/-- **Figures 11.3.13, 11.3.15**: `𝐋_ν(x) > 0`, `ν ≥ −3/2`. -/
theorem struveLr_pos {ν : ℝ} (hν : -(3 / 2) ≤ ν) {x : ℝ} (hx : 0 < x) : 0 < struveLr ν x := by
  have h := (struve_hasSum_real ν hx).1
  have hd (k : ℕ) (hk : 1 ≤ k) : 0 < struveD ν k := struveD_pos (by have : (1 : ℝ) ≤ k := by exact_mod_cast hk
                                                                    linarith)
  rw [← h.tsum_eq]
  refine h.summable.tsum_pos (fun k => ?_) 1 (mul_pos (hd 1 le_rfl) (by positivity))
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact mul_nonneg (struveD_zero_sign.2 hν) (by positivity)
  · exact (mul_pos (hd k hk) (by positivity)).le

/-- **Figures 11.3.13, 11.3.15**: `𝐋_ν` is strictly increasing on `(0, ∞)` for `ν ≥ −1` and for `−5/2 ≤ ν ≤ −3/2`. -/
theorem struveLr_strictMonoOn {ν : ℝ} (hν : -1 ≤ ν ∨ -(5 / 2) ≤ ν ∧ ν ≤ -(3 / 2)) : StrictMonoOn (struveLr ν) (Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : (0 : ℝ) < x := hx
  have hy0 : (0 : ℝ) < y := hy
  have hx2 : 0 < x / 2 := by positivity
  have hxy2 : x / 2 < y / 2 := by linarith
  have hx' := (struve_hasSum_real ν hx0).1
  have hy' := (struve_hasSum_real ν hy0).1
  have hν' : -(5 / 2) ≤ ν := by rcases hν with h | h <;> [linarith; exact h.1]
  have hle (k : ℕ) : struveD ν k * (x / 2) ^ (ν + 1 + 2 * k) ≤ struveD ν k * (y / 2) ^ (ν + 1 + 2 * k) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [Nat.cast_zero, mul_zero, add_zero]
      rcases hν with h | h
      · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx2.le hxy2.le (by linarith)) (struveD_zero_sign.2 (by linarith))
      · exact mul_le_mul_of_nonpos_left (Real.rpow_le_rpow_of_nonpos hx2 hxy2.le (by linarith)) (struveD_zero_sign.1 h.1 h.2)
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hd : 0 ≤ struveD ν k := mul_nonneg (inv_nonneg.2 (Real.Gamma_nonneg_of_nonneg (by positivity)))
        (inv_nonneg.2 (Real.Gamma_nonneg_of_nonneg (by linarith)))
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx2.le hxy2.le (by linarith)) hd
  have hlt : struveD ν 2 * (x / 2) ^ (ν + 1 + 2 * (2 : ℕ)) < struveD ν 2 * (y / 2) ^ (ν + 1 + 2 * (2 : ℕ)) :=
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx2.le hxy2 (by push_cast; linarith)) (struveD_pos (by push_cast; linarith))
  rw [← hx'.tsum_eq, ← hy'.tsum_eq]
  exact Summable.tsum_lt_tsum hle hlt hx'.summable hy'.summable

/-- **Figures 11.3.13, 11.3.15**: `𝐋_ν(x) → ∞` as `x → ∞`, `ν ≥ −5/2`. -/
theorem tendsto_struveLr_atTop {ν : ℝ} (hν : -1 ≤ ν ∨ -(5 / 2) ≤ ν ∧ ν ≤ -(3 / 2)) : Tendsto (struveLr ν) atTop atTop := by
  have hν' : -(5 / 2) ≤ ν := by rcases hν with h | h <;> [linarith; exact h.1]
  have hd2 : 0 < struveD ν 2 := struveD_pos (by push_cast; linarith)
  have hT : Tendsto (fun x : ℝ => struveD ν 2 * (x / 2) ^ (ν + 1 + 2 * (2 : ℕ)) + min (struveD ν 0) 0) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (((tendsto_rpow_atTop (by push_cast; linarith)).comp (tendsto_id.atTop_div_const two_pos)).const_mul_atTop hd2)
  refine tendsto_atTop_mono' _ ?_ hT
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hx0 : 0 < x := by linarith
  have h := (struve_hasSum_real ν hx0).1
  have hdk (k : ℕ) (hk : 1 ≤ k) : 0 ≤ struveD ν k := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact mul_nonneg (inv_nonneg.2 (Real.Gamma_nonneg_of_nonneg (by positivity))) (inv_nonneg.2 (Real.Gamma_nonneg_of_nonneg (by linarith)))
  have h0 : min (struveD ν 0) 0 ≤ struveD ν 0 * (x / 2) ^ (ν + 1 + 2 * (0 : ℕ)) := by
    rw [Nat.cast_zero, mul_zero, add_zero]
    rcases hν with h1 | h1
    · exact (min_le_right _ _).trans (mul_nonneg (struveD_zero_sign.2 (by linarith)) (by positivity))
    · refine (min_le_left _ _).trans ?_
      have h2 : (x / 2) ^ (ν + 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      nlinarith [struveD_zero_sign.1 h1.1 h1.2]
  have hsum := sum_le_hasSum ({0, 2} : Finset ℕ) (fun k hk => mul_nonneg (hdk k (by
    simp only [Finset.mem_insert, not_or] at hk; omega)) (by positivity)) h
  rw [Finset.sum_pair (by norm_num)] at hsum
  linarith

/-! ### `𝐇_ν` -/

/-- `𝐇_{1/2}(z) = 2(½z)^{1/2}(1 − cos z)/(√πz)`, `z ≠ 0`. -/
theorem struveH_half {z : ℂ} (hz : z ≠ 0) : struveH (1 / 2) z = 2 * (1 / 2 * z) ^ (1 / 2 : ℂ) / √π * ((1 - cos z) / z) := by
  have hs : ∫ t in (0 : ℝ)..1, sin (z * t) = (1 - cos z) / z := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => -cos (z * t) / z) (fun t _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · simp only [ofReal_one, mul_one, ofReal_zero, mul_zero, Complex.cos_zero]; ring
    · have h1 : HasDerivAt (fun t : ℝ => z * (t : ℂ)) z t := by simpa using ((hasDerivAt_id t).ofReal_comp).const_mul z
      refine ((((Complex.hasDerivAt_cos (z * t)).comp t h1).neg).div_const z).congr_deriv ?_
      field_simp
  rw [dlmf_11_5_1 (by norm_num) hz, sub_self, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, Complex.Gamma_one, mul_one]
  simp only [cpow_zero, one_mul, hs]

/-- **Figure 11.3.1**, `ν = ½`: `𝐇_{1/2}(x) = √(2/(πx))(1 − cos x) ≥ 0`, `x > 0`. -/
theorem struveH_half_ofReal {x : ℝ} (hx : 0 < x) : struveHr (1 / 2) x = √(2 / (π * x)) * (1 - Real.cos x) ∧ 0 ≤ struveHr (1 / 2) x := by
  have hπ := Real.pi_pos
  have h : struveHr (1 / 2) x = √(2 / (π * x)) * (1 - Real.cos x) := by
    have h1 := struveH_half (ofReal_ne_zero.2 hx.ne')
    have h2 := struve_half_cpow (1 / 2) hx
    rw [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; rfl] at h2
    have e : 2 * (x / 2) ^ (1 / 2 : ℝ) / √π * ((1 - Real.cos x) / x) = √(2 / (π * x)) * (1 - Real.cos x) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div' _ two_pos.le, Real.sqrt_div' _ (by positivity), Real.sqrt_mul hπ.le]
      have hs2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      have hsx := Real.mul_self_sqrt hx.le
      have p1 : 0 < √x := Real.sqrt_pos.2 hx
      have p2 : 0 < √(2 : ℝ) := by positivity
      have p3 : 0 < √π := Real.sqrt_pos.2 hπ
      have e1 : 2 * (√x / √2) / √π / x = √2 / (√π * √x) := by
        rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
        have h22 : 2 / √(2 : ℝ) = √2 := by rw [div_eq_iff p2.ne', hs2]
        rw [show 2 * (√x / √2) * (√π * √x) = 2 / √2 * √π * (√x * √x) by ring, hsx, h22]; ring
      rw [← e1]; ring
    rw [struveHr, show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; rfl, h1, h2, ← e, show 2 * (((x / 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ) / √π * ((1 - cos x) / x) =
      ((2 * (x / 2) ^ (1 / 2 : ℝ) / √π * ((1 - Real.cos x) / x) : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
  exact ⟨h, by rw [h]; exact mul_nonneg (Real.sqrt_nonneg _) (by linarith [Real.cos_le_one x])⟩

/-- **Figures 11.3.1, 11.3.9**, `ν = ½`: the zeros `z ≠ 0` of `𝐇_{1/2}` are exactly `±2π, ±4π, …`. -/
theorem struveH_half_eq_zero_iff {z : ℂ} (hz : z ≠ 0) : struveH (1 / 2) z = 0 ↔ ∃ n : ℤ, z = n * (2 * π) := by
  have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.pi_pos)
  have hq : 2 * (1 / 2 * z) ^ (1 / 2 : ℂ) / √π ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero (cpow_ne_zero_iff.2 (Or.inl (mul_ne_zero (by norm_num) hz)))) hsπ
  rw [struveH_half hz, mul_eq_zero, or_iff_right hq, div_eq_zero_iff, or_iff_left hz, sub_eq_zero, eq_comm, Complex.cos_eq_one_iff]
  exact ⟨fun ⟨n, h⟩ => ⟨n, h.symm⟩, fun ⟨n, h⟩ => ⟨n, h.symm⟩⟩

/-- `∫₀¹(1 − t²)^a sin(xt)dt > 0` for `a > 0`, `x > 0`. -/
theorem integral_poisson_sin_pos {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 < x) : 0 < ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ a * Real.sin (x * t) := by
  set u : ℝ → ℝ := fun t => (1 - t ^ 2) ^ a
  set u' : ℝ → ℝ := fun t => -(2 * a * t * (1 - t ^ 2) ^ (a - 1))
  set v : ℝ → ℝ := fun t => (1 - Real.cos (x * t)) / x
  have hu : ContinuousOn u (uIcc 0 1) := (Continuous.rpow_const (by fun_prop) fun _ => Or.inr ha.le).continuousOn
  have hv : Continuous v := by fun_prop
  have hdu : ∀ t ∈ Ioo (min 0 1 : ℝ) (max 0 1), HasDerivAt u (u' t) t := fun t ht => by
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
    have h0 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    refine (((hasDerivAt_pow 2 t).const_sub 1).rpow_const (Or.inl h0.ne')).congr_deriv ?_
    simp only [u']; push_cast; ring
  have hdv : ∀ t ∈ Ioo (min 0 1 : ℝ) (max 0 1), HasDerivAt v (Real.sin (x * t)) t := fun t _ => by
    have h1 : HasDerivAt (fun t : ℝ => x * t) x t := by simpa using (hasDerivAt_id t).const_mul x
    refine ((h1.cos.const_sub 1).div_const x).congr_deriv ?_
    field_simp
  have hiu : IntervalIntegrable u' volume 0 1 := by
    have h := (intervalIntegrable_one_sub_sq_rpow (r := a - 1) (by linarith)).continuousOn_mul (g := fun t : ℝ => -(2 * a * t)) (by fun_prop)
    refine h.congr fun t _ => ?_
    simp only [u']; ring
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu hv.continuousOn hdu hdv hiu (Continuous.intervalIntegrable (by fun_prop) _ _)
  have b1 : u 1 = 0 := by simp only [u]; norm_num [Real.zero_rpow ha.ne']
  have b0 : v 0 = 0 := by simp [v]
  rw [b1, b0, zero_mul, mul_zero, sub_zero, zero_sub] at h
  change 0 < ∫ t in (0 : ℝ)..1, u t * Real.sin (x * t)
  rw [h, ← intervalIntegral.integral_neg]
  have hi : IntervalIntegrable (fun t => -(u' t * v t)) volume 0 1 := (hiu.mul_continuousOn hv.continuousOn).neg
  have hnn (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : 0 ≤ -(u' t * v t) := by
    have h0 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have h1 : 0 ≤ v t := div_nonneg (by linarith [Real.cos_le_one (x * t)]) hx.le
    have h2 : 0 ≤ 2 * a * t * (1 - t ^ 2) ^ (a - 1) := by have := ht.1; positivity
    simp only [u']; nlinarith
  -- compare with a short interval, where `0 < xt < 2π`
  set b := min 1 (1 / x)
  have hb0 : 0 < b := lt_min one_pos (by positivity)
  have hb1 : b ≤ 1 := min_le_left _ _
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hi' : IntegrableOn (fun t => -(u' t * v t)) (Ioo 0 1) := ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hi).mono_set Ioo_subset_Ioc_self
  have hsub : Ioo 0 b ⊆ Ioo 0 1 := Ioo_subset_Ioo_right hb1
  refine lt_of_lt_of_le ?_ (setIntegral_mono_set hi' ((ae_restrict_mem measurableSet_Ioo).mono hnn) (Eventually.of_forall fun t h => hsub h))
  have h3 := setIntegral_lt_of_lt measurableSet_Ioo (volume_Ioo_pos hb0) (f := fun _ => 0) (integrable_zero ℝ ℝ _) (hi'.mono_set hsub) fun t ht => by
    have h0 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hxt : 0 < x * t := mul_pos hx ht.1
    have hxt1 : x * t < 1 := by
      have : t < 1 / x := ht.2.trans_le (min_le_right _ _)
      rwa [lt_div_iff₀ hx, mul_comm] at this
    have hcos : Real.cos (x * t) < 1 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_gt_three]) hxt
      rwa [Real.cos_zero] at this
    have h1 : 0 < v t := div_pos (by linarith) hx
    have h2 : 0 < 2 * a * t * (1 - t ^ 2) ^ (a - 1) := by have := ht.1; positivity
    simp only [u']; nlinarith
  rwa [integral_zero] at h3

/-- **Figures 11.3.1, 11.3.5**: `𝐇_ν(x) > 0` for `ν > ½`, `x > 0`. -/
theorem struveHr_pos {ν : ℝ} (hν : 1 / 2 < ν) {x : ℝ} (hx : 0 < x) : 0 < struveHr ν x := by
  have h := dlmf_11_5_1 (ν := (ν : ℂ)) (by simp; linarith) (z := (x : ℂ)) (ofReal_ne_zero.2 hx.ne')
  have e : ∫ t in (0 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ ((ν : ℂ) - 1 / 2) * sin ((x : ℂ) * t) =
      ((∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.sin (x * t) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [ofReal_mul, ofReal_cpow (by nlinarith [ht.1, ht.2])]; push_cast; rfl
  rw [e, struve_half_cpow ν hx, Gamma_half_ofReal] at h
  have hG := Real.Gamma_pos_of_pos (show 0 < ν + 1 / 2 by linarith)
  have hI := integral_poisson_sin_pos (a := ν - 1 / 2) (by linarith) hx
  have hπ := Real.pi_pos
  rw [struveHr, h, show 2 * (((x / 2) ^ ν : ℝ) : ℂ) / (√π * (Real.Gamma (ν + 1 / 2) : ℝ)) * ((∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.sin (x * t) : ℝ) : ℂ) =
    ((2 * (x / 2) ^ ν / (√π * Real.Gamma (ν + 1 / 2)) * ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.sin (x * t) : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
  positivity

end Azurite.DLMF
