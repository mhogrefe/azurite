/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Transcendental.GammaComplexNear

@[expose] public section

/-!
# The logarithm of the complex gamma function

`logGamma z` is the principal branch of `ln Γ(z)` (DLMF §5.9(ii), §5.11): the function that is analytic off `(−∞, 0]`, real on the
positive real axis, with `exp (logGamma z) = Γ(z)`.  It is not `Log (Γ(z))`: its imaginary part is unbounded.

* **Definition.**  `stirlingLog y = (y − ½) Log y − y + ½ ln (2π) + J(y)` with Binet's function `J` is a logarithm of `Γ(y)` on the
  slit plane, and `logGamma z = stirlingLog (z + N) − ∑_{j<N} Log (z + j)` with `N` the least natural number with `Re z + N ≥ 1`.  On
  the negative real axis the principal logarithms give the limit from above, `ln |Γ(x)| + iπ ⌊x⌋` (`logGamma_ofReal_of_neg`).
* `logGamma_eq_stirlingLog`: the two agree on the slit plane; `logGamma_sub_sum`: any shift may be used in the right half plane.
* `logGamma_add_one`: `logGamma (z + 1) = logGamma z + Log z`; `exp_logGamma`; `logGamma_ofReal`: `ln Γ(x)` for `x > 0`;
  `logGamma_conj`.
* **The branch of a sum of logarithms** (`ArgTrack`): for factors in the open first quadrant the sum of the arguments is followed by a
  count `m` of quarter turns: `P (−i)^m` stays in the right half plane.
* **The reflection formula** (`logGamma_reflect`): `logGamma z + logGamma (1 − z) = ln π − ℓ(z)` in the upper half plane, with the
  logarithm `ℓ(z) = −iπz + iπ/2 − ln 2 + Log (1 − e^{2πiz})` of `sin (πz)`, and its parts (`re_logGamma_reflect`,
  `im_logGamma_reflect`).
* `re_logGamma_one_add`: `Re logGamma (1 + ib) = −½ ln (sinh (πb)/(πb))`, between `−(πb)²/12` and `−(πb)²/12 (1 − (πb)²)`.

The identities of branches come from one principle (`eq_of_exp_eq`): two continuous logarithms of the same function on a connected set
agree if they agree at a point.
-/

namespace Azurite.CGamma

open Complex Finset
open scoped Real

/-! ### Two continuous logarithms -/

/-- **Two continuous logarithms** of one function on a preconnected set agree everywhere if they agree at a point. -/
theorem eq_of_exp_eq {S : Set ℂ} (hS : IsPreconnected S) {f g : ℂ → ℂ} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (h : ∀ z ∈ S, cexp (f z) = cexp (g z)) {z₀ : ℂ} (h₀ : z₀ ∈ S) (he : f z₀ = g z₀) {z : ℂ} (hz : z ∈ S) : f z = g z := by
  set φ : ℂ → ℝ := fun w => ((f w - g w) / (2 * π * I)).re with hφ
  have hφc : ContinuousOn φ S := Complex.continuous_re.comp_continuousOn ((hf.sub hg).div_const _)
  have hint : ∀ w ∈ S, ∃ n : ℤ, f w - g w = n * (2 * π * I) ∧ φ w = n := fun w hw => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (h w hw)
    refine ⟨n, by rw [hn]; ring, ?_⟩
    have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    rw [hφ]
    simp only
    rw [hn, add_sub_cancel_left, mul_div_assoc, div_self h2, mul_one, intCast_re]
  have h0 : φ z₀ = 0 := by rw [hφ]; simp [he]
  obtain ⟨n, hn, hn'⟩ := hint z hz
  have himg := hS.image φ hφc
  by_cases hn0 : n = 0
  · rw [hn0, Int.cast_zero, zero_mul] at hn
    exact sub_eq_zero.mp hn
  exfalso
  have hmem0 : (0 : ℝ) ∈ φ '' S := ⟨z₀, h₀, h0⟩
  have hmemn : (n : ℝ) ∈ φ '' S := ⟨z, hz, hn'⟩
  have hsub : Set.uIcc (0 : ℝ) n ⊆ φ '' S := himg.ordConnected.uIcc_subset hmem0 hmemn
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
    exact_mod_cast this
  obtain ⟨t, ht, htk⟩ : ∃ t ∈ Set.uIcc (0 : ℝ) n, ∀ k : ℤ, (k : ℝ) ≠ t := by
    rcases le_total (0 : ℝ) n with h | h
    · rw [abs_of_nonneg h] at hn1
      refine ⟨1 / 2, by rw [Set.mem_uIcc]; left; constructor <;> linarith, fun k hk => ?_⟩
      have : (2 * k : ℤ) = 1 := by
        have : (2 * (k : ℝ)) = 1 := by linarith
        exact_mod_cast this
      omega
    · rw [abs_of_nonpos h] at hn1
      refine ⟨-(1 / 2), by rw [Set.mem_uIcc]; right; constructor <;> linarith, fun k hk => ?_⟩
      have : (2 * k : ℤ) = -1 := by
        have : (2 * (k : ℝ)) = -1 := by linarith
        exact_mod_cast this
      omega
  obtain ⟨w, hw, hwv⟩ := hsub ht
  obtain ⟨k, -, hk⟩ := hint w hw
  exact htk k (by rw [← hk, hwv])

/-! ### Stirling's logarithm -/

/-- **Stirling's logarithm of `Γ`**: `(y − ½) Log y − y + ½ ln (2π) + J(y)`. -/
noncomputable def stirlingLog (y : ℂ) : ℂ := stirlingMain y + DLMF.stirlingJ y

theorem exp_stirlingLog {y : ℂ} (hy : y ∈ slitPlane) : cexp (stirlingLog y) = Gamma y := by
  rw [DLMF.Gamma_eq_exp_stirlingJ hy, stirlingLog, stirlingMain]
  congr 2
  rw [show (2 : ℂ) * π = ((2 * π : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_log (by positivity)]
  push_cast
  ring

theorem continuousOn_stirlingLog : ContinuousOn stirlingLog slitPlane := by
  unfold stirlingLog stirlingMain
  refine ContinuousOn.add (ContinuousOn.add (ContinuousOn.sub (ContinuousOn.mul (by fun_prop) ?_) (by fun_prop)) (by fun_prop))
    DLMF.differentiableOn_stirlingJ.continuousOn
  exact fun z hz => (continuousAt_clog hz).continuousWithinAt

theorem add_natCast_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) (n : ℕ) : z + n ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hz ⊢
  rcases hz with h | h
  · left
    simp only [add_re, natCast_re]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · right
    simpa using h

theorem add_one_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) : z + 1 ∈ slitPlane := by
  simpa using add_natCast_mem_slitPlane hz 1

theorem isPreconnected_slitPlane : IsPreconnected slitPlane :=
  (Complex.starConvex_one_slitPlane.isPathConnected (by simp)).isConnected.isPreconnected

/-- Stirling's logarithm is real on the positive real axis: it is `ln Γ(x)`. -/
theorem stirlingLog_ofReal {x : ℝ} (hx : 0 < x) : stirlingLog x = (Real.log (Real.Gamma x) : ℂ) := by
  have him : (stirlingLog x).im = 0 := by
    rw [stirlingLog, stirlingMain, DLMF.stirlingJ_ofReal, ← Complex.ofReal_log hx.le]
    simp
  have hexp := exp_stirlingLog (ofReal_mem_slitPlane.mpr hx)
  rw [Complex.Gamma_ofReal] at hexp
  have hre : Real.exp (stirlingLog x).re = Real.Gamma x := by
    have h1 : stirlingLog x = ((stirlingLog x).re : ℂ) := by
      apply Complex.ext <;> simp [him]
    rw [h1, ← Complex.ofReal_exp] at hexp
    exact_mod_cast hexp
  apply Complex.ext
  · rw [ofReal_re, ← hre, Real.log_exp]
  · rw [him, ofReal_im]

/-- **The recurrence** of Stirling's logarithm on the slit plane. -/
theorem stirlingLog_add_one {y : ℂ} (hy : y ∈ slitPlane) : stirlingLog (y + 1) = stirlingLog y + Complex.log y := by
  refine eq_of_exp_eq (f := fun y => stirlingLog (y + 1)) (g := fun y => stirlingLog y + Complex.log y) isPreconnected_slitPlane
    ?_ ?_ (fun z hz => ?_) (z₀ := 1) (by simp) ?_ hy
  · exact continuousOn_stirlingLog.comp (by fun_prop) fun z hz => add_one_mem_slitPlane hz
  · exact continuousOn_stirlingLog.add fun z hz => (continuousAt_clog hz).continuousWithinAt
  · rw [exp_stirlingLog (add_one_mem_slitPlane hz), Complex.exp_add, exp_stirlingLog hz, Complex.exp_log (slitPlane_ne_zero hz),
      Complex.Gamma_add_one _ (slitPlane_ne_zero hz), mul_comm]
  · have h1 := stirlingLog_ofReal (x := 1) one_pos
    have h2 := stirlingLog_ofReal (x := 2) two_pos
    rw [show ((1 : ℝ) : ℂ) = 1 by norm_num] at h1
    rw [show ((2 : ℝ) : ℂ) = 1 + 1 by norm_num] at h2
    rw [h1, h2, Real.Gamma_one, Real.Gamma_two, Real.log_one, Complex.log_one]
    simp

/-- The recurrence, `n` times. -/
theorem stirlingLog_add_nat {y : ℂ} (hy : y ∈ slitPlane) (n : ℕ) :
    stirlingLog (y + n) = stirlingLog y + ∑ j ∈ range n, Complex.log (y + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show y + ((n + 1 : ℕ) : ℂ) = y + (n : ℂ) + 1 by push_cast; ring, stirlingLog_add_one (add_natCast_mem_slitPlane hy n), ih,
      sum_range_succ]
    ring

/-! ### The principal branch -/

/-- The least shift `N` with `Re z + N ≥ 1`. -/
noncomputable def logGammaShift (z : ℂ) : ℕ := ⌈1 - z.re⌉₊

/-- **The principal branch of `ln Γ(z)`.** -/
noncomputable def logGamma (z : ℂ) : ℂ :=
  stirlingLog (z + logGammaShift z) - ∑ j ∈ range (logGammaShift z), Complex.log (z + j)

theorem one_le_re_add_logGammaShift (z : ℂ) : 1 ≤ (z + logGammaShift z).re := by
  have := Nat.le_ceil (1 - z.re)
  simp only [add_re, natCast_re, logGammaShift]
  linarith

theorem logGamma_eq_stirlingLog {z : ℂ} (hz : z ∈ slitPlane) : logGamma z = stirlingLog z := by
  rw [logGamma, stirlingLog_add_nat hz]
  ring

/-- **Any shift** gives the principal branch in the slit plane. -/
theorem logGamma_sub_sum {u : ℂ} (hu : u ∈ slitPlane) (δ : ℕ) :
    logGamma u = stirlingLog (u + δ) - ∑ j ∈ range δ, Complex.log (u + j) := by
  rw [logGamma_eq_stirlingLog hu, stirlingLog_add_nat hu]
  ring

theorem continuousOn_logGamma : ContinuousOn logGamma slitPlane :=
  continuousOn_stirlingLog.congr fun _ hz => logGamma_eq_stirlingLog hz

theorem logGamma_ofReal {x : ℝ} (hx : 0 < x) : logGamma x = (Real.log (Real.Gamma x) : ℂ) := by
  rw [logGamma_eq_stirlingLog (ofReal_mem_slitPlane.mpr hx), stirlingLog_ofReal hx]

/-- `exp (logGamma z) = Γ(z)` away from the poles. -/
theorem exp_logGamma {z : ℂ} (hz : ∀ m : ℕ, z ≠ -m) : cexp (logGamma z) = Gamma z := by
  have hy : z + logGammaShift z ∈ slitPlane :=
    mem_slitPlane_of_re_pos (by linarith [one_le_re_add_logGammaShift z])
  have key : ∀ n : ℕ, Gamma (z + n) = Gamma z * ∏ j ∈ range n, (z + j) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have h0 : z + (n : ℂ) ≠ 0 := fun h => hz n (by linear_combination h)
      rw [show z + ((n + 1 : ℕ) : ℂ) = z + (n : ℂ) + 1 by push_cast; ring, Complex.Gamma_add_one _ h0, ih, prod_range_succ]
      ring
  have hne : ∀ j ∈ range (logGammaShift z), z + (j : ℂ) ≠ 0 := fun j _ h => hz j (by linear_combination h)
  rw [logGamma, Complex.exp_sub, exp_stirlingLog hy, Complex.exp_sum, key,
    prod_congr rfl fun j hj => Complex.exp_log (hne j hj)]
  exact mul_div_cancel_right₀ _ (prod_ne_zero_iff.mpr hne)

/-- The real part is `ln |Γ(z)|`. -/
theorem re_logGamma {z : ℂ} (hz : ∀ m : ℕ, z ≠ -m) : (logGamma z).re = Real.log ‖Gamma z‖ := by
  rw [← exp_logGamma hz, Complex.norm_exp, Real.log_exp]

/-- **Conjugation** in the slit plane. -/
theorem logGamma_conj {z : ℂ} (hz : z ∈ slitPlane) : logGamma ((starRingEnd ℂ) z) = (starRingEnd ℂ) (logGamma z) := by
  have hc : ∀ w ∈ slitPlane, (starRingEnd ℂ) w ∈ slitPlane := fun w hw => by
    rw [mem_slitPlane_iff] at hw ⊢
    rcases hw with h | h
    · left; simpa using h
    · right; simpa using h
  refine eq_of_exp_eq (f := fun w => logGamma ((starRingEnd ℂ) w)) (g := fun w => (starRingEnd ℂ) (logGamma w))
    isPreconnected_slitPlane ?_ ?_ (fun w hw => ?_) (z₀ := 1) (by simp) ?_ hz
  · exact continuousOn_logGamma.comp Complex.continuous_conj.continuousOn hc
  · exact Complex.continuous_conj.comp_continuousOn continuousOn_logGamma
  · rw [logGamma_eq_stirlingLog (hc w hw), exp_stirlingLog (hc w hw), Complex.exp_conj, logGamma_eq_stirlingLog hw,
      exp_stirlingLog hw, Complex.Gamma_conj]
  · have h1 := logGamma_ofReal (x := 1) one_pos
    rw [show ((1 : ℝ) : ℂ) = 1 by norm_num] at h1
    rw [map_one, h1, Complex.conj_ofReal]

/-! ### The negative real axis -/

theorem ne_neg_nat_of_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) (m : ℕ) : z ≠ -m := fun h => by
  rw [h, mem_slitPlane_iff] at hz
  simp only [neg_re, natCast_re, Left.neg_pos_iff, neg_im, natCast_im, neg_zero, ne_eq, not_true_eq_false, or_false] at hz
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- **On the negative real axis** the principal branch is the limit from above: `ln |Γ(x)| + iπ ⌊x⌋`. -/
theorem logGamma_ofReal_of_neg {x : ℝ} (hx : x < 0) (hint : ∀ k : ℤ, x ≠ k) :
    logGamma x = ⟨Real.log |Real.Gamma x|, π * ⌊x⌋⟩ := by
  apply Complex.ext
  · rw [re_logGamma (fun m h => hint (-m) (by exact_mod_cast h)), Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs]
  · set N := logGammaShift (x : ℂ) with hN
    have h1 : 1 ≤ x + N := by simpa using one_le_re_add_logGammaShift (x : ℂ)
    rw [logGamma, ← hN, sub_im, im_sum]
    have e1 : (stirlingLog ((x : ℂ) + N)).im = 0 := by
      rw [show (x : ℂ) + (N : ℂ) = ((x + N : ℝ) : ℂ) by push_cast; ring, stirlingLog_ofReal (by linarith), ofReal_im]
    have e2 : ∀ j ∈ range N, (Complex.log ((x : ℂ) + j)).im = if (j : ℝ) < -x then π else 0 := fun j _ => by
      rw [Complex.log_im, show (x : ℂ) + (j : ℂ) = ((x + j : ℝ) : ℂ) by push_cast; ring]
      split_ifs with h
      · exact arg_ofReal_of_neg (by linarith)
      · exact arg_ofReal_of_nonneg (by linarith)
    have hfl : ⌊x⌋ < 0 := Int.floor_lt.mpr (by simpa using hx)
    have hfil : (range N).filter (fun j : ℕ => (j : ℝ) < -x) = range (-⌊x⌋).toNat := by
      ext j
      simp only [mem_filter, mem_range]
      have hiff : (j : ℝ) < -x ↔ j < (-⌊x⌋).toNat := by
        have h3 : ⌊x⌋ < -(j : ℤ) ↔ x < ((-(j : ℤ) : ℤ) : ℝ) := Int.floor_lt
        constructor
        · intro h
          have : ⌊x⌋ < -(j : ℤ) := h3.mpr (by push_cast; linarith)
          omega
        · intro h
          have : ⌊x⌋ < -(j : ℤ) := by omega
          have := h3.mp this
          push_cast at this
          linarith
      refine ⟨fun h => hiff.mp h.2, fun h => ⟨?_, hiff.mpr h⟩⟩
      have : (j : ℝ) < N := by linarith [hiff.mpr h]
      exact_mod_cast this
    have hc : (((-⌊x⌋).toNat : ℕ) : ℝ) = -(⌊x⌋ : ℝ) := by
      have : (((-⌊x⌋).toNat : ℕ) : ℤ) = -⌊x⌋ := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [e1, sum_congr rfl e2, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, hfil, card_range, hc]
    simp only
    ring

/-! ### The branch of a product -/

theorem arg_eq_arctan {z : ℂ} (h : 0 < z.re) : arg z = Real.arctan (z.im / z.re) := by
  have habs := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h))
  rw [← Complex.tan_arg, Real.arctan_tan habs.1 habs.2]

theorem ne_zero_of_re_pos {z : ℂ} (h : 0 < z.re) : z ≠ 0 := fun h0 => by rw [h0] at h; simp at h

/-- **The count of quarter turns**: `P (−i)^m` is in the right half plane and `θ = m π/2 + arg (P (−i)^m)`; so `θ` is the argument of
`P` on the branch that the count fixes. -/
def ArgTrack (m : ℕ) (θ : ℝ) (P : ℂ) : Prop := 0 < (P * (-I) ^ m).re ∧ θ = m * (π / 2) + arg (P * (-I) ^ m)

theorem argTrack_one : ArgTrack 0 0 1 := by simp [ArgTrack]

theorem arg_mem_of_quadrant {w : ℂ} (h1 : 0 < w.re) (h2 : 0 ≤ w.im) : 0 ≤ arg w ∧ arg w < π / 2 :=
  ⟨Complex.arg_nonneg_iff.mpr h2, (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1))).2⟩

/-- A factor of the closed first quadrant that leaves the product in the same half plane. -/
theorem ArgTrack.step_same {m : ℕ} {θ : ℝ} {P : ℂ} (h : ArgTrack m θ P) {w : ℂ} (h1 : 0 < w.re) (h2 : 0 ≤ w.im)
    (hre : 0 < (P * w * (-I) ^ m).re) : ArgTrack m (θ + arg w) (P * w) := by
  obtain ⟨hQ, hθ⟩ := h
  have hα := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hQ))
  obtain ⟨hβ0, hβ1⟩ := arg_mem_of_quadrant h1 h2
  have e : P * w * (-I) ^ m = P * (-I) ^ m * w := by ring
  refine ⟨hre, ?_⟩
  rw [e, Complex.arg_mul (ne_zero_of_re_pos hQ) (ne_zero_of_re_pos h1) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hθ]
  ring

/-- A factor of the closed first quadrant that takes the product into the next half plane. -/
theorem ArgTrack.step_turn {m : ℕ} {θ : ℝ} {P : ℂ} (h : ArgTrack m θ P) {w : ℂ} (h1 : 0 < w.re) (h2 : 0 ≤ w.im)
    (hre : 0 < (P * w * (-I) ^ (m + 1)).re) : ArgTrack (m + 1) (θ + arg w) (P * w) := by
  obtain ⟨hQ, hθ⟩ := h
  have hα := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hQ))
  obtain ⟨hβ0, hβ1⟩ := arg_mem_of_quadrant h1 h2
  have e : P * w * (-I) ^ (m + 1) = P * (-I) ^ m * w * (-I) := by ring
  have hQw : arg (P * (-I) ^ m * w) = arg (P * (-I) ^ m) + arg w :=
    Complex.arg_mul (ne_zero_of_re_pos hQ) (ne_zero_of_re_pos h1) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine ⟨hre, ?_⟩
  rw [e, Complex.arg_mul (mul_ne_zero (ne_zero_of_re_pos hQ) (ne_zero_of_re_pos h1)) (by simp)
    (by rw [hQw, Complex.arg_neg_I]; constructor <;> linarith [Real.pi_pos]), hQw, Complex.arg_neg_I, hθ]
  push_cast
  ring

theorem ArgTrack.eq_arctan {m : ℕ} {θ : ℝ} {P : ℂ} (h : ArgTrack m θ P) :
    θ = m * (π / 2) + Real.arctan ((P * (-I) ^ m).im / (P * (-I) ^ m).re) := by
  rw [h.2, arg_eq_arctan h.1]

/-- **Without the reflection**: the parts of `logGamma u` from Stirling's logarithm at `u + δ`, the modulus of the rising product
`P` and the count of its quarter turns. -/
theorem logGamma_direct {u : ℂ} (hu : 0 < u.re) (δ : ℕ) {m : ℕ}
    (h : ArgTrack m (∑ j ∈ range δ, arg (u + j)) (∏ j ∈ range δ, (u + j))) :
    (logGamma u).re = (stirlingLog (u + δ)).re - Real.log (Complex.normSq (∏ j ∈ range δ, (u + j))) / 2 ∧
    (logGamma u).im = (stirlingLog (u + δ)).im - (m * (π / 2) + Real.arctan (((∏ j ∈ range δ, (u + j)) * (-I) ^ m).im
      / ((∏ j ∈ range δ, (u + j)) * (-I) ^ m).re)) := by
  have hne : ∀ j ∈ range δ, u + (j : ℂ) ≠ 0 := fun j _ => ne_zero_of_re_pos (by
    simp only [add_re, natCast_re]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  rw [logGamma_sub_sum (mem_slitPlane_of_re_pos hu) δ, sub_re, sub_im, re_sum, im_sum]
  constructor
  · congr 1
    have e : ∀ j ∈ range δ, (Complex.log (u + j)).re = Real.log ‖u + (j : ℂ)‖ := fun j _ => Complex.log_re _
    rw [sum_congr rfl e, ← Real.log_prod (fun j hj => norm_ne_zero_iff.mpr (hne j hj)), ← norm_prod,
      Complex.norm_def, Real.log_sqrt (Complex.normSq_nonneg _)]
  · congr 1
    have e : ∀ j ∈ range δ, (Complex.log (u + j)).im = arg (u + (j : ℂ)) := fun j _ => Complex.log_im _
    rw [sum_congr rfl e]
    exact h.eq_arctan

/-! ### The reflection formula -/

/-- The logarithm of `sin (πz)` that is continuous in the upper half plane and real at `z = 1/2`. -/
noncomputable def logSinPi (z : ℂ) : ℂ :=
  -(π * I * z) + π / 2 * I - (Real.log 2 : ℂ) + Complex.log (1 - cexp (2 * π * I * z))

theorem norm_exp_two_pi (z : ℂ) : ‖cexp (2 * π * I * z)‖ = Real.exp (-(2 * π * z.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero, I_re, mul_im, zero_mul, add_zero, I_im, mul_one,
    zero_sub]

theorem re_one_sub_exp_pos {z : ℂ} (hz : 0 < z.im) : 0 < (1 - cexp (2 * π * I * z)).re := by
  have h1 := Complex.re_le_norm (cexp (2 * π * I * z))
  rw [norm_exp_two_pi] at h1
  have h2 : Real.exp (-(2 * π * z.im)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])
  simp only [sub_re, one_re]
  linarith

theorem one_sub_exp_mem_slitPlane {z : ℂ} (hz : 0 < z.im) : 1 - cexp (2 * π * I * z) ∈ slitPlane :=
  mem_slitPlane_of_re_pos (re_one_sub_exp_pos hz)

theorem exp_logSinPi {z : ℂ} (h : 1 - cexp (2 * π * I * z) ≠ 0) : cexp (logSinPi z) = Complex.sin (π * z) := by
  have hA : cexp (π * I * z) ≠ 0 := Complex.exp_ne_zero _
  have e1 : cexp (2 * π * I * z) = cexp (π * I * z) * cexp (π * I * z) := by rw [← Complex.exp_add]; congr 1; ring
  have e2 : cexp (π / 2 * I) = I := by
    rw [show (π : ℂ) / 2 * I = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have e3 : cexp (Real.log 2 : ℂ) = 2 := by rw [← Complex.ofReal_exp, Real.exp_log two_pos]; norm_num
  rw [logSinPi, Complex.exp_add, Complex.exp_sub, Complex.exp_add, Complex.exp_log h, Complex.exp_neg, e2, e3, Complex.sin,
    show -(π * z) * I = -(π * I * z) by ring, show π * z * I = π * I * z by ring, Complex.exp_neg, e1]
  field_simp

/-- **The reflection formula for the principal branch** in the upper half plane. -/
theorem logGamma_reflect {z : ℂ} (hz : 0 < z.im) : logGamma z + logGamma (1 - z) = (Real.log π : ℂ) - logSinPi z := by
  set S : Set ℂ := {w : ℂ | 0 < w.im} ∪ {1 / 2} with hS
  have hU : IsPreconnected {w : ℂ | 0 < w.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have hSc : IsPreconnected S := by
    refine hU.subset_closure Set.subset_union_left ?_
    rw [Complex.closure_setOfPred_lt_im]
    rintro w (hw | hw)
    · exact le_of_lt (show 0 < w.im from hw)
    · rw [Set.mem_singleton_iff.mp hw]; simp
  have hmem : ∀ w ∈ S, w ∈ slitPlane ∧ 1 - w ∈ slitPlane ∧ 1 - cexp (2 * π * I * w) ∈ slitPlane := by
    rintro w (hw | hw)
    · exact ⟨mem_slitPlane_iff.mpr (Or.inr (ne_of_gt hw)), mem_slitPlane_iff.mpr (Or.inr (by simp; exact ne_of_gt hw)),
        one_sub_exp_mem_slitPlane hw⟩
    · rw [Set.mem_singleton_iff.mp hw]
      refine ⟨mem_slitPlane_of_re_pos (by norm_num), mem_slitPlane_of_re_pos (by norm_num), ?_⟩
      rw [show (2 : ℂ) * π * I * (1 / 2) = π * I by ring, Complex.exp_pi_mul_I]
      exact mem_slitPlane_of_re_pos (by norm_num)
  refine eq_of_exp_eq (f := fun w => logGamma w + logGamma (1 - w)) (g := fun w => (Real.log π : ℂ) - logSinPi w) hSc
    (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_) (z₀ := 1 / 2) (Or.inr rfl) ?_ (Or.inl hz)
  · obtain ⟨h1, h2, -⟩ := hmem w hw
    have c1 : ContinuousAt logGamma w := continuousOn_logGamma.continuousAt (isOpen_slitPlane.mem_nhds h1)
    have c2 : ContinuousAt logGamma (1 - w) := continuousOn_logGamma.continuousAt (isOpen_slitPlane.mem_nhds h2)
    have c3 : ContinuousAt (fun w : ℂ => logGamma (1 - w)) w :=
      ContinuousAt.comp (f := fun w : ℂ => 1 - w) c2 (by fun_prop)
    exact (c1.add c3).continuousWithinAt
  · obtain ⟨-, -, h3⟩ := hmem w hw
    unfold logSinPi
    have c : ContinuousAt (fun w : ℂ => Complex.log (1 - cexp (2 * π * I * w))) w :=
      ContinuousAt.clog (by fun_prop) h3
    exact (ContinuousAt.sub continuousAt_const (ContinuousAt.add (by fun_prop) c)).continuousWithinAt
  · obtain ⟨h1, h2, h3⟩ := hmem w hw
    have hs : Complex.sin (π * w) ≠ 0 := by
      rw [← exp_logSinPi (slitPlane_ne_zero h3)]; exact Complex.exp_ne_zero _
    rw [Complex.exp_add, exp_logGamma (ne_neg_nat_of_mem_slitPlane h1), exp_logGamma (ne_neg_nat_of_mem_slitPlane h2),
      Complex.Gamma_mul_Gamma_one_sub, Complex.exp_sub, exp_logSinPi (slitPlane_ne_zero h3), ← Complex.ofReal_exp,
      Real.exp_log Real.pi_pos]
  · have h1 := logGamma_ofReal (x := 1 / 2) (by norm_num)
    rw [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num] at h1
    have h2 : (1 : ℂ) - 1 / 2 = 1 / 2 := by norm_num
    have h3 : logSinPi (1 / 2) = 0 := by
      rw [logSinPi, show (2 : ℂ) * π * I * (1 / 2) = π * I by ring, Complex.exp_pi_mul_I,
        show (1 : ℂ) - -1 = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num)]
      ring
    rw [h2, h1, h3, Real.Gamma_one_half_eq, Real.log_sqrt Real.pi_pos.le]
    push_cast
    ring

/-- The real part of `logSinPi`: `ln |sin (πz)|`. -/
theorem re_logSinPi {z : ℂ} (hz : 0 < z.im) : (logSinPi z).re = Real.log ‖Complex.sin (π * z)‖ := by
  rw [← exp_logSinPi (slitPlane_ne_zero (one_sub_exp_mem_slitPlane hz)), Complex.norm_exp, Real.log_exp]

/-- `sin (π (d + ib))` by its parts. -/
noncomputable def sinPiParts (d b : ℝ) : ℂ := ⟨Real.sin (π * d) * Real.cosh (π * b), Real.cos (π * d) * Real.sinh (π * b)⟩

theorem sin_pi_eq_parts (d b : ℝ) : Complex.sin (π * ((d : ℂ) + b * I)) = sinPiParts d b := by
  have := sin_pi_mul_eq 0 d b
  simpa [sinPiParts] using this

/-- **The imaginary part of `logSinPi`** at `k + d + ib`, `|d| ≤ 1/2`: the principal argument of `sin (π (d + ib))`, less `πk`. -/
theorem im_logSinPi {k : ℤ} {d b : ℝ} (hb : 0 < b) (hd : |d| ≤ 1 / 2) :
    (logSinPi ((k : ℂ) + d + b * I)).im = -(π * k) + arg (sinPiParts d b) := by
  set w : ℂ := (d : ℂ) + b * I with hw
  have hwim : 0 < w.im := by simp [hw, hb]
  have hper : cexp (2 * π * I * ((k : ℂ) + d + b * I)) = cexp (2 * π * I * w) := by
    rw [show (2 : ℂ) * π * I * ((k : ℂ) + d + b * I) = 2 * π * I * w + k * (2 * π * I) by rw [hw]; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have e1 : logSinPi ((k : ℂ) + d + b * I) = logSinPi w - π * I * k := by
    rw [logSinPi, logSinPi, hper, hw]; ring
  have hq := one_sub_exp_mem_slitPlane hwim
  have hφ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (re_one_sub_exp_pos hwim)))
  have hT : (logSinPi w).im = -(π * d) + π / 2 + arg (1 - cexp (2 * π * I * w)) := by
    rw [logSinPi, hw]
    simp only [add_im, sub_im, neg_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_re, add_re, Complex.log_im, div_ofNat_im,
      div_ofNat_re]
    ring
  have hexp : cexp (logSinPi w) = sinPiParts d b :=
    (exp_logSinPi (slitPlane_ne_zero hq)).trans (by rw [hw]; exact sin_pi_eq_parts d b)
  have hsim : 0 ≤ (sinPiParts d b).im := by
    have hdl := abs_le.mp hd
    have hc : 0 ≤ Real.cos (π * d) := Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    exact mul_nonneg hc (Real.sinh_nonneg_iff.mpr (by positivity))
  have harg0 : 0 ≤ arg (sinPiParts d b) := Complex.arg_nonneg_iff.mpr hsim
  have hdl := abs_le.mp hd
  have hTl : -π < (logSinPi w).im := by rw [hT]; nlinarith [Real.pi_pos]
  have hTeq : arg (sinPiParts d b) = (logSinPi w).im := by
    by_cases hle : (logSinPi w).im ≤ π
    · rw [← hexp, ← Complex.log_im, Complex.log_exp hTl hle]
    · exfalso
      push Not at hle
      have h2 : cexp (logSinPi w - 2 * π * I) = sinPiParts d b := by
        rw [Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, hexp]
      have him : (logSinPi w - 2 * π * I).im = (logSinPi w).im - 2 * π := by simp
      have h3 : arg (sinPiParts d b) = (logSinPi w).im - 2 * π := by
        rw [← h2, ← Complex.log_im, Complex.log_exp (by rw [him]; linarith) (by rw [him, hT]; nlinarith [Real.pi_pos]), him]
      rw [hT] at h3
      nlinarith [Real.pi_pos]
  rw [e1, sub_im, hTeq]
  simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, intCast_re, intCast_im, mul_re, sub_zero]
  ring

/-- The argument of `−R + iI` for `R + iI` in the closed first quadrant. -/
theorem arg_neg_re_mk {R I' : ℝ} (hR : 0 ≤ R) (hI : 0 ≤ I') (h0 : 0 < R ∨ 0 < I') :
    arg (⟨-R, I'⟩ : ℂ) = π - arg (⟨R, I'⟩ : ℂ) := by
  rcases hI.lt_or_eq with hI | hI
  · have e : (⟨-R, I'⟩ : ℂ) = -(starRingEnd ℂ) ⟨R, I'⟩ := by apply Complex.ext <;> simp
    have hne : arg (⟨R, I'⟩ : ℂ) ≠ π := fun h => by
      have := Complex.arg_eq_pi_iff.mp h
      simp at this
      linarith [this.1]
    rw [e, Complex.arg_neg_eq_arg_add_pi_of_im_neg (by simpa using hI), Complex.arg_conj, ite_eq_right hne]
    ring
  · subst hI
    have hRp : 0 < R := h0.resolve_right (lt_irrefl _)
    rw [show (⟨-R, 0⟩ : ℂ) = ((-R : ℝ) : ℂ) from rfl, show (⟨R, 0⟩ : ℂ) = ((R : ℝ) : ℂ) from rfl,
      arg_ofReal_of_neg (by linarith), arg_ofReal_of_nonneg hRp.le, sub_zero]

/-- The argument in the closed first quadrant by the arctangent of `Re/Im`. -/
theorem arg_mk_of_im_pos {R I' : ℝ} (hR : 0 ≤ R) (hI : 0 < I') : arg (⟨R, I'⟩ : ℂ) = π / 2 - Real.arctan (R / I') := by
  have e : (⟨R, I'⟩ : ℂ) = I * ⟨I', -R⟩ := by apply Complex.ext <;> simp
  have h1 : arg (⟨I', -R⟩ : ℂ) = -Real.arctan (R / I') := by
    rw [arg_eq_arctan (z := ⟨I', -R⟩) hI, neg_div, Real.arctan_neg]
  have hat0 : 0 ≤ Real.arctan (R / I') := Real.arctan_nonneg.mpr (by positivity)
  have hat1 := Real.arctan_lt_pi_div_two (R / I')
  rw [e, Complex.arg_mul (by simp) (ne_zero_of_re_pos (z := ⟨I', -R⟩) hI)
    (by rw [Complex.arg_I, h1]; constructor <;> linarith [Real.pi_pos]), Complex.arg_I, h1]
  ring

/-- **The parts of the reflection formula**: for `a = k + d`, `|d| ≤ 1/2`, `b > 0` and `s = sin (π (|d| + ib))`,
`Re logGamma (a + ib) = ln π − ½ ln |s|² − Re logGamma (1 − a + ib)` and
`Im logGamma (a + ib) = πk − arg (sin (π (d + ib))) + Im logGamma (1 − a + ib)`, the argument being `arg s` or `π − arg s`. -/
theorem logGamma_reflect_parts {a b d : ℝ} {k : ℤ} (hb : 0 < b) (ha : a = k + d) (hd : |d| ≤ 1 / 2) {neg : Bool}
    (hneg : if neg then d ≤ 0 else 0 ≤ d) :
    (logGamma ⟨a, b⟩).re = Real.log π - Real.log (Complex.normSq (sinPiParts |d| b)) / 2 - (logGamma ⟨1 - a, b⟩).re ∧
    (logGamma ⟨a, b⟩).im = π * k - (if neg then π - arg (sinPiParts |d| b) else arg (sinPiParts |d| b))
      + (logGamma ⟨1 - a, b⟩).im := by
  set z : ℂ := ⟨a, b⟩ with hz
  set u : ℂ := ⟨1 - a, b⟩ with hu
  have hzim : 0 < z.im := hb
  have hzk : z = (k : ℂ) + d + b * I := by apply Complex.ext <;> simp [hz, ha]
  have h1z : 1 - z = (starRingEnd ℂ) u := by apply Complex.ext <;> simp [hz, hu]
  have hus : u ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (ne_of_gt hb))
  have hrefl := logGamma_reflect hzim
  rw [h1z, logGamma_conj hus] at hrefl
  have hLG : logGamma z = (Real.log π : ℂ) - logSinPi z - (starRingEnd ℂ) (logGamma u) := by linear_combination hrefl
  have hdl := abs_le.mp hd
  have hcos : 0 ≤ Real.cos (π * d) := Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hsinh : 0 < Real.sinh (π * b) := Real.sinh_pos_iff.mpr (by positivity)
  have hsin : 0 ≤ Real.sin (π * |d|) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos, abs_nonneg d])
  -- the parts of `sin (π (|d| + ib))`
  have hcosabs : Real.cos (π * |d|) = Real.cos (π * d) := by
    rcases le_total 0 d with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
  constructor
  · rw [hLG, sub_re, sub_re, ofReal_re, conj_re, re_logSinPi hzim, hzk, sin_pi_mul_eq, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    have hn : Complex.normSq (sinPiParts |d| b)
        = Complex.normSq (⟨Real.sin (π * d) * Real.cosh (π * b), Real.cos (π * d) * Real.sinh (π * b)⟩ : ℂ) := by
      rw [sinPiParts, Complex.normSq_mk, Complex.normSq_mk, hcosabs]
      rcases le_total 0 d with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, mul_neg, Real.sin_neg]; ring
    rw [hn, Complex.norm_def, Real.log_sqrt (Complex.normSq_nonneg _)]
  · rw [hLG, sub_im, sub_im, ofReal_im, conj_im, hzk, im_logSinPi hb hd]
    have harg : arg (sinPiParts d b) = if neg then π - arg (sinPiParts |d| b) else arg (sinPiParts |d| b) := by
      cases neg
      · simp only [Bool.false_eq_true, ↓reduceIte] at hneg ⊢
        rw [abs_of_nonneg hneg]
      · simp only [↓reduceIte] at hneg ⊢
        have e : sinPiParts d b = ⟨-(Real.sin (π * |d|) * Real.cosh (π * b)), Real.cos (π * |d|) * Real.sinh (π * b)⟩ := by
          rw [sinPiParts, hcosabs, abs_of_nonpos hneg, mul_neg, Real.sin_neg, neg_mul, neg_neg]
        rw [e, sinPiParts]
        refine arg_neg_re_mk (mul_nonneg hsin (Real.cosh_pos _).le) (by rw [hcosabs]; exact mul_nonneg hcos hsinh.le) ?_
        by_cases hc0 : Real.cos (π * d) = 0
        · left
          have hs1 : Real.sin (π * |d|) ^ 2 = 1 := by
            have := Real.sin_sq_add_cos_sq (π * |d|)
            rw [hcosabs, hc0] at this
            linarith
          have : Real.sin (π * |d|) ≠ 0 := fun h => by rw [h] at hs1; norm_num at hs1
          exact mul_pos (lt_of_le_of_ne hsin (Ne.symm this)) (Real.cosh_pos _)
        · right
          rw [hcosabs]
          exact mul_pos (lt_of_le_of_ne hcos (Ne.symm hc0)) hsinh
    rw [harg]
    ring

/-! ### The real part at `1 + ib` and `2 + ib` -/

/-- `|Γ(1 + ib)|² = πb / sinh (πb)`. -/
theorem norm_sq_gamma_one_add {b : ℝ} (hb : b ≠ 0) : ‖Gamma (1 + b * I)‖ ^ 2 = π * b / Real.sinh (π * b) := by
  have hbI : (b : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hb) I_ne_zero
  have h1 : Gamma (1 + b * I) = b * I * Gamma (b * I) := by rw [add_comm, Complex.Gamma_add_one _ hbI]
  have h2 := Complex.Gamma_mul_Gamma_one_sub ((b : ℂ) * I)
  have h3 : Gamma (1 - b * I) = (starRingEnd ℂ) (Gamma (1 + b * I)) := by
    rw [← Complex.Gamma_conj]; congr 1; apply Complex.ext <;> simp
  have h4 : Complex.sin (π * (b * I)) = Real.sinh (π * b) * I := by
    rw [show (π : ℂ) * (b * I) = ((π * b : ℝ) : ℂ) * I by push_cast; ring, Complex.sin_mul_I, ← Complex.ofReal_sinh]
  have hsh : (Real.sinh (π * b) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hb))
  have h5 : Gamma (1 + b * I) * (starRingEnd ℂ) (Gamma (1 + b * I)) = ((π * b / Real.sinh (π * b) : ℝ) : ℂ) := by
    rw [← h3, h1, mul_assoc, h2, h4]
    push_cast
    field_simp
  rw [Complex.mul_conj'] at h5
  exact_mod_cast h5

theorem re_logGamma_one_add {b : ℝ} (hb : 0 < b) :
    (logGamma (1 + b * I)).re = -(Real.log (Real.sinh (π * b) / (π * b)) / 2) := by
  have hs : (1 : ℂ) + b * I ∈ slitPlane := mem_slitPlane_of_re_pos (by simp)
  have hg : Gamma (1 + b * I) ≠ 0 := by
    rw [← exp_logGamma (ne_neg_nat_of_mem_slitPlane hs)]; exact Complex.exp_ne_zero _
  have hsh : 0 < Real.sinh (π * b) := Real.sinh_pos_iff.mpr (by positivity)
  have h2 : Real.log (‖Gamma (1 + b * I)‖ ^ 2) = 2 * Real.log ‖Gamma (1 + b * I)‖ := by
    rw [Real.log_pow]; norm_num
  rw [re_logGamma (ne_neg_nat_of_mem_slitPlane hs)]
  rw [norm_sq_gamma_one_add hb.ne', Real.log_div (by positivity) hsh.ne'] at h2
  rw [Real.log_div hsh.ne' (by positivity)]
  linarith

theorem re_logGamma_two_add {b : ℝ} :
    (logGamma (2 + b * I)).re = (logGamma (1 + b * I)).re + Real.log (1 + b ^ 2) / 2 := by
  have hs : (1 : ℂ) + b * I ∈ slitPlane := mem_slitPlane_of_re_pos (by simp)
  have hs2 : (2 : ℂ) + b * I ∈ slitPlane := mem_slitPlane_of_re_pos (by simp)
  rw [logGamma_eq_stirlingLog hs2, show (2 : ℂ) + b * I = (1 + b * I) + 1 by ring, stirlingLog_add_one hs,
    ← logGamma_eq_stirlingLog hs, add_re, Complex.log_re, Complex.norm_def, Real.log_sqrt (Complex.normSq_nonneg _)]
  have e : Complex.normSq (1 + b * I) = 1 + b ^ 2 := by simp [Complex.normSq_apply]; ring
  rw [e]

/-- `sinh x` within `x⁵/100` of `x + x³/6` on `[0, 1]`. -/
theorem abs_sinh_sub_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : |Real.sinh x - (x + x ^ 3 / 6)| ≤ x ^ 5 / 100 := by
  have e1 := Real.exp_bound (x := x) (by rw [abs_of_nonneg h0]; exact h1) (n := 5) (by norm_num)
  have e2 := Real.exp_bound (x := -x) (by rw [abs_neg, abs_of_nonneg h0]; exact h1) (n := 5) (by norm_num)
  simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial, abs_neg, abs_of_nonneg h0] at e1 e2
  norm_num at e1 e2
  rw [abs_le] at e1 e2 ⊢
  rw [Real.sinh_eq]
  constructor <;> nlinarith [e1.1, e1.2, e2.1, e2.2]

/-- `ln (sinh x / x)` is `x²/6` up to the relative error `x²`, for `0 < x ≤ 1`. -/
theorem log_sinh_div_bounds {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    x ^ 2 / 6 * (1 - x ^ 2) ≤ Real.log (Real.sinh x / x) ∧ Real.log (Real.sinh x / x) ≤ x ^ 2 / 6 * (1 + x ^ 2) := by
  have hs := abs_le.mp (abs_sinh_sub_le h0.le h1)
  set t := Real.sinh x / x - 1 with ht
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have htl : x ^ 2 / 6 - x ^ 4 / 100 ≤ t := by
    rw [ht, le_sub_iff_add_le, le_div_iff₀ h0]; nlinarith [hs.1]
  have htu : t ≤ x ^ 2 / 6 + x ^ 4 / 100 := by
    rw [ht, sub_le_iff_le_add, div_le_iff₀ h0]; nlinarith [hs.2]
  have ht0 : 0 ≤ t := by nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
  have e : Real.sinh x / x = 1 + t := by rw [ht]; ring
  rw [e]
  have hup : Real.log (1 + t) ≤ t := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + t)
    linarith
  have hlo : t - t ^ 2 ≤ Real.log (1 + t) := by
    have := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + t)
    have h2 : t - t ^ 2 ≤ 1 - (1 + t)⁻¹ := by
      rw [show 1 - (1 + t)⁻¹ = t / (1 + t) by field_simp; ring, le_div_iff₀ (by linarith)]
      nlinarith [mul_nonneg ht0 (sq_nonneg t)]
    linarith
  have hx4 : x ^ 4 = x ^ 2 * x ^ 2 := by ring
  have hx20 : 0 ≤ x ^ 2 := sq_nonneg x
  constructor
  · have ht2 : t ^ 2 ≤ (x ^ 2 / 6 + x ^ 4 / 100) ^ 2 := pow_le_pow_left₀ ht0 htu 2
    have h3 : (x ^ 2 / 6 + x ^ 4 / 100) ^ 2 ≤ x ^ 4 * (1 / 6 + 1 / 100) ^ 2 := by
      have : x ^ 2 / 6 + x ^ 4 / 100 ≤ x ^ 2 * (1 / 6 + 1 / 100) := by nlinarith
      calc (x ^ 2 / 6 + x ^ 4 / 100) ^ 2 ≤ (x ^ 2 * (1 / 6 + 1 / 100)) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
        _ = x ^ 4 * (1 / 6 + 1 / 100) ^ 2 := by ring
    nlinarith [mul_nonneg hx20 hx20]
  · nlinarith [mul_nonneg hx20 hx20]

/-- **`Re logGamma (1 + ib)`** is `−(πb)²/12` up to the relative error `(πb)²`, for `0 < πb ≤ 1`. -/
theorem re_logGamma_one_bounds {b : ℝ} (hb : 0 < b) (h1 : π * b ≤ 1) :
    -((π * b) ^ 2 / 12 * (1 + (π * b) ^ 2)) ≤ (logGamma ⟨1, b⟩).re ∧
      (logGamma ⟨1, b⟩).re ≤ -((π * b) ^ 2 / 12 * (1 - (π * b) ^ 2)) := by
  have e : (⟨1, b⟩ : ℂ) = 1 + b * I := by apply Complex.ext <;> simp
  obtain ⟨l1, l2⟩ := log_sinh_div_bounds (x := π * b) (by positivity) h1
  rw [e, re_logGamma_one_add hb]
  constructor <;> linarith

/-- `b² − b⁴ ≤ ln (1 + b²) ≤ b²`. -/
theorem log_one_add_sq_bounds (b : ℝ) : b ^ 2 - b ^ 4 ≤ Real.log (1 + b ^ 2) ∧ Real.log (1 + b ^ 2) ≤ b ^ 2 := by
  have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
  constructor
  · have := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + b ^ 2)
    have h2 : b ^ 2 - b ^ 4 ≤ 1 - (1 + b ^ 2)⁻¹ := by
      rw [show 1 - (1 + b ^ 2)⁻¹ = b ^ 2 / (1 + b ^ 2) by field_simp; ring, le_div_iff₀ (by linarith)]
      nlinarith [mul_nonneg hb2 (mul_nonneg hb2 hb2)]
    linarith
  · have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + b ^ 2)
    linarith

/-- **`Re logGamma (2 + ib) = Re logGamma (1 + ib) + ½ ln (1 + b²)`.** -/
theorem re_logGamma_two_eq (b : ℝ) : (logGamma ⟨2, b⟩).re = (logGamma ⟨1, b⟩).re + Real.log (1 + b ^ 2) / 2 := by
  have e : (⟨2, b⟩ : ℂ) = 2 + b * I := by apply Complex.ext <;> simp
  have e1 : (⟨1, b⟩ : ℂ) = 1 + b * I := by apply Complex.ext <;> simp
  rw [e, e1, re_logGamma_two_add]

end Azurite.CGamma
