/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22QuarterB
public import Azurite.Texts.DLMF.Chapter10.Section26
public import Azurite.Texts.DLMF.Chapter10.Section28
public import Azurite.Texts.DLMF.Chapter10.Section34

@[expose] public section

/-!
# DLMF §10.42: Zeros of the modified Bessel functions

The section has no numbered equations. Formalized:
* the zeros of `I_ν`, `K_ν` correspond to those of `J_ν`, `H^{(1)}_ν` (`dlmf_10_42_I`, `dlmf_10_42_K`, from 10.27.6, 10.27.8);
* for real `ν`, `I_ν` has exactly two real zeros `±x₀` if `−2ℓ < ν < −(2ℓ − 1)` for some `ℓ ≥ 1`, and none otherwise
  (`dlmf_10_42_real_zeros`; on every branch, `dlmf_10_42_real_zeros_branch`). As in §10.21, `z = 0` is not counted: it is a
  zero of `I_n` for integers `n ≠ 0`. Proof: with `μ = −ν`, `I_ν = I_μ + (2/π) sin(μπ) K_μ` (10.27.2), which is positive if
  `sin(μπ) ≥ 0`; otherwise it runs from `−∞` to `∞`, and `I_ν/K_ν` is increasing by the Wronskian 10.28.2;
* the zeros of `K_n(nz)` are those of `H^{(1)}_n(nz)` rotated through `−½π`, and the zeros in `−½π ≤ ph z ≤ 3π/2` are the
  conjugates of those in `−3π/2 ≤ ph z ≤ ½π` (`dlmf_10_42_rotation`, `dlmf_10_42_conj`);
* for every real `ν`, `K_ν` has no zero in `|ph z| ≤ ½π` (`dlmf_10_42_K_ne_zero`).

Not formalized: the plotted positions of the zeros (Figures 10.21.2, 10.21.4, 10.21.6). The number of zeros of `K_ν` in
`|ph z| ≤ π` and the zeros for complex `ν` are only references in DLMF.
-/

open Complex Set Filter Topology ComplexConjugate
open scoped Real

namespace Azurite.DLMF

/-! ### Correspondence with `J_ν` and `H^{(1)}_ν` -/

/-- **§10.42**: the zeros of `I_ν` are those of `J_ν` rotated through `∓½π`; on the surface, and for principal values. -/
theorem dlmf_10_42_I (ν : ℂ) :
    (∀ w : ℂ, (besselIL ν w = 0 ↔ besselJL ν (w + π / 2 * I) = 0) ∧ (besselIL ν w = 0 ↔ besselJL ν (w - π / 2 * I) = 0)) ∧
    ∀ z : ℂ, z ≠ 0 → (arg z ≤ π / 2 → (besselI ν z = 0 ↔ besselJ ν (I * z) = 0)) ∧
      (-(π / 2) < arg z → (besselI ν z = 0 ↔ besselJ ν (-I * z) = 0)) := by
  refine ⟨fun w => ⟨?_, ?_⟩, fun z hz => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [(dlmf_10_27_6_L ν w).1, mul_eq_zero]; simp [Complex.exp_ne_zero]
  · rw [(dlmf_10_27_6_L ν w).2, mul_eq_zero]; simp [Complex.exp_ne_zero]
  · rw [(dlmf_10_27_6 ν hz).1 h, mul_eq_zero]; simp [Complex.exp_ne_zero]
  · rw [(dlmf_10_27_6 ν hz).2 h, mul_eq_zero]; simp [Complex.exp_ne_zero]

/-- **§10.42**: the zeros of `K_ν` are those of `H^{(1)}_ν` rotated through `−½π`. -/
theorem dlmf_10_42_K (ν : ℂ) :
    (∀ w : ℂ, besselKL ν w = 0 ↔ hankelH1L ν (w + π / 2 * I) = 0) ∧
    ∀ z : ℂ, z ≠ 0 → arg z ≤ π / 2 → (besselK ν z = 0 ↔ hankelH1 ν (I * z) = 0) := by
  have hc : (π * I / 2 : ℂ) ≠ 0 := div_ne_zero (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero) two_ne_zero
  refine ⟨fun w => ?_, fun z hz h => ?_⟩
  · rw [(dlmf_10_27_8_L ν w).1, mul_eq_zero, mul_eq_zero]; simp only [hc, Complex.exp_ne_zero, false_or]
  · rw [(dlmf_10_27_8 ν hz).1 h, mul_eq_zero, mul_eq_zero]; simp only [hc, Complex.exp_ne_zero, false_or]

/-- **§10.42**: with `z = e^w`, `−3π/2 < ph z ≤ ½π`, `K_n(nz) = 0` if and only if the principal value `H^{(1)}_n(niz) = 0`
(any `ν`, any scale `r > 0`). -/
theorem dlmf_10_42_rotation (ν : ℂ) {r : ℝ} (hr : 0 < r) {w : ℂ} (h1 : -(3 * π / 2) < w.im) (h2 : w.im ≤ π / 2) :
    besselKL ν (Real.log r + w) = 0 ↔ hankelH1 ν (r * (I * cexp w)) = 0 := by
  have him : (Real.log r + w + π / 2 * I : ℂ).im = w.im + π / 2 := by
    rw [add_im, add_im, ofReal_im, show (π / 2 * I : ℂ) = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, im_ofReal_mul, I_im]; ring
  have he : cexp (Real.log r + w + π / 2 * I) = r * (I * cexp w) := by
    rw [Complex.exp_add, Complex.exp_add, exp_pi_div_two_mul_I, ← ofReal_exp, Real.exp_log hr]; ring
  have hl : log (r * (I * cexp w)) = Real.log r + w + π / 2 * I := by
    rw [← he, Complex.log_exp (by rw [him]; linarith) (by rw [him]; linarith)]
  rw [(dlmf_10_42_K ν).1, ← hl, hankelH1L_log ν (by rw [← he]; exact Complex.exp_ne_zero _)]

/-- **§10.42**: for real `ν` the zeros of `K_ν` in `−½π ≤ ph z ≤ 3π/2` are the conjugates of those in `−3π/2 ≤ ph z ≤ ½π`. -/
theorem dlmf_10_42_conj (ν : ℝ) :
    {w : ℂ | besselKL ν w = 0 ∧ -(π / 2) ≤ w.im ∧ w.im ≤ 3 * π / 2} =
      conj '' {w : ℂ | besselKL ν w = 0 ∧ -(3 * π / 2) ≤ w.im ∧ w.im ≤ π / 2} := by
  have h : ∀ w : ℂ, besselKL ν (conj w) = 0 ↔ besselKL ν w = 0 := fun w => by
    rw [besselKL_conj, conj_ofReal, map_eq_zero]
  ext w
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨conj w, ⟨(h w).2 a, by rw [conj_im]; linarith, by rw [conj_im]; linarith⟩, conj_conj w⟩
  · rintro ⟨v, ⟨a, b, c⟩, rfl⟩
    exact ⟨(h v).2 a, by rw [conj_im]; linarith, by rw [conj_im]; linarith⟩

/-! ### `K_ν` has no zeros in `|ph z| ≤ ½π` -/

/-- **§10.42**: for every real `ν`, `K_ν(z)` has no zeros in the sector `|ph z| ≤ ½π`. -/
theorem dlmf_10_42_K_ne_zero (ν : ℝ) {z : ℂ} (hz : z ≠ 0) (h : |arg z| ≤ π / 2) : besselK ν z ≠ 0 := by
  have key : ∀ y : ℂ, y ≠ 0 → |arg y| ≤ π / 2 → y.im ≤ 0 → besselKL ν (log y) ≠ 0 := fun y hy ha hi => by
    rw [besselKL_log _ hy, Ne, (dlmf_10_42_K ν).2 y hy (abs_le.1 ha).2]
    refine hankelH1_ne_zero_quad ν ⟨?_, ?_, mul_ne_zero I_ne_zero hy⟩
    · simpa using hi
    · simpa using abs_arg_le_pi_div_two_iff.1 ha
  rw [← besselKL_log _ hz]
  rcases le_total z.im 0 with hi | hi
  · exact key z hz h hi
  · have hπ : arg z ≠ π := fun e => by
      have := (abs_le.1 h).2; rw [e] at this; linarith [Real.pi_pos]
    have h2 := key (conj z) ((map_ne_zero _).2 hz) (by rwa [arg_conj, ite_eq_right hπ, abs_neg]) (by simpa using hi)
    rwa [log_conj _ hπ, besselKL_conj, conj_ofReal, map_ne_zero] at h2

/-! ### Real zeros of `I_ν` -/

/-- `I_ν/K_ν` is strictly increasing on `(0, ∞)`, for every real `ν` (10.28.2). -/
theorem besselIr_div_besselKr_strictMonoOn (ν : ℝ) :
    StrictMonoOn (fun x => besselIr ν x / besselKr ν x) (Ioi 0) := by
  refine strictMonoOn_of_deriv_Ioi (f' := fun x => 1 / x / besselKr ν x ^ 2) (fun x hx => ?_) fun x hx => by
    have := besselKr_pos ν hx; positivity
  have hxs : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane hx
  have hxr : 0 < (x : ℂ).re := by simpa using hx
  have hI := (hasDerivAt_besselIr ν hx).1
  have hK := hasDerivAt_besselKr ν hx
  have hW := (dlmf_10_28_2 ν hxs).2
  rw [wronskian, (hasDerivAt_besselI (ν : ℂ) hxr).1.deriv, (hasDerivAt_besselK (ν : ℂ) hxr).deriv,
    show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; rfl, show (ν : ℂ) - 1 = ((ν - 1 : ℝ) : ℂ) by push_cast; rfl,
    ← besselIr_eq _ hx, ← besselIr_eq _ hx, ← besselKr_eq _ hx, ← besselKr_eq _ hx, ← besselKr_eq _ hx] at hW
  have hW' : besselKr ν x * (besselIr (ν + 1) x + ν / x * besselIr ν x) -
      besselIr ν x * -(1 / 2 * (besselKr (ν - 1) x + besselKr (ν + 1) x)) = 1 / x :=
    ofReal_injective (by push_cast; exact hW)
  refine (hI.div hK (besselKr_pos ν hx).ne').congr_deriv ?_
  rw [← hW']; ring

/-- `I_{−μ} = I_μ + (2/π) sin(μπ) K_μ` on the positive axis. -/
theorem besselIr_neg_order (μ : ℝ) {x : ℝ} (hx : 0 < x) :
    besselIr (-μ) x = besselIr μ x + 2 / π * Real.sin (μ * π) * besselKr μ x := by
  have h := dlmf_10_27_2 (μ : ℂ) (ofReal_ne_zero.2 hx.ne')
  rw [show -(μ : ℂ) = ((-μ : ℝ) : ℂ) by push_cast; rfl, ← besselIr_eq _ hx, ← besselIr_eq _ hx, ← besselKr_eq _ hx] at h
  exact_mod_cast h

/-- `sin(μπ) < 0` for `2ℓ − 1 < μ < 2ℓ`, and only there (`μ > 0`). -/
theorem sin_mul_pi_neg_iff {μ : ℝ} (hμ : 0 < μ) :
    Real.sin (μ * π) < 0 ↔ ∃ ℓ : ℕ, 1 ≤ ℓ ∧ 2 * (ℓ : ℝ) - 1 < μ ∧ μ < 2 * ℓ := by
  have hπ := Real.pi_pos
  constructor
  · intro h
    refine ⟨⌊μ / 2⌋₊ + 1, by omega, ?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      push_cast at hlt
      have h1 := Nat.floor_le (show 0 ≤ μ / 2 by positivity)
      have e : Real.sin (μ * π) = Real.sin ((μ - 2 * ⌊μ / 2⌋₊) * π) := by
        rw [show (μ - 2 * (⌊μ / 2⌋₊ : ℝ)) * π = μ * π - ⌊μ / 2⌋₊ * (2 * π) by ring, Real.sin_sub_nat_mul_two_pi]
      rw [e] at h
      exact h.not_ge (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by linarith) hπ.le) (by nlinarith))
    · have := Nat.lt_floor_add_one (μ / 2)
      push_cast; linarith
  · rintro ⟨ℓ, _, h1, h2⟩
    have e : Real.sin (μ * π) = Real.sin ((μ - 2 * ℓ) * π) := by
      rw [show (μ - 2 * (ℓ : ℝ)) * π = μ * π - ℓ * (2 * π) by ring, Real.sin_sub_nat_mul_two_pi]
    rw [e]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith)

/-- Positive zeros: exactly one if `−2ℓ < ν < −(2ℓ − 1)`, `ℓ ≥ 1`; otherwise `I_ν > 0`. -/
theorem besselIr_zeros (ν : ℝ) :
    ((∃ ℓ : ℕ, 1 ≤ ℓ ∧ -(2 * (ℓ : ℝ)) < ν ∧ ν < -(2 * ℓ - 1)) →
      ∃ x₀, 0 < x₀ ∧ ∀ x, 0 < x → (besselIr ν x = 0 ↔ x = x₀)) ∧
    ((¬∃ ℓ : ℕ, 1 ≤ ℓ ∧ -(2 * (ℓ : ℝ)) < ν ∧ ν < -(2 * ℓ - 1)) → ∀ x, 0 < x → 0 < besselIr ν x) := by
  have hiff : 0 < -ν → (Real.sin (-ν * π) < 0 ↔ ∃ ℓ : ℕ, 1 ≤ ℓ ∧ -(2 * (ℓ : ℝ)) < ν ∧ ν < -(2 * ℓ - 1)) := fun h => by
    rw [sin_mul_pi_neg_iff h]
    refine exists_congr fun ℓ => and_congr_right fun _ => ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩ <;> linarith [h.1, h.2]
  have hrep : ∀ x, 0 < x → besselIr ν x = besselIr (-ν) x + 2 / π * Real.sin (-ν * π) * besselKr (-ν) x := fun x hx => by
    have := besselIr_neg_order (-ν) hx; rwa [neg_neg] at this
  have hπ := Real.pi_pos
  constructor
  · intro h
    have hμ : 0 < -ν := by
      obtain ⟨ℓ, h1, _, h2⟩ := h
      have : (1 : ℝ) ≤ ℓ := by exact_mod_cast h1
      linarith
    have hs := (hiff hμ).2 h
    set c := 2 / π * Real.sin (-ν * π) with hc
    have hc0 : c < 0 := mul_neg_of_pos_of_neg (by positivity) hs
    -- negative near `0`
    have h0 := tendsto_besselIr_zero hμ.le
    rw [ite_eq_right hμ.ne'] at h0
    obtain ⟨a, ⟨ha1, ha2⟩, ha0⟩ := (((h0.eventually (gt_mem_nhds one_pos)).and
      ((tendsto_besselKr_zero (-ν)).eventually_gt_atTop (1 / -c))).and self_mem_nhdsWithin).exists
    have ha0' : 0 < a := ha0
    have hneg : besselIr ν a < 0 := by
      rw [hrep a ha0']
      have := (div_lt_iff₀ (neg_pos.2 hc0)).1 ha2
      nlinarith
    -- positive for large `x`
    obtain ⟨b, hb1, hb2⟩ := (((tendsto_besselIr_besselKr_atTop ν).1.eventually_gt_atTop 0).and
      (eventually_gt_atTop a)).exists
    have hcont : ContinuousOn (besselIr ν) (Icc a b) := fun x hx =>
      (hasDerivAt_besselIr ν (ha0'.trans_le hx.1)).1.continuousAt.continuousWithinAt
    obtain ⟨x₀, hx₀, hz⟩ := intermediate_value_Icc hb2.le hcont ⟨hneg.le, hb1.le⟩
    have hp : 0 < x₀ := ha0'.trans_le hx₀.1
    refine ⟨x₀, hp, fun x hx => ⟨fun h => ?_, fun h => by rw [h, hz]⟩⟩
    refine (besselIr_div_besselKr_strictMonoOn ν).injOn hx hp ?_
    simp only [h, hz, zero_div]
  · intro h x hx
    rcases lt_or_ge (-1) ν with h1 | h1
    · exact besselIr_pos h1 hx
    · have hμ : 0 < -ν := by linarith
      have hs : 0 ≤ Real.sin (-ν * π) := not_lt.1 fun hlt => h ((hiff hμ).1 hlt)
      rw [hrep x hx]
      have := besselIr_pos (by linarith : -1 < -ν) hx
      have := besselKr_pos (-ν) hx
      positivity

/-- **§10.42**: on any branch and either real half-axis (`ph z = mπ`), `|z| = x` is a zero of `I_ν` if and only if `I_ν(x) = 0`. -/
theorem dlmf_10_42_real_zeros_branch (ν : ℝ) {x : ℝ} (hx : 0 < x) (m : ℤ) :
    besselIL ν (Real.log x + m * π * I) = 0 ↔ besselIr ν x = 0 := by
  rw [besselIL_shift, mul_eq_zero, besselIL_log_ofReal _ hx, ← besselIr_eq ν hx]
  simp [Complex.exp_ne_zero]

theorem besselI_ofReal_eq_zero_iff (ν : ℝ) {x : ℝ} (hx : x ≠ 0) : besselI ν x = 0 ↔ besselIr ν |x| = 0 := by
  rcases hx.lt_or_gt with h | h
  · have h' : 0 < -x := by linarith
    have e : log (x : ℂ) = Real.log (-x) + ((1 : ℤ) : ℂ) * π * I := by
      have him : (Real.log (-x) + ((1 : ℤ) : ℂ) * π * I : ℂ).im = π := by simp
      have he : cexp (Real.log (-x) + ((1 : ℤ) : ℂ) * π * I) = x := by
        rw [Complex.exp_add, ← ofReal_exp, Real.exp_log h', Int.cast_one, one_mul, exp_pi_mul_I]; push_cast; ring
      rw [← he, Complex.log_exp (by rw [him]; linarith [Real.pi_pos]) him.le]
    rw [← besselIL_log _ (ofReal_ne_zero.2 hx), e, dlmf_10_42_real_zeros_branch ν h', abs_of_neg h]
  · rw [abs_of_pos h, ← besselIr_eq ν h, ofReal_eq_zero]

/-- **§10.42**: for real `ν`, all zeros of `I_ν(z)` (`z ≠ 0`) are complex, unless `−2ℓ < ν < −(2ℓ − 1)` for some positive
integer `ℓ`, in which event `I_ν(z)` has two real zeros `±x₀`. -/
theorem dlmf_10_42_real_zeros (ν : ℝ) :
    ((∃ ℓ : ℕ, 1 ≤ ℓ ∧ -(2 * (ℓ : ℝ)) < ν ∧ ν < -(2 * ℓ - 1)) →
      ∃ x₀ : ℝ, 0 < x₀ ∧ {z : ℂ | z ≠ 0 ∧ z.im = 0 ∧ besselI ν z = 0} = {(x₀ : ℂ), -(x₀ : ℂ)}) ∧
    ((¬∃ ℓ : ℕ, 1 ≤ ℓ ∧ -(2 * (ℓ : ℝ)) < ν ∧ ν < -(2 * ℓ - 1)) →
      ∀ z : ℂ, z ≠ 0 → besselI ν z = 0 → z.im ≠ 0) := by
  obtain ⟨h1, h2⟩ := besselIr_zeros ν
  constructor
  · intro h
    obtain ⟨x₀, hx₀, hz⟩ := h1 h
    refine ⟨x₀, hx₀, Set.ext fun z => ⟨?_, ?_⟩⟩
    · rintro ⟨a, b, c⟩
      obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = x := ⟨z.re, Complex.ext (by simp) (by simpa using b)⟩
      have hx : x ≠ 0 := ofReal_ne_zero.1 a
      have := (hz _ (abs_pos.2 hx)).1 ((besselI_ofReal_eq_zero_iff ν hx).1 c)
      rcases (abs_eq hx₀.le).1 this with e | e
      · left; rw [e]
      · right; rw [mem_singleton_iff, e, ofReal_neg]
    · have hp : ∀ x : ℝ, |x| = x₀ → (x : ℂ) ≠ 0 ∧ (x : ℂ).im = 0 ∧ besselI ν x = 0 := fun x hx => by
        have hx0 : x ≠ 0 := abs_pos.1 (by rw [hx]; exact hx₀)
        exact ⟨ofReal_ne_zero.2 hx0, ofReal_im x, (besselI_ofReal_eq_zero_iff ν hx0).2 (by rw [hx]; exact (hz x₀ hx₀).2 rfl)⟩
      rintro (rfl | rfl)
      · exact hp x₀ (abs_of_pos hx₀)
      · rw [← ofReal_neg]; exact hp (-x₀) (by rw [abs_neg, abs_of_pos hx₀])
  · intro h z hz h0 him
    obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = x := ⟨z.re, Complex.ext (by simp) (by simpa using him)⟩
    have hx : x ≠ 0 := ofReal_ne_zero.1 hz
    exact (h2 h _ (abs_pos.2 hx)).ne' ((besselI_ofReal_eq_zero_iff ν hx).1 h0)

end Azurite.DLMF
