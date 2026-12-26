/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter5.Section13
public import Azurite.Texts.DLMF.Chapter10.Section9Contour
public import Azurite.Texts.DLMF.Chapter10.Section9MellinBarnesJ
public import Azurite.Texts.DLMF.Chapter10.Section32

@[expose] public section

/-!
# DLMF 10.32.14

`K_ν(z) = (1/(2π²i))(π/(2z))^{1/2}e^{−z}cos(νπ) ∫ Γ(t)Γ(½−t−ν)Γ(½−t+ν)(2z)^t dt`, `ν − ½ ∉ ℤ`, `|ph z| < 3π/2`,
the contour separating the poles of `Γ(t)` from those of `Γ(½−t−ν)Γ(½−t+ν)`.

The separating contour is a vertical line `ℜt = c`, `c < ½ − |ℜν|` (all poles of the last two factors to its
right), together with positive circles around the poles `0, −1, …, −(M−1)` of `Γ(t)` to the right of the line
(`M = 0`, no circles, when `0 < c`, possible for `|ℜν| < ½`).

* `mbT_eq`: the Mellin–Barnes integral on `ℜs = c`, `−M < c < 1 − M`, of the remainder of the Taylor series of
  `Γ(a)(1 + x)^{−a}`: 5.13.1 for `M = 0`, then by integration in `x`.
* `besselK_mb_real`: inserted in the Laplace integral `besselK_laplace` (10.32.8), for `z > 0`.
* `besselKL_mb`: continuation on the logarithmic surface.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### `Γ` on vertical lines -/

theorem Gamma_line_ne_pole {c : ℝ} (hc : ∀ m : ℕ, c ≠ -m) (t : ℝ) (m : ℕ) : (c : ℂ) + t * I ≠ -m := fun h =>
  hc m (by simpa using congrArg Complex.re h)

theorem exists_bound_Gamma_line_of_ne {ε : ℝ} (hε : 0 < ε) (n : ℕ) : ∀ c : ℝ, -(n : ℝ) < c →
    (∀ m : ℕ, c ≠ -m) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖Gamma (c + t * I)‖ ≤ C * Real.exp (-((π / 2 - ε) * |t|)) := by
  induction n with
  | zero => intro c hc _; exact exists_bound_Gamma_line (w := (c : ℂ)) (by simpa using hc) hε
  | succ n ih =>
    intro c hc hne
    obtain ⟨C, hC, h⟩ := ih (c + 1) (by push_cast at hc; linarith) (fun m h => hne (m + 1) (by
      push_cast; linarith))
    have hc0 : c ≠ 0 := by simpa using hne 0
    have hac : 0 < |c| := abs_pos.2 hc0
    refine ⟨C / |c|, by positivity, fun t => ?_⟩
    have hs : (c : ℂ) + t * I ≠ 0 := by simpa using Gamma_line_ne_pole hne t 0
    have h1 := Complex.Gamma_add_one _ hs
    have h2 : |c| ≤ ‖(c : ℂ) + t * I‖ := by simpa using abs_re_le_norm ((c : ℂ) + t * I)
    have h3 := h t
    rw [show (((c + 1 : ℝ) : ℂ) + t * I) = (c : ℂ) + t * I + 1 by push_cast; ring, h1, norm_mul] at h3
    rw [div_mul_eq_mul_div, le_div_iff₀ hac, mul_comm]
    exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans h3

theorem continuous_Gamma_line_of_ne {c : ℝ} (hc : ∀ m : ℕ, c ≠ -m) :
    Continuous fun t : ℝ => Gamma (c + t * I) :=
  continuous_iff_continuousAt.2 fun t => (Complex.differentiableAt_Gamma _
    (Gamma_line_ne_pole hc t)).continuousAt.comp (f := fun t : ℝ => (c : ℂ) + t * I) (by fun_prop)

theorem continuous_Gamma_sub_line {a : ℂ} {c : ℝ} (hac : c < a.re) :
    Continuous fun t : ℝ => Gamma (a - (c + t * I)) := by
  have h := (continuous_Gamma_line (w := a - c) (by simpa using hac)).comp continuous_neg
  refine h.congr fun t => ?_
  simp only [Function.comp]; congr 1; push_cast; ring

theorem exists_bound_Gamma_sub_line {a : ℂ} {c : ℝ} (hac : c < a.re) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖Gamma (a - (c + t * I))‖ ≤ C * Real.exp (-((π / 2 - ε) * |t|)) := by
  obtain ⟨C, hC, h⟩ := exists_bound_Gamma_line (w := a - c) (by simpa using hac) hε
  refine ⟨C, hC, fun t => ?_⟩
  have h1 := h (-t)
  rw [abs_neg] at h1
  rwa [show a - (c + t * I) = a - c + ((-t : ℝ) : ℂ) * I by push_cast; ring]

theorem exists_bound_mbPair {a : ℂ} {c : ℝ} (hc : ∀ m : ℕ, c ≠ -m) (hac : c < a.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖Gamma (c + t * I) * Gamma (a - (c + t * I))‖ ≤
      C * Real.exp (-(π / 2 * |t|)) := by
  have hπ := Real.pi_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (-c)
  obtain ⟨C₁, hC₁, h₁⟩ := exists_bound_Gamma_line_of_ne (ε := π / 4) (by positivity) n c (by linarith) hc
  obtain ⟨C₂, hC₂, h₂⟩ := exists_bound_Gamma_sub_line hac (ε := π / 4) (by positivity)
  refine ⟨C₁ * C₂, by positivity, fun t => ?_⟩
  rw [norm_mul]
  calc _ ≤ (C₁ * Real.exp (-((π / 2 - π / 4) * |t|))) * (C₂ * Real.exp (-((π / 2 - π / 4) * |t|))) :=
        mul_le_mul (h₁ t) (h₂ t) (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring

/-! ### The Mellin–Barnes integral of the Taylor remainder of `Γ(a)(1 + x)^{−a}` -/

/-- `Γ(a)(1+x)^{−a} − ∑_{n<M} ((−1)^n Γ(a+n)/n!) x^n`. -/
noncomputable def mbT (a : ℂ) (M : ℕ) (x : ℝ) : ℂ :=
  Gamma a * (1 + (x : ℂ)) ^ (-a) - ∑ n ∈ Finset.range M, (-1) ^ n * Gamma (a + n) / n ! * (x : ℂ) ^ n

/-- `∫ Γ(s)Γ(a−s)x^{−s} dτ`, `s = c + iτ`. -/
noncomputable def mbL (a : ℂ) (c x : ℝ) : ℂ :=
  ∫ t : ℝ, Gamma (c + t * I) * Gamma (a - (c + t * I)) * (x : ℂ) ^ (-((c : ℂ) + t * I))

theorem norm_ofReal_cpow_neg_line {x : ℝ} (hx : 0 < x) (c t : ℝ) : ‖(x : ℂ) ^ (-((c : ℂ) + t * I))‖ = x ^ (-c) := by
  rw [norm_cpow_eq_rpow_re_of_pos hx]; simp

theorem integrable_mbPair {a : ℂ} {c : ℝ} (hc : ∀ m : ℕ, c ≠ -m) (hac : c < a.re) :
    Integrable fun t : ℝ => Gamma (c + t * I) * Gamma (a - (c + t * I)) := by
  obtain ⟨C, _, h⟩ := exists_bound_mbPair hc hac
  exact ((integrable_exp_neg_mul_abs (c := π / 2) (by positivity)).const_mul C).mono'
    ((continuous_Gamma_line_of_ne hc).mul (continuous_Gamma_sub_line hac)).aestronglyMeasurable
    (Eventually.of_forall h)

theorem continuous_cpow_neg_line {x : ℝ} (hx : 0 < x) (c : ℝ) :
    Continuous fun t : ℝ => (x : ℂ) ^ (-((c : ℂ) + t * I)) :=
  Continuous.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.2 hx.ne'))

theorem hasDerivAt_mbL {a : ℂ} {c : ℝ} (hc : ∀ m : ℕ, c ≠ -m) (hac : c < a.re) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (mbL a c) (-mbL (a + 1) (c + 1) x) x := by
  have hc1 : ∀ m : ℕ, c + 1 ≠ -m := fun m h => hc (m + 1) (by push_cast; linarith)
  have hac1 : c + 1 < (a + 1).re := by simpa using hac
  have hi := integrable_mbPair hc hac
  have hi1 := integrable_mbPair hc1 hac1
  have hcont := (continuous_Gamma_line_of_ne hc).mul (continuous_Gamma_sub_line hac)
  have hcont1 := (continuous_Gamma_line_of_ne hc1).mul (continuous_Gamma_sub_line hac1)
  have hF : Integrable fun t : ℝ => Gamma (c + t * I) * Gamma (a - (c + t * I)) *
      (x : ℂ) ^ (-((c : ℂ) + t * I)) :=
    (hi.norm.mul_const (x ^ (-c))).mono' (hcont.mul (continuous_cpow_neg_line hx c)).aestronglyMeasurable
      (Eventually.of_forall fun t => by rw [norm_mul, norm_ofReal_cpow_neg_line hx])
  set B := (x / 2) ^ (-(c + 1)) + (2 * x) ^ (-(c + 1)) with hB
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure ℝ)) (x₀ := x)
    (s := Ioo (x / 2) (2 * x))
    (F := fun (x : ℝ) (t : ℝ) => Gamma (c + t * I) * Gamma (a - (c + t * I)) * (x : ℂ) ^ (-((c : ℂ) + t * I)))
    (F' := fun (x : ℝ) (t : ℝ) => -(Gamma (((c + 1 : ℝ) : ℂ) + t * I) *
      Gamma (a + 1 - (((c + 1 : ℝ) : ℂ) + t * I)) * (x : ℂ) ^ (-(((c + 1 : ℝ) : ℂ) + t * I))))
    (bound := fun t : ℝ => ‖Gamma (((c + 1 : ℝ) : ℂ) + t * I) *
      Gamma (a + 1 - (((c + 1 : ℝ) : ℂ) + t * I))‖ * B)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact (hcont.mul (continuous_cpow_neg_line hy c)).aestronglyMeasurable)
    hF ((hcont1.mul (continuous_cpow_neg_line hx (c + 1))).neg).aestronglyMeasurable
    (Eventually.of_forall fun t y hy => by
      have hy0 : 0 < y := by linarith [hy.1]
      rw [norm_neg, norm_mul, norm_ofReal_cpow_neg_line hy0]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [hB]
      rcases le_total 0 (-(c + 1)) with h | h
      · have h1 := Real.rpow_le_rpow hy0.le hy.2.le h
        have h2 : 0 ≤ (x / 2) ^ (-(c + 1)) := by positivity
        linarith
      · have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < x / 2) hy.1.le h
        have h2 : 0 ≤ (2 * x) ^ (-(c + 1)) := by positivity
        linarith)
    (hi1.norm.mul_const B)
    (Eventually.of_forall fun t y hy => by
      have hy0 : 0 < y := by linarith [hy.1]
      have hyc : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy0.ne'
      have hs : (c : ℂ) + t * I ≠ 0 := by simpa using Gamma_line_ne_pole hc t 0
      have h1 : HasDerivAt (fun w : ℂ => w ^ (-((c : ℂ) + t * I)))
          (-((c : ℂ) + t * I) * (y : ℂ) ^ (-((c : ℂ) + t * I) - 1)) (y : ℂ) := by
        have := (hasDerivAt_id (y : ℂ)).cpow_const (c := -((c : ℂ) + t * I))
          (Complex.ofReal_mem_slitPlane.2 hy0)
        simpa using this
      refine ((h1.comp_ofReal).const_mul _).congr_deriv ?_
      rw [show (((c + 1 : ℝ) : ℂ) + t * I) = (c : ℂ) + t * I + 1 by push_cast; ring,
        Complex.Gamma_add_one _ hs, show a + 1 - ((c : ℂ) + t * I + 1) = a - (c + t * I) by ring,
        show -((c : ℂ) + t * I + 1) = -((c : ℂ) + t * I) - 1 by ring]
      ring)
  have h := hd.2
  rw [integral_neg] at h
  exact h

theorem hasDerivAt_mbT {a : ℂ} (ha : a ≠ 0) (M : ℕ) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (mbT a (M + 1)) (-mbT (a + 1) M x) x := by
  have hsl : 1 + (x : ℂ) ∈ slitPlane := by
    rw [show 1 + (x : ℂ) = ((1 + x : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_mem_slitPlane.2 (by linarith)
  have h1 : HasDerivAt (fun w : ℂ => Gamma a * (1 + w) ^ (-a))
      (Gamma a * (-a * (1 + (x : ℂ)) ^ (-a - 1))) (x : ℂ) := by
    have := ((hasDerivAt_id (x : ℂ)).const_add 1).cpow_const (c := -a) hsl
    simpa using this.const_mul (Gamma a)
  have h2 : HasDerivAt (fun w : ℂ => ∑ n ∈ Finset.range (M + 1), (-1) ^ n * Gamma (a + n) / n ! * w ^ n)
      (∑ n ∈ Finset.range (M + 1), (-1) ^ n * Gamma (a + n) / n ! * (n * (x : ℂ) ^ (n - 1))) (x : ℂ) :=
    HasDerivAt.fun_sum fun n _ => (hasDerivAt_pow n (x : ℂ)).const_mul _
  have h := (h1.sub h2).comp_ofReal
  refine h.congr_deriv ?_
  rw [mbT, Complex.Gamma_add_one a ha, Finset.sum_range_succ', show -a - 1 = -(a + 1) by ring]
  have e : ∀ n ∈ Finset.range M, (-1) ^ (n + 1) * Gamma (a + ((n + 1 : ℕ) : ℂ)) / ((n + 1) ! : ℂ) *
      (((n + 1 : ℕ) : ℂ) * (x : ℂ) ^ (n + 1 - 1)) =
      -((-1) ^ n * Gamma (a + 1 + n) / n ! * (x : ℂ) ^ n) := fun n _ => by
    rw [Nat.add_sub_cancel, Nat.factorial_succ, show a + ((n + 1 : ℕ) : ℂ) = a + 1 + n by push_cast; ring]
    have h1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    have h2 : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    push_cast at h1 ⊢
    field_simp; ring
  rw [Finset.sum_congr rfl e, Finset.sum_neg_distrib]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  ring

/-- `Γ(a)(1+x)^{−a} − ∑_{n<M} ((−1)^nΓ(a+n)/n!)x^n = (2πi)⁻¹∫_{ℜs=c} Γ(s)Γ(a−s)x^{−s} ds`, for `c < ℜa`,
`−M < c < 1 − M` (`0 < c` if `M = 0`). -/
theorem mbT_eq (M : ℕ) : ∀ (a : ℂ) (c : ℝ), (∀ j : ℕ, a ≠ -j) → c < a.re → -(M : ℝ) < c →
    (M = 0 ∨ c < 1 - M) → ∀ x : ℝ, 0 < x → mbT a M x = (2 * π : ℂ)⁻¹ * mbL a c x := by
  induction M with
  | zero =>
    intro a c _ hac hc _ x hx
    have h := dlmf_5_13_1_pos (a := 0) (b := a) (c := c) (by simpa using hc) hac hx
    have e : ∀ t : ℝ, mbG 0 a c t = Gamma (c + t * I) * Gamma (a - (c + t * I)) := fun t => by
      rw [mbG]; ring_nf
    simp only [e, cpow_zero, zero_add, mul_one] at h
    rw [mbL, h, mbT, Finset.sum_range_zero, sub_zero, cpow_neg, div_eq_mul_inv]
  | succ M ih =>
    intro a c ha hac hc hc' x hx
    push_cast at hc
    have hcM : c < -(M : ℝ) := by
      rcases hc' with h | h
      · exact absurd h (Nat.succ_ne_zero M)
      · push_cast at h; linarith
    have hne : ∀ m : ℕ, c ≠ -m := fun m h => by
      rw [h] at hc hcM
      have h1 : (M : ℝ) < m := by linarith
      have h2 : (m : ℝ) < M + 1 := by linarith
      have h3 : M < m := by exact_mod_cast h1
      have h4 : m < M + 1 := by exact_mod_cast h2
      omega
    have hc0 : c < 0 := hcM.trans_le (by simp)
    have ha0 : a ≠ 0 := by simpa using ha 0
    have ih' := ih (a + 1) (c + 1) (fun j h => ha (j + 1) (by push_cast; linear_combination h))
      (by simpa using hac) (by linarith) (Or.inr (by linarith))
    set G : ℝ → ℂ := fun x => mbT a (M + 1) x - (2 * π : ℂ)⁻¹ * mbL a c x with hG
    have hd : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt G 0 y := fun y hy => by
      have hy0 : (0 : ℝ) < y := hy
      refine ((hasDerivAt_mbT ha0 M (by linarith : -1 < y)).sub
        ((hasDerivAt_mbL hne hac hy0).const_mul (2 * π : ℂ)⁻¹)).congr_deriv ?_
      rw [ih' y hy0]; ring
    have hconst : ∀ y ∈ Ioi (0 : ℝ), G y = G x := fun y hy =>
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) (fun y hy => (hd y hy).deriv) hy hx
    have t1 : Tendsto (mbT a (M + 1)) (𝓝[>] 0) (𝓝 0) := by
      have h := (hasDerivAt_mbT ha0 M (x := 0) (by norm_num)).continuousAt.tendsto
      have h0 : mbT a (M + 1) 0 = 0 := by
        rw [mbT, Finset.sum_range_succ']; simp
      rw [h0] at h
      exact h.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (mbL a c) (𝓝[>] 0) (𝓝 0) := by
      have hr : Tendsto (fun y : ℝ => (∫ t : ℝ, ‖Gamma (c + t * I) * Gamma (a - (c + t * I))‖) * y ^ (-c))
          (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 (-c) (Or.inr (by linarith))).tendsto
        rw [Real.zero_rpow (by linarith)] at this
        simpa using (this.mono_left nhdsWithin_le_nhds).const_mul
          (∫ t : ℝ, ‖Gamma (c + t * I) * Gamma (a - (c + t * I))‖)
      refine squeeze_zero_norm' ?_ hr
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [mbL, ← integral_mul_const]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
        (Eventually.of_forall fun t => ?_)))
      simp only
      rw [norm_mul, norm_ofReal_cpow_neg_line hy]
    have t3 : Tendsto G (𝓝[>] 0) (𝓝 0) := by
      have h := t1.sub (t2.const_mul (2 * π : ℂ)⁻¹)
      rw [mul_zero, sub_zero] at h
      exact h
    have h0 : G x = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with y hy using (hconst y hy).symm)) t3
    exact sub_eq_zero.1 h0

/-! ### The Laplace integral -/

/-- 10.32.8 with `t = 1 + u/x`:
`K_ν(x) = (π/(2x))^{1/2}e^{−x}/Γ(ν+½) ∫₀^∞ e^{−u}u^{ν−½}(1 + u/(2x))^{ν−½} du`. -/
theorem besselK_laplace {ν : ℂ} (hν : -1 / 2 < ν.re) {x : ℝ} (hx : 0 < x) :
    besselK ν x = ((√(π / 2) : ℝ) : ℂ) * cexp (-((Real.log x : ℝ) / 2 : ℂ)) * cexp (-x) / Gamma (ν + 1 / 2) *
      ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (ν - 1 / 2) * cexp (-u) * (1 + ((u / (2 * x) : ℝ) : ℂ)) ^ (ν - 1 / 2) := by
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have himg : (fun u : ℝ => 1 + u / x) '' Ioi 0 = Ioi 1 := by
    ext t; constructor
    · rintro ⟨u, hu, rfl⟩
      have : 0 < u / x := div_pos hu hx
      change 1 < 1 + u / x; linarith
    · intro ht
      have ht' : (1 : ℝ) < t := ht
      exact ⟨x * (t - 1), mul_pos hx (by linarith), by field_simp; ring⟩
  have hd : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ => 1 + u / x) (1 / x) (Ioi 0) u := fun u _ =>
    (((hasDerivAt_id u).div_const x).const_add 1).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ => 1 + u / x) (Ioi 0) := fun u _ v _ h => by
    have h' : u / x = v / x := by simpa using h
    field_simp at h'; exact h'
  rw [dlmf_10_32_8_t hν (by simpa using hx), ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj]
  have e : ∀ u ∈ Ioi (0 : ℝ), |1 / x| • (cexp (-((x : ℂ) * ((1 + u / x : ℝ) : ℂ))) *
      (((1 + u / x : ℝ) : ℂ) ^ 2 - 1) ^ (ν - 1 / 2)) = 1 / x * cexp (-x) * ((2 / x : ℝ) : ℂ) ^ (ν - 1 / 2) *
      ((u : ℂ) ^ (ν - 1 / 2) * cexp (-u) * (1 + ((u / (2 * x) : ℝ) : ℂ)) ^ (ν - 1 / 2)) := fun u hu => by
    have hu' : (0 : ℝ) < u := hu
    have h1 : ((1 + u / x : ℝ) : ℂ) ^ 2 - 1 = ((2 / x : ℝ) : ℂ) * ((u : ℂ) * ((1 + u / (2 * x) : ℝ) : ℂ)) := by
      push_cast; field_simp; ring
    have h2 : 0 ≤ u * (1 + u / (2 * x)) := by positivity
    rw [h1, ← ofReal_mul u, mul_cpow_ofReal_nonneg (by positivity) h2, ofReal_mul,
      mul_cpow_ofReal_nonneg hu'.le (by positivity), abs_of_pos (by positivity), real_smul,
      show -((x : ℂ) * ((1 + u / x : ℝ) : ℂ)) = -x + -u by push_cast; field_simp; ring, Complex.exp_add]
    push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul]
  have hc : ((√π : ℝ) : ℂ) * (1 / 2 * x) ^ ν * (1 / x * ((2 / x : ℝ) : ℂ) ^ (ν - 1 / 2)) =
      ((√(π / 2) : ℝ) : ℂ) * cexp (-((Real.log x : ℝ) / 2 : ℂ)) := by
    have hx2 : 0 < x / 2 := by positivity
    have hs : √(π / 2) = √π * Real.exp (-(Real.log 2 / 2)) := by
      rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_eq_rpow 2, Real.rpow_def_of_pos two_pos, div_eq_mul_inv,
        ← Real.exp_neg]; congr 2; ring
    have h1 : (1 / 2 * x : ℂ) = ((x / 2 : ℝ) : ℂ) := by push_cast; ring
    have h3 : (1 / x : ℂ) = cexp (-(Real.log x : ℝ)) := by
      rw [← ofReal_neg, ← ofReal_exp, Real.exp_neg, Real.exp_log hx]; push_cast; ring
    rw [h1, h3, hs, cpow_def_of_ne_zero (ofReal_ne_zero.2 hx2.ne'),
      cpow_def_of_ne_zero (ofReal_ne_zero.2 (by positivity : (2 / x : ℝ) ≠ 0)), ← ofReal_log hx2.le,
      ← ofReal_log (by positivity : (0 : ℝ) ≤ 2 / x), Real.log_div hx.ne' two_ne_zero,
      Real.log_div two_ne_zero hx.ne', ofReal_mul, ofReal_exp, mul_assoc, mul_assoc, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [← hc]; ring

/-! ### The real case -/

/-- `Γ(t)Γ(½−t−ν)Γ(½−t+ν)`. -/
noncomputable def mbK (ν t : ℂ) : ℂ := Gamma t * Gamma (1 / 2 - t - ν) * Gamma (1 / 2 - t + ν)

theorem mbK_neg (ν t : ℂ) : mbK (-ν) t = mbK ν t := by
  rw [mbK, mbK, sub_neg_eq_add, ← sub_eq_add_neg]; ring

/-- The right side of 10.32.14 at `z = e^w`, without the prefactor `(π/(2z))^{1/2}e^{−z}cos(νπ)/π`, the
circles being replaced by the residues. -/
noncomputable def mbKSum (ν : ℂ) (c : ℝ) (M : ℕ) (w : ℂ) : ℂ :=
  (2 * π : ℂ)⁻¹ * (∫ τ : ℝ, mbK ν (c + τ * I) * cexp ((c + τ * I) * (w + Real.log 2))) +
    ∑ n ∈ Finset.range M, (-1) ^ n / n ! * (Gamma (1 / 2 - ν + n) * Gamma (1 / 2 + ν + n)) *
      cexp (-(n : ℂ) * (w + Real.log 2))

theorem mbKSum_neg (ν : ℂ) (c : ℝ) (M : ℕ) (w : ℂ) : mbKSum (-ν) c M w = mbKSum ν c M w := by
  simp only [mbKSum, mbK_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  congr 1
  exact Finset.sum_congr rfl fun n _ => by ring

theorem besselK_mb_real_aux {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n + 1 / 2) (hν0 : 0 ≤ ν.re) {c : ℝ} {M : ℕ}
    (hcν : c < 1 / 2 - ν.re) (hcM : -(M : ℝ) < c) (hM : M = 0 ∨ c < 1 - M) {x : ℝ} (hx : 0 < x) :
    besselK ν x = ((√(π / 2) : ℝ) : ℂ) * cexp (-((Real.log x : ℝ) / 2 : ℂ)) * cexp (-x) *
      (cos (ν * π) / π) * mbKSum ν c M (Real.log x : ℝ) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hν' : -1 / 2 < ν.re := by linarith
  have h2x : 0 < 2 * x := by positivity
  set a : ℂ := 1 / 2 - ν with ha
  have hare : a.re = 1 / 2 - ν.re := by simp [ha]
  have haj : ∀ j : ℕ, a ≠ -j := fun j h => hν j (by push_cast; linear_combination -h)
  have hac : c < a.re := by rw [hare]; exact hcν
  have hne : ∀ m : ℕ, c ≠ -m := fun m h => by
    rw [h] at hcM hM
    have h3 : m < M := by have : (m : ℝ) < M := by linarith
                          exact_mod_cast this
    rcases hM with h0 | h1
    · omega
    · have : (M : ℝ) < m + 1 := by linarith
      have h4 : M < m + 1 := by exact_mod_cast this
      omega
  have hsre : ∀ τ : ℝ, 0 < (ν + 1 / 2 - (c + τ * I)).re := fun τ => by
    simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, one_div, inv_re, re_ofNat, normSq_ofNat]
    norm_num; linarith
  -- `Γ(a)(1 + u/(2x))^{−a}`
  have hT : ∀ u ∈ Ioi (0 : ℝ), Gamma a * (1 + ((u / (2 * x) : ℝ) : ℂ)) ^ (ν - 1 / 2) =
      (2 * π : ℂ)⁻¹ * mbL a c (u / (2 * x)) +
        ∑ n ∈ Finset.range M, (-1) ^ n * Gamma (a + n) / n ! * ((u / (2 * x) : ℝ) : ℂ) ^ n := fun u hu => by
    have h := mbT_eq M a c haj hac hcM hM (u / (2 * x)) (div_pos hu h2x)
    rw [mbT, show -a = ν - 1 / 2 by rw [ha]; ring] at h
    rw [← h]; ring
  set P : ℝ → ℂ := fun τ => Gamma (c + τ * I) * Gamma (a - (c + τ * I)) with hP
  have hPi : Integrable P := integrable_mbPair hne hac
  have hPc : Continuous P := (continuous_Gamma_line_of_ne hne).mul (continuous_Gamma_sub_line hac)
  set f : ℝ → ℝ → ℂ := fun u τ => (u : ℂ) ^ (ν - 1 / 2) * cexp (-u) *
    (P τ * ((u / (2 * x) : ℝ) : ℂ) ^ (-((c : ℂ) + τ * I))) with hf
  have hfm : AEStronglyMeasurable (Function.uncurry f) ((volume.restrict (Ioi 0)).prod volume) := by
    have hPm : Measurable P := hPc.measurable
    refine Measurable.aestronglyMeasurable ?_
    simp only [hf]; unfold Function.uncurry; fun_prop
  have hfi : Integrable (Function.uncurry f) ((volume.restrict (Ioi 0)).prod volume) := by
    have hg : IntegrableOn (fun u : ℝ => u ^ (ν.re + 1 / 2 - c - 1) * Real.exp (-(1 * u))) (Ioi 0) :=
      integrableOn_rpow_mul_exp_neg' (by linarith) one_pos
    refine ((hg.mul_prod (hPi.norm.const_mul ((2 * x) ^ c)))).mono' hfm ?_
    have hae : ∀ᵐ p ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)), p.1 ∈ Ioi (0 : ℝ) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hae] with p hp
    obtain ⟨u, τ⟩ := p
    have hu : (0 : ℝ) < u := hp
    simp only [Function.uncurry, hf, norm_mul]
    rw [norm_ofReal_cpow_neg_line (div_pos hu h2x), norm_cpow_eq_rpow_re_of_pos hu, ← ofReal_neg, ← ofReal_exp,
      norm_real, Real.norm_eq_abs, Real.abs_exp, one_mul, Real.div_rpow hu.le h2x.le, Real.rpow_neg h2x.le,
      div_inv_eq_mul, show (ν - 1 / 2).re = ν.re - 1 / 2 by simp,
      show ν.re + 1 / 2 - c - 1 = ν.re - 1 / 2 + -c by ring, Real.rpow_add hu]
    apply le_of_eq; ring
  have hsw := integral_integral_swap hfi
  have hR : ∫ τ : ℝ, ∫ u in Ioi (0 : ℝ), f u τ =
      ∫ τ : ℝ, mbK ν (c + τ * I) * cexp ((c + τ * I) * (((Real.log x : ℝ) : ℂ) + Real.log 2)) := by
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    have h := integral_cpow_mul_cexp_neg (hsre τ) (z := 1) (by simp)
    rw [one_cpow, mul_one] at h
    have hE : cexp ((c + τ * I) * (((Real.log x : ℝ) : ℂ) + Real.log 2)) = ((2 * x : ℝ) : ℂ) ^ ((c : ℂ) + τ * I) := by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 h2x.ne'), ← ofReal_log h2x.le,
        Real.log_mul two_ne_zero hx.ne']; congr 1; push_cast; ring
    have e : ∀ u ∈ Ioi (0 : ℝ), f u τ = P τ * ((2 * x : ℝ) : ℂ) ^ ((c : ℂ) + τ * I) *
        ((u : ℂ) ^ (ν + 1 / 2 - (c + τ * I) - 1) * cexp (-(1 * u))) := fun u hu => by
      have hu' : (0 : ℝ) < u := hu
      have huc : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu'.ne'
      have hd : ((u / (2 * x) : ℝ) : ℂ) ^ (-((c : ℂ) + τ * I)) =
          (u : ℂ) ^ (-((c : ℂ) + τ * I)) * ((2 * x : ℝ) : ℂ) ^ ((c : ℂ) + τ * I) := by
        rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 (div_pos hu' h2x).ne'), cpow_def_of_ne_zero huc,
          cpow_def_of_ne_zero (ofReal_ne_zero.2 h2x.ne'), ← ofReal_log (div_pos hu' h2x).le,
          ← ofReal_log hu'.le, ← ofReal_log h2x.le, Real.log_div hu'.ne' h2x.ne', ← Complex.exp_add]
        congr 1; push_cast; ring
      simp only [hf]
      rw [hd, one_mul, show ν + 1 / 2 - (c + τ * I) - 1 = ν - 1 / 2 + -((c : ℂ) + τ * I) by ring,
        cpow_add _ _ huc]
      ring
    simp only
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, h, hE, mbK, hP]
    simp only
    rw [show a - (c + τ * I) = 1 / 2 - (c + τ * I) - ν by rw [ha]; ring,
      show ν + 1 / 2 - (c + τ * I) = 1 / 2 - (c + τ * I) + ν by ring]
    ring
  -- the integral over `u`
  have hG : ∀ n : ℕ, 0 < (1 / 2 + ν + n).re := fun n => by
    simp only [add_re, one_div, inv_re, re_ofNat, normSq_ofNat, natCast_re]; norm_num; positivity
  have hmon : ∀ n : ℕ, IntegrableOn (fun u : ℝ => (u : ℂ) ^ (ν - 1 / 2) * cexp (-u) *
      ((-1) ^ n * Gamma (a + n) / n ! * ((u / (2 * x) : ℝ) : ℂ) ^ n)) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (ν - 1 / 2) * cexp (-u) *
        ((-1) ^ n * Gamma (a + n) / n ! * ((u / (2 * x) : ℝ) : ℂ) ^ n) =
      (-1) ^ n / n ! * (Gamma (1 / 2 - ν + n) * Gamma (1 / 2 + ν + n)) *
        cexp (-(n : ℂ) * (((Real.log x : ℝ) : ℂ) + Real.log 2)) := fun n => by
    have h2xc : ((2 * x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h2x.ne'
    have hE : cexp (-(n : ℂ) * (((Real.log x : ℝ) : ℂ) + Real.log 2)) = (((2 * x : ℝ) : ℂ) ^ n)⁻¹ := by
      rw [← cpow_natCast, ← cpow_neg, cpow_def_of_ne_zero h2xc, ← ofReal_log h2x.le,
        Real.log_mul two_ne_zero hx.ne']; congr 1; push_cast; ring
    have e : ∀ u ∈ Ioi (0 : ℝ), (u : ℂ) ^ (ν - 1 / 2) * cexp (-u) *
        ((-1) ^ n * Gamma (a + n) / n ! * ((u / (2 * x) : ℝ) : ℂ) ^ n) =
        ((-1) ^ n * Gamma (a + n) / n ! * (((2 * x : ℝ) : ℂ) ^ n)⁻¹) *
          ((u : ℂ) ^ (1 / 2 + ν + n - 1) * cexp (-(1 * u))) := fun u hu => by
      have huc : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hu)
      rw [show 1 / 2 + ν + n - 1 = ν - 1 / 2 + n by ring, cpow_add _ _ huc, cpow_natCast, one_mul,
        ofReal_div, div_pow, div_eq_mul_inv ((u : ℂ) ^ n)]
      ring
    have hi : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (1 / 2 + ν + n - 1) * cexp (-(1 * u))) (Ioi 0) := by
      refine (integrableOn_rpow_mul_exp_neg' (hG n) one_pos).mono'
        (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hu, one_mul, ← ofReal_neg, ← ofReal_exp, norm_real,
        Real.norm_eq_abs, Real.abs_exp, one_mul]
      apply le_of_eq; congr 1
    constructor
    · exact IntegrableOn.congr_fun (hi.const_mul _) (fun u hu => (e u hu).symm) measurableSet_Ioi
    · have h := integral_cpow_mul_cexp_neg (hG n) (z := 1) (by simp)
      rw [one_cpow, mul_one] at h
      rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, h, hE, ha]
      ring
  have hLi : IntegrableOn (fun u : ℝ => ∫ τ : ℝ, f u τ) (Ioi 0) := hfi.integral_prod_left
  have hmain : Gamma a * ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (ν - 1 / 2) * cexp (-u) *
      (1 + ((u / (2 * x) : ℝ) : ℂ)) ^ (ν - 1 / 2) = mbKSum ν c M (Real.log x : ℝ) := by
    have e : ∀ u ∈ Ioi (0 : ℝ), Gamma a * ((u : ℂ) ^ (ν - 1 / 2) * cexp (-u) *
        (1 + ((u / (2 * x) : ℝ) : ℂ)) ^ (ν - 1 / 2)) = (2 * π : ℂ)⁻¹ * (∫ τ : ℝ, f u τ) +
        ∑ n ∈ Finset.range M, (u : ℂ) ^ (ν - 1 / 2) * cexp (-u) *
          ((-1) ^ n * Gamma (a + n) / n ! * ((u / (2 * x) : ℝ) : ℂ) ^ n) := fun u hu => by
      have h1 : ∫ τ : ℝ, f u τ = (u : ℂ) ^ (ν - 1 / 2) * cexp (-u) * mbL a c (u / (2 * x)) := by
        simp only [hf]; rw [integral_const_mul, mbL]
      rw [h1, ← Finset.mul_sum]
      linear_combination ((u : ℂ) ^ (ν - 1 / 2) * cexp (-u)) * hT u hu
    rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Ioi e,
      integral_add (hLi.const_mul _) (integrable_finsetSum _ fun n _ => (hmon n).1), integral_const_mul,
      integral_finsetSum _ (fun n _ => (hmon n).1), hsw, hR, mbKSum]
    congr 1
    exact Finset.sum_congr rfl fun n _ => (hmon n).2
  have hΓa : Gamma a ≠ 0 := Complex.Gamma_ne_zero haj
  have hcos := pi_mul_inv_Gamma_half ν
  rw [besselK_laplace hν' hx, ← hmain, ← hcos, ← ha]
  field_simp

/-- 10.32.14 for `z = x > 0` (with residues). -/
theorem besselK_mb_real {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n + 1 / 2) {c : ℝ} {M : ℕ}
    (hcν : c < 1 / 2 - |ν.re|) (hcM : -(M : ℝ) < c) (hM : M = 0 ∨ c < 1 - M) {x : ℝ} (hx : 0 < x) :
    besselK ν x = ((√(π / 2) : ℝ) : ℂ) * cexp (-((Real.log x : ℝ) / 2 : ℂ)) * cexp (-x) *
      (cos (ν * π) / π) * mbKSum ν c M (Real.log x : ℝ) := by
  rcases le_total 0 ν.re with h | h
  · rw [abs_of_nonneg h] at hcν
    exact besselK_mb_real_aux hν h hcν hcM hM hx
  · rw [abs_of_nonpos h] at hcν
    have h1 := besselK_mb_real_aux (ν := -ν) (fun n h => hν (-n - 1) (by
      push_cast; linear_combination -h)) (by simpa using h) (by simpa using hcν) hcM hM hx
    rwa [mbKSum_neg, neg_mul, Complex.cos_neg, dlmf_10_27_3 ν (ofReal_ne_zero.2 hx.ne')] at h1

/-! ### Continuation -/

theorem exists_bound_mbK {ν : ℂ} {c : ℝ} (hc : ∀ m : ℕ, c ≠ -m) (hcν : c < 1 / 2 - |ν.re|) {η : ℝ}
    (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖mbK ν (c + t * I)‖ ≤
      C * Real.exp (-((3 * π / 2 - η) * |t|)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-c)
  have h1 : c < (1 / 2 - ν : ℂ).re := by simp; linarith [le_abs_self ν.re]
  have h2 : c < (1 / 2 + ν : ℂ).re := by simp; linarith [neg_abs_le ν.re]
  obtain ⟨C₁, hC₁, b₁⟩ := exists_bound_Gamma_line_of_ne (ε := η / 3) (by positivity) n c (by linarith) hc
  obtain ⟨C₂, hC₂, b₂⟩ := exists_bound_Gamma_sub_line h1 (ε := η / 3) (by positivity)
  obtain ⟨C₃, hC₃, b₃⟩ := exists_bound_Gamma_sub_line h2 (ε := η / 3) (by positivity)
  refine ⟨C₁ * C₂ * C₃, by positivity, fun t => ?_⟩
  rw [mbK, show 1 / 2 - ((c : ℂ) + t * I) - ν = 1 / 2 - ν - (c + t * I) by ring,
    show 1 / 2 - ((c : ℂ) + t * I) + ν = 1 / 2 + ν - (c + t * I) by ring, norm_mul, norm_mul]
  calc _ ≤ (C₁ * Real.exp (-((π / 2 - η / 3) * |t|))) * (C₂ * Real.exp (-((π / 2 - η / 3) * |t|))) *
        (C₃ * Real.exp (-((π / 2 - η / 3) * |t|))) :=
        mul_le_mul (mul_le_mul (b₁ t) (b₂ t) (norm_nonneg _) (by positivity)) (b₃ t) (norm_nonneg _)
          (by positivity)
    _ = C₁ * C₂ * C₃ * (Real.exp (-((π / 2 - η / 3) * |t|)) * Real.exp (-((π / 2 - η / 3) * |t|)) *
          Real.exp (-((π / 2 - η / 3) * |t|))) := by ring
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring

theorem continuous_mbK_line {ν : ℂ} {c : ℝ} (hc : ∀ m : ℕ, c ≠ -m) (hcν : c < 1 / 2 - |ν.re|) :
    Continuous fun t : ℝ => mbK ν (c + t * I) := by
  have h1 : c < (1 / 2 - ν : ℂ).re := by simp; linarith [le_abs_self ν.re]
  have h2 : c < (1 / 2 + ν : ℂ).re := by simp; linarith [neg_abs_le ν.re]
  refine (((continuous_Gamma_line_of_ne hc).mul (continuous_Gamma_sub_line h1)).mul
    (continuous_Gamma_sub_line h2)).congr fun t => ?_
  rw [mbK, show 1 / 2 - ((c : ℂ) + t * I) - ν = 1 / 2 - ν - (c + t * I) by ring,
    show 1 / 2 - ((c : ℂ) + t * I) + ν = 1 / 2 + ν - (c + t * I) by ring]
  rfl

/-- The line integral converges absolutely and is holomorphic for `|ℑw| < 3π/2`. -/
theorem differentiableOn_mbK_line {ν : ℂ} {c : ℝ} (hc : ∀ m : ℕ, c ≠ -m) (hcν : c < 1 / 2 - |ν.re|) :
    DifferentiableOn ℂ (fun w => ∫ τ : ℝ, mbK ν (c + τ * I) * cexp ((c + τ * I) * (w + Real.log 2)))
      {w | |w.im| < 3 * π / 2} := by
  have hcont := continuous_mbK_line hc hcν
  have h := differentiableOn_param_integral (S := univ) MeasurableSet.univ
    (F := fun w (τ : ℝ) => mbK ν (c + τ * I) * cexp ((c + τ * I) * (w + Real.log 2)))
    (U := {w | |w.im| < 3 * π / 2}) (isOpen_lt continuous_im.abs continuous_const)
    (fun w => (hcont.mul (by fun_prop)).aestronglyMeasurable) (fun τ _ => by fun_prop) (fun w₀ hw₀ => by
      have hw₀' : |w₀.im| < 3 * π / 2 := hw₀
      set η := (3 * π / 2 - |w₀.im|) / 3 with hη
      have hη0 : 0 < η := by rw [hη]; linarith
      obtain ⟨C, hC, hb⟩ := exists_bound_mbK (ν := ν) hc hcν hη0
      refine ⟨η, hη0, _, (((integrable_exp_neg_mul_abs hη0).const_mul
        (C * Real.exp (|c| * (|w₀.re| + η + Real.log 2)))).integrableOn), fun w hw τ _ => ?_⟩
      have hre : |w.re| ≤ |w₀.re| + η := by
        have := (abs_re_le_norm _).trans hw
        rw [sub_re] at this
        linarith [abs_sub_abs_le_abs_sub w.re w₀.re]
      have him : |w.im| ≤ |w₀.im| + η := by
        have := (abs_im_le_norm _).trans hw
        rw [sub_im] at this
        linarith [abs_sub_abs_le_abs_sub w.im w₀.im]
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [norm_mul, norm_exp]
      have e : (((c : ℂ) + τ * I) * (w + Real.log 2)).re = c * (w.re + Real.log 2) - τ * w.im := by
        simp only [mul_re, add_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
          add_im, mul_im, zero_add]
      have h1 : c * (w.re + Real.log 2) ≤ |c| * (|w₀.re| + η + Real.log 2) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg c)
        rw [abs_of_pos hl2]; linarith
      have h2 : -(τ * w.im) ≤ (|w₀.im| + η) * |τ| := by
        refine (neg_le_abs _).trans ?_
        rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right him (abs_nonneg _)
      calc _ ≤ C * Real.exp (-((3 * π / 2 - η) * |τ|)) *
            Real.exp (|c| * (|w₀.re| + η + Real.log 2) + (|w₀.im| + η) * |τ|) :=
            mul_le_mul (hb τ) (Real.exp_le_exp.2 (by rw [e]; linarith)) (Real.exp_pos _).le (by positivity)
        _ = C * Real.exp (|c| * (|w₀.re| + η + Real.log 2)) *
            (Real.exp (-((3 * π / 2 - η) * |τ|)) * Real.exp ((|w₀.im| + η) * |τ|)) := by
            rw [Real.exp_add]; ring
        _ = _ := by
            rw [← Real.exp_add]; congr 2
            have : 3 * π / 2 = |w₀.im| + 3 * η := by rw [hη]; ring
            rw [this]; ring)
  simpa only [Measure.restrict_univ] using h

/-- 10.32.14 on the logarithmic surface, `z = e^w`, `|ph z| < 3π/2`, with residues for the circles. -/
theorem besselKL_mb {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n + 1 / 2) {c : ℝ} {M : ℕ}
    (hcν : c < 1 / 2 - |ν.re|) (hcM : -(M : ℝ) < c) (hM : M = 0 ∨ c < 1 - M) {w : ℂ}
    (hw : |w.im| < 3 * π / 2) :
    besselKL ν w = ((√(π / 2) : ℝ) : ℂ) * cexp (-(w / 2)) * cexp (-cexp w) *
      (cos (ν * π) / π) * mbKSum ν c M w := by
  have hne : ∀ m : ℕ, c ≠ -m := fun m h => by
    rw [h] at hcM hM
    have h3 : m < M := by have : (m : ℝ) < M := by linarith
                          exact_mod_cast this
    rcases hM with h0 | h1
    · omega
    · have : (M : ℝ) < m + 1 := by linarith
      have h4 : M < m + 1 := by exact_mod_cast this
      omega
  set U : Set ℂ := {w | |w.im| < 3 * π / 2} with hU
  have hUo : IsOpen U := isOpen_lt continuous_im.abs continuous_const
  have hUc : IsPreconnected U := by
    have : U = {w : ℂ | -(3 * π / 2) < w.im} ∩ {w | w.im < 3 * π / 2} := by
      ext w; simp only [hU, mem_ofPred_eq, mem_inter_iff, abs_lt]
    rw [this]
    exact ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)).isPreconnected
  have hS : DifferentiableOn ℂ (mbKSum ν c M) U := by
    unfold mbKSum
    exact ((differentiableOn_mbK_line hne hcν).const_mul _).add (by fun_prop)
  have hR : DifferentiableOn ℂ (fun w => ((√(π / 2) : ℝ) : ℂ) * cexp (-(w / 2)) * cexp (-cexp w) *
      (cos (ν * π) / π) * mbKSum ν c M w) U :=
    (by fun_prop : Differentiable ℂ fun w : ℂ => ((√(π / 2) : ℝ) : ℂ) * cexp (-(w / 2)) * cexp (-cexp w) *
      (cos (ν * π) / π)).differentiableOn.mul hS
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    ((differentiable_besselKL ν).differentiableOn.analyticOnNhd hUo) (hR.analyticOnNhd hUo) hUc
    (z₀ := 1) (by simp [hU]; positivity) (frequently_real_near_one fun y _ => ?_) hw
  have hx := Real.exp_pos y
  have h := besselK_mb_real hν hcν hcM hM hx
  rw [Real.log_exp] at h
  rw [← besselKL_log ν (ofReal_ne_zero.2 hx.ne'), ← ofReal_log hx.le, Real.log_exp] at h
  rw [h, ofReal_exp]

/-! ### The contour -/

theorem circleIntegral_mbK {ν w : ℂ} (n : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (h1 : ∀ m : ℕ, r < ‖1 / 2 - ν + m + n‖) (h2 : ∀ m : ℕ, r < ‖1 / 2 + ν + m + n‖) :
    ∮ t in C(-(n : ℂ), r), mbK ν t * cexp (t * (w + Real.log 2)) =
      2 * π * I * ((-1) ^ n / n ! * (Gamma (1 / 2 - ν + n) * Gamma (1 / 2 + ν + n)) *
        cexp (-(n : ℂ) * (w + Real.log 2))) := by
  set A : ℂ → ℂ := fun t => GammaNum n t * (Gamma (1 / 2 - t - ν) * Gamma (1 / 2 - t + ν)) *
    cexp (t * (w + Real.log 2)) with hA
  have hball : Metric.closedBall (-(n : ℂ)) r ⊆ Metric.ball (-(n : ℂ)) 1 :=
    Metric.closedBall_subset_ball hr1
  have hAd : DifferentiableOn ℂ A (Metric.closedBall (-(n : ℂ)) r) := by
    refine (((differentiableOn_GammaNum n).mono hball).mul fun t ht => ?_).mul (by fun_prop)
    rw [mem_closedBall_iff_norm, sub_neg_eq_add] at ht
    have p1 : ∀ m : ℕ, 1 / 2 - t - ν ≠ -m := fun m h => by
      have e : t + n = 1 / 2 - ν + m + n := by linear_combination -h
      rw [e] at ht; exact absurd ht (not_le.2 (h1 m))
    have p2 : ∀ m : ℕ, 1 / 2 - t + ν ≠ -m := fun m h => by
      have e : t + n = 1 / 2 + ν + m + n := by linear_combination -h
      rw [e] at ht; exact absurd ht (not_le.2 (h2 m))
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.mul ?_ ?_)
    · exact (Complex.differentiableAt_Gamma _ p1).comp t (f := fun t : ℂ => 1 / 2 - t - ν) (by fun_prop)
    · exact (Complex.differentiableAt_Gamma _ p2).comp t (f := fun t : ℂ => 1 / 2 - t + ν) (by fun_prop)
  have hC := hAd.circleIntegral_sub_inv_smul (Metric.mem_ball_self hr)
  have hcongr : ∮ t in C(-(n : ℂ), r), mbK ν t * cexp (t * (w + Real.log 2)) =
      ∮ t in C(-(n : ℂ), r), (t - -(n : ℂ))⁻¹ • A t := by
    refine circleIntegral.integral_congr hr.le fun t ht => ?_
    have htn : ‖t + n‖ = r := by rwa [mem_sphere_iff_norm, sub_neg_eq_add] at ht
    have ht0 : t ≠ -(n : ℂ) := fun h => by
      rw [h, neg_add_cancel, norm_zero] at htn; exact hr.ne htn
    have hG : Gamma t = GammaNum n t / (t + n) := Gamma_eq_GammaNum_div fun j _ hj => by
      have hj' : t = -(j : ℂ) := by linear_combination hj
      by_cases h : j = n
      · subst h; exact ht0 hj'
      · have h3 := one_le_norm_natCast_sub h
        rw [hj', show -(j : ℂ) + n = (n : ℂ) - j by ring] at htn
        linarith
    simp only [hA, mbK, smul_eq_mul]
    rw [hG, sub_neg_eq_add, div_eq_mul_inv]; ring
  rw [hcongr, hC, smul_eq_mul]
  simp only [hA]
  rw [GammaNum_neg_nat, show 1 / 2 - -(n : ℂ) - ν = 1 / 2 - ν + n by ring,
    show 1 / 2 - -(n : ℂ) + ν = 1 / 2 + ν + n by ring]

/-- **DLMF 10.32.14** on the logarithmic surface: for `ν − ½ ∉ ℤ` and `z = e^w`, `|ph z| < 3π/2`,
`K_ν(z) = (1/(2π²i))(π/(2z))^{1/2}e^{−z}cos(νπ) ∫ Γ(t)Γ(½−t−ν)Γ(½−t+ν)(2z)^t dt`, the contour separating the
poles of `Γ(t)` from the others: the line `ℜt = c`, `c < ½ − |ℜν|`, and positive circles of radius `r` around
the poles `0, −1, …, −(M−1)` of `Γ(t)` to the right of the line, containing no other pole. -/
theorem dlmf_10_32_14_L {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n + 1 / 2) {c : ℝ} {M : ℕ}
    (hcν : c < 1 / 2 - |ν.re|) (hcM : -(M : ℝ) < c) (hM : M = 0 ∨ c < 1 - M) {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1) (h1 : ∀ n < M, ∀ m : ℕ, r < ‖1 / 2 - ν + m + n‖)
    (h2 : ∀ n < M, ∀ m : ℕ, r < ‖1 / 2 + ν + m + n‖) {w : ℂ} (hw : |w.im| < 3 * π / 2) :
    besselKL ν w = 1 / (2 * π ^ 2 * I) * (((√(π / 2) : ℝ) : ℂ) * cexp (-(w / 2))) * cexp (-cexp w) *
      cos (ν * π) * (I * (∫ τ : ℝ, mbK ν (c + τ * I) * cexp ((c + τ * I) * (w + Real.log 2))) +
        ∑ n ∈ Finset.range M, ∮ t in C(-(n : ℂ), r), mbK ν t * cexp (t * (w + Real.log 2))) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hI := I_ne_zero
  have hs : ∑ n ∈ Finset.range M, ∮ t in C(-(n : ℂ), r), mbK ν t * cexp (t * (w + Real.log 2)) =
      2 * π * I * ∑ n ∈ Finset.range M, (-1) ^ n / n ! * (Gamma (1 / 2 - ν + n) * Gamma (1 / 2 + ν + n)) *
        cexp (-(n : ℂ) * (w + Real.log 2)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n hn => circleIntegral_mbK n hr hr1 (h1 n (Finset.mem_range.1 hn))
      (h2 n (Finset.mem_range.1 hn))
  rw [hs, besselKL_mb hν hcν hcM hM hw, mbKSum]
  generalize ∑ n ∈ Finset.range M, (-1) ^ n / n ! * (Gamma (1 / 2 - ν + n) * Gamma (1 / 2 + ν + n)) *
    cexp (-(n : ℂ) * (w + Real.log 2)) = T
  generalize ∫ τ : ℝ, mbK ν (c + τ * I) * cexp ((c + τ * I) * (w + Real.log 2)) = J
  field_simp

/-- **DLMF 10.32.14** for `|ℜν| < ½`, where a vertical line `ℜt = c`, `0 < c < ½ − |ℜν|`, separates the
poles. -/
theorem dlmf_10_32_14_line_L {ν : ℂ} {c : ℝ} (hc : 0 < c) (hcν : c < 1 / 2 - |ν.re|) {w : ℂ}
    (hw : |w.im| < 3 * π / 2) :
    besselKL ν w = 1 / (2 * π ^ 2 * I) * (((√(π / 2) : ℝ) : ℂ) * cexp (-(w / 2))) * cexp (-cexp w) *
      cos (ν * π) * (I * ∫ τ : ℝ, mbK ν (c + τ * I) * cexp ((c + τ * I) * (w + Real.log 2))) := by
  have hν : ∀ n : ℤ, ν ≠ n + 1 / 2 := fun n h => by
    have h0 : |ν.re| < 1 / 2 := by linarith
    have h1 : ν.re = n + 1 / 2 := by rw [h]; simp
    rw [h1, abs_lt] at h0
    have a1 : (n : ℝ) < 0 := by linarith [h0.2]
    have a2 : (-1 : ℝ) < n := by linarith [h0.1]
    have b1 : n < 0 := by exact_mod_cast a1
    have b2 : -1 < n := by exact_mod_cast a2
    omega
  have h := dlmf_10_32_14_L hν (M := 0) hcν (by simpa using hc) (Or.inl rfl) (r := 1 / 2) (by norm_num)
    (by norm_num) (fun n hn => absurd hn (Nat.not_lt_zero n)) (fun n hn => absurd hn (Nat.not_lt_zero n)) hw
  simpa using h

/-! ### Principal values -/

theorem sqrt_pi_div_two_mul_cexp {z : ℂ} (hz : z ∈ slitPlane) :
    ((√(π / 2) : ℝ) : ℂ) * cexp (-(log z / 2)) = (π / (2 * z)) ^ (1 / 2 : ℂ) := by
  have hz0 := slitPlane_ne_zero hz
  have hp : (0 : ℝ) < π / 2 := by positivity
  rw [show (π / (2 * z) : ℂ) = ((π / 2 : ℝ) : ℂ) * z⁻¹ by push_cast; field_simp,
    cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hp.ne') (inv_ne_zero hz0)),
    log_ofReal_mul hp (inv_ne_zero hz0), log_inv z (mem_slitPlane_iff_arg.1 hz).1, Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos hp, ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem two_mul_cpow_eq {z : ℂ} (hz : z ≠ 0) (t : ℂ) : (2 * z) ^ t = cexp (t * (log z + Real.log 2)) := by
  rw [show (2 : ℂ) * z = ((2 : ℝ) : ℂ) * z by norm_num, cpow_def_of_ne_zero
    (mul_ne_zero (ofReal_ne_zero.2 two_ne_zero) hz), log_ofReal_mul two_pos hz]
  congr 1; ring

/-- **DLMF 10.32.14**, principal values (`z` in the plane cut along `(−∞, 0]`); the contour is as in
`dlmf_10_32_14_L`, which covers `|ph z| < 3π/2`. -/
theorem dlmf_10_32_14 {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n + 1 / 2) {c : ℝ} {M : ℕ}
    (hcν : c < 1 / 2 - |ν.re|) (hcM : -(M : ℝ) < c) (hM : M = 0 ∨ c < 1 - M) {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1) (h1 : ∀ n < M, ∀ m : ℕ, r < ‖1 / 2 - ν + m + n‖)
    (h2 : ∀ n < M, ∀ m : ℕ, r < ‖1 / 2 + ν + m + n‖) {z : ℂ} (hz : z ∈ slitPlane) :
    besselK ν z = 1 / (2 * π ^ 2 * I) * (π / (2 * z)) ^ (1 / 2 : ℂ) * cexp (-z) * cos (ν * π) *
      (I * (∫ τ : ℝ, Gamma (c + τ * I) * Gamma (1 / 2 - (c + τ * I) - ν) * Gamma (1 / 2 - (c + τ * I) + ν) *
          (2 * z) ^ ((c : ℂ) + τ * I)) +
        ∑ n ∈ Finset.range M, ∮ t in C(-(n : ℂ), r),
          Gamma t * Gamma (1 / 2 - t - ν) * Gamma (1 / 2 - t + ν) * (2 * z) ^ t) := by
  have hz0 := slitPlane_ne_zero hz
  have h := dlmf_10_32_14_L hν hcν hcM hM hr hr1 h1 h2 (w := log z) (by
    rw [log_im]; have := abs_arg_le_pi z; linarith [Real.pi_pos])
  rw [besselKL_log ν hz0, sqrt_pi_div_two_mul_cexp hz, Complex.exp_log hz0] at h
  simp only [two_mul_cpow_eq hz0]
  exact h

end Azurite.DLMF
