/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section17OlverPaths
public import Azurite.Texts.DLMF.Chapter9.Section7Reexp

@[expose] public section

/-!
# DLMF §10.17(v): exponentially-improved expansions

The resurgence (Stieltjes) representation of the Hankel remainder (Boyd 1990; Nemes 2017, eq. (1.4))
is derived from the half-plane representation `halfPlane_repr` (§9.7) in the variable
`u = ζ^{1/2}`, `ζ = −iz`: across the cut `ζ < 0` the normalized function
`U(w) = √(πz/2)e^{−iω}H⁽¹⁾_ν(z)` jumps by `2 cos(νπ) e^{−νπi} e^{−2iω} N₂` (10.11.4 twice), so
`R⁺_ℓ(ν, z) = (−1)^ℓ 2cos(νπ) ζ^{1−ℓ} (1/π)∫₀^∞ y^{2ℓ−1}e^{−2y²} N₂(y²)/(ζ + y²) dy`,
with `N₂(t) = √(πz/2)e^{iω}H⁽²⁾_ν(z)` at `z = −it`. Re-expanding `N₂` (whose remainder has the same
representation) produces the terminants `G_{ℓ−k}(−2iz)` of 10.17.17, and the core estimate of §9.7(v)
gives 10.17.18. Near `z = 0` only a crude bound `|H| ≤ C|z|^{−K}` is needed (Gronwall for the
equation `H_{ww} = (ν² − e^{2w})H` in `w = log z`), since `ℓ ≈ 2|z|` is large.
-/

open Complex Filter Topology Set MeasureTheory Metric
open scoped Real Nat Interval

namespace Azurite.DLMF

/-! ### Continuation across `2πi` -/

/-- 10.11.4 with `m = 1`, all `ν`: `H⁽²⁾_ν(ze^{πi}) = e^{νπi}H⁽¹⁾_ν(z) + 2cos(νπ)H⁽²⁾_ν(z)`. -/
theorem hankelH2L_add_pi (ν w : ℂ) :
    hankelH2L ν (w + π * I) = cexp (ν * π * I) * hankelH1L ν w + 2 * cos (ν * π) * hankelH2L ν w := by
  by_cases h : ∃ n : ℤ, ν = n
  · obtain ⟨n, rfl⟩ := h
    have h8 := dlmf_10_11_8 n w 1
    rw [show w + ((1 : ℤ) : ℂ) * π * I = w + π * I by push_cast; ring] at h8
    rw [h8, show (n : ℂ) * π * I = ((n : ℤ) : ℂ) * π * I from rfl, cexp_int_mul_pi_I,
      show (n : ℂ) * π = ((n : ℤ) : ℂ) * π from rfl]
    have hc : cos (((n : ℤ) : ℂ) * π) = (-1) ^ n := by
      rw [show ((n : ℤ) : ℂ) * π = (((n : ℝ) * π : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cos,
        Real.cos_int_mul_pi]
      push_cast; rfl
    rw [hc, one_mul]; push_cast; ring
  · push Not at h
    have hs : sin (ν * π) ≠ 0 := (sin_mul_pi_ne_zero_iff ν).2 h
    have h4 := dlmf_10_11_4 h w 1
    push_cast at h4
    simp only [one_mul] at h4
    rw [show ν * π = ν * π by ring, show ((1 : ℂ) + 1) * ν * π = 2 * (ν * π) by ring,
      Complex.sin_two_mul] at h4
    apply mul_left_cancel₀ hs
    linear_combination h4

/-- The jump of `U = √(πz/2)e^{−iω}H⁽¹⁾_ν` over one turn:
`U(w + 2πi) − U(w) = 2cos(νπ) e^{−νπi} e^{−2iω} N₂(w)`. -/
theorem hankNorm1L_add_two_pi (ν w : ℂ) :
    hankNorm1L ν (w + 2 * π * I) - hankNorm1L ν w = 2 * cos (ν * π) * cexp (-(ν * π * I)) *
      cexp (-(2 * I * hankelOmega ν (cexp w))) * hankNorm2L ν w := by
  rw [show w + 2 * π * I = (w + π * I) + π * I by ring, hankNorm1L_add_pi]
  unfold hankNorm2L hankNorm1L
  rw [hankelH2L_add_pi, cexp_add_pi_I]
  have hhalf : cexp ((w + π * I) / 2) = cexp (w / 2) * I := by
    rw [show (w + π * I) / 2 = w / 2 + π / 2 * I by ring, Complex.exp_add, cexp_pi_div_two_mul_I]
  have he : cexp (I * hankelOmega ν (-cexp w)) =
      -I * cexp (-(ν * π * I)) * cexp (-(I * hankelOmega ν (cexp w))) := by
    have : cexp (I * hankelOmega ν (-cexp w)) * cexp (π / 2 * I) =
        cexp (-(ν * π * I)) * cexp (-(I * hankelOmega ν (cexp w))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; simp only [hankelOmega]; ring
    rw [cexp_pi_div_two_mul_I] at this
    linear_combination (-I) * this + cexp (I * hankelOmega ν (-cexp w)) * I_sq
  have h1 : cexp (ν * π * I) * cexp (-(ν * π * I)) = 1 := by rw [← Complex.exp_add]; simp
  have h2 : cexp (-(2 * I * hankelOmega ν (cexp w))) * cexp (I * hankelOmega ν (cexp w)) =
      cexp (-(I * hankelOmega ν (cexp w))) := by rw [← Complex.exp_add]; ring_nf
  rw [hhalf, he]
  set P := ((√(π / 2) : ℝ) : ℂ) * cexp (w / 2)
  set E1 := cexp (-(I * hankelOmega ν (cexp w)))
  linear_combination (P * E1 * hankelH1L ν w) * h1 -
    (P * 2 * cos (ν * π) * cexp (-(ν * π * I)) * hankelH2L ν w) * h2 -
    (P * E1 * cexp (ν * π * I) * cexp (-(ν * π * I)) * hankelH1L ν w +
      P * E1 * 2 * cos (ν * π) * cexp (-(ν * π * I)) * hankelH2L ν w) * I_sq


/-! ### Growth near `z = 0` -/

/-- A crude Gronwall bound: if `F′ = G`, `G′ = qF` on `ℂ` with `|q| ≤ Q` for `ℜw ≤ 0`, then on a
half-strip `ℜw ≤ 0`, `α ≤ ℑw ≤ β`, `|F(w)| ≤ B e^{K|ℜw|}`. -/
theorem exists_growth_bound {F G q : ℂ → ℂ} (hF : ∀ w, HasDerivAt F (G w) w)
    (hG : ∀ w, HasDerivAt G (q w * F w) w) {Q : ℝ} (hQ : ∀ w : ℂ, w.re ≤ 0 → ‖q w‖ ≤ Q) (α β : ℝ) :
    ∃ B K : ℝ, ∀ w : ℂ, w.re ≤ 0 → α ≤ w.im → w.im ≤ β → ‖F w‖ ≤ B * Real.exp (K * (-w.re)) := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun w => (hF w).continuousAt
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun w => (hG w).continuousAt
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := α) (b := β)).exists_bound_of_continuousOn
    (f := fun y : ℝ => (F (y * I), G (y * I))) (by fun_prop)
  refine ⟨B, max 1 Q, fun w hw h1 h2 => ?_⟩
  set y := w.im
  set V : ℝ → ℂ × ℂ := fun s => (F (y * I - s), G (y * I - s))
  have hV : ∀ s : ℝ, HasDerivAt V (-(G (y * I - s)), -(q (y * I - s) * F (y * I - s))) s := fun s => by
    have hd : HasDerivAt (fun s : ℝ => (y : ℂ) * I - s) (-1) s := by
      simpa using ((hasDerivAt_id s).ofReal_comp).const_sub ((y : ℂ) * I)
    have h1 := (hF _).comp s hd
    have h2 := (hG _).comp s hd
    simp only [mul_neg, mul_one] at h1 h2
    exact h1.prodMk h2
  have hX : 0 ≤ -w.re := by linarith
  have hb := norm_le_gronwallBound_of_norm_deriv_right_le (f := V) (a := 0) (b := -w.re)
    (δ := B) (K := max 1 Q) (ε := 0)
    (fun s _ => (hV s).continuousAt.continuousWithinAt) (fun s _ => (hV s).hasDerivWithinAt)
    (by simpa [V] using hB y ⟨h1, h2⟩) (fun s hs => by
      have hre : (y * I - (s : ℂ)).re ≤ 0 := by simp; linarith [hs.1]
      have hq := hQ _ hre
      rw [Prod.norm_def, Prod.norm_def, add_zero, norm_neg, norm_neg, norm_mul]
      simp only [V]
      refine max_le ?_ ?_
      · exact (le_max_right _ _).trans (le_mul_of_one_le_left (le_max_of_le_left (norm_nonneg _))
          (le_max_left _ _))
      · calc ‖q (y * I - s)‖ * ‖F (y * I - s)‖ ≤ max 1 Q * ‖F (y * I - s)‖ :=
              mul_le_mul_of_nonneg_right (hq.trans (le_max_right _ _)) (norm_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
    (-w.re) ⟨hX, le_rfl⟩
  rw [gronwallBound_ε0, sub_zero] at hb
  have hw : (y : ℂ) * I - ((-w.re : ℝ) : ℂ) = w := by
    apply Complex.ext <;> simp [y]
  calc ‖F w‖ ≤ ‖V (-w.re)‖ := by
        simp only [V, hw, Prod.norm_def]; exact le_max_left _ _
    _ ≤ _ := hb

/-- `∂_w H⁽¹⁾_ν(eʷ)`. -/
noncomputable def hankelH1LD (ν w : ℂ) : ℂ := ν * hankelH1L ν w - cexp w * hankelH1L (ν + 1) w

theorem hasDerivAt_hankelH1L (ν w : ℂ) : HasDerivAt (hankelH1L ν) (hankelH1LD ν w) w := by
  have := ((differentiable_hankelH1L ν) w).hasDerivAt
  rwa [hankelH1L_deriv] at this

/-- Bessel's equation in `w = log z`: `H_{ww} = (ν² − e^{2w})H`. -/
theorem hasDerivAt_hankelH1LD (ν w : ℂ) :
    HasDerivAt (hankelH1LD ν) ((ν ^ 2 - cexp w ^ 2) * hankelH1L ν w) w := by
  have h1 := hasDerivAt_hankelH1L (ν + 1) w
  have h0 := hasDerivAt_hankelH1L ν w
  have := ((h0.const_mul ν).sub ((Complex.hasDerivAt_exp w).mul h1))
  refine this.congr_deriv ?_
  have hr := hankelH1L_rec ν w
  simp only [hankelH1LD]
  linear_combination (cexp w) * hr

/-- `|√(πz/2)e^{−iω}H⁽¹⁾_ν(z)| ≤ B|z|^{−K}` on `|z| ≤ 1`, `α ≤ ph z ≤ β`. -/
theorem exists_hankNorm1L_growth (ν : ℂ) (α β : ℝ) :
    ∃ B K : ℝ, ∀ w : ℂ, w.re ≤ 0 → α ≤ w.im → w.im ≤ β →
      ‖hankNorm1L ν w‖ ≤ B * Real.exp (K * (-w.re)) := by
  obtain ⟨B, K, hb⟩ := exists_growth_bound (hasDerivAt_hankelH1L ν) (hasDerivAt_hankelH1LD ν)
    (Q := ‖ν‖ ^ 2 + 1) (fun w hw => by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, norm_pow, Complex.norm_exp]
      have : Real.exp w.re ^ 2 ≤ 1 := pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 hw)
      linarith) α β
  set c : ℝ := Real.exp (1 + ‖ν‖ * π / 2 + π / 4)
  refine ⟨√(π / 2) * c * B, K, fun w hw h1 h2 => ?_⟩
  have hE : ‖cexp (-(I * hankelOmega ν (cexp w)))‖ ≤ c := by
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_neg, norm_mul, norm_I, one_mul, hankelOmega]
    refine (norm_sub_le _ _).trans ?_
    have h3 := norm_sub_le (cexp w) ((ν : ℂ) * π / 2)
    have h4 : ‖cexp w‖ ≤ 1 := by rw [Complex.norm_exp]; exact Real.exp_le_one_iff.2 hw
    have h5 : ‖(ν : ℂ) * π / 2‖ = ‖ν‖ * π / 2 := by
      rw [norm_div, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
    have h6 : ‖(π : ℂ) / 4‖ = π / 4 := by
      rw [norm_div, norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
    linarith
  have hh : ‖cexp (w / 2)‖ ≤ 1 := by
    rw [Complex.norm_exp]; exact Real.exp_le_one_iff.2 (by simp; linarith)
  rw [hankNorm1L, norm_mul, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have := hb w hw h1 h2
  have hB0 : 0 ≤ B * Real.exp (K * (-w.re)) := (norm_nonneg _).trans this
  calc √(π / 2) * ‖cexp (w / 2)‖ * ‖cexp (-(I * hankelOmega ν (cexp w)))‖ * ‖hankelH1L ν w‖
      ≤ √(π / 2) * 1 * c * (B * Real.exp (K * (-w.re))) := by gcongr
    _ = _ := by ring


/-! ### The remainder on the sector `−½π ≤ ph z ≤ 3π/2` -/

theorem hankS_add_two_pi (ν : ℂ) (N : ℕ) (v : ℂ) : hankS ν N (v + 2 * π * I) = hankS ν N v := by
  unfold hankS
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show -(k : ℂ) * (v + 2 * π * I) = -(k : ℂ) * v + ((-k : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The jump of `R⁺_N` over one turn. -/
theorem hankRem1_add_two_pi (ν : ℂ) (N : ℕ) (v : ℂ) :
    hankRem1 ν N (v + 2 * π * I) - hankRem1 ν N v = 2 * cos (ν * π) * cexp (-(ν * π * I)) *
      cexp (-(2 * I * hankelOmega ν (cexp v))) * hankNorm2L ν v := by
  rw [hankRem1, hankRem1, hankS_add_two_pi, ← hankNorm1L_add_two_pi]; ring

/-- Uniform bound `|R⁺_N(ν, z)| ≤ C|z|^{−N}` for `|z| ≥ 1`, `−½π ≤ ph z ≤ 3π/2`. -/
theorem exists_hankRem1_bound_sector (ν : ℂ) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, 0 ≤ w.re →
    -(π / 2) ≤ w.im → w.im ≤ 3 * π / 2 → ‖hankRem1 ν N w‖ ≤ C * Real.exp (-(N * w.re)) := by
  have hπ := Real.pi_pos
  obtain ⟨C0, R0, h0⟩ := hankelH1_expansion ν (δ := π / 2) (by positivity) le_rfl N
  have hRc : Continuous (hankRem1 ν N) :=
    continuous_iff_continuousAt.2 fun w => (hasDerivAt_hankRem1 ν N w).continuousAt
  obtain ⟨M, hM⟩ := (isCompact_Icc.reProdIm (isCompact_Icc (a := -(π / 2)) (b := 3 * π / 2))
    (s := Icc (0 : ℝ) (max R0 0))).exists_bound_of_continuousOn hRc.continuousOn
  refine ⟨max (max C0 0) (max M 0 * Real.exp (N * max R0 0)), by positivity, fun w hre h1 h2 => ?_⟩
  have hE := Real.exp_pos (-(N * w.re))
  rcases le_or_gt (max R0 0) w.re with hR | hR
  · have := h0 w (by linarith) (by linarith) ((le_max_left _ _).trans hR)
    refine this.trans ?_
    gcongr
    exact (le_max_left _ _).trans (le_max_left _ _)
  · have hm := hM w ⟨⟨hre, hR.le⟩, ⟨h1, h2⟩⟩
    refine hm.trans ?_
    calc M ≤ max M 0 * 1 := by rw [mul_one]; exact le_max_left _ _
      _ ≤ max M 0 * (Real.exp (N * max R0 0) * Real.exp (-(N * w.re))) := by
          gcongr
          rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
      _ ≤ _ := by
          rw [← mul_assoc]; gcongr; exact le_max_right _ _

/-- `w(u) = 2 log u + ½πi`, so that `z = e^{w(u)} = iu²` and `ζ = −iz = u²`. -/
noncomputable def hankWOf (u : ℂ) : ℂ := 2 * log u + π / 2 * I

theorem cexp_hankWOf {u : ℂ} (hu : u ≠ 0) : cexp (hankWOf u) = I * u ^ 2 := by
  rw [hankWOf, Complex.exp_add, show 2 * log u = log u + log u by ring, Complex.exp_add,
    Complex.exp_log hu, cexp_pi_div_two_mul_I]; ring

theorem re_hankWOf (u : ℂ) : (hankWOf u).re = 2 * Real.log ‖u‖ := by
  simp [hankWOf, log_re]

theorem im_hankWOf (u : ℂ) : (hankWOf u).im = 2 * arg u + π / 2 := by
  simp [hankWOf, log_im]

theorem im_hankWOf_mem {u : ℂ} (hu : 0 ≤ u.re) :
    -(π / 2) ≤ (hankWOf u).im ∧ (hankWOf u).im ≤ 3 * π / 2 := by
  have := abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hu)
  rw [im_hankWOf]; constructor <;> linarith

/-- `ψ(u) = u (u²)^{N−1} R⁺_N(ν, iu²)`. -/
noncomputable def hankPsi (ν : ℂ) (N : ℕ) (u : ℂ) : ℂ :=
  u * (u ^ 2) ^ (N - 1) * hankRem1 ν N (hankWOf u)

theorem hankPsi_bound (ν : ℂ) {N : ℕ} (hN : 1 ≤ N) : ∃ C : ℝ, ∀ u : ℂ, 0 ≤ u.re → 1 ≤ ‖u‖ →
    ‖hankPsi ν N u‖ ≤ C / ‖u‖ := by
  obtain ⟨C, hC, hb⟩ := exists_hankRem1_bound_sector ν N
  refine ⟨C, fun u hu h1 => ?_⟩
  have hu0 : 0 < ‖u‖ := by linarith
  have hre : 0 ≤ (hankWOf u).re := by
    rw [re_hankWOf]; have := Real.log_nonneg h1; linarith
  obtain ⟨hi1, hi2⟩ := im_hankWOf_mem hu
  have hR := hb _ hre hi1 hi2
  rw [re_hankWOf, show -((N : ℝ) * (2 * Real.log ‖u‖)) = ((2 * N : ℕ) : ℝ) * (-Real.log ‖u‖) by
    push_cast; ring, Real.exp_natCast_mul, Real.exp_neg, Real.exp_log hu0] at hR
  rw [hankPsi, norm_mul, norm_mul, norm_pow, norm_pow]
  calc ‖u‖ * (‖u‖ ^ 2) ^ (N - 1) * ‖hankRem1 ν N (hankWOf u)‖
      ≤ ‖u‖ * (‖u‖ ^ 2) ^ (N - 1) * (C * (‖u‖⁻¹) ^ (2 * N)) := by gcongr
    _ = C / ‖u‖ := by
        rw [← pow_mul, inv_pow, show 2 * N = 2 * (N - 1) + 2 by omega, pow_add]
        field_simp


theorem mem_slitPlane_of_closedRHP {u : ℂ} (hu : 0 ≤ u.re) (h0 : u ≠ 0) : u ∈ slitPlane := by
  rcases hu.lt_or_eq with h | h
  · exact mem_slitPlane_of_hank_re h
  · refine mem_slitPlane_iff.2 (Or.inr fun him => h0 ?_)
    apply Complex.ext <;> simp [← h, him]

theorem differentiableAt_hankPsi (ν : ℂ) (N : ℕ) {u : ℂ} (hu : u ∈ slitPlane) :
    DifferentiableAt ℂ (hankPsi ν N) u := by
  have hw : DifferentiableAt ℂ hankWOf u :=
    ((differentiableAt_id.clog hu).const_mul 2).add_const _
  have hR : DifferentiableAt ℂ (fun u => hankRem1 ν N (hankWOf u)) u :=
    (hasDerivAt_hankRem1 ν N _).differentiableAt.comp u hw
  exact (differentiableAt_id.mul ((differentiableAt_id.pow 2).pow _)).mul hR

theorem norm_hankS_le_of_re (ν : ℂ) (N : ℕ) {w : ℂ} :
    ‖hankS ν N w‖ ≤ ∑ k ∈ Finset.range N, ‖hankelA ν k‖ * Real.exp (-(k * w.re)) := by
  unfold hankS
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => le_of_eq ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_I, one_pow, one_mul, Complex.norm_exp]
  simp

/-- Continuity of `ψ` at `u = 0`, for `N` large. -/
theorem exists_hankPsi_continuousOn (ν : ℂ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ContinuousOn (hankPsi ν N) closedRHP := by
  obtain ⟨B, K, hB⟩ := exists_hankNorm1L_growth ν (-(π / 2)) (3 * π / 2)
  refine ⟨⌈K⌉₊ + 1, fun N hN u hu => ?_⟩
  have hK : K ≤ ⌈K⌉₊ := Nat.le_ceil K
  have hN1 : 1 ≤ N := by omega
  have hNK : (⌈K⌉₊ : ℝ) + 1 ≤ N := by exact_mod_cast hN
  rcases eq_or_ne u 0 with rfl | h0
  · -- the bound near `0`
    set p : ℝ := 2 * N - 1 - 2 * K
    have hp : 0 < p := by simp only [p]; linarith
    set A : ℝ := ∑ k ∈ Finset.range N, ‖hankelA ν k‖
    have hA : 0 ≤ A := Finset.sum_nonneg fun k _ => norm_nonneg _
    have hb : ∀ u : ℂ, 0 ≤ u.re → ‖u‖ ≤ 1 → ‖hankPsi ν N u‖ ≤ |B| * ‖u‖ ^ p + A * ‖u‖ := by
      intro u hu1 hu2
      rcases eq_or_ne u 0 with rfl | hu0
      · simp [hankPsi, Real.zero_rpow hp.ne']
      have hn := norm_pos_iff.2 hu0
      have hre : (hankWOf u).re ≤ 0 := by
        rw [re_hankWOf]; have := Real.log_nonpos hn.le hu2; linarith
      obtain ⟨hi1, hi2⟩ := im_hankWOf_mem hu1
      have hU := hB _ hre hi1 hi2
      rw [re_hankWOf, show K * -(2 * Real.log ‖u‖) = Real.log ‖u‖ * (-2 * K) by ring,
        ← Real.rpow_def_of_pos hn] at hU
      have hS := norm_hankS_le_of_re ν N (w := hankWOf u)
      rw [hankPsi, norm_mul, norm_mul, norm_pow, norm_pow, ← pow_mul, hankRem1]
      have hpow : ‖u‖ * ‖u‖ ^ (2 * (N - 1)) = ‖u‖ ^ (2 * N - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [hpow]
      have h1 : ‖u‖ ^ (2 * N - 1) * ‖hankNorm1L ν (hankWOf u)‖ ≤ |B| * ‖u‖ ^ p := by
        calc ‖u‖ ^ (2 * N - 1) * ‖hankNorm1L ν (hankWOf u)‖
            ≤ ‖u‖ ^ (2 * N - 1) * (|B| * ‖u‖ ^ (-2 * K)) := by
              gcongr; exact hU.trans (by gcongr; exact le_abs_self B)
          _ = |B| * ‖u‖ ^ p := by
              rw [← Real.rpow_natCast, mul_left_comm, ← Real.rpow_add hn]
              congr 2; simp only [p]; push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * N)]; ring
      have h2 : ‖u‖ ^ (2 * N - 1) * ‖hankS ν N (hankWOf u)‖ ≤ A * ‖u‖ := by
        refine (mul_le_mul_of_nonneg_left hS (by positivity)).trans ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' := Finset.mem_range.1 hk
        rw [re_hankWOf, show -((k : ℝ) * (2 * Real.log ‖u‖)) = ((2 * k : ℕ) : ℝ) * (-Real.log ‖u‖)
          by push_cast; ring, Real.exp_natCast_mul, Real.exp_neg, Real.exp_log hn, inv_pow]
        have : ‖u‖ ^ (2 * N - 1) * (‖u‖ ^ (2 * k))⁻¹ ≤ ‖u‖ := by
          rw [show 2 * N - 1 = (2 * N - 1 - 2 * k) + 2 * k by omega, pow_add,
            mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
          simpa using pow_le_of_le_one hn.le hu2 (by omega : 2 * N - 1 - 2 * k ≠ 0)
        nlinarith [norm_nonneg (hankelA ν k)]
      calc ‖u‖ ^ (2 * N - 1) * ‖hankNorm1L ν (hankWOf u) - hankS ν N (hankWOf u)‖
          ≤ ‖u‖ ^ (2 * N - 1) * (‖hankNorm1L ν (hankWOf u)‖ + ‖hankS ν N (hankWOf u)‖) := by
            gcongr; exact norm_sub_le _ _
        _ ≤ _ := by linarith
    have h00 : hankPsi ν N 0 = 0 := by simp [hankPsi]
    rw [ContinuousWithinAt, h00]
    have hg : Tendsto (fun u : ℂ => |B| * ‖u‖ ^ p + A * ‖u‖) (𝓝[closedRHP] 0) (𝓝 0) := by
      have hc : Continuous fun u : ℂ => |B| * ‖u‖ ^ p + A * ‖u‖ :=
        (continuous_const.mul (continuous_norm.rpow_const fun _ => Or.inr hp.le)).add
          (continuous_const.mul continuous_norm)
      have := hc.tendsto 0
      simp only [norm_zero, Real.zero_rpow hp.ne', mul_zero, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (closedBall_mem_nhds (0 : ℂ) one_pos)]
      with u hu1 hu2
    exact hb u hu1 (by simpa using hu2)
  · exact (differentiableAt_hankPsi ν N (mem_slitPlane_of_closedRHP hu h0)).continuousAt.continuousWithinAt


theorem log_neg_ofReal_mul_I {y : ℝ} (hy : 0 < y) :
    log (((-y : ℝ) : ℂ) * I) = Real.log y - π / 2 * I := by
  have : ((-y : ℝ) : ℂ) * I = cexp (Real.log y - π / 2 * I) := by
    rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, cexp_pi_div_two_mul_I, ← ofReal_exp,
      Real.exp_log hy, inv_I]; push_cast; ring
  rw [this, log_exp] <;> simp <;> linarith [Real.pi_pos]

theorem cexp_two_log_sub {y : ℝ} (hy : 0 < y) :
    cexp (2 * (Real.log y : ℂ) - π / 2 * I) = -I * ((y ^ 2 : ℝ) : ℂ) := by
  rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, cexp_pi_div_two_mul_I, inv_I,
    show 2 * (Real.log y : ℂ) = ((2 * Real.log y : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_exp, show 2 * Real.log y = Real.log (y ^ 2) by rw [Real.log_pow]; push_cast; ring,
    Real.exp_log (by positivity)]
  ring

/-- On `z = −iy²`: `e^{−νπi} e^{−2iω} = i e^{−2y²}`. -/
theorem cexp_jump_factor (ν : ℂ) {y : ℝ} (hy : 0 < y) :
    cexp (-(ν * π * I)) * cexp (-(2 * I * hankelOmega ν (cexp (2 * Real.log y - π / 2 * I)))) =
      I * (Real.exp (-2 * y ^ 2) : ℂ) := by
  rw [cexp_two_log_sub hy, ← Complex.exp_add]
  have : -(ν * π * I) + -(2 * I * hankelOmega ν (-I * ((y ^ 2 : ℝ) : ℂ))) =
      ((-2 * y ^ 2 : ℝ) : ℂ) + π / 2 * I := by
    simp only [hankelOmega]; push_cast; ring_nf; rw [I_sq]; ring
  rw [this, Complex.exp_add, cexp_pi_div_two_mul_I, ← ofReal_exp]; ring


/-- The boundary integrand of the half-plane representation, symmetrized. -/
theorem hankPsi_pair (ν : ℂ) (M : ℕ) {ζ : ℂ} (hζ : ζ ∈ slitPlane) {y : ℝ} (hy : 0 < y) :
    hankPsi ν (M + 1) (y * I) / (ζ + (y : ℂ) ^ 2) +
        hankPsi ν (M + 1) (((-y : ℝ) : ℂ) * I) / (ζ + ((-y : ℝ) : ℂ) ^ 2) =
      π * ((-1) ^ (M + 1) * (2 * cos (ν * π)) *
        (((y ^ (2 * (M + 1) - 1) * Real.exp (-2 * y ^ 2) / π : ℝ) : ℂ) *
          hankNorm2L ν (2 * Real.log y - π / 2 * I) / (ζ + (y : ℂ) ^ 2))) := by
  have hw1 : hankWOf ((y : ℂ) * I) = (2 * Real.log y - π / 2 * I) + 2 * π * I := by
    rw [hankWOf, log_ofReal_mul_I hy]; ring
  have hw2 : hankWOf (((-y : ℝ) : ℂ) * I) = 2 * Real.log y - π / 2 * I := by
    rw [hankWOf, log_neg_ofReal_mul_I hy]; ring
  have hJ := hankRem1_add_two_pi ν (M + 1) (2 * Real.log y - π / 2 * I)
  have hF := cexp_jump_factor ν hy
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hD := add_sq_ne_zero_of_slit hζ y
  simp only [hankPsi, hw1, hw2, show 2 * (M + 1) - 1 = 2 * M + 1 by omega, Nat.add_sub_cancel]
  rw [show ((-y : ℝ) : ℂ) ^ 2 = (y : ℂ) ^ 2 by push_cast; ring, ofReal_div, ofReal_mul, ofReal_pow,
    show ((-y : ℝ) : ℂ) * I = -((y : ℂ) * I) by push_cast; ring]
  generalize hankRem1 ν (M + 1) ((2 * (Real.log y : ℂ) - π / 2 * I) + 2 * π * I) = R1 at hJ ⊢
  generalize hankRem1 ν (M + 1) (2 * (Real.log y : ℂ) - π / 2 * I) = R0 at hJ ⊢
  generalize hankNorm2L ν (2 * (Real.log y : ℂ) - π / 2 * I) = N2 at hJ ⊢
  generalize cexp (-(ν * π * I)) = Ea at hJ hF
  generalize cexp (-(2 * I * hankelOmega ν (cexp (2 * (Real.log y : ℂ) - π / 2 * I)))) = Eb at hJ hF
  generalize cos (ν * π) = c at hJ ⊢
  generalize ((Real.exp (-2 * y ^ 2) : ℝ) : ℂ) = e at hF ⊢
  have hsq : ((y : ℂ) * I) ^ 2 = -(y : ℂ) ^ 2 := by rw [mul_pow, I_sq]; ring
  rw [neg_sq, hsq]
  field_simp
  linear_combination (y * I * (-(y : ℂ) ^ 2) ^ M) * hJ +
    (2 * y * (-(y : ℂ) ^ 2) ^ M * I * c * N2) * hF + (2 * y * (-(y : ℂ) ^ 2) ^ M * c * N2 * e) * I_sq


/-- **Boyd's representation** (Nemes 2017, (1.4), in Hankel form): for `N` large and
`−½π < ph z < 3π/2`, with `ζ = −iz`,
`ζ^{N−1} R⁺_N(ν, z) = (−1)^N 2cos(νπ) (1/π)∫₀^∞ y^{2N−1}e^{−2y²} N₂(y²)/(ζ + y²) dy`,
`N₂(t) = √(πz/2)e^{iω}H⁽²⁾_ν(z)` at `z = −it`. -/
theorem hankRem1_boyd (ν : ℂ) : ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → ∀ w : ℂ,
    -(π / 2) < w.im → w.im < 3 * π / 2 →
      (-I * cexp w) ^ (N - 1) * hankRem1 ν N w = (-1) ^ N * (2 * cos (ν * π)) *
        ∫ y in Ioi (0 : ℝ), ((y ^ (2 * N - 1) * Real.exp (-2 * y ^ 2) / π : ℝ) : ℂ) *
          hankNorm2L ν (2 * Real.log y - π / 2 * I) / (-I * cexp w + (y : ℂ) ^ 2) := by
  obtain ⟨N0, hN0⟩ := exists_hankPsi_continuousOn ν
  refine ⟨max N0 1, le_max_right _ _, fun N hN w h1 h2 => ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hc := hN0 N ((le_max_left _ _).trans hN)
  have hd : DifferentiableOn ℂ (hankPsi ν N) openRHP := fun u hu =>
    (differentiableAt_hankPsi ν N (mem_slitPlane_of_hank_re hu)).differentiableWithinAt
  obtain ⟨C, hC⟩ := hankPsi_bound ν hN1
  set a : ℂ := (w - π / 2 * I) / 2
  have ha1 : -π < a.im := by simp [a]; linarith [Real.pi_pos]
  have ha2 : a.im ≤ π := by simp [a]; linarith [Real.pi_pos]
  set u := cexp a
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have hure : 0 < u.re := by
    rw [Complex.exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩) <;> simp [a] <;> linarith
  have hwu : hankWOf u = w := by rw [hankWOf, log_exp ha1 ha2]; simp only [a]; ring
  have hu2 : u ^ 2 = -I * cexp w := by
    rw [← Complex.exp_natCast_mul]
    rw [show ((2 : ℕ) : ℂ) * a = w + -(π / 2 * I) by simp only [a]; push_cast; ring, Complex.exp_add,
      Complex.exp_neg, cexp_pi_div_two_mul_I, inv_I]; ring
  have hζ : u ^ 2 ∈ slitPlane := by
    rw [← Complex.exp_natCast_mul]
    refine mem_slitPlane_cexp ?_ ?_ <;> simp [a] <;> linarith [Real.pi_pos]
  have h := halfPlane_repr hc hd hC hure
  rw [integral_eq_integral_Ioi_add_neg (integrable_repr_integrand hc hC hure)] at h
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hpt : ∀ y ∈ Ioi (0 : ℝ), hankPsi ν (M + 1) (y * I) / (u ^ 2 + (y : ℂ) ^ 2) +
      hankPsi ν (M + 1) (((-y : ℝ) : ℂ) * I) / (u ^ 2 + ((-y : ℝ) : ℂ) ^ 2) =
      π * ((-1) ^ (M + 1) * (2 * cos (ν * π)) *
        (((y ^ (2 * (M + 1) - 1) * Real.exp (-2 * y ^ 2) / π : ℝ) : ℂ) *
          hankNorm2L ν (2 * Real.log y - π / 2 * I) / (u ^ 2 + (y : ℂ) ^ 2))) := fun y hy =>
    hankPsi_pair ν M hζ hy
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, integral_const_mul] at h
  rw [hankPsi, hwu, hu2] at h
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [Nat.add_sub_cancel, ← hu2]
  rw [← hu2, Nat.add_sub_cancel] at h
  apply mul_left_cancel₀ hu0
  rw [← mul_assoc, h]
  field_simp


/-! ### The re-expansion with complex densities (§9.7(v) machinery) -/

/-- **The core estimate.** For a complex density `κ` of mass `M = ∫|κ|` on `(0, ∞)`, `Φ(t) = ∫ κ(s)/(t + s²) ds`,
`N ≥ 1` and `ζ` off `(−∞, 0]`:
`|∫₀^∞ y^{2N+1} e^{−2y²} Φ(y²)/(ζ + y²) dy| ≤ (M/|ζ|)(Γ(N)/2^{N+1} + |A_N(ζ)|)`. -/
theorem norm_reexp_core_le_c {κ : ℝ → ℂ}
    (hκi : IntegrableOn κ (Ioi 0)) (hκc : ContinuousOn κ (Ioi 0)) {ζ : ℂ} (hζ : ζ ∈ slitPlane)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖∫ y in Ioi (0 : ℝ), ((y ^ (2 * N + 1) * Real.exp (-2 * y ^ 2) : ℝ) : ℂ) *
        (∫ s in Ioi (0 : ℝ), κ s / ((y : ℂ) ^ 2 + (s : ℂ) ^ 2)) / (ζ + (y : ℂ) ^ 2)‖ ≤
      (∫ s in Ioi (0 : ℝ), ‖κ s‖) / ‖ζ‖ * (Real.Gamma N / (2 * 2 ^ N) + ‖reexpA N ζ‖) := by
  have hζ0 := slitPlane_ne_zero hζ
  have hn := norm_pos_iff.2 hζ0
  have hM : 0 ≤ ∫ s in Ioi (0 : ℝ), ‖κ s‖ :=
    setIntegral_nonneg measurableSet_Ioi fun s _ => norm_nonneg _
  have hG : 0 ≤ Real.Gamma N / (2 * 2 ^ N) := by
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < N by exact_mod_cast hN); positivity
  -- `|Φ(y²)| ≤ M/y²`
  have hΦ : ∀ y : ℝ, 0 < y → ‖∫ s in Ioi (0 : ℝ), κ s / ((y : ℂ) ^ 2 + (s : ℂ) ^ 2)‖ ≤
      (∫ s in Ioi (0 : ℝ), ‖κ s‖) / y ^ 2 := fun y hy => by
    rw [← integral_div]
    refine norm_integral_le_of_norm_le (hκi.norm.div_const _)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_))
    have hs0 : (0 : ℝ) < s := hs
    rw [show (y : ℂ) ^ 2 + (s : ℂ) ^ 2 = ((y ^ 2 + s ^ 2 : ℝ) : ℂ) by push_cast; ring, norm_div,
      norm_real, Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (by nlinarith [sq_nonneg s])
  rcases le_or_gt 0 ζ.re with hre | hre
  · -- `ℜζ ≥ 0`: `|ζ + y²| ≥ |ζ|`
    have hb : ∀ y ∈ Ioi (0 : ℝ), ‖((y ^ (2 * N + 1) * Real.exp (-2 * y ^ 2) : ℝ) : ℂ) *
        (∫ s in Ioi (0 : ℝ), κ s / ((y : ℂ) ^ 2 + (s : ℂ) ^ 2)) / (ζ + (y : ℂ) ^ 2)‖ ≤
        (∫ s in Ioi (0 : ℝ), ‖κ s‖) / ‖ζ‖ * (y ^ (2 * N - 1) * Real.exp (-2 * y ^ 2)) := by
      intro y hy
      have hy0 : (0 : ℝ) < y := hy
      have hl := norm_add_ofReal_sq_ge hre y
      rw [norm_div, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
      have hy2 : y ^ (2 * N + 1) = y ^ (2 * N - 1) * y ^ 2 := by
        rw [← pow_add]; congr 1; omega
      rw [div_le_iff₀ (hn.trans_le hl)]
      calc y ^ (2 * N + 1) * Real.exp (-2 * y ^ 2) *
            ‖∫ s in Ioi (0 : ℝ), κ s / ((y : ℂ) ^ 2 + (s : ℂ) ^ 2)‖
          ≤ y ^ (2 * N + 1) * Real.exp (-2 * y ^ 2) * ((∫ s in Ioi (0 : ℝ), ‖κ s‖) / y ^ 2) := by
            gcongr; exact hΦ y hy0
        _ = (∫ s in Ioi (0 : ℝ), ‖κ s‖) / ‖ζ‖ * (y ^ (2 * N - 1) * Real.exp (-2 * y ^ 2)) * ‖ζ‖ := by
            rw [hy2]; field_simp
        _ ≤ _ := by gcongr
    refine (norm_integral_le_of_norm_le ((integrableOn_gauss_nat hN).const_mul _)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hb))).trans ?_
    rw [MeasureTheory.integral_const_mul, integral_gauss_nat hN]
    gcongr
    linarith [norm_nonneg (reexpA N ζ)]
  · -- `ℜζ < 0`: partial fractions and Fubini
    obtain ⟨c₀, hc₀, hlow⟩ := exists_norm_add_sq_ge hζ
    set f : ℝ → ℂ := fun y => ((y ^ (2 * N + 1) * Real.exp (-2 * y ^ 2) : ℝ) : ℂ) with hf
    set F : ℝ → ℝ → ℂ := fun y s => f y * κ s / (((y : ℂ) ^ 2 + (s : ℂ) ^ 2) * (ζ + (y : ℂ) ^ 2))
      with hF
    have h1 : ∫ y in Ioi (0 : ℝ), f y *
        (∫ s in Ioi (0 : ℝ), κ s / ((y : ℂ) ^ 2 + (s : ℂ) ^ 2)) / (ζ + (y : ℂ) ^ 2) =
        ∫ y in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), F y s := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
      rw [← MeasureTheory.integral_const_mul, ← integral_div]
      congr 1; ext s; simp only [hF]; rw [mul_div_assoc', div_div]
    have hint : Integrable (Function.uncurry F)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hB := ((integrableOn_gauss_nat hN).integrable.div_const c₀).mul_prod hκi.norm
      rw [Measure.prod_restrict] at hB ⊢
      refine hB.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
        intro q hq
        obtain ⟨hq1, hq2⟩ := hq
        have hq1' : (0 : ℝ) < q.1 := hq1
        have hq2' : (0 : ℝ) < q.2 := hq2
        have cκ : ContinuousWithinAt (fun q : ℝ × ℝ => κ q.2) (Ioi 0 ×ˢ Ioi 0) q :=
          (hκc.comp continuous_snd.continuousOn
            fun (w : ℝ × ℝ) (hw : w ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) => hw.2) q ⟨hq1, hq2⟩
        have hd1 : (q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2 ≠ 0 := by
          rw [show (q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2 = ((q.1 ^ 2 + q.2 ^ 2 : ℝ) : ℂ) by push_cast; ring]
          exact ofReal_ne_zero.2 (by positivity)
        have hd := mul_ne_zero hd1 (add_sq_ne_zero_of_slit hζ q.1)
        have cf : Continuous fun q : ℝ × ℝ => f q.1 := by simp only [hf]; fun_prop
        have cD : Continuous fun q : ℝ × ℝ =>
            ((q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2) * (ζ + (q.1 : ℂ) ^ 2) := by fun_prop
        simp only [Function.uncurry_def, hF]
        exact (cf.continuousWithinAt.mul cκ).div
          cD.continuousWithinAt hd
      · rw [ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)]
        refine Eventually.of_forall fun q hq => ?_
        obtain ⟨hq1, hq2⟩ := hq
        have hy : (0 : ℝ) < q.1 := hq1
        have hs : (0 : ℝ) < q.2 := hq2
        simp only [Function.uncurry_def, hF, hf]
        rw [show (q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2 = ((q.1 ^ 2 + q.2 ^ 2 : ℝ) : ℂ) by push_cast; ring,
          norm_div, norm_mul, norm_mul, norm_real, norm_real,
          Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity)]
        have hl := hlow q.1
        have hy2 : q.1 ^ (2 * N + 1) = q.1 ^ (2 * N - 1) * q.1 ^ 2 := by
          rw [← pow_add]; congr 1; omega
        rw [div_le_iff₀ (mul_pos (by positivity) (hc₀.trans_le (hlow q.1))), hy2]
        have hE := Real.exp_pos (-2 * q.1 ^ 2)
        have h3 : q.1 ^ 2 * c₀ ≤ (q.1 ^ 2 + q.2 ^ 2) * ‖ζ + (q.1 : ℂ) ^ 2‖ := by
          nlinarith [sq_nonneg q.2, norm_nonneg (ζ + (q.1 : ℂ) ^ 2)]
        calc q.1 ^ (2 * N - 1) * q.1 ^ 2 * Real.exp (-2 * q.1 ^ 2) * ‖κ q.2‖
            = q.1 ^ (2 * N - 1) * Real.exp (-2 * q.1 ^ 2) / c₀ * ‖κ q.2‖ * (q.1 ^ 2 * c₀) := by
              field_simp
          _ ≤ _ := by gcongr
    rw [h1, integral_integral_swap hint]
    have hsq : ∀ s : ℝ, 0 < s → ‖ζ‖ ≤ ‖ζ - (s : ℂ) ^ 2‖ := fun s hs => by
      have h1 : ‖ζ‖ ^ 2 ≤ ‖ζ - (s : ℂ) ^ 2‖ ^ 2 := by
        rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
        simp only [sub_re, sub_im, ← ofReal_pow, ofReal_re, ofReal_im, sub_zero]
        nlinarith [sq_nonneg s]
      exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h1
    have hin : ∀ s : ℝ, 0 < s → ∫ y in Ioi (0 : ℝ), F y s =
        κ s / (ζ - (s : ℂ) ^ 2) * (reexpA N ((s : ℂ) ^ 2) - reexpA N ζ) := fun s hs => by
      have hs2 : (s : ℂ) ^ 2 ∈ slitPlane := by
        rw [← ofReal_pow]; exact Complex.ofReal_mem_slitPlane.2 (by positivity)
      have hne : ζ - (s : ℂ) ^ 2 ≠ 0 := fun h => by
        have := hsq s hs; rw [h, norm_zero] at this; linarith
      rw [reexpA, reexpA, ← integral_sub (integrableOn_gauss_div hs2) (integrableOn_gauss_div hζ),
        ← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
      have hd1 : (s : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := add_sq_ne_zero_of_slit hs2 y
      have hd2 := add_sq_ne_zero_of_slit hζ y
      simp only [hF, hf]
      rw [show (y : ℂ) ^ 2 + (s : ℂ) ^ 2 = (s : ℂ) ^ 2 + (y : ℂ) ^ 2 by ring]
      field_simp
      ring
    have hbd : ∀ s ∈ Ioi (0 : ℝ), ‖∫ y in Ioi (0 : ℝ), F y s‖ ≤
        ‖κ s‖ * ((Real.Gamma N / (2 * 2 ^ N) + ‖reexpA N ζ‖) / ‖ζ‖) := fun s hs => by
      have hs0 : (0 : ℝ) < s := hs
      rw [hin s hs0, norm_mul, norm_div]
      have hA := norm_reexpA_real_le hN hs0
      have hq := hsq s hs0
      have hnum : ‖reexpA N ((s : ℂ) ^ 2) - reexpA N ζ‖ ≤
          Real.Gamma N / (2 * 2 ^ N) + ‖reexpA N ζ‖ := (norm_sub_le _ _).trans (by linarith)
      calc ‖κ s‖ / ‖ζ - (s : ℂ) ^ 2‖ * ‖reexpA N ((s : ℂ) ^ 2) - reexpA N ζ‖
          ≤ ‖κ s‖ / ‖ζ‖ * (Real.Gamma N / (2 * 2 ^ N) + ‖reexpA N ζ‖) :=
            mul_le_mul (div_le_div_of_nonneg_left (norm_nonneg _) hn hq) hnum (norm_nonneg _)
              (div_nonneg (norm_nonneg _) hn.le)
        _ = _ := by ring
    refine (norm_integral_le_of_norm_le (hκi.norm.mul_const _)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hbd))).trans (le_of_eq ?_)
    rw [MeasureTheory.integral_mul_const]
    ring


/-- **The split.** If `y^{2n−1}(Ψ(y) − ∑_{k<m} c_k/y^{2k}) = ε y^{2(n−m)+1} Φ(y²)` with
`Φ(t) = ∫ κ(s)/(t + s²) ds`, then `(1/π)∫ y^{2n−1}e^{−2y²}Ψ(y)/(ζ + y²) dy` equals
`∑_{k<m} c_k ζ^{n−k−1} G_{n−k}(2ζ)` plus `(ε/π)` times the core integral. -/
theorem reexp_split_c {n m : ℕ} (hmn : m + 1 ≤ n) {ζ : ℂ} (hζ : ζ ∈ slitPlane) (c : ℕ → ℂ) (ε : ℂ)
    (κ : ℝ → ℂ) {Ψ : ℝ → ℂ}
    (hΨ : ∀ y : ℝ, 0 < y → (y : ℂ) ^ (2 * n - 1) *
      (Ψ y - ∑ k ∈ Finset.range m, c k / ((y : ℂ) ^ 2) ^ k) =
        ε * (y : ℂ) ^ (2 * (n - m) + 1) * ∫ s in Ioi (0 : ℝ), κ s / ((y : ℂ) ^ 2 + (s : ℂ) ^ 2))
    (hint : IntegrableOn (fun y : ℝ => ((y ^ (2 * n - 1) * Real.exp (-2 * y ^ 2) / π : ℝ) : ℂ) *
      Ψ y / (ζ + (y : ℂ) ^ 2)) (Ioi 0)) :
    ∫ y in Ioi (0 : ℝ), ((y ^ (2 * n - 1) * Real.exp (-2 * y ^ 2) / π : ℝ) : ℂ) * Ψ y /
        (ζ + (y : ℂ) ^ 2) =
      ∑ k ∈ Finset.range m, c k * ζ ^ (n - k - 1) * airyGp ((n - k : ℕ) : ℂ) (2 * ζ) +
        ε / π * ∫ y in Ioi (0 : ℝ), ((y ^ (2 * (n - m) + 1) * Real.exp (-2 * y ^ 2) : ℝ) : ℂ) *
          (∫ s in Ioi (0 : ℝ), κ s / ((y : ℂ) ^ 2 + (s : ℂ) ^ 2)) / (ζ + (y : ℂ) ^ 2) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  set g : ℕ → ℝ → ℂ := fun k y => c k / π *
    (((y ^ (2 * (n - k) - 1) * Real.exp (-2 * y ^ 2) : ℝ) : ℂ) / (ζ + (y : ℂ) ^ 2)) with hg
  have hgi : ∀ k ∈ Finset.range m, IntegrableOn (g k) (Ioi 0) := fun k hk => by
    have hk' := Finset.mem_range.1 hk
    have h := integrableOn_gauss_div (N := n - k - 1) hζ
    rw [show 2 * (n - k - 1) + 1 = 2 * (n - k) - 1 by omega] at h
    exact h.const_mul _
  have hgv : ∀ k ∈ Finset.range m, ∫ y in Ioi (0 : ℝ), g k y =
      c k * ζ ^ (n - k - 1) * airyGp ((n - k : ℕ) : ℂ) (2 * ζ) := fun k hk => by
    have hk' := Finset.mem_range.1 hk
    simp only [hg]
    rw [MeasureTheory.integral_const_mul, integral_gauss_div_eq_airyGp hζ (p := n - k) (by omega),
      show n - k - 1 = n - k - 1 from rfl]
    field_simp
  have hpt : ∀ y ∈ Ioi (0 : ℝ), ((y ^ (2 * n - 1) * Real.exp (-2 * y ^ 2) / π : ℝ) : ℂ) * Ψ y /
      (ζ + (y : ℂ) ^ 2) - ∑ k ∈ Finset.range m, g k y = ε / π *
        (((y ^ (2 * (n - m) + 1) * Real.exp (-2 * y ^ 2) : ℝ) : ℂ) *
          (∫ s in Ioi (0 : ℝ), κ s / ((y : ℂ) ^ 2 + (s : ℂ) ^ 2)) / (ζ + (y : ℂ) ^ 2)) := by
    intro y hy
    have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hy)
    have hd := add_sq_ne_zero_of_slit hζ y
    have key := hΨ y hy
    set E : ℂ := ((Real.exp (-2 * y ^ 2) : ℝ) : ℂ) with hE
    set Φ := ∫ s in Ioi (0 : ℝ), κ s / ((y : ℂ) ^ 2 + (s : ℂ) ^ 2) with hΦ
    have hsum : ∑ k ∈ Finset.range m, g k y = E / π / (ζ + (y : ℂ) ^ 2) *
        ((y : ℂ) ^ (2 * n - 1) * ∑ k ∈ Finset.range m, c k / ((y : ℂ) ^ 2) ^ k) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      have hp := cpow_two_mul_sub_div hy0 (n := n) (k := k) (by omega)
      simp only [hg, ofReal_mul, ofReal_pow]
      rw [← hp]
      ring
    rw [hsum]
    simp only [ofReal_mul, ofReal_div, ofReal_pow]
    calc (y : ℂ) ^ (2 * n - 1) * E / π * Ψ y / (ζ + (y : ℂ) ^ 2) -
          E / π / (ζ + (y : ℂ) ^ 2) *
            ((y : ℂ) ^ (2 * n - 1) * ∑ k ∈ Finset.range m, c k / ((y : ℂ) ^ 2) ^ k)
        = E / π / (ζ + (y : ℂ) ^ 2) * ((y : ℂ) ^ (2 * n - 1) *
            (Ψ y - ∑ k ∈ Finset.range m, c k / ((y : ℂ) ^ 2) ^ k)) := by ring
      _ = E / π / (ζ + (y : ℂ) ^ 2) * (ε * (y : ℂ) ^ (2 * (n - m) + 1) * Φ) := by rw [key]
      _ = _ := by ring
  have hsplit := setIntegral_congr_fun (μ := volume) measurableSet_Ioi hpt
  rw [integral_sub hint (integrable_finsetSum _ hgi), integral_finsetSum _ hgi,
    MeasureTheory.integral_const_mul, Finset.sum_congr rfl hgv] at hsplit
  linear_combination hsplit



/-! ### Integrability of the densities -/

theorem hankWOf_ofReal {s : ℝ} (hs : 0 < s) : hankWOf (s : ℂ) = 2 * Real.log s + π / 2 * I := by
  rw [hankWOf, ← ofReal_log hs.le]

/-- `|U(is²)| ≤ B s^{−2K} + C` for `s > 0`. -/
theorem exists_hankNorm1L_ray_bound (ν : ℂ) : ∃ B C K : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ K ∧ ∀ s : ℝ, 0 < s →
    ‖hankNorm1L ν (2 * Real.log s + π / 2 * I)‖ ≤ B * s ^ (-2 * K) + C := by
  obtain ⟨B, K, hB⟩ := exists_hankNorm1L_growth ν (-(π / 2)) (3 * π / 2)
  obtain ⟨C, hC, hCb⟩ := exists_hankRem1_bound_sector ν 0
  refine ⟨|B|, C, max K 0, abs_nonneg _, hC, le_max_right _ _, fun s hs => ?_⟩
  have hπ := Real.pi_pos
  have him : (2 * (Real.log s : ℂ) + π / 2 * I).im = π / 2 := by simp
  have hre : (2 * (Real.log s : ℂ) + π / 2 * I).re = 2 * Real.log s := by simp
  have hpos : 0 ≤ |B| * s ^ (-2 * max K 0) := by positivity
  rcases le_or_gt s 1 with h1 | h1
  · have hl : Real.log s ≤ 0 := Real.log_nonpos hs.le h1
    have := hB _ (by rw [hre]; linarith) (by rw [him]; linarith) (by rw [him]; linarith)
    rw [hre, show K * -(2 * Real.log s) = Real.log s * (-2 * K) by ring,
      ← Real.rpow_def_of_pos hs] at this
    refine this.trans ?_
    have : s ^ (-2 * K) ≤ s ^ (-2 * max K 0) :=
      Real.rpow_le_rpow_of_exponent_ge hs h1 (by nlinarith [le_max_left K 0])
    have := mul_le_mul_of_nonneg_left this (abs_nonneg B)
    nlinarith [le_abs_self B, Real.rpow_pos_of_pos hs (-2 * K)]
  · have hl : 0 ≤ Real.log s := Real.log_nonneg h1.le
    have := hCb _ (by rw [hre]; linarith) (by rw [him]; linarith) (by rw [him]; linarith)
    simp only [hankRem1, hankS, Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero,
      zero_mul, neg_zero, Real.exp_zero, mul_one] at this
    linarith

/-- `s^{2m−1}e^{−2s²} U(is²)` is integrable on `(0, ∞)` once `2m > 2K`. -/
theorem exists_integrableOn_gauss_hankNorm1L (ν : ℂ) : ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
    IntegrableOn (fun s : ℝ => ((s ^ (2 * m - 1) * Real.exp (-2 * s ^ 2) : ℝ) : ℂ) *
      hankNorm1L ν (2 * Real.log s + π / 2 * I)) (Ioi 0) ∧
    ∀ s : ℝ, 0 < s → ‖((s ^ (2 * m - 1) * Real.exp (-2 * s ^ 2) : ℝ) : ℂ) *
      hankNorm1L ν (2 * Real.log s + π / 2 * I)‖ ≤
        |s ^ (2 * m - 1) * Real.exp (-2 * s ^ 2)| * (‖hankNorm1L ν (2 * Real.log s + π / 2 * I)‖) := by
  obtain ⟨B, C, K, hB, hC, hK, hb⟩ := exists_hankNorm1L_ray_bound ν
  refine ⟨⌈K⌉₊ + 1, fun m hm => ⟨?_, fun s _ => by rw [norm_mul, norm_real, Real.norm_eq_abs]⟩⟩
  have hK' : K ≤ ⌈K⌉₊ := Nat.le_ceil K
  have hm' : (⌈K⌉₊ : ℝ) + 1 ≤ m := by exact_mod_cast hm
  have hm1 : 1 ≤ m := by omega
  have hc : ContinuousOn (fun s : ℝ => ((s ^ (2 * m - 1) * Real.exp (-2 * s ^ 2) : ℝ) : ℂ) *
      hankNorm1L ν (2 * Real.log s + π / 2 * I)) (Ioi 0) := by
    have hU : Continuous (hankNorm1L ν) :=
      continuous_iff_continuousAt.2 fun w => (hasDerivAt_hankNorm1L ν w).continuousAt
    refine ((continuous_ofReal.comp (by fun_prop)).continuousOn).mul (hU.comp_continuousOn ?_)
    exact ((continuous_const.mul continuous_ofReal).comp_continuousOn
      (Real.continuousOn_log.mono fun s hs => (ne_of_gt hs))).add continuousOn_const
  -- the dominating function
  have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (2 * m - 1 : ℝ) - 2 * K) (p := 2) (b := 2)
    (by linarith) two_pos two_pos
  have h2 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (2 * m - 1 : ℝ)) (p := 2) (b := 2)
    (by linarith) two_pos two_pos
  refine ((h1.const_mul B).add (h2.const_mul C)).mono' (hc.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_))
  have hs0 : (0 : ℝ) < s := hs
  rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  have hp : (s : ℝ) ^ (2 * m - 1) = s ^ ((2 * m - 1 : ℝ)) := by
    rw [← Real.rpow_natCast]; congr 1; push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; ring
  have he : Real.exp (-2 * s ^ 2) = Real.exp (-2 * s ^ (2 : ℝ)) := by rw [Real.rpow_two]
  rw [hp, he]
  have hsplit : s ^ ((2 * m - 1 : ℝ) - 2 * K) = s ^ ((2 * m - 1 : ℝ)) * s ^ (-2 * K) := by
    rw [← Real.rpow_add hs0]; ring_nf
  have hbs := hb s hs0
  calc s ^ ((2 * m - 1 : ℝ)) * Real.exp (-2 * s ^ (2 : ℝ)) * ‖hankNorm1L ν (2 * Real.log s + π / 2 * I)‖
      ≤ s ^ ((2 * m - 1 : ℝ)) * Real.exp (-2 * s ^ (2 : ℝ)) * (B * s ^ (-2 * K) + C) := by gcongr
    _ = _ := by simp only [Pi.add_apply]; rw [hsplit]; ring


/-! ### The remainder of `N₂` on the ray `z = −iy²` -/

theorem hankS'_ray (ν : ℂ) (m : ℕ) {y : ℝ} (hy : 0 < y) :
    hankS' ν m (2 * Real.log y - π / 2 * I) =
      ∑ k ∈ Finset.range m, hankelA ν k / ((y : ℂ) ^ 2) ^ k := by
  unfold hankS'
  refine Finset.sum_congr rfl fun k _ => ?_
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  rw [show -(k : ℂ) * (2 * Real.log y - π / 2 * I) = -((k : ℂ) * (2 * Real.log y - π / 2 * I)) by ring,
    Complex.exp_neg, Complex.exp_natCast_mul, cexp_two_log_sub hy, mul_pow, ← ofReal_pow]
  have hI : (-I) ^ k ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 I_ne_zero)
  push_cast
  field_simp

open ComplexConjugate in
/-- Boyd's representation for `N₂` on the ray: for `m` large and `y > 0`,
`y^{2(m−1)}(N₂(y²) − ∑_{k<m} a_k y^{−2k}) = (−1)^m 2cos(νπ) (1/π)∫₀^∞ s^{2m−1}e^{−2s²}U(is²)/(y² + s²) ds`. -/
theorem hankNorm2L_ray_boyd (ν : ℂ) : ∃ m0 : ℕ, 1 ≤ m0 ∧ ∀ m : ℕ, m0 ≤ m → ∀ y : ℝ, 0 < y →
    ((y : ℂ) ^ 2) ^ (m - 1) * (hankNorm2L ν (2 * Real.log y - π / 2 * I) -
      ∑ k ∈ Finset.range m, hankelA ν k / ((y : ℂ) ^ 2) ^ k) =
    (-1) ^ m * (2 * cos (ν * π)) * ∫ s in Ioi (0 : ℝ), ((s ^ (2 * m - 1) * Real.exp (-2 * s ^ 2) / π : ℝ) : ℂ) *
      hankNorm1L ν (2 * Real.log s + π / 2 * I) / ((y : ℂ) ^ 2 + (s : ℂ) ^ 2) := by
  obtain ⟨m0, hm0, hb⟩ := hankRem1_boyd (conj ν)
  refine ⟨m0, hm0, fun m hm y hy => ?_⟩
  have hπ := Real.pi_pos
  set w' : ℂ := 2 * Real.log y + π / 2 * I
  have hw'e : -I * cexp w' = (y : ℂ) ^ 2 := by
    simp only [w']
    rw [Complex.exp_add, cexp_pi_div_two_mul_I, show 2 * (Real.log y : ℂ) = ((2 * Real.log y : ℝ) : ℂ)
      by push_cast; ring, ← ofReal_exp, show 2 * Real.log y = Real.log (y ^ 2) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
    push_cast; ring_nf; rw [I_sq]; ring
  have h := hb m hm w' (by simp [w']; linarith) (by simp [w']; linarith)
  rw [hw'e] at h
  have hv : conj w' = 2 * Real.log y - π / 2 * I := by
    simp only [w', map_add, map_mul, conj_ofReal, map_ofNat, map_div₀, conj_I]; ring
  have hR : hankRem2 ν m (conj w') = conj (hankRem1 (conj ν) m w') := by
    rw [hankRem2_eq_conj, conj_conj]
  have hL : hankNorm2L ν (2 * Real.log y - π / 2 * I) -
      ∑ k ∈ Finset.range m, hankelA ν k / ((y : ℂ) ^ 2) ^ k = hankRem2 ν m (conj w') := by
    rw [hv, hankRem2, hankS'_ray ν m hy]
  have hyc : conj (((y : ℂ) ^ 2) ^ (m - 1)) = ((y : ℂ) ^ 2) ^ (m - 1) := by
    rw [map_pow, map_pow, conj_ofReal]
  rw [hL, hR, ← hyc, ← map_mul, h, map_mul, map_mul, ← integral_conj]
  congr 1
  · simp [map_ofNat, ← Complex.cos_conj]
  · refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    have hN := hankNorm2L_eq_conj (conj ν) (2 * Real.log s - π / 2 * I)
    rw [conj_conj] at hN
    have hx : conj (2 * (Real.log s : ℂ) - π / 2 * I) = 2 * Real.log s + π / 2 * I := by
      simp only [map_sub, map_mul, conj_ofReal, map_ofNat, map_div₀, conj_I]; ring
    rw [hN, hx]
    simp only [map_div₀, map_mul, conj_ofReal, conj_conj, map_add, map_pow]


open ComplexConjugate in
theorem norm_hankNorm2L_ray (ν : ℂ) (y : ℝ) :
    ‖hankNorm2L ν (2 * Real.log y - π / 2 * I)‖ =
      ‖hankNorm1L (conj ν) (2 * Real.log y + π / 2 * I)‖ := by
  rw [hankNorm2L_eq_conj, norm_conj]
  congr 2; simp only [map_sub, map_mul, conj_ofReal, map_ofNat, map_div₀, conj_I]; ring

open ComplexConjugate in
theorem exists_integrableOn_outer (ν : ℂ) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ ζ : ℂ, ζ ∈ slitPlane →
    IntegrableOn (fun y : ℝ => ((y ^ (2 * N - 1) * Real.exp (-2 * y ^ 2) / π : ℝ) : ℂ) *
      hankNorm2L ν (2 * Real.log y - π / 2 * I) / (ζ + (y : ℂ) ^ 2)) (Ioi 0) := by
  obtain ⟨N0, hN0⟩ := exists_integrableOn_gauss_hankNorm1L (conj ν)
  refine ⟨N0, fun N hN ζ hζ => ?_⟩
  obtain ⟨hi, _⟩ := hN0 N hN
  obtain ⟨c₀, hc₀, hlow⟩ := exists_norm_add_sq_ge hζ
  have hU : Continuous (hankNorm2L ν) := by
    have : hankNorm2L ν = fun w => conj (hankNorm1L (conj ν) (conj w)) :=
      funext fun w => hankNorm2L_eq_conj ν w
    rw [this]
    exact continuous_conj.comp ((continuous_iff_continuousAt.2 fun w =>
      (hasDerivAt_hankNorm1L (conj ν) w).continuousAt).comp continuous_conj)
  have hc : ContinuousOn (fun y : ℝ => ((y ^ (2 * N - 1) * Real.exp (-2 * y ^ 2) / π : ℝ) : ℂ) *
      hankNorm2L ν (2 * Real.log y - π / 2 * I) / (ζ + (y : ℂ) ^ 2)) (Ioi 0) := by
    refine ContinuousOn.div ?_ (by fun_prop) fun y _ => add_sq_ne_zero_of_slit hζ y
    refine ((continuous_ofReal.comp (by fun_prop)).continuousOn).mul (hU.comp_continuousOn ?_)
    exact ((continuous_const.mul continuous_ofReal).comp_continuousOn
      (Real.continuousOn_log.mono fun s hs => (ne_of_gt hs))).sub continuousOn_const
  refine ((hi.norm.div_const (π * c₀))).mono' (hc.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_))
  have hy0 : (0 : ℝ) < y := hy
  have hπ := Real.pi_pos
  rw [norm_div, norm_mul, norm_real, norm_hankNorm2L_ray, norm_mul, norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  rw [div_le_div_iff₀ (hc₀.trans_le (hlow y)) (by positivity)]
  have hl := hlow y
  have hp : 0 ≤ y ^ (2 * N - 1) * Real.exp (-2 * y ^ 2) *
      ‖hankNorm1L (conj ν) (2 * Real.log y + π / 2 * I)‖ := by positivity
  calc y ^ (2 * N - 1) * Real.exp (-2 * y ^ 2) / π *
        ‖hankNorm1L (conj ν) (2 * Real.log y + π / 2 * I)‖ * (π * c₀)
      = y ^ (2 * N - 1) * Real.exp (-2 * y ^ 2) *
        ‖hankNorm1L (conj ν) (2 * Real.log y + π / 2 * I)‖ * c₀ := by field_simp
    _ ≤ y ^ (2 * N - 1) * Real.exp (-2 * y ^ 2) *
        ‖hankNorm1L (conj ν) (2 * Real.log y + π / 2 * I)‖ * ‖ζ + (y : ℂ) ^ 2‖ := by gcongr


/-! ### The asymptotic step for `|n − 2|ζ|| ≤ A` -/

/-- `Γ(N)/x^N ≤ e^{2 + 2A + A²} e^{−x}` when `x − A ≤ N ≤ x + A`, `x ≥ 1`. -/
theorem gamma_div_pow_le_of_near {N : ℕ} (hN : 1 ≤ N) {x A : ℝ} (hx : 1 ≤ x) (hA : 0 ≤ A)
    (h1 : x - A ≤ N) (h2 : (N : ℝ) ≤ x + A) :
    Real.Gamma N / x ^ N ≤ Real.exp (2 + 2 * A + A ^ 2) * Real.exp (-x) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hx0 : 0 < x := by linarith
  rcases le_or_gt (N : ℝ) x with hle | hlt
  · refine (gamma_div_pow_le_exp hN hle).trans ?_
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  · have hg := gamma_div_pow_le_exp hN (le_refl (N : ℝ))
    have hG := Real.Gamma_pos_of_pos hN0
    have hratio : ((N : ℝ) / x) ^ N ≤ Real.exp (A + A ^ 2) := by
      have h3 : (N : ℝ) / x ≤ 1 + A / x := by rw [div_le_iff₀ hx0]; field_simp; linarith
      have h4 : 1 + A / x ≤ Real.exp (A / x) := by linarith [Real.add_one_le_exp (A / x)]
      calc ((N : ℝ) / x) ^ N ≤ Real.exp (A / x) ^ N := by
            exact pow_le_pow_left₀ (by positivity) (h3.trans h4) N
        _ = Real.exp (A / x * N) := by rw [← Real.exp_natCast_mul]; ring_nf
        _ ≤ Real.exp (A + A ^ 2) := by
            apply Real.exp_le_exp.2
            rw [div_mul_eq_mul_div, div_le_iff₀ hx0]
            nlinarith
    have hsplit : Real.Gamma N / x ^ N = Real.Gamma N / (N : ℝ) ^ N * ((N : ℝ) / x) ^ N := by
      rw [div_pow]; field_simp
    rw [hsplit]
    calc Real.Gamma N / (N : ℝ) ^ N * ((N : ℝ) / x) ^ N
        ≤ Real.exp (1 - N) * Real.exp (A + A ^ 2) := by gcongr
      _ ≤ _ := by
          rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)

/-- The asymptotic step: for `|n − 2|ζ|| ≤ A`, `N = n − m`,
`M Γ(N)/(2π 2^N |ζ|ⁿ) + (M/|ζ|^m)|G_{N+1}(2ζ)| ≤ M C e^{−2|ζ|}/|ζ|^m`. -/
theorem reexp_asymp_near (m : ℕ) (A : ℝ) : ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ ζ : ℂ, ζ ∈ slitPlane →
    R ≤ ‖ζ‖ → ∀ n : ℕ, m + 1 ≤ n → |(n : ℝ) - 2 * ‖ζ‖| ≤ A → ∀ M : ℝ, 0 ≤ M →
      M * Real.Gamma (n - m : ℕ) / (π * (2 * 2 ^ (n - m)) * ‖ζ‖ ^ n) + M / ‖ζ‖ ^ m *
          ‖airyGp (((n - m : ℕ) : ℂ) + 1) (2 * ζ)‖ ≤
        M * C * Real.exp (-(2 * ‖ζ‖)) / ‖ζ‖ ^ m := by
  set A' : ℝ := |A| + m + 1
  obtain ⟨C₁, R₁, hC₁, hG⟩ := airyGp_bound A'
  have hA'0 : 0 ≤ A' := by positivity
  refine ⟨Real.exp (2 + 2 * A' + A' ^ 2) / (2 * π) + C₁, max (R₁ / 2) 1, by positivity,
    le_max_right _ _, fun ζ hζ hR n hmn hn M hM => ?_⟩
  set ρ := ‖ζ‖ with hρdef
  have hρ1 : 1 ≤ ρ := (le_max_right _ _).trans hR
  have hR1 : R₁ / 2 ≤ ρ := (le_max_left _ _).trans hR
  have hρ : 0 < ρ := by linarith
  have hnA := abs_le.1 hn
  have hAa := le_abs_self A
  have hAn := neg_abs_le A
  have hw : 2 * ζ ∈ slitPlane := two_mul_mem_slitPlane hζ
  have hnw : ‖2 * ζ‖ = 2 * ρ := by rw [norm_mul, Complex.norm_ofNat]
  have hq : |((n - m : ℕ) + 1 : ℝ) - ‖2 * ζ‖| ≤ A' := by
    rw [hnw, Nat.cast_sub (by omega), abs_le]
    constructor <;> nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hGb := hG _ hw (by rw [hnw]; linarith) _ hq
  rw [hnw] at hGb
  push_cast at hGb
  have hT1 : Real.Gamma (n - m : ℕ) / (2 * ρ) ^ (n - m) ≤
      Real.exp (2 + 2 * A' + A' ^ 2) * Real.exp (-(2 * ρ)) := by
    refine gamma_div_pow_le_of_near (by omega) (by linarith) hA'0 ?_ ?_ <;>
      rw [Nat.cast_sub (by omega)] <;> nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hpn : ρ ^ n = ρ ^ (n - m) * ρ ^ m := by rw [← pow_add]; congr 1; omega
  have hρm := pow_pos hρ m
  have hρnm := pow_pos hρ (n - m)
  have h2 : (2 : ℝ) ^ (n - m) * ρ ^ (n - m) = (2 * ρ) ^ (n - m) := by rw [mul_pow]
  have hE := Real.exp_pos (-(2 * ρ))
  calc M * Real.Gamma (n - m : ℕ) / (π * (2 * 2 ^ (n - m)) * ρ ^ n) +
        M / ρ ^ m * ‖airyGp (((n - m : ℕ) : ℂ) + 1) (2 * ζ)‖
      = M / (2 * π) * (Real.Gamma (n - m : ℕ) / (2 * ρ) ^ (n - m)) / ρ ^ m +
        M / ρ ^ m * ‖airyGp (((n - m : ℕ) : ℂ) + 1) (2 * ζ)‖ := by
          rw [hpn, ← h2]; field_simp
    _ ≤ M / (2 * π) * (Real.exp (2 + 2 * A' + A' ^ 2) * Real.exp (-(2 * ρ))) / ρ ^ m +
        M / ρ ^ m * (C₁ * Real.exp (-(2 * ρ))) := by gcongr
    _ = _ := by field_simp


/-! ### 10.17.16–10.17.18 -/

/-- **DLMF 10.17.16**: `G_p(z) = (e^z/2π) Γ(p) Γ(1 − p, z)`, as in §9.7(v) (`airyGp`). -/
theorem dlmf_10_17_16 (p z : ℂ) :
    airyGp p z = cexp z / (2 * π) * Gamma p * incGammaUpper (1 - p) z := rfl

/-- `R⁺_{m,ℓ}(ν, z)`, defined by 10.17.17 (`0` when `cos νπ = 0`, where the expansion terminates). -/
noncomputable def hankRemRe1 (ν : ℂ) (m ℓ : ℕ) (w : ℂ) : ℂ := by
  classical exact
  if (cos (ν * π) = 0) then 0 else
    hankRem1 ν ℓ w / ((-1) ^ ℓ * (2 * cos (ν * π))) - ∑ k ∈ Finset.range m,
      I ^ k * hankelA ν k * cexp (-(k : ℂ) * w) * airyGp ((ℓ - k : ℕ) : ℂ) (-2 * I * cexp w)

/-- When `cos νπ = 0` (`2ν` odd), `R⁺_ℓ = 0` for `ℓ` large: the expansion terminates. -/
theorem hankRem1_eq_zero_of_cos (ν : ℂ) (hc : cos (ν * π) = 0) :
    ∃ ℓ0 : ℕ, ∀ ℓ : ℕ, ℓ0 ≤ ℓ → ∀ w : ℂ, hankRem1 ν ℓ w = 0 := by
  obtain ⟨N0, _, hb⟩ := hankRem1_boyd ν
  refine ⟨N0, fun ℓ hℓ w => ?_⟩
  set U := {w : ℂ | -(π / 2) < w.im ∧ w.im < 3 * π / 2}
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_im).inter
    (isOpen_lt continuous_im continuous_const)
  have hz : ∀ v ∈ U, hankRem1 ν ℓ v = 0 := fun v hv => by
    have := hb ℓ hℓ v hv.1 hv.2
    rw [hc, mul_zero, mul_zero, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (mul_ne_zero (neg_ne_zero.2 I_ne_zero)
      (Complex.exp_ne_zero v)))
  have h0 : (0 : ℂ) ∈ U := ⟨by simp [Real.pi_pos], by simp [Real.pi_pos]⟩
  have hD : DifferentiableOn ℂ (hankRem1 ν ℓ) univ := fun v _ =>
    (hasDerivAt_hankRem1 ν ℓ v).differentiableAt.differentiableWithinAt
  have hA : AnalyticOnNhd ℂ (hankRem1 ν ℓ) univ := hD.analyticOnNhd isOpen_univ
  exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ 0)
    (Filter.eventually_of_mem (hUo.mem_nhds h0) hz) (mem_univ w)

/-- **DLMF 10.17.17** (upper sign): for `ℓ` large and every `m`,
`R⁺_ℓ(ν, z) = (−1)^ℓ 2cos(νπ) (∑_{k<m} i^k a_k(ν) z^{−k} G_{ℓ−k}(−2iz) + R⁺_{m,ℓ}(ν, z))`. -/
theorem dlmf_10_17_17 (ν : ℂ) : ∃ ℓ0 : ℕ, ∀ ℓ : ℕ, ℓ0 ≤ ℓ → ∀ (m : ℕ) (w : ℂ),
    hankRem1 ν ℓ w = (-1) ^ ℓ * (2 * cos (ν * π)) * (∑ k ∈ Finset.range m,
      I ^ k * hankelA ν k * cexp (-(k : ℂ) * w) * airyGp ((ℓ - k : ℕ) : ℂ) (-2 * I * cexp w) +
        hankRemRe1 ν m ℓ w) := by
  by_cases hc : cos (ν * π) = 0
  · obtain ⟨ℓ0, h⟩ := hankRem1_eq_zero_of_cos ν hc
    exact ⟨ℓ0, fun ℓ hℓ m w => by rw [h ℓ hℓ w, hc]; ring⟩
  · refine ⟨0, fun ℓ _ m w => ?_⟩
    have hs : ((-1 : ℂ) ^ ℓ * (2 * cos (ν * π))) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero two_ne_zero hc)
    simp only [hankRemRe1, hc, ite_false]
    rw [add_sub_cancel, mul_div_cancel₀ _ hs]


/-- The inner density `κ(s) = s^{2m−1}e^{−2s²}U(is²)/π`. -/
noncomputable def hankKappa (ν : ℂ) (m : ℕ) (s : ℝ) : ℂ :=
  ((s ^ (2 * m - 1) * Real.exp (-2 * s ^ 2) / π : ℝ) : ℂ) * hankNorm1L ν (2 * Real.log s + π / 2 * I)

theorem continuousOn_hankKappa (ν : ℂ) (m : ℕ) : ContinuousOn (hankKappa ν m) (Ioi 0) := by
  have hU : Continuous (hankNorm1L ν) :=
    continuous_iff_continuousAt.2 fun w => (hasDerivAt_hankNorm1L ν w).continuousAt
  refine ((continuous_ofReal.comp (by fun_prop)).continuousOn).mul (hU.comp_continuousOn ?_)
  exact ((continuous_const.mul continuous_ofReal).comp_continuousOn
    (Real.continuousOn_log.mono fun s hs => (ne_of_gt hs))).add continuousOn_const

theorem one_div_pow_neg_I_mul_exp (w : ℂ) (k : ℕ) :
    1 / (-I * cexp w) ^ k = I ^ k * cexp (-(k : ℂ) * w) := by
  have h1 : (-I * cexp w) * (I * cexp (-w)) = 1 := by
    rw [show (-I * cexp w) * (I * cexp (-w)) = -(I * I) * (cexp w * cexp (-w)) by ring,
      ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, I_mul_I]; ring
  rw [one_div, ← inv_pow, inv_eq_of_mul_eq_one_right h1, mul_pow,
    show -(k : ℂ) * w = k * (-w) by ring, Complex.exp_natCast_mul]

/-- **The decomposition**: for `m` and `ℓ` large and `cos νπ ≠ 0`,
`R⁺_{m,ℓ}(ν, z) = ((−1)^m 2cos(νπ)/π) ζ^{1−ℓ} ∫₀^∞ y^{2(ℓ−m)+1}e^{−2y²} Φ(y²)/(ζ + y²) dy`,
`Φ(t) = ∫₀^∞ κ(s)/(t + s²) ds`, `ζ = −iz`. -/
theorem hankRemRe1_eq_core (ν : ℂ) (hc : cos (ν * π) ≠ 0) : ∃ M0 : ℕ, 1 ≤ M0 ∧ ∀ m : ℕ, M0 ≤ m →
    ∃ L0 : ℕ, m + 1 ≤ L0 ∧ ∀ ℓ : ℕ, L0 ≤ ℓ → ∀ w : ℂ, -(π / 2) < w.im → w.im < 3 * π / 2 →
      hankRemRe1 ν m ℓ w = (-1) ^ m * (2 * cos (ν * π)) / π *
        (∫ y in Ioi (0 : ℝ), ((y ^ (2 * (ℓ - m) + 1) * Real.exp (-2 * y ^ 2) : ℝ) : ℂ) *
          (∫ s in Ioi (0 : ℝ), hankKappa ν m s / ((y : ℂ) ^ 2 + (s : ℂ) ^ 2)) /
            (-I * cexp w + (y : ℂ) ^ 2)) / (-I * cexp w) ^ (ℓ - 1) := by
  obtain ⟨mi, hmi1, hin⟩ := hankNorm2L_ray_boyd ν
  obtain ⟨N0, _, hout⟩ := hankRem1_boyd ν
  obtain ⟨N1, hint⟩ := exists_integrableOn_outer ν
  refine ⟨mi, hmi1, fun m hm => ⟨max (m + 1) (max N0 N1), le_max_left _ _, fun ℓ hℓ w h1 h2 => ?_⟩⟩
  have hm1 : 1 ≤ m := hmi1.trans hm
  have hℓm : m + 1 ≤ ℓ := (le_max_left _ _).trans hℓ
  set ζ : ℂ := -I * cexp w with hζdef
  have hζ : ζ ∈ slitPlane := by
    rw [hζdef, show -I * cexp w = cexp (w - π / 2 * I) by
      rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, cexp_pi_div_two_mul_I, inv_I]; ring]
    exact mem_slitPlane_cexp (by simp; linarith) (by simp; linarith)
  have hζ0 := slitPlane_ne_zero hζ
  have hB := hout ℓ ((le_max_left _ _).trans ((le_max_right _ _).trans hℓ)) w h1 h2
  have hI := hint ℓ ((le_max_right _ _).trans ((le_max_right _ _).trans hℓ)) ζ hζ
  -- the split
  have hsplit := reexp_split_c (n := ℓ) (m := m) hℓm hζ (fun k => hankelA ν k)
    ((-1) ^ m * (2 * cos (ν * π))) (hankKappa ν m)
    (Ψ := fun y => hankNorm2L ν (2 * Real.log y - π / 2 * I)) (fun y hy => by
      have h := hin m hm y hy
      have hp : (y : ℂ) ^ (2 * ℓ - 1) = (y : ℂ) ^ (2 * (ℓ - m) + 1) * ((y : ℂ) ^ 2) ^ (m - 1) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [hp, mul_assoc, h]
      simp only [hankKappa]
      ring) hI
  have hs : ((-1 : ℂ) ^ ℓ * (2 * cos (ν * π))) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero two_ne_zero hc)
  have hR : hankRem1 ν ℓ w / ((-1) ^ ℓ * (2 * cos (ν * π))) =
      (∫ y in Ioi (0 : ℝ), ((y ^ (2 * ℓ - 1) * Real.exp (-2 * y ^ 2) / π : ℝ) : ℂ) *
        hankNorm2L ν (2 * Real.log y - π / 2 * I) / (ζ + (y : ℂ) ^ 2)) / ζ ^ (ℓ - 1) := by
    rw [div_eq_div_iff hs (pow_ne_zero _ hζ0), mul_comm (hankRem1 ν ℓ w), hB]; ring
  simp only [hankRemRe1, hc, ite_false]
  rw [hR, hsplit, add_div, Finset.sum_div]
  have hterm : ∀ k ∈ Finset.range m, hankelA ν k * ζ ^ (ℓ - k - 1) *
      airyGp ((ℓ - k : ℕ) : ℂ) (2 * ζ) / ζ ^ (ℓ - 1) =
      I ^ k * hankelA ν k * cexp (-(k : ℂ) * w) * airyGp ((ℓ - k : ℕ) : ℂ) (-2 * I * cexp w) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    have he : ζ ^ (ℓ - 1) = ζ ^ (ℓ - k - 1) * ζ ^ k := by rw [← pow_add]; congr 1; omega
    have hk2 := one_div_pow_neg_I_mul_exp w k
    rw [show (2 : ℂ) * ζ = -2 * I * cexp w by rw [hζdef]; ring]
    calc hankelA ν k * ζ ^ (ℓ - k - 1) * airyGp ((ℓ - k : ℕ) : ℂ) (-2 * I * cexp w) / ζ ^ (ℓ - 1)
        = hankelA ν k * airyGp ((ℓ - k : ℕ) : ℂ) (-2 * I * cexp w) * (1 / ζ ^ k) := by
          rw [he]; field_simp
      _ = _ := by rw [hζdef, hk2]; ring
  rw [Finset.sum_congr rfl hterm]
  ring


theorem norm_neg_I_mul_cexp (w : ℂ) : ‖-I * cexp w‖ = ‖cexp w‖ := by
  rw [norm_mul, norm_neg, norm_I, one_mul]

theorem neg_I_mul_cexp_mem_slitPlane {w : ℂ} (h1 : -(π / 2) < w.im) (h2 : w.im < 3 * π / 2) :
    -I * cexp w ∈ slitPlane := by
  rw [show -I * cexp w = cexp (w - π / 2 * I) by
    rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, cexp_pi_div_two_mul_I, inv_I]; ring]
  exact mem_slitPlane_cexp (by simp; linarith) (by simp; linarith)

/-- The core bound for `R⁺_{m,ℓ}` with `m` large. -/
theorem exists_hankRemRe1_core_bound (ν : ℂ) (hc : cos (ν * π) ≠ 0) (m : ℕ) (A : ℝ) :
    ∃ C R : ℝ, 0 ≤ C ∧ ∀ w : ℂ, -(π / 2) < w.im → w.im < 3 * π / 2 → R ≤ ‖cexp w‖ →
      ∀ ℓ : ℕ, |(ℓ : ℝ) - 2 * ‖cexp w‖| ≤ A → ‖hankRemRe1 ν m ℓ w‖ ≤
        C * Real.exp (-(2 * ‖cexp w‖)) / ‖cexp w‖ ^ m := by
  obtain ⟨M0, hM01, hdec⟩ := hankRemRe1_eq_core ν hc
  obtain ⟨Mi, hMi⟩ := exists_integrableOn_gauss_hankNorm1L ν
  set m' := max m (max M0 Mi)
  have hmm' : m ≤ m' := le_max_left _ _
  have hm'1 : 1 ≤ m' := hM01.trans ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨L0, hL0m, hdec'⟩ := hdec m' ((le_max_left _ _).trans (le_max_right _ _))
  have hκi : IntegrableOn (hankKappa ν m') (Ioi 0) := by
    have := ((hMi m' ((le_max_right _ _).trans (le_max_right _ _))).1).div_const (π : ℂ)
    refine IntegrableOn.congr_fun this (fun s _ => ?_) measurableSet_Ioi
    simp only [hankKappa]; push_cast; ring
  set Mκ := ∫ s in Ioi (0 : ℝ), ‖hankKappa ν m' s‖
  have hMκ : 0 ≤ Mκ := setIntegral_nonneg measurableSet_Ioi fun s _ => norm_nonneg _
  set ε : ℂ := (-1) ^ m' * (2 * cos (ν * π))
  obtain ⟨C2, R2, hC2, hR2, hA2⟩ := reexp_asymp_near m' A
  obtain ⟨C1, R1, hC1, hG⟩ := airyGp_bound (|A| + m')
  set K : ℝ := ∑ k ∈ Finset.Ico m m', ‖hankelA ν k‖ * C1
  have hK : 0 ≤ K := Finset.sum_nonneg fun k _ => by positivity
  refine ⟨‖ε‖ * Mκ * C2 + K, max (max R2 (R1 / 2)) (max 1 ((L0 + |A|) / 2)), by positivity,
    fun w h1 h2 hR ℓ hℓ => ?_⟩
  set ρ := ‖cexp w‖ with hρdef
  set ζ : ℂ := -I * cexp w with hζdef
  have hζ : ζ ∈ slitPlane := neg_I_mul_cexp_mem_slitPlane h1 h2
  have hζρ : ‖ζ‖ = ρ := norm_neg_I_mul_cexp w
  have hρ1 : 1 ≤ ρ := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hρR2 : R2 ≤ ρ := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have hρR1 : R1 / 2 ≤ ρ := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
  have hρL : (L0 + |A|) / 2 ≤ ρ := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hρ : 0 < ρ := by linarith
  have hℓA := abs_le.1 hℓ
  have hAa := le_abs_self A
  have hℓL : L0 ≤ ℓ := by
    have : (L0 : ℝ) ≤ ℓ := by linarith
    exact_mod_cast this
  have hℓm' : m' + 1 ≤ ℓ := hL0m.trans hℓL
  -- split off the terms `m ≤ k < m'`
  have hsplit : hankRemRe1 ν m ℓ w = (∑ k ∈ Finset.Ico m m', I ^ k * hankelA ν k *
      cexp (-(k : ℂ) * w) * airyGp ((ℓ - k : ℕ) : ℂ) (-2 * I * cexp w)) + hankRemRe1 ν m' ℓ w := by
    simp only [hankRemRe1, hc, ite_false]
    rw [← Finset.sum_range_add_sum_Ico _ hmm']; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  -- the extra terms
  have hex : ‖∑ k ∈ Finset.Ico m m', I ^ k * hankelA ν k * cexp (-(k : ℂ) * w) *
      airyGp ((ℓ - k : ℕ) : ℂ) (-2 * I * cexp w)‖ ≤ K * Real.exp (-(2 * ρ)) / ρ ^ m := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.1 hk
    have h2ζ : -2 * I * cexp w = 2 * ζ := by rw [hζdef]; ring
    have hw2 : 2 * ζ ∈ slitPlane := two_mul_mem_slitPlane hζ
    have hn2 : ‖2 * ζ‖ = 2 * ρ := by rw [norm_mul, Complex.norm_ofNat, hζρ]
    have hq : |(((ℓ - k : ℕ) : ℝ)) - ‖2 * ζ‖| ≤ |A| + m' := by
      rw [hn2, Nat.cast_sub (by omega), abs_le]
      have : (k : ℝ) < m' := by exact_mod_cast hk2
      constructor <;> nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hGb := hG _ hw2 (by rw [hn2]; linarith) _ hq
    rw [hn2] at hGb
    have hck : ((ℓ - k : ℕ) : ℂ) = (((ℓ - k : ℕ) : ℝ) : ℂ) := by push_cast; rfl
    rw [h2ζ, hck, norm_mul, norm_mul, norm_mul, norm_pow, norm_I, one_pow, one_mul, Complex.norm_exp]
    have hre : (-(k : ℂ) * w).re = -(k * w.re) := by simp
    rw [hre, show Real.exp (-(k * w.re)) = (ρ ^ k)⁻¹ by
      rw [hρdef, Complex.norm_exp, ← Real.exp_natCast_mul, ← Real.exp_neg] ]
    have hρk : (ρ ^ k)⁻¹ ≤ (ρ ^ m)⁻¹ := by
      gcongr
    have hE := Real.exp_pos (-(2 * ρ))
    calc ‖hankelA ν k‖ * (ρ ^ k)⁻¹ * ‖airyGp (((ℓ - k : ℕ) : ℝ) : ℂ) (2 * ζ)‖
        ≤ ‖hankelA ν k‖ * (ρ ^ m)⁻¹ * (C1 * Real.exp (-(2 * ρ))) := by gcongr
      _ = _ := by field_simp
  -- the core term
  have hcore := norm_reexp_core_le_c hκi (continuousOn_hankKappa ν m') hζ (N := ℓ - m') (by omega)
  have hrA : ‖reexpA (ℓ - m') ζ‖ = π * ρ ^ (ℓ - m') * ‖airyGp (((ℓ - m' : ℕ) : ℂ) + 1) (2 * ζ)‖ := by
    rw [reexpA_eq hζ, norm_mul, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      hζρ]
  rw [hrA, hζρ] at hcore
  have hasy := hA2 ζ hζ (by rw [hζρ]; exact hρR2) ℓ hℓm' (by rw [hζρ]; exact hℓ) (‖ε‖ * Mκ)
    (by positivity)
  rw [hζρ] at hasy
  have hcoreR : ‖hankRemRe1 ν m' ℓ w‖ ≤ ‖ε‖ * Mκ * C2 * Real.exp (-(2 * ρ)) / ρ ^ m := by
    rw [hdec' ℓ hℓL w h1 h2]
    rw [norm_div, norm_mul, norm_div, norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_pow,
      hζρ]
    have hpn : ρ ^ ℓ = ρ ^ (ℓ - 1) * ρ := by rw [← pow_succ]; congr 1; omega
    have hpm : ρ ^ (ℓ - m') * ρ ^ m' = ρ ^ ℓ := by rw [← pow_add]; congr 1; omega
    set G := ‖airyGp (((ℓ - m' : ℕ) : ℂ) + 1) (2 * ζ)‖
    set Γn := Real.Gamma (ℓ - m' : ℕ)
    have hπ := Real.pi_pos
    have hstep : ‖ε‖ / π * ‖∫ y in Ioi (0 : ℝ), ((y ^ (2 * (ℓ - m') + 1) * Real.exp (-2 * y ^ 2) : ℝ) : ℂ) *
          (∫ s in Ioi (0 : ℝ), hankKappa ν m' s / ((y : ℂ) ^ 2 + (s : ℂ) ^ 2)) /
            (-I * cexp w + (y : ℂ) ^ 2)‖ / ρ ^ (ℓ - 1) ≤
        ‖ε‖ * Mκ * Γn / (π * (2 * 2 ^ (ℓ - m')) * ρ ^ ℓ) + ‖ε‖ * Mκ / ρ ^ m' * G := by
      calc _ ≤ ‖ε‖ / π * (Mκ / ρ * (Γn / (2 * 2 ^ (ℓ - m')) + π * ρ ^ (ℓ - m') * G)) /
            ρ ^ (ℓ - 1) := by gcongr
        _ = _ := by
            rw [hpn, show ρ ^ (ℓ - 1) * ρ = ρ ^ (ℓ - m') * ρ ^ m' by rw [← hpn, hpm] ]
            field_simp
            linear_combination (‖ε‖ * Mκ * (Γn + π * 2 * 2 ^ (ℓ - m') * ρ ^ (ℓ - m') * G)) *
              (hpm.trans hpn)
    refine hstep.trans (hasy.trans ?_)
    have hm' : ρ ^ m ≤ ρ ^ m' := pow_le_pow_right₀ hρ1 hmm'
    have hE := Real.exp_pos (-(2 * ρ))
    have hC : 0 ≤ ‖ε‖ * Mκ * C2 * Real.exp (-(2 * ρ)) := by positivity
    exact div_le_div_of_nonneg_left hC (by positivity) hm'
  calc _ ≤ K * Real.exp (-(2 * ρ)) / ρ ^ m + ‖ε‖ * Mκ * C2 * Real.exp (-(2 * ρ)) / ρ ^ m :=
        add_le_add hex hcoreR
    _ = _ := by ring

/-- **DLMF 10.17.18** (upper sign): for fixed `m` and `|ℓ − 2|z||` bounded,
`R⁺_{m,ℓ}(ν, z) = O(e^{−2|z|} z^{−m})` as `z → ∞`, uniformly for `−½π < ph z < 3π/2`
(DLMF: `|ph(ze^{−πi/2})| ≤ π`; on the boundary rays `G_p` is taken by continuity). -/
theorem dlmf_10_17_18 (ν : ℂ) (m : ℕ) (A : ℝ) : ∃ C R : ℝ, ∀ w : ℂ, -(π / 2) < w.im →
    w.im < 3 * π / 2 → R ≤ ‖cexp w‖ → ∀ ℓ : ℕ, |(ℓ : ℝ) - 2 * ‖cexp w‖| ≤ A →
      ‖hankRemRe1 ν m ℓ w‖ ≤ C * Real.exp (-(2 * ‖cexp w‖)) / ‖cexp w‖ ^ m := by
  by_cases hc : cos (ν * π) = 0
  · refine ⟨0, 0, fun w _ _ _ ℓ _ => ?_⟩
    simp [hankRemRe1, hc]
  · obtain ⟨C, R, _, h⟩ := exists_hankRemRe1_core_bound ν hc m A
    exact ⟨C, R, h⟩


/-! ### The lower sign -/

open ComplexConjugate in
theorem conj_mem_slitPlane' {z : ℂ} (hz : z ∈ slitPlane) : conj z ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hz ⊢
  simpa using hz

open ComplexConjugate in
/-- `G_p(z̄) = conj G_p(z)` for natural `p ≥ 1` off the cut. -/
theorem airyGp_conj_nat {p : ℕ} (hp : 1 ≤ p) {z : ℂ} (hz : z ∈ slitPlane) :
    airyGp p (conj z) = conj (airyGp p z) := by
  have hζ : z / 2 ∈ slitPlane := by
    rw [mem_slitPlane_iff] at hz ⊢; simp only [div_re, div_im] at *; norm_num at *
    rcases hz with h | h
    · left; positivity
    · right; exact h
  have hζ' := conj_mem_slitPlane' hζ
  have h1 := integral_gauss_div_eq_airyGp hζ hp
  have h2 := integral_gauss_div_eq_airyGp hζ' hp
  rw [show 2 * (z / 2) = z by ring] at h1
  rw [show 2 * conj (z / 2) = conj z by simp [map_div₀, map_ofNat]; ring] at h2
  have hc : conj (∫ y in Ioi (0 : ℝ), ((y ^ (2 * p - 1) * Real.exp (-2 * y ^ 2) : ℝ) : ℂ) /
      (z / 2 + (y : ℂ) ^ 2)) = ∫ y in Ioi (0 : ℝ), ((y ^ (2 * p - 1) * Real.exp (-2 * y ^ 2) : ℝ) : ℂ) /
      (conj (z / 2) + (y : ℂ) ^ 2) := by
    rw [← integral_conj]
    congr 1; ext y; simp only [map_div₀, conj_ofReal, map_add, map_pow]
  rw [h1, h2, map_mul, map_mul, map_pow, conj_ofReal] at hc
  have hne : (π : ℂ) * conj (z / 2) ^ (p - 1) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) (pow_ne_zero _ (slitPlane_ne_zero hζ'))
  exact (mul_left_cancel₀ hne hc).symm

/-- `R⁻_{m,ℓ}(ν, z)`, defined by 10.17.17 (lower sign). -/
noncomputable def hankRemRe2 (ν : ℂ) (m ℓ : ℕ) (w : ℂ) : ℂ := by
  classical exact
  if (cos (ν * π) = 0) then 0 else
    hankRem2 ν ℓ w / ((-1) ^ ℓ * (2 * cos (ν * π))) - ∑ k ∈ Finset.range m,
      (-I) ^ k * hankelA ν k * cexp (-(k : ℂ) * w) * airyGp ((ℓ - k : ℕ) : ℂ) (2 * I * cexp w)

open ComplexConjugate in
theorem cos_conj_mul_pi (ν : ℂ) : cos (conj ν * π) = conj (cos (ν * π)) := by
  rw [← Complex.cos_conj, map_mul, conj_ofReal]

open ComplexConjugate in
/-- **DLMF 10.17.17** (lower sign). -/
theorem dlmf_10_17_17_lower (ν : ℂ) : ∃ ℓ0 : ℕ, ∀ ℓ : ℕ, ℓ0 ≤ ℓ → ∀ (m : ℕ) (w : ℂ),
    hankRem2 ν ℓ w = (-1) ^ ℓ * (2 * cos (ν * π)) * (∑ k ∈ Finset.range m,
      (-I) ^ k * hankelA ν k * cexp (-(k : ℂ) * w) * airyGp ((ℓ - k : ℕ) : ℂ) (2 * I * cexp w) +
        hankRemRe2 ν m ℓ w) := by
  by_cases hc : cos (ν * π) = 0
  · have hc' : cos (conj ν * π) = 0 := by rw [cos_conj_mul_pi, hc, map_zero]
    obtain ⟨ℓ0, h⟩ := hankRem1_eq_zero_of_cos (conj ν) hc'
    exact ⟨ℓ0, fun ℓ hℓ m w => by rw [hankRem2_eq_conj, h ℓ hℓ, map_zero, hc]; ring⟩
  · refine ⟨0, fun ℓ _ m w => ?_⟩
    have hs : ((-1 : ℂ) ^ ℓ * (2 * cos (ν * π))) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero two_ne_zero hc)
    simp only [hankRemRe2, hc, ite_false]
    rw [add_sub_cancel, mul_div_cancel₀ _ hs]

open ComplexConjugate in
theorem hankRemRe2_eq_conj (ν : ℂ) (m ℓ : ℕ) (hℓ : m ≤ ℓ) {w : ℂ} (h1 : -(3 * π / 2) < w.im)
    (h2 : w.im < π / 2) : hankRemRe2 ν m ℓ w = conj (hankRemRe1 (conj ν) m ℓ (conj w)) := by
  by_cases hc : cos (ν * π) = 0
  · have hc' : cos (conj ν * π) = 0 := by rw [cos_conj_mul_pi, hc, map_zero]
    simp [hankRemRe2, hankRemRe1, hc, hc']
  · have hc' : cos (conj ν * π) ≠ 0 := by rw [cos_conj_mul_pi]; exact (map_ne_zero _).2 hc
    simp only [hankRemRe2, hankRemRe1, hc, hc', ite_false]
    rw [hankRem2_eq_conj, map_sub, map_div₀, map_mul, map_mul, map_pow, cos_conj_mul_pi, conj_conj,
      map_sum]
    simp only [map_neg, map_one, map_ofNat]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    have hz : 2 * I * cexp w ∈ slitPlane := by
      rw [show 2 * I * cexp w = 2 * cexp (w + π / 2 * I) by
        rw [Complex.exp_add, cexp_pi_div_two_mul_I]; ring]
      exact two_mul_mem_slitPlane (mem_slitPlane_cexp (by simp; linarith) (by simp; linarith))
    have hG := airyGp_conj_nat (p := ℓ - k) (by omega) hz
    have hcz : conj (2 * I * cexp w) = -2 * I * cexp (conj w) := by
      rw [map_mul, map_mul, conj_I, map_ofNat, ← Complex.exp_conj]; ring
    rw [hcz] at hG
    rw [map_mul, map_mul, map_mul, map_pow, conj_I, conj_hankelA_conj, ← Complex.exp_conj, hG,
      conj_conj]
    simp only [map_mul, map_neg, map_natCast, conj_conj]

open ComplexConjugate in
/-- **DLMF 10.17.18** (lower sign): `R⁻_{m,ℓ}(ν, z) = O(e^{−2|z|} z^{−m})` for `|ℓ − 2|z||` bounded,
uniformly for `−3π/2 < ph z < ½π` (`|ph(ze^{πi/2})| < π`). -/
theorem dlmf_10_17_18_lower (ν : ℂ) (m : ℕ) (A : ℝ) : ∃ C R : ℝ, ∀ w : ℂ, -(3 * π / 2) < w.im →
    w.im < π / 2 → R ≤ ‖cexp w‖ → ∀ ℓ : ℕ, |(ℓ : ℝ) - 2 * ‖cexp w‖| ≤ A →
      ‖hankRemRe2 ν m ℓ w‖ ≤ C * Real.exp (-(2 * ‖cexp w‖)) / ‖cexp w‖ ^ m := by
  obtain ⟨C, R, h⟩ := dlmf_10_17_18 (conj ν) m A
  refine ⟨C, max R ((m + |A|) / 2), fun w h1 h2 hR ℓ hℓ => ?_⟩
  have hnc : ‖cexp (conj w)‖ = ‖cexp w‖ := by rw [Complex.exp_conj, norm_conj]
  have hℓm : m ≤ ℓ := by
    have := (abs_le.1 hℓ).1
    have h3 := (le_max_right _ _).trans hR
    have : (m : ℝ) ≤ ℓ := by linarith [le_abs_self A]
    exact_mod_cast this
  rw [hankRemRe2_eq_conj ν m ℓ hℓm h1 h2, norm_conj]
  have := h (conj w) (by simp; linarith) (by simp; linarith) (by rw [hnc]; exact (le_max_left _ _).trans hR)
    ℓ (by rw [hnc]; exact hℓ)
  rwa [hnc] at this

end Azurite.DLMF
