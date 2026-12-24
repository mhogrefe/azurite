/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21LargeExp

@[expose] public section

/-!
# The zeros `ρ_ν(t)` for large `ν` (DLMF 10.21.22, 10.21.32, 10.21.33)

With `w = ν^{1/3}`, `ε = w^{−2}`, `α = α(t)` (10.21.24) and `δ_N = ∑_{k<N} α_{k+2} ε^{k+1}`:
`ρ_ν(t) = ν + aw` with `|a − α − δ_N| ≤ Mε^{N+1}` (`besselRho_large`). Proof: by the residual
(`zero_residual`) and `Φ′ ≈ B′(α) = b > 0`, `Φ(α + δ_N ± Mε^{N+1}) ≷ 0` with margin `ε^{N+1}`, which
beats the error of `cyl_expansion`; so `𝒞_ν` has a zero `x* = ν + a*w` in between (IVT). It is
some `ρ_ν(t + k)` (`cylinderCt_eq_zero_iff`), and the phase match `bessel_airy_phase` together with
`θ(−2^{1/3}α) = πt` forces `k = 0`.
-/

open Filter Topology Set Complex
open scoped Real

namespace Azurite.DLMF

set_option maxHeartbeats 1000000 in
/-- **The zero `ρ_ν(t)` near the formal zero.** -/
theorem besselRho_large {t : ℝ} (ht : 0 < t) (N : ℕ) :
    ∃ M R : ℝ, 0 < R ∧ ∀ ν : ℝ, R ≤ ν → ∃ a : ℝ,
      |a - (besselZeroAlpha t + zDeltaR N (besselZeroAlpha t) ((ν ^ (1 / 3 : ℝ))⁻¹ ^ 2))| ≤
        M * ((ν ^ (1 / 3 : ℝ))⁻¹ ^ 2) ^ (N + 1) ∧
      besselRho ν t = ν + a * ν ^ (1 / 3 : ℝ) := by
  set α := besselZeroAlpha t with hαdef
  set A1 := |α| + 1 with hA1
  have hA1p : 0 < A1 := by positivity
  set b := cbrt2 / (π * airyM (-(cbrt2 * α))) with hbdef
  have hb0 : 0 < b := zBD_besselZeroAlpha_pos t
  have hbα : zBD t α = (b : ℂ) := zBD_besselZeroAlpha ht
  obtain ⟨L0, hL0⟩ := zB_bound (A1 + 1)
  set L := |L0|
  have hL : 0 ≤ L := abs_nonneg _
  have hLb : ∀ x : ℝ, |x| ≤ A1 + 1 → ‖zB t x‖ ≤ L ∧ ‖zBD t x‖ ≤ L := fun x hx =>
    ⟨(hL0 t x hx).1.trans (le_abs_self _), (hL0 t x hx).2.trans (le_abs_self _)⟩
  obtain ⟨Kr, εr, hεr, hres⟩ := zero_residual N (abs_nonneg α)
  obtain ⟨Kc, Rc, hRc, hcyl⟩ := cyl_expansion t N hA1p.le
  obtain ⟨Rp, hRp, hph⟩ := bessel_airy_phase hA1p
  set K3 := ∑ j ∈ Finset.range N,
    (tlAbs (zpDPow 1 (zIn (j + 1))).1 A1 + tlAbs (zpDPow 1 (zIn (j + 1))).2 A1)
  have hK3 : 0 ≤ K3 := Finset.sum_nonneg fun j _ =>
    add_nonneg (tlAbs_nonneg _ hA1p.le) (tlAbs_nonneg _ hA1p.le)
  set Kδ := ∑ k ∈ Finset.range N, |(tlEval (besselZeroA (k + 2)) α).re|
  have hKδ : 0 ≤ Kδ := Finset.sum_nonneg fun k _ => abs_nonneg _
  obtain ⟨η1, hη1, hθc⟩ : ∃ η1 > 0, ∀ a : ℝ, |a - α| < η1 →
      |airyTheta (-(cbrt2 * a)) - π * t| < π / 6 := by
    have hc : ContinuousAt (fun a : ℝ => airyTheta (-(cbrt2 * a))) α :=
      (continuous_airyTheta.comp (by fun_prop)).continuousAt
    obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.1 hc (π / 6) (by positivity)
    refine ⟨η, hη, fun a ha => ?_⟩
    have := h (by rwa [Real.dist_eq])
    rwa [Real.dist_eq, dlmf_10_21_24 ht] at this
  have hc0 := cbrt2_pos
  have hKc' : 0 ≤ |Kc| / cbrt2 := div_nonneg (abs_nonneg _) hc0.le
  set M := 4 * (L * |Kr| + |Kc| / cbrt2 + 1) / (3 * b) with hMdef
  have hLK : 0 ≤ L * |Kr| := mul_nonneg hL (abs_nonneg _)
  have hM0 : 0 < M := div_pos (by linarith) (by positivity)
  have hMb : 3 * b / 4 * M = L * |Kr| + |Kc| / cbrt2 + 1 := by
    rw [hMdef]; field_simp
  set ρ0 := min 1 (min (η1 / 2) (b / (16 * A1 * L + 1)))
  have hρ0 : 0 < ρ0 := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hρ1 : ρ0 ≤ 1 := min_le_left _ _
  have hρη : ρ0 < η1 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hρb : ρ0 * (16 * A1 * L + 1) ≤ b :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  set ε1 := min (min εr 1) (min (ρ0 / (Kδ + M + 1)) (b / (8 * (L * K3 + 1))))
  have hε1 : 0 < ε1 := lt_min (lt_min hεr one_pos) (lt_min (by positivity) (by positivity))
  set T := max 1 (1 / ε1)
  have hT1 : 1 ≤ T := le_max_left _ _
  refine ⟨M, max (max Rc Rp) (T ^ 3), lt_of_lt_of_le hRc ((le_max_left _ _).trans (le_max_left _ _)),
    fun ν hν => ?_⟩
  have hνc : Rc ≤ ν := (le_max_left _ _).trans ((le_max_left _ _).trans hν)
  have hνp : Rp ≤ ν := (le_max_right _ _).trans ((le_max_left _ _).trans hν)
  have hν0 : 0 < ν := hRc.trans_le hνc
  set w := ν ^ (1 / 3 : ℝ) with hwdef
  have hw : 0 < w := rpow_third_pos hν0
  have hwT : T ≤ w := le_rpow_third (by linarith) ((le_max_right _ _).trans hν)
  have hwi : 0 < w⁻¹ := inv_pos.2 hw
  have hwi1 : w⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hT1.trans hwT)
  have hwε1 : w⁻¹ ≤ ε1 := by
    rw [inv_le_comm₀ hw hε1]
    exact (by rw [one_div] : ε1⁻¹ = 1 / ε1) ▸ ((le_max_right 1 (1 / ε1)).trans hwT)
  set ε := w⁻¹ ^ 2 with hεdef
  have hε0 : 0 < ε := by positivity
  have hεw : ε ≤ w⁻¹ := pow_le_of_le_one hwi.le hwi1 (by norm_num)
  have hεε1 : ε ≤ ε1 := hεw.trans hwε1
  have hε1' : ε ≤ 1 := hεε1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεr' : |ε| ≤ εr := by
    rw [abs_of_pos hε0]; exact hεε1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hερ : ε * (Kδ + M + 1) ≤ ρ0 :=
    (le_div_iff₀ (by positivity)).1 (hεε1.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεK3 : ε * (8 * (L * K3 + 1)) ≤ b :=
    (le_div_iff₀ (by positivity)).1 (hεε1.trans ((min_le_right _ _).trans (min_le_right _ _)))
  set δ := zDeltaR N α ε with hδdef
  have hδ : |δ| ≤ Kδ * ε := by
    rw [hδdef, zDeltaR_eq, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_pow, abs_of_pos hε0]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hε0.le hε1' (by omega)) (abs_nonneg _)
  set E := ε ^ (N + 1) with hEdef
  have hE0 : 0 < E := by positivity
  have hEε : E ≤ ε := pow_le_of_le_one hε0.le hε1' (by omega)
  set h := M * E with hhdef
  have hh0 : 0 < h := mul_pos hM0 hE0
  set x0 := α + δ with hx0
  have hnear : ∀ x, |x - x0| ≤ h → |x - α| ≤ ρ0 := by
    intro x hx
    have h1 : |x - α| ≤ |x - x0| + |δ| := by
      have := abs_add_le (x - x0) δ; rwa [hx0, show x - (α + δ) + δ = x - α by ring] at this
    have h2 : h ≤ M * ε := mul_le_mul_of_nonneg_left hEε hM0.le
    linarith only [h1, hx, h2, hδ, hερ, hε0]
  have hsmall : ∀ x, |x - α| ≤ ρ0 → |x| ≤ A1 := by
    intro x hx
    have := abs_sub_abs_le_abs_sub x α
    rw [hA1]; linarith only [this, hx, hρ1]
  -- the residual at `x0`
  obtain ⟨-, hΦ0, -⟩ := hres (zB t) (zBD t) L (hasDerivAt_zB t) (hasDerivAt_zBD t)
    (fun x hx => hLb x (by rw [← hA1] at hx; linarith only [hx])) α ε le_rfl (zB_besselZeroAlpha ht) hεr'
  rw [← zChain_zIn, abs_of_pos hε0] at hΦ0
  set Φ := zChain (zB t) (zBD t) zIn N ε 0 with hΦdef
  have hΦx0 : |(Φ x0).re| ≤ L * |Kr| * E :=
    (abs_re_le_norm _).trans (hΦ0.trans (by gcongr; exact le_abs_self _))
  -- `Φ′ ≈ b`
  have hderiv : ∀ x, |x - α| ≤ ρ0 → ‖zChain (zB t) (zBD t) zIn N ε 1 x - b‖ ≤ b / 4 := by
    intro x hx
    have hxA := hsmall x hx
    have hb1 := zChain_one_sub (A := A1) N hxA (by rw [abs_of_pos hε0]; exact hε1')
      (hLb x (by linarith only [hxA])).1 (hLb x (by linarith only [hxA])).2
    have hb2 := norm_sub_le_of_deriv (A := A1) (hasDerivAt_zBD t)
      (fun y hy => (hLb y (by linarith only [hy])).1) (hsmall α (by simp [hρ0.le])) hxA
    rw [hbα] at hb2
    have e : zChain (zB t) (zBD t) zIn N ε 1 x - b =
        (zChain (zB t) (zBD t) zIn N ε 1 x - zBD t x) + (zBD t x - b) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [abs_of_pos hε0] at hb1
    have h1 : ε * (L * K3) ≤ b / 8 := by
      have hm : ε * (L * K3) ≤ ε * (L * K3 + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only) hε0.le
      linarith only [hm, hεK3]
    have h2 : 2 * A1 * L * |x - α| ≤ b / 8 := by
      have : 2 * A1 * L * |x - α| ≤ 2 * A1 * L * ρ0 :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      linarith only [this, hρb, hρ0]
    linarith only [hb1, hb2, h1, h2]
  -- mean value on `[x0 − h, x0 + h]`
  have hmv : ∀ y, |y - x0| ≤ h →
      ‖(Φ y - (b : ℂ) * y) - (Φ x0 - (b : ℂ) * x0)‖ ≤ b / 4 * |y - x0| := by
    intro y hy
    have hS : ∀ z ∈ Icc (x0 - h) (x0 + h), |z - α| ≤ ρ0 := fun z hz =>
      hnear z (abs_le.2 ⟨by linarith only [hz.1], by linarith only [hz.2]⟩)
    have := (convex_Icc (x0 - h) (x0 + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z : ℝ => Φ z - (b : ℂ) * z)
      (f' := fun z => zChain (zB t) (zBD t) zIn N ε 1 z - b) (C := b / 4)
      (fun z _ => by
        have hl : HasDerivAt (fun z : ℝ => (b : ℂ) * (z : ℂ)) (b : ℂ) z := by
          simpa using ((hasDerivAt_id z).ofReal_comp).const_mul (b : ℂ)
        exact ((hasDerivAt_zChain (hasDerivAt_zB t) (hasDerivAt_zBD t) zIn N ε 0 z).sub
          hl).hasDerivWithinAt)
      (fun z hz => hderiv z (hS z hz)) ⟨sub_le_self _ hh0.le, le_add_of_nonneg_right hh0.le⟩
      ⟨sub_le_comm.1 (neg_le_sub_iff_le_add.1 (abs_le.1 hy).1 |> fun h' => by
        rw [sub_le_iff_le_add]; rw [add_comm]; exact h'), sub_le_iff_le_add'.1 (abs_le.1 hy).2⟩
    simpa [Real.norm_eq_abs] using this
  have hre : ∀ y, |y - x0| ≤ h → |(Φ y).re - (Φ x0).re - b * (y - x0)| ≤ b / 4 * |y - x0| := by
    intro y hy
    have := (abs_re_le_norm _).trans (hmv y hy)
    simpa [sub_re, mul_re, ofReal_re, ofReal_im] using
      (show |((Φ y - (b : ℂ) * y) - (Φ x0 - (b : ℂ) * x0)).re| ≤ b / 4 * |y - x0| from this)
      |>.trans_eq' (by simp; ring_nf)
  -- `Re Φ(x0 ± h)`
  have hhE : 3 * b / 4 * h = (L * |Kr| + |Kc| / cbrt2 + 1) * E := by
    rw [hhdef, ← mul_assoc, hMb]
  have habs_h : |h| = h := abs_of_pos hh0
  have hplus : (|Kc| / cbrt2 + 1) * E ≤ (Φ (x0 + h)).re := by
    have h1 := hre (x0 + h) (by rw [add_sub_cancel_left, habs_h])
    rw [add_sub_cancel_left, habs_h] at h1
    have h2 := (abs_le.1 h1).1
    have h3 := (abs_le.1 hΦx0).1
    linarith only [h2, h3, hhE]
  have hminus : (Φ (x0 - h)).re ≤ -((|Kc| / cbrt2 + 1) * E) := by
    have h1 := hre (x0 - h) (by rw [sub_sub_cancel_left, abs_neg, habs_h])
    rw [sub_sub_cancel_left, abs_neg, habs_h] at h1
    have h2 := (abs_le.1 h1).2
    have h3 := (abs_le.1 hΦx0).2
    linarith only [h2, h3, hhE]
  -- the cylinder function along `ν + aw`
  have hIcc : ∀ a, |a - x0| ≤ h → a ∈ Icc (-A1) A1 := fun a ha => abs_le.1 (hsmall a (hnear a ha))
  have hpos : ∀ a, |a - x0| ≤ h → 0 < ν + a * w := fun a ha => (hph ν hνp a (hIcc a ha)).1
  set f : ℝ → ℝ := fun a => besselM ν (ν + a * w) * Real.cos (besselTheta ν (ν + a * w) - π * t)
    with hfdef
  have hfcyl : ∀ a, |a - x0| ≤ h → cylinderCt ν t ((ν + a * w : ℝ) : ℂ) = ((f a : ℝ) : ℂ) :=
    fun a ha => cylinderCt_ofReal hν0.le t (hpos a ha)
  have hwE : w⁻¹ ^ (2 * N + 3) = w⁻¹ * E := by rw [hEdef, hεdef, ← pow_mul, ← pow_succ']; ring_nf
  have hcw : 0 < cbrt2 * w⁻¹ := mul_pos hc0 hwi
  have hfapprox : ∀ a, |a - x0| ≤ h → |f a - cbrt2 * w⁻¹ * (Φ a).re| ≤ |Kc| * w⁻¹ * E := by
    intro a ha
    have hc := hcyl a (abs_le.2 (hIcc a ha)) ν hνc
    rw [hfcyl a ha, hwE] at hc
    have e : (((f a : ℝ) : ℂ) - (cbrt2 : ℂ) * ((w⁻¹ : ℝ) : ℂ) * Φ a).re =
        f a - cbrt2 * w⁻¹ * (Φ a).re := by simp
    calc |f a - cbrt2 * w⁻¹ * (Φ a).re| ≤ Kc * (w⁻¹ * E) := by
          rw [← e]; exact (abs_re_le_norm _).trans hc
      _ ≤ |Kc| * (w⁻¹ * E) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = _ := by ring
  have hkey : cbrt2 * w⁻¹ * ((|Kc| / cbrt2 + 1) * E) = |Kc| * w⁻¹ * E + cbrt2 * w⁻¹ * E := by
    field_simp
  have hcwE : 0 < cbrt2 * w⁻¹ * E := mul_pos hcw hE0
  have hfp : 0 < f (x0 + h) := by
    have h1 := hfapprox (x0 + h) (by rw [add_sub_cancel_left, habs_h])
    have h2 := mul_le_mul_of_nonneg_left hplus hcw.le
    linarith only [(abs_le.1 h1).1, h2, hkey, hcwE]
  have hfn : f (x0 - h) < 0 := by
    have h1 := hfapprox (x0 - h) (by rw [sub_sub_cancel_left, abs_neg, habs_h])
    have h2 := mul_le_mul_of_nonneg_left hminus hcw.le
    linarith only [(abs_le.1 h1).2, h2, hkey, hcwE]
  have hmem : ∀ z ∈ Icc (x0 - h) (x0 + h), |z - x0| ≤ h := fun z hz =>
    abs_le.2 ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  have haff : Continuous fun a : ℝ => ν + a * w := by fun_prop
  have hmaps : MapsTo (fun a : ℝ => ν + a * w) (Icc (x0 - h) (x0 + h)) (Ioi 0) :=
    fun z hz => mem_Ioi.2 (hpos z (hmem z hz))
  have hcf : ContinuousOn f (Icc (x0 - h) (x0 + h)) :=
    ((continuousOn_besselM ν).comp haff.continuousOn hmaps).mul
      (Real.continuous_cos.comp_continuousOn
        (((continuousOn_besselTheta ν hν0.le).comp haff.continuousOn hmaps).sub continuousOn_const))
  obtain ⟨as, has, hfas⟩ := intermediate_value_Icc (by linarith only [hh0]) hcf ⟨hfn.le, hfp.le⟩
  have has' := hmem as has
  have hxs := hpos as has'
  have hzero : cylinderCt ν t ((ν + as * w : ℝ) : ℂ) = 0 := by
    rw [hfcyl as has', hfas, ofReal_zero]
  obtain ⟨k, hk, hxk⟩ := (cylinderCt_eq_zero_iff hν0.le t hxs).1 hzero
  have hθk : besselTheta ν (ν + as * w) = π * (t + k) - π / 2 := by
    rw [hxk]; exact (besselRho_spec hν0.le hk).2
  have hph1 := (hph ν hνp as (hIcc as has')).2
  have hθ2 := hθc as (lt_of_le_of_lt (hnear as has') hρη)
  rw [hθk] at hph1
  have hk0 : k = 0 := by
    have hpk : |π * (k : ℝ)| < π / 2 := by
      have e : π * (k : ℝ) = (π * (t + k) - π / 2 - airyTheta (-(cbrt2 * as)) + π / 2) +
          (airyTheta (-(cbrt2 * as)) - π * t) := by ring
      rw [e]
      calc _ ≤ _ := abs_add_le _ _
        _ < π / 3 + π / 6 := add_lt_add hph1 hθ2
        _ = π / 2 := by ring
    rw [abs_mul, abs_of_pos Real.pi_pos] at hpk
    have hk1 : |(k : ℝ)| < 1 := by
      have hp := Real.pi_pos
      by_contra hc
      push Not at hc
      have : π * 1 ≤ π * |(k : ℝ)| := mul_le_mul_of_nonneg_left hc hp.le
      linarith only [this, hpk, hp]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast hk1)
  refine ⟨as, has', ?_⟩
  rw [hxk, hk0]
  simp

/-! ### The DLMF forms -/

/-- `α_k` evaluated at `α`. -/
noncomputable def zeroCoeff (k : ℕ) (α : ℝ) : ℝ := (tlEval (besselZeroA k) α).re

theorem zeroCoeff_zero (α : ℝ) : zeroCoeff 0 α = 1 := by simp [zeroCoeff, besselZeroA]

theorem zeroCoeff_one (α : ℝ) : zeroCoeff 1 α = α := by simp [zeroCoeff, besselZeroA]

theorem div_rpow_two_k_third {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    ν / ν ^ (2 * k / 3 : ℝ) = ν * ((ν ^ (1 / 3 : ℝ))⁻¹ ^ 2) ^ k := by
  have e : ν ^ (2 * k / 3 : ℝ) = ((ν ^ (1 / 3 : ℝ)) ^ 2) ^ k := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hν.le]; push_cast; ring_nf
  rw [e]; field_simp
  rw [← mul_pow, mul_one_div_cancel (pow_ne_zero 2 (rpow_third_pos hν).ne'), one_pow]

/-- **DLMF 10.21.22**: `ρ_ν(t) ∼ ν ∑_k α_k ν^{−2k/3}` as `ν → ∞` (`t > 0` fixed), with `α_k`
evaluated at `α = α(t)` of 10.21.24 (`α_k = besselZeroA k`, printed values 10.21.25). -/
theorem dlmf_10_21_22 {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ∃ C R : ℝ, ∀ ν : ℝ, R ≤ ν →
      |besselRho ν t - ν * ∑ k ∈ Finset.range n, zeroCoeff k (besselZeroAlpha t) / ν ^ (2 * k / 3 : ℝ)| ≤
        C * (ν / ν ^ (2 * n / 3 : ℝ)) := by
  set α := besselZeroAlpha t
  obtain ⟨M, R, hR, h⟩ := besselRho_large ht n
  refine ⟨|M| + |zeroCoeff n α| + |zeroCoeff (n + 1) α|, max R 1, fun ν hν => ?_⟩
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hν)
  have hν1 : 1 ≤ ν := (le_max_right _ _).trans hν
  obtain ⟨a, ha, hρ⟩ := h ν ((le_max_left _ _).trans hν)
  set w := ν ^ (1 / 3 : ℝ)
  have hw : 0 < w := rpow_third_pos hν0
  have hw3 : w ^ 3 = ν := rpow_third_cube hν0.le
  have hw1 : 1 ≤ w := by
    by_contra hc; push Not at hc
    have := pow_lt_one₀ hw.le hc (by norm_num : (3 : ℕ) ≠ 0); linarith
  set ε := w⁻¹ ^ 2
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hw1)
  have hsum : ∀ m : ℕ, ν * ∑ k ∈ Finset.range m, zeroCoeff k α / ν ^ (2 * k / 3 : ℝ) =
      ∑ k ∈ Finset.range m, zeroCoeff k α * (ν * ε ^ k) := by
    intro m; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_div_assoc', mul_comm ν, mul_div_assoc, div_rpow_two_k_third hν0]
  have hνε : ν * ε = w := by
    rw [show ε = w⁻¹ ^ 2 from rfl, ← hw3]; field_simp
  -- the `n + 2` term sum is `ν + (α + δ_n)w`
  have hfull : ∑ k ∈ Finset.range (n + 2), zeroCoeff k α * (ν * ε ^ k) =
      ν + (α + zDeltaR n α ε) * w := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ', zeroCoeff_zero, zeroCoeff_one, zDeltaR_eq]
    simp only [pow_zero, mul_one, one_mul]
    rw [add_mul, Finset.sum_mul]
    have : ∀ k ∈ Finset.range n, zeroCoeff (k + 1 + 1) α * (ν * ε ^ (k + 1 + 1)) =
        (tlEval (besselZeroA (k + 2)) α).re * ε ^ (k + 1) * w := by
      intro k _
      rw [zeroCoeff, show ε ^ (k + 1 + 1) = ε * ε ^ (k + 1) by ring, ← mul_assoc ν, hνε]; ring
    rw [Finset.sum_congr rfl this]
    linear_combination α * hνε
  have herr : |besselRho ν t - ∑ k ∈ Finset.range (n + 2), zeroCoeff k α * (ν * ε ^ k)| ≤
      |M| * (ν * ε ^ n) := by
    rw [hfull, hρ, show ν + a * w - (ν + (α + zDeltaR n α ε) * w) =
      (a - (α + zDeltaR n α ε)) * w by ring, abs_mul, abs_of_pos hw]
    calc |a - (α + zDeltaR n α ε)| * w ≤ M * ε ^ (n + 1) * w := by gcongr
      _ ≤ |M| * ε ^ (n + 1) * w := by gcongr; exact le_abs_self _
      _ = |M| * (ε ^ n * (ε * w)) := by ring
      _ ≤ |M| * (ε ^ n * ν) := by
        have hεw : ε * w = w⁻¹ := by rw [show ε = w⁻¹ ^ 2 from rfl]; field_simp
        gcongr
        rw [hεw]; exact (inv_le_one_of_one_le₀ hw1).trans hν1
      _ = _ := by ring
  rw [hsum n, div_rpow_two_k_third hν0]
  rw [show n + 2 = n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ] at herr
  have hεn1 : ν * ε ^ (n + 1) ≤ ν * ε ^ n := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε0.le hε1 (Nat.le_succ n)) hν0.le
  have hεn2 : ν * ε ^ (n + 1 + 1) ≤ ν * ε ^ n := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε0.le hε1 (by omega)) hν0.le
  have t1 : |zeroCoeff n α * (ν * ε ^ n)| ≤ |zeroCoeff n α| * (ν * ε ^ n) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hν0.le (pow_nonneg hε0.le n))]
  have t2 : |zeroCoeff (n + 1) α * (ν * ε ^ (n + 1))| ≤ |zeroCoeff (n + 1) α| * (ν * ε ^ n) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hν0.le (pow_nonneg hε0.le _))]
    exact mul_le_mul_of_nonneg_left hεn1 (abs_nonneg _)
  set S := ∑ k ∈ Finset.range n, zeroCoeff k α * (ν * ε ^ k)
  have := abs_sub_le (besselRho ν t) (S + zeroCoeff n α * (ν * ε ^ n) +
    zeroCoeff (n + 1) α * (ν * ε ^ (n + 1))) S
  have h3 : |S + zeroCoeff n α * (ν * ε ^ n) + zeroCoeff (n + 1) α * (ν * ε ^ (n + 1)) - S| ≤
      |zeroCoeff n α| * (ν * ε ^ n) + |zeroCoeff (n + 1) α| * (ν * ε ^ n) := by
    rw [show S + zeroCoeff n α * (ν * ε ^ n) + zeroCoeff (n + 1) α * (ν * ε ^ (n + 1)) - S =
      zeroCoeff n α * (ν * ε ^ n) + zeroCoeff (n + 1) α * (ν * ε ^ (n + 1)) by ring]
    exact (abs_add_le _ _).trans (add_le_add t1 t2)
  have e : ν * ε ^ n = ν * ((ν ^ (1 / 3 : ℝ))⁻¹ ^ 2) ^ n := rfl
  rw [← e]
  linarith only [this, herr, h3]

/-- **DLMF 10.21.32**: `j_{ν,m} ∼ ν ∑ α_k ν^{−2k/3}` with `α = −2^{−1/3}a_m`. -/
theorem dlmf_10_21_32 {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∃ C R : ℝ, ∀ ν : ℝ, R ≤ ν →
      |besselJZero ν m - ν * ∑ k ∈ Finset.range n,
          zeroCoeff k (-airyZeroA m / cbrt2) / ν ^ (2 * k / 3 : ℝ)| ≤ C * (ν / ν ^ (2 * n / 3 : ℝ)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨C, R, h⟩ := dlmf_10_21_22 hm' n
  rw [besselZeroAlpha_nat hm] at h
  exact ⟨C, R, h⟩

/-- **DLMF 10.21.33**: `y_{ν,m} ∼ ν ∑ α_k ν^{−2k/3}` with `α = −2^{−1/3}b_m`. -/
theorem dlmf_10_21_33 {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∃ C R : ℝ, ∀ ν : ℝ, R ≤ ν →
      |besselYZero ν m - ν * ∑ k ∈ Finset.range n,
          zeroCoeff k (-airyZeroB m / cbrt2) / ν ^ (2 * k / 3 : ℝ)| ≤ C * (ν / ν ^ (2 * n / 3 : ℝ)) := by
  have hm' : (0 : ℝ) < m - 1 / 2 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  obtain ⟨C, R, h⟩ := dlmf_10_21_22 hm' n
  rw [besselZeroAlpha_half hm] at h
  exact ⟨C, R, h⟩

end Azurite.DLMF
