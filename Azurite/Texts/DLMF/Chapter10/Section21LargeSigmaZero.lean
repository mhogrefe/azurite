/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21LargeSigmaExp

@[expose] public section

/-!
# The zeros `σ_ν(t)` for large `ν` (DLMF 10.21.27, 10.21.36, 10.21.37)

With `w = ν^{1/3}`, `ε = w^{−2}`, `α′ = α′(t)` (10.21.29, `t ≥ 0`) and `δ_N = ∑_{k<N} α′_{k+2}εᵏ⁺¹`:
`σ_ν(t) = ν + aw` with `|a − α′ − δ_N| ≤ Mε^{N+1}` (`besselSigma_large`). The proof follows
`besselRho_large` with `𝒞′_ν` in place of `𝒞_ν`: `Ψ(α′ + δ_N) = O(ε^{N+1})` (`sigma_residual`),
`Ψ′ ≈ −2α′B(α′) = −2α′/(πN) < 0`, so `𝒞′_ν = 2^{1/3}εΨ + O(ε^{N+2})` changes sign at
`α′ + δ_N ± Mε^{N+1}`; the zero is `σ_ν(t + k)`-like (`φ_ν = πt + π/2 + kπ`) and the phase match
`bessel_airy_phaseD` forces `k = 0` on the branch `x > ν`.
-/

open Filter Topology Set Complex
open scoped Real

namespace Azurite.DLMF

/-- `Ψ′ = −2xB(x) + O(ε)`. -/
theorem zChain_one_subD {B B' : ℝ → ℂ} {L A : ℝ} (N : ℕ) {x ε : ℝ} (hx : |x| ≤ A) (hε : |ε| ≤ 1)
    (hB : ‖B x‖ ≤ L) (hB' : ‖B' x‖ ≤ L) :
    ‖zChain B B' zInD N ε 1 x - (-2 * x * B x)‖ ≤ |ε| * (L * ∑ j ∈ Finset.range N,
      (tlAbs (zpDPow 1 (zInD (j + 1))).1 A + tlAbs (zpDPow 1 (zInD (j + 1))).2 A)) := by
  have hL : 0 ≤ L := (norm_nonneg _).trans hB
  have h0 : pairEval B B' (zpDPow 1 (zInD 0)) x = -2 * x * B x := by
    simp [pairEval, zpDPow, zpD, zInD, transRq_vals.1, tlDeriv, tlDerivAux, tlMul, tlAdd, tlScale]
    ring
  rw [zChain, Finset.sum_range_succ', pow_zero, one_mul, h0, add_sub_cancel_right,
    Finset.mul_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_succ]
  have hp := norm_pairEval_le (zpDPow 1 (zInD (j + 1))) hx hB hB'
  have hj : |ε| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg _) hε
  calc |ε| ^ j * |ε| * ‖pairEval B B' (zpDPow 1 (zInD (j + 1))) x‖
      ≤ 1 * |ε| * (L * (tlAbs (zpDPow 1 (zInD (j + 1))).1 A +
          tlAbs (zpDPow 1 (zInD (j + 1))).2 A)) := by gcongr
    _ = _ := by ring

/-- `x ↦ xB(x)` is Lipschitz on `[−A, A]`. -/
theorem norm_mul_sub_le {B B' : ℝ → ℂ} {L A : ℝ} (hB : ∀ x, HasDerivAt B (B' x) x)
    (hL : ∀ x : ℝ, |x| ≤ A → ‖B x‖ ≤ L ∧ ‖B' x‖ ≤ L) {x y : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ A) :
    ‖(y : ℂ) * B y - (x : ℂ) * B x‖ ≤ (L + A * L) * |y - x| := by
  have := (convex_Icc (-A) A).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z : ℝ => (z : ℂ) * B z) (f' := fun z => B z + (z : ℂ) * B' z) (C := L + A * L)
    (fun z _ => by
      have h := ((hasDerivAt_id z).ofReal_comp).mul (hB z)
      simp only [id, ofReal_one, one_mul] at h
      exact h.hasDerivWithinAt)
    (fun z hz => by
      have hz' : |z| ≤ A := abs_le.2 hz
      refine (norm_add_le _ _).trans (add_le_add (hL z hz').1 ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hz' (hL z hz').2 (norm_nonneg _) ((abs_nonneg _).trans hz'))
    (abs_le.1 hx) (abs_le.1 hy)
  simpa [Real.norm_eq_abs] using this

set_option maxHeartbeats 1000000 in
/-- **The zero `σ_ν(t)` near the formal zero** (`t ≥ 0`). -/
theorem besselSigma_large {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    ∃ M R : ℝ, 0 < R ∧ ∀ ν : ℝ, R ≤ ν → ∃ a : ℝ,
      |a - (besselZeroAlphaD t +
          (sDelta (besselZeroAlphaD t) N).eval ((ν ^ (1 / 3 : ℝ))⁻¹ ^ 2))| ≤
        M * ((ν ^ (1 / 3 : ℝ))⁻¹ ^ 2) ^ (N + 1) ∧
      besselSigma ν t = ν + a * ν ^ (1 / 3 : ℝ) := by
  set α := besselZeroAlphaD t with hαdef
  have hα : 0 < α := besselZeroAlphaD_pos ht
  set A1 := α + 1 with hA1
  have hA1p : 0 < A1 := by positivity
  set NA := airyN (-(cbrt2 * α))
  have hNA : 0 < NA := airyN_pos _
  set b := 2 * α / (π * NA) with hbdef
  have hb0 : 0 < b := by positivity
  have hBα : zB t α = ((1 / (π * NA) : ℝ) : ℂ) := zB_besselZeroAlphaD ht
  have hbα : -2 * ((α : ℝ) : ℂ) * zB t α = ((-b : ℝ) : ℂ) := by
    rw [hBα, hbdef]; push_cast; ring
  obtain ⟨L0, hL0⟩ := zB_bound (A1 + 1)
  set L := |L0|
  have hL : 0 ≤ L := abs_nonneg _
  have hLb : ∀ x : ℝ, |x| ≤ A1 + 1 → ‖zB t x‖ ≤ L ∧ ‖zBD t x‖ ≤ L := fun x hx =>
    ⟨(hL0 t x hx).1.trans (le_abs_self _), (hL0 t x hx).2.trans (le_abs_self _)⟩
  obtain ⟨Kr, Kd, εr, hεr, hres⟩ := sigma_residual ht N
  obtain ⟨Cd, Rd, hRd, hcyl⟩ := cylD_expansion t N hA1p.le
  obtain ⟨Rp, hRp, hph⟩ := bessel_airy_phaseD hA1p
  set K3 := ∑ j ∈ Finset.range N,
    (tlAbs (zpDPow 1 (zInD (j + 1))).1 A1 + tlAbs (zpDPow 1 (zInD (j + 1))).2 A1)
  have hK3 : 0 ≤ K3 := Finset.sum_nonneg fun j _ =>
    add_nonneg (tlAbs_nonneg _ hA1p.le) (tlAbs_nonneg _ hA1p.le)
  obtain ⟨η1, hη1, hθc⟩ : ∃ η1 > 0, ∀ a : ℝ, |a - α| < η1 →
      |airyPhi (-(cbrt2 * a)) - π * t| < π / 6 := by
    have hc : ContinuousAt (fun a : ℝ => airyPhi (-(cbrt2 * a))) α :=
      (continuous_airyPhi.comp (by fun_prop)).continuousAt
    obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.1 hc (π / 6) (by positivity)
    refine ⟨η, hη, fun a ha => ?_⟩
    have := h (by rwa [Real.dist_eq])
    rwa [Real.dist_eq, dlmf_10_21_29 ht] at this
  have hc0 := cbrt2_pos
  have hKc' : 0 ≤ |Cd| / cbrt2 := div_nonneg (abs_nonneg _) hc0.le
  set M := 4 * (|Kr| + |Cd| / cbrt2 + 1) / (3 * b) with hMdef
  have hM0 : 0 < M := div_pos (by linarith only [abs_nonneg Kr, hKc']) (by positivity)
  have hMb : 3 * b / 4 * M = |Kr| + |Cd| / cbrt2 + 1 := by rw [hMdef]; field_simp
  set Lip := L + A1 * L
  have hLip : 0 ≤ Lip := by positivity
  set ρ0 := min (min 1 (α / 2)) (min (η1 / 2) (b / (16 * Lip + 1)))
  have hρ0 : 0 < ρ0 := lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (by positivity))
  have hρ1 : ρ0 ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hρα : ρ0 ≤ α / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρη : ρ0 < η1 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hρb : ρ0 * (16 * Lip + 1) ≤ b :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  set ε1 := min (min εr 1) (min (ρ0 / (|Kd| + M + 1)) (b / (8 * (L * K3 + 1))))
  have hε1 : 0 < ε1 := lt_min (lt_min hεr one_pos) (lt_min (by positivity) (by positivity))
  set T := max 1 (1 / ε1)
  have hT1 : 1 ≤ T := le_max_left _ _
  refine ⟨M, max (max Rd Rp) (T ^ 3), lt_of_lt_of_le hRd ((le_max_left _ _).trans (le_max_left _ _)),
    fun ν hν => ?_⟩
  have hνd : Rd ≤ ν := (le_max_left _ _).trans ((le_max_left _ _).trans hν)
  have hνp : Rp ≤ ν := (le_max_right _ _).trans ((le_max_left _ _).trans hν)
  have hν0 : 0 < ν := hRd.trans_le hνd
  set w := ν ^ (1 / 3 : ℝ) with hwdef
  have hw : 0 < w := rpow_third_pos hν0
  have hwT : T ≤ w := le_rpow_third (by linarith only [hT1]) ((le_max_right _ _).trans hν)
  have hwi : 0 < w⁻¹ := inv_pos.2 hw
  have hwi1 : w⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hT1.trans hwT)
  have hwε1 : w⁻¹ ≤ ε1 := by
    rw [inv_le_comm₀ hw hε1]
    exact (by rw [one_div] : ε1⁻¹ = 1 / ε1) ▸ ((le_max_right 1 (1 / ε1)).trans hwT)
  set ε := w⁻¹ ^ 2 with hεdef
  have hε0 : 0 < ε := by positivity
  have hεε1 : ε ≤ ε1 := (pow_le_of_le_one hwi.le hwi1 (by norm_num)).trans hwε1
  have hε1' : ε ≤ 1 := hεε1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεr' : |ε| ≤ εr := by
    rw [abs_of_pos hε0]; exact hεε1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hερ : ε * (|Kd| + M + 1) ≤ ρ0 :=
    (le_div_iff₀ (by positivity)).1 (hεε1.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεK3 : ε * (8 * (L * K3 + 1)) ≤ b :=
    (le_div_iff₀ (by positivity)).1 (hεε1.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hδK, -, hΨ0, -⟩ := hres ε hεr'
  rw [abs_of_pos hε0] at hδK hΨ0
  set δ := (sDelta α N).eval ε with hδdef
  have hδ : |δ| ≤ |Kd| * ε := hδK.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hε0.le)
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
  have hsmall : ∀ x, |x - α| ≤ ρ0 → |x| ≤ A1 ∧ α / 2 ≤ x := by
    intro x hx
    have h1 := abs_sub_abs_le_abs_sub x α
    have h2 := (abs_le.1 hx).1
    rw [abs_of_pos hα] at h1
    exact ⟨by rw [hA1]; linarith only [h1, hx, hρ1], by linarith only [h2, hρα]⟩
  set Ψ := zChain (zB t) (zBD t) zInD N ε 0 with hΨdef
  have hΨx0 : |(Ψ x0).re| ≤ |Kr| * E :=
    (abs_re_le_norm _).trans (hΨ0.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hE0.le))
  -- `Ψ′ ≈ −b`
  have hderiv : ∀ x, |x - α| ≤ ρ0 → ‖zChain (zB t) (zBD t) zInD N ε 1 x + b‖ ≤ b / 4 := by
    intro x hx
    have hxA := (hsmall x hx).1
    have hαA : |α| ≤ A1 := by rw [abs_of_pos hα, hA1]; linarith only
    have hb1 := zChain_one_subD (A := A1) N hxA (by rw [abs_of_pos hε0]; exact hε1')
      (hLb x (by linarith only [hxA])).1 (hLb x (by linarith only [hxA])).2
    have hb2 := norm_mul_sub_le (A := A1) (hasDerivAt_zB t)
      (fun y hy => hLb y (by linarith only [hy])) hαA hxA
    rw [abs_of_pos hε0] at hb1
    have e : zChain (zB t) (zBD t) zInD N ε 1 x + b =
        (zChain (zB t) (zBD t) zInD N ε 1 x - (-2 * x * zB t x)) +
          (-2) * (((x : ℂ) * zB t x) - ((α : ℂ) * zB t α)) := by
      have := hbα; push_cast at this ⊢; linear_combination this
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, show ‖(-2 : ℂ)‖ = 2 by simp]
    have h1 : ε * (L * K3) ≤ b / 8 := by
      have hm : ε * (L * K3) ≤ ε * (L * K3 + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only) hε0.le
      linarith only [hm, hεK3]
    have h2 : 2 * (Lip * |x - α|) ≤ b / 8 := by
      have : Lip * |x - α| ≤ Lip * ρ0 := mul_le_mul_of_nonneg_left hx hLip
      linarith only [this, hρb, hρ0]
    linarith only [hb1, hb2, h1, h2]
  have hmv : ∀ y, |y - x0| ≤ h →
      ‖(Ψ y + (b : ℂ) * y) - (Ψ x0 + (b : ℂ) * x0)‖ ≤ b / 4 * |y - x0| := by
    intro y hy
    have hS : ∀ z ∈ Icc (x0 - h) (x0 + h), |z - α| ≤ ρ0 := fun z hz =>
      hnear z (abs_le.2 ⟨by linarith only [hz.1], by linarith only [hz.2]⟩)
    have := (convex_Icc (x0 - h) (x0 + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z : ℝ => Ψ z + (b : ℂ) * z)
      (f' := fun z => zChain (zB t) (zBD t) zInD N ε 1 z + b) (C := b / 4)
      (fun z _ => by
        have hl : HasDerivAt (fun z : ℝ => (b : ℂ) * (z : ℂ)) (b : ℂ) z := by
          simpa using ((hasDerivAt_id z).ofReal_comp).const_mul (b : ℂ)
        exact ((hasDerivAt_zChain (hasDerivAt_zB t) (hasDerivAt_zBD t) zInD N ε 0 z).add
          hl).hasDerivWithinAt)
      (fun z hz => hderiv z (hS z hz)) ⟨sub_le_self _ hh0.le, le_add_of_nonneg_right hh0.le⟩
      ⟨sub_le_comm.1 (abs_sub_le_iff.1 hy).2, sub_le_iff_le_add'.1 (abs_sub_le_iff.1 hy).1⟩
    simpa [Real.norm_eq_abs] using this
  have hre : ∀ y, |y - x0| ≤ h → |(Ψ y).re - (Ψ x0).re + b * (y - x0)| ≤ b / 4 * |y - x0| := by
    intro y hy
    have h1 := (abs_re_le_norm _).trans (hmv y hy)
    have e : ((Ψ y + (b : ℂ) * y) - (Ψ x0 + (b : ℂ) * x0)).re =
        (Ψ y).re - (Ψ x0).re + b * (y - x0) := by simp; ring
    rwa [e] at h1
  have hhE : 3 * b / 4 * h = (|Kr| + |Cd| / cbrt2 + 1) * E := by
    rw [hhdef, ← mul_assoc, hMb]
  have habs_h : |h| = h := abs_of_pos hh0
  have hplus : (Ψ (x0 + h)).re ≤ -((|Cd| / cbrt2 + 1) * E) := by
    have h1 := hre (x0 + h) (by rw [add_sub_cancel_left, habs_h])
    rw [add_sub_cancel_left, habs_h] at h1
    have h2 := (abs_le.1 h1).2
    have h3 := (abs_le.1 hΨx0).2
    linarith only [h2, h3, hhE]
  have hminus : (|Cd| / cbrt2 + 1) * E ≤ (Ψ (x0 - h)).re := by
    have h1 := hre (x0 - h) (by rw [sub_sub_cancel_left, abs_neg, habs_h])
    rw [sub_sub_cancel_left, abs_neg, habs_h] at h1
    have h2 := (abs_le.1 h1).1
    have h3 := (abs_le.1 hΨx0).1
    linarith only [h2, h3, hhE]
  -- the derivative of the cylinder function along `ν + aw`
  have hbox : ∀ a, |a - x0| ≤ h → |a| ≤ A1 ∧ 0 < a := fun a ha =>
    ⟨(hsmall a (hnear a ha)).1, lt_of_lt_of_le (by positivity) (hsmall a (hnear a ha)).2⟩
  have hpos : ∀ a, |a - x0| ≤ h → 0 < ν + a * w := fun a ha => by
    have := (hbox a ha).2; positivity
  set f : ℝ → ℝ := fun a => besselN ν (ν + a * w) * Real.cos (besselPhiD ν (ν + a * w) - π * t)
    with hfdef
  have hfcyl : ∀ a, |a - x0| ≤ h →
      deriv (cylinderCt ν t) ((ν + a * w : ℝ) : ℂ) = ((f a : ℝ) : ℂ) :=
    fun a ha => deriv_cylinderCt_ofReal hν0.le t (hpos a ha)
  have hwE : w⁻¹ ^ (2 * N + 4) = ε * E := by
    show w⁻¹ ^ (2 * N + 4) = w⁻¹ ^ 2 * (w⁻¹ ^ 2) ^ (N + 1)
    rw [← pow_mul, ← pow_add]; ring_nf
  have hfapprox : ∀ a, |a - x0| ≤ h → |f a - cbrt2 * ε * (Ψ a).re| ≤ |Cd| * ε * E := by
    intro a ha
    have hc := hcyl a (hbox a ha).1 ν hνd (hpos a ha)
    rw [hfcyl a ha, hwE] at hc
    have e : (((f a : ℝ) : ℂ) - (cbrt2 : ℂ) * ((ε : ℝ) : ℂ) * Ψ a).re =
        f a - cbrt2 * ε * (Ψ a).re := by simp
    calc |f a - cbrt2 * ε * (Ψ a).re| ≤ Cd * (ε * E) := by
          rw [← e]; exact (abs_re_le_norm _).trans hc
      _ ≤ |Cd| * (ε * E) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = _ := by ring
  have hcε : 0 < cbrt2 * ε := mul_pos hc0 hε0
  have hkey : cbrt2 * ε * ((|Cd| / cbrt2 + 1) * E) = |Cd| * ε * E + cbrt2 * ε * E := by
    field_simp
  have hcεE : 0 < cbrt2 * ε * E := mul_pos hcε hE0
  have hfp : f (x0 + h) < 0 := by
    have h1 := hfapprox (x0 + h) (by rw [add_sub_cancel_left, habs_h])
    have h2 := mul_le_mul_of_nonneg_left hplus hcε.le
    linarith only [(abs_le.1 h1).2, h2, hkey, hcεE]
  have hfn : 0 < f (x0 - h) := by
    have h1 := hfapprox (x0 - h) (by rw [sub_sub_cancel_left, abs_neg, habs_h])
    have h2 := mul_le_mul_of_nonneg_left hminus hcε.le
    linarith only [(abs_le.1 h1).1, h2, hkey, hcεE]
  have hmem : ∀ z ∈ Icc (x0 - h) (x0 + h), |z - x0| ≤ h := fun z hz =>
    abs_le.2 ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  have haff : Continuous fun a : ℝ => ν + a * w := by fun_prop
  have hmaps : MapsTo (fun a : ℝ => ν + a * w) (Icc (x0 - h) (x0 + h)) (Ioi 0) :=
    fun z hz => mem_Ioi.2 (hpos z (hmem z hz))
  have hcf : ContinuousOn f (Icc (x0 - h) (x0 + h)) :=
    ((continuousOn_besselN ν).comp haff.continuousOn hmaps).mul
      (Real.continuous_cos.comp_continuousOn
        (((continuousOn_besselPhiD' hν0.le).comp haff.continuousOn hmaps).sub continuousOn_const))
  obtain ⟨as, has, hfas⟩ := intermediate_value_Icc' (by linarith only [hh0]) hcf ⟨hfp.le, hfn.le⟩
  have has' := hmem as has
  have hxs := hpos as has'
  have hcos0 : Real.cos (besselPhiD ν (ν + as * w) - π * t) = 0 := by
    have := besselN_pos (ν := ν) hxs
    have hf0 : besselN ν (ν + as * w) * Real.cos (besselPhiD ν (ν + as * w) - π * t) = 0 := hfas
    rcases mul_eq_zero.1 hf0 with h | h
    · linarith only [this, h]
    · exact h
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hcos0
  have hph1 := hph ν hνp as ⟨(hbox as has').2.le, (abs_le.1 (hbox as has').1).2⟩
  have hθ2 := hθc as (lt_of_le_of_lt (hnear as has') hρη)
  have hk0 : k = 0 := by
    have hpk : |π * (k : ℝ)| < π / 2 := by
      have e : π * (k : ℝ) = (besselPhiD ν (ν + as * w) - airyPhi (-(cbrt2 * as)) - π / 2) +
          (airyPhi (-(cbrt2 * as)) - π * t) := by linear_combination -hk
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
  rw [hk0] at hk
  have hφ : besselPhiD ν (ν + as * w) = π * t + π / 2 := by
    push_cast at hk; linarith only [hk]
  have hνx : ν < ν + as * w := by have := (hbox as has').2; nlinarith
  refine ⟨as, has', ?_⟩
  exact (besselSigma_eq_iff (Or.inl ⟨hν0, ht⟩) hνx).2 hφ

end Azurite.DLMF
