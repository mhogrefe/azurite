/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxReg
public import Azurite.Texts.DLMF.Chapter10.Section20CxResid

@[expose] public section

/-!
# Bessel's `A_k`, `B_k` satisfy §2.8(iii) on the cut plane

With `D = d/dζ = −zq d/dz` (`dOp`), the holomorphic `A_k`, `B_k` (`ucAh`, `ucBh`) and the
Liouville `ψ` (`psiC`) satisfy 2.8.17–2.8.18 on all of `ℂ \ (−∞, 0]`, including `z = 1`
(`caseIIDataC_bessel`); hence `CaseIIDataC.formal` applies.
-/

open Filter Topology Set Complex

namespace Azurite.DLMF

/-- `D = d/dζ = −zq d/dz`. -/
noncomputable def dOp (f : ℂ → ℂ) (z : ℂ) : ℂ := -(z * qCut z * deriv f z)

theorem differentiableOn_dOp {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f slitPlane) :
    DifferentiableOn ℂ (dOp f) slitPlane := by
  unfold dOp
  exact ((differentiableOn_id.mul differentiableOn_qCut).mul (hf.deriv isOpen_slitPlane)).neg

/-- `f′ = (Df)ζ′`. -/
theorem hasDerivAt_of_dOp {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f slitPlane) {z : ℂ}
    (hz : z ∈ slitPlane) : HasDerivAt f (dOp f z * deriv zetaCut z) z := by
  have h := (hf.differentiableAt (isOpen_slitPlane.mem_nhds hz)).hasDerivAt
  refine h.congr_deriv ?_
  have e := deriv_zetaCut_eq hz
  simp only [dOp]
  linear_combination (deriv f z) * e

theorem dOp_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : dOp f z = dOp g z := by
  simp only [dOp, h.deriv_eq]

theorem dOp_ucFun (F : UfQ) {z : ℂ} (hz : z ∈ slitPlane) (hζ : zetaCut z ≠ 0) :
    dOp (ucFun F) z = ucFun (ueD F) z := by
  have e := deriv_zetaCut_eq hz
  simp only [dOp, (hasDerivAt_ucFun F hz hζ).deriv]
  linear_combination (-(ucFun (ueD F) z)) * e

/-- Two functions continuous on the cut plane and equal off `1` are equal on it. -/
theorem eqOn_slit_of_ne_one {f g : ℂ → ℂ} (hf : ContinuousOn f slitPlane)
    (hg : ContinuousOn g slitPlane) (h : ∀ z ∈ slitPlane, z ≠ 1 → f z = g z) {z : ℂ}
    (hz : z ∈ slitPlane) : f z = g z := by
  rcases eq_or_ne z 1 with rfl | hz1
  · have hO := isOpen_slitPlane.mem_nhds hz
    have h1 := (hf.continuousAt hO).tendsto.mono_left (nhdsWithin_le_nhds (s := {(1 : ℂ)}ᶜ))
    have h2 := (hg.continuousAt hO).tendsto.mono_left (nhdsWithin_le_nhds (s := {(1 : ℂ)}ᶜ))
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hO] with w hw1 hw
    exact (h w hw hw1).symm
  · exact h z hz hz1

theorem eventually_slit_ne_one {z : ℂ} (hz : z ∈ slitPlane) (hz1 : z ≠ 1) :
    ∀ᶠ w in 𝓝 z, w ∈ slitPlane ∧ w ≠ 1 :=
  Filter.Eventually.and (isOpen_slitPlane.mem_nhds hz) (isOpen_ne.mem_nhds hz1)

theorem zetaCut_ne_zero_of_ne_one {z : ℂ} (hz1 : z ≠ 1) : zetaCut z ≠ 0 :=
  fun h => hz1 (zetaCut_eq_zero_iff.1 h)

/-- `D` and `D²` of a holomorphic extension of `ucFun F` are evaluations off `1`. -/
theorem dOp_ext {G : ℂ → ℂ} {F : UfQ} (hG : ∀ z ∈ slitPlane, z ≠ 1 → G z = ucFun F z) {z : ℂ}
    (hz : z ∈ slitPlane) (hz1 : z ≠ 1) : dOp G z = ucFun (ueD F) z := by
  have hev : G =ᶠ[𝓝 z] ucFun F := by
    filter_upwards [eventually_slit_ne_one hz hz1] with w hw using hG w hw.1 hw.2
  rw [dOp_congr hev, dOp_ucFun F hz (zetaCut_ne_zero_of_ne_one hz1)]

theorem dOp_dOp_ext {G : ℂ → ℂ} {F : UfQ} (hG : ∀ z ∈ slitPlane, z ≠ 1 → G z = ucFun F z)
    {z : ℂ} (hz : z ∈ slitPlane) (hz1 : z ≠ 1) : dOp (dOp G) z = ucFun (ueD (ueD F)) z := by
  have hev : dOp G =ᶠ[𝓝 z] ucFun (ueD F) := by
    filter_upwards [eventually_slit_ne_one hz hz1] with w hw using dOp_ext hG hw.1 hw.2
  rw [dOp_congr hev, dOp_ucFun _ hz (zetaCut_ne_zero_of_ne_one hz1)]

/-- `A₀ = 1`. -/
theorem ucAh_zero {z : ℂ} (hz : z ∈ slitPlane) : ucAh 0 z = 1 := by
  have hA := (differentiableOn_ucAh 0).analyticOnNhd isOpen_slitPlane
  have h := hA.eqOn_of_preconnected_of_frequently_eq (g := fun _ => (1 : ℂ))
    analyticOnNhd_const isConnected_slitPlane.isPreconnected (slit_of_ucRhp half_mem_ucRhp)
    (frequently_real_near_half fun x hx _ => by
      rw [ucAh_ofReal 0 hx, unifAc_zero, ofReal_one]) hz
  exact h

/-- **Bessel's data for §2.8(iii) on the cut plane.** -/
theorem caseIIDataC_bessel (n : ℕ) :
    CaseIIDataC slitPlane zetaCut (deriv zetaCut) psiC ucAh (fun s => dOp (ucAh s))
      (fun s => dOp (dOp (ucAh s))) ucBh (fun s => dOp (ucBh s)) (fun s => dOp (dOp (ucBh s)))
      n where
  zeta_deriv := fun _ hz => hasDerivAt_zetaCut hz
  A'_zero := fun z hz => by
    have hev : ucAh 0 =ᶠ[𝓝 z] fun _ => (1 : ℂ) := by
      filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw using ucAh_zero hw
    simp only [dOp, hev.deriv_eq, deriv_const, mul_zero, neg_zero]
  A_deriv := fun s _ _ hz => hasDerivAt_of_dOp (differentiableOn_ucAh s) hz
  A'_deriv := fun s _ _ hz => hasDerivAt_of_dOp (differentiableOn_dOp (differentiableOn_ucAh s)) hz
  B_deriv := fun s _ _ hz => hasDerivAt_of_dOp (differentiableOn_ucBh s) hz
  B'_deriv := fun s _ _ hz => hasDerivAt_of_dOp (differentiableOn_dOp (differentiableOn_ucBh s)) hz
  Beq := fun s _ z hz => by
    have dA := differentiableOn_ucAh s
    have dB := differentiableOn_ucBh s
    refine eqOn_slit_of_ne_one (f := fun z => ucBh s z + 2 * zetaCut z * dOp (ucBh s) z)
      (g := fun z => psiC z * ucAh s z - dOp (dOp (ucAh s)) z)
      (dB.continuousOn.add ((continuousOn_const.mul differentiableOn_zetaCut.continuousOn).mul
        (differentiableOn_dOp dB).continuousOn))
      ((differentiableOn_psiC.continuousOn.mul dA.continuousOn).sub
        (differentiableOn_dOp (differentiableOn_dOp dA)).continuousOn) (fun z hz hz1 => ?_) hz
    have hζ := zetaCut_ne_zero_of_ne_one hz1
    rw [ucBh_eq hz hz1, ucAh_eq hz hz1, psiC_eq_ucPsi hz hζ,
      dOp_ext (fun w hw hw1 => ucBh_eq hw hw1) hz hz1,
      dOp_dOp_ext (fun w hw hw1 => ucAh_eq hw hw1) hz hz1]
    exact ucAB_rec1 s hζ
  Aeq := fun s _ z hz => by
    have dA := differentiableOn_ucAh (s + 1)
    have dB := differentiableOn_ucBh s
    refine eqOn_slit_of_ne_one (f := fun z => 2 * dOp (ucAh (s + 1)) z)
      (g := fun z => -dOp (dOp (ucBh s)) z + psiC z * ucBh s z)
      (continuousOn_const.mul (differentiableOn_dOp dA).continuousOn)
      ((differentiableOn_dOp (differentiableOn_dOp dB)).continuousOn.neg.add
        (differentiableOn_psiC.continuousOn.mul dB.continuousOn)) (fun z hz hz1 => ?_) hz
    have hζ := zetaCut_ne_zero_of_ne_one hz1
    rw [ucBh_eq hz hz1, psiC_eq_ucPsi hz hζ,
      dOp_ext (fun w hw hw1 => ucAh_eq hw hw1) hz hz1,
      dOp_dOp_ext (fun w hw hw1 => ucBh_eq hw hw1) hz hz1]
    exact ucAB_rec2 s hζ

end Azurite.DLMF
