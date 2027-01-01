/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxQ

@[expose] public section

/-!
# Bessel's equation in the variable `ζ`, complex `z`

On the cut plane `d/dζ = −zq d/dz` (`ζ′ = −1/(zq)`, `deriv_zetaCut_eq`). The `q`-ODE
`ζ dq/dζ = q/2 + ζq² − q⁴` reads `−zqζq′ = q/2 − z²q⁴` (`qCut_ode`). With a holomorphic
`r = q^{−1/2}` (`rC`, `r²q = 1`) and `ψ = ¾(Dq/q)² − ½D²q/q` (`D = −zq d/dz`; `psiC`), if
`z²u″ + zu′ + ν²(z² − 1)u = 0` then `Y = ru` satisfies `D²Y = (ν²ζ + ψ)Y`
(`liouville_bessel_cx`), the complex form of `liouville_bessel`.
-/

open Filter Topology Set Complex
open scoped Real

namespace Azurite.DLMF

theorem deriv_zetaCut_eq {z : ℂ} (hz : z ∈ slitPlane) : deriv zetaCut z * (z * qCut z) = -1 := by
  have h0 := slitPlane_ne_zero hz
  have h1 := deriv_zetaCut_ne_zero hz
  rw [qCut]; field_simp

theorem hasDerivAt_qCut {z : ℂ} (hz : z ∈ slitPlane) : HasDerivAt qCut (deriv qCut z) z :=
  (differentiableOn_qCut.differentiableAt (isOpen_slitPlane.mem_nhds hz)).hasDerivAt

theorem hasDerivAt_deriv_qCut {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (deriv qCut) (deriv (deriv qCut) z) z :=
  ((differentiableOn_qCut.deriv isOpen_slitPlane).differentiableAt
    (isOpen_slitPlane.mem_nhds hz)).hasDerivAt

/-- **The `q`-ODE**: `−zqζq′ = q/2 − z²q⁴` (i.e. `ζ dq/dζ = q/2 + ζq² − q⁴`). -/
theorem qCut_ode {z : ℂ} (hz : z ∈ slitPlane) :
    -(z * qCut z * zetaCut z * deriv qCut z) = qCut z / 2 - z ^ 2 * qCut z ^ 4 := by
  have hev : (fun v => qCut v ^ 2 * (1 - v ^ 2)) =ᶠ[𝓝 z] zetaCut := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with v hv using qCut_sq hv
  have h1 : HasDerivAt (fun v => qCut v ^ 2 * (1 - v ^ 2))
      (2 * qCut z * deriv qCut z * (1 - z ^ 2) + qCut z ^ 2 * (-(2 * z))) z := by
    have := ((hasDerivAt_qCut hz).pow 2).mul ((hasDerivAt_pow 2 z).const_sub 1)
    convert this using 1; simp
  have E1 := h1.unique ((hasDerivAt_zetaCut hz).congr_of_eventuallyEq hev)
  have E2 := deriv_zetaCut_eq hz
  rw [← qCut_sq hz]
  linear_combination (-(z * qCut z ^ 2) / 2) * E1 + (-(qCut z) / 2) * E2

theorem exists_rC : ∃ r : ℂ → ℂ, DifferentiableOn ℂ r slitPlane ∧
    (∀ z ∈ slitPlane, r z ^ 2 * qCut z = 1) ∧
      r 1 = ((unifQ (unifZeta 1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  obtain ⟨L, hL, he⟩ := exists_log_slitPlane differentiableOn_qCut fun z hz => qCut_ne_zero hz
  set r0 : ℂ → ℂ := fun z => cexp (-(L z) / 2)
  have hr0 : ∀ z ∈ slitPlane, r0 z ^ 2 * qCut z = 1 := fun z hz => by
    simp only [r0]
    rw [← he z hz, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    push_cast; ring_nf; exact Complex.exp_zero
  have h1s : (1 : ℂ) ∈ slitPlane := Or.inl (by simp)
  set Q := unifQ (unifZeta 1)
  have hQ : 0 < Q := unifQ_pos _
  set c : ℝ := Q ^ (-(1 / 2 : ℝ))
  have hc2 : (c : ℂ) ^ 2 * Q = 1 := by
    have : c ^ 2 * Q = 1 := by
      simp only [c]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
      norm_num
      rw [Real.rpow_neg_one]; field_simp
    exact_mod_cast this
  have hq1 : qCut 1 = (Q : ℂ) := by simpa using qCut_ofReal (x := 1) one_pos
  have hr01 : r0 1 ≠ 0 := Complex.exp_ne_zero _
  refine ⟨fun z => c / r0 1 * r0 z, fun z hz => ?_, fun z hz => ?_, ?_⟩
  · exact (differentiableAt_const _).mul (((hL z hz).neg.div_const 2).cexp.differentiableAt
      (isOpen_slitPlane.mem_nhds hz)) |>.differentiableWithinAt
  · have h1 := hr0 1 h1s
    have h := hr0 z hz
    rw [hq1] at h1
    field_simp
    linear_combination (c : ℂ) ^ 2 * h - (c : ℂ) ^ 2 * h1 + r0 1 ^ 2 * hc2
  · simp only; field_simp

/-- A holomorphic `q^{−1/2}` on the cut plane (`r²q = 1`), positive at `z = 1`. -/
noncomputable def rC : ℂ → ℂ := Classical.choose exists_rC

theorem differentiableOn_rC : DifferentiableOn ℂ rC slitPlane :=
  (Classical.choose_spec exists_rC).1

theorem rC_sq {z : ℂ} (hz : z ∈ slitPlane) : rC z ^ 2 * qCut z = 1 :=
  (Classical.choose_spec exists_rC).2.1 z hz

theorem rC_one : rC 1 = ((unifQ (unifZeta 1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) :=
  (Classical.choose_spec exists_rC).2.2


/-- `ψ = ¾(Dq/q)² − ½D²q/q`, `D = −zq d/dz`. -/
noncomputable def psiC (z : ℂ) : ℂ :=
  3 / 4 * z ^ 2 * deriv qCut z ^ 2 -
    1 / 2 * z * (qCut z * deriv qCut z + z * deriv qCut z ^ 2 + z * qCut z * deriv (deriv qCut) z)

theorem differentiableOn_psiC : DifferentiableOn ℂ psiC slitPlane := by
  have h1 := differentiableOn_qCut.deriv isOpen_slitPlane
  have h2 := h1.deriv isOpen_slitPlane
  have hq := differentiableOn_qCut
  have hid : DifferentiableOn ℂ (fun z : ℂ => z) slitPlane := differentiableOn_id
  exact ((((differentiableOn_const (3 / 4 : ℂ)).mul (hid.pow 2)).mul (h1.pow 2)).sub
    (((differentiableOn_const (1 / 2 : ℂ)).mul hid).mul
      (((hq.mul h1).add (hid.mul (h1.pow 2))).add ((hid.mul hq).mul h2))))

/-- **The Liouville transformation of Bessel's equation, complex `z`**: if
`z²u″ + zu′ + ν²(z² − 1)u = 0` on the cut plane and `Y = q^{−1/2}u`, `Y₁ = DY = −zqY′`, then
`DY₁ = (ν²ζ + ψ)Y`. -/
theorem liouville_bessel_cx {ν : ℂ} {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u slitPlane)
    (hu2 : ∀ z ∈ slitPlane, z ^ 2 * deriv (deriv u) z + z * deriv u z + ν ^ 2 * (z ^ 2 - 1) * u z = 0)
    {z : ℂ} (hz : z ∈ slitPlane) :
    -(z * qCut z * deriv (fun v => -(v * qCut v * deriv (fun w => rC w * u w) v)) z) =
      (ν ^ 2 * zetaCut z + psiC z) * (rC z * u z) := by
  have hO := isOpen_slitPlane
  have hdu := hu.deriv hO
  have hddu := hdu.deriv hO
  have hdr := differentiableOn_rC.deriv hO
  have hddr := hdr.deriv hO
  have dA : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f slitPlane → ∀ v ∈ slitPlane,
      HasDerivAt f (deriv f v) v := fun hf v hv => (hf.differentiableAt (hO.mem_nhds hv)).hasDerivAt
  -- `Y′ = r′u + ru′` near `z`
  have hY : ∀ v ∈ slitPlane, deriv (fun w => rC w * u w) v = deriv rC v * u v + rC v * deriv u v :=
    fun v hv => ((dA differentiableOn_rC v hv).mul (dA hu v hv)).deriv
  have hev : (fun v => -(v * qCut v * deriv (fun w => rC w * u w) v)) =ᶠ[𝓝 z]
      fun v => -(v * qCut v * (deriv rC v * u v + rC v * deriv u v)) := by
    filter_upwards [hO.mem_nhds hz] with v hv; rw [hY v hv]
  have hD : HasDerivAt (fun v => -(v * qCut v * (deriv rC v * u v + rC v * deriv u v)))
      (-((qCut z + z * deriv qCut z) * (deriv rC z * u z + rC z * deriv u z) +
        z * qCut z * (deriv (deriv rC) z * u z + deriv rC z * deriv u z +
          (deriv rC z * deriv u z + rC z * deriv (deriv u) z)))) z := by
    have := (((hasDerivAt_id z).mul (hasDerivAt_qCut hz)).mul
      (((dA hdr z hz).mul (dA hu z hz)).add ((dA differentiableOn_rC z hz).mul (dA hdu z hz)))).neg
    convert this using 1
    · funext v; simp only [Pi.neg_apply, Pi.mul_apply, Pi.add_apply, id]
    · simp only [Pi.mul_apply, Pi.add_apply, id]; ring
  rw [hev.deriv_eq, hD.deriv]
  -- relations from `r²q = 1`
  have R2at : ∀ v ∈ slitPlane, 2 * rC v * deriv rC v * qCut v + rC v ^ 2 * deriv qCut v = 0 := by
    intro v hv
    have h' : HasDerivAt (fun v => rC v ^ 2 * qCut v)
        (2 * rC v * deriv rC v * qCut v + rC v ^ 2 * deriv qCut v) v := by
      have := ((dA differentiableOn_rC v hv).pow 2).mul (hasDerivAt_qCut hv)
      convert this using 1; simp
    have hevv : (fun v => rC v ^ 2 * qCut v) =ᶠ[𝓝 v] fun _ => (1 : ℂ) := by
      filter_upwards [hO.mem_nhds hv] with w hw using rC_sq hw
    exact h'.unique ((hasDerivAt_const v (1 : ℂ)).congr_of_eventuallyEq hevv)
  have hR2 := R2at z hz
  have hevR2 : (fun v => 2 * rC v * deriv rC v * qCut v + rC v ^ 2 * deriv qCut v) =ᶠ[𝓝 z]
      fun _ => (0 : ℂ) := by
    filter_upwards [hO.mem_nhds hz] with v hv using R2at v hv
  have hR3' : HasDerivAt (fun v => 2 * rC v * deriv rC v * qCut v + rC v ^ 2 * deriv qCut v)
      (2 * deriv rC z * deriv rC z * qCut z + 2 * rC z * deriv (deriv rC) z * qCut z +
        2 * rC z * deriv rC z * deriv qCut z + 2 * rC z * deriv rC z * deriv qCut z +
        rC z ^ 2 * deriv (deriv qCut) z) z := by
    have := ((((dA differentiableOn_rC z hz).const_mul 2).mul (dA hdr z hz)).mul
      (hasDerivAt_qCut hz)).add (((dA differentiableOn_rC z hz).pow 2).mul
        (hasDerivAt_deriv_qCut hz))
    convert this using 1; simp; ring
  have hR3 := hR3'.unique ((hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq hevR2)
  have hR1 := rC_sq hz
  have hB := hu2 z hz
  have hZ := qCut_sq hz
  have hz0 := slitPlane_ne_zero hz
  have hq0 := qCut_ne_zero hz
  have hr0 : rC z ≠ 0 := fun h => by rw [h] at hR1; simp at hR1
  -- solve for `r′`, `r″`, `u″`
  have hrd : deriv rC z = -(rC z * deriv qCut z) / (2 * qCut z) := by
    field_simp
    have : rC z * (2 * deriv rC z * qCut z + rC z * deriv qCut z) = 0 := by
      linear_combination hR2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hr0
    · linear_combination h
  have hrdd : deriv (deriv rC) z = -(2 * deriv rC z * deriv rC z * qCut z +
      4 * rC z * deriv rC z * deriv qCut z + rC z ^ 2 * deriv (deriv qCut) z) /
        (2 * rC z * qCut z) := by
    field_simp; linear_combination hR3
  have hudd : deriv (deriv u) z = -(z * deriv u z + ν ^ 2 * (z ^ 2 - 1) * u z) / z ^ 2 := by
    field_simp; linear_combination hB
  rw [hrdd, hudd, hrd, ← hZ, psiC]
  field_simp
  ring

end Azurite.DLMF
