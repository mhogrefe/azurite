/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxDCoef

@[expose] public section

/-!
# Identities for the derivative expansions

* `χ𝒜 + 𝒜′ + c²ζ𝓑 = ∑_{k<n}C_k/c^{3k} + E_n/c^{3n}` and `χ𝓑 + c𝒜 + 𝓑′ = c∑_{k≤n}D_k/c^{3k}`
  (`sum_identity_Cc`, `sum_identity_Dc`; `𝒜`, `𝓑` with `n + 1` terms, `c = ν^{2/3}`).
* `DŶ + χŶ = −z r⁻¹ νJ_ν′(νz)` (`besselYc_deriv_id`), from `D r = −χr` (`r²q = 1`).
-/

open Filter Topology Set Complex
open scoped Real

namespace Azurite.DLMF

/-- `∑_{k<n} C_k/c^{3k}`. -/
noncomputable def sumCc (c : ℂ) (n : ℕ) (z : ℂ) : ℂ := ∑ k ∈ Finset.range n, ucCh k z / (c ^ 3) ^ k

/-- `∑_{k<n} D_k/c^{3k}`. -/
noncomputable def sumDc (c : ℂ) (n : ℕ) (z : ℂ) : ℂ := ∑ k ∈ Finset.range n, ucDh k z / (c ^ 3) ^ k

/-- **The `Ai` coefficient.** -/
theorem sum_identity_Cc {c : ℂ} (hc : c ≠ 0) (n : ℕ) (z : ℂ) :
    chiQ z * sumAc ucAh c (n + 1) z + sumAc (fun s => dOp (ucAh s)) c (n + 1) z +
      c ^ 2 * zetaCut z * sumBc ucBh c (n + 1) z = sumCc c n z + ucEh n z / (c ^ 3) ^ n := by
  simp only [sumAc, sumBc, sumCc, Nat.add_sub_cancel, Finset.sum_range_succ, ucCh, ucEh]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  have hterm : ∀ s ∈ Finset.range n, chiQ z * (ucAh s z / (c ^ 3) ^ s) +
      dOp (ucAh s) z / (c ^ 3) ^ s + c ^ 2 * zetaCut z * (ucBh s z / ((c ^ 3) ^ s * c ^ 2)) =
      (dOp (ucAh s) z + zetaCut z * ucBh s z + chiQ z * ucAh s z) / (c ^ 3) ^ s := by
    intro s _
    have : (c ^ 3) ^ s ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hc)
    field_simp
    ring
  calc _ = ∑ s ∈ Finset.range n, (chiQ z * (ucAh s z / (c ^ 3) ^ s) +
        dOp (ucAh s) z / (c ^ 3) ^ s + c ^ 2 * zetaCut z * (ucBh s z / ((c ^ 3) ^ s * c ^ 2))) +
        (chiQ z * (ucAh n z / (c ^ 3) ^ n) + dOp (ucAh n) z / (c ^ 3) ^ n) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
    _ = _ := by rw [Finset.sum_congr rfl hterm]; ring

/-- **The `Ai′` coefficient.** -/
theorem sum_identity_Dc {c : ℂ} (hc : c ≠ 0) (n : ℕ) (z : ℂ) :
    chiQ z * sumBc ucBh c (n + 1) z + c * sumAc ucAh c (n + 1) z +
      sumBc (fun s => dOp (ucBh s)) c (n + 1) z = c * sumDc c (n + 1) z := by
  simp only [sumAc, sumBc, sumDc, Nat.add_sub_cancel]
  rw [Finset.sum_range_succ' (fun k => ucAh k z / (c ^ 3) ^ k),
    Finset.sum_range_succ' (fun k => ucDh k z / (c ^ 3) ^ k)]
  simp only [ucDh, pow_zero, div_one]
  rw [Finset.mul_sum, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  have hterm : ∀ s ∈ Finset.range n, chiQ z * (ucBh s z / ((c ^ 3) ^ s * c ^ 2)) +
      c * (ucAh (s + 1) z / (c ^ 3) ^ (s + 1)) + dOp (ucBh s) z / ((c ^ 3) ^ s * c ^ 2) =
      c * ((ucAh (s + 1) z + (dOp (ucBh s) z + chiQ z * ucBh s z)) / (c ^ 3) ^ (s + 1)) := by
    intro s _
    have : (c ^ 3) ^ s ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hc)
    field_simp
    ring
  calc _ = ∑ s ∈ Finset.range n, (chiQ z * (ucBh s z / ((c ^ 3) ^ s * c ^ 2)) +
        c * (ucAh (s + 1) z / (c ^ 3) ^ (s + 1)) + dOp (ucBh s) z / ((c ^ 3) ^ s * c ^ 2)) +
        c * ucAh 0 z := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
    _ = _ := by rw [Finset.sum_congr rfl hterm]

/-- **`Dr = −χr`.** -/
theorem dOp_rC {z : ℂ} (hz : z ∈ slitPlane) : dOp rC z = -(chiQ z * rC z) := by
  have hO := isOpen_slitPlane
  have hr := differentiableOn_rC.differentiableAt (hO.mem_nhds hz)
  have hq := differentiableOn_qCut.differentiableAt (hO.mem_nhds hz)
  have hq0 := qCut_ne_zero hz
  -- `r²q ≡ 1` near `z`
  have hd : HasDerivAt (fun w => rC w ^ 2 * qCut w)
      (2 * rC z * deriv rC z * qCut z + rC z ^ 2 * deriv qCut z) z := by
    have := (hr.hasDerivAt.pow 2).mul hq.hasDerivAt
    exact this.congr_deriv (by simp only [Pi.pow_apply]; push_cast; ring)
  have hc : (fun w => rC w ^ 2 * qCut w) =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [hO.mem_nhds hz] with w hw using rC_sq hw
  have h0 := hd.unique ((hasDerivAt_const z (1 : ℂ)).congr_of_eventuallyEq hc)
  have hrz : rC z ≠ 0 := rC_ne_zero hz
  have key : 2 * qCut z * deriv rC z = -(deriv qCut z * rC z) := by
    refine mul_left_cancel₀ hrz ?_
    linear_combination h0
  rw [dOp, chiQ, dOp]
  rw [show -(z * qCut z * deriv qCut z) / (2 * qCut z) * rC z = -(z * deriv qCut z * rC z / 2) by
    field_simp]
  linear_combination (-z / 2) * key

/-- **The Liouville transformation for derivatives**: `DŶ + χŶ = −z r⁻¹ νJ_ν′(νz)`. -/
theorem besselYc_deriv_id {ν : ℝ} (hν : 0 < ν) {z : ℂ} (hz : z ∈ slitPlane) :
    dOp (besselYc ν) z + chiQ z * besselYc ν z =
      -(z * (rC z)⁻¹ * (ν * deriv (besselJ ν) (ν * z))) := by
  have hO := isOpen_slitPlane
  have hr := differentiableOn_rC.differentiableAt (hO.mem_nhds hz)
  have hu := hasDerivAt_besselJsc hν hz
  have hY : deriv (besselYc ν) z = deriv rC z * besselJsc ν z +
      rC z * (ν * deriv (besselJ ν) (ν * z)) :=
    (hr.hasDerivAt.mul hu).deriv
  have hdr := dOp_rC hz
  have hsq := rC_sq hz
  have hrz : rC z ≠ 0 := rC_ne_zero hz
  rw [dOp] at hdr
  have h1 : chiQ z * rC z = z * qCut z * deriv rC z := by linear_combination hdr
  have h2 : qCut z * rC z = (rC z)⁻¹ := by
    field_simp; linear_combination hsq
  rw [dOp, hY, besselYc]
  linear_combination besselJsc ν z * h1 - (z * (ν * deriv (besselJ ν) (ν * z))) * h2

end Azurite.DLMF
