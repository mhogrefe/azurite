/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section47
public import Azurite.Texts.DLMF.Chapter10.Section48
public import Azurite.Texts.DLMF.Chapter10.Section20CxY
public import Azurite.Texts.DLMF.Chapter10.Section20CxDFinal
public import Azurite.Texts.DLMF.Chapter10.Section41Unif

@[expose] public section

/-!
# DLMF §10.57: Uniform asymptotic expansions of the spherical Bessel functions for large order

* `sphPre ((n + ½)z) = π^{1/2}/((2n + 1)z)^{1/2}` (`sphPre_order`). With it the expansions for `n → ∞`, uniform in `z`, follow from
  §10.20 (`|ph z| ≤ π − δ`): `sphJ_uniform`, `sphY_uniform`, `sphH1_uniform`, `sphH2_uniform`, and from §10.41 (`|ph z| ≤ ½π − δ`):
  `sphI1_uniform`, `sphK_uniform`; `sphI2_uniform` by 10.47.11. The error terms are those of §§10.20, 10.41 with `ν = n + ½`.
* **10.57.1** (`dlmf_10_57_1`) and the same formula for the other six functions (`dlmf_10_57_1_others`), for `z` off the cut
  `(−∞, 0]`, where the derivatives of the principal values exist. `sphJ_deriv_uniform` is the resulting expansion of
  `𝗃_n′((n + ½)z)`.
-/

open Complex Filter Topology
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-- `n + ½` as a real number. -/
noncomputable def halfOrder (n : ℕ) : ℝ := n + 1 / 2

theorem halfOrder_pos (n : ℕ) : 0 < halfOrder n := by unfold halfOrder; positivity

theorem ofReal_halfOrder (n : ℕ) : ((halfOrder n : ℝ) : ℂ) = n + 1 / 2 := by rw [halfOrder]; push_cast; ring

theorem exists_halfOrder_ge (ν₀ : ℝ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ν₀ ≤ halfOrder n := by
  obtain ⟨m, hm⟩ := exists_nat_ge ν₀
  refine ⟨m, fun n hn => ?_⟩
  have : (m : ℝ) ≤ n := Nat.cast_le.2 hn
  rw [halfOrder]; linarith

theorem halfOrder_mul_ne_zero (n : ℕ) {z : ℂ} (hz : z ≠ 0) : ((n : ℂ) + 1 / 2) * z ≠ 0 := by
  rw [← ofReal_halfOrder]; exact mul_ne_zero (ofReal_ne_zero.2 (halfOrder_pos n).ne') hz

theorem halfOrder_mul_mem_slitPlane (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) : ((n : ℂ) + 1 / 2) * z ∈ slitPlane := by
  rw [← ofReal_halfOrder, mem_slitPlane_iff_arg, arg_ofReal_mul (halfOrder_pos n) z]
  exact ⟨(mem_slitPlane_iff_arg.1 hz).1, mul_ne_zero (ofReal_ne_zero.2 (halfOrder_pos n).ne') (slitPlane_ne_zero hz)⟩

/-- `√(½π/((n + ½)z)) = π^{1/2}/((2n + 1)z)^{1/2}`. -/
theorem sphPre_order (n : ℕ) (z : ℂ) :
    sphPre ((n + 1 / 2) * z) = ((√π : ℝ) : ℂ) / ((2 * n + 1) * z) ^ (1 / 2 : ℂ) := by
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  have e : (((1 / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = ((√(1 / 2) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow h2.le]; push_cast; rfl
  have hs : ((√(1 / 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 h2).ne'
  rw [show ((n : ℂ) + 1 / 2) * z = ((1 / 2 : ℝ) : ℂ) * ((2 * n + 1) * z) by push_cast; ring, sphPre, ofReal_pos_mul_cpow h2,
    cpow_neg, cpow_neg, e, show π / 2 = π * (1 / 2) by ring, Real.sqrt_mul Real.pi_pos.le, ofReal_mul]
  field_simp

/-! ### The expansions -/

/-- `𝗃_n((n + ½)z)` for `n → ∞`, uniformly for `|ph z| ≤ π − δ`: 10.20.4 with `ν = n + ½`. -/
theorem sphJ_uniform {N : ℕ} (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) :
    ∃ (C : ℝ) (n₀ : ℕ), ∀ n ≥ n₀, ∀ z : ℂ, z ≠ 0 → |arg z| ≤ π - δ → ∃ η : ℂ,
      sphJ n ((n + 1 / 2) * z) = ((√π : ℝ) : ℂ) / ((2 * n + 1) * z) ^ (1 / 2 : ℂ) *
        (((√2 : ℝ) : ℂ) * (rC z)⁻¹ * ((halfOrder n ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) *
          (airyAi (cN (halfOrder n) * zetaCut z) * sumAc ucAh (cN (halfOrder n)) N z +
            airyAiD (cN (halfOrder n) * zetaCut z) * sumBc ucBh (cN (halfOrder n)) N z + η)) ∧
      ‖η‖ ≤ C * envP (halfOrder n) z / halfOrder n ^ (2 * N - 1) := by
  obtain ⟨C, ν₀, -, -, h⟩ := dlmf_10_20_4_complex hN hδ hδπ
  obtain ⟨n₀, hn₀⟩ := exists_halfOrder_ge ν₀
  refine ⟨C, n₀, fun n hn z hz ha => ?_⟩
  obtain ⟨η, h1, h2⟩ := h _ (hn₀ n hn) z hz ha
  refine ⟨η, ?_, h2⟩
  rw [← h1, ← sphPre_order, ofReal_halfOrder]
  exact (dlmf_10_47_3 n (halfOrder_mul_ne_zero n hz)).1

/-- `𝗒_n((n + ½)z)` for `n → ∞`, uniformly for `|ph z| ≤ π − δ`: 10.20.5 with `ν = n + ½`. -/
theorem sphY_uniform {N : ℕ} (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) :
    ∃ (C : ℝ) (n₀ : ℕ), ∀ n ≥ n₀, ∀ z : ℂ, z ≠ 0 → |arg z| ≤ π - δ → ∃ η : ℂ,
      sphY n ((n + 1 / 2) * z) = ((√π : ℝ) : ℂ) / ((2 * n + 1) * z) ^ (1 / 2 : ℂ) *
        -(((√2 : ℝ) : ℂ) * (rC z)⁻¹ * ((halfOrder n ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) *
          (airyBi (cN (halfOrder n) * zetaCut z) * sumAc ucAh (cN (halfOrder n)) N z +
            airyBiD (cN (halfOrder n) * zetaCut z) * sumBc ucBh (cN (halfOrder n)) N z + η)) ∧
      ‖η‖ ≤ C * (envP (halfOrder n) z + envPH (halfOrder n) z) / halfOrder n ^ (2 * N - 1) := by
  obtain ⟨C, ν₀, -, -, h⟩ := dlmf_10_20_5_complex hN hδ hδπ
  obtain ⟨n₀, hn₀⟩ := exists_halfOrder_ge ν₀
  refine ⟨C, n₀, fun n hn z hz ha => ?_⟩
  obtain ⟨η, h1, h2⟩ := h _ (hn₀ n hn) z hz ha
  refine ⟨η, ?_, h2⟩
  rw [← h1, ← sphPre_order, ofReal_halfOrder]
  rfl

/-- `𝗁⁽¹⁾_n((n + ½)z)` for `n → ∞`, uniformly for `|ph z| ≤ π − δ`: 10.20.6 with `ν = n + ½`. In the closed upper half-plane the error
has the size of the recessive function. -/
theorem sphH1_uniform {N : ℕ} (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) :
    ∃ (C : ℝ) (n₀ : ℕ), ∀ n ≥ n₀, ∀ z : ℂ, z ≠ 0 → |arg z| ≤ π - δ → ∃ η : ℂ,
      sphH1 n ((n + 1 / 2) * z) = ((√π : ℝ) : ℂ) / ((2 * n + 1) * z) ^ (1 / 2 : ℂ) *
        (lamH (halfOrder n) * (rC z)⁻¹ * (apprWH (halfOrder n) N z + η)) ∧
      ‖η‖ ≤ C * (envP (halfOrder n) z + envPH (halfOrder n) z) / halfOrder n ^ (2 * N - 1) ∧
      (0 ≤ z.im → ‖η‖ ≤ C * envPH (halfOrder n) z / halfOrder n ^ (2 * N - 1)) := by
  obtain ⟨C, ν₀, -, -, h⟩ := dlmf_10_20_6_H1_complex hN hδ hδπ
  obtain ⟨n₀, hn₀⟩ := exists_halfOrder_ge ν₀
  refine ⟨C, n₀, fun n hn z hz ha => ?_⟩
  obtain ⟨η, h1, h2⟩ := h _ (hn₀ n hn) z hz ha
  refine ⟨η, ?_, h2⟩
  rw [← h1, ← sphPre_order, ofReal_halfOrder]
  rfl

/-- `𝗁⁽²⁾_n((n + ½)z)` for `n → ∞`, uniformly for `|ph z| ≤ π − δ`: 10.20.6 with `ν = n + ½`. In the closed lower half-plane the error
has the size of the recessive function. -/
theorem sphH2_uniform {N : ℕ} (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) :
    ∃ (C : ℝ) (n₀ : ℕ), ∀ n ≥ n₀, ∀ z : ℂ, z ≠ 0 → |arg z| ≤ π - δ → ∃ η : ℂ,
      sphH2 n ((n + 1 / 2) * z) = ((√π : ℝ) : ℂ) / ((2 * n + 1) * z) ^ (1 / 2 : ℂ) *
        (conj (lamH (halfOrder n)) * (rC z)⁻¹ * (apprWH2 (halfOrder n) N z + η)) ∧
      ‖η‖ ≤ C * (envP (halfOrder n) z + envPH (halfOrder n) z) / halfOrder n ^ (2 * N - 1) ∧
      (z.im ≤ 0 → ‖η‖ ≤ C * envPH (halfOrder n) z / halfOrder n ^ (2 * N - 1)) := by
  obtain ⟨C, ν₀, -, -, h⟩ := dlmf_10_20_6_H2_complex hN hδ hδπ
  obtain ⟨n₀, hn₀⟩ := exists_halfOrder_ge ν₀
  refine ⟨C, n₀, fun n hn z hz ha => ?_⟩
  obtain ⟨η, h1, h2⟩ := h _ (hn₀ n hn) z hz ha
  refine ⟨η, ?_, h2⟩
  rw [← h1, ← sphPre_order, ofReal_halfOrder]
  rfl

/-- `𝗂⁽¹⁾_n((n + ½)z)` for `n → ∞`, uniformly for `|ph z| ≤ ½π − δ`: 10.41.3 with `ν = n + ½`. -/
theorem sphI1_uniform {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (N : ℕ) :
    ∃ (C : ℝ) (n₀ : ℕ), ∀ n ≥ n₀, ∀ z : ℂ, z ≠ 0 → |arg z| ≤ π / 2 - δ → ∃ ρ : ℂ, ‖ρ‖ ≤ C / halfOrder n ^ (N + 1) ∧
      sphI1 n ((n + 1 / 2) * z) = ((√π : ℝ) : ℂ) / ((2 * n + 1) * z) ^ (1 / 2 : ℂ) *
        (cexp (halfOrder n * besselEta z) / ((√(2 * π * halfOrder n) : ℝ) * (1 + z ^ 2) ^ (1 / 4 : ℂ)) *
          (∑ k ∈ Finset.range (N + 1), debyeUC k ((1 + z ^ 2) ^ (-1 / 2 : ℂ)) / (halfOrder n : ℂ) ^ k + ρ)) := by
  obtain ⟨C, ν₀, h⟩ := dlmf_10_41_3 hδ hδ' N
  obtain ⟨n₀, hn₀⟩ := exists_halfOrder_ge ν₀
  refine ⟨C, n₀, fun n hn z hz ha => ?_⟩
  obtain ⟨ρ, h1, h2⟩ := h _ z (hn₀ n hn) hz ha
  refine ⟨ρ, h1, ?_⟩
  rw [← h2, ← sphPre_order, ofReal_halfOrder]
  exact dlmf_10_47_7 n (halfOrder_mul_ne_zero n hz)

/-- `𝗄_n((n + ½)z)` for `n ≥ 1`, uniformly for `|ph z| ≤ ½π − δ`: 10.41.4 with `ν = n + ½`. -/
theorem sphK_uniform {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ C : ℝ, ∀ n ≥ 1, ∀ z : ℂ, z ≠ 0 → |arg z| ≤ π / 2 - δ → ∃ ρ : ℂ, ‖ρ‖ ≤ C / halfOrder n ^ (N + 1) ∧
      sphK n ((n + 1 / 2) * z) = ((√π : ℝ) : ℂ) / ((2 * n + 1) * z) ^ (1 / 2 : ℂ) *
        ((√(π / (2 * halfOrder n)) : ℝ) * cexp (-(halfOrder n * besselEta z)) / (1 + z ^ 2) ^ (1 / 4 : ℂ) *
          (∑ k ∈ Finset.range (N + 1), (-1) ^ k * debyeUC k ((1 + z ^ 2) ^ (-1 / 2 : ℂ)) / (halfOrder n : ℂ) ^ k + ρ)) := by
  obtain ⟨C, h⟩ := dlmf_10_41_4 hδ N
  refine ⟨C, fun n hn z hz ha => ?_⟩
  have h1n : 1 ≤ halfOrder n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [halfOrder]; linarith
  obtain ⟨ρ, h1, h2⟩ := h _ z h1n hz ha
  refine ⟨ρ, h1, ?_⟩
  rw [← h2, ← sphPre_order, ofReal_halfOrder]
  rfl

/-- `𝗂⁽²⁾_n((n + ½)z) = 𝗂⁽¹⁾_n + (−1)ⁿ(2/π)𝗄_n` (10.47.11) for `n → ∞`, uniformly for `|ph z| ≤ ½π − δ`. Both parts are needed: either one
can be the dominant one, as `ℜη` takes both signs. -/
theorem sphI2_uniform {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (N : ℕ) :
    ∃ (C : ℝ) (n₀ : ℕ), ∀ n ≥ n₀, ∀ z : ℂ, z ≠ 0 → |arg z| ≤ π / 2 - δ → ∃ ρ₁ ρ₂ : ℂ,
      ‖ρ₁‖ ≤ C / halfOrder n ^ (N + 1) ∧ ‖ρ₂‖ ≤ C / halfOrder n ^ (N + 1) ∧
      sphI2 n ((n + 1 / 2) * z) = ((√π : ℝ) : ℂ) / ((2 * n + 1) * z) ^ (1 / 2 : ℂ) *
        (cexp (halfOrder n * besselEta z) / ((√(2 * π * halfOrder n) : ℝ) * (1 + z ^ 2) ^ (1 / 4 : ℂ)) *
          (∑ k ∈ Finset.range (N + 1), debyeUC k ((1 + z ^ 2) ^ (-1 / 2 : ℂ)) / (halfOrder n : ℂ) ^ k + ρ₁) +
        (-1) ^ n * (2 / π) *
          ((√(π / (2 * halfOrder n)) : ℝ) * cexp (-(halfOrder n * besselEta z)) / (1 + z ^ 2) ^ (1 / 4 : ℂ) *
            (∑ k ∈ Finset.range (N + 1), (-1) ^ k * debyeUC k ((1 + z ^ 2) ^ (-1 / 2 : ℂ)) / (halfOrder n : ℂ) ^ k + ρ₂))) := by
  obtain ⟨C₁, n₁, h1⟩ := sphI1_uniform hδ hδ' N
  obtain ⟨C₂, h2⟩ := sphK_uniform hδ N
  refine ⟨max C₁ C₂, max n₁ 1, fun n hn z hz ha => ?_⟩
  obtain ⟨ρ₁, a1, a2⟩ := h1 n ((le_max_left _ _).trans hn) z hz ha
  obtain ⟨ρ₂, b1, b2⟩ := h2 n ((le_max_right _ _).trans hn) z hz ha
  have hp : 0 < halfOrder n ^ (N + 1) := pow_pos (halfOrder_pos n) _
  refine ⟨ρ₁, ρ₂, a1.trans (div_le_div_of_nonneg_right (le_max_left _ _) hp.le),
    b1.trans (div_le_div_of_nonneg_right (le_max_right _ _) hp.le), ?_⟩
  rw [sphI2_eq_add n (halfOrder_mul_ne_zero n hz), a2, b2]
  ring

/-! ### Derivatives -/

theorem hasDerivAt_sphPre {w : ℂ} (hw : w ∈ slitPlane) : HasDerivAt sphPre (-(sphPre w / (2 * w))) w := by
  have hw0 := slitPlane_ne_zero hw
  refine (((hasDerivAt_id w).cpow_const (c := (-(1 / 2) : ℂ)) hw).const_mul ((√(π / 2) : ℝ) : ℂ)).congr_deriv ?_
  simp only [id]
  rw [cpow_sub _ _ hw0, cpow_one, sphPre]
  field_simp

/-- 10.57.1 for `f = √(½π/·)·G`. -/
theorem deriv_sphPre_mul (n : ℕ) {f G : ℂ → ℂ} (hf : ∀ w ≠ 0, f w = sphPre w * G w) (hG : DifferentiableOn ℂ G slitPlane)
    {z : ℂ} (hz : z ∈ slitPlane) : deriv f ((n + 1 / 2) * z) =
      ((√π : ℝ) : ℂ) / ((2 * n + 1) * z) ^ (1 / 2 : ℂ) * deriv G ((n + 1 / 2) * z) -
        ((√π : ℝ) : ℂ) / ((2 * n + 1) * z) ^ (3 / 2 : ℂ) * G ((n + 1 / 2) * z) := by
  have hw := halfOrder_mul_mem_slitPlane n hz
  have hz0 := slitPlane_ne_zero hz
  have h2n : (2 * n + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * n))
  have hx : (2 * n + 1) * z ≠ 0 := mul_ne_zero h2n hz0
  have hp : ((2 * n + 1) * z) ^ (1 / 2 : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff, hx]
  have hd := (hasDerivAt_sphPre hw).fun_mul ((hG.differentiableAt (isOpen_slitPlane.mem_nhds hw)).hasDerivAt)
  have he : f =ᶠ[𝓝 ((n + 1 / 2) * z)] fun w => sphPre w * G w :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds (slitPlane_ne_zero hw)) hf
  rw [he.deriv_eq, hd.deriv, sphPre_order, show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, cpow_add _ _ hx, cpow_one,
    show 2 * (((n : ℂ) + 1 / 2) * z) = (2 * n + 1) * z by ring]
  field_simp
  ring

/-- **DLMF 10.57.1**, `z ∉ (−∞, 0]`. -/
theorem dlmf_10_57_1 (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) : deriv (sphJ n) ((n + 1 / 2) * z) =
    ((√π : ℝ) : ℂ) / ((2 * n + 1) * z) ^ (1 / 2 : ℂ) * deriv (besselJ (n + 1 / 2)) ((n + 1 / 2) * z) -
      ((√π : ℝ) : ℂ) / ((2 * n + 1) * z) ^ (3 / 2 : ℂ) * besselJ (n + 1 / 2) ((n + 1 / 2) * z) :=
  deriv_sphPre_mul n (fun _ hw => (dlmf_10_47_3 n hw).1)
    (fun _ hw => (hasDerivAt_besselJ _ hw).differentiableAt.differentiableWithinAt) hz

/-- "Similarly for the expansions of the derivatives of the other six functions": **DLMF 10.57.1** for `𝗒`, `𝗁⁽¹⁾`, `𝗁⁽²⁾`, `𝗂⁽¹⁾`,
`𝗂⁽²⁾`, `𝗄`. -/
theorem dlmf_10_57_1_others (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) {f G : ℂ → ℂ}
    (h : (f, G) ∈ [(sphY n, besselY (n + 1 / 2)), (sphH1 n, hankelH1 (n + 1 / 2)), (sphH2 n, hankelH2 (n + 1 / 2)),
      (sphI1 n, besselI (n + 1 / 2)), (sphI2 n, besselI (-n - 1 / 2)), (sphK n, besselK (n + 1 / 2))]) :
    deriv f ((n + 1 / 2) * z) =
      ((√π : ℝ) : ℂ) / ((2 * n + 1) * z) ^ (1 / 2 : ℂ) * deriv G ((n + 1 / 2) * z) -
        ((√π : ℝ) : ℂ) / ((2 * n + 1) * z) ^ (3 / 2 : ℂ) * G ((n + 1 / 2) * z) := by
  have dJ : ∀ ν, DifferentiableOn ℂ (besselJ ν) slitPlane := fun ν _ hw =>
    (hasDerivAt_besselJ ν hw).differentiableAt.differentiableWithinAt
  have dY : ∀ ν, DifferentiableOn ℂ (besselY ν) slitPlane := fun ν _ hw =>
    (hasDerivAt_besselY_rec ν hw).differentiableAt.differentiableWithinAt
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact deriv_sphPre_mul n (fun _ _ => rfl) (dY _) hz
  · exact deriv_sphPre_mul n (fun _ _ => rfl) ((dJ _).add ((dY _).const_mul I)) hz
  · exact deriv_sphPre_mul n (fun _ _ => rfl) ((dJ _).sub ((dY _).const_mul I)) hz
  · exact deriv_sphPre_mul n (fun _ hw => dlmf_10_47_7 n hw) (differentiableOn_besselI _) hz
  · exact deriv_sphPre_mul n (fun _ _ => rfl) (differentiableOn_besselI _) hz
  · exact deriv_sphPre_mul n (fun _ _ => rfl) (besselK_analytic _).differentiableOn hz

/-- `𝗃_n′((n + ½)z)` for `n → ∞`, uniformly for `|ph z| ≤ π − δ`: 10.57.1 with 10.20.7 and 10.20.4, `ν = n + ½`. -/
theorem sphJ_deriv_uniform {N : ℕ} (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) :
    ∃ (C : ℝ) (n₀ : ℕ), ∀ n ≥ n₀, ∀ z : ℂ, z ≠ 0 → |arg z| ≤ π - δ → ∃ η₁ η₂ : ℂ,
      deriv (sphJ n) ((n + 1 / 2) * z) = ((√π : ℝ) : ℂ) / ((2 * n + 1) * z) ^ (1 / 2 : ℂ) *
        (-(((√2 : ℝ) : ℂ) / z * rC z *
          (airyAi (cN (halfOrder n) * zetaCut z) * ((halfOrder n ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * sumCc (cN (halfOrder n)) N z +
            airyAiD (cN (halfOrder n) * zetaCut z) * ((halfOrder n ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) *
              sumDc (cN (halfOrder n)) N z)) + η₁) -
        ((√π : ℝ) : ℂ) / ((2 * n + 1) * z) ^ (3 / 2 : ℂ) *
          (((√2 : ℝ) : ℂ) * (rC z)⁻¹ * ((halfOrder n ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) *
            (airyAi (cN (halfOrder n) * zetaCut z) * sumAc ucAh (cN (halfOrder n)) N z +
              airyAiD (cN (halfOrder n) * zetaCut z) * sumBc ucBh (cN (halfOrder n)) N z + η₂)) ∧
      ‖η₁‖ ≤ C / halfOrder n ^ (2 * N) * (‖((√2 : ℝ) : ℂ) / z * rC z‖ * halfOrder n ^ (-(2 / 3 : ℝ)) *
        ((1 + ‖cN (halfOrder n) * zetaCut z‖) ^ (1 / 4 : ℝ) * kapF z ^ halfOrder n)) ∧
      ‖η₂‖ ≤ C * envP (halfOrder n) z / halfOrder n ^ (2 * N - 1) := by
  obtain ⟨C₁, ν₁, -, -, h1⟩ := dlmf_10_20_7_complex N hδ hδπ
  obtain ⟨C₂, ν₂, -, -, h2⟩ := dlmf_10_20_4_complex hN hδ hδπ
  obtain ⟨n₀, hn₀⟩ := exists_halfOrder_ge (max ν₁ ν₂)
  refine ⟨max C₁ C₂, n₀, fun n hn z hz ha => ?_⟩
  have hpos := halfOrder_pos n
  have hs : z ∈ slitPlane := mem_slitPlane_iff_arg.2
    ⟨fun h => by rw [h, abs_of_pos Real.pi_pos] at ha; linarith, hz⟩
  have a1 := h1 _ ((le_max_left _ _).trans (hn₀ n hn)) z hz ha
  obtain ⟨η₂, b1, b2⟩ := h2 _ ((le_max_right _ _).trans (hn₀ n hn)) z hz ha
  refine ⟨_, η₂, ?_, a1.trans ?_, b2.trans ?_⟩
  · rw [← b1, dlmf_10_57_1 n hs, ofReal_halfOrder]; ring
  · have hk : 0 ≤ kapF z := norm_nonneg _
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (envP_nonneg _ _)) (by positivity)

end Azurite.DLMF
