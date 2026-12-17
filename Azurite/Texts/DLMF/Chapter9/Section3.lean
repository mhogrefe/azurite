/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section2

@[expose] public section

/-!
# DLMF §9.3: graphics

§9.3 consists of figures; their captions assert nothing beyond what they plot. What is
formalized:

* Figures 9.3.1, 9.3.2 plot `Ai`, `Bi` with the modulus `M` (9.8.3) and `Ai′`, `Bi′` with `N`
  (9.8.7), as envelopes. `M`, `N` are defined here from DLMF's formulas (`airyM`, `airyN`):
  - `|Ai(x)|, |Bi(x)| ≤ M(x)`, `|Ai′(x)|, |Bi′(x)| ≤ N(x)` (`airyM_envelope`, `airyN_envelope`);
  - `M(x) > 0`, `N(x) > 0` (`airyM_pos`, `airyN_pos`), from the Wronskian 9.2.7.
  - The visible growth of `Bi` for `x ≥ 0`: `Bi(x) ≥ Bi(0) > 0`, `Bi′(x) ≥ Bi′(0) > 0`, and
    `Bi(x) → ∞` (`airyBi_ge`, `airyBiD_ge`, `tendsto_airyBi_atTop`).
* Figures 9.3.3–9.3.6 plot `|w(x + iy)|` coloured by phase, for `w = Ai, Bi, Ai′, Bi′`. The
  surfaces are mirror-symmetric in `y` with the phase reversed: `w(z̄) = conj w(z)`
  (`airyAi_conj`, `airyBi_conj`, `airyAiD_conj`, `airyBiD_conj`).

Not formalized: the shapes beyond these facts. The positivity and decay of `Ai` on `x ≥ 0` need
the asymptotics of §9.7, and the location of zeros is §9.9.
-/

open Complex Filter Topology Set
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### `M`, `N` (9.8.3, 9.8.7) and the envelopes of Figures 9.3.1, 9.3.2 -/

/-- **DLMF 9.8.3**: `M(x) = √(Ai²(x) + Bi²(x))`. -/
noncomputable def airyM (x : ℝ) : ℝ := Real.sqrt (Airy.Ai x ^ 2 + Airy.Bi x ^ 2)

/-- **DLMF 9.8.7**: `N(x) = √(Ai′²(x) + Bi′²(x))`. -/
noncomputable def airyN (x : ℝ) : ℝ := Real.sqrt (Airy.AiD x ^ 2 + Airy.BiD x ^ 2)

/-- Figure 9.3.1: `±M` envelopes `Ai` and `Bi`. -/
theorem airyM_envelope (x : ℝ) : |Airy.Ai x| ≤ airyM x ∧ |Airy.Bi x| ≤ airyM x := by
  constructor
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Airy.Bi x)])
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Airy.Ai x)])

/-- Figure 9.3.2: `±N` envelopes `Ai′` and `Bi′`. -/
theorem airyN_envelope (x : ℝ) : |Airy.AiD x| ≤ airyN x ∧ |Airy.BiD x| ≤ airyN x := by
  constructor
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Airy.BiD x)])
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Airy.AiD x)])

/-- `M(x) > 0`: `Ai` and `Bi` have no common zero (9.2.7). -/
theorem airyM_pos (x : ℝ) : 0 < airyM x := by
  refine Real.sqrt_pos.2 ?_
  by_contra h
  have h0 : Airy.Ai x = 0 ∧ Airy.Bi x = 0 := by
    constructor <;> nlinarith [sq_nonneg (Airy.Ai x), sq_nonneg (Airy.Bi x)]
  have hW := Airy.wronskian_Ai_Bi x
  rw [h0.1, h0.2] at hW
  simp at hW
  exact Real.pi_ne_zero hW.symm

/-- `N(x) > 0`: `Ai′` and `Bi′` have no common zero (9.2.7). -/
theorem airyN_pos (x : ℝ) : 0 < airyN x := by
  refine Real.sqrt_pos.2 ?_
  by_contra h
  have h0 : Airy.AiD x = 0 ∧ Airy.BiD x = 0 := by
    constructor <;> nlinarith [sq_nonneg (Airy.AiD x), sq_nonneg (Airy.BiD x)]
  have hW := Airy.wronskian_Ai_Bi x
  rw [h0.1, h0.2] at hW
  simp at hW
  exact Real.pi_ne_zero hW.symm

/-! ### `Bi` on `x ≥ 0` -/

theorem airy_fD_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Airy.fD x :=
  tsum_nonneg fun k => by unfold Airy.fDTerm; positivity

theorem airy_one_le_gD {x : ℝ} (hx : 0 ≤ x) : 1 ≤ Airy.gD x := by
  have h := (Airy.summable_gDTerm x).le_tsum 0 (fun j _ => by unfold Airy.gDTerm; positivity)
  have h0 : Airy.gDTerm x 0 = 1 := by simp [Airy.gDTerm, Airy.gDen]
  rw [h0] at h
  exact h

/-- `Bi(x) ≥ Bi(0) + √3 c₂ x` for `x ≥ 0`. -/
theorem airyBi_ge {x : ℝ} (hx : 0 ≤ x) :
    Airy.Bi 0 + Real.sqrt 3 * Airy.c₂ * x ≤ Airy.Bi x := by
  have hf := Airy.one_le_f hx
  have hg := Airy.le_g hx
  have h1 := Airy.c₁_pos
  have h2 := Airy.c₂_pos
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  rw [Airy.Bi_zero, Airy.Bi]
  have : Airy.c₁ + Airy.c₂ * x ≤ Airy.c₁ * Airy.f x + Airy.c₂ * Airy.g x := by nlinarith
  nlinarith

/-- `Bi′(x) ≥ Bi′(0) > 0` for `x ≥ 0`. -/
theorem airyBiD_ge {x : ℝ} (hx : 0 ≤ x) : Airy.BiD 0 ≤ Airy.BiD x := by
  have hf := airy_fD_nonneg hx
  have hg := airy_one_le_gD hx
  have h1 := Airy.c₁_pos
  have h2 := Airy.c₂_pos
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  rw [Airy.BiD_zero, Airy.BiD]
  have : Airy.c₂ ≤ Airy.c₁ * Airy.fD x + Airy.c₂ * Airy.gD x := by nlinarith
  nlinarith

theorem airyBi_zero_pos : 0 < Airy.Bi 0 := by
  rw [Airy.Bi_zero]; exact mul_pos (Real.sqrt_pos.2 (by norm_num)) Airy.c₁_pos

theorem airyBiD_zero_pos : 0 < Airy.BiD 0 := by
  rw [Airy.BiD_zero]; exact mul_pos (Real.sqrt_pos.2 (by norm_num)) Airy.c₂_pos

/-- Figure 9.3.1: `Bi(x) → ∞` as `x → ∞`. -/
theorem tendsto_airyBi_atTop : Tendsto Airy.Bi atTop atTop := by
  have hk : 0 < Real.sqrt 3 * Airy.c₂ := mul_pos (Real.sqrt_pos.2 (by norm_num)) Airy.c₂_pos
  have h : Tendsto (fun x : ℝ => Airy.Bi 0 + Real.sqrt 3 * Airy.c₂ * x) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hk)
  exact tendsto_atTop_mono' _ (eventually_ge_atTop 0 |>.mono fun x hx => airyBi_ge hx) h

/-! ### Conjugate symmetry (Figures 9.3.3–9.3.6) -/

theorem airyF_conj (z : ℂ) : airyF (conj z) = conj (airyF z) := by
  rw [airyF, airyF, conj_tsum]
  refine tsum_congr fun k => ?_
  simp [airyFTerm, map_div₀, map_pow]

theorem airyG_conj (z : ℂ) : airyG (conj z) = conj (airyG z) := by
  rw [airyG, airyG, conj_tsum]
  refine tsum_congr fun k => ?_
  simp [airyGTerm, map_div₀, map_pow]

theorem airyFD_conj (z : ℂ) : airyFD (conj z) = conj (airyFD z) := by
  rw [airyFD, airyFD, conj_tsum]
  refine tsum_congr fun k => ?_
  simp [airyFDTerm, map_div₀, map_pow, map_ofNat]

theorem airyGD_conj (z : ℂ) : airyGD (conj z) = conj (airyGD z) := by
  rw [airyGD, airyGD, conj_tsum]
  refine tsum_congr fun k => ?_
  simp [airyGDTerm, map_div₀, map_pow, map_ofNat]

/-- Figure 9.3.3: `Ai(z̄) = conj Ai(z)`. -/
theorem airyAi_conj (z : ℂ) : airyAi (conj z) = conj (airyAi z) := by
  simp [airyAi, airyF_conj, airyG_conj]

/-- Figure 9.3.4: `Bi(z̄) = conj Bi(z)`. -/
theorem airyBi_conj (z : ℂ) : airyBi (conj z) = conj (airyBi z) := by
  simp [airyBi, airyF_conj, airyG_conj]

/-- Figure 9.3.5: `Ai′(z̄) = conj Ai′(z)`. -/
theorem airyAiD_conj (z : ℂ) : airyAiD (conj z) = conj (airyAiD z) := by
  simp [airyAiD, airyFD_conj, airyGD_conj]

/-- Figure 9.3.6: `Bi′(z̄) = conj Bi′(z)`. -/
theorem airyBiD_conj (z : ℂ) : airyBiD (conj z) = conj (airyBiD z) := by
  simp [airyBiD, airyFD_conj, airyGD_conj]

/-- Figures 9.3.3–9.3.6: `|w(x − iy)| = |w(x + iy)|` (mirror-symmetric surfaces). -/
theorem norm_airy_conj (z : ℂ) :
    ‖airyAi (conj z)‖ = ‖airyAi z‖ ∧ ‖airyBi (conj z)‖ = ‖airyBi z‖ ∧
      ‖airyAiD (conj z)‖ = ‖airyAiD z‖ ∧ ‖airyBiD (conj z)‖ = ‖airyBiD z‖ := by
  simp [airyAi_conj, airyBi_conj, airyAiD_conj, airyBiD_conj]

end Azurite.DLMF
