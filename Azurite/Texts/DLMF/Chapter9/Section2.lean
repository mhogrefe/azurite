/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Airy.Series
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

/-!
# DLMF §9.2: Airy's equation, the functions `Ai`, `Bi`

DLMF introduces `Ai`, `Bi` as the solutions of `w″ = zw` (9.2.1) with the initial values
9.2.3–9.2.6. Every solution is `w(0) f + w′(0) g` with the two entire solutions
`f(z) = ∑ z^{3k}/d_k`, `g(z) = ∑ z^{3k+1}/e_k` (`airyF`, `airyG`: `f(0) = 1`, `f′(0) = 0`,
`g(0) = 0`, `g′(0) = 1`; the series of 9.4.1, 9.4.3), so
`Ai = c₁ f − c₂ g`, `Bi = √3 (c₁ f + c₂ g)` with `c₁ = Ai(0)`, `c₂ = −Ai′(0)`. This is the
definition here (`airyAi`, `airyBi`, with derivatives `airyAiD`, `airyBiD`); for real `x` it is
`Azurite.Airy.Ai`, `Azurite.Airy.Bi` (`airyAi_ofReal`, `airyBi_ofReal`).

* **9.2.1** (`dlmf_9_2_1`); "all solutions are entire functions of `z`": a solution on a connected
  open set is `αf + βg` there (`airy_solution_eq`), so `Ai` is the only solution with the initial
  values 9.2.3, 9.2.4 (`airyAi_unique`).
* **9.2.2** (`dlmf_9_2_2`): `Ai(uz)` is a solution when `u³ = 1`.
* **9.2.3**–**9.2.6** (`dlmf_9_2_3`–`dlmf_9_2_6`); the decimals are in `Section2Values.lean`.
* **9.2.7** (`dlmf_9_2_7`); 9.2.8–9.2.15 are in `Section2Connection.lean`.
* **9.2.16** (`dlmf_9_2_16`): `W = w′/w` satisfies `W′ + W² = z`.

Scaling: if `u³ = v³` then `f(uz) = f(vz)` and `v g(uz) = u g(vz)` (`airyF_mul_of_pow_eq`,
`airyG_mul_of_pow_eq`); all the connection formulas follow from this.
-/

open Complex Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

open Azurite.Airy (fDen gDen fDen_succ gDen_succ fDen_pos gDen_pos)

/-! ### Termwise differentiation -/

/-- A series of entire functions bounded termwise on every disc by a summable sequence is
differentiable term by term. -/
theorem hasDerivAt_tsum_of_norm_le {F F' : ℕ → ℂ → ℂ} (hF : ∀ k w, HasDerivAt (F k) (F' k w) w)
    {u : ℝ → ℕ → ℝ} (hu : ∀ R, Summable (u R)) (hle : ∀ R k w, ‖w‖ ≤ R → ‖F k w‖ ≤ u R k)
    (z : ℂ) :
    Summable (fun k => F' k z) ∧ HasDerivAt (fun w => ∑' k, F k w) (∑' k, F' k z) z := by
  have hU := Metric.isOpen_ball (x := (0 : ℂ)) (ε := ‖z‖ + 1)
  have hz : z ∈ Metric.ball (0 : ℂ) (‖z‖ + 1) := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hf : ∀ k, DifferentiableOn ℂ (F k) (Metric.ball 0 (‖z‖ + 1)) := fun k w _ =>
    (hF k w).differentiableAt.differentiableWithinAt
  have hb : ∀ k w, w ∈ Metric.ball (0 : ℂ) (‖z‖ + 1) → ‖F k w‖ ≤ u (‖z‖ + 1) k := fun k w hw =>
    hle _ k w (by rw [Metric.mem_ball, dist_zero_right] at hw; exact hw.le)
  have hs := hasSum_deriv_of_summable_norm (hu _) hf hU hb hz
  have hd := (differentiableOn_tsum_of_summable_norm (hu _) hf hU hb).differentiableAt
    (hU.mem_nhds hz)
  have e : (fun k => deriv (F k) z) = fun k => F' k z := funext fun k => (hF k z).deriv
  rw [e] at hs
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq]
  exact hd.hasDerivAt

/-! ### The series `f`, `g` -/

/-- The terms `z^{3k}/d_k` of `f`, `d_k = ∏_{j<k} (3j + 2)(3j + 3)`. -/
noncomputable def airyFTerm (z : ℂ) (k : ℕ) : ℂ := z ^ (3 * k) / (fDen k : ℂ)

/-- The terms `z^{3k+1}/e_k` of `g`, `e_k = ∏_{j<k} (3j + 3)(3j + 4)`. -/
noncomputable def airyGTerm (z : ℂ) (k : ℕ) : ℂ := z ^ (3 * k + 1) / (gDen k : ℂ)

noncomputable def airyFDTerm (z : ℂ) (k : ℕ) : ℂ :=
  ((3 * k : ℕ) : ℂ) * z ^ (3 * k - 1) / (fDen k : ℂ)

noncomputable def airyGDTerm (z : ℂ) (k : ℕ) : ℂ :=
  ((3 * k + 1 : ℕ) : ℂ) * z ^ (3 * k) / (gDen k : ℂ)

noncomputable def airyFDDTerm (z : ℂ) (k : ℕ) : ℂ :=
  ((3 * k : ℕ) : ℂ) * (((3 * k - 1 : ℕ) : ℂ) * z ^ (3 * k - 1 - 1)) / (fDen k : ℂ)

noncomputable def airyGDDTerm (z : ℂ) (k : ℕ) : ℂ :=
  ((3 * k + 1 : ℕ) : ℂ) * (((3 * k : ℕ) : ℂ) * z ^ (3 * k - 1)) / (gDen k : ℂ)

/-- `f(z) = ∑ z^{3k}/d_k = 1 + z³/3! + 1·4 z⁶/6! + ⋯`: the solution of `w″ = zw` with `w(0) = 1`,
`w′(0) = 0`. -/
noncomputable def airyF (z : ℂ) : ℂ := ∑' k, airyFTerm z k

/-- `g(z) = ∑ z^{3k+1}/e_k = z + 2z⁴/4! + 2·5 z⁷/7! + ⋯`: the solution of `w″ = zw` with
`w(0) = 0`, `w′(0) = 1`. -/
noncomputable def airyG (z : ℂ) : ℂ := ∑' k, airyGTerm z k

/-- `f′`. -/
noncomputable def airyFD (z : ℂ) : ℂ := ∑' k, airyFDTerm z k

/-- `g′`. -/
noncomputable def airyGD (z : ℂ) : ℂ := ∑' k, airyGDTerm z k

theorem norm_airyFTerm_le {R : ℝ} {w : ℂ} (hw : ‖w‖ ≤ R) (k : ℕ) :
    ‖airyFTerm w k‖ ≤ Airy.fTerm R k := by
  rw [airyFTerm, Airy.fTerm, norm_div, norm_pow, Complex.norm_natCast]
  gcongr

theorem norm_airyGTerm_le {R : ℝ} {w : ℂ} (hw : ‖w‖ ≤ R) (k : ℕ) :
    ‖airyGTerm w k‖ ≤ Airy.gTerm R k := by
  rw [airyGTerm, Airy.gTerm, norm_div, norm_pow, Complex.norm_natCast]
  gcongr

theorem norm_airyFDTerm_le {R : ℝ} {w : ℂ} (hw : ‖w‖ ≤ R) (k : ℕ) :
    ‖airyFDTerm w k‖ ≤ Airy.fDTerm R k := by
  rw [airyFDTerm, Airy.fDTerm, norm_div, norm_mul, norm_pow, Complex.norm_natCast,
    Complex.norm_natCast]
  push_cast
  gcongr

theorem norm_airyGDTerm_le {R : ℝ} {w : ℂ} (hw : ‖w‖ ≤ R) (k : ℕ) :
    ‖airyGDTerm w k‖ ≤ Airy.gDTerm R k := by
  rw [airyGDTerm, Airy.gDTerm, norm_div, norm_mul, norm_pow, Complex.norm_natCast,
    Complex.norm_natCast]
  push_cast
  gcongr

theorem hasDerivAt_airyFTerm (k : ℕ) (z : ℂ) :
    HasDerivAt (fun w => airyFTerm w k) (airyFDTerm z k) z :=
  (hasDerivAt_pow (3 * k) z).div_const _

theorem hasDerivAt_airyGTerm (k : ℕ) (z : ℂ) :
    HasDerivAt (fun w => airyGTerm w k) (airyGDTerm z k) z := by
  have h := (hasDerivAt_pow (3 * k + 1) z).div_const (gDen k : ℂ)
  simpa [airyGDTerm, airyGTerm] using h

theorem hasDerivAt_airyFDTerm (k : ℕ) (z : ℂ) :
    HasDerivAt (fun w => airyFDTerm w k) (airyFDDTerm z k) z :=
  ((hasDerivAt_pow (3 * k - 1) z).const_mul _).div_const _

theorem hasDerivAt_airyGDTerm (k : ℕ) (z : ℂ) :
    HasDerivAt (fun w => airyGDTerm w k) (airyGDDTerm z k) z :=
  ((hasDerivAt_pow (3 * k) z).const_mul _).div_const _

theorem airyFDDTerm_succ (z : ℂ) (k : ℕ) : airyFDDTerm z (k + 1) = z * airyFTerm z k := by
  have h1 : ((3 * k + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 3 * k + 2 ≠ 0)
  have h2 : ((3 * k + 3 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 3 * k + 3 ≠ 0)
  have hd : (fDen k : ℂ) ≠ 0 := by exact_mod_cast (fDen_pos k).ne'
  rw [airyFDDTerm, airyFTerm, fDen_succ, show 3 * (k + 1) - 1 = 3 * k + 2 by omega,
    show 3 * k + 2 - 1 = 3 * k + 1 by omega, show 3 * (k + 1) = 3 * k + 3 by omega]
  push_cast at h1 h2 ⊢
  field_simp
  ring

theorem airyGDDTerm_succ (z : ℂ) (k : ℕ) : airyGDDTerm z (k + 1) = z * airyGTerm z k := by
  have h1 : ((3 * k + 3 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 3 * k + 3 ≠ 0)
  have h2 : ((3 * k + 4 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 3 * k + 4 ≠ 0)
  have hd : (gDen k : ℂ) ≠ 0 := by exact_mod_cast (gDen_pos k).ne'
  rw [airyGDDTerm, airyGTerm, gDen_succ, show 3 * (k + 1) - 1 = 3 * k + 2 by omega,
    show 3 * (k + 1) + 1 = 3 * k + 4 by omega, show 3 * (k + 1) = 3 * k + 3 by omega]
  push_cast at h1 h2 ⊢
  field_simp
  ring

theorem summable_airyFTerm (z : ℂ) : Summable (airyFTerm z) :=
  (Airy.summable_fTerm ‖z‖).of_norm_bounded fun k => norm_airyFTerm_le le_rfl k

theorem summable_airyGTerm (z : ℂ) : Summable (airyGTerm z) :=
  (Airy.summable_gTerm ‖z‖).of_norm_bounded fun k => norm_airyGTerm_le le_rfl k

/-- `f′ = airyFD`. -/
theorem hasDerivAt_airyF (z : ℂ) : HasDerivAt airyF (airyFD z) z :=
  (hasDerivAt_tsum_of_norm_le hasDerivAt_airyFTerm Airy.summable_fTerm
    (fun _ k _ hw => norm_airyFTerm_le hw k) z).2

/-- `g′ = airyGD`. -/
theorem hasDerivAt_airyG (z : ℂ) : HasDerivAt airyG (airyGD z) z :=
  (hasDerivAt_tsum_of_norm_le hasDerivAt_airyGTerm Airy.summable_gTerm
    (fun _ k _ hw => norm_airyGTerm_le hw k) z).2

/-- `f″ = zf`. -/
theorem hasDerivAt_airyFD (z : ℂ) : HasDerivAt airyFD (z * airyF z) z := by
  obtain ⟨hs, hd⟩ := hasDerivAt_tsum_of_norm_le hasDerivAt_airyFDTerm Airy.summable_fDTerm
    (fun _ k _ hw => norm_airyFDTerm_le hw k) z
  have e : ∑' k, airyFDDTerm z k = z * airyF z := by
    rw [hs.tsum_eq_zero_add, airyF, ← tsum_mul_left]
    simp only [airyFDDTerm_succ]
    simp [airyFDDTerm]
  rw [e] at hd
  exact hd

/-- `g″ = zg`. -/
theorem hasDerivAt_airyGD (z : ℂ) : HasDerivAt airyGD (z * airyG z) z := by
  obtain ⟨hs, hd⟩ := hasDerivAt_tsum_of_norm_le hasDerivAt_airyGDTerm Airy.summable_gDTerm
    (fun _ k _ hw => norm_airyGDTerm_le hw k) z
  have e : ∑' k, airyGDDTerm z k = z * airyG z := by
    rw [hs.tsum_eq_zero_add, airyG, ← tsum_mul_left]
    simp only [airyGDDTerm_succ]
    simp [airyGDDTerm]
  rw [e] at hd
  exact hd

@[simp] theorem airyF_zero : airyF 0 = 1 := by
  rw [airyF, tsum_eq_single 0 fun k hk => ?_]
  · simp [airyFTerm, Airy.fDen]
  · simp [airyFTerm, hk]

@[simp] theorem airyG_zero : airyG 0 = 0 := by
  rw [airyG, tsum_eq_single 0 fun k hk => ?_]
  · simp [airyGTerm]
  · simp [airyGTerm]

@[simp] theorem airyFD_zero : airyFD 0 = 0 := by
  rw [airyFD, tsum_eq_single 0 fun k hk => ?_]
  · simp [airyFDTerm]
  · have : 3 * k - 1 ≠ 0 := by omega
    simp [airyFDTerm, this]

@[simp] theorem airyGD_zero : airyGD 0 = 1 := by
  rw [airyGD, tsum_eq_single 0 fun k hk => ?_]
  · simp [airyGDTerm, Airy.gDen]
  · simp [airyGDTerm, hk]

/-- The Wronskian of `f`, `g`: `f g′ − f′ g = 1`. -/
theorem airy_wronskian_FG (z : ℂ) : airyF z * airyGD z - airyFD z * airyG z = 1 := by
  have hd : ∀ w, HasDerivAt (fun w => airyF w * airyGD w - airyFD w * airyG w) 0 w := fun w => by
    have h := ((hasDerivAt_airyF w).mul (hasDerivAt_airyGD w)).sub
      ((hasDerivAt_airyFD w).mul (hasDerivAt_airyG w))
    refine h.congr_deriv ?_
    ring
  have hc := is_const_of_deriv_eq_zero (fun w => (hd w).differentiableAt)
    (fun w => (hd w).deriv) z 0
  simpa using hc

/-! ### Scaling by cube roots -/

theorem hasDerivAt_const_mul_self (u z : ℂ) : HasDerivAt (fun w : ℂ => u * w) u z := by
  simpa using (hasDerivAt_id z).const_mul u

/-- `f(uz) = f(vz)` when `u³ = v³`. -/
theorem airyF_mul_of_pow_eq {u v : ℂ} (h : u ^ 3 = v ^ 3) (z : ℂ) :
    airyF (u * z) = airyF (v * z) := by
  refine tsum_congr fun k => ?_
  rw [airyFTerm, airyFTerm, mul_pow, mul_pow, pow_mul u, pow_mul v, h]

/-- `v g(uz) = u g(vz)` when `u³ = v³`. -/
theorem airyG_mul_of_pow_eq {u v : ℂ} (h : u ^ 3 = v ^ 3) (z : ℂ) :
    v * airyG (u * z) = u * airyG (v * z) := by
  rw [airyG, airyG, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [airyGTerm, airyGTerm, pow_succ, pow_succ, mul_pow, mul_pow, pow_mul u, pow_mul v, h]
  ring

/-- `u f′(uz) = v f′(vz)` when `u³ = v³`. -/
theorem airyFD_mul_of_pow_eq {u v : ℂ} (h : u ^ 3 = v ^ 3) (z : ℂ) :
    u * airyFD (u * z) = v * airyFD (v * z) := by
  have h1 : HasDerivAt (fun w => airyF (u * w)) (airyFD (u * z) * u) z :=
    (hasDerivAt_airyF (u * z)).comp z (hasDerivAt_const_mul_self u z)
  have h2 : HasDerivAt (fun w => airyF (v * w)) (airyFD (v * z) * v) z :=
    (hasDerivAt_airyF (v * z)).comp z (hasDerivAt_const_mul_self v z)
  have e : (fun w => airyF (u * w)) = fun w => airyF (v * w) :=
    funext fun w => airyF_mul_of_pow_eq h w
  rw [e] at h1
  have := h1.unique h2
  linear_combination this

/-- `g′(uz) = g′(vz)` when `u³ = v³ ≠ 0`. -/
theorem airyGD_mul_of_pow_eq {u v : ℂ} (h : u ^ 3 = v ^ 3) (hu : u ≠ 0) (z : ℂ) :
    airyGD (u * z) = airyGD (v * z) := by
  have hv : v ≠ 0 := fun hv => by
    rw [hv] at h
    exact hu (pow_eq_zero_iff (by norm_num) |>.1 (h.trans (by simp)))
  have h1 : HasDerivAt (fun w => v * airyG (u * w)) (v * (airyGD (u * z) * u)) z :=
    ((hasDerivAt_airyG (u * z)).comp z (hasDerivAt_const_mul_self u z)).const_mul v
  have h2 : HasDerivAt (fun w => u * airyG (v * w)) (u * (airyGD (v * z) * v)) z :=
    ((hasDerivAt_airyG (v * z)).comp z (hasDerivAt_const_mul_self v z)).const_mul u
  have e : (fun w => v * airyG (u * w)) = fun w => u * airyG (v * w) :=
    funext fun w => airyG_mul_of_pow_eq h w
  rw [e] at h1
  have := h1.unique h2
  apply mul_left_cancel₀ (mul_ne_zero hu hv)
  linear_combination this

/-! ### `Ai`, `Bi` -/

/-- **`Ai(z)`**: the solution of 9.2.1 with `Ai(0) = c₁ = 3^{−2/3}/Γ(2/3)`,
`Ai′(0) = −c₂ = −3^{−1/3}/Γ(1/3)`. -/
noncomputable def airyAi (z : ℂ) : ℂ := (Airy.c₁ : ℂ) * airyF z - (Airy.c₂ : ℂ) * airyG z

/-- **`Bi(z)`**: the solution of 9.2.1 with `Bi(0) = √3 c₁`, `Bi′(0) = √3 c₂`. -/
noncomputable def airyBi (z : ℂ) : ℂ :=
  (Real.sqrt 3 : ℂ) * ((Airy.c₁ : ℂ) * airyF z + (Airy.c₂ : ℂ) * airyG z)

/-- `Ai′(z)`. -/
noncomputable def airyAiD (z : ℂ) : ℂ := (Airy.c₁ : ℂ) * airyFD z - (Airy.c₂ : ℂ) * airyGD z

/-- `Bi′(z)`. -/
noncomputable def airyBiD (z : ℂ) : ℂ :=
  (Real.sqrt 3 : ℂ) * ((Airy.c₁ : ℂ) * airyFD z + (Airy.c₂ : ℂ) * airyGD z)

theorem hasDerivAt_airyAi (z : ℂ) : HasDerivAt airyAi (airyAiD z) z :=
  ((hasDerivAt_airyF z).const_mul _).sub ((hasDerivAt_airyG z).const_mul _)

theorem hasDerivAt_airyBi (z : ℂ) : HasDerivAt airyBi (airyBiD z) z :=
  (((hasDerivAt_airyF z).const_mul _).add ((hasDerivAt_airyG z).const_mul _)).const_mul _

theorem hasDerivAt_airyAiD (z : ℂ) : HasDerivAt airyAiD (z * airyAi z) z := by
  have h := ((hasDerivAt_airyFD z).const_mul (Airy.c₁ : ℂ)).sub
    ((hasDerivAt_airyGD z).const_mul (Airy.c₂ : ℂ))
  refine h.congr_deriv ?_
  rw [airyAi]; ring

theorem hasDerivAt_airyBiD (z : ℂ) : HasDerivAt airyBiD (z * airyBi z) z := by
  have h := (((hasDerivAt_airyFD z).const_mul (Airy.c₁ : ℂ)).add
    ((hasDerivAt_airyGD z).const_mul (Airy.c₂ : ℂ))).const_mul (Real.sqrt 3 : ℂ)
  refine h.congr_deriv ?_
  rw [airyBi]; ring

theorem differentiable_airyAi : Differentiable ℂ airyAi := fun z =>
  (hasDerivAt_airyAi z).differentiableAt

theorem differentiable_airyBi : Differentiable ℂ airyBi := fun z =>
  (hasDerivAt_airyBi z).differentiableAt

theorem deriv_airyAi : deriv airyAi = airyAiD := funext fun z => (hasDerivAt_airyAi z).deriv

theorem deriv_airyBi : deriv airyBi = airyBiD := funext fun z => (hasDerivAt_airyBi z).deriv

/-- **DLMF 9.2.1**: `Ai` and `Bi` satisfy Airy's equation `d²w/dz² = zw`. -/
theorem dlmf_9_2_1 (z : ℂ) :
    deriv (deriv airyAi) z = z * airyAi z ∧ deriv (deriv airyBi) z = z * airyBi z := by
  rw [deriv_airyAi, deriv_airyBi]
  exact ⟨(hasDerivAt_airyAiD z).deriv, (hasDerivAt_airyBiD z).deriv⟩

/-- **"All solutions are entire functions of `z`"**: a solution of `w″ = zw` on a connected open
set `U` is `αf + βg` on `U`, with constants `α`, `β`. -/
theorem airy_solution_eq {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) {w w' : ℂ → ℂ}
    (h1 : ∀ z ∈ U, HasDerivAt w (w' z) z) (h2 : ∀ z ∈ U, HasDerivAt w' (z * w z) z) :
    ∃ α β : ℂ, ∀ z ∈ U, w z = α * airyF z + β * airyG z ∧
      w' z = α * airyFD z + β * airyGD z := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, 0, fun z hz => absurd hz (Set.notMem_empty z)⟩
  set A : ℂ → ℂ := fun z => w z * airyGD z - w' z * airyG z with hA
  set B : ℂ → ℂ := fun z => airyF z * w' z - airyFD z * w z with hB
  have hdA : ∀ z ∈ U, HasDerivAt A 0 z := fun z hz => by
    have h := ((h1 z hz).mul (hasDerivAt_airyGD z)).sub ((h2 z hz).mul (hasDerivAt_airyG z))
    refine h.congr_deriv ?_
    ring
  have hdB : ∀ z ∈ U, HasDerivAt B 0 z := fun z hz => by
    have h := ((hasDerivAt_airyF z).mul (h2 z hz)).sub ((hasDerivAt_airyFD z).mul (h1 z hz))
    refine h.congr_deriv ?_
    ring
  have hAc : ∀ z ∈ U, A z = A z₀ := fun z hz =>
    hU.is_const_of_deriv_eq_zero hc (fun x hx => (hdA x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hdA x hx).deriv) hz hz₀
  have hBc : ∀ z ∈ U, B z = B z₀ := fun z hz =>
    hU.is_const_of_deriv_eq_zero hc (fun x hx => (hdB x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hdB x hx).deriv) hz hz₀
  refine ⟨A z₀, B z₀, fun z hz => ?_⟩
  have hW := airy_wronskian_FG z
  rw [← hAc z hz, ← hBc z hz]
  simp only [hA, hB]
  constructor
  · linear_combination (-(w z)) * hW
  · linear_combination (-(w' z)) * hW

/-- An entire solution is determined by `w(0)`, `w′(0)`: `w = w(0) f + w′(0) g`. -/
theorem airy_solution_eq_of_entire {w w' : ℂ → ℂ} (h1 : ∀ z, HasDerivAt w (w' z) z)
    (h2 : ∀ z, HasDerivAt w' (z * w z) z) (z : ℂ) :
    w z = w 0 * airyF z + w' 0 * airyG z := by
  obtain ⟨α, β, h⟩ := airy_solution_eq isOpen_univ isPreconnected_univ
    (fun z _ => h1 z) (fun z _ => h2 z)
  have h0 := h 0 (mem_univ 0)
  simp only [airyF_zero, airyG_zero, airyFD_zero, airyGD_zero, mul_one, mul_zero, add_zero,
    zero_add] at h0
  rw [h0.1, h0.2]
  exact (h z (mem_univ z)).1

/-- **`Ai` is the solution of 9.2.1 with the initial values 9.2.3, 9.2.4.** -/
theorem airyAi_unique {w w' : ℂ → ℂ} (h1 : ∀ z, HasDerivAt w (w' z) z)
    (h2 : ∀ z, HasDerivAt w' (z * w z) z) (hw0 : w 0 = Airy.c₁) (hw0' : w' 0 = -Airy.c₂) :
    w = airyAi := by
  funext z
  rw [airy_solution_eq_of_entire h1 h2 z, hw0, hw0', airyAi]
  ring

/-- **`Bi` is the solution of 9.2.1 with the initial values 9.2.5, 9.2.6.** -/
theorem airyBi_unique {w w' : ℂ → ℂ} (h1 : ∀ z, HasDerivAt w (w' z) z)
    (h2 : ∀ z, HasDerivAt w' (z * w z) z) (hw0 : w 0 = Real.sqrt 3 * Airy.c₁)
    (hw0' : w' 0 = Real.sqrt 3 * Airy.c₂) : w = airyBi := by
  funext z
  rw [airy_solution_eq_of_entire h1 h2 z, hw0, hw0', airyBi]
  ring

/-- **DLMF 9.2.2**: `Ai(uz)` is a solution of Airy's equation when `u³ = 1`, in particular for
`u = e^{∓2πi/3}`. -/
theorem dlmf_9_2_2 {u : ℂ} (hu : u ^ 3 = 1) (z : ℂ) :
    HasDerivAt (fun w => airyAi (u * w)) (u * airyAiD (u * z)) z ∧
      HasDerivAt (fun w => u * airyAiD (u * w)) (z * airyAi (u * z)) z := by
  constructor
  · have h : HasDerivAt (fun w => airyAi (u * w)) (airyAiD (u * z) * u) z :=
      (hasDerivAt_airyAi (u * z)).comp z (hasDerivAt_const_mul_self u z)
    exact h.congr_deriv (mul_comm _ _)
  · have h : HasDerivAt (fun w => u * airyAiD (u * w)) (u * (u * z * airyAi (u * z) * u)) z :=
      ((hasDerivAt_airyAiD (u * z)).comp z (hasDerivAt_const_mul_self u z)).const_mul u
    refine h.congr_deriv ?_
    linear_combination (z * airyAi (u * z)) * hu

/-! ### Initial values -/

/-- **DLMF 9.2.3**: `Ai(0) = 1/(3^{2/3} Γ(2/3))`. -/
theorem dlmf_9_2_3 : airyAi 0 = ((1 / (3 ^ (2 / 3 : ℝ) * Real.Gamma (2 / 3)) : ℝ) : ℂ) := by
  simp only [airyAi, airyF_zero, airyG_zero, mul_one, mul_zero, sub_zero, Airy.c₁]
  congr 1
  rw [Real.rpow_neg (by norm_num)]
  ring

/-- **DLMF 9.2.4**: `Ai′(0) = −1/(3^{1/3} Γ(1/3))`. -/
theorem dlmf_9_2_4 : airyAiD 0 = ((-(1 / (3 ^ (1 / 3 : ℝ) * Real.Gamma (1 / 3))) : ℝ) : ℂ) := by
  simp only [airyAiD, airyFD_zero, airyGD_zero, mul_one, mul_zero, zero_sub, Airy.c₂]
  rw [← ofReal_neg]
  congr 2
  rw [Real.rpow_neg (by norm_num)]
  ring

theorem sqrt_three_mul_rpow :
    Real.sqrt 3 * (3 : ℝ) ^ (-(2 / 3 : ℝ)) = ((3 : ℝ) ^ (1 / 6 : ℝ))⁻¹ ∧
      Real.sqrt 3 * (3 : ℝ) ^ (-(1 / 3 : ℝ)) = (3 : ℝ) ^ (1 / 6 : ℝ) := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  constructor
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_add h3, ← Real.rpow_neg h3.le]
    norm_num
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_add h3]
    norm_num

/-- **DLMF 9.2.5**: `Bi(0) = 1/(3^{1/6} Γ(2/3))`. -/
theorem dlmf_9_2_5 : airyBi 0 = ((1 / (3 ^ (1 / 6 : ℝ) * Real.Gamma (2 / 3)) : ℝ) : ℂ) := by
  simp only [airyBi, airyF_zero, airyG_zero, mul_one, mul_zero, add_zero, Airy.c₁]
  rw [← ofReal_mul]
  congr 1
  rw [← mul_div_assoc, sqrt_three_mul_rpow.1]
  ring

/-- **DLMF 9.2.6**: `Bi′(0) = 3^{1/6}/Γ(1/3)`. -/
theorem dlmf_9_2_6 : airyBiD 0 = ((3 ^ (1 / 6 : ℝ) / Real.Gamma (1 / 3) : ℝ) : ℂ) := by
  simp only [airyBiD, airyFD_zero, airyGD_zero, mul_one, mul_zero, zero_add, Airy.c₂]
  rw [← ofReal_mul]
  congr 1
  rw [← mul_div_assoc, sqrt_three_mul_rpow.2]

/-! ### 9.2.7 -/

theorem sqrt_three_sq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem c₁_mul_c₂_complex :
    (Airy.c₁ : ℂ) * (Airy.c₂ : ℂ) * (2 * (Real.sqrt 3 : ℂ) * π) = 1 := by
  have h := Airy.c₁_mul_c₂
  have hs : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have : Airy.c₁ * Airy.c₂ * (2 * Real.sqrt 3 * π) = 1 := by
    rw [h]; field_simp
  exact_mod_cast this

/-- **DLMF 9.2.7**: `𝒲{Ai(z), Bi(z)} = 1/π`. -/
theorem dlmf_9_2_7 (z : ℂ) : airyAi z * airyBiD z - airyAiD z * airyBi z = 1 / π := by
  have hW := airy_wronskian_FG z
  have hc := c₁_mul_c₂_complex
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [eq_div_iff hπ, airyAi, airyBi, airyAiD, airyBiD]
  linear_combination (2 * (Real.sqrt 3 : ℂ) * π * Airy.c₁ * Airy.c₂) * hW + hc

/-! ### 9.2.16 -/

/-- **DLMF 9.2.16** (Riccati form): if `w` is a solution of 9.2.1 with `w(z) ≠ 0`, then
`W = w′/w` satisfies `dW/dz + W² = z`. -/
theorem dlmf_9_2_16 {w w' : ℂ → ℂ} {z : ℂ} (h1 : HasDerivAt w (w' z) z)
    (h2 : HasDerivAt w' (z * w z) z) (hw : w z ≠ 0) :
    HasDerivAt (fun t => w' t / w t) (z - (w' z / w z) ^ 2) z := by
  have h := h2.div h1 hw
  refine h.congr_deriv ?_
  field_simp

/-! ### Real arguments -/

theorem airyF_ofReal (x : ℝ) : airyF x = (Airy.f x : ℂ) := by
  rw [airyF, Airy.f, ofReal_tsum]
  refine tsum_congr fun k => ?_
  simp [airyFTerm, Airy.fTerm]

theorem airyG_ofReal (x : ℝ) : airyG x = (Airy.g x : ℂ) := by
  rw [airyG, Airy.g, ofReal_tsum]
  refine tsum_congr fun k => ?_
  simp [airyGTerm, Airy.gTerm]

theorem airyFD_ofReal (x : ℝ) : airyFD x = (Airy.fD x : ℂ) := by
  rw [airyFD, Airy.fD, ofReal_tsum]
  refine tsum_congr fun k => ?_
  simp [airyFDTerm, Airy.fDTerm]

theorem airyGD_ofReal (x : ℝ) : airyGD x = (Airy.gD x : ℂ) := by
  rw [airyGD, Airy.gD, ofReal_tsum]
  refine tsum_congr fun k => ?_
  simp [airyGDTerm, Airy.gDTerm]

/-- For real `x`, `Ai(x)` is the real Airy function of `Azurite.Airy`. -/
theorem airyAi_ofReal (x : ℝ) : airyAi x = (Airy.Ai x : ℂ) := by
  rw [airyAi, Airy.Ai, airyF_ofReal, airyG_ofReal]; push_cast; ring

theorem airyBi_ofReal (x : ℝ) : airyBi x = (Airy.Bi x : ℂ) := by
  rw [airyBi, Airy.Bi, airyF_ofReal, airyG_ofReal]; push_cast; ring

theorem airyAiD_ofReal (x : ℝ) : airyAiD x = (Airy.AiD x : ℂ) := by
  rw [airyAiD, Airy.AiD, airyFD_ofReal, airyGD_ofReal]; push_cast; ring

theorem airyBiD_ofReal (x : ℝ) : airyBiD x = (Airy.BiD x : ℂ) := by
  rw [airyBiD, Airy.BiD, airyFD_ofReal, airyGD_ofReal]; push_cast; ring

end Azurite.DLMF
