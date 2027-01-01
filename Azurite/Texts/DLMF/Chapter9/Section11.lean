/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section10Repeated
public import Azurite.Texts.DLMF.Chapter9.Section9Real
public import Azurite.Texts.DLMF.Chapter1.Section13

@[expose] public section

/-!
# DLMF §9.11: products of Airy functions — differential equation, Wronskian, indefinite integrals

A solution of Airy's equation 9.2.1 is a pair `(w, w′)` with `w′ = dw/dz` and `(w′)′ = zw`.

* 9.11.1: `w = w₁w₂` satisfies `w‴ − 4zw′ − 2w = 0` (`dlmf_9_11_1`), with the examples `Ai²`,
  `AiBi`, `Ai(z)Ai(ze^{∓2πi/3})` and `M² = Ai² + Bi²` (`dlmf_9_11_1_examples`, `dlmf_9_11_1_M`).
* 9.11.2: `𝒲{Ai², AiBi, Bi²} = 2π^{−3}` (`dlmf_9_11_2`, the determinant `wronskianN` of §1.13(i)).
* 9.11.5–9.11.11: the primitives (as `HasDerivAt` statements), `𝒲{w₁, w₂}` the Wronskian 1.13.4.
* 9.11.12–9.11.14: the examples, wherever the denominators do not vanish (and, for the logarithm,
  `Bi/Ai` is off the branch cut).
* 9.11.19: `∫_0^∞ dt/(Ai² + Bi²) = ∫_0^∞ t dt/(Ai′² + Bi′²) = π²/6` (`dlmf_9_11_19`): the
  primitives are `−π arctan(Ai/Bi)` and `π arctan(Ai′/Bi′)`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### §9.11(i): the differential equation for products -/

section Products

variable {w₁ w₁' w₂ w₂' : ℂ → ℂ}

/-- `(w₁w₂)′`. -/
def airyProdD (w₁ w₁' w₂ w₂' : ℂ → ℂ) (z : ℂ) : ℂ := w₁' z * w₂ z + w₁ z * w₂' z

/-- `(w₁w₂)″ = 2w₁′w₂′ + 2zw₁w₂`. -/
def airyProdDD (w₁ w₁' w₂ w₂' : ℂ → ℂ) (z : ℂ) : ℂ := 2 * w₁' z * w₂' z + 2 * z * (w₁ z * w₂ z)

variable (h₁ : ∀ z, HasDerivAt w₁ (w₁' z) z) (h₁' : ∀ z, HasDerivAt w₁' (z * w₁ z) z)
  (h₂ : ∀ z, HasDerivAt w₂ (w₂' z) z) (h₂' : ∀ z, HasDerivAt w₂' (z * w₂ z) z)
include h₁ h₁' h₂ h₂'

omit h₁' h₂' in
theorem hasDerivAt_airyProd (z : ℂ) :
    HasDerivAt (fun z => w₁ z * w₂ z) (airyProdD w₁ w₁' w₂ w₂' z) z :=
  (h₁ z).mul (h₂ z)

theorem hasDerivAt_airyProdD (z : ℂ) :
    HasDerivAt (airyProdD w₁ w₁' w₂ w₂') (airyProdDD w₁ w₁' w₂ w₂' z) z := by
  have := ((h₁' z).mul (h₂ z)).add ((h₁ z).mul (h₂' z))
  exact this.congr_deriv (by simp only [airyProdDD]; ring)

theorem hasDerivAt_airyProdDD (z : ℂ) :
    HasDerivAt (airyProdDD w₁ w₁' w₂ w₂')
      (4 * z * airyProdD w₁ w₁' w₂ w₂' z + 2 * (w₁ z * w₂ z)) z := by
  have a := (((h₁' z).mul (h₂' z)).const_mul (2 : ℂ))
  have b := ((((hasDerivAt_id z).const_mul (2 : ℂ))).mul ((h₁ z).mul (h₂ z)))
  have := a.add b
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  · simp only [Pi.mul_apply, id_eq]; simp only [airyProdD]; ring
  · simp only [Pi.mul_apply, Pi.add_apply, id_eq]; simp only [airyProdDD]; ring

/-- **DLMF 9.11.1**: `w = w₁w₂` satisfies `d³w/dz³ − 4z dw/dz − 2w = 0`. -/
theorem dlmf_9_11_1 (z : ℂ) :
    deriv (deriv (deriv fun z => w₁ z * w₂ z)) z - 4 * z * deriv (fun z => w₁ z * w₂ z) z
      - 2 * (w₁ z * w₂ z) = 0 := by
  have e1 : deriv (fun z => w₁ z * w₂ z) = airyProdD w₁ w₁' w₂ w₂' :=
    funext fun z => (hasDerivAt_airyProd h₁ h₂ z).deriv
  have e2 : deriv (airyProdD w₁ w₁' w₂ w₂') = airyProdDD w₁ w₁' w₂ w₂' :=
    funext fun z => (hasDerivAt_airyProdD h₁ h₁' h₂ h₂' z).deriv
  rw [e1, e2, (hasDerivAt_airyProdDD h₁ h₁' h₂ h₂' z).deriv]
  ring

end Products

/-- **DLMF 9.11.1, examples**: `Ai²`, `AiBi`, `Ai(z)Ai(ze^{∓2πi/3})` satisfy 9.11.1. -/
theorem dlmf_9_11_1_examples (z : ℂ) :
    (deriv (deriv (deriv fun z => airyAi z ^ 2)) z - 4 * z * deriv (fun z => airyAi z ^ 2) z
      - 2 * airyAi z ^ 2 = 0) ∧
    (deriv (deriv (deriv fun z => airyAi z * airyBi z)) z
      - 4 * z * deriv (fun z => airyAi z * airyBi z) z - 2 * (airyAi z * airyBi z) = 0) ∧
    (deriv (deriv (deriv fun z => airyAi z * airyAi (z * cexp (-(2 * π * I / 3))))) z
      - 4 * z * deriv (fun z => airyAi z * airyAi (z * cexp (-(2 * π * I / 3)))) z
      - 2 * (airyAi z * airyAi (z * cexp (-(2 * π * I / 3)))) = 0) ∧
    (deriv (deriv (deriv fun z => airyAi z * airyAi (z * cexp (2 * π * I / 3)))) z
      - 4 * z * deriv (fun z => airyAi z * airyAi (z * cexp (2 * π * I / 3))) z
      - 2 * (airyAi z * airyAi (z * cexp (2 * π * I / 3))) = 0) := by
  have rot : ∀ u : ℂ, u ^ 3 = 1 → ∀ z,
      deriv (deriv (deriv fun z => airyAi z * airyAi (z * u))) z
        - 4 * z * deriv (fun z => airyAi z * airyAi (z * u)) z
        - 2 * (airyAi z * airyAi (z * u)) = 0 := by
    intro u hu z
    have h := dlmf_9_2_2 hu
    have := dlmf_9_11_1 (w₁ := airyAi) (w₁' := airyAiD) (w₂ := fun w => airyAi (u * w))
      (w₂' := fun w => u * airyAiD (u * w)) hasDerivAt_airyAi hasDerivAt_airyAiD
      (fun z => (h z).1) (fun z => (h z).2) z
    simpa only [mul_comm _ u] using this
  have pw : ∀ θ : ℂ, θ * 3 = 2 * π * I ∨ θ * 3 = -(2 * π * I) → cexp θ ^ 3 = 1 := by
    intro θ hθ
    rw [← Complex.exp_natCast_mul]
    rcases hθ with h | h
    · rw [show ((3 : ℕ) : ℂ) * θ = θ * 3 by push_cast; ring, h, Complex.exp_two_pi_mul_I]
    · rw [show ((3 : ℕ) : ℂ) * θ = θ * 3 by push_cast; ring, h, Complex.exp_neg,
        Complex.exp_two_pi_mul_I, inv_one]
  refine ⟨?_, ?_, rot _ (pw _ (Or.inr (by ring))) z, rot _ (pw _ (Or.inl (by ring))) z⟩
  · simpa only [sq] using dlmf_9_11_1 hasDerivAt_airyAi hasDerivAt_airyAiD hasDerivAt_airyAi
      hasDerivAt_airyAiD z
  · exact dlmf_9_11_1 hasDerivAt_airyAi hasDerivAt_airyAiD hasDerivAt_airyBi hasDerivAt_airyBiD z

/-- **DLMF 9.11.1, example `M²(x)`**: `M² = Ai² + Bi²` satisfies 9.11.1 on the real line. -/
theorem dlmf_9_11_1_M (x : ℝ) :
    deriv (deriv (deriv fun x => airyM x ^ 2)) x - 4 * x * deriv (fun x => airyM x ^ 2) x
      - 2 * airyM x ^ 2 = 0 := by
  have hM : (fun x => airyM x ^ 2) = fun x => Airy.Ai x ^ 2 + Airy.Bi x ^ 2 := funext airyM_sq
  set P : ℝ → ℝ := fun x => 2 * Airy.Ai x * Airy.AiD x + 2 * Airy.Bi x * Airy.BiD x
  set Q : ℝ → ℝ := fun x => 2 * Airy.AiD x ^ 2 + 2 * Airy.BiD x ^ 2 + 2 * x * (Airy.Ai x ^ 2 +
    Airy.Bi x ^ 2)
  have d1 : ∀ x, HasDerivAt (fun x => Airy.Ai x ^ 2 + Airy.Bi x ^ 2) (P x) x := fun x => by
    have := ((Airy.hasDerivAt_Ai x).pow 2).add ((Airy.hasDerivAt_Bi x).pow 2)
    exact this.congr_deriv (by simp only [P]; push_cast; ring)
  have d2 : ∀ x, HasDerivAt P (Q x) x := fun x => by
    have a := (((Airy.hasDerivAt_Ai x).mul (Airy.hasDerivAt_AiD x)).const_mul 2)
    have b := (((Airy.hasDerivAt_Bi x).mul (Airy.hasDerivAt_BiD x)).const_mul 2)
    refine ((a.add b).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    · simp only [Q]; ring
    · simp only [Pi.mul_apply, Pi.add_apply]; simp only [P]; ring
  have d3 : HasDerivAt Q (4 * x * P x + 2 * (Airy.Ai x ^ 2 + Airy.Bi x ^ 2)) x := by
    have a := ((Airy.hasDerivAt_AiD x).pow 2).const_mul 2
    have b := ((Airy.hasDerivAt_BiD x).pow 2).const_mul 2
    have c := ((hasDerivAt_id x).const_mul 2).mul (d1 x)
    refine (((a.add b).add c).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun x => ?_)
    · simp only [P, id_eq]; push_cast; ring
    · simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, id_eq]; simp only [Q]
  have e1 : deriv (fun x => Airy.Ai x ^ 2 + Airy.Bi x ^ 2) = P := funext fun x => (d1 x).deriv
  have e2 : deriv P = Q := funext fun x => (d2 x).deriv
  rw [hM, e1, e2, d3.deriv, airyM_sq]
  ring

/-! ### §9.11(ii): Wronskian -/

theorem iteratedDeriv_two_eq (f : ℂ → ℂ) : iteratedDeriv 2 f = deriv (deriv f) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

/-- `π = 1/𝒲{Ai, Bi}` (9.2.7). -/
theorem airy_pi_eq (z : ℂ) :
    (π : ℂ) = 1 / (airyAi z * airyBiD z - airyAiD z * airyBi z) := by
  rw [dlmf_9_2_7 z, one_div_one_div]

theorem airy_wronskian_ne_zero (z : ℂ) : airyAi z * airyBiD z - airyAiD z * airyBi z ≠ 0 := by
  rw [dlmf_9_2_7 z]
  exact one_div_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)

/-- **DLMF 9.11.2**: `𝒲{Ai²(z), Ai(z)Bi(z), Bi²(z)} = 2π^{−3}`. -/
theorem dlmf_9_11_2 (z : ℂ) :
    wronskianN ![fun z => airyAi z ^ 2, fun z => airyAi z * airyBi z, fun z => airyBi z ^ 2] z =
      2 / (π : ℂ) ^ 3 := by
  have hAA := hasDerivAt_airyProd hasDerivAt_airyAi hasDerivAt_airyAi
  have hAB := hasDerivAt_airyProd hasDerivAt_airyAi hasDerivAt_airyBi
  have hBB := hasDerivAt_airyProd hasDerivAt_airyBi hasDerivAt_airyBi
  have dAA := hasDerivAt_airyProdD hasDerivAt_airyAi hasDerivAt_airyAiD hasDerivAt_airyAi
    hasDerivAt_airyAiD
  have dAB := hasDerivAt_airyProdD hasDerivAt_airyAi hasDerivAt_airyAiD hasDerivAt_airyBi
    hasDerivAt_airyBiD
  have dBB := hasDerivAt_airyProdD hasDerivAt_airyBi hasDerivAt_airyBiD hasDerivAt_airyBi
    hasDerivAt_airyBiD
  have sA : (fun z => airyAi z ^ 2) = fun z => airyAi z * airyAi z := funext fun z => sq _
  have sB : (fun z => airyBi z ^ 2) = fun z => airyBi z * airyBi z := funext fun z => sq _
  have e1 := funext fun z => (hAA z).deriv
  have e2 := funext fun z => (hAB z).deriv
  have e3 := funext fun z => (hBB z).deriv
  simp only [wronskianN, Matrix.det_fin_three, Matrix.of_apply, iteratedDeriv_zero,
    iteratedDeriv_one, iteratedDeriv_two_eq, Fin.val_zero, Fin.val_one, Fin.val_two,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Fin.isValue, Matrix.head_cons, Matrix.tail_cons, sA, sB, e1, e2, e3,
    (dAA z).deriv, (dAB z).deriv, (dBB z).deriv, airyProdD, airyProdDD]
  rw [airy_pi_eq z]
  have := airy_wronskian_ne_zero z
  field_simp
  ring

/-! ### §9.11(iv): indefinite integrals -/

section Indefinite

variable {w₁ w₁' w₂ w₂' : ℂ → ℂ}
  (h₁ : ∀ z, HasDerivAt w₁ (w₁' z) z) (h₁' : ∀ z, HasDerivAt w₁' (z * w₁ z) z)
  (h₂ : ∀ z, HasDerivAt w₂ (w₂' z) z) (h₂' : ∀ z, HasDerivAt w₂' (z * w₂ z) z)

include h₁ h₂ in
/-- The Wronskian 1.13.4 of two solutions, through the given derivatives. -/
theorem wronskian_airy_eq : wronskian w₁ w₂ = fun z => w₁ z * w₂' z - w₂ z * w₁' z :=
  funext fun z => by rw [wronskian, (h₁ z).deriv, (h₂ z).deriv]

include h₁ h₁' h₂ h₂'

/-- The Wronskian of two solutions is constant (Abel's identity, 9.2.8). -/
theorem wronskian_airy_const (z : ℂ) : wronskian w₁ w₂ z = wronskian w₁ w₂ 0 := by
  rw [wronskian_airy_eq h₁ h₂]
  have hd : ∀ z, HasDerivAt (fun z => w₁ z * w₂' z - w₂ z * w₁' z) 0 z := fun z => by
    have := ((h₁ z).mul (h₂' z)).sub ((h₂ z).mul (h₁' z))
    exact this.congr_deriv (by ring)
  exact is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
    (fun z => (hd z).deriv) z 0

/-- **DLMF 9.11.5**: `∫ w₁w₂ dz = −w₁′w₂′ + zw₁w₂`. -/
theorem dlmf_9_11_5 (z : ℂ) :
    HasDerivAt (fun z => -(w₁' z * w₂' z) + z * (w₁ z * w₂ z)) (w₁ z * w₂ z) z := by
  have := (((h₁' z).mul (h₂' z)).neg).add ((hasDerivAt_id z).mul ((h₁ z).mul (h₂ z)))
  exact this.congr_deriv (by simp only [Pi.mul_apply, id_eq]; ring)

/-- **DLMF 9.11.6**: `∫ w₁w₂′ dz = ½(w₁w₂ + z𝒲{w₁, w₂})`. -/
theorem dlmf_9_11_6 (z : ℂ) :
    HasDerivAt (fun z => (1 / 2 : ℂ) * (w₁ z * w₂ z + z * wronskian w₁ w₂ z)) (w₁ z * w₂' z) z := by
  rw [wronskian_airy_eq h₁ h₂]
  have := (((h₁ z).mul (h₂ z)).add ((hasDerivAt_id z).mul
    (((h₁ z).mul (h₂' z)).sub ((h₂ z).mul (h₁' z))))).const_mul (1 / 2 : ℂ)
  exact this.congr_deriv (by simp only [Pi.mul_apply, Pi.sub_apply, id_eq]; ring)

/-- **DLMF 9.11.7**: `∫ w₁′w₂′ dz = ⅓(w₁w₂′ + w₁′w₂ + zw₁′w₂′ − z²w₁w₂)`. -/
theorem dlmf_9_11_7 (z : ℂ) :
    HasDerivAt (fun z => (1 / 3 : ℂ) * (w₁ z * w₂' z + w₁' z * w₂ z + z * (w₁' z * w₂' z)
      - z ^ 2 * (w₁ z * w₂ z))) (w₁' z * w₂' z) z := by
  have := (((((h₁ z).mul (h₂' z)).add ((h₁' z).mul (h₂ z))).add
    ((hasDerivAt_id z).mul ((h₁' z).mul (h₂' z)))).sub
    ((hasDerivAt_pow 2 z).mul ((h₁ z).mul (h₂ z)))).const_mul (1 / 3 : ℂ)
  exact this.congr_deriv (by simp only [Pi.mul_apply, id_eq]; ring)

/-- **DLMF 9.11.8**: `∫ zw₁w₂ dz = ⅙(w₁w₂′ + w₁′w₂) − ⅓(zw₁′w₂′ − z²w₁w₂)`. -/
theorem dlmf_9_11_8 (z : ℂ) :
    HasDerivAt (fun z => (1 / 6 : ℂ) * (w₁ z * w₂' z + w₁' z * w₂ z)
      - (1 / 3 : ℂ) * (z * (w₁' z * w₂' z) - z ^ 2 * (w₁ z * w₂ z))) (z * (w₁ z * w₂ z)) z := by
  have := ((((h₁ z).mul (h₂' z)).add ((h₁' z).mul (h₂ z))).const_mul (1 / 6 : ℂ)).sub
    ((((hasDerivAt_id z).mul ((h₁' z).mul (h₂' z))).sub
      ((hasDerivAt_pow 2 z).mul ((h₁ z).mul (h₂ z)))).const_mul (1 / 3 : ℂ))
  exact this.congr_deriv (by simp only [Pi.mul_apply, id_eq]; ring)

/-- **DLMF 9.11.9**: `∫ zw₁w₂′ dz = ½w₁′w₂′ + ¼z²𝒲{w₁, w₂}`. -/
theorem dlmf_9_11_9 (z : ℂ) :
    HasDerivAt (fun z => (1 / 2 : ℂ) * (w₁' z * w₂' z) + (1 / 4 : ℂ) * (z ^ 2 * wronskian w₁ w₂ z))
      (z * (w₁ z * w₂' z)) z := by
  rw [wronskian_airy_eq h₁ h₂]
  have := ((((h₁' z).mul (h₂' z))).const_mul (1 / 2 : ℂ)).add
    (((hasDerivAt_pow 2 z).mul (((h₁ z).mul (h₂' z)).sub ((h₂ z).mul (h₁' z)))).const_mul
      (1 / 4 : ℂ))
  exact this.congr_deriv (by simp only [Pi.mul_apply, Pi.sub_apply]; ring)

/-- **DLMF 9.11.10**: `∫ zw₁′w₂′ dz = (3/10)(−w₁w₂ + zw₁w₂′ + zw₁′w₂) + ⅕(z²w₁′w₂′ − z³w₁w₂)`. -/
theorem dlmf_9_11_10 (z : ℂ) :
    HasDerivAt (fun z => (3 / 10 : ℂ) * (-(w₁ z * w₂ z) + z * (w₁ z * w₂' z) + z * (w₁' z * w₂ z))
      + (1 / 5 : ℂ) * (z ^ 2 * (w₁' z * w₂' z) - z ^ 3 * (w₁ z * w₂ z)))
      (z * (w₁' z * w₂' z)) z := by
  have a := (((((h₁ z).mul (h₂ z)).neg).add ((hasDerivAt_id z).mul ((h₁ z).mul (h₂' z)))).add
    ((hasDerivAt_id z).mul ((h₁' z).mul (h₂ z)))).const_mul (3 / 10 : ℂ)
  have b := (((hasDerivAt_pow 2 z).mul ((h₁' z).mul (h₂' z))).sub
    ((hasDerivAt_pow 3 z).mul ((h₁ z).mul (h₂ z)))).const_mul (1 / 5 : ℂ)
  exact (a.add b).congr_deriv (by simp only [Pi.mul_apply, id_eq]; ring)

/-- **DLMF 9.11.11**: `∫ w₁^{−2} f′(w₂/w₁) dz = f(w₂/w₁)/𝒲{w₁, w₂}`, wherever `w₁ ≠ 0`, for `f`
differentiable at `w₂/w₁` and `𝒲{w₁, w₂} ≠ 0`. -/
theorem dlmf_9_11_11 {f f' : ℂ → ℂ} {z : ℂ} (hz : w₁ z ≠ 0)
    (hf : HasDerivAt f (f' (w₂ z / w₁ z)) (w₂ z / w₁ z)) (hW : wronskian w₁ w₂ 0 ≠ 0) :
    HasDerivAt (fun z => f (w₂ z / w₁ z) / wronskian w₁ w₂ z)
      (1 / w₁ z ^ 2 * f' (w₂ z / w₁ z)) z := by
  have hc : (fun z => f (w₂ z / w₁ z) / wronskian w₁ w₂ z) =
      fun z => f (w₂ z / w₁ z) / wronskian w₁ w₂ 0 :=
    funext fun z => by rw [wronskian_airy_const h₁ h₁' h₂ h₂' z]
  have hq := (h₂ z).div (h₁ z) hz
  have := (hf.comp z hq).div_const (wronskian w₁ w₂ 0)
  rw [hc]
  refine this.congr_deriv ?_
  have e : wronskian w₁ w₂ 0 = w₁ z * w₂' z - w₂ z * w₁' z := by
    rw [← wronskian_airy_const h₁ h₁' h₂ h₂' z, wronskian_airy_eq h₁ h₂]
  rw [e] at hW ⊢
  field_simp

end Indefinite

/-- **DLMF 9.11.12**: `∫ dz/Ai²(z) = π Bi(z)/Ai(z)` (where `Ai(z) ≠ 0`). -/
theorem dlmf_9_11_12 {z : ℂ} (hz : airyAi z ≠ 0) :
    HasDerivAt (fun z => π * (airyBi z / airyAi z)) (1 / airyAi z ^ 2) z := by
  have := ((hasDerivAt_airyBi z).div (hasDerivAt_airyAi z) hz).const_mul (π : ℂ)
  refine this.congr_deriv ?_
  rw [airy_pi_eq z]
  have := airy_wronskian_ne_zero z
  field_simp

/-- **DLMF 9.11.13**: `∫ dz/(Ai(z)Bi(z)) = π ln(Bi(z)/Ai(z))` (principal branch, where `Ai(z) ≠ 0`
and `Bi(z)/Ai(z)` is not on `(−∞, 0]`). -/
theorem dlmf_9_11_13 {z : ℂ} (hz : airyAi z ≠ 0) (hs : airyBi z / airyAi z ∈ slitPlane) :
    HasDerivAt (fun z => π * Complex.log (airyBi z / airyAi z)) (1 / (airyAi z * airyBi z)) z := by
  have hq := (hasDerivAt_airyBi z).div (hasDerivAt_airyAi z) hz
  have := ((hq.clog hs)).const_mul (π : ℂ)
  refine this.congr_deriv ?_
  have hB : airyBi z ≠ 0 := by
    intro h; rw [h, zero_div] at hs; exact slitPlane_ne_zero hs rfl
  simp only [Pi.div_apply]
  rw [airy_pi_eq z]
  have := airy_wronskian_ne_zero z
  field_simp

/-- **DLMF 9.11.14**: `∫ Ai(z)Bi(z)/(Ai²(z) + Bi²(z))² dz = (π/2) Bi²(z)/(Ai²(z) + Bi²(z))`
(where `Ai² + Bi² ≠ 0`). -/
theorem dlmf_9_11_14 {z : ℂ} (hz : airyAi z ^ 2 + airyBi z ^ 2 ≠ 0) :
    HasDerivAt (fun z => π / 2 * (airyBi z ^ 2 / (airyAi z ^ 2 + airyBi z ^ 2)))
      (airyAi z * airyBi z / (airyAi z ^ 2 + airyBi z ^ 2) ^ 2) z := by
  have hS := ((hasDerivAt_airyAi z).pow 2).add ((hasDerivAt_airyBi z).pow 2)
  have := (((hasDerivAt_airyBi z).pow 2).div hS hz).const_mul ((π : ℂ) / 2)
  refine this.congr_deriv ?_
  simp only [Pi.add_apply, Pi.pow_apply]
  rw [airy_pi_eq z]
  have := airy_wronskian_ne_zero z
  field_simp
  ring

/-! ### §9.11(v): 9.11.19 -/

theorem tendsto_airyAi_atTop : Tendsto Airy.Ai atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => Real.exp (-(2 / 3) * t)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact tendsto_id.const_mul_atTop_of_neg (by norm_num)
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop 1] with t ht
  simpa using airyAi_real_le_exp ht

theorem re_airyZeta_ofReal {x : ℝ} (hx : 0 ≤ x) :
    (airyZeta (x : ℂ)).re = 2 / 3 * x ^ (3 / 2 : ℝ) := by
  rw [airyZeta, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow hx, show (2 / 3 : ℂ) * ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ) =
      ((2 / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring, ofReal_re]

theorem tendsto_airyAiD_atTop : Tendsto Airy.AiD atTop (𝓝 0) := by
  obtain ⟨K, hK0, hK⟩ := exists_airyAiD_env
  have h : Tendsto (fun t : ℝ => K * ((1 + t) * Real.exp (-(2 / 3) * t))) atTop (𝓝 0) := by
    have e : Tendsto (fun t : ℝ => (1 + t) * Real.exp (-(2 / 3) * t)) atTop (𝓝 0) := by
      have a := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 / 3 by norm_num))
      have b := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp
        (tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 / 3 by norm_num))
      have := (b.add (a.const_mul (3 / 2)))
      simp only [Function.comp_def, id_eq, pow_zero, one_mul, pow_one, add_zero, mul_zero]
        at this
      refine this.congr fun t => ?_
      rw [show -(2 / 3) * t = -(2 / 3 * t) by ring]; ring
    simpa using e.const_mul K
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop 1] with t ht
  have := hK t (by simp; linarith)
  rw [airyAiD_ofReal, norm_real, re_airyZeta_ofReal (by linarith)] at this
  rw [Real.norm_eq_abs] at this ⊢
  refine this.trans (mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    hK0)
  · simp [abs_of_nonneg (show (0 : ℝ) ≤ t by linarith)]
  · refine Real.exp_le_exp.2 ?_
    have : t ≤ t ^ (3 / 2 : ℝ) := one_le_rpow_three_halves ht
    nlinarith

theorem airyAi_zero_div_airyBi_zero : Airy.Ai 0 / Airy.Bi 0 = (√3)⁻¹ := by
  rw [Airy.Ai_zero, Airy.Bi_zero]
  have := Airy.c₁_pos.ne'
  field_simp

theorem airyAiD_zero_div_airyBiD_zero : Airy.AiD 0 / Airy.BiD 0 = -(√3)⁻¹ := by
  rw [Airy.AiD_zero, Airy.BiD_zero]
  have := Airy.c₂_pos.ne'
  field_simp

theorem airy_pi_eq_real (x : ℝ) : π = 1 / (Airy.Ai x * Airy.BiD x - Airy.AiD x * Airy.Bi x) := by
  rw [airy_wronskian_real x, one_div_one_div]

theorem airy_wronskian_real_ne_zero (x : ℝ) :
    Airy.Ai x * Airy.BiD x - Airy.AiD x * Airy.Bi x ≠ 0 := by
  rw [airy_wronskian_real x]
  exact one_div_ne_zero Real.pi_ne_zero

/-- **DLMF 9.11.19**: `∫_0^∞ dt/(Ai²(t) + Bi²(t)) = ∫_0^∞ t dt/(Ai′²(t) + Bi′²(t)) = π²/6`. -/
theorem dlmf_9_11_19 :
    ∫ t in Ioi (0 : ℝ), 1 / (Airy.Ai t ^ 2 + Airy.Bi t ^ 2) = π ^ 2 / 6 ∧
      ∫ t in Ioi (0 : ℝ), t / (Airy.AiD t ^ 2 + Airy.BiD t ^ 2) = π ^ 2 / 6 := by
  have hW := airy_wronskian_real
  constructor
  · have hB : ∀ x, 0 ≤ x → Airy.Bi x ≠ 0 := fun x hx => (airyBi_pos_of_nonneg hx).ne'
    have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun x => -π * Real.arctan (Airy.Ai x / Airy.Bi x))
        (1 / (Airy.Ai x ^ 2 + Airy.Bi x ^ 2)) x := fun x hx => by
      have hb := hB x hx
      have := (((Airy.hasDerivAt_Ai x).div (Airy.hasDerivAt_Bi x) hb).arctan).const_mul (-π)
      refine this.congr_deriv ?_
      simp only [Pi.div_apply]
      have hS : Airy.Ai x ^ 2 + Airy.Bi x ^ 2 ≠ 0 := by positivity
      have h1 : 1 + (Airy.Ai x / Airy.Bi x) ^ 2 =
          (Airy.Ai x ^ 2 + Airy.Bi x ^ 2) / Airy.Bi x ^ 2 := by
        field_simp; ring
      rw [h1, airy_pi_eq_real x]
      have := airy_wronskian_real_ne_zero x
      field_simp
      ring
    have hlim : Tendsto (fun x => -π * Real.arctan (Airy.Ai x / Airy.Bi x)) atTop (𝓝 0) := by
      have hq : Tendsto (fun x => Airy.Ai x / Airy.Bi x) atTop (𝓝 0) := by
        have hb0 := airyBi_pos_of_nonneg (le_refl (0 : ℝ))
        have h0 := tendsto_airyAi_atTop.norm.div_const (Airy.Bi 0)
        rw [norm_zero, zero_div] at h0
        refine squeeze_zero_norm' ?_ h0
        filter_upwards [eventually_ge_atTop 0] with x hx
        rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (airyBi_pos_of_nonneg hx)]
        refine div_le_div_of_nonneg_left (abs_nonneg _) hb0 ?_
        have := airyBi_ge hx
        nlinarith [Airy.c₂_pos, Real.sqrt_nonneg 3, mul_nonneg (mul_nonneg (Real.sqrt_nonneg 3)
          Airy.c₂_pos.le) hx]
      simpa using (Real.continuous_arctan.tendsto 0 |>.comp hq).const_mul (-π)
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun x _ => by positivity) hlim,
      airyAi_zero_div_airyBi_zero, Real.arctan_inv_sqrt_three]
    ring
  · have hB : ∀ x, 0 ≤ x → Airy.BiD x ≠ 0 := fun x hx => (airyBiD_pos_of_nonneg hx).ne'
    have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun x => π * Real.arctan (Airy.AiD x / Airy.BiD x))
        (x / (Airy.AiD x ^ 2 + Airy.BiD x ^ 2)) x := fun x hx => by
      have hb := hB x hx
      have := (((Airy.hasDerivAt_AiD x).div (Airy.hasDerivAt_BiD x) hb).arctan).const_mul π
      refine this.congr_deriv ?_
      simp only [Pi.div_apply]
      have hS : Airy.AiD x ^ 2 + Airy.BiD x ^ 2 ≠ 0 := by positivity
      have h1 : 1 + (Airy.AiD x / Airy.BiD x) ^ 2 =
          (Airy.AiD x ^ 2 + Airy.BiD x ^ 2) / Airy.BiD x ^ 2 := by
        field_simp; ring
      rw [h1, airy_pi_eq_real x]
      have := airy_wronskian_real_ne_zero x
      field_simp
    have hlim : Tendsto (fun x => π * Real.arctan (Airy.AiD x / Airy.BiD x)) atTop (𝓝 0) := by
      have hq : Tendsto (fun x => Airy.AiD x / Airy.BiD x) atTop (𝓝 0) := by
        have hb0 := airyBiD_pos_of_nonneg (le_refl (0 : ℝ))
        have h0 := tendsto_airyAiD_atTop.norm.div_const (Airy.BiD 0)
        rw [norm_zero, zero_div] at h0
        refine squeeze_zero_norm' ?_ h0
        filter_upwards [eventually_ge_atTop 0] with x hx
        rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (airyBiD_pos_of_nonneg hx)]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hb0 (airyBiD_ge hx)
      simpa using (Real.continuous_arctan.tendsto 0 |>.comp hq).const_mul π
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun x hx => by
        have : (0 : ℝ) < x := hx
        positivity) hlim,
      airyAiD_zero_div_airyBiD_zero, Real.arctan_neg, Real.arctan_inv_sqrt_three]
    ring

end Azurite.DLMF
