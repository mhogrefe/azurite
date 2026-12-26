/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Presentation/NormBound.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Presentation.MatrixIso

set_option linter.all false -- as in the upstream build

/-!
# Asymptotic bound on matrix norm

`Fare w M r`: the matrix family M costs at most r at temperature of w.
This concerns **only** operator norm: we are measuring here what happens
at the hub/origin. In particular this is unrelated to any complexity
cost needed to implement M across sites.

`Fare w M 0` is definitionally `MatrixIso.Tight w.U w.temp M`.
Cf. also `MovingFlags.Germ` for growth regimes on scalar germs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Filter Topology Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {ι : Type}

/-- Scalar version; one-sided! -/
def Toll (w : ThermalScale ι) (f : ι → ℝ) (r : ℝ) : Prop :=
  ∀ s : ℝ, r < s → ∀ᶠ i in w.U, f i ≤ Real.exp (s / w.temp i)

/-- A bound on cost in operator norm. -/
def Fare (w : ThermalScale ι) {X Y : ι → Type}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (X i)]
    (M : ∀ i, Matrix (Y i) (X i) ℂ) (r : ℝ) : Prop :=
  Toll w (fun i => ‖M i‖) r

variable {w : ThermalScale ι} {r s : ℝ}

namespace Toll

variable {f g : ι → ℝ}

lemma mono (h : Toll w f r) (e : r ≤ s) : Toll w f s :=
  fun _ ht => h _ (e.trans_lt ht)

lemma of_eventually_le (h : Toll w f r) (e : ∀ᶠ i in w.U, g i ≤ f i) : Toll w g r := by
  intro s hs
  filter_upwards [h s hs, e] with i hi hi'
  exact hi'.trans hi

lemma of_le (h : Toll w f r) (e : ∀ i, g i ≤ f i) : Toll w g r :=
  h.of_eventually_le (.of_forall e)

lemma of_bound (h : ∀ᶠ i in w.U, f i ≤ Real.exp (r / w.temp i)) : Toll w f r := by
  intro s hs
  filter_upwards [h] with i hi
  exact hi.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hs.le (w.temp_pos i).le))

lemma exp (r : ℝ) : Toll w (fun i => Real.exp (r / w.temp i)) r :=
  of_bound (.of_forall fun _ => le_rfl)

lemma const (c : ℝ) : Toll w (fun _ => c) 0 := by
  intro s hs
  have ht : Tendsto w.temp w.U (𝓝 0) :=
    squeeze_zero (fun i => (w.temp_pos i).le) w.temp_le w.eps_lim
  have hc := ht.const_mul c
  rw [mul_zero] at hc
  filter_upwards [hc.eventually (ge_mem_nhds hs)] with i hi
  exact ((le_div_iff₀ (w.temp_pos i)).mpr hi).trans ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _))

lemma mul (h : Toll w f r) (k : Toll w g s) (hg : ∀ i, 0 ≤ g i) :
    Toll w (fun i => f i * g i) (r+s) := by
  intro t ht
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_sub_iff_add_lt.mpr ht)
  filter_upwards [h x hx, k (t - x) (by linarith)] with i hi hj
  exact (mul_le_mul hi hj (hg i) (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add, ← add_div, add_sub_cancel])

lemma max (h : Toll w f r) (k : Toll w g r) :
    Toll w (fun i => max (f i) (g i)) r := by
  intro s hs
  filter_upwards [h s hs, k s hs] with i hi hj
  exact max_le hi hj

lemma add (h : Toll w f r) (k : Toll w g r) : Toll w (fun i => f i + g i) r := by
  have h' := (h.max k).mul (const 2) fun _ => zero_le_two
  rw [add_zero] at h'
  apply h'.of_le
  intro i
  rw [mul_two]
  exact add_le_add (le_max_left ..) (le_max_right ..)

end Toll

namespace Fare

variable {X Y Z T : ι → Type}
  [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  [∀ i, Fintype (Z i)] [∀ i, Fintype (T i)]
  [∀ i, DecidableEq (X i)]
  {M N : ∀ i, Matrix (Y i) (X i) ℂ}

lemma toll (h : Fare w M r) : Toll w (fun i => ‖M i‖) r := h

lemma mono (h : Fare w M r) (e : r ≤ s) : Fare w M s := h.toll.mono e

lemma of_bound (h : ∀ᶠ i in w.U, ‖M i‖ ≤ Real.exp (r / w.temp i)) : Fare w M r :=
  Toll.of_bound h

lemma of_bdd {C : ℝ} (h : ∀ᶠ i in w.U, ‖M i‖ ≤ C) : Fare w M 0 :=
  (Toll.const C).of_eventually_le h

lemma zero : Fare w (fun i => (0 : Matrix (Y i) (X i) ℂ)) r :=
  of_bound (.of_forall fun _ => by rw [norm_zero]; exact (Real.exp_pos _).le)

lemma one : Fare w (fun i => (1 : Matrix (X i) (X i) ℂ)) 0 :=
  of_bdd (.of_forall fun _ => l2_opNorm_one_le)

lemma fromRows (h : Fare w M r)
    {P : ∀ i, Matrix (Z i) (X i) ℂ} (k : Fare w P r) :
    Fare w (fun i => fromRows (M i) (P i)) r :=
  (h.toll.add k.toll).of_le fun _ => l2_opNorm_fromRows ..

section
variable [∀ i, DecidableEq (Z i)]

lemma mul (h : Fare w M r) {P : ∀ i, Matrix (X i) (Z i) ℂ} (k : Fare w P s) :
    Fare w (fun i => M i * P i) (r+s) :=
  (h.toll.mul k.toll (fun _ => norm_nonneg _)).of_le fun _ => l2_opNorm_mul ..

lemma kron (h : Fare w M r) {P : ∀ i, Matrix (T i) (Z i) ℂ} (k : Fare w P s) :
    Fare w (fun i => M i ⊗ₖ P i) (r+s) :=
  (h.toll.mul k.toll (fun _ => norm_nonneg _)).of_le fun _ => l2_opNorm_kronecker_le ..

lemma fromCols (h : Fare w M r) {P : ∀ i, Matrix (Y i) (Z i) ℂ} (k : Fare w P r) :
    Fare w (fun i => fromCols (M i) (P i)) r :=
  (h.toll.add k.toll).of_le fun _ => l2_opNorm_fromCols ..

end

lemma isometry (h : ∀ i, (M i)ᴴ * M i = 1) : Fare w M 0 :=
  of_bdd (C := 1) (.of_forall fun i => by
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, sq, ← l2_opNorm_conjTranspose_mul_self,
      h, one_pow]
    exact l2_opNorm_one_le)

variable [∀ i, DecidableEq (Y i)]

lemma conjTranspose (h : Fare w M r) : Fare w (fun i => (M i)ᴴ) r :=
  h.toll.of_le fun _ => (l2_opNorm_conjTranspose _).le

lemma orth (h : ∀ i, M i * (M i)ᴴ = 1) : Fare w M 0 := by
  have k : Fare w (fun i => (M i)ᴴ) 0 := isometry fun i => by simpa using h i
  simpa using k.conjTranspose

end Fare
