/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/ArithmeticPlane/Approximation.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Places.ProductFormula
public import Azurite.Theory.Schanuel.Schanuel.Counterexample
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul

set_option linter.all false -- as in the upstream build

/-! # Approximation data for the arithmetic plane

For any counterexample obtained in the Ax-differential step of our proof
of Schanuel, we will prepare scales, approximation data, packets and
arithmetic in the form specified here. This specification packages
the main inputs to our affine counterpart of the manuscript's final
packet argument.

Definitions are relative to a fixed ultrafilter on the natural numbers
and all limits hereafter are along that ultrafilter.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ArithmeticPlane

open Filter Places

local notation "τ" => 2 * (Real.pi : ℂ) * Complex.I

scoped instance germCharZero {I : Type*} {R : Type*} (l : Filter I) [l.NeBot]
    [Field R] [CharZero R] : CharZero (Germ l R) where
  cast_injective n m h := by
    change (↑(fun _ : I => (n : R)) : Germ l R) = ↑(fun _ : I => (m : R)) at h
    exact Nat.cast_injective (Germ.coe_eq.mp h).exists.choose_spec

/-- Approximation and the arithmetic plane. -/
structure ApproxData {ι : Type} [Fintype ι] (J : Type) [Fintype J]
    {K : IntermediateField ℚ ℂ} (y z : Option ι → K) (U : Ultrafilter ℕ) where
  adv : Counterexample y z K.val.toRingHom

  k : ℕ → ℕ
  k_large (n) : 2 ≤ k n
  k_grows : Tendsto k U atTop
  η : ℝ
  margin : η ∈ Set.Ioo (0 : ℝ) 1
  d : ℕ → ℕ
  depth (n) : (k n : ℝ)^η ≤ 2^(d n) ∧ 2^(d n) ≤ (k n : ℝ)^(2*η)

  p : ℕ → ℕ
  pos (n) : 0 < p n
  W : ℕ → Matrix (Option ι) J ℤ
  pivot : J → Option ι

  diag (n j) : W n (pivot j) j = p n
  offdiag (n) {i j} : i ≠ j → W n (pivot i) j = 0
  p_small (c : ℝ) : 0 < c → ∀ᶠ n in U, (p n : ℝ) ≤ (k n : ℝ)^c
  W_small (c : ℝ) : 0 < c → ∀ᶠ n in U, ∀ i j, |(W n i j : ℝ)| ≤ (k n : ℝ)^c

  μ : ℕ → Law
  packet : ℕ → (J → ℤ) → Set Arch
  mass (n u) : (k n : ℝ)^(η-1) ≤ (μ n).mass (packet n u)
  center (n) : 1 ∈ packet n 0
  fixes {n u σ} : σ ∈ packet n u → σ Complex.I = Complex.I

  eval : K → ℕ → ℂ
  height (x : K) (c : ℝ) : 0 < c → ∀ᶠ n in U, (μ n).h (eval x n) ≤ (k n : ℝ)^c
  close (x : K) : ∀ᶠ n in U, ∀ u σ, σ ∈ packet n u →
    dist (σ (eval x n)) (x : ℂ) ≤ Real.exp (-((k n : ℝ)^(1+η)))

  L : ℕ → Arch → Option ι → ℂ
  period {n u σ} : σ ∈ packet n u → L n σ none = τ
  exp {n u σ} : σ ∈ packet n u → ∀ i, Complex.exp (L n σ i) = σ (eval (y i) n)
  L_close {n u σ} : σ ∈ packet n u → ∀ i,
    dist (L n σ i) (z i : ℂ) ≤ Real.exp (-((k n : ℝ)^(1+η)))
  linear {n u σ} : σ ∈ packet n u → ∀ i,
    (p n : ℂ) * L n σ i = ∑ j, (W n i j : ℂ) * L n σ (pivot j)
  shoot {n u σ} : σ ∈ packet n u → ∀ i,
    σ (Complex.exp ((L n 1 i + τ * ((W n).mulVec u i : ℂ)) / 2^(d n))) =
      Complex.exp (L n σ i / 2^(d n))

  M : Subfield (Germ (U : Filter ℕ) ℂ)
  lift : K →+* M
  lift_eq (x : K) : (lift x : Germ (U : Filter ℕ) ℂ) = (eval x : ℕ → ℂ)
  Q : Matrix (Option ι) J M
  Q_eq (i j) : (Q i j : Germ (U : Filter ℕ) ℂ) =
    (fun n : ℕ ↦ (W n i j : ℂ) / (p n : ℂ))
  p_mem : (↑(fun n : ℕ => (p n : ℂ)) : Germ (U : Filter ℕ) ℂ) ∈ M
  tame (a : ℕ → ℂ) : (a : Germ (U : Filter ℕ) ℂ) ∈ M →
    ∀ᶠ n in U, ‖a n‖ ≤ Real.exp ((k n : ℝ)^(1-η))
  transverse :
    LinearMap.range (disc (lift ∘ y) (lift ∘ z)) ⊔
      Submodule.span M (Set.range fun j i => Q i j) = ⊤

/-- Target for the final experiment eliminating the premise. -/
def NoApproxData : Prop :=
  ∃ good : Law → Prop, Adjustable good ∧
    ∀ (ι : Type) [Fintype ι] (J : Type) [Fintype J]
      (K : IntermediateField ℚ ℂ) (y z : Option ι → K)
      (U : Ultrafilter ℕ) (P : ApproxData J y z U), (∀ n, good (P.μ n)) → False

end OAI.NumberTheory.Transcendence.Schanuel.ArithmeticPlane
