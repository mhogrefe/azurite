/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Tensor/Dual/TorusInterpolation.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Tensor.Dual.Spec
public import Azurite.Theory.OddZeta.Tensor.Dual.SplitPowerEval

set_option linter.all false -- as in the upstream build

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ZetaValues.Tensor.Dual.TorusInterpolation

/-! # Interpolating from roots of unity -/

variable {K I : Type}

abbrev Poly (K : Type) := MvPolynomial K ℤ

open MvPolynomial

/-- The complex specializations we test. -/
def Torus (φ : Poly K →+* ℂ) : Prop :=
  ∀ k, ‖φ (X k)‖ = 1

/-- Recover entries over K. -/
def specialize (K : Type) [CommRing K] : Poly K →+* K :=
  eval₂Hom (Int.castRingHom K) id

theorem specialize_X [CommRing K] (k : K) : specialize K (X k) = k := by
  simp [specialize]

variable {Price : (I → ℂ) → ℝ → Prop} {B p q : ℝ}

def ProbeOK (Price : (I → ℂ) → ℝ → Prop) (B p : ℝ)
    (a : I → Poly K) : Prop :=
  ∀ φ : Poly K →+* ℂ, Torus φ →
    (∀ i, ‖φ (a i)‖ ≤ (2:ℝ)^B) ∧ Price (φ ∘ a) p

theorem ProbeOK.atom {a : I → Poly K} (h : ProbeOK Price B p a)
    (x : K → qbar) (hx : ∀ k, IsOfFinOrder (x k)) :
    Atom Price B p (eval₂Hom (Int.castRingHom qbar) x ∘ a) := by
  let f := eval₂Hom (Int.castRingHom qbar) x
  have torus (σ : qbar →+* ℂ) : Torus (σ.comp f) := by
    intro k
    simpa [f] using (σ.toMonoidHom.isOfFinOrder (hx k)).norm_eq_one
  refine ⟨?_, fun σ => (h _ (torus σ)).1, fun σ => (h _ (torus σ)).2⟩
  intro i
  change IsIntegral ℤ (f (a i))
  induction a i using MvPolynomial.induction_on with
  | C z => simpa [f] using! (isIntegral_intCast (B := qbar) z)
  | add _ _ i j => rw [map_add]; exact i.add j
  | mul_X _ k i =>
      rw [map_mul]
      exact i.mul (by simpa [f] using! isIntegral_root (hx k))

theorem interpolate [Finite I] [CommRing K]
    {n : ℕ} {f : (Fin n → I) → ℤ} {θ : ℝ}
    (h : ∀ a b, Atom Price B p a → Atom Price B q b → PairVanishes f θ a b)
    {a b : I → Poly K} (ha : ProbeOK Price B p a) (hb : ProbeOK Price B q b) :
    PairVanishes f θ (specialize K ∘ a) (specialize K ∘ b) := by
  suffices PairVanishes f θ a b from this.map _
  exact PairVanishes.of_roots_map (Int.castRingHom qbar) Int.cast_injective
    (fun x hx => h _ _ (ha.atom x hx) (hb.atom x hx))

end OAI.NumberTheory.ZetaValues.Tensor.Dual.TorusInterpolation
