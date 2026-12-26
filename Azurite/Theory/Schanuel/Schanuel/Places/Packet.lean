/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Places/Packet.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Places.ProductFormula
public import Azurite.Theory.Schanuel.Schanuel.Orbit.Sheet

set_option linter.all false -- as in the upstream build

/-! # Places from the approximating sheet

Interface for constructing a product-formula mean with a guaranteed
proportion of the archimedean places realizing requested returns.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places

open Orbit PolynomialGap Filter

variable {ι t : Type} [Fintype t] {m : ℕ} {x : t → ℂ} {idx : Fin m → t}
  {S : Family x idx} {z y : Option ι → t} {n R : ℕ}

local notation "τ" => 2 * (Real.pi : ℂ) * Complex.I

def packet (st : SheetOrbit S z y n R) (d : ℕ) (u : Option (↥st.J) → ℤ) : Set Arch :=
  {σ | (σ ∘ (x ∘ idx)) ∈ Metric.ball (x ∘ idx) (S.r n) ∧
    (∀ i, σ (S.w n (x ∘ idx) i) = S.w n (σ ∘ (x ∘ idx)) i) ∧
    (∀ i, σ (Complex.exp
      ((st.L (x ∘ idx) i + τ * (st.W.mulVec u i : ℂ)) / 2^d)) =
      Complex.exp (st.L (σ ∘ (x ∘ idx)) i / 2^d))}

lemma one_mem_packet (st : SheetOrbit S z y n R) (d : ℕ) : 1 ∈ packet st d 0 :=
  ⟨Metric.mem_ball_self (S.sheet n).radius, fun _ => rfl,
    fun i => by simp; rfl⟩

class PacketBound : Prop where
  has {good : Law → Prop} (hg : Adjustable good)
      {ι t : Type} [Fintype ι] [Fintype t] {x : t → ℂ}
      {m : ℕ} {idx : Fin m → t}
      (S : Family x idx) (z y : Option ι → t) :
    ∃ C : ℕ, 0 < C ∧
      ∀ n {R} (st : SheetOrbit S z y n R) (d : ℕ),
      ∃ μ : Law, good μ ∧
        (∀ i, μ.h (S.w n (x ∘ idx) i) ≤ (2 * (S.H n : ℝ))^C) ∧
        ∀ u, (S.k n : ℝ)^(-(1-S.ξ)) / (2 * S.H n * (2:ℝ)^d)^C ≤ μ.mass (packet st d u)

end OAI.NumberTheory.Transcendence.Schanuel.Places
