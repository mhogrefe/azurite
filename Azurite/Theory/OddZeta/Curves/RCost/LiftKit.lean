/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Curves/RCost/LiftKit.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Curves.Taylor.SpectralKit

set_option linter.all false -- as in the upstream build

/-!
# Small lifts of ordinary values and jets to sections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ZetaValues.Curves
namespace Cover

class LiftKit : Prop where
  complex {L : Line ℂ} (A : Cover L) {R : ℝ} (hR : 1 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R)
      (hd : ∀ w, ‖w - z‖ < R⁻¹ → L.d.eval w ≠ 0)
      (y : A.Fiber (.id ℂ) z → ℂ) (hy : ∀ p, ‖y p‖ ≤ 1) :
    ∃ x ∈ A.W (L.d.natDegree + 1),
      (∀ p : A.Fiber (.id ℂ) z, p.val x = y p) ∧
      A.spectral (.id ℂ) x ≤
        (64 * (L.d.natDegree + 2 : ℝ) * (A.deg + 1) * R) ^
          (64 * (L.d.natDegree + 3)^2)
  finite {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
      {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
      {L : Line k} (A : Cover L) (ι : k →+* Ω)
      {g : ℕ} (hg : A.SplittingBudget g) (hu : ‖(g : Ω)‖ = 1)
      {c : k} (hc : ‖ι c‖ ≤ 1) (hd : ∀ w, ‖w - ι c‖ < 1 → L.d.eval₂ ι w ≠ 0)
      (j : ℕ) (y : A.Fiber (.id k) c × Fin j → k) (hy : ∀ i, ‖ι (y i)‖ ≤ 1) :
    ∃ x ∈ A.W (L.d.natDegree + j), A.jets c j x = y ∧ A.spectral ι x ≤ 1

end Cover
end OAI.NumberTheory.ZetaValues.Curves
