/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Presentation/DimensionRatio.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Presentation.Growth
public import Azurite.Theory.Schanuel.Schanuel.Presentation.MatrixIso

set_option linter.all false -- as in the upstream build

/-!
# Comparable scales

Cell-level volume and call quantities are normalized by register dimension.
`ComparableDims` will ensure that the two dimension normalizations along an arrow are
compatible; knowing this in both directions allows us to reflect as well
as preserve equality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Filter Topology

variable {ι : Type}

/-- Growth parameter underlying the thermal data. -/
abbrev ThermalScale.pace (w : ThermalScale ι) : Pace ι := ⟨w.U, w.eps, w.eps_pos, w.eps_lim⟩

/-- Mutual comparability of register sizes in the ultrafilter. -/
structure ComparableDims (w : ThermalScale ι) (X Y : Reg ι) : Prop where
  fits : w.pace.Fits X.bulk Y.bulk
  back : w.pace.Fits Y.bulk X.bulk

namespace ComparableDims

variable {w : ThermalScale ι} {X Y Z T : Reg ι}

lemma refl (X : Reg ι) : ComparableDims w X X := ⟨Pace.fits_refl .., Pace.fits_refl ..⟩

lemma symm (h : ComparableDims w X Y) : ComparableDims w Y X := ⟨h.back, h.fits⟩

lemma trans (h : ComparableDims w X Y) (k : ComparableDims w Y Z) : ComparableDims w X Z :=
  ⟨h.fits.trans k.fits, k.back.trans h.back⟩

lemma of_tendsto {r : ℝ} (hr : 0 < r)
    (h : Tendsto (fun i => X.dim i / Y.dim i) w.U (𝓝 r)) : ComparableDims w X Y := by
  refine ⟨⟨_, h⟩, r⁻¹, ?_⟩
  simpa using h.inv₀ hr.ne'

lemma of_mul {r : ℝ} (hr : 0 < r)
    (h : ∀ i, X.dim i = r * Y.dim i) : ComparableDims w X Y :=
  of_tendsto hr <| tendsto_const_nhds.congr fun i => ((div_eq_iff (Y.dim_pos i).ne').mpr (h i)).symm

lemma limit (h : ComparableDims w X Y) :
    Tendsto (fun i => X.dim i / Y.dim i) w.U (𝓝 (w.pace.ratio X.bulk Y.bulk)) :=
  h.fits.limit

lemma ratio_pos (h : ComparableDims w X Y) : 0 < w.pace.ratio X.bulk Y.bulk :=
  h.fits.ratio_pos h.back

lemma prod (h : ComparableDims w X Y) (k : ComparableDims w Z T) : ComparableDims w (X.prod Z) (Y.prod T) := by
  constructor <;> rw [Reg.bulk_prod, Reg.bulk_prod]
  · exact h.fits.mul k.fits
  · exact h.back.mul k.back

lemma sums (h : ComparableDims w X Z) (k : ComparableDims w Y Z) : ComparableDims w (X.sum Y) Z :=
  of_tendsto (add_pos h.ratio_pos k.ratio_pos) <| (h.limit.add k.limit).congr fun _ => by
    simp only [Frame.dim_sum, add_div]

lemma left (h : ComparableDims w X Y) : ComparableDims w X (X.sum Y) :=
  ((refl _).sums h.symm).symm

lemma right (h : ComparableDims w X Y) : ComparableDims w Y (X.sum Y) :=
  (h.sums (refl _)).symm

end ComparableDims
