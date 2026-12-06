/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.NatPrimitiveFloat
public import Azurite.AzBigExpFloat.Equiv.Compare
public import Azurite.AzBigExpFloat.Equiv.Conversion
public import Azurite.AzBigExpFloat.Equiv.Float64

@[expose] public section

/-!
# Correctness of the natural-number/primitive-float comparisons

The value of a `Float` or `Float32` is the value `UnpackedFloat.toVal` of its unpacked model
(`none` for `NaN`, `±∞` as `⊤`/`⊥` in `EReal`).  Each comparison is the comparison of
`n` with that value, `none` (or `false`) exactly for `NaN`; the `abs` versions use
`max v (-v)`, the absolute value in `EReal`.
-/

namespace Azurite.AzNat

open Float.Model (UnpackedFloat)

/-- `partialCompareUnpacked` compares `n` with the value of `u`. -/
theorem partialCompareUnpacked_eq (n : AzNat) (u : UnpackedFloat) :
    n.partialCompareUnpacked u = u.toVal.map (Ord.compare ((n.toNat : ℝ) : EReal)) := by
  rw [partialCompareUnpacked, AzBigExpFloat.partialCompare_eq, AzBigExpFloat.toVal_ofAzNat,
    AzBigExpFloat.toVal_ofUnpacked]
  cases u.toVal <;> rfl

/-- `partialCompareAbsUnpacked` compares `n` with the absolute value of `u`. -/
theorem partialCompareAbsUnpacked_eq (n : AzNat) (u : UnpackedFloat) :
    n.partialCompareAbsUnpacked u =
      u.toVal.map (fun v => Ord.compare ((n.toNat : ℝ) : EReal) (Max.max v (-v))) := by
  rw [partialCompareAbsUnpacked, AzBigExpFloat.partialCompare_eq, AzBigExpFloat.toVal_ofAzNat,
    AzBigExpFloat.toVal_abs, AzBigExpFloat.toVal_ofUnpacked]
  cases u.toVal <;> rfl

/-- `partialCompareFloat` compares `n` with the value of `f` (`none` for `NaN`). -/
theorem partialCompareFloat_eq (n : AzNat) (f : Float) :
    n.partialCompareFloat f = f.toModel.unpack.toVal.map (Ord.compare ((n.toNat : ℝ) : EReal)) :=
  partialCompareUnpacked_eq n _

/-- `partialCompareFloat32` compares `n` with the value of `f` (`none` for `NaN`). -/
theorem partialCompareFloat32_eq (n : AzNat) (f : Float32) :
    n.partialCompareFloat32 f = f.toModel.unpack.toVal.map (Ord.compare ((n.toNat : ℝ) : EReal)) :=
  partialCompareUnpacked_eq n _

/-- `partialCompareAbsFloat` compares `n` with `|f|` (`none` for `NaN`). -/
theorem partialCompareAbsFloat_eq (n : AzNat) (f : Float) :
    n.partialCompareAbsFloat f =
      f.toModel.unpack.toVal.map (fun v => Ord.compare ((n.toNat : ℝ) : EReal) (Max.max v (-v))) :=
  partialCompareAbsUnpacked_eq n _

/-- `partialCompareAbsFloat32` compares `n` with `|f|` (`none` for `NaN`). -/
theorem partialCompareAbsFloat32_eq (n : AzNat) (f : Float32) :
    n.partialCompareAbsFloat32 f =
      f.toModel.unpack.toVal.map (fun v => Ord.compare ((n.toNat : ℝ) : EReal) (Max.max v (-v))) :=
  partialCompareAbsUnpacked_eq n _

/-- `beqFloat n f` holds iff `f` is not `NaN` and its value is `n`. -/
theorem beqFloat_iff (n : AzNat) (f : Float) :
    n.beqFloat f = true ↔ f.toModel.unpack.toVal = some ((n.toNat : ℝ) : EReal) := by
  rw [beqFloat, partialCompareFloat_eq]
  cases f.toModel.unpack.toVal with
  | none => simp
  | some v =>
    simp only [Option.map_some, beq_iff_eq, Option.some.injEq, compare_eq_iff_eq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- `beqFloat32 n f` holds iff `f` is not `NaN` and its value is `n`. -/
theorem beqFloat32_iff (n : AzNat) (f : Float32) :
    n.beqFloat32 f = true ↔ f.toModel.unpack.toVal = some ((n.toNat : ℝ) : EReal) := by
  rw [beqFloat32, partialCompareFloat32_eq]
  cases f.toModel.unpack.toVal with
  | none => simp
  | some v =>
    simp only [Option.map_some, beq_iff_eq, Option.some.injEq, compare_eq_iff_eq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- `eqAbsFloat n f` holds iff `f` is not `NaN` and its absolute value is `n`. -/
theorem eqAbsFloat_iff (n : AzNat) (f : Float) :
    n.eqAbsFloat f = true ↔
      ∃ v, f.toModel.unpack.toVal = some v ∧ Max.max v (-v) = ((n.toNat : ℝ) : EReal) := by
  rw [eqAbsFloat, partialCompareAbsFloat_eq]
  cases f.toModel.unpack.toVal with
  | none => simp
  | some v =>
    simp only [Option.map_some, beq_iff_eq, Option.some.injEq, compare_eq_iff_eq]
    exact ⟨fun h => ⟨v, rfl, h.symm⟩, fun ⟨w, hw, h⟩ => by cases hw; exact h.symm⟩

/-- `eqAbsFloat32 n f` holds iff `f` is not `NaN` and its absolute value is `n`. -/
theorem eqAbsFloat32_iff (n : AzNat) (f : Float32) :
    n.eqAbsFloat32 f = true ↔
      ∃ v, f.toModel.unpack.toVal = some v ∧ Max.max v (-v) = ((n.toNat : ℝ) : EReal) := by
  rw [eqAbsFloat32, partialCompareAbsFloat32_eq]
  cases f.toModel.unpack.toVal with
  | none => simp
  | some v =>
    simp only [Option.map_some, beq_iff_eq, Option.some.injEq, compare_eq_iff_eq]
    exact ⟨fun h => ⟨v, rfl, h.symm⟩, fun ⟨w, hw, h⟩ => by cases hw; exact h.symm⟩

end Azurite.AzNat
