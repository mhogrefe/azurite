/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Algebra.Order.Ring.Cone
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Ring.Ordering.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # BPR Section 2.1 — Cones, proper cones, and the positive cone

**Definition (BPR p.36).** A *cone* of a field `F` is a subset `C ⊆ F`
satisfying:
1. `x ∈ C, y ∈ C ⇒ x + y ∈ C`
2. `x ∈ C, y ∈ C ⇒ x · y ∈ C`
3. `x ∈ F ⇒ x² ∈ C`

The cone `C` is *proper* if in addition `−1 ∉ C`.

**Mathlib correspondence.**
- BPR's "cone" is a `Subsemiring` that contains all squares.
  We define `IsCone` below as this predicate on a `Subsemiring`.
- BPR's "proper cone" is exactly Mathlib's `Subsemiring.IsPreordering`
  (from `Mathlib.Algebra.Order.Ring.Ordering.Defs`):
  a `Subsemiring` containing all squares with `−1 ∉ C`.
- A *pointed* subsemiring (`Subsemiring.IsPointed`) additionally satisfies
  `a ∈ C ∧ −a ∈ C → a = 0`; a pointed *spanning* one (`Subsemiring.IsSpanning`:
  `a ∈ C ∨ −a ∈ C`) is the positive cone of a *total* order.
- The *positive cone* `{x ∈ F | x ≥ 0}` of an ordered field is
  `Subsemiring.nonneg` from `Mathlib.Algebra.Order.Ring.Cone`.
-/

namespace Azurite.BPR

variable {F : Type*} [CommRing F]

/-- **BPR Definition (Cone).** A *cone* of a commutative ring `F` is a
    `Subsemiring` that contains all squares.
    This is weaker than Mathlib's `Subsemiring.IsPreordering`, which additionally
    requires `−1 ∉ C`. -/
def IsCone (C : Subsemiring F) : Prop :=
  ∀ x : F, x ^ 2 ∈ C

/-- A cone is *proper* iff `−1 ∉ C`. A proper `IsCone` is exactly a
    `Subsemiring.IsPreordering`. -/
def IsProperCone (C : Subsemiring F) : Prop :=
  IsCone C ∧ (-1 : F) ∉ C

/-- Every preordering is a proper cone. -/
lemma IsProperCone.of_isPreordering {P : Subsemiring F} (hP : P.IsPreordering) :
    IsProperCone P :=
  ⟨fun x => hP.mem_of_isSquare ⟨x, sq x⟩, hP.neg_one_notMem⟩

/-- A proper cone is a preordering. -/
lemma IsProperCone.isPreordering {C : Subsemiring F} (hC : IsProperCone C) :
    C.IsPreordering where
  mem_of_isSquare := by
    rintro _ ⟨y, rfl⟩
    have := hC.1 y
    rwa [sq] at this
  neg_one_notMem := hC.2

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- **BPR Remark.** The positive cone `{x ∈ F | x ≥ 0}` of an ordered field
    is a cone. This is `Subsemiring.nonneg` in Mathlib. -/
lemma isCone_nonneg : IsCone (Subsemiring.nonneg F) :=
  fun x => by simp [Subsemiring.mem_nonneg]; positivity

/-- The positive cone of an ordered field is proper. -/
lemma isProperCone_nonneg : IsProperCone (Subsemiring.nonneg F) :=
  ⟨isCone_nonneg, by simp [Subsemiring.mem_nonneg]⟩

end Azurite.BPR
