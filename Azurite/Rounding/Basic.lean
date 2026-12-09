/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Order.Bounds.Basic
public import Azurite.Rounding.Mode

@[expose] public section

/-!
# Rounding Targets

A `RoundingTarget` is a subset `S` of the extended reals `EReal` to which every real
number can be rounded up and rounded down, together with a tiebreaking rule used when
rounding-to-nearest is ambiguous.

The defining condition is an order-closedness property: each "slice" of `S` by a real
`x` must attain its extremum. This is neither too sparse nor too dense:

* `ℤ` (in `EReal`) works — discrete, with enough gap that `⌊x⌋` and `⌈x⌉` are visibly
  realised.
* `ℝ` (in `EReal`) works trivially — every real rounds to itself.
* `ℕ` fails in the `≤` direction for negative `x` (no nat is `≤ -1`); adjoining `-∞`
  repairs it.
* `ℚ` fails in *both* directions at any irrational `x` (e.g. `√2`): density of `ℚ`
  yields a strictly larger rational below `√2`, so no maximum exists. Density without
  order-closedness is not enough.

## Ties and neighboring pairs

Round-to-nearest is ambiguous only when `x` lies exactly halfway between its floor `F` and its
ceiling `C`, with `F < C`.  Then `F` and `C` are real and *neighbors*: no element of `S` lies
strictly between them.  So the tiebreak is a function on the **neighboring pairs** of `S`,
`NeighborPairs S`: the pairs `(a, b)` of reals in `S` with `a < b` and nothing of `S` strictly
in between.  `tiebreak p = false` selects the first element of `p`, `true` the second.  (The
components are reals, so `±∞` never appear in a neighboring pair.)  When `x ∈ S` the floor and
ceiling coincide and no choice is needed.

A rounding target is required to contain a real number: otherwise `S ⊆ {−∞, +∞}`, every real
lies halfway between `−∞` and `+∞`, and round-to-nearest would need a rule for that pair too.

## Main definitions

- `Azurite.NeighborPairs S` — the neighboring pairs of `S`.
- `Azurite.RoundingTarget S` — a typeclass on `S : Set EReal` carrying:
  * `existsReal`:       `S` contains a real number.
  * `existsLeastGE`:    for every real `x`, the set of `s ∈ S` with `x ≤ s` has a minimum.
  * `existsGreatestLE`: for every real `x`, the set of `s ∈ S` with `s ≤ x` has a maximum.
  * `tiebreak`:         `NeighborPairs S → Bool`, which of the two neighbors to pick on a tie.
- `RoundingTarget.tieChoice S F C` — the choice between the floor and the ceiling on a tie:
  by `tiebreak` when they are neighbors, the common value otherwise.
-/

namespace Azurite

/-- The **neighboring pairs** of `S`: pairs `(a, b)` of reals in `S` with `a < b` and no element
of `S` strictly between them.  The components are reals, so `±∞` never appear. -/
def NeighborPairs (S : Set EReal) : Set (ℝ × ℝ) :=
  {p | ((p.1 : ℝ) : EReal) ∈ S ∧ ((p.2 : ℝ) : EReal) ∈ S ∧ p.1 < p.2 ∧
    ∀ z ∈ S, ¬ (((p.1 : ℝ) : EReal) < z ∧ z < ((p.2 : ℝ) : EReal))}

/-- A **rounding target** is a subset `S ⊆ EReal` containing a real number, to which every real
number can be rounded up and rounded down, together with a tiebreaking rule for
round-to-nearest.

The two existence conditions are stated as `IsLeast` / `IsGreatest` claims on the
intersections of `S` with `[x, ∞]` and `[-∞, x]`.  The tiebreaker is defined only on the
neighboring pairs of `S`, the only pairs that can tie. -/
class RoundingTarget (S : Set EReal) where
  /-- `S` contains a real number. -/
  existsReal : ∃ r : ℝ, ((r : ℝ) : EReal) ∈ S
  /-- For every real `x`, the set `{s ∈ S | x ≤ s}` has a minimum (the round-up target). -/
  existsLeastGE : ∀ x : ℝ, ∃ m : EReal, IsLeast {s | s ∈ S ∧ (x : EReal) ≤ s} m
  /-- For every real `x`, the set `{s ∈ S | s ≤ x}` has a maximum (the round-down target). -/
  existsGreatestLE : ∀ x : ℝ, ∃ M : EReal, IsGreatest {s | s ∈ S ∧ s ≤ (x : EReal)} M
  /-- Tiebreaker for round-to-nearest on a neighboring pair: `false` selects the first element,
  `true` the second. -/
  tiebreak : NeighborPairs S → Bool

namespace RoundingTarget

variable (S : Set EReal) [RoundingTarget S]

/-- The **floor** of `x : ℝ` in `S`: the greatest element of `S` with `s ≤ x`.
Exists by `RoundingTarget.existsGreatestLE`. -/
noncomputable def roundFloor (x : ℝ) : ↥S :=
  let e := existsGreatestLE (S := S) x
  ⟨e.choose, e.choose_spec.1.1⟩

/-- The **ceiling** of `x : ℝ` in `S`: the least element of `S` with `x ≤ s`.
Exists by `RoundingTarget.existsLeastGE`. -/
noncomputable def roundCeiling (x : ℝ) : ↥S :=
  let e := existsLeastGE (S := S) x
  ⟨e.choose, e.choose_spec.1.1⟩

open Classical in
/-- The choice between `F` and `C` on a tie: if they are (the coercions of) a neighboring pair
`p`, the one selected by `tiebreak p`; otherwise `F` (on a tie this happens only when
`F = C`). -/
noncomputable def tieChoice (F C : ↥S) : ↥S :=
  if h : ∃ p : NeighborPairs S, ((p.val.1 : ℝ) : EReal) = F.val ∧ ((p.val.2 : ℝ) : EReal) = C.val
  then (if tiebreak h.choose then C else F)
  else F

open Classical in
/-- Round `x : ℝ` to an element of `S` using the given rounding `mode`.

* `Floor`   — `roundFloor S x`.
* `Ceiling` — `roundCeiling S x`.
* `Down`    — toward `0`: floor when `0 ≤ x`, ceiling otherwise.
* `Up`      — away from `0`: ceiling when `0 ≤ x`, floor otherwise.
* `Nearest` — whichever of floor/ceiling is closer to `x` in `EReal`; on ties
  `tieChoice` (by `tiebreak` on the neighboring pair, or the common value when `x ∈ S`). -/
noncomputable def round (mode : RoundingMode) (x : ℝ) : ↥S :=
  match mode with
  | .Floor   => roundFloor S x
  | .Ceiling => roundCeiling S x
  | .Down    => if 0 ≤ x then roundFloor S x else roundCeiling S x
  | .Up      => if 0 ≤ x then roundCeiling S x else roundFloor S x
  | .Nearest =>
      let F := roundFloor S x
      let C := roundCeiling S x
      let dF : EReal := (x : EReal) - F.val
      let dC : EReal := C.val - (x : EReal)
      match compare dF dC with
      | .lt => F
      | .gt => C
      | .eq => tieChoice S F C

/-- The floor satisfies the defining `IsGreatest` property. -/
lemma isGreatest_roundFloor (x : ℝ) :
    IsGreatest {s | s ∈ S ∧ s ≤ (x : EReal)} (roundFloor S x).val :=
  (existsGreatestLE (S := S) x).choose_spec

/-- The ceiling satisfies the defining `IsLeast` property. -/
lemma isLeast_roundCeiling (x : ℝ) :
    IsLeast {s | s ∈ S ∧ (x : EReal) ≤ s} (roundCeiling S x).val :=
  (existsLeastGE (S := S) x).choose_spec

/-- If `x` itself lies in `S`, the floor of `x` is `x`. -/
lemma val_roundFloor_of_mem {x : ℝ} (hx : ((x : ℝ) : EReal) ∈ S) :
    (roundFloor S x).val = ((x : ℝ) : EReal) := by
  apply (isGreatest_roundFloor S x).unique
  exact ⟨⟨hx, le_refl _⟩, fun _ ⟨_, hsle⟩ => hsle⟩

/-- If `x` itself lies in `S`, the ceiling of `x` is `x`. -/
lemma val_roundCeiling_of_mem {x : ℝ} (hx : ((x : ℝ) : EReal) ∈ S) :
    (roundCeiling S x).val = ((x : ℝ) : EReal) := by
  apply (isLeast_roundCeiling S x).unique
  exact ⟨⟨hx, le_refl _⟩, fun _ ⟨_, hxle⟩ => hxle⟩

/-! ### `tieChoice` and neighboring pairs -/

/-- The tie choice is one of the two candidates. -/
lemma tieChoice_mem (F C : ↥S) : tieChoice S F C = F ∨ tieChoice S F C = C := by
  unfold tieChoice
  split
  · split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

omit [RoundingTarget S] in
/-- The elements of a neighboring pair are distinct. -/
lemma NeighborPairs.lt {p : ℝ × ℝ} (hp : p ∈ NeighborPairs S) : p.1 < p.2 := hp.2.2.1

/-- On a neighboring pair `p` with `F = p.1` and `C = p.2`, the tie choice is by `tiebreak p`. -/
lemma tieChoice_of_neighbor (F C : ↥S) (p : NeighborPairs S)
    (hF : ((p.val.1 : ℝ) : EReal) = F.val) (hC : ((p.val.2 : ℝ) : EReal) = C.val) :
    tieChoice S F C = if tiebreak p then C else F := by
  unfold tieChoice
  have h : ∃ q : NeighborPairs S, ((q.val.1 : ℝ) : EReal) = F.val ∧
      ((q.val.2 : ℝ) : EReal) = C.val := ⟨p, hF, hC⟩
  rw [dite_eq_left h]
  have hq : h.choose = p := by
    obtain ⟨h1, h2⟩ := h.choose_spec
    apply Subtype.ext
    apply Prod.ext
    · exact EReal.coe_injective (h1.trans hF.symm)
    · exact EReal.coe_injective (h2.trans hC.symm)
  rw [hq]

/-- When `F` and `C` have the same value, the tie choice is `F`. -/
lemma tieChoice_of_val_eq (F C : ↥S) (h : F.val = C.val) : tieChoice S F C = F := by
  unfold tieChoice
  have hn : ¬ ∃ p : NeighborPairs S, ((p.val.1 : ℝ) : EReal) = F.val ∧
      ((p.val.2 : ℝ) : EReal) = C.val := by
    rintro ⟨p, hF, hC⟩
    have hlt := NeighborPairs.lt S p.2
    have : ((p.val.1 : ℝ) : EReal) = ((p.val.2 : ℝ) : EReal) := by rw [hF, hC, h]
    exact absurd (EReal.coe_injective this) hlt.ne
  simp only [hn, ↓reduceDIte]

/-- A real floor and ceiling of `x` with `a < b` form a neighboring pair. -/
lemma mem_neighborPairs_floor_ceil (x : ℝ) {a b : ℝ}
    (hF : (roundFloor S x).val = ((a : ℝ) : EReal))
    (hC : (roundCeiling S x).val = ((b : ℝ) : EReal))
    (hab : a < b) : (a, b) ∈ NeighborPairs S := by
  refine ⟨hF ▸ (roundFloor S x).2, hC ▸ (roundCeiling S x).2, hab, ?_⟩
  rintro z hz ⟨haz, hzb⟩
  rcases le_total z (x : EReal) with hzx | hxz
  · have := (isGreatest_roundFloor S x).2 ⟨hz, hzx⟩
    rw [hF] at this
    exact absurd haz (not_lt.mpr this)
  · have := (isLeast_roundCeiling S x).2 ⟨hz, hxz⟩
    rw [hC] at this
    exact absurd hzb (not_lt.mpr this)

/-- **The tie choice between a real floor and ceiling** `a < b`: by `tiebreak` on `(a, b)`. -/
lemma val_tieChoice_floor_ceil (x : ℝ) {a b : ℝ}
    (hF : (roundFloor S x).val = ((a : ℝ) : EReal))
    (hC : (roundCeiling S x).val = ((b : ℝ) : EReal))
    (hab : a < b) :
    (tieChoice S (roundFloor S x) (roundCeiling S x)).val
      = if tiebreak ⟨(a, b), mem_neighborPairs_floor_ceil S x hF hC hab⟩ then ((b : ℝ) : EReal)
        else ((a : ℝ) : EReal) := by
  rw [tieChoice_of_neighbor S _ _ ⟨(a, b), mem_neighborPairs_floor_ceil S x hF hC hab⟩ hF.symm
    hC.symm]
  split
  · exact hC
  · exact hF

/-- Between the elements `a ≤ x < c` of a neighboring pair, the floor is `a`. -/
lemma val_roundFloor_of_neighbor {a c : ℝ} (hp : (a, c) ∈ NeighborPairs S) {x : ℝ}
    (h1 : a ≤ x) (h2 : x < c) : (roundFloor S x).val = ((a : ℝ) : EReal) := by
  apply (isGreatest_roundFloor S x).unique
  refine ⟨⟨hp.1, by exact_mod_cast h1⟩, ?_⟩
  rintro s ⟨hs, hsx⟩
  by_contra hlt
  push Not at hlt
  exact hp.2.2.2 s hs ⟨hlt, lt_of_le_of_lt hsx (by exact_mod_cast h2)⟩

/-- Between the elements `a < x ≤ c` of a neighboring pair, the ceiling is `c`. -/
lemma val_roundCeiling_of_neighbor {a c : ℝ} (hp : (a, c) ∈ NeighborPairs S) {x : ℝ}
    (h1 : a < x) (h2 : x ≤ c) : (roundCeiling S x).val = ((c : ℝ) : EReal) := by
  apply (isLeast_roundCeiling S x).unique
  refine ⟨⟨hp.2.1, by exact_mod_cast h2⟩, ?_⟩
  rintro s ⟨hs, hxs⟩
  by_contra hlt
  push Not at hlt
  exact hp.2.2.2 s hs ⟨lt_of_lt_of_le (by exact_mod_cast h1) hxs, hlt⟩

/-- **The two kinds of tie.**  If `x` is as far from its floor as from its ceiling, either they
coincide or they are reals `a < b` (the floor and ceiling cannot be `−∞` and `+∞`, since `S`
contains a real). -/
lemma tie_cases (x : ℝ)
    (h : (x : EReal) - (roundFloor S x).val = (roundCeiling S x).val - (x : EReal)) :
    (roundFloor S x).val = (roundCeiling S x).val ∨
      ∃ a b : ℝ, (roundFloor S x).val = ((a : ℝ) : EReal) ∧
        (roundCeiling S x).val = ((b : ℝ) : EReal) ∧ a < b := by
  have hFx : (roundFloor S x).val ≤ (x : EReal) := (isGreatest_roundFloor S x).1.2
  have hxC : (x : EReal) ≤ (roundCeiling S x).val := (isLeast_roundCeiling S x).1.2
  obtain ⟨r, hr⟩ := existsReal (S := S)
  -- the floor is not `−∞` unless the ceiling is not `+∞`
  have hnot : ¬ ((roundFloor S x).val = ⊥ ∧ (roundCeiling S x).val = ⊤) := by
    rintro ⟨hb, ht⟩
    rcases le_total r x with hrx | hxr
    · have := (isGreatest_roundFloor S x).2 ⟨hr, by exact_mod_cast hrx⟩
      rw [hb] at this
      exact absurd this (not_le.mpr (EReal.bot_lt_coe r))
    · have := (isLeast_roundCeiling S x).2 ⟨hr, by exact_mod_cast hxr⟩
      rw [ht] at this
      exact absurd this (not_le.mpr (EReal.coe_lt_top r))
  induction hFv : (roundFloor S x).val using EReal.rec with
  | bot =>
    rw [hFv, EReal.coe_sub_bot] at h
    induction hCv : (roundCeiling S x).val using EReal.rec with
    | bot => rw [hCv] at hxC; exact absurd hxC (not_le.mpr (EReal.bot_lt_coe x))
    | top => exact absurd ⟨hFv, hCv⟩ hnot
    | coe c => rw [hCv, ← EReal.coe_sub] at h; exact absurd h.symm (EReal.coe_ne_top _)
  | top => rw [hFv] at hFx; exact absurd hFx (not_le.mpr (EReal.coe_lt_top x))
  | coe a =>
    rw [hFv, ← EReal.coe_sub] at h
    induction hCv : (roundCeiling S x).val using EReal.rec with
    | bot => rw [hCv] at hxC; exact absurd hxC (not_le.mpr (EReal.bot_lt_coe x))
    | top => rw [hCv, EReal.top_sub_coe] at h; exact absurd h (EReal.coe_ne_top _)
    | coe c =>
      rw [hFv] at hFx
      rw [hCv] at hxC
      have h1 : a ≤ x := by exact_mod_cast hFx
      have h2 : x ≤ c := by exact_mod_cast hxC
      rcases eq_or_lt_of_le (h1.trans h2) with he | hlt
      · exact Or.inl (by rw [he])
      · exact Or.inr ⟨a, c, rfl, rfl, hlt⟩

/-- If `x ∈ S`, then rounding `x` (in any mode) returns `x`. -/
theorem val_round_of_mem (mode : RoundingMode) {x : ℝ} (hx : ((x : ℝ) : EReal) ∈ S) :
    (round S mode x).val = ((x : ℝ) : EReal) := by
  have hF : (roundFloor S x).val = ((x : ℝ) : EReal) := val_roundFloor_of_mem S hx
  have hC : (roundCeiling S x).val = ((x : ℝ) : EReal) := val_roundCeiling_of_mem S hx
  cases mode with
  | Floor => exact hF
  | Ceiling => exact hC
  | Down =>
    show (if 0 ≤ x then roundFloor S x else roundCeiling S x).val = ((x : ℝ) : EReal)
    split_ifs <;> [exact hF; exact hC]
  | Up =>
    show (if 0 ≤ x then roundCeiling S x else roundFloor S x).val = ((x : ℝ) : EReal)
    split_ifs <;> [exact hC; exact hF]
  | Nearest =>
    show (let F := roundFloor S x
          let C := roundCeiling S x
          let dF : EReal := ((x : ℝ) : EReal) - F.val
          let dC : EReal := C.val - ((x : ℝ) : EReal)
          match compare dF dC with
          | .lt => F
          | .gt => C
          | .eq => tieChoice S F C).val = ((x : ℝ) : EReal)
    simp only
    have hd_eq : ((x : ℝ) : EReal) - (roundFloor S x).val =
                 (roundCeiling S x).val - ((x : ℝ) : EReal) := by rw [hF, hC]
    rw [show compare (((x : ℝ) : EReal) - (roundFloor S x).val)
              ((roundCeiling S x).val - ((x : ℝ) : EReal)) = .eq from
            compare_eq_iff_eq.mpr hd_eq]
    rcases tieChoice_mem S (roundFloor S x) (roundCeiling S x) with hT | hT
    · rw [hT]; exact hF
    · rw [hT]; exact hC

end RoundingTarget

end Azurite
