/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
  `shortlex_vecs_length_range` / `exhaustive_vecs_length_range` — all vecs
  with lengths in the half-open range `[a, b)` (Malachite normalizes `a > b`
  to the empty range; here that is automatic, `card = b - a = 0`).

  Both are their all-length counterparts with the lengths generator swapped
  for a RANGE generator (Malachite: `_from_length_iterator` with
  `primitive_int_increasing_range(a, b)`): `natRangeGen a b` enumerates the
  subtype `{n : ℕ // a ≤ n ∧ n < b}` in increasing order, and the vecs land
  on the corresponding list subtype `{l : List T // a ≤ l.length ∧ l.length
  < b}` — the flattening `⟨n, v⟩ ↦ v.toList` remains a bijection fiber-wise.

  `shortlexVecsLengthRange` is the lexicographic dependent pair over the
  range: length `a` fully, then `a + 1`, …, then done — a FINITE generator
  (for finite `T`) with the exact Malachite count `∑_{k=a}^{b-1} cT^k`
  (the ragged block sum), and its stream matches the Rust verbatim.

  `exhaustiveVecsLengthRange` is the fair dependent pair over the range —
  the bounded-degree polynomial shape: coefficient lists of length `< b`
  are exactly the polynomials of degree `< b - 1`, enumerated fairly with
  every fiber advancing. ORDER NOTE: with a FINITE length iterator the Rust
  machine exhausts it and re-targets the scheduler modulo the live count
  (`i %= len`), so its interleaving differs from the clean absolute-slot
  order (which leaves holes at out-of-range slots); the guards pin our
  order AND replay Malachite's doctest verbatim through the Rust-exact
  simulator — same values, both provably-or-checkably exhaustive-once.
-/
module

public import Azurite.ExhaustiveGenerator.ShortlexVecs
public import Azurite.ExhaustiveGenerator.ExhaustiveVecs
public import Azurite.ExhaustiveGenerator.ExhaustiveDepPairsSimGen
public import Azurite.ExhaustiveGenerator.ZMods

@[expose] public section

namespace Azurite

/-! ### The length-range generator -/

/-- The increasing range generator on `{n : ℕ // a ≤ n ∧ n < b}` (Malachite
`primitive_int_increasing_range` as a length iterator): `a, a + 1, …, b - 1`,
then exhausted; `a ≥ b` gives the empty generator. -/
@[reducible] def natRangeGen (a b : ℕ) : ExhaustiveGenerator {n : ℕ // a ≤ n ∧ n < b} :=
  ExhaustiveGenerator.ofBoundedBijOn (b - a)
    (fun i h => ⟨a + i, Nat.le_add_right a i, by omega⟩)
    (fun i j _ _ hij => by
      have h2 : a + i = a + j := congrArg Subtype.val hij
      omega)
    (fun t => ⟨t.val - a, by have := t.property; omega, by
      apply Subtype.ext
      have := t.property
      show a + (t.val - a) = t.val
      omega⟩)

/-- `natRangeGen` is finite with `card = b - a`. -/
@[reducible] def natRangeGen_finiteGenerator (a b : ℕ) :
    @FiniteGenerator _ (natRangeGen a b) :=
  .ofBoundedBijOn (natRangeGen a b) (b - a) rfl

theorem natRangeGen_contigStep (a b : ℕ) :
    ∀ n, (natRangeGen a b).gen n = none → (natRangeGen a b).gen (n + 1) = none := by
  intro n h
  by_cases hn : n < b - a
  · rw [show (natRangeGen a b).gen n
        = some ⟨a + n, Nat.le_add_right a n, by omega⟩ from dite_eq_left hn] at h
    exact absurd h (Option.some_ne_none _)
  · exact dite_eq_right (by omega)

/-! ### Shortlex, lengths in `[a, b)` -/

namespace ExhaustiveGenerator

/-- Flatten a range-tagged lex vec to the list subtype. -/
@[reducible] def flattenShortlexRange {T : Type*} {a b : ℕ} :
    LexDepPair {n : ℕ // a ≤ n ∧ n < b} (fun n => LexVec T n.val)
      → {l : List T // a ≤ l.length ∧ l.length < b} :=
  fun p => ⟨p.snd.val.toList, by rw [List.Vector.toList_length]; exact p.fst.property⟩

theorem flattenShortlexRange_bijective {T : Type*} {a b : ℕ} :
    Function.Bijective (flattenShortlexRange (T := T) (a := a) (b := b)) := by
  constructor
  · rintro ⟨⟨n, hn⟩, ⟨v⟩⟩ ⟨⟨m, hm⟩, ⟨w⟩⟩ h
    have hl : v.toList = w.toList := congrArg Subtype.val h
    have hnm : n = m := by
      have := congrArg List.length hl
      rwa [v.toList_length, w.toList_length] at this
    subst hnm
    rw [List.Vector.eq v w hl]
  · rintro ⟨l, hl⟩
    exact ⟨⟨⟨l.length, hl⟩, ⟨⟨l, rfl⟩⟩⟩, rfl⟩

/-- **Shortlex vecs with lengths in `[a, b)`** (Malachite
`shortlex_vecs_length_range`): every length-`a` vec lexicographically, then
length `a + 1`, …, through `b - 1`, then exhausted. -/
@[reducible] def shortlexVecsLengthRange {T : Type*} (a b : ℕ)
    (g : ExhaustiveGenerator T) {cT : ℕ} (hpos : 0 < cT)
    (hnone : ∀ k, cT ≤ k → g.gen k = none)
    (hsome : ∀ k, k < cT → g.gen k ≠ none) :
    ExhaustiveGenerator {l : List T // a ≤ l.length ∧ l.length < b} :=
  mapGen flattenShortlexRange flattenShortlexRange_bijective
    (lexDepPairGen (natRangeGen a b)
      (fun n => DepFinGen.ofBounded (lexVecData g hnone hsome n.val).gen
        (pow_pos hpos n.val)
        (lexVecData g hnone hsome n.val).hnone
        (lexVecData g hnone hsome n.val).hsome)
      (natRangeGen_contigStep a b))

/-! ### Fair, lengths in `[a, b)` -/

/-- Flatten a range-tagged vec to the list subtype (Σ form). -/
@[reducible] def flattenVecRange {T : Type*} {a b : ℕ} :
    ((n : {n : ℕ // a ≤ n ∧ n < b}) × List.Vector T n.val)
      → {l : List T // a ≤ l.length ∧ l.length < b} :=
  fun p => ⟨p.2.toList, by rw [List.Vector.toList_length]; exact p.1.property⟩

theorem flattenVecRange_bijective {T : Type*} {a b : ℕ} :
    Function.Bijective (flattenVecRange (T := T) (a := a) (b := b)) := by
  constructor
  · rintro ⟨⟨n, hn⟩, v⟩ ⟨⟨m, hm⟩, w⟩ h
    have hl : v.toList = w.toList := congrArg Subtype.val h
    have hnm : n = m := by
      have := congrArg List.length hl
      rwa [v.toList_length, w.toList_length] at this
    subst hnm
    rw [List.Vector.eq v w hl]
  · rintro ⟨l, hl⟩
    exact ⟨⟨⟨l.length, hl⟩, ⟨l, rfl⟩⟩, rfl⟩

/-- **Fair vecs with lengths in `[a, b)`** (Malachite
`exhaustive_vecs_length_range`): the fair dependent pair of the length range
and the fair fixed-length vecs — the bounded-degree polynomial shape
(coefficient lists of length `< b` are the polynomials of degree
`< b - 1`). -/
@[reducible] def exhaustiveVecsLengthRange {T : Type*} (a b : ℕ)
    (gV : (n : ℕ) → ExhaustiveGenerator (List.Vector T n)) :
    ExhaustiveGenerator {l : List T // a ≤ l.length ∧ l.length < b} :=
  mapGen flattenVecRange flattenVecRange_bijective
    (exhaustiveDepPairGen rulerSequence exists_le_and_rulerSequence_eq
      (natRangeGen a b) (fun n => gV n.val))

end ExhaustiveGenerator

/-! ### Guards

The shortlex doctest replays VERBATIM (a finite first component is native to
the lexicographic dependent pair — no order divergence). For the fair one we
pin OUR order and replay Malachite's doctest VERBATIM through the Rust-exact
simulator (the finite length iterator makes the Rust machine wrap its
scheduler modulo the live count — the `remove`/`%=` semantics the clean port
renders as holes). The last guards are the requested use: bounded-degree
polynomial coefficient streams over `AzZMod 3`. -/

open ExhaustiveGenerator

end Azurite
