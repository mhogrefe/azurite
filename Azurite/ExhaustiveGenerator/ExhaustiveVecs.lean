/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
  `exhaustive_vecs` — all vecs of every length, fairly (Malachite
  `exhaustive_vecs` / `exhaustive_vecs_from_length_iterator`).

  Malachite's `ExhaustiveVecs` IS `ExhaustiveDependentPairs<u64, Vec<T>,
  RulerSequence, …>` projected to the second coordinate: lengths
  `0, 1, 2, …` as the first component, the FAIR fixed-length vecs of each
  length as the fibers, ruler-scheduled. The port is that composition
  verbatim: `exhaustiveDepPairGen` over `lengthsGen` with fibers the fair
  `List.Vector T n` instances, flattened along the bijection
  `⟨n, v⟩ ↦ v.toList` onto the bare `List T` — which the fair enumeration
  OWNS (shortlex order lives on the `ShortlexVec` newtype).

  **The length-`0` fiber is FINITE** — the single empty vec, then `none` —
  so this is the first composition exercising `exhaustiveDepPairGen`'s
  finite-fiber (hole) case: the ruler scheduler revisits slot `0` at every
  even step, and every visit past the first is a hole (counters
  `2, 4, 6, …` are `none`). For finite `T`, EVERY fiber is finite (`cT ^ n`
  values) and the stream is hole-dense; the fiber instances then come from
  the capped rail. Both rails enter through the single instance gate
  `[∀ n, ExhaustiveGenerator (List.Vector T n)]`.

  FIDELITY: per-fiber subsequences match the Rust stream exactly — both
  pull each length's fair enumeration sequentially, and the guards pin our
  per-length subsequences against the Rust doctest's. The INTERLEAVING
  differs from step `2` on: when the length-`0` iterator exhausts, the Rust
  REMOVES it and every scheduler index shifts down (its third output is
  `[1]`, the shifted slot; ours is a hole, then `[0, 0]`) — the stateful
  re-targeting already documented in `ExhaustiveDepPairs.lean`. Same
  every-vec-exactly-once guarantee, provably (`occurs_exactly_once`) rather
  than dynamically.

  `exhaustiveVecsFromLengthGen` keeps the length generator (and scheduler)
  generic — Malachite's `exhaustive_vecs_from_length_iterator`, restricted
  to honest length GENERATORS (the Rust accepts arbitrary, possibly
  repeating, length iterators and then repeats vecs; an
  `ExhaustiveGenerator ℕ` first component rules that out, and flattening
  stays a bijection for any choice). `exhaustiveVecs` pins Malachite's
  defaults: lengths `0, 1, 2, …`, ruler-scheduled.
-/
module

public import Azurite.ExhaustiveGenerator.ExhaustiveDepPairs
public import Azurite.ExhaustiveGenerator.ShortlexVecs
public import Azurite.ExhaustiveGenerator.FairVecs
public import Azurite.ExhaustiveGenerator.FairCapped

@[expose] public section

namespace Azurite

namespace ExhaustiveGenerator

/-- Flatten a length-tagged vec to its underlying list: the computable
bijection `((n : ℕ) × List.Vector T n) → List T` (a list determines its
length, so dropping the tag loses nothing). -/
@[reducible] def flattenVec {T : Type*} : ((n : ℕ) × List.Vector T n) → List T :=
  fun p => p.2.toList

theorem flattenVec_bijective {T : Type*} :
    Function.Bijective (flattenVec (T := T)) := by
  constructor
  · -- Injective: the list determines the length, then the vec.
    rintro ⟨n, v⟩ ⟨m, w⟩ h
    have hl : v.toList = w.toList := h
    have hnm : n = m := by
      have := congrArg List.length hl
      rwa [v.toList_length, w.toList_length] at this
    subst hnm
    rw [List.Vector.eq v w hl]
  · -- Surjective: a list `l` is the flattening of `⟨l.length, ⟨l⟩⟩`.
    intro l
    exact ⟨⟨l.length, ⟨l, rfl⟩⟩, rfl⟩

/-- **All vecs from a length generator** (Malachite
`exhaustive_vecs_from_length_iterator`): the fair dependent pair of a length
generator and per-length vec generators, flattened onto `List T`. Generic
over the scheduler and the length generator (see the module header). -/
@[reducible] def exhaustiveVecsFromLengthGen {T : Type*}
    (s : ℕ → ℕ) (hs : ∀ i N, ∃ n, N ≤ n ∧ s n = i)
    (gLen : ExhaustiveGenerator ℕ)
    (gV : (n : ℕ) → ExhaustiveGenerator (List.Vector T n)) :
    ExhaustiveGenerator (List T) :=
  mapGen flattenVec flattenVec_bijective
    (exhaustiveDepPairGen s hs gLen gV)

/-- **The fair all-length vec generator** (Malachite `exhaustive_vecs`):
lengths `0, 1, 2, …`, ruler-scheduled, fibers the fair fixed-length vecs. -/
@[reducible] def exhaustiveVecs {T : Type*}
    (gV : (n : ℕ) → ExhaustiveGenerator (List.Vector T n)) :
    ExhaustiveGenerator (List T) :=
  exhaustiveVecsFromLengthGen rulerSequence exists_le_and_rulerSequence_eq
    lengthsGen gV

end ExhaustiveGenerator

open ExhaustiveGenerator

/-- Fair `ExhaustiveGenerator` on the bare `List T` (Malachite
`exhaustive_vecs`): shortest-biased fair enumeration of ALL lists. The fiber
gate resolves through either rail — the infinite-`T` fair vec instance or
the finite-`T` capped one. -/
instance instExhaustiveGeneratorList {T : Type*}
    [gV : ∀ n, ExhaustiveGenerator (List.Vector T n)] :
    ExhaustiveGenerator (List T) :=
  exhaustiveVecs fun n => gV n

end Azurite
