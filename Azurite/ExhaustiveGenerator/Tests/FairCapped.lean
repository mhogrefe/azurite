/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.FairCapped

namespace Azurite

namespace CompressFast

open ExhaustiveGenerator

end CompressFast

namespace CompressFast

open ExhaustiveGenerator

end CompressFast

open ExhaustiveGenerator

-- THE motivating case: fair pairs over a FINITE type. `exhaustive_pairs` of
-- two `u64` iterators is the Z-order pairs table — instant, with the
-- lex-unreachable `(1, 0)` at index 2 (a lex pair enumeration over `UInt64`
-- would emit `2^64` `(0, _)` pairs first). Power-of-two cards: hole-free, so
-- compression leaves the table IDENTICAL to 4b's.
#guard (firstN (UInt64 × UInt64) 10).map (fun p => (p.1.toNat, p.2.toNat))
  = [(0, 0), (0, 1), (1, 0), (1, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 0), (2, 1)]

-- Mixed infinite × finite: `cap = ![none, some 8]` assigns positions
-- `0, 2, …, 14` to the `UInt8` slot and all others to `AzNat`, which matches
-- the uncapped alternation on positions `< 16` — so the prefix replays the
-- all-infinite Z-order table (hole-free: unchanged from 4b).
#guard (firstN (AzNat × UInt8) 10).map (fun p => (p.1.toNat, p.2.toNat))
  = [(0, 0), (0, 1), (1, 0), (1, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 0), (2, 1)]

-- DEEP mixed check, past the cap (RAW layer): counter bit 16 is where the
-- UNCAPPED assignment would hand the `UInt8` component its (nonexistent) bit
-- 8; the drop-out rotation hands position 16 to `AzNat` as its rank-8 bit
-- instead, so `k = 2^16` decodes to `(2^8, 0)` — the first component absorbs
-- all remaining bits. (`AzNat × UInt8` is hole-free, so the compressed
-- instance agrees here — and the digit-DP instance reaches `2^16` directly,
-- pinned right after.)
#guard ((List.range 4).map fun i =>
    ((fairPairGenCapped naturalsGen uint8Gen inferInstance inferInstance).gen
      (65536 + i)).map (fun p => (p.1.toNat, p.2.toNat)))
  = [some (256, 0), some (256, 1), some (257, 0), some (257, 1)]
#guard (gen (T := AzNat × UInt8) 65536).map (fun p => (p.1.toNat, p.2.toNat))
  = some (256, 0)

-- Non-power-of-two: `Ordering` (card 3) is a 2-bit slot with one hole
-- pattern (`3`). `cap = ![some 2, none]`: the `Ordering` index reads counter
-- bits `{1, 3}`, `AzNat` reads `{0, 2, 4, 5, …}`. RAW hand table (`d0` =
-- Ordering index, holes where `d0 = 3 ≥ card`):
--   k : 0  1  2  3  4  5  6  7  8  9  10 11 12 13 14 15
--   d0: 0  0  1  1  0  0  1  1  2  2  3  3  2  2  3  3
--   d1: 0  1  0  1  2  3  2  3  0  1  -  -  2  3  -  -
-- The raw holes at `k = 10, 11` are pinned on the builder…
#guard ((fairPairGenCapped orderingsIncreasingGen naturalsGen
  inferInstance inferInstance).gen 10).isNone
-- …and the INSTANCE is the compressed table: DENSE positions, `firstN 12`
-- now yields 12 values (raw `k = 0, …, 9, 12, 13`), with the former raw
-- position-12/13 values `(gt, 2)`/`(gt, 3)` at compressed positions 10/11.
#guard (firstN (Ordering × AzNat) 12).map (fun p => (p.1, p.2.toNat))
  = [(.lt, 0), (.lt, 1), (.eq, 0), (.eq, 1), (.lt, 2), (.lt, 3), (.eq, 2), (.eq, 3),
     (.gt, 0), (.gt, 1), (.gt, 2), (.gt, 3)]
#guard (gen (T := Ordering × AzNat) 10).map (fun p => (p.1, p.2.toNat)) = some (.gt, 2)
#guard (gen (T := Ordering × AzNat) 13).map (fun p => (p.1, p.2.toNat)) = some (.lt, 5)

-- All-capped non-power-of-two: `Ordering × Ordering` has 9 values, raw on 4
-- counter bits (`Valid k ↔ k < 16`, values at `k = 0, 1, 2, 3, 4, 6, 8, 9,
-- 12`, holes elsewhere — pinned on the builder), compressed CONTIGUOUSLY
-- onto positions `0, …, 8` with the `FiniteGenerator` card exactly 9.
#guard ((fairPairGenCapped orderingsIncreasingGen orderingsIncreasingGen
  inferInstance inferInstance).gen 5).isNone   -- raw hole: snd index = 3
#guard firstN (Ordering × Ordering) 20
  = [(.lt, .lt), (.lt, .eq), (.eq, .lt), (.eq, .eq), (.lt, .gt), (.eq, .gt),
     (.gt, .lt), (.gt, .eq), (.gt, .gt)]
#guard (firstN (Ordering × Ordering) 20).length == 9
#guard (gen (T := Ordering × Ordering) 5) = some (.eq, .gt)  -- was a raw hole
#guard (gen (T := Ordering × Ordering) 8).isSome
#guard (gen (T := Ordering × Ordering) 9).isNone   -- contiguous cutoff at card 9
#guard (gen (T := Ordering × Ordering) 16).isNone
#guard FiniteGenerator.card (T := Ordering × Ordering) == 9

-- Power-of-two card is HOLE-FREE: `Bool` (card 2 = 2^1) fills its 1-bit slot
-- exactly. `cap = ![some 1, none]`: `Bool` owns position 1, `AzNat` the rest.
-- Compression is the identity here — both guards identical to 4b's.
#guard (firstN (Bool × AzNat) 10).map (fun p => (p.1, p.2.toNat))
  = [(false, 0), (false, 1), (true, 0), (true, 1), (false, 2), (false, 3), (true, 2),
     (true, 3), (false, 4), (false, 5)]
#guard (List.range 64).all fun k => (gen (T := Bool × AzNat) k).isSome

-- Card-1 component (`List.Vector AzNat 0`, via the length-0 capped
-- `FiniteGenerator`): a degenerate 0-bit slot (`(1 - 1).size = 0`) that owns
-- NO counter positions — the pair enumerates its partner unchanged, hole-free.
#guard (firstN (List.Vector AzNat 0 × AzNat) 5).map (fun p => (p.1.toList.length, p.2.toNat))
  = [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)]
#guard (List.range 32).all fun k => (gen (T := List.Vector AzNat 0 × AzNat) k).isSome

-- Mixed FLAT triple (the priority check made visible: positions `0, …, 23`
-- rotate all three slots, so the prefix replays the all-infinite 20-term flat
-- triple table — a pair-of-pair nesting would swap indices 2/4 and 8/16).
#guard (firstN (AzNat × UInt8 × AzNat) 20).map
    (fun t => (t.1.toNat, t.2.1.toNat, t.2.2.toNat))
  = [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1),
     (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (1, 0, 2), (1, 0, 3), (1, 1, 2), (1, 1, 3),
     (0, 2, 0), (0, 2, 1), (0, 3, 0), (0, 3, 1)]

-- DEEP triple check (RAW layer): the `UInt8` slot's 8 bits exhaust at counter
-- position 22; from position 24 on, rounds emit only slots 2 and 0 — so bit
-- 24 is the THIRD component's rank-8 bit and bit 25 the FIRST's.
#guard ((fairTripleGenCapped naturalsGen uint8Gen naturalsGen
    inferInstance inferInstance inferInstance).gen (2 ^ 24)).map
    (fun t => (t.1.toNat, t.2.1.toNat, t.2.2.toNat)) = some (0, 0, 256)
#guard ((fairTripleGenCapped naturalsGen uint8Gen naturalsGen
    inferInstance inferInstance inferInstance).gen (2 ^ 25)).map
    (fun t => (t.1.toNat, t.2.1.toNat, t.2.2.toNat)) = some (256, 0, 0)

-- Mixed FLAT quadruple: binary counting with one bit per component.
#guard (firstN (AzNat × AzNat × UInt8 × AzNat) 16).map
    (fun t => (t.1.toNat, t.2.1.toNat, t.2.2.1.toNat, t.2.2.2.toNat))
  = [(0, 0, 0, 0), (0, 0, 0, 1), (0, 0, 1, 0), (0, 0, 1, 1),
     (0, 1, 0, 0), (0, 1, 0, 1), (0, 1, 1, 0), (0, 1, 1, 1),
     (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1),
     (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)]

-- The CLOSED 5-tuple gap, valued: the finite tail pair `UInt8 × Ordering` is
-- slot 3 of the flat quadruple (a capped 10-bit slot, card 768). Position 0
-- is the tail pair's counter bit 0 (its `Ordering` coordinate), position 1
-- the third `AzNat`'s bit 0.
#guard (firstN (AzNat × AzNat × AzNat × UInt8 × Ordering) 4).map
    (fun t => (t.1.toNat, t.2.1.toNat, t.2.2.1.toNat, t.2.2.2.1.toNat, t.2.2.2.2))
  = [(0, 0, 0, 0, .lt), (0, 0, 0, 0, .eq), (0, 0, 1, 0, .lt), (0, 0, 1, 0, .eq)]

-- Capped vecs. Power-of-two component: hole-free, replays the Z-order pairs
-- table (identical to 4b's).
#guard (firstN (List.Vector UInt8 2) 10).map (fun v => v.toList.map (·.toNat))
  = [[0, 0], [0, 1], [1, 0], [1, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 0], [2, 1]]

-- Non-power-of-two component: `List.Vector Ordering 2` is the `Ordering ×
-- Ordering` table as lists — 9 values, now contiguous, card exactly 9. The
-- raw hole at counter 5 (coordinate 1 index = 3) stays pinned on the builder;
-- the compressed position 5 holds the sixth value.
#guard ((fairVecGenCapped orderingsIncreasingGen inferInstance 1).gen 5).isNone
#guard (firstN (List.Vector Ordering 2) 20).map (·.toList)
  = [[.lt, .lt], [.lt, .eq], [.eq, .lt], [.eq, .eq], [.lt, .gt], [.eq, .gt],
     [.gt, .lt], [.gt, .eq], [.gt, .gt]]
#guard (firstN (List.Vector Ordering 2) 20).length == 9
#guard (gen (T := List.Vector Ordering 2) 5).map (·.toList) = some [.eq, .gt]
#guard (gen (T := List.Vector Ordering 2) 8).isSome
#guard (gen (T := List.Vector Ordering 2) 9).isNone  -- contiguous cutoff at card 9
#guard FiniteGenerator.card (T := List.Vector Ordering 2) == 9

-- Length 1 (a single 2-bit slot — raw hole at counter 3 compressed away, so
-- the cutoff is now at the card, 3) and length 0 (the singleton empty vec
-- through the capped zero case).
#guard (firstN (List.Vector Ordering 1) 10).map (·.toList) = [[.lt], [.eq], [.gt]]
#guard (gen (T := List.Vector Ordering 1) 3).isNone
#guard FiniteGenerator.card (T := List.Vector Ordering 1) == 3
#guard (firstN (List.Vector UInt8 0) 5).length == 1

namespace CompressFast

open ExhaustiveGenerator

/-! ### Guards

Small cross-checks against the spec `unrank` and `rankSpec`, then the SCALE
demonstration: a `10^12 + 39`-card component (a 40-bit capped slot) paired
with `Ordering`, fast-unranked at compressed index `10^9` — where the spec
path would scan `1 333 333 333` raw counters, `fastUnrank` answers
instantly, with the expected raw counter verifiable by hand: the `Ordering`
slot reads counter bits `{0, 2}`, so exactly the counters `k ≡ 5, 7 (mod 8)`
are holes (`6` live per `8`-block) at this depth, and
`10^9 = 6 · 166666666 + 4` places the answer at `8 · 166666666 + 4`.
Finally, the DEEP INSTANCE accesses the swap to `compressFast` makes
feasible: compressed positions `~10^6` read through the PUBLIC instances,
where the spec path would scan `~1.3 × 10^6` raw counters per access. -/

-- `countBelow` = `rankSpec` on the raw pair builders (the generator bridge,
-- valued).
#guard (List.range 40).all fun n =>
  countBelow ![some 2, some 2] ![3, 3] n
    == ExhaustiveGenerator.rankSpec
      (fairPairGenCapped orderingsIncreasingGen orderingsIncreasingGen
        inferInstance inferInstance) n
#guard (List.range 40).all fun n =>
  countBelow ![some 2, none] ![3, 0] n
    == ExhaustiveGenerator.rankSpec
      (fairPairGenCapped orderingsIncreasingGen naturalsGen
        inferInstance inferInstance) n

-- `fastUnrank` = spec `unrank`, including past the live count (both junk `0`
-- from index 9 on for the all-finite pair).
#guard (List.range 16).all fun i =>
  fastUnrankPair orderingsIncreasingGen orderingsIncreasingGen inferInstance inferInstance i
    == specUnrankPair orderingsIncreasingGen orderingsIncreasingGen
      inferInstance inferInstance i
#guard (List.range 40).all fun i =>
  fastUnrankPair orderingsIncreasingGen naturalsGen inferInstance inferInstance i
    == specUnrankPair orderingsIncreasingGen naturalsGen inferInstance inferInstance i

-- The demo slot caps at exactly 40 bits.
#guard bigDemoSlot.bits == some 40

-- The TOTAL live count of the `big × Ordering` product, read off instantly
-- at the full `2^42` validity budget: exactly `3 · (10^12 + 39)` — the digit
-- DP's clamp formula hitting the full cards.
#guard countBelow ![some 40, some 2] ![10 ^ 12 + 39, 3] (2 ^ 42) == 3 * (10 ^ 12 + 39)

-- THE SCALE DEMONSTRATION: fast-unrank the `big × Ordering` product at
-- compressed index `10^9`. The spec `unrank` would scan ~`1.33 × 10^9` raw
-- counters; `fastUnrank` binary-searches `countBelow` and answers instantly.
#guard fastUnrankPair bigDemoGen orderingsIncreasingGen bigDemoSlot inferInstance (10 ^ 9)
  == 1333333332

-- Round-trip: the found counter ranks back to exactly `10^9`…
#guard countBelow ![some 40, some 2] ![10 ^ 12 + 39, 3] 1333333332 == 10 ^ 9

-- …is live for the liveness predicate…
#guard decide (Live ![some 40, some 2] ![10 ^ 12 + 39, 3] 1333333332)

-- …and the raw pair builder produces a value there — with the expected
-- `Ordering` coordinate: counter bits `{0, 2}` of `1333333332 ≡ 4 (mod 8)`
-- decode the `Ordering` index `2 = .gt`.
#guard ((fairPairGenCapped bigDemoGen orderingsIncreasingGen bigDemoSlot inferInstance).gen
  1333333332).map Prod.snd == some Ordering.gt

-- The big non-power-of-two demo, END TO END: a single deep `firstN`-free
-- access through the compressed generator at index `10^9` — the value at the
-- raw counter found above (`Fin` index `bit 1 + (k >> 4) · 4 = 333333332`,
-- `Ordering` index `2 = .gt`).
#guard (bigDemoCompressedGen.gen (10 ^ 9)).map (fun p => (p.1.val, p.2))
  == some (333333332, Ordering.gt)

-- The mixed regime at depth: `Ordering × AzNat` (holes at counter bits
-- `{1, 3}` both set — 12 live per 16-block), fast-unranked at `10^9 + 5 =
-- 12 · 83333333 + 9`: the 9th live offset of block `16 · 83333333` is 9.
#guard fastUnrankPair orderingsIncreasingGen naturalsGen inferInstance inferInstance
  (10 ^ 9 + 5) == 1333333337
#guard countBelow ![some 2, none] ![3, 0] 1333333337 == 10 ^ 9 + 5

end CompressFast

-- THE DEEP INSTANCE ACCESSES (new with the `compressFast` swap): compressed
-- position `10^6` read directly through the PUBLIC instances. For the pair,
-- `10^6 = 12 · 83333 + 4` lands on raw counter `16 · 83333 + 4 = 1333332`
-- (12 live per 16-block, holes at counter bits `{1, 3}` both set), whose
-- `Ordering` bits `{1, 3}` are clear (`.lt`) and whose `AzNat` index is
-- `bit 0 + bit 2 · 2 + (k >> 4) · 4 = 333334`.
#guard (gen (T := Ordering × AzNat) (10 ^ 6)).map (fun p => (p.1, p.2.toNat))
  = some (.lt, 333334)

end Azurite
