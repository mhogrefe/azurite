/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.ShortlexVecs

namespace Azurite

open ExhaustiveGenerator

/-! ### Guards

The 20-value `Bool` table is Malachite's `shortlex_vecs` doctest verbatim
(`vecs/exhaustive.rs`). `Ordering` (card `3`) crosses a non-power-of-two radix
through length `2`; `UInt8` spot-checks a large radix deep into the length-`2`
block (position `257 + j` holds the `j`-th length-`2` vec `[j / 256, j % 256]`). -/

-- The Malachite doctest, verbatim: lengths `0, 1, 2, 3` complete (1+2+4+8 =
-- 15 values), then the first 5 length-`4` vecs.
#guard (firstN (ShortlexVec Bool) 20).map (·.val)
  = [[],
     [false], [true],
     [false, false], [false, true], [true, false], [true, true],
     [false, false, false], [false, false, true], [false, true, false], [false, true, true],
     [true, false, false], [true, false, true], [true, true, false], [true, true, true],
     [false, false, false, false], [false, false, false, true], [false, false, true, false],
     [false, false, true, true], [false, true, false, false]]

-- The generator is infinite: no `none`s in any prefix.
#guard (firstN (ShortlexVec Bool) 40).length == 40

-- `Ordering` (card 3): lengths `0, 1, 2` complete (1 + 3 + 9 = 13 values).
#guard (firstN (ShortlexVec Ordering) 13).map (·.val)
  = [[],
     [.lt], [.eq], [.gt],
     [.lt, .lt], [.lt, .eq], [.lt, .gt], [.eq, .lt], [.eq, .eq], [.eq, .gt],
     [.gt, .lt], [.gt, .eq], [.gt, .gt]]

-- `UInt8` (card `2^8`): the singletons occupy positions `1..256`; the
-- length-`2` block starts at `257`, in lex order with the head slowest.
#guard (gen (T := ShortlexVec UInt8) 0).map (·.val.map (·.toNat)) == some []
#guard (gen (T := ShortlexVec UInt8) 256).map (·.val.map (·.toNat)) == some [255]
#guard (gen (T := ShortlexVec UInt8) 257).map (·.val.map (·.toNat)) == some [0, 0]
#guard (gen (T := ShortlexVec UInt8) 300).map (·.val.map (·.toNat)) == some [0, 43]
#guard (gen (T := ShortlexVec UInt8) (257 + 5 * 256 + 7)).map (·.val.map (·.toNat))
  == some [5, 7]

-- The explicit builder produces the identical order as the instance.
#guard (@firstN _
    (shortlexVecs boolsGen FiniteGenerator.card_pos
      FiniteGenerator.gen_none FiniteGenerator.gen_some)
    7).map (·.val)
  = [[], [false], [true], [false, false], [false, true], [true, false], [true, true]]

-- Composite: an infinite-first lex pair with `ShortlexVec Bool` as the SLOW
-- coordinate and a finite second component — exercising the `Contiguous`
-- instance in composition.
#guard (firstN (LexPair (ShortlexVec Bool) Bool) 6).map (fun p => (p.fst.val, p.snd))
  = [([], false), ([], true),
     ([false], false), ([false], true),
     ([true], false), ([true], true)]

end Azurite
