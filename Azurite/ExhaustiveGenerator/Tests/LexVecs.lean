/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.LexVecs

namespace Azurite

open ExhaustiveGenerator

open ExhaustiveGenerator

-- Length 2 over `Bool`: `2 ^ 2 = 4` vecs in lex order; caps at 4.
#guard (firstN (LexVec Bool 2) 10).map (fun v => v.val.toList)
  = [[false, false], [false, true], [true, false], [true, true]]
#guard (firstN (LexVec Bool 2) 10).length == 4

-- Length 3 over `Bool`: `2 ^ 3 = 8` vecs in lex order; caps at 8.
#guard (firstN (LexVec Bool 3) 20).map (fun v => v.val.toList)
  = [[false, false, false], [false, false, true], [false, true, false], [false, true, true],
     [true, false, false], [true, false, true], [true, true, false], [true, true, true]]
#guard (firstN (LexVec Bool 3) 20).length == 8

-- Length 0: the single empty vec.
#guard (firstN (LexVec Bool 0) 10).map (fun v => v.val.toList) = [[]]
#guard (firstN (LexVec Bool 0) 10).length == 1

-- Length 1: the `T` values.
#guard (firstN (LexVec Bool 1) 10).map (fun v => v.val.toList) = [[false], [true]]
#guard (firstN (LexVec Bool 1) 10).length == 2

-- Length 2 over the 3-element `Ordering`: `3 ^ 2 = 9` vecs in lex order; caps at 9.
#guard (firstN (LexVec Ordering 2) 20).map (fun v => v.val.toList)
  = [[.lt, .lt], [.lt, .eq], [.lt, .gt], [.eq, .lt], [.eq, .eq], [.eq, .gt],
     [.gt, .lt], [.gt, .eq], [.gt, .gt]]
#guard (firstN (LexVec Ordering 2) 20).length == 9

-- The explicit builder produces the identical order as the instance.
#guard (@firstN _
    (lexVecsFixedLength 2 boolsGen FiniteGenerator.gen_none FiniteGenerator.gen_some) 10).map
    (fun v => v.val.toList)
  = [[false, false], [false, true], [true, false], [true, true]]

-- A previously-poisoned component type (`UInt8`'s old `Fintype` was
-- noncomputable): length-2 vecs over `UInt8`, radix `2^8` per position.
#guard (firstN (LexVec UInt8 2) 10).map (fun v => v.val.toList.map (·.toNat))
  = [[0, 0], [0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [0, 6], [0, 7], [0, 8], [0, 9]]

-- Composite of composites: an infinite-first pair whose finite component is
-- itself a composite (`LexVec Bool 2`, card `4`).
#guard (firstN (LexPair AzNat (LexVec Bool 2)) 5).map
    (fun p => (p.fst.toNat, p.snd.val.toList))
  = [(0, [false, false]), (0, [false, true]), (0, [true, false]), (0, [true, true]),
     (1, [false, false])]

end Azurite
