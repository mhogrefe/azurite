/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.ZMods

namespace Azurite

open ExhaustiveGenerator

-- `AzZMod (AzNat.ofNat 7)`: the seven residues in order, then exhausted.
#guard (firstN (AzZMod (AzNat.ofNat 7)) 10).map (·.val.toNat) = [0, 1, 2, 3, 4, 5, 6]
#guard (firstN (AzZMod (AzNat.ofNat 7)) 10).length == 7
#guard FiniteGenerator.card (T := AzZMod (AzNat.ofNat 7)) == 7

-- `AzZModPow2 3`: the eight residues, then exhausted.
#guard (firstN (AzZModPow2 3) 12).map (·.val.toNat) = [0, 1, 2, 3, 4, 5, 6, 7]
#guard FiniteGenerator.card (T := AzZModPow2 3) == 8

-- Capped fair pair with an infinite partner (`AzZMod (AzNat.ofNat 3) × AzNat`): the
-- compressed fair enumeration, mirroring the `Ordering × AzNat` shape.
#guard (firstN (AzZMod (AzNat.ofNat 3) × AzNat) 12).map (fun p => (p.1.val.toNat, p.2.toNat))
  = [(0, 0), (0, 1), (1, 0), (1, 1), (0, 2), (0, 3), (1, 2), (1, 3),
     (2, 0), (2, 1), (2, 2), (2, 3)]

-- Finite × finite pair (`AzZMod (AzNat.ofNat 3) × AzZModPow2 1`): all six pairs, capped.
#guard (firstN (AzZMod (AzNat.ofNat 3) × AzZModPow2 1) 10).map
    (fun p => (p.1.val.toNat, p.2.val.toNat))
  = [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)]
#guard (firstN (AzZMod (AzNat.ofNat 3) × AzZModPow2 1) 10).length == 6

-- THE COEFFICIENT-STREAM SHAPE: all `AzZMod (AzNat.ofNat 3)` coefficient lists, fairly
-- (the `exhaustive_vecs` instance through the finite rail). Same table as
-- the `List Ordering` guard under the card-3 relabeling.
#guard ((List.range 48).filterMap (gen (T := List (AzZMod (AzNat.ofNat 3))))).map
    (fun l => l.map (·.val.toNat))
  = [[], [0], [0, 0], [1], [0, 0, 0], [2], [0, 1],
     [0, 0, 0, 0], [1, 0], [0, 0, 1], [1, 1],
     [0, 0, 0, 0, 0], [0, 2], [0, 1, 0], [1, 2],
     [0, 0, 0, 1]]

end Azurite
