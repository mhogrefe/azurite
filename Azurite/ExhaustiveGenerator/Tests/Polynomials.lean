/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.Polynomials

namespace Azurite

open ExhaustiveGenerator

open ExhaustiveGenerator

-- The nonzero residues of `AzZMod 5`, then exhausted.
#guard (firstN {a : AzZMod (AzNat.ofNat 5) // a ≠ 0} 8).map (·.val.val.toNat)
  = [1, 2, 3, 4]

-- Nonzero-last vecs (`AzZMod 3`, length 2): 3·2 of the 9 raw vecs — built
-- structurally, not filtered.
#guard (firstN {v : List.Vector (AzZMod (AzNat.ofNat 3)) 2 //
      v.toList.getLast? ≠ some 0} 10).map (fun v => v.val.toList.map (·.val.toNat))
  = [[0, 1], [0, 2], [1, 1], [1, 2], [2, 1], [2, 2]]

-- THE POLYNOMIAL STREAM, `AzZMod 3` coefficients: `0, 1, x, 2, x², 2x, x³,
-- x+1, 2x², …` — every canonical coefficient list, fairly, exactly once.
#guard ((List.range 60).filterMap (gen (T := AzPolynomial (AzZMod (AzNat.ofNat 3))))).map
    (fun p => p.coeffs.toList.map (·.val.toNat))
  = [[], [1], [0, 1], [2], [0, 0, 1], [0, 2], [0, 0, 0, 1], [1, 1], [0, 0, 2], [1, 2],
     [0, 0, 0, 0, 1], [2, 1], [0, 1, 1], [2, 2], [0, 0, 0, 2], [0, 1, 2]]

-- Over the INFINITE ring `AzInt`: degrees and coefficients both grow
-- fairly (`0, 1, x, -1, x², 2, -x, -2, x³, 3, x+1, -3, …`).
#guard ((List.range 60).filterMap (gen (T := AzPolynomial AzInt))).map
    (fun p => p.coeffs.toList.map (·.toInt))
  = [[], [1], [0, 1], [-1], [0, 0, 1], [2], [0, -1], [-2], [0, 0, 0, 1], [3], [1, 1],
     [-3], [0, 0, -1], [4], [1, -1], [-4], [0, 0, 0, 0, 1], [5], [0, 2], [-5],
     [0, 1, 1], [6], [0, -2], [-6], [0, 0, 0, -1], [7], [1, 2], [-7], [0, 1, -1],
     [8], [1, -2]]

-- Occurs-exactly-once, concrete: long prefixes have no duplicates.
#guard ((List.range 200).filterMap
    (gen (T := AzPolynomial (AzZMod (AzNat.ofNat 3))))).Nodup
#guard ((List.range 200).filterMap (gen (T := AzPolynomial AzInt))).Nodup

#guard (((List.range 3000).filterMap
      (gen (T := AzPolynomial (AzZMod (AzNat.ofNat 3))))).take 100).map toString
  = ["0", "1", "x", "2", "x^2", "2*x", "x^3", "x+1", "2*x^2", "2*x+1",
     "x^4", "x+2", "x^2+x", "2*x+2", "2*x^3", "2*x^2+x", "x^5", "x^2+1", "x^3+x^2", "2*x^2+1",
     "2*x^4", "x^2+x+1", "2*x^3+x^2", "2*x^2+x+1", "x^6", "x^2+2*x", "x^3+x", "2*x^2+2*x",
     "x^4+x^3", "x^2+2*x+1",
     "2*x^3+x", "2*x^2+2*x+1", "2*x^5", "x^2+2", "x^3+x^2+x", "2*x^2+2", "2*x^4+x^3",
     "x^2+x+2", "2*x^3+x^2+x", "2*x^2+x+2",
     "x^7", "x^2+2*x+2", "x^3+1", "2*x^2+2*x+2", "x^4+x^2", "2*x^3+1", "x^5+x^4",
     "x^3+x^2+1", "2*x^4+x^2", "2*x^3+x^2+1",
     "2*x^6", "x^3+x+1", "x^4+x^3+x^2", "2*x^3+x+1", "2*x^5+x^4", "x^3+x^2+x+1",
     "2*x^4+x^3+x^2", "2*x^3+x^2+x+1", "x^8", "x^3+2*x^2",
     "x^4+x", "2*x^3+2*x^2", "x^5+x^3", "x^3+2*x^2+x", "2*x^4+x", "2*x^3+2*x^2+x",
     "x^6+x^5", "x^3+2*x^2+1", "x^4+x^3+x", "2*x^3+2*x^2+1",
     "2*x^5+x^3", "x^3+2*x^2+x+1", "2*x^4+x^3+x", "2*x^3+2*x^2+x+1", "2*x^7", "x^3+2*x",
     "x^4+x^2+x", "2*x^3+2*x", "x^5+x^4+x^3", "x^3+x^2+2*x",
     "2*x^4+x^2+x", "2*x^3+x^2+2*x", "2*x^6+x^5", "x^3+2*x+1", "x^4+x^3+x^2+x",
     "2*x^3+2*x+1", "2*x^5+x^4+x^3", "x^3+x^2+2*x+1", "2*x^4+x^3+x^2+x", "2*x^3+x^2+2*x+1",
     "x^9", "x^3+2*x^2+2*x", "x^4+1", "2*x^3+2*x^2+2*x", "x^5+x^2", "x^3+2*x^2+2*x+1",
     "2*x^4+1", "2*x^3+2*x^2+2*x+1", "x^6+x^4", "x^3+2"]

#guard (((List.range 1000).filterMap (gen (T := AzPolynomial AzInt))).take 100).map toString
  = ["0", "1", "x", "-1", "x^2", "2", "-x", "-2", "x^3", "3",
     "x+1", "-3", "-x^2", "4", "-x+1", "-4", "x^4", "5", "2*x", "-5",
     "x^2+x", "6", "-2*x", "-6", "-x^3", "7", "2*x+1", "-7", "-x^2+x", "8",
     "-2*x+1", "-8", "x^5", "9", "x-1", "-9", "2*x^2", "10", "-x-1", "-10",
     "x^3+x^2", "11", "x+2", "-11", "-2*x^2", "12", "-x+2", "-12", "-x^4", "13",
     "2*x-1", "-13", "2*x^2+x", "14", "-2*x-1", "-14", "-x^3+x^2", "15", "2*x+2", "-15",
     "-2*x^2+x", "16", "-2*x+2", "-16", "x^6", "17", "3*x", "-17", "x^2+1", "18",
     "-3*x", "-18", "2*x^3", "19", "3*x+1", "-19", "-x^2+1", "20", "-3*x+1", "-20",
     "x^4+x^3", "21", "4*x", "-21", "x^2+x+1", "22", "-4*x", "-22", "-2*x^3", "23",
     "4*x+1", "-23", "-x^2+x+1", "24", "-4*x+1", "-24", "-x^5", "25", "3*x-1", "-25"]

/-! ### Bounded-degree guards

`degree < 3` over `AzZMod 3` is the COMPLETE space of quadratics-and-below
— exactly `1 + 2 + 6 + 18 = 27` polynomials, then exhausted. Over `AzInt`
the bounded stream interleaves constants and linears forever. -/

#guard (((List.range 500).filterMap
      ((azPolynomialDegreeLtGen (R := AzZMod (AzNat.ofNat 3)) 3).gen)).map
      (fun p => toString p.val))
  = ["0", "1", "x", "2", "x^2", "2*x", "x+1", "2*x^2", "2*x+1", "x+2", "x^2+x",
     "2*x+2", "2*x^2+x", "x^2+1", "2*x^2+1", "x^2+x+1", "2*x^2+x+1", "x^2+2*x",
     "2*x^2+2*x", "x^2+2*x+1", "2*x^2+2*x+1", "x^2+2", "2*x^2+2", "x^2+x+2",
     "2*x^2+x+2", "x^2+2*x+2", "2*x^2+2*x+2"]
#guard ((List.range 500).filterMap
    ((azPolynomialDegreeLtGen (R := AzZMod (AzNat.ofNat 3)) 3).gen)).length == 27

#guard ((((List.range 200).filterMap
      ((azPolynomialDegreeLtGen (R := AzInt) 2).gen)).take 24).map
      (fun p => toString p.val))
  = ["0", "1", "x", "-1", "2", "-x", "-2", "3", "x+1", "-3", "4", "-x+1", "-4",
     "5", "2*x", "-5", "6", "-2*x", "-6", "7", "2*x+1", "-7", "8", "-2*x+1"]

end Azurite
