/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.ModByMonicInv

namespace Azurite.AzPolynomial

-- ── Tests ───────────────────────────────────────────────────────────────────

/-- A monic test polynomial of degree `d`, and a test polynomial with `len` coefficients. -/
private def tMonic (d seed : Nat) : AzPolynomial AzInt :=
  monomial d 1 + normalize ((Array.range d).map fun (i : Nat) =>
    AzInt.ofInt (((i : Int) * 37 + seed) % 23 - 11))

private def tPoly (len seed : Nat) : AzPolynomial AzInt :=
  normalize ((Array.range len).map fun (i : Nat) =>
    AzInt.ofInt (((i : Int) * (i : Int) * 5 + (i : Int) * seed + 3) % 41 - 20))

/-- The remainder by the inverse against the second component of `divModByMonic`. -/
private def invAgrees (d lenP : Nat) : Bool :=
  let f := tMonic d 4
  let P := tPoly lenP 9
  modByMonicInv f (invRev f) P == (divModByMonic P f).2

#guard invAgrees 2 3
#guard invAgrees 3 4
#guard invAgrees 3 5
#guard invAgrees 5 6
#guard invAgrees 5 9
#guard invAgrees 20 21
#guard invAgrees 20 30
#guard invAgrees 20 39
-- outside the range: reduced already, too long, and degree one
#guard invAgrees 20 12
#guard invAgrees 20 45
#guard invAgrees 1 2
#guard invAgrees 1 7
-- products of two reduced residues
#guard (List.range 6).all fun k =>
  let f := tMonic 17 k
  let P := tPoly 17 (k + 1) * tPoly 16 (k + 2)
  modByMonicInv f (invRev f) P == (divModByMonic P f).2

end Azurite.AzPolynomial
