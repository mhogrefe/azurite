/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
  Computable version of BPR's `posgcd` (Definition 1.20).

  The set of possible greatest common divisors of a finite family
  `𝒫 ⊂ D[Y₁, …, Y_k][X]`: a list of pairs `(G, 𝒞)` where `G` is a
  polynomial and `𝒞` is a formula such that `y ∈ Reali(𝒞)` implies
  `gcd(𝒫_y) = G_y`.
-/
module

public import Azurite.AzFormula.LeafFormula
public import Azurite.AzInt.Instances
public import Azurite.AzInt.ParsableElement
public import Azurite.AzMvPolynomial.ParsableCoeff.AzInt

@[expose] public section

namespace Azurite

open AzMvPolynomial BPR

variable {k : ℕ} {D : Type _} [CommRing D] [IsDomain D] [DecidableEq D]
         {ord : MonomialOrder}

/-- Auxiliary for `azPathLeafParent`: follows a path to find the last
nonzero polynomial. -/
def azPathLeafParentAux
    (cur : AzPolynomial (AzMvPolynomial k D ord)) :
    List (AzPolynomial (AzMvPolynomial k D ord)) →
    AzPolynomial (AzMvPolynomial k D ord)
  | [] => cur
  | next :: rest =>
    if next == 0 then cur
    else azPathLeafParentAux next rest

/-- The leaf parent of a path in `TRems(P, Q)`: the last nonzero
polynomial before the terminal `0` leaf. Returns `P` when
`Q_y = 0` (the path is `[0]` or `[]`).

Computable version of BPR's `pathLeafParent`. -/
def azPathLeafParent
    (P : AzPolynomial (AzMvPolynomial k D ord)) :
    List (AzPolynomial (AzMvPolynomial k D ord)) →
    AzPolynomial (AzMvPolynomial k D ord)
  | [] => P
  | q :: rest =>
    if q == 0 then P
    else azPathLeafParentAux q rest

/-- BPR Definition 1.20: the set of possible greatest common divisors
of a finite family `𝒫 ⊂ D[Y₁, …, Yₖ][X]`, computed using smart
conjunction to absorb trivial atoms.

Each element is a pair `(G, 𝒞)` where `G` is a polynomial and `𝒞`
is a formula such that `y ∈ Reali(𝒞)` implies `gcd(𝒫_y) = G_y`. -/
def azPosgcd :
    List (AzPolynomial (AzMvPolynomial k D ord)) →
    List (AzPolynomial (AzMvPolynomial k D ord) ×
      Formula (Fin k) (AzFieldAtom k D ord))
  | [] => [(0, azTrueFormula)]
  | P :: rest =>
    (azPosgcd rest).flatMap fun (Q, C) =>
      (AzPolynomial.tremsTree P Q).leafPaths.map fun path =>
        (azPathLeafParent P path,
         azSmartAnd C (azLeafFormula P Q path))

/-! ### Tests -/

end Azurite
