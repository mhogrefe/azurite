/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.KroneckerBits

/-! Tests of `Azurite.AzPolynomial.KroneckerBits` (and the square path of `mulKroneckerInt`). -/

namespace Azurite.AzPolynomial

/-- Natural coefficients of mixed sizes: zeros, small numbers and `(i + seed)^e`. -/
private def natPoly' (len seed e : Nat) : AzPolynomial AzNat :=
  normalize <| (Array.range len).map fun i =>
    if (i + seed) % 5 == 0 then 0 else AzNat.ofNat ((i + seed) ^ (e * (i % 4)) + i)

private def intPoly' (len seed e : Nat) : AzPolynomial AzInt :=
  normalize <| (natPoly' len seed e).coeffs.mapIdx fun i c =>
    if (i + seed) % 3 == 0 then -c.toAzInt else c.toAzInt

private def natOk (a b e : Nat) : Bool :=
  let p := natPoly' a 1 e
  let q := natPoly' b 2 e
  mulKroneckerBitsNat p q == mulBasecaseFold p q && mulKroneckerBitsNat p p == mulBasecaseFold p p

private def intOk (a b e : Nat) : Bool :=
  let p := intPoly' a 1 e
  let q := intPoly' b 2 e
  mulKroneckerBitsInt p q == mulBasecaseFold p q &&
    mulKroneckerBitsInt p p == mulBasecaseFold p p && mulKroneckerInt p p == mulBasecaseFold p p &&
    mulKroneckerInt p q == mulBasecaseFold p q

-- empty and short factors, one-bit to several-limb coefficients, squares
#guard [0, 1, 2, 3, 7, 30].all fun a => [0, 1, 4, 13].all fun b =>
  [0, 1, 5, 40].all fun e => natOk a b e && intOk a b e
#guard natOk 200 150 9 && intOk 200 150 9 && intOk 300 300 1
-- all coefficients equal to `2^b - 1`, the largest block value
#guard let p : AzPolynomial AzNat :=
    normalize ((Array.range 50).map fun _ => AzNat.ofNat (2 ^ 64 - 1))
  mulKroneckerBitsNat p p == mulBasecaseFold p p
#guard let p : AzPolynomial AzInt :=
    normalize ((Array.range 50).map fun i => if i % 2 == 0 then -(AzNat.ofNat (2 ^ 70)).toAzInt
      else (AzNat.ofNat (2 ^ 70 - 1)).toAzInt)
  mulKroneckerBitsInt p p == mulBasecaseFold p p && mulKroneckerInt p p == mulBasecaseFold p p

end Azurite.AzPolynomial
