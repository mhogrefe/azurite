/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.GcdEuclid

open Polynomial

namespace Azurite.AzPolynomial

variable {K : Type _} [Field K] [DecidableEq K]

-- This file does not import `GcdEuclidCsimp.lean`, so `gcdMonic` here is the subresultant one.

section Tests

set_option maxRecDepth 4096 in
private instance : Fact (Nat.Prime (AzNat.ofNat 1009).toNat) :=
  ⟨by rw [AzNat.toNat_ofNat]; decide⟩

private def t1009 (s : String) : AzPolynomial (AzZMod (AzNat.ofNat 1009)) :=
  (parseAzPolynomial s).get!

private def euclidAgrees (a b : String) : Bool :=
  gcdMonicEuclid (t1009 a) (t1009 b) = gcdMonic (t1009 a) (t1009 b)

#guard euclidAgrees "x^4+3*x^3+2*x+7" "x^3+5*x+1"
#guard euclidAgrees "x^3+5*x+1" "x^4+3*x^3+2*x+7"
#guard euclidAgrees "3*x^5+x+1" "7*x^5+2*x^2+9"
#guard euclidAgrees "x^2+1" "0"
#guard euclidAgrees "0" "5*x^2+1"
#guard euclidAgrees "0" "0"
#guard euclidAgrees "7" "x^3+1"
#guard euclidAgrees "x^3+1" "7"
#guard gcdMonicEuclid (t1009 "x+1008" * t1009 "x+1007" * t1009 "x^2+1")
    (t1009 "5*x+999" * t1009 "x+5")
  = t1009 "x+1007"
#guard (List.range 8).all fun k =>
  let a := t1009 "x^3+2*x+1" * t1009 s!"x^5+{k + 4}*x^2+3" * t1009 s!"x^2+{k + 1}"
  let b := t1009 "x^3+2*x+1" * t1009 s!"x^6+{k + 2}*x+11"
  gcdMonicEuclid a b = gcdMonic a b && gcdMonicEuclid b a = gcdMonic b a

end Tests

end Azurite.AzPolynomial
