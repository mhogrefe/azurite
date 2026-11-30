/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.Factorization

/-! Tests of `Azurite.AzPolynomial.Factorization`. -/

open Azurite.ExhaustiveGenerator

section Tests

open Azurite Azurite.AzPolynomial

private instance : Fact (Nat.Prime (AzNat.ofNat 3).toNat) :=
  ⟨by rw [AzNat.toNat_ofNat]; decide⟩

private def r3 (s : String) : AzPolynomial (AzZMod (AzNat.ofNat 3)) :=
  (parseAzPolynomial s).get!

private def showPairs (l : List (AzPolynomial (AzZMod (AzNat.ofNat 3)) × ℕ)) :
    List (String × ℕ) :=
  l.map (fun p => (toChars p.1, p.2))

-- four distinct factors, two degrees, canonically sorted
#guard showPairs (factorization (AzNat.ofNat 3) (r3 "x^6+2*x^5+x^4+x^3+2*x") 0)
  == [("x", 1), ("x+1", 1), ("x^2+1", 1), ("x^2+x+2", 1)]

-- the Yun-killer: (x+1)³ over F_3, multiplicity 3 recovered by division
#guard showPairs (factorization (AzNat.ofNat 3) (r3 "x^3+1") 0)
  == [("x+1", 3)]

-- mixed multiplicities: x²·(x+1)·(x²+1)³
#guard showPairs (factorization (AzNat.ofNat 3)
    (r3 "x^2" * r3 "x+1" * r3 "x^2+1" * r3 "x^2+1" * r3 "x^2+1") 0)
  == [("x", 2), ("x+1", 1), ("x^2+1", 3)]

-- GG Example 14.5's polynomial, fully factored
#guard showPairs (factorization (AzNat.ofNat 3)
    (r3 "x^8+x^7+2*x^6+x^5+2*x^3+2*x^2+2*x") 0)
  == [("x", 1), ("x^2+1", 1), ("x^2+x+2", 1), ("x^3+2*x+1", 1)]

-- degenerate inputs
#guard (factorization (AzNat.ofNat 3) (r3 "1") 0) == []
#guard showPairs (factorization (AzNat.ofNat 3) (r3 "x^4+x+2") 0)
  == [("x^4+x+2", 1)]

-- the canonical factorization of a NON-monic input: the unit out front
-- (`2x³+2 = 2·(x+1)³`), the associate representatives monic
#guard (canonicalFactorization (AzNat.ofNat 3) (r3 "2*x^3+2") 0).1.val.toNat == 2
#guard showPairs (canonicalFactorization (AzNat.ofNat 3) (r3 "2*x^3+2") 0).2
  == [("x+1", 3)]

-- and of zero: `(0, [])`
#guard (canonicalFactorization (AzNat.ofNat 3) (r3 "0") 0).1.val.toNat == 0
#guard (canonicalFactorization (AzNat.ofNat 3) (r3 "0") 0).2 == []

/-! #### Over `F_2` and `F_5`

Correctness needs no oddness of `q`, so `F_2` works — including an
equal-degree split of the two quartics, where the characteristic-2-dead
power path falls through to the (here at most 16-candidate) deterministic
sweep.  Each factorization is also multiplied back to its input. -/

private instance : Fact (Nat.Prime (AzNat.ofNat 2).toNat) :=
  ⟨by rw [AzNat.toNat_ofNat]; decide⟩

private instance : Fact (Nat.Prime (AzNat.ofNat 5).toNat) :=
  ⟨by rw [AzNat.toNat_ofNat]; decide⟩

private def r2 (s : String) : AzPolynomial (AzZMod (AzNat.ofNat 2)) :=
  (parseAzPolynomial s).get!

private def r5 (s : String) : AzPolynomial (AzZMod (AzNat.ofNat 5)) :=
  (parseAzPolynomial s).get!

private def f2ex : AzPolynomial (AzZMod (AzNat.ofNat 2)) :=
  r2 "x^26+x^24+x^22+x^11+x^10+x^9+x^7+x^5+1"

private def f5ex : AzPolynomial (AzZMod (AzNat.ofNat 5)) :=
  r5 "x^11+x^10+4*x^9+4*x^8+3*x^7+2*x^6+2*x^5+2*x^3+3*x+4"

#guard ((factorization (AzNat.ofNat 2) f2ex 0).map (fun p => (toChars p.1, p.2)))
  == [("x^2+x+1", 1), ("x^3+x+1", 1), ("x^4+x+1", 1), ("x^4+x^3+1", 1),
      ("x^5+x^2+1", 1), ("x^8+x^4+x^3+x+1", 1)]

#guard toChars (((factorization (AzNat.ofNat 2) f2ex 0).flatMap
    (fun p => List.replicate p.2 p.1)).foldl (· * ·) 1) == toChars f2ex

#guard ((factorization (AzNat.ofNat 5) f5ex 0).map (fun p => (toChars p.1, p.2)))
  == [("x^2+2", 1), ("x^2+x+1", 1), ("x^3+x+1", 1), ("x^4+2", 1)]

#guard toChars (((factorization (AzNat.ofNat 5) f5ex 0).flatMap
    (fun p => List.replicate p.2 p.1)).foldl (· * ·) 1) == toChars f5ex

-- two coprime factors of distinct degrees over F_2
private def f2ex' : AzPolynomial (AzZMod (AzNat.ofNat 2)) :=
  r2 "x^12+x^9+x^7+x^6+x^4+x^3+1"

#guard ((factorization (AzNat.ofNat 2) f2ex' 0).map (fun p => (toChars p.1, p.2)))
  == [("x^5+x^4+x^3+x^2+1", 1), ("x^7+x^6+x^4+x^2+1", 1)]

#guard toChars (((factorization (AzNat.ofNat 2) f2ex' 0).flatMap
    (fun p => List.replicate p.2 p.1)).foldl (· * ·) 1) == toChars f2ex'

-- a `p`-th-power content case over F_2: `f = g(x²) = g(x)²` in
-- characteristic 2, here `(x+1)²(x²+x+1)⁴` — multiplicities recovered by
-- division, where a characteristic-zero squarefree stage would fail
private def f2ex'' : AzPolynomial (AzZMod (AzNat.ofNat 2)) :=
  r2 "x^10+x^8+x^6+x^4+x^2+1"

#guard ((factorization (AzNat.ofNat 2) f2ex'' 0).map (fun p => (toChars p.1, p.2)))
  == [("x+1", 2), ("x^2+x+1", 4)]

#guard toChars (((factorization (AzNat.ofNat 2) f2ex'' 0).flatMap
    (fun p => List.replicate p.2 p.1)).foldl (· * ·) 1) == toChars f2ex''

/-! #### Over `F_1009` — a larger prime modulus (limb-level throughout) -/

set_option maxRecDepth 4096 in
private instance : Fact (Nat.Prime (AzNat.ofNat 1009).toNat) :=
  ⟨by rw [AzNat.toNat_ofNat]; decide⟩

private def r1009 (s : String) : AzPolynomial (AzZMod (AzNat.ofNat 1009)) :=
  (parseAzPolynomial s).get!

private def f1009ex : AzPolynomial (AzZMod (AzNat.ofNat 1009)) :=
  r1009 "x^6+3*x^5+508*x^4+7*x^3+511*x^2+1005*x+1007"

#guard ((factorization (AzNat.ofNat 1009) f1009ex 0).map
    (fun p => (toChars p.1, p.2)))
  == [("x+2", 1), ("x+139", 1), ("x^4+871*x^3+517*x^2+789*x+813", 1)]

#guard toChars (((factorization (AzNat.ofNat 1009) f1009ex 0).flatMap
    (fun p => List.replicate p.2 p.1)).foldl (· * ·) 1) == toChars f1009ex

end Tests
