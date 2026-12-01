/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
  **The primality test by APR-CL** (the production test `isPrime`,
  `Azurite/AzNat/Prime/IsPrime.lean`, uses it up to 80 bits and as the fallback of
  the elliptic curve test): Miller–Rabin for fast rejection,
  APR-CL for the deterministic verdict, trial division as the total
  fallback — with the same proven characterization as the naive test it
  supersedes (`isPrimeAprcl_eq_true_iff : isPrimeAprcl n = true ↔ Nat.Prime n.toNat`,
  in `Azurite/AzNat/Equiv/Prime/IsPrimeAprcl.lean`).

  Layering: small inputs (up to 32 bits) go straight to trial division
  (at most `2^16` divisions of a one-limb number).  Larger inputs run the
  twelve fixed Miller–Rabin bases first: composites — including the
  semiprimes with two huge factors, the worst case for trial division —
  are almost always rejected in `O(log³ n)`.  Survivors go to the APR-CL
  test with the (5.5)-selected certificate (`aprclTestSel`), whose
  `some true`/`some false` verdicts are both proven; only when it gives up
  (`none`: a certificate witness outside the generator's search lists, or
  a missing (6.4) source — never observed on any input) does the
  trial-division confirmation run.  The result is total: no `none`.

  The iff survives because every layer is a theorem: `false` from
  Miller–Rabin proves compositeness (`millerRabin_eq_true_of_prime`
  contrapositive), both APR-CL verdicts are sound (`aprclTestSel_true`,
  `aprclTestSel_false`), and the trial-division verdict is an iff
  (`isPrimeNaive_eq_true_iff`).
-/
module

public import Azurite.AzNat.Prime.Primality
public import Azurite.AzNat.Prime.MillerRabin
public import Azurite.AzNat.Size
public import Azurite.Primality.APRCL.Select

@[expose] public section

namespace Azurite

namespace AzNat

/-- The APR-CL verdict, with trial division as the fallback when it gives up. -/
def aprclOrNaive (n : AzNat) : Bool :=
  match APRCL.aprclTestSel n with
  | some b => b
  | none => isPrimeNaive n

/-- **Primality test**: Miller–Rabin rejection (twelve fixed bases,
deterministic), then the APR-CL verdict, then trial division if APR-CL
gives up; small inputs skip straight to trial division.  Proven:
`isPrimeAprcl n = true ↔ Nat.Prime n.toNat`. -/
def isPrimeAprcl (n : AzNat) : Bool :=
  if n.size ≤ 32 then isPrimeNaive n
  else millerRabin n 0 0 && aprclOrNaive n

end AzNat

end Azurite
