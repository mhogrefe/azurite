/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Prime.IsPrime
public import Azurite.AzNat.Equiv.Conversion
public import Azurite.AzNat.Equiv.Prime.IsPrimeAprcl
public import Azurite.AzNat.Equiv.Prime.IsPrimeLucas
public import Azurite.AzNat.Equiv.Prime.IsPrimeWord
public import Azurite.AzNat.Equiv.Size
public import Azurite.Primality.ECPP.Equiv.Search

@[expose] public section

/-!
# Correctness of the production primality test

**`isPrime_eq_true_iff : isPrime n = true ↔ Nat.Prime n.toNat`.**  Every layer is a theorem:
the APR-CL layer is an iff with either fallback (`aprclOrEcpp_eq_true_iff`,
`aprclOrNaive_eq_true_iff`), trial division is an iff (`isPrimeNaive_eq_true_iff`), primes
pass Miller–Rabin (`millerRabin_eq_true_of_prime`), and an accepted elliptic curve certificate
proves primality (`ECPP.provePrime_sound`) — the search for it is not verified and need not
be: when it finds nothing the APR-CL verdict decides.
-/

namespace Azurite

namespace AzNat

/-- The fallback of APR-CL is an iff. -/
theorem ecppOrNaive_eq_true_iff (n : AzNat) :
    ecppOrNaive n = true ↔ Nat.Prime n.toNat := by
  rw [ecppOrNaive, Bool.or_eq_true, Bool.and_eq_true, isPrimeNaive_eq_true_iff]
  constructor
  · rintro (⟨-, h⟩ | h)
    · exact ECPP.provePrime_sound h
    · exact h
  · exact Or.inr

/-- The APR-CL layer with its fallback is an iff. -/
theorem aprclOrEcpp_eq_true_iff (n : AzNat) :
    aprclOrEcpp n = true ↔ Nat.Prime n.toNat := by
  unfold aprclOrEcpp
  rcases h : APRCL.aprclTestSel n with _ | b
  · exact ecppOrNaive_eq_true_iff n
  · cases b
    · simp only [Bool.false_eq_true, false_iff]
      exact APRCL.aprclTestSel_false h
    · simp only [true_iff]
      exact APRCL.aprclTestSel_true h

/-- **Correctness of `isPrime`**: `true` exactly on primes. -/
theorem isPrime_eq_true_iff (n : AzNat) :
    isPrime n = true ↔ Nat.Prime n.toNat := by
  rw [isPrime]
  by_cases h32 : n.size ≤ 32
  · rw [ite_eq_left h32]
    rcases hw : isPrimeWord n.toUInt64 with _ | b
    · exact isPrimeNaive_eq_true_iff n
    · exact isPrimeWord_toUInt64 h32 hw
  rw [ite_eq_right h32]
  by_cases hsize : n.size ≤ 80
  · rw [ite_eq_left hsize, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true]
    constructor
    · rintro (h | ⟨-, h⟩)
      · exact lucasCertified_prime 40 n h.2
      · rw [Bool.or_eq_true, Bool.and_eq_true, aprclOrEcpp_eq_true_iff] at h
        rcases h with h | h
        · exact lucasCertified_prime 40 n h.2
        · exact h
    · exact fun hp => Or.inr ⟨millerRabin_eq_true_of_prime hp 0 0,
        by rw [Bool.or_eq_true, aprclOrEcpp_eq_true_iff]; exact Or.inr hp⟩
  · rw [ite_eq_right hsize, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true,
      Bool.and_eq_true, aprclOrNaive_eq_true_iff]
    constructor
    · rintro ⟨-, (h | h) | h⟩
      · exact lucasCertified_prime 40 n h.2
      · exact ECPP.provePrime_sound h
      · exact h
    · exact fun hp => ⟨millerRabin_eq_true_of_prime hp 0 0, Or.inr hp⟩

/-- `ofNat`-phrased correctness. -/
theorem isPrime_ofNat_eq_true_iff (k : Nat) :
    isPrime (ofNat k) = true ↔ Nat.Prime k := by
  rw [isPrime_eq_true_iff, toNat_ofNat]

end AzNat

end Azurite
