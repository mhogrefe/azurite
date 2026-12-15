/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Prime.ProbablePrime
import Azurite.AzNat.SumOfSquaresCount

/-! Tests of the Baillie–PSW test, the next (probable) prime, prime enumeration and `r_k(n)`. -/

namespace Azurite.AzNat

-- Malachite's documentation examples
#guard isProbablePrime (ofNat 97)
#guard !isProbablePrime (ofNat 91)
#guard isProbablePrime (ofNat 340282366920938463463374607431768211507)
#guard !isProbablePrime (ofNat 340282366920938463463374607431768211457)
#guard !isProbablePrime (ofNat 1971171711155257004609808164365888160584741)
#guard isStrongProbablePrime (ofNat 2047) 2
#guard !isStrongProbablePrime (ofNat 2047) 3
#guard isLucasProbablePrime (ofNat 97)
#guard isLucasProbablePrime (ofNat 323)
#guard !isLucasProbablePrime (ofNat 15)
#guard isLucasProbablePrime (ofNat 100000000000000000000000000000000000000000000000151)
#guard !isLucasProbablePrime (ofNat 1971171711155257004609808164365888160584741)
-- the Lucas pseudoprimes below 400
#guard (List.range 400).filter (fun k => isLucasProbablePrime (ofNat k) && !Nat.Prime k) = [323, 377]
-- agrees with primality below 2000
#guard (List.range 2000).all fun k => isProbablePrime (ofNat k) == decide (Nat.Prime k)
-- the next (probable) prime
#guard (nextProbablePrime (ofNat (2 ^ 128))).toNat = 2 ^ 128 + 51
#guard (nextPrime (ofNat 1000000)).toNat = 1000003
#guard (nextPrime 0).toNat = 2
#guard (nextProbablePrime (ofNat 7)).toNat = 11
-- prime enumeration
#guard (primesLessThan (ofNat 20)).map toNat = [2, 3, 5, 7, 11, 13, 17, 19]
#guard (primesLessThanOrEqualTo (ofNat 19)).map toNat = [2, 3, 5, 7, 11, 13, 17, 19]
#guard primesLessThan (ofNat 2) = []
#guard (primesLessThan (ofNat 100000)).length = 9592
#guard (exhaustivePrimes.take 25).map toNat = (primesLessThan (ofNat 100)).map toNat
#guard (exhaustivePrimes.take 1000).getLast?.map toNat = some 7919
#guard firstOddPrimes 5 = [3, 5, 7, 11, 13]
-- sums of squares
#guard (List.range 11).map (fun n => (sumOfSquaresCount (ofNat n) 2).toNat) =
  [1, 4, 4, 0, 4, 8, 0, 0, 4, 4, 8]
#guard (List.range 11).map (fun n => (sumOfSquaresCount (ofNat n) 4).toNat) =
  [1, 8, 24, 32, 24, 48, 96, 64, 24, 104, 144]
#guard (List.range 6).map (fun k => (sumOfSquaresCount 0 k).toNat) = [1, 1, 1, 1, 1, 1]
#guard (List.range 6).map (fun k => (sumOfSquaresCount (ofNat 5) k).toNat) = [0, 0, 8, 24, 48, 112]
-- Jacobi's four-square theorem: r₄(n) = 8 Σ_{d ∣ n, 4 ∤ d} d
#guard (List.range' 1 60).all fun n =>
  (sumOfSquaresCount (ofNat n) 4).toNat ==
    8 * ((List.range' 1 n).filter (fun d => n % d == 0 && d % 4 != 0)).sum

end Azurite.AzNat
