/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Factor.RamanujanTau
import Azurite.AzNat.Factor.DivisorSigma
import Azurite.AzNat.ParseBase

/-! Tests of `Azurite.AzNat.Factor.RamanujanTau`. -/

section Tests

open Azurite Azurite.AzNat

private def N (s : String) : AzNat := (AzNat.parse s).get!

private def T (s : String) : String := ToString.toString (ramanujanTau (N s))

private def Tn (n : Nat) : String := ToString.toString (ramanujanTau (ofNat n))

-- Malachite's examples
#guard (List.range 13).map Tn == ["0", "1", "-24", "252", "-1472", "4830", "-6048", "-16744",
  "84480", "-113643", "-115920", "534612", "-370944"]
#guard Tn 997 == "-21400415987399554"
#guard Tn 4194304 == "-2740320347741930331209895302263734272"
#guard Tn 8388608 == "19609881819503631308228785559442554880"
#guard Tn 16777216 == "5141538908507386166920374725609506471936"
#guard T "18446744073709551616" ==
  "15686227831724846521347777222764632120704804540314211819316805538883757813766805" ++
  "33962214911760925024321536"
#guard T "1267650600228229401496703205376" ==
  "-1496745262226515018748808644383184277377390834795673205301010978285770725224974" ++
  "97146810869691151393882517474626106234967418880661984277000773027932627708697727" ++
  "3626624"
#guard T "717897987691852588770249" ==
  "16587047462905833182708310181455812176722892565715055530123837372488822611765347" ++
  "8764685152736664585490876979518729135654550239442037"
#guard T "221073919720733357899776" ==
  "12117781778709776405286673285861903423008705539696201625900932436059898019133611" ++
  "4615594962085680882205159466612428166351915319296"
#guard T "265252859812191058636308480000000" ==
  "46380737691022279332459901750736943721421807890114091500504285012805633706413158" ++
  "85598403292477636118272644650032219628449086342357428720280229766017631459384691" ++
  "26144000000000"
#guard Tn 1000000 == "262191418612588689102548992000000"
#guard Tn 1014811620352 == "1159959429307124417334301845091725777773064337120054033933171425280"

/-- The coefficients of `q ∏_{k < len} (1 - q ^ k) ^ 24` below `len`, by direct expansion. -/
private def bruteTau (len : Nat) : List Int := Id.run do
  let mut a : Array Int := (Array.range len).map fun i => if i == 0 then 1 else 0
  for k in [1:len] do
    for _ in [0:24] do
      let b := a
      a := b.mapIdx fun i v => if k ≤ i then v - b[i - k]! else v
  return (List.range len).map fun n => if n == 0 then 0 else a[n - 1]!

-- the series against the product
#guard (List.range 60).map (fun n => ToString.toString ((ramanujanTauSeries 60).coeff n)) ==
  (bruteTau 60).map ToString.toString
#guard (ramanujanTauSeries 60).coeff 60 == 0 && (ramanujanTauSeries 0).coeffs.size == 0
#guard (List.range 60).all fun n => Tn n == ToString.toString ((ramanujanTauSeries 60).coeff n)
#guard (List.range 4).map (fun len => (ramanujanTauSeries len).coeffs.toList.map
  ToString.toString) == [[], [], ["0", "1"], ["0", "1", "-24"]]
-- the two methods agree
#guard ramanujanTauSeries 400 == ramanujanTauSeriesEisenstein 400
#guard ramanujanTauSeriesEisenstein 60 == ramanujanTauSeries 60 &&
  (ramanujanTauSeriesEisenstein 3).coeffs.size == 3

-- Mordell: multiplicative, and `τ(p²) = τ(p)² - p¹¹`
#guard let s := ramanujanTauCoeffs 300
  (List.range 300).all fun m => (List.range 300).all fun n =>
    m * n ≥ 300 || Nat.gcd m n != 1 || s[m * n]! == s[m]! * s[n]!
#guard [2, 3, 5, 7, 11, 13].all fun p =>
  ramanujanTau (ofNat (p * p)) == ramanujanTau (ofNat p) * ramanujanTau (ofNat p) - (p ^ 11 : Nat)

-- Ramanujan's congruence `τ(n) ≡ σ₁₁(n) (mod 691)`
#guard (List.range 100).all fun n =>
  (ramanujanTau (ofNat n) - (divisorSigma (ofNat n) 11).toAzInt) % (691 : Nat) == 0

-- `ramanujanTauOfFactor`: on `factor n`, and on factorizations written by hand
#guard (List.range 60).all fun n => n == 0 || ramanujanTauOfFactor (factor (ofNat n)) ==
  ramanujanTau (ofNat n)
#guard ramanujanTauOfFactor [] == 1
#guard ToString.toString (ramanujanTauOfFactor [(ofNat 3, 1), (ofNat 2, 1)]) == "-6048"
#guard ramanujanTauOfFactor [(ofNat 97, 2), (ofNat 2, 3)] == ramanujanTau (ofNat (8 * 97 * 97))
#guard ramanujanTauOfFactor [(ofNat 5, 0), (ofNat 7, 1)] == ramanujanTau (ofNat 7)

end Tests
