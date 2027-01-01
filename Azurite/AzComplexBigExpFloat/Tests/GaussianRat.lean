/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexBigExpFloat.GaussianRat
import Azurite.AzBigExpFloat.OfString
import Azurite.AzBigExpFloat.ToString
import Azurite.AzGaussianRat.Parts
import Azurite.AzRat.Parse
import Azurite.AzGaussianRat.ToString

/-!
# Tests for the operations of complex floats with Gaussian rationals

Float inputs are decimal spellings rounded to nearest at 53 bits.  The expected values were computed
independently, with exact fractions.
-/

open Azurite Azurite.AzComplexBigExpFloat

private def X (s : String) : AzBigExpFloat := (AzBigExpFloat.ofDecimalString s 53).get!
private def C (a b : String) : AzComplexBigExpFloat := ⟨X a, X b⟩
private def Q (a b : String) : AzGaussianRat := .ofParts (AzRat.parse a).get! (AzRat.parse b).get!
private def D (r : Rounded) : String × String × Ordering × Ordering :=
  (toString r.1.re, toString r.1.im, r.2.1, r.2.2)
private def N (f : Nat → Nat → RoundingMode → RoundingMode → Rounded) := D (f 53 53 .Nearest .Nearest)
private def P2 (e : Int) : AzBigExpFloat := .powerOf2 (AzInt.ofInt e)
private def DR (r : AzBigExpFloat × Ordering) : String × Ordering := (toString r.1, r.2)
private def inf : AzBigExpFloat := .infinity true

/-! ## Arithmetic -/

#guard N (addGaussianRatPrecRound (C "1.1" "2.3") (Q "1/3" "-2/7"))
  == ("1.4333333333333333", "2.0142857142857142", .lt, .gt)
#guard N (subGaussianRatPrecRound (C "1.1" "2.3") (Q "1/3" "-2/7"))
  == ("0.7666666666666667", "2.5857142857142854", .lt, .lt)
#guard N (mulGaussianRatPrecRound (C "1.1" "2.3") (Q "1/3" "-2/7"))
  == ("1.0238095238095237", "0.4523809523809523", .lt, .lt)
#guard N (divGaussianRatPrecRound (C "1.1" "2.3") (Q "1/3" "-2/7"))
  == ("-1.5070588235294113", "5.608235294117647", .gt, .gt)
#guard N (gaussianRatDivPrecRound (Q "1/3" "-2/7") (C "1.1" "2.3"))
  == ("-0.04468864468864468", "-0.16630036630036632", .lt, .lt)
#guard N (addMulGaussianRatPrecRound (C "0.1" "-7.5") (C "1.1" "2.3") (Q "1/3" "-2/7"))
  == ("1.1238095238095238", "-7.0476190476190474", .gt, .gt)
#guard N (subMulGaussianRatPrecRound (C "0.1" "-7.5") (C "1.1" "2.3") (Q "1/3" "-2/7"))
  == ("-0.9238095238095237", "-7.9523809523809526", .gt, .lt)
#guard N (addGaussianRatPrecRound (C "1.1" "2.3") (Q "0" "5/6"))
  == ("1.1", "3.1333333333333333", .eq, .gt)
#guard N (subGaussianRatPrecRound (C "1.1" "2.3") (Q "0" "5/6"))
  == ("1.1", "1.4666666666666666", .eq, .gt)
#guard N (mulGaussianRatPrecRound (C "1.1" "2.3") (Q "0" "5/6"))
  == ("-1.9166666666666665", "0.9166666666666667", .eq, .eq)
#guard N (divGaussianRatPrecRound (C "1.1" "2.3") (Q "0" "5/6"))
  == ("2.76", "-1.32", .eq, .gt)
#guard N (gaussianRatDivPrecRound (Q "0" "5/6") (C "1.1" "2.3"))
  == ("0.2948717948717949", "0.14102564102564105", .gt, .gt)
#guard N (addMulGaussianRatPrecRound (C "0.1" "-7.5") (C "1.1" "2.3") (Q "0" "5/6"))
  == ("-1.8166666666666664", "-6.583333333333333", .gt, .gt)
#guard N (subMulGaussianRatPrecRound (C "0.1" "-7.5") (C "1.1" "2.3") (Q "0" "5/6"))
  == ("2.0166666666666666", "-8.416666666666666", .gt, .gt)
#guard N (addGaussianRatPrecRound (C "1.1" "2.3") (Q "-12345/1001" "22/1001"))
  == ("-11.232667332667333", "2.3219780219780217", .lt, .lt)
#guard N (subGaussianRatPrecRound (C "1.1" "2.3") (Q "-12345/1001" "22/1001"))
  == ("13.432667332667332", "2.278021978021978", .lt, .gt)
#guard N (mulGaussianRatPrecRound (C "1.1" "2.3") (Q "-12345/1001" "22/1001"))
  == ("-13.616483516483518", "-28.34095904095904", .lt, .gt)
#guard N (divGaussianRatPrecRound (C "1.1" "2.3") (Q "-12345/1001" "22/1001"))
  == ("-0.08886136831320107", "-0.18665491697876793", .lt, .gt)
#guard N (gaussianRatDivPrecRound (Q "-12345/1001" "22/1001") (C "1.1" "2.3"))
  == ("-2.079289940828403", "4.367586259893952", .lt, .lt)
#guard N (addMulGaussianRatPrecRound (C "0.1" "-7.5") (C "1.1" "2.3") (Q "-12345/1001" "22/1001"))
  == ("-13.516483516483518", "-35.84095904095904", .lt, .lt)
#guard N (subMulGaussianRatPrecRound (C "0.1" "-7.5") (C "1.1" "2.3") (Q "-12345/1001" "22/1001"))
  == ("13.716483516483517", "20.84095904095904", .lt, .lt)
#guard N (addGaussianRatPrecRound (C "-0.75" "1e-20") (Q "1/3" "-2/7"))
  == ("-0.4166666666666667", "-0.2857142857142857", .lt, .gt)
#guard N (subGaussianRatPrecRound (C "-0.75" "1e-20") (Q "1/3" "-2/7"))
  == ("-1.0833333333333333", "0.2857142857142857", .gt, .lt)
#guard N (mulGaussianRatPrecRound (C "-0.75" "1e-20") (Q "1/3" "-2/7"))
  == ("-0.25", "0.21428571428571427", .lt, .lt)
#guard N (divGaussianRatPrecRound (C "-0.75" "1e-20") (Q "1/3" "-2/7"))
  == ("-1.2970588235294118", "-1.111764705882353", .lt, .lt)
#guard N (gaussianRatDivPrecRound (Q "1/3" "-2/7") (C "-0.75" "1e-20"))
  == ("-0.4444444444444444", "0.38095238095238093", .gt, .lt)
#guard N (addMulGaussianRatPrecRound (C "0.1" "-7.5") (C "-0.75" "1e-20") (Q "1/3" "-2/7"))
  == ("-0.15", "-7.285714285714286", .lt, .gt)
#guard N (subMulGaussianRatPrecRound (C "0.1" "-7.5") (C "-0.75" "1e-20") (Q "1/3" "-2/7"))
  == ("0.35", "-7.714285714285714", .lt, .lt)
#guard N (addGaussianRatPrecRound (C "-0.75" "1e-20") (Q "0" "5/6"))
  == ("-0.75", "0.8333333333333334", .eq, .gt)
#guard N (subGaussianRatPrecRound (C "-0.75" "1e-20") (Q "0" "5/6"))
  == ("-0.75", "-0.8333333333333334", .eq, .lt)
#guard N (mulGaussianRatPrecRound (C "-0.75" "1e-20") (Q "0" "5/6"))
  == ("-8.333333333333333e-21", "-0.625", .gt, .eq)
#guard N (divGaussianRatPrecRound (C "-0.75" "1e-20") (Q "0" "5/6"))
  == ("1.2e-20", "0.9", .gt, .gt)
#guard N (gaussianRatDivPrecRound (Q "0" "5/6") (C "-0.75" "1e-20"))
  == ("1.4814814814814815e-20", "-1.1111111111111112", .gt, .lt)
#guard N (addMulGaussianRatPrecRound (C "0.1" "-7.5") (C "-0.75" "1e-20") (Q "0" "5/6"))
  == ("0.1", "-8.125", .gt, .eq)
#guard N (subMulGaussianRatPrecRound (C "0.1" "-7.5") (C "-0.75" "1e-20") (Q "0" "5/6"))
  == ("0.1", "-6.875", .lt, .eq)
#guard N (addGaussianRatPrecRound (C "-0.75" "1e-20") (Q "-12345/1001" "22/1001"))
  == ("-13.082667332667333", "0.02197802197802198", .gt, .gt)
#guard N (subGaussianRatPrecRound (C "-0.75" "1e-20") (Q "-12345/1001" "22/1001"))
  == ("11.582667332667333", "-0.02197802197802198", .lt, .lt)
#guard N (mulGaussianRatPrecRound (C "-0.75" "1e-20") (Q "-12345/1001" "22/1001"))
  == ("9.249500499500499", "-0.016483516483516484", .lt, .lt)
#guard N (divGaussianRatPrecRound (C "-0.75" "1e-20") (Q "-12345/1001" "22/1001"))
  == ("0.060813901637963935", "0.00010837633341718968", .lt, .gt)
#guard N (gaussianRatDivPrecRound (Q "-12345/1001" "22/1001") (C "-0.75" "1e-20"))
  == ("16.443556443556442", "-0.029304029304029304", .lt, .lt)
#guard N (addMulGaussianRatPrecRound (C "0.1" "-7.5") (C "-0.75" "1e-20") (Q "-12345/1001" "22/1001"))
  == ("9.349500499500499", "-7.516483516483516", .lt, .gt)
#guard N (subMulGaussianRatPrecRound (C "0.1" "-7.5") (C "-0.75" "1e-20") (Q "-12345/1001" "22/1001"))
  == ("-9.1495004995005", "-7.483516483516484", .gt, .lt)
#guard N (addGaussianRatPrecRound (C "1e30" "-3") (Q "1/3" "-2/7"))
  == ("1.0e30", "-3.2857142857142856", .lt, .gt)
#guard N (subGaussianRatPrecRound (C "1e30" "-3") (Q "1/3" "-2/7"))
  == ("1.0e30", "-2.7142857142857144", .gt, .lt)
#guard N (mulGaussianRatPrecRound (C "1e30" "-3") (Q "1/3" "-2/7"))
  == ("3.333333333333333e29", "-2.857142857142857e29", .lt, .gt)
#guard N (divGaussianRatPrecRound (C "1e30" "-3") (Q "1/3" "-2/7"))
  == ("1.7294117647058825e30", "1.4823529411764705e30", .gt, .lt)
#guard N (gaussianRatDivPrecRound (Q "1/3" "-2/7") (C "1e30" "-3"))
  == ("3.3333333333333333e-31", "-2.857142857142857e-31", .gt, .lt)
#guard N (addMulGaussianRatPrecRound (C "0.1" "-7.5") (C "1e30" "-3") (Q "1/3" "-2/7"))
  == ("3.333333333333333e29", "-2.857142857142857e29", .lt, .gt)
#guard N (subMulGaussianRatPrecRound (C "0.1" "-7.5") (C "1e30" "-3") (Q "1/3" "-2/7"))
  == ("-3.333333333333333e29", "2.857142857142857e29", .gt, .lt)
#guard N (addGaussianRatPrecRound (C "1e30" "-3") (Q "0" "5/6"))
  == ("1.0e30", "-2.1666666666666665", .eq, .gt)
#guard N (subGaussianRatPrecRound (C "1e30" "-3") (Q "0" "5/6"))
  == ("1.0e30", "-3.8333333333333335", .eq, .lt)
#guard N (mulGaussianRatPrecRound (C "1e30" "-3") (Q "0" "5/6"))
  == ("2.5", "8.333333333333334e29", .eq, .gt)
#guard N (divGaussianRatPrecRound (C "1e30" "-3") (Q "0" "5/6"))
  == ("-3.6", "-1.2e30", .lt, .gt)
#guard N (gaussianRatDivPrecRound (Q "0" "5/6") (C "1e30" "-3"))
  == ("-2.5e-60", "8.333333333333333e-31", .lt, .lt)
#guard N (addMulGaussianRatPrecRound (C "0.1" "-7.5") (C "1e30" "-3") (Q "0" "5/6"))
  == ("2.6", "8.333333333333334e29", .gt, .gt)
#guard N (subMulGaussianRatPrecRound (C "0.1" "-7.5") (C "1e30" "-3") (Q "0" "5/6"))
  == ("-2.4", "-8.333333333333334e29", .gt, .lt)
#guard N (addGaussianRatPrecRound (C "1e30" "-3") (Q "-12345/1001" "22/1001"))
  == ("1.0e30", "-2.978021978021978", .gt, .lt)
#guard N (subGaussianRatPrecRound (C "1e30" "-3") (Q "-12345/1001" "22/1001"))
  == ("1.0e30", "-3.021978021978022", .lt, .gt)
#guard N (mulGaussianRatPrecRound (C "1e30" "-3") (Q "-12345/1001" "22/1001"))
  == ("-1.2332667332667332e31", "2.1978021978021977e28", .gt, .lt)
#guard N (divGaussianRatPrecRound (C "1e30" "-3") (Q "-12345/1001" "22/1001"))
  == ("-8.108520218395192e28", "-1.4450177788958624e26", .lt, .gt)
#guard N (gaussianRatDivPrecRound (Q "-12345/1001" "22/1001") (C "1e30" "-3"))
  == ("-1.2332667332667332e-29", "2.1978021978021976e-32", .gt, .lt)
#guard N (addMulGaussianRatPrecRound (C "0.1" "-7.5") (C "1e30" "-3") (Q "-12345/1001" "22/1001"))
  == ("-1.2332667332667332e31", "2.1978021978021977e28", .gt, .lt)
#guard N (subMulGaussianRatPrecRound (C "0.1" "-7.5") (C "1e30" "-3") (Q "-12345/1001" "22/1001"))
  == ("1.2332667332667332e31", "-2.1978021978021977e28", .lt, .gt)

/-! ## Absolute value and argument -/

#guard DR (absGaussianRatPrecRound (Q "1/3" "-2/7") 53 .Nearest) == ("0.4390259265377565", .lt)
#guard DR (argGaussianRatPrecRound (Q "1/3" "-2/7") 53 .Nearest) == ("-0.7086262721276703", .gt)
#guard DR (absGaussianRatPrecRound (Q "0" "5/6") 53 .Nearest) == ("0.8333333333333334", .gt)
#guard DR (argGaussianRatPrecRound (Q "0" "5/6") 53 .Nearest) == ("1.5707963267948966", .lt)
#guard DR (absGaussianRatPrecRound (Q "-12345/1001" "22/1001") 53 .Nearest) == ("12.332686916146459", .gt)
#guard DR (argGaussianRatPrecRound (Q "-12345/1001" "22/1001") 53 .Nearest) == ("3.1398105574609714", .gt)
#guard DR (absGaussianRatPrecRound (Q "-3" "0") 53 .Nearest) == ("3.0", .eq)
#guard DR (argGaussianRatPrecRound (Q "-3" "0") 53 .Nearest) == ("3.141592653589793", .lt)
#guard DR (absGaussianRatPrecRound (Q "3/5" "4/5") 53 .Nearest) == ("1.0", .eq)
#guard DR (argGaussianRatPrecRound (Q "3/5" "4/5") 53 .Nearest) == ("0.9272952180016122", .lt)
#guard DR (absGaussianRatPrecRound (Q "0" "0") 53 .Nearest) == ("0.0", .eq)
#guard DR (argGaussianRatPrecRound (Q "0" "0") 53 .Nearest) == ("0.0", .eq)
#guard
  let r := polarFormGaussianRatPrecRound (Q "3/5" "4/5") 1 10 .Nearest .Floor
  (toString r.1, toString r.2.1, r.2.2.1, r.2.2.2) == ("1.0", "0.927", .eq, .lt)

/-! ## The parts are rounded independently: `(1 + i)(1/3 + 2i/3) = −1/3 + i` -/

#guard D (mulGaussianRatPrecRound (C "1" "1") (Q "1/3" "2/3") 2 7 .Floor .Nearest)
  == ("-0.4", "1.0", .lt, .eq)
#guard D (mulGaussianRatPrecRound (C "1" "1") (Q "1/3" "2/3") 2 7 .Ceiling .Nearest)
  == ("-0.25", "1.0", .gt, .eq)

/-! ## Enormous gaps between the exponents

`(2^(10^9) + 2^(−10^9) i)·(1/3 + i/3)` has the parts `(2^(10^9) ∓ 2^(−10^9))/3`, and
`(2^(10^9) + 2^(−10^9) i)·(1/2 + i/2)` is just below and just above `2^(10^9 − 1)`. -/

private def gap : AzComplexBigExpFloat := ⟨P2 1000000000, P2 (-1000000000)⟩
private def scaled (r : Rounded) : String × String × Ordering × Ordering :=
  D (⟨r.1.re >>> AzInt.ofInt 1000000000, r.1.im >>> AzInt.ofInt 1000000000⟩, r.2)

#guard scaled (mulGaussianRatPrecRound gap (Q "1/3" "1/3") 53 53 .Nearest .Nearest)
  == ("0.3333333333333333", "0.3333333333333333", .lt, .lt)
#guard scaled (mulGaussianRatPrecRound gap (Q "1/2" "1/2") 53 53 .Nearest .Nearest)
  == ("0.5", "0.5", .gt, .lt)
#guard scaled (mulGaussianRatPrecRound gap (Q "1/2" "1/2") 53 53 .Floor .Ceiling)
  == ("0.49999999999999994", "0.5000000000000001", .lt, .gt)

/-! ## Conversions -/

#guard toString ((ofAzGaussianInt (Q "1000" "-48").num).toAzGaussianRat?).get! == "1000-48i"
#guard (ofAzGaussianInt (Q "1000" "-48").num).re.precision? == some 7
#guard (ofAzGaussianInt (Q "1000" "-48").num).im.precision? == some 2
#guard D (ofAzGaussianIntRound (Q "1000" "-48").num 3 1 .Floor .Ceiling) == ("9.0e2", "-3.0e1", .lt, .gt)
#guard N (ofAzGaussianRatRound (Q "1/3" "-2/7"))
  == ("0.3333333333333333", "-0.2857142857142857", .lt, .gt)
#guard (ofAzGaussianRat? (Q "1/3" "1")).isNone
#guard (ofAzGaussianRat? (Q "1/2" "-3/4")).map (fun z => (toString z.re, toString z.im)) == some ("0.5", "-0.8")
#guard (ofAzGaussianRat? (Q "1/2" "-3/4")).bind toAzGaussianRat? == some (Q "1/2" "-3/4")
#guard (toAzGaussianRat? ⟨inf, .zero⟩).isNone
#guard (toAzGaussianRat? zero) == some 0

/-! ## Comparisons -/

#guard eqGaussianRat (C "0.5" "-0.75") (Q "1/2" "-3/4")
#guard !eqGaussianRat (C "0.5" "-0.75") (Q "1/2" "3/4")
#guard !eqGaussianRat (C "0.3333333333333333" "0") (Q "1/3" "0")
#guard !eqGaussianRat ⟨.nan, .zero⟩ (Q "0" "0")
#guard !eqGaussianRat ⟨inf, .zero⟩ (Q "0" "0")
#guard partialCompareAbsGaussianRat (C "3" "4") (Q "-5" "0") == some .eq
#guard eqAbsGaussianRat (C "3" "4") (Q "0" "5")
#guard partialCompareAbsGaussianRat (C "3" "4") (Q "5" "1/1000000000000000000000") == some .lt
#guard partialCompareAbsGaussianRat (C "3" "4") (Q "4" "2") == some .gt
#guard partialCompareAbsGaussianRat ⟨X "5", P2 (-1000000000)⟩ (Q "3" "4") == some .gt
#guard partialCompareAbsGaussianRat zero (Q "0" "0") == some .eq
#guard partialCompareAbsGaussianRat ⟨.nan, inf⟩ (Q "3" "4") == some .gt
#guard partialCompareAbsGaussianRat ⟨.nan, .zero⟩ (Q "3" "4") == none

/-! ## Special values -/

#guard N (divGaussianRatPrecRound (C "1" "2") (Q "0" "0")) == ("NaN", "NaN", .eq, .eq)
#guard N (gaussianRatDivPrecRound (Q "1" "2") zero) == ("NaN", "NaN", .eq, .eq)
#guard N (gaussianRatDivPrecRound (Q "1/3" "2") ⟨.nan, inf⟩) == ("0.0", "0.0", .eq, .eq)
#guard N (gaussianRatDivPrecRound (Q "1/3" "2") ⟨.nan, .zero⟩) == ("NaN", "NaN", .eq, .eq)
#guard N (addGaussianRatPrecRound ⟨inf, X "1"⟩ (Q "1/3" "2")) == ("Infinity", "3.0", .eq, .eq)
#guard N (subGaussianRatPrecRound ⟨.nan, X "1"⟩ (Q "1/3" "2")) == ("NaN", "-1.0", .eq, .eq)
-- (∞ + NaN i)(1/3 + i/3) = ∞ + ∞i, as for two floats
#guard N (mulGaussianRatPrecRound ⟨inf, .nan⟩ (Q "1/3" "1/3")) == ("Infinity", "Infinity", .eq, .eq)
#guard N (mulGaussianRatPrecRound ⟨inf, .nan⟩ (Q "0" "0")) == ("NaN", "NaN", .eq, .eq)
#guard N (mulGaussianRatPrecRound ⟨inf, inf⟩ (Q "1/3" "2/3")) == ("NaN", "Infinity", .eq, .eq)
#guard N (divGaussianRatPrecRound ⟨inf, .nan⟩ (Q "1/3" "1/3")) == ("Infinity", "-Infinity", .eq, .eq)
-- infinite products are not recovered in the fused operations
#guard N (addMulGaussianRatPrecRound (C "1" "1") ⟨inf, .nan⟩ (Q "1/3" "1/3")) == ("NaN", "NaN", .eq, .eq)
#guard N (addMulGaussianRatPrecRound ⟨inf, X "1"⟩ (C "1" "1") (Q "1/3" "1/3"))
  == ("Infinity", "1.6666666666666667", .eq, .gt)
