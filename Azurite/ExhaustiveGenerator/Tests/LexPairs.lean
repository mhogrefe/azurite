/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.LexPairs

namespace Azurite

open ExhaustiveGenerator

-- (a) first 6: (0,F),(0,T),(1,F),(1,T),(2,F),(2,T).
#guard (@firstN _ natBoolLex 6).map (fun p => (p.fst.toNat, p.snd))
  = [(0, false), (0, true), (1, false), (1, true), (2, false), (2, true)]

-- (b) all 4: (F,F),(F,T),(T,F),(T,T); then none, so length caps at 4.
#guard (@firstN _ boolBoolLex 10).map (fun p => (p.fst, p.snd))
  = [(false, false), (false, true), (true, false), (true, true)]
#guard (@firstN _ boolBoolLex 10).length == 4

/-! The same enumerations via the `ExhaustiveGenerator (LexPair ·) ·` INSTANCE
(resolved by `inferInstance`, no explicit builder arguments), confirming the
instance produces the identical lexicographic order. -/

-- Instance-resolved `Bool` lex `Bool`: same 4 elements as `boolBoolLex`.
#guard (firstN (LexPair Bool Bool) 10).map (fun p => (p.fst, p.snd))
  = [(false, false), (false, true), (true, false), (true, true)]
#guard (firstN (LexPair Bool Bool) 10).length == 4

-- Instance-resolved infinite-first `AzNat` lex `Bool` (radix from `FiniteGenerator Bool`).
#guard (firstN (LexPair AzNat Bool) 6).map (fun p => (p.fst.toNat, p.snd))
  = [(0, false), (0, true), (1, false), (1, true), (2, false), (2, true)]

-- Instance-resolved `Ordering` lex `Bool`: 3 * 2 = 6 elements, last fastest.
#guard (firstN (LexPair Ordering Bool) 10).map (fun p => (p.fst, p.snd))
  = [(.lt, false), (.lt, true), (.eq, false), (.eq, true), (.gt, false), (.gt, true)]

/-! Components whose old `Fintype`-based instances were NONCOMPUTABLE (the
`fintypeOfBounded`-derived `RoundingMode`/`UIntX` instances): with the bound now
a `FiniteGenerator` literal, these must genuinely `#eval`. -/

-- Instance-resolved `Bool` lex `RoundingMode`: all 2 * 5 = 10 elements.
#guard (firstN (LexPair Bool RoundingMode) 12).map (fun p => (p.fst, p.snd))
  = [(false, .Down), (false, .Up), (false, .Floor), (false, .Ceiling), (false, .Nearest),
     (true, .Down), (true, .Up), (true, .Floor), (true, .Ceiling), (true, .Nearest)]
#guard (firstN (LexPair Bool RoundingMode) 12).length == 10

-- Instance-resolved infinite-first `AzNat` lex `UInt8` (radix `2^8`).
#guard (firstN (LexPair AzNat UInt8) 5).map (fun p => (p.fst.toNat, p.snd.toNat))
  = [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)]

end Azurite
