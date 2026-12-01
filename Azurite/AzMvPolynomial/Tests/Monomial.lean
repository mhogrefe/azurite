/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzMvPolynomial.Monomial

namespace Azurite
open AzPolynomial

namespace Monomial

variable {R : Type _} [Semiring R] {n : ℕ} {ord : MonomialOrder}

section CommMonoidInstance

variable {R : Type _} [CommSemiring R] [NoZeroDivisors R] [Nontrivial R]
    {n : ℕ} {ord : MonomialOrder}

end CommMonoidInstance

section Display
variable (F : Type _) [LinearOrder F] [pv : ParsableVar F n]
variable [DecidableEq R] [NeZero (1 : R)] [ParsableCoeff R]

end Display

end Monomial

namespace Monomial

variable {R : Type _} [Semiring R] [NeZero (1 : R)] {n : ℕ} {ord : MonomialOrder}

end Monomial

section MonomialGuards

private def mkMonN (c : AzInt) (hc : c ≠ 0) (v : Vector ℕ 3) : Monomial 3 AzInt :=
  ⟨⟨c, hc⟩, ⟨v⟩⟩

-- default (`IndexedVar`) display
#guard (mkMonN 5 (AzInt.ofNat_ne_zero 5) (Vector.mk #[0, 0, 0] rfl)).toChars == "5".toList
#guard (mkMonN 1 (by decide) (Vector.mk #[1, 0, 0] rfl)).toChars == "x₀".toList
#guard (mkMonN 3 (AzInt.ofNat_ne_zero 3) (Vector.mk #[1, 0, 0] rfl)).toChars == "3*x₀".toList
#guard (mkMonN (-2) (AzInt.neg_ofNat_ne_zero 2) (Vector.mk #[1, 1, 0] rfl)).toChars == "-2*x₀*x₁".toList

-- `toCharsWith (AbcVar 3)` same monomial, different naming
#guard (mkMonN 1 (by decide) (Vector.mk #[1, 0, 0] rfl)).toCharsWith (AbcVar 3) == "a".toList
#guard (mkMonN 3 (AzInt.ofNat_ne_zero 3) (Vector.mk #[1, 0, 0] rfl)).toCharsWith (AbcVar 3) == "3*a".toList
#guard (mkMonN (-2) (AzInt.neg_ofNat_ne_zero 2) (Vector.mk #[1, 1, 0] rfl)).toCharsWith (AbcVar 3) == "-2*a*b".toList

-- parse round-trip via default display
#guard (Monomial.parse (n := 3) (R := AzInt) (ord := .Degrevlex) "5".toList).map
    Monomial.toChars == some "5".toList
#guard (Monomial.parse (n := 3) (R := AzInt) (ord := .Degrevlex) "x₀".toList).map
    Monomial.toChars == some "x₀".toList
#guard (Monomial.parse (n := 3) (R := AzInt) (ord := .Degrevlex) "3*x₀".toList).map
    Monomial.toChars == some "3*x₀".toList
#guard (Monomial.parse (n := 3) (R := AzInt) (ord := .Degrevlex) "-2*x₀*x₁".toList).map
    Monomial.toChars == some "-2*x₀*x₁".toList

-- parse round-trip via `AbcVar 3`
#guard (Monomial.parseWith (n := 3) (R := AzInt) (ord := .Degrevlex) (AbcVar 3) "3*a".toList).map
    (fun m => m.toCharsWith (AbcVar 3)) == some "3*a".toList

end MonomialGuards

end Azurite
