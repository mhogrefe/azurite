/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
  Negation for `AzMvPolynomial`.
-/
module

public import Azurite.AzMvPolynomial.Map

@[expose] public section

namespace Azurite

variable {R : Type _} [Ring R]
         {n : ℕ} {ord : MonomialOrder}

/-- Negates an `AzMvPolynomial` by mapping negation over its coefficients. -/
instance instNegAzMvPolynomial : Neg (AzMvPolynomial n R ord) where
  neg p := AzMvPolynomial.mapZeroInjective (fun x => -x)
    (fun r => ⟨fun hr => neg_eq_zero.mp hr, fun hr => by simp [hr]⟩) p

end Azurite
