/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Arith/Local/CycBridge.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Arith.Local.Defs
public import Azurite.Theory.OddZeta.Torsion.Tate

set_option linter.all false -- as in the upstream build

/-! # Compatibility of the finite, adelic and p-adic cyclotomic characters -/

public section

namespace OAI.NumberTheory.ZetaValues.Arith.Local

lemma cycQ_toZModPow (p : ℕ) [Fact p.Prime] (g : GQ) (n : ℕ) :
    PadicInt.toZModPow n (cycQ p g).val = (modCyc (p^n) g).val := by
  rw [modCyc_apply]
  exact cyclotomicCharacter.toZModPow ..

lemma proj_cycHat (p : Nat.Primes) (g : GQ) :
    ZHat.proj p (cycHat g) = cycQ p.val g := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [cycQ_toZModPow, ZHat.proj_apply, ← ZHat.mod_prime_pow, mod_cycHat]

lemma cycHat_apply (g : GQ) (p : Nat.Primes) :
    (cycHat g).val p = cycQ p.val g :=
  proj_cycHat p g

end OAI.NumberTheory.ZetaValues.Arith.Local
