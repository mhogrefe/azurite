/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Torsion/Tate.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Torsion.ZHat
public import Azurite.Theory.Schanuel.Shared.ModCyc

set_option linter.all false -- as in the upstream build

/-! # Adelic cyclotomic character -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

def cycHatVal (g : GQ) : ZHat :=
  ZHat.lift (fun n => modCyc n g) fun _ _ h => cast_modCyc h g

lemma mod_cycHatVal (n : ℕ) [NeZero n] (g : GQ) :
    ZHat.mod n (cycHatVal g) = modCyc n g :=
  ZHat.mod_lift _ _ ⟨n, NeZero.pos n⟩

/-- Adelic cyclotomic character on the absolute Galois group of ℚ. -/
def cycHat : GQ →* ZHatˣ :=
  MonoidHom.toHomUnits
    { toFun := cycHatVal
      map_one' := ZHat.eq_of_mod fun n _ => by simp [mod_cycHatVal]
      map_mul' := fun _ _ => ZHat.eq_of_mod fun n _ => by simp [mod_cycHatVal] }

lemma mod_cycHat (n : ℕ) [NeZero n] (g : GQ) :
    ZHat.mod n (cycHat g) = modCyc n g :=
  mod_cycHatVal n g

end OAI.NumberTheory.Transcendence
