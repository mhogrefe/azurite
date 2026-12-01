/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 4eaee87,
`lean/OAI/NumberTheory/Catalan/Estimates/FixedCanonicalBaseModAll.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow0
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow1
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow10
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow11
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow12
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow13
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow14
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow15
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow16
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow17
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow18
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow19
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow2
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow20
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow21
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow22
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow23
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow24
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow25
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow26
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow27
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow28
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow29
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow3
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow30
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow31
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow32
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow33
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow34
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow35
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow36
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow37
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow38
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow39
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow4
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow40
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow41
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow42
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow43
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow44
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow45
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow46
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow47
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow48
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow5
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow6
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow7
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow8
public import Azurite.Theory.CatalanIrrational.Determinants.FixedCanonicalBaseModRow9

@[expose] public section

namespace OAI

section

noncomputable section
namespace InternalCatalan

theorem fixedIntegerBaseCanonical_mod_eq (r : Fin 49) (k : Fin 48) :
    (fixedIntegerBaseCanonical r k : ZMod 101) = fixedLiteralBaseMod r k := by
  fin_cases r
  · exact fixedIntegerBaseCanonical_mod_row_0 k
  · exact fixedIntegerBaseCanonical_mod_row_1 k
  · exact fixedIntegerBaseCanonical_mod_row_2 k
  · exact fixedIntegerBaseCanonical_mod_row_3 k
  · exact fixedIntegerBaseCanonical_mod_row_4 k
  · exact fixedIntegerBaseCanonical_mod_row_5 k
  · exact fixedIntegerBaseCanonical_mod_row_6 k
  · exact fixedIntegerBaseCanonical_mod_row_7 k
  · exact fixedIntegerBaseCanonical_mod_row_8 k
  · exact fixedIntegerBaseCanonical_mod_row_9 k
  · exact fixedIntegerBaseCanonical_mod_row_10 k
  · exact fixedIntegerBaseCanonical_mod_row_11 k
  · exact fixedIntegerBaseCanonical_mod_row_12 k
  · exact fixedIntegerBaseCanonical_mod_row_13 k
  · exact fixedIntegerBaseCanonical_mod_row_14 k
  · exact fixedIntegerBaseCanonical_mod_row_15 k
  · exact fixedIntegerBaseCanonical_mod_row_16 k
  · exact fixedIntegerBaseCanonical_mod_row_17 k
  · exact fixedIntegerBaseCanonical_mod_row_18 k
  · exact fixedIntegerBaseCanonical_mod_row_19 k
  · exact fixedIntegerBaseCanonical_mod_row_20 k
  · exact fixedIntegerBaseCanonical_mod_row_21 k
  · exact fixedIntegerBaseCanonical_mod_row_22 k
  · exact fixedIntegerBaseCanonical_mod_row_23 k
  · exact fixedIntegerBaseCanonical_mod_row_24 k
  · exact fixedIntegerBaseCanonical_mod_row_25 k
  · exact fixedIntegerBaseCanonical_mod_row_26 k
  · exact fixedIntegerBaseCanonical_mod_row_27 k
  · exact fixedIntegerBaseCanonical_mod_row_28 k
  · exact fixedIntegerBaseCanonical_mod_row_29 k
  · exact fixedIntegerBaseCanonical_mod_row_30 k
  · exact fixedIntegerBaseCanonical_mod_row_31 k
  · exact fixedIntegerBaseCanonical_mod_row_32 k
  · exact fixedIntegerBaseCanonical_mod_row_33 k
  · exact fixedIntegerBaseCanonical_mod_row_34 k
  · exact fixedIntegerBaseCanonical_mod_row_35 k
  · exact fixedIntegerBaseCanonical_mod_row_36 k
  · exact fixedIntegerBaseCanonical_mod_row_37 k
  · exact fixedIntegerBaseCanonical_mod_row_38 k
  · exact fixedIntegerBaseCanonical_mod_row_39 k
  · exact fixedIntegerBaseCanonical_mod_row_40 k
  · exact fixedIntegerBaseCanonical_mod_row_41 k
  · exact fixedIntegerBaseCanonical_mod_row_42 k
  · exact fixedIntegerBaseCanonical_mod_row_43 k
  · exact fixedIntegerBaseCanonical_mod_row_44 k
  · exact fixedIntegerBaseCanonical_mod_row_45 k
  · exact fixedIntegerBaseCanonical_mod_row_46 k
  · exact fixedIntegerBaseCanonical_mod_row_47 k
  · exact fixedIntegerBaseCanonical_mod_row_48 k

end InternalCatalan

end

end

end OAI
