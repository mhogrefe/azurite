/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter5.Section4TableCore
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String

@[expose] public section

/-!
# DLMF Table 5.4.1, rows 9–10

`xₙ` (the zero of `ψ`, `Γ′`) and `Γ(xₙ)` to the printed 20 decimals (`|error| < ½·10^{−20}`), certified
by kernel evaluation through `table_row` / `table_row_zero` (`Section4TableCore`).
-/

open scoped Real
open Set

namespace Azurite.DLMF

open Azurite.AzBigExpFloat

set_option maxRecDepth 100000 in
theorem table_5_4_1_psiLow_9 : psiLowCheck false (-10512533818917263418168598) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_5_4_1_psiHigh_9 : psiHighCheck false (-10512533818917263418168596) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_5_4_1_gamma_9 : gammaRowCheck 9 (-10512533818917263418168598) 20925290446526665001 20925290446526675000 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **DLMF Table 5.4.1, `n = 9`**. -/
theorem dlmf_table_5_4_1_9 :
    -8.695764163816401266495 < psiZero 9 ∧ psiZero 9 < -8.695764163816401266485 ∧
      -0.000020925290446526675 < Real.Gamma (psiZero 9) ∧ Real.Gamma (psiZero 9) < -0.000020925290446526665 := by
  obtain ⟨a, b, c, d⟩ := table_row (n := 9) (by norm_num) (L := -10512533818917263418168598) (xa := -8695764163816401266495) (xc := -8695764163816401266485)
    (ga := 20925290446526665) (gc := 20925290446526675) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    table_5_4_1_psiLow_9 (by simpa using table_5_4_1_psiHigh_9) table_5_4_1_gamma_9
  obtain ⟨hI, -⟩ := psiZero_spec (n := 9) (by norm_num)
  have hs := dlmf_5_3_F1_sign 8 (x := psiZero 9) (by push_cast at hI ⊢; linarith [hI.1])
    (by push_cast at hI ⊢; linarith [hI.2])
  norm_num at hs
  rw [abs_of_neg (by nlinarith [hs] : Real.Gamma (psiZero 9) < 0)] at c d
  norm_num at a b c d ⊢
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

set_option maxRecDepth 100000 in
theorem table_5_4_1_psiLow_10 : psiLowCheck false (-11729811352874108994377889) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_5_4_1_psiHigh_10 : psiHighCheck false (-11729811352874108994377887) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_5_4_1_gamma_10 : gammaRowCheck 10 (-11729811352874108994377889) 2157416104522845001 2157416104522855000 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **DLMF Table 5.4.1, `n = 10`**. -/
theorem dlmf_table_5_4_1_10 :
    -9.702672540001863736085 < psiZero 10 ∧ psiZero 10 < -9.702672540001863736075 ∧
      0.000002157416104522845 < Real.Gamma (psiZero 10) ∧ Real.Gamma (psiZero 10) < 0.000002157416104522855 := by
  obtain ⟨a, b, c, d⟩ := table_row (n := 10) (by norm_num) (L := -11729811352874108994377889) (xa := -9702672540001863736085) (xc := -9702672540001863736075)
    (ga := 2157416104522845) (gc := 2157416104522855) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    table_5_4_1_psiLow_10 (by simpa using table_5_4_1_psiHigh_10) table_5_4_1_gamma_10
  obtain ⟨hI, -⟩ := psiZero_spec (n := 10) (by norm_num)
  have hs := dlmf_5_3_F1_sign 9 (x := psiZero 10) (by push_cast at hI ⊢; linarith [hI.1])
    (by push_cast at hI ⊢; linarith [hI.2])
  norm_num at hs
  rw [abs_of_pos (by nlinarith [hs] : 0 < Real.Gamma (psiZero 10))] at c d
  norm_num at a b c d ⊢
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end Azurite.DLMF
