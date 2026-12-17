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
# DLMF Table 5.4.1, rows 3–5

`xₙ` (the zero of `ψ`, `Γ′`) and `Γ(xₙ)` to the printed 20 decimals (`|error| < ½·10^{−20}`), certified
by kernel evaluation through `table_row` / `table_row_zero` (`Section4TableCore`).
-/

open scoped Real
open Set

namespace Azurite.DLMF

open Azurite.AzBigExpFloat

set_option maxRecDepth 100000 in
theorem table_5_4_1_psiLow_3 : psiLowCheck false (-3156167865668854039517595) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_5_4_1_psiHigh_3 : psiHighCheck false (-3156167865668854039517593) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_5_4_1_gamma_3 : gammaRowCheck 3 (-3156167865668854039517595) 888136358401241920095001 888136358401241920105000 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **DLMF Table 5.4.1, `n = 3`**. -/
theorem dlmf_table_5_4_1_3 :
    -2.610720868444144650005 < psiZero 3 ∧ psiZero 3 < -2.610720868444144649995 ∧
      -0.888136358401241920105 < Real.Gamma (psiZero 3) ∧ Real.Gamma (psiZero 3) < -0.888136358401241920095 := by
  obtain ⟨a, b, c, d⟩ := table_row (n := 3) (by norm_num) (L := -3156167865668854039517595) (xa := -2610720868444144650005) (xc := -2610720868444144649995)
    (ga := 888136358401241920095) (gc := 888136358401241920105) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    table_5_4_1_psiLow_3 (by simpa using table_5_4_1_psiHigh_3) table_5_4_1_gamma_3
  obtain ⟨hI, -⟩ := psiZero_spec (n := 3) (by norm_num)
  have hs := dlmf_5_3_F1_sign 2 (x := psiZero 3) (by push_cast at hI ⊢; linarith [hI.1])
    (by push_cast at hI ⊢; linarith [hI.2])
  norm_num at hs
  rw [abs_of_neg (by nlinarith [hs] : Real.Gamma (psiZero 3) < 0)] at c d
  norm_num at a b c d ⊢
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

set_option maxRecDepth 100000 in
theorem table_5_4_1_psiLow_4 : psiLowCheck false (-4394800012559355133155182) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_5_4_1_psiHigh_4 : psiHighCheck false (-4394800012559355133155180) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_5_4_1_gamma_4 : gammaRowCheck 4 (-4394800012559355133155182) 245127539834366250435001 245127539834366250445000 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **DLMF Table 5.4.1, `n = 4`**. -/
theorem dlmf_table_5_4_1_4 :
    -3.635293366436901097845 < psiZero 4 ∧ psiZero 4 < -3.635293366436901097835 ∧
      0.245127539834366250435 < Real.Gamma (psiZero 4) ∧ Real.Gamma (psiZero 4) < 0.245127539834366250445 := by
  obtain ⟨a, b, c, d⟩ := table_row (n := 4) (by norm_num) (L := -4394800012559355133155182) (xa := -3635293366436901097845) (xc := -3635293366436901097835)
    (ga := 245127539834366250435) (gc := 245127539834366250445) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    table_5_4_1_psiLow_4 (by simpa using table_5_4_1_psiHigh_4) table_5_4_1_gamma_4
  obtain ⟨hI, -⟩ := psiZero_spec (n := 4) (by norm_num)
  have hs := dlmf_5_3_F1_sign 3 (x := psiZero 4) (by push_cast at hI ⊢; linarith [hI.1])
    (by push_cast at hI ⊢; linarith [hI.2])
  norm_num at hs
  rw [abs_of_pos (by nlinarith [hs] : 0 < Real.Gamma (psiZero 4))] at c d
  norm_num at a b c d ⊢
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

set_option maxRecDepth 100000 in
theorem table_5_4_1_psiLow_5 : psiLowCheck false (-5625419274977071029195283) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_5_4_1_psiHigh_5 : psiHighCheck false (-5625419274977071029195281) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_5_4_1_gamma_5 : gammaRowCheck 5 (-5625419274977071029195283) 52779639587319400755001 52779639587319400765000 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **DLMF Table 5.4.1, `n = 5`**. -/
theorem dlmf_table_5_4_1_5 :
    -4.653237761743142441715 < psiZero 5 ∧ psiZero 5 < -4.653237761743142441705 ∧
      -0.052779639587319400765 < Real.Gamma (psiZero 5) ∧ Real.Gamma (psiZero 5) < -0.052779639587319400755 := by
  obtain ⟨a, b, c, d⟩ := table_row (n := 5) (by norm_num) (L := -5625419274977071029195283) (xa := -4653237761743142441715) (xc := -4653237761743142441705)
    (ga := 52779639587319400755) (gc := 52779639587319400765) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    table_5_4_1_psiLow_5 (by simpa using table_5_4_1_psiHigh_5) table_5_4_1_gamma_5
  obtain ⟨hI, -⟩ := psiZero_spec (n := 5) (by norm_num)
  have hs := dlmf_5_3_F1_sign 4 (x := psiZero 5) (by push_cast at hI ⊢; linarith [hI.1])
    (by push_cast at hI ⊢; linarith [hI.2])
  norm_num at hs
  rw [abs_of_neg (by nlinarith [hs] : Real.Gamma (psiZero 5) < 0)] at c d
  norm_num at a b c d ⊢
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end Azurite.DLMF
