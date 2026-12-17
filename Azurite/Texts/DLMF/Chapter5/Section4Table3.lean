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
# DLMF Table 5.4.1, rows 6–8

`xₙ` (the zero of `ψ`, `Γ′`) and `Γ(xₙ)` to the printed 20 decimals (`|error| < ½·10^{−20}`), certified
by kernel evaluation through `table_row` / `table_row_zero` (`Section4TableCore`).
-/

open scoped Real
open Set

namespace Azurite.DLMF

open Azurite.AzBigExpFloat

set_option maxRecDepth 100000 in
theorem table_5_4_1_psiLow_6 : psiLowCheck false (-6851178999548400855896027) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_5_4_1_psiHigh_6 : psiHighCheck false (-6851178999548400855896025) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_5_4_1_gamma_6 : gammaRowCheck 6 (-6851178999548400855896027) 9324594482614850515001 9324594482614850525000 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **DLMF Table 5.4.1, `n = 6`**. -/
theorem dlmf_table_5_4_1_6 :
    -5.667162441556885535855 < psiZero 6 ∧ psiZero 6 < -5.667162441556885535845 ∧
      0.009324594482614850515 < Real.Gamma (psiZero 6) ∧ Real.Gamma (psiZero 6) < 0.009324594482614850525 := by
  obtain ⟨a, b, c, d⟩ := table_row (n := 6) (by norm_num) (L := -6851178999548400855896027) (xa := -5667162441556885535855) (xc := -5667162441556885535845)
    (ga := 9324594482614850515) (gc := 9324594482614850525) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    table_5_4_1_psiLow_6 (by simpa using table_5_4_1_psiHigh_6) table_5_4_1_gamma_6
  obtain ⟨hI, -⟩ := psiZero_spec (n := 6) (by norm_num)
  have hs := dlmf_5_3_F1_sign 5 (x := psiZero 6) (by push_cast at hI ⊢; linarith [hI.1])
    (by push_cast at hI ⊢; linarith [hI.2])
  norm_num at hs
  rw [abs_of_pos (by nlinarith [hs] : 0 < Real.Gamma (psiZero 6))] at c d
  norm_num at a b c d ⊢
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

set_option maxRecDepth 100000 in
theorem table_5_4_1_psiLow_7 : psiLowCheck false (-8073712211969059606856102) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_5_4_1_psiHigh_7 : psiHighCheck false (-8073712211969059606856100) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_5_4_1_gamma_7 : gammaRowCheck 7 (-8073712211969059606856102) 1397396608949767295001 1397396608949767305000 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **DLMF Table 5.4.1, `n = 7`**. -/
theorem dlmf_table_5_4_1_7 :
    -6.678418213073426742835 < psiZero 7 ∧ psiZero 7 < -6.678418213073426742825 ∧
      -0.001397396608949767305 < Real.Gamma (psiZero 7) ∧ Real.Gamma (psiZero 7) < -0.001397396608949767295 := by
  obtain ⟨a, b, c, d⟩ := table_row (n := 7) (by norm_num) (L := -8073712211969059606856102) (xa := -6678418213073426742835) (xc := -6678418213073426742825)
    (ga := 1397396608949767295) (gc := 1397396608949767305) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    table_5_4_1_psiLow_7 (by simpa using table_5_4_1_psiHigh_7) table_5_4_1_gamma_7
  obtain ⟨hI, -⟩ := psiZero_spec (n := 7) (by norm_num)
  have hs := dlmf_5_3_F1_sign 6 (x := psiZero 7) (by push_cast at hI ⊢; linarith [hI.1])
    (by push_cast at hI ⊢; linarith [hI.2])
  norm_num at hs
  rw [abs_of_neg (by nlinarith [hs] : Real.Gamma (psiZero 7) < 0)] at c d
  norm_num at a b c d ⊢
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

set_option maxRecDepth 100000 in
theorem table_5_4_1_psiLow_8 : psiLowCheck false (-9293965801862635701743961) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_5_4_1_psiHigh_8 : psiHighCheck false (-9293965801862635701743959) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_5_4_1_gamma_8 : gammaRowCheck 8 (-9293965801862635701743961) 181878444909404185001 181878444909404195000 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **DLMF Table 5.4.1, `n = 8`**. -/
theorem dlmf_table_5_4_1_8 :
    -7.687788325031626037445 < psiZero 8 ∧ psiZero 8 < -7.687788325031626037435 ∧
      0.000181878444909404185 < Real.Gamma (psiZero 8) ∧ Real.Gamma (psiZero 8) < 0.000181878444909404195 := by
  obtain ⟨a, b, c, d⟩ := table_row (n := 8) (by norm_num) (L := -9293965801862635701743961) (xa := -7687788325031626037445) (xc := -7687788325031626037435)
    (ga := 181878444909404185) (gc := 181878444909404195) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    table_5_4_1_psiLow_8 (by simpa using table_5_4_1_psiHigh_8) table_5_4_1_gamma_8
  obtain ⟨hI, -⟩ := psiZero_spec (n := 8) (by norm_num)
  have hs := dlmf_5_3_F1_sign 7 (x := psiZero 8) (by push_cast at hI ⊢; linarith [hI.1])
    (by push_cast at hI ⊢; linarith [hI.2])
  norm_num at hs
  rw [abs_of_pos (by nlinarith [hs] : 0 < Real.Gamma (psiZero 8))] at c d
  norm_num at a b c d ⊢
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end Azurite.DLMF
