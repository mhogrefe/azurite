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
# DLMF Table 5.4.1, rows 0–2

`xₙ` (the zero of `ψ`, `Γ′`) and `Γ(xₙ)` to the printed 20 decimals (`|error| < ½·10^{−20}`), certified
by kernel evaluation through `table_row` / `table_row_zero` (`Section4TableCore`).
-/

open scoped Real
open Set

namespace Azurite.DLMF

open Azurite.AzBigExpFloat

set_option maxRecDepth 100000 in
theorem table_5_4_1_psiLow_0 : psiLowCheck true (1767004838830965931485639) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_5_4_1_psiHigh_0 : psiHighCheck true (1767004838830965931485641) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_5_4_1_gamma_0 : gammaRowCheck 0 (1767004838830965931485639) 885603194410888700275001 885603194410888700285000 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **DLMF Table 5.4.1, `n = 0`**: `x₀ = 1.46163 21449 68362 34126`, `Γ(x₀) = 0.88560 31944 10888 70028`,
for every minimizer `x₀` of `Γ` on `(0, ∞)`. -/
theorem dlmf_table_5_4_1_zero {x₀ : ℝ} (hx₀ : 0 < x₀) (hmin : IsMinOn Real.Gamma (Ioi 0) x₀) :
    1.461632144968362341255 < x₀ ∧ x₀ < 1.461632144968362341265 ∧
      0.885603194410888700275 < Real.Gamma x₀ ∧ Real.Gamma x₀ < 0.885603194410888700285 := by
  obtain ⟨a, b, c, d⟩ := table_row_zero (L := 1767004838830965931485639) (xa := 1461632144968362341255) (xc := 1461632144968362341265)
    (ga := 885603194410888700275) (gc := 885603194410888700285) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    table_5_4_1_psiLow_0 (by simpa using table_5_4_1_psiHigh_0) table_5_4_1_gamma_0 hx₀ hmin
  norm_num at a b c d ⊢
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Figure 5.3.1 caption**: the minimum of `Γ` on `(0, ∞)` is at `x₀ = 1.46…`, `Γ(x₀) = 0.88…`. -/
theorem dlmf_5_3_F1_caption :
    ∃ x₀ : ℝ, IsMinOn Real.Gamma (Ioi 0) x₀ ∧ 1.46 < x₀ ∧ x₀ < 1.47 ∧ 0.88 < Real.Gamma x₀ ∧
      Real.Gamma x₀ < 0.89 := by
  obtain ⟨x₀, h1, -, hmin, -, -⟩ := dlmf_5_3_F1_min
  obtain ⟨a, b, c, d⟩ := dlmf_table_5_4_1_zero (by linarith) hmin
  exact ⟨x₀, hmin, by linarith, by linarith, by linarith, by linarith⟩

set_option maxRecDepth 100000 in
theorem table_5_4_1_psiLow_1 : psiLowCheck false (-609398963919914647579524) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_5_4_1_psiHigh_1 : psiHighCheck false (-609398963919914647579522) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_5_4_1_gamma_1 : gammaRowCheck 1 (-609398963919914647579524) 3544643611155005089115001 3544643611155005089125000 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **DLMF Table 5.4.1, `n = 1`**. -/
theorem dlmf_table_5_4_1_1 :
    -0.504083008264455409265 < psiZero 1 ∧ psiZero 1 < -0.504083008264455409255 ∧
      -3.544643611155005089125 < Real.Gamma (psiZero 1) ∧ Real.Gamma (psiZero 1) < -3.544643611155005089115 := by
  obtain ⟨a, b, c, d⟩ := table_row (n := 1) (by norm_num) (L := -609398963919914647579524) (xa := -504083008264455409265) (xc := -504083008264455409255)
    (ga := 3544643611155005089115) (gc := 3544643611155005089125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    table_5_4_1_psiLow_1 (by simpa using table_5_4_1_psiHigh_1) table_5_4_1_gamma_1
  obtain ⟨hI, -⟩ := psiZero_spec (n := 1) (by norm_num)
  have hs := dlmf_5_3_F1_sign 0 (x := psiZero 1) (by push_cast at hI ⊢; linarith [hI.1])
    (by push_cast at hI ⊢; linarith [hI.2])
  norm_num at hs
  rw [abs_of_neg (by nlinarith [hs] : Real.Gamma (psiZero 1) < 0)] at c d
  norm_num at a b c d ⊢
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

set_option maxRecDepth 100000 in
theorem table_5_4_1_psiLow_2 : psiLowCheck false (-1902242931330210473337555) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_5_4_1_psiHigh_2 : psiHighCheck false (-1902242931330210473337553) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_5_4_1_gamma_2 : gammaRowCheck 2 (-1902242931330210473337555) 2302407258339680135815001 2302407258339680135825000 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **DLMF Table 5.4.1, `n = 2`**. -/
theorem dlmf_table_5_4_1_2 :
    -1.573498473162390458785 < psiZero 2 ∧ psiZero 2 < -1.573498473162390458775 ∧
      2.302407258339680135815 < Real.Gamma (psiZero 2) ∧ Real.Gamma (psiZero 2) < 2.302407258339680135825 := by
  obtain ⟨a, b, c, d⟩ := table_row (n := 2) (by norm_num) (L := -1902242931330210473337555) (xa := -1573498473162390458785) (xc := -1573498473162390458775)
    (ga := 2302407258339680135815) (gc := 2302407258339680135825) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    table_5_4_1_psiLow_2 (by simpa using table_5_4_1_psiHigh_2) table_5_4_1_gamma_2
  obtain ⟨hI, -⟩ := psiZero_spec (n := 2) (by norm_num)
  have hs := dlmf_5_3_F1_sign 1 (x := psiZero 2) (by push_cast at hI ⊢; linarith [hI.1])
    (by push_cast at hI ⊢; linarith [hI.2])
  norm_num at hs
  rw [abs_of_pos (by nlinarith [hs] : 0 < Real.Gamma (psiZero 2))] at c d
  norm_num at a b c d ⊢
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end Azurite.DLMF
