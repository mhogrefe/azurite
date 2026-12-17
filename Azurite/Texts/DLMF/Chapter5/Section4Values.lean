/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section2Values
public import Azurite.Texts.DLMF.DecimalCheck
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
# DLMF 5.4.6–5.4.10: the decimals of `Γ(1/2)`, `Γ(1/3)`, `Γ(2/3)`, `Γ(1/4)`, `Γ(3/4)`

`Γ(1/2) = √π`; `Γ(1/3)` and `Γ(1/4)` by the AGM formulas of `GammaConstants` (`gammaOneThirdEncl`,
`gammaOneQuarterEncl`); `Γ(2/3) = 2π/(√3 Γ(1/3))` and `Γ(3/4) = √2 π/Γ(1/4)` by reflection. Each is
enclosed with `AzBigExpFloat` interval arithmetic at 128 bits, evaluated in the kernel, and the
printed (truncated) 20 decimals are read off with `enclIn_spec`.
-/

open scoped Real

namespace Azurite.DLMF

open Azurite.AzBigExpFloat Encl

/-- `gammaOneQuarterEncl` encloses `Γ(1/4)` with a positive lower end. -/
theorem isEnclPos_gammaOneQuarter {w : ℕ} (hw : 64 ≤ w) :
    IsEnclPos (gammaOneQuarterEncl w) (Real.Gamma (1 / 4)) := by
  unfold gammaOneQuarterEncl
  dsimp only
  have : NeZero (w + 32) := ⟨by omega⟩
  have hW : 2 ≤ w + 32 := by omega
  have hM := (enclosesPos_one.agm (w := w + 32) ((isEnclPos_nat (by norm_num : 0 < 2)).sqrt hW))
  have hT := (isEnclPos_nat (by norm_num : 0 < 2)).mul hW (enclosesPos_pi (w := w + 32) (by omega))
  have hE := (((hT.mul hW (hT.sqrt hW)).div hW hM).sqrt hW)
  convert hE using 1
  have hg : 0 ≤ Real.Gamma (1 / 4) := (Real.Gamma_pos_of_pos (by norm_num)).le
  rw [← Real.sqrt_sq hg, gamma_one_quarter_sq]
  norm_num

theorem gamma_two_thirds_eq : Real.Gamma (2 / 3) = 2 * π / (Real.sqrt 3 * Real.Gamma (1 / 3)) := by
  have h := Real.Gamma_mul_Gamma_one_sub (1 / 3)
  rw [show π * (1 / 3) = π / 3 by ring, Real.sin_pi_div_three,
    show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at h
  have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hg := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)).ne'
  field_simp
  rw [mul_comm] at h
  field_simp at h
  linarith

theorem gamma_three_quarters_eq : Real.Gamma (3 / 4) = Real.sqrt 2 * π / Real.Gamma (1 / 4) := by
  have h := Real.Gamma_mul_Gamma_one_sub (1 / 4)
  rw [show π * (1 / 4) = π / 4 by ring, Real.sin_pi_div_four,
    show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at h
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hg := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4)).ne'
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  field_simp
  rw [mul_comm] at h
  field_simp at h
  have e : Real.Gamma (3 / 4) * Real.Gamma (1 / 4) * Real.sqrt 2 = Real.sqrt 2 * π * Real.sqrt 2 := by
    rw [h]
    calc π * 2 = π * (Real.sqrt 2 * Real.sqrt 2) := by rw [h2]
      _ = Real.sqrt 2 * π * Real.sqrt 2 := by ring
  exact mul_right_cancel₀ hs.ne' e

/-- An enclosure of `Γ(1/2) = √π`. -/
def gammaHalfEncl : Encl := Encl.sqrt 128 (Encl.pi 128)

/-- An enclosure of `Γ(2/3) = 2π/(√3 Γ(1/3))`. -/
def gammaTwoThirdsEncl : Encl :=
  Encl.div 128 (Encl.mul 128 (Encl.nat 2) (Encl.pi 128))
    (Encl.mul 128 (Encl.sqrt 128 (Encl.nat 3)) (gammaOneThirdEncl 128))

/-- An enclosure of `Γ(3/4) = √2 π/Γ(1/4)`. -/
def gammaThreeQuartersEncl : Encl :=
  Encl.div 128 (Encl.mul 128 (Encl.sqrt 128 (Encl.nat 2)) (Encl.pi 128)) (gammaOneQuarterEncl 128)

theorem isEncl_gammaHalf : IsEncl gammaHalfEncl (Real.Gamma (1 / 2)) := by
  rw [Real.Gamma_one_half_eq]
  exact ((enclosesPos_pi (w := 128) (by norm_num)).sqrt (w := 128) (by norm_num)).encloses0.encloses

theorem isEncl_gammaTwoThirds : IsEncl gammaTwoThirdsEncl (Real.Gamma (2 / 3)) := by
  rw [gamma_two_thirds_eq]
  have hN := (isEnclPos_nat (by norm_num : 0 < 2)).mul (w := 128) (by norm_num)
    (enclosesPos_pi (w := 128) (by norm_num))
  have hD := ((isEnclPos_nat (by norm_num : 0 < 3)).sqrt (w := 128) (by norm_num)).mul (w := 128)
    (by norm_num) (isEnclPos_gammaOneThird (w := 128) (by norm_num))
  have := (hN.div (w := 128) (by norm_num) hD).encloses0.encloses
  simpa [gammaTwoThirdsEncl] using this

theorem isEncl_gammaThreeQuarters : IsEncl gammaThreeQuartersEncl (Real.Gamma (3 / 4)) := by
  rw [gamma_three_quarters_eq]
  have hN := ((isEnclPos_nat (by norm_num : 0 < 2)).sqrt (w := 128) (by norm_num)).mul (w := 128)
    (by norm_num) (enclosesPos_pi (w := 128) (by norm_num))
  have := (hN.div (w := 128) (by norm_num) (isEnclPos_gammaOneQuarter (w := 128) (by norm_num))
    ).encloses0.encloses
  simpa [gammaThreeQuartersEncl] using this

set_option maxRecDepth 100000 in
theorem gammaHalf_check :
    enclIn gammaHalfEncl 177245385090551602729 177245385090551602730 20 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem gammaOneThird_check :
    enclIn (gammaOneThirdEncl 128) 267893853470774763365 267893853470774763366 20 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem gammaTwoThirds_check :
    enclIn gammaTwoThirdsEncl 135411793942640041694 135411793942640041695 20 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem gammaOneQuarter_check :
    enclIn (gammaOneQuarterEncl 128) 362560990822190831193 362560990822190831194 20 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem gammaThreeQuarters_check :
    enclIn gammaThreeQuartersEncl 122541670246517764512 122541670246517764513 20 = true := by
  decide +kernel

/-- **DLMF 5.4.6**: `Γ(1/2) = π^{1/2} = 1.77245 38509 05516 02729…`. -/
theorem dlmf_5_4_6_decimals :
    Real.Gamma (1 / 2) = Real.sqrt π ∧ 1.77245385090551602729 < Real.Gamma (1 / 2) ∧
      Real.Gamma (1 / 2) < 1.77245385090551602730 := by
  obtain ⟨l, u⟩ := enclIn_spec isEncl_gammaHalf gammaHalf_check
  exact ⟨Real.Gamma_one_half_eq, by norm_num at l ⊢; linarith, by norm_num at u ⊢; linarith⟩

/-- **DLMF 5.4.7**: `Γ(1/3) = 2.67893 85347 07747 63365…`. -/
theorem dlmf_5_4_7 : 2.67893853470774763365 < Real.Gamma (1 / 3) ∧
    Real.Gamma (1 / 3) < 2.67893853470774763366 := by
  obtain ⟨l, u⟩ := enclIn_spec (gammaOneThirdEncl_spec (w := 128) (by norm_num)) gammaOneThird_check
  exact ⟨by norm_num at l ⊢; linarith, by norm_num at u ⊢; linarith⟩

/-- **DLMF 5.4.8**: `Γ(2/3) = 1.35411 79394 26400 41694…`. -/
theorem dlmf_5_4_8 : 1.35411793942640041694 < Real.Gamma (2 / 3) ∧
    Real.Gamma (2 / 3) < 1.35411793942640041695 := by
  obtain ⟨l, u⟩ := enclIn_spec isEncl_gammaTwoThirds gammaTwoThirds_check
  exact ⟨by norm_num at l ⊢; linarith, by norm_num at u ⊢; linarith⟩

/-- **DLMF 5.4.9**: `Γ(1/4) = 3.62560 99082 21908 31193…`. -/
theorem dlmf_5_4_9 : 3.62560990822190831193 < Real.Gamma (1 / 4) ∧
    Real.Gamma (1 / 4) < 3.62560990822190831194 := by
  obtain ⟨l, u⟩ := enclIn_spec (gammaOneQuarterEncl_spec (w := 128) (by norm_num))
    gammaOneQuarter_check
  exact ⟨by norm_num at l ⊢; linarith, by norm_num at u ⊢; linarith⟩

/-- **DLMF 5.4.10**: `Γ(3/4) = 1.22541 67024 65177 64512…`. -/
theorem dlmf_5_4_10 : 1.22541670246517764512 < Real.Gamma (3 / 4) ∧
    Real.Gamma (3 / 4) < 1.22541670246517764513 := by
  obtain ⟨l, u⟩ := enclIn_spec isEncl_gammaThreeQuarters gammaThreeQuarters_check
  exact ⟨by norm_num at l ⊢; linarith, by norm_num at u ⊢; linarith⟩

end Azurite.DLMF
