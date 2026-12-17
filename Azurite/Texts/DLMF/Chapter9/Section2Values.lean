/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section2
public import Azurite.AzBigExpFloat.Equiv.ConstantKernel
public import Azurite.AzBigExpFloat.Equiv.GammaConstantsEncl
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
# DLMF 9.2.3–9.2.6: the decimals of `Ai(0)`, `Ai′(0)`, `Bi(0)`, `Bi′(0)`

`Ai(0) = c₁ = 0.35502 80538…`, `Ai′(0) = −c₂ = −0.25881 94037…`,
`Bi(0) = √3 c₁ = 0.61492 66274…`, `Bi′(0) = √3 c₂ = 0.44828 83573…`
(`dlmf_9_2_3_decimals`–`dlmf_9_2_6_decimals`).

With `c₂ = 1/(∛3 Γ(1/3))` and `c₁ = ∛3 Γ(1/3)/(2√3 π)` (from `Γ(1/3)Γ(2/3) = 2π/√3`), the four
numbers are enclosed by `AzBigExpFloat` interval arithmetic on `gammaOneThirdEncl` (the AGM formula
for `Γ(1/3)`), `∛3`, `√3` and `π`, evaluated in the kernel.
-/

open Complex
open scoped Real

namespace Azurite.DLMF

open Azurite.AzBigExpFloat Encl

/-- `gammaOneThirdEncl` encloses `Γ(1/3)` with a positive lower end. -/
theorem isEnclPos_gammaOneThird {w : ℕ} (hw : 64 ≤ w) :
    IsEnclPos (gammaOneThirdEncl w) (Real.Gamma (1 / 3)) := by
  unfold gammaOneThirdEncl
  dsimp only
  have : NeZero (w + 32) := ⟨by omega⟩
  have hW : 2 ≤ w + 32 := by omega
  have h3 := (isEnclPos_nat (by norm_num : 0 < 3))
  have hr := h3.sqrt hW
  have hA := ((hr.add hW h3.half.encloses0).half).sqrt hW
  have hM := hA.agm (w := w + 32) (hr.sqrt hW)
  have hP := enclosesPos_pi (w := w + 32) (by omega)
  have h2 := (isEnclPos_nat (by norm_num : 0 < 2))
  have hN := ((h2.mul hW (h2.cbrt hW)).mul hW (hP.mul hW hP))
  have hE := ((hN.div hW hM).cbrt hW)
  convert hE using 1
  have hg : 0 ≤ Real.Gamma (1 / 3) := (Real.Gamma_pos_of_pos (by norm_num)).le
  symm
  apply realCbrt_eq_of_pow_three hg
  rw [gamma_one_third_cube (realCbrt_pos (by norm_num : (0 : ℝ) < 2)) (realCbrt_pow_three 2)]
  push_cast
  ring

/-- An enclosure of `∛3 Γ(1/3)`. -/
def airyCbrtGammaEncl : Encl := Encl.mul 96 (Encl.cbrt 96 (Encl.nat 3)) (gammaOneThirdEncl 64)

/-- An enclosure of `c₂ = −Ai′(0)`. -/
def airyC₂Encl : Encl := Encl.div 96 (exact one) airyCbrtGammaEncl

/-- An enclosure of `c₁ = Ai(0)`. -/
def airyC₁Encl : Encl :=
  Encl.div 96 airyCbrtGammaEncl
    (Encl.mul 96 (Encl.mul 96 (Encl.nat 2) (Encl.sqrt 96 (Encl.nat 3))) (Encl.pi 96))

/-- An enclosure of `Bi(0) = √3 c₁`. -/
def airyBiZeroEncl : Encl := Encl.mul 96 (Encl.sqrt 96 (Encl.nat 3)) airyC₁Encl

/-- An enclosure of `Bi′(0) = √3 c₂`. -/
def airyBiDZeroEncl : Encl := Encl.mul 96 (Encl.sqrt 96 (Encl.nat 3)) airyC₂Encl

theorem c₂_eq : Airy.c₂ = 1 / (realCbrt 3 * Real.Gamma (1 / 3)) := by
  rw [Airy.c₂, realCbrt_of_nonneg (by norm_num), Real.rpow_neg (by norm_num)]
  norm_num
  ring

theorem c₁_eq : Airy.c₁ = realCbrt 3 * Real.Gamma (1 / 3) / (2 * Real.sqrt 3 * π) := by
  have h := Airy.c₁_mul_c₂
  have hc : 0 < realCbrt 3 * Real.Gamma (1 / 3) :=
    mul_pos (realCbrt_pos (by norm_num)) (Real.Gamma_pos_of_pos (by norm_num))
  have hs : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  rw [c₂_eq] at h
  have e : Airy.c₁ = Airy.c₁ * (1 / (realCbrt 3 * Real.Gamma (1 / 3))) *
      (realCbrt 3 * Real.Gamma (1 / 3)) := by
    rw [mul_assoc, one_div, inv_mul_cancel₀ hc.ne', mul_one]
  rw [e, h]
  ring

theorem isEnclPos_airyCbrtGamma :
    IsEnclPos airyCbrtGammaEncl (realCbrt 3 * Real.Gamma (1 / 3)) :=
  ((isEnclPos_nat (by norm_num : 0 < 3)).cbrt (w := 96) (by norm_num)).mul (w := 96)
    (by norm_num) (isEnclPos_gammaOneThird le_rfl)

theorem isEnclPos_airyC₂ : IsEnclPos airyC₂Encl Airy.c₂ := by
  rw [c₂_eq]
  exact enclosesPos_one.div (w := 96) (by norm_num) isEnclPos_airyCbrtGamma

theorem isEnclPos_airyC₁ : IsEnclPos airyC₁Encl Airy.c₁ := by
  rw [c₁_eq]
  have h := ((isEnclPos_nat (by norm_num : 0 < 2)).mul (w := 96) (by norm_num)
    ((isEnclPos_nat (by norm_num : 0 < 3)).sqrt (w := 96) (by norm_num))).mul (w := 96)
    (by norm_num) (enclosesPos_pi (w := 96) (by norm_num))
  have := isEnclPos_airyCbrtGamma.div (w := 96) (by norm_num) h
  simpa [airyC₁Encl] using this

theorem isEnclPos_airyBiZero : IsEnclPos airyBiZeroEncl (Real.sqrt 3 * Airy.c₁) := by
  have := ((isEnclPos_nat (by norm_num : 0 < 3)).sqrt (w := 96) (by norm_num)).mul (w := 96)
    (by norm_num) isEnclPos_airyC₁
  simpa [airyBiZeroEncl] using this

theorem isEnclPos_airyBiDZero : IsEnclPos airyBiDZeroEncl (Real.sqrt 3 * Airy.c₂) := by
  have := ((isEnclPos_nat (by norm_num : 0 < 3)).sqrt (w := 96) (by norm_num)).mul (w := 96)
    (by norm_num) isEnclPos_airyC₂
  simpa [airyBiDZeroEncl] using this

set_option maxRecDepth 100000 in
theorem airyC₁_data :
    (valData airyC₁Encl.1, valData airyC₁Encl.2) =
      (some (true, 56256440701093962036464809477, 158456325028528675187087900672),
        some (true, 28128220350546981018232404743, 79228162514264337593543950336)) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem airyC₂_data :
    (valData airyC₂Encl.1, valData airyC₂Encl.2) =
      (some (true, 20505785785541500706610989647, 79228162514264337593543950336),
        some (true, 41011571571083001413221979299, 158456325028528675187087900672)) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem airyBiZero_data :
    (valData airyBiZeroEncl.1, valData airyBiZeroEncl.2) =
      (some (true, 6089938346705028403600740361, 9903520314283042199192993792),
        some (true, 24359753386820113614402961449, 39614081257132168796771975168)) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem airyBiDZero_data :
    (valData airyBiDZeroEncl.1, valData airyBiDZeroEncl.2) =
      (some (true, 17758531414840780575104532003, 39614081257132168796771975168),
        some (true, 71034125659363122300418128023, 158456325028528675187087900672)) := by
  decide +kernel

/-- **DLMF 9.2.3**: `Ai(0) = 0.35502 80538…`. -/
theorem dlmf_9_2_3_decimals :
    airyAi 0 = (Airy.c₁ : ℂ) ∧ 0.3550280538 < Airy.c₁ ∧ Airy.c₁ < 0.3550280539 := by
  refine ⟨by simp [airyAi], ?_⟩
  obtain ⟨d1, d2⟩ := Prod.mk.inj airyC₁_data
  obtain ⟨l, u⟩ := isEnclPos_airyC₁.encloses0.encloses.bounds d1 d2
  simp only [signedVal, ite_true] at l u
  exact ⟨lt_of_lt_of_le (by norm_num) l, lt_of_le_of_lt u (by norm_num)⟩

/-- **DLMF 9.2.4**: `Ai′(0) = −0.25881 94037…`. -/
theorem dlmf_9_2_4_decimals :
    airyAiD 0 = ((-Airy.c₂ : ℝ) : ℂ) ∧ -0.2588194038 < -Airy.c₂ ∧ -Airy.c₂ < -0.2588194037 := by
  refine ⟨by simp [airyAiD], ?_⟩
  obtain ⟨d1, d2⟩ := Prod.mk.inj airyC₂_data
  obtain ⟨l, u⟩ := isEnclPos_airyC₂.encloses0.encloses.bounds d1 d2
  simp only [signedVal, ite_true] at l u
  constructor
  · have : Airy.c₂ < 0.2588194038 := lt_of_le_of_lt u (by norm_num)
    linarith
  · have : 0.2588194037 < Airy.c₂ := lt_of_lt_of_le (by norm_num) l
    linarith

/-- **DLMF 9.2.5**: `Bi(0) = 0.61492 66274…`. -/
theorem dlmf_9_2_5_decimals :
    airyBi 0 = ((Real.sqrt 3 * Airy.c₁ : ℝ) : ℂ) ∧ 0.6149266274 < Real.sqrt 3 * Airy.c₁ ∧
      Real.sqrt 3 * Airy.c₁ < 0.6149266275 := by
  refine ⟨by simp [airyBi], ?_⟩
  obtain ⟨d1, d2⟩ := Prod.mk.inj airyBiZero_data
  obtain ⟨l, u⟩ := isEnclPos_airyBiZero.encloses0.encloses.bounds d1 d2
  simp only [signedVal, ite_true] at l u
  exact ⟨lt_of_lt_of_le (by norm_num) l, lt_of_le_of_lt u (by norm_num)⟩

/-- **DLMF 9.2.6**: `Bi′(0) = 0.44828 83573…`. -/
theorem dlmf_9_2_6_decimals :
    airyBiD 0 = ((Real.sqrt 3 * Airy.c₂ : ℝ) : ℂ) ∧ 0.4482883573 < Real.sqrt 3 * Airy.c₂ ∧
      Real.sqrt 3 * Airy.c₂ < 0.4482883574 := by
  refine ⟨by simp [airyBiD], ?_⟩
  obtain ⟨d1, d2⟩ := Prod.mk.inj airyBiDZero_data
  obtain ⟨l, u⟩ := isEnclPos_airyBiDZero.encloses0.encloses.bounds d1 d2
  simp only [signedVal, ite_true] at l u
  exact ⟨lt_of_lt_of_le (by norm_num) l, lt_of_le_of_lt u (by norm_num)⟩

end Azurite.DLMF
