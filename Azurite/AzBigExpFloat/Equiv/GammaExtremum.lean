/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.GammaExtremum
public import Azurite.AzBigExpFloat.Equiv.Gamma
public import Azurite.AzBigExpFloat.Equiv.GammaWidth
public import Azurite.AzBigExpFloat.Equiv.BetaWidth
public import Azurite.AzBigExpFloat.Equiv.PochhammerWidth

@[expose] public section

/-!
# Equivalence: the local extrema of the Gamma function

`gammaExtremumPrecRound n p mode` is the correct rounding of `Γ(psiZeroAt n)`, the value of
`Γ` at the `n`-th real zero of `ψ` (`Theory/Transcendental/PsiZero.lean`), or `(nan, .eq)` when the
fuel runs out (`gammaExtremumPrecRound_eq_or`); `gammaExtremumPrecRoundFuel_zivSpec` adds
that every large enough fuel gives the value wherever it is no rounding boundary.

The steps: `psiZeroPoint_spec` (the certified search returns a float `c` with `|ψ(c)|` and
`|xₙ − c|` at most `2^(−V)`); `gamma_near_psiZeroAt` (`Γ(c)` is then within a factor
`1 − 2^(−2V)` of `Γ(xₙ)`); `gammaPrecRound_eq` (the computed `Γ(c)` is the correct rounding); and
`gammaExtremumCore_bounds`, which puts them together with an explicit width, and gives both
`gammaExtremumCore_spec` and the convergence `gammaExtremumCore_coreConv`.
-/

namespace Azurite.AzBigExpFloat

open Filter Topology

/-- **The point near a zero of `ψ`.** -/
theorem psiZeroPoint_spec (n V : ℕ) :
    ∃ cv : ℝ, (psiZeroPoint n V).toVal = some (cv : EReal) ∧ (n = 0 → 0 < cv ∧ cv ≤ 2) ∧
      (n ≠ 0 → cv ∈ Set.Ioo (-(n : ℝ)) (-(n : ℝ) + 1)) ∧
      |DLMF.psiR cv| ≤ (1 / 2 : ℝ) ^ V ∧ |psiZeroAt n - cv| ≤ (1 / 2 : ℝ) ^ V := by
  obtain ⟨f, hf⟩ := searchCertified_eq (psiZeroPointAt n V) (max 40 V)
    (psiZeroPointAt_exists n V _ (Nat.lt_of_lt_of_le (by norm_num) (le_max_left 40 V)))
  exact psiZeroPointAt_spec
    ((le_max_left 40 V).trans (Nat.le_mul_of_pos_right _ (by positivity))) hf

/-- The arithmetic of the bracket: `h = |Γ(xₙ)|`, `g = |Γ(c)|`, `a` the computed `|Γ(c)|`,
`t = 2^(−w)`. -/
theorem gammaExtremum_margins {h g a t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hg : 0 < g)
    (h1 : h ≤ g) (h2 : (1 - t / 4) * g ≤ h) (a1 : (1 - t / 4) * g ≤ a)
    (a2 : a ≤ (1 + t / 4) * g) :
    0 < a ∧ a - a * t ≤ h ∧ h ≤ a + a * t ∧ a ≤ 4 * h := by
  have hgt : 0 < g * t := mul_pos hg ht0
  have hgtt : 0 ≤ g * t * (1 - t) := mul_nonneg hgt.le (by linarith)
  refine ⟨by nlinarith, ?_, ?_, by nlinarith⟩
  · have := mul_le_mul_of_nonneg_right a2 (by linarith : (0 : ℝ) ≤ 1 - t)
    nlinarith
  · have := mul_le_mul_of_nonneg_right a1 (by linarith : (0 : ℝ) ≤ 1 + t)
    nlinarith

/-- The rounded ends of the bracket: the lower one is positive, and the width. -/
theorem gammaExtremum_ends {h a t lo hi : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) (ha : 0 < a)
    (hah : a ≤ 4 * h) (h1 : a - a * t ≤ lo + 2 * (a - a * t) * (t / 16))
    (h2 : hi ≤ a + a * t + 2 * (a + a * t) * (t / 16)) :
    0 < lo ∧ hi - lo ≤ 12 * h * t := by
  have hat : 0 < a * t := mul_pos ha ht0
  have hatt : 0 < a * t * t := mul_pos hat ht0
  have h3 : a * t ≤ a * (1 / 2) := mul_le_mul_of_nonneg_left ht ha.le
  have h4 : a * t ≤ 4 * h * t := mul_le_mul_of_nonneg_right hah ht0.le
  constructor <;> linarith

/-- **`gammaExtremumCore` answers with the sign and a positive enclosure of `|Γ(xₙ)|`, of
relative width `O(2^(−w))`.** -/
theorem gammaExtremumCore_bounds (n : ℕ) {w : ℕ} (hw : 1 ≤ w) :
    IsEnclPos (gammaExtremumCore n w).2
        ((if (gammaExtremumCore n w).1 then -1 else 1) * Real.Gamma (psiZeroAt n)) ∧
      AEncl (gammaExtremumCore n w).2
        ((if (gammaExtremumCore n w).1 then -1 else 1) * Real.Gamma (psiZeroAt n))
        (12 * |Real.Gamma (psiZeroAt n)| * (1 / 2 : ℝ) ^ w) := by
  obtain ⟨cv, hc, h0, h1, hψ, hxc⟩ := psiZeroPoint_spec n ((w + 3) / 2)
  obtain ⟨n1, n2, n3⟩ := gamma_near_psiZeroAt h0 h1 hψ hxc
  -- the computed value
  have hne : cv ≠ 0 ∧ ¬ (cv < 0 ∧ ∃ k : ℤ, cv = k) := by
    by_cases hn : n = 0
    · exact ⟨(h0 hn).1.ne', fun h => absurd h.1 (not_lt.mpr (h0 hn).1.le)⟩
    · have hni := DLMF.not_int_of_mem_Ioo (h1 hn)
      exact ⟨by simpa using hni 0, fun ⟨_, k, hk⟩ => hni k hk⟩
  have : NeZero (w + 3) := ⟨by omega⟩
  have : NeZero (w + 4) := ⟨by omega⟩
  have hy := gammaPrecRound_eq (psiZeroPoint n ((w + 3) / 2)) (w + 3) .Floor
  unfold liftVal at hy
  rw [hc, Option.bind_some, Spec.gamma_coe hne.1 hne.2] at hy
  obtain ⟨v, hv, hv1, hv2⟩ := roundVal_floor_abs (w + 3) (Real.Gamma cv)
  rw [← hy] at hv
  -- the quantities
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (1 / 2 : ℝ) ^ w := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht2 : t ≤ 1 / 2 := by
    rw [ht]
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hw).trans_eq (pow_one _)
  have hr2 : ((1 / 2 : ℝ) ^ ((w + 3) / 2)) ^ 2 ≤ t / 4 := by
    rw [← pow_mul, show t / 4 = (1 / 2 : ℝ) ^ (w + 2) by rw [ht, pow_add]; norm_num; ring]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have e3 : (1 / 2 : ℝ) ^ (w + 3) = t / 8 := by rw [ht, pow_add]; norm_num; ring
  have e4 : (1 / 2 : ℝ) ^ (w + 4) = t / 16 := by rw [ht, pow_add]; norm_num; ring
  rw [e3] at hv2
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = Real.Gamma cv := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.Gamma (psiZeroAt n) := ⟨_, rfl⟩
  rw [← hG] at n1 n2 n3 hv1 hv2
  rw [← hX] at n1 n2 n3
  have hG0 : G ≠ 0 := fun h => by rw [h, zero_mul] at n3; exact lt_irrefl _ n3
  have hg : 0 < |G| := abs_pos.mpr hG0
  have hdist : |v - G| ≤ |G| * (t / 4) := by
    rw [abs_le]
    constructor <;> nlinarith
  have ha1 : (1 - t / 4) * |G| ≤ |v| := by
    have := abs_sub_abs_le_abs_sub G v
    rw [abs_sub_comm] at this
    linarith
  have ha2 : |v| ≤ (1 + t / 4) * |G| := by
    have := abs_sub_abs_le_abs_sub v G
    linarith
  have hnear : (1 - t / 4) * |G| ≤ |X| :=
    (mul_le_mul_of_nonneg_right (by linarith) hg.le).trans n2
  obtain ⟨m0, m1, m2, m3⟩ := gammaExtremum_margins ht0 ht2 hg n1 hnear ha1 ha2
  -- the sign
  have hsign : (if lt (gammaPrecRound (psiZeroPoint n ((w + 3) / 2)) (w + 3) .Floor).1 zero
      then (-1 : ℝ) else 1) * X = |X| := by
    obtain ⟨d1, d2⟩ := abs_le.mp hdist
    rcases lt_or_gt_of_ne hG0 with hneg | hpos
    · have hXn : X < 0 := by
        by_contra hle
        push Not at hle
        have := mul_nonpos_of_nonpos_of_nonneg hneg.le hle
        linarith
      rw [ite_eq_left ((lt_eq_true_iff hv toVal_zero').mpr (by linarith)), abs_of_neg hXn]
      ring
    · have hXp : 0 < X := by
        by_contra hle
        push Not at hle
        have := mul_nonpos_of_nonneg_of_nonpos hpos.le hle
        linarith
      have hvp : 0 < v := by
        rw [abs_of_pos hpos] at d1
        nlinarith
      rw [ite_eq_right (fun h => absurd ((lt_eq_true_iff hv toVal_zero').mp h)
        (not_lt.mpr hvp.le)), abs_of_pos hXp, one_mul]
  -- the ends
  have ha : (gammaPrecRound (psiZeroPoint n ((w + 3) / 2)) (w + 3) .Floor).1.abs.toVal
      = some ((|v| : ℝ) : EReal) := by
    have hf := isFinite_of_toVal_coe hv
    have he := toVal_of_isFinite hf
    rw [hv, Option.some.injEq, EReal.coe_eq_coe_iff] at he
    rw [toVal_abs_of_isFinite hf, ← he]
  have hd := toVal_shiftLeft_of_toVal ha (AzInt.ofInt (-(w : ℤ)))
  rw [AzInt.toInt_ofInt, two_zpow_neg_nat, ← ht] at hd
  obtain ⟨lo, hlo, hlo1, hlo2⟩ := subFloor_abs ha hd (w + 4)
  obtain ⟨hi, hhi, hhi1, hhi2⟩ := addCeiling_abs ha hd (w + 4)
  have hsub : 0 < |v| - |v| * t := by nlinarith only [m0, ht2, ht0]
  have hadd : 0 < |v| + |v| * t := by linarith only [m0, mul_pos m0 ht0]
  rw [abs_of_pos hsub, e4] at hlo2
  rw [abs_of_pos hadd, e4] at hhi2
  obtain ⟨hlo0, hwid⟩ := gammaExtremum_ends ht0 ht2 m0 m3 hlo2 hhi2
  rw [← hX, ← ht]
  unfold gammaExtremumCore
  dsimp only
  rw [hsign]
  exact ⟨⟨lo, hi, hlo, hhi, hlo0, hlo1.trans m1, m2.trans hhi1⟩,
    ⟨lo, hi, hlo, hhi, hlo1.trans m1, m2.trans hhi1, hwid⟩⟩

/-- **`gammaExtremumCore` answers with the sign and a positive enclosure of `|Γ(xₙ)|`.** -/
theorem gammaExtremumCore_spec (n : ℕ) {w : ℕ} (hw : 1 ≤ w) {neg : Bool} {b : Encl}
    (h : some (gammaExtremumCore n w) = some (neg, b)) :
    IsEnclPos b ((if neg then -1 else 1) * Real.Gamma (psiZeroAt n)) := by
  have := (gammaExtremumCore_bounds n hw).1
  rwa [Option.some.inj h] at this

/-- **The core of `Γ(xₙ)` converges.** -/
theorem gammaExtremumCore_coreConv (n : ℕ) :
    CoreConv (fun w => some (gammaExtremumCore n w)) (Real.Gamma (psiZeroAt n)) := by
  refine ⟨fun w => 12 * |Real.Gamma (psiZeroAt n)| * (1 / 2 : ℝ) ^ w, ?_, ?_⟩
  · have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (12 * |Real.Gamma (psiZeroAt n)|)
    rwa [mul_zero] at this
  · filter_upwards [eventually_ge_atTop 1] with w hw
    exact ⟨_, _, rfl, gammaExtremumCore_bounds n hw⟩

/-- The bracket of `Γ(xₙ)` is valid, or rejected. -/
theorem gammaExtremumApprox_valid_or_none (n : ℕ) {w : ℕ} (hw : 1 ≤ w) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    (∃ lv hv : ℝ, Rounds (gammaExtremumApprox n w).1 lv ∧
        Rounds (gammaExtremumApprox n w).2 hv ∧ lv ≤ Real.Gamma (psiZeroAt n) ∧
        Real.Gamma (psiZeroAt n) ≤ hv ∧
        (lv = Real.Gamma (psiZeroAt n) → hv = Real.Gamma (psiZeroAt n))) ∨
      roundingPossible (gammaExtremumApprox n w).1 (gammaExtremumApprox n w).2 p mode = none :=
  gammaApproxOf_valid_or_none (fun _ _ hc => gammaExtremumCore_spec n hw hc) w p mode

/-- **`gammaExtremumPrecRoundFuel` is a convergent loop.** -/
theorem gammaExtremumPrecRoundFuel_zivCases (n p : ℕ) [NeZero p] (mode : RoundingMode) :
    ZivCases (fun fuel => gammaExtremumPrecRoundFuel fuel n p mode)
      (some ((Real.Gamma (psiZeroAt n) : ℝ) : EReal)) p mode := by
  refine (ZivCases.of_core (gammaExtremumCore_coreConv n)
    (fun w hw neg b hc => gammaExtremumCore_spec n (by omega) hc) p mode).congr fun fuel => ?_
  show gammaExtremumPrecRoundFuel fuel n p mode = _
  unfold gammaExtremumPrecRoundFuel
  rw [ite_eq_right (NeZero.ne p)]
  rfl

/-- **The specification of the extrema of `Γ`** (`ZivSpec`): sound at every fuel, and complete
in the limit of the fuel wherever the value is no rounding boundary.  Nothing is known about
the arithmetic nature of the extrema; the set of known values is empty (no extremum is
`0`). -/
theorem gammaExtremumPrecRoundFuel_zivSpec :
    ZivSpec (fun n : ℕ => some ((Real.Gamma (psiZeroAt n) : ℝ) : EReal))
      gammaExtremumPrecRoundFuel
      {n | ∀ v : ℝ, some ((Real.Gamma (psiZeroAt n) : ℝ) : EReal) = some (v : EReal) → v = 0}
      ∅ :=
  ZivSpec.of_zivCases fun n p _ mode => gammaExtremumPrecRoundFuel_zivCases n p mode

/-- **The extrema of `Γ` are correctly rounded, or the fuel ran out**, at every fuel. -/
theorem gammaExtremumPrecRoundFuel_eq_or (fuel n p : ℕ) [NeZero p] (mode : RoundingMode) :
    gammaExtremumPrecRoundFuel fuel n p mode
        = roundVal p mode (some ((Real.Gamma (psiZeroAt n) : ℝ) : EReal)) ∨
      gammaExtremumPrecRoundFuel fuel n p mode = (nan, .eq) :=
  (gammaExtremumPrecRoundFuel_zivCases n p mode).sound fuel

/-- **The extrema of `Γ` are correctly rounded, or the fuel ran out.** -/
theorem gammaExtremumPrecRound_eq_or (n p : ℕ) [NeZero p] (mode : RoundingMode) :
    gammaExtremumPrecRound n p mode
        = roundVal p mode (some ((Real.Gamma (psiZeroAt n) : ℝ) : EReal)) ∨
      gammaExtremumPrecRound n p mode = (nan, .eq) :=
  gammaExtremumPrecRoundFuel_eq_or (gammaFuel p) n p mode

/-- No extremum is `0`: `Γ` has no zeros. -/
theorem gamma_psiZeroAt_ne_zero (n : ℕ) : Real.Gamma (psiZeroAt n) ≠ 0 :=
  (gammaExtremumCore_coreConv n).ne_zero

end Azurite.AzBigExpFloat
