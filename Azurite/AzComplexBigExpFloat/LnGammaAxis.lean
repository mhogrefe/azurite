/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.LnGammaNear
public import Azurite.AzBigExpFloat.Equiv.Atan2

@[expose] public section

/-!
# An integer multiple of `π`

`piIntPrecRound k p mode` is `π k` for an integer `k`, correctly rounded (`piIntPrecRound_eq`): the imaginary part of `ln Γ` on the
negative real axis, `π ⌊x⌋`.  The loop is a certified one, `π k` being irrational for `k ≠ 0`; its bracket is the enclosure `piInt`
at a precision raised by the bits of `k` (`piInt_aencl`: its width is at most `48 |k| 2^(−V)`).
-/

namespace Azurite.AzBigExpFloat

/-- **The width of the enclosure of `π k`.** -/
theorem piInt_aencl {V : ℕ} (hV : 64 ≤ V) (k : AzInt) :
    AEncl (piInt V k) (Real.pi * k.toInt) (48 * |(k.toInt : ℝ)| * (1 / 2 : ℝ) ^ V) := by
  have hu : (1 / 2 : ℝ) ^ V ≤ 1 / 4096 := half_pow_le_4096 hV
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V := by positivity
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_lt_four
  have ha : AEncl (ptEncl (ofAzInt k)) (k.toInt : ℝ) 0 := AEncl.exact (toVal_ofAzInt k)
  have hb0 := (LEncl.pi hV).toA (by positivity) (by linarith)
  have hb : AEncl (Encl.pi V) Real.pi (2 * Real.pi * (3 * (1 / 2 : ℝ) ^ V)) := by
    obtain ⟨l, u, hl, hu', -, a1, a2, a3⟩ := hb0
    exact ⟨l, u, hl, hu', a1, a2, a3⟩
  have h := AEncl.mulAny (by omega : V ≠ 0) ha hb (Bx := |(k.toInt : ℝ)|) (By := 5) (by linarith)
    (by rw [abs_of_pos hπ]; nlinarith)
  rw [mul_comm] at h
  refine h.mono ?_
  have hk := abs_nonneg (k.toInt : ℝ)
  nlinarith [mul_nonneg (mul_nonneg hk hu0) (sub_nonneg.mpr hπ4.le)]

/-- The bracket of `π k` as a pair of `Roundable`s. -/
def piIntApprox (k : AzInt) (w : ℕ) : Roundable × Roundable :=
  enclApprox false (piInt (w + 64 + (k.abs.toNat.log2 + 1)) k)

theorem piIntApprox_spec (k : AzInt) (w : ℕ) :
    ∃ lv hv : ℝ, Rounds (piIntApprox k w).1 lv ∧ Rounds (piIntApprox k w).2 hv ∧ lv ≤ Real.pi * k.toInt ∧
      Real.pi * k.toInt ≤ hv ∧ hv - lv ≤ (1 / 2 : ℝ) ^ w := by
  obtain ⟨l, h, hl, hh, a1, a2, a3⟩ := piInt_aencl (V := w + 64 + (k.abs.toNat.log2 + 1)) (by omega) k
  obtain ⟨lv, hv, r1, r2, b1, b2, b3⟩ := enclApprox_spec false hl hh a1 a2
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at b1 b2
  refine ⟨lv, hv, r1, r2, b1, b2, ?_⟩
  rw [b3]
  refine a3.trans ?_
  have hk : |(k.toInt : ℝ)| < (2 : ℝ) ^ (k.abs.toNat.log2 + 1) := by
    have h1 : |(k.toInt : ℝ)| = (k.abs.toNat : ℝ) := by
      rw [← AzInt.toNat_abs, Nat.cast_natAbs, Int.cast_abs]
    rw [h1]
    exact_mod_cast Nat.lt_log2_self
  have e : (1 / 2 : ℝ) ^ (w + 64 + (k.abs.toNat.log2 + 1))
      = (1 / 2 : ℝ) ^ w * (1 / 2 : ℝ) ^ 64 * (1 / 2 : ℝ) ^ (k.abs.toNat.log2 + 1) := by rw [pow_add, pow_add]
  have hp : (2 : ℝ) ^ (k.abs.toNat.log2 + 1) * (1 / 2 : ℝ) ^ (k.abs.toNat.log2 + 1) = 1 := by
    rw [← mul_pow]; norm_num
  have hw0 : (0 : ℝ) < (1 / 2 : ℝ) ^ w := by positivity
  have hs0 : (0 : ℝ) < (1 / 2 : ℝ) ^ (k.abs.toNat.log2 + 1) := by positivity
  have h64 : (1 / 2 : ℝ) ^ 64 ≤ 1 / 48 := by norm_num
  rw [e]
  calc 48 * |(k.toInt : ℝ)| * ((1 / 2 : ℝ) ^ w * (1 / 2 : ℝ) ^ 64 * (1 / 2 : ℝ) ^ (k.abs.toNat.log2 + 1))
      ≤ 48 * (2 : ℝ) ^ (k.abs.toNat.log2 + 1) * ((1 / 2 : ℝ) ^ w * (1 / 2 : ℝ) ^ 64 * (1 / 2 : ℝ) ^ (k.abs.toNat.log2 + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (1 / 2 : ℝ) ^ w * (48 * (1 / 2 : ℝ) ^ 64) * ((2 : ℝ) ^ (k.abs.toNat.log2 + 1) * (1 / 2 : ℝ) ^ (k.abs.toNat.log2 + 1)) := by
        ring
    _ ≤ (1 / 2 : ℝ) ^ w := by rw [hp, mul_one]; nlinarith

theorem irrational_pi_mul_int {k : AzInt} (hk : k ≠ 0) : Irrational (Real.pi * k.toInt) :=
  irrational_pi.mul_intCast fun h => hk (AzInt.toInt_injective (by rw [h]; rfl))

/-- The Ziv certificate for `π k`, `k ≠ 0`. -/
theorem piIntApprox_isSome_exists {k : AzInt} (hk : k ≠ 0) (p : ℕ) [NeZero p] (mode : RoundingMode) (w₀ : ℕ) (hw₀ : 0 < w₀) :
    ∃ f : ℕ, (roundingPossible (piIntApprox k (w₀ * 2 ^ f)).1 (piIntApprox k (w₀ * 2 ^ f)).2 p mode).isSome = true :=
  exists_isSome_of_irrational_threshold p mode (piIntApprox k) (irrational_pi_mul_int hk) (fun w => (1 / 2 : ℝ) ^ w)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) 0 (fun w _ => piIntApprox_spec k w) w₀ hw₀

/-- **`π k`** rounded to precision `p` with `mode`, and the comparison with the exact value (`(nan, .eq)` for `p = 0`). -/
def piIntPrecRound (k : AzInt) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if hp : p = 0 then (nan, .eq)
  else if hk : k = 0 then (zero, .eq)
  else
    haveI : NeZero p := ⟨hp⟩
    zivLoopCertified (piIntApprox k) p mode (p + zivGuardBits)
      (piIntApprox_isSome_exists hk p mode (p + zivGuardBits) (by unfold zivGuardBits; omega))

/-- **`piIntPrecRound` is correctly rounded.** -/
theorem piIntPrecRound_eq (k : AzInt) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    piIntPrecRound k p mode = roundVal p mode (some ((Real.pi * k.toInt : ℝ) : EReal)) := by
  unfold piIntPrecRound
  rw [dite_eq_right (NeZero.ne p)]
  by_cases hk : k = 0
  · rw [dite_eq_left hk, hk]
    have : ((Real.pi * ((0 : AzInt).toInt : ℝ) : ℝ) : EReal) = 0 := by
      rw [show (0 : AzInt).toInt = 0 from rfl]; simp
    rw [this, roundVal_zero]
  · rw [dite_eq_right hk]
    exact zivLoopCertified_eq_threshold' p mode _ _ (not_mem_floatSet_of_irrational p (irrational_pi_mul_int hk)) _
      (by unfold zivGuardBits; omega)
      (fun w _ => by
        obtain ⟨lv, hv', hl, hh, hlo, hhi, -⟩ := piIntApprox_spec k w
        exact ⟨lv, hv', hl, hh, hlo, hhi⟩) _

end Azurite.AzBigExpFloat
