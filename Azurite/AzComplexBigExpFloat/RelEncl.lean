/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.RecipTrigParts
public import Azurite.AzBigExpFloat.Equiv.SqrtParts
public import Azurite.AzBigExpFloat.Equiv.AtanBracket
public import Azurite.AzBigExpFloat.Equiv.LnGammaCertificate

@[expose] public section

/-!
# Enclosures with small relative errors

`RCv A x`: the enclosures `A w` of `x > 0` have positive lower ends and relative widths of order `2^(−w)`.  Such enclosures pass
through sums, products, quotients and square roots of positive numbers, whatever the exponents are (`RCv.add`, `RCv.mul`,
`RCv.div`, `RCv.sqrt`), and start from exact floats (`RCv.exact`) and from sums of floats (`RCv.sum`, `RCv.absSum`).

`RCv.toECv`, `RCv.ln` and `RCv.atan` are the enclosures of `x`, `ln x` and `arctan x` with small absolute errors.
-/

namespace Azurite.AzBigExpFloat

open Filter Topology

/-- The enclosures `A w` of `x > 0` have relative widths of order `2^(−w)`. -/
def RCv (A : ℕ → Encl) (x : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ w, 64 ≤ w → LEncl (A w) x (C * (1 / 2 : ℝ) ^ w)

theorem half_pow_le {w : ℕ} (hw : 64 ≤ w) : (1 / 2 : ℝ) ^ w ≤ 1 / 8 := by
  calc (1 / 2 : ℝ) ^ w ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 8 := by norm_num

variable {A B : ℕ → Encl} {x y : ℝ}

theorem RCv.pos (h : RCv A x) : 0 < x := by
  obtain ⟨C, -, h⟩ := h
  exact (h 64 le_rfl).pos

theorem RCv.isEncl (h : RCv A x) {w : ℕ} (hw : 64 ≤ w) : IsEncl (A w) x := by
  obtain ⟨C, -, h⟩ := h
  exact (h w hw).isEnclPos.encloses0.encloses

theorem RCv.exact {t : AzBigExpFloat} (ht : t.toVal = some (x : EReal)) (h0 : 0 < x) : RCv (fun _ => ptEncl t) x :=
  ⟨0, le_rfl, fun w _ => by rw [zero_mul]; exact LEncl.exact ht h0⟩

theorem RCv.sum {l : List AzBigExpFloat} (hl : AllFinite l) (h0 : 0 < realSum l) : RCv (sumEncl l) (realSum l) :=
  ⟨6, by norm_num, fun w hw => by
    have : NeZero w := ⟨by omega⟩
    exact LEncl_sum hl h0 w (half_pow_le hw)⟩

theorem sumEncl_spec {l : List AzBigExpFloat} (hl : AllFinite l) {w : ℕ} (hw : w ≠ 0) : IsEncl (sumEncl l w) (realSum l) := by
  have : NeZero w := ⟨hw⟩
  obtain ⟨lo, hlo, l1, -⟩ := roundVal_floor_abs w (realSum l)
  obtain ⟨hi, hhi, h1, -⟩ := roundVal_ceiling_abs w (realSum l)
  refine ⟨lo, hi, ?_, ?_, l1, h1⟩ <;> unfold sumEncl <;> dsimp only <;> rw [sumPrecRound_eq, spec_sum_of_finite hl] <;> assumption

/-- The absolute value of a sum of floats. -/
def absSumEncl (l : List AzBigExpFloat) (w : ℕ) : Encl :=
  if (sumPrecRound l w .Floor).1.isNegative then (-(sumPrecRound l w .Ceiling).1, -(sumPrecRound l w .Floor).1)
  else sumEncl l w

theorem isNegative_sum {l : List AzBigExpFloat} (hl : AllFinite l) (w : ℕ) [NeZero w] :
    (sumPrecRound l w .Floor).1.isNegative = true ↔ realSum l < 0 := by
  rw [sumPrecRound_eq, spec_sum_of_finite hl]
  rcases lt_or_ge (realSum l) 0 with h | h
  · obtain ⟨lo, hlo, l1, -⟩ := roundVal_floor_abs w (realSum l)
    have hs := toVal_sign_of_isNegative hlo
    refine ⟨fun _ => h, fun _ => ?_⟩
    by_contra hc
    have := hs.2 (by simpa using hc)
    linarith
  · obtain ⟨lo, hlo, l1⟩ := roundVal_floor_err w h
    have hs := toVal_sign_of_isNegative hlo
    refine ⟨fun hc => ?_, fun h' => absurd h' (not_lt.mpr h)⟩
    have := hs.1 hc
    linarith [l1.nonneg]

theorem RCv.absSum {l : List AzBigExpFloat} (hl : AllFinite l) (h0 : realSum l ≠ 0) : RCv (absSumEncl l) |realSum l| := by
  refine ⟨6, by norm_num, fun w hw => ?_⟩
  have : NeZero w := ⟨by omega⟩
  have hu := half_pow_le hw
  unfold absSumEncl
  rcases lt_or_gt_of_ne h0 with h | h
  · rw [ite_eq_left ((isNegative_sum hl w).mpr h), sumPrecRound_eq, sumPrecRound_eq, spec_sum_of_finite hl]
    obtain ⟨lo, hlo, l1, l2⟩ := roundVal_floor_abs w (realSum l)
    obtain ⟨hi, hhi, h1, h2⟩ := roundVal_ceiling_abs w (realSum l)
    rw [abs_of_neg h] at l2 h2 ⊢
    obtain ⟨p1, p2⟩ := round_pos_combine (lam := 0) (L := -realSum l) (H := -realSum l) (rl := -hi) (rh := -lo)
      (u := (1 / 2 : ℝ) ^ w) (by linarith) (by rw [Real.exp_zero, mul_one]) (by positivity) hu (by linarith) (by linarith)
    rw [zero_add] at p2
    exact ⟨-hi, -lo, toVal_neg_of_coe hhi, toVal_neg_of_coe hlo, p1, by linarith, by linarith, p2⟩
  · rw [ite_eq_right (fun hc => by have := (isNegative_sum hl w).mp hc; linarith), abs_of_pos h]
    exact LEncl_sum hl h w hu

theorem RCv.add (hA : RCv A x) (hB : RCv B y) : RCv (fun w => Encl.add w (A w) (B w)) (x + y) := by
  obtain ⟨C, hC, h1⟩ := hA
  obtain ⟨D, hD, h2⟩ := hB
  refine ⟨C + D + 6, by positivity, fun w hw => ?_⟩
  have : NeZero w := ⟨by omega⟩
  have hu0 : (0 : ℝ) ≤ (1 / 2) ^ w := by positivity
  refine (LEncl.add' (half_pow_le hw) ((h1 w hw).mono (lam' := (C + D) * (1 / 2) ^ w) ?_) ((h2 w hw).mono ?_)).mono (by linarith)
  · nlinarith
  · nlinarith

theorem RCv.mul (hA : RCv A x) (hB : RCv B y) : RCv (fun w => Encl.mul w (A w) (B w)) (x * y) := by
  obtain ⟨C, hC, h1⟩ := hA
  obtain ⟨D, hD, h2⟩ := hB
  refine ⟨C + D + 6, by positivity, fun w hw => ?_⟩
  have : NeZero w := ⟨by omega⟩
  exact (LEncl.mul (half_pow_le hw) (h1 w hw) (h2 w hw)).mono (by linarith)

theorem RCv.div (hA : RCv A x) (hB : RCv B y) : RCv (fun w => Encl.div w (A w) (B w)) (x / y) := by
  obtain ⟨C, hC, h1⟩ := hA
  obtain ⟨D, hD, h2⟩ := hB
  refine ⟨C + D + 6, by positivity, fun w hw => ?_⟩
  have : NeZero w := ⟨by omega⟩
  exact (LEncl.div (half_pow_le hw) (h1 w hw) (h2 w hw)).mono (by linarith)

theorem RCv.sqrt (hA : RCv A x) : RCv (fun w => Encl.sqrt w (A w)) (√x) := by
  obtain ⟨C, hC, h1⟩ := hA
  refine ⟨C + 6, by positivity, fun w hw => ?_⟩
  have : NeZero w := ⟨by omega⟩
  have hu0 : (0 : ℝ) ≤ (1 / 2) ^ w := by positivity
  refine (lencl_sqrt (half_pow_le hw) (h1 w hw)).mono ?_
  nlinarith

theorem RCv.half (hA : RCv A x) : RCv (fun w => Encl.half (A w)) (x / 2) := by
  obtain ⟨C, hC, h1⟩ := hA
  exact ⟨C, hC, fun w hw => (h1 w hw).half⟩

theorem RCv.congr (hA : RCv A x) (h : x = y) : RCv A y := h ▸ hA

theorem tendsto_mul_half_pow (C : ℝ) : Tendsto (fun w : ℕ => C * (1 / 2 : ℝ) ^ w) atTop (𝓝 0) := by
  simpa using tendsto_half_pow.const_mul C

/-- The absolute width. -/
theorem RCv.width (hA : RCv A x) : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ w, 64 ≤ w →
    ∃ lo hi : ℝ, (A w).1.toVal = some (lo : EReal) ∧ (A w).2.toVal = some (hi : EReal) ∧ 0 < lo ∧ lo ≤ x ∧ x ≤ hi ∧
      hi - lo ≤ ε w := by
  obtain ⟨C, hC, h1⟩ := hA
  refine ⟨fun w => x * (Real.exp (C * (1 / 2 : ℝ) ^ w) - 1), ?_, fun w hw => ?_⟩
  · have := (((Real.continuous_exp.tendsto 0).comp (tendsto_mul_half_pow C)).sub_const 1).const_mul x
    simpa using this
  · obtain ⟨lo, hi, hlo, hhi, p, a, b, c⟩ := h1 w hw
    refine ⟨lo, hi, hlo, hhi, p, a, b, ?_⟩
    have h2 : 0 ≤ Real.exp (C * (1 / 2 : ℝ) ^ w) - 1 := by
      have := Real.one_le_exp (show 0 ≤ C * (1 / 2 : ℝ) ^ w by positivity)
      linarith
    have := mul_le_mul_of_nonneg_right a h2
    linarith

theorem RCv.toECv (hA : RCv A x) : ECv A x := by
  obtain ⟨ε, hε, h⟩ := hA.width
  refine ⟨ε, hε, fun w hw => ?_⟩
  obtain ⟨lo, hi, hlo, hhi, -, a, b, c⟩ := h w hw
  exact ⟨lo, hi, hlo, hhi, a, b, c⟩

/-- **The logarithm.** -/
theorem RCv.ln (hA : RCv A x) : ECv (fun w => lnOfEncl (A w) w) (Real.log x) := by
  obtain ⟨C, hC, h1⟩ := hA
  refine ECv.of_eventually (ε := fun w => lnW |Real.log x| w + 5 * (C * (1 / 2 : ℝ) ^ w)) ?_ (fun w hw => ?_) ?_
  · have h2 := tendsto_lnW_add (abs_nonneg (Real.log x)) 0
    simpa using h2.add ((tendsto_mul_half_pow C).const_mul 5)
  · exact isEnclW_of_isEncl (lnOfEncl_pos (h1 w hw).isEnclPos hw)
  · filter_upwards [eventually_ge_atTop 64, (tendsto_mul_half_pow C).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with w hw hw1
    exact (h1 w hw).lnOfEncl (by positivity) hw1.le le_rfl hw

/-- The arctangent of a positive number: that of the lower end, and the width added at the upper end; `[0, x]` for
`x ≤ 2^(−w)`, since `atanBracket` has small relative errors, for which an extremely small number needs too many bits. -/
def atanOfEncl (A : ℕ → Encl) (w : ℕ) : Encl :=
  let q := A w
  if le q.2 (powerOf2 (AzInt.ofInt (-w))) then (zero, q.2) else
  let L := atanBracket q.1 (expOf q.1) w
  (L.1, (addPrecRound L.2 (subPrecRound q.2 q.1 w .Ceiling).1 w .Ceiling).1)

/-- **The arctangent.** -/
theorem RCv.atan (hA : RCv A x) : ECv (atanOfEncl A) (Real.arctan x) := by
  obtain ⟨ε, hε, h⟩ := hA.width
  have hx := hA.pos
  refine ⟨fun w => ((1 / 2 : ℝ) ^ w + 2 * ε w) + 2 * (2 + 1 + 2 * ε w) * (1 / 2 : ℝ) ^ w, ?_, fun w hw => ?_⟩
  · have := (tendsto_half_pow.add (hε.const_mul 2)).add
      ((((hε.const_mul 2).const_add (2 + 1)).const_mul 2).mul tendsto_half_pow)
    simpa using this
  have : NeZero w := ⟨by omega⟩
  have hu1 := half_pow_le hw
  have hu0 : (0 : ℝ) < (1 / 2) ^ w := by positivity
  obtain ⟨lo, hi, hlo, hhi, p, a, b, c⟩ := h w hw
  unfold atanOfEncl
  dsimp only
  by_cases hc : le (A w).2 (powerOf2 (AzInt.ofInt (-w))) = true
  · rw [ite_eq_left hc]
    have h1 := (le_eq_true_iff hhi (toVal_powerOf2 _)).mp hc
    rw [AzInt.toInt_ofInt, zpow_neg, zpow_natCast, ← inv_pow, ← one_div] at h1
    have hε0 : 0 ≤ ε w := by linarith
    have h2 := Real.arctan_le_self hx.le
    have h3 : 0 ≤ 2 * (2 + 1 + 2 * ε w) * (1 / 2 : ℝ) ^ w := by positivity
    exact ⟨0, hi, by rw [toVal_zero, EReal.coe_zero], hhi, (Real.arctan_pos.mpr hx).le, by linarith, by linarith⟩
  rw [ite_eq_right hc]
  have hf : fval (A w).1 = lo := fval_of_toVal_coe hlo
  have hn : (A w).1.isNormal = true := (isNormal_iff_isFinite_ne_zero _).mpr ⟨isFinite_of_toVal_coe hlo, fun h0 => by
    rw [h0] at hf; exact p.ne hf⟩
  have hb := abs_fval_bounds hn
  rw [hf] at hb
  obtain ⟨l, u, hl, hu, t1, t2, t3⟩ := atanBracket_spec hlo p.ne' hb.1 hb.2 w
  rw [abs_of_pos p] at t1 t2
  obtain ⟨d, hd, d1, d2⟩ := subCeiling_abs hhi hlo w
  rw [abs_of_nonneg (by linarith)] at d2
  obtain ⟨r, hr, r1, r2⟩ := addCeiling_abs hu hd w
  have e1 := Real.arctan_mono a
  have e2 := arctan_sub_arctan_le a
  have e3 := Real.arctan_lt_pi_div_two lo
  have e4 := Real.arctan_pos.mpr p
  have e5 := Real.pi_lt_d2
  have hd' : d ≤ 2 * ε w := by nlinarith
  have hs : |u + d| ≤ 2 + 1 + 2 * ε w := by
    rw [abs_le]; constructor <;> linarith
  have hs' := mul_le_mul_of_nonneg_right hs hu0.le
  exact ⟨l, r, hl, hr, t1.trans e1, by linarith, by linarith⟩

end Azurite.AzBigExpFloat
