/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.NearRound
public import Azurite.AzBigExpFloat.Equiv.Interval
public import Azurite.AzBigExpFloat.Equiv.DirectedRounding
public import Azurite.AzBigExpFloat.Equiv.NegRound
public import Azurite.AzBigExpFloat.Equiv.Compare
public import Azurite.AzBigExpFloat.Equiv.LambertWBracket

@[expose] public section

/-!
# Equivalence: rounding a value that is extremely close to a simple one

`nearFactor?_eq`, `nearSigned?_eq`: when the tests of `NearRound.lean` answer, they answer with the
correct rounding.
-/

namespace Azurite.AzBigExpFloat

/-! ### The rounding tests -/

theorem toVal_neg_coe {a : AzBigExpFloat} {av : ℝ} (ha : a.toVal = some (av : EReal)) :
    (-a).toVal = some ((-av : ℝ) : EReal) := by
  rw [toVal_neg, ha, Option.map_some, EReal.coe_neg]

/-- Negating the rounding of `v` in the opposite mode rounds `−v`. -/
theorem negResult_roundVal (p : ℕ) [NeZero p] (mode : RoundingMode) (v : ℝ) :
    negResult (roundVal p (-mode) (some (v : EReal)))
      = roundVal p mode (some ((-v : ℝ) : EReal)) :=
  (roundVal_neg p mode v).symm

theorem roundUpTo?_eq {lo hi : AzBigExpFloat} {lv hv v : ℝ} (hl : lo.toVal = some (lv : EReal))
    (hh : hi.toVal = some (hv : EReal)) (h1 : lv < v) (h2 : v ≤ hv) {p : ℕ} [NeZero p]
    {mode : RoundingMode} {r : AzBigExpFloat × Ordering} (h : roundUpTo? lo hi p mode = some r) :
    r = roundVal p mode (some (v : EReal)) := by
  have hR1 := rounds_setPrecRound (isFinite_of_toVal_coe hl)
  rw [fval_of_toVal_coe hl] at hR1
  have hR2 := rounds_setPrecRound (isFinite_of_toVal_coe hh)
  rw [fval_of_toVal_coe hh] at hR2
  exact roundingPossible_eq p mode hR1 hR2 h1.le h2 (fun h => absurd h h1.ne) h

theorem roundDownTo?_eq {lo hi : AzBigExpFloat} {lv hv v : ℝ} (hl : lo.toVal = some (lv : EReal))
    (hh : hi.toVal = some (hv : EReal)) (h1 : lv ≤ v) (h2 : v < hv) {p : ℕ} [NeZero p]
    {mode : RoundingMode} {r : AzBigExpFloat × Ordering} (h : roundDownTo? lo hi p mode = some r) :
    r = roundVal p mode (some (v : EReal)) := by
  obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
  rw [roundUpTo?_eq (toVal_neg_coe hh) (toVal_neg_coe hl) (neg_lt_neg h2) (neg_le_neg h1) hr',
    negResult_roundVal, neg_neg]

/-- **`nearFactor?` is correct.** -/
theorem nearFactor?_eq {C : Encl} {c F : ℝ} (hC : IsEncl C c) {up : Bool} {e P p : ℕ}
    (hP : 0 < P) [NeZero p] {mode : RoundingMode}
    (hup : up = true → 1 < F ∧ F ≤ 1 + (1 / 2 : ℝ) ^ e)
    (hdown : up = false → 1 - (1 / 2 : ℝ) ^ e ≤ F ∧ F < 1) {r : AzBigExpFloat × Ordering}
    (h : nearFactor? C up e P p mode = some r) :
    r = roundVal p mode (some ((c * F : ℝ) : EReal)) := by
  obtain ⟨l, u, hl, hu, h1, h2⟩ := hC
  unfold nearFactor? at h
  dsimp only at h
  have : NeZero P := ⟨hP.ne'⟩
  split_ifs at h with hpos hu'
  · have hl0 : 0 < l := (lt_eq_true_iff toVal_zero' hl).mp hpos
    obtain ⟨f1, f2⟩ := hup hu'
    have hk : (2 : ℝ) ^ (AzInt.ofInt (-(e : ℤ))).toInt = (1 / 2 : ℝ) ^ e := by
      rw [AzInt.toInt_ofInt, zpow_neg, zpow_natCast, one_div, inv_pow]
    have hs := toVal_shiftLeft_of_toVal hu (AzInt.ofInt (-(e : ℤ)))
    rw [hk] at hs
    obtain ⟨b, hb, hb1⟩ := addCeiling_ge hu hs P
    have he : 0 < (1 / 2 : ℝ) ^ e := by positivity
    refine roundUpTo?_eq hl hb (by nlinarith) ?_ h
    nlinarith [mul_le_mul h2 f2 (by linarith) (by linarith)]
  · have hl0 : 0 < l := (lt_eq_true_iff toVal_zero' hl).mp hpos
    obtain ⟨f1, f2⟩ := hdown (by simpa using hu')
    have hk : (2 : ℝ) ^ (AzInt.ofInt (-(e : ℤ))).toInt = (1 / 2 : ℝ) ^ e := by
      rw [AzInt.toInt_ofInt, zpow_neg, zpow_natCast, one_div, inv_pow]
    have hs := toVal_shiftLeft_of_toVal hl (AzInt.ofInt (-(e : ℤ)))
    rw [hk] at hs
    obtain ⟨b, hb, hb1, -⟩ := subFloor_le hl hs P
    have he : (1 / 2 : ℝ) ^ e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine roundDownTo?_eq hb hu ?_ (by nlinarith) h
    have h3 : l * (1 - (1 / 2 : ℝ) ^ e) ≤ c * F := mul_le_mul h1 f1 (by linarith) (by linarith)
    linarith

theorem nearSigned?_eq {neg : Bool} {C : Encl} {c F v : ℝ} (hC : IsEncl C c) {up : Bool} {e P p : ℕ}
    (hP : 0 < P) [NeZero p] {mode : RoundingMode}
    (hup : up = true → 1 < F ∧ F ≤ 1 + (1 / 2 : ℝ) ^ e)
    (hdown : up = false → 1 - (1 / 2 : ℝ) ^ e ≤ F ∧ F < 1)
    (hv : v = (if neg then -1 else 1) * (c * F)) {r : AzBigExpFloat × Ordering}
    (h : nearSigned? neg C up e P p mode = some r) : r = roundVal p mode (some (v : EReal)) := by
  unfold nearSigned? at h
  cases neg with
  | false =>
    rw [hv]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at h ⊢
    exact nearFactor?_eq hC hP hup hdown h
  | true =>
    simp only [↓reduceIte, neg_one_mul] at h hv
    obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
    rw [nearFactor?_eq hC hP hup hdown hr', show c * F = -v by rw [hv, neg_neg],
      negResult_roundVal, neg_neg]

theorem firstSome?_eq {f : ℕ → Option (AzBigExpFloat × Ordering)} {v : AzBigExpFloat × Ordering}
    (hf : ∀ P, 0 < P → ∀ r, f P = some r → r = v) :
    ∀ (k P : ℕ), 0 < P → ∀ r, firstSome? f k P = some r → r = v
  | 0, P, hP, r, h => hf P hP r h
  | k + 1, P, hP, r, h => by
    unfold firstSome? at h
    split at h
    · next r' hr' =>
      rw [Option.some.injEq] at h
      rw [← h]; exact hf P hP r' hr'
    · exact firstSome?_eq hf k (4 * P) (by omega) r h

/-- `firstSome?_eq` with a lower bound for the precisions. -/
theorem firstSome?_eq_of_le {f : ℕ → Option (AzBigExpFloat × Ordering)} {v : AzBigExpFloat × Ordering} {m : ℕ}
    (hf : ∀ P, m ≤ P → ∀ r, f P = some r → r = v) :
    ∀ (k P : ℕ), m ≤ P → ∀ r, firstSome? f k P = some r → r = v
  | 0, P, hP, r, h => hf P hP r h
  | k + 1, P, hP, r, h => by
    unfold firstSome? at h
    split at h
    · next r' hr' =>
      rw [Option.some.injEq] at h
      rw [← h]; exact hf P hP r' hr'
    · exact firstSome?_eq_of_le hf k (4 * P) (by omega) r h

theorem inv_near_up {P δ : ℝ} (h1 : 1 - δ / 2 ≤ P) (h2 : P < 1) (hδ : δ ≤ 1) :
    1 < P⁻¹ ∧ P⁻¹ ≤ 1 + δ := by
  have hP : 0 < P := by linarith
  refine ⟨(one_lt_inv₀ hP).2 h2, ?_⟩
  have h0 : 0 < δ := by linarith
  rw [inv_le_iff_one_le_mul₀ hP]
  nlinarith

theorem inv_near_down {P δ : ℝ} (h1 : 1 < P) (h2 : P ≤ 1 + δ) : 1 - δ ≤ P⁻¹ ∧ P⁻¹ < 1 := by
  refine ⟨?_, inv_lt_one_of_one_lt₀ h1⟩
  rw [← one_div, le_div_iff₀ (by linarith)]
  nlinarith

/-- **`nearExp?` is correct.** -/
theorem nearExp?_eq {neg up : Bool} {A T : Encl} {c t v : ℝ} (hA : IsEncl A c) (hT : IsEncl T t) {P p : ℕ} (hP : 0 < P) [NeZero p]
    {mode : RoundingMode} (hv : v = (if neg then -1 else 1) * (c * Real.exp (if up then t else -t))) {r : AzBigExpFloat × Ordering}
    (h : nearExp? neg up A T P p mode = some r) : r = roundVal p mode (some (v : EReal)) := by
  have : NeZero P := ⟨hP.ne'⟩
  obtain ⟨a, a', ha, ha', a1, a2⟩ := hA
  obtain ⟨u, u', hu, hu', u1, u2⟩ := hT
  unfold nearExp? at h
  dsimp only at h
  split at h
  swap
  · cases h
  rename_i hc
  rw [Bool.and_eq_true, Bool.and_eq_true, lt_eq_true_iff toVal_zero' ha, lt_eq_true_iff toVal_zero' hu, le_eq_true_iff hu' toVal_one'] at hc
  obtain ⟨⟨a0, u0⟩, ut⟩ := hc
  have ht0 : 0 < t := by linarith
  obtain ⟨q, hq, hq1, -⟩ := mulCeiling_abs hu' hu' P
  have htq : t ^ 2 ≤ q := by nlinarith
  -- the factor
  obtain ⟨f, f', hf, hf', f1, f2⟩ : ∃ f f' : ℝ,
      (if up = true then ((addPrecRound one T.1 P .Floor).1, (addPrecRound (addPrecRound one T.2 P .Ceiling).1 (mulPrecRound T.2 T.2 P .Ceiling).1 P .Ceiling).1)
        else ((subPrecRound one T.2 P .Floor).1, (addPrecRound (subPrecRound one T.1 P .Ceiling).1 (mulPrecRound T.2 T.2 P .Ceiling).1 P .Ceiling).1) : Encl).1.toVal = some (f : EReal) ∧
      (if up = true then ((addPrecRound one T.1 P .Floor).1, (addPrecRound (addPrecRound one T.2 P .Ceiling).1 (mulPrecRound T.2 T.2 P .Ceiling).1 P .Ceiling).1)
        else ((subPrecRound one T.2 P .Floor).1, (addPrecRound (subPrecRound one T.1 P .Ceiling).1 (mulPrecRound T.2 T.2 P .Ceiling).1 P .Ceiling).1) : Encl).2.toVal = some (f' : EReal) ∧
      f < Real.exp (if up then t else -t) ∧ Real.exp (if up then t else -t) ≤ f' := by
    have he (η : ℝ) (hη : |η| = t) : Real.exp η ≤ 1 + η + t ^ 2 := by
      have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := η) (by rw [hη]; linarith))).2
      rw [← sq_abs η, hη] at this; linarith
    cases up with
    | true =>
      obtain ⟨f, hf, hf1⟩ := addFloor_le toVal_one' hu P
      obtain ⟨g, hg, hg1⟩ := addCeiling_ge toVal_one' hu' P
      obtain ⟨f', hf', hf1'⟩ := addCeiling_ge hg hq P
      simp only [↓reduceIte]
      refine ⟨f, f', hf, hf', ?_, ?_⟩
      · linarith [Real.add_one_lt_exp ht0.ne']
      · linarith [he t (abs_of_pos ht0)]
    | false =>
      obtain ⟨f, hf, hf1, -⟩ := subFloor_le toVal_one' hu' P
      obtain ⟨g, hg, hg1, -⟩ := subCeiling_abs toVal_one' hu P
      obtain ⟨f', hf', hf1'⟩ := addCeiling_ge hg hq P
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨f, f', hf, hf', ?_, ?_⟩
      · linarith [Real.add_one_lt_exp (show -t ≠ 0 by linarith)]
      · linarith [he (-t) (by rw [abs_neg, abs_of_pos ht0])]
  generalize (if up = true then ((addPrecRound one T.1 P .Floor).1, (addPrecRound (addPrecRound one T.2 P .Ceiling).1 (mulPrecRound T.2 T.2 P .Ceiling).1 P .Ceiling).1)
        else ((subPrecRound one T.2 P .Floor).1, (addPrecRound (subPrecRound one T.1 P .Ceiling).1 (mulPrecRound T.2 T.2 P .Ceiling).1 P .Ceiling).1) : Encl) = F at h hf hf'
  split at h
  swap
  · cases h
  rename_i hF
  rw [lt_eq_true_iff toVal_zero' hf] at hF
  have hE := Real.exp_pos (if up then t else -t)
  obtain ⟨lo, hlo, hlo1⟩ := mulFloor_err ha hf P (mul_nonneg a0.le hF.le)
  obtain ⟨hi, hhi, hhi1, -⟩ := mulCeiling_abs ha' hf' P
  have hl : lo < c * Real.exp (if up then t else -t) := by
    have h1 := hlo1.le
    have h2 : a * f < a * Real.exp (if up then t else -t) := mul_lt_mul_of_pos_left f1 a0
    have h3 : a * Real.exp (if up then t else -t) ≤ c * Real.exp (if up then t else -t) := mul_le_mul_of_nonneg_right a1 hE.le
    linarith
  have hh : c * Real.exp (if up then t else -t) ≤ hi :=
    (mul_le_mul a2 f2 hE.le (by linarith)).trans hhi1
  cases neg with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at h hv
    rw [hv]; exact roundUpTo?_eq hlo hhi hl hh h
  | true =>
    simp only [↓reduceIte, neg_one_mul] at h hv
    obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
    rw [roundUpTo?_eq hlo hhi hl hh hr', hv, negResult_roundVal]

theorem orTry_eq {o : Option (AzBigExpFloat × Ordering)} {f : Unit → Option (AzBigExpFloat × Ordering)}
    {v r : AzBigExpFloat × Ordering} (ho : ∀ r, o = some r → r = v) (hf : ∀ r, f () = some r → r = v)
    (h : orTry o f = some r) : r = v := by
  unfold orTry at h
  split at h
  · next r' =>
    rw [Option.some.injEq] at h
    rw [← h]; exact ho r' rfl
  · exact hf r h

/-- A factor within `δ/2` of `1`, or its reciprocal, in the form `nearSigned?_eq` needs. -/
theorem near_sides {F : ℝ} {e : ℕ} (h : 2 * |F - 1| ≤ (1 / 2 : ℝ) ^ e) (h1 : F ≠ 1) (recip : Bool) {up : Bool}
    (hup : up = true ↔ ((1 < F) ↔ recip = false)) :
    (up = true → 1 < (if recip then F⁻¹ else F) ∧ (if recip then F⁻¹ else F) ≤ 1 + (1 / 2 : ℝ) ^ e) ∧
      (up = false → 1 - (1 / 2 : ℝ) ^ e ≤ (if recip then F⁻¹ else F) ∧ (if recip then F⁻¹ else F) < 1) := by
  have hδ : (1 / 2 : ℝ) ^ e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h0 := abs_nonneg (F - 1)
  obtain ⟨a, b⟩ := abs_le.mp (le_refl |F - 1|)
  cases recip with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, iff_true] at hup ⊢
    refine ⟨fun h => ⟨hup.mp h, by linarith⟩, fun h => ⟨by linarith, lt_of_le_of_ne (not_lt.mp fun hh => ?_) h1⟩⟩
    rw [hup.mpr hh] at h; cases h
  | true =>
    simp only [Bool.true_eq_false, ↓reduceIte, iff_false, not_lt] at hup ⊢
    refine ⟨fun h => inv_near_up (by linarith) (lt_of_le_of_ne (hup.mp h) h1) hδ, fun h => inv_near_down ?_ (by linarith)⟩
    by_contra hh
    rw [hup.mpr (not_lt.mp hh)] at h; cases h

end Azurite.AzBigExpFloat
