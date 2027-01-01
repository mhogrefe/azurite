/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.BetaNear
public import Azurite.AzBigExpFloat.Equiv.PsiCell
public import Azurite.AzBigExpFloat.Equiv.GammaNear
public import Azurite.AzBigExpFloat.Equiv.BetaNearReal
public import Azurite.AzBigExpFloat.Equiv.BetaBracket
public import Azurite.AzBigExpFloat.Equiv.SumQuot
public import Azurite.AzInt.Equiv.Sub

@[expose] public section

/-!
# Equivalence: `B(a, b)` next to integer arguments

`betaNear?_eq`, `betaRatNear?_eq`: when the paths of `BetaNear.lean` answer, they answer with the correct
rounding.
-/

namespace Azurite.AzBigExpFloat

open Finset
open Azurite.DLMF (psiR)
open scoped Nat

/-! ### Products of linear factors -/

theorem signSplit_spec {A : Encl} {x : ℝ} (hA : IsEncl A x) {s : Bool} {C : Encl} (h : signSplit A = some (s, C)) :
    IsEnclPos C ((if s then -1 else 1) * x) := by
  obtain ⟨l, u, hl, hu, h1, h2⟩ := hA
  unfold signSplit at h
  split at h
  · rename_i hc
    rw [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := (lt_eq_true_iff toVal_zero' hl).mp hc
    have h0 : IsEnclPos A x := ⟨l, u, hl, hu, this, h1, h2⟩
    simpa only [Bool.false_eq_true, ↓reduceIte, one_mul] using h0
  split at h
  · rename_i hc
    rw [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := (lt_eq_true_iff hu toVal_zero').mp hc
    simp only [↓reduceIte, neg_one_mul]
    exact ⟨-u, -l, toVal_neg_coe hu, toVal_neg_coe hl, by linarith, by linarith, by linarith⟩
  · cases h

theorem isEnclPos_one : IsEnclPos (Encl.exact one) 1 := isEnclPos_exact toVal_one' one_pos

theorem linProd_spec {P : ℕ} (hP : 2 ≤ P) {X : Encl} {x : ℝ} (hX : IsEncl X x) (o : AzInt) :
    ∀ (n : ℕ) {s : Bool} {A : Encl}, linProd P X o n = some (s, A) →
      IsEnclPos A ((if s then -1 else 1) * ∏ i ∈ range n, (x + o.toInt + i))
  | 0, s, A, h => by
    unfold linProd at h
    rw [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa using isEnclPos_one
  | n + 1, s, A, h => by
    have : NeZero P := ⟨by omega⟩
    unfold linProd at h
    split at h
    · rename_i s' A' t C h1 h2
      rw [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have a := linProd_spec hP hX o n h1
      have hj := toVal_ofAzInt (o + AzInt.ofInt n)
      have b := signSplit_spec (hX.add (w := P) ⟨_, _, hj, hj, le_rfl, le_rfl⟩) h2
      have := a.mul hP b
      rw [prod_range_succ]
      convert this using 1
      have sgn : (if (s' != t) = true then (-1 : ℝ) else 1) = (if s' then -1 else 1) * (if t then -1 else 1) := by
        cases s' <;> cases t <;> norm_num
      rw [AzInt.toInt_add, AzInt.toInt_ofInt, sgn]; push_cast; ring
    · cases h

/-- `shiftEncl` encloses `shiftProd`. -/
theorem shiftEncl_spec {P : ℕ} (hP : 2 ≤ P) {X : Encl} {x : ℝ} (hX : IsEncl X x) {o k : AzInt} {s : Bool} {N C : Encl}
    (h : shiftEncl P X o k = some (s, N, C)) :
    ∃ n c : ℝ, IsEnclPos N n ∧ IsEnclPos C c ∧ shiftProd (x + o.toInt) k.toInt = (if s then -1 else 1) * (n / c) := by
  have hσ : ∀ s : Bool, (if s then (-1 : ℝ) else 1) * (if s then (-1 : ℝ) else 1) = 1 := fun s => by cases s <;> norm_num
  unfold shiftEncl at h
  unfold shiftProd
  split at h
  · rename_i hk
    obtain ⟨⟨s', A⟩, hA, e⟩ := Option.map_eq_some_iff.mp h
    rw [Prod.mk.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    have hkv : k.toInt = (k.abs.toNat : ℤ) := by rw [toInt_eq_of_sign, ite_eq_left hk]
    refine ⟨_, 1, linProd_spec hP hX o _ hA, isEnclPos_one, ?_⟩
    rw [hkv, ite_eq_left (by omega), Int.toNat_natCast, div_one, ← mul_assoc, hσ, one_mul]
  · rename_i hk
    obtain ⟨⟨s', A⟩, hA, e⟩ := Option.map_eq_some_iff.mp h
    rw [Prod.mk.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    have hkv : k.toInt = -(k.abs.toNat : ℤ) := by rw [toInt_eq_of_sign, ite_eq_right hk]
    have hL := linProd_spec hP hX (o + k) _ hA
    refine ⟨1, _, isEnclPos_one, hL, ?_⟩
    have hσi : ((if s' then (-1 : ℝ) else 1))⁻¹ = if s' then -1 else 1 := inv_eq_of_mul_eq_one_left (hσ s')
    rw [one_div, mul_inv, hσi, ← mul_assoc, hσ, one_mul, AzInt.toInt_add, hkv]
    by_cases h0 : k.abs.toNat = 0
    · simp [h0]
    · rw [ite_eq_right (by omega), neg_neg, Int.toNat_natCast]
      congr 1
      refine prod_congr rfl fun i _ => ?_
      push_cast; ring

theorem toVal_two_pow (e : ℤ) : (one <<< AzInt.ofInt e).toVal = some (((2 : ℝ) ^ e : ℝ) : EReal) := by
  rw [toVal_shiftLeft_of_toVal toVal_one', AzInt.toInt_ofInt, one_mul]

/-- The side and the size of `e^η`. -/
theorem exp_sides {η : ℝ} {e : ℕ} (h : 2 * |η| ≤ (1 / 2 : ℝ) ^ e) {up : Bool} (h1 : up = true → 0 < η) (h2 : up = false → η < 0) :
    (up = true → 1 < Real.exp η ∧ Real.exp η ≤ 1 + (1 / 2 : ℝ) ^ e) ∧ (up = false → 1 - (1 / 2 : ℝ) ^ e ≤ Real.exp η ∧ Real.exp η < 1) := by
  have hδ : (1 / 2 : ℝ) ^ e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 := abs_le.mp (exp_near_one (t := η) (by linarith))
  exact ⟨fun hu => ⟨Real.one_lt_exp_iff.2 (h1 hu), by linarith⟩, fun hu => ⟨by linarith, Real.exp_lt_one_iff.2 (h2 hu)⟩⟩

/-! ### One argument next to an integer -/

/-- The leading term of `Γ(k + d)`. -/
noncomputable def gammaC (k : ℤ) (d : ℝ) : ℝ := if 1 ≤ k then ((k - 1).toNat ! : ℝ) else (-1) ^ (-k).toNat / ((-k).toNat ! * d)

theorem posk_iff (k : AzInt) : (k.sign && decide (1 ≤ k.abs.toNat)) = true ↔ 1 ≤ k.toInt := by
  rw [Bool.and_eq_true, decide_eq_true_eq, toInt_eq_of_sign]
  by_cases hk : k.sign = true
  · rw [ite_eq_left hk]; simp [hk]
  · rw [ite_eq_right hk]; simp [hk]; omega

theorem toInt_cases (k : AzInt) : if 1 ≤ k.toInt then k.toInt = k.abs.toNat else k.toInt = -(k.abs.toNat : ℤ) := by
  have h := posk_iff k
  by_cases hp : 1 ≤ k.toInt
  · rw [ite_eq_left hp]
    have := h.mpr hp
    rw [Bool.and_eq_true] at this
    rw [toInt_eq_of_sign, ite_eq_left this.1]
  · rw [ite_eq_right hp, toInt_eq_of_sign]
    by_cases hk : k.sign = true
    · have : k.abs.toNat = 0 := by
        by_contra h0
        exact hp (h.mp (by rw [hk]; simp; omega))
      simp [this]
    · rw [ite_eq_right hk]

theorem betaLead_spec {k : AzInt} {d b : AzBigExpFloat} {dv bv : ℝ} (hd : d.toVal = some (dv : EReal)) (hb : b.toVal = some (bv : EReal)) (hd0 : dv ≠ 0)
    {P : ℕ} (hP : 2 ≤ P) {t : Bool} {A : Encl} (h : betaLead k d b P = some (t, A)) :
    ∃ c : ℝ, IsEncl A c ∧ gammaC k.toInt dv / shiftProd bv k.toInt = (if t then -1 else 1) * c := by
  have : NeZero P := ⟨by omega⟩
  obtain ⟨hs, hD⟩ := float_near_data hd hd0
  have hkn := toInt_cases k
  have hposk := posk_iff k
  unfold betaLead at h
  dsimp only at h
  obtain ⟨n, hn⟩ : ∃ n, n = k.abs.toNat := ⟨_, rfl⟩
  rw [← hn] at h hkn hposk
  split at h
  · cases h
  rename_i t' N C hsE
  rw [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨nu, de, hN, hC, hshv⟩ := shiftEncl_spec hP (⟨bv, bv, hb, hb, le_rfl, le_rfl⟩ : IsEncl (Encl.exact b) bv) hsE
  rw [show (0 : AzInt).toInt = 0 from rfl, Int.cast_zero, add_zero] at hshv
  have hnu : 0 < nu := by obtain ⟨_, _, -, -, a, b, -⟩ := hN; linarith
  have hde : 0 < de := by obtain ⟨_, _, -, -, a, b, -⟩ := hC; linarith
  have hτ : ∀ s : Bool, (if s then (-1 : ℝ) else 1)⁻¹ = if s then -1 else 1 := fun s => by cases s <;> norm_num
  unfold gammaC
  by_cases hp : (k.sign && decide (1 ≤ n)) = true
  · have hp1 := hposk.mp hp
    rw [ite_eq_left hp1] at hkn ⊢
    rw [hp]
    simp only [↓reduceIte, Bool.not_true, Bool.false_and, Bool.bne_false]
    refine ⟨_, (IsEncl0.div (w := P) ((isEnclPos_factorial (n - 1)).mul hP hC).encloses0 hN).encloses, ?_⟩
    rw [show (k.toInt - 1).toNat = n - 1 by omega, hshv, div_mul_eq_div_div, div_eq_mul_inv _ (if t' then (-1 : ℝ) else 1), hτ]
    field_simp
  · have hp1 : ¬ 1 ≤ k.toInt := fun h => hp (hposk.mpr h)
    have hp' : (k.sign && decide (1 ≤ n)) = false := by simpa using hp
    rw [ite_eq_right hp1] at hkn ⊢
    rw [hp']
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
    refine ⟨_, (IsEncl0.div (w := P) hC.encloses0 (((isEnclPos_factorial n).mul hP (hD P (by omega))).mul hP hN)).encloses, ?_⟩
    obtain ⟨s, hs'⟩ : ∃ s, s = d.isNegative := ⟨_, rfl⟩
    rw [← hs'] at hs ⊢
    have hdσ : dv = (if s then -1 else 1) * |dv| := by
      cases s with
      | true => rw [abs_of_neg (hs.mp rfl)]; simp
      | false => rw [abs_of_nonneg (not_lt.mp fun h => by simpa using hs.mpr h)]; simp
    have hτn : (-1 : ℝ) ^ n = if n % 2 = 1 then -1 else 1 := by
      rcases Nat.even_or_odd n with hev | hodd
      · rw [hev.neg_one_pow, ite_eq_right (by rw [Nat.even_iff] at hev; omega)]
      · rw [hodd.neg_one_pow, ite_eq_left (Nat.odd_iff.mp hodd)]
    have hsgn : (if (t' != (s != (n % 2 == 1))) = true then (-1 : ℝ) else 1) = (if t' then -1 else 1) * (if s then -1 else 1) * (-1) ^ n := by
      rw [hτn]; by_cases ho : n % 2 = 1 <;> cases s <;> cases t' <;> simp [ho]
    have hdi : dv⁻¹ = (if s then -1 else 1) * |dv|⁻¹ := by conv_lhs => rw [hdσ, mul_inv, hτ]
    rw [hsgn, show (-k.toInt).toNat = n by omega, hshv]
    simp only [div_eq_mul_inv, mul_inv, hτ, hdi, inv_inv]
    ring

theorem toRat_ratRising (x : AzRat) : ∀ n : ℕ, ((AzRat.toRat (ratRising x n) : ℚ) : ℝ) = ∏ i ∈ range n, (((AzRat.toRat x : ℚ) : ℝ) + i)
  | 0 => by simp [ratRising]
  | n + 1 => by
    rw [ratRising, AzRat.toRat_mul, AzRat.toRat_add, AzRat.toRat_natCast, Rat.cast_mul, toRat_ratRising x n, prod_range_succ]
    push_cast; rfl

theorem toRat_shiftRat (x : AzRat) (k : AzInt) : ((AzRat.toRat (shiftRat x k) : ℚ) : ℝ) = shiftProd ((AzRat.toRat x : ℚ) : ℝ) k.toInt := by
  unfold shiftRat shiftProd
  by_cases hk : k.sign = true
  · have hkv : k.toInt = (k.abs.toNat : ℤ) := by rw [toInt_eq_of_sign, ite_eq_left hk]
    rw [ite_eq_left hk, hkv, ite_eq_left (by omega), Int.toNat_natCast, toRat_ratRising]
  · have hkv : k.toInt = -(k.abs.toNat : ℤ) := by rw [toInt_eq_of_sign, ite_eq_right hk]
    rw [ite_eq_right hk, AzRat.toRat_inv, Rat.cast_inv, toRat_ratRising, AzRat.toRat_add, AzRat.toRat_toAzRat_int]
    by_cases h0 : k.abs.toNat = 0
    · rw [hkv, h0]; simp
    · rw [ite_eq_right (by omega), show (-k.toInt).toNat = k.abs.toNat by omega]; push_cast; rfl

theorem ratSigned_spec (q : AzRat) {P : ℕ} (hP : 0 < P) {t : Bool} {A : Encl} (h : ratSigned q P = some (t, A)) :
    ∃ c : ℝ, IsEncl A c ∧ ((AzRat.toRat q : ℚ) : ℝ) = (if t then -1 else 1) * c := by
  unfold ratSigned at h
  rw [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨_, ratNearEncl_spec _ hP, ?_⟩
  unfold ratAbsVal
  cases hs : q.sign <;> simp [AzRat.toRat_neg]

theorem betaRatLead_spec {k : AzInt} {d b : AzRat} {P : ℕ} (hP : 2 ≤ P) {t : Bool} {A : Encl} (h : betaRatLead k d b P = some (t, A)) :
    ∃ c : ℝ, IsEncl A c ∧ gammaC k.toInt ((AzRat.toRat d : ℚ) : ℝ) / shiftProd ((AzRat.toRat b : ℚ) : ℝ) k.toInt = (if t then -1 else 1) * c := by
  have hkn := toInt_cases k
  have hposk := posk_iff k
  unfold betaRatLead at h
  dsimp only at h
  obtain ⟨n, hn⟩ : ∃ n, n = k.abs.toNat := ⟨_, rfl⟩
  rw [← hn] at h hkn hposk
  obtain ⟨c, hc, e⟩ := ratSigned_spec _ (by omega) h
  refine ⟨c, hc, ?_⟩
  rw [← e]
  unfold gammaC
  by_cases hp : (k.sign && decide (1 ≤ n)) = true
  · have hp1 := hposk.mp hp
    rw [ite_eq_left hp1] at hkn ⊢
    rw [ite_eq_left hp, AzRat.toRat_mul, AzRat.toRat_toAzRat, AzNat.toNat_factorial, AzRat.toRat_inv, Rat.cast_mul, Rat.cast_inv, toRat_shiftRat,
      Rat.cast_natCast, show (k.toInt - 1).toNat = n - 1 by omega, div_eq_mul_inv]
  · have hp1 : ¬ 1 ≤ k.toInt := fun h => hp (hposk.mpr h)
    rw [ite_eq_right hp1] at hkn ⊢
    have hsg : ((AzRat.toRat (if n % 2 = 1 then -1 else 1 : AzRat) : ℚ) : ℝ) = (-1) ^ n := by
      rcases Nat.even_or_odd n with hev | hodd
      · rw [hev.neg_one_pow, ite_eq_right (by rw [Nat.even_iff] at hev; omega)]; simp
      · rw [hodd.neg_one_pow, ite_eq_left (Nat.odd_iff.mp hodd), AzRat.toRat_neg]; simp
    rw [ite_eq_right hp, AzRat.toRat_mul, AzRat.toRat_mul, Rat.cast_mul, Rat.cast_mul, hsg, AzRat.toRat_inv, AzRat.toRat_mul, AzRat.toRat_toAzRat,
      AzNat.toNat_factorial, AzRat.toRat_inv, Rat.cast_inv, Rat.cast_inv, toRat_shiftRat, Rat.cast_mul, Rat.cast_natCast,
      show (-k.toInt).toNat = n by omega]
    simp only [div_eq_mul_inv]

theorem betaNearOf_eq {k : AzInt} {s : Bool} {D X : ℕ → Encl} {lead : ℕ → Option (Bool × Encl)} {d b : ℝ} (hd0 : d ≠ 0) (hs : s = true ↔ d < 0)
    (hD : ∀ P, 0 < P → IsEnclPos (D P) |d|) (hX : ∀ P, 0 < P → IsEncl (X P) b) (hb : ∀ m : ℕ, b ≠ -m) {p : ℕ} [NeZero p] {mode : RoundingMode}
    (hlead : ∀ P, 2 ≤ P → ∀ t A, lead P = some (t, A) → ∃ c : ℝ, IsEncl A c ∧ gammaC k.toInt d / shiftProd b k.toInt = (if t then -1 else 1) * c)
    {r : AzBigExpFloat × Ordering} (h : betaNearOf k s D X lead p mode = some r) :
    r = roundVal p mode (some ((Real.Gamma (k.toInt + d) * Real.Gamma b / Real.Gamma (k.toInt + d + b) : ℝ) : EReal)) := by
  unfold betaNearOf at h
  dsimp only at h
  obtain ⟨n, hn⟩ : ∃ n, n = k.abs.toNat := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = nearE D := ⟨_, rfl⟩
  obtain ⟨pos, hpos⟩ : ∃ pos, pos = (k.sign && decide (1 ≤ n)) := ⟨_, rfl⟩
  rw [← hn, ← hE, ← hpos] at h
  obtain ⟨m, hm⟩ : ∃ m, m = if pos = true then n else n + 1 := ⟨_, rfl⟩
  rw [← hm] at h
  have hposk : pos = true ↔ 1 ≤ k.toInt := by
    rw [hpos, Bool.and_eq_true, decide_eq_true_eq, toInt_eq_of_sign, ← hn]
    by_cases hk : k.sign = true
    · rw [ite_eq_left hk]; simp [hk]
    · rw [ite_eq_right hk]; simp [hk]; omega
  have hkn : if 1 ≤ k.toInt then k.toInt = n else k.toInt = -(n : ℤ) := by
    by_cases hp : 1 ≤ k.toInt
    · rw [ite_eq_left hp]
      have := hposk.mpr hp
      rw [hpos, Bool.and_eq_true] at this
      rw [toInt_eq_of_sign, ite_eq_left this.1, hn]
    · rw [ite_eq_right hp, toInt_eq_of_sign, ← hn]
      by_cases hk : k.sign = true
      · have : n = 0 := by
          by_contra h0
          exact hp (hposk.mp (by rw [hpos, hk]; simp; omega))
        simp [this]
      · rw [ite_eq_right hk]
  split at h
  swap
  · cases h
  rename_i hc
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨-, hmE⟩, -⟩ := hc
  have hd := nearE_spec hD (by omega)
  rw [← hE] at hd
  have hda := abs_pos.mpr hd0
  have hP128 : NeZero 128 := ⟨by norm_num⟩
  have hmv : (ofAzNat (AzNat.ofNat m)).toVal = some ((m : ℝ) : EReal) := toVal_ofAzNat_ofNat m
  have hhv := toVal_two_pow (-30)
  have hδv := toVal_two_pow (-(E : ℤ))
  have hδe : (2 : ℝ) ^ (-(E : ℤ)) = (1 / 2 : ℝ) ^ E := by rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [hδe] at hδv
  obtain ⟨a₁, ha₁, ha₁', -⟩ := subFloor_le hmv hhv 128
  obtain ⟨b₁, hb₁, hb₁'⟩ := addCeiling_ge hmv hhv 128
  have hkt := toVal_ofAzInt k
  obtain ⟨T₁, T₂, hT₁, hT₂, t1, t2⟩ := (hX 128 (by norm_num)).add (w := 128) (⟨_, _, hkt, hkt, le_rfl, le_rfl⟩ : IsEncl (Encl.exact (ofAzInt k)) (k.toInt : ℝ))
  obtain ⟨a₂, ha₂, ha₂', -⟩ := subFloor_le hT₁ hδv 128
  obtain ⟨b₂, hb₂, hb₂'⟩ := addCeiling_ge hT₂ hδv 128
  have hE0 : 0 < (1 / 2 : ℝ) ^ E := by positivity
  have hh30 : (2 : ℝ) ^ (-30 : ℤ) = (1 / 2 : ℝ) ^ 30 := by norm_num
  split at h
  swap
  · cases h
  rename_i l₁ u₁ l₂ u₂ hψ₁ hψ₂
  obtain ⟨l1, u1, hl1, hu1, -, c1⟩ := psiOn_spec ha₁ hb₁ (by rw [hh30] at ha₁' hb₁'; linarith [(by positivity : (0 : ℝ) < (1 / 2) ^ 30)]) hψ₁
  obtain ⟨l2, u2, hl2, hu2, np2, c2⟩ := psiOn_spec ha₂ hb₂ (by linarith) hψ₂
  -- `θ₁`
  have hm1 : 1 ≤ m := by
    rw [hm]; split
    · rename_i hp; rw [hpos, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.2
    · omega
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hml : (m : ℝ) + 1 ≤ 2 ^ (m.log2 + 1) := by exact_mod_cast (Nat.lt_log2_self (n := m))
  have hcond : (2 * (m : ℝ) + 1) * (m * (m + 1)) * |d| ≤ (1 / 2 : ℝ) ^ 30 := by
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2 ^ (m.log2 + 1) := ⟨_, rfl⟩
    have hQ0 : 0 < Q := by rw [hQ]; positivity
    rw [← hQ] at hml
    calc (2 * (m : ℝ) + 1) * (m * (m + 1)) * |d| ≤ 2 * Q * (Q * Q) * (1 / 2 : ℝ) ^ E := by gcongr <;> linarith
      _ = 2 ^ (3 * (m.log2 + 1) + 1) * (1 / 2 : ℝ) ^ E := by rw [hQ]; ring
      _ ≤ 2 ^ (3 * (m.log2 + 1) + 1) * (1 / 2 : ℝ) ^ (3 * (m.log2 + 1) + 1 + 30) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
      _ = _ := by rw [pow_add (1 / 2 : ℝ), ← mul_assoc, ← mul_pow]; norm_num
  have hmk : m = if 1 ≤ k.toInt then k.toInt.toNat else (1 - k.toInt).toNat := by
    by_cases hp : 1 ≤ k.toInt
    · rw [ite_eq_left hp] at hkn ⊢
      rw [hm, ite_eq_left (hposk.mpr hp)]; omega
    · rw [ite_eq_right hp] at hkn ⊢
      rw [hm, ite_eq_right (fun h => hp (hposk.mp h))]; omega
  obtain ⟨θ₁, e₁, q1, q2⟩ := gamma_near_log k.toInt hd0 (by norm_num : (1 / 2 : ℝ) ^ 30 ≤ 1 / 16) hmk hcond
  rw [hh30] at ha₁' hb₁'
  have h30 : (0 : ℝ) < (1 / 2) ^ 30 := by positivity
  have hθ1l : l1 ≤ θ₁ := ((c1 (m - (1 / 2) ^ 30) ⟨ha₁', by linarith⟩).1).trans q1
  have hθ1u : θ₁ ≤ u1 := q2.trans (c1 (m + (1 / 2) ^ 30) ⟨by linarith, hb₁'⟩).2
  -- `θ₂`
  have hld := neg_abs_le d
  have hrd := le_abs_self d
  have m1 : b + k.toInt ∈ Set.Icc a₂ b₂ := ⟨by linarith, by linarith⟩
  have m2 : b + k.toInt + d ∈ Set.Icc a₂ b₂ := ⟨by linarith, by linarith⟩
  obtain ⟨θ₂, e₂, r1, r2⟩ := gamma_quot_tiny_y np2 m1 m2 c2 hd0
  obtain ⟨hsh, hshn⟩ := gamma_shift hb (np2 _ m1)
  have hG2 : Real.Gamma (b + k.toInt) ≠ 0 := Real.Gamma_ne_zero (np2 _ m1)
  have hGb : Real.Gamma b ≠ 0 := Real.Gamma_ne_zero hb
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = gammaC k.toInt d := ⟨_, rfl⟩
  unfold gammaC at hcdef
  rw [← hcdef] at e₁
  have hval : Real.Gamma (k.toInt + d) * Real.Gamma b / Real.Gamma (k.toInt + d + b) = c / shiftProd b k.toInt * Real.exp (d * (θ₁ - θ₂)) := by
    have h1 : Real.Gamma (k.toInt + d + b) = Real.Gamma b * shiftProd b k.toInt * Real.exp (d * θ₂) := by
      rw [← hsh, ← e₂, show (k.toInt : ℝ) + d + b = b + k.toInt + d by ring]; field_simp
    rw [h1, e₁, mul_sub, Real.exp_sub]
    have := Real.exp_ne_zero (d * θ₂)
    field_simp
  rw [hval]
  split at h
  swap
  · cases h
  rename_i hside
  obtain ⟨less, hless⟩ : ∃ less, less = lt u₁ l₂ := ⟨_, rfl⟩
  rw [← hless] at h hside
  have hside1 : less = true → θ₁ < θ₂ := fun hl => by
    rw [hless] at hl
    have := (lt_eq_true_iff hu1 hl2).mp hl
    linarith
  have hside2 : less = false → θ₂ < θ₁ := fun hl => by
    rw [hl, Bool.false_or] at hside
    have := (lt_eq_true_iff hu2 hl1).mp hside
    linarith
  -- the size of `θ₁ − θ₂`
  obtain ⟨w, hw, hΔ⟩ : ∃ w : ℝ, (subPrecRound (if less = true then u₂ else u₁) (if less = true then l₁ else l₂) 64 .Ceiling).1.toVal = some (w : EReal) ∧ |θ₁ - θ₂| ≤ w := by
    have : NeZero 64 := ⟨by norm_num⟩
    cases hl : less with
    | true =>
      obtain ⟨w, hw, hw1, -⟩ := subCeiling_abs hu2 hl1 64
      exact ⟨w, by simpa using hw, by rw [abs_of_neg (by linarith [hside1 hl])]; linarith⟩
    | false =>
      obtain ⟨w, hw, hw1, -⟩ := subCeiling_abs hu1 hl2 64
      exact ⟨w, by simpa using hw, by rw [abs_of_pos (by linarith [hside2 hl])]; linarith⟩
  have hwE := abs_lt_two_zpow_expOf hw
  generalize expOf (subPrecRound (if less = true then u₂ else u₁) (if less = true then l₁ else l₂) 64 .Ceiling).1 = we at h hwE
  obtain ⟨g, hg⟩ : ∃ g, g = if we.sign = true then we.abs.toNat else 0 := ⟨_, rfl⟩
  rw [← hg] at h
  have hΔg : |θ₁ - θ₂| ≤ 2 ^ g := by
    refine hΔ.trans ((le_abs_self w).trans (hwE.le.trans ?_))
    rw [← zpow_natCast]
    refine zpow_le_zpow_right₀ (by norm_num) ?_
    rw [toInt_eq_of_sign, hg]
    split_ifs <;> simp
  split at h
  swap
  · cases h
  rename_i hpe
  have h72 : 72 ≤ nearGuard := by decide
  have hη : 2 * |d * (θ₁ - θ₂)| ≤ (1 / 2 : ℝ) ^ (E - (g + 1)) := by
    rw [half_pow_sub (by omega), abs_mul, pow_succ]
    have := mul_le_mul hd.le hΔg (abs_nonneg _) hE0.le
    linarith
  have hds : s = false ↔ 0 < d := by
    rw [← Bool.not_eq_true, hs, not_lt]; exact ⟨fun h => lt_of_le_of_ne h hd0.symm, le_of_lt⟩
  obtain ⟨v1, v2⟩ := exp_sides (up := (s == less)) hη
    (fun hu => by
      cases s <;> cases hl : less <;> simp [hl] at hu
      · exact mul_pos (hds.mp rfl) (by linarith [hside2 hl])
      · exact mul_pos_of_neg_of_neg (hs.mp rfl) (by linarith [hside1 hl]))
    (fun hu => by
      cases s <;> cases hl : less <;> simp [hl] at hu
      · exact mul_neg_of_pos_of_neg (hds.mp rfl) (by linarith [hside1 hl])
      · exact mul_neg_of_neg_of_pos (hs.mp rfl) (by linarith [hside2 hl]))
  refine firstSome?_eq_of_le (m := 2) (fun P hP r hr => ?_) 6 _ (by omega) r h
  have : NeZero P := ⟨by omega⟩
  split at hr
  · cases hr
  rename_i t A hl
  obtain ⟨c', hA, hv⟩ := hlead P hP t A hl
  have hvv : c / shiftProd b k.toInt * Real.exp (d * (θ₁ - θ₂)) = (if t then -1 else 1) * (c' * Real.exp (d * (θ₁ - θ₂))) := by
    rw [hcdef, ← mul_assoc, ← hv]; rfl
  refine orTry_eq (fun r hr => nearSigned?_eq hA (by omega) v1 v2 hvv hr) (fun r hr => ?_) hr
  have hΔe : IsEncl (if less = true then ((subPrecRound l₂ u₁ 128 .Floor).1, (subPrecRound u₂ l₁ 128 .Ceiling).1)
      else ((subPrecRound l₁ u₂ 128 .Floor).1, (subPrecRound u₁ l₂ 128 .Ceiling).1) : Encl) |θ₁ - θ₂| := by
    cases hl : less with
    | true =>
      obtain ⟨x1, hx1, hx2, -⟩ := subFloor_le hl2 hu1 128
      obtain ⟨y1, hy1, hy2, -⟩ := subCeiling_abs hu2 hl1 128
      rw [abs_of_neg (by linarith [hside1 hl])]
      exact ⟨x1, y1, by simpa using hx1, by simpa using hy1, by linarith, by linarith⟩
    | false =>
      obtain ⟨x1, hx1, hx2, -⟩ := subFloor_le hl1 hu2 128
      obtain ⟨y1, hy1, hy2, -⟩ := subCeiling_abs hu1 hl2 128
      rw [abs_of_pos (by linarith [hside2 hl])]
      exact ⟨x1, y1, by simpa using hx1, by simpa using hy1, by linarith, by linarith⟩
  generalize (if less = true then ((subPrecRound l₂ u₁ 128 .Floor).1, (subPrecRound u₂ l₁ 128 .Ceiling).1)
      else ((subPrecRound l₁ u₂ 128 .Floor).1, (subPrecRound u₁ l₂ 128 .Ceiling).1) : Encl) = Δ at hr hΔe
  split at hr
  swap
  · cases hr
  rename_i hΔ0
  refine nearExp?_eq hA ((hD P (by omega)).mul hP (hΔe.pos_of_lt hΔ0)).encloses0.encloses (by omega) ?_ hr
  rw [hvv]
  congr 3
  rw [← abs_mul]
  cases hsl : (s == less) with
  | true =>
    have : 0 < d * (θ₁ - θ₂) := Real.one_lt_exp_iff.1 (v1 hsl).1
    simp [abs_of_pos this]
  | false =>
    have : d * (θ₁ - θ₂) < 0 := Real.exp_lt_one_iff.1 (v2 hsl).2
    simp [abs_of_neg this]

/-! ### Both arguments next to integers -/

/-- An integer plus a nonzero number below `1` in absolute value is not an integer. -/
theorem int_add_ne {k : ℤ} {d : ℝ} (hd0 : d ≠ 0) (hd : |d| < 1) (m : ℕ) : (k : ℝ) + d ≠ -m := fun h => by
  obtain ⟨d1, d2⟩ := abs_lt.mp hd
  have e : d = ((-(m : ℤ) - k : ℤ) : ℝ) := by push_cast; linarith
  rw [e] at d1 d2
  have a : (-1 : ℤ) < -(m : ℤ) - k := by exact_mod_cast d1
  have b : -(m : ℤ) - k < 1 := by exact_mod_cast d2
  have h0 : -(m : ℤ) - k = 0 := by omega
  rw [h0] at e; exact hd0 (by simpa using e)

theorem xiEncl_spec {X Y : Encl} {x y ξ : ℝ} (hX : IsEnclPos X x) (hY : IsEnclPos Y y) (hξ : |ξ - Real.pi ^ 2 / 6| ≤ 4 * (x + y)) :
    IsEncl (xiEncl X Y) ξ := by
  have h128 : NeZero 128 := ⟨by norm_num⟩
  have h64 : NeZero 64 := ⟨by norm_num⟩
  obtain ⟨-, x', -, hx, -, -, x1⟩ := hX
  obtain ⟨-, y', -, hy, -, -, y1⟩ := hY
  obtain ⟨w, hw, hw1⟩ := addCeiling_ge hx hy 64
  have hr := toVal_shiftLeft_of_toVal hw (AzInt.ofInt 2)
  rw [AzInt.toInt_ofInt, show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num] at hr
  have h6 := toVal_ofAzNat_ofNat 6
  have hpi := enclosesPos_pi (by norm_num : 64 ≤ 128)
  obtain ⟨z, z', hz, hz', z1, z2⟩ := (IsEncl0.div (w := 128) (hpi.mul (by norm_num : 2 ≤ 128) hpi).encloses0 (isEnclPos_exact h6 (by norm_num))).encloses
  obtain ⟨a, ha, ha1, -⟩ := subFloor_le hz hr 128
  obtain ⟨b, hb, hb1⟩ := addCeiling_ge hz' hr 128
  obtain ⟨e1, e2⟩ := abs_le.mp hξ
  push_cast at z1 z2
  refine ⟨a, b, ha, hb, ?_, ?_⟩ <;> nlinarith

theorem betaNear2Of_eq {k l : ℤ} {s t : Bool} {D D' : ℕ → Encl} {lead : ℕ → Option (Bool × Encl)} {x y : ℝ} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hs : s = true ↔ x < 0) (ht : t = true ↔ y < 0)
    (hD : ∀ P, 0 < P → IsEnclPos (D P) |x|) (hD' : ∀ P, 0 < P → IsEnclPos (D' P) |y|)
    (hsum : ∀ m : ℕ, (k : ℝ) + x + (l + y) ≠ -m) {p : ℕ} [NeZero p] {mode : RoundingMode}
    (hlead : ∀ P, 2 ≤ P → ∀ r A, lead P = some (r, A) → ∃ c : ℝ, IsEncl A c ∧
      shiftProd (x + 1) (k - 1) * shiftProd (y + 1) (l - 1) / shiftProd (x + y + 1) (k + l - 1) = (if r then -1 else 1) * c)
    {r : AzBigExpFloat × Ordering} (h : betaNear2Of s D t D' lead p mode = some r) :
    r = roundVal p mode (some ((Real.Gamma (k + x) * Real.Gamma (l + y) / Real.Gamma (k + x + (l + y)) : ℝ) : EReal)) := by
  unfold betaNear2Of at h
  dsimp only at h
  obtain ⟨E, hE⟩ : ∃ E, E = nearE D := ⟨_, rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E', E' = nearE D' := ⟨_, rfl⟩
  rw [← hE, ← hE'] at h
  split at h
  swap
  · cases h
  rename_i hc
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨h6, h6'⟩, -⟩ := hc
  have hx := nearE_spec hD (by omega)
  have hy := nearE_spec hD' (by omega)
  rw [← hE] at hx
  rw [← hE'] at hy
  have h64 {E : ℕ} (h : 6 ≤ E) : (1 / 2 : ℝ) ^ E ≤ 1 / 64 := by
    calc (1 / 2 : ℝ) ^ E ≤ (1 / 2) ^ 6 := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
      _ = 1 / 64 := by norm_num
  have hx64 := hx.le.trans (h64 h6)
  have hy64 := hy.le.trans (h64 h6')
  obtain ⟨ξ, hG, ξ1, ξ2, ξ3⟩ := gamma_triple hx64 hy64 hx0 hy0
  have hxa := abs_pos.mpr hx0
  have hya := abs_pos.mpr hy0
  have hη : 2 * |-(x * y * ξ)| ≤ (1 / 2 : ℝ) ^ (E + E' - 3) := by
    rw [half_pow_sub (by omega), abs_neg, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < ξ), pow_add]
    have h1 := mul_le_mul hx.le hy.le hya.le (by positivity)
    have h2 : |x| * |y| * ξ ≤ |x| * |y| * 3 := mul_le_mul_of_nonneg_left ξ2 (by positivity)
    nlinarith [mul_pos hxa hya]
  have hsf : s = false ↔ 0 < x := by
    rw [← Bool.not_eq_true, hs, not_lt]; exact ⟨fun h => lt_of_le_of_ne h hx0.symm, le_of_lt⟩
  have htf : t = false ↔ 0 < y := by
    rw [← Bool.not_eq_true, ht, not_lt]; exact ⟨fun h => lt_of_le_of_ne h hy0.symm, le_of_lt⟩
  obtain ⟨v1, v2⟩ := exp_sides (up := (s != t)) hη
    (fun hu => by
      have : x * y < 0 := by
        cases s <;> cases t <;> simp at hu
        · exact mul_neg_of_pos_of_neg (hsf.mp rfl) (ht.mp rfl)
        · exact mul_neg_of_neg_of_pos (hs.mp rfl) (htf.mp rfl)
      nlinarith)
    (fun hu => by
      have : 0 < x * y := by
        cases s <;> cases t <;> simp at hu
        · exact mul_pos (hsf.mp rfl) (htf.mp rfl)
        · exact mul_pos_of_neg_of_neg (hs.mp rfl) (ht.mp rfl)
      nlinarith)
  have h72 : 72 ≤ nearGuard := by decide
  refine firstSome?_eq_of_le (m := 2) (fun P hP r hr => ?_) 6 _ (by omega) r h
  have : NeZero P := ⟨by omega⟩
  split at hr
  · cases hr
  rename_i r' A hl
  obtain ⟨c, hA, hv⟩ := hlead P hP r' A hl
  obtain ⟨x1, x2⟩ := abs_le.mp hx64
  obtain ⟨y1, y2⟩ := abs_le.mp hy64
  have a1 := (gamma_shift (x := x + 1) (k := k - 1) (pos_ne_neg_nat (by linarith)) (fun m => by
    have := int_add_ne (k := k) hx0 (by linarith : |x| < 1) m; push_cast; intro h; exact this (by linarith)))
  have a2 := (gamma_shift (x := y + 1) (k := l - 1) (pos_ne_neg_nat (by linarith)) (fun m => by
    have := int_add_ne (k := l) hy0 (by linarith : |y| < 1) m; push_cast; intro h; exact this (by linarith)))
  have a3 := (gamma_shift (x := x + y + 1) (k := k + l - 1) (pos_ne_neg_nat (by linarith)) (fun m => by
    have := hsum m; push_cast; intro h; exact this (by linarith)))
  rw [show x + 1 + ((k - 1 : ℤ) : ℝ) = k + x by push_cast; ring] at a1
  rw [show y + 1 + ((l - 1 : ℤ) : ℝ) = l + y by push_cast; ring] at a2
  rw [show x + y + 1 + ((k + l - 1 : ℤ) : ℝ) = k + x + (l + y) by push_cast; ring] at a3
  have hvv : Real.Gamma (k + x) * Real.Gamma (l + y) / Real.Gamma (k + x + (l + y)) = (if r' then -1 else 1) * (c * Real.exp (-(x * y * ξ))) := by
    rw [← mul_assoc, ← hv, a1.1, a2.1, a3.1, ← hG, show (1 : ℝ) + x + y = x + y + 1 by ring, add_comm 1 x, add_comm 1 y]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  refine orTry_eq (fun r hr => nearSigned?_eq hA (by omega) v1 v2 hvv hr) (fun r hr => ?_) hr
  split at hr
  swap
  · cases hr
  rename_i hΞ0
  have hΞ := (xiEncl_spec (hD 64 (by norm_num)) (hD' 64 (by norm_num)) ξ3).pos_of_lt hΞ0
  refine nearExp?_eq hA (((hD P (by omega)).mul hP (hD' P (by omega))).mul hP hΞ).encloses0.encloses (by omega) ?_ hr
  rw [hvv]
  congr 3
  rw [← abs_mul]
  cases hst : (s != t) with
  | true =>
    have h1 : 0 < -(x * y * ξ) := Real.one_lt_exp_iff.1 (v1 hst).1
    have : x * y < 0 := by nlinarith
    simp [abs_of_neg this]
  | false =>
    have h1 : -(x * y * ξ) < 0 := Real.exp_lt_one_iff.1 (v2 hst).2
    have : 0 < x * y := by nlinarith
    simp [abs_of_pos this]

theorem betaLead2_spec {k l : AzInt} {x y : AzBigExpFloat} {xv yv : ℝ} (hx : x.toVal = some (xv : EReal)) (hy : y.toVal = some (yv : EReal)) {P : ℕ}
    (hP : 2 ≤ P) {r : Bool} {A : Encl} (h : betaLead2 k l x y P = some (r, A)) :
    ∃ c : ℝ, IsEncl A c ∧ shiftProd (xv + 1) (k.toInt - 1) * shiftProd (yv + 1) (l.toInt - 1) / shiftProd (xv + yv + 1) (k.toInt + l.toInt - 1) =
      (if r then -1 else 1) * c := by
  have : NeZero P := ⟨by omega⟩
  unfold betaLead2 at h
  split at h
  swap
  · cases h
  have hX : IsEncl (Encl.exact x) xv := ⟨xv, xv, hx, hx, le_rfl, le_rfl⟩
  have hY : IsEncl (Encl.exact y) yv := ⟨yv, yv, hy, hy, le_rfl, le_rfl⟩
  split at h
  swap
  · cases h
  rename_i s₁ N₁ C₁ s₂ N₂ C₂ s₃ N₃ C₃ e1 e2 e3
  rw [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨n1, c1, hN1, hC1, g1⟩ := shiftEncl_spec hP hX e1
  obtain ⟨n2, c2, hN2, hC2, g2⟩ := shiftEncl_spec hP hY e2
  obtain ⟨n3, c3, hN3, hC3, g3⟩ := shiftEncl_spec hP (hX.add (w := P) hY) e3
  have o1 : (1 : AzInt).toInt = 1 := rfl
  rw [o1, Int.cast_one, AzInt.toInt_sub, o1] at g1 g2 g3
  rw [AzInt.toInt_add] at g3
  refine ⟨_, (IsEncl0.div (w := P) (((hN1.mul hP hN2).mul hP hC3).encloses0) ((hC1.mul hP hC2).mul hP hN3)).encloses, ?_⟩
  have hσ : ∀ s : Bool, (if s then (-1 : ℝ) else 1)⁻¹ = if s then -1 else 1 := fun s => by cases s <;> norm_num
  have sgn : (if ((s₁ != s₂) != s₃) = true then (-1 : ℝ) else 1) = (if s₁ then -1 else 1) * (if s₂ then -1 else 1) * (if s₃ then -1 else 1) := by
    cases s₁ <;> cases s₂ <;> cases s₃ <;> norm_num
  rw [g1, g2, g3, sgn]
  simp only [div_eq_mul_inv, mul_inv, hσ, inv_inv]
  ring

theorem betaRatLead2_spec {k l : AzInt} {x y : AzRat} {P : ℕ} (hP : 2 ≤ P) {r : Bool} {A : Encl} (h : betaRatLead2 k l x y P = some (r, A)) :
    ∃ c : ℝ, IsEncl A c ∧ shiftProd (((AzRat.toRat x : ℚ) : ℝ) + 1) (k.toInt - 1) * shiftProd (((AzRat.toRat y : ℚ) : ℝ) + 1) (l.toInt - 1) /
      shiftProd (((AzRat.toRat x : ℚ) : ℝ) + ((AzRat.toRat y : ℚ) : ℝ) + 1) (k.toInt + l.toInt - 1) = (if r then -1 else 1) * c := by
  obtain ⟨c, hc, e⟩ := ratSigned_spec _ (by omega) h
  refine ⟨c, hc, ?_⟩
  have o1 : (1 : AzInt).toInt = 1 := rfl
  rw [← e, AzRat.toRat_mul, AzRat.toRat_mul, AzRat.toRat_inv, Rat.cast_mul, Rat.cast_mul, Rat.cast_inv, toRat_shiftRat, toRat_shiftRat, toRat_shiftRat,
    AzInt.toInt_sub, AzInt.toInt_sub, AzInt.toInt_sub, AzInt.toInt_add, o1, AzRat.toRat_add, AzRat.toRat_add, AzRat.toRat_add, AzRat.toRat_add, AzRat.toRat_one]
  push_cast
  rw [div_eq_mul_inv]

/-! ### Floats and rationals -/

theorem nearSplit?_spec {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal)) {p : ℕ} {k : AzInt} {d : AzBigExpFloat}
    (h : nearSplit? x p = some (k, d)) : ∃ dv : ℝ, d.toVal = some (dv : EReal) ∧ dv ≠ 0 ∧ xv = k.toInt + dv := by
  unfold nearSplit? at h
  split at h
  · split at h
    · cases h
    · rename_i hz
      rw [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨xv, hx, fun h0 => hz ((isZero_iff_toVal x).mpr (by rw [hx, h0, EReal.coe_zero])), ?_⟩
      rw [show (0 : AzInt).toInt = 0 from rfl, Int.cast_zero, zero_add]
  · exact intSplit?_spec hx h

theorem ne_neg_nat_of_not_nonpos_int {t : ℝ} (h : ¬ (t ≤ 0 ∧ ∃ k : ℤ, t = k)) (m : ℕ) : t ≠ -m := fun hm =>
  h ⟨by rw [hm]; simp, -(m : ℤ), by rw [hm]; push_cast; rfl⟩

/-- **`betaNear?` is correct** away from the poles and the zeros of `B`. -/
theorem isTiny6_spec {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal)) (h : isTiny6 x = true) : |xv| < 1 / 64 := by
  unfold isTiny6 at h
  rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  refine (abs_lt_two_zpow_expOf hx).trans_le ?_
  have e : (expOf x).toInt ≤ -6 := by rw [toInt_eq_of_sign, h.1]; simp; omega
  exact (zpow_le_zpow_right₀ (by norm_num) e).trans (by norm_num)

theorem toVal_exactMul_of_coe {x y : AzBigExpFloat} {a b : ℝ} (hx : x.toVal = some (a : EReal)) (hy : y.toVal = some (b : EReal)) :
    (exactMul x y).toVal = some ((a * b : ℝ) : EReal) := by
  rw [toVal_exactMul, hx, hy, Option.bind_some, Option.bind_some, Spec.mul_coe_coe]

/-- The value of an end. -/
theorem betaPolesEnd_rounds {x y : AzBigExpFloat} {a b : ℝ} (hx : x.toVal = some (a : EReal)) (hy : y.toVal = some (b : EReal)) (ha : a ≠ 0) (hb : b ≠ 0)
    (j : ℤ) : Rounds (betaPolesEnd x y j) ((a + b) / (a * b) - (a + b) * (2 : ℝ) ^ j) := by
  intro P _ M
  have hm := toVal_exactMul_of_coe hx hy
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have hn := toVal_abs_of_isFinite (isFinite_of_toVal_coe hm)
  rw [fval_of_toVal_coe hm] at hn
  have hc := toVal_neg_coe (toVal_shiftLeft_of_toVal hn (AzInt.ofInt j))
  rw [AzInt.toInt_ofInt] at hc
  have h3 := toVal_exactMul_of_coe hx hc
  have h4 := toVal_exactMul_of_coe hy hc
  have hnpos : 0 < |a * b| := abs_pos.mpr hab
  have hneg : lt (exactMul x y) zero = true ↔ a * b < 0 := lt_eq_true_iff hm (by rw [toVal_zero, EReal.coe_zero])
  unfold betaPolesEnd
  have key : ∀ (σ : ℝ) (x' y' : AzBigExpFloat), x'.toVal = some ((σ * a : ℝ) : EReal) → y'.toVal = some ((σ * b : ℝ) : EReal) → |a * b| = σ * (a * b) → σ * σ = 1 →
      sumQuotPrecRound [x', y', exactMul x (-((exactMul x y).abs <<< AzInt.ofInt j)), exactMul y (-((exactMul x y).abs <<< AzInt.ofInt j))] [(exactMul x y).abs] P M =
        roundVal P M (some (((a + b) / (a * b) - (a + b) * (2 : ℝ) ^ j : ℝ) : EReal)) := fun σ x' y' h1 h2 hσ hσ2 => by
    have f1 : AllFinite [x', y', exactMul x (-((exactMul x y).abs <<< AzInt.ofInt j)), exactMul y (-((exactMul x y).abs <<< AzInt.ofInt j))] := fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      exacts [isFinite_of_toVal_coe h1, isFinite_of_toVal_coe h2, isFinite_of_toVal_coe h3, isFinite_of_toVal_coe h4]
    have f2 : AllFinite [(exactMul x y).abs] := fun z hz => by
      rw [List.mem_singleton.mp hz]; exact isFinite_of_toVal_coe hn
    have v1 : realSum [x', y', exactMul x (-((exactMul x y).abs <<< AzInt.ofInt j)), exactMul y (-((exactMul x y).abs <<< AzInt.ofInt j))] =
        σ * (a + b) - (a + b) * (|a * b| * (2 : ℝ) ^ j) := by
      simp only [realSum_cons, realSum_nil, fval_of_toVal_coe h1, fval_of_toVal_coe h2, fval_of_toVal_coe h3, fval_of_toVal_coe h4]; ring
    have v2 : realSum [(exactMul x y).abs] = |a * b| := by
      simp only [realSum_cons, realSum_nil, fval_of_toVal_coe hn, add_zero]
    rw [sumQuotPrecRound_eq f1 f2 (by rw [v2]; exact hnpos), v1, v2]
    have hσ0 : σ ≠ 0 := by rintro rfl; norm_num at hσ2
    congr 3
    rw [sub_div, hσ]
    congr 1
    · rw [mul_div_mul_left _ _ hσ0]
    · rw [← hσ]; field_simp
  by_cases h0 : lt (exactMul x y) zero = true
  · rw [ite_eq_left h0, ite_eq_left h0]
    exact key (-1) _ _ (by rw [neg_one_mul]; exact toVal_neg_coe hx) (by rw [neg_one_mul]; exact toVal_neg_coe hy)
      (by rw [abs_of_neg (hneg.mp h0)]; ring) (by norm_num)
  · rw [ite_eq_right h0, ite_eq_right h0]
    exact key 1 _ _ (by rw [one_mul]; exact hx) (by rw [one_mul]; exact hy)
      (by rw [abs_of_nonneg (not_lt.mp fun hc => h0 (hneg.mpr hc))]; ring) (by norm_num)

/-- `B(x, y)` between the ends. -/
theorem beta_poles_bounds {x y : ℝ} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx : |x| < 1 / 64) (hy : |y| < 1 / 64) :
    ∃ θ : ℝ, Real.Gamma x * Real.Gamma y / Real.Gamma (x + y) = (x + y) / (x * y) - (x + y) * θ ∧ 1 / 4 < θ ∧ θ < 4 := by
  obtain ⟨ξ, h1, h2, h3, -⟩ := gamma_triple hx.le hy.le hx0 hy0
  have hxy : |x * y| ≤ 1 / 4096 := by rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
  have hxy0 : x * y ≠ 0 := mul_ne_zero hx0 hy0
  obtain ⟨η, hη⟩ : ∃ η, η = x * y * ξ := ⟨_, rfl⟩
  have hηa : |η| ≤ 3 / 4096 := by rw [hη, abs_mul, abs_of_pos (by linarith : 0 < ξ)]; nlinarith [abs_nonneg (x * y)]
  have hη0 : η ≠ 0 := by rw [hη]; exact mul_ne_zero hxy0 (by linarith)
  have hq := Real.abs_exp_sub_one_sub_id_le (x := -η) (by rw [abs_neg]; linarith)
  -- `θ = (1 − e^(−η))/(xy)`
  have hθ : (1 - Real.exp (-η)) / (x * y) = ξ * ((1 - Real.exp (-η)) / η) := by rw [hη]; field_simp
  have hr : |(1 - Real.exp (-η)) / η - 1| ≤ 1 / 1000 := by
    have e : (1 - Real.exp (-η)) / η - 1 = -(Real.exp (-η) - 1 - -η) / η := by field_simp; ring
    rw [e, abs_div, abs_neg, div_le_iff₀ (abs_pos.mpr hη0)]
    refine hq.trans ?_
    rw [neg_sq, ← sq_abs]; nlinarith [abs_nonneg η]
  obtain ⟨r1, r2⟩ := abs_le.mp hr
  refine ⟨(1 - Real.exp (-η)) / (x * y), ?_, by rw [hθ]; nlinarith, by rw [hθ]; nlinarith⟩
  have g1 : Real.Gamma x = Real.Gamma (1 + x) / x := by rw [add_comm, Real.Gamma_add_one hx0]; field_simp
  have g2 : Real.Gamma y = Real.Gamma (1 + y) / y := by rw [add_comm, Real.Gamma_add_one hy0]; field_simp
  have g3 : (Real.Gamma (x + y))⁻¹ = (x + y) * (Real.Gamma (1 + x + y))⁻¹ := by
    by_cases h0 : x + y = 0
    · rw [h0, Real.Gamma_zero]; simp
    · rw [show 1 + x + y = x + y + 1 by ring, Real.Gamma_add_one h0]; field_simp
  have e : Real.Gamma x * Real.Gamma y / Real.Gamma (x + y) = (x + y) / (x * y) * (Real.Gamma (1 + x) * Real.Gamma (1 + y) / Real.Gamma (1 + x + y)) := by
    rw [div_eq_mul_inv, g3, g1, g2, div_eq_mul_inv _ (Real.Gamma (1 + x + y))]; field_simp
  rw [e, h1, ← hη]
  field_simp; ring

/-- **`betaPoles?` is correct.** -/
theorem betaPoles?_eq {x y : AzBigExpFloat} {a b : ℝ} (hx : x.toVal = some (a : EReal)) (hy : y.toVal = some (b : EReal)) (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : a + b ≠ 0) {p : ℕ} [NeZero p] {mode : RoundingMode} {r : AzBigExpFloat × Ordering} (h : betaPoles? x y p mode = some r) :
    r = roundVal p mode (some ((Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) : ℝ) : EReal)) := by
  unfold betaPoles? at h
  dsimp only at h
  split at h
  swap
  · cases h
  rename_i hc
  rw [Bool.and_eq_true] at hc
  obtain ⟨θ, e, t1, t2⟩ := beta_poles_bounds ha hb (isTiny6_spec hx hc.1) (isTiny6_spec hy hc.2)
  have hl := betaPolesEnd_rounds hx hy ha hb 2
  have hu := betaPolesEnd_rounds hx hy ha hb (-2)
  norm_num at hl hu
  rw [e]
  have hlt : lt x (-y) = true ↔ a < -b := lt_eq_true_iff hx (toVal_neg_coe hy)
  split at h
  · rename_i h1
    have h0 := hlt.mp h1
    have h2 : (a + b) * (1 / 4) > (a + b) * θ := by nlinarith
    exact roundingPossible_eq' p mode hu hl (by linarith) (by nlinarith) (Or.inl fun h5 => by linarith) h
  · rename_i h1
    have h0 : 0 < a + b := lt_of_le_of_ne (by linarith [not_lt.mp fun hc => h1 (hlt.mpr hc)]) hs.symm
    have h2 : (a + b) * θ < (a + b) * 4 := by nlinarith
    exact roundingPossible_eq' p mode hl hu (by linarith) (by nlinarith) (Or.inl fun h5 => by linarith) h

theorem betaNear?_eq {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal)) (hb : b.toVal = some (bv : EReal))
    (hna : ∀ m : ℕ, av ≠ -m) (hnb : ∀ m : ℕ, bv ≠ -m) (hns : ∀ m : ℕ, av + bv ≠ -m) {p : ℕ} [NeZero p] {mode : RoundingMode}
    {r : AzBigExpFloat × Ordering} (h : betaNear? a b p mode = some r) :
    r = roundVal p mode (some ((Real.Gamma av * Real.Gamma bv / Real.Gamma (av + bv) : ℝ) : EReal)) := by
  unfold betaNear? at h
  have ha0 : av ≠ 0 := by simpa using hna 0
  have hb0 : bv ≠ 0 := by simpa using hnb 0
  refine orTry_eq (fun r h => betaPoles?_eq ha hb ha0 hb0 (by simpa using hns 0) h) (fun r h => ?_) h
  split at h
  · cases h
  · rename_i k d hk _
    obtain ⟨dv, hd, h0, e⟩ := nearSplit?_spec ha hk
    obtain ⟨hs, hD⟩ := float_near_data hd h0
    rw [e]; exact betaNearOf_eq h0 hs hD (fun P _ => ⟨bv, bv, hb, hb, le_rfl, le_rfl⟩) hnb (fun P hP t A hl => betaLead_spec hd hb h0 hP hl) h
  · rename_i l d _ hl
    obtain ⟨dv, hd, h0, e⟩ := nearSplit?_spec hb hl
    obtain ⟨hs, hD⟩ := float_near_data hd h0
    rw [e, mul_comm, add_comm av]; exact betaNearOf_eq h0 hs hD (fun P _ => ⟨av, av, ha, ha, le_rfl, le_rfl⟩) hna (fun P hP t A hl => betaLead_spec hd ha h0 hP hl) h
  · rename_i k d l d' hk hl
    obtain ⟨dv, hd, h0, e⟩ := nearSplit?_spec ha hk
    obtain ⟨dv', hd', h0', e'⟩ := nearSplit?_spec hb hl
    obtain ⟨hs, hD⟩ := float_near_data hd h0
    obtain ⟨hs', hD'⟩ := float_near_data hd' h0'
    refine orTry_eq (fun r h => ?_) (fun r h => orTry_eq (fun r h => ?_) (fun r h => ?_) h) h
    · rw [e, e']; exact betaNear2Of_eq h0 h0' hs hs' hD hD' (by rw [← e, ← e']; exact hns) (fun P hP r A hl => betaLead2_spec hd hd' hP hl) h
    · rw [e]
      exact betaNearOf_eq h0 hs hD (fun P _ => ⟨bv, bv, hb, hb, le_rfl, le_rfl⟩) hnb (fun P hP t A hl => betaLead_spec hd hb h0 hP hl) h
    · rw [e', mul_comm, add_comm av]
      exact betaNearOf_eq h0' hs' hD' (fun P _ => ⟨av, av, ha, ha, le_rfl, le_rfl⟩) hna (fun P hP t A hl => betaLead_spec hd' ha h0' hP hl) h

theorem lnGammaRatEncl_encloses (q : AzRat) (w : ℕ) : IsEncl (lnGammaRatEncl q w) ((AzRat.toRat q : ℚ) : ℝ) := by
  have : NeZero (w + 32) := ⟨by omega⟩
  obtain ⟨l, hl, hl1, -⟩ := ofAzRatRound_floor_abs q (w + 32)
  obtain ⟨h, hh, hh1, -⟩ := ofAzRatRound_ceiling_abs q (w + 32)
  exact ⟨l, h, hl, hh, hl1, hh1⟩

theorem betaRatNear1?_eq {a b : AzRat} (hnb : ∀ m : ℕ, ((AzRat.toRat b : ℚ) : ℝ) ≠ -m) {p : ℕ} [NeZero p] {mode : RoundingMode}
    {r : AzBigExpFloat × Ordering} (h : betaRatNear1? a b p mode = some r) :
    r = roundVal p mode (some ((Real.Gamma ((AzRat.toRat a : ℚ) : ℝ) * Real.Gamma ((AzRat.toRat b : ℚ) : ℝ) /
      Real.Gamma (((AzRat.toRat a : ℚ) : ℝ) + ((AzRat.toRat b : ℚ) : ℝ)) : ℝ) : EReal)) := by
  obtain ⟨⟨k, d⟩, hk, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨h0, e⟩ := ratSplit?_spec hk
  obtain ⟨hd0, hs, hD⟩ := rat_near_data h0
  split at h
  swap
  · cases h
  rw [e]
  exact betaNearOf_eq hd0 hs hD (fun P _ => lnGammaRatEncl_encloses b P) hnb (fun P hP t A hl => betaRatLead_spec hP hl) h

/-- **`betaRatNear?` is correct** away from the poles and the zeros of `B`. -/
theorem betaRatNear?_eq {a b : AzRat} (hna : ∀ m : ℕ, ((AzRat.toRat a : ℚ) : ℝ) ≠ -m) (hnb : ∀ m : ℕ, ((AzRat.toRat b : ℚ) : ℝ) ≠ -m)
    (hns : ∀ m : ℕ, ((AzRat.toRat a : ℚ) : ℝ) + ((AzRat.toRat b : ℚ) : ℝ) ≠ -m) {p : ℕ} [NeZero p] {mode : RoundingMode}
    {r : AzBigExpFloat × Ordering} (h : betaRatNear? a b p mode = some r) :
    r = roundVal p mode (some ((Real.Gamma ((AzRat.toRat a : ℚ) : ℝ) * Real.Gamma ((AzRat.toRat b : ℚ) : ℝ) /
      Real.Gamma (((AzRat.toRat a : ℚ) : ℝ) + ((AzRat.toRat b : ℚ) : ℝ)) : ℝ) : EReal)) := by
  unfold betaRatNear? at h
  refine orTry_eq (fun r h => ?_) (fun r h => orTry_eq (fun r h => betaRatNear1?_eq hnb h) (fun r h => ?_) h) h
  · obtain ⟨⟨k, d⟩, hk, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨l, d'⟩, hl, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨h0, e⟩ := ratSplit?_spec hk
    obtain ⟨h0', e'⟩ := ratSplit?_spec hl
    obtain ⟨hd0, hs, hD⟩ := rat_near_data h0
    obtain ⟨hd0', hs', hD'⟩ := rat_near_data h0'
    dsimp only at h
    split at h
    swap
    · cases h
    rw [e, e']; exact betaNear2Of_eq hd0 hd0' hs hs' hD hD' (by rw [← e, ← e']; exact hns) (fun P hP r A hl => betaRatLead2_spec hP hl) h
  · rw [betaRatNear1?_eq hna h, mul_comm (Real.Gamma ((AzRat.toRat b : ℚ) : ℝ)), add_comm ((AzRat.toRat b : ℚ) : ℝ)]

end Azurite.AzBigExpFloat
