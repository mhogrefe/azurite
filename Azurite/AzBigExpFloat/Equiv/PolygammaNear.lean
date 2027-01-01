/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.PolygammaNear
public import Azurite.AzBigExpFloat.Equiv.GammaNear
public import Azurite.AzBigExpFloat.Equiv.PolygammaBracket

@[expose] public section

/-!
# Equivalence: `ψ⁽ᵐ⁾` next to a negative integer

`polygammaNear?_eq`, `polygammaRatNear?_eq`: when the paths of `PolygammaNear.lean` answer, they
answer with the correct rounding.
-/

namespace Azurite.AzBigExpFloat

open scoped Nat

theorem polygammaNearOf_eq {m : ℕ} (hm : 1 ≤ m) {k : AzInt} {s : Bool} {D Ld : ℕ → Encl} {d : ℝ} (hd0 : d ≠ 0) (hs : s = true ↔ d < 0)
    (hD : ∀ P, 0 < P → IsEnclPos (D P) |d|) {p : ℕ} [NeZero p] {mode : RoundingMode} {r : AzBigExpFloat × Ordering}
    (hLd : ∀ P, 2 ≤ P → IsEncl (Ld P) ((m ! : ℝ) / |d| ^ (m + 1))) (h : polygammaNearOf m k s D Ld p mode = some r) :
    r = roundVal p mode (some ((polygammaR m (k.toInt + d) : ℝ) : EReal)) := by
  unfold polygammaNearOf at h
  dsimp only at h
  obtain ⟨n, hn⟩ : ∃ n, n = k.abs.toNat := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = nearE D := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = n.log2 + 1 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = (m + 1).log2 + 1 := ⟨_, rfl⟩
  rw [← hn, ← hE, ← hl, ← hL] at h
  obtain ⟨e, he⟩ : ∃ e, e = (m + 1) * (E - 1) - (l + L + 3) := ⟨_, rfl⟩
  rw [← he] at h
  split at h
  swap
  · cases h
  rename_i hc
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨hk, hbE⟩, hpe⟩ := hc
  have h72 : 72 ≤ nearGuard := by decide
  have hd := nearE_spec hD (by omega)
  rw [← hE] at hd
  have hda := abs_pos.mpr hd0
  have hnR : (0 : ℝ) ≤ n := n.cast_nonneg
  have hnl : (n : ℝ) + 1 ≤ 2 ^ l := by rw [hl]; exact_mod_cast (Nat.lt_log2_self (n := n))
  have hML : (m : ℝ) + 1 ≤ 2 ^ L := by rw [hL]; exact_mod_cast (Nat.lt_log2_self (n := m + 1)).le
  have hpE : (1 / 2 : ℝ) ^ E * 2 ^ E = 1 := by rw [← mul_pow]; norm_num
  have h2E : (0 : ℝ) < 2 ^ E := by positivity
  have hd4 : |d| ≤ 1 / 4 := by
    refine hd.le.trans ?_
    calc (1 / 2 : ℝ) ^ E ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  have hside : 2 * ((m : ℝ) + 1) * n * (2 * (n + 2)) ^ (m + 1) * |d| < 1 := by
    have h1 : 2 * ((n : ℝ) + 2) ≤ 2 ^ (l + 2) := by rw [pow_add]; linarith
    calc 2 * ((m : ℝ) + 1) * n * (2 * (n + 2)) ^ (m + 1) * |d|
        ≤ 2 * 2 ^ L * 2 ^ l * (2 ^ (l + 2)) ^ (m + 1) * |d| := by gcongr; linarith
      _ < 2 * 2 ^ L * 2 ^ l * (2 ^ (l + 2)) ^ (m + 1) * (1 / 2 : ℝ) ^ E := by gcongr
      _ = 2 ^ (1 + L + l + (l + 2) * (m + 1)) * (1 / 2 : ℝ) ^ E := by
        rw [pow_add 2 (1 + L + l), pow_add 2 (1 + L), pow_add 2 1, pow_mul, pow_one]
      _ ≤ 2 ^ E * (1 / 2 : ℝ) ^ E := 
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (le_trans (by gcongr; norm_num) hbE)) (by positivity)
      _ = 1 := by rw [mul_comm]; exact hpE
  have hkv : (k.toInt : ℝ) = -n := by
    have : k.toInt = -(n : ℤ) := by
      rw [toInt_eq_of_sign, ← hn]
      rcases hk with hk | hk
      · rw [ite_eq_right (by rw [hk]; simp)]
      · rw [hk]; simp
    rw [this]; push_cast; rfl
  rw [hkv, show -(n : ℝ) + d = d - n by ring]
  obtain ⟨F, hF, h1, h2, h3⟩ := polygamma_near_pole (n := n) hm hd0 hd4 hside
  have hbd : 2 * |F - 1| ≤ (1 / 2 : ℝ) ^ e := by
    have hle : l + L + 3 ≤ (m + 1) * (E - 1) := by omega
    have a1 : 2 * |d| ≤ (1 / 2 : ℝ) ^ (E - 1) := by
      have : (1 / 2 : ℝ) ^ E = (1 / 2) ^ (E - 1) * (1 / 2) := by rw [← pow_succ]; congr 1; omega
      linarith
    have a2 : (n : ℝ) + 2 * (m + 1) ≤ 2 ^ (l + L + 1) := by
      have b1 : (2 : ℝ) ≤ 2 ^ l := by rw [hl, pow_succ]; linarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := n.log2)]
      have b2 : (2 : ℝ) ≤ 2 ^ (L + 1) := by rw [pow_succ]; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
      have b3 : (2 : ℝ) ^ (l + L + 1) = 2 ^ l * 2 ^ (L + 1) := by rw [← pow_add]; rfl
      have b4 : (2 : ℝ) ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
      rw [b3]; nlinarith
    rw [he, half_pow_sub hle]
    calc 2 * |F - 1| ≤ 2 * ((2 * |d|) ^ (m + 1) * (n + 2 * (m + 1))) := by linarith
      _ ≤ 2 * (((1 / 2 : ℝ) ^ (E - 1)) ^ (m + 1) * 2 ^ (l + L + 1)) := by gcongr
      _ = 2 ^ (l + L + 2) * (1 / 2 : ℝ) ^ ((m + 1) * (E - 1)) := by rw [← pow_mul, mul_comm (E - 1), pow_succ _ (l + L + 1)]; ring
      _ ≤ 2 ^ (l + L + 3) * (1 / 2 : ℝ) ^ ((m + 1) * (E - 1)) := by gcongr <;> norm_num
  have hds : s = false ↔ 0 < d := by
    rw [← Bool.not_eq_true, hs, not_lt]; exact ⟨fun h => lt_of_le_of_ne h hd0.symm, le_of_lt⟩
  refine firstSome?_eq_of_le (m := 2) (fun P hP r hr => ?_) 3 _ (by omega) r h
  have hup : (!s || m % 2 == 1) = true ↔ ((1 < F) ↔ false = false) := by
    rw [h3, ← hds]; cases s <;> simp
  obtain ⟨u1, u2⟩ := near_sides hbd h2 false hup
  have : NeZero P := ⟨by omega⟩
  refine nearSigned?_eq (hLd P hP) (by omega) u1 u2 ?_ hr
  rw [hF]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hdσ : d = (if s then -1 else 1) * |d| := by
    cases s with
    | true => rw [abs_of_neg (hs.mp rfl)]; simp
    | false => rw [abs_of_pos (hds.mp rfl)]; simp
  have hkey : (-1 : ℝ) ^ (m + 1) / d ^ (m + 1) = (if (!s && m % 2 == 0) = true then -1 else 1) / |d| ^ (m + 1) := by
    conv_lhs => rw [hdσ, mul_pow]
    rcases Nat.even_or_odd m with hev | hodd
    · have h0 : m % 2 = 0 := Nat.even_iff.mp hev
      rw [hev.add_one.neg_one_pow]
      cases s <;> simp [h0, hev.add_one.neg_one_pow]
    · have h1 : m % 2 = 1 := Nat.odd_iff.mp hodd
      rw [hodd.add_one.neg_one_pow]
      cases s <;> simp [h1, hodd.add_one.neg_one_pow]
  calc (-1 : ℝ) ^ (m + 1) * ((m ! : ℝ) / d ^ (m + 1)) * F = (-1) ^ (m + 1) / d ^ (m + 1) * ((m ! : ℝ) * F) := by ring
    _ = _ := by rw [hkey]; ring

theorem toRat_ratPowNat (q : AzRat) : ∀ n : ℕ, ((AzRat.toRat (ratPowNat q n) : ℚ) : ℝ) = ((AzRat.toRat q : ℚ) : ℝ) ^ n
  | 0 => by simp [ratPowNat]
  | n + 1 => by rw [ratPowNat, AzRat.toRat_mul, Rat.cast_mul, toRat_ratPowNat q n, pow_succ]

/-- **`polygammaNear?` is correct.** -/
theorem polygammaNear?_eq {m : ℕ} (hm : 1 ≤ m) {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal)) {p : ℕ} [NeZero p]
    {mode : RoundingMode} {r : AzBigExpFloat × Ordering} (h : polygammaNear? m x p mode = some r) :
    r = roundVal p mode (some ((polygammaR m xv : ℝ) : EReal)) := by
  obtain ⟨⟨k, d⟩, hkd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨dv, hd, h0, e⟩ := intSplit?_spec hx hkd
  obtain ⟨hs, hD⟩ := float_near_data hd h0
  rw [e]
  refine polygammaNearOf_eq hm h0 hs hD (fun P hP => ?_) h
  have : NeZero P := ⟨by omega⟩
  exact (IsEncl0.div (w := P) (isEnclPos_factorial m).encloses0
    ((isEnclPos_exact (toVal_abs_near hd) (abs_pos.mpr h0)).powBin hP (m + 1))).encloses

/-- **`polygammaRatNear?` is correct.** -/
theorem polygammaRatNear?_eq {m : ℕ} (hm : 1 ≤ m) {x : AzRat} {p : ℕ} [NeZero p] {mode : RoundingMode} {r : AzBigExpFloat × Ordering}
    (h : polygammaRatNear? m x p mode = some r) :
    r = roundVal p mode (some ((polygammaR m ((AzRat.toRat x : ℚ) : ℝ) : ℝ) : EReal)) := by
  obtain ⟨⟨k, d⟩, hkd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨h0, e⟩ := ratSplit?_spec hkd
  obtain ⟨hd0, hs, hD⟩ := rat_near_data h0
  rw [e]
  refine polygammaNearOf_eq hm hd0 hs hD (fun P hP => ?_) h
  have hq : ((AzRat.toRat ((AzNat.factorial m).toAzRat * (ratPowNat (ratAbsVal d) (m + 1))⁻¹) : ℚ) : ℝ) =
      (m ! : ℝ) / |((AzRat.toRat d : ℚ) : ℝ)| ^ (m + 1) := by
    rw [AzRat.toRat_mul, AzRat.toRat_toAzRat, AzNat.toNat_factorial, AzRat.toRat_inv, Rat.cast_mul, Rat.cast_inv, toRat_ratPowNat,
      toRat_ratAbsVal h0, Rat.cast_natCast, div_eq_mul_inv]
  rw [← hq]; exact ratNearEncl_spec _ (by omega)

end Azurite.AzBigExpFloat
