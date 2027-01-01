/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.GammaNear
public import Azurite.AzBigExpFloat.Equiv.NearRound
public import Azurite.AzBigExpFloat.Equiv.GammaNearReal
public import Azurite.AzBigExpFloat.Equiv.GammaBracket
public import Azurite.AzBigExpFloat.Equiv.GammaRatBracket
public import Azurite.AzBigExpFloat.Equiv.PowBase
public import Azurite.AzNat.Equiv.Combinatorics.Factorial
public import Azurite.AzRat.Equiv.Conversion

@[expose] public section

/-!
# Equivalence: `Γ`, `1/Γ` and `ψ` next to an integer

`gammaNear?_eq`, `digammaNear?_eq`, `gammaRatNear?_eq`, `digammaRatNear?_eq`: when the paths of
`GammaNear.lean` answer, they answer with the correct rounding.
-/

namespace Azurite.AzBigExpFloat

open Azurite.DLMF (psiR)
open scoped Nat

/-! ### The distance to the integer -/

/-- What `intSplit?` says. -/
theorem intSplit?_spec {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal)) {p : ℕ} {k : AzInt} {d : AzBigExpFloat}
    (h : intSplit? x p = some (k, d)) : ∃ dv : ℝ, d.toVal = some (dv : EReal) ∧ dv ≠ 0 ∧ xv = k.toInt + dv := by
  unfold intSplit? at h
  dsimp only at h
  split at h
  swap
  · cases h
  generalize (if lt (one <<< AzInt.ofInt (-1)) (subPrecRound x (ofAzInt (truncToAzInt x)) 64 .Nearest).1 = true then truncToAzInt x + 1
    else if lt (subPrecRound x (ofAzInt (truncToAzInt x)) 64 .Nearest).1 (-(one <<< AzInt.ofInt (-1))) = true then truncToAzInt x - 1
    else truncToAzInt x) = k' at h
  split at h
  swap
  · cases h
  rename_i hc
  rw [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨he, hz⟩, -⟩ := hc
  have : NeZero (x.precision?.getD 1 + 1) := ⟨by omega⟩
  rw [subPrecRound_eq_liftVal₂, liftVal₂, hx, toVal_ofAzInt, Option.bind_some, Option.bind_some, Spec.sub_coe_coe] at he hz ⊢
  obtain ⟨h1, h2⟩ := roundVal_coe (x.precision?.getD 1 + 1) .Nearest (xv - k'.toInt)
  rw [h2, compare_eq_iff_eq] at he
  rw [he] at h1
  refine ⟨_, h1, fun h0 => ?_, by ring⟩
  rw [h0, EReal.coe_zero, ← isZero_iff_toVal] at h1
  rw [h0, EReal.coe_zero, h1] at hz; cases hz

/-- What `ratSplit?` says. -/
theorem ratSplit?_spec {x : AzRat} {p : ℕ} {k : AzInt} {d : AzRat} (h : ratSplit? x p = some (k, d)) :
    d.num ≠ 0 ∧ ((AzRat.toRat x : ℚ) : ℝ) = k.toInt + ((AzRat.toRat d : ℚ) : ℝ) := by
  unfold ratSplit? at h
  dsimp only at h
  split at h
  swap
  · cases h
  split at h
  swap
  · cases h
  rename_i hc
  rw [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨hc.1, ?_⟩
  rw [AzRat.toRat_sub, AzRat.toRat_toAzRat_int]; push_cast; ring

/-- `|d| < 2^(−E)` for `E = nearE D > 0`. -/
theorem nearE_spec {D : ℕ → Encl} {a : ℝ} (hD : ∀ P, 0 < P → IsEnclPos (D P) a) (hE : 0 < nearE D) : a < (1 / 2 : ℝ) ^ nearE D := by
  obtain ⟨l, u, -, hu, h0, h1, h2⟩ := hD 64 (by norm_num)
  have hb := abs_lt_two_zpow_expOf hu
  rw [abs_of_pos (h0.trans_le (h1.trans h2))] at hb
  refine lt_of_le_of_lt h2 (hb.trans_le ?_)
  unfold nearE at hE ⊢
  dsimp only at hE ⊢
  by_cases hs : (expOf (D 64).2).sign = true
  · rw [ite_eq_left hs] at hE; exact absurd hE (lt_irrefl 0)
  · rw [ite_eq_right hs, toInt_eq_of_sign, ite_eq_right hs, zpow_neg, zpow_natCast, one_div, inv_pow]

theorem half_pow_sub {b E : ℕ} (h : b ≤ E) : (1 / 2 : ℝ) ^ (E - b) = 2 ^ b * (1 / 2 : ℝ) ^ E := by
  have : (1 / 2 : ℝ) ^ E = (1 / 2) ^ (E - b) * (1 / 2) ^ b := by rw [← pow_add, Nat.sub_add_cancel h]
  rw [this, one_div, inv_pow, inv_pow]; field_simp

/-- `8(n + 1)|d| ≤ 2^(−(E − b))`, for `b = log₂ n + 4`. -/
theorem near_bound {n E : ℕ} {a : ℝ} (hb : n.log2 + 4 ≤ E) (ha0 : 0 ≤ a) (ha : a < (1 / 2 : ℝ) ^ E) :
    8 * ((n : ℝ) + 1) * a ≤ (1 / 2 : ℝ) ^ (E - (n.log2 + 4)) := by
  have h1 : (n : ℝ) + 1 ≤ 2 ^ (n.log2 + 1) := by exact_mod_cast (Nat.lt_log2_self (n := n))
  rw [half_pow_sub hb]
  calc 8 * ((n : ℝ) + 1) * a ≤ 8 * 2 ^ (n.log2 + 1) * (1 / 2 : ℝ) ^ E := by gcongr
    _ = _ := by rw [pow_add, pow_add]; ring

theorem isEnclPos_factorial (n : ℕ) : IsEnclPos (Encl.exact (ofAzNat (AzNat.factorial n))) (n ! : ℝ) := by
  have h := toVal_ofAzNat (AzNat.factorial n)
  rw [AzNat.toNat_factorial] at h
  exact isEnclPos_exact h (by exact_mod_cast Nat.factorial_pos n)

/-! ### The generic paths -/

theorem gammaNearOf_eq {recip : Bool} {k : AzInt} {s : Bool} {D L : ℕ → Encl} {d : ℝ} (hd0 : d ≠ 0) (hs : s = true ↔ d < 0)
    (hD : ∀ P, 0 < P → IsEnclPos (D P) |d|) {p : ℕ} [NeZero p] {mode : RoundingMode} {r : AzBigExpFloat × Ordering}
    (hL : ∀ P, 2 ≤ P → IsEncl (L P) (if recip then (k.abs.toNat ! : ℝ) * |d| else 1 / ((k.abs.toNat ! : ℝ) * |d|)))
    (h : gammaNearOf recip k s D L p mode = some r) :
    r = roundVal p mode (some ((if recip then (Real.Gamma (k.toInt + d))⁻¹ else Real.Gamma (k.toInt + d) : ℝ) : EReal)) := by
  unfold gammaNearOf at h
  dsimp only at h
  obtain ⟨n, hn⟩ : ∃ n, n = k.abs.toNat := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = nearE D := ⟨_, rfl⟩
  rw [← hn, ← hE] at h
  rw [← hn] at hL
  split at h
  swap
  · cases h
  rename_i hc
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨hn1, -⟩, hbE⟩ := hc
  have h72 : 72 ≤ nearGuard := by decide
  have hd := nearE_spec hD (by omega)
  rw [← hE] at hd
  have hda := abs_pos.mpr hd0
  have hbd := near_bound (n := n) (by omega : n.log2 + 4 ≤ E) hda.le hd
  have hsmall : (1 / 2 : ℝ) ^ (E - (n.log2 + 4)) ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ (E - (n.log2 + 4)) ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := by norm_num
  obtain ⟨e, he⟩ : ∃ e, e = E - (n.log2 + 4) := ⟨_, rfl⟩
  rw [← he] at h hbd hsmall
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hd16 : |d| ≤ 1 / 16 := by nlinarith
  have hone := isEnclPos_exact toVal_one' one_pos
  have hpg : 0 < p + nearGuard := by omega
  have hds : s = false ↔ 0 < d := by
    rw [← Bool.not_eq_true, hs, not_lt]; exact ⟨fun h => lt_of_le_of_ne h hd0.symm, le_of_lt⟩
  by_cases hk : k.sign = true
  · -- a positive integer
    rw [ite_eq_left hk] at h
    have hkv : (k.toInt : ℝ) = n := by rw [toInt_eq_of_sign, ite_eq_left hk, hn]; norm_cast
    rw [hkv]
    obtain ⟨F, hF, h1, h2, h3⟩ := gamma_near_nat hn1 hd0 hd16 (by nlinarith)
    have hf := isEnclPos_factorial (n - 1)
    have hf0 : ((n - 1)! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    refine firstSome?_eq (fun P hP r hr => ?_) 1 _ hpg r h
    have hup : (((!s) == decide (2 ≤ n)) != recip) = true ↔ ((1 < F) ↔ recip = false) := by
      rw [h3, ← hds]
      cases s <;> cases recip <;> by_cases h2n : 2 ≤ n <;> simp [h2n]
    obtain ⟨u1, u2⟩ := near_sides (by nlinarith : 2 * |F - 1| ≤ (1 / 2 : ℝ) ^ e) h2 recip hup
    have hP2 : 2 ≤ P + 2 := by omega
    have : NeZero P := ⟨hP.ne'⟩
    have hC : IsEncl (if recip then Encl.div P (Encl.exact one) (Encl.exact (ofAzNat (AzNat.factorial (n - 1)))) else Encl.exact (ofAzNat (AzNat.factorial (n - 1))))
        (if recip then 1 / ((n - 1)! : ℝ) else ((n - 1)! : ℝ)) := by
      cases recip with
      | false => simpa using hf.encloses0.encloses
      | true => simpa only [↓reduceIte] using (IsEncl0.div (w := P) hone.encloses0 hf).encloses
    have := nearFactor?_eq hC hP u1 u2 hr
    rw [this]; congr 3
    cases recip with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hF.symm
    | true => simp only [↓reduceIte]; rw [hF, mul_inv, one_div]
  · -- a pole
    rw [ite_eq_right hk] at h
    have hkv : (k.toInt : ℝ) = -n := by rw [toInt_eq_of_sign, ite_eq_right hk, hn]; push_cast; rfl
    rw [hkv, show -(n : ℝ) + d = d - n by ring]
    obtain ⟨F, hF, h1, h2, h3⟩ := gamma_near_pole hn1 hd0 hd16 (by nlinarith)
    have hf0 : (0 : ℝ) < (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos _
    refine firstSome?_eq_of_le (m := 2) (fun P hP r hr => ?_) 3 _ (by omega) r h
    have hup : ((!s) != recip) = true ↔ ((1 < F) ↔ recip = false) := by
      rw [h3, ← hds]; cases s <;> cases recip <;> simp
    obtain ⟨u1, u2⟩ := near_sides (by nlinarith : 2 * |F - 1| ≤ (1 / 2 : ℝ) ^ e) h2 recip hup
    have : NeZero P := ⟨by omega⟩
    refine nearSigned?_eq (hL P hP) (by omega) u1 u2 ?_ hr
    have hdσ : d = (if s then -1 else 1) * |d| := by
      cases s with
      | true => rw [abs_of_neg (hs.mp rfl)]; simp
      | false => rw [abs_of_pos (hds.mp rfl)]; simp
    have hσ : (if s then (-1 : ℝ) else 1) * (if s then (-1 : ℝ) else 1) = 1 := by cases s <;> norm_num
    have hτ : (-1 : ℝ) ^ n = if n % 2 = 1 then -1 else 1 := by
      rcases Nat.even_or_odd n with hev | hodd
      · rw [hev.neg_one_pow, ite_eq_right (by rw [Nat.even_iff] at hev; omega)]
      · rw [hodd.neg_one_pow, ite_eq_left (Nat.odd_iff.mp hodd)]
    have hsgn : (if (s != (n % 2 == 1)) = true then (-1 : ℝ) else 1) = (if s then -1 else 1) * (-1) ^ n := by
      rw [hτ]; by_cases ho : n % 2 = 1 <;> cases s <;> simp [ho]
    have hτ2 : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
    rw [hsgn, hF]
    obtain ⟨σ, hσ'⟩ : ∃ σ : ℝ, σ = if s then -1 else 1 := ⟨_, rfl⟩
    rw [← hσ'] at hdσ hσ ⊢
    have hσi : σ⁻¹ = σ := inv_eq_of_mul_eq_one_left hσ
    have hτi : ((-1 : ℝ) ^ n)⁻¹ = (-1) ^ n := inv_eq_of_mul_eq_one_left hτ2
    have hdi : d⁻¹ = σ * |d|⁻¹ := by conv_lhs => rw [hdσ, mul_inv, hσi]
    cases recip with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [div_eq_mul_inv, mul_inv, hdi, one_div, mul_inv]; ring
    | true =>
      simp only [↓reduceIte]
      rw [mul_inv, inv_div, div_eq_mul_inv, hτi]
      nth_rw 1 [hdσ]; ring

theorem digammaNearOf_eq {k : AzInt} {s : Bool} {D L : ℕ → Encl} {d : ℝ} (hd0 : d ≠ 0) (hs : s = true ↔ d < 0)
    (hD : ∀ P, 0 < P → IsEnclPos (D P) |d|) {p : ℕ} [NeZero p] {mode : RoundingMode} {r : AzBigExpFloat × Ordering}
    (hL : ∀ P, 2 ≤ P → IsEncl (L P) (1 / |d|)) (h : digammaNearOf k s D L p mode = some r) :
    r = roundVal p mode (some ((psiR (k.toInt + d) : ℝ) : EReal)) := by
  unfold digammaNearOf at h
  dsimp only at h
  obtain ⟨n, hn⟩ : ∃ n, n = k.abs.toNat := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = nearE D := ⟨_, rfl⟩
  rw [← hn, ← hE] at h
  split at h
  swap
  · cases h
  rename_i hc
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨hk, hn1⟩, hbE⟩ := hc
  have h72 : 72 ≤ nearGuard := by decide
  have hd := nearE_spec hD (by omega)
  rw [← hE] at hd
  have hda := abs_pos.mpr hd0
  have hbd := near_bound (n := n) (by omega : n.log2 + 4 ≤ E) hda.le hd
  have hsmall : (1 / 2 : ℝ) ^ (E - (n.log2 + 4)) ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ (E - (n.log2 + 4)) ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := by norm_num
  obtain ⟨e, he⟩ : ∃ e, e = E - (n.log2 + 4) := ⟨_, rfl⟩
  rw [← he] at h hbd hsmall
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hkv : (k.toInt : ℝ) = -n := by rw [toInt_eq_of_sign, ite_eq_right (by rw [hk]; simp), hn]; push_cast; rfl
  rw [hkv, show -(n : ℝ) + d = d - n by ring]
  obtain ⟨F, hF, h1, h2, h3⟩ := psi_near_pole hn1 hd0 (by nlinarith)
  refine firstSome?_eq_of_le (m := 2) (fun P hP r hr => ?_) 3 _ (by omega) r h
  have hup : s = true ↔ ((1 < F) ↔ false = false) := by rw [h3, hs]; simp
  obtain ⟨u1, u2⟩ := near_sides (by nlinarith : 2 * |F - 1| ≤ (1 / 2 : ℝ) ^ e) h2 false hup
  have : NeZero P := ⟨by omega⟩
  refine nearSigned?_eq (hL P hP) (by omega) u1 u2 ?_ hr
  rw [hF]
  cases s with
  | true => rw [abs_of_neg (hs.mp rfl)]; simp [div_neg]
  | false =>
    have : 0 < d := lt_of_le_of_ne (not_lt.mp fun h => by simpa using hs.mpr h) hd0.symm
    rw [abs_of_pos this]; simp

/-! ### Floats and rationals -/

/-- The sign and the enclosure of `|d|` for a float. -/
theorem float_near_data {d : AzBigExpFloat} {dv : ℝ} (hd : d.toVal = some (dv : EReal)) (h0 : dv ≠ 0) :
    (d.isNegative = true ↔ dv < 0) ∧ ∀ P : ℕ, 0 < P → IsEnclPos ((fun _ => Encl.exact d.abs) P) |dv| := by
  obtain ⟨h1, h2⟩ := toVal_sign_of_isNegative hd
  refine ⟨⟨h1, fun h => ?_⟩, fun P _ => isEnclPos_exact ?_ (abs_pos.mpr h0)⟩
  · by_contra hn
    rw [Bool.not_eq_true] at hn
    exact absurd h (not_lt.mpr (h2 hn))
  · rw [toVal_abs, hd, Option.map_some]; congr 1

/-- The same for a rational. -/
theorem rat_near_data {d : AzRat} (h0 : d.num ≠ 0) :
    ((AzRat.toRat d : ℚ) : ℝ) ≠ 0 ∧ ((!d.sign) = true ↔ ((AzRat.toRat d : ℚ) : ℝ) < 0) ∧
      ∀ P : ℕ, 0 < P → IsEnclPos (ratAbsEncl d P) |((AzRat.toRat d : ℚ) : ℝ)| := by
  by_cases hs : d.sign = true
  · have hp := (toRat_sign_iff d h0).mp hs
    refine ⟨hp.ne', ⟨fun h => by simp [hs] at h, fun h => absurd h (not_lt.mpr hp.le)⟩, fun P _ => ?_⟩
    rw [ratAbsEncl, ratAbsVal, ite_eq_left hs, abs_of_pos hp]
    exact lnGammaRatEncl_spec d hp P
  · have hs' : d.sign = false := by simpa using hs
    have hn := toRat_neg_of_sign_false d h0 hs'
    refine ⟨hn.ne, ⟨fun _ => hn, fun _ => by rw [hs']; rfl⟩, fun P _ => ?_⟩
    have hv : ((AzRat.toRat (-d) : ℚ) : ℝ) = -((AzRat.toRat d : ℚ) : ℝ) := by rw [AzRat.toRat_neg, Rat.cast_neg]
    rw [ratAbsEncl, ratAbsVal, ite_eq_right hs, abs_of_neg hn, ← hv]
    exact lnGammaRatEncl_spec (-d) (by rw [hv]; linarith) P

theorem ratNearEncl_spec (q : AzRat) {P : ℕ} (hP : 0 < P) : IsEncl (ratNearEncl q P) ((AzRat.toRat q : ℚ) : ℝ) := by
  have : NeZero P := ⟨hP.ne'⟩
  obtain ⟨l, hl, hl1, -⟩ := ofAzRatRound_floor_abs q P
  obtain ⟨u, hu, hu1, -⟩ := ofAzRatRound_ceiling_abs q P
  exact ⟨l, u, hl, hu, hl1, hu1⟩

theorem toRat_ratAbsVal {d : AzRat} (h0 : d.num ≠ 0) : ((AzRat.toRat (ratAbsVal d) : ℚ) : ℝ) = |((AzRat.toRat d : ℚ) : ℝ)| := by
  unfold ratAbsVal
  by_cases hs : d.sign = true
  · rw [ite_eq_left hs, abs_of_pos ((toRat_sign_iff d h0).mp hs)]
  · rw [ite_eq_right hs, abs_of_neg (toRat_neg_of_sign_false d h0 (by simpa using hs)), AzRat.toRat_neg, Rat.cast_neg]

theorem gammaLead_spec (recip : Bool) (n : ℕ) {a : AzBigExpFloat} {av : ℝ} (ha : a.toVal = some (av : EReal)) (h0 : 0 < av) {P : ℕ} (hP : 2 ≤ P) :
    IsEncl (gammaLead recip n a P) (if recip then (n ! : ℝ) * av else 1 / ((n ! : ℝ) * av)) := by
  have : NeZero P := ⟨by omega⟩
  have hC := (isEnclPos_factorial n).mul hP (isEnclPos_exact ha h0)
  unfold gammaLead
  cases recip with
  | true => simpa only [↓reduceIte] using hC.encloses0.encloses
  | false => simpa only [Bool.false_eq_true, ↓reduceIte] using (IsEncl0.div (w := P) (isEnclPos_exact toVal_one' one_pos).encloses0 hC).encloses

theorem gammaRatLead_spec (recip : Bool) (n : ℕ) {d : AzRat} (h0 : d.num ≠ 0) {P : ℕ} (hP : 2 ≤ P) :
    IsEncl (gammaRatLead recip n d P) (if recip then (n ! : ℝ) * |((AzRat.toRat d : ℚ) : ℝ)| else 1 / ((n ! : ℝ) * |((AzRat.toRat d : ℚ) : ℝ)|)) := by
  have hq : ((AzRat.toRat ((AzNat.factorial n).toAzRat * ratAbsVal d) : ℚ) : ℝ) = (n ! : ℝ) * |((AzRat.toRat d : ℚ) : ℝ)| := by
    rw [AzRat.toRat_mul, AzRat.toRat_toAzRat, AzNat.toNat_factorial, Rat.cast_mul, toRat_ratAbsVal h0, Rat.cast_natCast]
  unfold gammaRatLead
  cases recip with
  | true =>
    simp only [↓reduceIte]
    rw [← hq]; exact ratNearEncl_spec _ (by omega)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← hq, one_div, ← Rat.cast_inv, ← AzRat.toRat_inv]; exact ratNearEncl_spec _ (by omega)

theorem toVal_abs_near {d : AzBigExpFloat} {dv : ℝ} (hd : d.toVal = some (dv : EReal)) : d.abs.toVal = some ((|dv| : ℝ) : EReal) := by
  rw [toVal_abs, hd, Option.map_some]; congr 1

/-- **`gammaNear?` is correct.** -/
theorem gammaNear?_eq {recip : Bool} {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal)) {p : ℕ} [NeZero p] {mode : RoundingMode}
    {r : AzBigExpFloat × Ordering} (h : gammaNear? recip x p mode = some r) :
    r = roundVal p mode (some ((if recip then (Real.Gamma xv)⁻¹ else Real.Gamma xv : ℝ) : EReal)) := by
  obtain ⟨⟨k, d⟩, hkd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨dv, hd, h0, e⟩ := intSplit?_spec hx hkd
  obtain ⟨hs, hD⟩ := float_near_data hd h0
  rw [e]; exact gammaNearOf_eq h0 hs hD (fun P hP => gammaLead_spec recip _ (toVal_abs_near hd) (abs_pos.mpr h0) hP) h

/-- **`digammaNear?` is correct.** -/
theorem digammaNear?_eq {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal)) {p : ℕ} [NeZero p] {mode : RoundingMode}
    {r : AzBigExpFloat × Ordering} (h : digammaNear? x p mode = some r) : r = roundVal p mode (some ((psiR xv : ℝ) : EReal)) := by
  obtain ⟨⟨k, d⟩, hkd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨dv, hd, h0, e⟩ := intSplit?_spec hx hkd
  obtain ⟨hs, hD⟩ := float_near_data hd h0
  rw [e]
  refine digammaNearOf_eq h0 hs hD (fun P hP => ?_) h
  have : NeZero P := ⟨by omega⟩
  exact (IsEncl0.div (w := P) (isEnclPos_exact toVal_one' one_pos).encloses0 (isEnclPos_exact (toVal_abs_near hd) (abs_pos.mpr h0))).encloses

/-- **`gammaRatNear?` is correct.** -/
theorem gammaRatNear?_eq {recip : Bool} {x : AzRat} {p : ℕ} [NeZero p] {mode : RoundingMode} {r : AzBigExpFloat × Ordering}
    (h : gammaRatNear? recip x p mode = some r) :
    r = roundVal p mode (some ((if recip then (Real.Gamma ((AzRat.toRat x : ℚ) : ℝ))⁻¹ else Real.Gamma ((AzRat.toRat x : ℚ) : ℝ) : ℝ) : EReal)) := by
  obtain ⟨⟨k, d⟩, hkd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨h0, e⟩ := ratSplit?_spec hkd
  obtain ⟨hd0, hs, hD⟩ := rat_near_data h0
  rw [e]; exact gammaNearOf_eq hd0 hs hD (fun P hP => gammaRatLead_spec recip _ h0 hP) h

/-- **`digammaRatNear?` is correct.** -/
theorem digammaRatNear?_eq {x : AzRat} {p : ℕ} [NeZero p] {mode : RoundingMode} {r : AzBigExpFloat × Ordering}
    (h : digammaRatNear? x p mode = some r) : r = roundVal p mode (some ((psiR ((AzRat.toRat x : ℚ) : ℝ) : ℝ) : EReal)) := by
  obtain ⟨⟨k, d⟩, hkd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨h0, e⟩ := ratSplit?_spec hkd
  obtain ⟨hd0, hs, hD⟩ := rat_near_data h0
  rw [e]
  refine digammaNearOf_eq hd0 hs hD (fun P hP => ?_) h
  rw [one_div, ← toRat_ratAbsVal h0, ← Rat.cast_inv, ← AzRat.toRat_inv]; exact ratNearEncl_spec _ (by omega)

end Azurite.AzBigExpFloat
