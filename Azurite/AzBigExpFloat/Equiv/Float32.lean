/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Float32
public import Azurite.AzBigExpFloat.Equiv.Float64
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
# Correctness of the `Float32` conversions

Lean's `Float32` is a structure around `Float32.Model`, so `(Float32.ofModel m).toModel = m` holds
by definition and everything reduces to the model's unpacked form `UnpackedFloat`, shared with
binary64, whose value `UnpackedFloat.toVal` and format-independent lemmas come from
`Equiv/Float64`.

* `toVal_ofFloat32`: `ofFloat32` is exact.
* `unpack_pack32`: the model's `pack` and `unpack` are inverse on the unpacked floats that binary32
  can hold (`UnpackedFloat.Binary32`), so `ofFloat32 (toFloat32 x mode) = ofUnpacked32 (toUnpacked32
  x mode)` (`ofFloat32_toFloat32`) once `toUnpacked32` is shown to produce such floats.
* `toVal_toUnpacked32_normal`: in the normal range the result is the rounding of `x` to 24 bits;
  `toVal_toUnpacked32_subnormal`: below it, the rounding of `x` to a multiple of `2^-149`.
-/

namespace Azurite.AzBigExpFloat

open Float.Model (UnpackedFloat Format)
open Float.Model.UnpackedFloat (Sign)
open RoundingTarget

/-! ### Values of unpacked floats -/

/-- `ofUnpacked32` is exact. -/
theorem toVal_ofUnpacked32 (u : UnpackedFloat) : toVal (ofUnpacked32 u) = u.toVal := by
  cases u with
  | notANumber => rfl
  | infinity s => cases s <;> rfl
  | zero s => rfl
  | finite s m e hm =>
    show toVal (mkFinite _ _ 24 (AzNat.ofNat m)) = _
    rw [toVal_mkFinite _ _ _ _ (ofNat_ne_zero_of_pos hm), finiteVal_sign, finiteVal_true_eq,
      AzInt.toInt_add, toInt_azIntOfInt, toInt_toAzInt, AzNat.toNat_ofNat, AzNat.toNat_ofNat,
      add_sub_cancel_right]
    simp only [UnpackedFloat.toVal, Option.some.injEq, EReal.coe_eq_coe_iff]
    cases s <;> simp

/-- `ofFloat32` is exact: the value of the result is the value of the `Float32`'s unpacked model. -/
theorem toVal_ofFloat32 (f : Float32) : toVal (ofFloat32 f) = f.toModel.unpack.toVal :=
  toVal_ofUnpacked32 _

/-! ### `pack` and `unpack` -/

/-- The unpacked floats that binary32 encodes faithfully: normal (24-bit mantissa, exponent in
`[−149, 104]`) or subnormal (smaller mantissa, exponent `−149`); the special values always. -/
def _root_.Float.Model.UnpackedFloat.Binary32 : UnpackedFloat → Prop
  | .finite _ m e _ => (2 ^ 23 ≤ m ∧ m < 2 ^ 24 ∧ -149 ≤ e ∧ e ≤ 104) ∨ (m < 2 ^ 23 ∧ e = -149)
  | _ => True

theorem log2_eq_23 {m : ℕ} (h1 : 2 ^ 23 ≤ m) (h2 : m < 2 ^ 24) : m.log2 = 23 := by
  rw [Nat.log2_eq_log_two]
  exact Nat.log_eq_of_pow_le_of_lt_pow h1 h2

theorem log2_lt_23 {m : ℕ} (h0 : 0 < m) (h2 : m < 2 ^ 23) : m.log2 + 1 ≠ 24 := by
  intro h
  have := Nat.log2_self_le h0.ne'
  rw [show m.log2 = 23 by omega] at this
  omega

/-- The model's `unpack` undoes its `pack` on binary32-representable floats. -/
theorem unpack_pack32 (u : UnpackedFloat) (hu : u.Binary32) :
    UnpackedFloat.unpack Format.binary32 (UnpackedFloat.pack Format.binary32 u) = u := by
  cases u with
  | notANumber =>
    unfold UnpackedFloat.pack UnpackedFloat.packedNaN UnpackedFloat.unpack
    simp +decide only [↓reduceIte]
  | infinity s =>
    unfold UnpackedFloat.pack UnpackedFloat.packedInfinity UnpackedFloat.unpack
    simp +decide only [UnpackedFloat.unpackMantissa_packComponents,
      UnpackedFloat.unpackExponent_packComponents, unpackSign_packComponents,
      Sign.ofBitVec_toBitVec, ↓reduceIte]
  | zero s =>
    unfold UnpackedFloat.pack UnpackedFloat.packedZero UnpackedFloat.unpack
    simp +decide only [UnpackedFloat.unpackMantissa_packComponents,
      UnpackedFloat.unpackExponent_packComponents, unpackSign_packComponents,
      Sign.ofBitVec_toBitVec, ↓reduceIte, ↓reduceDIte]
  | finite s m e hm =>
    simp only [UnpackedFloat.Binary32] at hu
    unfold UnpackedFloat.pack
    simp only
    rcases hu with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
    · -- normal
      have hlog := log2_eq_23 h1 h2
      have hbias : (e + (Format.binary32.exponentBias : ℤ)
          + (Format.binary32.mantissaBitsWithoutImplicit : ℤ)).toNat = (e + 150).toNat := by
        show (e + ((2 ^ (8 - 1) - 1 : ℕ) : ℤ) + ((23 : ℕ) : ℤ)).toNat = _
        norm_num
        rw [show e + 127 + 23 = e + 150 by ring]
      have hb : ((e + 150).toNat : ℤ) = e + 150 := Int.toNat_of_nonneg (by omega)
      have hblt : (e + 150).toNat < 255 := by omega
      have hbpos : 0 < (e + 150).toNat := by omega
      rw [hbias, ite_eq_right (by show ¬ 2 ^ 8 ≤ _; omega), ite_eq_left (by rw [hlog]; rfl)]
      unfold UnpackedFloat.unpack
      simp only [UnpackedFloat.unpackMantissa_packComponents,
        UnpackedFloat.unpackExponent_packComponents, unpackSign_packComponents,
        Sign.ofBitVec_toBitVec]
      have hne1 : BitVec.ofNat Format.binary32.exponentBits (e + 150).toNat ≠ -1#_ := by
        rw [Ne, BitVec.toNat_eq, BitVec.toNat_ofNat, BitVec.neg_one_eq_allOnes,
          BitVec.toNat_allOnes]
        show ¬ (e + 150).toNat % 2 ^ 8 = 2 ^ 8 - 1
        omega
      have hne0 : BitVec.ofNat Format.binary32.exponentBits (e + 150).toNat ≠ 0#_ := by
        rw [Ne, BitVec.toNat_eq, BitVec.toNat_ofNat, BitVec.toNat_zero]
        show ¬ (e + 150).toNat % 2 ^ 8 = 0
        omega
      rw [ite_eq_right hne1, ite_eq_right hne0]
      have hmant :
          (1#1 ++ BitVec.ofNat Format.binary32.mantissaBitsWithoutImplicit m).toNat = m := by
        rw [BitVec.toNat_append, BitVec.toNat_ofNat]
        show 1 <<< 23 ||| m % 2 ^ 23 = m
        have h := Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt m (by norm_num : 0 < 2 ^ 23)) 1
        rw [mul_one] at h
        rw [Nat.shiftLeft_eq, one_mul, ← h]
        omega
      have hexp : ((BitVec.ofNat Format.binary32.exponentBits (e + 150).toNat).toNat : ℤ)
          - ((Format.binary32.exponentBias : ℤ) + (Format.binary32.mantissaBitsWithoutImplicit : ℤ))
          = e := by
        rw [BitVec.toNat_ofNat]
        show (((e + 150).toNat % 2 ^ 8 : ℕ) : ℤ)
          - (((2 ^ (8 - 1) - 1 : ℕ) : ℤ) + ((23 : ℕ) : ℤ)) = e
        rw [Nat.mod_eq_of_lt (by omega)]
        norm_num
        omega
      simp only [hmant, hexp]
    · -- subnormal
      subst h2
      have hbias : ((-149 : ℤ) + (Format.binary32.exponentBias : ℤ) +
          (Format.binary32.mantissaBitsWithoutImplicit : ℤ)).toNat = 1 := by
        show ((-149 : ℤ) + ((2 ^ (8 - 1) - 1 : ℕ) : ℤ) + ((23 : ℕ) : ℤ)).toNat = 1
        norm_num
      rw [hbias, ite_eq_right (by show ¬ 2 ^ 8 ≤ 1 + 1; omega),
        ite_eq_right (by show ¬ (m.log2 + 1 = 24); exact log2_lt_23 hm h1)]
      unfold UnpackedFloat.unpack
      have hne0 : BitVec.ofNat 23 m ≠ 0#23 := by
        rw [Ne, BitVec.toNat_eq, BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt h1]
        omega
      have hmant : (BitVec.ofNat 23 m).toNat = m := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h1
      have hexp : (((0#8 : BitVec 8).toNat : ℤ) -
          ((Format.binary32.exponentBias : ℤ) + ((23 : ℕ) : ℤ))) + 1 = -149 := by decide
      simp +decide only [UnpackedFloat.unpackMantissa_packComponents,
        UnpackedFloat.unpackExponent_packComponents, unpackSign_packComponents,
        Sign.ofBitVec_toBitVec, hne0, hmant, hexp, ↓reduceIte, ↓reduceDIte]

/-- The same at the level of `Float32.Model`. -/
theorem model_unpack_pack32 (u : UnpackedFloat) (hu : u.Binary32) :
    (Float32.Model.pack u).unpack = u := by
  show UnpackedFloat.unpack Format.binary32
    (UInt32.ofBitVec (UnpackedFloat.pack Format.binary32 u)).toBitVec = u
  rw [UInt32.toBitVec_ofBitVec]
  exact unpack_pack32 u hu

/-! ### `finishUnpacked32` -/

theorem size_eq_25_iff (n : AzNat) (hn : n.toNat ≤ 2 ^ 24) : n.size = 25 ↔ n.toNat = 2 ^ 24 := by
  rw [← AzNat.size_toNat]
  constructor
  · intro h
    have := Nat.lt_size.mp (show 24 < n.toNat.size by omega)
    omega
  · intro h
    rw [h, Nat.size_pow]

/-- Every result of `finishUnpacked32` is representable, given `|r| ≤ 2^24`, `−149 ≤ t`, and
`t = −149` whenever `|r| < 2^23`. -/
theorem finishUnpacked32_binary32 (s : Bool) (r t : AzInt) (mode : RoundingMode)
    (hr : r.abs.toNat ≤ 2 ^ 24) (ht : -149 ≤ t.toInt)
    (hlow : r.abs.toNat < 2 ^ 23 → t.toInt = -149) :
    (finishUnpacked32 s r t mode).Binary32 := by
  unfold finishUnpacked32
  simp only []
  by_cases h0 : r.abs = 0
  · rw [ite_eq_left h0]; trivial
  · rw [ite_eq_right h0]
    have hpos : 0 < r.abs.toNat := Nat.pos_of_ne_zero (toNat_ne_zero_of_ne_zero h0)
    have hmax : (maxFinite32 (signOfBool s)).Binary32 := by
      unfold maxFinite32; show (_ ∨ _); left; norm_num
    have h1 : (1 : AzInt).toInt = 1 := rfl
    by_cases hc : r.abs.size = 25
    · have h53 : r.abs.toNat = 2 ^ 24 := (size_eq_25_iff r.abs hr).mp hc
      rw [ite_eq_left hc, ite_eq_left hc]
      by_cases hov : azIntOfInt 104 < t + 1
      · rw [ite_eq_left hov]; split_ifs <;> first | exact hmax | trivial
      · rw [ite_eq_right hov]
        rw [AzInt.lt_iff_toInt_lt, toInt_azIntOfInt, AzInt.toInt_add, h1] at hov
        have hM : smallToNat (r.abs.shiftRight 1) = 2 ^ 23 := by
          rw [smallToNat_eq _ (by rw [AzNat.toNat_shiftRight, h53]; norm_num),
            AzNat.toNat_shiftRight, h53]
          norm_num
        rw [dite_eq_left (by rw [hM]; norm_num)]
        show (_ ∨ _)
        rw [hM, AzInt.toInt_add, h1]
        left
        refine ⟨le_rfl, by norm_num, by omega, by omega⟩
    · have hne : r.abs.toNat ≠ 2 ^ 24 := fun h => hc ((size_eq_25_iff r.abs hr).mpr h)
      rw [ite_eq_right hc, ite_eq_right hc]
      by_cases hov : azIntOfInt 104 < t
      · rw [ite_eq_left hov]; split_ifs <;> first | exact hmax | trivial
      · rw [ite_eq_right hov]
        rw [AzInt.lt_iff_toInt_lt, toInt_azIntOfInt] at hov
        have hM : smallToNat r.abs = r.abs.toNat := smallToNat_eq _ (by omega)
        rw [dite_eq_left (by rw [hM]; exact hpos)]
        show (_ ∨ _)
        rw [hM]
        rcases Nat.lt_or_ge r.abs.toNat (2 ^ 23) with hlt | hge
        · right; exact ⟨hlt, hlow hlt⟩
        · left; exact ⟨hge, by omega, ht, by omega⟩

/-- The value of `finishUnpacked32` when it does not overflow (`t ≤ 104`, or `t ≤ 103` with a
carry) and `r` has the sign `s`. -/
theorem toVal_finishUnpacked32 (s : Bool) (r t : AzInt) (mode : RoundingMode)
    (hr : r.abs.toNat ≤ 2 ^ 24) (hsign : r.toInt ≠ 0 → (0 < r.toInt ↔ s = true))
    (hno : t.toInt + (if r.abs.toNat = 2 ^ 24 then 1 else 0) ≤ 104) :
    (finishUnpacked32 s r t mode).toVal
      = some (((r.toInt : ℝ) * (2 : ℝ) ^ t.toInt : ℝ) : EReal) := by
  unfold finishUnpacked32
  simp only []
  have habs : (r.abs.toNat : ℤ) = |r.toInt| := AzInt.abs_toNat_eq r
  have h1 : (1 : AzInt).toInt = 1 := rfl
  by_cases h0 : r.abs = 0
  · rw [ite_eq_left h0]
    have hr0 : r.toInt = 0 := by
      have := congrArg AzNat.toNat h0
      rw [AzNat.toNat_zero] at this
      rw [this] at habs
      exact abs_eq_zero.mp (by exact_mod_cast habs.symm)
    simp [UnpackedFloat.toVal, hr0]
  · rw [ite_eq_right h0]
    have hpos : 0 < r.abs.toNat := Nat.pos_of_ne_zero (toNat_ne_zero_of_ne_zero h0)
    have hr0 : r.toInt ≠ 0 := by
      intro h
      rw [h, abs_zero] at habs
      exact (toNat_ne_zero_of_ne_zero h0) (by exact_mod_cast habs)
    have hsgn := hsign hr0
    have habsR : (r.abs.toNat : ℝ) = |(r.toInt : ℝ)| := by
      rw [← Int.cast_abs, ← habs, Int.cast_natCast]
    have hsgn' : (if signOfBool s = Sign.positive then (1 : ℝ) else -1) = if s then 1 else -1 := by
      cases s <;> simp [signOfBool]
    have hsr : (if s then (1 : ℝ) else -1) * (r.abs.toNat : ℝ) = r.toInt := by
      rcases lt_or_gt_of_ne hr0 with hneg | hpos'
      · have hs : ¬ s = true := fun hs => absurd (hsgn.mpr hs) (not_lt.mpr hneg.le)
        rw [ite_eq_right hs, habsR, abs_of_neg (by exact_mod_cast hneg)]; ring
      · rw [ite_eq_left (hsgn.mp hpos'), habsR, abs_of_pos (by exact_mod_cast hpos')]; ring
    by_cases hc : r.abs.size = 25
    · have h53 : r.abs.toNat = 2 ^ 24 := (size_eq_25_iff r.abs hr).mp hc
      rw [ite_eq_left hc, ite_eq_left hc]
      rw [ite_eq_left h53] at hno
      have hnov : ¬ azIntOfInt 104 < t + 1 := by
        rw [AzInt.lt_iff_toInt_lt, toInt_azIntOfInt, AzInt.toInt_add, h1]; omega
      rw [ite_eq_right hnov]
      have hM : smallToNat (r.abs.shiftRight 1) = 2 ^ 23 := by
        rw [smallToNat_eq _ (by rw [AzNat.toNat_shiftRight, h53]; norm_num),
          AzNat.toNat_shiftRight, h53]
        norm_num
      rw [dite_eq_left (by rw [hM]; norm_num)]
      simp only [UnpackedFloat.toVal, Option.some.injEq, EReal.coe_eq_coe_iff]
      rw [hM, hsgn', AzInt.toInt_add, h1, zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0), ← hsr, h53]
      push_cast
      ring
    · have hne : r.abs.toNat ≠ 2 ^ 24 := fun h => hc ((size_eq_25_iff r.abs hr).mpr h)
      rw [ite_eq_right hc, ite_eq_right hc]
      rw [ite_eq_right hne, add_zero] at hno
      have hnov : ¬ azIntOfInt 104 < t := by
        rw [AzInt.lt_iff_toInt_lt, toInt_azIntOfInt]; omega
      rw [ite_eq_right hnov]
      have hM : smallToNat r.abs = r.abs.toNat := smallToNat_eq _ (by omega)
      rw [dite_eq_left (by rw [hM]; exact hpos)]
      simp only [UnpackedFloat.toVal, Option.some.injEq, EReal.coe_eq_coe_iff]
      rw [hM, hsgn', ← hsr]

/-! ### `toUnpacked32` -/

/-- The finite case of `toUnpacked32`, packaged: the result is `finishUnpacked32` of an integer `r`
that rounds `x / 2^t`, where `t = max (e − 24) (−149)` and `r` has the sign of `x`. -/
theorem toUnpacked32_finite (s : Bool) (e : AzInt) {p : ℕ} {m : AzNat} (hv : FiniteValid p m)
    (mode : RoundingMode) :
    ∃ r t : AzInt, toUnpacked32 (finite s e p m hv) mode = finishUnpacked32 s r t mode ∧
      t.toInt = max (e.toInt - 24) (-149) ∧
      r.toInt = toInt (round intSet mode (finiteVal s e m / (2 : ℝ) ^ t.toInt)) ∧
      (r.toInt ≠ 0 → (0 < r.toInt ↔ s = true)) := by
  unfold toUnpacked32
  simp only []
  set n := coreSignificand p m with hn
  have hn0 : n ≠ 0 := coreSignificand_ne_zero hv
  have hs : n.size = p := size_coreSignificand hv
  clear_value n
  set t : AzInt := max (e - (AzNat.ofNat 24).toAzInt) (azIntOfInt (-149)) with ht_def
  have htI : t.toInt = max (e.toInt - 24) (-149) := by
    rw [ht_def, AzInt.toInt_max, AzInt.toInt_sub, toInt_toAzInt, AzNat.toNat_ofNat,
      toInt_azIntOfInt]
    push_cast
    rfl
  clear_value t
  set k : AzInt := e - (AzNat.ofNat p).toAzInt - t with hk_def
  have hkI : k.toInt = e.toInt - p - t.toInt := by
    rw [hk_def, AzInt.toInt_sub, AzInt.toInt_sub, toInt_toAzInt, AzNat.toNat_ofNat]
  clear_value k
  refine ⟨_, t, rfl, htI, ?_, ?_⟩
  · rw [round_shift_eq s n hn0 k mode, finiteVal_eq_core s e hv, ← hn, finiteVal_sign,
      finiteVal_true_eq, hs, hkI]
    have key : (if s then (1 : ℝ) else -1) * (n.toNat : ℝ) * (2 : ℝ) ^ (e.toInt - p - t.toInt)
        = (if s then 1 else -1) * ((n.toNat : ℝ) * (2 : ℝ) ^ (e.toInt - p)) / 2 ^ t.toInt := by
      rw [zpow_sub₀ (two_ne_zero : (2 : ℝ) ≠ 0)]; ring
    rw [key]
  · intro hr0
    rw [round_shift_eq s n hn0 k mode] at hr0 ⊢
    have hNpos : (0 : ℝ) < (n.toNat : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (toNat_ne_zero_of_ne_zero hn0)
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k.toInt := zpow_pos (by norm_num) _
    cases s with
    | true =>
      simp only [↓reduceIte, one_mul, iff_true] at hr0 ⊢
      have := toInt_round_nonneg mode _ (mul_pos hNpos h2k).le
      omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, iff_false, not_lt] at hr0 ⊢
      exact toInt_round_nonpos mode _ (by nlinarith)

/-- Every result of `toUnpacked32` is representable in binary32. -/
theorem toUnpacked32_binary32 (x : AzBigExpFloat) (mode : RoundingMode) :
    (toUnpacked32 x mode).Binary32 := by
  cases x with
  | nan => trivial
  | infinity s => trivial
  | zero => trivial
  | finite s e p m hv =>
    obtain ⟨r, t, hx, htI, hr, -⟩ := toUnpacked32_finite s e hv mode
    rw [hx]
    have hv0 : finiteVal s e m ≠ 0 := by
      rw [finiteVal_eq_core s e hv]
      exact finiteVal_ne_zero' s e _ (coreSignificand_ne_zero hv)
    obtain ⟨hvlo, hvhi⟩ := abs_finiteVal_bounds s e hv
    have habs : (r.abs.toNat : ℤ) = |r.toInt| := AzInt.abs_toNat_eq r
    have h2t : (0 : ℝ) < (2 : ℝ) ^ t.toInt := zpow_pos (by norm_num) _
    rcases le_or_gt (-125 : ℤ) e.toInt with hlo | hhi
    · -- normal range: `|x / 2^t| ∈ [2^23, 2^24)`
      have ht : t.toInt = e.toInt - 24 := by rw [htI]; exact max_eq_left (by omega)
      have hscale : precScale 2 24 (finiteVal s e m) = (2 : ℝ) ^ t.toInt := by
        rw [precScale_finiteVal s e hv 24, ht]; rfl
      obtain ⟨hlo', hhi'⟩ := abs_div_precScale_bounds (b := 2) (p := 24) (finiteVal s e m) hv0
      rw [hscale] at hlo' hhi'
      obtain ⟨hb1, hb2⟩ := abs_toInt_round_bounds 24 (by norm_num) mode _ (by simpa using hlo')
        (by simpa using hhi')
      rw [← hr] at hb1 hb2
      apply finishUnpacked32_binary32 s r t mode
      · have : (r.abs.toNat : ℤ) ≤ ((2 ^ 24 : ℕ) : ℤ) := by rw [habs]; exact hb2
        exact_mod_cast this
      · omega
      · intro hlt
        exfalso
        have : ((2 ^ (24 - 1) : ℕ) : ℤ) ≤ (r.abs.toNat : ℤ) := by rw [habs]; exact hb1
        have : (2 ^ 23 : ℕ) ≤ r.abs.toNat := by exact_mod_cast this
        omega
    · -- subnormal range: `|x / 2^t| < 2^23`
      have ht : t.toInt = -149 := by rw [htI]; exact max_eq_right (by omega)
      have hsmall : |finiteVal s e m / (2 : ℝ) ^ t.toInt| ≤ ((2 ^ 23 : ℤ) : ℝ) := by
        rw [show ((2 ^ 23 : ℤ) : ℝ) = (2 : ℝ) ^ (23 : ℤ) by norm_num]
        apply le_of_lt
        rw [abs_div, abs_of_pos h2t, div_lt_iff₀ h2t, ht]
        calc |finiteVal s e m| < (2 : ℝ) ^ e.toInt := hvhi
          _ ≤ (2 : ℝ) ^ (-126 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
          _ = (2 : ℝ) ^ (23 : ℤ) * (2 : ℝ) ^ (-149 : ℤ) := by
            rw [← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]; norm_num
      have hb := abs_toInt_round_le mode _ _ hsmall
      rw [← hr] at hb
      have hr52 : r.abs.toNat ≤ 2 ^ 23 := by
        have : (r.abs.toNat : ℤ) ≤ 2 ^ 23 := by rw [habs]; exact hb
        exact_mod_cast this
      exact finishUnpacked32_binary32 s r t mode (by omega) (by omega) (fun _ => ht)

/-- In the normal range of binary32, `toUnpacked32` is the rounding of `x` to 24 bits. -/
theorem toVal_toUnpacked32_normal (s : Bool) (e : AzInt) {p : ℕ} {m : AzNat}
    (hv : FiniteValid p m) (hlo : -125 ≤ e.toInt) (hhi : e.toInt ≤ 127) (mode : RoundingMode) :
    (toUnpacked32 (finite s e p m hv) mode).toVal
      = some (round (precisionSet 2 24) mode (finiteVal s e m)).val := by
  obtain ⟨r, t, hx, htI, hr, hsign⟩ := toUnpacked32_finite s e hv mode
  rw [hx]
  have hv0 : finiteVal s e m ≠ 0 := by
    rw [finiteVal_eq_core s e hv]
    exact finiteVal_ne_zero' s e _ (coreSignificand_ne_zero hv)
  have habs : (r.abs.toNat : ℤ) = |r.toInt| := AzInt.abs_toNat_eq r
  have ht : t.toInt = e.toInt - 24 := by rw [htI]; exact max_eq_left (by omega)
  have hscale : precScale 2 24 (finiteVal s e m) = (2 : ℝ) ^ t.toInt := by
    rw [precScale_finiteVal s e hv 24, ht]; rfl
  obtain ⟨hlo', hhi'⟩ := abs_div_precScale_bounds (b := 2) (p := 24) (finiteVal s e m) hv0
  rw [hscale] at hlo' hhi'
  obtain ⟨hb1, hb2⟩ := abs_toInt_round_bounds 24 (by norm_num) mode _ (by simpa using hlo')
    (by simpa using hhi')
  rw [← hr] at hb1 hb2
  have hr53 : r.abs.toNat ≤ 2 ^ 24 := by
    have : (r.abs.toNat : ℤ) ≤ ((2 ^ 24 : ℕ) : ℤ) := by rw [habs]; exact hb2
    exact_mod_cast this
  rw [toVal_finishUnpacked32 s r t mode hr53 hsign (by rw [ht]; split_ifs <;> omega),
    val_round_precisionSet mode _ hv0, hscale, ← hr]

/-- Below the normal range, `toUnpacked32` is the rounding of `x` to a multiple of `2^-149`. -/
theorem toVal_toUnpacked32_subnormal (s : Bool) (e : AzInt) {p : ℕ} {m : AzNat}
    (hv : FiniteValid p m) (hhi : e.toInt ≤ -126) (mode : RoundingMode) :
    (toUnpacked32 (finite s e p m hv) mode).toVal
      = some ((((toInt (round intSet mode (finiteVal s e m * (2 : ℝ) ^ (149 : ℤ))) : ℝ)
          * (2 : ℝ) ^ (-149 : ℤ) : ℝ)) : EReal) := by
  obtain ⟨r, t, hx, htI, hr, hsign⟩ := toUnpacked32_finite s e hv mode
  rw [hx]
  obtain ⟨-, hvhi⟩ := abs_finiteVal_bounds s e hv
  have habs : (r.abs.toNat : ℤ) = |r.toInt| := AzInt.abs_toNat_eq r
  have ht : t.toInt = -149 := by rw [htI]; exact max_eq_right (by omega)
  have h2t : (0 : ℝ) < (2 : ℝ) ^ t.toInt := zpow_pos (by norm_num) _
  have hsmall : |finiteVal s e m / (2 : ℝ) ^ t.toInt| ≤ ((2 ^ 23 : ℤ) : ℝ) := by
    rw [show ((2 ^ 23 : ℤ) : ℝ) = (2 : ℝ) ^ (23 : ℤ) by norm_num]
    apply le_of_lt
    rw [abs_div, abs_of_pos h2t, div_lt_iff₀ h2t, ht]
    calc |finiteVal s e m| < (2 : ℝ) ^ e.toInt := hvhi
      _ ≤ (2 : ℝ) ^ (-126 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = (2 : ℝ) ^ (23 : ℤ) * (2 : ℝ) ^ (-149 : ℤ) := by
        rw [← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]; norm_num
  have hb := abs_toInt_round_le mode _ _ hsmall
  rw [← hr] at hb
  have hr52 : r.abs.toNat ≤ 2 ^ 23 := by
    have : (r.abs.toNat : ℤ) ≤ 2 ^ 23 := by rw [habs]; exact hb
    exact_mod_cast this
  have hdiv : finiteVal s e m / (2 : ℝ) ^ t.toInt = finiteVal s e m * (2 : ℝ) ^ (149 : ℤ) := by
    rw [ht, div_eq_mul_inv, ← zpow_neg]; norm_num
  rw [toVal_finishUnpacked32 s r t mode (by omega) hsign (by rw [ht]; split_ifs <;> omega), hr,
    hdiv,
    ht]

/-! ### Through `Float32` -/

/-- Converting to a `Float32` and back is `ofUnpacked32 ∘ toUnpacked32`: the model's `pack` and
`unpack` are inverse on every result of `toUnpacked32`. -/
theorem ofFloat32_toFloat32 (x : AzBigExpFloat) (mode : RoundingMode) :
    ofFloat32 (toFloat32 x mode) = ofUnpacked32 (toUnpacked32 x mode) := by
  unfold ofFloat32 toFloat32
  rw [show (Float32.ofModel (Float32.Model.pack (toUnpacked32 x mode))).toModel
    = Float32.Model.pack (toUnpacked32 x mode) from rfl,
    model_unpack_pack32 _ (toUnpacked32_binary32 x mode)]

/-- The headline: in the normal range of binary32, converting a float to a `Float32` in `mode` and
reading it back exactly gives the rounding of its value to 24 bits in `mode`. -/
theorem toVal_ofFloat32_toFloat32_normal (s : Bool) (e : AzInt) {p : ℕ} {m : AzNat}
    (hv : FiniteValid p m) (hlo : -125 ≤ e.toInt) (hhi : e.toInt ≤ 127) (mode : RoundingMode) :
    toVal (ofFloat32 (toFloat32 (finite s e p m hv) mode))
      = some (round (precisionSet 2 24) mode (finiteVal s e m)).val := by
  rw [ofFloat32_toFloat32, toVal_ofUnpacked32, toVal_toUnpacked32_normal s e hv hlo hhi mode]

/-- Below the normal range, the same gives the rounding to a multiple of `2^-149`. -/
theorem toVal_ofFloat32_toFloat32_subnormal (s : Bool) (e : AzInt) {p : ℕ} {m : AzNat}
    (hv : FiniteValid p m) (hhi : e.toInt ≤ -126) (mode : RoundingMode) :
    toVal (ofFloat32 (toFloat32 (finite s e p m hv) mode))
      = some ((((toInt (round intSet mode (finiteVal s e m * (2 : ℝ) ^ (149 : ℤ))) : ℝ)
          * (2 : ℝ) ^ (-149 : ℤ) : ℝ)) : EReal) := by
  rw [ofFloat32_toFloat32, toVal_ofUnpacked32, toVal_toUnpacked32_subnormal s e hv hhi mode]

end Azurite.AzBigExpFloat
