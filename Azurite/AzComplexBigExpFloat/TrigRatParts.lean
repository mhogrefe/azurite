/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.TanhParts
public import Azurite.AzComplexBigExpFloat.ExpGaussianRat

@[expose] public section

/-!
# The parts of `sin w`, `cos w` and `tanh w` for a Gaussian rational `w`

`trigHypRatPart sn sh a b` is `f(a) h(b)` as in `SinCosParts.lean`, and `tanhRatPartRound im a b` a part of `tanh (a + ib)` as
in `TanhParts.lean`, for rational `a ≠ 0` and `b ≠ 0`, correctly rounded; `a` and `b` are not rounded first.

If both denominators are powers of `2`, the numbers are floats, and the functions for floats are used; these are fast also for
extremely small numbers.  Otherwise the certified loops use the enclosures of the real functions at rationals, without special
cases for small numbers: a working precision of a few times the number of bits of `a` and `b` is enough.  The real part of
`tanh` for a large `|a|` is next to `±1`, although `a` may be short, so it needs `tanhFarAt?`.
-/

namespace Azurite

open AzBigExpFloat Filter Topology

variable {a b : AzRat}

theorem isNormal_dyadicFloat (h : isDyadic a = true) (h0 : a.num ≠ 0) : (dyadicFloat a).isNormal = true := by
  have hv := dyadicFloat_spec h
  refine (isNormal_iff_isFinite_ne_zero _).mpr ⟨isFinite_of_toVal_coe hv, fun hz => ?_⟩
  rw [hz, toVal_zero, ← EReal.coe_zero, Option.some.injEq, EReal.coe_eq_coe_iff] at hv
  exact toRat_ne_zero h0 (by exact_mod_cast hv.symm)

theorem fval_dyadicFloat (h : isDyadic a = true) : fval (dyadicFloat a) = (a.toRat : ℝ) :=
  fval_of_toVal_coe (dyadicFloat_spec h)

/-! ### Enclosures -/

/-- The enclosures of `sin a` or `cos a`. -/
def sinCosRatEncl (sn : Bool) (a : AzRat) : ℕ → Encl := if sn then sinRatEncl a else cosRatBracket a

theorem sinCosRatEncl_eCv (sn : Bool) (ha : a.num ≠ 0) :
    ECv (sinCosRatEncl sn a) (if sn then Real.sin (a.toRat : ℝ) else Real.cos (a.toRat : ℝ)) := by
  unfold sinCosRatEncl
  cases sn
  · exact cosRatEncl_eCv a
  · exact sinRatEncl_eCv ha

/-- The enclosures of `sinh b` or `cosh b`. -/
def hypRatEncl (sh : Bool) (b : AzRat) : ℕ → Encl :=
  linEncl one (if sh then -one else one) two (expRatBracket b) (expRatBracket (-b))

theorem hypRatEncl_eCv (sh : Bool) (b : AzRat) :
    ECv (hypRatEncl sh b) (if sh then Real.sinh (b.toRat : ℝ) else Real.cosh (b.toRat : ℝ)) := by
  have hn := expRatEncl_eCv (-b)
  rw [AzRat.toRat_neg, Rat.cast_neg] at hn
  unfold hypRatEncl
  cases sh
  · have h := ECv.lin toVal_one' toVal_one' toVal_two' two_pos (expRatEncl_eCv b) hn
    simp only [Bool.false_eq_true, ↓reduceIte]
    convert h using 1
    rw [Real.cosh_eq]; ring
  · have h := ECv.lin toVal_one' (toVal_neg_of_coe toVal_one') toVal_two' two_pos (expRatEncl_eCv b) hn
    simp only [↓reduceIte]
    convert h using 1
    rw [Real.sinh_eq]; ring

/-- The sign of a rational number that is not `0`. -/
theorem sign_toRat (hb : b.num ≠ 0) : if (!b.sign) = true then (b.toRat : ℝ) < 0 else 0 ≤ (b.toRat : ℝ) := by
  have h := toRat_sign_iff b hb
  have h0 : (b.toRat : ℝ) ≠ 0 := by exact_mod_cast toRat_ne_zero hb
  cases hs : b.sign
  · simp only [Bool.not_false, ↓reduceIte]
    refine lt_of_le_of_ne (not_lt.mp fun h' => ?_) h0
    rw [h.mpr h'] at hs
    exact absurd hs (by simp)
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact (h.mp hs).le

/-- The enclosures of `f(a) h(b)`. -/
def trigHypRatEncl (sn sh : Bool) (a b : AzRat) : ℕ → Encl :=
  if sh then mulEncl (!b.sign) (hypRatEncl true b) (sinCosRatEncl sn a)
  else prodEncl (hypRatEncl false b) (sinCosRatEncl sn a)

theorem trigHypRatEncl_eCv (sn sh : Bool) (ha : a.num ≠ 0) (hb : b.num ≠ 0) :
    ECv (trigHypRatEncl sn sh a b) (0 + trigHypVal sn sh (a.toRat : ℝ) (b.toRat : ℝ)) := by
  have hT := sinCosRatEncl_eCv sn ha
  rw [zero_add]
  unfold trigHypRatEncl trigHypVal
  cases sh
  · have h := (hypRatEncl_eCv false b).prod (Real.cosh_pos _).le hT
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    rwa [mul_comm] at h
  · have hs : if (!b.sign) = true then Real.sinh (b.toRat : ℝ) ≤ 0 else 0 ≤ Real.sinh (b.toRat : ℝ) := by
      have := sign_toRat hb
      split_ifs at this ⊢
      · exact Real.sinh_nonpos_iff.mpr this.le
      · exact Real.sinh_nonneg_iff.mpr this
    have h := (hypRatEncl_eCv true b).mul hT (!b.sign) hs
    simp only [↓reduceIte] at h ⊢
    rwa [mul_comm] at h

/-! ### The products -/

/-- The bits by which `f(a) h(b)`, or its difference from `1` for `cos a cosh b`, is small: the loop starts with as many extra
bits. -/
def trigHypExtra (sn sh : Bool) (a b : AzRat) : ℕ :=
  if sn || sh then (if sn then ratTinyExtra a else 0) + (if sh then ratTinyExtra b else 0)
  else 2 * min (ratTinyExtra a) (ratTinyExtra b)

theorem irrational_trigHyp_toRat (sn sh : Bool) (ha : a.num ≠ 0) (hb : b.num ≠ 0) :
    Irrational (0 + (0 + trigHypVal sn sh (a.toRat : ℝ) (b.toRat : ℝ))) := by
  rw [zero_add, zero_add]
  exact irrational_trig_mul_hyp sn sh (toRat_ne_zero ha) (toRat_ne_zero hb)

/-- `f(a) h(b)` for rational `a ≠ 0` and `b ≠ 0`, rounded to precision `p` with `mode`, and the comparison with the exact
value. -/
def trigHypRatPart (sn sh : Bool) (a b : AzRat) (ha : a.num ≠ 0) (hb : b.num ≠ 0) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if h : isDyadic a = true ∧ isDyadic b = true then
    trigHypPart sn sh (dyadicFloat a) (dyadicFloat b) (isNormal_dyadicFloat h.1 ha) (isNormal_dyadicFloat h.2 hb) p mode
  else zivLoopCertified (shiftApprox zero (trigHypRatEncl sn sh a b)) p mode
    (p + zivGuardBits + trigHypExtra sn sh a b)
    (shiftApprox_isSome_exists toVal_zero_coe (trigHypRatEncl_eCv sn sh ha hb) (irrational_trigHyp_toRat sn sh ha hb) p mode _
      (by unfold zivGuardBits; omega))

/-- **`f(a) h(b)` is correctly rounded** at rationals. -/
theorem trigHypRatPart_eq (sn sh : Bool) (ha : a.num ≠ 0) (hb : b.num ≠ 0) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    trigHypRatPart sn sh a b ha hb p mode
      = roundVal p mode (some ((trigHypVal sn sh (a.toRat : ℝ) (b.toRat : ℝ) : ℝ) : EReal)) := by
  unfold trigHypRatPart
  split_ifs with h
  · rw [trigHypPart_eq, fval_dyadicFloat h.1, fval_dyadicFloat h.2]
  · rw [shiftApprox_loop_eq toVal_zero_coe (trigHypRatEncl_eCv sn sh ha hb) (irrational_trigHyp_toRat sn sh ha hb) p mode
      (by unfold zivGuardBits; omega), zero_add, zero_add]

/-! ### The parts of `tanh` -/

theorem double_spec (ha : a.num ≠ 0) : (a + a).num ≠ 0 ∧ ((a + a).toRat : ℝ) = 2 * (a.toRat : ℝ) := by
  have h : (a + a).toRat = 2 * a.toRat := by rw [AzRat.toRat_add]; ring
  refine ⟨fun h0 => ?_, by rw [h]; push_cast; ring⟩
  have := (AzRat.toRat_eq_zero_iff _).mpr h0
  have h2 : (2 * a.toRat : ℚ) = 0 := by rw [← h]; exact_mod_cast this
  exact toRat_ne_zero ha (by linarith)

/-- A float in `(0, a²]`. -/
def sqLow (a : AzRat) : AzBigExpFloat := (ofAzRatRound (a * a) 64 .Floor).1

theorem sqLow_spec (ha : a.num ≠ 0) : ∃ c : ℝ, (sqLow a).toVal = some (c : EReal) ∧ 0 < c ∧ c ≤ (a.toRat : ℝ) ^ 2 := by
  have h0 : (0 : ℝ) < (a.toRat : ℝ) ^ 2 := by
    have : (a.toRat : ℝ) ≠ 0 := by exact_mod_cast toRat_ne_zero ha
    positivity
  obtain ⟨c, hc, h1, -⟩ := roundVal_floor_pos 64 h0
  obtain ⟨c', hc', h2, -⟩ := roundVal_floor_abs 64 ((a.toRat : ℝ) ^ 2)
  rw [hc, Option.some.injEq, EReal.coe_eq_coe_iff] at hc'
  subst hc'
  refine ⟨c, ?_, h1, h2⟩
  unfold sqLow
  rw [ofAzRatRound_eq_roundVal, AzRat.toRat_mul]
  rw [pow_two] at hc
  push_cast
  exact hc

/-- The enclosures of `2D = 2 sinh² a + 2 cos² b`, with positive lower ends. -/
def tanhDenRatEncl (a b : AzRat) : ℕ → Encl :=
  let c := sqLow a
  fun w =>
    let d := linEncl two two one (sqEncl (hypRatEncl true a)) (sqEncl (cosRatBracket b)) w
    (maxOf d.1 c, d.2)

theorem tanhDenRatEncl_eCv (ha : a.num ≠ 0) (b : AzRat) :
    ECv (tanhDenRatEncl a b) (2 * Real.sinh (a.toRat : ℝ) ^ 2 + 2 * Real.cos (b.toRat : ℝ) ^ 2) := by
  have hS := (hypRatEncl_eCv true a).sq
  simp only [↓reduceIte] at hS
  have h := ECv.lin toVal_two' toVal_two' toVal_one' one_pos hS (cosRatEncl_eCv b).sq
  rw [div_one] at h
  obtain ⟨c, hc, -, h2⟩ := sqLow_spec ha
  refine h.maxLow hc ?_
  have h1 : (a.toRat : ℝ) ^ 2 ≤ Real.sinh (a.toRat : ℝ) ^ 2 := by
    rw [← sq_abs (a.toRat : ℝ), ← sq_abs (Real.sinh _), Real.abs_sinh]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.self_le_sinh_iff.mpr (abs_nonneg _)) 2
  have h3 := sq_nonneg (Real.cos (b.toRat : ℝ))
  have h4 := sq_nonneg (a.toRat : ℝ)
  linarith

/-- The enclosures of a part of `tanh (a + bi)`. -/
def tanhRatEncl (im : Bool) (a b : AzRat) : ℕ → Encl :=
  divEncl (if im then sinRatEncl (b + b) else hypRatEncl true (a + a)) (tanhDenRatEncl a b)

theorem tanhRatEncl_eCv (im : Bool) (ha : a.num ≠ 0) (hb : b.num ≠ 0) :
    ECv (tanhRatEncl im a b) (0 + tanhPart im (a.toRat : ℝ) (b.toRat : ℝ)) := by
  obtain ⟨a1, a2⟩ := double_spec ha
  obtain ⟨b1, b2⟩ := double_spec hb
  have hN : ECv (if im then sinRatEncl (b + b) else hypRatEncl true (a + a))
      (if im then Real.sin (2 * (b.toRat : ℝ)) else Real.sinh (2 * (a.toRat : ℝ))) := by
    cases im
    · have := hypRatEncl_eCv true (a + a)
      simpa only [↓reduceIte, Bool.false_eq_true, a2] using this
    · have := sinRatEncl_eCv b1
      simpa only [↓reduceIte, b2] using this
  obtain ⟨c, hc, hc0, -⟩ := sqLow_spec ha
  rw [zero_add, tanhPart_eq_div]
  refine hN.div (tanhDenRatEncl_eCv ha b) hc0 fun w hw => ?_
  have hS := (hypRatEncl_eCv true a).sq
  obtain ⟨ε, -, h⟩ := ECv.lin toVal_two' toVal_two' toVal_one' one_pos hS (cosRatEncl_eCv b).sq
  obtain ⟨lo, hi, hlo, -, -⟩ := h w hw
  exact ⟨_, toVal_maxOf hlo hc, le_max_right _ _⟩

theorem irrational_tanhPart_toRat (im : Bool) (ha : a.num ≠ 0) (hb : b.num ≠ 0) :
    Irrational (0 + (0 + tanhPart im (a.toRat : ℝ) (b.toRat : ℝ))) := by
  rw [zero_add, zero_add]
  exact irrational_tanhPart im (toRat_ne_zero ha) (toRat_ne_zero hb)

/-- `tanhFarAt?` for rationals; enough bits of `cos 2b` show its sign. -/
def tanhFarRat? (a b : AzRat) (p : ℕ) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  tanhFarAt? (!a.sign) (tanhRatN a) (fun _ => cosRatBracket (b + b) (64 + 2 * (b.num.size + b.den.size))) p mode

theorem tanhFarRat?_eq (ha : a.num ≠ 0) (hb : b.num ≠ 0) {p : ℕ} [NeZero p] {mode : RoundingMode}
    {r : AzBigExpFloat × Ordering} (h : tanhFarRat? a b p mode = some r) :
    r = roundVal p mode (some ((tanhPart false (a.toRat : ℝ) (b.toRat : ℝ) : ℝ) : EReal)) := by
  refine tanhFarAt?_eq ?_ (tanhRatN_le a) ?_ h
  · exact sign_toRat ha
  · rw [← (double_spec hb).2]
    exact isEncl_of_eCv (cosRatEncl_eCv (b + b)) (by omega)

/-- A part of `tanh (a + bi)` for rational `a ≠ 0` and `b ≠ 0`, rounded to precision `p` with `mode`, and the comparison with
the exact value. -/
def tanhRatPartRound (im : Bool) (a b : AzRat) (ha : a.num ≠ 0) (hb : b.num ≠ 0) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if h : isDyadic a = true ∧ isDyadic b = true then
    tanhPartRound im (dyadicFloat a) (dyadicFloat b) (isNormal_dyadicFloat h.1 ha) (isNormal_dyadicFloat h.2 hb) p mode
  else match if im then none else tanhFarRat? a b p mode with
  | some r => r
  | none => zivLoopCertified (shiftApprox zero (tanhRatEncl im a b)) p mode
    (p + zivGuardBits + ratTinyExtra (if im then b else a))
    (shiftApprox_isSome_exists toVal_zero_coe (tanhRatEncl_eCv im ha hb) (irrational_tanhPart_toRat im ha hb) p mode _
      (by unfold zivGuardBits; omega))

/-- **The parts of `tanh (a + bi)` are correctly rounded** at rationals. -/
theorem tanhRatPartRound_eq (im : Bool) (ha : a.num ≠ 0) (hb : b.num ≠ 0) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    tanhRatPartRound im a b ha hb p mode
      = roundVal p mode (some ((tanhPart im (a.toRat : ℝ) (b.toRat : ℝ) : ℝ) : EReal)) := by
  unfold tanhRatPartRound
  by_cases h : isDyadic a = true ∧ isDyadic b = true
  · rw [dite_eq_left h, tanhPartRound_eq, fval_dyadicFloat h.1, fval_dyadicFloat h.2]
  · rw [dite_eq_right h]
    split
    · next r hr =>
      cases im
      · exact tanhFarRat?_eq ha hb hr
      · exact absurd hr (by simp)
    · rw [shiftApprox_loop_eq toVal_zero_coe (tanhRatEncl_eCv im ha hb) (irrational_tanhPart_toRat im ha hb) p mode
        (by unfold zivGuardBits; omega), zero_add, zero_add]

end Azurite
