/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.RecipTrig
public import Azurite.AzComplexBigExpFloat.TrigRatParts
public import Azurite.AzBigExpFloat.SecWithPeriod
public import Azurite.AzBigExpFloat.Csc
public import Azurite.AzBigExpFloat.Cot
public import Azurite.AzBigExpFloat.SechRat
public import Azurite.AzBigExpFloat.CschRat
public import Azurite.AzBigExpFloat.CothRat

@[expose] public section

/-!
# `sec w`, `csc w` and `cot w` for a Gaussian rational `w`

`secGaussianRatPrecRound`, `cscGaussianRatPrecRound` and `cotGaussianRatPrecRound` round each part once; `w` is not rounded first.
The formulas are those of `RecipTrig.lean`.  As in `TrigRatParts.lean`, numbers with powers of `2` as denominators are floats, and the
functions for floats are used; otherwise the certified loops use the enclosures of the real functions at rationals.  `csc 0` and
`cot 0` are `NaN` in both parts.

`Equiv/RecipTrigGaussianRat.lean` proves the results correctly rounded.
-/

namespace Azurite

open AzBigExpFloat Filter Topology

variable {a b : AzRat}

/-! ### Enclosures -/

/-- The enclosures of `D = f(a)² + sinh² b`, `f` the sine for `cs` and the cosine otherwise, with positive lower ends. -/
def recipDenRatEncl (cs : Bool) (a b : AzRat) : ℕ → Encl :=
  let c := sqLow b
  fun w =>
    let d := linEncl one one one (sqEncl (sinCosRatEncl cs a)) (sqEncl (hypRatEncl true b)) w
    (maxOf d.1 c, d.2)

theorem recipDenRatEncl_eCv (cs : Bool) (ha : a.num ≠ 0) (hb : b.num ≠ 0) :
    ECv (recipDenRatEncl cs a b) ((if cs then Real.sin (a.toRat : ℝ) else Real.cos (a.toRat : ℝ)) ^ 2
        + Real.sinh (b.toRat : ℝ) ^ 2) ∧ ∃ c : ℝ, 0 < c ∧
      ∀ w, 64 ≤ w → ∃ l : ℝ, (recipDenRatEncl cs a b w).1.toVal = some (l : EReal) ∧ c ≤ l := by
  have hS := (hypRatEncl_eCv true b).sq
  simp only [↓reduceIte] at hS
  have h := ECv.lin toVal_one' toVal_one' toVal_one' one_pos (sinCosRatEncl_eCv cs ha).sq hS
  rw [div_one, one_mul, one_mul] at h
  obtain ⟨c, hc, hc0, hc1⟩ := sqLow_spec hb
  have h1 : (b.toRat : ℝ) ^ 2 ≤ Real.sinh (b.toRat : ℝ) ^ 2 := by
    rw [← sq_abs (b.toRat : ℝ), ← sq_abs (Real.sinh _), Real.abs_sinh]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.self_le_sinh_iff.mpr (abs_nonneg _)) 2
  refine ⟨h.maxLow hc (by nlinarith [sq_nonneg (if cs then Real.sin (a.toRat : ℝ) else Real.cos (a.toRat : ℝ))]), c, hc0,
    fun w hw => ?_⟩
  obtain ⟨ε, -, h'⟩ := h
  obtain ⟨lo, hi, hlo, -, -⟩ := h' w hw
  exact ⟨_, toVal_maxOf hlo hc, le_max_right _ _⟩

/-- The enclosures of `recipPart cs im a b`. -/
def recipRatEncl (cs im : Bool) (a b : AzRat) : ℕ → Encl :=
  divEncl (trigHypRatEncl (cs != im) im a b) (recipDenRatEncl cs a b)

theorem recipRatEncl_eCv (cs im : Bool) (ha : a.num ≠ 0) (hb : b.num ≠ 0) :
    ECv (recipRatEncl cs im a b) (0 + recipPart cs im (a.toRat : ℝ) (b.toRat : ℝ)) := by
  obtain ⟨h1, c, hc, h2⟩ := recipDenRatEncl_eCv cs ha hb
  have h := trigHypRatEncl_eCv (cs != im) im ha hb
  rw [zero_add] at h ⊢
  exact h.div h1 hc h2

/-- The enclosures of `cotPart im a b`. -/
def cotRatEncl (im : Bool) (a b : AzRat) : ℕ → Encl :=
  divEncl (linEncl one zero two (if im then hypRatEncl true (b + b) else sinRatEncl (a + a)) (fun _ => (zero, zero)))
    (recipDenRatEncl true a b)

theorem cotRatEncl_eCv (im : Bool) (ha : a.num ≠ 0) (hb : b.num ≠ 0) :
    ECv (cotRatEncl im a b) (0 + cotPart im (a.toRat : ℝ) (b.toRat : ℝ)) := by
  obtain ⟨h1, c, hc, h2⟩ := recipDenRatEncl_eCv true ha hb
  obtain ⟨a1, a2⟩ := double_spec ha
  obtain ⟨b1, b2⟩ := double_spec hb
  have hN : ECv (if im then hypRatEncl true (b + b) else sinRatEncl (a + a))
      (if im then Real.sinh (2 * (b.toRat : ℝ)) else Real.sin (2 * (a.toRat : ℝ))) := by
    cases im
    · simpa only [Bool.false_eq_true, ↓reduceIte, a2] using sinRatEncl_eCv a1
    · simpa only [↓reduceIte, b2] using hypRatEncl_eCv true (b + b)
  have h := (ECv.lin toVal_one' toVal_zero_coe toVal_two' two_pos hN (ECv.exact toVal_zero_coe)).div h1 hc h2
  unfold cotRatEncl
  convert h using 1
  rw [zero_add]
  unfold cotPart
  simp only [↓reduceIte]
  congr 1
  cases im <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [Real.sin_two_mul]; ring
  · rw [Real.sinh_two_mul]; ring

/-! ### The rounded parts -/

theorem irrational_recip_toRat (cs im : Bool) (ha : a.num ≠ 0) (hb : b.num ≠ 0) :
    Irrational (0 + (0 + recipPart cs im (a.toRat : ℝ) (b.toRat : ℝ))) ∧
      Irrational (0 + (0 + cotPart im (a.toRat : ℝ) (b.toRat : ℝ))) := by
  rw [zero_add, zero_add, zero_add, zero_add]
  exact ⟨irrational_recipPart cs im (toRat_ne_zero ha) (toRat_ne_zero hb),
    irrational_cotPart im (toRat_ne_zero ha) (toRat_ne_zero hb)⟩

/-- The extra bits at the start of the loops, for small numbers. -/
def recipExtra (a b : AzRat) : ℕ := ratTinyExtra a + ratTinyExtra b

/-- `recipPart cs im a b` for rational `a ≠ 0` and `b ≠ 0`, rounded to precision `p` with `mode`, and the comparison with the
exact value. -/
def recipRatPartRound (cs im : Bool) (a b : AzRat) (ha : a.num ≠ 0) (hb : b.num ≠ 0) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if h : isDyadic a = true ∧ isDyadic b = true then
    recipPartRound cs im (dyadicFloat a) (dyadicFloat b) (isNormal_dyadicFloat h.1 ha) (isNormal_dyadicFloat h.2 hb) p mode
  else zivLoopCertified (shiftApprox zero (recipRatEncl cs im a b)) p mode (p + zivGuardBits + recipExtra a b)
    (shiftApprox_isSome_exists toVal_zero_coe (recipRatEncl_eCv cs im ha hb) (irrational_recip_toRat cs im ha hb).1 p mode _
      (by unfold zivGuardBits; omega))

/-- **The parts of `sec` and `csc` are correctly rounded** at rationals. -/
theorem recipRatPartRound_eq (cs im : Bool) (ha : a.num ≠ 0) (hb : b.num ≠ 0) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    recipRatPartRound cs im a b ha hb p mode
      = roundVal p mode (some ((recipPart cs im (a.toRat : ℝ) (b.toRat : ℝ) : ℝ) : EReal)) := by
  unfold recipRatPartRound
  split_ifs with h
  · rw [recipPartRound_eq, fval_dyadicFloat h.1, fval_dyadicFloat h.2]
  · rw [shiftApprox_loop_eq toVal_zero_coe (recipRatEncl_eCv cs im ha hb) (irrational_recip_toRat cs im ha hb).1 p mode
      (by unfold zivGuardBits; omega), zero_add, zero_add]

/-- `cotPart true a b` for a huge `|b|`; enough bits of `cos 2a` show its sign. -/
def cotFarRat? (a b : AzRat) (p : ℕ) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  tanhFarAt? (!b.sign) (tanhRatN b) (fun _ =>
    let c := cosRatBracket (a + a) (64 + 2 * (a.num.size + a.den.size))
    (-c.2, -c.1)) p mode

theorem cotFarRat?_eq (ha : a.num ≠ 0) (hb : b.num ≠ 0) {p : ℕ} [NeZero p] {mode : RoundingMode}
    {r : AzBigExpFloat × Ordering} (h : cotFarRat? a b p mode = some r) :
    r = roundVal p mode (some ((cotPart true (a.toRat : ℝ) (b.toRat : ℝ) : ℝ) : EReal)) := by
  rw [(cotPart_eq_tanhPart _ _).1]
  refine tanhFarAt?_eq (sign_toRat hb) (tanhRatN_le b) ?_ h
  rw [show 2 * ((a.toRat : ℝ) + Real.pi / 2) = 2 * (a.toRat : ℝ) + Real.pi by ring, Real.cos_add_pi, ← (double_spec ha).2]
  exact isEncl_neg (isEncl_of_eCv (cosRatEncl_eCv (a + a)) (by omega))

/-- `cotPart im a b` for rational `a ≠ 0` and `b ≠ 0`, rounded to precision `p` with `mode`, and the comparison with the exact
value. -/
def cotRatPartRound (im : Bool) (a b : AzRat) (ha : a.num ≠ 0) (hb : b.num ≠ 0) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if h : isDyadic a = true ∧ isDyadic b = true then
    cotPartRound im (dyadicFloat a) (dyadicFloat b) (isNormal_dyadicFloat h.1 ha) (isNormal_dyadicFloat h.2 hb) p mode
  else match if im then cotFarRat? a b p mode else none with
  | some r => r
  | none => zivLoopCertified (shiftApprox zero (cotRatEncl im a b)) p mode (p + zivGuardBits + recipExtra a b)
    (shiftApprox_isSome_exists toVal_zero_coe (cotRatEncl_eCv im ha hb) (irrational_recip_toRat true im ha hb).2 p mode _
      (by unfold zivGuardBits; omega))

/-- **The parts of `cot` are correctly rounded** at rationals. -/
theorem cotRatPartRound_eq (im : Bool) (ha : a.num ≠ 0) (hb : b.num ≠ 0) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    cotRatPartRound im a b ha hb p mode
      = roundVal p mode (some ((cotPart im (a.toRat : ℝ) (b.toRat : ℝ) : ℝ) : EReal)) := by
  unfold cotRatPartRound
  by_cases h : isDyadic a = true ∧ isDyadic b = true
  · rw [dite_eq_left h, cotPartRound_eq, fval_dyadicFloat h.1, fval_dyadicFloat h.2]
  · rw [dite_eq_right h]
    split
    · next r hr =>
      cases im
      · exact absurd hr (by simp)
      · exact cotFarRat?_eq ha hb hr
    · rw [shiftApprox_loop_eq toVal_zero_coe (cotRatEncl_eCv im ha hb) (irrational_recip_toRat true im ha hb).2 p mode
        (by unfold zivGuardBits; omega), zero_add, zero_add]

end Azurite

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-- A part of `sec (a + ib)`, or of `csc (a + ib)` for `cs` (the negative of the imaginary one), for rational `a` and `b`. -/
def recipRatPart (cs im : Bool) (a b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if cs = true ∧ a.num = 0 ∧ b.num = 0 then (.nan, .eq)
  else if ((cs != im) = true ∧ a.num = 0) ∨ (im = true ∧ b.num = 0) then (.zero, .eq)
  else if hb : b.num = 0 then if cs then AzBigExpFloat.cscRatPrecRound a p mode else AzBigExpFloat.secRatPrecRound a p mode
  else if ha : a.num = 0 then
    if cs then AzBigExpFloat.cschRatPrecRound b p mode else AzBigExpFloat.sechRatPrecRound b p mode
  else recipRatPartRound cs im a b ha hb p mode

/-- The real part of `cot (a + ib)`, or the negative of the imaginary part, for rational `a` and `b`. -/
def cotRatPart (im : Bool) (a b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if a.num = 0 ∧ b.num = 0 then (.nan, .eq)
  else if hb : b.num = 0 then if im then (.zero, .eq) else AzBigExpFloat.cotRatPrecRound a p mode
  else if ha : a.num = 0 then if im then AzBigExpFloat.cothRatPrecRound b p mode else (.zero, .eq)
  else cotRatPartRound im a b ha hb p mode

/-- `sec w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def secGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (recipRatPart false false w.re w.im pRe mRe) (recipRatPart false true w.re w.im pIm mIm)

/-- `csc w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def cscGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (recipRatPart true false w.re w.im pRe mRe) (negRounded (recipRatPart true true w.re w.im pIm (-mIm)))

/-- `cot w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def cotGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (cotRatPart false w.re w.im pRe mRe) (negRounded (cotRatPart true w.re w.im pIm (-mIm)))

end Azurite.AzComplexBigExpFloat
