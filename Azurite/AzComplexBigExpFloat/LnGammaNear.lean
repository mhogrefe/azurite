/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.LnGammaBracket
public import Azurite.AzComplexBigExpFloat.GammaNear

@[expose] public section

/-!
# The brackets of the logarithm of the complex gamma function

`clgamApprox im a b p mode w` is the bracket of a part of `CGamma.logGamma (a + ib)`, `b > 0`, for Ziv's loop: that of the enclosure
`clgamBox`, after a special one for the real part at `a = 1` and `a = 2` with a tiny `b`.

There `Re ln Γ(1 + ib) = −½ ln (sinh (πb)/(πb))` is about `−(πb)²/12`, and `Re ln Γ(2 + ib)` is `½ ln (1 + b²)` more, while the
terms of the general enclosure are of the order of `1`: it would need twice as many bits as `b` is small.  `clgamIntRe` encloses the
two values with the relative error `(πb)²` (`CGamma.re_logGamma_one_bounds`), and it is used at the working precision `w` only if
`b < 2^(−w/2 − 4)`, where this error is below `2^(−w)`.  A fixed `b` is above that bound from some `w` on, so the widths of the
brackets tend to `0` with those of the enclosure.
-/

namespace Azurite.AzBigExpFloat

open Complex (I)

/-- The lower end of one enclosure and the upper end of another one enclose what lies between their values. -/
theorem isEncl_hull {e₁ e₂ : Encl} {v₁ v₂ v : ℝ} (h₁ : IsEncl e₁ v₁) (h₂ : IsEncl e₂ v₂) (hl : v₁ ≤ v) (hu : v ≤ v₂) :
    IsEncl (e₁.1, e₂.2) v := by
  obtain ⟨l₁, -, hl₁, -, a₁, -⟩ := h₁
  obtain ⟨-, u₂, -, hu₂, -, a₂⟩ := h₂
  exact ⟨l₁, u₂, hl₁, hu₂, a₁.trans hl, hu.trans a₂⟩

/-- `(πb)²/12 · [1 − (πb)², 1 + (πb)²]`, which holds `−Re ln Γ(1 + ib)`. -/
def clgamIntG (V : ℕ) (b : AzBigExpFloat) : Encl :=
  ((enclMulAny V (Encl.divPos V (enclMulAny V (enclMulAny V (ptEncl b) (ptEncl b)) (enclMulAny V (Encl.pi V) (Encl.pi V)))
      (Encl.nat 12))
    (Encl.sub V (ptEncl one) (enclMulAny V (enclMulAny V (ptEncl b) (ptEncl b)) (enclMulAny V (Encl.pi V) (Encl.pi V))))).1,
   (enclMulAny V (Encl.divPos V (enclMulAny V (enclMulAny V (ptEncl b) (ptEncl b)) (enclMulAny V (Encl.pi V) (Encl.pi V)))
      (Encl.nat 12))
    (Encl.add V (ptEncl one) (enclMulAny V (enclMulAny V (ptEncl b) (ptEncl b)) (enclMulAny V (Encl.pi V) (Encl.pi V))))).2)

/-- `b²/2 · [1 − b², 1]`, which holds `½ ln (1 + b²)`. -/
def clgamIntH (V : ℕ) (b : AzBigExpFloat) : Encl :=
  ((Encl.half (enclMulAny V (enclMulAny V (ptEncl b) (ptEncl b))
      (Encl.sub V (ptEncl one) (enclMulAny V (ptEncl b) (ptEncl b))))).1,
   (Encl.half (enclMulAny V (ptEncl b) (ptEncl b))).2)

/-- **The enclosure of `Re ln Γ(1 + ib)`, or of `Re ln Γ(2 + ib)` (`two`),** for `0 < πb ≤ 1`. -/
def clgamIntRe (V : ℕ) (two : Bool) (b : AzBigExpFloat) : Encl :=
  if two then Encl.sub V (clgamIntH V b) (clgamIntG V b) else negE (clgamIntG V b)

theorem clgamIntRe_spec {V : ℕ} (hV : 64 ≤ V) (two : Bool) {b : AzBigExpFloat} {bv : ℝ} (hb : b.toVal = some (bv : EReal))
    (hb0 : 0 < bv) (h1 : Real.pi * bv ≤ 1) :
    IsEncl (clgamIntRe V two b) (CGamma.logGamma ⟨if two then 2 else 1, bv⟩).re := by
  have : NeZero V := ⟨by omega⟩
  have hV0 : V ≠ 0 := by omega
  have hπ := (enclosesPos_pi hV).encloses0.encloses
  have hb2 := enclMulAny_spec (ptEncl_spec hb) (ptEncl_spec hb) hV0
  have hx2 := enclMulAny_spec hb2 (enclMulAny_spec hπ hπ hV0) hV0
  have hc := hx2.divPos (W := V) (isEnclPos_nat (n := 12) (by norm_num))
  have hlo := enclMulAny_spec hc ((ptEncl_spec toVal_one').sub (w := V) hx2) hV0
  have hhi := enclMulAny_spec hc ((ptEncl_spec toVal_one').add (w := V) hx2) hV0
  obtain ⟨l1, l2⟩ := CGamma.re_logGamma_one_bounds hb0 h1
  have ex : bv * bv * (Real.pi * Real.pi) = (Real.pi * bv) ^ 2 := by ring
  rw [ex] at hlo hhi
  push_cast at hlo hhi
  have hG : IsEncl (clgamIntG V b) (-(CGamma.logGamma ⟨1, bv⟩).re) := isEncl_hull hlo hhi (by linarith) (by linarith)
  unfold clgamIntRe
  cases two
  · simpa [negE] using isEncl_neg hG
  · simp only [↓reduceIte]
    obtain ⟨m1, m2⟩ := CGamma.log_one_add_sq_bounds bv
    have hHlo := half_isEncl (enclMulAny_spec hb2 ((ptEncl_spec toVal_one').sub (w := V) hb2) hV0)
    have hHhi := half_isEncl hb2
    have hH : IsEncl (clgamIntH V b) (Real.log (1 + bv ^ 2) / 2) :=
      isEncl_hull hHlo hHhi (by nlinarith) (by nlinarith)
    have := hH.sub (w := V) hG
    rw [CGamma.re_logGamma_two_eq]
    rwa [show Real.log (1 + bv ^ 2) / 2 - -(CGamma.logGamma ⟨1, bv⟩).re
      = (CGamma.logGamma ⟨1, bv⟩).re + Real.log (1 + bv ^ 2) / 2 by ring] at this

/-- The special bracket of the real part at `1 + ib` and `2 + ib`, if `b < 2^(−w/2 − 4)`. -/
def clgamNear? (im : Bool) (a b : AzBigExpFloat) (w : ℕ) : Option (Roundable × Roundable) :=
  if !im && lt b (powerOf2 (-(AzNat.ofNat (w / 2 + 4)).toAzInt)) then
    if eqIEEE a one then some (listApprox [] (fun W => clgamIntRe (W + 64) false b) w)
    else if eqIEEE a (ofAzNat (AzNat.ofNat 2)) then some (listApprox [] (fun W => clgamIntRe (W + 64) true b) w)
    else none
  else none

theorem clgamNear?_spec {im : Bool} {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) (hb0 : 0 < bv) {w : ℕ} (hw : 64 ≤ w) {q : Roundable × Roundable}
    (h : clgamNear? im a b w = some q) : IsBracket q (partC im (CGamma.logGamma ⟨av, bv⟩)) := by
  unfold clgamNear? at h
  by_cases hc : (!im && lt b (powerOf2 (-(AzNat.ofNat (w / 2 + 4)).toAzInt))) = true
  swap
  · rw [ite_eq_right hc] at h
    exact absurd h (by simp)
  rw [ite_eq_left hc] at h
  rw [Bool.and_eq_true] at hc
  obtain ⟨him, hlt⟩ := hc
  have him' : im = false := by simpa using him
  subst him'
  have hbv : bv < (2 : ℝ) ^ (-(4 : ℤ)) := by
    have h1 := (lt_eq_true_iff hb (toVal_powerOf2 _)).mp hlt
    refine h1.trans_le (zpow_le_zpow_right₀ (by norm_num) ?_)
    rw [AzInt.toInt_neg, AzNat.toInt_toAzInt, AzNat.toNat_ofNat]
    omega
  have hπb : Real.pi * bv ≤ 1 := by
    have : (2 : ℝ) ^ (-(4 : ℤ)) = 1 / 16 := by norm_num
    rw [this] at hbv
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  have key : ∀ two : Bool, av = (if two then 2 else 1) →
      IsBracket (listApprox [] (fun W => clgamIntRe (W + 64) two b) w) (partC false (CGamma.logGamma ⟨av, bv⟩)) := fun two hav => by
    refine isBracket_listApprox_nil (A := fun W => clgamIntRe (W + 64) two b) hw ?_
    rw [hav]
    simpa [partC] using clgamIntRe_spec (by omega : 64 ≤ w + 64) two hb hb0 hπb
  by_cases h1 : eqIEEE a one = true
  · rw [ite_eq_left h1] at h
    rw [← Option.some.inj h]
    exact key false (by simpa using eq_of_eqIEEE ha toVal_one' h1)
  rw [ite_eq_right h1] at h
  by_cases h2 : eqIEEE a (ofAzNat (AzNat.ofNat 2)) = true
  · rw [ite_eq_left h2] at h
    rw [← Option.some.inj h]
    exact key true (by simpa using eq_of_eqIEEE ha (toVal_ofAzNat_ofNat 2) h2)
  · rw [ite_eq_right h2] at h
    exact absurd h (by simp)

/-- **The bracket of a part of `ln Γ(a + ib)`**, `b > 0`, at the working precision `w`: the special one if it decides the rounding,
else that of the enclosure `clgamBox`. -/
def clgamApprox (im : Bool) (a b : AzBigExpFloat) (p : ℕ) (mode : RoundingMode) (w : ℕ) : Roundable × Roundable :=
  firstBracket p mode [fun _ => clgamNear? im a b w,
    fun _ => (clgamBox a b w).map fun q => listApprox [] (fun _ => CEncl.part im q) w]

theorem clgamApprox_spec {im : Bool} {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) (hb0 : 0 < bv) {p : ℕ} {mode : RoundingMode} {w : ℕ} (hw : 64 ≤ w)
    (h : (roundingPossible (clgamApprox im a b p mode w).1 (clgamApprox im a b p mode w).2 p mode).isSome = true) :
    IsBracket (clgamApprox im a b p mode w) (partC im (CGamma.logGamma ⟨av, bv⟩)) := by
  refine firstBracket_spec (fun f hf q hq => ?_) h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact clgamNear?_spec ha hb hb0 hw hq
  · obtain ⟨box, hbox, rfl⟩ := Option.map_eq_some_iff.mp hq
    have hC := clgamBox_spec ha hb hbox
    refine isBracket_listApprox_nil (A := fun _ => CEncl.part im box) hw ?_
    cases im
    · exact hC.1
    · exact hC.2

end Azurite.AzBigExpFloat
