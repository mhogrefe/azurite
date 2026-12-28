/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Equiv.PowBase
public import Azurite.AzBigExpFloat.Equiv.PowBaseM1
public import Azurite.AzBigExpFloat.Equiv.PowBaseM1Rat
public import Azurite.AzBigExpFloat.Equiv.PowBaseRat
public import Azurite.AzComplexBigExpFloat.Equiv.GaussianRatPow
public import Azurite.AzComplexBigExpFloat.LogBaseParts

@[expose] public section

/-!
# The real part of `u^z − 1`

For a natural number `u ≥ 2`, `L = ln u`, and rational `a` and `b ≠ 0`, the real part of `u^(a + bi) − 1` is `x = u^a cos s − 1` with `s = |b| L`.  It is
irrational, by Schanuel's theorem, so the loop of `powM1Round` ends without fuel.  A `PowM1Fns` consists of correctly rounding functions for the parts of
this formula, for floats or for rational numbers.  The brackets are

* `−1 + u^a cos s`, from the function for the real part of `u^z`;
* for a small `s`, `(u^a − 1) − u^a (1 − cos s)` with `s²/2 − s⁴/16 ≤ 1 − cos s ≤ s²/2`, whose error is small relative to both terms;
* the same with an exact `u^a − 1`, if that is a short float: then `x` can be extremely close to it, as for `z = 3 + 2^(−10^22) i`.

For `a ≤ −(p + 64)` the number `u^a cos s` is so small that only its sign matters (`nearNegOne?`), and no power is computed.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat Filter Topology

/-- A bracket with an exact term decides the rounding at some step. -/
theorem listApprox_exists {c : AzBigExpFloat} {cv x : ℝ} (hc : c.toVal = some (cv : EReal)) {A : ℕ → Encl} (hA : ECv A x) (hirr : Irrational (cv + x))
    (p : ℕ) [NeZero p] (mode : RoundingMode) (w₀ : ℕ) (hw₀ : 0 < w₀) :
    ∃ f : ℕ, (roundingPossible (listApprox [c] A (w₀ * 2 ^ f)).1 (listApprox [c] A (w₀ * 2 ^ f)).2 p mode).isSome = true := by
  obtain ⟨δ, hδ, h⟩ := hA
  have hl := ListV.single hc
  refine exists_isSome_of_not_mem_threshold p mode (listApprox [c] A) hirr.ne_zero (not_mem_floatSet_of_irrational p hirr)
    (fun w => δ w + (5 * (2 * (|x| + δ w) + 1)) * (1 / 2 : ℝ) ^ w) ?_ 64 (fun w hw => ?_) w₀ hw₀
  · have t := ((((hδ.const_add |x|).const_mul 2).add_const 1).const_mul 5).mul tendsto_half_pow
    simpa using hδ.add t
  · obtain ⟨lv, hv, h1, h2, h3, h4, h5⟩ := listApprox_spec hl.1 (h w hw) hw
    rw [hl.2] at h3 h4
    exact ⟨lv, hv, h1, h2, h3.le, h4, h5⟩

/-! ### Close to `−1` -/

/-- `−1 + y` for a number `y ≠ 0` with `|y| ≤ 2^(−K)`, whose sign is given by `neg`. -/
def nearNegOne? (neg : Bool) (K p : ℕ) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  let t := powerOf2 (AzInt.ofInt (-K))
  if neg then
    (roundingPossible (fun p mode => AzBigExpFloat.setPrecRound .one p mode) (fun p mode => AzBigExpFloat.addPrecRound .one t p mode) p (-mode)).map negRounded
  else roundingPossible (fun p mode => AzBigExpFloat.setPrecRound (-.one) p mode) (fun p mode => AzBigExpFloat.addPrecRound (-.one) t p mode) p mode

theorem nearNegOne?_spec {neg : Bool} {K p : ℕ} [NeZero p] {mode : RoundingMode} {y : ℝ} (hs : if neg then y < 0 else 0 < y)
    (hy : |y| ≤ (2 : ℝ) ^ (-(K : ℤ))) {r : AzBigExpFloat × Ordering} (h : nearNegOne? neg K p mode = some r) :
    r = roundVal p mode (some ((-1 + y : ℝ) : EReal)) := by
  have ht := toVal_powerOf2 (AzInt.ofInt (-K))
  rw [AzInt.toInt_ofInt] at ht
  have set : ∀ {c : AzBigExpFloat} {v : ℝ}, c.toVal = some (v : EReal) → Rounds (fun p mode => AzBigExpFloat.setPrecRound c p mode) v := fun hc p _ mode =>
    setPrecRound_eq_roundVal hc p mode
  have add : ∀ {c : AzBigExpFloat} {v : ℝ}, c.toVal = some (v : EReal) →
      Rounds (fun p mode => AzBigExpFloat.addPrecRound c (powerOf2 (AzInt.ofInt (-K))) p mode) (v + (2 : ℝ) ^ (-(K : ℤ))) := fun hc => rounds_shift hc ht
  unfold nearNegOne? at h
  dsimp only at h
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte] at h hs
    rw [abs_of_pos hs] at hy
    have h1 := toVal_neg_of_coe toVal_one'
    exact roundingPossible_eq' p mode (set h1) (add h1) (by linarith) (by linarith) (Or.inl fun e => absurd e (by linarith)) h
  · simp only [↓reduceIte] at h hs
    rw [abs_of_neg hs] at hy
    obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
    have := roundingPossible_eq' p (-mode) (v := 1 - y) (set toVal_one') (add toVal_one') (by linarith) (by linarith)
      (Or.inl fun e => absurd e (by linarith)) hr'
    rw [this, show (-1 + y : ℝ) = -(1 - y) by ring, roundVal_neg]
    rfl

/-! ### The loop -/

/-- The functions for the real part of `u^(a + bi) − 1`. -/
structure PowM1Fns where
  /-- The real part of `u^(a + bi)`. -/
  re : Roundable
  /-- `u^a − 1`. -/
  m1 : Roundable
  /-- `u^a`. -/
  pow : Roundable
  /-- The enclosures of `s = |b| ln u`. -/
  arg : ℕ → Encl
  /-- Is `a ≤ −K`? -/
  low : ℕ → Bool
  /-- Is `cos s < 0`? -/
  neg : Bool

/-- `F` consists of functions for `A = u^a` and `s`. -/
structure PowM1Fns.Valid (F : PowM1Fns) (A s : ℝ) : Prop where
  hA : 0 < A
  hs : 0 ≤ s
  re : Rounds F.re (A * Real.cos s)
  m1 : Rounds F.m1 (A - 1)
  pow : Rounds F.pow A
  arg : ECv F.arg s
  low : ∀ K, F.low K = true → A ≤ (2 : ℝ) ^ (-(K : ℤ))
  neg : F.neg = true ↔ Real.cos s < 0
  irr : Irrational (A * Real.cos s)

/-- `1 − cos s` for a small `s ≥ 0`. -/
def oneSubCosOf (q : Encl) (W : ℕ) : Encl :=
  let l := exactMul q.1 q.1
  let h := exactMul q.2 q.2
  ((AzBigExpFloat.subPrecRound (l <<< AzInt.ofInt (-1)) (exactMul l l <<< AzInt.ofInt (-4)) W .Floor).1, h <<< AzInt.ofInt (-1))

/-- The brackets. -/
def powM1Approx (F : PowM1Fns) (p : ℕ) (mode : RoundingMode) (W : ℕ) : Roundable × Roundable :=
  let q := F.arg W
  let main := fun _ : Unit => some (listApprox [-.one] (rndEncl F.re) W)
  if le .zero q.1 && le q.2 .one then
    let M := enclMulAny W (rndEncl F.pow W) (oneSubCosOf q W)
    let r := F.m1 (p + 2) .Nearest
    firstBracket p mode [fun _ => some (listApprox [] (fun _ => subE W (rndEncl F.m1 W) M) W),
      fun _ => if r.2 = .eq then some (listApprox [r.1] (fun _ => negE M) W) else none, main]
  else firstBracket p mode [main]

variable {F : PowM1Fns} {A s : ℝ}

theorem oneSubCosOf_isEncl {q : Encl} (hq : IsEncl q s) (h0 : le .zero q.1 = true) (h1 : le q.2 .one = true) {W : ℕ} (hW : 64 ≤ W) :
    IsEncl (oneSubCosOf q W) (1 - Real.cos s) := by
  have : NeZero W := ⟨by omega⟩
  obtain ⟨l, h, hl, hh, k1, k2⟩ := hq
  have l0 := (le_eq_true_iff toVal_zero_real hl).mp h0
  have h1' := (le_eq_true_iff hh toVal_one').mp h1
  have l2 := toVal_exactMul_coe hl hl
  have h2 := toVal_shiftLeft_of_toVal (toVal_exactMul_coe hh hh) (AzInt.ofInt (-1))
  have a1 := toVal_shiftLeft_of_toVal l2 (AzInt.ofInt (-1))
  have a2 := toVal_shiftLeft_of_toVal (toVal_exactMul_coe l2 l2) (AzInt.ofInt (-4))
  rw [AzInt.toInt_ofInt] at h2 a1 a2
  obtain ⟨r, hr, r1, -⟩ := subFloor_abs a1 a2 W
  have c1 := Real.one_sub_sq_div_two_le_cos (x := s)
  have c2 := (abs_le.mp (Real.cos_bound (x := s) (by rw [abs_of_nonneg (by linarith)]; linarith))).2
  rw [abs_of_nonneg (by linarith : 0 ≤ s)] at c2
  norm_num at h2 r1
  refine ⟨r, _, hr, h2, r1.trans ?_, ?_⟩
  · have s1 : s ≤ 1 := k2.trans h1'
    have d1 : l * l ≤ s * s := mul_self_le_mul_self l0 k1
    have d2 : s * s ≤ 1 := by nlinarith
    have d3 : 0 ≤ l * l := mul_self_nonneg l
    have e4 : s ^ 4 = s * s * (s * s) := by ring
    have e2 : s ^ 2 = s * s := by ring
    rw [e4] at c2
    rw [e2] at c2
    nlinarith [mul_nonneg (sub_nonneg.mpr d1) (show 0 ≤ 1 / 2 - (s * s + l * l) / 16 by linarith), mul_self_nonneg (s * s)]
  · have d1 : s * s ≤ h * h := mul_self_le_mul_self (by linarith) k2
    have e2 : s ^ 2 = s * s := by ring
    rw [e2] at c1
    linarith

theorem powM1Approx_spec (hF : F.Valid A s) (p : ℕ) (mode : RoundingMode) {W : ℕ} (hW : 64 ≤ W)
    (hs : (roundingPossible (powM1Approx F p mode W).1 (powM1Approx F p mode W).2 p mode).isSome = true) :
    IsBracket (powM1Approx F p mode W) (A * Real.cos s - 1) := by
  have h1 := toVal_neg_of_coe toVal_one'
  have main : IsBracket (listApprox [-.one] (rndEncl F.re) W) (A * Real.cos s - 1) := by
    refine isBracket_listApprox_encl (q := rndEncl F.re W) (isFinite_of_toVal_coe h1) ?_ hW
    rw [fval_of_toVal_coe h1, sub_neg_eq_add, sub_add_cancel]
    exact isEncl_of_eCv (rndEncl_eCv hF.re) hW
  unfold powM1Approx at hs ⊢
  dsimp only at hs ⊢
  by_cases hc : (le .zero (F.arg W).1 && le (F.arg W).2 .one) = true
  · rw [ite_eq_left hc] at hs ⊢
    rw [Bool.and_eq_true] at hc
    have hM := enclMulAny_spec (isEncl_of_eCv (rndEncl_eCv hF.pow) hW) (oneSubCosOf_isEncl (isEncl_of_eCv hF.arg hW) hc.1 hc.2 hW) (W := W) (by omega)
    refine firstBracket_spec (fun f hf q hq => ?_) hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · obtain rfl := Option.some.inj hq
      refine isBracket_listApprox_nil hW ((congrArg (IsEncl _) ?_).mp (subE_isEncl hW (isEncl_of_eCv (rndEncl_eCv hF.m1) hW) hM))
      ring
    · dsimp only at hq
      split_ifs at hq with hr
      obtain rfl := Option.some.inj hq
      have hv : (F.m1 (p + 2) .Nearest).1.toVal = some ((A - 1 : ℝ) : EReal) := by
        rw [hF.m1] at hr ⊢
        obtain ⟨v, hv, -⟩ := roundVal_nearest_abs (p + 2) (A - 1)
        rw [roundVal_tag (p + 2) .Nearest _ hv, compare_eq_iff_eq] at hr
        rw [hv, hr]
      refine isBracket_listApprox_encl (isFinite_of_toVal_coe hv) ((congrArg (IsEncl _) ?_).mp (negE_isEncl hM)) hW
      rw [fval_of_toVal_coe hv]; ring
    · obtain rfl := Option.some.inj hq
      exact main
  · rw [ite_eq_right hc] at hs ⊢
    refine firstBracket_spec (fun f hf q hq => ?_) hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf
    obtain rfl := Option.some.inj hq
    exact main

theorem PowM1Fns.Valid.irrational (hF : F.Valid A s) : Irrational (A * Real.cos s - 1) := by
  have := hF.irr.sub_ratCast 1
  rwa [Rat.cast_one] at this

theorem powM1Approx_exists (h : ∃ A s : ℝ, F.Valid A s) (p : ℕ) [NeZero p] (mode : RoundingMode) : ∃ f : ℕ,
    (roundingPossible (powM1Approx F p mode ((p + zivGuardBits) * 2 ^ f)).1 (powM1Approx F p mode ((p + zivGuardBits) * 2 ^ f)).2 p mode).isSome = true := by
  obtain ⟨A, s, hF⟩ := h
  have h1 := toVal_neg_of_coe toVal_one'
  obtain ⟨f, hf⟩ := listApprox_exists h1 (rndEncl_eCv hF.re) (by rw [neg_add_eq_sub]; exact hF.irrational) p mode (p + zivGuardBits)
    (by unfold zivGuardBits; omega)
  refine ⟨f, ?_⟩
  unfold powM1Approx
  dsimp only
  by_cases hc : (le .zero (F.arg ((p + zivGuardBits) * 2 ^ f)).1 && le (F.arg ((p + zivGuardBits) * 2 ^ f)).2 .one) = true
  · rw [ite_eq_left hc]
    exact firstBracket_isSome (f := fun _ => some (listApprox [-.one] (rndEncl F.re) ((p + zivGuardBits) * 2 ^ f))) (by simp) rfl hf
  · rw [ite_eq_right hc]
    exact firstBracket_isSome (f := fun _ => some (listApprox [-.one] (rndEncl F.re) ((p + zivGuardBits) * 2 ^ f))) (by simp) rfl hf

/-- **`u^a cos s − 1`**, rounded to precision `p` with `mode`, and the comparison with the exact value. -/
def powM1Round (F : PowM1Fns) (h : ∃ A s : ℝ, F.Valid A s) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  match if F.low (p + zivGuardBits) then nearNegOne? F.neg (p + zivGuardBits) p mode else none with
  | some r => r
  | none => zivLoopCertified (powM1Approx F p mode) p mode (p + zivGuardBits) (powM1Approx_exists h p mode)

theorem powM1Round_eq (hF : F.Valid A s) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    powM1Round F ⟨A, s, hF⟩ p mode = roundVal p mode (some ((A * Real.cos s - 1 : ℝ) : EReal)) := by
  unfold powM1Round
  split
  · next r hr =>
    split_ifs at hr with hl
    have hA := hF.low _ hl
    have hc := hF.irr.ne_zero
    have h1 : |A * Real.cos s| ≤ (2 : ℝ) ^ (-((p + zivGuardBits : ℕ) : ℤ)) := by
      rw [abs_mul, abs_of_pos hF.hA]
      exact (mul_le_of_le_one_right hF.hA.le (Real.abs_cos_le_one s)).trans hA
    rw [sub_eq_neg_add]
    refine nearNegOne?_spec ?_ h1 hr
    split_ifs with hn
    · exact mul_neg_of_pos_of_neg hF.hA (hF.neg.mp hn)
    · exact lt_of_le_of_ne (mul_nonneg hF.hA.le (not_lt.mp fun h => hn (hF.neg.mpr h))) (Ne.symm hc)
  · exact zivLoopCertified_eq_of_isSome p mode _ hF.irrational _
      (fun _ hW hs => powM1Approx_spec hF p mode (by unfold zivGuardBits at hW; omega) hs) _

end Azurite.AzComplexBigExpFloat
