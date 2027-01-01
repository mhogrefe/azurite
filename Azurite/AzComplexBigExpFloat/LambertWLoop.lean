/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.LambertWParts

@[expose] public section

/-!
# The certified loop for the parts of a value of the Lambert `W` function

The brackets described in `LambertWParts.lean`, put together: `lamPartRound` rounds the imaginary or the real part of the number `w`
in the upper half-plane with `w + ln w = ln |x + yi| + βi` correctly (`lamPartRound_eq`), for any proposed brackets `cand` and any valid
brackets `alt`.
-/

namespace Azurite.AzBigExpFloat

open Filter Topology AzComplexBigExpFloat

/-- All that is known about the arguments: `x + yi = (a + bi)/d`, and `B` encloses the argument `β > 0`. -/
structure LamData (a b d : AzBigExpFloat) (B : ℕ → Encl) (x y D β : ℝ) (w : ℂ) : Prop where
  args : LamArgs a b d x y D
  pt : LamPt x y β w
  hB : ECv B β

variable {a b d : AzBigExpFloat} {B : ℕ → Encl} {x y D β : ℝ} {w : ℂ}

theorem Ev.toECv {A : ℕ → Encl} {x : ℝ} (h : Ev A x) (hs : ∀ W, 64 ≤ W → IsEncl (A W) x) : ECv A x := by
  obtain ⟨A', ⟨ε, hε, h1⟩, h2⟩ := h
  refine ECv.of_eventually hε (fun W hW => isEnclW_of_isEncl (hs W hW)) ?_
  filter_upwards [h2, eventually_ge_atTop 64] with W e hW
  rw [e]; exact h1 W hW

theorem LamData.rat (h : LamData a b d B x y D β w) : ∃ q r : ℚ, x = q ∧ y = r := by
  have key : ∀ {t : AzBigExpFloat} {v : ℝ}, t.toVal = some (v : EReal) → ∃ q : ℚ, v = q := fun {t v} ht => by
    obtain ⟨q, hq⟩ := exists_rat_fval (isFinite_of_toVal_coe ht)
    exact ⟨q, by rw [← hq, fval_of_toVal_coe ht]⟩
  obtain ⟨u, hu⟩ := key h.args.ha
  obtain ⟨v, hv⟩ := key h.args.hb
  obtain ⟨s, hs⟩ := key h.args.hd
  have hD := h.args.h0
  exact ⟨u / s, v / s, by push_cast; rw [← hu, ← hs]; field_simp, by push_cast; rw [← hv, ← hs]; field_simp⟩

theorem LamData.irrational (h : LamData a b d B x y D β w) : Irrational w.im ∧ Irrational w.re := by
  obtain ⟨q, r, rfl, rfl⟩ := h.rat
  exact h.pt.irrational

/-- At a positive float `S` is not `0`, and the float is not `v`. -/
theorem LamData.ne (h : LamData a b d B x y D β w) {m : AzBigExpFloat} {μ : ℝ} (hm : m.toVal = some (μ : EReal)) (hμ : 0 < μ) :
    μ ≠ w.im ∧ lamS x y μ ≠ 0 := by
  have hirr := h.irrational.1
  obtain ⟨t, ht⟩ := exists_rat_fval (isFinite_of_toVal_coe hm)
  rw [fval_of_toVal_coe hm] at ht
  refine ⟨fun e => hirr ⟨t, by rw [← ht, e]⟩, ?_⟩
  have hz := norm_pos_iff.mp h.pt.hz
  obtain ⟨q, r, rfl, rfl⟩ := h.rat
  subst ht
  exact lamS_ne_zero hz (by rintro rfl; simp at hμ)

/-! ### Bisection -/

/-- `n` steps of bisection, or fewer if a step is not decided. -/
def lamBisect (a b d : AzBigExpFloat) (B : Encl) (W : ℕ) : ℕ → AzBigExpFloat → AzBigExpFloat → Encl
  | 0, lo, hi => (lo, hi)
  | n + 1, lo, hi =>
    let m := exactAdd lo hi <<< AzInt.ofInt (-1)
    match lamSide a b d B m W with
    | some true => lamBisect a b d B W n m hi
    | some false => lamBisect a b d B W n lo m
    | none => (lo, hi)

theorem toVal_mid {lo hi : AzBigExpFloat} {l u : ℝ} (hl : lo.toVal = some (l : EReal)) (hu : hi.toVal = some (u : EReal)) :
    (exactAdd lo hi <<< AzInt.ofInt (-1)).toVal = some (((l + u) / 2 : ℝ) : EReal) := by
  have h1 : (exactAdd lo hi).toVal = some ((l + u : ℝ) : EReal) := by
    have := toVal_exactAdd (isFinite_of_toVal_coe hl) (isFinite_of_toVal_coe hu)
    rwa [fval_of_toVal_coe hl, fval_of_toVal_coe hu] at this
  rw [toVal_shiftLeft_of_toVal h1, AzInt.toInt_ofInt, zpow_neg, zpow_one, div_eq_mul_inv]

theorem lamBisect_spec (h : LamData a b d B x y D β w) {B₀ : Encl} (hB₀ : IsEncl B₀ β) {W : ℕ} (hW : 64 ≤ W) (n : ℕ) :
    ∀ {lo hi : AzBigExpFloat} {l u : ℝ}, lo.toVal = some (l : EReal) → hi.toVal = some (u : EReal) → 0 ≤ l → l < w.im → w.im < u →
      ∃ l' u' : ℝ, (lamBisect a b d B₀ W n lo hi).1.toVal = some (l' : EReal) ∧ (lamBisect a b d B₀ W n lo hi).2.toVal = some (u' : EReal) ∧
        l ≤ l' ∧ l' < w.im ∧ w.im < u' ∧ u' ≤ u := by
  induction n with
  | zero => intro lo hi l u hl hu h0 h1 h2; exact ⟨l, u, hl, hu, le_rfl, h1, h2, le_rfl⟩
  | succ n ih =>
    intro lo hi l u hl hu h0 h1 h2
    have hm := toVal_mid hl hu
    unfold lamBisect
    dsimp only
    split
    · next hr =>
      have := lamSide_spec h.args h.pt hB₀ hm (by linarith) hW hr
      simp only [↓reduceIte] at this
      obtain ⟨l', u', a1, a2, a3, a4, a5, a6⟩ := ih hm hu (by linarith) this h2
      exact ⟨l', u', a1, a2, by linarith, a4, a5, a6⟩
    · next hr =>
      have := lamSide_spec h.args h.pt hB₀ hm (by linarith) hW hr
      simp only [Bool.false_eq_true, ↓reduceIte] at this
      obtain ⟨l', u', a1, a2, a3, a4, a5, a6⟩ := ih hl hm h0 h1 this
      exact ⟨l', u', a1, a2, a3, a4, a5, by linarith⟩
    · exact ⟨l, u, hl, hu, le_rfl, h1, h2, le_rfl⟩

/-- **Bisection converges**: after `J` steps, all of them decided for large precisions, the width is divided by `2^J`. -/
theorem lamBisect_width (h : LamData a b d B x y D β w) (J : ℕ) :
    ∀ {lo hi : AzBigExpFloat} {l u : ℝ}, lo.toVal = some (l : EReal) → hi.toVal = some (u : EReal) → 0 ≤ l → l < w.im → w.im < u →
      ∀ᶠ W in atTop, ∀ n, J ≤ n → IsEnclW (lamBisect a b d (B W) W n lo hi) w.im ((u - l) / 2 ^ J) := by
  induction J with
  | zero =>
    intro lo hi l u hl hu h0 h1 h2
    filter_upwards [eventually_ge_atTop 64] with W hW n _
    obtain ⟨l', u', a1, a2, a3, a4, a5, a6⟩ := lamBisect_spec h (isEncl_of_eCv h.hB hW) hW n hl hu h0 h1 h2
    exact ⟨l', u', a1, a2, a4.le, a5.le, by rw [pow_zero, div_one]; linarith⟩
  | succ J ih =>
    intro lo hi l u hl hu h0 h1 h2
    have hm := toVal_mid hl hu
    obtain ⟨n1, n2⟩ := h.ne hm (by linarith)
    have hsome := lamSide_isSome h.args h.pt h.hB hm (by linarith) n1 n2
    have e2 : ∀ t : ℝ, t / 2 / 2 ^ J = t / 2 ^ (J + 1) := fun t => by rw [pow_succ', div_div]
    rcases lt_or_gt_of_ne n1 with g | g
    · filter_upwards [hsome, eventually_ge_atTop 64, ih hm hu (by linarith) g h2] with W a1 a2 a3 n hn
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp a1
      have hs := lamSide_spec h.args h.pt (isEncl_of_eCv h.hB a2) hm (by linarith) a2 hr
      have hrt : r = true := by
        cases r
        · simp only [Bool.false_eq_true, ↓reduceIte] at hs; linarith
        · rfl
      rw [hrt] at hr
      unfold lamBisect
      simp only [hr]
      have := a3 n (by omega)
      rwa [show u - (l + u) / 2 = (u - l) / 2 by ring, e2] at this
    · filter_upwards [hsome, eventually_ge_atTop 64, ih hl hm h0 h1 g] with W a1 a2 a3 n hn
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp a1
      have hs := lamSide_spec h.args h.pt (isEncl_of_eCv h.hB a2) hm (by linarith) a2 hr
      have hrf : r = false := by
        cases r
        · rfl
        · simp only [↓reduceIte] at hs; linarith
      rw [hrf] at hr
      unfold lamBisect
      simp only [hr]
      have := a3 n (by omega)
      rwa [show (l + u) / 2 - l = (u - l) / 2 by ring, e2] at this

/-- The brackets of `v` by bisection, from `[0, β]`. -/
def lamBisectEncl (a b d : AzBigExpFloat) (B : ℕ → Encl) (W : ℕ) : Encl := lamBisect a b d (B W) W W zero (B 64).2

theorem LamData.top (h : LamData a b d B x y D β w) : ∃ u : ℝ, (B 64).2.toVal = some (u : EReal) ∧ w.im < u := by
  obtain ⟨l, u, -, hu, -, h2⟩ := isEncl_of_eCv h.hB le_rfl
  exact ⟨u, hu, by linarith [h.pt.im_mem.1]⟩

theorem lamBisectEncl_isEncl (h : LamData a b d B x y D β w) {W : ℕ} (hW : 64 ≤ W) : IsEncl (lamBisectEncl a b d B W) w.im := by
  obtain ⟨u, hu, h2⟩ := h.top
  obtain ⟨l', u', a1, a2, a3, a4, a5, a6⟩ := lamBisect_spec h (isEncl_of_eCv h.hB hW) hW W toVal_zero_coe hu le_rfl h.pt.hw h2
  exact ⟨l', u', a1, a2, a4.le, a5.le⟩

theorem lamBisectEncl_eCv (h : LamData a b d B x y D β w) : ECv (lamBisectEncl a b d B) w.im := by
  refine Ev.toECv (Ev.of_eventually fun δ hδ => ?_) fun W hW => lamBisectEncl_isEncl h hW
  obtain ⟨u, hu, h2⟩ := h.top
  have hu0 : 0 < u := h.pt.hw.trans h2
  obtain ⟨J, hJ⟩ := exists_nat_gt (u / δ)
  filter_upwards [lamBisect_width h J toVal_zero_coe hu le_rfl h.pt.hw h2, eventually_ge_atTop J] with W hW hJW
  obtain ⟨l, r, a1, a2, a3, a4, a5⟩ := hW W hJW
  refine ⟨l, r, a1, a2, a3, a4, a5.trans ?_⟩
  rw [sub_zero, div_le_iff₀ (by positivity)]
  have h3 : (J : ℝ) ≤ 2 ^ J := by exact_mod_cast Nat.lt_two_pow_self.le
  rw [div_lt_iff₀ hδ] at hJ
  nlinarith

/-! ### The brackets of a part -/

/-- A part of `w`: the imaginary part for `im`. -/
noncomputable def lamVal (im : Bool) (w : ℂ) : ℝ := if im then w.im else w.re

/-- The bracket of the real part, if the enclosure of `S(v)` is positive. -/
def lamReBracket (a b : AzBigExpFloat) (q c s : Encl) (W : ℕ) : Option (Roundable × Roundable) :=
  if lt zero (lamSF a b (fun _ => c) (fun _ => s) W).1 then
    some (listApprox [] (lamUF a b (fun _ => q) (fun _ => c) (fun _ => s)) W)
  else none

/-- The bracket from proposed bounds `q` of `v`, tested at the precision `W`; `B₀` encloses `β`. -/
def lamCertified (im : Bool) (a b d : AzBigExpFloat) (B₀ : Encl) (q : Encl) (W : ℕ) : Option (Roundable × Roundable) :=
  if 64 ≤ W ∧ q.1.isFinite = true ∧ q.2.isFinite = true ∧ lt zero q.1 = true ∧ lt zero q.2 = true then
    if lamSide a b d B₀ q.1 W = some true ∧ lamSide a b d B₀ q.2 W = some false then
      if im then some (listApprox [] (fun _ => q) W)
      else
        let e := Encl.exact (subPrecRound q.2 q.1 W .Ceiling).1
        lamReBracket a b q (Encl.widen W (cosBracket q.1 (expOf q.1) W) e) (Encl.widen W (sinEncl q.1 W) e) W
    else none
  else none

/-- The bracket by bisection. -/
def lamSlow (im : Bool) (a b d : AzBigExpFloat) (B : ℕ → Encl) (W : ℕ) : Option (Roundable × Roundable) :=
  let q := lamBisectEncl a b d B W
  if im then some (listApprox [] (fun _ => q) W)
  else
    let A := memoAt W q (lamBisectEncl a b d B)
    lamReBracket a b q (trigEnclOf false A W) (trigEnclOf true A W) W

theorem lamSF_const (a b : AzBigExpFloat) (C S : ℕ → Encl) (W : ℕ) :
    lamSF a b C S W = lamSF a b (fun _ => C W) (fun _ => S W) W := by unfold lamSF linEncl; rfl

theorem lamUF_const (a b : AzBigExpFloat) (q C S : ℕ → Encl) (W : ℕ) :
    lamUF a b q C S W = lamUF a b (fun _ => q W) (fun _ => C W) (fun _ => S W) W := by
  have h2 : lamCF a b C S W = lamCF a b (fun _ => C W) (fun _ => S W) W := by unfold lamCF linEncl; rfl
  unfold lamUF divEncl prodEncl
  rw [lamSF_const a b C S W, h2]

theorem listApprox_congr {A A' : ℕ → Encl} {W : ℕ} (h : A W = A' W) : listApprox [] A W = listApprox [] A' W := by
  unfold listApprox; rw [h]

theorem lamReBracket_eq {q C S : ℕ → Encl} {W : ℕ} (h : lt zero (lamSF a b C S W).1 = true) :
    lamReBracket a b (q W) (C W) (S W) W = some (listApprox [] (lamUF a b q C S) W) := by
  unfold lamReBracket
  rw [← lamSF_const a b C S W, ite_eq_left h, listApprox_congr (lamUF_const a b q C S W)]

theorem lamReBracket_spec (h : LamData a b d B x y D β w) {q c s : Encl} {W : ℕ} (hW : 64 ≤ W) (hq : IsEncl q w.im)
    (hc : IsEncl c (Real.cos w.im)) (hs : IsEncl s (Real.sin w.im)) {r : Roundable × Roundable}
    (hr : lamReBracket a b q c s W = some r) : IsBracket r w.re := by
  unfold lamReBracket at hr
  split_ifs at hr with h0
  obtain rfl := Option.some.inj hr
  refine isBracket_listApprox_nil hW ?_
  rw [h.pt.re_eq]
  exact lamUF_isEncl h.args hW (q := fun _ => q) (C := fun _ => c) (S := fun _ => s) hq h.pt.hw.le hc hs h0

theorem lamCertified_spec (im : Bool) (h : LamData a b d B x y D β w) {B₀ : Encl} (hB₀ : IsEncl B₀ β) {q : Encl} {W : ℕ}
    {r : Roundable × Roundable} (hr : lamCertified im a b d B₀ q W = some r) : IsBracket r (lamVal im w) := by
  unfold lamCertified at hr
  split_ifs at hr with c1 c2 c3
  all_goals
    obtain ⟨hW, f1, f2, p1, p2⟩ := c1
    have h1 := toVal_of_isFinite f1
    have h2 := toVal_of_isFinite f2
    have q1 := (lt_eq_true_iff toVal_zero_coe h1).mp p1
    have q2 := (lt_eq_true_iff toVal_zero_coe h2).mp p2
    have s1 := lamSide_spec h.args h.pt hB₀ h1 q1 hW c2.1
    have s2 := lamSide_spec h.args h.pt hB₀ h2 q2 hW c2.2
    simp only [↓reduceIte] at s1
    simp only [Bool.false_eq_true, ↓reduceIte] at s2
    have hq : IsEncl q w.im := ⟨_, _, h1, h2, s1.le, s2.le⟩
  · obtain rfl := Option.some.inj hr
    rw [c3]
    exact isBracket_listApprox_nil hW hq
  · have : NeZero W := ⟨by omega⟩
    obtain ⟨e, he, e1, -⟩ := subCeiling_abs h2 h1 W
    obtain ⟨tc, ts⟩ := lamTrig_ev h1 q1
    have hE : IsEncl0 (Encl.exact (subPrecRound q.2 q.1 W .Ceiling).1) e := ⟨e, e, he, he, by linarith, le_rfl, le_rfl⟩
    have hd : |w.im - fval q.1| ≤ e := by rw [abs_of_nonneg (by linarith)]; linarith
    have hr' := lamReBracket_spec h hW hq
      ((isEncl_of_eCv tc hW).widen hE ((Real.abs_cos_sub_cos_le _ _).trans hd))
      ((isEncl_of_eCv ts hW).widen hE ((Real.abs_sin_sub_sin_le _ _).trans hd)) hr
    unfold lamVal
    rwa [ite_eq_right c3]

theorem lamSlow_spec (im : Bool) (h : LamData a b d B x y D β w) {W : ℕ} (hW : 64 ≤ W)
    {r : Roundable × Roundable} (hr : lamSlow im a b d B W = some r) : IsBracket r (lamVal im w) := by
  have hE := lamBisectEncl_eCv h
  unfold lamSlow at hr
  dsimp only at hr
  rw [memoAt_eq] at hr
  split_ifs at hr with hi
  · obtain rfl := Option.some.inj hr
    rw [hi]
    exact isBracket_listApprox_nil hW (isEncl_of_eCv hE hW)
  · have := lamReBracket_spec h hW (isEncl_of_eCv hE hW) (isEncl_of_eCv (hE.trig false) hW) (isEncl_of_eCv (hE.trig true) hW) hr
    unfold lamVal
    rwa [ite_eq_right hi]

/-- Bisection decides the rounding at some step of the loop, at a precision as large as desired. -/
theorem lamSlow_exists (im : Bool) (h : LamData a b d B x y D β w) (p : ℕ) [NeZero p] (mode : RoundingMode) (w₀ : ℕ)
    (hw₀ : 0 < w₀) (N : ℕ) : ∃ f : ℕ, N ≤ w₀ * 2 ^ f ∧ ∃ r, lamSlow im a b d B (w₀ * 2 ^ f) = some r ∧
      (roundingPossible r.1 r.2 p mode).isSome = true := by
  have hE := lamBisectEncl_eCv h
  have e1 : ∀ W, lamSlow im a b d B W = if im then some (listApprox [] (lamBisectEncl a b d B) W) else
      lamReBracket a b (lamBisectEncl a b d B W) (trigEnclOf false (lamBisectEncl a b d B) W) (trigEnclOf true (lamBisectEncl a b d B) W) W :=
    fun W => by
      unfold lamSlow
      dsimp only
      rw [memoAt_eq]
      cases im
      · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
      · rw [ite_eq_left rfl, ite_eq_left rfl]
        exact congrArg some (listApprox_congr rfl)
  cases im with
  | true =>
    obtain ⟨f, hf, hf2⟩ := hE.ev.isSome_exists h.irrational.1 p mode w₀ hw₀ N
    exact ⟨f, hf, _, by rw [e1, ite_eq_left rfl], hf2⟩
  | false =>
    have hc : ECv (trigEnclOf false (lamBisectEncl a b d B)) (Real.cos w.im) := hE.trig false
    have hs : ECv (trigEnclOf true (lamBisectEncl a b d B)) (Real.sin w.im) := hE.trig true
    have hU := lamUF_ev h.args hE.ev h.pt.hw.le hc.ev hs.ev h.pt.lamS_pos
    rw [← h.pt.re_eq] at hU
    have hS := lamSF_ev h.args hc.ev hs.ev
    have hS0 := mul_pos h.args.h0 h.pt.lamS_pos
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hS.eventually (half_pos hS0))
    obtain ⟨f, hf, hf2⟩ := hU.isSome_exists h.irrational.2 p mode w₀ hw₀ (max M N)
    obtain ⟨l, u, hl, hu, l1, l2, l3⟩ := hM _ ((le_max_left _ _).trans hf)
    refine ⟨f, (le_max_right _ _).trans hf, _, ?_, hf2⟩
    rw [e1, ite_eq_right Bool.false_ne_true]
    exact lamReBracket_eq ((lt_eq_true_iff toVal_zero_coe hl).mpr (by linarith))

/-! ### The loop -/

/-- The bracket at the working precision `W`: `alt`, the first one of the proposed brackets, or bisection for a large `W`. -/
def lamApprox (im : Bool) (a b d : AzBigExpFloat) (B : ℕ → Encl) (alt : ℕ → Option (Roundable × Roundable))
    (cand : ℕ → Option (Encl × ℕ)) (p : ℕ) (mode : RoundingMode) (W : ℕ) : Roundable × Roundable :=
  firstBracket p mode [fun _ => alt W, fun _ => (cand W).bind fun q => lamCertified im a b d (B 64) q.1 q.2,
    fun _ => if 64 * (p + zivGuardBits) ≤ W then lamSlow im a b d B W else none]

theorem lamApprox_exists (im : Bool) (alt : ℕ → Option (Roundable × Roundable)) (cand : ℕ → Option (Encl × ℕ))
    (h : ∃ x y D β w, LamData a b d B x y D β w) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    ∃ f : ℕ, (roundingPossible (lamApprox im a b d B alt cand p mode ((p + zivGuardBits) * 2 ^ f)).1
      (lamApprox im a b d B alt cand p mode ((p + zivGuardBits) * 2 ^ f)).2 p mode).isSome = true := by
  obtain ⟨x, y, D, β, w, h⟩ := h
  obtain ⟨f, hf, r, hr, hr2⟩ := lamSlow_exists im h p mode (p + zivGuardBits) (by unfold zivGuardBits; omega) (64 * (p + zivGuardBits))
  refine ⟨f, ?_⟩
  unfold lamApprox
  refine firstBracket_isSome (f := fun _ => if 64 * (p + zivGuardBits) ≤ (p + zivGuardBits) * 2 ^ f then
    lamSlow im a b d B ((p + zivGuardBits) * 2 ^ f) else none) (by simp) (q := r) ?_ hr2
  rw [ite_eq_left hf, hr]

/-- **A part of `w`**, rounded to precision `p` with `mode`, and the comparison with the exact value. -/
def lamPartRound (im : Bool) (a b d : AzBigExpFloat) (B : ℕ → Encl) (alt : ℕ → Option (Roundable × Roundable))
    (cand : ℕ → Option (Encl × ℕ)) (h : ∃ x y D β w, LamData a b d B x y D β w) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  zivLoopCertified (lamApprox im a b d B alt cand p mode) p mode (p + zivGuardBits) (lamApprox_exists im alt cand h p mode)

/-- **The parts are correctly rounded.** -/
theorem lamPartRound_eq (im : Bool) {alt : ℕ → Option (Roundable × Roundable)} (cand : ℕ → Option (Encl × ℕ))
    (h : LamData a b d B x y D β w) (halt : ∀ W, 64 ≤ W → ∀ q, alt W = some q → IsBracket q (lamVal im w)) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    lamPartRound im a b d B alt cand ⟨x, y, D, β, w, h⟩ p mode = roundVal p mode (some ((lamVal im w : ℝ) : EReal)) := by
  have hirr : Irrational (lamVal im w) := by
    unfold lamVal; split_ifs; exacts [h.irrational.1, h.irrational.2]
  refine zivLoopCertified_eq_of_isSome p mode _ hirr _ (fun W hW hs => ?_) _
  have hW' : 64 ≤ W := by unfold zivGuardBits at hW; omega
  refine firstBracket_spec (fun f hf q hq => ?_) hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact halt W hW' q hq
  · obtain ⟨c, -, hc⟩ := Option.bind_eq_some_iff.mp hq
    exact lamCertified_spec im h (isEncl_of_eCv h.hB le_rfl) hc
  · dsimp only at hq
    split_ifs at hq
    exact lamSlow_spec im h hW' hq

end Azurite.AzBigExpFloat
