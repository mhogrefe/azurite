/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.WrightOmegaParts

@[expose] public section

/-!
# The certified loop for the parts of the Wright `ω` function

`omPartRound` rounds the imaginary or the real part of `w = ω(A + βi)`, `β > 0`, correctly (`omPartRound_eq`), for any proposed bounds
`cand` of one of the three unknowns of `WrightOmegaParts.lean`.  At each working precision it uses

* for `A = 1` and a small `β` the explicit bounds `1 − β² ≤ Re w ≤ 1 − β²/32` and `β/2 + β³/1024 ≤ Im w ≤ β/2 + β³` (`omOne`): there the
  parts are extremely close to `1` and `β/2`;
* the proposed bounds, if the sign tests confirm them (`omCertified`).  For floats the imaginary part is also formed as `b − arg w`, and
  the real part as `a − ln |w|`, with `a` and `b` as exact terms: for a huge `A` the parts are extremely close to `a` and `b`;
* bisection for a large precision, which guarantees that the loop ends.
-/

namespace Azurite.AzBigExpFloat

open Filter Topology AzComplexBigExpFloat

variable {a b d : AzBigExpFloat} {A β D : ℝ} {w : ℂ}

theorem OmArgs.rat (h : OmArgs a b d A β D w) : ∃ q r : ℚ, A = q ∧ β = r := by
  have key : ∀ {t : AzBigExpFloat} {v : ℝ}, t.toVal = some (v : EReal) → ∃ q : ℚ, v = q := fun {t v} ht => by
    obtain ⟨q, hq⟩ := exists_rat_fval (isFinite_of_toVal_coe ht)
    exact ⟨q, by rw [← hq, fval_of_toVal_coe ht]⟩
  obtain ⟨u, hu⟩ := key h.ha
  obtain ⟨v, hv⟩ := key h.hb
  obtain ⟨s, hs⟩ := key h.hd
  have hD := h.h0
  exact ⟨u / s, v / s, by push_cast; rw [← hu, ← hs]; field_simp, by push_cast; rw [← hv, ← hs]; field_simp⟩

theorem OmArgs.irrational (h : OmArgs a b d A β D w) : Irrational w.im ∧ Irrational w.re := by
  obtain ⟨q, r, rfl, rfl⟩ := h.rat
  exact irrational_wrightOmega h.pt

theorem OmArgs.beta_pos (h : OmArgs a b d A β D w) : 0 < β := by linarith [h.pt.hw, h.pt.im_mem.1]

/-- At a positive float below `β` the sine is not `0`, and the float is not `v`. -/
theorem OmArgs.ne (h : OmArgs a b d A β D w) {m : AzBigExpFloat} {μ : ℝ} (hm : m.toVal = some (μ : EReal)) :
    μ ≠ w.im ∧ (μ ≠ β → Real.sin (β - μ) ≠ 0) := by
  have hirr := h.irrational.1
  obtain ⟨t, ht⟩ := exists_rat_fval (isFinite_of_toVal_coe hm)
  rw [fval_of_toVal_coe hm] at ht
  refine ⟨fun e => hirr ⟨t, by rw [← ht, e]⟩, fun hne hs => ?_⟩
  obtain ⟨q, r, -, rfl⟩ := h.rat
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
  rw [ht] at hn hne
  have hn0 : n ≠ 0 := fun h0 => hne (by rw [h0, Int.cast_zero, zero_mul] at hn; linarith)
  exact irrational_pi.intCast_mul hn0 ⟨r - t, by push_cast; exact hn.symm⟩

/-! ### Bisection -/

/-- The enclosures for an exact `m`, with sines and cosines that converge for every `m`. -/
def omSlowSide (a b d : AzBigExpFloat) (m : AzBigExpFloat) (W : ℕ) : Option Bool :=
  if le b (exactMul m d) then some false
  else
    let E := omSub b d (fun _ => (m, m))
    let F := memoAt W (E W) E
    omSide a d (m, m) (E W) (trigEnclOf false F W) (trigEnclOf true F W) W

theorem omSlowSide_spec (h : OmArgs a b d A β D w) {m : AzBigExpFloat} {μ : ℝ} (hm : m.toVal = some (μ : EReal)) {W : ℕ} (hW : 64 ≤ W)
    {r : Bool} (hr : omSlowSide a b d m W = some r) : if r then μ < w.im else w.im < μ := by
  unfold omSlowSide at hr
  dsimp only at hr
  rw [memoAt_eq] at hr
  split_ifs at hr with hc
  · obtain rfl := Option.some.inj hr
    have h1 := (le_eq_true_iff h.hb (toVal_exactMul_coe hm h.hd)).mp hc
    have h2 : β ≤ μ := by
      have h0 := h.h0
      by_contra h3
      have := mul_lt_mul_of_pos_left (not_le.mp h3) h0
      linarith
    simp only [Bool.false_eq_true, ↓reduceIte]
    linarith [h.pt.im_mem.1]
  · have hE := omSub_eCv h (t := fun _ => (m, m)) (ECv.exact hm)
    exact omSide_spec h (ptEncl_spec hm) (isEncl_of_eCv hE hW) (isEncl_of_eCv (hE.trig false) hW) (isEncl_of_eCv (hE.trig true) hW) hW hr

theorem omSlowSide_isSome (h : OmArgs a b d A β D w) {m : AzBigExpFloat} {μ : ℝ} (hm : m.toVal = some (μ : EReal)) (hμ : 0 < μ) :
    ∀ᶠ W in atTop, (omSlowSide a b d m W).isSome = true := by
  obtain ⟨n1, n2⟩ := h.ne hm
  by_cases hc : le b (exactMul m d) = true
  · refine .of_forall fun W => ?_
    unfold omSlowSide
    rw [ite_eq_left hc, Option.isSome_some]
  · have hlt : μ < β := by
      have h1 := fun h' => hc ((le_eq_true_iff h.hb (toVal_exactMul_coe hm h.hd)).mpr h')
      by_contra h3
      exact h1 (by have := mul_le_mul_of_nonneg_left (not_lt.mp h3) h.h0.le; linarith)
    have hE := omSub_eCv h (t := fun _ => (m, m)) (ECv.exact hm)
    have hs : Ev (trigEnclOf true (omSub b d fun _ => (m, m))) (Real.sin (β - μ)) := (hE.trig true).ev
    have hc' : Ev (trigEnclOf false (omSub b d fun _ => (m, m))) (Real.cos (β - μ)) := (hE.trig false).ev
    filter_upwards [omSide_isSome h (ECv.exact hm).ev hE.ev hc' hs hμ hlt n1 (n2 hlt.ne)] with W hW
    unfold omSlowSide
    dsimp only
    rw [ite_eq_right hc, memoAt_eq]
    exact hW

/-- `n` steps of bisection, or fewer if a step is not decided. -/
def bisectBy (side : AzBigExpFloat → Option Bool) : ℕ → AzBigExpFloat → AzBigExpFloat → Encl
  | 0, lo, hi => (lo, hi)
  | n + 1, lo, hi =>
    let m := exactAdd lo hi <<< AzInt.ofInt (-1)
    match side m with
    | some true => bisectBy side n m hi
    | some false => bisectBy side n lo m
    | none => (lo, hi)

section Bisect

variable {side : AzBigExpFloat → Option Bool} {v : ℝ}

/-- The answers are right. -/
def SideOk (side : AzBigExpFloat → Option Bool) (v : ℝ) : Prop :=
  ∀ {m : AzBigExpFloat} {μ : ℝ} {r : Bool}, m.toVal = some (μ : EReal) → side m = some r → if r then μ < v else v < μ

theorem bisectBy_spec (hs : SideOk side v) (n : ℕ) :
    ∀ {lo hi : AzBigExpFloat} {l u : ℝ}, lo.toVal = some (l : EReal) → hi.toVal = some (u : EReal) → l < v → v < u →
      ∃ l' u' : ℝ, (bisectBy side n lo hi).1.toVal = some (l' : EReal) ∧ (bisectBy side n lo hi).2.toVal = some (u' : EReal) ∧
        l ≤ l' ∧ l' < v ∧ v < u' ∧ u' ≤ u := by
  induction n with
  | zero => intro lo hi l u hl hu h1 h2; exact ⟨l, u, hl, hu, le_rfl, h1, h2, le_rfl⟩
  | succ n ih =>
    intro lo hi l u hl hu h1 h2
    have hm := toVal_mid hl hu
    unfold bisectBy
    dsimp only
    split
    · next hr =>
      have := hs hm hr
      simp only [↓reduceIte] at this
      obtain ⟨l', u', a1, a2, a3, a4, a5, a6⟩ := ih hm hu this h2
      exact ⟨l', u', a1, a2, by linarith, a4, a5, a6⟩
    · next hr =>
      have := hs hm hr
      simp only [Bool.false_eq_true, ↓reduceIte] at this
      obtain ⟨l', u', a1, a2, a3, a4, a5, a6⟩ := ih hl hm h1 this
      exact ⟨l', u', a1, a2, a3, a4, a5, by linarith⟩
    · exact ⟨l, u, hl, hu, le_rfl, h1, h2, le_rfl⟩

/-- **Bisection converges**, if every positive float is decided from some precision on. -/
theorem bisectBy_width {side : ℕ → AzBigExpFloat → Option Bool} (hs : ∀ W, 64 ≤ W → SideOk (side W) v)
    (hd : ∀ {m : AzBigExpFloat} {μ : ℝ}, m.toVal = some (μ : EReal) → 0 < μ → μ ≠ v ∧ ∀ᶠ W in atTop, (side W m).isSome = true) (J : ℕ) :
    ∀ {lo hi : AzBigExpFloat} {l u : ℝ}, lo.toVal = some (l : EReal) → hi.toVal = some (u : EReal) → 0 ≤ l → l < v → v < u →
      ∀ᶠ W in atTop, ∀ n, J ≤ n → IsEnclW (bisectBy (side W) n lo hi) v ((u - l) / 2 ^ J) := by
  induction J with
  | zero =>
    intro lo hi l u hl hu h0 h1 h2
    filter_upwards [eventually_ge_atTop 64] with W hW n _
    obtain ⟨l', u', a1, a2, a3, a4, a5, a6⟩ := bisectBy_spec (hs W hW) n hl hu h1 h2
    exact ⟨l', u', a1, a2, a4.le, a5.le, by rw [pow_zero, div_one]; linarith⟩
  | succ J ih =>
    intro lo hi l u hl hu h0 h1 h2
    have hm := toVal_mid hl hu
    obtain ⟨n1, hsome⟩ := hd hm (by linarith)
    have e2 : ∀ t : ℝ, t / 2 / 2 ^ J = t / 2 ^ (J + 1) := fun t => by rw [pow_succ', div_div]
    rcases lt_or_gt_of_ne n1 with g | g
    · filter_upwards [hsome, eventually_ge_atTop 64, ih hm hu (by linarith) g h2] with W a1 a2 a3 n hn
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp a1
      have h3 := hs W a2 hm hr
      have hrt : r = true := by
        cases r
        · simp only [Bool.false_eq_true, ↓reduceIte] at h3; linarith
        · rfl
      rw [hrt] at hr
      unfold bisectBy
      simp only [hr]
      have := a3 n (by omega)
      rwa [show u - (l + u) / 2 = (u - l) / 2 by ring, e2] at this
    · filter_upwards [hsome, eventually_ge_atTop 64, ih hl hm h0 h1 g] with W a1 a2 a3 n hn
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp a1
      have h3 := hs W a2 hm hr
      have hrf : r = false := by
        cases r
        · rfl
        · simp only [↓reduceIte] at h3; linarith
      rw [hrf] at hr
      unfold bisectBy
      simp only [hr]
      have := a3 n (by omega)
      rwa [show (l + u) / 2 - l = (u - l) / 2 by ring, e2] at this

end Bisect

/-- An upper bound for `β`. -/
def omTop (b d : AzBigExpFloat) : AzBigExpFloat := (divPrecRound b d 64 .Ceiling).1

/-- The bounds of `v` by bisection. -/
def omBisect (a b d : AzBigExpFloat) (W : ℕ) : Encl := bisectBy (fun m => omSlowSide a b d m W) W zero (omTop b d)

theorem OmArgs.top (h : OmArgs a b d A β D w) : ∃ u : ℝ, (omTop b d).toVal = some (u : EReal) ∧ w.im < u := by
  obtain ⟨r, hr, r1, -⟩ := divCeiling_abs h.hb h.hd h.h0.ne' 64
  rw [mul_div_cancel_left₀ _ h.h0.ne'] at r1
  exact ⟨r, hr, by linarith [h.pt.im_mem.1]⟩

theorem omBisect_eCv (h : OmArgs a b d A β D w) : ECv (omBisect a b d) w.im := by
  obtain ⟨u, hu, h2⟩ := h.top
  have hs : ∀ W, 64 ≤ W → SideOk (fun m => omSlowSide a b d m W) w.im := fun W hW => fun hm hr => omSlowSide_spec h hm hW hr
  refine Ev.toECv (Ev.of_eventually fun δ hδ => ?_) fun W hW => ?_
  · have hu0 : 0 < u := h.pt.hw.trans h2
    obtain ⟨J, hJ⟩ := exists_nat_gt (u / δ)
    filter_upwards [bisectBy_width (side := fun W m => omSlowSide a b d m W) hs (fun hm hμ => ⟨(h.ne hm).1, omSlowSide_isSome h hm hμ⟩) J
      toVal_zero_coe hu le_rfl h.pt.hw h2, eventually_ge_atTop J] with W hW hJW
    obtain ⟨l, r, a1, a2, a3, a4, a5⟩ := hW W hJW
    refine ⟨l, r, a1, a2, a3, a4, a5.trans ?_⟩
    rw [sub_zero, div_le_iff₀ (by positivity)]
    have h3 : (J : ℝ) ≤ 2 ^ J := by exact_mod_cast Nat.lt_two_pow_self.le
    rw [div_lt_iff₀ hδ] at hJ
    nlinarith
  · obtain ⟨l', u', a1, a2, a3, a4, a5, a6⟩ := bisectBy_spec (hs W hW) W toVal_zero_coe hu h.pt.hw h2
    exact ⟨l', u', a1, a2, a4.le, a5.le⟩

/-! ### The brackets -/

/-- The bracket of the real part `v cos α/sin α`. -/
def omReBracket (q c s : Encl) (W : ℕ) : Option (Roundable × Roundable) :=
  if lt zero s.1 then some (listApprox [] (omU (fun _ => q) (fun _ => c) (fun _ => s)) W) else none

theorem omReBracket_spec (h : OmArgs a b d A β D w) {q c s : Encl} {W : ℕ} (hW : 64 ≤ W) (hq : IsEncl q w.im)
    (hc : IsEncl c (Real.cos (β - w.im))) (hs : IsEncl s (Real.sin (β - w.im))) {r : Roundable × Roundable}
    (hr : omReBracket q c s W = some r) : IsBracket r w.re := by
  unfold omReBracket at hr
  split_ifs at hr with h0
  obtain rfl := Option.some.inj hr
  refine isBracket_listApprox_nil hW ?_
  rw [h.pt.omega_re.1]
  exact omU_isEncl hW (q := fun _ => q) (c := fun _ => c) (s := fun _ => s) hq h.pt.hw.le hc hs h0

/-- `−ln |w|`. -/
def omNegLn (q s : Encl) (W : ℕ) : Encl :=
  let L := omL (fun _ => q) (fun _ => s) W
  (-L.2, -L.1)

/-- The bracket of the real part `A − ln |w|`, with the exact term `a` for `d = 1`. -/
def omReFar (a d : AzBigExpFloat) (q s : Encl) (W : ℕ) : Option (Roundable × Roundable) :=
  if lt zero q.1 && lt zero s.1 then
    if eqIEEE d one then some (listApprox [a] (fun _ => omNegLn q s W) W)
    else some (listApprox [] (linEncl a d d (fun _ => (one, one)) (fun _ => omNegLn q s W)) W)
  else none

theorem omReFar_spec (h : OmArgs a b d A β D w) {q s : Encl} {W : ℕ} (hW : 64 ≤ W) (hq : IsEncl q w.im)
    (hs : IsEncl s (Real.sin (β - w.im))) {r : Roundable × Roundable} (hr : omReFar a d q s W = some r) : IsBracket r w.re := by
  unfold omReFar at hr
  split_ifs at hr with h0 h1 <;> obtain rfl := Option.some.inj hr <;> rw [Bool.and_eq_true] at h0
  all_goals
    have hL := isEncl_neg (omL_isEncl hW (q := fun _ => q) (s := fun _ => s) hq h0.1 hs h0.2)
    have hre := h.pt.omega_re.2
  · have hD : D = 1 := by
      obtain ⟨v, v1, v2⟩ := (eqIEEE_iff _ _).mp h1
      rw [h.hd] at v1; rw [toVal_one', ← v1, Option.some.injEq, EReal.coe_eq_coe_iff] at v2; exact v2.symm
    refine isBracket_listApprox_encl (isFinite_of_toVal_coe h.ha) ?_ hW
    rw [fval_of_toVal_coe h.ha, hD, one_mul, hre, sub_sub_cancel_left]
    exact hL
  · refine isBracket_listApprox_nil hW ?_
    have h2 := h.h0
    have := linEncl_isEncl (A := fun _ => (one, one)) (B := fun _ => omNegLn q s W) h.ha h.hd h.hd h2 hW (ptEncl_spec toVal_one') hL
    have e : (D * A * 1 + D * -Real.log (w.im / Real.sin (β - w.im))) / D = w.re := by rw [hre]; field_simp; ring
    rw [e] at this
    exact this

/-- The bracket of the imaginary part `b − arg w`, for `d = 1`. -/
def omImFar (b d : AzBigExpFloat) (E : Encl) (W : ℕ) : Option (Roundable × Roundable) :=
  if eqIEEE d one then some (listApprox [b] (fun _ => (-E.2, -E.1)) W) else none

theorem omImFar_spec (h : OmArgs a b d A β D w) {E : Encl} {W : ℕ} (hW : 64 ≤ W) (hE : IsEncl E (β - w.im))
    {r : Roundable × Roundable} (hr : omImFar b d E W = some r) : IsBracket r w.im := by
  unfold omImFar at hr
  split_ifs at hr with h1
  obtain rfl := Option.some.inj hr
  have hD : D = 1 := by
    obtain ⟨v, v1, v2⟩ := (eqIEEE_iff _ _).mp h1
    rw [h.hd] at v1; rw [toVal_one', ← v1, Option.some.injEq, EReal.coe_eq_coe_iff] at v2; exact v2.symm
  refine isBracket_listApprox_encl (isFinite_of_toVal_coe h.hb) ?_ hW
  rw [fval_of_toVal_coe h.hb, hD, one_mul]
  have := isEncl_neg hE
  rwa [neg_sub] at this

/-- The first one of some brackets that decides the rounding, if there is one. -/
def pickBracket (p : ℕ) (mode : RoundingMode) (l : List (Unit → Option (Roundable × Roundable))) : Option (Roundable × Roundable) :=
  let r := firstBracket p mode l
  if (roundingPossible r.1 r.2 p mode).isSome then some r else none

theorem pickBracket_spec {p : ℕ} {mode : RoundingMode} {x : ℝ} {l : List (Unit → Option (Roundable × Roundable))}
    (hl : ∀ f ∈ l, ∀ q, f () = some q → IsBracket q x) {r : Roundable × Roundable} (hr : pickBracket p mode l = some r) : IsBracket r x := by
  unfold pickBracket at hr
  dsimp only at hr
  split_ifs at hr with h
  obtain rfl := Option.some.inj hr
  exact firstBracket_spec hl h

/-- Does `Im w` increase with the unknown? -/
def OmKind.up : OmKind → Bool
  | .arg => false
  | _ => true

/-- The bracket from proposed bounds `t` of an unknown, tested at the precision `W`. -/
def omCertified (im : Bool) (a b d : AzBigExpFloat) (p : ℕ) (mode : RoundingMode) (k : OmKind) (t : Encl) (W : ℕ) :
    Option (Roundable × Roundable) :=
  if 64 ≤ W ∧ t.1.isFinite = true ∧ t.2.isFinite = true then
    if omTest a b d k t.1 W = some k.up ∧ omTest a b d k t.2 W = some (!k.up) then
      (omPack b d k t W).bind fun P =>
        if im then pickBracket p mode [fun _ => some (listApprox [] (fun _ => P.q) W), fun _ => omImFar b d P.E W]
        else pickBracket p mode [fun _ => omReBracket P.q P.c P.s W, fun _ => omReFar a d P.q P.s W]
    else none
  else none

theorem omCertified_spec (im : Bool) (h : OmArgs a b d A β D w) {p : ℕ} {mode : RoundingMode} {k : OmKind} {t : Encl} {W : ℕ}
    {r : Roundable × Roundable} (hr : omCertified im a b d p mode k t W = some r) : IsBracket r (lamVal im w) := by
  unfold omCertified at hr
  split at hr
  swap
  · exact absurd hr (by simp)
  rename_i c1
  split at hr
  swap
  · exact absurd hr (by simp)
  rename_i c2
  obtain ⟨hW, f1, f2⟩ := c1
  have h1 := toVal_of_isFinite f1
  have h2 := toVal_of_isFinite f2
  have s1 := omTest_spec h k h1 hW c2.1
  have s2 := omTest_spec h k h2 hW c2.2
  -- the value of the unknown
  obtain ⟨τ, hτ, ht⟩ : ∃ τ, k.val β τ = w.im ∧ IsEncl t τ := by
    cases k with
    | im =>
      simp only [OmKind.val, OmKind.up, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at s1 s2
      exact ⟨w.im, rfl, _, _, h1, h2, s1.le, s2.le⟩
    | arg =>
      simp only [OmKind.val, OmKind.up, ↓reduceIte, Bool.not_false, Bool.false_eq_true] at s1 s2
      exact ⟨β - w.im, by unfold OmKind.val; ring, _, _, h1, h2, by linarith, by linarith⟩
    | coarg =>
      simp only [OmKind.val, OmKind.up, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at s1 s2
      exact ⟨w.im - β + Real.pi, by unfold OmKind.val; ring, _, _, h1, h2, by linarith, by linarith⟩
  obtain ⟨P, hP, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨p1, p2, p3, p4⟩ := omPack_spec h k ht hW hP
  rw [hτ] at p1 p2 p3 p4
  cases im with
  | true =>
    rw [ite_eq_left rfl] at hr
    refine pickBracket_spec (fun f hf q hq => ?_) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · obtain rfl := Option.some.inj hq
      exact isBracket_listApprox_nil hW p1
    · exact omImFar_spec h hW p2 hq
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at hr
    refine pickBracket_spec (fun f hf q hq => ?_) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact omReBracket_spec h hW p1 p3 p4 hq
    · exact omReFar_spec h hW p1 p4 hq

/-- The bracket for `z = 1 + bi` with a small `b`. -/
def omOne (im : Bool) (a b d : AzBigExpFloat) (W : ℕ) : Option (Roundable × Roundable) :=
  if eqIEEE d one && eqIEEE a one && le b (powerOf2 (AzInt.ofInt (-2))) then
    if im then
      let c := exactMul b (exactMul b b)
      some (listApprox [b <<< AzInt.ofInt (-1)] (fun _ => (c <<< AzInt.ofInt (-10), c)) W)
    else
      let c := exactMul b b
      some (listApprox [one] (fun _ => (-c, -(c <<< AzInt.ofInt (-5)))) W)
  else none

theorem omOne_spec (im : Bool) (h : OmArgs a b d A β D w) {W : ℕ} (hW : 64 ≤ W) {r : Roundable × Roundable}
    (hr : omOne im a b d W = some r) : IsBracket r (lamVal im w) := by
  unfold omOne at hr
  dsimp only at hr
  split_ifs at hr with hc hi
  all_goals
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    have hD : D = 1 := by
      obtain ⟨v, v1, v2⟩ := (eqIEEE_iff _ _).mp hc.1.1
      rw [h.hd] at v1; rw [toVal_one', ← v1, Option.some.injEq, EReal.coe_eq_coe_iff] at v2; exact v2.symm
    have hA : A = 1 := by
      obtain ⟨v, v1, v2⟩ := (eqIEEE_iff _ _).mp hc.1.2
      rw [h.ha, hD, one_mul] at v1; rw [toVal_one', ← v1, Option.some.injEq, EReal.coe_eq_coe_iff] at v2; exact v2.symm
    have hb := h.hb
    rw [hD, one_mul] at hb
    have hβ : β ≤ 1 / 4 := by
      have := (le_eq_true_iff hb (toVal_powerOf2 _)).mp hc.2
      rw [AzInt.toInt_ofInt] at this
      norm_num at this
      linarith
    have hpt := h.pt
    rw [hA] at hpt
    have hI := wrightOmega_one_im hpt h.beta_pos hβ
    obtain rfl := Option.some.inj hr
  · have h2 := toVal_shiftLeft_of_toVal hb (AzInt.ofInt (-1))
    have h3 := toVal_exactMul_coe hb (toVal_exactMul_coe hb hb)
    have h4 := toVal_shiftLeft_of_toVal h3 (AzInt.ofInt (-10))
    rw [AzInt.toInt_ofInt] at h2 h4
    rw [hi]
    refine isBracket_listApprox_encl (isFinite_of_toVal_coe h2) ⟨_, _, h4, h3, ?_, ?_⟩ hW
    all_goals
      rw [fval_of_toVal_coe h2]
      unfold lamVal
      rw [ite_eq_left rfl]
      norm_num
      nlinarith [hI.1, hI.2]
  · have h3 := toVal_exactMul_coe hb hb
    have h4 := toVal_shiftLeft_of_toVal h3 (AzInt.ofInt (-5))
    rw [AzInt.toInt_ofInt] at h4
    have hβ3 : 0 < β ^ 3 := pow_pos h.beta_pos 3
    have hR := wrightOmega_one_re hpt hβ (by linarith [hI.1])
    refine isBracket_listApprox_encl (isFinite_of_toVal_coe toVal_one') ⟨_, _, toVal_neg_of_coe h3, toVal_neg_of_coe h4, ?_, ?_⟩ hW
    all_goals
      rw [fval_of_toVal_coe toVal_one']
      unfold lamVal
      rw [ite_eq_right hi]
      norm_num
      nlinarith [hR.1, hR.2]

/-- The bracket by bisection. -/
def omSlow (im : Bool) (a b d : AzBigExpFloat) (W : ℕ) : Option (Roundable × Roundable) :=
  if im then some (listApprox [] (omBisect a b d) W)
  else
    let q := omBisect a b d W
    let E := omSub b d (memoAt W q (omBisect a b d))
    let F := memoAt W (E W) E
    omReBracket q (trigEnclOf false F W) (trigEnclOf true F W) W

theorem omSlow_eq (a b d : AzBigExpFloat) (W : ℕ) : omSlow false a b d W = omReBracket (omBisect a b d W)
    (trigEnclOf false (omSub b d (omBisect a b d)) W) (trigEnclOf true (omSub b d (omBisect a b d)) W) W := by
  unfold omSlow
  dsimp only
  rw [ite_eq_right Bool.false_ne_true, memoAt_eq, memoAt_eq]

theorem omSlow_spec (im : Bool) (h : OmArgs a b d A β D w) {W : ℕ} (hW : 64 ≤ W) {r : Roundable × Roundable}
    (hr : omSlow im a b d W = some r) : IsBracket r (lamVal im w) := by
  have hE := omBisect_eCv h
  cases im with
  | true =>
    unfold omSlow at hr
    rw [ite_eq_left rfl] at hr
    obtain rfl := Option.some.inj hr
    exact isBracket_listApprox_nil hW (isEncl_of_eCv hE hW)
  | false =>
    rw [omSlow_eq] at hr
    have hS := omSub_eCv h hE
    exact omReBracket_spec h hW (isEncl_of_eCv hE hW) (isEncl_of_eCv (hS.trig false) hW) (isEncl_of_eCv (hS.trig true) hW) hr

/-- Bisection decides the rounding at some step of the loop, at a precision as large as desired. -/
theorem omSlow_exists (im : Bool) (h : OmArgs a b d A β D w) (p : ℕ) [NeZero p] (mode : RoundingMode) (w₀ : ℕ) (hw₀ : 0 < w₀) (N : ℕ) :
    ∃ f : ℕ, N ≤ w₀ * 2 ^ f ∧ ∃ r, omSlow im a b d (w₀ * 2 ^ f) = some r ∧ (roundingPossible r.1 r.2 p mode).isSome = true := by
  have hE := omBisect_eCv h
  cases im with
  | true =>
    obtain ⟨f, hf, hf2⟩ := hE.ev.isSome_exists h.irrational.1 p mode w₀ hw₀ N
    exact ⟨f, hf, _, by unfold omSlow; rw [ite_eq_left rfl], hf2⟩
  | false =>
    have hS := omSub_eCv h hE
    have hc : Ev (trigEnclOf false (omSub b d (omBisect a b d))) (Real.cos (β - w.im)) := (hS.trig false).ev
    have hs : Ev (trigEnclOf true (omSub b d (omBisect a b d))) (Real.sin (β - w.im)) := (hS.trig true).ev
    have h0 : 0 < Real.sin (β - w.im) := Real.sin_pos_of_pos_of_lt_pi h.pt.im_mem.1 h.pt.im_mem.2
    have hU := omU_ev hE.ev h.pt.hw.le hc hs h0
    rw [← h.pt.omega_re.1] at hU
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hs.eventually (half_pos h0))
    obtain ⟨f, hf, hf2⟩ := hU.isSome_exists h.irrational.2 p mode w₀ hw₀ (max M N)
    obtain ⟨l, u, hl, hu, l1, l2, l3⟩ := hM _ ((le_max_left _ _).trans hf)
    refine ⟨f, (le_max_right _ _).trans hf, _, ?_, hf2⟩
    rw [omSlow_eq]
    unfold omReBracket
    rw [ite_eq_left ((lt_eq_true_iff toVal_zero_coe hl).mpr (by linarith))]
    exact congrArg some (listApprox_congr (omU_const _ _ _ _).symm)

/-! ### The loop -/

/-- The bracket at the working precision `W`. -/
def omApprox (im : Bool) (a b d : AzBigExpFloat) (cand : ℕ → Option (OmKind × Encl × ℕ)) (p : ℕ) (mode : RoundingMode) (W : ℕ) :
    Roundable × Roundable :=
  firstBracket p mode [fun _ => omOne im a b d W, fun _ => (cand W).bind fun q => omCertified im a b d p mode q.1 q.2.1 q.2.2,
    fun _ => if 64 * (p + zivGuardBits) ≤ W then omSlow im a b d W else none]

theorem omApprox_exists (im : Bool) (cand : ℕ → Option (OmKind × Encl × ℕ)) (h : ∃ A β D w, OmArgs a b d A β D w) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : ∃ f : ℕ, (roundingPossible (omApprox im a b d cand p mode ((p + zivGuardBits) * 2 ^ f)).1
      (omApprox im a b d cand p mode ((p + zivGuardBits) * 2 ^ f)).2 p mode).isSome = true := by
  obtain ⟨A, β, D, w, h⟩ := h
  obtain ⟨f, hf, r, hr, hr2⟩ := omSlow_exists im h p mode (p + zivGuardBits) (by unfold zivGuardBits; omega) (64 * (p + zivGuardBits))
  refine ⟨f, ?_⟩
  unfold omApprox
  refine firstBracket_isSome (f := fun _ => if 64 * (p + zivGuardBits) ≤ (p + zivGuardBits) * 2 ^ f then
    omSlow im a b d ((p + zivGuardBits) * 2 ^ f) else none) (by simp) (q := r) ?_ hr2
  rw [ite_eq_left hf, hr]

/-- **A part of `ω(A + βi)`**, rounded to precision `p` with `mode`, and the comparison with the exact value. -/
def omPartRound (im : Bool) (a b d : AzBigExpFloat) (cand : ℕ → Option (OmKind × Encl × ℕ)) (h : ∃ A β D w, OmArgs a b d A β D w)
    (p : ℕ) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  zivLoopCertified (omApprox im a b d cand p mode) p mode (p + zivGuardBits) (omApprox_exists im cand h p mode)

/-- **The parts are correctly rounded.** -/
theorem omPartRound_eq (im : Bool) (cand : ℕ → Option (OmKind × Encl × ℕ)) (h : OmArgs a b d A β D w) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    omPartRound im a b d cand ⟨A, β, D, w, h⟩ p mode = roundVal p mode (some ((lamVal im w : ℝ) : EReal)) := by
  have hirr : Irrational (lamVal im w) := by
    unfold lamVal; split_ifs; exacts [h.irrational.1, h.irrational.2]
  refine zivLoopCertified_eq_of_isSome p mode _ hirr _ (fun W hW hs => ?_) _
  have hW' : 64 ≤ W := by unfold zivGuardBits at hW; omega
  refine firstBracket_spec (fun f hf q hq => ?_) hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact omOne_spec im h hW' hq
  · obtain ⟨c, -, hc⟩ := Option.bind_eq_some_iff.mp hq
    exact omCertified_spec im h hc
  · dsimp only at hq
    split_ifs at hq
    exact omSlow_spec im h hW' hq

end Azurite.AzBigExpFloat
