/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.AgmEncl

@[expose] public section

/-!
# The right choice of the square root

`agmRootEncl w a p side` encloses `agmRoot α β`, for enclosures `a` of `α` and `p` of `αβ`: one of the two square roots is enclosed (`rootAny`), and
it is negated if it is on the wrong side of `α`.  The side is that of `Re (s ᾱ) > 0`, or, if this number may be `0`, that of `Im (s ᾱ)`, which is
known for the first step (`AgmSide`).  `agmRootEncl_spec`: the result is right.  `agmRootEncl_ev`: it converges.
-/

namespace Azurite.AzBigExpFloat

open Filter Topology Complex

/-! ### The right square root -/

/-- `Re (s ā)` and `Im (s ā)`. -/
def dotE (w : ℕ) (s a : CEncl) : Encl := addE w (enclMulAny w s.1 a.1) (enclMulAny w s.2 a.2)
def crossE (w : ℕ) (s a : CEncl) : Encl := subE w (enclMulAny w s.2 a.1) (enclMulAny w s.1 a.2)

/-- The side by the imaginary part. -/
def rootSideIm (w : ℕ) (a s : CEncl) (side : Option Bool) : Option Bool :=
  match side with
  | none => none
  | some e =>
    let y := crossE w s a
    if lt zero y.1 then some e else if lt y.2 zero then some (!e) else none

/-- Is the square root `s` on the right side of `a`?  `side` is the sign of `AgmSide`, if it is needed. -/
def rootSide (w : ℕ) (a s : CEncl) (side : Option Bool) : Option Bool :=
  let x := dotE w s a
  if lt zero x.1 then some true else if lt x.2 zero then some false
  else rootSideIm w a s side

/-- **The right choice** of the square root of `p = ab`; the flag tells whether it is valid. -/
def agmRootEncl (w : ℕ) (a p : CEncl) (side : Option Bool) : CEncl × Bool :=
  let r := rootAny w p
  match rootSide w a r.1 side with
  | some true => r
  | some false => (negC r.1, r.2)
  | none => (r.1, false)

/-- What is known about `side`. -/
def SideOf (a b : ℂ) (side : Option Bool) : Prop := ∀ e, side = some e → AgmSide a b (if e then 1 else -1)

theorem dotE_isEncl {W : ℕ} (hW : 64 ≤ W) {s a : CEncl} {σ α : ℂ} (hs : IsC s σ) (ha : IsC a α) : IsEncl (dotE W s a) (σ * (starRingEnd ℂ) α).re := by
  have h0 : W ≠ 0 := by omega
  have := addE_isEncl hW (enclMulAny_spec hs.1 ha.1 h0) (enclMulAny_spec hs.2 ha.2 h0)
  rwa [mul_re, conj_re, conj_im, mul_neg, sub_neg_eq_add]

theorem crossE_isEncl {W : ℕ} (hW : 64 ≤ W) {s a : CEncl} {σ α : ℂ} (hs : IsC s σ) (ha : IsC a α) :
    IsEncl (crossE W s a) (σ * (starRingEnd ℂ) α).im := by
  have h0 : W ≠ 0 := by omega
  have := subE_isEncl hW (enclMulAny_spec hs.2 ha.1 h0) (enclMulAny_spec hs.1 ha.2 h0)
  rw [mul_im, conj_re, conj_im, mul_neg, neg_add_eq_sub]
  exact this

theorem rootSide_spec {W : ℕ} (hW : 64 ≤ W) {a s : CEncl} {α β σ : ℂ} (ha : IsC a α) (hs : IsC s σ) (hsq : σ ^ 2 = α * β) (h0 : α ≠ 0)
    {side : Option Bool} (hside : SideOf α β side) {r : Bool} (hr : rootSide W a s side = some r) :
    agmRoot α β = if r then σ else -σ := by
  obtain ⟨xl, xu, x1, x2, x3, x4⟩ := dotE_isEncl hW hs ha
  have hneg : (-σ) ^ 2 = α * β := by rw [neg_sq]; exact hsq
  unfold rootSide at hr
  dsimp only at hr
  split_ifs at hr with c1 c2
  · obtain rfl := Option.some.inj hr
    exact (eq_agmRoot_of_re hsq (((lt_eq_true_iff toVal_zero_real x1).mp c1).trans_le x3)).symm
  · obtain rfl := Option.some.inj hr
    refine (eq_agmRoot_of_re hneg ?_).symm
    rw [neg_mul, neg_re]
    have := (lt_eq_true_iff x2 toVal_zero_real).mp c2
    linarith
  · obtain ⟨yl, yu, y1, y2, y3, y4⟩ := crossE_isEncl hW hs ha
    unfold rootSideIm at hr
    cases side with
    | none => simp at hr
    | some e =>
      have he := hside e rfl
      dsimp only at hr
      split_ifs at hr with c3 c4
      · have hy := ((lt_eq_true_iff toVal_zero_real y1).mp c3).trans_le y3
        obtain rfl := Option.some.inj hr
        cases e
        · refine (eq_agmRoot_of_im hneg h0 he ?_).symm
          rw [neg_mul, neg_im]; simp only [Bool.false_eq_true, ↓reduceIte]; linarith
        · refine (eq_agmRoot_of_im hsq h0 he ?_).symm
          simp only [↓reduceIte]; linarith
      · have hy := y4.trans_lt ((lt_eq_true_iff y2 toVal_zero_real).mp c4)
        obtain rfl := Option.some.inj hr
        cases e
        · refine (eq_agmRoot_of_im hsq h0 he ?_).symm
          simp only [Bool.false_eq_true, ↓reduceIte]; linarith
        · refine (eq_agmRoot_of_im hneg h0 he ?_).symm
          rw [neg_mul, neg_im]; simp only [↓reduceIte]; linarith

theorem agmRootEncl_spec {W : ℕ} (hW : 64 ≤ W) {a p : CEncl} {α β : ℂ} (ha : IsC a α) (hp : IsC p (α * β)) (h0 : α ≠ 0)
    {side : Option Bool} (hside : SideOf α β side) (h : (agmRootEncl W a p side).2 = true) : IsC (agmRootEncl W a p side).1 (agmRoot α β) := by
  unfold agmRootEncl at h ⊢
  dsimp only at h ⊢
  cases hr : rootSide W a (rootAny W p).1 side with
  | none => rw [hr] at h; exact absurd h Bool.false_ne_true
  | some r =>
    have hv : (rootAny W p).2 = true := by rw [hr] at h; cases r <;> exact h
    obtain ⟨h1, h2⟩ := rootAny_spec hW hp hv
    have := rootSide_spec hW ha h2 (anyRoot_sq h1) h0 hside hr
    cases r
    · simp only [Bool.false_eq_true, ↓reduceIte] at this ⊢
      rw [this]; exact negC_isC h2
    · simp only [↓reduceIte] at this ⊢
      rw [this]; exact h2

/-! ### Convergence of the square root -/

/-- The branches of `rootAny`. -/
def rootBranch (w : ℕ) (neg : Bool) (p : CEncl) : CEncl × Bool :=
  let r := rootBig w neg p
  let s := divE w p.2 (addE w r.1 r.1)
  (if neg then (s, r.1) else (r.1, s), r.2 && lt zero (addE w r.1 r.1).1)

theorem rootAny_eq (w : ℕ) (p : CEncl) : rootAny w p = rootBranch w p.1.1.isNegative p := rfl

theorem rootBranch_ev {P : ℕ → CEncl} {z : ℂ} (hP : EvC P z) (hz : z ≠ 0) (neg : Bool) (hn : 0 ≤ if neg then -z.re else z.re) :
    (∀ᶠ w in atTop, (rootBranch w neg (P w)).2 = true) ∧ EvC (fun w => (rootBranch w neg (P w)).1) (anyRoot neg z) := by
  have hN := normSq_pos.mpr hz
  have h1 := hP.normE
  have h2 := h1.sqrt hN
  have hm : Ev (fun w => Encl.half (if neg then subE w (Encl.sqrt w (normE w (P w))) (P w).1 else addE w (Encl.sqrt w (normE w (P w))) (P w).1))
      ((√(normSq z) + (if neg then -z.re else z.re)) / 2) := by
    refine Ev.half ?_
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact h2.addE hP.1
    · simp only [↓reduceIte]; rw [← sub_eq_add_neg]; exact h2.subE hP.1
  have hm0 : 0 < (√(normSq z) + (if neg then -z.re else z.re)) / 2 := by linarith [Real.sqrt_pos.mpr hN]
  have hR : Ev (fun w => (rootBig w neg (P w)).1) (bigPart neg z) := hm.sqrt hm0
  have hR0 : 0 < bigPart neg z := Real.sqrt_pos.mpr hm0
  have hD := hR.addE hR
  have hS := hP.2.divE hD (by linarith)
  constructor
  · filter_upwards [h1.lt_zero hN, hm.lt_zero hm0, hD.lt_zero (by linarith)] with w a1 a2 a3
    unfold rootBranch
    dsimp only
    rw [a3, Bool.and_true]
    unfold rootBig
    dsimp only
    rw [a1, a2]; rfl
  · unfold rootBranch anyRoot
    dsimp only
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hR, hS⟩
    · simp only [↓reduceIte]; exact ⟨hS, hR⟩

/-- For a square root `σ` of `ab` the test of the side has an answer from some precision on. -/
theorem rootSide_isSome {A Q : ℕ → CEncl} {α β σ : ℂ} (hA : EvC A α) (hQ : EvC Q σ) (hsq : σ ^ 2 = α * β) (h0 : α ≠ 0) {side : Option Bool}
    (hside : SideOf α β side) (hgood : side = none → 0 < (agmRoot α β * (starRingEnd ℂ) α).re) :
    ∀ᶠ w in atTop, (rootSide w (A w) (Q w) side).isSome = true := by
  have hX : Ev (fun w => dotE w (Q w) (A w)) (σ * (starRingEnd ℂ) α).re := by
    have := (hQ.1.mulAny hA.1).addE (hQ.2.mulAny hA.2)
    rwa [mul_re, conj_re, conj_im, mul_neg, sub_neg_eq_add]
  have hY : Ev (fun w => crossE w (Q w) (A w)) (σ * (starRingEnd ℂ) α).im := by
    have := (hQ.2.mulAny hA.1).subE (hQ.1.mulAny hA.2)
    rw [mul_im, conj_re, conj_im, mul_neg, neg_add_eq_sub]
    exact this
  have hσ := sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans (agmRoot_sq α β).symm)
  cases side with
  | none =>
    have hx : (σ * (starRingEnd ℂ) α).re ≠ 0 := by
      have := hgood rfl
      rcases hσ with h | h
      · rw [h]; exact this.ne'
      · rw [h, neg_mul, neg_re]; exact (neg_neg_of_pos this).ne
    rcases lt_or_gt_of_ne hx with h | h
    · filter_upwards [hX.zero_lt h] with w hw
      unfold rootSide rootSideIm
      dsimp only
      split_ifs <;> rfl
    · filter_upwards [hX.lt_zero h] with w hw
      unfold rootSide
      dsimp only
      rw [ite_eq_left hw, Option.isSome_some]
  | some e =>
    have hy : (σ * (starRingEnd ℂ) α).im ≠ 0 := by
      have h1 := agmSide_root h0 (hside e rfl)
      have h2 : (agmRoot α β * (starRingEnd ℂ) α).im ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact lt_irrefl _ h1
      rcases hσ with h | h
      · rw [h]; exact h2
      · rw [h, neg_mul, neg_im]; exact neg_ne_zero.mpr h2
    rcases lt_or_gt_of_ne hy with h | h
    · filter_upwards [hY.zero_lt h] with w hw
      unfold rootSide rootSideIm
      dsimp only
      split_ifs <;> rfl
    · filter_upwards [hY.lt_zero h] with w hw
      unfold rootSide rootSideIm
      dsimp only
      split_ifs <;> rfl

theorem EvC.eventually {P : ℕ → CEncl} {z : ℂ} (h : EvC P z) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ w in atTop, IsEnclW (P w).1 z.re δ ∧ IsEnclW (P w).2 z.im δ := (h.1.eventually hδ).and (h.2.eventually hδ)

theorem EvC.of_eventually {P : ℕ → CEncl} {z : ℂ} (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ w in atTop, IsEnclW (P w).1 z.re δ ∧ IsEnclW (P w).2 z.im δ) :
    EvC P z := ⟨Ev.of_eventually fun δ hδ => (h δ hδ).mono fun _ h => h.1, Ev.of_eventually fun δ hδ => (h δ hδ).mono fun _ h => h.2⟩

theorem negE_isEnclW {q : Encl} {x δ : ℝ} (h : IsEnclW q x δ) : IsEnclW (negE q) (-x) δ := by
  obtain ⟨l, u, h1, h2, h3, h4, h5⟩ := h
  exact ⟨-u, -l, toVal_neg_of_coe h2, toVal_neg_of_coe h1, by linarith, by linarith, by linarith⟩

theorem EvC.isC {P : ℕ → CEncl} {z : ℂ} (h : EvC P z) : ∀ᶠ w in atTop, IsC (P w) z := by
  filter_upwards [h.eventually one_pos] with w hw
  exact ⟨isEncl_of_isEnclW hw.1, isEncl_of_isEnclW hw.2⟩

/-- **The right square root converges.** -/
theorem agmRootEncl_ev {A P : ℕ → CEncl} {α β : ℂ} (hA : EvC A α) (hP : EvC P (α * β)) (h0 : α ≠ 0) (h1 : β ≠ 0) {side : Option Bool}
    (hside : SideOf α β side) (hgood : side = none → 0 < (agmRoot α β * (starRingEnd ℂ) α).re) :
    (∀ᶠ w in atTop, (agmRootEncl w (A w) (P w) side).2 = true) ∧ EvC (fun w => (agmRootEncl w (A w) (P w) side).1) (agmRoot α β) := by
  have hz : α * β ≠ 0 := mul_ne_zero h0 h1
  -- for the branch that is taken: valid, tight, and with an answer about the side
  have key : ∀ δ : ℝ, 0 < δ → ∀ᶠ w in atTop, (agmRootEncl w (A w) (P w) side).2 = true ∧
      IsEnclW (agmRootEncl w (A w) (P w) side).1.1 (agmRoot α β).re δ ∧ IsEnclW (agmRootEncl w (A w) (P w) side).1.2 (agmRoot α β).im δ := fun δ hδ => by
    -- one branch
    have br : ∀ neg : Bool, (0 ≤ if neg then -(α * β).re else (α * β).re) → ∀ᶠ w in atTop, (P w).1.1.isNegative = neg →
        (agmRootEncl w (A w) (P w) side).2 = true ∧
        IsEnclW (agmRootEncl w (A w) (P w) side).1.1 (agmRoot α β).re δ ∧ IsEnclW (agmRootEncl w (A w) (P w) side).1.2 (agmRoot α β).im δ := fun neg hn => by
      obtain ⟨b1, b2⟩ := rootBranch_ev hP hz neg hn
      have hpos : 0 < bigPart neg (α * β) := by
        unfold bigPart
        exact Real.sqrt_pos.mpr (by linarith [Real.sqrt_pos.mpr (normSq_pos.mpr hz)])
      have hsq := anyRoot_sq hpos
      filter_upwards [b1, b2.eventually hδ, rootSide_isSome hA b2 hsq h0 hside hgood, hA.isC, b2.isC, eventually_ge_atTop 64]
        with w c1 c2 c3 c4 c5 hW hneg
      have e : rootAny w (P w) = rootBranch w neg (P w) := by rw [rootAny_eq, hneg]
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp c3
      have hs := rootSide_spec hW c4 c5 hsq h0 hside hr
      unfold agmRootEncl
      dsimp only
      rw [e, hr]
      cases r
      · simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
        rw [hs]
        exact ⟨c1, negE_isEnclW c2.1, negE_isEnclW c2.2⟩
      · simp only [↓reduceIte] at hs ⊢
        rw [hs]
        exact ⟨c1, c2.1, c2.2⟩
    rcases lt_trichotomy (α * β).re 0 with h | h | h
    · filter_upwards [br true (by simp only [↓reduceIte]; linarith), hP.1.eventually (half_pos (neg_pos.mpr h))] with w c1 ⟨l, u, d1, d2, d3, d4, d5⟩
      refine c1 ?_
      by_contra hc
      have := (toVal_sign_of_isNegative d1).2 (by simpa using hc)
      linarith
    · filter_upwards [br true (by simp only [↓reduceIte]; linarith), br false (by simp only [Bool.false_eq_true, ↓reduceIte]; linarith)] with w c1 c2
      cases hs : (P w).1.1.isNegative
      · exact c2 hs
      · exact c1 hs
    · filter_upwards [br false (by simp only [Bool.false_eq_true, ↓reduceIte]; linarith), hP.1.eventually (half_pos h)] with w c1 ⟨l, u, d1, d2, d3, d4, d5⟩
      refine c1 ?_
      by_contra hc
      have := (toVal_sign_of_isNegative d1).1 (by simpa using hc)
      linarith
  exact ⟨(key 1 one_pos).mono fun _ h => h.1, EvC.of_eventually fun δ hδ => (key δ hδ).mono fun _ h => h.2⟩

end Azurite.AzBigExpFloat
