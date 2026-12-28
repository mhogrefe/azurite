/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.LambertWLoop
public import Azurite.Theory.Transcendental.WrightOmegaComplex

@[expose] public section

/-!
# The parts of the Wright `ω` function in the upper half-plane: sign tests

For `z = A + βi = (a + bi)/d`, `β > 0`, let `w = ω(z)` and `v = Im w`.  A number `m` is compared with `v` by the sign of
`H(m) = m cos δ/sin δ + ln (m/sin δ) − A`, `δ = β − m` (`omSide`), which needs neither `e^z` nor `ln z`.

One of the three positive numbers `v`, `arg w = β − v` and `π − arg w` may be extremely small: the first one for a very negative `A` and
`β < π`, the second one for a large `A`, the last one for a very negative `A` and `β > π`.  So each of them can be the unknown
(`OmKind`), whose bounds are exact floats; the other numbers are enclosed (`omPack`).
-/

namespace Azurite.AzBigExpFloat

open Filter Topology AzComplexBigExpFloat

/-- `a` and `b` have the values `dA` and `dβ`, with `β > 0`, and `w` is `ω(A + βi)`. -/
structure OmArgs (a b d : AzBigExpFloat) (A β D : ℝ) (w : ℂ) : Prop where
  h0 : 0 < D
  ha : a.toVal = some ((D * A : ℝ) : EReal)
  hb : b.toVal = some ((D * β : ℝ) : EReal)
  hd : d.toVal = some (D : EReal)
  pt : LamPt (Real.exp A * Real.cos β) (Real.exp A * Real.sin β) β w

/-! ### `H` -/

/-- `m cos δ/sin δ`. -/
def omU (q c s : ℕ → Encl) : ℕ → Encl := divEncl (prodEncl q c) s

/-- `ln (m/sin δ)`. -/
def omL (q s : ℕ → Encl) (W : ℕ) : Encl := lnOfEncl (divEncl q s W) W

/-- `d H(m)`. -/
def omH (a d : AzBigExpFloat) (q c s : ℕ → Encl) : ℕ → Encl :=
  linEncl d (-a) one (linEncl one one one (omU q c s) (omL q s)) (fun _ => (one, one))

variable {a b d : AzBigExpFloat} {A β D : ℝ} {w : ℂ} {q c s : ℕ → Encl} {μ δ : ℝ}

theorem omU_const (q c s : ℕ → Encl) (W : ℕ) : omU q c s W = omU (fun _ => q W) (fun _ => c W) (fun _ => s W) W := by
  unfold omU divEncl prodEncl; rfl

theorem omL_const (q s : ℕ → Encl) (W : ℕ) : omL q s W = omL (fun _ => q W) (fun _ => s W) W := by
  have : divEncl q s W = divEncl (fun _ => q W) (fun _ => s W) W := by unfold divEncl; rfl
  unfold omL; rw [this]

theorem linEncl_congr {x y d : AzBigExpFloat} {A A' B B' : ℕ → Encl} {W : ℕ} (h1 : A W = A' W) (h2 : B W = B' W) :
    linEncl x y d A B W = linEncl x y d A' B' W := by unfold linEncl; rw [h1, h2]

theorem omH_const (a d : AzBigExpFloat) (q c s : ℕ → Encl) (W : ℕ) :
    omH a d q c s W = omH a d (fun _ => q W) (fun _ => c W) (fun _ => s W) W := by
  unfold omH
  exact linEncl_congr (linEncl_congr (omU_const q c s W) (omL_const q s W)) rfl

theorem omU_ev (hq : Ev q μ) (hμ : 0 ≤ μ) (hc : Ev c (Real.cos δ)) (hs : Ev s (Real.sin δ)) (h0 : 0 < Real.sin δ) :
    Ev (omU q c s) (μ * Real.cos δ / Real.sin δ) := (hq.prod hμ hc).div hs h0

theorem omU_isEncl {W : ℕ} (hW : 64 ≤ W) (hq : IsEncl (q W) μ) (hμ : 0 ≤ μ) (hc : IsEncl (c W) (Real.cos δ))
    (hs : IsEncl (s W) (Real.sin δ)) (h0 : lt zero (s W).1 = true) : IsEncl (omU q c s W) (μ * Real.cos δ / Real.sin δ) :=
  divEncl_isEncl hW (prodEncl_isEncl hW hq hμ hc) (isEnclPos_of_lt hs h0)

/-- A quotient of enclosures of positive numbers has a positive lower end. -/
theorem divEncl_pos {W : ℕ} (hW : 64 ≤ W) {x y : ℝ} (hq : IsEnclPos (q W) x) (hs : IsEnclPos (s W) y) :
    IsEnclPos (divEncl q s W) (x / y) := by
  have : NeZero W := ⟨by omega⟩
  obtain ⟨l', u', hl', hu', l1', l2'⟩ := divEncl_isEncl hW hq.encloses0.encloses hs
  obtain ⟨m, n, hm, hn, m0, m1, m2⟩ := hq
  obtain ⟨l, u, hl, hu, l0, l1, l2⟩ := hs
  refine ⟨l', u', hl', hu', ?_, l1', l2'⟩
  have hneg : (q W).1.isNegative = false := by
    by_contra hc
    have := (toVal_sign_of_isNegative hm).1 (by simpa using hc)
    linarith
  unfold divEncl at hl'
  dsimp only at hl'
  rw [hneg] at hl'
  simp only [Bool.false_eq_true, ↓reduceIte] at hl'
  have hu0 : 0 < u := by linarith
  obtain ⟨r, hr, r1, r2⟩ := divFloor_abs hm hu hu0.ne' W
  rw [hl', Option.some.injEq, EReal.coe_eq_coe_iff] at hr
  have hpos : 0 < m / u := div_pos m0 hu0
  rw [abs_of_pos hpos, ← hr] at r2
  have := half_pow_le hW
  nlinarith

theorem omL_isEncl {W : ℕ} (hW : 64 ≤ W) (hq : IsEncl (q W) μ) (hq0 : lt zero (q W).1 = true)
    (hs : IsEncl (s W) (Real.sin δ)) (h0 : lt zero (s W).1 = true) : IsEncl (omL q s W) (Real.log (μ / Real.sin δ)) :=
  lnOfEncl_pos (divEncl_pos hW (isEnclPos_of_lt hq hq0) (isEnclPos_of_lt hs h0)) hW

theorem omH_ev (h : OmArgs a b d A β D w) (hq : Ev q μ) (hμ : 0 < μ) (hc : Ev c (Real.cos δ)) (hs : Ev s (Real.sin δ))
    (h0 : 0 < Real.sin δ) : Ev (omH a d q c s) (D * (μ * Real.cos δ / Real.sin δ + Real.log (μ / Real.sin δ) - A)) := by
  have h1 := Ev.lin toVal_one' toVal_one' toVal_one' one_pos (omU_ev hq hμ.le hc hs h0) ((hq.div hs h0).ln (div_pos hμ h0))
  have := Ev.lin h.hd (toVal_neg_of_coe h.ha) toVal_one' one_pos h1 (ECv.exact toVal_one').ev
  have e : D * (μ * Real.cos δ / Real.sin δ + Real.log (μ / Real.sin δ) - A)
      = (D * ((1 * (μ * Real.cos δ / Real.sin δ) + 1 * Real.log (μ / Real.sin δ)) / 1) + -(D * A) * 1) / 1 := by ring
  rw [e]
  exact this

theorem omH_isEncl (h : OmArgs a b d A β D w) {W : ℕ} (hW : 64 ≤ W) (hq : IsEncl (q W) μ) (hq0 : lt zero (q W).1 = true)
    (hc : IsEncl (c W) (Real.cos δ)) (hs : IsEncl (s W) (Real.sin δ)) (h0 : lt zero (s W).1 = true) :
    IsEncl (omH a d q c s W) (D * (μ * Real.cos δ / Real.sin δ + Real.log (μ / Real.sin δ) - A)) := by
  have hμ : 0 ≤ μ := by obtain ⟨l, u, -, -, l0, l1, -⟩ := isEnclPos_of_lt hq hq0; linarith
  have h1 := linEncl_isEncl (A := omU q c s) (B := omL q s) toVal_one' toVal_one' toVal_one' one_pos hW (omU_isEncl hW hq hμ hc hs h0)
    (omL_isEncl hW hq hq0 hs h0)
  have := linEncl_isEncl (B := fun _ => (one, one)) h.hd (toVal_neg_of_coe h.ha) toVal_one' one_pos hW h1 (ptEncl_spec toVal_one')
  unfold omH
  convert this using 1
  ring

/-! ### The side of a number -/

/-- Is `m < v`, for a number `m` with the enclosures `q` of `m > 0`, `E` of `δ = β − m`, `c` of `cos δ` and `s` of `sin δ`? -/
def omSide (a d : AzBigExpFloat) (q E c s : Encl) (W : ℕ) : Option Bool :=
  if !lt zero q.1 then none
  else if le E.2 zero then some false
  else if le (lamNat 4) E.1 then some true
  else if lt E.1 (-lamNat 3) || lt (lamNat 6) E.2 then none
  else if lt zero s.1 then
    let H := omH a d (fun _ => q) (fun _ => c) (fun _ => s) W
    if lt H.2 zero then some true else if lt zero H.1 then some false else none
  else if lt s.2 zero then
    if lt zero E.1 then some true else if lt E.2 (lamNat 3) then some false else none
  else none

/-- **The answers are right.** -/
theorem omSide_spec (h : OmArgs a b d A β D w) {q E c s : Encl} (hq : IsEncl q μ) (hE : IsEncl E (β - μ))
    (hc : IsEncl c (Real.cos (β - μ))) (hs : IsEncl s (Real.sin (β - μ))) {W : ℕ} (hW : 64 ≤ W) {r : Bool}
    (hr : omSide a d q E c s W = some r) : if r then μ < w.im else w.im < μ := by
  have hz := toVal_zero_coe
  obtain ⟨m1, m2⟩ := h.pt.im_mem
  have hp3 := Real.pi_gt_three
  have hp4 := Real.pi_lt_four
  obtain ⟨lo, hi, hlo, hhi, l1, l2⟩ := hE
  have hs' := hs
  obtain ⟨sl, su, hsl, hsu, s1, s2⟩ := hs
  unfold omSide at hr
  dsimp only at hr
  split_ifs at hr with c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  · obtain rfl := Option.some.inj hr
    have := (le_eq_true_iff hhi hz).mp c1
    simp only [Bool.false_eq_true, ↓reduceIte]; linarith
  · obtain rfl := Option.some.inj hr
    have := (le_eq_true_iff (toVal_lamNat 4) hlo).mp c2
    norm_num at this
    simp only [↓reduceIte]; linarith
  all_goals
    rw [Bool.or_eq_true, not_or, lt_eq_true_iff hlo (toVal_neg_of_coe (toVal_lamNat 3)), lt_eq_true_iff (toVal_lamNat 6) hhi] at c3
    obtain ⟨c31, c32⟩ := c3
    push Not at c31 c32
    norm_num at c31 c32
    have hq0 : lt zero q.1 = true := by simpa using c0
    have hμ : 0 < μ := by obtain ⟨l, u, -, -, l0, l1, -⟩ := isEnclPos_of_lt hq hq0; linarith
    obtain rfl := Option.some.inj hr
  · have hsin : 0 < Real.sin (β - μ) := ((lt_eq_true_iff hz hsl).mp c4).trans_le s1
    obtain ⟨l, u, hl, hu, k1, k2⟩ := omH_isEncl h hW (q := fun _ => q) (c := fun _ => c) (s := fun _ => s) hq hq0 hc hs' c4
    have hneg := (lt_eq_true_iff hu hz).mp c5
    simp only [↓reduceIte]
    refine h.pt.lt_of_neg hμ ?_ ?_ ?_
    · by_contra hc
      exact absurd hsin (not_lt.mpr (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp hc) (by linarith)))
    · by_contra hc
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := β - μ - Real.pi) (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at this
      linarith
    · rw [lamH_exp hμ hsin]
      by_contra hc
      have := mul_nonneg h.h0.le (not_lt.mp hc)
      linarith
  · have hsin : 0 < Real.sin (β - μ) := ((lt_eq_true_iff hz hsl).mp c4).trans_le s1
    obtain ⟨l, u, hl, hu, k1, k2⟩ := omH_isEncl h hW (q := fun _ => q) (c := fun _ => c) (s := fun _ => s) hq hq0 hc hs' c4
    have hpos := (lt_eq_true_iff hz hl).mp c6
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine h.pt.gt_of_pos hμ ?_ ?_ ?_
    · by_contra hc
      exact absurd hsin (not_lt.mpr (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp hc) (by linarith)))
    · by_contra hc
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := β - μ - Real.pi) (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at this
      linarith
    · rw [lamH_exp hμ hsin]
      exact pos_of_mul_pos_right (hpos.trans_le k1) h.h0.le
  · have hneg := (lt_eq_true_iff hsu hz).mp c7
    have hlo0 := (lt_eq_true_iff hz hlo).mp c8
    simp only [↓reduceIte]
    by_contra hc
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := β - μ) (by linarith) (by linarith)
    linarith
  · have hneg := (lt_eq_true_iff hsu hz).mp c7
    have hhi3 := (lt_eq_true_iff hhi (toVal_lamNat 3)).mp c9
    norm_num at hhi3
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_contra hc
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := β - μ) (by linarith) (by linarith)
    linarith

/-- **Converging enclosures decide every number** `0 < m < β` other than `v`, if `sin (β − m) ≠ 0`. -/
theorem omSide_isSome (h : OmArgs a b d A β D w) {q E c s : ℕ → Encl} (hq : Ev q μ) (hE : Ev E (β - μ))
    (hc : Ev c (Real.cos (β - μ))) (hs : Ev s (Real.sin (β - μ))) (hμ : 0 < μ) (hμβ : μ < β) (hne : μ ≠ w.im)
    (hS0 : Real.sin (β - μ) ≠ 0) : ∀ᶠ W in atTop, (omSide a d (q W) (E W) (c W) (s W) W).isSome = true := by
  have hz := toVal_zero_coe
  have hp3 := Real.pi_gt_three
  have hp4 := Real.pi_lt_four
  have g1 : 0 < β - μ := by linarith
  have hdp : β - μ ≠ Real.pi := fun h0 => hS0 (by rw [h0, Real.sin_pi])
  have kq : ∀ {W : ℕ}, IsEnclW (q W) μ (μ / 2) → ¬(!lt zero (q W).1) = true := fun {W} hq' => by
    obtain ⟨l, u, hl, hu, a1, a2, a3⟩ := hq'
    rw [(lt_eq_true_iff hz hl).mpr (by linarith)]; decide
  by_cases g3 : 4 < β - μ
  · filter_upwards [hE.eventually (show 0 < β - μ - 4 by linarith), hq.eventually (half_pos hμ)] with W hW hq'
    obtain ⟨lo, hi, hlo, hhi, l1, l2, l3⟩ := hW
    have k1 : ¬le (E W).2 zero = true := fun hc => by have := (le_eq_true_iff hhi hz).mp hc; linarith
    unfold omSide
    rw [ite_eq_right (kq hq'), ite_eq_right k1, ite_eq_left ((le_eq_true_iff (toVal_lamNat 4) hlo).mpr (by norm_num; linarith)),
      Option.isSome_some]
  have hguard : ∀ {W : ℕ}, IsEnclW (E W) (β - μ) 1 → ¬(lt (E W).1 (-lamNat 3) || lt (lamNat 6) (E W).2) = true := fun {W} hW => by
    obtain ⟨lo, hi, hlo, hhi, l1, l2, l3⟩ := hW
    rw [Bool.or_eq_true, not_or, lt_eq_true_iff hlo (toVal_neg_of_coe (toVal_lamNat 3)), lt_eq_true_iff (toVal_lamNat 6) hhi]
    constructor <;> norm_num <;> linarith
  rcases lt_or_gt_of_ne hdp with g2 | g2
  · have hsp : 0 < Real.sin (β - μ) := Real.sin_pos_of_pos_of_lt_pi g1 g2
    have hHev := omH_ev h hq hμ hc hs hsp
    have hH0 := h.pt.lamH_ne_zero hμ g1 g2 hne
    rw [lamH_exp hμ hsp] at hH0
    have hH1 := mul_ne_zero h.h0.ne' hH0
    filter_upwards [hE.eventually one_pos, hq.eventually (half_pos hμ), hs.eventually (half_pos hsp), hHev.eventually (half_pos (abs_pos.mpr hH1))]
      with W hW hq' a1 a2
    obtain ⟨sl, su, hsl, hsu, s1, s2, s3⟩ := a1
    obtain ⟨tl, tu, htl, htu, t1, t2, t3⟩ := a2
    rw [omH_const] at htl htu
    have k1 : lt zero (s W).1 = true := (lt_eq_true_iff hz hsl).mpr (by linarith)
    have k2 : lt (omH a d (fun _ => q W) (fun _ => c W) (fun _ => s W) W).2 zero = true ∨
        lt zero (omH a d (fun _ => q W) (fun _ => c W) (fun _ => s W) W).1 = true := by
      rcases lt_or_gt_of_ne hH1 with g | g
      · rw [abs_of_neg g] at t3
        exact Or.inl ((lt_eq_true_iff htu hz).mpr (by linarith))
      · rw [abs_of_pos g] at t3
        exact Or.inr ((lt_eq_true_iff hz htl).mpr (by linarith))
    unfold omSide
    dsimp only
    rw [ite_eq_right (kq hq'), ite_eq_right (hguard hW), ite_eq_left k1]
    split_ifs with c1 c2 c5 c6
    · rw [Option.isSome_some]
    · rw [Option.isSome_some]
    · rw [Option.isSome_some]
    · rw [Option.isSome_some]
    · exact absurd k2 (not_or.mpr ⟨c5, c6⟩)
  · have hsn : Real.sin (β - μ) < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (x := β - μ - Real.pi) (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at this
      linarith
    filter_upwards [hE.eventually one_pos, hq.eventually (half_pos hμ), hs.eventually (half_pos (neg_pos.mpr hsn))] with W hW hq' a1
    have hg := hguard hW
    obtain ⟨lo, hi, hlo, hhi, l1, l2, l3⟩ := hW
    obtain ⟨sl, su, hsl, hsu, s1, s2, s3⟩ := a1
    have k1 : ¬lt zero (s W).1 = true := fun hc => by have := (lt_eq_true_iff hz hsl).mp hc; linarith
    have k2 : lt (s W).2 zero = true := (lt_eq_true_iff hsu hz).mpr (by linarith)
    have k3 : lt zero (E W).1 = true := (lt_eq_true_iff hz hlo).mpr (by linarith)
    unfold omSide
    dsimp only
    rw [ite_eq_right (kq hq'), ite_eq_right hg, ite_eq_right k1, ite_eq_left k2, ite_eq_left k3]
    split_ifs <;> rw [Option.isSome_some]

/-! ### The three unknowns -/

/-- The unknown: `v = Im w`, `arg w`, or `π − arg w`. -/
inductive OmKind | im | arg | coarg
  deriving DecidableEq, Inhabited

/-- The number `m = Im w` for the value `τ` of the unknown. -/
noncomputable def OmKind.val (k : OmKind) (β τ : ℝ) : ℝ :=
  match k with
  | .im => τ
  | .arg => β - τ
  | .coarg => β - Real.pi + τ

/-- Enclosures of the cosine and the sine of a number in `g`, whose lower end is a normal float. -/
def trigWiden (g : Encl) (W : ℕ) : Encl × Encl :=
  let e := Encl.exact (subPrecRound g.2 g.1 W .Ceiling).1
  (Encl.widen W (cosBracket g.1 (expOf g.1) W) e, Encl.widen W (sinEncl g.1 W) e)

theorem trigWiden_spec {g : Encl} {x : ℝ} (hg : IsEncl g x) (hn : g.1.isNormal = true) {W : ℕ} (hW : 64 ≤ W) :
    IsEncl (trigWiden g W).1 (Real.cos x) ∧ IsEncl (trigWiden g W).2 (Real.sin x) := by
  have : NeZero W := ⟨by omega⟩
  obtain ⟨l, u, hl, hu, l1, l2⟩ := hg
  obtain ⟨e, he, e1, -⟩ := subCeiling_abs hu hl W
  have hE : IsEncl0 (Encl.exact (subPrecRound g.2 g.1 W .Ceiling).1) e := ⟨e, e, he, he, by linarith, le_rfl, le_rfl⟩
  have hd : |x - l| ≤ e := by rw [abs_of_nonneg (by linarith)]; linarith
  have tc := isEncl_of_eCv (cosEncl_eCv hn) hW
  have ts := isEncl_of_eCv (sinEncl_eCv hn) hW
  rw [fval_of_toVal_coe hl] at tc ts
  exact ⟨tc.widen hE ((Real.abs_cos_sub_cos_le _ _).trans hd), ts.widen hE ((Real.abs_sin_sub_sin_le _ _).trans hd)⟩

/-- `β − x`, for an enclosure of `x`. -/
def omSub (b d : AzBigExpFloat) (t : ℕ → Encl) : ℕ → Encl := linEncl b (-d) d (fun _ => (one, one)) t

theorem omSub_isEncl (h : OmArgs a b d A β D w) {t : ℕ → Encl} {W : ℕ} (hW : 64 ≤ W) {τ : ℝ} (ht : IsEncl (t W) τ) :
    IsEncl (omSub b d t W) (β - τ) := by
  have h0 := h.h0
  have := linEncl_isEncl (A := fun _ => (one, one)) h.hb (toVal_neg_of_coe h.hd) h.hd h0 hW (ptEncl_spec toVal_one') ht
  unfold omSub
  convert this using 1
  field_simp
  ring

theorem omSub_eCv (h : OmArgs a b d A β D w) {t : ℕ → Encl} {τ : ℝ} (ht : ECv t τ) : ECv (omSub b d t) (β - τ) := by
  have h0 := h.h0
  have := ECv.lin h.hb (toVal_neg_of_coe h.hd) h.hd h0 (ECv.exact toVal_one') ht
  unfold omSub
  convert this using 1
  field_simp
  ring

/-- The enclosures of `m`, `β − m` and the cosine and the sine of `β − m`. -/
structure OmPack where
  q : Encl
  E : Encl
  c : Encl
  s : Encl

/-- All the enclosures for an unknown in `t`; `none` if the lower end of the angle is `0`. -/
def omPack (b d : AzBigExpFloat) (k : OmKind) (t : Encl) (W : ℕ) : Option OmPack :=
  match k with
  | .im =>
    let E := omSub b d (fun _ => t) W
    if E.1.isNormal then let r := trigWiden E W; some ⟨t, E, r.1, r.2⟩ else none
  | .arg => if t.1.isNormal then let r := trigWiden t W; some ⟨omSub b d (fun _ => t) W, t, r.1, r.2⟩ else none
  | .coarg =>
    if t.1.isNormal then
      let r := trigWiden t W
      let E := linEncl one (-one) one (fun _ => piBracket W) (fun _ => t) W
      some ⟨omSub b d (fun _ => E) W, E, (-r.1.2, -r.1.1), r.2⟩
    else none

theorem omPack_spec (h : OmArgs a b d A β D w) (k : OmKind) {t : Encl} {τ : ℝ} (ht : IsEncl t τ) {W : ℕ} (hW : 64 ≤ W) {P : OmPack}
    (hP : omPack b d k t W = some P) : IsEncl P.q (k.val β τ) ∧ IsEncl P.E (β - k.val β τ) ∧ IsEncl P.c (Real.cos (β - k.val β τ)) ∧
      IsEncl P.s (Real.sin (β - k.val β τ)) := by
  cases k with
  | im =>
    unfold omPack at hP
    dsimp only at hP
    split_ifs at hP with hn
    obtain rfl := Option.some.inj hP
    have hE := omSub_isEncl h (t := fun _ => t) hW ht
    exact ⟨ht, hE, trigWiden_spec hE hn hW⟩
  | arg =>
    unfold omPack at hP
    dsimp only at hP
    split_ifs at hP with hn
    obtain rfl := Option.some.inj hP
    have e : β - OmKind.val .arg β τ = τ := by unfold OmKind.val; ring
    rw [e]
    exact ⟨omSub_isEncl h (t := fun _ => t) hW ht, ht, trigWiden_spec ht hn hW⟩
  | coarg =>
    unfold omPack at hP
    dsimp only at hP
    split_ifs at hP with hn
    obtain rfl := Option.some.inj hP
    have e : β - OmKind.val .coarg β τ = Real.pi - τ := by unfold OmKind.val; ring
    have hE : IsEncl (linEncl one (-one) one (fun _ => piBracket W) (fun _ => t) W) (Real.pi - τ) := by
      have := linEncl_isEncl (A := fun _ => piBracket W) (B := fun _ => t) toVal_one' (toVal_neg_of_coe toVal_one') toVal_one' one_pos hW
        (isEncl_of_eCv piBracket_eCv hW) ht
      convert this using 1
      ring
    obtain ⟨t1, t2⟩ := trigWiden_spec ht hn hW
    rw [e, Real.cos_pi_sub, Real.sin_pi_sub]
    refine ⟨?_, hE, isEncl_neg t1, t2⟩
    have := omSub_isEncl h (t := fun _ => linEncl one (-one) one (fun _ => piBracket W) (fun _ => t) W) hW hE
    rwa [show β - (Real.pi - τ) = OmKind.val .coarg β τ by unfold OmKind.val; ring] at this

/-- The test of the value `t` of the unknown. -/
def omTest (a b d : AzBigExpFloat) (k : OmKind) (t : AzBigExpFloat) (W : ℕ) : Option Bool :=
  (omPack b d k (t, t) W).bind fun P => omSide a d P.q P.E P.c P.s W

theorem omTest_spec (h : OmArgs a b d A β D w) (k : OmKind) {t : AzBigExpFloat} {τ : ℝ} (ht : t.toVal = some (τ : EReal)) {W : ℕ}
    (hW : 64 ≤ W) {r : Bool} (hr : omTest a b d k t W = some r) : if r then k.val β τ < w.im else w.im < k.val β τ := by
  obtain ⟨P, hP, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨p1, p2, p3, p4⟩ := omPack_spec h k (ptEncl_spec ht) hW hP
  exact omSide_spec h p1 p2 p3 p4 hW hr

end Azurite.AzBigExpFloat
