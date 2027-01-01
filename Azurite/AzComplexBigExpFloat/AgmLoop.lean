/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.AgmRoot

@[expose] public section

/-!
# The enclosures of the complex AGM

`AGM(a, b) = a₁ + (AGM(a, b) − a₁)`, where `a₁ = (a + b)/2` is known exactly, and the difference is enclosed: with `dₙ = aₙ − bₙ` it is
`−(d₁ + ⋯ + dₙ₋₁)/2 + (AGM(a, b) − aₙ)`, where the last term is at most `|dₙ|`, and `dₙ₊₁ = dₙ²/(4 (aₙ₊₁ + bₙ₊₁))` is computed without
cancellation from the exact `a − b` (`agmNext`).  So a part is accurate also if `a` and `b` are extremely close to each other or to the real axis.

`agmLoop` iterates and keeps the intersection of the enclosures, until `|dₙ|` is negligible.  `agmLoop_sound`: the results are right.
`agmLoop_width`: they converge.  `agmEncl` starts the iteration (`agmEncl_spec`, `agmEncl_ev`).
-/

namespace Azurite.AzBigExpFloat

open Filter Topology Complex

/-- Enclosures of `aₙ`, `bₙ`, `aₙ − bₙ` and `aₙ − a₁`. -/
structure AgmState where
  a : CEncl
  b : CEncl
  d : CEncl
  s : CEncl

/-- The step from `n` to `n + 1`; the flag tells whether the result is valid. -/
def agmNext (w : ℕ) (t : AgmState) : AgmState × Bool :=
  let r := agmRootEncl w t.a (mulC w t.a t.b) none
  let a := halfC (addC w t.a t.b)
  let m := addC w a r.1
  (⟨a, r.1, divC w (halfC (halfC (mulC w t.d t.d))) m, subC w t.s (halfC t.d)⟩, r.2 && lt zero (normE w m).1)

/-- The state encloses the numbers for `n`. -/
def IsAgm (a b : ℂ) (n : ℕ) (t : AgmState) : Prop :=
  IsC t.a (cagmSeq a b n).1 ∧ IsC t.b (cagmSeq a b n).2 ∧ IsC t.d ((cagmSeq a b n).1 - (cagmSeq a b n).2) ∧
    IsC t.s ((cagmSeq a b n).1 - (cagmSeq a b 1).1)

def EvAgm (a b : ℂ) (n : ℕ) (t : ℕ → AgmState) : Prop :=
  EvC (fun w => (t w).a) (cagmSeq a b n).1 ∧ EvC (fun w => (t w).b) (cagmSeq a b n).2 ∧
    EvC (fun w => (t w).d) ((cagmSeq a b n).1 - (cagmSeq a b n).2) ∧ EvC (fun w => (t w).s) ((cagmSeq a b n).1 - (cagmSeq a b 1).1)

variable {a b : ℂ} {n : ℕ}

theorem agm_identities (hg : AgmGood (cagmSeq a b n).1 (cagmSeq a b n).2) :
    (cagmSeq a b (n + 1)).1 - (cagmSeq a b (n + 1)).2
        = ((cagmSeq a b n).1 - (cagmSeq a b n).2) * ((cagmSeq a b n).1 - (cagmSeq a b n).2) / 2 / 2
          / ((cagmSeq a b (n + 1)).1 + (cagmSeq a b (n + 1)).2) ∧
      (cagmSeq a b (n + 1)).1 - (cagmSeq a b 1).1
        = (cagmSeq a b n).1 - (cagmSeq a b 1).1 - ((cagmSeq a b n).1 - (cagmSeq a b n).2) / 2 := by
  constructor
  · have := agm_diff (agmGood_step hg.1 hg.2.1 hg.add_ne)
    show ((cagmSeq a b n).1 + (cagmSeq a b n).2) / 2 - agmRoot (cagmSeq a b n).1 (cagmSeq a b n).2 = _
    rw [this]
    congr 1
    ring
  · show ((cagmSeq a b n).1 + (cagmSeq a b n).2) / 2 - (cagmSeq a b 1).1 = _
    ring

theorem agmNext_spec {W : ℕ} (hW : 64 ≤ W) (hg : AgmGood (cagmSeq a b n).1 (cagmSeq a b n).2) {t : AgmState} (ht : IsAgm a b n t)
    (h : (agmNext W t).2 = true) : IsAgm a b (n + 1) (agmNext W t).1 := by
  obtain ⟨h1, h2, h3, h4⟩ := ht
  unfold agmNext at h ⊢
  dsimp only at h ⊢
  rw [Bool.and_eq_true] at h
  have hr := agmRootEncl_spec hW h1 (mulC_isC hW h1 h2) hg.1 (fun _ h => by simp at h) h.1
  have ha : IsC (halfC (addC W t.a t.b)) (cagmSeq a b (n + 1)).1 := halfC_isC (addC_isC hW h1 h2)
  obtain ⟨e1, e2⟩ := agm_identities hg
  refine ⟨ha, hr, ?_, ?_⟩
  · dsimp only
    rw [e1]
    exact divC_isC hW (halfC_isC (halfC_isC (mulC_isC hW h3 h3))) (addC_isC hW ha hr) h.2
  · dsimp only
    rw [e2]
    exact subC_isC hW h4 (halfC_isC h3)

theorem agmNext_ev (hg : AgmGood (cagmSeq a b n).1 (cagmSeq a b n).2) {t : ℕ → AgmState} (ht : EvAgm a b n t) :
    (∀ᶠ w in atTop, (agmNext w (t w)).2 = true) ∧ EvAgm a b (n + 1) (fun w => (agmNext w (t w)).1) := by
  obtain ⟨h1, h2, h3, h4⟩ := ht
  obtain ⟨r1, r2⟩ := agmRootEncl_ev h1 (h1.mulC h2) hg.1 hg.2.1 (side := none) (fun _ h => by simp at h)
    (fun _ => agmRoot_re_pos hg.1 hg.2.1 hg.offCut)
  have ha : EvC (fun w => halfC (addC w (t w).a (t w).b)) (cagmSeq a b (n + 1)).1 := (h1.addC h2).halfC
  have hg' : AgmGood (cagmSeq a b (n + 1)).1 (cagmSeq a b (n + 1)).2 := agmGood_step hg.1 hg.2.1 hg.add_ne
  have hm := ha.addC r2
  obtain ⟨e1, e2⟩ := agm_identities hg
  refine ⟨?_, ha, r2, ?_, ?_⟩
  · filter_upwards [r1, hm.normE.lt_zero (normSq_pos.mpr hg'.add_ne)] with w c1 c2
    unfold agmNext
    dsimp only
    rw [c1, c2]; rfl
  · rw [e1]
    exact (h3.mulC h3).halfC.halfC.divC hm hg'.add_ne
  · rw [e2]
    exact h4.subC h3.halfC

/-! ### The iteration -/

/-- The real or the imaginary part. -/
def CEncl.part (im : Bool) (q : CEncl) : Encl := if im then q.2 else q.1

/-- The real or the imaginary part. -/
noncomputable def partC (im : Bool) (z : ℂ) : ℝ := if im then z.im else z.re

/-- An upper bound for `|z|`. -/
def radE (w : ℕ) (q : CEncl) : AzBigExpFloat := (addPrecRound (enclAbs q.1).2 (enclAbs q.2).2 w .Ceiling).1

/-- The intersection of two enclosures. -/
def interE (p q : Encl) : Encl := (maxOf p.1 q.1, minOf p.2 q.2)

/-- The enclosure of a part of `AGM(a, b) − a₁` from the state for `n`. -/
def agmCand (im : Bool) (w : ℕ) (t : AgmState) : Encl := Encl.widen w (CEncl.part im t.s) (Encl.exact (radE w t.d))

/-- Is the remaining error negligible? -/
def agmStop (im : Bool) (w : ℕ) (t : AgmState) : Bool :=
  let r := radE w t.d
  r.isZero || le (r <<< AzInt.ofInt w) (enclAbs (CEncl.part im t.s)).1

/-- At most `k` more steps, with the best enclosure so far. -/
def agmLoop (im : Bool) (w : ℕ) : ℕ → AgmState → Encl → Encl
  | 0, _, best => best
  | k + 1, t, best =>
    let best' := interE best (agmCand im w t)
    if agmStop im w t then best'
    else
      let r := agmNext w t
      if r.2 then agmLoop im w k r.1 best' else best'

theorem part_isEncl {q : CEncl} {z : ℂ} (h : IsC q z) (im : Bool) : IsEncl (CEncl.part im q) (partC im z) := by
  cases im
  · exact h.1
  · exact h.2

theorem partC_sub (im : Bool) (z z' : ℂ) : partC im (z - z') = partC im z - partC im z' := by cases im <;> rfl

theorem abs_partC_le (im : Bool) (z : ℂ) : |partC im z| ≤ ‖z‖ := by
  cases im
  · exact abs_re_le_norm z
  · exact abs_im_le_norm z

theorem radE_spec {W : ℕ} (hW : 64 ≤ W) {q : CEncl} {z : ℂ} (h : IsC q z) : ∃ r : ℝ, (radE W q).toVal = some (r : EReal) ∧ ‖z‖ ≤ r := by
  have : NeZero W := ⟨by omega⟩
  obtain ⟨δ, h1⟩ := isEnclW_of_isEncl h.1
  obtain ⟨ε, h2⟩ := isEnclW_of_isEncl h.2
  obtain ⟨l, u, -, hu, -, -, b1, -⟩ := enclAbs_spec h1
  obtain ⟨l', u', -, hu', -, -, b2, -⟩ := enclAbs_spec h2
  obtain ⟨r, hr, r1, -⟩ := addCeiling_abs hu hu' W
  exact ⟨r, hr, (norm_le_abs_re_add_abs_im z).trans (by linarith)⟩

/-- For tight enclosures the bound is not much larger than `|z|`. -/
theorem radE_le {W : ℕ} (hW : 64 ≤ W) {q : CEncl} {z : ℂ} {δ : ℝ} (h1 : IsEnclW q.1 z.re δ) (h2 : IsEnclW q.2 z.im δ) :
    ∃ r : ℝ, (radE W q).toVal = some (r : EReal) ∧ ‖z‖ ≤ r ∧ r ≤ 2 * (2 * ‖z‖ + 2 * δ) := by
  have : NeZero W := ⟨by omega⟩
  obtain ⟨l, u, hl, hu, l0, a1, b1, c1⟩ := enclAbs_spec h1
  obtain ⟨l', u', hl', hu', l0', a2, b2, c2⟩ := enclAbs_spec h2
  obtain ⟨r, hr, r1, r2⟩ := addCeiling_abs hu hu' W
  have h3 := abs_re_le_norm z
  have h4 := abs_im_le_norm z
  have hp := half_pow_le hW
  have h5 : 0 ≤ u + u' := by linarith
  rw [abs_of_nonneg h5] at r2
  refine ⟨r, hr, (norm_le_abs_re_add_abs_im z).trans (by linarith), ?_⟩
  have h6 : 2 * (u + u') * (1 / 2 : ℝ) ^ W ≤ u + u' := by nlinarith
  linarith

theorem agmCand_isEncl {W : ℕ} (hW : 64 ≤ W) {t : AgmState} (ht : IsAgm a b n t) (im : Bool) :
    IsEncl (agmCand im W t) (partC im (cagm a b - (cagmSeq a b 1).1)) := by
  have : NeZero W := ⟨by omega⟩
  obtain ⟨-, -, h3, h4⟩ := ht
  obtain ⟨r, hr, h5⟩ := radE_spec hW h3
  have h6 := norm_cagm_sub_le a b n
  refine (part_isEncl h4 im).widen (y := r) ⟨r, r, hr, hr, (norm_nonneg _).trans h5, le_rfl, le_rfl⟩ ?_
  rw [← partC_sub]
  refine (abs_partC_le im _).trans ?_
  rw [show cagm a b - (cagmSeq a b 1).1 - ((cagmSeq a b n).1 - (cagmSeq a b 1).1) = cagm a b - (cagmSeq a b n).1 by ring]
  exact h6.trans h5

theorem interE_isEncl {p q : Encl} {x : ℝ} (hp : IsEncl p x) (hq : IsEncl q x) : IsEncl (interE p q) x ∧
    (∀ δ, IsEnclW p x δ → IsEnclW (interE p q) x δ) ∧ ∀ δ, IsEnclW q x δ → IsEnclW (interE p q) x δ := by
  obtain ⟨l, u, h1, h2, h3, h4⟩ := hp
  obtain ⟨l', u', k1, k2, k3, k4⟩ := hq
  have e1 := toVal_maxOf h1 k1
  have e2 := toVal_minOf h2 k2
  refine ⟨⟨_, _, e1, e2, max_le h3 k3, le_min h4 k4⟩, fun δ hδ => ?_, fun δ hδ => ?_⟩
  · obtain ⟨m, v, m1, m2, -, -, m5⟩ := hδ
    rw [h1, Option.some.injEq, EReal.coe_eq_coe_iff] at m1
    rw [h2, Option.some.injEq, EReal.coe_eq_coe_iff] at m2
    exact ⟨_, _, e1, e2, max_le h3 k3, le_min h4 k4, by linarith [le_max_left l l', min_le_left u u']⟩
  · obtain ⟨m, v, m1, m2, -, -, m5⟩ := hδ
    rw [k1, Option.some.injEq, EReal.coe_eq_coe_iff] at m1
    rw [k2, Option.some.injEq, EReal.coe_eq_coe_iff] at m2
    exact ⟨_, _, e1, e2, max_le h3 k3, le_min h4 k4, by linarith [le_max_right l l', min_le_right u u']⟩

/-- All iterates from `n` on are good. -/
def GoodFrom (a b : ℂ) (n : ℕ) : Prop := ∀ m, n ≤ m → AgmGood (cagmSeq a b m).1 (cagmSeq a b m).2

/-- **The enclosures are right**, and they are at least as narrow as the first one. -/
theorem agmLoop_sound {W : ℕ} (hW : 64 ≤ W) (im : Bool) (k : ℕ) : ∀ {n : ℕ} {t : AgmState} {best : Encl}, GoodFrom a b n → IsAgm a b n t →
    IsEncl best (partC im (cagm a b - (cagmSeq a b 1).1)) → IsEncl (agmLoop im W k t best) (partC im (cagm a b - (cagmSeq a b 1).1)) ∧
      ∀ δ, IsEnclW best (partC im (cagm a b - (cagmSeq a b 1).1)) δ →
        IsEnclW (agmLoop im W k t best) (partC im (cagm a b - (cagmSeq a b 1).1)) δ := by
  induction k with
  | zero => intro n t best _ _ hb; exact ⟨hb, fun δ h => h⟩
  | succ k ih =>
    intro n t best hg ht hb
    obtain ⟨i1, i2, -⟩ := interE_isEncl hb (agmCand_isEncl hW ht im)
    unfold agmLoop
    dsimp only
    split_ifs with h1 h2
    · exact ⟨i1, i2⟩
    · obtain ⟨j1, j2⟩ := ih (fun m hm => hg m (by omega)) (agmNext_spec hW (hg n le_rfl) ht h2) i1
      exact ⟨j1, fun δ h => j2 δ (i2 δ h)⟩
    · exact ⟨i1, i2⟩

theorem EvAgm.isAgm {t : ℕ → AgmState} (h : EvAgm a b n t) : ∀ᶠ w in atTop, IsAgm a b n (t w) := by
  filter_upwards [h.1.isC, h.2.1.isC, h.2.2.1.isC, h.2.2.2.isC] with w h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

theorem part_ev {P : ℕ → CEncl} {z : ℂ} (h : EvC P z) (im : Bool) : Ev (fun w => CEncl.part im (P w)) (partC im z) := by
  cases im
  · exact h.1
  · exact h.2

/-- The width of a candidate from the bound of the radius. -/
theorem agmCand_width {t : ℕ → AgmState} (ht : EvAgm a b n t) (im : Bool) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ w in atTop, ∀ r : ℝ, (radE w (t w).d).toVal = some (r : EReal) → r ≤ δ / 8 →
      IsEnclW (agmCand im w (t w)) (partC im (cagm a b - (cagmSeq a b 1).1)) δ := by
  set σ := partC im ((cagmSeq a b n).1 - (cagmSeq a b 1).1) with hσ
  have hS := part_ev ht.2.2.2 im
  have t1 : Tendsto (fun w : ℕ => 4 * (|σ| + 2 * δ) * (1 / 2 : ℝ) ^ w) atTop (𝓝 0) := by
    simpa using tendsto_half_pow.const_mul (4 * (|σ| + 2 * δ))
  filter_upwards [hS.eventually (show 0 < δ / 8 by linarith), ht.isAgm, eventually_ge_atTop 64,
    t1.eventually (gt_mem_nhds (show 0 < δ / 4 by linarith))] with w ⟨l, u, h1, h2, h3, h4, h5⟩ hA hw h6 r hr hr2
  have : NeZero w := ⟨by omega⟩
  obtain ⟨lo, hi, k1, k2, k3, k4⟩ := agmCand_isEncl hw hA im
  refine ⟨lo, hi, k1, k2, k3, k4, ?_⟩
  obtain ⟨r', hr', hr0⟩ := radE_spec hw hA.2.2.1
  rw [hr, Option.some.injEq, EReal.coe_eq_coe_iff] at hr'
  subst hr'
  have r0 : 0 ≤ r := (norm_nonneg _).trans hr0
  obtain ⟨p, hp, -, p2⟩ := subFloor_abs h1 hr w
  obtain ⟨q, hq, -, q2⟩ := addCeiling_abs h2 hr w
  have e1 : lo = p := by
    have : (agmCand im w (t w)).1.toVal = some (p : EReal) := hp
    rw [k1, Option.some.injEq, EReal.coe_eq_coe_iff] at this; exact this
  have e2 : hi = q := by
    have : (agmCand im w (t w)).2.toVal = some (q : EReal) := hq
    rw [k2, Option.some.injEq, EReal.coe_eq_coe_iff] at this; exact this
  have b1 : |l - r| ≤ |σ| + 2 * δ := by
    have h7 := abs_le.mp (le_refl |σ|)
    rw [abs_le]; constructor <;> linarith
  have b2 : |u + r| ≤ |σ| + 2 * δ := by
    have h7 := abs_le.mp (le_refl |σ|)
    rw [abs_le]; constructor <;> linarith
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ w := by positivity
  have c1 := mul_le_mul_of_nonneg_right b1 hu0
  have c2 := mul_le_mul_of_nonneg_right b2 hu0
  rw [e1, e2]
  linarith

/-- **The enclosures converge**: if `|aₙ₊J − bₙ₊J|` is small, the results are narrow for large precisions and more than `J` steps. -/
theorem agmLoop_width (im : Bool) {δ : ℝ} (hδ : 0 < δ) (J : ℕ) : ∀ {n : ℕ} {t : ℕ → AgmState} {best : ℕ → Encl}, GoodFrom a b n →
    EvAgm a b n t → (∀ᶠ w in atTop, IsEncl (best w) (partC im (cagm a b - (cagmSeq a b 1).1))) →
    ‖(cagmSeq a b (n + J)).1 - (cagmSeq a b (n + J)).2‖ ≤ δ / 64 →
    ∀ᶠ w in atTop, ∀ k, J < k → IsEnclW (agmLoop im w k (t w) (best w)) (partC im (cagm a b - (cagmSeq a b 1).1)) δ := by
  induction J with
  | zero =>
    intro n t best hg ht hb hs
    rw [add_zero] at hs
    filter_upwards [agmCand_width ht im hδ, ht.isAgm, hb, eventually_ge_atTop 64, ht.2.2.1.eventually (show 0 < δ / 64 by linarith)]
      with w h1 h2 h3 hw h4 k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨r, hr, -, hr2⟩ := radE_le hw h4.1 h4.2
    have hc := h1 r hr (by linarith)
    obtain ⟨i1, -, i3⟩ := interE_isEncl h3 (agmCand_isEncl hw h2 im)
    unfold agmLoop
    dsimp only
    split_ifs with c1 c2
    · exact i3 δ hc
    · exact (agmLoop_sound hw im k (fun m hm => hg m (by omega)) (agmNext_spec hw (hg n le_rfl) h2 c2) i1).2 δ (i3 δ hc)
    · exact i3 δ hc
  | succ J ih =>
    intro n t best hg ht hb hs
    obtain ⟨e1, e2⟩ := agmNext_ev (hg n le_rfl) ht
    have hb' : ∀ᶠ w in atTop, IsEncl (interE (best w) (agmCand im w (t w))) (partC im (cagm a b - (cagmSeq a b 1).1)) := by
      filter_upwards [hb, ht.isAgm, eventually_ge_atTop 64] with w h1 h2 hw
      exact (interE_isEncl h1 (agmCand_isEncl hw h2 im)).1
    have hIH := ih (n := n + 1) (t := fun w => (agmNext w (t w)).1) (best := fun w => interE (best w) (agmCand im w (t w)))
      (fun m hm => hg m (by omega)) e2 hb' (by rw [show n + 1 + J = n + (J + 1) by omega]; exact hs)
    set σ := partC im ((cagmSeq a b n).1 - (cagmSeq a b 1).1) with hσ
    have t1 : Tendsto (fun w : ℕ => (|σ| + 1) * (1 / 2 : ℝ) ^ w) atTop (𝓝 0) := by simpa using tendsto_half_pow.const_mul (|σ| + 1)
    filter_upwards [hIH, e1, agmCand_width ht im hδ, ht.isAgm, hb, eventually_ge_atTop 64, (part_ev ht.2.2.2 im).eventually one_pos,
      t1.eventually (gt_mem_nhds (show 0 < δ / 8 by linarith))] with w h1 h2 h3 h4 h5 hw h6 h7 k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    unfold agmLoop
    dsimp only
    split_ifs with c1
    · -- a small remaining error stops the iteration
      obtain ⟨r, hr, -⟩ := radE_spec hw h4.2.2.1
      refine (interE_isEncl h5 (agmCand_isEncl hw h4 im)).2.2 δ (h3 r hr ?_)
      unfold agmStop at c1
      dsimp only at c1
      rw [Bool.or_eq_true] at c1
      rcases c1 with c1 | c1
      · rw [isZero_iff_toVal, hr, Option.some.injEq, EReal.coe_eq_zero] at c1
        rw [c1]; linarith
      · obtain ⟨l, u, hl, -, -, l1, -, -⟩ := enclAbs_spec h6
        have h8 := (le_eq_true_iff (toVal_shiftLeft_of_toVal hr (AzInt.ofInt w)) hl).mp c1
        rw [AzInt.toInt_ofInt, zpow_natCast] at h8
        have h9 : r ≤ (|σ| + 1) * (1 / 2 : ℝ) ^ w := by
          rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
        linarith
    · exact h1 k (by omega)

end Azurite.AzBigExpFloat
