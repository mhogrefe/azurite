/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzFloat.AgmBracket
public import Azurite.AzFloat.Equiv.AddSubRat
public import Azurite.AzFloat.Equiv.Compare
public import Azurite.AzFloat.Equiv.Conversion
public import Azurite.AzFloat.Equiv.Mul
public import Azurite.AzFloat.Equiv.Sqrt
public import Azurite.AzFloat.Equiv.Sum
public import Azurite.AzRat.Equiv.Compare
public import Azurite.Texts.BrentZimmermann.Chapter4.AGM

@[expose] public section

/-!
# Equivalence: the bracket of the arithmetic–geometric mean

`Spec.agm` is the extended-real specification (`NaN` for negatives and for `AGM(∞, 0)`; `0`
for a zero argument; `∞` for an infinite one; `AGM a b` of `AGM.lean` for positive reals).  The
interval iteration keeps the exact pair enclosed (`Encloses`, preserved by `agmStep` because
every operation rounds in the safe direction and the step is monotone), so after `m ≥ 1` steps
`bLo ≤ b_m < AGM ≤ a_m ≤ aHi` (`agmApprox_spec`, strictness from `agmB_lt_AGM`; the rational
variants `agmRatApprox_spec`, `agmFloatRatApprox_spec`).  The functions are in
`AzFloat/Agm.lean`, their specification in `Equiv/Agm.lean`.
-/

namespace Azurite.AzFloat

open Azurite.BZ
open RoundingTarget

/-! ### The specification -/

namespace Spec

open Classical in
/-- Extended-real AGM: `NaN` for a negative argument and for `AGM(±∞, 0)`, `0` for a zero
argument, `∞` for an infinite one, `AGM a b` for positive reals. -/
noncomputable def agm (a b : EReal) : Option EReal :=
  if a < 0 ∨ b < 0 then none
  else if a = 0 ∨ b = 0 then (if a = ⊤ ∨ b = ⊤ then none else some 0)
  else if a = ⊤ ∨ b = ⊤ then some ⊤
  else some ((AGM a.toReal b.toReal : ℝ) : EReal)

theorem agm_coe_coe {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    agm (a : EReal) (b : EReal) = some ((AGM a b : ℝ) : EReal) := by
  have h1 : ¬ ((a : EReal) < 0 ∨ (b : EReal) < 0) := by
    push Not
    exact ⟨EReal.coe_nonneg.mpr ha.le, EReal.coe_nonneg.mpr hb.le⟩
  have h2 : ¬ ((a : EReal) = 0 ∨ (b : EReal) = 0) := by
    push Not
    exact ⟨EReal.coe_ne_zero.mpr ha.ne', EReal.coe_ne_zero.mpr hb.ne'⟩
  have h3 : ¬ ((a : EReal) = ⊤ ∨ (b : EReal) = ⊤) := by
    push Not
    exact ⟨EReal.coe_ne_top a, EReal.coe_ne_top b⟩
  rw [agm]
  simp only [h1, h2, h3, ite_false, EReal.toReal_coe]

theorem agm_of_neg_left {a : EReal} (ha : a < 0) (b : EReal) : agm a b = none := by
  rw [agm]; simp only [ha, true_or, ite_true]

theorem agm_of_neg_right (a : EReal) {b : EReal} (hb : b < 0) : agm a b = none := by
  rw [agm]; simp only [hb, or_true, ite_true]

theorem agm_zero_of_nonneg_ne_top {b : EReal} (hb : 0 ≤ b) (hbt : b ≠ ⊤) : agm 0 b = some 0 := by
  have h1 : ¬ ((0 : EReal) < 0 ∨ b < 0) := by push Not; exact ⟨le_rfl, hb⟩
  have h3 : ¬ ((0 : EReal) = ⊤ ∨ b = ⊤) := by push Not; exact ⟨EReal.zero_ne_top, hbt⟩
  rw [agm]; simp only [h1, h3, ite_false, true_or, ite_true]

theorem agm_of_nonneg_ne_top_zero {a : EReal} (ha : 0 ≤ a) (hat : a ≠ ⊤) : agm a 0 = some 0 := by
  have h1 : ¬ (a < 0 ∨ (0 : EReal) < 0) := by push Not; exact ⟨ha, le_rfl⟩
  have h3 : ¬ (a = ⊤ ∨ (0 : EReal) = ⊤) := by push Not; exact ⟨hat, EReal.zero_ne_top⟩
  rw [agm]; simp only [h1, h3, ite_false, or_true, ite_true]

theorem agm_zero_top : agm 0 ⊤ = none := by
  have h1 : ¬ ((0 : EReal) < 0 ∨ (⊤ : EReal) < 0) := by push Not; exact ⟨le_rfl, le_top⟩
  rw [agm]; simp only [h1, ite_false, true_or, or_true, ite_true]

theorem agm_top_zero : agm ⊤ 0 = none := by
  have h1 : ¬ ((⊤ : EReal) < 0 ∨ (0 : EReal) < 0) := by push Not; exact ⟨le_top, le_rfl⟩
  rw [agm]; simp only [h1, ite_false, true_or, or_true, ite_true]

theorem agm_top_of_pos {b : EReal} (hb : 0 < b) : agm ⊤ b = some ⊤ := by
  have h1 : ¬ ((⊤ : EReal) < 0 ∨ b < 0) := by push Not; exact ⟨le_top, hb.le⟩
  have h2 : ¬ ((⊤ : EReal) = 0 ∨ b = 0) := by push Not; exact ⟨EReal.top_ne_zero, hb.ne'⟩
  rw [agm]; simp only [h1, h2, ite_false, true_or, ite_true]

theorem agm_of_pos_top {a : EReal} (ha : 0 < a) : agm a ⊤ = some ⊤ := by
  have h1 : ¬ (a < 0 ∨ (⊤ : EReal) < 0) := by push Not; exact ⟨ha.le, le_top⟩
  have h2 : ¬ (a = 0 ∨ (⊤ : EReal) = 0) := by push Not; exact ⟨ha.ne', EReal.top_ne_zero⟩
  rw [agm]; simp only [h1, h2, ite_false, or_true, ite_true]

end Spec

/-! ### Directed roundings -/

/-- Rounding a real down gives a real below it, nonnegative when the real is. -/
theorem roundVal_floor_spec (w : ℕ) [NeZero w] (r : ℝ) :
    ∃ v : ℝ, (roundVal w .Floor (some (r : EReal))).1.toVal = some (v : EReal) ∧ v ≤ r ∧
      (0 ≤ r → 0 ≤ v) := by
  obtain ⟨v, hv⟩ : ∃ v : ℝ, ((v : ℝ) : EReal) = (roundFloor (floatSet w) r).val := by
    rw [val_roundFloor_floatSet]; exact precisionSet_exists_real _
  refine ⟨v, ?_, ?_, ?_⟩
  · rw [(roundVal_coe w .Floor r).1]; exact congrArg some hv.symm
  · have := (isGreatest_roundFloor (floatSet w) r).1.2
    rw [← hv] at this
    exact EReal.coe_le_coe_iff.mp this
  · intro hr
    have h0 : ((0 : ℝ) : EReal) ∈ floatSet w := ⟨zero, Or.inr rfl, by rw [toVal_zero]; rfl⟩
    have := (isGreatest_roundFloor (floatSet w) r).2 ⟨h0, EReal.coe_le_coe_iff.mpr hr⟩
    rw [← hv] at this
    exact EReal.coe_le_coe_iff.mp this

/-- Rounding a real up gives a real above it. -/
theorem roundVal_ceiling_spec (w : ℕ) [NeZero w] (r : ℝ) :
    ∃ v : ℝ, (roundVal w .Ceiling (some (r : EReal))).1.toVal = some (v : EReal) ∧ r ≤ v := by
  obtain ⟨v, hv⟩ : ∃ v : ℝ, ((v : ℝ) : EReal) = (roundCeiling (floatSet w) r).val := by
    rw [val_roundCeiling_floatSet]; exact precisionSet_exists_real _
  refine ⟨v, ?_, ?_⟩
  · rw [(roundVal_coe w .Ceiling r).1]; exact congrArg some hv.symm
  · have := (isLeast_roundCeiling (floatSet w) r).1.2
    rw [← hv] at this
    exact EReal.coe_le_coe_iff.mp this

variable {u v : AzFloat} {uv vv : ℝ}

theorem addFloor_spec (hu : u.toVal = some (uv : EReal)) (hv : v.toVal = some (vv : EReal))
    (w : ℕ) [NeZero w] :
    ∃ r : ℝ, (addPrecRound u v w .Floor).1.toVal = some (r : EReal) ∧ r ≤ uv + vv ∧
      (0 ≤ uv + vv → 0 ≤ r) := by
  rw [addPrecRound_eq_liftVal₂, liftVal₂, hu, hv, Option.bind_some, Option.bind_some,
    Spec.add_coe_coe]
  exact roundVal_floor_spec w _

theorem addCeiling_spec (hu : u.toVal = some (uv : EReal)) (hv : v.toVal = some (vv : EReal))
    (w : ℕ) [NeZero w] :
    ∃ r : ℝ, (addPrecRound u v w .Ceiling).1.toVal = some (r : EReal) ∧ uv + vv ≤ r := by
  rw [addPrecRound_eq_liftVal₂, liftVal₂, hu, hv, Option.bind_some, Option.bind_some,
    Spec.add_coe_coe]
  exact roundVal_ceiling_spec w _

theorem mulFloor_spec (hu : u.toVal = some (uv : EReal)) (hv : v.toVal = some (vv : EReal))
    (w : ℕ) [NeZero w] :
    ∃ r : ℝ, (mulPrecRound u v w .Floor).1.toVal = some (r : EReal) ∧ r ≤ uv * vv ∧
      (0 ≤ uv * vv → 0 ≤ r) := by
  rw [mulPrecRound_eq_liftVal₂, liftVal₂, hu, hv, Option.bind_some, Option.bind_some,
    Spec.mul_coe_coe]
  exact roundVal_floor_spec w _

theorem mulCeiling_spec (hu : u.toVal = some (uv : EReal)) (hv : v.toVal = some (vv : EReal))
    (w : ℕ) [NeZero w] :
    ∃ r : ℝ, (mulPrecRound u v w .Ceiling).1.toVal = some (r : EReal) ∧ uv * vv ≤ r := by
  rw [mulPrecRound_eq_liftVal₂, liftVal₂, hu, hv, Option.bind_some, Option.bind_some,
    Spec.mul_coe_coe]
  exact roundVal_ceiling_spec w _

theorem sqrtFloor_spec (hu : u.toVal = some (uv : EReal)) (h0 : 0 ≤ uv) (w : ℕ) [NeZero w] :
    ∃ r : ℝ, (sqrtPrecRound u w .Floor).1.toVal = some (r : EReal) ∧ r ≤ Real.sqrt uv ∧
      0 ≤ r := by
  rw [sqrtPrecRound_eq_liftVal, liftVal, hu, Option.bind_some, Spec.sqrt_coe uv h0]
  obtain ⟨r, hr, hle, hnn⟩ := roundVal_floor_spec w (Real.sqrt uv)
  exact ⟨r, hr, hle, hnn (Real.sqrt_nonneg _)⟩

theorem sqrtCeiling_spec (hu : u.toVal = some (uv : EReal)) (h0 : 0 ≤ uv) (w : ℕ) [NeZero w] :
    ∃ r : ℝ, (sqrtPrecRound u w .Ceiling).1.toVal = some (r : EReal) ∧ Real.sqrt uv ≤ r := by
  rw [sqrtPrecRound_eq_liftVal, liftVal, hu, Option.bind_some, Spec.sqrt_coe uv h0]
  exact roundVal_ceiling_spec w _

/-- Halving a finite value. -/
theorem toVal_half (hu : u.toVal = some (uv : EReal)) :
    (u >>> (1 : Nat)).toVal = some ((uv / 2 : ℝ) : EReal) := by
  rw [toVal_shiftRight_one (isFinite_of_toVal_coe hu), fval_of_toVal_coe hu]

/-! ### The enclosure invariant -/

/-- The bounds enclose the exact pair `(a_n, b_n)`, the lower bounds nonnegative. -/
def Encloses (a b : ℝ) (n : ℕ) (s : AgmBounds) : Prop :=
  (∃ v : ℝ, s.aLo.toVal = some (v : EReal) ∧ 0 ≤ v ∧ v ≤ agmA a b n) ∧
  (∃ v : ℝ, s.aHi.toVal = some (v : EReal) ∧ agmA a b n ≤ v) ∧
  (∃ v : ℝ, s.bLo.toVal = some (v : EReal) ∧ 0 ≤ v ∧ v ≤ agmB a b n) ∧
  (∃ v : ℝ, s.bHi.toVal = some (v : EReal) ∧ agmB a b n ≤ v)

variable {a b : ℝ}

theorem encloses_init {x y : AzFloat} (hx : x.toVal = some (a : EReal))
    (hy : y.toVal = some (b : EReal)) (ha : 0 < a) (hb : 0 < b) :
    Encloses a b 0 ⟨x, x, y, y⟩ :=
  ⟨⟨a, hx, ha.le, le_rfl⟩, ⟨a, hx, le_rfl⟩, ⟨b, hy, hb.le, le_rfl⟩, ⟨b, hy, le_rfl⟩⟩

/-- One interval step preserves the enclosure: the step is monotone in both arguments and
every rounding is in the safe direction. -/
theorem encloses_agmStep (ha : 0 < a) (hb : 0 < b) {n : ℕ} {s : AgmBounds} (w : ℕ) [NeZero w]
    (h : Encloses a b n s) : Encloses a b (n + 1) (agmStep w s) := by
  obtain ⟨⟨al, hal, hal0, halle⟩, ⟨ah, hah, hahge⟩, ⟨bl, hbl, hbl0, hblle⟩, ⟨bh, hbh, hbhge⟩⟩ := h
  obtain ⟨hA, hB⟩ := agm_pos ha hb n
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨r, hr, hrle, hr0⟩ := addFloor_spec hal hbl w
    refine ⟨r / 2, toVal_half hr, by linarith [hr0 (by linarith)], ?_⟩
    rw [agmA_succ]; linarith
  · obtain ⟨r, hr, hrge⟩ := addCeiling_spec hah hbh w
    refine ⟨r / 2, toVal_half hr, ?_⟩
    rw [agmA_succ]; linarith
  · obtain ⟨m, hm, hmle, hm0⟩ := mulFloor_spec hal hbl w
    have hm0' : 0 ≤ m := hm0 (mul_nonneg hal0 hbl0)
    obtain ⟨r, hr, hrle, hr0⟩ := sqrtFloor_spec hm hm0' w
    refine ⟨r, hr, hr0, ?_⟩
    rw [agmB_succ]
    exact hrle.trans (Real.sqrt_le_sqrt (hmle.trans (mul_le_mul halle hblle hbl0 hA.le)))
  · obtain ⟨m, hm, hmge⟩ := mulCeiling_spec hah hbh w
    have hm0 : 0 ≤ m := le_trans (mul_nonneg (hA.le.trans hahge) (hB.le.trans hbhge)) hmge
    obtain ⟨r, hr, hrge⟩ := sqrtCeiling_spec hm hm0 w
    refine ⟨r, hr, ?_⟩
    rw [agmB_succ]
    exact (Real.sqrt_le_sqrt ((mul_le_mul hahge hbhge hB.le (by linarith)).trans hmge)).trans hrge

theorem encloses_agmIter (ha : 0 < a) (hb : 0 < b) (w : ℕ) [NeZero w] :
    ∀ (fuel : ℕ) (s : AgmBounds) (n : ℕ), Encloses a b n s →
      ∃ m, n ≤ m ∧ Encloses a b m (agmIter w fuel s)
  | 0, s, n, h => ⟨n, le_rfl, h⟩
  | fuel + 1, s, n, h => by
    rw [agmIter]
    split_ifs
    · exact ⟨n, le_rfl, h⟩
    · obtain ⟨m, hm, hm'⟩ :=
        encloses_agmIter ha hb w fuel (agmStep w s) (n + 1) (encloses_agmStep ha hb w h)
      exact ⟨m, by omega, hm'⟩

/-- The bracket from any initial enclosure: `bLo ≤ AGM ≤ aHi` with `bLo < AGM` strictly, for
distinct positive values. -/
theorem agmApproxFrom_spec {s₀ : AgmBounds} (h₀ : Encloses a b 0 s₀) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (fuel w : ℕ) [NeZero w] :
    ∃ lv hv : ℝ, Rounds (agmApproxFrom s₀ fuel w).1 lv ∧ Rounds (agmApproxFrom s₀ fuel w).2 hv ∧
      lv ≤ AGM a b ∧ AGM a b ≤ hv ∧ (lv = AGM a b → hv = AGM a b) := by
  have h1 := encloses_agmStep ha hb w h₀
  obtain ⟨m, hm, ⟨-, ⟨ah, hah, hahge⟩, ⟨bl, hbl, -, hblle⟩, -⟩⟩ :=
    encloses_agmIter ha hb w fuel _ 1 h1
  refine ⟨bl, ah, ?_, ?_, hblle.trans (agmB_le_AGM ha hb hm), (AGM_le_agmA ha hb hm).trans hahge,
    fun h => absurd (h ▸ hblle) (not_le.mpr (agmB_lt_AGM ha hb hab hm))⟩
  · have := rounds_setPrecRound (isFinite_of_toVal_coe hbl)
    rwa [fval_of_toVal_coe hbl] at this
  · have := rounds_setPrecRound (isFinite_of_toVal_coe hah)
    rwa [fval_of_toVal_coe hah] at this

theorem agmApprox_spec {x y : AzFloat} (hx : x.toVal = some (a : EReal))
    (hy : y.toVal = some (b : EReal)) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (w : ℕ)
    [NeZero w] :
    ∃ lv hv : ℝ, Rounds (agmApprox x y w).1 lv ∧ Rounds (agmApprox x y w).2 hv ∧
      lv ≤ AGM a b ∧ AGM a b ≤ hv ∧ (lv = AGM a b → hv = AGM a b) :=
  agmApproxFrom_spec (encloses_init hx hy ha hb) ha hb hab _ w

theorem finiteVal_true_pos_ereal (e : AzInt) {q : ℕ} {m : AzNat} (hv : FiniteValid q m) :
    (0 : EReal) < ((finiteVal true e m : ℝ) : EReal) :=
  EReal.coe_pos.mpr (finiteVal_true_pos e hv)

theorem finiteVal_false_neg_ereal (e : AzInt) {q : ℕ} {m : AzNat} (hv : FiniteValid q m) :
    ((finiteVal false e m : ℝ) : EReal) < 0 := by
  rw [finiteVal_false]
  exact EReal.coe_neg'.mpr (neg_neg_of_pos (finiteVal_true_pos e hv))

/-! ### The rational variants -/

/-- The floor and ceiling of a rational enclose it (the floor nonnegative when it is). -/
theorem ratBounds_spec (q : AzRat) (w : ℕ) [NeZero w] :
    ∃ lo hi : ℝ, (ratBounds q w).1.toVal = some (lo : EReal) ∧
      (ratBounds q w).2.toVal = some (hi : EReal) ∧ lo ≤ (AzRat.toRat q : ℝ) ∧
      (0 ≤ (AzRat.toRat q : ℝ) → 0 ≤ lo) ∧ (AzRat.toRat q : ℝ) ≤ hi := by
  obtain ⟨lo, hlo, hle, hnn⟩ := roundVal_floor_spec w (AzRat.toRat q : ℝ)
  obtain ⟨hi, hhi, hge⟩ := roundVal_ceiling_spec w (AzRat.toRat q : ℝ)
  refine ⟨lo, hi, ?_, ?_, hle, hnn, hge⟩
  · show (ofAzRatRound q w .Floor).1.toVal = _
    rw [ofAzRatRound_eq_roundVal]; exact hlo
  · show (ofAzRatRound q w .Ceiling).1.toVal = _
    rw [ofAzRatRound_eq_roundVal]; exact hhi

theorem encloses_init_bounds {aLo aHi bLo bHi : AzFloat} {al ah bl bh : ℝ}
    (hal : aLo.toVal = some (al : EReal)) (hah : aHi.toVal = some (ah : EReal))
    (hbl : bLo.toVal = some (bl : EReal)) (hbh : bHi.toVal = some (bh : EReal))
    (hal0 : 0 ≤ al) (hale : al ≤ a) (hage : a ≤ ah) (hbl0 : 0 ≤ bl) (hble : bl ≤ b)
    (hbge : b ≤ bh) : Encloses a b 0 ⟨aLo, aHi, bLo, bHi⟩ :=
  ⟨⟨al, hal, hal0, hale⟩, ⟨ah, hah, hage⟩, ⟨bl, hbl, hbl0, hble⟩, ⟨bh, hbh, hbge⟩⟩

theorem agmRatApprox_spec {q₁ q₂ : AzRat} (ha : 0 < (AzRat.toRat q₁ : ℝ))
    (hb : 0 < (AzRat.toRat q₂ : ℝ)) (hab : (AzRat.toRat q₁ : ℝ) ≠ AzRat.toRat q₂) (w : ℕ)
    [NeZero w] :
    ∃ lv hv : ℝ, Rounds (agmRatApprox q₁ q₂ w).1 lv ∧ Rounds (agmRatApprox q₁ q₂ w).2 hv ∧
      lv ≤ AGM (AzRat.toRat q₁) (AzRat.toRat q₂) ∧ AGM (AzRat.toRat q₁) (AzRat.toRat q₂) ≤ hv ∧
      (lv = AGM (AzRat.toRat q₁) (AzRat.toRat q₂) →
        hv = AGM (AzRat.toRat q₁) (AzRat.toRat q₂)) := by
  obtain ⟨lo₁, hi₁, h1, h2, h3, h4, h5⟩ := ratBounds_spec q₁ w
  obtain ⟨lo₂, hi₂, h1', h2', h3', h4', h5'⟩ := ratBounds_spec q₂ w
  exact agmApproxFrom_spec (encloses_init_bounds h1 h2 h1' h2' (h4 ha.le) h3 h5 (h4' hb.le) h3' h5')
    ha hb hab _ w

theorem agmFloatRatApprox_spec {x : AzFloat} {q : AzRat} (hx : x.toVal = some (a : EReal))
    (ha : 0 < a) (hb : 0 < (AzRat.toRat q : ℝ)) (hab : a ≠ AzRat.toRat q) (w : ℕ) [NeZero w] :
    ∃ lv hv : ℝ, Rounds (agmFloatRatApprox x q w).1 lv ∧ Rounds (agmFloatRatApprox x q w).2 hv ∧
      lv ≤ AGM a (AzRat.toRat q) ∧ AGM a (AzRat.toRat q) ≤ hv ∧
      (lv = AGM a (AzRat.toRat q) → hv = AGM a (AzRat.toRat q)) := by
  obtain ⟨lo, hi, h1, h2, h3, h4, h5⟩ := ratBounds_spec q w
  exact agmApproxFrom_spec (encloses_init_bounds hx hx h1 h2 ha.le le_rfl le_rfl (h4 hb.le) h3 h5)
    ha hb hab _ w

/-- Order on `AzRat` against `0`, as reals. -/
theorem azRat_lt_zero_iff (q : AzRat) : q < 0 ↔ (AzRat.toRat q : ℝ) < 0 := by
  show AzRat.cmp q 0 = .lt ↔ _
  rw [AzRat.cmp_eq_compare, AzRat.toRat_zero, compare_lt_iff_lt]
  exact (Rat.cast_lt_zero (K := ℝ)).symm

theorem azRat_eq_zero_iff (q : AzRat) : q = 0 ↔ (AzRat.toRat q : ℝ) = 0 := by
  constructor
  · rintro rfl; simp
  · intro h
    apply AzRat.toRat_injective
    rw [AzRat.toRat_zero]; exact_mod_cast h

theorem azRat_toRat_eq_iff (q₁ q₂ : AzRat) :
    q₁ = q₂ ↔ (AzRat.toRat q₁ : ℝ) = AzRat.toRat q₂ :=
  ⟨fun h => by rw [h], fun h => AzRat.toRat_injective (by exact_mod_cast h)⟩

/-- A float is zero iff its value is `0`. -/
theorem isZero_iff_toVal (x : AzFloat) : x.isZero = true ↔ x.toVal = some 0 := by
  cases x with
  | nan => simp [isZero, toVal]
  | infinity s => cases s <;> simp [isZero, toVal, EReal.top_ne_zero, EReal.bot_ne_zero]
  | zero => simp [isZero, toVal]
  | finite s e q m hv =>
    constructor
    · intro h; exact absurd h (by simp [isZero])
    · intro h
      simp only [toVal, Option.some.injEq] at h
      exact absurd (EReal.coe_eq_zero.mp h) (finiteVal_ne_zero s e hv)

/-- The correctly rounded `x − q` at one bit is zero iff `x = q`. -/
theorem subRat_isZero_iff {x : AzFloat} (hx : x.toVal = some (a : EReal)) (q : AzRat) :
    (subRatPrecRound x q 1 .Floor).1.isZero = true ↔ a = AzRat.toRat q := by
  rw [isZero_iff_toVal, subRatPrecRound_eq_liftVal, liftVal, hx, Option.bind_some, Spec.sub,
    ← EReal.coe_neg, Spec.add_coe_coe]
  constructor
  · intro h
    rw [(roundVal_coe 1 .Floor _).1, Option.some.injEq] at h
    have h' : (roundFloor (floatSet 1) (a + -(AzRat.toRat q : ℝ))).val = 0 := h
    rw [val_roundFloor_floatSet] at h'
    have := eq_zero_of_roundFloor_eq_zero 1 _ h'
    linarith
  · intro h
    rw [h, add_neg_cancel, EReal.coe_zero, roundVal_zero]
    rfl

end Azurite.AzFloat
