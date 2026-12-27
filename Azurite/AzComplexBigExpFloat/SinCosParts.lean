/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.TrigSeries
public import Azurite.AzComplexBigExpFloat.PowFloatRat
public import Azurite.Theory.Transcendental.TrigHyp

@[expose] public section

/-!
# The parts of `sin z` and `cos z`

For `z = a + ib` with finite `a ≠ 0` and `b ≠ 0` the parts of `sin z` and `cos z` are, up to a sign, the products
`f(a) h(b)`, `f` the sine (`sn`) or the cosine and `h` the hyperbolic sine (`sh`) or cosine.  `trigHypPart sn sh a b` is this
product, correctly rounded (`trigHypPart_eq`).

The products are irrational (`irrational_trigHyp_fval`; this uses Schanuel's conjecture), so the certified loop ends.  It
uses the product of enclosures of the two factors (`trigHypEncl`; the hyperbolic sine from `e^b − 1` and `e^(−b) − 1`, so that
it is accurate for a small `b`).  If both `a` and `b` are small, the product is extremely close to `a`, `1`, `ab` or `b`, and the
loop also tries that number plus the series of the rest (`trigSeriesAlt`, `TrigSeries.lean`).
-/

namespace Azurite.AzBigExpFloat

open Filter Topology

variable {a b : AzBigExpFloat}

/-- `f(x) h(y)`. -/
noncomputable def trigHypVal (sn sh : Bool) (x y : ℝ) : ℝ :=
  (if sn then Real.sin x else Real.cos x) * (if sh then Real.sinh y else Real.cosh y)

theorem irrational_trigHyp_fval (sn sh : Bool) (ha : a.isNormal = true) (hb : b.isNormal = true) :
    Irrational (trigHypVal sn sh (fval a) (fval b)) := by
  obtain ⟨x, hx⟩ := exists_rat_fval ((isNormal_iff_isFinite_ne_zero a).mp ha).1
  obtain ⟨y, hy⟩ := exists_rat_fval ((isNormal_iff_isFinite_ne_zero b).mp hb).1
  have hx0 : x ≠ 0 := by rintro rfl; exact fval_normal_ne_zero ha (by rw [hx, Rat.cast_zero])
  have hy0 : y ≠ 0 := by rintro rfl; exact fval_normal_ne_zero hb (by rw [hy, Rat.cast_zero])
  unfold trigHypVal
  rw [hx, hy]
  exact irrational_trig_mul_hyp sn sh hx0 hy0

/-! ### The enclosure -/

/-- The enclosures of `sinh b` or `cosh b`. -/
def hypEncl (sh : Bool) (b : AzBigExpFloat) : ℕ → Encl :=
  if sh then linEncl one (-one) two (expM1EnclOf fun _ => (b, b)) (expM1EnclOf fun _ => (-b, -b))
  else linEncl one one two (expBracketAt b) (expBracketAt (-b))

theorem hypEncl_eCv (sh : Bool) (hb : b.isFinite = true) :
    ECv (hypEncl sh b) (if sh then Real.sinh (fval b) else Real.cosh (fval b)) := by
  have hbv := toVal_of_isFinite hb
  have hnv := toVal_neg_of_coe hbv
  unfold hypEncl
  cases sh
  · have h := ECv.lin toVal_one' toVal_one' toVal_two' two_pos (expEncl_eCv hb)
      (expEncl_eCv (isFinite_of_toVal_coe hnv))
    rw [fval_of_toVal_coe hnv] at h
    simp only [Bool.false_eq_true, ↓reduceIte]
    convert h using 1
    rw [Real.cosh_eq]; ring
  · have h := ECv.lin toVal_one' (toVal_neg_of_coe toVal_one') toVal_two' two_pos (ECv.exact hbv).expM1
      (ECv.exact hnv).expM1
    simp only [↓reduceIte]
    convert h using 1
    rw [Real.sinh_eq]; ring

/-- The enclosures of `sin a` or `cos a`. -/
def sinCosEncl (sn : Bool) (a : AzBigExpFloat) : ℕ → Encl :=
  if sn then sinEncl a else fun w => cosBracket a (expOf a) w

theorem sinCosEncl_eCv (sn : Bool) (ha : a.isNormal = true) :
    ECv (sinCosEncl sn a) (if sn then Real.sin (fval a) else Real.cos (fval a)) := by
  unfold sinCosEncl
  cases sn
  · exact cosEncl_eCv ha
  · exact sinEncl_eCv ha

/-- The enclosures of `f(a) h(b)`. -/
def trigHypEncl (sn sh : Bool) (a b : AzBigExpFloat) : ℕ → Encl :=
  if sh then mulEncl b.isNegative (hypEncl true b) (sinCosEncl sn a) else prodEncl (hypEncl false b) (sinCosEncl sn a)

theorem trigHypEncl_eCv (sn sh : Bool) (ha : a.isNormal = true) (hb : b.isNormal = true) :
    ECv (trigHypEncl sn sh a b) (trigHypVal sn sh (fval a) (fval b)) := by
  have hbf := ((isNormal_iff_isFinite_ne_zero b).mp hb).1
  have hT := sinCosEncl_eCv sn ha
  unfold trigHypEncl trigHypVal
  cases sh
  · have h := (hypEncl_eCv false hbf).prod (Real.cosh_pos _).le hT
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    rwa [mul_comm] at h
  · have hs : if b.isNegative then Real.sinh (fval b) ≤ 0 else 0 ≤ Real.sinh (fval b) := by
      split_ifs with hn
      · exact Real.sinh_nonpos_iff.mpr ((fval_neg_iff_isNegative hb).mp hn).le
      · exact Real.sinh_nonneg_iff.mpr (not_lt.mp fun h => hn ((fval_neg_iff_isNegative hb).mpr h))
    have h := (hypEncl_eCv true hbf).mul hT b.isNegative hs
    simp only [↓reduceIte] at h ⊢
    rwa [mul_comm] at h

/-! ### Small arguments -/

/-- The short number next to `f(a) h(b)` for small `a` and `b`: `a`, `1`, `ab` or `b`. -/
def trigLead (sn sh : Bool) (a b : AzBigExpFloat) : AzBigExpFloat :=
  if sn then (if sh then exactMul a b else a) else (if sh then b else one)

theorem trigLead_spec (sn sh : Bool) (ha : a.isFinite = true) (hb : b.isFinite = true) :
    (trigLead sn sh a b).isFinite = true ∧ ((if sn || sh then trigLead sn sh a b else zero).isFinite = true) ∧
      fval (trigLead sn sh a b) = fval (if sn || sh then trigLead sn sh a b else zero) + if sn || sh then 0 else 1 := by
  have hab := toVal_exactMul_coe (toVal_of_isFinite ha) (toVal_of_isFinite hb)
  unfold trigLead
  cases sn <;> cases sh <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.or_true, Bool.or_self]
  · exact ⟨isFinite_of_toVal_coe toVal_one', rfl, by rw [fval_of_toVal_coe toVal_one']; simp [fval]⟩
  · exact ⟨hb, hb, (add_zero _).symm⟩
  · exact ⟨ha, ha, (add_zero _).symm⟩
  · exact ⟨isFinite_of_toVal_coe hab, isFinite_of_toVal_coe hab, (add_zero _).symm⟩

/-- The bracket for small `a` and `b`: the short number, and the series of the rest. -/
def trigSeriesAlt (sn sh : Bool) (a b : AzBigExpFloat) (W : ℕ) : Option (Roundable × Roundable) :=
  if decide (normExp b a ≤ AzInt.ofInt (-8)) then
    some (listApprox [trigLead sn sh a b]
      (trigSeriesEncl sn sh a b (normExp b a) (if sn || sh then trigLead sn sh a b else zero)) W)
  else none

theorem trigSeriesAlt_spec (sn sh : Bool) (ha : a.isNormal = true) (hb : b.isNormal = true) {W : ℕ} (hW : 64 ≤ W)
    {q : Roundable × Roundable} (hq : trigSeriesAlt sn sh a b W = some q) :
    IsBracket q (trigHypVal sn sh (fval a) (fval b)) := by
  have haf := ((isNormal_iff_isFinite_ne_zero a).mp ha).1
  have hbf := ((isNormal_iff_isFinite_ne_zero b).mp hb).1
  unfold trigSeriesAlt at hq
  by_cases hg : decide (normExp b a ≤ AzInt.ofInt (-8)) = true
  swap
  · rw [ite_eq_right hg] at hq; exact absurd hq (by simp)
  rw [ite_eq_left hg, Option.some.injEq] at hq
  subst hq
  have hg' : (normExp b a).toInt ≤ -1 := by
    have h1 := azInt_toInt_mono (of_decide_eq_true hg)
    rw [AzInt.toInt_ofInt] at h1
    omega
  obtain ⟨l1, l2, l3⟩ := trigLead_spec sn sh haf hbf
  have hs := trigSeriesEncl_spec sn sh ha hbf hg' (expOf_le_normExp b a) (norm_le_normExp hbf ha) l2 (w := W) (by omega)
  obtain ⟨lv, hv, h1, h2, h3, h4, -⟩ := listApprox_spec (l := [trigLead sn sh a b])
    (fun x hx => by rw [List.mem_singleton] at hx; rw [hx]; exact l1) hs hW
  refine ⟨lv, hv, h1, h2, ?_, ?_⟩ <;>
  · have e : realSum [trigLead sn sh a b] + (trigRest sn sh (fval a) (fval b)
        - fval (if sn || sh then trigLead sn sh a b else zero)) = trigHypVal sn sh (fval a) (fval b) := by
      rw [realSum_cons, realSum_nil, add_zero, l3, trigRest_eq]
      unfold trigHypVal
      ring
    rwa [← e]

/-! ### The part -/

/-- `f(a) h(b)` for finite nonzero `a` and `b`, rounded to precision `p` with `mode`, and the comparison with the exact
value. -/
def trigHypPart (sn sh : Bool) (a b : AzBigExpFloat) (ha : a.isNormal = true) (hb : b.isNormal = true) (p : ℕ)
    [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  zivLoopCertified (altApprox (trigHypEncl sn sh a b) (trigSeriesAlt sn sh a b) p mode) p mode (p + zivGuardBits)
    (altApprox_isSome_exists (trigHypEncl_eCv sn sh ha hb) _ p mode (irrational_trigHyp_fval sn sh ha hb) _
      (by unfold zivGuardBits; omega))

/-- **`f(a) h(b)` is correctly rounded.** -/
theorem trigHypPart_eq (sn sh : Bool) (ha : a.isNormal = true) (hb : b.isNormal = true) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : trigHypPart sn sh a b ha hb p mode
      = roundVal p mode (some ((trigHypVal sn sh (fval a) (fval b) : ℝ) : EReal)) := by
  unfold trigHypPart
  exact zivLoopCertified_eq_threshold' p mode _ _ (not_mem_floatSet_of_irrational p (irrational_trigHyp_fval sn sh ha hb)) _
    (by unfold zivGuardBits; omega)
    (fun W hW => by
      have hW' : 64 ≤ W := by unfold zivGuardBits at hW; omega
      obtain ⟨lv, hv', h1, h2, h3, h4⟩ := altApprox_spec (trigHypEncl_eCv sn sh ha hb) p mode (w := W) hW'
        (fun q hq => trigSeriesAlt_spec sn sh ha hb hW' hq)
      exact ⟨lv, hv', h1, h2, h3.le, h4⟩) _

end Azurite.AzBigExpFloat
