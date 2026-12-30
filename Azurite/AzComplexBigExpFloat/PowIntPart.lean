/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.PowRoot
public import Azurite.AzComplexBigExpFloat.PowLoop
public import Azurite.AzBigExpFloat.Equiv.Shift
public import Azurite.AzBigExpFloat.Equiv.NegRound

@[expose] public section

/-!
# Integer powers of any size

`powIntPart sn a b n` is a part of `(a + bi) ^ n` for finite `a`, `b`, not both `0`, and an integer `n`, correctly rounded
(`powIntPart_eq`).

* On an axis it is `±1` or `0` times a real power, and on a diagonal also times a power of `2`, since
  `(1 ± i)² = ±2i`: `(1 + i)^(10^12)` costs nothing.
* For a small `|n|` it is a binomial sum (`PowInt.lean`).
* For a large `|n|` the brackets of `PowLoop.lean` are tried first.  A part of the power is dyadic, so the loop need not
  end by itself.  When the working precision exceeds the size of the exact power, the binomial sum is used after all.
-/

namespace Azurite.AzBigExpFloat

open AzComplexBigExpFloat

/-! ### The binomial sums -/

/-- A part of `(a + bi) ^ n` by the binomial sums. -/
def powSumPart (sn : Bool) (a b : AzBigExpFloat) (n : AzInt) (p : ℕ) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  let m := n.abs.toNat
  if n.sign then sumPrecRound (powTerms sn a b m) p mode
  else sumQuotPrecRound (powTerms sn a (-b) m) (normPowTerms a b m) p mode

variable {a b : AzBigExpFloat}

theorem isZero_mk_false (h0 : fval a ≠ 0 ∨ fval b ≠ 0) :
    (⟨a, b⟩ : AzComplexBigExpFloat).isZero = false := by
  rw [← Bool.not_eq_true]
  intro h
  obtain ⟨h1, h2⟩ := of_decide_eq_true h
  simp only at h1 h2
  rcases h0 with h | h
  · exact h (by rw [h1]; rfl)
  · exact h (by rw [h2]; rfl)

theorem powSumPart_eq (sn : Bool) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h0 : fval a ≠ 0 ∨ fval b ≠ 0) (n : AzInt) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    powSumPart sn a b n p mode = roundVal p mode (some ((partOf sn (cval a b ^ n.toInt) : ℝ) : EReal)) := by
  have hz : (⟨a, b⟩ : AzComplexBigExpFloat).isFinite = true := (isFinite_iff _).mpr ⟨ha, hb⟩
  have e : toComplex ⟨a, b⟩ = cval a b := by unfold cval; apply Complex.ext <;> simp
  have hz0 : toComplex ⟨a, b⟩ ≠ 0 := fun h => by
    rcases h0 with h' | h'
    · exact h' (congrArg Complex.re h)
    · exact h' (congrArg Complex.im h)
  have h := powIntSumPrecRound_eq_roundC hz n (Or.inl hz0) p p mode mode
  have h2 : powIntSumPrecRound ⟨a, b⟩ n p p mode mode
      = pair (powSumPart false a b n p mode) (powSumPart true a b n p mode) := by
    unfold powIntSumPrecRound powSumPart
    dsimp only
    split_ifs with h1 h3
    · rfl
    · rw [isZero_mk_false h0] at h3; exact absurd h3 (by simp)
    · rfl
  rw [h2, roundC_eq, e] at h
  unfold pair at h
  simp only [Prod.mk.injEq, AzComplexBigExpFloat.mk.injEq] at h
  obtain ⟨⟨h3, h4⟩, h5, h6⟩ := h
  cases sn
  · exact Prod.ext h3 h5
  · exact Prod.ext h4 h6

/-! ### Axes and diagonals -/

/-- `g x` for `g ∈ {0, 1, −1}`, from the rounding function of `x`. -/
def signTimes (g : AzBigExpFloat) (f : RoundingMode → AzBigExpFloat × Ordering) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if g.isZero then (zero, .eq)
  else if g.isNegative then
    let r := f (-mode)
    (-r.1, r.2.swap)
  else f mode

theorem signTimes_eq {g : AzBigExpFloat} {c x : ℝ} (hg : g.toVal = some (c : EReal))
    (hc : c = 0 ∨ c = 1 ∨ c = -1) {p : ℕ} [NeZero p] {f : RoundingMode → AzBigExpFloat × Ordering}
    (hf : ∀ mode, f mode = roundVal p mode (some (x : EReal))) (mode : RoundingMode) :
    signTimes g f mode = roundVal p mode (some ((c * x : ℝ) : EReal)) := by
  have hz := isZero_iff_toVal (x := g)
  have hs := toVal_sign_of_isNegative hg
  unfold signTimes
  rcases hc with rfl | rfl | rfl
  · rw [ite_eq_left (hz.mpr (by rw [hg, EReal.coe_zero])), zero_mul, EReal.coe_zero, roundVal_zero]
  · have h1 : ¬ g.isZero = true := fun h => by
      have := hz.mp h; rw [hg] at this; norm_num at this
    have h2 : ¬ g.isNegative = true := fun h => by have := hs.1 h; norm_num at this
    rw [ite_eq_right h1, ite_eq_right h2, hf, one_mul]
  · have h1 : ¬ g.isZero = true := fun h => by
      have := hz.mp h; rw [hg] at this
      have : (-1 : ℝ) = 0 := by exact_mod_cast Option.some.inj this
      norm_num at this
    have h2 : g.isNegative = true := by
      by_contra h; have := hs.2 (by simpa using h); norm_num at this
    rw [ite_eq_right h1, ite_eq_left h2, neg_one_mul, roundVal_neg, ← hf]

/-- The cosine and sine of an integer number of quarter turns. -/
theorem cosSin_int (sn : Bool) (n : ℤ) : cosSin sn (Real.pi / 2 * n) = 0 ∨ cosSin sn (Real.pi / 2 * n) = 1 ∨
    cosSin sn (Real.pi / 2 * n) = -1 := by
  have h : ((cosSin false (Real.pi / 2 * n) : ℝ) : ℂ) + (cosSin true (Real.pi / 2 * n) : ℝ) * Complex.I
      = Complex.I ^ n := by
    have := Complex.exp_mul_I ((Real.pi / 2 * n : ℝ) : ℂ)
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at this
    unfold cosSin
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← this, show ((Real.pi / 2 * n : ℝ) : ℂ) * Complex.I = (n : ℂ) * (Real.pi / 2 * Complex.I) by push_cast; ring,
      Complex.exp_intCast_mul, Complex.exp_pi_div_two_mul_I]
  have hp : cosSin sn (Real.pi / 2 * n) = partOf sn (Complex.I ^ n) := by
    rw [← h]; cases sn <;> simp [partOf]
  rw [hp, ← Int.emod_add_mul_ediv n 4, zpow_add₀ Complex.I_ne_zero, zpow_mul,
    show Complex.I ^ (4 : ℤ) = 1 by rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, Complex.I_pow_four],
    one_zpow, mul_one]
  have h1 := Int.emod_nonneg n (show (4 : ℤ) ≠ 0 by norm_num)
  have h2 := Int.emod_lt_of_pos n (show (0 : ℤ) < 4 by norm_num)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n % 4 = m := ⟨(n % 4).toNat, by omega⟩
  rw [hm, zpow_natCast]
  have h3 : m < 4 := by omega
  interval_cases m <;> cases sn <;> simp [partOf, pow_succ]

/-- A quarter turn by an integer is exact. -/
theorem quarterTurn_int (sn : Bool) {x : AzBigExpFloat} (hx : x.isFinite = true) {n : ℤ} (hn : fval x = n) :
    (quarterTurn sn x).1.toVal = some ((cosSin sn (Real.pi / 2 * n) : ℝ) : EReal) := by
  rw [quarterTurn_eq sn hx, hn]
  have hm : ((cosSin sn (Real.pi / 2 * n) : ℝ) : EReal) ∈ floatSet 2 := by
    have h1 := mem_floatSet_mul_zpow 2 0 0 (by norm_num)
    have h2 := mem_floatSet_mul_zpow 2 1 0 (by norm_num)
    have h3 := mem_floatSet_mul_zpow 2 (-1) 0 (by norm_num)
    simp only [zpow_zero, mul_one] at h1 h2 h3
    push_cast at h1 h2 h3
    rcases cosSin_int sn n with h | h | h <;> rw [h] <;> assumption
  exact (roundVal_of_mem 2 .Nearest _ hm).1

/-- `x ^ u` for a real `x ≠ 0` and an integer `u`. -/
theorem pow_float_integer {x u : AzBigExpFloat} (hx : x.isFinite = true) (h0 : fval x ≠ 0)
    (hu : u.isFinite = true) {n : ℤ} (hn : fval u = n) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    powPrecRound x u p mode = roundVal p mode (some ((fval x ^ n : ℝ) : EReal)) := by
  rw [powPrecRound_eq, toVal_of_isFinite hx, toVal_of_isFinite hu, hn]
  have hne : ¬ (some ((fval x : ℝ) : EReal) = some 0 ∧
      ∃ b, some ((n : ℝ) : EReal) = some b ∧ Spec.IsNegOddInt b) := fun h => by
    exact h0 (by exact_mod_cast Option.some.inj h.1)
  unfold Spec.nanIf
  rw [ite_eq_right hne]
  unfold Spec.pow
  split_ifs with h1 h2
  · have : n = 0 := by exact_mod_cast Option.some.inj h1
    rw [this, zpow_zero, EReal.coe_one]
  · have : fval x = 1 := by exact_mod_cast Option.some.inj h2
    rw [this, one_zpow, EReal.coe_one]
  · congr 1
    show Spec.powVal _ _ = _
    rw [Spec.powVal_coe, ite_eq_right (EReal.coe_ne_top _), ite_eq_right (EReal.coe_ne_bot _),
      ite_eq_right (by exact_mod_cast h0), ite_eq_left (Or.inr ⟨n, rfl⟩), EReal.toReal_coe,
      Real.rpow_intCast]

/-- `x ^ n` for a real `x ≠ 0`. -/
theorem pow_float_int {x : AzBigExpFloat} (hx : x.isFinite = true) (h0 : fval x ≠ 0) (n : AzInt) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    powPrecRound x (ofAzInt n) p mode = roundVal p mode (some ((fval x ^ n.toInt : ℝ) : EReal)) :=
  pow_float_integer hx h0 (isFinite_of_toVal_coe (toVal_ofAzInt n)) (fval_of_toVal_coe (toVal_ofAzInt n)) p mode

/-- `ε` with `b = ε a` for `|a| = |b|`, as an integer. -/
def diagSign (a b : AzBigExpFloat) : ℤ := if a.isNegative = b.isNegative then 1 else -1

/-- The part of `i^(εh) (1 + εi)^r`, `r ∈ {0, 1}`, which is `0`, `1` or `−1`. -/
def diagCoeff (sn : Bool) (ε h r : ℤ) : AzBigExpFloat :=
  let q := ofAzInt (AzInt.ofInt (ε * h))
  let g := (quarterTurn sn q).1
  if r = 0 then g
  else exactAdd g (exactMul (ofAzInt (AzInt.ofInt (if sn then ε else -ε))) (quarterTurn (!sn) q).1)

theorem I_zpow_part (sn : Bool) (n : ℤ) : partOf sn (Complex.I ^ n) = cosSin sn (Real.pi / 2 * n) := by
  have h : ((cosSin false (Real.pi / 2 * n) : ℝ) : ℂ) + (cosSin true (Real.pi / 2 * n) : ℝ) * Complex.I
      = Complex.I ^ n := by
    have := Complex.exp_mul_I ((Real.pi / 2 * n : ℝ) : ℂ)
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at this
    unfold cosSin
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← this, show ((Real.pi / 2 * n : ℝ) : ℂ) * Complex.I = (n : ℂ) * (Real.pi / 2 * Complex.I) by push_cast; ring,
      Complex.exp_intCast_mul, Complex.exp_pi_div_two_mul_I]
  rw [← h]; cases sn <;> simp [partOf]

theorem diagCoeff_spec (sn : Bool) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (h : ℤ) {r : ℤ} (hr : r = 0 ∨ r = 1) :
    ∃ c : ℝ, (diagCoeff sn ε h r).toVal = some (c : EReal) ∧ (c = 0 ∨ c = 1 ∨ c = -1) ∧
      c = partOf sn (Complex.I ^ (ε * h) * (1 + (ε : ℂ) * Complex.I) ^ r) := by
  have hq := toVal_ofAzInt (AzInt.ofInt (ε * h))
  rw [AzInt.toInt_ofInt] at hq
  have g1 := quarterTurn_int sn (isFinite_of_toVal_coe hq) (fval_of_toVal_coe hq)
  have g2 := quarterTurn_int (!sn) (isFinite_of_toVal_coe hq) (fval_of_toVal_coe hq)
  unfold diagCoeff
  dsimp only
  rcases hr with rfl | rfl
  · rw [ite_eq_left rfl]
    exact ⟨_, g1, cosSin_int sn _, by rw [zpow_zero, mul_one, I_zpow_part]⟩
  · rw [ite_eq_right one_ne_zero]
    have he := toVal_ofAzInt (AzInt.ofInt (if sn then ε else -ε))
    rw [AzInt.toInt_ofInt] at he
    have hm := toVal_exactMul_coe he g2
    have hs := toVal_exactAdd (isFinite_of_toVal_coe g1) (isFinite_of_toVal_coe hm)
    rw [fval_of_toVal_coe g1, fval_of_toVal_coe hm] at hs
    refine ⟨_, hs, ?_, ?_⟩
    · -- exactly one of the cosine and the sine is not `0`
      have h1 := cosSin_int sn (ε * h)
      have h2 := cosSin_int (!sn) (ε * h)
      have h3 : cosSin sn (Real.pi / 2 * (ε * h : ℤ)) ^ 2 + cosSin (!sn) (Real.pi / 2 * (ε * h : ℤ)) ^ 2 = 1 := by
        cases sn
        · simp [cosSin]
        · simp [cosSin]
      have h4 : (((if sn then ε else -ε : ℤ)) : ℝ) = 1 ∨ (((if sn then ε else -ε : ℤ)) : ℝ) = -1 := by
        rcases hε with rfl | rfl <;> cases sn <;> simp
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rw [h1, h2] at h3 ⊢ <;>
        rcases h4 with h4 | h4 <;> rw [h4] <;> first | (norm_num at h3; done) | norm_num
    · rw [zpow_one, mul_add, mul_one, ← I_zpow_part, ← I_zpow_part]
      cases sn <;> simp [partOf] <;> ring

theorem diagSign_cases (a b : AzBigExpFloat) : diagSign a b = 1 ∨ diagSign a b = -1 := by
  unfold diagSign; split_ifs <;> simp

/-- A part of `(a + bi)^n` for `|a| = |b| ≠ 0`. -/
def powDiagPart (sn : Bool) (a b : AzBigExpFloat) (n : AzInt) (p : ℕ) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  let h := n.toInt / 2
  let r := signTimes (diagCoeff sn (diagSign a b) h (n.toInt % 2)) (powPrecRound a (ofAzInt n) p) mode
  (r.1 <<< AzInt.ofInt h, r.2)

theorem powDiagPart_eq (sn : Bool) (ha : a.isFinite = true) (hb : b.isFinite = true) (h0 : fval a ≠ 0)
    (hab : |fval a| = |fval b|) (n : AzInt) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    powDiagPart sn a b n p mode = roundVal p mode (some ((partOf sn (cval a b ^ n.toInt) : ℝ) : EReal)) := by
  have hε : fval b = diagSign a b * fval a := by
    have sa := toVal_sign_of_isNegative (toVal_of_isFinite ha)
    have sb := toVal_sign_of_isNegative (toVal_of_isFinite hb)
    unfold diagSign
    cases h1 : a.isNegative <;> cases h2 : b.isNegative
    · rw [abs_of_nonneg (sa.2 h1), abs_of_nonneg (sb.2 h2)] at hab; simp [hab]
    · rw [abs_of_nonneg (sa.2 h1), abs_of_neg (sb.1 h2)] at hab; simp [hab]
    · rw [abs_of_neg (sa.1 h1), abs_of_nonneg (sb.2 h2)] at hab; simp [← hab]
    · rw [abs_of_neg (sa.1 h1), abs_of_neg (sb.1 h2)] at hab; simp; linarith
  have hr : n.toInt % 2 = 0 ∨ n.toInt % 2 = 1 := Int.emod_two_eq_zero_or_one _
  obtain ⟨c, hc, hc1, hc2⟩ := diagCoeff_spec sn (diagSign_cases a b) (n.toInt / 2) hr
  unfold powDiagPart
  dsimp only
  rw [signTimes_eq hc hc1 (fun m => pow_float_int ha h0 n p m)]
  have hsh := roundVal_mul_two_zpow p mode (c * fval a ^ n.toInt) (AzInt.ofInt (n.toInt / 2))
  rw [AzInt.toInt_ofInt] at hsh
  rw [← hsh]
  congr 4
  -- the value
  have hsq : (1 + (diagSign a b : ℂ) * Complex.I) ^ (2 : ℤ) = 2 * Complex.I ^ diagSign a b := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    rcases diagSign_cases a b with h | h <;> rw [h]
    · rw [zpow_one]; push_cast; linear_combination Complex.I_mul_I
    · rw [zpow_neg_one, Complex.inv_I]; push_cast; linear_combination Complex.I_mul_I
  have hne : (1 + (diagSign a b : ℂ) * Complex.I) ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
  have hz : cval a b ^ n.toInt = ((fval a ^ n.toInt * 2 ^ (n.toInt / 2) : ℝ) : ℂ)
      * (Complex.I ^ (diagSign a b * (n.toInt / 2)) * (1 + (diagSign a b : ℂ) * Complex.I) ^ (n.toInt % 2)) := by
    have e : cval a b = (fval a : ℂ) * (1 + (diagSign a b : ℂ) * Complex.I) := by
      unfold cval; rw [hε]; push_cast; ring
    rw [e, mul_zpow]
    have e2 : (1 + (diagSign a b : ℂ) * Complex.I) ^ n.toInt
        = (2 * Complex.I ^ diagSign a b) ^ (n.toInt / 2) * (1 + (diagSign a b : ℂ) * Complex.I) ^ (n.toInt % 2) := by
      rw [← hsq, ← zpow_mul, ← zpow_add₀ hne, Int.mul_ediv_add_emod]
    rw [e2, mul_zpow, ← zpow_mul]
    push_cast; ring
  rw [hz]
  have hp : ∀ (r : ℝ) (w : ℂ), partOf sn ((r : ℂ) * w) = r * partOf sn w := fun r w => by
    unfold partOf; rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]; cases sn <;> rfl
  rw [hp, ← hc2]; ring

/-! ### All integers -/

theorem cpowVal_real (sn : Bool) (a b u : AzBigExpFloat) :
    cpowVal sn a b u zero = partOf sn (cval a b ^ ((fval u : ℝ) : ℂ)) := by
  have e1 : (⟨fval u, fval zero⟩ : ℂ) = ((fval u : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [show fval zero = 0 from rfl]
  have e2 : (⟨fval a, fval b⟩ : ℂ) = cval a b := by unfold cval; apply Complex.ext <;> simp
  unfold cpowVal
  rw [e1, e2]

theorem zivLoopOpt_some {p : ℕ} [NeZero p] {mode : RoundingMode} {approx : ℕ → Roundable × Roundable} {x : ℝ}
    (h : ∀ w, 64 ≤ w → IsBracket (approx w) x) : ∀ (fuel w : ℕ), 64 ≤ w → ∀ r,
      zivLoopOpt approx p mode fuel w = some r → r = roundVal p mode (some (x : EReal)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro w hw r hr
    unfold zivLoopOpt at hr
    split at hr
    · next q hq =>
      obtain ⟨lv, hv, h1, h2, h3, h4⟩ := h w hw
      rw [Option.some.injEq] at hr
      rw [← hr]
      exact roundingPossible_eq p mode h1 h2 h3.le h4 (fun e => absurd e h3.ne) hq
    · simp at hr
  | succ fuel ih =>
    intro w hw r hr
    unfold zivLoopOpt at hr
    split at hr
    · next q hq =>
      obtain ⟨lv, hv, h1, h2, h3, h4⟩ := h w hw
      rw [Option.some.injEq] at hr
      rw [← hr]
      exact roundingPossible_eq p mode h1 h2 h3.le h4 (fun e => absurd e h3.ne) hq
    · exact ih (2 * w) (by omega) r hr

/-- A part of `(a + bi) ^ n` for an integer `n`, rounded to precision `p` with `mode`, and the comparison with the
exact value. -/
def powIntPart (sn : Bool) (a b : AzBigExpFloat) (n : AzInt) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if b.isZero then (if sn then (zero, .eq) else powPrecRound a (ofAzInt n) p mode)
  else if a.isZero then signTimes (quarterTurn sn (ofAzInt n)).1 (powPrecRound b (ofAzInt n) p) mode
  else if eqIEEE a.abs b.abs then powDiagPart sn a b n p mode
  else if n.abs.toNat ≤ p + 64 then powSumPart sn a b n p mode
  else
    let bits := n.abs.toNat * (a.precision?.getD 1 + b.precision?.getD 1)
    match zivLoopOpt (cpowApprox sn p mode a b (ofAzInt n) zero (axisSeriesAlt sn p a b (ofAzInt n))) p mode (Nat.log2 bits)
        (p + zivGuardBits) with
    | some r => r
    | none => powSumPart sn a b n p mode

theorem powIntPart_eq (sn : Bool) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h0 : fval a ≠ 0 ∨ fval b ≠ 0) (n : AzInt) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    powIntPart sn a b n p mode = roundVal p mode (some ((partOf sn (cval a b ^ n.toInt) : ℝ) : EReal)) := by
  have hz : ∀ {x : AzBigExpFloat}, x.isFinite = true → x.isZero = true → fval x = 0 := fun {x} _ h => by
    cases x <;> simp [isZero] at h; rfl
  have hp : ∀ (r : ℝ) (w : ℂ), partOf sn ((r : ℂ) * w) = r * partOf sn w := fun r w => by
    unfold partOf; rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]; cases sn <;> rfl
  unfold powIntPart
  split_ifs with h1 h2 h3 h4 h5
  · have e : cval a b ^ n.toInt = ((fval a ^ n.toInt : ℝ) : ℂ) := by
      unfold cval; rw [hz hb h1]; push_cast; simp
    rw [e, partOf, ite_eq_left h2, Complex.ofReal_im, EReal.coe_zero, roundVal_zero]
  · have e : cval a b ^ n.toInt = ((fval a ^ n.toInt : ℝ) : ℂ) := by
      unfold cval; rw [hz hb h1]; push_cast; simp
    rw [e, partOf, ite_eq_right h2, Complex.ofReal_re]
    exact pow_float_int ha (h0.resolve_right (not_not.mpr (hz hb h1))) n p mode
  · have hb0 := h0.resolve_left (not_not.mpr (hz ha h3))
    have hn := toVal_ofAzInt n
    rw [signTimes_eq (quarterTurn_int sn (isFinite_of_toVal_coe hn) (fval_of_toVal_coe hn)) (cosSin_int sn _)
      (fun m => pow_float_int hb hb0 n p m)]
    congr 4
    have e : cval a b ^ n.toInt = ((fval b ^ n.toInt : ℝ) : ℂ) * Complex.I ^ n.toInt := by
      unfold cval; rw [hz ha h3, Complex.ofReal_zero, zero_add, mul_zpow]; push_cast; rfl
    rw [e, hp, I_zpow_part]; ring
  · have hab : |fval a| = |fval b| := by
      obtain ⟨x, e1, e2⟩ := (eqIEEE_iff _ _).mp h4
      rw [toVal_abs_of_isFinite ha] at e1
      rw [toVal_abs_of_isFinite hb] at e2
      exact_mod_cast (Option.some.inj e1).trans (Option.some.inj e2).symm
    refine powDiagPart_eq sn ha hb (fun h => ?_) hab n p mode
    rw [h, abs_zero] at hab
    rcases h0 with h' | h'
    · exact h' h
    · exact h' (abs_eq_zero.mp hab.symm)
  · exact powSumPart_eq sn ha hb h0 n p mode
  · dsimp only
    split
    · next r hr =>
      have hn := toVal_ofAzInt n
      refine (zivLoopOpt_some (x := cpowVal sn a b (ofAzInt n) zero) (fun w hw => cpowApprox_spec sn p mode ha hb h0
        (isFinite_of_toVal_coe hn) rfl hw fun q hq => by
          rw [cpowVal_real]; exact axisSeriesAlt_spec sn p ha hb (isFinite_of_toVal_coe hn) hq)
        _ _ (by unfold zivGuardBits; omega) r hr).trans ?_
      congr 4
      unfold cpowVal
      rw [fval_of_toVal_coe hn, show fval zero = 0 from rfl]
      have e1 : (⟨(n.toInt : ℝ), 0⟩ : ℂ) = (n.toInt : ℂ) := by apply Complex.ext <;> simp
      have e2 : (⟨fval a, fval b⟩ : ℂ) = cval a b := by unfold cval; apply Complex.ext <;> simp
      rw [e1, e2, Complex.cpow_intCast]
    · exact powSumPart_eq sn ha hb h0 n p mode

end Azurite.AzBigExpFloat
