/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.LambertWLoop
public import Azurite.AzComplexBigExpFloat.LambertWSeries
public import Azurite.AzComplexBigExpFloat.LambertWSolve
public import Azurite.AzComplexBigExpFloat.InvTrig
public import Azurite.AzBigExpFloat.LambertW
public import Azurite.AzBigExpFloat.Equiv.LambertW

@[expose] public section

/-!
# The complex Lambert `W` function

`lambertWPrecRound z k` is the branch `W_k(z)` of DLMF §4.13, for any integer `k`: the solution `w` of `w e^w = z` with
`w + ln w = ln z + 2πik` (except for the real values of `W₋₁`).  `lambertWGaussianRatPrecRound` is the same for a Gaussian rational.  The
two parts are rounded independently, each once, with the comparisons with the exact values.

**Computation.**  Let `β = arg z + 2πk`.  `W_k(z)` is in the upper half-plane for `β > 0` and in the lower one for `β < 0`, except for
the real values: `W₀(x)` for `x ≥ −1/e` and `W₋₁(x)` for `−1/e < x < 0`, which are those of the real functions.  The lower half-plane is
reduced to the upper one by conjugation (`lamLower`).  There the parts come from `LambertWParts.lean`, with the series of
`LambertWSeries.lean` for the principal branch and a tiny float `z`.

**Branch cuts.**  Zeros have no signs here, and `arg z ∈ (−π, π]`, so the numbers on the negative axis go with the upper side:
`W₋₁(x)` is real for `−1/e < x < 0`, and `W₁(x)` is not.

**Special values**, for `θ = arg z`, a multiple of `π/4`:

* `W₀(0) = 0`, and `W_k(0) = −∞ + (2k − sgn k)π i` for `k ≠ 0`, the limit for `z → 0` along the positive axis.  (DLMF does not define it.)
* `W_k(z) = +∞ + (θ + 2πk) i` if a part of `z` is infinite and none is `NaN`; `+∞ + NaN i` if the other part is `NaN`;
* `NaN + NaN i` for any other `z` with a `NaN` part.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-! ### Multiples of `π/4` -/

theorem quarterPi_eCv (J : AzInt) : ECv (linEncl (.ofAzInt J) .zero (lamNat 4) piBracket (fun _ => (.zero, .zero))) (J.toInt * Real.pi / 4) := by
  have := ECv.lin (toVal_ofAzInt J) toVal_zero_coe (toVal_lamNat 4) (by norm_num) piBracket_eCv (ECv.exact toVal_zero_coe)
  simpa using this

theorem irrational_quarterPi {J : AzInt} (h : J ≠ 0) : Irrational (J.toInt * Real.pi / 4) := by
  have h0 : J.toInt ≠ 0 := fun h' => h (AzInt.toInt_injective (by rw [h', AzInt.toInt_zero]))
  have := (irrational_pi.intCast_mul h0).div_natCast (m := 4) (by norm_num)
  simpa using this

/-- `Jπ/4`. -/
def quarterPiRound (J : AzInt) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if h : J = 0 then (.zero, .eq)
  else altLoop (linEncl (.ofAzInt J) .zero (lamNat 4) piBracket (fun _ => (.zero, .zero))) (fun _ => none) p mode
    (altLoop_exists (quarterPi_eCv J) (irrational_quarterPi h) _ p mode)

/-- `4 arg z/π` for `z = a + bi` with an infinite or a zero part in the right place: for `z` on an axis or on a diagonal. -/
def octant (a b : AzBigExpFloat) : AzInt :=
  if b.isInfinite then
    let j : ℤ := if a.isInfinite then (if a.isNegative then 3 else 1) else 2
    .ofInt (if b.isNegative then -j else j)
  else if a.isNegative then .ofInt (if b.isNegative then -4 else 4) else 0

/-! ### Finite numbers -/

/-- The enclosures of `arg z + 2πk`. -/
def lamB (a b : AzBigExpFloat) (k : AzInt) (W : ℕ) : Encl :=
  linEncl AzBigExpFloat.one (.ofAzInt (k + k)) AzBigExpFloat.one (argEncl a b) piBracket (W + k.abs.size + 8)

/-- The argument `β = arg z + 2πk` of `z = (a + bi)/d` is positive, and `W_k(z)` is not real. -/
def LamUpper (a b d : AzBigExpFloat) (k : AzInt) : Prop :=
  ∃ x y D : ℝ, LamArgs a b d x y D ∧ (⟨x, y⟩ : ℂ) ≠ 0 ∧ 0 < Complex.arg ⟨x, y⟩ + 2 * Real.pi * k.toInt ∧
    (Complex.arg ⟨x, y⟩ + 2 * Real.pi * k.toInt ≠ Real.pi ∨ -1 < Real.log ‖(⟨x, y⟩ : ℂ)‖)

theorem lamB_eCv {a b d : AzBigExpFloat} {x y D : ℝ} (h : LamArgs a b d x y D) (hz : (⟨x, y⟩ : ℂ) ≠ 0) (k : AzInt) :
    ECv (lamB a b k) (Complex.arg ⟨x, y⟩ + 2 * Real.pi * k.toInt) := by
  have ha := fval_of_toVal_coe h.ha
  have hb := fval_of_toVal_coe h.hb
  have hD := h.h0
  have h0 : fval a ≠ 0 ∨ fval b ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [ha, hb] at hc
    refine hz (Complex.ext ?_ ?_)
    · simpa [hD.ne'] using hc.1
    · simpa [hD.ne'] using hc.2
  have hA := argEncl_eCv (isFinite_of_toVal_coe h.ha) (isFinite_of_toVal_coe h.hb) h0
  have e : (⟨fval a, fval b⟩ : ℂ) = (D : ℂ) * ⟨x, y⟩ := by rw [ha, hb]; apply Complex.ext <;> simp
  rw [e, Complex.arg_ofReal_mul hD _] at hA
  have := ECv.lin toVal_one' (toVal_ofAzInt (k + k)) toVal_one' one_pos hA piBracket_eCv
  rw [show (1 * Complex.arg ⟨x, y⟩ + ((k + k).toInt : ℝ) * Real.pi) / 1 = Complex.arg ⟨x, y⟩ + 2 * Real.pi * k.toInt by
    rw [AzInt.toInt_add]; push_cast; ring] at this
  obtain ⟨ε, hε, h1⟩ := this
  refine ⟨fun W => ε (W + k.abs.size + 8), ?_, fun W hW => h1 _ (by omega)⟩
  exact hε.comp (Filter.tendsto_atTop_mono (fun W => (by omega : W ≤ W + k.abs.size + 8)) Filter.tendsto_id)

theorem LamUpper.data {a b d : AzBigExpFloat} {k : AzInt} (h : LamUpper a b d k) :
    ∃ x y D β w, LamData a b d (lamB a b k) x y D β w := by
  obtain ⟨x, y, D, h1, h2, h3, h4⟩ := h
  exact ⟨x, y, D, _, _, h1, lamPt_lambertW h2 k.toInt h3 h4, lamB_eCv h1 h2 k⟩

/-- A part of `W_k(z)`, `z = (a + bi)/d`, in the upper half-plane. -/
def lamUpperRound (im : Bool) (a b d : AzBigExpFloat) (k : AzInt) (h : LamUpper a b d k) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  lamPartRound im a b d (lamB a b k) (fun W => if k = 0 && eqIEEE d AzBigExpFloat.one then lamSeries? im a b W else none)
    (fun W => lamPropose a b d (lamB a b k 64).1 k W) h.data p mode

/-- The branch of the conjugate: `W_k(z)` is the conjugate of `W_{k'}(conj z)` for `z = a + bi`, where the negative axis stays on the
upper side. -/
def conjBranch (a b : AzBigExpFloat) (k : AzInt) : AzInt := if b.isZero && a.isNegative then -k - 1 else -k

/-- Is `W_k(z)` in the upper half-plane?  `above` tells for a real `z` whether `z ≥ −1/e`. -/
def isLamUpper (a b : AzBigExpFloat) (above : Bool) (k : AzInt) : Bool :=
  decide (0 < k) || (decide (k = 0) && (b.isPositive || (b.isZero && a.isNegative && !above)))

/-- What is known about the arguments: `z = x + yi = (a + bi)/d ≠ 0`, and `above` tells for a real `z < 0` whether `x ≥ −1/e`. -/
def LamInput (a b d : AzBigExpFloat) (above : Bool) (x y D : ℝ) : Prop :=
  LamArgs a b d x y D ∧ (⟨x, y⟩ : ℂ) ≠ 0 ∧ (y = 0 → x < 0 → (above = true ↔ -Real.exp (-1) ≤ x))

theorem _root_.Azurite.AzBigExpFloat.LamArgs.neg {a b d : AzBigExpFloat} {x y D : ℝ} (h : LamArgs a b d x y D) : LamArgs a (-b) d x (-y) D :=
  ⟨h.h0, h.ha, by rw [toVal_neg_of_coe h.hb]; congr 2; ring, h.hd⟩

theorem LamInput.neg {a b d : AzBigExpFloat} {above : Bool} {x y D : ℝ} (h : LamInput a b d above x y D) : LamInput a (-b) d above x (-y) D := by
  refine ⟨h.1.neg, fun hc => h.2.1 ?_, fun hy => h.2.2 (neg_eq_zero.mp hy)⟩
  have h1 := congrArg Complex.re hc
  have h2 := congrArg Complex.im hc
  simp only [Complex.zero_re, Complex.zero_im, neg_eq_zero] at h1 h2
  exact Complex.ext h1 h2

/-- The signs of the parts. -/
theorem lam_signs {b : AzBigExpFloat} {y D : ℝ} (hD : 0 < D) (hb : b.toVal = some ((D * y : ℝ) : EReal)) :
    (b.isPositive = true ↔ 0 < y) ∧ (b.isNegative = true ↔ y < 0) ∧ (b.isZero = true ↔ y = 0) := by
  have h1 := toVal_sign_of_isNegative hb
  have hy : (0 < D * y ↔ 0 < y) ∧ (D * y < 0 ↔ y < 0) ∧ (D * y = 0 ↔ y = 0) :=
    ⟨mul_pos_iff_of_pos_left hD, ⟨fun h => by by_contra hc; exact absurd (mul_nonneg hD.le (not_lt.mp hc)) (not_le.mpr h),
      fun h => mul_neg_of_pos_of_neg hD h⟩, by simp [hD.ne']⟩
  rw [← hy.1, ← hy.2.1, ← hy.2.2]
  have hz := isZero_iff_toVal b
  rw [hb, Option.some.injEq, show ((0 : EReal)) = ((0 : ℝ) : EReal) from rfl, EReal.coe_eq_coe_iff] at hz
  refine ⟨?_, ⟨h1.1, fun h => ?_⟩, hz⟩
  · obtain ⟨p1, p2⟩ := toVal_sign_of_isPositive hb
    exact ⟨p1, fun h => by by_contra hc; linarith [p2 (by simpa using hc)]⟩
  · by_contra hc
    linarith [h1.2 (by simpa using hc)]

theorem azInt_pos_iff (k : AzInt) : 0 < k ↔ 0 < k.toInt := by
  rw [← not_le, AzInt.le_iff_toInt_le, AzInt.toInt_zero, not_le]

theorem azInt_eq_zero_iff (k : AzInt) : k = 0 ↔ k.toInt = 0 :=
  ⟨fun h => by rw [h, AzInt.toInt_zero], fun h => AzInt.toInt_injective (by rw [h, AzInt.toInt_zero])⟩

theorem isLamUpper_iff {a b d : AzBigExpFloat} {above : Bool} {x y D : ℝ} (h : LamInput a b d above x y D) (k : AzInt) :
    isLamUpper a b above k = true ↔ 0 < k.toInt ∨ k.toInt = 0 ∧ (0 < y ∨ y = 0 ∧ x < -Real.exp (-1)) := by
  obtain ⟨h1, -, h3⟩ := h
  obtain ⟨a1, a2, a3⟩ := lam_signs h1.h0 h1.ha
  obtain ⟨b1, b2, b3⟩ := lam_signs h1.h0 h1.hb
  have hx : (y = 0 ∧ x < 0 ∧ ¬above = true) ↔ (y = 0 ∧ x < -Real.exp (-1)) := by
    constructor
    · rintro ⟨hy, hx0, ha⟩
      rw [h3 hy hx0, not_le] at ha
      exact ⟨hy, ha⟩
    · rintro ⟨hy, hx⟩
      have hx0 : x < 0 := hx.trans (by linarith [Real.exp_pos (-1)])
      exact ⟨hy, hx0, by rw [h3 hy hx0, not_le]; exact hx⟩
  unfold isLamUpper
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
    azInt_pos_iff, azInt_eq_zero_iff, b1, b3, a2, Bool.not_eq_true', ← Bool.not_eq_true, and_assoc, hx]

theorem lamUpper_of {a b d : AzBigExpFloat} {above : Bool} {k : AzInt} (h : ∃ x y D, LamInput a b d above x y D)
    (hu : isLamUpper a b above k = true) : LamUpper a b d k := by
  obtain ⟨x, y, D, h⟩ := h
  have hp := Real.pi_pos
  have h1 := Complex.neg_pi_lt_arg ⟨x, y⟩
  refine ⟨x, y, D, h.1, h.2.1, ?_⟩
  rcases (isLamUpper_iff h k).mp hu with hk | ⟨hk, hy | ⟨hy, hx⟩⟩
  · have hk1 : (1 : ℝ) ≤ k.toInt := by exact_mod_cast hk
    have h2 : 2 * Real.pi ≤ 2 * Real.pi * k.toInt := by nlinarith
    exact ⟨by linarith, Or.inl (by linarith)⟩
  · obtain ⟨g1, g2⟩ := DLMF.arg_mem_Ioo_of_im_pos (y := ⟨x, y⟩) hy
    rw [hk, Int.cast_zero, mul_zero, add_zero]
    exact ⟨g1, Or.inl g2.ne⟩
  · have hx0 : x < 0 := hx.trans (by linarith [Real.exp_pos (-1)])
    have ha : Complex.arg ⟨x, y⟩ = Real.pi := Complex.arg_eq_pi_iff.mpr ⟨hx0, hy⟩
    rw [hk, Int.cast_zero, mul_zero, add_zero, ha]
    refine ⟨hp, Or.inr ?_⟩
    have hn : ‖(⟨x, y⟩ : ℂ)‖ = -x := by
      rw [show (⟨x, y⟩ : ℂ) = (x : ℂ) from Complex.ext rfl (by simp [hy]), Complex.norm_real, Real.norm_eq_abs, abs_of_neg hx0]
    rw [hn, Real.lt_log_iff_exp_lt (by linarith)]
    linarith

/-- A part of `W_k(z)` for `z = (a + bi)/d ≠ 0`; `real` is the value if it is real. -/
def lamPart (im : Bool) (a b d : AzBigExpFloat) (above : Bool) (k : AzInt) (h : ∃ x y D, LamInput a b d above x y D)
    (real : Unit → AzBigExpFloat × Ordering) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if h1 : isLamUpper a b above k = true then lamUpperRound im a b d k (lamUpper_of h h1) p mode
  else if h2 : isLamUpper a (-b) above (conjBranch a b k) = true then
    signedBy im (lamUpperRound im a (-b) d (conjBranch a b k)
      (lamUpper_of (h.elim fun x h => h.elim fun y h => h.elim fun D h => ⟨x, -y, D, h.neg⟩) h2) p) mode
  else if im then (.zero, .eq) else real ()

/-- Is `a ≥ −1/e`?  Only tested if `a < 0` and `real`. -/
def aboveBranch (real : Bool) (a : AzBigExpFloat) : Bool := !(real && a.isNegative) || !(lambertW0PrecRound a 1 .Nearest).1.isNaN

theorem aboveBranch_iff {a : AzBigExpFloat} {x : ℝ} (ha : a.toVal = some (x : EReal)) (hx : x < 0) :
    aboveBranch true a = true ↔ -Real.exp (-1) ≤ x := by
  have hs : a.isNegative = true := by
    by_contra hc
    linarith [(toVal_sign_of_isNegative ha).2 (by simpa using hc)]
  have hN : ∀ {t : AzBigExpFloat}, t.isNaN = true ↔ t.toVal = none := fun {t} => by
    cases t with
    | nan => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | infinity s => cases s <;> exact ⟨fun h => absurd h Bool.false_ne_true, fun h => by simp at h⟩
    | zero => exact ⟨fun h => absurd h Bool.false_ne_true, fun h => by simp at h⟩
    | finite s e q m hv => exact ⟨fun h => absurd h Bool.false_ne_true, fun h => by simp at h⟩
  unfold aboveBranch
  rw [hs, Bool.true_and, Bool.not_true, Bool.false_or, lambertW0PrecRound_eq, liftVal, ha, Option.bind_some, Bool.not_eq_true', ← Bool.not_eq_true, hN]
  rcases lt_or_ge x (-Real.exp (-1)) with h | h
  · rw [Spec.lambertW0_coe_of_lt h, roundVal_none]
    simp [h]
  · rw [Spec.lambertW0_coe_of_le h]
    obtain ⟨v, hv, -⟩ := roundVal_nearest_abs 1 (DLMF.lambertW0 x)
    rw [hv]
    simp [h]

/-! ### Floats -/

theorem lamInput_float {a b : AzBigExpFloat} (ha : a.isFinite = true) (hb : b.isFinite = true) (h0 : (a.isZero && b.isZero) = false) :
    LamInput a b AzBigExpFloat.one (aboveBranch b.isZero a) (fval a) (fval b) 1 := by
  have h1 : LamArgs a b AzBigExpFloat.one (fval a) (fval b) 1 :=
    ⟨one_pos, by rw [one_mul]; exact toVal_of_isFinite ha, by rw [one_mul]; exact toVal_of_isFinite hb, toVal_one'⟩
  refine ⟨h1, fun hc => ?_, fun hy hx => ?_⟩
  swap
  · rw [(lam_signs one_pos h1.hb).2.2.mpr hy]; exact aboveBranch_iff (toVal_of_isFinite ha) hx
  have e1 := (lam_signs one_pos h1.ha).2.2.mpr (congrArg Complex.re hc)
  have e2 := (lam_signs one_pos h1.hb).2.2.mpr (congrArg Complex.im hc)
  rw [e1, e2] at h0
  exact absurd h0 (by simp)

/-- The sign of an integer. -/
def lamSgn (k : AzInt) : AzInt := if k = 0 then 0 else if 0 < k then 1 else -1

/-- A part of `W_k(a + bi)`. -/
def lambertWPart (im : Bool) (a b : AzBigExpFloat) (k : AzInt) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if h : a.isFinite = true ∧ b.isFinite = true then
    if h0 : (a.isZero && b.isZero) = false then
      lamPart im a b AzBigExpFloat.one (aboveBranch b.isZero a) k ⟨_, _, _, lamInput_float h.1 h.2 h0⟩
        (fun _ => if k = 0 then lambertW0PrecRound a p mode else lambertWm1PrecRound a p mode) p mode
    else if k = 0 then (.zero, .eq)
    else if im then quarterPiRound (AzInt.ofInt 8 * k - AzInt.ofInt 4 * lamSgn k) p mode else (.infinity false, .eq)
  else if a.isInfinite || b.isInfinite then
    if !im then (.infinity true, .eq)
    else if a.isNaN || b.isNaN then (.nan, .eq)
    else quarterPiRound (octant a b + AzInt.ofInt 8 * k) p mode
  else (.nan, .eq)

/-- **`W_k(z)`**, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def lambertWPrecRound (z : AzComplexBigExpFloat) (k : AzInt) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (lambertWPart false z.re z.im k pRe mRe) (lambertWPart true z.re z.im k pIm mIm)

/-! ### Gaussian rationals -/

/-- `a`, `b` and `d` with `w = (a + bi)/d`: with `d = 1` if the denominator is a power of two, otherwise the denominator. -/
def lamRatArgs (w : AzGaussianRat) : AzBigExpFloat × AzBigExpFloat × AzBigExpFloat :=
  let a := ofAzInt w.num.re
  let b := ofAzInt w.num.im
  let d := ofAzNat w.den
  let e := expOf d - 1
  if eqIEEE d (powerOf2 e) then (a <<< (-e), b <<< (-e), AzBigExpFloat.one) else (a, b, d)

theorem lamRatArgs_spec (w : AzGaussianRat) :
    ∃ D, LamArgs (lamRatArgs w).1 (lamRatArgs w).2.1 (lamRatArgs w).2.2 w.toComplex.re w.toComplex.im D := by
  have hd := den_pos w
  have ha : (ofAzInt w.num.re).toVal = some ((w.den.toNat * w.toComplex.re : ℝ) : EReal) := by
    rw [toVal_ofAzInt, toComplex_re_eq, mul_div_cancel₀ _ hd.ne']
  have hb : (ofAzInt w.num.im).toVal = some ((w.den.toNat * w.toComplex.im : ℝ) : EReal) := by
    rw [toVal_ofAzInt, toComplex_im_eq, mul_div_cancel₀ _ hd.ne']
  unfold lamRatArgs
  dsimp only
  split_ifs with h
  · obtain ⟨v, h1, h2⟩ := (eqIEEE_iff _ _).mp h
    rw [toVal_ofAzNat] at h1
    rw [toVal_powerOf2, ← h1, Option.some.injEq, EReal.coe_eq_coe_iff] at h2
    have hs := fun {t : AzBigExpFloat} {c : ℝ} (ht : t.toVal = some ((w.den.toNat * c : ℝ) : EReal)) =>
      toVal_shiftLeft_of_toVal ht (-(expOf (ofAzNat w.den) - 1))
    have e : ∀ c : ℝ, (w.den.toNat * c : ℝ) * 2 ^ (-(expOf (ofAzNat w.den) - 1)).toInt = 1 * c := fun c => by
      rw [AzInt.toInt_neg, zpow_neg, h2]
      field_simp
    exact ⟨1, one_pos, by rw [hs ha, e], by rw [hs hb, e], toVal_one'⟩
  · exact ⟨_, hd, ha, hb, toVal_ofAzNat _⟩

/-- Is the real part of `w` at least `−1/e`?  Only tested if `w` is real. -/
def aboveBranchRat (w : AzGaussianRat) : Bool := !decide (w.im.num = 0) || !(lambertW0RatPrecRound w.re 1 .Nearest).1.isNaN

theorem aboveBranchRat_iff {w : AzGaussianRat} (hw : w.toComplex.im = 0) : aboveBranchRat w = true ↔ -Real.exp (-1) ≤ w.toComplex.re := by
  have hi : w.im.num = 0 := by by_contra hc; exact im_ne_zero_of_num hc hw
  show _ ↔ -Real.exp (-1) ≤ ((AzRat.toRat w.re : ℚ) : ℝ)
  generalize hq : w.re = q
  have hN : ∀ {t : AzBigExpFloat}, t.isNaN = true ↔ t.toVal = none := fun {t} => by
    cases t with
    | nan => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | infinity s => cases s <;> exact ⟨fun h => absurd h Bool.false_ne_true, fun h => by simp at h⟩
    | zero => exact ⟨fun h => absurd h Bool.false_ne_true, fun h => by simp at h⟩
    | finite s e q m hv => exact ⟨fun h => absurd h Bool.false_ne_true, fun h => by simp at h⟩
  unfold aboveBranchRat
  rw [decide_eq_true hi, Bool.not_true, Bool.false_or, hq, lambertW0RatPrecRound_eq, Bool.not_eq_true', ← Bool.not_eq_true, hN]
  rcases lt_or_ge ((AzRat.toRat q : ℚ) : ℝ) (-Real.exp (-1)) with h | h
  · rw [Spec.lambertW0_coe_of_lt h, roundVal_none]
    simp [h]
  · rw [Spec.lambertW0_coe_of_le h]
    obtain ⟨v, hv, -⟩ := roundVal_nearest_abs 1 (DLMF.lambertW0 ((AzRat.toRat q : ℚ) : ℝ))
    rw [hv]
    simp [h]

theorem lamInput_rat {w : AzGaussianRat} (h0 : w ≠ 0) : ∃ x y D, LamInput (lamRatArgs w).1 (lamRatArgs w).2.1 (lamRatArgs w).2.2
    (aboveBranchRat w) x y D := by
  obtain ⟨D, h⟩ := lamRatArgs_spec w
  exact ⟨_, _, D, h, fun hc => h0 ((toComplex_eq_zero_iff w).mp hc), fun hy _ => aboveBranchRat_iff hy⟩

/-- A part of `W_k(w)`. -/
def lambertWRatPart (im : Bool) (w : AzGaussianRat) (k : AzInt) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if h0 : w = 0 then
    if k = 0 then (.zero, .eq)
    else if im then quarterPiRound (AzInt.ofInt 8 * k - AzInt.ofInt 4 * lamSgn k) p mode else (.infinity false, .eq)
  else lamPart im (lamRatArgs w).1 (lamRatArgs w).2.1 (lamRatArgs w).2.2 (aboveBranchRat w) k (lamInput_rat h0)
    (fun _ => if k = 0 then lambertW0RatPrecRound w.re p mode else lambertWm1RatPrecRound w.re p mode) p mode

/-- **`W_k(w)`** for a Gaussian rational `w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero
precision). -/
def lambertWGaussianRatPrecRound (w : AzGaussianRat) (k : AzInt) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (lambertWRatPart false w k pRe mRe) (lambertWRatPart true w k pIm mIm)

end Azurite.AzComplexBigExpFloat
