/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Equiv.ExpSeries
public import Azurite.AzBigExpFloat.Equiv.EnclConv
public import Azurite.AzBigExpFloat.Equiv.SinCosBracket
public import Azurite.AzBigExpFloat.Equiv.ExpApprox
public import Azurite.AzBigExpFloat.Equiv.BetaWidth
public import Azurite.Theory.Transcendental.ExpGaussian

@[expose] public section

/-!
# The parts of `e^z` and `e^z − 1` for finite `z = a + ib`, `b ≠ 0`

Three correctly rounded real functions of two floats `a` and `b ≠ 0`:

* `expRePrecRound a b`: `e^a cos b`;
* `expImPrecRound a b`: `e^a sin b`;
* `expM1RePrecRound a b`: `e^a cos b − 1`, the real part of `e^z − 1` (its imaginary part is that of
  `e^z`).

Each is a certified Ziv loop (no fuel): the values are irrational (`irrational_exp_mul_cos_rat`,
`irrational_exp_mul_sin_rat`).  A bracket is a float `c` plus an enclosure `A w` (`shiftApprox`); the
sum is never formed, only rounded, so a gap between the exponents of `c` and `A w` costs nothing.

* For a tiny `z` (`expIsSmall`), the enclosure is the series (`expSeriesEncl`): `e^a cos b` is `1` plus
  the terms from degree `1` on, `e^a sin b` is `b` plus the terms from degree `2` on, and
  `e^a cos b − 1` is the series from degree `1` on.  The enclosure has a small *relative* error, so
  the almost complete cancellation in `e^a cos b − 1` near `a = b²/2` is harmless.
* `e^a cos b − 1` can also be extremely close to a rounding boundary: for `a = 0` it is `−b²/2 + b⁴/24 − …`.
  So a `(p + 1)`-bit approximation `t` of it (`expM1ReBoundary`) is taken for `c`, and the enclosure is
  that of the difference from `t`, with a small error relative to the difference.
* Otherwise it is the product of the brackets of `e^a` and of `cos b` or `sin b`, with `c = 0`, or
  `c = −1` for `e^a cos b − 1`.
* If `a ≤ −(p + 70)` then `e^a cos b − 1` rounds like the same expression with `a` replaced by
  `−(p + 70)`: both values lie strictly between `−1` and the same neighbour (`expM1ReClamp`).
-/

namespace Azurite.AzBigExpFloat

open Filter Topology

/-! ### Convergent enclosures of any sign -/

/-- The enclosures `A w` contain `x` from `w = 64` on, and their widths tend to `0`. -/
def ECv (A : ℕ → Encl) (x : ℝ) : Prop :=
  ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ w, 64 ≤ w → IsEnclW (A w) x (ε w)

/-- The product of a nonnegative enclosure (clamped at `0`) and one of any sign. -/
def prodEncl (A B : ℕ → Encl) (w : ℕ) : Encl := enclMulNonnegSigned w (enclClamp0 (A w)) (B w)

theorem prodEncl_spec {a b : Encl} {x y δ ε : ℝ} (ha : IsEncl0W a x δ) (hb : IsEnclW b y ε) {W : ℕ}
    (hW : 1 ≤ W) :
    IsEnclW (enclMulNonnegSigned W a b) (x * y)
      ((|x| + δ) * ε + δ * (|y| + ε) + 4 * ((|x| + δ) * (|y| + ε)) * (1 / 2 : ℝ) ^ W) := by
  have : NeZero W := ⟨by omega⟩
  obtain ⟨la, ha', hla, hha, ha0, ha1, ha2, ha3⟩ := ha
  obtain ⟨lb, hb', hlb, hhb, hb1, hb2, hb3⟩ := hb
  set u := (1 / 2 : ℝ) ^ W with hu
  have hu0 : 0 ≤ u := by positivity
  have hx0 : 0 ≤ x := by linarith
  rw [abs_of_nonneg hx0]
  have hδ0 : 0 ≤ δ := by linarith
  have hε0 : 0 ≤ ε := by linarith
  have hy1 := neg_abs_le y
  have hy2 := le_abs_self y
  obtain ⟨r1, hr1, hr1a, hr1b⟩ := mulFloor_abs hla hlb W
  obtain ⟨r2, hr2, hr2a, hr2b⟩ := mulFloor_abs hha hlb W
  obtain ⟨r3, hr3, hr3a, hr3b⟩ := mulCeiling_abs hla hhb W
  obtain ⟨r4, hr4, hr4a, hr4b⟩ := mulCeiling_abs hha hhb W
  rw [← hu] at hr1b hr2b hr3b hr4b
  have hlbabs : |lb| ≤ |y| + ε := abs_le.mpr ⟨by linarith, by linarith⟩
  have hhbabs : |hb'| ≤ |y| + ε := abs_le.mpr ⟨by linarith, by linarith⟩
  have habs : ∀ {p q : ℝ}, 0 ≤ p → p ≤ x + δ → |q| ≤ |y| + ε →
      2 * |p * q| * u ≤ 2 * ((x + δ) * (|y| + ε)) * u := fun {p q} hp hp2 hq => by
    have : |p * q| ≤ (x + δ) * (|y| + ε) := by
      rw [abs_mul, abs_of_nonneg hp]
      exact mul_le_mul hp2 hq (abs_nonneg _) (by linarith)
    exact mul_le_mul_of_nonneg_right (by linarith) hu0
  have e1 := habs ha0 (by linarith : la ≤ x + δ) hlbabs
  have e2 := habs (by linarith : 0 ≤ ha') (by linarith : ha' ≤ x + δ) hlbabs
  have e3 := habs ha0 (by linarith : la ≤ x + δ) hhbabs
  have e4 := habs (by linarith : 0 ≤ ha') (by linarith : ha' ≤ x + δ) hhbabs
  have hcorner : ha' * (hb' - lb) + (ha' - la) * |lb| ≤ (x + δ) * ε + δ * (|y| + ε) :=
    add_le_add (mul_le_mul (by linarith) hb3 (by linarith) (by linarith))
      (mul_le_mul ha3 hlbabs (abs_nonneg _) hδ0)
  have hlh : lb ≤ hb' := by linarith
  have hlh' : la ≤ ha' := by linarith
  have c31 := corner_sub_le (a := la) (a' := la) (la := la) (ha := ha') le_rfl hlh' le_rfl hlh' hlh
  have c32 := corner_sub_le (a := la) (a' := ha') (la := la) (ha := ha') le_rfl hlh' hlh' le_rfl hlh
  have c41 := corner_sub_le (a := ha') (a' := la) (la := la) (ha := ha') hlh' le_rfl le_rfl hlh' hlh
  have c42 := corner_sub_le (a := ha') (a' := ha') (la := la) (ha := ha') hlh' le_rfl hlh' le_rfl
    hlh
  refine ⟨min r1 r2, max r3 r4, toVal_minOf hr1 hr2, toVal_maxOf hr3 hr4, ?_, ?_, ?_⟩
  · rcases le_or_gt 0 lb with h | h
    · calc min r1 r2 ≤ r1 := min_le_left _ _
        _ ≤ la * lb := hr1a
        _ ≤ x * lb := mul_le_mul_of_nonneg_right ha1 h
        _ ≤ x * y := mul_le_mul_of_nonneg_left hb1 hx0
    · calc min r1 r2 ≤ r2 := min_le_right _ _
        _ ≤ ha' * lb := hr2a
        _ ≤ x * lb := mul_le_mul_of_nonpos_right ha2 h.le
        _ ≤ x * y := mul_le_mul_of_nonneg_left hb1 hx0
  · rcases le_or_gt 0 hb' with h | h
    · calc x * y ≤ x * hb' := mul_le_mul_of_nonneg_left hb2 hx0
        _ ≤ ha' * hb' := mul_le_mul_of_nonneg_right ha2 h
        _ ≤ r4 := hr4a
        _ ≤ max r3 r4 := le_max_right _ _
    · calc x * y ≤ x * hb' := mul_le_mul_of_nonneg_left hb2 hx0
        _ ≤ la * hb' := mul_le_mul_of_nonpos_right ha1 h.le
        _ ≤ r3 := hr3a
        _ ≤ max r3 r4 := le_max_left _ _
  · rcases max_choice r3 r4 with h3 | h3 <;> rcases min_choice r1 r2 with h1 | h1 <;>
      rw [h3, h1] <;> linarith

theorem ECv.prod {A B : ℕ → Encl} {x y : ℝ} (ha : ECv A x) (hx : 0 ≤ x) (hb : ECv B y) :
    ECv (prodEncl A B) (x * y) := by
  obtain ⟨δ, hδ, h1⟩ := ha
  obtain ⟨ε, hε, h2⟩ := hb
  refine ⟨fun w => (|x| + δ w) * ε w + δ w * (|y| + ε w)
    + 4 * ((|x| + δ w) * (|y| + ε w)) * (1 / 2 : ℝ) ^ w, ?_, fun w hw =>
      prodEncl_spec (enclClamp0_spec (h1 w hw) hx) (h2 w hw) (by omega)⟩
  have hu : Tendsto (fun w : ℕ => (1 / 2 : ℝ) ^ w) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h := (((hδ.const_add |x|).mul hε).add (hδ.mul (hε.const_add |y|))).add
    ((((hδ.const_add |x|).mul (hε.const_add |y|)).const_mul 4).mul hu)
  simpa using h

/-! ### The loop for `c + A` -/

/-- The bracket `c + A w`, given by its rounding procedure. -/
def shiftApprox (c : AzBigExpFloat) (A : ℕ → Encl) (w : ℕ) : Roundable × Roundable :=
  (fun p mode => addPrecRound c (A w).1 p mode, fun p mode => addPrecRound c (A w).2 p mode)

theorem rounds_shift {c t : AzBigExpFloat} {cv tv : ℝ} (hc : c.toVal = some (cv : EReal))
    (ht : t.toVal = some (tv : EReal)) :
    Rounds (fun p mode => addPrecRound c t p mode) (cv + tv) := fun p _ mode => by
  beta_reduce
  rw [addPrecRound_eq_liftVal₂, liftVal₂, hc, ht, Option.bind_some, Option.bind_some,
    Spec.add_coe_coe]

theorem shiftApprox_spec {c : AzBigExpFloat} {cv x δ : ℝ} (hc : c.toVal = some (cv : EReal))
    {A : ℕ → Encl} {w : ℕ} (h : IsEnclW (A w) x δ) :
    ∃ lv hv : ℝ, Rounds (shiftApprox c A w).1 lv ∧ Rounds (shiftApprox c A w).2 hv ∧
      lv ≤ cv + x ∧ cv + x ≤ hv ∧ hv - lv ≤ δ := by
  obtain ⟨lo, hi, hlo, hhi, h1, h2, h3⟩ := h
  exact ⟨cv + lo, cv + hi, rounds_shift hc hlo, rounds_shift hc hhi, by linarith, by linarith,
    by linarith⟩

theorem shiftApprox_isSome_exists {c : AzBigExpFloat} {cv x : ℝ}
    (hc : c.toVal = some (cv : EReal)) {A : ℕ → Encl} (hA : ECv A x) (hirr : Irrational (cv + x))
    (p : ℕ) [NeZero p] (mode : RoundingMode) (w₀ : ℕ) (hw₀ : 0 < w₀) :
    ∃ f : ℕ, (roundingPossible (shiftApprox c A (w₀ * 2 ^ f)).1 (shiftApprox c A (w₀ * 2 ^ f)).2 p
      mode).isSome = true := by
  obtain ⟨ε, hε, h⟩ := hA
  exact exists_isSome_of_irrational_threshold p mode (shiftApprox c A) hirr ε hε 64
    (fun w hw => shiftApprox_spec hc (h w hw)) w₀ hw₀

theorem shiftApprox_loop_eq {c : AzBigExpFloat} {cv x : ℝ} (hc : c.toVal = some (cv : EReal))
    {A : ℕ → Encl} (hA : ECv A x) (hirr : Irrational (cv + x)) (p : ℕ) [NeZero p]
    (mode : RoundingMode) {w₀ : ℕ} (hw₀ : 64 ≤ w₀)
    (h : ∃ f : ℕ, (roundingPossible (shiftApprox c A (w₀ * 2 ^ f)).1
      (shiftApprox c A (w₀ * 2 ^ f)).2 p mode).isSome = true) :
    zivLoopCertified (shiftApprox c A) p mode w₀ h
      = roundVal p mode (some ((cv + x : ℝ) : EReal)) := by
  obtain ⟨ε, -, hA'⟩ := hA
  refine zivLoopCertified_eq_threshold' p mode _ (cv + x) (not_mem_floatSet_of_irrational p hirr) w₀
    (by omega) (fun w hw => ?_) h
  obtain ⟨lv, hv, h1, h2, h3, h4, -⟩ := shiftApprox_spec hc (hA' w (by omega))
  exact ⟨lv, hv, h1, h2, h3, h4⟩

/-! ### The sine of a float with a relative error -/

/-- The enclosure of `sin |y|` for `|y| < 2^e` with a relative error of about `2^(−w)`: from
`|y| (1 − 2^(2e)) ≤ sin |y| ≤ |y|` for a tiny `y`, from `sinBracket` otherwise. -/
def sinAbsEncl (y : AzBigExpFloat) (w : ℕ) : Encl :=
  let e := expOf y
  if w ≤ 2 * tinyExtra e then
    ((mulPrecRound y.abs (subPrecRound one (powerOf2 (e + e)) w .Floor).1 w .Floor).1, y.abs)
  else sinBracket y e (w + tinyExtra e)

/-- The enclosure of `sin y`. -/
def sinEncl (y : AzBigExpFloat) (w : ℕ) : Encl :=
  if y.isNegative then (-(sinAbsEncl y w).2, -(sinAbsEncl y w).1) else sinAbsEncl y w

theorem sinAbsEncl_eCv {y : AzBigExpFloat} (hy : y.isNormal = true) :
    ECv (sinAbsEncl y) (Real.sin |fval y|) := by
  obtain ⟨hfin, hne⟩ := (isNormal_iff_isFinite_ne_zero y).mp hy
  have hyv := toVal_of_isFinite hfin
  obtain ⟨hb1, hb2⟩ := abs_fval_bounds hy
  set e := expOf y with he
  set c := tinyExtra e with hc
  refine ⟨fun w => if w ≤ 2 * c then 1 else sinEps e (w + c), ?_, fun w hw => ?_⟩
  · refine ((tendsto_sinEps e).comp (tendsto_add_atTop_nat c)).congr' ?_
    filter_upwards [eventually_gt_atTop (2 * c)] with w hw
    simp only [Function.comp, ite_eq_right (not_le.mpr hw)]
  · have hdef : sinAbsEncl y w = if w ≤ 2 * c then
        ((mulPrecRound y.abs (subPrecRound one (powerOf2 (e + e)) w .Floor).1 w .Floor).1, y.abs)
        else sinBracket y e (w + c) := rfl
    beta_reduce
    rw [hdef]
    split_ifs with h
    · have : NeZero w := ⟨by omega⟩
      have hc0 : 0 < c := by omega
      have he0 : e.toInt ≤ 0 := by
        by_contra hpos
        have hs : e.sign = true := by
          by_contra hs
          have h0 : e.toInt = -(e.abs.toNat : ℤ) := by
            unfold AzInt.toInt; rw [Bool.not_eq_true] at hs; rw [hs]; simp
          omega
        rw [hc, tinyExtra, hs] at hc0
        simp at hc0
      set t := |fval y| with ht
      have ht0 : 0 < t := lt_of_lt_of_le (zpow_pos (by norm_num) _) hb1
      have hz1 : (2 : ℝ) ^ e.toInt ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) he0
      have hz0 : (0 : ℝ) < (2 : ℝ) ^ e.toInt := zpow_pos (by norm_num) _
      have ht1 : t ≤ 1 := hb2.le.trans hz1
      have habs : y.abs.toVal = some (t : EReal) := toVal_abs_of_isFinite hfin
      have hp : (powerOf2 (e + e)).toVal = some (((2 : ℝ) ^ e.toInt * (2 : ℝ) ^ e.toInt : ℝ) : EReal) := by
        rw [toVal_powerOf2, AzInt.toInt_add, zpow_add₀ (by norm_num)]
      obtain ⟨r, hr, hr1, hr0⟩ := subFloor_le toVal_one' hp w
      have hr0' := hr0 (by nlinarith)
      obtain ⟨m, hm, hm1, hm0⟩ := mulFloor_spec habs hr w
      have hm0' := hm0 (mul_nonneg ht0.le hr0')
      refine ⟨m, t, hm, habs, ?_, Real.sin_le ht0.le, by linarith⟩
      have h1 := Real.sin_gt_sub_cube ht0
      have h2 : t * t ≤ (2 : ℝ) ^ e.toInt * (2 : ℝ) ^ e.toInt :=
        mul_le_mul hb2.le hb2.le ht0.le hz0.le
      have h3 : t * r ≤ t * (1 - t * t) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
      have h4 : 0 ≤ t ^ 3 := by positivity
      nlinarith
    · exact sinBracket_spec hyv hb2 (by omega)

theorem fval_neg_iff_isNegative {y : AzBigExpFloat} (hy : y.isNormal = true) :
    y.isNegative = true ↔ fval y < 0 := by
  cases y with
  | finite s e q m hv =>
    cases s with
    | true =>
      simp only [isNegative, Bool.not_true, Bool.false_eq_true, false_iff, not_lt]
      exact (finiteVal_true_pos e hv).le
    | false =>
      simp only [isNegative, Bool.not_false, true_iff]
      show finiteVal false e m < 0
      rw [finiteVal_false]
      exact neg_neg_of_pos (finiteVal_true_pos e hv)
  | _ => simp [isNormal] at hy

theorem sinEncl_eCv {y : AzBigExpFloat} (hy : y.isNormal = true) :
    ECv (sinEncl y) (Real.sin (fval y)) := by
  obtain ⟨ε, hε, h⟩ := sinAbsEncl_eCv hy
  refine ⟨ε, hε, fun w hw => ?_⟩
  obtain ⟨lo, hi, hlo, hhi, h1, h2, h3⟩ := h w hw
  unfold sinEncl
  split_ifs with hs
  · have hneg : fval y < 0 := (fval_neg_iff_isNegative hy).mp hs
    rw [abs_of_neg hneg, Real.sin_neg] at h1 h2
    exact ⟨-hi, -lo, toVal_neg_of_coe hhi, toVal_neg_of_coe hlo, by linarith, by linarith, by linarith⟩
  · have hpos : 0 ≤ fval y := not_lt.mp fun h => hs ((fval_neg_iff_isNegative hy).mpr h)
    rw [abs_of_nonneg hpos] at h1 h2
    exact ⟨lo, hi, hlo, hhi, h1, h2, h3⟩

theorem cosEncl_eCv {y : AzBigExpFloat} (hy : y.isNormal = true) :
    ECv (fun w => cosBracket y (expOf y) w) (Real.cos (fval y)) :=
  ⟨cosEps (expOf y), tendsto_cosEps _, fun _ hw => cosBracket_spec
    (toVal_of_isFinite ((isNormal_iff_isFinite_ne_zero y).mp hy).1) (abs_fval_bounds hy).2 hw⟩

theorem expEncl_eCv {x : AzBigExpFloat} (hx : x.isFinite = true) :
    ECv (expBracketAt x) (Real.exp (fval x)) :=
  ⟨expEps (fval x), tendsto_expEps _, fun _ hw => expBracketAt_spec (toVal_of_isFinite hx) hw⟩

/-! ### Tiny arguments -/

theorem azInt_toInt_mono {m n : AzInt} (h : m ≤ n) : m.toInt ≤ n.toInt :=
  (AzInt.le_iff_toInt_le m n).mp h

/-- Is `z = a + ib` so small, for the precision `p`, that the series is used?  Eight terms then
already give more than `p + 64` bits. -/
def expIsSmall (a b : AzBigExpFloat) (p : ℕ) : Bool :=
  decide (normExp a b ≤ AzInt.ofInt (-(((p + zivGuardBits) / 8 + 1 : ℕ) : ℤ)))

theorem norm_le_normExp {a b : AzBigExpFloat} (ha : a.isFinite = true) (hb : b.isNormal = true) :
    ‖(fval a : ℂ) + fval b * Complex.I‖ ≤ (2 : ℝ) ^ (normExp a b).toInt := by
  have hb2 := (abs_fval_bounds hb).2
  have h1 : ‖(fval a : ℂ) + fval b * Complex.I‖ ≤ |fval a| + |fval b| := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
  refine h1.trans ?_
  unfold normExp
  rw [AzInt.toInt_add, AzInt.toInt_one, zpow_add₀ (by norm_num), zpow_one]
  split_ifs with h
  · have : a = zero := by cases a <;> simp_all [isZero]
    subst this
    have h0 : fval zero = 0 := rfl
    rw [h0, abs_zero]
    have : (0 : ℝ) < (2 : ℝ) ^ (expOf b).toInt := zpow_pos (by norm_num) _
    linarith
  · have hn : a.isNormal = true := by cases a <;> simp_all [isZero, isFinite, isNormal]
    have ha2 := (abs_fval_bounds hn).2
    have m1 : (2 : ℝ) ^ (expOf a).toInt ≤ (2 : ℝ) ^ (max (expOf a) (expOf b)).toInt :=
      zpow_le_zpow_right₀ (by norm_num) (azInt_toInt_mono (le_max_left _ _))
    have m2 : (2 : ℝ) ^ (expOf b).toInt ≤ (2 : ℝ) ^ (max (expOf a) (expOf b)).toInt :=
      zpow_le_zpow_right₀ (by norm_num) (azInt_toInt_mono (le_max_right _ _))
    linarith

theorem expOf_le_normExp (a b : AzBigExpFloat) : (expOf b).toInt ≤ (normExp a b).toInt := by
  unfold normExp
  rw [AzInt.toInt_add, AzInt.toInt_one]
  split_ifs
  · omega
  · have := azInt_toInt_mono (le_max_right (expOf a) (expOf b))
    omega

theorem normExp_le_of_expIsSmall {a b : AzBigExpFloat} {p : ℕ} (h : expIsSmall a b p = true) :
    (normExp a b).toInt ≤ -1 := by
  have h1 := azInt_toInt_mono (of_decide_eq_true h)
  rw [AzInt.toInt_ofInt] at h1
  omega

theorem seriesEncl_eCv (im : Bool) (start : ℕ) {a b : AzBigExpFloat} (ha : a.isFinite = true)
    (hb : b.isNormal = true) {p : ℕ} (hs : expIsSmall a b p = true) {t : AzBigExpFloat}
    (ht : t.isFinite = true) :
    ECv (expSeriesEncl im start a b (normExp a b) t)
      (expRest im start ((fval a : ℂ) + fval b * Complex.I) - fval t) := by
  refine ⟨fun w => (60 * |expRest im start ((fval a : ℂ) + fval b * Complex.I) - fval t| + 64)
    * (1 / 2 : ℝ) ^ w, ?_, fun w hw => expSeriesEncl_spec im ha
      hb (normExp_le_of_expIsSmall hs) (expOf_le_normExp a b)
      (norm_le_normExp ha hb) ht (by omega)⟩
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).const_mul (60 * |expRest im start ((fval a : ℂ) + fval b * Complex.I) - fval t| + 64)
  rwa [mul_zero] at h

/-- An approximation of the series from degree `1` on (the real part of `e^z − 1`) with `p + 1` bits: the
only boundary of the rounding to `p` bits that this value can be extremely close to. -/
def expM1ReBoundary (a b : AzBigExpFloat) (p : ℕ) : AzBigExpFloat :=
  (setPrecRound (expSeriesEncl false 1 a b (normExp a b) zero (p + zivGuardBits)).1 (p + 1) .Nearest).1

theorem isFinite_expM1ReBoundary {a b : AzBigExpFloat} (ha : a.isFinite = true)
    (hb : b.isNormal = true) {p : ℕ} (hs : expIsSmall a b p = true) :
    (expM1ReBoundary a b p).isFinite = true := by
  obtain ⟨l, -, hl, -⟩ := expSeriesEncl_spec false (start := 1) ha hb (normExp_le_of_expIsSmall hs)
    (expOf_le_normExp a b) (norm_le_normExp ha hb)
    (t := zero) rfl (w := p + zivGuardBits) (by unfold zivGuardBits; omega)
  have : NeZero (p + 1) := ⟨Nat.succ_ne_zero p⟩
  unfold expM1ReBoundary
  rw [setPrecRound_eq_roundVal hl]
  obtain ⟨v, hv, -⟩ := roundVal_nearest_abs (p + 1) l
  exact isFinite_of_toVal_coe hv

/-! ### `e^a cos b` and `e^a sin b` -/

/-- The bracket of `e^a cos b`: a float and an enclosure whose sum contains it. -/
def expReData (a b : AzBigExpFloat) (p : ℕ) : AzBigExpFloat × (ℕ → Encl) :=
  if expIsSmall a b p then (one, expSeriesEncl false 1 a b (normExp a b) zero)
  else (zero, prodEncl (expBracketAt a) (cosBracket b (expOf b)))

/-- The bracket of `e^a sin b`. -/
def expImData (a b : AzBigExpFloat) (p : ℕ) : AzBigExpFloat × (ℕ → Encl) :=
  if expIsSmall a b p then (b, expSeriesEncl true 2 a b (normExp a b) zero)
  else (zero, prodEncl (expBracketAt a) (sinEncl b))

/-- The bracket of `e^a cos b − 1`. -/
def expM1ReData (a b : AzBigExpFloat) (p : ℕ) : AzBigExpFloat × (ℕ → Encl) :=
  if expIsSmall a b p then
    let t := expM1ReBoundary a b p
    (t, expSeriesEncl false 1 a b (normExp a b) t)
  else (-one, prodEncl (expBracketAt a) (cosBracket b (expOf b)))

variable {a b : AzBigExpFloat}

theorem expRest_re_one (x y : ℝ) :
    expRest false 1 ((x : ℂ) + y * Complex.I) = Real.exp x * Real.cos y - 1 := by
  simp [expRest, cPart, Complex.exp_re]

theorem expRest_im_two (x y : ℝ) :
    expRest true 2 ((x : ℂ) + y * Complex.I) = Real.exp x * Real.sin y - y := by
  simp [expRest, cPart, Complex.exp_im, Finset.sum_range_succ]

theorem expReData_spec (ha : a.isFinite = true) (hb : b.isNormal = true) (p : ℕ) :
    ∃ cv x : ℝ, (expReData a b p).1.toVal = some (cv : EReal) ∧ ECv (expReData a b p).2 x ∧
      cv + x = Real.exp (fval a) * Real.cos (fval b) := by
  unfold expReData
  split_ifs with h
  · refine ⟨1, _, toVal_one', seriesEncl_eCv false 1 ha hb h (t := zero) rfl, ?_⟩
    rw [expRest_re_one, show fval zero = 0 from rfl]; ring
  · exact ⟨0, _, by rw [toVal_zero, EReal.coe_zero],
      (expEncl_eCv ha).prod (Real.exp_pos _).le (cosEncl_eCv hb), zero_add _⟩

theorem expImData_spec (ha : a.isFinite = true) (hb : b.isNormal = true) (p : ℕ) :
    ∃ cv x : ℝ, (expImData a b p).1.toVal = some (cv : EReal) ∧ ECv (expImData a b p).2 x ∧
      cv + x = Real.exp (fval a) * Real.sin (fval b) := by
  unfold expImData
  split_ifs with h
  · refine ⟨fval b, _, toVal_of_isFinite ((isNormal_iff_isFinite_ne_zero b).mp hb).1,
      seriesEncl_eCv true 2 ha hb h (t := zero) rfl, ?_⟩
    rw [expRest_im_two, show fval zero = 0 from rfl]; ring
  · exact ⟨0, _, by rw [toVal_zero, EReal.coe_zero],
      (expEncl_eCv ha).prod (Real.exp_pos _).le (sinEncl_eCv hb), zero_add _⟩

theorem expM1ReData_spec (ha : a.isFinite = true) (hb : b.isNormal = true) (p : ℕ) :
    ∃ cv x : ℝ, (expM1ReData a b p).1.toVal = some (cv : EReal) ∧ ECv (expM1ReData a b p).2 x ∧
      cv + x = Real.exp (fval a) * Real.cos (fval b) - 1 := by
  unfold expM1ReData
  split_ifs with h
  · have ht := isFinite_expM1ReBoundary ha hb h
    dsimp only
    generalize expM1ReBoundary a b p = t at ht
    have hs := seriesEncl_eCv false 1 ha hb h ht
    rw [expRest_re_one] at hs
    exact ⟨fval t, _, toVal_of_isFinite ht, hs, by ring⟩
  · exact ⟨-1, _, toVal_neg_of_coe toVal_one',
      (expEncl_eCv ha).prod (Real.exp_pos _).le (cosEncl_eCv hb), by ring⟩

/-! ### Irrationality at floats -/

theorem exists_rat_fval (ha : a.isFinite = true) : ∃ q : ℚ, fval a = q :=
  exists_rat_of_toVal (toVal_of_isFinite ha)

theorem fval_normal_ne_zero (hb : b.isNormal = true) : fval b ≠ 0 := fun h => by
  have := (abs_fval_bounds hb).1
  rw [h, abs_zero] at this
  exact absurd this (not_le.mpr (zpow_pos (by norm_num) _))

theorem irrational_exp_mul_cos_fval (ha : a.isFinite = true) (hb : b.isNormal = true) :
    Irrational (Real.exp (fval a) * Real.cos (fval b)) := by
  obtain ⟨x, hx⟩ := exists_rat_fval ha
  obtain ⟨y, hy⟩ := exists_rat_fval ((isNormal_iff_isFinite_ne_zero b).mp hb).1
  have hy0 : y ≠ 0 := by rintro rfl; exact fval_normal_ne_zero hb (by rw [hy, Rat.cast_zero])
  rw [hx, hy]
  exact irrational_exp_mul_cos_rat x hy0

theorem irrational_exp_mul_sin_fval (ha : a.isFinite = true) (hb : b.isNormal = true) :
    Irrational (Real.exp (fval a) * Real.sin (fval b)) := by
  obtain ⟨x, hx⟩ := exists_rat_fval ha
  obtain ⟨y, hy⟩ := exists_rat_fval ((isNormal_iff_isFinite_ne_zero b).mp hb).1
  have hy0 : y ≠ 0 := by rintro rfl; exact fval_normal_ne_zero hb (by rw [hy, Rat.cast_zero])
  rw [hx, hy]
  exact irrational_exp_mul_sin_rat x hy0

theorem irrational_exp_mul_cos_sub_one_fval (ha : a.isFinite = true) (hb : b.isNormal = true) :
    Irrational (Real.exp (fval a) * Real.cos (fval b) - 1) := by
  have h := (irrational_exp_mul_cos_fval ha hb).sub_intCast 1
  rwa [Int.cast_one] at h

/-! ### The functions -/

/-- `e^a cos b` for finite `a` and finite nonzero `b`, rounded to precision `p` with `mode`, with the
comparison against the exact value. -/
def expRePrecRound (a b : AzBigExpFloat) (ha : a.isFinite = true) (hb : b.isNormal = true) (p : ℕ)
    [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  zivLoopCertified (shiftApprox (expReData a b p).1 (expReData a b p).2) p mode (p + zivGuardBits)
    (by
      obtain ⟨cv, x, hc, hA, hv⟩ := expReData_spec ha hb p
      exact shiftApprox_isSome_exists hc hA (hv ▸ irrational_exp_mul_cos_fval ha hb) p mode _
        (by unfold zivGuardBits; omega))

/-- `e^a sin b` for finite `a` and finite nonzero `b`, rounded to precision `p` with `mode`, with the
comparison against the exact value. -/
def expImPrecRound (a b : AzBigExpFloat) (ha : a.isFinite = true) (hb : b.isNormal = true) (p : ℕ)
    [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  zivLoopCertified (shiftApprox (expImData a b p).1 (expImData a b p).2) p mode (p + zivGuardBits)
    (by
      obtain ⟨cv, x, hc, hA, hv⟩ := expImData_spec ha hb p
      exact shiftApprox_isSome_exists hc hA (hv ▸ irrational_exp_mul_sin_fval ha hb) p mode _
        (by unfold zivGuardBits; omega))

/-- The loop for `e^a cos b − 1`. -/
def expM1ReCore (a b : AzBigExpFloat) (ha : a.isFinite = true) (hb : b.isNormal = true) (p : ℕ)
    [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  zivLoopCertified (shiftApprox (expM1ReData a b p).1 (expM1ReData a b p).2) p mode
    (p + zivGuardBits)
    (by
      obtain ⟨cv, x, hc, hA, hv⟩ := expM1ReData_spec ha hb p
      exact shiftApprox_isSome_exists hc hA (hv ▸ irrational_exp_mul_cos_sub_one_fval ha hb) p mode _
        (by unfold zivGuardBits; omega))

/-- `max(a, −(p + 70))`: below this bound `e^a cos b − 1` rounds as at the bound. -/
def expM1ReClamp (a : AzBigExpFloat) (p : ℕ) : AzBigExpFloat :=
  let c := -ofAzNat (AzNat.ofNat (p + 70))
  if lt a c then c else a

theorem expM1ReClamp_spec (ha : a.isFinite = true) (p : ℕ) :
    (expM1ReClamp a p).isFinite = true ∧ (fval (expM1ReClamp a p) = fval a ∨
      fval a ≤ -((p : ℝ) + 70) ∧ fval (expM1ReClamp a p) = -((p : ℝ) + 70)) := by
  have hc : (-ofAzNat (AzNat.ofNat (p + 70))).toVal = some ((-((p : ℝ) + 70) : ℝ) : EReal) := by
    rw [toVal_neg_of_coe (toVal_ofAzNat_ofNat (p + 70))]; push_cast; rfl
  unfold expM1ReClamp
  dsimp only
  split_ifs with h
  · exact ⟨isFinite_of_toVal_coe hc, Or.inr
      ⟨((lt_eq_true_iff (toVal_of_isFinite ha) hc).mp h).le, fval_of_toVal_coe hc⟩⟩
  · exact ⟨ha, Or.inl rfl⟩

/-- `e^a cos b − 1` for finite `a` and finite nonzero `b`, rounded to precision `p` with `mode`, with
the comparison against the exact value: the real part of `e^(a + ib) − 1`. -/
def expM1RePrecRound (a b : AzBigExpFloat) (ha : a.isFinite = true) (hb : b.isNormal = true) (p : ℕ)
    [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  expM1ReCore (expM1ReClamp a p) b (expM1ReClamp_spec ha p).1 hb p mode

/-! ### Correctness -/

/-- **`e^a cos b` is correctly rounded.** -/
theorem expRePrecRound_eq (ha : a.isFinite = true) (hb : b.isNormal = true) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : expRePrecRound a b ha hb p mode
      = roundVal p mode (some ((Real.exp (fval a) * Real.cos (fval b) : ℝ) : EReal)) := by
  obtain ⟨cv, x, hc, hA, hv⟩ := expReData_spec ha hb p
  rw [expRePrecRound, shiftApprox_loop_eq hc hA (hv ▸ irrational_exp_mul_cos_fval ha hb) p mode
    (by unfold zivGuardBits; omega), hv]

/-- **`e^a sin b` is correctly rounded.** -/
theorem expImPrecRound_eq (ha : a.isFinite = true) (hb : b.isNormal = true) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : expImPrecRound a b ha hb p mode
      = roundVal p mode (some ((Real.exp (fval a) * Real.sin (fval b) : ℝ) : EReal)) := by
  obtain ⟨cv, x, hc, hA, hv⟩ := expImData_spec ha hb p
  rw [expImPrecRound, shiftApprox_loop_eq hc hA (hv ▸ irrational_exp_mul_sin_fval ha hb) p mode
    (by unfold zivGuardBits; omega), hv]

theorem expM1ReCore_eq (ha : a.isFinite = true) (hb : b.isNormal = true) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : expM1ReCore a b ha hb p mode
      = roundVal p mode (some ((Real.exp (fval a) * Real.cos (fval b) - 1 : ℝ) : EReal)) := by
  obtain ⟨cv, x, hc, hA, hv⟩ := expM1ReData_spec ha hb p
  rw [expM1ReCore, shiftApprox_loop_eq hc hA (hv ▸ irrational_exp_mul_cos_sub_one_fval ha hb) p mode
    (by unfold zivGuardBits; omega), hv]

/-- `−1 + s` and `−1 + t` round alike when `s`, `t` have the same sign and are below `2^(−(p+1))`. -/
theorem roundVal_neg_one_add (p : ℕ) [NeZero p] (mode : RoundingMode) {s t : ℝ}
    (hs : |s| < (1 / 2 : ℝ) ^ (p + 1)) (ht : |t| < (1 / 2 : ℝ) ^ (p + 1)) (hst : 0 < s * t) :
    roundVal p mode (some ((-1 + s : ℝ) : EReal)) = roundVal p mode (some ((-1 + t : ℝ) : EReal)) := by
  obtain ⟨s1, s2⟩ := abs_lt.mp hs
  obtain ⟨t1, t2⟩ := abs_lt.mp ht
  have hp1 : 1 ≤ p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hu : (1 / 2 : ℝ) ^ (p + 1) ≤ 1 / 4 := by
    calc (1 / 2 : ℝ) ^ (p + 1) ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  have h2 : (2 : ℝ) ^ (p + 1) * (1 / 2 : ℝ) ^ (p + 1) = 1 := by rw [← mul_pow]; norm_num
  have h3 : (2 : ℝ) ^ p * (1 / 2 : ℝ) ^ p = 1 := by rw [← mul_pow]; norm_num
  have z1 : (2 : ℝ) ^ (-((p : ℤ) + 1)) = (1 / 2 : ℝ) ^ (p + 1) := by
    rw [zpow_neg, one_div, inv_pow]; norm_cast
  have z0 : (2 : ℝ) ^ (-(p : ℤ)) = (1 / 2 : ℝ) ^ p := by
    rw [zpow_neg, one_div, inv_pow, zpow_natCast]
  have hhalf : (1 / 2 : ℝ) ^ (p + 1) = (1 / 2 : ℝ) ^ p * (1 / 2) := pow_succ _ _
  have hp0 : (0 : ℝ) < (1 / 2 : ℝ) ^ p := by positivity
  have hlog : ∀ {x : ℝ} {k : ℤ}, (2 : ℝ) ^ k ≤ x → x < (2 : ℝ) ^ (k + 1) → Int.log 2 x = k :=
    fun {x k} h1 h2 => by
      have hx : 0 < x := lt_of_lt_of_le (zpow_pos (by norm_num) _) h1
      have a1 : k ≤ Int.log 2 x := (Int.zpow_le_iff_le_log (b := 2) (by norm_num) hx).mp (by simpa using h1)
      have a2 : Int.log 2 x < k + 1 := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) hx).mp (by simpa using h2)
      omega
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hst.ne') with h | h
  · -- both below `−1`
    have ht0 : t < 0 := by nlinarith
    have l1 : Int.log 2 |(-1 + s)| = 0 := by
      rw [abs_of_neg (by linarith)]
      exact hlog (by norm_num; linarith) (by norm_num; linarith)
    have l2 : Int.log 2 |(-1 + t)| = 0 := by
      rw [abs_of_neg (by linarith)]
      exact hlog (by norm_num; linarith) (by norm_num; linarith)
    refine roundVal_congr_cell p mode (-(p : ℤ)) (-2 ^ p - 1) _ _ ?_ ?_ (by rw [l1, l2]) (by rw [l1]; omega)
    all_goals rw [z0]; push_cast; constructor <;> nlinarith
  · have ht0 : 0 < t := by nlinarith
    have l1 : Int.log 2 |(-1 + s)| = -1 := by
      rw [abs_of_neg (by linarith)]
      exact hlog (by norm_num; linarith) (by norm_num; linarith)
    have l2 : Int.log 2 |(-1 + t)| = -1 := by
      rw [abs_of_neg (by linarith)]
      exact hlog (by norm_num; linarith) (by norm_num; linarith)
    refine roundVal_congr_cell p mode (-((p : ℤ) + 1)) (-2 ^ (p + 1)) _ _ ?_ ?_ (by rw [l1, l2])
      (by rw [l1]; omega)
    all_goals rw [z1]; push_cast; constructor <;> nlinarith

/-- For `x ≤ −(p + 70)`, `eˣ cos y − 1` rounds as at `−(p + 70)`. -/
theorem roundVal_exp_mul_cos_sub_one_clamp (p : ℕ) [NeZero p] (mode : RoundingMode) {x y : ℝ}
    (hcos : Real.cos y ≠ 0) (hx : x ≤ -((p : ℝ) + 70)) :
    roundVal p mode (some ((Real.exp (-((p : ℝ) + 70)) * Real.cos y - 1 : ℝ) : EReal))
      = roundVal p mode (some ((Real.exp x * Real.cos y - 1 : ℝ) : EReal)) := by
  have hE : ∀ x : ℝ, x ≤ -((p : ℝ) + 70) →
      |Real.exp x * Real.cos y| < (1 / 2 : ℝ) ^ (p + 1) := fun x hx => by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have e1 : Real.exp x * |Real.cos y| ≤ Real.exp x :=
      mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    have e2 : Real.exp x ≤ Real.exp (-((p : ℝ) + 2)) := Real.exp_le_exp.mpr (by linarith)
    have e3 : Real.exp (-((p : ℝ) + 2)) = Real.exp (-1) ^ (p + 2) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have e4 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (1 : ℝ)
      norm_num at this ⊢
      linarith
    have e5 : Real.exp (-1) ^ (p + 2) ≤ (1 / 2 : ℝ) ^ (p + 2) :=
      pow_le_pow_left₀ (Real.exp_pos _).le e4 _
    have e6 : (1 / 2 : ℝ) ^ (p + 2) < (1 / 2 : ℝ) ^ (p + 1) :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith
  have key := roundVal_neg_one_add p mode (hE _ le_rfl) (hE _ hx)
    (by have h0 := mul_pos (Real.exp_pos (-((p : ℝ) + 70))) (Real.exp_pos x)
        have h3 : 0 < Real.cos y * Real.cos y := mul_self_pos.mpr hcos
        have := mul_pos h0 h3
        linarith)
  rw [show ∀ x : ℝ, x - 1 = -1 + x from fun x => by ring, show ∀ x : ℝ, x - 1 = -1 + x from
    fun x => by ring]
  exact key

/-- **`e^a cos b − 1`, the real part of `e^(a + ib) − 1`, is correctly rounded.** -/
theorem expM1RePrecRound_eq (ha : a.isFinite = true) (hb : b.isNormal = true) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : expM1RePrecRound a b ha hb p mode
      = roundVal p mode (some ((Real.exp (fval a) * Real.cos (fval b) - 1 : ℝ) : EReal)) := by
  rw [expM1RePrecRound, expM1ReCore_eq]
  rcases (expM1ReClamp_spec ha p).2 with h | ⟨h1, h2⟩
  · rw [h]
  rw [h2]
  have hcos : Real.cos (fval b) ≠ 0 := fun h => by
    have := irrational_exp_mul_cos_fval ha hb
    rw [h, mul_zero] at this
    exact this.ne_zero rfl
  exact roundVal_exp_mul_cos_sub_one_clamp p mode hcos h1

end Azurite.AzBigExpFloat
