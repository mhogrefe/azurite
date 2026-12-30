/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.PowSeries
public import Azurite.AzComplexBigExpFloat.Equiv.Polar
public import Azurite.AzBigExpFloat.Equiv.Pow

@[expose] public section

/-!
# Brackets of `z ^ w` for a `z` next to an axis

Let `z = i^k ζ` with `ζ = s + ti`, `s > 0`, `t` small compared with `s`, and `w = u + vi`.  If `ku` is an integer, then `z ^ w` can be
extremely close to `i^(ku) s^u`, which can have few bits: `(9 + ei)^(1/2)` is close to `3`, and `(−4 + ei)^(1/2)` to `2i`.  With
`L = ln |z|`, `θ = arg z`, `λ = ln |ζ / s|` and `δ = arg ζ`,

  `z ^ w = i^(ku) s^u e^E`,  `E = (uλ − vθ) + (vL + uδ) i`.

`λ` and `δ` are enclosed with small relative errors.  If `s^u` is not a float with `p + 1` bits more than `s` has (`axisPrec`: a
small part can be close to a short multiple of `s^u u t / s`), it is put into the exponent.  As
in `PowSeries.lean`, only the validity of the bracket is claimed (`axisData?_spec`).
-/

namespace Azurite.AzBigExpFloat

open AzComplexBigExpFloat

/-! ### Rotations -/

/-- `(k, s, t)` with `a + bi = i^k (s + ti)` and `s ≥ |t|`. -/
def axisRot (a b : AzBigExpFloat) : ℤ × AzBigExpFloat × AzBigExpFloat :=
  if le b.abs a.abs then
    if a.isPositive then (0, a, b) else if b.isNegative then (-2, -a, -b) else (2, -a, -b)
  else if b.isPositive then (1, b, -a) else (-1, -b, a)

variable {a b : AzBigExpFloat}

/-- The logarithm of a rotated number. -/
theorem log_rot {z ζ : ℂ} {k : ℤ} (h0 : ζ ≠ 0) (hz : z = Complex.I ^ k * ζ)
    (h1 : -Real.pi < Complex.arg ζ + k * (Real.pi / 2)) (h2 : Complex.arg ζ + k * (Real.pi / 2) ≤ Real.pi) :
    Complex.log z = Complex.log ζ + ((k * (Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
  have e : z = Complex.exp (Complex.log ζ + ((k * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_add, Complex.exp_log h0, hz, mul_comm]
    congr 1
    rw [show ((k * (Real.pi / 2) : ℝ) : ℂ) * Complex.I = (k : ℂ) * (Real.pi / 2 * Complex.I) by push_cast; ring,
      Complex.exp_intCast_mul, Complex.exp_pi_div_two_mul_I]
  have him : (Complex.log ζ + ((k * (Real.pi / 2) : ℝ) : ℂ) * Complex.I).im
      = Complex.arg ζ + k * (Real.pi / 2) := by
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.log_im, Complex.I_im, mul_one]
  conv_lhs => rw [e]
  exact Complex.log_exp (by rw [him]; exact h1) (by rw [him]; exact h2)

theorem axisRot_spec (ha : a.isFinite = true) (hb : b.isFinite = true) (hs : 0 < fval (axisRot a b).2.1) :
    (axisRot a b).2.1.isFinite = true ∧ (axisRot a b).2.2.isFinite = true ∧
      Complex.log (cval a b) = Complex.log (cval (axisRot a b).2.1 (axisRot a b).2.2)
        + (((axisRot a b).1 * (Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
  have na := toVal_neg_of_coe (toVal_of_isFinite ha)
  have nb := toVal_neg_of_coe (toVal_of_isFinite hb)
  have fa := fval_of_toVal_coe na
  have fb := fval_of_toVal_coe nb
  have sb := toVal_sign_of_isNegative (toVal_of_isFinite hb)
  have hp := Real.pi_pos
  -- the argument of a number with a positive real part
  have harg : ∀ {x y : AzBigExpFloat}, 0 < fval x → cval x y ≠ 0 ∧
      -(Real.pi / 2) < Complex.arg (cval x y) ∧ Complex.arg (cval x y) < Real.pi / 2 ∧
      (0 ≤ Complex.arg (cval x y) ↔ 0 ≤ fval y) := fun {x y} hx => by
    have hre : (cval x y).re = fval x := by simp [cval]
    have him : (cval x y).im = fval y := by simp [cval]
    refine ⟨fun h => by rw [h] at hre; simp at hre; linarith, ?_, ?_, ?_⟩
    · exact (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [hre]; exact hx)))).1
    · exact (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [hre]; exact hx)))).2
    · rw [Complex.arg_nonneg_iff, him]
  unfold axisRot at hs ⊢
  split_ifs at hs ⊢ with h1 h2 h3 h4
  · obtain ⟨h0, a1, a2, -⟩ := harg (y := b) hs
    refine ⟨ha, hb, log_rot h0 (by simp) ?_ ?_⟩ <;> push_cast <;> linarith
  · obtain ⟨h0, a1, a2, a3⟩ := harg (y := -b) hs
    have := a3.mpr (by rw [fb]; linarith [sb.1 h3])
    refine ⟨isFinite_of_toVal_coe na, isFinite_of_toVal_coe nb, log_rot h0 ?_ ?_ ?_⟩
    · unfold cval; rw [fa, fb]; push_cast
      rw [show Complex.I ^ (-2 : ℤ) = -1 by rw [zpow_neg]; norm_cast; rw [Complex.I_sq]; norm_num]; ring
    · push_cast
      have h5 : Complex.arg (cval (-a) (-b)) ≠ 0 := fun h => by
        have := (Complex.arg_eq_zero_iff.mp h).2
        simp only [cval, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
          mul_one, Complex.I_re, mul_zero, add_zero, zero_add, fb] at this
        linarith [sb.1 h3]
      have := lt_of_le_of_ne this h5.symm
      linarith
    · push_cast; linarith
  · obtain ⟨h0, a1, a2, a3⟩ := harg (y := -b) hs
    have h5 : Complex.arg (cval (-a) (-b)) ≤ 0 := by
      have hb0 := sb.2 (by simpa using h3)
      by_cases hc : fval b = 0
      · have : cval (-a) (-b) = (fval (-a) : ℂ) := by unfold cval; rw [fb, hc]; simp
        rw [this, Complex.arg_ofReal_of_nonneg hs.le]
      · by_contra h
        have := a3.mp (not_le.mp h).le
        rw [fb] at this
        exact hc (by linarith)
    refine ⟨isFinite_of_toVal_coe na, isFinite_of_toVal_coe nb, log_rot h0 ?_ ?_ ?_⟩
    · unfold cval; rw [fa, fb]; push_cast
      rw [show Complex.I ^ (2 : ℤ) = -1 by
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Complex.I_sq]]; ring
    · push_cast; linarith
    · push_cast; linarith
  · obtain ⟨h0, a1, a2, -⟩ := harg (y := -a) hs
    refine ⟨hb, isFinite_of_toVal_coe na, log_rot h0 ?_ ?_ ?_⟩
    · unfold cval; rw [fa, zpow_one]; push_cast
      linear_combination (fval a : ℂ) * Complex.I_mul_I
    · push_cast; linarith
    · push_cast; linarith
  · obtain ⟨h0, a1, a2, -⟩ := harg (y := a) hs
    refine ⟨isFinite_of_toVal_coe nb, ha, log_rot h0 ?_ ?_ ?_⟩
    · unfold cval; rw [fb, zpow_neg_one, Complex.inv_I]; push_cast
      linear_combination (fval a : ℂ) * Complex.I_mul_I
    · push_cast; linarith
    · push_cast; linarith

/-! ### Quarter turns -/

/-- The cosine of `x` quarter turns, or the sine for `sn`, rounded to 2 bits. -/
def quarterTurn (sn : Bool) (x : AzBigExpFloat) : AzBigExpFloat × Ordering :=
  fromPolarPart (some 4) sn one x 2 .Nearest

theorem quarterTurn_eq (sn : Bool) {x : AzBigExpFloat} (hx : x.isFinite = true) :
    quarterTurn sn x = roundVal 2 .Nearest (some ((cosSin sn (Real.pi / 2 * fval x) : ℝ) : EReal)) := by
  have hang : CSpec.angle (some 4) x.toVal = some (Real.pi / 2 * fval x) := by
    rw [toVal_of_isFinite hx]
    unfold CSpec.angle CSpec.toRadians
    rw [Option.bind_some, ite_eq_right (by simp), EReal.toReal_coe]
    congr 1
    show 2 * Real.pi * fval x / ((4 : ℕ) : ℝ) = _
    push_cast; ring
  unfold quarterTurn
  rw [fromPolarPart_eq, hang, polarPartSpec_some, mulTrig_one]
  rfl

theorem quarterTurn_toVal (sn : Bool) {x : AzBigExpFloat} (hx : x.isFinite = true)
    (h : (quarterTurn sn x).2 = .eq) :
    (quarterTurn sn x).1.toVal = some ((cosSin sn (Real.pi / 2 * fval x) : ℝ) : EReal) := by
  rw [quarterTurn_eq sn hx] at h ⊢
  exact toVal_of_roundVal_eq h

/-! ### The distance from the axis -/

/-- `ln |1 + it/s|`, accurate for a small `t / s`. -/
def axisLnEncl (p : ℕ) (s t : AzBigExpFloat) : ℕ → Encl :=
  let r := linEncl t zero s (fun _ => (one, one)) (fun _ => (zero, zero))
  let q := prodEncl (fun w => enclAbs (r w)) (fun w => enclAbs (r w))
  nearEncl 1 2 q (fun w => Encl.half (q w)) (linEncl one (-one) one (lnAbsRel p s t) (lnAbsRel p s zero))

theorem axisLnEncl_eCv (p : ℕ) {s t : AzBigExpFloat} (hs : s.isFinite = true) (ht : t.isFinite = true)
    (h0 : 0 < fval s) :
    ECv (axisLnEncl p s t) (Real.log ‖(⟨fval s, fval t⟩ : ℂ)‖ - Real.log (fval s)) := by
  have hz0 : zero.toVal = some ((0 : ℝ) : EReal) := by rw [toVal_zero, EReal.coe_zero]
  have hr := ECv.lin (toVal_of_isFinite ht) hz0 (toVal_of_isFinite hs) h0 (ECv.exact toVal_one') (ECv.exact hz0)
  rw [mul_one, mul_zero, add_zero] at hr
  have hq := hr.absEncl.prod (abs_nonneg _) hr.absEncl
  rw [abs_mul_abs_self] at hq
  set q := fval t / fval s * (fval t / fval s) with hqd
  have hq0 : 0 ≤ q := mul_self_nonneg _
  have hF := ECv.lin toVal_one' (toVal_neg_of_coe toVal_one') toVal_one' one_pos
    (lnAbsRel_eCv p hs ht (Or.inl h0.ne')) (lnAbsRel_eCv p hs (b := zero) rfl (Or.inl h0.ne'))
  have e1 : Real.log ‖(⟨fval s, fval zero⟩ : ℂ)‖ = Real.log (fval s) := by
    have : (⟨fval s, fval zero⟩ : ℂ) = (fval s : ℂ) := by apply Complex.ext <;> simp [show fval zero = 0 from rfl]
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
  rw [e1, div_one, one_mul, neg_one_mul, ← sub_eq_add_neg] at hF
  have hval : Real.log ‖(⟨fval s, fval t⟩ : ℂ)‖ - Real.log (fval s) = Real.log (1 + q) / 2 := by
    rw [Complex.norm_def, Complex.normSq_apply, Real.log_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]
    have : fval s * fval s + fval t * fval t = fval s * fval s * (1 + q) := by rw [hqd]; field_simp
    simp only [this]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul h0.ne' h0.ne']
    ring
  refine nearEncl_eCv (by norm_num) (by norm_num) hq hq.halfEncl hF fun r hr hr1 => ?_
  rw [hval]
  rw [abs_of_nonneg hq0] at hr
  have h1 : Real.log (1 + q) ≤ q := by have := Real.log_le_sub_one_of_pos (show 0 < 1 + q by linarith); linarith
  have h2 : q - q * q ≤ Real.log (1 + q) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (show 0 < 1 + q by linarith))
    have h4 : 1 - (1 + q)⁻¹ = q / (1 + q) := by field_simp; ring
    rw [h4, le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg (mul_nonneg hq0 hq0) hq0]
  have h3 : q * q ≤ r ^ 2 := by rw [pow_two]; exact mul_le_mul hr.le hr.le hq0 (hq0.trans hr.le)
  rw [abs_le]; constructor <;> linarith

/-! ### The bracket -/

theorem pow_float_of_pos {s u : AzBigExpFloat} (hs : s.isFinite = true) (hu : u.isFinite = true)
    (h0 : 0 < fval s) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    powPrecRound s u p mode = roundVal p mode (some ((fval s ^ fval u : ℝ) : EReal)) := by
  rw [powPrecRound_eq, toVal_of_isFinite hs, toVal_of_isFinite hu]
  have hne : ¬ (some ((fval s : ℝ) : EReal) = some 0 ∧
      ∃ b, some ((fval u : ℝ) : EReal) = some b ∧ Spec.IsNegOddInt b) := fun h => by
    have : fval s = 0 := by exact_mod_cast Option.some.inj h.1
    exact h0.ne' this
  unfold Spec.nanIf
  rw [ite_eq_right hne]
  unfold Spec.pow
  split_ifs with h1 h2
  · have : fval u = 0 := by exact_mod_cast Option.some.inj h1
    rw [this, Real.rpow_zero, EReal.coe_one]
  · have : fval s = 1 := by exact_mod_cast Option.some.inj h2
    rw [this, Real.one_rpow, EReal.coe_one]
  · congr 1
    show Spec.powVal _ _ = _
    rw [Spec.powVal_coe, ite_eq_right (EReal.coe_ne_top _), ite_eq_right (EReal.coe_ne_bot _),
      ite_eq_right (by exact_mod_cast h0.ne'), ite_eq_left (Or.inl (by exact_mod_cast h0)), EReal.toReal_coe]

/-- The precision up to which `s^u` is treated as exact: if `s^u u t / s` has at most `p + 1` bits, then `s^u` has at most
`p + 1` bits more than `s`. -/
def axisPrec (p : ℕ) (s : AzBigExpFloat) : ℕ := p + 1 + s.precision?.getD 1

instance (p : ℕ) (s : AzBigExpFloat) : NeZero (axisPrec p s) := ⟨by unfold axisPrec; omega⟩

/-- The bracket of a part of `(a + bi) ^ (u + vi)` next to an axis: exact terms, and the enclosure of the rest. -/
def axisData? (sn : Bool) (p : ℕ) [NeZero p] (a b u v : AzBigExpFloat) :
    Option (List AzBigExpFloat × (ℕ → Encl)) :=
  let k := axisRot a b
  let s := k.2.1
  let t := k.2.2
  if s.isPositive && (t.isZero || decide (expOf t + AzInt.ofInt 8 ≤ expOf s)) then
    let q := exactMul (ofAzInt (AzInt.ofInt k.1)) u
    let g := quarterTurn sn q
    let h := quarterTurn (!sn) q
    if g.2 = .eq ∧ h.2 = .eq then
      let r := powPrecRound s u (axisPrec p s) .Floor
      let exact := r.2 == .eq
      let R := if exact then r.1 else one
      let L := lnAbsRel p a b
      let T := argEncl a b
      let l := if exact then axisLnEncl p s t else L
      let D := argEncl s t
      let X := linEncl u (-v) one l T
      let Y := linEncl v u one L D
      some (nearData sn [exactMul R g.1] [exactMul R h.1] (X, Y) fun w =>
        let x := X w
        let y := Y w
        (memoAt w x X, memoAt w y Y))
    else none
  else none

theorem axisData?_spec (sn : Bool) (p : ℕ) [NeZero p] {u v : AzBigExpFloat} (ha : a.isFinite = true)
    (hb : b.isFinite = true) (hu : u.isFinite = true) (hv : v.isFinite = true)
    {d : List AzBigExpFloat × (ℕ → Encl)} (hd : axisData? sn p a b u v = some d) :
    ∃ x : ℝ, AllFinite d.1 ∧ ECv d.2 x ∧ realSum d.1 + x = partOf sn (cval a b ^ cval u v) := by
  unfold axisData? at hd
  dsimp only at hd
  by_cases h1 : ((axisRot a b).2.1.isPositive && ((axisRot a b).2.2.isZero ||
      decide (expOf (axisRot a b).2.2 + AzInt.ofInt 8 ≤ expOf (axisRot a b).2.1))) = true
  swap
  · rw [ite_eq_right h1] at hd; exact absurd hd (by simp)
  rw [ite_eq_left h1] at hd
  by_cases h2 : (quarterTurn sn (exactMul (ofAzInt (AzInt.ofInt (axisRot a b).1)) u)).2 = .eq ∧
      (quarterTurn (!sn) (exactMul (ofAzInt (AzInt.ofInt (axisRot a b).1)) u)).2 = .eq
  swap
  · rw [ite_eq_right h2] at hd; exact absurd hd (by simp)
  rw [ite_eq_left h2] at hd
  rw [Bool.and_eq_true] at h1
  obtain ⟨hs0, -⟩ := h1
  -- the rotated number
  have hsf : (axisRot a b).2.1.isFinite = true := by
    unfold axisRot at hs0 ⊢
    split_ifs at hs0 ⊢
    exacts [ha, isFinite_of_toVal_coe (toVal_neg_of_coe (toVal_of_isFinite ha)),
      isFinite_of_toVal_coe (toVal_neg_of_coe (toVal_of_isFinite ha)), hb,
      isFinite_of_toVal_coe (toVal_neg_of_coe (toVal_of_isFinite hb))]
  have hs := fval_pos_of_isPositive hs0 hsf
  have hab : fval a ≠ 0 ∨ fval b ≠ 0 := by
    by_contra hc
    push Not at hc
    unfold axisRot at hs
    have fa := fval_of_toVal_coe (toVal_neg_of_coe (toVal_of_isFinite ha))
    have fb := fval_of_toVal_coe (toVal_neg_of_coe (toVal_of_isFinite hb))
    split_ifs at hs <;> simp only [fa, fb, hc.1, hc.2, neg_zero, lt_self_iff_false] at hs
  obtain ⟨-, htf, hlog⟩ := axisRot_spec ha hb hs
  set k := (axisRot a b).1
  set s := (axisRot a b).2.1
  set t := (axisRot a b).2.2
  have hk := toVal_ofAzInt (AzInt.ofInt k)
  rw [AzInt.toInt_ofInt] at hk
  have hq := toVal_exactMul_coe hk (toVal_of_isFinite hu)
  have hqf := isFinite_of_toVal_coe hq
  have hqv := fval_of_toVal_coe hq
  set q := exactMul (ofAzInt (AzInt.ofInt k)) u
  have g1 := quarterTurn_toVal sn hqf h2.1
  have g2 := quarterTurn_toVal (!sn) hqf h2.2
  -- the numbers are not `0`
  have hζ : cval s t ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp [cval] at this
    linarith
  have hz : cval a b ≠ 0 := fun h => by
    rcases hab with h' | h'
    · exact h' (by have := congrArg Complex.re h; simpa [cval] using this)
    · exact h' (by have := congrArg Complex.im h; simpa [cval] using this)
  have ec : ∀ x y : AzBigExpFloat, (⟨fval x, fval y⟩ : ℂ) = cval x y := fun x y => by
    unfold cval; apply Complex.ext <;> simp
  have hL := lnAbsRel_eCv p ha hb hab
  have hT := argEncl_eCv ha hb hab
  have hD := argEncl_eCv hsf htf (Or.inl hs.ne')
  have hl := axisLnEncl_eCv p hsf htf hs
  rw [ec] at hL hT hD hl
  have huv := toVal_of_isFinite hu
  have hvv := toVal_of_isFinite hv
  have hY := ECv.lin hvv huv toVal_one' one_pos hL hD
  -- the logarithms
  have hre := congrArg Complex.re hlog
  have him := congrArg Complex.im hlog
  simp only [Complex.add_re, Complex.add_im, Complex.log_re, Complex.log_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero] at hre him
  -- the exact factor
  set r := powPrecRound s u (axisPrec p s) .Floor with hr
  rw [pow_float_of_pos hsf hu hs] at hr
  set ex := r.2 == .eq with hex
  set lam := if ex then Real.log ‖cval s t‖ - Real.log (fval s) else Real.log ‖cval a b‖ with hlam
  set Rv := if ex then fval s ^ fval u else 1 with hRv
  have hR : (if ex then r.1 else one).toVal = some (Rv : EReal) := by
    by_cases h : ex = true
    · rw [hRv, ite_eq_left h, ite_eq_left h]
      have h' : r.2 = .eq := by rw [hex] at h; exact beq_iff_eq.mp h
      rw [hr] at h' ⊢
      exact toVal_of_roundVal_eq h'
    · rw [hRv, ite_eq_right h, ite_eq_right h]; exact toVal_one'
  have hX : ECv (linEncl u (-v) one (if ex then axisLnEncl p s t else lnAbsRel p a b) (argEncl a b))
      ((fval u * lam + -fval v * Complex.arg (cval a b)) / 1) := by
    refine ECv.lin huv (toVal_neg_of_coe hvv) toVal_one' one_pos ?_ hT
    rw [hlam]
    split_ifs
    exacts [hl, hL]
  have c1 := toVal_exactMul_coe hR g1
  have c2 := toVal_exactMul_coe hR g2
  have fin1 : ∀ {y : AzBigExpFloat} {c : ℝ}, y.toVal = some (c : EReal) → AllFinite [y] ∧ realSum [y] = c :=
    fun {y c} hy => ⟨fun x hx => by rw [List.mem_singleton.mp hx]; exact isFinite_of_toVal_coe hy, by
      rw [realSum_cons, realSum_nil, add_zero, fval_of_toVal_coe hy]⟩
  -- the factor `i^(ku) s^u`
  set Z : ℂ := (Rv : ℂ) * Complex.exp (((Real.pi / 2 * fval q : ℝ) : ℂ) * Complex.I) with hZ
  have hZp : ∀ sn : Bool, partOf sn Z = Rv * cosSin sn (Real.pi / 2 * fval q) := fun sn => by
    unfold partOf cosSin
    rw [hZ, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    cases sn <;> rfl
  rw [Option.some.injEq] at hd
  subst hd
  obtain ⟨x, x1, x2, x3⟩ := nearData_spec sn (fin1 c1).1 (fin1 c2).1
    (F := fun w => (memoAt w (linEncl u (-v) one (if ex then axisLnEncl p s t else lnAbsRel p a b) (argEncl a b) w)
      (linEncl u (-v) one (if ex then axisLnEncl p s t else lnAbsRel p a b) (argEncl a b)),
      memoAt w (linEncl v u one (lnAbsRel p a b) (argEncl s t) w) (linEncl v u one (lnAbsRel p a b) (argEncl s t))))
    (fun w => by rw [memoAt_eq, memoAt_eq]) hX hY (Z := Z) (by rw [(fin1 c1).2, hZp]) (by rw [(fin1 c2).2, hZp])
  refine ⟨x, x1, x2, x3.trans ?_⟩
  congr 1
  -- the value
  rw [Complex.cpow_def_of_ne_zero hz, hZ]
  have hRe : (Rv : ℂ) = Complex.exp ((if ex then fval u * Real.log (fval s) else 0 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, hRv]
    split_ifs
    · rw [Real.rpow_def_of_pos hs, mul_comm]
    · rw [Real.exp_zero]
  rw [hRe, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [hqv]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero, Complex.log_re, Complex.log_im, div_one]
    simp only [show (cval u v).re = fval u by simp [cval], show (cval u v).im = fval v by simp [cval]]
    rw [hlam]
    split_ifs
    · rw [hre]; ring
    · ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_add, add_zero, Complex.log_re, Complex.log_im, div_one]
    simp only [show (cval u v).re = fval u by simp [cval], show (cval u v).im = fval v by simp [cval]]
    rw [him]; ring

end Azurite.AzBigExpFloat
