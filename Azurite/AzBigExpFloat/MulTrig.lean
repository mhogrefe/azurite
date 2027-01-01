/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.ExpParts
public import Azurite.AzBigExpFloat.Equiv.SumDiv
public import Azurite.AzBigExpFloat.Equiv.SinCosWithPeriodBracket
public import Azurite.AzBigExpFloat.Equiv.SinWithPeriod
public import Azurite.AzBigExpFloat.Equiv.CosWithPeriod
public import Azurite.AzBigExpFloat.Equiv.SinCosRatBracket

@[expose] public section

/-!
# A number times a cosine or a sine, rounded once

`mulTrigPrecRound turn sn n d m E u` is `(n / d) f(x)`, correctly rounded, where `f` is `cos` or `sin`
(`sn`) and the angle is `x = t` or `x = 2πt` (`turn`) for `t = m 2^E / u > 0`.  Here `n` is a nonzero float,
`d` a positive one, and `m`, `u` are positive integers, so that floats and rationals are both covered, for
the factor and for the angle.  It is the common kernel of the functions that convert from polar form.

* In turns the cosine or sine may be rational: by Niven's theorem it is then `0`, `±1/2` or `±1`
  (`trigExact?`), and the result is one correctly rounded quotient.
* Otherwise the value is irrational, and a certified Ziv loop (no fuel) runs on brackets of the form
  `(c + n A) / d` for an enclosure `A` (`quotEncl`).  The bracket is never formed, only rounded
  (`sumDivPrecRound`), so gaps between exponents cost nothing.
* For a tiny angle `r cos x` is extremely close to `r`, and `r sin x` to `r x` (which is a short number when
  `x` is rational), so a bracket of the cosine would have to be extremely precise.  With `x < 2^e`,
  both `cos x − 1` and `sin x / x − 1` lie in `[−2^(2e), −2^(2e − 9)]`: at working precisions up to `2|e|`
  this is the enclosure, around `c = r` or `c = r x`.  The first round of the loop then almost always
  succeeds.  `sin (2πt)` is not close to a short number, and only needs a small relative error.
-/

namespace Azurite.AzBigExpFloat

open Filter Topology

/-! ### Brackets of a quotient -/

/-- The bracket `(c + n A) / d`, for `d > 0`, given by its rounding procedures. -/
def quotEncl (c n d : AzBigExpFloat) (A : Encl) : Roundable × Roundable :=
  if n.isNegative then
    (fun p mode => sumDivPrecRound [c, exactMul n A.2] d p mode,
      fun p mode => sumDivPrecRound [c, exactMul n A.1] d p mode)
  else
    (fun p mode => sumDivPrecRound [c, exactMul n A.1] d p mode,
      fun p mode => sumDivPrecRound [c, exactMul n A.2] d p mode)

theorem rounds_quot {c n d a : AzBigExpFloat} {cv nv dv av : ℝ} (hc : c.toVal = some (cv : EReal))
    (hn : n.toVal = some (nv : EReal)) (hd : d.toVal = some (dv : EReal)) (hd0 : 0 < dv)
    (ha : a.toVal = some (av : EReal)) :
    Rounds (fun p mode => sumDivPrecRound [c, exactMul n a] d p mode) ((cv + nv * av) / dv) :=
  fun p _ mode => by
    have hdv := fval_of_toVal_coe hd
    beta_reduce
    rw [sumDivPrecRound_eq _ (isFinite_of_toVal_coe hd) (by rw [hdv]; exact hd0), hdv]
    have hm : (exactMul n a).toVal = some ((nv * av : ℝ) : EReal) := by
      rw [toVal_exactMul, hn, ha, Option.bind_some, Option.bind_some, Spec.mul_coe_coe]
    have hs : Spec.sum [c, exactMul n a] = some ((cv + nv * av : ℝ) : EReal) := by
      simp only [Spec.sum, List.foldr_cons, List.foldr_nil, hc, hm, Option.bind_some]
      rw [← EReal.coe_zero, Spec.add_coe_coe, Option.bind_some, Spec.add_coe_coe, add_zero]
    rw [hs, Option.bind_some, Spec.div_coe_coe _ _ hd0.ne']

theorem quotEncl_spec {c n d : AzBigExpFloat} {cv nv dv x δ : ℝ} (hc : c.toVal = some (cv : EReal))
    (hn : n.toVal = some (nv : EReal)) (hd : d.toVal = some (dv : EReal)) (hd0 : 0 < dv) {A : Encl}
    (hA : IsEnclW A x δ) :
    ∃ lv hv : ℝ, Rounds (quotEncl c n d A).1 lv ∧ Rounds (quotEncl c n d A).2 hv ∧
      lv ≤ (cv + nv * x) / dv ∧ (cv + nv * x) / dv ≤ hv ∧ hv - lv ≤ |nv| * δ / dv := by
  obtain ⟨lo, hi, hlo, hhi, h1, h2, h3⟩ := hA
  have hsg := toVal_sign_of_isNegative hn
  unfold quotEncl
  split_ifs with hs
  · have hn0 := hsg.1 hs
    refine ⟨_, _, rounds_quot hc hn hd hd0 hhi, rounds_quot hc hn hd hd0 hlo, ?_, ?_, ?_⟩
    · exact div_le_div_of_nonneg_right (by nlinarith) hd0.le
    · exact div_le_div_of_nonneg_right (by nlinarith) hd0.le
    · rw [← sub_div, abs_of_neg hn0]
      exact div_le_div_of_nonneg_right (by nlinarith) hd0.le
  · have hn0 := hsg.2 (by simpa using hs)
    refine ⟨_, _, rounds_quot hc hn hd hd0 hlo, rounds_quot hc hn hd hd0 hhi, ?_, ?_, ?_⟩
    · exact div_le_div_of_nonneg_right (by nlinarith) hd0.le
    · exact div_le_div_of_nonneg_right (by nlinarith) hd0.le
    · rw [← sub_div, abs_of_nonneg hn0]
      exact div_le_div_of_nonneg_right (by nlinarith) hd0.le

/-! ### The angle -/

/-- `m 2^E / u`. -/
noncomputable def angleVal (m : AzNat) (E : AzInt) (u : AzNat) : ℝ :=
  (m.toNat : ℝ) * (2 : ℝ) ^ E.toInt / u.toNat

/-- `cos t`, `sin t`, `cos (2πt)` or `sin (2πt)`. -/
noncomputable def trigFn (turn sn : Bool) (t : ℝ) : ℝ :=
  let x := if turn then 2 * Real.pi * t else t
  if sn then Real.sin x else Real.cos x

/-- `m 2^E / u` as a rational. -/
def angleRat (m : AzNat) (E : AzInt) (u : AzNat) : AzRat :=
  if E.sign then AzRat.ofAzNats (m <<< E.abs.toNat) u else AzRat.ofAzNats m (u <<< E.abs.toNat)

theorem toRat_angleRat (m : AzNat) (E : AzInt) (u : AzNat) :
    ((AzRat.toRat (angleRat m E u) : ℚ) : ℝ) = angleVal m E u := by
  have htoInt : E.toInt = if E.sign then (E.abs.toNat : ℤ) else -(E.abs.toNat : ℤ) := rfl
  unfold angleRat angleVal
  rw [htoInt]
  split_ifs
  · rw [AzRat.toRat_ofAzNats, toNat_shiftLeft', zpow_natCast]; push_cast; rfl
  · rw [AzRat.toRat_ofAzNats, toNat_shiftLeft', zpow_neg, zpow_natCast]; push_cast
    rw [← div_eq_mul_inv, div_div, mul_comm (u.toNat : ℝ)]

/-- An exponent `e` with `x < 2^e` for the angle `x = m 2^E / u`, or `2π` times that. -/
def angleExp (turn : Bool) (m : AzNat) (E : AzInt) (u : AzNat) : AzInt :=
  E + AzInt.ofInt ((m.size : Int) - u.size + (if turn then 4 else 1))

theorem angle_bounds (turn : Bool) {m u : AzNat} (E : AzInt) (hm : m ≠ 0) (hu : u ≠ 0) :
    (2 : ℝ) ^ ((angleExp turn m E u).toInt - 3)
        ≤ (if turn then 2 * Real.pi * angleVal m E u else angleVal m E u) ∧
      (if turn then 2 * Real.pi * angleVal m E u else angleVal m E u)
        < (2 : ℝ) ^ (angleExp turn m E u).toInt := by
  obtain ⟨m1, m2⟩ := AzNat.size_bounds m hm
  obtain ⟨u1, u2⟩ := AzNat.size_bounds u hu
  have hms := size_pos_of_ne_zero hm
  have hus := size_pos_of_ne_zero hu
  have m1' : (2 : ℝ) ^ ((m.size : ℤ) - 1) ≤ m.toNat := by
    rw [show (m.size : ℤ) - 1 = ((m.size - 1 : ℕ) : ℤ) by omega, zpow_natCast]; exact_mod_cast m1
  have m2' : (m.toNat : ℝ) < (2 : ℝ) ^ (m.size : ℤ) := by rw [zpow_natCast]; exact_mod_cast m2
  have u1' : (2 : ℝ) ^ ((u.size : ℤ) - 1) ≤ u.toNat := by
    rw [show (u.size : ℤ) - 1 = ((u.size - 1 : ℕ) : ℤ) by omega, zpow_natCast]; exact_mod_cast u1
  have u2' : (u.toNat : ℝ) < (2 : ℝ) ^ (u.size : ℤ) := by rw [zpow_natCast]; exact_mod_cast u2
  have two : (2 : ℝ) ≠ 0 := two_ne_zero
  have hu0 : (0 : ℝ) < u.toNat := lt_of_lt_of_le (by positivity) u1'
  have hE : (0 : ℝ) < (2 : ℝ) ^ E.toInt := by positivity
  set q : ℤ := E.toInt + m.size - u.size with hq
  have hlo : (2 : ℝ) ^ (q - 1) ≤ angleVal m E u := by
    unfold angleVal
    rw [le_div_iff₀ hu0]
    calc (2 : ℝ) ^ (q - 1) * u.toNat ≤ (2 : ℝ) ^ (q - 1) * (2 : ℝ) ^ (u.size : ℤ) := by gcongr
      _ = (2 : ℝ) ^ ((m.size : ℤ) - 1) * (2 : ℝ) ^ E.toInt := by
          rw [← zpow_add₀ two, ← zpow_add₀ two]; congr 1; omega
      _ ≤ _ := by gcongr
  have hhi : angleVal m E u < (2 : ℝ) ^ (q + 1) := by
    unfold angleVal
    rw [div_lt_iff₀ hu0]
    calc (m.toNat : ℝ) * (2 : ℝ) ^ E.toInt < (2 : ℝ) ^ (m.size : ℤ) * (2 : ℝ) ^ E.toInt := by gcongr
      _ = (2 : ℝ) ^ (q + 1) * (2 : ℝ) ^ ((u.size : ℤ) - 1) := by
          rw [← zpow_add₀ two, ← zpow_add₀ two]; congr 1; omega
      _ ≤ _ := by gcongr
  have he : (angleExp turn m E u).toInt = q + if turn then 4 else 1 := by
    unfold angleExp
    rw [AzInt.toInt_add, AzInt.toInt_ofInt]; omega
  rw [he]
  have hp1 := Real.pi_gt_three
  have hp2 := Real.pi_le_four
  have hq0 : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  rw [zpow_sub_one₀ two] at hlo
  rw [zpow_add_one₀ two] at hhi
  cases turn with
  | true =>
    simp only [↓reduceIte]
    rw [show q + 4 - 3 = q + 1 by ring, zpow_add_one₀ two, zpow_add₀ two]
    norm_num
    constructor <;> nlinarith
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show q + 1 - 3 = q - 2 by ring, zpow_sub₀ two, zpow_add_one₀ two]
    norm_num
    exact ⟨by linarith, hhi⟩

/-! ### Tiny angles -/

/-- `[−2^(2e), −2^(2e − 9)]`, which contains `cos x − 1` and `sin x / x − 1` for `2^(e − 3) ≤ x < 2^e ≤ 1`. -/
def tinyTrigEncl (e : AzInt) : Encl :=
  (-powerOf2 (e + e), -powerOf2 (e + e - AzInt.ofInt 9))

theorem tinyTrigEncl_spec (sn : Bool) {e : AzInt} {x : ℝ} (he : e.toInt ≤ 0)
    (h1 : (2 : ℝ) ^ (e.toInt - 3) ≤ x) (h2 : x < (2 : ℝ) ^ e.toInt) :
    IsEnclW (tinyTrigEncl e) (if sn then Real.sin x / x - 1 else Real.cos x - 1) 1 := by
  set b := (2 : ℝ) ^ e.toInt with hb
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) he
  rw [zpow_sub₀ two_ne_zero, ← hb] at h1
  norm_num at h1
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) h1
  have hx1 : x ≤ 1 := h2.le.trans hb1
  have hlo : (2 : ℝ) ^ (e + e).toInt = b * b := by rw [AzInt.toInt_add, zpow_add₀ two_ne_zero]
  have hhi : (2 : ℝ) ^ (e + e - AzInt.ofInt 9).toInt = b * b / 512 := by
    rw [AzInt.toInt_sub, zpow_sub₀ two_ne_zero, hlo, AzInt.toInt_ofInt]; norm_num
  have hxb : x * x ≤ b * b := by nlinarith
  have hxb' : b * b / 64 ≤ x * x := by nlinarith
  have hbb : b * b ≤ 1 := by nlinarith
  refine ⟨-(b * b), -(b * b / 512), ?_, ?_, ?_, ?_, by nlinarith⟩
  · exact toVal_neg_of_coe (by rw [toVal_powerOf2, hlo])
  · exact toVal_neg_of_coe (by rw [toVal_powerOf2, hhi])
  · cases sn with
    | true =>
      simp only [↓reduceIte]
      have h := Real.sin_gt_sub_cube hx0
      have : 1 - x * x ≤ Real.sin x / x := by
        rw [le_div_iff₀ hx0]
        have : 0 < x ^ 3 := by positivity
        nlinarith
      linarith
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have := Real.one_sub_sq_div_two_le_cos (x := x)
      nlinarith
  · cases sn with
    | true =>
      simp only [↓reduceIte]
      have h := (abs_le.mp (Real.sin_bound (abs_le.mpr ⟨by linarith, hx1⟩))).2
      rw [abs_of_pos hx0] at h
      have h4 : x ^ 5 ≤ x ^ 3 := pow_le_pow_of_le_one hx0.le hx1 (by norm_num)
      have : Real.sin x / x ≤ 1 - x * x / 7 := by
        rw [div_le_iff₀ hx0]
        nlinarith [pow_pos hx0 3]
      linarith
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h := (abs_le.mp (Real.cos_bound (abs_le.mpr ⟨by linarith, hx1⟩))).2
      rw [abs_of_pos hx0] at h
      have h4 : x ^ 4 ≤ x ^ 2 := pow_le_pow_of_le_one hx0.le hx1 (by norm_num)
      nlinarith

theorem toInt_of_tinyExtra_pos {e : AzInt} (h : 0 < tinyExtra e) : e.toInt ≤ 0 := by
  unfold tinyExtra at h
  unfold AzInt.toInt
  split_ifs at h ⊢
  · omega
  · omega

/-! ### The bracket -/

/-- An enclosure of the cosine or sine. -/
def trigEncl (turn sn : Bool) (m : AzNat) (E : AzInt) (u : AzNat) (w : ℕ) : Encl :=
  if turn then
    if sn then
      if w ≤ 2 * tinyExtra (angleExp turn m E u) then sinPeriodTinyBracket m u E (angleExp turn m E u) w
      else sinPeriodBracket (periodFrac m E u) w
    else cosPeriodBracket (periodFrac m E u) w
  else if sn then sinRatBracket (angleRat m E u) w else cosRatBracket (angleRat m E u) w

/-- The bracket of `(n / d) f(x)` for a tiny angle: around `n / d`, or `n x / d` for the sine. -/
def trigTinyApprox (sn : Bool) (n d : AzBigExpFloat) (m : AzNat) (E : AzInt) (u : AzNat) (e : AzInt) :
    Roundable × Roundable :=
  if sn then
    let c := exactMul n (ofAzNat m <<< E)
    quotEncl c c (exactMul d (ofAzNat u)) (tinyTrigEncl e)
  else quotEncl n n d (tinyTrigEncl e)

/-- The bracket of `(n / d) f(x)`. -/
def trigApprox (turn sn : Bool) (n d : AzBigExpFloat) (m : AzNat) (E : AzInt) (u : AzNat) (w : ℕ) :
    Roundable × Roundable :=
  if (turn && sn) = false ∧ w ≤ 2 * tinyExtra (angleExp turn m E u) then
    trigTinyApprox sn n d m E u (angleExp turn m E u)
  else quotEncl zero n d (trigEncl turn sn m E u w)

theorem trig_periodFrac (sn : Bool) (m : AzNat) (E : AzInt) {u : AzNat} (hu : u ≠ 0) :
    trigFn true sn (angleVal m E u)
      = trigFn true sn ((AzRat.toRat (periodFrac m E u) : ℚ) : ℝ) := by
  obtain ⟨k, hk, -, -⟩ := periodFrac_spec m E hu
  have h : 2 * Real.pi * angleVal m E u
      = 2 * Real.pi * ((AzRat.toRat (periodFrac m E u) : ℚ) : ℝ) + k * (2 * Real.pi) := by
    unfold angleVal; rw [hk]; ring
  unfold trigFn
  simp only [↓reduceIte]
  rw [h, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]

theorem trigEncl_eCv (turn sn : Bool) {m : AzNat} (E : AzInt) {u : AzNat} (hm : m ≠ 0) (hu : u ≠ 0) :
    ECv (trigEncl turn sn m E u) (trigFn turn sn (angleVal m E u)) := by
  obtain ⟨b1, b2⟩ := angle_bounds turn E hm hu
  have hm0 : 0 < m.toNat := Nat.pos_of_ne_zero (toNat_ne_zero_of_ne_zero hm)
  have hu0 : 0 < u.toNat := Nat.pos_of_ne_zero (toNat_ne_zero_of_ne_zero hu)
  cases turn with
  | true =>
    simp only [↓reduceIte] at b1 b2
    obtain ⟨-, -, hr0, hr1⟩ := periodFrac_spec m E hu
    cases sn with
    | false =>
      obtain ⟨ε, hε, h⟩ : ECv (cosPeriodBracket (periodFrac m E u))
          (Real.cos (2 * Real.pi * ((AzRat.toRat (periodFrac m E u) : ℚ) : ℝ))) :=
        ⟨cosPeriodEps, tendsto_cosPeriodEps, fun w hw => cosPeriodBracket_spec _ hr0 hr1 hw⟩
      refine ⟨ε, hε, fun w hw => ?_⟩
      rw [trig_periodFrac _ _ _ hu]
      exact h w hw
    | true =>
      set k := tinyExtra (angleExp true m E u) with hk
      -- the width of the tiny bracket does not matter, since it is only used up to `2k`
      have htiny : ∀ w, 64 ≤ w → w ≤ 2 * k → ∃ δ : ℝ, IsEnclW
          (sinPeriodTinyBracket m u E (angleExp true m E u) w)
          (Real.sin (2 * Real.pi * angleVal m E u)) δ := fun w hw hwk => by
        obtain ⟨lo, hi, hlo, hhi, h1, h2⟩ := sinPeriodTinyBracket_spec hm0 hu0 E
          (toInt_of_tinyExtra_pos (by omega)) hw b2
        exact ⟨hi - lo, lo, hi, hlo, hhi, h1.le, h2.le, le_rfl⟩
      classical
      refine ⟨fun w => if h : 64 ≤ w ∧ w ≤ 2 * k then (htiny w h.1 h.2).choose else sinPeriodEps w,
        tendsto_sinPeriodEps.congr' ?_, fun w hw => ?_⟩
      · filter_upwards [eventually_gt_atTop (2 * k)] with w hw
        rw [dite_eq_right (by omega)]
      · unfold trigEncl
        beta_reduce
        simp only [↓reduceIte, ← hk]
        split_ifs with h1 h2 h2
        · exact (htiny w hw h1).choose_spec
        · exact absurd ⟨hw, h1⟩ h2
        · exact absurd h2.2 h1
        · rw [trig_periodFrac _ _ _ hu]
          exact sinPeriodBracket_spec _ hr0 hr1 hw
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at b1
    have ht0 : 0 < angleVal m E u := lt_of_lt_of_le (by positivity) b1
    cases sn with
    | false =>
      refine ⟨_, tendsto_cosRatEps (angleRat m E u), fun w hw => ?_⟩
      have h := cosRatBracket_spec (angleRat m E u) hw
      rw [toRat_angleRat] at h
      exact h
    | true =>
      refine ⟨_, tendsto_sinRatEps (angleRat m E u), fun w hw => ?_⟩
      have h := sinRatBracket_spec (angleRat m E u) hw
      rw [toRat_angleRat, abs_of_pos ht0] at h
      exact h

section

variable {turn sn : Bool} {n d : AzBigExpFloat} {nv dv : ℝ} {m : AzNat} {E : AzInt} {u : AzNat}

theorem trigTinyApprox_spec (hc : (turn && sn) = false) (hn : n.toVal = some (nv : EReal))
    (hd : d.toVal = some (dv : EReal)) (hd0 : 0 < dv) (hm : m ≠ 0) (hu : u ≠ 0)
    (hk : 0 < tinyExtra (angleExp turn m E u)) :
    ∃ δ lv hv : ℝ, Rounds (trigTinyApprox sn n d m E u (angleExp turn m E u)).1 lv ∧
      Rounds (trigTinyApprox sn n d m E u (angleExp turn m E u)).2 hv ∧
      lv ≤ nv / dv * trigFn turn sn (angleVal m E u) ∧
      nv / dv * trigFn turn sn (angleVal m E u) ≤ hv ∧ hv - lv ≤ δ := by
  obtain ⟨b1, b2⟩ := angle_bounds turn E hm hu
  have hA := tinyTrigEncl_spec sn (toInt_of_tinyExtra_pos hk) b1 b2
  unfold trigTinyApprox
  cases sn with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hA ⊢
    obtain ⟨lv, hv, r1, r2, h1, h2, h3⟩ := quotEncl_spec hn hn hd hd0 hA
    have e : (nv + nv * (Real.cos (if turn = true then 2 * Real.pi * angleVal m E u else angleVal m E u) - 1))
        / dv = nv / dv * trigFn turn false (angleVal m E u) := by
      unfold trigFn; simp only [Bool.false_eq_true, ↓reduceIte]; ring
    exact ⟨_, lv, hv, r1, r2, e ▸ h1, e ▸ h2, h3⟩
  | true =>
    obtain rfl : turn = false := by simpa using hc
    simp only [Bool.false_eq_true, ↓reduceIte] at hA b1 ⊢
    have ht0 : 0 < angleVal m E u := lt_of_lt_of_le (by positivity) b1
    have hu0 : (0 : ℝ) < u.toNat := by
      exact_mod_cast Nat.pos_of_ne_zero (toNat_ne_zero_of_ne_zero hu)
    have hcv : (exactMul n (ofAzNat m <<< E)).toVal
        = some ((nv * ((m.toNat : ℝ) * (2 : ℝ) ^ E.toInt) : ℝ) : EReal) := by
      rw [toVal_exactMul, hn, toVal_shiftLeft_of_toVal (toVal_ofAzNat m), Option.bind_some,
        Option.bind_some, Spec.mul_coe_coe]
    have hdv : (exactMul d (ofAzNat u)).toVal = some ((dv * u.toNat : ℝ) : EReal) := by
      rw [toVal_exactMul, hd, toVal_ofAzNat, Option.bind_some, Option.bind_some, Spec.mul_coe_coe]
    obtain ⟨lv, hv, r1, r2, h1, h2, h3⟩ := quotEncl_spec hcv hcv hdv (mul_pos hd0 hu0) hA
    have e : (nv * ((m.toNat : ℝ) * (2 : ℝ) ^ E.toInt) + nv * ((m.toNat : ℝ) * (2 : ℝ) ^ E.toInt)
        * (Real.sin (angleVal m E u) / angleVal m E u - 1)) / (dv * u.toNat)
        = nv / dv * trigFn false true (angleVal m E u) := by
      have h0 : (m.toNat : ℝ) * (2 : ℝ) ^ E.toInt = angleVal m E u * u.toNat := by
        unfold angleVal; field_simp
      unfold trigFn
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [h0]
      field_simp
      ring
    exact ⟨_, lv, hv, r1, r2, e ▸ h1, e ▸ h2, h3⟩

theorem trigApprox_spec (turn sn : Bool) (hn : n.toVal = some (nv : EReal))
    (hd : d.toVal = some (dv : EReal)) (hd0 : 0 < dv) (E : AzInt) (hm : m ≠ 0) (hu : u ≠ 0) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ w, 64 ≤ w → ∃ lv hv : ℝ,
      Rounds (trigApprox turn sn n d m E u w).1 lv ∧ Rounds (trigApprox turn sn n d m E u w).2 hv ∧
      lv ≤ nv / dv * trigFn turn sn (angleVal m E u) ∧
      nv / dv * trigFn turn sn (angleVal m E u) ≤ hv ∧ hv - lv ≤ ε w := by
  obtain ⟨ε, hε, h⟩ := trigEncl_eCv turn sn E hm hu
  set k := tinyExtra (angleExp turn m E u) with hk
  classical
  refine ⟨fun w => if hc : (turn && sn) = false ∧ 0 < k ∧ w ≤ 2 * k then
    (trigTinyApprox_spec hc.1 hn hd hd0 hm hu hc.2.1).choose else |nv| * ε w / dv, ?_, fun w hw => ?_⟩
  · have h0 := (hε.const_mul |nv|).div_const dv
    rw [mul_zero, zero_div] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (2 * k)] with w hw
    rw [dite_eq_right (fun hc => by omega)]
  · unfold trigApprox
    beta_reduce
    rw [← hk]
    split_ifs with h1 h2 h2
    · exact (trigTinyApprox_spec h2.1 hn hd hd0 hm hu h2.2.1).choose_spec
    · exact absurd ⟨h1.1, by omega, h1.2⟩ h2
    · exact absurd ⟨h2.1, h2.2.2⟩ h1
    · obtain ⟨lv, hv, r1, r2, h3, h4, h5⟩ := quotEncl_spec (c := zero) (cv := 0)
        (by rw [toVal_zero, EReal.coe_zero]) hn hd hd0 (h w hw)
      rw [zero_add, mul_div_right_comm] at h3 h4
      exact ⟨lv, hv, r1, r2, h3, h4, h5⟩

end

/-! ### Rational cosines and sines -/

/-- The value of the cosine or sine if it is rational: `0`, `±1/2` or `±1`. -/
def trigExact? (turn sn : Bool) (m : AzNat) (E : AzInt) (u : AzNat) : Option AzBigExpFloat :=
  if turn = false ∨ 0 < tinyExtra (angleExp turn m E u) then none
  else
    let r := periodFrac m E u
    if sn then
      if r.den = AzNat.ofNat 1 ∨ r.den = AzNat.ofNat 2 then some zero
      else if r.den = AzNat.ofNat 4 then some (signedPow2 (decide (r.num = AzNat.ofNat 1)) 0)
      else if r.den = AzNat.ofNat 12 then
        some (signedPow2 (decide (r.num = AzNat.ofNat 1 ∨ r.num = AzNat.ofNat 5)) (-1))
      else none
    else
      if r.den = AzNat.ofNat 1 then some one
      else if r.den = AzNat.ofNat 2 then some (-one)
      else if r.den = AzNat.ofNat 4 then some zero
      else if r.den = AzNat.ofNat 3 then some (-(one <<< AzInt.ofInt (-1)))
      else if r.den = AzNat.ofNat 6 then some (one <<< AzInt.ofInt (-1))
      else none

theorem trigExact?_some {turn sn : Bool} {m : AzNat} {E : AzInt} {u : AzNat} (hu : u ≠ 0)
    {v : AzBigExpFloat} (h : trigExact? turn sn m E u = some v) :
    v.toVal = some ((trigFn turn sn (angleVal m E u) : ℝ) : EReal) := by
  obtain ⟨-, -, hr0, hr1⟩ := periodFrac_spec m E hu
  unfold trigExact? at h
  dsimp only at h
  split_ifs at h with h0 hs h1 h4 h12 h1 h2 h4 h3 h6
  all_goals
    obtain rfl : turn = true := by simpa using (not_or.mp h0).1
    rw [trig_periodFrac _ _ _ hu]
    rw [Option.some.injEq] at h
    subst h
    unfold trigFn
    simp only [↓reduceIte, hs, Bool.false_eq_true]
  · rw [sin_two_pi_mul_rat_of_den_dvd_two (by
      rcases h1 with h1 | h1 <;> rw [den_toRat_eq h1]; norm_num), toVal_zero, EReal.coe_zero]
  · rw [sin_two_pi_mul_toRat_of_den_eq_four hr0 hr1 h4, toVal_signedPow2]
    simp
  · rw [sin_two_pi_mul_toRat_of_den_eq_twelve hr0 hr1 h12, toVal_signedPow2]
    simp only [decide_eq_true_eq]
    split_ifs <;> norm_num
  · rw [cos_two_pi_mul_rat_of_den_eq_one (den_toRat_eq h1), toVal_one']
  · rw [cos_two_pi_mul_rat_of_den_eq_two (den_toRat_eq h2), toVal_neg_one]
  · rw [cos_two_pi_mul_rat_of_den_eq_four (den_toRat_eq h4), toVal_zero, EReal.coe_zero]
  · rw [cos_two_pi_mul_rat_of_den_eq_three (den_toRat_eq h3), toVal_neg_one_half]
  · rw [cos_two_pi_mul_rat_of_den_eq_six (den_toRat_eq h6), toVal_one_half]

theorem trigExact?_none {turn sn : Bool} {m : AzNat} {E : AzInt} {u : AzNat} (hm : m ≠ 0) (hu : u ≠ 0)
    (h : trigExact? turn sn m E u = none) : Irrational (trigFn turn sn (angleVal m E u)) := by
  obtain ⟨b1, b2⟩ := angle_bounds turn E hm hu
  have hrat := toRat_angleRat m E u
  set q : ℚ := AzRat.toRat (angleRat m E u) with hq
  cases turn with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at b1
    have ht0 : 0 < angleVal m E u := lt_of_lt_of_le (by positivity) b1
    have hq0 : q ≠ 0 := by rintro h0; rw [← hrat, h0, Rat.cast_zero] at ht0; exact lt_irrefl _ ht0
    unfold trigFn
    rw [← hrat]
    cases sn
    · exact irrational_cos_rat hq0
    · exact irrational_sin_rat hq0
  | true =>
    simp only [↓reduceIte] at b1 b2
    unfold trigExact? at h
    dsimp only at h
    by_cases h0 : 0 < tinyExtra (angleExp true m E u)
    · -- a tiny angle is a fraction of a turn between `0` and `1/12`
      have hp := Real.pi_gt_three
      have he : (angleExp true m E u).toInt ≤ -1 := by
        have h1 := toInt_of_tinyExtra_pos h0
        have h2 : (angleExp true m E u).toInt ≠ 0 := fun h2 => by
          have h3 : (angleExp true m E u).abs.toNat = 0 := by
            unfold AzInt.toInt at h2; split_ifs at h2 <;> omega
          unfold tinyExtra at h0
          split_ifs at h0 <;> omega
        omega
      have b3 : (2 : ℝ) ^ (angleExp true m E u).toInt ≤ 1 / 2 := by
        calc (2 : ℝ) ^ (angleExp true m E u).toInt ≤ (2 : ℝ) ^ (-1 : ℤ) :=
              zpow_le_zpow_right₀ (by norm_num) he
          _ = 1 / 2 := by norm_num
      have ht0 : 0 < angleVal m E u := by
        have : 0 < 2 * Real.pi * angleVal m E u := lt_of_lt_of_le (by positivity) b1
        exact pos_of_mul_pos_right this (by positivity)
      have ht1 : angleVal m E u < 1 / 12 := by nlinarith
      rw [← hrat] at ht0 ht1 ⊢
      have q0 : 0 < q := by exact_mod_cast ht0
      have q1 : q < 1 / 12 := by exact_mod_cast (by push_cast; exact ht1 : (q : ℝ) < ((1 / 12 : ℚ) : ℝ))
      have hd : ∀ k : ℕ, 0 < k → k ≤ 12 → q.den ≠ k := fun k hk hk2 hdk => by
        have hn : 0 < q.num := Rat.num_pos.mpr q0
        have hqe : q = q.num / k := by rw [← hdk]; exact (Rat.num_div_den q).symm
        have hk' : (0 : ℚ) < k := by exact_mod_cast hk
        have h1 : (1 : ℚ) ≤ q.num := by exact_mod_cast hn
        have h2 : (k : ℚ) ≤ 12 := by exact_mod_cast hk2
        rw [hqe, div_lt_iff₀ hk'] at q1
        linarith
      unfold trigFn
      cases sn
      · exact irrational_cos_two_pi_mul_rat (hd 1 (by norm_num) (by norm_num))
          (hd 2 (by norm_num) (by norm_num)) (hd 3 (by norm_num) (by norm_num))
          (hd 4 (by norm_num) (by norm_num)) (hd 6 (by norm_num) (by norm_num))
      · exact irrational_sin_two_pi_mul_rat (hd 1 (by norm_num) (by norm_num))
          (hd 2 (by norm_num) (by norm_num)) (hd 4 (by norm_num) (by norm_num))
          (hd 12 (by norm_num) (by norm_num))
    · rw [trig_periodFrac _ _ _ hu]
      unfold trigFn
      rw [ite_eq_right (by simp [h0])] at h
      split_ifs at h with hs h1 h4 h12 h1 h2 h4 h3 h6
      · simp only [hs, ↓reduceIte]
        exact irrational_sin_two_pi_mul_toRat _ (fun h => h1 (Or.inl h)) (fun h => h1 (Or.inr h)) h4 h12
      · simp only [hs, ↓reduceIte, Bool.false_eq_true]
        exact irrational_cos_two_pi_mul_toRat _ h1 h2 h3 h4 h6

/-! ### The function -/

theorem fval_pos_of_isPositive {d : AzBigExpFloat} (h1 : d.isPositive = true) (h2 : d.isFinite = true) :
    0 < fval d := (toVal_sign_of_isPositive (toVal_of_isFinite h2)).1 h1

theorem irrational_quot_mul {n d : AzBigExpFloat} (hn : n.isNormal = true) (hd : d.isFinite = true)
    (hd0 : 0 < fval d) {x : ℝ} (hx : Irrational x) : Irrational (fval n / fval d * x) := by
  obtain ⟨a, ha⟩ := exists_rat_fval ((isNormal_iff_isFinite_ne_zero n).mp hn).1
  obtain ⟨b, hb⟩ := exists_rat_fval hd
  have hn0 := fval_normal_ne_zero hn
  have h : fval n / fval d = ((a / b : ℚ) : ℝ) := by rw [ha, hb]; push_cast; rfl
  have h0 : a / b ≠ 0 := fun h0 => by
    rw [h0, Rat.cast_zero] at h; exact div_ne_zero hn0 hd0.ne' h
  rw [h]
  exact hx.ratCast_mul h0

/-- `(n / d) f(x)`, rounded to precision `p` with `mode`, and the comparison with the exact value: `f` is
`sin` if `sn`, else `cos`, and `x` is `2π m 2^E / u` if `turn`, else `m 2^E / u`. -/
def mulTrigPrecRound (turn sn : Bool) (n d : AzBigExpFloat) (m : AzNat) (E : AzInt) (u : AzNat)
    (hn : n.isNormal = true) (hd : d.isPositive = true ∧ d.isFinite = true) (hm : m ≠ 0) (hu : u ≠ 0)
    (p : ℕ) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  match h : trigExact? turn sn m E u with
  | some v => divPrecRound (exactMul n v) d p mode
  | none => zivLoopCertified (trigApprox turn sn n d m E u) p mode (p + zivGuardBits) (by
      obtain ⟨hfin, hne⟩ := (isNormal_iff_isFinite_ne_zero n).mp hn
      have hd0 := fval_pos_of_isPositive hd.1 hd.2
      obtain ⟨ε, hε, hA⟩ := trigApprox_spec turn sn (toVal_of_isFinite hfin) (toVal_of_isFinite hd.2)
        hd0 E hm hu
      exact exists_isSome_of_irrational_threshold p mode _
        (irrational_quot_mul hn hd.2 hd0 (trigExact?_none hm hu h)) ε hε 64 hA _
        (by unfold zivGuardBits; omega))

/-- **`(n / d) f(x)` is correctly rounded.** -/
theorem mulTrigPrecRound_eq (turn sn : Bool) {n d : AzBigExpFloat} {m : AzNat} (E : AzInt) {u : AzNat}
    (hn : n.isNormal = true) (hd : d.isPositive = true ∧ d.isFinite = true) (hm : m ≠ 0) (hu : u ≠ 0)
    (p : ℕ) [NeZero p] (mode : RoundingMode) : mulTrigPrecRound turn sn n d m E u hn hd hm hu p mode
      = roundVal p mode (some ((fval n / fval d * trigFn turn sn (angleVal m E u) : ℝ) : EReal)) := by
  have hnv := toVal_of_isFinite ((isNormal_iff_isFinite_ne_zero n).mp hn).1
  have hdv := toVal_of_isFinite hd.2
  have hd0 := fval_pos_of_isPositive hd.1 hd.2
  unfold mulTrigPrecRound
  split
  · next v h =>
    rw [divPrecRound_eq_liftVal₂, liftVal₂, toVal_exactMul, hnv, trigExact?_some hu h, hdv,
      Option.bind_some, Option.bind_some, Spec.mul_coe_coe, Option.bind_some, Option.bind_some,
      Spec.div_coe_coe _ _ hd0.ne', mul_div_right_comm]
  · next h =>
    obtain ⟨ε, -, hA⟩ := trigApprox_spec turn sn hnv hdv hd0 E hm hu
    refine zivLoopCertified_eq_threshold' p mode _ _ (not_mem_floatSet_of_irrational p
      (irrational_quot_mul hn hd.2 hd0 (trigExact?_none hm hu h))) _ (by unfold zivGuardBits; omega)
      (fun w hw => ?_) _
    obtain ⟨lv, hv, h1, h2, h3, h4, -⟩ := hA w (by unfold zivGuardBits at hw; omega)
    exact ⟨lv, hv, h1, h2, h3, h4⟩

end Azurite.AzBigExpFloat
