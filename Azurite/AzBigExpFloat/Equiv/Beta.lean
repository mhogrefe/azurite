/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzInt.Equiv.SumProduct
public import Azurite.AzBigExpFloat.Beta
public import Azurite.AzBigExpFloat.Equiv.BetaNear
public import Azurite.AzBigExpFloat.Equiv.BetaBracket
public import Azurite.AzBigExpFloat.Equiv.ZivSpec
public import Azurite.AzBigExpFloat.Equiv.RoundToInteger
public import Azurite.AzBigExpFloat.Equiv.Add
public import Azurite.AzBigExpFloat.Equiv.Div
public import Azurite.AzBigExpFloat.Equiv.Conversion
public import Azurite.AzBigExpFloat.Equiv.ExpApprox
public import Azurite.AzNat.Equiv.Combinatorics.Factorial
public import Azurite.AzRat.Equiv.Conversion
public import Azurite.AzRat.Equiv.LogBase2
public import Azurite.AzNat.Equiv.Gcd.HalfBinary
public import Azurite.AzInt.Equiv.Pow
public import Azurite.AzBigExpFloat.Equiv.RatPow
public import Azurite.AzBigExpFloat.Equiv.NanIf

@[expose] public section

/-!
# Equivalence: the Beta function

`Spec.beta : EReal → EReal → Option EReal` is the exact function on the extended reals (`none`
is `NaN`), and `betaLimPrecRound_eq` says that `betaLimPrecRound a b p mode` is its correct
rounding, at every argument: no fuel is involved.  On finite arguments off the
special values, `Spec.beta` is `Γ(a) Γ(b) / Γ(a + b)` with Mathlib's `Real.Gamma`, which is `0`
at the poles: the quotient is `0` exactly when `a + b` is a non-positive integer.

The steps: `isInteger_iff_of_toVal`, `sumIsNonposInt_iff` (the exact decision whether `a + b`
is a non-positive integer), `betaReal_eq_or`.
-/

namespace Azurite.AzBigExpFloat

namespace Spec

open Classical in
/-- `B` on the extended reals.  `NaN` at `−∞` and when an argument is a negative integer;
`B(+∞, b) = 0` for `b > 0`; `+∞` when an argument is `0`; otherwise `Γ(a) Γ(b) / Γ(a + b)`
(`0` when `a + b` is a non-positive integer). -/
noncomputable def beta (a b : EReal) : Option EReal :=
  if a = ⊥ ∨ b = ⊥ then none
  else if a = ⊤ then (if 0 < b then some 0 else none)
  else if b = ⊤ then (if 0 < a then some 0 else none)
  else if (a.toReal < 0 ∧ ∃ k : ℤ, a.toReal = k) ∨ (b.toReal < 0 ∧ ∃ k : ℤ, b.toReal = k)
  then none
  else if a.toReal = 0 ∨ b.toReal = 0 then some ⊤
  else some ((Real.Gamma a.toReal * Real.Gamma b.toReal / Real.Gamma (a.toReal + b.toReal) :
    ℝ) : EReal)

theorem beta_bot_left (b : EReal) : beta ⊥ b = none := by simp [beta]

theorem beta_bot_right (a : EReal) : beta a ⊥ = none := by simp [beta]

theorem beta_top_coe (yv : ℝ) :
    beta ⊤ (yv : EReal) = if 0 < yv then some 0 else none := by
  unfold beta
  rw [ite_eq_right (by simp), ite_eq_left rfl]
  simp only [EReal.coe_pos]

theorem beta_coe_top (xv : ℝ) :
    beta (xv : EReal) ⊤ = if 0 < xv then some 0 else none := by
  unfold beta
  rw [ite_eq_right (by simp), ite_eq_right (EReal.coe_ne_top _), ite_eq_left rfl]
  simp only [EReal.coe_pos]

theorem beta_top_top : beta ⊤ ⊤ = some 0 := by simp [beta]

theorem beta_coe_of_pole {xv yv : ℝ}
    (h : (xv < 0 ∧ ∃ k : ℤ, xv = k) ∨ (yv < 0 ∧ ∃ k : ℤ, yv = k)) :
    beta (xv : EReal) (yv : EReal) = none := by
  unfold beta
  rw [ite_eq_right (by simp), ite_eq_right (EReal.coe_ne_top _),
    ite_eq_right (EReal.coe_ne_top _), EReal.toReal_coe, EReal.toReal_coe, ite_eq_left h]

theorem beta_coe_of_zero {xv yv : ℝ}
    (hnp : ¬ ((xv < 0 ∧ ∃ k : ℤ, xv = k) ∨ (yv < 0 ∧ ∃ k : ℤ, yv = k)))
    (h0 : xv = 0 ∨ yv = 0) : beta (xv : EReal) (yv : EReal) = some ⊤ := by
  unfold beta
  rw [ite_eq_right (by simp), ite_eq_right (EReal.coe_ne_top _),
    ite_eq_right (EReal.coe_ne_top _), EReal.toReal_coe, EReal.toReal_coe, ite_eq_right hnp,
    ite_eq_left h0]

theorem beta_coe {xv yv : ℝ}
    (hnp : ¬ ((xv < 0 ∧ ∃ k : ℤ, xv = k) ∨ (yv < 0 ∧ ∃ k : ℤ, yv = k)))
    (h0 : ¬ (xv = 0 ∨ yv = 0)) :
    beta (xv : EReal) (yv : EReal)
      = some ((Real.Gamma xv * Real.Gamma yv / Real.Gamma (xv + yv) : ℝ) : EReal) := by
  unfold beta
  rw [ite_eq_right (by simp), ite_eq_right (EReal.coe_ne_top _),
    ite_eq_right (EReal.coe_ne_top _), EReal.toReal_coe, EReal.toReal_coe, ite_eq_right hnp,
    ite_eq_right h0]

end Spec

/-! ### The driver -/

/-- `B(a, 1) = 1/a` off the poles of `Γ`. -/
theorem gamma_mul_gamma_one_div {xv : ℝ} (h0 : xv ≠ 0) (hnp : ¬ (xv < 0 ∧ ∃ k : ℤ, xv = k)) :
    Real.Gamma xv * Real.Gamma 1 / Real.Gamma (xv + 1) = 1 / xv := by
  have hG : Real.Gamma xv ≠ 0 := by
    intro h
    obtain ⟨m, hm⟩ := (Real.Gamma_eq_zero_iff xv).mp h
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · exact h0 (by simpa using hm)
    · refine hnp ⟨?_, -(m : ℤ), by rw [hm]; push_cast; rfl⟩
      have : (0 : ℝ) < m := by exact_mod_cast hm0
      linarith
  rw [Real.Gamma_one, mul_one, Real.Gamma_add_one h0]
  field_simp

/-! ### `B(a, n)` for a small positive integer `n` -/

theorem toInt_risingInt (N D : AzInt) (n : ℕ) :
    (risingInt N D n).toInt = ∏ j ∈ Finset.range n, (N.toInt + j * D.toInt) := by
  rw [risingInt, AzInt.toInt_product, List.map_map]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ,
      List.map_singleton, List.prod_singleton, Function.comp_apply, AzInt.toInt_add,
      AzInt.toInt_mul, AzInt.toInt_natCast]

/-- `Γ` vanishes (in Mathlib's convention) at the non-positive integers. -/
theorem gamma_eq_zero_of_nonpos_int {sv : ℝ} (hle : sv ≤ 0) {k : ℤ} (hk : sv = k) :
    Real.Gamma sv = 0 := by
  rw [Real.Gamma_eq_zero_iff]
  refine ⟨(-k).toNat, ?_⟩
  have hk0 : k ≤ 0 := by exact_mod_cast (hk ▸ hle : (k : ℝ) ≤ 0)
  rw [hk]
  have : (((-k).toNat : ℤ) : ℝ) = -(k : ℝ) := by
    rw [Int.toNat_of_nonneg (by omega)]; push_cast; rfl
  rw [show (((-k).toNat : ℕ) : ℝ) = (((-k).toNat : ℤ) : ℝ) by push_cast; rfl, this, neg_neg]

/-- **`betaIntQuot N D n` is the rounding of `B(N/D, n)`**, `n ≥ 1`, off the poles. -/
theorem betaIntQuot_eq {N D : AzInt} {av : ℝ} (hD : (0 : ℝ) < (D.toInt : ℝ))
    (hN : (N.toInt : ℝ) / (D.toInt : ℝ) = av) (hx : ∀ m : ℕ, av ≠ -m) {n : ℕ} (hn : 1 ≤ n)
    (p : ℕ) [NeZero p] (mode : RoundingMode) :
    betaIntQuot N D n p mode = roundVal p mode
      (some ((Real.Gamma av * Real.Gamma n / Real.Gamma (av + n) : ℝ) : EReal)) := by
  have hPne : ((risingInt N D n).toInt : ℝ) ≠ 0 := by
    rw [toInt_risingInt]
    push_cast
    refine Finset.prod_ne_zero_iff.mpr fun j _ h0 => hx j ?_
    rw [← hN]
    field_simp
    linarith
  unfold betaIntQuot
  rw [divPrecRound_eq_liftVal₂, liftVal₂, toVal_ofAzInt, toVal_ofAzInt, Option.bind_some,
    Option.bind_some, Spec.div_coe_coe _ _ hPne, beta_nat_eq hx hn]
  congr 3
  rw [AzInt.toInt_mul, AzInt.toInt_pow, toInt_risingInt, AzRat.toInt_toAzInt',
    AzNat.toNat_factorial, ← hN]
  push_cast
  exact factorial_mul_pow_div_prod hD.ne' _ n

/-- `B(−1/2, 2) = −4`. -/
theorem beta_neg_half_two :
    Real.Gamma (-1 / 2) * Real.Gamma 2 / Real.Gamma (-1 / 2 + 2) = -4 := by
  have hx : ∀ m : ℕ, (-1 / 2 : ℝ) ≠ -m := fun m h => by
    have h1 : (2 * m : ℝ) = 1 := by linarith
    have h2 : 2 * m = 1 := by exact_mod_cast h1
    omega
  have h := beta_nat_eq hx (n := 2) (by norm_num)
  rw [Nat.cast_ofNat] at h
  rw [h]
  norm_num [Finset.prod_range_succ]

/-- **The exact path answers with the rounding of `B(a, b)`.** -/
theorem betaIntIf?_eq {g : Bool} {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) (ha0 : av ≠ 0) (hnp : ¬ (av < 0 ∧ ∃ k : ℤ, av = k))
    (p : ℕ) [NeZero p] (mode : RoundingMode) {r : AzBigExpFloat × Ordering}
    (h : betaIntIf? g a b p mode = some r) :
    r = roundVal p mode
      (some ((Real.Gamma av * Real.Gamma bv / Real.Gamma (av + bv) : ℝ) : EReal)) := by
  unfold betaIntIf? at h
  split_ifs at h with hc
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hint, hpos⟩, -⟩, -⟩ := hc
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  have hav := toVal_of_toAzRat? a q hq
  rw [ha, Option.some.injEq, EReal.coe_eq_coe_iff] at hav
  rw [lt_eq_true_iff toVal_zero' hb] at hpos
  obtain ⟨k, hk⟩ := (isInteger_iff_of_toVal hb).mp hint
  -- the truncation of an integer is that integer
  obtain ⟨ht, -⟩ := truncToAzInt_spec hb
  have hkt : (truncToAzInt b).toInt = k := by
    rw [hk, ← Int.cast_sub, ← Int.cast_abs] at ht
    have : |(truncToAzInt b).toInt - k| < 1 := by exact_mod_cast ht
    have := abs_lt.mp this
    omega
  have hk0 : 0 < k := by exact_mod_cast (hk ▸ hpos : (0 : ℝ) < (k : ℝ))
  set n := (truncToAzInt b).abs.toNat with hn
  have hnk : (n : ℤ) = k := by rw [hn, AzInt.abs_toNat_eq, hkt, abs_of_pos hk0]
  have hbn : bv = (n : ℕ) := by rw [hk]; exact_mod_cast hnk.symm
  have hn1 : 1 ≤ n := by omega
  have hden : (0 : ℝ) < q.den.toNat := den_pos_real q
  have hN : ((AzInt.mkNorm q.sign q.num).toInt : ℝ) / ((q.den.toAzInt).toInt : ℝ) = av := by
    rw [hav, coe_toRat_eq_sign_mul, AzNat.toInt_mkNorm, AzRat.toInt_toAzInt']
    cases q.sign <;> simp [neg_div]
  dsimp only
  rw [hbn]
  exact betaIntQuot_eq (by rw [AzRat.toInt_toAzInt']; exact_mod_cast hden) hN
    (ne_neg_nat_of_not_pole ha0 hnp) hn1 p mode

theorem betaSmallInt?_eq {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) (ha0 : av ≠ 0) (hnp : ¬ (av < 0 ∧ ∃ k : ℤ, av = k))
    (p : ℕ) [NeZero p] (mode : RoundingMode) {r : AzBigExpFloat × Ordering}
    (h : betaSmallInt? a b p mode = some r) :
    r = roundVal p mode
      (some ((Real.Gamma av * Real.Gamma bv / Real.Gamma (av + bv) : ℝ) : EReal)) :=
  betaIntIf?_eq ha hb ha0 hnp p mode h

/-- The bracket of `B(a, b)` is valid, or rejected. -/
theorem betaApprox_valid_or_none {a b : AzBigExpFloat} {av bv : ℝ}
    (ha : a.toVal = some (av : EReal)) (hb : b.toVal = some (bv : EReal)) {w : ℕ}
    (hw : 64 ≤ w) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    (∃ lv hv : ℝ, Rounds (betaApprox a b w).1 lv ∧ Rounds (betaApprox a b w).2 hv ∧
        lv ≤ Real.Gamma av * Real.Gamma bv / Real.Gamma (av + bv) ∧
        Real.Gamma av * Real.Gamma bv / Real.Gamma (av + bv) ≤ hv ∧
        (lv = Real.Gamma av * Real.Gamma bv / Real.Gamma (av + bv) →
          hv = Real.Gamma av * Real.Gamma bv / Real.Gamma (av + bv))) ∨
      roundingPossible (betaApprox a b w).1 (betaApprox a b w).2 p mode = none :=
  gammaApproxOf_valid_or_none (fun _ _ hc => betaCore_spec ha hb hw hc) w p mode

/-- **`betaRealFuel` is the correct rounding of `Spec.beta` on finite arguments**, at every
fuel. -/
theorem betaRealFuel_eq (fuel : ℕ) {a b : AzBigExpFloat} {av bv : ℝ}
    (ha : a.toVal = some (av : EReal)) (hb : b.toVal = some (bv : EReal)) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    betaRealFuel fuel a b p mode = roundVal p mode (Spec.beta (av : EReal) (bv : EReal)) := by
  have hp := NeZero.ne p
  have hf : (a.isFinite && b.isFinite) = true := by
    rw [isFinite_of_toVal_coe ha, isFinite_of_toVal_coe hb]; rfl
  unfold betaRealFuel
  rw [dite_eq_left hf]
  by_cases hpole : (isNegInt a || isNegInt b) = true
  · rw [dite_eq_left hpole]
    rw [Bool.or_eq_true, isNegInt_iff ha, isNegInt_iff hb] at hpole
    rw [Spec.beta_coe_of_pole hpole, roundVal_none]
  rw [dite_eq_right hpole]
  rw [Bool.or_eq_true, isNegInt_iff ha, isNegInt_iff hb] at hpole
  by_cases hzero : (isZeroVal a || isZeroVal b) = true
  · rw [dite_eq_left hzero]
    rw [Bool.or_eq_true, isZeroVal_iff ha, isZeroVal_iff hb] at hzero
    rw [Spec.beta_coe_of_zero hpole hzero, roundVal_top]
  rw [dite_eq_right hzero, dite_eq_right hp]
  rw [Bool.or_eq_true, isZeroVal_iff ha, isZeroVal_iff hb] at hzero
  rw [Spec.beta_coe hpole hzero]
  push Not at hzero
  obtain ⟨ha0, hb0⟩ := hzero
  by_cases hb1 : isOneVal b = true
  · rw [dite_eq_left hb1, (isOneVal_iff hb).mp hb1,
      gamma_mul_gamma_one_div ha0 (fun h => hpole (Or.inl h)), divPrecRound_eq_liftVal₂,
      liftVal₂, toVal_one', ha, Option.bind_some, Option.bind_some, Spec.div_coe_coe 1 av ha0]
  rw [dite_eq_right hb1]
  by_cases ha1 : isOneVal a = true
  · have hv : Real.Gamma 1 * Real.Gamma bv / Real.Gamma (1 + bv) = 1 / bv := by
      rw [mul_comm, add_comm]
      exact gamma_mul_gamma_one_div hb0 (fun h => hpole (Or.inr h))
    rw [dite_eq_left ha1, (isOneVal_iff ha).mp ha1, hv, divPrecRound_eq_liftVal₂,
      liftVal₂, toVal_one', hb, Option.bind_some, Option.bind_some, Spec.div_coe_coe 1 bv hb0]
  rw [dite_eq_right ha1]
  by_cases h4 : (betaIsNegFour a b || betaIsNegFour b a) = true
  · rw [dite_eq_left h4]
    rw [Bool.or_eq_true, betaIsNegFour_iff ha hb, betaIsNegFour_iff hb ha] at h4
    have hv : Real.Gamma av * Real.Gamma bv / Real.Gamma (av + bv) = -4 := by
      rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact beta_neg_half_two
      · rw [mul_comm, add_comm]
        exact beta_neg_half_two
    rw [setPrecRound_eq_roundVal (toVal_ofAzInt _), AzInt.toInt_ofInt, hv]
    norm_num
  rw [dite_eq_right h4]
  split
  · next r hr => exact betaSmallInt?_eq ha hb ha0 (fun h => hpole (Or.inl h)) p mode hr
  split
  · next r hr =>
    have := betaSmallInt?_eq hb ha hb0 (fun h => hpole (Or.inr h)) p mode hr
    rw [this, mul_comm (Real.Gamma bv), add_comm bv]
  by_cases hs : sumIsNonposInt a b = true
  · rw [dite_eq_left hs]
    obtain ⟨hle, k, hk⟩ := (sumIsNonposInt_iff ha hb).mp hs
    have hG := gamma_eq_zero_of_nonpos_int hle hk
    rw [hG, div_zero, EReal.coe_zero, roundVal_zero]
  rw [dite_eq_right hs]
  split
  · next r hr =>
    refine orTry_eq (fun _ h => betaNear?_eq ha hb
      (ne_neg_nat_of_not_nonpos_int fun h => hpole (Or.inl ⟨lt_of_le_of_ne h.1 ha0, h.2⟩))
      (ne_neg_nat_of_not_nonpos_int fun h => hpole (Or.inr ⟨lt_of_le_of_ne h.1 hb0, h.2⟩))
      (ne_neg_nat_of_not_nonpos_int fun h => hs ((sumIsNonposInt_iff ha hb).mpr h)) h)
      (fun _ h => orTry_eq (fun _ h => betaIntIf?_eq ha hb ha0 (fun h => hpole (Or.inl h)) p mode h) (fun _ h => ?_) h) hr
    have := betaIntIf?_eq hb ha hb0 (fun h => hpole (Or.inr h)) p mode h
    rw [this, mul_comm (Real.Gamma bv), add_comm bv]
  rw [isOneVal_iff hb] at hb1
  rw [isOneVal_iff ha] at ha1
  rw [Bool.or_eq_true, betaIsNegFour_iff ha hb, betaIsNegFour_iff hb ha] at h4
  exact zivLoopBacked_eq p mode (betaApprox a b)
    (not_mem_floatSet_of_not_isDyadic p (beta_not_isDyadic ha hb hpole ha0 hb0 hb1 ha1 h4 hs)) 64
    (fun w hw => (betaApprox_valid_or_none ha hb hw p mode).imp_left
        fun ⟨lv, hv, h1, h2, h3, h4, _⟩ => ⟨lv, hv, h1, h2, h3, h4⟩)
    fuel _ (le_max_left _ _) (by omega) _

/-- `betaRealFuel_eq` in the form of the functions with fuel. -/
theorem betaRealFuel_eq_or (fuel : ℕ) {a b : AzBigExpFloat} {av bv : ℝ}
    (ha : a.toVal = some (av : EReal)) (hb : b.toVal = some (bv : EReal)) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    betaRealFuel fuel a b p mode = roundVal p mode (Spec.beta (av : EReal) (bv : EReal)) ∨
      betaRealFuel fuel a b p mode = (nan, .eq) :=
  Or.inl (betaRealFuel_eq fuel ha hb p mode)

/-- **`betaReal` is the correct rounding of `Spec.beta` on finite arguments, or the fuel ran
out.** -/
theorem betaReal_eq_or {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    betaReal a b p mode = roundVal p mode (Spec.beta (av : EReal) (bv : EReal)) ∨
      betaReal a b p mode = (nan, .eq) :=
  betaRealFuel_eq_or (gammaFuel p) ha hb p mode

/-- `betaInfinite` is the rounding of `B(+∞, y)` for a real `y`. -/
theorem betaInfinite_eq {y : AzBigExpFloat} {yv : ℝ} (hy : y.toVal = some (yv : EReal)) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    betaInfinite y = roundVal p mode (if 0 < yv then some 0 else none) := by
  unfold betaInfinite
  by_cases h : 0 < yv
  · rw [ite_eq_left ((lt_eq_true_iff toVal_zero' hy).mpr h), ite_eq_left h, roundVal_zero]
  · rw [ite_eq_right (fun h' => h ((lt_eq_true_iff toVal_zero' hy).mp h')), ite_eq_right h,
      roundVal_none]

/-- **`B` is correctly rounded at every argument**, at every fuel. -/
theorem betaLimPrecRoundFuel_eq (fuel : ℕ) (a b : AzBigExpFloat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    betaLimPrecRoundFuel fuel a b p mode = liftVal₂ Spec.beta a b p mode := by
  have key : ∀ {a b : AzBigExpFloat} {av bv : ℝ}, a.toVal = some (av : EReal) →
      b.toVal = some (bv : EReal) →
      betaLimPrecRoundFuel fuel a b p mode = betaRealFuel fuel a b p mode →
      betaLimPrecRoundFuel fuel a b p mode = liftVal₂ Spec.beta a b p mode := by
    intro a b av bv ha hb heq
    rw [heq, betaRealFuel_eq fuel ha hb p mode, liftVal₂, ha, hb, Option.bind_some,
      Option.bind_some]
  have hz : zero.toVal = some ((0 : ℝ) : EReal) := toVal_zero'
  cases a with
  | nan => cases b <;> rfl
  | infinity sa =>
    cases b with
    | nan => rfl
    | infinity sb =>
      cases sa <;> cases sb <;>
        simp [betaLimPrecRoundFuel, betaInfinite, liftVal₂, Spec.beta_bot_left, Spec.beta_bot_right,
          Spec.beta_top_top, lt, partialCompare]
    | zero =>
      cases sa
      · simp [betaLimPrecRoundFuel, liftVal₂, Spec.beta_bot_left]
      · simp only [betaLimPrecRoundFuel, ↓reduceIte, liftVal₂, toVal_infinity, Option.bind_some, hz,
          Spec.beta_top_coe]
        exact betaInfinite_eq hz p mode
    | finite s e q m hv =>
      cases sa
      · simp [betaLimPrecRoundFuel, liftVal₂, Spec.beta_bot_left]
      · simp only [betaLimPrecRoundFuel, ↓reduceIte, liftVal₂, toVal_infinity, Option.bind_some,
          toVal_finite, Spec.beta_top_coe]
        exact betaInfinite_eq (toVal_finite s e q m hv) p mode
  | zero =>
    cases b with
    | nan => rfl
    | infinity sb =>
      cases sb
      · simp [betaLimPrecRoundFuel, liftVal₂, Spec.beta_bot_right]
      · simp only [betaLimPrecRoundFuel, ↓reduceIte, liftVal₂, toVal_infinity, Option.bind_some, hz,
          Spec.beta_coe_top]
        exact betaInfinite_eq hz p mode
    | zero =>
      exact key hz hz rfl
    | finite s e q m hv =>
      exact key hz (toVal_finite s e q m hv) rfl
  | finite s e q m hv =>
    cases b with
    | nan => rfl
    | infinity sb =>
      cases sb
      · simp [betaLimPrecRoundFuel, liftVal₂, Spec.beta_bot_right]
      · simp only [betaLimPrecRoundFuel, ↓reduceIte, liftVal₂, toVal_infinity, Option.bind_some,
          toVal_finite, Spec.beta_coe_top]
        exact betaInfinite_eq (toVal_finite s e q m hv) p mode
    | zero =>
      exact key (toVal_finite s e q m hv) hz rfl
    | finite s' e' q' m' hv' =>
      exact key (toVal_finite s e q m hv) (toVal_finite s' e' q' m' hv') rfl

/-- `betaLimPrecRoundFuel_eq` in the form of the functions with fuel. -/
theorem betaLimPrecRoundFuel_eq_or (fuel : ℕ) (a b : AzBigExpFloat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    betaLimPrecRoundFuel fuel a b p mode = liftVal₂ Spec.beta a b p mode ∨
      betaLimPrecRoundFuel fuel a b p mode = (nan, .eq) :=
  Or.inl (betaLimPrecRoundFuel_eq fuel a b p mode)

/-- **`B` is correctly rounded at every argument.** -/
theorem betaLimPrecRound_eq (a b : AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    betaLimPrecRound a b p mode = liftVal₂ Spec.beta a b p mode :=
  betaLimPrecRoundFuel_eq (gammaFuel p) a b p mode

/-- `betaLimPrecRound_eq` in the form of the functions with fuel. -/
theorem betaLimPrecRound_eq_or (a b : AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    betaLimPrecRound a b p mode = liftVal₂ Spec.beta a b p mode ∨
      betaLimPrecRound a b p mode = (nan, .eq) :=
  betaLimPrecRoundFuel_eq_or (gammaFuel p) a b p mode

/-- A real value of `Spec.beta` is `0`, or the value at real arguments off the special
values. -/
theorem Spec.beta_eq_coe_cases {a b : EReal} {v : ℝ} (h : Spec.beta a b = some (v : EReal)) :
    v = 0 ∨ ∃ av bv : ℝ, a = av ∧ b = bv ∧
      ¬ ((av < 0 ∧ ∃ k : ℤ, av = k) ∨ (bv < 0 ∧ ∃ k : ℤ, bv = k)) ∧ ¬ (av = 0 ∨ bv = 0) ∧
      v = Real.Gamma av * Real.Gamma bv / Real.Gamma (av + bv) := by
  have h0 : ∀ {o : Option EReal}, o = some ((v : ℝ) : EReal) → o = some 0 → v = 0 := by
    intro o h1 h2
    rw [h1, Option.some.injEq] at h2
    exact_mod_cast h2
  induction a using EReal.rec with
  | bot => rw [Spec.beta_bot_left] at h; exact absurd h (by simp)
  | top =>
    induction b using EReal.rec with
    | bot => rw [Spec.beta_bot_right] at h; exact absurd h (by simp)
    | top => exact Or.inl (h0 h Spec.beta_top_top)
    | coe y =>
      rw [Spec.beta_top_coe] at h
      by_cases hy : 0 < y
      · rw [ite_eq_left hy] at h
        exact Or.inl (h0 h rfl)
      · rw [ite_eq_right hy] at h
        exact absurd h (by simp)
  | coe x =>
    induction b using EReal.rec with
    | bot => rw [Spec.beta_bot_right] at h; exact absurd h (by simp)
    | top =>
      rw [Spec.beta_coe_top] at h
      by_cases hx : 0 < x
      · rw [ite_eq_left hx] at h
        exact Or.inl (h0 h rfl)
      · rw [ite_eq_right hx] at h
        exact absurd h (by simp)
    | coe y =>
      by_cases hpole : (x < 0 ∧ ∃ k : ℤ, x = k) ∨ (y < 0 ∧ ∃ k : ℤ, y = k)
      · rw [Spec.beta_coe_of_pole hpole] at h
        exact absurd h (by simp)
      · by_cases hzero : x = 0 ∨ y = 0
        · rw [Spec.beta_coe_of_zero hpole hzero, Option.some.injEq] at h
          exact absurd h.symm (EReal.coe_ne_top v)
        · rw [Spec.beta_coe hpole hzero, Option.some.injEq, EReal.coe_eq_coe_iff] at h
          exact Or.inr ⟨x, y, rfl, rfl, hpole, hzero, h.symm⟩

/-- **The specification of `B`** (`ZivSpec`): correctly rounded at every fuel and every argument
(`betaLimPrecRoundFuel_eq`).  The two sets are the special values (`NaN`, `+∞`, the zeros where
`a + b` is a non-positive integer) and the arguments recognized by `betaSpecial`, where the
value is irrational: `a` and `b` not integers (Schneider's theorem when `a + b` is not an
integer either). -/
theorem betaLimPrecRoundFuel_zivSpec :
    ZivSpec
      (fun xy : AzBigExpFloat × AzBigExpFloat => xy.1.toVal.bind fun a => xy.2.toVal.bind fun b =>
        Spec.beta a b)
      (fun fuel xy p mode => betaLimPrecRoundFuel fuel xy.1 xy.2 p mode)
      {xy | ∀ av bv : ℝ, xy.1.toVal = some (av : EReal) → xy.2.toVal = some (bv : EReal) →
        (av < 0 ∧ ∃ k : ℤ, av = k) ∨ (bv < 0 ∧ ∃ k : ℤ, bv = k) ∨ av = 0 ∨ bv = 0 ∨
          (av + bv ≤ 0 ∧ ∃ k : ℤ, av + bv = k)}
      {xy | betaSpecial xy.1 xy.2 = true ∧ ¬ sumIsNonposInt xy.1 xy.2 = true} where
  sound := fun fuel xy p _ mode => betaLimPrecRoundFuel_eq_or fuel xy.1 xy.2 p mode
  complete := fun xy p _ mode _ => ⟨0, fun fuel _ => betaLimPrecRoundFuel_eq fuel xy.1 xy.2 p mode⟩
  dyadic := fun xy hxy v hv => by
    cases hx : xy.1.toVal with
    | none => rw [hx] at hv; exact absurd hv (by simp)
    | some a' =>
      cases hy : xy.2.toVal with
      | none => rw [hx, hy] at hv; exact absurd hv (by simp)
      | some b' =>
        rw [hx, hy, Option.bind_some, Option.bind_some] at hv
        rcases Spec.beta_eq_coe_cases hv with rfl | ⟨av, bv, rfl, rfl, hpole, hzero, rfl⟩
        · exact isDyadic_zero
        · rcases hxy av bv hx hy with h | h | h | h | ⟨hle, k, hk⟩
          · exact absurd (Or.inl h) hpole
          · exact absurd (Or.inr h) hpole
          · exact absurd (Or.inl h) hzero
          · exact absurd (Or.inr h) hzero
          · rw [gamma_eq_zero_of_nonpos_int hle hk, div_zero]
            exact isDyadic_zero
  nondyadic := fun xy h => by
    obtain ⟨hc, hs⟩ := h
    obtain ⟨av, bv, ha, hb, hia, hib⟩ := betaSpecial_spec hc
    have hirr := irrational_beta_of_special ha hb hc hs
    have hpole : ¬ ((av < 0 ∧ ∃ k : ℤ, av = k) ∨ (bv < 0 ∧ ∃ k : ℤ, bv = k)) := by
      rintro (h | h)
      · exact hia ((isInteger_iff_of_toVal ha).mpr h.2)
      · exact hib ((isInteger_iff_of_toVal hb).mpr h.2)
    have hzero : ¬ (av = 0 ∨ bv = 0) := by
      rintro (h | h)
      · exact hia ((isInteger_iff_of_toVal ha).mpr ⟨0, by simpa using h⟩)
      · exact hib ((isInteger_iff_of_toVal hb).mpr ⟨0, by simpa using h⟩)
    refine ⟨_, ?_, not_isDyadic_of_irrational hirr⟩
    show (xy.1.toVal.bind fun a => xy.2.toVal.bind fun b => Spec.beta a b) = _
    rw [ha, hb, Option.bind_some, Option.bind_some, Spec.beta_coe hpole hzero]
  correct := fun xy _ fuel p _ mode => betaLimPrecRoundFuel_eq fuel xy.1 xy.2 p mode

/-- **The specification of `betaPrecRoundFuel`** (`ZivSpec`): that of
`betaLimPrecRoundFuel`, with `NaN` when `a` or `b` is `0`. -/
theorem betaPrecRoundFuel_zivSpec :
    ZivSpec (fun xy : AzBigExpFloat × AzBigExpFloat => Spec.nanIf
        ((xy.1.isZero || xy.2.isZero) = true) (xy.1.toVal.bind fun a => xy.2.toVal.bind fun b =>
        Spec.beta a b))
      (fun fuel xy p mode => betaPrecRoundFuel fuel xy.1 xy.2 p mode)
      ({xy | ∀ av bv : ℝ, xy.1.toVal = some (av : EReal) → xy.2.toVal = some (bv : EReal) →
        (av < 0 ∧ ∃ k : ℤ, av = k) ∨ (bv < 0 ∧ ∃ k : ℤ, bv = k) ∨ av = 0 ∨ bv = 0 ∨
        (av + bv ≤ 0 ∧ ∃ k : ℤ, av + bv = k)} ∪ {xy | (xy.1.isZero || xy.2.isZero) = true})
      ({xy | betaSpecial xy.1 xy.2 = true ∧ ¬ sumIsNonposInt xy.1 xy.2 = true} ∩ {xy |
        (xy.1.isZero || xy.2.isZero) = false}) :=
  ZivSpec.nanIf (betaLimPrecRoundFuel_zivSpec) (fun xy => xy.1.isZero || xy.2.isZero)
    (fun _ h => h) (fun _ h => h)

/-- **`betaPrecRoundFuel` is correctly rounded at every argument and every fuel**, and `NaN` when
`a` or `b` is `0`. -/
theorem betaPrecRoundFuel_eq (fuel : ℕ) (a b : AzBigExpFloat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    betaPrecRoundFuel fuel a b p mode = roundVal p mode
      (Spec.nanIf ((a.isZero || b.isZero) = true)
        (a.toVal.bind fun a => b.toVal.bind fun b => Spec.beta a b)) := by
  unfold betaPrecRoundFuel Spec.nanIf
  by_cases h : (a.isZero || b.isZero) = true
  · rw [ite_eq_left h, ite_eq_left h, roundVal_none]
  · rw [ite_eq_right h, ite_eq_right h]
    exact betaLimPrecRoundFuel_eq fuel a b p mode

/-- **`betaPrecRound` is correctly rounded at every argument**, and `NaN` when `a` or `b` is
`0`: no fuel is involved anywhere. -/
theorem betaPrecRound_eq (a b : AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    betaPrecRound a b p mode = roundVal p mode (Spec.nanIf ((a.isZero || b.isZero) = true)
        (a.toVal.bind fun a => b.toVal.bind fun b => Spec.beta a b)) :=
  betaPrecRoundFuel_eq (gammaFuel p) a b p mode

/-- `betaPrecRound_eq` in the form of the functions with fuel: `NaN` when `a` or `b` is `0`. -/
theorem betaPrecRound_eq_or (a b : AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    betaPrecRound a b p mode = roundVal p mode (Spec.nanIf ((a.isZero || b.isZero) = true)
        (a.toVal.bind fun a => b.toVal.bind fun b => Spec.beta a b)) ∨
      betaPrecRound a b p mode = (nan, .eq) :=
  eq_or_nanIf (a.isZero || b.isZero) (betaLimPrecRound_eq_or a b p mode)

end Azurite.AzBigExpFloat
