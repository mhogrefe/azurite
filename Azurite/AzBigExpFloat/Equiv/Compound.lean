/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Compound
public import Azurite.AzBigExpFloat.Equiv.Pow
public import Azurite.AzBigExpFloat.Equiv.Sum

@[expose] public section

/-!
# Correctness of the compound function

`Spec.compoundOpt n v` is `(1 + a)^n` (`Spec.powInt n (a + 1)`) for `v = some a` with `a ≥ −1`,
`NaN` for `a < −1` (including `−∞`), and `1` or `NaN` for `v = NaN` by whether `n = 0`.
`compoundPrecRound_eq` says `compoundPrecRound` rounds it correctly. The near-one case rests on
Bernoulli's inequality (`compound_near_one`): for `x ≠ 0`, `n ≠ 0` with `|n||x| ≤ 1/2`,
`(1 + x)^n` is within `2|n||x|` of `1`, on the side of the sign of `n x`.
-/

namespace Azurite.AzBigExpFloat

open RoundingTarget

namespace Spec

/-- `(1 + a)^n`, `NaN` for `a < −1`; `NaN` gives `1` for `n = 0` and `NaN` otherwise. -/
noncomputable def compoundOpt (n : ℤ) : Option EReal → Option EReal
  | none => if n = 0 then some 1 else none
  | some a => if a < -1 then none else powInt n (a + 1)

end Spec

/-! ### Bernoulli bounds -/

/-- `(1 + x)^k (1 − k x) ≤ 1` for `0 ≤ x ≤ 1`. -/
theorem pow_mul_one_sub_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    (1 + x) ^ k * (1 - k * x) ≤ 1 := by
  have hb : 1 + (k : ℝ) * (-x) ≤ (1 + -x) ^ k := one_add_mul_le_pow (by linarith) k
  have hP : 0 ≤ (1 + x) ^ k := by positivity
  calc (1 + x) ^ k * (1 - k * x) ≤ (1 + x) ^ k * (1 + -x) ^ k :=
        mul_le_mul_of_nonneg_left (by linarith) hP
    _ = (1 - x ^ 2) ^ k := by rw [← mul_pow]; ring
    _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)

/-- `x = y > 0`, `n = k > 0`. -/
theorem compound_pos_pos (y : ℝ) (hy : 0 < y) (k : ℕ) (hk : 0 < k) (h : k * y ≤ 1 / 2) :
    1 < (1 + y) ^ k ∧ (1 + y) ^ k ≤ 1 + 2 * (k * y) := by
  have hkR : (0 : ℝ) ≤ k * y := by positivity
  refine ⟨one_lt_pow₀ (by linarith) hk.ne', ?_⟩
  have h1 := pow_mul_one_sub_le y hy.le (by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith) k
  have hP : 0 ≤ (1 + y) ^ k := by positivity
  nlinarith [mul_nonneg hP (mul_nonneg hkR (by linarith : (0 : ℝ) ≤ 1 - 2 * (k * y)))]

/-- `x = −y < 0`, `n = k > 0`. -/
theorem compound_neg_pos (y : ℝ) (hy : 0 < y) (k : ℕ) (hk : 0 < k) (h : k * y ≤ 1 / 2) :
    (1 + -y) ^ k < 1 ∧ 1 - k * y ≤ (1 + -y) ^ k := by
  have hy1 : y ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  refine ⟨pow_lt_one₀ (by linarith) (by linarith) hk.ne', ?_⟩
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -y by linarith) k
  linarith

/-- `x = y > 0`, `n = −k < 0`. -/
theorem compound_pos_neg (y : ℝ) (hy : 0 < y) (k : ℕ) (hk : 0 < k) (h : k * y ≤ 1 / 2) :
    ((1 + y) ^ k)⁻¹ < 1 ∧ 1 - k * y ≤ ((1 + y) ^ k)⁻¹ := by
  have hP := (compound_pos_pos y hy k hk h).1
  refine ⟨inv_lt_one_of_one_lt₀ hP, ?_⟩
  have h1 := pow_mul_one_sub_le y hy.le (by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith) k
  rw [le_inv_comm₀ (by nlinarith) (by linarith), inv_eq_one_div, le_div_iff₀ (by nlinarith)]
  linarith

/-- `x = −y < 0`, `n = −k < 0`. -/
theorem compound_neg_neg (y : ℝ) (hy : 0 < y) (k : ℕ) (hk : 0 < k) (h : k * y ≤ 1 / 2) :
    1 < ((1 + -y) ^ k)⁻¹ ∧ ((1 + -y) ^ k)⁻¹ ≤ 1 + 2 * (k * y) := by
  obtain ⟨h1, h2⟩ := compound_neg_pos y hy k hk h
  have hQ : 0 < (1 + -y) ^ k := lt_of_lt_of_le (by linarith) h2
  refine ⟨one_lt_inv₀ hQ |>.mpr h1, ?_⟩
  rw [inv_le_comm₀ hQ (by positivity), inv_eq_one_div, div_le_iff₀ (by positivity)]
  have hkR : (0 : ℝ) ≤ k * y := by positivity
  nlinarith

/-! ### The near-one case -/

theorem finiteVal_one_one : finiteVal true (AzNat.ofNat 1).toAzInt (AzNat.ofNat 1) = 1 := by
  rw [finiteVal_true_eq, toInt_toAzInt, AzNat.toNat_ofNat, ← AzNat.size_toNat, AzNat.toNat_ofNat]
  norm_num

/-- `compoundNearOne up p mode` rounds every value `1 ± C` with `0 < C < 2^(−T−1)`. -/
theorem compoundNearOne_eq (up : Bool) (p : ℕ) [NeZero p] (mode : RoundingMode) (C : ℝ)
    (hC0 : 0 < C)
    (hC : C < (2 : ℝ) ^ ((AzNat.ofNat 1).toAzInt.toInt - (max (AzNat.ofNat 1).size p : ℕ) - 2)) :
    compoundNearOne up p mode
      = roundVal p mode (some (((1 + if up then C else -C) : ℝ) : EReal)) := by
  unfold compoundNearOne
  simp only
  set T := max (AzNat.ofNat 1).size p with hT
  have hT1 : (AzNat.ofNat 1).size ≤ T := le_max_left _ _
  have hT2 : p ≤ T := le_max_right _ _
  have h1 : AzNat.ofNat 1 ≠ 0 := by
    rw [Ne, AzNat.eq_zero_iff_toNat, AzNat.toNat_ofNat]; norm_num
  have hfar := roundVal_far p mode true up (AzNat.ofNat 1).toAzInt (AzNat.ofNat 1) h1 T hT1 hT2 C
    hC0 hC
  rw [finiteVal_one_one] at hfar
  simp only [↓reduceIte, one_mul] at hfar
  rw [hfar, roundScaled_eq_roundVal, toInt_far_scale]
  have hrep := far_representative (AzNat.ofNat 1).toAzInt (AzNat.ofNat 1) T hT1
  rw [finiteVal_one_one] at hrep
  have hbase : 1 ≤ ((AzNat.ofNat 1).shiftLeft (T - (AzNat.ofNat 1).size + 3)).toNat := by
    rw [AzNat.toNat_shiftLeft, AzNat.toNat_ofNat, one_mul]; exact Nat.one_le_two_pow
  simp only [↓reduceIte, one_mul]
  cases up
  · simp only [Bool.false_eq_true, ↓reduceIte]
    congr 3
    rw [AzNat.toNat_sub, AzNat.toNat_one, Nat.cast_sub hbase, sub_mul, hrep]
    ring
  · simp only [↓reduceIte]
    congr 3
    rw [AzNat.toNat_addUInt64, UInt64.toNat_one]
    push_cast
    rw [add_mul, hrep]

/-- The near-one case of `compoundPrecRound`. -/
theorem compoundNearOne_spec (s : Bool) (e : AzInt) {q : ℕ} {m : AzNat} (hv : FiniteValid q m)
    (n : AzInt) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hcond : n ≠ 0 ∧ e + (AzNat.ofNat (n.abs.size + max (AzNat.ofNat 1).size p + 2)).toAzInt ≤ 0) :
    compoundNearOne (s == n.sign) p mode
      = roundVal p mode (Spec.compoundOpt n.toInt (some ((finiteVal s e m : ℝ) : EReal))) := by
  set T := max (AzNat.ofNat 1).size p with hT
  have hT1 : 1 ≤ T := by
    have : (AzNat.ofNat 1).size = 1 := by rw [← AzNat.size_toNat, AzNat.toNat_ofNat]; rfl
    omega
  have hc := coreSignificand_ne_zero hv
  set x := finiteVal s e m with hx_def
  have hxc : x = finiteVal s e (coreSignificand q m) := finiteVal_eq_core s e hv
  have hxlt : |x| < (2 : ℝ) ^ e.toInt := by rw [hxc]; exact (abs_finiteVal_bounds' s e _ hc).2
  have hx0 : x ≠ 0 := by rw [hxc]; exact finiteVal_ne_zero' s e _ hc
  have hn0 : n.toInt ≠ 0 := toInt_ne_zero_of_ne_zero hcond.1
  set k := n.abs.toNat with hk_def
  have hk : (k : ℤ) = |n.toInt| := AzInt.abs_toNat_eq n
  have hk0 : 0 < k := by have := abs_pos.mpr hn0; omega
  have hkR : (k : ℝ) < (2 : ℝ) ^ (n.abs.size : ℤ) := by
    have := Nat.lt_size_self k
    rw [hk_def, AzNat.size_toNat] at this
    rw [zpow_natCast]; exact_mod_cast this
  have hgap : e.toInt + n.abs.size + T + 2 ≤ 0 := by
    have := (AzInt.le_iff_toInt_le _ _).mp hcond.2
    rw [AzInt.toInt_add, toInt_toAzInt, AzNat.toNat_ofNat, AzInt.toInt_zero] at this
    push_cast at this
    linarith
  set y := |x| with hy_def
  have hy0 : 0 < y := abs_pos.mpr hx0
  have hky : (k : ℝ) * y < (2 : ℝ) ^ (-(T : ℤ) - 2) := by
    calc (k : ℝ) * y < (2 : ℝ) ^ (n.abs.size : ℤ) * 2 ^ e.toInt :=
          mul_lt_mul'' hkR hxlt (by positivity) hy0.le
      _ = (2 : ℝ) ^ ((n.abs.size : ℤ) + e.toInt) := by rw [zpow_add₀ (by norm_num)]
      _ ≤ (2 : ℝ) ^ (-(T : ℤ) - 2) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hhalf : (k : ℝ) * y ≤ 1 / 2 := by
    have : (2 : ℝ) ^ (-(T : ℤ) - 2) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this
    linarith
  have hbound : 2 * ((k : ℝ) * y) <
      (2 : ℝ) ^ ((AzNat.ofNat 1).toAzInt.toInt - (T : ℤ) - 2) := by
    rw [toInt_toAzInt, AzNat.toNat_ofNat]
    have : (2 : ℝ) ^ ((((1 : ℕ) : ℤ)) - (T : ℤ) - 2) = 2 * 2 ^ (-(T : ℤ) - 2) := by
      rw [show (((1 : ℕ) : ℤ)) - (T : ℤ) - 2 = (-(T : ℤ) - 2) + 1 by push_cast; ring,
        zpow_add_one₀ (by norm_num)]; ring
    rw [this]; linarith
  have hy1 : y ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    nlinarith
  have hxy : -y ≤ x := by rw [hy_def]; exact neg_abs_le x
  -- the specification value
  have hxgt : ¬ ((x : EReal) < -1) := by
    rw [not_lt, ← EReal.coe_one, ← EReal.coe_neg, EReal.coe_le_coe_iff]
    linarith
  have hspec : Spec.compoundOpt n.toInt (some (x : EReal))
      = some ((((1 + x) ^ n.toInt : ℝ)) : EReal) := by
    simp only [Spec.compoundOpt]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hxgt), ← EReal.coe_one, ← EReal.coe_add,
      Spec.powInt_coe, ite_eq_right_of_eq_false _ _ (eq_false hn0)]
    have : ¬ (x + 1 = 0 ∧ n.toInt < 0) := by
      rintro ⟨h, -⟩
      linarith
    rw [ite_eq_right_of_eq_false _ _ (eq_false this), add_comm]
  rw [hspec]
  have hsx : s = true ↔ 0 < x := by rw [hxc]; exact (finiteVal_pos_iff s e _ hc).symm
  have hsn : n.sign = true ↔ 0 < n.toInt := by
    rw [AzInt.sign_eq_true_iff]; omega
  cases hs : s <;> cases hns : n.sign
  · -- `x < 0`, `n < 0`: above `1`
    have hxn : x = -y := by
      have : ¬ 0 < x := fun h => absurd (hsx.mpr h) (by rw [hs]; decide)
      rw [hy_def, abs_of_neg (lt_of_le_of_ne (not_lt.mp this) hx0)]; ring
    have hnk : n.toInt = -(k : ℤ) := by
      have : ¬ 0 < n.toInt := fun h => absurd (hsn.mpr h) (by rw [hns]; decide)
      rw [hk, abs_of_neg (by omega)]; ring
    obtain ⟨h1, h2⟩ := compound_neg_neg y hy0 k hk0 hhalf
    rw [hxn, hnk, zpow_neg, zpow_natCast]
    have := compoundNearOne_eq true p mode (((1 + -y) ^ k)⁻¹ - 1) (by linarith) (by linarith)
    simp only [↓reduceIte, add_sub_cancel] at this
    exact this
  · -- `x < 0`, `n > 0`: below `1`
    have hxn : x = -y := by
      have : ¬ 0 < x := fun h => absurd (hsx.mpr h) (by rw [hs]; decide)
      rw [hy_def, abs_of_neg (lt_of_le_of_ne (not_lt.mp this) hx0)]; ring
    have hnk : n.toInt = (k : ℤ) := by
      rw [hk, abs_of_pos (hsn.mp hns)]
    obtain ⟨h1, h2⟩ := compound_neg_pos y hy0 k hk0 hhalf
    rw [hxn, hnk, zpow_natCast]
    have := compoundNearOne_eq false p mode (1 - (1 + -y) ^ k) (by linarith) (by nlinarith)
    simp only [Bool.false_eq_true, ↓reduceIte, neg_sub, add_sub_cancel] at this
    exact this
  · -- `x > 0`, `n < 0`: below `1`
    have hxn : x = y := by rw [hy_def, abs_of_pos (hsx.mp hs)]
    have hnk : n.toInt = -(k : ℤ) := by
      have : ¬ 0 < n.toInt := fun h => absurd (hsn.mpr h) (by rw [hns]; decide)
      rw [hk, abs_of_neg (by omega)]; ring
    obtain ⟨h1, h2⟩ := compound_pos_neg y hy0 k hk0 hhalf
    rw [hxn, hnk, zpow_neg, zpow_natCast]
    have := compoundNearOne_eq false p mode (1 - ((1 + y) ^ k)⁻¹) (by linarith) (by nlinarith)
    simp only [Bool.false_eq_true, ↓reduceIte, neg_sub, add_sub_cancel] at this
    exact this
  · -- `x > 0`, `n > 0`: above `1`
    have hxn : x = y := by rw [hy_def, abs_of_pos (hsx.mp hs)]
    have hnk : n.toInt = (k : ℤ) := by
      rw [hk, abs_of_pos (hsn.mp hns)]
    obtain ⟨h1, h2⟩ := compound_pos_pos y hy0 k hk0 hhalf
    rw [hxn, hnk, zpow_natCast]
    have := compoundNearOne_eq true p mode ((1 + y) ^ k - 1) (by linarith) (by linarith)
    simp only [↓reduceIte, add_sub_cancel] at this
    exact this

/-! ### The general case -/

/-- Through the exact `1 + x`: `NaN` when it is negative, the integer power otherwise. -/
theorem compoundGeneral_eq {x : AzBigExpFloat} (hx : x.isFinite = true) (n : AzInt) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    compoundGeneral x n p mode
      = roundVal p mode (Spec.compoundOpt n.toInt (some ((fval x : ℝ) : EReal))) := by
  have h1 : one.isFinite = true := isFinite_of_toVal_coe toVal_one'
  have hy : (exactAdd one x).toVal = some ((1 + fval x : ℝ) : EReal) := by
    rw [toVal_exactAdd h1 hx, fval_of_toVal_coe toVal_one']
  unfold compoundGeneral
  split
  · rename_i e' q' m' hv' h
    rw [h, toVal_finite, Option.some.injEq, EReal.coe_eq_coe_iff] at hy
    have hneg : finiteVal false e' m' < 0 := by
      rw [finiteVal_eq_core false e' hv', finiteVal_false]
      exact neg_neg_iff_pos.mpr (finiteVal_true_pos' e' _ (coreSignificand_ne_zero hv'))
    have hlt : ((fval x : ℝ) : EReal) < -1 := by
      rw [← EReal.coe_one, ← EReal.coe_neg, EReal.coe_lt_coe_iff]
      linarith
    simp only [Spec.compoundOpt]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), roundVal_none]
  · rename_i y h
    rw [powIntLimPrecRound_eq_liftVal]
    unfold liftVal
    rw [hy, Option.bind_some]
    have hge : ¬ ((fval x : ℝ) : EReal) < -1 := by
      rw [← EReal.coe_one, ← EReal.coe_neg, EReal.coe_lt_coe_iff]
      intro hlt
      cases hcase : exactAdd one x with
      | nan =>
        have := isFinite_exactAdd h1 hx
        rw [hcase] at this; simp [isFinite] at this
      | infinity t =>
        have := isFinite_exactAdd h1 hx
        rw [hcase] at this; simp [isFinite] at this
      | zero =>
        rw [hcase, toVal_zero, Option.some.injEq, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at hy
        linarith
      | finite t e' q' m' hv' =>
        cases t
        · exact h e' q' m' hv' hcase
        · rw [hcase, toVal_finite, Option.some.injEq, EReal.coe_eq_coe_iff] at hy
          have := finiteVal_true_pos' e' _ (coreSignificand_ne_zero hv')
          rw [← finiteVal_eq_core true e' hv'] at this
          linarith
    simp only [Spec.compoundOpt]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hge), ← EReal.coe_one, ← EReal.coe_add, add_comm]

/-! ### The compound function -/

/-- **`compoundPrecRound` is the correctly rounded `(1 + x)^n`.** -/
theorem compoundPrecRound_eq (x : AzBigExpFloat) (n : AzInt) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    compoundPrecRound x n p mode = roundVal p mode (Spec.compoundOpt n.toInt x.toVal) := by
  have hz : n = 0 ↔ n.toInt = 0 :=
    ⟨fun h => by rw [h, AzInt.toInt_zero], fun h => by
      by_contra h'; exact toInt_ne_zero_of_ne_zero h' h⟩
  cases x with
  | nan =>
    simp only [compoundPrecRound, toVal_nan, Spec.compoundOpt]
    by_cases hn : n = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hn), ite_eq_left_of_eq_true _ _ (eq_true (hz.mp hn)),
        setPrecRound_one_eq]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hn),
        ite_eq_right_of_eq_false _ _ (eq_false (fun h => hn (hz.mpr h))), roundVal_none]
  | infinity s =>
    cases s
    · simp only [compoundPrecRound, toVal_infinity, Bool.false_eq_true, ↓reduceIte,
        Spec.compoundOpt]
      have hb : (⊥ : EReal) < -1 := by
        rw [← EReal.coe_one, ← EReal.coe_neg]; exact EReal.bot_lt_coe _
      rw [ite_eq_left_of_eq_true _ _ (eq_true hb), roundVal_none]
    · simp only [compoundPrecRound, toVal_infinity, ↓reduceIte, Spec.compoundOpt]
      rw [powIntLimPrecRound_eq_liftVal]
      unfold liftVal
      have ht : (⊤ : EReal) + 1 = ⊤ := by rw [← EReal.coe_one, EReal.top_add_coe]
      rw [toVal_infinity, ite_eq_left_of_eq_true _ _ (eq_true rfl), Option.bind_some,
        ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr le_top)), ht]
  | zero =>
    simp only [compoundPrecRound, toVal_zero, Spec.compoundOpt]
    have h0 : ¬ ((0 : EReal) < -1) := by
      rw [← EReal.coe_zero, ← EReal.coe_one, ← EReal.coe_neg, EReal.coe_lt_coe_iff]; norm_num
    rw [ite_eq_right_of_eq_false _ _ (eq_false h0), zero_add, ← EReal.coe_one, Spec.powInt_coe,
      setPrecRound_one_eq]
    simp
  | finite s e q m hv =>
    simp only [compoundPrecRound, toVal_finite]
    by_cases hcond :
        n ≠ 0 ∧ e + (AzNat.ofNat (n.abs.size + max (AzNat.ofNat 1).size p + 2)).toAzInt ≤ 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      exact compoundNearOne_spec s e hv n p mode hcond
    rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
    have hm : m ≠ 0 := ne_zero_of_finiteValid 0 hv
    have hpos : finiteVal true e m > 0 := by
      rw [finiteVal_eq_core true e hv]
      exact finiteVal_true_pos' e _ (coreSignificand_ne_zero hv)
    have hnl : ¬ ((finiteVal true e m : ℝ) : EReal) < -1 := by
      rw [← EReal.coe_one, ← EReal.coe_neg, EReal.coe_lt_coe_iff]
      linarith
    by_cases h0 : s = true ∧ n = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0), setPrecRound_one_eq]
      obtain ⟨rfl, rfl⟩ := h0
      simp only [Spec.compoundOpt]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnl), AzInt.toInt_zero, ← EReal.coe_one,
        ← EReal.coe_add, Spec.powInt_coe]
      simp
    rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
    by_cases hfar : s = true ∧ n ≠ 0 ∧ p ≠ 0 ∧ (AzNat.ofNat (m.size + p + 64)).toAzInt < e
    · rw [dite_eq_left hfar]
      obtain ⟨rfl, hn, -, hbig⟩ := hfar
      have hn0 := toInt_ne_zero_of_ne_zero hn
      have hopt : Spec.compoundOpt n.toInt (some ((finiteVal true e m : ℝ) : EReal))
          = some (((1 + finiteVal true e m) ^ n.toInt : ℝ) : EReal) := by
        simp only [Spec.compoundOpt]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnl), ← EReal.coe_one, ← EReal.coe_add,
          Spec.powInt_coe, ite_eq_right hn0, ite_eq_right (fun h => by linarith [h.1]),
          add_comm]
      rw [hopt, compoundFar_eq e hv hn p _ hbig]
      by_cases hs : n.sign = true
      · simp only [hs, ↓reduceIte, compoundFarSign, one_mul]
      · have hs' : n.sign = false := by simpa using hs
        simp only [hs', Bool.false_eq_true, ↓reduceIte, compoundFarSign, neg_mul, one_mul]
        have h := roundVal_neg p mode (-(1 + finiteVal true e m) ^ n.toInt)
        rw [neg_neg] at h
        rw [h]
    rw [dite_eq_right hfar]
    by_cases hneg : s = false ∧ (AzNat.ofNat 2).toAzInt ≤ e
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hneg)]
      obtain ⟨rfl, he⟩ := hneg
      have he2 : 2 ≤ e.toInt := by
        have := (AzInt.le_iff_toInt_le _ _).mp he
        rw [toInt_toAzInt, AzNat.toNat_ofNat] at this
        exact_mod_cast this
      have hb := (abs_finiteVal_bounds' false e m hm).1
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (e.toInt - 1) := by
        calc (2 : ℝ) = 2 ^ (1 : ℤ) := by norm_num
          _ ≤ 2 ^ (e.toInt - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hneg' : finiteVal false e m < 0 := by
        rw [finiteVal_eq_core false e hv, finiteVal_false]
        exact neg_neg_iff_pos.mpr (finiteVal_true_pos' e _ (coreSignificand_ne_zero hv))
      have hlt : ((finiteVal false e m : ℝ) : EReal) < -1 := by
        rw [← EReal.coe_one, ← EReal.coe_neg, EReal.coe_lt_coe_iff]
        rw [abs_of_neg hneg'] at hb
        linarith
      simp only [Spec.compoundOpt]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), roundVal_none]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hneg)]
    exact compoundGeneral_eq rfl n p mode

end Azurite.AzBigExpFloat
