/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Hypot
public import Azurite.AzBigExpFloat.Equiv.AddMul
public import Azurite.AzBigExpFloat.Equiv.Sqrt
public import Azurite.AzBigExpFloat.Equiv.Sum

@[expose] public section

/-!
# Correctness of the hypotenuse

`Spec.hypot a b` is `√(a² + b²)` on reals and `+∞` when either argument is infinite;
`hypotPrecRound_eq_liftVal₂` says `hypotPrecRound` is its float lift. The near case is the
square root of the exact sum of squares (`hypotExact_eq`); the far case (`hypot_far`) uses
`roundVal_far` from addition, with `C = √(A² + B²) − A < B² / (2A)`.
-/

namespace Azurite.AzBigExpFloat

open RoundingTarget

namespace Spec

open Classical in
/-- `√(a² + b²)`; `+∞` if either argument is infinite. -/
noncomputable def hypot (a b : EReal) : Option EReal :=
  if a = ⊤ ∨ a = ⊥ ∨ b = ⊤ ∨ b = ⊥ then some ⊤
  else some ((Real.sqrt (a.toReal ^ 2 + b.toReal ^ 2) : ℝ) : EReal)

theorem hypot_coe_coe (a b : ℝ) :
    hypot (a : EReal) (b : EReal) = some ((Real.sqrt (a ^ 2 + b ^ 2) : ℝ) : EReal) := by
  unfold hypot
  have h : ¬ ((a : EReal) = ⊤ ∨ (a : EReal) = ⊥ ∨ (b : EReal) = ⊤ ∨ (b : EReal) = ⊥) := by
    simp
  rw [ite_eq_right_of_eq_false _ _ (eq_false h), EReal.toReal_coe, EReal.toReal_coe]

theorem hypot_top_left (b : EReal) : hypot ⊤ b = some ⊤ := by
  unfold hypot; simp

theorem hypot_bot_left (b : EReal) : hypot ⊥ b = some ⊤ := by
  unfold hypot; simp

theorem hypot_top_right (a : EReal) : hypot a ⊤ = some ⊤ := by
  unfold hypot; simp

theorem hypot_bot_right (a : EReal) : hypot a ⊥ = some ⊤ := by
  unfold hypot; simp

end Spec

/-- The lift on finite operands is the rounding of `√(x² + y²)`. -/
theorem liftVal₂_hypot_of_isFinite {x y : AzBigExpFloat} (hx : x.isFinite = true)
    (hy : y.isFinite = true) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    liftVal₂ Spec.hypot x y p mode
      = roundVal p mode (some ((Real.sqrt (fval x ^ 2 + fval y ^ 2) : ℝ) : EReal)) := by
  unfold liftVal₂
  rw [toVal_of_isFinite hx, toVal_of_isFinite hy, Option.bind_some, Option.bind_some,
    Spec.hypot_coe_coe]

/-- The near case: the square root of the exact sum of squares. -/
theorem hypotExact_eq {x y : AzBigExpFloat} (hx : x.isFinite = true) (hy : y.isFinite = true)
    (p : ℕ) [NeZero p] (mode : RoundingMode) :
    hypotExact x y p mode
      = roundVal p mode (some ((Real.sqrt (fval x ^ 2 + fval y ^ 2) : ℝ) : EReal)) := by
  unfold hypotExact
  rw [sqrtPrecRound_eq_liftVal]
  unfold liftVal
  have hxx : (exactMul x x).toVal = some ((fval x * fval x : ℝ) : EReal) := by
    rw [toVal_exactMul, toVal_of_isFinite hx, Option.bind_some, Option.bind_some,
      Spec.mul_coe_coe]
  have hyy : (exactMul y y).toVal = some ((fval y * fval y : ℝ) : EReal) := by
    rw [toVal_exactMul, toVal_of_isFinite hy, Option.bind_some, Option.bind_some,
      Spec.mul_coe_coe]
  have hs := toVal_exactAdd (isFinite_of_toVal_coe hxx) (isFinite_of_toVal_coe hyy)
  rw [fval_of_toVal_coe hxx, fval_of_toVal_coe hyy] at hs
  rw [hs, Option.bind_some,
    Spec.sqrt_coe _ (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)), pow_two, pow_two]

/-- The far case: `√(A² + B²)` with `0 < B < 2^e_b` and `2(e_a − e_b) ≥ T + 2` rounds like the
representative of the far case of addition. -/
theorem hypot_far (ea : AzInt) (na : AzNat) (hna : na ≠ 0) (eb : AzInt) (B : ℝ) (hB0 : 0 < B)
    (hB : B < (2 : ℝ) ^ eb.toInt) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hfar : (AzNat.ofNat (max na.size p + 2)).toAzInt ≤ (ea - eb) + (ea - eb)) :
    roundScaled true ((na.shiftLeft (max na.size p - na.size + 3)).addUInt64 1)
        (ea - (AzNat.ofNat (max na.size p + 3)).toAzInt) p mode
      = roundVal p mode (some ((Real.sqrt (finiteVal true ea na ^ 2 + B ^ 2) : ℝ) : EReal)) := by
  set T := max na.size p with hT
  have hT1 : na.size ≤ T := le_max_left _ _
  have hT2 : p ≤ T := le_max_right _ _
  have hgap : (T : ℤ) + 2 ≤ 2 * (ea.toInt - eb.toInt) := by
    have := (AzInt.le_iff_toInt_le _ _).mp hfar
    rw [toInt_toAzInt, AzNat.toNat_ofNat, AzInt.toInt_add, AzInt.toInt_sub] at this
    push_cast at this
    linarith
  set A := finiteVal true ea na with hA
  have hApos : 0 < A := finiteVal_true_pos' ea na hna
  have hAlo : (2 : ℝ) ^ (ea.toInt - 1) ≤ A := by
    have := (abs_finiteVal_bounds' true ea na hna).1
    rwa [abs_of_pos hApos] at this
  set j : ℤ := ea.toInt - T - 2 with hj
  have h2j : (0 : ℝ) < 2 ^ j := zpow_pos (by norm_num) _
  -- `B² < 2 A 2^j`
  have hBsq : B ^ 2 < 2 * A * 2 ^ j := by
    have h1 : B ^ 2 < (2 : ℝ) ^ (2 * eb.toInt) := by
      rw [show 2 * eb.toInt = eb.toInt + eb.toInt by ring, zpow_add₀ (by norm_num), pow_two]
      exact mul_lt_mul'' hB hB hB0.le hB0.le
    have h2 : (2 : ℝ) ^ (2 * eb.toInt) ≤ 2 ^ (ea.toInt - 1 + 1 + j) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h3 : (2 : ℝ) ^ (ea.toInt - 1 + 1 + j) = 2 * 2 ^ (ea.toInt - 1) * 2 ^ j := by
      rw [zpow_add₀ (by norm_num), zpow_add_one₀ (by norm_num)]; ring
    have h4 : 2 * 2 ^ (ea.toInt - 1) * 2 ^ j ≤ 2 * A * (2 : ℝ) ^ j := by
      have := mul_le_mul_of_nonneg_right hAlo h2j.le
      linarith
    linarith
  set C := Real.sqrt (A ^ 2 + B ^ 2) - A with hC
  have hC0 : 0 < C := by
    rw [hC, sub_pos, Real.lt_sqrt hApos.le]
    nlinarith
  have hCj : C < 2 ^ j := by
    rw [hC, sub_lt_iff_lt_add', Real.sqrt_lt' (by positivity)]
    nlinarith
  rw [roundScaled_eq_roundVal, AzNat.toNat_addUInt64, toInt_far_scale]
  have hS : (((na.shiftLeft (T - na.size + 3)).toNat + (1 : UInt64).toNat : ℕ) : ℝ) *
      (2 : ℝ) ^ (ea.toInt - T - 3)
      = finiteVal true ea na + 1 * (2 : ℝ) ^ (ea.toInt - T - 3) := by
    rw [UInt64.toNat_one]
    push_cast
    rw [add_mul, far_representative ea na T hT1]
  rw [mul_assoc, hS]
  have := roundVal_far p mode true true ea na hna T hT1 hT2 C hC0 hCj
  simp only [↓reduceIte, one_mul] at this ⊢
  rw [← this]
  congr 3
  rw [hC, ← hA]
  ring

/-- `finiteVal s e m` squared is the square of the core value, whatever the sign. -/
theorem finiteVal_sq_core (s : Bool) (e : AzInt) {q : ℕ} {m : AzNat} (hv : FiniteValid q m) :
    finiteVal s e m ^ 2 = finiteVal true e (coreSignificand q m) ^ 2 := by
  rw [finiteVal_eq_core s e hv]
  cases s
  · rw [finiteVal_false, neg_sq]
  · rfl

theorem hypotOrdered_eq (ea : AzInt) (na : AzNat) (hna : na ≠ 0) (eb : AzInt) (x y : AzBigExpFloat)
    (hx : x.isFinite = true) (hy : y.isFinite = true) (B : ℝ) (hB0 : 0 < B)
    (hB : B < (2 : ℝ) ^ eb.toInt)
    (hsum : fval x ^ 2 + fval y ^ 2 = finiteVal true ea na ^ 2 + B ^ 2)
    (p : ℕ) [NeZero p] (mode : RoundingMode) :
    hypotOrdered ea na eb x y p mode = liftVal₂ Spec.hypot x y p mode := by
  rw [liftVal₂_hypot_of_isFinite hx hy]
  unfold hypotOrdered
  simp only
  by_cases hfar : (AzNat.ofNat (max na.size p + 2)).toAzInt ≤ (ea - eb) + (ea - eb)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hfar), hypot_far ea na hna eb B hB0 hB p mode hfar,
      hsum]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hfar), hypotExact_eq hx hy]

/-- **The hypotenuse is the float lift of `Spec.hypot`.** -/
theorem hypotPrecRound_eq_liftVal₂ (x y : AzBigExpFloat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    hypotPrecRound x y p mode = liftVal₂ Spec.hypot x y p mode := by
  cases x with
  | nan => rfl
  | infinity s =>
    cases s <;> cases y <;>
      simp [hypotPrecRound, liftVal₂, Spec.hypot_top_left, Spec.hypot_bot_left]
  | zero =>
    cases y with
    | nan => rfl
    | infinity t =>
      cases t <;> simp [hypotPrecRound, liftVal₂, Spec.hypot_top_right, Spec.hypot_bot_right]
    | zero =>
      exact (hypotExact_eq rfl rfl p mode).trans (liftVal₂_hypot_of_isFinite rfl rfl p mode).symm
    | finite t e q m h =>
      exact (hypotExact_eq rfl rfl p mode).trans (liftVal₂_hypot_of_isFinite rfl rfl p mode).symm
  | finite s e₁ q₁ m₁ h₁ =>
    cases y with
    | nan => rfl
    | infinity t =>
      cases t <;> simp [hypotPrecRound, liftVal₂, Spec.hypot_top_right, Spec.hypot_bot_right]
    | zero =>
      exact (hypotExact_eq rfl rfl p mode).trans (liftVal₂_hypot_of_isFinite rfl rfl p mode).symm
    | finite t e₂ q₂ m₂ h₂ =>
      have hc₁ := coreSignificand_ne_zero h₁
      have hc₂ := coreSignificand_ne_zero h₂
      have hB₁ := (abs_finiteVal_bounds' true e₁ _ hc₁).2
      have hB₂ := (abs_finiteVal_bounds' true e₂ _ hc₂).2
      rw [abs_of_pos (finiteVal_true_pos' e₁ _ hc₁)] at hB₁
      rw [abs_of_pos (finiteVal_true_pos' e₂ _ hc₂)] at hB₂
      have hf₁ : fval (finite s e₁ q₁ m₁ h₁) ^ 2 = finiteVal true e₁ (coreSignificand q₁ m₁) ^ 2 :=
        finiteVal_sq_core s e₁ h₁
      have hf₂ : fval (finite t e₂ q₂ m₂ h₂) ^ 2 = finiteVal true e₂ (coreSignificand q₂ m₂) ^ 2 :=
        finiteVal_sq_core t e₂ h₂
      simp only [hypotPrecRound]
      by_cases hlt : AzInt.compare e₁ e₂ = .lt
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
        exact hypotOrdered_eq e₂ _ hc₂ e₁ _ _ rfl rfl _ (finiteVal_true_pos' e₁ _ hc₁) hB₁
          (by rw [hf₁, hf₂, add_comm]) p mode
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
        exact hypotOrdered_eq e₁ _ hc₁ e₂ _ _ rfl rfl _ (finiteVal_true_pos' e₂ _ hc₂) hB₂
          (by rw [hf₁, hf₂]) p mode

end Azurite.AzBigExpFloat
