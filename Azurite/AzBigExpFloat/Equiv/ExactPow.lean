/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Equiv.Pow
public import Azurite.AzBigExpFloat.Equiv.AddMul
public import Azurite.AzBigExpFloat.Equiv.FloorGe

@[expose] public section

/-!
# The exact square and natural powers

Malachite's `Square` and `Pow<u64>` for `BigExponentFloat` are exact. `sqr x = exactMul x x` loses
nothing (`toVal_sqr`), and for `n ≥ 0`, `powInt x n` rounds at a precision (`exactPowPrec`, `n`
times that of `x`) at which `x^n` is representable, so it is exact as well (`toVal_powInt`).
-/

namespace Azurite.AzBigExpFloat

/-- **The exact square**: `sqr x` has value `x · x`. -/
theorem toVal_sqr (x : AzBigExpFloat) :
    (sqr x).toVal = x.toVal.bind fun b => Spec.mul b b := by
  rw [sqr, toVal_exactMul]
  cases x.toVal <;> rfl

theorem exactPowPrec_pos (x : AzBigExpFloat) (n : AzInt) : 0 < exactPowPrec x n := by
  unfold exactPowPrec; omega

/-- **The exact natural power**: for `n ≥ 0`, `powInt x n` has value `x^n` (with `NaN^0 = 1`). -/
theorem toVal_powInt {n : AzInt} (hn : n.sign = true) (x : AzBigExpFloat) :
    (powInt x n).toVal = Spec.powIntOpt n.toInt x.toVal := by
  have : NeZero (exactPowPrec x n) := ⟨(exactPowPrec_pos x n).ne'⟩
  have hN : n.toInt = (n.abs.toNat : ℤ) := by unfold AzInt.toInt; simp [hn]
  rw [powInt, ite_eq_left hn, powIntPrecRound_eq]
  apply toVal_fst_roundVal
  intro r hr
  rw [hN] at hr
  cases x with
  | nan =>
    simp only [toVal, Spec.powIntOpt] at hr
    split_ifs at hr
    obtain rfl : r = 1 := by simpa using hr.symm
    exact one_mem_floatSet _
  | infinity s =>
    cases s <;>
    · simp only [toVal, Spec.powIntOpt, Spec.nanIf, Spec.powInt] at hr
      split_ifs at hr <;> simp_all
      obtain rfl : r = 1 := by simpa using hr.symm
      exact one_mem_floatSet _
  | zero =>
    by_cases h0 : n.abs.toNat = 0
    · simp [toVal, Spec.powIntOpt, Spec.nanIf, Spec.powInt, h0] at hr
      obtain rfl : r = 1 := by exact_mod_cast hr.symm
      exact one_mem_floatSet _
    · have hpos : (0 : ℤ) < n.abs.toNat := by omega
      simp [toVal, Spec.powIntOpt, Spec.nanIf, Spec.powInt, h0, not_lt.mpr hpos.le] at hr
      obtain rfl : r = 0 := by exact_mod_cast hr.symm
      exact zero_mem_floatSet _
  | finite s e q m hv =>
    have hne := finiteVal_ne_zero_of_valid s e hv
    by_cases h0 : n.abs.toNat = 0
    · simp [toVal_finite, Spec.powIntOpt, Spec.nanIf, Spec.powInt_coe, h0] at hr
      obtain rfl : r = 1 := by exact_mod_cast hr.symm
      exact one_mem_floatSet _
    · have hpos : (0 : ℤ) < n.abs.toNat := by omega
      simp only [toVal_finite, Spec.powIntOpt, Spec.nanIf, Spec.powInt_coe] at hr
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at hr
      simp only [Option.some.injEq, EReal.coe_eq_coe_iff] at hr
      obtain ⟨k, hk, hkb⟩ := finiteVal_eq_int_mul_prec s e hv
      rw [← hr, zpow_natCast, hk, mul_pow,
        show ((2 : ℝ) ^ (e.toInt - q)) ^ n.abs.toNat = (2 : ℝ) ^ ((e.toInt - q) * n.abs.toNat) by
          rw [zpow_mul, zpow_natCast]]
      have := mem_floatSet_mul_zpow (exactPowPrec (finite s e q m hv) n) (k ^ n.abs.toNat)
        ((e.toInt - q) * n.abs.toNat) (by
          rw [abs_pow]
          calc |k| ^ n.abs.toNat ≤ (2 ^ q) ^ n.abs.toNat :=
                pow_le_pow_left₀ (abs_nonneg _) hkb.le _
            _ = 2 ^ (n.abs.toNat * q) := by rw [← pow_mul, mul_comm]
            _ ≤ 2 ^ exactPowPrec (finite s e q m hv) n :=
                pow_le_pow_right₀ (by norm_num) (by unfold exactPowPrec precision?; simp))
      push_cast at this ⊢
      exact this

end Azurite.AzBigExpFloat
