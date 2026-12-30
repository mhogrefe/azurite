/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Equiv.BetaIntCertificate
public import Azurite.AzBigExpFloat.Equiv.BetaWidth
public import Azurite.AzBigExpFloat.Equiv.DirectedRounding
public import Azurite.AzBigExpFloat.Equiv.GammaCertificate
public import Azurite.AzBigExpFloat.Equiv.RoundToInteger
public import Azurite.AzBigExpFloat.Equiv.Ln2Bracket
public import Azurite.Theory.Chudnovsky.BetaValues
public import Azurite.Theory.Fermat.BetaTheorem
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
# The Ziv certificate of the Beta function

* `sumIsNonposInt_iff`: the exact decision whether `a + b` is a non-positive integer.
* `irrational_beta_of_special`: `B(a, b)` is irrational at the arguments recognized by
  `betaSpecial` that are not zeros of `B`.
* `beta_not_isDyadic`: `B(a, b)` is not dyadic at any floats off the poles, the zeros, the lines
  `a = 1`, `b = 1`, and `B(−1/2, 2) = −4`.
* `betaApprox_cert`: there Ziv's loop terminates — the certificate of the loop without fuel.
-/

namespace Azurite.AzBigExpFloat

/-- A float that is not an integer is a finite one, below `2` to its precision. -/
theorem abs_lt_of_not_isInteger {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal))
    (hni : ¬ isInteger x = true) : |xv| < (2 : ℝ) ^ (x.precision?.getD 1) := by
  cases x with
  | nan => simp at hx
  | infinity s => cases s <;> simp at hx
  | zero => exact absurd rfl hni
  | finite s e q m hv =>
    rw [toVal_finite, Option.some.injEq, EReal.coe_eq_coe_iff] at hx
    rw [← hx]
    have hqe : e.toInt < q := by
      by_contra hcon
      push Not at hcon
      apply hni
      simp only [isInteger, Bool.or_eq_true, decide_eq_true_eq, AzInt.le_iff_toInt_le,
        toInt_toAzInt, AzNat.toNat_ofNat]
      exact Or.inl hcon
    have hb := (abs_finiteVal_bounds s e hv).2
    show |finiteVal s e m| < (2 : ℝ) ^ q
    refine lt_of_lt_of_le hb ?_
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) hqe.le

/-- **`sumIsNonposInt` decides whether `a + b` is a non-positive integer.** -/
theorem sumIsNonposInt_iff {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) :
    sumIsNonposInt a b = true ↔ av + bv ≤ 0 ∧ ∃ k : ℤ, av + bv = k := by
  unfold sumIsNonposInt
  have hnb : (-b).toVal = some ((-bv : ℝ) : EReal) := by
    rw [toVal_neg, hb, Option.map_some, EReal.coe_neg]
  by_cases hia : isInteger a = true
  · rw [ite_eq_left hia, Bool.and_eq_true, isInteger_iff_of_toVal hb, le_eq_true_iff ha hnb]
    obtain ⟨na, hna⟩ := (isInteger_iff_of_toVal ha).mp hia
    constructor
    · rintro ⟨⟨nb, hnb'⟩, hle⟩
      exact ⟨by linarith, na + nb, by rw [hna, hnb']; push_cast; ring⟩
    · rintro ⟨hle, k, hk⟩
      exact ⟨⟨k - na, by push_cast; linarith⟩, by linarith⟩
  · rw [ite_eq_right hia]
    by_cases hib : isInteger b = true
    · rw [ite_eq_left hib]
      obtain ⟨nb, hnb'⟩ := (isInteger_iff_of_toVal hb).mp hib
      constructor
      · intro h; exact absurd h (by simp)
      · rintro ⟨-, k, hk⟩
        exact absurd ((isInteger_iff_of_toVal ha).mpr ⟨k - nb, by push_cast; linarith⟩) hia
    · rw [ite_eq_right hib]
      dsimp only
      set P := a.precision?.getD 1 + b.precision?.getD 1 + 2 with hP
      have : NeZero P := ⟨by omega⟩
      have hr : addPrecRound a b P .Nearest
          = roundVal P .Nearest (some ((av + bv : ℝ) : EReal)) := by
        rw [addPrecRound_eq_liftVal₂, liftVal₂, ha, hb, Option.bind_some, Option.bind_some,
          Spec.add_coe_coe]
      rw [hr]
      obtain ⟨h1, h2⟩ := roundVal_coe P .Nearest (av + bv)
      constructor
      · intro h
        split_ifs at h with heq
        rw [Bool.and_eq_true] at h
        rw [h2, compare_eq_iff_eq] at heq
        rw [heq] at h1
        exact ⟨(le_eq_true_iff h1 toVal_zero').mp h.2, (isInteger_iff_of_toVal h1).mp h.1⟩
      · rintro ⟨hle, k, hk⟩
        have hba := abs_lt_of_not_isInteger ha hia
        have hbb := abs_lt_of_not_isInteger hb hib
        have hkabs : |k| ≤ 2 ^ P := by
          have h3 : |(k : ℝ)| < (2 : ℝ) ^ P := by
            rw [← hk]
            have hpa : (2 : ℝ) ^ (a.precision?.getD 1) ≤ 2 ^ (P - 1) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have hpb : (2 : ℝ) ^ (b.precision?.getD 1) ≤ 2 ^ (P - 1) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have hPP : (2 : ℝ) ^ P = 2 * 2 ^ (P - 1) := by
              rw [← pow_succ', show P - 1 + 1 = P by omega]
            calc |av + bv| ≤ |av| + |bv| := abs_add_le _ _
              _ < 2 ^ P := by linarith
          have h4 : ((|k| : ℤ) : ℝ) < ((2 ^ P : ℤ) : ℝ) := by push_cast; exact h3
          exact (Int.cast_lt.mp h4).le
        have hmem := mem_floatSet_mul_zpow P k 0 hkabs
        rw [zpow_zero, mul_one, ← hk] at hmem
        obtain ⟨m1, m2⟩ := roundVal_of_mem P .Nearest (av + bv) hmem
        rw [ite_eq_left m2, Bool.and_eq_true]
        exact ⟨(isInteger_iff_of_toVal m1).mpr ⟨k, hk⟩, (le_eq_true_iff m1 toVal_zero').mpr hle⟩

theorem exists_toVal_of_isFinite {x : AzBigExpFloat} (h : x.isFinite = true) :
    ∃ xv : ℝ, x.toVal = some (xv : EReal) := by
  cases x with
  | nan => exact absurd h (by decide)
  | infinity s => exact absurd h (by simp [isFinite])
  | zero => exact ⟨0, toVal_zero'⟩
  | finite s e q m hv => exact ⟨_, toVal_finite s e q m hv⟩

/-- What `betaSpecial` says. -/
theorem betaSpecial_spec {a b : AzBigExpFloat} (hc : betaSpecial a b = true) :
    ∃ av bv : ℝ, a.toVal = some (av : EReal) ∧ b.toVal = some (bv : EReal) ∧
      ¬ isInteger a = true ∧ ¬ isInteger b = true := by
  unfold betaSpecial at hc
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨hfa, hfb⟩, hia⟩, hib⟩ := hc
  obtain ⟨av, ha⟩ := exists_toVal_of_isFinite hfa
  obtain ⟨bv, hb⟩ := exists_toVal_of_isFinite hfb
  exact ⟨av, bv, ha, hb, by simp [hia], by simp [hib]⟩

/-- **`B(a, b)` is irrational at the arguments recognized by `betaSpecial`**, off its
zeros: a rational multiple of `π / sin (π a)` when `a + b` is an integer, and transcendental
by Schneider's theorem otherwise. -/
theorem irrational_beta_of_special {a b : AzBigExpFloat} {av bv : ℝ}
    (ha : a.toVal = some (av : EReal)) (hb : b.toVal = some (bv : EReal))
    (hc : betaSpecial a b = true) (hs : ¬ sumIsNonposInt a b = true) :
    Irrational (Real.Gamma av * Real.Gamma bv / Real.Gamma (av + bv)) := by
  obtain ⟨av', bv', ha', hb', hia, hib⟩ := betaSpecial_spec hc
  rw [ha, Option.some.injEq, EReal.coe_eq_coe_iff] at ha'
  rw [hb, Option.some.injEq, EReal.coe_eq_coe_iff] at hb'
  subst ha' hb'
  obtain ⟨qa, hqa, hda⟩ := exists_rat_den_ne_one ha hia
  obtain ⟨qb, hqb, hdb⟩ := exists_rat_den_ne_one hb hib
  rw [sumIsNonposInt_iff ha hb] at hs
  rw [hqa, hqb] at hs ⊢
  by_cases h1 : (qa + qb).den = 1
  · refine Azurite.Chudnovsky.irrational_beta_of_den hda hdb (Or.inl ⟨h1, ?_⟩)
    by_contra hle
    push Not at hle
    refine hs ⟨by exact_mod_cast hle, (qa + qb).num, ?_⟩
    have := Rat.intCast_num_of_den_eq_one h1
    have h2 : ((qa + qb : ℚ) : ℝ) = (((qa + qb).num : ℤ) : ℝ) := by exact_mod_cast this.symm
    rw [← h2]
    push_cast
    rfl
  · exact Azurite.Fermat.irrational_beta_of_den_ne_one hda hdb h1

/-- The conditions of `betaApprox_bracketConv` off the special values. -/
theorem beta_arg_cases {av : ℝ} (h0 : av ≠ 0) (hnp : ¬ (av < 0 ∧ ∃ k : ℤ, av = k)) :
    0 < av ∨ (av < 0 ∧ ∀ k : ℤ, av ≠ k) := by
  rcases lt_trichotomy av 0 with h | h | h
  · exact Or.inr ⟨h, fun k hk => hnp ⟨h, k, hk⟩⟩
  · exact absurd h h0
  · exact Or.inl h

theorem beta_sum_cases {sv : ℝ} (hs : ¬ (sv ≤ 0 ∧ ∃ k : ℤ, sv = k)) :
    0 < sv ∨ (sv < 0 ∧ ∀ k : ℤ, sv ≠ k) := by
  rcases lt_or_ge 0 sv with h | h
  · exact Or.inl h
  · refine Or.inr ⟨lt_of_le_of_ne h fun h0 => hs ⟨h, 0, by simpa using h0⟩,
      fun k hk => hs ⟨h, k, hk⟩⟩

/-! ### The tests on values, and the certificate -/

theorem isZeroVal_iff {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal)) :
    isZeroVal x = true ↔ xv = 0 := by
  unfold isZeroVal
  rw [Bool.and_eq_true, le_eq_true_iff hx toVal_zero', le_eq_true_iff toVal_zero' hx]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

theorem isOneVal_iff {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal)) :
    isOneVal x = true ↔ xv = 1 := by
  unfold isOneVal
  rw [Bool.and_eq_true, le_eq_true_iff hx toVal_one', le_eq_true_iff toVal_one' hx]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

theorem isNegInt_iff {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal)) :
    isNegInt x = true ↔ xv < 0 ∧ ∃ k : ℤ, xv = k := by
  unfold isNegInt
  rw [Bool.and_eq_true, lt_eq_true_iff hx toVal_zero', isInteger_iff_of_toVal hx]

theorem betaIsNegFour_iff {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) :
    betaIsNegFour a b = true ↔ av = -1 / 2 ∧ bv = 2 := by
  have hh : (-(one <<< AzInt.ofInt (-1))).toVal = some ((-1 / 2 : ℝ) : EReal) := by
    rw [toVal_neg, toVal_shiftLeft_of_toVal toVal_one', Option.map_some, ← EReal.coe_neg,
      AzInt.toInt_ofInt, zpow_neg_one]
    norm_num
  have ht : (ofAzInt (AzInt.ofInt 2)).toVal = some ((2 : ℝ) : EReal) := by
    rw [toVal_ofAzInt, AzInt.toInt_ofInt]
    norm_num
  unfold betaIsNegFour
  simp only [Bool.and_eq_true, le_eq_true_iff ha hh, le_eq_true_iff hh ha, le_eq_true_iff hb ht,
    le_eq_true_iff ht hb]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨le_antisymm h1 h2, le_antisymm h3 h4⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- `B(a, b)` is not dyadic for a dyadic `a` and an integer `b ≥ 2`. -/
theorem beta_not_isDyadic_of_int {av bv : ℝ} (hd : IsDyadic av) (ha0 : av ≠ 0)
    (hpa : ¬ (av < 0 ∧ ∃ k : ℤ, av = k)) (ha1 : av ≠ 1) (hb0 : bv ≠ 0)
    (hpb : ¬ (bv < 0 ∧ ∃ k : ℤ, bv = k)) (hb1 : bv ≠ 1) (h4 : ¬ (av = -1 / 2 ∧ bv = 2))
    (hbi : ∃ k : ℤ, bv = k) :
    ¬ IsDyadic (Real.Gamma av * Real.Gamma bv / Real.Gamma (av + bv)) := by
  obtain ⟨k, rfl⟩ := hbi
  have hk0 : k ≠ 0 := by rintro rfl; exact hb0 (by simp)
  have hk1 : k ≠ 1 := by rintro rfl; exact hb1 (by simp)
  have hk : ¬ k < 0 := fun h => hpb ⟨by exact_mod_cast h, k, rfl⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n := ⟨k.toNat, by omega⟩
  rw [Int.cast_natCast] at h4 ⊢
  exact not_isDyadic_beta_int hd (by omega) (ne_neg_nat_of_not_pole ha0 hpa) ha1
    fun h => h4 ⟨h.1, by rw [h.2]; norm_num⟩

/-- **`B(a, b)` is not dyadic** at floats off the poles, the zeros, the lines `a = 1`, `b = 1`,
and the pair `−1/2`, `2`. -/
theorem beta_not_isDyadic {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal))
    (hpole : ¬ ((av < 0 ∧ ∃ k : ℤ, av = k) ∨ (bv < 0 ∧ ∃ k : ℤ, bv = k)))
    (ha0 : av ≠ 0) (hb0 : bv ≠ 0) (hb1 : bv ≠ 1) (ha1 : av ≠ 1)
    (h4 : ¬ ((av = -1 / 2 ∧ bv = 2) ∨ (bv = -1 / 2 ∧ av = 2)))
    (hs : ¬ sumIsNonposInt a b = true) :
    ¬ IsDyadic (Real.Gamma av * Real.Gamma bv / Real.Gamma (av + bv)) := by
  push Not at hpole
  by_cases hib : isInteger b = true
  · exact beta_not_isDyadic_of_int (isDyadic_of_toVal ha) ha0
      (fun h => h.2.elim fun k hk => hpole.1 h.1 k hk) ha1 hb0
      (fun h => h.2.elim fun k hk => hpole.2 h.1 k hk) hb1 (fun h => h4 (Or.inl h))
      ((isInteger_iff_of_toVal hb).mp hib)
  by_cases hia : isInteger a = true
  · rw [mul_comm, add_comm]
    exact beta_not_isDyadic_of_int (isDyadic_of_toVal hb) hb0
      (fun h => h.2.elim fun k hk => hpole.2 h.1 k hk) hb1 ha0
      (fun h => h.2.elim fun k hk => hpole.1 h.1 k hk) ha1 (fun h => h4 (Or.inr h))
      ((isInteger_iff_of_toVal ha).mp hia)
  · refine not_isDyadic_of_irrational (irrational_beta_of_special ha hb ?_ hs)
    unfold betaSpecial
    rw [isFinite_of_toVal_coe ha, isFinite_of_toVal_coe hb]
    simp [hia, hib]

/-- **The Ziv certificate of `B(a, b)`** at all the arguments that reach the loop: some level
`w₀ 2^f` is accepted. -/
theorem betaApprox_cert {a b : AzBigExpFloat} (hf : (a.isFinite && b.isFinite) = true)
    (hn : ¬ (isNegInt a || isNegInt b) = true) (hz : ¬ (isZeroVal a || isZeroVal b) = true)
    (hb1 : ¬ isOneVal b = true) (ha1 : ¬ isOneVal a = true)
    (h4 : ¬ (betaIsNegFour a b || betaIsNegFour b a) = true)
    (hs : ¬ sumIsNonposInt a b = true) (p : ℕ) [NeZero p] (mode : RoundingMode) (w₀ : ℕ)
    (hw₀ : 0 < w₀) :
    ∃ f : ℕ, (roundingPossible (betaApprox a b (w₀ * 2 ^ f)).1
      (betaApprox a b (w₀ * 2 ^ f)).2 p mode).isSome = true := by
  rw [Bool.and_eq_true] at hf
  obtain ⟨av, ha⟩ := exists_toVal_of_isFinite hf.1
  obtain ⟨bv, hb⟩ := exists_toVal_of_isFinite hf.2
  rw [Bool.or_eq_true, isNegInt_iff ha, isNegInt_iff hb] at hn
  rw [Bool.or_eq_true, isZeroVal_iff ha, isZeroVal_iff hb] at hz
  rw [isOneVal_iff hb] at hb1
  rw [isOneVal_iff ha] at ha1
  rw [Bool.or_eq_true, betaIsNegFour_iff ha hb, betaIsNegFour_iff hb ha] at h4
  have ha0 : av ≠ 0 := fun h => hz (Or.inl h)
  have hb0 : bv ≠ 0 := fun h => hz (Or.inr h)
  have hA := beta_arg_cases ha0 fun h => hn (Or.inl h)
  have hB := beta_arg_cases hb0 fun h => hn (Or.inr h)
  have hS := beta_sum_cases (fun h => hs ((sumIsNonposInt_iff ha hb).mpr h))
  exact gammaApproxOf_isSome_exists_of_not_mem (betaCore_coreConv ha hb hA hB hS) p
    (not_mem_floatSet_of_not_isDyadic p (beta_not_isDyadic ha hb hn ha0 hb0 hb1 ha1 h4 hs))
    mode w₀ hw₀

end Azurite.AzBigExpFloat
