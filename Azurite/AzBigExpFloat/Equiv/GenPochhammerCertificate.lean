/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Equiv.GenPochhammerBracket
public import Azurite.AzBigExpFloat.Equiv.BetaCertificate
public import Azurite.AzBigExpFloat.Equiv.GammaCertificate

@[expose] public section

/-!
# The Ziv certificate of the generalized Pochhammer symbol

`genPochApprox_cert`: for floats `x`, `y` with `y` not an integer but `x` or `x + y` a positive
integer (`genPochKnown`), some level of the bracket of `Γ(x + y)/Γ(x)` is accepted by
`roundingPossible`.  The bracket converges (`genPochCore_coreConv`), and the value is irrational
(`irrational_gamma_quot`): `Γ` is a positive integer at one of the two arguments, and irrational at
the other one.

This file does not import the function it certifies: `AzBigExpFloat/GenPochhammer.lean` imports it.
-/

namespace Azurite.AzBigExpFloat

/-- `Γ` at a positive integer. -/
theorem gamma_pos_int {t : ℝ} (hn : ¬ (t ≤ 0 ∧ ∃ k : ℤ, t = k)) (h : ∃ k : ℤ, t = k) :
    ∃ n : ℕ, n ≠ 0 ∧ Real.Gamma t = n := by
  obtain ⟨k, hk⟩ := h
  have h0 : 0 < t := not_le.mp fun h => hn ⟨h, k, hk⟩
  have hk0 : 0 < k := by rw [hk] at h0; exact_mod_cast h0
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k = (m : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
  refine ⟨m.factorial, m.factorial_ne_zero, ?_⟩
  rw [hk, hm]
  push_cast
  exact Real.Gamma_nat_eq_factorial m

/-- `Γ` is irrational at a rational number that is not an integer. -/
theorem irrational_gamma_nonint {t : ℝ} (hq : ∃ q : ℚ, t = q) (h : ¬ ∃ k : ℤ, t = k) :
    Irrational (Real.Gamma t) := by
  obtain ⟨q, rfl⟩ := hq
  refine Azurite.irrational_gamma_rat q fun h1 => h ⟨q.num, ?_⟩
  have := Rat.intCast_num_of_den_eq_one h1
  exact_mod_cast this.symm

/-- **`Γ(s)/Γ(x)` is irrational** at rational numbers of which exactly one is an integer. -/
theorem irrational_gamma_quot {x s : ℝ} (hx : ∃ q : ℚ, x = q) (hs : ∃ q : ℚ, s = q)
    (hxn : ¬ (x ≤ 0 ∧ ∃ k : ℤ, x = k)) (hsn : ¬ (s ≤ 0 ∧ ∃ k : ℤ, s = k))
    (hne : ¬ ∃ k : ℤ, s - x = k) (hi : (∃ k : ℤ, x = k) ∨ ∃ k : ℤ, s = k) :
    Irrational (Real.Gamma s / Real.Gamma x) := by
  rcases hi with h | h
  · obtain ⟨n, hn, e⟩ := gamma_pos_int hxn h
    rw [e]
    refine (irrational_gamma_nonint hs fun ⟨j, hj⟩ => ?_).div_natCast hn
    obtain ⟨k, hk⟩ := h
    exact hne ⟨j - k, by push_cast; linarith⟩
  · obtain ⟨n, hn, e⟩ := gamma_pos_int hsn h
    rw [e]
    refine (irrational_gamma_nonint hx fun ⟨j, hj⟩ => ?_).natCast_div hn
    obtain ⟨k, hk⟩ := h
    exact hne ⟨k - j, by push_cast; linarith⟩

/-- **`sumIsInt` decides whether `a + b` is an integer**, for `a`, `b` that are not. -/
theorem sumIsInt_iff {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) (hia : ¬ isInteger a = true) (hib : ¬ isInteger b = true) :
    sumIsInt a b = true ↔ ∃ k : ℤ, av + bv = k := by
  unfold sumIsInt
  dsimp only
  set P := a.precision?.getD 1 + b.precision?.getD 1 + 2 with hP
  have : NeZero P := ⟨by omega⟩
  have hr : addPrecRound a b P .Nearest
      = roundVal P .Nearest (some ((av + bv : ℝ) : EReal)) := by
    rw [addPrecRound_eq_liftVal₂, liftVal₂, ha, hb, Option.bind_some, Option.bind_some,
      Spec.add_coe_coe]
  rw [hr, Bool.and_eq_true, decide_eq_true_eq]
  obtain ⟨h1, h2⟩ := roundVal_coe P .Nearest (av + bv)
  constructor
  · rintro ⟨heq, hi⟩
    rw [h2, compare_eq_iff_eq] at heq
    rw [heq] at h1
    exact (isInteger_iff_of_toVal h1).mp hi
  · rintro ⟨k, hk⟩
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
    exact ⟨m2, (isInteger_iff_of_toVal m1).mpr ⟨k, hk⟩⟩

/-- **`genPochKnown`**: `y` is not an integer, neither argument is a pole, and `x` or `x + y` is an
integer. -/
theorem genPochKnown_iff {x y : AzBigExpFloat} {xv yv : ℝ} (hx : x.toVal = some (xv : EReal))
    (hy : y.toVal = some (yv : EReal)) :
    genPochKnown x y = true ↔ (¬ ∃ k : ℤ, yv = k) ∧ ¬ (xv ≤ 0 ∧ ∃ k : ℤ, xv = k) ∧
      ¬ (xv + yv ≤ 0 ∧ ∃ k : ℤ, xv + yv = k) ∧ ((∃ k : ℤ, xv = k) ∨ ∃ k : ℤ, xv + yv = k) := by
  have hpx : (isInteger x && le x zero) = true ↔ xv ≤ 0 ∧ ∃ k : ℤ, xv = k := by
    rw [Bool.and_eq_true, isInteger_iff_of_toVal hx, le_eq_true_iff hx toVal_zero', and_comm]
  have hps := sumIsNonposInt_iff hx hy
  have hiy := isInteger_iff_of_toVal hy
  have hix := isInteger_iff_of_toVal hx
  unfold genPochKnown
  rw [isFinite_of_toVal_coe hx, isFinite_of_toVal_coe hy, Bool.true_and, Bool.true_and,
    Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true',
    Bool.not_eq_true', ← Bool.not_eq_true, ← Bool.not_eq_true, ← Bool.not_eq_true, hpx, hps, hiy,
    Bool.or_eq_true, hix, and_assoc, and_assoc]
  refine and_congr_right fun hny => and_congr_right fun _ => and_congr_right fun _ => ?_
  by_cases h : ∃ k : ℤ, xv = k
  · simp [h]
  · rw [sumIsInt_iff hx hy (fun h' => h (hix.mp h')) (fun h' => hny (hiy.mp h'))]

/-- The value at the arguments of `genPochKnown` is irrational. -/
theorem irrational_genPoch {x y : AzBigExpFloat} {xv yv : ℝ} (hx : x.toVal = some (xv : EReal))
    (hy : y.toVal = some (yv : EReal)) (h : genPochKnown x y = true) :
    Irrational (Real.Gamma (xv + yv) / Real.Gamma xv) := by
  obtain ⟨h1, h2, h3, h4⟩ := (genPochKnown_iff hx hy).mp h
  obtain ⟨a, ha⟩ := exists_rat_of_toVal hx
  obtain ⟨b, hb⟩ := exists_rat_of_toVal hy
  exact irrational_gamma_quot ⟨a, ha⟩ ⟨a + b, by rw [ha, hb]; push_cast; rfl⟩ h2 h3
    (by rwa [add_sub_cancel_left]) h4

/-- What a float that is no pole satisfies, in the form of the convergence lemmas. -/
theorem not_pole_cases {t : ℝ} (h : ¬ (t ≤ 0 ∧ ∃ k : ℤ, t = k)) :
    0 < t ∨ (t < 0 ∧ ∀ k : ℤ, t ≠ k) := by
  rcases lt_trichotomy t 0 with h' | h' | h'
  · exact Or.inr ⟨h', fun k hk => h ⟨h'.le, k, hk⟩⟩
  · exact absurd ⟨h'.le, 0, by rw [h']; simp⟩ h
  · exact Or.inl h'

/-- **The Ziv certificate of `Γ(x + y)/Γ(x)`** at the arguments of `genPochKnown`. -/
theorem genPochApprox_cert {x y : AzBigExpFloat} (h : genPochKnown x y = true) (p : ℕ) [NeZero p]
    (mode : RoundingMode) (w₀ : ℕ) (hw₀ : 0 < w₀) :
    ∃ f : ℕ, (roundingPossible (genPochApprox x y (w₀ * 2 ^ f)).1
      (genPochApprox x y (w₀ * 2 ^ f)).2 p mode).isSome = true := by
  have hf : x.isFinite = true ∧ y.isFinite = true := by
    unfold genPochKnown at h
    simp only [Bool.and_eq_true] at h
    exact ⟨h.1.1.1.1.1, h.1.1.1.1.2⟩
  obtain ⟨xv, hx⟩ := exists_toVal_of_isFinite hf.1
  obtain ⟨yv, hy⟩ := exists_toVal_of_isFinite hf.2
  have hirr := irrational_genPoch hx hy h
  obtain ⟨-, h2, h3, -⟩ := (genPochKnown_iff hx hy).mp h
  exact (gammaApproxOf_bracketConv
    (genPochCore_coreConv hx hy (not_pole_cases h2) (not_pole_cases h3))).exists_isSome
    hirr.ne_zero p (not_mem_floatSet_of_irrational p hirr) mode w₀ hw₀

/-- The bracket of `Γ(x + y)/Γ(x)` is valid, or rejected. -/
theorem genPochApprox_valid_or_none {x y : AzBigExpFloat} {xv yv : ℝ}
    (hx : x.toVal = some (xv : EReal)) (hy : y.toVal = some (yv : EReal)) {w : ℕ} (hw : 64 ≤ w)
    (p : ℕ) [NeZero p] (mode : RoundingMode) :
    (∃ lv hv : ℝ, Rounds (genPochApprox x y w).1 lv ∧ Rounds (genPochApprox x y w).2 hv ∧
        lv ≤ Real.Gamma (xv + yv) / Real.Gamma xv ∧ Real.Gamma (xv + yv) / Real.Gamma xv ≤ hv) ∨
      roundingPossible (genPochApprox x y w).1 (genPochApprox x y w).2 p mode = none := by
  have h := gammaApproxOf_valid_or_none (c := genPochCore x y w)
    (fun _ _ hc => genPochCore_spec hx hy hw hc) w p mode
  exact h.imp_left fun ⟨lv, hv', h1, h2, h3, h4, _⟩ => ⟨lv, hv', h1, h2, h3, h4⟩

/-- The backed loop of `Γ(x + y)/Γ(x)` at the arguments of `genPochKnown` is correct. -/
theorem genPochBacked_eq {x y : AzBigExpFloat} {xv yv : ℝ} (hx : x.toVal = some (xv : EReal))
    (hy : y.toVal = some (yv : EReal)) (hk : genPochKnown x y = true) (p : ℕ) [NeZero p]
    (mode : RoundingMode) (fuel : ℕ) {w₀ : ℕ} (hw : 64 ≤ w₀)
    (h : ∃ f : ℕ, (roundingPossible (genPochApprox x y (w₀ * 2 ^ f)).1
      (genPochApprox x y (w₀ * 2 ^ f)).2 p mode).isSome = true) :
    zivLoopBacked (genPochApprox x y) p mode fuel w₀ h
      = roundVal p mode (some ((Real.Gamma (xv + yv) / Real.Gamma xv : ℝ) : EReal)) :=
  zivLoopBacked_eq p mode _
    (not_mem_floatSet_of_irrational p (irrational_genPoch hx hy hk)) 64
    (fun _ hw => genPochApprox_valid_or_none hx hy hw p mode) fuel _ hw (by omega) h

end Azurite.AzBigExpFloat
