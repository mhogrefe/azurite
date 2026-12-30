/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.BetaRatBracket
public import Azurite.AzBigExpFloat.Equiv.BetaCertificate
public import Azurite.AzBigExpFloat.Equiv.GammaRat
public import Azurite.AzBigExpFloat.Equiv.PowRat
public import Azurite.AzBigExpFloat.Equiv.RatPowRat
public import Azurite.AzRat.Equiv.Add

@[expose] public section

/-!
# The Beta function of two rationals: convergence and the Ziv certificate

* `argConv_rat`: a rational argument converges (`ArgConv`), so the bracket of `B(a, b)`
  converges (`betaRatApprox_bracketConv`).
* `irrational_beta_of_ratSpecial`: at the arguments recognized by `betaRatSpecial`, off the zeros
  of `B`, the value is irrational.
* `betaRat_not_mem_floatSet`, `betaRatApprox_cert`: at all the arguments that reach Ziv's loop
  the value is no rounding boundary, and the loop terminates.
-/

namespace Azurite.AzBigExpFloat

open Filter Topology

/-- The roundings of a rational enclose it. -/
theorem lnGammaRatEncl_isEncl (q : AzRat) (w : ℕ) :
    IsEncl (lnGammaRatEncl q w) ((AzRat.toRat q : ℚ) : ℝ) := by
  have : NeZero (w + 32) := ⟨by omega⟩
  obtain ⟨l, hl, hl1, -⟩ := ofAzRatRound_floor_abs q (w + 32)
  obtain ⟨h, hh, hh1, -⟩ := ofAzRatRound_ceiling_abs q (w + 32)
  exact ⟨l, h, hl, hh, hl1, hh1⟩

/-- `gammaRatFrac` answers with the sign of `q − k` and a positive enclosure of `|q − k|`. -/
theorem gammaRatFrac_spec (q : AzRat) {W : ℕ} {σ : Bool} {k : AzInt} {A : Encl}
    (h : gammaRatFrac q W = some (σ, k, A)) :
    IsEnclPos A ((if σ then -1 else 1) * (((AzRat.toRat q : ℚ) : ℝ) - k.toInt)) := by
  unfold gammaRatFrac at h
  dsimp only at h
  generalize (q.round .Nearest).1 = k' at h
  have hdv : ((AzRat.toRat (q - k'.toAzRat) : ℚ) : ℝ)
      = ((AzRat.toRat q : ℚ) : ℝ) - k'.toInt := by
    rw [AzRat.toRat_sub, AzRat.toRat_toAzRat_int]
    push_cast
    rfl
  split_ifs at h with h0 hs
  · rw [Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have := lnGammaRatEncl_spec _ ((toRat_sign_iff _ h0).mp hs) W
    rw [hdv] at this
    simpa [hs] using this
  · have hs' : (q - k'.toAzRat).sign = false := by simpa using hs
    rw [Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hneg := toRat_neg_of_sign_false _ h0 hs'
    have hv : ((AzRat.toRat (-(q - k'.toAzRat)) : ℚ) : ℝ)
        = -(((AzRat.toRat q : ℚ) : ℝ) - k'.toInt) := by
      rw [AzRat.toRat_neg, Rat.cast_neg, hdv]
    have := lnGammaRatEncl_spec (-(q - k'.toAzRat)) (by rw [hv]; rw [hdv] at hneg; linarith) W
    rw [hv] at this
    simpa [hs'] using this

/-- A rational is a non-positive integer exactly when its denominator is `1` and it is `0` or
negative. -/
theorem nonpos_int_iff (s : AzRat) :
    (s.den = 1 ∧ (s.num = 0 ∨ s.sign = false)) ↔
      ((AzRat.toRat s : ℚ) : ℝ) ≤ 0 ∧ ∃ k : ℤ, ((AzRat.toRat s : ℚ) : ℝ) = k := by
  constructor
  · rintro ⟨hd, h⟩
    refine ⟨?_, _, coe_toRat_eq_mkNorm_of_den_one s hd⟩
    rcases h with h0 | hs
    · rw [coe_toRat_eq_zero_of_num_eq_zero s h0]
    · by_cases h0 : s.num = 0
      · rw [coe_toRat_eq_zero_of_num_eq_zero s h0]
      · exact (toRat_neg_of_sign_false s h0 hs).le
  · rintro ⟨hle, hk⟩
    have hd : s.den = 1 := by
      by_contra hd
      exact not_exists_int_of_den_ne_one s hd hk
    refine ⟨hd, ?_⟩
    by_cases h0 : s.num = 0
    · exact Or.inl h0
    · right
      by_contra hs
      have := (toRat_sign_iff s h0).mp (by simpa using hs)
      linarith

/-- A rational argument converges where `Γ` is finite and nonzero. -/
theorem argConv_rat (q : AzRat)
    (h : 0 < ((AzRat.toRat q : ℚ) : ℝ) ∨
      (((AzRat.toRat q : ℚ) : ℝ) < 0 ∧ ∀ k : ℤ, ((AzRat.toRat q : ℚ) : ℝ) ≠ k)) :
    ArgConv (lnGammaRatEncl q) (gammaRatFrac q) ((AzRat.toRat q : ℚ) : ℝ) := by
  refine ⟨⟨4 * |((AzRat.toRat q : ℚ) : ℝ)|, fun V _ => ?_⟩, ?_⟩
  · have : NeZero (V + 32) := ⟨by omega⟩
    obtain ⟨l, hl, hl1, hl2⟩ := ofAzRatRound_floor_abs q (V + 32)
    obtain ⟨u, hu, hu1, hu2⟩ := ofAzRatRound_ceiling_abs q (V + 32)
    refine ⟨l, u, hl, hu, hl1, hu1, ?_⟩
    have hpow : (1 / 2 : ℝ) ^ (V + 32) ≤ (1 / 2 : ℝ) ^ V :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)
    have := mul_le_mul_of_nonneg_left hpow (abs_nonneg ((AzRat.toRat q : ℚ) : ℝ))
    linarith
  · rcases h with h | ⟨h, hint⟩
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      have e : (fun ws => (gammaRatFrac q (ws + 16)).bind
          fun t => gammaSinOfFrac t.1 t.2.1 t.2.2 (ws + 16) ws)
          = fun w => gammaRatSinEncl q (w + 16) w := by
        funext w
        unfold gammaRatFrac gammaRatSinEncl
        dsimp only
        split_ifs <;> rfl
      rw [e]
      exact gammaRatSinEncl_conv q hint

/-- **The core of `B(a, b)` converges** for rationals where none of `a`, `b`, `a + b` is `0`
or a negative integer. -/
theorem betaRatCore_coreConv (a b : AzRat)
    (hA : 0 < ((AzRat.toRat a : ℚ) : ℝ) ∨
      (((AzRat.toRat a : ℚ) : ℝ) < 0 ∧ ∀ k : ℤ, ((AzRat.toRat a : ℚ) : ℝ) ≠ k))
    (hB : 0 < ((AzRat.toRat b : ℚ) : ℝ) ∨
      (((AzRat.toRat b : ℚ) : ℝ) < 0 ∧ ∀ k : ℤ, ((AzRat.toRat b : ℚ) : ℝ) ≠ k))
    (hS : 0 < ((AzRat.toRat a : ℚ) : ℝ) + ((AzRat.toRat b : ℚ) : ℝ) ∨
      (((AzRat.toRat a : ℚ) : ℝ) + ((AzRat.toRat b : ℚ) : ℝ) < 0 ∧
        ∀ k : ℤ, ((AzRat.toRat a : ℚ) : ℝ) + ((AzRat.toRat b : ℚ) : ℝ) ≠ k)) :
    CoreConv (betaEnclOf (lnGammaRatEncl a) (lnGammaRatEncl b) (lnGammaRatEncl (a + b))
        (gammaRatExp a) (gammaRatExp b) (gammaRatExp (a + b)) (gammaRatFrac a) (gammaRatFrac b)
        (gammaRatFrac (a + b)))
      (Real.Gamma ((AzRat.toRat a : ℚ) : ℝ) * Real.Gamma ((AzRat.toRat b : ℚ) : ℝ)
        / Real.Gamma (((AzRat.toRat a : ℚ) : ℝ) + ((AzRat.toRat b : ℚ) : ℝ))) := by
  have hsum : ((AzRat.toRat (a + b) : ℚ) : ℝ)
      = ((AzRat.toRat a : ℚ) : ℝ) + ((AzRat.toRat b : ℚ) : ℝ) := by
    rw [AzRat.toRat_add]; push_cast; rfl
  rw [← hsum] at hS ⊢
  exact betaEnclOf_coreConv (argConv_rat a hA) (argConv_rat b hB) (argConv_rat (a + b) hS)
    (fun W σ k E _ hF => gammaRatFrac_spec a hF) (fun W σ k E _ hF => gammaRatFrac_spec b hF)
    (fun W σ k E _ hF => gammaRatFrac_spec (a + b) hF)

/-- **The bracket of `B(a, b)` converges** for rationals. -/
theorem betaRatApprox_bracketConv (a b : AzRat)
    (hA : 0 < ((AzRat.toRat a : ℚ) : ℝ) ∨
      (((AzRat.toRat a : ℚ) : ℝ) < 0 ∧ ∀ k : ℤ, ((AzRat.toRat a : ℚ) : ℝ) ≠ k))
    (hB : 0 < ((AzRat.toRat b : ℚ) : ℝ) ∨
      (((AzRat.toRat b : ℚ) : ℝ) < 0 ∧ ∀ k : ℤ, ((AzRat.toRat b : ℚ) : ℝ) ≠ k))
    (hS : 0 < ((AzRat.toRat a : ℚ) : ℝ) + ((AzRat.toRat b : ℚ) : ℝ) ∨
      (((AzRat.toRat a : ℚ) : ℝ) + ((AzRat.toRat b : ℚ) : ℝ) < 0 ∧
        ∀ k : ℤ, ((AzRat.toRat a : ℚ) : ℝ) + ((AzRat.toRat b : ℚ) : ℝ) ≠ k)) :
    BracketConv (betaRatApprox a b (a + b))
      (Real.Gamma ((AzRat.toRat a : ℚ) : ℝ) * Real.Gamma ((AzRat.toRat b : ℚ) : ℝ)
        / Real.Gamma (((AzRat.toRat a : ℚ) : ℝ) + ((AzRat.toRat b : ℚ) : ℝ))) :=
  gammaApproxOf_bracketConv (betaRatCore_coreConv a b hA hB hS)

theorem den_toRat_ne_one {q : AzRat} (h : q.den ≠ 1) : (AzRat.toRat q).den ≠ 1 := by
  have hden : (AzRat.toRat q).den = q.den.toNat := rfl
  rw [hden]
  intro h1
  exact h (AzNat.toNat_injective (by rw [h1, AzNat.toNat_one]))

/-- What `betaRatSpecial` says. -/
theorem betaRatSpecial_spec {a b : AzRat} (hc : betaRatSpecial a b = true) :
    a.den ≠ 1 ∧ b.den ≠ 1 := by
  unfold betaRatSpecial at hc
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using hc

/-- **`B(a, b)` is irrational at the rationals recognized by `betaRatSpecial`**, off its
zeros: a rational multiple of `π / sin (π a)` when `a + b` is an integer, and transcendental
by Schneider's theorem otherwise. -/
theorem irrational_beta_of_ratSpecial {a b : AzRat} (hc : betaRatSpecial a b = true)
    (hs : ¬ ((a + b).den = 1 ∧ ((a + b).num = 0 ∨ (a + b).sign = false))) :
    Irrational (Real.Gamma ((AzRat.toRat a : ℚ) : ℝ) * Real.Gamma ((AzRat.toRat b : ℚ) : ℝ)
      / Real.Gamma (((AzRat.toRat a : ℚ) : ℝ) + ((AzRat.toRat b : ℚ) : ℝ))) := by
  obtain ⟨hda, hdb⟩ := betaRatSpecial_spec hc
  have hsumq : AzRat.toRat (a + b) = AzRat.toRat a + AzRat.toRat b := AzRat.toRat_add a b
  have hsden : (AzRat.toRat a + AzRat.toRat b).den = (a + b).den.toNat := by
    rw [← hsumq]
    rfl
  rw [nonpos_int_iff] at hs
  by_cases h1 : (a + b).den = 1
  · refine Azurite.Chudnovsky.irrational_beta_of_den (den_toRat_ne_one hda)
      (den_toRat_ne_one hdb) (Or.inl ⟨by rw [hsden, h1, AzNat.toNat_one], ?_⟩)
    by_contra hle
    push Not at hle
    refine hs ⟨?_, _, coe_toRat_eq_mkNorm_of_den_one (a + b) h1⟩
    rw [hsumq]
    exact_mod_cast hle
  · have hne : (AzRat.toRat a + AzRat.toRat b).den ≠ 1 := by
      rw [← hsumq]
      exact den_toRat_ne_one h1
    exact Azurite.Fermat.irrational_beta_of_den_ne_one (den_toRat_ne_one hda)
      (den_toRat_ne_one hdb) hne

/-- A rational with a denominator other than `1` is positive, or negative and not an
integer. -/
theorem rat_arg_cases {q : AzRat} (hd : q.den ≠ 1) :
    0 < ((AzRat.toRat q : ℚ) : ℝ) ∨
      (((AzRat.toRat q : ℚ) : ℝ) < 0 ∧ ∀ k : ℤ, ((AzRat.toRat q : ℚ) : ℝ) ≠ k) := by
  have hni := not_exists_int_of_den_ne_one q hd
  exact beta_arg_cases (fun h0 => hni ⟨0, by simpa using h0⟩) (fun h => hni h.2)

/-- `betaRatPole` decides whether a rational is a negative integer. -/
theorem betaRatPole_iff (q : AzRat) :
    betaRatPole q = true ↔
      ((AzRat.toRat q : ℚ) : ℝ) < 0 ∧ ∃ k : ℤ, ((AzRat.toRat q : ℚ) : ℝ) = k := by
  unfold betaRatPole
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    Bool.not_eq_true']
  by_cases h0 : q.num = 0
  · have hz := coe_toRat_eq_zero_of_num_eq_zero q h0
    constructor
    · rintro ⟨⟨hne, -⟩, -⟩; exact absurd h0 hne
    · rintro ⟨hlt, -⟩; rw [hz] at hlt; exact absurd hlt (lt_irrefl _)
  · constructor
    · rintro ⟨⟨-, hd⟩, hs⟩
      exact gammaRat_pole h0 ⟨hd, hs⟩
    · intro h
      by_contra hcon
      exact gammaRat_not_pole h0 (fun hp => hcon ⟨⟨h0, hp.1⟩, hp.2⟩) h

theorem num_eq_zero_iff_coe (q : AzRat) : q.num = 0 ↔ ((AzRat.toRat q : ℚ) : ℝ) = 0 :=
  ⟨coe_toRat_eq_zero_of_num_eq_zero q, fun h =>
    (AzRat.toRat_eq_zero_iff q).mp (by exact_mod_cast h)⟩

/-- `B(a, b)` is no rounding boundary at an integer `b` beyond the range of the exact values. -/
theorem betaRat_not_mem_floatSet_of_int {a b : AzRat} {p : ℕ} [NeZero p]
    (hpa : betaRatPole a ≠ true) (hpb : betaRatPole b ≠ true) (ha0 : a.num ≠ 0)
    (hb0 : b.num ≠ 0) (h1 : ¬ betaRatIsSmallInt a b p = true)
    (h2 : ¬ betaRatIsSmallInt b a p = true) (hd : b.den = 1) :
    ((Real.Gamma ((AzRat.toRat a : ℚ) : ℝ) * Real.Gamma ((AzRat.toRat b : ℚ) : ℝ)
      / Real.Gamma (((AzRat.toRat a : ℚ) : ℝ) + ((AzRat.toRat b : ℚ) : ℝ)) : ℝ) : EReal)
      ∉ floatSet (p + 1) := by
  have hsb : b.sign = true := by
    by_contra h
    exact hpb (by simp [betaRatPole, hb0, hd, h])
  have hbv : ((AzRat.toRat b : ℚ) : ℝ) = (b.num.toNat : ℕ) := by
    rw [coe_toRat_eq_mkNorm_of_den_one b hd, AzNat.toInt_mkNorm, hsb]
    simp
  have hbn0 : b.num.toNat ≠ 0 := fun h0 =>
    hb0 (AzNat.toNat_injective (by rw [h0, AzNat.toNat_zero]))
  have hbn1 : b.num.toNat ≠ 1 := fun h => h1 (by
    have h' : b.num = 1 := AzNat.toNat_injective (by rw [h, AzNat.toNat_one])
    unfold betaRatIsSmallInt
    rw [decide_eq_true_eq]
    refine ⟨hd, hsb, hb0, ?_, Or.inl h'⟩
    rw [AzNat.le_iff_toNat_le, h, AzNat.toNat_ofNat]
    norm_num)
  have ha0' : ((AzRat.toRat a : ℚ) : ℝ) ≠ 0 := fun h => ha0 ((num_eq_zero_iff_coe a).mpr h)
  have hx := ne_neg_nat_of_not_pole ha0' fun h => hpa ((betaRatPole_iff a).mpr h)
  have hden : (AzRat.toRat a).den = a.den.toNat := rfl
  have hnum : (AzRat.toRat a).num.natAbs = a.num.toNat := by
    show (if a.sign then (a.num.toNat : ℤ) else -(a.num.toNat : ℤ)).natAbs = _
    cases a.sign <;> simp
  have ha1 : AzRat.toRat a ≠ 1 := fun h => h2 (by
    have hd1 : a.den = 1 := AzNat.toNat_injective (by rw [← hden, h, AzNat.toNat_one]; rfl)
    have hn1 : a.num = 1 := AzNat.toNat_injective (by rw [← hnum, h, AzNat.toNat_one]; rfl)
    have hs1 : a.sign = true := (toRat_sign_iff a ha0).mpr (by rw [h]; norm_num)
    unfold betaRatIsSmallInt
    rw [decide_eq_true_eq]
    refine ⟨hd1, hs1, ha0, ?_, Or.inl hn1⟩
    rw [AzNat.le_iff_toNat_le, hn1, AzNat.toNat_one, AzNat.toNat_ofNat]
    norm_num)
  rw [hbv]
  refine beta_int_not_mem_floatSet (by omega) hx ha1 p fun h => h1 ?_
  rw [hnum, hden, AzNat.size_toNat, AzNat.size_toNat] at h
  unfold betaRatIsSmallInt
  rw [decide_eq_true_eq]
  refine ⟨hd, hsb, hb0, ?_, Or.inr h.2⟩
  rw [AzNat.le_iff_toNat_le, AzNat.toNat_ofNat]
  exact h.1

/-- **`B(a, b)` is no rounding boundary** at the rationals that reach Ziv's loop. -/
theorem betaRat_not_mem_floatSet {a b : AzRat} {p : ℕ} [NeZero p]
    (hn : ¬ (betaRatPole a || betaRatPole b) = true) (hz : ¬ (a.num = 0 ∨ b.num = 0))
    (h1 : ¬ betaRatIsSmallInt a b p = true) (h2 : ¬ betaRatIsSmallInt b a p = true)
    (hs : ¬ ((a + b).den = 1 ∧ ((a + b).num = 0 ∨ (a + b).sign = false))) :
    ((Real.Gamma ((AzRat.toRat a : ℚ) : ℝ) * Real.Gamma ((AzRat.toRat b : ℚ) : ℝ)
      / Real.Gamma (((AzRat.toRat a : ℚ) : ℝ) + ((AzRat.toRat b : ℚ) : ℝ)) : ℝ) : EReal)
      ∉ floatSet (p + 1) := by
  rw [Bool.or_eq_true] at hn
  push Not at hn hz
  by_cases hdb : b.den = 1
  · exact betaRat_not_mem_floatSet_of_int hn.1 hn.2 hz.1 hz.2 h1 h2 hdb
  by_cases hda : a.den = 1
  · rw [mul_comm (Real.Gamma _), add_comm ((AzRat.toRat a : ℚ) : ℝ)]
    exact betaRat_not_mem_floatSet_of_int hn.2 hn.1 hz.2 hz.1 h2 h1 hda
  · exact not_mem_floatSet_of_irrational p
      (irrational_beta_of_ratSpecial (by simp [betaRatSpecial, hda, hdb]) hs)

/-- **The Ziv certificate of `B(a, b)`** at all the rationals that reach the loop: some level
`w₀ 2^f` is accepted. -/
theorem betaRatApprox_cert {a b : AzRat} {p : ℕ}
    (hn : ¬ (betaRatPole a || betaRatPole b) = true) (hz : ¬ (a.num = 0 ∨ b.num = 0))
    (h1 : ¬ betaRatIsSmallInt a b p = true) (h2 : ¬ betaRatIsSmallInt b a p = true)
    (hs : ¬ ((a + b).den = 1 ∧ ((a + b).num = 0 ∨ (a + b).sign = false)))
    [NeZero p] (mode : RoundingMode) (w₀ : ℕ) (hw₀ : 0 < w₀) :
    ∃ f : ℕ, (roundingPossible (betaRatApprox a b (a + b) (w₀ * 2 ^ f)).1
      (betaRatApprox a b (a + b) (w₀ * 2 ^ f)).2 p mode).isSome = true := by
  have hB := betaRat_not_mem_floatSet hn hz h1 h2 hs
  rw [Bool.or_eq_true, betaRatPole_iff, betaRatPole_iff] at hn
  rw [num_eq_zero_iff_coe, num_eq_zero_iff_coe] at hz
  have hsum : ((AzRat.toRat (a + b) : ℚ) : ℝ)
      = ((AzRat.toRat a : ℚ) : ℝ) + ((AzRat.toRat b : ℚ) : ℝ) := by
    rw [AzRat.toRat_add]; push_cast; rfl
  have hS := beta_sum_cases (fun h => hs ((nonpos_int_iff (a + b)).mpr (by rw [hsum]; exact h)))
  exact gammaApproxOf_isSome_exists_of_not_mem
    (betaRatCore_coreConv a b
      (beta_arg_cases (fun h => hz (Or.inl h)) fun h => hn (Or.inl h))
      (beta_arg_cases (fun h => hz (Or.inr h)) fun h => hn (Or.inr h)) hS) p hB mode w₀ hw₀

end Azurite.AzBigExpFloat
