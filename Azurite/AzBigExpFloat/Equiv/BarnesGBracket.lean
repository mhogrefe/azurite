/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.BarnesGBracket
public import Azurite.AzBigExpFloat.Equiv.GlaisherKinkelin
public import Azurite.AzBigExpFloat.Equiv.BetaBracket
public import Azurite.Theory.Transcendental.BarnesGReflect
public import Azurite.AzNat.Equiv.Digits

@[expose] public section

/-!
# The bracket of the Barnes `G`-function encloses

`barnesGLnEnclOf_spec`: at every level `w ≥ 64`, an answer `(neg, L)` of `barnesGLnEnclOf A w` at an
argument `x` that is no zero of `G` has `neg` the sign of `G(x)` and `L` an enclosure of
`ln |G(x)|`; `barnesGCoreOf_spec`: the same for the enclosure of `|G(x)|`.  What is asked of the
argument is `BarnesPtArg`, `BarnesReflArg` and `BarnesArg`.  The pieces: `barnesShift_spec`
(`x + N > n + 1`), `barnesProd_spec` (the product and the sign, for a short and for a long
argument), `altSumLoop_isEncl` (the alternating loop, generically), `barnesNu_alt` and
`stirlingMu_alt` (the terms envelop the sums at a real argument), `barnesPtLn_isEncl` (the combined
expansion, `DLMF.log_barnesGR_shift`) and `barnesReflEncl_spec` (the reflection).
-/

namespace Azurite.AzBigExpFloat

open Finset DLMF
open scoped Nat

/-! ### The remainder at a real argument, in the alternating form -/

theorem altPartial_barnesTau {y : ℝ} (hy : 0 < y) :
    ∀ k, 1 ≤ k → altPartial (barnesTau y) k = -∑ i ∈ Icc 1 (k - 1), barnesTerm y i := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp [altPartial]
  | succ k hk ih =>
    rw [altPartial_succ hk, ih, Nat.add_sub_cancel]
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, sum_Icc_succ_top (by omega), barnesTerm_eq_tau hy (by omega),
      pow_succ]
    ring

/-- **The terms envelop the remainder**: `−R(y) − C` is the alternating partial sum before the
index `k` plus a remainder of the sign of the term `k`, bounded by it. -/
theorem barnesMu_alt {y : ℝ} (hy : 0 < y) {k : ℕ} (hk : 1 ≤ k) :
    ∃ r : ℝ, -(glaisherR y).re - glaisherC = altPartial (barnesTau y) k + r ∧
      0 ≤ (-1) ^ (k + 1) * r ∧ |r| ≤ barnesTau y k := by
  obtain ⟨h1, h2⟩ := barnesRho_enveloping hy hk
  refine ⟨-barnesRho y (k - 1), ?_, ?_, by rwa [abs_neg]⟩
  · rw [altPartial_barnesTau hy k hk, barnesRho]
    ring
  · rw [pow_succ]
    linarith

/-! ### The term -/

/-! ### The shift -/

theorem azIntPos_cast (e : AzInt) : ((azIntPos e : ℕ) : ℤ) = max e.toInt 0 := expPos_eq_max e

/-- `x + N > n + 1`. -/
theorem barnesShift_spec {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal)) (n : ℕ) :
    (n : ℝ) + 1 < xv + barnesShift x n := by
  obtain ⟨ht, -⟩ := truncToAzInt_spec hx
  have hN : (((n : ℤ) + 2 - (truncToAzInt x).toInt : ℤ) : ℝ) ≤ (barnesShift x n : ℝ) := by
    have h := azIntPos_cast ((AzNat.ofNat (n + 2)).toAzInt - truncToAzInt x)
    rw [AzInt.toInt_sub, AzNat.toInt_toAzInt, AzNat.toNat_ofNat] at h
    have h2 : ((n + 2 : ℕ) : ℤ) - (truncToAzInt x).toInt ≤ (barnesShift x n : ℤ) := by
      unfold barnesShift
      rw [h]
      exact le_max_left _ _
    have h3 : (((n : ℤ) + 2 - (truncToAzInt x).toInt : ℤ) : ℝ)
        ≤ ((barnesShift x n : ℤ) : ℝ) := by
      exact_mod_cast (by push_cast at h2 ⊢; linarith : (n : ℤ) + 2 - (truncToAzInt x).toInt
        ≤ (barnesShift x n : ℤ))
    exact_mod_cast h3
  push_cast at hN
  have := abs_lt.mp ht
  linarith

/-! ### The products -/

/-- **One factor**: the sign of `x + k` and a lower bound of `|x + k|` within `e^(8u)`. -/
theorem barnesFrac_spec {V : ℕ} [NeZero V] (hu : (1 / 2 : ℝ) ^ V ≤ 1 / 8) {x : AzBigExpFloat}
    {xv : ℝ} (hx : x.toVal = some (xv : EReal)) {k : ℕ} (hk : xv + k ≠ 0) :
    ∃ (σ : Bool) (f : AzBigExpFloat), barnesFrac V x k = some (σ, f) ∧
      LLow f |xv + k| (8 * (1 / 2 : ℝ) ^ V) ∧
      (if σ then (-1 : ℝ) else 1) * (xv + k) = |xv + k| := by
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V := by positivity
  have hd0 : 0 < |xv + k| := abs_pos.mpr hk
  have hK := toVal_ofAzNat_ofNat k
  unfold barnesFrac
  dsimp only
  by_cases hex : exactSumPrec x (ofAzNat (AzNat.ofNat k)) ≤ 2 * V
  · -- the exact sum
    simp only [hex, ↓reduceIte]
    have hd : (exactAdd x (ofAzNat (AzNat.ofNat k))).toVal = some ((xv + k : ℝ) : EReal) := by
      rw [toVal_exactAdd (isFinite_of_toVal_coe hx) (isFinite_of_toVal_coe hK),
        fval_of_toVal_coe hx, fval_of_toVal_coe hK]
    rcases lt_or_gt_of_ne hk with hneg | hpos
    · have c1 : lt zero (exactAdd x (ofAzNat (AzNat.ofNat k))) = false := by
        rw [← Bool.not_eq_true, lt_eq_true_iff toVal_zero' hd]
        linarith
      have c2 : lt (exactAdd x (ofAzNat (AzNat.ofNat k))) zero = true :=
        (lt_eq_true_iff hd toVal_zero').mpr hneg
      refine ⟨true, -exactAdd x (ofAzNat (AzNat.ofNat k)),
        by simp only [c1, c2, Bool.false_eq_true, ↓reduceIte], ?_, ?_⟩
      · refine ⟨-(xv + k), ?_, by linarith, by rw [abs_of_neg hneg], ?_⟩
        · rw [toVal_neg, hd, Option.map_some, EReal.coe_neg]
        · rw [abs_of_neg hneg]
          exact le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by positivity))
      · simp only [↓reduceIte, neg_one_mul]
        rw [abs_of_neg hneg]
    · have c1 : lt zero (exactAdd x (ofAzNat (AzNat.ofNat k))) = true :=
        (lt_eq_true_iff toVal_zero' hd).mpr hpos
      refine ⟨false, exactAdd x (ofAzNat (AzNat.ofNat k)), by simp only [c1, ↓reduceIte], ?_,
        ?_⟩
      · refine ⟨xv + k, hd, hpos, by rw [abs_of_pos hpos], ?_⟩
        rw [abs_of_pos hpos]
        exact le_mul_of_one_le_right hpos.le (Real.one_le_exp (by positivity))
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        rw [abs_of_pos hpos]
  · -- the enclosure
    simp only [hex, ↓reduceIte]
    have hD := (AEncl.exact hx).add (w := V) (AEncl.natEncl k) (B := |xv + k|) (by linarith)
    obtain ⟨σ, F, hF, hFL⟩ := fracOfEncl_some hD (by
      have := mul_le_mul_of_nonneg_left hu hd0.le
      linarith) hk
    have hFs := fracOfEncl_spec hD.isEncl hF
    refine ⟨σ, F.1, by rw [hF]; rfl, ?_, ?_⟩
    · obtain ⟨l, h, hl, hh, h0, h1, h2, h3⟩ := hFL
      refine ⟨l, hl, h0, h1, h2.trans (h3.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (le_of_eq ?_)) h0.le))⟩
      field_simp
      ring
    · obtain ⟨l, h, hl, hh, h0, h1, h2⟩ := hFs
      obtain ⟨l', h', hl', hh', -, h1', -⟩ := hFL
      rw [hl, Option.some.injEq, EReal.coe_eq_coe_iff] at hl'
      have hpos : 0 < (if σ then (-1 : ℝ) else 1) * (xv + k) := lt_of_lt_of_le h0 h1
      cases σ
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hpos ⊢
        exact (abs_of_pos hpos).symm
      · simp only [↓reduceIte, neg_one_mul] at hpos ⊢
        exact (abs_of_neg (by linarith)).symm

/-- **The suffix products rounded down**: an answer, a lower bound of the product within
`e^(lamW + k lamS + 16 k² u)`, and the sign, from factors within `e^(10u)`. -/
theorem barnesProdLo_llow {V : ℕ} [NeZero V] (hu : (1 / 2 : ℝ) ^ V ≤ 1 / 8)
    {F : ℕ → Option (Bool × AzBigExpFloat)} {xv : ℝ}
    (hF : ∀ k : ℕ, xv + k ≠ 0 → ∃ (σ : Bool) (f : AzBigExpFloat), F k = some (σ, f) ∧
      LLow f |xv + k| (10 * (1 / 2 : ℝ) ^ V) ∧
      (if σ then (-1 : ℝ) else 1) * (xv + k) = |xv + k|) (hnz : ∀ m : ℕ, xv ≠ -m) :
    ∀ (k : ℕ) (s w : AzBigExpFloat) (neg : Bool) (sv wv lamS lamW : ℝ), 0 ≤ lamS →
      LLow s sv lamS → LLow w wv lamW →
      ∃ (neg' : Bool) (w' : AzBigExpFloat), barnesProdLo V F k s w neg = some (neg', w') ∧
        LLow w' (wv * sv ^ k * ∏ j ∈ range k, |xv + j| ^ (j + 1))
          (lamW + k * lamS + 16 * (k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ V) ∧
        (if neg' then (-1 : ℝ) else 1) * ∏ j ∈ range k, (xv + j) ^ (j + 1)
          = (if neg then (-1 : ℝ) else 1) * ∏ j ∈ range k, |xv + j| ^ (j + 1)
  | 0, s, w, neg, sv, wv, lamS, lamW, _, _, hw => by
    refine ⟨neg, w, by rw [barnesProdLo], ?_, by simp⟩
    simpa using hw
  | k + 1, s, w, neg, sv, wv, lamS, lamW, hS0, hs, hw => by
    have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V := by positivity
    have hd : xv + k ≠ 0 := fun h => hnz k (by linarith)
    obtain ⟨σ, f, hFk, hfL, habs⟩ := hF k hd
    have hs' := hs.mulFloor hu hfL
    have hw' := hw.mulFloor hu hs'
    obtain ⟨neg', w', h1, h2, h3⟩ := barnesProdLo_llow hu hF hnz k _ _
      (neg != (σ && k % 2 == 0)) _ _ _ _ (by positivity) hs' hw'
    refine ⟨neg', w', ?_, ?_, ?_⟩
    · rw [barnesProdLo, hFk]
      exact h1
    · have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      refine (congrArg (fun v => LLow w' v _) ?_).mp (h2.mono ?_)
      · rw [prod_range_succ]
        ring
      · push_cast
        nlinarith [mul_nonneg hk0 hu0, mul_nonneg hk0 hS0]
    · have hx' : xv + k = (if σ then (-1 : ℝ) else 1) * |xv + k| := by
        rw [← habs, ← mul_assoc]
        cases σ <;> simp
      rw [prod_range_succ, prod_range_succ, ← mul_assoc, h3]
      have hsgn : (if (neg != (σ && k % 2 == 0)) then (-1 : ℝ) else 1) * (xv + k) ^ (k + 1)
          = (if neg then (-1 : ℝ) else 1) * |xv + k| ^ (k + 1) := by
        conv_lhs => rw [hx', mul_pow]
        rcases Nat.even_or_odd k with he | ho
        · have hk2 : k % 2 = 0 := Nat.even_iff.mp he
          have hp : ((if σ then (-1 : ℝ) else 1)) ^ (k + 1) = if σ then (-1 : ℝ) else 1 := by
            cases σ
            · simp
            · simp [Even.neg_one_pow he, pow_succ]
          rw [hp]
          cases neg <;> cases σ <;> simp [hk2]
        · have hk2 : k % 2 = 1 := Nat.odd_iff.mp ho
          have hp : ((if σ then (-1 : ℝ) else 1)) ^ (k + 1) = 1 := by
            cases σ
            · simp
            · simp [Odd.neg_one_pow ho, pow_succ]
          rw [hp]
          cases neg <;> cases σ <;> simp [hk2]
      linear_combination (∏ j ∈ range k, |xv + j| ^ (j + 1)) * hsgn

/-- `16 N² 2^(−V)` is tiny when `N < 2^L` and `V ≥ 3L + 64`. -/
theorem sq_mul_half_pow_le {N L V : ℕ} (hN : N < 2 ^ L) (hV : 3 * L + 64 ≤ V) :
    16 * (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ V ≤ 1 / 2 := by
  have h1 : (N : ℝ) ^ 2 ≤ ((2 : ℝ) ^ L) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg N) (by exact_mod_cast hN.le) 2
  have h2 : (1 / 2 : ℝ) ^ V ≤ (1 / 2 : ℝ) ^ (2 * L) * (1 / 2 : ℝ) ^ 64 := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h3 : ((2 : ℝ) ^ L) ^ 2 * (1 / 2 : ℝ) ^ (2 * L) = 1 := by
    rw [← pow_mul, mul_comm L 2, ← mul_pow]
    norm_num
  have h4 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V := by positivity
  calc 16 * (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ V
      ≤ 16 * ((2 : ℝ) ^ L) ^ 2 * ((1 / 2 : ℝ) ^ (2 * L) * (1 / 2 : ℝ) ^ 64) :=
        mul_le_mul (by linarith) h2 h4 (by positivity)
    _ = 16 * (((2 : ℝ) ^ L) ^ 2 * (1 / 2 : ℝ) ^ (2 * L)) * (1 / 2 : ℝ) ^ 64 := by ring
    _ ≤ 1 / 2 := by rw [h3]; norm_num

/-- **The enclosure of the product**: rounded down, the upper end from the count of the
roundings. -/
theorem barnesProdLo_lencl {V : ℕ} [NeZero V] (hu : (1 / 2 : ℝ) ^ V ≤ 1 / 8)
    {F : ℕ → Option (Bool × AzBigExpFloat)} {xv : ℝ}
    (hF : ∀ k : ℕ, xv + k ≠ 0 → ∃ (σ : Bool) (f : AzBigExpFloat), F k = some (σ, f) ∧
      LLow f |xv + k| (10 * (1 / 2 : ℝ) ^ V) ∧
      (if σ then (-1 : ℝ) else 1) * (xv + k) = |xv + k|) (hnz : ∀ m : ℕ, xv ≠ -m) (N : ℕ)
    (hN : 16 * (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ V ≤ 1 / 2) :
    ∃ (neg : Bool) (wlo : AzBigExpFloat), barnesProdLo V F N one one false = some (neg, wlo) ∧
      LEncl (wlo, glaisherUpper V wlo (16 * N * N)) (∏ j ∈ range N, |xv + j| ^ (j + 1))
        ((32 * (N : ℝ) ^ 2 + 4) * (1 / 2 : ℝ) ^ V) ∧
      (if neg then (-1 : ℝ) else 1) * ∏ j ∈ range N, (xv + j) ^ (j + 1)
        = ∏ j ∈ range N, |xv + j| ^ (j + 1) := by
  obtain ⟨neg, wlo, h1, h2, h3⟩ := barnesProdLo_llow hu hF hnz N one one false 1 1 0 0 le_rfl
    (LLow.exact toVal_one' one_pos) (LLow.exact toVal_one' one_pos)
  refine ⟨neg, wlo, h1, ?_, by simpa using h3⟩
  simp only [one_pow, one_mul, mul_zero, zero_add] at h2
  have := h2.toEncl (K := 16 * N * N) (le_of_eq (by push_cast; ring))
    (by push_cast; linarith [show 16 * (N : ℝ) * N * (1 / 2 : ℝ) ^ V
      = 16 * (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ V by ring])
  refine this.mono (le_of_eq ?_)
  push_cast
  ring

/-! ### The argument -/

/-- **What the bracket asks of a point** `x = xv`: enclosures of width at most `2^(−V)`,
a shift beyond `n + 1` that grows no faster than `n`, the factors `|x + k|` within
`e^(10u)` with their signs, and the numerator and the denominator of a short argument. -/
structure BarnesPtArg (A : BarnesPt) (xv : ℝ) : Prop where
  encl : ∀ V, 64 ≤ V → AEncl (A.X V) xv ((1 / 2 : ℝ) ^ V)
  shift_gt : ∀ n : ℕ, (n : ℝ) + 1 < xv + A.shift n
  shift_le : ∃ C : ℝ, ∀ n : ℕ, (A.shift n : ℝ) ≤ n + C
  frac : ∀ (V : ℕ) [NeZero V], (1 / 2 : ℝ) ^ V ≤ 1 / 8 → ∀ k : ℕ, xv + k ≠ 0 →
    ∃ (σ : Bool) (f : AzBigExpFloat), A.frac V k = some (σ, f) ∧
      LLow f |xv + k| (10 * (1 / 2 : ℝ) ^ V) ∧
      (if σ then (-1 : ℝ) else 1) * (xv + k) = |xv + k|
  num : ∀ (w : ℕ) (a : AzInt) (D : AzNat), A.num w = some (a, D) → 0 < D.toNat ∧ xv = (a.toInt : ℝ) / D.toNat

/-- **What the bracket asks of a reflection** of `xv = u − m`. -/
structure BarnesReflArg (r : BarnesRefl) (xv : ℝ) : Prop where
  out : ∃ u : ℝ, 0 < u ∧ u < 1 ∧ xv = u - r.m.toNat ∧ BarnesPtArg r.p₁ (2 - xv) ∧ BarnesPtArg r.p₂ u ∧ BarnesPtArg r.p₃ (2 - u) ∧
    ∀ W, 64 ≤ W → ∀ S, r.sin W = some S → IsEnclPos S (Real.sin (Real.pi * u))

/-- **What the bracket asks of its argument**: a point, and reflections, at small levels only. -/
structure BarnesArg (A : BarnesIn) (xv : ℝ) : Prop where
  pt : BarnesPtArg A.toBarnesPt xv
  refl : ∀ w r, A.refl w = some r → BarnesReflArg r xv
  refl_none : ∃ W, ∀ w, W ≤ w → A.refl w = none

theorem barnesShift_le (x : AzBigExpFloat) (n : ℕ) :
    (barnesShift x n : ℝ) ≤ n + (2 + |((truncToAzInt x).toInt : ℝ)|) := by
  have h := azIntPos_cast ((AzNat.ofNat (n + 2)).toAzInt - truncToAzInt x)
  rw [AzInt.toInt_sub, AzNat.toInt_toAzInt, AzNat.toNat_ofNat] at h
  have h2 : (barnesShift x n : ℤ) ≤ (n : ℤ) + 2 + |(truncToAzInt x).toInt| := by
    unfold barnesShift
    rw [h]
    have := neg_abs_le (truncToAzInt x).toInt
    have h0 := abs_nonneg (truncToAzInt x).toInt
    push_cast
    omega
  have h3 : ((barnesShift x n : ℤ) : ℝ) ≤ (((n : ℤ) + 2 + |(truncToAzInt x).toInt| : ℤ) : ℝ) :=
    by exact_mod_cast h2
  push_cast at h3
  linarith

/-- The value of a rational by its numerator and denominator. -/
theorem coe_toRat_eq_mkNorm (q : AzRat) : 0 < q.den.toNat ∧ ((AzRat.toRat q : ℚ) : ℝ) = ((AzInt.mkNorm q.sign q.num).toInt : ℝ) / q.den.toNat :=
  ⟨AzRat.den_toNat_pos q, coe_toRat_eq_mkNorm_div q⟩

/-- **A float is a point of the bracket.** -/
theorem barnesPtArg_float {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal)) :
    BarnesPtArg (barnesPt x) xv where
  encl := fun V _ => ⟨xv, xv, hx, hx, le_rfl, le_rfl, by simp⟩
  shift_gt := barnesShift_spec hx
  shift_le := ⟨_, barnesShift_le x⟩
  frac := fun V _ hu k hk => by
    obtain ⟨σ, f, h1, h2, h3⟩ := barnesFrac_spec hu hx hk
    exact ⟨σ, f, h1, h2.mono (by have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V := by positivity
                                 linarith), h3⟩
  num := fun w a D h => by
    change barnesNum x w = some (a, D) at h
    unfold barnesNum at h
    split_ifs at h
    split at h
    · next q hq =>
      split_ifs at h
      rw [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hv := toVal_of_toAzRat? x q hq
      rw [hx, Option.some.injEq, EReal.coe_eq_coe_iff] at hv
      rw [hv]; exact coe_toRat_eq_mkNorm q
    · exact absurd h (by simp)

/-- `⌈−x⌉` of a negative number that is not an integer, from its truncation. -/
theorem exists_reflect_of_trunc {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal)) (hneg : xv < 0) (hni : ¬ ∃ k : ℤ, xv = k) :
    0 < xv + ((truncToAzInt x).abs + 1).toNat ∧ xv + ((truncToAzInt x).abs + 1).toNat < 1 := by
  obtain ⟨h1, h2⟩ := truncToAzInt_spec hx
  have ha : (((truncToAzInt x).abs.toNat : ℕ) : ℝ) = |((truncToAzInt x).toInt : ℝ)| := by
    have := AzInt.abs_toNat_eq (truncToAzInt x)
    rw [← Int.cast_abs, ← this]; norm_cast
  rw [AzNat.toNat_add, AzNat.toNat_one]
  push_cast
  rw [ha]
  set z := (truncToAzInt x).toInt
  have h3 := abs_lt.mp h1
  rw [abs_of_neg hneg] at h2
  have hz : z ≤ 0 := by
    have : (z : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [h3.2]
    have : z < 1 := by exact_mod_cast this
    omega
  have hzr : (z : ℝ) ≤ 0 := by exact_mod_cast hz
  rw [abs_of_nonpos hzr] at h2 ⊢
  have hne : xv ≠ z := fun h => hni ⟨z, h⟩
  have hlt : xv < z := lt_of_le_of_ne (by linarith) hne
  constructor <;> linarith [h3.1, h3.2]

/-- **A float is an argument of the bracket.** -/
theorem barnesArg_float {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal)) :
    BarnesArg (barnesIn x) xv where
  pt := barnesPtArg_float hx
  refl := fun w r h => by
    change barnesReflect x w = some r at h
    unfold barnesReflect at h
    split_ifs at h with h1
    rw [Bool.and_eq_true, Bool.not_eq_true', lt_eq_true_iff hx toVal_zero'] at h1
    obtain ⟨hneg, hint⟩ := h1
    have hni : ¬ ∃ k : ℤ, xv = k := fun h => by rw [(isInteger_iff_of_toVal hx).mpr h] at hint; exact absurd hint (by simp)
    obtain ⟨u0, u1⟩ := exists_reflect_of_trunc hx hneg hni
    dsimp only at h
    split_ifs at h
    rw [Option.some.injEq] at h
    subst h
    obtain ⟨m, hm⟩ : ∃ m, m = (truncToAzInt x).abs + 1 := ⟨_, rfl⟩
    rw [← hm] at u0 u1 ⊢
    have h2v : (ofAzNat (AzNat.ofNat 2)).toVal = some ((2 : ℝ) : EReal) := by simpa using toVal_ofAzNat_ofNat 2
    have hu : (exactAdd x (ofAzNat m)).toVal = some ((xv + m.toNat : ℝ) : EReal) := by
      have h3 := toVal_ofAzNat m
      rw [toVal_exactAdd (isFinite_of_toVal_coe hx) (isFinite_of_toVal_coe h3), fval_of_toVal_coe hx, fval_of_toVal_coe h3]
    have hsub {y : AzBigExpFloat} {yv : ℝ} (hy : y.toVal = some (yv : EReal)) :
        (exactSub (ofAzNat (AzNat.ofNat 2)) y).toVal = some ((2 - yv : ℝ) : EReal) := by
      rw [toVal_exactSub (isFinite_of_toVal_coe h2v) (isFinite_of_toVal_coe hy), fval_of_toVal_coe h2v, fval_of_toVal_coe hy]
    refine ⟨xv + m.toNat, u0, u1, by ring, barnesPtArg_float (hsub hx), barnesPtArg_float hu, barnesPtArg_float (hsub hu), fun W hW S hS => ?_⟩
    obtain ⟨⟨neg, S'⟩, hS1, rfl⟩ := Option.map_eq_some_iff.mp hS
    have h4 := gammaSinEnclFast_spec hx hW hW hS1
    have h5 : 0 < (if neg then (-1 : ℝ) else 1) * Real.sin (Real.pi * xv) := by
      obtain ⟨l, -, -, -, a0, a1, -⟩ := h4; linarith
    rw [sign_mul_eq_abs h5] at h4
    have h6 : |Real.sin (Real.pi * xv)| = Real.sin (Real.pi * (xv + m.toNat)) := by
      have hp : 0 < Real.sin (Real.pi * (xv + m.toNat)) := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos u0) (by nlinarith [Real.pi_pos])
      rw [show Real.pi * xv = Real.pi * (xv + m.toNat) - m.toNat * Real.pi by ring, Real.sin_sub_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hp]
    rw [h6] at h4
    exact h4
  refl_none := ⟨((truncToAzInt x).abs + 1).toNat, fun w hw => by
    change barnesReflect x w = none
    unfold barnesReflect
    split_ifs with h1
    · dsimp only
      refine ite_eq_right fun h2 => ?_
      have h3 := (AzNat.compare_eq_lt_iff _ _).mp h2
      rw [AzNat.toNat_ofNat] at h3; omega
    · rfl⟩

/-! ### The parameters -/

theorem bgTerms_facts (A : BarnesPt) (w : ℕ) : 3 ≤ bgTerms A w ∧ bgTerms A w ≤ w + 3 ∧ hyperTerms w ≤ bgTerms A w ∧ w ≤ 18 * bgTerms A w ∧
    8 * bgTerms A w ≤ bgArg A w ∧ bgArg A w ≤ 8 * w + 24 := by
  have h1 := hyperTerms_le w
  have h2 := (hyperArg_bounds w).1
  unfold bgTerms bgArg
  split_ifs
  · refine ⟨?_, ?_, le_rfl, ?_, le_max_left _ _, max_le ?_ (by omega)⟩ <;> unfold hyperTerms <;> split_ifs <;> omega
  · unfold glaisherArg glaisherTerms at *
    omega

/-- `(N + 1)² u ≤ 2^(−64)`. -/
theorem bgN_sq_le (A : BarnesPt) (w : ℕ) : ((bgN A w : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ bgV A w ≤ 1 / 2 ^ 64 := by
  obtain ⟨L, hL⟩ : ∃ L, L = (bgN A w + bgArg A w + 3).log2 + 1 := ⟨_, rfl⟩
  have h0 : bgN A w + 1 ≤ 2 ^ L := by
    have := Nat.lt_log2_self (n := bgN A w + bgArg A w + 3)
    rw [hL]; omega
  have h1 : ((bgN A w : ℝ) + 1) ^ 2 ≤ ((2 : ℝ) ^ L) ^ 2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast h0) 2
  have hV : 3 * L + 64 ≤ bgV A w := by
    unfold bgV bgE
    have := le_max_right A.eb ((bgN A w + bgArg A w + 3).log2 + 1)
    rw [hL]; omega
  have h2 : (1 / 2 : ℝ) ^ bgV A w ≤ (1 / 2 : ℝ) ^ (2 * L) * (1 / 2 : ℝ) ^ 64 := by
    rw [← pow_add]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h3 : ((2 : ℝ) ^ L) ^ 2 * (1 / 2 : ℝ) ^ (2 * L) = 1 := by rw [← pow_mul, mul_comm L 2, ← mul_pow]; norm_num
  calc _ ≤ ((2 : ℝ) ^ L) ^ 2 * ((1 / 2 : ℝ) ^ (2 * L) * (1 / 2 : ℝ) ^ 64) := mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (((2 : ℝ) ^ L) ^ 2 * (1 / 2 : ℝ) ^ (2 * L)) * (1 / 2 : ℝ) ^ 64 := by ring
    _ = _ := by rw [h3, one_mul, one_div_pow]

/-! ### The product of a short argument -/

theorem barnesNumList_spec (D : AzInt) (a : ℤ) : ∀ (k : ℕ) (t : AzInt) (l : List AzNat) (g : ℕ → ℕ), (k ≠ 0 → t.toInt = a + (k - 1) * D.toInt) →
    g 0 = 1 → (∀ i < k, g (i + 1) = (a + i * D.toInt).natAbs ∧ 0 < g (i + 1)) → NatEntries l (fun i => g (k + 1 + i)) →
    (barnesNumList D k t l).length = k + 1 + l.length ∧ NatEntries (barnesNumList D k t l) g
  | 0, t, l, g, _, h0, _, hl => by
    rw [barnesNumList]
    refine ⟨by rw [List.length_cons]; ring, ⟨by rw [AzNat.toNat_one, h0], by omega⟩, ?_⟩
    have e : (fun i => g (i + 1)) = fun i => g (0 + 1 + i) := funext fun i => congrArg g (by ring)
    rw [e]; exact hl
  | k + 1, t, l, g, ht, h0, hg, hl => by
    have ht' := ht (by omega)
    push_cast at ht'
    obtain ⟨g1, g2⟩ := hg k (by omega)
    obtain ⟨h1, h2⟩ := barnesNumList_spec D a k (t - D) (t.abs :: l) g
      (fun _ => by rw [AzInt.toInt_sub, ht']; ring) h0 (fun i hi => hg i (by omega))
      ⟨⟨by show t.abs.toNat = g (k + 1 + 0); rw [add_zero, g1, ← AzInt.toNat_abs, ht']; congr 1; ring, by show 0 < g (k + 1 + 0); exact g2⟩, by
        have e : (fun i => g (k + 1 + (i + 1))) = fun i => g (k + 1 + 1 + i) := funext fun i => congrArg g (by ring)
        show NatEntries l fun i => g (k + 1 + (i + 1))
        rw [e]; exact hl⟩
    exact ⟨by rw [barnesNumList, h1, List.length_cons]; ring, h2⟩

theorem NatEntries.replicate_one : ∀ (n : ℕ) (g : ℕ → ℕ), (∀ i, g i = 1) → NatEntries (List.replicate n (1 : AzNat)) g
  | 0, _, _ => trivial
  | n + 1, g, h => ⟨⟨by rw [AzNat.toNat_one, h], by rw [h]; exact one_pos⟩, NatEntries.replicate_one n _ fun i => h _⟩

theorem prod_pow_succ_eq (c : ℝ) (N : ℕ) : ∏ j ∈ range N, c ^ (j + 1) = c ^ (N * (N + 1) / 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prod_range_succ, ih, ← pow_add]
    congr 1
    rw [show (N + 1) * (N + 1 + 1) = N * (N + 1) + 2 * (N + 1) by ring, Nat.add_mul_div_left _ _ (by norm_num)]

theorem LEncl.powBin' {w : ℕ} [NeZero w] (hu : (1 / 2 : ℝ) ^ w ≤ 1 / 8) {a : Encl} {x lam : ℝ} (ha : LEncl a x lam) (n : ℕ) :
    LEncl (Encl.powBin w a n) (x ^ n) (n * lam + 18 * n * (1 / 2 : ℝ) ^ w) := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · have e : Encl.powBin w a 0 = Encl.exact one := by unfold Encl.powBin; rw [Encl.powBinAux, ite_eq_left rfl]
    rw [e, pow_zero]
    exact (LEncl.exact toVal_one' one_pos).mono (by simp)
  · exact LEncl.powBin hu ha h

/-- **The product for `x = a/D`.** -/
theorem barnesProdNum_lencl {V : ℕ} [NeZero V] (hu : (1 / 2 : ℝ) ^ V ≤ 1 / 8) {a : AzInt} {D : AzNat} (hD : 0 < D.toNat) {xv : ℝ}
    (hx : xv = (a.toInt : ℝ) / D.toNat) (hnz : ∀ m : ℕ, xv ≠ -m) (N : ℕ) (hN : ((N : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ V ≤ 1 / 2 ^ 64) :
    LEncl (barnesProdNum V a D N) (∏ j ∈ range N, |xv + j| ^ (j + 1)) (80 * ((N : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ V) := by
  have hDr : (0 : ℝ) < D.toNat := by exact_mod_cast hD
  obtain ⟨u, hud⟩ : ∃ u : ℝ, u = (1 / 2 : ℝ) ^ V := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hud]; positivity
  obtain ⟨d, hd⟩ : ∃ d, d = N.log2 + 1 := ⟨_, rfl⟩
  have hdN : N + 1 ≤ 2 ^ d := by rw [hd]; exact Nat.lt_log2_self
  have hd2 : 2 ^ d ≤ 2 * (N + 1) := by
    rw [hd, pow_succ]
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp
    · have := Nat.log2_self_le (n := N) (by omega); omega
  have hnum (j : ℕ) : xv + j = ((a.toInt + j * (D.toNat : ℤ) : ℤ) : ℝ) / D.toNat := by rw [hx]; push_cast; field_simp
  have hne (j : ℕ) : a.toInt + j * (D.toNat : ℤ) ≠ 0 := fun h => hnz j (by have := hnum j; rw [h] at this; push_cast at this; rw [zero_div] at this; linarith)
  -- the list
  set g : ℕ → ℕ := fun i => if i = 0 then 1 else if i ≤ N then (a.toInt + ((i - 1 : ℕ) : ℤ) * (D.toNat : ℤ)).natAbs else 1 with hg
  obtain ⟨hlen, hent⟩ := barnesNumList_spec D.toAzInt a.toInt N (a + (AzNat.ofNat (N - 1)).toAzInt * D.toAzInt) (List.replicate (2 ^ d - (N + 1)) 1) g
    (fun h => by
      rw [AzInt.toInt_add, AzInt.toInt_mul, AzNat.toInt_toAzInt, AzNat.toInt_toAzInt, AzNat.toNat_ofNat, Nat.cast_sub (by omega)]; push_cast; ring)
    (by simp [hg]) (fun i hi => by
      have e : g (i + 1) = (a.toInt + (i : ℤ) * (D.toNat : ℤ)).natAbs := by
        simp only [hg]; rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel]
      rw [e, AzNat.toInt_toAzInt]
      exact ⟨rfl, Int.natAbs_pos.mpr (hne i)⟩)
    (NatEntries.replicate_one _ _ fun i => by simp only [hg]; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
  rw [List.length_replicate, Nat.add_sub_cancel' hdN] at hlen
  have hval : ∏ i ∈ range (2 ^ d), (g i : ℝ) ^ i = (∏ j ∈ range N, |xv + j| ^ (j + 1)) * (D.toNat : ℝ) ^ (N * (N + 1) / 2) := by
    rw [← prod_subset (range_subset_range.mpr hdN) fun i _ hi => by
      rw [mem_range, not_lt] at hi
      simp only [hg]; rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.cast_one, one_pow], prod_range_succ', pow_zero, mul_one, ← prod_pow_succ_eq, ← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [← mul_pow]
    congr 1
    simp only [hg]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel, hnum, abs_div, abs_of_pos hDr, div_mul_cancel₀ _ hDr.ne', Nat.cast_natAbs, Int.cast_abs]
  have h4 : (4 : ℝ) ^ d ≤ 4 * ((N : ℝ) + 1) ^ 2 := by
    have h1 : ((2 : ℝ) ^ d) ≤ 2 * ((N : ℝ) + 1) := by exact_mod_cast hd2
    have h2 : (4 : ℝ) ^ d = (2 ^ d) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h2]
    calc ((2 : ℝ) ^ d) ^ 2 ≤ (2 * ((N : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = _ := by ring
  have h4' : (6 : ℝ) * 2 ^ d * 2 ^ d = 6 * 4 ^ d := by rw [mul_assoc, ← mul_pow]; norm_num
  have hlo := hyperTreeNat_llow hu d (V / (max a.abs.size (D.size + d))).log2 _ g hlen hent
  rw [hval] at hlo
  rw [← hud] at hN
  have h4u : (4 : ℝ) ^ d * u ≤ 4 * (((N : ℝ) + 1) ^ 2 * u) := by
    have := mul_le_mul_of_nonneg_right h4 hu0.le
    linarith only [this]
  have hP := hlo.toEncl (V := V) (K := 6 * 2 ^ d * 2 ^ d) (le_of_eq (by push_cast; rw [h4'])) (by
    push_cast
    rw [h4', ← hud]
    have : (1 : ℝ) / 2 ^ 64 ≤ 1 / 48 := by norm_num
    linarith only [h4u, hN, this])
  have hDp := (LEncl.exact (toVal_ofAzNat D) hDr).powBin' hu (N * (N + 1) / 2)
  have hq := hP.div hu hDp
  rw [mul_div_cancel_right₀ _ (pow_pos hDr _).ne'] at hq
  unfold barnesProdNum
  dsimp only
  rw [← hd]
  refine hq.mono ?_
  rw [← hud]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [h4']
  have hT : (((N * (N + 1) / 2 : ℕ)) : ℝ) ≤ ((N : ℝ) + 1) ^ 2 / 2 := by
    refine Nat.cast_div_le.trans ?_
    push_cast
    have := Nat.cast_nonneg (α := ℝ) N
    nlinarith
  have hT2 := mul_le_mul_of_nonneg_right hT hu0.le
  have h1 : u ≤ ((N : ℝ) + 1) ^ 2 * u := le_mul_of_one_le_left hu0.le (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]))
  linarith only [h4u, hT2, h1, hu0]

/-- **The sign for `x = a/D`.** -/
theorem barnesNumNeg_spec {a : AzInt} {D : AzNat} (hD : 0 < D.toNat) {xv : ℝ} (hx : xv = (a.toInt : ℝ) / D.toNat) (hnz : ∀ m : ℕ, xv ≠ -m) :
    0 < (if barnesNumNeg a D then (-1 : ℝ) else 1) * barnesGR xv := by
  have hDr : (0 : ℝ) < D.toNat := by exact_mod_cast hD
  unfold barnesNumNeg
  by_cases hs : a.sign = true
  · simp only [hs, ↓reduceIte, Bool.false_eq_true, one_mul]
    have h0 : 0 ≤ a.toInt := (AzInt.sign_eq_true_iff a).mp hs
    have h1 : (0 : ℝ) ≤ xv := by rw [hx]; exact div_nonneg (by exact_mod_cast h0) hDr.le
    exact barnesGR_pos (lt_of_le_of_ne h1 fun h => hnz 0 (by rw [← h]; simp))
  · have h0 : a.toInt < 0 := not_le.mp ((AzInt.sign_eq_true_iff a).not.mp hs)
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨m, hm⟩ : ∃ m, m = ((a.abs + D - 1) / D).toNat := ⟨_, rfl⟩
    rw [← hm]
    have habs : (a.abs.toNat : ℤ) = -a.toInt := by rw [AzInt.abs_toNat_eq, abs_of_neg h0]
    rw [AzNat.toNat_div, AzNat.toNat_sub, AzNat.toNat_add, AzNat.toNat_one] at hm
    have h1 := Nat.div_add_mod (a.abs.toNat + D.toNat - 1) D.toNat
    have h2 := Nat.mod_lt (a.abs.toNat + D.toNat - 1) hD
    rw [← hm] at h1
    have hlt : (a.abs.toNat : ℤ) ≤ D.toNat * m ∧ (D.toNat * m : ℤ) < a.abs.toNat + D.toNat := by
      have h3 : a.abs.toNat ≤ D.toNat * m ∧ D.toNat * m < a.abs.toNat + D.toNat := by omega
      exact_mod_cast h3
    rw [habs] at hlt
    have hu0 : 0 ≤ xv + m := by
      rw [hx, div_add' _ _ _ hDr.ne']
      refine div_nonneg ?_ hDr.le
      have : (0 : ℤ) ≤ a.toInt + m * D.toNat := by linarith [hlt.1]
      exact_mod_cast this
    have hu1 : xv + m < 1 := by
      rw [hx, div_add' _ _ _ hDr.ne', div_lt_one hDr]
      have : a.toInt + m * D.toNat < (D.toNat : ℤ) := by linarith [hlt.2]
      exact_mod_cast this
    have h := barnesGR_sign (u := xv + m) (lt_of_le_of_ne hu0 fun h => hnz m (by linarith)) m (Or.inr hu1)
    rw [add_sub_cancel_right] at h
    exact h

/-- **The product**: an answer, its relative width, and the sign of `G(x)`. -/
theorem barnesProd_spec {A : BarnesPt} {xv : ℝ} (hA : BarnesPtArg A xv) (hnz : ∀ m : ℕ, xv ≠ -m) (w : ℕ) {V : ℕ} [NeZero V] (hu : (1 / 2 : ℝ) ^ V ≤ 1 / 8)
    {N : ℕ} (hN0 : 0 < xv + N) (hN : ((N : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ V ≤ 1 / 2 ^ 64) :
    ∃ (neg : Bool) (P : Encl), barnesProd A w V N = some (neg, P) ∧ LEncl P (∏ j ∈ range N, |xv + j| ^ (j + 1)) (80 * ((N : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ V) ∧
      0 < (if neg then (-1 : ℝ) else 1) * barnesGR xv := by
  have hu0 : (0 : ℝ) < (1 / 2 : ℝ) ^ V := by positivity
  have hNr := Nat.cast_nonneg (α := ℝ) N
  unfold barnesProd
  split
  · next a D h =>
    obtain ⟨hD, hx⟩ := hA.num w a D h
    exact ⟨_, _, rfl, barnesProdNum_lencl hu hD hx hnz N hN, barnesNumNeg_spec hD hx hnz⟩
  · have h1 : 16 * (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ V ≤ 1 / 2 := by
      have h2 : (N : ℝ) ^ 2 ≤ ((N : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hNr (by linarith) 2
      have h3 := mul_le_mul_of_nonneg_right h2 hu0.le
      have : (1 : ℝ) / 2 ^ 64 ≤ 1 / 32 := by norm_num
      linarith
    obtain ⟨neg, wlo, hp, hL, hs⟩ := barnesProdLo_lencl hu (hA.frac V hu) hnz N h1
    refine ⟨neg, _, by rw [hp]; rfl, hL.mono (mul_le_mul_of_nonneg_right (by nlinarith) hu0.le), ?_⟩
    have hP0 : 0 < ∏ j ∈ range N, |xv + j| ^ (j + 1) := hL.pos
    have hG := barnesGR_eq_shift hnz N
    have hGY : 0 < barnesGR (xv + N) := barnesGR_pos hN0
    have hΓ : 0 < Real.Gamma (xv + N) := Real.Gamma_pos_of_pos hN0
    have e : (if neg = true then (-1 : ℝ) else 1) * barnesGR xv = barnesGR (xv + N) * (∏ j ∈ range N, |xv + j| ^ (j + 1)) / Real.Gamma (xv + N) ^ N := by
      rw [hG, ← hs]; ring
    rw [e]; positivity

/-! ### The series -/

/-- `q_k = a_k / y^(2k−1)`. -/
noncomputable def stirlingQ (y : ℝ) (k : ℕ) : ℝ := stirlingCoeffT k / y ^ (2 * k - 1)

theorem stirlingQ_pos {y : ℝ} (hy : 0 < y) {k : ℕ} (hk : 1 ≤ k) : 0 < stirlingQ y k := div_pos (stirlingCoeffT_pos hk) (pow_pos hy _)

theorem stirlingMu_alt {y : ℝ} (hy : 0 < y) {k : ℕ} (hk : 1 ≤ k) :
    ∃ r : ℝ, DLMF.stirlingMu y = altPartial (stirlingQ y) k + r ∧ 0 ≤ (-1) ^ (k + 1) * r ∧ |r| ≤ stirlingQ y k := by
  obtain ⟨r, h1, h2, h3⟩ := stirlingMu_eq_sum_add hk hy
  refine ⟨r, ?_, h2, h3⟩
  rw [h1]; congr 1
  exact sum_congr rfl fun i _ => by rw [stirlingTermT, stirlingQ, mul_div_assoc]

/-- `q_{k+1}/(2k) = τ_k(y)/y`. -/
theorem stirlingQ_succ {y : ℝ} (hy : 0 < y) {k : ℕ} (hk : 1 ≤ k) : stirlingQ y (k + 1) / ((2 * k : ℕ) : ℝ) = barnesTau y k / y := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold stirlingQ barnesTau
  rw [psiCoeffT_eq (by omega : 1 ≤ k + 1), show 2 * (k + 1) - 1 = 2 * k + 1 by omega, pow_succ]
  push_cast
  field_simp
  ring

/-- The sum `ν(y)`. -/
noncomputable def barnesNu (y : ℝ) : ℝ := (-(glaisherR y).re - glaisherC) / y

theorem barnesNu_alt {y : ℝ} (hy : 0 < y) {k : ℕ} (hk : 1 ≤ k) :
    ∃ r : ℝ, barnesNu y = altPartial (fun k => barnesTau y k / y) k + r ∧ 0 ≤ (-1) ^ (k + 1) * r ∧ |r| ≤ barnesTau y k / y := by
  obtain ⟨r, h1, h2, h3⟩ := barnesMu_alt hy hk
  refine ⟨r / y, ?_, ?_, ?_⟩
  · rw [barnesNu, h1, add_div]; congr 1
    unfold altPartial
    rw [sum_div]; exact sum_congr rfl fun i _ => by ring
  · rw [← mul_div_assoc]; exact div_nonneg h2 hy.le
  · rw [abs_div, abs_of_pos hy]; exact div_le_div_of_nonneg_right h3 hy.le

theorem barnesQList_length (V : ℕ) (T : Array AzNat) (inv2 : Encl) : ∀ (f W k : ℕ) (p : Encl), (barnesQList V T inv2 f W k p).length = f
  | 0, _, _, _ => rfl
  | f + 1, W, k, p => by rw [barnesQList, List.length_cons, barnesQList_length]

theorem barnesQList_isEncl {V : ℕ} {M : ℕ} {inv2 : Encl} {y : ℝ} (hy : 0 < y) (hi : IsEnclPos inv2 (1 / y ^ 2)) (z : Encl) :
    ∀ (f W k : ℕ) (p : Encl), 2 ≤ W → 1 ≤ k → k + f ≤ M + 1 → IsEnclPos p (1 / y ^ (2 * k - 1)) → ∀ i < f,
      IsEncl0 ((barnesQList V (AzNat.tangentNumbers M) inv2 f W k p).getD i z) (stirlingQ y (k + i))
  | 0, _, _, _, _, _, _, _, i, hif => absurd hif (Nat.not_lt_zero i)
  | f + 1, W, k, p, hW, hk, hkf, hp, 0, _ => by
    have : NeZero W := ⟨by omega⟩
    rw [barnesQList, List.getD_cons_zero, add_zero]
    exact stirlingTermEncl_spec hk (by omega) hp
  | f + 1, W, k, p, hW, hk, hkf, hp, i + 1, hif => by
    rw [barnesQList, List.getD_cons_succ, show k + (i + 1) = k + 1 + i by ring]
    refine barnesQList_isEncl hy hi z f _ (k + 1) _ (two_le_seriesPrec _ _) (by omega) (by omega) ?_ i (by omega)
    have h := hp.mul_seriesPrec (V := V) (s := (stirlingTermEncl W (AzNat.tangentNumbers M) k p).2) hi
    rwa [show 1 / y ^ (2 * k - 1) * (1 / y ^ 2) = 1 / y ^ (2 * (k + 1) - 1) by
      rw [show 2 * (k + 1) - 1 = 2 * k - 1 + 2 by omega, pow_add]; field_simp] at h

theorem altPartial_one (t : ℕ → ℝ) : altPartial t 1 = 0 := by simp [altPartial]

theorem isEncl_zero : IsEncl (Encl.exact zero) 0 := ⟨0, 0, toVal_zero', toVal_zero', le_rfl, le_rfl⟩

/-- **The two sums.** -/
theorem barnesSums_isEncl {V : ℕ} [NeZero V] (hV : 2 ≤ V) (w : ℕ) {j M : ℕ} (hj : 1 ≤ j) (hM : j ≤ M) {inv inv2 : Encl} {y : ℝ} (hy : 0 < y)
    (h1 : IsEnclPos inv (1 / y)) (h2 : IsEnclPos inv2 (1 / y ^ 2)) :
    IsEncl (barnesMuSum V w j (barnesQList V (AzNat.tangentNumbers (M + 1)) inv2 (j + 1) (V + 8) 1 inv).toArray) (DLMF.stirlingMu y) ∧
    IsEncl (barnesNuSum V w j (barnesQList V (AzNat.tangentNumbers (M + 1)) inv2 (j + 1) (V + 8) 1 inv).toArray) (barnesNu y) := by
  have hQ := barnesQList_isEncl (V := V) (M := M + 1) hy h2 (Encl.exact zero) (j + 1) (V + 8) 1 inv (by omega) le_rfl (by omega) (by simpa using h1)
  constructor
  · unfold barnesMuSum
    refine altTableLoop_isEncl _ (M := j + 1) (t := stirlingQ y) (fun k hk hkM => ?_) (fun k hk => stirlingMu_alt hy hk)
      j 1 _ le_rfl (by omega) (by rw [altPartial_one]; exact isEncl_zero)
    have := hQ (k - 1) (by omega)
    rw [Nat.add_sub_cancel' hk] at this
    simpa using this
  · unfold barnesNuSum
    refine altTableLoop_isEncl _ (M := j) (t := fun k => barnesTau y k / y) (fun k hk hkM => ?_)
      (fun k hk => barnesNu_alt hy hk) (j - 1) 1 _ le_rfl (by omega) (by rw [altPartial_one]; exact isEncl_zero)
    have h3 := hQ k (by omega)
    rw [add_comm 1 k] at h3
    have h4 := h3.div (w := V) (enclosesPos_nat (n := 2 * k) (by omega))
    rw [stirlingQ_succ hy hk] at h4
    simpa using h4

/-! ### The logarithm -/

/-- An enclosure narrower than the number is positive. -/
theorem AEncl.toPos {a : Encl} {v ε : ℝ} (h : AEncl a v ε) (hε : ε < v) : IsEnclPos a v := by
  obtain ⟨l, u, hl, hu, h1, h2, h3⟩ := h
  exact ⟨l, u, hl, hu, by linarith, h1, h2⟩

theorem one_le_gamma_of_two_le {Y : ℝ} (hY : 2 ≤ Y) : 1 ≤ Real.Gamma Y := by
  rcases hY.eq_or_lt with rfl | h
  · rw [Real.Gamma_two]
  · have := Real.Gamma_strictMonoOn_Ici (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hY) h
    rw [Real.Gamma_two] at this
    exact this.le

theorem IsEncl.mulC {V : ℕ} [NeZero V] {a b : Encl} {x y : ℝ} (ha : IsEncl a x) (hb : IsEncl b y) (hy : 0 ≤ y) : IsEncl (Encl.mulC V a b) (x * y) :=
  ha.mulPos (hb.clamp0 hy)

theorem bgV_ge (A : BarnesPt) (w : ℕ) : w + 64 ≤ bgV A w := by unfold bgV; omega

theorem bgTerms_le (A : BarnesPt) (w : ℕ) : bgTerms A w + 1 ≤ bgV A w := by
  unfold bgTerms bgV hyperTerms glaisherTerms
  split_ifs <;> omega

theorem bgY_gt {A : BarnesPt} {xv : ℝ} (hA : BarnesPtArg A xv) (w : ℕ) : 8 * (bgTerms A w : ℝ) + 1 < xv + bgN A w := by
  have h1 := hA.shift_gt (bgArg A w)
  have h2 : ((8 * bgTerms A w : ℕ) : ℝ) ≤ bgArg A w := by exact_mod_cast (bgTerms_facts A w).2.2.2.2.1
  unfold bgN
  push_cast at h2
  linarith

/-- The value of `barnesPtLn`. -/
theorem barnesPtLn_value {xv : ℝ} (hnz : ∀ m : ℕ, xv ≠ -m) {N : ℕ} (hy0 : 0 < xv + N - 1) {Hv : ℝ} (hH : 0 < Hv) :
    Real.log |barnesGR xv| + glaisherC - Real.log Hv =
      ((xv + N - 1) * (xv + N - 1) / 2 - 1 / ((12 : ℕ) : ℝ) - (xv + N - 1 + 1 / ((2 : ℕ) : ℝ)) * N) * Real.log (xv + N - 1) +
        (xv - 1) * (Real.log (((2 : ℕ) : ℝ) * Real.pi) / 2 + DLMF.stirlingMu (xv + N - 1)) +
        ((xv + N - 1) * N - ((xv + N - 1) * (xv + N - 1) - (xv + N - 1) * (xv + N - 1) / 2 / 2)) - barnesNu (xv + N - 1) * (xv + N - 1) +
        Real.log ((∏ j ∈ range N, |xv + j| ^ (j + 1)) / Hv) := by
  have hP0 : 0 < ∏ j ∈ range N, |xv + j| ^ (j + 1) := prod_pos fun j _ => pow_pos (abs_pos.mpr fun h => hnz j (by linarith)) _
  rw [log_barnesGR_shift hnz rfl hy0, Real.log_div hP0.ne' hH.ne', barnesNu, div_mul_cancel₀ _ hy0.ne']
  push_cast
  ring

/-- **The combined expansion encloses**, at every level. -/
theorem barnesPtLn_isEncl {A : BarnesPt} {xv : ℝ} (hA : BarnesPtArg A xv) (hnz : ∀ m : ℕ, xv ≠ -m) (w : ℕ) {M : ℕ} (hM : bgTerms A w ≤ M)
    {P H : Encl} {Hv : ℝ} (hP : IsEnclPos P (∏ j ∈ range (bgN A w), |xv + j| ^ (j + 1))) (hH : IsEnclPos H Hv) :
    IsEncl (barnesPtLn A w (AzNat.tangentNumbers (M + 1)) P H) (Real.log |barnesGR xv| + glaisherC - Real.log Hv) := by
  have hY := bgY_gt hA w
  have hVw := bgV_ge A w
  have hj3 := (bgTerms_facts A w).1
  have hj3r : (3 : ℝ) ≤ bgTerms A w := by exact_mod_cast hj3
  have hHv : 0 < Hv := by obtain ⟨l, -, -, -, h0, h1, -⟩ := hH; linarith
  rw [barnesPtLn_value hnz (N := bgN A w) (by linarith) hHv]
  unfold barnesPtLn
  dsimp only
  obtain ⟨N, hN⟩ : ∃ N, N = bgN A w := ⟨_, rfl⟩
  obtain ⟨V, hVd⟩ : ∃ V, V = bgV A w := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = bgTerms A w := ⟨_, rfl⟩
  rw [← hN] at hY hP ⊢
  rw [← hVd] at hVw ⊢
  rw [← hj] at hY hM hj3 hj3r ⊢
  have hV64 : 64 ≤ V := by omega
  have hV2 : 2 ≤ V := by omega
  have : NeZero V := ⟨by omega⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (1 / 2 : ℝ) ^ V := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hu64 : u ≤ 1 / 64 := by
    rw [hu]
    calc (1 / 2 : ℝ) ^ V ≤ (1 / 2 : ℝ) ^ 6 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 64 := by norm_num
  obtain ⟨Yv, hYv⟩ : ∃ Yv : ℝ, Yv = xv + N := ⟨_, rfl⟩
  have hXA := hA.encl V hV64
  rw [← hu] at hXA
  have hYA := hXA.add (w := V) (AEncl.natEncl N) (B := Yv + 1) (by rw [← hYv, abs_of_pos (by linarith)]; linarith)
  rw [← hYv, ← hu] at hYA
  have hYu : Yv * u ≤ Yv / 64 := by
    have := mul_le_mul_of_nonneg_left hu64 (by linarith : (0 : ℝ) ≤ Yv); linarith
  have hyA := hYA.sub (w := V) (AEncl.exact toVal_one') (B := 2 * Yv) (by rw [abs_of_pos (by linarith)]; linarith)
  rw [← hu] at hyA
  have hyp := hyA.toPos (by linarith)
  rw [hYv] at hyp
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = xv + N - 1 := ⟨_, rfl⟩
  rw [← hy] at hyp ⊢
  have hy1 : 1 < y := by rw [hy]; linarith
  have hy0 : 0 < y := by linarith
  have hinv := enclosesPos_one.div hV2 hyp
  have hinv2 := hinv.mul hV2 hinv
  rw [show 1 / y * (1 / y) = 1 / y ^ 2 by rw [sq]; field_simp] at hinv2
  obtain ⟨m1, m2⟩ := barnesSums_isEncl hV2 (w + bgE A w) (by omega : 1 ≤ j) hM hy0 hinv hinv2
  have hy2 := hyp.mul hV2 hyp
  have h2pi := (lnOfEncl_pos ((enclosesPos_nat (n := 2) (by norm_num)).mul hV2 (enclosesPos_pi hV64)) hV64).half
  have hhalf := enclosesPos_one.div hV2 (enclosesPos_nat (n := 2) (by norm_num))
  have h12 := enclosesPos_one.div hV2 (enclosesPos_nat (n := 12) (by norm_num))
  have hNn : IsEncl (Encl.nat N) (N : ℝ) := (AEncl.natEncl N).isEncl
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have c := ((hy2.encloses0.encloses.half).sub (w := V) h12.encloses0.encloses).sub (w := V)
    ((hyp.encloses0.encloses.add (w := V) hhalf.encloses0.encloses).mulC (V := V) hNn hN0)
  have s1 := c.mulC (V := V) (lnOfEncl_pos hyp hV64) (Real.log_nonneg hy1.le)
  have hL0 : 0 ≤ Real.log (((2 : ℕ) : ℝ) * Real.pi) / 2 + DLMF.stirlingMu y := by
    have h1 := (DLMF.stirlingMu_bounds hy0).1
    have h2 : 0 ≤ Real.log (((2 : ℕ) : ℝ) * Real.pi) := Real.log_nonneg (by push_cast; linarith [Real.pi_gt_three])
    exact add_nonneg (div_nonneg h2 zero_le_two) h1
  have s2 := (hXA.isEncl.sub (w := V) enclosesPos_one.encloses0.encloses).mulC (V := V) (h2pi.add (w := V) m1) hL0
  have s3 := (hyp.encloses0.encloses.mulC (V := V) hNn hN0).sub (w := V) (hy2.encloses0.encloses.sub (w := V) hy2.encloses0.encloses.half.half)
  have s4 := m2.mulC (V := V) hyp.encloses0.encloses hy0.le
  exact (((s1.add (w := V) s2).add (w := V) s3).sub (w := V) s4).add (w := V) (lnOfEncl_pos (hP.div hV2 hH) hV64)

theorem barnesPtEncl_spec {A : BarnesPt} {xv : ℝ} (hA : BarnesPtArg A xv) (hnz : ∀ m : ℕ, xv ≠ -m) (w : ℕ) {M : ℕ} (hM : bgTerms A w ≤ M)
    {H : Encl} {Hv : ℝ} (hH : IsEnclPos H Hv) {r : Bool × Encl} (h : barnesPtEncl A w (AzNat.tangentNumbers (M + 1)) H = some r) :
    0 < (if r.1 then (-1 : ℝ) else 1) * barnesGR xv ∧ IsEncl r.2 (Real.log |barnesGR xv| + glaisherC - Real.log Hv) := by
  have hVw := bgV_ge A w
  have : NeZero (bgV A w) := ⟨by omega⟩
  have hY := bgY_gt hA w
  have hj := Nat.cast_nonneg (α := ℝ) (bgTerms A w)
  obtain ⟨neg, P, h1, h2, h3⟩ := barnesProd_spec hA hnz w (V := bgV A w) (half_pow_le_eighth (by omega)) (N := bgN A w) (by linarith) (bgN_sq_le A w)
  unfold barnesPtEncl at h
  rw [h1, Option.map_some, Option.some.injEq] at h
  subst h
  exact ⟨h3, barnesPtLn_isEncl hA hnz w hM h2.isEnclPos hH⟩

/-! ### The whole bracket -/

theorem barnesDirEncl_spec {A : BarnesPt} {xv : ℝ} (hA : BarnesPtArg A xv) (hnz : ∀ m : ℕ, xv ≠ -m) {w : ℕ} (hw : 64 ≤ w) {r : Bool × Encl}
    (h : barnesDirEncl A w = some r) : 0 < (if r.1 then (-1 : ℝ) else 1) * barnesGR xv ∧ IsEncl r.2 (Real.log |barnesGR xv|) := by
  have hVw := bgV_ge A w
  have : NeZero (bgV A w) := ⟨by omega⟩
  have hl := two_le_hyperLog (w := w) (by omega)
  unfold barnesDirEncl at h
  dsimp only at h
  obtain ⟨r', h1, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨h2, h3⟩ := barnesPtEncl_spec hA hnz w le_rfl (hyperFst_lencl w _).isEnclPos h1
  refine ⟨h2, ?_⟩
  have h4 := h3.sub (w := bgV A w) (hyperSnd_isEncl hw (bgTerms_facts A w).2.2.1)
  have h5 := hyper_identity hl
  rwa [show Real.log |barnesGR xv| + glaisherC - Real.log (hyperScaled w) - hyperV w = Real.log |barnesGR xv| by linarith] at h4

theorem barnesReflEncl_spec {r : BarnesRefl} {xv : ℝ} (hr : BarnesReflArg r xv) {w : ℕ} (hw : 64 ≤ w) {s : Bool × Encl}
    (h : barnesReflEncl r w = some s) : 0 < (if s.1 then (-1 : ℝ) else 1) * barnesGR xv ∧ IsEncl s.2 (Real.log |barnesGR xv|) := by
  obtain ⟨u, u0, u1, hx, a1, a2, a3, hsin⟩ := hr.out
  have hl := two_le_hyperLog (w := w) (by omega)
  unfold barnesReflEncl at h
  dsimp only at h
  obtain ⟨W, hW⟩ : ∃ W, W = w + 2 * r.m.size + 64 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = max (hyperTerms w) (max (bgTerms r.p₁ w) (max (bgTerms r.p₂ w) (bgTerms r.p₃ w))) := ⟨_, rfl⟩
  rw [← hW, ← hM] at h
  have : NeZero W := ⟨by omega⟩
  split at h
  case h_2 => exact absurd h (by simp)
  next S L₁ L₂ L₃ hS h1 h2 h3 =>
  rw [Option.some.injEq] at h
  subst h
  have hm0 := Nat.cast_nonneg (α := ℝ) r.m.toNat
  have hG1 : 0 < barnesGR (2 - xv) := barnesGR_pos (by rw [hx]; linarith)
  have hG2 : 0 < barnesGR u := barnesGR_pos u0
  have hG3 : 0 < barnesGR (2 - u) := barnesGR_pos (by linarith)
  have hs : 0 < Real.sin (Real.pi * u) := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos u0) (by nlinarith [Real.pi_pos])
  have pos_nz {z : ℝ} (hz : 0 < z) : ∀ m : ℕ, z ≠ -m := fun m h => by have := Nat.cast_nonneg (α := ℝ) m; linarith
  have e1 := (barnesPtEncl_spec a1 (pos_nz (by rw [hx]; linarith)) w (by omega) (hyperFst_lencl w _).isEnclPos h1).2
  have e2 := (barnesPtEncl_spec a2 (pos_nz u0) w (by omega) enclosesPos_one h2).2
  have e3 := (barnesPtEncl_spec a3 (pos_nz (by linarith)) w (by omega) enclosesPos_one h3).2
  rw [abs_of_pos hG1] at e1
  rw [abs_of_pos hG2, Real.log_one, sub_zero] at e2
  rw [abs_of_pos hG3, Real.log_one, sub_zero] at e3
  have e4 := lnOfEncl_pos ((hsin W (by omega) S hS).div (w := W) (by omega) (enclosesPos_pi (w := W) (by omega))) (by omega : 64 ≤ W)
  have e5 := e4.mulPos (W := W) (b := Encl.exact (ofAzNat r.m)) (y := r.m.toNat) ⟨_, _, toVal_ofAzNat r.m, toVal_ofAzNat r.m, hm0, le_rfl, le_rfl⟩
  have e6 := (((e1.add (w := W) e2).sub (w := W) e3).add (w := W) e5).sub (w := W) (hyperSnd_isEncl hw (by omega : hyperTerms w ≤ M))
  have hrefl := barnesGR_reflect u0 u1 r.m.toNat
  have hsign := barnesGR_sign u0 r.m.toNat (Or.inr u1)
  rw [← hx] at hrefl hsign
  rw [show 2 + (r.m.toNat : ℝ) - u = 2 - xv by rw [hx]; ring] at hrefl
  constructor
  · dsimp only; rw [AzNat.toNat_mod, AzNat.toNat_ofNat]; exact hsign
  · dsimp only
    refine (congrArg (IsEncl _) ?_).mpr e6
    rw [hrefl, Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) hG3.ne', Real.log_mul hG1.ne' hG2.ne', Real.log_pow]
    have h5 := hyper_identity hl
    linear_combination h5

/-- **The enclosure of `ln |G(x)|` and the sign of `G(x)`**, at every level, off the zeros of
`G`. -/
theorem barnesGLnEnclOf_spec {A : BarnesIn} {xv : ℝ} (hA : BarnesArg A xv)
    (hnz : ∀ m : ℕ, xv ≠ -m) {w : ℕ} (hw : 64 ≤ w) {neg : Bool} {L : Encl}
    (h : barnesGLnEnclOf A w = some (neg, L)) :
    0 < (if neg then (-1 : ℝ) else 1) * barnesGR xv ∧
      IsEncl L (Real.log ((if neg then (-1 : ℝ) else 1) * barnesGR xv)) := by
  have key : 0 < (if neg then (-1 : ℝ) else 1) * barnesGR xv ∧ IsEncl L (Real.log |barnesGR xv|) := by
    unfold barnesGLnEnclOf at h
    split at h
    · next r hr => exact barnesReflEncl_spec (hA.refl w r hr) hw h
    · exact barnesDirEncl_spec hA.pt hnz hw h
  exact ⟨key.1, by rw [sign_mul_eq_abs key.1]; exact key.2⟩

/-- **The enclosure of `|G(x)|` and the sign of `G(x)`.** -/
theorem barnesGCoreOf_spec {A : BarnesIn} {xv : ℝ} (hA : BarnesArg A xv)
    (hnz : ∀ m : ℕ, xv ≠ -m) {w : ℕ} (hw : 64 ≤ w) {neg : Bool} {b : Encl}
    (h : barnesGCoreOf A w = some (neg, b)) :
    IsEnclPos b ((if neg then (-1 : ℝ) else 1) * barnesGR xv) := by
  unfold barnesGCoreOf at h
  obtain ⟨c, hc, hr⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨neg', Lg⟩ := c
  obtain ⟨g, hg, hgeq⟩ := Option.map_eq_some_iff.mp hr
  rw [Prod.mk.injEq] at hgeq
  obtain ⟨rfl, rfl⟩ := hgeq
  obtain ⟨hpos, hL⟩ := barnesGLnEnclOf_spec hA hnz hw hc
  have := gammaExpEncl_spec hL hw hg
  simp only [Bool.false_eq_true, ↓reduceIte] at this
  rwa [Real.exp_log hpos] at this

/-- The enclosure of `|G(x)|` and the sign of `G(x)` for a float. -/
theorem barnesGCore_spec {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal))
    (hnz : ∀ m : ℕ, xv ≠ -m) {w : ℕ} (hw : 64 ≤ w) {neg : Bool} {b : Encl}
    (h : barnesGCore x w = some (neg, b)) :
    IsEnclPos b ((if neg then (-1 : ℝ) else 1) * barnesGR xv) :=
  barnesGCoreOf_spec (barnesArg_float hx) hnz hw h

end Azurite.AzBigExpFloat
