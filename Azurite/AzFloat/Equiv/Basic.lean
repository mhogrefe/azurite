/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzFloat.Basic
public import Azurite.AzBigExpFloat.Equiv.Rounding
public import Azurite.AzBigExpFloat.Equiv.Compare
public import Azurite.AzInt.Equiv.Compare
public import Azurite.AzNat.Equiv.Pow2
import all Init.Data.Nat.Power2.Basic

@[expose] public section

/-!
# Correctness of `fitRange`

`AzFloat.toVal` is the value of the underlying `AzBigExpFloat` (`±0 ↦ 0`). `clampReal p mode f o`
is the table of Malachite's documentation for the overflow and underflow of a correctly rounded
nonzero result `f` at precision `p` with tag `o`; `toVal_fitRange_finite` shows that `fitRange`
computes it, and `tag_fitRange_roundVal` that its `Ordering` compares the clamped result with the
exact value.
-/

namespace Azurite

namespace RoundingTarget

variable (S : Set EReal) [RoundingTarget S]

/-- Rounding returns the floor or the ceiling. -/
theorem round_eq_floor_or_ceiling (mode : RoundingMode) (x : ℝ) :
    round S mode x = roundFloor S x ∨ round S mode x = roundCeiling S x := by
  cases mode with
  | Floor => exact Or.inl rfl
  | Ceiling => exact Or.inr rfl
  | Down => unfold round; split_ifs <;> simp
  | Up => unfold round; split_ifs <;> simp
  | Nearest =>
    unfold round
    simp only
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact tiebreak_mem (S := S) _ _

/-- Rounding never crosses an element of the target from below. -/
theorem round_le_of_le (mode : RoundingMode) {x : ℝ} {c : EReal} (hc : c ∈ S)
    (h : (x : EReal) ≤ c) : (round S mode x).val ≤ c := by
  have hF : (roundFloor S x).val ≤ c := le_trans (isGreatest_roundFloor S x).1.2 h
  have hC : (roundCeiling S x).val ≤ c := (isLeast_roundCeiling S x).2 ⟨hc, h⟩
  rcases round_eq_floor_or_ceiling S mode x with h' | h' <;> rw [h'] <;> assumption

/-- Rounding never crosses an element of the target from above. -/
theorem le_round_of_le (mode : RoundingMode) {x : ℝ} {c : EReal} (hc : c ∈ S)
    (h : c ≤ (x : EReal)) : c ≤ (round S mode x).val := by
  have hF : c ≤ (roundFloor S x).val := (isGreatest_roundFloor S x).2 ⟨hc, h⟩
  have hC : c ≤ (roundCeiling S x).val := le_trans h (isLeast_roundCeiling S x).1.2
  rcases round_eq_floor_or_ceiling S mode x with h' | h' <;> rw [h'] <;> assumption

end RoundingTarget

namespace AzFloat

open RoundingTarget

/-- The value model: that of the underlying `AzBigExpFloat` (`none` for `NaN`, `±0 ↦ 0`). -/
noncomputable def toVal (x : AzFloat) : Option EReal := x.big.toVal

/-- `2^maxExponent = 2^(2^30 − 1)`: results at least this large in magnitude overflow. -/
noncomputable def overflowBound : ℝ := (2 : ℝ) ^ (1073741823 : ℤ)

/-- The smallest positive value, `2^(minExponent − 1) = 2^(−2^30)`. -/
noncomputable def minPositive : ℝ := (2 : ℝ) ^ (-1073741824 : ℤ)

/-- The largest finite value of precision `p`, `(1 − 2^(−p)) · 2^maxExponent`. -/
noncomputable def maxFinite (p : ℕ) : ℝ := (1 - (2 : ℝ) ^ (-(p : ℤ))) * overflowBound

/-- Whether an underflowing nonzero `f` of sign `s` goes to the smallest positive value (rather
than to zero) in `mode`: away from zero in a directed mode; in `Nearest`, when `|f|` is above
half the smallest positive value, or equal to it with the tag `o` of `f` against the exact value
showing `|f|` below the exact magnitude. -/
noncomputable def underflowAwayReal (s : Bool) (mode : RoundingMode) (f : ℝ) (o : Ordering) :
    Prop :=
  match mode with
  | .Nearest => minPositive / 2 < |f| ∨ (|f| = minPositive / 2 ∧ o = tagAway s false)
  | _ => underflowsAway s mode = true

/-- Malachite's overflow and underflow rules for a correctly rounded nonzero result `f` at
precision `p`, with tag `o` against the exact value:
* `f ≥ 2^maxExponent`: `+∞` in `Ceiling`, `Up`, `Nearest`; the largest finite value otherwise;
* `f ≤ −2^maxExponent`: `−∞` in `Floor`, `Up`, `Nearest`; minus the largest finite otherwise;
* `0 < |f| < 2^(−2^30)`: `±2^(−2^30)` (the sign of `f`) when rounding away from zero (`Up`, and
  `Ceiling`/`Floor` for positive/negative `f`) or in `Nearest` when `|f| > 2^(−2^30−1)` (or
  `|f| = 2^(−2^30−1)` below the exact magnitude), and `0` otherwise;
* `f` itself otherwise. -/
noncomputable def clampReal (p : ℕ) (mode : RoundingMode) (f : ℝ) (o : Ordering) : EReal :=
  open Classical in
  if overflowBound ≤ f then
    if overflowsToInfinity true mode then ⊤ else ((maxFinite p : ℝ) : EReal)
  else if f ≤ -overflowBound then
    if overflowsToInfinity false mode then ⊥ else ((-maxFinite p : ℝ) : EReal)
  else if 0 < f ∧ f < minPositive then
    if underflowAwayReal true mode f o then ((minPositive : ℝ) : EReal) else 0
  else if -minPositive < f ∧ f < 0 then
    if underflowAwayReal false mode f o then ((-minPositive : ℝ) : EReal) else 0
  else (f : EReal)

/-! ### The boundary values are representable -/

theorem zero_mem (p : ℕ) : (0 : EReal) ∈ precisionSet 2 p := Or.inl rfl

theorem maxFinite_eq (p : ℕ) :
    maxFinite p = ((2 ^ p - 1 : ℤ) : ℝ) * (2 : ℝ) ^ ((1073741823 : ℤ) - p) := by
  unfold maxFinite overflowBound
  push_cast
  rw [zpow_sub₀ (by norm_num), zpow_neg, zpow_natCast]
  field_simp

theorem maxFinite_mem (p : ℕ) [NeZero p] : ((maxFinite p : ℝ) : EReal) ∈ precisionSet 2 p := by
  refine Or.inr ⟨2 ^ p - 1, (1073741823 : ℤ) - p, ?_, ?_, by rw [maxFinite_eq]; norm_num⟩
  · have : (1 : ℤ) < 2 ^ p := one_lt_pow₀ (by norm_num) (NeZero.ne p)
    omega
  · have : (0 : ℤ) < 2 ^ p := by positivity
    rw [abs_of_nonneg (by omega)]
    push_cast
    omega

theorem neg_maxFinite_mem (p : ℕ) [NeZero p] :
    ((-maxFinite p : ℝ) : EReal) ∈ precisionSet 2 p := by
  refine Or.inr ⟨-(2 ^ p - 1), (1073741823 : ℤ) - p, ?_, ?_, ?_⟩
  rotate_left 2
  · have h : ((-(2 ^ p - 1) : ℤ) : ℝ) * ((2 : ℕ) : ℝ) ^ ((1073741823 : ℤ) - p) = -maxFinite p := by
      rw [maxFinite_eq]; push_cast; ring
    rw [h]
  · have : (1 : ℤ) < 2 ^ p := one_lt_pow₀ (by norm_num) (NeZero.ne p)
    omega
  · have : (0 : ℤ) < 2 ^ p := by positivity
    rw [abs_neg, abs_of_nonneg (by omega)]
    push_cast
    omega

theorem minPositive_mem (p : ℕ) [NeZero p] :
    ((minPositive : ℝ) : EReal) ∈ precisionSet 2 p := by
  refine Or.inr ⟨1, -1073741824, one_ne_zero, ?_, by simp [minPositive]⟩
  have : (1 : ℤ) < 2 ^ p := one_lt_pow₀ (by norm_num) (NeZero.ne p)
  simpa using this

theorem neg_minPositive_mem (p : ℕ) [NeZero p] :
    ((-minPositive : ℝ) : EReal) ∈ precisionSet 2 p := by
  refine Or.inr ⟨-1, -1073741824, by norm_num, ?_, by simp [minPositive]⟩
  have : (1 : ℤ) < 2 ^ p := one_lt_pow₀ (by norm_num) (NeZero.ne p)
  simpa using this

/-! ### Exponent conditions as value bounds -/

open AzBigExpFloat in
theorem compareInt64_max_gt_iff (e : AzInt) :
    e.compareInt64 1073741823 = .gt ↔ 1073741823 < e.toInt := by
  rw [AzInt.compareInt64_eq, compare_gt_iff_gt]
  have : (1073741823 : Int64).toInt = 1073741823 := by decide
  rw [this]

theorem compareInt64_min_lt_iff (e : AzInt) :
    e.compareInt64 (-1073741823) = .lt ↔ e.toInt < -1073741823 := by
  rw [AzInt.compareInt64_eq, compare_lt_iff_lt]
  have : (-1073741823 : Int64).toInt = -1073741823 := by decide
  rw [this]

theorem compareInt64_eq_iff (e : AzInt) :
    e.compareInt64 (-1073741824) = .eq ↔ e.toInt = -1073741824 := by
  rw [AzInt.compareInt64_eq, compare_eq_iff_eq]
  have : (-1073741824 : Int64).toInt = -1073741824 := by decide
  rw [this]

open AzBigExpFloat

theorem overflowBound_le_abs {s : Bool} {e : AzInt} {q : ℕ} {m : AzNat} (hv : FiniteValid q m)
    (h : 1073741823 < e.toInt) : overflowBound ≤ |finiteVal s e m| :=
  le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega)) (abs_finiteVal_bounds s e hv).1

theorem abs_lt_overflowBound {s : Bool} {e : AzInt} {q : ℕ} {m : AzNat} (hv : FiniteValid q m)
    (h : e.toInt ≤ 1073741823) : |finiteVal s e m| < overflowBound :=
  lt_of_lt_of_le (abs_finiteVal_bounds s e hv).2 (zpow_le_zpow_right₀ (by norm_num) h)

theorem abs_lt_minPositive {s : Bool} {e : AzInt} {q : ℕ} {m : AzNat} (hv : FiniteValid q m)
    (h : e.toInt < -1073741823) : |finiteVal s e m| < minPositive :=
  lt_of_lt_of_le (abs_finiteVal_bounds s e hv).2 (zpow_le_zpow_right₀ (by norm_num) (by omega))

theorem minPositive_le_abs {s : Bool} {e : AzInt} {q : ℕ} {m : AzNat} (hv : FiniteValid q m)
    (h : -1073741823 ≤ e.toInt) : minPositive ≤ |finiteVal s e m| :=
  le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega)) (abs_finiteVal_bounds s e hv).1

theorem finiteVal_pos_of_valid {e : AzInt} {q : ℕ} {m : AzNat} (hv : FiniteValid q m) :
    0 < finiteVal true e m := finiteVal_true_pos e hv

theorem finiteVal_neg_of_valid {e : AzInt} {q : ℕ} {m : AzNat} (hv : FiniteValid q m) :
    finiteVal false e m < 0 := by
  rw [finiteVal_false]; exact neg_neg_of_pos (finiteVal_true_pos e hv)

theorem maxFinite_lt_overflowBound (p : ℕ) : maxFinite p < overflowBound := by
  unfold maxFinite
  have h1 : (0 : ℝ) < overflowBound := zpow_pos (by norm_num) _
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(p : ℤ)) := zpow_pos (by norm_num) _
  nlinarith

theorem minPositive_pos : 0 < minPositive := zpow_pos (by norm_num) _

/-! ### The boundary constructors -/

theorem size_ofNat_two_pow_sub_one (p : ℕ) : (AzNat.ofNat (2 ^ p - 1)).size = p := by
  rw [← AzNat.size_toNat, AzNat.toNat_ofNat]
  apply le_antisymm
  · rw [Nat.size_le]; have := Nat.one_le_two_pow (n := p); omega
  · rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact Nat.zero_le _
    · have : p - 1 < Nat.size (2 ^ p - 1) := by
        rw [Nat.lt_size]
        have h := Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.sub_le p 1)
        have h2 : 2 ^ p = 2 * 2 ^ (p - 1) := by rw [← pow_succ']; congr 1; omega
        omega
      omega

theorem toVal_maxFiniteBig (s : Bool) (p : ℕ) [NeZero p] :
    (AzFloat.maxFiniteBig s p).toVal
      = some (((if s then maxFinite p else -maxFinite p : ℝ)) : EReal) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hm : AzNat.ofNat (2 ^ p - 1) ≠ 0 := by
    intro h
    have := congrArg AzNat.toNat h
    rw [AzNat.toNat_ofNat, AzNat.toNat_zero] at this
    have := Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.mp hp)
    omega
  rw [AzFloat.maxFiniteBig, toVal_mkFinite _ _ _ _ hm]
  congr 2
  have hv : maxFinite p = ((2 ^ p - 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((1073741823 : ℤ) - p) := by
    rw [maxFinite_eq]
    have : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    push_cast [Nat.cast_sub this]
    ring
  unfold finiteVal
  rw [AzInt.toInt_ofInt, AzNat.toNat_ofNat, size_ofNat_two_pow_sub_one, hv]
  cases s
  · simp; ring
  · simp

theorem toVal_minPositiveBig (s : Bool) (p : ℕ) :
    (AzFloat.minPositiveBig s p).toVal
      = some (((if s then minPositive else -minPositive : ℝ)) : EReal) := by
  rw [AzFloat.minPositiveBig, toVal_mkFinite _ _ _ _ (by decide)]
  congr 2
  unfold finiteVal minPositive
  rw [AzInt.toInt_ofInt]
  have h1 : (1 : AzNat).toNat = 1 := rfl
  have h2 : (1 : AzNat).size = 1 := by rw [← AzNat.size_toNat, h1, Nat.size_one]
  rw [h1, h2]
  cases s <;> norm_num

/-! ### The `Nearest` underflow test -/

theorem nat_isPowerOfTwo_iff_of_bounds {n B : ℕ} (hB : 0 < B) (h1 : 2 ^ (B - 1) ≤ n)
    (h2 : n < 2 ^ B) : n.isPowerOfTwo ↔ n = 2 ^ (B - 1) := by
  rw [show n.isPowerOfTwo ↔ ∃ k : ℕ, n = 2 ^ k from Iff.rfl]
  constructor
  · rintro ⟨k, rfl⟩
    have hk1 : B - 1 ≤ k := (Nat.pow_le_pow_iff_right (by norm_num)).mp h1
    have hk2 : k < B := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2
    rw [show k = B - 1 by omega]
  · intro h; exact ⟨B - 1, h⟩

theorem abs_finiteVal_eq' (s : Bool) (e : AzInt) (m : AzNat) :
    |finiteVal s e m| = (m.toNat : ℝ) * (2 : ℝ) ^ (e.toInt - m.size) := by
  cases s <;>
    simp only [finiteVal, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul, abs_neg] <;>
    exact abs_of_nonneg (by positivity)

/-- For an exponent `minExponent − 1`, the magnitude is above half the smallest positive value
exactly when the significand is not a power of two. -/
theorem half_minPositive_lt_abs_iff {s : Bool} {e : AzInt} {q : ℕ} {m : AzNat}
    (hv : FiniteValid q m) (he : e.toInt = -1073741824) :
    minPositive / 2 < |finiteVal s e m| ↔ m.isPowerOfTwo = false := by
  obtain ⟨hlo, hhi⟩ := toNat_bounds_of_valid hv
  have hB : 0 < alignedBits q := lt_of_lt_of_le hv.pos (le_alignedBits q)
  rw [abs_finiteVal_eq', hv.size_eq, he, Bool.eq_false_iff, ne_eq, AzNat.isPowerOfTwo_iff,
    nat_isPowerOfTwo_iff_of_bounds hB hlo hhi]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ ((-1073741824 : ℤ) - alignedBits q) := zpow_pos (by norm_num) _
  have hmp : minPositive / 2
      = ((2 ^ (alignedBits q - 1) : ℕ) : ℝ) * (2 : ℝ) ^ ((-1073741824 : ℤ) - alignedBits q) := by
    unfold minPositive
    push_cast
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num), Nat.cast_sub hB]
    rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ (by norm_num)]
    congr 1
    push_cast
    ring
  rw [hmp, mul_lt_mul_iff_of_pos_right h2, Nat.cast_lt]
  omega

/-! ### The rows of the table -/

theorem minPositive_lt_overflowBound : minPositive < overflowBound :=
  zpow_lt_zpow_right₀ (by norm_num) (by norm_num)

theorem clampReal_of_inRange (p : ℕ) (mode : RoundingMode) {f : ℝ} {o : Ordering}
    (h1 : |f| < overflowBound)
    (h2 : minPositive ≤ |f|) : clampReal p mode f o = (f : EReal) := by
  have ha := le_abs_self f
  have hb := neg_abs_le f
  have c1 : ¬ overflowBound ≤ f := by linarith
  have c2 : ¬ f ≤ -overflowBound := by linarith
  have c3 : ¬ (0 < f ∧ f < minPositive) := by
    rintro ⟨h0, hf⟩; rw [abs_of_pos h0] at h2; linarith
  have c4 : ¬ (-minPositive < f ∧ f < 0) := by
    rintro ⟨hf, h0⟩; rw [abs_of_neg h0] at h2; linarith
  unfold clampReal
  simp only [c1, c2, c3, c4, ↓reduceIte]

theorem clampReal_of_overflow_pos (p : ℕ) (mode : RoundingMode) {f : ℝ} {o : Ordering}
    (h : overflowBound ≤ f) : clampReal p mode f o
      = if overflowsToInfinity true mode then ⊤ else ((maxFinite p : ℝ) : EReal) := by
  unfold clampReal
  simp only [h, ↓reduceIte]

theorem clampReal_of_overflow_neg (p : ℕ) (mode : RoundingMode) {f : ℝ} {o : Ordering}
    (h : f ≤ -overflowBound) : clampReal p mode f o
      = if overflowsToInfinity false mode then ⊥ else ((-maxFinite p : ℝ) : EReal) := by
  have h0 : (0 : ℝ) < overflowBound := zpow_pos (by norm_num) _
  have c1 : ¬ overflowBound ≤ f := by linarith
  unfold clampReal
  simp only [c1, h, ↓reduceIte]

open Classical in
theorem clampReal_of_underflow_pos (p : ℕ) (mode : RoundingMode) {f : ℝ} {o : Ordering} (h0 : 0 < f)
    (h : f < minPositive) : clampReal p mode f o
      = if underflowAwayReal true mode f o then ((minPositive : ℝ) : EReal) else 0 := by
  have hl := minPositive_lt_overflowBound
  have c1 : ¬ overflowBound ≤ f := by linarith
  have c2 : ¬ f ≤ -overflowBound := by linarith
  unfold clampReal
  simp only [c1, c2, h0, h, and_self, ↓reduceIte]

open Classical in
theorem clampReal_of_underflow_neg (p : ℕ) (mode : RoundingMode) {f : ℝ} {o : Ordering} (h0 : f < 0)
    (h : -minPositive < f) : clampReal p mode f o
      = if underflowAwayReal false mode f o then ((-minPositive : ℝ) : EReal) else 0 := by
  have hl := minPositive_lt_overflowBound
  have c1 : ¬ overflowBound ≤ f := by linarith
  have c2 : ¬ f ≤ -overflowBound := by linarith
  have c3 : ¬ (0 < f ∧ f < minPositive) := by rintro ⟨h', _⟩; linarith
  unfold clampReal
  simp only [c1, c2, c3, h0, h, and_self, ↓reduceIte]

/-- The computed underflow direction agrees with `underflowAwayReal`. -/
theorem away_iff (s : Bool) (mode : RoundingMode) {e : AzInt} {q : ℕ} {m : AzNat}
    (hv : FiniteValid q m) (he : e.toInt < -1073741823) (o : Ordering) :
    (match mode with
      | .Nearest => e.compareInt64 (-1073741824) == .eq &&
          (!m.isPowerOfTwo || o == tagAway s false)
      | _ => underflowsAway s mode) = true ↔
      underflowAwayReal s mode (finiteVal s e m) o := by
  cases mode with
  | Nearest =>
    simp only [underflowAwayReal, Bool.and_eq_true, beq_iff_eq, compareInt64_eq_iff,
      Bool.or_eq_true, Bool.not_eq_true']
    by_cases h : e.toInt = -1073741824
    · have hlt := half_minPositive_lt_abs_iff (s := s) hv h
      have hge : minPositive / 2 ≤ |finiteVal s e m| := by
        have hb := (abs_finiteVal_bounds s e hv).1
        have heq : (2 : ℝ) ^ (e.toInt - 1) = minPositive / 2 := by
          unfold minPositive
          rw [h, div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ (by norm_num)]
          norm_num
        linarith
      simp only [h, true_and]
      cases hp : m.isPowerOfTwo
      · simp [hlt.mpr hp]
      · have hn : ¬ minPositive / 2 < |finiteVal s e m| := fun h' => by
          rw [hlt.mp h'] at hp; exact Bool.false_ne_true hp
        have he' : |finiteVal s e m| = minPositive / 2 := le_antisymm (not_lt.mp hn) hge
        simp [he']
    · simp only [h, false_and, false_iff, not_or, not_lt]
      have := (abs_finiteVal_bounds s e hv).2
      have hle : (2 : ℝ) ^ e.toInt ≤ minPositive / 2 := by
        unfold minPositive
        rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ (by norm_num)]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      refine ⟨by linarith, fun h' => ?_⟩
      exact absurd h'.1 (by linarith)
  | _ => rfl

/-! ### `fitRange` computes the table -/

theorem toVal_fitRange_finite (p : ℕ) [NeZero p] (mode : RoundingMode) (zs : Bool) (s : Bool)
    (e : AzInt) (q : ℕ) (m : AzNat) (hv : FiniteValid q m) (o : Ordering) :
    (fitRange (.finite s e q m hv, o) p mode zs).1.toVal
      = some (clampReal p mode (finiteVal s e m) o) := by
  simp only [fitRange]
  split_ifs with h1 hinf h2 haway
  · -- overflow to infinity
    rw [compareInt64_max_gt_iff] at h1
    have hOB := overflowBound_le_abs (s := s) hv h1
    cases s
    · have hneg := finiteVal_neg_of_valid (e := e) hv
      rw [abs_of_neg hneg] at hOB
      rw [clampReal_of_overflow_neg p mode (by linarith)]; simp [hinf, toVal, AzFloat.infinity]
    · have hpos := finiteVal_pos_of_valid (e := e) hv
      rw [abs_of_pos hpos] at hOB
      rw [clampReal_of_overflow_pos p mode hOB]; simp [hinf, toVal, AzFloat.infinity]
  · -- overflow to the largest finite value
    rw [compareInt64_max_gt_iff] at h1
    have hOB := overflowBound_le_abs (s := s) hv h1
    show (maxFiniteBig s p).toVal = _
    rw [toVal_maxFiniteBig]
    cases s
    · have hneg := finiteVal_neg_of_valid (e := e) hv
      rw [abs_of_neg hneg] at hOB
      rw [clampReal_of_overflow_neg p mode (by linarith)]; simp [hinf]
    · have hpos := finiteVal_pos_of_valid (e := e) hv
      rw [abs_of_pos hpos] at hOB
      rw [clampReal_of_overflow_pos p mode hOB]; simp [hinf]
  · -- underflow to the smallest positive value
    rw [compareInt64_min_lt_iff] at h2
    have hmp := abs_lt_minPositive (s := s) hv h2
    have haway' := (away_iff s mode hv h2 o).mp haway
    show (minPositiveBig s p).toVal = _
    rw [toVal_minPositiveBig]
    cases s
    · have hneg := finiteVal_neg_of_valid (e := e) hv
      rw [abs_of_neg hneg] at hmp
      rw [clampReal_of_underflow_neg p mode hneg (by linarith)]; simp [haway']
    · have hpos := finiteVal_pos_of_valid (e := e) hv
      rw [abs_of_pos hpos] at hmp
      rw [clampReal_of_underflow_pos p mode hpos hmp]; simp [haway']
  · -- underflow to zero
    rw [compareInt64_min_lt_iff] at h2
    have hmp := abs_lt_minPositive (s := s) hv h2
    have haway' : ¬ underflowAwayReal s mode (finiteVal s e m) o :=
      fun h => haway ((away_iff s mode hv h2 o).mpr h)
    show (AzFloat.zero s).big.toVal = _
    cases s
    · have hneg := finiteVal_neg_of_valid (e := e) hv
      rw [abs_of_neg hneg] at hmp
      rw [clampReal_of_underflow_neg p mode hneg (by linarith)]; simp [haway', AzFloat.zero]
    · have hpos := finiteVal_pos_of_valid (e := e) hv
      rw [abs_of_pos hpos] at hmp
      rw [clampReal_of_underflow_pos p mode hpos hmp]; simp [haway', AzFloat.zero]
  · -- in range
    rw [compareInt64_max_gt_iff] at h1
    rw [compareInt64_min_lt_iff] at h2
    rw [clampReal_of_inRange p mode (abs_lt_overflowBound hv (by omega))
      (minPositive_le_abs hv (by omega))]
    rfl

/-! ### Non-finite results pass through -/

@[simp] theorem fitRange_nan (o : Ordering) (p : ℕ) (mode : RoundingMode) (zs : Bool) :
    fitRange (.nan, o) p mode zs = (nan, o) := rfl

@[simp] theorem fitRange_infinity (s : Bool) (o : Ordering) (p : ℕ) (mode : RoundingMode)
    (zs : Bool) : fitRange (.infinity s, o) p mode zs = (infinity s, o) := rfl

@[simp] theorem fitRange_zero (o : Ordering) (p : ℕ) (mode : RoundingMode) (zs : Bool) :
    fitRange (.zero, o) p mode zs = (zero zs, o) := rfl

/-! ### The `Ordering` of `fitRange` -/

theorem lt_of_lt_round (p : ℕ) [NeZero p] (mode : RoundingMode) {x c : ℝ}
    (hc : (c : EReal) ∈ precisionSet 2 p)
    (h : (c : EReal) < (round (precisionSet 2 p) mode x).val) : c < x := by
  by_contra hx
  push Not at hx
  exact absurd h (not_lt.mpr (round_le_of_le _ mode hc (EReal.coe_le_coe_iff.mpr hx)))

theorem lt_of_round_lt (p : ℕ) [NeZero p] (mode : RoundingMode) {x c : ℝ}
    (hc : (c : EReal) ∈ precisionSet 2 p)
    (h : (round (precisionSet 2 p) mode x).val < (c : EReal)) : x < c := by
  by_contra hx
  push Not at hx
  exact absurd h (not_lt.mpr (le_round_of_le _ mode hc (EReal.coe_le_coe_iff.mpr hx)))

/-- **The `Ordering` of `fitRange` is correct.** For a correctly rounded real `x`, the tag
returned by `fitRange` compares the clamped result with `x`. -/
theorem tag_fitRange_roundVal (p : ℕ) [NeZero p] (mode : RoundingMode) (zs : Bool) (x : ℝ) :
    ∃ w, (fitRange (roundVal p mode (some (x : EReal))) p mode zs).1.toVal = some w ∧
      (fitRange (roundVal p mode (some (x : EReal))) p mode zs).2 = compare w (x : EReal) := by
  obtain ⟨hval, htag⟩ := roundVal_coe p mode x
  rw [val_round_floatSet] at hval htag
  rcases hr : roundVal p mode (some (x : EReal)) with ⟨b, o⟩
  rw [hr] at hval htag
  simp only at hval htag
  cases b with
  | nan => simp at hval
  | infinity s => exact ⟨_, hval, htag⟩
  | zero => exact ⟨_, hval, htag⟩
  | finite s e q m hv =>
    simp only [AzBigExpFloat.toVal_finite, Option.some.injEq] at hval
    rw [← hval] at htag
    simp only [fitRange]
    split_ifs with h1 hinf h2 haway
    · cases s
      · exact ⟨⊥, rfl, compare_lt_iff_lt.mpr (EReal.bot_lt_coe x)⟩
      · exact ⟨⊤, rfl, compare_gt_iff_gt.mpr (EReal.coe_lt_top x)⟩
    · rw [compareInt64_max_gt_iff] at h1
      have hOB := overflowBound_le_abs (s := s) hv h1
      have hML := maxFinite_lt_overflowBound p
      cases s
      · have hneg := finiteVal_neg_of_valid (e := e) hv
        rw [abs_of_neg hneg] at hOB
        refine ⟨((-maxFinite p : ℝ) : EReal), by
          show (maxFiniteBig false p).toVal = _; rw [toVal_maxFiniteBig]; simp, ?_⟩
        refine (compare_gt_iff_gt.mpr (EReal.coe_lt_coe_iff.mpr ?_)).symm
        exact lt_of_round_lt p mode (neg_maxFinite_mem p)
          (by rw [← hval]; exact EReal.coe_lt_coe_iff.mpr (by linarith))
      · have hpos := finiteVal_pos_of_valid (e := e) hv
        rw [abs_of_pos hpos] at hOB
        refine ⟨((maxFinite p : ℝ) : EReal), by
          show (maxFiniteBig true p).toVal = _; rw [toVal_maxFiniteBig]; simp, ?_⟩
        refine (compare_lt_iff_lt.mpr (EReal.coe_lt_coe_iff.mpr ?_)).symm
        exact lt_of_lt_round p mode (maxFinite_mem p)
          (by rw [← hval]; exact EReal.coe_lt_coe_iff.mpr (by linarith))
    · rw [compareInt64_min_lt_iff] at h2
      have hmp := abs_lt_minPositive (s := s) hv h2
      cases s
      · have hneg := finiteVal_neg_of_valid (e := e) hv
        rw [abs_of_neg hneg] at hmp
        refine ⟨((-minPositive : ℝ) : EReal), by
          show (minPositiveBig false p).toVal = _; rw [toVal_minPositiveBig]; simp, ?_⟩
        refine (compare_lt_iff_lt.mpr (EReal.coe_lt_coe_iff.mpr ?_)).symm
        exact lt_of_lt_round p mode (neg_minPositive_mem p)
          (by rw [← hval]; exact EReal.coe_lt_coe_iff.mpr (by linarith))
      · have hpos := finiteVal_pos_of_valid (e := e) hv
        rw [abs_of_pos hpos] at hmp
        refine ⟨((minPositive : ℝ) : EReal), by
          show (minPositiveBig true p).toVal = _; rw [toVal_minPositiveBig]; simp, ?_⟩
        refine (compare_gt_iff_gt.mpr (EReal.coe_lt_coe_iff.mpr ?_)).symm
        exact lt_of_round_lt p mode (minPositive_mem p)
          (by rw [← hval]; exact EReal.coe_lt_coe_iff.mpr hmp)
    · cases s
      · have hneg := finiteVal_neg_of_valid (e := e) hv
        refine ⟨0, rfl, (compare_gt_iff_gt.mpr ?_).symm⟩
        have := lt_of_round_lt p mode (x := x) (c := 0) (zero_mem p)
          (by rw [← hval]; exact EReal.coe_lt_coe_iff.mpr hneg)
        exact_mod_cast this
      · have hpos := finiteVal_pos_of_valid (e := e) hv
        refine ⟨0, rfl, (compare_lt_iff_lt.mpr ?_).symm⟩
        have := lt_of_lt_round p mode (x := x) (c := 0) (zero_mem p)
          (by rw [← hval]; exact EReal.coe_lt_coe_iff.mpr hpos)
        exact_mod_cast this
    · exact ⟨_, rfl, htag⟩

end AzFloat

end Azurite
