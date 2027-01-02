/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Equiv.EnclWidth

@[expose] public section

/-!
# An alternating series summed on enclosures, with terms of decreasing precision

`altSumLoop` sums the asymptotic series of `ln Γ`, `ψ`, `ψ⁽ⁿ⁾` and of the Glaisher–Kinkelin constant: the term `k` is made
from an enclosure `p` of a power of `1/y`, added to or subtracted from the partial sum by the parity of `k`, the power is
multiplied by an enclosure of `y⁻²`, and the loop closes with a term below the tolerance, or the last one, as the bound of the
remainder.  Each term is made at the precision that the size of the one before it asks for (`seriesPrec`).

* `altSumLoop_isEncl`: the sum encloses, whatever the precisions.
* `altSumLoop_width`: its width is at most the one of a sum with all the terms at precision `V`, when the terms decrease.
  `SeriesState` is what holds from step to step: an error `2^(−W)` of the power counts for `t_k 2^(−W) ≤ 2^(−V)` in the sum.
* `altTableLoop_isEncl`, `altTableLoop_width`: the same sum on a table of terms (the two series of the Barnes `G`-function).
-/

namespace Azurite.AzBigExpFloat

open Finset

/-- The partial sum of the signed terms before the index `k`. -/
noncomputable def altPartial (t : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range (k - 1), (-1) ^ (i + 1 + 1) * t (i + 1)

theorem altPartial_succ {k : ℕ} (hk : 1 ≤ k) :
    altPartial t (k + 1) = altPartial t k + (-1) ^ (k + 1) * t k := by
  unfold altPartial
  rw [show k + 1 - 1 = (k - 1) + 1 by omega, sum_range_succ, show k - 1 + 1 = k by omega]

/-- Closing the series at the term `k`: the remainder is between `0` and that term. -/
theorem stirlingClose_spec {V : ℕ} [NeZero V] {k : ℕ} {acc τ : Encl} {S r b μ : ℝ}
    (hacc : IsEncl acc S) (hτ : IsEncl0 τ b) (hμ : μ = S + r) (hsign : 0 ≤ (-1) ^ (k + 1) * r)
    (habs : |r| ≤ b) :
    IsEncl (if k % 2 = 1 then (acc.1, (addPrecRound acc.2 τ.2 V .Ceiling).1)
      else ((subPrecRound acc.1 τ.2 V .Floor).1, acc.2)) μ := by
  obtain ⟨l, h, hl, hh, h1, h2⟩ := hacc
  obtain ⟨tl, th, -, hth, -, -, h4⟩ := hτ
  rw [abs_le] at habs
  split_ifs with hk
  · rw [(Nat.even_iff.mpr (by omega : (k + 1) % 2 = 0)).neg_one_pow, one_mul] at hsign
    obtain ⟨u, hu, hu1⟩ := addCeiling_ge hh hth V
    exact ⟨l, u, hl, hu, by linarith, by linarith⟩
  · rw [(Nat.odd_iff.mpr (by omega : (k + 1) % 2 = 1)).neg_one_pow] at hsign
    obtain ⟨u, hu, hu1, -⟩ := subFloor_le hl hth V
    exact ⟨u, h, hu, hh, by linarith, by linarith⟩

/-- A float is below `2` to its exponent (`0` for zero). -/
theorem abs_lt_two_zpow_expOf {t : AzBigExpFloat} {tv : ℝ} (ht : t.toVal = some (tv : EReal)) :
    |tv| < (2 : ℝ) ^ (expOf t).toInt := by
  cases t with
  | nan => simp at ht
  | infinity s => cases s <;> simp at ht
  | zero =>
    rw [toVal_zero, Option.some.injEq] at ht
    have : tv = 0 := by exact_mod_cast ht.symm
    rw [this, abs_zero]
    positivity
  | finite s e q m hv =>
    rw [toVal_finite, Option.some.injEq, EReal.coe_eq_coe_iff] at ht
    rw [← ht]
    exact (abs_finiteVal_bounds s e hv).2

theorem le_seriesPrec (V : ℕ) (t : AzBigExpFloat) : min (V + 8) (V.log2 + 32) ≤ seriesPrec V t := by
  unfold seriesPrec; split_ifs <;> omega

/-- The rounding of the next term is small beside `2^(−V)`. -/
theorem seriesPrec_spec {V : ℕ} {t : AzBigExpFloat} {th : ℝ} (ht : t.toVal = some (th : EReal)) {T s : ℝ} (hT : 1 ≤ T)
    (hsT : s ≤ T) (hst : s ≤ th) :
    s * (1 / 2 : ℝ) ^ seriesPrec V t ≤ T / 256 * (1 / 2 : ℝ) ^ V := by
  have hu0 : (0 : ℝ) < (1 / 2 : ℝ) ^ V := by positivity
  have h8 : (1 / 2 : ℝ) ^ (V + 8) = (1 / 2 : ℝ) ^ V / 256 := by rw [pow_add]; norm_num; ring
  unfold seriesPrec
  split_ifs with hs
  · rw [h8]
    calc s * ((1 / 2 : ℝ) ^ V / 256) ≤ T * ((1 / 2 : ℝ) ^ V / 256) := mul_le_mul_of_nonneg_right hsT (by positivity)
      _ = _ := by ring
  · set a := (expOf t).abs.toNat with ha
    have hexp : (expOf t).toInt = -(a : ℤ) := by
      unfold AzInt.toInt; rw [Bool.not_eq_true] at hs; rw [hs]; rfl
    have h1 := (abs_lt.mp (abs_lt_two_zpow_expOf ht)).2
    rw [hexp, zpow_neg, zpow_natCast] at h1
    have h2 : (1 / 2 : ℝ) ^ max (V.log2 + 32) (V + 8 - a) ≤ (1 / 2 : ℝ) ^ (V + 8 - a) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)
    have h3 : ((2 : ℝ) ^ a)⁻¹ * (1 / 2 : ℝ) ^ (V + 8 - a) ≤ (1 / 2 : ℝ) ^ (V + 8) := by
      rw [← one_div, ← one_div_pow, ← pow_add]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc s * (1 / 2 : ℝ) ^ max (V.log2 + 32) (V + 8 - a) ≤ ((2 : ℝ) ^ a)⁻¹ * (1 / 2 : ℝ) ^ (V + 8 - a) :=
          mul_le_mul (hst.trans h1.le) h2 (by positivity) (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ V / 256 := h3.trans h8.le
      _ ≤ T / 256 * (1 / 2 : ℝ) ^ V := by nlinarith

/-- A relative width of at most `1` as an absolute one. -/
theorem LEncl.toA_one {a : Encl} {x lam : ℝ} (h : LEncl a x lam) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    AEncl a x (2 * (x * lam)) := by
  obtain ⟨l, u, hl, hu, p, a₁, b₁, c₁⟩ := h
  refine ⟨l, u, hl, hu, a₁, b₁, ?_⟩
  have hexp : Real.exp lam ≤ 1 + 2 * lam := by
    have hc := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ 1) (by linarith : 0 ≤ 1 - lam) h0 (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hc
    nlinarith [Real.exp_one_lt_d9]
  have h2 : u ≤ l * (1 + 2 * lam) := c₁.trans (mul_le_mul_of_nonneg_left hexp p.le)
  nlinarith [mul_le_mul_of_nonneg_right a₁ h0]

theorem two_le_seriesPrec (V : ℕ) (s : AzBigExpFloat) : 2 ≤ seriesPrec V s := le_trans (by omega) (le_seriesPrec V s)

/-- The next power encloses. -/
theorem IsEnclPos.mul_seriesPrec {V : ℕ} {s : AzBigExpFloat} {p inv2 : Encl} {x i2 : ℝ} (hp : IsEnclPos p x) (hi : IsEnclPos inv2 i2) :
    IsEnclPos (Encl.mul (seriesPrec V s) p (Encl.add (seriesPrec V s) inv2 (Encl.exact zero))) (x * i2) := by
  have hW' := two_le_seriesPrec V s
  have : NeZero (seriesPrec V s) := ⟨by omega⟩
  have h0 : IsEncl0 (Encl.exact zero) 0 := by
    have h : zero.toVal = some ((0 : ℝ) : EReal) := by rw [toVal_zero, EReal.coe_zero]
    exact ⟨0, 0, h, h, le_rfl, le_rfl, le_rfl⟩
  have := hi.add hW' h0
  rw [add_zero] at this
  exact hp.mul hW' this

/-- **The loop encloses** a number enveloped by its terms, wherever it stops. -/
theorem altSumLoop_isEncl {V : ℕ} [NeZero V] {t q : ℕ → ℝ}
    {term : ℕ → ℕ → Encl → Encl} {μ i2 : ℝ} {inv2 : Encl} (hinv2 : IsEnclPos inv2 i2)
    (hq : ∀ k, 1 ≤ k → q (k + 1) = q k * i2) (tol : AzBigExpFloat)
    {M : ℕ} (hτ : ∀ W k p, 2 ≤ W → 1 ≤ k → k ≤ M → IsEnclPos p (q k) → IsEncl0 (term W k p) (t k))
    (hμ : ∀ k, 1 ≤ k → ∃ r : ℝ, μ = altPartial t k + r ∧ 0 ≤ (-1) ^ (k + 1) * r ∧ |r| ≤ t k) :
    ∀ (fuel W k : ℕ) (p acc : Encl), 2 ≤ W → 1 ≤ k → k + fuel ≤ M → IsEnclPos p (q k) →
      IsEncl acc (altPartial t k) → IsEncl (altSumLoop V term inv2 tol fuel W k p acc) μ
  | 0, W, k, p, acc, hW, hk, hkM, hp, hacc => by
    obtain ⟨r, h1, h2, h3⟩ := hμ k hk
    rw [altSumLoop]
    exact stirlingClose_spec hacc (hτ W k p hW hk (by omega) hp) h1 h2 h3
  | fuel + 1, W, k, p, acc, hW, hk, hkM, hp, hacc => by
    obtain ⟨r, h1, h2, h3⟩ := hμ k hk
    have hτk := hτ W k p hW hk (by omega) hp
    have hclose := stirlingClose_spec (V := V) hacc hτk h1 h2 h3
    rw [altSumLoop]
    dsimp only
    by_cases hstop : le (term W k p).2 tol = true
    · simpa only [hstop, ↓reduceIte] using hclose
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
      have hW' := two_le_seriesPrec V (term W k p).2
      have hp' := hp.mul_seriesPrec (V := V) (s := (term W k p).2) hinv2
      rw [← hq k hk] at hp'
      refine altSumLoop_isEncl hinv2 hq tol hτ hμ fuel _ (k + 1) _ _ hW' (by omega) (by omega) hp' ?_
      rw [altPartial_succ hk]
      split_ifs with hodd
      · rw [(Nat.even_iff.mpr (by omega : (k + 1) % 2 = 0)).neg_one_pow, one_mul]
        exact hacc.add hτk.encloses
      · rw [(Nat.odd_iff.mpr (by omega : (k + 1) % 2 = 1)).neg_one_pow, neg_one_mul, ← sub_eq_add_neg]
        exact hacc.sub hτk.encloses

/-- Closing the series, with the width. -/
theorem stirlingClose_width [NeZero V] {k : ℕ} {acc τ : Encl} {S r μ ε th B : ℝ}
    (hacc : AEncl acc S ε) (hτ : τ.2.toVal = some (th : EReal)) (hμ : μ = S + r)
    (hsign : 0 ≤ (-1) ^ (k + 1) * r) (habs : |r| ≤ th) (hB : |S| + ε + th ≤ B) :
    AEncl (if k % 2 = 1 then (acc.1, (addPrecRound acc.2 τ.2 V .Ceiling).1)
      else ((subPrecRound acc.1 τ.2 V .Floor).1, acc.2)) μ
      (ε + th + 2 * B * (1 / 2 : ℝ) ^ V) := by
  obtain ⟨l, h, hl, hh, h1, h2, h3⟩ := hacc
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V := by positivity
  have hS := abs_le.mp (le_refl |S|)
  have hr := abs_le.mp habs
  have hth0 : 0 ≤ th := (abs_nonneg r).trans habs
  split_ifs with hk
  · rw [(Nat.even_iff.mpr (by omega : (k + 1) % 2 = 0)).neg_one_pow, one_mul] at hsign
    obtain ⟨u, hu, hu1, hu2⟩ := addCeiling_abs hh hτ V
    have hb : |h + th| ≤ B := by
      rw [abs_le]
      constructor <;> linarith
    refine ⟨l, u, hl, hu, by linarith, by linarith, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right hb hu0]
  · rw [(Nat.odd_iff.mpr (by omega : (k + 1) % 2 = 1)).neg_one_pow] at hsign
    obtain ⟨u, hu, hu1, hu2⟩ := subFloor_abs hl hτ V
    have hb : |l - th| ≤ B := by
      rw [abs_le]
      constructor <;> linarith
    refine ⟨u, h, hu, hh, by linarith, by linarith, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right hb hu0]

section
variable {V : ℕ} {M : ℕ} {t : ℕ → ℝ} {T B : ℝ}

theorem abs_altPartial_le (hpos : ∀ k, 1 ≤ k → k ≤ M → 0 < t k)
    (hterm : ∀ k, 1 ≤ k → k ≤ M → t k ≤ T) {k : ℕ} (hk : k - 1 ≤ M) :
    |altPartial t k| ≤ (k - 1 : ℕ) * T := by
  unfold altPartial
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ range (k - 1), |(-1 : ℝ) ^ (i + 1 + 1) * t (i + 1)|
      ≤ ∑ _i ∈ range (k - 1), T :=
        sum_le_sum fun i hi => by
          have hi' := mem_range.mp hi
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_pos (hpos (i + 1) (by omega) (by omega))]
          exact hterm (i + 1) (by omega) (by omega)
    _ = (k - 1 : ℕ) * T := by rw [sum_const, card_range, nsmul_eq_mul]

/-- Adding a term to the partial sum. -/
theorem altAcc_width [NeZero V] {k : ℕ} (hk : 1 ≤ k) {acc τ : Encl} {ε εt : ℝ}
    (htk0 : 0 < t k) (hacc : AEncl acc (altPartial t k) ε) (hτ : AEncl τ (t k) εt)
    (htk : t k ≤ T) (hεt : εt ≤ T) (hmag : |altPartial t k| + ε + 2 * T ≤ B) :
    AEncl (if k % 2 = 1 then Encl.add V acc τ else Encl.sub V acc τ) (altPartial t (k + 1))
      (ε + εt + 4 * B * (1 / 2 : ℝ) ^ V) := by
  rw [altPartial_succ hk]
  split_ifs with hodd
  · rw [(Nat.even_iff.mpr (by omega : (k + 1) % 2 = 0)).neg_one_pow, one_mul]
    refine hacc.add (w := V) hτ (B := B) ?_
    have h1 := abs_add_le (altPartial t k) (t k)
    rw [abs_of_pos htk0] at h1
    linarith
  · have e : altPartial t k + (-1) ^ (k + 1) * t k = altPartial t k - t k := by
      rw [(Nat.odd_iff.mpr (by omega : (k + 1) % 2 = 1)).neg_one_pow]
      ring
    rw [e]
    refine hacc.sub (w := V) hτ (B := B) ?_
    have h1 := abs_sub (altPartial t k) (t k)
    rw [abs_of_pos htk0] at h1
    linarith

end

/-! ### The state of a sum whose terms lose precision -/

/-- What holds of the power `p` of the term `k`, made at precision `W`, in a sum at precision `V`: the
relative width of `p` is small, and so is its product with the term, as if every step had been
made at precision `V` (`ξ` counts the widths of those steps). -/
def SeriesState (V : ℕ) (t q : ℕ → ℝ) (T : ℝ) (k W : ℕ) (p : Encl) (ξ : ℝ) : Prop :=
  min (V + 8) (V.log2 + 32) ≤ W ∧ t k * (1 / 2 : ℝ) ^ W ≤ T / 256 * (1 / 2 : ℝ) ^ V ∧ 0 ≤ ξ ∧
    ∃ lam, LEncl p (q k) lam ∧ 0 ≤ lam ∧ lam ≤ ξ + (k - 1 : ℕ) * (12 * (1 / 2 : ℝ) ^ (V.log2 + 32)) ∧ t k * lam ≤ T * ξ

theorem seriesPrec_bounds {V M : ℕ} (hV : 64 ≤ V) (hMV : M ≤ V) :
    (∀ W, min (V + 8) (V.log2 + 32) ≤ W → (1 / 2 : ℝ) ^ W ≤ (1 / 2 : ℝ) ^ (V.log2 + 32)) ∧
      (M : ℝ) * (1 / 2 : ℝ) ^ (V.log2 + 32) ≤ 1 / 2 ^ 31 ∧ (1 / 2 : ℝ) ^ (V.log2 + 32) ≤ 1 / 2 ^ 32 := by
  have hlogV : V.log2 + 24 ≤ V := by
    have h2 := Nat.log2_self_le (n := V) (by omega)
    by_contra hcon
    push Not at hcon
    have h6 : 6 ≤ V.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
    have : ∀ n : ℕ, 6 ≤ n → n + 24 < 2 ^ n := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n hn ih => rw [pow_succ]; omega
    have := this _ h6
    omega
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (1 / 2 : ℝ) ^ (V.log2 + 32) := ⟨_, rfl⟩
  have hv0 : 0 < v := by rw [hv]; positivity
  refine ⟨fun W hW => pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega), ?_, ?_⟩
  · rw [← hv]
    have h1 : (M : ℝ) ≤ 2 * 2 ^ V.log2 := by
      have := Nat.lt_log2_self (n := V)
      have h : M ≤ 2 ^ (V.log2 + 1) := by omega
      have h' : (M : ℝ) ≤ 2 ^ (V.log2 + 1) := by exact_mod_cast h
      rwa [pow_succ, mul_comm] at h'
    have h2 : v * 2 ^ V.log2 = 1 / 2 ^ 32 := by
      rw [hv, pow_add, mul_right_comm, ← mul_pow]; norm_num
    calc (M : ℝ) * v ≤ 2 * 2 ^ V.log2 * v := mul_le_mul_of_nonneg_right h1 hv0.le
      _ = 2 * (v * 2 ^ V.log2) := by ring
      _ = _ := by rw [h2]; norm_num
  · rw [← one_div_pow]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

/-- The first term, at precision `V + 8`. -/
theorem SeriesState.first {V : ℕ} {t q : ℕ → ℝ} {T ξ : ℝ} {p : Encl} (hp : LEncl p (q 1) ξ) (hξ : 0 ≤ ξ) (ht : t 1 ≤ T) :
    SeriesState V t q T 1 (V + 8) p ξ := by
  have h8 : (1 / 2 : ℝ) ^ (V + 8) = (1 / 2 : ℝ) ^ V / 256 := by rw [pow_add]; norm_num; ring
  refine ⟨min_le_left _ _, ?_, hξ, ξ, hp, hξ, by simp, mul_le_mul_of_nonneg_right ht hξ⟩
  rw [h8]
  calc t 1 * ((1 / 2 : ℝ) ^ V / 256) ≤ T * ((1 / 2 : ℝ) ^ V / 256) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by ring

variable {V : ℕ} {M : ℕ} {t q : ℕ → ℝ} {term : ℕ → ℕ → Encl → Encl} {T B Lam c μ i2 : ℝ}

/-- The width of the term. -/
theorem SeriesState.term_lencl (hV : 64 ≤ V) (hMV : M ≤ V) {k W : ℕ} (hkM : k ≤ M) {p : Encl} {ξ : ℝ} (h : SeriesState V t q T k W p ξ)
    (hT : 0 ≤ T) (hc : 0 ≤ c) (hc' : c ≤ 2 ^ 20)
    (hτ : ∀ W k p lam, (1 / 2 : ℝ) ^ W ≤ 1 / 8 → 1 ≤ k → k ≤ M → LEncl p (q k) lam →
      LEncl (term W k p) (t k) (lam + c * (1 / 2 : ℝ) ^ W)) (hk : 1 ≤ k) :
    ∃ l, LEncl (term W k p) (t k) l ∧ 0 ≤ l ∧ l ≤ ξ + 1 / 1000 ∧ t k * l ≤ T * (ξ + c * (1 / 2 : ℝ) ^ V) := by
  obtain ⟨hW, htW, hξ, lam, hp, h0, hl, htl⟩ := h
  obtain ⟨b1, b2, b3⟩ := seriesPrec_bounds hV hMV
  have hWu := b1 W hW
  have hWu0 : (0 : ℝ) < (1 / 2 : ℝ) ^ W := by positivity
  have hkM' : ((k - 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : k - 1 ≤ M)
  have hkv := mul_le_mul_of_nonneg_right hkM' (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (V.log2 + 32))
  have hcW : c * (1 / 2 : ℝ) ^ W ≤ 2 ^ 20 * (1 / 2 ^ 32) := mul_le_mul hc' (hWu.trans b3) hWu0.le (by positivity)
  refine ⟨_, hτ W k p lam (by norm_num at b3; linarith) hk hkM hp, by positivity, ?_, ?_⟩
  · norm_num at b2 hcW
    linarith
  · have h2 := mul_le_mul_of_nonneg_left htW hc
    have h3 : 0 ≤ T * (c * (1 / 2 : ℝ) ^ V) := by positivity
    have e : c * (T / 256 * (1 / 2 : ℝ) ^ V) = T * (c * (1 / 2 : ℝ) ^ V) / 256 := by ring
    rw [e] at h2
    rw [mul_add, mul_add]
    linarith

/-- The next power, at the precision that the term gives. -/
theorem SeriesState.next (hV : 64 ≤ V) {k W : ℕ} {p : Encl} {ξ : ℝ} (h : SeriesState V t q T k W p ξ) (hk : 1 ≤ k)
    (hT : 1 ≤ T) (htT : t k ≤ T) (hm : t (k + 1) ≤ t k) {inv2 : Encl} {lam₂ : ℝ}
    (hinv2 : LEncl inv2 i2 lam₂) (hlam₂ : 0 ≤ lam₂) (hq : q (k + 1) = q k * i2)
    {s : AzBigExpFloat} {sv : ℝ} (hs : s.toVal = some (sv : EReal)) (hts : t k ≤ sv) :
    SeriesState V t q T (k + 1) (seriesPrec V s) (Encl.mul (seriesPrec V s) p (Encl.add (seriesPrec V s) inv2 (Encl.exact zero)))
      (ξ + (lam₂ + 6 * (1 / 2 : ℝ) ^ V)) := by
  obtain ⟨hW, htW, hξ, lam, hp, h0, hl, htl⟩ := h
  obtain ⟨b1, -, b3⟩ := seriesPrec_bounds hV (Nat.zero_le V)
  obtain ⟨W', hW'def⟩ : ∃ W', W' = seriesPrec V s := ⟨_, rfl⟩
  rw [← hW'def]
  have hW' : min (V + 8) (V.log2 + 32) ≤ W' := by rw [hW'def]; exact le_seriesPrec V _
  have : NeZero W' := ⟨by omega⟩
  have hu0 : (0 : ℝ) < (1 / 2 : ℝ) ^ V := by positivity
  have hWu := b1 W' hW'
  have hW8 : (1 / 2 : ℝ) ^ W' ≤ 1 / 8 := by norm_num at b3; linarith
  have htW' : t (k + 1) * (1 / 2 : ℝ) ^ W' ≤ T / 256 * (1 / 2 : ℝ) ^ V := by
    rw [hW'def]; exact seriesPrec_spec hs hT (hm.trans htT) (hm.trans hts)
  have hz : zero.toVal = some ((0 : ℝ) : EReal) := by rw [toVal_zero, EReal.coe_zero]
  have hr := hinv2.add_exact (w := W') (b := Encl.exact zero) hW8 hlam₂ hz hz le_rfl
  rw [add_zero] at hr
  have hk1 : ((k + 1 - 1 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
    rw [show k + 1 - 1 = (k - 1) + 1 by omega]; push_cast; ring
  refine ⟨hW', htW', by positivity, lam + lam₂ + 12 * (1 / 2 : ℝ) ^ W', ?_, by positivity, ?_, ?_⟩
  · rw [hq]
    exact (hp.mul hW8 hr).mono (le_of_eq (by ring))
  · rw [hk1]; linarith
  · have a1 : t (k + 1) * lam ≤ T * ξ := (mul_le_mul_of_nonneg_right hm h0).trans htl
    have a2 : t (k + 1) * lam₂ ≤ T * lam₂ := mul_le_mul_of_nonneg_right (hm.trans htT) hlam₂
    have a3 : 0 ≤ T * (1 / 2 : ℝ) ^ V := by positivity
    have e : t (k + 1) * (lam + lam₂ + 12 * (1 / 2 : ℝ) ^ W')
        = t (k + 1) * lam + t (k + 1) * lam₂ + 12 * (t (k + 1) * (1 / 2 : ℝ) ^ W') := by ring
    rw [e, mul_add, mul_add]
    linarith

/-- What a term of relative width `l ≤ 2/3`, `t l ≤ T Λ`, gives at one step of a sum. -/
theorem altTerm_facts {k : ℕ} {τ : Encl} {l ε : ℝ} (hL : LEncl τ (t k) l) (hl0 : 0 ≤ l) (hl : l ≤ 2 / 3) (htl : t k * l ≤ T * Lam)
    (hT0 : 0 ≤ T) (hLam0 : 0 ≤ Lam) (hLam : Lam ≤ 1 / 2) (hpos : ∀ k, 1 ≤ k → k ≤ M → 0 < t k) (hterm : ∀ k, 1 ≤ k → k ≤ M → t k ≤ T)
    (hBu : 4 * B * (1 / 2 : ℝ) ^ V ≤ 1) (hB : M * (T + 2 * T * Lam + 1) + 2 * T + 1 ≤ B) (hkM : k ≤ M)
    (hε : ε ≤ (k - 1 : ℕ) * (2 * T * Lam + 4 * B * (1 / 2 : ℝ) ^ V)) :
    0 ≤ 2 * T * Lam + 4 * B * (1 / 2 : ℝ) ^ V ∧ 2 * T * Lam ≤ T ∧
      (∃ th : ℝ, τ.2.toVal = some (th : EReal) ∧ t k ≤ th ∧ th ≤ 2 * t k) ∧
      AEncl τ (t k) (2 * T * Lam) ∧ |altPartial t k| + ε + 2 * T ≤ B := by
  have hu0 : (0 : ℝ) < (1 / 2 : ℝ) ^ V := by positivity
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hTL0 : 0 ≤ T * Lam := mul_nonneg hT0 hLam0
  have hTL : 2 * T * Lam ≤ T := by nlinarith
  have hB0 : 0 ≤ B := by
    have := mul_nonneg hM0 (by linarith : (0 : ℝ) ≤ T + 2 * T * Lam + 1)
    linarith
  have hD0 : 0 ≤ 2 * T * Lam + 4 * B * (1 / 2 : ℝ) ^ V := by
    have := mul_nonneg hB0 hu0.le
    linarith
  refine ⟨hD0, hTL, ?_, (hL.toA_one hl0 (by linarith)).mono (by linarith), ?_⟩
  · have htk0 := hL.pos
    obtain ⟨tl, th, htl, hth, p0, a1, b1, c1⟩ := hL
    refine ⟨th, hth, b1, ?_⟩
    have hexp : Real.exp l ≤ 2 := by
      rw [← Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.log_two_gt_d9]
    calc th ≤ tl * Real.exp l := c1
      _ ≤ t k * 2 := mul_le_mul a1 hexp (Real.exp_pos _).le htk0.le
      _ = _ := by ring
  · have hkM' : ((k - 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : k - 1 ≤ M)
    have hsum := abs_altPartial_le hpos hterm (k := k) (by omega)
    have e1 : ((k - 1 : ℕ) : ℝ) * T ≤ M * T := mul_le_mul_of_nonneg_right hkM' hT0
    have e2 : ((k - 1 : ℕ) : ℝ) * (2 * T * Lam + 4 * B * (1 / 2 : ℝ) ^ V)
        ≤ M * (2 * T * Lam + 1) := mul_le_mul hkM' (by linarith) hD0 hM0
    linarith

/-- **The width of an alternating series summed on enclosures**, with the precision of a term taken
from the size of the one before it (`seriesPrec`).  `Λ ≤ 1/2` bounds the relative widths that the terms would have at
precision `V`, `T ≥ 1` the terms themselves, `B` the magnitudes; every term added costs `2TΛ + 4Bu`, and
the closing term is below `tol` or is the last one, of index `M`.  The terms have to decrease (`hmono`). -/
theorem altSumLoop_width [NeZero V] (hV : 64 ≤ V) (hMV : M ≤ V) {inv2 : Encl} {lam₂ : ℝ}
    (hinv2 : LEncl inv2 i2 lam₂) (hlam₂ : 0 ≤ lam₂) (hq : ∀ k, 1 ≤ k → q (k + 1) = q k * i2) {tol : AzBigExpFloat} {tolv : ℝ}
    (htol : tol.toVal = some (tolv : EReal)) (hLam : Lam ≤ 1 / 2) (hT1 : 1 ≤ T) (hc : 0 ≤ c) (hc' : c ≤ 2 ^ 20)
    (hpos : ∀ k, 1 ≤ k → k ≤ M → 0 < t k) (hterm : ∀ k, 1 ≤ k → k ≤ M → t k ≤ T)
    (hmono : ∀ k, 1 ≤ k → k + 1 ≤ M → t (k + 1) ≤ t k)
    (hτ : ∀ W k p lam, (1 / 2 : ℝ) ^ W ≤ 1 / 8 → 1 ≤ k → k ≤ M → LEncl p (q k) lam →
      LEncl (term W k p) (t k) (lam + c * (1 / 2 : ℝ) ^ W))
    (hμ : ∀ k, 1 ≤ k → k ≤ M → ∃ r : ℝ, μ = altPartial t k + r ∧ 0 ≤ (-1) ^ (k + 1) * r ∧
      |r| ≤ t k)
    (hBu : 4 * B * (1 / 2 : ℝ) ^ V ≤ 1)
    (hB : M * (T + 2 * T * Lam + 1) + 2 * T + 1 ≤ B) :
    ∀ (fuel W k : ℕ) (p acc : Encl) (ξ ε : ℝ), 1 ≤ k → k + fuel = M → SeriesState V t q T k W p ξ →
      ξ + fuel * (lam₂ + 6 * (1 / 2 : ℝ) ^ V) + c * (1 / 2 : ℝ) ^ V ≤ Lam →
      AEncl acc (altPartial t k) ε →
      ε ≤ (k - 1 : ℕ) * (2 * T * Lam + 4 * B * (1 / 2 : ℝ) ^ V) →
      AEncl (altSumLoop V term inv2 tol fuel W k p acc) μ
        (ε + fuel * (2 * T * Lam + 4 * B * (1 / 2 : ℝ) ^ V)
          + max tolv (2 * t M) + 2 * B * (1 / 2 : ℝ) ^ V) := by
  have hu0 : (0 : ℝ) < (1 / 2 : ℝ) ^ V := by positivity
  have hT0 : 0 ≤ T := by linarith
  have step : ∀ (fuel W k : ℕ) (p : Encl) (ξ ε : ℝ), 1 ≤ k → k + fuel = M → SeriesState V t q T k W p ξ →
      ξ + fuel * (lam₂ + 6 * (1 / 2 : ℝ) ^ V) + c * (1 / 2 : ℝ) ^ V ≤ Lam →
      ε ≤ (k - 1 : ℕ) * (2 * T * Lam + 4 * B * (1 / 2 : ℝ) ^ V) →
      0 ≤ 2 * T * Lam + 4 * B * (1 / 2 : ℝ) ^ V ∧ 2 * T * Lam ≤ T ∧
      (∃ th : ℝ, (term W k p).2.toVal = some (th : EReal) ∧ t k ≤ th ∧ th ≤ 2 * t k) ∧
      AEncl (term W k p) (t k) (2 * T * Lam) ∧ |altPartial t k| + ε + 2 * T ≤ B := by
    intro fuel W k p ξ ε hk hkM hs hξL hε
    have hξ := hs.2.2.1
    have hcu : 0 ≤ c * (1 / 2 : ℝ) ^ V := by positivity
    have hf : 0 ≤ (fuel : ℝ) * (lam₂ + 6 * (1 / 2 : ℝ) ^ V) := by positivity
    obtain ⟨l, h1, h2, h3, h4⟩ := hs.term_lencl hV hMV (by omega) hT0 hc hc' hτ hk
    exact altTerm_facts h1 h2 (by linarith) (h4.trans (mul_le_mul_of_nonneg_left (by linarith) hT0)) hT0 (by linarith) hLam
      hpos hterm hBu hB (by omega) hε
  intro fuel
  induction fuel with
  | zero =>
    intro W k p acc ξ ε hk hkM hs hξL hacc hε
    obtain ⟨hD0, hTL, ⟨th, hth, hth1, hth2⟩, hτA, hmag⟩ := step 0 W k p ξ ε hk hkM hs hξL hε
    have hkM' : k = M := by omega
    obtain ⟨r, hμr, hsign, habs⟩ := hμ k hk (by omega)
    rw [altSumLoop]
    have htkT := hterm k hk (by omega)
    refine (stirlingClose_width (V := V) hacc hth hμr hsign (habs.trans hth1) (B := B) (by linarith)).mono ?_
    have : th ≤ max tolv (2 * t M) := by
      rw [← hkM']
      exact hth2.trans (le_max_right _ _)
    simp only [Nat.cast_zero, zero_mul, add_zero]
    linarith
  | succ fuel ih =>
    intro W k p acc ξ ε hk hkM hs hξL hacc hε
    obtain ⟨hD0, hTL, ⟨th, hth, hth1, hth2⟩, hτA, hmag⟩ := step (fuel + 1) W k p ξ ε hk hkM hs hξL hε
    have htkT := hterm k hk (by omega)
    rw [altSumLoop]
    dsimp only
    by_cases hstop : le (term W k p).2 tol = true
    · simp only [hstop, ↓reduceIte]
      have hthtol : th ≤ tolv := (le_eq_true_iff hth htol).mp hstop
      obtain ⟨r, hμr, hsign, habs⟩ := hμ k hk (by omega)
      refine (stirlingClose_width (V := V) hacc hth hμr hsign (habs.trans hth1) (B := B) (by linarith)).mono ?_
      have h1 : th ≤ max tolv (2 * t M) := hthtol.trans (le_max_left _ _)
      have h2 : (0 : ℝ) ≤ ((fuel + 1 : ℕ) : ℝ) * (2 * T * Lam + 4 * B * (1 / 2 : ℝ) ^ V) :=
        mul_nonneg (Nat.cast_nonneg _) hD0
      linarith
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
      have hs' := hs.next hV hk hT1 htkT (hmono k hk (by omega)) hinv2 hlam₂ (hq k hk) hth hth1
      have hacc' := altAcc_width (V := V) hk (hpos k hk (by omega)) hacc hτA htkT hTL hmag
      refine (ih _ (k + 1) _ _ _ _ (by omega) (by omega) hs' (by push_cast at hξL; linarith) hacc' ?_).mono (le_of_eq ?_)
      · rw [show k + 1 - 1 = (k - 1) + 1 by omega]; push_cast; linarith
      · push_cast
        ring

/-! ### A sum on a table of terms -/

/-- **The loop on a table encloses** a number enveloped by its terms. -/
theorem altTableLoop_isEncl {V : ℕ} [NeZero V] {t : ℕ → ℝ} {term : ℕ → Encl} {μ : ℝ} (tol : AzBigExpFloat) {M : ℕ}
    (hτ : ∀ k, 1 ≤ k → k ≤ M → IsEncl0 (term k) (t k))
    (hμ : ∀ k, 1 ≤ k → ∃ r : ℝ, μ = altPartial t k + r ∧ 0 ≤ (-1) ^ (k + 1) * r ∧ |r| ≤ t k) :
    ∀ (fuel k : ℕ) (acc : Encl), 1 ≤ k → k + fuel ≤ M → IsEncl acc (altPartial t k) → IsEncl (altTableLoop V term tol fuel k acc) μ
  | 0, k, acc, hk, hkM, hacc => by
    obtain ⟨r, h1, h2, h3⟩ := hμ k hk
    rw [altTableLoop]
    exact stirlingClose_spec hacc (hτ k hk (by omega)) h1 h2 h3
  | fuel + 1, k, acc, hk, hkM, hacc => by
    obtain ⟨r, h1, h2, h3⟩ := hμ k hk
    have hτk := hτ k hk (by omega)
    rw [altTableLoop]
    by_cases hstop : le (term k).2 tol = true
    · simpa only [hstop, ↓reduceIte] using stirlingClose_spec (V := V) hacc hτk h1 h2 h3
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
      refine altTableLoop_isEncl tol hτ hμ fuel (k + 1) _ (by omega) (by omega) ?_
      rw [altPartial_succ hk]
      split_ifs with hodd
      · rw [(Nat.even_iff.mpr (by omega : (k + 1) % 2 = 0)).neg_one_pow, one_mul]
        exact hacc.add hτk.encloses
      · rw [(Nat.odd_iff.mpr (by omega : (k + 1) % 2 = 1)).neg_one_pow, neg_one_mul, ← sub_eq_add_neg]
        exact hacc.sub hτk.encloses

/-- **The width of an alternating sum on a table of terms**, each with a relative width `l`, `t l ≤ T Λ`. -/
theorem altTableLoop_width [NeZero V] {term : ℕ → Encl} {tol : AzBigExpFloat} {tolv : ℝ}
    (htol : tol.toVal = some (tolv : EReal)) (hLam0 : 0 ≤ Lam) (hLam : Lam ≤ 1 / 2) (hT0 : 0 ≤ T)
    (hpos : ∀ k, 1 ≤ k → k ≤ M → 0 < t k) (hterm : ∀ k, 1 ≤ k → k ≤ M → t k ≤ T)
    (hτ : ∀ k, 1 ≤ k → k ≤ M → ∃ l, LEncl (term k) (t k) l ∧ 0 ≤ l ∧ l ≤ 2 / 3 ∧ t k * l ≤ T * Lam)
    (hμ : ∀ k, 1 ≤ k → k ≤ M → ∃ r : ℝ, μ = altPartial t k + r ∧ 0 ≤ (-1) ^ (k + 1) * r ∧ |r| ≤ t k)
    (hBu : 4 * B * (1 / 2 : ℝ) ^ V ≤ 1) (hB : M * (T + 2 * T * Lam + 1) + 2 * T + 1 ≤ B) :
    ∀ (fuel k : ℕ) (acc : Encl) (ε : ℝ), 1 ≤ k → k + fuel = M → AEncl acc (altPartial t k) ε →
      ε ≤ (k - 1 : ℕ) * (2 * T * Lam + 4 * B * (1 / 2 : ℝ) ^ V) →
      AEncl (altTableLoop V term tol fuel k acc) μ
        (ε + fuel * (2 * T * Lam + 4 * B * (1 / 2 : ℝ) ^ V) + max tolv (2 * t M) + 2 * B * (1 / 2 : ℝ) ^ V) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k acc ε hk hkM hacc hε
    obtain ⟨l, h1, h2, h3, h4⟩ := hτ k hk (by omega)
    obtain ⟨hD0, hTL, ⟨th, hth, hth1, hth2⟩, hτA, hmag⟩ := altTerm_facts h1 h2 h3 h4 hT0 hLam0 hLam hpos hterm hBu hB (by omega) hε
    have hkM' : k = M := by omega
    obtain ⟨r, hμr, hsign, habs⟩ := hμ k hk (by omega)
    rw [altTableLoop]
    have htkT := hterm k hk (by omega)
    refine (stirlingClose_width (V := V) hacc hth hμr hsign (habs.trans hth1) (B := B) (by linarith)).mono ?_
    have : th ≤ max tolv (2 * t M) := by
      rw [← hkM']
      exact hth2.trans (le_max_right _ _)
    simp only [Nat.cast_zero, zero_mul, add_zero]
    linarith
  | succ fuel ih =>
    intro k acc ε hk hkM hacc hε
    obtain ⟨l, h1, h2, h3, h4⟩ := hτ k hk (by omega)
    obtain ⟨hD0, hTL, ⟨th, hth, hth1, hth2⟩, hτA, hmag⟩ := altTerm_facts h1 h2 h3 h4 hT0 hLam0 hLam hpos hterm hBu hB (by omega) hε
    have htkT := hterm k hk (by omega)
    rw [altTableLoop]
    by_cases hstop : le (term k).2 tol = true
    · simp only [hstop, ↓reduceIte]
      have hthtol : th ≤ tolv := (le_eq_true_iff hth htol).mp hstop
      obtain ⟨r, hμr, hsign, habs⟩ := hμ k hk (by omega)
      refine (stirlingClose_width (V := V) hacc hth hμr hsign (habs.trans hth1) (B := B) (by linarith)).mono ?_
      have h1 : th ≤ max tolv (2 * t M) := hthtol.trans (le_max_left _ _)
      have h2 : (0 : ℝ) ≤ ((fuel + 1 : ℕ) : ℝ) * (2 * T * Lam + 4 * B * (1 / 2 : ℝ) ^ V) :=
        mul_nonneg (Nat.cast_nonneg _) hD0
      linarith
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
      have hacc' := altAcc_width (V := V) hk (hpos k hk (by omega)) hacc hτA htkT hTL hmag
      refine (ih (k + 1) _ _ (by omega) (by omega) hacc' ?_).mono (le_of_eq ?_)
      · rw [show k + 1 - 1 = (k - 1) + 1 by omega]; push_cast; linarith
      · push_cast
        ring

end Azurite.AzBigExpFloat
