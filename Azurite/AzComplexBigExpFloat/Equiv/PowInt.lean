/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.PowInt
public import Azurite.AzComplexBigExpFloat.Equiv.Arith
public import Azurite.AzComplexBigExpFloat.Equiv.ExpSeries
public import Azurite.AzBigExpFloat.Equiv.SumQuot
public import Azurite.AzBigExpFloat.Equiv.PowInt
public import Azurite.AzNat.Equiv.Pow

@[expose] public section

/-!
# Correctness of the integer powers of an `AzComplexBigExpFloat`

`powIntSumPrecRound_eq_roundC`: for a finite `z`, and `z ≠ 0` if `n < 0`, the result is `z ^ n` with the two
parts correctly rounded, independently, in every pair of precisions and modes.
-/

namespace Azurite

open AzBigExpFloat

theorem AzBigExpFloat.exactPowBin_spec {x : AzBigExpFloat} (hx : x.isFinite = true) (k : ℕ) :
    (x.exactPowBin k).toVal = some ((fval x ^ k : ℝ) : EReal) := by
  unfold exactPowBin
  split_ifs with h0
  · rw [h0, pow_zero, toVal_one']
  split
  · next s e q m hv =>
    have hm : m ≠ 0 := AzBigExpFloat.ne_zero_of_size_pos (by
    rw [hv.size_eq]; exact lt_of_lt_of_le hv.pos (AzBigExpFloat.le_alignedBits q))
    have h1 := toNat_eq_shiftRight_trailingZeros_mul m hm
    dsimp only
    generalize m.trailingZeros.getD 0 = c at h1 ⊢
    generalize m.shiftRight c = o at h1 ⊢
    have hr := toVal_shiftLeft_of_toVal (toVal_ofAzNat (o.pow k))
      ((e - (AzNat.ofNat m.size).toAzInt + (AzNat.ofNat c).toAzInt) * (AzNat.ofNat k).toAzInt)
    rw [AzNat.toNat_pow, AzInt.toInt_mul, AzInt.toInt_add, AzInt.toInt_sub, AzNat.toInt_toAzInt, AzNat.toInt_toAzInt,
      AzNat.toInt_toAzInt, AzNat.toNat_ofNat, AzNat.toNat_ofNat, AzNat.toNat_ofNat] at hr
    have hf : fval (finite s e q m hv)
        = (if s then 1 else -1) * (o.toNat * (2 : ℝ) ^ (e.toInt - (m.size : ℤ) + (c : ℤ))) := by
      show finiteVal s e m = _
      unfold finiteVal
      rw [zpow_add₀ two_ne_zero, zpow_natCast]
      have h3 : (m.toNat : ℝ) = o.toNat * 2 ^ c := by exact_mod_cast h1
      rw [h3]; ring
    have hk : ((o.toNat ^ k : ℕ) : ℝ) * (2 : ℝ) ^ ((e.toInt - (m.size : ℤ) + (c : ℤ)) * (k : ℤ))
        = (o.toNat * (2 : ℝ) ^ (e.toInt - (m.size : ℤ) + (c : ℤ))) ^ k := by
      rw [mul_pow, zpow_mul, zpow_natCast]; push_cast; rfl
    rw [hk] at hr
    rw [hf, mul_pow]
    split_ifs with h2 h3 h3
    · rw [hr, one_pow, one_mul]
    · have h4 : k % 2 = 0 := by simpa [h3] using h2
      rw [hr, (Nat.even_iff.mpr h4).neg_one_pow, one_mul]
    · simp [h3] at h2
    · have h4 : k % 2 = 1 := by simp [h3] at h2; omega
      rw [toVal_neg_of_coe hr, (Nat.odd_iff.mpr h4).neg_one_pow, neg_one_mul]
  · next hx' =>
    cases x with
    | nan => simp [isFinite] at hx
    | infinity s => simp [isFinite] at hx
    | zero => rw [toVal_zero, show fval zero = 0 from rfl, zero_pow h0, EReal.coe_zero]
    | finite s e q m hv => exact absurd rfl (hx' s e q m hv)

namespace AzComplexBigExpFloat

variable {a b : AzBigExpFloat} (ha : a.isFinite = true) (hb : b.isFinite = true) (n : ℕ)
include ha hb

theorem binomialTermsFrom_spec (σ : ℕ → ℤ) (hσ : ∀ k, σ k = 0 ∨ σ k = 1 ∨ σ k = -1) (f : ℕ) :
    ∀ (k : ℕ) (c : AzNat) (B : AzBigExpFloat), c.toNat = n.choose k →
      B.toVal = some ((fval b ^ k : ℝ) : EReal) →
      AllFinite (binomialTermsFrom σ a b n f k c B) ∧ realSum (binomialTermsFrom σ a b n f k c B)
        = ∑ i ∈ Finset.range f, (σ (k + i) : ℝ)
          * ((n.choose (k + i) : ℝ) * (fval a ^ (n - (k + i)) * fval b ^ (k + i))) := by
  induction f with
  | zero => intro k c B _ _; exact ⟨fun x hx => by simp [binomialTermsFrom] at hx, by simp [binomialTermsFrom]⟩
  | succ f ih =>
    intro k c B hc hB
    have hc' : (c * AzNat.ofNat (n - k) / AzNat.ofNat (k + 1)).toNat = n.choose (k + 1) := by
      rw [AzNat.toNat_div, AzNat.toNat_mul, AzNat.toNat_ofNat, AzNat.toNat_ofNat, hc,
        ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]
    have hB' := toVal_exactMul_coe hB (toVal_of_isFinite hb)
    rw [← pow_succ] at hB'
    obtain ⟨h1, h2⟩ := ih (k + 1) _ _ hc' hB'
    have ht := toVal_exactMul_coe (toVal_ofAzNat c) (toVal_exactMul_coe (exactPowBin_spec ha (n - k)) hB)
    rw [hc] at ht
    have hterm : (if σ k = 0 then .zero
        else
          let t := exactMul (ofAzNat c) (exactMul (a.exactPowBin (n - k)) B)
          if σ k < 0 then -t else t : AzBigExpFloat).toVal
        = some (((σ k : ℝ) * ((n.choose k : ℝ) * (fval a ^ (n - k) * fval b ^ k)) : ℝ) : EReal) := by
      rcases hσ k with h | h | h
      · simp [h]
      · simp [h, ht]
      · simp [h, toVal_neg_of_coe ht]
    unfold binomialTermsFrom
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact isFinite_of_toVal_coe hterm
      · exact h1 x hx
    · rw [realSum_cons, fval_of_toVal_coe hterm, h2, Finset.sum_range_succ', add_comm]
      simp only [add_zero, add_assoc, add_comm 1]

omit ha hb in
theorem iPowSign_cases (im : Bool) (k : ℕ) :
    iPowSign im k = 0 ∨ iPowSign im k = 1 ∨ iPowSign im k = -1 := by
  unfold iPowSign; split_ifs <;> simp

omit ha hb in
theorem iPowSign_eq (im : Bool) (k : ℕ) :
    (iPowSign im k : ℝ) = if im then (Complex.I ^ k).im else (Complex.I ^ k).re := by
  rw [Complex.I_pow_eq_pow_mod k]
  unfold iPowSign
  have h4 : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [show k % 2 = k % 4 % 2 by omega]
  interval_cases k % 4 <;> cases im <;> simp [pow_succ]

theorem powTerms_spec (im : Bool) : AllFinite (powTerms im a b n) ∧ realSum (powTerms im a b n)
    = if im then (((fval a : ℂ) + fval b * Complex.I) ^ n).im
      else (((fval a : ℂ) + fval b * Complex.I) ^ n).re := by
  obtain ⟨h1, h2⟩ := binomialTermsFrom_spec ha hb n (iPowSign im) (iPowSign_cases im) (n + 1) 0 1 .one
    (by simp) (by rw [toVal_one', pow_zero])
  refine ⟨h1, ?_⟩
  unfold powTerms
  rw [h2, add_comm (fval a : ℂ), add_pow]
  have h : ∀ k : ℕ, (fval b * Complex.I : ℂ) ^ k * (fval a : ℂ) ^ (n - k) * (n.choose k : ℂ)
      = (((n.choose k : ℝ) * (fval a ^ (n - k) * fval b ^ k) : ℝ) : ℂ) * Complex.I ^ k := fun k => by
    rw [mul_pow]; push_cast; ring
  simp only [h, zero_add, iPowSign_eq, Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  cases im <;> exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem normPowTerms_spec : AllFinite (normPowTerms a b n) ∧ realSum (normPowTerms a b n)
    = (fval a * fval a + fval b * fval b) ^ n := by
  obtain ⟨h1, h2⟩ := binomialTermsFrom_spec (isFinite_exactMul ha ha) (isFinite_exactMul hb hb) n
    (fun _ => 1) (fun _ => Or.inr (Or.inl rfl)) (n + 1) 0 1 .one (by simp) (by rw [toVal_one', pow_zero])
  refine ⟨h1, ?_⟩
  unfold normPowTerms
  rw [h2, fval_exactMul ha ha, fval_exactMul hb hb, add_comm (fval a * fval a), add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [zero_add]; push_cast; ring

omit ha hb in
/-- **`z ^ n` is correctly rounded** for a finite `z` and an integer `n`, if `z ≠ 0` or `n ≥ 0`. -/
theorem powIntSumPrecRound_eq_roundC {z : AzComplexBigExpFloat} (hz : z.isFinite = true) (n : AzInt)
    (h0 : toComplex z ≠ 0 ∨ 0 ≤ n.toInt) (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode) :
    powIntSumPrecRound z n pRe pIm mRe mIm = roundC pRe pIm mRe mIm (toComplex z ^ n.toInt) := by
  obtain ⟨h1, h2⟩ := (isFinite_iff z).mp hz
  have hzv : toComplex z = (fval z.re : ℂ) + fval z.im * Complex.I := by
    apply Complex.ext <;> simp
  have hn : n.toInt = if n.sign then (n.abs.toNat : ℤ) else -(n.abs.toNat : ℤ) := rfl
  unfold powIntSumPrecRound
  dsimp only
  generalize hmn : n.abs.toNat = m at hn
  by_cases hs : n.sign = true
  · rw [ite_eq_left hs, hn, ite_eq_left hs, zpow_natCast, hzv, roundC_eq]
    obtain ⟨f1, r1⟩ := powTerms_spec h1 h2 m false
    obtain ⟨f2, r2⟩ := powTerms_spec h1 h2 m true
    rw [sumPrecRound_eq, sumPrecRound_eq, spec_sum_of_finite f1, spec_sum_of_finite f2, r1, r2]
    rfl
  · rw [ite_eq_right hs] at hn
    by_cases hz0 : toComplex z = 0
    · -- then `n = 0`, whose sign is positive
      exfalso
      have hm : m = 0 := by have := h0.resolve_left (not_not.mpr hz0); omega
      subst hm
      exact hs (n.zero_sign (AzNat.toNat_injective (by rw [hmn, AzNat.toNat_zero])))
    have hiz : z.isZero = false := by
      rw [← Bool.not_eq_true]
      intro h
      obtain ⟨a, b⟩ := of_decide_eq_true h
      exact hz0 (by apply Complex.ext <;> simp [a, b, show fval .zero = 0 from rfl])
    have h2' : (-z.im).isFinite = true := isFinite_of_toVal_coe (toVal_neg_of_coe (toVal_of_isFinite h2))
    have hneg : fval (-z.im) = -fval z.im := fval_of_toVal_coe (toVal_neg_of_coe (toVal_of_isFinite h2))
    obtain ⟨f1, r1⟩ := powTerms_spec h1 h2' m false
    obtain ⟨f2, r2⟩ := powTerms_spec h1 h2' m true
    obtain ⟨f3, r3⟩ := normPowTerms_spec h1 h2 m
    have hN : fval z.re * fval z.re + fval z.im * fval z.im = Complex.normSq (toComplex z) := by
      rw [Complex.normSq_apply]; rfl
    have hpos : 0 < realSum (normPowTerms z.re z.im m) := by
      rw [r3, hN]; exact pow_pos (Complex.normSq_pos.mpr hz0) m
    rw [ite_eq_right hs, hiz, ite_eq_right Bool.false_ne_true, sumQuotPrecRound_eq f1 f3 hpos,
      sumQuotPrecRound_eq f2 f3 hpos, r1, r2, r3, hN, hn, zpow_neg, zpow_natCast]
    have hconj : (fval z.re : ℂ) + fval (-z.im) * Complex.I = (starRingEnd ℂ) (toComplex z) := by
      rw [hneg]; apply Complex.ext <;> simp
    have hinv : (toComplex z ^ m)⁻¹
        = (starRingEnd ℂ) (toComplex z) ^ m * ((Complex.normSq (toComplex z) ^ m)⁻¹ : ℝ) := by
      rw [Complex.inv_def, map_pow, map_pow]
    rw [hinv, hconj, roundC_eq, Complex.re_mul_ofReal, Complex.im_mul_ofReal, ← div_eq_mul_inv,
      ← div_eq_mul_inv]
    rfl

end AzComplexBigExpFloat

end Azurite
