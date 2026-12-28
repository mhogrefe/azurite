/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.PowAxisSeries
public import Azurite.Texts.DLMF.Chapter4.Section13Taylor

@[expose] public section

/-!
# `W₀(z)` for a tiny `z`

`W₀(z) = z − z² + 3z³/2 − 8z⁴/3 + ⋯ = ∑ (−n)^(n−1)/n! zⁿ` (DLMF 4.13.5).  A part of this can be extremely close to a short number: for
`z = 2^(−10^22) i` the real part is `2^(−2·10^22)` up to terms of order `2^(−4·10^22)`.  So the bracket `lamSeries?` is formed from the exact
terms of the partial sum, which are not added before the final rounding, and a bound `3 (3|z|)^N` for the rest.
-/

namespace Azurite

open DLMF Finset
open scoped Nat

theorem norm_lambert_coeff_le (n : ℕ) (z : ℂ) : ‖(n ! : ℂ)⁻¹ * z ^ n * dWc n‖ ≤ 1 * (3 * ‖z‖) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [dWc]
  have h1 : ‖dWc n‖ ≤ (n : ℝ) ^ n := by
    rw [dWc, ite_eq_right hn.ne', norm_pow, norm_neg, Complex.norm_natCast]
    exact pow_le_pow_right₀ (by exact_mod_cast hn) (by omega)
  have h2 : (n : ℝ) ^ n / n ! ≤ 3 ^ n := by
    refine (Real.pow_div_factorial_le_exp (n : ℝ) (by positivity) n).trans ?_
    rw [show (n : ℝ) = n * 1 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) n
  have hf : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, one_mul, mul_pow]
  calc (n ! : ℝ)⁻¹ * ‖z‖ ^ n * ‖dWc n‖ ≤ (n ! : ℝ)⁻¹ * ‖z‖ ^ n * (n : ℝ) ^ n := by gcongr
    _ = (n : ℝ) ^ n / n ! * ‖z‖ ^ n := by ring
    _ ≤ 3 ^ n * ‖z‖ ^ n := by gcongr

/-- The rest of the series. -/
theorem norm_lambertW_sub_le {z : ℂ} (hz : 3 * ‖z‖ ≤ 1 / 2) (N : ℕ) :
    ‖(∑ n ∈ range N, (n ! : ℂ)⁻¹ * z ^ n * dWc n) - lambertW 0 z‖ ≤ 2 * (3 * ‖z‖) ^ N := by
  have he : ‖z‖ < Real.exp (-1) := by
    have := Real.add_one_le_exp (-1 : ℝ)
    have h2 : (1 : ℝ) / 3 < Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    linarith
  have h := norm_sub_le_of_geometric_bound_of_hasSum (r := 3 * ‖z‖) (C := 1) (by linarith)
    (fun n => norm_lambert_coeff_le n z) (hasSum_W0 he) N
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith), one_mul]
  have : 0 ≤ (3 * ‖z‖) ^ N := by positivity
  nlinarith

namespace AzBigExpFloat

open AzComplexBigExpFloat

/-- `(−n)^(n−1)`. -/
def lamCoeff (n : ℕ) : AzBigExpFloat := (-ofAzNat (AzNat.ofNat n)).exactPowBin (n - 1)

/-- The monomials of `M! ∑_{0<n<m} (−n)^(n−1)/n! (a + bi)ⁿ`, for `m ≤ M + 1`. -/
def lamMono (a b : AzBigExpFloat) (M : ℕ) : ℕ → List Mono
  | 0 => []
  | m + 1 => lamMono a b M m ++
      (if m = 0 then [] else scaleMono (0, exactMul (ofAzNat (AzNat.factorialQuotient M m)) (lamCoeff m)) (binMono a b m))

variable {a b : AzBigExpFloat}

theorem lamMono_spec (ha : a.isFinite = true) (hb : b.isFinite = true) (M m : ℕ) (hm : m ≤ M + 1) :
    MonoFinite (lamMono a b M m) ∧
      monoSum (lamMono a b M m) = M ! * ∑ n ∈ range m, (n ! : ℂ)⁻¹ * cval a b ^ n * dWc n := by
  induction m with
  | zero => exact ⟨fun x hx => by simp [lamMono] at hx, by simp [lamMono, monoSum]⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    unfold lamMono
    rw [monoSum_append, h2, sum_range_succ, mul_add]
    by_cases h0 : m = 0
    · subst h0
      exact ⟨h1.append (fun x hx => by simp at hx), by simp [monoSum, dWc]⟩
    · rw [ite_eq_right h0]
      obtain ⟨h5, h6⟩ := binMono_spec ha hb m
      have hn := toVal_neg_of_coe (toVal_ofAzNat_ofNat m)
      have hc := exactPowBin_spec (isFinite_of_toVal_coe hn) (m - 1)
      rw [fval_of_toVal_coe hn] at hc
      have hC := toVal_exactMul_coe (toVal_ofAzNat (AzNat.factorialQuotient M m)) hc
      obtain ⟨h9, h10⟩ := scaleMono_spec (c := (0, exactMul (ofAzNat (AzNat.factorialQuotient M m)) (lamCoeff m)))
        (isFinite_of_toVal_coe hC) h5
      refine ⟨h1.append h9, ?_⟩
      have hq : ((AzNat.factorialQuotient M m).toNat : ℂ) = M ! / m ! := by
        have : (m ! : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
        rw [eq_div_iff this, AzNat.toNat_factorialQuotient M m (by omega)]
        exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial (show m ≤ M by omega))
      have e : monoVal (0, exactMul (ofAzNat (AzNat.factorialQuotient M m)) (lamCoeff m)) = (M ! / m ! : ℂ) * dWc m := by
        unfold monoVal
        dsimp only
        rw [show lamCoeff m = (-ofAzNat (AzNat.ofNat m)).exactPowBin (m - 1) from rfl, fval_of_toVal_coe hC, pow_zero, mul_one, dWc,
          ite_eq_right h0, ← hq]
        push_cast
        ring
      rw [h10, h6, e]
      ring

/-- An upper bound for `3 |a + bi|`. -/
def lamRadius (a b : AzBigExpFloat) : AzBigExpFloat := upMul (ofAzNat (AzNat.ofNat 3)) (upAdd a.abs b.abs)

theorem lamRadius_spec (ha : a.isFinite = true) (hb : b.isFinite = true) : AtLeast (lamRadius a b) (3 * ‖cval a b‖) := by
  have h3 : AtLeast (ofAzNat (AzNat.ofNat 3)) (3 : ℝ) := ⟨3, by simpa using toVal_ofAzNat_ofNat 3, by norm_num, le_rfl⟩
  exact h3.mul (((atLeast_abs ha).add (atLeast_abs hb)).mono (norm_nonneg _) (norm_cval_le a b))

/-- The partial sum with the terms of degree below `N`, and a bound for the rest. -/
def lamSeriesData (sn : Bool) (a b : AzBigExpFloat) (N : ℕ) : SeriesData where
  terms := partMono sn (lamMono a b N N)
  rest := upMul (ofAzNat (AzNat.ofNat 3)) (upPow (lamRadius a b) N)
  divisor := ofAzNat (AzNat.factorial N)

/-- The bracket at the working precision `W`, if `a + bi` is tiny enough for a few terms. -/
def lamSeries? (sn : Bool) (a b : AzBigExpFloat) (W : ℕ) : Option (Roundable × Roundable) :=
  let r := lamRadius a b
  let k := tinyExtra (expOf r)
  let N := W / k + 7
  if le r (powerOf2 (AzInt.ofInt (-1))) && decide (8 ≤ k) && decide (N ≤ 40) then
    some ((lamSeriesData sn a b N).approx (zero, zero))
  else none

theorem lamSeries?_spec (sn : Bool) (ha : a.isFinite = true) (hb : b.isFinite = true) (hz : cval a b ≠ 0) {W : ℕ}
    {q : Roundable × Roundable} (hq : lamSeries? sn a b W = some q) : IsBracket q (partOf sn (lambertW 0 (cval a b))) := by
  unfold lamSeries? at hq
  dsimp only at hq
  split_ifs at hq with hc
  simp only [Bool.and_eq_true] at hc
  obtain rfl := Option.some.inj hq
  have hr := lamRadius_spec ha hb
  have hr2 : 3 * ‖cval a b‖ ≤ 1 / 2 := by
    obtain ⟨v, hv, -, h1⟩ := hr
    have := (le_eq_true_iff hv (toVal_powerOf2 _)).mp hc.1.1
    rw [AzInt.toInt_ofInt] at this
    norm_num at this
    linarith
  generalize W / tinyExtra (expOf (lamRadius a b)) + 7 = N
  obtain ⟨h1, h2⟩ := lamMono_spec ha hb N N (by omega)
  obtain ⟨h3, h4⟩ := partMono_spec sn h1
  have h5 : AtLeast (ofAzNat (AzNat.ofNat 3)) (3 : ℝ) := ⟨3, by simpa using toVal_ofAzNat_ofNat 3, by norm_num, le_rfl⟩
  obtain ⟨T, hT, -, hT2⟩ := h5.mul (hr.pow N)
  have hD := toVal_ofAzNat (AzNat.factorial N)
  rw [AzNat.toNat_factorial] at hD
  have hD0 : (0 : ℝ) < N ! := by exact_mod_cast N.factorial_pos
  have hfor : (lamSeriesData sn a b N).IsFor (partOf sn (lambertW 0 (cval a b))) := by
    have e0 : lamSeriesData sn a b N = ⟨partMono sn (lamMono a b N N),
      upMul (ofAzNat (AzNat.ofNat 3)) (upPow (lamRadius a b) N), ofAzNat (AzNat.factorial N)⟩ := rfl
    rw [e0]
    unfold SeriesData.IsFor
    dsimp only
    refine ⟨h3, T, N !, hT, hD, hD0, ?_⟩
    have e : realSum (partMono sn (lamMono a b N N)) / N ! = partOf sn (∑ n ∈ range N, (n ! : ℂ)⁻¹ * cval a b ^ n * dWc n) := by
      rw [h4, h2]
      unfold partOf
      cases sn <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, mul_div_cancel_left₀ _ hD0.ne']
      · rw [← Complex.ofReal_natCast, Complex.im_ofReal_mul, mul_div_cancel_left₀ _ hD0.ne']
    rw [e]
    have e2 : ∀ u v : ℂ, partOf sn u - partOf sn v = -partOf sn (v - u) := fun u v => by
      unfold partOf; cases sn <;> simp
    rw [e2, abs_neg]
    refine ((abs_partOf_le sn _).trans (norm_lambertW_sub_le hr2 N)).trans_lt (lt_of_lt_of_le ?_ hT2)
    have : 0 < (3 * ‖cval a b‖) ^ N := pow_pos (mul_pos three_pos (norm_pos_iff.mpr hz)) N
    linarith
  have := hfor.approx_spec (q := (zero, zero)) (y := 0) (δ := 0) ⟨0, 0, by simp, by simp, le_rfl, le_rfl, by simp⟩
  rwa [add_zero] at this

end AzBigExpFloat

end Azurite
