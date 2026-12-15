/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section19

@[expose] public section

/-!
# DLMF 8.19.8: the power series of `Eₙ(z)`

`E_{n+1}(z) = ((−z)ⁿ/n!)(ψ(n + 1) − ln z) − ∑_{k ≠ n} (−z)ᵏ/(k!(k − n))`, by induction on `n`:
the case `n = 0` is 6.6.2, and both sides satisfy the recurrence 8.19.12. On the series the
recurrence is the termwise identity
`(n + 1) f_{n+1}(k) + z f_n(k − 1) = −(−z)ᵏ/k! + [k = n + 1](−z)^{n+1}/(n + 1)!`.
-/

open Complex Filter Topology Set Finset
open scoped Real Nat

namespace Azurite.DLMF

/-- The terms of the series in 8.19.8 (for `E_{n+1}`): `(−z)ᵏ/(k!(k − n))`, `k ≠ n`. -/
noncomputable def genExpTerm (n : ℕ) (z : ℂ) (k : ℕ) : ℂ :=
  if k = n then 0 else (-z) ^ k / (k ! * ((k : ℂ) - n))

theorem genExpTerm_step (n : ℕ) (z : ℂ) (k : ℕ) :
    genExpTerm (n + 1) z k = (-((-z) ^ k / (k ! : ℂ)) +
      (if k = n + 1 then (-z) ^ (n + 1) / ((n + 1)! : ℂ) else 0) -
      (if k = 0 then 0 else z * genExpTerm n z (k - 1))) / ((n : ℂ) + 1) := by
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rcases k with _ | m
  · have h1 : ¬(0 = n + 1) := by omega
    have hn' : (0 : ℂ) - ((n : ℂ) + 1) ≠ 0 := by
      intro h; apply hn; linear_combination -h
    simp only [genExpTerm, h1, ↓reduceIte, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul,
      Nat.cast_zero, Nat.cast_add, add_zero, sub_zero]
    field_simp
    ring
  · by_cases hm : m = n
    · subst hm
      simp [genExpTerm]
    · have hmn : (m : ℂ) - n ≠ 0 := by
        rw [sub_ne_zero]; exact_mod_cast hm
      have hf : ((m ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
      have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      have h1 : ¬(m + 1 = n + 1) := by omega
      have h2 : ¬(m + 1 = 0) := by omega
      simp only [genExpTerm, Nat.add_sub_cancel, h1, h2, hm, ↓reduceIte, Nat.factorial_succ]
      push_cast
      rw [show ((m : ℂ) + 1 - ((n : ℂ) + 1)) = (m : ℂ) - n by ring]
      field_simp
      ring

/-- **DLMF 8.19.8** (with `n + 1` for `n`):
`E_{n+1}(z) = ((−z)ⁿ/n!)(ψ(n + 1) − ln z) − ∑_{k ≠ n} (−z)ᵏ/(k!(k − n))`, `|ph z| < π`. -/
theorem dlmf_8_19_8 (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasSum (genExpTerm n z)
      ((-z) ^ n / n ! * (digamma (n + 1) - log z) - genExpIntE (n + 1) z) := by
  induction n with
  | zero =>
    have h := dlmf_6_6_2 hz
    have h' : HasSum (fun m : ℕ => genExpTerm 0 z (m + 1))
        (((-z) ^ 0 / (0 ! : ℂ) * (digamma ((0 : ℕ) + 1) - log z) - genExpIntE ((0 : ℕ) + 1) z) -
          ∑ i ∈ range 1, genExpTerm 0 z i) := by
      have e : (-z) ^ 0 / (0 ! : ℂ) * (digamma ((0 : ℕ) + 1) - log z) -
          genExpIntE ((0 : ℕ) + 1) z - ∑ i ∈ range 1, genExpTerm 0 z i =
          -Real.eulerMascheroniConstant - log z - expIntE₁ z := by
        simp [genExpTerm, genExpIntE, dlmf_8_4_4, Complex.digamma_one]
      rw [e]
      refine h.congr_fun fun m => ?_
      have h1 : ¬(m + 1 = 0) := by omega
      simp only [genExpTerm, h1, ↓reduceIte]
      rw [neg_pow]
      push_cast
      ring
    exact (hasSum_nat_add_iff' 1).1 h'
  | succ n ih =>
    have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hg : HasSum (fun k : ℕ => if k = 0 then 0 else z * genExpTerm n z (k - 1))
        (z * ((-z) ^ n / n ! * (digamma (n + 1) - log z) - genExpIntE (n + 1) z)) := by
      refine (hasSum_nat_add_iff' 1).1 ?_
      simp only [Finset.sum_range_one, ↓reduceIte, sub_zero]
      exact (ih.mul_left z).congr_fun fun m => by simp
    have he : HasSum (fun k : ℕ => (-z) ^ k / (k ! : ℂ)) (cexp (-z)) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp (-z)
    have hc : HasSum (fun k : ℕ => if k = n + 1 then (-z) ^ (n + 1) / ((n + 1)! : ℂ) else 0)
        ((-z) ^ (n + 1) / ((n + 1)! : ℂ)) := hasSum_ite_eq (n + 1) _
    have hsum := ((he.neg.add hc).sub hg).div_const ((n : ℂ) + 1)
    have hval : (-cexp (-z) + (-z) ^ (n + 1) / ((n + 1)! : ℂ) -
        z * ((-z) ^ n / n ! * (digamma (n + 1) - log z) - genExpIntE (n + 1) z)) / ((n : ℂ) + 1) =
        (-z) ^ (n + 1) / ((n + 1 : ℕ)! : ℂ) * (digamma (((n + 1 : ℕ) : ℂ) + 1) - log z) -
          genExpIntE (((n + 1 : ℕ) : ℂ) + 1) z := by
      have hrec := dlmf_8_19_12 ((n : ℂ) + 1) hz
      have hdig := Complex.digamma_apply_add_one ((n : ℂ) + 1) (fun m h => by
        have : ((n + 1 + m : ℕ) : ℂ) = 0 := by push_cast; linear_combination h
        exact absurd (Nat.cast_eq_zero.1 this) (by omega))
      have hf : ((n ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
      rw [Nat.factorial_succ]
      push_cast
      rw [hdig]
      have hE : genExpIntE ((n : ℂ) + 1 + 1) z =
          (cexp (-z) - z * genExpIntE (n + 1) z) / ((n : ℂ) + 1) := by
        rw [eq_div_iff hn]; linear_combination hrec
      rw [hE]
      field_simp
      ring
    rw [← hval]
    exact hsum.congr_fun fun k => by rw [genExpTerm_step]

end Azurite.DLMF
