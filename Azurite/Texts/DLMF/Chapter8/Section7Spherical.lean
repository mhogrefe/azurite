/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section7
public import Azurite.Texts.DLMF.Chapter8.Section9Gauss
public import Azurite.Texts.DLMF.Chapter10.Section39
public import Azurite.Texts.DLMF.Chapter10.Section47

@[expose] public section

/-!
# DLMF 8.7.5: the incomplete gamma function through modified spherical Bessel functions

`γ*(a, z) = e^{−z/2}∑_{n=0}^∞ (1 − a)_n/Γ(n + a + 1) (2n + 1) 𝗂⁽¹⁾_n(½z)`, every `a`, `z ∉ (−∞, 0]`.

* `e^w 𝗂⁽¹⁾_n(w) = ∑_k (n + k)!/(k!(2n + k + 1)!) (2w)^{n+k}` (`hasSum_exp_mul_sphI1`, from Kummer's form
  10.39.5).
* Inserting this gives an absolutely convergent double series in which the coefficient of `z^m` is
  `∑_{n ≤ m} (1 − a)_n (2n + 1) m!/((m − n)!(n + m + 1)!Γ(n + a + 1)) = 1/Γ(a + m + 1)`
  (`sum_ig75`): by induction on `m` with a telescoping sum (`sum_ig75_step`), and for `a = −1, −2, …` by
  continuity. The result is 8.7.1.
-/

open Complex Filter Topology
open scoped Real Nat

namespace Azurite.DLMF

/-! ### `e^w 𝗂⁽¹⁾_n(w)` -/

theorem ascPochhammer_nat_eval (p k : ℕ) :
    (ascPochhammer ℂ k).eval ((p : ℂ) + 1) * p ! = ((p + k) ! : ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ← add_assoc, Nat.factorial_succ]
    push_cast
    linear_combination ((p : ℂ) + 1 + k) * ih

/-- `√π (2n + 1)! = 2·4^n n! Γ(n + 3/2)`. -/
theorem sqrt_pi_mul_factorial (n : ℕ) :
    ((√π : ℝ) : ℂ) * ((2 * n + 1) ! : ℕ) = 2 * 4 ^ n * (n ! : ℕ) * Gamma (n + 1 / 2 + 1) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_add, Complex.Gamma_add_one _ (by norm_num), Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow,
      ofReal_cpow Real.pi_pos.le]
    norm_num
    ring
  | succ n ih =>
    have h : (n : ℂ) + 1 / 2 + 1 ≠ 0 := fun h => by
      have h1 : ((2 * n + 3 : ℕ) : ℂ) = 0 := by push_cast; linear_combination 2 * h
      exact absurd (by exact_mod_cast h1 : 2 * n + 3 = 0) (by omega)
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ (2 * n + 1),
      Nat.factorial_succ n, show ((n + 1 : ℕ) : ℂ) + 1 / 2 + 1 = (n + 1 / 2 + 1) + 1 by push_cast; ring,
      Complex.Gamma_add_one _ h]
    push_cast
    linear_combination ((2 * n + 1 + 1 + 1) * (2 * n + 1 + 1) : ℂ) * ih

/-- `(n + k)!/(k!(2n + k + 1)!)`. -/
noncomputable def sphCoef (n k : ℕ) : ℂ := ((n + k) ! : ℕ) / ((k ! : ℕ) * ((2 * n + k + 1) ! : ℕ))

/-- `e^w 𝗂⁽¹⁾_n(w) = ∑_k (n + k)!/(k!(2n + k + 1)!) (2w)^{n+k}`. -/
theorem hasSum_exp_mul_sphI1 (n : ℕ) {w : ℂ} (hw : w ≠ 0) :
    HasSum (fun k : ℕ => sphCoef n k * (2 * w) ^ (n + k)) (cexp w * sphI1 n w) := by
  have hν : ∀ m : ℕ, 2 * ((n : ℂ) + 1 / 2) + 1 ≠ -m := fun m h => by
    have h1 : ((2 * n + 2 + m : ℕ) : ℂ) = 0 := by push_cast; linear_combination h
    have h2 : 2 * n + 2 + m = 0 := by exact_mod_cast h1
    omega
  have hG : Gamma ((n : ℂ) + 1 / 2 + 1) ≠ 0 := Complex.Gamma_ne_zero (two_mul_add_one_ne hν)
  have hK := (summable_kummerTerm ((n : ℂ) + 1 / 2 + 1 / 2) (2 * ((n : ℂ) + 1 / 2) + 1) (2 * w)).hasSum
  rw [← kummerM_eq_tsum] at hK
  have hs := sqrt_pi_mul_factorial n
  have hpre : sphPre w * (1 / 2 * w) ^ ((n : ℂ) + 1 / 2) = ((√π : ℝ) : ℂ) / 2 * (1 / 2 * w) ^ n := by
    simpa using sphPre_mul hw n
  have he : cexp w * cexp (-w) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have e : cexp w * sphI1 n w = ((√π : ℝ) : ℂ) / 2 * (1 / 2 * w) ^ n / Gamma (n + 1 / 2 + 1) *
      kummerM (n + 1 / 2 + 1 / 2) (2 * (n + 1 / 2) + 1) (2 * w) := by
    rw [dlmf_10_47_7 n hw, (dlmf_10_39_5 hν w).2, ← hpre]
    linear_combination (sphPre w * (1 / 2 * w) ^ ((n : ℂ) + 1 / 2) / Gamma (n + 1 / 2 + 1) *
      kummerM (n + 1 / 2 + 1 / 2) (2 * (n + 1 / 2) + 1) (2 * w)) * he
  rw [e]
  refine (hK.mul_left _).congr_fun fun k => ?_
  have h1 := ascPochhammer_nat_eval n k
  have h2 := ascPochhammer_nat_eval (2 * n + 1) k
  rw [show ((2 * n + 1 : ℕ) : ℂ) + 1 = 2 * (n + 1 / 2) + 1 by push_cast; ring,
    show 2 * n + 1 + k = 2 * n + k + 1 by ring] at h2
  rw [show (n : ℂ) + 1 = n + 1 / 2 + 1 / 2 by ring] at h1
  have f1 : ((n ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
  have f2 : (((2 * n + 1) ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
  have f3 : (((2 * n + k + 1) ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
  have f4 : ((k ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
  have f5 : (ascPochhammer ℂ k).eval (2 * ((n : ℂ) + 1 / 2) + 1) ≠ 0 := fun h => f3 (by rw [← h2, h, zero_mul])
  have hp : (2 * w) ^ n = 4 ^ n * (1 / 2 * w) ^ n := by rw [← mul_pow]; congr 1; ring
  rw [kummerTerm, sphCoef, ← h1, ← h2, pow_add, hp]
  generalize Gamma ((n : ℂ) + 1 / 2 + 1) = G at hs hG ⊢
  generalize (ascPochhammer ℂ k).eval (2 * ((n : ℂ) + 1 / 2) + 1) = P at f5 ⊢
  generalize (ascPochhammer ℂ k).eval ((n : ℂ) + 1 / 2 + 1 / 2) = Q
  generalize (1 / 2 * w) ^ n = W
  generalize (2 * w) ^ k = V
  generalize ((√π : ℝ) : ℂ) = s at hs ⊢
  field_simp
  linear_combination (-(Q * W * V)) * hs

/-! ### The finite sum -/

/-- `(1 − a)_n/Γ(n + a + 1)`. -/
noncomputable def ig75q (a : ℂ) (n : ℕ) : ℂ := (ascPochhammer ℂ n).eval (1 - a) * (Gamma (n + a + 1))⁻¹

/-- `(1 − a)_n/Γ(n + a)`. -/
theorem ig75q_mul (a : ℂ) (n : ℕ) :
    (ascPochhammer ℂ n).eval (1 - a) * (Gamma (n + a))⁻¹ = (n + a) * ig75q a n := by
  rw [ig75q, inv_Gamma_eq_mul_inv_Gamma_add_one]; ring

theorem ig75q_succ (a : ℂ) (n : ℕ) : (a + n + 1) * ig75q a (n + 1) = (1 - a + n) * ig75q a n := by
  have h := ig75q_mul a (n + 1)
  rw [ascPochhammer_succ_eval] at h
  push_cast at h
  have h2 : ig75q a n = (ascPochhammer ℂ n).eval (1 - a) * (Gamma (n + 1 + a))⁻¹ := by
    rw [ig75q, show (n : ℂ) + a + 1 = n + 1 + a by ring]
  rw [h2]
  linear_combination -h

/-- `∑_{n<N} [(a+m+1)t(m+1, n) − t(m, n)] = −N(N + a)(1 − a)_N m!/((m+1−N)!(N+m+1)!Γ(N + a + 1))`,
`m + 1 = N + j`. -/
theorem sum_ig75_step (a : ℂ) (N : ℕ) : ∀ j m : ℕ, m + 1 = N + j →
    ∑ n ∈ Finset.range N, ((a + m + 1) * (ig75q a n * (2 * n + 1) * sphCoef n (m + 1 - n)) -
      ig75q a n * (2 * n + 1) * sphCoef n (m - n)) =
      -(N * (N + a) * ig75q a N * (m ! : ℕ) / ((j ! : ℕ) * ((N + m + 1) ! : ℕ))) := by
  induction N with
  | zero => intro j m _; simp
  | succ N ih =>
    intro j m hm
    have hm' : m = N + j := by omega
    rw [Finset.sum_range_succ, ih (j + 1) m (by omega)]
    subst hm'
    have hq := ig75q_succ a N
    rw [sphCoef, sphCoef, show N + j + 1 - N = j + 1 by omega, show N + j - N = j by omega,
      show 2 * N + (j + 1) + 1 = 2 * N + j + 1 + 1 by ring, show N + (N + j) + 1 = 2 * N + j + 1 by ring,
      show N + 1 + (N + j) + 1 = 2 * N + j + 1 + 1 by ring, show N + (j + 1) = N + j + 1 by ring,
      Nat.factorial_succ (2 * N + j + 1), Nat.factorial_succ j, Nat.factorial_succ (N + j)]
    have f1 : ((j ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
    have f2 : (((2 * N + j + 1) ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
    have f3 : (j : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j
    have f4 : (2 * N + j + 1 + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * N + j + 1)
    have e : ((N + 1 : ℕ) : ℂ) * ((N + 1 : ℕ) + a) * ig75q a (N + 1) = (N + 1) * ((1 - a + N) * ig75q a N) := by
      rw [← hq]; push_cast; ring
    rw [e]
    push_cast
    generalize ((j ! : ℕ) : ℂ) = J at f1 ⊢
    generalize (((2 * N + j + 1) ! : ℕ) : ℂ) = K at f2 ⊢
    generalize (((N + j) ! : ℕ) : ℂ) = L
    obtain ⟨Y, hY⟩ : ∃ Y : ℂ, Y = 2 * N + j + 1 + 1 := ⟨_, rfl⟩
    have hj : (j : ℂ) = Y - 2 - 2 * N := by rw [hY]; ring
    rw [← hY] at f4 ⊢
    field_simp
    rw [hj]
    ring

/-- `∑_{n ≤ m} (1 − a)_n(2n + 1)m!/((m − n)!(n + m + 1)!Γ(n + a + 1)) = 1/Γ(a + m + 1)`. -/
theorem sum_ig75 (a : ℂ) (m : ℕ) :
    ∑ n ∈ Finset.range (m + 1), ig75q a n * (2 * n + 1) * sphCoef n (m - n) = (Gamma (a + m + 1))⁻¹ := by
  -- off `a = −1, −2, …`
  have h1 : ∀ a : ℂ, (∀ n : ℕ, a + n + 1 ≠ 0) →
      ∑ n ∈ Finset.range (m + 1), ig75q a n * (2 * n + 1) * sphCoef n (m - n) = (Gamma (a + m + 1))⁻¹ := by
    intro a ha
    induction m with
    | zero => simp [ig75q, sphCoef]
    | succ m ih =>
      have hs := sum_ig75_step a (m + 1) 0 m (by omega)
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ih] at hs
      have hg := inv_Gamma_eq_mul_inv_Gamma_add_one (a + m + 1)
      refine mul_left_cancel₀ (ha m) ?_
      rw [Finset.sum_range_succ, mul_add]
      push_cast
      rw [show a + ((m : ℂ) + 1) + 1 = a + m + 1 + 1 by ring, ← hg, Nat.sub_self]
      have f2 : (((2 * m + 1 + 1) ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
      have f4 : (2 * m + 1 + 1 + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * m + 1 + 1)
      rw [show m + 1 + m + 1 = 2 * m + 1 + 1 by ring] at hs
      rw [sphCoef, show 2 * (m + 1) + 0 + 1 = 2 * m + 1 + 1 + 1 by ring, add_zero,
        Nat.factorial_succ (2 * m + 1 + 1), Nat.factorial_succ m]
      push_cast at hs ⊢
      generalize (((2 * m + 1 + 1) ! : ℕ) : ℂ) = K at f2 hs ⊢
      rw [sub_eq_iff_eq_add] at hs
      rw [hs]
      simp only [Nat.factorial_zero, Nat.cast_one]
      obtain ⟨Y, hY⟩ : ∃ Y : ℂ, Y = 2 * m + 1 + 1 + 1 := ⟨_, rfl⟩
      have hm : (m : ℂ) = (Y - 3) / 2 := by rw [hY]; ring
      rw [show (2 * (m + 1) + 1 : ℂ) = Y by rw [hY]; ring]
      rw [← hY] at f4 ⊢
      field_simp
      ring
  have hd : Dense {a : ℂ | ∀ n : ℕ, a + n + 1 ≠ 0} := by
    have hc : ({a : ℂ | ∀ n : ℕ, a + n + 1 ≠ 0}ᶜ : Set ℂ).Countable := by
      refine (Set.countable_range fun n : ℕ => (-(n + 1) : ℂ)).mono fun a ha => ?_
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not] at ha
      obtain ⟨n, hn⟩ := ha
      exact ⟨n, by linear_combination -hn⟩
    simpa using hc.dense_compl ℝ
  have hq : ∀ n : ℕ, Continuous fun a : ℂ => ig75q a n := fun n =>
    ((ascPochhammer ℂ n).continuous.comp (continuous_const.sub continuous_id)).mul
      ((Complex.differentiable_one_div_Gamma.continuous.comp
        (((continuous_const (y := (n : ℂ))).add continuous_id).add (continuous_const (y := (1 : ℂ))))).congr
          fun a => by simp)
  have hL : Continuous fun a : ℂ => ∑ n ∈ Finset.range (m + 1), ig75q a n * (2 * n + 1) * sphCoef n (m - n) :=
    continuous_finsetSum _ fun n _ => ((hq n).mul continuous_const).mul continuous_const
  have hR : Continuous fun a : ℂ => (Gamma (a + m + 1))⁻¹ :=
    (Complex.differentiable_one_div_Gamma.continuous.comp
      ((continuous_id.add (continuous_const (y := (m : ℂ)))).add (continuous_const (y := (1 : ℂ))))).congr fun a => by simp
  exact congr_fun (hL.ext_on hd hR fun a ha => h1 a ha) a

/-! ### The double series -/

/-- `(1 − a)_n/Γ(n + a + 1) = O(2^n)`. -/
theorem exists_norm_ig75q_le (a : ℂ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖ig75q a n‖ ≤ B * 2 ^ n := by
  obtain ⟨N, hN⟩ := exists_nat_ge (3 * ‖a‖)
  refine ⟨∑ i ∈ Finset.range (N + 1), ‖ig75q a i‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun n => ?_⟩
  set B := ∑ i ∈ Finset.range (N + 1), ‖ig75q a i‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  induction n with
  | zero =>
    rw [pow_zero, mul_one]
    exact Finset.single_le_sum (f := fun i => ‖ig75q a i‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (by omega))
  | succ n ih =>
    rcases Nat.lt_or_ge (n + 1) (N + 1) with h | h
    · have h1 : ‖ig75q a (n + 1)‖ ≤ B :=
        Finset.single_le_sum (f := fun i => ‖ig75q a i‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.2 h)
      exact h1.trans (le_mul_of_one_le_right hB (one_le_pow₀ (by norm_num)))
    · have hn : 3 * ‖a‖ ≤ n := hN.trans (by exact_mod_cast (by omega : N ≤ n))
      have hs := congr_arg norm (ig75q_succ a n)
      rw [norm_mul, norm_mul] at hs
      have h1 : (n : ℝ) + 1 - ‖a‖ ≤ ‖a + n + 1‖ := by
        have := norm_sub_le (a + n + 1) a
        rw [show a + (n : ℂ) + 1 - a = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast] at this
        push_cast at this; linarith
      have h2 : ‖1 - a + n‖ ≤ (n : ℝ) + 1 + ‖a‖ := by
        have := norm_sub_le ((n + 1 : ℕ) : ℂ) a
        rw [show ((n + 1 : ℕ) : ℂ) - a = 1 - a + n by push_cast; ring, Complex.norm_natCast] at this
        push_cast at this; linarith
      have h3 : 0 ≤ ‖a‖ := norm_nonneg a
      have h4 : (0 : ℝ) < n + 1 - ‖a‖ := by linarith
      have h5 : (n + 1 - ‖a‖) * ‖ig75q a (n + 1)‖ ≤ (n + 1 - ‖a‖) * (2 * ‖ig75q a n‖) :=
        calc (n + 1 - ‖a‖) * ‖ig75q a (n + 1)‖ ≤ ‖a + n + 1‖ * ‖ig75q a (n + 1)‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = ‖1 - a + n‖ * ‖ig75q a n‖ := hs
          _ ≤ (2 * (n + 1 - ‖a‖)) * ‖ig75q a n‖ :=
              mul_le_mul_of_nonneg_right (h2.trans (by linarith)) (norm_nonneg _)
          _ = _ := by ring
      have h6 := le_of_mul_le_mul_left h5 h4
      rw [pow_succ]; linarith

/-- The double series. -/
noncomputable def ig75 (a z : ℂ) (p : ℕ × ℕ) : ℂ :=
  ig75q a p.1 * (2 * p.1 + 1) * sphCoef p.1 p.2 * z ^ (p.1 + p.2)

/-- `(2n + 1)(n + k)!/(k!(2n + k + 1)!) ≤ 1/(n!k!)`. -/
theorem norm_sphCoef_le (n k : ℕ) : ‖((2 * n + 1 : ℂ)) * sphCoef n k‖ ≤ 1 / (n ! : ℝ) * (1 / (k ! : ℝ)) := by
  have h1 : (2 * n + 1) * ((n + k) ! * n !) ≤ (2 * n + k + 1) ! := by
    have h2 : (n + k) ! * n ! ≤ (2 * n + k) ! := by
      have := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add (n + k) n)
      rwa [show n + k + n = 2 * n + k by ring] at this
    rw [Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) h2
  have h3 : ((2 * n + 1 : ℝ)) * (((n + k) ! : ℕ) * (n ! : ℕ)) ≤ ((2 * n + k + 1) ! : ℕ) := by exact_mod_cast h1
  have e : ‖((2 * n + 1 : ℂ))‖ = 2 * n + 1 := by
    rw [show (2 * n + 1 : ℂ) = ((2 * n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]; push_cast; ring
  rw [sphCoef, norm_mul, e, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
  have f1 : (0 : ℝ) < (n ! : ℕ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have f2 : (0 : ℝ) < (k ! : ℕ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have f3 : (0 : ℝ) < ((2 * n + k + 1) ! : ℕ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  rw [← mul_div_assoc, div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem summable_ig75 (a z : ℂ) : Summable (ig75 a z) := by
  obtain ⟨B, hB, hq⟩ := exists_norm_ig75q_le a
  have h1 := (Real.summable_pow_div_factorial (2 * ‖z‖)).mul_left B
  have h2 := Real.summable_pow_div_factorial ‖z‖
  refine Summable.of_norm_bounded (h1.mul_of_nonneg h2 (fun n => by positivity) (fun n => by positivity)) ?_
  rintro ⟨n, k⟩
  have h3 := mul_le_mul (hq n) (norm_sphCoef_le n k) (norm_nonneg _) (by positivity)
  calc ‖ig75 a z (n, k)‖ = ‖ig75q a n‖ * ‖((2 * n + 1 : ℂ)) * sphCoef n k‖ * ‖z‖ ^ (n + k) := by
        rw [ig75, mul_assoc (ig75q a n), norm_mul, norm_mul, norm_pow]
    _ ≤ B * 2 ^ n * (1 / (n ! : ℝ) * (1 / (k ! : ℝ))) * ‖z‖ ^ (n + k) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by rw [pow_add, mul_pow]; ring

/-- **DLMF 8.7.5**: `γ*(a, z) = e^{−z/2}∑_{n=0}^∞ (1 − a)_n/Γ(n + a + 1) (2n + 1)𝗂⁽¹⁾_n(½z)`, every `a`,
`z ∉ (−∞, 0]`, for the continued `γ*`. -/
theorem dlmf_8_7_5 (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasSum (fun n : ℕ => cexp (-(1 / 2) * z) * ((ascPochhammer ℂ n).eval (1 - a) / Gamma (n + a + 1) *
      (2 * n + 1) * sphI1 n (1 / 2 * z))) (incGammaStarCont a z) := by
  have hz0 := slitPlane_ne_zero hz
  have hw : (1 / 2 * z : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hz0
  have hT := summable_ig75 a z
  have h1 := hT.hasSum.prod_fiberwise fun n => (hT.prod_factor n).hasSum
  have h2 : HasSum (fun m : ℕ => z ^ m / Gamma (a + m + 1)) (∑' p, ig75 a z p) := by
    have h3 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.2 hT.hasSum).sigma fun N => hasSum_fintype _
    refine h3.congr_fun fun m => ?_
    have e : ∑ p ∈ Finset.antidiagonal m, ig75 a z p = z ^ m / Gamma (a + m + 1) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, div_eq_mul_inv, ← sum_ig75, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have := Finset.mem_range.1 hn
      rw [ig75, show n + (m - n) = m by omega]; ring
    rw [← e, ← Finset.sum_coe_sort]
    rfl
  have hval : incGammaStarCont a z = cexp (-z) * ∑' p, ig75 a z p := by
    rw [← h2.tsum_eq]; exact dlmf_8_7_1 a hz
  rw [hval]
  refine (h1.mul_left (cexp (-z))).congr_fun fun n => ?_
  have h5 := (hasSum_exp_mul_sphI1 n hw).mul_left (ig75q a n * (2 * n + 1))
  rw [show 2 * (1 / 2 * z) = z by ring] at h5
  have h6 : ∑' k, ig75 a z (n, k) = ig75q a n * (2 * n + 1) * (cexp (1 / 2 * z) * sphI1 n (1 / 2 * z)) := by
    rw [← h5.tsum_eq]; exact tsum_congr fun k => by rw [ig75]; ring
  have he : cexp (-z) * cexp (1 / 2 * z) = cexp (-(1 / 2) * z) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [h6, ig75q, ← he, div_eq_mul_inv]
  ring

end Azurite.DLMF
