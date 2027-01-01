/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section15
public import Azurite.Texts.DLMF.Chapter10.Section22Psi
public import Azurite.Texts.DLMF.Chapter10.Section23Expansion

@[expose] public section

/-!
# DLMF §10.23(iii): examples 10.23.16, 10.23.17, and 10.22.12

`hasSum_besselJ_step2` turns `∑_k β_kJ_{n+2k}(z)` into a power series, whose coefficients are finite sums
against `stepT n j k = j!(n+j)!/((j−k)!(n+j+k)!)`. Two such sums telescope:

* `∑_{k=1}^j (n+2k)/(k(n+k))·stepT n j k = H_{n+j} − H_n`, which gives `∂J_ν/∂ν` at `ν = n` as a Bessel
  series, and with 10.15.3 **10.23.17**; `n = 0` is **10.23.16**.
* `∑_{k=0}^m (−1)^k(2k+1)H_k·stepT 1 m k = −(m+1)/(2m)`, which gives **10.22.12**.
-/

open Complex Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The finite sums -/

/-- `j!(n+j)!/((j−k)!(n+j+k)!)` (`0` for `k > j`). -/
noncomputable def stepT (n j k : ℕ) : ℂ := (j.descFactorial k : ℂ) * (n + j)! / ((n + j + k)! : ℂ)

theorem stepT_zero (n j : ℕ) : stepT n j 0 = 1 := by
  have : ((n + j)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  simp [stepT, this]

theorem stepT_of_lt (n : ℕ) {j k : ℕ} (h : j < k) : stepT n j k = 0 := by
  rw [stepT, Nat.descFactorial_of_lt h]; simp

theorem stepT_succ (n j k : ℕ) :
    ((n : ℂ) + j + k + 1) * stepT n j (k + 1) = ((j : ℂ) - k) * stepT n j k := by
  have h1 : ((n + j + k)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h2 : ((n : ℂ) + j + k + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + j + k)
  have h3 : (j.descFactorial (k + 1) : ℂ) = ((j : ℂ) - k) * j.descFactorial k := by
    rcases le_or_gt k j with h | h
    · rw [Nat.descFactorial_succ]; push_cast [Nat.cast_sub h]; ring
    · rw [Nat.descFactorial_of_lt h, Nat.descFactorial_of_lt (by omega)]; simp
  rw [stepT, stepT, h3, ← add_assoc, Nat.factorial_succ]
  push_cast
  field_simp

theorem stepT_succ_left (n j k : ℕ) : ((j : ℂ) + 1 - k) * ((n : ℂ) + j + 1 + k) * stepT n (j + 1) k =
    ((j : ℂ) + 1) * ((n : ℂ) + j + 1) * stepT n j k := by
  have h1 : ((n + j + k)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h2 : ((n : ℂ) + j + k + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + j + k)
  have h3 : ((j : ℂ) + 1 - k) * ((j + 1).descFactorial k : ℂ) = ((j : ℂ) + 1) * j.descFactorial k := by
    rcases le_or_gt k (j + 1) with h | h
    · have := Nat.succ_descFactorial j k
      have h4 : (((j + 1 - k : ℕ) : ℂ)) * ((j + 1).descFactorial k : ℂ) =
        ((j + 1 : ℕ) : ℂ) * j.descFactorial k := by exact_mod_cast this
      rw [Nat.cast_sub h] at h4; push_cast at h4; exact h4
    · rw [Nat.descFactorial_of_lt h, Nat.descFactorial_of_lt (by omega)]; simp
  rw [stepT, stepT, show n + (j + 1) + k = n + j + k + 1 by ring, show n + (j + 1) = n + j + 1 by ring,
    Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  calc _ = (((j : ℂ) + 1 - k) * ((j + 1).descFactorial k : ℂ)) * ((n + j + 1) * ((n + j)! : ℂ)) *
        (((n : ℂ) + j + k + 1) / ((n + j + k + 1) * ((n + j + k)! : ℂ))) := by ring
    _ = _ := by rw [h3, div_mul_cancel_left₀ h2]; ring

theorem stepT_eq (n : ℕ) {j k : ℕ} (h : k ≤ j) :
    1 / (((j - k)! : ℂ) * ((n + j + k)! : ℂ)) = stepT n j k / ((j ! : ℂ) * ((n + j)! : ℂ)) := by
  have h1 : ((n + j + k)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h2 : ((n + j)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h3 : (j ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h4 : ((j - k)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h5 : ((j - k)! : ℂ) * (j.descFactorial k : ℂ) = (j ! : ℂ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial h
  rw [stepT]
  field_simp
  linear_combination -h5

theorem sum_stepT (n J N : ℕ) :
    ∑ k ∈ Finset.range N, ((n : ℂ) + 2 * (k + 1)) * stepT n J (k + 1) =
      J - ((J : ℂ) - N) * stepT n J N := by
  induction N with
  | zero => rw [stepT_zero]; simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, ← stepT_succ]; push_cast; ring

theorem sum_harmonic_stepT (n : ℕ) {j N : ℕ} (h : j ≤ N) :
    ∑ k ∈ Finset.range N, ((n : ℂ) + 2 * (k + 1)) / (((k : ℂ) + 1) * (n + (k + 1))) *
      stepT n j (k + 1) = harmonicC (n + j) - harmonicC n := by
  induction j with
  | zero =>
    rw [add_zero, sub_self]
    exact Finset.sum_eq_zero fun k _ => by rw [stepT_of_lt n (Nat.succ_pos k), mul_zero]
  | succ j ih =>
    have hj : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have hnj : ((n : ℂ) + j + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + j)
    have h0 : (((j + 1 : ℕ) : ℂ) - N) * stepT n (j + 1) N = 0 := by
      rcases h.eq_or_lt with e | e
      · rw [e, sub_self, zero_mul]
      · rw [stepT_of_lt n e, mul_zero]
    have h1 := sum_stepT n (j + 1) N
    rw [h0, sub_zero] at h1
    have h2 : ∑ k ∈ Finset.range N, ((n : ℂ) + 2 * (k + 1)) / (((k : ℂ) + 1) * (n + (k + 1))) *
        stepT n (j + 1) (k + 1) = ∑ k ∈ Finset.range N, ((n : ℂ) + 2 * (k + 1)) /
        (((k : ℂ) + 1) * (n + (k + 1))) * stepT n j (k + 1) +
        (∑ k ∈ Finset.range N, ((n : ℂ) + 2 * (k + 1)) * stepT n (j + 1) (k + 1)) /
          (((j : ℂ) + 1) * (n + j + 1)) := by
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hnk : ((n : ℂ) + (k + 1)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + k)
      have h3 := stepT_succ_left n j (k + 1)
      push_cast at h3
      have h4 : stepT n j (k + 1) = ((j : ℂ) + 1 - (k + 1)) * ((n : ℂ) + j + 1 + (k + 1)) *
          stepT n (j + 1) (k + 1) / (((j : ℂ) + 1) * (n + j + 1)) := by
        rw [eq_div_iff (mul_ne_zero hj hnj), h3]; ring
      rw [h4]
      field_simp
      ring
    rw [h2, ih (by omega), h1, ← add_assoc, harmonicC_succ]
    push_cast
    field_simp
    ring

theorem sum_alt_harmonic_stepT {m : ℕ} (hm : m ≠ 0) (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 + 2 * (k : ℂ)) * harmonicC k * (-1) ^ k * stepT 1 m k =
      1 / m * (-((m : ℂ) + 1) / 2 + (-1) ^ N * ((m : ℂ) + N + 1) * stepT 1 m N *
        (((m : ℂ) - N) / (2 * m) - N * harmonicC N)) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
  induction N with
  | zero =>
    rw [stepT_zero, Finset.sum_range_zero, Nat.cast_zero, pow_zero, zero_mul, sub_zero, sub_zero]
    field_simp
    ring
  | succ N ih =>
    have hN : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    have h1 := stepT_succ 1 m N
    push_cast at h1
    have h2 : ((m : ℂ) + (N + 1 : ℕ) + 1) * stepT 1 m (N + 1) = ((m : ℂ) - N) * stepT 1 m N := by
      rw [← h1]; push_cast; ring
    rw [Finset.sum_range_succ, ih, mul_assoc ((-1) ^ (N + 1)), h2, harmonicC_succ]
    push_cast
    field_simp
    ring

/-! ### Bessel series to power series -/

theorem hasSum_besselJ_step2 (n : ℕ) (z : ℂ) {β : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hβ : ∀ k, ‖β k‖ ≤ B * 4 ^ k) : ∃ V : ℂ,
    HasSum (fun j : ℕ => (∑ k ∈ Finset.range (j + 1), β k * (-1) ^ k * stepT n j k) /
      ((j ! : ℂ) * ((n + j)! : ℂ)) * (-(1 / 4 * z ^ 2)) ^ j) V ∧
    HasSum (fun k : ℕ => β k * besselJ ((n + 2 * k : ℕ) : ℂ) z) ((1 / 2 * z) ^ n * V) := by
  set u : ℂ := 1 / 4 * z ^ 2 with hu
  set F : ℕ × ℕ → ℂ := fun p => β p.1 * (-1) ^ p.1 /
    ((p.2 ! : ℂ) * ((n + 2 * p.1 + p.2)! : ℂ)) * (-u) ^ (p.1 + p.2) with hF
  have hFs : Summable F := by
    refine Summable.of_norm_bounded (((Real.summable_pow_div_factorial (4 * ‖u‖)).mul_of_nonneg
      (Real.summable_pow_div_factorial ‖u‖) (fun _ => by positivity)
      (fun _ => by positivity)).mul_left B) fun p => ?_
    obtain ⟨k, i⟩ := p
    simp only [hF]
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_neg, norm_one, one_pow,
      mul_one, Complex.norm_natCast, Complex.norm_natCast]
    have h1 : ((k ! : ℕ) : ℝ) ≤ ((n + 2 * k + i)! : ℕ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have h2 : (0 : ℝ) < k ! := by positivity
    calc _ ≤ B * 4 ^ k / ((i ! : ℝ) * (k ! : ℝ)) * ‖u‖ ^ (k + i) := by gcongr; exact hβ k
      _ = _ := by rw [pow_add, mul_pow]; field_simp
  refine ⟨∑' p, F p, ?_, ?_⟩
  · have h1 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.2 hFs.hasSum
    refine (h1.sigma fun j => hasSum_fintype _).congr_fun fun j => ?_
    rw [Finset.univ_eq_attach]
    rw [show ∑ b ∈ (Finset.antidiagonal j).attach,
      (F ∘ Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) ⟨j, b⟩ = ∑ p ∈ Finset.antidiagonal j, F p
        from Finset.sum_attach (Finset.antidiagonal j) F,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    simp only [hF]
    rw [show n + 2 * k + (j - k) = n + j + k by omega, show k + (j - k) = j by omega,
      mul_div_assoc (β k * (-1) ^ k), ← stepT_eq n hk']
    ring
  · have h1 : ∀ k, HasSum (fun i => F (k, i)) (β k * (-1) ^ k * (-u) ^ k *
        besselE ((n + 2 * k : ℕ) : ℂ) z) := fun k => by
      have hs := ((besselC_entire ((n + 2 * k : ℕ) : ℂ)).summable u).hasSum
      refine (hs.mul_left (β k * (-1) ^ k * (-u) ^ k)).congr_fun fun i => ?_
      simp only [hF]
      rw [besselC, show ((n + 2 * k : ℕ) : ℂ) + i + 1 = ((n + 2 * k + i : ℕ) : ℂ) + 1 by push_cast; ring,
        Complex.Gamma_nat_eq_factorial, pow_add, neg_pow u i]
      ring
    refine ((hFs.hasSum.prod_fiberwise h1).mul_left ((1 / 2 * z) ^ n)).congr_fun fun k => ?_
    have e : (-1 : ℂ) ^ k * (-u) ^ k = (1 / 2 * z) ^ (2 * k) := by
      rw [← mul_pow, pow_mul]; congr 1; rw [hu]; ring
    rw [besselJ_nat_eq, pow_add]
    linear_combination (-(β k * (1 / 2 * z) ^ n * besselE ((n + 2 * k : ℕ) : ℂ) z)) * e

/-! ### DLMF 10.23.16 and 10.23.17 -/

/-- `∂J_ν(z)/∂ν` at `ν = n` as a Bessel series. -/
theorem hasSum_besselJD_nat (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => (-1) ^ (k + 1) * ((n : ℂ) + 2 * (k + 1)) / (((k : ℂ) + 1) * (n + (k + 1))) *
      besselJ (n + 2 * (k + 1)) z)
      ((log (1 / 2 * z) - digamma (n + 1)) * besselJ n z - deriv (fun ν => besselJ ν z) n) := by
  set β : ℕ → ℂ := fun k => (-1) ^ k * ((n : ℂ) + 2 * k) / ((k : ℂ) * (n + k)) with hβ
  have hb : ∀ k, ‖β k‖ ≤ 2 * 4 ^ k := fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hβ]
    · have e : β k = (-1) ^ k * (((n + 2 * k : ℕ) : ℂ) / ((k * (n + k) : ℕ) : ℂ)) := by
        simp only [hβ]; push_cast; ring
      rw [e, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_div, Complex.norm_natCast,
        Complex.norm_natCast]
      have h1 : ((n + 2 * k : ℕ) : ℝ) / ((k * (n + k) : ℕ) : ℝ) ≤ 2 := by
        rw [div_le_iff₀ (by exact_mod_cast Nat.mul_pos hk (by omega))]
        exact_mod_cast (by nlinarith [Nat.mul_le_mul_right (n + k) hk] :
          n + 2 * k ≤ 2 * (k * (n + k)))
      have h2 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
      linarith
  obtain ⟨V, h1, h2⟩ := hasSum_besselJ_step2 n z zero_le_two hb
  have hcoef : ∀ j, ∑ k ∈ Finset.range (j + 1), β k * (-1) ^ k * stepT n j k =
      harmonicC (n + j) - harmonicC n := fun j => by
    rw [Finset.sum_range_succ', ← sum_harmonic_stepT n le_rfl]
    have e0 : β 0 = 0 := by simp [hβ]
    rw [e0, zero_mul, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e1 : ((-1 : ℂ) ^ (k + 1)) * (-1) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
    simp only [hβ]
    push_cast
    linear_combination (((n : ℂ) + 2 * (k + 1)) / (((k : ℂ) + 1) * (n + (k + 1))) *
      stepT n j (k + 1)) * e1
  have hE := ((besselC_entire (n : ℂ)).summable (1 / 4 * z ^ 2)).hasSum
  have hD : HasSum (fun j => besselCD n j * (1 / 4 * z ^ 2) ^ j)
      (-(V + digamma (n + 1) * besselE n z)) := by
    refine ((h1.add (hE.mul_left (digamma (n + 1)))).neg).congr_fun fun j => ?_
    have h3 := digamma_succ_sub_one (n + j)
    have h4 := digamma_succ_sub_one n
    rw [hcoef, besselCD_nat, ← h3, ← h4, besselC, show (n : ℂ) + j + 1 = ((n + j : ℕ) : ℂ) + 1 by
      push_cast; ring, Complex.Gamma_nat_eq_factorial, neg_pow (1 / 4 * z ^ 2)]
    ring
  have hval : (1 / 2 * z) ^ n * V =
      (log (1 / 2 * z) - digamma (n + 1)) * besselJ n z - deriv (fun ν => besselJ ν z) n := by
    rw [(hasDerivAt_besselJ_nu (n : ℂ) hz).deriv, qser, pseries, hD.tsum_eq, cpow_natCast,
      besselJ_nat_eq]
    ring
  rw [hval] at h2
  have h3 := (hasSum_nat_add_iff' 1).2 h2
  rw [Finset.sum_range_one, show β 0 = 0 by simp [hβ], zero_mul, sub_zero] at h3
  refine h3.congr_fun fun k => ?_
  simp only [hβ]
  push_cast
  ring

/-- **DLMF 10.23.17**: `Y_n(z) = −n!(½z)^{−n}/π·∑_{k<n} (½z)^kJ_k(z)/(k!(n−k))
+ (2/π)(ln(½z) − ψ(n+1))J_n(z) − (2/π)∑_{k≥1} (−1)^k(n+2k)J_{n+2k}(z)/(k(n+k))`, `z ≠ 0`. -/
theorem dlmf_10_23_17 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (Summable fun k : ℕ => (-1) ^ (k + 1) * ((n : ℂ) + 2 * (k + 1)) /
      (((k : ℂ) + 1) * (n + (k + 1))) * besselJ (n + 2 * (k + 1)) z) ∧
    besselY n z = -(n ! * ((1 / 2 * z) ^ n)⁻¹ / π) * ∑ k ∈ Finset.range n,
        (1 / 2 * z) ^ k * besselJ k z / (k ! * ((n : ℂ) - k)) +
      2 / π * (log (1 / 2 * z) - digamma (n + 1)) * besselJ n z -
      2 / π * ∑' k : ℕ, (-1) ^ (k + 1) * ((n : ℂ) + 2 * (k + 1)) / (((k : ℂ) + 1) * (n + (k + 1))) *
        besselJ (n + 2 * (k + 1)) z := by
  have h := hasSum_besselJD_nat n hz
  refine ⟨h.summable, ?_⟩
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  have hw : (1 / 2 * z) ^ n ≠ 0 := pow_ne_zero _ (mul_ne_zero (by norm_num) hz)
  rw [h.tsum_eq, dlmf_10_15_3 hz n]
  generalize ∑ k ∈ Finset.range n, (1 / 2 * z) ^ k * besselJ k z / (k ! * ((n : ℂ) - k)) = Q
  generalize (1 / 2 * z) ^ n = W at *
  field_simp
  ring

/-- **DLMF 10.23.16**: `Y_0(z) = (2/π)(ln(½z) + γ)J_0(z) − (4/π)∑_{k≥1} (−1)^kJ_{2k}(z)/k`, `z ≠ 0`. -/
theorem dlmf_10_23_16 {z : ℂ} (hz : z ≠ 0) :
    (Summable fun k : ℕ => (-1) ^ (k + 1) * besselJ (2 * (k + 1)) z / ((k : ℂ) + 1)) ∧
    besselY 0 z = 2 / π * (log (1 / 2 * z) + Real.eulerMascheroniConstant) * besselJ 0 z -
      4 / π * ∑' k : ℕ, (-1) ^ (k + 1) * besselJ (2 * (k + 1)) z / ((k : ℂ) + 1) := by
  obtain ⟨h1, h2⟩ := dlmf_10_23_17 0 hz
  have e : (fun k : ℕ => (-1) ^ (k + 1) * (((0 : ℕ) : ℂ) + 2 * (k + 1)) /
      (((k : ℂ) + 1) * (((0 : ℕ) : ℂ) + (k + 1))) * besselJ (((0 : ℕ) : ℂ) + 2 * (k + 1)) z) =
      fun k : ℕ => 2 * ((-1) ^ (k + 1) * besselJ (2 * (k + 1)) z / ((k : ℂ) + 1)) := funext fun k => by
    have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    simp only [Nat.cast_zero, zero_add]
    field_simp
  rw [e] at h1 h2
  have h3 : digamma 1 = -Real.eulerMascheroniConstant := by
    have := digamma_nat_add_one 0
    simpa using this
  refine ⟨(summable_mul_left_iff two_ne_zero).1 h1, ?_⟩
  rw [tsum_mul_left] at h2
  simp only [Nat.cast_zero, zero_add, Finset.range_zero, Finset.sum_empty, mul_zero, h3] at h2
  rw [h2]; ring

/-! ### DLMF 10.22.12 -/

/-- `2∑_{k≥0} (2k+1)H_kJ_{2k+1}(z) = z∑_{n≥1} (−1)^{n−1}(¼z²)ⁿ/(2n(n!)²)`, `z ∈ ℂ`. -/
theorem hasSum_harmonic_besselJ_odd_complex (z : ℂ) :
    HasSum (fun k : ℕ => 2 * ((1 + 2 * (k : ℂ)) * harmonicC k * besselJ (1 + 2 * k) z))
      (z * qser oneSubJ0Coeff z) := by
  have hnat : ∀ k : ℕ, (1 + 2 * k) * k ≤ 4 ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · norm_num
      · rw [pow_succ]; nlinarith
  obtain ⟨V, h1, h2⟩ := hasSum_besselJ_step2 1 z (β := fun k => (1 + 2 * (k : ℂ)) * harmonicC k)
    zero_le_one fun k => by
      rw [norm_mul, show (1 + 2 * (k : ℂ)) = ((1 + 2 * k : ℕ) : ℂ) by push_cast; ring,
        Complex.norm_natCast, one_mul]
      calc _ ≤ ((1 + 2 * k : ℕ) : ℝ) * k := by gcongr; exact norm_harmonicC_le k
        _ ≤ 4 ^ k := by exact_mod_cast hnat k
  have hV : V = qser oneSubJ0Coeff z := by
    rw [qser, pseries]
    refine h1.unique ((oneSubJ0Coeff_entire.summable (1 / 4 * z ^ 2)).hasSum.congr_fun
      fun m => ?_)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [oneSubJ0Coeff, harmonicC]
    · have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
      have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      have hf : (m ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
      have hs : (-1 : ℂ) ^ m = -(-1) ^ (m - 1) := by
        obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
        rw [pow_succ, Nat.add_sub_cancel]; ring
      rw [sum_alt_harmonic_stepT hm.ne', stepT_of_lt 1 (Nat.lt_succ_self m), oneSubJ0Coeff,
        ite_eq_right hm.ne', neg_pow (1 / 4 * z ^ 2), hs, add_comm 1 m, Nat.factorial_succ]
      push_cast
      field_simp
      ring
  rw [hV] at h2
  have h3 := h2.mul_left 2
  have e : 2 * ((1 / 2 * z) ^ 1 * qser oneSubJ0Coeff z) =
      z * qser oneSubJ0Coeff z := by ring
  rw [e] at h3
  refine h3.congr_fun fun k => ?_
  push_cast; ring

theorem hasSum_harmonic_besselJ_odd {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => 2 * ((1 + 2 * (k : ℂ)) * harmonicC k * besselJ (1 + 2 * k) x))
      (x * ∫ t in (0 : ℝ)..x, (1 - besselJ 0 (t : ℂ)) / t) := by
  rw [integral_one_sub_besselJ_zero_div hx.le]
  exact hasSum_harmonic_besselJ_odd_complex x

/-- `z = 2∑_{k≥0} (2k+1)J_{2k+1}(z)` (10.23.15 at `ν = 1`). -/
theorem hasSum_odd_besselJ {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => 2 * ((1 + 2 * (k : ℂ)) * besselJ (1 + 2 * k) z)) z := by
  have h := (dlmf_10_23_15 (ν := 1) (fun n e => by
    have := congrArg Complex.re e
    simp at this
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith) hz).mul_left 2
  rw [cpow_one, show 2 * (1 / 2 * z) = z by ring] at h
  refine h.congr_fun fun k => ?_
  have hf : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [add_comm (1 : ℂ) k, Complex.Gamma_nat_eq_factorial]
  field_simp

/-- **DLMF 10.22.12**, first equality:
`x∫_0^x (1 − J_0(t))/t dt = 2∑_{k≥0} (2k+3)(ψ(k+2) − ψ(1))J_{2k+3}(x)`. -/
theorem dlmf_10_22_12 {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => 2 * ((2 * (k : ℂ) + 3) * (digamma (k + 2) - digamma 1) *
      besselJ (2 * k + 3) x)) (x * ∫ t in (0 : ℝ)..x, (1 - besselJ 0 (t : ℂ)) / t) := by
  have h := (hasSum_nat_add_iff' 1).2 (hasSum_harmonic_besselJ_odd hx)
  rw [Finset.sum_range_one, show harmonicC 0 = 0 by simp [harmonicC], mul_zero, zero_mul, mul_zero,
    sub_zero] at h
  refine h.congr_fun fun k => ?_
  rw [← digamma_succ_sub_one]
  push_cast
  rw [show (k : ℂ) + 1 + 1 = k + 2 by ring, show 1 + 2 * ((k : ℂ) + 1) = 2 * k + 3 by ring]

/-- **DLMF 10.22.12**, second equality:
`x∫_0^x (1 − J_0(t))/t dt = x − 2J_1(x) + 2∑_{k≥0} (2k+5)(ψ(k+3) − ψ(1) − 1)J_{2k+5}(x)`. -/
theorem dlmf_10_22_12_second {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => 2 * ((2 * (k : ℂ) + 5) * (digamma (k + 3) - digamma 1 - 1) *
      besselJ (2 * k + 5) x))
      ((x * ∫ t in (0 : ℝ)..x, (1 - besselJ 0 (t : ℂ)) / t) - (x - 2 * besselJ 1 x)) := by
  have h := (hasSum_nat_add_iff' 2).2 ((hasSum_harmonic_besselJ_odd hx).sub
    (hasSum_odd_besselJ (ofReal_ne_zero.2 hx.ne')))
  have h0 : harmonicC 0 = 0 := by simp [harmonicC]
  have h1 : harmonicC 1 = 1 := by simp [harmonicC]
  rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1] at h
  convert h using 1
  · funext k
    rw [← digamma_succ_sub_one]
    push_cast
    rw [show (k : ℂ) + 2 + 1 = k + 3 by ring, show 1 + 2 * ((k : ℂ) + 2) = 2 * k + 5 by ring]
    ring
  · simp only [Nat.cast_zero, mul_zero, add_zero]; ring

end Azurite.DLMF
