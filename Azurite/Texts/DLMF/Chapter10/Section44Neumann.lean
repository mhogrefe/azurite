/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section23Examples
public import Azurite.Texts.DLMF.Chapter10.Section44

@[expose] public section

/-!
# DLMF §10.44(iii): Neumann-type expansions

**10.44.4** is 10.23.15 at `iz` with the power of `z` split off (`plane_zero`). **10.44.6** is 10.23.17 at
`cz`, `c = ±i`, with `K_n(z) = ½πc^{n+1}(J_n + cY_n)(cz)` (10.27.8, 10.4.3); the sign is chosen so that
`ln(cz) = ln z + ½πc`. **10.44.5** is the case `n = 0`.
-/

open Complex Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

/-- **DLMF 10.44.4**, `ν ≠ 0, −1, −2, …`:
`(½z)^ν = ∑_{k≥0} (−1)^k(ν+2k)Γ(ν+k)/k!·I_{ν+2k}(z)`. -/
theorem dlmf_10_44_4 {ν : ℂ} (hν : ∀ n : ℕ, ν ≠ -n) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => (-1) ^ k * (ν + 2 * k) * Gamma (ν + k) / (k ! : ℂ) * besselI (ν + 2 * k) z)
      ((1 / 2 * z) ^ ν) := by
  have h := (plane_zero hν (I * z)).mul_left ((1 / 2 * z) ^ ν)
  rw [mul_one] at h
  refine h.congr_fun fun k => ?_
  have e : (-(1 / 4 * (I * z) ^ 2)) ^ k = (1 / 2 * z) ^ (2 * k) := by
    rw [pow_mul, mul_pow I, I_sq]; congr 1; ring
  rw [e, besselI_eq_mul_besselE, show ν + 2 * (k : ℂ) = ν + ((2 * k : ℕ) : ℂ) by push_cast; ring,
    cpow_add _ _ (mul_ne_zero (by norm_num) hz), cpow_natCast]
  ring

/-- `K_n(z) = ½πc^{n+1}(J_n + cY_n)(cz)` with `c = ±i` such that `ln(½cz) = ln(½z) + ½πc`. -/
theorem exists_besselK_nat_eq (n : ℕ) {z : ℂ} (hz : z ≠ 0) : ∃ c : ℂ, (c = I ∨ c = -I) ∧
    log (1 / 2 * (c * z)) = log (1 / 2 * z) + π / 2 * c ∧
    besselK n z = π / 2 * c ^ (n + 1) * (besselJ n (c * z) + c * besselY n (c * z)) := by
  have hl : ∀ {x : ℂ}, x ≠ 0 → log (1 / 2 * x) = Real.log (1 / 2) + log x := fun {x} hx => by
    rw [← log_ofReal_mul (by norm_num : (0 : ℝ) < 1 / 2) hx]; push_cast; rfl
  have hp : ∀ {c h : ℂ}, cexp h = c → cexp (n * h) = c ^ n := fun {c h} e => by
    rw [Complex.exp_natCast_mul, e]
  rcases le_or_gt (arg z) (π / 2) with ha | ha
  · have e0 := hp Complex.exp_pi_div_two_mul_I
    refine ⟨I, Or.inl rfl, ?_, ?_⟩
    · rw [hl (mul_ne_zero I_ne_zero hz), hl hz, log_I_mul_of_arg hz ha, add_assoc]
    · rw [(dlmf_10_27_8 n hz).1 ha, hankelH1, show (n : ℂ) * π * I / 2 = n * (π / 2 * I) by ring, e0]
      ring
  · have ha' : -(π / 2) < arg z := by linarith [Real.pi_pos]
    have e0 : cexp (n * -(π / 2 * I)) = (-I) ^ n := hp (by
      rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I])
    refine ⟨-I, Or.inr rfl, ?_, ?_⟩
    · rw [hl (neg_I_mul_ne hz), hl hz, log_neg_I_mul_of_arg hz ha']; ring
    · rw [(dlmf_10_27_8 n hz).2 ha', hankelH2, show -((n : ℂ) * π * I / 2) = n * -(π / 2 * I) by ring, e0]
      ring

/-- **DLMF 10.44.6**: `K_n(z) = ½n!(½z)^{−n}∑_{k<n} (−1)^k(½z)^kI_k(z)/(k!(n−k))
+ (−1)^{n−1}(ln(½z) − ψ(n+1))I_n(z) + (−1)^n∑_{k≥1} (n+2k)I_{n+2k}(z)/(k(n+k))`, `z ≠ 0`, `n = 0, 1, …`. -/
theorem dlmf_10_44_6 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (Summable fun k : ℕ => ((n : ℂ) + 2 * (k + 1)) / (((k : ℂ) + 1) * (n + (k + 1))) *
      besselI (n + 2 * (k + 1)) z) ∧
    besselK n z = n ! * ((1 / 2 * z) ^ n)⁻¹ / 2 * ∑ k ∈ Finset.range n,
        (-1) ^ k * ((1 / 2 * z) ^ k * besselI k z / (k ! * ((n : ℂ) - k))) +
      (-1) ^ (n + 1) * (log (1 / 2 * z) - digamma (n + 1)) * besselI n z +
      (-1) ^ n * ∑' k : ℕ, ((n : ℂ) + 2 * (k + 1)) / (((k : ℂ) + 1) * (n + (k + 1))) *
        besselI (n + 2 * (k + 1)) z := by
  obtain ⟨c, hc, hl, hK⟩ := exists_besselK_nat_eq n hz
  have hc0 := ne_zero_of_I hc
  have hc2 := sq_eq_neg_one_of hc
  have hJ : ∀ k : ℕ, besselJ k (c * z) = c ^ k * besselI k z := fun k => by
    have := besselJ_int_mul_of hc k z
    simpa using this
  obtain ⟨hs, hY⟩ := dlmf_10_23_17 n (mul_ne_zero hc0 hz)
  have hcn : (c ^ n) ≠ 0 := pow_ne_zero _ hc0
  have hcc : c ^ n * c ^ n = (-1) ^ n := by rw [← mul_pow, ← sq, hc2]
  have hterm : ∀ k : ℕ, (-1) ^ (k + 1) * ((n : ℂ) + 2 * (k + 1)) / (((k : ℂ) + 1) * (n + (k + 1))) *
      besselJ (n + 2 * (k + 1)) (c * z) = c ^ n * (((n : ℂ) + 2 * (k + 1)) /
        (((k : ℂ) + 1) * (n + (k + 1))) * besselI (n + 2 * (k + 1)) z) := fun k => by
    have h1 := hJ (n + 2 * (k + 1))
    push_cast at h1
    have h2 : (-1 : ℂ) ^ (k + 1) * (-1) ^ (k + 1) = 1 := by rw [← mul_pow]; simp
    rw [h1, pow_add c, pow_mul c, hc2]
    linear_combination (c ^ n * (((n : ℂ) + 2 * (k + 1)) /
        (((k : ℂ) + 1) * (n + (k + 1))) * besselI (n + 2 * (k + 1)) z)) * h2
  simp only [hterm] at hs hY
  refine ⟨(summable_mul_left_iff hcn).1 hs, ?_⟩
  rw [tsum_mul_left, hl, hJ n] at hY
  have hS : ∑ k ∈ Finset.range n, (1 / 2 * (c * z)) ^ k * besselJ k (c * z) / (k ! * ((n : ℂ) - k)) =
      ∑ k ∈ Finset.range n, (-1) ^ k * ((1 / 2 * z) ^ k * besselI k z / (k ! * ((n : ℂ) - k))) :=
    Finset.sum_congr rfl fun k _ => by
      have e : (1 / 2 * (c * z)) ^ k * c ^ k = (-1) ^ k * (1 / 2 * z) ^ k := by
        rw [← mul_pow, ← mul_pow]; congr 1; linear_combination (1 / 2 * z) * hc2
      rw [hJ]
      linear_combination (besselI k z / (k ! * ((n : ℂ) - k))) * e
  have hzp : ((1 / 2 * (c * z)) ^ n)⁻¹ = (c ^ n)⁻¹ * ((1 / 2 * z) ^ n)⁻¹ := by
    rw [← mul_inv, ← mul_pow]; congr 2; ring
  rw [hS, hzp] at hY
  rw [hK, hY, hJ n, pow_succ (-1 : ℂ) n, ← hcc, pow_succ c n]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  generalize ∑ k ∈ Finset.range n, (-1) ^ k * ((1 / 2 * z) ^ k * besselI k z / (k ! * ((n : ℂ) - k))) = S1
  generalize (∑' k : ℕ, ((n : ℂ) + 2 * (k + 1)) / (((k : ℂ) + 1) * (n + (k + 1))) *
        besselI (n + 2 * (k + 1)) z) = S2
  generalize log (1 / 2 * z) = L
  generalize digamma (n + 1) = P
  generalize besselI n z = In
  generalize ((1 / 2 * z) ^ n)⁻¹ = Z
  generalize c ^ n = C at hcn ⊢
  have e : π / 2 * (C * c) * (C * In + c * (-(n ! * (C⁻¹ * Z) / π) * S1 +
      2 / π * (L + π / 2 * c - P) * (C * In) - 2 / π * (C * S2))) =
      π / 2 * C ^ 2 * c * (1 + c ^ 2) * In - c ^ 2 * n ! * Z / 2 * S1 + c ^ 2 * C ^ 2 * (L - P) * In -
        c ^ 2 * C ^ 2 * S2 := by
    field_simp; ring
  rw [e]
  linear_combination (π / 2 * C ^ 2 * c * In - n ! * Z / 2 * S1 + C ^ 2 * (L - P) * In - C ^ 2 * S2) * hc2

/-- **DLMF 10.44.5**: `K_0(z) = −(ln(½z) + γ)I_0(z) + 2∑_{k≥1} I_{2k}(z)/k`, `z ≠ 0`. -/
theorem dlmf_10_44_5 {z : ℂ} (hz : z ≠ 0) :
    (Summable fun k : ℕ => besselI (2 * (k + 1)) z / ((k : ℂ) + 1)) ∧
    besselK 0 z = -(log (1 / 2 * z) + Real.eulerMascheroniConstant) * besselI 0 z +
      2 * ∑' k : ℕ, besselI (2 * (k + 1)) z / ((k : ℂ) + 1) := by
  obtain ⟨h1, h2⟩ := dlmf_10_44_6 0 hz
  have hterm : ∀ k : ℕ, (((0 : ℕ) : ℂ) + 2 * (k + 1)) / (((k : ℂ) + 1) * (((0 : ℕ) : ℂ) + (k + 1))) *
      besselI (((0 : ℕ) : ℂ) + 2 * (k + 1)) z = 2 * (besselI (2 * (k + 1)) z / ((k : ℂ) + 1)) := fun k => by
    have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    rw [Nat.cast_zero, zero_add, zero_add]; field_simp
  simp only [hterm] at h1 h2
  refine ⟨(summable_mul_left_iff two_ne_zero).1 h1, ?_⟩
  rw [tsum_mul_left] at h2
  simp only [Nat.cast_zero, zero_add, Finset.range_zero, Finset.sum_empty, mul_zero, pow_one, pow_zero,
    one_mul] at h2
  have hψ : digamma 1 = -(Real.eulerMascheroniConstant : ℂ) := Complex.digamma_one
  rw [h2, hψ]; ring

end Azurite.DLMF
