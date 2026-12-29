/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section49

@[expose] public section

/-!
# DLMF §10.60(ii): Duplication formulas

**10.60.4**, **10.60.5**, **10.60.6** (`dlmf_10_60_4`, `dlmf_10_60_5`, `dlmf_10_60_6`), for all `z ≠ 0`.

Method, different from DLMF's: with `w_{n,m} = (−1)^{n−m}(2m + 1)/((n − m)!(n + m + 1)!)` (`dupW`), 10.60.6 is
`S_n := ∑_{m ≤ n} w_{n,m}z𝗄_m(z)² = πz^{−n}𝗄_n(2z)/n! =: G_n`. Both sides satisfy
`(zS_n′)′ = z(4S_n + (2n + 1)(2n + 2)S_{n+1})`: `S_n` since `(z(z𝗄_m²)′)′ = z²(𝗄_{m−1}² + 2𝗄_m² + 𝗄_{m+1}²)`, `𝗄_{−1} = 𝗄_0`, and by a
second-order recurrence of `w` in `m` (`sum_dupW`). So 10.60.6 follows by induction on `n` from `n = 0`. By 10.47.13 it gives
`𝗁⁽¹⁾_n(2z)` and `𝗁⁽²⁾_n(2z)` in terms of squares, hence 10.60.4 and 10.60.5. (DLMF: 10.23.8 with `ν = −n − ½`, `α = π`.)
-/

open Complex Filter Topology
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The weights -/

/-- `(−1)^{n−m}(2m + 1)/((n − m)!(n + m + 1)!)`, `0` for `m > n`. -/
noncomputable def dupW (n m : ℕ) : ℂ :=
  if m ≤ n then (-1) ^ (n - m) * (2 * m + 1) / (((n - m)! : ℂ) * ((n + m + 1)! : ℂ)) else 0

theorem dupW_of_lt {n m : ℕ} (h : n < m) : dupW n m = 0 := ite_eq_right (by omega)

theorem dupW_rec_zero (n : ℕ) : -dupW n 0 + dupW n 1 = (2 * n + 1) * (2 * n + 2) * dupW (n + 1) 0 := by
  rcases n with _ | n
  · simp [dupW, Nat.factorial]; norm_num
  · have h1 : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    have h2 : ((n + 2)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h3 : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    have h4 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 1))
    have h5 : (n : ℂ) + 3 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 2))
    rw [dupW, dupW, dupW, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), show n + 1 - 0 = n + 1 by omega,
      show n + 1 - 1 = n by omega, show n + 1 + 1 - 0 = n + 1 + 1 by omega, show n + 1 + 0 + 1 = n + 2 by omega,
      show n + 1 + 1 + 1 = n + 2 + 1 by omega, show n + 1 + 1 + 0 + 1 = n + 2 + 1 by omega, Nat.factorial_succ (n + 2),
      Nat.factorial_succ (n + 1), Nat.factorial_succ n, pow_succ, pow_succ]
    push_cast
    rw [show (n : ℂ) + 2 + 1 = n + 3 by ring, show (n : ℂ) + 1 + 1 = n + 2 by ring]
    field_simp
    ring

theorem dupW_rec_succ (n m : ℕ) : dupW n m - 2 * dupW n (m + 1) + dupW n (m + 2) =
    (2 * n + 1) * (2 * n + 2) * dupW (n + 1) (m + 1) := by
  rcases lt_trichotomy n (m + 1) with h | h | h
  · rcases (by omega : n = m ∨ n < m) with rfl | h'
    · have h2 : ((n + n)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have h3 : (2 * n + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * n))
      have h4 : (2 * n + 2 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * n + 1))
      have h5 : (2 * n + 3 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * n + 2))
      rw [dupW_of_lt (by omega : n < n + 1), dupW_of_lt (by omega : n < n + 2), dupW, dupW, ite_eq_left le_rfl, ite_eq_left le_rfl,
        Nat.sub_self, Nat.sub_self, show n + 1 + (n + 1) + 1 = n + n + 1 + 1 + 1 by omega, Nat.factorial_succ (n + n + 1 + 1),
        Nat.factorial_succ (n + n + 1), Nat.factorial_succ (n + n), Nat.factorial_zero]
      push_cast
      rw [show (n : ℂ) + n + 1 + 1 + 1 = 2 * n + 3 by ring, show (n : ℂ) + n + 1 + 1 = 2 * n + 2 by ring,
        show (n : ℂ) + n + 1 = 2 * n + 1 by ring]
      field_simp
      ring
    · rw [dupW_of_lt h', dupW_of_lt h, dupW_of_lt (by omega), dupW_of_lt (by omega)]; ring
  · subst h
    have h2 : ((m + m + 2)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h4 : (2 * m + 3 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * m + 2))
    have h5 : (2 * m + 4 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * m + 3))
    rw [dupW_of_lt (by omega : m + 1 < m + 2), dupW, dupW, dupW, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      show m + 1 - m = 1 by omega, show m + 1 - (m + 1) = 0 by omega, show m + 1 + 1 - (m + 1) = 1 by omega,
      show m + 1 + m + 1 = m + m + 2 by omega, show m + 1 + (m + 1) + 1 = m + m + 2 + 1 by omega,
      show m + 1 + 1 + (m + 1) + 1 = m + m + 2 + 1 + 1 by omega, Nat.factorial_succ (m + m + 2 + 1), Nat.factorial_succ (m + m + 2),
      Nat.factorial_zero, Nat.factorial_one]
    push_cast
    rw [show (m : ℂ) + m + 2 + 1 + 1 = 2 * m + 4 by ring, show (m : ℂ) + m + 2 + 1 = 2 * m + 3 by ring]
    field_simp
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, n = m + 2 + j := ⟨n - m - 2, by omega⟩
    have h1 : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 j.factorial_ne_zero
    have h2 : ((2 * m + j + 3)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h3 : (j : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j
    have h4 : (j : ℂ) + 2 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (j + 1))
    have h5 : (2 * m + j + 4 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * m + j + 3))
    have h6 : (2 * m + j + 5 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * m + j + 4))
    rw [dupW, dupW, dupW, dupW, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      show m + 2 + j - m = j + 1 + 1 by omega, show m + 2 + j - (m + 1) = j + 1 by omega, show m + 2 + j - (m + 2) = j by omega,
      show m + 2 + j + 1 - (m + 1) = j + 1 + 1 by omega, show m + 2 + j + m + 1 = 2 * m + j + 3 by omega,
      show m + 2 + j + (m + 1) + 1 = 2 * m + j + 3 + 1 by omega, show m + 2 + j + (m + 2) + 1 = 2 * m + j + 3 + 1 + 1 by omega,
      show m + 2 + j + 1 + (m + 1) + 1 = 2 * m + j + 3 + 1 + 1 by omega, Nat.factorial_succ (2 * m + j + 3 + 1),
      Nat.factorial_succ (2 * m + j + 3), Nat.factorial_succ (j + 1), Nat.factorial_succ j, pow_succ, pow_succ]
    push_cast
    rw [show (2 : ℂ) * m + j + 3 + 1 + 1 = 2 * m + j + 5 by ring, show (2 : ℂ) * m + j + 3 + 1 = 2 * m + j + 4 by ring,
      show (j : ℂ) + 1 + 1 = j + 2 by ring]
    field_simp
    ring

/-- `∑_m w_{n,m}(a_{m+1} + 2a_m + a_{m−1}) = 4∑_m w_{n,m}a_m + (2n + 1)(2n + 2)∑_m w_{n+1,m}a_m`, `a_{−1} = a_0`; here
`c_0 = a_0`, `c_{m+1} = a_m`. -/
theorem sum_dupW (n : ℕ) (a c : ℕ → ℂ) (h0 : c 0 = a 0) (hc : ∀ m, c (m + 1) = a m) :
    ∑ m ∈ Finset.range (n + 1), dupW n m * (a (m + 1) + 2 * a m + c m) =
      4 * ∑ m ∈ Finset.range (n + 1), dupW n m * a m +
        (2 * n + 1) * (2 * n + 2) * ∑ m ∈ Finset.range (n + 2), dupW (n + 1) m * a m := by
  have z1 : dupW n (n + 1) = 0 := dupW_of_lt (by omega)
  have z2 : dupW n (n + 2) = 0 := dupW_of_lt (by omega)
  -- all sums from `0` to `n + 1`, the first term split off
  have e1 : ∑ m ∈ Finset.range (n + 1), dupW n m * a (m + 1) = ∑ m ∈ Finset.range (n + 1), dupW n m * a (m + 1) := rfl
  have e2 : ∑ m ∈ Finset.range (n + 1), dupW n m * a m = ∑ m ∈ Finset.range (n + 1), dupW n (m + 1) * a (m + 1) + dupW n 0 * a 0 := by
    rw [← Finset.sum_range_succ' (fun m => dupW n m * a m), Finset.sum_range_succ _ (n + 1), z1]; ring
  have e3 : ∑ m ∈ Finset.range (n + 1), dupW n m * c m =
      ∑ m ∈ Finset.range (n + 1), dupW n (m + 2) * a (m + 1) + dupW n 1 * a 0 + dupW n 0 * a 0 := by
    have h1 : ∑ m ∈ Finset.range (n + 1), dupW n m * c m = ∑ m ∈ Finset.range (n + 1 + 1 + 1), dupW n m * c m := by
      rw [Finset.sum_range_succ _ (n + 1 + 1), Finset.sum_range_succ _ (n + 1), z1, z2]; ring
    rw [h1, Finset.sum_range_succ', Finset.sum_range_succ', h0, hc 0]
    simp only [hc]
  rw [Finset.sum_range_succ' _ (n + 1)]
  have h1 : ∑ m ∈ Finset.range (n + 1), dupW n m * (a (m + 1) + 2 * a m + c m) =
      ∑ m ∈ Finset.range (n + 1), dupW n m * a (m + 1) + 2 * ∑ m ∈ Finset.range (n + 1), dupW n m * a m +
        ∑ m ∈ Finset.range (n + 1), dupW n m * c m := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  have h2 : (2 * n + 1) * (2 * n + 2) * ∑ m ∈ Finset.range (n + 1), dupW (n + 1) (m + 1) * a (m + 1) =
      ∑ m ∈ Finset.range (n + 1), dupW n m * a (m + 1) - 2 * ∑ m ∈ Finset.range (n + 1), dupW n (m + 1) * a (m + 1) +
        ∑ m ∈ Finset.range (n + 1), dupW n (m + 2) * a (m + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by linear_combination (-a (m + 1)) * dupW_rec_succ n m
  rw [h1, mul_add, h2, e3]
  linear_combination (-2) * e2 + a 0 * dupW_rec_zero n

/-! ### The differential equations -/

theorem sphK_one_eq {z : ℂ} (hz : z ≠ 0) : z * sphK 1 z = (z + 1) * sphK 0 z := by
  rw [sphK_eq_sphT 1 hz, sphK_eq_sphT 0 hz, sphT_one, sphT_zero]; field_simp

/-- `𝗄_{n+1}′ = −𝗄_n − ((n + 2)/z)𝗄_{n+1}`. -/
theorem hasDerivAt_sphK_succ (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (sphK (n + 1)) (-sphK n z - (n + 2) / z * sphK (n + 1) z) z := by
  refine (hasDerivAt_sphK_rayleigh (n + 1) hz).congr_deriv ?_
  have h : sphK (n + 2) z = sphK n z + (2 * n + 3) / z * sphK (n + 1) z := by
    rw [sphK_eq_sphT _ hz, sphK_eq_sphT _ hz, sphK_eq_sphT _ hz, sphT_rec]; ring
  rw [show n + 1 + 1 = n + 2 from rfl, h]; push_cast; ring

/-- `c_0 = z²𝗄_0²`, `c_{m+1} = z²𝗄_m𝗄_{m+1}`. -/
noncomputable def dupC : ℕ → ℂ → ℂ
  | 0, z => z ^ 2 * sphK 0 z ^ 2
  | m + 1, z => z ^ 2 * (sphK m z * sphK (m + 1) z)

/-- `(z𝗄_m²)′ = −(c_m + c_{m+1})/z`. -/
theorem hasDerivAt_mul_sphK_sq (m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun z => z * sphK m z ^ 2) (-(dupC m z + dupC (m + 1) z) / z) z := by
  have h := (hasDerivAt_id z).fun_mul ((hasDerivAt_sphK_rayleigh m hz).fun_pow 2)
  refine h.congr_deriv ?_
  rcases m with _ | m
  · have h1 := sphK_one_eq hz
    simp only [id, dupC]
    push_cast
    field_simp
    linear_combination (-sphK 0 z) * h1
  · have h2 : z * sphK (m + 2) z = z * sphK m z + (2 * m + 3) * sphK (m + 1) z := by
      rw [sphK_eq_sphT _ hz, sphK_eq_sphT _ hz, sphK_eq_sphT _ hz, sphT_rec]; field_simp
    simp only [id, dupC]
    push_cast
    field_simp
    linear_combination (-sphK (m + 1) z) * h2

/-- `c_0′ = −2z·z𝗄_0²`, `c_{m+1}′ = −z(z𝗄_m² + z𝗄_{m+1}²)`. -/
theorem hasDerivAt_dupC_zero {z : ℂ} (hz : z ≠ 0) : HasDerivAt (dupC 0) (-(z * (2 * (z * sphK 0 z ^ 2)))) z := by
  have h := ((hasDerivAt_pow 2 z).fun_mul ((hasDerivAt_sphK_rayleigh 0 hz).fun_pow 2))
  refine h.congr_deriv ?_
  have h1 := sphK_one_eq hz
  push_cast
  simp only [zero_add, zero_div, zero_mul]
  linear_combination (-2 * z * sphK 0 z) * h1

theorem hasDerivAt_dupC_succ (m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (dupC (m + 1)) (-(z * (z * sphK m z ^ 2 + z * sphK (m + 1) z ^ 2))) z := by
  have h := ((hasDerivAt_pow 2 z).fun_mul ((hasDerivAt_sphK_rayleigh m hz).fun_mul (hasDerivAt_sphK_succ m hz)))
  refine h.congr_deriv ?_
  push_cast
  field_simp
  ring

/-- `S_n = ∑_{m ≤ n} w_{n,m}z𝗄_m(z)²`. -/
noncomputable def dupS (n : ℕ) (z : ℂ) : ℂ := ∑ m ∈ Finset.range (n + 1), dupW n m * (z * sphK m z ^ 2)

/-- `zS_n′`. -/
noncomputable def dupSD (n : ℕ) (z : ℂ) : ℂ := ∑ m ∈ Finset.range (n + 1), dupW n m * -(dupC m z + dupC (m + 1) z)

theorem hasDerivAt_dupS (n : ℕ) {z : ℂ} (hz : z ≠ 0) : HasDerivAt (dupS n) (dupSD n z / z) z := by
  refine (HasDerivAt.fun_sum fun m _ => (hasDerivAt_mul_sphK_sq m hz).const_mul (dupW n m)).congr_deriv ?_
  rw [dupSD, Finset.sum_div]
  exact Finset.sum_congr rfl fun m _ => by ring

theorem hasDerivAt_dupSD (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (dupSD n) (z * (4 * dupS n z + (2 * n + 1) * (2 * n + 2) * dupS (n + 1) z)) z := by
  set c : ℕ → ℂ := fun m => if m = 0 then z * sphK 0 z ^ 2 else z * sphK (m - 1) z ^ 2 with hc
  have hd : ∀ m, HasDerivAt (fun z => dupW n m * -(dupC m z + dupC (m + 1) z))
      (z * (dupW n m * (z * sphK (m + 1) z ^ 2 + 2 * (z * sphK m z ^ 2) + c m))) z := fun m => by
    have h2 := hasDerivAt_dupC_succ m hz
    rcases m with _ | m
    · refine (((hasDerivAt_dupC_zero hz).fun_add h2).fun_neg.const_mul _).congr_deriv ?_
      simp only [hc, ite_eq_left]; ring
    · refine (((hasDerivAt_dupC_succ m hz).fun_add h2).fun_neg.const_mul _).congr_deriv ?_
      simp only [hc, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; ring
  refine (HasDerivAt.fun_sum fun m _ => hd m).congr_deriv ?_
  rw [← Finset.mul_sum, sum_dupW n (fun m => z * sphK m z ^ 2) c (by simp [hc]) (fun m => by simp [hc])]
  rfl

/-- `G_n = πz^{−n}𝗄_n(2z)/n!`. -/
noncomputable def dupG (n : ℕ) (z : ℂ) : ℂ := π / (n ! : ℂ) * ((z ^ n)⁻¹ * sphK n (2 * z))

/-- `zG_n′`. -/
noncomputable def dupGD (n : ℕ) (z : ℂ) : ℂ := π / (n ! : ℂ) * (-2 * (z * (z ^ n)⁻¹ * sphK (n + 1) (2 * z)))

theorem hasDerivAt_inv_pow_complex (n : ℕ) {z : ℂ} (hz : z ≠ 0) : HasDerivAt (fun z : ℂ => (z ^ n)⁻¹) (-(n / z) * (z ^ n)⁻¹) z := by
  refine ((hasDerivAt_pow n z).fun_inv (pow_ne_zero _ hz)).congr_deriv ?_
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel]; field_simp; ring

theorem hasDerivAt_dupG (n : ℕ) {z : ℂ} (hz : z ≠ 0) : HasDerivAt (dupG n) (dupGD n z / z) z := by
  have h2z : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz
  have hl : HasDerivAt (fun z : ℂ => 2 * z) 2 z := by simpa using (hasDerivAt_id z).const_mul (2 : ℂ)
  refine (((hasDerivAt_inv_pow_complex n hz).fun_mul ((hasDerivAt_sphK_rayleigh n h2z).comp z hl)).const_mul (π / (n ! : ℂ))).congr_deriv ?_
  simp only [Function.comp, dupGD]
  field_simp
  ring

theorem hasDerivAt_dupGD (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (dupGD n) (z * (4 * dupG n z + (2 * n + 1) * (2 * n + 2) * dupG (n + 1) z)) z := by
  have h2z : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz
  have hl : HasDerivAt (fun z : ℂ => 2 * z) 2 z := by simpa using (hasDerivAt_id z).const_mul (2 : ℂ)
  have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have hn1 : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  refine ((((((hasDerivAt_id z).fun_mul (hasDerivAt_inv_pow_complex n hz)).fun_mul
    ((hasDerivAt_sphK_succ n h2z).comp z hl))).const_mul (-2)).const_mul (π / (n ! : ℂ))).congr_deriv ?_
  simp only [Function.comp, id, dupG]
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp
  ring

theorem dupS_eq_dupG (n : ℕ) {z : ℂ} (hz : z ≠ 0) : dupS n z = dupG n z := by
  induction n generalizing z with
  | zero =>
    have h2z : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have he : cexp (-(2 * z)) = cexp (-z) * cexp (-z) := by rw [← Complex.exp_add]; congr 1; ring
    simp only [dupS, dupG, zero_add, Finset.sum_range_one, dupW, le_refl, ↓reduceIte]
    rw [sphK_eq_sphT 0 hz, sphK_eq_sphT 0 h2z, sphT_zero, sphT_zero, he]
    simp only [Nat.sub_self, pow_zero, Nat.factorial, Nat.cast_zero, Nat.cast_one]
    field_simp
    ring
  | succ n ih =>
    have hnear : ∀ {w : ℂ}, w ≠ 0 → ∀ᶠ v in 𝓝 w, v ≠ 0 := fun hw => isOpen_ne.mem_nhds hw
    have h1 : ∀ w : ℂ, w ≠ 0 → dupSD n w = dupGD n w := fun w hw => by
      have h := (hasDerivAt_dupS n hw).unique ((hasDerivAt_dupG n hw).congr_of_eventuallyEq ((hnear hw).mono fun v hv => ih hv))
      exact (div_left_inj₀ hw).1 h
    have h2 := (hasDerivAt_dupSD n hz).unique ((hasDerivAt_dupGD n hz).congr_of_eventuallyEq ((hnear hz).mono fun v hv => h1 v hv))
    have h3 := mul_left_cancel₀ hz h2
    rw [ih hz] at h3
    have h4 : (2 * n + 1 : ℂ) * (2 * n + 2) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero (2 * n)) (by exact_mod_cast Nat.succ_ne_zero (2 * n + 1))
    exact mul_left_cancel₀ h4 (add_left_cancel h3)

/-! ### The formulas -/

/-- The sum of DLMF, `k = n − m`. -/
theorem sum_dup_reflect (n : ℕ) (f : ℕ → ℂ) : ∑ k ∈ Finset.range (n + 1),
    (-1) ^ k * ((2 * (n - k : ℕ) + 1) / ((k ! : ℂ) * ((2 * n - k + 1)! : ℂ))) * f (n - k) =
      ∑ m ∈ Finset.range (n + 1), dupW n m * f m := by
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega, show 2 * n - (n - k) + 1 = n + k + 1 by omega, dupW, ite_eq_left hk']
  ring

/-- **DLMF 10.60.6**. -/
theorem dlmf_10_60_6 (n : ℕ) {z : ℂ} (hz : z ≠ 0) : sphK n (2 * z) = 1 / π * (n ! : ℂ) * z ^ (n + 1) *
    ∑ k ∈ Finset.range (n + 1), (-1) ^ k * ((2 * (n - k : ℕ) + 1) / ((k ! : ℂ) * ((2 * n - k + 1)! : ℂ))) * sphK (n - k) z ^ 2 := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have h := dupS_eq_dupG n hz
  have e : dupS n z = z * ∑ m ∈ Finset.range (n + 1), dupW n m * sphK m z ^ 2 := by
    rw [dupS, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
  rw [e, dupG] at h
  rw [sum_dup_reflect n fun m => sphK m z ^ 2, pow_succ,
    show 1 / (π : ℂ) * (n ! : ℂ) * (z ^ n * z) * ∑ m ∈ Finset.range (n + 1), dupW n m * sphK m z ^ 2 =
      1 / π * (n ! : ℂ) * z ^ n * (z * ∑ m ∈ Finset.range (n + 1), dupW n m * sphK m z ^ 2) by ring, h]
  field_simp

/-- 10.60.6 for the Hankel functions: `𝗁_n(2z) = ±½i n!z^{n+1}∑_k …𝗁_{n−k}(z)²`. -/
theorem sphH_dup (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphH1 n (2 * z) = I / 2 * (n ! : ℂ) * z ^ (n + 1) *
      ∑ k ∈ Finset.range (n + 1), (2 * (n - k : ℕ) + 1) / ((k ! : ℂ) * ((2 * n - k + 1)! : ℂ)) * sphH1 (n - k) z ^ 2 ∧
    sphH2 n (2 * z) = -I / 2 * (n ! : ℂ) * z ^ (n + 1) *
      ∑ k ∈ Finset.range (n + 1), (2 * (n - k : ℕ) + 1) / ((k ! : ℂ) * ((2 * n - k + 1)! : ℂ)) * sphH2 (n - k) z ^ 2 := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have gen : ∀ {ε : ℂ} {h : ℕ → ℂ → ℂ}, ε * ε = -1 → (∀ (m : ℕ) (w : ℂ), w ≠ 0 → sphK m (-ε * w) = -(1 / 2) * π * ε ^ m * h m w) →
      h n (2 * z) = ε / 2 * (n ! : ℂ) * z ^ (n + 1) *
        ∑ k ∈ Finset.range (n + 1), (2 * (n - k : ℕ) + 1) / ((k ! : ℂ) * ((2 * n - k + 1)! : ℂ)) * h (n - k) z ^ 2 :=
    fun {ε h} hε hh => by
      have hε0 : ε ≠ 0 := fun h0 => by rw [h0] at hε; norm_num at hε
      have h1 := dlmf_10_60_6 n (mul_ne_zero (neg_ne_zero.2 hε0) hz)
      rw [show 2 * (-ε * z) = -ε * (2 * z) by ring, hh n _ (mul_ne_zero two_ne_zero hz)] at h1
      have hs : ∑ k ∈ Finset.range (n + 1), (-1) ^ k * ((2 * (n - k : ℕ) + 1) / ((k ! : ℂ) * ((2 * n - k + 1)! : ℂ))) *
          sphK (n - k) (-ε * z) ^ 2 = (π : ℂ) ^ 2 / 4 * (-1) ^ n *
            ∑ k ∈ Finset.range (n + 1), (2 * (n - k : ℕ) + 1) / ((k ! : ℂ) * ((2 * n - k + 1)! : ℂ)) * h (n - k) z ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have e1 : (ε ^ (n - k)) ^ 2 = (-1) ^ (n - k) := by rw [← pow_mul, mul_comm, pow_mul, sq, hε]
        have e2 : (-1 : ℂ) ^ k * (-1) ^ (n - k) = (-1) ^ n := by rw [← pow_add, Nat.add_sub_cancel' hk']
        rw [hh _ _ hz, ← e2, ← e1]
        ring
      rw [hs] at h1
      have hεn : ε ^ n ≠ 0 := pow_ne_zero _ hε0
      have e3 : (-ε * z) ^ (n + 1) = (-1) ^ n * -(ε ^ n * ε) * z ^ (n + 1) := by
        rw [mul_pow, neg_pow, pow_succ (-1 : ℂ), pow_succ ε]; ring
      have e4 : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
      rw [e3] at h1
      generalize (∑ k ∈ Finset.range (n + 1), (2 * (n - k : ℕ) + 1) / ((k ! : ℂ) * ((2 * n - k + 1)! : ℂ)) * h (n - k) z ^ 2) = X at h1 ⊢
      refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : -(1 / 2 : ℂ) ≠ 0) hπ) hεn) (h1.trans ?_)
      field_simp
      linear_combination (-(4 * (n ! : ℂ) * X)) * e4
  constructor
  · refine gen (ε := I) (h := sphH1) I_mul_I fun m w hw => ?_
    rw [(dlmf_10_47_13 m (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hw)).1, show I * (-I * w) = w by linear_combination (-w) * I_sq]
  · refine gen (ε := -I) (h := sphH2) (by linear_combination I_sq) fun m w hw => ?_
    rw [neg_neg, (dlmf_10_47_13 m (mul_ne_zero I_ne_zero hw)).2, show -(I * (I * w)) = w by linear_combination (-w) * I_sq, zpow_neg,
      zpow_natCast, ← inv_pow, inv_I]

/-- **DLMF 10.60.4**. -/
theorem dlmf_10_60_4 (n : ℕ) {z : ℂ} (hz : z ≠ 0) : sphJ n (2 * z) = -((n ! : ℂ) * z ^ (n + 1) *
    ∑ k ∈ Finset.range (n + 1), (2 * (n - k : ℕ) + 1) / ((k ! : ℂ) * ((2 * n - k + 1)! : ℂ)) * (sphJ (n - k) z * sphY (n - k) z)) := by
  obtain ⟨h1, h2⟩ := sphH_dup n hz
  have h2z : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz
  have e : sphJ n (2 * z) = (sphH1 n (2 * z) + sphH2 n (2 * z)) / 2 := by
    rw [(dlmf_10_47_10 n h2z).1, (dlmf_10_47_10 n h2z).2]; ring
  rw [e, h1, h2, show ∀ a X Y : ℂ, (I / 2 * a * z ^ (n + 1) * X + -I / 2 * a * z ^ (n + 1) * Y) / 2 =
    a * z ^ (n + 1) * (I / 4 * (X - Y)) by intros; ring, ← Finset.sum_sub_distrib, ← mul_neg, ← Finset.sum_neg_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(dlmf_10_47_10 (n - k) hz).1, (dlmf_10_47_10 (n - k) hz).2]
  linear_combination ((2 * (n - k : ℕ) + 1) / ((k ! : ℂ) * ((2 * n - k + 1)! : ℂ)) * (sphJ (n - k) z * sphY (n - k) z)) * I_sq

/-- **DLMF 10.60.5**. -/
theorem dlmf_10_60_5 (n : ℕ) {z : ℂ} (hz : z ≠ 0) : sphY n (2 * z) = (n ! : ℂ) * z ^ (n + 1) *
    ∑ k ∈ Finset.range (n + 1), ((n - k : ℕ) + 1 / 2) / ((k ! : ℂ) * ((2 * n - k + 1)! : ℂ)) *
      (sphJ (n - k) z ^ 2 - sphY (n - k) z ^ 2) := by
  obtain ⟨h1, h2⟩ := sphH_dup n hz
  have h2z : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz
  have e : sphY n (2 * z) = -I * (sphH1 n (2 * z) - sphH2 n (2 * z)) / 2 := by
    rw [(dlmf_10_47_10 n h2z).1, (dlmf_10_47_10 n h2z).2]; linear_combination (sphY n (2 * z)) * I_sq
  rw [e, h1, h2, show ∀ a X Y : ℂ, -I * (I / 2 * a * z ^ (n + 1) * X - -I / 2 * a * z ^ (n + 1) * Y) / 2 =
    a * z ^ (n + 1) * (1 / 4 * (X + Y)) by intro a X Y; linear_combination (-(a * z ^ (n + 1) * (X + Y)) / 4) * I_sq,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(dlmf_10_47_10 (n - k) hz).1, (dlmf_10_47_10 (n - k) hz).2]
  linear_combination ((2 * (n - k : ℕ) + 1) / ((k ! : ℂ) * ((2 * n - k + 1)! : ℂ)) * sphY (n - k) z ^ 2 / 2) * I_sq

end Azurite.DLMF
