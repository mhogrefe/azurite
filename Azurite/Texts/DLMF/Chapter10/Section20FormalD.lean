/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20Formal

@[expose] public section

/-!
# DLMF 10.20.12–10.20.13 algebraically

With `χ = y²/4 + wp(1 − p²)/2` (`= q′/(2q)`), the coefficients of the derivative expansions are
`C_k = A_k′ + ζB_k + χA_k` and `D_k = A_k + B_{k−1}′ + χB_{k−1}` (`ufCk_eq`, `ufDk_eq`).
Formally: differentiating `a𝒜 − εwb𝓑 = 𝒰` and using `εa′ = w(a − b) + εy²a/4`,
`εb′ = w(b − a) − εy²b/4` and Debye's `𝒱 = 𝒰 − ε(½p(1 − p²)𝒰 + y𝒰′)` gives
`b𝒟 − εya𝒞 = 𝒱`; inverting with the formal Wronskian gives DLMF's
`D_k = ∑ (3/2)ʲu_jζ^{−3j/2}V_{2k−j}`, `C_k = −ζ^{1/2}∑ (3/2)ʲv_jζ^{−3j/2}V_{2k−j+1}`.
-/

open MvPolynomial

namespace Azurite.DLMF

/-! ### Debye's `𝒱` -/

/-- `𝒱 = ∑ V_m(p) εᵐ`. -/
noncomputable def ufV : PowerSeries UfQ := PowerSeries.mk fun m => Polynomial.aeval ufP (debyeVPoly m)

/-- `2𝒱 = 2𝒰 − ε(p(1 − p²)𝒰 + 2y𝒰′)`. -/
theorem ufV_eq : 2 * ufV = 2 * ufU - PowerSeries.X * (PowerSeries.C (ufP * (1 - ufP ^ 2)) * ufU +
    PowerSeries.C (2 * ufY) * ufDD ufU) := by
  ext n
  rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_C_mul]
  rcases n with _ | m
  · simp [ufV, ufU, debyeVPoly, debyeUPoly_zero]
  · rw [PowerSeries.coeff_succ_X_mul]
    simp only [map_add, PowerSeries.coeff_C_mul, coeff_psDer, ufV, ufU, PowerSeries.coeff_mk]
    simp only [debyeVPoly, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      map_pow, map_one, ufD_aeval]
    have h2 : (2 : UfQ) * algebraMap ℝ UfQ (1 / 2) = 1 := two_mul_half
    linear_combination (-(ufP * (1 - ufP ^ 2)) * Polynomial.aeval ufP (debyeUPoly m)) * h2 +
      (2 * ufP ^ 2 * (1 - ufP ^ 2) * Polynomial.aeval ufP (Polynomial.derivative (debyeUPoly m))) *
        ufW_mul_ufY

/-! ### Derivatives of the Airy series -/

/-- `4εa′ = 4w(a − b) + εy²a`. -/
theorem ufA_der : 4 * PowerSeries.X * ufDD ufA =
    4 * PowerSeries.C ufW * (ufA - ufB) + PowerSeries.X * PowerSeries.C ufY ^ 2 * ufA := by
  have hB := ufB_eq'
  linear_combination PowerSeries.C ufW * hB -
    PowerSeries.X * (4 * ufDD ufA - PowerSeries.C ufY ^ 2 * ufA) * ufC_WY

theorem ufBc_rel (m : ℕ) : 4 * ufBc (m + 1) = 4 * ufAc (m + 1) + (1 - 6 * m) * ufBc m := by
  have h := ufBc_succ m
  have hm : (1 - 6 * (m : ℝ)) ≠ 0 := by
    intro h0
    have : (6 * m : ℝ) = 1 := by linarith
    have h6 : (6 * m : ℕ) = 1 := by exact_mod_cast this
    omega
  have e : (6 * (m : ℝ) + 1) * ufAc m = (1 - 6 * m) * ufBc m := by
    simp only [ufAc, ufBc, airyV]
    field_simp
  linear_combination h + e

theorem ufB_der0 : PowerSeries.X * (PowerSeries.C 4 * ufDD ufB) +
    PowerSeries.X * (PowerSeries.C (ufY ^ 2) * ufB) = PowerSeries.C (4 * ufW) * (ufB - ufA) := by
  ext n
  rcases n with _ | m
  · simp [ufA, ufB, ufAc_zero, ufBc_zero]
  · rw [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, map_sub]
    simp only [coeff_psDer, ufA, ufB, PowerSeries.coeff_mk, ufD_algebraMap_mul]
    have h2 := ufD_Y_pow (3 * m)
    have hc := congrArg (algebraMap ℝ UfQ) (ufBc_rel m)
    simp only [map_mul, map_add, map_sub, map_natCast, map_ofNat, map_one] at hc
    set B1 := algebraMap ℝ UfQ (ufBc (m + 1))
    set A1 := algebraMap ℝ UfQ (ufAc (m + 1))
    set B0 := algebraMap ℝ UfQ (ufBc m)
    have hw : ufW * ufY ^ (3 * (m + 1)) = ufY ^ (3 * m + 2) := by
      rw [show 3 * (m + 1) = 3 * m + 2 + 1 by ring, pow_succ, ← mul_assoc, mul_comm ufW,
        mul_assoc, ufW_mul_ufY, mul_one]
    push_cast at h2 hc ⊢
    linear_combination 2 * B0 * h2 - (B1 - A1) * 4 * hw - ufY ^ (3 * m + 2) * hc

/-- `4εb′ = 4w(b − a) − εy²b`. -/
theorem ufB_der : 4 * PowerSeries.X * ufDD ufB =
    4 * PowerSeries.C ufW * (ufB - ufA) - PowerSeries.X * PowerSeries.C ufY ^ 2 * ufB := by
  have h := ufB_der0
  simp only [map_mul, map_pow, map_ofNat] at h
  linear_combination h

/-! ### `χ` and the derivative coefficients -/

/-- `χ = y²/4 + wp(1 − p²)/2` (`= q′/(2q)`). -/
noncomputable def ufChi : UfQ :=
  algebraMap ℝ UfQ (1 / 4) * ufY ^ 2 + algebraMap ℝ UfQ (1 / 2) * (ufW * ufP * (1 - ufP ^ 2))

theorem four_ufChi : 4 * ufChi = ufY ^ 2 + 2 * (ufW * ufP * (1 - ufP ^ 2)) := by
  have h4 : (4 : UfQ) * algebraMap ℝ UfQ (1 / 4) = 1 := by
    rw [← map_ofNat (algebraMap ℝ UfQ) 4, ← map_mul]; norm_num
  have h2 := two_mul_half
  rw [ufChi]
  linear_combination ufY ^ 2 * h4 + 2 * (ufW * ufP * (1 - ufP ^ 2)) * h2

/-- `𝒞′ = 𝒜′ + ζ𝓑 + χ𝒜`. -/
noncomputable def ufCC' : PowerSeries UfQ :=
  ufDD ufAA + PowerSeries.C ufW ^ 2 * ufBB + PowerSeries.C ufChi * ufAA

/-- `𝒟′ = 𝒜 + ε²(𝓑′ + χ𝓑)`. -/
noncomputable def ufDD' : PowerSeries UfQ :=
  ufAA + PowerSeries.X ^ 2 * (ufDD ufBB + PowerSeries.C ufChi * ufBB)

/-- **The differentiated matching identity** `b𝒟′ − εya𝒞′ = 𝒱`. -/
theorem ufMatchD' : ufB * ufDD' - PowerSeries.X * PowerSeries.C ufY * ufA * ufCC' = ufV := by
  have r1 := ufMatch
  have r2 := congrArg ufDD ufMatch
  simp only [Derivation.leibniz, map_sub, ufDD_X, ufDD_C, smul_eq_mul, mul_zero, add_zero] at r2
  have rw' := ufC_DW
  have r3 := ufA_der
  have r4 := ufB_der
  have r5 := ufV_eq
  have r6 := ufC_WY
  have r7 : 4 * PowerSeries.C ufChi = PowerSeries.C ufY ^ 2 +
      2 * (PowerSeries.C ufW * PowerSeries.C ufP * (1 - PowerSeries.C ufP ^ 2)) := by
    have := congrArg PowerSeries.C four_ufChi
    simpa [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one] using this
  simp only [map_mul, map_sub, map_pow, map_one, map_ofNat] at r5
  set a := ufA
  set b := ufB
  set A := ufAA
  set B := ufBB
  set X := (PowerSeries.X : PowerSeries UfQ)
  set w := PowerSeries.C ufW
  set y := PowerSeries.C ufY
  set p := PowerSeries.C ufP
  set χ := PowerSeries.C ufChi
  set Dw := PowerSeries.C (ufD ufW)
  have h4 : 4 * (b * ufDD' - X * y * a * ufCC' - ufV) = 0 := by
    simp only [ufDD', ufCC']
    linear_combination (-2 : PowerSeries UfQ) * r5 - 4 * X * y * r2 +
      2 * (X * p ^ 3 - X * p + 2) * r1 + A * y * r3 - B * X * w * y * r4 -
      2 * B * X ^ 2 * b * y * rw' - X * (A * a * y - B * X * b) * r7 +
      (2 * A * X * a * p ^ 3 - 2 * A * X * a * p + 4 * A * a - 4 * A * b + B * X ^ 2 * b * y ^ 2 -
        4 * B * X * b * w - 4 * ufDD B * X ^ 2 * b) * r6
  have h14 : (PowerSeries.C (algebraMap ℝ UfQ (1 / 4))) * 4 = 1 := by
    rw [← map_ofNat PowerSeries.C 4, ← map_mul, ← map_ofNat (algebraMap ℝ UfQ) 4, ← map_mul]
    norm_num
  linear_combination (PowerSeries.C (algebraMap ℝ UfQ (1 / 4))) * h4 -
    (b * ufDD' - X * y * a * ufCC' - ufV) * h14

/-! ### DLMF's `C_k`, `D_k` and the inversion -/

/-- **DLMF 10.20.12** in `Q`: `C_k = −ζ^{1/2} ∑_{j ≤ 2k+1} (3/2)ʲ v_j ζ^{−3j/2} V_{2k−j+1}(p)`. -/
noncomputable def ufCk (k : ℕ) : UfQ :=
  -(ufW * ∑ j ∈ Finset.range (2 * k + 2), algebraMap ℝ UfQ ((3 / 2) ^ j * airyV j) *
    ufY ^ (3 * j) * Polynomial.aeval ufP (debyeVPoly (2 * k + 1 - j)))

/-- **DLMF 10.20.13** in `Q`: `D_k = ∑_{j ≤ 2k} (3/2)ʲ u_j ζ^{−3j/2} V_{2k−j}(p)`. -/
noncomputable def ufDk (k : ℕ) : UfQ :=
  ∑ j ∈ Finset.range (2 * k + 1), algebraMap ℝ UfQ ((3 / 2) ^ j * airyU j) * ufY ^ (3 * j) *
    Polynomial.aeval ufP (debyeVPoly (2 * k - j))

/-- `𝒞 = ∑ C_k ε^{2k}`. -/
noncomputable def ufCs : PowerSeries UfQ :=
  PowerSeries.mk fun n => if Even n then ufCk (n / 2) else 0

/-- `𝒟 = ∑ D_k ε^{2k}`. -/
noncomputable def ufDs : PowerSeries UfQ :=
  PowerSeries.mk fun n => if Even n then ufDk (n / 2) else 0

theorem coeff_bt_V (n : ℕ) : PowerSeries.coeff n (ufTil ufB * ufV) =
    ∑ j ∈ Finset.range (n + 1), algebraMap ℝ UfQ ((3 / 2) ^ j * airyV j) * ufY ^ (3 * j) *
      Polynomial.aeval ufP (debyeVPoly (n - j)) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (ufTil ufB) * PowerSeries.coeff j ufV)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_til]
  simp only [ufB, ufV, PowerSeries.coeff_mk, ufBc]
  simp only [map_mul, map_pow, map_neg, map_one]
  have : ((-1 : UfQ) ^ j) * (-1) ^ j = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  linear_combination (algebraMap ℝ UfQ (airyV j) * algebraMap ℝ UfQ (3 / 2) ^ j * ufY ^ (3 * j) *
    Polynomial.aeval ufP (debyeVPoly (n - j))) * this

theorem coeff_at_V (n : ℕ) : PowerSeries.coeff n (ufTil ufA * ufV) =
    ∑ j ∈ Finset.range (n + 1), algebraMap ℝ UfQ ((3 / 2) ^ j * airyU j) * ufY ^ (3 * j) *
      Polynomial.aeval ufP (debyeVPoly (n - j)) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (ufTil ufA) * PowerSeries.coeff j ufV)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_til]
  simp only [ufA, ufV, PowerSeries.coeff_mk, ufAc]
  simp only [map_mul, map_pow, map_neg, map_one]
  have : ((-1 : UfQ) ^ j) * (-1) ^ j = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  linear_combination (algebraMap ℝ UfQ (airyU j) * algebraMap ℝ UfQ (3 / 2) ^ j * ufY ^ (3 * j) *
    Polynomial.aeval ufP (debyeVPoly (n - j))) * this

/-- `2𝒟 = ã𝒱 + a𝒱̃` (the even part). -/
theorem two_ufDs : 2 * ufDs = ufTil ufA * ufV + ufTil (ufTil ufA * ufV) := by
  ext n
  rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul, map_add, coeff_til, coeff_at_V]
  simp only [ufDs, PowerSeries.coeff_mk]
  split_ifs with h
  · rw [neg_one_pow_even h, ufDk, Nat.two_mul_div_two_of_even h]; ring
  · rw [neg_one_pow_odd h]; ring

/-- `2εy𝒞 = −(b̃𝒱 − b𝒱̃)` (the odd part). -/
theorem two_ufCs : 2 * (PowerSeries.X * PowerSeries.C ufY * ufCs) =
    -(ufTil ufB * ufV - ufTil (ufTil ufB * ufV)) := by
  ext n
  rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul, map_neg, map_sub, coeff_til,
    coeff_bt_V]
  rcases n with _ | m
  · simp
  · rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
    simp only [ufCs, PowerSeries.coeff_mk]
    split_ifs with h
    · have h1 : ¬Even (m + 1) := by rw [Nat.even_add_one]; exact not_not.2 h
      rw [neg_one_pow_odd h1, ufCk, Nat.two_mul_div_two_of_even h,
        show m + 1 + 1 = m + 2 from rfl]
      linear_combination (-2 * ∑ j ∈ Finset.range (m + 2), algebraMap ℝ UfQ ((3 / 2) ^ j * airyV j) *
        ufY ^ (3 * j) * Polynomial.aeval ufP (debyeVPoly (m + 1 - j))) * ufW_mul_ufY
    · have h1 : Even (m + 1) := by rw [Nat.even_add_one]; exact h
      rw [neg_one_pow_even h1]; ring

theorem ufTil_til (f : PowerSeries UfQ) : ufTil (ufTil f) = f := by
  ext n; simp only [coeff_til, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num

/-- **The derivative matching identity** `b𝒟 − εya𝒞 = 𝒱` for DLMF's 10.20.12–10.20.13. -/
theorem ufMatchD : ufB * ufDs - PowerSeries.X * PowerSeries.C ufY * ufA * ufCs = ufV := by
  have h1 := two_ufDs
  have h2 := two_ufCs
  have hW := ufWronsk
  simp only [map_mul, ufTil_til] at h1 h2
  have key : 2 * (ufB * ufDs - PowerSeries.X * PowerSeries.C ufY * ufA * ufCs) = 2 * ufV := by
    linear_combination ufB * h1 - ufA * h2 + ufV * hW
  have h12 : (PowerSeries.C (algebraMap ℝ UfQ (1 / 2))) * 2 = 1 := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul, ← map_ofNat (algebraMap ℝ UfQ) 2, ← map_mul]
    norm_num
  linear_combination (PowerSeries.C (algebraMap ℝ UfQ (1 / 2))) * key +
    -(ufB * ufDs - PowerSeries.X * PowerSeries.C ufY * ufA * ufCs - ufV) * h12

theorem ufTil_CC' : ufTil ufCC' = ufCC' := by
  simp only [ufCC', map_add, map_mul, map_pow, ufTil_C, ← ufDD_til, ufTil_AA, ufTil_BB]

theorem ufTil_DD' : ufTil ufDD' = ufDD' := by
  simp only [ufDD', map_add, map_mul, map_pow, ufTil_C, ufTil_X, ← ufDD_til, ufTil_AA, ufTil_BB]
  ring

theorem ufTil_Cs : ufTil ufCs = ufCs := by
  ext n; rw [coeff_til]; simp only [ufCs, PowerSeries.coeff_mk]
  split_ifs with h
  · rw [neg_one_pow_even h, one_mul]
  · rw [mul_zero]

theorem ufTil_Ds : ufTil ufDs = ufDs := by
  ext n; rw [coeff_til]; simp only [ufDs, PowerSeries.coeff_mk]
  split_ifs with h
  · rw [neg_one_pow_even h, one_mul]
  · rw [mul_zero]

/-- **`𝒞 = 𝒞′`, `𝒟 = 𝒟′`.** -/
theorem ufCs_eq : ufCs = ufCC' ∧ ufDs = ufDD' := by
  have e1 := ufMatchD
  have e2 := ufMatchD'
  set ΔC := ufCs - ufCC'
  set ΔD := ufDs - ufDD'
  have h : ufB * ΔD - PowerSeries.X * PowerSeries.C ufY * ufA * ΔC = 0 := by
    simp only [ΔC, ΔD]; linear_combination e1 - e2
  have ht := congrArg ufTil h
  simp only [map_sub, map_mul, ufTil_X, ufTil_C, map_zero, ΔC, ΔD, ufTil_Cs, ufTil_Ds, ufTil_CC',
    ufTil_DD'] at ht
  have hW := ufWronsk
  have h12 : (PowerSeries.C (algebraMap ℝ UfQ (1 / 2))) * 2 = 1 := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul, ← map_ofNat (algebraMap ℝ UfQ) 2, ← map_mul]
    norm_num
  have hD : 2 * ΔD = 0 := by
    simp only [ΔC, ΔD] at h ⊢
    linear_combination ufTil ufA * h + ufA * ht - (ufDs - ufDD') * hW
  have hC : PowerSeries.X * (2 * PowerSeries.C ufY * ΔC) = 0 := by
    simp only [ΔC, ΔD] at h ⊢
    linear_combination -(ufTil ufB) * h + ufB * ht -
      PowerSeries.X * PowerSeries.C ufY * (ufCs - ufCC') * hW
  have hC' := ufX_mul_eq_zero hC
  constructor
  · have : ΔC = 0 := by
      linear_combination (PowerSeries.C (algebraMap ℝ UfQ (1 / 2)) * PowerSeries.C ufW) * hC' -
        ΔC * h12 - (PowerSeries.C (algebraMap ℝ UfQ (1 / 2)) * 2 * ΔC) * ufC_WY
    exact sub_eq_zero.1 this
  · have : ΔD = 0 := by
      linear_combination (PowerSeries.C (algebraMap ℝ UfQ (1 / 2))) * hD - ΔD * h12
    exact sub_eq_zero.1 this

/-- **`C_k = A_k′ + ζB_k + χA_k`** for DLMF's 10.20.10–10.20.12. -/
theorem ufCk_eq (k : ℕ) : ufCk k = ufD (ufAk k) + ufW ^ 2 * ufBk k + ufChi * ufAk k := by
  have h := congrArg (PowerSeries.coeff (2 * k)) ufCs_eq.1
  have he : Even (2 * k) := even_two_mul k
  simp only [ufCs, ufCC', map_add, ← map_pow, PowerSeries.coeff_C_mul, coeff_psDer, ufAA, ufBB,
    PowerSeries.coeff_mk, he, ↓reduceIte, Nat.mul_div_cancel_left k two_pos] at h
  exact h

/-- **`D_0 = A_0`, `D_{k+1} = A_{k+1} + B_k′ + χB_k`** for DLMF's 10.20.10–10.20.13. -/
theorem ufDk_eq (k : ℕ) : ufDk (k + 1) = ufAk (k + 1) + (ufD (ufBk k) + ufChi * ufBk k) := by
  have h := congrArg (PowerSeries.coeff (2 * k + 2)) ufCs_eq.2
  have he : Even (2 * k) := even_two_mul k
  have he2 : Even (2 * k + 2) := by rw [show 2 * k + 2 = 2 * (k + 1) by ring]; exact even_two_mul _
  rw [ufDD', map_add, PowerSeries.coeff_X_pow_mul'] at h
  simp only [show 2 ≤ 2 * k + 2 by omega, ↓reduceIte, Nat.add_sub_cancel] at h
  simp only [ufDs, map_add, PowerSeries.coeff_C_mul, coeff_psDer, ufAA, ufBB, PowerSeries.coeff_mk,
    he, he2, ↓reduceIte, Nat.mul_div_cancel_left k two_pos] at h
  rw [show (2 * k + 2) / 2 = k + 1 by omega] at h
  exact h

theorem ufDk_zero : ufDk 0 = ufAk 0 := by
  have h := congrArg (PowerSeries.coeff 0) ufCs_eq.2
  rw [ufDD', map_add, PowerSeries.coeff_X_pow_mul'] at h
  simpa [ufDs, ufAA] using h

end Azurite.DLMF
