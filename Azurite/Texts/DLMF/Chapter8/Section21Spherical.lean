/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section15
public import Azurite.Texts.DLMF.Chapter8.Section21Lower
public import Azurite.Texts.DLMF.Chapter10.Section60

@[expose] public section

/-!
# DLMF 8.21.16, 8.21.17: `Si(a, z)`, `Ci(a, z)` in series of spherical Bessel functions

Both cases at once, `ε = 1` for `Si` and `ε = 0` for `Ci`: with `s_k = (2k + ε + ½)(½(1 + ε − a))_k/(½(ε + a))_{k+1}`,
`∑_k s_k𝗃_{2k+ε}(z) = ∑_m (−1)^m z^{2m+ε}/((2m + ε + a)(2m + ε)!)`. Collecting the powers of `z` (the double series converges absolutely),
the coefficient of `z^{2m+ε}` is a finite sum which telescopes (`sphGenS_telescope`): with `p_k = (½(1 + ε − a))_k/(½(ε + a))_k` and `E_{n}(i)`
the coefficient of `z^{n+2i}` in `𝗃_n`, `(2m + ε + a)s_kE_{2k+ε}(m − k) = p_kE_{2k+ε−1}(m − k) − p_{k+1}E_{2k+ε+1}(m − k − 1)`.
-/

open Complex Filter Topology Finset
open scoped Real Nat

namespace Azurite.DLMF

/-- The coefficient of `z^{n+2i}` in `𝗃_n(z)`, as a function of `r = n + 1` (so that `n = −1` is included). -/
noncomputable def sphE (r i : ℕ) : ℂ := ((√π : ℝ) : ℂ) * (1 / 2) ^ (r + 2 * i) * ((-1) ^ i / (i ! * Gamma (r + i + 1 / 2)))

theorem hasSum_sphE (n : ℕ) (z : ℂ) : HasSum (fun i => sphE (n + 1) i * z ^ (n + 2 * i)) (sphJ n z) := by
  have h := (((besselC_entire (1 / 2 + n)).summable (1 / 4 * z ^ 2)).hasSum).mul_left (((√π : ℝ) : ℂ) / 2 * (1 / 2 * z) ^ n)
  rw [sphJ_eq_besselE]
  refine h.congr_fun fun i => ?_
  rw [sphE, besselC, show ((n + 1 : ℕ) : ℂ) + i + 1 / 2 = 1 / 2 + n + i + 1 by push_cast; ring, mul_pow (1 / 4 : ℂ), mul_pow (1 / 2 : ℂ),
    show (1 / 4 : ℂ) = (1 / 2) ^ 2 by norm_num, ← pow_mul, ← pow_mul, pow_add z, show n + 1 + 2 * i = n + 2 * i + 1 by ring, pow_succ,
    pow_add (1 / 2 : ℂ)]
  ring

theorem gamma_half_ne_zero (r : ℕ) : Gamma ((r : ℂ) + 1 / 2) ≠ 0 :=
  Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)

/-- The coefficients of `cos` and `sin/·`: `E_{ε−1}(m) = (−1)^m/(2m + ε)!`, `ε = 0, 1`. -/
theorem sphE_zero (m : ℕ) : sphE 0 m = (-1) ^ m / ((2 * m)! : ℂ) ∧ sphE 1 m = (-1) ^ m / ((2 * m + 1)! : ℂ) := by
  have hπ : ((√π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have key (m : ℕ) : sphE 0 m = (-1) ^ m / ((2 * m)! : ℂ) := by
    induction m with
    | zero =>
      have hG : Gamma ((1 : ℂ) / 2) = ((√π : ℝ) : ℂ) := by
        rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]; norm_num
      simp only [sphE, Nat.cast_zero, zero_add, mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, mul_one]
      rw [hG]; field_simp
    | succ m ih =>
      have hG := gamma_half_ne_zero m
      have hm : ((m : ℂ) + 1 / 2) ≠ 0 := by
        rw [show (m : ℂ) + 1 / 2 = ((m + 1 / 2 : ℝ) : ℂ) by push_cast; ring]; exact ofReal_ne_zero.2 (by positivity)
      have hf : ((m ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
      have hf2 : (((2 * m)! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (2 * m).factorial_ne_zero
      have h1 : (2 * (m : ℂ) + 1) ≠ 0 := by exact_mod_cast (2 * m).succ_ne_zero
      have h2 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast m.succ_ne_zero
      have e : sphE 0 (m + 1) = -(1 / 2) / ((m + 1) * (2 * m + 1)) * sphE 0 m := by
        simp only [sphE, Nat.cast_zero, zero_add]
        rw [show ((m + 1 : ℕ) : ℂ) + 1 / 2 = (m + 1 / 2) + 1 by push_cast; ring, Complex.Gamma_add_one _ hm, Nat.factorial_succ,
          show 2 * (m + 1) = 2 * m + 2 by ring, pow_add, pow_succ (-1 : ℂ),
          show (m : ℂ) + 1 / 2 = (2 * m + 1) / 2 by ring]
        rw [show (m : ℂ) + 1 / 2 = (2 * m + 1) / 2 by ring] at hG
        push_cast; field_simp
      have h3 : (2 * (m : ℂ) + 1 + 1) ≠ 0 := by exact_mod_cast (2 * m + 1).succ_ne_zero
      rw [e, ih, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
      push_cast; field_simp; ring
  refine ⟨key m, ?_⟩
  have hG := gamma_half_ne_zero m
  have hm : ((m : ℂ) + 1 / 2) ≠ 0 := by
    rw [show (m : ℂ) + 1 / 2 = ((m + 1 / 2 : ℝ) : ℂ) by push_cast; ring]; exact ofReal_ne_zero.2 (by positivity)
  have h1 : (2 * (m : ℂ) + 1) ≠ 0 := by exact_mod_cast (2 * m).succ_ne_zero
  have hf : ((m ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  have hf2 : (((2 * m)! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (2 * m).factorial_ne_zero
  have e : sphE 1 m = 1 / (2 * m + 1) * sphE 0 m := by
    simp only [sphE, Nat.cast_zero, zero_add, Nat.cast_one]
    rw [show (1 : ℂ) + m + 1 / 2 = (m + 1 / 2) + 1 by ring, Complex.Gamma_add_one _ hm, pow_add]
    field_simp
  rw [e, key m, Nat.factorial_succ]
  push_cast; field_simp

/-- `p_k = (½(1 + ε − a))_k/(½(ε + a))_k`. -/
noncomputable def sphGenP (ε : ℕ) (a : ℂ) (k : ℕ) : ℂ :=
  (ascPochhammer ℂ k).eval ((1 + ε - a) / 2) / (ascPochhammer ℂ k).eval ((ε + a) / 2)

/-- `s_k = (2k + ε + ½)(½(1 + ε − a))_k/(½(ε + a))_{k+1}`. -/
noncomputable def sphGenS (ε : ℕ) (a : ℂ) (k : ℕ) : ℂ :=
  (2 * k + ε + 1 / 2) * (ascPochhammer ℂ k).eval ((1 + ε - a) / 2) / (ascPochhammer ℂ (k + 1)).eval ((ε + a) / 2)

section

variable {ε : ℕ} {a : ℂ} (ha : ∀ m : ℕ, 2 * (m : ℂ) + ε + a ≠ 0)
include ha

theorem ascPoch_ne_zero (k : ℕ) : (ascPochhammer ℂ k).eval ((ε + a) / 2) ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    refine mul_ne_zero ih fun h => ha k ?_
    linear_combination 2 * h

theorem sphGenP_succ (k : ℕ) : sphGenP ε a (k + 1) = (2 * k + 1 + ε - a) / (2 * k + ε + a) * sphGenP ε a k := by
  have h1 := ascPoch_ne_zero ha k
  have h2 := ha k
  have h3 : ((ε : ℂ) + a) / 2 + k ≠ 0 := fun h => h2 (by linear_combination 2 * h)
  rw [sphGenP, sphGenP, ascPochhammer_succ_eval, ascPochhammer_succ_eval, show (ε + a) / 2 + (k : ℂ) = (2 * k + ε + a) / 2 by ring,
    show (1 + ε - a) / 2 + (k : ℂ) = (2 * k + 1 + ε - a) / 2 by ring]
  generalize (ascPochhammer ℂ k).eval ((ε + a) / 2) = u at *
  field_simp

theorem sphGenS_eq (k : ℕ) : sphGenS ε a k = (4 * k + 2 * ε + 1) / (2 * k + ε + a) * sphGenP ε a k := by
  have h1 := ascPoch_ne_zero ha k
  have h2 := ha k
  have h3 : ((ε : ℂ) + a) / 2 + k ≠ 0 := fun h => h2 (by linear_combination 2 * h)
  rw [sphGenS, sphGenP, ascPochhammer_succ_eval, show (ε + a) / 2 + (k : ℂ) = (2 * k + ε + a) / 2 by ring,
    show (2 : ℂ) * k + ε + 1 / 2 = (4 * k + 2 * ε + 1) / 2 by ring]
  generalize (ascPochhammer ℂ k).eval ((ε + a) / 2) = u at *
  field_simp

/-- The telescoping identity, `k < m`, `m − k = i + 1`. -/
theorem sphGenS_telescope (k i : ℕ) : (2 * ((k + (i + 1) : ℕ) : ℂ) + ε + a) * (sphGenS ε a k * sphE (2 * k + ε + 1) (i + 1)) =
    sphGenP ε a k * sphE (2 * k + ε) (i + 1) - sphGenP ε a (k + 1) * sphE (2 * (k + 1) + ε) i := by
  have h2 := ha k
  have hG : Gamma (((2 * k + ε : ℕ) : ℂ) + (i + 1 : ℕ) + 1 / 2) ≠ 0 := by
    have := gamma_half_ne_zero (2 * k + ε + (i + 1)); push_cast at this ⊢; exact this
  have hx : ((2 * k + ε : ℕ) : ℂ) + (i + 1 : ℕ) + 1 / 2 ≠ 0 := by
    rw [show ((2 * k + ε : ℕ) : ℂ) + (i + 1 : ℕ) + 1 / 2 = ((((2 * k + ε : ℕ) : ℝ) + (i + 1 : ℕ) + 1 / 2 : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_ne_zero.2 (by positivity)
  have hf : ((i ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 i.factorial_ne_zero
  have hi : (i : ℂ) + 1 ≠ 0 := by exact_mod_cast i.succ_ne_zero
  simp only [sphE]
  rw [sphGenS_eq ha, sphGenP_succ ha,
    show ((2 * k + ε + 1 : ℕ) : ℂ) + (i + 1 : ℕ) + 1 / 2 = (((2 * k + ε : ℕ) : ℂ) + (i + 1 : ℕ) + 1 / 2) + 1 by push_cast; ring,
    show ((2 * (k + 1) + ε : ℕ) : ℂ) + i + 1 / 2 = (((2 * k + ε : ℕ) : ℂ) + (i + 1 : ℕ) + 1 / 2) + 1 by push_cast; ring,
    Complex.Gamma_add_one _ hx, Nat.factorial_succ, show 2 * k + ε + 1 + 2 * (i + 1) = 2 * k + ε + 2 * (i + 1) + 1 by ring,
    show 2 * (k + 1) + ε + 2 * i = 2 * k + ε + 2 * (i + 1) by ring, pow_succ (1 / 2 : ℂ) (2 * k + ε + 2 * (i + 1)), pow_succ (-1 : ℂ) i]
  generalize Gamma (((2 * k + ε : ℕ) : ℂ) + (i + 1 : ℕ) + 1 / 2) = g at *
  generalize (1 / 2 : ℂ) ^ (2 * k + ε + 2 * (i + 1)) = h
  generalize sphGenP ε a k = p
  push_cast at hx ⊢
  obtain ⟨q, hq⟩ : ∃ q : ℂ, q = 4 * k + 2 * ε + 2 * i + 3 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r = 2 * k + ε + a := ⟨_, rfl⟩
  have hq0 : q ≠ 0 := fun h => hx (by linear_combination (h - hq) / 2)
  rw [← hr] at h2
  rw [show (2 : ℂ) * k + ε + (i + 1) + 1 / 2 = q / 2 by rw [hq]; ring, ← hr,
    show (4 : ℂ) * k + 2 * ε + 1 = q - 2 * i - 2 by rw [hq]; ring, show (2 : ℂ) * (k + (i + 1)) + ε + a = r + 2 * (i + 1) by rw [hr]; ring,
    show (2 : ℂ) * k + 1 + ε - a = q - 2 * i - 2 - r by rw [hq, hr]; ring]
  field_simp
  ring

/-- The last term, `k = m`. -/
theorem sphGenS_last (m : ℕ) : (2 * (m : ℂ) + ε + a) * (sphGenS ε a m * sphE (2 * m + ε + 1) 0) = sphGenP ε a m * sphE (2 * m + ε) 0 := by
  have h2 := ha m
  have hG := gamma_half_ne_zero (2 * m + ε)
  have hx : ((2 * m + ε : ℕ) : ℂ) + 1 / 2 ≠ 0 := by
    rw [show ((2 * m + ε : ℕ) : ℂ) + 1 / 2 = ((((2 * m + ε : ℕ) : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_ne_zero.2 (by positivity)
  simp only [sphE, Nat.cast_zero, add_zero, mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
  rw [sphGenS_eq ha, show ((2 * m + ε + 1 : ℕ) : ℂ) + 1 / 2 = (((2 * m + ε : ℕ) : ℂ) + 1 / 2) + 1 by push_cast; ring, Complex.Gamma_add_one _ hx,
    pow_succ]
  generalize Gamma (((2 * m + ε : ℕ) : ℂ) + 1 / 2) = g at *
  generalize (1 / 2 : ℂ) ^ (2 * m + ε) = h
  generalize sphGenP ε a m = p
  push_cast at hx ⊢
  obtain ⟨q, hq⟩ : ∃ q : ℂ, q = 4 * m + 2 * ε + 1 := ⟨_, rfl⟩
  have hq0 : q ≠ 0 := fun h => hx (by linear_combination (h - hq) / 2)
  rw [show (2 : ℂ) * m + ε + 1 / 2 = q / 2 by rw [hq]; ring, ← hq]
  field_simp

/-- The coefficient of `z^{2m+ε}`. -/
theorem sum_sphGenS (m : ℕ) : (2 * (m : ℂ) + ε + a) * ∑ kl ∈ antidiagonal m, sphGenS ε a kl.1 * sphE (2 * kl.1 + ε + 1) kl.2 = sphE ε m := by
  have key : ∀ K ≤ m, (2 * (m : ℂ) + ε + a) * ∑ k ∈ range K, sphGenS ε a k * sphE (2 * k + ε + 1) (m - k) =
      sphE ε m - sphGenP ε a K * sphE (2 * K + ε) (m - K) := by
    intro K hK
    induction K with
    | zero => simp [sphGenP]
    | succ K ih =>
      obtain ⟨i, hi⟩ : ∃ i, m = K + (i + 1) := ⟨m - K - 1, by omega⟩
      rw [sum_range_succ, mul_add, ih (by omega)]
      have h := sphGenS_telescope ha K i
      rw [← hi] at h
      rw [show m - K = i + 1 by omega, show m - (K + 1) = i by omega]
      linear_combination h
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun k i => sphGenS ε a k * sphE (2 * k + ε + 1) i), sum_range_succ, mul_add, key m le_rfl,
    Nat.sub_self]
  linear_combination sphGenS_last ha m

/-- `|s_k| ≤ CK^k`. -/
theorem norm_sphGenS_le : ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ k, ‖sphGenS ε a k‖ ≤ C * K ^ k := by
  -- the ratios `(4k + 2ε + 1)/(2k + ε + a)`, `(2k + 1 + ε − a)/(2k + ε + a)` are bounded
  have hb (α β : ℂ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, ‖(α * k + β) / (2 * k + ε + a)‖ ≤ B := by
    have ht : Tendsto (fun k : ℕ => (α * k + β) / (2 * k + ε + a)) atTop (𝓝 (α / 2)) := by
      have hinv : Tendsto (fun k : ℕ => ((k : ℂ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)
      have h := (((tendsto_const_nhds (x := α)).add (hinv.const_mul β)).div
        ((tendsto_const_nhds (x := (2 : ℂ))).add (hinv.const_mul (ε + a))) (by simp))
      rw [mul_zero, mul_zero, add_zero, add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have h1 := ha k
      change (α + β * (k : ℂ)⁻¹) / (2 + (ε + a) * (k : ℂ)⁻¹) = _
      rw [show α + β * (k : ℂ)⁻¹ = (α * k + β) / k by field_simp, show 2 + (ε + a) * (k : ℂ)⁻¹ = (2 * k + ε + a) / k by field_simp; ring,
        div_div_div_cancel_right₀ hk0]
    obtain ⟨B, hB⟩ := ht.norm.bddAbove_range
    exact ⟨|B|, abs_nonneg _, fun k => (hB ⟨k, rfl⟩).trans (le_abs_self B)⟩
  obtain ⟨B₁, h1, h1'⟩ := hb 4 (2 * ε + 1)
  obtain ⟨B₂, h2, h2'⟩ := hb 2 (1 + ε - a)
  have hp (k : ℕ) : ‖sphGenP ε a k‖ ≤ B₂ ^ k := by
    induction k with
    | zero => simp [sphGenP]
    | succ k ih =>
      rw [sphGenP_succ ha, norm_mul, pow_succ, mul_comm]
      have := h2' k
      rw [show (2 : ℂ) * k + (1 + ε - a) = 2 * k + 1 + ε - a by ring] at this
      gcongr
  refine ⟨B₁, B₂, h1, h2, fun k => ?_⟩
  rw [sphGenS_eq ha, norm_mul]
  have := h1' k
  rw [show (4 : ℂ) * k + (2 * ε + 1) = 4 * k + 2 * ε + 1 by ring] at this
  exact mul_le_mul this (hp k) (norm_nonneg _) h1

end

/-- `|E_n(i)| ≤ 2/(i! (n − 1)!)`, in terms of `r = n + 1`. -/
theorem norm_sphE_le (n i : ℕ) : ‖sphE (n + 2) i‖ ≤ 2 / (i ! * n !) := by
  have hG : (n ! : ℝ) ≤ Real.Gamma (n + 2 + i + 1 / 2) := by
    have h1 := Real.Gamma_strictMonoOn_Ici.monotoneOn (show ((n : ℝ) + 2) ∈ Set.Ici 2 from by simp)
      (show ((n : ℝ) + 2 + i + 1 / 2) ∈ Set.Ici 2 from by simp only [Set.mem_Ici]; have : (0 : ℝ) ≤ n + i := by positivity
                                                          linarith) (by have : (0 : ℝ) ≤ i := i.cast_nonneg; linarith)
    have h2 : Real.Gamma ((n : ℝ) + 2) = (n + 1)! := by
      rw [← Real.Gamma_nat_eq_factorial]; push_cast; ring_nf
    rw [h2] at h1
    exact le_trans (by exact_mod_cast Nat.factorial_le (Nat.le_succ n)) h1
  have hn : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  have hi : (0 : ℝ) < i ! := by exact_mod_cast i.factorial_pos
  have hGn : ‖Gamma (((n + 2 : ℕ) : ℂ) + i + 1 / 2)‖ = Real.Gamma (n + 2 + i + 1 / 2) := by
    rw [show ((n + 2 : ℕ) : ℂ) + i + 1 / 2 = ((n + 2 + i + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal, norm_real,
      Real.norm_of_nonneg (hn.le.trans hG)]
  have hπ : √π ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]
  rw [sphE, norm_mul, norm_mul, norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, hGn, norm_natCast, norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  calc _ ≤ 2 * 1 * (1 / ((i ! : ℝ) * (n ! : ℝ))) := by
        gcongr
        exact pow_le_one₀ (by norm_num) (by norm_num)
    _ = 2 / ((i ! : ℝ) * (n ! : ℝ)) := by ring

theorem norm_sphE_le' {r : ℕ} (hr : 1 ≤ r) (i : ℕ) : ‖sphE r i‖ ≤ 2 / (i ! * (r - 2)!) := by
  rcases Nat.lt_or_ge r 2 with h | h
  · obtain rfl : r = 1 := by omega
    have h1 : (i ! : ℝ) ≤ (2 * i + 1)! := by exact_mod_cast Nat.factorial_le (by omega)
    have hi : (0 : ℝ) < i ! := by exact_mod_cast i.factorial_pos
    rw [(sphE_zero i).2, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_natCast, show 1 - 2 = 0 from rfl, Nat.factorial_zero,
      Nat.cast_one, mul_one]
    exact div_le_div₀ (by norm_num) (by norm_num) hi h1
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
    exact norm_sphE_le n i

/-- `∑_k s_k𝗃_{2k+ε}(z) = ∑_m (−1)^m z^{2m+ε}/((2m + ε + a)(2m + ε)!)` (`E_{ε−1}(m) = (−1)^m/(2m + ε)!`). -/
theorem hasSum_sphGenS {ε : ℕ} {a : ℂ} (ha : ∀ m : ℕ, 2 * (m : ℂ) + ε + a ≠ 0) (z : ℂ) :
    HasSum (fun k : ℕ => sphGenS ε a k * sphJ (2 * k + ε) z) (∑' m : ℕ, sphE ε m * z ^ (2 * m + ε) / (2 * m + ε + a)) := by
  obtain ⟨C, K, hC, hK, hS⟩ := norm_sphGenS_le ha
  set G : ℕ × ℕ → ℂ := fun kl => sphGenS ε a kl.1 * (sphE (2 * kl.1 + ε + 1) kl.2 * z ^ (2 * kl.1 + ε + 2 * kl.2)) with hG
  set R := ‖z‖ + 1
  have hR : 1 ≤ R := le_add_of_nonneg_left (norm_nonneg z)
  have hzR : ‖z‖ ≤ R := le_add_of_nonneg_right zero_le_one
  -- absolute convergence
  have hsum : Summable G := by
    have hu : Summable fun k : ℕ => C * K ^ k * (2 * R ^ ε * (R ^ 2) ^ k) / ((k - 1 : ℕ)! : ℝ) := by
      rw [← summable_nat_add_iff 1]
      refine ((Real.summable_pow_div_factorial (K * R ^ 2)).mul_left (C * K * (2 * R ^ ε * R ^ 2))).congr fun k => ?_
      rw [Nat.add_sub_cancel, mul_pow, pow_succ, pow_succ]; ring
    have hv : Summable fun i : ℕ => (R ^ 2) ^ i / (i ! : ℝ) := Real.summable_pow_div_factorial _
    refine Summable.of_norm_bounded (hu.mul_of_nonneg hv (fun _ => by positivity) fun _ => by positivity) fun kl => ?_
    obtain ⟨k, i⟩ := kl
    have h1 : ((k - 1 : ℕ)! : ℝ) ≤ (2 * k + ε + 1 - 2)! := by exact_mod_cast Nat.factorial_le (by omega)
    have h2 : (0 : ℝ) < (k - 1 : ℕ)! := by exact_mod_cast (k - 1).factorial_pos
    have h3 : (0 : ℝ) < i ! := by exact_mod_cast i.factorial_pos
    simp only [hG]
    rw [norm_mul, norm_mul, norm_pow]
    calc _ ≤ C * K ^ k * (2 / (i ! * (k - 1 : ℕ)!) * R ^ (2 * k + ε + 2 * i)) := by
          gcongr
          · exact hS k
          · exact (norm_sphE_le' (by omega) i).trans (by gcongr)
      _ = _ := by rw [pow_add, pow_add, pow_mul, pow_mul]; field_simp
  have h1 (k : ℕ) : HasSum (fun i => G (k, i)) (sphGenS ε a k * sphJ (2 * k + ε) z) := (hasSum_sphE (2 * k + ε) z).mul_left _
  have h2 : HasSum (fun k : ℕ => sphGenS ε a k * sphJ (2 * k + ε) z) (∑' kl, G kl) := hsum.hasSum.prod_fiberwise h1
  have h3 : ∑' kl, G kl = ∑' m : ℕ, sphE ε m * z ^ (2 * m + ε) / (2 * m + ε + a) := by
    rw [hsum.tsum_prod' fun b => hsum.prod_factor b, tsum_tsum_eq_tsum_antidiagonal hsum]
    refine tsum_congr fun m => ?_
    rw [eq_div_iff (ha m), ← sum_sphGenS ha m, sum_mul, mul_sum, sum_mul]
    refine sum_congr rfl fun kl hkl => ?_
    have hm : kl.1 + kl.2 = m := mem_antidiagonal.1 hkl
    simp only [hG]
    rw [show 2 * kl.1 + ε + 2 * kl.2 = 2 * m + ε by omega]
    ring
  rwa [h3] at h2

/-- **DLMF 8.21.16**, `a ≠ −1, −3, −5, …`. -/
theorem dlmf_8_21_16 {a : ℂ} (ha : ∀ m : ℕ, a ≠ -(2 * m + 1)) (z : ℂ) : HasSum (fun k : ℕ =>
    z ^ a * ((2 * k + 3 / 2) * (ascPochhammer ℂ k).eval (1 - 1 / 2 * a) / (ascPochhammer ℂ (k + 1)).eval (1 / 2 + 1 / 2 * a) *
      sphJ (2 * k + 1) z)) (genSi a z) := by
  have h := (hasSum_sphGenS (ε := 1) (a := a) (fun m h => ha m (by push_cast at h; linear_combination h)) z).mul_left (z ^ a)
  have e : z ^ a * ∑' m : ℕ, sphE 1 m * z ^ (2 * m + 1) / (2 * m + (1 : ℕ) + a) = genSi a z := by
    rw [← tsum_mul_left, ← (dlmf_8_21_14 a z).tsum_eq]
    refine tsum_congr fun m => ?_
    rw [(sphE_zero m).2]; push_cast
    rw [show (2 : ℂ) * m + 1 + a = 2 * m + a + 1 by ring, div_mul_eq_mul_div, div_div, mul_comm ((2 * m + 1)! : ℂ)]
  rw [e] at h
  refine h.congr_fun fun k => ?_
  rw [sphGenS]; push_cast
  rw [show (1 + 1 - a) / 2 = 1 - 1 / 2 * a by ring, show (1 + a) / 2 = 1 / 2 + 1 / 2 * a by ring]
  ring

/-- **DLMF 8.21.17**, `a ≠ 0, −2, −4, …`. -/
theorem dlmf_8_21_17 {a : ℂ} (ha : ∀ m : ℕ, a ≠ -(2 * m)) (z : ℂ) : HasSum (fun k : ℕ =>
    z ^ a * ((2 * k + 1 / 2) * (ascPochhammer ℂ k).eval (1 / 2 - 1 / 2 * a) / (ascPochhammer ℂ (k + 1)).eval (1 / 2 * a) *
      sphJ (2 * k) z)) (genCi a z) := by
  have h := (hasSum_sphGenS (ε := 0) (a := a) (fun m h => ha m (by push_cast at h; linear_combination h)) z).mul_left (z ^ a)
  have e : z ^ a * ∑' m : ℕ, sphE 0 m * z ^ (2 * m + 0) / (2 * m + (0 : ℕ) + a) = genCi a z := by
    rw [← tsum_mul_left, ← (dlmf_8_21_15 a z).tsum_eq]
    refine tsum_congr fun m => ?_
    rw [(sphE_zero m).1]; push_cast
    rw [add_zero, add_zero, div_mul_eq_mul_div, div_div, mul_comm ((2 * m)! : ℂ)]
  rw [e] at h
  refine h.congr_fun fun k => ?_
  rw [sphGenS]; push_cast
  rw [show (1 + 0 - a) / 2 = 1 / 2 - 1 / 2 * a by ring, show (0 + a) / 2 = 1 / 2 * a by ring, add_zero]
  rfl

end Azurite.DLMF
