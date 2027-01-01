/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Equiv.GammaQuotNear
public import Azurite.Theory.Transcendental.PolygammaStirling

@[expose] public section

/-!
# `Γ`, `1/Γ`, `ψ` and `ψ⁽ᵐ⁾` next to an integer

The estimates behind the paths of `AzBigExpFloat/GammaNear.lean`.  For a tiny `d`:

* `gamma_near_nat`: `Γ(k + d) = (k − 1)! F`, `k ≥ 1`;
* `gamma_near_pole`: `Γ(d − n) = (−1)ⁿ/(n! d) · F`, `n ≥ 1`;
* `psi_near_pole`: `ψ(d − n) = −F/d`, `n ≥ 1`;
* `polygamma_near_pole`: `ψ⁽ᵐ⁾(d − n) = (−1)ᵐ⁺¹ m!/dᵐ⁺¹ · F`, `n ≥ 1`, `m ≥ 1`;

with `F` close to `1`, on a known side.
-/

namespace Azurite.AzBigExpFloat

open Finset
open Azurite.DLMF (psiR)
open scoped Nat

/-- `e^t` for small `t`: on the side of `t`, and within `2|t|`. -/
theorem exp_near_one {t : ℝ} (ht : |t| ≤ 1 / 2) : |Real.exp t - 1| ≤ 2 * |t| := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := t) (by linarith)
  have h2 : t ^ 2 ≤ |t| := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  calc |Real.exp t - 1| = |(Real.exp t - 1 - t) + t| := by ring_nf
    _ ≤ |Real.exp t - 1 - t| + |t| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- **`Γ` next to a positive integer.** -/
theorem gamma_near_nat {k : ℕ} (hk : 1 ≤ k) {d : ℝ} (hd0 : d ≠ 0) (hd : |d| ≤ 1 / 16) (hkd : |d| * (k + 1) ≤ 1 / 2) :
    ∃ F : ℝ, Real.Gamma (k + d) = (k - 1)! * F ∧ |F - 1| ≤ 2 * |d| * (k + 1) ∧ (F ≠ 1) ∧ (1 < F ↔ (0 < d ↔ 2 ≤ k)) := by
  obtain ⟨d1, d2⟩ := abs_le.mp hd
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hψ : ∀ t ∈ Set.Icc ((k : ℝ) - 1 / 16) (k + 1 / 16), (if k = 1 then -(15 / 16) else 1 / 8) ≤ psiR t ∧ psiR t ≤ if k = 1 then -(1 / 8) else (k : ℝ) + 1 := by
    intro t ht
    by_cases h1 : k = 1
    · rw [ite_eq_left h1, ite_eq_left h1]
      rw [h1, Nat.cast_one] at ht
      exact psiR_near_one (by linarith [ht.1]) (by linarith [ht.2])
    · rw [ite_eq_right h1, ite_eq_right h1]
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      have ht0 : 0 < t := by linarith [ht.1]
      constructor
      · have h2 := DLMF.psiR_mono (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 15 / 16 + 1)) (Set.mem_Ioi.mpr ht0) (by linarith [ht.1])
        rw [DLMF.psiR_add_one (pos_ne_neg_nat (by norm_num))] at h2
        have := (psiR_near_one (t := 15 / 16) le_rfl (by norm_num)).1
        norm_num at h2 this ⊢; linarith
      · exact (psiR_log_bounds ht0).2.trans ((Real.log_le_sub_one_of_pos ht0).trans (by linarith [ht.2]))
  obtain ⟨θ, e, t1, t2⟩ := gamma_quot_tiny_y (a := (k : ℝ) - 1 / 16) (b := k + 1 / 16) (x := k) (y := d)
    (fun t ht => pos_ne_neg_nat (by linarith [ht.1])) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hψ hd0
  have hG : Real.Gamma k = (k - 1)! := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    push_cast; rw [Real.Gamma_nat_eq_factorial]
  have hf : (0 : ℝ) < ((k - 1)! : ℕ) := by exact_mod_cast Nat.factorial_pos _
  have hda := abs_pos.mpr hd0
  have hθ : |θ| ≤ k + 1 ∧ θ ≠ 0 ∧ (0 < θ ↔ 2 ≤ k) := by
    by_cases h1 : k = 1
    · rw [ite_eq_left h1] at t1 t2
      refine ⟨by rw [abs_le]; constructor <;> linarith, by intro h0; rw [h0] at t2; norm_num at t2, ⟨fun h => by linarith, fun h => by omega⟩⟩
    · rw [ite_eq_right h1] at t1 t2
      exact ⟨by rw [abs_le]; constructor <;> linarith, by intro h0; rw [h0] at t1; norm_num at t1, ⟨fun _ => by omega, fun _ => by linarith⟩⟩
  obtain ⟨θ1, θ2, θ3⟩ := hθ
  have hdθ : |d * θ| ≤ |d| * (k + 1) := by rw [abs_mul]; gcongr
  refine ⟨Real.exp (d * θ), ?_, ?_, ?_, ?_⟩
  · rw [← e, hG]; field_simp
  · exact (exp_near_one (hdθ.trans hkd)).trans (by linarith)
  · rw [Ne, Real.exp_eq_one_iff]; exact mul_ne_zero hd0 θ2
  · rw [Real.one_lt_exp_iff, ← θ3]
    constructor
    · intro h; exact pos_iff_pos_of_mul_pos h
    · intro h
      rcases lt_or_gt_of_ne hd0 with h' | h'
      · have : ¬ 0 < θ := fun hh => absurd (h.mpr hh) (by linarith)
        exact mul_pos_of_neg_of_neg h' (lt_of_le_of_ne (not_lt.mp this) θ2)
      · exact mul_pos h' (h.mp h')

/-- `Γ` at `d − n`, by the recurrence. -/
theorem gamma_sub_nat {d : ℝ} (hd0 : d ≠ 0) (hd : |d| < 1) (n : ℕ) :
    Real.Gamma (d - n) = (-1) ^ n / (n ! * d) * (Real.Gamma (1 + d) / ∏ i ∈ range n, (1 - d / (i + 1))) := by
  obtain ⟨d1, d2⟩ := abs_lt.mp hd
  induction n with
  | zero => rw [add_comm, Real.Gamma_add_one hd0]; simp; field_simp
  | succ n ih =>
    have h1 : d - (n + 1 : ℕ) ≠ 0 := by
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      push_cast; intro h0; linarith
    have h2 := Real.Gamma_add_one h1
    rw [show d - ((n + 1 : ℕ) : ℝ) + 1 = d - n by push_cast; ring, ih] at h2
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h3 : (1 - d / ((n : ℝ) + 1)) ≠ 0 := by
      intro h0
      apply h1; push_cast; field_simp at h0; linarith
    have h4 : d - ((n + 1 : ℕ) : ℝ) = -((n : ℝ) + 1) * (1 - d / ((n : ℝ) + 1)) := by push_cast; field_simp; ring
    have h5 : Real.Gamma (d - ((n + 1 : ℕ) : ℝ)) = (-1) ^ n / (n ! * d) * (Real.Gamma (1 + d) / ∏ i ∈ range n, (1 - d / (i + 1))) / (d - ((n + 1 : ℕ) : ℝ)) := by
      rw [h2]; field_simp
    rw [h5, h4, prod_range_succ, Nat.factorial_succ, pow_succ]
    push_cast
    generalize (∏ i ∈ range n, (1 - d / ((i : ℝ) + 1))) = P
    by_cases hP : P = 0
    · simp [hP]
    field_simp

/-- **`Γ` next to a pole `−n`**, `n ≥ 1`. -/
theorem gamma_near_pole {n : ℕ} (hn : 1 ≤ n) {d : ℝ} (hd0 : d ≠ 0) (hd : |d| ≤ 1 / 16) (hnd : n * |d| ≤ 1 / 2) :
    ∃ F : ℝ, Real.Gamma (d - n) = (-1) ^ n / (n ! * d) * F ∧ |F - 1| ≤ 2 * n * |d| ∧ F ≠ 1 ∧ (1 < F ↔ 0 < d) := by
  obtain ⟨d1, d2⟩ := abs_le.mp hd
  obtain ⟨θ, e, t1, t2⟩ := gamma_quot_tiny_y (a := 15 / 16) (b := 17 / 16) (x := 1) (y := d) (l := -(15 / 16)) (u := -(1 / 8))
    (fun t ht => pos_ne_neg_nat (by linarith [ht.1])) ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (fun t ht => psiR_near_one ht.1 ht.2) hd0
  rw [Real.Gamma_one, div_one] at e
  have hprod := gamma_sub_nat hd0 (by linarith : |d| < 1) n
  obtain ⟨P, hP⟩ : ∃ P, P = ∏ i ∈ range n, (1 - d / ((i : ℝ) + 1)) := ⟨_, rfl⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∏ i ∈ range m, (1 - d / (((i + 1 : ℕ) : ℝ) + 1)) := ⟨_, rfl⟩
  have hPQ : P = Q * (1 - d) := by rw [hP, prod_range_succ', hQ]; simp
  have hn1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  refine ⟨Real.Gamma (1 + d) / P, by rw [hP]; exact hprod, ?_⟩
  rw [e]
  have hE := Real.exp_pos (d * θ)
  have hfac (i : ℕ) : |d / ((i : ℝ) + 1)| ≤ |d| := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (i : ℝ) + 1)]
    exact div_le_self (abs_nonneg d) (by linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)])
  rcases lt_or_gt_of_ne hd0 with h | h
  · -- `d < 0`
    have hda : |d| = -d := abs_of_neg h
    rw [hda] at hnd hfac ⊢
    have g1 (i : ℕ) : 1 ≤ 1 - d / ((i : ℝ) + 1) ∧ 1 - d / ((i : ℝ) + 1) ≤ 1 - d := by
      have h1 : d / ((i : ℝ) + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h.le (by positivity)
      have h2 := (abs_le.mp (hfac i)).1
      constructor <;> linarith
    have hQ1 : 1 ≤ Q := by rw [hQ]; exact one_le_prod₀ fun i _ => (g1 _).1
    have hPu : P ≤ (1 - d) ^ (m + 1) := by
      rw [hP]
      refine (prod_le_prod₀ (fun i _ => by linarith [(g1 i).1]) fun i _ => (g1 i).2).trans_eq ?_
      rw [prod_const, card_range]
    have hP0 : 0 < P := by rw [hPQ]; nlinarith
    have hlt : Real.exp (d * θ) / P < 1 := by
      rw [div_lt_one hP0, hPQ]
      have h3 : Real.exp (d * θ) ≤ Real.exp (15 / 16 * -d) := Real.exp_le_exp.2 (by nlinarith)
      have h4 := Real.exp_bound_div_one_sub_of_interval (x := 15 / 16 * -d) (by linarith) (by linarith)
      have h5 : 1 / (1 - 15 / 16 * -d) < 1 - d := by rw [div_lt_iff₀ (by linarith)]; nlinarith
      nlinarith
    have hge : 1 - ((m + 1 : ℕ) : ℝ) * -d ≤ Real.exp (d * θ) / P := by
      rw [le_div_iff₀ hP0]
      have h6 : 1 ≤ Real.exp (d * θ) := Real.one_le_exp (by nlinarith)
      have h7 := one_add_mul_le_pow (show -2 ≤ d by linarith) (m + 1)
      have h8 : (1 + d) ^ (m + 1) * (1 - d) ^ (m + 1) ≤ 1 := by
        rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
      have h9 : 0 ≤ 1 - ((m + 1 : ℕ) : ℝ) * -d := by linarith
      calc _ ≤ (1 + d) ^ (m + 1) * (1 - d) ^ (m + 1) := mul_le_mul (by linarith) hPu hP0.le (pow_nonneg (by linarith) _)
        _ ≤ 1 := h8
        _ ≤ _ := h6
    exact ⟨by rw [abs_le]; constructor <;> nlinarith, hlt.ne, ⟨fun hh => absurd hh (not_lt.mpr hlt.le), fun hh => absurd hh (not_lt.mpr h.le)⟩⟩
  · -- `d > 0`
    have hda : |d| = d := abs_of_pos h
    rw [hda] at hnd hfac ⊢
    have g1 (i : ℕ) : 1 - d ≤ 1 - d / ((i : ℝ) + 1) ∧ 1 - d / ((i : ℝ) + 1) ≤ 1 := by
      have h1 : 0 ≤ d / ((i : ℝ) + 1) := by positivity
      have h2 := (abs_le.mp (hfac i)).2
      constructor <;> linarith
    have hQ0 : 0 < Q := by rw [hQ]; exact prod_pos fun i _ => by linarith [(g1 (i + 1)).1]
    have hQ1 : Q ≤ 1 := by rw [hQ]; exact prod_le_one₀ (fun i _ => by linarith [(g1 (i + 1)).1]) fun i _ => (g1 (i + 1)).2
    have hP0 : 0 < P := by rw [hPQ]; exact mul_pos hQ0 (by linarith)
    have hPl : 1 - ((m + 1 : ℕ) : ℝ) * d ≤ P := by
      have h7 := one_add_mul_le_pow (show -2 ≤ -d by linarith) (m + 1)
      have h8 : (1 - d) ^ (m + 1) ≤ P := by
        rw [hP, ← card_range (m + 1), ← prod_const]
        simp only [card_range]
        exact prod_le_prod₀ (fun i _ => by linarith) fun i _ => (g1 i).1
      calc _ = 1 + ((m + 1 : ℕ) : ℝ) * -d := by ring
        _ ≤ (1 + -d) ^ (m + 1) := h7
        _ ≤ P := by rw [← sub_eq_add_neg]; exact h8
    have hgt : 1 < Real.exp (d * θ) / P := by
      rw [one_lt_div hP0]
      have h3 : Real.exp (-(15 / 16) * d) ≤ Real.exp (d * θ) := Real.exp_le_exp.2 (by nlinarith)
      have h4 := Real.add_one_le_exp (-(15 / 16) * d)
      have h5 : P ≤ 1 - d := by rw [hPQ]; nlinarith
      nlinarith
    have hle : Real.exp (d * θ) / P ≤ 1 + 2 * (((m + 1 : ℕ) : ℝ) * d) := by
      rw [div_le_iff₀ hP0]
      have h6 : Real.exp (d * θ) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have h9 : 0 ≤ ((m + 1 : ℕ) : ℝ) * d := by positivity
      nlinarith
    exact ⟨by rw [abs_le]; constructor <;> nlinarith, hgt.ne', ⟨fun _ => h, fun _ => hgt⟩⟩

/-- `ψ` at `d − n`, by the recurrence. -/
theorem psi_sub_nat {d : ℝ} (hd0 : d ≠ 0) (hd : |d| < 1) (n : ℕ) :
    psiR (d - n) = -(1 / d) + (psiR (1 + d) + ∑ i ∈ range n, 1 / ((i : ℝ) + 1 - d)) := by
  obtain ⟨d1, d2⟩ := abs_lt.mp hd
  have hnp (n m : ℕ) : d - n ≠ -m := fun h => by
    have e : d = ((n : ℤ) - m : ℤ) := by push_cast; linarith
    have h1 : ((n : ℤ) - m : ℤ) = 0 := by
      rw [e] at d1 d2
      have a : (-1 : ℤ) < (n : ℤ) - m := by exact_mod_cast d1
      have b : (n : ℤ) - m < 1 := by exact_mod_cast d2
      omega
    rw [h1] at e; exact hd0 (by simpa using e)
  induction n with
  | zero =>
    have h := DLMF.psiR_add_one (hnp 0)
    simp only [Nat.cast_zero, sub_zero, range_zero, sum_empty, add_zero] at h ⊢
    rw [add_comm 1 d, h]; ring
  | succ n ih =>
    have h := DLMF.psiR_add_one (hnp (n + 1))
    rw [show d - ((n + 1 : ℕ) : ℝ) + 1 = d - n by push_cast; ring, ih] at h
    rw [sum_range_succ]
    have hne : (n : ℝ) + 1 - d ≠ 0 := by have := (n.cast_nonneg : (0 : ℝ) ≤ n); intro h0; linarith
    have e : 1 / (d - ((n + 1 : ℕ) : ℝ)) = -(1 / ((n : ℝ) + 1 - d)) := by
      rw [show d - ((n + 1 : ℕ) : ℝ) = -((n : ℝ) + 1 - d) by push_cast; ring, div_neg]
    rw [e] at h; linarith

/-- **`ψ` next to a pole `−n`**, `n ≥ 1`. -/
theorem psi_near_pole {n : ℕ} (hn : 1 ≤ n) {d : ℝ} (hd0 : d ≠ 0) (hd : |d| ≤ 1 / 32) :
    ∃ F : ℝ, psiR (d - n) = -(1 / d) * F ∧ |F - 1| ≤ 2 * n * |d| ∧ F ≠ 1 ∧ (1 < F ↔ d < 0) := by
  obtain ⟨d1, d2⟩ := abs_le.mp hd
  obtain ⟨H, hH⟩ : ∃ H, H = psiR (1 + d) + ∑ i ∈ range n, 1 / ((i : ℝ) + 1 - d) := ⟨_, rfl⟩
  have h := psi_sub_nat hd0 (by linarith : |d| < 1) n
  rw [← hH] at h
  obtain ⟨p1, p2⟩ := psiR_near_one (t := 1 + d) (by linarith) (by linarith)
  have hpos (i : ℕ) : 0 < (i : ℝ) + 1 - d := by have := (i.cast_nonneg : (0 : ℝ) ≤ i); linarith
  have hs1 : 32 / 33 ≤ ∑ i ∈ range n, 1 / ((i : ℝ) + 1 - d) := by
    have h1 := single_le_sum (f := fun i : ℕ => 1 / ((i : ℝ) + 1 - d)) (fun i _ => (one_div_pos.2 (hpos i)).le) (mem_range.2 (by omega : 0 < n))
    refine le_trans ?_ h1
    rw [div_le_div_iff₀ (by norm_num) (hpos 0)]; push_cast; linarith
  have hs2 : ∑ i ∈ range n, 1 / ((i : ℝ) + 1 - d) ≤ n * (32 / 31) := by
    refine (sum_le_card_nsmul _ _ (32 / 31) fun i _ => ?_).trans_eq (by rw [card_range, nsmul_eq_mul])
    rw [div_le_div_iff₀ (hpos i) (by norm_num)]
    have := (i.cast_nonneg : (0 : ℝ) ≤ i); linarith
  have hH0 : 0 < H := by rw [hH]; norm_num at p1 hs1 ⊢; linarith
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  refine ⟨1 - d * H, by rw [h]; field_simp; ring, ?_, ?_, ?_⟩
  · rw [show 1 - d * H - 1 = -(d * H) by ring, abs_neg, abs_mul, abs_of_pos hH0, mul_comm]
    gcongr
    rw [hH]; linarith
  · intro h0; exact mul_ne_zero hd0 hH0.ne' (by linarith)
  · constructor
    · intro hh; by_contra hc; push Not at hc; nlinarith
    · intro hh; nlinarith

/-- **`ψ⁽ᵐ⁾` next to a pole `−n`**, `n ≥ 1`, `m ≥ 1`.  For an even `m` the two sides of the pole nearly cancel in
the correction, and the side is that of `d` only for a `|d|` below about `(2n + 4)^(−m−1)`. -/
theorem polygamma_near_pole {m n : ℕ} (hm : 1 ≤ m) {d : ℝ} (hd0 : d ≠ 0) (hd : |d| ≤ 1 / 4)
    (hside : 2 * (m + 1) * n * (2 * (n + 2)) ^ (m + 1) * |d| < 1) :
    ∃ F : ℝ, polygammaR m (d - n) = (-1) ^ (m + 1) * (m ! / d ^ (m + 1)) * F ∧
      |F - 1| ≤ (2 * |d|) ^ (m + 1) * (n + 2 * (m + 1)) ∧ F ≠ 1 ∧ (1 < F ↔ (m % 2 = 1 ∨ 0 < d)) := by
  obtain ⟨d1, d2⟩ := abs_le.mp hd
  obtain ⟨M, hM⟩ : ∃ M, M = m + 1 := ⟨_, rfl⟩
  have hMR : (m : ℝ) + 1 = M := by rw [hM]; push_cast; ring
  rw [hMR] at hside ⊢
  rw [← hM] at hside ⊢
  have hm0 : (0 : ℝ) < (m ! : ℕ) := by exact_mod_cast Nat.factorial_pos m
  have hdM : d ^ M ≠ 0 := pow_ne_zero _ hd0
  have hnp (m' : ℕ) : d - n ≠ -m' := fun h => by
    have e : d = ((n : ℤ) - m' : ℤ) := by push_cast; linarith
    have h1 : ((n : ℤ) - m' : ℤ) = 0 := by
      rw [e] at d1 d2
      have a : (-1 : ℤ) < (n : ℤ) - m' := by
        have : (-1 : ℝ) < (((n : ℤ) - m' : ℤ) : ℝ) := by linarith
        exact_mod_cast this
      have b : (n : ℤ) - m' < 1 := by
        have : (((n : ℤ) - m' : ℤ) : ℝ) < 1 := by linarith
        exact_mod_cast this
      omega
    rw [h1] at e; exact hd0 (by simpa using e)
  have hnp0 (m' : ℕ) : d ≠ -m' := fun h => by
    refine hnp (m' + n) ?_; push_cast; linarith
  have hsq : ((-1 : ℝ) ^ M) * (-1) ^ M = 1 := by rw [← mul_pow]; norm_num
  -- `Z = ∑ 1/(k + 1 + d)^M`
  obtain ⟨t, ht, ht0, htu⟩ := polygammaR_near_zero hm hd0 hd
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = t / m ! := ⟨_, rfl⟩
  have hZs : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1 + d) ^ M) Z := by
    have h1 := (hasSum_polygammaR hm hnp0).mul_left ((-1 : ℝ) ^ M / m !)
    have h2 := (hasSum_nat_add_iff' 1).mpr h1
    rw [sum_range_one] at h2
    have e : (-1 : ℝ) ^ M / m ! * polygammaR m d - (-1) ^ M / m ! * ((-1) ^ (m + 1) * (m ! : ℝ) / (((0 : ℕ) : ℝ) + d) ^ (m + 1)) = Z := by
      rw [← hM] at ht ⊢
      rw [hZ, Nat.cast_zero, zero_add]
      have : t = (-1) ^ M * polygammaR m d - m ! / d ^ M := by linarith
      rw [this, show (-1 : ℝ) ^ M / m ! * polygammaR m d - (-1) ^ M / m ! * ((-1) ^ M * (m ! : ℝ) / d ^ M)
        = ((-1) ^ M * polygammaR m d - (-1) ^ M * (-1) ^ M * ((m ! : ℝ) / d ^ M)) / (m ! : ℝ) by ring, hsq, one_mul]
    rw [e] at h2
    refine h2.congr_fun fun k => ?_
    rw [← hM]
    have : (((k + 1 : ℕ) : ℝ) + d) ^ M = ((k : ℝ) + 1 + d) ^ M := by push_cast; ring
    rw [this, show (-1 : ℝ) ^ M / m ! * ((-1) ^ M * (m ! : ℝ) / ((k : ℝ) + 1 + d) ^ M)
      = (-1) ^ M * (-1) ^ M * ((m ! : ℝ) / (m ! : ℝ)) * (1 / ((k : ℝ) + 1 + d) ^ M) by ring, hsq, div_self hm0.ne', one_mul, one_mul]
  have hpk (k : ℕ) : 0 < (k : ℝ) + 1 + d ∧ 1 / 2 ≤ (k : ℝ) + 1 - d := by
    have := (k.cast_nonneg : (0 : ℝ) ≤ k); constructor <;> linarith
  have hZu : Z ≤ 2 ^ M * (2 * M) := by
    rw [hZ, div_le_iff₀ hm0]
    refine htu.trans_eq ?_
    rw [Nat.factorial_succ, show m + 2 = M + 1 by omega, pow_succ]; push_cast; rw [hMR]; ring
  have hZ0 : 0 < Z := by rw [hZ]; positivity
  -- the recurrence
  obtain ⟨T, hT⟩ : ∃ T, T = Z + ∑ i ∈ range n, 1 / (d - (i + 1)) ^ M := ⟨_, rfl⟩
  have hval : polygammaR m (d - n) = (-1) ^ M * (m ! / d ^ M) * (1 + d ^ M * T) := by
    have h := polygammaR_add_nat hm hnp n
    rw [sub_add_cancel, ← hM, ← sum_range_reflect] at h
    have e : ∑ j ∈ range n, 1 / (d - n + ((n - 1 - j : ℕ) : ℝ)) ^ M = ∑ i ∈ range n, 1 / (d - (i + 1)) ^ M := by
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.1 hj
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; congr 2; push_cast; ring
    have hp : polygammaR m d = (-1) ^ M * (m ! / d ^ M + t) := by
      rw [← hM] at ht
      rw [← ht, ← mul_assoc, hsq, one_mul]
    have htz : t = m ! * Z := by rw [hZ]; field_simp
    rw [h, e, hp, htz, hT]
    have hc : (m ! : ℝ) / d ^ M * d ^ M = m ! := div_mul_cancel₀ _ hdM
    generalize (∑ i ∈ range n, 1 / (d - ((i : ℝ) + 1)) ^ M) = Y
    linear_combination -((-1) ^ M * (Z + Y)) * hc
  have hTu : |T| ≤ 2 ^ M * (n + 2 * M) := by
    rw [hT]
    refine (abs_add_le _ _).trans ?_
    have h1 : |∑ i ∈ range n, 1 / (d - (i + 1)) ^ M| ≤ n * 2 ^ M := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 ^ M) fun i _ => ?_).trans_eq (by rw [card_range, nsmul_eq_mul]))
      rw [abs_div, abs_one, abs_pow, div_le_iff₀ (pow_pos (by rw [abs_sub_comm]; exact abs_pos.2 (by linarith [(hpk i).2])) _), ← mul_pow]
      refine one_le_pow₀ ?_
      rw [abs_sub_comm, show (i : ℝ) + 1 - d = i + 1 - d from rfl, abs_of_pos (by linarith [(hpk i).2])]
      linarith [(hpk i).2]
    rw [abs_of_pos hZ0]; linarith
  have hTpos : 0 < T := by
    -- compare the first `n + 1` terms of `Z`
    have h1 := sum_le_hasSum (range (n + 1)) (fun k _ => (one_div_pos.2 (pow_pos (hpk k).1 M)).le) hZs
    rw [sum_range_succ] at h1
    have htail : 1 / ((n : ℝ) + 2) ^ M ≤ 1 / ((n : ℝ) + 1 + d) ^ M :=
      one_div_le_one_div_of_le (pow_pos (hpk n).1 M) (pow_le_pow_left₀ (hpk n).1.le (by linarith) M)
    have hterm (i : ℕ) : -(2 * M * |d| * 2 ^ M) ≤ 1 / ((i : ℝ) + 1 + d) ^ M + 1 / (d - (i + 1)) ^ M := by
      have hR : 0 ≤ 2 * M * |d| * 2 ^ M := by positivity
      obtain ⟨q1, q2⟩ := hpk i
      have q3 : 0 < (i : ℝ) + 1 - d := by linarith
      rcases Nat.even_or_odd M with hev | hodd
      · have : 0 < (d - ((i : ℝ) + 1)) ^ M := hev.pow_pos (by linarith)
        have h3 : 0 < 1 / ((i : ℝ) + 1 + d) ^ M + 1 / (d - (i + 1)) ^ M := by positivity
        linarith
      · rw [show d - ((i : ℝ) + 1) = -((i : ℝ) + 1 - d) by ring, hodd.neg_pow, div_neg]
        rcases lt_or_gt_of_ne hd0 with h | h
        · have : 1 / ((i : ℝ) + 1 - d) ^ M ≤ 1 / ((i : ℝ) + 1 + d) ^ M :=
            one_div_le_one_div_of_le (pow_pos q1 M) (pow_le_pow_left₀ q1.le (by linarith) M)
          linarith
        · rw [abs_of_pos h]
          have b1 : 1 - 2 * M * d ≤ (((i : ℝ) + 1 - d) / ((i : ℝ) + 1 + d)) ^ M := by
            have b2 := one_add_mul_le_pow (show -2 ≤ -(2 * d) by linarith) M
            refine le_trans (by linarith) (b2.trans (pow_le_pow_left₀ (by linarith) ?_ M))
            rw [le_div_iff₀ q1]
            have := (i.cast_nonneg : (0 : ℝ) ≤ i)
            nlinarith
          have b3 : 1 / ((i : ℝ) + 1 - d) ^ M ≤ 2 ^ M := by
            rw [div_le_iff₀ (pow_pos q3 _), ← mul_pow]
            exact one_le_pow₀ (by linarith)
          have b4 : 1 / ((i : ℝ) + 1 + d) ^ M = (((i : ℝ) + 1 - d) / ((i : ℝ) + 1 + d)) ^ M * (1 / ((i : ℝ) + 1 - d) ^ M) := by
            rw [div_pow]; field_simp
          have b5 : 0 < 1 / ((i : ℝ) + 1 - d) ^ M := by positivity
          have b6 : 0 ≤ 2 * M * d := by positivity
          rw [b4]
          nlinarith [mul_le_mul_of_nonneg_right b1 b5.le, mul_le_mul_of_nonneg_left b3 b6]
    have h4 : -(n * (2 * M * |d| * 2 ^ M)) ≤ ∑ i ∈ range n, (1 / ((i : ℝ) + 1 + d) ^ M + 1 / (d - (i + 1)) ^ M) := by
      have := card_nsmul_le_sum (range n) _ _ fun i _ => hterm i
      rw [card_range, nsmul_eq_mul] at this; linarith
    rw [sum_add_distrib] at h4
    have hn2 : (0 : ℝ) < (n + 2) ^ M := by positivity
    have h5 : n * (2 * M * |d| * 2 ^ M) < 1 / ((n : ℝ) + 2) ^ M := by
      rw [lt_div_iff₀ hn2]
      rw [mul_pow] at hside
      calc _ = 2 * M * n * (2 ^ M * (n + 2) ^ M) * |d| := by ring
        _ < 1 := hside
    rw [hT]; linarith
  refine ⟨1 + d ^ M * T, hval, ?_, ?_, ?_⟩
  · rw [add_sub_cancel_left, abs_mul, abs_pow, mul_pow]
    calc |d| ^ M * |T| ≤ |d| ^ M * (2 ^ M * (n + 2 * M)) := by gcongr
      _ = _ := by ring
  · intro h0; exact mul_ne_zero hdM hTpos.ne' (by linarith)
  · rw [lt_add_iff_pos_right, mul_pos_iff_of_pos_right hTpos]
    rcases Nat.even_or_odd M with hev | hodd
    · exact ⟨fun _ => Or.inl (by rw [Nat.even_iff] at hev; omega), fun _ => hev.pow_pos hd0⟩
    · rw [hodd.pow_pos_iff]
      exact ⟨Or.inr, fun h => h.resolve_left (by rw [Nat.odd_iff] at hodd; omega)⟩

end Azurite.AzBigExpFloat
