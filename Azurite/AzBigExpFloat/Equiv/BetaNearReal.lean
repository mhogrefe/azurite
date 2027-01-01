/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Equiv.GammaNearReal
public import Azurite.Theory.Transcendental.PsiZero
public import Azurite.Texts.DLMF.Chapter5.Section6Reciprocal

@[expose] public section

/-!
# `B(a, b)` next to integers

The estimates behind the paths of `AzBigExpFloat/BetaNear.lean`.

* `gamma_shift`: `Γ(x + k) = Γ(x) · shiftProd x k` for an integer `k` (`shiftProd`: a product of `|k|`
  linear factors, or its reciprocal).
* `gamma_near_log`: `Γ(k + d) = c e^(dθ)`, with `c = (k − 1)!` or `(−1)ⁿ/(n! d)`, and `θ` between the values of `ψ`
  at `m ± h`, `m = k` or `n + 1`.
* `gamma_triple`: `Γ(1 + x)Γ(1 + y)/Γ(1 + x + y) = e^(−xyξ)`, `½ ≤ ξ ≤ 3`.
-/

namespace Azurite.AzBigExpFloat

open Finset
open Azurite.DLMF (psiR)
open scoped Nat Real

/-! ### Shifts by an integer -/

/-- `Γ(x + k)/Γ(x)`: `∏_{i<k} (x + i)` for `k ≥ 0`, `1/∏_{i<n} (x − n + i)` for `k = −n < 0`. -/
noncomputable def shiftProd (x : ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then ∏ i ∈ range k.toNat, (x + i) else (∏ i ∈ range (-k).toNat, (x + k + i))⁻¹

theorem gamma_add_nat_mul {x : ℝ} (n : ℕ) (hx : ∀ i : ℕ, i < n → x + i ≠ 0) :
    Real.Gamma (x + n) = Real.Gamma x * ∏ i ∈ range n, (x + i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ← mul_assoc, ← ih fun i hi => hx i (by omega), Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (hx n (by omega))]
    ring

theorem gamma_shift {x : ℝ} {k : ℤ} (hx : ∀ m : ℕ, x ≠ -m) (hk : ∀ m : ℕ, x + k ≠ -m) :
    Real.Gamma (x + k) = Real.Gamma x * shiftProd x k ∧ shiftProd x k ≠ 0 := by
  have hnz (y : ℝ) (hy : ∀ m : ℕ, y ≠ -m) (i : ℕ) : y + i ≠ 0 := fun h => hy i (by linarith)
  unfold shiftProd
  by_cases h0 : 0 ≤ k
  · rw [ite_eq_left h0]
    have hkn : (k : ℝ) = (k.toNat : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg h0).symm
    exact ⟨by rw [hkn]; exact gamma_add_nat_mul _ fun i _ => hnz x hx i, prod_ne_zero_iff.2 fun i _ => hnz x hx i⟩
  · rw [ite_eq_right h0]
    have hkn : x = x + k + ((-k).toNat : ℝ) := by
      have : (((-k).toNat : ℤ) : ℝ) = ((-k : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
      push_cast at this; rw [this]; ring
    have hP : ∏ i ∈ range (-k).toNat, (x + k + i) ≠ 0 := prod_ne_zero_iff.2 fun i _ => hnz _ hk i
    have h := gamma_add_nat_mul (x := x + k) (-k).toNat fun i _ => hnz _ hk i
    rw [← hkn] at h
    exact ⟨by rw [h]; field_simp, inv_ne_zero hP⟩

/-! ### `ψ` near `1` -/

/-- `ψ` has slope at most `3` near `1`. -/
theorem psiR_sub_le {u v : ℝ} (hu : 15 / 16 ≤ u) (huv : u ≤ v) : psiR v - psiR u ≤ 3 * (v - u) := by
  have hu0 : 0 < u := by linarith
  have h := DLMF.tendsto_psiR_sub hu0 (hu0.trans_le huv)
  refine le_of_tendsto' h fun N => ?_
  have key : ∀ N : ℕ, ∑ k ∈ range N, (v - u) / ((u + k) * (v + k)) ≤ (v - u) * (16 / 7 - 1 / ((N : ℝ) + 7 / 16)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]
      have hN : (0 : ℝ) ≤ N := N.cast_nonneg
      have h1 : (v - u) / ((u + N) * (v + N)) ≤ (v - u) * (1 / ((N : ℝ) + 7 / 16) - 1 / ((N : ℝ) + 23 / 16)) := by
        rw [div_eq_mul_one_div]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        have a0 : 0 < u + N := by linarith
        have a0' : 0 < v + N := by linarith
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (mul_pos a0 a0') (by positivity)]
        have a1 : (N : ℝ) + 15 / 16 ≤ u + N := by linarith
        have a2 : (N : ℝ) + 15 / 16 ≤ v + N := by linarith
        nlinarith [mul_le_mul a1 a2 (by positivity) (by linarith)]
      have e : (((N + 1 : ℕ) : ℝ) + 7 / 16) = (N : ℝ) + 23 / 16 := by push_cast; ring
      rw [e]; nlinarith
  refine (key N).trans ?_
  have : 0 < 1 / ((N : ℝ) + 7 / 16) := by positivity
  nlinarith

/-- `ψ(n + 1) = ψ(1) + ∑_{i<n} 1/(i + 1)`. -/
theorem psiR_nat_succ (n : ℕ) : psiR ((n : ℝ) + 1) = psiR 1 + ∑ i ∈ range n, 1 / ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc, ← ih, Nat.cast_succ]
    exact DLMF.psiR_add_one (pos_ne_neg_nat (by positivity))

/-- The difference quotients of `ψ` near `1` are close to `π²/6`. -/
theorem psiR_slope {u v s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 32) (hu : 1 - s ≤ u) (hv : v ≤ 1 + s) (huv : u < v) :
    |(psiR v - psiR u) / (v - u) - π ^ 2 / 6| ≤ 4 * s := by
  have hu0 : 0 < u := by linarith
  have hw : 0 < v - u := by linarith
  have h := (DLMF.tendsto_psiR_sub hu0 (hu0.trans huv)).div_const (v - u)
  have hb := DLMF.tendsto_basel
  have hterm (k : ℕ) : (v - u) / ((u + k) * (v + k)) / (v - u) = 1 / ((u + k) * (v + k)) := by
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have a : u + k ≠ 0 := by linarith
    have b : v + k ≠ 0 := by linarith
    field_simp
  have hπ : π ^ 2 / 6 ≤ 7 / 4 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hπ0 : 0 ≤ π ^ 2 / 6 := by positivity
  have lower : (1 - 2 * s) * (π ^ 2 / 6) ≤ (psiR v - psiR u) / (v - u) := by
    refine le_of_tendsto_of_tendsto' (hb.const_mul (1 - 2 * s)) h fun N => ?_
    rw [sum_div, mul_sum]
    refine sum_le_sum fun k _ => ?_
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    rw [hterm, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (mul_pos (by linarith) (by linarith)), one_mul]
    have h1 : (u + k) * (v + k) ≤ ((1 + s) * (k + 1)) * ((1 + s) * (k + 1)) :=
      mul_le_mul (by nlinarith) (by nlinarith) (by linarith) (by positivity)
    have h2 : (1 - 2 * s) * ((1 + s) * (1 + s)) ≤ 1 := by nlinarith [sq_nonneg s, mul_nonneg hs0 (sq_nonneg s)]
    have h3 : 0 ≤ ((k : ℝ) + 1) ^ 2 := by positivity
    calc (1 - 2 * s) * ((u + k) * (v + k)) ≤ (1 - 2 * s) * (((1 + s) * (k + 1)) * ((1 + s) * (k + 1))) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = (1 - 2 * s) * ((1 + s) * (1 + s)) * ((k : ℝ) + 1) ^ 2 := by ring
      _ ≤ 1 * ((k : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_right h2 h3
      _ = _ := one_mul _
  have upper : (psiR v - psiR u) / (v - u) ≤ (1 + 16 / 7 * s) * (π ^ 2 / 6) := by
    refine le_of_tendsto_of_tendsto' h (hb.const_mul (1 + 16 / 7 * s)) fun N => ?_
    rw [sum_div, mul_sum]
    refine sum_le_sum fun k _ => ?_
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    rw [hterm, ← mul_div_assoc, mul_one, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by positivity), one_mul]
    have h1 : ((1 - s) * (k + 1)) * ((1 - s) * (k + 1)) ≤ (u + k) * (v + k) :=
      mul_le_mul (by nlinarith) (by nlinarith) (mul_nonneg (by linarith) (by positivity)) (by linarith)
    have h2 : 1 ≤ (1 + 16 / 7 * s) * ((1 - s) * (1 - s)) := by nlinarith [sq_nonneg s, mul_nonneg hs0 (sq_nonneg s)]
    have h3 : 0 ≤ ((k : ℝ) + 1) ^ 2 := by positivity
    calc ((k : ℝ) + 1) ^ 2 = 1 * ((k : ℝ) + 1) ^ 2 := (one_mul _).symm
      _ ≤ (1 + 16 / 7 * s) * ((1 - s) * (1 - s)) * ((k : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_right h2 h3
      _ = (1 + 16 / 7 * s) * (((1 - s) * (k + 1)) * ((1 - s) * (k + 1))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by linarith)
  rw [abs_le]; constructor <;> nlinarith

/-- **`Γ(1 + x)Γ(1 + y)/Γ(1 + x + y) = e^(−xyξ)`** with `½ ≤ ξ ≤ 3`, and `ξ = π²/6` up to `4(|x| + |y|)`, for small `x`, `y`. -/
theorem gamma_triple {x y : ℝ} (hx : |x| ≤ 1 / 64) (hy : |y| ≤ 1 / 64) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    ∃ ξ : ℝ, Real.Gamma (1 + x) * Real.Gamma (1 + y) / Real.Gamma (1 + x + y) = Real.exp (-(x * y * ξ)) ∧ 1 / 2 ≤ ξ ∧ ξ ≤ 3 ∧
      |ξ - π ^ 2 / 6| ≤ 4 * (|x| + |y|) := by
  obtain ⟨x1, x2⟩ := abs_le.mp hx
  obtain ⟨y1, y2⟩ := abs_le.mp hy
  have hlog {t : ℝ} (ht : 0 < t) : HasDerivAt (fun t => Real.log (Real.Gamma t)) (psiR t) t := by
    have hG := (Real.Gamma_pos_of_pos ht).ne'
    have h := (DLMF.hasDerivAt_Gamma_real (DLMF.ofReal_not_mem_gammaPoles (pos_ne_neg_nat ht))).log hG
    rwa [mul_div_cancel_left₀ _ hG] at h
  -- `φ(t) = ln Γ(1 + x + t) − ln Γ(1 + t)`
  have hd : ∀ t ∈ Set.uIcc 0 y, HasDerivAt (fun t => Real.log (Real.Gamma (1 + x + t)) - Real.log (Real.Gamma (1 + t))) (psiR (1 + x + t) - psiR (1 + t)) t := by
    intro t ht
    have ht1 : |t| ≤ 1 / 64 := by
      have := Set.abs_sub_left_of_mem_uIcc ht
      simp only [sub_zero] at this; exact this.trans hy
    obtain ⟨t1, t2⟩ := abs_le.mp ht1
    have a := (hlog (show 0 < 1 + x + t by linarith)).comp t ((hasDerivAt_id t).const_add (1 + x))
    have b := (hlog (show 0 < 1 + t by linarith)).comp t ((hasDerivAt_id t).const_add 1)
    exact (a.sub b).congr_deriv (by simp only [mul_one])
  obtain ⟨τ, hτ, hτe⟩ : ∃ τ : ℝ, |τ| ≤ |y| ∧ (Real.log (Real.Gamma (1 + x + y)) - Real.log (Real.Gamma (1 + y))) -
      (Real.log (Real.Gamma (1 + x + 0)) - Real.log (Real.Gamma (1 + 0))) = (psiR (1 + x + τ) - psiR (1 + τ)) * y := by
    rcases lt_or_gt_of_ne hy0 with h | h
    · rw [Set.uIcc_of_ge h.le] at hd
      rw [abs_of_neg h]
      obtain ⟨τ, hτ, e⟩ := exists_hasDerivAt_eq_slope _ _ h (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => hd t (Set.Ioo_subset_Icc_self ht)
      refine ⟨τ, by rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2], ?_⟩
      rw [e]; field_simp; ring
    · rw [Set.uIcc_of_le h.le] at hd
      rw [abs_of_pos h]
      obtain ⟨τ, hτ, e⟩ := exists_hasDerivAt_eq_slope _ _ h (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => hd t (Set.Ioo_subset_Icc_self ht)
      refine ⟨τ, by rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2], ?_⟩
      rw [e]; field_simp; ring
  rw [add_zero, add_zero, Real.Gamma_one, Real.log_one, sub_zero] at hτe
  obtain ⟨τ1, τ2⟩ := abs_le.mp (hτ.trans hy)
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = psiR (1 + x + τ) - psiR (1 + τ) := ⟨_, rfl⟩
  have hsl {u v : ℝ} (hu : 15 / 16 ≤ u) (hv : v ≤ 17 / 16) (huv : u ≤ v) : 1 / 2 * (v - u) ≤ psiR v - psiR u := by
    refine le_trans ?_ (psiR_sub_ge_pos (by linarith) huv)
    rw [div_sub_div _ _ (by linarith) (by linarith), le_div_iff₀ (mul_pos (by linarith) (by linarith))]
    have : u * v ≤ 2 := by nlinarith
    nlinarith
  have hb : 1 / 2 ≤ Δ / x ∧ Δ / x ≤ 3 := by
    rcases lt_or_gt_of_ne hx0 with h | h
    · have a := hsl (u := 1 + x + τ) (v := 1 + τ) (by linarith) (by linarith) (by linarith)
      have b := psiR_sub_le (u := 1 + x + τ) (v := 1 + τ) (by linarith) (by linarith)
      rw [le_div_iff_of_neg h, div_le_iff_of_neg h]; constructor <;> linarith
    · have a := hsl (u := 1 + τ) (v := 1 + x + τ) (by linarith) (by linarith) (by linarith)
      have b := psiR_sub_le (u := 1 + τ) (v := 1 + x + τ) (by linarith) (by linarith)
      rw [le_div_iff₀ h, div_le_iff₀ h]; constructor <;> linarith
  have hsharp : |Δ / x - π ^ 2 / 6| ≤ 4 * (|x| + |y|) := by
    have ht := abs_le.mp hτ
    have hxa := abs_le.mp (le_refl |x|)
    have hs0 : 0 ≤ |x| + |y| := by positivity
    have hya := abs_nonneg y
    have hxn := abs_nonneg x
    rcases lt_or_gt_of_ne hx0 with h | h
    · have := psiR_slope (u := 1 + x + τ) (v := 1 + τ) hs0 (by linarith) (by linarith) (by linarith) (by linarith)
      rwa [show (psiR (1 + τ) - psiR (1 + x + τ)) / (1 + τ - (1 + x + τ)) = Δ / x by
        rw [hΔ, show 1 + τ - (1 + x + τ) = -x by ring, ← neg_sub, neg_div_neg_eq]] at this
    · have := psiR_slope (u := 1 + τ) (v := 1 + x + τ) hs0 (by linarith) (by linarith) (by linarith) (by linarith)
      rwa [show (psiR (1 + x + τ) - psiR (1 + τ)) / (1 + x + τ - (1 + τ)) = Δ / x by
        rw [hΔ, show 1 + x + τ - (1 + τ) = x by ring]] at this
  refine ⟨Δ / x, ?_, hb.1, hb.2, hsharp⟩
  have g1 := Real.Gamma_pos_of_pos (show 0 < 1 + x by linarith)
  have g2 := Real.Gamma_pos_of_pos (show 0 < 1 + y by linarith)
  have g3 := Real.Gamma_pos_of_pos (show 0 < 1 + x + y by linarith)
  have e : -(x * y * (Δ / x)) = Real.log (Real.Gamma (1 + x)) + Real.log (Real.Gamma (1 + y)) - Real.log (Real.Gamma (1 + x + y)) := by
    rw [show x * y * (Δ / x) = Δ * y by field_simp, hΔ]; linarith
  rw [e, Real.exp_sub, Real.exp_add, Real.exp_log g1, Real.exp_log g2, Real.exp_log g3]

/-! ### `Γ(k + d)` -/

/-- The factor of `Γ(d − n)` as an exponential. -/
theorem pole_factor_log {n : ℕ} {d : ℝ} (hd0 : d ≠ 0) (hd : |d| ≤ 1 / 16) :
    ∃ θ : ℝ, Real.Gamma (1 + d) / ∏ i ∈ range n, (1 - d / ((i : ℝ) + 1)) = Real.exp (d * θ) ∧ |θ - psiR ((n : ℝ) + 1)| ≤ (2 * n + 3) * |d| := by
  obtain ⟨d1, d2⟩ := abs_le.mp hd
  have hda := abs_pos.mpr hd0
  have hl := neg_abs_le d
  have hr := le_abs_self d
  obtain ⟨θ₀, e, t1, t2⟩ := gamma_quot_tiny_y (a := 1 - |d|) (b := 1 + |d|) (x := 1) (y := d) (l := psiR (1 - |d|)) (u := psiR (1 + |d|))
    (fun t ht => pos_ne_neg_nat (by linarith [ht.1])) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (fun t ht => ⟨DLMF.psiR_mono (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith [ht.1])) ht.1,
      DLMF.psiR_mono (Set.mem_Ioi.mpr (by linarith [ht.1])) (Set.mem_Ioi.mpr (by linarith)) ht.2⟩) hd0
  rw [Real.Gamma_one, div_one] at e
  have s1 := psiR_sub_le (u := 1 - |d|) (v := 1) (by linarith) (by linarith)
  have s2 := psiR_sub_le (u := 1) (v := 1 + |d|) (by norm_num) (by linarith)
  have hθ₀ : |θ₀ - psiR 1| ≤ 3 * |d| := by rw [abs_le]; constructor <;> linarith
  have hx (i : ℕ) : |d / ((i : ℝ) + 1)| ≤ |d| := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (i : ℝ) + 1)]
    exact div_le_self hda.le (by linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)])
  have hpos (i : ℕ) : 0 < 1 - d / ((i : ℝ) + 1) := by have := (abs_le.mp (hx i)).2; linarith
  have hlog (i : ℕ) : |-(Real.log (1 - d / ((i : ℝ) + 1)) / d) - 1 / ((i : ℝ) + 1)| ≤ 2 * |d| := by
    obtain ⟨z, hz⟩ : ∃ z, z = d / ((i : ℝ) + 1) := ⟨_, rfl⟩
    have hz1 := hx i
    have hp := hpos i
    rw [← hz] at hz1 hp ⊢
    have h1 : 1 / ((i : ℝ) + 1) = z / d := by rw [hz]; field_simp
    have h2 : |Real.log (1 - z) + z| ≤ 2 * z ^ 2 := by
      have a := Real.log_le_sub_one_of_pos hp
      have b := Real.one_sub_inv_le_log_of_pos hp
      have hz2 := (abs_le.mp (hz1.trans hd)).2
      have c : (1 - z)⁻¹ ≤ 1 + z + 2 * z ^ 2 := by
        rw [inv_le_iff_one_le_mul₀ hp]; nlinarith [sq_nonneg z]
      rw [abs_le]; constructor
      · linarith
      · linarith [sq_nonneg z]
    rw [h1, show -(Real.log (1 - z) / d) - z / d = -((Real.log (1 - z) + z) / d) by ring, abs_neg, abs_div, div_le_iff₀ hda]
    calc _ ≤ 2 * z ^ 2 := h2
      _ ≤ 2 * (|d| * |d|) := by rw [← sq_abs, pow_two]; gcongr
      _ = 2 * |d| * |d| := by ring
  refine ⟨θ₀ + ∑ i ∈ range n, -(Real.log (1 - d / ((i : ℝ) + 1)) / d), ?_, ?_⟩
  · rw [e, mul_add, Real.exp_add, mul_sum, Real.exp_sum, div_eq_mul_inv, ← prod_inv_distrib]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [show d * -(Real.log (1 - d / ((i : ℝ) + 1)) / d) = -Real.log (1 - d / ((i : ℝ) + 1)) by field_simp, Real.exp_neg, Real.exp_log (hpos i)]
  · rw [psiR_nat_succ, show θ₀ + ∑ i ∈ range n, -(Real.log (1 - d / ((i : ℝ) + 1)) / d) - (psiR 1 + ∑ i ∈ range n, 1 / ((i : ℝ) + 1)) =
      (θ₀ - psiR 1) + ∑ i ∈ range n, (-(Real.log (1 - d / ((i : ℝ) + 1)) / d) - 1 / ((i : ℝ) + 1)) by rw [sum_sub_distrib]; ring]
    refine (abs_add_le _ _).trans ?_
    have h3 : |∑ i ∈ range n, (-(Real.log (1 - d / ((i : ℝ) + 1)) / d) - 1 / ((i : ℝ) + 1))| ≤ n * (2 * |d|) :=
      (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => hlog i).trans_eq (by rw [card_range, nsmul_eq_mul]))
    linarith

/-- **`Γ(k + d) = c e^(dθ)`**, with `ψ(m − h) ≤ θ ≤ ψ(m + h)`. -/
theorem gamma_near_log (k : ℤ) {d h : ℝ} (hd0 : d ≠ 0) (hh : h ≤ 1 / 16) {m : ℕ} (hm : m = if 1 ≤ k then k.toNat else (1 - k).toNat)
    (hd : (2 * (m : ℝ) + 1) * (m * (m + 1)) * |d| ≤ h) :
    ∃ θ : ℝ, Real.Gamma (k + d) = (if 1 ≤ k then ((k - 1).toNat ! : ℝ) else (-1) ^ (-k).toNat / ((-k).toNat ! * d)) * Real.exp (d * θ) ∧
      psiR (m - h) ≤ θ ∧ θ ≤ psiR (m + h) := by
  have hda := abs_pos.mpr hd0
  have hm1 : 1 ≤ m := by rw [hm]; split_ifs <;> omega
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hq0 : 1 ≤ (m : ℝ) * (m + 1) := by nlinarith
  have hq : 1 ≤ (2 * (m : ℝ) + 1) * (m * (m + 1)) := by nlinarith
  have hdh : |d| ≤ h := by nlinarith
  have hh0 : 0 < h := hda.trans_le hdh
  have hl := neg_abs_le d
  have hr := le_abs_self d
  by_cases hk : 1 ≤ k
  · rw [ite_eq_left hk] at hm
    have hkm : (k : ℝ) = m := by rw [hm]; exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
    obtain ⟨θ, e, t1, t2⟩ := gamma_quot_tiny_y (a := (m : ℝ) - h) (b := m + h) (x := m) (y := d) (l := psiR (m - h)) (u := psiR (m + h))
      (fun t ht => pos_ne_neg_nat (by linarith [ht.1])) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (fun t ht => ⟨DLMF.psiR_mono (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith [ht.1])) ht.1,
        DLMF.psiR_mono (Set.mem_Ioi.mpr (by linarith [ht.1])) (Set.mem_Ioi.mpr (by linarith)) ht.2⟩) hd0
    have hG : Real.Gamma m = ((k - 1).toNat ! : ℝ) := by
      obtain ⟨j, hj⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      rw [show (k - 1).toNat = j by omega, hj]; push_cast; exact Real.Gamma_nat_eq_factorial j
    refine ⟨θ, ?_, t1, t2⟩
    rw [ite_eq_left hk, hkm, ← hG, ← e]
    have := (Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < m)).ne'
    field_simp
  · rw [ite_eq_right hk] at hm
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = (-k).toNat := ⟨_, rfl⟩
    have hmn : (m : ℝ) = n + 1 := by have : m = n + 1 := by omega
                                     rw [this]; push_cast; rfl
    have hkn : (k : ℝ) = -n := by
      have : (k : ℤ) = -(n : ℤ) := by omega
      rw [this]; push_cast; rfl
    obtain ⟨θ, e, hθ⟩ := pole_factor_log (n := n) hd0 (by linarith)
    have hg := gamma_sub_nat hd0 (by linarith : |d| < 1) n
    obtain ⟨b1, b2⟩ := abs_le.mp hθ
    rw [← hmn] at b1 b2
    have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have hη : (2 * (n : ℝ) + 3) * |d| * (m * (m + 1)) ≤ h := by rw [show 2 * (n : ℝ) + 3 = 2 * m + 1 by linarith]; linarith
    have c1 := psiR_sub_ge_pos (a := (m : ℝ) - h) (b := m) (by linarith) (by linarith)
    have c2 := psiR_sub_ge_pos (a := (m : ℝ)) (b := m + h) (by linarith) (by linarith)
    have g1 : (2 * (n : ℝ) + 3) * |d| ≤ 1 / (m - h) - 1 / m := by
      rw [div_sub_div _ _ (by linarith) (by linarith), le_div_iff₀ (mul_pos (by linarith) (by linarith))]
      have : (2 * (n : ℝ) + 3) * |d| * ((m - h) * m) ≤ (2 * (n : ℝ) + 3) * |d| * (m * (m + 1)) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      linarith
    have g2 : (2 * (n : ℝ) + 3) * |d| ≤ 1 / m - 1 / (m + h) := by
      rw [div_sub_div _ _ (by linarith) (by linarith), le_div_iff₀ (mul_pos (by linarith) (by linarith))]
      have : (2 * (n : ℝ) + 3) * |d| * (m * (m + h)) ≤ (2 * (n : ℝ) + 3) * |d| * (m * (m + 1)) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      linarith
    refine ⟨θ, ?_, by linarith, by linarith⟩
    rw [ite_eq_right hk, ← hn, hkn, show -(n : ℝ) + d = d - n by ring, hg, e]

end Azurite.AzBigExpFloat
