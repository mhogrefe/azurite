/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter6.Section6
public import Azurite.Texts.DLMF.Chapter5.Section5
public import Azurite.Texts.DLMF.Chapter10.Section47Rec

@[expose] public section

/-!
# DLMF §6.10(ii): expansions of `Si`, `Cin`, `Ei`, `Ein` in series of spherical Bessel functions

**6.10.4–6.10.8**. With `w = ½z`, differentiate the partial sums and use the recurrence relations:

* 6.10.4: `(w𝗃_n²)′ = w𝗃_n(𝗃_{n−1} − 𝗃_{n+1})` telescopes.
* 6.10.5: with `P_n = 𝗃_n𝗃_{n+1}` the derivative of `∑a_n𝗃_n²` is `∑2P_n(1 + 2(n + 1)(−1)ⁿ)` up to a small term. This must be
  `2w𝗃_0²`; it follows by differentiating again, as `(w²P_n)′ = w²(𝗃_n² − 𝗃_{n+1}²)` (`sum_sphP_deriv`).
* 6.10.6 is 6.10.4–6.10.5 at `z = ix`.
* 6.10.8 telescopes.
-/

open Complex Filter Topology
open scoped Real Nat

namespace Azurite.DLMF

/-! ### 6.10.4 -/

theorem two_mul_sincC (w : ℂ) : sincC (2 * w) = sphJ 0 w * Complex.cos w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [sincC, BZ.EinDeriv, sphJ]
  rw [sincC_of_ne (mul_ne_zero two_ne_zero hw), Complex.sin_two_mul, ← mul_sphJ_zero]
  field_simp

/-- `d/dw(2w𝗃_{n+1}²) = 2w𝗃_{n+1}(𝗃_n − 𝗃_{n+2})`. -/
theorem hasDerivAt_mul_sphJ_succ_mul_self (n : ℕ) (w : ℂ) :
    HasDerivAt (fun w => 2 * w * sphJ (n + 1) w ^ 2) (2 * w * sphJ (n + 1) w * (sphJ n w - sphJ (n + 2) w)) w := by
  have h := ((hasDerivAt_id w).const_mul (2 : ℂ)).mul ((hasDerivAt_sphJ_succ n w).pow 2)
  refine h.congr_deriv ?_
  have h3 : (2 * n + 3 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * n + 2))
  have hr := sphJ_rec n w
  simp only [Pi.pow_apply, id]
  refine mul_left_cancel₀ h3 ?_
  push_cast
  field_simp
  linear_combination (sphJ (n + 1) w) * hr

theorem hasDerivAt_mul_sphJ_zero_mul_self (w : ℂ) : HasDerivAt (fun w => 2 * w * sphJ 0 w ^ 2)
    (2 * (sphJ 0 w * Complex.cos w) - 2 * w * sphJ 0 w * sphJ 1 w) w := by
  have h := ((hasDerivAt_id w).const_mul (2 : ℂ)).mul ((hasDerivAt_sphJ_zero w).pow 2)
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply, id]
  push_cast
  linear_combination (-(2 * sphJ 0 w)) * mul_sphJ_one w

/-- **DLMF 6.10.4**: `Si(z) = z∑_{n=0}^∞ (𝗃_n(½z))²`. -/
theorem dlmf_6_10_4 (z : ℂ) : HasSum (fun n : ℕ => z * sphJ n (1 / 2 * z) ^ 2) (Si z) := by
  have hs := sphSmall_sphJ ‖1 / 2 * z‖
  have hc : ∀ f : ℂ → ℂ, Continuous f → SphGeom ‖1 / 2 * z‖ fun _ w => f w := fun f hf => sphGeom_const hf
  have h := hasSum_of_telescope (R := ‖1 / 2 * z‖) (F := fun w => Si (2 * w))
    (F' := fun w => 2 * (sphJ 0 w * Complex.cos w))
    (t := fun n w => 2 * w * sphJ n w ^ 2) (r := fun N w => -(2 * w) * (sphJ N w * sphJ (N + 1) w))
    (fun N => by simp [Si]) (fun N w => ?_) (fun w => ?_) ?_ ?_ (le_refl ‖1 / 2 * z‖)
  · rw [show 2 * (1 / 2 * z) = z by ring] at h; exact h
  · induction N with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton]
      exact (hasDerivAt_mul_sphJ_zero_mul_self w).congr_deriv (by ring)
    | succ N ih =>
      simp only [Finset.sum_range_succ _ (N + 1)]
      exact (ih.add (hasDerivAt_mul_sphJ_succ_mul_self N w)).congr_deriv (by ring)
  · have h1 := (hasDerivAt_SiF (2 * w)).comp w ((hasDerivAt_id w).const_mul (2 : ℂ))
    rw [← Si_eq_fun] at h1
    exact h1.congr_deriv (by rw [two_mul_sincC]; ring)
  · exact (hs.mul hs.shift).const_mul (f := fun w => -(2 * w)) (by fun_prop)
  · exact ((hs.mul hs).const_mul (f := fun w => 2 * w) (by fun_prop)).congr fun n w => by ring

/-! ### 6.10.7 -/

/-- `1 − (−1)ⁿ + ψ(n + 1) − ψ(1)`. -/
noncomputable def sphCinB (n : ℕ) : ℂ := 1 - (-1) ^ n + digamma (n + 1) - digamma 1

/-- **DLMF 6.10.7** (definition): `a_n = (2n + 1)(1 − (−1)ⁿ + ψ(n + 1) − ψ(1))`. -/
noncomputable def sphCinA (n : ℕ) : ℂ := (2 * n + 1) * (1 - (-1) ^ n + digamma (n + 1) - digamma 1)

theorem sphCinA_eq (n : ℕ) : sphCinA n = (2 * n + 1) * sphCinB n := rfl

theorem sphCinB_zero : sphCinB 0 = 0 := by simp [sphCinB]

theorem sphCinB_succ (n : ℕ) : (n + 1) * sphCinB (n + 1) = (n + 1) * sphCinB n + 1 + 2 * (n + 1) * (-1) ^ n := by
  have h1 : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  have h := dlmf_5_4_14 (n + 1)
  rw [Finset.sum_Icc_succ_top (by omega), ] at h
  have h' := dlmf_5_4_14 n
  rw [sphCinB, sphCinB, h, h', pow_succ]
  push_cast
  field_simp
  ring

theorem norm_sphCinB_le (n : ℕ) : ‖sphCinB n‖ ≤ 1 * 4 ^ n := by
  induction n with
  | zero => simp [sphCinB_zero]
  | succ n ih =>
    have h1 : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    have h : sphCinB (n + 1) = sphCinB n + 1 / (n + 1) + 2 * (-1) ^ n := by
      refine mul_left_cancel₀ h1 ?_
      rw [sphCinB_succ]; field_simp
    have h2 : ‖(1 : ℂ) / (n + 1)‖ ≤ 1 := by
      rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring, norm_div, norm_one, Complex.norm_natCast]
      exact div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos n) (by positivity)
    have h3 : ‖(2 : ℂ) * (-1) ^ n‖ = 2 := by simp
    have h4 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
    rw [h]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ih h2)) h3.le).trans ?_)
    rw [pow_succ]; linarith

/-! ### 6.10.5 -/

/-- `d/dw(w²𝗃_n𝗃_{n+1}) = w²(𝗃_n² − 𝗃_{n+1}²)`. -/
theorem hasDerivAt_sq_mul_sphP (n : ℕ) (w : ℂ) : HasDerivAt (fun w => w ^ 2 * (sphJ n w * sphJ (n + 1) w))
    (w ^ 2 * (sphJ n w ^ 2 - sphJ (n + 1) w ^ 2)) w := by
  obtain ⟨d, h1, h2, -⟩ := exists_hasDerivAt_sphJ n w
  obtain ⟨e, h3, -, h4⟩ := exists_hasDerivAt_sphJ (n + 1) w
  have h4 := h4 n rfl
  refine ((hasDerivAt_pow 2 w).mul (h1.mul h3)).congr_deriv ?_
  simp only [Pi.mul_apply]
  push_cast
  linear_combination (w * sphJ (n + 1) w) * h2 + (w * sphJ n w) * h4

/-- `∑_{n ≤ M}(1 + 2(n + 1)(−1)ⁿ)(𝗃_n² − 𝗃_{n+1}²) = 𝗃_0² + 2𝗃_0cos w + (small)`. -/
theorem sum_sphP_deriv (M : ℕ) (w : ℂ) :
    ∑ n ∈ Finset.range (M + 1), (1 + 2 * (n + 1) * (-1) ^ n) * (sphJ n w ^ 2 - sphJ (n + 1) w ^ 2) =
      sphJ 0 w ^ 2 + 2 * (sphJ 0 w * Complex.cos w) + (-sphJ (M + 1) w ^ 2 +
        2 * (-1) ^ M * (w * sphJ M w * sphJ (M + 1) w) - 2 * (M + 1) * (-1) ^ M * sphJ (M + 1) w ^ 2) := by
  induction M with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, pow_zero]
    linear_combination (-(2 * sphJ 0 w)) * mul_sphJ_one w
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, pow_succ, show M + 1 + 1 = M + 2 by ring]
    push_cast
    linear_combination (-(2 * (-1) ^ M * sphJ (M + 1) w)) * sphJ_rec M w

/-- `∑_{n ≤ M} 2(1 + 2(n + 1)(−1)ⁿ)𝗃_n𝗃_{n+1}`, which tends to `2w𝗃_0²`. -/
noncomputable def sphPSum (M : ℕ) (w : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (M + 1), 2 * (1 + 2 * (n + 1) * (-1) ^ n) * (sphJ n w * sphJ (n + 1) w)

theorem sphJ_succ_zero (n : ℕ) : sphJ (n + 1) 0 = 0 := by simp [sphJ]

/-- `|2(n + 1)| ≤ 2·2ⁿ`. -/
theorem norm_two_mul_succ_le (n : ℕ) : ‖(2 * (n + 1) : ℂ)‖ ≤ 2 * 2 ^ n := by
  have h : 2 * (n + 1) ≤ 2 * 2 ^ n := by have := Nat.lt_two_pow_self (n := n); omega
  rw [show (2 * (n + 1) : ℂ) = ((2 * (n + 1) : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
  exact_mod_cast h

theorem sphGeom_sign (R : ℝ) : SphGeom R fun n _ => (-1 : ℂ) ^ n :=
  sphGeom_coef (C := 1) (K := 1) zero_le_one zero_le_one (by simp)

theorem sphSmall_sphPSum_sub (R : ℝ) : SphSmall R fun M w => sphPSum M w - 2 * w * sphJ 0 w ^ 2 := by
  have hs := sphSmall_sphJ R
  have h2 : SphGeom R fun n _ => (2 * (n + 1) : ℂ) := sphGeom_coef (by norm_num) (by norm_num) norm_two_mul_succ_le
  have hr : SphSmall R fun M w => -sphJ (M + 1) w ^ 2 + 2 * (-1) ^ M * (w * sphJ M w * sphJ (M + 1) w) -
      2 * (M + 1) * (-1) ^ M * sphJ (M + 1) w ^ 2 := by
    have a1 := (hs.shift.mul hs.shift).const_mul (f := fun _ => (-1 : ℂ)) continuous_const
    have a2 := ((sphGeom_sign R).mul_small (hs.mul hs.shift)).const_mul (f := fun w => 2 * w) (by fun_prop)
    have a3 := (h2.mul (sphGeom_sign R)).mul_small a1
    exact ((a1.add a2).add a3).congr fun n w => by ring
  obtain ⟨C, K, hC, hK, h⟩ := hr
  refine ⟨2 * C * |R|, K, by positivity, hK, fun M w hw => ?_⟩
  set ε := C * (K ^ M / M !) with hε
  have hε0 : 0 ≤ ε := by positivity
  rcases eq_or_ne w 0 with rfl | hw0
  · simp only [sphPSum, sphJ_succ_zero, mul_zero, Finset.sum_const_zero, zero_mul, sub_zero, norm_zero]
    positivity
  have hL : ∀ v : ℂ, HasDerivAt (fun v => v ^ 2 * (2 * v * sphJ 0 v ^ 2))
      (2 * v ^ 2 * (sphJ 0 v ^ 2 + 2 * (sphJ 0 v * Complex.cos v))) v := fun v => by
    refine ((hasDerivAt_pow 2 v).mul (hasDerivAt_mul_sphJ_zero_mul_self v)).congr_deriv ?_
    push_cast
    linear_combination (-(2 * v ^ 2 * sphJ 0 v)) * mul_sphJ_one v
  have hH : ∀ v : ℂ, HasDerivAt (fun v => v ^ 2 * sphPSum M v)
      (2 * v ^ 2 * ∑ n ∈ Finset.range (M + 1), (1 + 2 * (n + 1) * (-1) ^ n) * (sphJ n v ^ 2 - sphJ (n + 1) v ^ 2)) v :=
    fun v => by
    have h1 : HasDerivAt (fun v => ∑ n ∈ Finset.range (M + 1), 2 * (1 + 2 * (n + 1) * (-1) ^ n) *
        (v ^ 2 * (sphJ n v * sphJ (n + 1) v))) (∑ n ∈ Finset.range (M + 1), 2 * (1 + 2 * (n + 1) * (-1) ^ n) *
        (v ^ 2 * (sphJ n v ^ 2 - sphJ (n + 1) v ^ 2))) v :=
      HasDerivAt.fun_sum fun n _ => (hasDerivAt_sq_mul_sphP n v).const_mul _
    have e : (fun v => v ^ 2 * sphPSum M v) = fun v => ∑ n ∈ Finset.range (M + 1),
        2 * (1 + 2 * (n + 1) * (-1) ^ n) * (v ^ 2 * (sphJ n v * sphJ (n + 1) v)) := funext fun v => by
      rw [sphPSum, Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
    rw [e]
    refine h1.congr_deriv ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
  have hm := (convex_closedBall (0 : ℂ) ‖w‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun v => v ^ 2 * sphPSum M v - v ^ 2 * (2 * v * sphJ 0 v ^ 2)) (C := 2 * ‖w‖ ^ 2 * ε)
    (fun v _ => ((hH v).sub (hL v)).hasDerivWithinAt)
    (fun v hv => by
      have hv' : ‖v‖ ≤ ‖w‖ := by simpa using hv
      rw [sum_sphP_deriv, ← mul_sub, add_sub_cancel_left, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
      have := h M v (hv'.trans hw)
      gcongr) (Metric.mem_closedBall_self (norm_nonneg w)) (by simp : w ∈ Metric.closedBall (0 : ℂ) ‖w‖)
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  simp only [← mul_sub, norm_mul, norm_pow, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul] at hm
  have hm' : ‖w‖ ^ 2 * ‖sphPSum M w - 2 * w * sphJ 0 w ^ 2‖ ≤ ‖w‖ ^ 2 * (2 * ε * ‖w‖) := by linarith
  refine (le_of_mul_le_mul_left hm' (by positivity)).trans ?_
  calc 2 * ε * ‖w‖ ≤ 2 * ε * |R| := by gcongr; exact hw.trans (le_abs_self R)
    _ = _ := by rw [hε]; ring

theorem two_mul_cinC (w : ℂ) : cinC (2 * w) = w * sphJ 0 w ^ 2 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [cinC]
  rw [cinC_of_ne (mul_ne_zero two_ne_zero hw), Complex.cos_two_mul, div_eq_iff (mul_ne_zero two_ne_zero hw)]
  have h1 := mul_sphJ_zero w
  have h2 := Complex.sin_sq_add_cos_sq w
  linear_combination (-2) * h2 - 2 * (w * sphJ 0 w + Complex.sin w) * h1

/-- `d/dw(a_{n+1}𝗃_{n+1}²) = 2b_{n+1}((n + 1)𝗃_n𝗃_{n+1} − (n + 2)𝗃_{n+1}𝗃_{n+2})`. -/
theorem hasDerivAt_sphCinA_mul (n : ℕ) (w : ℂ) : HasDerivAt (fun w => sphCinA (n + 1) * sphJ (n + 1) w ^ 2)
    (2 * sphCinB (n + 1) * ((n + 1) * (sphJ n w * sphJ (n + 1) w) - (n + 2) * (sphJ (n + 1) w * sphJ (n + 2) w))) w := by
  have h := ((hasDerivAt_sphJ_succ n w).pow 2).const_mul (sphCinA (n + 1))
  refine h.congr_deriv ?_
  have h3 : (2 * n + 3 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * n + 2))
  rw [sphCinA_eq, show (2 * ((n + 1 : ℕ) : ℂ) + 1) = 2 * n + 3 by push_cast; ring]
  push_cast
  field_simp

/-- **DLMF 6.10.5**: `Cin(z) = ∑_{n=1}^∞ a_n(𝗃_n(½z))²`. -/
theorem dlmf_6_10_5 (z : ℂ) : HasSum (fun n : ℕ => sphCinA (n + 1) * sphJ (n + 1) (1 / 2 * z) ^ 2) (Cin z) := by
  set R := ‖1 / 2 * z‖
  have hs := sphSmall_sphJ R
  have hB : SphGeom R fun n _ => sphCinB (n + 1) :=
    (sphGeom_coef (R := R) (C := 1) (K := 4) (by norm_num) (by norm_num) norm_sphCinB_le).elim fun C h =>
      h.elim fun K h => ⟨C * K, K, mul_nonneg h.1 h.2.1, h.2.1, fun n w hw =>
        (h.2.2 (n + 1) w hw).trans_eq (by rw [pow_succ]; ring)⟩
  have h2 : SphGeom R fun n _ => (2 * ((n + 1 : ℕ) + 1) : ℂ) :=
    sphGeom_coef (C := 4) (K := 2) (by norm_num) (by norm_num) fun n =>
      (norm_two_mul_succ_le (n + 1)).trans_eq (by rw [pow_succ]; ring)
  have h := hasSum_of_telescope (R := R) (F := fun w => Cin (2 * w)) (F' := fun w => 2 * w * sphJ 0 w ^ 2)
    (t := fun n w => sphCinA (n + 1) * sphJ (n + 1) w ^ 2)
    (r := fun N w => (sphPSum N w - 2 * w * sphJ 0 w ^ 2) +
      -1 * (2 * ((N + 1 : ℕ) + 1) * sphCinB (N + 1) * (sphJ (N + 1) w * sphJ (N + 2) w)))
    (fun N => by simp [Cin, sphJ_succ_zero]) (fun N w => ?_) (fun w => ?_) ?_ ?_ (le_refl ‖1 / 2 * z‖)
  · rw [show 2 * (1 / 2 * z) = z by ring] at h; exact h
  · induction N with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, sphPSum]
      refine (hasDerivAt_sphCinA_mul 0 w).congr_deriv ?_
      have hb := sphCinB_succ 0
      rw [sphCinB_zero] at hb
      push_cast at hb ⊢
      simp only [zero_add, pow_zero] at hb ⊢
      linear_combination (2 * (sphJ 0 w * sphJ 1 w)) * hb
    | succ N ih =>
      simp only [Finset.sum_range_succ _ (N + 1)]
      refine (ih.add (hasDerivAt_sphCinA_mul (N + 1) w)).congr_deriv ?_
      have hb := sphCinB_succ (N + 1)
      have e : sphPSum (N + 1) w = sphPSum N w +
          2 * (1 + 2 * ((N + 1 : ℕ) + 1) * (-1) ^ (N + 1)) * (sphJ (N + 1) w * sphJ (N + 2) w) := by
        rw [sphPSum, Finset.sum_range_succ, ← sphPSum]
      rw [e]
      push_cast at hb ⊢
      linear_combination (2 * (sphJ (N + 1) w * sphJ (N + 2) w)) * hb
  · have h1 := (hasDerivAt_CinF (2 * w)).comp w ((hasDerivAt_id w).const_mul (2 : ℂ))
    rw [← Cin_eq_fun] at h1
    exact h1.congr_deriv (by rw [two_mul_cinC]; ring)
  · exact (sphSmall_sphPSum_sub R).add (((h2.mul hB).mul_small (hs.shift.mul hs.shift.shift)).const_mul
      (f := fun _ => (-1 : ℂ)) continuous_const)
  · have h3 : SphGeom R fun n _ => (2 * (n + 1) : ℂ) + 1 :=
      sphGeom_coef (C := 3) (K := 2) (by norm_num) (by norm_num) fun n => by
        refine (norm_add_le _ _).trans ((add_le_add (norm_two_mul_succ_le n) norm_one.le).trans ?_)
        have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
        linarith
    exact ((h3.mul hB).mul_small (hs.shift.mul hs.shift)).congr fun n w => by
      rw [sphCinA_eq]; push_cast; ring

/-! ### 6.10.6 -/

theorem sphCinA_zero : sphCinA 0 = 0 := by rw [sphCinA_eq, sphCinB_zero, mul_zero]

/-- `−Ein(−z) = ∑_{n=0}^∞ (−1)ⁿ(z − a_n)(𝗂⁽¹⁾_n(½z))²`, every `z`. -/
theorem hasSum_neg_ein_neg (z : ℂ) :
    HasSum (fun n : ℕ => (-1) ^ n * (z - sphCinA n) * sphI1 n (1 / 2 * z) ^ 2) (-ein (-z)) := by
  have hII : I * (I * z) = -z := by linear_combination z * I_sq
  have h1 := (dlmf_6_10_4 (I * z)).mul_left (-I)
  have h2 : HasSum (fun n : ℕ => sphCinA n * sphJ n (1 / 2 * (I * z)) ^ 2) (Cin (I * z)) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [sphCinA_zero] using dlmf_6_10_5 (I * z)
  have e : -I * Si (I * z) - Cin (I * z) = -ein (-z) := by
    have hII' : -I * (I * z) = z := by linear_combination -hII
    rw [Si_eq, Cin_eq, SiF, CinF, hII, hII']
    field_simp; ring
  rw [← e]
  refine (h1.sub h2).congr_fun fun n => ?_
  have hI : (I : ℂ) ^ n ≠ 0 := pow_ne_zero _ I_ne_zero
  have hs : sphI1 n (1 / 2 * z) ^ 2 = (-1) ^ n * sphJ n (1 / 2 * (I * z)) ^ 2 := by
    rw [sphI1_eq_sphJ, mul_pow, ← inv_pow, ← pow_mul, mul_comm n 2, pow_mul, inv_I, neg_sq, I_sq,
      show I * (1 / 2 * z) = 1 / 2 * (I * z) by ring]
  rw [hs]
  have h3 := neg_one_pow_sq n
  linear_combination ((z - sphCinA n) * sphJ n (1 / 2 * (I * z)) ^ 2) * h3 +
    (z * sphJ n (1 / 2 * (I * z)) ^ 2) * I_sq

/-- **DLMF 6.10.6**: `Ei(x) = γ + ln|x| + ∑_{n=0}^∞ (−1)ⁿ(x − a_n)(𝗂⁽¹⁾_n(½x))²`, real `x ≠ 0`. -/
theorem dlmf_6_10_6 {x : ℝ} (hx : x ≠ 0) :
    HasSum (fun n : ℕ => (-1) ^ n * (x - sphCinA n) * sphI1 n (1 / 2 * (x : ℂ)) ^ 2)
      ((Ei x : ℂ) - ((Real.eulerMascheroniConstant + Real.log |x| : ℝ) : ℂ)) := by
  have h := hasSum_neg_ein_neg x
  have e : (Ei x : ℂ) - ((Real.eulerMascheroniConstant + Real.log |x| : ℝ) : ℂ) = -ein (-(x : ℂ)) := by
    rcases lt_or_gt_of_ne hx with h0 | h0
    · have h1 := (dlmf_6_2_7 (x := -x) (by linarith)).2
      rw [neg_neg] at h1
      rw [h1, abs_of_neg h0]; push_cast; ring
    · rw [(dlmf_6_2_7 h0).1, abs_of_pos h0]; push_cast; ring
  rwa [e]

/-! ### 6.10.8 -/

/-- `EinDeriv(2w) = e^{−w}𝗂⁽¹⁾_0(w)`. -/
theorem EinDeriv_two_mul (w : ℂ) : BZ.EinDeriv (2 * w) = cexp (-w) * sphI1 0 w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [BZ.EinDeriv, sphI1]
  rw [EinDeriv_of_ne (mul_ne_zero two_ne_zero hw), div_eq_iff (mul_ne_zero two_ne_zero hw)]
  have h := mul_sphI1_zero w
  have h1 : cexp (-w) * cexp w = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have h2 : cexp (-w) * cexp (-w) = cexp (-(2 * w)) := by rw [← Complex.exp_add]; congr 1; ring
  rw [Complex.sinh] at h
  linear_combination -h1 + h2 - 2 * cexp (-w) * h

/-- `d/dw(2we^{−w}c_{n+1}𝗂⁽¹⁾_{n+1})`, `c_n = (2n + 1)/(n(n + 1)) = 1/n + 1/(n + 1)`. -/
theorem hasDerivAt_sphEin_term (n : ℕ) (w : ℂ) :
    HasDerivAt (fun w => 2 * w * cexp (-w) * ((2 * (n + 1 : ℕ) + 1) / ((n + 1 : ℕ) * ((n + 1 : ℕ) + 1)) * sphI1 (n + 1) w))
      (2 * w * cexp (-w) * ((sphI1 n w - sphI1 (n + 1) w) / (n + 1) + (sphI1 (n + 2) w - sphI1 (n + 1) w) / (n + 2))) w := by
  have h := (((hasDerivAt_id w).const_mul (2 : ℂ)).mul (hasDerivAt_neg w).cexp).mul
    ((hasDerivAt_sphI1_succ n w).const_mul ((2 * (n + 1 : ℕ) + 1) / ((n + 1 : ℕ) * ((n + 1 : ℕ) + 1)) : ℂ))
  refine h.congr_deriv ?_
  have h1 : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  have h2 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 1))
  have h3 : (2 * n + 3 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * n + 2))
  have hr := sphI1_rec n w
  have e1 : (2 * ((n + 1 : ℕ) : ℂ) + 1) = 2 * n + 3 := by push_cast; ring
  have e2 : (((n + 1 : ℕ) : ℂ) + 1) = n + 2 := by push_cast; ring
  simp only [Pi.mul_apply, id]
  rw [e1, e2]
  push_cast
  field_simp
  linear_combination hr

/-- **DLMF 6.10.8**: `Ein(z) = ze^{−z/2}(𝗂⁽¹⁾_0(½z) + ∑_{n=1}^∞ (2n + 1)/(n(n + 1)) 𝗂⁽¹⁾_n(½z))`. -/
theorem dlmf_6_10_8 (z : ℂ) :
    Summable (fun n : ℕ => (2 * (n + 1 : ℕ) + 1) / ((n + 1 : ℕ) * ((n + 1 : ℕ) + 1)) * sphI1 (n + 1) (1 / 2 * z)) ∧
    ein z = z * cexp (-z / 2) * (sphI1 0 (1 / 2 * z) +
      ∑' n : ℕ, (2 * (n + 1 : ℕ) + 1) / ((n + 1 : ℕ) * ((n + 1 : ℕ) + 1)) * sphI1 (n + 1) (1 / 2 * z)) := by
  set R := ‖1 / 2 * z‖
  have hs := sphSmall_sphI1 R
  have hinv : ∀ m : ℕ, ‖((m + 1 : ℂ))⁻¹‖ ≤ 1 := fun m => by
    rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; ring, norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos m)
  have hi : SphGeom R fun N _ => ((N : ℂ) + 2)⁻¹ :=
    sphGeom_coef (C := 1) (K := 1) zero_le_one zero_le_one fun N => by
      have := hinv (N + 1)
      rw [one_pow, mul_one]
      rwa [show ((N + 1 : ℕ) : ℂ) + 1 = N + 2 by push_cast; ring] at this
  have hc : SphGeom R fun n _ => ((2 * (n + 1 : ℕ) + 1) / ((n + 1 : ℕ) * ((n + 1 : ℕ) + 1)) : ℂ) :=
    sphGeom_coef (C := 2) (K := 1) (by norm_num) zero_le_one fun n => by
      have h1 : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
      have h2 : (n : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 1))
      have e : ((2 * (n + 1 : ℕ) + 1) / ((n + 1 : ℕ) * ((n + 1 : ℕ) + 1)) : ℂ) =
          ((n : ℂ) + 1)⁻¹ + (((n + 1 : ℕ) : ℂ) + 1)⁻¹ := by push_cast; field_simp; ring
      rw [e, one_pow]
      exact (norm_add_le _ _).trans ((add_le_add (hinv n) (hinv (n + 1))).trans (by norm_num))
  have hS := (hc.mul_small hs.shift).summable (le_refl ‖1 / 2 * z‖)
  refine ⟨hS, ?_⟩
  have h := hasSum_of_telescope (R := R) (F := fun w => ein (2 * w) - 2 * w * cexp (-w) * sphI1 0 w)
    (F' := fun w => 2 * w * cexp (-w) * (sphI1 0 w - sphI1 1 w))
    (t := fun n w => 2 * w * cexp (-w) * ((2 * (n + 1 : ℕ) + 1) / ((n + 1 : ℕ) * ((n + 1 : ℕ) + 1)) * sphI1 (n + 1) w))
    (r := fun N w => 2 * w * cexp (-w) * (((N : ℂ) + 2)⁻¹ * (sphI1 (N + 2) w + -1 * sphI1 (N + 1) w)))
    (fun N => by simp [ein]) (fun N w => ?_) (fun w => ?_) ?_ ?_ (le_refl ‖1 / 2 * z‖)
  · have h1 := h.unique (hS.hasSum.mul_left (2 * (1 / 2 * z) * cexp (-(1 / 2 * z))))
    beta_reduce at h1
    rw [show 2 * (1 / 2 * z) = z by ring, show -(1 / 2 * z) = -z / 2 by ring] at h1
    linear_combination h1
  · induction N with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton]
      refine (hasDerivAt_sphEin_term 0 w).congr_deriv ?_
      push_cast; ring
    | succ N ih =>
      simp only [Finset.sum_range_succ _ (N + 1)]
      refine (ih.add (hasDerivAt_sphEin_term (N + 1) w)).congr_deriv ?_
      rw [show ((N + 1 : ℕ) : ℂ) + 1 = N + 2 by push_cast; ring]
      push_cast; ring
  · have h1 := (hasDerivAt_ein (2 * w)).comp w ((hasDerivAt_id w).const_mul (2 : ℂ))
    have h2 := (((hasDerivAt_id w).const_mul (2 : ℂ)).mul (hasDerivAt_neg w).cexp).mul (hasDerivAt_sphI1_zero w)
    refine (h1.sub h2).congr_deriv ?_
    rw [EinDeriv_two_mul]
    simp only [Pi.mul_apply, id]
    ring
  · exact (hi.mul_small (hs.shift.shift.add (hs.shift.const_mul (f := fun _ => (-1 : ℂ)) continuous_const))).const_mul
      (f := fun w => 2 * w * cexp (-w)) (by fun_prop)
  · exact (hc.mul_small hs.shift).const_mul (f := fun w => 2 * w * cexp (-w)) (by fun_prop)

end Azurite.DLMF
