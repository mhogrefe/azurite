/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Hyp
public import Azurite.Texts.DLMF.Chapter4.Section13Converge

@[expose] public section

/-!
# Gegenbauer polynomials, for DLMF §10.23(ii)

`gegC λ n` is `C^{(λ)}_n` from the explicit form 18.5.10. `gegC_cos` is 18.5.11,
`C^{(λ)}_n(cos α) = ∑_l (λ)_l(λ)_{n−l}/(l!(n−l)!)·e^{i(n−2l)α}`: both sides have the derivative
`−2λ sin α·(order λ+1, degree n−1)`, and they agree at `α = ½π`. It gives the sharp geometric bound
`exists_gegC_bound`.
-/

open Complex Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Sequences of ratio tending to `1` -/

theorem exists_geom_slack {f q : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hq : Tendsto q atTop (𝓝 1))
    (h : ∀ n, f (n + 1) ≤ q n * f n) {κ : ℝ} (hκ : 1 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, f n ≤ C * κ ^ n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hq.eventually (gt_mem_nhds hκ))
  have hκ0 : 0 < κ := by linarith
  have h1 : ∀ n, f (N + n) ≤ f N * κ ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      calc f (N + (n + 1)) ≤ q (N + n) * f (N + n) := h (N + n)
        _ ≤ κ * (f N * κ ^ n) := by
            refine mul_le_mul (hN _ (Nat.le_add_right _ _)).le ih (hf _) hκ0.le
        _ = _ := by rw [pow_succ]; ring
  set C := ∑ i ∈ Finset.range (N + 1), f i with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ => hf i
  have hle : ∀ i ≤ N, f i ≤ C := fun i hi =>
    Finset.single_le_sum (fun i _ => hf i) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  refine ⟨C, hC0, fun n => ?_⟩
  rcases le_total n N with hn | hn
  · exact (hle n hn).trans (le_mul_of_one_le_right hC0 (one_le_pow₀ hκ.le))
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    calc _ ≤ f N * κ ^ m := h1 m
      _ ≤ C * κ ^ (N + m) := by
          refine mul_le_mul (hle N le_rfl) (pow_le_pow_right₀ hκ.le (Nat.le_add_left _ _))
            (by positivity) hC0

theorem tendsto_norm_add_div (a : ℂ) : Tendsto (fun n : ℕ => ‖a + n‖ / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => (a + n) / ((n : ℂ) + 1)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun n : ℕ => (a - 1) / ((n : ℂ) + 1) + 1) atTop (𝓝 (0 + 1)) := by
      refine Tendsto.add_const 1 ?_
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h3 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ‖a - 1‖
      rw [mul_zero] at h3
      refine h3.congr fun n => ?_
      rw [norm_div, show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, norm_real,
        Real.norm_of_nonneg (by positivity)]; ring
    rw [zero_add] at h2
    refine h2.congr fun n => ?_
    have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp; ring
  have h4 := h1.norm
  rw [norm_one] at h4
  refine h4.congr fun n => ?_
  rw [norm_div, show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, norm_real,
    Real.norm_of_nonneg (by positivity)]

theorem exists_succ_le_geom {κ : ℝ} (hκ : 1 < κ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (n : ℝ) + 1 ≤ C * κ ^ n := by
  refine exists_geom_slack (q := fun n : ℕ => ‖(2 : ℂ) + n‖ / ((n : ℝ) + 1)) (fun n => by positivity)
    (tendsto_norm_add_div 2) (fun n => ?_) hκ
  have h1 : ‖(2 : ℂ) + n‖ = (n : ℝ) + 2 := by
    rw [show (2 : ℂ) + n = (((n : ℝ) + 2 : ℝ) : ℂ) by push_cast; ring, norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [h1, div_mul_cancel₀ _ (by positivity)]; push_cast; linarith

/-- `(λ)_l/l!`. -/
noncomputable def gegA (lam : ℂ) (l : ℕ) : ℂ := riseProd lam l / (l ! : ℂ)

theorem gegA_zero (lam : ℂ) : gegA lam 0 = 1 := by simp [gegA, riseProd]

theorem gegA_succ (lam : ℂ) (l : ℕ) : ((l : ℂ) + 1) * gegA lam (l + 1) = lam * gegA (lam + 1) l := by
  have h1 : ((l : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
  have h2 : (l ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
  rw [gegA, gegA, riseProd_succ_left, Nat.factorial_succ]; push_cast; field_simp

theorem gegA_succ' (lam : ℂ) (l : ℕ) :
    gegA (lam + 1) (l + 1) = gegA lam (l + 1) + gegA (lam + 1) l := by
  have h1 : ((l : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
  have h2 : (l ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
  rw [gegA, gegA, gegA, riseProd_succ_left lam, riseProd_succ, Nat.factorial_succ]
  push_cast; field_simp; ring

theorem exists_gegA_bound (lam : ℂ) {κ : ℝ} (hκ : 1 < κ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ l, ‖gegA lam l‖ ≤ C * κ ^ l := by
  refine exists_geom_slack (fun _ => norm_nonneg _) (tendsto_norm_add_div lam) (fun n => ?_) hκ
  have h2 : (0 : ℝ) < n ! := by positivity
  rw [gegA, gegA, riseProd_succ, Nat.factorial_succ, norm_div, norm_div, norm_mul, Complex.norm_natCast,
    Complex.norm_natCast]
  push_cast
  apply le_of_eq; field_simp

/-! ### The polynomials -/

/-- **DLMF 18.5.10** (definition): the Gegenbauer polynomial
`C^{(λ)}_n(x) = ∑_{l=0}^{⌊n/2⌋} (−1)^l(λ)_{n−l}/(l!(n−2l)!)·(2x)^{n−2l}`. -/
noncomputable def gegC (lam : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  ∑ l ∈ Finset.range (n / 2 + 1),
    (-1) ^ l * riseProd lam (n - l) / ((l ! : ℂ) * ((n - 2 * l)! : ℂ)) * (2 * x) ^ (n - 2 * l)

theorem gegC_zero (lam x : ℂ) : gegC lam 0 x = 1 := by simp [gegC, riseProd]

theorem hasDerivAt_gegC (lam : ℂ) (n : ℕ) (x : ℂ) :
    HasDerivAt (gegC lam (n + 1)) (2 * lam * gegC (lam + 1) n x) x := by
  have h1 : HasDerivAt (gegC lam (n + 1)) (∑ l ∈ Finset.range ((n + 1) / 2 + 1),
      (-1) ^ l * riseProd lam (n + 1 - l) / ((l ! : ℂ) * ((n + 1 - 2 * l)! : ℂ)) *
        (((n + 1 - 2 * l : ℕ) : ℂ) * (2 * x) ^ (n + 1 - 2 * l - 1) * 2)) x := by
    unfold gegC
    refine HasDerivAt.fun_sum fun l _ => HasDerivAt.const_mul _ ?_
    have h2 : HasDerivAt (fun x : ℂ => 2 * x) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
    exact h2.pow (n + 1 - 2 * l)
  refine h1.congr_deriv ?_
  have hsub : Finset.range (n / 2 + 1) ⊆ Finset.range ((n + 1) / 2 + 1) :=
    Finset.range_subset_range.2 (by omega)
  refine (Finset.sum_subset hsub fun l hl hl' => ?_).symm.trans ?_
  · rw [Finset.mem_range] at hl hl'
    rw [show n + 1 - 2 * l = 0 by omega]; simp
  rw [gegC, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hln : 2 * l ≤ n := by rw [Finset.mem_range] at hl; omega
  rw [show n + 1 - 2 * l = (n - 2 * l) + 1 by omega, show n + 1 - l = (n - l) + 1 by omega,
    Nat.add_sub_cancel, riseProd_succ_left, Nat.factorial_succ]
  have h3 : (((n - 2 * l : ℕ) : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n - 2 * l)
  have h4 : ((n - 2 * l)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - 2 * l)
  have h5 : (l ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  push_cast; field_simp

theorem gegC_at_zero (lam : ℂ) (m : ℕ) :
    gegC lam (2 * m) 0 = (-1) ^ m * gegA lam m ∧ gegC lam (2 * m + 1) 0 = 0 := by
  constructor
  · rw [gegC, show 2 * m / 2 = m by omega, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
    · rw [show 2 * m - m = m by omega, Nat.sub_self, gegA]; simp; ring
    · intro l hl
      rw [Finset.mem_range] at hl
      rw [mul_zero, zero_pow (by omega), mul_zero]
  · rw [gegC]
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [Finset.mem_range] at hl
    rw [mul_zero, zero_pow (by omega), mul_zero]

/-! ### DLMF 18.5.11 -/

/-- `∑_{i+j=n} (λ)_i(λ)_j/(i!j!)·e^{i(j−i)α}`. -/
noncomputable def gegP (lam : ℂ) (n : ℕ) (α : ℂ) : ℂ :=
  ∑ p ∈ Finset.antidiagonal n, gegA lam p.1 * gegA lam p.2 * cexp (I * (((p.2 : ℂ) - p.1) * α))

theorem hasDerivAt_gegP (lam : ℂ) (n : ℕ) (α : ℂ) :
    HasDerivAt (gegP lam (n + 1)) (-(2 * lam * sin α) * gegP (lam + 1) n α) α := by
  set a := gegA lam with ha
  set b := gegA (lam + 1) with hb
  set e : ℕ → ℕ → ℂ := fun i j => cexp (I * (((j : ℂ) - i) * α)) with he
  have h1 : HasDerivAt (gegP lam (n + 1)) (∑ p ∈ Finset.antidiagonal (n + 1),
      a p.1 * a p.2 * (e p.1 p.2 * (I * ((p.2 : ℂ) - p.1)))) α := by
    unfold gegP
    refine HasDerivAt.fun_sum fun p _ => HasDerivAt.const_mul _ ?_
    have h2 : HasDerivAt (fun α : ℂ => I * (((p.2 : ℂ) - p.1) * α)) (I * ((p.2 : ℂ) - p.1)) α := by
      simpa using ((hasDerivAt_id α).const_mul ((p.2 : ℂ) - p.1)).const_mul I
    exact h2.cexp
  refine h1.congr_deriv ?_
  have hE1 : ∀ i j : ℕ, e i (j + 1) = e i j * cexp (I * α) := fun i j => by
    simp only [he]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hE2 : ∀ i j : ℕ, e (i + 1) j = e i j * cexp (-(I * α)) := fun i j => by
    simp only [he]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hE3 : ∀ i j : ℕ, e (i + 1) (j + 1) = e i j := fun i j => by
    simp only [he]; congr 1; push_cast; ring
  -- the two halves
  have s1 : ∑ p ∈ Finset.antidiagonal (n + 1), a p.1 * ((p.2 : ℂ) * a p.2) * e p.1 p.2 =
      lam * ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2 * e p.1 (p.2 + 1) := by
    rw [Finset.Nat.sum_antidiagonal_succ' (f := fun p => a p.1 * ((p.2 : ℂ) * a p.2) * e p.1 p.2),
      Finset.mul_sum]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun p _ => ?_
    push_cast
    rw [ha, gegA_succ, ← ha, ← hb]; ring
  have s2 : ∑ p ∈ Finset.antidiagonal (n + 1), ((p.1 : ℂ) * a p.1) * a p.2 * e p.1 p.2 =
      lam * ∑ p ∈ Finset.antidiagonal n, b p.1 * a p.2 * e (p.1 + 1) p.2 := by
    rw [Finset.Nat.sum_antidiagonal_succ (f := fun p => ((p.1 : ℂ) * a p.1) * a p.2 * e p.1 p.2),
      Finset.mul_sum]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun p _ => ?_
    push_cast
    rw [ha, gegA_succ, ← ha, ← hb]; ring
  -- `∑ (b_i − a_i)b_j e_{j+1−i} = ∑ b_i(b_j − a_j)e_{j−i−1}`
  have s3 : ∑ p ∈ Finset.antidiagonal n, (b p.1 - a p.1) * b p.2 * e p.1 (p.2 + 1) =
      ∑ p ∈ Finset.antidiagonal n, b p.1 * (b p.2 - a p.2) * e (p.1 + 1) p.2 := by
    cases n with
    | zero => simp [ha, hb, gegA_zero]
    | succ n =>
      rw [Finset.Nat.sum_antidiagonal_succ
          (f := fun p => (b p.1 - a p.1) * b p.2 * e p.1 (p.2 + 1)),
        Finset.Nat.sum_antidiagonal_succ' (f := fun p => b p.1 * (b p.2 - a p.2) * e (p.1 + 1) p.2)]
      have h0 : b 0 - a 0 = 0 := by rw [ha, hb, gegA_zero, gegA_zero, sub_self]
      simp only [h0, zero_mul, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun p _ => ?_
      have h3 : ∀ i, b (i + 1) - a (i + 1) = b i := fun i => by
        rw [ha, hb, gegA_succ']; ring
      rw [h3, h3, hE3]
  have hsin : sin α = (cexp (-(I * α)) - cexp (I * α)) * I / 2 := by
    rw [Complex.sin, neg_mul, mul_comm α I]
  have t1 : ∑ p ∈ Finset.antidiagonal (n + 1), a p.1 * a p.2 * (e p.1 p.2 * (I * ((p.2 : ℂ) - p.1))) =
      I * (∑ p ∈ Finset.antidiagonal (n + 1), a p.1 * ((p.2 : ℂ) * a p.2) * e p.1 p.2) -
        I * ∑ p ∈ Finset.antidiagonal (n + 1), ((p.1 : ℂ) * a p.1) * a p.2 * e p.1 p.2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have t2 : gegP (lam + 1) n α * cexp (I * α) =
      ∑ p ∈ Finset.antidiagonal n, b p.1 * b p.2 * e p.1 (p.2 + 1) := by
    rw [gegP, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by rw [hE1]; ring
  have t3 : gegP (lam + 1) n α * cexp (-(I * α)) =
      ∑ p ∈ Finset.antidiagonal n, b p.1 * b p.2 * e (p.1 + 1) p.2 := by
    rw [gegP, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by rw [hE2]; ring
  have t4 : (∑ p ∈ Finset.antidiagonal n, b p.1 * b p.2 * e p.1 (p.2 + 1)) -
      ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2 * e p.1 (p.2 + 1) =
      (∑ p ∈ Finset.antidiagonal n, b p.1 * b p.2 * e (p.1 + 1) p.2) -
        ∑ p ∈ Finset.antidiagonal n, b p.1 * a p.2 * e (p.1 + 1) p.2 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    calc _ = _ := Finset.sum_congr rfl fun p _ => by ring
      _ = _ := s3
      _ = _ := Finset.sum_congr rfl fun p _ => by ring
  rw [t1, s1, s2, hsin]
  linear_combination (-(I * lam)) * t4 - (I * lam) * t2 + (I * lam) * t3

theorem gegP_pi_div_two (lam : ℂ) (n : ℕ) : gegP lam n (π / 2) = gegC lam n 0 := by
  have hI : ‖I‖ = 1 := norm_I
  -- generating functions at `α = ½π`
  have h1 : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n : ℕ => gegP lam n (π / 2) * z ^ n)
      ((1 + z ^ 2) ^ (-lam)) := fun z hz => by
    have a1 := hasSum_one_sub_cpow lam (z := -I * z) (by rw [norm_mul, norm_neg, hI, one_mul]; exact hz)
    have a2 := hasSum_one_sub_cpow lam (z := I * z) (by rw [norm_mul, hI, one_mul]; exact hz)
    have n1 := summable_norm_hypReg lam 1 1 (z := -I * z)
      (by rw [norm_mul, norm_neg, hI, one_mul]; exact hz)
    have n2 := summable_norm_hypReg lam 1 1 (z := I * z) (by rw [norm_mul, hI, one_mul]; exact hz)
    simp only [hypRegCoeff_one_one] at n1 n2
    have h2 := (summable_norm_sum_mul_antidiagonal_of_summable_norm n1 n2).of_norm.hasSum
    rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm n1 n2, a1.tsum_eq, a2.tsum_eq] at h2
    have hre : ∀ w : ℂ, ‖w‖ < 1 → 0 < (1 - w).re := fun w hw => by
      have := (abs_le.1 (abs_re_le_norm w)).2
      rw [sub_re, one_re]; linarith
    have r1 := hre (-I * z) (by rw [norm_mul, norm_neg, hI, one_mul]; exact hz)
    have r2 := hre (I * z) (by rw [norm_mul, hI, one_mul]; exact hz)
    have b1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl r1))
    have b2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl r2))
    rw [← mul_cpow ⟨by linarith, by linarith⟩,
      show (1 - -I * z) * (1 - I * z) = 1 + z ^ 2 by linear_combination (-z ^ 2) * I_sq] at h2
    refine h2.congr_fun fun n => ?_
    rw [gegP, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpn : p.1 + p.2 = n := Finset.mem_antidiagonal.1 hp
    have e1 : cexp (I * (((p.2 : ℂ) - p.1) * (π / 2))) = I ^ p.2 * (-I) ^ p.1 := by
      have c1 : I ^ p.2 = cexp (p.2 * (π / 2 * I)) := by
        rw [Complex.exp_natCast_mul, Complex.exp_pi_div_two_mul_I]
      have c2 : (-I) ^ p.1 = cexp (p.1 * (-π / 2 * I)) := by
        rw [Complex.exp_natCast_mul, Complex.exp_neg_pi_div_two_mul_I]
      rw [c1, c2, ← Complex.exp_add]; congr 1; ring
    rw [e1, ← hpn, pow_add, mul_pow, mul_pow, gegA, gegA]; ring
  have h2 : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n : ℕ => gegC lam n 0 * z ^ n)
      ((1 + z ^ 2) ^ (-lam)) := fun z hz => by
    have a1 := hasSum_one_sub_cpow lam (z := -z ^ 2) (by
      rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz two_ne_zero)
    rw [sub_neg_eq_add] at a1
    have hinj : Function.Injective fun m : ℕ => 2 * m := fun a b h => by simpa using h
    rw [← hinj.hasSum_iff (f := fun n : ℕ => gegC lam n 0 * z ^ n) fun n hn => by
      obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
      · exact absurd ⟨m, rfl⟩ hn
      · rw [(gegC_at_zero lam m).2, zero_mul]]
    refine a1.congr_fun fun m => ?_
    simp only [Function.comp_apply]
    rw [(gegC_at_zero lam m).1, gegA, pow_mul, neg_pow (z ^ 2)]; ring
  exact congrFun (coeff_eq_of_hasSum one_pos (fun z hz => h1 z (mem_ball_zero_iff.1 hz))
    fun z hz => h2 z (mem_ball_zero_iff.1 hz)) n

/-- **DLMF 18.5.11**: `C^{(λ)}_n(cos α) = ∑_l (λ)_l(λ)_{n−l}/(l!(n−l)!)·e^{i(n−2l)α}`. -/
theorem gegC_cos (n : ℕ) : ∀ lam α : ℂ, gegC lam n (cos α) = gegP lam n α := by
  induction n with
  | zero => intro lam α; simp [gegC_zero, gegP, gegA_zero]
  | succ n ih =>
    intro lam α
    have hd : ∀ α : ℂ, HasDerivAt (fun α => gegC lam (n + 1) (cos α) - gegP lam (n + 1) α) 0 α :=
      fun α => by
        have h1 := ((hasDerivAt_gegC lam n (cos α)).comp α (Complex.hasDerivAt_cos α)).sub
          (hasDerivAt_gegP lam n α)
        refine h1.congr_deriv ?_
        rw [ih]; ring
    have hconst := is_const_of_deriv_eq_zero (fun α => (hd α).differentiableAt)
      (fun α => (hd α).deriv) α (π / 2)
    beta_reduce at hconst
    rw [Complex.cos_pi_div_two, gegP_pi_div_two, sub_self] at hconst
    exact sub_eq_zero.1 hconst

/-- `|C^{(λ)}_k(cos α)| ≤ C(κR)^k` when `|e^{±iα}| ≤ R`, for every `κ > 1`. -/
theorem exists_gegC_bound (lam : ℂ) {κ : ℝ} (hκ : 1 < κ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (α : ℂ) (R : ℝ),
    ‖cexp (I * α)‖ ≤ R → ‖cexp (-(I * α))‖ ≤ R → ‖gegC lam k (cos α)‖ ≤ C * (κ * R) ^ k := by
  have hκ' : 1 < √κ := by rw [Real.lt_sqrt zero_le_one]; simpa using hκ
  have hsq : √κ * √κ = κ := Real.mul_self_sqrt (by linarith)
  obtain ⟨A, hA0, hA⟩ := exists_gegA_bound lam hκ'
  obtain ⟨B, hB0, hB⟩ := exists_succ_le_geom hκ'
  refine ⟨A * A * B, by positivity, fun k α R h1 h2 => ?_⟩
  have hR : 0 ≤ R := (norm_nonneg _).trans h1
  have hs0 : 0 ≤ √κ := Real.sqrt_nonneg _
  rw [gegC_cos, gegP]
  have h3 : ∀ p ∈ Finset.antidiagonal k, ‖gegA lam p.1 * gegA lam p.2 *
      cexp (I * (((p.2 : ℂ) - p.1) * α))‖ ≤ A * A * (√κ ^ k * R ^ k) := fun p hp => by
    have hpn : p.1 + p.2 = k := Finset.mem_antidiagonal.1 hp
    have e : cexp (I * (((p.2 : ℂ) - p.1) * α)) = cexp (-(I * α)) ^ p.1 * cexp (I * α) ^ p.2 := by
      rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]; congr 1; ring
    rw [e, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, ← hpn, pow_add, pow_add]
    calc _ ≤ A * √κ ^ p.1 * (A * √κ ^ p.2) * (R ^ p.1 * R ^ p.2) := by
          gcongr
          · exact hA _
          · exact hA _
      _ = _ := by ring
  refine (norm_sum_le_of_le _ h3).trans ?_
  rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
  push_cast
  calc _ ≤ B * √κ ^ k * (A * A * (√κ ^ k * R ^ k)) := by gcongr; exact hB k
    _ = A * A * B * ((√κ * √κ) ^ k * R ^ k) := by rw [mul_pow]; ring
    _ = _ := by rw [hsq, mul_pow]

end Azurite.DLMF
