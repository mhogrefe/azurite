/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section23Mult
public import Azurite.Texts.DLMF.Chapter10.Section12
public import Azurite.Texts.DLMF.Chapter10.Section19Limits

@[expose] public section

/-!
# DLMF §10.23(ii): Neumann's addition theorem, 10.23.2–10.23.5

`neumann_core`: for `a : ℤ → ℂ` with `‖a_p‖ ≤ B|p|!r^{|p|}` and `½|v|r < 1`, the double series
`∑ (½v)^i(−½v)^j/(i!j!)·a_{j−i}` converges absolutely; grouped by `i − j` (`genEquiv`) it is
`∑_{k∈ℤ} a_{−k}J_k(v)`, by `i + j` it is `∑ (½v)^n/n!·∑_j(−1)^jC(n,j)a_{2j−n}`. With `a_p = 𝒞_{ν+p}(u)`
the latter is Taylor's series of `𝒞_ν(u + v)` in `v` (10.6.7), and the growth condition is
`exists_cylinderC_growth`.
-/

open Complex Filter Topology Set Metric
open scoped Real Nat

namespace Azurite.DLMF

theorem neumann_core {a : ℤ → ℂ} {v : ℂ} {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (ha : ∀ p : ℤ, ‖a p‖ ≤ B * (p.natAbs ! : ℝ) * r ^ p.natAbs) (hv : ‖1 / 2 * v‖ * r < 1) :
    ∃ T : ℂ, HasSum (fun k : ℤ => a (-k) * besselJ k v) T ∧
      HasSum (fun n : ℕ => (1 / 2 * v) ^ n / (n ! : ℂ) *
        ∑ j ∈ Finset.range (n + 1), (-1) ^ j * (n.choose j : ℂ) * a (2 * j - n)) T := by
  set x := 1 / 2 * v with hx
  set fq : ℕ × ℕ → ℂ := fun q => x ^ q.1 / (q.1 ! : ℂ) * ((-x) ^ q.2 / (q.2 ! : ℂ)) *
    a ((q.2 : ℤ) - q.1) with hfq
  have hfqs : Summable fq := by
    rw [← genEquiv.summable_iff]
    have s1 : Summable fun m : ℤ => (‖x‖ * r) ^ m.natAbs :=
      summable_int_iff_summable_nat_and_neg.2 ⟨by
        simpa using summable_geometric_of_lt_one (by positivity) hv, by
        simpa using summable_geometric_of_lt_one (by positivity) hv⟩
    have s2 : Summable fun k : ℕ => (‖x‖ ^ 2) ^ k / (k ! : ℝ) := Real.summable_pow_div_factorial _
    refine Summable.of_norm_bounded ((s1.mul_of_nonneg s2 (fun _ => by positivity)
      (fun _ => by positivity)).mul_left B) fun p => ?_
    obtain ⟨m, k⟩ := p
    have key : ∀ i j p : ℕ, ((i = k + p ∧ j = k) ∨ (i = k ∧ j = k + p)) →
        ‖x‖ ^ i / (i ! : ℝ) * (‖x‖ ^ j / (j ! : ℝ)) * (B * (p ! : ℝ) * r ^ p) ≤
          B * ((‖x‖ * r) ^ p * ((‖x‖ ^ 2) ^ k / (k ! : ℝ))) := fun i j p hij => by
      have e : ‖x‖ ^ i / (i ! : ℝ) * (‖x‖ ^ j / (j ! : ℝ)) =
          ‖x‖ ^ (k + p) / ((k + p)! : ℝ) * (‖x‖ ^ k / (k ! : ℝ)) := by
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · ring
      have hf : (p ! : ℝ) / ((k + p)! : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast Nat.factorial_le (Nat.le_add_left p k)
      rw [e]
      calc _ = B * ((‖x‖ * r) ^ p * ((‖x‖ ^ 2) ^ k / (k ! : ℝ))) * ((p ! : ℝ) / ((k + p)! : ℝ)) := by
            rw [pow_add, mul_pow, ← pow_mul, two_mul, pow_add]; ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hf
    have h1 := ha ((((genEquiv (m, k)).2 : ℕ) : ℤ) - (genEquiv (m, k)).1)
    have h2 : (((genEquiv (m, k)).2 : ℤ) - (genEquiv (m, k)).1).natAbs = m.natAbs := by
      simp only [genEquiv, Equiv.coe_fn_mk]; omega
    rw [h2] at h1
    simp only [hfq, Function.comp_apply]
    rw [norm_mul, norm_mul, norm_div, norm_div, norm_pow, norm_pow, norm_neg, Complex.norm_natCast,
      Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (key _ _ _ ?_)
    simp only [genEquiv, Equiv.coe_fn_mk]; omega
  refine ⟨∑' q, fq q, ?_, ?_⟩
  · have h := hfqs.hasSum
    rw [← genEquiv.hasSum_iff] at h
    refine h.prod_fiberwise fun m => ?_
    have hxx : x * -x = -(1 / 4 * v ^ 2) := by rw [hx]; ring
    obtain ⟨p, rfl | rfl⟩ := Int.eq_nat_or_neg m
    · have h := (hasSum_fiber p hxx).mul_right (a (-(p : ℤ)))
      convert h using 1
      · funext k
        simp only [hfq, genEquiv, Equiv.coe_fn_mk, Function.comp_apply, Int.toNat_natCast,
          Int.toNat_neg_natCast, add_zero]
        congr 2; push_cast; ring
      · push_cast; rw [besselJ_nat_eq, hx]; ring
    · have h := (hasSum_fiber p (show -x * x = -(1 / 4 * v ^ 2) by rw [mul_comm]; exact hxx)).mul_right
        (a (p : ℤ))
      convert h using 1
      · funext k
        simp only [hfq, genEquiv, Equiv.coe_fn_mk, Function.comp_apply, Int.toNat_natCast,
          Int.toNat_neg_natCast, add_zero, neg_neg]
        rw [show (((k + p : ℕ) : ℤ) - (k : ℕ)) = p by push_cast; ring]; ring
      · have hn := besselJ_neg_int p v
        push_cast at hn ⊢
        rw [hn, besselJ_nat_eq, hx, neg_pow (1 / 2 * v), neg_neg, zpow_natCast]; ring
  · have h := hfqs.hasSum
    rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff] at h
    have h2 := h.sigma fun n => hasSum_fintype _
    refine h2.congr_fun fun n => ?_
    simp only [Function.comp_apply, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
    rw [Finset.sum_coe_sort (Finset.antidiagonal n) fq, ← Finset.Nat.sum_antidiagonal_swap,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    simp only [hfq, Prod.swap_prod_mk]
    have e : ((j : ℤ) - ((n - j : ℕ) : ℤ)) = 2 * j - n := by rw [Nat.cast_sub hjn]; ring
    have hp : x ^ n = x ^ (n - j) * x ^ j := by rw [← pow_add, Nat.sub_add_cancel hjn]
    have hn : (n ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    rw [e, Nat.cast_choose ℂ hjn, neg_pow x, hp]
    field_simp

/-! ### DLMF 10.23.2 -/

theorem iteratedDeriv_cylinderC_eq (A B ν : ℂ) (n : ℕ) {u : ℂ} (hu : u ∈ slitPlane) :
    iteratedDeriv n (cylinderC A B ν) u = 1 / 2 ^ n * ∑ j ∈ Finset.range (n + 1),
      (-1) ^ j * (n.choose j : ℂ) * cylinderC A B (ν + ((2 * j - n : ℤ) : ℂ)) u := by
  rw [dlmf_10_6_7 A B ν n hu]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2; push_cast; ring

theorem slit_arg_add {u v : ℂ} (hu : u ≠ 0) (h1 : 1 + v / u ≠ 0)
    (harg : arg u + arg (1 + v / u) ∈ Ioc (-π) π) : log u + log (1 + v / u) = log (u + v) := by
  rw [← Complex.log_mul hu h1 harg]; congr 1; field_simp

/-- **DLMF 10.23.2** (Neumann's addition theorem), upper sign, `|v| < |u|`:
`𝒞_ν(u + v) = ∑_{k∈ℤ} 𝒞_{ν−k}(u)J_k(v)`, for `u` off the cut and `ph u + ph(1 + v/u) ∈ (−π, π]` (so that
`𝒞_ν(u+v)` is the principal value). -/
theorem dlmf_10_23_2_add (A B ν : ℂ) {u v : ℂ} (hu : u ∈ slitPlane) (h : ‖v‖ < ‖u‖)
    (harg : arg u + arg (1 + v / u) ∈ Ioc (-π) π) :
    HasSum (fun k : ℤ => cylinderC A B (ν - k) u * besselJ k v) (cylinderC A B ν (u + v)) := by
  have hu0 := slitPlane_ne_zero hu
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu0
  -- Taylor's series in `v`
  set W : ℂ → ℂ := fun v => cylL A B ν (log u + log (1 + v / u)) with hW
  have hslit : ∀ v ∈ ball (0 : ℂ) ‖u‖, 1 + v / u ∈ slitPlane := fun v hv => by
    refine ball_one_slit ?_
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_div, div_lt_one hun]
    simpa using hv
  have hWd : DifferentiableOn ℂ W (ball 0 ‖u‖) := fun v hv =>
    (DifferentiableAt.comp (g := cylL A B ν) (f := fun v => log u + log (1 + v / u)) v
      (differentiable_cylL A B ν _) (((by fun_prop : DifferentiableAt ℂ (fun v => 1 + v / u) v).clog
        (hslit v hv)).const_add (log u))).differentiableWithinAt
  have hT := Complex.hasSum_taylorSeries_on_ball hWd (z := v) (by simpa using h)
  have hWe : W =ᶠ[𝓝 0] fun v => cylinderC A B ν (u + v) := by
    have hc : Tendsto (fun v : ℂ => arg u + arg (1 + v / u)) (𝓝 0) (𝓝 (arg u)) := by
      have h1 : ContinuousAt (fun v : ℂ => arg (1 + v / u)) 0 :=
        ContinuousAt.comp (f := fun v : ℂ => 1 + v / u) (g := arg)
          (continuousAt_arg (by simp)) (by fun_prop)
      have h2 := h1.tendsto.const_add (arg u)
      simpa using h2
    have ho : Ioo (-π) π ∈ 𝓝 (arg u) :=
      Ioo_mem_nhds (neg_pi_lt_arg u) (lt_of_le_of_ne (arg_le_pi u) (slitPlane_arg_ne_pi hu))
    filter_upwards [hc ho, ball_mem_nhds (0 : ℂ) hun] with v hv hvb
    have h1 := slitPlane_ne_zero (hslit v hvb)
    simp only [hW]
    rw [slit_arg_add hu0 h1 ⟨hv.1, hv.2.le⟩, cylL_log]
    rw [show u + v = u * (1 + v / u) by field_simp]; exact mul_ne_zero hu0 h1
  have hWv : W v = cylinderC A B ν (u + v) := by
    have h1 := slitPlane_ne_zero (hslit v (by simpa using h))
    simp only [hW]
    rw [slit_arg_add hu0 h1 harg, cylL_log]
    rw [show u + v = u * (1 + v / u) by field_simp]; exact mul_ne_zero hu0 h1
  rw [hWv] at hT
  -- growth
  obtain ⟨r, hr1, hr2⟩ : ∃ r : ℝ, 2 / ‖u‖ < r ∧ ‖1 / 2 * v‖ * r < 1 := by
    have hv2 : ‖1 / 2 * v‖ = ‖v‖ / 2 := by rw [norm_mul]; norm_num; ring
    rw [hv2]
    rcases (norm_nonneg v).eq_or_lt with h0 | h0
    · exact ⟨2 / ‖u‖ + 1, by linarith, by rw [← h0]; norm_num⟩
    · obtain ⟨r, h1, h2⟩ := exists_between (div_lt_div_of_pos_left two_pos h0 h)
      refine ⟨r, h1, ?_⟩
      rw [lt_div_iff₀ h0] at h2; linarith
  have hr0 : 0 < r := lt_trans (by positivity) hr1
  obtain ⟨M, hM0, hM⟩ := exists_cylinderC_growth A B ν hu0 hr1
  obtain ⟨T, h1, h2⟩ := neumann_core (a := fun p : ℤ => cylinderC A B (ν + p) u) hr0 hM0 (fun p => by
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg p
    · simpa using (hM n).1
    · simpa [← sub_eq_add_neg] using (hM n).2) hr2
  have hTT : T = cylinderC A B ν (u + v) := by
    refine h2.unique (hT.congr_fun fun n => ?_)
    rw [hWe.iteratedDeriv_eq, iteratedDeriv_comp_const_add n (cylinderC A B ν) u]
    beta_reduce
    rw [add_zero,
      iteratedDeriv_cylinderC_eq A B ν n hu, smul_eq_mul, smul_eq_mul, sub_zero, mul_pow, one_div_pow]
    ring
  rw [hTT] at h1
  refine h1.congr_fun fun k => ?_
  push_cast; rw [← sub_eq_add_neg]

theorem besselJ_int_neg (n : ℤ) (z : ℂ) : besselJ n (-z) = (-1) ^ n * besselJ n z := by
  rw [besselJ_eq_mul_besselE, besselJ_eq_mul_besselE, cpow_intCast, cpow_intCast,
    show 1 / 2 * -z = -1 * (1 / 2 * z) by ring, mul_zpow]
  have : besselE n (-z) = besselE n z := by unfold besselE; simp only [neg_sq]
  rw [this]; ring

/-- `∑_{k} 𝒞_{ν−k}J_k(−v)` reindexed: `k ↦ −k`. -/
theorem hasSum_neg_reindex {g : ℂ → ℂ} {ν v T : ℂ}
    (h : HasSum (fun k : ℤ => g (ν - k) * besselJ k (-v)) T) :
    HasSum (fun k : ℤ => g (ν + k) * besselJ k v) T := by
  rw [← (Equiv.neg ℤ).hasSum_iff]
  refine h.congr_fun fun k => ?_
  simp only [Function.comp_apply, Equiv.neg_apply]
  push_cast
  rw [besselJ_int_neg, besselJ_neg_int, ← sub_eq_add_neg]

/-- **DLMF 10.23.2**, lower sign, `|v| < |u|`: `𝒞_ν(u − v) = ∑_{k∈ℤ} 𝒞_{ν+k}(u)J_k(v)`. -/
theorem dlmf_10_23_2_sub (A B ν : ℂ) {u v : ℂ} (hu : u ∈ slitPlane) (h : ‖v‖ < ‖u‖)
    (harg : arg u + arg (1 - v / u) ∈ Ioc (-π) π) :
    HasSum (fun k : ℤ => cylinderC A B (ν + k) u * besselJ k v) (cylinderC A B ν (u - v)) := by
  have h1 := dlmf_10_23_2_add A B ν (v := -v) hu (by rwa [norm_neg])
    (by rwa [neg_div, ← sub_eq_add_neg])
  rw [← sub_eq_add_neg] at h1
  exact hasSum_neg_reindex (g := fun μ => cylinderC A B μ u) h1

/-- For `ℜu > 0` the argument condition of 10.23.2 holds. -/
theorem neumann_arg_of_re_pos {u v : ℂ} (hu : 0 < u.re) (h : ‖v‖ < ‖u‖) :
    arg u + arg (1 + v / u) ∈ Ioc (-π) π := by
  have hun : 0 < ‖u‖ := (norm_nonneg v).trans_lt h
  have h1 : 0 < (1 + v / u).re := by
    have h2 : ‖v / u‖ < 1 := by rw [norm_div, div_lt_one hun]; exact h
    have h3 := (abs_le.1 (abs_re_le_norm (v / u))).1
    rw [add_re, one_re]; linarith
  have a1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hu))
  have a2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl h1))
  exact ⟨by linarith, by linarith⟩

/-! ### `𝒞 = J`, integer order: no restriction -/

theorem exists_norm_besselJ_int_le (z : ℂ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℤ, ‖besselJ m z‖ ≤ M := by
  have h := (dlmf_10_12_1 z one_ne_zero).summable.norm
  simp only [one_zpow, one_mul] at h
  exact ⟨∑' m : ℤ, ‖besselJ m z‖, tsum_nonneg fun _ => norm_nonneg _, fun m =>
    h.le_tsum m fun _ _ => norm_nonneg _⟩

theorem besselJ_int_add_slit (n : ℤ) {u : ℂ} (v : ℂ) (hu : u ∈ slitPlane) :
    HasSum (fun k : ℤ => besselJ (n - k) u * besselJ k v) (besselJ n (u + v)) := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_besselJ_int_le u
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ‖1 / 2 * v‖ * r < 1 :=
    ⟨1 / (‖1 / 2 * v‖ + 1), by positivity, by
      rw [mul_one_div, div_lt_one (by positivity)]; linarith⟩
  have hfac : ∀ p : ℕ, 1 ≤ Real.exp (1 / r) * (p ! : ℝ) * r ^ p := fun p => by
    have h := Real.pow_div_factorial_le_exp (1 / r) (by positivity) p
    rw [div_le_iff₀ (by positivity), one_div_pow, div_le_iff₀ (by positivity)] at h
    exact h
  obtain ⟨T, h1, h2⟩ := neumann_core (a := fun p : ℤ => besselJ ((n + p : ℤ) : ℂ) u) (v := v) hr0
    (by positivity : 0 ≤ M * Real.exp (1 / r)) (fun p => by
      calc _ ≤ M * 1 := by rw [mul_one]; exact hM _
        _ ≤ M * (Real.exp (1 / r) * (p.natAbs ! : ℝ) * r ^ p.natAbs) := by gcongr; exact hfac _
        _ = _ := by ring) hr
  have hd : Differentiable ℂ (besselJ (n : ℂ)) := by
    intro z
    exact dlmf_10_2_2_entire_int n z
  have hT := Complex.hasSum_taylorSeries_of_entire (f := fun v => besselJ n (u + v))
    (hd.comp (differentiable_id.const_add u)) 0 v
  have hTT : T = besselJ n (u + v) := by
    refine h2.unique (hT.congr_fun fun m => ?_)
    have hJ : ∀ μ : ℂ, besselJ μ = cylinderC 1 0 μ := fun μ => funext fun z => cylinderC_besselJ μ z
    rw [iteratedDeriv_comp_const_add m (besselJ (n : ℂ)) u]
    beta_reduce
    rw [add_zero, hJ n,
      iteratedDeriv_cylinderC_eq 1 0 n m hu, smul_eq_mul, smul_eq_mul, sub_zero, mul_pow, one_div_pow]
    simp only [← cylinderC_besselJ]
    push_cast; ring
  rw [hTT] at h1
  refine h1.congr_fun fun k => ?_
  push_cast; rw [← sub_eq_add_neg]

/-- **DLMF 10.23.2**, `𝒞 = J`, `ν = n ∈ ℤ`: `J_n(u + v) = ∑_{k∈ℤ} J_{n−k}(u)J_k(v)` for all `u, v`. -/
theorem dlmf_10_23_2_J_add (n : ℤ) (u v : ℂ) :
    HasSum (fun k : ℤ => besselJ (n - k) u * besselJ k v) (besselJ n (u + v)) := by
  by_cases hu : u ∈ slitPlane
  · exact besselJ_int_add_slit n v hu
  by_cases hu0 : u = 0
  · subst hu0
    rw [zero_add]
    have hz : ∀ m : ℤ, m ≠ 0 → besselJ m 0 = 0 := fun m hm => by
      rw [besselJ_eq_mul_besselE, cpow_intCast, mul_zero, zero_zpow m hm, zero_mul]
    have h0 : besselJ 0 0 = 1 := by simp [besselJ_eq_mul_besselE, besselE_zero]
    have h1 := hasSum_ite_eq n (besselJ (n : ℂ) v)
    refine h1.congr_fun fun k => ?_
    by_cases hk : k = n
    · subst hk; simp [h0]
    · have := hz (n - k) (sub_ne_zero.2 (Ne.symm hk))
      push_cast at this
      simp [hk, this]
  · have hu' : -u ∈ slitPlane := by
      rw [mem_slitPlane_iff] at hu ⊢
      push Not at hu
      left
      rw [neg_re]
      have : u.re ≠ 0 := fun h => hu0 (Complex.ext h hu.2)
      have := lt_of_le_of_ne hu.1 this
      linarith
    have h1 := (besselJ_int_add_slit n (-v) hu').mul_left ((-1 : ℂ) ^ n)
    have hone : ∀ m : ℤ, (-1 : ℂ) ^ m * (-1) ^ m = 1 := fun m => by
      rw [← mul_zpow]; norm_num
    rw [show -u + -v = -(u + v) by ring, besselJ_int_neg, ← mul_assoc, hone, one_mul] at h1
    refine h1.congr_fun fun k => ?_
    have h2 := besselJ_int_neg (n - k) u
    push_cast at h2
    have h3 : (-1 : ℂ) ^ n * (-1) ^ (n - k) * (-1) ^ k = 1 := by
      rw [mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), sub_add_cancel, hone]
    rw [h2, besselJ_int_neg]
    linear_combination (-(besselJ (n - k) u * besselJ k v)) * h3

/-- **DLMF 10.23.2**, `𝒞 = J`, integer order, lower sign: `J_n(u − v) = ∑_{k∈ℤ} J_{n+k}(u)J_k(v)`. -/
theorem dlmf_10_23_2_J_sub (n : ℤ) (u v : ℂ) :
    HasSum (fun k : ℤ => besselJ (n + k) u * besselJ k v) (besselJ n (u - v)) := by
  have h := dlmf_10_23_2_J_add n u (-v)
  rw [← sub_eq_add_neg] at h
  exact hasSum_neg_reindex (g := fun μ => besselJ μ u) h

/-! ### DLMF 10.23.3–10.23.5 -/

/-- **DLMF 10.23.3**: `J_0²(z) + 2∑_{k≥1} J_k²(z) = 1`. -/
theorem dlmf_10_23_3 (z : ℂ) :
    HasSum (fun k : ℕ => 2 * besselJ (k + 1 : ℕ) z ^ 2) (1 - besselJ 0 z ^ 2) := by
  have h := dlmf_10_23_2_J_sub 0 z z
  have h0 : besselJ 0 0 = 1 := by simp [besselJ_eq_mul_besselE, besselE_zero]
  rw [sub_self, Int.cast_zero, h0] at h
  have h1 := h.nat_add_neg
  simp only [zero_add, Int.cast_zero] at h1
  have h2 := (hasSum_nat_add_iff' 1).2 h1
  rw [Finset.sum_range_one] at h2
  convert h2 using 1
  · funext k
    have hn := besselJ_neg_int ((k + 1 : ℕ) : ℤ) z
    have hone : ((-1 : ℂ) ^ (((k + 1 : ℕ) : ℤ))) * (-1) ^ (((k + 1 : ℕ) : ℤ)) = 1 := by
      rw [← mul_zpow]; norm_num
    push_cast at hn hone ⊢
    rw [hn]
    linear_combination (-(besselJ ((k : ℂ) + 1) z ^ 2)) * hone
  · push_cast; simp; ring

/-- Splitting `∑_{k∈ℤ} g(k)` at `0 ≤ k ≤ m`. -/
theorem hasSum_int_split {g : ℤ → ℂ} {T : ℂ} (h : HasSum g T) (m : ℕ) :
    HasSum (fun k : ℕ => g (m + (k + 1 : ℕ)) + g (-((k + 1 : ℕ) : ℤ)))
      (T - ∑ k ∈ Finset.range (m + 1), g k) := by
  have hs := h.summable
  have h1 : Summable fun k : ℕ => g (m + (k + 1 : ℕ)) :=
    hs.comp_injective (i := fun k : ℕ => (m : ℤ) + (k + 1 : ℕ)) fun a b hab => by
      simp only at hab; omega
  have h2 : Summable fun k : ℕ => g (-((k + 1 : ℕ) : ℤ)) :=
    hs.comp_injective (i := fun k : ℕ => -((k + 1 : ℕ) : ℤ)) fun a b hab => by
      simp only at hab; omega
  have h3 := h1.hasSum.add h2.hasSum
  convert h3 using 1
  have hnat : Summable fun k : ℕ => g k := hs.comp_injective Nat.cast_injective
  have e1 := hnat.sum_add_tsum_nat_add (m + 1)
  have e4 : T = (∑' k : ℕ, g k) + ∑' k : ℕ, g (-((k + 1 : ℕ) : ℤ)) :=
    h.unique (HasSum.of_nat_of_neg_add_one hnat.hasSum (by simpa using h2.hasSum))
  have e5 : ∑' k : ℕ, g ((k + (m + 1) : ℕ) : ℤ) = ∑' k : ℕ, g (m + (k + 1 : ℕ)) :=
    tsum_congr fun k => by congr 1; push_cast; ring
  rw [e4, ← e1, e5]; ring

/-- **DLMF 10.23.5**: `∑_{k=0}^n J_k(z)J_{n−k}(z) + 2∑_{k≥1}(−1)^kJ_k(z)J_{n+k}(z) = J_n(2z)`. -/
theorem dlmf_10_23_5 (n : ℕ) (z : ℂ) :
    HasSum (fun k : ℕ => 2 * ((-1) ^ (k + 1) * besselJ (k + 1 : ℕ) z * besselJ (n + (k + 1 : ℕ)) z))
      (besselJ n (2 * z) - ∑ k ∈ Finset.range (n + 1), besselJ k z * besselJ (n - k) z) := by
  have h := hasSum_int_split (dlmf_10_23_2_J_add n z z) n
  rw [← two_mul] at h
  push_cast at h
  convert h using 1
  · funext k
    have h1 := besselJ_neg_int ((k + 1 : ℕ) : ℤ) z
    push_cast at h1 ⊢
    rw [h1, show (n : ℂ) - (n + (k + 1)) = -((k : ℂ) + 1) by ring, h1,
      show (n : ℂ) - -((k : ℂ) + 1) = n + (k + 1) by ring]
    have e : (-1 : ℂ) ^ ((k : ℤ) + 1) = (-1) ^ (k + 1) := by exact_mod_cast zpow_natCast (-1 : ℂ) (k + 1)
    rw [e]; ring
  · congr 1
    exact Finset.sum_congr rfl fun k _ => by ring

/-- **DLMF 10.23.4** (`n ≥ 1`):
`∑_{k=0}^{2n}(−1)^kJ_k(z)J_{2n−k}(z) + 2∑_{k≥1}J_k(z)J_{2n+k}(z) = 0`. -/
theorem dlmf_10_23_4 {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    HasSum (fun k : ℕ => 2 * (besselJ (k + 1 : ℕ) z * besselJ (2 * n + (k + 1 : ℕ)) z))
      (-∑ k ∈ Finset.range (2 * n + 1), (-1) ^ k * besselJ k z * besselJ (2 * n - k) z) := by
  have h := hasSum_int_split (dlmf_10_23_2_J_add (2 * n : ℕ) z (-z)) (2 * n)
  have h0 : besselJ ((2 * n : ℕ) : ℂ) 0 = 0 := by
    rw [besselJ_nat_eq, mul_zero, zero_pow (by omega), zero_mul]
  rw [add_neg_cancel] at h
  push_cast at h h0
  rw [h0, zero_sub] at h
  convert h using 1
  · funext k
    have h1 := besselJ_neg_int ((k + 1 : ℕ) : ℤ) z
    have h2 := besselJ_int_neg ((2 * n + (k + 1) : ℕ) : ℤ) z
    have h3 := besselJ_int_neg (-((k + 1 : ℕ) : ℤ)) z
    push_cast at h1 h2 h3 ⊢
    rw [h2, h3, h1, show 2 * (n : ℂ) - (2 * n + (k + 1)) = -((k : ℂ) + 1) by ring, h1,
      show 2 * (n : ℂ) - -((k : ℂ) + 1) = 2 * n + (k + 1) by ring]
    have hm : (-1 : ℂ) ≠ 0 := by norm_num
    have e1 : (-1 : ℂ) ^ ((k : ℤ) + 1) * (-1) ^ (2 * (n : ℤ) + ((k : ℤ) + 1)) = 1 := by
      rw [← zpow_add₀ hm, show (k : ℤ) + 1 + (2 * n + (k + 1)) = 2 * (n + (k + 1)) by ring, zpow_mul]
      norm_num
    have e2 : (-1 : ℂ) ^ (-1 + -(k : ℤ)) * (-1) ^ ((k : ℤ) + 1) = 1 := by
      rw [← zpow_add₀ hm, show -1 + -(k : ℤ) + (k + 1) = 0 by ring, zpow_zero]
    have e2' : (-1 : ℂ) ^ (-((k : ℤ) + 1)) * (-1) ^ ((k : ℤ) + 1) = 1 := by
      rw [← zpow_add₀ hm, neg_add_cancel, zpow_zero]
    first
      | linear_combination (-(besselJ ((k : ℂ) + 1) z * besselJ (2 * n + (k + 1)) z)) * (e1 + e2')
      | linear_combination (-(besselJ ((k : ℂ) + 1) z * besselJ (2 * n + (k + 1)) z)) * (e1 + e2)
  · congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 := besselJ_int_neg (k : ℤ) z
    push_cast at h2
    rw [h2, zpow_natCast]; ring

end Azurite.DLMF
