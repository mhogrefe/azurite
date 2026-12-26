/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section23GegSum

@[expose] public section

/-!
# DLMF §10.23(ii): Gegenbauer's addition theorem, 10.23.8 and 10.23.9

Three instances of `geg_master`: `q_k = (½v)^k𝒞_{ν+k}(u)` (**10.23.8**, `|ve^{±iα}| < |u|`),
`q_k = (¼uv)^kE_{ν+k}(u)` (10.23.8 for `𝒞 = J`, no restriction) and `q_k = (½iv)^k` (**10.23.9**). The value
of the last at `x = 0` is **10.23.15**.
-/

open Complex Filter Topology Set Metric
open scoped Real Nat

namespace Azurite.DLMF

theorem gegS_smul (ν v c x : ℂ) (q : ℕ → ℂ) :
    gegS ν v (fun k => c * q k) x = c * gegS ν v q x := by
  rw [gegS, gegS, ← tsum_mul_left]
  exact tsum_congr fun k => by simp only [gegT]; ring

/-- `|ve^{±iα}| < |u|` in terms of `|ℑα|`, with room. -/
theorem exists_strip {u v α : ℂ} (h : GrafCond u v α) : ∃ H : ℝ, |α.im| < H ∧
    ‖v‖ / ‖u‖ * Real.exp H < 1 := by
  have hu : 0 < ‖u‖ := norm_pos_iff.2 h.ne
  have h1 : ‖v‖ / ‖u‖ * Real.exp |α.im| < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hu]
    have e1 : ‖cexp (I * α)‖ = Real.exp (-α.im) := by rw [norm_exp]; simp
    have e2 : ‖cexp (-(I * α))‖ = Real.exp α.im := by rw [norm_exp]; simp
    have a1 := h.1
    have a2 := h.2
    rw [norm_mul, e1] at a1
    rw [norm_mul, e2] at a2
    rcases abs_cases α.im with hc | hc <;> rw [hc.1] <;> assumption
  have hc : ContinuousAt (fun H : ℝ => ‖v‖ / ‖u‖ * Real.exp H) |α.im| := by fun_prop
  have h2 : ∀ᶠ H in 𝓝 |α.im|, ‖v‖ / ‖u‖ * Real.exp H < 1 := hc.eventually_lt_const h1
  obtain ⟨H, h3, h4⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi |α.im| ∈ 𝓝[>] |α.im|)).exists
  exact ⟨H, h4, h3⟩

theorem grafCond_of_strip {u v β : ℂ} {H : ℝ} (hu : u ≠ 0) (hH : ‖v‖ / ‖u‖ * Real.exp H < 1)
    (hβ : |β.im| < H) : GrafCond u v β := by
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
  rw [div_mul_eq_mul_div, div_lt_one hun] at hH
  have h2 := abs_lt.1 hβ
  constructor
  · rw [norm_mul, norm_exp]
    refine lt_of_le_of_lt ?_ hH
    gcongr; simp; linarith
  · rw [norm_mul, norm_exp]
    refine lt_of_le_of_lt ?_ hH
    gcongr; simp; linarith

theorem exists_small_radius {θ : ℝ} (h1 : θ < 1) : ∃ r : ℝ, 0 < r ∧ θ * (1 + 2 * r) < 1 := by
  refine ⟨(1 - θ) / 4, by linarith, ?_⟩
  nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h1)]

/-! ### 10.23.8 for cylinder functions -/

noncomputable def gegQ (A B ν u v : ℂ) (k : ℕ) : ℂ := (1 / 2 * v) ^ k * cylinderC A B (ν + k) u

theorem gegQ_grow (A B ν : ℂ) {u : ℂ} (hu : u ≠ 0) (v : ℂ) : GegGrow (gegQ A B ν u v) (‖v‖ / ‖u‖) :=
  fun κ hκ => by
    have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
    have hκ0 : 0 < κ := lt_of_le_of_lt (by positivity) hκ
    have hh : ‖(1 / 2 : ℂ) * v‖ = ‖v‖ / 2 := by
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; ring
    rcases (norm_nonneg v).eq_or_lt with h0 | h0
    · have hv : v = 0 := norm_eq_zero.1 h0.symm
      refine ⟨‖cylinderC A B ν u‖, norm_nonneg _, fun k => ?_⟩
      cases k with
      | zero => simp [gegQ]
      | succ k => rw [gegQ, hv, mul_zero, zero_pow (Nat.succ_ne_zero k), zero_mul, norm_zero]; positivity
    · obtain ⟨M, hM0, hM⟩ := exists_cylinderC_growth A B ν hu (r := 2 * κ / ‖v‖) (by
        rw [div_lt_div_iff₀ hun h0]
        rw [div_lt_iff₀ hun] at hκ; linarith)
      refine ⟨M, hM0, fun k => ?_⟩
      rw [gegQ, norm_mul, norm_pow, hh]
      calc _ ≤ (‖v‖ / 2) ^ k * (M * (k ! : ℝ) * (2 * κ / ‖v‖) ^ k) := by gcongr; exact (hM k).1
        _ = M * (k ! : ℝ) * ((‖v‖ / 2) * (2 * κ / ‖v‖)) ^ k := by rw [mul_pow]; ring
        _ = _ := by congr 2; field_simp

theorem gegS_cyl_zero (A B : ℂ) {ν : ℂ} (hν : NonPole ν) {u v : ℂ} (hu : u ≠ 0) (h : ‖v‖ < ‖u‖) :
    Gamma ν * gegS ν v (gegQ A B ν u v) 0 = multG A B ν (log u) (1 + v ^ 2 / u ^ 2) := by
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
  set e : ℕ → ℂ := fun n => (2 / u) ^ n * cylinderC A B (ν + n) u with he
  set r : ℕ → ℂ := fun m => (1 / 4 * u ^ 2) ^ m * e (2 * m) with hr
  have hqr : ∀ m, gegQ A B ν u v (2 * m) = (1 / 4 * v ^ 2) ^ m * r m := fun m => by
    simp only [hr, he, gegQ]
    have e1 : (1 / 4 * u ^ 2) ^ m * (2 / u) ^ (2 * m) = 1 := by
      rw [pow_mul, ← mul_pow]
      have : 1 / 4 * u ^ 2 * (2 / u) ^ 2 = 1 := by field_simp; norm_num
      rw [this, one_pow]
    have e2 : (1 / 2 * v) ^ (2 * m) = (1 / 4 * v ^ 2) ^ m := by rw [pow_mul]; congr 1; ring
    rw [e2]
    linear_combination (-((1 / 4 * v ^ 2) ^ m * cylinderC A B (ν + (2 * m : ℕ)) u)) * e1
  have hrec : ∀ n : ℕ, e n + 1 / 4 * u ^ 2 * e (n + 2) = (ν + n + 1) * e (n + 1) := fun n => by
    have h1 := cylinderC_rec A B (ν + n + 1) hu
    rw [add_sub_cancel_right] at h1
    simp only [he]
    rw [show ν + ((n + 2 : ℕ) : ℂ) = ν + n + 1 + 1 by push_cast; ring,
      show ν + ((n + 1 : ℕ) : ℂ) = ν + n + 1 by push_cast; ring, pow_add, pow_succ]
    have e2 : 1 / 4 * u ^ 2 * (2 / u) ^ 2 = 1 := by field_simp; norm_num
    linear_combination (2 / u) ^ n * h1 +
      ((2 / u) ^ n * cylinderC A B (ν + n + 1 + 1) u) * e2
  have hθ1 : ‖v‖ / ‖u‖ < 1 := (div_lt_one hun).2 h
  obtain ⟨κ, hκ1, hκ2⟩ := exists_between hθ1
  have hκ0 : 0 ≤ κ := le_trans (by positivity) hκ1.le
  obtain ⟨M, hM0, hM⟩ := gegQ_grow A B ν hu v κ hκ1
  obtain ⟨T, h1, h2⟩ := geg_zero_core hν v (r := r) hM0 hκ0 hκ2 fun m => by rw [← hqr]; exact hM (2 * m)
  rw [gegS_zero hν v hqr h1]
  refine h2.unique ?_
  have h3 := (ladder_taylor (F := fun k => multG A B (ν + k) (log u)) (multG_ladder A B ν hu).1).1
    (1 + v ^ 2 / u ^ 2) (by
      rw [mem_ball_iff_norm, add_sub_cancel_left, ← div_pow, norm_pow, norm_div]
      exact pow_lt_one₀ (by positivity) hθ1 two_ne_zero)
  simp only [Nat.cast_zero, add_zero, (multG_one A B _ hu).1] at h3
  refine h3.congr_fun fun n => ?_
  rw [geg_finite (1 / 4 * u ^ 2) n hν hrec]
  simp only [he]
  have e3 : (-(1 / 4 * v ^ 2)) ^ n * (2 / u) ^ n = (1 + v ^ 2 / u ^ 2 - 1) ^ n * (-(u / 2)) ^ n := by
    rw [← mul_pow, ← mul_pow]; congr 1; field_simp; ring
  linear_combination (cylinderC A B (ν + n) u / (n ! : ℂ)) * e3

/-- `(w/u)^{−ν}𝒞_ν(w)` on the branches of 10.23.6. -/
noncomputable def gegLam (A B ν u v α : ℂ) : ℂ :=
  cexp (-(ν * ((log (grafP u v α) + log (grafQ u v α)) / 2))) *
    cylL A B ν (log u + (log (grafP u v α) + log (grafQ u v α)) / 2)

theorem grafP_mul_grafQ {u : ℂ} (hu : u ≠ 0) (v α : ℂ) :
    grafP u v α * grafQ u v α = 1 + (v ^ 2 - 2 * u * v * cos α) / u ^ 2 := by
  have hE : cexp (I * α) * cexp (-(I * α)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hc : cos α = (cexp (I * α) + cexp (-(I * α))) / 2 := by
    rw [Complex.cos, neg_mul, mul_comm α I]
  rw [grafP, grafQ, hc]
  field_simp
  linear_combination (v ^ 2) * hE

theorem log_ball_add {p q : ℂ} (hp : p ∈ ball (1 : ℂ) 1) (hq : q ∈ ball (1 : ℂ) 1) :
    log (p * q) = log p + log q := by
  have key : ∀ {t : ℂ}, t ∈ ball (1 : ℂ) 1 → |arg t| < π / 2 := fun {t} ht => by
    refine abs_arg_lt_pi_div_two_iff.2 (Or.inl ?_)
    have h3 := (abs_le.1 (abs_re_le_norm (t - 1))).1
    rw [mem_ball_iff_norm] at ht
    rw [sub_re, one_re] at h3; linarith
  have a1 := abs_lt.1 (key hp)
  have a2 := abs_lt.1 (key hq)
  exact Complex.log_mul (slitPlane_ne_zero (ball_one_slit hp)) (slitPlane_ne_zero (ball_one_slit hq))
    ⟨by linarith, by linarith⟩

/-- Gegenbauer's theorem on the logarithmic surface. -/
theorem geg_addL (A B : ℂ) {ν : ℂ} (hν : NonPole ν) {u v α : ℂ} (h : GrafCond u v α) :
    HasSum (fun k => Gamma ν * gegT ν v (gegQ A B ν u v) (cos α) k) (gegLam A B ν u v α) := by
  have hu := h.ne
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
  obtain ⟨H, hH1, hH2⟩ := exists_strip h
  have hH0 : 0 < H := (abs_nonneg _).trans_lt hH1
  set θ := ‖v‖ / ‖u‖ with hθ
  have h0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := lt_of_le_of_lt (le_mul_of_one_le_right h0 (Real.one_le_exp hH0.le)) hH2
  have hvu : ‖v‖ < ‖u‖ := (div_lt_one hun).1 hθ1
  obtain ⟨r, hr, hr1⟩ := exists_small_radius hθ1
  set τ : ℂ → ℂ := fun x => 1 + (v ^ 2 - 2 * u * v * x) / u ^ 2 with hτ
  have hτb : ∀ x ∈ ball (0 : ℂ) r, τ x ∈ ball (1 : ℂ) 1 := fun x hx => by
    have hx' : ‖x‖ < r := mem_ball_zero_iff.1 hx
    have e : τ x - 1 = (v / u) ^ 2 - 2 * (v / u) * x := by simp only [hτ]; field_simp; ring
    rw [mem_ball_iff_norm, e]
    have h1 := norm_sub_le ((v / u) ^ 2) (2 * (v / u) * x)
    rw [norm_pow, norm_mul, norm_mul, norm_div, Complex.norm_two, ← hθ] at h1
    nlinarith [mul_nonneg h0 (norm_nonneg x), mul_le_mul_of_nonneg_left hx'.le h0]
  refine geg_master hν v h0 (gegQ_grow A B ν hu v) hr hr1 hH2
    (L := fun j x => (1 / 2 * v) ^ j * multG A B (ν + j) (log u) (τ x)) (fun j x hx => ?_)
    (fun j => ?_) ?_ (fun β hβ hβ2 => ?_) hH1
  · have h1 : HasDerivAt τ (-(2 * v / u)) x := by
      have h2 := (((hasDerivAt_id x).const_mul (2 * u * v)).const_sub (v ^ 2)).div_const (u ^ 2)
      refine (h2.const_add 1).congr_deriv ?_
      field_simp
    refine ((((multG_ladder A B ν hu).1 j _ (hτb x hx)).comp x h1).const_mul
      ((1 / 2 * v) ^ j)).congr_deriv ?_
    rw [pow_succ]; field_simp
  · have h1 := gegS_cyl_zero A B (hν.add j) hu hvu
    have e : (fun k => gegQ A B ν u v (k + j)) = fun k => (1 / 2 * v) ^ j * gegQ A B (ν + j) u v k :=
      funext fun k => by
        rw [gegQ, gegQ, pow_add, show ν + ((k + j : ℕ) : ℂ) = ν + j + k by push_cast; ring]; ring
    rw [e, gegS_smul]
    simp only [hτ, mul_zero, sub_zero]
    rw [← h1]; ring
  · intro β hβ
    have hm := (grafCond_of_strip hu hH2 hβ).mem
    have h1 : DifferentiableAt ℂ (fun α => (log (grafP u v α) + log (grafQ u v α)) / 2) β :=
      ((DifferentiableAt.clog (by unfold grafP; fun_prop) (ball_one_slit hm.1)).add
        (DifferentiableAt.clog (by unfold grafQ; fun_prop) (ball_one_slit hm.2))).div_const 2
    exact ((h1.const_mul ν).neg.cexp.mul (DifferentiableAt.comp (g := cylL A B ν) β
      (differentiable_cylL A B ν _) (h1.const_add (log u)))).differentiableWithinAt
  · have hm := (grafCond_of_strip hu hH2 hβ).mem
    simp only [pow_zero, one_mul, Nat.cast_zero, add_zero, hτ]
    rw [← grafP_mul_grafQ hu, multG, log_ball_add hm.1 hm.2, gegLam]

/-- **DLMF 10.23.8** (Gegenbauer's addition theorem), `ν ≠ 0, −1, …`, `|ve^{±iα}| < |u|`:
`𝒞_ν(w)/w^ν = 2^νΓ(ν)∑_{k≥0} (ν+k)(𝒞_{ν+k}(u)/u^ν)(J_{ν+k}(v)/v^ν)C^{(ν)}_k(cos α)`, with `w` from 10.23.6
(the argument condition says that `𝒞_ν(w)`, `w^ν` are principal values). -/
theorem dlmf_10_23_8 (A B : ℂ) {ν : ℂ} (hν : ∀ n : ℕ, ν ≠ -n) {u v α : ℂ} (h : GrafCond u v α)
    (hv : v ≠ 0) (harg : arg u + (arg (grafP u v α) + arg (grafQ u v α)) / 2 ∈ Ioc (-π) π) :
    HasSum (fun k : ℕ => 2 ^ ν * Gamma ν * ((ν + k) * (cylinderC A B (ν + k) u / u ^ ν) *
      (besselJ (ν + k) v / v ^ ν) * gegC ν k (cos α)))
      (cylinderC A B ν (grafW u v α) / grafW u v α ^ ν) := by
  have hu := h.ne
  have h1 := (geg_addL A B hν h).mul_left (u ^ ν)⁻¹
  set X := (log (grafP u v α) + log (grafQ u v α)) / 2 with hX
  have hw0 : grafW u v α ≠ 0 := mul_ne_zero hu (Complex.exp_ne_zero _)
  have him : (log u + X).im = arg u + (arg (grafP u v α) + arg (grafQ u v α)) / 2 := by
    rw [hX, add_im, show (log (grafP u v α) + log (grafQ u v α)) / 2 =
      ((1 / 2 : ℝ) : ℂ) * (log (grafP u v α) + log (grafQ u v α)) by push_cast; ring, im_ofReal_mul,
      add_im, log_im, log_im, log_im]; ring
  have hlog : log (grafW u v α) = log u + X := by
    rw [grafW, ← hX]
    nth_rewrite 1 [← Complex.exp_log hu]
    rw [← Complex.exp_add]
    exact Complex.log_exp (by rw [him]; exact harg.1) (by rw [him]; exact harg.2)
  have h2v : (1 / 2 * v) ^ ν = (2 ^ ν)⁻¹ * v ^ ν := by
    rw [show (1 / 2 : ℂ) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; norm_num,
      ofReal_pos_mul_cpow (by norm_num), ofReal_inv, inv_cpow _ _ (by
        rw [arg_ofReal_of_nonneg two_pos.le]; exact Real.pi_pos.ne)]
    push_cast; rfl
  have n1 : v ^ ν ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; push Not; intro h3; exact absurd h3 hv
  have n2 : (2 : ℂ) ^ ν ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; push Not; intro h3; exact absurd h3 two_ne_zero
  convert h1 using 1
  · funext k
    have e : besselJ (ν + k) v = (2 ^ ν)⁻¹ * v ^ ν * (1 / 2 * v) ^ k * besselE (ν + k) v := by
      rw [besselJ_eq_mul_besselE, cpow_add _ _ (mul_ne_zero (by norm_num) hv), cpow_natCast, h2v]
    rw [e, gegT, gegQ]
    field_simp
  · rw [← graf_log h harg, gegLam, ← hX, cpow_def_of_ne_zero hw0, hlog, cpow_def_of_ne_zero hu,
      div_eq_mul_inv, ← Complex.exp_neg, ← Complex.exp_neg, ← mul_assoc, ← Complex.exp_add, mul_comm]
    congr 2; ring

/-- 10.23.8 for `ℜu > 0`. -/
theorem dlmf_10_23_8_of_re_pos (A B : ℂ) {ν : ℂ} (hν : ∀ n : ℕ, ν ≠ -n) {u v α : ℂ}
    (h : GrafCond u v α) (hv : v ≠ 0) (hu : 0 < u.re) :
    HasSum (fun k : ℕ => 2 ^ ν * Gamma ν * ((ν + k) * (cylinderC A B (ν + k) u / u ^ ν) *
      (besselJ (ν + k) v / v ^ ν) * gegC ν k (cos α)))
      (cylinderC A B ν (grafW u v α) / grafW u v α ^ ν) :=
  dlmf_10_23_8 A B hν h hv (graf_arg_of_re_pos h hu)

/-! ### `𝒞 = J` -/

theorem besselE_rec (μ u : ℂ) :
    besselE μ u + 1 / 4 * u ^ 2 * besselE (μ + 2) u = (μ + 1) * besselE (μ + 1) u := by
  by_cases hu : u = 0
  · subst hu
    rw [besselE_zero, besselE_zero, besselE_zero]
    have := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (μ + 1)
    rw [this]; ring
  · have h2 : 1 / 2 * u ≠ 0 := mul_ne_zero (by norm_num) hu
    have hp : (1 / 2 * u) ^ μ ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]; push Not; intro h3; exact absurd h3 h2
    have h := besselJ_rec (μ + 1) hu
    rw [add_sub_cancel_right, besselJ_eq_mul_besselE, besselJ_eq_mul_besselE, besselJ_eq_mul_besselE,
      show μ + 1 + 1 = μ + ((2 : ℕ) : ℂ) by push_cast; ring, cpow_add μ 1 h2, cpow_add μ _ h2, cpow_one,
      cpow_natCast] at h
    push_cast at h
    refine mul_left_cancel₀ hp ?_
    have e : 2 * (μ + 1) / u * ((1 / 2 * u) ^ μ * (1 / 2 * u) * besselE (μ + 1) u) =
        (1 / 2 * u) ^ μ * ((μ + 1) * besselE (μ + 1) u) := by field_simp
    rw [e] at h
    linear_combination h

noncomputable def gegQJ (ν u v : ℂ) (k : ℕ) : ℂ := (1 / 4 * (u * v)) ^ k * besselE (ν + k) u

theorem gegQJ_grow {ν : ℂ} (hν : NonPole ν) (u v : ℂ) : GegGrow (gegQJ ν u v) 0 := by
  obtain ⟨C, hC0, hC⟩ := exists_besselE_order_bound hν u one_lt_two
  refine gegGrow_of_geom (X := ‖1 / 4 * (u * v)‖ * 2) hC0 (by positivity) fun k => ?_
  have h1 := hC k
  have h2 : C * 2 ^ k / (k ! : ℝ) ≤ C * 2 ^ k :=
    div_le_self (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k))
  rw [gegQJ, norm_mul, norm_pow, mul_pow]
  calc _ ≤ ‖1 / 4 * (u * v)‖ ^ k * (C * 2 ^ k) := by gcongr; exact h1.trans h2
    _ = _ := by ring

theorem gegS_J_zero {ν : ℂ} (hν : NonPole ν) (u v : ℂ) :
    Gamma ν * gegS ν v (gegQJ ν u v) 0 = pseries (besselC ν) (1 / 4 * (u ^ 2 + v ^ 2)) := by
  set e : ℕ → ℂ := fun n => besselE (ν + n) u with he
  set r : ℕ → ℂ := fun m => (1 / 4 * u ^ 2) ^ m * e (2 * m) with hr
  have hqr : ∀ m, gegQJ ν u v (2 * m) = (1 / 4 * v ^ 2) ^ m * r m := fun m => by
    simp only [hr, he, gegQJ]
    have e2 : (1 / 4 * (u * v)) ^ (2 * m) = (1 / 4 * v ^ 2) ^ m * (1 / 4 * u ^ 2) ^ m := by
      rw [← mul_pow, pow_mul]; congr 1; ring
    rw [e2]; ring
  have hrec : ∀ n : ℕ, e n + 1 / 4 * u ^ 2 * e (n + 2) = (ν + n + 1) * e (n + 1) := fun n => by
    have h1 := besselE_rec (ν + n) u
    simp only [he]
    rw [show ν + ((n + 2 : ℕ) : ℂ) = ν + n + 2 by push_cast; ring,
      show ν + ((n + 1 : ℕ) : ℂ) = ν + n + 1 by push_cast; ring]
    exact h1
  obtain ⟨M, hM0, hM⟩ := gegQJ_grow hν u v (1 / 2) (by norm_num)
  obtain ⟨T, h1, h2⟩ := geg_zero_core hν v (r := r) (θ := 1 / 2) hM0 (by norm_num)
    (by norm_num) fun m => by
    rw [← hqr]; exact hM (2 * m)
  rw [gegS_zero hν v hqr h1]
  refine h2.unique ?_
  set R := ‖1 / 4 * v ^ 2‖ + 1
  have h3 := (ladder_taylor (F := fun k => pseries (besselC (ν + k))) (c := -1) (z₀ := 1 / 4 * u ^ 2)
    (R := R) fun k z _ => by
      refine (hasDerivAt_pseries_besselC (ν + k) z).congr_deriv ?_
      rw [Nat.cast_succ, add_assoc]; ring).1 (1 / 4 * (u ^ 2 + v ^ 2)) (by
        rw [mem_ball_iff_norm, show 1 / 4 * (u ^ 2 + v ^ 2) - 1 / 4 * u ^ 2 = 1 / 4 * v ^ 2 by ring]
        exact lt_add_one _)
  simp only [Nat.cast_zero, add_zero] at h3
  refine h3.congr_fun fun n => ?_
  rw [geg_finite (1 / 4 * u ^ 2) n hν hrec, show 1 / 4 * (u ^ 2 + v ^ 2) - 1 / 4 * u ^ 2 =
    1 / 4 * v ^ 2 by ring, neg_pow (1 / 4 * v ^ 2)]
  simp only [he, besselE, pseries]; ring

/-- 10.23.8 for `𝒞 = J` with the powers divided out: `J_ν(w) = (½w)^νE_ν(w)`,
`E_ν(w) = Γ(ν)∑ (ν+k)(¼uv)^kE_{ν+k}(u)E_{ν+k}(v)C^{(ν)}_k(cos α)` for all `u, v, α`. -/
theorem geg_addE {ν : ℂ} (hν : NonPole ν) (u v α : ℂ) :
    HasSum (fun k => Gamma ν * gegT ν v (gegQJ ν u v) (cos α) k)
      (pseries (besselC ν) (1 / 4 * (u ^ 2 + v ^ 2 - 2 * u * v * cos α))) := by
  set τ : ℂ → ℂ := fun x => 1 / 4 * (u ^ 2 + v ^ 2 - 2 * u * v * x) with hτ
  have hE : ∀ μ, Differentiable ℂ (pseries (besselC μ)) := fun μ z =>
    (hasDerivAt_pseries_besselC μ z).differentiableAt
  refine geg_master hν v le_rfl (gegQJ_grow hν u v) one_pos (by norm_num)
    (H := |α.im| + 1) (by norm_num)
    (L := fun j x => (1 / 4 * (u * v)) ^ j * pseries (besselC (ν + j)) (τ x))
    (Lam := fun α => pseries (besselC ν) (1 / 4 * (u ^ 2 + v ^ 2 - 2 * u * v * cos α)))
    (fun j x _ => ?_) (fun j => ?_) ?_ (fun β _ _ => ?_) (lt_add_one _)
  · have h1 : HasDerivAt τ (-(1 / 2 * (u * v))) x := by
      have h2 := (((hasDerivAt_id x).const_mul (2 * u * v)).const_sub (u ^ 2 + v ^ 2)).const_mul
        (1 / 4 : ℂ)
      refine h2.congr_deriv ?_
      ring
    refine (((hasDerivAt_pseries_besselC (ν + j) (τ x)).comp x h1).const_mul
      ((1 / 4 * (u * v)) ^ j)).congr_deriv ?_
    rw [pow_succ, Nat.cast_succ, add_assoc]; ring
  · have e : (fun k => gegQJ ν u v (k + j)) = fun k => (1 / 4 * (u * v)) ^ j * gegQJ (ν + j) u v k :=
      funext fun k => by
        rw [gegQJ, gegQJ, pow_add, show ν + ((k + j : ℕ) : ℂ) = ν + j + k by push_cast; ring]; ring
    rw [e, gegS_smul]
    simp only [hτ, mul_zero, sub_zero]
    rw [← gegS_J_zero (hν.add j)]; ring
  · exact ((hE ν).comp (by fun_prop)).differentiableOn
  · simp only [pow_zero, one_mul, Nat.cast_zero, add_zero, hτ]

theorem half_cpow_div {z : ℂ} (hz : z ≠ 0) (ν : ℂ) : besselJ ν z / z ^ ν = (2 ^ ν)⁻¹ * besselE ν z := by
  have h2v : (1 / 2 * z) ^ ν = (2 ^ ν)⁻¹ * z ^ ν := by
    rw [show (1 / 2 : ℂ) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; norm_num,
      ofReal_pos_mul_cpow (by norm_num), ofReal_inv, inv_cpow _ _ (by
        rw [arg_ofReal_of_nonneg two_pos.le]; exact Real.pi_pos.ne)]
    push_cast; rfl
  have n1 : z ^ ν ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; push Not; intro h3; exact absurd h3 hz
  rw [besselJ_eq_mul_besselE, h2v]; field_simp

/-- **DLMF 10.23.8** for `𝒞 = J`: no restriction on `u, v ≠ 0` and `α`, and any `w ≠ 0` with
`w² = u² + v² − 2uv cos α`. -/
theorem dlmf_10_23_8_J {ν : ℂ} (hν : ∀ n : ℕ, ν ≠ -n) {u v w α : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hw : w ≠ 0) (hw2 : w ^ 2 = u ^ 2 + v ^ 2 - 2 * u * v * cos α) :
    HasSum (fun k : ℕ => 2 ^ ν * Gamma ν * ((ν + k) * (besselJ (ν + k) u / u ^ ν) *
      (besselJ (ν + k) v / v ^ ν) * gegC ν k (cos α))) (besselJ ν w / w ^ ν) := by
  have h1 := (geg_addE hν u v α).mul_left (2 ^ ν)⁻¹
  have n2 : (2 : ℂ) ^ ν ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; push Not; intro h3; exact absurd h3 two_ne_zero
  have key : ∀ {z : ℂ}, z ≠ 0 → ∀ k : ℕ, besselJ (ν + k) z / z ^ ν =
      (2 ^ ν)⁻¹ * (1 / 2 * z) ^ k * besselE (ν + k) z := fun {z} hz k => by
    have h3 := half_cpow_div hz (ν + k)
    have h4 : z ^ (ν + k) = z ^ ν * z ^ k := by rw [cpow_add _ _ hz, cpow_natCast]
    have h5 : (2 : ℂ) ^ (ν + k) = 2 ^ ν * 2 ^ k := by rw [cpow_add _ _ two_ne_zero, cpow_natCast]
    have n1 : z ^ ν ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]; push Not; intro h3; exact absurd h3 hz
    have n3 : z ^ k ≠ 0 := pow_ne_zero _ hz
    rw [h4, h5, div_eq_iff (mul_ne_zero n1 n3)] at h3
    rw [h3, mul_pow, one_div, inv_pow]
    field_simp
  convert h1 using 1
  · funext k
    have e : (1 / 4 * (u * v)) ^ k = (1 / 2 * u) ^ k * (1 / 2 * v) ^ k := by
      rw [← mul_pow]; congr 1; ring
    rw [key hu, key hv, gegT, gegQJ, e]
    field_simp
  · rw [half_cpow_div hw, ← hw2]; rfl

/-! ### DLMF 10.23.9 and 10.23.15 -/

theorem plane_zero {ν : ℂ} (hν : NonPole ν) (v : ℂ) :
    HasSum (fun m : ℕ => (ν + 2 * m) * Gamma (ν + m) / (m ! : ℂ) *
        ((-(1 / 4 * v ^ 2)) ^ m * (-1) ^ m) * besselE (ν + 2 * m) v) 1 := by
  obtain ⟨M, hM0, hM⟩ := gegGrow_of_geom (q := fun k => (1 / 2 * v) ^ k) (B := 1) zero_le_one
    (norm_nonneg (1 / 2 * v)) (fun k => by rw [norm_pow, one_mul]) (1 / 2) (by norm_num)
  obtain ⟨T, h1, h2⟩ := geg_zero_core hν v (r := fun m => (-1) ^ m) hM0 (θ := 1 / 2) (by norm_num)
    (by norm_num) fun m => by
      have h3 := hM (2 * m)
      have e : ‖(1 / 4 * v ^ 2) ^ m * (-1) ^ m‖ = ‖(1 / 2 * v) ^ (2 * m)‖ := by
        rw [norm_mul, norm_pow (-1 : ℂ), norm_neg, norm_one, one_pow, mul_one, pow_mul]
        congr 2; ring
      rw [e]; exact h3
  have hT : T = 1 := by
    refine h2.unique ?_
    have h3 := hasSum_ite_eq (0 : ℕ) (1 : ℂ)
    refine h3.congr_fun fun n => ?_
    rw [geg_finite_alt hν n]
    split_ifs with hn
    · rw [hn]; simp
    · rw [mul_zero]
  rwa [hT] at h1

/-- **DLMF 10.23.15**, `ν ≠ 0, −1, −2, …`: `(½z)^ν = ∑_{k≥0} (ν+2k)Γ(ν+k)/k!·J_{ν+2k}(z)`. -/
theorem dlmf_10_23_15 {ν : ℂ} (hν : ∀ n : ℕ, ν ≠ -n) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => (ν + 2 * k) * Gamma (ν + k) / (k ! : ℂ) * besselJ (ν + 2 * k) z)
      ((1 / 2 * z) ^ ν) := by
  have h := (plane_zero hν z).mul_left ((1 / 2 * z) ^ ν)
  rw [mul_one] at h
  refine h.congr_fun fun k => ?_
  have e : (-(1 / 4 * z ^ 2)) ^ k * (-1) ^ k = (1 / 2 * z) ^ (2 * k) := by
    rw [← mul_pow, pow_mul]; congr 1; ring
  rw [e, besselJ_eq_mul_besselE, show ν + 2 * (k : ℂ) = ν + ((2 * k : ℕ) : ℂ) by push_cast; ring,
    cpow_add _ _ (mul_ne_zero (by norm_num) hz), cpow_natCast]
  ring

/-- **DLMF 10.23.9**, `ν ≠ 0, −1, …`:
`e^{iv cos α} = Γ(ν)/(½v)^ν·∑_{k≥0} (ν+k)i^kJ_{ν+k}(v)C^{(ν)}_k(cos α)`. -/
theorem dlmf_10_23_9 {ν : ℂ} (hν : ∀ n : ℕ, ν ≠ -n) {v : ℂ} (hv : v ≠ 0) (α : ℂ) :
    HasSum (fun k : ℕ => Gamma ν / (1 / 2 * v) ^ ν *
      ((ν + k) * I ^ k * besselJ (ν + k) v * gegC ν k (cos α))) (cexp (I * v * cos α)) := by
  have hν' : NonPole ν := hν
  have hq : GegGrow (fun k => (1 / 2 * (I * v)) ^ k) 0 :=
    gegGrow_of_geom (B := 1) zero_le_one (norm_nonneg (1 / 2 * (I * v)))
      fun k => by rw [norm_pow, one_mul]
  have hzero : ∀ {μ : ℂ}, NonPole μ → Gamma μ * gegS μ v (fun k => (1 / 2 * (I * v)) ^ k) 0 = 1 :=
    fun {μ} hμ => gegS_zero hμ v (r := fun m => (-1) ^ m) (fun m => by
      rw [pow_mul, ← mul_pow]; congr 1; linear_combination (1 / 4 * v ^ 2) * I_sq) (plane_zero hμ v)
  have h := geg_master hν' v le_rfl hq one_pos (by norm_num) (H := |α.im| + 1) (by norm_num)
    (L := fun j x => (1 / 2 * (I * v)) ^ j * cexp (I * v * x)) (Lam := fun α => cexp (I * v * cos α))
    (fun j x _ => by
      have h1 : HasDerivAt (fun x : ℂ => I * v * x) (I * v) x := by
        simpa using (hasDerivAt_id x).const_mul (I * v)
      refine (h1.cexp.const_mul ((1 / 2 * (I * v)) ^ j)).congr_deriv ?_
      rw [pow_succ]; ring)
    (fun j => by
      have e : (fun k : ℕ => (1 / 2 * (I * v)) ^ (k + j)) =
          fun k => (1 / 2 * (I * v)) ^ j * (1 / 2 * (I * v)) ^ k := funext fun k => by
        rw [pow_add, mul_comm]
      rw [e, gegS_smul, mul_zero, Complex.exp_zero]
      linear_combination (-((1 / 2 * (I * v)) ^ j)) * hzero (hν'.add j))
    (by fun_prop) (fun β _ _ => by simp) (lt_add_one _)
  have hv2 : 1 / 2 * v ≠ 0 := mul_ne_zero (by norm_num) hv
  have hp : (1 / 2 * v) ^ ν ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; push Not; intro h3; exact absurd h3 hv2
  refine h.congr_fun fun k => ?_
  have e3 : (1 / 2 * (I * v)) ^ k = I ^ k * (1 / 2 * v) ^ k := by
    rw [← mul_pow]; congr 1; ring
  rw [gegT, besselJ_eq_mul_besselE, cpow_add _ _ hv2, cpow_natCast, e3]
  generalize (1 / 2 * v) ^ ν = P at *
  generalize (1 / 2 * v) ^ k = Q
  field_simp

end Azurite.DLMF
