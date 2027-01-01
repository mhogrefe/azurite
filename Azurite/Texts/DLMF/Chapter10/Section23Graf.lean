/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section23Neumann

@[expose] public section

/-!
# DLMF §10.23(ii): Graf's addition theorem, 10.23.6 and 10.23.7

With `p = ve^{iα}/u`, `q = ve^{−iα}/u`, the branches of 10.23.6 are `w = u(1 − p)^{1/2}(1 − q)^{1/2}` and
`χ = (2i)^{−1}(ln(1 − q) − ln(1 − p))`; `we^{iχ} = u(1 − q)`, `we^{−iχ} = u(1 − p)`. Applying the two ladders
of 10.23.1 in `1 − p` and `1 − q` gives `𝒞_ν(w)e^{iνχ}` as the double series
`∑ (½ve^{iα})^j(−½ve^{−iα})^i/(j!i!)·𝒞_{ν+j−i}(u)`, and grouping by `j − i = k` gives
`∑_k 𝒞_{ν+k}(u)J_k(v)e^{ikα}` (`graf_exp`). For `𝒞 = J` of integer order both sides are the Laurent
coefficients of `e^{½w(τ − 1/τ)}`, `τ = te^{iχ}` (`graf_J_exp`), without restriction.
-/

open Complex Filter Topology Set Metric MeasureTheory
open scoped Real Nat ComplexConjugate

namespace Azurite.DLMF

/-! ### The double series -/

theorem graf_core {a : ℤ → ℂ} {x y v : ℂ} (_hxy : x * y = -(1 / 4 * v ^ 2)) {r B : ℝ} (hr : 0 < r)
    (hB : 0 ≤ B) (ha : ∀ p : ℤ, ‖a p‖ ≤ B * (p.natAbs ! : ℝ) * r ^ p.natAbs) (hx : ‖x‖ * r < 1)
    (hy : ‖y‖ * r < 1) :
    Summable (fun q : ℕ × ℕ => x ^ q.1 / (q.1 ! : ℂ) * (y ^ q.2 / (q.2 ! : ℂ)) * a ((q.1 : ℤ) - q.2)) := by
  rw [← genEquiv.summable_iff]
  set s := max (‖x‖ * r) (‖y‖ * r) with hs
  have hs0 : 0 ≤ s := le_max_of_le_left (by positivity)
  have hs1 : s < 1 := max_lt hx hy
  have s1 : Summable fun m : ℤ => s ^ m.natAbs :=
    summable_int_iff_summable_nat_and_neg.2 ⟨by
      simpa using summable_geometric_of_lt_one hs0 hs1, by
      simpa using summable_geometric_of_lt_one hs0 hs1⟩
  have s2 : Summable fun k : ℕ => (‖x‖ * ‖y‖) ^ k / (k ! : ℝ) := Real.summable_pow_div_factorial _
  refine Summable.of_norm_bounded ((s1.mul_of_nonneg s2 (fun _ => by positivity)
    (fun _ => by positivity)).mul_left B) fun p => ?_
  obtain ⟨m, k⟩ := p
  have key : ∀ (X Y : ℝ) (p : ℕ), 0 ≤ X → 0 ≤ Y → X * r ≤ s →
      X ^ (k + p) / ((k + p)! : ℝ) * (Y ^ k / (k ! : ℝ)) * (B * (p ! : ℝ) * r ^ p) ≤
        B * (s ^ p * ((X * Y) ^ k / (k ! : ℝ))) := fun X Y p hX hY hXs => by
    have hf : (p ! : ℝ) / ((k + p)! : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.factorial_le (Nat.le_add_left p k)
    calc _ = B * ((X * r) ^ p * ((X * Y) ^ k / (k ! : ℝ))) * ((p ! : ℝ) / ((k + p)! : ℝ)) := by
          rw [pow_add, mul_pow, mul_pow]; ring
      _ ≤ B * ((X * r) ^ p * ((X * Y) ^ k / (k ! : ℝ))) := mul_le_of_le_one_right (by positivity) hf
      _ ≤ _ := by gcongr
  obtain ⟨p, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · have h1 := ha p
    simp only [Int.natAbs_natCast] at h1
    simp only [Function.comp_apply, genEquiv, Equiv.coe_fn_mk, Int.toNat_natCast,
      Int.toNat_neg_natCast, add_zero, Int.natAbs_natCast]
    rw [show (((k + p : ℕ) : ℤ) - (k : ℕ)) = p by push_cast; ring, norm_mul, norm_mul, norm_div,
      norm_div, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
      (key ‖x‖ ‖y‖ p (norm_nonneg _) (norm_nonneg _) (le_max_left _ _))
  · have h1 := ha (-p)
    simp only [Int.natAbs_neg, Int.natAbs_natCast] at h1
    simp only [Function.comp_apply, genEquiv, Equiv.coe_fn_mk, Int.toNat_natCast,
      Int.toNat_neg_natCast, add_zero, neg_neg, Int.natAbs_neg, Int.natAbs_natCast]
    rw [show ((k : ℕ) : ℤ) - ((k + p : ℕ) : ℤ) = -p by push_cast; ring, norm_mul, norm_mul, norm_div,
      norm_div, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast,
      mul_comm (‖x‖ ^ k / _), mul_comm ‖x‖ ‖y‖]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
      (key ‖y‖ ‖x‖ p (norm_nonneg _) (norm_nonneg _) (le_max_right _ _))

/-- Grouping by `j − i = k`, with `x = ½ve^{iα}`, `y = −½ve^{−iα}`. -/
theorem graf_fiber {a : ℤ → ℂ} {v α T : ℂ}
    (h : HasSum (fun q : ℕ × ℕ => (1 / 2 * v * cexp (I * α)) ^ q.1 / (q.1 ! : ℂ) *
      ((-(1 / 2 * v * cexp (-(I * α)))) ^ q.2 / (q.2 ! : ℂ)) * a ((q.1 : ℤ) - q.2)) T) :
    HasSum (fun k : ℤ => a k * besselJ k v * cexp (I * (k * α))) T := by
  have hE : cexp (I * α) * cexp (-(I * α)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hxy : 1 / 2 * v * cexp (I * α) * -(1 / 2 * v * cexp (-(I * α))) = -(1 / 4 * v ^ 2) := by
    linear_combination (-(1 / 4) * v ^ 2) * hE
  rw [← genEquiv.hasSum_iff] at h
  refine h.prod_fiberwise fun m => ?_
  obtain ⟨p, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · have h2 := (hasSum_fiber p hxy).mul_right (a (p : ℤ))
    convert h2 using 1
    · funext k
      simp only [genEquiv, Equiv.coe_fn_mk, Function.comp_apply, Int.toNat_natCast,
        Int.toNat_neg_natCast, add_zero]
      rw [show (((k + p : ℕ) : ℤ) - (k : ℕ)) = p by push_cast; ring]
    · have e : cexp (I * ((p : ℤ) * α)) = cexp (I * α) ^ p := by
        rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
      rw [e]; push_cast; rw [besselJ_nat_eq, mul_pow (1 / 2 * v)]; ring
  · have h2 := (hasSum_fiber p (show -(1 / 2 * v * cexp (-(I * α))) * (1 / 2 * v * cexp (I * α)) =
        -(1 / 4 * v ^ 2) by rw [mul_comm]; exact hxy)).mul_right (a (-(p : ℤ)))
    convert h2 using 1
    · funext k
      simp only [genEquiv, Equiv.coe_fn_mk, Function.comp_apply, Int.toNat_natCast,
        Int.toNat_neg_natCast, add_zero, neg_neg]
      rw [show ((k : ℕ) : ℤ) - ((k + p : ℕ) : ℤ) = -p by push_cast; ring]; ring
    · have hn := besselJ_neg_int p v
      have e : cexp (I * (((-(p : ℤ) : ℤ) : ℂ) * α)) = cexp (-(I * α)) ^ p := by
        rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
      rw [e]; push_cast at hn ⊢
      rw [hn, besselJ_nat_eq, neg_pow (1 / 2 * v * _), mul_pow (1 / 2 * v), zpow_natCast]; ring

/-! ### DLMF 10.23.6 -/

noncomputable def grafP (u v α : ℂ) : ℂ := 1 - v * cexp (I * α) / u
noncomputable def grafQ (u v α : ℂ) : ℂ := 1 - v * cexp (-(I * α)) / u

/-- `w` of 10.23.6: the branch with `w → u` as `v → 0`. -/
noncomputable def grafW (u v α : ℂ) : ℂ :=
  u * cexp ((log (grafP u v α) + log (grafQ u v α)) / 2)

/-- `χ` of 10.23.6: the branch with `χ → 0` as `v → 0`. -/
noncomputable def grafChi (u v α : ℂ) : ℂ := (log (grafQ u v α) - log (grafP u v α)) / (2 * I)

/-- The condition `|ve^{±iα}| < |u|`. -/
def GrafCond (u v α : ℂ) : Prop := ‖v * cexp (I * α)‖ < ‖u‖ ∧ ‖v * cexp (-(I * α))‖ < ‖u‖

theorem GrafCond.ne {u v α : ℂ} (h : GrafCond u v α) : u ≠ 0 :=
  norm_pos_iff.1 ((norm_nonneg _).trans_lt h.1)

theorem graf_mem {u z : ℂ} (h : ‖z‖ < ‖u‖) : 1 - z / u ∈ ball (1 : ℂ) 1 := by
  have hu : 0 < ‖u‖ := (norm_nonneg _).trans_lt h
  rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg, norm_div, div_lt_one hu]; exact h

theorem GrafCond.mem {u v α : ℂ} (h : GrafCond u v α) :
    grafP u v α ∈ ball (1 : ℂ) 1 ∧ grafQ u v α ∈ ball (1 : ℂ) 1 := ⟨graf_mem h.1, graf_mem h.2⟩

theorem exp_I_grafChi (u v α : ℂ) : I * grafChi u v α =
    (log (grafQ u v α) - log (grafP u v α)) / 2 := by
  rw [grafChi]; have := I_ne_zero; field_simp

/-- `we^{iχ} = u − ve^{−iα}`, `we^{−iχ} = u − ve^{iα}`. -/
theorem grafW_mul_exp {u v α : ℂ} (h : GrafCond u v α) :
    grafW u v α * cexp (I * grafChi u v α) = u - v * cexp (-(I * α)) ∧
      grafW u v α * cexp (-(I * grafChi u v α)) = u - v * cexp (I * α) := by
  have hu := h.ne
  have hp := slitPlane_ne_zero (ball_one_slit h.mem.1)
  have hq := slitPlane_ne_zero (ball_one_slit h.mem.2)
  rw [exp_I_grafChi, grafW]
  constructor
  · rw [mul_assoc, ← Complex.exp_add, show (log (grafP u v α) + log (grafQ u v α)) / 2 +
      (log (grafQ u v α) - log (grafP u v α)) / 2 = log (grafQ u v α) by ring, Complex.exp_log hq,
      grafQ]
    field_simp
  · rw [mul_assoc, ← Complex.exp_add, show (log (grafP u v α) + log (grafQ u v α)) / 2 +
      -((log (grafQ u v α) - log (grafP u v α)) / 2) = log (grafP u v α) by ring, Complex.exp_log hp,
      grafP]
    field_simp

/-- **DLMF 10.23.6**: `w² = u² + v² − 2uv cos α`, `u − v cos α = w cos χ`, `v sin α = w sin χ`. -/
theorem dlmf_10_23_6 {u v α : ℂ} (h : GrafCond u v α) :
    grafW u v α ^ 2 = u ^ 2 + v ^ 2 - 2 * u * v * cos α ∧
      u - v * cos α = grafW u v α * cos (grafChi u v α) ∧
      v * sin α = grafW u v α * sin (grafChi u v α) := by
  obtain ⟨h1, h2⟩ := grafW_mul_exp h
  have hE : cexp (I * α) * cexp (-(I * α)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hE' : cexp (I * grafChi u v α) * cexp (-(I * grafChi u v α)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hc : ∀ z : ℂ, cos z = (cexp (I * z) + cexp (-(I * z))) / 2 := fun z => by
    rw [Complex.cos, neg_mul, mul_comm z I]
  have hs : ∀ z : ℂ, sin z = (cexp (-(I * z)) - cexp (I * z)) * I / 2 := fun z => by
    rw [Complex.sin, neg_mul, mul_comm z I]
  refine ⟨?_, ?_, ?_⟩
  · rw [hc α]
    linear_combination (-(grafW u v α) ^ 2) * hE' +
      (grafW u v α * cexp (-(I * grafChi u v α))) * h1 + (u - v * cexp (-(I * α))) * h2 + v ^ 2 * hE
  · rw [hc α, hc (grafChi u v α)]; linear_combination (-1 / 2 : ℂ) * h1 - 1 / 2 * h2
  · rw [hs α, hs (grafChi u v α)]; linear_combination (I / 2) * h1 - I / 2 * h2

/-- The branches are continuous in `v` where `|ve^{±iα}| < |u|`, with `w = u`, `χ = 0` at `v = 0`. -/
theorem grafW_continuous {u v α : ℂ} (h : GrafCond u v α) :
    ContinuousAt (fun v => grafW u v α) v ∧ ContinuousAt (fun v => grafChi u v α) v := by
  have hP : ContinuousAt (fun v => log (grafP u v α)) v :=
    ContinuousAt.clog (by unfold grafP; fun_prop) (ball_one_slit h.mem.1)
  have hQ : ContinuousAt (fun v => log (grafQ u v α)) v :=
    ContinuousAt.clog (by unfold grafQ; fun_prop) (ball_one_slit h.mem.2)
  exact ⟨continuousAt_const.mul (((hP.add hQ).div_const 2).cexp), (hQ.sub hP).div_const _⟩

theorem grafW_zero (u α : ℂ) : grafW u 0 α = u ∧ grafChi u 0 α = 0 := by
  simp [grafW, grafChi, grafP, grafQ]

/-- For `0 < v < u` and `0 ≤ α ≤ π`, `w` and `χ` are real and nonnegative. -/
theorem grafW_real {u v α : ℝ} (hv : 0 < v) (huv : v < u) (h0 : 0 ≤ α) (h1 : α ≤ π) :
    ∃ w χ : ℝ, 0 < w ∧ 0 ≤ χ ∧ grafW u v α = w ∧ grafChi u v α = χ := by
  have hu : 0 < u := hv.trans huv
  have n1 : ∀ s : ℝ, ‖(v : ℂ) * cexp (I * s)‖ = v := fun s => by
    rw [norm_mul, mul_comm I, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hv.le]
  have n2 : ‖(u : ℂ)‖ = u := by rw [norm_real, Real.norm_of_nonneg hu.le]
  have hc : GrafCond u v α := by
    refine ⟨by rw [n1, n2]; exact huv, ?_⟩
    have := n1 (-α)
    rw [show I * ((-α : ℝ) : ℂ) = -(I * α) by push_cast; ring] at this
    rw [this, n2]; exact huv
  have hconj : grafP u v α = conj (grafQ u v α) := by
    rw [grafP, grafQ, map_sub, map_div₀, map_mul, ← Complex.exp_conj, map_neg, map_mul, conj_I,
      conj_ofReal, conj_ofReal, conj_ofReal, map_one, neg_mul, neg_neg]
  have hQs := ball_one_slit hc.mem.2
  have hlog : log (grafP u v α) = conj (log (grafQ u v α)) := by
    rw [hconj, Complex.log_conj _ (slitPlane_arg_ne_pi hQs)]
  set L := log (grafQ u v α) with hL
  refine ⟨u * Real.exp L.re, L.im, by positivity, ?_, ?_, ?_⟩
  · rw [hL, log_im, arg_nonneg_iff, grafQ]
    have e : (v : ℂ) * cexp (-(I * α)) / u = ((v / u : ℝ) : ℂ) * cexp (((-α : ℝ) : ℂ) * I) := by
      push_cast; rw [show -(I * (α : ℂ)) = -α * I by ring]; ring
    rw [e, sub_im, one_im, im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_neg]
    have := Real.sin_nonneg_of_nonneg_of_le_pi h0 h1
    have : 0 ≤ v / u * Real.sin α := by positivity
    linarith
  · rw [grafW, hlog, ← hL, add_comm, add_conj]; push_cast; congr 2; ring
  · rw [grafChi, hlog, ← hL, sub_conj]
    have := I_ne_zero; push_cast; field_simp

/-! ### DLMF 10.23.7 -/

/-- Graf's theorem in exponential form, on the logarithmic surface:
`𝒞_ν(w)e^{iνχ} = ∑_{k∈ℤ} 𝒞_{ν+k}(u)J_k(v)e^{ikα}`. -/
theorem graf_expL (A B ν : ℂ) {u v α : ℂ} (h : GrafCond u v α) :
    HasSum (fun k : ℤ => cylinderC A B (ν + k) u * besselJ k v * cexp (I * (k * α)))
      (cylL A B ν (log u + (log (grafP u v α) + log (grafQ u v α)) / 2) *
        cexp (I * (ν * grafChi u v α))) := by
  have hu := h.ne
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
  obtain ⟨hP, hQ⟩ := h.mem
  set x := 1 / 2 * v * cexp (I * α) with hx
  set y := -(1 / 2 * v * cexp (-(I * α))) with hy
  -- the inner sums, over `i`
  have hin : ∀ j : ℕ, HasSum (fun i : ℕ => y ^ i / (i ! : ℂ) *
      cylinderC A B (ν + (((j : ℤ) - i : ℤ) : ℂ)) u) (multG' A B (ν + j) (log u) (grafQ u v α)) :=
    fun j => by
      have h1 := (ladder_taylor (F := fun k => multG' A B (ν + j - k) (log u))
        (multG_ladder A B (ν + j) hu).2).1 _ hQ
      simp only [Nat.cast_zero, sub_zero, (multG_one A B _ hu).2] at h1
      refine h1.congr_fun fun i => ?_
      have e : grafQ u v α - 1 = -(v * cexp (-(I * α)) / u) := by rw [grafQ]; ring
      have e2 : y ^ i = (grafQ u v α - 1) ^ i * (u / 2) ^ i := by
        rw [← mul_pow, e, hy]; congr 1; field_simp
      rw [e2, show ν + (((j : ℤ) - i : ℤ) : ℂ) = ν + j - i by push_cast; ring]; ring
  -- the outer sum, over `j`
  set s := log (grafQ u v α) / 2 with hs
  have hout : HasSum (fun j : ℕ => x ^ j / (j ! : ℂ) * multG' A B (ν + j) (log u) (grafQ u v α))
      (cylL A B ν (log u + (log (grafP u v α) + log (grafQ u v α)) / 2) *
        cexp (I * (ν * grafChi u v α))) := by
    have hw0 := Complex.exp_ne_zero (log u + s)
    have hlad : ∀ k : ℕ, ∀ t ∈ ball (1 : ℂ) 1, HasDerivAt (multG A B (ν + k) (log u + s))
        (-(cexp (log u + s) / 2) * multG A B (ν + (k + 1 : ℕ)) (log u + s) t) t := fun k t ht => by
      have h := (hasDerivAt_multG A B (ν + k) (log u + s) ht).1
      rwa [add_assoc, ← Nat.cast_succ] at h
    have h1 := ((ladder_taylor (F := fun k => multG A B (ν + k) (log u + s)) hlad).1 _
      hP).mul_left (cexp (ν * s))
    convert h1 using 1
    · funext j
      have e : grafP u v α - 1 = -(v * cexp (I * α) / u) := by rw [grafP]; ring
      have e2 : x ^ j * cexp s ^ j = (grafP u v α - 1) ^ j * (-(cexp (log u + s) / 2)) ^ j := by
        rw [← mul_pow, ← mul_pow, e, hx, Complex.exp_add, Complex.exp_log hu]; congr 1; field_simp
      have e3 : cexp ((ν + j) * s) = cexp (ν * s) * cexp s ^ j := by
        rw [← Complex.exp_natCast_mul, ← Complex.exp_add]; congr 1; ring
      rw [multG', multG, ← hs, e3]
      simp only [log_one, zero_div, mul_zero, neg_zero, Complex.exp_zero, one_mul, add_zero]
      linear_combination (cexp (ν * s) * cylL A B (ν + j) (log u + s) / (j ! : ℂ)) * e2
    · simp only [Nat.cast_zero, add_zero, multG]
      have e4 : I * (ν * grafChi u v α) = ν * (I * grafChi u v α) := by ring
      rw [e4, exp_I_grafChi, show log u + s + log (grafP u v α) / 2 =
        log u + (log (grafP u v α) + log (grafQ u v α)) / 2 by rw [hs]; ring, ← mul_assoc,
        ← Complex.exp_add, mul_comm]
      congr 2; rw [hs]; ring
  -- growth and summability
  set m := max ‖v * cexp (I * α)‖ ‖v * cexp (-(I * α))‖ with hm
  have hmu : m < ‖u‖ := max_lt h.1 h.2
  have hm0 : 0 ≤ m := le_max_of_le_left (norm_nonneg _)
  obtain ⟨r, hr1, hr2⟩ : ∃ r : ℝ, 2 / ‖u‖ < r ∧ m / 2 * r < 1 := by
    rcases hm0.eq_or_lt with h0 | h0
    · exact ⟨2 / ‖u‖ + 1, by linarith, by rw [← h0]; norm_num⟩
    · obtain ⟨r, h1, h2⟩ := exists_between (div_lt_div_of_pos_left two_pos h0 hmu)
      refine ⟨r, h1, ?_⟩
      rw [lt_div_iff₀ h0] at h2; linarith
  have hr0 : 0 < r := lt_trans (by positivity) hr1
  obtain ⟨M, hM0, hM⟩ := exists_cylinderC_growth A B ν hu hr1
  have hE : cexp (I * α) * cexp (-(I * α)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have nh : ∀ z : ℂ, ‖1 / 2 * v * z‖ = ‖v * z‖ / 2 := fun z => by
    rw [mul_assoc, norm_mul (1 / 2 : ℂ), show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; ring
  have nx : ‖x‖ ≤ m / 2 := by
    rw [hx, nh]; exact div_le_div_of_nonneg_right (le_max_left _ _) two_pos.le
  have ny : ‖y‖ ≤ m / 2 := by
    rw [hy, norm_neg, nh]; exact div_le_div_of_nonneg_right (le_max_right _ _) two_pos.le
  have hsum := graf_core (a := fun p : ℤ => cylinderC A B (ν + p) u) (x := x) (y := y) (v := v)
    (by rw [hx, hy]; linear_combination (-(1 / 4) * v ^ 2) * hE) hr0 hM0 (fun p => by
      obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg p
      · simpa using (hM n).1
      · simpa [← sub_eq_add_neg] using (hM n).2)
    ((mul_le_mul_of_nonneg_right nx hr0.le).trans_lt hr2)
    ((mul_le_mul_of_nonneg_right ny hr0.le).trans_lt hr2)
  have hT := hsum.hasSum
  have hit := hT.prod_fiberwise fun j => (by
    have := (hin j).mul_left (x ^ j / (j ! : ℂ))
    refine this.congr_fun fun i => ?_
    ring : HasSum (fun i : ℕ => x ^ j / (j ! : ℂ) * (y ^ i / (i ! : ℂ)) *
      cylinderC A B (ν + (((j : ℤ) - i : ℤ) : ℂ)) u)
        (x ^ j / (j ! : ℂ) * multG' A B (ν + j) (log u) (grafQ u v α)))
  rw [hit.unique hout] at hT
  exact graf_fiber (a := fun p : ℤ => cylinderC A B (ν + p) u) hT

/-- The logarithm of `w`, when principal. -/
theorem graf_log {u v α : ℂ} (h : GrafCond u v α)
    (harg : arg u + (arg (grafP u v α) + arg (grafQ u v α)) / 2 ∈ Ioc (-π) π) (A B ν : ℂ) :
    cylL A B ν (log u + (log (grafP u v α) + log (grafQ u v α)) / 2) =
      cylinderC A B ν (grafW u v α) := by
  have him : (log u + (log (grafP u v α) + log (grafQ u v α)) / 2).im =
      arg u + (arg (grafP u v α) + arg (grafQ u v α)) / 2 := by
    rw [add_im, show (log (grafP u v α) + log (grafQ u v α)) / 2 =
      ((1 / 2 : ℝ) : ℂ) * (log (grafP u v α) + log (grafQ u v α)) by push_cast; ring, im_ofReal_mul,
      add_im, log_im, log_im, log_im]; ring
  rw [cylL_strip A B ν (by rw [him]; exact harg.1) (by rw [him]; exact harg.2), Complex.exp_add,
    Complex.exp_log h.ne, grafW]

/-- For `ℜu > 0` the argument condition holds. -/
theorem graf_arg_of_re_pos {u v α : ℂ} (h : GrafCond u v α) (hu : 0 < u.re) :
    arg u + (arg (grafP u v α) + arg (grafQ u v α)) / 2 ∈ Ioc (-π) π := by
  have key : ∀ {t : ℂ}, t ∈ ball (1 : ℂ) 1 → |arg t| < π / 2 := fun {t} ht => by
    refine abs_arg_lt_pi_div_two_iff.2 (Or.inl ?_)
    have h3 := (abs_le.1 (abs_re_le_norm (t - 1))).1
    rw [mem_ball_iff_norm] at ht
    rw [sub_re, one_re] at h3; linarith
  have a1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hu))
  have a2 := abs_lt.1 (key h.mem.1)
  have a3 := abs_lt.1 (key h.mem.2)
  exact ⟨by linarith, by linarith⟩

theorem graf_neg (u v α : ℂ) : grafW u v (-α) = grafW u v α ∧ grafChi u v (-α) = -grafChi u v α := by
  have e1 : grafP u v (-α) = grafQ u v α := by rw [grafP, grafQ, mul_neg]
  have e2 : grafQ u v (-α) = grafP u v α := by rw [grafP, grafQ, mul_neg, neg_neg]
  rw [grafW, grafW, grafChi, grafChi, e1, e2]
  exact ⟨by rw [add_comm], by ring⟩

/-- `cos` and `sin` forms from the exponential forms at `±α`. -/
theorem graf_cos_sin {c : ℤ → ℂ} {T s α : ℂ}
    (h1 : HasSum (fun k : ℤ => c k * cexp (I * (k * α))) (T * cexp (I * s)))
    (h2 : HasSum (fun k : ℤ => c k * cexp (I * (k * -α))) (T * cexp (I * -s))) :
    HasSum (fun k : ℤ => c k * cos (k * α)) (T * cos s) ∧
      HasSum (fun k : ℤ => c k * sin (k * α)) (T * sin s) := by
  have hc : ∀ z : ℂ, cos z = (cexp (I * z) + cexp (I * -z)) / 2 := fun z => by
    rw [Complex.cos]; congr 3 <;> ring
  have hs : ∀ z : ℂ, sin z = (cexp (I * -z) - cexp (I * z)) * I / 2 := fun z => by
    rw [Complex.sin]; congr 4 <;> ring
  constructor
  · have h := (h1.add h2).div_const 2
    convert h using 1
    · funext k; rw [hc, mul_neg]; ring
    · rw [hc]; ring
  · have h := (h2.sub h1).mul_right (I / 2)
    convert h using 1
    · funext k; rw [hs, mul_neg]; ring
    · rw [hs]; ring

theorem GrafCond.neg {u v α : ℂ} (h : GrafCond u v α) : GrafCond u v (-α) :=
  ⟨by rw [mul_neg]; exact h.2, by rw [mul_neg, neg_neg]; exact h.1⟩

/-- **DLMF 10.23.7** (Graf's addition theorem), `|ve^{±iα}| < |u|`:
`𝒞_ν(w)cos(νχ) = ∑_{k∈ℤ} 𝒞_{ν+k}(u)J_k(v)cos(kα)`, and the same with `sin`, with `w`, `χ` the branches of
10.23.6; the argument condition says that `𝒞_ν(w)` is the principal value. -/
theorem dlmf_10_23_7 (A B ν : ℂ) {u v α : ℂ} (h : GrafCond u v α)
    (harg : arg u + (arg (grafP u v α) + arg (grafQ u v α)) / 2 ∈ Ioc (-π) π) :
    HasSum (fun k : ℤ => cylinderC A B (ν + k) u * besselJ k v * cos (k * α))
      (cylinderC A B ν (grafW u v α) * cos (ν * grafChi u v α)) ∧
    HasSum (fun k : ℤ => cylinderC A B (ν + k) u * besselJ k v * sin (k * α))
      (cylinderC A B ν (grafW u v α) * sin (ν * grafChi u v α)) := by
  have h1 := graf_expL A B ν h
  have h2 := graf_expL A B ν h.neg
  have harg' : arg u + (arg (grafP u v (-α)) + arg (grafQ u v (-α))) / 2 ∈ Ioc (-π) π := by
    rw [show grafP u v (-α) = grafQ u v α by rw [grafP, grafQ, mul_neg],
      show grafQ u v (-α) = grafP u v α by rw [grafP, grafQ, mul_neg, neg_neg],
      add_comm (arg (grafQ u v α))]
    exact harg
  rw [graf_log h harg] at h1
  rw [graf_log h.neg harg', (graf_neg u v α).1, (graf_neg u v α).2, mul_neg] at h2
  exact graf_cos_sin h1 h2

/-- 10.23.7 for `ℜu > 0`. -/
theorem dlmf_10_23_7_of_re_pos (A B ν : ℂ) {u v α : ℂ} (h : GrafCond u v α) (hu : 0 < u.re) :
    HasSum (fun k : ℤ => cylinderC A B (ν + k) u * besselJ k v * cos (k * α))
      (cylinderC A B ν (grafW u v α) * cos (ν * grafChi u v α)) ∧
    HasSum (fun k : ℤ => cylinderC A B (ν + k) u * besselJ k v * sin (k * α))
      (cylinderC A B ν (grafW u v α) * sin (ν * grafChi u v α)) :=
  dlmf_10_23_7 A B ν h (graf_arg_of_re_pos h hu)

/-! ### `𝒞 = J`, integer order: no restriction -/

/-- Uniqueness of absolutely convergent Laurent series on the unit circle. -/
theorem laurent_unique {c d : ℤ → ℂ} (hc : Summable fun m => ‖c m‖) (hd : Summable fun m => ‖d m‖)
    (h : ∀ θ : ℝ, ∑' m : ℤ, c m * cexp (θ * I) ^ m = ∑' m : ℤ, d m * cexp (θ * I) ^ m) : c = d := by
  have key : ∀ {c : ℤ → ℂ}, Summable (fun m => ‖c m‖) → ∀ n : ℤ,
      ∫ θ in (0 : ℝ)..2 * π, (∑' m : ℤ, c m * cexp (θ * I) ^ m) * cexp (θ * I) ^ (-n) =
        2 * π * c n := fun {c} hc n => by
    have hn : ∀ (θ : ℝ) (m : ℤ), ‖cexp (θ * I) ^ m‖ = 1 := fun θ m => by
      rw [norm_zpow, norm_exp_ofReal_mul_I, one_zpow]
    have hcont : ∀ m : ℤ, Continuous fun θ : ℝ => cexp (θ * I) ^ m := fun m =>
      (by fun_prop : Continuous fun θ : ℝ => cexp (θ * I)).zpow₀ m fun θ =>
        Or.inl (Complex.exp_ne_zero _)
    have h1 := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0)
      (b := 2 * π) (F := fun m (θ : ℝ) => c m * cexp (θ * I) ^ m * cexp (θ * I) ^ (-n))
      (f := fun θ : ℝ => (∑' m : ℤ, c m * cexp (θ * I) ^ m) * cexp (θ * I) ^ (-n))
      (bound := fun m _ => ‖c m‖) (fun m => ((continuous_const.mul (hcont m)).mul
        (hcont (-n))).aestronglyMeasurable)
      (fun m => Eventually.of_forall fun θ _ => by
        rw [norm_mul, norm_mul, hn, hn, mul_one, mul_one])
      (Eventually.of_forall fun θ _ => hc) intervalIntegrable_const
      (Eventually.of_forall fun θ _ => by
        refine HasSum.mul_right _ (Summable.hasSum (Summable.of_norm ?_))
        simpa only [norm_mul, hn, mul_one] using hc)
    have hval : ∀ m : ℤ, ∫ θ in (0 : ℝ)..2 * π, c m * cexp (θ * I) ^ m * cexp (θ * I) ^ (-n) =
        if m = n then 2 * π * c n else 0 := fun m => by
      have e : ∀ θ : ℝ, c m * cexp (θ * I) ^ m * cexp (θ * I) ^ (-n) =
          c m * cexp ((((m - n : ℤ) : ℂ) * I) * θ) := fun θ => by
        rw [mul_assoc, ← zpow_add₀ (Complex.exp_ne_zero _), ← Complex.exp_intCast_mul]
        congr 2; push_cast; ring
      simp only [e]
      rw [intervalIntegral.integral_const_mul]
      split_ifs with hmn
      · subst hmn; simp; ring
      · have hne : (((m - n : ℤ) : ℂ) * I) ≠ 0 :=
          mul_ne_zero (Int.cast_ne_zero.2 (sub_ne_zero.2 hmn)) I_ne_zero
        rw [integral_exp_mul_complex hne]
        have : cexp ((((m - n : ℤ) : ℂ) * I) * ((2 * π : ℝ) : ℂ)) = 1 := by
          rw [show (((m - n : ℤ) : ℂ) * I) * ((2 * π : ℝ) : ℂ) = ((m - n : ℤ) : ℂ) * (2 * π * I) by
            push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
        rw [this]; simp
    simp only [hval] at h1
    exact h1.unique (hasSum_ite_eq n _)
  funext n
  have h1 := key hc n
  have h2 := key hd n
  simp only [h] at h1
  have h3 := h1.symm.trans h2
  exact mul_left_cancel₀ (by
    have := Real.pi_ne_zero
    exact mul_ne_zero two_ne_zero (ofReal_ne_zero.2 this)) h3

theorem summable_norm_gen (z : ℂ) {t : ℂ} (ht : t ≠ 0) :
    Summable fun m : ℤ => ‖t ^ m * besselJ m z‖ := (dlmf_10_12_1 z ht).summable.norm

/-- Graf's theorem for `J_n`, `n ∈ ℤ`, in exponential form: for all `u, v, α` and any `w, χ` with
`w cos χ = u − v cos α`, `w sin χ = v sin α`. -/
theorem graf_J_exp (n : ℤ) {u v α w χ : ℂ} (h1 : w * cos χ = u - v * cos α)
    (h2 : w * sin χ = v * sin α) :
    HasSum (fun k : ℤ => besselJ (n + k) u * besselJ k v * cexp (I * (k * α)))
      (besselJ n w * cexp (I * (n * χ))) := by
  have hcs : ∀ z : ℂ, cexp (I * z) = cos z + sin z * I := fun z => by
    rw [mul_comm I, exp_mul_I]
  have hcs' : ∀ z : ℂ, cexp (-(I * z)) = cos z - sin z * I := fun z => by
    rw [show -(I * z) = (-z) * I by ring, exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  have e1 : w * cexp (I * χ) = u - v * cexp (-(I * α)) := by
    rw [hcs, hcs']; linear_combination h1 + I * h2
  have e2 : w * cexp (-(I * χ)) = u - v * cexp (I * α) := by
    rw [hcs, hcs']; linear_combination h1 - I * h2
  set F : ℤ × ℤ → ℂ := fun p => besselJ p.1 u * (cexp (-(I * α)) ^ p.2 * besselJ p.2 (-v)) with hF
  have hs1 : Summable fun m : ℤ => ‖besselJ m u‖ := by
    simpa using summable_norm_gen u one_ne_zero
  have hs2 := summable_norm_gen (-v) (Complex.exp_ne_zero (-(I * α)))
  have hFs : Summable fun p => ‖F p‖ := by
    simp only [hF, norm_mul]
    simp only [norm_mul] at hs2
    exact hs1.mul_of_nonneg hs2 (fun _ => norm_nonneg _) fun _ => by positivity
  -- shear `(m, k) ↦ (m − k, k)`
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.1 - p.2, p.2)
      invFun := fun p => (p.1 + p.2, p.2)
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by ext <;> simp }
  have hFe : Summable fun p => ‖F (e p)‖ := (e.summable_iff (f := fun p => ‖F p‖)).2 hFs
  set c : ℤ → ℂ := fun m => ∑' k : ℤ, F (e (m, k)) with hc
  set d : ℤ → ℂ := fun m => besselJ m w * cexp (I * χ) ^ m with hd
  have hcs1 : Summable fun m => ‖c m‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => norm_tsum_le_tsum_norm
      (hFe.prod_factor m)) hFe.prod
  have hds : Summable fun m => ‖d m‖ := by
    have := summable_norm_gen w (Complex.exp_ne_zero (I * χ))
    simpa only [hd, mul_comm] using this
  have hcd : c = d := by
    refine laurent_unique hcs1 hds fun θ => ?_
    set t := cexp (θ * I)
    have ht : t ≠ 0 := Complex.exp_ne_zero _
    have htn : ∀ m : ℤ, ‖t ^ m‖ = 1 := fun m => by
      rw [norm_zpow, norm_exp_ofReal_mul_I, one_zpow]
    -- right side
    have hR : ∑' m : ℤ, d m * t ^ m = cexp (1 / 2 * w * (t * cexp (I * χ) - (t * cexp (I * χ))⁻¹)) := by
      rw [← (dlmf_10_12_1 w (mul_ne_zero ht (Complex.exp_ne_zero (I * χ)))).tsum_eq]
      refine tsum_congr fun m => ?_
      simp only [hd]; rw [mul_zpow]; ring
    -- left side
    have g1 := dlmf_10_12_1 u ht
    have g2 := dlmf_10_12_1 (-v) (mul_ne_zero ht (Complex.exp_ne_zero (-(I * α))))
    have g3 := g1.mul g2 (summable_mul_of_summable_norm g1.summable.norm g2.summable.norm)
    rw [← e.hasSum_iff] at g3
    have hL : ∑' m : ℤ, c m * t ^ m = cexp (1 / 2 * u * (t - t⁻¹)) *
        cexp (1 / 2 * -v * (t * cexp (-(I * α)) - (t * cexp (-(I * α)))⁻¹)) := by
      have hf : ∀ p : ℤ × ℤ, t ^ (e p).1 * besselJ (e p).1 u *
          ((t * cexp (-(I * α))) ^ (e p).2 * besselJ (e p).2 (-v)) = F (e p) * t ^ p.1 := fun p => by
        simp only [hF, e, Equiv.coe_fn_mk]
        rw [mul_zpow, show t ^ p.1 = t ^ (p.1 - p.2) * t ^ p.2 by rw [← zpow_add₀ ht, sub_add_cancel]]
        ring
      have g4 := g3.congr_fun (g := fun p => F (e p) * t ^ p.1) fun p => (hf p).symm
      have g5 := g4.prod_fiberwise fun m => ((hFe.of_norm.prod_factor m).hasSum.mul_right (t ^ m))
      exact g5.tsum_eq
    rw [hR, hL, ← Complex.exp_add]
    congr 1
    have hinv : ∀ z : ℂ, (t * cexp (I * z))⁻¹ = t⁻¹ * cexp (-(I * z)) := fun z => by
      rw [mul_inv, Complex.exp_neg]
    have hinv' : (t * cexp (-(I * α)))⁻¹ = t⁻¹ * cexp (I * α) := by
      rw [mul_inv, Complex.exp_neg (I * α), inv_inv]
    rw [hinv, hinv']
    linear_combination (-(1 / 2) * t) * e1 + (1 / 2 * t⁻¹) * e2
  -- the `n`-th coefficient, reindexed by `k ↦ −k`
  have hfin : HasSum (fun k : ℤ => F (e (n, k))) (d n) := by
    rw [← hcd]; exact (hFe.of_norm.prod_factor n).hasSum
  rw [← (Equiv.neg ℤ).hasSum_iff] at hfin
  convert hfin using 1
  · funext k
    simp only [Function.comp_apply, Equiv.neg_apply, hF, e, Equiv.coe_fn_mk, sub_neg_eq_add]
    have h3 := besselJ_int_neg (-k) v
    have h4 := besselJ_neg_int k v
    have h5 : (-1 : ℂ) ^ (-k) * (-1) ^ k = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_add_cancel, zpow_zero]
    push_cast at h3 ⊢
    have h6 : cexp (-(I * α)) ^ (-k) = cexp (I * (k * α)) := by
      rw [← Complex.exp_intCast_mul]; congr 1; push_cast; ring
    rw [h3, h4, h6]
    linear_combination (-(besselJ (n + k) u * besselJ k v * cexp (I * (k * α)))) * h5
  · simp only [hd]; rw [← Complex.exp_intCast_mul]; congr 2; ring

/-- **DLMF 10.23.7**, `𝒞 = J`, `ν = n ∈ ℤ`: no restriction on `u, v, α`, and any `w, χ` satisfying 10.23.6. -/
theorem dlmf_10_23_7_J (n : ℤ) {u v α w χ : ℂ} (h1 : u - v * cos α = w * cos χ)
    (h2 : v * sin α = w * sin χ) :
    HasSum (fun k : ℤ => besselJ (n + k) u * besselJ k v * cos (k * α))
      (besselJ n w * cos (n * χ)) ∧
    HasSum (fun k : ℤ => besselJ (n + k) u * besselJ k v * sin (k * α))
      (besselJ n w * sin (n * χ)) := by
  have g1 := graf_J_exp n h1.symm h2.symm
  have g2 := graf_J_exp n (u := u) (v := v) (α := -α) (w := w) (χ := -χ)
    (by rw [Complex.cos_neg, Complex.cos_neg]; exact h1.symm)
    (by rw [Complex.sin_neg, Complex.sin_neg]; linear_combination h2)
  rw [mul_neg] at g2
  exact graf_cos_sin g1 g2

end Azurite.DLMF
