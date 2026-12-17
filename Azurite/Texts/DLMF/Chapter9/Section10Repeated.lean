/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section10LaplaceNeg
public import Azurite.Texts.DLMF.Chapter9.Section7AiD

@[expose] public section

/-!
# DLMF §9.10(viii): repeated integrals of `Ai(−t)` (9.10.22)

The repeated integrals `I_k(t) = ∫_t^∞ I_{k−1}`, `I_0(t) = Ai(−t)`, are improper (only conditionally
convergent). We compute them by rotation: `Ai(−t) = 2ℜ(e^{πi/3} Ai(t e^{πi/3}))` (9.2.12), and the
tails `T_0 = Ai`, `T_{k+1}(w) = ∫₀^∞ T_k(w + s) ds` are holomorphic in `ℜw > 0`, continuous on
`ℜw ≥ 0`, with `T_{k+1}′ = −T_k` and the envelope `|T_k(v)| ≤ C_k (1 + |v|)^{−1/4−k/2} e^{−ℜζ(v)}`
(9.7.5 and `ℜζ(v + s) ≥ ℜζ(v) + ((|v| + s)^{3/2} − |v|^{3/2})/3`). On the ray `arg v = π/3`,
`ℜζ = 0`, so `I_k(t) = 2ℜ(e^{(1−k)πi/3} T_k(t e^{πi/3}))` and `I_k(R) → 0` for `k ≥ 1`. Finally
`T_n(0) = ∫₀^∞ s^{n−1}/(n−1)! Ai(s) ds = 1/(3^{(n+2)/3} Γ(n/3 + 2/3))` (9.10.17).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate Nat

namespace Azurite.DLMF

/-! ### Growth of `ℜζ` along horizontal rays -/

theorem hasDerivAt_airyZeta {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt airyZeta (z ^ (1 / 2 : ℂ)) z := by
  have := ((hasDerivAt_id z).cpow_const (c := (3 / 2 : ℂ)) hz).const_mul (2 / 3 : ℂ)
  refine this.congr_deriv ?_
  simp only [id, mul_one]
  rw [show (3 / 2 : ℂ) - 1 = 1 / 2 by norm_num]; ring

theorem re_cpow_half_ge_rhp {u : ℂ} (hu : 0 ≤ u.re) (hu0 : u ≠ 0) :
    Real.sqrt ‖u‖ * (Real.sqrt 2 / 2) ≤ (u ^ (1 / 2 : ℂ)).re := by
  rw [re_cpow_half_eq hu0, airy_norm_cpow_half hu0]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have ha := abs_arg_le_pi_div_two_iff.2 hu
  rw [← Real.cos_pi_div_four, ← Real.cos_abs (arg u / 2)]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [ha]

theorem norm_add_ofReal_ge_half {v : ℂ} (hv : 0 ≤ v.re) {s : ℝ} (hs : 0 ≤ s) :
    (‖v‖ + s) / 2 ≤ ‖v + s‖ := by
  have h1 : ‖v‖ ≤ ‖v + s‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero]
    nlinarith
  have h2 : s ≤ ‖v + s‖ := by
    calc s ≤ (v + s).re := by simp; linarith
      _ ≤ ‖v + s‖ := re_le_norm _
  linarith

theorem sqrt_mul_sqrt_half_ge {a b : ℝ} (_ha : 0 ≤ a) (hab : b / 2 ≤ a) :
    Real.sqrt b / 2 ≤ Real.sqrt a * (Real.sqrt 2 / 2) := by
  have h2 : Real.sqrt 2 * Real.sqrt a = Real.sqrt (2 * a) := (Real.sqrt_mul (by norm_num) a).symm
  have : Real.sqrt b ≤ Real.sqrt (2 * a) := Real.sqrt_le_sqrt (by linarith)
  nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg a]

/-- `ℜζ(v + s) ≥ ℜζ(v) + ((|v| + s)^{3/2} − |v|^{3/2})/3` for `ℜv ≥ 0`, `s ≥ 0`. -/
theorem re_airyZeta_add_ge {v : ℂ} (hv : 0 ≤ v.re) {s : ℝ} (hs : 0 ≤ s) :
    (airyZeta v).re + ((‖v‖ + s) * Real.sqrt (‖v‖ + s) - ‖v‖ * Real.sqrt ‖v‖) / 3 ≤
      (airyZeta (v + s)).re := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp only [norm_zero, zero_add, Real.sqrt_zero, mul_zero, sub_zero]
    rcases hs.lt_or_eq with hs' | rfl
    · rw [airyZeta_ofReal hs', ofReal_re, airyXi_eq_sqrt hs', airyZeta,
        zero_cpow (by norm_num)]
      simp only [mul_zero, zero_re, zero_add]
      have : s = Real.sqrt s ^ 2 := (Real.sq_sqrt hs).symm
      have h0 := Real.sqrt_nonneg s
      rw [this]; rw [Real.sqrt_sq h0]; nlinarith [pow_nonneg h0 3]
    · simp [airyZeta, zero_cpow (by norm_num : (3 / 2 : ℂ) ≠ 0)]
  have hslit : ∀ σ : ℝ, 0 ≤ σ → v + σ ∈ slitPlane := fun σ hσ => by
    rcases hv.lt_or_eq with h | h
    · exact Or.inl (by simp; linarith)
    · rcases hσ.lt_or_eq with h' | h'
      · exact Or.inl (by simp; linarith)
      · subst h'; refine Or.inr ?_; simp
        intro him; exact hv0 (Complex.ext (by simp [← h]) (by simp [him]))
  set h : ℝ → ℝ := fun σ => (airyZeta (v + σ)).re - (‖v‖ + σ) * Real.sqrt (‖v‖ + σ) / 3
  have hd : ∀ σ : ℝ, 0 ≤ σ → HasDerivAt h (((v + σ) ^ (1 / 2 : ℂ)).re -
      Real.sqrt (‖v‖ + σ) / 2) σ := fun σ hσ => by
    have h1 : HasDerivAt (fun σ : ℝ => airyZeta (v + σ)) ((v + σ) ^ (1 / 2 : ℂ)) σ := by
      have hc : HasDerivAt (fun z : ℂ => airyZeta (v + z)) ((v + σ) ^ (1 / 2 : ℂ)) (σ : ℂ) :=
        HasDerivAt.comp_const_add v (σ : ℂ) (hasDerivAt_airyZeta (hslit σ hσ))
      exact hc.comp_ofReal
    have h2 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt σ h1)
    have hpos : 0 < ‖v‖ + σ := by have := norm_pos_iff.2 hv0; linarith
    have h3 : HasDerivAt (fun σ : ℝ => (‖v‖ + σ) * Real.sqrt (‖v‖ + σ) / 3)
        (Real.sqrt (‖v‖ + σ) / 2) σ := by
      have hs := ((hasDerivAt_id σ).const_add ‖v‖).sqrt hpos.ne'
      have := (((hasDerivAt_id σ).const_add ‖v‖).mul hs).div_const 3
      refine this.congr_deriv ?_
      have hsq := Real.sq_sqrt hpos.le
      have hs0 := Real.sqrt_pos.2 hpos
      simp only [id]; field_simp; nlinarith [hsq]
    exact h2.sub h3
  have hpos : ∀ σ : ℝ, 0 ≤ σ → 0 ≤ ((v + σ) ^ (1 / 2 : ℂ)).re - Real.sqrt (‖v‖ + σ) / 2 := by
    intro σ hσ
    have hu : 0 ≤ (v + σ).re := by simp; linarith
    have hu0 : v + (σ : ℂ) ≠ 0 := slitPlane_ne_zero (hslit σ hσ)
    have := re_cpow_half_ge_rhp hu hu0
    have := sqrt_mul_sqrt_half_ge (norm_nonneg (v + σ)) (norm_add_ofReal_ge_half hv hσ)
    linarith
  have hmono : MonotoneOn h (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (f' := fun σ => ((v + σ) ^ (1 / 2 : ℂ)).re - Real.sqrt (‖v‖ + σ) / 2)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt) (fun y hy => ?_) (fun y hy => ?_)
    · rw [interior_Ici] at hy; exact (hd y (le_of_lt hy)).hasDerivWithinAt
    · rw [interior_Ici] at hy; exact hpos y (le_of_lt hy)
  have := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hs hs
  simp only [h, ofReal_zero, add_zero] at this
  linarith

theorem growth_ge {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Real.sqrt (1 + r) * s / 6 - 1 / 6 ≤ ((r + s) * Real.sqrt (r + s) - r * Real.sqrt r) / 3 := by
  set A := Real.sqrt (r + s)
  set a := Real.sqrt r
  set σ := Real.sqrt s
  have hA2 : A ^ 2 = r + s := Real.sq_sqrt (by linarith)
  have ha2 : a ^ 2 = r := Real.sq_sqrt hr
  have hσ2 : σ ^ 2 = s := Real.sq_sqrt hs
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hAa : a ≤ A := Real.sqrt_le_sqrt (by linarith)
  have hAσ : σ ≤ A := Real.sqrt_le_sqrt (by linarith)
  have e1 : (r + s) * A = A ^ 3 := by rw [← hA2]; ring
  have e2 : r * a = a ^ 3 := by rw [← ha2]; ring
  rw [e1, e2]
  have h1 : 3 / 2 * a * s ≤ A ^ 3 - a ^ 3 := by
    have : A ^ 3 - a ^ 3 - 3 / 2 * a * (A ^ 2 - a ^ 2) = (A - a) ^ 2 * (A + a / 2) := by ring
    rw [← hσ2, show σ ^ 2 = A ^ 2 - a ^ 2 by rw [hσ2, hA2, ha2]; ring]
    nlinarith [sq_nonneg (A - a)]
  have h2 : σ ^ 3 ≤ A ^ 3 - a ^ 3 := by
    have : A ^ 3 = A * (a ^ 2 + σ ^ 2) := by rw [ha2, hσ2, ← hA2]; ring
    rw [this]; nlinarith [mul_le_mul_of_nonneg_right hAa (sq_nonneg a),
      mul_le_mul_of_nonneg_right hAσ (sq_nonneg σ)]
  have h3 : s ≤ σ ^ 3 + 1 := by
    rw [← hσ2]
    rcases le_or_gt σ 1 with h | h
    · nlinarith
    · nlinarith
  have h4 : Real.sqrt (1 + r) ≤ 1 + a := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have h5 : 0 ≤ A ^ 3 - a ^ 3 := le_trans (by positivity) h2
  have h6 : Real.sqrt (1 + r) * s ≤ (1 + a) * s := mul_le_mul_of_nonneg_right h4 hs
  nlinarith

/-- `∫₀^∞ e^{−√(1+r) s/6 + 1/6} ds = 6 e^{1/6}/√(1+r)`. -/
theorem integral_growth_exp {r : ℝ} (hr : 0 ≤ r) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-(Real.sqrt (1 + r) / 6) * s + 1 / 6) =
      6 * Real.exp (1 / 6) / Real.sqrt (1 + r) := by
  have hc : 0 < Real.sqrt (1 + r) := Real.sqrt_pos.2 (by linarith)
  have : (fun s : ℝ => Real.exp (-(Real.sqrt (1 + r) / 6) * s + 1 / 6)) =
      fun s => Real.exp (1 / 6) * Real.exp (-(Real.sqrt (1 + r) / 6) * s) := by
    funext s; rw [← Real.exp_add]; ring_nf
  rw [this, integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp

theorem integrableOn_growth_exp {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun s : ℝ => Real.exp (-(Real.sqrt (1 + r) / 6) * s + 1 / 6)) (Ioi 0) := by
  have hc : 0 < Real.sqrt (1 + r) := Real.sqrt_pos.2 (by linarith)
  have : (fun s : ℝ => Real.exp (-(Real.sqrt (1 + r) / 6) * s + 1 / 6)) =
      fun s => Real.exp (1 / 6) * Real.exp (-(Real.sqrt (1 + r) / 6) * s) := by
    funext s; rw [← Real.exp_add]; ring_nf
  rw [this]
  exact (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < Real.sqrt (1 + r) / 6)).const_mul _

/-- `e^{−ℜζ(v + s)} ≤ e^{−ℜζ(v)} e^{−√(1+|v|) s/6 + 1/6}` for `ℜv ≥ 0`, `s ≥ 0`. -/
theorem exp_neg_re_airyZeta_add_le {v : ℂ} (hv : 0 ≤ v.re) {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (-(airyZeta (v + s)).re) ≤
      Real.exp (-(airyZeta v).re) * Real.exp (-(Real.sqrt (1 + ‖v‖) / 6) * s + 1 / 6) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 := re_airyZeta_add_ge hv hs
  have h2 := growth_ge (norm_nonneg v) hs
  linarith

/-! ### Envelopes for `Ai` and `Ai′` on `ℜv ≥ 0` -/

/-- The envelope `(1 + |v|)^{−a} e^{−ℜζ(v)}`. -/
noncomputable def airyEnv (a : ℝ) (v : ℂ) : ℝ := (1 + ‖v‖) ^ (-a) * Real.exp (-(airyZeta v).re)

theorem airyEnv_nonneg (a : ℝ) (v : ℂ) : 0 ≤ airyEnv a v :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le

theorem norm_cpow_real {v : ℂ} (hv : v ≠ 0) (p : ℝ) : ‖v ^ (p : ℂ)‖ = ‖v‖ ^ p := by
  rw [norm_cpow_of_ne_zero hv]; simp

theorem norm_airyZeta_le_of_norm_le_one {v : ℂ} (hv : ‖v‖ ≤ 1) : ‖airyZeta v‖ ≤ 2 / 3 := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp [airyZeta, zero_cpow (by norm_num : (3 / 2 : ℂ) ≠ 0)]; norm_num
  rw [norm_airyZeta, airy_norm_cpow_half hv0]
  have h1 : Real.sqrt ‖v‖ ≤ 1 := by rw [Real.sqrt_le_one]; exact hv
  have h0 := Real.sqrt_nonneg ‖v‖
  have : Real.sqrt ‖v‖ ^ 3 ≤ 1 := pow_le_one₀ h0 h1
  linarith

theorem exp_neg_re_ge_of_norm_le_one {v : ℂ} (hv : ‖v‖ ≤ 1) :
    Real.exp (-(2 / 3)) ≤ Real.exp (-(airyZeta v).re) := by
  rw [Real.exp_le_exp]
  have := (re_le_norm (airyZeta v)).trans (norm_airyZeta_le_of_norm_le_one hv)
  linarith

theorem one_add_rpow_neg_ge {x a : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1) (_ha : 0 ≤ a) (ha1 : a ≤ 1) :
    1 / 2 ≤ (1 + x) ^ (-a) := by
  rw [Real.rpow_neg (by linarith)]
  have h : (1 + x) ^ a ≤ 2 := by
    calc (1 + x) ^ a ≤ (1 + x) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) ha1
      _ ≤ 2 := by rw [Real.rpow_one]; linarith
  have h0 : 0 < (1 + x) ^ a := Real.rpow_pos_of_pos (by linarith) _
  rw [le_inv_comm₀ (by norm_num) h0]; linarith

theorem cos_half_arg_ge {v : ℂ} (hv : 0 ≤ v.re) : 1 / 2 ≤ Real.cos (arg v / 2) := by
  have ha := abs_arg_le_pi_div_two_iff.2 hv
  have h : Real.cos (π / 4) ≤ Real.cos (arg v / 2) := by
    rw [← Real.cos_abs (arg v / 2)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  rw [Real.cos_pi_div_four] at h
  have : (1 : ℝ) / 2 ≤ Real.sqrt 2 / 2 := by
    have : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.one_le_sqrt]; norm_num
    linarith
  linarith

theorem norm_rpow_quarter_ge {x : ℝ} (hx : 1 ≤ x) : (1 + x) ^ (1 / 4 : ℝ) ≤ 2 * x ^ (1 / 4 : ℝ) := by
  have h1 : (1 + x) ^ (1 / 4 : ℝ) ≤ (2 * x) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
  have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h3 : 0 ≤ x ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
  nlinarith

/-- `|Ai(v)| ≤ K (1 + |v|)^{−1/4} e^{−ℜζ}` on `ℜv ≥ 0` (9.7.5 with `n = 0`). -/
theorem exists_airyAi_env : ∃ K, 0 ≤ K ∧ ∀ v : ℂ, 0 ≤ v.re → ‖airyAi v‖ ≤ K * airyEnv (1 / 4) v := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    differentiable_airyAi.continuous.continuousOn
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  refine ⟨max (2 / Real.sqrt π) (2 * max M 0 * Real.exp (2 / 3)), by positivity, fun v hv => ?_⟩
  rcases le_or_gt ‖v‖ 1 with h1 | h1
  · have hb := hM v (by simpa using h1)
    have he := exp_neg_re_ge_of_norm_le_one h1
    have hr := one_add_rpow_neg_ge (norm_nonneg v) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    have hx : 1 / 2 * Real.exp (-(2 / 3)) ≤ airyEnv (1 / 4) v :=
      mul_le_mul hr he (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) _)
    have hee : Real.exp (2 / 3) * Real.exp (-(2 / 3)) = 1 := by rw [← Real.exp_add]; simp
    calc ‖airyAi v‖ ≤ max M 0 := hb.trans (le_max_left _ _)
      _ = 2 * max M 0 * Real.exp (2 / 3) * (1 / 2 * Real.exp (-(2 / 3))) := by
          rw [show 2 * max M 0 * Real.exp (2 / 3) * (1 / 2 * Real.exp (-(2 / 3))) =
            max M 0 * (Real.exp (2 / 3) * Real.exp (-(2 / 3))) by ring, hee, mul_one]
      _ ≤ 2 * max M 0 * Real.exp (2 / 3) * airyEnv (1 / 4) v := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (airyEnv_nonneg _ _)
  · have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at h1; linarith
    have hs := mem_slitPlane_of_re_nonneg hv hv0
    have hR := norm_airyAiRem_le hs 0
    simp only [airyAiRem, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_zero,
      one_mul, show airyU 0 = 1 from rfl] at hR
    have hc := cos_half_arg_ge hv
    have hsc : 1 / 2 ≤ Real.sqrt (Real.cos (arg v / 2)) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; nlinarith
    have hR' : ‖2 * (Real.sqrt π : ℂ) * v ^ (1 / 4 : ℂ) * cexp (airyZeta v) * airyAi v‖ ≤ 2 := by
      refine hR.trans ?_
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_exp,
      show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real hv0, norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsp] at hR'
    have hq : 0 < ‖v‖ ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have hq2 := norm_rpow_quarter_ge h1.le
    have he := Real.exp_pos (airyZeta v).re
    have hpos : 0 < 2 * Real.sqrt π * ‖v‖ ^ (1 / 4 : ℝ) * Real.exp (airyZeta v).re := by positivity
    have hA : ‖airyAi v‖ ≤ 2 / (2 * Real.sqrt π * ‖v‖ ^ (1 / 4 : ℝ) * Real.exp (airyZeta v).re) := by
      rw [le_div_iff₀ hpos]; linarith
    refine hA.trans ?_
    have h1q : 0 < (1 + ‖v‖) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    calc 2 / (2 * Real.sqrt π * ‖v‖ ^ (1 / 4 : ℝ) * Real.exp (airyZeta v).re)
        ≤ 2 / (2 * Real.sqrt π * ((1 + ‖v‖) ^ (1 / 4 : ℝ) / 2) * Real.exp (airyZeta v).re) := by
          gcongr; linarith
      _ = 2 / Real.sqrt π * (((1 + ‖v‖) ^ (1 / 4 : ℝ))⁻¹ * (Real.exp (airyZeta v).re)⁻¹) := by
          field_simp
      _ ≤ _ := by
          rw [airyEnv, Real.rpow_neg (by positivity), Real.exp_neg]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- `|Ai′(v)| ≤ K (1 + |v|) e^{−ℜζ}` on `ℜv ≥ 0` (9.7.6 with `n = 0`). -/
theorem exists_airyAiD_env : ∃ K, 0 ≤ K ∧ ∀ v : ℂ, 0 ≤ v.re →
    ‖airyAiD v‖ ≤ K * ((1 + ‖v‖) * Real.exp (-(airyZeta v).re)) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (continuous_iff_continuousAt.2 fun z => (hasDerivAt_airyAiD z).continuousAt).continuousOn
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  set E := (airyU 1 + 1 / 6 * airyU 0) * 24
  have hE : 0 ≤ E := by have := airyU_pos 1; have := airyU_pos 0; positivity
  refine ⟨max ((1 + E) / Real.sqrt π) (max M 0 * Real.exp (2 / 3)), by positivity, fun v hv => ?_⟩
  have hX : 0 ≤ (1 + ‖v‖) * Real.exp (-(airyZeta v).re) := by positivity
  rcases le_or_gt ‖v‖ 1 with h1 | h1
  · have hb := hM v (by simpa using h1)
    have he := exp_neg_re_ge_of_norm_le_one h1
    have hee : Real.exp (2 / 3) * Real.exp (-(2 / 3)) = 1 := by rw [← Real.exp_add]; simp
    have hx : Real.exp (-(2 / 3)) ≤ (1 + ‖v‖) * Real.exp (-(airyZeta v).re) := by
      nlinarith [norm_nonneg v, Real.exp_pos (-(airyZeta v).re)]
    calc ‖airyAiD v‖ ≤ max M 0 := hb.trans (le_max_left _ _)
      _ = max M 0 * Real.exp (2 / 3) * Real.exp (-(2 / 3)) := by rw [mul_assoc, hee, mul_one]
      _ ≤ max M 0 * Real.exp (2 / 3) * ((1 + ‖v‖) * Real.exp (-(airyZeta v).re)) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hX
  · have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at h1; linarith
    have hs := mem_slitPlane_of_re_nonneg hv hv0
    have hR := norm_airyAiDRem_le hs 0
    have hc := cos_half_arg_ge hv
    have hsc : 1 / 2 ≤ Real.sqrt (Real.cos (arg v / 2)) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; nlinarith
    have hz : 2 / 3 ≤ ‖airyZeta v‖ := by
      rw [norm_airyZeta, airy_norm_cpow_half hv0]
      have : 1 ≤ Real.sqrt ‖v‖ := by rw [Real.one_le_sqrt]; exact h1.le
      have : 1 ≤ Real.sqrt ‖v‖ ^ 3 := one_le_pow₀ this
      linarith
    have hden : 1 / 24 ≤ ‖airyZeta v‖ ^ (0 + 1) * Real.cos (arg v / 2) ^ (3 * (0 + 1)) *
        Real.sqrt (Real.cos (arg v / 2)) := by
      simp only [zero_add, pow_one, mul_one]
      have : 1 / 8 ≤ Real.cos (arg v / 2) ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) hc 3; norm_num at this; linarith
      have : 1 / 12 ≤ ‖airyZeta v‖ * Real.cos (arg v / 2) ^ 3 := by nlinarith
      nlinarith
    have hR' : ‖airyAiDRem 1 v‖ ≤ E := by
      refine hR.trans ?_
      rw [div_le_iff₀ (by linarith)]
      simp only [Nat.cast_zero, mul_zero, zero_add] at hden ⊢
      have hp : 0 ≤ airyU 1 + 1 / 6 * airyU 0 := by
        have := airyU_pos 1; have := airyU_pos 0; positivity
      have := mul_le_mul_of_nonneg_left hden hp
      have e : E * (‖airyZeta v‖ ^ 1 * Real.cos (arg v / 2) ^ (3 * 1) *
          Real.sqrt (Real.cos (arg v / 2))) = (airyU 1 + 1 / 6 * airyU 0) * (24 *
          (‖airyZeta v‖ ^ 1 * Real.cos (arg v / 2) ^ (3 * 1) * Real.sqrt (Real.cos (arg v / 2)))) := by
        simp only [E]; ring
      rw [e]; nlinarith
    simp only [airyAiDRem, Finset.range_one, Finset.sum_singleton, pow_zero, airyV_zero,
      ofReal_one, div_one, mul_one] at hR'
    have hX' : ‖-(2 * Real.sqrt π * cexp (airyZeta v) / v ^ (1 / 4 : ℂ)) * airyAiD v‖ ≤ 1 + E := by
      have := norm_sub_norm_le (-(2 * Real.sqrt π * cexp (airyZeta v) / v ^ (1 / 4 : ℂ)) *
        airyAiD v) 1
      simp only [norm_one] at this
      linarith
    rw [norm_mul, norm_neg, norm_div, norm_mul, norm_mul, Complex.norm_exp,
      show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real hv0, norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsp] at hX'
    have hq : 0 < ‖v‖ ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have he := Real.exp_pos (airyZeta v).re
    have hq1 : ‖v‖ ^ (1 / 4 : ℝ) ≤ 1 + ‖v‖ := by
      calc ‖v‖ ^ (1 / 4 : ℝ) ≤ ‖v‖ ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num)
        _ ≤ 1 + ‖v‖ := by rw [Real.rpow_one]; linarith
    have hA : ‖airyAiD v‖ ≤ (1 + E) * ‖v‖ ^ (1 / 4 : ℝ) / (2 * Real.sqrt π * Real.exp (airyZeta v).re) := by
      rw [le_div_iff₀ (by positivity)]
      rw [div_mul_eq_mul_div, div_le_iff₀ hq] at hX'
      nlinarith
    refine hA.trans ?_
    rw [Real.exp_neg]
    calc (1 + E) * ‖v‖ ^ (1 / 4 : ℝ) / (2 * Real.sqrt π * Real.exp (airyZeta v).re)
        ≤ (1 + E) * (1 + ‖v‖) / (Real.sqrt π * Real.exp (airyZeta v).re) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : 0 ≤ 1 + E := by linarith
          have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq1 this)
            (le_of_lt (mul_pos hsp he))
          have h2 : 0 ≤ (1 + E) * (1 + ‖v‖) * (Real.sqrt π * Real.exp (airyZeta v).re) := by
            positivity
          nlinarith
      _ = (1 + E) / Real.sqrt π * ((1 + ‖v‖) * (Real.exp (airyZeta v).re)⁻¹) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-! ### One tail step `F(w) = ∫₀^∞ f(w + s) ds` -/

theorem norm_le_norm_add_ofReal {v : ℂ} (hv : 0 ≤ v.re) {s : ℝ} (hs : 0 ≤ s) : ‖v‖ ≤ ‖v + s‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero]
  nlinarith

theorem norm_add_ofReal_le (v : ℂ) {s : ℝ} (hs : 0 ≤ s) : ‖v + s‖ ≤ ‖v‖ + s := by
  have := norm_add_le v (s : ℂ); rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs] at this

theorem exp_neg_re_airyZeta_le (v : ℂ) :
    Real.exp (-(airyZeta v).re) ≤ Real.exp (2 / 3 * (1 + ‖v‖) ^ 3) := by
  rw [Real.exp_le_exp]
  have h1 : -(airyZeta v).re ≤ ‖airyZeta v‖ := by
    have := neg_le_abs (airyZeta v).re; linarith [abs_re_le_norm (airyZeta v)]
  rcases eq_or_ne v 0 with rfl | hv0
  · simp [airyZeta, zero_cpow (by norm_num : (3 / 2 : ℂ) ≠ 0)]; norm_num
  rw [norm_airyZeta, airy_norm_cpow_half hv0] at h1
  have h2 : Real.sqrt ‖v‖ ≤ 1 + ‖v‖ := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [norm_nonneg v]
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 3
  linarith

theorem airyEnv_add_le {a : ℝ} (ha : 0 ≤ a) {v : ℂ} (hv : 0 ≤ v.re) {s : ℝ} (hs : 0 ≤ s) :
    airyEnv a (v + s) ≤ (1 + ‖v‖) ^ (-a) * Real.exp (-(airyZeta v).re) *
      Real.exp (-(Real.sqrt (1 + ‖v‖) / 6) * s + 1 / 6) := by
  rw [airyEnv, mul_assoc]
  refine mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity)
    (by linarith [norm_le_norm_add_ofReal hv hs]) (by linarith))
    (exp_neg_re_airyZeta_add_le hv hs) (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) _)

theorem integrableOn_affine_exp (A : ℝ) :
    IntegrableOn (fun s : ℝ => (A + s) * Real.exp (-(1 / 6) * s + 1 / 6)) (Ioi 0) := by
  have h1 : IntegrableOn (fun s : ℝ => Real.exp (-(1 / 6) * s + 1 / 6)) (Ioi 0) := by
    simpa using integrableOn_growth_exp (r := 0) le_rfl
  have h3 : IntegrableOn (fun s : ℝ => 12 * Real.exp (1 / 6) * Real.exp (-(1 / 12) * s)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 12)).const_mul _
  have h2 : IntegrableOn (fun s : ℝ => s * Real.exp (-(1 / 6) * s + 1 / 6)) (Ioi 0) := by
    refine h3.mono' ((Continuous.continuousOn (by fun_prop)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s (hs : 0 < s) => ?_))
    have hs0 : 0 ≤ s := le_of_lt hs
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have he : s ≤ 12 * Real.exp (s / 12) := by
      have := Real.add_one_le_exp (s / 12); linarith
    have e : Real.exp (-(1 / 6) * s + 1 / 6) = Real.exp (1 / 6) * Real.exp (-(1 / 12) * s) *
        Real.exp (-(1 / 12) * s) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have e2 : Real.exp (s / 12) * Real.exp (-(1 / 12) * s) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    rw [e]
    have hp : 0 ≤ Real.exp (1 / 6) * Real.exp (-(1 / 12) * s) * Real.exp (-(1 / 12) * s) := by
      positivity
    calc s * (Real.exp (1 / 6) * Real.exp (-(1 / 12) * s) * Real.exp (-(1 / 12) * s))
        ≤ 12 * Real.exp (s / 12) * (Real.exp (1 / 6) * Real.exp (-(1 / 12) * s) *
          Real.exp (-(1 / 12) * s)) := mul_le_mul_of_nonneg_right he hp
      _ = 12 * Real.exp (1 / 6) * Real.exp (-(1 / 12) * s) * (Real.exp (s / 12) *
          Real.exp (-(1 / 12) * s)) := by ring
      _ = _ := by rw [e2, mul_one]
  have := (h1.const_mul A).add h2
  exact IntegrableOn.congr_fun this (fun s _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi

section Step

variable {f f' : ℂ → ℂ} {C C' a : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C)
  (hfc : ContinuousOn f {v | 0 ≤ v.re}) (hder : ∀ v, 0 < v.re → HasDerivAt f (f' v) v)
  (hf'c : ContinuousOn f' {v | 0 < v.re})
  (henv : ∀ v, 0 ≤ v.re → ‖f v‖ ≤ C * airyEnv a v)
  (henv' : ∀ v, 0 < v.re → ‖f' v‖ ≤ C' * ((1 + ‖v‖) * Real.exp (-(airyZeta v).re)))

include hfc in
theorem aestronglyMeasurable_tail {v : ℂ} (hv : 0 ≤ v.re) :
    AEStronglyMeasurable (fun s : ℝ => f (v + s)) (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  refine hfc.comp (Continuous.continuousOn (by fun_prop)) fun t (ht : 0 < t) => ?_
  show 0 ≤ (v + (t : ℂ)).re; simp; linarith

include ha henv in
theorem norm_tail_le {v : ℂ} (hv : 0 ≤ v.re) {s : ℝ} (hs : 0 ≤ s) :
    ‖f (v + s)‖ ≤ C * ((1 + ‖v‖) ^ (-a) * Real.exp (-(airyZeta v).re)) *
      Real.exp (-(Real.sqrt (1 + ‖v‖) / 6) * s + 1 / 6) := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (henv v hv)
    rcases le_or_gt 0 C with h | h
    · exact h
    · nlinarith [airyEnv_nonneg a v, mul_neg_of_neg_of_pos h
        (show 0 < airyEnv a v from mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _))]
  refine (henv (v + s) (by simp; linarith)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by have := airyEnv_add_le ha hv hs; linarith) hC

include ha hfc henv in
theorem integrableOn_tail {v : ℂ} (hv : 0 ≤ v.re) :
    IntegrableOn (fun s : ℝ => f (v + s)) (Ioi 0) := by
  refine ((integrableOn_growth_exp (norm_nonneg v)).const_mul
    (C * ((1 + ‖v‖) ^ (-a) * Real.exp (-(airyZeta v).re)))).mono'
    (aestronglyMeasurable_tail hfc hv)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s (hs : 0 < s) => ?_))
  exact norm_tail_le ha henv hv hs.le

include ha henv in
/-- The envelope of a tail. -/
theorem norm_tail_integral_le {v : ℂ} (hv : 0 ≤ v.re) :
    ‖∫ s in Ioi (0 : ℝ), f (v + s)‖ ≤ C * 6 * Real.exp (1 / 6) * airyEnv (a + 1 / 2) v := by
  have h := norm_integral_le_of_norm_le ((integrableOn_growth_exp (norm_nonneg v)).const_mul
    (C * ((1 + ‖v‖) ^ (-a) * Real.exp (-(airyZeta v).re))))
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s (hs : 0 < s) =>
      norm_tail_le ha henv hv hs.le))
  rw [integral_const_mul, integral_growth_exp (norm_nonneg v)] at h
  refine h.trans (le_of_eq ?_)
  have h1 : 0 < 1 + ‖v‖ := by positivity
  rw [airyEnv, Real.sqrt_eq_rpow, show -(a + 1 / 2) = -a + -(1 / 2) by ring,
    Real.rpow_add h1, Real.rpow_neg h1.le (1 / 2)]
  field_simp

include ha hfc henv in
theorem continuousOn_tail :
    ContinuousOn (fun w => ∫ s in Ioi (0 : ℝ), f (w + s)) {v | 0 ≤ v.re} := by
  intro w0 hw0
  set S := {v : ℂ | 0 ≤ v.re} ∩ Metric.closedBall w0 1
  set E0 := Real.exp (2 / 3 * (2 + ‖w0‖) ^ 3)
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (henv w0 hw0)
    by_contra h; push Not at h
    have : 0 < airyEnv a w0 := mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
    nlinarith
  have hcont : ContinuousOn (fun w => ∫ s in Ioi (0 : ℝ), f (w + s)) S := by
    refine continuousOn_of_dominated (bound := fun s => C * E0 * Real.exp (-(1 / 6) * s + 1 / 6))
      (fun x hx => aestronglyMeasurable_tail hfc hx.1) (fun x hx => ?_) ?_ ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s (hs : 0 < s) => ?_)
      refine (norm_tail_le ha henv hx.1 hs.le).trans ?_
      have hxn : ‖x‖ ≤ ‖w0‖ + 1 := by
        have := hx.2; rw [Metric.mem_closedBall, dist_eq_norm] at this
        have := norm_le_norm_add_norm_sub' x w0; linarith
      have h1 : (1 + ‖x‖) ^ (-a) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by linarith)
      have h2 : Real.exp (-(airyZeta x).re) ≤ E0 := (exp_neg_re_airyZeta_le x).trans
        (Real.exp_le_exp.2 (by
          have h0 : 0 ≤ 1 + ‖x‖ := by positivity
          have := pow_le_pow_left₀ h0 (show 1 + ‖x‖ ≤ 2 + ‖w0‖ by linarith) 3
          linarith))
      have h3 : Real.exp (-(Real.sqrt (1 + ‖x‖) / 6) * s + 1 / 6) ≤
          Real.exp (-(1 / 6) * s + 1 / 6) := by
        rw [Real.exp_le_exp]
        have : 1 ≤ Real.sqrt (1 + ‖x‖) := by rw [Real.one_le_sqrt]; linarith [norm_nonneg x]
        nlinarith
      have h4 : (1 + ‖x‖) ^ (-a) * Real.exp (-(airyZeta x).re) ≤ E0 := by
        calc (1 + ‖x‖) ^ (-a) * Real.exp (-(airyZeta x).re) ≤ 1 * E0 :=
              mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
          _ = E0 := one_mul _
      exact mul_le_mul (mul_le_mul_of_nonneg_left h4 hC) h3 (Real.exp_pos _).le
        (by have := Real.exp_pos (2 / 3 * (2 + ‖w0‖) ^ 3); positivity)
    · have := (integrableOn_growth_exp (r := 0) le_rfl).const_mul (C * E0)
      simpa using this
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s (hs : 0 < s) => ?_)
      refine hfc.comp (Continuous.continuousOn (by fun_prop)) fun x hx => ?_
      show 0 ≤ (x + (s : ℂ)).re; simp; linarith [hx.1.out]
  have h := hcont.continuousWithinAt ⟨hw0, Metric.mem_closedBall_self zero_le_one⟩
  exact (continuousWithinAt_inter (Metric.closedBall_mem_nhds w0 one_pos)).1 h

include ha hfc hder hf'c henv henv' in
theorem hasDerivAt_tail (hC' : 0 ≤ C') {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt (fun w => ∫ s in Ioi (0 : ℝ), f (w + s)) (-f w) w := by
  set ρ := w.re / 2
  have hρ : 0 < ρ := by positivity
  have hρdef : ρ = w.re / 2 := rfl
  have hball : ∀ x ∈ Metric.ball w ρ, ρ < x.re ∧ ‖x‖ ≤ 2 * ‖w‖ := fun x hx => by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have h1 := abs_re_le_norm (x - w)
    rw [sub_re] at h1
    have h2 := norm_le_norm_add_norm_sub' x w
    have h3 := re_le_norm w
    constructor
    · have := neg_abs_le (x.re - w.re); linarith
    · linarith
  set A := 1 + 2 * ‖w‖
  set E0 := Real.exp (2 / 3 * (1 + 2 * ‖w‖) ^ 3)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun x (s : ℝ) => f (x + s)) (F' := fun x (s : ℝ) => f' (x + s)) (x₀ := w)
    (bound := fun s => C' * E0 * ((A + s) * Real.exp (-(1 / 6) * s + 1 / 6)))
    (Metric.ball_mem_nhds w hρ)
    (by
      filter_upwards [Metric.ball_mem_nhds w hρ] with x hx
      exact aestronglyMeasurable_tail hfc (le_of_lt (lt_trans hρ (hball x hx).1)))
    (integrableOn_tail ha hfc henv hw.le)
    (by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine hf'c.comp (Continuous.continuousOn (by fun_prop)) fun t (ht : 0 < t) => ?_
      show 0 < (w + (t : ℂ)).re; simp; linarith)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s (hs : 0 < s) x hx => by
      obtain ⟨hxr, hxn⟩ := hball x hx
      have hx0 : 0 ≤ x.re := by linarith
      have h := henv' (x + s) (by simp; linarith)
      refine h.trans ?_
      have h1 : 1 + ‖x + s‖ ≤ A + s := by
        have := norm_add_ofReal_le x hs.le; linarith
      have h2 := exp_neg_re_airyZeta_add_le hx0 hs.le
      have h3 : Real.exp (-(airyZeta x).re) ≤ E0 := (exp_neg_re_airyZeta_le x).trans
        (Real.exp_le_exp.2 (by gcongr))
      have h4 : Real.exp (-(Real.sqrt (1 + ‖x‖) / 6) * s + 1 / 6) ≤
          Real.exp (-(1 / 6) * s + 1 / 6) := by
        rw [Real.exp_le_exp]
        have : 1 ≤ Real.sqrt (1 + ‖x‖) := by rw [Real.one_le_sqrt]; linarith [norm_nonneg x]
        nlinarith [hs.le]
      have h5 : Real.exp (-(airyZeta (x + s)).re) ≤ E0 * Real.exp (-(1 / 6) * s + 1 / 6) :=
        h2.trans (mul_le_mul h3 h4 (Real.exp_pos _).le (Real.exp_pos _).le)
      have h0 : 0 ≤ 1 + ‖x + s‖ := by positivity
      calc C' * ((1 + ‖x + ↑s‖) * Real.exp (-(airyZeta (x + ↑s)).re))
          ≤ C' * ((A + s) * (E0 * Real.exp (-(1 / 6) * s + 1 / 6))) := by gcongr
        _ = C' * E0 * ((A + s) * Real.exp (-(1 / 6) * s + 1 / 6)) := by ring))
    ((integrableOn_affine_exp A).const_mul (C' * E0))
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s (hs : 0 < s) x hx => by
      obtain ⟨hxr, -⟩ := hball x hx
      exact HasDerivAt.comp_add_const x (s : ℂ) (hder (x + s) (by simp; linarith))))
  obtain ⟨hint, hderiv⟩ := hmain
  convert hderiv using 1
  -- `∫₀^∞ f′(w + s) ds = −f(w)`
  have hg : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun s : ℝ => f (w + s)) (f' (w + x)) x := fun x hx => by
    have hx0 : 0 < x := hx
    have := HasDerivAt.comp_const_add w (x : ℂ) (hder (w + x) (by simp; linarith))
    exact this.comp_ofReal
  have hc0 : ContinuousWithinAt (fun s : ℝ => f (w + s)) (Ici 0) 0 := by
    have := (hder w hw).continuousAt
    have h2 : ContinuousAt (fun s : ℝ => f (w + s)) 0 := by
      refine ContinuousAt.comp (g := f) (f := fun s : ℝ => w + s) ?_ (by fun_prop)
      simpa using this
    exact h2.continuousWithinAt
  have hlim : Tendsto (fun s : ℝ => f (w + s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb : ∀ᶠ s : ℝ in atTop, ‖f (w + s)‖ ≤ C * ((1 + ‖w‖) ^ (-a) * Real.exp (-(airyZeta w).re)) *
        Real.exp (-(Real.sqrt (1 + ‖w‖) / 6) * s + 1 / 6) := by
      filter_upwards [eventually_ge_atTop 0] with s hs
      exact norm_tail_le ha henv hw.le hs
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb ?_
    have hc : 0 < Real.sqrt (1 + ‖w‖) / 6 := by
      have := Real.sqrt_pos.2 (show (0 : ℝ) < 1 + ‖w‖ by positivity); positivity
    have : Tendsto (fun s : ℝ => -(Real.sqrt (1 + ‖w‖) / 6) * s + 1 / 6) atTop atBot :=
      tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atTop_of_neg (by linarith))
    have := (Real.tendsto_exp_atBot.comp this).const_mul
      (C * ((1 + ‖w‖) ^ (-a) * Real.exp (-(airyZeta w).re)))
    simpa using this
  have := integral_Ioi_of_hasDerivAt_of_tendsto hc0 hg hint hlim
  rw [this]; simp

end Step

/-! ### The iterated tails `T_k` -/

/-- `T_0 = Ai`, `T_{k+1}(w) = ∫₀^∞ T_k(w + s) ds`. -/
noncomputable def airyTail : ℕ → ℂ → ℂ
  | 0 => airyAi
  | k + 1 => fun w => ∫ s in Ioi (0 : ℝ), airyTail k (w + s)

theorem airyEnv_le_lin {a : ℝ} (ha : 0 ≤ a) (v : ℂ) :
    airyEnv a v ≤ (1 + ‖v‖) * Real.exp (-(airyZeta v).re) := by
  rw [airyEnv]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  calc (1 + ‖v‖) ^ (-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg v])
        (by linarith)
    _ ≤ 1 + ‖v‖ := by linarith [norm_nonneg v]

/-- The inductive package for `T_k`. -/
def AiryTailProps (k : ℕ) : Prop :=
  ContinuousOn (airyTail k) {v | 0 ≤ v.re} ∧
  (∃ C, 0 ≤ C ∧ ∀ v : ℂ, 0 ≤ v.re → ‖airyTail k v‖ ≤ C * airyEnv (1 / 4 + k / 2) v) ∧
  ∃ f' : ℂ → ℂ, (∀ v : ℂ, 0 < v.re → HasDerivAt (airyTail k) (f' v) v) ∧
    ContinuousOn f' {v | 0 < v.re} ∧
    ∃ C', 0 ≤ C' ∧ ∀ v : ℂ, 0 < v.re → ‖f' v‖ ≤ C' * ((1 + ‖v‖) * Real.exp (-(airyZeta v).re))

theorem airyTailProps_zero : AiryTailProps 0 := by
  obtain ⟨K, hK, hKb⟩ := exists_airyAi_env
  obtain ⟨K', hK', hK'b⟩ := exists_airyAiD_env
  refine ⟨differentiable_airyAi.continuous.continuousOn, ⟨K, hK, fun v hv => ?_⟩,
    airyAiD, fun v _ => hasDerivAt_airyAi v,
    (continuous_iff_continuousAt.2 fun z => (hasDerivAt_airyAiD z).continuousAt).continuousOn,
    K', hK', fun v hv => hK'b v hv.le⟩
  have := hKb v hv
  simp only [airyTail]
  simpa using this

theorem airyTailProps_succ {k : ℕ} (h : AiryTailProps k) :
    AiryTailProps (k + 1) ∧ ∀ w : ℂ, 0 < w.re → HasDerivAt (airyTail (k + 1)) (-airyTail k w) w := by
  obtain ⟨hc, ⟨C, hC, hCb⟩, f', hd, hf'c, C', hC', hC'b⟩ := h
  have ha : (0 : ℝ) ≤ 1 / 4 + k / 2 := by positivity
  have hderiv : ∀ w : ℂ, 0 < w.re → HasDerivAt (airyTail (k + 1)) (-airyTail k w) w :=
    fun w hw => hasDerivAt_tail ha hc hd hf'c hCb hC'b hC' hw
  refine ⟨⟨continuousOn_tail ha hc hCb, ⟨C * 6 * Real.exp (1 / 6), by positivity, fun v hv => ?_⟩,
    fun v => -airyTail k v, hderiv, (hc.mono fun v (hv : v ∈ {v : ℂ | 0 < v.re}) => le_of_lt hv.out).neg,
    C, hC, fun v hv => ?_⟩, hderiv⟩
  · have := norm_tail_integral_le ha hCb hv
    rw [show (1 / 4 : ℝ) + k / 2 + 1 / 2 = 1 / 4 + ((k + 1 : ℕ) : ℝ) / 2 by push_cast; ring] at this
    exact this
  · rw [norm_neg]
    exact (hCb v hv.le).trans (mul_le_mul_of_nonneg_left (airyEnv_le_lin ha v) hC)

theorem airyTailProps_all (k : ℕ) : AiryTailProps k := by
  induction k with
  | zero => exact airyTailProps_zero
  | succ k ih => exact (airyTailProps_succ ih).1

theorem hasDerivAt_airyTail_succ (k : ℕ) {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt (airyTail (k + 1)) (-airyTail k w) w :=
  (airyTailProps_succ (airyTailProps_all k)).2 w hw

/-! ### The ray `t e^{πi/3}` -/

/-- `e^{πi/3}`. -/
noncomputable def airyRayE : ℂ := cexp (π * I / 3)

theorem airyRayE_ne : airyRayE ≠ 0 := Complex.exp_ne_zero _

theorem airyRayE_re : airyRayE.re = 1 / 2 := by
  rw [airyRayE, show (π : ℂ) * I / 3 = ((π / 3 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]

theorem norm_airyRayE : ‖airyRayE‖ = 1 := by
  rw [airyRayE, show (π : ℂ) * I / 3 = ((π / 3 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

theorem re_ray {t : ℝ} : ((t : ℂ) * airyRayE).re = t / 2 := by
  simp [airyRayE_re, Complex.mul_re]; ring

theorem norm_ray {t : ℝ} (ht : 0 ≤ t) : ‖(t : ℂ) * airyRayE‖ = t := by
  rw [norm_mul, norm_airyRayE, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]

theorem re_airyZeta_ray {t : ℝ} (ht : 0 ≤ t) : (airyZeta ((t : ℂ) * airyRayE)).re = 0 := by
  rcases ht.lt_or_eq with ht | rfl
  · have hlog : log ((t : ℂ) * airyRayE) = (Real.log t : ℂ) + π * I / 3 := by
      rw [log_ofReal_mul ht airyRayE_ne, airyRayE, Complex.log_exp]
      · simp; linarith [Real.pi_pos]
      · simp; linarith [Real.pi_pos]
    have h0 : (t : ℂ) * airyRayE ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 ht.ne') airyRayE_ne
    rw [airyZeta, cpow_def_of_ne_zero h0, hlog]
    have : ((Real.log t : ℂ) + π * I / 3) * (3 / 2) = ((3 / 2 * Real.log t : ℝ) : ℂ) +
        ((π / 2 : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp
    rw [show (3 / 2 : ℂ) * (Real.log t : ℂ) = ((3 / 2 * Real.log t : ℝ) : ℂ) by push_cast; ring]
    exact Complex.exp_ofReal_im _
  · simp [airyZeta, zero_cpow (by norm_num : (3 / 2 : ℂ) ≠ 0)]

theorem airyEnv_ray (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    airyEnv a ((t : ℂ) * airyRayE) = (1 + t) ^ (-a) := by
  rw [airyEnv, norm_ray ht, re_airyZeta_ray ht, neg_zero, Real.exp_zero, mul_one]

/-- `Ai(−t) = 2ℜ(e^{πi/3} Ai(t e^{πi/3}))` (9.2.12). -/
theorem airyAi_neg_eq_ray (t : ℝ) :
    Airy.Ai (-t) = 2 * (airyRayE * airyAi ((t : ℂ) * airyRayE)).re := by
  have h := dlmf_9_2_12 (-(t : ℂ))
  have hpi : cexp (π * I) = -1 := Complex.exp_pi_mul_I
  have he1 : cexp (-(2 * π * I / 3)) = -airyRayE := by
    rw [airyRayE, show π * I / 3 = -(2 * π * I / 3) + π * I by ring, Complex.exp_add, hpi]; ring
  have he2 : cexp (2 * π * I / 3) = -conj airyRayE := by
    rw [airyRayE, ← Complex.exp_conj, show 2 * π * I / 3 = conj (π * I / 3) + π * I by
      simp [map_div₀, map_ofNat]; ring, Complex.exp_add, hpi]; ring
  rw [he1, he2] at h
  have hc : airyAi (-(t : ℂ) * -conj airyRayE) = conj (airyAi ((t : ℂ) * airyRayE)) := by
    rw [← airyAi_conj]; congr 1; simp
  rw [show -(t : ℂ) * -airyRayE = (t : ℂ) * airyRayE by ring, hc] at h
  have hA : airyAi (-(t : ℂ)) = (Airy.Ai (-t) : ℂ) := by rw [← airyAi_ofReal]; push_cast; rfl
  rw [hA] at h
  have h2 : (Airy.Ai (-t) : ℂ) = airyRayE * airyAi ((t : ℂ) * airyRayE) +
      conj (airyRayE * airyAi ((t : ℂ) * airyRayE)) := by
    rw [map_mul]; linear_combination h
  rw [Complex.add_conj] at h2
  exact_mod_cast h2

/-! ### The real repeated integrals along the ray -/

/-- `J_k(t) = 2ℜ(e^{(1−k)πi/3} T_k(t e^{πi/3}))`. -/
noncomputable def airyRepJ (k : ℕ) (t : ℝ) : ℝ :=
  2 * (cexp ((1 - k) * π * I / 3) * airyTail k ((t : ℂ) * airyRayE)).re

theorem airyRepJ_zero (t : ℝ) : airyRepJ 0 t = Airy.Ai (-t) := by
  rw [airyAi_neg_eq_ray, airyRepJ]; simp [airyTail, airyRayE]

theorem hasDerivAt_airyRayE_ray (t : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ) * airyRayE) airyRayE t := by
  simpa using ((hasDerivAt_id (t : ℂ)).mul_const airyRayE).comp_ofReal

theorem hasDerivAt_airyRepJ (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (airyRepJ (k + 1)) (-airyRepJ k t) t := by
  have h1 := (hasDerivAt_airyTail_succ k (w := (t : ℂ) * airyRayE)
    (by rw [re_ray]; linarith)).comp t (hasDerivAt_airyRayE_ray t)
  have h2 := (h1.const_mul (cexp ((1 - ((k + 1 : ℕ) : ℂ)) * π * I / 3)))
  have h3 := ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h2).const_mul 2)
  have e : cexp ((1 - ((k + 1 : ℕ) : ℂ)) * π * I / 3) * airyRayE = cexp ((1 - k) * π * I / 3) := by
    rw [airyRayE, ← Complex.exp_add]; congr 1; push_cast; ring
  refine h3.congr_deriv ?_
  simp only [reCLM_apply, airyRepJ]
  rw [show cexp ((1 - ((k + 1 : ℕ) : ℂ)) * π * I / 3) * (-airyTail k ((t : ℂ) * airyRayE) * airyRayE) =
    -(cexp ((1 - ((k + 1 : ℕ) : ℂ)) * π * I / 3) * airyRayE * airyTail k ((t : ℂ) * airyRayE)) by ring,
    e, neg_re]
  ring

theorem continuousOn_airyRepJ (k : ℕ) : ContinuousOn (airyRepJ k) (Ici 0) := by
  have hc := (airyTailProps_all k).1
  have : ContinuousOn (fun t : ℝ => airyTail k ((t : ℂ) * airyRayE)) (Ici 0) :=
    hc.comp (Continuous.continuousOn (by fun_prop)) fun t (ht : 0 ≤ t) => by
      show 0 ≤ ((t : ℂ) * airyRayE).re; rw [re_ray]; linarith
  exact ((continuous_re.comp_continuousOn (this.const_smul (cexp ((1 - k) * π * I / 3)))).const_smul
    (2 : ℝ)).congr fun t _ => by simp [airyRepJ]

theorem tendsto_airyRepJ (k : ℕ) : Tendsto (airyRepJ k) atTop (𝓝 0) := by
  obtain ⟨-, ⟨C, hC, hCb⟩, -⟩ := airyTailProps_all k
  have ha : 0 < (1 / 4 : ℝ) + k / 2 := by positivity
  have hb : ∀ᶠ t : ℝ in atTop, ‖airyRepJ k t‖ ≤ 2 * C * (1 + t) ^ (-(1 / 4 + k / 2 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h := hCb ((t : ℂ) * airyRayE) (by rw [re_ray]; linarith)
    rw [airyEnv_ray _ ht] at h
    rw [airyRepJ, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hn : ‖cexp ((1 - k) * π * I / 3)‖ = 1 := by
      rw [show (1 - (k : ℂ)) * π * I / 3 = (((1 - k) * π / 3 : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    calc 2 * |(cexp ((1 - k) * π * I / 3) * airyTail k ((t : ℂ) * airyRayE)).re|
        ≤ 2 * ‖cexp ((1 - k) * π * I / 3) * airyTail k ((t : ℂ) * airyRayE)‖ := by
          gcongr; exact abs_re_le_norm _
      _ ≤ 2 * (C * (1 + t) ^ (-(1 / 4 + k / 2 : ℝ))) := by rw [norm_mul, hn, one_mul]; gcongr
      _ = _ := by ring
  refine squeeze_zero_norm' hb ?_
  have h1 : Tendsto (fun t : ℝ => 1 + t) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
  have := ((tendsto_rpow_neg_atTop ha).comp h1).const_mul (2 * C)
  simpa using this

/-! ### `T_n(0)` -/

theorem airyTail_ofReal_im (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : (airyTail k x).im = 0 := by
  induction k generalizing x with
  | zero => simp [airyTail, airyAi_ofReal]
  | succ k ih =>
    obtain ⟨hc, ⟨C, hC, hCb⟩, -⟩ := airyTailProps_all k
    have hint := integrableOn_tail (show (0 : ℝ) ≤ 1 / 4 + k / 2 by positivity) hc hCb
      (v := (x : ℂ)) (by simpa using hx)
    show (∫ s in Ioi (0 : ℝ), airyTail k ((x : ℂ) + s)).im = 0
    rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint]
    refine (setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_).trans (integral_zero _ _)
    simp only [Complex.imCLM_apply]
    rw [show (x : ℂ) + s = ((x + s : ℝ) : ℂ) by push_cast; ring]
    exact ih (by linarith)

theorem exists_norm_airyTail_real_le (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → ‖airyTail k s‖ ≤ C * Real.exp (-(1 / 6 * s)) := by
  obtain ⟨-, ⟨C, hC, hCb⟩, -⟩ := airyTailProps_all k
  refine ⟨C * Real.exp (1 / 6), by positivity, fun s hs => ?_⟩
  have h1 := hCb s (by simpa using hs)
  have h2 := airyEnv_le_lin (show (0 : ℝ) ≤ 1 / 4 + k / 2 by positivity) (s : ℂ)
  have h3 : airyEnv (1 / 4 + k / 2) (s : ℂ) ≤ Real.exp (-(airyZeta s).re) := by
    rw [airyEnv]
    refine mul_le_of_le_one_left (Real.exp_pos _).le
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (s : ℂ)]) (by
        have : (0 : ℝ) ≤ 1 / 4 + k / 2 := by positivity
        linarith))
  have h4 := exp_neg_re_airyZeta_add_le (v := 0) (le_refl _) hs
  simp only [zero_add, norm_zero, add_zero, Real.sqrt_one] at h4
  rw [show (airyZeta 0).re = 0 by simp [airyZeta, zero_cpow (by norm_num : (3 / 2 : ℂ) ≠ 0)],
    neg_zero, Real.exp_zero, one_mul] at h4
  have h5 : Real.exp (-(1 / 6) * s + 1 / 6) = Real.exp (1 / 6) * Real.exp (-(1 / 6 * s)) := by
    rw [← Real.exp_add]; ring_nf
  rw [h5] at h4
  calc ‖airyTail k s‖ ≤ C * airyEnv (1 / 4 + k / 2) (s : ℂ) := h1
    _ ≤ C * (Real.exp (1 / 6) * Real.exp (-(1 / 6 * s))) := by gcongr; exact h3.trans h4
    _ = _ := by ring

theorem integrableOn_pow_mul_airyTail (p k : ℕ) :
    IntegrableOn (fun s : ℝ => (s : ℂ) ^ p * airyTail k s) (Ioi 0) := by
  obtain ⟨C, hC, hCb⟩ := exists_norm_airyTail_real_le k
  obtain ⟨hc, -⟩ := airyTailProps_all k
  refine ((integrableOn_pow_mul_exp_neg_mul p (by norm_num : (0 : ℝ) < 1 / 6)).const_mul C).mono' ?_
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s (hs : 0 < s) => ?_))
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (Continuous.continuousOn (by fun_prop)).mul
      (hc.comp (Continuous.continuousOn continuous_ofReal) fun t (ht : 0 < t) => ?_)
    show 0 ≤ (t : ℂ).re; simp; linarith
  · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    calc s ^ p * ‖airyTail k s‖ ≤ s ^ p * (C * Real.exp (-(1 / 6 * s))) := by
          gcongr; exact hCb s hs.le
      _ = C * (s ^ p * Real.exp (-(1 / 6 * s))) := by ring

/-- Integration by parts: `∫₀^∞ s^m/m! T_{j+1}(s) ds = ∫₀^∞ s^{m+1}/(m+1)! T_j(s) ds`. -/
theorem integral_pow_airyTail_succ (m j : ℕ) :
    ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ m / m ! * airyTail (j + 1) s =
      ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (m + 1) / (m + 1) ! * airyTail j s := by
  have hf : ((m + 1) ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hf' : (m ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun s : ℝ => (s : ℂ) ^ (m + 1) / (m + 1) !)
      ((x : ℂ) ^ m / m !) x := fun x _ => by
    have := ((hasDerivAt_pow (m + 1) (x : ℂ)).div_const ((m + 1) ! : ℂ)).comp_ofReal
    refine this.congr_deriv ?_
    rw [Nat.factorial_succ]; push_cast
    field_simp
  have hv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun s : ℝ => airyTail (j + 1) s)
      (-airyTail j x) x := fun x (hx : 0 < x) =>
    (hasDerivAt_airyTail_succ j (w := (x : ℂ)) (by simpa using hx)).comp_ofReal
  have hint1 : IntegrableOn ((fun s : ℝ => (s : ℂ) ^ (m + 1) / (m + 1) !) *
      fun s : ℝ => -airyTail j s) (Ioi 0) := by
    have := ((integrableOn_pow_mul_airyTail (m + 1) j).const_mul (-(1 / ((m + 1) ! : ℂ))))
    refine IntegrableOn.congr_fun this (fun s _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply]; ring
  have hint2 : IntegrableOn ((fun s : ℝ => (s : ℂ) ^ m / m !) *
      fun s : ℝ => airyTail (j + 1) s) (Ioi 0) := by
    have := ((integrableOn_pow_mul_airyTail m (j + 1)).const_mul (1 / (m ! : ℂ)))
    refine IntegrableOn.congr_fun this (fun s _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply]; ring
  have hzero : Tendsto ((fun s : ℝ => (s : ℂ) ^ (m + 1) / (m + 1) !) *
      fun s : ℝ => airyTail (j + 1) s) (𝓝[>] 0) (𝓝 0) := by
    have hc := (airyTailProps_all (j + 1)).1
    have h1 : ContinuousWithinAt (fun s : ℝ => airyTail (j + 1) s) (Ici 0) 0 :=
      (hc.comp (Continuous.continuousOn continuous_ofReal) fun t (ht : t ∈ Ici (0 : ℝ)) => by
        show 0 ≤ (t : ℂ).re; simpa using ht.out) 0 (show (0 : ℝ) ∈ Ici 0 from le_rfl)
    have h2 : Tendsto (fun s : ℝ => (s : ℂ) ^ (m + 1) / (m + 1) !) (𝓝[>] 0) (𝓝 0) := by
      have := ((continuous_ofReal.pow (m + 1)).div_const ((m + 1) ! : ℂ)).tendsto 0
      simp at this
      exact this.mono_left nhdsWithin_le_nhds
    have := h2.mul (h1.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
    rw [zero_mul] at this
    exact this
  have hinf : Tendsto ((fun s : ℝ => (s : ℂ) ^ (m + 1) / (m + 1) !) *
      fun s : ℝ => airyTail (j + 1) s) atTop (𝓝 0) := by
    obtain ⟨C, hC, hCb⟩ := exists_norm_airyTail_real_le (j + 1)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb : ∀ᶠ s : ℝ in atTop, ‖((fun s : ℝ => (s : ℂ) ^ (m + 1) / (m + 1) !) *
        fun s : ℝ => airyTail (j + 1) s) s‖ ≤
        C / (m + 1) ! * (s ^ (m + 1) * Real.exp (-(1 / 6 * s))) := by
      filter_upwards [eventually_ge_atTop 0] with s hs
      simp only [Pi.mul_apply]
      rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs,
        Complex.norm_natCast]
      have := hCb s hs
      have hpf : (0 : ℝ) < (m + 1) ! := by exact_mod_cast Nat.factorial_pos _
      calc s ^ (m + 1) / ((m + 1) ! : ℝ) * ‖airyTail (j + 1) s‖
          ≤ s ^ (m + 1) / ((m + 1) ! : ℝ) * (C * Real.exp (-(1 / 6 * s))) := by gcongr
        _ = _ := by ring
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb ?_
    have := (tendsto_pow_mul_exp_neg_mul_atTop (m + 1) (by norm_num : (0 : ℝ) < 1 / 6)).const_mul
      (C / (m + 1) !)
    simpa using this
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hu hv hint1 hint2 hzero hinf
  simp only [sub_zero, zero_sub, mul_neg, MeasureTheory.integral_neg, neg_inj] at h
  rw [← h]

theorem integral_pow_airyTail (n : ℕ) : ∀ m j : ℕ, m + j = n →
    ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ m / m ! * airyTail j s =
      ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ n / n ! * airyAi s := by
  intro m j
  induction j generalizing m with
  | zero => intro h; simp only [add_zero] at h; subst h; rfl
  | succ j ih =>
    intro h
    rw [integral_pow_airyTail_succ]
    exact ih (m + 1) (by omega)

/-- `T_{n+1}(0) = ∫₀^∞ sⁿ/n! Ai(s) ds = 1/(3^{(n+3)/3} Γ((n+1)/3 + 2/3))` (9.10.17). -/
theorem airyTail_succ_zero (n : ℕ) :
    airyTail (n + 1) 0 = 1 / ((3 : ℂ) ^ ((((n + 1 : ℕ) : ℂ) + 2) / 3) *
      Gamma (((n + 1 : ℕ) : ℂ) / 3 + 2 / 3)) := by
  have h1 : airyTail (n + 1) 0 = ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ 0 / (0 ! : ℕ) * airyTail n s := by
    show (∫ s in Ioi (0 : ℝ), airyTail n (0 + s)) = _
    simp
  rw [h1, integral_pow_airyTail n 0 n (by omega)]
  have hM := dlmf_9_10_17 (α := ((n + 1 : ℕ) : ℂ)) (by simp; positivity)
  have hfac : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have e : ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (((n + 1 : ℕ) : ℂ) - 1) * (Airy.Ai s : ℂ) =
      ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ n * airyAi s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    rw [airyAi_ofReal, show ((n + 1 : ℕ) : ℂ) - 1 = (n : ℂ) by push_cast; ring, cpow_natCast]
  rw [e, show ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial] at hM
  rw [show ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 by push_cast; ring]
  have e2 : ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ n / (n ! : ℂ) * airyAi s =
      ∫ s in Ioi (0 : ℝ), (1 / (n ! : ℂ)) * ((s : ℂ) ^ n * airyAi s) :=
    setIntegral_congr_fun measurableSet_Ioi fun s _ => by ring
  rw [e2, integral_const_mul, hM]
  field_simp

/-! ### 9.10.22 -/

/-- The repeated integrals `I_0(t) = Ai(−t)`, `I_{k+1}(t) = ∫_t^∞ I_k` (improper). -/
noncomputable def airyRepInt : ℕ → ℝ → ℝ
  | 0 => fun t => Airy.Ai (-t)
  | k + 1 => fun t => limUnder atTop (fun R => ∫ s in t..R, airyRepInt k s)

theorem tendsto_integral_airyRepJ (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun R => ∫ s in t..R, airyRepJ k s) atTop (𝓝 (airyRepJ (k + 1) t)) := by
  have h := ((tendsto_airyRepJ (k + 1)).const_sub (airyRepJ (k + 1) t))
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop t] with R hR
  have hc : ContinuousOn (airyRepJ (k + 1)) (Icc t R) :=
    (continuousOn_airyRepJ (k + 1)).mono fun x (hx : x ∈ Icc t R) => le_trans ht hx.1
  have hc' : ContinuousOn (fun x => -airyRepJ k x) (Icc t R) :=
    ((continuousOn_airyRepJ k).mono fun x (hx : x ∈ Icc t R) => le_trans ht hx.1).neg
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hc
    (fun x hx => hasDerivAt_airyRepJ k (lt_of_le_of_lt ht hx.1))
    (hc'.intervalIntegrable_of_Icc hR)
  rw [intervalIntegral.integral_neg] at this
  linarith

theorem airyRepInt_eq (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : airyRepInt k t = airyRepJ k t := by
  induction k generalizing t with
  | zero => rw [airyRepJ_zero]; rfl
  | succ k ih =>
    show limUnder atTop (fun R => ∫ s in t..R, airyRepInt k s) = _
    refine Tendsto.limUnder_eq ((tendsto_integral_airyRepJ k ht).congr' ?_)
    filter_upwards [eventually_ge_atTop t] with R hR
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hR] at hx
    exact (ih (le_trans ht hx.1)).symm

theorem airyTail_succ_zero_real (n : ℕ) :
    airyTail (n + 1) 0 = ((1 / ((3 : ℝ) ^ ((((n + 1 : ℕ) : ℝ) + 2) / 3) *
      Real.Gamma (((n + 1 : ℕ) : ℝ) / 3 + 2 / 3)) : ℝ) : ℂ) := by
  rw [airyTail_succ_zero]
  push_cast
  rw [ofReal_cpow (by norm_num), ← Complex.Gamma_ofReal]
  push_cast; ring_nf

/-- **DLMF 9.10.22**: the repeated integrals `I_k(t) = ∫_t^∞ I_{k−1}`, `I_0(t) = Ai(−t)`, exist as
improper integrals for `t ≥ 0`, and `∫₀^∞ ∫_t^∞ ⋯ ∫_t^∞ Ai(−t) (dt)ⁿ = I_n(0) =
2 cos((n − 1)π/3)/(3^{(n+2)/3} Γ(n/3 + 2/3))`. -/
theorem dlmf_9_10_22 :
    (∀ k : ℕ, ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun R => ∫ s in t..R, airyRepInt k s) atTop (𝓝 (airyRepInt (k + 1) t))) ∧
    ∀ n : ℕ, 1 ≤ n → airyRepInt n 0 =
      2 * Real.cos ((n - 1) * π / 3) / ((3 : ℝ) ^ (((n : ℝ) + 2) / 3) * Real.Gamma (n / 3 + 2 / 3)) := by
  refine ⟨fun k t ht => ?_, fun n hn => ?_⟩
  · rw [airyRepInt_eq (k + 1) ht]
    refine (tendsto_integral_airyRepJ k ht).congr' ?_
    filter_upwards [eventually_ge_atTop t] with R hR
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hR] at hx
    exact (airyRepInt_eq k (le_trans ht hx.1)).symm
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [airyRepInt_eq _ le_rfl, airyRepJ]
    simp only [ofReal_zero, zero_mul]
    rw [airyTail_succ_zero_real]
    set r := 1 / ((3 : ℝ) ^ ((((m + 1 : ℕ) : ℝ) + 2) / 3) * Real.Gamma (((m + 1 : ℕ) : ℝ) / 3 + 2 / 3))
    have e : (1 - ((m + 1 : ℕ) : ℂ)) * π * I / 3 = ((-(m * π / 3) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [e, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    simp only [r]
    push_cast
    rw [show ((m : ℝ) + 1 - 1) = m by ring]
    field_simp

end Azurite.DLMF
