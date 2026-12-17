/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section7Ai

@[expose] public section

/-!
# DLMF §9.7(ii): the expansion of `Ai′`

Differentiating DLMF 9.5.7, `Ai′(z) = e^{−ζ}/π · (−w J₀(w) − J₁(w)/(2w))` with `w = z^{1/2}`
(`airyAiD_eq`). With `v_{k+1} = u_{k+1} − (6k + 1)/6 · u_k` (`airyV_succ_eq`) the termwise expansions
of `J₀` and `J₁` combine into **9.7.6** (`dlmf_9_7_6`, uniform in `|ph z| ≤ π − δ`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### `Ai′` in terms of `J₀`, `J₁` -/

theorem airySaddleJ_one (w : ℂ) :
    airySaddleJ 1 w = ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ 2 * airySaddleK w t := by
  simp [airySaddleJ]

/-- `Ai′(z) = e^{−ζ}/π · (−w J₀(w) − J₁(w)/(2w))`, `w = z^{1/2}`, in `slitPlane`. -/
theorem airyAiD_eq {z : ℂ} (hz : z ∈ slitPlane) :
    airyAiD z = cexp (-airyZeta z) / π * (-(z ^ (1 / 2 : ℂ) * airySaddleJ 0 (z ^ (1 / 2 : ℂ))) -
      airySaddleJ 1 (z ^ (1 / 2 : ℂ)) / (2 * z ^ (1 / 2 : ℂ))) := by
  have hz0 := slitPlane_ne_zero hz
  have hw0 : z ^ (1 / 2 : ℂ) ≠ 0 := airy_cpow_half_ne_zero hz0
  have hwre := re_cpow_half_pos_of_slitPlane hz
  set G : ℂ → ℂ := fun y => cexp (-(2 / 3 * y ^ (3 / 2 : ℂ))) / π * airySaddleI (y ^ (1 / 2 : ℂ))
  have hG : airyAi =ᶠ[𝓝 z] G := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with y hy using dlmf_9_5_7 hy
  have h32 : HasDerivAt (fun y : ℂ => y ^ (3 / 2 : ℂ)) ((3 / 2) * z ^ (3 / 2 - 1 : ℂ) * 1) z :=
    (hasDerivAt_id z).cpow_const hz
  have h12 : HasDerivAt (fun y : ℂ => y ^ (1 / 2 : ℂ)) ((1 / 2) * z ^ (1 / 2 - 1 : ℂ) * 1) z :=
    (hasDerivAt_id z).cpow_const hz
  have hI := (hasDerivAt_airySaddleI hwre).comp z h12
  have hE := ((h32.const_mul (2 / 3 : ℂ)).neg).cexp
  have hd := (hE.div_const (π : ℂ)).mul hI
  have hu := (hasDerivAt_airyAi z).unique (hd.congr_of_eventuallyEq hG)
  rw [hu]
  have e1 : z ^ (3 / 2 - 1 : ℂ) = z ^ (1 / 2 : ℂ) := by norm_num
  have e2 : z ^ (1 / 2 - 1 : ℂ) = (z ^ (1 / 2 : ℂ))⁻¹ := by
    rw [show (1 / 2 - 1 : ℂ) = -(1 / 2) by norm_num, cpow_neg]
  have e3 : ∫ t in Ioi (0 : ℝ), -(t : ℂ) ^ 2 * airySaddleK (z ^ (1 / 2 : ℂ)) t =
      -airySaddleJ 1 (z ^ (1 / 2 : ℂ)) := by
    rw [airySaddleJ_one, ← integral_neg]; simp only [neg_mul]
  simp only [Function.comp_apply, Pi.neg_apply]
  rw [e1, e2, e3, ← airySaddleJ_zero, airyZeta]
  field_simp
  ring

/-! ### The coefficients `v_k` -/

theorem airyV_succ_eq (k : ℕ) : airyV (k + 1) = airyU (k + 1) - (6 * k + 1) / 6 * airyU k := by
  rw [airyV, airyU]
  push_cast
  have h1 : (1 : ℝ) - 6 * (k + 1) ≠ 0 := by
    have : (0 : ℝ) ≤ k := k.cast_nonneg; intro h; linarith
  field_simp
  ring

theorem sum_airyV (n : ℕ) (ζ : ℂ) :
    ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (airyV k : ℂ) / ζ ^ k =
      ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (airyU k : ℂ) / ζ ^ k +
        ∑ m ∈ Finset.range n, (-1) ^ m * ((6 * m + 1) / 6 * (airyU m : ℂ)) / ζ ^ (m + 1) := by
  induction n with
  | zero => simp [airyV_zero, airyU]
  | succ n ih =>
    rw [Finset.sum_range_succ (fun k => (-1) ^ k * (airyV k : ℂ) / ζ ^ k) (n + 1), ih,
      Finset.sum_range_succ (fun k => (-1) ^ k * (airyU k : ℂ) / ζ ^ k) (n + 1),
      Finset.sum_range_succ (fun m => (-1) ^ m * ((6 * m + 1) / 6 * (airyU m : ℂ)) / ζ ^ (m + 1)) n,
      airyV_succ_eq]
    push_cast
    ring

/-! ### The remainder -/

/-- The normalized remainder `−2√π e^{ζ} z^{−1/4} Ai′(z) − ∑_{k<n} (−1)^k v_k/ζ^k`. -/
noncomputable def airyAiDRem (n : ℕ) (z : ℂ) : ℂ :=
  -(2 * Real.sqrt π * cexp (airyZeta z) / z ^ (1 / 4 : ℂ)) * airyAiD z -
    ∑ k ∈ Finset.range n, (-1) ^ k * (airyV k : ℂ) / airyZeta z ^ k

theorem airyAiDRem_eq {z : ℂ} (hz : z ∈ slitPlane) (n : ℕ) :
    airyAiDRem (n + 1) z = 2 / (Real.sqrt π * (z ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) *
      (z ^ (1 / 2 : ℂ) * (airySaddleJ 0 (z ^ (1 / 2 : ℂ)) -
          ∑ m ∈ Finset.range (n + 1), airySaddleTerm 0 m (z ^ (1 / 2 : ℂ))) +
        (airySaddleJ 1 (z ^ (1 / 2 : ℂ)) -
          ∑ m ∈ Finset.range n, airySaddleTerm 1 m (z ^ (1 / 2 : ℂ))) / (2 * z ^ (1 / 2 : ℂ))) := by
  have hz0 := slitPlane_ne_zero hz
  set w := z ^ (1 / 2 : ℂ) with hw
  have hw0 : w ≠ 0 := airy_cpow_half_ne_zero hz0
  set s := w ^ (1 / 2 : ℂ) with hs
  have hs0 : s ≠ 0 := airy_cpow_half_ne_zero hw0
  have hws : w = s ^ 2 := (sq_cpow_one_half w).symm
  have hsp : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hpi : (π : ℂ) = (Real.sqrt π : ℂ) * (Real.sqrt π : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hE : cexp (airyZeta z) ≠ 0 := Complex.exp_ne_zero _
  have hζ : airyZeta z = 2 / 3 * w ^ 3 := airyZeta_eq z
  -- the sum of the `v` terms
  have hsum : ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (airyV k : ℂ) / airyZeta z ^ k =
      2 / (Real.sqrt π * s) * (w * ∑ m ∈ Finset.range (n + 1), airySaddleTerm 0 m w +
        (∑ m ∈ Finset.range n, airySaddleTerm 1 m w) / (2 * w)) := by
    rw [sum_airyV, mul_add]
    congr 1
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [airySaddleTerm_zero_eq hw0, ← hs, ← hζ, hws]
      field_simp
    · rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [airySaddleTerm_one_eq hw0, airySaddleTerm_zero_eq hw0, ← hs, ← hζ, pow_succ, hζ, hws]
      field_simp
      ring
  rw [airyAiDRem, hsum, airyAiD_eq hz, ← hw, cpow_quarter_eq, ← hw, ← hs, Complex.exp_neg, hpi]
  field_simp
  ring

/-! ### Bounds -/

/-- `Γ(3n + 3/2)/(2·9ⁿ (2n)! b^{3n+1} √b) = (3n + 1/2)/b · √π/(2√b) · u_n/((2/3)b³)ⁿ`. -/
theorem saddle_bound_one_eq {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Real.Gamma (3 * n + ((1 : ℕ) : ℝ) + 1 / 2) /
        (2 * 9 ^ n * ((2 * n)! : ℝ) * b ^ (3 * n + 1) * Real.sqrt b) =
      (3 * n + 1 / 2) / b * (Real.sqrt π / (2 * Real.sqrt b) * (airyU n / (2 / 3 * b ^ 3) ^ n)) := by
  rw [← saddle_bound_eq hb n]
  have hG : Real.Gamma (3 * n + ((1 : ℕ) : ℝ) + 1 / 2) =
      (3 * n + 1 / 2) * Real.Gamma (3 * n + 0 + 1 / 2) := by
    rw [show (3 * n + ((1 : ℕ) : ℝ) + 1 / 2) = (3 * n + 0 + 1 / 2) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity)]
    ring
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hf : (0 : ℝ) < ((2 * n)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [hG, pow_succ]
  simp only [add_zero]
  field_simp

/-- **Error bound** for (9.7.6) in `slitPlane`: with `c = cos(ph z/2)`,
`|−2√π e^{ζ} z^{−1/4} Ai′(z) − ∑_{k≤n} (−1)^k v_k/ζ^k| ≤
(u_{n+1} + (6n + 1)u_n/6)/(|ζ|^{n+1} c^{3(n+1)} c^{1/2})`. -/
theorem norm_airyAiDRem_le {z : ℂ} (hz : z ∈ slitPlane) (n : ℕ) :
    ‖airyAiDRem (n + 1) z‖ ≤ (airyU (n + 1) + (6 * n + 1) / 6 * airyU n) /
      (‖airyZeta z‖ ^ (n + 1) * Real.cos (arg z / 2) ^ (3 * (n + 1)) *
        Real.sqrt (Real.cos (arg z / 2))) := by
  have hz0 := slitPlane_ne_zero hz
  set w := z ^ (1 / 2 : ℂ) with hw
  have hw0 : w ≠ 0 := airy_cpow_half_ne_zero hz0
  set c := Real.cos (arg z / 2) with hc
  have hc0 : 0 < c := cos_half_arg_pos hz
  have hc1 : c ≤ 1 := Real.cos_le_one _
  set W := ‖w‖ with hW
  have hW0 : 0 < W := norm_pos_iff.2 hw0
  have hb : w.re = W * c := re_cpow_half_eq hz0
  have hb0 : 0 < w.re := by rw [hb]; positivity
  have hJ0 := norm_airySaddleJ_sub_le (n + 1) 0 hb0
  rw [Nat.cast_zero, saddle_bound_eq hb0] at hJ0
  have hJ1 := norm_airySaddleJ_sub_le n 1 hb0
  rw [saddle_bound_one_eq hb0] at hJ1
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have hsW : 0 < Real.sqrt W := Real.sqrt_pos.2 hW0
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc0
  have hX : ‖airyZeta z‖ = 2 / 3 * W ^ 3 := by rw [norm_airyZeta]
  have hk : ∀ k : ℕ, (2 / 3 * w.re ^ 3) ^ k = (2 / 3 * W ^ 3) ^ k * c ^ (3 * k) := by
    intro k; rw [hb, mul_pow W c, ← mul_assoc, mul_pow _ (c ^ 3), pow_mul]
  have hsb : Real.sqrt w.re = Real.sqrt W * Real.sqrt c := by rw [hb, Real.sqrt_mul hW0.le]
  have hu0 := airyU_pos n
  have hu1 := airyU_pos (n + 1)
  rw [airyAiDRem_eq hz, ← hw]
  calc ‖2 / (Real.sqrt π * w ^ (1 / 2 : ℂ)) *
        (w * (airySaddleJ 0 w - ∑ m ∈ Finset.range (n + 1), airySaddleTerm 0 m w) +
          (airySaddleJ 1 w - ∑ m ∈ Finset.range n, airySaddleTerm 1 m w) / (2 * w))‖
      ≤ 2 / (Real.sqrt π * Real.sqrt W) *
        (W * (Real.sqrt π / (2 * Real.sqrt w.re) *
            (airyU (n + 1) / (2 / 3 * w.re ^ 3) ^ (n + 1))) +
          (3 * n + 1 / 2) / w.re * (Real.sqrt π / (2 * Real.sqrt w.re) *
            (airyU n / (2 / 3 * w.re ^ 3) ^ n)) / (2 * W)) := by
        rw [norm_mul]
        have e : ‖(2 : ℂ) / (Real.sqrt π * w ^ (1 / 2 : ℂ))‖ = 2 / (Real.sqrt π * Real.sqrt W) := by
          rw [norm_div, norm_mul, airy_norm_cpow_half hw0, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hsp, ← hW]; norm_num
        rw [e]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_))
          (by positivity)
        · rw [norm_mul, ← hW]; exact mul_le_mul_of_nonneg_left hJ0 hW0.le
        · rw [norm_div, norm_mul, ← hW]; norm_num
          exact div_le_div_of_nonneg_right hJ1 (by positivity)
    _ = airyU (n + 1) / (‖airyZeta z‖ ^ (n + 1) * c ^ (3 * (n + 1)) * Real.sqrt c) +
          (6 * n + 1) / 6 * airyU n / (‖airyZeta z‖ ^ (n + 1) * c ^ (3 * n + 1) * Real.sqrt c) := by
        rw [hk, hk, hsb, hX, hb]
        field_simp
        rw [Real.sq_sqrt hW0.le]
        ring
    _ ≤ airyU (n + 1) / (‖airyZeta z‖ ^ (n + 1) * c ^ (3 * (n + 1)) * Real.sqrt c) +
          (6 * n + 1) / 6 * airyU n / (‖airyZeta z‖ ^ (n + 1) * c ^ (3 * (n + 1)) * Real.sqrt c) := by
        have hXp : 0 < ‖airyZeta z‖ := by rw [hX]; positivity
        have hp : c ^ (3 * (n + 1)) ≤ c ^ (3 * n + 1) :=
          pow_le_pow_of_le_one hc0.le hc1 (show 3 * n + 1 ≤ 3 * (n + 1) by omega)
        refine add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity))
          (by positivity)
    _ = _ := by ring

/-- **DLMF 9.7.6**: `Ai′(z) ∼ −z^{1/4} e^{−ζ}/(2√π) ∑ (−1)^k v_k/ζ^k` as `z → ∞`, uniformly in
`|ph z| ≤ π − δ`: the normalized remainder after `n + 1` terms is bounded by
`(u_{n+1} + (6n + 1)u_n/6)/(|ζ|^{n+1} sin(δ/2)^{3(n+1) + 1/2})`. -/
theorem dlmf_9_7_6 {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) (n : ℕ) {z : ℂ}
    (hz : z ∈ closedSectorDLMF 0 (π - δ)) :
    ‖-(2 * Real.sqrt π * cexp (airyZeta z) / z ^ (1 / 4 : ℂ)) * airyAiD z -
        ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (airyV k : ℂ) / airyZeta z ^ k‖ ≤
      (airyU (n + 1) + (6 * n + 1) / 6 * airyU n) / (‖airyZeta z‖ ^ (n + 1) *
        Real.sin (δ / 2) ^ (3 * (n + 1)) * Real.sqrt (Real.sin (δ / 2))) := by
  have hs := mem_slitPlane_of_mem_sector hδ hz
  have hz0 := slitPlane_ne_zero hs
  have hsin : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hle := sin_le_cos_half_arg hδ hδπ hz
  have hζ : 0 < ‖airyZeta z‖ := by
    rw [norm_airyZeta]
    have := norm_pos_iff.2 (airy_cpow_half_ne_zero hz0)
    positivity
  refine (norm_airyAiDRem_le hs n).trans ?_
  have := airyU_pos n
  have := airyU_pos (n + 1)
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  have := cos_half_arg_pos hs
  gcongr

/-! ### §9.7(v): the remainders `R_n`, `S_n` -/

/-- **DLMF 9.7.18**: `Ai(z) = e^{−ζ}/(2√π z^{1/4}) (∑_{k<n} (−1)^k u_k/ζ^k + R_n(z))`, with
`R_n = airyAiRem n`. -/
theorem dlmf_9_7_18 {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    airyAi z = cexp (-airyZeta z) / (2 * Real.sqrt π * z ^ (1 / 4 : ℂ)) *
      (∑ k ∈ Finset.range n, (-1) ^ k * (airyU k : ℂ) / airyZeta z ^ k + airyAiRem n z) := by
  have hq : z ^ (1 / 4 : ℂ) ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; tauto
  have hsp : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [airyAiRem, Complex.exp_neg]
  field_simp
  ring

/-- **DLMF 9.7.19**: `Ai′(z) = −z^{1/4} e^{−ζ}/(2√π) (∑_{k<n} (−1)^k v_k/ζ^k + S_n(z))`, with
`S_n = airyAiDRem n`. -/
theorem dlmf_9_7_19 {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    airyAiD z = -(z ^ (1 / 4 : ℂ) * cexp (-airyZeta z) / (2 * Real.sqrt π)) *
      (∑ k ∈ Finset.range n, (-1) ^ k * (airyV k : ℂ) / airyZeta z ^ k + airyAiDRem n z) := by
  have hq : z ^ (1 / 4 : ℂ) ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; tauto
  have hsp : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [airyAiDRem, Complex.exp_neg]
  field_simp
  ring

end Azurite.DLMF
