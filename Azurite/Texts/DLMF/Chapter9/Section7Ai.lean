/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section7Saddle
public import Azurite.Texts.DLMF.Chapter9.Section5Bessel
public import Azurite.Texts.DLMF.Chapter2.Section1Ritt

@[expose] public section

/-!
# DLMF §9.7(ii)–(iii): the expansion of `Ai`

With `w = z^{1/2}` and `ζ = (2/3) z^{3/2} = (2/3) w³`, DLMF 9.5.7 gives
`Ai(z) = e^{−ζ} J₀(w)/π`, and the termwise expansion of `J₀` (`Section7Saddle`) yields

* `airyAi_rem_bound`: for `z ∈ slitPlane`, with `c = cos(ph z/2)`,
  `|2√π z^{1/4} e^{ζ} Ai(z) − ∑_{k<n} (−1)^k u_k/ζ^k| ≤ u_n/(|ζ|ⁿ c^{3n} c^{1/2})`;
* **9.7.5** (`dlmf_9_7_5`): uniformly in `|ph z| ≤ π − δ` (where `c ≥ sin(δ/2)`);
* **§9.7(iii)** for (9.7.5) (`dlmf_9_7_5_real`): for `x > 0` the `n`-th error term is bounded by the
  first neglected term and has its sign;
* **9.7.15** (first inequality, `dlmf_9_7_15_Ai`): `0 ≤ Ai(x) ≤ e^{−ξ}/(2√π x^{1/4})`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Branches -/

theorem cpow_three_halves_eq (z : ℂ) : z ^ (3 / 2 : ℂ) = (z ^ (1 / 2 : ℂ)) ^ 3 := by
  rw [← cpow_nat_mul]; norm_num

theorem cpow_quarter_eq {z : ℂ} : z ^ (1 / 4 : ℂ) = (z ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) := by
  have h1 := neg_pi_lt_arg z
  have h2 := arg_le_pi z
  rw [← cpow_mul]
  · norm_num
  · simp [log_im]; nlinarith [Real.pi_pos]
  · simp [log_im]; nlinarith [Real.pi_pos]

theorem re_cpow_half_eq {z : ℂ} (hz : z ≠ 0) :
    (z ^ (1 / 2 : ℂ)).re = ‖z ^ (1 / 2 : ℂ)‖ * Real.cos (arg z / 2) := by
  rw [cpow_def_of_ne_zero hz, Complex.exp_re, Complex.norm_exp]
  congr 2
  simp [log_im]
  ring

theorem airy_cpow_half_ne_zero {z : ℂ} (hz : z ≠ 0) : z ^ (1 / 2 : ℂ) ≠ 0 := by
  rw [Ne, cpow_eq_zero_iff]; tauto

theorem airyZeta_eq (z : ℂ) : airyZeta z = 2 / 3 * (z ^ (1 / 2 : ℂ)) ^ 3 := by
  rw [airyZeta, cpow_three_halves_eq]

/-! ### The coefficients -/

/-- `Γ(3m + 1/2) = √π (2m)! (27/2)^m u_m`. -/
theorem Gamma_eq_airyU (m : ℕ) :
    Real.Gamma (3 * m + 1 / 2) = Real.sqrt π * ((2 * m)! : ℝ) * (27 / 2) ^ m * airyU m := by
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have hf : (0 : ℝ) < ((2 * m)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [airyU_eq_Gamma]; field_simp

theorem nine_pow_mul (m : ℕ) : (27 / 2 : ℂ) ^ m = 9 ^ m * (3 / 2) ^ m := by
  rw [← mul_pow]; norm_num

/-- `T₀,m(w) = √π/(2w^{1/2}) · (−1)^m u_m/ζ^m` with `ζ = (2/3)w³`. -/
theorem airySaddleTerm_zero_eq {w : ℂ} (hw : w ≠ 0) (m : ℕ) :
    airySaddleTerm 0 m w = (Real.sqrt π : ℂ) / (2 * w ^ (1 / 2 : ℂ)) *
      ((-1) ^ m * (airyU m : ℂ) / (2 / 3 * w ^ 3) ^ m) := by
  have hs : w ^ (1 / 2 : ℂ) ≠ 0 := airy_cpow_half_ne_zero hw
  have hf : ((2 * m)! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hsp : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [airySaddleTerm, Nat.cast_zero, add_zero, Gamma_eq_airyU]
  push_cast
  rw [nine_pow_mul, mul_pow, div_pow, ← pow_mul]
  have h23 : (2 / 3 : ℂ) ^ m * 3 ^ m = 2 ^ m := by rw [← mul_pow]; norm_num
  field_simp
  linear_combination ((airyU m : ℂ) * w ^ (m * 3)) * h23

/-- `T₁,m(w) = (3m + 1/2)/w · T₀,m(w)`. -/
theorem airySaddleTerm_one_eq {w : ℂ} (hw : w ≠ 0) (m : ℕ) :
    airySaddleTerm 1 m w = (3 * m + 1 / 2) / w * airySaddleTerm 0 m w := by
  have hs : w ^ (1 / 2 : ℂ) ≠ 0 := airy_cpow_half_ne_zero hw
  have hf : ((2 * m)! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hG : Real.Gamma (3 * m + (1 : ℕ) + 1 / 2) = (3 * m + 1 / 2) * Real.Gamma (3 * m + 1 / 2) := by
    rw [show (3 * m + (1 : ℕ) + 1 / 2 : ℝ) = (3 * m + 1 / 2) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity)]
  rw [airySaddleTerm, airySaddleTerm, hG, Nat.cast_zero, add_zero]
  push_cast
  field_simp
  ring

/-- The real form: `Γ(3n + 1/2)/(2·9ⁿ (2n)! b^{3n} √b) = √π/(2√b) · u_n/((2/3)b³)ⁿ`. -/
theorem saddle_bound_eq {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Real.Gamma (3 * n + 0 + 1 / 2) / (2 * 9 ^ n * ((2 * n)! : ℝ) * b ^ (3 * n + 0) * Real.sqrt b) =
      Real.sqrt π / (2 * Real.sqrt b) * (airyU n / (2 / 3 * b ^ 3) ^ n) := by
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have hf : (0 : ℝ) < ((2 * n)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [add_zero, add_zero, Gamma_eq_airyU, show (27 / 2 : ℝ) ^ n = 9 ^ n * (3 / 2) ^ n by
    rw [← mul_pow]; norm_num, mul_pow, ← pow_mul]
  field_simp
  have h : (3 / 2 : ℝ) ^ n * (2 / 3) ^ n = 1 := by rw [← mul_pow]; norm_num
  linear_combination (airyU n) * h

/-! ### `Ai` in terms of `J₀` -/

theorem airyAi_sub_sum {z : ℂ} (hz : z ∈ slitPlane) (n : ℕ) :
    airyAi z - cexp (-airyZeta z) / (2 * Real.sqrt π * z ^ (1 / 4 : ℂ)) *
        ∑ k ∈ Finset.range n, (-1) ^ k * (airyU k : ℂ) / airyZeta z ^ k =
      cexp (-airyZeta z) / π * (airySaddleJ 0 (z ^ (1 / 2 : ℂ)) -
        ∑ m ∈ Finset.range n, airySaddleTerm 0 m (z ^ (1 / 2 : ℂ))) := by
  have hz0 := slitPlane_ne_zero hz
  set w := z ^ (1 / 2 : ℂ) with hw
  have hw0 : w ≠ 0 := airy_cpow_half_ne_zero hz0
  have hs : w ^ (1 / 2 : ℂ) ≠ 0 := airy_cpow_half_ne_zero hw0
  have hsp : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hpi : (π : ℂ) = (Real.sqrt π : ℂ) * (Real.sqrt π : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  rw [dlmf_9_5_7 hz, ← airySaddleJ_zero, cpow_quarter_eq, ← hw, airyZeta_eq, ← hw,
    cpow_three_halves_eq, ← hw]
  simp_rw [airySaddleTerm_zero_eq hw0]
  rw [← Finset.mul_sum, hpi]
  field_simp

/-- The normalized remainder `2√π z^{1/4} e^{ζ} Ai(z) − ∑_{k<n} (−1)^k u_k/ζ^k`. -/
noncomputable def airyAiRem (n : ℕ) (z : ℂ) : ℂ :=
  2 * Real.sqrt π * z ^ (1 / 4 : ℂ) * cexp (airyZeta z) * airyAi z -
    ∑ k ∈ Finset.range n, (-1) ^ k * (airyU k : ℂ) / airyZeta z ^ k

theorem airyAiRem_eq {z : ℂ} (hz : z ∈ slitPlane) (n : ℕ) :
    airyAiRem n z = 2 * (z ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) / Real.sqrt π *
      (airySaddleJ 0 (z ^ (1 / 2 : ℂ)) -
        ∑ m ∈ Finset.range n, airySaddleTerm 0 m (z ^ (1 / 2 : ℂ))) := by
  have hz0 := slitPlane_ne_zero hz
  have h := airyAi_sub_sum hz n
  have hq : z ^ (1 / 4 : ℂ) ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; tauto
  have hsp : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hpi : (π : ℂ) = (Real.sqrt π : ℂ) * (Real.sqrt π : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hE : cexp (airyZeta z) ≠ 0 := Complex.exp_ne_zero _
  rw [airyAiRem, ← cpow_quarter_eq]
  rw [sub_eq_iff_eq_add] at h
  rw [h, hpi, Complex.exp_neg]
  field_simp
  ring

/-! ### The bound in `slitPlane` and in sectors -/

theorem airy_norm_cpow_half {w : ℂ} (hw : w ≠ 0) : ‖w ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖w‖ := by
  rw [norm_cpow_of_ne_zero hw]; simp [Real.sqrt_eq_rpow]

theorem norm_airyZeta {z : ℂ} : ‖airyZeta z‖ = 2 / 3 * ‖z ^ (1 / 2 : ℂ)‖ ^ 3 := by
  rw [airyZeta_eq, norm_mul, norm_pow]; norm_num

/-- **Error bound** for (9.7.5) in `slitPlane`: with `c = cos(ph z/2)`,
`|2√π z^{1/4} e^{ζ} Ai(z) − ∑_{k<n} (−1)^k u_k/ζ^k| ≤ u_n/(|ζ|ⁿ c^{3n} c^{1/2})`. -/
theorem norm_airyAiRem_le {z : ℂ} (hz : z ∈ slitPlane) (n : ℕ) :
    ‖airyAiRem n z‖ ≤ airyU n / (‖airyZeta z‖ ^ n * Real.cos (arg z / 2) ^ (3 * n) *
      Real.sqrt (Real.cos (arg z / 2))) := by
  have hz0 := slitPlane_ne_zero hz
  set w := z ^ (1 / 2 : ℂ) with hw
  have hw0 : w ≠ 0 := airy_cpow_half_ne_zero hz0
  set c := Real.cos (arg z / 2) with hc
  have hc0 : 0 < c := cos_half_arg_pos hz
  set W := ‖w‖ with hW
  have hW0 : 0 < W := norm_pos_iff.2 hw0
  have hb : w.re = W * c := re_cpow_half_eq hz0
  have hb0 : 0 < w.re := by rw [hb]; positivity
  have hJ := norm_airySaddleJ_sub_le n 0 hb0
  rw [Nat.cast_zero, saddle_bound_eq hb0] at hJ
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  rw [airyAiRem_eq hz, norm_mul, ← hw, norm_div, norm_mul, airy_norm_cpow_half hw0, ← hW,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsp, norm_airyZeta, ← hw, ← hW]
  refine (mul_le_mul_of_nonneg_left hJ (by positivity)).trans (le_of_eq ?_)
  rw [hb, Real.sqrt_mul hW0.le]
  have hsW : 0 < Real.sqrt W := Real.sqrt_pos.2 hW0
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc0
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  norm_num
  field_simp
  rw [div_pow, mul_pow, ← pow_mul]
  ring_nf
  rw [div_pow, inv_pow]
  ring

theorem arg_abs_le_of_mem_sector {δ : ℝ} {z : ℂ} (hz : z ∈ closedSectorDLMF 0 (π - δ)) :
    z ≠ 0 ∧ |arg z| ≤ π - δ := by
  simpa [closedSectorDLMF] using hz

theorem mem_slitPlane_of_mem_sector {δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz : z ∈ closedSectorDLMF 0 (π - δ)) : z ∈ slitPlane := by
  obtain ⟨hz0, ha⟩ := arg_abs_le_of_mem_sector hz
  refine mem_slitPlane_iff_arg.2 ⟨fun h => ?_, hz0⟩
  rw [h, abs_of_pos Real.pi_pos] at ha; linarith

theorem sin_le_cos_half_arg {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) {z : ℂ}
    (hz : z ∈ closedSectorDLMF 0 (π - δ)) : Real.sin (δ / 2) ≤ Real.cos (arg z / 2) := by
  obtain ⟨-, ha⟩ := arg_abs_le_of_mem_sector hz
  rw [← Real.cos_abs (arg z / 2), abs_div, abs_two, ← Real.cos_pi_div_two_sub]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)

/-- **DLMF 9.7.5**: `Ai(z) ∼ e^{−ζ}/(2√π z^{1/4}) ∑ (−1)^k u_k/ζ^k` as `z → ∞`, uniformly in
`|ph z| ≤ π − δ`: the remainder after `n` terms, normalized by the prefactor, is bounded by
`u_n/(|ζ|ⁿ sin(δ/2)^{3n + 1/2})`. -/
theorem dlmf_9_7_5 {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) (n : ℕ) {z : ℂ}
    (hz : z ∈ closedSectorDLMF 0 (π - δ)) :
    ‖2 * Real.sqrt π * z ^ (1 / 4 : ℂ) * cexp (airyZeta z) * airyAi z -
        ∑ k ∈ Finset.range n, (-1) ^ k * (airyU k : ℂ) / airyZeta z ^ k‖ ≤
      airyU n / (‖airyZeta z‖ ^ n * Real.sin (δ / 2) ^ (3 * n) * Real.sqrt (Real.sin (δ / 2))) := by
  have hs := mem_slitPlane_of_mem_sector hδ hz
  have hz0 := slitPlane_ne_zero hs
  have hsin : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hle := sin_le_cos_half_arg hδ hδπ hz
  have hζ : 0 < ‖airyZeta z‖ := by
    rw [norm_airyZeta]
    have := norm_pos_iff.2 (airy_cpow_half_ne_zero hz0)
    positivity
  refine (norm_airyAiRem_le hs n).trans ?_
  refine div_le_div_of_nonneg_left (airyU_pos n).le (by positivity) ?_
  have := cos_half_arg_pos hs
  gcongr

/-! ### Real argument -/

/-- `ξ = (2/3) x^{3/2}`. -/
noncomputable def airyXi (x : ℝ) : ℝ := 2 / 3 * x ^ (3 / 2 : ℝ)

/-- The prefactor `e^{−ξ}/(2√π x^{1/4})` of (9.7.5) on the positive axis. -/
noncomputable def airyAiPref (x : ℝ) : ℝ := Real.exp (-airyXi x) / (2 * Real.sqrt π * x ^ (1 / 4 : ℝ))

theorem airyXi_pos {x : ℝ} (hx : 0 < x) : 0 < airyXi x := by unfold airyXi; positivity

theorem airyAiPref_pos {x : ℝ} (hx : 0 < x) : 0 < airyAiPref x := by
  unfold airyAiPref; have := Real.sqrt_pos.2 Real.pi_pos; positivity

theorem airyZeta_ofReal {x : ℝ} (hx : 0 < x) : airyZeta x = (airyXi x : ℂ) := by
  rw [airyZeta, airyXi, ofReal_mul, ofReal_cpow hx.le]; push_cast; ring

theorem airyXi_eq_sqrt {x : ℝ} (hx : 0 < x) : airyXi x = 2 / 3 * Real.sqrt x ^ 3 := by
  rw [airyXi, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num

theorem sqrt_sqrt_eq_rpow {x : ℝ} (hx : 0 < x) : Real.sqrt (Real.sqrt x) = x ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]; norm_num

theorem airyAi_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ Airy.Ai x := by
  rw [airyAi_bessel_real hx]
  have := Airy.c₁_pos
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < 2 / 3 by norm_num)
  have := bessT_nonneg (bessZeta_pos hx).le
  positivity

/-- `Ai(x) − P ∑_{k<n} … = e^{−ξ}/π · (J₀(√x) − ∑_{m<n} T₀,m(√x))` as real numbers. -/
theorem airyAi_sub_sum_real {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ((Airy.Ai x - airyAiPref x * ∑ k ∈ Finset.range n, (-1) ^ k * airyU k / airyXi x ^ k : ℝ) : ℂ) =
      (Real.exp (-airyXi x) / π : ℝ) * (airySaddleJ 0 (Real.sqrt x) -
        ∑ m ∈ Finset.range n, airySaddleTerm 0 m (Real.sqrt x)) := by
  have hz : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 hx
  have h := airyAi_sub_sum hz n
  rw [airyZeta_ofReal hx, ofReal_cpow_half hx.le, airyAi_ofReal,
    show (x : ℂ) ^ (1 / 4 : ℂ) = ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) by
      rw [ofReal_cpow hx.le]; push_cast; ring] at h
  rw [airyAiPref]
  push_cast
  linear_combination h

/-- **DLMF §9.7(iii)** for (9.7.5): for `x > 0` the `n`-th error term is bounded in magnitude by
the first neglected term and has the same sign: `0 ≤ (−1)ⁿ ε_n ≤ P u_n/ξⁿ`,
`ε_n = Ai(x) − P ∑_{k<n} (−1)^k u_k/ξ^k`, `P = e^{−ξ}/(2√π x^{1/4})`. -/
theorem dlmf_9_7_5_real {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 ≤ (-1) ^ n * (Airy.Ai x - airyAiPref x * ∑ k ∈ Finset.range n,
        (-1) ^ k * airyU k / airyXi x ^ k) ∧
      (-1) ^ n * (Airy.Ai x - airyAiPref x * ∑ k ∈ Finset.range n,
        (-1) ^ k * airyU k / airyXi x ^ k) ≤ airyAiPref x * (airyU n / airyXi x ^ n) := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have hpi : π = Real.sqrt π * Real.sqrt π := (Real.mul_self_sqrt Real.pi_pos.le).symm
  have hB := saddle_bound_eq hsx n
  rw [← airyXi_eq_sqrt hx, sqrt_sqrt_eq_rpow hx] at hB
  have hPB : Real.exp (-airyXi x) / π * (Real.sqrt π / (2 * x ^ (1 / 4 : ℝ)) *
      (airyU n / airyXi x ^ n)) = airyAiPref x * (airyU n / airyXi x ^ n) := by
    rw [airyAiPref]
    have h2 := Real.sq_sqrt Real.pi_pos.le
    field_simp
    rw [h2]
  have h := airyAi_sub_sum_real hx n
  cases n with
  | zero =>
    have hJ := norm_airySaddleJ_sub_le 0 0 (w := (Real.sqrt x : ℂ)) (by simpa using hsx)
    rw [Nat.cast_zero, ofReal_re, sqrt_sqrt_eq_rpow hx] at hJ
    rw [Nat.cast_zero] at hB
    have hJ' := hJ.trans hB.le
    have hn : ‖((Airy.Ai x - airyAiPref x * ∑ k ∈ Finset.range 0,
        (-1) ^ k * airyU k / airyXi x ^ k : ℝ) : ℂ)‖ ≤ Real.exp (-airyXi x) / π *
        (Real.sqrt π / (2 * x ^ (1 / 4 : ℝ)) * (airyU 0 / airyXi x ^ 0)) := by
      rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left hJ' (by positivity)
    rw [Complex.norm_real, Real.norm_eq_abs, hPB] at hn
    simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero] at hn ⊢
    exact ⟨airyAi_nonneg hx, (le_abs_self _).trans hn⟩
  | succ m =>
    obtain ⟨r, hr, hr0, hrle⟩ := airySaddleJ_real_rem m 0 hsx
    rw [Nat.cast_zero] at hrle
    have hB' := hB
    rw [hr] at h
    have h' : Airy.Ai x - airyAiPref x * ∑ k ∈ Finset.range (m + 1),
        (-1) ^ k * airyU k / airyXi x ^ k = Real.exp (-airyXi x) / π * ((-1) ^ (m + 1) * r) := by
      exact_mod_cast h
    rw [h']
    have hsq : ((-1 : ℝ) ^ (m + 1)) * ((-1) ^ (m + 1)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have e : (-1 : ℝ) ^ (m + 1) * (Real.exp (-airyXi x) / π * ((-1) ^ (m + 1) * r)) =
        Real.exp (-airyXi x) / π * r := by
      linear_combination (Real.exp (-airyXi x) / π * r) * hsq
    rw [e]
    refine ⟨by positivity, ?_⟩
    rw [← hPB]
    refine mul_le_mul_of_nonneg_left (hrle.trans (le_of_eq ?_)) (by positivity)
    rw [← hB', sqrt_sqrt_eq_rpow hx]

/-- **DLMF 9.7.15** (first inequality): `0 ≤ Ai(x) ≤ e^{−ξ}/(2√π x^{1/4})` for `x > 0`. -/
theorem dlmf_9_7_15_Ai {x : ℝ} (hx : 0 < x) : 0 ≤ Airy.Ai x ∧ Airy.Ai x ≤ airyAiPref x := by
  have h := dlmf_9_7_5_real hx 0
  simp only [pow_zero, Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero, one_mul,
    airyU, div_one, mul_one] at h
  exact h

end Azurite.DLMF
