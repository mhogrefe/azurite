/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section11Tricomi
public import Azurite.Texts.DLMF.Chapter5.Section11Gstar

@[expose] public section

/-!
# §8.11(v): `Γ(z, z)` for `|ph z| ≤ 2π − δ` (8.11.12)

`saddleG w = Γ(z + 1, z) z^{−z−1} e^z` (`z = e^w`) has the expansion `saddleSum` on `|ℑw| ≤ π`
(`saddleG_bound`). Across `ph z = π` the connection formula 8.19.18 gives, for `−2π < ℑw < 0`,

`saddleG(w + 2πi) = saddleG(w) − √(2π) e^{−w/2} / Γ*(−z)` (`saddleG_add_two_pi_I`),

`Γ*` the scaled gamma function of 5.11.3. On `ℑw = −π` both sides are known, which gives the
expansion of `1/Γ*` on the positive axis; its coefficients are therefore those of the reciprocal
series (`invStirlingC_eq`: this is the expansion 5.11.4 of `1/Γ*`). Stirling's expansion in
`|ph(−z)| ≤ π − δ` then extends `saddleG_bound` to `π ≤ |ℑw| ≤ 2π − δ` (`saddleG_bound_ext`).

**DLMF 8.11.12**: `dlmf_8_11_12_complex`, for `Γ(z, z) = (Γ(z + 1, z) − z^z e^{−z})/z`.
-/

open Complex Filter Topology Set MeasureTheory PowerSeries
open scoped Real Interval

namespace Azurite.DLMF

/-- The coefficients of the expansion of `1/Γ*(ζ)` in powers of `1/ζ`: the reciprocal of
Stirling's series. -/
noncomputable def invStirlingC (j : ℕ) : ℂ :=
  coeff j (PowerSeries.mk fun k => (BZ.stirlingCoeff k : ℂ))⁻¹

/-- The expansion of `1/Γ*(ζ)` in `|ph ζ| ≤ π − δ`. -/
theorem inv_scaledGamma_expansion {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) (M : ℕ) :
    ∃ C R : ℝ, ∀ ζ : ℂ, |arg ζ| ≤ π - δ → R ≤ ‖ζ‖ →
      ‖(scaledGamma ζ)⁻¹ - ∑ j ∈ Finset.range M, invStirlingC j * ζ⁻¹ ^ j‖ ≤ C * ‖ζ‖⁻¹ ^ M := by
  have h := (isAsympExpansionDLMF_iff.mp (dlmf_5_11_3 hδ hδπ)).inv (tendsto_inv_atInf _)
    (by simp [BZ.stirlingCoeff_zero])
  obtain ⟨C, hC⟩ := (h M).bound
  rw [Filter.eventually_inf_principal,
    (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff] at hC
  obtain ⟨R₀, -, hR₀⟩ := hC
  refine ⟨C, max R₀ 0 + 1, fun ζ harg hR => ?_⟩
  have hζ : ζ ∈ (Metric.closedBall (0 : ℂ) R₀)ᶜ := by
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
    linarith [le_max_left R₀ 0]
  have hζ0 : ζ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hR; linarith [le_max_right R₀ 0]
  have hX : ζ ∈ closedSectorDLMF 0 (π - δ) := by
    refine ⟨hζ0, ?_⟩
    simpa using harg
  have := hR₀ hζ hX
  rw [eval_trunc_eq_sum, norm_pow, norm_inv] at this
  exact this

/-- **Across `ph z = π`**: `saddleG(w + 2πi) = saddleG(w) − √(2π) e^{−w/2}/Γ*(−e^w)`,
`−2π < ℑw < 0`. -/
theorem saddleG_add_two_pi_I {w : ℂ} (h1 : -(2 * π) < w.im) (h2 : w.im < 0) :
    saddleG (w + 2 * π * I) =
      saddleG w - (Real.sqrt (2 * π) : ℂ) * cexp (-(w / 2)) * (scaledGamma (-cexp w))⁻¹ := by
  have hexp : cexp (w + 2 * π * I) = cexp w := by
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hC := eiC_eq (-cexp w) w
  rw [eiC_eq_connConst, connConst] at hC
  have hlog : Complex.log (-cexp w) = w + π * I := by
    rw [show -cexp w = cexp (w + π * I) by rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring]
    exact Complex.log_exp (by simp; linarith) (by simp; linarith)
  have hne : -cexp w ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero w)
  have hsq : ((Real.sqrt (2 * π) : ℝ) : ℂ) * (Real.sqrt (2 * π) : ℝ) = 2 * π := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring
  have hI : cexp (-(π * I / 2)) = -I := by
    rw [Complex.exp_neg, show (π : ℂ) * I / 2 = (π / 2 : ℂ) * I by ring,
      Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have hsg : (scaledGamma (-cexp w))⁻¹ = (Real.sqrt (2 * π) : ℂ) * cexp (cexp w) *
      cexp ((w + π * I) * (-cexp w - 1 / 2)) * (Gamma (-cexp w))⁻¹ := by
    rw [scaledGamma, inv_div, cpow_def_of_ne_zero hne, hlog, neg_neg, div_eq_mul_inv]
  rw [saddleG, saddleG, hexp, hsg]
  simp only [incGammaUpperW]
  rw [show (1 : ℂ) - (cexp w + 1) = -cexp w by ring]
  have e1 : cexp (-((cexp w + 1) * (w + 2 * π * I))) =
      cexp (2 * π * I * -cexp w) * cexp (-((cexp w + 1) * w)) := by
    rw [← Complex.exp_add, show -((cexp w + 1) * (w + 2 * π * I)) =
      (2 * π * I * -cexp w + -((cexp w + 1) * w)) + -(2 * π * I) by ring, Complex.exp_add,
      Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
  have e2 : cexp (-(w / 2)) * cexp (cexp w) * cexp ((w + π * I) * (-cexp w - 1 / 2)) =
      cexp (π * I * -cexp w) * cexp (-((cexp w + 1) * w)) * cexp (cexp w) * -I := by
    rw [← hI, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1; ring
  rw [e1]
  rw [div_eq_mul_inv] at hC
  generalize eiP (-cexp w) (w + 2 * π * I) = X at *
  generalize eiP (-cexp w) w = Y at *
  generalize (Gamma (-cexp w))⁻¹ = g at *
  generalize cexp (2 * π * I * -cexp w) = E2 at *
  linear_combination (cexp (-((cexp w + 1) * w)) * cexp (cexp w)) * hC +
    (g * cexp (-(w / 2)) * cexp (cexp w) * cexp ((w + π * I) * (-cexp w - 1 / 2))) * hsq +
    (2 * π * g) * e2

/-! ### The coefficients of `1/Γ*` -/

theorem cexp_nat_mul_pi_I (n : ℕ) : cexp ((n : ℂ) * (π * I)) = (-1) ^ n := by
  rw [Complex.exp_natCast_mul, Complex.exp_pi_mul_I]

theorem cexp_neg_nat_mul_pi_I (n : ℕ) : cexp (-((n : ℂ) * (π * I))) = (-1) ^ n := by
  rw [Complex.exp_neg, cexp_nat_mul_pi_I, ← inv_pow]; norm_num

theorem cexp_half_pi_I : cexp (π * I / 2) = I := by
  rw [show (π : ℂ) * I / 2 = (π / 2 : ℂ) * I by ring, Complex.exp_pi_div_two_mul_I]

theorem cexp_neg_half_pi_I : cexp (-(π * I / 2)) = -I := by
  rw [Complex.exp_neg, cexp_half_pi_I, Complex.inv_I]

/-- The term `s` of `saddleSum` at `t ∓ πi`. -/
theorem saddleTerm_sub (c : ℝ) (t : ℝ) :
    cexp (-((c : ℂ) * ((t : ℂ) - π * I))) - cexp (-((c : ℂ) * ((t : ℂ) + π * I))) =
      cexp (-((c : ℂ) * t)) * (cexp ((c : ℂ) * (π * I)) - cexp (-((c : ℂ) * (π * I)))) := by
  rw [show -((c : ℂ) * ((t : ℂ) - π * I)) = -((c : ℂ) * t) + (c : ℂ) * (π * I) by ring,
    show -((c : ℂ) * ((t : ℂ) + π * I)) = -((c : ℂ) * t) + -((c : ℂ) * (π * I)) by ring,
    Complex.exp_add, Complex.exp_add]
  ring

theorem saddleSum_sub (M : ℕ) (t : ℝ) :
    saddleSum (2 * M) ((t : ℂ) - π * I) - saddleSum (2 * M) ((t : ℂ) + π * I) =
      2 * I * cexp (-((t : ℂ) / 2)) *
        ∑ j ∈ Finset.range M, (-1) ^ j * (saddleA (2 * j) : ℂ) * cexp (-((j : ℂ) * t)) := by
  induction M with
  | zero => simp [saddleSum]
  | succ M ih =>
    have hsplit : ∀ w : ℂ, saddleSum (2 * (M + 1)) w = saddleSum (2 * M) w +
        (saddleA (2 * M) : ℂ) * cexp (-((((2 * M + 1 : ℕ) : ℝ) / 2 : ℝ) * w)) +
        (saddleA (2 * M + 1) : ℂ) * cexp (-((((2 * M + 1 + 1 : ℕ) : ℝ) / 2 : ℝ) * w)) := by
      intro w
      rw [saddleSum, show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ← saddleSum]
    have he : cexp ((((2 * M + 1 : ℕ) : ℝ) / 2 : ℝ) * (π * I)) = (-1) ^ M * I := by
      rw [show ((((2 * M + 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) * (π * I) = (M : ℂ) * (π * I) + π * I / 2 by
        push_cast; ring, Complex.exp_add, cexp_nat_mul_pi_I, cexp_half_pi_I]
    have he' : cexp (-((((2 * M + 1 : ℕ) : ℝ) / 2 : ℝ) * (π * I))) = (-1) ^ M * -I := by
      rw [show -(((((2 * M + 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) * (π * I)) =
        -((M : ℂ) * (π * I)) + -(π * I / 2) by push_cast; ring, Complex.exp_add,
        cexp_neg_nat_mul_pi_I, cexp_neg_half_pi_I]
    have ho : cexp ((((2 * M + 1 + 1 : ℕ) : ℝ) / 2 : ℝ) * (π * I)) = (-1) ^ (M + 1) := by
      rw [show ((((2 * M + 1 + 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) * (π * I) = ((M + 1 : ℕ) : ℂ) * (π * I) by
        push_cast; ring, cexp_nat_mul_pi_I]
    have ho' : cexp (-((((2 * M + 1 + 1 : ℕ) : ℝ) / 2 : ℝ) * (π * I))) = (-1) ^ (M + 1) := by
      rw [show -(((((2 * M + 1 + 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) * (π * I)) =
        -(((M + 1 : ℕ) : ℂ) * (π * I)) by push_cast; ring, cexp_neg_nat_mul_pi_I]
    have hE : cexp (-((((2 * M + 1 : ℕ) : ℝ) / 2 : ℝ) * (t : ℂ))) =
        cexp (-((t : ℂ) / 2)) * cexp (-((M : ℂ) * t)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h1 := saddleTerm_sub (((2 * M + 1 : ℕ) : ℝ) / 2) t
    have h2 := saddleTerm_sub (((2 * M + 1 + 1 : ℕ) : ℝ) / 2) t
    rw [he, he', hE] at h1
    rw [ho, ho', sub_self, mul_zero] at h2
    rw [hsplit, hsplit, Finset.sum_range_succ]
    linear_combination ih + (saddleA (2 * M) : ℂ) * h1 + (saddleA (2 * M + 1) : ℂ) * h2

/-- The coefficients of `1/Γ*`: `(−1)ʲ 2Γ(j + ½) a_{2j}/√(2π)`. -/
noncomputable def invStirlingA (j : ℕ) : ℝ := (-1) ^ j * (2 * saddleA (2 * j) / Real.sqrt (2 * π))

theorem scaledGamma_exp_bound (M : ℕ) :
    ∃ C R : ℝ, ∀ t : ℝ, R ≤ t →
      ‖(scaledGamma (Real.exp t : ℝ))⁻¹ -
        ∑ j ∈ Finset.range M, (invStirlingA j : ℂ) * cexp (-((j : ℂ) * t))‖ ≤
        C * Real.exp (-(M * t)) := by
  obtain ⟨C, R, hC⟩ := saddleG_bound (2 * M)
  have hs0 : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.2 (by positivity)
  refine ⟨2 * C / Real.sqrt (2 * π), R, fun t ht => ?_⟩
  have hπ := Real.pi_pos
  have hm := hC ((t : ℂ) - π * I) (by simp [abs_of_pos hπ]) (by simpa using ht)
  have hp := hC ((t : ℂ) + π * I) (by simp [abs_of_pos hπ]) (by simpa using ht)
  have hconn := saddleG_add_two_pi_I (w := (t : ℂ) - π * I) (by simp; linarith) (by simp; linarith)
  rw [show (t : ℂ) - π * I + 2 * π * I = (t : ℂ) + π * I by ring] at hconn
  have hz : -cexp ((t : ℂ) - π * I) = ((Real.exp t : ℝ) : ℂ) := by
    rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]; push_cast; ring
  have hy : cexp (-(((t : ℂ) - π * I) / 2)) = I * cexp (-((t : ℂ) / 2)) := by
    rw [show -(((t : ℂ) - π * I) / 2) = π * I / 2 + -((t : ℂ) / 2) by ring, Complex.exp_add,
      cexp_half_pi_I]
  rw [hz, hy] at hconn
  have hsub := saddleSum_sub M t
  simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_zero, add_zero] at hm hp
  set S := (scaledGamma (Real.exp t : ℝ))⁻¹ with hS
  set y := cexp (-((t : ℂ) / 2)) with hy'
  have hy0 : y ≠ 0 := Complex.exp_ne_zero _
  have hsc : ((Real.sqrt (2 * π) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs0.ne'
  have hyn : ‖y‖ = Real.exp (-(t / 2)) := by
    rw [hy', Complex.norm_exp]; simp
  -- `√(2π) i y (S − Σ)` is the difference of the two remainders
  have key : ((Real.sqrt (2 * π) : ℝ) : ℂ) * I * y *
      (S - ∑ j ∈ Finset.range M, (invStirlingA j : ℂ) * cexp (-((j : ℂ) * t))) =
      (saddleG ((t : ℂ) - π * I) - saddleSum (2 * M) ((t : ℂ) - π * I)) -
        (saddleG ((t : ℂ) + π * I) - saddleSum (2 * M) ((t : ℂ) + π * I)) := by
    have hsum : ((Real.sqrt (2 * π) : ℝ) : ℂ) *
        ∑ j ∈ Finset.range M, (invStirlingA j : ℂ) * cexp (-((j : ℂ) * t)) =
        2 * ∑ j ∈ Finset.range M, (-1) ^ j * (saddleA (2 * j) : ℂ) * cexp (-((j : ℂ) * t)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [invStirlingA]; push_cast; field_simp
    linear_combination hconn + hsub - (I * y) * hsum
  have hn := congrArg norm key
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le, Complex.norm_I,
    mul_one, hyn] at hn
  have hle : Real.sqrt (2 * π) * Real.exp (-(t / 2)) *
      ‖S - ∑ j ∈ Finset.range M, (invStirlingA j : ℂ) * cexp (-((j : ℂ) * t))‖ ≤
      2 * (C * Real.exp (-(((2 * M + 1 : ℕ) : ℝ) / 2 * t))) := by
    rw [hn]; exact (norm_sub_le _ _).trans (by linarith)
  have he : Real.exp (-(((2 * M + 1 : ℕ) : ℝ) / 2 * t)) =
      Real.exp (-(t / 2)) * Real.exp (-(M * t)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [he] at hle
  have hpos : 0 < Real.sqrt (2 * π) * Real.exp (-(t / 2)) := by positivity
  rw [← le_div_iff₀' hpos] at hle
  refine hle.trans (le_of_eq ?_)
  field_simp

/-- **DLMF 5.11.4** (the expansion of `1/Γ*`): the coefficients of the reciprocal of Stirling's
series are `(−1)ʲ 2Γ(j + ½) a_{2j}/√(2π)` (`= (−1)ʲ gⱼ`, by 5.11.5). -/
theorem invStirlingC_eq (j : ℕ) : invStirlingC j = (invStirlingA j : ℂ) := by
  have hmain : invStirlingC = fun j => ((invStirlingA j : ℝ) : ℂ) := by
    refine coeff_unique_sqrt
      (f := fun x => (((Real.sqrt x)⁻¹ : ℝ) : ℂ) * (scaledGamma (Real.sqrt x : ℝ))⁻¹)
      (fun N => ?_) (fun N => ?_)
    · obtain ⟨C, R, hC⟩ := inv_scaledGamma_expansion (δ := π / 2) (by positivity)
        (by linarith [Real.pi_pos]) N
      refine ⟨C, (max R 1) ^ 2, fun x hx => ?_⟩
      have hR1 : 1 ≤ max R 1 := le_max_right _ _
      have hsx : max R 1 ≤ Real.sqrt x := by
        rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ max R 1)]; exact Real.sqrt_le_sqrt hx
      have hs0 : 0 < Real.sqrt x := by linarith
      have h := hC (Real.sqrt x : ℝ) (by
        rw [Complex.arg_ofReal_of_nonneg hs0.le, abs_zero]; linarith [Real.pi_pos]) (by
        rw [Complex.norm_real, Real.norm_of_nonneg hs0.le]; exact (le_max_left _ _).trans hsx)
      rw [Complex.norm_real, Real.norm_of_nonneg hs0.le] at h
      have hyp : 0 < (Real.sqrt x)⁻¹ := inv_pos.2 hs0
      have e : (((Real.sqrt x)⁻¹ : ℝ) : ℂ) * (scaledGamma (Real.sqrt x : ℝ))⁻¹ -
          ∑ s ∈ Finset.range N, invStirlingC s * (((Real.sqrt x)⁻¹ ^ (s + 1) : ℝ) : ℂ) =
          (((Real.sqrt x)⁻¹ : ℝ) : ℂ) * ((scaledGamma (Real.sqrt x : ℝ))⁻¹ -
            ∑ j ∈ Finset.range N, invStirlingC j * ((Real.sqrt x : ℝ) : ℂ)⁻¹ ^ j) := by
        rw [mul_sub, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s _ => ?_
        push_cast; ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hyp.le, pow_succ]
      calc (Real.sqrt x)⁻¹ * ‖_‖ ≤ (Real.sqrt x)⁻¹ * (C * (Real.sqrt x)⁻¹ ^ N) :=
            mul_le_mul_of_nonneg_left h hyp.le
        _ = _ := by ring
    · obtain ⟨C, R, hC⟩ := scaledGamma_exp_bound N
      refine ⟨C, (max (Real.exp R) 1) ^ 2, fun x hx => ?_⟩
      have hR1 : 1 ≤ max (Real.exp R) 1 := le_max_right _ _
      have hsx : max (Real.exp R) 1 ≤ Real.sqrt x := by
        rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ max (Real.exp R) 1)]
        exact Real.sqrt_le_sqrt hx
      have hs0 : 0 < Real.sqrt x := by linarith
      have hRt : R ≤ Real.log (Real.sqrt x) := by
        rw [← Real.log_exp R]
        exact Real.log_le_log (Real.exp_pos R) ((le_max_left _ _).trans hsx)
      have h := hC (Real.log (Real.sqrt x)) hRt
      rw [Real.exp_log hs0] at h
      have hyp : 0 < (Real.sqrt x)⁻¹ := inv_pos.2 hs0
      have hpow : ∀ k : ℕ, Real.exp (-(k * Real.log (Real.sqrt x))) = (Real.sqrt x)⁻¹ ^ k := by
        intro k
        rw [← Real.rpow_natCast, Real.inv_rpow hs0.le, ← Real.rpow_neg hs0.le,
          Real.rpow_def_of_pos hs0]
        congr 1; ring
      have e : (((Real.sqrt x)⁻¹ : ℝ) : ℂ) * (scaledGamma (Real.sqrt x : ℝ))⁻¹ -
          ∑ s ∈ Finset.range N, ((invStirlingA s : ℝ) : ℂ) * (((Real.sqrt x)⁻¹ ^ (s + 1) : ℝ) : ℂ) =
          (((Real.sqrt x)⁻¹ : ℝ) : ℂ) * ((scaledGamma (Real.sqrt x : ℝ))⁻¹ -
            ∑ j ∈ Finset.range N, (invStirlingA j : ℂ) *
              cexp (-((j : ℂ) * (Real.log (Real.sqrt x) : ℝ)))) := by
        rw [mul_sub, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [show -((s : ℂ) * ((Real.log (Real.sqrt x) : ℝ) : ℂ)) =
          ((-(s * Real.log (Real.sqrt x)) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp, hpow]
        push_cast; ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hyp.le, pow_succ]
      rw [hpow] at h
      calc (Real.sqrt x)⁻¹ * ‖_‖ ≤ (Real.sqrt x)⁻¹ * (C * (Real.sqrt x)⁻¹ ^ N) :=
            mul_le_mul_of_nonneg_left h hyp.le
        _ = _ := by ring
  exact congrFun hmain j

/-! ### The extension to `π ≤ |ph z| ≤ 2π − δ` -/

theorem norm_saddle_term (s : ℕ) (w : ℂ) :
    ‖(saddleA s : ℂ) * cexp (-((((s + 1 : ℕ) : ℝ) / 2 : ℝ) * w))‖ =
      |saddleA s| * Real.exp (-(((s + 1 : ℕ) : ℝ) / 2 * w.re)) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, neg_re, re_ofReal_mul]

/-- Truncating `saddleSum`. -/
theorem saddleSum_truncate {N N' : ℕ} (h : N ≤ N') {w : ℂ} (hw : 0 ≤ w.re) :
    ‖saddleSum N' w - saddleSum N w‖ ≤
      (∑ s ∈ Finset.range N', |saddleA s|) * Real.exp (-(((N + 1 : ℕ) : ℝ) / 2 * w.re)) := by
  rw [saddleSum, saddleSum, ← Finset.sum_Ico_eq_sub _ h, Finset.sum_mul]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun s hs => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => Finset.mem_range.2 (Finset.mem_Ico.1 hs).2)
      fun s _ _ => by positivity)
  rw [norm_saddle_term]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
  have : ((N + 1 : ℕ) : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Finset.mem_Ico.1 hs).1
  nlinarith

theorem saddleSum_sub_shift (M : ℕ) (w : ℂ) :
    saddleSum (2 * M) w - saddleSum (2 * M) (w + 2 * π * I) =
      2 * cexp (-(w / 2)) *
        ∑ j ∈ Finset.range M, (saddleA (2 * j) : ℂ) * cexp (-((j : ℂ) * w)) := by
  induction M with
  | zero => simp [saddleSum]
  | succ M ih =>
    have hsplit : ∀ w : ℂ, saddleSum (2 * (M + 1)) w = saddleSum (2 * M) w +
        (saddleA (2 * M) : ℂ) * cexp (-((((2 * M + 1 : ℕ) : ℝ) / 2 : ℝ) * w)) +
        (saddleA (2 * M + 1) : ℂ) * cexp (-((((2 * M + 1 + 1 : ℕ) : ℝ) / 2 : ℝ) * w)) := by
      intro w
      rw [saddleSum, show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ← saddleSum]
    have h1 : cexp (-((((2 * M + 1 : ℕ) : ℝ) / 2 : ℝ) * (w + 2 * π * I))) =
        -(cexp (-(w / 2)) * cexp (-((M : ℂ) * w))) := by
      rw [show -(((((2 * M + 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) * (w + 2 * π * I)) =
        -(w / 2) + -((M : ℂ) * w) + -(((2 * M + 1 : ℕ) : ℂ) * (π * I)) by push_cast; ring,
        Complex.exp_add, Complex.exp_add, cexp_neg_nat_mul_pi_I, pow_succ, pow_mul]
      norm_num
    have h1' : cexp (-((((2 * M + 1 : ℕ) : ℝ) / 2 : ℝ) * w)) =
        cexp (-(w / 2)) * cexp (-((M : ℂ) * w)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : cexp (-((((2 * M + 1 + 1 : ℕ) : ℝ) / 2 : ℝ) * (w + 2 * π * I))) =
        cexp (-((((2 * M + 1 + 1 : ℕ) : ℝ) / 2 : ℝ) * w)) := by
      rw [show -(((((2 * M + 1 + 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) * (w + 2 * π * I)) =
        -(((((2 * M + 1 + 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) * w) + -(((2 * (M + 1) : ℕ) : ℂ) * (π * I)) by
        push_cast; ring, Complex.exp_add, cexp_neg_nat_mul_pi_I, pow_mul]
      norm_num
    rw [hsplit, hsplit, h1, h1', h2, Finset.sum_range_succ]
    linear_combination ih

theorem saddleG_bound_shift {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) (N : ℕ) :
    ∃ C R : ℝ, 0 ≤ R ∧ ∀ w : ℂ, -π ≤ w.im → w.im ≤ -δ → R ≤ w.re →
      ‖saddleG (w + 2 * π * I) - saddleSum N (w + 2 * π * I)‖ ≤
        C * Real.exp (-(((N + 1 : ℕ) : ℝ) / 2 * w.re)) := by
  obtain ⟨C₁, R₁, h₁⟩ := saddleG_bound (2 * N)
  obtain ⟨C₂, R₂, h₂⟩ := inv_scaledGamma_expansion hδ hδπ N
  set A := ∑ s ∈ Finset.range (2 * N), |saddleA s| with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set R := max (max R₁ (Real.log (max R₂ 1))) 0 with hR
  refine ⟨|C₁| + Real.sqrt (2 * π) * |C₂| + A, R, le_max_right _ _, fun w hw1 hw2 hwR => ?_⟩
  have hπ := Real.pi_pos
  have hw0 : 0 ≤ w.re := (le_max_right _ _).trans hwR
  have hwR₁ : R₁ ≤ w.re := ((le_max_left _ _).trans (le_max_left _ _)).trans hwR
  have hwR₂ : max R₂ 1 ≤ Real.exp w.re := by
    rw [← Real.exp_log (show 0 < max R₂ 1 by positivity)]
    exact Real.exp_le_exp.2 (((le_max_right _ _).trans (le_max_left _ _)).trans hwR)
  have hre : (w + 2 * π * I).re = w.re := by simp
  set E := Real.exp (-(((N + 1 : ℕ) : ℝ) / 2 * w.re)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  -- the three pieces
  have hb1 := h₁ w (abs_le.2 ⟨hw1, by linarith⟩) hwR₁
  set ζ := -cexp w with hζ
  have hζn : ‖ζ‖ = Real.exp w.re := by rw [hζ, norm_neg, Complex.norm_exp]
  have hζarg : |arg ζ| ≤ π - δ := by
    have : ζ = cexp (w + π * I) := by
      rw [hζ, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    rw [this, ← Complex.log_im, Complex.log_exp (by simp; linarith) (by simp; linarith)]
    simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    rw [abs_le]; constructor <;> linarith
  have hb2 := h₂ ζ hζarg (by rw [hζn]; exact (le_max_left _ _).trans hwR₂)
  have hconn := saddleG_add_two_pi_I (w := w) (by linarith) (by linarith)
  have hsub := saddleSum_sub_shift N w
  have hsum : ((Real.sqrt (2 * π) : ℝ) : ℂ) *
      ∑ j ∈ Finset.range N, invStirlingC j * ζ⁻¹ ^ j =
      2 * ∑ j ∈ Finset.range N, (saddleA (2 * j) : ℂ) * cexp (-((j : ℂ) * w)) := by
    have hs0 : ((Real.sqrt (2 * π) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hp : (-cexp (-w)) ^ j = (-1) ^ j * cexp (-((j : ℂ) * w)) := by
      rw [neg_pow, ← Complex.exp_natCast_mul]; congr 2; ring
    have h1 : ((-1 : ℂ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
    have h2 : ((Real.sqrt (2 * π) : ℝ) : ℂ) * ((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ = 1 :=
      mul_inv_cancel₀ hs0
    rw [invStirlingC_eq, invStirlingA, hζ, inv_neg, ← Complex.exp_neg, hp]
    push_cast
    rw [div_eq_mul_inv]
    linear_combination (2 * (saddleA (2 * j) : ℂ) * cexp (-((j : ℂ) * w)) *
      ((-1 : ℂ) ^ j * (-1) ^ j)) * h2 + (2 * (saddleA (2 * j) : ℂ) * cexp (-((j : ℂ) * w))) * h1
  have key : saddleG (w + 2 * π * I) - saddleSum N (w + 2 * π * I) =
      (saddleG w - saddleSum (2 * N) w) -
        (Real.sqrt (2 * π) : ℂ) * cexp (-(w / 2)) *
          ((scaledGamma ζ)⁻¹ - ∑ j ∈ Finset.range N, invStirlingC j * ζ⁻¹ ^ j) +
        (saddleSum (2 * N) (w + 2 * π * I) - saddleSum N (w + 2 * π * I)) := by
    linear_combination hconn + hsub - cexp (-(w / 2)) * hsum
  rw [key]
  have t1 : ‖saddleG w - saddleSum (2 * N) w‖ ≤ |C₁| * E := by
    refine hb1.trans ?_
    have h3 : ((N + 1 : ℕ) : ℝ) / 2 * w.re ≤ ((2 * N + 1 : ℕ) : ℝ) / 2 * w.re := by
      gcongr
      exact_mod_cast (by omega : N ≤ 2 * N)
    exact mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
      (abs_nonneg _)
  have t2 : ‖(Real.sqrt (2 * π) : ℂ) * cexp (-(w / 2)) *
      ((scaledGamma ζ)⁻¹ - ∑ j ∈ Finset.range N, invStirlingC j * ζ⁻¹ ^ j)‖ ≤
      Real.sqrt (2 * π) * |C₂| * E := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_exp]
    have hre2 : (-(w / 2)).re = -(w.re / 2) := by simp
    rw [hre2]
    have hb2' : ‖(scaledGamma ζ)⁻¹ - ∑ j ∈ Finset.range N, invStirlingC j * ζ⁻¹ ^ j‖ ≤
        |C₂| * Real.exp (-(N * w.re)) := by
      refine hb2.trans ?_
      rw [hζn, ← Real.exp_neg, ← Real.exp_natCast_mul]
      refine mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le |>.trans (le_of_eq ?_)
      congr 2; ring
    have hEe : Real.exp (-(w.re / 2)) * Real.exp (-(N * w.re)) ≤ E := by
      rw [hE, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      push_cast
      nlinarith
    calc Real.sqrt (2 * π) * Real.exp (-(w.re / 2)) * ‖_‖ ≤
        Real.sqrt (2 * π) * Real.exp (-(w.re / 2)) * (|C₂| * Real.exp (-(N * w.re))) :=
          mul_le_mul_of_nonneg_left hb2' (by positivity)
      _ = Real.sqrt (2 * π) * |C₂| * (Real.exp (-(w.re / 2)) * Real.exp (-(N * w.re))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hEe (by positivity)
  have t3 : ‖saddleSum (2 * N) (w + 2 * π * I) - saddleSum N (w + 2 * π * I)‖ ≤ A * E := by
    have := saddleSum_truncate (N := N) (N' := 2 * N) (by omega) (w := w + 2 * π * I)
      (by rw [hre]; exact hw0)
    rwa [hre] at this
  calc _ ≤ ‖saddleG w - saddleSum (2 * N) w‖ + ‖(Real.sqrt (2 * π) : ℂ) * cexp (-(w / 2)) *
        ((scaledGamma ζ)⁻¹ - ∑ j ∈ Finset.range N, invStirlingC j * ζ⁻¹ ^ j)‖ +
        ‖saddleSum (2 * N) (w + 2 * π * I) - saddleSum N (w + 2 * π * I)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ |C₁| * E + Real.sqrt (2 * π) * |C₂| * E + A * E := add_le_add (add_le_add t1 t2) t3
    _ = _ := by ring

/-- **`Γ(z + 1, z)` for `|ph z| ≤ 2π − δ`**: the expansion `saddleSum` holds uniformly on
`|ℑw| ≤ 2π − δ`, `z = e^w`. -/
theorem saddleG_bound_ext {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) (N : ℕ) :
    ∃ C R : ℝ, ∀ w : ℂ, |w.im| ≤ 2 * π - δ → R ≤ w.re →
      ‖saddleG w - saddleSum N w‖ ≤ C * Real.exp (-(((N + 1 : ℕ) : ℝ) / 2 * w.re)) := by
  obtain ⟨C₁, R₁, h₁⟩ := saddleG_bound N
  obtain ⟨C₂, R₂, -, h₂⟩ := saddleG_bound_shift hδ hδπ N
  have hπ := Real.pi_pos
  have hpos : ∀ w : ℂ, -π ≤ w.im → w.im ≤ 2 * π - δ → max R₁ R₂ ≤ w.re →
      ‖saddleG w - saddleSum N w‖ ≤ max C₁ C₂ * Real.exp (-(((N + 1 : ℕ) : ℝ) / 2 * w.re)) := by
    intro w hw1 hw2 hwR
    have hE := Real.exp_pos (-(((N + 1 : ℕ) : ℝ) / 2 * w.re))
    rcases le_or_gt w.im π with h | h
    · exact (h₁ w (abs_le.2 ⟨hw1, h⟩) ((le_max_left _ _).trans hwR)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hE.le)
    · have h' := h₂ (w - 2 * π * I) (by simp; linarith) (by simp; linarith)
        (by simpa using (le_max_right _ _).trans hwR)
      rw [sub_add_cancel] at h'
      have hre : (w - 2 * π * I).re = w.re := by simp
      rw [hre] at h'
      exact h'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hE.le)
  refine ⟨max C₁ C₂, max R₁ R₂, fun w hw hwR => ?_⟩
  rcases le_total 0 w.im with h0 | h0
  · exact hpos w (by linarith) (abs_le.1 hw).2 hwR
  · have h := hpos (starRingEnd ℂ w) (by simp; linarith) (by simp; linarith [(abs_le.1 hw).1])
      (by simpa using hwR)
    rw [saddleG_conj, saddleSum_conj, ← map_sub, Complex.norm_conj, Complex.conj_re] at h
    exact h

/-! ### 8.11.12 -/

/-- `Γ(z, z)/(z^{z−1} e^{−z})` at `z = e^w` on the Riemann surface of the logarithm. -/
noncomputable def gammaDiag (w : ℂ) : ℂ :=
  incGammaUpperW (cexp w) w * cexp (-((cexp w - 1) * w)) * cexp (cexp w)

/-- On the principal sheet: `Γ(z, z) = z^{z−1} e^{−z} · gammaDiag (ln z)`. -/
theorem gammaDiag_log {z : ℂ} (hz : z ∈ slitPlane) :
    incGammaUpper z z = z ^ (z - 1) * cexp (-z) * gammaDiag (Complex.log z) := by
  have hz0 := slitPlane_ne_zero hz
  rw [gammaDiag, Complex.exp_log hz0, incGammaUpperW_log z hz, cpow_def_of_ne_zero hz0]
  have h1 : cexp (Complex.log z * (z - 1)) * cexp (-((z - 1) * Complex.log z)) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have h2 : cexp (-z) * cexp z = 1 := by rw [← Complex.exp_add]; simp
  linear_combination (-incGammaUpper z z) * (cexp (-z) * cexp z * h1 + h2)

/-- 8.8.2 on the Riemann surface: `Γ(z, z)/(z^{z−1}e^{−z}) = z · Γ(z + 1, z) z^{−z−1} e^z − 1`. -/
theorem gammaDiag_eq (w : ℂ) : gammaDiag w = cexp w * saddleG w - 1 := by
  have h := eiP_succ (-cexp w) w
  rw [gammaDiag, saddleG]
  simp only [incGammaUpperW]
  rw [show (1 : ℂ) - (cexp w + 1) = -cexp w by ring, show (1 : ℂ) - cexp w = -cexp w + 1 by ring, h]
  have e1 : cexp (-cexp w) * cexp (cexp w) = 1 := by rw [← Complex.exp_add]; simp
  have e2 : cexp w * cexp (-(-cexp w * w)) * cexp (-((cexp w + 1) * w)) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have e3 : cexp w * cexp w * cexp (-((cexp w + 1) * w)) = cexp (-((cexp w - 1) * w)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  generalize eiP (-cexp w + 1) w = Y at *
  linear_combination (-(Y * cexp (cexp w))) * e3 - (cexp (-cexp w) * cexp (cexp w)) * e2 - e1

theorem saddleA_values :
    saddleA 0 = Real.sqrt (π / 2) ∧ saddleA 1 = 2 / 3 ∧ saddleA 2 = Real.sqrt (2 * π) / 24 ∧
      saddleA 3 = -4 / 135 ∧ saddleA 4 = Real.sqrt (2 * π) / 576 ∧ saddleA 5 = 8 / 2835 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h20 : Real.sqrt 2 ≠ 0 := by positivity
  have hd : Real.sqrt (π / 2) = Real.sqrt π / Real.sqrt 2 := Real.sqrt_div Real.pi_pos.le 2
  have hm : Real.sqrt (2 * π) = Real.sqrt 2 * Real.sqrt π := Real.sqrt_mul (by norm_num) π
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [saddleA, stirlingA_zero, hd, show (((0 + 1 : ℕ) : ℝ) / 2) = 1 / 2 by norm_num,
      Real.Gamma_one_half_eq, eq_div_iff h20]
    linear_combination (Real.sqrt π / 2) * h2
  · rw [saddleA, stirlingA_one, show (((1 + 1 : ℕ) : ℝ) / 2) = 1 by norm_num, Real.Gamma_one]
    ring
  · rw [saddleA, stirlingA_two, hm, show (((2 + 1 : ℕ) : ℝ) / 2) = 3 / 2 by norm_num,
      Real.Gamma_three_halves]
    ring
  · rw [saddleA, stirlingA_three, show (((3 + 1 : ℕ) : ℝ) / 2) = 2 by norm_num, Real.Gamma_two]
    ring
  · rw [saddleA, stirlingA_four, hm, show (((4 + 1 : ℕ) : ℝ) / 2) = 5 / 2 by norm_num,
      Real.Gamma_five_halves]
    ring
  · rw [saddleA, stirlingA_five, show (((5 + 1 : ℕ) : ℝ) / 2) = 3 by norm_num, Real.Gamma_three]
    ring

/-- **DLMF 8.11.12**: as `z → ∞` in `|ph z| ≤ 2π − δ`,
`Γ(z, z) ∼ z^{z−1} e^{−z} (√(π/2) z^{1/2} − ⅓ + √(2π)/(24 z^{1/2}) − 4/(135z) +
√(2π)/(576 z^{3/2}) + 8/(2835 z²) + ⋯)`, with `z = e^w` on the Riemann surface of the logarithm
(`ph z = ℑw`, `z^c = e^{cw}`); the error is `O(z^{−5/2})` uniformly in the sector. -/
theorem dlmf_8_11_12_complex {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) :
    ∃ C R : ℝ, ∀ w : ℂ, |w.im| ≤ 2 * π - δ → R ≤ w.re →
      ‖gammaDiag w - ((Real.sqrt (π / 2) : ℂ) * cexp (w / 2) - 1 / 3 +
        (Real.sqrt (2 * π) : ℂ) / 24 * cexp (-(w / 2)) - 4 / 135 * cexp (-w) +
        (Real.sqrt (2 * π) : ℂ) / 576 * cexp (-(3 * w / 2)) + 8 / 2835 * cexp (-(2 * w)))‖ ≤
        C * Real.exp (-(5 / 2 * w.re)) := by
  obtain ⟨C, R, hC⟩ := saddleG_bound_ext hδ hδπ 6
  refine ⟨C, R, fun w hw hwR => ?_⟩
  have h := hC w hw hwR
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := saddleA_values
  have hterm : ∀ c : ℝ, cexp w * cexp (-((c : ℂ) * w)) = cexp (((1 - c : ℝ) : ℂ) * w) := fun c => by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hsum : cexp w * saddleSum 6 w - 1 = (Real.sqrt (π / 2) : ℂ) * cexp (w / 2) - 1 / 3 +
      (Real.sqrt (2 * π) : ℂ) / 24 * cexp (-(w / 2)) - 4 / 135 * cexp (-w) +
      (Real.sqrt (2 * π) : ℂ) / 576 * cexp (-(3 * w / 2)) + 8 / 2835 * cexp (-(2 * w)) := by
    simp only [saddleSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      mul_add, a0, a1, a2, a3, a4, a5]
    have e0 := hterm (((0 + 1 : ℕ) : ℝ) / 2)
    have e1 := hterm (((1 + 1 : ℕ) : ℝ) / 2)
    have e2 := hterm (((2 + 1 : ℕ) : ℝ) / 2)
    have e3 := hterm (((3 + 1 : ℕ) : ℝ) / 2)
    have e4 := hterm (((4 + 1 : ℕ) : ℝ) / 2)
    have e5 := hterm (((5 + 1 : ℕ) : ℝ) / 2)
    have f0 : cexp (((1 - ((0 + 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) * w) = cexp (w / 2) := by
      congr 1; push_cast; ring
    have f1 : cexp (((1 - ((1 + 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) * w) = 1 := by
      rw [show ((1 - ((1 + 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) * w = 0 by push_cast; ring, Complex.exp_zero]
    have f2 : cexp (((1 - ((2 + 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) * w) = cexp (-(w / 2)) := by
      congr 1; push_cast; ring
    have f3 : cexp (((1 - ((3 + 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) * w) = cexp (-w) := by
      congr 1; push_cast; ring
    have f4 : cexp (((1 - ((4 + 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) * w) = cexp (-(3 * w / 2)) := by
      congr 1; push_cast; ring
    have f5 : cexp (((1 - ((5 + 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) * w) = cexp (-(2 * w)) := by
      congr 1; push_cast; ring
    rw [f0] at e0; rw [f1] at e1; rw [f2] at e2; rw [f3] at e3; rw [f4] at e4; rw [f5] at e5
    push_cast at e0 e1 e2 e3 e4 e5 ⊢
    linear_combination (Real.sqrt (π / 2) : ℂ) * e0 + (2 / 3 : ℂ) * e1 +
      ((Real.sqrt (2 * π) : ℂ) / 24) * e2 + (-4 / 135 : ℂ) * e3 +
      ((Real.sqrt (2 * π) : ℂ) / 576) * e4 + (8 / 2835 : ℂ) * e5
  rw [← hsum, gammaDiag_eq, show cexp w * saddleG w - 1 - (cexp w * saddleSum 6 w - 1) =
    cexp w * (saddleG w - saddleSum 6 w) by ring, norm_mul, Complex.norm_exp]
  calc Real.exp w.re * ‖saddleG w - saddleSum 6 w‖ ≤
      Real.exp w.re * (C * Real.exp (-(((6 + 1 : ℕ) : ℝ) / 2 * w.re))) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = C * (Real.exp w.re * Real.exp (-(((6 + 1 : ℕ) : ℝ) / 2 * w.re))) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; push_cast; ring

end Azurite.DLMF
