/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section12Fresnel

@[expose] public section

/-!
# DLMF §7.12(ii): the remainders of 7.12.2–7.12.3

7.12.4–7.12.7 hold for `|ph z| < π/4`. They come from 7.7.10–7.7.11 in the variable `s = √t`,
the identity `1/(s⁴ + 1) = ∑_{m<n} (−1)^m s^{4m} + (−1)ⁿ s^{4n}/(s⁴ + 1)`, and the Gaussian moments
`∫_0^∞ e^{−us²} s^{2j} ds = ½ Γ(j + ½)/u^{j+1/2}` (5.9.1).

**The remainder bounds.** The path of the `s`-integral rotates to `ph s = −ph z`
(`integral_rotRay_eq`), where the exponent is `−π|z|²τ²/2`.
- On the rotated path `|s⁴ + 1| ≥ 1` for `|ph z| ≤ π/8`, and `≥ |sin(4 ph z)|` for
  `π/8 ≤ |ph z| < π/4`.
- The integral of `e^{−π|z|²τ²/2} τ^{4n}` gives exactly the first neglected term at `|z|`.
-/

open Complex Filter Topology Set MeasureTheory Polynomial
open scoped Real Nat Interval

namespace Azurite.DLMF

/-- **DLMF 7.12.6**: `R_n^{(f)}(z) = ((−1)ⁿ/(π√2)) ∫_0^∞ e^{−πz²t/2} t^{2n−1/2}/(t² + 1) dt`. -/
noncomputable def fresnelRemF (n : ℕ) (z : ℂ) : ℂ :=
  (-1) ^ n / (π * ((√2 : ℝ) : ℂ)) * ∫ t in Ioi (0 : ℝ),
    cexp (-(π * z ^ 2 * t / 2)) * ((t ^ (2 * (n : ℝ) - 1 / 2) : ℝ) : ℂ) / ((t : ℂ) ^ 2 + 1)

/-- **DLMF 7.12.7**: `R_n^{(g)}(z) = ((−1)ⁿ/(π√2)) ∫_0^∞ e^{−πz²t/2} t^{2n+1/2}/(t² + 1) dt`. -/
noncomputable def fresnelRemG (n : ℕ) (z : ℂ) : ℂ :=
  (-1) ^ n / (π * ((√2 : ℝ) : ℂ)) * ∫ t in Ioi (0 : ℝ),
    cexp (-(π * z ^ 2 * t / 2)) * ((t ^ (2 * (n : ℝ) + 1 / 2) : ℝ) : ℂ) / ((t : ℂ) ^ 2 + 1)

/-- The remainder integrand in the variable `s = √t`. -/
noncomputable def fresnelRemInt (k : ℕ) (z : ℂ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), cexp (-(π / 2 * z ^ 2) * s ^ 2) * (s : ℂ) ^ k / ((s : ℂ) ^ 4 + 1)

theorem sq_sqrt_two_c : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; rfl

theorem rpow_sq_sub_half {s : ℝ} (hs : 0 < s) (n : ℕ) :
    (s ^ 2) ^ (2 * (n : ℝ) - 1 / 2) = s ^ (4 * n) / s := by
  rw [← Real.rpow_two, ← Real.rpow_mul hs.le, show (2 : ℝ) * (2 * n - 1 / 2) = (4 * n : ℕ) - 1 by
    push_cast; ring, Real.rpow_sub hs, Real.rpow_natCast, Real.rpow_one]

theorem rpow_sq_add_half {s : ℝ} (hs : 0 < s) (n : ℕ) :
    (s ^ 2) ^ (2 * (n : ℝ) + 1 / 2) = s ^ (4 * n) * s := by
  rw [← Real.rpow_two, ← Real.rpow_mul hs.le, show (2 : ℝ) * (2 * n + 1 / 2) = (4 * n : ℕ) + 1 by
    push_cast; ring, Real.rpow_add hs, Real.rpow_natCast, Real.rpow_one]

theorem fresnelRemF_eq (n : ℕ) (z : ℂ) :
    fresnelRemF n z = (-1) ^ n * (((√2 : ℝ) : ℂ) / π) * fresnelRemInt (4 * n) z := by
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [fresnelRemF, integral_subst_sq_Ioi, fresnelRemInt, ← integral_const_mul,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' : (0 : ℝ) < s := hs
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs'.ne'
  have h4 := pow_four_add_one_ne_zero s
  rw [rpow_sq_sub_half hs']
  push_cast
  field_simp
  rw [sq_sqrt_two_c]

theorem fresnelRemG_eq (n : ℕ) (z : ℂ) :
    fresnelRemG n z = (-1) ^ n * (((√2 : ℝ) : ℂ) / π) * fresnelRemInt (4 * n + 2) z := by
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [fresnelRemG, integral_subst_sq_Ioi, fresnelRemInt, ← integral_const_mul,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' : (0 : ℝ) < s := hs
  have h4 := pow_four_add_one_ne_zero s
  rw [rpow_sq_add_half hs']
  push_cast
  field_simp
  rw [sq_sqrt_two_c]
  ring

/-! ### Gaussian moments -/

theorem Gamma_half_add_nat (k : ℕ) :
    Complex.Gamma (1 / 2 + k) = (ascPochhammer ℂ k).eval (1 / 2) * √π := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, add_zero, Complex.Gamma_one_half_eq, ofReal_cpow_one_half Real.pi_pos.le]
    simp
  | succ k ih =>
    rw [show (1 / 2 : ℂ) + ((k + 1 : ℕ) : ℂ) = (1 / 2 + k) + 1 by push_cast; ring,
      Complex.Gamma_add_one _ (add_natCast_ne_zero_of_re_pos (by norm_num) k), ih,
      ascPochhammer_succ_eval]
    ring

theorem norm_cexp_neg_mul_sq (a : ℂ) (s : ℝ) :
    ‖cexp (-a * (s : ℂ) ^ 2)‖ = Real.exp (-a.re * s ^ 2) := by
  rw [Complex.norm_exp, show -a * (s : ℂ) ^ 2 = ((s ^ 2 : ℝ) : ℂ) * -a by push_cast; ring,
    re_ofReal_mul, neg_re]
  ring_nf

theorem integrableOn_gauss_moment {a : ℂ} (ha : 0 < a.re) (k : ℕ) :
    IntegrableOn (fun s : ℝ => cexp (-a * (s : ℂ) ^ 2) * (s : ℂ) ^ k) (Ioi 0) := by
  have hb := integrableOn_rpow_mul_exp_neg_mul_sq ha (s := k) (by linarith [k.cast_nonneg (α := ℝ)])
  refine hb.mono' ((by fun_prop : Continuous fun s : ℝ =>
    cexp (-a * (s : ℂ) ^ 2) * (s : ℂ) ^ k).aestronglyMeasurable.restrict)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s (hs : 0 < s) => ?_))
  rw [norm_mul, norm_cexp_neg_mul_sq, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hs, Real.rpow_natCast, mul_comm]

theorem integrableOn_gauss_rem {a : ℂ} (ha : 0 < a.re) (k : ℕ) :
    IntegrableOn (fun s : ℝ => cexp (-a * (s : ℂ) ^ 2) * (s : ℂ) ^ k / ((s : ℂ) ^ 4 + 1))
      (Ioi 0) := by
  refine (integrableOn_gauss_moment ha k).norm.mono' ((Continuous.div (by fun_prop)
    (by fun_prop) pow_four_add_one_ne_zero).aestronglyMeasurable.restrict)
    (Eventually.of_forall fun s => ?_)
  rw [norm_div, norm_pow_four_add_one]
  exact div_le_self (norm_nonneg _) (by nlinarith [pow_two_nonneg (s ^ 2)])

/-- `∫_0^∞ e^{−as²} s^k ds = ½ Γ((k+1)/2)/a^{(k+1)/2}`, `ℜa > 0` (5.9.1). -/
theorem integral_gauss_moment {a : ℂ} (ha : 0 < a.re) (k : ℕ) :
    ∫ s in Ioi (0 : ℝ), cexp (-a * (s : ℂ) ^ 2) * (s : ℂ) ^ k =
      1 / 2 * Complex.Gamma ((k + 1) / 2) * (1 / a ^ (((k : ℂ) + 1) / 2)) := by
  have h := dlmf_5_9_1 (ν := k + 1) (μ := 2) (z := a) (by simp; positivity) two_pos ha
  push_cast at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  rw [add_sub_cancel_right, cpow_natCast, Real.rpow_two]
  push_cast
  ring_nf

theorem re_sq_eq (z : ℂ) : (z ^ 2).re = ‖z‖ ^ 2 * Real.cos (2 * arg z) := by
  rw [Real.cos_two_mul, sq, mul_re, ← norm_mul_cos_arg z, ← norm_mul_sin_arg z]
  have := Real.sin_sq_add_cos_sq (arg z)
  linear_combination (-(‖z‖ ^ 2)) * this

/-- The moments in 7.12.2–7.12.3: `(√2/π) ∫_0^∞ e^{−πz²s²/2} s^{2j} ds = (1/(πz)) (½)_j/(πz²/2)^j`
for `ℜz > 0`, `ℜz² > 0`. -/
theorem fresnel_moment {z : ℂ} (hz : 0 < z.re) (hz2 : 0 < (z ^ 2).re) (j : ℕ) :
    ((√2 : ℝ) : ℂ) / π * ∫ s in Ioi (0 : ℝ), cexp (-(π / 2 * z ^ 2) * s ^ 2) * (s : ℂ) ^ (2 * j) =
      1 / (π * z) * ((ascPochhammer ℂ j).eval (1 / 2) / (π * z ^ 2 / 2) ^ j) := by
  have hπ := Real.pi_pos
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have ha : 0 < (π / 2 * z ^ 2).re := by
    rw [show (π : ℂ) / 2 * z ^ 2 = ((π / 2 : ℝ) : ℂ) * z ^ 2 by push_cast; ring, re_ofReal_mul]
    positivity
  have hu : (π : ℂ) / 2 * z ^ 2 ≠ 0 := by
    refine mul_ne_zero (div_ne_zero hπ0 two_ne_zero) (pow_ne_zero 2 hz0)
  have hsqrt : ((π : ℂ) / 2 * z ^ 2) ^ (1 / 2 : ℂ) = ((√π / √2 : ℝ) : ℂ) * z := by
    refine cpow_half_eq_of_sq ?_ ?_
    · rw [mul_pow, ← ofReal_pow, div_pow, Real.sq_sqrt hπ.le, Real.sq_sqrt (by norm_num)]
      push_cast; ring
    · rw [re_ofReal_mul]; exact mul_pos (div_pos (Real.sqrt_pos.2 hπ) (by positivity)) hz
  have e1 : (((2 * j : ℕ) : ℂ) + 1) / 2 = 1 / 2 + ((j : ℕ) : ℂ) := by push_cast; ring
  rw [show (fun s : ℝ => cexp (-(π / 2 * z ^ 2) * s ^ 2) * (s : ℂ) ^ (2 * j)) =
    fun s : ℝ => cexp (-(π / 2 * z ^ 2) * (s : ℂ) ^ 2) * (s : ℂ) ^ (2 * j) from rfl,
    integral_gauss_moment ha (2 * j), e1, Gamma_half_add_nat,
    cpow_add _ _ hu, cpow_natCast, hsqrt]
  have hpow : ((π : ℂ) / 2 * z ^ 2) ^ j = (π * z ^ 2 / 2) ^ j := by ring
  rw [hpow]
  have hne : ((π : ℂ) * z ^ 2 / 2) ^ j ≠ 0 := pow_ne_zero _ (by
    rw [show (π : ℂ) * z ^ 2 / 2 = π / 2 * z ^ 2 by ring]; exact hu)
  push_cast
  field_simp
  rw [sq_sqrt_two_c]

/-! ### 7.12.4–7.12.7 -/

theorem fresnelRem_expansion {a : ℂ} (ha : 0 < a.re) (n j : ℕ) :
    ∫ s in Ioi (0 : ℝ), cexp (-a * (s : ℂ) ^ 2) * (s : ℂ) ^ j / ((s : ℂ) ^ 4 + 1) =
      ∑ m ∈ Finset.range n, (-1) ^ m *
          (∫ s in Ioi (0 : ℝ), cexp (-a * (s : ℂ) ^ 2) * (s : ℂ) ^ (2 * (2 * m) + j)) +
        (-1) ^ n * ∫ s in Ioi (0 : ℝ),
          cexp (-a * (s : ℂ) ^ 2) * (s : ℂ) ^ (4 * n + j) / ((s : ℂ) ^ 4 + 1) := by
  have hpt : ∀ s : ℝ, cexp (-a * (s : ℂ) ^ 2) * (s : ℂ) ^ j / ((s : ℂ) ^ 4 + 1) =
      ∑ m ∈ Finset.range n, (-1) ^ m * (cexp (-a * (s : ℂ) ^ 2) * (s : ℂ) ^ (2 * (2 * m) + j)) +
        (-1) ^ n * (cexp (-a * (s : ℂ) ^ 2) * (s : ℂ) ^ (4 * n + j) / ((s : ℂ) ^ 4 + 1)) := by
    intro s
    have h4 : ((s : ℂ) ^ 2) ^ 2 + 1 ≠ 0 := by
      rw [← pow_mul]; exact pow_four_add_one_ne_zero s
    have hg := geom_inv_sq_add_one h4 n
    rw [← pow_mul] at hg
    have e : ∀ m : ℕ, ((s : ℂ) ^ 2) ^ (2 * m) = (s : ℂ) ^ (2 * (2 * m)) := fun m => by
      rw [← pow_mul]
    simp only [e] at hg
    rw [show 2 * 2 = 4 by rfl, show 2 * (2 * n) = 4 * n by ring] at hg
    calc cexp (-a * (s : ℂ) ^ 2) * (s : ℂ) ^ j / ((s : ℂ) ^ 4 + 1)
        = cexp (-a * (s : ℂ) ^ 2) * (s : ℂ) ^ j * (1 / ((s : ℂ) ^ 4 + 1)) := by ring
      _ = _ := by
          rw [hg, mul_add, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun m _ => ?_
            rw [pow_add]; ring
          · rw [pow_add]; ring
  simp_rw [hpt]
  rw [integral_add (integrable_finsetSum _ fun m _ =>
      ((integrableOn_gauss_moment ha _).const_mul _))
    ((integrableOn_gauss_rem ha _).const_mul _), integral_finsetSum _ fun m _ =>
      ((integrableOn_gauss_moment ha _).const_mul _), integral_const_mul]
  congr 1
  exact Finset.sum_congr rfl fun m _ => integral_const_mul _ _

theorem pos_of_abs_arg_lt {z : ℂ} (hz0 : z ≠ 0) (harg : |arg z| < π / 4) :
    0 < z.re ∧ 0 < (z ^ 2).re := by
  have hπ := Real.pi_pos
  have ha := abs_lt.1 harg
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  constructor
  · rw [← norm_mul_cos_arg]
    exact mul_pos hn (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  · rw [re_sq_eq]
    exact mul_pos (by positivity) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

/-- **DLMF 7.12.4 with 7.12.6**:
`f(z) = (1/(πz)) ∑_{m<n} (−1)^m (½)_{2m}/(πz²/2)^{2m} + R_n^{(f)}(z)`,
`|ph z| < π/4`. -/
theorem dlmf_7_12_4 {z : ℂ} (hz0 : z ≠ 0) (harg : |arg z| < π / 4) (n : ℕ) :
    fresnelAuxF z = fresnelFAsymp n z + fresnelRemF n z := by
  obtain ⟨hre, hre2⟩ := pos_of_abs_arg_lt hz0 harg
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have ha : 0 < (π / 2 * z ^ 2).re := by
    rw [show (π : ℂ) / 2 * z ^ 2 = ((π / 2 : ℝ) : ℂ) * z ^ 2 by push_cast; ring, re_ofReal_mul]
    exact mul_pos (by positivity) hre2
  have hA := (fresnelInt_of_le (abs_im_le_re_of_abs_arg_le harg.le)).1
  have hf : fresnelAuxF z = ((√2 : ℝ) : ℂ) / π * fresnelIntA z := by
    rw [hA]; field_simp
  have hexp := fresnelRem_expansion ha n 0
  simp only [pow_zero, mul_one, add_zero] at hexp
  rw [hf, fresnelRemF_eq, fresnelIntA, show (fun s : ℝ => cexp (-(π / 2 * z ^ 2) * s ^ 2) /
      ((s : ℂ) ^ 4 + 1)) = fun s : ℝ => cexp (-(π / 2 * z ^ 2) * (s : ℂ) ^ 2) /
      ((s : ℂ) ^ 4 + 1) from rfl, hexp, fresnelFAsymp, fresnelRemInt, mul_add, Finset.mul_sum,
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun m _ => ?_
    have := fresnel_moment hre hre2 (2 * m)
    linear_combination (-1 : ℂ) ^ m * this
  · ring

/-- **DLMF 7.12.5 with 7.12.7**: `g(z) = (1/(πz)) ∑_{m<n} (−1)^m (½)_{2m+1}/(πz²/2)^{2m+1}
+ R_n^{(g)}(z)`, `|ph z| < π/4`. -/
theorem dlmf_7_12_5 {z : ℂ} (hz0 : z ≠ 0) (harg : |arg z| < π / 4) (n : ℕ) :
    fresnelAuxG z = fresnelGAsymp n z + fresnelRemG n z := by
  obtain ⟨hre, hre2⟩ := pos_of_abs_arg_lt hz0 harg
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have ha : 0 < (π / 2 * z ^ 2).re := by
    rw [show (π : ℂ) / 2 * z ^ 2 = ((π / 2 : ℝ) : ℂ) * z ^ 2 by push_cast; ring, re_ofReal_mul]
    exact mul_pos (by positivity) hre2
  have hB := (fresnelInt_of_le (abs_im_le_re_of_abs_arg_le harg.le)).2
  have hg : fresnelAuxG z = ((√2 : ℝ) : ℂ) / π * fresnelIntB z := by
    rw [hB]; field_simp
  have hexp := fresnelRem_expansion ha n 2
  have hB' : fresnelIntB z = ∫ s in Ioi (0 : ℝ),
      cexp (-(π / 2 * z ^ 2) * (s : ℂ) ^ 2) * (s : ℂ) ^ 2 / ((s : ℂ) ^ 4 + 1) := by
    rw [fresnelIntB]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    ring
  rw [hg, fresnelRemG_eq, hB', hexp, fresnelGAsymp, fresnelRemInt, mul_add, Finset.mul_sum,
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun m _ => ?_
    have := fresnel_moment hre hre2 (2 * m + 1)
    rw [show 2 * (2 * m + 1) = 2 * (2 * m) + 2 by ring] at this
    linear_combination (-1 : ℂ) ^ m * this
  · ring

/-! ### The remainder bounds -/

/-- `(π/2) z² (re^{iψ})² = (π/2)|z|²r² e^{2i(ph z + ψ)}`. -/
theorem pi_half_sq_polar (z : ℂ) (r ψ : ℝ) :
    π / 2 * z ^ 2 * ((r : ℂ) * cexp (ψ * I)) ^ 2 =
      ((π / 2 * ‖z‖ ^ 2 * r ^ 2 : ℝ) : ℂ) * cexp ((2 * (arg z + ψ) : ℝ) * I) := by
  have h : cexp ((arg z : ℂ) * I) ^ 2 * cexp ((ψ : ℂ) * I) ^ 2 =
      cexp ((2 * (arg z + ψ) : ℝ) * I) := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  conv_lhs => rw [← norm_mul_exp_arg_mul_I z]
  rw [← h]
  push_cast
  ring

/-- `(re^{iψ})⁴ + 1 = (ωτ)² + 1` with `ω = e^{2iψ}`, `τ = r²`. -/
theorem polar_pow_four_add_one (r ψ : ℝ) :
    ((r : ℂ) * cexp (ψ * I)) ^ 4 + 1 = (cexp ((2 * ψ : ℝ) * I) * ((r ^ 2 : ℝ) : ℂ)) ^ 2 + 1 := by
  have h : cexp ((ψ : ℂ) * I) ^ 4 = cexp ((2 * ψ : ℝ) * I) ^ 2 := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  rw [mul_pow, h]
  push_cast
  ring

/-- The lower bounds of `|s⁴ + 1|` on the ray `ph s = ψ`: `≥ |sin 4ψ|`, and `≥ 1` if
`cos 4ψ ≥ 0`. -/
theorem norm_polar_pow_four_add_one_ge (r ψ : ℝ) :
    |Real.sin (4 * ψ)| ≤ ‖((r : ℂ) * cexp (ψ * I)) ^ 4 + 1‖ ∧
      (0 ≤ Real.cos (4 * ψ) → 1 ≤ ‖((r : ℂ) * cexp (ψ * I)) ^ 4 + 1‖) := by
  have h := norm_ray_sq_add_one_ge (ω := cexp ((2 * ψ : ℝ) * I))
    (norm_exp_ofReal_mul_I _) (r ^ 2)
  have hsq : cexp ((2 * ψ : ℝ) * I) ^ 2 = cexp ((4 * ψ : ℝ) * I) := by
    rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  rw [hsq, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im] at h
  rw [polar_pow_four_add_one]
  exact h

/-- On the rays between `ph s = 0` and `ph s = −ph z` (`|ph z| < π/4`), `|s⁴ + 1| ≥ sin κ` with
`κ = π − max(4|ph z|, π/2) > 0`. -/
theorem norm_polar_pow_four_add_one_ge_unif {α : ℝ} (hα : |α| < π / 4) {ψ : ℝ}
    (hψ : |ψ| ≤ |α|) (r : ℝ) :
    Real.sin (π - max (4 * |α|) (π / 2)) ≤ ‖((r : ℂ) * cexp (ψ * I)) ^ 4 + 1‖ := by
  have hπ := Real.pi_pos
  have hκ : 0 < π - max (4 * |α|) (π / 2) := by
    rw [sub_pos, max_lt_iff]; constructor <;> linarith
  obtain ⟨h1, h2⟩ := norm_polar_pow_four_add_one_ge r ψ
  rcases le_or_gt 0 (Real.cos (4 * ψ)) with hc | hc
  · exact (Real.sin_le_one _).trans (h2 hc)
  · refine le_trans (sin_le_abs_sin hκ ?_ hc.le) h1
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have := le_max_left (4 * |α|) (π / 2)
    linarith

theorem abs_add_le_of_mem_uIcc {α ψ : ℝ} (hψ : ψ ∈ [[0, -α]]) : |α + ψ| ≤ |α| ∧ |ψ| ≤ |α| := by
  rcases Set.mem_uIcc.1 hψ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_le, abs_le]
    constructor <;> constructor <;> cases abs_cases α <;> linarith
  · rw [abs_le, abs_le]
    constructor <;> constructor <;> cases abs_cases α <;> linarith

theorem exp_neg_mul_sq_le {β : ℝ} (hβ : 0 < β) (r : ℝ) :
    Real.exp (-(β * r ^ 2)) ≤ Real.exp (1 / (4 * β)) * Real.exp (-(1 * r)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have : 0 ≤ (2 * β * r - 1) ^ 2 / (4 * β) := by positivity
  have e : (2 * β * r - 1) ^ 2 / (4 * β) = β * r ^ 2 - r + 1 / (4 * β) := by
    field_simp; ring
  linarith

theorem norm_cexp_rem_polar (z : ℂ) (r ψ : ℝ) :
    ‖cexp (-(π / 2 * z ^ 2) * ((r : ℂ) * cexp (ψ * I)) ^ 2)‖ =
      Real.exp (-(π / 2 * ‖z‖ ^ 2 * r ^ 2 * Real.cos (2 * (arg z + ψ)))) := by
  rw [Complex.norm_exp, neg_mul, neg_re, pi_half_sq_polar, re_ofReal_mul, exp_ofReal_mul_I_re]

/-- **The rotated bound**: for `|ph z| < π/4`, if `|s⁴ + 1| ≥ L` on the ray `ph s = −ph z`, then
`|∫_0^∞ e^{−πz²s²/2} s^k/(s⁴+1) ds| ≤ (1/L) ∫_0^∞ e^{−π|z|²τ²/2} τ^k dτ`. -/
theorem norm_fresnelRemInt_le {z : ℂ} (hz0 : z ≠ 0) (harg : |arg z| < π / 4) (k : ℕ) {L : ℝ}
    (hL0 : 0 < L) (hL : ∀ r : ℝ, L ≤ ‖((r : ℂ) * cexp ((-arg z : ℝ) * I)) ^ 4 + 1‖) :
    ‖fresnelRemInt k z‖ ≤
      1 / L * ∫ r in Ioi (0 : ℝ), Real.exp (-(π / 2 * ‖z‖ ^ 2) * r ^ 2) * r ^ k := by
  have hπ := Real.pi_pos
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  set h : ℂ → ℂ := fun s => cexp (-(π / 2 * z ^ 2) * s ^ 2) * s ^ k / (s ^ 4 + 1) with hh
  set κ := π - max (4 * |arg z|) (π / 2)
  have hκ : 0 < κ := by
    simp only [κ]; rw [sub_pos, max_lt_iff]; constructor <;> linarith
  have hsκ : 0 < Real.sin κ := Real.sin_pos_of_pos_of_lt_pi hκ (by
    simp only [κ]; have := le_max_right (4 * |arg z|) (π / 2); linarith)
  set β := π / 2 * ‖z‖ ^ 2 * Real.cos (2 * |arg z|)
  have hcos : 0 < Real.cos (2 * |arg z|) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg (arg z)], by linarith⟩
  have hβ : 0 < β := by positivity
  have hden : ∀ r ψ : ℝ, ψ ∈ [[0, -arg z]] →
      Real.sin κ ≤ ‖((r : ℂ) * cexp (ψ * I)) ^ 4 + 1‖ := fun r ψ hψ =>
    norm_polar_pow_four_add_one_ge_unif harg (abs_add_le_of_mem_uIcc hψ).2 r
  have hexp : ∀ r ψ : ℝ, ψ ∈ [[0, -arg z]] →
      ‖cexp (-(π / 2 * z ^ 2) * ((r : ℂ) * cexp (ψ * I)) ^ 2)‖ ≤ Real.exp (-(β * r ^ 2)) := by
    intro r ψ hψ
    rw [norm_cexp_rem_polar]
    refine Real.exp_le_exp.2 ?_
    have h1 := (abs_add_le_of_mem_uIcc hψ).1
    have hc : Real.cos (2 * |arg z|) ≤ Real.cos (2 * (arg z + ψ)) := by
      rw [← Real.cos_abs (2 * (arg z + ψ)), abs_mul, abs_two]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
    have : 0 ≤ π / 2 * ‖z‖ ^ 2 * r ^ 2 := by positivity
    simp only [β]
    nlinarith
  have hd : ∀ r ψ : ℝ, 0 < r → ψ ∈ [[0, -arg z]] →
      DifferentiableAt ℂ h ((r : ℂ) * cexp (ψ * I)) := by
    intro r ψ _ hψ
    have hne : ((r : ℂ) * cexp (ψ * I)) ^ 4 + 1 ≠ 0 := fun h0 => by
      have := hden r ψ hψ; rw [h0, norm_zero] at this; linarith
    exact DifferentiableAt.div (by fun_prop) (by fun_prop) hne
  have hb : ∀ r ψ : ℝ, 0 < r → ψ ∈ [[0, -arg z]] →
      ‖h ((r : ℂ) * cexp (ψ * I))‖ ≤
        Real.exp (1 / (4 * β)) / Real.sin κ * ((1 + r ^ k) * Real.exp (-(1 * r))) := by
    intro r ψ hr hψ
    simp only [hh]
    rw [norm_div, norm_mul, norm_pow, norm_mul, Complex.norm_real, norm_exp_ofReal_mul_I, mul_one,
      Real.norm_eq_abs, abs_of_pos hr]
    have h1 := hexp r ψ hψ
    have h2 := hden r ψ hψ
    have h3 := exp_neg_mul_sq_le hβ r
    have h4 : r ^ k ≤ 1 + r ^ k := by linarith
    calc ‖cexp (-(π / 2 * z ^ 2) * ((r : ℂ) * cexp (ψ * I)) ^ 2)‖ * r ^ k /
          ‖((r : ℂ) * cexp (ψ * I)) ^ 4 + 1‖
        ≤ Real.exp (-(β * r ^ 2)) * r ^ k / Real.sin κ := by gcongr
      _ ≤ Real.exp (1 / (4 * β)) * Real.exp (-(1 * r)) * (1 + r ^ k) / Real.sin κ := by gcongr
      _ = _ := by ring
  have hrot := integral_rotRay_eq hd one_pos hb
  simp only [rotRay, ofReal_zero, zero_mul, Complex.exp_zero, one_mul, mul_one] at hrot
  have hI : fresnelRemInt k z = ∫ r in Ioi (0 : ℝ), h r := rfl
  rw [hI, hrot]
  have hg : IntegrableOn (fun r : ℝ => 1 / L * (Real.exp (-(π / 2 * ‖z‖ ^ 2) * r ^ 2) * r ^ k))
      (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_sq (b := π / 2 * ‖z‖ ^ 2) (by positivity) (s := k)
      (by linarith [k.cast_nonneg (α := ℝ)])
    refine (this.congr_fun (fun r (hr : 0 < r) => ?_) measurableSet_Ioi).const_mul (1 / L)
    rw [Real.rpow_natCast, mul_comm]
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le hg ((ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall fun r (hr : 0 < r) => ?_))
  have hr' : (r : ℂ) * cexp ((-arg z : ℝ) * I) = (r : ℂ) * cexp ((-arg z : ℝ) * I) := rfl
  simp only [hh]
  rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_div, norm_mul, norm_pow, norm_mul,
    Complex.norm_real, norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, abs_of_pos hr,
    norm_cexp_rem_polar, show arg z + -arg z = 0 by ring, mul_zero, Real.cos_zero, mul_one]
  have := hL r
  calc Real.exp (-(π / 2 * ‖z‖ ^ 2 * r ^ 2)) * r ^ k / ‖((r : ℂ) * cexp ((-arg z : ℝ) * I)) ^ 4 + 1‖
      ≤ Real.exp (-(π / 2 * ‖z‖ ^ 2 * r ^ 2)) * r ^ k / L := by gcongr
    _ = _ := by rw [neg_mul]; ring_nf

/-- The real Gaussian moment at `x = |z|` gives the size of the terms: for `x > 0`,
`(√2/π) ∫_0^∞ e^{−πx²τ²/2} τ^{2j} dτ = (1/(πx)) (½)_j/(πx²/2)^j`. -/
theorem fresnel_moment_real {x : ℝ} (hx : 0 < x) (j : ℕ) :
    √2 / π * ∫ r in Ioi (0 : ℝ), Real.exp (-(π / 2 * x ^ 2) * r ^ 2) * r ^ (2 * j) =
      1 / (π * x) * ((ascPochhammer ℝ j).eval (1 / 2) / (π * x ^ 2 / 2) ^ j) := by
  have h := fresnel_moment (z := x) (by simpa using hx) (by
    rw [← ofReal_pow, ofReal_re]; positivity) j
  have hc : ∫ s in Ioi (0 : ℝ), cexp (-(π / 2 * (x : ℂ) ^ 2) * (s : ℂ) ^ 2) * (s : ℂ) ^ (2 * j) =
      ((∫ r in Ioi (0 : ℝ), Real.exp (-(π / 2 * x ^ 2) * r ^ 2) * r ^ (2 * j) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    push_cast
    rfl
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ascPochhammer_eval_ofReal] at h
  rw [hc] at h
  exact_mod_cast h

theorem norm_fresnelFAsymp_succ_sub (n : ℕ) (z : ℂ) :
    ‖fresnelFAsymp (n + 1) z - fresnelFAsymp n z‖ =
      1 / (π * ‖z‖) * ((ascPochhammer ℝ (2 * n)).eval (1 / 2) / (π * ‖z‖ ^ 2 / 2) ^ (2 * n)) := by
  have hP : 0 < (ascPochhammer ℝ (2 * n)).eval (1 / 2) := ascPochhammer_pos _ _ (by norm_num)
  rw [fresnelFAsymp, fresnelFAsymp, Finset.sum_range_succ, mul_add, add_sub_cancel_left,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ascPochhammer_eval_ofReal]
  have hP' : 0 < (ascPochhammer ℝ (2 * n)).eval (2⁻¹ : ℝ) := by simpa using hP
  simp [abs_of_pos Real.pi_pos, abs_of_pos hP']

theorem norm_fresnelGAsymp_succ_sub (n : ℕ) (z : ℂ) :
    ‖fresnelGAsymp (n + 1) z - fresnelGAsymp n z‖ =
      1 / (π * ‖z‖) * ((ascPochhammer ℝ (2 * n + 1)).eval (1 / 2) /
        (π * ‖z‖ ^ 2 / 2) ^ (2 * n + 1)) := by
  have hP : 0 < (ascPochhammer ℝ (2 * n + 1)).eval (1 / 2) := ascPochhammer_pos _ _ (by norm_num)
  rw [fresnelGAsymp, fresnelGAsymp, Finset.sum_range_succ, mul_add, add_sub_cancel_left,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ascPochhammer_eval_ofReal]
  have hP' : 0 < (ascPochhammer ℝ (2 * n + 1)).eval (2⁻¹ : ℝ) := by simpa using hP
  simp [abs_of_pos Real.pi_pos, abs_of_pos hP']

theorem fresnelRem_le {z : ℂ} (hz0 : z ≠ 0) (harg : |arg z| < π / 4) (n : ℕ) {L : ℝ}
    (hL0 : 0 < L) (hL : ∀ r : ℝ, L ≤ ‖((r : ℂ) * cexp ((-arg z : ℝ) * I)) ^ 4 + 1‖) :
    ‖fresnelRemF n z‖ ≤ 1 / L * ‖fresnelFAsymp (n + 1) z - fresnelFAsymp n z‖ ∧
      ‖fresnelRemG n z‖ ≤ 1 / L * ‖fresnelGAsymp (n + 1) z - fresnelGAsymp n z‖ := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hc : ‖(-1 : ℂ) ^ n * (((√2 : ℝ) : ℂ) / π)‖ = √2 / π := by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_div, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
      abs_of_pos Real.pi_pos]
  have hs : 0 ≤ √2 / π := by positivity
  constructor
  · rw [fresnelRemF_eq, norm_mul, hc, norm_fresnelFAsymp_succ_sub, ← fresnel_moment_real hn,
      show 4 * n = 2 * (2 * n) by ring]
    calc √2 / π * ‖fresnelRemInt (2 * (2 * n)) z‖
        ≤ √2 / π * (1 / L * ∫ r in Ioi (0 : ℝ),
            Real.exp (-(π / 2 * ‖z‖ ^ 2) * r ^ 2) * r ^ (2 * (2 * n))) :=
          mul_le_mul_of_nonneg_left (norm_fresnelRemInt_le hz0 harg _ hL0 hL) hs
      _ = _ := by ring
  · rw [fresnelRemG_eq, norm_mul, hc, norm_fresnelGAsymp_succ_sub, ← fresnel_moment_real hn,
      show 4 * n + 2 = 2 * (2 * n + 1) by ring]
    calc √2 / π * ‖fresnelRemInt (2 * (2 * n + 1)) z‖
        ≤ √2 / π * (1 / L * ∫ r in Ioi (0 : ℝ),
            Real.exp (-(π / 2 * ‖z‖ ^ 2) * r ^ 2) * r ^ (2 * (2 * n + 1))) :=
          mul_le_mul_of_nonneg_left (norm_fresnelRemInt_le hz0 harg _ hL0 hL) hs
      _ = _ := by ring

/-- **DLMF §7.12(ii)**: for `|ph z| ≤ π/8` the remainders of 7.12.4–7.12.5 are bounded in
magnitude by the first neglected terms. -/
theorem dlmf_7_12_ii_remainder_right {z : ℂ} (hz0 : z ≠ 0) (harg : |arg z| ≤ π / 8) (n : ℕ) :
    ‖fresnelRemF n z‖ ≤ ‖fresnelFAsymp (n + 1) z - fresnelFAsymp n z‖ ∧
      ‖fresnelRemG n z‖ ≤ ‖fresnelGAsymp (n + 1) z - fresnelGAsymp n z‖ := by
  have hπ := Real.pi_pos
  have hL : ∀ r : ℝ, 1 ≤ ‖((r : ℂ) * cexp ((-arg z : ℝ) * I)) ^ 4 + 1‖ := fun r =>
    (norm_polar_pow_four_add_one_ge r (-arg z)).2 (Real.cos_nonneg_of_mem_Icc
      ⟨by rw [abs_le] at harg; linarith, by rw [abs_le] at harg; linarith⟩)
  have h := fresnelRem_le hz0 (by linarith) n one_pos hL
  simpa using h

/-- **DLMF §7.12(ii)**: for `π/8 ≤ |ph z| < π/4` the remainders of 7.12.4–7.12.5 are bounded in
magnitude by `|csc(4 ph z)|` times the first neglected terms. -/
theorem dlmf_7_12_ii_remainder_left {z : ℂ} (hz0 : z ≠ 0) (h1 : π / 8 ≤ |arg z|)
    (h2 : |arg z| < π / 4) (n : ℕ) :
    ‖fresnelRemF n z‖ ≤
        |Real.sin (4 * arg z)|⁻¹ * ‖fresnelFAsymp (n + 1) z - fresnelFAsymp n z‖ ∧
      ‖fresnelRemG n z‖ ≤
        |Real.sin (4 * arg z)|⁻¹ * ‖fresnelGAsymp (n + 1) z - fresnelGAsymp n z‖ := by
  have hπ := Real.pi_pos
  have hs : 0 < |Real.sin (4 * arg z)| := by
    rw [← abs_neg, ← Real.sin_neg, ← mul_neg]
    rcases abs_cases (arg z) with ⟨e, h0⟩ | ⟨e, h0⟩
    · rw [abs_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt (by rw [e] at h1; linarith)
        (by rw [e] at h2; linarith))]
      have := Real.sin_neg_of_neg_of_neg_pi_lt (x := 4 * -arg z) (by rw [e] at h1; linarith)
        (by rw [e] at h2; linarith)
      linarith
    · exact abs_pos.2 (Real.sin_pos_of_pos_of_lt_pi (by rw [e] at h1; linarith)
        (by rw [e] at h2; linarith)).ne'
  have hL : ∀ r : ℝ, |Real.sin (4 * arg z)| ≤ ‖((r : ℂ) * cexp ((-arg z : ℝ) * I)) ^ 4 + 1‖ :=
    fun r => by
      have := (norm_polar_pow_four_add_one_ge r (-arg z)).1
      rwa [mul_neg, Real.sin_neg, abs_neg] at this
  have h := fresnelRem_le hz0 h2 n hs hL
  simpa using h

/-- **DLMF §7.12(ii)**: for `ph z = 0` the remainders of 7.12.4–7.12.5 are real, bounded in
magnitude by the first neglected terms, and have the same signs `(−1)ⁿ` as those terms. -/
theorem dlmf_7_12_ii_remainder_real {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (∃ r : ℝ, fresnelRemF n x = r ∧ 0 < (-1) ^ n * r ∧
        |r| ≤ ‖fresnelFAsymp (n + 1) x - fresnelFAsymp n x‖) ∧
      (∃ r : ℝ, fresnelRemG n x = r ∧ 0 < (-1) ^ n * r ∧
        |r| ≤ ‖fresnelGAsymp (n + 1) x - fresnelGAsymp n x‖) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have harg : |arg (x : ℂ)| ≤ π / 8 := by
    rw [arg_ofReal_of_nonneg hx.le, abs_zero]; positivity
  have hb := dlmf_7_12_ii_remainder_right hx0 harg n
  have hsq : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  have real : ∀ k : ℕ, ∃ J : ℝ, 0 < J ∧ fresnelRemInt k x = (J : ℂ) := by
    intro k
    set b : ℝ := π / 2 * x ^ 2
    have hb0 : 0 < b := by positivity
    set f : ℝ → ℝ := fun s => Real.exp (-b * s ^ 2) * s ^ k / (s ^ 4 + 1) with hf
    have hfint : IntegrableOn f (Ioi 0) := by
      have := integrableOn_rpow_mul_exp_neg_mul_sq hb0 (s := k)
        (by linarith [k.cast_nonneg (α := ℝ)])
      refine this.mono' ((by fun_prop : Measurable f).aestronglyMeasurable)
        ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s (hs : 0 < s) => ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hf, Real.rpow_natCast]
      simp only
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_pos (Real.exp_pos (-b * s ^ 2)) (pow_pos hs k), pow_pos hs 4]
    refine ⟨∫ s in Ioi (0 : ℝ), f s, ?_, ?_⟩
    · rw [setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s (hs : 0 < s) =>
          by positivity)) hfint]
      have : Ioi (0 : ℝ) ⊆ Function.support f ∩ Ioi 0 := fun s (hs : 0 < s) =>
        ⟨(by positivity : 0 < f s).ne', hs⟩
      exact lt_of_lt_of_le (by simp) (measure_mono this)
    · rw [fresnelRemInt, ← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      simp only [hf, b]
      push_cast
      ring_nf
  constructor
  · obtain ⟨J, hJ, hJe⟩ := real (4 * n)
    have e : fresnelRemF n x = (((-1) ^ n * (√2 / π * J) : ℝ) : ℂ) := by
      rw [fresnelRemF_eq, hJe]; push_cast; ring
    refine ⟨_, e, by rw [← mul_assoc, hsq, one_mul]; positivity, ?_⟩
    have := hb.1
    rwa [e, Complex.norm_real, Real.norm_eq_abs] at this
  · obtain ⟨J, hJ, hJe⟩ := real (4 * n + 2)
    have e : fresnelRemG n x = (((-1) ^ n * (√2 / π * J) : ℝ) : ℂ) := by
      rw [fresnelRemG_eq, hJe]; push_cast; ring
    refine ⟨_, e, by rw [← mul_assoc, hsq, one_mul]; positivity, ?_⟩
    have := hb.2
    rwa [e, Complex.norm_real, Real.norm_eq_abs] at this

end Azurite.DLMF
