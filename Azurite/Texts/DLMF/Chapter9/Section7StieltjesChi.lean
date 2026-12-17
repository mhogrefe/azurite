/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section7Terminant

@[expose] public section

/-!
# The `χ(n + 1/6) + 1` bound for (9.7.5), (9.7.7) and 9.7.16

By the `K_{−1/3}` Laplace form (`airyAi_eq_lapM`) the Stieltjes density of `Section7Stieltjes` is
a positive mixture of Gaussians,

  `g(y) = K ∫₀^∞ y^{−2/3} e^{−(2+v)y²} (v(2+v))^{−5/6} dv`,

so `ζJ_n(ζ) = K ∫ W(v) ∫ y^{2p−1}e^{−(2+v)y²} ζ/(ζ+y²) dy dv` with `p = n + 1/6`, and the terminant
bound `norm_terminant_le` gives `|ζJ_n(ζ)| ≤ (1 + χ(n + 1/6)) u_n`. Hence the error in 9.7.5 is at
most `(χ(n + 1/6) + 1)` times the first neglected term for `|ph z| ≤ 2π/3`, and on the ray
`ph z = 2π/3` the real part of that error is the error of 9.7.7 (Bi).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-- `K = (2/√π)(3/2)^{1/6} Ai(0)/L`. -/
noncomputable def airyKmix : ℝ := 2 / Real.sqrt π * airySA * (Airy.c₁ / lapL)

theorem airyKmix_pos : 0 < airyKmix := by
  have := airySA_pos; have := lapL_pos; have := Airy.c₁_pos; have := Real.sqrt_pos.2 Real.pi_pos
  unfold airyKmix; positivity

theorem bessZeta_airySR {y : ℝ} (hy : 0 < y) : bessZeta (airySR y) = y ^ 2 := by
  have hr : 0 < airySR y := by unfold airySR; have := airySB_pos; positivity
  rw [bessZeta_eq hr, airySR, airySB, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hy.le]
  norm_num
  ring

/-- **The Gaussian mixture**: `g(y) = K ∫₀^∞ y^{−2/3} e^{−(2+v)y²} W(v) dv` for `y > 0`. -/
theorem airySG_eq_mix {y : ℝ} (hy : 0 < y) :
    airySG y = airyKmix * ∫ v in Ioi (0 : ℝ),
      y ^ (-(2 / 3) : ℝ) * Real.exp (-(2 + v) * y ^ 2) * lapW v := by
  have hr : 0 < airySR y := by unfold airySR; have := airySB_pos; positivity
  have hI : ∫ v in Ioi (0 : ℝ), y ^ (-(2 / 3) : ℝ) * Real.exp (-(2 + v) * y ^ 2) * lapW v =
      y ^ (-(2 / 3) : ℝ) * Real.exp (-y ^ 2) * lapM 0 (y ^ 2) := by
    rw [lapM, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    have he : Real.exp (-y ^ 2) * Real.exp (-(y ^ 2 * (1 + v))) = Real.exp (-(2 + v) * y ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    simp only [airyLapF, pow_zero, one_mul]
    rw [← he]; ring
  rw [hI, airySG, airySOmega, airyAi_eq_lapM hr, bessZeta_airySR hy, airyKmix]
  have hpow : y ^ (4 / 3 : ℝ) / y ^ 2 = y ^ (-(2 / 3) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub hy]; norm_num
  rw [← hpow]
  field_simp

/-! ### Swapping the mixture -/

theorem rpow_two_mul_mix {y : ℝ} (hy : 0 < y) (n : ℕ) :
    y ^ (2 * n) * y ^ (-(2 / 3) : ℝ) = y ^ (2 * ((n : ℝ) + 1 / 6) - 1) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add hy]; congr 1; push_cast; ring

/-- `∫ y^{2n} g(y) m(y) dy = K ∫ W(v) ∫ y^{2p−1} e^{−(2+v)y²} m(y) dy dv`, `p = n + 1/6`. -/
theorem airySG_swap (n : ℕ) {m : ℝ → ℂ} (hm : ContinuousOn m (Ioi 0)) {M : ℝ}
    (hM : ∀ y, 0 < y → ‖m y‖ ≤ M) :
    ∫ y in Ioi (0 : ℝ), ((y ^ (2 * n) * airySG y : ℝ) : ℂ) * m y =
      (airyKmix : ℂ) * ∫ v in Ioi (0 : ℝ), (lapW v : ℂ) * ∫ y in Ioi (0 : ℝ),
        ((y ^ (2 * ((n : ℝ) + 1 / 6) - 1) * Real.exp (-(2 + v) * y ^ 2) : ℝ) : ℂ) * m y := by
  set q : ℝ := 2 * ((n : ℝ) + 1 / 6) - 1 with hq
  have hq1 : -1 < q := by have : (0 : ℝ) ≤ n := n.cast_nonneg; rw [hq]; linarith
  set F : ℝ → ℝ → ℂ := fun y v => (airyKmix : ℂ) *
    (((y ^ q * Real.exp (-(2 + v) * y ^ 2) * lapW v : ℝ) : ℂ) * m y) with hF
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 one_pos)
  -- step 1
  have h1 : ∫ y in Ioi (0 : ℝ), ((y ^ (2 * n) * airySG y : ℝ) : ℂ) * m y =
      ∫ y in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), F y v := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : (0 : ℝ) < y := hy
    have this : ∫ v in Ioi (0 : ℝ), y ^ (2 * n) * (y ^ (-(2 / 3) : ℝ) * Real.exp (-(2 + v) * y ^ 2) *
        lapW v) = ∫ v in Ioi (0 : ℝ), y ^ q * Real.exp (-(2 + v) * y ^ 2) * lapW v := by
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
      rw [hq, ← rpow_two_mul_mix hy0]; ring
    have hval : y ^ (2 * n) * airySG y =
        airyKmix * ∫ v in Ioi (0 : ℝ), y ^ q * Real.exp (-(2 + v) * y ^ 2) * lapW v := by
      rw [airySG_eq_mix hy0, ← this, MeasureTheory.integral_const_mul]; ring
    rw [hval]
    simp only [hF]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const,
      integral_complex_ofReal]
    push_cast; ring
  -- step 2
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hA : Integrable (fun y : ℝ => airyKmix * M * (y ^ q * Real.exp (-2 * y ^ 2)))
        (volume.restrict (Ioi 0)) :=
      (integrableOn_rpow_mul_exp_neg_mul_sq (b := 2) two_pos hq1).integrable.const_mul _
    have hB := hA.mul_prod integrableOn_lapW.integrable
    rw [Measure.prod_restrict] at hB ⊢
    refine hB.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
      intro z hz
      obtain ⟨hz1, hz2⟩ := hz
      have hz1' : (0 : ℝ) < z.1 := hz1
      have c1 : ContinuousWithinAt (fun z : ℝ × ℝ => z.1 ^ q) (Ioi 0 ×ˢ Ioi 0) z :=
        ((Real.continuousAt_rpow_const _ _ (Or.inl hz1'.ne')).comp continuousAt_fst).continuousWithinAt
      have c2 : ContinuousWithinAt (fun z : ℝ × ℝ => lapW z.2) (Ioi 0 ×ˢ Ioi 0) z :=
        (continuousOn_lapW.comp continuous_snd.continuousOn
          fun (w : ℝ × ℝ) (hw : w ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) => hw.2) z ⟨hz1, hz2⟩
      have c3 : ContinuousWithinAt (fun z : ℝ × ℝ => m z.1) (Ioi 0 ×ˢ Ioi 0) z :=
        (hm.comp continuous_fst.continuousOn
          fun (w : ℝ × ℝ) (hw : w ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) => hw.1) z ⟨hz1, hz2⟩
      have c4 : Continuous fun z : ℝ × ℝ => Real.exp (-(2 + z.2) * z.1 ^ 2) := by fun_prop
      simp only [Function.uncurry_def, hF]
      exact continuousWithinAt_const.mul ((continuous_ofReal.continuousAt.comp_continuousWithinAt
        ((c1.mul c4.continuousWithinAt).mul c2)).mul c3)
    · rw [ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)]
      refine Eventually.of_forall fun z hz => ?_
      obtain ⟨hz1, hz2⟩ := hz
      have hy : (0 : ℝ) < z.1 := hz1
      have hv : (0 : ℝ) < z.2 := hz2
      have hW := lapW_pos hv
      have hK := airyKmix_pos
      simp only [Function.uncurry_def, hF, norm_mul, norm_real, Real.norm_eq_abs]
      rw [abs_of_pos hK, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _),
        abs_of_pos hW]
      have hE : Real.exp (-(2 + z.2) * z.1 ^ 2) ≤ Real.exp (-2 * z.1 ^ 2) :=
        Real.exp_le_exp.2 (by nlinarith [sq_nonneg z.1])
      have hm1 := hM z.1 hy
      calc airyKmix * (z.1 ^ q * Real.exp (-(2 + z.2) * z.1 ^ 2) * lapW z.2 * ‖m z.1‖)
          ≤ airyKmix * (z.1 ^ q * Real.exp (-2 * z.1 ^ 2) * lapW z.2 * M) := by gcongr
        _ = airyKmix * M * (z.1 ^ q * Real.exp (-2 * z.1 ^ 2)) * lapW z.2 := by ring
  -- step 3
  rw [h1, integral_integral_swap hint, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  simp only [hF]
  rw [MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul (lapW v : ℂ)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  push_cast; ring

/-! ### The bound -/

/-- `u_n = K ∫₀^∞ W(v) Γ(p)/(2(2+v)^p) dv`, `p = n + 1/6`. -/
theorem airyU_eq_mix (n : ℕ) :
    airyU n = airyKmix * ∫ v in Ioi (0 : ℝ), lapW v *
      (Real.Gamma ((n : ℝ) + 1 / 6) / (2 * (2 + v) ^ ((n : ℝ) + 1 / 6))) := by
  have h := airySG_swap n (m := fun _ => (1 : ℂ)) continuousOn_const (M := 1) (fun _ _ => by simp)
  simp only [mul_one] at h
  rw [integral_complex_ofReal, ← airySMom, airySMom_eq] at h
  have hin : ∀ v ∈ Ioi (0 : ℝ), (lapW v : ℂ) * ∫ y in Ioi (0 : ℝ),
      ((y ^ (2 * ((n : ℝ) + 1 / 6) - 1) * Real.exp (-(2 + v) * y ^ 2) : ℝ) : ℂ) =
      ((lapW v * (Real.Gamma ((n : ℝ) + 1 / 6) / (2 * (2 + v) ^ ((n : ℝ) + 1 / 6))) : ℝ) : ℂ) := by
    intro v hv
    have hv0 : (0 : ℝ) < v := hv
    rw [integral_complex_ofReal, integral_term_gauss (by positivity) (by linarith)]
    push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hin, integral_complex_ofReal] at h
  exact_mod_cast h

theorem continuousOn_lapW_mul_gamma (p : ℝ) :
    ContinuousOn (fun v : ℝ => lapW v * (Real.Gamma p / (2 * (2 + v) ^ p))) (Ioi 0) := by
  refine continuousOn_lapW.mul (ContinuousOn.div continuousOn_const ?_ ?_)
  · exact (continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) (fun v hv =>
      Or.inl (by have : (0 : ℝ) < v := hv; linarith))))
  · intro v hv
    have : (0 : ℝ) < v := hv
    positivity

theorem integrableOn_lapW_mul_gamma {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun v : ℝ => lapW v * (Real.Gamma p / (2 * (2 + v) ^ p))) (Ioi 0) := by
  refine (integrableOn_lapW.integrable.mul_const (Real.Gamma p / 2)).mono'
    ((continuousOn_lapW_mul_gamma p).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => ?_))
  have hv0 : (0 : ℝ) < v := hv
  have hW := lapW_pos hv0
  have hG := Real.Gamma_pos_of_pos hp
  have h1 : 1 ≤ (2 + v) ^ p := Real.one_le_rpow (by linarith) hp.le
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  calc 2 ≤ 2 * 1 := by norm_num
    _ ≤ 2 * (2 + v) ^ p := by gcongr

/-- **`|ζ J_n(ζ)| ≤ (1 + χ(n + 1/6)) u_n`** for `ζ` off `(−∞, 0]`. -/
theorem norm_zeta_mul_airySJ_le {ζ : ℂ} (hζ : ζ ∈ slitPlane) (n : ℕ) :
    ‖ζ * airySJ n ζ‖ ≤ (1 + airyChi ((n : ℝ) + 1 / 6)) * airyU n := by
  set p : ℝ := (n : ℝ) + 1 / 6 with hpdef
  have hp : 0 < p := by positivity
  obtain ⟨c₀, hc₀, hlow⟩ := exists_norm_add_sq_ge hζ
  have hJ : ζ * airySJ n ζ = ∫ y in Ioi (0 : ℝ), ((y ^ (2 * n) * airySG y : ℝ) : ℂ) *
      (ζ / (ζ + (y : ℂ) ^ 2)) := by
    rw [airySJ, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    push_cast; ring
  have hmc : ContinuousOn (fun y : ℝ => ζ / (ζ + (y : ℂ) ^ 2)) (Ioi 0) :=
    ContinuousOn.div continuousOn_const (by fun_prop) fun y _ => add_sq_ne_zero_of_slit hζ y
  have hmb : ∀ y : ℝ, 0 < y → ‖ζ / (ζ + (y : ℂ) ^ 2)‖ ≤ ‖ζ‖ / c₀ := fun y _ => by
    rw [norm_div]; gcongr; exact hlow y
  rw [hJ, airySG_swap n hmc hmb, norm_mul, norm_real, Real.norm_of_nonneg airyKmix_pos.le]
  have hT : ∀ v ∈ Ioi (0 : ℝ), ‖(lapW v : ℂ) * ∫ y in Ioi (0 : ℝ),
      ((y ^ (2 * ((n : ℝ) + 1 / 6) - 1) * Real.exp (-(2 + v) * y ^ 2) : ℝ) : ℂ) *
        (ζ / (ζ + (y : ℂ) ^ 2))‖ ≤
      (1 + airyChi p) * (lapW v * (Real.Gamma p / (2 * (2 + v) ^ p))) := by
    intro v hv
    have hv0 : (0 : ℝ) < v := hv
    rw [norm_mul, norm_real, Real.norm_of_nonneg (lapW_pos hv0).le]
    have := norm_terminant_le (p := p) (c := 2 + v) hp (by linarith) hζ
    rw [hpdef] at this ⊢
    calc lapW v * ‖_‖ ≤ lapW v * ((1 + airyChi ((n : ℝ) + 1 / 6)) *
          (Real.Gamma ((n : ℝ) + 1 / 6) / (2 * (2 + v) ^ ((n : ℝ) + 1 / 6)))) := by
          gcongr; exact (lapW_pos hv0).le
      _ = _ := by ring
  have hB := (integrableOn_lapW_mul_gamma hp).integrable.const_mul (1 + airyChi p)
  have hle := norm_integral_le_of_norm_le hB ((ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall hT))
  rw [MeasureTheory.integral_const_mul] at hle
  have hu := airyU_eq_mix n
  rw [← hpdef] at hu
  calc airyKmix * ‖_‖ ≤ airyKmix * ((1 + airyChi p) * ∫ v in Ioi (0 : ℝ),
        lapW v * (Real.Gamma p / (2 * (2 + v) ^ p))) := by gcongr; exact airyKmix_pos.le
    _ = (1 + airyChi p) * airyU n := by rw [hu]; ring

/-- **DLMF 9.7.17, the `χ(n + σ) + 1` factor for (9.7.5)** (`σ = 1/6`, all `n ≥ 0`), for
`|ph z| < 2π/3`: `|R_n(z)| ≤ (χ(n + 1/6) + 1) u_n/|ζ|ⁿ`. -/
theorem dlmf_9_7_17_Ai_chi_open {z : ℂ} (hz : z ≠ 0) (h : |arg z| < 2 * π / 3) (n : ℕ) :
    ‖airyAiRem n z‖ ≤ (airyChi ((n : ℝ) + 1 / 6) + 1) * airyU n / ‖airyZeta z‖ ^ n := by
  have hs := airyZeta_mem_slitPlane hz h
  have hζ0 := airyZeta_ne_zero hz
  have hn : 0 < ‖airyZeta z‖ := norm_pos_iff.2 hζ0
  rw [airyAiRem_eq_airySJ hz h n, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, norm_div, norm_pow]
  have hJ := norm_zeta_mul_airySJ_le hs n
  rw [norm_mul] at hJ
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), div_mul_cancel₀ _ (by positivity)]
  linarith

/-! ### The boundary `|ph z| = 2π/3` -/

theorem continuousAt_airyZeta {z : ℂ} (hz : z ∈ slitPlane) : ContinuousAt airyZeta z :=
  continuousAt_const.mul (continuousAt_cpow_const (b := 3 / 2) hz)

theorem continuousAt_airyAiRem {z : ℂ} (hz : z ∈ slitPlane) (n : ℕ) :
    ContinuousAt (airyAiRem n) z := by
  have hz0 := slitPlane_ne_zero hz
  have hζ := continuousAt_airyZeta hz
  have hζ0 := airyZeta_ne_zero hz0
  unfold airyAiRem
  refine ContinuousAt.sub ?_ ?_
  · exact ((continuousAt_const.mul (continuousAt_cpow_const (b := 1 / 4) hz)).mul
      (Complex.continuous_exp.continuousAt.comp hζ)).mul
      differentiable_airyAi.continuous.continuousAt
  · exact tendsto_finsetSum _ fun k _ =>
      (continuousAt_const.div (hζ.pow k) (pow_ne_zero k hζ0)).tendsto

theorem norm_airyZeta_rpow (z : ℂ) : ‖airyZeta z‖ = 2 / 3 * ‖z‖ ^ (3 / 2 : ℝ) := by
  rcases eq_or_ne z 0 with h | h
  · subst h; simp [airyZeta, zero_cpow (by norm_num : (3 / 2 : ℂ) ≠ 0)]
  · rw [airyZeta, norm_mul, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring,
      bess_norm_cpow_real h]
    norm_num

theorem dlmf_9_7_17_Ai_chi_ray {z : ℂ} (hz : z ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (harg : arg z = s * (2 * π / 3)) (n : ℕ) :
    ‖airyAiRem n z‖ ≤ (airyChi ((n : ℝ) + 1 / 6) + 1) * airyU n / ‖airyZeta z‖ ^ n := by
  have hpi := Real.pi_pos
  have hsl : z ∈ slitPlane := by
    rw [mem_slitPlane_iff_arg]; refine ⟨fun hp => ?_, hz⟩
    rw [hp] at harg; rcases hs with h | h <;> rw [h] at harg <;> linarith
  set w : ℝ → ℂ := fun t => z * cexp (((-(s * t)) : ℝ) * I) with hw
  have hwz : Tendsto w (𝓝[>] 0) (𝓝 z) := by
    have hc : Continuous w := by simp only [hw]; fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [hw] using this
  have hnorm : ∀ t : ℝ, ‖w t‖ = ‖z‖ := fun t => by
    simp only [hw, norm_mul, norm_exp_ofReal_mul_I, mul_one]
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖airyAiRem n (w t)‖ ≤
      (airyChi ((n : ℝ) + 1 / 6) + 1) * airyU n / ‖airyZeta z‖ ^ n := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < π / 3 by positivity)] with t ht
    obtain ⟨ht1, ht2⟩ := ht
    have hw0 : w t ≠ 0 := mul_ne_zero hz (Complex.exp_ne_zero _)
    have hval : arg z + -(s * t) = s * (2 * π / 3 - t) := by rw [harg]; ring
    have hb1 : -π < arg z + -(s * t) := by
      rw [hval]; rcases hs with h | h <;> rw [h] <;> linarith
    have hb2 : arg z + -(s * t) ≤ π := by
      rw [hval]; rcases hs with h | h <;> rw [h] <;> linarith
    have harg' : arg (w t) = arg z + -(s * t) := airy_arg_rot hz hb1 hb2
    have hlt : |arg (w t)| < 2 * π / 3 := by
      rw [harg', hval, abs_mul]
      have hsa : |s| = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
      rw [hsa, one_mul, abs_of_pos (by linarith)]; linarith
    have hb := dlmf_9_7_17_Ai_chi_open hw0 hlt n
    rwa [norm_airyZeta_rpow, hnorm, ← norm_airyZeta_rpow] at hb
  exact le_of_tendsto ((continuous_norm.continuousAt.comp (continuousAt_airyAiRem hsl n)).tendsto.comp
    hwz) hev

/-- **DLMF 9.7.17, the `χ(n + σ) + 1` factor for (9.7.5)** (`σ = 1/6`, all `n ≥ 0`), on the
closed sector `|ph z| ≤ 2π/3`: `|R_n(z)| ≤ (χ(n + 1/6) + 1) u_n/|ζ|ⁿ`. -/
theorem dlmf_9_7_17_Ai_chi {z : ℂ} (hz : z ≠ 0) (h : |arg z| ≤ 2 * π / 3) (n : ℕ) :
    ‖airyAiRem n z‖ ≤ (airyChi ((n : ℝ) + 1 / 6) + 1) * airyU n / ‖airyZeta z‖ ^ n := by
  rcases h.lt_or_eq with hlt | heq
  · exact dlmf_9_7_17_Ai_chi_open hz hlt n
  rcases le_or_gt 0 (arg z) with ha | ha
  · exact dlmf_9_7_17_Ai_chi_ray hz (Or.inl rfl) (by rw [abs_of_nonneg ha] at heq; linarith) n
  · exact dlmf_9_7_17_Ai_chi_ray hz (Or.inr rfl) (by rw [abs_of_neg ha] at heq; linarith) n

/-! ### (9.7.7) and 9.7.16: `Bi` on the positive axis -/

/-- On the ray `ph z = 2π/3` the normalized `Ai` is `√π x^{1/4} e^{−ξ}(Bi(x) + i Ai(x))`. -/
theorem airyAiRem_two_thirds {x : ℝ} (hx : 0 < x) (n : ℕ) :
    airyAiRem n ((x : ℂ) * cexp (((2 * π / 3 : ℝ) : ℂ) * I)) =
      ((Real.sqrt π * x ^ (1 / 4 : ℝ) * Real.exp (-airyXi x) * Airy.Bi x -
        ∑ k ∈ Finset.range n, airyU k / airyXi x ^ k : ℝ) : ℂ) +
      ((Real.sqrt π * x ^ (1 / 4 : ℝ) * Real.exp (-airyXi x) * Airy.Ai x : ℝ) : ℂ) * I := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have ha : arg (x : ℂ) = 0 := arg_ofReal_of_nonneg hx.le
  have hpi := Real.pi_pos
  have h1 : -π < arg (x : ℂ) + 2 * π / 3 := by rw [ha]; linarith
  have h2 : arg (x : ℂ) + 2 * π / 3 ≤ π := by rw [ha]; linarith
  have hξ := airyXi_pos hx
  have hξ0 : (airyXi x : ℂ) ≠ 0 := ofReal_ne_zero.2 hξ.ne'
  have hz : airyZeta ((x : ℂ) * cexp (((2 * π / 3 : ℝ) : ℂ) * I)) = -(airyXi x : ℂ) := by
    rw [airyZeta_rot hx0 h1 h2, airyZeta_ofReal hx,
      show (3 / 2 : ℂ) * ((2 * π / 3 : ℝ) : ℂ) * I = π * I by push_cast; ring, exp_pi_mul_I]
    ring
  have hq : ((x : ℂ) * cexp (((2 * π / 3 : ℝ) : ℂ) * I)) ^ (1 / 4 : ℂ) =
      ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) * cexp (((π / 6 : ℝ) : ℂ) * I) := by
    rw [cpow_rot hx0 h1 h2, ofReal_cpow hx.le]
    congr 1
    · push_cast; ring_nf
    · congr 1; push_cast; ring
  have hA := dlmf_9_2_11_lower (x : ℂ)
  rw [airyAi_ofReal, airyBi_ofReal, show 2 * (π : ℂ) * I / 3 = ((2 * π / 3 : ℝ) : ℂ) * I by
    push_cast; ring] at hA
  have hP : cexp (((π / 6 : ℝ) : ℂ) * I) * cexp (π * I / 3) = I := by
    rw [← Complex.exp_add, show ((π / 6 : ℝ) : ℂ) * I + π * I / 3 = ((π / 2 : ℝ) : ℂ) * I by
      push_cast; ring, cexp_pi_div_two_I]
  have hterm : ∀ k : ℕ, (-1 : ℂ) ^ k * (airyU k : ℂ) / (-(airyXi x : ℂ)) ^ k =
      (airyU k : ℂ) / (airyXi x : ℂ) ^ k := fun k => by
    rw [neg_pow (airyXi x : ℂ), mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))]
  have hsum : ∑ k ∈ Finset.range n, (-1) ^ k * (airyU k : ℂ) / (-(airyXi x : ℂ)) ^ k =
      ((∑ k ∈ Finset.range n, airyU k / airyXi x ^ k : ℝ) : ℂ) := by
    rw [Finset.sum_congr rfl fun k _ => hterm k]; push_cast; rfl
  rw [airyAiRem, hz, hq, hsum]
  generalize airyAi ((x : ℂ) * cexp (((2 * π / 3 : ℝ) : ℂ) * I)) = Az at *
  generalize cexp (((π / 6 : ℝ) : ℂ) * I) = E6 at *
  generalize cexp (π * I / 3) = P at *
  push_cast
  generalize cexp (-(airyXi x : ℂ)) = Ex
  linear_combination (Real.sqrt π * ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Ex * E6) *
    hA + (Real.sqrt π * ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Ex *
      ((Airy.Ai x : ℂ) - I * Airy.Bi x)) * hP -
    (Real.sqrt π * ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Ex * Airy.Bi x) * I_sq

/-- **§9.7(iii) for (9.7.7)** (Nemes 2017b): for `x > 0` and every `n ≥ 0`, the error in
`Bi(x) ∼ e^{ξ}/(√π x^{1/4}) ∑ u_k/ξ^k` after `n` terms is bounded in magnitude by the first
neglected term times `χ(n + 1/6) + 1`. Stated for the normalized error
`√π x^{1/4} e^{−ξ} Bi(x) − ∑_{k<n} u_k/ξ^k`. -/
theorem dlmf_9_7_7_bound {x : ℝ} (hx : 0 < x) (n : ℕ) :
    |Real.sqrt π * x ^ (1 / 4 : ℝ) * Real.exp (-airyXi x) * Airy.Bi x -
      ∑ k ∈ Finset.range n, airyU k / airyXi x ^ k| ≤
      (airyChi ((n : ℝ) + 1 / 6) + 1) * (airyU n / airyXi x ^ n) := by
  have hpi := Real.pi_pos
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  set z := (x : ℂ) * cexp (((2 * π / 3 : ℝ) : ℂ) * I) with hzdef
  have hz0 : z ≠ 0 := mul_ne_zero hx0 (Complex.exp_ne_zero _)
  have harg : arg z = 2 * π / 3 := by
    rw [hzdef, airy_arg_rot hx0 (by rw [arg_ofReal_of_nonneg hx.le]; linarith)
      (by rw [arg_ofReal_of_nonneg hx.le]; linarith), arg_ofReal_of_nonneg hx.le, zero_add]
  have hb := dlmf_9_7_17_Ai_chi hz0 (by rw [harg, abs_of_pos (by positivity)]) n
  have hnz : ‖airyZeta z‖ = airyXi x := by
    rw [norm_airyZeta_rpow, hzdef, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg hx.le, airyXi]
  rw [hnz, airyAiRem_two_thirds hx n] at hb
  have hre := abs_re_le_norm (((Real.sqrt π * x ^ (1 / 4 : ℝ) * Real.exp (-airyXi x) * Airy.Bi x -
        ∑ k ∈ Finset.range n, airyU k / airyXi x ^ k : ℝ) : ℂ) +
      ((Real.sqrt π * x ^ (1 / 4 : ℝ) * Real.exp (-airyXi x) * Airy.Ai x : ℝ) : ℂ) * I)
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
    add_zero] at hre
  calc _ ≤ _ := hre
    _ ≤ _ := hb
    _ = _ := by ring

/-- **DLMF 9.7.16, first inequality**: `Bi(x) ≤ e^{ξ}/(√π x^{1/4}) (1 + (χ(7/6) + 1)·5/(72ξ))`,
`x > 0`. -/
theorem dlmf_9_7_16_Bi {x : ℝ} (hx : 0 < x) :
    Airy.Bi x ≤ Real.exp (airyXi x) / (Real.sqrt π * x ^ (1 / 4 : ℝ)) *
      (1 + (airyChi (7 / 6) + 1) * (5 / (72 * airyXi x))) := by
  have h := dlmf_9_7_7_bound hx 1
  have hu1 : airyU 1 = 5 / 72 := by norm_num [airyU]
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, div_one, Nat.cast_one,
    show (1 : ℝ) + 1 / 6 = 7 / 6 by norm_num, pow_one, hu1] at h
  rw [show airyU 0 = 1 from rfl] at h
  have hξ := airyXi_pos hx
  have hs := Real.sqrt_pos.2 Real.pi_pos
  have hx4 : 0 < x ^ (1 / 4 : ℝ) := by positivity
  have hE := Real.exp_pos (airyXi x)
  have hle := (abs_le.1 h).2
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm (Airy.Bi x)]
  have hEm : Real.exp (-airyXi x) * Real.exp (airyXi x) = 1 := by rw [← Real.exp_add]; simp
  have key : Real.sqrt π * x ^ (1 / 4 : ℝ) * Airy.Bi x =
      Real.exp (airyXi x) * (Real.sqrt π * x ^ (1 / 4 : ℝ) * Real.exp (-airyXi x) * Airy.Bi x) := by
    linear_combination (-(Real.sqrt π * x ^ (1 / 4 : ℝ) * Airy.Bi x)) * hEm
  rw [key]
  have : Real.sqrt π * x ^ (1 / 4 : ℝ) * Real.exp (-airyXi x) * Airy.Bi x ≤
      1 + (airyChi (7 / 6) + 1) * (5 / (72 * airyXi x)) := by
    have e : 5 / 72 / airyXi x = 5 / (72 * airyXi x) := by field_simp
    rw [← e]; linarith
  linarith [mul_le_mul_of_nonneg_right this hE.le]

end Azurite.DLMF
