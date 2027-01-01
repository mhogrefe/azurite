/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section9MellinBarnesJ
public import Azurite.Texts.DLMF.Chapter11.Section2

@[expose] public section

/-!
# DLMF §11.5(ii) Mellin–Barnes integrals for the Struve functions

With `s = −t` and `Γ(−s)Γ(1 + s) = −π csc(πs)`, the integrand of 11.5.8 and 11.5.9 is, up to a constant factor, the integrand `mbJ` of 10.9.22–23 for
`J_{ν+½}` times `gammaQ t = Γ(1 − t)/Γ(3/2 − t)`, which is bounded on `ℜt ≤ d < 1` (a Beta integral) and `O(|ℑt|^{−½})` on vertical lines. So the
estimates for `mbJ` carry over; the residues are the terms of 11.2.1.

* **11.5.8** (`dlmf_11_5_8`): the path is the line `ℜs = −a`, `0 < a < 1`, `2a < 1 + ℜν`; the integral is absolutely convergent there.
* **11.5.9** (`dlmf_11_5_9`): the loop `∞ + ic → −d + ic → −d − ic → ∞ − ic`, `c > 0`, `0 < d < 1`; `(−¼z²)^s` is the principal value.
-/

open Complex Filter Topology Set MeasureTheory Metric
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The factor `Γ(1 − t)/Γ(3/2 − t)` -/

noncomputable def gammaQ (t : ℂ) : ℂ := Gamma (1 - t) * (Gamma (3 / 2 - t))⁻¹

theorem differentiableAt_gammaQ {t : ℂ} (ht : ∀ m : ℕ, 1 - t ≠ -m) : DifferentiableAt ℂ gammaQ t := by
  have h1 : DifferentiableAt ℂ (fun t : ℂ => Gamma (1 - t)) t :=
    (differentiableAt_Gamma _ ht).comp t ((differentiableAt_const _).sub differentiableAt_id)
  have h2 : DifferentiableAt ℂ (fun t : ℂ => (Gamma (3 / 2 - t))⁻¹) t :=
    (Complex.differentiable_one_div_Gamma (3 / 2 - t)).comp t ((differentiableAt_const _).sub differentiableAt_id)
  exact h1.mul h2

theorem one_sub_ne_of_re {t : ℂ} (ht : t.re < 1) (m : ℕ) : 1 - t ≠ -m := fun h => by
  have h1 := congrArg re h
  simp only [sub_re, one_re, neg_re, natCast_re] at h1
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

theorem gammaQ_eq_beta {t : ℂ} (ht : t.re < 1) : gammaQ t = betaIntegral (1 - t) (1 / 2) / √π := by
  have hG : Gamma (1 / 2 : ℂ) = √π := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal, Real.Gamma_one_half_eq]
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := 1 - t) (t := 1 / 2) (by simp; linarith) (by norm_num)
  have hπ : (√π : ℂ) ≠ 0 := by
    have := Real.sqrt_pos.2 Real.pi_pos
    exact_mod_cast this.ne'
  have h2 : Gamma (3 / 2 - t) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    have : (3 / 2 - t : ℂ).re = 3 / 2 - t.re := by simp
    rw [this]; linarith)
  rw [hG, show (1 : ℂ) - t + 1 / 2 = 3 / 2 - t by ring] at h
  rw [gammaQ]
  generalize Gamma (3 / 2 - t) = G at *
  generalize Gamma (1 - t) = G1 at *
  generalize betaIntegral (1 - t) (1 / 2) = B at *
  field_simp
  linear_combination h

/-- `Γ(1 − t)/Γ(3/2 − t)` is bounded for `ℜt ≤ d < 1`. -/
theorem exists_bound_gammaQ {d : ℝ} (hd : d < 1) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℂ, t.re ≤ d → ‖gammaQ t‖ ≤ B := by
  set g : ℝ → ℝ := fun x => ‖(x : ℂ) ^ ((1 - d : ℂ) - 1) * (1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1)‖ with hg
  have hgi : IntervalIntegrable g volume 0 1 :=
    (betaIntegral_convergent (u := 1 - d) (v := 1 / 2) (by simp; linarith) (by norm_num)).norm
  refine ⟨(∫ x in (0 : ℝ)..1, g x) / √π, div_nonneg (intervalIntegral.integral_nonneg zero_le_one fun x _ => norm_nonneg _) (by positivity),
    fun t ht => ?_⟩
  rw [gammaQ_eq_beta (by linarith), norm_div, norm_real, Real.norm_of_nonneg (by positivity), betaIntegral]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Eventually.of_forall fun x hx => ?_) hgi
  simp only [hg, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [norm_cpow_eq_rpow_re_of_pos hx.1, norm_cpow_eq_rpow_re_of_pos hx.1]
  exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by simp; linarith)

/-! ### The integrand -/

/-- `Γ(t)Γ(1 − t)(½z)^{ν+½−2t}/(Γ(3/2 − t)Γ(ν + 3/2 − t))`: `t = −s` in 11.5.8, 11.5.9. -/
noncomputable def mbS (ν z t : ℂ) : ℂ := mbJ (ν + 1 / 2) z t * gammaQ t

theorem mbS_neg_eq (ν z s : ℂ) : mbS ν z (-s) =
    -((z / 2) ^ (ν + 1 / 2 + 2 * s) * (π / sin (π * s) / (Gamma (3 / 2 + s) * Gamma (3 / 2 + ν + s)))) := by
  have h := Complex.Gamma_mul_Gamma_one_sub (-s)
  rw [mul_neg, Complex.sin_neg, div_neg] at h
  rw [mbS, mbJ, gammaQ, show ν + 1 / 2 - 2 * -s = ν + 1 / 2 + 2 * s by ring, show ν + 1 / 2 - -s + 1 = 3 / 2 + ν + s by ring,
    show 3 / 2 - -s = 3 / 2 + s by ring]
  simp only [div_eq_mul_inv, mul_inv] at h ⊢
  linear_combination ((z * 2⁻¹) ^ (ν + 1 * 2⁻¹ + 2 * s) * (Gamma (3 * 2⁻¹ + s))⁻¹ * (Gamma (3 * 2⁻¹ + ν + s))⁻¹) * h

theorem differentiableAt_mbS (ν : ℂ) {z : ℂ} (hz : z ≠ 0) {t : ℂ} (h1 : ∀ m : ℕ, t ≠ -m) (h2 : ∀ m : ℕ, 1 - t ≠ -m) :
    DifferentiableAt ℂ (mbS ν z) t := (differentiableAt_mbJ _ hz h1).mul (differentiableAt_gammaQ h2)

/-- `res_{t=−k} = (½z)^{ν+½} c_k(ν)(¼z²)^k`, `c_k(ν) = (−1)^k/(Γ(k + 3/2)Γ(k + ν + 3/2))`. -/
theorem residue_mbS (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    residue (mbS ν z) (-(k : ℂ)) (1 / 2) = (1 / 2 * z) ^ (ν + 1 / 2) * (struveC ν k * (1 / 4 * z ^ 2) ^ k) := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  set A : ℂ → ℂ := fun t => GammaNum k t * ((z / 2) ^ (ν + 1 / 2 - 2 * t) * (Gamma (ν + 1 / 2 - t + 1))⁻¹ * gammaQ t)
  have hA : DifferentiableOn ℂ A (ball (-(k : ℂ)) (1 / 2)) := by
    refine ((differentiableOn_GammaNum k).mono (ball_subset_ball (by norm_num))).mul ?_
    intro t ht
    refine DifferentiableAt.differentiableWithinAt ?_
    have h2 : DifferentiableAt ℂ (fun t : ℂ => (z / 2) ^ (ν + 1 / 2 - 2 * t)) t :=
      ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)).const_cpow (Or.inl hz2)
    have h3 : DifferentiableAt ℂ (fun t : ℂ => (Gamma (ν + 1 / 2 - t + 1))⁻¹) t :=
      (Complex.differentiable_one_div_Gamma (ν + 1 / 2 - t + 1)).comp t (f := fun t : ℂ => ν + 1 / 2 - t + 1) (by fun_prop)
    refine (h2.mul h3).mul (differentiableAt_gammaQ (one_sub_ne_of_re ?_))
    have h4 := (abs_re_le_norm (t - -(k : ℂ))).trans_lt (by rw [← dist_eq_norm]; exact mem_ball.1 ht)
    rw [abs_lt] at h4
    simp only [sub_re, neg_re, natCast_re] at h4
    linarith [h4.2, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hF : ∀ t ∈ annulus (-(k : ℂ)) 0 (1 / 2), mbS ν z t = A t / (t - -(k : ℂ)) + 0 := by
    intro t ht
    have hpos := ht.1
    have hlt := ht.2
    have hw : ∀ j ≤ k, t + j ≠ 0 := by
      intro j _ hj
      have htj : t = -(j : ℂ) := by linear_combination hj
      have : ‖((k : ℂ) - j)‖ < 1 / 2 := by
        rw [htj, show -(j : ℂ) - -(k : ℂ) = (k : ℂ) - j by ring] at hlt; exact hlt
      have hjk : j = k := by
        by_contra hne
        have := one_le_norm_natCast_sub hne
        linarith
      rw [htj, hjk, sub_self, norm_zero] at hpos
      exact lt_irrefl 0 hpos
    rw [mbS, mbJ, Gamma_eq_GammaNum_div hw, add_zero, sub_neg_eq_add]
    simp only [A]
    ring
  rw [residue_eq_of_eq_div_add (by norm_num) hA (differentiableOn_const 0) hF]
  simp only [A]
  have hk : ((k ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hg : gammaQ (-(k : ℂ)) = (k ! : ℂ) * (Gamma ((k : ℂ) + 3 / 2))⁻¹ := by
    rw [gammaQ, show 1 - -(k : ℂ) = k + 1 by ring, Complex.Gamma_nat_eq_factorial, show 3 / 2 - -(k : ℂ) = k + 3 / 2 by ring]
  rw [GammaNum_neg_nat, hg, struveC, show ν + 1 / 2 - -(k : ℂ) + 1 = ν + k + 3 / 2 by ring,
    show ν + 1 / 2 - 2 * -(k : ℂ) = ν + 1 / 2 + ((2 * k : ℕ) : ℂ) by push_cast; ring, cpow_add _ _ hz2, cpow_natCast,
    show z / 2 = 1 / 2 * z by ring, pow_mul, show (1 / 2 * z) ^ 2 = 1 / 4 * z ^ 2 by ring]
  generalize (Gamma (ν + k + 3 / 2))⁻¹ = g1
  generalize (Gamma ((k : ℂ) + 3 / 2))⁻¹ = g2
  field_simp

/-- The residue theorem on `[−N − ½, d] × [−c, c]`, `0 < d < 1`. -/
theorem rect_mbS (ν : ℂ) {z : ℂ} (hz : z ≠ 0) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (hd1 : d < 1) (N : ℕ) :
    rectBoundary (mbS ν z) ⟨-((N : ℝ) + 1 / 2), -c⟩ ⟨d, c⟩ =
      2 * π * I * ∑ k ∈ Finset.range (N + 1), (1 / 2 * z) ^ (ν + 1 / 2) * (struveC ν k * (1 / 4 * z ^ 2) ^ k) := by
  set X : ℕ → ℝ := fun N => -((N : ℝ) + 1 / 2)
  set S : Finset ℂ := (Finset.range (N + 1)).image fun k : ℕ => -(k : ℂ)
  set U : Set ℂ := {t | X N - 1 / 2 < t.re ∧ t.re < 1}
  have hXN : X N = -((N : ℝ) + 1 / 2) := rfl
  have hinj : Set.InjOn (fun k : ℕ => -(k : ℂ)) (Finset.range (N + 1)) := fun a _ b _ h => by
    simpa using h
  rw [rectBoundary_eq_sum_residues (p := ⟨X N, -c⟩) (q := ⟨d, c⟩) (by simp; linarith)
    (by simp; linarith) (U := U) ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const))
    (fun t ht => ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩) (S := S)
    (fun s hs => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hs
      have hkN : (k : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      simp only [neg_re, natCast_re, neg_im, natCast_im, neg_zero]
      exact ⟨by rw [hXN]; linarith, by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)],
        by linarith, hc⟩)
    (fun t ht => (differentiableAt_mbS ν hz (fun m hm => ht.2 (by
      have hre := ht.1.1
      simp only [hm, neg_re, natCast_re] at hre
      have : m < N + 1 := by
        have : (m : ℝ) < N + 1 := by rw [hXN] at hre; linarith
        exact_mod_cast this
      exact Finset.mem_image.2 ⟨m, Finset.mem_range.2 this, hm.symm⟩)) (one_sub_ne_of_re ht.1.2)).differentiableWithinAt)
    (fun _ => 1 / 2) (fun s hs => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hs
      have hkN : (k : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      refine ⟨by norm_num, fun t ht => ?_, fun t ht hne => ?_⟩
      · have := (abs_re_le_norm (t - -(k : ℂ))).trans
          (show ‖t - -(k : ℂ)‖ ≤ 1 / 2 from by rw [← dist_eq_norm]; exact (mem_ball.1 ht).le)
        rw [abs_le] at this
        simp only [sub_re, neg_re, natCast_re] at this
        exact ⟨by rw [hXN]; linarith [this.1], by linarith [this.2, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]⟩
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
        have hjk : j ≠ k := fun h => hne (by rw [h])
        rw [dist_eq_norm, show -(j : ℂ) - -(k : ℂ) = (k : ℂ) - j by ring]
        linarith [one_le_norm_natCast_sub hjk])]
  rw [Finset.sum_image hinj]
  congr 1
  exact Finset.sum_congr rfl fun k _ => residue_mbS ν hz k

theorem tendsto_sum_struveC (ν z : ℂ) : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1),
    (1 / 2 * z) ^ (ν + 1 / 2) * (struveC ν k * (1 / 4 * z ^ 2) ^ k)) atTop
      (𝓝 ((1 / 2 * z) ^ (ν + 1 / 2) * pseries (struveC ν) (1 / 4 * z ^ 2))) :=
  (((struveC_entire ν).summable (1 / 4 * z ^ 2)).hasSum.mul_left ((1 / 2 * z) ^ (ν + 1 / 2))).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-! ### 11.5.9 -/

theorem im_line_ne {x b : ℝ} (hb : b ≠ 0) (m : ℕ) : (x + b * I : ℂ) ≠ -m ∧ 1 - (x + b * I : ℂ) ≠ -m := by
  constructor <;> intro h <;> have h1 := congrArg im h <;> simp at h1 <;> exact hb h1

theorem integrableOn_mbS_Iic (ν : ℂ) {z : ℂ} (hz : z ≠ 0) {b : ℝ} (hb : b ≠ 0) {d : ℝ} (hd : d < 1) :
    IntegrableOn (fun x : ℝ => mbS ν z (x + b * I)) (Iic d) := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_gammaQ hd
  have hc : Continuous fun x : ℝ => mbS ν z (x + b * I) := continuous_iff_continuousAt.2 fun x =>
    (differentiableAt_mbS ν hz (fun m => (im_line_ne hb m).1) fun m => (im_line_ne hb m).2).continuousAt.comp (f := fun x : ℝ => (x + b * I : ℂ))
      (by fun_prop)
  refine ((integrableOn_mbJ_Iic (ν + 1 / 2) hz hb d).norm.mul_const B).mono' hc.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Iic).2 (Eventually.of_forall fun x (hx : x ≤ d) => ?_))
  rw [mbS, norm_mul]
  exact mul_le_mul_of_nonneg_left (hB _ (by simpa using hx)) (norm_nonneg _)

/-- The left side `ℜt = −N − ½` of the rectangles vanishes. -/
theorem tendsto_mbS_left (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (c : ℝ) :
    Tendsto (fun N : ℕ => ∫ y in (-c)..c, mbS ν z ((-((N : ℝ) + 1 / 2) : ℝ) + y * I)) atTop (𝓝 0) := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_gammaQ zero_lt_one
  obtain ⟨K, hK, hbd⟩ := exists_bound_mbJ (ν + 1 / 2) hz |c|
  set μ := ν + 1 / 2
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  set ρ := ‖z / 2‖
  have hρ : 0 < ρ := norm_pos_iff.2 hz2
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (|μ.re| + 1)
  refine squeeze_zero_norm' (a := fun N : ℕ => K * ρ * ((ρ ^ 2) ^ N / N.factorial) * B * |c - -c|) ?_ ?_
  · filter_upwards [eventually_ge_atTop N₀] with N hN
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    have hy' : |y| ≤ |c| := by
      have hy2 := uIoc_subset_uIcc hy
      rw [mem_uIcc] at hy2
      rw [abs_le]
      rcases hy2 with h | h <;> constructor <;> linarith [h.1, h.2, le_abs_self c, neg_abs_le c]
    set t : ℂ := ((-((N : ℝ) + 1 / 2) : ℝ) : ℂ) + y * I
    have hre : t.re = -((N : ℝ) + 1 / 2) := by simp [t]
    have him : t.im = y := by simp [t]
    have hNr : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hx0 : t.re ≤ min 0 μ.re := by
      rw [hre]
      exact le_min (by linarith) (by linarith [neg_abs_le μ.re])
    have hsin : 1 ≤ ‖sin (π * t)‖ := by
      have := norm_sin_ge_sin (π * t)
      have hr : (π * t).re = π * (-((N : ℝ) + 1 / 2)) := by simp [t]
      rw [hr, abs_sin_half_int] at this; exact this
    have hsin0 : sin (π * t) ≠ 0 := fun h => by rw [h, norm_zero] at hsin; linarith
    have h1 := hbd t hx0 (by rw [him]; exact hy') hsin0
    rw [hre, floor_half_int] at h1
    have hpow : ρ ^ (-2 * -((N : ℝ) + 1 / 2)) = ρ * (ρ ^ 2) ^ N := by
      rw [show -2 * -((N : ℝ) + 1 / 2) = 1 + 2 * (N : ℝ) by ring, Real.rpow_add hρ, Real.rpow_one,
        Real.rpow_mul hρ.le, Real.rpow_two, Real.rpow_natCast]
    rw [hpow] at h1
    have hF : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast N.factorial_pos
    have h2 : ‖mbJ μ z t‖ ≤ K * ρ * ((ρ ^ 2) ^ N / N.factorial) := h1.trans (by
      calc K / ‖sin (π * t)‖ * (ρ * (ρ ^ 2) ^ N) / (N.factorial : ℝ)
          ≤ K / 1 * (ρ * (ρ ^ 2) ^ N) / (N.factorial : ℝ) := by
            have := div_le_div_of_nonneg_left hK one_pos hsin
            have hp : 0 ≤ ρ * (ρ ^ 2) ^ N := by positivity
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this hp) hF.le
        _ = K * ρ * ((ρ ^ 2) ^ N / N.factorial) := by ring)
    rw [mbS, norm_mul]
    exact mul_le_mul h2 (hB t (by rw [hre]; linarith)) (norm_nonneg _) (by positivity)
  · have := (((FloorSemiring.tendsto_pow_div_factorial_atTop (ρ ^ 2)).const_mul (K * ρ)).mul_const B).mul_const |c - -c|
    simpa using this

/-- The loop integral in the variable `t`. -/
theorem loop_mbS (ν : ℂ) {z : ℂ} (hz : z ≠ 0) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (hd1 : d < 1) :
    (∫ x in Iic d, mbS ν z (x + ((-c : ℝ) : ℂ) * I)) - (∫ x in Iic d, mbS ν z (x + c * I)) + I * (∫ y in (-c)..c, mbS ν z (d + y * I)) =
      2 * π * I * ((1 / 2 * z) ^ (ν + 1 / 2) * pseries (struveC ν) (1 / 4 * z ^ 2)) := by
  set F := mbS ν z
  set X : ℕ → ℝ := fun N => -((N : ℝ) + 1 / 2)
  have hR1 : Tendsto (fun N : ℕ => rectBoundary F ⟨X N, -c⟩ ⟨d, c⟩) atTop
      (𝓝 (2 * π * I * ((1 / 2 * z) ^ (ν + 1 / 2) * pseries (struveC ν) (1 / 4 * z ^ 2)))) := by
    simp_rw [F, X, rect_mbS ν hz hc hd hd1]; exact (tendsto_sum_struveC ν z).const_mul _
  have hX : Tendsto X atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hb := intervalIntegral_tendsto_integral_Iic d (integrableOn_mbS_Iic ν hz (b := -c) (by linarith) hd1) hX
  have ht := intervalIntegral_tendsto_integral_Iic d (integrableOn_mbS_Iic ν hz (b := c) hc.ne' hd1) hX
  have hl := tendsto_mbS_left ν hz c
  have hR2 : Tendsto (fun N : ℕ => rectBoundary F ⟨X N, -c⟩ ⟨d, c⟩) atTop
      (𝓝 ((∫ x in Iic d, F (x + ((-c : ℝ) : ℂ) * I)) - (∫ x in Iic d, F (x + c * I)) +
        I * (∫ y in (-c)..c, F (d + y * I)) - I * 0)) := by
    simp_rw [rectBoundary_strip]
    refine ((hb.sub ht).add tendsto_const_nhds).sub (hl.const_mul I) |>.congr fun N => ?_
    simp only [X]
    congr 3
    refine intervalIntegral.integral_congr fun x _ => ?_
    congr 1; push_cast; ring
  have he := tendsto_nhds_unique hR2 hR1
  rwa [mul_zero, sub_zero] at he

/-- **DLMF 11.5.9**: `(½z)^{−ν−1}𝐋_ν(z) = (2πi)⁻¹ ∫_∞^{(0+)} π csc(πs)/(Γ(3/2+s)Γ(3/2+ν+s)) (−¼z²)^s ds`, `z ≠ 0`, along
`∞ + ic → −d + ic → −d − ic → ∞ − ic`, `c > 0`, `0 < d < 1`, which separates `s = 0, 1, 2, …` from `s = −1, −2, …`;
the integrals along the rays converge absolutely. -/
theorem dlmf_11_5_9 (ν : ℂ) {z : ℂ} (hz : z ≠ 0) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (hd1 : d < 1) {g : ℂ → ℂ}
    (hg : ∀ s, g s = π / sin (π * s) / (Gamma (3 / 2 + s) * Gamma (3 / 2 + ν + s)) * (-(1 / 4 * z ^ 2)) ^ s) :
    IntegrableOn (fun x : ℝ => g (x + c * I)) (Ioi (-d)) ∧ IntegrableOn (fun x : ℝ => g (x - c * I)) (Ioi (-d)) ∧
    (1 / 2 * z) ^ (-ν - 1) * struveL ν z = 1 / (2 * π * I) *
      (-(∫ x in Ioi (-d), g (x + c * I)) - I * (∫ y in (-c)..c, g (-d + y * I)) + ∫ x in Ioi (-d), g (x - c * I)) := by
  have h0 : (2 * π * I : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero
  have hq := half_mul_ne_zero hz
  have hu : -(1 / 4 * z ^ 2) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))
  -- `z′` with `¼z′² = −¼z²`
  set l := log (-(1 / 4 * z ^ 2)) with hl
  set z' := 2 * cexp (l / 2) with hz'
  have hz0 : z' ≠ 0 := mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)
  have e1 : 1 / 4 * z' ^ 2 = -(1 / 4 * z ^ 2) := by
    rw [hz', mul_pow, sq (cexp _), ← Complex.exp_add, add_halves, hl, Complex.exp_log hu]; ring
  have hlog : log (cexp (l / 2)) = l / 2 := by
    have h1 := neg_pi_lt_arg (-(1 / 4 * z ^ 2))
    have h2 := arg_le_pi (-(1 / 4 * z ^ 2))
    have h3 : (l / 2).im = arg (-(1 / 4 * z ^ 2)) / 2 := by
      rw [show l / 2 = l / ((2 : ℝ) : ℂ) by push_cast; rfl, div_ofReal_im, hl, log_im]
    exact Complex.log_exp (by rw [h3]; linarith [Real.pi_pos]) (by rw [h3]; linarith [Real.pi_pos])
  have hP : ∀ w : ℂ, (z' / 2) ^ w = cexp (l / 2 * w) := fun w => by
    rw [hz', mul_div_cancel_left₀ _ two_ne_zero, cpow_def_of_ne_zero (Complex.exp_ne_zero _), hlog]
  set P := cexp (l / 2 * (ν + 1 / 2)) with hPd
  have hP0 : P ≠ 0 := Complex.exp_ne_zero _
  have hF : ∀ s, mbS ν z' (-s) = -P * g s := fun s => by
    rw [mbS_neg_eq, hP, hg, cpow_def_of_ne_zero hu, ← hl, show l / 2 * (ν + 1 / 2 + 2 * s) = l / 2 * (ν + 1 / 2) + l * s by ring, Complex.exp_add]
    ring
  have j1 : ∀ b : ℝ, b ≠ 0 → IntegrableOn (fun x : ℝ => g (x - b * I)) (Ioi (-d)) := fun b hb => by
    have h1 : IntegrableOn (fun x : ℝ => mbS ν z' (x + b * I)) (Iio d) := (integrableOn_mbS_Iic ν hz0 hb hd1).mono_set Iio_subset_Iic_self
    have h2 := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding
      (f := fun x : ℝ => mbS ν z' (x + b * I)) (s := Iio d)).2 h1
    rw [show (Neg.neg ⁻¹' Iio d : Set ℝ) = Ioi (-d) by ext y; simp] at h2
    refine IntegrableOn.congr_fun (h2.const_mul (-P)⁻¹) (fun x _ => ?_) measurableSet_Ioi
    simp only [Function.comp]
    rw [show ((-x : ℝ) : ℂ) + b * I = -(x - b * I) by push_cast; ring, hF, inv_mul_cancel_left₀ (neg_ne_zero.2 hP0)]
  refine ⟨(j1 (-c) (by linarith)).congr_fun (fun x _ => by simp only; congr 1; push_cast; ring) measurableSet_Ioi, j1 c hc.ne', ?_⟩
  have h := loop_mbS ν hz0 hc hd hd1
  rw [e1, show 1 / 2 * z' = z' / 2 by ring, hP, ← hPd] at h
  have i1 : ∀ b : ℝ, ∫ x in Iic d, mbS ν z' (x + b * I) = -P * ∫ x in Ioi (-d), g (x - b * I) := fun b => by
    have h1 := integral_comp_neg_Ioi (-d) fun x : ℝ => mbS ν z' (x + b * I)
    rw [neg_neg] at h1
    rw [← h1, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [← hF]; congr 1; push_cast; ring
  have i2 : ∫ y in (-c)..c, mbS ν z' (d + y * I) = -P * ∫ y in (-c)..c, g (-d + y * I) := by
    have h1 := intervalIntegral.integral_comp_neg (a := -c) (b := c) fun y : ℝ => mbS ν z' (d + y * I)
    rw [neg_neg] at h1
    rw [← h1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [← hF]; congr 1; push_cast; ring
  rw [i1, i1, i2] at h
  have i3 : ∫ x in Ioi (-d), g (x - ((-c : ℝ) : ℂ) * I) = ∫ x in Ioi (-d), g (x + c * I) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ => by congr 1; push_cast; ring
  rw [i3] at h
  rw [struveL_eq, ← mul_assoc, ← cpow_add _ _ hq, show -ν - 1 + (ν + 1) = 0 by ring, cpow_zero, one_mul, one_div_mul_eq_div (2 * π * I), eq_div_iff h0]
  refine mul_left_cancel₀ hP0 ?_
  linear_combination -h

/-! ### 11.5.8 -/

/-- `|f(t − N)| ≤ |f(t)|(N + 1)(x/2)^{2N}/(N!)²` on `ℜt = −½`, `ℜμ > −½`. -/
theorem norm_mbJ_shift_le' {μ : ℂ} (hμ : -1 / 2 < μ.re) {x : ℝ} (hx : 0 < x) (N : ℕ) (y : ℝ) :
    ‖mbJ μ x (((-((N : ℝ) + 1 / 2) : ℝ) : ℂ) + y * I)‖ ≤
      ‖mbJ μ x (((-(1 / 2) : ℝ) : ℂ) + y * I)‖ * ((N + 1) * (((x / 2) ^ 2) ^ N / ((N.factorial : ℝ) ^ 2))) := by
  have hx2 : ((x : ℂ) / 2) ≠ 0 := div_ne_zero (ofReal_ne_zero.2 hx.ne') two_ne_zero
  have key : ∀ t : ℂ, μ - t + 1 ≠ 0 → mbJ μ x t = mbJ (μ + 1) x t * (μ - t + 1) / ((x : ℂ) / 2) := fun t ht => by
    rw [mbJ, mbJ, show μ + 1 - 2 * t = μ - 2 * t + 1 by ring, cpow_add _ _ hx2, cpow_one, show μ + 1 - t + 1 = μ - t + 1 + 1 by ring,
      Complex.Gamma_add_one _ ht, mul_inv]
    field_simp
  set t : ℂ := ((-(1 / 2) : ℝ) : ℂ) + y * I
  have ht : ((-((N : ℝ) + 1 / 2) : ℝ) : ℂ) + y * I = t - N := by simp only [t]; push_cast; ring
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have r1 : (μ - t + 1).re = μ.re + 3 / 2 := by simp [t]; ring
  have r2 : (μ - (t - N) + 1).re = μ.re + 3 / 2 + N := by simp [t]; ring
  have n1 : μ - t + 1 ≠ 0 := fun h => by rw [h, zero_re] at r1; linarith
  have n2 : μ - (t - N) + 1 ≠ 0 := fun h => by rw [h, zero_re] at r2; linarith
  have h1 := norm_mbJ_shift_le (μ + 1) (by simp; linarith) hx N y
  rw [ht] at h1 ⊢
  have h3 : 1 ≤ ‖μ - t + 1‖ := by
    refine le_trans ?_ (re_le_norm _); rw [r1]; linarith
  have h4 : ‖μ - (t - N) + 1‖ ≤ ‖μ - t + 1‖ * (N + 1) := by
    calc ‖μ - (t - N) + 1‖ = ‖(μ - t + 1) + N‖ := by congr 1; ring
      _ ≤ ‖μ - t + 1‖ + N := by simpa using norm_add_le (μ - t + 1) (N : ℂ)
      _ ≤ ‖μ - t + 1‖ * (N + 1) := by nlinarith
  rw [key _ n2, key _ n1, norm_div (_ * _), norm_div (mbJ (μ + 1) x t * _), norm_mul, norm_mul (mbJ (μ + 1) x t), div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖mbJ (μ + 1) x (t - N)‖ * ‖μ - (t - N) + 1‖
      ≤ (‖mbJ (μ + 1) x t‖ * (((x / 2) ^ 2) ^ N / ((N.factorial : ℝ) ^ 2))) * (‖μ - t + 1‖ * (N + 1)) :=
        mul_le_mul h1 h4 (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- A continuous function that is `O(|y|^p)`, `p < −1`, is integrable. -/
theorem integrable_of_le_rpow {f : ℝ → ℂ} (hf : Continuous f) {T C p : ℝ} (hT : 1 ≤ T) (hp : p < -1)
    (hb : ∀ y : ℝ, T ≤ |y| → ‖f y‖ ≤ C * |y| ^ p) : Integrable f := by
  have h1 : IntegrableOn (fun y : ℝ => C * y ^ p) (Ioi T) := (integrableOn_Ioi_rpow_of_lt hp (by linarith)).const_mul C
  have hr : IntegrableOn f (Ioi T) := h1.mono' hf.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall fun y (hy : T < y) => by
      have h2 := hb y (hy.le.trans (le_abs_self y))
      rwa [abs_of_pos (by linarith)] at h2))
  have hl' : IntegrableOn (fun y : ℝ => f (-y)) (Ioi T) := h1.mono' (hf.comp continuous_neg).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y (hy : T < y) => by
      have h2 := hb (-y) (by rw [abs_neg]; exact hy.le.trans (le_abs_self y))
      rwa [abs_neg, abs_of_pos (by linarith)] at h2))
  have hl : IntegrableOn f (Iic (-T)) := by
    have h3 := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding (f := f)
      (s := Iio (-T))
    rw [show (Neg.neg ⁻¹' Iio (-T) : Set ℝ) = Ioi T by ext y; simp] at h3
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    exact h3.1 hl'
  have hm : IntegrableOn f (Icc (-T) T) := hf.integrableOn_Icc
  rw [← integrableOn_univ]
  refine ((hl.union hm).union hr).mono_set fun y _ => ?_
  rcases le_or_gt y (-T) with h | h
  · exact Or.inl (Or.inl h)
  · rcases le_or_gt y T with h' | h'
    · exact Or.inl (Or.inr ⟨h.le, h'⟩)
    · exact Or.inr h'

theorem continuous_mbS_vertical (ν : ℂ) {x : ℝ} (hx : 0 < x) {σ : ℝ} (h1 : ∀ m : ℕ, σ ≠ -m) (h2 : σ < 1) :
    Continuous fun y : ℝ => mbS ν x (σ + y * I) := continuous_iff_continuousAt.2 fun y =>
  (differentiableAt_mbS ν (ofReal_ne_zero.2 hx.ne') (fun m h => h1 m (by have := congrArg re h; simpa using this))
    (one_sub_ne_of_re (by simpa using h2))).continuousAt.comp (f := fun y : ℝ => (σ + y * I : ℂ)) (by fun_prop)

/-- Integrability on `ℜt = a`, `0 < a < 1`, `2a < 1 + ℜν`. -/
theorem integrable_mbS_right (ν : ℂ) {x : ℝ} (hx : 0 < x) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (haν : 2 * a < 1 + ν.re) :
    Integrable fun y : ℝ => mbS ν x (a + y * I) := by
  obtain ⟨T, C, hT, hC, hb⟩ := exists_bound_mbJ_vertical (ν + 1 / 2) hx a a
  obtain ⟨T₀, hT₀, hG⟩ := exists_Gamma_vertical_bounds 2
  refine integrable_of_le_rpow (T := max T T₀) (C := 4 * C) (p := 2 * a - ν.re - 2)
    (continuous_mbS_vertical ν hx (fun m h => by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) ha1) (hT.trans (le_max_left _ _)) (by linarith)
    fun y hy => ?_
  have hyT : T ≤ |y| := (le_max_left _ _).trans hy
  have hy0 : 0 < |y| := by linarith
  have h1 := hb a ⟨le_rfl, le_rfl⟩ y hyT
  have g1 := (hG (1 - a) ⟨by linarith, by linarith⟩ (-y) (by rw [abs_neg]; exact (le_max_right _ _).trans hy)).1
  have g2 := (hG (3 / 2 - a) ⟨by linarith, by linarith⟩ (-y) (by rw [abs_neg]; exact (le_max_right _ _).trans hy)).2
  rw [abs_neg] at g1 g2
  have e1 : (((1 - a : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) = 1 - (a + y * I) := by push_cast; ring
  have e2 : (((3 / 2 - a : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) = 3 / 2 - (a + y * I) := by push_cast; ring
  rw [e1] at g1
  rw [e2] at g2
  have hp : |y| ^ (3 / 2 - a - 1 / 2) = |y| ^ (1 - a - 1 / 2) * |y| ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hy0]; congr 1; ring
  rw [hp] at g2
  have hq : ‖gammaQ (a + y * I)‖ ≤ 4 * |y| ^ (-(1 / 2) : ℝ) := by
    rw [gammaQ, norm_mul, norm_inv, Real.rpow_neg hy0.le]
    have p1 : 0 < √(2 * π) * |y| ^ (1 - a - 1 / 2) * Real.exp (-(π * |y|) / 2) := by positivity
    have p2 : 0 < |y| ^ (1 / 2 : ℝ) := by positivity
    generalize hW : √(2 * π) * |y| ^ (1 - a - 1 / 2) * Real.exp (-(π * |y|) / 2) = W at *
    have g2' : 1 / 2 * (W * |y| ^ (1 / 2 : ℝ)) ≤ ‖Gamma (3 / 2 - (a + y * I))‖ := by
      refine le_trans (le_of_eq ?_) g2
      rw [← hW]; ring
    generalize |y| ^ (1 / 2 : ℝ) = r at *
    calc ‖Gamma (1 - (a + y * I))‖ * ‖Gamma (3 / 2 - (a + y * I))‖⁻¹ ≤ 2 * W * (1 / 2 * (W * r))⁻¹ := by gcongr
      _ = 4 * r⁻¹ := by field_simp; norm_num
  have hμ : (ν + 1 / 2).re = ν.re + 1 / 2 := by simp
  rw [mbS, norm_mul]
  refine (mul_le_mul h1 hq (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [hμ, show 2 * a - ν.re - 2 = 2 * a - (ν.re + 1 / 2) - 1 + -(1 / 2) by ring, Real.rpow_add hy0]
  ring

theorem tendsto_mbS_horizontal (ν : ℂ) {x : ℝ} (hx : 0 < x) {σ₁ σ₂ : ℝ} (h12 : σ₁ ≤ σ₂) (h1 : σ₂ < 1) (hσ : 2 * σ₂ < 1 + ν.re)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    Tendsto (fun T : ℝ => ∫ σ in σ₁..σ₂, mbS ν x (σ + (s * T : ℝ) * I)) atTop (𝓝 0) := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_gammaQ h1
  obtain ⟨T₁, C, hT₁, hC, hb⟩ := exists_bound_mbJ_vertical (ν + 1 / 2) hx σ₁ σ₂
  have hμ : (ν + 1 / 2).re = ν.re + 1 / 2 := by simp
  set q := 2 * σ₂ - (ν + 1 / 2).re - 1
  have hq : q < 0 := by simp only [q, hμ]; linarith
  refine squeeze_zero_norm' (a := fun T : ℝ => C * T ^ q * B * |σ₂ - σ₁|) ?_ ?_
  · filter_upwards [eventually_ge_atTop T₁] with T hT
    have hT1 : 1 ≤ T := hT₁.trans hT
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ' => ?_
    have hσI : σ ∈ Icc σ₁ σ₂ := by
      rw [uIoc_of_le h12] at hσ'; exact ⟨hσ'.1.le, hσ'.2⟩
    have habs : |s * T| = T := by
      rcases hs with rfl | rfl <;> simp [abs_of_pos (by linarith : (0 : ℝ) < T)]
    have := hb σ hσI (s * T) (by rw [habs]; exact hT)
    rw [habs] at this
    rw [mbS, norm_mul]
    refine mul_le_mul (this.trans (mul_le_mul_of_nonneg_left ?_ hC)) (hB _ (by simpa using hσI.2)) (norm_nonneg _) (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith [hσI.2])
  · have := (((tendsto_rpow_neg_atTop (y := -q) (by linarith)).const_mul C).mul_const B).mul_const |σ₂ - σ₁|
    simp only [neg_neg, mul_zero, zero_mul] at this
    exact this

/-- **DLMF 11.5.8**: `(½x)^{−ν−1}𝐇_ν(x) = −(2πi)⁻¹ ∫_{−i∞}^{i∞} π csc(πs)/(Γ(3/2+s)Γ(3/2+ν+s)) (¼x²)^s ds`, `x > 0`, `ℜν > −1`, along `ℜs = −a`,
`0 < a < 1`, `2a < 1 + ℜν`, which separates `s = 0, 1, 2, …` from `s = −1, −2, …`; the integral converges absolutely. -/
theorem dlmf_11_5_8 {ν : ℂ} {x : ℝ} (hx : 0 < x) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (haν : 2 * a < 1 + ν.re) {g : ℂ → ℂ}
    (hg : ∀ s, g s = π / sin (π * s) / (Gamma (3 / 2 + s) * Gamma (3 / 2 + ν + s)) * (1 / 4 * (x : ℂ) ^ 2) ^ s) :
    Integrable (fun τ : ℝ => g (-a + τ * I)) ∧
      (1 / 2 * (x : ℂ)) ^ (-ν - 1) * struveH ν x = -(1 / (2 * π * I) * (I * ∫ τ : ℝ, g (-a + τ * I))) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hx2 : (x : ℂ) / 2 ≠ 0 := div_ne_zero hx0 two_ne_zero
  have hq := half_mul_ne_zero hx0
  have h0 : (2 * π * I : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero
  obtain ⟨B, hB0, hB⟩ := exists_bound_gammaQ ha1
  set F := mbS ν (x : ℂ) with hFdef
  set P := (1 / 2 * (x : ℂ)) ^ (ν + 1 / 2) with hP
  have hP0 : P ≠ 0 := by rw [hP, Ne, cpow_eq_zero_iff]; push Not; exact fun h => absurd h hq
  -- back to `s`
  have hF : ∀ s, F (-s) = -P * g s := fun s => by
    have e : (1 / 4 * (x : ℂ) ^ 2) ^ s = ((x : ℂ) / 2) ^ (2 * s) := by
      have h1 : (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) := by push_cast; rfl
      have h2 : 1 / 4 * (x : ℂ) ^ 2 = (((x / 2) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      have hp : 0 < x / 2 := by positivity
      rw [cpow_def_of_ne_zero hx2, h1, h2, cpow_def_of_ne_zero (ofReal_ne_zero.2 (by positivity)), ← ofReal_log (by positivity),
        ← ofReal_log hp.le, Real.log_pow]
      congr 1; push_cast; ring
    rw [hFdef, mbS_neg_eq, hg, e, cpow_add _ _ hx2, hP, show 1 / 2 * (x : ℂ) = x / 2 by ring]; ring
  have hFn : ∀ τ : ℝ, F (a + ((-τ : ℝ) : ℂ) * I) = -P * g (-a + τ * I) := fun τ => by
    rw [← hF]; congr 1; push_cast; ring
  have hIA : Integrable fun y : ℝ => F (a + y * I) := integrable_mbS_right ν hx ha ha1 haν
  have hint : Integrable fun τ : ℝ => g (-a + τ * I) := by
    refine (hIA.comp_neg.const_mul (-P)⁻¹).congr (Eventually.of_forall fun τ => ?_)
    simp only
    rw [hFn, inv_mul_cancel_left₀ (neg_ne_zero.2 hP0)]
  refine ⟨hint, ?_⟩
  have hconv : ∫ y : ℝ, F (a + y * I) = -P * ∫ τ : ℝ, g (-a + τ * I) := by
    rw [← integral_neg_eq_self (fun y : ℝ => F (a + y * I)), ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall hFn)
  set X : ℕ → ℝ := fun N => -((N : ℝ) + 1 / 2)
  have hμ : (ν + 1 / 2).re = ν.re + 1 / 2 := by simp
  have hXpole : ∀ N m : ℕ, X N ≠ -m := fun N m h => by
    have h1 : (2 * N + 1 : ℝ) = 2 * m := by simp only [X] at h; linarith
    have h2 : 2 * N + 1 = 2 * m := by exact_mod_cast h1
    omega
  have hIH : Integrable fun y : ℝ => mbJ (ν + 1 / 2) x (((-(1 / 2) : ℝ) : ℂ) + y * I) :=
    integrable_mbJ_vertical (ν + 1 / 2) hx (by rw [hμ]; linarith) fun m h => hXpole 0 m (by simp only [X, Nat.cast_zero, zero_add]; exact h)
  set w : ℕ → ℝ := fun N => (N + 1) * (((x / 2) ^ 2) ^ N / ((N.factorial : ℝ) ^ 2)) with hw
  have hw0 : ∀ N, 0 ≤ w N := fun N => by simp only [hw]; positivity
  have hbd : ∀ (N : ℕ) (y : ℝ), ‖F (((X N : ℝ) : ℂ) + y * I)‖ ≤ w N * B * ‖mbJ (ν + 1 / 2) x (((-(1 / 2) : ℝ) : ℂ) + y * I)‖ := fun N y => by
    have h1 := norm_mbJ_shift_le' (μ := ν + 1 / 2) (by rw [hμ]; linarith) hx N y
    have h2 : (((X N : ℝ) : ℂ) + y * I).re ≤ a := by simp [X]; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    rw [hFdef, mbS, norm_mul]
    refine (mul_le_mul h1 (hB _ h2) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (hw0 N))).trans (le_of_eq ?_)
    simp only [hw]; ring
  have hIL : ∀ N : ℕ, Integrable fun y : ℝ => F (((X N : ℝ) : ℂ) + y * I) := fun N =>
    (hIH.norm.const_mul (w N * B)).mono' (continuous_mbS_vertical ν hx (hXpole N)
      (by simp only [X]; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])).aestronglyMeasurable (Eventually.of_forall (hbd N))
  -- step 1: the rectangles, `T → ∞`
  set S : ℕ → ℂ := fun N => ∑ k ∈ Finset.range (N + 1), P * (struveC ν k * (1 / 4 * (x : ℂ) ^ 2) ^ k)
  have hstep : ∀ N : ℕ, 2 * π * I * S N =
      I * (∫ y : ℝ, F (a + y * I)) - I * ∫ y : ℝ, F (((X N : ℝ) : ℂ) + y * I) := by
    intro N
    have hR : ∀ᶠ T : ℝ in atTop, rectBoundary F ⟨X N, -T⟩ ⟨a, T⟩ = 2 * π * I * S N := by
      filter_upwards [eventually_gt_atTop 0] with T hT
      exact rect_mbS ν hx0 hT ha ha1 N
    have hXa : X N ≤ a := by simp only [X]; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have hb := tendsto_mbS_horizontal ν hx (σ₁ := X N) (σ₂ := a) hXa ha1 haν (-1) (Or.inr rfl)
    have ht := tendsto_mbS_horizontal ν hx (σ₁ := X N) (σ₂ := a) hXa ha1 haν 1 (Or.inl rfl)
    have hr := intervalIntegral_tendsto_integral hIA tendsto_neg_atTop_atBot tendsto_id
    have hl := intervalIntegral_tendsto_integral (hIL N) tendsto_neg_atTop_atBot tendsto_id
    have hlim : Tendsto (fun T : ℝ => rectBoundary F ⟨X N, -T⟩ ⟨a, T⟩) atTop
        (𝓝 (0 - 0 + I * (∫ y : ℝ, F (a + y * I)) - I * ∫ y : ℝ, F (((X N : ℝ) : ℂ) + y * I))) := by
      refine (((hb.sub ht).add (hr.const_mul I)).sub (hl.const_mul I)).congr fun T => ?_
      rw [rectBoundary_strip]
      simp only [id]
      congr 3 <;> refine intervalIntegral.integral_congr fun σ _ => ?_ <;> congr 1 <;> push_cast <;>
        ring
    have := tendsto_nhds_unique (tendsto_const_nhds.congr' (hR.mono fun T h => h.symm)) hlim
    rw [this]; ring
  -- step 2: `N → ∞`
  have hwt : Tendsto w atTop (𝓝 0) := by
    refine squeeze_zero hw0 (g := fun N => 2 * (((x / 2) ^ 2) ^ N / N.factorial)) (fun N => ?_) ?_
    · have h1 : ((N + 1 : ℕ) : ℝ) ≤ ((2 * N.factorial : ℕ) : ℝ) := by
        exact_mod_cast (by have := N.self_le_factorial; have := N.factorial_pos; omega : N + 1 ≤ 2 * N.factorial)
      push_cast at h1
      have hF : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
      simp only [hw]
      calc (N + 1 : ℝ) * (((x / 2) ^ 2) ^ N / ((N.factorial : ℝ) ^ 2)) ≤ 2 * N.factorial * (((x / 2) ^ 2) ^ N / ((N.factorial : ℝ) ^ 2)) := by
            gcongr
        _ = _ := by field_simp
    · have h := (FloorSemiring.tendsto_pow_div_factorial_atTop ((x / 2) ^ 2)).const_mul 2
      rwa [mul_zero] at h
  have hL0 : Tendsto (fun N : ℕ => ∫ y : ℝ, F (((X N : ℝ) : ℂ) + y * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N : ℕ => w N * B * ∫ y : ℝ, ‖mbJ (ν + 1 / 2) x (((-(1 / 2) : ℝ) : ℂ) + y * I)‖) (fun N => ?_) ?_
    · refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      exact integral_mono (hIL N).norm (hIH.norm.const_mul _) (hbd N)
    · simpa using (hwt.mul_const B).mul_const (∫ y : ℝ, ‖mbJ (ν + 1 / 2) x (((-(1 / 2) : ℝ) : ℂ) + y * I)‖)
  have hlim2 : Tendsto (fun N => 2 * π * I * S N) atTop (𝓝 (I * (∫ y : ℝ, F (a + y * I)) - I * 0)) := by
    simp_rw [hstep]; exact tendsto_const_nhds.sub (hL0.const_mul I)
  have he := tendsto_nhds_unique ((tendsto_sum_struveC ν x).const_mul (2 * π * I)) hlim2
  rw [mul_zero, sub_zero, hconv, ← hP] at he
  rw [struveH_eq, qser, ← mul_assoc, ← cpow_add _ _ hq, show -ν - 1 + (ν + 1) = 0 by ring, cpow_zero, one_mul, one_div_mul_eq_div (2 * π * I), ← neg_div,
    eq_div_iff h0]
  refine mul_left_cancel₀ hP0 ?_
  linear_combination he

end Azurite.DLMF
