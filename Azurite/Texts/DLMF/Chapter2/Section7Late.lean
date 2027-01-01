/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter2.Section7Stokes
public import Azurite.Texts.DLMF.Chapter5.Section6

@[expose] public section

/-!
# DLMF 2.7.12–2.7.13, 2.7.18: late coefficients at a rank-one singularity

Olde Daalhuis and Olver (1994), Theorem 2.1. In the logarithmic variable `ζ` (`z = e^ζ`) the
keyhole contour of their Lemma 3.2 is a rectangle `R₀ ≤ ℜζ ≤ R`, `θ ≤ ℑζ ≤ θ + 2π`; Cauchy's
theorem (`rect_coeff`) gives

  `2πi Aₛ = ∫_{R₀}^∞ e^{s(x + iθ)} (v(x + iθ + 2πi) − v(x + iθ)) dx + i ∫_θ^{θ+2π} e^{sζ} v(ζ) dy`

for `v(ζ) ∼ ∑ Aₖ e^{−kζ}` on the strip. The connection formula turns the jump of `v` into
`e^{−e^X + κX}` times a function with an expansion, and the resulting integrals are incomplete
Gamma functions (`ray_gamma_asymp`).
-/

open Complex Filter Topology Set Metric Finset MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### Gamma integrals in the logarithmic variable -/

/-- `e^{pX − e^X}`: the Gamma integrand after `t = e^X`. -/
noncomputable def gexp (p : ℂ) (X : ℝ) : ℂ := cexp (p * X - Real.exp X)

theorem norm_gexp (p : ℂ) (X : ℝ) : ‖gexp p X‖ = Real.exp (p.re * X - Real.exp X) := by
  rw [gexp, Complex.norm_exp]; simp [Complex.exp_ofReal_re]

theorem continuous_gexp (p : ℂ) : Continuous (gexp p) := by
  unfold gexp; fun_prop

theorem gexp_eq (p : ℂ) (X : ℝ) :
    gexp p X = Real.exp X • ((Real.exp (-Real.exp X) : ℂ) * (Real.exp X : ℂ) ^ (p - 1)) := by
  rw [Complex.real_smul, ofReal_exp_cpow, gexp, Complex.ofReal_exp, Complex.ofReal_exp]
  push_cast
  simp only [← Complex.exp_add]
  congr 1
  ring

theorem integrable_gexp {p : ℂ} (hp : 0 < p.re) : Integrable (gexp p) := by
  have h := (integrable_comp_exp (fun x : ℝ => ((-x).exp * x ^ (p - 1) : ℂ))).mpr
    (Complex.GammaIntegral_convergent hp)
  refine h.congr (Eventually.of_forall fun X => ?_)
  rw [gexp_eq]

theorem integral_gexp {p : ℂ} (hp : 0 < p.re) : ∫ X : ℝ, gexp p X = Gamma p := by
  rw [Complex.Gamma_eq_integral hp, Complex.GammaIntegral, ← integral_comp_exp]
  congr 1
  funext X
  rw [gexp_eq]

/-- `∫_ℝ e^{xX − e^X} dX = Γ(x)` for real `x > 0`. -/
theorem integral_gexp_real {x : ℝ} (hx : 0 < x) :
    ∫ X : ℝ, Real.exp (x * X - Real.exp X) = Real.Gamma x := by
  have h := integral_gexp (p := (x : ℂ)) (by simpa using hx)
  rw [Complex.Gamma_ofReal] at h
  have e : (fun X : ℝ => gexp x X) = fun X : ℝ => ((Real.exp (x * X - Real.exp X) : ℝ) : ℂ) := by
    funext X; rw [gexp]; push_cast; rfl
  rw [e, integral_complex_ofReal] at h
  exact_mod_cast h

theorem integrable_gexp_real {x : ℝ} (hx : 0 < x) :
    Integrable fun X : ℝ => Real.exp (x * X - Real.exp X) := by
  have h := (integrable_gexp (p := (x : ℂ)) (by simpa using hx)).norm
  refine h.congr (Eventually.of_forall fun X => ?_)
  simp [norm_gexp]

/-- The lower tail: `|∫_{−∞}^{X₀} e^{pX − e^X} dX| ≤ e^{X₀ ℜp}/ℜp`. -/
theorem norm_integral_Iic_gexp_le {p : ℂ} (hp : 0 < p.re) (X₀ : ℝ) :
    ‖∫ X in Iic X₀, gexp p X‖ ≤ Real.exp (p.re * X₀) / p.re := by
  rw [← integral_exp_mul_Iic hp X₀]
  refine norm_integral_le_of_norm_le (integrableOn_exp_mul_Iic hp X₀)
    (Eventually.of_forall fun X => ?_)
  rw [norm_gexp]
  exact Real.exp_le_exp.mpr (by linarith [Real.exp_pos X])

/-- The upper part: `∫_{X₀}^∞ e^{pX − e^X} dX = Γ(p) − ∫_{−∞}^{X₀}`. -/
theorem integral_Ioi_gexp {p : ℂ} (hp : 0 < p.re) (X₀ : ℝ) :
    ∫ X in Ioi X₀, gexp p X = Gamma p - ∫ X in Iic X₀, gexp p X := by
  rw [← integral_gexp hp, ← intervalIntegral.integral_Iic_add_Ioi
    (integrable_gexp hp).integrableOn (integrable_gexp hp).integrableOn]
  ring

/-- Real `Γ` outgrows every geometric sequence. -/
theorem exists_pow_le_Gamma {A : ℝ} (hA0 : 0 ≤ A) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∃ N, ∀ s : ℕ, N ≤ s → A ^ s ≤ C * Real.Gamma (s + r) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (A + |r| + 1)
  have hpos : ∀ s : ℕ, N ≤ s → 0 < (s : ℝ) + r := fun s hs => by
    have : (N : ℝ) ≤ s := by exact_mod_cast hs
    linarith [neg_abs_le r]
  have hG := Real.Gamma_pos_of_pos (hpos N le_rfl)
  refine ⟨A ^ N / Real.Gamma (N + r), by positivity, N, fun s hs => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  induction k with
  | zero => simp only [add_zero]; rw [div_mul_cancel₀ _ hG.ne']
  | succ k ih =>
    have hk := ih (by omega)
    have hp := hpos (N + k) (by omega)
    rw [show N + (k + 1) = N + k + 1 by ring, pow_succ]
    push_cast at hk hp ⊢
    rw [show (N : ℝ) + k + 1 + r = (N + k + r) + 1 by ring, Real.Gamma_add_one hp.ne']
    have hA : A ≤ (N : ℝ) + k + r := by
      have : (N : ℝ) ≤ N + k := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      linarith [neg_abs_le r]
    have hC : 0 ≤ A ^ N / Real.Gamma (N + r) := by positivity
    have hGk := Real.Gamma_pos_of_pos hp
    calc A ^ (N + k) * A ≤ A ^ N / Real.Gamma (N + r) * Real.Gamma (N + k + r) * A :=
          mul_le_mul_of_nonneg_right hk hA0
      _ ≤ A ^ N / Real.Gamma (N + r) * Real.Gamma (N + k + r) * (N + k + r) := by
          apply mul_le_mul_of_nonneg_left hA; positivity
      _ = _ := by ring

/-- `Γ(x) ≤ C |Γ(x + iy)|` for real `x ≥ ½` (DLMF 5.6.7). -/
theorem Gamma_re_le_norm (q : ℂ) (hq : 1 / 2 ≤ q.re) :
    Real.Gamma q.re ≤ √(Real.cosh (π * q.im)) * ‖Gamma q‖ := by
  have h := dlmf_5_6_7 hq q.im
  rw [show ((q.re : ℂ) + q.im * I) = q from Complex.re_add_im q] at h
  have hc : 0 < Real.cosh (π * q.im) := Real.cosh_pos _
  have hs : √(1 / Real.cosh (π * q.im)) * √(Real.cosh (π * q.im)) = 1 := by
    rw [← Real.sqrt_mul (by positivity), one_div, inv_mul_cancel₀ hc.ne', Real.sqrt_one]
  calc Real.Gamma q.re = √(Real.cosh (π * q.im)) * (√(1 / Real.cosh (π * q.im)) *
        Real.Gamma q.re) := by rw [← mul_assoc, mul_comm (√_), hs, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

/-- Olde Daalhuis–Olver (1994), proof of Theorem 2.1: if `u(X) ∼ ∑ Bⱼ e^{−jX}` as `X → ∞`, then
`∫_{X₀}^∞ e^{(s+κ)X − e^X} u(X) dX = ∑_{j<J} Bⱼ Γ(s + κ − j) + O(Γ(s + κ − J))` as `s → ∞`. -/
theorem ray_gamma_asymp (κ : ℂ) (X₀ : ℝ) {u : ℝ → ℂ} {B : ℕ → ℂ} (hu : ContinuousOn u (Ici X₀))
    (hB : ∀ m : ℕ, ∃ C R : ℝ, ∀ X : ℝ, R ≤ X →
      ‖u X - ∑ j ∈ range m, B j * cexp (-(j * X))‖ ≤ C * Real.exp (-(m * X))) (J : ℕ) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
      ‖(∫ X in Ioi X₀, gexp (s + κ) X * u X) - ∑ j ∈ range J, B j * Gamma (s + κ - j)‖ ≤
        C * ‖Gamma (s + κ - J)‖ := by
  set r : ℝ → ℂ := fun X => u X - ∑ j ∈ range J, B j * cexp (-(j * X)) with hr
  have hrc : ContinuousOn r (Ici X₀) := hu.sub (by fun_prop)
  obtain ⟨C₀, R, hCR⟩ := hB J
  set R' := max R X₀
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := X₀) (b := R')).exists_bound_of_continuousOn
    (hrc.mono Icc_subset_Ici_self)
  set C' := max (max C₀ 0) (max M 0 * Real.exp (J * R'))
  have hC'0 : 0 ≤ C' := le_max_of_le_left (le_max_right _ _)
  have hrb : ∀ X, X₀ ≤ X → ‖r X‖ ≤ C' * Real.exp (-(J * X)) := by
    intro X hX
    rcases le_or_gt R' X with h | h
    · calc ‖r X‖ ≤ C₀ * Real.exp (-(J * X)) := hCR X (le_trans (le_max_left _ _) h)
        _ ≤ C' * Real.exp (-(J * X)) := mul_le_mul_of_nonneg_right
            (le_trans (le_max_left _ _) (le_max_left _ _)) (by positivity)
    · have h1 := hM X ⟨hX, h.le⟩
      have h2 : 1 ≤ Real.exp (J * R') * Real.exp (-(J * X)) := by
        rw [← Real.exp_add]; apply Real.one_le_exp
        nlinarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
      calc ‖r X‖ ≤ max M 0 := h1.trans (le_max_left _ _)
        _ ≤ max M 0 * (Real.exp (J * R') * Real.exp (-(J * X))) := by
            nlinarith [le_max_right M 0]
        _ ≤ C' * Real.exp (-(J * X)) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  obtain ⟨C₁, hC₁0, N₁, hC₁⟩ := exists_pow_le_Gamma (Real.exp_pos X₀).le (κ.re - J)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (|κ.re| + J + 1)
  refine ⟨(∑ j ∈ range J, ‖B j‖ * Real.exp ((κ.re - j) * X₀) * C₁ + C') *
    √(Real.cosh (π * κ.im)), max N₁ N₂, fun s hs => ?_⟩
  have hsN : (N₂ : ℝ) ≤ s := by exact_mod_cast le_trans (le_max_right _ _) hs
  have hre : ∀ j : ℕ, j ≤ J → 1 ≤ ((s : ℂ) + κ - j).re := by
    intro j hj
    have : (j : ℝ) ≤ J := by exact_mod_cast hj
    simp only [sub_re, add_re, natCast_re]
    linarith [neg_abs_le κ.re]
  have hsplit : ∀ X, gexp (s + κ) X * u X =
      ∑ j ∈ range J, B j * gexp (s + κ - j) X + gexp (s + κ) X * r X := by
    intro X
    have : ∀ j : ℕ, gexp (s + κ) X * (B j * cexp (-(j * X))) = B j * gexp (s + κ - j) X := by
      intro j; simp only [gexp]; rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring
    simp only [hr, mul_sub, Finset.mul_sum, this]; ring
  have hint : ∀ j : ℕ, j ≤ J → IntegrableOn (gexp (s + κ - j)) (Ioi X₀) := fun j hj =>
    (integrable_gexp (by linarith [hre j hj])).integrableOn
  have hx : 0 < (s : ℝ) + κ.re - J := by
    have := hre J le_rfl; simp only [sub_re, add_re, natCast_re] at this; linarith
  have hremb : ∀ X ∈ Ioi X₀, ‖gexp (s + κ) X * r X‖ ≤
      C' * Real.exp (((s : ℝ) + κ.re - J) * X - Real.exp X) := by
    intro X hX
    rw [norm_mul, norm_gexp]
    calc _ ≤ Real.exp ((s + κ).re * X - Real.exp X) * (C' * Real.exp (-(J * X))) :=
          mul_le_mul_of_nonneg_left (hrb X (le_of_lt hX)) (by positivity)
      _ = _ := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2
          simp only [add_re, natCast_re]; ring
  have hremi : IntegrableOn (fun X => gexp (s + κ) X * r X) (Ioi X₀) := by
    refine Integrable.mono' ((integrable_gexp_real hx).const_mul C').integrableOn ?_ ?_
    · exact ((continuous_gexp _).continuousOn.mul (hrc.mono Ioi_subset_Ici_self)).aestronglyMeasurable
        measurableSet_Ioi
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hremb)
  have hI : ∫ X in Ioi X₀, gexp (s + κ) X * u X =
      ∑ j ∈ range J, B j * (Gamma (s + κ - j) - ∫ X in Iic X₀, gexp (s + κ - j) X) +
        ∫ X in Ioi X₀, gexp (s + κ) X * r X := by
    simp_rw [hsplit]
    rw [integral_add (integrable_finsetSum _ fun j hj => (hint j (mem_range.mp hj).le).const_mul
      (B j)) hremi, integral_finsetSum _ fun j hj => (hint j (mem_range.mp hj).le).const_mul (B j)]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_const_mul, integral_Ioi_gexp (by linarith [hre j (mem_range.mp hj).le])]
  rw [hI]
  set Rm := ∫ X in Ioi X₀, gexp (s + κ) X * r X
  have e : ∑ j ∈ range J, B j * (Gamma (s + κ - j) - ∫ X in Iic X₀, gexp (s + κ - j) X) + Rm -
      ∑ j ∈ range J, B j * Gamma (s + κ - j) =
      Rm - ∑ j ∈ range J, B j * ∫ X in Iic X₀, gexp (s + κ - j) X := by
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  rw [e]
  set Γr := Real.Gamma ((s : ℝ) + κ.re - J)
  have hRm : ‖Rm‖ ≤ C' * Γr := by
    calc ‖Rm‖ ≤ ∫ X in Ioi X₀, C' * Real.exp (((s : ℝ) + κ.re - J) * X - Real.exp X) :=
          norm_integral_le_of_norm_le ((integrable_gexp_real hx).const_mul C').integrableOn
            ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hremb))
      _ ≤ ∫ X, C' * Real.exp (((s : ℝ) + κ.re - J) * X - Real.exp X) :=
          setIntegral_le_integral ((integrable_gexp_real hx).const_mul C')
            (Eventually.of_forall fun X => by positivity)
      _ = C' * Γr := by rw [integral_const_mul, integral_gexp_real hx]
  have hpow : Real.exp X₀ ^ s ≤ C₁ * Γr := by
    have := hC₁ s (le_trans (le_max_left _ _) hs)
    rwa [← add_sub_assoc] at this
  have hΓr : 0 < Γr := Real.Gamma_pos_of_pos hx
  have hIj : ∀ j ∈ range J, ‖B j * ∫ X in Iic X₀, gexp (s + κ - j) X‖ ≤
      ‖B j‖ * Real.exp ((κ.re - j) * X₀) * C₁ * Γr := by
    intro j hj
    have h1 := hre j (mem_range.mp hj).le
    rw [norm_mul, mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc _ ≤ Real.exp (((s : ℂ) + κ - j).re * X₀) / ((s : ℂ) + κ - j).re :=
          norm_integral_Iic_gexp_le (by linarith) X₀
      _ ≤ Real.exp (((s : ℂ) + κ - j).re * X₀) := div_le_self (by positivity) h1
      _ = Real.exp ((κ.re - j) * X₀) * Real.exp X₀ ^ s := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1
          simp only [sub_re, add_re, natCast_re]; ring
      _ ≤ Real.exp ((κ.re - j) * X₀) * (C₁ * Γr) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  have hG := Gamma_re_le_norm ((s : ℂ) + κ - J) (by linarith [hre J le_rfl])
  have hre' : ((s : ℂ) + κ - J).re = (s : ℝ) + κ.re - J := by simp
  have him' : ((s : ℂ) + κ - J).im = κ.im := by simp
  rw [hre', him'] at hG
  have hsum0 : 0 ≤ ∑ j ∈ range J, ‖B j‖ * Real.exp ((κ.re - j) * X₀) * C₁ :=
    Finset.sum_nonneg fun j _ => by positivity
  calc ‖Rm - ∑ j ∈ range J, B j * ∫ X in Iic X₀, gexp (s + κ - j) X‖
      ≤ ‖Rm‖ + ∑ j ∈ range J, ‖B j * ∫ X in Iic X₀, gexp (s + κ - j) X‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_sum_le _ _)
    _ ≤ C' * Γr + ∑ j ∈ range J, ‖B j‖ * Real.exp ((κ.re - j) * X₀) * C₁ * Γr :=
        add_le_add hRm (Finset.sum_le_sum hIj)
    _ = (∑ j ∈ range J, ‖B j‖ * Real.exp ((κ.re - j) * X₀) * C₁ + C') * Γr := by
        rw [add_comm, ← Finset.sum_mul, add_mul, mul_comm C']
    _ ≤ (∑ j ∈ range J, ‖B j‖ * Real.exp ((κ.re - j) * X₀) * C₁ + C') *
        (√(Real.cosh (π * κ.im)) * ‖Gamma ((s : ℂ) + κ - J)‖) :=
        mul_le_mul_of_nonneg_left hG (by positivity)
    _ = _ := by ring

/-! ### The rectangle in the logarithmic variable -/

/-- `∫_θ^{θ+2π} e^{m(R + iy)} dy = 2π δ_{m0}`. -/
theorem integral_cexp_pow_period (R θ : ℝ) (m : ℕ) :
    ∫ y in θ..θ + 2 * π, cexp (R + y * I) ^ m = if m = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hm
  · subst hm; simp
  · have hc : (m : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hm) I_ne_zero
    have e : ∀ y : ℝ, cexp (R + y * I) ^ m = cexp (m * R) * cexp ((m * I) * y) := by
      intro y; rw [← Complex.exp_natCast_mul, ← Complex.exp_add]; congr 1; ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hc]
    have : cexp ((m * I) * ((θ + 2 * π : ℝ) : ℂ)) = cexp ((m * I) * (θ : ℂ)) := by
      rw [show (m * I) * ((θ + 2 * π : ℝ) : ℂ) = (m * I) * θ + m * (2 * π * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    rw [this, sub_self, zero_div, mul_zero]

/-- The coefficient of `e^{−sζ}` from the right side `ℜζ = R` of the rectangle:
`i ∫_θ^{θ+2π} e^{sζ} v(ζ) dy → 2πi Aₛ` as `R → ∞`. -/
theorem tendsto_right_side {v : ℂ → ℂ} {b θ : ℝ} (hv : DifferentiableOn ℂ v {ζ | b < ζ.re})
    {A : ℕ → ℂ} (hA : ∀ K : ℕ, ∃ C R : ℝ, ∀ ζ : ℂ, θ ≤ ζ.im → ζ.im ≤ θ + 2 * π → R ≤ ζ.re →
      ‖v ζ - ∑ k ∈ range K, A k * (cexp ζ)⁻¹ ^ k‖ ≤ C * Real.exp (-(K * ζ.re))) (s : ℕ) :
    Tendsto (fun R : ℝ => I * ∫ y in θ..θ + 2 * π, cexp (s * (R + y * I)) * v (R + y * I)) atTop
      (𝓝 (2 * π * I * A s)) := by
  obtain ⟨C, R₁, hC⟩ := hA (s + 1)
  set P : ℂ → ℂ := fun ζ => ∑ k ∈ range (s + 1), A k * cexp ζ ^ (s - k)
  have hP : ∀ R : ℝ, ∫ y in θ..θ + 2 * π, P (R + y * I) = 2 * π * A s := by
    intro R
    simp only [P]
    rw [intervalIntegral.integral_finsetSum fun k _ => by
      apply Continuous.intervalIntegrable; fun_prop]
    simp_rw [intervalIntegral.integral_const_mul, integral_cexp_pow_period]
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun k hk => by
      simp [show s - k ≠ 0 by have := mem_range.mp hk; omega]]
    simp; ring
  have hdiff : ∀ ζ : ℂ, cexp (s * ζ) * v ζ - P ζ =
      cexp (s * ζ) * (v ζ - ∑ k ∈ range (s + 1), A k * (cexp ζ)⁻¹ ^ k) := by
    intro ζ
    simp only [P, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk : k ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have h0 : cexp ζ ^ k ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero ζ)
    rw [Complex.exp_natCast_mul, ← pow_sub_mul_pow (cexp ζ) hk, inv_pow]
    field_simp
  have hcont : ∀ R : ℝ, b < R → ContinuousOn (fun y : ℝ => v (R + y * I)) (uIcc θ (θ + 2 * π)) :=
    fun R hR => hv.continuousOn.comp (by fun_prop) fun y _ => by simpa using hR
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun R : ℝ => 2 * π * C * Real.exp (-R)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (2 * π * C)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (max R₁ (b + 1))] with R hR
  have hRb : b < R := by linarith [le_max_right R₁ (b + 1)]
  have hint1 : IntervalIntegrable (fun y : ℝ => cexp (s * (R + y * I)) * v (R + y * I)) volume θ
      (θ + 2 * π) :=
    ((by fun_prop : Continuous fun y : ℝ => cexp (s * (R + y * I))).continuousOn.mul
      (hcont R hRb)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun y : ℝ => P (R + y * I)) volume θ (θ + 2 * π) := by
    apply Continuous.intervalIntegrable; simp only [P]; fun_prop
  rw [show 2 * (π : ℂ) * I * A s = I * (2 * π * A s) by ring, ← hP R, ← mul_sub, ← intervalIntegral.integral_sub hint1 hint2, norm_mul, norm_I, one_mul]
  simp_rw [hdiff]
  have hb : ∀ y ∈ Set.uIoc θ (θ + 2 * π), ‖cexp (s * (R + y * I)) *
      (v (R + y * I) - ∑ k ∈ range (s + 1), A k * (cexp (R + y * I))⁻¹ ^ k)‖ ≤
        C * Real.exp (-R) := by
    intro y hy
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at hy
    have h1 := hC (R + y * I) (by simp; exact hy.1.le) (by simp; exact hy.2)
      (by simp; exact le_trans (le_max_left _ _) hR)
    rw [norm_mul, Complex.norm_exp]
    have hre : (s * ((R : ℂ) + y * I)).re = s * R := by simp
    have hre' : ((R : ℂ) + y * I).re = R := by simp
    rw [hre]; rw [hre'] at h1
    calc Real.exp (s * R) * ‖v (R + y * I) - ∑ k ∈ range (s + 1), A k * (cexp (R + y * I))⁻¹ ^ k‖
        ≤ Real.exp (s * R) * (C * Real.exp (-((s + 1 : ℕ) * R))) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = C * Real.exp (-R) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; push_cast; ring
  calc _ ≤ C * Real.exp (-R) * |θ + 2 * π - θ| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hb
    _ = 2 * π * C * Real.exp (-R) := by
        rw [show θ + 2 * π - θ = 2 * π by ring, abs_of_pos (by positivity)]; ring

/-- Cauchy's theorem on the rectangle `R₀ ≤ ℜζ ≤ R`, `θ ≤ ℑζ ≤ θ + 2π`, with `R → ∞`
(Olde Daalhuis–Olver 1994, Lemma 3.2 in the logarithmic variable). -/
theorem rect_coeff {v : ℂ → ℂ} {b θ R₀ : ℝ} (hv : DifferentiableOn ℂ v {ζ | b < ζ.re})
    (hR₀ : b < R₀) {A : ℕ → ℂ}
    (hA : ∀ K : ℕ, ∃ C R : ℝ, ∀ ζ : ℂ, θ ≤ ζ.im → ζ.im ≤ θ + 2 * π → R ≤ ζ.re →
      ‖v ζ - ∑ k ∈ range K, A k * (cexp ζ)⁻¹ ^ k‖ ≤ C * Real.exp (-(K * ζ.re))) (s : ℕ)
    (hint : IntegrableOn (fun x : ℝ => cexp (s * (x + θ * I)) *
      (v (x + (θ + 2 * π : ℝ) * I) - v (x + θ * I))) (Ioi R₀)) :
    2 * π * I * A s = (∫ x in Ioi R₀, cexp (s * (x + θ * I)) *
        (v (x + (θ + 2 * π : ℝ) * I) - v (x + θ * I))) +
      I * ∫ y in θ..θ + 2 * π, cexp (s * (R₀ + y * I)) * v (R₀ + y * I) := by
  set f : ℂ → ℂ := fun ζ => cexp (s * ζ) * v ζ with hf
  have hfd : DifferentiableOn ℂ f {ζ | b < ζ.re} :=
    ((Complex.differentiable_exp.comp (differentiable_id.const_mul _)).differentiableOn).mul hv
  have hcont : ∀ y : ℝ, ContinuousOn (fun x : ℝ => f (x + y * I)) (Ici R₀) := fun y =>
    hfd.continuousOn.comp (by fun_prop) fun x hx => by
      simp only [Set.mem_ofPred_eq, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]; simp at hx ⊢
      linarith
  have hper : ∀ x : ℝ, cexp (s * (x + (θ + 2 * π : ℝ) * I)) = cexp (s * (x + θ * I)) := by
    intro x
    rw [show (s : ℂ) * (x + (θ + 2 * π : ℝ) * I) = s * (x + θ * I) + s * (2 * π * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have key : ∀ R : ℝ, R₀ ≤ R →
      I * (∫ y in θ..θ + 2 * π, f (R + y * I)) =
        (∫ x in R₀..R, cexp (s * (x + θ * I)) * (v (x + (θ + 2 * π : ℝ) * I) - v (x + θ * I))) +
          I * ∫ y in θ..θ + 2 * π, f (R₀ + y * I) := by
    intro R hR
    have H : DifferentiableOn ℂ f (uIcc (R₀ + θ * I : ℂ).re (R + (θ + 2 * π : ℝ) * I : ℂ).re ×ℂ
        uIcc (R₀ + θ * I : ℂ).im (R + (θ + 2 * π : ℝ) * I : ℂ).im) := by
      refine hfd.mono fun ζ hζ => ?_
      rw [mem_reProdIm] at hζ
      simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
        add_zero] at hζ
      rw [uIcc_of_le hR] at hζ
      exact lt_of_lt_of_le hR₀ hζ.1.1
    have h := integral_boundary_rect_eq_zero_of_differentiableOn f _ _ H
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
      add_zero, add_im, mul_im, zero_add, smul_eq_mul] at h
    have hi1 : IntervalIntegrable (fun x : ℝ => f (x + θ * I)) volume R₀ R :=
      ((hcont θ).mono (by rw [uIcc_of_le hR]; exact Icc_subset_Ici_self)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun x : ℝ => f (x + (θ + 2 * π : ℝ) * I)) volume R₀ R :=
      ((hcont _).mono (by rw [uIcc_of_le hR]; exact Icc_subset_Ici_self)).intervalIntegrable
    have hj : (∫ x in R₀..R, cexp (s * (x + θ * I)) *
        (v (x + (θ + 2 * π : ℝ) * I) - v (x + θ * I))) =
        (∫ x in R₀..R, f (x + (θ + 2 * π : ℝ) * I)) - ∫ x in R₀..R, f (x + θ * I) := by
      rw [← intervalIntegral.integral_sub hi2 hi1]
      congr 1; funext x; simp only [hf, hper]; ring
    rw [hj]
    push_cast at h ⊢
    linear_combination h
  have hL : Tendsto (fun R : ℝ => I * ∫ y in θ..θ + 2 * π, f (R + y * I)) atTop
      (𝓝 (2 * π * I * A s)) := tendsto_right_side hv hA s
  have hR : Tendsto (fun R : ℝ => (∫ x in R₀..R, cexp (s * (x + θ * I)) *
        (v (x + (θ + 2 * π : ℝ) * I) - v (x + θ * I))) +
          I * ∫ y in θ..θ + 2 * π, f (R₀ + y * I)) atTop
      (𝓝 ((∫ x in Ioi R₀, cexp (s * (x + θ * I)) *
        (v (x + (θ + 2 * π : ℝ) * I) - v (x + θ * I))) +
          I * ∫ y in θ..θ + 2 * π, f (R₀ + y * I))) :=
    (intervalIntegral_tendsto_integral_Ioi R₀ hint tendsto_id).add_const _
  exact tendsto_nhds_unique (hL.congr' ((eventually_ge_atTop R₀).mono fun R hR => key R hR)) hR

theorem setIntegral_Ioi_add_const_shift (f : ℝ → ℂ) (a σ : ℝ) :
    ∫ x in Ioi a, f (x + σ) = ∫ X in Ioi (a + σ), f X := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (fun X => (Ioi (a + σ)).indicator f X) σ]
  congr 1; funext x
  simp only [indicator, Set.mem_Ioi]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; linarith)

/-! ### The late coefficients -/

/-- Olde Daalhuis–Olver (1994), Theorem 2.1, in abstract form. `v(ζ) ∼ ∑ Aₖ e^{−kζ}` on the
strip `θ ≤ ℑζ ≤ θ + 2π`, and across the strip `v` jumps by `L e^{κX − e^X} u(X)`,
`X = ℜζ + ln|q|`, with `u(X) ∼ ∑ Bⱼ e^{−jX}`. Then
`Aₛ qˢ = L/(2πi) (∑_{j<J} Bⱼ Γ(s + κ − j) + O(Γ(s + κ − J)))`. -/
theorem late_coeff {v : ℂ → ℂ} {u : ℝ → ℂ} {b θ : ℝ} {q κ L : ℂ} {A B : ℕ → ℂ}
    (hq : q ≠ 0) (hθ : cexp (θ * I) = ‖q‖ / q) (hv : DifferentiableOn ℂ v {ζ | b < ζ.re})
    (hA : ∀ K : ℕ, ∃ C R : ℝ, ∀ ζ : ℂ, θ ≤ ζ.im → ζ.im ≤ θ + 2 * π → R ≤ ζ.re →
      ‖v ζ - ∑ k ∈ range K, A k * (cexp ζ)⁻¹ ^ k‖ ≤ C * Real.exp (-(K * ζ.re)))
    (hjump : ∀ x : ℝ, b < x → v (x + (θ + 2 * π : ℝ) * I) - v (x + θ * I) =
      L * (gexp κ (x + Real.log ‖q‖) * u (x + Real.log ‖q‖)))
    (hu : ContinuousOn u (Ioi (b + Real.log ‖q‖)))
    (hB : ∀ m : ℕ, ∃ C R : ℝ, ∀ X : ℝ, R ≤ X →
      ‖u X - ∑ j ∈ range m, B j * cexp (-(j * X))‖ ≤ C * Real.exp (-(m * X))) (J : ℕ) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
      ‖A s * q ^ s - L / (2 * π * I) * ∑ j ∈ range J, B j * Gamma (s + κ - j)‖ ≤
        C * ‖Gamma (s + κ - J)‖ := by
  set σ := Real.log ‖q‖ with hσ
  have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have heσ : Real.exp σ = ‖q‖ := Real.exp_log hqn
  set R₀ := b + 1
  set X₀ := R₀ + σ
  have hu' : ContinuousOn u (Ici X₀) := hu.mono fun X hX => by
    simp only [Set.mem_Ici, Set.mem_Ioi, X₀, R₀] at hX ⊢; linarith
  -- a bound for `u` on `[X₀, ∞)`
  obtain ⟨Cu, hCu⟩ : ∃ Cu : ℝ, ∀ X, X₀ ≤ X → ‖u X‖ ≤ Cu := by
    obtain ⟨C, R, hC⟩ := hB 0
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := X₀) (b := max R X₀)).exists_bound_of_continuousOn
      (hu'.mono Icc_subset_Ici_self)
    refine ⟨max C M, fun X hX => ?_⟩
    rcases le_or_gt (max R X₀) X with h | h
    · have := hC X (le_trans (le_max_left _ _) h)
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, CharP.cast_eq_zero, zero_mul, neg_zero,
        Real.exp_zero, mul_one] at this
      exact this.trans (le_max_left _ _)
    · exact (hM X ⟨hX, h.le⟩).trans (le_max_right _ _)
  -- a bound for `v` on the left side
  obtain ⟨Mv, hMv⟩ := (isCompact_uIcc (a := θ) (b := θ + 2 * π)).exists_bound_of_continuousOn
    (hv.continuousOn.comp (by fun_prop : Continuous fun y : ℝ => (R₀ : ℂ) + y * I).continuousOn
      fun y _ => by simp [R₀])
  set Mv' := max Mv 0
  obtain ⟨C₁, hC₁0, N₁, hC₁⟩ := exists_pow_le_Gamma (Real.exp_pos X₀).le (κ.re - J)
  obtain ⟨C₂, N₂, hC₂⟩ := ray_gamma_asymp κ X₀ hu' hB J
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (|κ.re| + J + 1)
  refine ⟨‖L / (2 * π * I)‖ * C₂ + Mv' * C₁ * √(Real.cosh (π * κ.im)), max (max N₁ N₂) N₃,
    fun s hs => ?_⟩
  have hs₁ : N₁ ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs
  have hs₂ : N₂ ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs
  have hs₃ : (N₃ : ℝ) ≤ s := by exact_mod_cast le_trans (le_max_right _ _) hs
  have hpre : 0 < (s : ℝ) + κ.re := by linarith [neg_abs_le κ.re]
  -- `e^{s(x + iθ)} = q^{−s} e^{s(x + σ)}`
  have hexp : ∀ x : ℝ, cexp (s * (x + θ * I)) = (q ^ s)⁻¹ * cexp (s * ((x + σ : ℝ) : ℂ)) := by
    intro x
    rw [Complex.exp_natCast_mul, Complex.exp_natCast_mul, Complex.exp_add, hθ, ofReal_add,
      Complex.exp_add, ← ofReal_exp σ, heσ, mul_div_assoc', div_pow, mul_pow]
    field_simp
  have hprod : ∀ x : ℝ, b < x → cexp (s * (x + θ * I)) *
      (v (x + (θ + 2 * π : ℝ) * I) - v (x + θ * I)) =
        (q ^ s)⁻¹ * L * (gexp (s + κ) (x + σ) * u (x + σ)) := by
    intro x hx
    rw [hjump x hx, hexp]
    simp only [gexp]
    rw [show ((s : ℂ) + κ) * ((x + σ : ℝ) : ℂ) - (Real.exp (x + σ) : ℂ) =
      s * ((x + σ : ℝ) : ℂ) + (κ * ((x + σ : ℝ) : ℂ) - (Real.exp (x + σ) : ℂ)) by ring,
      Complex.exp_add]
    ring
  have hgi : Integrable fun x : ℝ => Real.exp ((s + κ.re) * (x + σ) - Real.exp (x + σ)) :=
    (integrable_gexp_real hpre).comp_add_right σ
  have hbound : ∀ x ∈ Ioi R₀, ‖(q ^ s)⁻¹ * L * (gexp (s + κ) (x + σ) * u (x + σ))‖ ≤
      ‖(q ^ s)⁻¹ * L‖ * Cu * Real.exp ((s + κ.re) * (x + σ) - Real.exp (x + σ)) := by
    intro x hx
    have hxX : X₀ ≤ x + σ := by simp only [Set.mem_Ioi] at hx; simp only [X₀]; linarith
    rw [norm_mul _ (gexp _ _ * _), norm_mul (gexp _ _), norm_gexp, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [mul_comm]
    apply mul_le_mul (hCu _ hxX) (by simp) (by positivity) ((norm_nonneg _).trans (hCu _ hxX))
  have hcontx : ContinuousOn (fun x : ℝ => (q ^ s)⁻¹ * L * (gexp (s + κ) (x + σ) * u (x + σ)))
      (Ioi R₀) := by
    refine continuousOn_const.mul (((continuous_gexp _).comp (by fun_prop : Continuous fun x : ℝ => x + σ)).continuousOn.mul
      (hu'.comp (by fun_prop : Continuous fun x : ℝ => x + σ).continuousOn fun x hx => ?_))
    simp only [Set.mem_Ioi, Set.mem_Ici, X₀] at hx ⊢; linarith
  have hint0 : IntegrableOn (fun x : ℝ => (q ^ s)⁻¹ * L * (gexp (s + κ) (x + σ) * u (x + σ)))
      (Ioi R₀) :=
    Integrable.mono' (hgi.const_mul _).integrableOn (hcontx.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hbound))
  have heqOn : EqOn (fun x : ℝ => cexp (s * (x + θ * I)) *
      (v (x + (θ + 2 * π : ℝ) * I) - v (x + θ * I)))
      (fun x : ℝ => (q ^ s)⁻¹ * L * (gexp (s + κ) (x + σ) * u (x + σ))) (Ioi R₀) :=
    fun x hx => hprod x (by simp only [Set.mem_Ioi, R₀] at hx; linarith)
  have hint : IntegrableOn (fun x : ℝ => cexp (s * (x + θ * I)) *
      (v (x + (θ + 2 * π : ℝ) * I) - v (x + θ * I))) (Ioi R₀) :=
    hint0.congr_fun heqOn.symm measurableSet_Ioi
  have hrect := rect_coeff hv (by simp [R₀] : b < R₀) hA s hint
  rw [setIntegral_congr_fun measurableSet_Ioi heqOn, integral_const_mul,
    setIntegral_Ioi_add_const_shift (fun X => gexp (s + κ) X * u X) R₀ σ] at hrect
  set Is := ∫ X in Ioi X₀, gexp (s + κ) X * u X
  set Ls := I * ∫ y in θ..θ + 2 * π, cexp (s * (R₀ + y * I)) * v (R₀ + y * I)
  have hqs : q ^ s ≠ 0 := pow_ne_zero _ hq
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hAs : A s * q ^ s = L / (2 * π * I) * Is + q ^ s * Ls / (2 * π * I) := by
    have : A s = ((q ^ s)⁻¹ * L * Is + Ls) / (2 * π * I) := by
      rw [← hrect]; field_simp
    rw [this]; field_simp
  rw [hAs, show L / (2 * π * I) * Is + q ^ s * Ls / (2 * π * I) -
      L / (2 * π * I) * ∑ j ∈ range J, B j * Gamma (s + κ - j) =
      L / (2 * π * I) * (Is - ∑ j ∈ range J, B j * Gamma (s + κ - j)) +
        q ^ s * Ls / (2 * π * I) by ring]
  -- the left side
  have hLs : ‖Ls‖ ≤ Mv' * Real.exp (s * R₀) * (2 * π) := by
    simp only [Ls, norm_mul, norm_I, one_mul]
    have hb : ∀ y ∈ Set.uIoc θ (θ + 2 * π),
        ‖cexp (s * (R₀ + y * I)) * v (R₀ + y * I)‖ ≤ Mv' * Real.exp (s * R₀) := by
      intro y hy
      rw [norm_mul, Complex.norm_exp, mul_comm]
      have hre : ((s : ℂ) * (R₀ + y * I)).re = s * R₀ := by simp
      rw [hre]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      have hy' : y ∈ uIcc θ (θ + 2 * π) := uIoc_subset_uIcc hy
      exact (hMv y hy').trans (le_max_left _ _)
    calc _ ≤ Mv' * Real.exp (s * R₀) * |θ + 2 * π - θ| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hb
      _ = _ := by rw [show θ + 2 * π - θ = 2 * π by ring, abs_of_pos (by positivity)]
  have hqR : ‖q‖ ^ s * Real.exp (s * R₀) = Real.exp X₀ ^ s := by
    rw [← heσ, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_natCast_mul]
    congr 1; simp only [X₀]; ring
  have hpow : Real.exp X₀ ^ s ≤ C₁ * Real.Gamma ((s : ℝ) + κ.re - J) := by
    have := hC₁ s hs₁; rwa [← add_sub_assoc] at this
  have hG := Gamma_re_le_norm ((s : ℂ) + κ - J) (by simp; linarith [neg_abs_le κ.re])
  have hre' : ((s : ℂ) + κ - J).re = (s : ℝ) + κ.re - J := by simp
  have him' : ((s : ℂ) + κ - J).im = κ.im := by simp
  rw [hre', him'] at hG
  have h2n : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    rw [norm_mul, norm_I, mul_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  calc _ ≤ ‖L / (2 * π * I)‖ * ‖Is - ∑ j ∈ range J, B j * Gamma (s + κ - j)‖ +
        ‖q ^ s * Ls / (2 * π * I)‖ := by rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ ‖L / (2 * π * I)‖ * (C₂ * ‖Gamma (s + κ - J)‖) +
        Mv' * C₁ * √(Real.cosh (π * κ.im)) * ‖Gamma (s + κ - J)‖ := by
        gcongr
        · exact hC₂ s hs₂
        · rw [norm_div, norm_mul, norm_pow, h2n]
          calc ‖q‖ ^ s * ‖Ls‖ / (2 * π) ≤ ‖q‖ ^ s * (Mv' * Real.exp (s * R₀) * (2 * π)) /
                (2 * π) := by gcongr
            _ = Mv' * (‖q‖ ^ s * Real.exp (s * R₀)) := by field_simp
            _ ≤ Mv' * (C₁ * (√(Real.cosh (π * κ.im)) * ‖Gamma (s + κ - J)‖)) := by
                rw [hqR]; gcongr; exact hpow.trans (mul_le_mul_of_nonneg_left hG hC₁0)
            _ = _ := by ring
    _ = _ := by ring

/-! ### Application to the solutions of DLMF 2.7.14 -/

theorem HasExpansionOn.div_rkE {V : ℂ → ℂ} {lam mu c : ℂ} {A : ℕ → ℂ} {S : Set ℂ}
    (h : HasExpansionOn V lam mu c A S) (K : ℕ) :
    ∃ C R : ℝ, ∀ ζ ∈ S, R ≤ ζ.re →
      ‖V ζ / rkE lam mu c ζ - ∑ k ∈ range K, A k * (cexp ζ)⁻¹ ^ k‖ ≤
        C * Real.exp (-(K * ζ.re)) := by
  obtain ⟨C, R, hC⟩ := h K
  refine ⟨C, R, fun ζ hζ hr => ?_⟩
  have hE : rkE lam mu c ζ ≠ 0 := Complex.exp_ne_zero _
  have := hC ζ hζ hr
  rw [norm_cexp_rpow] at this
  rw [show V ζ / rkE lam mu c ζ - ∑ k ∈ range K, A k * (cexp ζ)⁻¹ ^ k =
      (V ζ - rkE lam mu c ζ * ∑ k ∈ range K, A k * (cexp ζ)⁻¹ ^ k) / rkE lam mu c ζ by
    field_simp, norm_div, div_le_iff₀ (norm_pos_iff.mpr hE)]
  calc _ ≤ _ := this
    _ = _ := by rw [neg_mul]; ring

theorem differentiable_rkE (lam mu c : ℂ) : Differentiable ℂ (rkE lam mu c) :=
  fun ζ => (hasDerivAt_rkE lam mu c ζ).differentiableAt

section LateCoeff

variable {a : ℝ} {l₁ l₂ μ₁ μ₂ C₁ C₂ c : ℂ} {ω : ℝ} {A₁ A₂ : ℕ → ℂ} {w₁ w₂ : ℂ → ℂ}

theorem cexp_c_eq (hne : l₁ ≠ l₂) (hω : ω = (l₂ - l₁).arg)
    (hc : c = Real.log ‖l₂ - l₁‖ + ω * I) : cexp c = l₂ - l₁ := by
  have hn : 0 < ‖l₂ - l₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  rw [hc, Complex.exp_add, ← ofReal_exp, Real.exp_log hn, hω, norm_mul_exp_arg_mul_I]

theorem re_c_eq (hc : c = Real.log ‖l₂ - l₁‖ + ω * I) : c.re = Real.log ‖l₂ - l₁‖ := by
  simp [hc]

theorem im_c_eq (hc : c = Real.log ‖l₂ - l₁‖ + ω * I) : c.im = ω := by
  simp [hc]

/-- DLMF 2.7.12 with 2.7.18: the late coefficients of `w₁` (Olde Daalhuis–Olver 1994,
Theorem 2.1, eq. (2.9)). -/
theorem late_coeff_one (hne : l₁ ≠ l₂) (hω : ω = (l₂ - l₁).arg)
    (hc : c = Real.log ‖l₂ - l₁‖ + ω * I)
    (hw₁ : DifferentiableOn ℂ w₁ (logHalf a)) (hw₂ : DifferentiableOn ℂ w₂ (logHalf a))
    (he₁ : HasExpansionOn w₁ l₁ μ₁ c A₁ (phSector ω (-π) π))
    (he₂ : HasExpansionOn w₂ l₂ μ₂ c A₂ (phSector ω 0 (2 * π)))
    (hc₁ : ∀ ζ ∈ logHalf a, w₁ ζ = cexp (2 * π * I * μ₁) * w₁ (ζ - 2 * π * I) + C₁ * w₂ ζ)
    (J : ℕ) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
      ‖A₁ s * (l₁ - l₂) ^ s - -I * cexp ((μ₂ - μ₁) * π * I) * C₁ / (2 * π) *
        ∑ j ∈ range J, A₂ j * (l₁ - l₂) ^ j * Gamma (s + (μ₂ - μ₁) - j)‖ ≤
        C * ‖Gamma (s + (μ₂ - μ₁) - J)‖ := by
  have hd : l₂ - l₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hq : l₁ - l₂ ≠ 0 := sub_ne_zero.mpr hne
  have hnq : ‖l₁ - l₂‖ = ‖l₂ - l₁‖ := norm_sub_rev _ _
  set σ := Real.log ‖l₂ - l₁‖ with hσ
  have hce := cexp_c_eq hne hω hc
  have hcz : ∀ X : ℝ, cexp ((X : ℂ) - c + π * I) = -(Real.exp X : ℂ) / (l₂ - l₁) := by
    intro X
    rw [Complex.exp_add, Complex.exp_sub, hce, Complex.exp_pi_mul_I, ofReal_exp]
    field_simp
  have hre : ∀ X : ℝ, ((X : ℂ) - c + π * I).re = X - σ := by
    intro X; simp [re_c_eq hc, σ]
  set u : ℝ → ℂ := fun X => w₂ ((X : ℂ) - c + π * I) / rkE l₂ μ₂ c ((X : ℂ) - c + π * I)
  have key := late_coeff (v := fun ζ => w₁ ζ / rkE l₁ μ₁ c ζ) (u := u) (b := Real.log a)
    (θ := -ω - π) (q := l₁ - l₂) (κ := μ₂ - μ₁) (L := C₁ * cexp ((μ₂ - μ₁) * π * I))
    (A := A₁) (B := fun j => A₂ j * (l₁ - l₂) ^ j) hq ?hθ ?hv ?hA ?hjump ?hu ?hB J
  case hθ =>
    rw [eq_div_iff hq, hnq]
    have h1 : l₁ - l₂ = -(‖l₂ - l₁‖ * cexp (ω * I)) := by
      rw [hω, norm_mul_exp_arg_mul_I]; ring
    rw [h1, mul_neg, mul_left_comm, ← Complex.exp_add,
      show ((-ω - π : ℝ) : ℂ) * I + ω * I = -(π * I) by push_cast; ring, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    simp
  case hv =>
    exact hw₁.div (differentiable_rkE _ _ _).differentiableOn fun ζ _ => Complex.exp_ne_zero _
  case hA =>
    intro K
    obtain ⟨C, R, hC⟩ := he₁.div_rkE K
    exact ⟨C, R, fun ζ h1 h2 hr => hC ζ ⟨by linarith, by linarith⟩ hr⟩
  case hjump =>
    intro x hx
    set ζt : ℂ := ((x + σ : ℝ) : ℂ) - c + π * I
    have htop : (x : ℂ) + ((-ω - π + 2 * π : ℝ) : ℂ) * I = ζt := by
      simp only [ζt, hc]; push_cast; ring
    have hbot : (x : ℂ) + ((-ω - π : ℝ) : ℂ) * I = ζt - 2 * π * I := by
      simp only [ζt, hc]; push_cast; ring
    have hmem : ζt ∈ logHalf a := by
      show Real.log a < ζt.re; rw [hre]; linarith
    have hE : rkE l₁ μ₁ c (ζt - 2 * π * I) = rkE l₁ μ₁ c ζt * (cexp (2 * π * I * μ₁))⁻¹ := by
      simp only [rkE]
      rw [Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, ← Complex.exp_neg,
        ← Complex.exp_add]
      congr 1; ring
    have hE21 : rkE l₂ μ₂ c ζt =
        rkE l₁ μ₁ c ζt * (gexp (μ₂ - μ₁) (x + σ) * cexp ((μ₂ - μ₁) * π * I)) := by
      simp only [rkE, gexp]
      rw [hcz, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [ζt]
      field_simp
      ring
    have h1 : rkE l₁ μ₁ c ζt ≠ 0 := Complex.exp_ne_zero _
    have h2 : cexp (2 * π * I * μ₁) ≠ 0 := Complex.exp_ne_zero _
    have h3 : gexp (μ₂ - μ₁) (x + σ) ≠ 0 := Complex.exp_ne_zero _
    have h4 : cexp ((μ₂ - μ₁) * π * I) ≠ 0 := Complex.exp_ne_zero _
    rw [hnq]
    simp only [u]
    rw [htop, hbot, hE, hE21, hc₁ ζt hmem]
    field_simp
    ring
  case hu =>
    refine ContinuousOn.div ?_ ((differentiable_rkE _ _ _).continuous.comp
      (by fun_prop)).continuousOn fun X _ => Complex.exp_ne_zero _
    refine hw₂.continuousOn.comp (by fun_prop) fun X hX => ?_
    show Real.log a < ((X : ℂ) - c + π * I).re
    rw [hre]; simp only [Set.mem_Ioi, hnq] at hX; linarith
  case hB =>
    intro m
    obtain ⟨C, R, hC⟩ := he₂.div_rkE m
    refine ⟨C * Real.exp (m * σ), R + σ, fun X hX => ?_⟩
    have hS : ((X : ℂ) - c + π * I) ∈ phSector ω 0 (2 * π) := by
      simp only [phSector, Set.mem_ofPred_eq, sub_im, add_im, ofReal_im, im_c_eq hc, mul_im,
        ofReal_re, I_im, I_re, mul_zero, mul_one, zero_sub]
      constructor <;> linarith [Real.pi_pos]
    have h := hC _ hS (by rw [hre]; linarith)
    have hinv : (cexp ((X : ℂ) - c + π * I))⁻¹ = (l₁ - l₂) * cexp (-(X : ℂ)) := by
      rw [hcz, Complex.exp_neg, ofReal_exp]
      have : (Real.exp X : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos X).ne'
      field_simp
      ring
    have hsum : ∑ k ∈ range m, A₂ k * (cexp ((X : ℂ) - c + π * I))⁻¹ ^ k =
        ∑ j ∈ range m, A₂ j * (l₁ - l₂) ^ j * cexp (-(j * X)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hinv, mul_pow, ← Complex.exp_natCast_mul]
      ring_nf
    rw [hsum, hre] at h
    simp only [u]
    calc _ ≤ C * Real.exp (-(m * (X - σ))) := h
      _ = C * Real.exp (m * σ) * Real.exp (-(m * X)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  obtain ⟨C, N, hCN⟩ := key
  refine ⟨C, N, fun s hs => ?_⟩
  have hΛ : C₁ * cexp ((μ₂ - μ₁) * π * I) / (2 * π * I) =
      -I * cexp ((μ₂ - μ₁) * π * I) * C₁ / (2 * π) := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring_nf
    rw [I_sq]; ring
  have := hCN s hs
  rw [hΛ] at this
  convert this using 4

/-- DLMF 2.7.13 with 2.7.18: the late coefficients of `w₂` (Olde Daalhuis–Olver 1994,
Theorem 2.1, eq. (2.10)). -/
theorem late_coeff_two (hne : l₁ ≠ l₂) (hω : ω = (l₂ - l₁).arg)
    (hc : c = Real.log ‖l₂ - l₁‖ + ω * I)
    (hw₁ : DifferentiableOn ℂ w₁ (logHalf a)) (hw₂ : DifferentiableOn ℂ w₂ (logHalf a))
    (he₁ : HasExpansionOn w₁ l₁ μ₁ c A₁ (phSector ω (-π) π))
    (he₂ : HasExpansionOn w₂ l₂ μ₂ c A₂ (phSector ω 0 (2 * π)))
    (hc₂ : ∀ ζ ∈ logHalf a, w₂ ζ = cexp (-2 * π * I * μ₂) * w₂ (ζ + 2 * π * I) + C₂ * w₁ ζ)
    (J : ℕ) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
      ‖A₂ s * (l₂ - l₁) ^ s - I * C₂ / (2 * π) *
        ∑ j ∈ range J, A₁ j * (l₂ - l₁) ^ j * Gamma (s + (μ₁ - μ₂) - j)‖ ≤
        C * ‖Gamma (s + (μ₁ - μ₂) - J)‖ := by
  have hd : l₂ - l₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  set σ := Real.log ‖l₂ - l₁‖ with hσ
  have hce := cexp_c_eq hne hω hc
  have hcz : ∀ X : ℝ, cexp ((X : ℂ) - c) = (Real.exp X : ℂ) / (l₂ - l₁) := by
    intro X
    rw [Complex.exp_sub, hce, ofReal_exp]
  have hre : ∀ X : ℝ, ((X : ℂ) - c).re = X - σ := by
    intro X; simp [re_c_eq hc, σ]
  set u : ℝ → ℂ := fun X => w₁ ((X : ℂ) - c) / rkE l₁ μ₁ c ((X : ℂ) - c)
  have key := late_coeff (v := fun ζ => w₂ ζ / rkE l₂ μ₂ c ζ) (u := u) (b := Real.log a)
    (θ := -ω) (q := l₂ - l₁) (κ := μ₁ - μ₂) (L := -C₂)
    (A := A₂) (B := fun j => A₁ j * (l₂ - l₁) ^ j) hd ?hθ ?hv ?hA ?hjump ?hu ?hB J
  case hθ =>
    rw [eq_div_iff hd]
    have h1 : l₂ - l₁ = ‖l₂ - l₁‖ * cexp (ω * I) := by rw [hω, norm_mul_exp_arg_mul_I]
    rw [h1, mul_left_comm, ← Complex.exp_add,
      show ((-ω : ℝ) : ℂ) * I + ω * I = 0 by push_cast; ring, Complex.exp_zero, mul_one,
      ← h1]
  case hv =>
    exact hw₂.div (differentiable_rkE _ _ _).differentiableOn fun ζ _ => Complex.exp_ne_zero _
  case hA =>
    intro K
    obtain ⟨C, R, hC⟩ := he₂.div_rkE K
    exact ⟨C, R, fun ζ h1 h2 hr => hC ζ ⟨by linarith, by linarith⟩ hr⟩
  case hjump =>
    intro x hx
    set ζb : ℂ := ((x + σ : ℝ) : ℂ) - c
    have htop : (x : ℂ) + ((-ω + 2 * π : ℝ) : ℂ) * I = ζb + 2 * π * I := by
      simp only [ζb, hc]; push_cast; ring
    have hbot : (x : ℂ) + ((-ω : ℝ) : ℂ) * I = ζb := by
      simp only [ζb, hc]; push_cast; ring
    have hmem : ζb ∈ logHalf a := by
      show Real.log a < ζb.re; rw [hre]; linarith
    have hE : rkE l₂ μ₂ c (ζb + 2 * π * I) = rkE l₂ μ₂ c ζb * cexp (2 * π * I * μ₂) := by
      simp only [rkE]
      rw [Complex.exp_add ζb, Complex.exp_two_pi_mul_I, mul_one, ← Complex.exp_add]
      congr 1; ring
    have hE12 : rkE l₁ μ₁ c ζb = rkE l₂ μ₂ c ζb * gexp (μ₁ - μ₂) (x + σ) := by
      simp only [rkE, gexp]
      rw [hcz, ← Complex.exp_add]
      congr 1
      simp only [ζb]
      field_simp
      ring
    have h1 : rkE l₂ μ₂ c ζb ≠ 0 := Complex.exp_ne_zero _
    have h2 : cexp (2 * π * I * μ₂) ≠ 0 := Complex.exp_ne_zero _
    have h3 : gexp (μ₁ - μ₂) (x + σ) ≠ 0 := Complex.exp_ne_zero _
    have hm : cexp (-2 * π * I * μ₂) = (cexp (2 * π * I * μ₂))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; ring
    have hconn := hc₂ ζb hmem
    rw [hm] at hconn
    simp only [u]
    rw [htop, hbot, hE, hE12]
    field_simp
    rw [hconn]
    field_simp
    ring
  case hu =>
    refine ContinuousOn.div ?_ ((differentiable_rkE _ _ _).continuous.comp
      (by fun_prop)).continuousOn fun X _ => Complex.exp_ne_zero _
    refine hw₁.continuousOn.comp (by fun_prop) fun X hX => ?_
    show Real.log a < ((X : ℂ) - c).re
    rw [hre]; simp only [Set.mem_Ioi] at hX; linarith
  case hB =>
    intro m
    obtain ⟨C, R, hC⟩ := he₁.div_rkE m
    refine ⟨C * Real.exp (m * σ), R + σ, fun X hX => ?_⟩
    have hS : ((X : ℂ) - c) ∈ phSector ω (-π) π := by
      simp only [phSector, Set.mem_ofPred_eq, sub_im, ofReal_im, im_c_eq hc, zero_sub]
      constructor <;> linarith [Real.pi_pos]
    have h := hC _ hS (by rw [hre]; linarith)
    have hinv : (cexp ((X : ℂ) - c))⁻¹ = (l₂ - l₁) * cexp (-(X : ℂ)) := by
      rw [hcz, Complex.exp_neg, ofReal_exp]
      have : (Real.exp X : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos X).ne'
      field_simp
    have hsum : ∑ k ∈ range m, A₁ k * (cexp ((X : ℂ) - c))⁻¹ ^ k =
        ∑ j ∈ range m, A₁ j * (l₂ - l₁) ^ j * cexp (-(j * X)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hinv, mul_pow, ← Complex.exp_natCast_mul]
      ring_nf
    rw [hsum, hre] at h
    simp only [u]
    calc _ ≤ C * Real.exp (-(m * (X - σ))) := h
      _ = C * Real.exp (m * σ) * Real.exp (-(m * X)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  obtain ⟨C, N, hCN⟩ := key
  refine ⟨C, N, fun s hs => ?_⟩
  have hΛ : -C₂ / (2 * π * I) = I * C₂ / (2 * π) := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring_nf
    rw [I_sq]; ring
  have := hCN s hs
  rw [hΛ] at this
  convert this using 4

end LateCoeff

section DLMF

variable {f g : ℂ → ℂ} {a : ℝ} {fc gc : ℕ → ℂ} (D : RankOneData f g a fc gc) {l₁ l₂ : ℂ}
  (hroots : ∀ x, rankOneChar fc gc x = (x - l₁) * (x - l₂)) (hne : l₁ ≠ l₂)
include D hroots hne

/-- **DLMF 2.7.12–2.7.13 with 2.7.18** (Olde Daalhuis and Olver 1994, Theorem 2.1). For the
solutions `w₁`, `w₂` of 2.7.14–2.7.16 (`RankOneData.dlmf_2_7_14_17`) with Stokes multipliers
`C₁`, `C₂` (2.7.17), and every `J`, as `s → ∞`
* (2.7.12) `a_{s,1}(λ₁ − λ₂)^s = Λ₁ ∑_{j<J} a_{j,2}(λ₁ − λ₂)^j Γ(s + μ₂ − μ₁ − j)
  + O(Γ(s + μ₂ − μ₁ − J))`,
* (2.7.13) `a_{s,2}(λ₂ − λ₁)^s = Λ₂ ∑_{j<J} a_{j,1}(λ₂ − λ₁)^j Γ(s + μ₁ − μ₂ − j)
  + O(Γ(s + μ₁ − μ₂ − J))`,
* (2.7.18) `Λ₁ = −i e^{(μ₂−μ₁)πi} C₁/(2π)`, `Λ₂ = i C₂/(2π)`.

The `O`-terms stand outside `Λⱼ`: when `Cⱼ = 0` the series 2.7.8 converges and the bound is
`O(ρ^s)`, absorbed in `O(Γ(⋯))`. -/
theorem RankOneData.dlmf_2_7_12_13_18 :
    ∃ w₁ w₂ : ℂ → ℂ, IsODESolution (logHalf a) (logF f) (logG g) w₁ ∧
      IsODESolution (logHalf a) (logF f) (logG g) w₂ ∧
      (∀ δ : ℝ, 0 < δ → HasExpansionOn w₁ l₁ (rankOneMu fc gc l₁)
        (Real.log ‖l₂ - l₁‖ + (l₂ - l₁).arg * I) (rankOneCoeff fc gc l₁ (rankOneMu fc gc l₁))
        (phSector (l₂ - l₁).arg (-(3 * π / 2) + δ) (3 * π / 2 - δ))) ∧
      (∀ δ : ℝ, 0 < δ → HasExpansionOn w₂ l₂ (rankOneMu fc gc l₂)
        (Real.log ‖l₂ - l₁‖ + (l₂ - l₁).arg * I) (rankOneCoeff fc gc l₂ (rankOneMu fc gc l₂))
        (phSector (l₂ - l₁).arg (-(π / 2) + δ) (5 * π / 2 - δ))) ∧
      ∃ C₁ C₂ : ℂ, (∀ ζ ∈ logHalf a,
        w₁ ζ = cexp (2 * π * I * rankOneMu fc gc l₁) * w₁ (ζ - 2 * π * I) + C₁ * w₂ ζ ∧
        w₂ ζ = cexp (-2 * π * I * rankOneMu fc gc l₂) * w₂ (ζ + 2 * π * I) + C₂ * w₁ ζ) ∧
      (∀ J : ℕ, ∃ C : ℝ, ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
        ‖rankOneCoeff fc gc l₁ (rankOneMu fc gc l₁) s * (l₁ - l₂) ^ s -
          -I * cexp ((rankOneMu fc gc l₂ - rankOneMu fc gc l₁) * π * I) * C₁ / (2 * π) *
            ∑ j ∈ range J, rankOneCoeff fc gc l₂ (rankOneMu fc gc l₂) j * (l₁ - l₂) ^ j *
              Gamma (s + (rankOneMu fc gc l₂ - rankOneMu fc gc l₁) - j)‖ ≤
          C * ‖Gamma (s + (rankOneMu fc gc l₂ - rankOneMu fc gc l₁) - J)‖) ∧
      (∀ J : ℕ, ∃ C : ℝ, ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
        ‖rankOneCoeff fc gc l₂ (rankOneMu fc gc l₂) s * (l₂ - l₁) ^ s -
          I * C₂ / (2 * π) *
            ∑ j ∈ range J, rankOneCoeff fc gc l₁ (rankOneMu fc gc l₁) j * (l₂ - l₁) ^ j *
              Gamma (s + (rankOneMu fc gc l₁ - rankOneMu fc gc l₂) - j)‖ ≤
          C * ‖Gamma (s + (rankOneMu fc gc l₁ - rankOneMu fc gc l₂) - J)‖) := by
  obtain ⟨w₁, w₂, hw₁, hw₂, he₁, he₂, -, -, -, C₁, C₂, hconn⟩ := D.dlmf_2_7_14_17 hroots hne
  have hδ : (0 : ℝ) < π / 2 := by positivity
  have he₁' := (he₁ _ hδ).mono (phSector_mono (by linarith) (by linarith) :
    phSector (l₂ - l₁).arg (-π) π ⊆ _)
  have he₂' := (he₂ _ hδ).mono (phSector_mono (by linarith) (by linarith) :
    phSector (l₂ - l₁).arg 0 (2 * π) ⊆ _)
  refine ⟨w₁, w₂, hw₁, hw₂, he₁, he₂, C₁, C₂, hconn, fun J => ?_, fun J => ?_⟩
  · exact late_coeff_one hne rfl rfl hw₁.1 hw₂.1 he₁' he₂' (fun ζ hζ => (hconn ζ hζ).1) J
  · exact late_coeff_two hne rfl rfl hw₁.1 hw₂.1 he₁' he₂' (fun ζ hζ => (hconn ζ hζ).2) J

end DLMF

end Azurite.DLMF
