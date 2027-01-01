/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section15

@[expose] public section

/-!
# DLMF §10.15: half-integer orders (10.15.6–10.15.9)

DLMF: differentiate Bessel's equation in `ν` at `ν = ±½` and solve by variation of parameters.
Here: `h = √(πx/2) ∂J_ν/∂ν|_{ν=±½}` and `T = Ci(2x) sin x − Si(2x) cos x` (resp.
`Ci(2x) cos x + Si(2x) sin x`) both solve `y″ + y = ±(sin x or cos x)/x²` on `(0, ∞)`; their
difference `g` satisfies `g″ + g = 0`, so `g = A cos x + B sin x` (`eq_zero_of_harmonic`), and `g`
extends analytically through `0` (the logarithms cancel; `ψ(3/2) = 2 − γ − 2 ln 2`,
`ψ(½) = −γ − 2 ln 2`) with `g(0) = g′(0) = 0`. 10.15.8, 10.15.9 then follow from 10.15.2.
Uses `J_{1/2}(x) = √(2/(πx)) sin x`, `J_{−1/2}(x) = √(2/(πx)) cos x` (from the series).
-/

open Complex Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

/-! ### `J_{±1/2}` -/

theorem Gamma_nat_add_three_halves_mul_factorial (k : ℕ) :
    Gamma ((k : ℂ) + 3 / 2) * k ! = ((2 * k + 1) ! : ℂ) / (2 * 4 ^ k) * ((√π : ℝ) : ℂ) := by
  have h := Gamma_nat_add_half_mul_factorial k
  rw [show (k : ℂ) + 3 / 2 = ((k : ℂ) + 1 / 2) + 1 by ring,
    Complex.Gamma_add_one _ (by
      intro h0; have := congrArg re h0; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]),
    mul_assoc, h, Nat.factorial_succ]
  push_cast
  field_simp

theorem hasSum_besselE_half (z : ℂ) :
    HasSum (fun k : ℕ => z * (besselC (1 / 2) k * (1 / 4 * z ^ 2) ^ k))
      (2 / ((√π : ℝ) : ℂ) * Complex.sin z) := by
  have hs := (Complex.hasSum_sin z).mul_left (2 / ((√π : ℝ) : ℂ))
  refine hs.congr_fun fun k => ?_
  have hsp : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hG := Gamma_nat_add_three_halves_mul_factorial k
  have hGne : Gamma ((k : ℂ) + 3 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)
  have hk : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [besselC, show (1 / 2 : ℂ) + k + 1 = (k : ℂ) + 3 / 2 by ring]
  have hk2 : ((2 * k + 1) ! : ℂ) ≠ 0 := by exact_mod_cast (2 * k + 1).factorial_ne_zero
  rw [show (k ! : ℂ) * Gamma ((k : ℂ) + 3 / 2) = ((2 * k + 1) ! : ℂ) / (2 * 4 ^ k) * ((√π : ℝ) : ℂ) by
    rw [mul_comm]; exact hG]
  rw [show (1 / 4 * z ^ 2) ^ k = z ^ (2 * k) / 4 ^ k by rw [mul_pow, pow_mul, one_div, inv_pow]; field_simp,
    pow_succ]
  field_simp

theorem hasSum_besselE_neg_half (z : ℂ) :
    HasSum (fun k : ℕ => besselC (-1 / 2) k * (1 / 4 * z ^ 2) ^ k)
      (1 / ((√π : ℝ) : ℂ) * Complex.cos z) := by
  have hs := (Complex.hasSum_cos z).mul_left (1 / ((√π : ℝ) : ℂ))
  refine hs.congr_fun fun k => ?_
  have hsp : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hG := Gamma_nat_add_half_mul_factorial k
  have hk2 : ((2 * k) ! : ℂ) ≠ 0 := by exact_mod_cast (2 * k).factorial_ne_zero
  rw [besselC, show (-1 / 2 : ℂ) + k + 1 = (k : ℂ) + 1 / 2 by ring,
    show (k ! : ℂ) * Gamma ((k : ℂ) + 1 / 2) = ((2 * k) ! : ℂ) / 4 ^ k * ((√π : ℝ) : ℂ) by
      rw [mul_comm]; exact hG]
  rw [show (1 / 4 * z ^ 2) ^ k = z ^ (2 * k) / 4 ^ k by rw [mul_pow, pow_mul, one_div, inv_pow]; field_simp]
  field_simp

theorem sqrt_half_mul_eq {x : ℝ} (hx : 0 < x) :
    √(x / 2) * (2 / (√π * x)) = √(2 / (π * x)) := by
  have hπ := Real.pi_pos
  rw [show 2 / (π * x) = (x / 2) * (2 / (√π * x)) ^ 2 by
    rw [div_pow, mul_pow, Real.sq_sqrt hπ.le]; field_simp,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- `J_{1/2}(x) = √(2/(πx)) sin x`, `x > 0`. -/
theorem besselJ_half {x : ℝ} (hx : 0 < x) :
    besselJ (1 / 2) (x : ℂ) = ((√(2 / (π * x)) : ℝ) : ℂ) * Complex.sin x := by
  have hE := (hasSum_besselE_half (x : ℂ)).tsum_eq
  rw [tsum_mul_left] at hE
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hE' : besselE (1 / 2) (x : ℂ) = 2 / ((√π : ℝ) : ℂ) * Complex.sin x / x := by
    rw [eq_div_iff hx0, mul_comm]; exact hE
  rw [besselJ_eq_mul_besselE, hE', show (1 / 2 : ℂ) * x = ((x / 2 : ℝ) : ℂ) by push_cast; ring,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, ← sqrt_half_mul_eq hx]
  push_cast
  field_simp

/-- `J_{−1/2}(x) = √(2/(πx)) cos x`, `x > 0`. -/
theorem besselJ_neg_half {x : ℝ} (hx : 0 < x) :
    besselJ (-1 / 2) (x : ℂ) = ((√(2 / (π * x)) : ℝ) : ℂ) * Complex.cos x := by
  have hE := (hasSum_besselE_neg_half (x : ℂ)).tsum_eq
  have hE' : besselE (-1 / 2) (x : ℂ) = 1 / ((√π : ℝ) : ℂ) * Complex.cos x := hE
  rw [besselJ_eq_mul_besselE, hE', show (1 / 2 : ℂ) * x = ((x / 2 : ℝ) : ℂ) by push_cast; ring,
    show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow (by positivity)]
  have hπ := Real.pi_pos
  have e : (x / 2) ^ (-1 / 2 : ℝ) * (1 / √π) = √(2 / (π * x)) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_div' _ (by positivity), Real.sqrt_div' _ (by positivity), Real.sqrt_mul hπ.le]
    field_simp
  rw [← e]
  push_cast
  ring


/-! ### `g″ + g = 0` on `(0, ∞)` with `g(0⁺) = g′(0⁺) = 0` -/

theorem const_of_hasDerivAt_zero_Ioi {A : ℝ → ℂ} (hA : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt A 0 x)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : A x = A y := by
  have := (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : ℂ)) (C := 0) (fun t ht => (hA t ht).hasDerivWithinAt)
    (fun _ _ => by simp) hy hx
  simp at this
  exact sub_eq_zero.1 this

theorem eq_zero_of_harmonic {g g1 G : ℝ → ℂ}
    (hg : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g (g1 x) x)
    (hg1 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g1 (-g x) x)
    (hG : ∀ x ∈ Ioi (0 : ℝ), g x = G x) (hG0 : G 0 = 0) (hGd : HasDerivAt G 0 0)
    {x : ℝ} (hx : 0 < x) : g x = 0 := by
  set A := fun t : ℝ => g t * Complex.cos t - g1 t * Complex.sin t
  set B := fun t : ℝ => g t * Complex.sin t + g1 t * Complex.cos t
  have hc : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.cos t) (-Complex.sin t) t := fun t => by
    simpa using (Complex.hasDerivAt_cos (t : ℂ)).comp_ofReal
  have hs : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.sin t) (Complex.cos t) t := fun t => by
    simpa using (Complex.hasDerivAt_sin (t : ℂ)).comp_ofReal
  have hA : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt A 0 t := fun t ht =>
    (((hg t ht).mul (hc t)).sub ((hg1 t ht).mul (hs t))).congr_deriv (by ring)
  have hB : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt B 0 t := fun t ht =>
    (((hg t ht).mul (hs t)).add ((hg1 t ht).mul (hc t))).congr_deriv (by ring)
  have hrep : ∀ t ∈ Ioi (0 : ℝ), G t = A 1 * Complex.cos t + B 1 * Complex.sin t := by
    intro t ht
    rw [← hG t ht, const_of_hasDerivAt_zero_Ioi hA one_pos ht,
      const_of_hasDerivAt_zero_Ioi hB one_pos ht]
    simp only [A, B]
    have := Complex.sin_sq_add_cos_sq (t : ℂ)
    linear_combination (-g t) * this
  -- `A₁ = 0`
  have hlimG : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    rw [← hG0]; exact hGd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlimR : Tendsto (fun t : ℝ => A 1 * Complex.cos t + B 1 * Complex.sin t) (𝓝[>] 0)
      (𝓝 (A 1 * 1 + B 1 * 0)) := by
    have hcc : Continuous fun t : ℝ => A 1 * Complex.cos t + B 1 * Complex.sin t := by fun_prop
    simpa using (hcc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hA1 : A 1 = 0 := by
    have := tendsto_nhds_unique hlimG (hlimR.congr' (eventually_nhdsWithin_of_forall fun t ht =>
      (hrep t ht).symm))
    simpa using this.symm
  -- `B₁ = 0` from the slope at `0`
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hGd).mono_left
    (nhdsWithin_mono _ (fun t (ht : t ∈ Ioi (0 : ℝ)) => ne_of_gt ht))
  have hsinc : Tendsto (fun t : ℝ => B 1 * (Complex.sin t / t)) (𝓝[>] 0) (𝓝 (B 1 * 1)) := by
    have h := (Real.tendsto_sin_div_nhdsNE_zero.mono_left
      (nhdsWithin_mono _ (fun t (ht : t ∈ Ioi (0 : ℝ)) => ne_of_gt ht)))
    have h' := (continuous_ofReal.tendsto _).comp h
    refine (h'.const_mul (B 1)).congr' (eventually_nhdsWithin_of_forall fun t _ => ?_)
    simp [ofReal_sin]
  have hB1 : B 1 = 0 := by
    have := tendsto_nhds_unique hslope (hsinc.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_))
    · simpa using this.symm
    · rw [slope_def_module, hrep t ht, hA1, hG0, Complex.real_smul]
      have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
      simp only [zero_mul, zero_add, sub_zero]
      push_cast
      field_simp
  rw [hG x hx, hrep x hx, hA1, hB1]
  simp


/-! ### `h = √(πx/2) ∂J_ν/∂ν` for `ν = ±½` -/

theorem ofReal_mem_slitPlane {x : ℝ} (hx : 0 < x) : (x : ℂ) ∈ slitPlane := by
  rw [mem_slitPlane_iff]; left; simpa using hx

/-- `h(x) = √(π/2) √x W(x)`. -/
noncomputable def ordH (ν : ℂ) (x : ℝ) : ℂ := ((√(π / 2) : ℝ) : ℂ) * (((√x : ℝ) : ℂ) * besselJD ν x)

/-- `h′(x)`. -/
noncomputable def ordH1 (ν : ℂ) (x : ℝ) : ℂ :=
  ((√(π / 2) : ℝ) : ℂ) * ((((2 * √x)⁻¹ : ℝ) : ℂ) * besselJD ν x + ((√x : ℝ) : ℂ) * besselJDz1 ν x)

theorem hasDerivAt_ordH (ν : ℂ) {x : ℝ} (hx : 0 < x) : HasDerivAt (ordH ν) (ordH1 ν x) x := by
  have hs := (Real.hasDerivAt_sqrt hx.ne').ofReal_comp
  have hW := (hasDerivAt_besselJD ν (ofReal_mem_slitPlane hx)).comp_ofReal
  have h := ((hs.mul hW).const_mul ((√(π / 2) : ℝ) : ℂ))
  refine h.congr_deriv ?_
  unfold ordH1; push_cast; ring

/-- `h″ = −h + √(π/2) x^{−3/2} · 2ν J_ν` when `ν² = ¼`. -/
theorem hasDerivAt_ordH1 {ν : ℂ} (hν : ν ^ 2 = 1 / 4) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (ordH1 ν) (-ordH ν x + ((√(π / 2) : ℝ) : ℂ) * ((1 / (x * √x) : ℝ) : ℂ) *
      (2 * ν * besselJ ν x)) x := by
  have hsx : 0 < √x := Real.sqrt_pos.2 hx
  have hs := (Real.hasDerivAt_sqrt hx.ne')
  have hinv : HasDerivAt (fun x : ℝ => (2 * √x)⁻¹) (-(2 * (1 / (2 * √x))) / (2 * √x) ^ 2) x :=
    (hs.const_mul 2).inv (by positivity)
  have hW := (hasDerivAt_besselJD ν (ofReal_mem_slitPlane hx)).comp_ofReal
  have hW1 := (hasDerivAt_besselJDz1 ν (ofReal_mem_slitPlane hx)).comp_ofReal
  have h := (((hinv.ofReal_comp.mul hW).add (hs.ofReal_comp.mul hW1)).const_mul ((√(π / 2) : ℝ) : ℂ))
  refine h.congr_deriv ?_
  have hode := besselJDz_ode ν (ofReal_mem_slitPlane hx)
  have hJD : besselJD ν x = besselJDz ν x := besselJD_eq ν (ofReal_ne_zero.2 hx.ne')
  unfold ordH
  rw [hJD]
  have hsq : (√x) ^ 2 = x := Real.sq_sqrt hx.le
  have hxx : (x : ℂ) = ((√x : ℝ) : ℂ) ^ 2 := by rw [← ofReal_pow, hsq]
  rw [hxx] at hode
  push_cast
  rw [hxx]
  have hs0 : ((√x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hsx.ne'
  generalize ((√x : ℝ) : ℂ) = s at hode hs0 ⊢
  generalize besselJDz ν (s ^ 2) = W at hode ⊢
  generalize besselJDz1 ν (s ^ 2) = W1 at hode ⊢
  generalize besselJDz2 ν (s ^ 2) = W2 at hode ⊢
  rw [← hode]
  linear_combination (norm := (field_simp; ring)) (((√(π / 2) : ℝ) : ℂ) * W / s ^ 3) * hν


/-! ### The comparison functions `T` -/

theorem hasDerivAt_Ci_two {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => Ci (2 * (x : ℂ))) (Complex.cos (2 * x) / x) x := by
  have hw : 2 * (x : ℂ) ∈ slitPlane := by
    rw [show 2 * (x : ℂ) = ((2 * x : ℝ) : ℂ) by push_cast; ring]; exact ofReal_mem_slitPlane (by positivity)
  have h := ((hasDerivAt_Ci hw).comp (x : ℂ) ((hasDerivAt_id (x : ℂ)).const_mul 2)).comp_ofReal
  refine h.congr_deriv ?_
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  simp only [mul_one]
  field_simp

theorem hasDerivAt_Si_two (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => Si (2 * (x : ℂ))) (Complex.sin (2 * x) / x) x := by
  have h := ((hasDerivAt_SiF (2 * (x : ℂ))).comp (x : ℂ) ((hasDerivAt_id (x : ℂ)).const_mul 2)).comp_ofReal
  rw [show (fun x : ℝ => Si (2 * (x : ℂ))) = fun x : ℝ => SiF (2 * (x : ℂ)) from funext fun x => Si_eq _]
  refine h.congr_deriv ?_
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  rw [sincC_of_ne (mul_ne_zero two_ne_zero hx0)]
  simp only [mul_one]
  field_simp

theorem hasDerivAt_cos_ofReal (x : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.cos x) (-Complex.sin x) x := by
  simpa using (Complex.hasDerivAt_cos (x : ℂ)).comp_ofReal

theorem hasDerivAt_sin_ofReal (x : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.sin x) (Complex.cos x) x := by
  simpa using (Complex.hasDerivAt_sin (x : ℂ)).comp_ofReal

/-- `T(x) = Ci(2x) sin x − Si(2x) cos x`. -/
noncomputable def ordT (x : ℝ) : ℂ := Ci (2 * (x : ℂ)) * Complex.sin x - Si (2 * (x : ℂ)) * Complex.cos x

noncomputable def ordT1 (x : ℝ) : ℂ :=
  Ci (2 * (x : ℂ)) * Complex.cos x + Si (2 * (x : ℂ)) * Complex.sin x - Complex.sin x / x

theorem hasDerivAt_ordT {x : ℝ} (hx : 0 < x) : HasDerivAt ordT (ordT1 x) x := by
  refine (((hasDerivAt_Ci_two hx).mul (hasDerivAt_sin_ofReal x)).sub
    ((hasDerivAt_Si_two x hx).mul (hasDerivAt_cos_ofReal x))).congr_deriv ?_
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  unfold ordT1
  rw [Complex.cos_two_mul, Complex.sin_two_mul]
  field_simp
  ring

theorem hasDerivAt_ordT1 {x : ℝ} (hx : 0 < x) :
    HasDerivAt ordT1 (-ordT x + Complex.sin x / (x : ℂ) ^ 2) x := by
  have hq : HasDerivAt (fun x : ℝ => Complex.sin x / (x : ℂ))
      ((Complex.cos x * x - Complex.sin x * 1) / (x : ℂ) ^ 2) x :=
    (hasDerivAt_sin_ofReal x).div (hasDerivAt_id x).ofReal_comp (ofReal_ne_zero.2 hx.ne')
  refine ((((hasDerivAt_Ci_two hx).mul (hasDerivAt_cos_ofReal x)).add
    ((hasDerivAt_Si_two x hx).mul (hasDerivAt_sin_ofReal x))).sub hq).congr_deriv ?_
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hcs := Complex.sin_sq_add_cos_sq (x : ℂ)
  unfold ordT
  rw [Complex.cos_two_mul, Complex.sin_two_mul]
  linear_combination (norm := (field_simp; ring)) (2 * Complex.cos x / x) * hcs

/-- `T₇(x) = Ci(2x) cos x + Si(2x) sin x`. -/
noncomputable def ordT7 (x : ℝ) : ℂ := Ci (2 * (x : ℂ)) * Complex.cos x + Si (2 * (x : ℂ)) * Complex.sin x

noncomputable def ordT71 (x : ℝ) : ℂ :=
  -(Ci (2 * (x : ℂ)) * Complex.sin x) + Si (2 * (x : ℂ)) * Complex.cos x + Complex.cos x / x

theorem hasDerivAt_ordT7 {x : ℝ} (hx : 0 < x) : HasDerivAt ordT7 (ordT71 x) x := by
  refine (((hasDerivAt_Ci_two hx).mul (hasDerivAt_cos_ofReal x)).add
    ((hasDerivAt_Si_two x hx).mul (hasDerivAt_sin_ofReal x))).congr_deriv ?_
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hcs := Complex.sin_sq_add_cos_sq (x : ℂ)
  unfold ordT71
  rw [Complex.cos_two_mul, Complex.sin_two_mul]
  linear_combination (norm := (field_simp; ring)) (2 * Complex.cos x / x) * hcs

theorem hasDerivAt_ordT71 {x : ℝ} (hx : 0 < x) :
    HasDerivAt ordT71 (-ordT7 x - Complex.cos x / (x : ℂ) ^ 2) x := by
  have hq : HasDerivAt (fun x : ℝ => Complex.cos x / (x : ℂ))
      ((-Complex.sin x * x - Complex.cos x * 1) / (x : ℂ) ^ 2) x :=
    (hasDerivAt_cos_ofReal x).div (hasDerivAt_id x).ofReal_comp (ofReal_ne_zero.2 hx.ne')
  refine (((((hasDerivAt_Ci_two hx).mul (hasDerivAt_sin_ofReal x)).neg).add
    ((hasDerivAt_Si_two x hx).mul (hasDerivAt_cos_ofReal x))).add hq).congr_deriv ?_
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  unfold ordT7
  rw [Complex.cos_two_mul, Complex.sin_two_mul]
  field_simp
  ring


/-! ### The analytic extensions through `0` -/

theorem qser_zero' (a : ℕ → ℂ) : qser a 0 = a 0 := by
  simp only [qser, pseries]
  rw [tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]
  simp

theorem qser1_zero (a : ℕ → ℂ) : qser1 a 0 = 0 := by simp [qser1]

theorem Cin_zero' : Cin 0 = 0 := by simp [Cin]

theorem Si_zero' : Si 0 = 0 := by simp [Si]

theorem sincC_zero : sincC 0 = 1 := by simp [sincC, BZ.EinDeriv]

theorem cinC_zero : cinC 0 = 0 := by simp [cinC]

theorem hasDerivAt_Cin_two (y : ℝ) :
    HasDerivAt (fun y : ℝ => Cin (2 * (y : ℂ))) (cinC (2 * y) * 2) y := by
  rw [show (fun y : ℝ => Cin (2 * (y : ℂ))) = fun y : ℝ => CinF (2 * (y : ℂ)) from
    funext fun y => Cin_eq _]
  have := ((hasDerivAt_CinF (2 * (y : ℂ))).comp (y : ℂ) ((hasDerivAt_id (y : ℂ)).const_mul 2)).comp_ofReal
  simpa using this

theorem hasDerivAt_Si_two' (y : ℝ) :
    HasDerivAt (fun y : ℝ => Si (2 * (y : ℂ))) (sincC (2 * y) * 2) y := by
  rw [show (fun y : ℝ => Si (2 * (y : ℂ))) = fun y : ℝ => SiF (2 * (y : ℂ)) from
    funext fun y => Si_eq _]
  have := ((hasDerivAt_SiF (2 * (y : ℂ))).comp (y : ℂ) ((hasDerivAt_id (y : ℂ)).const_mul 2)).comp_ofReal
  simpa using this

theorem hasDerivAt_qser_ofReal {a : ℕ → ℂ} (ha : IsEntireCoeff a) (y : ℝ) :
    HasDerivAt (fun y : ℝ => qser a (y : ℂ)) (qser1 a y) y :=
  (ha.hasDerivAt_qser (y : ℂ)).comp_ofReal

theorem sqrt_pi_half_mul_sqrt {x : ℝ} (hx : 0 < x) : √(π / 2) * √(2 / (π * x)) = 1 / √x := by
  have hπ := Real.pi_pos
  rw [← Real.sqrt_mul (by positivity), show π / 2 * (2 / (π * x)) = 1 / x by field_simp,
    Real.sqrt_div' _ hx.le, Real.sqrt_one]

theorem log_half_sub_log_two {y : ℝ} (hy : 0 < y) :
    Real.log (y / 2) - Real.log (2 * y) = -2 * Real.log 2 := by
  rw [Real.log_div hy.ne' two_ne_zero, Real.log_mul two_ne_zero hy.ne']; ring

theorem Ci_two_ofReal {y : ℝ} (hy : 0 < y) :
    Ci (2 * (y : ℂ)) = -Cin (2 * (y : ℂ)) + (Real.log (2 * y) : ℂ) + Real.eulerMascheroniConstant := by
  have hw : 2 * (y : ℂ) ∈ slitPlane := by
    rw [show 2 * (y : ℂ) = ((2 * y : ℝ) : ℂ) by push_cast; ring]; exact ofReal_mem_slitPlane (by positivity)
  rw [(dlmf_6_2_13 hw).2, show 2 * (y : ℂ) = ((2 * y : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_log (by positivity)]

/-- `G(y) = sin y (−2 ln 2 − γ + Cin(2y)) + (√π/2) y Q(y) + Si(2y) cos y`, `Q = ∑ c_k′(½)(¼y²)^k`. -/
noncomputable def ordG (y : ℝ) : ℂ :=
  Complex.sin y * (-2 * (Real.log 2 : ℂ) - Real.eulerMascheroniConstant + Cin (2 * (y : ℂ))) +
    ((√π / 2 : ℝ) : ℂ) * y * qser (besselCD (1 / 2)) y + Si (2 * (y : ℂ)) * Complex.cos y

theorem ordH_sub_ordT {y : ℝ} (hy : 0 < y) : ordH (1 / 2) y - ordT y = ordG y := by
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  have hsy : 0 < √y := Real.sqrt_pos.2 hy
  unfold ordH ordT ordG
  rw [besselJD_eq _ hy0, besselJ_half hy, Ci_two_ofReal hy,
    show (1 / 2 : ℂ) * y = ((y / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_log (by positivity),
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow (by positivity),
    ← Real.sqrt_eq_rpow]
  have k1 : √(π / 2) * √y * √(2 / (π * y)) = 1 := by
    rw [mul_assoc, mul_comm √y, ← mul_assoc, sqrt_pi_half_mul_sqrt hy]; field_simp
  have k2 : √(π / 2) * √y * √(y / 2) = √π / 2 * y := by
    rw [mul_assoc, ← Real.sqrt_mul hy.le, ← Real.sqrt_mul (by positivity),
      show π / 2 * (y * (y / 2)) = (√π / 2 * y) ^ 2 by rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]; ring,
      Real.sqrt_sq (by positivity)]
  have hl := log_half_sub_log_two hy
  have e1 : ((√(π / 2) : ℝ) : ℂ) * ((√y : ℝ) : ℂ) * ((√(2 / (π * y)) : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, ← ofReal_mul, k1, ofReal_one]
  have e2 : ((√(π / 2) : ℝ) : ℂ) * ((√y : ℝ) : ℂ) * ((√(y / 2) : ℝ) : ℂ) = ((√π / 2 * y : ℝ) : ℂ) := by
    rw [← ofReal_mul, ← ofReal_mul, k2]
  have e3 : ((Real.log (y / 2) : ℝ) : ℂ) - ((Real.log (2 * y) : ℝ) : ℂ) = -2 * (Real.log 2 : ℂ) := by
    rw [← ofReal_sub, hl]; push_cast; ring
  push_cast at e2 ⊢
  linear_combination (Real.log (y / 2) * Complex.sin y) * e1 + (qser (besselCD (1 / 2)) y) * e2 +
    Complex.sin y * e3

theorem ordG_zero : ordG 0 = 0 := by simp [ordG, Cin_zero', Si_zero']

theorem hasDerivAt_ordG : HasDerivAt ordG 0 0 := by
  have hK := (hasDerivAt_Cin_two 0).const_add (-2 * (Real.log 2 : ℂ) - Real.eulerMascheroniConstant)
  have hQ := hasDerivAt_qser_ofReal (besselCD_entire (1 / 2)) 0
  have h := (((hasDerivAt_sin_ofReal 0).mul hK).add
    (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul ((√π / 2 : ℝ) : ℂ)).mul hQ)).add
    ((hasDerivAt_Si_two' 0).mul (hasDerivAt_cos_ofReal 0))
  refine h.congr_deriv ?_
  have hC := besselCD_eq (ν := 1 / 2) 0 (fun m hm => by
    have := congrArg re hm; simp at this; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  simp only [Nat.cast_zero, add_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    one_mul] at hC
  rw [show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num, digamma_three_halves] at hC
  have hG32 : Gamma (3 / 2 : ℂ) = ((√π / 2 : ℝ) : ℂ) := by
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
      Gamma_three_halves_eq]
  rw [hG32] at hC
  have hsp : ((√π / 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  simp only [ofReal_zero, mul_zero, Complex.sin_zero, Complex.cos_zero, Cin_zero', Si_zero',
    sincC_zero, cinC_zero, qser_zero', qser1_zero, hC, ofReal_one]
  field_simp
  ring


theorem sqrt_pi_half_div {y : ℝ} (hy : 0 < y) :
    √(π / 2) * (1 / (y * √y)) * √(2 / (π * y)) = 1 / y ^ 2 := by
  have hsy : 0 < √y := Real.sqrt_pos.2 hy
  rw [mul_comm (√(π / 2)), mul_assoc, sqrt_pi_half_mul_sqrt hy]
  have : √y * √y = y := Real.mul_self_sqrt hy.le
  field_simp
  linarith [this]

theorem sqrt_mul_inv_eq {x : ℝ} (hx : 0 < x) :
    ((√(π / 2) : ℝ) : ℂ) * ((√x : ℝ) : ℂ) * ((√(2 / (π * x)) : ℝ) : ℂ) = 1 := by
  rw [← ofReal_mul, ← ofReal_mul, mul_assoc, mul_comm √x, ← mul_assoc, sqrt_pi_half_mul_sqrt hx]
  have : 0 < √x := Real.sqrt_pos.2 hx
  field_simp
  exact ofReal_one

/-- **DLMF 10.15.6**: `∂J_ν(x)/∂ν|_{ν=½} = √(2/(πx)) (Ci(2x) sin x − Si(2x) cos x)`, `x > 0`. -/
theorem dlmf_10_15_6 {x : ℝ} (hx : 0 < x) :
    deriv (fun ν => besselJ ν (x : ℂ)) (1 / 2) = ((√(2 / (π * x)) : ℝ) : ℂ) *
      (Ci (2 * (x : ℂ)) * Complex.sin x - Si (2 * (x : ℂ)) * Complex.cos x) := by
  have hz := eq_zero_of_harmonic (g := fun y => ordH (1 / 2) y - ordT y)
    (g1 := fun y => ordH1 (1 / 2) y - ordT1 y) (G := ordG)
    (fun y hy => (hasDerivAt_ordH _ hy).sub (hasDerivAt_ordT hy))
    (fun y hy => ((hasDerivAt_ordH1 (ν := 1 / 2) (by norm_num) hy).sub
      (hasDerivAt_ordT1 hy)).congr_deriv (by
        rw [besselJ_half hy]
        have e := sqrt_pi_half_div hy
        have e' : ((√(π / 2) : ℝ) : ℂ) * ((1 / (y * √y) : ℝ) : ℂ) * ((√(2 / (π * y)) : ℝ) : ℂ) =
            1 / (y : ℂ) ^ 2 := by
          rw [← ofReal_mul, ← ofReal_mul, e]; push_cast; ring
        linear_combination Complex.sin y * e'))
    (fun y hy => ordH_sub_ordT hy) ordG_zero hasDerivAt_ordG hx
  have hH : ordH (1 / 2) x = ordT x := sub_eq_zero.1 hz
  unfold ordH at hH
  change besselJD (1 / 2) x = _
  have e := sqrt_mul_inv_eq hx
  unfold ordT at hH
  linear_combination ((√(2 / (π * x)) : ℝ) : ℂ) * hH - besselJD (1 / 2) x * e


/-- `G₇(y) = cos y (−2 ln 2 − γ + Cin(2y)) + √π Q₇(y) − Si(2y) sin y`, `Q₇ = ∑ c_k′(−½)(¼y²)^k`. -/
noncomputable def ordG7 (y : ℝ) : ℂ :=
  Complex.cos y * (-2 * (Real.log 2 : ℂ) - Real.eulerMascheroniConstant + Cin (2 * (y : ℂ))) +
    ((√π : ℝ) : ℂ) * qser (besselCD (-1 / 2)) y - Si (2 * (y : ℂ)) * Complex.sin y

theorem ordH_sub_ordT7 {y : ℝ} (hy : 0 < y) : ordH (-1 / 2) y - ordT7 y = ordG7 y := by
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  have hsy : 0 < √y := Real.sqrt_pos.2 hy
  unfold ordH ordT7 ordG7
  rw [besselJD_eq _ hy0, besselJ_neg_half hy, Ci_two_ofReal hy,
    show (1 / 2 : ℂ) * y = ((y / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_log (by positivity),
    show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow (by positivity),
    show ((-1 / 2 : ℝ) : ℂ) = -1 / 2 by push_cast; ring]
  have k2 : √(π / 2) * √y * (y / 2) ^ (-1 / 2 : ℝ) = √π := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_div' _ (by positivity), Real.sqrt_div' _ (by positivity)]
    have : (0 : ℝ) < √2 := by positivity
    field_simp
  have hl := log_half_sub_log_two hy
  have e1 := sqrt_mul_inv_eq hy
  have e2 : ((√(π / 2) : ℝ) : ℂ) * ((√y : ℝ) : ℂ) * (((y / 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) =
      ((√π : ℝ) : ℂ) := by
    rw [← ofReal_mul, ← ofReal_mul, k2]
  have e3 : ((Real.log (y / 2) : ℝ) : ℂ) - ((Real.log (2 * y) : ℝ) : ℂ) = -2 * (Real.log 2 : ℂ) := by
    rw [← ofReal_sub, hl]; push_cast; ring
  linear_combination (Real.log (y / 2) * Complex.cos y) * e1 + (qser (besselCD (-1 / 2)) y) * e2 +
    Complex.cos y * e3

theorem besselCD_neg_half_zero :
    besselCD (-1 / 2) 0 = (2 * (Real.log 2 : ℂ) + Real.eulerMascheroniConstant) / ((√π : ℝ) : ℂ) := by
  have hC := besselCD_eq (ν := -1 / 2) 0 (fun m hm => by
    have := congrArg re hm; simp at this; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  simp only [Nat.cast_zero, add_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    one_mul] at hC
  rw [show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num, Complex.digamma_one_half] at hC
  have hG : Gamma (1 / 2 : ℂ) = ((√π : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
      Real.Gamma_one_half_eq]
  have hl2 : Complex.log 2 = (Real.log 2 : ℂ) := by rw [ofReal_log zero_le_two]; norm_num
  rw [hC, hG, hl2]
  ring

theorem ordG7_zero : ordG7 0 = 0 := by
  have hsp : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  simp only [ordG7, ofReal_zero, mul_zero, Complex.cos_zero, Complex.sin_zero, Cin_zero', Si_zero',
    qser_zero', besselCD_neg_half_zero]
  field_simp
  ring

theorem hasDerivAt_ordG7 : HasDerivAt ordG7 0 0 := by
  have hK := (hasDerivAt_Cin_two 0).const_add (-2 * (Real.log 2 : ℂ) - Real.eulerMascheroniConstant)
  have hQ := (hasDerivAt_qser_ofReal (besselCD_entire (-1 / 2)) 0).const_mul ((√π : ℝ) : ℂ)
  have h := (((hasDerivAt_cos_ofReal 0).mul hK).add hQ).sub
    ((hasDerivAt_Si_two' 0).mul (hasDerivAt_sin_ofReal 0))
  refine h.congr_deriv ?_
  simp only [ofReal_zero, mul_zero, Complex.sin_zero, Complex.cos_zero, Cin_zero', Si_zero',
    sincC_zero, cinC_zero, qser1_zero]
  ring

/-- **DLMF 10.15.7**: `∂J_ν(x)/∂ν|_{ν=−½} = √(2/(πx)) (Ci(2x) cos x + Si(2x) sin x)`, `x > 0`. -/
theorem dlmf_10_15_7 {x : ℝ} (hx : 0 < x) :
    deriv (fun ν => besselJ ν (x : ℂ)) (-1 / 2) = ((√(2 / (π * x)) : ℝ) : ℂ) *
      (Ci (2 * (x : ℂ)) * Complex.cos x + Si (2 * (x : ℂ)) * Complex.sin x) := by
  have hz := eq_zero_of_harmonic (g := fun y => ordH (-1 / 2) y - ordT7 y)
    (g1 := fun y => ordH1 (-1 / 2) y - ordT71 y) (G := ordG7)
    (fun y hy => (hasDerivAt_ordH _ hy).sub (hasDerivAt_ordT7 hy))
    (fun y hy => ((hasDerivAt_ordH1 (ν := -1 / 2) (by norm_num) hy).sub
      (hasDerivAt_ordT71 hy)).congr_deriv (by
        rw [besselJ_neg_half hy]
        have e := sqrt_pi_half_div hy
        have e' : ((√(π / 2) : ℝ) : ℂ) * ((1 / (y * √y) : ℝ) : ℂ) * ((√(2 / (π * y)) : ℝ) : ℂ) =
            1 / (y : ℂ) ^ 2 := by
          rw [← ofReal_mul, ← ofReal_mul, e]; push_cast; ring
        linear_combination (-Complex.cos y) * e'))
    (fun y hy => ordH_sub_ordT7 hy) ordG7_zero hasDerivAt_ordG7 hx
  have hH : ordH (-1 / 2) x = ordT7 x := sub_eq_zero.1 hz
  unfold ordH ordT7 at hH
  change besselJD (-1 / 2) x = _
  have e := sqrt_mul_inv_eq hx
  linear_combination ((√(2 / (π * x)) : ℝ) : ℂ) * hH - besselJD (-1 / 2) x * e


/-! ### `∂Y_ν/∂ν` at `ν = ±½` -/

theorem deriv_besselJ_neg_order {z : ℂ} (hz : z ≠ 0) (ν : ℂ) :
    deriv (fun ν => besselJ (-ν) z) ν = -besselJD (-ν) z :=
  (((hasDerivAt_besselJ_order hz (-ν)).comp ν (hasDerivAt_neg ν)).congr_deriv (by ring)).deriv

theorem not_int_half : ∀ n : ℤ, (1 / 2 : ℂ) ≠ n := fun n h => by
  have := congrArg re h; simp at this
  have h2 : (2 * n : ℝ) = 1 := by linarith
  have : (2 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

theorem not_int_neg_half : ∀ n : ℤ, (-1 / 2 : ℂ) ≠ n := fun n h => by
  have := congrArg re h; simp at this
  have h2 : (2 * n : ℝ) = -1 := by linarith
  have : (2 * n : ℤ) = -1 := by exact_mod_cast h2
  omega

/-- **DLMF 10.15.8**: `∂Y_ν(x)/∂ν|_{ν=½} = √(2/(πx)) (Ci(2x) cos x + (Si(2x) − π) sin x)`, `x > 0`. -/
theorem dlmf_10_15_8 {x : ℝ} (hx : 0 < x) :
    deriv (fun ν => besselY ν (x : ℂ)) (1 / 2) = ((√(2 / (π * x)) : ℝ) : ℂ) *
      (Ci (2 * (x : ℂ)) * Complex.cos x + (Si (2 * (x : ℂ)) - π) * Complex.sin x) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  rw [dlmf_10_15_2 hx0 not_int_half, deriv_besselJ_neg_order hx0,
    show -(1 / 2 : ℂ) = -1 / 2 by ring, Complex.cot_eq_cos_div_sin,
    show (1 / 2 : ℂ) * π = π / 2 by ring, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  change _ - _ * -deriv (fun ν => besselJ ν (x : ℂ)) (-1 / 2) - _ = _
  rw [dlmf_10_15_7 hx, besselJ_half hx]
  ring

/-- **DLMF 10.15.9**: `∂Y_ν(x)/∂ν|_{ν=−½} = −√(2/(πx)) (Ci(2x) sin x − (Si(2x) − π) cos x)`, `x > 0`. -/
theorem dlmf_10_15_9 {x : ℝ} (hx : 0 < x) :
    deriv (fun ν => besselY ν (x : ℂ)) (-1 / 2) = -((√(2 / (π * x)) : ℝ) : ℂ) *
      (Ci (2 * (x : ℂ)) * Complex.sin x - (Si (2 * (x : ℂ)) - π) * Complex.cos x) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  rw [dlmf_10_15_2 hx0 not_int_neg_half, deriv_besselJ_neg_order hx0,
    show -(-1 / 2 : ℂ) = 1 / 2 by ring, Complex.cot_eq_cos_div_sin,
    show (-1 / 2 : ℂ) * π = -(π / 2) by ring, Complex.cos_neg, Complex.sin_neg,
    Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  change _ - _ * -deriv (fun ν => besselJ ν (x : ℂ)) (1 / 2) - _ = _
  rw [dlmf_10_15_6 hx, besselJ_neg_half hx]
  ring

end Azurite.DLMF
