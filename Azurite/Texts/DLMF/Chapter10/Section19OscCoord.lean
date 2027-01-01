/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19Osc
public import Azurite.Texts.DLMF.Chapter10.Section41U
public import Azurite.Texts.DLMF.Chapter10.Section18Phi

@[expose] public section

/-!
# Debye's expansions in the oscillatory region: coordinates

For `x = ν sec β` (`0 < β < π/2`) we use the parameter `t = cot β > 0`; then `ρ = (1 + t²)^{1/2}`
is `csc β`, `x = νρ/t`, and the Liouville variable is `ξ = tan β − β = 1/t − π/2 + arctan t`, with
`dξ/dt = 1/h(t)`, `h(t) = −t²(1 + t²)`.

For a solution `F` of Bessel's equation, `W = F(x)/√t` (that is `(tan β)^{1/2} F(ν sec β)`)
satisfies `W_ξξ = (−ν² + ψ̃)W` with `ψ̃ = ¼(1 + 5t²)h`; its `ξ`-derivative is
`G = (νρF′(x) + ½tρ²F(x))/√t` (`hasDerivAt_oscW`, `hasDerivAt_oscG`).

The Liouville–Green coefficients for `u = iν` are the real functions `C_k(t)` (`debyeUo`):
`C_0 = 1`, `C_{k+1}(t) = ½t²(1 + t²)C_k′(t) + ⅛∫₀ᵗ (1 + 5σ²)C_k(σ) dσ`; formally
`C_k(t) = (−i)ᵏ U_k(it)`. They satisfy 2.8.13 in the form `2A_{k+1}′ = −A_k″ + ψ̃A_k` with
`A_k′ = C_k′h` (`osc_recur`).
-/

open Complex Filter Topology Set MeasureTheory intervalIntegral
open scoped ContDiff

namespace Azurite.DLMF

/-! ### The coefficients `C_k` -/

/-- `C_k(t) = (−i)ᵏ U_k(it)`, defined by the rotated form of 10.41.9. -/
noncomputable def debyeUo : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | k + 1 => fun t => 1 / 2 * t ^ 2 * (1 + t ^ 2) * deriv (debyeUo k) t +
      1 / 8 * ∫ σ in (0 : ℝ)..t, (1 + 5 * σ ^ 2) * debyeUo k σ

theorem contDiff_debyeUo (k : ℕ) : ContDiff ℝ ∞ (debyeUo k) := by
  induction k with
  | zero => exact contDiff_const
  | succ k ih =>
    have hd : ContDiff ℝ ∞ (deriv (debyeUo k)) := (contDiff_infty_iff_deriv.1 ih).2
    have hg : ContDiff ℝ ∞ fun t : ℝ => (1 + 5 * t ^ 2) * debyeUo k t :=
      (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).mul ih
    have hi := contDiff_integral_zero hg
    have hp : ContDiff ℝ ∞ fun t : ℝ => 1 / 2 * t ^ 2 * (1 + t ^ 2) :=
      (contDiff_const.mul (contDiff_id.pow 2)).mul (contDiff_const.add (contDiff_id.pow 2))
    exact (hp.mul hd).add (contDiff_const.mul hi)

theorem contDiff_deriv_debyeUo (k : ℕ) : ContDiff ℝ ∞ (deriv (debyeUo k)) :=
  (contDiff_infty_iff_deriv.1 (contDiff_debyeUo k)).2

theorem debyeUo_zero_at (k : ℕ) : debyeUo (k + 1) 0 = 0 := by
  simp [debyeUo]

/-- The differentiated recurrence: `C_{k+1}′ = ½(t²(1 + t²)C_k′)′ + ⅛(1 + 5t²)C_k`. -/
theorem hasDerivAt_debyeUo_succ (k : ℕ) (t : ℝ) :
    HasDerivAt (debyeUo (k + 1))
      (1 / 2 * deriv (fun q => q ^ 2 * (1 + q ^ 2) * deriv (debyeUo k) q) t +
        1 / 8 * ((1 + 5 * t ^ 2) * debyeUo k t)) t := by
  have hd : Differentiable ℝ (fun q => q ^ 2 * (1 + q ^ 2) * deriv (debyeUo k) q) :=
    ((differentiable_id.pow 2).mul ((differentiable_const _).add (differentiable_id.pow 2))).mul
      ((contDiff_deriv_debyeUo k).differentiable (by simp))
  have hc : Continuous fun σ => (1 + 5 * σ ^ 2) * debyeUo k σ :=
    (continuous_const.add (continuous_const.mul (continuous_id.pow 2))).mul
      (contDiff_debyeUo k).continuous
  have h := ((hd t).hasDerivAt.const_mul (1 / 2)).add
    ((hasDerivAt_integral_zero hc t).const_mul (1 / 8))
  convert h using 1
  funext q
  simp only [debyeUo, Pi.add_apply]
  ring

/-- `h(t) = −t²(1 + t²) = dt/dξ`. -/
noncomputable def oscH (t : ℝ) : ℝ := -(t ^ 2 * (1 + t ^ 2))

/-- `ψ̃ = ¼(1 + 5t²)h`. -/
noncomputable def oscPsi (t : ℝ) : ℝ := 1 / 4 * (1 + 5 * t ^ 2) * oscH t

/-- `A_k′ = C_k′h` (the `ξ`-derivative). -/
noncomputable def oscA' (k : ℕ) (t : ℝ) : ℝ := deriv (debyeUo k) t * oscH t

/-- `A_k″ = (C_k′h)′h`. -/
noncomputable def oscA'' (k : ℕ) (t : ℝ) : ℝ :=
  deriv (fun q => deriv (debyeUo k) q * oscH q) t * oscH t

theorem contDiff_oscH : ContDiff ℝ ∞ oscH := by unfold oscH; fun_prop

/-- **2.8.13 for the `C_k`**: `2A_{k+1}′ = −A_k″ + ψ̃A_k`. -/
theorem osc_recur (k : ℕ) (t : ℝ) :
    2 * oscA' (k + 1) t = -oscA'' k t + oscPsi t * debyeUo k t := by
  have hf : (fun q => deriv (debyeUo k) q * oscH q) =
      -(fun q => q ^ 2 * (1 + q ^ 2) * deriv (debyeUo k) q) := by
    funext q; simp only [oscH, Pi.neg_apply]; ring
  simp only [oscA', oscA'', oscPsi]
  rw [(hasDerivAt_debyeUo_succ k t).deriv, hf, deriv.neg]
  ring

theorem hasDerivAt_debyeUo (k : ℕ) (t : ℝ) :
    HasDerivAt (debyeUo k) (deriv (debyeUo k) t) t :=
  ((contDiff_debyeUo k).differentiable (by simp) t).hasDerivAt

theorem hasDerivAt_oscA' (k : ℕ) (t : ℝ) :
    HasDerivAt (fun q => deriv (debyeUo k) q * oscH q)
      (deriv (fun q => deriv (debyeUo k) q * oscH q) t) t := by
  have hd : Differentiable ℝ fun q => deriv (debyeUo k) q * oscH q :=
    ((contDiff_deriv_debyeUo k).differentiable (by simp)).mul
      (contDiff_oscH.differentiable (by simp))
  exact (hd t).hasDerivAt

/-- The residual of the truncated sum (complex `u`):
`∑_{s<m} (A_s″ + 2uA_s′ − ψA_s)/u^s = −(2u/u^m)A_m′`. -/
theorem osc_sum_identity {u : ℂ} (hu : u ≠ 0) (t : ℝ) (m : ℕ) :
    ∑ s ∈ Finset.range m, ((oscA'' s t : ℂ) + 2 * u * oscA' s t - oscPsi t * debyeUo s t) / u ^ s =
      -(2 * u / u ^ m) * oscA' m t := by
  induction m with
  | zero =>
    have h0 : oscA' 0 t = 0 := by
      simp only [oscA', debyeUo]; simp
    simp [h0]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hr : (2 * oscA' (m + 1) t : ℂ) = -oscA'' m t + oscPsi t * debyeUo m t := by
      exact_mod_cast osc_recur m t
    have hum : u ^ m ≠ 0 := pow_ne_zero m hu
    field_simp
    rw [pow_succ]
    linear_combination (u ^ m * u) * hr

/-! ### The coordinates -/

/-- `ρ = (1 + t²)^{1/2}` (`= csc β`). -/
noncomputable def oscRho (t : ℝ) : ℝ := √(1 + t ^ 2)

/-- `x = νρ/t` (`= ν sec β`). -/
noncomputable def oscX (ν t : ℝ) : ℝ := ν * oscRho t / t

/-- `ξ = 1/t − π/2 + arctan t` (`= tan β − β`). -/
noncomputable def oscXi (t : ℝ) : ℝ := 1 / t - Real.pi / 2 + Real.arctan t

theorem oscRho_pos (t : ℝ) : 0 < oscRho t := Real.sqrt_pos.2 (by positivity)

theorem oscRho_sq (t : ℝ) : oscRho t ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)

theorem hasDerivAt_oscRho (t : ℝ) : HasDerivAt oscRho (t / oscRho t) t := by
  have h := ((hasDerivAt_id t).pow 2).const_add 1 |>.sqrt (by positivity : (1 : ℝ) + t ^ 2 ≠ 0)
  convert h using 1
  · funext y; simp [oscRho]
  · simp only [oscRho, Pi.pow_apply, id_eq]
    push_cast
    field_simp

theorem hasDerivAt_oscX (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (oscX ν) (-(ν / (t ^ 2 * oscRho t))) t := by
  have h := ((hasDerivAt_oscRho t).const_mul ν).div (hasDerivAt_id t) ht.ne'
  have hr := oscRho_pos t
  convert h using 1
  · funext y; simp [oscX]
  · simp only [id]
    field_simp
    linear_combination ν * oscRho_sq t

theorem hasDerivAt_invSqrt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => (√t)⁻¹) (-(1 / (2 * t)) * (√t)⁻¹) t := by
  have h := (Real.hasDerivAt_sqrt ht.ne').inv (Real.sqrt_pos.2 ht).ne'
  convert h using 1
  have hs := Real.sq_sqrt ht.le
  have hs0 := Real.sqrt_pos.2 ht
  field_simp
  linear_combination (-1 : ℝ) * hs

theorem hasDerivAt_oscXi {t : ℝ} (ht : 0 < t) : HasDerivAt oscXi (oscH t)⁻¹ t := by
  have h := (((hasDerivAt_id t).inv ht.ne').sub_const (Real.pi / 2)).add (Real.hasDerivAt_arctan t)
  convert h using 1
  · funext q; simp [oscXi, one_div]
  · simp only [oscH, id]
    have : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    field_simp
    ring

/-! ### Bessel's equation in the Liouville form -/

/-- `W = F(x)/√t`. -/
noncomputable def oscW (F : ℂ → ℂ) (ν t : ℝ) : ℂ := F (oscX ν t) * (((√t)⁻¹ : ℝ) : ℂ)

/-- `G = (νρF′(x) + ½tρ²F(x))/√t`, the `ξ`-derivative of `W`. -/
noncomputable def oscG (F : ℂ → ℂ) (ν t : ℝ) : ℂ :=
  (((ν * oscRho t : ℝ) : ℂ) * deriv F (oscX ν t) + ((t * oscRho t ^ 2 / 2 : ℝ) : ℂ) * F (oscX ν t)) *
    (((√t)⁻¹ : ℝ) : ℂ)

section bessel

variable {F : ℂ → ℂ} {ν : ℝ}

theorem oscX_mem_slitPlane (hν : 0 < ν) {t : ℝ} (ht : 0 < t) : (oscX ν t : ℂ) ∈ slitPlane :=
  ofReal_mem_slitPlane_pos (div_pos (mul_pos hν (oscRho_pos t)) ht)

theorem hasDerivAt_oscW
    (hF : IsODESolution slitPlane (fun z => 1 / z) (fun z => 1 - (ν : ℂ) ^ 2 / z ^ 2) F)
    (hν : 0 < ν) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (oscW F ν) (oscG F ν t * (((oscH t)⁻¹ : ℝ) : ℂ)) t := by
  have hd := (hF.hasDerivAt isOpen_slitPlane (oscX_mem_slitPlane hν ht)).1
  have h1 := hd.comp t (hasDerivAt_oscX ν ht).ofReal_comp
  have h2 := (hasDerivAt_invSqrt ht).ofReal_comp
  have h := h1.mul h2
  convert h using 1
  · rfl
  · have hr := oscRho_pos t
    have e1 : ν * oscRho t * (oscH t)⁻¹ = -(ν / (t ^ 2 * oscRho t)) := by
      simp only [oscH]; rw [← oscRho_sq]; field_simp
    have e2 : t * oscRho t ^ 2 / 2 * (oscH t)⁻¹ = -(1 / (2 * t)) := by
      simp only [oscH]; rw [← oscRho_sq]; field_simp
    have c1 := congrArg (fun r : ℝ => (r : ℂ)) e1
    have c2 := congrArg (fun r : ℝ => (r : ℂ)) e2
    simp only [oscG, Function.comp_apply]
    push_cast at c1 c2 ⊢
    linear_combination (deriv F (oscX ν t) * ((√t : ℝ) : ℂ)⁻¹) * c1 +
      (F (oscX ν t) * ((√t : ℝ) : ℂ)⁻¹) * c2

/-- The real coefficient of `F′` in `G′` vanishes. -/
theorem oscG_coeff_b {ν t ρ s x : ℝ} (_hν : 0 < ν) (ht : 0 < t) (hρ : 0 < ρ) (hs : 0 < s)
    (hρ2 : ρ ^ 2 = 1 + t ^ 2) (hx : x = ν * ρ / t) :
    ν * (t / ρ) * s⁻¹ + ν * ρ * (-(1 / x)) * (-(ν / (t ^ 2 * ρ))) * s⁻¹ +
      t * ρ ^ 2 / 2 * (-(ν / (t ^ 2 * ρ))) * s⁻¹ + ν * ρ * (-(1 / (2 * t)) * s⁻¹) = 0 := by
  subst hx
  field_simp
  linear_combination (-2 : ℝ) * ν * hρ2

/-- The real coefficient of `F` in `G′` is `(−ν² + ψ̃)/h · s⁻¹`. -/
theorem oscG_coeff_a {ν t ρ s x : ℝ} (hν : 0 < ν) (ht : 0 < t) (hρ : 0 < ρ) (hs : 0 < s)
    (hρ2 : ρ ^ 2 = 1 + t ^ 2) (hx : x = ν * ρ / t) :
    ν * ρ * (-(1 - ν ^ 2 / x ^ 2)) * (-(ν / (t ^ 2 * ρ))) * s⁻¹ +
      (1 * ρ ^ 2 + t * (2 * ρ * (t / ρ))) / 2 * s⁻¹ + t * ρ ^ 2 / 2 * (-(1 / (2 * t)) * s⁻¹) =
      (-ν ^ 2 + oscPsi t) / oscH t * s⁻¹ := by
  subst hx
  simp only [oscPsi, oscH]
  rw [← hρ2]
  field_simp
  linear_combination 4 * (4 * ν ^ 2 + ρ ^ 2 * t ^ 2) * hρ2

theorem hasDerivAt_oscG
    (hF : IsODESolution slitPlane (fun z => 1 / z) (fun z => 1 - (ν : ℂ) ^ 2 / z ^ 2) F)
    (hν : 0 < ν) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (oscG F ν) ((((-ν ^ 2 + oscPsi t) / oscH t : ℝ) : ℂ) * oscW F ν t) t := by
  obtain ⟨hd, hd'⟩ := hF.hasDerivAt isOpen_slitPlane (oscX_mem_slitPlane hν ht)
  have hX := (hasDerivAt_oscX ν ht).ofReal_comp
  have h1 := hd.comp t hX
  have h2 := hd'.comp t hX
  have hρ := hasDerivAt_oscRho t
  have ha := hasDerivAt_invSqrt ht
  have hA : HasDerivAt (fun t => ν * oscRho t) (ν * (t / oscRho t)) t := hρ.const_mul ν
  have hB : HasDerivAt (fun t => t * oscRho t ^ 2 / 2)
      ((1 * oscRho t ^ 2 + t * (2 * oscRho t * (t / oscRho t))) / 2) t := by
    have := ((hasDerivAt_id t).mul (hρ.pow 2)).div_const 2
    convert this using 1
    · rfl
    · simp only [id, Pi.pow_apply]; push_cast; ring
  have h := (((hA.ofReal_comp.mul h2).add (hB.ofReal_comp.mul h1)).mul ha.ofReal_comp)
  convert h using 1
  · rfl
  · have hr := oscRho_pos t
    have hs := Real.sqrt_pos.2 ht
    have hρ2 := oscRho_sq t
    set ρ := oscRho t
    set x := oscX ν t
    have hx : x = ν * ρ / t := rfl
    have eb := oscG_coeff_b hν ht hr hs hρ2 hx
    have ea := oscG_coeff_a hν ht hr hs hρ2 hx
    have cb := congrArg (fun r : ℝ => (r : ℂ)) eb
    have ca := congrArg (fun r : ℝ => (r : ℂ)) ea
    simp only [oscW, Function.comp_apply, Pi.add_apply, Pi.mul_apply]
    push_cast at cb ca ⊢
    linear_combination (-(deriv F (x : ℂ))) * cb - F (x : ℂ) * ca

end bessel

end Azurite.DLMF
