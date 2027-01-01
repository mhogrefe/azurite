/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section13Gen
public import Azurite.Texts.DLMF.Chapter10.Section12
public import Azurite.Texts.DLMF.Chapter10.Section36
public import Azurite.Texts.DLMF.Chapter10.Section47
public import Azurite.Texts.DLMF.Chapter10.Section61

@[expose] public section

/-!
# DLMF §10.73: Physical applications

The solutions by separation of variables which §10.73 describes, for complex-valued functions of real coordinates.

**Cartesian coordinates** (`cLap2`, `cLap3`), everywhere, including the axis. The mode `J_n(κr)e^{±inφ}` is
`(½κ(x ± iy))ⁿΦ_n(−¼κ²(x² + y²))` with `Φ_n` entire (`cylMode`, `cylMode_polar`), and `∇²` multiplies it by `−κ²` (`cLap2_cylMode`):

* `dlmf_10_73_1`: `e^{±inφ}e^{±κz}J_n(κr)` is harmonic;
* `dlmf_10_73_helmholtz`: `e^{±inφ}e^{βz}J_n(κr)` solves `(∇² + k²)ψ = 0`, `k² = κ² − β²`; `dlmf_10_73_2`: if `(∇² + k²)ψ = 0` then
  `ψe^{±ickt}` solves the wave equation 10.73.2 (DLMF has the time dependence `e^{±ikt}`, which is right only for `c = 1`);
* `dlmf_10_73_3`: `J_n(κr)e^{±inφ}e^{iωt}` and `I_n(κr)e^{±inφ}e^{iωt}`, `λω = κ²`, solve the equation 10.73.3 of a vibrating plate;
* `dlmf_10_73_iii`: `E = ber(mr) + i bei(mr)` solves `∇²E = im²E`, the equation of the current distribution in a circular conductor.

**Cylindrical and spherical coordinates**, with the operators as written in 10.73.1 (`polOp`) and 10.73.4 (`sphOp`; they are `∇²` by
1.5.15 and 1.5.17), away from the axis, where all solutions of Bessel's equations can be used:

* `polOp_cylinderC`, `polOp_modBesselZ`: `J_n, Y_n` and `I_n, K_n`; `dlmf_10_73_1_cyl`, `dlmf_10_73_3_cyl`;
* `dlmf_10_73_4`: `g(kρ)Y(θ, φ)`, where `g` is `𝗃_ℓ`, `𝗒_ℓ`, `𝗁⁽¹⁾_ℓ` or `𝗁⁽²⁾_ℓ` and `Y` is an eigenfunction of the angular part with the
  eigenvalue `−ℓ(ℓ + 1)`. The spherical harmonics of §14.30 are such functions (not yet available here); `sectoral_angular`:
  `sin^ℓθ e^{±iℓφ}`, a multiple of `Y_{ℓ,±ℓ}`, is one.
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-! ### `∇²` in Cartesian coordinates -/

/-- `f_xx + f_yy`. -/
noncomputable def cLap2 (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ := deriv (deriv fun t => f t y) x + deriv (deriv fun t => f x t) y

/-- `f_xx + f_yy + f_zz`. -/
noncomputable def cLap3 (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) : ℂ := cLap2 (fun a b => f a b z) x y + deriv (deriv fun t => f x y t) z

theorem cLap2_mul_const (f : ℝ → ℝ → ℂ) (c : ℂ) (x y : ℝ) : cLap2 (fun a b => f a b * c) x y = cLap2 f x y * c := by
  have h (g : ℝ → ℂ) (t : ℝ) : deriv (deriv fun s => g s * c) t = deriv (deriv g) t * c := by
    rw [show (deriv fun s => g s * c) = fun s => deriv g s * c from funext fun s => deriv_mul_const_field c, deriv_mul_const_field]
  simp only [cLap2, h]; ring

/-- `(e^{at})″ = a²e^{at}`. -/
theorem deriv2_cexp (a c : ℂ) (t : ℝ) : deriv (deriv fun s : ℝ => c * cexp (a * s)) t = a ^ 2 * (c * cexp (a * t)) := by
  have h (b : ℂ) (s : ℝ) : HasDerivAt (fun s : ℝ => b * cexp (a * s)) (b * a * cexp (a * s)) s := by
    have := (((hasDerivAt_id (s : ℂ)).const_mul a).cexp.const_mul b).comp_ofReal
    exact this.congr_deriv (by simp only [id, mul_one]; ring)
  rw [show (deriv fun s : ℝ => c * cexp (a * s)) = fun s : ℝ => c * a * cexp (a * s) from funext fun s => (h c s).deriv,
    (h (c * a) t).deriv]
  ring

/-- `J_n(κr)e^{iσnφ}`, `σ = ±1`, in Cartesian coordinates. -/
noncomputable def cylMode (κ : ℂ) (n : ℕ) (σ : ℝ) (x y : ℝ) : ℂ :=
  (1 / 2 * κ) ^ n * ((x + σ * I * y) ^ n * genAiryPhi n (-(κ ^ 2 / 4) * (x ^ 2 + y ^ 2)))

theorem besselJ_nat_eq_genAiryPhi (n : ℕ) (z : ℂ) : besselJ n z = (1 / 2 * z) ^ n * genAiryPhi n (-(z ^ 2 / 4)) := by
  rw [besselJ_nat_eq, genAiryPhi, pseries_besselIC, show besselE n z = pseries (besselC n) (1 / 4 * z ^ 2) from rfl]
  congr 2; ring

/-- `cylMode` is `J_n(κr)e^{±inφ}`. -/
theorem cylMode_polar (κ : ℂ) (n : ℕ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (r φ : ℝ) :
    cylMode κ n σ (r * Real.cos φ) (r * Real.sin φ) = besselJ n (κ * r) * cexp (σ * (n * φ * I)) := by
  have e1 : ((r * Real.cos φ : ℝ) : ℂ) + σ * I * (r * Real.sin φ : ℝ) = r * cexp (σ * φ * I) := by
    rcases hσ with rfl | rfl
    · rw [ofReal_one, one_mul, one_mul, Complex.exp_mul_I]; push_cast; ring
    · rw [show ((-1 : ℝ) : ℂ) * φ * I = ((-φ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I, ofReal_neg φ, Complex.cos_neg,
        Complex.sin_neg]
      push_cast; ring
  have e2 : (((r * Real.cos φ : ℝ) : ℂ)) ^ 2 + ((r * Real.sin φ : ℝ) : ℂ) ^ 2 = r ^ 2 := by
    have := Real.sin_sq_add_cos_sq φ
    have h : ((r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 : ℝ) = r ^ 2 := by linear_combination r ^ 2 * this
    exact_mod_cast h
  rw [cylMode, e1, e2, besselJ_nat_eq_genAiryPhi, mul_pow (r : ℂ), ← Complex.exp_natCast_mul,
    show (n : ℂ) * (σ * φ * I) = σ * (n * φ * I) by ring, show -(κ ^ 2 / 4) * (r : ℂ) ^ 2 = -((κ * r) ^ 2 / 4) by ring,
    show (1 / 2 * (κ * r) : ℂ) ^ n = (1 / 2 * κ) ^ n * (r : ℂ) ^ n by rw [← mul_pow]; ring]
  ring

/-- `(p + qt)ⁿΦ_n(a(s + t²))` differentiated twice. -/
theorem deriv2_mode (n : ℕ) (p q a s c : ℂ) (t : ℝ) :
    deriv (deriv fun t : ℝ => c * ((p + q * t) ^ n * genAiryPhi n (a * (s + t ^ 2)))) t =
      c * (n * ((n - 1 : ℕ) * (p + q * t) ^ (n - 1 - 1) * q) * q * genAiryPhi n (a * (s + t ^ 2)) +
        4 * a * (n * (p + q * t) ^ (n - 1)) * (q * t) * genAiryPhi (n + 1) (a * (s + t ^ 2)) +
        (p + q * t) ^ n * (4 * a ^ 2 * t ^ 2 * genAiryPhi (n + 2) (a * (s + t ^ 2)) + 2 * a * genAiryPhi (n + 1) (a * (s + t ^ 2)))) := by
  have hl (z : ℂ) : HasDerivAt (fun z : ℂ => p + q * z) q z := by simpa using ((hasDerivAt_id z).const_mul q).const_add p
  have hp (m : ℕ) (z : ℂ) : HasDerivAt (fun z : ℂ => (p + q * z) ^ m) (m * (p + q * z) ^ (m - 1) * q) z := (hl z).pow m
  have ha (z : ℂ) : HasDerivAt (fun z : ℂ => a * (s + z ^ 2)) (2 * a * z) z :=
    (((hasDerivAt_pow 2 z).const_add s).const_mul a).congr_deriv (by push_cast; ring)
  have hΦ (b z : ℂ) : HasDerivAt (fun z : ℂ => genAiryPhi b (a * (s + z ^ 2))) (genAiryPhi (b + 1) (a * (s + z ^ 2)) * (2 * a * z)) z :=
    (hasDerivAt_genAiryPhi b _).comp z (ha z)
  have h1 (z : ℂ) := ((hp n z).mul (hΦ n z)).const_mul c
  have h2 (z : ℂ) := ((((hp (n - 1) z).const_mul (n : ℂ)).mul_const q).mul (hΦ n z)).add
    ((hp n z).mul ((hΦ (n + 1) z).mul ((hasDerivAt_id z).const_mul (2 * a)))) |>.const_mul c
  have e : (deriv fun t : ℝ => c * ((p + q * t) ^ n * genAiryPhi n (a * (s + t ^ 2)))) = fun t : ℝ =>
      c * (n * (p + q * t) ^ (n - 1) * q * genAiryPhi n (a * (s + t ^ 2)) +
        (p + q * t) ^ n * (genAiryPhi (n + 1) (a * (s + t ^ 2)) * (2 * a * t))) := funext fun t => ((h1 t).comp_ofReal).deriv
  rw [e, show deriv (fun t : ℝ => c * (n * (p + q * t) ^ (n - 1) * q * genAiryPhi n (a * (s + t ^ 2)) +
        (p + q * t) ^ n * (genAiryPhi (n + 1) (a * (s + t ^ 2)) * (2 * a * t)))) t = _ from ((h2 t).comp_ofReal).deriv]
  simp only [id, Pi.mul_apply, show (n : ℂ) + 1 + 1 = n + 2 by ring]
  ring

/-- `∇²(J_n(κr)e^{±inφ}) = −κ²J_n(κr)e^{±inφ}`, on the whole plane. -/
theorem cLap2_cylMode (κ : ℂ) (n : ℕ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (x y : ℝ) :
    cLap2 (cylMode κ n σ) x y = -κ ^ 2 * cylMode κ n σ x y := by
  have hs : (σ : ℂ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h1 := deriv2_mode n (σ * I * y) 1 (-(κ ^ 2 / 4)) (y ^ 2) ((1 / 2 * κ) ^ n) x
  have h2 := deriv2_mode n x (σ * I) (-(κ ^ 2 / 4)) (x ^ 2) ((1 / 2 * κ) ^ n) y
  have ex : (fun t : ℝ => cylMode κ n σ t y) = fun t : ℝ => (1 / 2 * κ) ^ n * ((σ * I * y + 1 * t) ^ n *
      genAiryPhi n (-(κ ^ 2 / 4) * (y ^ 2 + t ^ 2))) := funext fun t => by
    rw [cylMode, show (t : ℂ) + σ * I * y = σ * I * y + 1 * t by ring, add_comm ((t : ℂ) ^ 2)]
  rw [cLap2, ex, h1, show (fun t : ℝ => cylMode κ n σ x t) = _ from rfl]
  unfold cylMode
  rw [h2, show σ * I * y + 1 * (x : ℂ) = x + σ * I * y by ring, add_comm ((y : ℂ) ^ 2)]
  have hr := genAiryPhi_rec n (-(κ ^ 2 / 4) * ((x : ℂ) ^ 2 + y ^ 2))
  have hn : (n : ℂ) * (x + σ * I * y) ^ (n - 1) * (x + σ * I * y) = n * (x + σ * I * y) ^ n := by
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring
  have hq : (σ * I : ℂ) ^ 2 = -1 := by rw [mul_pow, hs, I_sq]; ring
  generalize genAiryPhi n (-(κ ^ 2 / 4) * ((x : ℂ) ^ 2 + y ^ 2)) = Φ₀ at *
  generalize genAiryPhi (n + 1) (-(κ ^ 2 / 4) * ((x : ℂ) ^ 2 + y ^ 2)) = Φ₁ at *
  generalize genAiryPhi (n + 2) (-(κ ^ 2 / 4) * ((x : ℂ) ^ 2 + y ^ 2)) = Φ₂ at *
  generalize ((n - 1 : ℕ) : ℂ) * (x + σ * I * y) ^ (n - 1 - 1) = P₂
  generalize (x + σ * I * y : ℂ) ^ (n - 1) = P₁ at *
  generalize (x + σ * I * y : ℂ) ^ n = P₀ at *
  linear_combination (1 / 2 * κ) ^ n * (n * P₂ * Φ₀ * hq - κ ^ 2 * Φ₁ * hn - κ ^ 2 * P₀ * hr)

/-! ### (i) in Cartesian coordinates -/

/-- **§10.73(i)**, 10.73.1: `e^{±inφ}e^{±κz}J_n(κr)` solves Laplace's equation, everywhere; `τ = ±1`, `σ = ±1`. -/
theorem dlmf_10_73_1 (κ : ℂ) (n : ℕ) {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (x y z : ℝ) :
    cLap3 (fun x y z => cylMode κ n σ x y * cexp (τ * κ * z)) x y z = 0 := by
  have hs : (τ : ℂ) ^ 2 = 1 := by rcases hτ with rfl | rfl <;> norm_num
  rw [cLap3, cLap2_mul_const, cLap2_cylMode κ n hσ, deriv2_cexp]
  linear_combination κ ^ 2 * cylMode κ n σ x y * cexp (τ * κ * z) * hs

/-- **§10.73(i)**: `e^{±inφ}e^{βz}J_n(κr)` solves the Helmholtz equation, `k² = κ² − β²`. -/
theorem dlmf_10_73_helmholtz {κ β k : ℂ} (hk : k ^ 2 = κ ^ 2 - β ^ 2) (n : ℕ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (x y z : ℝ) :
    cLap3 (fun x y z => cylMode κ n σ x y * cexp (β * z)) x y z + k ^ 2 * (cylMode κ n σ x y * cexp (β * z)) = 0 := by
  rw [cLap3, cLap2_mul_const, cLap2_cylMode κ n hσ, deriv2_cexp, hk]
  ring

/-- **DLMF 10.73.2**: if `(∇² + k²)ψ = 0`, then `ψ(x, y, z)e^{±ickt}` solves the wave equation. -/
theorem dlmf_10_73_2 {ψ : ℝ → ℝ → ℝ → ℂ} {k c : ℂ} (hc : c ≠ 0) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) {x y z : ℝ}
    (h : cLap3 ψ x y z + k ^ 2 * ψ x y z = 0) (t : ℝ) :
    cLap3 (fun x y z => ψ x y z * cexp (τ * I * c * k * t)) x y z =
      1 / c ^ 2 * deriv (deriv fun t : ℝ => ψ x y z * cexp (τ * I * c * k * t)) t := by
  have hs : (τ : ℂ) ^ 2 = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have h2 : deriv (deriv fun s => ψ x y s * cexp (τ * I * c * k * t)) z = deriv (deriv fun s => ψ x y s) z * cexp (τ * I * c * k * t) := by
    rw [show (deriv fun s => ψ x y s * cexp (τ * I * c * k * t)) = fun s => deriv (fun s => ψ x y s) s * cexp (τ * I * c * k * t) from
      funext fun s => deriv_mul_const_field _, deriv_mul_const_field]
  rw [cLap3] at h
  rw [cLap3, cLap2_mul_const, h2, deriv2_cexp]
  have e : (τ * I * c * k : ℂ) ^ 2 = -(c ^ 2 * k ^ 2) := by
    linear_combination c ^ 2 * k ^ 2 * (I ^ 2 * hs + I_sq)
  rw [e]
  field_simp
  linear_combination h

/-- `∇⁴W + λ²W_tt = 0` for `W = Ue^{iωt}`, `∇²U = −μU`, `(λω)² = μ²`. -/
theorem plate_of_eigen {U : ℝ → ℝ → ℂ} {μ lam ω : ℂ} (hU : ∀ x y, cLap2 U x y = -μ * U x y) (h : (lam * ω) ^ 2 = μ ^ 2) (x y t : ℝ) :
    cLap2 (fun x y => cLap2 (fun x y => U x y * cexp (I * ω * t)) x y) x y +
      lam ^ 2 * deriv (deriv fun t : ℝ => U x y * cexp (I * ω * t)) t = 0 := by
  have e : (fun x y => cLap2 (fun x y => U x y * cexp (I * ω * t)) x y) = fun x y => U x y * (-μ * cexp (I * ω * t)) :=
    funext fun x => funext fun y => by rw [cLap2_mul_const, hU]; ring
  rw [e, cLap2_mul_const, hU, deriv2_cexp]
  linear_combination -(U x y * cexp (I * ω * t)) * h + lam ^ 2 * ω ^ 2 * U x y * cexp (I * ω * t) * I_sq

/-- **DLMF 10.73.3**: `J_n(κr)e^{±inφ}e^{iωt}` and `J_n(iκr)e^{±inφ}e^{iωt}` (`J_n(iκr) = iⁿI_n(κr)`), `λω = κ²`, everywhere. -/
theorem dlmf_10_73_3 {κ lam ω : ℂ} (h : lam * ω = κ ^ 2) (n : ℕ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (x y t : ℝ) :
    cLap2 (fun x y => cLap2 (fun x y => cylMode κ n σ x y * cexp (I * ω * t)) x y) x y +
      lam ^ 2 * deriv (deriv fun t : ℝ => cylMode κ n σ x y * cexp (I * ω * t)) t = 0 ∧
    cLap2 (fun x y => cLap2 (fun x y => cylMode (I * κ) n σ x y * cexp (I * ω * t)) x y) x y +
      lam ^ 2 * deriv (deriv fun t : ℝ => cylMode (I * κ) n σ x y * cexp (I * ω * t)) t = 0 := by
  refine ⟨plate_of_eigen (μ := κ ^ 2) (cLap2_cylMode κ n hσ) (by rw [h]) x y t,
    plate_of_eigen (μ := (I * κ) ^ 2) (cLap2_cylMode (I * κ) n hσ) ?_ x y t⟩
  rw [h, mul_pow, I_sq]; ring

/-- **§10.73(iii)**: `E = ber(mr) + i bei(mr)`, `r = (x² + y²)^{1/2}`, solves `∇²E = im²E` on the whole plane. -/
theorem dlmf_10_73_iii (m x y : ℝ) :
    cLap2 (fun x y => (kelvinBer 0 (m * √(x ^ 2 + y ^ 2)) : ℂ) + I * kelvinBei 0 (m * √(x ^ 2 + y ^ 2))) x y =
      I * m ^ 2 * ((kelvinBer 0 (m * √(x ^ 2 + y ^ 2)) : ℂ) + I * kelvinBei 0 (m * √(x ^ 2 + y ^ 2))) := by
  have e (x y : ℝ) : (kelvinBer 0 (m * √(x ^ 2 + y ^ 2)) : ℂ) + I * kelvinBei 0 (m * √(x ^ 2 + y ^ 2)) =
      cylMode (m * cexp (3 * π / 4 * I)) 0 1 x y := by
    rw [kelvinBer_add_bei, kelvinJ, cylMode, ofReal_zero, show (0 : ℂ) = ((0 : ℕ) : ℂ) by simp, besselJ_nat_eq_genAiryPhi]
    have h : ((√(x ^ 2 + y ^ 2) : ℝ) : ℂ) ^ 2 = x ^ 2 + y ^ 2 := by
      rw [← ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
    simp only [pow_zero, one_mul]
    congr 1
    push_cast
    linear_combination -(m * cexp (3 * π / 4 * I)) ^ 2 / 4 * h
  have h2 : cexp (3 * π / 4 * I) ^ 2 = -I := by
    rw [← Complex.exp_natCast_mul, show ((2 : ℕ) : ℂ) * (3 * π / 4 * I) = π * I + π / 2 * I by push_cast; ring, Complex.exp_add,
      Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]; ring
  rw [show (fun x y : ℝ => (kelvinBer 0 (m * √(x ^ 2 + y ^ 2)) : ℂ) + I * kelvinBei 0 (m * √(x ^ 2 + y ^ 2))) =
    cylMode (m * cexp (3 * π / 4 * I)) 0 1 from funext fun x => funext fun y => e x y, cLap2_cylMode _ 0 (.inl rfl), e]
  linear_combination -(m ^ 2 * cylMode (m * cexp (3 * π / 4 * I)) 0 1 x y) * h2

/-! ### (i) in cylindrical coordinates -/

/-- The part of 10.73.1 in `r`, `φ`. -/
noncomputable def polOp (V : ℝ → ℝ → ℂ) (r φ : ℝ) : ℂ :=
  1 / r * deriv (fun s : ℝ => s * deriv (fun s => V s φ) s) r + 1 / r ^ 2 * deriv (deriv fun a => V r a) φ

theorem polOp_congr {V V' : ℝ → ℝ → ℂ} (h : ∀ r φ, 0 < r → V r φ = V' r φ) {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    polOp V r φ = polOp V' r φ := by
  have h1 : (fun s : ℝ => (s : ℂ) * deriv (fun s => V s φ) s) =ᶠ[𝓝 r] fun s : ℝ => s * deriv (fun s => V' s φ) s := by
    filter_upwards [lt_mem_nhds hr] with s hs
    have : (fun s => V s φ) =ᶠ[𝓝 s] fun s => V' s φ := by filter_upwards [lt_mem_nhds hs] with a ha using h a φ ha
    rw [this.deriv_eq]
  rw [polOp, polOp, h1.deriv_eq, show (fun a => V r a) = fun a => V' r a from funext fun a => h r a hr]

theorem polOp_mul_const (V : ℝ → ℝ → ℂ) (c : ℂ) (r φ : ℝ) : polOp (fun r φ => V r φ * c) r φ = polOp V r φ * c := by
  have h1 : (fun s : ℝ => (s : ℂ) * deriv (fun s => V s φ * c) s) = fun s : ℝ => s * deriv (fun s => V s φ) s * c :=
    funext fun s => by rw [deriv_mul_const_field]; ring
  have h2 : (deriv fun a => V r a * c) = fun a => deriv (fun a => V r a) a * c := funext fun a => deriv_mul_const_field c
  rw [polOp, polOp, h1, deriv_mul_const_field, h2, deriv_mul_const_field]; ring

/-- Separation of variables: `F(κr)e^{iμφ}` with `F″ + F′/z + (ε − μ²/z²)F = 0`. -/
theorem polOp_radial {F F' : ℂ → ℂ} {ε μ : ℂ} (hF : ∀ z ∈ slitPlane, HasDerivAt F (F' z) z)
    (hF' : ∀ z ∈ slitPlane, HasDerivAt F' (-(1 / z * F' z + (ε - μ ^ 2 / z ^ 2) * F z)) z) {κ : ℝ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r)
    (φ : ℝ) : polOp (fun r φ => F (κ * r) * cexp (I * μ * φ)) r φ = -(ε * κ ^ 2) * (F (κ * r) * cexp (I * μ * φ)) := by
  have hs (s : ℝ) (hs : 0 < s) : ((κ : ℂ) * s) ∈ slitPlane := by
    rw [← ofReal_mul]; exact ofReal_mem_slitPlane (mul_pos hκ hs)
  have hl (z : ℂ) : HasDerivAt (fun z : ℂ => (κ : ℂ) * z) κ z := by simpa using (hasDerivAt_id z).const_mul (κ : ℂ)
  set E := cexp (I * μ * φ)
  have h1 (s : ℝ) (h : 0 < s) : HasDerivAt (fun s : ℝ => F (κ * s) * E) (F' (κ * s) * κ * E) s :=
    (((hF _ (hs s h)).comp (s : ℂ) (hl s)).mul_const E).comp_ofReal
  have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * (F' (κ * s) * κ * E)) _ r :=
    ((hasDerivAt_id (r : ℂ)).mul ((((hF' _ (hs r hr)).comp (r : ℂ) (hl r)).mul_const (κ : ℂ)).mul_const E)).comp_ofReal
  have h3 : (fun s : ℝ => (s : ℂ) * deriv (fun s : ℝ => F (κ * s) * E) s) =ᶠ[𝓝 r] fun s : ℝ => (s : ℂ) * (F' (κ * s) * κ * E) := by
    filter_upwards [lt_mem_nhds hr] with s h
    rw [(h1 s h).deriv]
  rw [polOp, h3.deriv_eq, h2.deriv, deriv2_cexp]
  have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have hκc : (κ : ℂ) ≠ 0 := ofReal_ne_zero.2 hκ.ne'
  simp only [id, Function.comp_apply, E]
  generalize F (κ * r) = a
  generalize F' (κ * r) = b
  generalize cexp (I * μ * φ) = e
  field_simp
  linear_combination μ ^ 2 * a * e * I_sq

/-- `𝒞_μ(κr)e^{iμφ}`: `J_μ`, `Y_μ`, `H^{(1)}_μ`, `H^{(2)}_μ`; DLMF: `μ = ±n`. -/
theorem polOp_cylinderC (A B μ : ℂ) {κ : ℝ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    polOp (fun r φ => cylinderC A B μ (κ * r) * cexp (I * μ * φ)) r φ =
      -κ ^ 2 * (cylinderC A B μ (κ * r) * cexp (I * μ * φ)) := by
  rw [polOp_radial (ε := 1) (fun z hz => (hasDerivAt_cylinderC_ode A B μ hz).1) (fun z hz => (hasDerivAt_cylinderC_ode A B μ hz).2) hκ hr,
    one_mul]

/-- `𝒵_μ(κr)e^{iμφ}`: `I_μ`, `K_μ`. -/
theorem polOp_modBesselZ (A B μ : ℂ) {κ : ℝ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    polOp (fun r φ => modBesselZ A B μ (κ * r) * cexp (I * μ * φ)) r φ =
      κ ^ 2 * (modBesselZ A B μ (κ * r) * cexp (I * μ * φ)) := by
  rw [polOp_radial (ε := -1) (fun z hz => (hasDerivAt_modBesselZ_ode A B μ hz).1)
    (fun z hz => (hasDerivAt_modBesselZ_ode A B μ hz).2.congr_deriv (by ring)) hκ hr]
  ring

/-- **DLMF 10.73.1** in cylindrical coordinates, `r > 0`: `e^{iμφ}e^{±κz}𝒞_μ(κr)`. -/
theorem dlmf_10_73_1_cyl (A B μ : ℂ) {κ : ℝ} (hκ : 0 < κ) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) {r : ℝ} (hr : 0 < r) (φ z : ℝ) :
    polOp (fun r φ => cylinderC A B μ (κ * r) * cexp (I * μ * φ) * cexp (τ * κ * z)) r φ +
      deriv (deriv fun z : ℝ => cylinderC A B μ (κ * r) * cexp (I * μ * φ) * cexp (τ * κ * z)) z = 0 := by
  have hs : (τ : ℂ) ^ 2 = 1 := by rcases hτ with rfl | rfl <;> norm_num
  rw [polOp_mul_const (fun r φ => cylinderC A B μ (κ * r) * cexp (I * μ * φ)), polOp_cylinderC A B μ hκ hr, deriv2_cexp]
  linear_combination κ ^ 2 * (cylinderC A B μ (κ * r) * cexp (I * μ * φ) * cexp (τ * κ * z)) * hs

/-- **DLMF 10.73.3** in polar coordinates, `r > 0`: `𝒞_μ(κr)`, `𝒵_μ(κr)` (so `J_n`, `Y_n`, `I_n`, `K_n`) times `e^{iμφ}e^{iωt}`, `λω = κ²`. -/
theorem dlmf_10_73_3_cyl (A B μ : ℂ) {κ : ℝ} (hκ : 0 < κ) {lam ω : ℂ} (h : lam * ω = κ ^ 2) {r : ℝ} (hr : 0 < r) (φ t : ℝ) :
    polOp (fun r φ => polOp (fun r φ => cylinderC A B μ (κ * r) * cexp (I * μ * φ) * cexp (I * ω * t)) r φ) r φ +
      lam ^ 2 * deriv (deriv fun t : ℝ => cylinderC A B μ (κ * r) * cexp (I * μ * φ) * cexp (I * ω * t)) t = 0 ∧
    polOp (fun r φ => polOp (fun r φ => modBesselZ A B μ (κ * r) * cexp (I * μ * φ) * cexp (I * ω * t)) r φ) r φ +
      lam ^ 2 * deriv (deriv fun t : ℝ => modBesselZ A B μ (κ * r) * cexp (I * μ * φ) * cexp (I * ω * t)) t = 0 := by
  have key (V : ℝ → ℝ → ℂ) (ε : ℂ) (hε : ε ^ 2 = 1) (hV : ∀ r φ, 0 < r → polOp V r φ = ε * κ ^ 2 * V r φ) :
      polOp (fun r φ => polOp (fun r φ => V r φ * cexp (I * ω * t)) r φ) r φ +
        lam ^ 2 * deriv (deriv fun t : ℝ => V r φ * cexp (I * ω * t)) t = 0 := by
    rw [polOp_congr (V' := fun r φ => V r φ * (ε * κ ^ 2 * cexp (I * ω * t))) (fun r φ hr => by
      rw [polOp_mul_const, hV r φ hr]; ring) hr, polOp_mul_const, hV r φ hr, deriv2_cexp]
    linear_combination (κ : ℂ) ^ 4 * V r φ * cexp (I * ω * t) * hε - (lam * ω + κ ^ 2) * V r φ * cexp (I * ω * t) * h +
      lam ^ 2 * ω ^ 2 * V r φ * cexp (I * ω * t) * I_sq
  exact ⟨key _ (-1) (by norm_num) fun r φ hr => by rw [polOp_cylinderC A B μ hκ hr]; ring,
    key _ 1 (by norm_num) fun r φ hr => by rw [polOp_modBesselZ A B μ hκ hr]; ring⟩

/-! ### (ii) Spherical coordinates -/

/-- The angular part of 10.73.4, without the factor `1/ρ²`. -/
noncomputable def angOp (Y : ℝ → ℝ → ℂ) (θ φ : ℝ) : ℂ :=
  1 / Real.sin θ * deriv (fun t : ℝ => Real.sin t * deriv (fun t => Y t φ) t) θ + 1 / Real.sin θ ^ 2 * deriv (deriv fun a => Y θ a) φ

/-- `∇²` in spherical coordinates, as in 10.73.4. -/
noncomputable def sphOp (f : ℝ → ℝ → ℝ → ℂ) (ρ θ φ : ℝ) : ℂ :=
  1 / ρ ^ 2 * deriv (fun s : ℝ => s ^ 2 * deriv (fun s => f s θ φ) s) ρ +
    1 / (ρ ^ 2 * Real.sin θ) * deriv (fun t : ℝ => Real.sin t * deriv (fun t => f ρ t φ) t) θ +
    1 / (ρ ^ 2 * Real.sin θ ^ 2) * deriv (deriv fun a => f ρ θ a) φ

/-- `sin^ℓθ e^{±iℓφ}` satisfies the angular equation. -/
theorem sectoral_angular (ℓ : ℕ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {θ : ℝ} (hθ : Real.sin θ ≠ 0) (φ : ℝ) :
    angOp (fun θ φ => (Real.sin θ : ℂ) ^ ℓ * cexp (σ * ℓ * I * φ)) θ φ =
      -(ℓ * (ℓ + 1)) * ((Real.sin θ : ℂ) ^ ℓ * cexp (σ * ℓ * I * φ)) := by
  have hs : (σ : ℂ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set E := cexp (σ * ℓ * I * φ)
  have dS (t : ℝ) : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) (Real.cos t : ℂ) t := (Real.hasDerivAt_sin t).ofReal_comp
  have dC (t : ℝ) : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) ((-Real.sin t : ℝ) : ℂ) t := (Real.hasDerivAt_cos t).ofReal_comp
  have hn (S : ℂ) : (ℓ : ℂ) * S ^ (ℓ - 1) * S = ℓ * S ^ ℓ := by
    rcases ℓ with _ | n
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring
  have e : (fun t : ℝ => (Real.sin t : ℂ) * deriv (fun t : ℝ => (Real.sin t : ℂ) ^ ℓ * E) t) =
      fun t : ℝ => (ℓ : ℂ) * (Real.sin t : ℂ) ^ ℓ * Real.cos t * E := funext fun t => by
    rw [show deriv (fun t : ℝ => (Real.sin t : ℂ) ^ ℓ * E) t = _ from (((dS t).pow ℓ).mul_const E).deriv]
    linear_combination (Real.cos t : ℂ) * E * hn (Real.sin t : ℂ)
  have h1 := ((((dS θ).pow ℓ).const_mul (ℓ : ℂ)).mul (dC θ)).mul_const E
  have hc : (Real.cos θ : ℂ) ^ 2 = 1 - (Real.sin θ : ℂ) ^ 2 := by
    have := Real.sin_sq_add_cos_sq θ
    have h : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
    exact_mod_cast h
  have hθ' : (Real.sin θ : ℂ) ≠ 0 := ofReal_ne_zero.2 hθ
  rw [angOp, e, show deriv (fun t : ℝ => (ℓ : ℂ) * (Real.sin t : ℂ) ^ ℓ * Real.cos t * E) θ = _ from h1.deriv, deriv2_cexp]
  simp only [Pi.pow_apply, E]
  have h2 := hn (Real.sin θ : ℂ)
  push_cast at *
  generalize Complex.sin θ = S at *
  generalize Complex.cos θ = C at *
  generalize S ^ (ℓ - 1) = P₁ at *
  generalize S ^ ℓ = P₀ at *
  generalize cexp (σ * ℓ * I * φ) = e
  field_simp
  linear_combination (C ^ 2 * ℓ * e) * h2 + ℓ ^ 2 * P₀ * e * hc + ℓ ^ 2 * P₀ * e * (I ^ 2 * hs + I_sq)

/-- **DLMF 10.73.4**, separation of variables: `g(kρ)Y(θ, φ)`. -/
theorem dlmf_10_73_4_radial {g g' g'' : ℂ → ℂ} {L : ℂ} (hg : ∀ z ∈ slitPlane, HasDerivAt g (g' z) z)
    (hg' : ∀ z ∈ slitPlane, HasDerivAt g' (g'' z) z)
    (hode : ∀ z ∈ slitPlane, z ^ 2 * g'' z + 2 * z * g' z + (z ^ 2 - L) * g z = 0) {Y : ℝ → ℝ → ℂ} {k : ℝ} (hk : 0 < k) {ρ θ φ : ℝ}
    (hρ : 0 < ρ) (hY : angOp Y θ φ = -L * Y θ φ) :
    sphOp (fun ρ θ φ => g (k * ρ) * Y θ φ) ρ θ φ + k ^ 2 * (g (k * ρ) * Y θ φ) = 0 := by
  have hs (s : ℝ) (hs : 0 < s) : ((k : ℂ) * s) ∈ slitPlane := by
    rw [← ofReal_mul]; exact ofReal_mem_slitPlane (mul_pos hk hs)
  have hl (z : ℂ) : HasDerivAt (fun z : ℂ => (k : ℂ) * z) k z := by simpa using (hasDerivAt_id z).const_mul (k : ℂ)
  set y := Y θ φ
  have h1 (s : ℝ) (h : 0 < s) : HasDerivAt (fun s : ℝ => g (k * s) * y) (g' (k * s) * k * y) s :=
    (((hg _ (hs s h)).comp (s : ℂ) (hl s)).mul_const y).comp_ofReal
  have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) ^ 2 * (g' (k * s) * k * y)) _ ρ :=
    ((hasDerivAt_pow 2 (ρ : ℂ)).mul ((((hg' _ (hs ρ hρ)).comp (ρ : ℂ) (hl ρ)).mul_const (k : ℂ)).mul_const y)).comp_ofReal
  have h3 : (fun s : ℝ => (s : ℂ) ^ 2 * deriv (fun s : ℝ => g (k * s) * y) s) =ᶠ[𝓝 ρ] fun s : ℝ => (s : ℂ) ^ 2 * (g' (k * s) * k * y) := by
    filter_upwards [lt_mem_nhds hρ] with s h
    rw [(h1 s h).deriv]
  have h4 : (fun t : ℝ => (Real.sin t : ℂ) * deriv (fun t => g (k * ρ) * Y t φ) t) =
      fun t : ℝ => g (k * ρ) * (Real.sin t * deriv (fun t => Y t φ) t) := funext fun t => by rw [deriv_const_mul_field]; ring
  have h5 : (deriv fun a => g (k * ρ) * Y θ a) = fun a => g (k * ρ) * deriv (fun a => Y θ a) a :=
    funext fun a => deriv_const_mul_field _
  have ho := hode _ (hs ρ hρ)
  have hρc : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  rw [sphOp, h3.deriv_eq, h2.deriv, h4, h5, deriv_const_mul_field, deriv_const_mul_field]
  rw [angOp] at hY
  simp only [Function.comp_apply]
  have e : ∀ a b : ℂ, 1 / ((ρ : ℂ) ^ 2 * Real.sin θ) * (g (k * ρ) * a) + 1 / ((ρ : ℂ) ^ 2 * Real.sin θ ^ 2) * (g (k * ρ) * b) =
      g (k * ρ) / ρ ^ 2 * (1 / Real.sin θ * a + 1 / Real.sin θ ^ 2 * b) := fun a b => by
    rw [one_div_mul_eq_div, one_div_mul_eq_div, one_div_mul_eq_div, one_div_mul_eq_div, ← div_div, ← div_div]; ring
  rw [add_assoc (1 / (ρ : ℂ) ^ 2 * _), e, hY]
  generalize g (k * ρ) = a at *
  generalize g' (k * ρ) = b at *
  generalize g'' (k * ρ) = d at *
  push_cast
  field_simp
  linear_combination y * ho

/-- **DLMF 10.73.4**: `f = g_ℓ(kρ)Y(θ, φ)`, `g_ℓ = 𝗃_ℓ, 𝗒_ℓ, 𝗁⁽¹⁾_ℓ, 𝗁⁽²⁾_ℓ`, solves the Helmholtz equation in spherical coordinates, for every
`Y` with `(angular part)Y = −ℓ(ℓ + 1)Y`. -/
theorem dlmf_10_73_4 (ℓ : ℕ) {g : ℂ → ℂ} (hg : g ∈ [sphJ ℓ, sphY ℓ, sphH1 ℓ, sphH2 ℓ]) {Y : ℝ → ℝ → ℂ} {k : ℝ}
    (hk : 0 < k) {ρ θ φ : ℝ} (hρ : 0 < ρ) (hY : angOp Y θ φ = -(ℓ * (ℓ + 1)) * Y θ φ) :
    sphOp (fun ρ θ φ => g (k * ρ) * Y θ φ) ρ θ φ + k ^ 2 * (g (k * ρ) * Y θ φ) = 0 := by
  have hs : IsSphBesselSol ℓ g := by
    have h := isSphBesselSol_sph ℓ
    have hg' := hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
    rcases hg' with rfl | rfl | rfl | rfl
    exacts [h.1, h.2.1, h.2.2.1, h.2.2.2]
  have ho : IsOpen ({0}ᶜ : Set ℂ) := isOpen_compl_singleton
  have h0 (z : ℂ) (hz : z ∈ slitPlane) : z ∈ ({0}ᶜ : Set ℂ) := slitPlane_ne_zero hz
  exact dlmf_10_73_4_radial (g' := deriv g) (g'' := deriv (deriv g)) (L := ℓ * (ℓ + 1))
    (fun z hz => (hs.1.differentiableAt (ho.mem_nhds (h0 z hz))).hasDerivAt)
    (fun z hz => ((hs.1.deriv ho).differentiableAt (ho.mem_nhds (h0 z hz))).hasDerivAt)
    (fun z hz => dlmf_10_47_1 ℓ hg (slitPlane_ne_zero hz)) hk hρ hY

end Azurite.DLMF
