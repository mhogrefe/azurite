/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section7

@[expose] public section

/-!
# §8.8: recurrence relations and derivatives

All functions are the continued ones of §8.2(ii) and §8.4: `γ = Γ(a) − Γ(a, z)`
(`incGammaLowerCont`), `γ* = z^{−a}(1 − Γ(a, z)/Γ(a))` (`incGammaStarCont`), and
`Q = Γ(a, z)/Γ(a)` (`incGammaQ`), with Lean's `Γ(−n) = 0`, so that `1/Γ` is the entire function.
`P` is the principal `γ/Γ(a)` (`ℜa > 0`).

* The basic identity is `a/Γ(a + 1) = 1/Γ(a)` for every `a` (`mul_inv_Gamma_add_one`). With
  8.8.2 (`incGammaUpper_add_one`) it gives the `Q`- and `γ*`-recurrences for every `a`, and
  8.8.1 for `a ≠ 0` (at `a = 0` DLMF's `a γ(a, z)` is a limit, `γ(0, z)` being a pole).
* 8.8.7–8.8.12 by induction on `n`.
* 8.8.15–8.8.19: the `n`-th derivatives through `iteratedDeriv_eqOn_of_step` (a sequence of
  functions, each the derivative of the previous one on an open set).
* 8.8.14: `∂_a γ*(a, z)` at `a = 0`, from `1/Γ(a) = a/Γ(a + 1)` (so `(1/Γ)′(0) = 1`) and
  `Γ(0, z) = E₁(z)`.
-/

open Complex Filter Topology Set Finset
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The basic identities -/

/-- `a/Γ(a + 1) = 1/Γ(a)` for every `a` (Lean's `Γ(−n) = 0`). -/
theorem mul_inv_Gamma_add_one (a : ℂ) : a * (Gamma (a + 1))⁻¹ = (Gamma a)⁻¹ := by
  by_cases ha : a = 0
  · subst ha; simp [Complex.Gamma_zero]
  · rw [Complex.Gamma_add_one a ha, mul_inv, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]

theorem cpow_ne_zero_of_ne {z : ℂ} (hz : z ≠ 0) (b : ℂ) : z ^ b ≠ 0 := by
  rw [cpow_def_of_ne_zero hz]; exact Complex.exp_ne_zero _

theorem cpow_add_one' {z : ℂ} (hz : z ≠ 0) (b : ℂ) : z ^ (b + 1) = z ^ b * z := by
  rw [cpow_add _ _ hz, cpow_one]

/-! ### 8.8.1–8.8.6 -/

/-- **DLMF 8.8.1**: `γ(a + 1, z) = a γ(a, z) − z^a e^{−z}`, `a ≠ 0`, `z ∉ (−∞, 0]`. -/
theorem dlmf_8_8_1 {a : ℂ} (ha : a ≠ 0) {z : ℂ} (hz : z ∈ slitPlane) :
    incGammaLowerCont (a + 1) z = a * incGammaLowerCont a z - z ^ a * cexp (-z) := by
  rw [incGammaLowerCont, incGammaLowerCont, Complex.Gamma_add_one a ha,
    incGammaUpper_add_one a hz]
  ring

/-- **DLMF 8.8.1** for the principal `γ`, `ℜa > 0`. -/
theorem dlmf_8_8_1_principal {a : ℂ} (ha : 0 < a.re) {z : ℂ} (hz : z ∈ slitPlane) :
    incGammaLower (a + 1) z = a * incGammaLower a z - z ^ a * cexp (-z) := by
  have ha0 : a ≠ 0 := fun h => by rw [h, zero_re] at ha; exact lt_irrefl _ ha
  have ha1 : 0 < (a + 1).re := by simp; linarith
  rw [← incGammaLowerCont_eq ha hz, ← incGammaLowerCont_eq ha1 hz]
  exact dlmf_8_8_1 ha0 hz

/-- **DLMF 8.8.2**: `Γ(a + 1, z) = a Γ(a, z) + z^a e^{−z}`, every `a`, `z ∉ (−∞, 0]`. -/
theorem dlmf_8_8_2 (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    incGammaUpper (a + 1) z = a * incGammaUpper a z + z ^ a * cexp (-z) :=
  incGammaUpper_add_one a hz

/-- **DLMF 8.8.3** for `w = Γ`: `w(a + 2, z) − (a + 1 + z) w(a + 1, z) + a z w(a, z) = 0`. -/
theorem dlmf_8_8_3_upper (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    incGammaUpper (a + 2) z - (a + 1 + z) * incGammaUpper (a + 1) z +
      a * z * incGammaUpper a z = 0 := by
  have hz0 := slitPlane_ne_zero hz
  have h1 := dlmf_8_8_2 a hz
  have h2 := dlmf_8_8_2 (a + 1) hz
  rw [show a + 1 + 1 = a + 2 by ring, cpow_add_one' hz0] at h2
  linear_combination h2 - z * h1

/-- **DLMF 8.8.3** for `w = γ` (continued), `a ≠ 0, −1`. -/
theorem dlmf_8_8_3_lower {a : ℂ} (ha : a ≠ 0) (ha1 : a + 1 ≠ 0) {z : ℂ} (hz : z ∈ slitPlane) :
    incGammaLowerCont (a + 2) z - (a + 1 + z) * incGammaLowerCont (a + 1) z +
      a * z * incGammaLowerCont a z = 0 := by
  have hz0 := slitPlane_ne_zero hz
  have h1 := dlmf_8_8_1 ha hz
  have h2 := dlmf_8_8_1 ha1 hz
  rw [show a + 1 + 1 = a + 2 by ring, cpow_add_one' hz0] at h2
  linear_combination h2 - z * h1

/-- **DLMF 8.8.6**: `Q(a + 1, z) = Q(a, z) + z^a e^{−z}/Γ(a + 1)`, every `a`. -/
theorem dlmf_8_8_6 (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    incGammaQ (a + 1) z = incGammaQ a z + z ^ a * cexp (-z) / Gamma (a + 1) := by
  rw [incGammaQ, incGammaQ, dlmf_8_8_2 a hz, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ← mul_inv_Gamma_add_one a]
  ring

/-- **DLMF 8.8.4**: `z γ*(a + 1, z) = γ*(a, z) − e^{−z}/Γ(a + 1)`, every `a` (continued `γ*`). -/
theorem dlmf_8_8_4 (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z * incGammaStarCont (a + 1) z = incGammaStarCont a z - cexp (-z) / Gamma (a + 1) := by
  have hz0 := slitPlane_ne_zero hz
  have hQ := dlmf_8_8_6 a hz
  have hza := cpow_ne_zero_of_ne hz0 a
  have h1 : z * z ^ (-(a + 1)) = z ^ (-a) := by
    rw [show -(a + 1) = -a - 1 by ring, cpow_sub _ _ hz0, cpow_one]; field_simp
  have hneg : z ^ (-a) * z ^ a = 1 := by rw [cpow_neg, inv_mul_cancel₀ hza]
  simp only [incGammaStarCont]
  rw [← mul_assoc, h1]
  simp only [incGammaQ, div_eq_mul_inv] at hQ
  rw [hQ]
  linear_combination (-(cexp (-z) * (Gamma (a + 1))⁻¹)) * hneg

/-- **DLMF 8.8.5**: `P(a + 1, z) = P(a, z) − z^a e^{−z}/Γ(a + 1)`, `ℜa > 0`. -/
theorem dlmf_8_8_5 {a : ℂ} (ha : 0 < a.re) {z : ℂ} (hz : z ∈ slitPlane) :
    incGammaP (a + 1) z = incGammaP a z - z ^ a * cexp (-z) / Gamma (a + 1) := by
  have ha1 : 0 < (a + 1).re := by simp; linarith
  have h1 := dlmf_8_2_5 ha hz
  have h2 := dlmf_8_2_5 ha1 hz
  have h3 := dlmf_8_8_6 a hz
  linear_combination h2 - h1 - h3

/-! ### 8.8.7–8.8.12 -/

/-- **DLMF 8.8.7**: `γ(a + n, z) = (a)ₙ γ(a, z) − z^a e^{−z} ∑_{k<n} Γ(a + n)/Γ(a + k + 1) zᵏ`,
`a ≠ 0, −1, …` (continued `γ`). -/
theorem dlmf_8_8_7 {a : ℂ} (ha : ∀ m : ℕ, a ≠ -m) {z : ℂ} (hz : z ∈ slitPlane) (n : ℕ) :
    incGammaLowerCont (a + n) z = (ascPochhammer ℂ n).eval a * incGammaLowerCont a z -
      z ^ a * cexp (-z) * ∑ k ∈ range n, Gamma (a + n) / Gamma (a + k + 1) * z ^ k := by
  have hz0 := slitPlane_ne_zero hz
  induction n with
  | zero => simp
  | succ n ih =>
    have han := add_natCast_ne_zero_of_ne_neg ha n
    have hG : Gamma (a + n + 1) ≠ 0 :=
      Complex.Gamma_ne_zero (fun m h => ha (m + n + 1) (by push_cast; linear_combination h))
    have hGn : Gamma (a + n) ≠ 0 :=
      Complex.Gamma_ne_zero (fun m h => ha (m + n) (by push_cast; linear_combination h))
    rw [show a + ((n + 1 : ℕ) : ℂ) = a + n + 1 by push_cast; ring, dlmf_8_8_1 han hz, ih,
      ascPochhammer_succ_eval, Finset.sum_range_succ, Complex.Gamma_add_one _ han,
      cpow_add _ _ hz0, cpow_natCast]
    have hsum : ∀ k ∈ range n, (a + n) * Gamma (a + n) / Gamma (a + k + 1) * z ^ k =
        (a + n) * (Gamma (a + n) / Gamma (a + k + 1) * z ^ k) := fun k _ => by ring
    rw [Finset.sum_congr rfl hsum, ← Finset.mul_sum]
    have hG' : (a + n) * Gamma (a + n) ≠ 0 := by rwa [← Complex.Gamma_add_one _ han]
    field_simp
    ring

/-- **DLMF 8.8.8**: `γ(a, z) = Γ(a)/Γ(a − n) γ(a − n, z) − z^{a−1} e^{−z}
∑_{k<n} Γ(a)/Γ(a − k) z^{−k}`, `a ≠ 0, −1, …` and `a ≠ 1, …, n` (continued `γ`). -/
theorem dlmf_8_8_8 {a : ℂ} (ha' : ∀ m : ℕ, a ≠ -m) {z : ℂ} (hz : z ∈ slitPlane) (n : ℕ)
    (ha : ∀ k < n, a ≠ (k : ℂ) + 1) :
    incGammaLowerCont a z = Gamma a / Gamma (a - n) * incGammaLowerCont (a - n) z -
      z ^ (a - 1) * cexp (-z) * ∑ k ∈ range n, Gamma a / Gamma (a - k) / z ^ k := by
  have hz0 := slitPlane_ne_zero hz
  have hGa := Complex.Gamma_ne_zero ha'
  induction n with
  | zero => simp [div_self hGa]
  | succ n ih =>
    have hb : a - n - 1 ≠ 0 := fun h => ha n (by omega) (by linear_combination h)
    have h1 := dlmf_8_8_1 hb hz
    rw [show a - n - 1 + 1 = a - n by ring] at h1
    have hinv := mul_inv_Gamma_add_one (a - n - 1)
    rw [show a - n - 1 + 1 = a - n by ring] at hinv
    have hzn : z ^ (a - 1) = z ^ (a - n - 1) * z ^ n := by
      rw [← cpow_natCast, ← cpow_add _ _ hz0]; ring_nf
    have hzn0 : z ^ n ≠ 0 := pow_ne_zero n hz0
    rw [ih (fun k hk => ha k (by omega)), h1, Finset.sum_range_succ,
      show a - ((n + 1 : ℕ) : ℂ) = a - n - 1 by push_cast; ring, hzn]
    simp only [div_eq_mul_inv]
    rw [← hinv]
    field_simp
    ring

/-- **DLMF 8.8.9**: `Γ(a + n, z) = (a)ₙ Γ(a, z) + z^a e^{−z} ∑_{k<n} Γ(a + n)/Γ(a + k + 1) zᵏ`,
`a ≠ 0, −1, …`. -/
theorem dlmf_8_8_9 {a : ℂ} (ha : ∀ m : ℕ, a ≠ -m) {z : ℂ} (hz : z ∈ slitPlane) (n : ℕ) :
    incGammaUpper (a + n) z = (ascPochhammer ℂ n).eval a * incGammaUpper a z +
      z ^ a * cexp (-z) * ∑ k ∈ range n, Gamma (a + n) / Gamma (a + k + 1) * z ^ k := by
  have h7 := dlmf_8_8_7 ha hz n
  have hG := Gamma_add_natCast_eq ha n
  simp only [incGammaLowerCont] at h7
  rw [hG] at h7 ⊢
  linear_combination -h7

/-- **DLMF 8.8.10**: `Γ(a, z) = Γ(a)/Γ(a − n) Γ(a − n, z) + z^{a−1} e^{−z}
∑_{k<n} Γ(a)/Γ(a − k) z^{−k}`, `a ≠ 0, −1, …`. -/
theorem dlmf_8_8_10 {a : ℂ} (ha' : ∀ m : ℕ, a ≠ -m) {z : ℂ} (hz : z ∈ slitPlane) (n : ℕ) :
    incGammaUpper a z = Gamma a / Gamma (a - n) * incGammaUpper (a - n) z +
      z ^ (a - 1) * cexp (-z) * ∑ k ∈ range n, Gamma a / Gamma (a - k) / z ^ k := by
  have hz0 := slitPlane_ne_zero hz
  have hGa := Complex.Gamma_ne_zero ha'
  induction n with
  | zero => simp [div_self hGa]
  | succ n ih =>
    have h1 := dlmf_8_8_2 (a - n - 1) hz
    rw [show a - n - 1 + 1 = a - n by ring] at h1
    have hinv := mul_inv_Gamma_add_one (a - n - 1)
    rw [show a - n - 1 + 1 = a - n by ring] at hinv
    have hzn : z ^ (a - 1) = z ^ (a - n - 1) * z ^ n := by
      rw [← cpow_natCast, ← cpow_add _ _ hz0]; ring_nf
    have hzn0 : z ^ n ≠ 0 := pow_ne_zero n hz0
    rw [ih, h1, Finset.sum_range_succ,
      show a - ((n + 1 : ℕ) : ℂ) = a - n - 1 by push_cast; ring, hzn]
    simp only [div_eq_mul_inv]
    rw [← hinv]
    field_simp
    ring

/-- **DLMF 8.8.12**: `Q(a + n, z) = Q(a, z) + z^a e^{−z} ∑_{k<n} zᵏ/Γ(a + k + 1)`, every `a`. -/
theorem dlmf_8_8_12 (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) (n : ℕ) :
    incGammaQ (a + n) z = incGammaQ a z +
      z ^ a * cexp (-z) * ∑ k ∈ range n, z ^ k / Gamma (a + k + 1) := by
  have hz0 := slitPlane_ne_zero hz
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a + ((n + 1 : ℕ) : ℂ) = a + n + 1 by push_cast; ring, dlmf_8_8_6 _ hz, ih,
      Finset.sum_range_succ, cpow_add _ _ hz0, cpow_natCast]
    ring

/-- **DLMF 8.8.11**: `P(a + n, z) = P(a, z) − z^a e^{−z} ∑_{k<n} zᵏ/Γ(a + k + 1)`, `ℜa > 0`. -/
theorem dlmf_8_8_11 {a : ℂ} (ha : 0 < a.re) {z : ℂ} (hz : z ∈ slitPlane) (n : ℕ) :
    incGammaP (a + n) z = incGammaP a z -
      z ^ a * cexp (-z) * ∑ k ∈ range n, z ^ k / Gamma (a + k + 1) := by
  have han : 0 < (a + n).re := by simp; positivity
  have h1 := dlmf_8_2_5 ha hz
  have h2 := dlmf_8_2_5 han hz
  have h3 := dlmf_8_8_12 a hz n
  linear_combination h2 - h1 - h3

/-! ### 8.8.13 and 8.8.14 -/

/-- **DLMF 8.8.13**: `dγ/dz = −dΓ/dz = z^{a−1} e^{−z}`, every `a`, `z ∉ (−∞, 0]` (continued
`γ`). -/
theorem dlmf_8_8_13 (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (fun w => incGammaLowerCont a w) z = -deriv (fun w => incGammaUpper a w) z ∧
      -deriv (fun w => incGammaUpper a w) z = z ^ (a - 1) * cexp (-z) := by
  have hU := hasDerivAt_incGammaUpper a hz
  have hL : HasDerivAt (fun w => incGammaLowerCont a w) (z ^ (a - 1) * cexp (-z)) z := by
    show HasDerivAt (fun w => Gamma a - incGammaUpper a w) _ z
    simpa using hU.const_sub (Gamma a)
  rw [hL.deriv, hU.deriv, neg_neg]
  exact ⟨rfl, rfl⟩

/-- `(1/Γ)′(0) = 1`, from `1/Γ(a) = a/Γ(a + 1)`. -/
theorem hasDerivAt_inv_Gamma_zero : HasDerivAt (fun a : ℂ => (Gamma a)⁻¹) 1 0 := by
  have h1 : HasDerivAt (fun a : ℂ => (Gamma (a + 1))⁻¹)
      (deriv (fun a : ℂ => (Gamma (a + 1))⁻¹) 0) 0 :=
    ((differentiable_one_div_Gamma.comp (differentiable_id.add_const 1)) 0).hasDerivAt
  have h2 := (hasDerivAt_id (0 : ℂ)).mul h1
  simp only [id, zero_add, Complex.Gamma_one, inv_one, one_mul, zero_mul, add_zero] at h2
  exact h2.congr_of_eventuallyEq (Eventually.of_forall fun a => (mul_inv_Gamma_add_one a).symm)

/-- **DLMF 8.8.14**: `∂γ*(a, z)/∂a` at `a = 0` is `−E₁(z) − ln z`, `z ∉ (−∞, 0]` (continued
`γ*`). -/
theorem dlmf_8_8_14 {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun a => incGammaStarCont a z) (-expIntE₁ z - Complex.log z) 0 := by
  have hz0 := slitPlane_ne_zero hz
  have hpow : HasDerivAt (fun a : ℂ => z ^ (-a)) (z ^ (-(0 : ℂ)) * Complex.log z * (-1)) 0 :=
    ((hasDerivAt_id (0 : ℂ)).neg).const_cpow (Or.inl hz0)
  have hU := ((differentiable_incGammaUpper_param hz) 0).hasDerivAt
  have hprod := hU.mul hasDerivAt_inv_Gamma_zero
  have h := hpow.mul ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub hprod)
  convert h using 1
  · funext a; simp [incGammaStarCont]
  · simp only [Pi.sub_apply, Pi.mul_apply, neg_zero, cpow_zero, Complex.Gamma_zero, inv_zero,
      mul_zero, sub_zero]
    rw [dlmf_6_11_1]; ring

/-! ### 8.8.15–8.8.19: `n`-th derivatives -/

/-- A sequence of functions, each the derivative of the previous one on an open set, gives the
iterated derivatives there. -/
theorem iteratedDeriv_eqOn_of_step {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} {g : ℕ → ℂ → ℂ}
    (h0 : EqOn f (g 0) U) (hstep : ∀ n, ∀ z ∈ U, HasDerivAt (g n) (g (n + 1) z) z) :
    ∀ n, EqOn (iteratedDeriv n f) (g n) U := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n f =ᶠ[𝓝 z] g n :=
      eventually_of_mem (hU.mem_nhds hz) fun w hw => ih hw
    rw [hev.deriv_eq]
    exact (hstep n z hz).deriv

theorem hasDerivAt_incGammaLowerCont (b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => incGammaLowerCont b w) (z ^ (b - 1) * cexp (-z)) z := by
  show HasDerivAt (fun w => Gamma b - incGammaUpper b w) _ z
  simpa using (hasDerivAt_incGammaUpper b hz).const_sub (Gamma b)

/-- `d/dz (z^{−b} w(b, z)) = −z^{−b−1} w(b + 1, z)` for `w = Γ`, every `b`. -/
theorem hasDerivAt_cpow_neg_mul_upper (b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => w ^ (-b) * incGammaUpper b w)
      (-(z ^ (-b - 1) * incGammaUpper (b + 1) z)) z := by
  have hz0 := slitPlane_ne_zero hz
  have h1 := ((hasDerivAt_id z).cpow_const (c := -b) hz).mul (hasDerivAt_incGammaUpper b hz)
  refine h1.congr_deriv ?_
  simp only [id]
  rw [dlmf_8_8_2 b hz]
  have e : z ^ (-b) * z ^ (b - 1) = z ^ (-b - 1) * z ^ b := by
    rw [← cpow_add _ _ hz0, ← cpow_add _ _ hz0]; ring_nf
  linear_combination (-cexp (-z)) * e

/-- `d/dz (z^{−b} γ(b, z)) = −z^{−b−1} γ(b + 1, z)`, `b ≠ 0`. -/
theorem hasDerivAt_cpow_neg_mul_lower {b : ℂ} (hb : b ≠ 0) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => w ^ (-b) * incGammaLowerCont b w)
      (-(z ^ (-b - 1) * incGammaLowerCont (b + 1) z)) z := by
  have hz0 := slitPlane_ne_zero hz
  have h1 := ((hasDerivAt_id z).cpow_const (c := -b) hz).mul (hasDerivAt_incGammaLowerCont b hz)
  refine h1.congr_deriv ?_
  simp only [id]
  rw [dlmf_8_8_1 hb hz]
  have e : z ^ (-b) * z ^ (b - 1) = z ^ (-b - 1) * z ^ b := by
    rw [← cpow_add _ _ hz0, ← cpow_add _ _ hz0]; ring_nf
  linear_combination cexp (-z) * e

/-- **DLMF 8.8.15**: `dⁿ/dzⁿ (z^{−a} γ(a, z)) = (−1)ⁿ z^{−a−n} γ(a + n, z)`, `a ≠ 0, −1, …`,
`z ∉ (−∞, 0]` (continued `γ`). -/
theorem dlmf_8_8_15 {a : ℂ} (ha : ∀ m : ℕ, a ≠ -m) (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    iteratedDeriv n (fun w => w ^ (-a) * incGammaLowerCont a w) z =
      (-1) ^ n * z ^ (-a - n) * incGammaLowerCont (a + n) z := by
  refine iteratedDeriv_eqOn_of_step isOpen_slitPlane (g := fun n w =>
    (-1) ^ n * w ^ (-a - n) * incGammaLowerCont (a + n) w) (fun w _ => by simp) ?_ n hz
  intro k w hw
  have h := (hasDerivAt_cpow_neg_mul_lower (add_natCast_ne_zero_of_ne_neg ha k) hw).const_mul
    ((-1 : ℂ) ^ k)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)).congr_deriv ?_
  · rw [show -a - (k : ℂ) = -(a + k) by ring]; ring
  · rw [show a + ((k + 1 : ℕ) : ℂ) = a + k + 1 by push_cast; ring,
      show -a - ((k + 1 : ℕ) : ℂ) = -(a + k) - 1 by push_cast; ring, pow_succ]
    ring

/-- **DLMF 8.8.16**: `dⁿ/dzⁿ (z^{−a} Γ(a, z)) = (−1)ⁿ z^{−a−n} Γ(a + n, z)`, every `a`,
`z ∉ (−∞, 0]`. -/
theorem dlmf_8_8_16 (a : ℂ) (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    iteratedDeriv n (fun w => w ^ (-a) * incGammaUpper a w) z =
      (-1) ^ n * z ^ (-a - n) * incGammaUpper (a + n) z := by
  refine iteratedDeriv_eqOn_of_step isOpen_slitPlane (g := fun n w =>
    (-1) ^ n * w ^ (-a - n) * incGammaUpper (a + n) w) (fun w _ => by simp) ?_ n hz
  intro k w hw
  have h := (hasDerivAt_cpow_neg_mul_upper (a + k) hw).const_mul ((-1 : ℂ) ^ k)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)).congr_deriv ?_
  · rw [show -a - (k : ℂ) = -(a + k) by ring]; ring
  · rw [show a + ((k + 1 : ℕ) : ℂ) = a + k + 1 by push_cast; ring,
      show -a - ((k + 1 : ℕ) : ℂ) = -(a + k) - 1 by push_cast; ring, pow_succ]
    ring

/-- **DLMF 8.8.19**: `dⁿ/dzⁿ (e^z Γ(a, z)) = (−1)ⁿ (1 − a)ₙ e^z Γ(a − n, z)`, every `a`,
`z ∉ (−∞, 0]`. -/
theorem dlmf_8_8_19 (a : ℂ) (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    iteratedDeriv n (fun w => cexp w * incGammaUpper a w) z =
      (-1) ^ n * (ascPochhammer ℂ n).eval (1 - a) * cexp z * incGammaUpper (a - n) z := by
  refine iteratedDeriv_eqOn_of_step isOpen_slitPlane (g := fun n w =>
    (-1) ^ n * (ascPochhammer ℂ n).eval (1 - a) * cexp w * incGammaUpper (a - n) w)
    (fun w _ => by simp) ?_ n hz
  intro k w hw
  have hw0 := slitPlane_ne_zero hw
  have h := ((Complex.hasDerivAt_exp w).mul (hasDerivAt_incGammaUpper (a - k) hw)).const_mul
    ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (1 - a))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun v => by
    simp only [Pi.mul_apply]; ring)) |>.congr_deriv ?_
  have h2 := dlmf_8_8_2 (a - k - 1) hw
  rw [show a - k - 1 + 1 = a - k by ring] at h2
  rw [show a - ((k + 1 : ℕ) : ℂ) = a - k - 1 by push_cast; ring, ascPochhammer_succ_eval, h2,
    pow_succ]
  ring

/-- **DLMF 8.8.17**: `dⁿ/dzⁿ (e^z γ(a, z)) = (−1)ⁿ (1 − a)ₙ e^z γ(a − n, z)`, `a ≠ 1, 2, …`,
`z ∉ (−∞, 0]` (continued `γ`). -/
theorem dlmf_8_8_17 {a : ℂ} (ha : ∀ m : ℕ, a ≠ (m : ℂ) + 1) (n : ℕ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    iteratedDeriv n (fun w => cexp w * incGammaLowerCont a w) z =
      (-1) ^ n * (ascPochhammer ℂ n).eval (1 - a) * cexp z * incGammaLowerCont (a - n) z := by
  refine iteratedDeriv_eqOn_of_step isOpen_slitPlane (g := fun n w =>
    (-1) ^ n * (ascPochhammer ℂ n).eval (1 - a) * cexp w * incGammaLowerCont (a - n) w)
    (fun w _ => by simp) ?_ n hz
  intro k w hw
  have hw0 := slitPlane_ne_zero hw
  have h := ((Complex.hasDerivAt_exp w).mul (hasDerivAt_incGammaLowerCont (a - k) hw)).const_mul
    ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (1 - a))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun v => by
    simp only [Pi.mul_apply]; ring)) |>.congr_deriv ?_
  have hb : a - k - 1 ≠ 0 := fun h0 => ha k (by linear_combination h0)
  have h2 := dlmf_8_8_1 hb hw
  rw [show a - k - 1 + 1 = a - k by ring] at h2
  rw [show a - ((k + 1 : ℕ) : ℂ) = a - k - 1 by push_cast; ring, ascPochhammer_succ_eval, h2,
    pow_succ]
  ring

/-- `z^b γ*(b, z) = 1 − Q(b, z)` (continued `γ*`), `z ≠ 0`. -/
theorem cpow_mul_incGammaStarCont {z : ℂ} (hz0 : z ≠ 0) (b : ℂ) :
    z ^ b * incGammaStarCont b z = 1 - incGammaQ b z := by
  have hzb := cpow_ne_zero_of_ne hz0 b
  rw [incGammaStarCont, incGammaQ, ← mul_assoc, cpow_neg, mul_inv_cancel₀ hzb, one_mul,
    div_eq_mul_inv]

/-- **DLMF 8.8.18**: `dⁿ/dzⁿ (z^a e^z γ*(a, z)) = z^{a−n} e^z γ*(a − n, z)`, every `a`,
`z ∉ (−∞, 0]` (continued `γ*`). -/
theorem dlmf_8_8_18 (a : ℂ) (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    iteratedDeriv n (fun w => w ^ a * cexp w * incGammaStarCont a w) z =
      z ^ (a - n) * cexp z * incGammaStarCont (a - n) z := by
  have hz0 := slitPlane_ne_zero hz
  have hmain := iteratedDeriv_eqOn_of_step isOpen_slitPlane
    (f := fun w => w ^ a * cexp w * incGammaStarCont a w)
    (g := fun n w => cexp w * (1 - incGammaQ (a - n) w))
    (fun w hw => by
      simp only [CharP.cast_eq_zero, sub_zero]
      rw [mul_right_comm, cpow_mul_incGammaStarCont (slitPlane_ne_zero hw)]; ring) ?_ n hz
  · rw [hmain]
    simp only
    rw [mul_right_comm, cpow_mul_incGammaStarCont hz0]
    ring
  intro k w hw
  have hQ : HasDerivAt (fun v => incGammaQ (a - k) v)
      (-(w ^ (a - k - 1) * cexp (-w)) / Gamma (a - k)) w :=
    (hasDerivAt_incGammaUpper (a - k) hw).div_const _
  have h := (Complex.hasDerivAt_exp w).mul ((hasDerivAt_const w (1 : ℂ)).sub hQ)
  refine h.congr_deriv ?_
  have h6 := dlmf_8_8_6 (a - k - 1) hw
  rw [show a - k - 1 + 1 = a - k by ring] at h6
  simp only [Pi.sub_apply]
  rw [show a - ((k + 1 : ℕ) : ℂ) = a - k - 1 by push_cast; ring, h6]
  simp only [div_eq_mul_inv]
  ring

end Azurite.DLMF
