/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section9
public import Azurite.Texts.DLMF.Chapter8.Section11Tricomi
public import Azurite.Texts.DLMF.Chapter8.Section12T
public import Azurite.Texts.DLMF.Chapter6.Section6
public import Azurite.Texts.DLMF.Chapter2.Section11Expint

@[expose] public section

/-!
# DLMF §8.19: the generalized exponential integral `E_p(z)`

`genExpIntE p z = z^{p−1} Γ(1 − p, z)` (8.19.1, defined in `Section4.lean`), principal values.

* 8.19.2 (`dlmf_8_19_2`), 8.19.3 (`dlmf_8_19_3`, `ℜz > 0`): integral representations.
* 8.19.5 (`dlmf_8_19_5`), 8.19.7 (`dlmf_8_19_7`, by induction with 8.19.12).
* 8.19.9 (`dlmf_8_19_9`, from 8.19.7 and 6.6.3), 8.19.10–8.19.11 (`dlmf_8_19_10`, `dlmf_8_19_11`,
  from 8.7.3).
* 8.19.12 (`dlmf_8_19_12`), 8.19.13 (`dlmf_8_19_13`), 8.19.14 (`dlmf_8_19_14`).
* 8.19.17 (`dlmf_8_19_17`, real `p > 0`, from 8.9.2).
* 8.19.18 for every `m ∈ ℤ` (`dlmf_8_19_18_int`, `p ∉ ℤ`), on the Riemann surface `genExpInt`
  of §2.11(ii), where `m = 1` is `dlmf_8_19_18`.
-/

open Complex Filter Topology Set Finset MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-- **DLMF 8.19.1**: `E_p(z) = z^{p−1} Γ(1 − p, z)`. -/
theorem dlmf_8_19_1 (p z : ℂ) : genExpIntE p z = z ^ (p - 1) * incGammaUpper (1 - p) z := rfl

/-- **DLMF 8.19.2**: `E_p(z) = z^{p−1} ∫_z^∞ e^{−t} t^{−p} dt` (along the ray `z + s`, `s ≥ 0`). -/
theorem dlmf_8_19_2 (p z : ℂ) :
    genExpIntE p z = z ^ (p - 1) * ∫ s in Ioi (0 : ℝ), cexp (-(z + s)) / (z + s) ^ p := by
  rw [genExpIntE, incGammaUpper]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  rw [show (1 : ℂ) - p - 1 = -p by ring, cpow_neg]
  ring

theorem integral_Ioi_comp_add_right_complex (f : ℝ → ℂ) (a d : ℝ) :
    ∫ x in Ioi a, f (x + d) = ∫ x in Ioi (a + d), f x := by
  have h := (measurePreserving_add_right volume d).setIntegral_preimage_emb
    (MeasurableEquiv.addRight d).measurableEmbedding f (Ioi (a + d))
  rw [preimage_add_const_Ioi, add_sub_cancel_right] at h
  exact h

theorem cpow_sub_one_mul_cpow_one_sub {z : ℂ} (hz : z ≠ 0) (p : ℂ) :
    z ^ (p - 1) * z ^ (1 - p) = 1 := by
  rw [← cpow_add _ _ hz]; simp

/-- **DLMF 8.19.3**: `E_p(z) = ∫_1^∞ e^{−zt} t^{−p} dt`, `ℜz > 0`. -/
theorem dlmf_8_19_3 (p : ℂ) {z : ℂ} (hz : 0 < z.re) :
    genExpIntE p z = ∫ t in Ioi (1 : ℝ), cexp (-(z * t)) / (t : ℂ) ^ p := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  rw [genExpIntE, dlmf_8_6_5 (1 - p) hz, ← mul_assoc, ← mul_assoc,
    cpow_sub_one_mul_cpow_one_sub hz0, one_mul, ← integral_const_mul]
  have h := integral_Ioi_comp_add_right_complex (fun t : ℝ => cexp (-(z * t)) / (t : ℂ) ^ p) 0 1
  rw [zero_add] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [show (1 : ℂ) - (1 - p) = p by ring, show ((1 + t : ℝ) : ℂ) = ((t + 1 : ℝ) : ℂ) by
    rw [add_comm], show -(z * ((t + 1 : ℝ) : ℂ)) = -z + -(z * t) by push_cast; ring,
    Complex.exp_add]
  ring

/-- **DLMF 8.19.5**: `E₀(z) = z⁻¹ e^{−z}`. -/
theorem dlmf_8_19_5 (z : ℂ) : genExpIntE 0 z = z⁻¹ * cexp (-z) := by
  rw [genExpIntE, zero_sub, cpow_neg_one, sub_zero, incGammaUpper_one_left]

/-- **DLMF 8.19.12**: `p E_{p+1}(z) + z E_p(z) = e^{−z}`. -/
theorem dlmf_8_19_12 (p : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    p * genExpIntE (p + 1) z + z * genExpIntE p z = cexp (-z) := by
  have hz0 := slitPlane_ne_zero hz
  have h := incGammaUpper_add_one (-p) hz
  rw [show -p + 1 = 1 - p by ring] at h
  rw [genExpIntE, genExpIntE, show p + 1 - 1 = p by ring, show 1 - (p + 1) = -p by ring, h,
    cpow_sub _ _ hz0, cpow_one]
  have hc : z ^ p * z ^ (-p) = 1 := by rw [← cpow_add _ _ hz0]; simp
  field_simp
  linear_combination cexp (-z) * hc

/-- **DLMF 8.19.13**: `dE_p(z)/dz = −E_{p−1}(z)`. -/
theorem dlmf_8_19_13 (p : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => genExpIntE p w) (-genExpIntE (p - 1) z) z := by
  have hz0 := slitPlane_ne_zero hz
  have h1 : HasDerivAt (fun w : ℂ => w ^ (p - 1)) ((p - 1) * z ^ (p - 1 - 1)) z := by
    simpa using (hasDerivAt_id z).cpow_const (c := p - 1) hz
  have h := h1.mul (hasDerivAt_incGammaUpper (1 - p) hz)
  refine h.congr_deriv ?_
  have hrec := incGammaUpper_add_one (1 - p) hz
  rw [genExpIntE, show 1 - (p - 1) = 1 - p + 1 by ring, hrec]
  have e1 : z ^ (p - 1) = z ^ (p - 1 - 1) * z := by
    conv_lhs => rw [show p - 1 = p - 1 - 1 + 1 by ring, cpow_add _ _ hz0, cpow_one]
  have e2 : z ^ (1 - p) = z ^ (1 - p - 1) * z := by
    conv_lhs => rw [show 1 - p = 1 - p - 1 + 1 by ring, cpow_add _ _ hz0, cpow_one]
  rw [e1, e2]
  ring

/-- **DLMF 8.19.14**: `d(e^z E_p(z))/dz = e^z E_p(z)(1 + (p − 1)/z) − 1/z`. -/
theorem dlmf_8_19_14 (p : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => cexp w * genExpIntE p w)
      (cexp z * genExpIntE p z * (1 + (p - 1) / z) - 1 / z) z := by
  have hz0 := slitPlane_ne_zero hz
  have h := (Complex.hasDerivAt_exp z).mul (dlmf_8_19_13 p hz)
  refine h.congr_deriv ?_
  have hrec := dlmf_8_19_12 (p - 1) hz
  rw [sub_add_cancel] at hrec
  have he : cexp z * cexp (-z) = 1 := by rw [← Complex.exp_add]; simp
  have hE : genExpIntE (p - 1) z = (cexp (-z) - (p - 1) * genExpIntE p z) / z := by
    rw [eq_div_iff hz0]; linear_combination hrec
  rw [hE]
  linear_combination (-1 / z) * he

/-- **DLMF 8.19.7** (with `n + 1` for `n`):
`E_{n+1}(z) = ((−z)ⁿ/n!) E₁(z) + (e^{−z}/n!) ∑_{k=0}^{n−1} (n − k − 1)! (−z)ᵏ`. -/
theorem dlmf_8_19_7 (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    genExpIntE (n + 1) z = (-z) ^ n / n ! * expIntE₁ z +
      cexp (-z) / n ! * ∑ k ∈ range n, ((n - k - 1)! : ℂ) * (-z) ^ k := by
  induction n with
  | zero =>
    simp [genExpIntE, dlmf_8_4_4]
  | succ n ih =>
    have hrec := dlmf_8_19_12 ((n : ℂ) + 1) hz
    have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hf : ((n ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    have hS : ∑ k ∈ range (n + 1), (((n + 1 - k - 1)! : ℕ) : ℂ) * (-z) ^ k =
        (n ! : ℂ) + -z * ∑ k ∈ range n, (((n - k - 1)! : ℕ) : ℂ) * (-z) ^ k := by
      rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [show n + 1 - (k + 1) - 1 = n - k - 1 by omega, pow_succ]; ring
    rw [ih] at hrec
    rw [hS, Nat.factorial_succ]
    push_cast
    refine mul_left_cancel₀ hn ?_
    have h3 : ((n : ℂ) + 1) * genExpIntE (n + 1 + 1) z = cexp (-z) - z * ((-z) ^ n / n ! *
        expIntE₁ z + cexp (-z) / n ! * ∑ k ∈ range n, ((n - k - 1)! : ℂ) * (-z) ^ k) := by
      linear_combination hrec
    rw [h3]
    field_simp
    ring

/-- **DLMF 8.19.9** (with `n + 1` for `n`): `E_{n+1}(z) = ((−1)^{n+1} zⁿ/n!) ln z +
(e^{−z}/n!) ∑_{k=0}^{n−1} (−z)ᵏ Γ(n − k) + (e^{−z}(−z)ⁿ/n!) ∑_{k=0}^∞ (zᵏ/k!) ψ(k + 1)`. -/
theorem dlmf_8_19_9 (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    genExpIntE (n + 1) z = (-1) ^ (n + 1) * z ^ n / n ! * log z +
      cexp (-z) / n ! * ∑ k ∈ range n, (-z) ^ k * Gamma ((n : ℂ) - k) +
      cexp (-z) * (-z) ^ n / n ! * ∑' k : ℕ, z ^ k / (k ! : ℂ) * digamma (k + 1) := by
  have h3 := (dlmf_6_6_3 hz).tsum_eq
  rw [tsum_mul_left] at h3
  have hE : expIntE₁ z = cexp (-z) * ∑' k : ℕ, z ^ k / (k ! : ℂ) * digamma (k + 1) - log z := by
    rw [h3]; ring
  have hsum : ∑ k ∈ range n, (-z) ^ k * Gamma ((n : ℂ) - k) =
      ∑ k ∈ range n, ((n - k - 1)! : ℂ) * (-z) ^ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    have : (n : ℂ) - k = ((n - k - 1 : ℕ) : ℂ) + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hk'.le]; push_cast; ring
    rw [this, Complex.Gamma_nat_eq_factorial, mul_comm]
  rw [dlmf_8_19_7 n hz, hsum, hE]
  ring

/-- **DLMF 8.19.10**: `E_p(z) = z^{p−1} Γ(1 − p) − ∑_{k=0}^∞ (−z)ᵏ/(k!(1 − p + k))`
(`p ≠ 1, 2, 3, …`). -/
theorem dlmf_8_19_10 {p : ℂ} (hp : ∀ n : ℕ, p ≠ n + 1) {z : ℂ} (hz : z ∈ slitPlane) :
    genExpIntE p z = z ^ (p - 1) * Gamma (1 - p) -
      ∑' k : ℕ, (-z) ^ k / (k ! * (1 - p + k)) := by
  have hz0 := slitPlane_ne_zero hz
  have ha : ∀ n : ℕ, (1 : ℂ) - p ≠ -n := fun n h => hp n (by linear_combination -h)
  rw [genExpIntE, (dlmf_8_7_3 ha hz).1, mul_sub, ← tsum_mul_left]
  congr 2
  funext k
  have hc := cpow_sub_one_mul_cpow_one_sub hz0 p
  rw [cpow_add _ _ hz0, cpow_natCast, neg_pow z k]
  linear_combination ((-1 : ℂ) ^ k * z ^ k / (k ! * (1 - p + k))) * hc

/-- **DLMF 8.19.11**: `E_p(z) = Γ(1 − p)(z^{p−1} − e^{−z} ∑_{k=0}^∞ zᵏ/Γ(2 − p + k))`
(`p ≠ 1, 2, 3, …`). -/
theorem dlmf_8_19_11 {p : ℂ} (hp : ∀ n : ℕ, p ≠ n + 1) {z : ℂ} (hz : z ∈ slitPlane) :
    genExpIntE p z = Gamma (1 - p) *
      (z ^ (p - 1) - cexp (-z) * ∑' k : ℕ, z ^ k / Gamma (2 - p + k)) := by
  have hz0 := slitPlane_ne_zero hz
  have ha : ∀ n : ℕ, (1 : ℂ) - p ≠ -n := fun n h => hp n (by linear_combination -h)
  have hs : ∑' k : ℕ, z ^ k / Gamma (1 - p + k + 1) = ∑' k : ℕ, z ^ k / Gamma (2 - p + k) := by
    congr 1; funext k; rw [show (1 : ℂ) - p + k + 1 = 2 - p + k by ring]
  rw [genExpIntE, (dlmf_8_7_3 ha hz).2, hs]
  have hc := cpow_sub_one_mul_cpow_one_sub hz0 p
  linear_combination (-(Gamma (1 - p) * cexp (-z) * ∑' k : ℕ, z ^ k / Gamma (2 - p + k))) * hc

/-- **DLMF 8.19.17**: `E_p(z) = e^{−z}(1/(z + p/(1 + 1/(z + (p + 1)/(1 + 2/(z + ⋯))))))`,
`|ph z| < π`, for real `p > 0` (the continued fraction of 8.9.2, in the equivalent form
`incGammaCFa`, `incGammaCFb` with partial numerators divided by `z`). -/
theorem dlmf_8_19_17 {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : z ∈ slitPlane) :
    (∀ n, CfNonzero (incGammaCFa (1 - p) z) incGammaCFb n 0) ∧
      CfConverges (incGammaCFa (1 - p) z) incGammaCFb (cexp z * genExpIntE p z) := by
  obtain ⟨h1, h2⟩ := dlmf_8_9_2 (a := 1 - p) (by linarith) hz
  refine ⟨h1, ?_⟩
  have e : z ^ (-(((1 - p : ℝ)) : ℂ)) * cexp z * incGammaUpper ((1 - p : ℝ) : ℂ) z =
      cexp z * genExpIntE p z := by
    rw [genExpIntE, show -(((1 - p : ℝ)) : ℂ) = (p : ℂ) - 1 by push_cast; ring,
      show (((1 - p : ℝ)) : ℂ) = 1 - (p : ℂ) by push_cast; ring]
    ring
  rwa [e] at h2

/-! ### 8.19.18: the other branches -/

theorem genExpInt_eq_incGammaUpperW (p w : ℂ) :
    genExpInt p w = cexp ((p - 1) * w) * incGammaUpperW (1 - p) w := by
  rw [genExpInt, incGammaUpperW, sub_sub_cancel]

/-- On the principal sheet, `genExpInt` (§2.11(ii), `z = e^w`) is the principal value. -/
theorem genExpInt_log' (p : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    genExpInt p (log z) = genExpIntE p z := by
  rw [genExpInt_eq_incGammaUpperW, genExpIntE, incGammaUpperW_log _ hz,
    cpow_def_of_ne_zero (slitPlane_ne_zero hz), mul_comm (p - 1)]

/-- **DLMF 8.2.9** on the Riemann surface, for every `a` that is not a pole of `Γ`. -/
theorem incGammaUpperW_add_two_pi_int {b : ℂ} (hb : ∀ n : ℕ, b ≠ -n) (w : ℂ) (m : ℤ) :
    incGammaUpperW b (w + 2 * π * m * I) =
      cexp (2 * π * m * I * b) * incGammaUpperW b w + (1 - cexp (2 * π * m * I * b)) * Gamma b := by
  have hG := Complex.Gamma_ne_zero hb
  have hT : ∀ m : ℤ, 1 - incGammaUpperW b (w + 2 * π * m * I) * (Gamma b)⁻¹ =
      cexp (2 * π * m * I * b) * (1 - incGammaUpperW b w * (Gamma b)⁻¹) := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have h := one_sub_incGammaUpperW_add_two_pi_I b (w + 2 * π * (k : ℤ) * I)
      rw [ih] at h
      rw [show w + 2 * π * ((k + 1 : ℤ) : ℂ) * I = w + 2 * π * ((k : ℤ) : ℂ) * I + 2 * π * I by
        push_cast; ring, h, show 2 * π * ((k + 1 : ℤ) : ℂ) * I * b =
        2 * π * I * b + 2 * π * ((k : ℤ) : ℂ) * I * b by push_cast; ring, Complex.exp_add]
      ring
    | pred k ih =>
      have h := one_sub_incGammaUpperW_add_two_pi_I b (w + 2 * π * ((-(k : ℤ) - 1 : ℤ) : ℂ) * I)
      rw [show w + 2 * π * ((-(k : ℤ) - 1 : ℤ) : ℂ) * I + 2 * π * I =
        w + 2 * π * ((-(k : ℤ) : ℤ) : ℂ) * I by push_cast; ring, ih] at h
      have he : cexp (2 * π * ((-(k : ℤ) : ℤ) : ℂ) * I * b) =
          cexp (2 * π * I * b) * cexp (2 * π * ((-(k : ℤ) - 1 : ℤ) : ℂ) * I * b) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [he, mul_assoc] at h
      exact (mul_left_cancel₀ (Complex.exp_ne_zero _) h).symm
  have h := hT m
  field_simp at h
  linear_combination -h

/-- **DLMF 8.19.18**: `E_p(ze^{2mπi}) = (2πi e^{mpπi}/Γ(p)) (sin(mpπ)/sin(pπ)) z^{p−1} + E_p(z)`,
`m ∈ ℤ`, on the Riemann surface (`z = e^w`, `genExpInt` of §2.11(ii)), for `p ∉ ℤ`. The case
`m = 1` for every `p` is `dlmf_8_19_18`. -/
theorem dlmf_8_19_18_int {p : ℂ} (hp : ∀ n : ℤ, p ≠ n) (w : ℂ) (m : ℤ) :
    genExpInt p (w + 2 * π * m * I) =
      2 * π * I * cexp (m * p * π * I) / Gamma p * (Complex.sin (m * p * π) /
        Complex.sin (p * π)) * cexp ((p - 1) * w) + genExpInt p w := by
  have hb : ∀ n : ℕ, (1 : ℂ) - p ≠ -n := fun n h =>
    hp (n + 1) (by push_cast; linear_combination -h)
  have hΓ : Gamma p ≠ 0 := Complex.Gamma_ne_zero fun n h => hp (-n) (by push_cast; exact h)
  have hsin : Complex.sin (p * π) ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact hp k (mul_right_cancel₀ hπ hk)
  have hrefl := Complex.Gamma_mul_Gamma_one_sub p
  rw [mul_comm (π : ℂ) p] at hrefl
  have hΓ1 : Gamma (1 - p) = π / (Gamma p * Complex.sin (p * π)) := by
    rw [eq_div_iff (mul_ne_zero hΓ hsin)]
    rw [eq_div_iff hsin] at hrefl
    linear_combination hrefl
  have hone := cexp_two_pi_mul_I_int m
  obtain ⟨e, he⟩ : ∃ e, e = cexp (m * p * π * I) := ⟨_, rfl⟩
  have he0 : e ≠ 0 := by rw [he]; exact Complex.exp_ne_zero _
  have hsm : Complex.sin (m * p * π) = (e⁻¹ - e) * I / 2 := by
    rw [Complex.sin, he, ← Complex.exp_neg]; ring_nf
  have hA : cexp (2 * π * m * I * (1 - p)) = (e ^ 2)⁻¹ := by
    rw [show 2 * π * (m : ℂ) * I * (1 - p) = 2 * π * m * I + -(2 * (m * p * π * I)) by ring,
      Complex.exp_add, hone, one_mul, Complex.exp_neg, he, ← Complex.exp_natCast_mul]
    norm_num
  have hB : cexp ((p - 1) * (w + 2 * π * m * I)) = cexp ((p - 1) * w) * e ^ 2 := by
    rw [show (p - 1) * (w + 2 * π * (m : ℂ) * I) =
      (p - 1) * w + (2 * (m * p * π * I) + -(2 * π * m * I)) by ring, Complex.exp_add,
      Complex.exp_add, Complex.exp_neg, hone, he, ← Complex.exp_natCast_mul]
    norm_num
  rw [genExpInt_eq_incGammaUpperW, incGammaUpperW_add_two_pi_int hb w m,
    genExpInt_eq_incGammaUpperW, hA, hB, hΓ1, hsm, ← he]
  field_simp
  linear_combination (e ^ 2 * π - π) * Complex.I_sq

end Azurite.DLMF
