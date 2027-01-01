/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section11

@[expose] public section

/-!
# DLMF §10.12: Generating function and associated series

* 10.12.1: the Cauchy product of `e^{zt/2}` and `e^{−z/(2t)}`, regrouped by `m = a − b`
  (`genEquiv : ℤ × ℕ ≃ ℕ × ℕ`); each fiber is the power series of `t^m J_m(z)`.
* 10.12.2–10.12.5 (Jacobi–Anger): pair `m` with `−m` (`J_{−n} = (−1)ⁿ J_n`) at `t = e^{±iθ}`.
* 10.12.6: DLMF differentiates 10.12.3 twice in `θ`; equivalently (and without termwise
  differentiation) the recurrence `2mJ_m = z(J_{m−1} + J_{m+1})` turns 10.12.1 into
  `∑ m t^m J_m = ½z(t + t⁻¹)G` and `∑ m² t^m J_m = ½z(t(S₁ + G) + t⁻¹(S₁ − G))`, read at `t = ±i`.
-/

open Complex Filter Topology Set Nat
open scoped Real

namespace Azurite.DLMF

/-- `(m, k) ↦ (k + m⁺, k + m⁻)`: the pairs `(a, b)` with `a − b = m`. -/
def genEquiv : ℤ × ℕ ≃ ℕ × ℕ where
  toFun p := (p.2 + p.1.toNat, p.2 + (-p.1).toNat)
  invFun q := ((q.1 : ℤ) - q.2, min q.1 q.2)
  left_inv p := by
    obtain ⟨m, k⟩ := p
    ext <;> simp only <;> omega
  right_inv q := by
    obtain ⟨a, b⟩ := q
    ext <;> simp only <;> omega

/-- One fiber: `∑_k u^{k+p}/(k+p)! · v^k/k! = u^p E_p(z)` when `uv = −¼z²`. -/
theorem hasSum_fiber (p : ℕ) {u v z : ℂ} (huv : u * v = -(1 / 4 * z ^ 2)) :
    HasSum (fun k : ℕ => u ^ (k + p) / ((k + p) ! : ℂ) * (v ^ k / (k ! : ℂ)))
      (u ^ p * besselE p z) := by
  have h := ((besselC_entire (p : ℂ)).summable (1 / 4 * z ^ 2)).hasSum.mul_left (u ^ p)
  convert h using 1
  · funext k
    have hG : Gamma ((p : ℂ) + k + 1) = ((k + p) ! : ℂ) := by
      rw [show (p : ℂ) + k + 1 = ((k + p : ℕ) : ℂ) + 1 by push_cast; ring,
        Complex.Gamma_nat_eq_factorial]
    have e : (-1 : ℂ) ^ k * (1 / 4 * z ^ 2) ^ k = u ^ k * v ^ k := by
      rw [← mul_pow, ← mul_pow, huv]; ring
    rw [besselC, hG, pow_add]
    calc _ = u ^ p * (u ^ k * v ^ k) / ((k ! : ℂ) * ((k + p) ! : ℂ)) := by ring
      _ = _ := by rw [← e]; ring
  · rfl

theorem besselJ_nat_eq (p : ℕ) (z : ℂ) : besselJ p z = (1 / 2 * z) ^ p * besselE p z := by
  rw [besselJ_eq_mul_besselE, cpow_natCast]

/-- **DLMF 10.12.1**: `e^{½z(t − t⁻¹)} = ∑_{m ∈ ℤ} t^m J_m(z)`, `t ≠ 0`. -/
theorem dlmf_10_12_1 (z : ℂ) {t : ℂ} (ht : t ≠ 0) :
    HasSum (fun m : ℤ => t ^ m * besselJ m z) (cexp (1 / 2 * z * (t - t⁻¹))) := by
  set x := 1 / 2 * z * t
  set y := -(1 / 2 * z * t⁻¹)
  have hxy : x * y = -(1 / 4 * z ^ 2) := by
    simp only [x, y]; field_simp; ring
  have hX := NormedSpace.expSeries_div_hasSum_exp x
  have hY := NormedSpace.expSeries_div_hasSum_exp y
  rw [← Complex.exp_eq_exp_ℂ] at hX hY
  have hprod := hX.mul hY (summable_mul_of_summable_norm (NormedSpace.norm_expSeries_div_summable x)
    (NormedSpace.norm_expSeries_div_summable y))
  rw [← Complex.exp_add, show x + y = 1 / 2 * z * (t - t⁻¹) by simp only [x, y]; ring] at hprod
  rw [← genEquiv.hasSum_iff] at hprod
  refine hprod.prod_fiberwise fun m => ?_
  obtain ⟨p, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · have h := hasSum_fiber p hxy
    convert h using 1
    · funext k
      simp [genEquiv]
    · push_cast
      rw [besselJ_nat_eq]; simp only [x, zpow_natCast]; ring
  · have h := hasSum_fiber p (show y * x = -(1 / 4 * z ^ 2) by rw [mul_comm]; exact hxy)
    convert h using 1
    · funext k
      simp [genEquiv]; ring
    · have hn := besselJ_neg_int p z
      push_cast at hn ⊢
      rw [hn, besselJ_nat_eq]
      simp only [y, zpow_neg, zpow_natCast]
      rw [neg_pow (1 / 2 * z * t⁻¹), mul_pow, mul_pow, inv_pow]
      ring


/-! ### Jacobi–Anger expansions -/

/-- 10.12.1 with `m` and `−m` paired: `∑ₙ (tⁿ + (−1)ⁿ t⁻ⁿ) J_n(z) = e^{½z(t − t⁻¹)} + J₀(z)`. -/
theorem hasSum_pair (z : ℂ) {t : ℂ} (ht : t ≠ 0) :
    HasSum (fun n : ℕ => (t ^ n + (-1) ^ n * (t ^ n)⁻¹) * besselJ n z)
      (cexp (1 / 2 * z * (t - t⁻¹)) + besselJ 0 z) := by
  have h := (dlmf_10_12_1 z ht).nat_add_neg
  convert h using 1
  · funext n
    have hn := besselJ_neg_int n z
    push_cast at hn ⊢
    rw [hn, zpow_neg, zpow_natCast]; simp only [zpow_natCast]; ring
  · simp

theorem hasSum_even_of_odd_zero {g : ℕ → ℂ} {a : ℂ} (h : HasSum g a) (h0 : ∀ k, g (2 * k + 1) = 0) :
    HasSum (fun k => g (2 * k)) a := by
  refine (Function.Injective.hasSum_iff (f := g) (g := fun k => 2 * k)
    (fun a b hab => by simpa using hab) fun x hx => ?_).2 h
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' x
  · exact absurd ⟨k, rfl⟩ hx
  · exact h0 k

theorem hasSum_odd_of_even_zero {g : ℕ → ℂ} {a : ℂ} (h : HasSum g a) (h0 : ∀ k, g (2 * k) = 0) :
    HasSum (fun k => g (2 * k + 1)) a := by
  refine (Function.Injective.hasSum_iff (f := g) (g := fun k => 2 * k + 1)
    (fun a b hab => by simpa using hab) fun x hx => ?_).2 h
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' x
  · exact h0 k
  · exact absurd ⟨k, rfl⟩ hx

theorem half_mul_exp_sub (z θ : ℂ) :
    1 / 2 * z * (cexp (θ * I) - (cexp (θ * I))⁻¹) = z * sin θ * I := by
  rw [← Complex.exp_neg, Complex.sin]
  ring_nf; rw [I_sq]; ring_nf

theorem neg_one_pow_two_mul (k : ℕ) : (-1 : ℂ) ^ (2 * k) = 1 := by
  rw [pow_mul]; norm_num

theorem neg_one_pow_two_mul_add_one (k : ℕ) : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
  rw [pow_succ, neg_one_pow_two_mul]; ring

/-- The paired series at `t = e^{±iθ}`. -/
theorem jacobiAnger_core (z θ : ℂ) :
    HasSum (fun n : ℕ => (1 + (-1) ^ n) * cos (n * θ) * besselJ n z) (cos (z * sin θ) + besselJ 0 z) ∧
    HasSum (fun n : ℕ => (1 - (-1) ^ n) * sin (n * θ) * besselJ n z) (sin (z * sin θ)) := by
  have h1 := hasSum_pair z (Complex.exp_ne_zero (θ * I))
  have h2 := hasSum_pair z (Complex.exp_ne_zero ((-θ) * I))
  rw [half_mul_exp_sub] at h1 h2
  rw [Complex.sin_neg] at h2
  have e1 : ∀ n : ℕ, cexp (θ * I) ^ n = cexp (n * θ * I) := fun n => by
    rw [← Complex.exp_natCast_mul]; ring_nf
  have e2 : ∀ n : ℕ, cexp (-θ * I) ^ n = cexp (-(n * θ * I)) := fun n => by
    rw [← Complex.exp_natCast_mul]; ring_nf
  simp only [e1, e2, ← Complex.exp_neg, neg_neg] at h1 h2
  constructor
  · have := (h1.add h2).div_const 2
    convert this using 1
    · funext n; rw [Complex.cos]; ring_nf
    · rw [Complex.cos]; ring_nf
  · have := (h1.sub h2).div_const (2 * I)
    convert this using 1
    · funext n; rw [Complex.sin]; field_simp; ring_nf; rw [I_sq]; ring
    · rw [Complex.sin]; field_simp; ring_nf; rw [I_sq]; ring

/-- **DLMF 10.12.2** (Jacobi–Anger, `z, θ ∈ ℂ`):
`cos(z sin θ) = J₀(z) + 2∑_{k≥1} J_{2k}(z) cos(2kθ)`,
`sin(z sin θ) = 2∑_{k≥0} J_{2k+1}(z) sin((2k+1)θ)`. -/
theorem dlmf_10_12_2 (z θ : ℂ) :
    HasSum (fun k : ℕ => 2 * besselJ (2 * (k + 1)) z * cos (2 * (k + 1) * θ))
      (cos (z * sin θ) - besselJ 0 z) ∧
    HasSum (fun k : ℕ => 2 * besselJ (2 * k + 1) z * sin ((2 * k + 1) * θ)) (sin (z * sin θ)) := by
  obtain ⟨hc, hs⟩ := jacobiAnger_core z θ
  constructor
  · have he := hasSum_even_of_odd_zero hc fun k => by
      rw [neg_one_pow_two_mul_add_one]; ring
    have h := (hasSum_nat_add_iff' 1).2 he
    convert h using 1
    · funext k
      rw [neg_one_pow_two_mul]
      push_cast; ring_nf
    · simp; ring
  · have ho := hasSum_odd_of_even_zero hs fun k => by
      rw [neg_one_pow_two_mul]; ring
    convert ho using 1
    funext k
    rw [neg_one_pow_two_mul_add_one]; push_cast; ring_nf

theorem cos_nat_mul_pi_complex (n : ℕ) : cos ((n : ℂ) * π) = (-1) ^ n := by
  have := cos_int_mul_pi_complex n
  push_cast at this; rw [this, zpow_natCast]

theorem cos_nat_mul_pi_sub (n : ℕ) (x : ℂ) : cos (n * π - x) = (-1) ^ n * cos x := by
  rw [Complex.cos_sub, cos_nat_mul_pi_complex, Complex.sin_nat_mul_pi]; ring

theorem sin_nat_mul_pi_add (n : ℕ) (x : ℂ) : sin (n * π + x) = (-1) ^ n * sin x := by
  rw [Complex.sin_add, cos_nat_mul_pi_complex, Complex.sin_nat_mul_pi]; ring

/-- **DLMF 10.12.3** (`z, θ ∈ ℂ`):
`cos(z cos θ) = J₀(z) + 2∑_{k≥1} (−1)^k J_{2k}(z) cos(2kθ)`,
`sin(z cos θ) = 2∑_{k≥0} (−1)^k J_{2k+1}(z) cos((2k+1)θ)`. -/
theorem dlmf_10_12_3 (z θ : ℂ) :
    HasSum (fun k : ℕ => 2 * (-1) ^ (k + 1) * besselJ (2 * (k + 1)) z * cos (2 * (k + 1) * θ))
      (cos (z * cos θ) - besselJ 0 z) ∧
    HasSum (fun k : ℕ => 2 * (-1) ^ k * besselJ (2 * k + 1) z * cos ((2 * k + 1) * θ))
      (sin (z * cos θ)) := by
  obtain ⟨hc, hs⟩ := dlmf_10_12_2 z (π / 2 - θ)
  rw [Complex.sin_pi_div_two_sub] at hc hs
  constructor
  · convert hc using 2 with k
    rw [show 2 * ((k : ℂ) + 1) * (π / 2 - θ) = ((k + 1 : ℕ) : ℂ) * π - 2 * (k + 1) * θ by
      push_cast; ring, cos_nat_mul_pi_sub]
    ring
  · convert hs using 2 with k
    rw [show (2 * (k : ℂ) + 1) * (π / 2 - θ) = (k : ℂ) * π + (π / 2 - (2 * k + 1) * θ) by ring,
      sin_nat_mul_pi_add, Complex.sin_pi_div_two_sub]
    ring

/-- **DLMF 10.12.4**: `1 = J₀(z) + 2J₂(z) + 2J₄(z) + 2J₆(z) + ⋯`. -/
theorem dlmf_10_12_4 (z : ℂ) :
    HasSum (fun k : ℕ => 2 * besselJ (2 * (k + 1)) z) (1 - besselJ 0 z) := by
  have h := (dlmf_10_12_2 z 0).1
  simpa using h

/-- **DLMF 10.12.5**: `cos z = J₀(z) − 2J₂(z) + 2J₄(z) − ⋯`, `sin z = 2J₁(z) − 2J₃(z) + 2J₅(z) − ⋯`. -/
theorem dlmf_10_12_5 (z : ℂ) :
    HasSum (fun k : ℕ => 2 * (-1) ^ (k + 1) * besselJ (2 * (k + 1)) z) (cos z - besselJ 0 z) ∧
    HasSum (fun k : ℕ => 2 * (-1) ^ k * besselJ (2 * k + 1) z) (sin z) := by
  obtain ⟨hc, hs⟩ := dlmf_10_12_3 z 0
  simp only [Complex.cos_zero, mul_one, mul_zero] at hc hs
  exact ⟨hc, hs⟩


/-! ### 10.12.6 -/

/-- 10.6.1 for integer order, all `z`: `2m J_m = z J_{m−1} + z J_{m+1}`. -/
theorem besselJ_int_rec (m : ℤ) (z : ℂ) :
    2 * m * besselJ m z = z * besselJ ((m - 1 : ℤ) : ℂ) z + z * besselJ ((m + 1 : ℤ) : ℂ) z := by
  simp only [besselJ_eq_complexBesselJ]
  push_cast
  exact Complex.two_mul_self_mul_besselJ _ _

theorem hasSum_int_shift {F : ℤ → ℂ} {a : ℂ} (h : HasSum F a) (c : ℤ) :
    HasSum (fun m => F (m + c)) a :=
  (Equiv.addRight c).hasSum_iff.2 h

/-- `∑ m t^m J_m(z) = ½z(t + t⁻¹) e^{½z(t − t⁻¹)}` (the `θ`-derivative of 10.12.1). -/
theorem hasSum_genS1 (z : ℂ) {t : ℂ} (ht : t ≠ 0) :
    HasSum (fun m : ℤ => m * t ^ m * besselJ m z)
      (1 / 2 * z * (t + t⁻¹) * cexp (1 / 2 * z * (t - t⁻¹))) := by
  have hG := dlmf_10_12_1 z ht
  have hA := (hasSum_int_shift hG (-1)).mul_left (1 / 2 * z * t)
  have hB := (hasSum_int_shift hG 1).mul_left (1 / 2 * z * t⁻¹)
  convert hA.add hB using 1
  · funext m
    have hr := besselJ_int_rec m z
    rw [zpow_add₀ ht, zpow_add₀ ht, ← sub_eq_add_neg]
    push_cast at hr ⊢
    rw [zpow_neg_one, zpow_one]
    field_simp
    linear_combination hr
  · ring

/-- `∑ m² t^m J_m(z) = ½z(t(S₁ + G) + t⁻¹(S₁ − G))`. -/
theorem hasSum_genS2 (z : ℂ) {t : ℂ} (ht : t ≠ 0) :
    HasSum (fun m : ℤ => (m : ℂ) ^ 2 * t ^ m * besselJ m z)
      (1 / 2 * z * (t * (1 / 2 * z * (t + t⁻¹) * cexp (1 / 2 * z * (t - t⁻¹)) +
          cexp (1 / 2 * z * (t - t⁻¹))) +
        t⁻¹ * (1 / 2 * z * (t + t⁻¹) * cexp (1 / 2 * z * (t - t⁻¹)) -
          cexp (1 / 2 * z * (t - t⁻¹))))) := by
  have hG := dlmf_10_12_1 z ht
  have hS := hasSum_genS1 z ht
  have hA := ((hasSum_int_shift hS (-1)).add (hasSum_int_shift hG (-1))).mul_left (1 / 2 * z * t)
  have hB := ((hasSum_int_shift hS 1).sub (hasSum_int_shift hG 1)).mul_left (1 / 2 * z * t⁻¹)
  convert hA.add hB using 1
  · funext m
    have hr := besselJ_int_rec m z
    rw [zpow_add₀ ht, zpow_add₀ ht, ← sub_eq_add_neg]
    push_cast at hr ⊢
    rw [zpow_neg_one, zpow_one]
    field_simp
    linear_combination (m : ℂ) * hr
  · ring

/-- The paired `m²`-series: `∑ₙ n²(tⁿ + (−1)ⁿt⁻ⁿ) J_n(z) = S₂(t)`. -/
theorem hasSum_pairS2 (z : ℂ) {t : ℂ} (ht : t ≠ 0) :
    HasSum (fun n : ℕ => (n : ℂ) ^ 2 * (t ^ n + (-1) ^ n * (t ^ n)⁻¹) * besselJ n z)
      (1 / 2 * z * (t * (1 / 2 * z * (t + t⁻¹) * cexp (1 / 2 * z * (t - t⁻¹)) +
          cexp (1 / 2 * z * (t - t⁻¹))) +
        t⁻¹ * (1 / 2 * z * (t + t⁻¹) * cexp (1 / 2 * z * (t - t⁻¹)) -
          cexp (1 / 2 * z * (t - t⁻¹))))) := by
  have h := (hasSum_genS2 z ht).nat_add_neg
  convert h using 1
  · funext n
    have hn := besselJ_neg_int n z
    push_cast at hn ⊢
    rw [hn, zpow_neg, zpow_natCast]; simp only [zpow_natCast]; ring
  · simp

/-- **DLMF 10.12.6**: `½z cos z = J₁(z) − 9J₃(z) + 25J₅(z) − ⋯`,
`½z sin z = 4J₂(z) − 16J₄(z) + 36J₆(z) − ⋯`. -/
theorem dlmf_10_12_6 (z : ℂ) :
    HasSum (fun k : ℕ => (-1) ^ k * (2 * k + 1) ^ 2 * besselJ (2 * k + 1) z) (1 / 2 * z * cos z) ∧
    HasSum (fun k : ℕ => (-1) ^ k * (2 * k + 2) ^ 2 * besselJ (2 * k + 2) z) (1 / 2 * z * sin z) := by
  have hsq : ∀ n : ℕ, (-1 : ℂ) ^ n * (-1) ^ n = 1 := fun n => by rw [← mul_pow]; norm_num
  have hinvI : ∀ n : ℕ, (I ^ n)⁻¹ = (-1) ^ n * I ^ n := fun n => by
    rw [← inv_pow, inv_I, neg_pow]
  have hinvNI : ∀ n : ℕ, ((-I) ^ n)⁻¹ = I ^ n := fun n => by
    rw [← inv_pow, inv_neg, inv_I, neg_neg]
  have hP : HasSum (fun n : ℕ => 2 * (n : ℂ) ^ 2 * I ^ n * besselJ n z) (I * z * cexp (z * I)) := by
    convert hasSum_pairS2 z I_ne_zero using 1
    · funext n
      rw [hinvI]
      linear_combination (-((n : ℂ) ^ 2 * I ^ n * besselJ n z)) * hsq n
    · rw [inv_I]; ring_nf
  have hM : HasSum (fun n : ℕ => 2 * (n : ℂ) ^ 2 * (-I) ^ n * besselJ n z)
      (-(I * z * cexp (-(z * I)))) := by
    convert hasSum_pairS2 z (neg_ne_zero.2 I_ne_zero) using 1
    · funext n
      rw [hinvNI, neg_pow I]
      ring
    · rw [inv_neg, inv_I]; ring_nf
  constructor
  · have h := hasSum_odd_of_even_zero ((hP.sub hM).mul_left (1 / (4 * I))) fun k => by
      rw [neg_pow I, neg_one_pow_two_mul]; ring
    convert h using 1
    · funext k
      rw [neg_pow I, neg_one_pow_two_mul_add_one, pow_succ I, pow_mul I, I_sq]
      push_cast
      field_simp
      ring
    · rw [Complex.cos]
      field_simp
      ring_nf
  · have h := hasSum_even_of_odd_zero ((hP.add hM).mul_left (-1 / 4)) fun k => by
      rw [neg_pow I, neg_one_pow_two_mul_add_one]; ring
    have h' := (hasSum_nat_add_iff' 1).2 h
    convert h' using 1
    · funext k
      rw [neg_pow I, neg_one_pow_two_mul, pow_mul, I_sq]
      push_cast
      ring
    · simp only [Finset.range_one, Finset.sum_singleton, mul_zero, CharP.cast_eq_zero]
      rw [Complex.sin]
      field_simp
      ring_nf

end Azurite.DLMF
