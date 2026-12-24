/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
public import Azurite.Texts.DLMF.Chapter9.Section7
public import Azurite.Texts.DLMF.Chapter10.Section19OscU

@[expose] public section

/-!
# The formal setting for DLMF §10.20: `ℝ[w, w⁻¹, p]` with `d/dζ`

The coefficients 10.20.10–10.20.13 are Laurent polynomials in `w = ζ^{1/2}` and polynomials in
`p = (1 − z²)^{−1/2}`. Along the Liouville variable `ζ` of Bessel's equation,
`dw/dζ = 1/(2w)` and `dp/dζ = −w p²(p² − 1)`. We work in
`Q = ℝ[w, y, p]/(wy − 1)` (`UfQ`) with the derivation `D` (`ufD`) given by these formulas, and in
power series over `Q` in `ε = 1/ν` with the coefficientwise derivation (`psDer`).
-/

open MvPolynomial

namespace Azurite.DLMF

/-! ### Coefficientwise derivations of power series -/

section PsDer

variable {Q : Type*} [CommRing Q] [Algebra ℝ Q]

/-- A derivation of `Q`, applied to the coefficients (as a linear map). -/
noncomputable def psDerLin (d : Derivation ℝ Q Q) : PowerSeries Q →ₗ[ℝ] PowerSeries Q where
  toFun f := PowerSeries.mk fun n => d (PowerSeries.coeff n f)
  map_add' f g := by ext n; simp
  map_smul' c f := by ext n; simp

@[simp] theorem coeff_psDerLin (d : Derivation ℝ Q Q) (f : PowerSeries Q) (n : ℕ) :
    PowerSeries.coeff n (psDerLin d f) = d (PowerSeries.coeff n f) := by
  simp [psDerLin]

/-- A derivation of `Q`, applied to the coefficients of a power series over `Q`. -/
noncomputable def psDer (d : Derivation ℝ Q Q) : Derivation ℝ (PowerSeries Q) (PowerSeries Q) :=
  Derivation.mk' (psDerLin d) fun f g => by
    ext n
    simp only [coeff_psDerLin, smul_eq_mul, map_add, PowerSeries.coeff_mul, map_sum,
      Derivation.leibniz, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.Nat.sum_antidiagonal_swap]
    rfl

@[simp] theorem coeff_psDer (d : Derivation ℝ Q Q) (f : PowerSeries Q) (n : ℕ) :
    PowerSeries.coeff n (psDer d f) = d (PowerSeries.coeff n f) := by
  simp [psDer]

@[simp] theorem constantCoeff_psDer (d : Derivation ℝ Q Q) (f : PowerSeries Q) :
    PowerSeries.constantCoeff (psDer d f) = d (PowerSeries.constantCoeff f) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_psDer,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem psDer_C (d : Derivation ℝ Q Q) (c : Q) :
    psDer d (PowerSeries.C c) = PowerSeries.C (d c) := by
  ext n; simp [PowerSeries.coeff_C]; split_ifs <;> simp

theorem psDer_X (d : Derivation ℝ Q Q) : psDer d PowerSeries.X = 0 := by
  ext n; simp [PowerSeries.coeff_X]; split_ifs <;> simp

end PsDer

/-! ### The coefficient ring `Q = ℝ[w, y, p]/(wy − 1)` -/

/-- `ℝ[w, y, p]` (`X 0 = w = ζ^{1/2}`, `X 1 = y = w⁻¹`, `X 2 = p = (1 − z²)^{−1/2}`). -/
abbrev UfPoly := MvPolynomial (Fin 3) ℝ

/-- The relation `wy − 1`. -/
noncomputable def ufRel : UfPoly := X 0 * X 1 - 1

/-- `Q = ℝ[w, y, p]/(wy − 1) = ℝ[w, w⁻¹, p]`. -/
abbrev UfQ := UfPoly ⧸ Ideal.span {ufRel}

/-- `d/dζ` on `ℝ[w, y, p]`: `dw/dζ = y/2`, `dy/dζ = −y³/2`, `dp/dζ = w p²(1 − p²)`. -/
noncomputable def ufDpoly : Derivation ℝ UfPoly UfPoly :=
  mkDerivation ℝ ![C (1 / 2) * X 1, -(C (1 / 2) * X 1 ^ 3), X 0 * X 2 ^ 2 * (1 - X 2 ^ 2)]

theorem ufDpoly_rel : ufDpoly ufRel = -(C (1 / 2) * X 1 ^ 2) * ufRel := by
  simp only [ufRel, ufDpoly, map_sub, Derivation.leibniz, mkDerivation_X, smul_eq_mul,
    Derivation.map_one_eq_zero]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem ufDpoly_mem {x : UfPoly} (hx : x ∈ Ideal.span {ufRel}) :
    ufDpoly x ∈ Ideal.span {ufRel} := by
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  rw [Derivation.leibniz, ufDpoly_rel, smul_eq_mul, smul_eq_mul]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ r (Ideal.mul_mem_left _ _
    (Ideal.mem_span_singleton_self _))) (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))

theorem ufD_hd : ∀ x, Ideal.Quotient.mkₐ ℝ (Ideal.span {ufRel}) x = 0 →
    Ideal.Quotient.mkₐ ℝ (Ideal.span {ufRel}) (ufDpoly x) = 0 := fun x hx => by
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
  exact ufDpoly_mem hx

/-- `d/dζ` on `Q`. -/
noncomputable def ufD : Derivation ℝ UfQ UfQ :=
  Derivation.liftOfSurjective (Ideal.Quotient.mkₐ_surjective ℝ _) ufD_hd

theorem ufD_mk (x : UfPoly) : ufD (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (ufDpoly x) :=
  Derivation.liftOfSurjective_apply (Ideal.Quotient.mkₐ_surjective ℝ _) ufD_hd x

theorem uf_mk_C (r : ℝ) : (Ideal.Quotient.mk (Ideal.span {ufRel}) (C r) : UfQ) =
    algebraMap ℝ UfQ r := rfl

/-- `w = ζ^{1/2}`. -/
noncomputable def ufW : UfQ := Ideal.Quotient.mk _ (X 0)
/-- `y = ζ^{−1/2}`. -/
noncomputable def ufY : UfQ := Ideal.Quotient.mk _ (X 1)
/-- `p = (1 − z²)^{−1/2}`. -/
noncomputable def ufP : UfQ := Ideal.Quotient.mk _ (X 2)

theorem ufW_mul_ufY : ufW * ufY = 1 := by
  have : (Ideal.Quotient.mk (Ideal.span {ufRel}) ufRel) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  rw [ufRel, map_sub, map_mul, map_one, sub_eq_zero] at this
  exact this

theorem two_mul_half : (2 : UfQ) * algebraMap ℝ UfQ (1 / 2) = 1 := by
  rw [← map_ofNat (algebraMap ℝ UfQ) 2, ← map_mul]; norm_num

theorem ufD_W : 2 * ufD ufW = ufY := by
  rw [ufW, ufY, ufD_mk, ufDpoly, mkDerivation_X]
  show 2 * Ideal.Quotient.mk _ (C (1 / 2) * X 1) = _
  rw [map_mul, uf_mk_C]
  linear_combination (Ideal.Quotient.mk (Ideal.span {ufRel}) (X 1)) * two_mul_half

theorem ufD_Y : 2 * ufD ufY = -ufY ^ 3 := by
  rw [ufY, ufD_mk, ufDpoly, mkDerivation_X]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, map_neg, map_mul, map_pow, uf_mk_C]
  linear_combination (-(Ideal.Quotient.mk (Ideal.span {ufRel}) (X 1)) ^ 3) * two_mul_half

theorem ufD_P : ufD ufP = ufW * ufP ^ 2 * (1 - ufP ^ 2) := by
  rw [ufP, ufD_mk, ufDpoly, mkDerivation_X]
  simp [ufW]

/-- `2 D(yᵏ) = −k y^{k+2}`. -/
theorem ufD_Y_pow (k : ℕ) : 2 * ufD (ufY ^ k) = -(k : UfQ) * ufY ^ (k + 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    push_cast
    linear_combination ufY * ih + ufY ^ k * ufD_Y

theorem ufD_algebraMap_mul (r : ℝ) (x : UfQ) :
    ufD (algebraMap ℝ UfQ r * x) = algebraMap ℝ UfQ r * ufD x := by
  rw [← Algebra.smul_def, ufD.map_smul]
  exact Algebra.smul_def r (ufD x)

/-! ### The formal series -/

/-- The Debye series `𝒰 = ∑ U_m(p) εᵐ`. -/
noncomputable def ufU : PowerSeries UfQ := PowerSeries.mk fun m => Polynomial.aeval ufP (debyeUPoly m)

/-- The coefficients `(−1)ˢ u_s (3/2)ˢ` of the Airy series. -/
noncomputable def ufAc (s : ℕ) : ℝ := (-1) ^ s * airyU s * (3 / 2) ^ s

/-- The coefficients `(−1)ˢ v_s (3/2)ˢ`. -/
noncomputable def ufBc (s : ℕ) : ℝ := (-1) ^ s * airyV s * (3 / 2) ^ s

/-- The Airy series `a = ∑ (−1)ˢ u_s ξ^{−s} εˢ`, `ξ^{−s} = (3/2)ˢ y^{3s}`. -/
noncomputable def ufA : PowerSeries UfQ :=
  PowerSeries.mk fun s => algebraMap ℝ UfQ (ufAc s) * ufY ^ (3 * s)

/-- The Airy series `b = ∑ (−1)ˢ v_s ξ^{−s} εˢ`. -/
noncomputable def ufB : PowerSeries UfQ :=
  PowerSeries.mk fun s => algebraMap ℝ UfQ (ufBc s) * ufY ^ (3 * s)

theorem ufD_Y_pow' (k : ℕ) : 2 * ufD (ufY ^ k) = -(k : UfQ) * ufY ^ (k + 2) := ufD_Y_pow k

theorem ufD_two_mul (x : UfQ) : ufD (2 * x) = 2 * ufD x := by
  rw [two_mul, map_add, two_mul]

theorem ufD_natCast_mul (k : ℕ) (x : UfQ) : ufD ((k : UfQ) * x) = (k : UfQ) * ufD x := by
  rw [← map_natCast (algebraMap ℝ UfQ), ufD_algebraMap_mul]

theorem ufD_D_Y_pow (k : ℕ) :
    4 * ufD (ufD (ufY ^ k)) = (k : UfQ) * (k + 2) * ufY ^ (k + 4) := by
  have h1 := ufD_Y_pow k
  have h2 := ufD_Y_pow (k + 2)
  calc 4 * ufD (ufD (ufY ^ k)) = 2 * ufD (2 * ufD (ufY ^ k)) := by rw [ufD_two_mul]; ring
    _ = -(2 * ufD ((k : UfQ) * ufY ^ (k + 2))) := by
      rw [h1, show -(k : UfQ) * ufY ^ (k + 2) = -((k : UfQ) * ufY ^ (k + 2)) by ring, map_neg]
      ring
    _ = _ := by
      rw [ufD_natCast_mul]
      push_cast at h2 ⊢
      linear_combination (-(k : UfQ)) * h2

/-- The Airy recurrence of the `u_s`: `−16(3s + 3)c_{s+1} = (6s + 1)(6s + 5)c_s`. -/
theorem ufAc_succ (s : ℕ) : -16 * (3 * s + 3) * ufAc (s + 1) =
    (36 * s ^ 2 + 36 * s + 5) * ufAc s := by
  simp only [ufAc, airyU, pow_succ]
  have h1 : (2 * (s : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((s : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- `v_{s+1}` from `u`: `4c'_{s+1} = 4c_{s+1} + (6s + 1)c_s`. -/
theorem ufBc_succ (s : ℕ) : 4 * ufBc (s + 1) = 4 * ufAc (s + 1) + (6 * s + 1) * ufAc s := by
  simp only [ufBc, ufAc, airyV, airyU, pow_succ]
  have h1 : (2 * (s : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((s : ℝ) + 1) ≠ 0 := by positivity
  have h3 : (1 - 6 * ((s : ℝ) + 1)) ≠ 0 := by
    have : (0 : ℝ) ≤ s := s.cast_nonneg; intro h; linarith
  push_cast
  field_simp
  ring

theorem ufBc_zero : ufBc 0 = 1 := by simp [ufBc, airyV, airyU]
theorem ufAc_zero : ufAc 0 = 1 := by simp [ufAc, airyU]

open Polynomial in
theorem eight_derivative_debyeUPoly_succ (k : ℕ) :
    8 * derivative (debyeUPoly (k + 1)) =
      4 * ((2 * Polynomial.X - 4 * Polynomial.X ^ 3) * derivative (debyeUPoly k) +
        Polynomial.X ^ 2 * (1 - Polynomial.X ^ 2) * derivative (derivative (debyeUPoly k))) +
      (1 - 5 * Polynomial.X ^ 2) * debyeUPoly k := by
  rw [derivative_debyeUPoly_succ]
  simp only [derivative_mul, derivative_X_pow, derivative_sub, derivative_one, map_ofNat,
    Nat.cast_ofNat, zero_sub]
  have e1 : (8 : ℝ[X]) * Polynomial.C (1 / 2) = 4 := by
    rw [← map_ofNat Polynomial.C 8, ← Polynomial.C_mul, ← map_ofNat Polynomial.C 4]; norm_num
  have e2 : (8 : ℝ[X]) * Polynomial.C (1 / 8) = 1 := by
    rw [← map_ofNat Polynomial.C 8, ← Polynomial.C_mul]; norm_num
  linear_combination ((2 * Polynomial.X - 4 * Polynomial.X ^ 3) * derivative (debyeUPoly k) +
      Polynomial.X ^ 2 * (1 - Polynomial.X ^ 2) * derivative (derivative (debyeUPoly k))) * e1 +
    ((1 - 5 * Polynomial.X ^ 2) * debyeUPoly k) * e2

/-- `𝔇 = d/dζ` on power series over `Q`. -/
noncomputable abbrev ufDD : Derivation ℝ (PowerSeries UfQ) (PowerSeries UfQ) := psDer ufD

theorem ufD_aeval (f : Polynomial ℝ) :
    ufD (Polynomial.aeval ufP f) =
      Polynomial.aeval ufP (Polynomial.derivative f) * (ufW * ufP ^ 2 * (1 - ufP ^ 2)) := by
  rw [Derivation.map_aeval, smul_eq_mul, ufD_P]

/-- **Debye's formal solution** (`ζ`-form of 10.41.9): with
`ψ = 5/(16ζ²) + ζ p²(1 − p²)(5p² − 1)/4` and `h = p²(1 − p²)`, the coefficients satisfy
`32w U′_{m+1} = 16U_m″ − 8y²U_m′ − 4w²h(5p² − 1)U_m` (primes `= d/dζ`). -/
theorem ufU_coeff_succ (m : ℕ) :
    32 * ufW * ufD (Polynomial.aeval ufP (debyeUPoly (m + 1))) =
      16 * ufD (ufD (Polynomial.aeval ufP (debyeUPoly m))) -
        8 * ufY ^ 2 * ufD (Polynomial.aeval ufP (debyeUPoly m)) -
        4 * ufW ^ 2 * (ufP ^ 2 * (1 - ufP ^ 2)) * (5 * ufP ^ 2 - 1) *
          Polynomial.aeval ufP (debyeUPoly m) := by
  have hv := congrArg (Polynomial.aeval ufP) (eight_derivative_debyeUPoly_succ m)
  simp only [map_add, map_mul, map_sub, map_pow, Polynomial.aeval_X, map_one, map_ofNat] at hv
  simp only [ufD_aeval, smul_eq_mul, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
    Derivation.map_one_eq_zero, ufD_P]
  set u := Polynomial.aeval ufP (debyeUPoly m)
  set u1 := Polynomial.aeval ufP (Polynomial.derivative (debyeUPoly m))
  set u2 := Polynomial.aeval ufP (Polynomial.derivative (Polynomial.derivative (debyeUPoly m)))
  set v1 := Polynomial.aeval ufP (Polynomial.derivative (debyeUPoly (m + 1)))
  set h := ufP ^ 2 * (1 - ufP ^ 2)
  push_cast
  linear_combination (4 * ufW ^ 2 * h) * hv - 8 * u1 * h * ufD_W +
    8 * u1 * h * ufY * ufW_mul_ufY

/-- **The Airy formal solution**: `32w a′_{s+1} = 16a_s″ − 8y²a_s′ + 5y⁴a_s`. -/
theorem ufA_coeff_succ (s : ℕ) :
    32 * ufW * ufD (algebraMap ℝ UfQ (ufAc (s + 1)) * ufY ^ (3 * (s + 1))) =
      16 * ufD (ufD (algebraMap ℝ UfQ (ufAc s) * ufY ^ (3 * s))) -
        8 * ufY ^ 2 * ufD (algebraMap ℝ UfQ (ufAc s) * ufY ^ (3 * s)) +
        5 * ufY ^ 4 * (algebraMap ℝ UfQ (ufAc s) * ufY ^ (3 * s)) := by
  simp only [ufD_algebraMap_mul]
  have h1 := ufD_Y_pow (3 * (s + 1))
  have h2 := ufD_Y_pow (3 * s)
  have h3 := ufD_D_Y_pow (3 * s)
  have hc := congrArg (algebraMap ℝ UfQ) (ufAc_succ s)
  simp only [map_mul, map_add, map_neg, map_pow, map_natCast, map_ofNat] at hc
  set A1 := algebraMap ℝ UfQ (ufAc (s + 1))
  set A0 := algebraMap ℝ UfQ (ufAc s)
  push_cast at h1 h2 h3 ⊢
  linear_combination 16 * ufW * A1 * h1 - 4 * A0 * h3 + 4 * ufY ^ 2 * A0 * h2 +
    ufY ^ (3 * s + 4) * hc - 16 * (3 * (s : UfQ) + 3) * A1 * ufY ^ (3 * s + 4) * ufW_mul_ufY

/-- `4b_{s+1} = 4a_{s+1} − y(4a_s′ − y²a_s)`. -/
theorem ufB_coeff_succ (s : ℕ) :
    4 * (algebraMap ℝ UfQ (ufBc (s + 1)) * ufY ^ (3 * (s + 1))) =
      4 * (algebraMap ℝ UfQ (ufAc (s + 1)) * ufY ^ (3 * (s + 1))) -
        ufY * (4 * ufD (algebraMap ℝ UfQ (ufAc s) * ufY ^ (3 * s)) -
          ufY ^ 2 * (algebraMap ℝ UfQ (ufAc s) * ufY ^ (3 * s))) := by
  simp only [ufD_algebraMap_mul]
  have h2 := ufD_Y_pow (3 * s)
  have hb := congrArg (algebraMap ℝ UfQ) (ufBc_succ s)
  simp only [map_mul, map_add, map_natCast, map_ofNat, map_one] at hb
  push_cast at h2 ⊢
  linear_combination ufY ^ (3 * s + 3) * hb + 2 * ufY * algebraMap ℝ UfQ (ufAc s) * h2

open PowerSeries in
/-- Debye's series as a formal solution: `32w𝒰′ = ε(16𝒰″ − 8y²𝒰′ − 4w²h(5p² − 1)𝒰)`. -/
theorem ufU_eq : PowerSeries.C (32 * ufW) * ufDD ufU =
    PowerSeries.X * (PowerSeries.C 16 * ufDD (ufDD ufU) - PowerSeries.C (8 * ufY ^ 2) * ufDD ufU -
      PowerSeries.C (4 * ufW ^ 2 * (ufP ^ 2 * (1 - ufP ^ 2)) * (5 * ufP ^ 2 - 1)) * ufU) := by
  ext n
  rcases n with _ | m
  · simp [ufU, debyeUPoly_zero]
  · rw [coeff_succ_X_mul]
    simp only [PowerSeries.coeff_C_mul, map_sub, coeff_psDer, ufU, PowerSeries.coeff_mk]
    rw [← mul_assoc, ufU_coeff_succ m]
    ring

open PowerSeries in
/-- The Airy series as a formal solution: `32wa′ = ε(16a″ − 8y²a′ + 5y⁴a)`. -/
theorem ufA_eq : PowerSeries.C (32 * ufW) * ufDD ufA =
    PowerSeries.X * (PowerSeries.C 16 * ufDD (ufDD ufA) - PowerSeries.C (8 * ufY ^ 2) * ufDD ufA + PowerSeries.C (5 * ufY ^ 4) * ufA) := by
  ext n
  rcases n with _ | m
  · simp [ufA, ufAc_zero]
  · rw [coeff_succ_X_mul]
    simp only [PowerSeries.coeff_C_mul, map_sub, map_add, coeff_psDer, ufA, PowerSeries.coeff_mk]
    rw [← mul_assoc, ufA_coeff_succ m]
    ring

open PowerSeries in
/-- `4b = 4a − εy(4a′ − y²a)`: the Airy series for `Ai′`. -/
theorem ufB_eq : PowerSeries.C 4 * ufB = PowerSeries.C 4 * ufA - PowerSeries.X * PowerSeries.C ufY * (PowerSeries.C 4 * ufDD ufA - PowerSeries.C (ufY ^ 2) * ufA) := by
  ext n
  rcases n with _ | m
  · simp [ufA, ufB, ufAc_zero, ufBc_zero]
  · rw [map_sub, mul_assoc, coeff_succ_X_mul]
    simp only [PowerSeries.coeff_C_mul, map_sub, coeff_psDer, ufA, ufB, PowerSeries.coeff_mk]
    rw [ufB_coeff_succ m]

/-! ### The formal Wronskian `a(ε)b(−ε) + a(−ε)b(ε) = 2` -/

/-- `f(−ε)`. -/
noncomputable abbrev ufTil : PowerSeries UfQ →+* PowerSeries UfQ := PowerSeries.rescale (-1)

theorem ufD_neg_one_pow_mul (n : ℕ) (x : UfQ) : ufD ((-1) ^ n * x) = (-1) ^ n * ufD x := by
  rcases neg_one_pow_eq_or UfQ n with h | h <;> simp [h]

theorem ufDD_til (f : PowerSeries UfQ) : ufDD (ufTil f) = ufTil (ufDD f) := by
  ext n
  simp [PowerSeries.coeff_rescale]

theorem ufTil_C (c : UfQ) : ufTil (PowerSeries.C c) = PowerSeries.C c := by
  ext n; simp [PowerSeries.coeff_rescale, PowerSeries.coeff_C]; split_ifs <;> simp_all

theorem ufTil_X : ufTil PowerSeries.X = -PowerSeries.X := by
  rw [PowerSeries.rescale_X, map_neg, map_one]; ring

@[simp] theorem ufDD_ofNat (n : ℕ) [n.AtLeastTwo] :
    ufDD (no_index (OfNat.ofNat n : PowerSeries UfQ)) = 0 := by
  exact ufDD.map_natCast n

theorem ufDD_C (c : UfQ) : ufDD (PowerSeries.C c) = PowerSeries.C (ufD c) := psDer_C ufD c
theorem ufDD_X : ufDD PowerSeries.X = 0 := psDer_X ufD

/-- The series equations with constants split into atoms. -/
theorem ufA_eq' : 32 * PowerSeries.C ufW * ufDD ufA =
    PowerSeries.X * (16 * ufDD (ufDD ufA) - 8 * PowerSeries.C ufY ^ 2 * ufDD ufA +
      5 * PowerSeries.C ufY ^ 4 * ufA) := by
  have h := ufA_eq
  simp only [map_mul, map_ofNat, map_pow] at h
  exact h

theorem ufB_eq' : 4 * ufB = 4 * ufA - PowerSeries.X * PowerSeries.C ufY *
    (4 * ufDD ufA - PowerSeries.C ufY ^ 2 * ufA) := by
  have h := ufB_eq
  simp only [map_ofNat, map_pow] at h
  exact h

theorem ufA_til_eq' : 32 * PowerSeries.C ufW * ufDD (ufTil ufA) =
    -(PowerSeries.X * (16 * ufDD (ufDD (ufTil ufA)) - 8 * PowerSeries.C ufY ^ 2 * ufDD (ufTil ufA) +
      5 * PowerSeries.C ufY ^ 4 * ufTil ufA)) := by
  have h := congrArg ufTil ufA_eq'
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, ufTil_C, ufTil_X, ← ufDD_til] at h
  linear_combination h

theorem ufB_til_eq' : 4 * ufTil ufB = 4 * ufTil ufA + PowerSeries.X * PowerSeries.C ufY *
    (4 * ufDD (ufTil ufA) - PowerSeries.C ufY ^ 2 * ufTil ufA) := by
  have h := congrArg ufTil ufB_eq'
  simp only [map_mul, map_sub, map_pow, map_ofNat, ufTil_C, ufTil_X, ← ufDD_til] at h
  linear_combination h

theorem ufC_WY : PowerSeries.C ufW * PowerSeries.C ufY = 1 := by
  rw [← map_mul, ufW_mul_ufY, map_one]

theorem ufC_DY : 2 * PowerSeries.C (ufD ufY) = -PowerSeries.C ufY ^ 3 := by
  rw [← map_ofNat PowerSeries.C 2, ← map_mul, ufD_Y, map_neg, map_pow]

theorem ufC_DW : 2 * PowerSeries.C (ufD ufW) = PowerSeries.C ufY := by
  rw [← map_ofNat PowerSeries.C 2, ← map_mul, ufD_W]

/-- `𝔇(a b̃ + ã b) = 0`. -/
theorem ufDD_wronsk : 64 * ufDD (ufA * ufTil ufB + ufTil ufA * ufB) = 0 := by
  set A := ufA
  set At := ufTil ufA
  set B := ufB
  set Bt := ufTil ufB
  have hA := ufA_eq'
  have hAt := ufA_til_eq'
  have hi : 4 * (A * Bt + At * B) = 8 * (A * At) +
      4 * PowerSeries.X * PowerSeries.C ufY * (A * ufDD At - At * ufDD A) := by
    linear_combination A * ufB_til_eq' + At * ufB_eq'
  have hd := congrArg ufDD hi
  have h4 : ufDD (4 : PowerSeries UfQ) = 0 := ufDD.map_natCast 4
  have h8 : ufDD (8 : PowerSeries UfQ) = 0 := ufDD.map_natCast 8
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_sub, ufDD_X, ufDD_C, h4, h8,
    mul_zero, add_zero] at hd
  simp only [Derivation.leibniz, smul_eq_mul, map_add]
  linear_combination 16 * hd + 4 * PowerSeries.C ufY * A * hAt + 4 * PowerSeries.C ufY * At * hA -
    128 * (A * ufDD At + At * ufDD A) * ufC_WY +
    32 * PowerSeries.X * (A * ufDD At - At * ufDD A) * ufC_DY

/-- The evaluation `w, y ↦ 1`, `p ↦ 0` (to read off real scalars). -/
noncomputable def ufEv1 : UfQ →+* ℝ :=
  Ideal.Quotient.lift _ (MvPolynomial.eval ![1, 1, 0]) fun a ha => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp [ufRel]

theorem ufEv1_algebraMap (r : ℝ) : ufEv1 (algebraMap ℝ UfQ r) = r := by
  rw [← uf_mk_C]; simp [ufEv1]

theorem ufEv1_Y : ufEv1 ufY = 1 := by simp [ufEv1, ufY]

/-- The real coefficients of `a b̃ + ã b`. -/
noncomputable def ufTc (n : ℕ) : ℝ :=
  ∑ x ∈ Finset.antidiagonal n, (ufAc x.1 * ((-1) ^ x.2 * ufBc x.2) + (-1) ^ x.1 * ufAc x.1 * ufBc x.2)

theorem coeff_wronsk (n : ℕ) :
    PowerSeries.coeff n (ufA * ufTil ufB + ufTil ufA * ufB) =
      algebraMap ℝ UfQ (ufTc n) * ufY ^ (3 * n) := by
  simp only [map_add, PowerSeries.coeff_mul, PowerSeries.coeff_rescale, ufA, ufB,
    PowerSeries.coeff_mk, ufTc, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  simp only [map_mul, map_pow, map_neg, map_one]
  rw [← hx, mul_add, pow_add]
  ring

theorem ufTc_eq (n : ℕ) (hn : n ≠ 0) : ufTc n = 0 := by
  have h := congrArg (PowerSeries.coeff n) ufDD_wronsk
  rw [← map_ofNat PowerSeries.C 64, PowerSeries.coeff_C_mul, coeff_psDer, coeff_wronsk,
    ufD_algebraMap_mul, map_zero] at h
  have h2 := ufD_Y_pow (3 * n)
  have h3 : (64 : UfQ) * algebraMap ℝ UfQ (ufTc n) * (-((3 * n : ℕ) : UfQ) * ufY ^ (3 * n + 2)) = 0 := by
    rw [← h2]; linear_combination 2 * h
  have h4 := congrArg ufEv1 h3
  simp only [map_mul, map_neg, map_natCast, map_pow, ufEv1_algebraMap, ufEv1_Y, one_pow,
    map_ofNat, map_zero] at h4
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  push_cast at h4
  have h64 : (64 : ℝ) * (3 * n) ≠ 0 := by positivity
  rcases mul_eq_zero.1 (show ufTc n * (64 * (3 * n)) = 0 by linear_combination -h4) with h | h
  · exact h
  · exact absurd h h64

/-- **The formal Wronskian** `a(ε)b(−ε) + a(−ε)b(ε) = 2`. -/
theorem ufWronsk : ufA * ufTil ufB + ufTil ufA * ufB = 2 := by
  ext n
  rw [coeff_wronsk]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ufTc, ufAc_zero, ufBc_zero, ← map_ofNat PowerSeries.C 2]
    norm_num
  · rw [ufTc_eq n hn.ne', map_zero, zero_mul, ← map_ofNat PowerSeries.C 2,
      PowerSeries.coeff_C]
    simp [hn.ne']

/-! ### DLMF's coefficients 10.20.10–10.20.11 and the matching identity -/

/-- **DLMF 10.20.10** in `Q`: `A_k = ∑_{j ≤ 2k} (3/2)ʲ v_j ζ^{−3j/2} U_{2k−j}(p)`. -/
noncomputable def ufAk (k : ℕ) : UfQ :=
  ∑ j ∈ Finset.range (2 * k + 1), algebraMap ℝ UfQ ((3 / 2) ^ j * airyV j) * ufY ^ (3 * j) *
    Polynomial.aeval ufP (debyeUPoly (2 * k - j))

/-- **DLMF 10.20.11** in `Q`: `B_k = −ζ^{−1/2} ∑_{j ≤ 2k+1} (3/2)ʲ u_j ζ^{−3j/2} U_{2k−j+1}(p)`. -/
noncomputable def ufBk (k : ℕ) : UfQ :=
  -(ufY * ∑ j ∈ Finset.range (2 * k + 2), algebraMap ℝ UfQ ((3 / 2) ^ j * airyU j) *
    ufY ^ (3 * j) * Polynomial.aeval ufP (debyeUPoly (2 * k + 1 - j)))

/-- `𝒜 = ∑ A_k ε^{2k}`. -/
noncomputable def ufAA : PowerSeries UfQ :=
  PowerSeries.mk fun n => if Even n then ufAk (n / 2) else 0

/-- `𝓑 = ∑ B_k ε^{2k}`. -/
noncomputable def ufBB : PowerSeries UfQ :=
  PowerSeries.mk fun n => if Even n then ufBk (n / 2) else 0

theorem coeff_til (f : PowerSeries UfQ) (n : ℕ) :
    PowerSeries.coeff n (ufTil f) = (-1) ^ n * PowerSeries.coeff n f := by
  simp [PowerSeries.coeff_rescale]

/-- `coeff_n(b̃𝒰) = ∑_{j ≤ n} (3/2)ʲ v_j y^{3j} U_{n−j}`. -/
theorem coeff_bt_U (n : ℕ) : PowerSeries.coeff n (ufTil ufB * ufU) =
    ∑ j ∈ Finset.range (n + 1), algebraMap ℝ UfQ ((3 / 2) ^ j * airyV j) * ufY ^ (3 * j) *
      Polynomial.aeval ufP (debyeUPoly (n - j)) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (ufTil ufB) * PowerSeries.coeff j ufU)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_til]
  simp only [ufB, ufU, PowerSeries.coeff_mk, ufBc]
  simp only [map_mul, map_pow, map_neg, map_one]
  have : ((-1 : UfQ) ^ j) * (-1) ^ j = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  linear_combination (algebraMap ℝ UfQ (airyV j) * algebraMap ℝ UfQ (3 / 2) ^ j * ufY ^ (3 * j) *
    Polynomial.aeval ufP (debyeUPoly (n - j))) * this

/-- `coeff_n(ã𝒰) = ∑_{j ≤ n} (3/2)ʲ u_j y^{3j} U_{n−j}`. -/
theorem coeff_at_U (n : ℕ) : PowerSeries.coeff n (ufTil ufA * ufU) =
    ∑ j ∈ Finset.range (n + 1), algebraMap ℝ UfQ ((3 / 2) ^ j * airyU j) * ufY ^ (3 * j) *
      Polynomial.aeval ufP (debyeUPoly (n - j)) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (ufTil ufA) * PowerSeries.coeff j ufU)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_til]
  simp only [ufA, ufU, PowerSeries.coeff_mk, ufAc]
  simp only [map_mul, map_pow, map_neg, map_one]
  have : ((-1 : UfQ) ^ j) * (-1) ^ j = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  linear_combination (algebraMap ℝ UfQ (airyU j) * algebraMap ℝ UfQ (3 / 2) ^ j * ufY ^ (3 * j) *
    Polynomial.aeval ufP (debyeUPoly (n - j))) * this

theorem neg_one_pow_even {n : ℕ} (h : Even n) : ((-1 : UfQ) ^ n) = 1 := by
  obtain ⟨k, rfl⟩ := h; rw [← two_mul, pow_mul]; norm_num
theorem neg_one_pow_odd {n : ℕ} (h : ¬Even n) : ((-1 : UfQ) ^ n) = -1 := by
  obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.1 h; rw [pow_succ, pow_mul]; norm_num

/-- `2𝒜 = b̃𝒰 + b𝒰̃` (the even part). -/
theorem two_ufAA : 2 * ufAA = ufTil ufB * ufU + ufTil (ufTil ufB * ufU) := by
  ext n
  rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul, map_add, coeff_til, coeff_bt_U]
  simp only [ufAA, PowerSeries.coeff_mk]
  split_ifs with h
  · rw [neg_one_pow_even h, ufAk, Nat.two_mul_div_two_of_even h]; ring
  · rw [neg_one_pow_odd h]; ring

/-- `2εw𝓑 = −(ã𝒰 − a𝒰̃)` (the odd part). -/
theorem two_ufBB : 2 * (PowerSeries.X * PowerSeries.C ufW * ufBB) =
    -(ufTil ufA * ufU - ufTil (ufTil ufA * ufU)) := by
  ext n
  rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul, map_neg, map_sub, coeff_til,
    coeff_at_U]
  rcases n with _ | m
  · simp
  · rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
    simp only [ufBB, PowerSeries.coeff_mk]
    split_ifs with h
    · have h1 : ¬Even (m + 1) := by rw [Nat.even_add_one]; exact not_not.2 h
      rw [neg_one_pow_odd h1, ufBk, Nat.two_mul_div_two_of_even h,
        show m + 1 + 1 = m + 2 from rfl]
      linear_combination (-2 * ∑ j ∈ Finset.range (m + 2), algebraMap ℝ UfQ ((3 / 2) ^ j * airyU j) *
        ufY ^ (3 * j) * Polynomial.aeval ufP (debyeUPoly (m + 1 - j))) * ufW_mul_ufY
    · have h1 : Even (m + 1) := by rw [Nat.even_add_one]; exact h
      rw [neg_one_pow_even h1]; ring

/-- **The matching identity** `a𝒜 − εwb𝓑 = 𝒰`: DLMF's 10.20.10–10.20.11 are exactly the
coefficients for which the Airy series reproduce Debye's series. -/
theorem ufMatch : ufA * ufAA - PowerSeries.X * PowerSeries.C ufW * ufB * ufBB = ufU := by
  have h1 := two_ufAA
  have h2 := two_ufBB
  have hW := ufWronsk
  simp only [map_mul] at h1 h2
  have hTA : ufTil (ufTil ufA) = ufA := by
    ext n; simp only [coeff_til, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
  have hTB : ufTil (ufTil ufB) = ufB := by
    ext n; simp only [coeff_til, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
  rw [hTA] at h2
  rw [hTB] at h1
  have key : 2 * (ufA * ufAA - PowerSeries.X * PowerSeries.C ufW * ufB * ufBB) = 2 * ufU := by
    linear_combination ufA * h1 - ufB * h2 + ufU * hW
  have h12 : (PowerSeries.C (algebraMap ℝ UfQ (1 / 2))) * 2 = 1 := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul, ← map_ofNat (algebraMap ℝ UfQ) 2, ← map_mul]
    norm_num
  linear_combination (PowerSeries.C (algebraMap ℝ UfQ (1 / 2))) * key +
    -(ufA * ufAA - PowerSeries.X * PowerSeries.C ufW * ufB * ufBB - ufU) * h12

/-! ### The residual identity (the formal §2.8(iii) computation) -/

/-- `16ψ − 5y⁴ = 4w²p²(1 − p²)(5p² − 1)`. -/
noncomputable def ufS : UfQ := 4 * ufW ^ 2 * (ufP ^ 2 * (1 - ufP ^ 2)) * (5 * ufP ^ 2 - 1)

/-- `4b = 4a − εy(4a′ − y²a)` (the Airy series for `Ai′`, times 4). -/
noncomputable def ufBeta : PowerSeries UfQ :=
  4 * ufA - PowerSeries.X * PowerSeries.C ufY * (4 * ufDD ufA - PowerSeries.C ufY ^ 2 * ufA)

/-- Bessel's equation in the `ζ` variable, conjugated by `e^{−νξ}ζ^{−1/4}` and scaled by `16ε`. -/
noncomputable def ufMop (G : PowerSeries UfQ) : PowerSeries UfQ :=
  32 * PowerSeries.C ufW * ufDD G - PowerSeries.X * (16 * ufDD (ufDD G) -
    8 * PowerSeries.C ufY ^ 2 * ufDD G - PowerSeries.C ufS * G)

theorem ufD_DY : 2 * ufD (ufD ufY) = -3 * ufY ^ 2 * ufD ufY := by
  have h := congrArg ufD ufD_Y
  rw [ufD_two_mul, map_neg, Derivation.leibniz_pow, smul_eq_mul] at h
  rw [h]; push_cast; ring

theorem ufD_DW : 2 * ufD (ufD ufW) = ufD ufY := by
  have h := congrArg ufD ufD_W
  rwa [ufD_two_mul] at h

theorem ufC_DDY : 2 * PowerSeries.C (ufD (ufD ufY)) =
    -3 * PowerSeries.C ufY ^ 2 * PowerSeries.C (ufD ufY) := by
  have h := congrArg PowerSeries.C ufD_DY
  simp only [map_mul, map_neg, map_pow, map_ofNat] at h
  exact h

theorem ufC_DDW : 2 * PowerSeries.C (ufD (ufD ufW)) = PowerSeries.C (ufD ufY) := by
  have h := congrArg PowerSeries.C ufD_DW
  simp only [map_mul, map_ofNat] at h
  exact h

/-- **The residual identity**: for plain series `P`, `Q`, Bessel's operator applied to
`aP − εwbQ` is `−εa(P″ − ψP + Q + 2ζQ′) + wb(ε²(Q″ − ψQ) + 2P′)` (times `16 · 4`). -/
theorem ufResid (P Q : PowerSeries UfQ) :
    ufMop (4 * ufA * P - PowerSeries.X * PowerSeries.C ufW * ufBeta * Q) =
      -4 * PowerSeries.X * ufA * (16 * ufDD (ufDD P) -
        (5 * PowerSeries.C ufY ^ 4 + PowerSeries.C ufS) * P + 16 * Q +
          32 * PowerSeries.C ufW ^ 2 * ufDD Q) +
      PowerSeries.C ufW * ufBeta * (PowerSeries.X ^ 2 * (16 * ufDD (ufDD Q) -
        (5 * PowerSeries.C ufY ^ 4 + PowerSeries.C ufS) * Q) + 32 * ufDD P) := by
  have hA := ufA_eq'
  have hA1 := congrArg ufDD ufA_eq'
  have hDDY := ufC_DDY
  have hDDW := ufC_DDW
  simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, map_add, map_sub,
    ufDD_C, ufDD_X, ufDD_ofNat, mul_zero, add_zero, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub,
    pow_one] at hA1
  simp only [ufMop, ufBeta, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, map_add,
    map_sub, ufDD_C, ufDD_X, ufDD_ofNat, mul_zero, add_zero, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.reduceSub, pow_one]
  linear_combination (4*Q*(PowerSeries.C ufW)*PowerSeries.X^2*(PowerSeries.C ufY)) * hA1 +
    (8*(PowerSeries.C (ufD ufW))*Q*PowerSeries.X^2*(PowerSeries.C ufY) + 8*(PowerSeries.C (ufD ufY))*Q*(PowerSeries.C ufW)*PowerSeries.X^2 + 4*P - Q*(PowerSeries.C ufW)*PowerSeries.X^2*(PowerSeries.C ufY)^3 - 4*Q*(PowerSeries.C ufW)*PowerSeries.X + 8*(ufDD Q)*(PowerSeries.C ufW)*PowerSeries.X^2*(PowerSeries.C ufY)) * hA +
    (48*(PowerSeries.C (ufD (ufD ufY)))*Q*PowerSeries.X^3*(PowerSeries.C ufY)*(ufA) - 32*(PowerSeries.C (ufD ufW))*Q*PowerSeries.X^2*(PowerSeries.C ufY)^2*(ufA) - 256*(PowerSeries.C (ufD ufW))*Q*PowerSeries.X^2*(ufDD ufA) + 96*(PowerSeries.C (ufD ufY))^2*Q*PowerSeries.X^3*(ufA) - 96*(PowerSeries.C (ufD ufY))*Q*(PowerSeries.C ufW)*PowerSeries.X^2*(PowerSeries.C ufY)*(ufA) + 96*(PowerSeries.C (ufD ufY))*Q*PowerSeries.X^3*(PowerSeries.C ufY)^3*(ufA) + 96*(PowerSeries.C (ufD ufY))*Q*PowerSeries.X^3*(PowerSeries.C ufY)*(ufDD ufA) - 96*(PowerSeries.C (ufD ufY))*Q*PowerSeries.X^2*(ufA) + 96*(PowerSeries.C (ufD ufY))*(ufDD Q)*PowerSeries.X^3*(PowerSeries.C ufY)*(ufA) - 32*(ufDD P)*PowerSeries.X*(PowerSeries.C ufY)^2*(ufA) + 128*(ufDD P)*PowerSeries.X*(ufDD ufA) + 64*Q*(PowerSeries.C ufW)*PowerSeries.X^2*(PowerSeries.C ufY)^2*(ufDD ufA) + 64*Q*PowerSeries.X^2*(PowerSeries.C ufY)*(ufDD ufA) - 64*Q*PowerSeries.X*(ufA) - 32*(ufDD Q)*(PowerSeries.C ufW)*PowerSeries.X^2*(PowerSeries.C ufY)^2*(ufA) - 128*(ufDD Q)*(PowerSeries.C ufW)*PowerSeries.X^2*(ufDD ufA) + 32*(ufDD Q)*PowerSeries.X^3*(PowerSeries.C ufY)^4*(ufA) + 64*(ufDD Q)*PowerSeries.X^3*(PowerSeries.C ufY)^2*(ufDD ufA) - 64*(ufDD Q)*PowerSeries.X^2*(PowerSeries.C ufY)*(ufA)) * ufC_WY +
    (48*(PowerSeries.C (ufD ufW))*Q*PowerSeries.X^3*(PowerSeries.C ufY)^2*(ufA) - 64*(PowerSeries.C (ufD ufW))*Q*PowerSeries.X^3*(ufDD ufA) + 48*(PowerSeries.C (ufD ufY))*Q*PowerSeries.X^3*(ufA) - 64*Q*(PowerSeries.C ufW)^2*PowerSeries.X^2*(ufDD ufA) - 8*Q*PowerSeries.X^3*(PowerSeries.C ufY)^3*(ufA) + 32*Q*PowerSeries.X^3*(PowerSeries.C ufY)*(ufDD ufA) - 32*Q*PowerSeries.X^2*(ufA) - 64*(ufDD Q)*(PowerSeries.C ufW)*PowerSeries.X^3*(ufDD ufA) + 48*(ufDD Q)*PowerSeries.X^3*(PowerSeries.C ufY)*(ufA)) * ufC_DY +
    (-64*Q*(PowerSeries.C ufW)*PowerSeries.X*(ufA) - 8*Q*PowerSeries.X^3*(PowerSeries.C ufY)^5*(ufA) + 32*Q*PowerSeries.X^3*(PowerSeries.C ufY)^3*(ufDD ufA) - 32*Q*PowerSeries.X^2*(PowerSeries.C ufY)^2*(ufA) - 64*Q*PowerSeries.X^2*(ufDD ufA) + 16*(ufDD Q)*PowerSeries.X^3*(PowerSeries.C ufY)^3*(ufA) - 64*(ufDD Q)*PowerSeries.X^3*(PowerSeries.C ufY)*(ufDD ufA) + 64*(ufDD Q)*PowerSeries.X^2*(ufA)) * ufC_DW +
    (-32*Q*(PowerSeries.C ufW)*PowerSeries.X^3*(ufDD ufA) + 24*Q*PowerSeries.X^3*(PowerSeries.C ufY)*(ufA)) * hDDY +
    (8*Q*PowerSeries.X^3*(PowerSeries.C ufY)^3*(ufA) - 32*Q*PowerSeries.X^3*(PowerSeries.C ufY)*(ufDD ufA) + 32*Q*PowerSeries.X^2*(ufA)) * hDDW

/-! ### The recurrences 2.8.17–2.8.18 for DLMF's `A_k`, `B_k` -/

/-- `R₁ = 16(𝒜″ − ψ𝒜 + 𝓑 + 2ζ𝓑′)`. -/
noncomputable def ufR1 : PowerSeries UfQ :=
  16 * ufDD (ufDD ufAA) - (5 * PowerSeries.C ufY ^ 4 + PowerSeries.C ufS) * ufAA + 16 * ufBB +
    32 * PowerSeries.C ufW ^ 2 * ufDD ufBB

/-- `R₂ = 16(ε²(𝓑″ − ψ𝓑) + 2𝒜′)`. -/
noncomputable def ufR2 : PowerSeries UfQ :=
  PowerSeries.X ^ 2 * (16 * ufDD (ufDD ufBB) - (5 * PowerSeries.C ufY ^ 4 + PowerSeries.C ufS) *
    ufBB) + 32 * ufDD ufAA

theorem ufBeta_eq : ufBeta = 4 * ufB := by rw [ufB_eq']; rfl

theorem ufMop_U : ufMop ufU = 0 := by
  have h := ufU_eq
  simp only [map_mul, map_ofNat, map_pow, map_sub, map_one] at h
  rw [ufMop, ufS]
  simp only [map_mul, map_sub, map_ofNat, map_pow, map_one]
  linear_combination h

theorem ufMop_smul4 (G : PowerSeries UfQ) : ufMop (4 * G) = 4 * ufMop G := by
  simp only [ufMop, Derivation.leibniz, smul_eq_mul, ufDD_ofNat, mul_zero, add_zero]
  ring

theorem ufTil_AA : ufTil ufAA = ufAA := by
  ext n
  rw [coeff_til]
  simp only [ufAA, PowerSeries.coeff_mk]
  split_ifs with h
  · rw [neg_one_pow_even h, one_mul]
  · rw [mul_zero]

theorem ufTil_BB : ufTil ufBB = ufBB := by
  ext n
  rw [coeff_til]
  simp only [ufBB, PowerSeries.coeff_mk]
  split_ifs with h
  · rw [neg_one_pow_even h, one_mul]
  · rw [mul_zero]

theorem ufTil_R1 : ufTil ufR1 = ufR1 := by
  simp only [ufR1, map_add, map_sub, map_mul, map_pow, map_ofNat, ufTil_C, ← ufDD_til, ufTil_AA,
    ufTil_BB]

theorem ufTil_R2 : ufTil ufR2 = ufR2 := by
  simp only [ufR2, map_add, map_sub, map_mul, map_pow, map_ofNat, ufTil_C, ← ufDD_til, ufTil_AA,
    ufTil_BB, ufTil_X]
  ring

theorem ufX_mul_eq_zero {f : PowerSeries UfQ} (h : PowerSeries.X * f = 0) : f = 0 := by
  ext n
  have := congrArg (PowerSeries.coeff (n + 1)) h
  rwa [PowerSeries.coeff_succ_X_mul, map_zero] at this

/-- `−εaR₁ + wbR₂ = 0`. -/
theorem ufResid_zero : -PowerSeries.X * ufA * ufR1 + PowerSeries.C ufW * ufB * ufR2 = 0 := by
  have hm := ufMatch
  have hr := ufResid ufAA ufBB
  have hG : 4 * ufA * ufAA - PowerSeries.X * PowerSeries.C ufW * ufBeta * ufBB = 4 * ufU := by
    rw [ufBeta_eq]; linear_combination 4 * hm
  rw [hG, ufMop_smul4, ufMop_U, ufBeta_eq] at hr
  have h4 : 4 * (-PowerSeries.X * ufA * ufR1 + PowerSeries.C ufW * ufB * ufR2) = 0 := by
    rw [ufR1, ufR2]; linear_combination -hr
  have h14 : (PowerSeries.C (algebraMap ℝ UfQ (1 / 4))) * 4 = 1 := by
    rw [← map_ofNat PowerSeries.C 4, ← map_mul, ← map_ofNat (algebraMap ℝ UfQ) 4, ← map_mul]
    norm_num
  linear_combination (PowerSeries.C (algebraMap ℝ UfQ (1 / 4))) * h4 -
    (-PowerSeries.X * ufA * ufR1 + PowerSeries.C ufW * ufB * ufR2) * h14

theorem ufR1_eq_zero : ufR1 = 0 := by
  have h := ufResid_zero
  have ht := congrArg ufTil h
  simp only [map_add, map_mul, map_neg, ufTil_X, ufTil_C, ufTil_R1, ufTil_R2, map_zero] at ht
  have hW := ufWronsk
  have : PowerSeries.X * (2 * ufR1) = 0 := by
    linear_combination -(ufTil ufB) * h + ufB * ht - PowerSeries.X * ufR1 * hW
  have h2 := ufX_mul_eq_zero this
  have h12 : (PowerSeries.C (algebraMap ℝ UfQ (1 / 2))) * 2 = 1 := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul, ← map_ofNat (algebraMap ℝ UfQ) 2, ← map_mul]
    norm_num
  linear_combination (PowerSeries.C (algebraMap ℝ UfQ (1 / 2))) * h2 - ufR1 * h12

theorem ufR2_eq_zero : ufR2 = 0 := by
  have h := ufResid_zero
  have ht := congrArg ufTil h
  simp only [map_add, map_mul, map_neg, ufTil_X, ufTil_C, ufTil_R1, ufTil_R2, map_zero] at ht
  have hW := ufWronsk
  have h2 : 2 * PowerSeries.C ufW * ufR2 = 0 := by
    linear_combination (ufTil ufA) * h + ufA * ht - PowerSeries.C ufW * ufR2 * hW
  have h12 : (PowerSeries.C (algebraMap ℝ UfQ (1 / 2))) * 2 = 1 := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul, ← map_ofNat (algebraMap ℝ UfQ) 2, ← map_mul]
    norm_num
  linear_combination (PowerSeries.C (algebraMap ℝ UfQ (1 / 2)) * PowerSeries.C ufY) * h2 -
    ufR2 * h12 - (PowerSeries.C (algebraMap ℝ UfQ (1 / 2)) * 2 * ufR2) * ufC_WY

/-- **2.8.17 for DLMF's coefficients** (in `Q`):
`16(A_k″ − ψA_k + B_k + 2ζB_k′) = 0`, `16ψ = 5y⁴ + S`, `ζ = w²`. -/
theorem ufAk_rec1 (k : ℕ) :
    16 * ufD (ufD (ufAk k)) - (5 * ufY ^ 4 + ufS) * ufAk k + 16 * ufBk k +
      32 * ufW ^ 2 * ufD (ufBk k) = 0 := by
  have h := congrArg (PowerSeries.coeff (2 * k)) ufR1_eq_zero
  have he : Even (2 * k) := even_two_mul k
  simp only [ufR1, add_mul, map_add, map_sub, ← map_ofNat PowerSeries.C, ← map_pow, ← map_mul,
    PowerSeries.coeff_C_mul, coeff_psDer, ufAA, ufBB, PowerSeries.coeff_mk, he,
    ↓reduceIte, Nat.mul_div_cancel_left k two_pos, map_zero] at h
  linear_combination h

/-- **2.8.18 for DLMF's coefficients** (in `Q`): `16(B_k″ − ψB_k) + 32A_{k+1}′ = 0`. -/
theorem ufAk_rec2 (k : ℕ) :
    16 * ufD (ufD (ufBk k)) - (5 * ufY ^ 4 + ufS) * ufBk k + 32 * ufD (ufAk (k + 1)) = 0 := by
  have h := congrArg (PowerSeries.coeff (2 * k + 2)) ufR2_eq_zero
  have he : Even (2 * k) := even_two_mul k
  have he2 : Even (2 * k + 2) := by rw [show 2 * k + 2 = 2 * (k + 1) by ring]; exact even_two_mul _
  rw [ufR2, map_add, show 2 * k + 2 = 2 * k + 2 from rfl, PowerSeries.coeff_X_pow_mul'] at h
  simp only [show 2 ≤ 2 * k + 2 by omega, ↓reduceIte, Nat.add_sub_cancel] at h
  simp only [add_mul, map_add, map_sub, ← map_ofNat PowerSeries.C, ← map_pow, ← map_mul,
    PowerSeries.coeff_C_mul, coeff_psDer, ufAA, ufBB, PowerSeries.coeff_mk, he, he2, ↓reduceIte,
    Nat.mul_div_cancel_left k two_pos, map_zero] at h
  rw [show (2 * k + 2) / 2 = k + 1 by omega] at h
  linear_combination h

end Azurite.DLMF
