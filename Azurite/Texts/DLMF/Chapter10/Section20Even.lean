/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20Formal

@[expose] public section

/-!
# The even part `ℝ[ζ, ζ⁻¹, q]` of `ℝ[w, w⁻¹, p]`

DLMF's `A_k`, `B_k` only involve monomials `w^a p^b` with `a + b` even, i.e. polynomials in
`ζ = w²`, `ζ⁻¹ = y²` and `q = wp = (ζ/(1 − z²))^{1/2}`. We reuse the ring `Q = ℝ[X₀, X₁, X₂]/(X₀X₁ − 1)`
with `X₀ = ζ`, `X₁ = ζ⁻¹`, `X₂ = q`, the derivation `d/dζ` (`ueD`: `dζ = 1`, `dζ⁻¹ = −ζ⁻²`,
`dq = qζ⁻¹/2 + q² − q⁴ζ⁻¹`, the ODE of `q`) and the map `ι : ζ ↦ w², ζ⁻¹ ↦ y², q ↦ wp` into the
`(w, y, p)` ring (`ueι`), which intertwines the derivations (`ufD_ueι`). DLMF's coefficients come
from explicit elements (`ueA`, `ueB`, `ueι_ueA`, `ueι_ueB`); this uses the parity of the Debye
polynomials (`debyeUPoly_parity`: `U_k(p)` has only powers `p^{k+2i}`).
-/

open MvPolynomial

namespace Azurite.DLMF

/-! ### Parity of the Debye polynomials -/

/-- `f` has only powers of the parity of `m`. -/
def PolyParity (m : ℕ) (f : Polynomial ℝ) : Prop := ∀ n, f.coeff n ≠ 0 → Even (m + n)

theorem PolyParity.add {m : ℕ} {f g : Polynomial ℝ} (hf : PolyParity m f) (hg : PolyParity m g) :
    PolyParity m (f + g) := fun n hn => by
  rw [Polynomial.coeff_add] at hn
  by_cases h : f.coeff n = 0
  · exact hg n (by simpa [h] using hn)
  · exact hf n h

theorem PolyParity.sub {m : ℕ} {f g : Polynomial ℝ} (hf : PolyParity m f) (hg : PolyParity m g) :
    PolyParity m (f - g) := fun n hn => by
  rw [Polynomial.coeff_sub] at hn
  by_cases h : f.coeff n = 0
  · exact hg n (by intro h'; simp [h, h'] at hn)
  · exact hf n h

theorem PolyParity.C_mul {m : ℕ} {f : Polynomial ℝ} (hf : PolyParity m f) (c : ℝ) :
    PolyParity m (Polynomial.C c * f) := fun n hn => by
  rw [Polynomial.coeff_C_mul] at hn
  exact hf n (right_ne_zero_of_mul hn)

theorem PolyParity.X_sq_mul {m : ℕ} {f : Polynomial ℝ} (hf : PolyParity m f) :
    PolyParity m (Polynomial.X ^ 2 * f) := fun n hn => by
  rcases Nat.lt_or_ge n 2 with h | h
  · simp [Polynomial.coeff_X_pow_mul', show ¬2 ≤ n by omega] at hn
  · simp only [Polynomial.coeff_X_pow_mul', h, ↓reduceIte] at hn
    have := hf _ hn
    obtain ⟨r, hr⟩ := this
    exact ⟨r + 1, by omega⟩

theorem PolyParity.derivative {m : ℕ} {f : Polynomial ℝ} (hf : PolyParity (m + 1) f) :
    PolyParity m (Polynomial.derivative f) := fun n hn => by
  rw [Polynomial.coeff_derivative] at hn
  have := hf (n + 1) (left_ne_zero_of_mul hn)
  obtain ⟨r, hr⟩ := this
  exact ⟨r - 1, by omega⟩

theorem polyParity_one : PolyParity 0 1 := fun n hn => by
  rw [Polynomial.coeff_one] at hn
  split_ifs at hn with h
  · rw [h]; exact ⟨0, rfl⟩
  · exact absurd rfl hn

/-- **`U_k(p)` contains only the powers `p^{k+2i}`**. -/
theorem debyeUPoly_parity (k : ℕ) : PolyParity k (debyeUPoly k) := by
  induction k with
  | zero => rw [debyeUPoly_zero]; exact polyParity_one
  | succ k ih =>
    -- the derivative has parity `k`
    have hd : PolyParity k (Polynomial.derivative (debyeUPoly (k + 1))) := by
      rw [derivative_debyeUPoly_succ]
      have h1 : PolyParity (k + 1) (Polynomial.derivative (debyeUPoly k)) := fun n hn => by
        rw [Polynomial.coeff_derivative] at hn
        obtain ⟨r, hr⟩ := ih (n + 1) (left_ne_zero_of_mul hn)
        exact ⟨r, by omega⟩
      have h2 : PolyParity (k + 1) (Polynomial.X ^ 2 * (1 - Polynomial.X ^ 2) *
          Polynomial.derivative (debyeUPoly k)) := by
        rw [mul_sub, mul_one, sub_mul, show Polynomial.X ^ 2 * Polynomial.X ^ 2 *
          Polynomial.derivative (debyeUPoly k) = Polynomial.X ^ 2 * (Polynomial.X ^ 2 *
            Polynomial.derivative (debyeUPoly k)) by ring]
        exact h1.X_sq_mul.sub h1.X_sq_mul.X_sq_mul
      have h3 : PolyParity k ((1 - Polynomial.C 5 * Polynomial.X ^ 2) * debyeUPoly k) := by
        rw [sub_mul, one_mul, mul_assoc]
        exact ih.sub (ih.X_sq_mul.C_mul 5)
      exact (h2.derivative.C_mul _).add (h3.C_mul _)
    intro n hn
    rcases n with _ | n
    · have := debyeUPoly_eval_zero k
      rw [← Polynomial.coeff_zero_eq_eval_zero] at this
      exact absurd this hn
    · have := hd n (by
        rw [Polynomial.coeff_derivative]
        exact mul_ne_zero hn (by positivity))
      obtain ⟨r, hr⟩ := this
      exact ⟨r + 1, by omega⟩

/-! ### `d/dζ` in the coordinates `ζ`, `ζ⁻¹`, `q` -/

/-- `dζ = 1`, `dζ⁻¹ = −ζ⁻²`, `dq = qζ⁻¹/2 + q² − q⁴ζ⁻¹`. -/
noncomputable def ueDpoly : Derivation ℝ UfPoly UfPoly :=
  mkDerivation ℝ ![1, -(X 1 ^ 2), C (1 / 2) * X 2 * X 1 + X 2 ^ 2 - X 2 ^ 4 * X 1]

theorem ueDpoly_rel : ueDpoly ufRel = -(X 1) * ufRel := by
  simp only [ufRel, ueDpoly, map_sub, Derivation.leibniz, mkDerivation_X, smul_eq_mul,
    Derivation.map_one_eq_zero]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem ueD_hd : ∀ x, Ideal.Quotient.mkₐ ℝ (Ideal.span {ufRel}) x = 0 →
    Ideal.Quotient.mkₐ ℝ (Ideal.span {ufRel}) (ueDpoly x) = 0 := fun x hx => by
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  rw [Derivation.leibniz, ueDpoly_rel, smul_eq_mul, smul_eq_mul]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ r (Ideal.mul_mem_left _ _
    (Ideal.mem_span_singleton_self _))) (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))

/-- `d/dζ` on `ℝ[ζ, ζ⁻¹, q]`. -/
noncomputable def ueD : Derivation ℝ UfQ UfQ :=
  Derivation.liftOfSurjective (Ideal.Quotient.mkₐ_surjective ℝ _) ueD_hd

theorem ueD_mk (x : UfPoly) : ueD (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (ueDpoly x) :=
  Derivation.liftOfSurjective_apply (Ideal.Quotient.mkₐ_surjective ℝ _) ueD_hd x

/-- `ι : ζ ↦ w², ζ⁻¹ ↦ y², q ↦ wp`. -/
noncomputable def ueι : UfQ →+* UfQ :=
  Ideal.Quotient.lift _ (aeval ![ufW ^ 2, ufY ^ 2, ufW * ufP]).toRingHom fun a ha => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, ufRel, map_sub, aeval_X,
      map_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show ufW ^ 2 * ufY ^ 2 = (ufW * ufY) ^ 2 by ring, ufW_mul_ufY]; ring

theorem ueι_mk (f : UfPoly) :
    ueι (Ideal.Quotient.mk _ f) = aeval ![ufW ^ 2, ufY ^ 2, ufW * ufP] f := rfl

theorem ueι_algebraMap (r : ℝ) : ueι (algebraMap ℝ UfQ r) = algebraMap ℝ UfQ r := by
  show ueι (Ideal.Quotient.mk _ (C r)) = _
  rw [ueι_mk, aeval_C]

theorem ueι_W : ueι ufW = ufW ^ 2 := by rw [ufW, ueι_mk, aeval_X]; rfl
theorem ueι_Y : ueι ufY = ufY ^ 2 := by rw [ufY, ueι_mk, aeval_X]; rfl
theorem ueι_P : ueι ufP = ufW * ufP := by rw [ufP, ueι_mk, aeval_X]; rfl

theorem ueD_W : ueD ufW = 1 := by
  rw [ufW, ueD_mk, ueDpoly, mkDerivation_X]; simp

theorem ueD_Y : ueD ufY = -ufY ^ 2 := by
  rw [ufY, ueD_mk, ueDpoly, mkDerivation_X]; simp

theorem ueD_P : 2 * ueD ufP = ufP * ufY + 2 * ufP ^ 2 - 2 * ufP ^ 4 * ufY := by
  rw [ufP, ueD_mk, ueDpoly, mkDerivation_X]
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, map_add, map_sub, map_mul,
    map_pow, uf_mk_C]
  rw [← ufP, ← ufY]
  linear_combination (ufP * ufY) * two_mul_half

theorem ufD_ueι_gen (i : Fin 3) :
    ufD (ueι (Ideal.Quotient.mk _ (X i))) = ueι (ueD (Ideal.Quotient.mk _ (X i))) := by
  fin_cases i
  · show ufD (ueι ufW) = ueι (ueD ufW)
    rw [ueι_W, ueD_W, map_one, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    linear_combination ufW * ufD_W + ufW_mul_ufY
  · show ufD (ueι ufY) = ueι (ueD ufY)
    rw [ueD_Y, map_neg, map_pow, ueι_Y, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    linear_combination ufY * ufD_Y
  · show ufD (ueι ufP) = ueι (ueD ufP)
    have h := congrArg ueι ueD_P
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, ueι_P, ueι_Y] at h
    rw [ueι_P, Derivation.leibniz, ufD_P, smul_eq_mul, smul_eq_mul]
    set a := algebraMap ℝ UfQ (1 / 2)
    linear_combination a * (-h + ufP * ufD_W - ufP * ufY * ufW_mul_ufY +
        2 * ufW ^ 2 * ufP ^ 4 * (ufW * ufY + 1) * ufW_mul_ufY) +
      -(ufW * (ufW * ufP ^ 2 * (1 - ufP ^ 2)) + ufP * ufD ufW - ueι (ueD ufP)) * two_mul_half

/-- **`ι` intertwines the derivations**: `d(ιx)/dζ = ι(dx/dζ)`. -/
theorem ufD_ueι (x : UfQ) : ufD (ueι x) = ueι (ueD x) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [uf_mk_C, ueι_algebraMap, Derivation.map_algebraMap, Derivation.map_algebraMap, map_zero]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, hp, ufD_ueι_gen i]

/-! ### DLMF's coefficients in the even coordinates -/

/-- `∑ₙ fₙ qⁿ ζ^{−(s+n)/2}`, the even form of `y^s f(p)`. -/
noncomputable def ueSum (s : ℕ) (f : Polynomial ℝ) : UfQ :=
  ∑ n ∈ Finset.range (f.natDegree + 1), algebraMap ℝ UfQ (f.coeff n) * ufP ^ n * ufY ^ ((s + n) / 2)

theorem ueι_ueSum {s : ℕ} {f : Polynomial ℝ} (h : ∀ n, f.coeff n ≠ 0 → Even (s + n)) :
    ueι (ueSum s f) = ufY ^ s * Polynomial.aeval ufP f := by
  rw [ueSum, map_sum, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, ueι_algebraMap, ueι_P, ueι_Y, Algebra.smul_def]
  by_cases hc : f.coeff n = 0
  · rw [hc, map_zero]; ring
  · obtain ⟨m, hm⟩ := h n hc
    rw [show (s + n) / 2 = m by omega, ← pow_mul,
      show 2 * m = s + n by omega, pow_add, mul_pow]
    have : (ufW * ufY) ^ n = 1 := by rw [ufW_mul_ufY, one_pow]
    linear_combination (algebraMap ℝ UfQ (f.coeff n) * ufP ^ n * ufY ^ s) * this

/-- `A_k` in the coordinates `ζ`, `ζ⁻¹`, `q`. -/
noncomputable def ueA (k : ℕ) : UfQ :=
  ∑ j ∈ Finset.range (2 * k + 1), algebraMap ℝ UfQ ((3 / 2) ^ j * airyV j) *
    ueSum (3 * j) (debyeUPoly (2 * k - j))

/-- `B_k` in the coordinates `ζ`, `ζ⁻¹`, `q`. -/
noncomputable def ueB (k : ℕ) : UfQ :=
  -∑ j ∈ Finset.range (2 * k + 2), algebraMap ℝ UfQ ((3 / 2) ^ j * airyU j) *
    ueSum (3 * j + 1) (debyeUPoly (2 * k + 1 - j))

theorem ueι_ueA (k : ℕ) : ueι (ueA k) = ufAk k := by
  rw [ueA, ufAk, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ 2 * k := by have := Finset.mem_range.1 hj; omega
  rw [map_mul, ueι_algebraMap, ueι_ueSum fun n hn => ?_]
  · ring
  · have := debyeUPoly_parity (2 * k - j) n hn
    rw [Nat.even_iff] at this ⊢; omega

theorem ueι_ueB (k : ℕ) : ueι (ueB k) = ufBk k := by
  rw [ueB, ufBk, map_neg, map_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ 2 * k + 1 := by have := Finset.mem_range.1 hj; omega
  rw [map_mul, ueι_algebraMap, ueι_ueSum fun n hn => ?_]
  · ring
  · have := debyeUPoly_parity (2 * k + 1 - j) n hn
    rw [Nat.even_iff] at this ⊢; omega

/-- `16ψ` in the even coordinates: `5ζ⁻² + 4q²(1 − q²ζ⁻¹)(5q²ζ⁻¹ − 1)`. -/
noncomputable def uePsi16 : UfQ :=
  5 * ufY ^ 2 + 4 * ufP ^ 2 * (1 - ufP ^ 2 * ufY) * (5 * ufP ^ 2 * ufY - 1)

theorem ueι_uePsi16 : ueι uePsi16 = 5 * ufY ^ 4 + ufS := by
  simp only [uePsi16, ufS, map_add, map_mul, map_sub, map_pow, map_ofNat, map_one, ueι_P, ueι_Y]
  linear_combination (24 * ufW ^ 2 * ufP ^ 4 * (ufW * ufY + 1) -
    20 * ufW ^ 2 * ufP ^ 6 * (ufW * ufY + 1) * (ufW ^ 2 * ufY ^ 2 + 1)) * ufW_mul_ufY

end Azurite.DLMF
