/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter2.Section8CaseII

@[expose] public section

/-!
# The formal residual of 2.8.15 for complex variables

The complex analogue of `CaseIIData.dlmf_2_8_15_formal` (`Section8CaseII`), written in a variable `z`
with `ζ = ζ(z)` and `d/dz = ζ′(z) d/dζ`: the primed functions `A′`, `B′`, … are the
`ζ`-derivatives. With `c³ = u²` (`c = u^{2/3}`) and any solution `𝒜″(t) = t𝒜(t)`,
`W = 𝒜(cζ)∑_{s<n} A_s/c^{3s} + 𝒜′(cζ)∑_{s<n−1} B_s/(c^{3s}c²)` satisfies
`d²W/dζ² = (c³ζ + ψ)W + c^{−3(n−1)}(A″_{n−1} − ψA_{n−1})𝒜(cζ)`.
-/

open Filter Topology Set

namespace Azurite.DLMF

/-- Hypotheses of §2.8(iii) in a complex variable `z` (`ζ`-derivatives via `ζ′`). -/
structure CaseIIDataC (U : Set ℂ) (ζ ζ' ψ : ℂ → ℂ) (A A' A'' B B' B'' : ℕ → ℂ → ℂ) (n : ℕ) :
    Prop where
  zeta_deriv : ∀ x ∈ U, HasDerivAt ζ (ζ' x) x
  A'_zero : ∀ x ∈ U, A' 0 x = 0
  A_deriv : ∀ s < n, ∀ x ∈ U, HasDerivAt (A s) (A' s x * ζ' x) x
  A'_deriv : ∀ s < n, ∀ x ∈ U, HasDerivAt (A' s) (A'' s x * ζ' x) x
  B_deriv : ∀ s, s + 1 < n → ∀ x ∈ U, HasDerivAt (B s) (B' s x * ζ' x) x
  B'_deriv : ∀ s, s + 1 < n → ∀ x ∈ U, HasDerivAt (B' s) (B'' s x * ζ' x) x
  Beq : ∀ s, s + 1 < n → ∀ x ∈ U, B s x + 2 * ζ x * B' s x = ψ x * A s x - A'' s x
  Aeq : ∀ s, s + 1 < n → ∀ x ∈ U, 2 * A' (s + 1) x = -B'' s x + ψ x * B s x

/-- `∑_{s<n} A_s/c^{3s}`. -/
noncomputable def sumAc (A : ℕ → ℂ → ℂ) (c : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  ∑ s ∈ Finset.range n, A s x / (c ^ 3) ^ s

/-- `∑_{s<n−1} B_s/(c^{3s}c²)`. -/
noncomputable def sumBc (B : ℕ → ℂ → ℂ) (c : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  ∑ s ∈ Finset.range (n - 1), B s x / ((c ^ 3) ^ s * c ^ 2)

theorem hasDerivAt_sumAc {A A' : ℕ → ℂ → ℂ} {ζ' : ℂ → ℂ} {c : ℂ} {n : ℕ} {x : ℂ}
    (h : ∀ s < n, HasDerivAt (A s) (A' s x * ζ' x) x) :
    HasDerivAt (sumAc A c n) (sumAc A' c n x * ζ' x) x := by
  have := HasDerivAt.fun_sum (u := Finset.range n) (A := fun s y => A s y / (c ^ 3) ^ s)
    (A' := fun s => A' s x * ζ' x / (c ^ 3) ^ s) fun s hs =>
      (h s (Finset.mem_range.mp hs)).div_const _
  refine this.congr_deriv ?_
  simp only [sumAc, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem hasDerivAt_sumBc {B B' : ℕ → ℂ → ℂ} {ζ' : ℂ → ℂ} {c : ℂ} {n : ℕ} {x : ℂ}
    (h : ∀ s, s + 1 < n → HasDerivAt (B s) (B' s x * ζ' x) x) :
    HasDerivAt (sumBc B c n) (sumBc B' c n x * ζ' x) x := by
  have := HasDerivAt.fun_sum (u := Finset.range (n - 1))
    (A := fun s y => B s y / ((c ^ 3) ^ s * c ^ 2))
    (A' := fun s => B' s x * ζ' x / ((c ^ 3) ^ s * c ^ 2)) fun s hs =>
      (h s (by have := Finset.mem_range.mp hs; omega)).div_const _
  refine this.congr_deriv ?_
  simp only [sumBc, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

namespace CaseIIDataC

variable {U : Set ℂ} {ζ ζ' ψ : ℂ → ℂ} {A A' A'' B B' B'' : ℕ → ℂ → ℂ} {n : ℕ}
  (D : CaseIIDataC U ζ ζ' ψ A A' A'' B B' B'' n)
include D

/-- The coefficient of `𝒜`: `P″ − ψP + c²(Q + 2ζQ′) = c^{−3(n−1)}(A″_{n−1} − ψA_{n−1})`. -/
theorem coeff_Ai {c : ℂ} (hc : c ≠ 0) (hn : 1 ≤ n) {x : ℂ} (hx : x ∈ U) :
    sumAc A'' c n x - ψ x * sumAc A c n x + c ^ 2 * (sumBc B c n x + 2 * ζ x * sumBc B' c n x) =
      (A'' (n - 1) x - ψ x * A (n - 1) x) / (c ^ 3) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [sumAc, sumBc, Nat.add_sub_cancel, Finset.sum_range_succ]
  have hz : ∀ s ∈ Finset.range m, A'' s x / (c ^ 3) ^ s - ψ x * (A s x / (c ^ 3) ^ s) +
      (c ^ 2 * (B s x / ((c ^ 3) ^ s * c ^ 2)) +
        2 * ζ x * (B' s x / ((c ^ 3) ^ s * c ^ 2)) * c ^ 2) = 0 := by
    intro s hs
    have := D.Beq s (by have := Finset.mem_range.mp hs; omega) x hx
    have hus : (c ^ 3) ^ s ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hc)
    field_simp
    linear_combination this
  have hsum := Finset.sum_eq_zero hz
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  have e1 : ∑ i ∈ Finset.range m, 2 * ζ x * (B' i x / ((c ^ 3) ^ i * c ^ 2)) * c ^ 2 =
      c ^ 2 * (2 * ζ x * ∑ i ∈ Finset.range m, B' i x / ((c ^ 3) ^ i * c ^ 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e1, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  linear_combination hsum

/-- The coefficient of `𝒜′`: `Q″ − ψQ + 2cP′ = 0`. -/
theorem coeff_Ai' {c : ℂ} (hc : c ≠ 0) (hn : 1 ≤ n) {x : ℂ} (hx : x ∈ U) :
    sumBc B'' c n x - ψ x * sumBc B c n x + 2 * c * sumAc A' c n x = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [sumAc, sumBc, Nat.add_sub_cancel]
  rw [Finset.sum_range_succ', D.A'_zero x hx, zero_div, add_zero, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun s hs => ?_
  have := D.Aeq s (by have := Finset.mem_range.mp hs; omega) x hx
  have hus : (c ^ 3) ^ s ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hc)
  rw [pow_succ]
  field_simp
  linear_combination ((c ^ 3) ^ s * c ^ 3) * this

/-- **2.8.15 as a formal expansion, complex form**: with `W₁ = dW/dζ`,
`dW/dz = W₁ζ′` and `dW₁/dz = ((c³ζ + ψ)W + c^{−3(n−1)}(A″_{n−1} − ψA_{n−1})𝒜(cζ))ζ′`. -/
theorem formal (hn : 1 ≤ n) {Ai Ai' : ℂ → ℂ} (hA1 : ∀ t, HasDerivAt Ai (Ai' t) t)
    (hA2 : ∀ t, HasDerivAt Ai' (t * Ai t) t) {c : ℂ} (hc : c ≠ 0) {x : ℂ} (hx : x ∈ U) :
    HasDerivAt (fun y => Ai (c * ζ y) * sumAc A c n y + Ai' (c * ζ y) * sumBc B c n y)
      ((Ai (c * ζ x) * (sumAc A' c n x + c ^ 2 * ζ x * sumBc B c n x) +
        Ai' (c * ζ x) * (c * sumAc A c n x + sumBc B' c n x)) * ζ' x) x ∧
    HasDerivAt (fun y => Ai (c * ζ y) * (sumAc A' c n y + c ^ 2 * ζ y * sumBc B c n y) +
        Ai' (c * ζ y) * (c * sumAc A c n y + sumBc B' c n y))
      (((c ^ 3 * ζ x + ψ x) * (Ai (c * ζ x) * sumAc A c n x + Ai' (c * ζ x) * sumBc B c n x) +
        (A'' (n - 1) x - ψ x * A (n - 1) x) / (c ^ 3) ^ (n - 1) * Ai (c * ζ x)) * ζ' x) x := by
  have hZ := D.zeta_deriv x hx
  have hl : HasDerivAt (fun y => c * ζ y) (c * ζ' x) x := hZ.const_mul c
  have hAi := (hA1 (c * ζ x)).comp x hl
  have hAi' := (hA2 (c * ζ x)).comp x hl
  have hP := hasDerivAt_sumAc (c := c) fun s hs => D.A_deriv s hs x hx
  have hP' := hasDerivAt_sumAc (c := c) fun s hs => D.A'_deriv s hs x hx
  have hQ := hasDerivAt_sumBc (c := c) fun s hs => D.B_deriv s hs x hx
  have hQ' := hasDerivAt_sumBc (c := c) fun s hs => D.B'_deriv s hs x hx
  constructor
  · refine ((hAi.mul hP).add (hAi'.mul hQ)).congr_deriv ?_
    simp only [Function.comp_apply]
    ring
  · have hd := (hAi.mul (hP'.add (((hZ.const_mul (c ^ 2)).mul hQ)))).add
      (hAi'.mul ((hP.const_mul c).add hQ'))
    refine hd.congr_deriv ?_
    have e1 := D.coeff_Ai hc hn hx
    have e2 := D.coeff_Ai' hc hn hx
    simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply] at hd ⊢
    linear_combination ζ' x * Ai (c * ζ x) * e1 + ζ' x * Ai' (c * ζ x) * e2

end CaseIIDataC

end Azurite.DLMF
