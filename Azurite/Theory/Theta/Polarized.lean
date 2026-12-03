/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Theta.Period
public import Azurite.Theory.Theta.Symplectic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-!
# Theta functions for a polarized lattice

`docs/schneider_beta_plan.md`, F2.  On `V = ℂ^g` let `H(z, w) = Σ h_k z_k conj(w_k)` with
`h_k > 0` (`herm`) and `E = Im H` (`altForm`).  Let `Λ` be a subgroup on which `E` is
integer-valued and which is `E`-total (`E(v, Λ) = 0` implies `v = 0`).

* `exists_quadratic_lower_bound`: a positive continuous quadratic function on `ℝ^g` is bounded
  below by `c·|x|²`.
* **`exists_theta_of_polarization`**: there are a period matrix (`ThetaData g`), a `ℂ`-basis
  `e_j` of `V` with coordinates `ζ`, such that `θ = ϑ ∘ ζ` satisfies, for every `λ ∈ Λ`,
  `θ(z + λ) = exp(2πi(ℓ_λ(z) + q_λ))·θ(z)` with `ℓ_λ(z) = Σ_j E(e_j, λ)·ζ_j(z)`; `H` is real on
  the `e_j`.
* `sum_ell_smul`: if `Σ_t E(v, c_t)·D_t = v` for all `v`, then `Σ_t ℓ_{c_t}(z)·D_t = z`.

Proof: a symplectic family `e_i, f_i` (`exists_symplectic`); the `e_i` are `ℂ`-independent
because `H` is real on their real span and positive; `f_j = Σ Ω_{jk}e_k`; with
`𝐇 = (H(e_i, e_k))` (real, symmetric) the relations `E(f_j, e_i) = δ_{ji}`, `E(f_i, f_j) = 0`
read `(Im Ω)𝐇 = 1` and `Re Ω` symmetric; `xᵀ(Im Ω)x = H(w, w)` for `w = Σ ((Im Ω)x)_j e_j`.
-/

namespace Azurite.Theta

open Complex Module
open scoped ContDiff

variable {g : ℕ}

/-! ### Quadratic lower bounds -/

theorem exists_quadratic_lower_bound (Q : (Fin g → ℝ) → ℝ) (hQc : Continuous Q)
    (hQh : ∀ (t : ℝ) (x : Fin g → ℝ), Q (t • x) = t ^ 2 * Q x)
    (hQp : ∀ x : Fin g → ℝ, x ≠ 0 → 0 < Q x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin g → ℝ, c * ∑ j, x j ^ 2 ≤ Q x := by
  have hQ0 : Q 0 = 0 := by simpa using hQh 0 0
  have hr : ∀ x : Fin g → ℝ, x ≠ 0 → 0 < ∑ j, x j ^ 2 := by
    intro x hx
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    exact lt_of_lt_of_le (by positivity)
      (Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j))
  let S : Set (Fin g → ℝ) := {x | ∑ j, x j ^ 2 = 1}
  have hnorm : ∀ x : Fin g → ℝ, x ≠ 0 → (Real.sqrt (∑ j, x j ^ 2))⁻¹ • x ∈ S := by
    intro x hx
    have h1 := hr x hx
    show ∑ j, ((Real.sqrt (∑ j, x j ^ 2))⁻¹ • x) j ^ 2 = 1
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow,
      Real.sq_sqrt h1.le]
    exact inv_mul_cancel₀ h1.ne'
  have hSc : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_eq (by fun_prop) continuous_const) ?_
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, fun x hx => ?_⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have h1 : x j ^ 2 ≤ ∑ j, x j ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
    have h2 : ∑ j, x j ^ 2 = 1 := hx
    rw [h2] at h1
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x j + 1)], by nlinarith [sq_nonneg (x j - 1)]⟩
  by_cases hS : S.Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := hSc.exists_isMinOn hS hQc.continuousOn
    have hx₀' : x₀ ≠ 0 := by
      rintro rfl
      have : ∑ j : Fin g, ((0 : Fin g → ℝ) j) ^ 2 = 1 := hx₀
      simp at this
    refine ⟨Q x₀, hQp x₀ hx₀', fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx, hQ0]
    · have h1 := hr x hx
      have h2 : Q x₀ ≤ Q ((Real.sqrt (∑ j, x j ^ 2))⁻¹ • x) := hmin (hnorm x hx)
      rw [hQh, inv_pow, Real.sq_sqrt h1.le] at h2
      rw [← div_eq_inv_mul, le_div_iff₀ h1] at h2
      exact h2
  · refine ⟨1, one_pos, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx, hQ0]
    · exact absurd ⟨_, hnorm x hx⟩ hS

/-! ### The forms -/

section Forms

variable {ι : Type*} [Fintype ι]

/-- The Hermitian form `Σ h_k z_k conj(w_k)`. -/
noncomputable def herm (h : ι → ℝ) (z w : ι → ℂ) : ℂ :=
  ∑ k, (h k : ℂ) * z k * (starRingEnd ℂ) (w k)

theorem herm_add_left (h : ι → ℝ) (z z' w : ι → ℂ) :
    herm h (z + z') w = herm h z w + herm h z' w := by
  simp [herm, mul_add, add_mul, Finset.sum_add_distrib]

theorem herm_add_right (h : ι → ℝ) (z w w' : ι → ℂ) :
    herm h z (w + w') = herm h z w + herm h z w' := by
  simp [herm, mul_add, Finset.sum_add_distrib]

theorem herm_smul_left (h : ι → ℝ) (c : ℂ) (z w : ι → ℂ) :
    herm h (c • z) w = c * herm h z w := by
  simp only [herm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem herm_smul_right (h : ι → ℝ) (c : ℂ) (z w : ι → ℂ) :
    herm h z (c • w) = (starRingEnd ℂ) c * herm h z w := by
  simp only [herm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, map_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem herm_sum_left {κ : Type*} (s : Finset κ) (h : ι → ℝ) (z : κ → ι → ℂ)
    (w : ι → ℂ) : herm h (∑ i ∈ s, z i) w = ∑ i ∈ s, herm h (z i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [herm]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, herm_add_left, ih]

theorem herm_sum_right {κ : Type*} (s : Finset κ) (h : ι → ℝ) (z : ι → ℂ)
    (w : κ → ι → ℂ) : herm h z (∑ i ∈ s, w i) = ∑ i ∈ s, herm h z (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [herm]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, herm_add_right, ih]

theorem herm_conj (h : ι → ℝ) (z w : ι → ℂ) :
    (starRingEnd ℂ) (herm h z w) = herm h w z := by
  simp only [herm, map_sum, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem herm_self (h : ι → ℝ) (z : ι → ℂ) :
    herm h z z = ((∑ k, h k * ‖z k‖ ^ 2 : ℝ) : ℂ) := by
  simp only [herm]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

theorem eq_zero_of_herm_self {h : ι → ℝ} (hh : ∀ k, 0 < h k) {z : ι → ℂ}
    (hz : herm h z z = 0) : z = 0 := by
  rw [herm_self] at hz
  have h1 : ∑ k, h k * ‖z k‖ ^ 2 = 0 := by exact_mod_cast hz
  funext k
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => mul_nonneg (hh k).le (sq_nonneg ‖z k‖))).mp h1 k (Finset.mem_univ k)
  have h3 : ‖z k‖ ^ 2 = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h (hh k).ne'
    · exact h
  simpa using h3

/-- The alternating form `E = Im H`. -/
noncomputable def altForm (h : ι → ℝ) : (ι → ℂ) →ₗ[ℝ] (ι → ℂ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun z w => (herm h z w).im)
    (fun z z' w => by rw [herm_add_left, Complex.add_im])
    (fun c z w => by
      rw [← Complex.coe_smul, herm_smul_left, Complex.im_ofReal_mul, smul_eq_mul])
    (fun z w w' => by rw [herm_add_right, Complex.add_im])
    (fun c z w => by
      rw [← Complex.coe_smul, herm_smul_right, Complex.conj_ofReal, Complex.im_ofReal_mul,
        smul_eq_mul])

theorem altForm_apply (h : ι → ℝ) (z w : ι → ℂ) : altForm h z w = (herm h z w).im := rfl

theorem altForm_self (h : ι → ℝ) (z : ι → ℂ) : altForm h z z = 0 := by
  rw [altForm_apply, herm_self, Complex.ofReal_im]

end Forms

/-! ### The theta function -/

/-- **A theta function for a polarized lattice.** -/
theorem exists_theta_of_polarization (h : Fin g → ℝ) (hh : ∀ k, 0 < h k)
    (Λ : AddSubgroup (Fin g → ℂ))
    (hint : ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ k : ℤ, altForm h x y = k)
    (htot : ∀ v, (∀ x ∈ Λ, altForm h v x = 0) → v = 0) :
    ∃ (T : ThetaData g) (ζ : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) (e : Fin g → Fin g → ℂ),
      (∀ z, ∑ j, ζ z j • e j = z) ∧ (∀ i k, (herm h (e i) (e k)).im = 0) ∧
      ∀ x ∈ Λ, ∃ q : ℂ, ∀ z, T.theta (ζ (z + x))
        = cexp (2 * Real.pi * I * (∑ j, (altForm h (e j) x : ℂ) * ζ z j + q))
          * T.theta (ζ z) := by
  obtain ⟨E, hEdef⟩ : ∃ E, E = altForm h := ⟨_, rfl⟩
  have hEim : ∀ z w, E z w = (herm h z w).im := fun z w => by rw [hEdef, altForm_apply]
  have hEalt : ∀ v, E v v = 0 := fun v => by rw [hEdef, altForm_self]
  rw [← hEdef] at hint htot ⊢
  obtain ⟨n, e, f, -, -, hee, hff, hfe, hdec⟩ := exists_symplectic E hEalt _ Λ rfl hint
  have hef : ∀ i j, E (e i) (f j) = if i = j then -1 else 0 := by
    intro i j
    rw [alt_swap E hEalt, hfe]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  have hdec' : ∀ x ∈ Λ, ∃ m k : Fin n → ℤ,
      x = ∑ i, (m i : ℝ) • e i + ∑ i, (k i : ℝ) • f i := by
    intro x hx
    obtain ⟨m, k, ρ, -, hρ0, hx'⟩ := hdec x hx
    have : ρ = 0 := htot ρ hρ0
    exact ⟨m, k, by rw [hx', this, add_zero]⟩
  have hEfe : ∀ (a : Fin n → ℝ) (j : Fin n), E (f j) (∑ i, a i • e i) = a j := by
    intro a j
    simp [map_sum, hfe]
  -- the `e i` are independent over `ℂ`
  have hli : LinearIndependent ℂ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    obtain ⟨w, hw⟩ : ∃ w : Fin g → ℂ, w = ∑ i, ((c i).re : ℝ) • e i := ⟨_, rfl⟩
    obtain ⟨w', hw'⟩ : ∃ w' : Fin g → ℂ, w' = ∑ i, ((c i).im : ℝ) • e i := ⟨_, rfl⟩
    have hsum : w + I • w' = 0 := by
      rw [← hc, hw, hw', Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul]
      congr 1
      conv_rhs => rw [← Complex.re_add_im (c i)]
      ring
    have hreal : (herm h w w').im = 0 := by
      rw [← hEim, hw, hw']
      simp [map_sum, hee]
    have hwI : w = (-I) • w' := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hsum
    have h2 : herm h w w' = -I * herm h w' w' := by rw [hwI, herm_smul_left]
    rw [h2, herm_self] at hreal
    have h3 : ∑ k, h k * ‖w' k‖ ^ 2 = 0 := by
      rw [neg_mul, Complex.neg_im, Complex.I_mul_im, Complex.ofReal_re, neg_eq_zero] at hreal
      exact hreal
    have hw'0 : w' = 0 := eq_zero_of_herm_self hh (by rw [herm_self, h3]; simp)
    have hw0 : w = 0 := by rw [hwI, hw'0, smul_zero]
    intro i
    apply Complex.ext
    · have := hEfe (fun i => (c i).re) i
      rw [← hw, hw0, map_zero] at this
      simpa using this.symm
    · have := hEfe (fun i => (c i).im) i
      rw [← hw', hw'0, map_zero] at this
      simpa using this.symm
  -- `n = g`
  have hng : n = g := by
    apply le_antisymm
    · have := hli.fintype_card_le_finrank
      simpa using this
    · let Φ : (Fin g → ℂ) →ₗ[ℝ] (Fin n ⊕ Fin n → ℝ) :=
        LinearMap.pi (fun s => Sum.elim (fun i => E.flip (e i)) (fun i => E.flip (f i)) s)
      have hΦ : Function.Injective Φ := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro v hv
        apply htot
        intro x hx
        obtain ⟨m, k, rfl⟩ := hdec' x hx
        have h1 : ∀ i, E v (e i) = 0 := fun i => by simpa [Φ] using congrFun hv (Sum.inl i)
        have h2 : ∀ i, E v (f i) = 0 := fun i => by simpa [Φ] using congrFun hv (Sum.inr i)
        simp [map_sum, h1, h2]
      have h3 := LinearMap.finrank_le_finrank_of_injective hΦ
      rw [Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card] at h3
      simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, Fintype.card_sum] at h3
      omega
  subst hng
  -- coordinates
  obtain ⟨ζ, hζsum, hζinv⟩ : ∃ ζ : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ),
      (∀ z, ∑ j, ζ z j • e j = z) ∧ ∀ c : Fin n → ℂ, ζ (∑ j, c j • e j) = c := by
    let b : Basis (Fin n) ℂ (Fin n → ℂ) :=
      basisOfLinearIndependentOfCardEqFinrank' e hli (by simp)
    have hb : ∀ i, b i = e i := fun i => by simp [b]
    refine ⟨LinearMap.toContinuousLinearMap b.equivFun.toLinearMap, fun z => ?_, fun c => ?_⟩
    · have := b.sum_equivFun z
      simpa [hb] using this
    · have h1 : ∑ j, c j • e j = b.equivFun.symm c := by
        rw [Basis.equivFun_symm_apply]
        simp [hb]
      rw [h1]
      exact b.equivFun.apply_symm_apply c
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : Fin n → Fin n → ℂ, Ω = fun j k => ζ (f j) k := ⟨_, rfl⟩
  have hf : ∀ j, f j = ∑ k, Ω j k • e k := fun j => by
    rw [hΩ]
    exact (hζsum (f j)).symm
  obtain ⟨Hm, hHmdef⟩ : ∃ Hm : Fin n → Fin n → ℝ, Hm = fun i k => (herm h (e i) (e k)).re :=
    ⟨_, rfl⟩
  have hHm : ∀ i k, herm h (e i) (e k) = (Hm i k : ℂ) := by
    intro i k
    apply Complex.ext
    · simp [hHmdef]
    · rw [← hEim, hee]
      simp
  have hHsym : ∀ i k, Hm i k = Hm k i := by
    intro i k
    rw [hHmdef]
    show (herm h (e i) (e k)).re = (herm h (e k) (e i)).re
    rw [← herm_conj h (e k) (e i), Complex.conj_re]
  -- `(Im Ω)·𝐇 = 1`
  have hYH : ∀ j i, ∑ k, (Ω j k).im * Hm k i = if j = i then 1 else 0 := by
    intro j i
    have h1 := hfe j i
    rw [hEim, hf j, herm_sum_left, Complex.im_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [herm_smul_left, hHm]
    simp [Complex.mul_im]
  have hff' : ∀ i j,
      ∑ k, ∑ l, ((Ω i k).im * (Ω j l).re - (Ω i k).re * (Ω j l).im) * Hm k l = 0 := by
    intro i j
    have h1 := hff i j
    rw [hEim, hf i, hf j, herm_sum_left, Complex.im_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [herm_sum_right, Complex.im_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [herm_smul_left, herm_smul_right, hHm]
    simp [Complex.mul_im, Complex.mul_re]
    ring
  have hX : ∀ i j, (Ω i j).re = (Ω j i).re := by
    intro i j
    have h1 := hff' i j
    have h2 : ∑ k, ∑ l, (Ω i k).im * (Ω j l).re * Hm k l = (Ω j i).re := by
      rw [Finset.sum_comm]
      have : ∀ l, ∑ k, (Ω i k).im * (Ω j l).re * Hm k l
          = (Ω j l).re * ∑ k, (Ω i k).im * Hm k l := by
        intro l
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      simp only [this, hYH, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
    have h3 : ∑ k, ∑ l, (Ω i k).re * (Ω j l).im * Hm k l = (Ω i j).re := by
      have : ∀ k, ∑ l, (Ω i k).re * (Ω j l).im * Hm k l
          = (Ω i k).re * ∑ l, (Ω j l).im * Hm l k := by
        intro k
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [hHsym k l]; ring
      simp only [this, hYH, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
    simp only [sub_mul, Finset.sum_sub_distrib] at h1
    linarith
  have hY : ∀ i j, (Ω i j).im = (Ω j i).im := by
    intro i j
    have h2 : ∑ k, ∑ l, (Ω i k).im * (Ω j l).im * Hm l k = (Ω i j).im := by
      have : ∀ k, ∑ l, (Ω i k).im * (Ω j l).im * Hm l k
          = (Ω i k).im * ∑ l, (Ω j l).im * Hm l k := by
        intro k
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      simp only [this, hYH, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
    have h3 : ∑ k, ∑ l, (Ω i k).im * (Ω j l).im * Hm l k = (Ω j i).im := by
      rw [Finset.sum_comm]
      have : ∀ l, ∑ k, (Ω i k).im * (Ω j l).im * Hm l k
          = (Ω j l).im * ∑ k, (Ω i k).im * Hm k l := by
        intro l
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [hHsym l k]; ring
      simp only [this, hYH, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
    linarith
  have hΩsymm : ∀ i j, Ω i j = Ω j i := fun i j => Complex.ext (hX i j) (hY i j)
  -- positivity
  obtain ⟨c, hc, hpos⟩ : ∃ c : ℝ, 0 < c ∧
      ∀ x : Fin n → ℝ, c * ∑ j, x j ^ 2 ≤ ∑ i, ∑ j, x i * (Ω i j).im * x j := by
    refine exists_quadratic_lower_bound (fun x => ∑ i, ∑ j, x i * (Ω i j).im * x j)
      (by fun_prop) (fun t x => ?_) (fun x hx => ?_)
    · simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · obtain ⟨y, hy⟩ : ∃ y : Fin n → ℝ, y = fun j => ∑ i, x i * (Ω i j).im := ⟨_, rfl⟩
      obtain ⟨w, hw⟩ : ∃ w : Fin n → ℂ, w = ∑ j, (y j : ℝ) • e j := ⟨_, rfl⟩
      have hxy : ∀ j, ∑ l, y l * Hm j l = x j := by
        intro j
        have : ∀ l, y l * Hm j l = ∑ i, x i * ((Ω i l).im * Hm l j) := by
          intro l
          rw [hy, Finset.sum_mul, hHsym j l]
          exact Finset.sum_congr rfl fun i _ => by ring
        simp only [this]
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, hYH, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      have hww : herm h w w = ((∑ i, ∑ j, x i * (Ω i j).im * x j : ℝ) : ℂ) := by
        have h1 : herm h w w = ∑ j, ∑ l, ((y j * y l * Hm j l : ℝ) : ℂ) := by
          rw [hw, herm_sum_left]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [herm_sum_right]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Complex.coe_smul, ← Complex.coe_smul, herm_smul_left, herm_smul_right, hHm,
            Complex.conj_ofReal]
          push_cast
          ring
        rw [h1]
        push_cast
        have h2 : ∀ j, ∑ l, (y j : ℂ) * (y l : ℂ) * (Hm j l : ℂ) = (y j : ℂ) * (x j : ℂ) := by
          intro j
          rw [← hxy j]
          push_cast
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
        simp only [h2]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hy]
        push_cast
        rw [Finset.sum_mul]
      have hQ : ∑ i, ∑ j, x i * (Ω i j).im * x j = ∑ k, h k * ‖w k‖ ^ 2 := by
        have := hww
        rw [herm_self] at this
        exact_mod_cast this.symm
      rw [hQ]
      have hnn : 0 ≤ ∑ k, h k * ‖w k‖ ^ 2 :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hh k).le (sq_nonneg _)
      rcases hnn.lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        have hw0 : w = 0 := eq_zero_of_herm_self hh (by rw [herm_self, ← heq]; simp)
        have hy0 : ∀ j, y j = 0 := by
          intro j
          have := hEfe y j
          rw [← hw, hw0, map_zero] at this
          exact this.symm
        apply hx
        funext j
        rw [← hxy j]
        simp [hy0]
  refine ⟨⟨Ω, hΩsymm, c, hc, hpos⟩, ζ, e, hζsum, fun i k => by rw [hHm, Complex.ofReal_im],
    fun x hx => ?_⟩
  obtain ⟨m, k, hxmk⟩ := hdec' x hx
  obtain ⟨T, hT⟩ : ∃ T : ThetaData n, T = ⟨Ω, hΩsymm, c, hc, hpos⟩ := ⟨_, rfl⟩
  rw [← hT]
  have hTΩ : T.Ω = Ω := by rw [hT]
  have hζx : ζ x = T.per m k := by
    have hA : ∑ i, (m i : ℝ) • e i = ∑ j, (m j : ℂ) • e j :=
      Finset.sum_congr rfl fun i _ => by rw [← Complex.coe_smul, Complex.ofReal_intCast]
    have hB : ∑ i, (k i : ℝ) • f i = ∑ j, (∑ i, T.Ω j i * (k i : ℂ)) • e j := by
      simp only [Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hf i, ← Complex.coe_smul, Complex.ofReal_intCast, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, hTΩ, hΩsymm j i, mul_comm]
    have h1 : x = ∑ j, T.per m k j • e j := by
      rw [hxmk, hA, hB, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← add_smul]; rfl
    rw [h1, hζinv]
  have hEx : ∀ j, E (e j) x = -(k j : ℝ) := by
    intro j
    rw [hxmk]
    simp [map_sum, hee, hef]
  refine ⟨-(T.quad k) / 2, fun z => ?_⟩
  rw [map_add, hζx, T.theta_add_per]
  congr 2
  simp only [hEx]
  push_cast
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  have : ∀ j, 2 * (Real.pi : ℂ) * I * (-(k j : ℂ) * ζ z j)
      = -(2 * (Real.pi : ℂ) * I * ((k j : ℂ) * ζ z j)) := fun j => by ring
  simp only [this, Finset.sum_neg_distrib]
  ring

/-- If `Σ_t E(v, c_t)·D_t = v` for all `v`, then `Σ_t ℓ_{c_t}(z)·D_t = z`. -/
theorem sum_ell_smul {ι : Type*} [Fintype ι] (h : Fin g → ℝ) (ζ : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ))
    (e : Fin g → Fin g → ℂ) (hζ : ∀ z, ∑ j, ζ z j • e j = z) (c D : ι → Fin g → ℂ)
    (hkey : ∀ v, ∑ t, (altForm h v (c t) : ℝ) • D t = v) (z : Fin g → ℂ) :
    ∑ t, (∑ j, (altForm h (e j) (c t) : ℂ) * ζ z j) • D t = z := by
  conv_rhs => rw [← hζ z]
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [← hkey (e j), Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Complex.coe_smul, smul_smul, mul_comm]

/-! ### An arbitrary finite index type -/

theorem herm_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (σ : κ ≃ ι) (h : ι → ℝ)
    (z w : ι → ℂ) : herm (h ∘ σ) (z ∘ σ) (w ∘ σ) = herm h z w :=
  Equiv.sum_comp σ fun i => (h i : ℂ) * z i * (starRingEnd ℂ) (w i)

/-- **The theta function of a polarized lattice** `(Λ, H)` in `ℂ^ι`: entire of order 2, not
identically zero, quasi-periodic for `Λ` with linear exponents `ℓ_λ`, and
`Σ_t ℓ_{c_t}(z)·D_t = z` whenever `Σ_t E(v, c_t)·D_t = v` for all `v`. -/
theorem exists_thetaFn {ι : Type} [Fintype ι] (h : ι → ℝ) (hh : ∀ k, 0 < h k)
    (Λ : AddSubgroup (ι → ℂ))
    (hint : ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ k : ℤ, altForm h x y = k)
    (htot : ∀ v, (∀ x ∈ Λ, altForm h v x = 0) → v = 0) :
    ∃ (θ : (ι → ℂ) → ℂ) (ell : (ι → ℂ) → (ι → ℂ) →L[ℂ] ℂ),
      (∀ z, ContDiffAt ℂ ω θ z) ∧
      (∃ C : ℝ, ∀ z, ‖θ z‖ ≤ C * Real.exp (C * ‖z‖ ^ 2)) ∧
      (∃ z, θ z ≠ 0) ∧
      (∀ x ∈ Λ, ∃ q : ℂ, ∀ z,
        θ (z + x) = cexp (2 * Real.pi * I * (ell x z + q)) * θ z) ∧
      ∀ (τ : Type) [Fintype τ] (c D : τ → ι → ℂ),
        (∀ v, ∑ t, (altForm h v (c t) : ℝ) • D t = v) → ∀ z, ∑ t, ell (c t) z • D t = z := by
  classical
  obtain ⟨g, ⟨σ⟩⟩ : ∃ g : ℕ, Nonempty (Fin g ≃ ι) := ⟨_, ⟨(Fintype.equivFin ι).symm⟩⟩
  let R : (ι → ℂ) ≃ₗ[ℂ] (Fin g → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ σ
  have hR : ∀ z, R z = z ∘ σ := fun z => rfl
  have hRalt : ∀ z w, altForm (h ∘ σ) (R z) (R w) = altForm h z w := fun z w => by
    rw [altForm_apply, altForm_apply, hR, hR, herm_comp_equiv]
  have hRalt' : ∀ (z' : Fin g → ℂ) w, altForm (h ∘ σ) z' (R w) = altForm h (R.symm z') w :=
    fun z' w => by rw [← hRalt, R.apply_symm_apply]
  obtain ⟨T, ζ, e, hζ, -, haut⟩ := exists_theta_of_polarization (h ∘ σ) (fun k => hh _)
    (Λ.map R.toAddMonoidHom)
    (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      obtain ⟨k, hk⟩ := hint x hx y hy
      exact ⟨k, by rw [← hk]; exact hRalt x y⟩)
    (by
      intro v hv
      have : R.symm v = 0 := htot _ fun x hx => by
        rw [← hRalt']
        exact hv _ ⟨x, hx, rfl⟩
      simpa using this)
  let Rc : (ι → ℂ) →L[ℂ] (Fin g → ℂ) := LinearMap.toContinuousLinearMap R.toLinearMap
  have hRc : ∀ z, Rc z = R z := fun z => rfl
  have hζinj : Function.Injective ζ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    rw [← hζ z, hz]
    simp
  have hζsurj : Function.Surjective ζ :=
    (LinearMap.injective_iff_surjective (f := ζ.toLinearMap)).mp hζinj
  refine ⟨fun z => T.theta (ζ (Rc z)),
    fun x => ∑ j, (altForm h (R.symm (e j)) x : ℂ) •
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) j).comp (ζ.comp Rc),
    fun z => ?_, ?_, ?_, fun x hx => ?_, fun τ _ c D hkey z => ?_⟩
  · exact (T.contDiffAt_theta _).comp z (ζ.comp Rc).contDiff.contDiffAt
  · obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ‖ζ.comp Rc‖ := ⟨_, rfl⟩
    have hM0 : 0 ≤ M := hM ▸ norm_nonneg _
    have hS0 : 0 ≤ T.S := tsum_nonneg fun n => (Real.exp_pos _).le
    have hc := T.hc
    refine ⟨max T.S (2 * Real.pi * g * M ^ 2 / T.c), fun z => ?_⟩
    have h1 : ‖ζ (Rc z)‖ ≤ M * ‖z‖ := hM ▸ (ζ.comp Rc).le_opNorm z
    have h2 : 2 * Real.pi * g * ‖ζ (Rc z)‖ ^ 2 / T.c
        ≤ 2 * Real.pi * g * M ^ 2 / T.c * ‖z‖ ^ 2 := by
      have h3 : ‖ζ (Rc z)‖ ^ 2 ≤ (M * ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h4 : 0 ≤ 2 * Real.pi * g / T.c := by positivity
      calc 2 * Real.pi * g * ‖ζ (Rc z)‖ ^ 2 / T.c
          = 2 * Real.pi * g / T.c * ‖ζ (Rc z)‖ ^ 2 := by ring
        _ ≤ 2 * Real.pi * g / T.c * (M * ‖z‖) ^ 2 := mul_le_mul_of_nonneg_left h3 h4
        _ = _ := by ring
    calc ‖T.theta (ζ (Rc z))‖
        ≤ T.S * Real.exp (2 * Real.pi * g * ‖ζ (Rc z)‖ ^ 2 / T.c) := T.norm_theta_le _
      _ ≤ max T.S (2 * Real.pi * g * M ^ 2 / T.c)
          * Real.exp (max T.S (2 * Real.pi * g * M ^ 2 / T.c) * ‖z‖ ^ 2) := by
        refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (h2.trans ?_))
          (Real.exp_pos _).le (hS0.trans (le_max_left _ _))
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  · obtain ⟨w, hw⟩ := T.exists_theta_ne_zero
    obtain ⟨w', rfl⟩ := hζsurj w
    exact ⟨R.symm w', by simpa [hRc] using hw⟩
  · obtain ⟨q, hq⟩ := haut (R x) ⟨x, hx, rfl⟩
    refine ⟨q, fun z => ?_⟩
    have := hq (Rc z)
    simp only [hRalt'] at this
    simp only [map_add, hRc] at this ⊢
    rw [this]
    simp [hRc]
  · have h1 := sum_ell_smul (h ∘ σ) ζ e hζ (fun t => R (c t)) (fun t => R (D t))
      (fun v => by
        have := hkey (R.symm v)
        have h2 := congrArg R this
        rw [map_sum, R.apply_symm_apply] at h2
        refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) h2
        rw [hRalt', ← Complex.coe_smul, ← Complex.coe_smul, map_smul])
      (Rc z)
    simp only [hRalt'] at h1
    have h2 := congrArg R.symm h1
    rw [map_sum, hRc, R.symm_apply_apply] at h2
    refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) h2
    rw [map_smul, R.symm_apply_apply]
    congr 1
    simp [hRc]

end Azurite.Theta
