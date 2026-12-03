/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.SchneiderBeta.Directional
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

/-!
# Algebraic independence of periodic functions and a quasi-periodic one

`docs/schneider_beta_plan.md`, F7.6.  Meromorphic functions `Φ_j = Ψ_j/Θ` on a complex normed
space, indexed by `Option ι`.

* `exists_entire_mul`: `Θ^n·Q(Φ)` is entire for large `n`.
* `eval_eq_zero_of_eventually`: a polynomial relation near `0` holds wherever `Θ ≠ 0`.
* **`indep_of_shift`**: if the `Φ_i` (`i : ι`) are algebraically independent and invariant under
  a translation `ϖ` which changes `Φ_none` by a constant `η ≠ 0`, then all the `Φ_j` are
  algebraically independent.
* `eq_zero_of_eventually_nhds`: a polynomial vanishing on a neighbourhood of a point is zero.
-/

namespace Azurite.SchneiderBeta

open scoped ContDiff Topology
open Filter MvPolynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type*}

theorem exists_entire_mul {Θ : E → ℂ} {Ψ : σ → E → ℂ} (hΘ : ∀ z, ContDiffAt ℂ ω Θ z)
    (hΨ : ∀ j z, ContDiffAt ℂ ω (Ψ j) z) (Q : MvPolynomial σ ℂ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∃ G : E → ℂ, (∀ z, ContDiffAt ℂ ω G z) ∧
      ∀ z, Θ z ≠ 0 → G z = Θ z ^ n * eval (fun j => Ψ j z / Θ z) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun n _ => ⟨fun z => Θ z ^ n * a, fun z => ((hΘ z).pow n).mul contDiffAt_const,
      fun z _ => ?_⟩⟩
    rw [eval_C]
  | add P Q hP hQ =>
    obtain ⟨n₁, h₁⟩ := hP
    obtain ⟨n₂, h₂⟩ := hQ
    refine ⟨max n₁ n₂, fun n hn => ?_⟩
    obtain ⟨G₁, hG₁, hG₁'⟩ := h₁ n (le_trans (le_max_left _ _) hn)
    obtain ⟨G₂, hG₂, hG₂'⟩ := h₂ n (le_trans (le_max_right _ _) hn)
    exact ⟨fun z => G₁ z + G₂ z, fun z => (hG₁ z).add (hG₂ z), fun z hz => by
      show G₁ z + G₂ z = _
      rw [hG₁' z hz, hG₂' z hz, map_add, mul_add]⟩
  | mul_X P i hP =>
    obtain ⟨n₁, h₁⟩ := hP
    refine ⟨n₁ + 1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨G₁, hG₁, hG₁'⟩ := h₁ m (by omega)
    refine ⟨fun z => G₁ z * Ψ i z, fun z => (hG₁ z).mul (hΨ i z), fun z hz => ?_⟩
    show G₁ z * Ψ i z = _
    rw [hG₁' z hz, map_mul, eval_X]
    field_simp
    ring

/-- A polynomial relation between the `Ψ_j/Θ` near `0` holds wherever `Θ ≠ 0`. -/
theorem eval_eq_zero_of_eventually {Θ : E → ℂ} {Ψ : σ → E → ℂ} (hΘ : ∀ z, ContDiffAt ℂ ω Θ z)
    (hΨ : ∀ j z, ContDiffAt ℂ ω (Ψ j) z) (hΘ0 : Θ 0 ≠ 0) {Q : MvPolynomial σ ℂ}
    (hQ : ∀ᶠ z in 𝓝 0, eval (fun j => Ψ j z / Θ z) Q = 0) {z : E} (hz : Θ z ≠ 0) :
    eval (fun j => Ψ j z / Θ z) Q = 0 := by
  obtain ⟨n₀, h⟩ := exists_entire_mul hΘ hΨ Q
  obtain ⟨G, hG, hG'⟩ := h n₀ le_rfl
  have hne : ∀ᶠ z in 𝓝 (0 : E), Θ z ≠ 0 := (hΘ 0).continuousAt.eventually_ne hΘ0
  have hG0 : G =ᶠ[𝓝 0] 0 := by
    filter_upwards [hQ, hne] with z hz1 hz2
    rw [hG' z hz2, hz1, mul_zero]
    rfl
  have han : AnalyticOnNhd ℂ G Set.univ := fun z _ => (hG z).analyticAt
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) hG0 (Set.mem_univ z)
  rw [hG' z hz] at this
  exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hz)

/-- **Independence of periodic functions and a quasi-periodic one.** -/
theorem indep_of_shift {ι : Type*} {Θ : E → ℂ} {Ψ : Option ι → E → ℂ}
    (hΘ : ∀ z, ContDiffAt ℂ ω Θ z) (hΨ : ∀ j z, ContDiffAt ℂ ω (Ψ j) z) (hΘ0 : Θ 0 ≠ 0)
    (ϖ : E) {η : ℂ} (hη : η ≠ 0) (hshiftΘ : ∀ z, Θ z ≠ 0 → Θ (z + ϖ) ≠ 0)
    (hsome : ∀ z, Θ z ≠ 0 → ∀ i,
      Ψ (some i) (z + ϖ) / Θ (z + ϖ) = Ψ (some i) z / Θ z)
    (hnone : ∀ z, Θ z ≠ 0 → Ψ none (z + ϖ) / Θ (z + ϖ) = Ψ none z / Θ z + η)
    (hA : ∀ Q : MvPolynomial ι ℂ, Q ≠ 0 →
      ¬ ∀ᶠ z in 𝓝 0, eval (fun i => Ψ (some i) z / Θ z) Q = 0)
    (Q : MvPolynomial (Option ι) ℂ) (hQ0 : Q ≠ 0) :
    ¬ ∀ᶠ z in 𝓝 0, eval (fun j => Ψ j z / Θ z) Q = 0 := by
  intro hQ
  -- the translates
  have hiter : ∀ n : ℕ, ∀ z, Θ z ≠ 0 → Θ (z + (n : ℂ) • ϖ) ≠ 0 ∧
      (∀ i, Ψ (some i) (z + (n : ℂ) • ϖ) / Θ (z + (n : ℂ) • ϖ) = Ψ (some i) z / Θ z) ∧
      Ψ none (z + (n : ℂ) • ϖ) / Θ (z + (n : ℂ) • ϖ) = Ψ none z / Θ z + n * η := by
    intro n
    induction n with
    | zero =>
      intro z hz
      simp [hz]
    | succ n ih =>
      intro z hz
      obtain ⟨h1, h2, h3⟩ := ih z hz
      have he : z + ((n + 1 : ℕ) : ℂ) • ϖ = z + (n : ℂ) • ϖ + ϖ := by
        push_cast
        rw [add_smul, one_smul, add_assoc]
      rw [he]
      refine ⟨hshiftΘ _ h1, fun i => by rw [hsome _ h1, h2], ?_⟩
      rw [hnone _ h1, h3]
      push_cast
      ring
  -- the coefficients vanish
  have hne : ∀ᶠ z in 𝓝 (0 : E), Θ z ≠ 0 := (hΘ 0).continuousAt.eventually_ne hΘ0
  obtain ⟨P, hPdef⟩ : ∃ P, P = optionEquivLeft ℂ ι Q := ⟨_, rfl⟩
  have hP0 : P ≠ 0 := by
    rw [hPdef]
    exact (map_ne_zero_iff _ (optionEquivLeft ℂ ι).injective).mpr hQ0
  obtain ⟨k, hk⟩ : ∃ k, P.coeff k ≠ 0 :=
    ⟨P.natDegree, by rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hP0⟩
  refine hA _ hk ?_
  filter_upwards [hne] with z hz
  have hroot : ∀ n : ℕ, (Polynomial.map (eval fun i => Ψ (some i) z / Θ z) P).IsRoot
      (Ψ none z / Θ z + n * η) := by
    intro n
    obtain ⟨h1, h2, h3⟩ := hiter n z hz
    have h4 := eval_eq_zero_of_eventually hΘ hΨ hΘ0 hQ h1
    have h5 : (fun j => Ψ j (z + (n : ℂ) • ϖ) / Θ (z + (n : ℂ) • ϖ))
        = fun j : Option ι => Option.elim j (Ψ none z / Θ z + n * η)
          fun i => Ψ (some i) z / Θ z := by
      funext j
      cases j with
      | none => exact h3
      | some i => exact h2 i
    rw [h5, optionEquivLeft_elim_eval, ← hPdef] at h4
    exact h4
  have hzero : Polynomial.map (eval fun i => Ψ (some i) z / Θ z) P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => Ψ none z / Θ z + n * η)
      (fun a b hab => ?_) hroot
    have : (a : ℂ) * η = b * η := add_left_cancel hab
    exact_mod_cast mul_right_cancel₀ hη this
  have := congrArg (fun p : Polynomial ℂ => p.coeff k) hzero
  simpa [Polynomial.coeff_map] using this

/-- A polynomial vanishing on a neighbourhood of a point is zero. -/
theorem eq_zero_of_eventually_nhds {ι : Type*} [Fintype ι] {y : ι → ℂ} {Q : MvPolynomial ι ℂ}
    (h : ∀ᶠ x in 𝓝 y, eval x Q = 0) : Q = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h
  refine funext_set (fun i => Metric.ball (y i) ε)
    (fun i => infinite_of_mem_nhds (y i) (Metric.ball_mem_nhds _ hε)) fun x hx => ?_
  rw [map_zero]
  exact hball ((dist_pi_lt_iff hε).mpr fun i => hx i (Set.mem_univ i))

end Azurite.SchneiderBeta
