/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.SchneiderBeta.Directional
public import Azurite.Theory.SchneiderBeta.PolySize

@[expose] public section

/-!
# Polynomials in the solutions of an algebraic differential system

`docs/schneider_beta_plan.md`, part T.  Analytic functions `f_i` near a point with
`∂_{e_k} f_i = gen k i (f)`, the `gen k i` polynomials over a ring `R` mapped to `ℂ` by `φ`:
the derivatives of a polynomial `Q(f)` along a word are the values of `Dw gen u Q`.

* `ev φ f Q`: the function `z ↦ Q(f(z))`.
* `dd_ev_at`, **`ddw_ev`**: its derivatives.
* `canon τ`: the word with `τ k` letters `k`, in increasing order; every word is a permutation
  of one (`perm_canon`).
-/

namespace Azurite.SchneiderBeta

open scoped ContDiff Topology
open Filter MvPolynomial

variable {E : Type*} {σ : Type*} {R : Type*} [CommRing R] (φ : R →+* ℂ)

/-- The function `z ↦ Q(f(z))`. -/
noncomputable def ev (f : σ → E → ℂ) (Q : MvPolynomial σ R) (z : E) : ℂ :=
  eval₂ φ (fun i => f i z) Q

variable {φ} {f : σ → E → ℂ} {t z : E}

theorem ev_C (a : R) : ev φ f (C a) = fun _ => φ a := funext fun _ => eval₂_C _ _ _

theorem ev_add (P Q : MvPolynomial σ R) : ev φ f (P + Q) = fun z => ev φ f P z + ev φ f Q z :=
  funext fun _ => eval₂_add _ _

theorem ev_mul_X (P : MvPolynomial σ R) (i : σ) :
    ev φ f (P * X i) = fun z => ev φ f P z * f i z :=
  funext fun _ => by rw [ev, eval₂_mul, eval₂_X]; rfl

variable [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem contDiffAt_ev (hf : ∀ i, ContDiffAt ℂ ω (f i) t) (Q : MvPolynomial σ R) :
    ContDiffAt ℂ ω (ev φ f Q) t := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [ev_C]; exact contDiffAt_const
  | add P Q hP hQ => rw [ev_add]; exact hP.add hQ
  | mul_X P i hP => rw [ev_mul_X]; exact hP.mul (hf i)

/-- The derivative of `Q(f)` at a point where the system holds. -/
theorem dd_ev_at {v : E} {gen : σ → MvPolynomial σ R} (hf : ∀ i, ContDiffAt ℂ ω (f i) z)
    (hode : ∀ i, dd v (f i) z = ev φ f (gen i) z) (Q : MvPolynomial σ R) :
    dd v (ev φ f Q) z = ev φ f (mkDerivation R gen Q) z := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [ev_C, ← algebraMap_eq, Derivation.map_algebraMap]
    simp [dd, ev]
  | add P Q hP hQ =>
    rw [ev_add, map_add, ev_add]
    simp only [dd] at hP hQ ⊢
    rw [fderiv_fun_add (differentiableAt_of (contDiffAt_ev hf P))
      (differentiableAt_of (contDiffAt_ev hf Q)), add_apply, hP, hQ]
  | mul_X P i hP =>
    rw [ev_mul_X, Derivation.leibniz, mkDerivation_X, ev_add]
    simp only [dd] at hP hode ⊢
    rw [fderiv_fun_mul (differentiableAt_of (contDiffAt_ev hf P)) (differentiableAt_of (hf i)),
      add_apply, smul_apply, smul_apply, hP, hode i]
    simp only [ev, smul_eq_mul, eval₂_mul, eval₂_X]

/-- **The derivatives of `Q(f)` along a word.** -/
theorem ddw_ev [Finite σ] {κ : Type*} {e : κ → E} {gen : κ → σ → MvPolynomial σ R}
    (hf : ∀ i, ContDiffAt ℂ ω (f i) t)
    (hode : ∀ k i, dd (e k) (f i) =ᶠ[𝓝 t] ev φ f (gen k i)) (u : List κ) :
    ∀ Q : MvPolynomial σ R, ddw (u.map e) (ev φ f Q) =ᶠ[𝓝 t] ev φ f (Dw gen u Q) := by
  induction u with
  | nil => exact fun Q => EventuallyEq.rfl
  | cons k u ih =>
    intro Q
    have h1 : dd (e k) (ev φ f Q) =ᶠ[𝓝 t] ev φ f (mkDerivation R (gen k) Q) := by
      filter_upwards [eventually_all.mpr fun i => eventually_contDiffAt (hf i),
        eventually_all.mpr fun i => hode k i] with z hz1 hz2
      exact dd_ev_at hz1 hz2 Q
    exact (ddw_congr _ h1).trans (ih _)

/-! ### Canonical words -/

/-- The word with `τ k` letters `k`, in increasing order. -/
def canon {p : ℕ} (τ : Fin p → ℕ) : List (Fin p) :=
  (List.finRange p).flatMap fun k => List.replicate (τ k) k

theorem count_canon {p : ℕ} (τ : Fin p → ℕ) (k : Fin p) : (canon τ).count k = τ k := by
  rw [canon, List.count_flatMap]
  have h : (List.count k ∘ fun j => List.replicate (τ j) j)
      = fun j => if j = k then τ j else 0 := by
    funext j
    simp only [Function.comp, List.count_replicate]
    by_cases hj : j = k <;> simp [hj]
  rw [h, ← List.sum_toFinset _ (List.nodup_finRange p)]
  simp

theorem perm_canon {p : ℕ} (u : List (Fin p)) : u.Perm (canon fun k => u.count k) :=
  List.perm_iff_count.mpr fun k => (count_canon (fun k => u.count k) k).symm

end Azurite.SchneiderBeta
