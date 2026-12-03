/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Symplectic families for an integral alternating form (Frobenius)

`docs/schneider_beta_plan.md`, F2.  Let `E` be an alternating real bilinear form on a
finite-dimensional real vector space and `Λ` a subgroup on which `E` takes integer values.

* **`exists_symplectic`**: there are `e_i, f_i` (`i < n`) in the real span of `Λ` with
  `E(e_i, e_j) = E(f_i, f_j) = 0`, `E(f_i, e_j) = δ_{ij}`, such that every element of `Λ` is an
  integer combination of the `e_i`, `f_i` plus an element of the radical of `E` on `Λ`.

Proof: a pair `λ, μ ∈ Λ` with the least positive value `d = E(λ, μ)`; then `d` divides every
`E(λ, ν)` and `E(μ, ν)`, the map `ν ↦ ν − (E(λ,ν)/d)μ + (E(μ,ν)/d)λ` sends `Λ` into
`Λ ∩ {λ, μ}^⊥`, and one concludes by induction on the dimension of the real span
(`f = λ/d`, `e = μ`).
-/

namespace Azurite.Theta

open Module

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem alt_swap (E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hE : ∀ v, E v v = 0) (v w : V) : E v w = -E w v := by
  have h := hE (v + w)
  simp only [map_add, LinearMap.add_apply, hE, zero_add, add_zero] at h
  linarith

/-- The least positive value divides all values. -/
theorem exists_mul_of_min (E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Λ : AddSubgroup V)
    (hint : ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ k : ℤ, E x y = k) {d : ℕ} (hd : 0 < d)
    (hmin : ∀ k : ℕ, 0 < k → (∃ x ∈ Λ, ∃ y ∈ Λ, E x y = k) → d ≤ k)
    {x y : V} (hx : x ∈ Λ) (hy : y ∈ Λ) (hxy : E x y = d) {ν : V} (hν : ν ∈ Λ) :
    ∃ q : ℤ, E x ν = q * d := by
  obtain ⟨k, hk⟩ := hint x hx ν hν
  have hd0 : (d : ℤ) ≠ 0 := by omega
  have h1 : 0 ≤ k % (d : ℤ) := Int.emod_nonneg k hd0
  have h2 : k % (d : ℤ) < d := Int.emod_lt_of_pos k (by omega)
  have h3 : k % (d : ℤ) + (d : ℤ) * (k / (d : ℤ)) = k := Int.emod_add_mul_ediv k d
  have hmem : ν - (k / (d : ℤ)) • y ∈ Λ := Λ.sub_mem hν (Λ.zsmul_mem hy _)
  have hval : E x (ν - (k / (d : ℤ)) • y) = ((k % (d : ℤ)).toNat : ℕ) := by
    have e1 : (((k % (d : ℤ)).toNat : ℕ) : ℤ) = k % (d : ℤ) := Int.toNat_of_nonneg h1
    have e2 : (((k % (d : ℤ)).toNat : ℕ) : ℝ) = ((k % (d : ℤ) : ℤ) : ℝ) := by exact_mod_cast e1
    have e3 : ((k % (d : ℤ) : ℤ) : ℝ) = (k : ℝ) - (d : ℝ) * ((k / (d : ℤ) : ℤ) : ℝ) := by
      have : (k % (d : ℤ) : ℤ) = k - (d : ℤ) * (k / (d : ℤ)) := by omega
      rw [this]
      push_cast
      ring
    rw [map_sub, map_zsmul, hk, hxy, e2, e3, zsmul_eq_mul]
    ring
  refine ⟨k / (d : ℤ), ?_⟩
  by_cases hr : k % (d : ℤ) = 0
  · rw [hk]
    have : k = (k / (d : ℤ)) * d := by rw [hr] at h3; linarith
    exact_mod_cast this
  · have h4 := hmin (k % (d : ℤ)).toNat (by omega) ⟨x, hx, _, hmem, hval⟩
    omega

/-- **Frobenius: symplectic families for an integral alternating form.** -/
theorem exists_symplectic [FiniteDimensional ℝ V] (E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hE : ∀ v, E v v = 0) :
    ∀ (d : ℕ) (Λ : AddSubgroup V), finrank ℝ (Submodule.span ℝ (Λ : Set V)) = d →
      (∀ x ∈ Λ, ∀ y ∈ Λ, ∃ k : ℤ, E x y = k) →
      ∃ (n : ℕ) (e f : Fin n → V),
        (∀ i, e i ∈ Submodule.span ℝ (Λ : Set V)) ∧
        (∀ i, f i ∈ Submodule.span ℝ (Λ : Set V)) ∧
        (∀ i j, E (e i) (e j) = 0) ∧ (∀ i j, E (f i) (f j) = 0) ∧
        (∀ i j, E (f i) (e j) = if i = j then 1 else 0) ∧
        ∀ x ∈ Λ, ∃ (m k : Fin n → ℤ) (ρ : V), ρ ∈ Λ ∧ (∀ y ∈ Λ, E ρ y = 0) ∧
          x = ∑ i, (m i : ℝ) • e i + ∑ i, (k i : ℝ) • f i + ρ := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro Λ hrank hint
  by_cases h0 : ∀ x ∈ Λ, ∀ y ∈ Λ, E x y = 0
  · exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0,
      fun x hx => ⟨Fin.elim0, Fin.elim0, x, hx, h0 x hx, by simp⟩⟩
  push Not at h0
  obtain ⟨x₁, hx₁, y₁, hy₁, hne⟩ := h0
  have hpos : ∃ k : ℕ, 0 < k ∧ ∃ x ∈ Λ, ∃ y ∈ Λ, E x y = k := by
    obtain ⟨k, hk⟩ := hint x₁ hx₁ y₁ hy₁
    rcases lt_trichotomy k 0 with h | h | h
    · refine ⟨(-k).toNat, by omega, y₁, hy₁, x₁, hx₁, ?_⟩
      have e1 : (((-k).toNat : ℕ) : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      have e2 : (((-k).toNat : ℕ) : ℝ) = ((-k : ℤ) : ℝ) := by exact_mod_cast e1
      rw [alt_swap E hE, hk, e2]
      push_cast
      ring
    · exfalso
      rw [h] at hk
      exact hne (by simpa using hk)
    · refine ⟨k.toNat, by omega, x₁, hx₁, y₁, hy₁, ?_⟩
      have e1 : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg h.le
      have e2 : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast e1
      rw [hk, e2]
  classical
  obtain ⟨d₀, hd₀, hmin, lam, hlam, mu, hmu, hlm⟩ : ∃ d₀ : ℕ, 0 < d₀ ∧
      (∀ k : ℕ, 0 < k → (∃ x ∈ Λ, ∃ y ∈ Λ, E x y = k) → d₀ ≤ k) ∧
      ∃ x ∈ Λ, ∃ y ∈ Λ, E x y = d₀ :=
    ⟨Nat.find hpos, (Nat.find_spec hpos).1, fun k hk h => Nat.find_min' hpos ⟨hk, h⟩,
      (Nat.find_spec hpos).2⟩
  have hd₀' : (d₀ : ℝ) ≠ 0 := by positivity
  have hml : E mu lam = -d₀ := by rw [alt_swap E hE, hlm]
  have hml' : E mu (-lam) = d₀ := by rw [map_neg, hml, neg_neg]
  have hdivl : ∀ ν ∈ Λ, ∃ q : ℤ, E lam ν = q * d₀ := fun ν hν =>
    exists_mul_of_min E Λ hint hd₀ hmin hlam hmu hlm hν
  have hdivm : ∀ ν ∈ Λ, ∃ q : ℤ, E mu ν = q * d₀ := fun ν hν =>
    exists_mul_of_min E Λ hint hd₀ hmin hmu (Λ.neg_mem hlam) hml' hν
  -- the orthogonal part
  let Λ' : AddSubgroup V :=
    { carrier := {ν | ν ∈ Λ ∧ E lam ν = 0 ∧ E mu ν = 0}
      add_mem' := fun {a b} ha hb => ⟨Λ.add_mem ha.1 hb.1, by simp [ha.2.1, hb.2.1],
        by simp [ha.2.2, hb.2.2]⟩
      zero_mem' := ⟨Λ.zero_mem, by simp, by simp⟩
      neg_mem' := fun {a} ha => ⟨Λ.neg_mem ha.1, by simp [ha.2.1], by simp [ha.2.2]⟩ }
  have hΛ' : ∀ ν, ν ∈ Λ' ↔ ν ∈ Λ ∧ E lam ν = 0 ∧ E mu ν = 0 := fun ν => Iff.rfl
  have hspan : ∀ v ∈ Submodule.span ℝ (Λ' : Set V), E lam v = 0 ∧ E mu v = 0 := by
    have hle : Submodule.span ℝ (Λ' : Set V) ≤ LinearMap.ker (E lam) ⊓ LinearMap.ker (E mu) :=
      Submodule.span_le.mpr fun ν hν => ⟨hν.2.1, hν.2.2⟩
    exact fun v hv => hle hv
  have hmono : Submodule.span ℝ (Λ' : Set V) ≤ Submodule.span ℝ (Λ : Set V) :=
    Submodule.span_mono fun ν hν => hν.1
  have hlt : finrank ℝ (Submodule.span ℝ (Λ' : Set V)) < d := by
    rw [← hrank]
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hmono fun heq => ?_)
    have hl : lam ∈ Submodule.span ℝ (Λ' : Set V) := heq ▸ Submodule.subset_span hlam
    have := (hspan lam hl).2
    rw [hml] at this
    exact hd₀' (by linarith)
  -- the projection
  have hproj : ∀ ν ∈ Λ, ∃ q q' : ℤ, ν - (q : ℝ) • mu + (q' : ℝ) • lam ∈ Λ' := by
    intro ν hν
    obtain ⟨q, hq⟩ := hdivl ν hν
    obtain ⟨q', hq'⟩ := hdivm ν hν
    refine ⟨q, q', ?_, ?_, ?_⟩
    · have h1 : (q : ℝ) • mu = q • mu := by rw [Int.cast_smul_eq_zsmul]
      have h2 : (q' : ℝ) • lam = q' • lam := by rw [Int.cast_smul_eq_zsmul]
      rw [h1, h2]
      exact Λ.add_mem (Λ.sub_mem hν (Λ.zsmul_mem hmu _)) (Λ.zsmul_mem hlam _)
    · simp only [map_add, map_sub, map_smul, smul_eq_mul, hq, hlm, hE]
      ring
    · simp only [map_add, map_sub, map_smul, smul_eq_mul, hq', hml, hE]
      ring
  obtain ⟨n, e, f, he, hf, hee, hff, hfe, hdec⟩ := ih _ hlt Λ' rfl
    fun x hx y hy => hint x hx.1 y hy.1
  have hel : ∀ i, E lam (e i) = 0 ∧ E mu (e i) = 0 := fun i => hspan _ (he i)
  have hfl : ∀ i, E lam (f i) = 0 ∧ E mu (f i) = 0 := fun i => hspan _ (hf i)
  refine ⟨n + 1, Fin.cons mu e, Fin.cons ((d₀ : ℝ)⁻¹ • lam) f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using Submodule.subset_span hmu
    · simpa using hmono (he i)
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using Submodule.smul_mem _ _ (Submodule.subset_span hlam)
    · simpa using hmono (hf i)
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [hE]
    · simp [(hel j).2]
    · simp [alt_swap E hE (e i) mu, (hel i).2]
    · simp [hee]
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [hE]
    · simp [(hfl j).1]
    · simp [alt_swap E hE (f i) lam, (hfl i).1]
    · simp [hff]
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [hlm, hd₀']
    · simp [(hel j).1, (Fin.succ_ne_zero j).symm]
    · simp [alt_swap E hE (f i) mu, (hfl i).2, (Fin.succ_ne_zero i)]
    · simp [hfe, Fin.succ_inj]
  · intro ν hν
    obtain ⟨q, q', hν'⟩ := hproj ν hν
    obtain ⟨m, k, ρ, hρ, hρ0, hdecν⟩ := hdec _ hν'
    refine ⟨Fin.cons q m, Fin.cons (-q' * d₀) k, ρ, hρ.1, ?_, ?_⟩
    · intro y hy
      obtain ⟨p, p', hy'⟩ := hproj y hy
      have h1 := hρ0 _ hy'
      have h2 : E ρ mu = 0 := by rw [alt_swap E hE, hρ.2.2, neg_zero]
      have h3 : E ρ lam = 0 := by rw [alt_swap E hE, hρ.2.1, neg_zero]
      simp only [map_add, map_sub, map_smul, smul_eq_mul, h2, h3, mul_zero, sub_zero,
        add_zero] at h1
      exact h1
    · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have e1 : ν = (ν - (q : ℝ) • mu + (q' : ℝ) • lam) + (q : ℝ) • mu - (q' : ℝ) • lam := by
        abel
      have e2 : (((-q' * d₀ : ℤ) : ℤ) : ℝ) • ((d₀ : ℝ)⁻¹ • lam) = -((q' : ℝ) • lam) := by
        rw [smul_smul]
        push_cast
        rw [show -(q' : ℝ) * (d₀ : ℝ) * (d₀ : ℝ)⁻¹ = -(q' : ℝ) by field_simp, neg_smul]
      rw [e2]
      conv_lhs => rw [e1, hdecν]
      abel

end Azurite.Theta
