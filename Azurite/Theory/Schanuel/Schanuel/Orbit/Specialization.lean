/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Orbit/Specialization.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Orbit.Sheet
import Azurite.Theory.Schanuel.Schanuel.PolynomialGap.Root
import Azurite.Theory.Schanuel.Groups.Affine.Locus
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Baire.CompleteMetrizable

set_option linter.all false -- as in the upstream build

/-!
# Analytic branch transport

Along an analytic sheet with algebraic fibers over independent base
points, these fibers are conjugate. We include any finite levels of
analytic lifts to the Kummer tower.

Argument: a Baire-generic point of the sheet has the fewest possible
relations over ℚ. At an independent base point a relation that holds there
but not generically would give a polynomial relation among the base
coordinates, so all independent points have the generic relations, and
`conjugate_embeddings` conjugates them.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Orbit

open MvPolynomial IntermediateField Metric Filter Topology Groups PolynomialGap

variable {m : ℕ} {ι : Type} [Fintype ι]

local notation "Base" => Fin m → ℂ

private lemma minimal {s : Set (Base)} (hs : IsOpen s) (hc : IsConnected s)
    {f : (Base) → ι → ℂ}
    (hf : ∀ i, AnalyticOnNhd ℂ (fun A ↦ f A i) s) :
    ∃ C ∈ s, ∀ P : MvPolynomial ι ℚ, aeval (f C) P = 0 →
      ∀ A ∈ s, aeval (f A) P = 0 := by
  let Z (P : MvPolynomial ι ℚ) := {A ∈ s | aeval (f A) P ≠ 0}
  have han (P : MvPolynomial ι ℚ) : AnalyticOnNhd ℂ (fun A => aeval (f A) P) s :=
    fun A hA => .aeval_mvPolynomial (fun i => hf i A hA) P
  have ho P : IsOpen (Z P) :=
    (han P).continuousOn.isOpen_inter_preimage hs isOpen_compl_singleton
  have : Countable (MvPolynomial ι ℚ) := AddMonoidAlgebra.coeffEquiv.injective.countable
  have hd : Dense (⋂ P, Z P ∪ (closure (Z P))ᶜ) :=
    dense_iInter_of_isOpen (fun P => (ho P).union isClosed_closure.isOpen_compl)
      (fun _ _ => by rw [closure_union]; exact (em _).imp_right (fun h => subset_closure h))
  obtain ⟨C, hC, h⟩ := hd.inter_open_nonempty s hs hc.nonempty
  refine ⟨C, hC, fun P hP A hA =>
    (han P).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc.2 hC ?_ hA⟩
  have hz := (Set.mem_iInter.mp h P).resolve_left (fun hz => hz.2 hP)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz, hs.mem_nhds hC] with B hb hB
  by_contra ne
  exact hb (subset_closure ⟨hB, ne⟩)

omit [Fintype ι] in
private lemma isAlgebraic_aeval {K : IntermediateField ℚ ℂ} {x : ι → ℂ}
    (P : MvPolynomial ι ℚ) (hx : ∀ i, IsAlgebraic K (x i)) : IsAlgebraic K (aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (isAlgebraic_algebraMap (R := K) (A := ℂ) a)
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (hx i)

private theorem conjugate {s : Set (Base)} (hs : IsOpen s) (hc : IsConnected s)
    (f : (Base) → ι → ℂ) (r : Fin m → ι)
    (hf : ∀ i, AnalyticOnNhd ℂ (fun A ↦ f A i) s)
    (hr : ∀ A ∈ s, f A ∘ r = A)
    (alg : ∀ A ∈ s, AlgebraicIndependent ℚ A → ∀ i,
      IsAlgebraic (adjoin ℚ (Set.range A)) (f A i))
    {a b} (ha : a ∈ s) (hb : b ∈ s) (ia : AlgebraicIndependent ℚ a)
    (ib : AlgebraicIndependent ℚ b) :
    ∃ σ : Gal(ℂ/ℚ), ∀ i, σ (f a i) = f b i := by
  obtain ⟨C, hC, h⟩ := minimal hs hc hf
  have ic : AlgebraicIndependent ℚ C := by
    rw [algebraicIndependent_iff]
    intro P hP
    apply algebraicIndependent_iff.mp ia P
    rw [← hr a ha, ← aeval_rename]
    apply h _ _ a ha
    rw [aeval_rename, hr C hC, hP]

  have key {A} (hA : A ∈ s) (iA : AlgebraicIndependent ℚ A) (P : MvPolynomial ι ℚ)
      (hP : aeval (f A) P = 0) : aeval (f C) P = 0 := by
    by_contra hu
    obtain ⟨p, hp0, hpu⟩ := isAlgebraic_adjoin_iff.mp (isAlgebraic_aeval P (alg C hC ic))
    obtain ⟨q, hpq, hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp0 0
    rw [map_zero, sub_zero, Polynomial.X_dvd_iff] at hq
    rw [hpq, Polynomial.C_0, sub_zero, map_mul, map_pow, Polynomial.aeval_X, mul_eq_zero,
      Polynomial.aeval_eq_sum_range] at hpu
    replace hpu := hpu.resolve_left (pow_ne_zero _ hu)
    have hmem (j) : ∃ Q : MvPolynomial (Fin m) ℚ, aeval C Q = (q.coeff j : ℂ) := by
      rw [← AlgHom.mem_range, ← Algebra.adjoin_range_eq_range_aeval]
      exact (q.coeff j).2
    choose Q hQ using hmem
    have ev {B} (hB : B ∈ s) : aeval (f B) (∑ j ∈ Finset.range (q.natDegree + 1),
        rename r (Q j) * P ^ j) = ∑ j ∈ Finset.range (q.natDegree + 1),
          aeval B (Q j) * aeval (f B) P ^ j := by
      simp [aeval_rename, hr B hB]
    have hC0 : aeval (f C) (∑ j ∈ Finset.range (q.natDegree + 1),
        rename r (Q j) * P ^ j) = 0 := by
      rw [ev hC, ← hpu]
      simp [hQ, Subalgebra.smul_def]
    have h1 := ev hA ▸ h _ hC0 A hA
    simp [hP, Finset.sum_range_succ'] at h1
    refine hq (Subtype.ext ?_)
    rw [← hQ, algebraicIndependent_iff.mp iA _ h1, map_zero, ZeroMemClass.coe_zero]
  let I := RingHom.ker (aeval (R := ℚ) (f C)).toRingHom
  have emb {A} (hA : A ∈ s) (iA : AlgebraicIndependent ℚ A) :
      ∃ g : (MvPolynomial ι ℚ ⧸ I) →ₐ[ℚ] ℂ, Function.Injective g ∧
        ∀ i, g (Ideal.Quotient.mk I (X i)) = f A i := by
    refine ⟨Ideal.Quotient.liftₐ I (aeval (f A)) (fun P hP => h P hP A hA),
      (injective_iff_map_eq_zero _).mpr fun x hx => ?_,
      fun i => (Ideal.Quotient.lift_mk ..).trans (aeval_X ..)⟩
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (key hA iA P hx)
  obtain ⟨g, hg, eg⟩ := emb ha ia
  obtain ⟨g', hg', eg'⟩ := emb hb ib
  obtain ⟨σ, hσ⟩ := conjugate_embeddings hg hg'
  exact ⟨σ, fun i => by rw [← eg, ← eg', hσ]⟩

variable {t : Type} [Fintype t] {x : t → ℂ} {idx : Fin m → t}
  {S : Family x idx} {n : ℕ}

local notation "a" => x ∘ idx

private lemma sheet_alg {A} (hA : A ∈ ball a (S.r n))
    (ai : AlgebraicIndependent ℚ A) (i) :
    IsAlgebraic (adjoin ℚ (Set.range A)) (S.w n A i) := by
  have h := ((S.sheet n).sizedRoot hA i).rank ai _ le_rfl
  have := Module.rank_lt_aleph0_iff.mp (h.trans_lt Cardinal.natCast_lt_aleph0)
  exact (isIntegral_iff.mp (Algebra.IsIntegral.isIntegral
    (AdjoinSimple.gen _ (S.w n A i)))).isAlgebraic

local notation "U" => ball a (S.r n)

public lemma analytic_slot (i : t) : AnalyticOnNhd ℂ (fun A => S.w n A i) U :=
  fun _ h => ((ContinuousLinearMap.proj i) : (t → ℂ) →L[ℂ] ℂ).analyticAt _
    |>.comp ((S.sheet n).analytic _ h)

open Complex

public theorem transport (L : (Base) → ι → ℂ) (y : ι → t)
    (han : ∀ i, AnalyticOnNhd ℂ (fun A => L A i) U)
    (ex : ∀ A ∈ U, ∀ i, exp (L A i) = S.w n A (y i))
    (d : ℕ) {A} (hA : A ∈ U) (ai : AlgebraicIndependent ℚ A) :
    ∃ σ : Gal(ℂ/ℚ), (∀ i, σ (S.w n a i) = S.w n A i) ∧
      ∀ i, σ (exp (L a i / 2 ^ d)) = exp (L A i / 2 ^ d) := by
  let f B := Sum.elim (S.w n B) (fun i => exp (L B i / 2 ^ d))
  suffices ∃ σ : Gal(ℂ/ℚ), ∀ i, σ (f a i) = f A i by
    obtain ⟨σ, h⟩ := this
    exact ⟨σ, fun i => h (.inl i), fun i => h (.inr i)⟩
  refine conjugate isOpen_ball ((convex_ball ..).isConnected ⟨_, hA⟩) f
    (Sum.inl ∘ idx) ?_ (S.sheet n).base ?_
    (mem_ball_self (S.sheet n).radius) hA S.indep ai
  · rintro (i | i)
    · exact analytic_slot i
    · exact ((han i).div_const).cexp
  · rintro B hB iB (i | i)
    · exact sheet_alg hB iB i
    · apply IsAlgebraic.of_pow (by positivity : 0 < 2 ^ d)
      rw [show f B (.inr i) = exp _ from rfl, ← exp_natCast_mul, Nat.cast_pow, Nat.cast_ofNat,
        mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num)), ex B hB]
      exact sheet_alg hB iB _

/-- Transport including finite-level exponential lifts. -/
public theorem SheetOrbit.transport {z y : Option ι → t} {R}
    (st : SheetOrbit S z y n R) (d : ℕ) {A}
    (hA : A ∈ U) (ai : AlgebraicIndependent ℚ A) :
    ∃ σ : Gal(ℂ/ℚ), (∀ i, σ (S.w n a i) = S.w n A i) ∧
      ∀ i, σ (exp (st.L a i / 2 ^ d)) = exp (st.L A i / 2 ^ d) :=
  Orbit.transport st.L y st.analytic (fun _ => st.exponential) d hA ai

end OAI.NumberTheory.Transcendence.Schanuel.Orbit
