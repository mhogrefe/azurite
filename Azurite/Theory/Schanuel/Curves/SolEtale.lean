/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Curves/SolEtale.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/- This file was written for this repository. -/
module

public import Azurite.Theory.Schanuel.Curves.SolMaps
public import Azurite.Theory.Schanuel.Geo.An.Immersion
public import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.RingTheory.Unramified.LocalStructure

set_option linter.all false -- as in the upstream build

/-!
# Étale maps on complex points

For an étale algebra `A → B`, restriction `Sol ι B → Sol ι A` is a local biholomorphism.
Locally `B` is standard étale over `A`, so a point is a simple root of a monic polynomial
over its image, and the holomorphic implicit function theorem continues that root.
-/

@[expose] public section
noncomputable section

open Filter Topology Polynomial OAI.NumberTheory.Transcendence.Analytic
open scoped ContDiff

namespace OAI.NumberTheory.Transcendence.Sol

variable {R A C : Type*} [CommRing R] [CommRing A] [CommRing C] [Algebra R A] [Algebra R C]
  [Algebra A C] [IsScalarTower R A C] {ι : R →+* ℂ}

namespace StandardEtale

variable (P : StandardEtalePresentation A C)

/-- The coefficients of `P.f` at a point. -/
def coeffs (y : Sol ι A) : Cn (P.f.natDegree + 1) := fun i => y (P.f.coeff i)

/-- The polynomial with coefficients `v.1`, evaluated at `v.2`. -/
def eqn {n : ℕ} (v : Cn (n + 1) × ℂ) : ℂ := ∑ i : Fin (n + 1), v.1 i * v.2 ^ (i : ℕ)

lemma contDiff_eqn {n : ℕ} : ContDiff ℂ ω (eqn (n := n)) :=
  ContDiff.sum fun i _ => by fun_prop

omit [Algebra R C] [IsScalarTower R A C] in
lemma eqn_coeffs (y : Sol ι A) (τ : ℂ) :
    eqn (coeffs P y, τ) = (P.f.map y.toRingHom).eval τ := by
  rw [eval_map, eval₂_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range (fun i => y.toRingHom (P.f.coeff i) * τ ^ i)]
  rfl

lemma eval_map_restrict (q : Sol ι C) (p : A[X]) :
    (p.map (q.restrict A).toRingHom).eval (q P.x) = q (aeval P.x p) := by
  rw [eval_map, aeval_def]
  exact (Polynomial.hom_eval₂ p (algebraMap A C) q.toRingHom P.x).symm

lemma eqn_eq_zero (q : Sol ι C) : eqn (coeffs P (q.restrict A), q P.x) = 0 := by
  rw [eqn_coeffs, eval_map_restrict, P.hasMap.1, map_zero]

/-- A holomorphic root of `P.f` near a point, unique near that point. -/
lemma exists_root (q₀ : Sol ι C) :
    ∃ ψ : Cn (P.f.natDegree + 1) → ℂ,
      (∀ᶠ v in 𝓝 (coeffs P (q₀.restrict A)), AnalyticAt ℂ ψ v) ∧
      ψ (coeffs P (q₀.restrict A)) = q₀ P.x ∧
      (∀ᶠ v in 𝓝 (coeffs P (q₀.restrict A)), eqn (v, ψ v) = 0) ∧
      (∀ᶠ v in 𝓝 (coeffs P (q₀.restrict A), q₀ P.x), eqn v = 0 → ψ v.1 = v.2) := by
  set y₀ := q₀.restrict A
  set u := (coeffs P y₀, q₀ P.x)
  have cd : ContDiffAt ℂ ω eqn u := contDiff_eqn.contDiffAt
  have pn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set c := (P.f.derivative.map y₀.toRingHom).eval u.2
  have hder : HasDerivAt (fun τ => eqn (u.1, τ)) c u.2 := by
    have h := Polynomial.hasDerivAt (P.f.map y₀.toRingHom) u.2
    rw [derivative_map] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun τ => eqn_coeffs P y₀ τ)
  have hc : c ≠ 0 := by
    change (P.f.derivative.map y₀.toRingHom).eval (q₀ P.x) ≠ 0
    rw [eval_map_restrict]
    obtain ⟨p₁, p₂, n, e⟩ := P.cond
    intro h0
    have h := congrArg (fun p => q₀ (aeval P.x p)) e
    simp only [map_add, map_mul, map_pow, h0, P.hasMap.1, zero_mul, add_zero] at h
    exact ((P.hasMap.2.map q₀).pow n).ne_zero h.symm
  have hfd : fderiv ℂ eqn u ∘L ContinuousLinearMap.inr ℂ _ ℂ =
      (1 : ℂ →L[ℂ] ℂ).smulRight c := by
    have h1 : HasFDerivAt eqn (fderiv ℂ eqn u) u :=
      (cd.differentiableAt (by simp)).hasFDerivAt
    exact (h1.comp u.2 (hasFDerivAt_prodMk_right u.1 u.2)).unique hder.hasFDerivAt
  have if₂ : (fderiv ℂ eqn u ∘L ContinuousLinearMap.inr ℂ _ ℂ).IsInvertible := by
    rw [hfd]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 c hc), by ext; simp⟩
  refine ⟨cd.implicitFunction pn if₂,
    (cd.contDiffAt_implicitFunction pn if₂).analyticAt.eventually_analyticAt,
    cd.implicitFunction_apply_self pn if₂, ?_, ?_⟩
  · filter_upwards [cd.eventually_apply_implicitFunction pn if₂] with v hv
    rw [hv]
    exact eqn_eq_zero P q₀
  · filter_upwards [cd.eventually_apply_eq_iff_implicitFunction pn if₂] with v hv h
    exact hv.mp (h.trans (eqn_eq_zero P q₀).symm)

/-- The algebra map over `y` sending `P.x` to a root `τ` of `P.f` where `P.g` does not vanish. -/
def ofRootHom (y : Sol ι A) (τ : ℂ)
    (h : (P.f.map y.toRingHom).eval τ = 0 ∧ (P.g.map y.toRingHom).eval τ ≠ 0) :
    @AlgHom A C ℂ _ _ _ _ y.toRingHom.toAlgebra :=
  letI := y.toRingHom.toAlgebra
  have e (p : A[X]) : aeval τ p = (p.map y.toRingHom).eval τ := by
    rw [aeval_def, eval_map]
    rfl
  (P.lift τ ⟨(e _).trans h.1, (e _).symm ▸ isUnit_iff_ne_zero.mpr h.2⟩).comp
    P.equivRing.toAlgHom

omit [Algebra R C] [IsScalarTower R A C] in
lemma ofRootHom_algebraMap (y : Sol ι A) (τ : ℂ) (h) (a : A) :
    ofRootHom P y τ h (algebraMap A C a) = y a :=
  letI := y.toRingHom.toAlgebra
  (ofRootHom P y τ h).commutes a

/-- `ofRootHom` as a point. -/
def ofRoot (y : Sol ι A) (τ : ℂ)
    (h : (P.f.map y.toRingHom).eval τ = 0 ∧ (P.g.map y.toRingHom).eval τ ≠ 0) : Sol ι C :=
  letI := y.toRingHom.toAlgebra
  ⟨(ofRootHom P y τ h).toRingHom, fun r => by
    rw [IsScalarTower.algebraMap_apply R A C]
    exact (ofRootHom_algebraMap P y τ h _).trans (y.commutes r)⟩

variable {P} {y : Sol ι A} {τ : ℂ}
  {h : (P.f.map y.toRingHom).eval τ = 0 ∧ (P.g.map y.toRingHom).eval τ ≠ 0}

lemma ofRoot_apply (c : C) : ofRoot P y τ h c = ofRootHom P y τ h c := rfl

lemma ofRoot_algebraMap (a : A) : ofRoot P y τ h (algebraMap A C a) = y a :=
  ofRootHom_algebraMap P y τ h a

lemma restrict_ofRoot : (ofRoot P y τ h).restrict A = y :=
  Sol.ext fun a => (restrict_apply _ a).trans (ofRoot_algebraMap a)

lemma ofRoot_x : ofRoot P y τ h P.x = τ := by
  let := y.toRingHom.toAlgebra
  rw [ofRoot_apply]
  simp only [ofRootHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    StandardEtalePresentation.equivRing_x]
  exact StandardEtalePair.lift_X ..

lemma ofRoot_eq (q : Sol ι C) (hq : q.restrict A = y) (hx : q P.x = τ) :
    ofRoot P y τ h = q := by
  subst hq hx
  let := (q.restrict A).toRingHom.toAlgebra
  let f₂ : C →ₐ[A] ℂ := { toRingHom := q.toRingHom, commutes' := fun _ => rfl }
  have e : ofRootHom P _ _ h = f₂ := P.hom_ext (by rw [← ofRoot_apply, ofRoot_x]; rfl)
  exact Sol.ext fun c => (ofRoot_apply c).trans (DFunLike.congr_fun e c)

include P in
/-- On a standard étale algebra, restriction is a local biholomorphism. -/
theorem holIsoAt_restrict (q₀ : Sol ι C) : HolIsoAt (restrict A) q₀ := by
  classical
  set y₀ := q₀.restrict A
  obtain ⟨ψ, han, h0, hroot, huniq⟩ := exists_root P q₀
  let τ : Sol ι A → ℂ := fun y => ψ (coeffs P y)
  have hw : Continuous (coeffs P (ι := ι)) := continuous_pi fun i => continuous_apply _
  have hwreg (y : Sol ι A) : HolAt (coeffs P (ι := ι)) y :=
    regAt_pi.mpr fun i => regAt_apply y _
  have heval (p : A[X]) {y : Sol ι A} (hτ : ContinuousAt τ y) :
      ContinuousAt (fun y : Sol ι A => (p.map y.toRingHom).eval (τ y)) y := by
    simp only [eval_map, eval₂_eq_sum_range]
    exact tendsto_finsetSum _ fun i _ =>
      (continuous_apply (p.coeff i)).continuousAt.mul (hτ.pow i)
  let Good (y : Sol ι A) : Prop := AnalyticAt ℂ ψ (coeffs P y) ∧
    ((P.f.map y.toRingHom).eval (τ y) = 0 ∧ (P.g.map y.toRingHom).eval (τ y) ≠ 0)
  have hgood : ∀ᶠ y in 𝓝 y₀, Good y := by
    have ht := hw.continuousAt (x := y₀)
    have hne : (P.g.map y₀.toRingHom).eval (τ y₀) ≠ 0 := by
      change (P.g.map y₀.toRingHom).eval (ψ (coeffs P y₀)) ≠ 0
      rw [h0, eval_map_restrict]
      exact (P.hasMap.2.map q₀).ne_zero
    filter_upwards [ht.eventually han, ht.eventually hroot,
      (heval P.g (han.self_of_nhds.continuousAt.comp ht)).eventually_ne hne] with y h1 h2 h3
    exact ⟨h1, by rwa [← eqn_coeffs], h3⟩
  let G (y : Sol ι A) : Sol ι C := if hy : Good y then ofRoot P y (τ y) hy.2 else q₀
  have hG {y : Sol ι A} (hy : Good y) : G y = ofRoot P y (τ y) hy.2 := dite_eq_left hy
  refine ⟨regAt_restrict A q₀, G, ?_, ?_, ?_⟩
  · rw [regAt_iff]
    filter_upwards [eventually_eventually_nhds.mpr hgood] with y hy
    let T : Subalgebra A C :=
      { carrier := {c | HolAt (fun z => G z c) y}
        mul_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq, map_mul]; exact RegAt.mul ha hb
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq, map_add]; exact RegAt.add ha hb
        algebraMap_mem' := fun a => (regAt_apply y a).congr
          (hy.mono fun z hz => by dsimp only; rw [hG hz, ofRoot_algebraMap]) }
    have hx : P.x ∈ T := ((holAt_of_analyticAt hy.self_of_nhds.1).comp (hwreg y)).congr
      (hy.mono fun z hz => by dsimp only; rw [hG hz, ofRoot_x]; rfl)
    have haeval (p : A[X]) : aeval P.x p ∈ T :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx) (aeval_mem_adjoin_singleton A P.x)
    have hu : ((P.hasMap.2.unit⁻¹ : Cˣ) : C) ∈ T := by
      refine ((regAt_const (c := (1 : ℂ))).div (haeval P.g) ?_).congr
        (Eventually.of_forall fun z => ?_)
      · exact (P.hasMap.2.map (G y)).ne_zero
      · refine (eq_one_div_of_mul_eq_one_left ?_).symm
        rw [← map_mul, IsUnit.val_inv_mul, map_one]
    intro c
    obtain ⟨r, rfl⟩ := P.lift_bijective.surjective c
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective r
    change (aevalAeval P.x ((P.hasMap.2.unit⁻¹ : Cˣ) : C)) Q ∈ T
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact T.add_mem hp hq
    | monomial n q =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
      exact T.mul_mem (haeval q) (T.pow_mem hu n)
  · have hc : ContinuousAt (fun q : Sol ι C => (coeffs P (q.restrict A), q P.x)) q₀ :=
      ((hw.comp (continuous_restrict A)).continuousAt).prodMk (continuous_apply _).continuousAt
    filter_upwards [(continuous_restrict A).continuousAt.eventually hgood,
      hc.eventually huniq] with q hq hu
    rw [Function.comp_apply, hG hq, id]
    exact ofRoot_eq q rfl (hu (eqn_eq_zero P q)).symm
  · filter_upwards [hgood] with y hy
    rw [Function.comp_apply, hG hy, restrict_ofRoot, id]

end StandardEtale

/-- For an étale algebra, restriction is a local biholomorphism. -/
theorem holIsoAt_restrict {R : Type} [CommRing R] (A : Type) [CommRing A] [Algebra R A]
    {B : Type} [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Algebra.Etale A B] {ι : R →+* ℂ} (p : Sol ι B) :
    HolIsoAt (restrict A) p := by
  let Q := RingHom.ker p.toRingHom
  have : Q.IsPrime := RingHom.ker_isPrime _
  have : Algebra.FormallyEtale A (Localization.AtPrime Q) :=
    Algebra.FormallyEtale.comp A B _
  obtain ⟨s, hs, _⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A) Q
  let C := Localization.Away s
  let ps : Sol ι C := p.liftAway C s (isUnit_iff_ne_zero.mpr hs)
  have : Algebra.IsStandardEtale B C := .of_isLocalizationAway s
  have hA := StandardEtale.holIsoAt_restrict (P :=
    (Algebra.IsStandardEtale.nonempty_standardEtalePresentation (R := A) (S := C)).some) ps
  have hB := StandardEtale.holIsoAt_restrict (P :=
    (Algebra.IsStandardEtale.nonempty_standardEtalePresentation (R := B) (S := C)).some) ps
  have e : (restrict A : Sol ι B → Sol ι A) ∘ (restrict B : Sol ι C → Sol ι B) =
      (restrict A : Sol ι C → Sol ι A) :=
    funext fun q => Sol.ext fun a => congrArg q (IsScalarTower.algebraMap_apply A B C a).symm
  rw [← e, hB.comp_iff] at hA
  simpa [ps] using hA

end OAI.NumberTheory.Transcendence.Sol
