/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Shared/IsPoly.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Analysis.Analytic.Uniqueness

set_option linter.all false -- as in the upstream build
/-!
# Continuous polynomial functions

`IsPoly` abbreviates Mathlib's `CPolynomialOn` on the whole space. This file
registers it with `fun_prop` and supplies basic API, including matrix expressions
(`Matrix.Norms.Elementwise`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]

variable (𝕜) in
/-- Everywhere polynomial locally. -/
@[fun_prop] def IsPoly (f : E → F) : Prop := CPolynomialOn 𝕜 f Set.univ

namespace IsPoly

variable {f : E → F}

lemma cpolynomialAt (hf : IsPoly 𝕜 f) (x : E) : CPolynomialAt 𝕜 f x :=
  hf x (Set.mem_univ x)

lemma analyticAt (hf : IsPoly 𝕜 f) (x : E) : AnalyticAt 𝕜 f x :=
  (hf.cpolynomialAt x).analyticAt

lemma differentiable (hf : IsPoly 𝕜 f) : Differentiable 𝕜 f :=
  fun x => (hf.analyticAt x).differentiableAt

lemma congr {g : E → F} (hf : IsPoly 𝕜 f) (h : ∀ x, f x = g x) : IsPoly 𝕜 g :=
  funext h ▸ hf

@[fun_prop]
lemma const {c : F} : IsPoly 𝕜 (fun _ : E => c) := CPolynomialOn_const

@[fun_prop]
lemma clm (L : E →L[𝕜] F) : IsPoly 𝕜 L := L.cpolynomialOn _

@[fun_prop]
lemma id : IsPoly 𝕜 (fun x : E => x) := clm (.id 𝕜 E)

@[fun_prop]
lemma comp {f : F → G} {g : E → F} (hf : IsPoly 𝕜 f) (hg : IsPoly 𝕜 g) :
    IsPoly 𝕜 (fun x => f (g x)) :=
  CPolynomialOn.comp hf hg fun _ _ => Set.mem_univ _

@[fun_prop]
lemma add {g : E → F} (hf : IsPoly 𝕜 f) (hg : IsPoly 𝕜 g) :
    IsPoly 𝕜 (fun x => f x + g x) := CPolynomialOn.add hf hg

@[fun_prop]
lemma sum {ι : Type*} {s : Finset ι} {f : ι → E → F} (hf : ∀ i ∈ s, IsPoly 𝕜 (f i)) :
    IsPoly 𝕜 (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (hf i (by simp)) (ih fun j hj => hf j (by simp [hj]))

@[fun_prop]
lemma prodMk {g : E → G} (hf : IsPoly 𝕜 f) (hg : IsPoly 𝕜 g) :
    IsPoly 𝕜 (fun x => (f x, g x)) := by
  refine (((clm (.inl 𝕜 F G)).comp hf).add ((clm (.inr 𝕜 F G)).comp hg)).congr ?_
  intro x
  exact Prod.ext (add_zero _) (zero_add _)

section

variable {ι : Type*} [Fintype ι] {G : ι → Type*}
  [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace 𝕜 (G i)]

@[fun_prop]
lemma eval (i : ι) : IsPoly 𝕜 (fun x : ∀ i, G i => x i) :=
  clm (𝕜 := 𝕜) (.proj (φ := G) i)

lemma apply {f : E → ∀ i, G i} (hf : IsPoly 𝕜 f) (i : ι) :
    IsPoly 𝕜 (fun x => f x i) := (eval i).comp hf

@[fun_prop]
lemma pi {f : E → ∀ i, G i} (hf : ∀ i, IsPoly 𝕜 (fun x => f x i)) :
    IsPoly 𝕜 (fun x i => f x i) := by
  classical
  refine (sum (s := Finset.univ) (fun i _ => (clm (.single 𝕜 G i)).comp (hf i))).congr ?_
  intro x
  ext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [Ne.symm hji]
  · simp

lemma pi_iff {f : E → ∀ i, G i} : IsPoly 𝕜 f ↔ ∀ i, IsPoly 𝕜 (fun x => f x i) :=
  ⟨apply, pi⟩

end

lemma bilin_map (L : E →L[𝕜] F →L[𝕜] G) :
    IsPoly 𝕜 (fun x : E × F => L x.1 x.2) := by
  intro x hx
  refine ⟨_, 3, _, L.hasFPowerSeriesOnBall_bilinear x, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, (Nat.sub_add_cancel hn).symm⟩
  exact L.fpowerSeriesBilinear_apply_add_three x k

lemma bilin (L : F →L[𝕜] G →L[𝕜] H) {g : E → G} (hf : IsPoly 𝕜 f) (hg : IsPoly 𝕜 g) :
    IsPoly 𝕜 (fun x => L (f x) (g x)) :=
  (bilin_map L).comp (hf.prodMk hg)

@[fun_prop]
lemma cmm {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace 𝕜 (A i)]
    (L : ContinuousMultilinearMap 𝕜 A F) :
    IsPoly 𝕜 L := L.cpolynomialOn

@[fun_prop]
lemma mul {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]
    {f g : E → A} (hf : IsPoly 𝕜 f) (hg : IsPoly 𝕜 g) :
    IsPoly 𝕜 (fun x => f x * g x) :=
  bilin (ContinuousLinearMap.mul 𝕜 A) hf hg

@[fun_prop]
lemma prod {ι A : Type*} [NormedCommRing A] [NormedAlgebra 𝕜 A]
    {s : Finset ι} {f : ι → E → A} (hf : ∀ i ∈ s, IsPoly 𝕜 (f i)) :
    IsPoly 𝕜 (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact mul (hf i (by simp)) (ih fun j hj => hf j (by simp [hj]))

section Matrix

open Matrix
open scoped Matrix.Norms.Elementwise

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

lemma matrix_iff {f : E → Matrix m n F} :
    IsPoly 𝕜 f ↔ ∀ i j, IsPoly 𝕜 (fun x => f x i j) :=
  (pi_iff (f := f)).trans (forall_congr' fun _ => pi_iff)

lemma entry {f : E → Matrix m n F} (hf : IsPoly 𝕜 f) (i : m) (j : n) :
    IsPoly 𝕜 (fun x => f x i j) := matrix_iff.mp hf i j

end Matrix

lemma partialSum (p : FormalMultilinearSeries 𝕜 E F) (n : ℕ) :
    IsPoly 𝕜 (p.partialSum n) :=
  sum fun i _ => (cmm (p i)).comp (pi fun _ => id)

variable [PreconnectedSpace E]

open Filter Topology

lemma eq_partialSum (hf : IsPoly 𝕜 f) :
    ∃ (p : FormalMultilinearSeries 𝕜 E F) (n : ℕ), f = p.partialSum n := by
  obtain ⟨p, n, r, h⟩ := hf.cpolynomialAt 0
  refine ⟨p, n, AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := 𝕜) (z₀ := 0)
    (fun x _ => hf.analyticAt x) (fun x _ => (partialSum p n).analyticAt x) ?_⟩
  filter_upwards [Metric.eball_mem_nhds (0 : E) h.r_pos] with x hx
  simpa using h.eq_partialSum x hx n le_rfl

lemma induction_on [FiniteDimensional 𝕜 E] {P : (E → F) → Prop} (hf : IsPoly 𝕜 f)
    (c : ∀ a, P (fun _ => a))
    (add : ∀ g h, P g → P h → P (fun x => g x + h x))
    (smul : ∀ (L : E →ₗ[𝕜] 𝕜) g, P g → P (fun x => L x • g x)) : P f := by
  classical
  obtain ⟨p, n, rfl⟩ := hf.eq_partialSum
  have sum {ι : Type} {f : ι → E → F} (h : ∀ i, P (f i)) (s : Finset ι) :
      P (fun x => ∑ i ∈ s, f i x) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact c _
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact add _ _ (h i) ih
  unfold FormalMultilinearSeries.partialSum
  refine sum (fun i => ?_) _
  let b := Module.finBasis 𝕜 E
  have eq (x : E) : p i (fun _ => x) =
      ∑ j : Fin i → Fin (Module.finrank 𝕜 E),
        (∏ k, b.coord (j k) x) • p i (fun k => b (j k)) := by
    conv => lhs; rw [← b.sum_repr x]
    rw [(p i).map_sum]
    congr 1
    ext j
    exact (p i).map_smul_univ _ _
  simp_rw [eq]
  refine sum (fun j => ?_) _
  induction (Finset.univ : Finset (Fin i)) using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, one_smul]; exact c _
  | @insert k s hk ih =>
    simp only [Finset.prod_insert hk, mul_smul]
    exact smul _ _ ih

open MvPolynomial

lemma mvPolynomial {ι A : Type*} [Fintype ι] [NormedCommRing A] [NormedAlgebra 𝕜 A]
    (p : MvPolynomial ι A) : IsPoly 𝕜 (fun x => p.eval x) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (eval i)

lemma mvPolynomial_iff {ι : Type*} [Fintype ι] [PreconnectedSpace 𝕜]
    {f : (ι → 𝕜) → 𝕜} :
    IsPoly 𝕜 f ↔ ∃ p : MvPolynomial ι 𝕜, ∀ x, p.eval x = f x := by
  refine ⟨?_, fun ⟨p,h⟩ => (mvPolynomial p).congr h⟩
  intro hf
  refine induction_on (P := fun f : (ι → 𝕜) → 𝕜 =>
    ∃ p : MvPolynomial ι 𝕜, ∀ x, p.eval x = f x) hf (fun a => ⟨C a, fun _ => eval_C _⟩) ?_ ?_
  · intro g h ig ih
    rcases ig with ⟨p,hp⟩
    rcases ih with ⟨q,hq⟩
    exact ⟨p+q, fun x => by rw [map_add, hp, hq]⟩
  · intro L g ig
    rcases ig with ⟨p,hp⟩
    refine ⟨(∑ i, X i * C (L (Pi.basisFun 𝕜 ι i))) * p, fun x => ?_⟩
    dsimp only
    rw [map_mul, hp, map_sum, smul_eq_mul]
    congr 1
    conv_rhs => rw [← (Pi.basisFun 𝕜 ι).sum_repr x]
    simp

end IsPoly

end OAI.NumberTheory.Transcendence
