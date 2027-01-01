/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Presentation/Tight.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Presentation.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Volume
public import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.Unitary
import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.Motion
import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.Scale
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Radius

set_option linter.all false -- as in the upstream build

section

/-!
# Orthonormal rows and row-space inclusion

Rectangular matrices with orthonormal rows, and row-space inclusions.
-/

@[expose] public noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace TensorBound

variable {A B C X Y Z I J : Type}

/-- The rows of M are orthonormal. -/
def OrthonormalRows [Fintype A] [Fintype X] (M : Matrix X A ℂ) : Prop :=
  ∀ v, M *ᵥ (Mᴴ *ᵥ v) = v

section

variable [Fintype A] [Fintype X] [Fintype Y]
variable {M : Matrix X A ℂ}

lemma fresh_iff [DecidableEq X] : OrthonormalRows M ↔ M * Mᴴ = 1 := by
  simp only [OrthonormalRows, mulVec_mulVec]
  exact ⟨fun h => Matrix.ext_of_mulVec_single (fun x => by rw [h, one_mulVec]),
    fun h v => by rw [h, one_mulVec]⟩

lemma OrthonormalRows.eq [DecidableEq X] (h : OrthonormalRows M) : M * Mᴴ = 1 := fresh_iff.mp h

lemma OrthonormalRows.surj (h : OrthonormalRows M) : Surj M := fun v => ⟨_, h v⟩

lemma OrthonormalRows.one [DecidableEq X] : OrthonormalRows (1 : Matrix X X ℂ) := by
  simp [fresh_iff]

lemma OrthonormalRows.mul {U : Matrix Y X ℂ} (hu : OrthonormalRows U) (hm : OrthonormalRows M) : OrthonormalRows (U * M) := by
  intro v
  rw [conjTranspose_mul, ← mulVec_mulVec, ← mulVec_mulVec, hm, hu]

lemma OrthonormalRows.kron [Fintype B] {N : Matrix Y B ℂ} (hm : OrthonormalRows M) (hn : OrthonormalRows N) :
    OrthonormalRows (M ⊗ₖ N) := by
  rw [fresh_iff, conjTranspose_kronecker, ← mul_kronecker_mul, hm.eq, hn.eq, one_kronecker_one]

lemma OrthonormalRows.rows (hm : OrthonormalRows M) {f : Y → X} (hf : Injective f) :
    OrthonormalRows (M.submatrix f id) := by
  rw [fresh_iff]
  change (M * Mᴴ).submatrix f f = _
  ext a b
  simp [hm.eq, Matrix.one_apply, hf.eq_iff]

lemma OrthonormalRows.empty [IsEmpty X] : OrthonormalRows M := fun _ => funext isEmptyElim

end

/-- Row-space inclusion, bigger first. -/
def ContainsRows [Fintype A] (M : Matrix X A ℂ) (L : Matrix Y A ℂ) : Prop :=
  ∀ v, M *ᵥ v = 0 → L *ᵥ v = 0

section

variable [Fintype A] {M : Matrix X A ℂ} {L : Matrix Y A ℂ}

lemma ContainsRows.refl (M : Matrix X A ℂ) : ContainsRows M M := fun _ => id

lemma ContainsRows.mul [Fintype Y] (h : ContainsRows M L) (U : Matrix Z Y ℂ) : ContainsRows M (U * L) :=
  fun v hv => by rw [← mulVec_mulVec, h v hv, mulVec_zero]

lemma ContainsRows.rows (h : ContainsRows M L) (f : Z → Y) : ContainsRows M (L.submatrix f id) :=
  fun v hv => congrArg (· ∘ f) (h v hv)

lemma ContainsRows.factor [Fintype X] (h : ContainsRows M L) (hm : OrthonormalRows M) : L * Mᴴ * M = L := by
  have e (v) : (L * Mᴴ * M) *ᵥ v = L *ᵥ v := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub]
    apply h
    rw [mulVec_sub, hm, sub_self]
  exact Matrix.ext_of_mulVec_single (fun _ => e _)

lemma ContainsRows.kron [Fintype X] [Fintype B] [Fintype I] {N : Matrix I B ℂ}
    {K : Matrix J B ℂ} (h : ContainsRows M L) (k : ContainsRows N K) (hm : OrthonormalRows M) (hn : OrthonormalRows N) :
    ContainsRows (M ⊗ₖ N) (L ⊗ₖ K) := by
  rw [← h.factor hm, ← k.factor hn, mul_kronecker_mul]
  exact (ContainsRows.refl _).mul _

end

section

variable [Fintype I] [Nonempty I] {X Y : I → Type} {m : I → PortLayout}
variable (M : ∀ i, Matrix (X i) (m i).port ℂ)
variable (hm : ∀ i, Surj (M i))

include hm in
@[implicit_reducible] def stack : Gen (Sigma X) :=
  Gen.sigma fun i => ⟨m i, M i, hm i⟩

variable (L : ∀ i, Matrix (Y i) (m i).port ℂ) (hl : ∀ i, Surj (L i))

lemma ContainsRows.stack (h : ∀ i, ContainsRows (M i) (L i)) :
    ContainsRows (stack M hm).mat (stack L hl).mat := by
  let g : ∀ i, Gen (X i) := fun i => ⟨m i,M i,hm i⟩
  let f : ∀ i, Gen (Y i) := fun i => ⟨m i,L i,hl i⟩
  intro v hv
  ext ⟨i,y⟩
  refine (Gen.sigmaMat_mulVec f v i y).trans ?_
  exact congrFun (h i _ (funext fun a =>
    (Gen.sigmaMat_mulVec g v i a).symm.trans (congrFun hv ⟨i,a⟩))) y

end

section

variable [Fintype I] [Nonempty I] {X : I → Type} [∀ i, Fintype (X i)]
variable (g : ∀ i, Gen (X i))

lemma restrict_conj (v : Sigma X → ℂ) (i : I) :
    (((Gen.sigma g).mat)ᴴ *ᵥ v) ∘ PortLayout.tag (fun i => (g i).portLayout) i
      = (g i).matᴴ *ᵥ (v ∘ Sigma.mk i) := by
  ext p
  simp only [mulVec, Function.comp_apply, dotProduct, conjTranspose_apply]
  symm
  apply Fintype.sum_of_injective (Sigma.mk i) sigma_mk_injective
  · rintro ⟨j,y⟩ h
    rw [Gen.sigma_mat_eq_zero, star_zero, zero_mul]
    rintro ⟨q,e⟩
    have : i = j := congrArg Sigma.fst (PortLayout.tag_sigma_injective (fun i => (g i).portLayout)
      (a₁ := ⟨i,p⟩) (a₂ := ⟨j,q⟩) e.symm)
    subst j
    exact h ⟨_,rfl⟩
  · simp [Gen.sigma_mat_tag]

lemma OrthonormalRows.sigma (h : ∀ i, OrthonormalRows (g i).mat) : OrthonormalRows (Gen.sigma g).mat := by
  intro v
  ext ⟨i,x⟩
  refine (Gen.sigmaMat_mulVec g _ i x).trans ?_
  rw [restrict_conj, h i]
  rfl

end
end TensorBound
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end

end

/-!
# Tight presentation resources

The teleportation budget grows like Euclidean distance from
hub to a farthest site, times log dimension, plus a controlled error.
-/

@[expose] public noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
open scoped ComplexConjugate
variable {X Y Z I A B : Type} {a b : ℝ}

namespace TensorBound

def far (m : PortLayout) (h : ℝ) : ℝ := Real.sqrt (h^2 + m.rad^2)

lemma far_mono {m n : PortLayout} (k : m.rad ≤ n.rad) (h : ℝ) : far m h ≤ far n h := by
  unfold far
  have := m.rad_nonneg
  gcongr

lemma le_far (m : PortLayout) (h : ℝ) : h ≤ far m h :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

lemma tends_far (m : PortLayout) : Tendsto (fun h => far m h - h) atTop (𝓝 0) :=
  Side.tends_sq _

lemma tp_mul [Fintype X] [Fintype Y] [Fintype Z]
    {M : Matrix X Y ℂ} {N : Matrix Y Z ℂ}
    {L : Layout Plane X} {K : Layout Plane Y} {J : Layout Plane Z}
    (h : TP (L.prod K) (vec M) a) (k : TP (K.prod J) (vec N) b) :
    TP (L.prod J) (vec (M * N)) (a+b) :=
  ((h.tmul k).pull (M := (L.prod J).prod K)
    (f := fun p => ((p.1.1,p.2), p.2, p.1.2))
    (fun _ _ _ r => ⟨⟨r.1.1,r.2⟩, r.2, r.1.2⟩)).contract

end TensorBound

namespace Gen

/-- Conjugate resource. -/
@[implicit_reducible] def shadow (g : Gen X) : Gen X where
  portLayout := g.portLayout
  mat := g.mat.map conj
  surj v := by
    obtain ⟨u,hu⟩ := g.surj (conj ∘ v)
    refine ⟨conj ∘ u, funext fun x => ?_⟩
    simpa [mulVec, dotProduct] using congrArg conj (congrFun hu x)

@[simp] lemma shadow_shadow (g : Gen X) : g.shadow.shadow = g := by
  cases g
  simp [shadow, Matrix.map_map]
  ext; simp

lemma shadow_prod (g : Gen X) (k : Gen Y) :
    (g.prod k).shadow = g.shadow.prod k.shadow := by
  unfold shadow prod
  congr 1
  ext; exact map_mul conj _ _

variable [Fintype X] [Fintype Y]

/-- A tight resource, with an additive allowance a (in nats·distance units). -/
structure Thread (g : Gen X) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  fresh : OrthonormalRows g.mat
  tp (s : Side) {h : ℝ} (hh : 0 < h) :
    TP (g.portLayout.scene (s.hub h) X) (vec g.mat)
      (far g.portLayout h * bits X + a / Real.log 2)

variable {g : Gen X}

lemma Thread.mono (t : g.Thread a) (h : a ≤ b) : g.Thread b :=
  ⟨t.nonneg.trans h,t.fresh,fun s _ hh => (t.tp s hh).mono (by gcongr)⟩

lemma thread_empty [IsEmpty X] (g : Gen X) : g.Thread 0 :=
  ⟨le_rfl,OrthonormalRows.empty,fun _ _ _ => (TP.zero _ _).congr (fun x => isEmptyElim x.1)⟩

lemma Thread.shadow (t : g.Thread a) : g.shadow.Thread a := by
  refine ⟨t.nonneg,?_,fun s _ hh => tp_hom (t.tp s hh) conj⟩
  rw [fresh_iff]
  ext x y
  simpa [Gen.shadow, Matrix.mul_apply, Matrix.one_apply] using
    congrArg conj (congr_fun (congr_fun t.fresh.eq x) y)

lemma thread_pulse [Nonempty X] [DecidableEq X] (net : Layout ℝ X) :
    (pulse net).Thread 0 := by
  refine ⟨le_rfl,OrthonormalRows.one,fun s h _ => ?_⟩
  let g := pulse net
  rw [zero_div, add_zero]
  have d y (hy : y ∈ net.supp) : dist (s.hub h) (wall y) ≤ far g.portLayout h := by
    rw [Side.dist_hub_wall, ← sq_abs y]
    unfold far
    gcongr
    exact g.portLayout.le_rad ((g.portLayout.mem_sites y).mpr (.inr hy))
  exact (tp_motion_le net (fun _ => s.hub h) wall d).pull (f := id)
    (fun _ _ _ r => ⟨(Layout.rel_map ..).mpr (fun _ e => by simp [r.1 e.symm]), r.2⟩)

lemma Thread.prod {k : Gen Y} (t : g.Thread a) (u : k.Thread b) :
    (g.prod k).Thread (a+b) := by
  have nn := add_nonneg t.nonneg u.nonneg
  rcases isEmpty_or_nonempty X with _|_
  · exact (thread_empty _).mono nn
  rcases isEmpty_or_nonempty Y with _|_
  · exact (thread_empty _).mono nn
  refine ⟨nn,t.fresh.kron u.fresh,fun s h hh => ?_⟩
  have c := tp_kron (t.tp s hh) (u.tp s hh)
  rw [PortLayout.scene]
  change TP ((Layout.atom _ _).prod (g.portLayout.prod k.portLayout).bank) _ _
  rw [PortLayout.prod_bank]
  refine TP.mono (c.pull (f := id)
    (fun _ _ _ r => ⟨⟨fun e => congrArg Prod.fst (r.1 e),
      fun e => congrArg Prod.snd (r.1 e)⟩, r.2⟩)) ?_

  rw [add_add_add_comm, add_div, bits_prod, mul_add]
  exact add_le_add_left (add_le_add
    (mul_le_mul_of_nonneg_right (far_mono (PortLayout.rad_prod_l ..) h) (bits_nonneg X))
    (mul_le_mul_of_nonneg_right (far_mono (PortLayout.rad_prod_r ..) h) (bits_nonneg Y))) _

lemma Thread.push (t : g.Thread a) {U : Matrix Y X ℂ}
    (hu : OrthonormalRows U) (e : Fintype.card Y = Fintype.card X) :
    (g.push U hu.surj).Thread a := by
  refine ⟨t.nonneg,hu.mul t.fresh,fun s h hh => ?_⟩
  rw [bits_eq, e, ← bits_eq]
  exact (tp_mul (tp_site _ U) (t.tp s hh)).mono (zero_add _).le

lemma Thread.rows (t : g.Thread a) (f : Y → X) (hf : Injective f)
    (e : Fintype.card Y = Fintype.card X) :
    (g.rows f hf).Thread a := by
  refine ⟨t.nonneg,t.fresh.rows hf,fun s h hh => ?_⟩
  rw [bits_eq, e, ← bits_eq]
  exact (t.tp s hh).pull (M := g.portLayout.scene (s.hub h) Y) (f := fun x => (f x.1,x.2))
    (fun _ _ _ r => ⟨fun he => congrArg f (r.1 he),r.2⟩)
