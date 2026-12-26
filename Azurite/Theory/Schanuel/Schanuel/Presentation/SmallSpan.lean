/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Presentation/SmallSpan.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Spectrum.SingularValues
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Volume
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Tight
public import Azurite.Theory.Schanuel.Schanuel.Presentation.RowBlocks
import Azurite.Theory.Schanuel.Schanuel.Presentation.ColumnCost

set_option linter.all false -- as in the upstream build

section

/-!
# Aligning selected rows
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

variable [Fintype X] [Fintype Y] [Fintype Z]

open scoped InnerProductSpace

lemma OrthonormalRows.extend {M : Matrix X Y ℂ} (h : OrthonormalRows M)
    (d : Fintype.card (X ⊕ Z) = Fintype.card Y) :
    ∃ U : Matrix (X ⊕ Z) Y ℂ, OrthonormalRows U ∧ ∀ x, U (.inl x) = M x := by
  let v : X ⊕ Z → EuclideanSpace ℂ Y := Sum.elim (fun x => WithLp.toLp 2 (M x)) 0
  let s := Set.range (Sum.inl : X → X ⊕ Z)
  have o : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
    rw [PiLp.inner_apply]
    change (M * Mᴴ) y x = _
    simp [h.eq, Matrix.one_apply, eq_comm, Subtype.ext_iff]
  obtain ⟨b,hb⟩ := o.exists_orthonormalBasis_extension_of_card_eq (by rw [d]; simp)
  refine ⟨Matrix.of (fun t => (b t).ofLp), ?_, fun x =>
    congrArg WithLp.ofLp (hb _ ⟨x,rfl⟩)⟩
  rw [fresh_iff]
  ext x y
  have f := orthonormal_iff_ite.mp b.orthonormal y x
  rw [PiLp.inner_apply] at f
  exact f.trans (by simp [Matrix.one_apply, eq_comm])

lemma bij_of_surj {M : Matrix X Y ℂ} (h : Surj M)
    (d : Fintype.card X = Fintype.card Y) : Bijective M.mulVec :=
  ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := M.mulVecLin)
    (by simp [d])).mpr h,h⟩

lemma ContainsRows.align
    [Fintype A] {M : Matrix Y A ℂ} {F : Matrix X A ℂ}
    (e : ContainsRows M F) (h : OrthonormalRows M) (k : OrthonormalRows F) :
    ∃ (Z : Type) (_ : Fintype Z) (U : Matrix (X ⊕ Z) Y ℂ),
      OrthonormalRows U ∧ Fintype.card (X ⊕ Z) = Fintype.card Y ∧
      ContainsRows (U*M) M ∧ (U*M).submatrix Sum.inl id = F := by
  have r : OrthonormalRows (F*Mᴴ) := by
    rw [fresh_iff, conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc,e.factor h,k.eq]
  let Z := Fin (Fintype.card Y - Fintype.card X)
  have d : Fintype.card (X ⊕ Z) = Fintype.card Y := by
    rw [Fintype.card_sum,Fintype.card_fin]
    exact Nat.add_sub_of_le r.surj.card_le
  obtain ⟨U,hu,q⟩ := r.extend d
  refine ⟨Z,inferInstance,U,hu,d,fun v hv => ?_,?_⟩
  · apply (bij_of_surj hu.surj d).injective
    rw [mulVec_mulVec,hv,mulVec_zero]
  · refine Eq.trans ?_ (e.factor h)
    ext x y
    rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply, q]
    rfl

open Spectrum

variable [DecidableEq X] {F : Matrix X Y ℂ}

lemma stave_bij (s : LogSVD F) : Bijective (s.left * keys s.pitch).mulVec := by
  refine bij_of_surj (fun v => ?_) rfl
  obtain ⟨u,hu⟩ := s.surjective v
  exact ⟨s.right *ᵥ u, by rw [mulVec_mulVec, ← s.eq_mul, hu]⟩

omit [Fintype Z] in
lemma ContainsRows.stave {M : Matrix Z Y ℂ} (e : ContainsRows M F) (s : LogSVD F) :
    ContainsRows M s.right := by
  intro v h
  apply (stave_bij s).injective
  rw [mulVec_mulVec, ← s.eq_mul, e v h,mulVec_zero]
end TensorBound
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end

end

section

/-!
# Tagging tight resources

The sharp sum bound for TP with lengths interpolating dimension
weights and uniform overhead.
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

open Real (log)

lemma tp_extend [Fintype X] [Finite Y]
    {L : Layout Plane X} {K : Layout Plane Y} {t : X → ℂ}
    (h : TP L t a) {f : X → Y} (hf : Injective f) (r : L.Local K f) :
    TP K (Function.extend f t 0) a := by
  refine (h.res (Layout.res_kernel t
    (Layout.pure_eq (r.comp (L.local_fst K)) (L.local_snd K)))).congr (fun y => ?_)
  by_cases e : y ∈ Set.range f
  · obtain ⟨x,rfl⟩ := e
    simp [hf.eq_iff,hf.extend_apply]
  · simp [show ∀ x, f x ≠ y from fun x h => e ⟨x,h⟩]

variable [Fintype I]

private lemma combine {l m : I → ℝ}
    (hl : ∑ i, (2:ℝ)^(-l i) ≤ 1) (hm : ∑ i, (2:ℝ)^(-m i) ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (s : a+b = 1) :
    ∑ i, (2:ℝ)^(-(a*l i + b*m i)) ≤ 1 := calc
  _ ≤ ∑ i, (a * (2:ℝ)^(-l i) + b * (2:ℝ)^(-m i)) := Finset.sum_le_sum fun i _ => by
    simp only [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    rw [show log 2 * -(a * l i + b * m i) =
      a * (log 2 * -l i) + b * (log 2 * -m i) by ring]
    exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb s
  _ ≤ 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simpa only [mul_one,s] using add_le_add
      (mul_le_mul_of_nonneg_left hl ha) (mul_le_mul_of_nonneg_left hm hb)

variable {X : I → Type} [∀ i, Fintype (X i)]

omit [∀ i, Fintype (X i)] in
private lemma occ_sum {f : I → ℝ} (h : ∀ i, 0 ≤ f i) :
    ∑ i : {i // Nonempty (X i)}, f i ≤ ∑ i, f i := by
  rw [← Finset.sum_image Subtype.val_injective.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => h _)

private lemma occ_bound [Nonempty I] [Nonempty (Sigma X)]
    (ha : 0 ≤ a) (hb : 0 ≤ b) (s : a+b = 1) :
    ∑ i : {i // Nonempty (X i)},
      (2:ℝ) ^ (-(a * (bits (Sigma X) - bits (X i)) + b * bits I)) ≤ 1 := by
  apply combine _ _ ha hb s
  · have e (i : {i // Nonempty (X i)}) :
        (2:ℝ)^(-(bits (Sigma X) - bits (X i))) =
          Fintype.card (X i) / Fintype.card (Sigma X) := by
      have := i.2
      rw [neg_sub, Real.rpow_sub (by norm_num), rpow_bits, rpow_bits]
    simp only [e, ← Finset.sum_div]
    rw [div_le_one (by positivity), Fintype.card_sigma, Nat.cast_sum]
    exact occ_sum (f := fun i => Fintype.card (X i)) (fun _ => Nat.cast_nonneg _)
  · apply (occ_sum (f := fun _ => _) (fun _ => by positivity)).trans
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Real.rpow_neg (by norm_num), rpow_bits, mul_inv_cancel₀ (by positivity)]

/-- Sharp TP sum with a main term (cost d per row-bit)
and a smaller shared-tag overhead (extra width r). -/
lemma tp_digitPhase [Nonempty I] [Nonempty (Sigma X)] [Finite Y]
    {L : Layout Plane Y} {d r : ℝ}
    (hd : 0 < d) (hr : 0 ≤ r) (w : Width L.supp (d+r))
    {t : {i // Nonempty (X i)} → Y → ℂ}
    (h : ∀ i, TP L (t i) (d * bits (X i) + a)) :
    TP L (fun y => ∑ i, t i y)
      (d * bits (Sigma X) + a + r * bits I) := by
  have prop : d / (d+r) + r / (d+r) = 1 := by
    rw [← add_div, div_self (by positivity)]
  refine tp_sum_length w _ (occ_bound (by positivity) (by positivity) prop) (fun i => ?_)
  apply (h i).mono
  apply le_of_eq
  field_simp
  ring

end TensorBound

namespace Gen.Thread

variable [Fintype I] [Nonempty I] {X : I → Type} (g : ∀ i, Gen (X i))

def pin (i : I) (z : X i × (g i).portLayout.port) : Sigma X × (sigma g).portLayout.port :=
  (⟨i,z.1⟩,PortLayout.tag (fun j => (g j).portLayout) i z.2)

lemma pin_inj (i : I) : Injective (pin g i) := fun _ _ h => Prod.ext
  (sigma_mk_injective (congrArg Prod.fst h))
  (PortLayout.tag_injective _ i (congrArg Prod.snd h))

lemma pin_local (p : Plane) (i : I) :
    ((g i).portLayout.scene p (X i)).Local ((sigma g).portLayout.scene p (Sigma X)) (pin g i) := by
  have l : (g i).portLayout.net.Local (sigma g).portLayout.net
      (PortLayout.tag (fun j => (g j).portLayout) i) :=
    fun y x z => (PortLayout.tag_rel (fun j => (g j).portLayout) i x z y).mpr
  exact fun _ _ _ r => ⟨fun e => congrArg (Sigma.mk i) (r.1 e),(l.map wall) _ r.2⟩

lemma sigma_vec (w : Sigma X × (sigma g).portLayout.port) :
    ∑ i : {i // Nonempty (X i)}, Function.extend (pin g i) (vec (g i).mat) 0 w =
      vec (sigma g).mat w := by
  obtain ⟨⟨i,x⟩,p⟩ := w
  rw [Fintype.sum_eq_single ⟨i,⟨x⟩⟩]

  · change Function.extend (pin g i) (vec (g i).mat) 0 (⟨i,x⟩,p) = (sigma g).mat ⟨i,x⟩ p
    by_cases e : p ∈ Set.range (PortLayout.tag (fun j => (g j).portLayout) i)
    · obtain ⟨q,rfl⟩ := e
      rw [sigma_mat_tag]
      exact (pin_inj g i).extend_apply _ _ (x,q)
    · rw [sigma_mat_eq_zero g i x p e]
      refine Function.extend_apply' (f := pin g i) _ 0 _ ?_
      rintro ⟨z,h⟩; exact e ⟨z.2,congrArg Prod.snd h⟩
  · intro j hj
    refine Function.extend_apply' (f := pin g j) _ 0 _ ?_
    rintro ⟨z,h⟩; exact hj (Subtype.ext (congrArg Sigma.fst (congrArg Prod.fst h)))

lemma sigma_of_width [∀ i, Fintype (X i)] (t : ∀ i, (g i).Thread a)
    {r : ℝ} (hr : 0 ≤ r)
    (w : ∀ (s : Side) {h : ℝ}, 0 < h →
      Width ((sigma g).portLayout.scene (s.hub h) (Sigma X)).supp
        (far (sigma g).portLayout h + r)) :
    (sigma g).Thread (a + r * Real.log (Fintype.card I)) := by
  have nn : 0 ≤ (a + r * Real.log (Fintype.card I)) :=
    add_nonneg (t Classical.ofNonempty).nonneg (mul_nonneg hr
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I))))

  rcases isEmpty_or_nonempty (Sigma X) with _|_
  · exact (thread_empty _).mono nn
  refine ⟨nn, OrthonormalRows.sigma g (fun i => (t i).fresh), fun s h hh => ?_⟩
  rw [add_div, mul_div_assoc, ← add_assoc, ← Real.logb, ← bits_eq,
    ← funext (sigma_vec g)]
  refine tp_digitPhase (hh.trans_le (le_far ..)) hr (w s hh) (fun i => ?_)
  refine tp_extend ?_ (pin_inj g i) (pin_local g _ i)
  exact ((t i).tp s hh).mono (add_le_add_left
    (mul_le_mul_of_nonneg_right (far_mono (PortLayout.rad_piece (fun j => (g j).portLayout) i) h)
      (bits_nonneg _)) _)
end Gen.Thread
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end

end

/-!
# Semantics of small generators
-/

@[expose] public noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
open scoped ComplexConjugate
variable {X Y Z I A B : Type} {a b : ℝ}

namespace Gen

/-- Fits in the span of a tight resource. -/
def Shade (g : Gen X) (a d : ℝ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (M : Matrix Y g.portLayout.port ℂ) (h : Surj M),
    (Gen.mk g.portLayout M h).Thread a ∧ Fintype.card Y ≤ d ∧ ContainsRows M g.mat

lemma Thread.shade [Fintype X] {g : Gen X} (t : g.Thread a) : g.Shade a (Fintype.card X) :=
  ⟨X,inferInstance,g.mat,g.surj,t,le_rfl,ContainsRows.refl _⟩

lemma Thread.spun_sigma [Fintype I] [Nonempty I] {X : I → Type}
    [∀ i, Fintype (X i)] (g : ∀ i, Gen (X i)) (t : ∀ i, (g i).Thread a)
    (r : ℝ) (hr : ∀ i, (g i).portLayout.rad ≤ r) :
    (Gen.sigma g).Thread (a + 4*r * Real.log (Fintype.card I)) := by
  have k : (Gen.sigma g).portLayout.rad ≤ r := PortLayout.rad_sigma_le _ hr
  have n := (Gen.sigma g).portLayout.rad_nonneg.trans k
  refine Thread.sigma_of_width g t (by positivity) (fun s h hh =>
    ((Gen.sigma g).portLayout.sceneWidth s h _).mono ?_)
  rw [abs_of_pos hh]
  exact add_le_add (le_far ..) (by linarith)

lemma Small.shade {g : Gen X} {d : ℝ} (h : g.Small a d) : g.Shade a d := by
  induction h with
  | mono _ e f ih =>
    obtain ⟨Y,_,M,hm,t,c,q⟩ := ih
    exact ⟨Y,inferInstance,M,hm,t.mono e,c.trans f,q⟩
  | wire y X =>
    rw [wire_pulse]; exact (thread_pulse _).shade
  | pulse => exact (thread_pulse _).shade
  | @void X _ g =>
    let : Fintype X := Fintype.ofIsEmpty
    simpa using (thread_empty g).shade
  | push _ A _ ih =>
    obtain ⟨Y,_,M,hm,t,c,q⟩ := ih
    exact ⟨Y,inferInstance,M,hm,t,c,q.mul A⟩
  | rows _ f _ ih =>
    obtain ⟨Y,_,M,hm,t,c,q⟩ := ih
    exact ⟨Y,inferInstance,M,hm,t,c,q.rows f⟩
  | prod h k i j =>
    obtain ⟨X,_,M,hm,t,c,q⟩ := i
    obtain ⟨Y,_,N,hn,u,d,p⟩ := j
    refine ⟨X × Y,inferInstance,M ⊗ₖ N,hm.kron hn,t.prod u,?_,q.kron p t.fresh u.fresh⟩
    rw [Fintype.card_prod,Nat.cast_mul]
    exact mul_le_mul c d (by positivity) h.size_nonneg
  | @sigma I _ _ X g _ _ _ r hr ih =>
    choose Y f M hm t c q using ih
    let k := fun i => Gen.mk (g i).portLayout (M i) (hm i)
    refine ⟨Sigma Y,inferInstance,(Gen.sigma k).mat,(Gen.sigma k).surj,
      Thread.spun_sigma k t r hr,?_,
      ContainsRows.stack M hm (fun i => (g i).mat) (fun i => (g i).surj) q⟩
    rw [Fintype.card_sigma,Nat.cast_sum]
    exact Finset.sum_le_sum fun i _ => c i

open Spectrum

/-- Selected orthonormal rows on a tight resource. -/
lemma Shade.expand [Fintype X] {g : Gen X} {d : ℝ}
    (h : g.Shade a d) (k : OrthonormalRows g.mat) :
    ∃ (Z : Type) (_ : Fintype Z) (l : Gen (X ⊕ Z)),
      l.Thread a ∧ Fintype.card (X ⊕ Z) ≤ d ∧ front l = g := by
  obtain ⟨Y,_,M,hm,t,c,q⟩ := h
  obtain ⟨Z,_,U,hu,e,_,r⟩ := q.align t.fresh k
  exact ⟨Z,inferInstance,_,t.push hu e, by rwa [e],
    (Gen.mk.injEq ..).mpr ⟨rfl,heq_of_eq r⟩⟩

lemma Shade.stave [Fintype X] [DecidableEq X] {g : Gen X} {d : ℝ}
    (h : g.Shade a d) (s : LogSVD g.mat) :
    (Gen.mk g.portLayout s.right (fresh_iff.mpr s.right_mul).surj).Shade a d := by
  obtain ⟨Y,_,M,hm,t,c,q⟩ := h
  exact ⟨Y,inferInstance,M,hm,t,c,q.stave s⟩

/-- Align the K row-span and expand X, getting a tight resource. -/
lemma Shade.lift {K : Type} [Fintype K] {g : Gen (K ⊕ X)} {d : ℝ}
    (h : g.Shade a d) :
    ∃ c : Lift g, c.big.Thread a ∧ Fintype.card (K ⊕ c.Z) ≤ d := by
  obtain ⟨Y,_,M,hm,t,c,q⟩ := h
  let s := LogSVD.choose _ (front g).surj
  have k : ContainsRows M (front g).mat := q.rows Sum.inl
  obtain ⟨Z,_,U,hu,e,u,r⟩ := (k.stave s).align t.fresh (fresh_iff.mpr s.right_mul)
  let f : Lift g := {
    Z := Z
    full := U*M
    surj := hu.surj.mul hm
    sub := fun v hv => q v (u v hv)
    rot := s.left * keys s.pitch
    bij := stave_bij s
    top := fun v => by
      change _ *ᵥ ((U*M).submatrix Sum.inl id *ᵥ v) = (front g).mat *ᵥ v
      rw [r,mulVec_mulVec,← s.eq_mul] }
  exact ⟨f,t.push hu e,(show (Fintype.card (K ⊕ Z):ℝ) ≤ d by rwa [e])⟩
