/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/JetBound/TwoStep.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Data.Finsupp.MonomialOrder.DegLex
public import Azurite.Theory.Schanuel.Schanuel.JetBound.Connection
public import Azurite.Theory.Schanuel.Groups.VecSpan
public import Azurite.Theory.Schanuel.Fields.Kaehler
public import Azurite.Theory.Schanuel.Shared.PolyAction.Span
import Mathlib.Algebra.Polynomial.Derivation
public import Azurite.Theory.Schanuel.Shared.PolyAction.Basic
import Azurite.Theory.Schanuel.MumfordTate.F.Spectral
import Azurite.Theory.Schanuel.Shared.Rank
public import Azurite.Theory.Schanuel.Schanuel.Specialization.Frame
public import Azurite.Theory.Schanuel.Schanuel.MovingFlags.Germ

set_option linter.all false -- as in the upstream build

attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

section

/-!
# Rank of the logarithmic jet space

When the transcendence degree is at most `r`, the order-`n` jet space has rank at most
`(n + 1)^r`. Projecting along linear functionals shows that derivatives over a field
extension still carry each jet space into the next.

Translate the center to zero and choose transverse axes in the image of `omega y z`. The
raising operators extend each pivot in the retained axes to a family of transverse
pivots. Counting this family bounds the number of retained pivots. See the section on
jets on the sheet group in the Schanuel manuscript.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.JetBound

open PolyAction Matrix Groups

variable {ι K : Type*} [Fintype ι] {d : ℕ}

section Width
variable [Field K] [CharZero K]

private lemma exists_partials {I : Type*} [Finite I] {x : I → K}
    (hx : IsTranscendenceBasis ℚ x) :
    ∃ f : I → Derivation ℚ K K, (∀ i j, Function.Commute (f i) (f j)) ∧
      Submodule.span K (Set.range f) = ⊤ := by
  classical
  let := Fintype.ofFinite I
  choose f hf using fun i => Fields.exists_derivation hx.1 (fun j => if i = j then (1 : K) else 0)
  refine ⟨f, fun i j a => ?_, ?_⟩
  · have he : ⁅f i, f j⁆ = 0 := by
      refine Fields.deriv_ext hx (fun k => ?_)
      change f i (f j (x k)) - f j (f i (x k)) = 0
      simp [hf, apply_ite]
    exact sub_eq_zero.mp (show ⁅f i, f j⁆ a = 0 from by rw [he]; rfl)
  · refine top_unique fun D _ => ?_
    have he : D = ∑ i, D (x i) • f i := by
      refine Fields.deriv_ext hx (fun j => ?_)
      symm
      rw [← FunLike.coeAddMonoidHom_apply, map_sum, Finset.sum_apply]
      simp [hf, FunLike.coeAddMonoidHom_apply]
    rw [he]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _)))

lemma jet_width {r : ℕ} (hr : Algebra.trdeg ℚ K ≤ (r : Cardinal)) (y z : ι → K) (n : ℕ) :
    Module.finrank K (jet d y z n) ≤ (n + 1)^r := by
  classical
  obtain ⟨I,hI⟩ := exists_isTranscendenceBasis ℚ K
  rw [← hI.cardinalMk_eq_trdeg] at hr
  have := Cardinal.mk_lt_aleph0_iff.mp (hr.trans_lt Cardinal.natCast_lt_aleph0)
  let := Fintype.ofFinite I
  rw [Cardinal.mk_fintype, Nat.cast_le] at hr
  obtain ⟨f,hf,hs⟩ := exists_partials hI
  obtain ⟨b,hb⟩ := jet_cover (d:=d) (n:=n) (y:=y) (z:=z) f hf hs
  refine (Submodule.finrank_mono hb).trans ((finrank_span_le_card _).trans ?_)
  rw [Set.toFinset_card]
  exact (Fintype.card_range_le _).trans ((Mon.card_le _ _).trans (Nat.pow_le_pow_right (by simp) hr))

end Width

section Extension
variable [Field K] {F : Type*} [Field F]

private lemma extractVec [Algebra K F] (l : F →ₗ[K] K) (v : ι → F) :
    (isBC_vecMap (algebraMap K F)).extract l v = l ∘ v := by
  induction v using (isBC_vecMap (n := ι) (algebraMap K F)).induction with
  | smul s x =>
    rw [IsBC.extract_smul_apply]
    ext i; simp [mul_comm s, ← Algebra.smul_def, mul_comm (l s)]
  | add _ _ a b => ext; simp [a,b]

variable [CharZero K] [CharZero F]

private lemma nabla_extract [Algebra K F] (l : F →ₗ[K] K) (D : Derivation ℚ F F)
    (y : ι → K) (v : Mon ι d → K) :
    l ∘ nabla D (vecMap (algebraMap K F) y) (vecMap (algebraMap K F) v) =
    nabla (l.compDer (D.compAlgebraMap K)) y v := by
  ext m
  simp only [nabla_apply, Function.comp_apply, vecMap_apply, map_sub, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = l (D (algebraMap K F (y i))) / _ * _
  rw [div_eq_mul_inv, mul_assoc, ← map_inv₀, ← map_natCast (algebraMap K F),
      ← map_mul, ← map_mul, mul_comm _ (algebraMap K F _),
      ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm _ (l _),
      div_eq_mul_inv, mul_assoc]

lemma nabla_mem_vecSpanJet (σ : K →+* F) (D : Derivation ℚ F F)
    {y z : ι → K} {v : Mon ι d → F} {n : ℕ} (hv : v ∈ vecSpan σ (jet d y z n)) :
    nabla D (vecMap σ y) v ∈ vecSpan σ (jet d y z (n+1)) := by
  let := σ.toAlgebra
  refine nabla_mem_of_mem_span (vecSpan_mono σ (jet_mono (Nat.le_succ n))) ?_ hv
  rintro _ ⟨v,hv,rfl⟩
  apply (isBC_vecMap (algebraMap K F)).mem_spanMap_iff.mpr
  intro l
  rw [extractVec]
  change _ ∘ nabla D (vecMap (algebraMap K F) y) (vecMap (algebraMap K F) v) ∈ _
  rw [nabla_extract]
  exact nabla_mem_jet hv

end Extension

section Motion

variable [CommRing K]

private lemma deriv_evalVec {R : Type*} [CommRing R] [Algebra R K]
    (D : Derivation R K K) (x : ι → K) :
    D ∘ evalVec d x = raiseL (D ∘ x) (evalVec d x) := by
  classical
  have product (f : ι → K) (s : Finset ι) :
      D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * D (f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s h ih =>
      rw [Finset.prod_insert h, Finset.sum_insert h, Finset.erase_insert h, D.leibniz,
        smul_eq_mul, smul_eq_mul, add_comm, ih, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.erase_insert_of_ne (by exact ne_of_mem_of_not_mem hj h |>.symm),
        Finset.prod_insert (fun hx => h (Finset.mem_of_mem_erase hx)), mul_assoc]
  ext m
  rw [raiseL_apply, Function.comp_apply, evalVec_eq, monoEval_prod, product]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [evalVec_eq, monoEval_prod, ← Finset.mul_prod_erase _ _ hi, D.leibniz_pow,
    show (lower m i).val i = m.val i - 1 by simp [lower_val], show
      ∏ j ∈ Finset.univ.erase i, x j ^ (lower m i).val j =
      ∏ j ∈ Finset.univ.erase i, x j ^ m.val j by
        exact Finset.prod_congr rfl fun j hj => by
          simp [lower_val,Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1],
    Function.comp_apply, smul_eq_mul, nsmul_eq_mul]
  ring

open Polynomial

private def line (x a : ι → K) := fun i => C (x i) + C (a i) * X

private def slopePoly (p : K[X]) : K := (evalRingHom 0) (derivative' p)

private lemma slope_line (x a : ι → K) :
    slopePoly ∘ evalVec d (line x a) = raiseL a (evalVec d x) := by
  change (evalRingHom 0) ∘ (⇑derivative' ∘ _) = _
  rw [deriv_evalVec]
  ext m
  simp only [Function.comp_apply, raiseL_apply, map_sum, map_mul, map_natCast,
    evalVec_eq, map_monoEval]
  simp [line, derivative'_apply]

private lemma slope_mulVec {J : Type*} (M : Matrix J ι K) (p : ι → K[X]) :
    slopePoly ∘ (M.map C *ᵥ p) = M *ᵥ (slopePoly ∘ p) := by
  ext
  simp only [mulVec, dotProduct, slopePoly, Function.comp_apply, Matrix.map_apply, map_sum,
    derivative'_apply, derivative_C_mul, map_mul]
  simp

private lemma raise_eval {J : Type*} [Fintype J] (M : Matrix J ι K) (b : J → K) (x a : ι → K) :
    affMat d M b *ᵥ raiseL a (evalVec d x) = raiseL (M *ᵥ a) (affMat d M b *ᵥ evalVec d x) := by
  rw [← slope_line, ← slope_mulVec, map_affMat, affMat_mulVec_evalVec, affMat_mulVec_evalVec,
    ← slope_line]
  congr 2
  ext i
  simp [line, mulVec, dotProduct, Finset.sum_mul, mul_assoc, mul_add, Finset.sum_add_distrib]
  abel

end Motion

variable [Field K] [CharZero K]

lemma raise_aff {J : Type*} [Fintype J] (M : Matrix J ι K) (b : J → K) (a : ι → K)
    (v : Mon ι d → K) :
    affMat d M b *ᵥ raiseL a v = raiseL (M *ᵥ a) (affMat d M b *ᵥ v) := by
  have := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hv : v ∈ Submodule.span K (Set.range (evalVec d)) := by rw [span_evalVec]; trivial
  induction hv using Submodule.span_induction with
  | mem _ hv => obtain ⟨_,rfl⟩ := hv; exact raise_eval ..
  | zero => simp
  | add _ _ _ _ hv hw => simp [mulVec_add, hv, hw]
  | smul _ _ _ hv => simp [mulVec_smul, hv]

lemma nabla_translate [DecidableEq ι] (D : Derivation ℚ K K)
    (y z : ι → K) (v : Mon ι d → K) :
    nabla D y (affMat d 1 z *ᵥ v) =
      affMat d 1 z *ᵥ (D ∘ v + raiseL (D ∘ z - dlog y D) v) := by
  have := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hv : v ∈ Submodule.span K (Set.range (evalVec d)) := by rw [span_evalVec]; trivial
  induction hv using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨x,rfl⟩ := hv
    rw [deriv_evalVec, mulVec_add, raise_aff, raise_aff, affMat_mulVec_evalVec,
      nabla, deriv_evalVec, one_mulVec, one_mulVec, one_mulVec,
      show D ∘ (x+z) = D ∘ x + D ∘ z from funext fun _ => map_add D _ _]
    simp; abel
  | zero =>
    have e : D ∘ (0 : Mon ι d → K) = 0 := by ext; simp
    simp [e,nabla_zero]
  | add v w _ _ hv hw =>
    rw [mulVec_add, nabla_add, hv, hw,
      show D ∘ (v+w) = D ∘ v + D ∘ w from funext fun _ => map_add D _ _,
      map_add, ← mulVec_add, add_add_add_comm]
  | smul c v _ hv =>
    have dc : D ∘ (c • v) = D c • v + c • (D ∘ v) := by ext; simp [D.leibniz]; ring
    rw [mulVec_smul, nabla_smul, hv, dc, map_smul, add_assoc, ← smul_add]
    simp [mulVec_add,mulVec_smul]

/-! ## Highest weight coordinate

We'll count pivots in graded lex order after a linear change of variables.
-/

section Pivot

variable {J : Type*}

def low (ι : Type*) (K : Type*) [Field K] (d l : ℕ) :
    Submodule K (Mon ι d → K) where
  carrier := {v | ∀ a, l < a.val.degree → v a = 0}
  add_mem' hx hy a ha := by rw [Pi.add_apply, hx a ha, hy a ha, add_zero]
  smul_mem' _ _ hx a ha := by rw [Pi.smul_apply,hx a ha,smul_zero]
  zero_mem' := fun _ _ => rfl

omit [CharZero K] in
lemma aff_mem_low {l} (M : Matrix J ι K) {v} (hv : v ∈ low ι K d l) :
    affMat d M 0 *ᵥ v ∈ low J K d l := by
  intro a ha
  refine Finset.sum_eq_zero fun b _ => ?_
  change affMat d M 0 a b * v b = 0
  by_cases h : affMat d M 0 a b = 0
  · rw [h, zero_mul]
  rw [hv b (by rwa [degree_eq_of_affMat h]), mul_zero]

variable [LinearOrder J]

def leads (a : Mon J d) (v : Mon J d → K) : Prop :=
  v a ≠ 0 ∧ ∀ b, toDegLex a.val < toDegLex b.val → v b = 0

def pivots (S : Submodule K (Mon J d → K)) : Set (Mon J d) :=
  {a | ∃ v ∈ S, leads a v}

omit [CharZero K] in
lemma card_pivots [Finite J] (S : Submodule K (Mon J d → K)) :
    Nat.card (pivots S) = Module.finrank K S := by
  classical
  rw [Nat.card_eq_fintype_card]
  apply le_antisymm
  · have ex (a : pivots S) : ∃ v : S, leads a.val v.val :=
      let ⟨v,hv,l⟩ := a.prop; ⟨⟨v,hv⟩,l⟩
    choose v hv using ex
    refine LinearIndependent.fintype_card_le_finrank (b:=v) ?_
    rw [Fintype.linearIndependent_iff]
    intro f h a
    by_contra ha
    obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image (Finset.univ.filter (fun i => f i ≠ 0))
      (fun i => toDegLex i.val.val) ⟨a, by simp [ha]⟩
    let pr := (LinearMap.proj b.val).comp S.subtype
    replace h := congrArg pr h
    rw [map_zero,map_sum,Finset.sum_eq_single b,map_smul,smul_eq_mul] at h
    · exact mul_ne_zero (Finset.mem_filter.mp hb).2 (hv b).1 h
    · intro c hc hcb
      by_cases f0 : f c = 0
      · rw [f0,zero_smul,map_zero]
      have lt := (hmax c (Finset.mem_filter.mpr ⟨hc,f0⟩)).lt_of_ne (fun e =>
        hcb (Subtype.ext (Mon.ext (toDegLex_injective e))))
      rw [map_smul, show pr (v c) = 0 from (hv c).2 _ lt, smul_zero]
    · simp
  · let f : S →ₗ[K] (pivots S → K) :=
      LinearMap.pi fun a => (LinearMap.proj a.val).comp S.subtype
    suffices Function.Injective f by simpa using LinearMap.finrank_le_finrank_of_injective this
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro v hv
    ext a
    by_contra ha
    obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image (Finset.univ.filter (fun i => v.val i ≠ 0))
      (fun i => toDegLex i.val) ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
    have nz := (Finset.mem_filter.mp hb).2
    have hb : b ∈ pivots S := by
      refine ⟨_,v.prop,nz,fun c hc => by_contra fun ne => hc.not_ge (hmax c ?_)⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩
    exact nz (congrFun hv ⟨b,hb⟩)

variable {a b : Mon J d} {v u : Mon J d → K}

omit [CharZero K] in
lemma leads.mem_low (hv : leads a v) : v ∈ low J K d a.val.degree :=
  fun _ hc => hv.2 _ (Finsupp.DegLex.lt_iff.mpr (.inl hc))

lemma leads.raise [Fintype J] (hv : leads a v)
    (hu : u ∈ low J K d a.val.degree)
    (j : J) (hb : b.val = a.val + Finsupp.single j 1) :
    leads b (u + raiseL (Pi.single j 1) v) := by
  have aux (c) : (u + raiseL (Pi.single j 1) v) c =
      u c + c.val j * v (lower c j) := by
    rw [Pi.add_apply, raiseL_apply, Finset.sum_eq_single j, Pi.single_eq_same, one_mul]
    · intro i _ ne
      rw [Pi.single_eq_of_ne ne, zero_mul]
    · simp
  have lt : a.val.degree < b.val.degree := by simp [hb]
  constructor
  · rw [aux, hu b lt, zero_add, show lower b j = a by
      exact Mon.ext (by simp [lower_val,hb])]
    refine mul_ne_zero (Nat.cast_ne_zero.mpr ?_) hv.1
    simp [hb]
  · intro c hc
    have le : b.val.degree ≤ c.val.degree := by
      rcases Finsupp.DegLex.lt_iff.mp hc with h | ⟨h,_⟩
      · exact h.le
      exact le_of_eq h
    rw [aux, hu c (lt.trans_le le), zero_add]
    by_cases hz : c.val j = 0
    · rw [hz,Nat.cast_zero,zero_mul]
    rw [hv.2 (lower c j) ?_,mul_zero]
    have le : Finsupp.single j 1 ≤ c.val := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hz)
    by_contra! h
    apply hc.not_ge
    rw [hb,toDegLex_add, ← tsub_add_cancel_of_le le, toDegLex_add]
    gcongr
    exact h

end Pivot

/-- At a chosen (prospective) logarithm `z`, discrepancy of `D`
from the rule of logarithmic differentiation. -/
def omega (y z : ι → K) : Derivation ℚ K K →ₗ[K] (ι → K) where
  toFun D := D ∘ z - dlog y D
  map_add' _ _ := by ext; simp; abel
  map_smul' _ _ := by ext; simp [mul_sub]

def sectionJet {J : Type*} [Fintype J] (S : Submodule K (Mon ι d → K))
    (z : ι → K) (B : Matrix ι J K) : Submodule K (Mon J d → K) :=
  S.comap (affMat d B z).mulVecLin

/-- Advancing a pivot of the jet subspace expressed in an arbitrary basis.
To leading order the derivative just multiplies an appropriate polynomial
by a variable. Derivatives of the (possibly moving!) basis affect only
lower terms, due to homogeneity. -/
lemma advance {J : Type*} [Fintype J] [LinearOrder J]
    {S T : Submodule K (Mon ι d → K)} {B : Matrix ι J K}
    (C : Matrix J ι K) [DecidableEq ι] (inv : B * C = 1)
    {y z : ι → K} {a b : Mon J d}
    (hs : ∀ D v, v ∈ S → nabla D y v ∈ T)
    (ha : a ∈ pivots (sectionJet S z B)) (j : J)
    (dir : B *ᵥ Pi.single j 1 ∈ LinearMap.range (omega y z))
    (hb : b.val = a.val + Finsupp.single j 1) :
    b ∈ pivots (sectionJet T z B) := by
  obtain ⟨v,hv,l⟩ := ha
  obtain ⟨D,e⟩ := dir
  change D ∘ z - dlog y D = _ at e
  let dv := D ∘ (affMat d B 0 *ᵥ v)
  have lowDV : dv ∈ low ι K d a.val.degree := by
    intro m hm
    unfold dv; rw [Function.comp_apply,aff_mem_low B l.mem_low m hm,map_zero]
  refine ⟨_, ?_, l.raise (aff_mem_low C lowDV) j hb⟩
  change affMat d B z *ᵥ _ ∈ T
  change affMat d B z *ᵥ _ ∈ S at hv
  rw [show affMat d B z = affMat d 1 z * affMat d B 0 by simp [affMat_mul],
    ← mulVec_mulVec] at hv ⊢
  specialize hs D _ hv
  rw [nabla_translate, e, ← raise_aff] at hs
  rwa [mulVec_add (affMat _ B _), mulVec_mulVec, ← affMat_mul_linear, inv,
    affMat_one, one_mulVec]

section ShiftCount
variable {J R : Type*} [Fintype J] [Fintype R]

omit [CharZero K] in
lemma shiftCount [LinearOrder (J ⊕ R)]
    {l m : ℕ} (hl : 2*l ≤ d) (S : ℕ → Submodule K (Mon (J ⊕ R) d → K))
    (mono : Monotone S)
    (step : ∀ n a b j, a ∈ pivots (S n) →
      b.val = a.val + Finsupp.single (.inr j) 1 → b ∈ pivots (S (n+1)))
    (V : Submodule K (Mon (J ⊕ R) d → K))
    (sub : V ≤ S m)
    (status : ∀ a ∈ pivots V, a.val.degree ≤ l ∧ ∀ j, a.val (.inr j) = 0) :
    Module.finrank K V * Fintype.card (Mon R l) ≤ Module.finrank K (S (m+l)) := by
  rw [← card_pivots, ← Nat.card_eq_fintype_card, ← Nat.card_prod, ← card_pivots]
  have lift (a : pivots V) (u : R →₀ ℕ) (hu : u.degree ≤ l) :
      ∃ b ∈ pivots (S (m+u.degree)), b.val = a.val.val + u.mapDomain Sum.inr := by
    induction u using Finsupp.induction_single_one with
    | zero =>
      simp only [map_zero, add_zero]
      obtain ⟨v,hv,h⟩ := a.prop
      exact ⟨_, ⟨_,sub hv,h⟩, by simp⟩
    | step u j ih =>
      let e := a.val.val + (u + Finsupp.single j 1).mapDomain Sum.inr
      have ele : e.degree ≤ d := by
        have := (status _ a.prop).1
        rw [show e.degree = a.val.val.degree + (u + Finsupp.single j 1).degree by
          simp [e,Finsupp.degree_mapDomain]]
        omega
      rw [map_add,Finsupp.degree_single] at hu ⊢
      obtain ⟨b,hb,he⟩ := ih (by omega)
      exact ⟨⟨e,ele⟩, step _ _ _ j hb
        (by rw [he,add_assoc]; simp [e,Finsupp.mapDomain_add]),rfl⟩
  choose f hf eqn using (fun (a : pivots V) (u : Mon R l) => lift a u.val u.le)
  have h (a) (u : Mon R l) : f a u ∈ pivots (S (m+l)) :=
    let ⟨v,hv,h⟩ := hf a u; ⟨v,mono (Nat.add_le_add_left u.le m) hv,h⟩
  refine Nat.card_le_card_of_injective (fun x => ⟨_,h x.1 x.2⟩) ?_
  rintro ⟨a,u⟩ ⟨b,v⟩ he
  have e := congrArg Mon.val (show f a u = f b v from congrArg Subtype.val he)
  rw [eqn,eqn] at e
  have uv : u = v := by
    ext j
    simpa [(status _ a.prop).2,(status _ b.prop).2,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective] using congrArg (fun g => g (Sum.inr j)) e
  subst v
  exact Prod.ext (Subtype.ext (Mon.ext (add_right_cancel e))) rfl

omit [CharZero K] in
lemma aff_inj {M : Matrix ι J K} [DecidableEq J]
    (b : ι → K) (N : Matrix J ι K) (h : N * M = 1) :
    Function.Injective (affMat d M b).mulVecLin := by
  intro x y hxy
  simpa [mulVec_mulVec,affMat_mul,h] using congrArg ((affMat d N (-(N *ᵥ b))).mulVecLin) hxy

omit [CharZero K] in
lemma aff_tail (M : Matrix ι J K) (v : Mon J d → K) (i : ι)
    (h : ∀ j, M i j = 0) (a : Mon ι d)
    (nz : (affMat d M 0 *ᵥ v) a ≠ 0) :
    a.val i = 0 := by
  by_contra ne
  refine nz (Finset.sum_eq_zero fun b _ => ?_)
  have van : affMat d M 0 a b = 0 := by
    rw [affMat_apply,monoEval_prod, Finset.prod_eq_zero (Finset.mem_univ i)]
    · rfl
    simp [affine,h,ne]
  exact mul_eq_zero_of_left van _

lemma count [LinearOrder (J ⊕ R)] [DecidableEq ι]
    (S : ℕ → Submodule K (Mon ι d → K)) (mono : Monotone S)
    (y z : ι → K) (step : ∀ n D v, v ∈ S n → nabla D y v ∈ S (n+1))
    (A : Matrix ι J K) (A' : Matrix ι R K)
    (C : Matrix (J ⊕ R) ι K)
    (inv : A.fromCols A' * C = 1) (inv' : C * A.fromCols A' = 1)
    (dir : ∀ j, A.fromCols A' *ᵥ Pi.single (.inr j) 1 ∈ LinearMap.range (omega y z))
    {l : ℕ} (hl : 2*l ≤ d) (m : ℕ) :
    Module.finrank K ↥(low J K d l ⊓ sectionJet (S m) z A) * Fintype.card (Mon R l) ≤
      Module.finrank K (S (m+l)) := by
  let : DecidableEq J := Classical.typeDecidableEq _
  let B := A.fromCols A'
  let E : Matrix (J ⊕ R) J K := Matrix.fromRows 1 0
  have inj := aff_inj (d:=d) (M:=E) 0 (Matrix.fromCols 1 0)
    (by simp [E, Matrix.fromCols_mul_fromRows])
  have be : B * E = A := by simp [B,E,Matrix.fromCols_mul_fromRows]
  let T n := sectionJet (S n) z B
  have wt : Module.finrank K (T (m+l)) ≤ Module.finrank K (S (m+l)) :=
    (Submodule.equivMapOfInjective _ (aff_inj z C inv') _).finrank_eq.le.trans
      (Submodule.finrank_mono (Submodule.map_comap_le _ _))
  rw [(Submodule.equivMapOfInjective _ inj _).finrank_eq]
  refine le_trans (shiftCount hl T (fun _ _ h => Submodule.comap_mono (mono h))
    (fun n a b j ha hb => advance C inv (step n) ha (.inr j) (dir j) hb)
    _ ?_ ?_) wt
  · rintro _ ⟨v,⟨_,hv⟩,rfl⟩
    change affMat d B z *ᵥ (affMat d E 0 *ᵥ v) ∈ S m
    rw [mulVec_mulVec,affMat_mul,be,mulVec_zero,zero_add]
    exact hv
  · rintro a ⟨_,⟨v,⟨hv,_⟩,rfl⟩,h⟩
    constructor
    · exact not_lt.mp (fun hlt => h.1 (aff_mem_low E hv a hlt))
    · exact fun j => aff_tail E v _ (by simp [E]) _ h.1

end ShiftCount
end OAI.NumberTheory.Transcendence.Schanuel.JetBound
end

end

section

/-!
# Codimension of a moment jet section

For a tuple of length `n` and multiplicity ratio `M`, choose the degree cutoff `d =
degree n M`. Under the transcendence degree and transversality hypotheses, the section
at order `M * d` misses at least a fraction `1 / mulGap n` of the ambient dimension.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.JetBound

open PolyAction Matrix Groups Module
open Fintype (card)

variable {ι J R K F : Type*} [Fintype ι] [Fintype J] [Fintype R] [Field K] [Field F]

private lemma extend [DecidableEq ι] [DecidableEq (J ⊕ R)]
    (cardR : card J + card R = card ι)
    {A : Matrix ι J F}
    (inj : Function.Injective A.mulVecLin)
    {V : Submodule F (ι → F)}
    (sup : A.mulVecLin.range ⊔ V = ⊤) :
    ∃ (B : Matrix ι R F) (C : Matrix (J ⊕ R) ι F),
      A.fromCols B * C = 1 ∧ C * A.fromCols B = 1 ∧
      ∀ j, A.fromCols B *ᵥ Pi.single (.inr j) 1 ∈ V := by
  obtain ⟨W, sub, hc⟩ := (codisjoint_iff.mpr sup).symm.exists_isCompl
  have dim := Submodule.finrank_add_eq_of_isCompl hc
  rw [LinearMap.finrank_range_of_inj inj, finrank_pi, finrank_pi] at dim
  obtain ⟨B, hB⟩ := MumfordTate.F.exists_range W (show finrank F W ≤ card R by omega)
  obtain ⟨C, hC⟩ := (A.fromCols B).mulVecLin.exists_rightInverse_of_surjective
    (by rw [range_fromCols,hB,hc.symm.sup_eq_top])
  have one : A.fromCols B * LinearMap.toMatrix' C = 1 := by
    apply Matrix.toLin'.injective
    rw [toLin'_mul,toLin'_toMatrix',toLin'_one]
    exact hC
  refine ⟨B, _, one, (Matrix.mul_eq_one_comm_of_equiv
    (Fintype.equivOfCardEq (by simpa))).mpr one, fun j => ?_⟩
  classical
  apply sub
  rw [mulVec_single_one, ← hB]
  exact ⟨_, mulVec_single_one B j⟩

private lemma cardLower {u n : ℕ} (h : card J ≤ n) :
    u ^ card J ≤ card (Mon J ((n+1)*u)) := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos (card J))
  rw [Mon.card,← Nat.descFactorial_eq_factorial_mul_choose]
  refine le_trans (Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)) ?_
  rw [← mul_pow]
  refine le_trans ?_ (Nat.pow_sub_le_descFactorial _ _)
  exact Nat.pow_le_pow_left ((Nat.mul_le_mul_right u
    (show card J ≤ n+1 by omega)).trans (by omega)) _

private lemma finrank_low {l d : ℕ} (h : l ≤ d) :
    card (Mon J l) ≤ finrank F (low J F d l) := by
  let r : low J F d l →ₗ[F] Mon J l → F :=
    LinearMap.pi fun a => (LinearMap.proj ⟨a.val,a.le.trans h⟩).comp (low J F d l).subtype
  suffices Function.Surjective r by simpa using LinearMap.finrank_le_finrank_of_surjective this
  intro v
  let w := fun a : Mon J d => if ha : a.val.degree ≤ l then v ⟨a.val,ha⟩ else 0
  refine ⟨⟨w,fun a ha => dite_eq_right (not_le_of_gt ha)⟩, ?_⟩
  ext a
  change w _ = _
  exact dite_eq_left a.le

def extent (n M : ℕ) : ℕ :=
  2 * ((2*M + 2) * (n + 1)) ^ (n-1)

lemma extent_pos (n M : ℕ) : 0 < extent n M := by unfold extent; positivity

def radius (n M : ℕ) : ℕ := (n+1)*extent n M

def degree (n M : ℕ) : ℕ := 2*radius n M

lemma degree_pos (n M : ℕ) : 0 < degree n M := by
  unfold degree radius; have := extent_pos n M; positivity

private lemma upper {n : ℕ} (hn : 0 < n) (M : ℕ) :
    2*(M*degree n M + radius n M + 1)^(n-1) ≤ (extent n M)^n := by
  let u := extent n M
  have hu : 1 ≤ radius n M := Nat.mul_pos (Nat.succ_pos _) (extent_pos n M)
  calc
    _ ≤ 2*((2*M + 2)*(n+1) * u)^(n-1) := by
      gcongr
      calc
        _ ≤ M*degree n M + radius n M + radius n M := by gcongr
        _ = _ := by dsimp only [degree,radius,u]; ring
    _ = u * u^(n-1) := by rw [mul_pow, ← mul_assoc]; rfl
    _ = _ := by rw [← pow_succ',Nat.sub_add_cancel hn]

def mulGap (n : ℕ) : ℕ :=
  2 * (2*n + 3) ^ n

private lemma conclude {n M : ℕ} (hn : card J ≤ n)
    (V : Submodule F (Mon J (degree n M) → F))
    (h : 2 * finrank F ↥(low J F (degree n M) (radius n M) ⊓ V) ≤ extent n M ^ card J) :
    card (Mon J (degree n M)) ≤
      mulGap n * (card (Mon J (degree n M)) - finrank F V) := by
  let L := low J F (degree n M) (radius n M)
  have tl : extent n M ^ card J ≤ finrank F L :=
    (cardLower hn).trans (finrank_low (show radius n M ≤ degree n M by unfold degree; omega))
  have count := Submodule.finrank_sup_add_finrank_inf_eq L V
  have full := (L ⊔ V).finrank_le
  rw [finrank_pi] at full
  have half : extent n M ^ card J ≤ 2*(card (Mon J (degree n M)) - finrank F V) := by
    change 2 * finrank F ↥(L ⊓ V) ≤ _ at h
    omega
  calc
    _ ≤ (degree n M + 1)^card J := Mon.card_le ..
    _ ≤ ((2*n + 3) * extent n M) ^ card J := by
      gcongr
      calc
        _ ≤ degree n M + extent n M := Nat.add_le_add_left (extent_pos n M) _
        _ = _ := by dsimp only [degree,radius]; ring
    _ ≤ _ := by
      rw [mul_pow,mulGap,mul_comm 2 (_^n),mul_assoc]
      gcongr

variable [CharZero K] [CharZero F]

/-- The preimage of the order-`m` logarithmic jet along the plane `z + Q * v` after
scalar extension from `K` to `F`. -/
def planeJet (i : K →+* F) (y z : ι → K) (Q : Matrix ι J F)
    (d m : ℕ) : Submodule F (Mon J d → F) :=
  sectionJet (vecSpan i (jet d y z m)) (vecMap i z) Q

/-- The jet gap. -/
theorem jet_gap (i : K →+* F) (y z : ι → K) (tr : Algebra.trdeg ℚ K < card ι)
    (Q : Matrix ι J F) (inj : Function.Injective Q.mulVecLin)
    (sup : Q.mulVecLin.range ⊔ LinearMap.range (omega (vecMap i y) (vecMap i z)) = ⊤)
    (M : ℕ) :
    let d := degree (card ι) M
    card (Mon J d) ≤ mulGap (card ι) * (card (Mon J d) - finrank F (planeJet i y z Q d (M*d))) := by
  intro d
  let n := card ι
  have hn : 0 < n := Nat.cast_pos.mp (bot_le.trans_lt tr)
  have hr : Algebra.trdeg ℚ K ≤ ((n-1 : ℕ) : Cardinal) := by
    rwa [← Cardinal.lt_natCast_add_one_iff, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
  have jc : card J ≤ n := by simpa using LinearMap.finrank_le_finrank_of_injective inj
  apply conclude jc
  classical
  let R := Fin (n-card J)

  have cardR : card J + card R = n := by simpa [R] using Nat.add_sub_of_le jc
  let : LinearOrder (J ⊕ R) := linearOrderOfSTO WellOrderingRel
  let : DecidableEq (J ⊕ R) := LinearOrder.toDecidableEq
  obtain ⟨B,C,inv₁,inv₂,dir⟩ := extend cardR inj sup
  have h := count (d:=d) (fun k => vecSpan i (jet d y z k))
    (fun _ _ le => vecSpan_mono i (jet_mono le))
    (vecMap i y) (vecMap i z) (fun _ D _ => nabla_mem_vecSpanJet i D)
    Q B C inv₁ inv₂ dir (l:=radius n M) le_rfl (M*d)
  rw [finrank_vecSpan] at h
  let V := low J F d (radius n M) ⊓ planeJet i y z Q d (M*d)
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (extent_pos n M) (card R))
  calc
    _ ≤ 2 * finrank F V * card (Mon R (radius n M)) :=
      Nat.mul_le_mul_left _ (cardLower (by omega))
    _ ≤ 2 * (M*d + radius n M + 1)^(n-1) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (h.trans (jet_width hr ..))
    _ ≤ extent n M ^ n := upper hn M
    _ = _ := by rw [← pow_add,cardR]

end OAI.NumberTheory.Transcendence.Schanuel.JetBound
end

end

/-!
# Two-step flags and jet preimages

The flag is constant, equal to a chosen subspace, below a degree threshold. From the
threshold onward it is the whole space. For preimages of jet spaces, the construction is
compatible with pullback and scalar extension.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.JetBound

open PolyAction Matrix Groups Module Specialization MovingFlags
open Fintype (card)

variable {I J K F : Type*} [Fintype I] [Fintype J] [Field K] [Field F]
  [DecidableEq I] [DecidableEq J]

/-- Frame for a single crease jumping up to ⊤ at depth m. -/
structure TwoStep (S : Submodule K (I → K)) (m : ℕ) (A : Frame I K) : Prop where
  levels : ∀ i, A.degree i = 0 ∨ A.degree i = m
  size : (Finset.univ.filter (fun i => A.degree i = 0)).card = finrank K S
  atZero : ∀ v, A.Mem 0 v ↔ v ∈ S

variable {m : ℕ} {A : Frame I K} {S : Submodule K (I → K)}

lemma exists_twoStep (S : Submodule K (I → K)) (hm : 0 < m) :
    ∃ A, TwoStep S m A := by
  obtain ⟨s,-,hs⟩ := Finset.exists_subset_card_eq
    (show finrank K S ≤ (Finset.univ : Finset I).card by simpa using S.finrank_le)
  let T := Submodule.span K (Pi.basisFun K I '' (s : Set I))
  have he : finrank K S = finrank K T := by
    rw [← hs]; unfold T; rw [Set.image_eq_range,finrank_span_eq_card]
    · simp
    exact (Pi.basisFun K I).linearIndependent.comp _ Subtype.val_injective
  obtain ⟨f⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq he
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  obtain ⟨M,hM⟩ := GeneralLinearGroup.toLin.surjective (LinearMap.GeneralLinearGroup.ofLinearEquiv g)
  refine ⟨⟨fun i => if i ∈ s then 0 else m, M⁻¹⟩,
    (by intro i; by_cases h : i ∈ s <;> simp [h]), ?_, ?_⟩
  · simp [hm.ne',hs]
  intro v
  have hgv : M.val *ᵥ v = g v := by
    change _ = (LinearMap.GeneralLinearGroup.ofLinearEquiv g).val v
    rw [← hM]; rfl
  change (∀ i, 0 < (if i ∈ s then 0 else m) → ((M⁻¹)⁻¹.val *ᵥ v) i = 0) ↔ _
  rw [inv_inv,hgv]
  have hc : v ∈ S ↔ g v ∈ T := by
    constructor
    · exact fun hv => show g (⟨v,hv⟩ : S).val ∈ T from (hg _).symm ▸ (f _).prop
    · intro hv
      obtain ⟨x,hx⟩ := f.surjective ⟨g v,hv⟩
      have e := hg x
      rw [hx] at e
      rw [g.injective e]
      exact x.prop
  rw [hc,Basis.mem_span_image]
  simp [Set.subset_def]
  exact forall_congr' fun i => by by_cases h : i ∈ s <;> simp [h,hm]

lemma TwoStep.le (h : TwoStep S m A) (i : I) : A.degree i ≤ m := by
  rcases h.levels i with e|e <;> simp [e]

lemma TwoStep.map (h : TwoStep S m A) (σ : K →+* F) :
    TwoStep (vecSpan σ S) m (A.map σ) := by
  refine ⟨h.levels, h.size.trans (finrank_vecSpan σ S).symm, ?_⟩
  let I' := {i // 0 < A.degree i}
  let C := A.coor.submatrix (fun i : I' => i.val) id
  have e : S = C.mulVecLin.ker := by
    ext v
    rw [← h.atZero]
    exact ⟨fun p => funext fun i => p i i.prop, fun p i b => congrFun p ⟨i,b⟩⟩
  rw [e,vecSpan_ker]
  intro v
  exact ⟨fun p => funext fun i => p i i.prop, fun p i b => congrFun p ⟨i,b⟩⟩

lemma TwoStep.arrow_into (h : TwoStep S m A) {B : Frame J K}
    {P : Matrix I J K} (good : ∀ l, l < m → ∀ v, B.Mem l v → P *ᵥ v ∈ S) :
    B.Arrow A P := by
  intro i j hlt
  dsimp only at hlt
  have hm := h.le i
  have b : B.Mem (B.degree j) (B.mat *ᵥ Pi.single j 1) := by
    intro k hk
    rw [mulVec_mulVec,B.coor_mul_mat,one_mulVec, Pi.single_eq_of_ne]
    exact ne_of_apply_ne _ hk.ne'
  have w := (h.atZero _).mpr (good _ (by omega) _ b) i (by omega)
  rw [mulVec_mulVec,mulVec_mulVec,mulVec_single_one] at w
  exact w

lemma TwoStep.mem (h : TwoStep S m A) {v l} (lt : l < m) (hv : A.Mem l v) :
    v ∈ S := by
  rw [← h.atZero]
  intro i hi
  apply hv
  rcases h.levels i with e|e <;> omega

private lemma crease_retract {V X : Type*} [AddCommGroup V] [AddCommGroup X]
    [Module K V] [Module K X] (S : Submodule K X) (f : V →ₗ[K] X)
    (inj : Function.Injective f) :
    ∃ r : X →ₗ[K] V, r ∘ₗ f = LinearMap.id ∧ ∀ x ∈ S, f (r x) ∈ S := by
  obtain ⟨W,disjoint,sup⟩ := IsModularLattice.exists_disjoint_and_sup_eq
    (show f.range ⊓ S ≤ S from inf_le_right)
  have sub : W ≤ S := le_sup_right.trans sup.le
  have ker : (W.mkQ ∘ₗ f).ker = ⊥ := by
    refine bot_unique fun v hv => ?_
    have hw : f v ∈ W := Submodule.Quotient.mk_eq_zero _ |>.mp hv
    have hzero := Submodule.disjoint_def.mp disjoint _ ⟨⟨_,rfl⟩, sub hw⟩ hw
    exact show v = 0 from inj (hzero.trans (map_zero f).symm)
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective _ ker
  refine ⟨g ∘ₗ W.mkQ,hg,fun x hx => ?_⟩
  rw [← sup] at hx
  obtain ⟨_,⟨⟨v,rfl⟩,h⟩,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
  rw [LinearMap.comp_apply,map_add, show W.mkQ w = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hw,
    add_zero, show g (W.mkQ (f v)) = v from LinearMap.congr_fun hg v]
  exact h

lemma TwoStep.inj (h : TwoStep S m A) {B : Frame J K} {P : Matrix I J K}
    (inj : Function.Injective P.mulVecLin)
    (src : TwoStep (S.comap P.mulVecLin) m B) :
    B.Inj A P := by
  obtain ⟨r,e,g⟩ := crease_retract S P.mulVecLin inj
  refine ⟨h.arrow_into (fun _ lt _ hv => src.mem lt hv),
    LinearMap.toMatrix' r, src.arrow_into (fun _ lt x hx => ?_), ?_⟩
  · rw [LinearMap.toMatrix'_mulVec]
    exact g x (h.mem lt hx)
  · apply Matrix.toLin'.injective
    rw [toLin'_mul,toLin'_toMatrix',toLin'_one]
    exact e

variable [CharZero K] {y z : I → K} {τ : K} {d : ℕ}

def jetPreimage (y z : I → K) (τ : K) (d m : ℕ) : Submodule K (Mon I d → K) :=
  sectionJet (jet d y z m) z (τ • 1)

lemma native_base (i : K →+* F) :
    vecSpan i (jetPreimage y z τ d m) = planeJet i y z ((i τ) • 1) d m := by
  rw [jetPreimage,sectionJet,vecSpan_comap,map_affMat,
    show (τ • (1 : Matrix I I K)).map i = i τ • 1 by
      ext; simp [Matrix.one_apply,apply_ite i]]
  rfl

omit [DecidableEq J] in
lemma native_pull (i : K →+* F) (Q : Matrix I J F) {c : F} (c0 : c ≠ 0) :
    (vecSpan i (jetPreimage y z τ d m)).comap (c • affMat d Q 0).mulVecLin =
      planeJet i y z ((i τ) • Q) d m := by
  rw [native_base]
  ext v
  simp only [planeJet,sectionJet,Submodule.mem_comap,mulVecLin_apply,
    smul_mulVec,mulVec_smul,mulVec_mulVec]
  rw [affMat_mul,mulVec_zero,zero_add,Matrix.smul_mul,Matrix.one_mul]
  exact Submodule.smul_mem_iff _ c0

/-- The width gap for a list of degrees. Used on the source, where
we need a fixed positive fraction of frame columns at the expensive step. -/
def TopDegreeBound (t m : ℕ) {D : Type*} [Fintype D] (s : D → ℕ) : Prop :=
  (∀ i, s i ≤ m) ∧ card D ≤ t * (Finset.univ.filter (fun i => s i = m)).card

lemma twoStep_gap [CharZero F] (i : K →+* F) (τ0 : τ ≠ 0)
    (tr : Algebra.trdeg ℚ K < card I)
    (Q : Matrix I J F)
    (N : Matrix J I F) (left : N * Q = 1)
    (sup : Q.mulVecLin.range ⊔ LinearMap.range (omega (vecMap i y) (vecMap i z)) = ⊤)
    (M : ℕ) (hM : 0 < M) (hd : d = degree (card I) M) (hm : m = M*d)
    {c : F} (c0 : c ≠ 0) :
    ∃ (U : Frame (Mon I d) K) (V : Frame (Mon J d) F),
      TwoStep (jetPreimage y z τ d m) m U ∧
      TopDegreeBound (mulGap (card I)) m V.degree ∧
      V.Inj (U.map i) (c • affMat d Q 0) := by
  have mp : 0 < m := by rw [hm,hd]; exact Nat.mul_pos hM (degree_pos ..)
  obtain ⟨U,hU⟩ := exists_twoStep (jetPreimage y z τ d m) mp
  obtain ⟨V,hV⟩ := exists_twoStep (planeJet i y z (i τ • Q) d m) mp
  refine ⟨U,V,hU,⟨hV.le,?_⟩,(hU.map i).inj ?_ (by rwa [native_pull i Q c0])⟩
  · have width : (Finset.univ.filter (fun j => V.degree j = m)).card =
        card (Mon J d) - finrank F (planeJet i y z (i τ • Q) d m) := by
      rw [← hV.size, ← Finset.card_compl]
      congr 1
      ext j; rcases hV.levels j with e|e <;> simp [e,mp.ne,mp.ne']
    rw [width]
    have t0 := i.injective.ne τ0
    rw [map_zero] at t0
    subst d m
    apply jet_gap i y z tr
    · intro v w e
      rw [mulVecLin_apply,mulVecLin_apply,smul_mulVec,smul_mulVec] at e
      simpa [mulVec_mulVec,left] using congrArg (N.mulVec) (smul_right_injective _ t0 e)
    · rw [show (i τ • Q).mulVecLin = i τ • Q.mulVecLin from map_smul toLin' _ _,
        LinearMap.range_smul _ _ t0]
      exact sup
  · intro v w e
    rw [mulVecLin_apply,mulVecLin_apply,smul_mulVec,smul_mulVec] at e
    exact aff_inj _ N left (smul_right_injective _ c0 e)

variable {D : Type*} {u : Ultrafilter D} {k : LogScale u}

/-- The frame U over K supervises the pointwise active flag X over ℂ:
identity respects flags from X to U at the fixed embedding.
At the predicting embedding it still respects them up to tiny errors. -/
lemma override (h : K →+* ℂ) (X : Frame (Mon I d) ℂ)
    (good : ∀ v, X.Mem m v → v ∈ planeJet h y z ((h τ) • 1) d m)
    (U : Frame (Mon I d) K) (hU : TwoStep (jetPreimage y z τ d m) m U)
    (f : K →+* UltraGerm u ℂ)
    (close : ∀ a, k.Tiny (f a - constGerm u (h a)))
    (i j) (inv : X.degree j < U.degree i) :
    k.Tiny (Frame.Twist (X.map (constGerm u)) (U.map f) 1 i j) := by
  have ok : X.Arrow (U.map h) 1 := by
    apply (hU.map h).arrow_into
    rw [native_base]
    intro l lt v hv
    rw [one_mulVec]
    exact good v (fun a ha => hv a (lt.trans ha))
  have van : Frame.Twist X (U.map h) 1 i j = 0 := ok (by
    change -((U.degree i : ℕ) : ℤ) - -(X.degree j : ℤ) < 0
    omega)
  have small : k.All .tiny ((U.map f).coor - (U.map h).coor.map (constGerm u)) :=
    fun p q => close _
  have bound := small.tiny_mul (LogScale.All.constGerm X.mat).toMild i j
  rw [Frame.Twist,Matrix.mul_one] at van ⊢
  rw [Matrix.sub_mul, ← Matrix.map_mul, Matrix.sub_apply, Matrix.map_apply,
    van,map_zero,sub_zero] at bound
  exact bound

end OAI.NumberTheory.Transcendence.Schanuel.JetBound
