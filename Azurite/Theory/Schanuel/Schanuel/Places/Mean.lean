/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Places/Mean.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Places.ProductFormula
public import Azurite.Theory.Schanuel.Schanuel.PolynomialGap.Sheets
import Azurite.Theory.Schanuel.Fields.Automorphism
import Azurite.Theory.Schanuel.Shared.MvPolynomial.RootGrid
import Mathlib.Analysis.Complex.Polynomial.Basic
public import Azurite.Theory.Schanuel.Schanuel.Places.Height
import Azurite.Theory.Schanuel.Arith.AlgHeight.Roots
import Azurite.Theory.Schanuel.Schanuel.PolynomialGap.Root
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Azurite.Theory.Schanuel.Shared.MvPolynomial.Norm
import Azurite.Theory.Schanuel.Schanuel.Places.Valuations
import Azurite.Theory.Schanuel.Schanuel.Places.Extension
import Mathlib.RingTheory.Norm.Transitivity

set_option linter.all false -- as in the upstream build

section

/-!
# Evaluation on a transcendence basis

Extend a weighted polynomial estimate to a full transcendence basis. Finite Fourier projection
first bounds a coefficient by an evaluation, then gives a bound at an algebraically independent
tuple.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel.Places

open PolynomialGap Metric IntermediateField MvPolynomial

@[expose] public section
variable {ι : Type}

structure Window (a : ι → ℂ) (B : Set (ι → ℂ)) (C p : ℝ) where
  cost : 0 ≤ C
  frac : p ∈ Set.Icc 0 1
  I : Type
  b : I → ℂ
  tb : IsTranscendenceBasis ℚ b
  sub : Set.range a ⊆ Set.range b
  test (P : MvPolynomial I ℤ) (hp : P ≠ 0) :
    ∃ σ τ : Arch, (∀ i, ‖σ (b i)‖ ≤ Real.exp C) ∧ (∀ i, ‖τ (b i)‖ ≤ Real.exp C) ∧
      (σ ∘ a) ∈ B ∧
      0 ≤ p * (Place.arch σ).log (aeval b P) + (1-p) * (Place.arch τ).log (aeval b P)
end

namespace Window

variable {ι κ : Type}

-- Enlarge from coefficients to points recovering chosen independent variables.
lemma thicken (P : MvPolynomial ι ℂ) (d : ι →₀ ℕ) (b : ι → ℂ) :
    ∃ x : ι → ℂ, (∀ i, ‖x i‖ ≤ 2) ∧ ‖coeff d P‖ ≤ ‖eval x P‖ ∧
      ∀ i, b i ∈ (ℚ⟮x i⟯).acl := by
  obtain ⟨z,hz,hle⟩ := P.exists_root_norm_ge_coeff d LinearMap.id
  choose n hn using fun i => exists_nat_gt ‖b i‖
  let r i := b i / (n i : ℂ)
  let u i := Polynomial.C (z i) + Polynomial.X * Polynomial.C (r i)
  let q : Polynomial ℂ := aeval u P
  have e t : q.eval t = eval (fun i => z i + t * r i) P := by
    change ((Polynomial.aeval t).comp (aeval u)) P = _
    simp [comp_aeval, u, aeval_eq_eval, mul_comm _ t]
  obtain ⟨t, ht, hh⟩ := q.exists_root_norm_ge_coeff 0 LinearMap.id
  let x i := z i + t * r i
  have pn i : (0:ℝ) < n i := lt_of_le_of_lt (norm_nonneg _) (hn i)
  refine ⟨x, fun i => ?_, hle.trans ?_, fun i => ?_⟩
  · have hr : ‖r i‖ ≤ 1 := by
      simpa [r] using (div_le_one (pn i)).mpr (hn i).le
    exact (norm_add_le ..).trans <| by
      rw [(hz i).norm_eq_one, norm_mul, ht.norm_eq_one, one_mul, ← one_add_one_eq_two]
      exact add_le_add le_rfl hr
  · simpa [Polynomial.coeff_zero_eq_eval_zero, e] using hh
  · let K := (ℚ⟮x i⟯).acl
    have m {w : ℂ} (h : IsOfFinOrder w) : w ∈ K := mem_acl.mpr
      (IsAlgebraic.of_pow h.orderOf_pos (by rw [pow_orderOf_eq_one]; exact isAlgebraic_one))
    have hx : x i ∈ K := le_acl (ℚ⟮x i⟯) (mem_adjoin_simple_self ℚ _)
    have ht0 : t ≠ 0 := norm_pos_iff.mp (by rw [ht.norm_eq_one]; norm_num)
    have en : (n i : ℂ) ≠ 0 := by exact_mod_cast (pn i).ne'
    have eb : (x i - z i) / t * (n i : ℂ) = b i := by
      simp [x, r, ht0, en]
    rw [← eb]
    exact K.mul_mem (K.div_mem (K.sub_mem hx (m (hz i))) (m ht)) (K.natCast_mem _)

lemma point_conjugacy {b : ι → ℂ} (h : IsTranscendenceBasis ℚ b)
    (σ : Arch) (x : ι → ℂ) (hx : ∀ i, σ (b i) ∈ (ℚ⟮x i⟯).acl) :
    ∃ τ : Arch, ∀ i, τ (b i) = x i := by
  have hσ : IsTranscendenceBasis ℚ (σ ∘ b) := by
    apply IsTranscendenceBasis.of_comp σ.symm.toAlgHom σ.symm.injective
    simpa [Function.comp_def]
  refine Fields.exists_equiv_tb h (tb_iff.mpr ⟨hσ.1.replace_singletons (fun i =>
    mem_acl.mp (hx i)), top_unique ?_⟩)
  rw [← (tb_iff.mp hσ).2, acl_le_acl, adjoin_le_iff]
  rintro _ ⟨i,rfl⟩
  exact acl_mono (adjoin.mono ℚ _ (Set.range x)
    (Set.singleton_subset_iff.mpr (Set.mem_range_self i))) (hx i)

lemma sum_eval {b : κ → ℂ} {a : ι → ℂ} (P : MvPolynomial (κ ⊕ ι) ℤ)
    (x : κ → ℂ) (s : ι → ℂ) (τ : Arch)
    (hτ : ∀ i, τ (Sum.elim b a i) = Sum.elim x s i) :
    eval x (MvPolynomial.map (aeval s).toRingHom (sumRingEquiv ℤ κ ι P)) =
      τ (aeval (Sum.elim b a) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q ih jh => rw [map_add, map_add, map_add, ih, jh, map_add, map_add]
  | mul_X p i ih =>
    rw [map_mul, map_mul, map_mul, ih, map_mul, map_mul]
    rw [aeval_X, hτ]
    cases i <;> simp

lemma extend_test [Finite ι] {a : ι → ℂ} (ha : AlgebraicIndependent ℚ a)
    {b : κ → ℂ} (hb : IsTranscendenceBasis ℚ (Sum.elim b a))
    (P : MvPolynomial (κ ⊕ ι) ℤ) (hp : P ≠ 0) {R : ℝ} (hR : 2 ≤ R) :
    ∃ Q : MvPolynomial ι ℤ, Q ≠ 0 ∧
      ∀ s : ι → ℂ, AlgebraicIndependent ℚ s → (∀ i, ‖s i‖ ≤ R) →
        ∃ τ : Arch, τ ∘ a = s ∧ (∀ i, ‖τ (Sum.elim b a i)‖ ≤ R) ∧
          Real.log ‖aeval s Q‖ ≤ (Place.arch τ).log (aeval (Sum.elim b a) P) := by
  let P' := sumRingEquiv ℤ κ ι P
  have hP' : P' ≠ 0 := by simpa [P']
  obtain ⟨d,hd⟩ := (support_nonempty.mpr hP')
  have hn := mem_support_iff.mp hd
  refine ⟨_,hn,fun s hs hR' => ?_⟩
  obtain ⟨σ,hσ⟩ := Fields.exists_auto_ai ha hs
  obtain ⟨x,hx,hle,hb'⟩ := thicken (MvPolynomial.map (aeval s).toRingHom P') d (σ ∘ b)
  obtain ⟨τ,hτ⟩ := point_conjugacy hb σ (Sum.elim x s) (fun
    | .inl i => hb' i
    | .inr i => by
      simpa [hσ] using le_acl _ (mem_adjoin_simple_self ℚ (s i)))
  refine ⟨τ, funext fun i => hτ (.inr i), fun i => ?_, ?_⟩
  · rw [hτ]
    cases i with
    | inl i => exact (hx i).trans hR
    | inr i => exact hR' i
  have hs' : AlgebraicIndependent ℤ s := hs.restrictScalars (Int.cast_injective (α := ℚ))
  refine Real.log_le_log (norm_pos_iff.mpr ((map_ne_zero_iff _ hs').mpr hn)) ?_
  exact ((congrArg norm (coeff_map (aeval s).toRingHom P' d)).symm.le.trans hle).trans
    (congrArg norm (sum_eval P x s τ hτ)).le

public theorem of_family {t : Type} [Fintype t] {x : t → ℂ} {m : ℕ} {idx : Fin m → t}
    (S : Family x idx) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      Nonempty (Window (x ∘ idx) (ball (x ∘ idx) (S.r n)) C ((S.k n : ℝ)^(-(1-S.ξ)))) := by
  obtain ⟨T,hT⟩ := exists_tb_sum S.indep
  have hb : IsTranscendenceBasis ℚ (Sum.elim ((↑) : T → ℂ) (x ∘ idx)) := by
    refine (isTranscendenceBasis_equiv' (Equiv.sumComm ..) ?_).mpr hT
    funext i
    cases i <;> rfl
  let C := max (‖x‖+1) S.R
  have hnear : ‖x‖ + 1 ≤ C := le_max_left ..
  have hfar : S.R ≤ C := le_max_right ..
  have hC : 0 ≤ C := (zero_le_one.trans S.hR).trans hfar
  have hCe := Real.add_one_le_exp C
  have ce : C ≤ Real.exp C := (le_add_of_nonneg_right zero_le_one).trans hCe
  refine ⟨C, hC, fun n => ?_⟩
  let p := (S.k n : ℝ)^(-(1-S.ξ))
  have hp : p ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _, Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast (S.k_large n).trans' (by decide : 1 ≤ 2))
      (neg_nonpos.mpr (sub_nonneg.mpr S.hξ.2.le))⟩
  refine ⟨⟨hC, hp, _, _, hb,
    Set.range_subset_iff.mpr (fun i => ⟨.inr i,rfl⟩), fun P hP => ?_⟩⟩
  obtain ⟨Q,hQ,h⟩ := extend_test S.indep hb P hP
    (show 2 ≤ Real.exp C by linarith only [hCe,hfar,S.hR])
  obtain ⟨s,hs,asi,u,hu,aui,hQ'⟩ := (S.sheet n).test Q hQ
  have sb : ‖S.w n s‖ ≤ Real.exp C := by
    have le : dist (S.w n s) x ≤ 1 := ((S.sheet n).close s hs).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
    linarith only [le, norm_sub_norm_le (S.w n s) x, dist_eq_norm_sub (S.w n s) x,
      hnear,ce]
  obtain ⟨σ,eσ,hσ,lσ⟩ := h s asi (fun i => by
    rw [← (S.sheet n).base s hs]
    exact (norm_le_pi_norm _ (idx i)).trans sb)
  obtain ⟨τ,_,hτ,lτ⟩ := h u aui (fun i =>
    (norm_le_pi_norm _ _).trans ((mem_ball_zero_iff.mp hu).le.trans (hfar.trans ce)))
  exact ⟨σ,τ,hσ,hτ,eσ.symm ▸ hs,
    ((Nat.cast_nonneg _).trans hQ').trans (add_le_add
      (mul_le_mul_of_nonneg_left lσ hp.1)
      (mul_le_mul_of_nonneg_left lτ (sub_nonneg.mpr hp.2)))⟩

end Window
end OAI.NumberTheory.Transcendence.Schanuel.Places

end

section

/-!
# Height bounds from bounds on generators

A polynomial equation for an element algebraic over a family of bounded generators gives a bound
at each place. Applying the product formula to the leading coefficient bounds the height of the
element.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel.Places

variable {ι : Type} {b : ι → ℂ} {C : ℝ}

@[expose] public def Box (b : ι → ℂ) (C : ℝ) (v : Place) : Prop :=
  ∀ i, v.abv (b i) ≤ Real.exp (C * v.a)

@[expose] public def Supports (μ : Law) (b : ι → ℂ) (C : ℝ) : Prop :=
  ∀ {f}, Light f → (∀ v, Box b C v → 0 ≤ f v) → 0 ≤ μ.mean f

namespace Box

open scoped MvPolynomialNorm
open MvPolynomial

noncomputable def bill (C : ℝ) (P : MvPolynomial ι ℤ) :=
  ‖P‖ * Real.exp (P.totalDegree * C)

lemma abv_aeval (hc : 0 ≤ C) {v : Place} (hv : Box b C v)
    {P : MvPolynomial ι ℤ} {r : ℝ} (hr : bill C P ≤ Real.exp r) :
    v.abv (aeval b P) ≤ Real.exp (r * v.a) := by
  cases v with
  | arch σ =>
    have hb (i) : ‖σ (b i)‖ ≤ Real.exp C := by simpa using hv i
    rw [Place.a_arch, mul_one, Place.abv_arch]
    change ‖(((σ.toAlgHom.restrictScalars ℤ).comp (aeval b)) P)‖ ≤ _
    rw [comp_aeval]
    refine (norm_eval₂Hom_le_pow (φ := algebraMap ℤ ℂ) ?_
      (Real.one_le_exp hc) hb P).trans ?_
    · intro z
      simpa using norm_zsmul_le z (1 : ℂ)
    · rwa [← Real.exp_natCast_mul]
  | fin v =>
    rw [Place.a_fin, mul_zero, Real.exp_zero, Place.abv_fin]
    clear hr
    induction P using MvPolynomial.induction_on with
    | C z => simpa using (Place.fin v).int_le z
    | add P Q ih jh =>
      rw [map_add]
      exact (v.nonarch ..).trans (max_le ih jh)
    | mul_X P i ih =>
      rw [map_mul, map_mul, aeval_X]
      exact (mul_le_of_le_one_left (v.abv.nonneg _) ih).trans (by simpa using hv i)

-- As Arith.Emb.abv_root_le; the final subtraction pays by product formula.
lemma root (v : Place) {P : Polynomial ℂ} (hp : P ≠ 0) {x : ℂ}
    (hx : P.IsRoot x) {r : ℝ} (h : ∀ i, v.abv (P.coeff i) ≤ Real.exp r) :
    max (v.log x) 0 ≤ v.a + (r - v.log P.leadingCoeff) := by
  have hl := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hm : 0 ≤ r - v.log P.leadingCoeff := sub_nonneg.mpr ((v.abv_le_exp_iff hl r).mp (h _))
  apply v.max_log_le (add_nonneg v.a_nonneg hm)
  have hb i : v.abv (P.coeff i) ≤
      Real.exp (r - v.log P.leadingCoeff) * v.abv P.leadingCoeff := by
    rw [Place.log, Real.exp_sub, Real.exp_log (v.abv.pos hl),
      div_mul_cancel₀ _ (v.abv.pos hl).ne']
    exact h i
  cases v with
  | arch σ =>
    rw [Place.a_arch, Real.exp_add, ← Place.norm_hom]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (show 2 ≤ Real.exp 1 by
      simpa [one_add_one_eq_two] using Real.add_one_le_exp 1) (Real.exp_nonneg _))
    let f := (Place.arch σ).hom
    refine Arith.norm_root_le (P := P.map f) (by simpa) (hx.map _) (fun i => ?_)
    rw [Polynomial.coeff_map, Polynomial.leadingCoeff_map]
    exact hb i
  | fin v =>
    rw [Place.a_fin, zero_add]
    exact Arith.abv_root_le _ v.nonarch hp hx hb

open Arith.Elim

lemma pay (hc : 0 ≤ C) {P : MvPolynomial (Option ι) ℤ} {x : ℂ}
    (h : Holds b P x) {r : ℝ}
    (hr : ∀ i, bill C ((optionEquivLeft ℤ ι P).coeff i) ≤ Real.exp r) :
    ∃ y : ℂ, y ≠ 0 ∧ ∀ v : Place, Box b C v →
      max (v.log x) 0 ≤ (1+r) * v.a - v.log y := by
  refine ⟨_,Polynomial.leadingCoeff_ne_zero.mpr h.1, fun v hv => ?_⟩
  rw [add_mul, one_mul, add_sub_assoc]
  refine root v h.1 h.2 (fun i => ?_)
  rw [coeff_atTuple]
  exact abv_aeval hc hv (hr i)

public theorem order_unit (tb : IsTranscendenceBasis ℚ b) (hc : 0 ≤ C) (x : ℂ) :
    ∃ r : ℝ, ∃ y : ℂ, y ≠ 0 ∧ ∀ v : Place, Box b C v →
      v.log y ≤ r * v.a - |v.log x| := by
  by_cases hx : x = 0
  · exact ⟨0,1,one_ne_zero,fun _ _ => by simp [hx]⟩
  have := (IsFractionRing.isAlgebraic_iff' ℤ ℤ ℚ).mp inferInstance
  have tb' := (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℤ ℚ).mpr tb
  obtain ⟨P,h⟩ := exists_holds_of_ring b (tb'.isAlgebraic.1 x)
  obtain ⟨r,hr⟩ :=
    ((optionEquivLeft ℤ ι P).finite_range_coeff.image (bill C)).bddAbove
  obtain ⟨y,hy,hp⟩ := pay hc h (fun i =>
    (hr ⟨_, Set.mem_range_self i, rfl⟩).trans (Real.le_exp_log _))
  refine ⟨2 * (1+Real.log r), y*y*x, mul_ne_zero (mul_ne_zero hy hy) hx, fun v hv => ?_⟩
  rw [v.log_mul (mul_ne_zero hy hy) hx, v.log_mul hy hy,
    le_sub_comm, abs_le']
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (hp v hv)
  constructor
  · linarith only [h₁]
  · linarith only [h₂]

-- As in Arith.norm_aeval_le
lemma bill_le [Finite ι] (hc : 0 ≤ C) {P : MvPolynomial ι ℤ} {d : ℝ}
    (h : Arith.IntMvSize d d P) :
    bill C P ≤ Real.exp ((Nat.card ι + 1 + C) * d) := by
  rw [add_mul, add_mul, one_mul, mul_comm C, Real.exp_add]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h.deg hc))
    (Real.exp_nonneg _) (Real.exp_nonneg _)
  rw [norm_eq_sum, Real.exp_add]
  refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => h.coeff i)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Arith.card_support_exp h.deg) (Real.exp_nonneg _)

open PolynomialGap

public theorem height {m : ℕ} {a : Fin m → ℂ} {μ : Law} (hs : Supports μ a C)
    (hc : 0 ≤ C) (ha : AlgebraicIndependent ℚ a) {H : ℕ} {x : ℂ}
    (hx : SizedRoot a H x) :
    μ.h x ≤ 1 + (m + 1 + C) * H := by
  obtain ⟨P,d,bp,pn,e⟩ := hx
  have hp : Holds a P x := ⟨atTuple_ne ha pn, by rw [Polynomial.IsRoot,eval_atTuple]; exact e⟩
  have sz : Arith.IntMvSize H H P := ⟨Nat.cast_le.mpr d, bp⟩
  obtain ⟨y,_,hy⟩ := pay hc hp (fun i => bill_le hc (sz.optionCoeff i))
  have hn := hs
    (LogBoundedOn.sub (.sub (.const_mul _ .a) (.log y)) (.max (.log x) .zero))
    (fun v hv => sub_nonneg.mpr (hy v hv))
  simpa [mean_sub, mean_const_mul, Law.h] using hn

end Box
end OAI.NumberTheory.Transcendence.Schanuel.Places

end

/-!
# Means with prescribed mass

Average over a finite family of automorphisms fixing the base. Field norms and the
nonarchimedean integrality test reduce feasibility to integer polynomial tests.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places

def archLift : (Arch → ℝ) →ₗ[ℝ] Place → ℝ where
  toFun f
    | .arch σ => f σ
    | .fin _ => 0
  map_add' f g := by funext v; cases v <;> simp
  map_smul' r f := by funext v; cases v <;> simp

def finLift : (FinitePlace → ℝ) →ₗ[ℝ] Place → ℝ where
  toFun f
    | .arch _ => 0
    | .fin v => f v
  map_add' f g := by funext v; cases v <;> simp
  map_smul' r f := by funext v; cases v <;> simp

lemma lightLift {f} (h : ArchLogBounded f) : Light (archLift f) :=
  (light_iff _).mpr ⟨h,LogBoundedOn.zero⟩

lemma meanLift (μ : Law) (f) : μ.mean (archLift f) = μ.arch f := by
  change μ.arch f + μ.fin (fun _ => 0) = _
  rw [mean_zero, add_zero]

lemma requestLaw (ok : (Place → ℝ) → Prop)
    (positive : ∀ {f}, (∀ i, 0 ≤ f i) → ok f)
    (add : ∀ {f g}, ok f → ok g → ok (fun i => f i + g i))
    (log : ∀ x : ℂ, ok (fun i => i.log x))
    (bound : ∀ x : ℂ, ∃ c, ok (fun i => c * i.a - |i.log x|))
    (consistent : ¬ ok (fun i => -i.a)) :
    ∃ μ : Law, ∀ {f}, Light f → ok f → 0 ≤ μ.mean f := by
  obtain ⟨M,hM,hp⟩ := extension id ok positive add bound consistent
  let A := M.comp archLift
  let F := M.comp finLift
  have e (f : Place → ℝ) :
      A (fun σ => f (.arch σ)) + F (fun v => f (.fin v)) = M f := by
    rw [show A _ + F _ = _ from (map_add M _ _).symm]
    congr 1
    funext v
    cases v with
    | arch σ => exact add_zero _
    | fin v => exact zero_add _
  refine ⟨⟨A,F, ?_, ?_, ?_, ?_⟩, fun {_} hf h => (hp hf h).trans_eq (e _).symm⟩
  · exact fun {_} hf h => hp (lightLift hf) (positive (fun
      | .arch σ => h σ
      | .fin _ => le_rfl))
  · exact fun {f} hf h => hp ((light_iff (finLift f)).mpr ⟨.zero,hf⟩) (positive (fun
      | .arch _ => le_rfl
      | .fin v => h v))
  · simpa [mean_zero] using (e Place.a).trans hM
  · intro x
    refine (e (fun i => i.log x)).trans (le_antisymm ?_ (hp (.log x) (log x)))
    simpa [mean_neg] using hp (.log x⁻¹) (log x⁻¹)

namespace Place

def twist (g : Arch) : Place → Place
  | .arch σ => .arch (σ * g)
  | .fin v => .fin {
    abv := v.abv.comp (f := g.toAlgHom.toRingHom) g.injective
    nonarch := fun x y => by
      change v.abv (g (x+y)) ≤ _
      rw [map_add]
      exact v.nonarch ..
    nontriv := by
      obtain ⟨z,hz⟩ := v.nontriv
      obtain ⟨x,rfl⟩ := g.surjective z
      exact ⟨x,hz⟩ }

@[simp] lemma twist_abv (v : Place) (g : Arch) (x : ℂ) :
    (v.twist g).abv x = v.abv (g x) := by cases v <;> rfl

@[simp] lemma twist_log (v : Place) (g : Arch) (x : ℂ) :
    (v.twist g).log x = v.log (g x) := by simp [log]

@[simp] lemma twist_a (v : Place) (g : Arch) :
    (v.twist g).a = v.a := by cases v <;> rfl

lemma log_prod (v : Place) {D : Type} [Fintype D] {f : D → ℂ} (hf : ∀ i, f i ≠ 0) :
    v.log (∏ i, f i) = ∑ i, v.log (f i) := by
  simp only [log, map_prod]
  exact Real.log_prod (fun i _ => (v.abv.pos (hf i)).ne')

end Place

namespace Window

open IntermediateField

variable {ι : Type} {a : ι → ℂ} {B : Set (ι → ℂ)} {C p : ℝ}
  (W : Window a B C p)

def Allows (v : Place) (r : ℝ) : Prop :=
  Box W.b C v ∧ (r = 0 ∨ ∃ σ, r = 1 ∧ v = .arch σ ∧ (σ ∘ a) ∈ B)

lemma twist {v r} (h : W.Allows v r) (g : Arch) (hg : ∀ i, g (W.b i) = W.b i) :
    W.Allows (v.twist g) r := by
  refine ⟨fun i => by simpa [hg] using h.1 i, ?_⟩
  rcases h.2 with h|⟨σ,rfl,rfl,hσ⟩
  · exact Or.inl h
  refine Or.inr ⟨σ * g,rfl,rfl, ?_⟩
  have e : (σ * g) ∘ a = σ ∘ a := by
    funext i
    obtain ⟨j,hj⟩ := W.sub (Set.mem_range_self i)
    simp only [Function.comp_apply, AlgEquiv.mul_apply, ← hj, hg]
  rwa [e]

-- Taking a norm to descend an obstruction
lemma conjugates (x : ℂ) :
    ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (g : D → Arch),
      (∀ d i, g d (W.b i) = W.b i) ∧
      (∏ d, g d x) ∈ adjoin ℚ (Set.range W.b) := by
  let K := adjoin ℚ (Set.range W.b)
  have : Algebra.IsAlgebraic K ℂ := W.tb.isAlgebraic_field
  let L := K⟮x⟯
  have : FiniteDimensional K L := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  let D := L →ₐ[K] ℂ
  choose g hg using fun d : D => Fields.exists_extend_adjoin (Set.finite_singleton x) d
  refine ⟨D, inferInstance, ⟨L.val⟩, fun d => (g d).restrictScalars ℚ, fun d i => ?_, ?_⟩
  · exact (g d).commutes ⟨_, subset_adjoin ℚ _ (Set.mem_range_self i)⟩
  · let y : L := ⟨x, mem_adjoin_simple_self K x⟩
    have en : (Algebra.norm K y : ℂ) = ∏ d, g d x :=
      (Algebra.norm_eq_prod_embeddings K ℂ y).trans
        (Finset.prod_congr rfl (fun d _ => (hg d y).symm))
    exact en ▸ (Algebra.norm K y).property

lemma consistent {x : ℂ} (hx : x ≠ 0) {t c : ℝ}
    (h : ∀ v r, W.Allows v r → v.log x + t * (r - p * v.a) ≤ c * v.a) :
    0 ≤ c := by
  obtain ⟨D,_,_,g,hg,mem⟩ := W.conjugates x
  let z := ∏ d, g d x
  have gn (d) : g d x ≠ 0 := (map_ne_zero _).mpr hx
  have nz : z ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun d _ => gn d)
  let N : ℝ := Fintype.card D
  have pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have bound v r (hw : W.Allows v r) :
      v.log z ≤ N * (c * v.a - t * (r - p * v.a)) := by
    rw [v.log_prod gn]
    refine (Finset.sum_le_card_nsmul _ _ _ (fun d _ => ?_)).trans_eq
      (by rw [nsmul_eq_mul, Finset.card_univ])
    exact le_sub_iff_add_le.mpr (by simpa using h _ _ (W.twist hw _ (hg d)))
  have test (v : FinitePlace) (hv : ∀ i, v.abv (W.b i) ≤ 1) : v.abv z ≤ 1 := by
    have hw : W.Allows (.fin v) 0 := ⟨fun i => by simpa using hv i, Or.inl rfl⟩
    simpa using ((Place.fin v).abv_le_exp_iff nz _).mpr (bound _ _ hw)
  obtain ⟨P,hP⟩ := is_poly W.tb.1 mem test
  have pne : P ≠ 0 := by rintro rfl; exact nz (hP.symm.trans (map_zero _))
  obtain ⟨σ,τ,hσ,hτ,near,high⟩ := W.test P pne
  rw [hP] at high
  have hs : W.Allows (.arch σ) 1 :=
    ⟨fun i => by simpa using hσ i, Or.inr ⟨σ,rfl,rfl,near⟩⟩
  have ht : W.Allows (.arch τ) 0 :=
    ⟨fun i => by simpa using hτ i, Or.inl rfl⟩
  refine nonneg_of_mul_nonneg_right ?_ pos
  refine (high.trans (add_le_add
    (mul_le_mul_of_nonneg_left (bound _ _ hs) W.frac.1)
    (mul_le_mul_of_nonneg_left (bound _ _ ht) (sub_nonneg.mpr W.frac.2)))).trans_eq ?_
  simp only [Place.a_arch]
  ring

include W in
public theorem spread {J : Type} [Fintype J] [Nonempty J] (g : J → Arch)
    (hg : ∀ j i, g j (a i) = a i) :
    ∃ μ : Law, Supports μ a C ∧
      ∀ T : Set Arch, (∀ σ : Arch, (σ ∘ a) ∈ B → ∃ j, σ * g j ∈ T) →
        p / Fintype.card J ≤ μ.mass T := by
  let N : ℝ := Fintype.card J
  have pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos

  let ok (f : Place → ℝ) :=
    ∃ x : ℂ, x ≠ 0 ∧ ∃ t, ∀ v r, W.Allows v r →
      v.log x + t * (r - p * v.a) ≤ ∑ j, f (v.twist (g j))
  have nonneg {f} (h : ∀ v, Box a C v → 0 ≤ f v) : ok f := by
    refine ⟨1,one_ne_zero,0, fun v r hw => ?_⟩
    rw [Place.log_one, zero_mul, zero_add]
    refine Finset.sum_nonneg fun j _ => h _ (fun i => ?_)
    rw [Place.twist_a, Place.twist_abv, hg]
    obtain ⟨k,hk⟩ := W.sub (Set.mem_range_self i)
    rw [← hk]
    exact hw.1 k
  have add {f f'} : ok f → ok f' → ok (fun v => f v + f' v) := by
    rintro ⟨x,hx,t,h⟩ ⟨y,hy,u,h'⟩
    refine ⟨x*y,mul_ne_zero hx hy,t+u,fun v r hw => ?_⟩
    rw [Place.log_mul _ hx hy, add_mul, add_add_add_comm, Finset.sum_add_distrib]
    exact add_le_add (h _ _ hw) (h' _ _ hw)
  have log (x : ℂ) : ok (fun v => v.log x) := by
    by_cases hx : x = 0
    · exact nonneg (f := fun v => v.log x) (fun _ _ => by simp [hx])
    have n (j) : g j x ≠ 0 := (map_ne_zero _).mpr hx
    refine ⟨∏ j, g j x, Finset.prod_ne_zero_iff.mpr (fun j _ => n j), 0, fun v _ _ => ?_⟩
    simp [v.log_prod n]
  have bound (x : ℂ) : ∃ c, ok (fun v => c * v.a - |v.log x|) := by
    choose c y n h using fun j => Box.order_unit W.tb W.cost (g j x)
    obtain ⟨d,hd⟩ := (Set.finite_range c).bddAbove
    refine ⟨d,∏ j, y j, Finset.prod_ne_zero_iff.mpr (fun j _ => n j), 0, fun v r hw => ?_⟩
    rw [zero_mul,add_zero,v.log_prod n]
    refine Finset.sum_le_sum fun j _ => (h j v hw.1).trans ?_
    simp only [Place.twist_a, Place.twist_log]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right
      (hd (Set.mem_range_self j)) v.a_nonneg) _
  have con : ¬ ok (fun v => -v.a) := by
    rintro ⟨x,hx,t,h⟩
    refine (neg_neg_of_pos pos).not_ge (W.consistent hx (t := t) ?_)
    intro v r hw
    simpa [N] using h v r hw
  obtain ⟨μ,hμ⟩ := requestLaw ok (fun h => nonneg (fun v _ => h v)) add log bound con
  refine ⟨μ, fun hf h => hμ hf (nonneg h), fun T hT => ?_⟩

  let f := archLift (T.indicator (fun _ => 1))
  have hf : Light f := lightLift ((ArchLogBounded.const _).indicator T)
  have fn (v) : 0 ≤ f v := by
    cases v with
    | arch σ =>
      change 0 ≤ T.indicator (fun _ => 1) σ
      by_cases e : σ ∈ T <;> simp [e]
    | fin => exact le_rfl
  suffices ok (fun v => f v - p/N * v.a) by
    simpa [mean_sub, mean_const_mul, f, meanLift, Law.mass, N] using
      hμ (hf.sub (.const_mul _ .a)) this
  refine ⟨1,one_ne_zero,1,fun v r hw => ?_⟩
  rw [Place.log_one, zero_add, one_mul, Finset.sum_sub_distrib]
  simp only [Place.twist_a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_div_cancel₀ _ pos.ne', sub_le_sub_iff_right]
  rcases hw.2 with rfl|⟨σ,rfl,rfl,h⟩
  · exact Finset.sum_nonneg (fun _ _ => fn _)
  obtain ⟨j,hj⟩ := hT σ h
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => fn _) (Finset.mem_univ j))
  exact (T.indicator_of_mem hj (fun _ => (1:ℝ))).ge

end Window
end OAI.NumberTheory.Transcendence.Schanuel.Places
