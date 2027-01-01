/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Curves/Localization/Packet.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import Azurite.Theory.Schanuel.Curves.Punctured
public import Azurite.Theory.Schanuel.Curves.Localization.Weight
public import Azurite.Theory.Schanuel.Curves.Localization.Poly
import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Azurite.Theory.Schanuel.Curves.Localization.Geometry
public import Mathlib.Data.Set.Card

set_option linter.all false -- as in the upstream build

section

section

/-!
# Moderate growth version of localization (specification)

With a *global* growth condition one can get exact norm inequalities
and doesn't need the `Extends` test. In fact this result can be used
to supply the latter test for other bundles sharing the same geometry.

* `ModerateClaim`: main ingredient.
* `ModerateClaim.with_multiplier`: allow a weight in the growth
  bound (e.g., a polynomial clearing poles).
-/

@[expose] public noncomputable section

open Path.Homotopic.Quotient

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

/-- Extra exponent allowed in the moderate bound. -/
def extra (A : Finset ℂ) : ℕ := 1000 * (A.card + 2)

end OAI.NumberTheory.Transcendence.Curves.Kernel
end

end

/-!
# Analyticity of the trace

For suitable continuations, evaluate them along the paths provided by
the projecting disc and sum with the localization weights. We give
growth and holomorphy statements for this pushforward. This already
gives two of the main claims: moderate localization and sheet separation.
-/

noncomputable section

open Set Filter Metric Path.Homotopic.Quotient
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Poincare.Model

open Disc

variable {A : Finset ℂ} {R : ℝ} {Ω : Set ℂ} {x : U A} {h : ℕ}
  (m : Model Ω R h x)

/-! ## Paths -/

private abbrev pt {y : U A} (i : Fiber m.f y) : D := ⟨i.z, i.mem⟩

private def discMap : C(D, U A) where
  toFun z := ⟨m.f z, m.region.subU (m.cov.maps z.prop)⟩
  continuous_toFun := m.cov.diff.continuousOn.domRestrict.subtype_mk _

variable {y w v : U A}

private lemma pt_eq (i : Fiber m.f y) : y = m.discMap (m.pt i) := Subtype.ext i.over.symm

private lemma convex_D : Convex ℝ D := convex_ball ..

private def link (i : Fiber m.f y) (j : Fiber m.f w) : πpath y w :=
  ((segPath (m.pt i) (m.pt j) (convex_D.segment_subset i.mem j.mem)).map
    m.discMap).cast (m.pt_eq i) (m.pt_eq j)

@[expose] public def origin : Fiber m.f x :=
  ⟨0, zero_D, m.cov.base⟩

public def path (i : Fiber m.f y) : πpath x y :=
  m.link m.origin i

private lemma link_eq (i : Fiber m.f y) (j : Fiber m.f w) (p : Path (m.pt i) (m.pt j)) :
    m.link i j = .mk ((p.map m.discMap.continuous).cast (m.pt_eq i) (m.pt_eq j)) := by
  rw [link, mk_cast, mk_map]
  exact congrArg (fun q => (q.map m.discMap).cast (m.pt_eq i) (m.pt_eq j))
    (πpath.allEq_of_convex convex_D _ (.mk p))

private lemma link_trans (i : Fiber m.f y) (j : Fiber m.f w) (k : Fiber m.f v) :
    (m.link i j).trans (m.link j k) = m.link i k := by
  rw [link, link, link, ← πpath.cast_trans, ← πpath.map_trans]
  rw [segPath_trans convex_D subset_rfl (m.pt i).prop (m.pt j).prop (m.pt k).prop]

public lemma path_origin : m.path m.origin = refl x := by
  have e := m.link_trans m.origin m.origin m.origin
  exact πpath.trans_left_cancel _ (e.trans (trans_refl _).symm)

/-- Continuation along a branch. -/
public lemma path_trans {B : Set ℂ} (hc : Convex ℝ B) (sub : B ⊆ Ω)
    (hy : (y : ℂ) ∈ B) (hw : (w : ℂ) ∈ B)
    {s : ℂ → ℂ} (hs : Branch m.f D B s)
    {i : Fiber m.f y} {j : Fiber m.f w} (hi : s y = i.z) (hj : s w = j.z) :
    (m.path i).trans (direct y w) = m.path j := by
  suffices e : m.link i j = direct y w by
    rw [← e]
    exact m.link_trans m.origin i j
  let S (z : B) : D := ⟨s z, hs.maps z.2⟩
  have cs : Continuous S := hs.diff.continuousOn.domRestrict.subtype_mk _
  let p := segPathRep (s := B) ⟨y, hy⟩ ⟨w, hw⟩ (hc.segment_subset hy hw)
  let q : Path (m.pt i) (m.pt j) :=
    (p.map cs).cast (Subtype.ext hi.symm) (Subtype.ext hj.symm)
  rw [m.link_eq i j q]
  refine eq_direct hc (sub.trans m.region.subU) fun b => ?_
  change m.f (s (p b)) ∈ B
  rw [hs.rightInv (p b).2]
  exact (p b).2

/-! ## Fibre sum and bounds -/

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]

/-- Single term at a point above y. -/
@[expose] public def term (q : πpath x y → M) (i : Fiber m.f y) : M :=
  m.weight i.z • q (m.path i)

/-- Trace with given data on a single fibre. -/
@[expose] public def fiberSum (q : πpath x y → M) : M :=
  ∑' i, m.term q i

public lemma term_origin (q : πpath x x → M) :
    m.term q m.origin = q (refl x) := by
  rw [term, path_origin]
  simp [origin, m.weight_zero]

public lemma term_off_origin (q : πpath x x → M) (i : Fiber m.f x) (hi : i ≠ m.origin) :
    m.term q i = 0 := by
  rw [term, m.weight_diag (fun e => hi (Fiber.ext e)) i.over, zero_smul]

public lemma fiberSum_diag (q : πpath x x → M) :
    m.fiberSum q = q (refl x) := by
  rw [fiberSum, tsum_eq_single _ (m.term_off_origin q), m.term_origin]

variable {q : πpath x y → M} {C : ℝ}

private lemma seminorm_sum {N : Seminorm ℂ M} (hC : 0 ≤ C) (s : Finset (Fiber m.f y))
    (hq : ∀ i ∈ s, N (q (m.path i)) ≤ Real.exp (depth i.z * h / 2) * C) :
    N (∑ i ∈ s, m.term q i) ≤ m.total y * C := by
  refine (seminorm_sum_le ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (m.sum_mass_le_total s) hC))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [term, map_smul_eq_mul, mass, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hq i hi) (norm_nonneg _)

public lemma seminorm_fiberSum [FiniteDimensional ℂ M]
    (N : Seminorm ℂ M) (hC : 0 ≤ C)
    (hq : ∀ i, N (q (m.path i)) ≤ Real.exp (depth i.z * h / 2) * C) :
    N (m.fiberSum q) ≤ m.total y * C := by
  by_cases h : Summable (m.term q)
  · exact le_of_tendsto ((continuous_seminorm N).continuousAt.tendsto.comp h.hasSum)
      (.of_forall fun s => m.seminorm_sum hC s (fun i _ => hq i))
  rw [fiberSum, tsum_eq_zero_of_not_summable h, map_zero]
  exact mul_nonneg (m.total_nonneg y) hC

/-- Growth for convergence of the fibre sum. -/
@[expose] public def Growth (q : πpath x y → M) (C : ℝ) : Prop :=
  ∀ i, ‖q (m.path i)‖ ≤ Real.exp (depth i.z * h / 2) * C

omit [NormedSpace ℂ M] in
public lemma growth_of_bounded (hC : 0 ≤ C) (hq : ∀ p, ‖q p‖ ≤ C) :
    m.Growth q C :=
  fun i => (hq _).trans (le_mul_of_one_le_left hC
    (Real.one_le_exp (by have := depth_nonneg i.mem; positivity)))

public lemma summable_term [CompleteSpace M] (hq : m.Growth q C) :
    Summable (m.term q) := by
  refine ((m.summable_mass y).mul_right C).of_norm_bounded fun i => ?_
  rw [term, norm_smul, mass, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hq i) (norm_nonneg _)

public lemma norm_fiberSum [FiniteDimensional ℂ M] (hC : 0 ≤ C) (hq : m.Growth q C) :
    ‖m.fiberSum q‖ ≤ m.total y * C :=
  m.seminorm_fiberSum (normSeminorm ℂ M) hC hq

/-! ## Analytic trace -/

open Classical in
/-- Trace, extended by zero to the punctures. -/
public def push (q : ∀ y, πpath x y → M) (z : ℂ) : M :=
  if h : z ∈ U A then m.fiberSum (q ⟨z,h⟩) else 0

variable {u : ∀ y, πpath x y → M}

public lemma push_at (u : ∀ y, πpath x y → M) (v : U A) :
    m.push u v = m.fiberSum (u v) :=
  dite_eq_left v.prop

public lemma norm_push [FiniteDimensional ℂ M] {z : ℂ}
    (hC : 0 ≤ C) (hq : ∀ hz : z ∈ U A, m.Growth (u ⟨z,hz⟩) C) :
    ‖m.push u z‖ ≤ m.total z * C := by
  unfold push
  split
  · exact m.norm_fiberSum hC (hq _)
  · rw [norm_zero]; exact mul_nonneg (m.total_nonneg _) hC

/-- Analytic continuation on the set V. -/
@[expose] public def Continues (u : ∀ y, πpath x y → M) (V : Set ℂ) : Prop :=
  ∀ (y : U A), (y : ℂ) ∈ V → ∀ p : πpath x y,
    AnalyticAt ℂ (fun z => u _ (p.trans (direct y (toU A z)))) (y : ℂ)

variable {V : Set ℂ}

private lemma continuesOn {B : Set ℂ} (hu : Continues u V)
    (hc : Convex ℝ B) (sub : B ⊆ U A) (sub' : B ⊆ V)
    (hy : (y : ℂ) ∈ B) (p : πpath x y) :
    DifferentiableOn ℂ (fun z => u _ (p.trans (direct y (toU A z)))) B := by
  intro z hz
  let w : U A := ⟨z,sub hz⟩
  apply DifferentiableAt.differentiableWithinAt
  apply AnalyticAt.differentiableAt
  refine (hu w (sub' hz) (p.trans (direct y w))).congr ?_
  have seg : segment ℝ (y : ℂ) w ⊆ U A := (hc.segment_subset hy hz).trans sub
  filter_upwards [(tendsto_toU w).eventually (eventually_direct_trans seg)] with b hb
  rw [trans_assoc, hb]

/-- The pushforward is differentiable in the region wherever the data
give analytic continuations obeying a locally uniform growth condition. -/
public theorem push_diff [CompleteSpace M] {z : ℂ} (hz : z ∈ Ω)
    (hV : V ∈ 𝓝 z) (hu : Continues u V) (hC : 0 ≤ C)
    (hgr : ∀ᶠ b in 𝓝 z, ∀ hb : b ∈ U A, m.Growth (u ⟨b,hb⟩) C) :
    DifferentiableAt ℂ (m.push u) z := by
  obtain ⟨B, hB⟩ := m.locally_bounded_total hz
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (m.region.open_target.mem_nhds hz) hV) (hB.and hgr))
  have sub : ball z r ⊆ Ω := fun _ hb => (hball hb).1.1
  have subU := sub.trans m.region.subU
  let y : U A := ⟨z,m.region.subU hz⟩
  have hy : (y : ℂ) ∈ ball z r := mem_ball_self hr
  obtain ⟨s, hs, hsi, equiv⟩ := m.cov.branches hr sub
  let g (i : Fiber m.f y) (b : ℂ) :=
    m.weight (s i b) • u _ ((m.path i).trans (direct y (toU A b)))
  have gd (i) : DifferentiableOn ℂ (g i) (ball z r) :=
    (m.weight_diff.comp (hs i).diff (hs i).maps).smul
      (continuesOn hu (convex_ball ..) subU (fun _ hb => (hball hb).1.2) hy (m.path i))
  let F (S : Finset (Fiber m.f y)) (b : ℂ) := ∑ i ∈ S, g i b
  have pt (b : ℂ) (hb : b ∈ ball z r) :
      Tendsto (fun S => F S b) atTop (𝓝 (m.push u b)) ∧
      ∀ S, ‖F S b‖ ≤ B * C := by
    let w : U A := ⟨b,subU hb⟩
    have gr : m.Growth (u w) C := (hball hb).2.2 _
    obtain ⟨e, he⟩ : ∃ e : Fiber m.f y ≃ Fiber m.f w, ∀ i, (e i).z = s i w := equiv w hb
    have eq (i : Fiber m.f y) : g i b = m.term (u w) (e i) := by
      change g i w = _
      rw [term, he, ← m.path_trans (convex_ball ..) sub hy
        (show (w : ℂ) ∈ _ from hb) (hs i) (hsi i) (he i).symm]
      unfold g
      rw [toU_coe]
    constructor
    · change HasSum (fun i => g i b) (m.push u w)
      simp only [eq, push_at]
      exact (e.hasSum_iff.mpr (m.summable_term gr).hasSum :)
    · intro S
      calc
        ‖F S b‖ = ‖∑ j ∈ S.map e.toEmbedding, m.term (u w) j‖ := by simp [F, eq]
        _ ≤ m.total w * C := m.seminorm_sum (N := normSeminorm ℂ M) hC _ (fun _ _ => gr _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (hball hb).2.1 hC
  refine DifferentiableOn.differentiableAt ?_ (ball_mem_nhds z hr)
  refine holomorphic_of_bounded (C := B * C) isOpen_ball ?_ (fun b hb => (pt b hb).1)
  exact .of_forall fun S =>
    ⟨DifferentiableOn.fun_sum (fun i _ => gd i), fun b hb => (pt b hb).2 S⟩

/-! ## Untrimmed region -/

variable (M₀ : Model (U (holes A R)) R 4 x)

private lemma moderate_mass {z : ℂ} {δ : ℝ} (hd : Decay A R z δ) :
    M₀.total z ≤ R ^ extra A * (1 + ‖z‖) ^ extra A * δ ^ 2 := by
  have g := M₀.region.geo
  rw [← mul_pow]
  have hz : 1 ≤ 1 + ‖z‖ := by simp
  have hZ : R ≤ R * (1 + ‖z‖) := le_mul_of_one_le_right g.pos.le hz
  have hZ' : ‖z‖ ≤ R * (1 + ‖z‖) :=
    (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (zero_le_one.trans hz) g.one_le)
  refine (M₀.total_full subset_rfl hZ hZ' hd).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (g.one_le.trans hZ) (by unfold extra; omega)) (sq_nonneg _)

variable [FiniteDimensional ℂ M]

private instance : CompleteSpace M := FiniteDimensional.completeSpace ℂ M

private lemma moderate_diff {z : ℂ}
    (hV : V ∈ 𝓝 z) (hu : Continues u V) (hC : 0 ≤ C)
    (hgr : ∀ᶠ b in 𝓝 z, ∀ hb : b ∈ U A, M₀.Growth (u ⟨b,hb⟩) C) :
    DifferentiableAt ℂ (M₀.push u) z := by
  by_cases hz : z ∈ holes A R
  case neg => exact M₀.push_diff hz hV hu hC hgr
  have vz : M₀.push u z = 0 := by
    have h := M₀.norm_push hC hgr.self_of_nhds
    rw [M₀.total_out (fun hn => hn hz), zero_mul, norm_le_zero_iff] at h
    exact h
  let g (b : ℂ) := R ^ extra A * (1 + ‖b‖) ^ extra A * dist b z * C
  have cg : Continuous g := by unfold g; fun_prop
  have gz : g z = 0 := by simp [g]
  refine (hasDerivAt_iff_tendsto_slope.mpr
    (squeeze_zero_norm' ?_ (gz ▸ cg.continuousWithinAt.tendsto))).differentiableAt
  filter_upwards [hgr.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with b hb hne
  rw [slope_def_module, vz, sub_zero, norm_smul, norm_inv, ← dist_eq_norm,
    inv_mul_le_iff₀ (dist_pos.mpr hne)]
  refine (M₀.norm_push hC hb).trans ?_
  refine (mul_le_mul_of_nonneg_right (M₀.moderate_mass (.inr ⟨z,hz,rfl⟩)) hC).trans ?_
  unfold g
  exact le_of_eq (by ring)

end OAI.NumberTheory.Transcendence.Curves.Kernel.Poincare.Model

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

open Poincare

public theorem SeparatorClaim.assemblyStep.{u} : SeparatorClaim.{u} := by
  intro A S T hrefl htrans x s
  classical
  obtain ⟨R, hg, hx⟩ := ((eventually_geometry A).and (eventually_inCore x)).exists
  obtain ⟨m⟩ := exists_model (full_region hg) (h := 4) le_rfl hx
  -- Indicator continuation on the individual fibres.
  let q (y) (i : S y) (p : πpath x y) : ℂ := if i = T p s then 1 else 0
  have growth (y i) : m.Growth (q y i) 1 :=
    m.growth_of_bounded zero_le_one fun p => by by_cases h : i = T p s <;> simp [q, h]
  refine ⟨fun y i => m.fiberSum (q y i), by simp [m.fiberSum_diag, q, hrefl],
    fun i hi => by simp [m.fiberSum_diag, q, hrefl, hi], fun y i => ?_, ?_⟩
  · -- Locally, pin down the sheet by direct transport.
    let u (w) := q w (T (direct y w) i)
    have hu : Model.Continues u (bubble y) := fun w hw p => by
      refine (analyticAt_const (v := u w p)).congr ?_
      filter_upwards [(tendsto_toU w).eventually <| eventually_direct_trans <|
        ((convex_bubble y).segment_subset (self_mem_bubble y) hw).trans (bubble_subset y)] with b hb
      simp [u, q, ← hb, htrans]
    have diff : DifferentiableOn ℂ (m.push u) (bubble y) := fun _ hz =>
      (m.moderate_diff ((isOpen_bubble y).mem_nhds hz) hu zero_le_one
        (.of_forall fun _ _ => growth _ _)).differentiableWithinAt
    exact (diff.analyticAt ((isOpen_bubble y).mem_nhds (self_mem_bubble y))).congr
      ((eventually_coe_toU y).mono fun b hb => (congrArg (m.push u) hb.symm).trans (m.push_at u _))
  exact ⟨extra A, R ^ extra A, pow_pos hg.pos _, fun y i => (m.norm_fiberSum zero_le_one
    (growth y i)).trans (by simpa using m.moderate_mass (z := y) (.inl rfl))⟩

end OAI.NumberTheory.Transcendence.Curves.Kernel
end

end

/-!
# Quantitative localization

Complete the kernel construction.

* Path length estimate on the trimmed region, linear in disc depth.
* Test growth bound, analyticity of pushforward, polynomialization.
* Depth cutoff for the packet. Group the finite weights into the
  required path weights.
-/
