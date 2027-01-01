/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/PhaseTest/CenterBound.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Analytic.Constructions
public import Azurite.Theory.Schanuel.Schanuel.DiskExit.Lattice
public import Azurite.Theory.Schanuel.Schanuel.PhaseTest.GridEntropy
public import Azurite.Theory.Schanuel.Schanuel.StateSpace.Basic
import Azurite.Theory.Schanuel.Schanuel.CAT.Busemann
public import Azurite.Theory.Schanuel.OAI.Analysis.FiniteMean
public import Azurite.Theory.Schanuel.Schanuel.MatrixAction.PhaseCost
public import Azurite.Theory.Schanuel.Schanuel.StateSpace.Laws

set_option linter.all false -- as in the upstream build

section

section

/-!
# Analytic disk perturbations

A perturbation vanishes at the origin and has bounded mean square on the
circle. Centering the second summand gives an additive bound for products
of label spaces. Elliptic disk estimates also give a continuous loop whose
values lie in geodesically convex hulls of separated approximations.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.PhaseTest

open OAI.Analysis.FiniteMean

open Real Metric CAT MeasureTheory

structure DiskPerturbation (X : Type*) (B : ℝ) where
  d : ℂ → X → ℂ
  hol (i : X) : AnalyticOnNhd ℂ (fun z => d z i) (closedBall 0 1)
  zero (i : X) : d 0 i = 0
  budget : ∫ z : Circle, meanSq (d z) ∂circleMeasure ≤ B

variable {X Y : Type*} {B B' : ℝ}

namespace DiskPerturbation

variable (s : DiskPerturbation X B)

def zeroPerturbation (X : Type*) : DiskPerturbation X 0 where
  d _ _ := 0
  hol _ := analyticOnNhd_const
  zero _ := rfl
  budget := by simp [meanSq_zero]

theorem cont (i : X) : Continuous (fun z : Circle => s.d z i) :=
  (s.hol i).continuousOn.comp_continuous continuous_subtype_val
    fun z => sphere_subset_closedBall z.property

theorem continuous_boundaryMeanSq [Finite X] : Continuous (fun z : Circle => meanSq (s.d z)) :=
  continuous_meanSq s.cont

include s in
theorem nonneg : 0 ≤ B :=
  le_trans (integral_nonneg (fun _ => meanSq_nonneg _)) s.budget

def mono (h : B ≤ B') : DiskPerturbation X B' :=
  ⟨s.d, s.hol, s.zero, s.budget.trans h⟩

def equiv (e : Y ≃ X) : DiskPerturbation Y B where
  d z i := s.d z (e i)
  hol _ := s.hol _
  zero _ := s.zero _
  budget := by simp only [meanSq_equiv]; exact s.budget

def scale (a : ℂ) : DiskPerturbation X (‖a‖ ^ 2 * B) where
  d z i := a * s.d z i
  hol i := analyticOnNhd_const.mul (s.hol i)
  zero i := by rw [s.zero, mul_zero]
  budget := by
    simp only [meanSq_mul, integral_const_mul]
    exact mul_le_mul_of_nonneg_left s.budget (sq_nonneg _)

variable [Finite X] [Nonempty X]

def center : DiskPerturbation X B where
  d z i := s.d z i - mean (s.d z)
  hol i := (s.hol i).sub (analytic_mean s.hol)
  zero i := by rw [show s.d 0 = _ from funext s.zero, mean_zero, sub_self]
  budget := by
    have c : Continuous (fun z : Circle => mean (s.d z)) :=
      (analytic_mean s.hol).continuousOn.comp_continuous continuous_subtype_val
        fun z => sphere_subset_closedBall z.property
    refine le_trans ?_ s.budget
    refine integral_mono ?_ (loop_integrable s.continuous_boundaryMeanSq) (fun z => meanSq_center_le _)
    exact loop_integrable (continuous_meanSq fun i => (s.cont i).sub c)

variable [Finite Y] [Nonempty Y]

def prod (t : DiskPerturbation Y B') : DiskPerturbation (X × Y) (B+B') where
  d z i := s.d z i.1 + t.center.d z i.2
  hol _ := (s.hol _).add (t.center.hol _)
  zero _ := by rw [s.zero, t.center.zero, add_zero]
  budget := by
    have mc z : mean (t.center.d z) = 0 := mean_center _
    simp_rw [meanSq_prod_add _ (mc _)]
    rw [integral_add (loop_integrable s.continuous_boundaryMeanSq) (loop_integrable t.center.continuous_boundaryMeanSq)]
    exact add_le_add s.budget t.center.budget

end DiskPerturbation

theorem integral_meanSq_le [Finite X] [Nonempty X] (p : Circle → X → ℂ)
    (cp : ∀ i, Continuous (fun z => p z i))
    (h : ∀ i, ∫ z, ‖p z i‖ ^ 2 ∂circleMeasure ≤ B) :
    ∫ z, meanSq (p z) ∂circleMeasure ≤ B := by
  let := Fintype.ofFinite X
  simp_rw [meanSq_eq, Finset.expect_eq_sum_div_card]
  rw [integral_div, integral_finsetSum, ← Finset.expect_eq_sum_div_card]
  · exact Finset.expect_le Finset.univ_nonempty fun i _ => h i
  · exact fun i _ => loop_integrable ((cp i).norm.pow _)

open EllipticTwist DiskExit
open scoped UpperHalfPlane

/-- Subtract the value at the center of an analytic disk. -/
def perturbation [Finite X] [Nonempty X] {τ : ℍ} {r ε : ℝ} {p : X → ℂ}
    (P : SimultaneousExit X τ r p B ε) : DiskPerturbation X B where
  d z i := P.d z i - p i
  hol i := (P.hol i).sub analyticOnNhd_const
  zero i := by rw [P.zero, sub_self]
  budget := integral_meanSq_le _
    (fun i => (P.continuous_d i).sub continuous_const) P.moment

/-- Diameter for very fine readings. -/
def phaseRadius (k : ℝ) : ℝ := exp (-4 * k)

theorem phaseRadius_pos (k) : 0 < phaseRadius k := exp_pos _

theorem phaseRadius_le_one {k : ℝ} (hk : 1 ≤ k) : phaseRadius k ≤ 1 :=
  exp_le_one_iff.mpr (by linarith)

/-- Continuous loop with separated approximations on a square grid.
Scaling for k and an extra factor R: spacing ≍ 1/(√k R), budget
≲ 1/R², tolerance ≤ phaseRadius/R. -/
structure LatticeLoop (k R B ε : ℝ) (p : X → ℂ) {Y : Type*} [MetricSpace Y] [Space Y]
    (hit : (X → ℂ) → Y) (miss : Y) where
  perturbation : DiskPerturbation X B
  loop : C(Circle, Y)
  q : Circle → ℝ
  nonneg (z : Circle) : 0 ≤ q z
  cont : Continuous q
  small : ∫ z, q z ∂circleMeasure ≤ ε
  mem (z : Circle) (s : Set Y) (hc : Geoconvex s)
    (hh : ∀ d : X → ℂ,
      (∀ i j, d i ≠ d j → (1/2)/(√k * R) ≤ dist (d i) (d j)) →
      (∀ i, dist (p i + perturbation.d z i) (d i) ≤ phaseRadius k / R) →
      hit d ∈ s)
    (hm : 1/4 < q z → miss ∈ s) : loop z ∈ s

universe u v

theorem exists_latticeLoop (ell : Elliptic) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {k R ε : ℝ}, 1 ≤ k → 1 ≤ R → 0 < ε →
      ∀ {X : Type u} [Finite X] [Nonempty X] (p : X → ℂ)
      {Y : Type v} [MetricSpace Y] [Space Y]
      (hit : (X → ℂ) → Y) (miss : Y),
        Nonempty (LatticeLoop k R (C / R^2) ε p hit miss) := by
  obtain ⟨C, hC, h⟩ := ell
  refine ⟨12 * C, by positivity, fun {k R ε} hk hR hε X _ _ p Y _ _ hit miss => ?_⟩
  have hρ := phaseRadius_pos k
  have hI : (1 : ℝ) / 2 ≤ UpperHalfPlane.I.im := by norm_num [UpperHalfPlane.I_im]
  set c := √k * R with c_def
  have hRc : R ≤ c := le_mul_of_one_le_left (by linarith) (one_le_sqrt.mpr hk)
  obtain ⟨P⟩ := (h _ hI _ (by positivity : 0 < phaseRadius k / 8)).cast hI (by positivity)
    (by linarith [phaseRadius_le_one hk]) (fun i => c * p i) hε
  refine ⟨⟨((perturbation P).scale (1 / c : ℝ)).mono ?_,
    P.loop (fun n => hit fun i => lat UpperHalfPlane.I (n i) / c) miss, P.q, P.nonneg,
    P.continuous_q, P.small, fun z s hc hh hm => P.loop_mem hc (fun hq => hh _ (fun i j hne => ?_)
      fun i => ?_) hm⟩⟩
  · rw [phaseRadius, log_div (by positivity) (by norm_num), log_exp, abs_of_nonpos
      (by nlinarith [log_nonneg (by norm_num : (1 : ℝ) ≤ 8)]), Complex.norm_real, norm_div,
      norm_one, Real.norm_of_nonneg (by positivity), c_def, div_pow, mul_pow, sq_sqrt (by linarith),
      UpperHalfPlane.I_im]
    field_simp
    nlinarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
  · have := lat_sep hI (m := P.n z i) (n := P.n z j) fun h => hne (by rw [h])
    rw [Complex.dist_eq, ← sub_div, norm_div, ← Complex.dist_eq, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    gcongr
  · have : (c : ℂ) ≠ 0 := by exact_mod_cast (by linarith : c ≠ 0)
    have e (L : ℂ) : p i + ↑(1 / c) * (P.d z i - c * p i) - L / c = (P.d z i - L) / c := by
      push_cast
      field
    change dist (p i + ↑(1 / c) * (P.d z i - c * p i)) _ ≤ _
    have := Complex.dist_eq _ _ ▸ P.near z hq i
    rw [Complex.dist_eq, e, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith

/-! ## Budget arithmetic -/

structure CircleIntegralBound (f : Circle → ℝ) (B : ℝ) : Prop where
  cont : Continuous f
  le : ∫ z, f z ∂circleMeasure ≤ B

namespace CircleIntegralBound

variable {f g : Circle → ℝ}

theorem smaller (h : CircleIntegralBound f B) (cg : Continuous g) (le : ∀ z, g z ≤ f z) :
    CircleIntegralBound g B :=
  ⟨cg, (integral_mono (loop_integrable cg) (loop_integrable h.cont) le).trans h.le⟩

theorem const (a : ℝ) : CircleIntegralBound (fun _ => a) a :=
  ⟨continuous_const, by simp⟩

theorem add (h : CircleIntegralBound f B) (k : CircleIntegralBound g B') :
    CircleIntegralBound (fun z => f z + g z) (B + B') :=
  ⟨h.cont.add k.cont, by
    rw [integral_add (loop_integrable h.cont) (loop_integrable k.cont)]
    exact add_le_add h.le k.le⟩

theorem mul (h : CircleIntegralBound f B) {a : ℝ} (ha : 0 ≤ a) :
    CircleIntegralBound (fun z => a * f z) (a * B) :=
  ⟨continuous_const.mul h.cont, by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h.le ha⟩

/-- L² contraction. -/
theorem sq (h : CircleIntegralBound f B) (cg : Continuous g) (le : ∀ z, g z ^ 2 ≤ f z)
    {a : ℝ} (ha : 0 ≤ a) (bd : a ≤ ∫ z, g z ∂circleMeasure) :
    a ^ 2 ≤ B := by
  have low : CircleIntegralBound (fun z => 2 * a * g z + -(a^2)) B := by
    refine h.smaller (by fun_prop) fun z => le_trans ?_ (le z)
    nlinarith [sq_nonneg (g z - a)]
  have := low.le
  have cp : Continuous (fun z => 2 * a * g z) := by fun_prop
  rw [integral_add (loop_integrable cp) (integrable_const _),
    integral_const_mul, integral_const] at this
  simp only [probReal_univ, one_smul] at this
  nlinarith

theorem sq_center [MetricSpace X] [WSpace X] (h : CircleIntegralBound f B)
    (l : C(Circle, X)) (x : X) (le : ∀ z, dist (l z) x ^ 2 ≤ f z) :
    dist (wCenter l) x ^ 2 ≤ B :=
  h.sq (l.continuous.dist continuous_const) le dist_nonneg (wCenter_dist_le l x)

end CircleIntegralBound

theorem DiskPerturbation.integral_bound [Finite X] (s : DiskPerturbation X B) :
    CircleIntegralBound (fun z : Circle => meanSq (s.d z)) B :=
  ⟨s.continuous_boundaryMeanSq, s.budget⟩

theorem DiskPerturbation.add_integral_bound [Finite X] (s : DiskPerturbation X B) (p : X → ℂ) :
    CircleIntegralBound (fun z : Circle => meanSq (fun i => p i + s.d z i)) (2 * (meanSq p + B)) :=
  (((CircleIntegralBound.const (meanSq p)).add s.integral_bound).mul zero_le_two).smaller
    (continuous_meanSq fun i => continuous_const.add (s.cont i))
    (fun _ => meanSq_add _ _)

end OAI.NumberTheory.Transcendence.Schanuel.PhaseTest
end
end

end

section

/-!
# Decoding by analytic disks

A vector can be decoded at a state when the state belongs to every
geodesically convex set containing the readings that approximate the
vector in mean square. We allow an analytic perturbation on a disk and
take the center of the resulting loop of states. We prove stability under
products and existence with logarithmic bounds on length and squared distance.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.PhaseTest

open OAI.Analysis.FiniteMean

open Circuit CAT Real
open scoped Alphabet

variable {X Y S S' : Type}

/-! ## Entropy to refine a statistic -/

section Packing

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation

variable [Alphabet X]

theorem meanSq_unif (q : X → ℂ) :
    meanSq q = (unif X).avg (fun i => ‖q i‖ ^ 2) := by
  let := Fintype.ofFinite X
  rw [unif_eq, Law.avg_uniform, meanSq, tsum_fintype, Nat.card_eq_fintype_card]
  rfl

theorem meanSq_cmp (q d : X → ℂ) :
    meanSq d ≤ 2 * (meanSq q + meanSq (fun i => q i - d i)) := by
  simpa using meanSq_sub q (fun i => q i - d i)

variable {s : X → S} {d q : X → ℂ} {r R : ℝ}

theorem FiberSeparated.shannon_le (h : FiberSeparated s d r) (hr : 0 < r) (hR : 1 ≤ R) :
    shannon (fun i => (s i, d i)) ≤ shannon s +
      (2 * log R + 8 + 4 / (R^2 * r^2) * meanSq d) := by
  rw [meanSq_unif]
  exact H_fiberSeparated _ hr h hR

theorem FiberSeparated.shannon_le_of_near (h : FiberSeparated s d ((1/2) / R)) (hR : 1 ≤ R)
    (near : meanSq (fun i => q i - d i) ≤ 4) :
    shannon (fun i => (s i, d i)) ≤ shannon s +
      (2 * log R + 136 + 32 * meanSq q) := by
  refine (h.shannon_le (by positivity) hR).trans ?_
  have he : 4 / (R^2 * ((1/2)/R)^2) = 16 := by field_simp; norm_num
  rw [he]
  linarith [meanSq_cmp q d]

theorem FiberSeparated.resolve (h : FiberSeparated s d (1/2)) (hr : 0 < r) (hr1 : r ≤ 1)
    (near : meanSq (fun i => q i - d i) ≤ 4 * r^2) :
    ∃ (T : Type) (t : X → T) (p : X → ℂ), Refines t s ∧ Refines t p ∧
      (∀ i, ‖q i - p i‖ ≤ r) ∧ shannon t ≤ shannon s + (160 + 32 * meanSq q) := by
  let f i := q i - d i
  let g i := cell r (f i)
  let t i := ((s i, d i), g i)
  refine ⟨_, t, q ∘ Function.invFun t ∘ t, .trans .fst .fst,
    .of_comp (g := q ∘ Function.invFun t), ?_, ?_⟩
  · intro i
    let j := Function.invFun t (t i)
    have : t i = t j := (Function.invFun_eq ⟨i, rfl⟩).symm
    simp only [t, Prod.mk.injEq] at this
    have : dist (q i) (q j) < r := by
      simpa only [f, this.1.2, dist_sub_right] using cell_diam hr this.2
    exact (dist_eq_norm ..).symm.trans_le this.le
  · have gbd : shannon g ≤ 24 := by
      refine (H_cell (unif X) f r le_rfl).trans ?_
      rw [log_one, ← meanSq_unif]
      change meanSq f ≤ _ at near
      field_simp
      linarith
    refine (shannon_pair_le _ _).trans ?_
    have hd := FiberSeparated.shannon_le_of_near (s := s) (d := d) (q := q) (R := 1) (by rwa [div_one]) le_rfl
      (near.trans (by nlinarith))
    rw [log_one] at hd
    linarith

end Packing

/-! ## Decoding predicate -/

variable {A : StateSpace} [Alphabet X] [Alphabet Y]

/-- `x` lies in the geodesically convex hull of readings refining `s` and decoding
`q` up to mean square error `ρ`. -/
def Decodes (x : A X) (s : X → S) (q : X → ℂ) (ρ : ℝ) : Prop :=
  ∀ c : Set (A X), Geoconvex c →
  (∀ (T : Type) (t : X → T) (d : X → ℂ), Refines t s → Refines t d →
    meanSq (fun i => q i - d i) ≤ ρ → A.read t 1 ∈ c) →
    x ∈ c

/-- `x` is the center of a loop decoding `p` plus an analytic perturbation.
`B` bounds its mean square on the circle. The decoding error is at most `ρ` in mean square. -/
def DiskDecodable (x : A X) (s : X → S) (p : X → ℂ) (B ρ : ℝ) : Prop :=
  ∃ (v : DiskPerturbation X B) (u : C(Circle, A X)), x = wCenter u ∧
    ∀ z : Circle, Decodes (u z) s (fun i => p i + v.d z i) ρ

namespace DiskDecodable

variable {x : A X} {y : A Y} {s : X → S} {p : X → ℂ} {B ρ B' ρ' : ℝ}

theorem mem (h : DiskDecodable x s p B ρ) {c : Set (A X)} (gc : Geoconvex c) (wc : WClosed c)
    (r : ∀ (T : Type) (t : X → T), Refines t s → A.read t 1 ∈ c) :
    x ∈ c := by
  obtain ⟨_, u, rfl, hu⟩ := h
  exact wc u fun z => hu z c gc fun T t _ h _ _ => r T t h

theorem read (A : StateSpace) (h : Refines s p) :
    DiskDecodable (A.read s 1) s p 0 0 := by
  refine ⟨DiskPerturbation.zeroPerturbation X, .const _ _, (wCenter_const _).symm,
    fun _ _ _ g => g _ s p (.refl _) h ?_⟩
  simp [DiskPerturbation.zeroPerturbation, meanSq_zero]

theorem mono (h : DiskDecodable x s p B ρ) (b : B ≤ B') (r : ρ ≤ ρ') :
    DiskDecodable x s p B' ρ' := by
  obtain ⟨v, u, h, hu⟩ := h
  exact ⟨v.mono b, u, h, fun z c gc g => hu z c gc fun _ _ _ r₁ r₂ m =>
    g _ _ _ r₁ r₂ (m.trans r)⟩

theorem coarsen (h : DiskDecodable x s p B ρ) {s' : X → S'} (r : Refines s s') :
    DiskDecodable x s' p B ρ := by
  obtain ⟨v, u, h, hu⟩ := h
  exact ⟨v, u, h, fun z c gc g => hu z c gc fun _ _ _ r₁ r₂ =>
    g _ _ _ (r₁.trans r) r₂⟩

theorem scale (h : DiskDecodable x s p B ρ) (a : ℂ) :
    DiskDecodable x s (fun i => a * p i) (‖a‖^2 * B) (‖a‖^2 * ρ) := by
  obtain ⟨v, u, h, hu⟩ := h
  refine ⟨v.scale a, u, h, fun z c gc g => hu z c gc fun _ _ d r₁ r₂ m =>
    g _ _ (fun i => a * d i) r₁ (r₂.trans (.of_comp (g := (a * ·)))) ?_⟩
  simpa only [DiskPerturbation.scale, ← mul_add, ← mul_sub, meanSq_mul]
    using mul_le_mul_of_nonneg_left m (sq_nonneg ‖a‖)

private lemma preim {U V : Type*} [MetricSpace U] [MetricSpace V] [Space U] [Space V]
    {f : U → V} (hf : Isometry f) {c : Set V} (gc : Geoconvex c) :
    Geoconvex {u | f u ∈ c} := by
  intro u hu v hv t
  exact Set.mem_ofPred.mpr ((hf.map_chord u v t).symm ▸ gc hu hv t)

theorem reindex (h : DiskDecodable x s p B ρ) (e : X ≃ Y) :
    DiskDecodable (run e x) (s ∘ e.symm) (p ∘ e.symm) B ρ := by
  obtain ⟨v, u, rfl, hu⟩ := h
  have w := PreservesInterpolation.wMap_run (X := A) e
  refine ⟨v.equiv e.symm, ⟨_, w.continuous.comp u.continuous⟩, w.map u _ (fun _ => rfl),
    fun z c gc g => hu z _ (preim (isometry_run (X := A) e) gc) ?_⟩
  intro T t d r₁ r₂ m
  rw [Set.mem_ofPred, A.run_read _ _ zero_le_one]
  refine g _ _ _ (r₁.comp _) (r₂.comp _) ?_
  exact (meanSq_equiv e.symm _).trans_le m

theorem prod (h : DiskDecodable x s p B ρ) {s' : Y → S'} {p' : Y → ℂ} (h' : DiskDecodable y s' p' B' ρ') :
    DiskDecodable (x ⊠ y) (Prod.map s s') (fun i : X × Y => p i.1 + p' i.2) (B+B') (ρ+ρ') := by
  obtain ⟨v, u, rfl, hu⟩ := h
  obtain ⟨v', u', rfl, hu'⟩ := h'
  have w := PreservesInterpolation.wMap_pack (X := A) (A := X) (B := Y)
  refine ⟨v.prod v', ⟨_, w.continuous.comp (u.continuous.prodMk u'.continuous)⟩,
    w.map u u' _ (fun _ => rfl), fun z c gc g =>
      hu z _ (preim (isometry_pack_right (u' z)) gc) fun _ t d s₁ r₁ m =>
      hu' z _ (preim (isometry_pack_left (A.read t 1)) gc) fun _ t' d' s₂ r₂ m' =>
        Set.mem_ofPred.mpr ?_⟩
  let f i := p i + v.d z i - d i
  let f' i := p' i + v'.d z i - d' i
  rw [← A.read_pair _ _ zero_le_one]
  refine g _ _ (fun i => d i.1 + d' i.2 + (mean f' - mean (v'.d z))) ?_ ?_ ?_
  · intro i j e; exact Prod.ext (s₁ (congrArg Prod.fst e)) (s₂ (congrArg Prod.snd e))
  · intro i j e
    dsimp only
    rw [r₁ (congrArg Prod.fst e), r₂ (congrArg Prod.snd e)]
  · calc
      _ = meanSq (fun i : X × Y => f i.1 + (f' i.2 - mean f')) := by
        apply congrArg meanSq
        funext i
        dsimp only [DiskPerturbation.prod, DiskPerturbation.center, f, f']
        ring
      _ ≤ _ := by
        rw [meanSq_prod_add _ (mean_center f')]
        exact add_le_add m ((meanSq_center_le f').trans m')

end DiskDecodable

/-! ## Attainment -/

private theorem length_center (u : C(Circle, A X)) :
    A.length (wCenter u) = ∫ z, A.length (u z) ∂circleMeasure := by
  simp only [A.length_def, MeasureTheory.integral_neg,
    Line.bus_wCenter _ (fun _ => A.parallel (u _))]

theorem DiskDecodable.dist_sq {x : A X} {s : X → S} {p : X → ℂ} {B ρ}
    (h : DiskDecodable x s p B ρ) :
    dist x (A.read s 1) ^ 2 ≤ A.length x - shannon s := by
  refine h.mem (c := {x | dist x (A.read s 1) ^ 2 ≤ A.length x - shannon s}) ?_ ?_ ?_
  · intro a ha b hb t
    simp only [Set.mem_ofPred, dist_comm _ (A.read s 1), StateSpace.length_chord] at *
    have h₀ := t.prop.1
    have h₁ := sub_nonneg.mpr t.prop.2
    refine (cn a b t _).trans ((sub_le_self _ (by positivity)).trans ?_)
    linear_combination (1-(t:ℝ))*ha + (t:ℝ)*hb
  · intro u hu
    have l : CircleIntegralBound (fun z => A.length (u z)) (A.length (wCenter u)) :=
      ⟨by fun_prop, (length_center u).symm.le⟩
    simpa only [Set.mem_ofPred, sub_eq_add_neg] using
      (l.add (.const (-shannon s))).sq_center u (A.read s 1) hu
  · intro T t rt
    rw [Set.mem_ofPred, A.dist_read_of_refines rt zero_le_one, A.length_read t zero_le_one,
      one_pow, one_mul, one_mul]

theorem exists_diskDecodable (ell : DiskExit.Elliptic) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (A : StateSpace) {k R : ℝ}, 1 ≤ k → 1 ≤ R →
      ∀ {X S : Type} [Alphabet X] (s : X → S) (p : X → ℂ),
        ∃ x : A X, DiskDecodable x s p (C / R^2) ((phaseRadius k / R)^2) ∧
        A.length x ≤ shannon s + log k + 2 * log R + 137 + 64 * (meanSq p + C / R^2) := by
  obtain ⟨C, c, h⟩ := exists_latticeLoop.{0,1} ell
  refine ⟨C, c, ?_⟩
  intro A k R hk hR X S _ s p
  have w := width_nonneg X
  let ε := (4 * width X + 1)⁻¹
  have e : 0 < ε := by unfold ε; positivity
  obtain ⟨F⟩ := h hk hR e p
    (fun d => A.read (fun i => (s i, d i)) 1)
    (A.read (@id X) 1)
  refine ⟨wCenter F.loop, ⟨F.perturbation, F.loop, rfl, fun z c gc g =>
    F.mem z c gc (fun d _ near => g _ _ d .fst .snd (meanSq_le fun i =>
      (dist_eq_norm ..).symm.trans_le (near i))) fun _ =>
      g _ _ (fun i => p i + F.perturbation.d z i) .id .id ?_⟩, ?_⟩
  · simp only [sub_self, meanSq_zero]; exact sq_nonneg _
  rw [length_center]
  let b := shannon s + (2 * log (√k * R) + 136)
  have q : CircleIntegralBound F.q ε := ⟨F.cont, F.small⟩
  have a := ((CircleIntegralBound.const b).add ((F.perturbation.add_integral_bound p).mul (a := 32) (by norm_num))).add
    (q.mul (a := 4 * width X) (by positivity))
  refine ((a.smaller (A.continuous_length.comp F.loop.continuous) ?_).le).trans ?_
  swap
  · unfold b
    have e1 : 4 * width X * ε ≤ 1 := by unfold ε; field_simp; linarith
    rw [log_mul (by positivity) (by positivity), log_sqrt (by positivity)]
    linarith
  intro z
  have hc (B : ℝ) : Geoconvex {x : A X | A.length x ≤ B} := by
    intro a ha b hb t
    rw [Set.mem_ofPred, A.length_chord]
    exact (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr t.prop.2))
      (mul_le_mul_of_nonneg_left hb t.prop.1)).trans_eq (by ring)
  have r : 1 ≤ √k * R := one_le_mul_of_one_le_of_one_le (by simpa using sqrt_le_sqrt hk) hR
  refine F.mem z _ (hc _) ?_ ?_
  · intro d sep near
    rw [Set.mem_ofPred, A.length_read _ zero_le_one, one_mul]
    have t : phaseRadius k / R ≤ 1 :=
      (div_le_one (by positivity)).mpr ((phaseRadius_le_one hk).trans hR)
    rw [add_assoc (shannon s)]
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (F.nonneg z))
    refine FiberSeparated.shannon_le_of_near (fun i j _ => sep i j) r ?_
    refine (meanSq_le (C := 1) fun i =>
      (dist_eq_norm ..).symm.trans_le ((near i).trans t)).trans ?_
    norm_num
  · intro hz
    rw [Set.mem_ofPred, A.length_read _ zero_le_one, one_mul, shannon_id]
    have hb : 0 ≤ b := by unfold b; linarith [shannon_nonneg s, log_nonneg r]
    exact le_add_of_nonneg_of_le (add_nonneg hb (mul_nonneg (by positivity) (meanSq_nonneg _)))
      (by nlinarith only [w, hz])

end OAI.NumberTheory.Transcendence.Schanuel.PhaseTest
end
end

end

/-!
# Lattice corrections and the center of readings

A lattice code has separated corrections on each fiber of a reading.
The correction and the reading jointly determine a second statistic.
A conditional entropy estimate bounds the distance from the center of
the loop of readings to the state determined by that statistic.
-/

@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.PhaseTest

open OAI.Analysis.FiniteMean

open EllipticTwist CAT Real DiskExit
open scoped Alphabet UpperHalfPlane

variable {X Y S L : Type}

def latticeCorrection (τ : ℍ) (x : X → ℂ) (α : ℂ) (i : Y → X) (q₀ : Y → ℂ)
    (n : X → IntRow) (y : Y) : ℂ :=
  q₀ y + α * (lat τ (n (i y)) - x (i y))

structure LatticeCode [Alphabet Y] (τ : ℍ) (x : X → ℂ) (α : ℂ) (i : Y → X)
    (read : (X → IntRow) → Y → S) (step : Y → L) (q₀ : Y → ℂ) (D : ℝ) : Prop where
  packed (n : X → IntRow) : FiberSeparated (read n) (latticeCorrection τ x α i q₀ n) (1/2)
  refines (n : X → IntRow) : Refines (fun y => (read n y, latticeCorrection τ x α i q₀ n y)) step
  entropy (n : X → IntRow) : shannon (read n) ≤ shannon step + D

variable {τ : ℍ} {x : X → ℂ} {r B ε : ℝ}

def readCenter (A : StateSpace) [Alphabet Y] (P : SimultaneousExit X τ r x B ε)
    (read : (X → IntRow) → Y → S) : A Y :=
  wCenter (P.loop (fun n => A.read (read n) 1) (A.read (read 0) 1))

theorem readCenter_mem [Alphabet Y] {A : StateSpace} (P : SimultaneousExit X τ r x B ε)
    (read : (X → IntRow) → Y → S) {c : Set (A Y)}
    (gc : Geoconvex c) (wc : WClosed c) (g : ∀ n, A.read (read n) 1 ∈ c) :
    readCenter A P read ∈ c :=
  wc _ (fun _ => P.loop_mem gc (fun _ => g _) (fun _ => g _))

theorem CircleIntegralBound.sqrt {f : Circle → ℝ} (h : CircleIntegralBound f B) (nn : ∀ z, 0 ≤ f z) :
    CircleIntegralBound (fun z => √(f z)) (√B) :=
  ⟨h.cont.sqrt, le_sqrt_of_sq_le (h.sq h.cont.sqrt (fun z => (sq_sqrt (nn z)).le)
    (MeasureTheory.integral_nonneg fun _ => sqrt_nonneg _) le_rfl)⟩

variable [Alphabet Y] {D : ℝ}

/-- Step distance estimate by a joint refinement. -/
theorem dist_joint (A : StateSpace) {u : ℝ} {T : Type} {t : Y → T} {s : Y → S} {l : Y → L}
    (hs : Refines t s) (hl : Refines t l)
    (he : shannon s ≤ shannon l + D) (hu : shannon t ≤ shannon s + u) :
    dist (A.read s 1) (A.read l 1) ≤ √D + 2 * √u := by
  rw [show √D + 2 * √u = √u + (√D + √u) by ring]
  refine (dist_triangle _ (A.read t 1) _).trans (add_le_add (le_sqrt_of_sq_le ?_)
    ((le_sqrt_of_sq_le (y := D+u) ?_).trans (sqrt_le_iff.mpr ⟨by positivity, ?_⟩)))
  · rw [dist_comm, A.dist_read_of_refines hs zero_le_one]
    linarith
  · rw [A.dist_read_of_refines hl zero_le_one]
    linarith
  · have b (x : ℝ) : x ≤ √x ^ 2 := (sqrt_le_iff.mp le_rfl).2
    nlinarith [b D, b u, sqrt_nonneg D, sqrt_nonneg u]

variable {i : Y → X} {α : ℂ}

/-- Continuing queries along an exit. -/
def scaledPerturbation (P : SimultaneousExit X τ r x B ε) (α : ℂ) (i : Y → X) : DiskPerturbation Y (‖α‖^2 * B) :=
  let v : DiskPerturbation Y B :=
    ⟨fun z y => P.d z (i y) - x (i y), fun _ => (P.hol _).sub analyticOnNhd_const,
      fun _ => by rw [P.zero, sub_self],
      integral_meanSq_le _ (fun _ => (P.continuous_d _).sub continuous_const)
        (fun _ => P.moment _)⟩
  v.scale α

theorem scaledPerturbation_near (P : SimultaneousExit X τ r x B ε) (α : ℂ) (i : Y → X)
    (q₀ : Y → ℂ) {z : Circle} (hz : P.q z < 1) (y : Y) :
    ‖q₀ y + (scaledPerturbation P α i).d z y - latticeCorrection τ x α i q₀ (P.n z) y‖ ≤ ‖α‖ * 2 * r := by
  simp only [scaledPerturbation, DiskPerturbation.scale, latticeCorrection, add_sub_add_left_eq_sub, ← mul_sub,
    sub_sub_sub_cancel_right, norm_mul]
  rw [mul_assoc, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (P.near _ hz _).le (norm_nonneg _)

omit [Alphabet Y] in
theorem exit_error_nonneg (P : SimultaneousExit X τ r x B ε) : 0 ≤ ε :=
  (MeasureTheory.integral_nonneg P.nonneg).trans P.small

variable {q₀ : Y → ℂ} {read : (X → IntRow) → Y → S} {step : Y → L}

/-- Distance from the loop center to the comparison state at moment scale `M`. -/
theorem LatticeCode.step_bound (h : LatticeCode τ x α i read step q₀ D)
    (A : StateSpace) (P : SimultaneousExit X τ r x B ε) {M : ℝ} (hM : 1 ≤ M)
    (hα : ‖α‖ * 2 * r ≤ M) :
    dist (readCenter A P read) (A.read step 1) ≤
      √D + 2 * √(2 * log M + 8 + (32 / M^2) * (2 * (meanSq q₀ + ‖α‖^2 * B) + M^2) +
        4 * width Y * ε) := by
  let v := scaledPerturbation P α i
  let u := P.loop (fun n => A.read (read n) 1) (A.read (read 0) 1)
  have w := width_nonneg Y
  have q : CircleIntegralBound P.q ε := ⟨P.continuous_q, P.small⟩
  have b := ((CircleIntegralBound.const (2 * log M + 8)).add
    (((v.add_integral_bound q₀).add (.const (M^2))).mul (a := 32 / M^2) (by positivity))).add
      (q.mul (a := 4 * width Y) (by positivity))
  have ml := log_nonneg hM
  have c := (CircleIntegralBound.const (√D)).add ((b.sqrt (by
    intro z
    have := P.nonneg z
    have := meanSq_nonneg (fun y => q₀ y + v.d z y)
    positivity)).mul zero_le_two)
  refine (wCenter_dist_le u _).trans (c.smaller (by fun_prop) ?_).le
  intro z
  rw [← Metric.mem_closedBall]
  refine P.loop_mem (Geoconvex.closedBall _ _) ?_ ?_
  · intro hz
    let d := latticeCorrection τ x α i q₀ (P.n z)
    have m : meanSq d ≤ 2 * (meanSq (fun y => q₀ y + v.d z y) + M ^ 2) :=
      (meanSq_cmp _ _).trans (by
        gcongr
        exact meanSq_le fun y => (scaledPerturbation_near P α i q₀ hz y).trans hα)
    rw [Metric.mem_closedBall]
    refine dist_joint A .fst (h.refines _) (h.entropy _)
      (((h.packed _).shannon_le (by norm_num) hM).trans (add_le_add le_rfl ?_))
    have := P.nonneg z
    refine le_add_of_le_of_nonneg (add_le_add le_rfl ?_) (by positivity)
    exact (mul_le_mul_of_nonneg_left m (by positivity)).trans_eq (by ring)
  · intro hz
    rw [Metric.mem_closedBall]
    refine dist_joint A .id .id (h.entropy 0) ?_
    rw [shannon_id]
    have := meanSq_nonneg (fun y => q₀ y + v.d z y)
    exact le_add_of_nonneg_of_le (shannon_nonneg _)
      (le_add_of_nonneg_of_le (by positivity) (by nlinarith only [w, hz]))

private theorem root_relax {a b t : ℝ} (ht : 0 ≤ t) (h : a ≤ (t/2)^2 * b) :
    2 * √a ≤ t * √b :=
  (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) zero_le_two).trans_eq (by
    rw [sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
    ring)

theorem LatticeCode.rough (h : LatticeCode τ x α i read step q₀ D)
    (A : StateSpace) (P : SimultaneousExit X τ r x B ε)
    {M : ℝ} (hM : 1 ≤ M) (hα : ‖α‖ * 2 * r ≤ M)
    (hq : ∀ y, ‖q₀ y‖ ≤ M) (hB : ‖α‖^2 * B ≤ M^2) :
    dist (readCenter A P read) (A.read step 1) ≤
      √D + 32 * √(1 + log M + width Y * ε) := by
  refine (h.step_bound A P hM hα).trans (add_le_add le_rfl (root_relax (by norm_num) ?_))
  have : 32 / M ^ 2 * (2 * (meanSq q₀ + ‖α‖ ^ 2 * B) + M ^ 2) ≤ 160 := by
    field_simp
    linarith [meanSq_le hq]
  linarith [log_nonneg hM, mul_nonneg (width_nonneg Y) (exit_error_nonneg P)]

theorem LatticeCode.dist_le (h : LatticeCode τ x α i read step q₀ D)
    (A : StateSpace) (P : SimultaneousExit X τ r x B ε)
    (hα : ‖α‖ * 2 * r ≤ 1) (hq : ∀ y, ‖q₀ y‖ ≤ 9) :
    dist (readCenter A P read) (A.read step 1) ≤
      √D + 160 * √(1 + ‖α‖^2 * B + width Y * ε) := by
  refine (h.step_bound A P le_rfl hα).trans (add_le_add le_rfl (root_relax (by norm_num) ?_))
  rw [log_one]
  linarith [meanSq_le hq, (scaledPerturbation P α i).nonneg,
    mul_nonneg (width_nonneg Y) (exit_error_nonneg P)]

end OAI.NumberTheory.Transcendence.Schanuel.PhaseTest
end
end

end

/-!
# Phase estimate at the center of lattice readings

The conclusion bounds both the displacement from the comparison state
and the cost of a nearby phase vector.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.PhaseTest

open Real EllipticTwist DiskExit StateSpace
open scoped UpperHalfPlane

def CenterEstimate : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ K : ℝ, 1 ≤ K ∧
  ∀ {A : StateSpace} {k : ℝ} (T : MatrixAction A k C)
    {X Y S L : Type} [Alphabet Y] {τ : ℍ} {x : X → ℂ}
    {α : ℂ} {i : Y → X} {read : (X → IntRow) → Y → S} {step : Y → L}
    {q₀ : Y → ℂ} {D : ℝ},
    LatticeCode τ x α i read step q₀ D →
    ∀ {r B ε : ℝ} (P : SimultaneousExit X τ r x B ε),
    ‖α‖ * 2 * r ≤ exp (-4*k) →
    ∀ q : Y → ℂ, (∀ y, ‖q y‖ ≤ 8) → (∀ y, ‖q y - q₀ y‖ ≤ exp (-4*k)) →
    Lower 0 (readCenter A P read) ∧
    dist (readCenter A P read) (A.read step 1) ≤
      √D + K * √(1 + ‖α‖^2 * B + width Y * ε) ∧
    T.pay (readCenter A P read) q ≤ K * √(1 + ‖α‖^2 * B + width Y * ε)

end OAI.NumberTheory.Transcendence.Schanuel.PhaseTest
