/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Interpolation/Estimate.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Microstates.Maxwell
public import Azurite.Theory.Schanuel.Schanuel.Interpolation.Isometries
public import Azurite.Theory.Schanuel.Schanuel.Interpolation.Dilation
public import Azurite.Theory.Schanuel.Schanuel.Interpolation.Barrier

set_option linter.all false -- as in the upstream build

section

/-!
# Phase invariance of the orbit average

Unitary diagonalization reduces the phase action on copies of a graded string to a rotation of
the averaging circle on each copy.
-/

public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open OAI.Analysis.MatrixNorm

open Microstates CAT Matrix
open scoped Kronecker

local notation "Mat" I:max => Matrix I I ℂ

variable {d : ℕ}

section Phase

variable {α : Type} [Fintype α] [DecidableEq α]

open scoped Matrix.Norms.Operator in
theorem exp_rowBlockDiagonal {β : Type} [Fintype β] [DecidableEq β] (F : α → Mat β) :
    NormedSpace.exp (rowBlockDiagonal F) =
      rowBlockDiagonal (fun i => NormedSpace.exp (F i)) := by
  let e := Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodComm β α)
  exact (NormedSpace.map_exp e e.toLinearMap.continuous_of_finiteDimensional _).symm.trans
    (congrArg e ((Matrix.exp_blockDiagonal F).trans
      (congrArg _ (funext (Pi.coe_exp F)))))

private theorem exp_string (u : α → ℂ) (z : ℂ) :
    NormedSpace.exp (z • (diagonal u ⊗ₖ stem d)) =
      rowBlockDiagonal (fun i => vine d (z * u i)) := by
  simp only [vine_exp]
  rw [← exp_rowBlockDiagonal]
  congr 1
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.smul_apply, kroneckerMap_apply, diagonal_apply, rowBlockDiagonal_apply]
  split <;> simp [mul_assoc]

end Phase

variable (m : Microstates) [StateSpace.Facts] [Ready] [GLAction]

omit [Ready] [GLAction] in
theorem OrbitDisk.prod {α β : Type} [Finite α] [Finite β]
    {f : Circle → α → m.Pad β} {y : α → m.Pad β}
    (h : ∀ i, OrbitDisk (fun v => f v i) (y i)) :
    OrbitDisk (fun v => m.tensorRows (f v)) (m.tensorRows y) := by
  refine ⟨m.continuous_tensorRows (fun i => (h i).continuous), ?_⟩
  conv_rhs => rw [← funext (fun i => (h i).eqn)]
  exact (m.tensorRows_wCenter _ _ (fun _ => rfl)).symm

omit [StateSpace.Facts] [Ready] [GLAction] in
theorem vine_inv (d : ℕ) (z : ℂ) : InversePair (vine d z) (vine d z)⁻¹ :=
  .of_isUnit (vine_isUnit ..)

@[expose] section

/-- String orbit action. -/
def reel (d : ℕ) : IsometricOrbit (m.Pad (Fin d)) where
  act z := m.gl (vine d z)
  cont _ := continuous_iff_continuousAt.mpr fun _ =>
    m.tendsto_gl (vine_inv ..) ((vine_continuous d).tendsto _) tendsto_const_nhds
  iso _ := m.isometry_gl (vine_inv ..)
  walk _ := m.wMap_gl (vine_inv ..)
  rule z w x := by rw [vine_add, m.gl_mul (vine_inv ..) (vine_inv ..)]
  base x := by rw [vine_zero, m.gl_one]

variable {m}

/-- Parallel kinetics on α copies of the string. -/
def parallel (α : Type) [Finite α] (x : m.Pad (Fin d)) (δ : ℝ) (n : ℕ) :=
  m.tensorRows (fun _ : α => (reel m d).frame x δ n)

end

variable {m} {x : m.Pad (Fin d)} {α : Type} [Fintype α]

theorem frame_maxwell (hx : Maxwell x) (δ : ℝ) (n : ℕ) :
    Maxwell ((reel m d).frame x δ n) := by
  induction n with
  | zero => rw [IsometricOrbit.frame]; exact hx
  | succ n ih =>
    rw [IsometricOrbit.frame]
    exact Maxwell.wCenter fun _ => ih.gl (vine_inv ..)

theorem parallel_near {δ η r : ℝ} {n : ℕ}
    (h : (reel m d).Almost x r η) (hr : 0 < r) (hn : n * δ^2 ≤ r^2 / 16) :
    dist (parallel α x δ n) (m.tensorRows (fun _ => x)) ≤
      √(Fintype.card α) * (3*η) := by
  have e := congrArg Real.sqrt (m.dist_sq_power ((reel m d).frame x δ n) x α)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq dist_nonneg,
    Real.sqrt_sq dist_nonneg] at e
  exact e.le.trans (mul_le_mul_of_nonneg_left (h.slow hr hn) (by positivity))

variable [DecidableEq α]

private theorem diagonal_step (u : α → Circle) (δ : ℝ) (n : ℕ) :
    OrbitDisk (fun v => m.gl (NormedSpace.exp (((δ : ℂ)*v) •
        (diagonal (fun i => (u i : ℂ)) ⊗ₖ stem d))) (parallel α x δ n))
      (parallel α x δ (n+1)) := by
  apply (OrbitDisk.prod m (fun i => ((reel m d).update x δ n).rotate (u i))).congr
  intro v
  rw [exp_string, parallel, m.gl_tensorRows (fun _ => vine_inv ..)]
  simp only [mul_assoc, Circle.coe_mul]
  rfl

theorem parallel_step (hx : Maxwell x) {S : Mat α} (hs : Phase S) (δ : ℝ) (n : ℕ) :
    OrbitDisk (fun v => m.gl (NormedSpace.exp (((δ : ℂ)*v) • (S ⊗ₖ stem d))) (parallel α x δ n))
      (parallel α x δ (n+1)) := by
  obtain ⟨P,u,hS⟩ := hs
  have hP : InversePair P.val P.valᴴ := ⟨P.property.2,P.property.1⟩
  let J := P.val ⊗ₖ (1 : Mat (Fin d))
  have hJ : InversePair J _ := hP.kronecker .one
  have fixed (k : ℕ) : m.gl J (parallel α x δ k) = parallel α x δ k :=
    (frame_maxwell hx δ k).fixed hP
  have h := (diagonal_step (x := x) u δ n).map (m.wMap_gl hJ)
  rw [fixed] at h
  apply h.congr
  intro v
  conv_rhs => rw [← fixed n]
  rw [← m.gl_mul hJ (.of_isUnit (Matrix.isUnit_exp _)),
    ← m.gl_mul (.of_isUnit (Matrix.isUnit_exp _)) hJ, through_exp]
  unfold J
  rw [Matrix.smul_mul, Matrix.mul_smul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    mul_one, one_mul, hS, mul_assoc, P.property.1, mul_one]

end OAI.NumberTheory.Transcendence.Schanuel.Interpolation
end
end

end

/-!
# Interpolation along a horizontal disk

A simultaneous walk in the parameter disk and the space of frames bounds the matching penalty at
a point where the frame equals the identity.
-/

public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open OAI.Analysis.MatrixNorm

open Microstates CAT Matrix Metric MeasureTheory
open scoped Kronecker Matrix.Norms.Frobenius

/-- A W-submean penalty on a pair of points. -/
structure Penalty {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [WSpace X] [WSpace Y] (P : X → Y → ℝ) : Prop where
  nonneg (x y) : 0 ≤ P x y
  lip (x y x' y') : P x y ≤ P x' y' + dist x x' + dist y y'
  continuous : Continuous (Function.uncurry P)
  submean {x y f g} : OrbitDisk f x → OrbitDisk g y →
    P x y ≤ ∫ z, P (f z) (g z) ∂circleMeasure

local notation "Mat" I:max => Matrix I I ℂ
local notation "D" => closedBall (0 : ℂ) 1

variable {α : Type} [Fintype α] [DecidableEq α] {d : ℕ}

@[expose] def Close (H : Mat α) : Prop := ‖H - 1‖ ≤ 1/2

theorem compact_close : IsCompact {H : Mat α | Close H} := by
  simpa only [closedBall, dist_eq_norm, Close] using!
    isCompact_closedBall (1 : Mat α) (1/2)

theorem Close.one : Close (1 : Mat α) := by simp [Close]

theorem Close.inv {H : Mat α} (h : Close H) : InversePair H H⁻¹ :=
  .of_isUnit (halfUnit h)

theorem Linked.close {p : α → Fin d} {U H} (l : Linked p U H) (h : Close U) :
    Close H := l.smaller.trans h

variable [StateSpace.Facts] [Ready] [GLAction] {m : Microstates}

private theorem edge {Y : ℂ → m.Pad α} {g : ℂ → Mat α}
    {v : m.Pad α}
    (cg : ContinuousOn g D) (cy : ContinuousOn Y D)
    (matchUp : ∀ z : Circle, Y z = m.gl (g z) v) :
    ∃ s : ℝ, 0 < s ∧ ∀ z ∈ D, ∀ H, Close H → 1 - s ≤ ‖z‖ →
      ‖H - g z‖ ≤ s → dist (Y z) (m.gl H v) ≤ 1 := by
  let S := D ×ˢ {H : Mat α | Close H}
  let ok (p : ℂ × Mat α) := max (1 - ‖p.1‖) ‖p.2 - g p.1‖
  let err (p : ℂ × Mat α) := dist (Y p.1) (m.gl p.2 v)
  have k : IsCompact S := (isCompact_closedBall ..).prod compact_close
  have cok : ContinuousOn ok S :=
    (continuousOn_const.sub continuousOn_fst.norm).sup
      (continuousOn_snd.sub (cg.comp continuousOn_fst (fun _ h => And.left h))).norm
  have ce : ContinuousOn err S := fun p hp =>
    ((cy.comp continuousOn_fst (fun _ h => And.left h)) p hp).dist
      (m.tendsto_gl (Close.inv hp.2) (continuousOn_snd p hp) tendsto_const_nhds)
  have pos (p) (hp : p ∈ S) : 0 < max (ok p) (1 - err p) := by
    rcases lt_or_ge 0 (ok p) with h | h
    · exact lt_max_of_lt_left h
    obtain ⟨he,hg⟩ := max_le_iff.mp h
    have h1 : ‖p.1‖ = 1 := le_antisymm (by simpa using hp.1) (by linarith)
    have hy : Y p.1 = m.gl (g p.1) v := matchUp ⟨_,mem_sphere_zero_iff_norm.mpr h1⟩
    unfold err
    rw [hy, sub_eq_zero.mp (norm_le_zero_iff.mp hg), dist_self]
    exact lt_max_of_lt_right (by norm_num)
  obtain ⟨s,hs,h⟩ := k.exists_forall_le'
    (cok.sup (continuousOn_const.sub ce)) pos
  refine ⟨s/2,half_pos hs, fun z hz H hH a b => ?_⟩
  have lt : ok (z,H) < s :=
    lt_of_le_of_lt (max_le (by linarith) b) (half_lt_self hs)
  have he := (le_max_iff.mp (h (z,H) ⟨hz,hH⟩)).resolve_left lt.not_ge
  change s ≤ 1 - dist (Y z) (m.gl H v) at he
  linarith

omit [StateSpace.Facts] [Ready] [GLAction] in
open scoped Matrix.Norms.Operator in
theorem Route.continuousOn {p : α → Fin d} {ε g} (hg : Route p ε g) : ContinuousOn g D :=
  hg.horiz.hol.continuousOn

/-- Quantitative interpolation test.
`B`: marker radius of the orbit of v.
`ρ`: penalty error on linked frames.
`η`: string interpolation error.
All at native pad scale. -/
theorem fare (p : α → Fin d) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {m : Microstates} {x : m.Pad (Fin d)} {v : m.Pad α}
        {P : m.Pad (α × Fin d) → m.Pad α → ℝ}
        {ε η ρ B : ℝ} {g : ℂ → Mat α} {Y : ℂ → m.Pad α},
      Maxwell x →
      (reel m d).Almost x (4*√ε) η →
      Penalty P →
      (∀ H, Close H → dist (m.gl H v) v ≤ B) →
      (∀ U H, Close U → Linked p U H →
        P (m.gl U (m.tensorRows (fun _ => x))) (m.gl H v) ≤ ρ) →
      Route p ε g →
      WHolo Y D →
      (∀ z : Circle, Y z = m.gl (g z) v) →
      ∀ z ∈ D, g z = 1 →
        P (m.tensorRows (fun _ => x)) (Y z) ≤
          ρ + (6 * √(Fintype.card α)) * η + 1 + K * (ε * B) := by
  obtain ⟨K,hK,h⟩ := barrier p
  refine ⟨2*K, by positivity, ?_⟩
  intro m x v P ε η ρ B g Y hx almost hP marker link route hol rim z hz one
  obtain ⟨s,hs,bdry⟩ := edge route.continuousOn hol.continuousOn rim
  obtain ⟨N,δ,_,budget,run⟩ := h route hs
  have he := route.pos
  have hB := dist_nonneg.trans (marker _ Close.one)
  have near (n : ℕ) (hn : n ≤ N) :
      dist (parallel α x δ n) (m.tensorRows (fun _ => x)) ≤
        √(Fintype.card α) * (3*η) := by
    apply parallel_near almost (by positivity)
    rw [mul_pow, Real.sq_sqrt he.le]
    exact le_trans (by gcongr : _ ≤ (N:ℝ) * δ^2) (by linarith)
  let e (n : ℕ) (z : ℂ) (U : Mat (α × Fin d)) :=
    P (m.gl U (parallel α x δ n)) (Y z)
  have crude (n : ℕ) (hn : n ≤ N) {z U H} (safe : Safe p z U H) :
      e n z U ≤ ρ + √(Fintype.card α) * (3*η) + dist (Y z) (m.gl H v) := by
    refine (hP.lip _ _ _ _).trans
      (add_le_add (add_le_add (link U H safe.half safe.link) ?_) le_rfl)
    rw [m.dist_gl (Close.inv safe.half)]
    exact near n hn
  have toll : Toll p g s (2*B) (ρ + √(Fintype.card α) * (3*η) + 1) N δ e := by
    constructor
    · intro n z U H hn safe
      have yz : dist (Y z) v ≤ B := by
        apply (hol.psh_dist (.const v _)).le_const_closedBall one_pos _ z safe.param
        intro z hz
        exact (congrArg (dist · v) (rim ⟨z,hz⟩)).le.trans
          (marker _ ((route.near _ (sphere_subset_closedBall hz)).trans route.lim))
      refine (crude n hn safe).trans ?_
      linarith only [yz, marker H (safe.link.close safe.half),
        dist_triangle (Y z) v (m.gl H v), dist_comm v (m.gl H v)]
    · intro n z U H hn safe h1 h2
      exact (crude n hn safe).trans
        (add_le_add le_rfl (bdry _ safe.param _ (safe.link.close safe.half) h1 h2))
    · intro z U H safe q map S phase n
      have iu := Close.inv safe.half
      have Xstep := (parallel_step hx phase δ n).map (m.wMap_gl iu)
      simp only [← m.gl_mul iu (.of_isUnit (Matrix.isUnit_exp _))] at Xstep
      have Ystep := OrbitDisk.affine hol map
      exact ⟨loop_integrable
          (hP.continuous.comp (Xstep.continuous.prodMk Ystep.continuous)),
        hP.submean Xstep Ystep⟩
  have fin := run (by positivity) toll z hz one
  unfold e at fin
  rw [m.gl_one] at fin
  refine (hP.lip _ _ (parallel α x δ N) (Y z)).trans ?_
  rw [dist_self, dist_comm]
  linarith only [fin, near N le_rfl]

end OAI.NumberTheory.Transcendence.Schanuel.Interpolation
