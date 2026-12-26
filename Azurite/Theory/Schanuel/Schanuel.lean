/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Microstates.Swap
import Azurite.Theory.Schanuel.Schanuel.Growth.SquaredDistance
public import Azurite.Theory.Schanuel.Schanuel.FullRegister.Pairing
public import Azurite.Theory.Schanuel.Schanuel.FullRegister.Action
public import Azurite.Theory.Schanuel.Schanuel.Register.RoundingLaws
import Azurite.Theory.Schanuel.Schanuel.Register.Pairing
import Azurite.Theory.Schanuel.Schanuel.Register.BasisChange
public import Azurite.Theory.Schanuel.Schanuel.ModeTests.Innovations
import Azurite.Theory.Schanuel.Schanuel.ModeTests.Evaluation
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Complement
public import Azurite.Theory.Schanuel.Schanuel.Presentation.SmallSpan
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Operations
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Uniformity
import Azurite.Theory.Schanuel.Schanuel.Presentation.Holomorphic
public import Azurite.Theory.Schanuel.Schanuel.PhaseTest.Attainment
public import Azurite.Theory.Schanuel.Schanuel.PhaseTest.CenterBound
public import Azurite.Theory.Schanuel.Schanuel.MatrixAction.LocalBound
import Azurite.Theory.Schanuel.Schanuel.MatrixAction.Grading
import Azurite.Theory.Schanuel.PadicLogarithms.Theorems
import Azurite.Theory.Schanuel.Proofs.CurvePeriodFoundations
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Algebra.Rat
import Azurite.Theory.Schanuel.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Azurite.Theory.Schanuel.Shared.TatePeriod
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Azurite.Theory.Schanuel.Curves.Integrals.Comparison
import Azurite.Theory.Schanuel.Curves.Paths.GalMatrix
import Azurite.Theory.Schanuel.Torsion.ZHat
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.GroupTheory.Index
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Order.Filter.Curry
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Substitution
import Azurite.Theory.Schanuel.Proofs.ExponentialPi
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.GroupTheory.Commensurable
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.HurwitzZeta
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Topology.Algebra.Monoid.FunOnFinite
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.SeparatedMap
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Azurite.Theory.Schanuel.Schanuel.Statement
public import Azurite.Theory.Schanuel.Schanuel.WeightCut.Basic
public import Azurite.Theory.Schanuel.Schanuel.Calibration.Correspondence
public import Azurite.Theory.Schanuel.Schanuel.Calibration.Existence
public import Azurite.Theory.Schanuel.Schanuel.Pairing.Criterion
public import Azurite.Theory.Schanuel.Schanuel.TensorHeight.Obstruction
public import Azurite.Theory.Schanuel.Schanuel.Leakage.Calibration
public import Azurite.Theory.Schanuel.Schanuel.Cube.Basic
public import Azurite.Theory.Schanuel.Schanuel.Broadcast.Readout
public import Azurite.Theory.Schanuel.Schanuel.EllipticReturn.Stability
public import Azurite.Theory.Schanuel.Schanuel.EllipticReturn.Uniformity
public import Azurite.Theory.Schanuel.Schanuel.EllipticReturn.Seed
public import Azurite.Theory.Schanuel.Schanuel.EllipticReturn.Disk
public import Azurite.Theory.Schanuel.Schanuel.Specialization.Measurements
public import Azurite.Theory.Schanuel.Schanuel.JetBound.Profile
public import Azurite.Theory.Schanuel.Schanuel.MomentPacking.Bound
public import Azurite.Theory.Schanuel.Schanuel.Places.Packet
public import Azurite.Theory.Schanuel.Schanuel.Interpolation.Horizontal
public import Azurite.Theory.Schanuel.Schanuel.VolumeComparison.Deviation
public import Azurite.Theory.Schanuel.Schanuel.PathCalibration.Sampling
public import Azurite.Theory.Schanuel.Schanuel.BackwardExtension.Sequence
public import Azurite.Theory.Schanuel.Schanuel.Orbit.Separation
public import Azurite.Theory.Schanuel.Schanuel.Orbit.Estimates
public import Azurite.Theory.Schanuel.Schanuel.Microstates.Lifting
public import Azurite.Theory.Schanuel.Schanuel.PathTransport.Approximation
public import Azurite.Theory.Schanuel.Schanuel.Flags.Moment
public import Azurite.Theory.Schanuel.Schanuel.PathProfiles.SiteStates
public import Azurite.Theory.Schanuel.Schanuel.ScalarTest.Activation
public import Azurite.Theory.Schanuel.Schanuel.ScalarTest.Lifting
public import Azurite.Theory.Schanuel.Schanuel.DigitPhase.Decoding
public import Azurite.Theory.Schanuel.Schanuel.Return.Bounds
public import Azurite.Theory.Schanuel.Schanuel.GridData.Basic
public import Azurite.Theory.Schanuel.Schanuel.GHZ.MeanAgreement
public import Azurite.Theory.Schanuel.Schanuel.MatrixAction.Realization
public import Azurite.Theory.Schanuel.Schanuel.EllipticTwist.Comparison
public import Azurite.Theory.Schanuel.Schanuel.DiskReturn.Puncture
public import Azurite.Theory.Schanuel.Schanuel.Winding.Center
public import Azurite.Theory.Schanuel.Schanuel.Window.Support
public import Azurite.Theory.Schanuel.Schanuel.Cylinder.UniformRule
public import Azurite.Theory.Schanuel.Schanuel.Cylinder.Holomorphic
public import Azurite.Theory.Schanuel.Schanuel.Leakage.CauchyBound
public import Azurite.Theory.Schanuel.Schanuel.GHZ.GaugeExistence
import Azurite.Theory.Schanuel.Schanuel.Meromorphic.Approximation
import Azurite.Theory.Schanuel.Schanuel.Meromorphic.Heights
import Azurite.Theory.Schanuel.Schanuel.Approximation.Construction
import Azurite.Theory.Schanuel.Schanuel.Reduction
import Azurite.Theory.Schanuel.Schanuel.Cylinder.Diagonal
import Azurite.Theory.Schanuel.Schanuel.WeightCut.Gap
import Azurite.Theory.Schanuel.Schanuel.TensorPrice.Square
import Azurite.Theory.Schanuel.Schanuel.Calibration.Construction
import Azurite.Theory.Schanuel.Schanuel.Pairing.Detection
import Azurite.Theory.Schanuel.Schanuel.Circuit.Stabilization
import Azurite.Theory.Schanuel.Schanuel.Presentation.LatticeLaws
import Azurite.Theory.Schanuel.Schanuel.Presentation.TotalVolume
import Azurite.Theory.Schanuel.Schanuel.TensorHeight.Existence
import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.Bridge
import Azurite.Theory.Schanuel.Schanuel.Leakage.DiskCharts
import Azurite.Theory.Schanuel.Schanuel.Cube.Amplification
import Azurite.Theory.Schanuel.Schanuel.StateSpace.Separation
import Azurite.Theory.Schanuel.Schanuel.Register.RoundingBounds
import Azurite.Theory.Schanuel.Schanuel.Disk.Interpolation
import Azurite.Theory.Schanuel.Schanuel.EllipticReturn.HalfPeriod
import Azurite.Theory.Schanuel.Schanuel.EllipticReturn.Transport
import Azurite.Theory.Schanuel.Schanuel.EllipticReturn.UniformBounds
import Azurite.Theory.Schanuel.Schanuel.EllipticReturn.Limit
import Azurite.Theory.Schanuel.Schanuel.EllipticReturn.Existence
import Azurite.Theory.Schanuel.Schanuel.ExteriorCost.Occupation
import Azurite.Theory.Schanuel.Schanuel.Specialization.Contradiction
import Azurite.Theory.Schanuel.Schanuel.Specialization.Existence
import Azurite.Theory.Schanuel.Schanuel.MovingFlags.Existence
import Azurite.Theory.Schanuel.Schanuel.JetBound.DegreeSum
import Azurite.Theory.Schanuel.Schanuel.MomentPacking.Packing
import Azurite.Theory.Schanuel.Schanuel.Places.Existence
import Azurite.Theory.Schanuel.Schanuel.Places.Mass
import Azurite.Theory.Schanuel.Schanuel.Interpolation.Extension
import Azurite.Theory.Schanuel.Schanuel.VolumeComparison.Concentration
import Azurite.Theory.Schanuel.Schanuel.PathCalibration.Estimate
import Azurite.Theory.Schanuel.Schanuel.BackwardExtension.Existence
import Azurite.Theory.Schanuel.Schanuel.Orbit.Comparison
import Azurite.Theory.Schanuel.Schanuel.Orbit.Lehmer
import Azurite.Theory.Schanuel.Schanuel.Microstates.Existence
import Azurite.Theory.Schanuel.Schanuel.Microstates.Truncation
import Azurite.Theory.Schanuel.Schanuel.PathTransport.Loops
import Azurite.Theory.Schanuel.Schanuel.PathTransport.Labeling
import Azurite.Theory.Schanuel.Schanuel.Flags.Generation
import Azurite.Theory.Schanuel.Schanuel.PathProfiles.Synchronization
import Azurite.Theory.Schanuel.Schanuel.GridAction.Linear
import Azurite.Theory.Schanuel.Schanuel.Holonomy.Rigidity
import Azurite.Theory.Schanuel.Schanuel.ScalarTest.Bounds
import Azurite.Theory.Schanuel.Schanuel.Recenter.Construction
import Azurite.Theory.Schanuel.Schanuel.DiskDiagram.Center
import Azurite.Theory.Schanuel.Schanuel.Return.Invariance
import Azurite.Theory.Schanuel.Schanuel.PolynomialGap.Index
import Azurite.Theory.Schanuel.Schanuel.GridData.Interpolation
import Azurite.Theory.Schanuel.Schanuel.Swap.Recovery
import Azurite.Theory.Schanuel.Schanuel.MatrixAction.Holomorphic
import Azurite.Theory.Schanuel.Schanuel.MatrixAction.Continuity
import Azurite.Theory.Schanuel.Schanuel.EllipticTwist.Kronecker
import Azurite.Theory.Schanuel.Schanuel.EllipticTwist.Blocks
import Azurite.Theory.Schanuel.Schanuel.DiskReturn.Path
import Azurite.Theory.Schanuel.Schanuel.DiskReturn.Stopping
import Azurite.Theory.Schanuel.Schanuel.Winding.Recovery
import Azurite.Theory.Schanuel.Schanuel.Window.ModeTail
import Azurite.Theory.Schanuel.Schanuel.Cylinder.Uniformity
import Azurite.Theory.Schanuel.Schanuel.Cylinder.Transport
import Azurite.Theory.Schanuel.Schanuel.Presentation.Action
import Azurite.Theory.Schanuel.Schanuel.Presentation.Interchange
import Azurite.Theory.Schanuel.Schanuel.Leakage.Return
import Azurite.Theory.Schanuel.Schanuel.Leakage.Composition
import Azurite.Theory.Schanuel.Schanuel.Broadcast.BlockActions
import Azurite.Theory.Schanuel.Schanuel.Compression.Readout
import Azurite.Theory.Schanuel.Schanuel.GHZ.Gauge
import Azurite.Theory.Schanuel.Schanuel.GHZ.Apartments
import Azurite.Theory.Schanuel.Schanuel.GHZ.Displacement
import Azurite.Theory.Schanuel.Schanuel.GHZ.AxialTests
import Azurite.Theory.Schanuel.Schanuel.GHZ.Selection
import Azurite.Theory.Schanuel.Arith.Geometry.Transference
import Azurite.Theory.Schanuel.Curves.Taylor.SpectralProof
import Azurite.Theory.Schanuel.MixedTate.Elliptic.WeightedProof
import Azurite.Theory.Schanuel.MixedTate.Obstruction.RelayFinal
import Azurite.Theory.Schanuel.Tensor.WireGeometry.Crossing
public import Azurite.Theory.Schanuel.Schanuel.PhaseTest.Bounds

set_option linter.all false -- as in the upstream build

section

/-!
# Pairing under a linear action

Finite shear bounds in both directions control the distance between
representatives after a change of coordinates.
-/

@[expose] public noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open OAI.Analysis.MatrixNorm

open Growth MovingFlags Matrix Filter

theorem Microstates.RepDistance.of_estimates : RepDistance where
  close ha := ((LimitState.represents _).sq_eq ha).trans (LimitState.sq_self _)

namespace FullRegister

variable [StateSpace.Facts] {ι α β : Type} [Fintype α] [Fintype β] {M : DigitScale ι}

/-- Finite-width macro estimate, one-way. -/
def SmallShear (g : ι → Matrix β α ℂ) (x : FullRegister M α) (y : FullRegister M β) : Prop :=
  ∀ n : ι → ℕ, M.N ≤ n →
    M.toScale.Negligible fun i => StateSpace.displacement (ComplexDigits.round (g i)ᵀ)
      ((M.microstates i).grow (y.rep i) (n i)) ((M.microstates i).grow (x.rep i) (n i))

variable [Microstates.Ready] [Microstates.GLAction] [DecidableEq α] [DecidableEq β]
variable {g : ι → Matrix β α ℂ} {h : ι → Matrix α β ℂ}
variable {x : FullRegister M α} {y : FullRegister M β} {z : M.Micro α} {w : M.Micro β}

theorem SmallShear.negligible_shearDist (hh : SmallShear g x y) (hx : Pairs x z) (hy : Pairs y w) :
    M.toScale.Negligible fun i => (M.microstates i).shearDist (g i) (z i) (w i) := by
  obtain ⟨b, hb, h⟩ := Scale.negligible_uniform (.of_forall M.weight_pos)
    (fun i (n : Set.Ici (M.N i)) => StateSpace.displacement (ComplexDigits.round (g i)ᵀ)
      ((M.microstates i).grow (y.rep i) n) ((M.microstates i).grow (x.rep i) n))
    (fun n => hh (fun i => (n i).val) (fun i => (n i).2))
  apply (hb.add ((hx.negligible.add hy.negligible).const_mul 2)).mono (fun i => Microstates.shearDist_nonneg ..)
  filter_upwards [h] with i hi
  apply (M.microstates i).shearDist_le (a := x.rep i) (b := y.rep i)
  filter_upwards [Microstates.eventually_large (M.N i)] with n hn
  exact (le_abs_self _).trans (hi ⟨n, hn⟩)

/-- Send a partner through GL, using two-way finite shear estimates. -/
theorem Pairs.of_smallShear [Microstates.RepDistance] (hx : Pairs x z)
    (hy : LimitState.Band 0 1 y)
    (he : InversePair (matrixGerm M.U g) (matrixGerm M.U h))
    (hf : SmallShear g x y) (hb : SmallShear h y x) :
    Pairs y (fun i => (M.microstates i).gl (g i) (z i)) := by
  obtain ⟨w, hw⟩ := exists_pairs hy
  apply hw.of_negligible
  apply Scale.Negligible.symm
  apply (((hf.negligible_shearDist hx hw).const_mul 2).add (hb.negligible_shearDist hw hx)).bound_dist
  have r := he.right
  have l := he.left
  rw [← matrixGerm_mul, ← matrixGerm_one, matrixGerm_eq] at r l
  filter_upwards [r, l] with i ri li
  exact Microstates.dist_gl_le_shearDist _ ⟨ri, li⟩ _ _

end FullRegister

end OAI.NumberTheory.Transcendence.Schanuel
end

end

section

/-!
# GL pairing via stretch and signed swap

Putting together the micro and macro sides of the pairing argument.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace Microstates

open MovingFlags FullRegister

theorem Paired.of_estimates [DigitScale.Facts] [RepDistance] [GLAction] : Paired := by
  constructor
  · intro _ _ ι α β _ _ _ _ M x z g h hx hb he
    obtain ⟨f, rfl⟩ := matrixGerm_surjective M.U h
    have hy := Register.band_push (matrixGerm M.U g) hb
    exact hx.of_smallShear hy he.toInversePair
      (stretch_small hb hy g he.fwd (Register.arrow_push ..))
      (stretch_small hy hb f he.bwd (Register.arrow_push_inv he hb.lower))
  · intro _ _ ι α β _ _ _ _ M x z g h hx hb he
    obtain ⟨f, rfl⟩ := matrixGerm_surjective M.U h
    have hy := hb.turn he
    exact hx.of_smallShear hy.band he.toInversePair
      (stretch_wide hb hy g he.fwd (arrow_turn ..))
      (stretch_wide hy hb f he.bwd (arrow_turn_inv he hb))

end Microstates

end OAI.NumberTheory.Transcendence.Schanuel
end

end

section

/-! # Proof of packet comparison (§K5)
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Calibration Presentation Window Filter ShiftedLattice

public theorem Law.of_estimates [HasInterchange] : Law := by
  constructor
  intro p _ _ f w X r P m _ _ j hf hX hr hp hm x y hx hy M h s s'

  have tune (z : On f (Modes X (full P m))) (hz : ModeExpr f w X r (full P m) z) :
      Tuned f (Modes X (full P m)).dim _ (DistanceTest.slot X r P m j) (innovation j z) := by
    refine (hz.tuned hr).slot X r P m j _ (fun i _ =>
      (scan_peer (P (f.n i)) (m (f.n i)) (X.post p (f.n i))).fits) ?_
    intro i s t
    unfold innovation
    rw [← Cell.val_shift, ← Cell.val_shift, ← scan_shift, scan_val]
    rfl

  refine Tuned.distance (Signal.slot X P m hf hX hp hm)
    (tune x hx) (tune y hy) (M := M) ?_ s s'
  exact h.mono fun i hi t => (scan_flag (W := f.env i t) (m := m (f.n i))
    (X := X.post p (f.n i))).strip (hi t) (j (f.n i))

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests
end

end

section

/-!
# Uniformity on fresh small resources
-/

@[expose] public noncomputable section

open Function Filter OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open TensorBound
open TensorBound.Cross (led trail)
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {a : ℝ}

namespace TensorBound

def breeze (m : PortLayout) (h : ℝ) := (far m h - h) * Real.log (Fintype.card m.port)

lemma tends_breeze (m : PortLayout) : Tendsto (breeze m) atTop (𝓝 0) := by
  unfold breeze
  simpa using (tends_far m).mul_const (Real.log (Fintype.card m.port))

lemma sheetTransport_small (g : Gen X) {d : ℝ}
    (s : g.Shade a d) (k : OrthonormalRows g.mat) (b : VolumeData)
    {h : ℝ} (hp : 0 < h) (hc : breeze g.portLayout h ≤ b.t) :
    (Fintype.card X : ℝ) * g.fee b h ≤
      g.total b + 9 * d * (a + g.portLayout.rad + b.t) := by
  obtain ⟨Y,_,l,t,n,rfl⟩ := s.expand k
  have c : (far l.portLayout h - h) * Real.log (Fintype.card (X ⊕ Y)) ≤ b.t := by
    rcases isEmpty_or_nonempty (X ⊕ Y) with _|_
    · rw [Fintype.card_eq_zero,Nat.cast_zero,Real.log_zero,mul_zero]; exact b.tpos.le
    exact (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (Nat.cast_le.mpr l.surj.card_le))
      (sub_nonneg.mpr (le_far ..))).trans hc
  apply (t.led_fee_le b hp).trans
  have tw := (abs_le.mp (t.complements b)).1
  change _ ≤ (led l).total b + 9 * d * (a + l.portLayout.rad + b.t)

  have hd := add_nonneg t.nonneg l.portLayout.rad_nonneg
  linarith only [tw, mul_le_mul_of_nonneg_right n (add_nonneg hd b.tpos.le),
    mul_le_mul_of_nonneg_left (c.trans (le_add_of_nonneg_left hd))
      (Nat.cast_nonneg (Fintype.card (X ⊕ Y)))]
end TensorBound
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end

end

section

/-!
# Hub uniformity also on wet generators
-/

@[expose] public noncomputable section

open Function Filter OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Topology Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace TensorBound

theorem Uniform.of_estimates : Uniform := by
  intro m X _ _ t K ht
  filter_upwards [Gen.uniform_glide X m (t*K) ht, eventually_gt_atTop 0,
    (tends_breeze m).eventually (gt_mem_nhds ht)] with h hu hp hc b et g em s hs a d hg
  subst m
  subst t
  have dry := sheetTransport_small (g.dry s) (hg.shade.stave s)
    (fresh_iff.mpr s.right_mul) b hp (le_of_lt hc)
  rw [Gen.total] at dry ⊢
  change _ ≤ _ + 9 * d * (a + g.portLayout.rad + b.t) at dry
  have wet := mul_le_mul_of_nonneg_left (abs_le.mp (hu b g rfl s (by
    intro i
    rw [abs_mul,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (hs i) ht.le))).2 (Nat.cast_nonneg (Fintype.card X))
  rw [g.vol_dry s]
  linarith only [dry,wet, mul_le_mul_of_nonneg_right hg.card ht.le,
    mul_nonneg hg.size_nonneg ht.le,
    mul_nonneg hg.size_nonneg (add_nonneg hg.err_nonneg g.portLayout.rad_nonneg)]
end TensorBound
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end

end

section

/-! # Schanuel -/

public section

namespace OAI.NumberTheory.Transcendence.Schanuel

theorem TensorPrice.Laws.holds :
    TensorPrice.Laws :=
  @TensorPrice.of_estimates
    (@Arith.TransferLaws.assemblyStep)
    (@OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assembled)
    (@Tensor.WireGeometry.PriceGeometry.assemblyStep)

theorem Meromorphic.HeightEstimates.holds.{«u»} :
    Meromorphic.HeightEstimates.{«u»} :=
  @Meromorphic.HeightEstimates.of_estimates.{«u»}
    (@Curves.Cover.SpectralKit.assemblyStep)

theorem ThermalPrice.BridgeBound.holds :
    ThermalPrice.BridgeBound :=
  @ThermalPrice.BridgeBound.of_estimates
    (@MixedTate.Obstruction.Relay.assemblyStep)

theorem EllipticReturn.ExistsLambda.holds :
    EllipticReturn.ExistsLambda :=
  @EllipticReturn.ExistsLambda.of_estimates
    (@MixedTate.Elliptic.Weighted.assemblyStep)

theorem PathTransport.HasMarkedCover.holds :
    PathTransport.HasMarkedCover :=
  @PathTransport.HasMarkedCover.of_estimates
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Line.PathSheets.assembled)

theorem TransmissionLaw.holds :
    TransmissionLaw :=
  @TransmissionLaw.of_estimates
    (@ReadoutLaw.of_estimates)

theorem Cube.Amplification.holds :
    Cube.Amplification :=
  @Cube.of_estimates
    (@TensorPrice.Laws.holds)

theorem Recenter.Laws.holds :
    Recenter.Laws :=
  @Recenter.Laws.of_estimates
    (@StateSpace.Proof.proveCalculus)

theorem Calibration.Correspondence.holds :
    Calibration.Correspondence :=
  @Calibration.Correspondence.of_estimates
    (@DiskDiagram.SampleCorrespondence.of_estimates)

theorem Presentation.Sound.holds :
    Presentation.Sound :=
  @Presentation.Sound.of_estimates
    (@Presentation.Kit.of_estimates)
    (@Presentation.Totals.of_estimates)

theorem Presentation.HasInterchange.holds :
    Presentation.HasInterchange :=
  @Presentation.HasInterchange.of_estimates
    (@Presentation.Totals.of_estimates)

theorem Leakage.CauchyBound.holds :
    Leakage.CauchyBound :=
  @Leakage.CauchyBound.of_estimates
    (@Leakage.ShearLaws.of_estimates)

theorem Leakage.DiskCalibration.holds :
    Leakage.DiskCalibration :=
  @Leakage.DiskCalibration.of_estimates
    (@Meromorphic.TransportEstimates.of_estimates.{0})

theorem Microstates.Paired.holds :
    Microstates.Paired :=
  @Microstates.Paired.of_estimates
    (@DigitScale.Facts.of_estimates)
    (@Microstates.RepDistance.of_estimates)
    (@Microstates.GLAction.of_estimates)

theorem Microstates.Ready.holds :
    Microstates.Ready :=
  @Microstates.Ready.of_estimates
    (@StateSpace.Proof.proveCalculus)

theorem Microstates.Seed.holds :
    Microstates.Seed :=
  @Microstates.Seed.of_estimates
    (@DigitScale.Facts.of_estimates)
    (@Microstates.GLAction.of_estimates)
    (@Microstates.RepDistance.of_estimates)

theorem EllipticReturn.ReturnDisksAtScale.holds :
    EllipticReturn.ReturnDisksAtScale :=
  @EllipticReturn.Travel.of_estimates
    (@DiskReturn.StoppingDisks.of_estimates)

theorem DiskExit.Elliptic.holds :
    DiskExit.Elliptic :=
  @DiskExit.Elliptic.of_estimates
    (@EllipticTwist.Potential.of_estimates)

theorem VolumeComparison.DeviationBound.holds :
    VolumeComparison.DeviationBound :=
  @VolumeComparison.DeviationBound.of_estimates
    (@Presentation.TensorBound.Uniform.of_estimates)

theorem PhaseTest.UniformPhaseBound.holds :
    PhaseTest.UniformPhaseBound :=
  @PhaseTest.UniformPhaseBound.of_estimates
    (@MatrixAction.LocalBound.of_estimates)

theorem Orbit.Estimates.holds :
    Orbit.Estimates :=
  @Orbit.Estimates.of_estimates
    (@Orbit.Separation.of_estimates)

theorem PathTransport.LoopApproximation.holds :
    PathTransport.LoopApproximation :=
  @PathTransport.LoopApproximation.of_estimates
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@PathTransport.HasMarkedCover.holds)
    (@Meromorphic.TransportEstimates.of_estimates.{0})
    (@Meromorphic.HeightEstimates.holds.{0})

theorem Flags.Generation.holds :
    Flags.Generation :=
  @Flags.Generation.of_estimates
    (@Holonomy.ScalarRigidity.of_estimates)

theorem Return.Facts.holds :
    Return.Facts :=
  @Return.Facts.of_estimates
    (@DigitScale.Facts.of_estimates)

theorem WeightCut.Contract.holds :
    WeightCut.Contract :=
  @WeightCut.Contract.of_estimates
    (@DigitScale.Facts.of_estimates)

theorem EllipticTwist.HasComparison.holds :
    EllipticTwist.HasComparison :=
  @EllipticTwist.HasComparison.of_estimates
    (@EllipticTwist.HasTwist.of_estimates)
    (@MatrixAction.LocalBound.of_estimates)

theorem DiskReturn.CylinderReturns.holds :
    DiskReturn.CylinderReturns :=
  @DiskReturn.CylinderReturns.of_estimates
    (@DiskReturn.StoppingDisks.of_estimates)

theorem DiskReturn.PathReturns.holds :
    DiskReturn.PathReturns :=
  @DiskReturn.PathReturns.of_estimates
    (@DiskReturn.StoppingDisks.of_estimates)

theorem Cylinder.VeroneseInterpolation.holds :
    Cylinder.VeroneseInterpolation :=
  @Cylinder.VeroneseInterpolation.of_estimates
    (@DigitScale.Facts.of_estimates)
    (@WeightCut.Contract.holds)

theorem Presentation.HasCellAction.holds :
    Presentation.HasCellAction :=
  @Presentation.HasCellAction.of_estimates
    (@Presentation.HasInterchange.holds)

theorem TensorHeight.HeightObstruction.holds :
    TensorHeight.HeightObstruction :=
  @TensorHeight.HeightObstruction.of_estimates
    (@TensorPrice.Laws.holds)
    (@Cube.Amplification.holds)

theorem EllipticReturn.UniformCalibration.holds :
    EllipticReturn.UniformCalibration :=
  @EllipticReturn.UniformCalibration.of_estimates
    (@EllipticReturn.ExistsLambda.holds)
    (@EllipticReturn.ReturnDisksAtScale.holds)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.RET.assembled)
    (@Leakage.DiskCalibration.holds)
    (@Meromorphic.TransportEstimates.of_estimates.{0})
    (@Leakage.CauchyBound.holds)
    (@Leakage.ShearLaws.of_estimates)

theorem MovingFlags.MeasurementExistence.holds :
    MovingFlags.MeasurementExistence :=
  @MovingFlags.MeasurementExistence.of_estimates
    (@DigitScale.Facts.of_estimates)
    (@WeightCut.Contract.holds)

theorem Interpolation.HorizontalExtension.holds :
    Interpolation.HorizontalExtension :=
  @Interpolation.HorizontalExtension.of_estimates
    (@DigitScale.Facts.of_estimates)
    (@Microstates.RepDistance.of_estimates)
    (@Microstates.GLAction.of_estimates)
    (@Microstates.Paired.holds)

theorem PhaseTest.PhaseAttainment.holds :
    PhaseTest.PhaseAttainment :=
  @PhaseTest.PhaseAttainment.of_estimates
    (@StateSpace.Proof.proveCalculus)
    (@DiskExit.Elliptic.holds)
    (@PhaseTest.UniformPhaseBound.holds)

theorem PhaseTest.CenterEstimate.holds :
    PhaseTest.CenterEstimate :=
  @PhaseTest.CenterEstimate.of_estimates
    (@StateSpace.Proof.proveCalculus)
    (@PhaseTest.UniformPhaseBound.holds)

theorem PathCalibration.Calibration.holds :
    PathCalibration.Calibration :=
  @PathCalibration.Calibration.of_estimates
    (@PathTransport.LoopApproximation.holds)
    (@Leakage.ShearLaws.of_estimates)

theorem Orbit.SheetOrbits.holds :
    Orbit.SheetOrbits :=
  @Orbit.SheetOrbits.of_estimates
    (@Orbit.Estimates.holds)

theorem PathProfiles.Synchronization.holds :
    PathProfiles.Synchronization :=
  @PathProfiles.Synchronization.of_estimates
    (@DigitScale.Facts.of_estimates)
    (@PathTransport.HasMarkedCover.holds)
    (@Leakage.CauchyBound.holds)
    (@Leakage.ShearLaws.of_estimates)
    (@Leakage.DiskCalibration.holds)
    (@DiskReturn.PathReturns.holds)

theorem Return.BoundsStable.holds :
    Return.BoundsStable :=
  @Return.BoundsStable.of_estimates
    (@DigitScale.Facts.of_estimates)
    (@Microstates.GLAction.of_estimates)
    (@Microstates.RepDistance.of_estimates)
    (@Microstates.Paired.holds)
    (@Return.Facts.holds)

theorem GHZ.Agreement.holds :
    GHZ.Agreement :=
  @GHZ.Repeat.of_estimates
    (@VolumeComparison.DeviationBound.holds)

theorem ModeTests.Law.holds :
    ModeTests.Law :=
  @ModeTests.Law.of_estimates
    (@Presentation.HasInterchange.holds)

theorem Winding.Recovery.holds.{«v»} :
    Winding.Recovery.{«v»} :=
  @Winding.Recovery.of_estimates.{«v»}
    (@Presentation.HasInterchange.holds)

theorem Window.Supports.holds :
    Window.Supports :=
  @Window.Supports.of_estimates
    (@Presentation.HasInterchange.holds)

theorem Cylinder.Turn.HolomorphicGain.holds :
    Cylinder.Turn.HolomorphicGain :=
  @Cylinder.Turn.HolomorphicGain.of_estimates
    (@OAI.NumberTheory.Transcendence.Curves.Cover.RET.assembled)
    (@Leakage.CauchyBound.holds)
    (@DiskReturn.CylinderReturns.holds)
    (@Meromorphic.TransportEstimates.of_estimates.{0})
    (@Leakage.DiskCalibration.holds)

theorem Disk.HasSystem.holds :
    Disk.HasSystem :=
  @Disk.HasSystem.of_estimates
    (@Presentation.HasInterchange.holds)
    (@Window.Supports.holds)

theorem Places.HasConicProfile.holds :
    Places.HasConicProfile :=
  @Places.HasConicProfile.of_estimates
    (@Arith.TransferLaws.assemblyStep)
    (@TensorHeight.HeightObstruction.holds)
    (@ThermalPrice.BridgeBound.holds)

theorem BackwardExtension.SequenceExistence.holds :
    BackwardExtension.SequenceExistence :=
  @BackwardExtension.SequenceExistence.of_estimates
    (@DigitScale.Facts.of_estimates)
    (@Return.Facts.holds)
    (@Return.BoundsStable.holds)

theorem DigitPhase.DecodingBounds.holds :
    DigitPhase.DecodingBounds :=
  @DigitPhase.DecodingBounds.of_estimates
    (@StateSpace.Proof.proveCalculus)
    (@PhaseTest.PhaseAttainment.holds)

theorem GHZ.frames :
    GHZ.Frames :=
  @GHZ.Frames.of_estimates
    (@Presentation.HasInterchange.holds)
    (@Presentation.HasCellAction.holds)

theorem GHZ.GaugeExistence.holds :
    GHZ.GaugeExistence :=
  @GHZ.GaugeExistence.of_estimates
    (@Presentation.HasInterchange.holds)
    (@GHZ.MetricLaw.of_estimates)
    (@GHZ.Agreement.holds)
    (@ExteriorCost.SwitchLimit.of_estimates)

theorem Cylinder.UniformRule.ExistsRule.holds :
    Cylinder.UniformRule.ExistsRule :=
  @Cylinder.UniformRule.ExistsRule.of_estimates
    (@Leakage.ShearLaws.of_estimates)
    (@StateSpace.Proof.proveCalculus)
    (@Cylinder.Turn.HolomorphicGain.holds)

theorem Pairing.ClosedPairs.Universal.holds :
    Pairing.ClosedPairs.Universal :=
  @Pairing.ClosedPairs.Universal.of_estimates
    (@Presentation.HasInterchange.holds)
    (@ModeTests.Law.holds)
    (@Winding.Recovery.holds.{(0+1)})

theorem ScalarTest.Bounds.holds :
    ScalarTest.Bounds :=
  @ScalarTest.Bounds.of_estimates
    (@DigitScale.Facts.of_estimates)
    (@DigitPhase.DecodingBounds.holds)
    (@MatrixAction.LocalBound.of_estimates)

theorem DigitPhase.Facts.holds :
    DigitPhase.Facts :=
  @DigitPhase.Facts.of_estimates
    (@StateSpace.Proof.proveCalculus)
    (@DigitPhase.DecodingBounds.holds)

theorem GHZ.Select.holds :
    GHZ.Select :=
  @GHZ.Select.of_estimates
    (@Presentation.Sound.holds)
    (@GHZ.frames)
    (@Presentation.HasCellAction.holds)
    (@GHZ.MetricLaw.of_estimates)
    (@GHZ.TestWidths.of_estimates)
    (@GHZ.GaugeExistence.holds)

theorem ScalarTest.Lift.holds :
    ScalarTest.Lift :=
  @ScalarTest.Lift.of_estimates
    (@Microstates.Seed.holds)
    (@ScalarTest.Bounds.holds)
    (@DigitPhase.DecodingBounds.holds)
    (@PhaseTest.PhaseAttainment.holds)

theorem Calibration.CalibrationExists.holds :
    Calibration.CalibrationExists :=
  @Calibration.CalibrationExists.of_estimates
    (@Presentation.Sound.holds)
    (@Presentation.HasInterchange.holds)
    (@Presentation.HasCellAction.holds)
    (@Circuit.Stabilize.of_estimates.{(0+1), (0+1)})
    (@Disk.HasSystem.holds)
    (@ExteriorCost.MidpointBound.of_estimates)
    (@VolumeComparison.DeviationBound.holds)
    (@GHZ.Select.holds)
    (@Places.HasConicProfile.holds)
    (@Pairing.ClosedPairs.Universal.holds)

theorem EllipticReturn.Seed.SingleReturn.holds :
    EllipticReturn.Seed.SingleReturn :=
  @EllipticReturn.Seed.SingleReturn.of_estimates
    (@StateSpace.Proof.proveCalculus)
    (@DigitPhase.Facts.holds)
    (@DiskExit.Elliptic.holds)
    (@EllipticTwist.HasComparison.holds)
    (@PhaseTest.CenterEstimate.holds)

theorem EllipticReturn.Seed.ThetaTransport.holds :
    EllipticReturn.Seed.ThetaTransport :=
  @EllipticReturn.Seed.ThetaTransport.of_estimates
    (@StateSpace.Proof.proveCalculus)
    (@DigitPhase.Facts.holds)
    (@EllipticReturn.Seed.SingleReturn.holds)

theorem EllipticReturn.SeedReturn.holds :
    EllipticReturn.SeedReturn :=
  @EllipticReturn.SeedReturn.of_estimates
    (@ScalarTest.Bounds.holds)
    (@EllipticReturn.Seed.ThetaTransport.holds)

theorem GridData.FiltrationExists.holds :
    GridData.FiltrationExists :=
  @GridData.FiltrationExists.of_estimates
    (@Microstates.Ready.holds)
    (@DigitScale.Facts.of_estimates)
    (@MatrixAction.Realization.of_estimates)
    (@ScalarTest.Bounds.holds)
    (@ScalarTest.Lift.holds)
    (@EllipticReturn.UniformCalibration.holds)
    (@EllipticReturn.SeedReturn.holds)
    (@BackwardExtension.SequenceExistence.holds)
    (@Cylinder.UniformRule.ExistsRule.holds)
    (@Cylinder.VeroneseInterpolation.holds)
    (@Interpolation.HorizontalExtension.holds)

theorem Specialization.SystemExistence.holds :
    Specialization.SystemExistence :=
  @Specialization.exists_measurementSystem
    (@Calibration.CalibrationExists.holds)
    (@TransmissionLaw.holds)
    (@Recenter.Laws.holds)
    (@GridData.FiltrationExists.holds)
    (@MovingFlags.MeasurementExistence.holds)
    (@Calibration.Correspondence.holds)
    (@PathProfiles.Synchronization.holds)
    (@PathCalibration.Calibration.holds)
    (@Swap.RecoveryCriterion.of_estimates)

theorem ArithmeticPlane.NoApproxData.holds :
    ArithmeticPlane.NoApproxData :=
  @Specialization.no_premise
    (@StateSpace.Proof.proveCalculus)
    (@Flags.Generation.holds)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@MomentPacking.PackingBound.of_estimates)
    (@Specialization.SystemExistence.holds)
    (@JetBound.proveCertificates)

theorem NoCounterexample.holds :
    NoCounterexample :=
  @NoCounterexample.of_estimates
    (@PolynomialGap.Sheets.of_estimates)
    (@Orbit.SheetOrbits.holds)
    (@Places.PacketBound.of_estimates)
    (@ArithmeticPlane.NoApproxData.holds)

theorem Conjecture.holds :
    Conjecture :=
  @Conjecture.of_noCounterexample
    (@NoCounterexample.holds)

end OAI.NumberTheory.Transcendence.Schanuel
end

end

public section

namespace OAI.NumberTheory.Transcendence

/-- The full Schanuel bound over ℚ, including the empty tuple. -/
theorem schanuel (n : ℕ) (z : Fin n → ℂ) (hz : LinearIndependent ℚ z) :
    (n : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      (Set.range z ∪ Set.range (Complex.exp ∘ z))) :=
  Schanuel.Conjecture.holds n z hz

end OAI.NumberTheory.Transcendence
