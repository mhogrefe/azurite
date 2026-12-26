/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Arcs/Scene.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Matrix.Block
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Azurite.Theory.Schanuel.Groups.Affine.Defs
public import Azurite.Theory.Schanuel.Shared.SL2

set_option linter.all false -- as in the upstream build

section

/-! # Blocks of a coordinate space

An API for the direct sum of a tuple of cohomology spaces (in
coordinates). We often want to talk about unions of blocks, cut
spaces, actions and operators, referring to the same global coordinate
space throughout.

The two types are ι (coordinate indices) and I (component/block
indices). See `Blocks.sigma` for the sigma-type case.

* `scale c` for the action by tuples
* `cut b` and `atBlock i` for projection, `Supported b` predicate
* `join` for choosing the i-th part from the i-th vector
* `Aligned` predicate of block diagonal matrices
* `weave` for the block diagonal matrix from a tuple of matrices
-/

@[expose] public section
noncomputable section

open Matrix Classical

namespace OAI.NumberTheory.Transcendence.Arcs

variable {ι I R : Type*}

@[ext] structure Blocks (ι I : Type*) where
  part : ι → I

namespace Blocks
variable (S : Blocks ι I)

def Aligned [Zero R] (A : Matrix ι ι R) : Prop :=
  ∀ j k, S.part j ≠ S.part k → A j k = 0

variable [CommRing R]

def scale : (I → R) →ₐ[R] Module.End R (ι → R) where
  toFun c := {
    toFun x j := c (S.part j) * x j
    map_add' _ _ := funext fun _ => mul_add ..
    map_smul' _ _ := funext fun _ => mul_left_comm .. }
  map_zero' := LinearMap.ext fun _ => funext fun _ => zero_mul _
  map_one' := LinearMap.ext fun _ => funext fun _ => one_mul _
  map_add' _ _ := LinearMap.ext fun _ => funext fun _ => add_mul ..
  map_mul' _ _ := LinearMap.ext fun _ => funext fun _ => mul_assoc ..
  commutes' r := LinearMap.ext fun x => funext fun j => by
    change algebraMap R (I → R) r (S.part j) * x j = r * x j
    simp

def cut (b : Set I) : Module.End R (ι → R) :=
  S.scale (b.indicator 1)

/-- Singleton cut. -/
abbrev atBlock (i : I) : Module.End R (ι → R) :=
  S.cut {i}

end Blocks
end OAI.NumberTheory.Transcendence.Arcs
end
end

end

section

/-!
# Real structures and alternating pairings for relative periods

* Vectors, matrices and spaces over ℂ, standard real structure.
* Conjugation `star` on vectors, `barM` on matrices; `vx`, `vy` real and imaginary
  parts of vectors (still complex).
* `Pairing`: real skew-symmetric matrix ω.
* `ω.area p`: area Ω(Re p, Im p).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs

open Matrix
open Complex (I)
open scoped ComplexConjugate Matrix.Norms.Elementwise

variable {ι κ σ : Type*}

/-- Entrywise conjugation. -/
def barM (A : Matrix ι κ ℂ) : Matrix ι κ ℂ := A.map conj

/-- Real part as complex vector. -/
def vx : (ι → ℂ) →ₗ[ℝ] (ι → ℂ) where
  toFun x i := (x i).re
  map_add' := by intros; funext; simp
  map_smul' := by intros; funext; simp [Complex.real_smul]

/-- Imaginary part as complex vector. -/
def vy : (ι → ℂ) →ₗ[ℝ] (ι → ℂ) where
  toFun x i := (x i).im
  map_add' := by intros; funext; simp
  map_smul' := by intros; funext; simp [Complex.real_smul]

/-- Alternating pairing over the reals (complexified). -/
@[ext] structure Pairing (ι : Type*) where
  mat : Matrix ι ι ℂ
  skew : matᵀ = -mat
  real : barM mat = mat

namespace Pairing

variable [Fintype ι] (ω : Pairing ι) {x y : ι → ℂ}

def bilin : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y => x ⬝ᵥ (ω.mat *ᵥ y))
    (by simp [add_dotProduct]) (by simp [smul_dotProduct])
    (by simp [dotProduct_add, mulVec_add]) (by simp [dotProduct_smul, mulVec_smul])

def rad : Submodule ℂ (ι → ℂ) := LinearMap.ker ω.mat.mulVecLin

def area (p : ι → ℂ) : ℝ := (ω.bilin (vx p) (vy p)).re

end Pairing
end OAI.NumberTheory.Transcendence.Arcs
end
end

end

section

/-!
# Block diagonal pairings

* `Blocks.Splits` for spaces stable under the componentwise action.
* `BlockPairing` extends `Blocks` and `Pairing`. `parts`: the tuple of alternating pairings.
* `BlockPairing.Triple`: spaces closed under a ternary product defined using this tuple.
* `BlockPairing.Tied`: equivalence relation tying blocks by equality of forms on a subspace.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs
open Matrix
open scoped ComplexConjugate

variable {ι I : Type*} {V : Submodule ℂ (ι → ℂ)}

namespace Blocks

variable {x y : ι → ℂ} {S : Blocks ι I}

/-- Stable by all componentwise scalars. -/
def Splits (S : Blocks ι I) (V : Submodule ℂ (ι → ℂ)) : Prop :=
  ∀ (c : I → ℂ) ⦃x⦄, x ∈ V → S.scale c x ∈ V

end Blocks

/-- A pairing and a decomposition into pairwise orthogonal blocks. -/
@[ext] structure BlockPairing (ι I : Type*) extends Blocks ι I, Pairing ι where
  aligned : toBlocks.Aligned mat

namespace BlockPairing
open Pairing Blocks

section
variable [Fintype ι] (ω : BlockPairing ι I)

variable (x y : ι → ℂ)

variable {x y}

/-- Component areas of a period vector. -/
def areas (p : ι → ℂ) (i : I) : ℝ := ω.area (ω.atBlock i p)

end

end BlockPairing
end OAI.NumberTheory.Transcendence.Arcs
end
end

end

section

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs

open Matrix

variable {ι : Type*}

variable {σ τ : Groups.GalC} {U V : Submodule ℂ (ι → ℂ)} {x : ι → ℂ}

/-- The subspace is real, meaning defined over ℝ. -/
def RealSubspace (V : Submodule ℂ (ι → ℂ)) : Prop :=
  ∀ ⦃x⦄, x ∈ V → star x ∈ V

end OAI.NumberTheory.Transcendence.Arcs
end
end

end

section

/-! # Positive radius
The scale factor used for the radial coordinate in the expanding-arcs theorem. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arcs

abbrev Radius := { x : ℝ // 0 < x }

end OAI.NumberTheory.Transcendence.Arcs
end
end

end

section

/-! # Acting on the horizontal and vertical period rows
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arcs

open OAI.NumberTheory.Transcendence.SL2 Matrix

variable {ι κ I : Type*}

namespace Blocks

variable (B : Blocks ι I)

/-- Componentwise action of SL₂ on the two period rows. -/
def rows (g : I → G) : (ι → ℂ) ≃ₗ[ℝ] (ι → ℂ) where
  toFun x i := act (g (B.part i)) (x i)
  map_add' x y := funext fun i => map_add (act (g (B.part i))) (x i) (y i)
  map_smul' r x := funext fun i => map_smul (act (g (B.part i))) r (x i)
  invFun x i := act (g (B.part i))⁻¹ (x i)
  left_inv _ := funext fun _ => act_inv_act ..
  right_inv _ := funext fun _ => act_act_inv ..

end Blocks

end OAI.NumberTheory.Transcendence.Arcs
end
end

end

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arcs

open OAI.NumberTheory.Transcendence.SL2 Matrix
open Filter Set Function Topology
open scoped Matrix.Norms.Elementwise

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]

/-- Setting for expanding-arcs dynamics (see module docstring). -/
structure Scene (ι I : Type) [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I] where
  Marked : Type
  Γ : Type
  [metric : MetricSpace Marked]
  [meas : MeasurableSpace Marked]
  [borel : BorelSpace Marked]
  [second : SecondCountableTopology Marked]
  [group : Group Γ]
  [countable : Countable Γ]
  [deck : MulAction Γ Marked]
  [multi : MulAction (I → G) Marked]
  [radial : MulAction (I → Radius) Marked]
  [deck_iso : IsIsometricSMul Γ Marked]
  [deck_proper : ProperlyDiscontinuousSMul Γ Marked]
  [multi_cont : ContinuousSMul (I → G) Marked]
  [radial_cont : ContinuousSMul (I → Radius) Marked]
  [comm_deck_multi : SMulCommClass Γ (I → G) Marked]
  [comm_deck_radial : SMulCommClass Γ (I → Radius) Marked]
  [comm_multi_radial : SMulCommClass (I → G) (I → Radius) Marked]
  free (γ : Γ) (x : Marked) : γ • x = x → γ = 1

  ω : BlockPairing ι I
  V : Submodule ℂ (ι → ℂ)
  real_V : RealSubspace V
  split_V : ω.Splits V
  radical_V : ∀ u ∈ V, (∀ v ∈ V, ω.bilin u v = 0) → u ∈ ω.rad
  int_ω (j k) : ∃ n : ℤ, ω.mat j k = n

  p : Marked → ι → ℂ
  p_mem (x) : p x ∈ V
  local_p : IsLocalHomeomorph (fun x => (⟨p x, p_mem x⟩ : V))
  positive (x i) : 0 < ω.areas (p x) i

  ρ : Γ →* Matrix ι ι ℂ
  int_ρ (γ j k) : ∃ n : ℤ, ρ γ j k = n
  aligned_ρ (γ) : ω.Aligned (ρ γ)
  bilin_ρ (γ u v) : ω.bilin (ρ γ *ᵥ u) (ρ γ *ᵥ v) = ω.bilin u v
  fix_rad (γ) : ∀ u ∈ ω.rad, ρ γ *ᵥ u = u
  ρ_mem (γ) {u} : u ∈ V → ρ γ *ᵥ u ∈ V
  p_deck (γ : Γ) (x) : p (γ • x) = ρ γ *ᵥ p x
  p_multi (g : I → G) (x) : p (g • x) = ω.rows g (p x)
  p_radial (r : I → Radius) (x) :
    p (r • x) = ω.scale (fun i => ((r i : ℝ) : ℂ)) (p x)

  bilip (x : Marked) : ∃ U ∈ 𝓝 x, ∃ C : ℝ, 0 < C ∧ ∀ y ∈ U, ∀ z ∈ U,
    dist (p y) (p z) ≤ C * dist y z ∧ dist y z ≤ C * dist (p y) (p z)
  distortion' (g : G) (x y : Marked) :
    dist ((fun _ : I => g) • x) ((fun _ : I => g) • y) ≤ stretch g ^ 2 * dist x y
  displacement' : ∃ C : ℝ, 0 < C ∧ ∀ (g : G) (x : Marked),
    dist ((fun _ : I => g) • x) x ≤ C * dist g 1

  agy : Marked → Seminorm ℂ (ι → ℂ)
  agy_pos (x) {u} : u ≠ 0 → 0 < agy x u
  continuous_agy : Continuous (fun t : Marked × (ι → ℂ) => agy t.1 t.2)
  agy_deck (γ : Γ) (x u) : agy (γ • x) (ρ γ *ᵥ u) = agy x u
  agy_stretch' (g : G) (x u) : agy ((fun _ : I => g) • x) u ≤ stretch g * agy x u

namespace Scene

variable (S : Scene ι I)


/-! ### Diagonal actions -/

/-! ### Periods -/

lemma lc_of_local {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space A] [LocallyCompactSpace B] {f : A → B} (h : IsLocalHomeomorph f) :
    LocallyCompactSpace A := by
  have : WeaklyLocallyCompactSpace A := by
    constructor; intro a
    obtain ⟨e, ha, _⟩ := h a
    have := e.open_target.locallyCompactSpace
    have := e.toHomeomorphSourceTarget.isOpenEmbedding.locallyCompactSpace
    obtain ⟨K, hK, haK⟩ := exists_compact_mem_nhds (⟨a, ha⟩ : e.source)
    exact ⟨_, hK.image continuous_subtype_val,
      e.open_source.isOpenMap_subtype_val.image_mem_nhds haK⟩
  infer_instance

end Scene
end OAI.NumberTheory.Transcendence.Arcs
