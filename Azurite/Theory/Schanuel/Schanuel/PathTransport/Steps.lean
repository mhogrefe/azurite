/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/PathTransport/Steps.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Calibration.Cost
public import Azurite.Theory.Schanuel.Schanuel.PathTransport.Twists
public import Azurite.Theory.Schanuel.Schanuel.PathTransport.Sheets
public import Azurite.Theory.Schanuel.Schanuel.Meromorphic.Transport
public import Azurite.Theory.Schanuel.Schanuel.Leakage.Modes

set_option linter.all false -- as in the upstream build

section

/-!
# Choice of mode count

For H = K √(log K), choose D so that λ D H tends to the prescribed tolerance η.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Calibration Presentation Filter Topology

variable (p : Plan)

def H (n : ℕ) : ℝ := p.K n * √(Real.log (p.K n))

def Modes (n : ℕ) (η : ℝ) (D : ℕ → ℕ+) : Prop :=
  Tendsto (fun b => p.t n b * (D b : ℝ) * H p n) cloud (𝓝 η)

/-- Register of modes at a fixed macro index. -/
abbrev modeReg (D : ℕ → ℕ+) : Reg ℕ := Reg.mkOf fun b => Fin (D b)

abbrev modeRack (D : ℕ → ℕ → ℕ+) : Rack := fun n => modeReg (D n)

abbrev mode2Rack (D : ℕ → ℕ → ℕ+) : Rack :=
  Rack.prod (fun _ => Reg.mkOf fun _ => Fin 2) (modeRack D)

theorem H_pos (n : ℕ) : 0 < H p n :=
  mul_pos (p.K_pos n) (Real.sqrt_pos.2 (p.log_K_pos n))

theorem H_grows : Tendsto (H p) p.U atTop :=
  p.K_grows.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp p.K_grows))

theorem H_ratio_grows : Tendsto (fun n => H p n / p.K n) p.U atTop :=
  (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp p.K_grows)).congr fun n =>
    (mul_div_cancel_left₀ _ (p.K_pos n).ne').symm

/-- Any positive scaled limit can be realized. -/
theorem exists_count (n : ℕ) {y : ℝ} (hy : 0 < y) :
    ∃ D : ℕ → ℕ+, Tendsto (fun b => p.t n b * (D b : ℝ)) cloud (𝓝 y) := by
  refine ⟨fun b => ⟨⌈y / p.t n b⌉₊, Nat.ceil_pos.2 (div_pos hy (p.t_pos n b))⟩, ?_⟩
  have hg : Tendsto (fun b => y / p.t n b) cloud atTop := by
    simp only [div_eq_mul_inv]
    apply Tendsto.const_mul_atTop hy
    exact tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨p.t_small n, .of_forall (p.t_pos n)⟩)
  have h := (tendsto_nat_ceil_div_atTop.comp hg).mul_const y
  rw [one_mul] at h
  refine h.congr fun b => ?_
  change (⌈y / p.t n b⌉₊ : ℝ) / (y / p.t n b) * y = _
  rw [div_div_eq_mul_div, div_mul_cancel₀ _ hy.ne', mul_comm]
  rfl

theorem exists_modes (n : ℕ) {η : ℝ} (hη : 0 < η) : ∃ D, Modes p n η D := by
  obtain ⟨D,hD⟩ := exists_count p n (div_pos hη (H_pos p n))
  exact ⟨D, by simpa only [Modes, div_mul_cancel₀ _ (H_pos p n).ne'] using hD.mul_const (H p n)⟩

variable {p} {η : ℝ}

theorem Modes.lim {n D} (h : Modes p n η D) :
    Tendsto (fun b => p.t n b * (D b : ℝ)) cloud (𝓝 (η / H p n)) := by
  unfold Modes at h
  simpa only [mul_div_cancel_right₀ _ (H_pos p n).ne'] using h.div_const (H p n)

/-- Sparsity cost direct (even the dimension in place of log dimension
would already be controlled for the size test). -/
theorem sized_modeRack {D : ℕ → ℕ → ℕ+} (h : ∀ᶠ n in p.U, Modes p n η (D n)) :
    p.Sized (modeRack D) := by
  refine ⟨1, ?_⟩
  filter_upwards [h] with n hn
  have h' := (p.t_small n).mul hn.lim |>.mul_const (p.K n ^ 2)
  rw [zero_mul, zero_mul] at h'
  filter_upwards [h'.eventually (ge_mem_nhds zero_lt_one)] with b hb
  have eq : (modeRack D).dim n b = (D n b : ℝ) :=
    congrArg (Nat.cast : ℕ → ℝ) (Fintype.card_fin _)
  apply le_trans (mul_le_mul_of_nonneg_left (Real.log_le_self ((modeRack D).dim_pos n b).le)
    (by positivity))
  rw [eq, sq (p.t ..), mul_right_comm, mul_assoc (p.t ..) (p.t ..)]
  exact hb

theorem sized_mode2Rack {D : ℕ → ℕ → ℕ+} (h : ∀ᶠ n in p.U, Modes p n η (D n)) :
    p.Sized (mode2Rack D) := by
  refine Plan.Sized.prod ?_ (sized_modeRack h)
  exact Plan.Fits.const (p := p) (Fintype.card (Fin 2))

end OAI.NumberTheory.Transcendence.Schanuel.PathTransport
end
end

end

/-!
# Steps between waypoints

A step gives an exact matrix at each inner index. Its endpoints correspond to
sites in the iterated limit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Matrix Holonomy
open scoped Kronecker

/-! Scoped instances for the finite path index sets. -/

namespace Speed

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d a : ℕ}

@[reducible] scoped instance : Fintype (ComplexDigits a (Ix d ι)) := inferInstance
@[reducible] scoped instance : DecidableEq (ComplexDigits a (Ix d ι)) := inferInstance

end Speed

open Speed

/-- A leg between waypoints. -/
inductive Leg (N : Type) (d : ℕ) (ι : Type) where
| travel (x y : N) (j : ι)
| pull (x : N) (u v : Ix d ι → ℤ)
| reflect (x : N)

variable {N : Type} {d : ℕ} {P : Pole} {ι : Type}

def Leg.src : Leg N d ι → N
| travel x .. | pull x .. | reflect x => x

def Leg.dst : Leg N d ι → N
| travel _ y .. | pull y .. | reflect y => y

section
variable [Fintype ι] [DecidableEq ι]

/-- The ideal permutation. -/
def Leg.ideal (a : ℕ) (L : Type) : Leg N d ι → Equiv.Perm (RegisterPair a L (Ix d ι))
| travel .. => 1
| pull _ u v => cable a L u v
| reflect .. => mirror a L (Ix d ι)

/-- Exact analytic matrix, given endpoints. -/
noncomputable def Leg.trueMat (s : N → Holonomy.Site P ι) (a : ℕ) (L : Type)
    [Fintype L] [DecidableEq L] (D : ℕ) : Leg N d ι →
    Matrix (Fin D × RegisterPair a L (Ix d ι)) (Fin D × RegisterPair a L (Ix d ι)) ℂ
| travel x y j => Meromorphic.exactTransport (mark d a L j (s x (j,true))) (mark d a L j (s y (j,true))) D
| pull _ u v => 1 ⊗ₖ (cable a L u v).pmat ℂ
| reflect .. => 1 ⊗ₖ (mirror a L (Ix d ι)).pmat ℂ

end

/-- Differ at most on target slot j. -/
def Replace (j : ι) (x y : Holonomy.Site P ι) : Prop :=
  ∀ k, k ≠ (j,true) → x k = y k

/-- Column compares to the unit. -/
def Green [Fintype ι] [DecidableEq ι] (v : Ix d ι → ℤ) (x : Holonomy.Site P ι) : Prop :=
  (cmp d x).val *ᵥ (fun j => (v j : ℂ)) = Pi.single emptyIx 1

open Calibration Filter Topology

variable {p : Plan}

/-- Waypoint interpretation. -/
structure Node (f : SelectedScales p) (P : Pole) (ι : Type) where
  ref : Holonomy.Site P ι
  site : f.I → Holonomy.Site P ι
  actual : f.I → ℕ → Holonomy.Site P ι
  tendsto : Tendsto site f.V (𝓝 ref)
  inner : ∀ᶠ i in f.V, Tendsto (actual i) cloud (𝓝 (site i))

variable [Fintype ι] [DecidableEq ι] {f : SelectedScales p}

/-- Leg suitable for the three geometry estimates, given node interpretation. -/
def Leg.Allowed (r : N → Node f P ι) : Leg N d ι → Prop
| travel x y j => ∀ᶠ i in f.V, Replace j ((r x).site i) ((r y).site i)
| pull x _ v => ∀ᶠ i in f.V, Green v ((r x).site i)
| reflect .. => True

variable (d ι)

/-- Label pair rack. -/
abbrev duoRack (B) := (pathRack d ι B).prod (pathRack d ι B)

/-- Pair with mode. -/
abbrev wireRack (B D) := (modeRack D).prod (duoRack d ι B)

/-- Pair with doubled mode. -/
abbrev doubleRack (B D) := (mode2Rack D).prod (duoRack d ι B)

variable {d ι}

/-- Exact analytic matrix at one leg and sample. -/
noncomputable def Leg.matrix (B D) (r : N → Node f P ι) (i : f.I) (e : Leg N d ι) :
    Presentation.Mats (wireRack d ι B D (f.n i)).toFrame (wireRack d ι B D (f.n i)).toFrame :=
  fun b => e.trueMat (fun x => (r x).actual i b) (B (f.n i)) (Calibration.Site b) (D (f.n i) b)

omit [Fintype ι] [DecidableEq ι] in
theorem Node.inner_dot (x : Node f P ι) (j : Coord ι) :
    ∀ᶠ i in f.V, Tendsto (fun b => x.actual i b j) cloud (𝓝 (x.site i j)) :=
  x.inner.mono fun _ hi => tendsto_pi_nhds.mp hi j

/-! ## Mode interface to Leakage -/

theorem Modes.tuned {n : ℕ} {η : ℝ} {D : ℕ → ℕ+}
    (h : Modes p n η D) (hη : 0 < η) :
    Leakage.Tuned (p.sky n) (fun b => D b) (η/2) (H p n) := by
  unfold Modes at h
  exact ⟨half_pos hη, H_pos p n,
    h.eventually (Icc_mem_nhds (half_lt_self hη) (show η < 4*(η/2) by linarith))⟩

end OAI.NumberTheory.Transcendence.Schanuel.PathTransport
