/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Presentation/Phase.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Presentation.MatrixIso
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Azurite.Theory.Schanuel.Schanuel.ShiftedLattice.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.all false -- as in the upstream build

section

/-!
# Unitary gates and scaled singular value criterion
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso

open Filter Matrix Circuit
open scoped BigOperators Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} {A B : ThermalReg w}

lemma Tight.unitary (A : ThermalReg w) (M : Mats A.toFrame A)
    (h : ∀ i, M i * (M i)ᴴ = 1) :
    Tight w.U w.temp M :=
  .of_norm_le (fun i => (w.temp_pos i).le) (.of_forall fun i =>
    (CStarRing.norm_of_mem_unitary (U := M i) ⟨mul_eq_one_comm.mp (h i), h i⟩).le)

def unitary (A : ThermalReg w) (M : Mats A.toFrame A)
    (h : ∀ i, M i * (M i)ᴴ = 1) : A ⇝ A :=
  ⟨M, fun i => (M i)ᴴ, .tight h (fun i => mul_eq_one_comm.mp (h i))
    (.unitary _ _ h) (.unitary _ _ fun i => by simpa using mul_eq_one_comm.mp (h i))⟩

@[simp] lemma mat_unitary (A : ThermalReg w) (M : Mats A.toFrame A) (h) :
    (unitary A M h).mat = M := rfl

lemma phase_rot (A : ThermalReg w) (f : ∀ i, A i → ℂ) (h : ∀ i j, ‖f i j‖ = 1) (i : ι) :
    diagonal (f i) * (diagonal (f i))ᴴ = 1 := by
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext j
  change _ * starRingEnd ℂ (f i j) = 1
  rw [Complex.mul_conj', h, Complex.ofReal_one, one_pow]

abbrev phase (A : ThermalReg w) (f : ∀ i, A i → ℂ) (h : ∀ i j, ‖f i j‖ = 1) : A ⇝ A :=
  unitary A _ (phase_rot A f h)

@[simp] lemma mat_phase (A : ThermalReg w) (f : ∀ i, A i → ℂ) (h) (i : ι) :
    (phase A f h).mat i = diagonal (f i) := rfl
end OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso
end
end

end

section

/-!
# Tropical span and origin inequalities

Two elementary laws of the action of matrix isomorphisms; we will prove them on the thermal
model and its stabilization, and derive stronger formulae abstractly.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso

open Filter Matrix Circuit ShiftedLattice
open scoped BigOperators Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} {A B : ThermalReg w}
    (X : ThermalReg w → Type*) [Wiring X] [∀ a, Lattice (X a)] [∀ a, Book (X a)]

def SpanLaw : Prop :=
  ∀ {A B : ThermalReg w} (d g h k : A ⇝ B) (r s t : ℝ),
    (∀ᶠ i in w.U, ∃ α β γ : ℂ,
      ‖α‖ ≤ Real.exp (r / w.temp i) ∧
      ‖β‖ ≤ Real.exp (s / w.temp i) ∧
      ‖γ‖ ≤ Real.exp (t / w.temp i) ∧
      d.mat i = α • g.mat i + β • h.mat i + γ • k.mat i) →
    ∀ x : X A, run d x ≤ shift (run g x) r ⊔ shift (run h x) s ⊔ shift (run k x) t

def OriginLaw (o : ∀ a, X a) : Prop :=
  ∀ {A B : ThermalReg w} (d : A ⇝ B) (r : ℝ),
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in w.U, ‖d.mat i‖ ≤ Real.exp ((r + ε) / w.temp i)) →
    run d (o A) ≤ shift (o B) r

variable {X}

lemma SpanLaw.two (hX : SpanLaw X) (d g h : A ⇝ B) (r s : ℝ)
    (H : ∀ᶠ i in w.U, ∃ α β : ℂ,
      ‖α‖ ≤ Real.exp (r / w.temp i) ∧
      ‖β‖ ≤ Real.exp (s / w.temp i) ∧
      d.mat i = α • g.mat i + β • h.mat i)
    (x : X A) : run d x ≤ shift (run g x) r ⊔ shift (run h x) s := by
  refine (hX d g h h r s s ?_ x).trans (sup_le le_rfl le_sup_right)
  filter_upwards [H] with i h
  obtain ⟨a, b, ha, hb, he⟩ := h
  exact ⟨a, b, 0, ha, hb, by rw [norm_zero]; positivity, by simpa⟩

lemma SpanLaw.congr_le (hX : SpanLaw X) (d g : A ⇝ B)
    (H : ∀ᶠ i in w.U, d.mat i = g.mat i) (x : X A) :
    run d x ≤ run g x := by
  refine (hX.two d g g 0 0 ?_ x).trans (by simp)
  exact H.mono fun i hi => ⟨1, 0, by simp, by simp, by simpa⟩

lemma SpanLaw.congr (hX : SpanLaw X) (d g : A ⇝ B)
    (H : ∀ᶠ i in w.U, d.mat i = g.mat i) (x : X A) :
    run d x = run g x :=
  (hX.congr_le d g H x).antisymm (hX.congr_le _ _ (H.mono fun _ hi => hi.symm) x)

lemma OriginLaw.tight {o : ∀ a, X a} (hX : OriginLaw X o) (d : A ⇝ B)
    (H : Tight w.U w.temp d.mat) :
    run d (o A) ≤ o B := by
  simpa using (hX d 0 fun ε he => by simpa using H ε he)
end OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso
end
end

end

/-!
# Phase invariance and exact matching

At any state invariant under phase gates, shifted scored diagonals
(score = temperature times log) match exactly: pointwise maxima give
lattice suprema. The reason is a converse to the tropical triangle
inequality: a triple of tropical scalars with tied maximum exponentiates
to side lengths of a genuine triangle. The matched call formula follows
by recentering the scores and taking volumes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso

open Filter Matrix Circuit ShiftedLattice
open scoped BigOperators Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} {A B : ThermalReg w}

private lemma triangle (a b c : ℝ) (hc : 0 < c)
    (h : a ≤ b + c) (j : b ≤ a + c) (k : c ≤ a + b) :
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ (a:ℂ) = b * u + c * v := by
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc Real.pi_pos.le
      (f := fun t : ℝ => ‖(a:ℂ) - b * Complex.exp (t * Complex.I)‖) (by fun_prop)
      (show c ∈ _ from ⟨by
        rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith, by linarith⟩, by
        rw [Complex.exp_pi_mul_I, mul_neg_one, sub_neg_eq_add, ← Complex.ofReal_add,
          Complex.norm_real, Real.norm_eq_abs]
        exact k.trans (le_abs_self _)⟩)
  · refine ⟨_, _, Complex.norm_exp_ofReal_mul_I t, ?_, Eq.symm (by
      rw [mul_div_cancel₀ ((a:ℂ) - _) (show (c:ℂ) ≠ 0 by exact_mod_cast hc.ne')]
      exact add_sub_cancel ..)⟩
    beta_reduce at ht
    rw [norm_div, ht, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, div_self hc.ne']

private lemma triangle_exp (a b c r s t l : ℝ) (hl : 0 < l)
    (h : r + a ≤ max (s + b) (t + c))
    (j : s + b ≤ max (r + a) (t + c))
    (k : t + c ≤ max (r + a) (s + b)) :
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      (Real.exp (a/l) : ℂ) =
        Real.exp ((s-r)/l) * ((Real.exp (b/l):ℂ) * u) +
        Real.exp ((t-r)/l) * ((Real.exp (c/l):ℂ) * v) := by
  have m (x y z : ℝ) (g : x ≤ max y z) :
      Real.exp ((x-r)/l) ≤ Real.exp ((y-r)/l) + Real.exp ((z-r)/l) := by
    rcases le_max_iff.mp g with g|g
    · exact le_add_of_le_of_nonneg (by gcongr) (by positivity)
    · exact le_add_of_nonneg_of_le (by positivity) (by gcongr)
  obtain ⟨u,v,hu,hv,e⟩ := triangle _ _ _ (Real.exp_pos _) (m _ _ _ h) (m _ _ _ j) (m _ _ _ k)
  refine ⟨u,v,hu,hv,?_⟩
  rw [add_sub_cancel_left, add_sub_right_comm s, add_sub_right_comm t, add_div, add_div,
    Real.exp_add, Real.exp_add, Complex.ofReal_mul, Complex.ofReal_mul] at e
  rw [e, mul_assoc, mul_assoc]

section

variable {L : Type*} [Lattice L] {H : Type*} [AddCommGroup H] [LinearOrder H]
  [IsOrderedAddMonoid H] [Ledger L H]

/-- A test packages the action on a single phase-invariant state.
Temporary abstraction to enable use of the same argument before taking the
finite-distance part of the ultraproduct. -/
structure Matching (p : (A ⇝ A) → L) : Prop where
  phases (f : ∀ i, A i → ℂ) (h : ∀ i j, ‖f i j‖ = 1) (g : A ⇝ A) :
    p (phase A f h ⨟ g) = p g
  add (d g h : A ⇝ A) (s t : ℝ)
    (e : ∀ i, d.mat i = (Real.exp (s / w.temp i):ℂ) • g.mat i +
        (Real.exp (t / w.temp i):ℂ) • h.mat i) :
    p d ≤ shift (p g) s ⊔ shift (p h) t

variable {a b c : ∀ i, A i → ℝ} {p : (A ⇝ A) → L}

lemma Matching.third (hp : Matching p) (ha : Admissible w.U A.toFrame a)
    (hb : Admissible w.U A.toFrame b) (hc : Admissible w.U A.toFrame c)
    (r s t : ℝ)
    (h : ∀ i j, r + a i j ≤ max (s + b i j) (t + c i j) ∧
      s + b i j ≤ max (r + a i j) (t + c i j) ∧
      t + c i j ≤ max (r + a i j) (s + b i j)) :
    shift (p (dial A ha)) r ≤ shift (p (dial A hb)) s ⊔ shift (p (dial A hc)) t := by
  choose u v hu hv huv using fun i j => triangle_exp _ _ _ _ _ _ _ (w.temp_pos i)
    (h i j).1 (h i j).2.1 (h i j).2.2
  refine (shift_mono_left r (hp.add _ (phase A u hu ⨟ dial A hb)
    (phase A v hv ⨟ dial A hc) (s-r) (t-r) ?_)).trans_eq ?_
  · intro i
    simp only [mat_dial, mat_phase, expDiag, diagonal_mul_diagonal]
    ext j k
    by_cases e : j = k
    · subst k
      simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply_eq] using huv i j
    · simp [e]
  · beta_reduce
    rw [hp.phases, hp.phases, shift_sup, shift_shift, shift_shift,
      sub_add_cancel, sub_add_cancel]

lemma Matching.mono (hp : Matching p) (ha : Admissible w.U A.toFrame a)
    (hb : Admissible w.U A.toFrame b)
    (r s : ℝ) (h : ∀ i j, r + a i j ≤ s + b i j) :
    shift (p (dial A ha)) r ≤ shift (p (dial A hb)) s := by
  simpa using hp.third ha hb hb r s s fun i j => ⟨by simpa using h i j,
    le_max_right .., le_max_right ..⟩

lemma Matching.join (hp : Matching p) (ha : Admissible w.U A.toFrame a)
    (hb : Admissible w.U A.toFrame b) (hc : Admissible w.U A.toFrame c)
    (r s t : ℝ)
    (h : ∀ i j, r + a i j = max (s + b i j) (t + c i j)) :
    shift (p (dial A ha)) r = shift (p (dial A hb)) s ⊔ shift (p (dial A hc)) t :=
  le_antisymm (hp.third _ _ _ _ _ _ fun i j => by
    rw [h]
    exact ⟨le_rfl, le_max_of_le_left (le_max_left ..), le_max_of_le_left (le_max_right ..)⟩)
    (sup_le (hp.mono _ _ _ _ fun _ _ => by rw [h]; exact le_max_left ..)
      (hp.mono _ _ _ _ fun _ _ => by rw [h]; exact le_max_right ..))
end

section

variable {X : Reg ι} {u : Ultrafilter ι}

lemma Admissible.recenter {s : ∀ i, X i → ℝ} {C : ℝ}
    (h : ∀ᶠ i in u, 𝔼 j, (s i j)^2 ≤ C) :
    ∃ c : ℝ, Tendsto (fun i => 𝔼 j, s i j) u (𝓝 c) ∧
      Admissible u X (fun i j => s i j - c) := by
  have m : ∀ᶠ i in u, |𝔼 j, s i j| ≤ C+1 := by
    filter_upwards [h] with i hi
    calc
      _ ≤ 𝔼 j, |s i j| := Finset.abs_expect_le ..
      _ ≤ 𝔼 j, ((s i j)^2 + 1) := Finset.expect_le_expect fun j _ => by
        rw [← sq_abs]
        nlinarith [sq_nonneg (|s i j| - 1/2)]
      _ ≤ _ := by simpa [Finset.expect_add_distrib]
  obtain ⟨c, _, l⟩ := isCompact_Icc.ultrafilter_le_nhds' (u.map (fun i => 𝔼 j, s i j))
    (m.mono fun _ hi => abs_le.mp hi)
  change Tendsto _ _ _ at l
  refine ⟨c, l, ?_, 2 * (C + c^2), ?_⟩
  · simpa [Finset.expect_sub_distrib] using l.sub_const c
  · filter_upwards [h] with i hi
    calc
      _ ≤ 𝔼 j, 2 * ((s i j)^2 + c^2) := Finset.expect_le_expect fun j _ => by
        nlinarith [sq_nonneg (s i j + c)]
      _ ≤ _ := by simpa [← Finset.mul_expect, Finset.expect_add_distrib]

lemma Admissible.floor {s} (h : Admissible u X.toFrame s) (r : ℝ) :
    ∃ c : ℝ, Tendsto (fun i => 𝔼 j, max (s i j) r) u (𝓝 c) ∧
      Admissible u X (fun i j => max (s i j) r - c) := by
  obtain ⟨C,b⟩ := h.bdd
  apply recenter (C := C + r^2)
  filter_upwards [b] with i hi
  calc
    _ ≤ 𝔼 j, ((s i j)^2 + r^2) := Finset.expect_le_expect fun j _ => by
      rcases max_choice (s i j) r with e|e <;> rw [e] <;> nlinarith
    _ ≤ _ := by simpa [Finset.expect_add_distrib]

lemma Admissible.zero (F : Filter ι) (X : Frame ι) : Admissible F X 0 :=
  ⟨by simpa using tendsto_const_nhds, 0, by simp⟩

lemma dial_zero (A : ThermalReg w) : dial A (.zero _ _) = (idG : A ⇝ A) := by
  apply ext; funext i; simp [expDiag]

end

section

variable {L : Type*} [Lattice L] {H : Type*} [AddCommGroup H] [LinearOrder H]
  [IsOrderedAddMonoid H] [Ledger L H]
  {p : (A ⇝ A) → L}

lemma Matching.floor (hp : Matching p)
    {s} (h : Admissible w.U A.toFrame s) (r : ℝ) :
    ∃ (c : ℝ) (k : Admissible w.U A.toFrame (fun i j => max (s i j) r - c)),
      Tendsto (fun i => 𝔼 j, max (s i j - r) 0) w.U (𝓝 (c-r)) ∧
      p (dial A h) ⊔ shift (p idG) r = shift (p (dial A k)) c := by
  obtain ⟨c, l, k⟩ := h.floor r
  refine ⟨c, k, (l.sub_const r).congr ?_, ?_⟩
  · intro i
    simp only [show ∀ t : ℝ, max (t-r) 0 = max t r - r from fun t => by
      rw [← max_sub_sub_right, sub_self]]
    simp [Finset.expect_sub_distrib]
  · simpa only [shift_zero, dial_zero] using
      (hp.join k h (.zero _ _) c 0 r (by simp)).symm

end

section
variable {X : ThermalReg w → Type*}

/-- Phase invariance. -/
def PhaseInvariant [Wiring X] (x : X A) : Prop :=
  ∀ (f : ∀ i, A i → ℂ) (h : ∀ i j, ‖f i j‖ = 1), run (phase A f h) x = x

variable [Wires X] [∀ a, Lattice (X a)] [∀ a, Book (X a)] {x : X A}

lemma PhaseInvariant.matching (hx : PhaseInvariant x) (hs : SpanLaw X) :
    Matching (fun g => run g x) where
  phases _ _ _ := by rw [run_seq, hx]
  add _ _ _ _ _ e := hs.two _ _ _ _ _
    (.of_forall fun i => ⟨_, _, by rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)], by rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)], e i⟩) _

lemma PhaseInvariant.call_of_span (hx : PhaseInvariant x) (hs : SpanLaw X)
    (hv : ∀ (g : A ⇝ A), vol (run g x) = vol x)
    {s} (h : Admissible w.U A.toFrame s) (r : ℝ) :
    Tendsto (fun i => 𝔼 j, max (s i j - r) 0) w.U (𝓝 (call x (run (dial A h) x) r)) := by
  obtain ⟨c,k,l,e⟩ := (hx.matching hs).floor h r
  rw [run_id] at e
  rwa [call, gap, e, vol_shift, hv, vol_shift, add_sub_add_left_eq_sub]

end
