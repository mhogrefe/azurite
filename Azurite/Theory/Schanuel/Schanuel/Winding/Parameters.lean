/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Winding/Parameters.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Winding.Basic
public import Azurite.Theory.Schanuel.Schanuel.Window.Coordinates
public import Azurite.Theory.Schanuel.Schanuel.Presentation.BoundedInverse
public import Azurite.Theory.Schanuel.Schanuel.Pairing.Term
public import Azurite.Theory.Schanuel.Schanuel.Pairing.Evaluation
public import Azurite.Theory.Schanuel.Schanuel.Presentation.CellAction
public import Azurite.Theory.Schanuel.Schanuel.Presentation.CellRelations

set_option linter.all false -- as in the upstream build

section

/-!
# Boundedness of winding and batches

`Valid` is the condition on polynomial gates at a radius for the
center recovery estimate: bounded thermal cost of the gate and its
inverse around the circle. This will ensure pushes stay in cell
components, whether evaluated at phases or at a shift.

Also: pointwise floating implies a cross-block batch boundedSurj.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Winding

open OAI.Analysis.MatrixNorm

open Presentation Pairing Matrix Window Filter
open scoped Polynomial Kronecker Matrix.Norms.L2Operator

variable {ι : Type}

/-- Gate and inverse have thermal cost (fare) at most B around the circle. -/
def Valid (w : ThermalScale ι) (X : Reg ι) (r : ℝ) (g : ∀ i, PolyGate (X i)) (B : ℝ) : Prop :=
  ∀ θ : ι → Circle, BoundedSurj w X X (fun i => (Pairing.eval (r * (θ i : ℂ)) (g i)).val) B

variable {w : ThermalScale ι} {X Y : Reg ι} {r B : ℝ}

/-- Uniformize by selecting a counterexample pointwise. -/
lemma throughout {J : ι → Type*} [∀ i, Nonempty (J i)] {U : Filter ι}
    {p : ∀ i, J i → Prop} (h : ∀ s : ∀ i, J i, ∀ᶠ i in U, p i (s i)) :
    ∀ᶠ i in U, ∀ j, p i j := by
  have this (i) : ∃ j₀, p i j₀ → ∀ j, p i j := by
    by_cases g : ∀ j, p i j
    · exact ⟨Classical.ofNonempty, fun _ => g⟩
    push Not at g
    exact g.imp (fun _ hj k => (hj k).elim)
  choose s hs using this
  filter_upwards [h s] with i hi
  exact hs i hi

lemma boundedSurj_iff {M N : Mats X.toFrame X} (h : ∀ i, M i * N i = 1) :
    BoundedSurj w X X M B ↔ Fare w M B ∧ Fare w N B := by
  constructor
  · rintro ⟨-, f, N', h', f'⟩
    refine ⟨f, ?_⟩
    have : N = N' := funext fun i => left_inv_eq_right_inv
      (mul_eq_one_comm.mpr (h i)) (h' i)
    rwa [this]
  · rintro ⟨f,k⟩
    exact ⟨.refl _, f, N, h, k⟩

lemma boundedSurj_swap {M N : Mats X.toFrame X} (h : ∀ i, M i * N i = 1)
    (f : BoundedSurj w X X M B) : BoundedSurj w X X N B :=
  (boundedSurj_iff fun i => mul_eq_one_comm.mpr (h i)).mpr ((boundedSurj_iff h).mp f).symm

namespace Valid

variable {g : ∀ i, PolyGate (X i)}

lemma turn (h : Valid w X r g B) (θ : ι → Circle) :
    BoundedSurj w X X (fun i => (Pairing.eval (r * (θ i : ℂ)) (g i)).val) B := h θ

lemma iff_fare :
    Valid w X r g B ↔ ∀ θ : ι → Circle,
      Fare w (fun i => (Pairing.eval (r * (θ i : ℂ)) (g i)).val) B ∧
      Fare w (fun i => (Pairing.eval (r * (θ i : ℂ)) ((g i)⁻¹)).val) B :=
  forall_congr' fun θ => boundedSurj_iff fun i => by simp

lemma inv (h : Valid w X r g B) : Valid w X r (fun i => (g i)⁻¹) B :=
  fun θ => boundedSurj_swap (fun i => by simp) (h θ)

lemma mono {B' : ℝ} (h : Valid w X r g B) (e : B ≤ B') : Valid w X r g B' :=
  fun θ => (h θ).mono e

lemma bound (h : Valid w X r g B) {s : ℝ} (hs : B < s) :
    ∀ᶠ i in w.U, ∀ z : Circle,
      ‖(Pairing.eval (r * (z : ℂ)) (g i)).val‖ ≤ Real.exp (s / w.temp i) :=
  throughout fun θ => (h θ).fare s hs

variable (n : ι → ℕ) [∀ i, NeZero (n i)]

omit [∀ i, NeZero (n i)] in
lemma fare_wind (h : Valid w X r g B) : Fare w (fun i => wind r (n i) (g i).val) B := by
  intro s hs
  filter_upwards [h.bound hs] with i hi
  exact wind_norm_le _ _ _ (Real.exp_pos _).le hi

omit [∀ i, NeZero (n i)] in
lemma fare_loop (h : Valid w X r g B) : Fare w (fun i => loop r (n i) (g i).val) B := by
  intro s hs
  filter_upwards [h.bound hs] with i hi
  exact loop_norm_le _ _ _ (Real.exp_pos _).le hi

lemma boundedSurj_wind (h : Valid w X r g B) :
    BoundedSurj w ((rack n).prod X) ((rack n).prod X) (fun i => wind r (n i) (g i).val) B :=
  ⟨.refl _, h.fare_wind n, _, fun i => by rw [← wind_mul, Units.mul_inv, wind_one],
    h.inv.fare_wind n⟩

lemma boundedSurj_loop (h : Valid w X r g B) :
    BoundedSurj w ((rack n).prod X) ((rack n).prod X) (fun i => loop r (n i) (g i).val) B :=
  ⟨.refl _, h.fare_loop n, _, fun i => by rw [← loop_mul, Units.mul_inv, loop_one],
    h.inv.fare_loop n⟩

end Valid

section Batches

private lemma exists_minimal_right {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (M : Matrix B A ℂ) (h : ∃ N : Matrix A B ℂ, M * N = 1) :
    ∃ N : Matrix A B ℂ, M * N = 1 ∧ ∀ N' : Matrix A B ℂ, M * N' = 1 → ‖N‖ ≤ ‖N'‖ := by
  have := FiniteDimensional.proper ℂ (Matrix A B ℂ)
  have c : IsClosed {N : Matrix A B ℂ | M * N = 1} :=
    isClosed_eq (continuous_const.matrix_mul continuous_id) continuous_const
  obtain ⟨N, hN, e⟩ := c.exists_infDist_eq_dist h 0
  refine ⟨N, hN, fun N' hN' => ?_⟩
  rw [← dist_zero_left, ← e, ← dist_zero_left]
  exact Metric.infDist_le_dist_of_mem hN'

variable {J : Reg ι}

lemma fare_block {X Y : ι → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)]
    {M : ∀ i, J i → Matrix (Y i) (X i) ℂ}
    (h : ∀ j : ∀ i, J i, Fare w (fun i => M i (j i)) B) :
    Fare w (fun i => rowBlockDiagonal (M i)) B := by
  intro s hs
  have all : ∀ᶠ i in w.U, ∀ j, ‖M i j‖ ≤ Real.exp (s / w.temp i) :=
    throughout fun j => h j s hs
  filter_upwards [all] with i hi
  rw [l2_norm_rowBlockDiagonal]
  exact (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr hi

lemma boundedSurj_block {M : ∀ i, J i → Matrix (Y i) (X i) ℂ}
    (h : ∀ j : ∀ i, J i, BoundedSurj w X Y (fun i => M i (j i)) B) :
    BoundedSurj w (J.prod X) (J.prod Y) (fun i => rowBlockDiagonal (M i)) B := by
  classical
  let u : ∀ i, J i := fun i => Classical.ofNonempty
  refine ⟨(ComparableDims.refl _).prod (h u).peer, fare_block (J := J) (fun j => (h j).fare), ?_⟩
  have good (i) (j : J i) : ∃ N : Matrix (X i) (Y i) ℂ, M i j * N = 1 := by
    obtain ⟨N, hN, -⟩ := (h (Function.update u i j)).has_right
    exact ⟨N i, by simpa using hN i⟩
  choose N hN minimal using fun i j => exists_minimal_right (M i j) (good i j)
  refine ⟨(fun i => rowBlockDiagonal (N i)), fun i => ?_, fare_block (J := J) (fun j => ?_)⟩
  · rw [← rowBlockDiagonal_mul]
    simp only [hN, rowBlockDiagonal_one]
  · obtain ⟨N', hN', k⟩ := (h j).has_right
    exact k.toll.of_le fun i => minimal _ _ _ (hN' i)

lemma boundedSurj_dft (n : ι → ℕ) [∀ i, NeZero (n i)] :
    BoundedSurj w (rack n) (rack n) (fun i => dft (n i)) 0 :=
  .orth (.refl _) fun _ => dft_mul_conjTranspose _

lemma boundedSurj_dft_adjoint (n : ι → ℕ) [∀ i, NeZero (n i)] :
    BoundedSurj w (rack n) (rack n) (fun i => (dft (n i))ᴴ) 0 :=
  boundedSurj_swap (fun _ => dft_mul_conjTranspose _) (boundedSurj_dft n)

lemma boundedSurj_spin {n : ι → ℕ} [∀ i, NeZero (n i)]
    {M : ∀ i, Fin (n i) → Matrix (Y i) (X i) ℂ}
    (h : ∀ j : ∀ i, Fin (n i), BoundedSurj w X Y (fun i => M i (j i)) B) :
    BoundedSurj w ((rack n).prod X) ((rack n).prod Y) (fun i => spin (n i) (M i)) B :=
  (((boundedSurj_dft_adjoint n).kron_one X).trans
    ((boundedSurj_block (J := rack n) h).trans ((boundedSurj_dft n).kron_one Y))).mono (by simp)

end Batches

end OAI.NumberTheory.Transcendence.Schanuel.Winding
end

end

section

/-!
# Localizing the seam discrepancy

If the gate degree (and that of its inverse) costs at most fraction α of
the mode count, the relative gate `loop⁻¹ * wind` acts trivially off a seam
of asymptotic width fraction 2α. See `seam`.

Bookkeeping uses an orthogonal projection onto a smaller register.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Winding

open Matrix Window Presentation Pairing Filter Topology
open scoped Polynomial Kronecker

/-! ### Localized operators -/

section
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]

/-- Projector onto bulk when p projects onto seam. -/
def bulk (p : Matrix Y X ℂ) : Matrix X X ℂ :=
  1 - pᴴ * p

/-- The matrix is trivial on bulk, on both sides. -/
def Localized (p : Matrix Y X ℂ) (M : Matrix X X ℂ) : Prop :=
  bulk p * M = bulk p ∧ M * bulk p = bulk p

/-- Compression to seam. -/
def compress (p : Matrix Y X ℂ) (M : Matrix X X ℂ) : Matrix Y Y ℂ :=
  p * M * pᴴ

variable {p : Matrix Y X ℂ} {M : Matrix X X ℂ}

lemma Localized.commutes (h : Localized p M) : (pᴴ * p) * M = M * (pᴴ * p) := by
  have e := h.1.trans h.2.symm
  simpa [bulk, Matrix.mul_sub, Matrix.sub_mul] using e

variable [DecidableEq Y]

lemma Localized.drop (h : Localized p M) (hp : p * pᴴ = 1) :
    p * M = compress p M * p := by
  rw [compress, Matrix.mul_assoc, Matrix.mul_assoc, ← h.commutes,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hp, Matrix.one_mul]

lemma Localized.includeMat (h : Localized p M) (hp : p * pᴴ = 1) :
    M * pᴴ = pᴴ * compress p M := by
  rw [compress, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.commutes,
    Matrix.mul_assoc, Matrix.mul_assoc, hp, Matrix.mul_one]

lemma Localized.compress_inverse (h : Localized p M) (hp : p * pᴴ = 1)
    {N : Matrix X X ℂ} (hi : M * N = 1) :
    compress p M * compress p N = 1 := by
  rw [show compress p N = p * N * pᴴ from rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h.drop hp,
    Matrix.mul_assoc p, hi, Matrix.mul_one, hp]

end

variable {ι : Type} {w : ThermalScale ι}

lemma boundedSurj_compress {X Y : Reg ι} {p : Mats Y.toFrame X} {M} {b}
    (hp : ∀ i, p i * (p i)ᴴ = 1) (hloc : ∀ i, Localized (p i) (M i))
    (hf : BoundedSurj w X X M b) : BoundedSurj w Y Y (fun i => compress (p i) (M i)) b := by
  obtain ⟨N,hN,hF⟩ := hf.has_right
  have e : Fare w p 0 := .orth hp
  exact ⟨.refl _,
    ((e.mul hf.fare).mul e.conjTranspose).mono (by simp), _,
    fun i => (hloc i).compress_inverse (hp i) (hN i),
    ((e.mul hF).mul e.conjTranspose).mono (by simp)⟩

section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]

omit [Fintype X] in
open Classical in
lemma bulk_rd (f : Y → X) (hf : Function.Injective f) :
    bulk (rd f) = diagonal (fun x => if x ∈ Set.range f then 0 else 1) := by
  ext i j
  by_cases h : i ∈ Set.range f
  · obtain ⟨a, rfl⟩ := h
    simp only [bulk, Matrix.sub_apply, Matrix.mul_apply, rd_adjoint_apply, hf.eq_iff, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [rd_apply, Matrix.one_apply, diagonal_apply]
  · simp [bulk, Matrix.mul_apply, rd_apply, show ∀ k, f k ≠ i from fun _ e => h ⟨_,e⟩,
      Matrix.one_apply, diagonal_apply]

lemma localized_rd (f : Y → X) (hf : Function.Injective f) {M : Matrix X X ℂ}
    (h : ∀ i j, i ∉ Set.range f ∨ j ∉ Set.range f →
      M i j = (1 : Matrix X X ℂ) i j) :
    Localized (rd f) M := by
  constructor
  · conv_rhs => rw [← Matrix.mul_one (bulk (rd f))]
    ext i j
    rw [bulk_rd f hf, diagonal_mul, diagonal_mul]
    by_cases hi : i ∈ Set.range f
    · simp [hi]
    rw [h _ _ (Or.inl hi)]
  · conv_rhs => rw [← Matrix.one_mul (bulk (rd f))]
    ext i j
    rw [bulk_rd f hf, mul_diagonal, mul_diagonal]
    by_cases hj : j ∈ Set.range f
    · simp [hj]
    rw [h _ _ (Or.inr hj)]

end

/-! ### Relative gate and seam -/

section
variable {X : Type} [Fintype X] [DecidableEq X]

/-- Relative gate carrying the seam operator, so that
`loop * relative = wind`. -/
def relative (r : ℝ) (n : ℕ) (g : PolyGate X) : Matrix (Fin n × X) (Fin n × X) ℂ :=
  loop r n (g⁻¹).val * wind r n g.val

lemma loop_relative (r : ℝ) (n : ℕ) (g : PolyGate X) :
    loop r n g.val * relative r n g = wind r n g.val := by
  rw [relative, ← Matrix.mul_assoc, ← loop_mul, Units.mul_inv, loop_one, Matrix.one_mul]

variable {n d : ℕ}

/-- Read first and last d positions. -/
def edge (h : 2*d ≤ n) (i : Fin (2*d)) : Fin n :=
  ⟨if i.val < d then i.val else i.val + (n - 2*d), by split <;> omega⟩

lemma edge_inj (h : 2*d ≤ n) : Function.Injective (edge h) := by
  intro i j he
  simp only [Fin.ext_iff, edge] at he ⊢
  split_ifs at he <;> omega

omit [Fintype X] [DecidableEq X] in
lemma outside_edge (h : 2*d ≤ n) (i : Fin n × X)
    (hi : i ∉ Set.range (Prod.map (edge h) id)) :
    d ≤ i.1.val ∧ i.1.val + d < n := by
  constructor
  · by_contra! e
    exact hi ⟨(⟨i.1.val, by omega⟩, i.2),
      Prod.ext (Fin.ext (ite_eq_left e)) rfl⟩
  · by_contra! e
    apply hi
    refine ⟨(⟨i.1.val - (n - 2*d), by omega⟩, i.2), Prod.ext (Fin.ext ?_) rfl⟩
    simp only [Prod.map_fst, edge]
    split <;> omega

lemma localized_relative (r : ℝ) (h : 2*d ≤ n) (g : PolyGate X)
    (hg : ∀ x y, (g.val x y).natDegree ≤ d)
    (hg' : ∀ x y, ((g⁻¹).val x y).natDegree ≤ d) :
    Localized (rd (edge h) ⊗ₖ (1 : Matrix X X ℂ)) (relative r n g) := by
  rw [rd_tensor]
  apply localized_rd _ ((edge_inj h).prodMap Function.injective_id)
  intro i j e
  exact off_seam_relative r n _ _ g.inv_mul d hg' hg _ _
    (e.imp (fun hi => (outside_edge h _ hi).1) (fun hj => (outside_edge h _ hj).2))

end

lemma localized_one {X : Type} [Fintype X] [DecidableEq X] (M : Matrix X X ℂ) :
    Localized (1 : Matrix X X ℂ) M := by simp [Localized, bulk]

variable {X : Reg ι} {g : ∀ i, PolyGate (X i)} {r B : ℝ}

lemma Valid.boundedSurj_relative (h : Valid w X r g B) (n : ι → ℕ) [∀ i, NeZero (n i)] :
    BoundedSurj w ((rack n).prod X) ((rack n).prod X)
      (fun i => relative r (n i) (g i)) (B+B) :=
  (h.boundedSurj_wind n).trans (h.inv.boundedSurj_loop n)

/-- The small degree hypothesis. -/
def Thin (w : ThermalScale ι) (X : Reg ι) (g : ∀ i, PolyGate (X i))
    (n : ι → ℕ) (a : ℝ) : Prop :=
  ∀ᶠ i in w.U, ∀ x y,
    ((g i).val x y).natDegree ≤ a * (n i : ℝ) ∧
    (((g i)⁻¹).val x y).natDegree ≤ a * (n i : ℝ)

/-- Localization to a seam of relative size twice the degree fraction. -/
lemma seam {n : ι → ℕ} [∀ i, NeZero (n i)] {a : ℝ}
    (h : Thin w X g n a) (ha : 0 < a) (ha' : 2*a ≤ 1)
    (hn : Tendsto n w.U atTop) (r : ℝ) :
    ∃ (J : Reg ι) (p : Mats J.toFrame (rack n)),
      Tendsto (fun i => J.dim i / (rack n).dim i) w.U (𝓝 (2*a)) ∧
      (∀ i, p i * (p i)ᴴ = 1) ∧
      (∀ i, Localized (p i ⊗ₖ (1 : Matrix (X i) (X i) ℂ)) (relative r (n i) (g i))) := by
  let d i := ⌊a * (n i : ℝ)⌋₊
  have hd (i) : 2*d i ≤ n i := by
    have hd : (d i : ℝ) ≤ a * (n i : ℝ) := Nat.floor_le (by positivity)
    exact_mod_cast (show 2*(d i : ℝ) ≤ n i by
      linarith only [hd, mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (n i))])
  let good (i) := 0 < d i ∧
    (∀ x y, ((g i).val x y).natDegree ≤ d i) ∧
    (∀ x y, (((g i)⁻¹).val x y).natDegree ≤ d i)
  have hn' : Tendsto (fun i => (n i : ℝ)) w.U atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hgood : ∀ᶠ i in w.U, good i := by
    filter_upwards [h, (hn'.const_mul_atTop ha).eventually (eventually_ge_atTop 1)] with i hi h1
    exact ⟨Nat.floor_pos.mpr h1, fun x y => Nat.le_floor (hi x y).1,
      fun x y => Nat.le_floor (hi x y).2⟩
  have main (i) : ∃ m : ℕ, ∃ p : Matrix (Fin m) (Fin (n i)) ℂ,
      NeZero m ∧ (good i → m = 2*d i) ∧ p * pᴴ = 1 ∧
      Localized (p ⊗ₖ (1 : Matrix (X i) (X i) ℂ)) (relative r (n i) (g i)) := by
    by_cases hi : good i
    · exact ⟨_, rd (edge (hd i)), ⟨(Nat.mul_pos (by decide) hi.1).ne'⟩, fun _ => rfl,
        rd_epi _ (edge_inj (hd i)), localized_relative _ _ (g i) hi.2.1 hi.2.2⟩
    · refine ⟨n i, 1, inferInstance, fun h => (hi h).elim, by simp, ?_⟩
      rw [one_kronecker_one]
      exact localized_one _
  choose m p hm hq hpp hp using main
  refine ⟨rack m, p, ?_, hpp, hp⟩
  apply (((tendsto_nat_floor_mul_div_atTop ha.le).comp hn').const_mul (2 : ℝ)).congr'
  filter_upwards [hgood] with i hi
  rw [rack_dim, rack_dim, hq i hi, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
  rfl

end OAI.NumberTheory.Transcendence.Schanuel.Winding
end

end

/-!
# Readings and parameters for the center recovery estimate

`turn` and `wound`: ordinary (phase) and nilpotent reading of a gate
over a cell. `orbit` uses the cyclic shift in place of nilpotent.
These are total functions, arbitrary if the matrix cannot be used;
see Spec for use on `Valid` inputs.

`WidthOK`: elementary parameter conditions ensuring adequate guard for
discarding the upper spill, on most windows; and enough (but not too
many) samples.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Winding

open Window Presentation Filter Topology

variable {ι : Type}

abbrev length (P : ℕ) (m : ι → ℕ) (i : ι) : ℕ := P * m i

/-- Width conditions for center recovery. `u` and `v` are negative logarithms
of two radii. `ε` is the error unit; `L` a strip bound. `P` windows, each of
width `m`. Also require positive widths (NeZero). -/
structure WidthOK (w : ThermalScale ι) (P : ℕ) (m : ι → ℕ) (u v L ε : ℝ) : Prop where
  u_pos : 0 < u
  uv : u ≤ v
  one_L : 1 ≤ L
  pos : 0 < ε
  small : ε ≤ 1
  short : ∀ᶠ i in w.U, w.temp i * m i * v ≤ ε^2/L
  long : ∀ᶠ i in w.U, 1000 * L^3/ε^2 ≤ w.temp i * length P m i * u

variable {w : ThermalScale ι} {P : ℕ} {m : ι → ℕ} {u v L ε : ℝ}

/-- Windows with adequate spill guard. -/
def Good (L ε : ℝ) (p : Fin P) : Prop :=
  ε^2 * P ≤ 200 * L^2 * (P - (p.val : ℝ))

namespace WidthOK

variable (h : WidthOK w P m u v L ε)
include h

lemma L_pos : 0 < L := one_pos.trans_le h.one_L
lemma v_pos : 0 < v := h.u_pos.trans_le h.uv
lemma fee_pos : 0 < ε^2/L := div_pos (sq_pos_of_pos h.pos) h.L_pos
lemma fee_le : ε^2/L ≤ ε :=
  (div_le_iff₀ h.L_pos).mpr (by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (h.small.trans h.one_L) h.pos.le)

lemma length_tendsto : Tendsto (length P m) w.U atTop := by
  have ht : Tendsto w.temp w.U (𝓝 0) :=
    squeeze_zero (fun i => (w.temp_pos i).le) w.temp_le w.eps_lim
  apply tendsto_atTop.2
  intro n
  have ht' : Tendsto (fun i => w.temp i * n * u) w.U (𝓝 0) := by
    simpa using (ht.mul_const (n : ℝ)).mul_const u
  have hb : 0 < 1000 * L^3/ε^2 :=
    div_pos (mul_pos (by norm_num) (pow_pos h.L_pos _)) (sq_pos_of_pos h.pos)
  filter_upwards [h.long, ht'.eventually (ge_mem_nhds hb)] with i hi hn
  exact_mod_cast le_of_mul_le_mul_left
    (le_of_mul_le_mul_right (hn.trans hi) h.u_pos) (w.temp_pos i)

lemma mild_belt [NeZero P] [∀ i, NeZero (m i)] (heat : w.temp = w.eps) :
    w.pace.Mild (fun i => Real.log ((belt P m).dim i)) := by
  apply Pace.mild_log_of_poly (r := 1) (C := P * (ε^2/L/v)) zero_le_one
  filter_upwards [h.short] with i hi
  refine ⟨(belt P m).dim_pos i, ?_⟩
  rw [Real.rpow_neg (w.eps_pos i).le, Real.rpow_one, mul_assoc, ← div_eq_mul_inv]
  have q : (m i : ℝ) ≤ ε^2/L/v/w.eps i :=
    (le_div_iff₀' (w.eps_pos i)).mpr ((le_div_iff₀ h.v_pos).mpr (by rwa [← heat]))
  rw [rack_dim (length P m), Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left q (by positivity)

private lemma guard_calc {n d t : ℝ}
    (gp : ε^2 * n ≤ 200 * L^2 * d)
    (hl : 1000 * L^3/ε^2 ≤ t * n)
    (ht : 0 ≤ t) :
    5*L ≤ t*d := by
  have q := mul_pos (show (0:ℝ) < 200 by norm_num) (sq_pos_of_pos h.L_pos)
  apply le_of_mul_le_mul_left _ q
  calc
    _ = 1000 * L^3 := by ring
    _ ≤ t * n * ε^2 := (div_le_iff₀ (sq_pos_of_pos h.pos)).mp hl
    _ = t * (ε^2 * n) := by ring
    _ ≤ t * _ := mul_le_mul_of_nonneg_left gp ht
    _ = _ := by ring

lemma guard {p : Fin P} (gp : Good L ε p) {v' : ℝ} (hv : u ≤ v') :
    ∀ᶠ i in w.U, 4*L ≤ w.temp i * ((P - (p.val:ℝ) - 1) * m i * v') := by
  filter_upwards [h.short, h.long] with i hi hi'
  have gt := h.guard_calc (t := w.temp i * m i * u) gp (by
    convert hi' using 1
    unfold length
    push_cast
    ring) (mul_nonneg (mul_nonneg (w.temp_pos i).le (by positivity)) h.u_pos.le)
  have nn : 0 ≤ P - (p.val:ℝ) - 1 :=
    sub_nonneg.mpr (le_sub_iff_add_le'.mpr (by exact_mod_cast p.isLt))
  have jt : w.temp i * m i * u ≤ L :=
    (mul_le_mul_of_nonneg_left h.uv (mul_nonneg (w.temp_pos i).le (by positivity))).trans
      (hi.trans (h.fee_le.trans (h.small.trans h.one_L)))
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv
    (mul_nonneg nn (Nat.cast_nonneg (m i)))) (w.temp_pos i).le)
  linear_combination gt + jt

omit h in
open Classical in
lemma bad_card :
    200 * L^2 * (({p : Fin P | ¬Good L ε p} : Finset _).card : ℝ) ≤ ε^2 * P := by
  let s : Finset (Fin P) := {p : Fin P | ¬Good L ε p}
  change 200 * L^2 * (s.card : ℝ) ≤ ε^2 * P
  rcases s.eq_empty_or_nonempty with h0 | hs
  · rw [h0, Finset.card_empty, Nat.cast_zero, mul_zero]
    positivity
  let p := s.min' hs
  have ne := (Finset.mem_filter.mp (s.min'_mem hs)).2
  apply le_trans _ (not_le.mp ne).le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Nat.cast_sub p.isLt.le, ← Fin.card_Ici]
  exact Nat.cast_le.mpr <| Finset.card_le_card fun _ hp =>
    Finset.mem_Ici.mpr (Finset.min'_le _ _ hp)

/-- A deficit costing at most 10 L per window, and nonpositive on
good windows, costs at most ε²/L per window on average. -/
lemma deficit_sum (d : Fin P → ℝ) (b : ∀ p, d p ≤ 10*L)
    (k : ∀ p, Good L ε p → d p ≤ 0) :
    ∑ p, d p ≤ P * (ε^2/L) := by
  classical
  have q : (∑ p, d p) ≤ ∑ p : Fin P, if ¬Good L ε p then 10*L else 0 := by
    apply Finset.sum_le_sum
    intro p _
    split
    · exact b p
    · exact k p (not_not.mp ‹_›)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at q
  apply q.trans
  rw [← mul_div_assoc]
  apply (le_div_iff₀ h.L_pos).mpr
  have t := bad_card (P := P) (L := L) (ε := ε)
  have nn : 0 ≤ (ε^2 * P) := by positivity
  linear_combination t/20 + nn*19/20

end WidthOK

open ShiftedLattice Circuit Pairing

variable {W : Env ι} {X Y : ThermalReg W.thermalScale} [Sound]

/-- Cell push when it exists (else arbitrary). -/
def takeImage (Y : ThermalReg W.thermalScale) (x : Cell W X) (M : Mats Y.toFrame X) : Cell W Y :=
  Classical.epsilon fun y => Pushes x y M

/-- Read at the given phase. -/
def turn (r : ℝ) (θ : ι → Circle) (g : ∀ i, PolyGate (X i))
    (x : Cell W X) : Cell W X :=
  takeImage X x fun i => (Pairing.eval (r * (θ i : ℂ)) (g i)).val

variable [HasCellAction]

/-- Modes register. -/
abbrev modes (W : Env ι) (n : ι → ℕ) [∀ i, NeZero (n i)] : ThermalReg W.thermalScale :=
  (rack n).post W

/-- Repeat over the modes. -/
abbrev motif (n : ι → ℕ) [∀ i, NeZero (n i)] (x : Cell W X) :
    Cell W (modes W n ◇ X) :=
  cellO W (modes W n) ⊠ x

variable (n : ι → ℕ) [∀ i, NeZero (n i)]

lemma vol_motif (x : Cell W X) : vol (motif n x) = vol x := by
  rw [motif, LatticeAction.vol_pack, vol_cellO, zero_add]

/-- Adjoin a spectator on the right. -/
abbrev adjoin {A : ThermalReg W.thermalScale} (z : Cell W (A ◇ X)) (b : Cell W Y) :
    Cell W (A ◇ X ◇ Y) :=
  run assocG (z ⊠ b)

lemma adjoin_motif (x : Cell W X) (b : Cell W Y) :
    adjoin (motif n x) b = motif n (x ⊠ b) :=
  run_assoc ..

lemma dist_adjoin {A : ThermalReg W.thermalScale} (x y : Cell W (A ◇ X)) (b : Cell W Y) :
    dist (adjoin x b) (adjoin y b) = dist x y := by simp [adjoin]

/-- Nilpotent reading. -/
def wound (r : ℝ) (n : ι → ℕ) [∀ i, NeZero (n i)]
    (g : ∀ i, PolyGate (X i)) (x : Cell W X) : Cell W (modes W n ◇ X) :=
  takeImage _ (motif n x) fun i => wind r (n i) (g i).val

/-- Cyclic reading. -/
def orbit (r : ℝ) (n : ι → ℕ) [∀ i, NeZero (n i)]
    (g : ∀ i, PolyGate (X i)) (x : Cell W X) : Cell W (modes W n ◇ X) :=
  takeImage _ (motif n x) fun i => loop r (n i) (g i).val

/-- Inputs to a reading. No bounds yet. Same term, states, gates and
radius will be used in all three readings. -/
structure ModeSeries (W : Env ι) [Sound] (X : ThermalReg W.thermalScale) where
  α : Type*
  r : ℝ
  x : α → Cell W X
  g : α → ∀ i, PolyGate (X i)
  term : Term α

namespace ModeSeries

variable (S : ModeSeries W X)

/-- Circle reading. -/
abbrev point (θ : ι → Circle) : Cell W X :=
  S.term.read fun i => turn S.r θ (S.g i) (S.x i)

/-- Nilpotent reading. -/
abbrev nil (S : ModeSeries W X) (n : ι → ℕ) [∀ i, NeZero (n i)] : Cell W (modes W n ◇ X) :=
  S.term.read fun i => wound S.r n (S.g i) (S.x i)

/-- Cyclic reading. -/
abbrev cyclic (S : ModeSeries W X) (n : ι → ℕ) [∀ i, NeZero (n i)] : Cell W (modes W n ◇ X) :=
  S.term.read fun i => orbit S.r n (S.g i) (S.x i)

/-- Bound conditions on the reading.

* Uniform cost bound B on the phase gates and inverses; state distances
  bounded by B.
* Fractional degree at most a.
* Error budget ε covers these times the term size. -/
structure Tuned (n : ι → ℕ) (ε B a : ℝ) : Prop where
  one_B : 1 ≤ B
  a_pos : 0 < a
  budget : a * S.term.size * B^2 ≤ ε^2/16
  bounded : ∀ i ∈ S.term.support, dist (S.x i) (cellO W X) ≤ B
  valid : ∀ i ∈ S.term.support, Valid W.thermalScale X S.r (S.g i) B
  thin : ∀ i ∈ S.term.support, Thin W.thermalScale X (S.g i) n a

end ModeSeries
end OAI.NumberTheory.Transcendence.Schanuel.Winding
