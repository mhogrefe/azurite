/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Winding/Support.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Window.Average
public import Azurite.Theory.Schanuel.Schanuel.Presentation.SumTransfer
public import Azurite.Theory.Schanuel.Schanuel.Presentation.CellPush
public import Azurite.Theory.Schanuel.Schanuel.Presentation.CellMaps
public import Azurite.Theory.Schanuel.Schanuel.Winding.Parameters
public import Azurite.Theory.Schanuel.Schanuel.Winding.Basic
public import Azurite.Theory.Schanuel.Schanuel.Window.Coordinates
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Azurite.Theory.Schanuel.Schanuel.Winding.Center
public import Azurite.Theory.Schanuel.Schanuel.Winding.Image

set_option linter.all false -- as in the upstream build

section

/-!
# Fourier batches

`Grid n x y` says that after inverse Fourier transform, `y` agrees
with batch samples `x` on the ultrafamily of grids. This module records
rules for building grids and for transferring volume and distance
estimates to a grid.
-/

@[expose] public noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

open OAI.Analysis.MatrixNorm

open Presentation Batch Window Circuit Matrix Filter ShiftedLattice Pairing
open scoped Kronecker

variable {ι : Type} {W : Env ι} {X Y : ThermalReg W.thermalScale}
variable [Sound]

namespace Presentation.Batch.Tabulates

lemma constant [HasCellAction] (J : Reg ι) (x : Cell W X) :
    Tabulates J (fun _ => x) (cellO W (J.post W) ⊠ x) := by
  obtain ⟨p, hp, ep⟩ := x.small
  rw [Tabulates, Cell.pack_val _ _ (Rep.small_origin ..) hp rfl ep.symm, ← Rep.rescale_lat]
  exact ⟨_, _, laced_repeat J X p _ (fun _ => rfl), fun _ => ep, rfl⟩

lemma pushes {J : Reg ι} {x : Index J → Cell W X} {z : Index J → Cell W Y}
    {y : Cell W ((J.post W).prod X)} {b : Cell W ((J.post W).prod Y)}
    (h : Tabulates J x y)
    (M : ∀ i, J i → Matrix (Y i) (X i) ℂ)
    (k : ∀ j, Pushes (x j) (z j) (fun i => M i (j i)))
    (f : Pushes y b (fun i => rowBlockDiagonal (M i))) :
    Tabulates J z b := by
  classical
  let u : Index J := fun _ => Classical.ofNonempty
  have hs (i) (t) : Surj (M i t) := by
    simpa using (k (Function.update u i t)).surj i
  exact h.push (k u).peer.fits M hs f.surj (fun j => (k j).push) f.push

end Presentation.Batch.Tabulates

namespace Winding

variable [HasCellAction]
variable (n : ι → ℕ) [∀ i, NeZero (n i)]

/-- Inverse Fourier gate. -/
abbrev idftG (X : ThermalReg W.thermalScale) : modes W n ◇ X ⇝ modes W n ◇ X :=
  MatrixIso.unitary _ (fun i => (dft (n i))ᴴ)
    (fun i => by rw [conjTranspose_conjTranspose, dft_conjTranspose_mul]) ⨷ idG

lemma idft_motif (x : Cell W X) :
    run (idftG n X) (motif n x) = motif n x := by
  rw [motif, idftG, run_par, run_id, ← Cell.base_eq, MatrixIso.run_unitary_base]

abbrev Coord := Index (rack n)

abbrev phases (j : Coord n) : ι → Circle := fun i => sample (j i)

/-- `y` tabulates `x` in Fourier basis. -/
def Grid (x : Coord n → Cell W X) (y : Cell W (modes W n ◇ X)) : Prop :=
  Tabulates (rack n) x (run (idftG n X) y)

namespace Grid

lemma constant (x : Cell W X) : Grid n (fun _ => x) (motif n x) := by
  rw [Grid, idft_motif]
  exact .constant _ _

variable {n} {x x' : Coord n → Cell W X} {y y' : Cell W (modes W n ◇ X)}

lemma pushes {z : Coord n → Cell W Y} {b : Cell W (modes W n ◇ Y)}
    (h : Grid n x y)
    (M : ∀ i, Fin (n i) → Matrix (Y i) (X i) ℂ)
    (k : ∀ j, Pushes (x j) (z j) (fun i => M i (j i)))
    (f : Pushes y b (fun i => spin (n i) (M i))) :
    Grid n z b := by
  refine Tabulates.pushes h M k ?_
  have g := (Cell.pushes_run (idftG n X) y).inverse (U := fun i => dft (n i) ⊗ₖ 1)
    (fun i => by rw [MatrixIso.mat_par, MatrixIso.mat_idG, MatrixIso.mat_unitary,
      ← mul_kronecker_mul, dft_mul_conjTranspose, Matrix.mul_one, one_kronecker_one])
  apply ((g.trans f).trans (Cell.pushes_run (idftG n Y) b)).congr
  intro i
  rw [MatrixIso.mat_par, MatrixIso.mat_idG, MatrixIso.mat_unitary, spin]
  rw [Matrix.mul_assoc, ← mul_kronecker_mul, dft_conjTranspose_mul, Matrix.mul_one,
    one_kronecker_one, Matrix.mul_one, ← Matrix.mul_assoc, ← mul_kronecker_mul,
    dft_conjTranspose_mul, Matrix.mul_one, one_kronecker_one, Matrix.one_mul]

lemma sup (h : Grid n x y) (k : Grid n x' y') :
    Grid n (fun j => x j ⊔ x' j) (y ⊔ y') := by
  rw [Grid, LatticeAction.run_sup]
  exact Tabulates.sup h k

lemma inf (h : Grid n x y) (k : Grid n x' y') :
    Grid n (fun j => x j ⊓ x' j) (y ⊓ y') := by
  rw [Grid, LatticeAction.run_inf]
  exact Tabulates.inf h k

lemma shift (h : Grid n x y) (s : ℝ) :
    Grid n (fun j => ShiftedLattice.shift (x j) s) (ShiftedLattice.shift y s) := by
  rw [Grid, LatticeAction.run_shift]
  exact Tabulates.shift h s

lemma read {α : Type*} (T : Term α) {x : Coord n → α → Cell W X}
    {y : α → Cell W (modes W n ◇ X)}
    (h : ∀ a ∈ T.support, Grid n (fun j => x j a) (y a)) :
    Grid n (fun j => T.read (x j)) (T.read y) := by
  induction T with
  | leaf a t => exact (h a (by simp)).shift t
  | sup _ _ l r =>
    exact (l fun _ i => h _ (by simp [i])).sup (r fun _ i => h _ (by simp [i]))
  | inf _ _ l r =>
    exact (l fun _ i => h _ (by simp [i])).inf (r fun _ i => h _ (by simp [i]))

lemma strip (h : Grid n x y) (k : Grid n x' y') (hc : Cheap W.toPace (rack n))
    {r : ℝ} (g : ∀ j, Strip (x j) (x' j) r) : Strip y y' r := by
  rw [← LatticeAction.strip_run (idftG n X)]
  exact Tabulates.strip h k hc g

lemma volume (h : Grid n x y) (hc : Cheap W.toPace (rack n)) :
    Mean W.U (rack n) (fun j => vol (x j)) (vol y) := by
  rw [← LatticeAction.vol_run (idftG n X)]
  exact Tabulates.volume h hc

lemma dist_sq_le (h : Grid n x y) (k : Grid n x' y') (hc : Cheap W.toPace (rack n))
    {a : Coord n → ℝ} {b : ℝ} (hm : Mean W.U (rack n) a b)
    (g : ∀ j, dist (x j) (x' j) ^ 2 ≤ a j) : dist y y' ^ 2 ≤ b := by
  rw [← dist_run (idftG n X)]
  exact Tabulates.dist_sq_le h k hc hm g

end Grid

variable {n}

section
omit [Sound] [HasCellAction]

open MeasureTheory Topology

lemma phase_tendsto (U : Ultrafilter ι) (j : Coord n) :
    Tendsto (phases n j) U (𝓝 (limUnder U (phases n j))) :=
  (U.map _).le_nhds_lim

lemma phase_mean {U : Ultrafilter ι} {f : Circle → ℝ} (hf : Continuous f)
    (hn : Tendsto n U atTop) :
    Mean U (rack n) (fun j => f (limUnder U (phases n j)))
      (∫ z, f z ∂circleMeasure) := by
  refine ⟨(fun i t => f (sample t)), fun j => hf.tendsto _ |>.comp (phase_tendsto U j), ?_⟩
  refine ((sample_mean hf).comp hn).congr fun i => ?_
  rw [rack_dim n]
  rfl

/-- Recenter a circle family by multiplying by a grid point at each index. -/
lemma recenter {U : Filter ι} (hn : Tendsto n U atTop)
    (z : ι → ℂ) {r : ℝ} (hr : 0 < r) (hz : ∀ i, ‖z i‖ = r) :
    ∃ j : Coord n, Tendsto (fun i => z i * (phases n j i : ℂ)) U (𝓝 (r : ℂ)) := by
  have ne i : z i ≠ 0 := norm_ne_zero_iff.mp ((hz i).trans_ne hr.ne')
  let f : ι → Circle := fun i => ⟨(r : ℂ) / z i, by
    change (r : ℂ) / z i ∈ Metric.sphere 0 1
    simp [hz, abs_of_pos hr, hr.ne']⟩
  choose j hj using fun i => sample_net (NeZero.pos (n i)) (f i)
  refine ⟨j, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have h : Tendsto (fun i => r * (8 / (n i:ℝ))) U (𝓝 0) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (8:ℝ)).comp hn).const_mul r
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) h
  have e : z i * (f i : ℂ) = r := mul_div_cancel₀ _ (ne i)
  rw [← e, dist_eq_norm, ← mul_sub, norm_mul, hz, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (hj i) hr.le

def fieldSample (z : ι → ℂ) (j : Coord n) : ι → ℂ :=
  fun i => z i * (phases n j i : ℂ)

lemma norm_fieldSample (z : ι → ℂ) (j : Coord n) (i : ι) :
    ‖fieldSample z j i‖ = ‖z i‖ := by
  rw [fieldSample, norm_mul, Circle.norm_coe, mul_one]

lemma tendsto_fieldSample {U : Ultrafilter ι} {z : ι → ℂ} {r : ℂ}
    (hz : Tendsto z U (𝓝 r)) (j : Coord n) :
    Tendsto (fieldSample z j) U (𝓝 (r * (limUnder U (phases n j) : Circle))) :=
  hz.mul ((continuous_subtype_val.tendsto _).comp (phase_tendsto U j))

lemma rotate_mean {U : Filter ι} {z : ι → ℂ} {f : (ι → ℂ) → ℝ} {a : ℝ}
    (h : Mean U (rack n) (fun j => f (fieldSample z j)) a) (k : Coord n) :
    Mean U (rack n) (fun j => f (fieldSample (fieldSample z k) j)) a := by
  obtain ⟨g,hg,h⟩ := h
  let e (i) : Fin (n i) ≃ Fin (n i) := Equiv.addLeft (k i)
  refine ⟨(fun i j => g i (e i j)), fun j => ?_, h.congr fun i => ?_⟩
  · have : fieldSample (fieldSample z k) j = fieldSample z (n := n) (fun i => e i (j i)) := by
      funext i
      simp [fieldSample, phases, e, mul_assoc, sample_add]
    beta_reduce
    rw [this]
    exact hg (fun i => e i (j i))
  · exact congrArg (· / _) ((e i).sum_comp (g i)).symm

/-! ### Spectators -/

omit [Sound] [HasCellAction] in
lemma spin_frame {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (q : ℕ) (M : Fin q → Matrix X Y ℂ) :
    spin q (fun j => M j ⊗ₖ (1 : Matrix Z Z ℂ)) =
      (Equiv.prodAssoc _ _ _).pmat ℂ * ((spin q M ⊗ₖ (1 : Matrix Z Z ℂ)) *
        (Equiv.prodAssoc _ _ _).symm.pmat ℂ) := by
  rw [Equiv.mul_pmat, Equiv.pmat_mul]
  ext ⟨i,x,a⟩ ⟨j,y,b⟩
  rw [spin_apply, submatrix_apply, submatrix_apply, kroneckerMap_apply, spin_apply]
  change (dft q * diagonal (fun k => M k x y * (1 : Matrix Z Z ℂ) a b) * (dft q)ᴴ) i j =
    (dft q * diagonal (fun k => M k x y) * (dft q)ᴴ) i j * (1 : Matrix Z Z ℂ) a b
  by_cases h : a = b <;> simp [Matrix.one_apply, h]

end

lemma adjoin_spin {B : ThermalReg W.thermalScale} {z : Cell W (modes W n ◇ X)}
    {y : Cell W (modes W n ◇ Y)}
    (M : ∀ i, Fin (n i) → Matrix (Y i) (X i) ℂ) {b : Cell W B}
    (h : Pushes (z ⊠ b) (y ⊠ b) (fun i => spin (n i) (M i) ⊗ₖ 1)) :
    Pushes (adjoin z b) (adjoin y b)
      (fun i => spin (n i) (fun j => M i j ⊗ₖ 1)) := by
  have a := (Cell.pushes_run assocG (z ⊠ b)).inverse
    (U := fun i => (Equiv.prodAssoc _ _ _).symm.pmat ℂ)
    (fun _ => Equiv.pmat_symm_mul _)
  apply ((a.trans h).trans (Cell.pushes_run assocG _)).congr
  exact fun i => (spin_frame _ _).symm

lemma spectator_pack {α : Type*} (T : Term α) (x : α → Cell W X) (b : Cell W Y) :
    T.read x ⊠ b = T.read (fun i => x i ⊠ b) :=
  Term.map_interp (fun z => z ⊠ b) (fun _ _ => LatticeAction.inf_pack ..)
    (fun _ _ => LatticeAction.sup_pack ..) (fun _ _ => LatticeAction.shift_pack ..) T
    (fun _ _ => rfl)

lemma spectator_adjoin {α : Type*} (T : Term α) {A : ThermalReg W.thermalScale}
    (y : α → Cell W (A ◇ X)) (b : Cell W Y) :
    adjoin (T.read y) b = T.read (fun i => adjoin (y i) b) := by
  rw [adjoin, spectator_pack]
  exact Term.map_interp (run assocG) (LatticeAction.run_inf _) (LatticeAction.run_sup _)
    (fun _ _ => LatticeAction.run_shift ..) T (fun _ _ => rfl)

/-- Term rule for Fourier grids with a spectator. -/
lemma Grid.spectator {α : Type*} (T : Term α) (b : Cell W Y)
    {x : Coord n → α → Cell W X} {y : α → Cell W (modes W n ◇ X)}
    (h : ∀ a ∈ T.support, Grid n (fun j => x j a ⊠ b) (adjoin (y a) b)) :
    Grid n (fun j => T.read (x j) ⊠ b) (adjoin (T.read y) b) := by
  simp_rw [spectator_pack, spectator_adjoin]
  exact Grid.read T h

/-! ### Rotating to face a maximum -/

/-- Suppose batches on a radius are obtained in the form
`Y(z)` tabulating the samples `S(z ω^j)`. Then any volume attained
by a batch is attained with the phases recentered to have limit one.
-/
lemma face_volume {S : (ι → ℂ) → Cell W X}
    {Y : (ι → ℂ) → Cell W (modes W n ◇ X)} {r : ℝ} (hr : 0 < r)
    (g : ∀ z, (∀ i, ‖z i‖ = r) → Grid n (fun j => S (fieldSample z j)) (Y z))
    (hc : Cheap W.toPace (rack n))
    (hn : Tendsto n W.U atTop)
    (z₀ : ι → ℂ) (hz₀ : ∀ i, ‖z₀ i‖ = r) :
    ∃ z, (∀ i, ‖z i‖ = r) ∧ Tendsto z W.U (nhds (r : ℂ)) ∧ vol (Y z₀) = vol (Y z) := by
  obtain ⟨k,hk⟩ := recenter hn z₀ hr hz₀
  have e i : ‖fieldSample z₀ k i‖ = r := (norm_fieldSample _ _ i).trans (hz₀ i)
  refine ⟨fieldSample z₀ k, e, hk, ?_⟩
  exact (rotate_mean (f := fun p => vol (S p)) ((g z₀ hz₀).volume hc) k).unique
    ((g _ e).volume hc)

/-- Deficit-with-distance estimate survives batching on a grid.

Here `f` records reference volumes on the circle; `c` their mean.
`b` is a reference level. Use at a favorable phase (volume at least
`b`), while `c` has small excess above `b`. -/
lemma Grid.estimate {x x' : Coord n → Cell W X} {y y' : Cell W (modes W n ◇ X)}
    (h : Grid n x y) (k : Grid n x' y')
    (hc : Cheap W.toPace (rack n)) (hn : Tendsto n W.U atTop)
    {L ε b : ℝ} (hL : 0 < L) (hε : 0 ≤ ε)
    {f : Circle → ℝ} (hf : Continuous f)
    (fc : (∫ z, f z ∂circleMeasure) ≤ b + ε^2/(16*L))
    (high : b ≤ vol y)
    (bound : ∀ j, dist (x j) (x' j)^2 ≤
      16*L * (f (limUnder W.U (phases n j)) - vol (x j)) + 9*ε^2) :
    dist y y' ≤ 4*ε ∧ vol y ≤ b + ε^2/L := by
  have initial := h.dist_sq_le k hc
    ((((phase_mean hf hn).sub (h.volume hc)).mul (16*L)).add (.const (9*ε^2)))
    bound
  have low := (le_div_iff₀' (show 0 < 16*L by positivity)).mp (sub_le_iff_le_add'.mpr fc)
  constructor
  · refine (sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ 4*ε)).mp ?_
    have d := mul_le_mul_of_nonneg_left high hL.le
    linear_combination initial + low + 16*d + 6*sq_nonneg ε
  · refine sub_le_iff_le_add'.mp ((le_div_iff₀' hL).mpr ?_)
    linear_combination (initial + low + sq_nonneg (dist y y') + 6*sq_nonneg ε)/16

end Winding
end OAI.NumberTheory.Transcendence.Schanuel
end

end

section

/-!
# Analytic triangular decomposition

For complex holomorphic matrix samples in mode coordinates, the usual
negative-power diagonal rescaling extends holomorphically across zero,
at which it gives a lower-triangular Toeplitz matrix. The remaining terms
have degree at least the number of samples.

This is the linear algebra for the two-radii comparison (§K4.3 of Schanuel).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Winding

open Matrix Window Metric
open scoped Kronecker

variable {n : ℕ} {X Y : Type}

def tail (k : ℕ) (f : ℂ → ℂ) : ℂ → ℂ :=
  (Function.swap dslope 0)^[k] f

lemma tail_succ (k) (f : ℂ → ℂ) :
    tail (k+1) f = dslope (tail k f) 0 :=
  Function.iterate_succ_apply' ..

lemma tail_hol {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (ball 0 1)) (k) :
    DiffContOnCl ℂ (tail k f) (ball 0 1) := by
  induction k with
  | zero => exact hf
  | succ k h =>
    have h0 := ball_mem_nhds (0 : ℂ) zero_lt_one
    rw [tail_succ]
    exact ⟨(Complex.differentiableOn_dslope h0).mpr h.1,
      (continuousOn_dslope (Filter.mem_of_superset h0 subset_closure)).mpr
        ⟨h.2, h.1.differentiableAt h0⟩⟩

lemma tail_sum (f : ℂ → ℂ) (z) (k) :
    f z = (∑ q ∈ Finset.range k, tail q f 0 * z^q) + z^k * tail k f z := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, one_mul]
    rfl
  | succ k h =>
    have h' := sub_smul_dslope (tail k f) 0 z
    rw [h, Finset.sum_range_succ, tail_succ, pow_succ]
    rw [sub_zero, smul_eq_mul] at h'
    rw [mul_assoc, h']
    ring

def restMat (f : ℂ → ℂ) (z : ℂ) (n k : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  dft n * diagonal (fun i => (sample i : ℂ)^k * tail k f (z * sample i)) * (dft n)ᴴ

private lemma rest_split (f : ℂ → ℂ) (z : ℂ) (n k : ℕ) :
    dft n * diagonal (fun i => f (z * sample i)) * (dft n)ᴴ =
    (∑ q ∈ Finset.range k,
      (tail q f 0 * z ^ q) •
        (dft n * diagonal (fun i => (sample i : ℂ)^q) * (dft n)ᴴ)) +
      z^k • restMat f z n k := by
  simp_rw [restMat, ← Matrix.smul_mul _ _ (dft n)ᴴ, ← Matrix.mul_smul, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Matrix.add_mul, ← Matrix.mul_add]
  congr 2
  ext i j
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases e : i = j
  · subst j
    simp only [diagonal_apply_eq]
    nth_rw 1 [tail_sum f _ k]
    simp_rw [mul_pow, mul_assoc]
  · simp [e]

private lemma rest_alias (f : ℂ → ℂ) (z : ℂ) (i j : Fin n) :
    (dft n * diagonal (fun l : Fin n => f (z * sample l)) * (dft n)ᴴ) i j =
    (if j.val ≤ i.val then tail (i.val - j.val) f 0 * z ^ (i.val - j.val) else 0) +
      z ^ (n + i.val - j.val) * restMat f z n (n + i.val - j.val) i j := by
  let : NeZero n := ⟨i.pos.ne'⟩
  simp only [rest_split _ _ n (n + i.val - j.val), Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, dft_mul_diag_pow_mul_conjTranspose, of_apply, add_left_inj]
  have uniq (q : ℕ) (hq : q ∈ Finset.range (n + i.val - j.val))
      (h : i - (Fin.ofNat n q) = j) : i.val = j.val + q := by
    rw [Finset.mem_range] at hq
    rw [sub_eq_iff_eq_add, Fin.ext_iff, Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod] at h
    by_cases h' : j.val + q < n
    · rwa [Nat.mod_eq_of_lt h'] at h
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem ((i:ℕ) - j) (Finset.mem_range.2 (by omega)) fun q hq _ =>
      by rw [ite_eq_right fun e => absurd (uniq q hq e) (by omega), mul_zero], ite_eq_left, mul_one]
    rw [sub_eq_iff_eq_add, Fin.ext_iff, Fin.val_add, Fin.val_ofNat,
      Nat.add_mod_mod, Nat.add_sub_of_le h, Nat.mod_eq_of_lt i.isLt]
  · exact Finset.sum_eq_zero fun q hq => by
      rw [ite_eq_right fun e => absurd (uniq q hq e) (by omega), mul_zero]

private lemma rest_hol {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (ball 0 1)) (i j : Fin n) (k : ℕ) :
    DiffContOnCl ℂ (fun z => restMat f z n k i j) (ball 0 1) := by
  have hf' (l : Fin n) : DiffContOnCl ℂ (fun z : ℂ => tail k f (z * sample l)) (ball 0 1) :=
    (tail_hol hf k).comp (g := fun z : ℂ => z * sample l)
      ⟨by fun_prop, by fun_prop⟩ (fun z hz => by simpa using hz)
  simp_rw [restMat, Matrix.mul_apply (N := (dft n)ᴴ), Matrix.mul_diagonal]
  constructor
  · have h := fun l => (hf' l).1
    fun_prop
  · have h := fun l => (hf' l).2
    fun_prop

/-- The mode roll-up on circles of holomorphic samples. -/
def bank [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (J : ℂ → Matrix X Y ℂ) (n : ℕ) (z : ℂ) :
    Matrix (Fin n × X) (Fin n × Y) ℂ :=
  Winding.spin n fun j => J (z * sample j)

variable (J : ℂ → Matrix X Y ℂ)

/-- The triangular part. -/
def triangle (n : ℕ) (z : ℂ) : Matrix (Fin n × X) (Fin n × Y) ℂ :=
  Matrix.of fun i j => if j.1.val ≤ i.1.val then
    tail (i.1.val - j.1.val) (fun w => J w i.2 j.2) 0 * z ^ (i.1.val - j.1.val) else 0

lemma triangle_apply (z : ℂ) (i : Fin n × X) (j) :
    triangle J n z i j = if j.1.val ≤ i.1.val then
      tail (i.1.val - j.1.val) (fun w => J w i.2 j.2) 0 * z ^ (i.1.val - j.1.val) else 0 := rfl

/-- The wrapped tail. -/
def spill (n : ℕ) (z : ℂ) : Matrix (Fin n × X) (Fin n × Y) ℂ :=
  Matrix.of fun i j =>
    restMat (fun w => J w i.2 j.2) z n (n + i.1.val - j.1.val) i.1 j.1

/-- Holomorphic extension of the diagonally corrected bank. -/
def core (n : ℕ) (z : ℂ) :=
  triangle J n 1 + z ^ n • spill J n z

lemma triangle_zero : triangle J n 0 = 1 ⊗ₖ J 0 := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [triangle_apply, kroneckerMap_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    simp only [le_refl, ite_true, tsub_self, pow_zero, one_mul, mul_one]
    rfl
  · rw [ite_eq_right h, zero_mul]
    split
    · rw [zero_pow (by omega), mul_zero]
    rfl

lemma core_zero [NeZero n] : core J n 0 = triangle J n 1 := by
  simp [core, NeZero.ne n]

lemma triangle_hol (i j) :
    DiffContOnCl ℂ (fun z => triangle J n z i j) (ball 0 1) := by
  unfold triangle
  simp only [of_apply]
  split <;> exact ⟨by fun_prop, by fun_prop⟩

lemma spill_hol (h : ∀ x y, DiffContOnCl ℂ (fun z => J z x y) (ball 0 1)) (i j) :
    DiffContOnCl ℂ (fun z => spill J n z i j) (ball 0 1) :=
  rest_hol (h ..) _ _ _

lemma core_hol (h : ∀ x y, DiffContOnCl ℂ (fun z => J z x y) (ball 0 1)) (i j) :
    DiffContOnCl ℂ (fun z => core J n z i j) (ball 0 1) := by
  simp only [core, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rcases spill_hol J h i j with ⟨h₁, h₂⟩
  exact ⟨by fun_prop, by fun_prop⟩

/-- Mode scale and complementary mode scale. -/
def twist (n : ℕ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun i => z ^ i.val

def curl (n : ℕ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun i => z ^ (n - i.val)

lemma twist_one (n) : twist n 1 = 1 := by
  ext i j
  simp [twist, diagonal_apply, Matrix.one_apply]

lemma twist_mul (n) (z w) : twist n z * twist n w = twist n (z*w) := by
  simp [twist, mul_pow]

lemma curl_mul_twist (z : ℂ) :
    curl n z * twist n z = z ^ n • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  simp [curl, twist, diagonal_apply, Matrix.one_apply, ← pow_add]
  split
  · subst j
    rw [Nat.sub_add_cancel i.isLt.le]
  · rfl

lemma diagonal_kronecker_one [DecidableEq X] [DecidableEq Y] (a : X → ℂ) :
    diagonal a ⊗ₖ (1 : Matrix Y Y ℂ) = diagonal (fun p => a p.1) := by
  simpa using diagonal_kronecker_diagonal a (fun _ : Y => 1)

section
variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

lemma triangle_twist (z : ℂ) :
    triangle J n z * (twist n z ⊗ₖ 1) = (twist n z ⊗ₖ 1) * triangle J n 1 := by
  ext i j
  simp only [twist, diagonal_kronecker_one, Matrix.mul_diagonal, Matrix.diagonal_mul,
    triangle_apply, one_pow, mul_one]
  split
  · next h => rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h, mul_comm]
  simp

lemma bank_eq (z : ℂ) :
    bank J n z = triangle J n z +
      ((twist n z ⊗ₖ 1) * spill J n z * (curl n z ⊗ₖ 1)) := by
  ext i j
  simp only [bank, spin_apply, Matrix.add_apply, twist, curl, diagonal_kronecker_one,
    Matrix.mul_diagonal, Matrix.diagonal_mul, triangle_apply, spill, of_apply]
  rw [rest_alias (fun w => J w i.2 j.2), show n + i.1.val - j.1.val = i.1.val + (n - j.1.val) by omega,
    pow_add]
  ring

lemma bank_twist (z : ℂ) :
    bank J n z * (twist n z ⊗ₖ 1) = (twist n z ⊗ₖ 1) * core J n z := by
  rw [bank_eq, Matrix.add_mul, triangle_twist, core, Matrix.mul_add, Matrix.mul_assoc,
    ← mul_kronecker_mul, curl_mul_twist, smul_kronecker, Matrix.mul_one, one_kronecker_one,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]

lemma core_eq (z : ℂ) (hz : z ≠ 0) :
    core J n z = (twist n z⁻¹ ⊗ₖ 1) * (bank J n z * (twist n z ⊗ₖ 1)) := by
  rw [bank_twist, ← Matrix.mul_assoc, ← mul_kronecker_mul, twist_mul, inv_mul_cancel₀ hz,
    twist_one, Matrix.mul_one, one_kronecker_one, Matrix.one_mul]

end

open scoped Matrix.Norms.L2Operator

lemma norm_twist_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖twist n z‖ ≤ 1 := by
  rw [twist, l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg z) hz

lemma norm_twist_le_exp {z : ℂ} {u : ℝ} (hz : ‖z‖ = Real.exp u) (hu : 0 ≤ u) :
    ‖twist n z‖ ≤ Real.exp (n*u) := by
  rw [twist, l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr
  intro i
  rw [norm_pow, hz, ← Real.exp_natCast_mul]
  exact Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le) hu

variable {P : ℕ} (p : Fin P) (m : ℕ)

/-- Window inclusion. -/
def into : Matrix (Fin (P*m)) (Fin m) ℂ := (rd (port p m))ᴴ

lemma norm_into : ‖into p m‖ ≤ 1 := by
  rw [into, l2_opNorm_conjTranspose]
  exact (l2_opNorm_submatrix_le (port_inj p m) Function.injective_id (1 : Matrix _ _ ℂ)).trans
    l2_opNorm_one_le

lemma norm_curl_into {z : ℂ} {u : ℝ} (hz : ‖z‖ = Real.exp (-u)) (hu : 0 ≤ u) :
    ‖curl (P*m) z * into p m‖ ≤ Real.exp (-((P - (p.val:ℝ) - 1) * m * u)) := by
  rw [curl, into, diagonal_rd_adj]
  apply (l2_opNorm_mul ..).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) (norm_into p m)).trans
  rw [l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr
  intro i
  rw [Function.comp_apply, norm_pow, hz, ← Real.exp_natCast_mul, Real.exp_le_exp,
    Nat.cast_sub (port p m i).isLt.le, val_port]
  push_cast
  have h : (i.val:ℝ) ≤ m := by exact_mod_cast i.isLt.le
  linarith only [mul_le_mul_of_nonneg_right h hu]

section
variable [DecidableEq Y]

lemma into_kronecker :
    into p m ⊗ₖ (1 : Matrix Y Y ℂ) = (rd (Prod.map (port p m) (id : Y → Y)))ᴴ := by
  rw [into, ← rd_tensor, conjTranspose_kronecker, conjTranspose_one]

variable [Fintype Y]

lemma triangle_into_prior (z : ℂ) (i : Fin (P*m)) (x) (j) (hi : i.val < p.val*m) :
    (triangle J (P*m) z * (into p m ⊗ₖ (1 : Matrix Y Y ℂ))) (i, x) j = 0 := by
  rw [into_kronecker, mul_rd_adj, triangle_apply, ite_eq_right]
  simp only [Prod.map_fst, val_port]
  omega

lemma triangle_into (z : ℂ) :
    (triangle J (P*m) z * (into p m ⊗ₖ 1)).submatrix (Prod.map (port p m) id) id =
      triangle J m z := by
  ext i j
  rw [submatrix_apply, id_eq, into_kronecker, mul_rd_adj, triangle_apply, triangle_apply]
  simp [Nat.add_sub_add_left]

lemma triangle_into_eq [Fintype X] [DecidableEq X] (z : ℂ) :
    triangle J (P*m) z * (into p m ⊗ₖ (1 : Matrix Y Y ℂ)) =
      bank J (P*m) z * (into p m ⊗ₖ 1) -
        (twist (P*m) z ⊗ₖ 1) * (spill J (P*m) z * ((curl (P*m) z * into p m) ⊗ₖ 1)) := by
  rw [bank_eq, Matrix.add_mul, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.mul_assoc, add_sub_cancel_right]

end

end OAI.NumberTheory.Transcendence.Schanuel.Winding
end

end

/-!
# Feeding a support to the bank of modes

Take the pad supplied by the disk theory for `Tracks`, on a register
with a spectator. Also obtain its Fourier roll-up, the feed. Record
how the feed inherits the volume-deficit estimate on a grid against
a comparison. On the outer radius use the cyclic reading; on the inner
use the repeated center.
-/

@[expose] public noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Winding
open Presentation Batch Circuit Disk CAT Window ShiftedLattice Filter Topology Metric

variable {ι : Type} {W : Env ι} [Sound] [HasCellAction] {A X : ThermalReg W.thermalScale}
variable (n : ι → ℕ) [∀ i, NeZero (n i)] (S : Pad W X)

abbrev Live (z : ι → ℂ) : Prop := ∀ i, ‖z i‖ ≤ 1

omit [Sound] [HasCellAction] in
lemma live_zero : Live (0 : ι → ℂ) := by simp [Live]

omit [Sound] [HasCellAction] in
lemma Live.fieldSample {z : ι → ℂ} (hz : Live z) (j : Coord n) :
    Live (fieldSample z j) :=
  fun i => (norm_fieldSample _ _ i).trans_le (hz i)

omit [HasCellAction] in
lemma boundedSurj_bank {z : ι → ℂ} (hz : Live z) :
    BoundedSurj W.thermalScale ((rack n).prod S.src) ((rack n).prod X)
      (fun i => bank (S.mat i) (n i) (z i)) S.cost :=
  boundedSurj_spin fun j => S.boundedSurj (fieldSample z j) (hz.fieldSample n j)

/-- Roll-up of a pad. -/
def feed : Pad W (modes W n ◇ X) where
  val z := takeImage _ (motif n S.x) fun i => bank (S.mat i) (n i) (z i)
  src := modes W n ◇ S.src
  x := motif n S.x
  mat i := bank (S.mat i) (n i)
  hol i a b := by
    simp_rw [bank, spin_apply, Matrix.mul_apply (N := ((dft (n i)).conjTranspose)),
      Matrix.mul_diagonal]
    apply Finset.analyticOnNhd_fun_sum
    intro j _
    exact (analyticOnNhd_const.mul ((S.hol i a.2 b.2).comp
      (analyticOnNhd_id.mul analyticOnNhd_const)
      (fun z hz => by simpa using hz))).mul analyticOnNhd_const
  cost := S.cost
  boundedSurj _ := boundedSurj_bank n S
  pushes _ hz := pushes_takeImage (boundedSurj_bank n S hz) _

lemma feed_pushes {z : ι → ℂ} (hz : Live z) :
    Pushes (motif n S.x) (feed n S z) (fun i => bank (S.mat i) (n i) (z i)) :=
  (feed n S).pushes z hz

lemma feed_grid {z : ι → ℂ} (hz : Live z) :
    Grid n (fun j => S (fieldSample z j)) (feed n S z) :=
  (Grid.constant n S.x).pushes (fun i k => S.mat i (z i * sample k))
    (fun j => S.pushes (fieldSample z j) (hz.fieldSample n j))
    (feed_pushes n S hz)

variable {n}

lemma feed_zero (hc : Cheap W.toPace (rack n)) :
    feed n S 0 = motif n (S 0) := by
  rw [← strip_zero (H := ℝ)]
  exact (feed_grid n S live_zero).strip (Grid.constant ..) hc fun j => by
    apply strip_zero.mpr
    apply congrArg
    funext i
    simp [fieldSample]

/-- Uniform thermal box for a pad. -/
def Box (S : Pad W X) (F : Cell W X) (L : ℝ) : Prop :=
  ∀ {z}, Live z → Strip (S z) F (2*L)

variable {S} {F : Cell W X} {L t ε : ℝ} {z : ι → ℂ}

lemma Box.feed (h : Box S F L) (hc : Cheap W.toPace (rack n)) :
    Box (feed n S) (motif n F) L :=
  fun hz => (feed_grid n S hz).strip (Grid.constant ..) hc fun j => h (hz.fieldSample n j)

lemma Box.feed_center (h : Box S F L) (hc : Cheap W.toPace (rack n))
    (hz : Live z) : Strip (Winding.feed n S z) (motif n (S 0)) (4*L) := by
  rw [← feed_zero S hc, show 4*L = 2*L + 2*L by ring]
  exact (h.feed hc hz).trans (h.feed hc live_zero).symm

abbrev radius (t : ℝ) := Real.exp (-t)

abbrev clipPoint (t : ℝ) (p : Circle) : ℂ := (radius t : ℂ) * p

omit [Sound] [HasCellAction] in
lemma norm_clipPoint (p : Circle) : ‖clipPoint t p‖ = radius t := by
  rw [clipPoint, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
    Circle.norm_coe, mul_one]

omit [Sound] [HasCellAction] in
lemma radius_lt (ht : 0 < t) : radius t < 1 :=
  Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)

/-- Feeding faces the positive axis and attains central volume here. -/
structure Peak (n : ι → ℕ) [∀ i, NeZero (n i)] (S : Pad W X) (t : ℝ)
    (z : ι → ℂ) : Prop where
  pos : 0 < t
  norm (i : ι) : ‖z i‖ = radius t
  faces : Tendsto z W.U (𝓝 (radius t : ℂ))
  high : vol (S 0) ≤ vol (feed n S z)

lemma Peak.live (h : Peak n S t z) : Live z :=
  fun i => (h.norm i).trans_le (radius_lt h.pos).le

lemma Peak.ne_zero (h : Peak n S t z) (i) : z i ≠ 0 :=
  norm_ne_zero_iff.mp ((h.norm i).trans_ne (Real.exp_pos _).ne')

lemma Peak.of_radius (ht : 0 < t) (hc : Cheap W.toPace (rack n)) (hn : Tendsto n W.U atTop)
    (hz : ∀ i, ‖z i‖ = radius t) (hv : vol (feed n S 0) ≤ vol (feed n S z)) :
    ∃ z₁, Peak n S t z₁ := by
  obtain ⟨z₁, h₁, k, e⟩ := face_volume (S := S.val) (Y := (feed n S).val)
    (Real.exp_pos _) (fun _ h => feed_grid n S fun i => (h i).trans_le (radius_lt ht).le)
    hc hn z hz
  rw [feed_zero S hc, vol_motif, e] at hv
  exact ⟨z₁, ht, h₁, k, hv⟩

variable [Stabilize.{1,1}] [HasSystem] [AtHeat W]
local notation "𝔻" => closedBall (0 : ℂ) 1

/-- Support estimates for a disk. -/
structure Lines (S : Pad W X) (H : ℂ → Stable (Cell W) X) (L ε : ℝ) : Prop where
  hol : WHolo H 𝔻
  L_ge : 1 ≤ L
  pos : 0 < ε
  center : vol (H 0) - ε^2/(16*L) ≤ vol (S 0)
  bound {z : ι → ℂ} (hz : Live z) {ζ : ℂ} (hζ : ‖ζ‖ < 1)
    (hzζ : Tendsto z W.U (𝓝 ζ)) :
    dist (Stable.pure (S z)) (H ζ)^2 ≤ 8*L * (vol (H ζ) - vol (S z)) + ε^2/(16*L)

variable {H : ℂ → Stable (Cell W) X}

/-- Shift to extended register. -/
abbrev extendDisk {B : ThermalReg W.thermalScale} (G : ℂ → Stable (Cell W) A) (b : Cell W B)
    (ζ : ℂ) : Stable (Cell W) (A ◇ B) :=
  G ζ ⊠ Stable.pure b

theorem Tracks.obtain_pad {G : ℂ → Stable (Cell W) A} {T : ModeSeries W A} {u v : ℝ}
    (k : Tracks G T u v L ε) (hL : 1 ≤ L) (hε : 0 < ε) :
    ∃ (B : ThermalReg W.thermalScale) (b : Cell W B) (S : Pad W (A ◇ B)) (F : Cell W (A ◇ B)),
      Box S F L ∧ Lines S (extendDisk G b) L ε := by
  obtain ⟨d, hd⟩ := k.bounded
  have he : 0 < ε^2/(16*L) :=
    div_pos (sq_pos_of_pos hε) (mul_pos (by norm_num) (one_pos.trans_le hL))
  obtain ⟨B,b,S,F,f,c,h⟩ := Disk.obtain_pad k.hol hL
    (fun ζ hz => hd ζ (mem_closedBall_zero_iff.mp hz)) he
  exact ⟨B,b,S,F,fun {z} => f z, k.hol.map₂ (WHolo.const _ _) PreservesInterpolation.wMap_pack,
    hL, hε, c, fun hz => h _ hz _⟩

open MeasureTheory

lemma mean_disk (k : WHolo H 𝔻) (ht : 0 < t) :
    Continuous (fun p => vol (H (clipPoint t p))) ∧
    (∫ p, vol (H (clipPoint t p)) ∂circleMeasure) = vol (H 0) := by
  have hc := k.continuousOn.comp_continuous
    (show Continuous (clipPoint t) from continuous_const.mul continuous_subtype_val)
    (fun p => mem_closedBall_zero_iff.mpr ((norm_clipPoint p).trans_le (radius_lt ht).le))
  refine ⟨continuous_vol.comp hc, ?_⟩
  let u : C(Circle, Stable (Cell W) X) := ⟨_, hc⟩
  have hm : Set.MapsTo (fun p : ℂ => (radius t : ℂ) * p) 𝔻 𝔻 := by
    intro p hp
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (radius_lt ht).le).trans
      (mem_closedBall_zero_iff.mp hp)
  refine (vol_wCenter u).symm.trans ?_
  rw [k.center _ ⟨by fun_prop, by fun_prop⟩ hm u (fun _ => rfl), mul_zero]

namespace Lines
variable (h : Lines S H L ε)
include h

lemma L_pos : 0 < L := one_pos.trans_le h.L_ge

lemma slack : ε^2 / (16*L) ≤ ε^2 / 2 :=
  div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith only [h.L_ge])

lemma center_dist : dist (Stable.pure (S 0)) (H 0) ≤ ε := by
  apply (sq_le_sq₀ dist_nonneg h.pos.le).mp
  apply (h.bound (ζ := 0) live_zero (by simp) tendsto_const_nhds).trans
  have q := (le_div_iff₀' (mul_pos (by norm_num) h.L_pos)).mp
    (sub_le_comm.mp h.center)
  linear_combination q/2 + h.slack

lemma sample {ζ : ℂ} {x : Cell W X} (hz : Live z) (hζ : ‖ζ‖ < 1)
    (hzζ : Tendsto z W.U (𝓝 ζ)) (hx : dist (H ζ) (Stable.pure x) ≤ 2*ε) :
    dist (S z) x ^ 2 ≤ 16*L * (vol (H ζ) - vol (S z)) + 9*ε^2 := by
  have tr := dist_triangle (Stable.pure (S z)) (H ζ) (Stable.pure x)
  rw [Stable.dist_pure] at tr
  have w := pow_le_pow_left₀ dist_nonneg (tr.trans (add_le_add le_rfl hx)) 2
  linear_combination w + 2 * (h.bound hz hζ hzζ) + 2 * h.slack +
    sq_nonneg (dist (Stable.pure (S z)) (H ζ) - 2*ε)

/-- Estimate at a peak: any grid of comparison readings near enough to
the disk at the sampled phases. -/
lemma compare (hc : Cheap W.toPace (rack n)) (hn : Tendsto n W.U atTop)
    (peak : Peak n S t z)
    {x : Coord n → Cell W X} {y : Cell W (modes W n ◇ X)} (g : Grid n x y)
    (hx : ∀ j, dist (H (clipPoint t (limUnder W.U (phases n j))))
      (Stable.pure (x j)) ≤ 2*ε) :
    dist (feed n S z) y ≤ 4*ε ∧ vol (feed n S z) ≤ vol (S 0) + ε^2/L := by
  obtain ⟨cont,avg⟩ := mean_disk h.hol peak.pos
  exact (feed_grid n S peak.live).estimate g hc hn h.L_pos h.pos.le cont
    (avg.trans_le (sub_le_iff_le_add.mp h.center)) peak.high
    (fun j => h.sample (peak.live.fieldSample n j)
      ((norm_clipPoint _).trans_lt (radius_lt peak.pos))
      (tendsto_fieldSample peak.faces j) (hx j))
end Lines

/-! ## Comparisons on a disk with spectator -/

variable {B : ThermalReg W.thermalScale} {b : Cell W B} {R : Pad W (A ◇ B)}
variable {G : ℂ → Stable (Cell W) A} {T : ModeSeries W A} {u v : ℝ}

lemma Lines.inner (h : Lines R (extendDisk G b) L ε) (k : Tracks G T u v L ε)
    (hc : Cheap W.toPace (rack n)) (hn : Tendsto n W.U atTop)
    (peak : Peak n R v z) :
    dist (feed n R z) (motif n (R 0)) ≤ 4*ε ∧
    vol (feed n R z) ≤ vol (R 0) + ε^2/L := by
  refine h.compare hc hn peak (Grid.constant ..) fun j => ?_
  apply (dist_triangle _ (extendDisk G b 0) _).trans
  rw [two_mul]
  apply add_le_add
  · simp only [extendDisk, dist_pack_right]
    exact k.inner _ (norm_clipPoint _)
  · exact (dist_comm ..).trans_le h.center_dist

lemma Lines.outer (h : Lines R (extendDisk G b) L ε) (k : Tracks G T u v L ε)
    (hc : Cheap W.toPace (rack n)) (hn : Tendsto n W.U atTop)
    (peak : Peak n R u z)
    (g : Grid n (fun j => T.point (phases n j) ⊠ b) (adjoin (T.cyclic n) b)) :
    dist (feed n R z) (adjoin (T.cyclic n) b) ≤ 4*ε ∧
    vol (feed n R z) ≤ vol (R 0) + ε^2/L := by
  refine h.compare hc hn peak g fun j => ?_
  rw [Stable.pure_pack]
  refine le_trans ?_ (show ε ≤ 2*ε by linarith only [h.pos])
  rw [extendDisk, dist_pack_right]
  exact k.outer (phases n j)

/-- At arbitrary width, to recover center it suffices to recover the
repeated pad center in presence of spectator. -/
lemma Lines.export_dist (h : Lines R (extendDisk G b) L ε) (x : Cell W (modes W n ◇ A)) :
    dist (Stable.pure (cellO W (modes W n)) ⊠ G 0) (Stable.pure x) ≤
      ε + dist (adjoin x b) (motif n (R 0)) := by
  rw [← dist_pack_right _ _ (Stable.pure b), ← dist_run assocG, run_assoc,
      ← Stable.pure_pack, ← Stable.pure_run]
  apply (dist_triangle _ (Stable.pure (motif n (R 0))) _).trans
  rw [Stable.dist_pure, motif, Stable.pure_pack, dist_pack_left]
  exact add_le_add ((dist_comm ..).trans_le h.center_dist) (dist_comm ..).le

end OAI.NumberTheory.Transcendence.Schanuel.Winding
