/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Window/Scan.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.ShiftedLattice.Basic
public import Azurite.Theory.Schanuel.Schanuel.Window.Tail
public import Azurite.Theory.Schanuel.Schanuel.Presentation.PushPull

set_option linter.all false -- as in the upstream build

section

/-!
# Flag metric estimates

Abstract part of Schanuel K.4, lemma on window inequalities.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Window

open ShiftedLattice Set MeasureTheory

variable {X Y : Type*} [Lattice X] [Book X] [Lattice Y] [Book Y] {P : ℕ}

/-- Contractive decomposition of a lattice state into an ordered
family of pieces of equal weight. -/
structure Flag (I : Fin P → X → Y) : Prop where
  mono (p) : Monotone (I p)
  map_shift (p) (x) (s) : I p (shift x s) = shift (I p x) s
  vol_sum (x) : ∑ p, vol (I p x) = P * vol x

variable {I : Fin P → X → Y}

lemma Flag.strip (h : Flag I) {x y} {s} (hxy : Strip x y s) (p) :
    Strip (I p x) (I p y) s :=
  ⟨by rw [← h.map_shift]; exact h.mono p hxy.1, by rw [← h.map_shift]; exact h.mono p hxy.2⟩

lemma Flag.call_sum_le (h : Flag I) (x y : X) (s : ℝ) :
    ∑ p, call (I p x) (I p y) s ≤ P * call x y s := by
  simp only [call, gap, ← h.map_shift, Finset.sum_sub_distrib]
  rw [h.vol_sum, mul_sub, ← h.vol_sum (y ⊔ _)]
  exact sub_le_sub_right (Finset.sum_le_sum fun p _ =>
    vol_mono (sup_le (h.mono p le_sup_left) (h.mono p le_sup_right))) _

lemma Flag.vol_early (h : Flag I) (x : X) (p : Fin P)
    (hx : Antitone fun q => I q x)
    {y : Y} {R ε : ℝ} (hxy : ∀ q, Strip (I q x) y R)
    (hp : (p.val : ℝ) * (2*R) ≤ P * ε) :
    vol x ≤ vol (I p x) + ε := by
  have hP : (0:ℝ) < P := by exact_mod_cast p.pos
  apply le_of_mul_le_mul_left _ hP
  rw [← h.vol_sum, mul_add]
  calc
    _ ≤ ∑ q : Fin P, (vol (I p x) + if q ∈ Finset.Iio p then 2*R else 0) := by
      apply Finset.sum_le_sum
      intro q _
      split
      · have h := vol_mono ((hxy q).trans (hxy p).symm).1
        rwa [vol_shift, ← two_mul] at h
      next e =>
        rw [add_zero]
        exact vol_mono (hx (by simpa using e))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter,
        show (Finset.univ.filter fun q => q ∈ Finset.Iio p) = Finset.Iio p by ext; simp]
      simpa [Fin.card_Iio] using hp

variable [MetricSpace X] [Priced X]

private def both (x y : X) (s : ℝ) := 2 * (call x y s + call y x s)

private lemma cost (x y : X) :
    dist x y ^ 2 = ∫ s in Ioi 0, both x y s := by
  simp only [both, integral_const_mul]
  exact Priced.dist_sq x y

private lemma int (x y : X) : IntegrableOn (both x y) (Ioi 0) :=
  ((integrable_call x y).add (integrable_call y x)).const_mul _

lemma Flag.dist_sum_le [MetricSpace Y] [Priced Y] (h : Flag I) (x y : X) :
    ∑ p, dist (I p x) (I p y)^2 ≤ P * dist x y ^ 2 := by
  simp_rw [cost]
  rw [← integral_finsetSum _ (fun p _ => int _ _), ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun p _ => int _ _) ((int x y).const_mul _)
    (fun s => ?_)
  simp only [both, ← Finset.mul_sum, Finset.sum_add_distrib]
  linarith only [h.call_sum_le x y s, h.call_sum_le y x s]

private lemma sum_majorant {f : Fin P → ℝ} (hf : Monotone f ∨ Antitone f)
    (h : ∀ q, 0 ≤ f q) (p : Fin P) {w : ℝ}
    (h₁ : w ≤ p.val + 1) (h₂ : w ≤ P - (p.val:ℝ)) :
    w * f p ≤ ∑ q, f q := by
  suffices ∃ s : Finset (Fin P), w ≤ s.card ∧ ∀ q ∈ s, f p ≤ f q by
    obtain ⟨s,hs,hf⟩ := this
    calc
      _ ≤ (s.card : ℝ) * f p := mul_le_mul_of_nonneg_right hs (h p)
      _ ≤ ∑ q ∈ s, f q := by simpa using Finset.sum_le_sum hf
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => h _)
  rcases hf with hf|hf
  · exact ⟨Finset.Ici p, by rwa [Fin.card_Ici, Nat.cast_sub p.isLt.le],
      fun q e => hf (Finset.mem_Ici.mp e)⟩
  · exact ⟨Finset.Iic p, by simpa [Fin.card_Iic] using h₁, fun q e => hf (Finset.mem_Iic.mp e)⟩

lemma middle_le {x : Fin P → X} (hx : Monotone x ∨ Antitone x) (y : X)
    (p : Fin P) {w : ℝ} (h₁ : w ≤ p.val + 1) (h₂ : w ≤ P - (p.val:ℝ)) :
    w * dist (x p) y ^ 2 ≤ ∑ q, dist (x q) y ^ 2 := by
  simp_rw [cost]
  rw [← integral_finsetSum _ (fun p _ => int _ _), ← integral_const_mul]
  refine integral_mono ((int _ _).const_mul _) (integrable_finsetSum _ fun p _ => int _ _)
    (fun s => ?_)
  simp only [both, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [mul_left_comm, mul_add w]
  refine mul_le_mul_of_nonneg_left
    (add_le_add
      (sum_majorant (f := fun q => call (x q) y s) ?_ (fun _ => call_nonneg ..) p h₁ h₂)
      (sum_majorant (f := fun q => call y (x q) s) ?_ (fun _ => call_nonneg ..) p h₁ h₂))
    (by norm_num)
  · exact hx.symm.imp (fun h _ _ e => call_anti_left (h e) y s)
      (fun h _ _ e => call_anti_left (h e) y s)
  · exact hx.imp (fun h _ _ e => call_mono_right y (h e) s)
      (fun h _ _ e => call_mono_right y (h e) s)

lemma half_le_twice_avg {x : Fin P → X} (hx : Monotone x ∨ Antitone x) (y : X)
    (p : Fin P) (hp : p.val = P/2) :
    dist (x p) y ^ 2 ≤ 2 * ((∑ q, dist (x q) y ^ 2)/P) := by
  rw [← mul_div_assoc, le_div_iff₀ (by exact_mod_cast p.pos)]
  have h₁ : (P : ℝ) ≤ p.val * 2 + 1 := by exact_mod_cast (by omega : P ≤ p.val * 2 + 1)
  have h₂ : (p.val : ℝ)*2 ≤ P := by exact_mod_cast (by omega : p.val * 2 ≤ P)
  linarith [middle_le hx y p (w := P/2) (by linarith) (by linarith)]

end OAI.NumberTheory.Transcendence.Schanuel.Window
end

end

/-!
# Window innovation

Input x in `Cell W`, post `beltP P m ◇ X` (mode coordinates).
`scan p x` reads the p-th window, conditioning on the past being zero;
an element in post `rackP m ◇ X`.

* Dimensions, window definition, floor computation
* `scan_flag`: volume decomposition (hence call, L² estimates)
* Monotonicity (both senses)
* Transport and diagonal equivariance

Supports K.4 estimates, K.5 actual readout, and disk design.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Window

open Presentation Matrix Circuit ShiftedLattice
open scoped Kronecker

variable {ι : Type} {w : ThermalScale ι}

abbrev rackP (m : ι → ℕ) [∀ i, NeZero (m i)] : ThermalReg w :=
  (rack m).post w

abbrev beltP (P : ℕ) [NeZero P] (m : ι → ℕ) [∀ i, NeZero (m i)] : ThermalReg w :=
  (belt P m).post w

abbrev aisleP {P : ℕ} (p : Fin P) (m : ι → ℕ) [∀ i, NeZero (m i)] : ThermalReg w :=
  (aisle p m).post w

variable {P : ℕ} [NeZero P] (p : Fin P)
    (m : ι → ℕ) [∀ i, NeZero (m i)]

section Dims

lemma belt_dim (P : ℕ) [NeZero P] (m : ι → ℕ) [∀ i, NeZero (m i)] (i) :
    (belt P m).dim i = P * (rack m).dim i := by
  rw [rack_dim, rack_dim, Nat.cast_mul]

omit [NeZero P] in
lemma span_eq (k : ℕ) : span p k = (P - p.val) * k := by
  rw [Nat.sub_mul]; rfl

omit [NeZero P] in
lemma aisle_dim (i) :
    (aisle p m).dim i = ((P - p.val : ℕ) : ℝ) * (rack m).dim i := by
  rw [rack_dim, rack_dim, span_eq, Nat.cast_mul]

lemma belt_peer (P : ℕ) [NeZero P] (m : ι → ℕ) [∀ i, NeZero (m i)] :
    ComparableDims w (belt P m) (rack m) :=
  .of_mul (Nat.cast_pos.mpr (NeZero.pos P)) (belt_dim P m)

omit [NeZero P] in
lemma aisle_peer : ComparableDims w (aisle p m) (rack m) :=
  .of_mul (Nat.cast_pos.mpr (Nat.sub_pos_of_lt p.isLt)) (aisle_dim p m)

lemma scan_peer (P : ℕ) [NeZero P] (m : ι → ℕ) [∀ i, NeZero (m i)] (X : ThermalReg w) :
    ComparableDims w (beltP P m ◇ X).toReg (rackP m ◇ X).toReg :=
  (belt_peer P m).prod (.refl _)

lemma scan_ratio (P : ℕ) [NeZero P] (m : ι → ℕ) [∀ i, NeZero (m i)] (X : ThermalReg w) :
    w.pace.ratio (beltP P m ◇ X).bulk (rackP m ◇ X).bulk = P := by
  apply tendsto_nhds_unique (scan_peer P m X).limit
  refine tendsto_const_nhds.congr (fun i => ?_)
  symm
  rw [div_eq_iff ((rackP m ◇ X).dim_pos i).ne',
    Frame.dim_prod, Frame.dim_prod, belt_dim, mul_assoc]

lemma boundedInj_cut :
    BoundedInj w (aisle p m) (belt P m) (fun i => cut p (m i)) 0 :=
  .orth ((aisle_peer p m).trans (belt_peer P m).symm) fun _ => cut_iso ..

omit [NeZero P] in
lemma boundedSurj_see :
    BoundedSurj w (aisle p m) (rack m) (fun i => see p (m i)) 0 :=
  .orth (aisle_peer p m) fun _ => see_epi ..

lemma boundedInj_blot (X : ThermalReg w) :
    BoundedInj w (aisleP p m ◇ X).toReg (beltP P m ◇ X).toReg (blot p m X) 0 :=
  (boundedInj_cut p m).kron_one X

omit [NeZero P] in
lemma boundedSurj_read (X : ThermalReg w) :
    BoundedSurj w (aisleP p m ◇ X).toReg (rackP m ◇ X).toReg (read p m X) 0 :=
  (boundedSurj_see p m).kron_one X

end Dims

variable [Sound] {m} {W : Env ι} {X : ThermalReg W.thermalScale}
    (x : Cell W (beltP P m ◇ X))

/-- Condition on the past. -/
def scanTail : Cell W (aisleP p m ◇ X) :=
  (boundedInj_blot p m X).pull x

/-- Condition on the past and forget the future. -/
def scan : Cell W (rackP m ◇ X) :=
  (boundedSurj_read p m X).push (scanTail p x)

lemma scanTail_pulls : Pulls (scanTail p x) x (blot p m X) :=
  (boundedInj_blot p m X).pulls x

lemma scan_pushes : Pushes (scanTail p x) (scan p x) (read p m X) :=
  (boundedSurj_read p m X).pushes (scanTail p x)

lemma scanTail_plate {d} (h : W.Fits (aisleP p m ◇ X).bulk d) :
    (scanTail p x).plate h =
      latTail p (x.plate ((boundedInj_blot p m X).peer.back.trans h)) :=
  ((scanTail_pulls p x).plate h).symm

lemma scan_plate {d} (h : W.Fits (rackP m ◇ X).bulk d) :
    (scan p x).plate h = latRun p (x.plate ((scan_peer P m X).fits.trans h)) := by
  rw [← (scan_pushes p x).plate h, scanTail_plate]; rfl

lemma scan_val :
    (scan p x).val = latRun p (x.plate (scan_peer P m X).fits) := by
  rw [← Cell.plate_self _ (Pace.fits_refl ..), scan_plate]

lemma scan_mono : Monotone (scan (W := W) (m := m) (X := X) p) :=
  (boundedSurj_read p m X).push_mono.comp (boundedInj_blot p m X).pull_mono

lemma scan_shift (s : ℝ) : scan p (shift x s) = shift (scan p x) s := by
  unfold scan scanTail
  rw [BoundedInj.pull_shift, BoundedSurj.push_shift]

lemma scan_flag :
    Flag (fun p : Fin P => scan (W := W) (m := m) (X := X) p) where
  mono p := scan_mono p
  map_shift p := scan_shift p
  vol_sum x := by
    rw [← liftH_inj (H := OAI.Analysis.RealGerm W.U), map_sum]
    simp_rw [Cell.liftH_vol, scan_val]
    rw [latRun_vol, Cell.vol_plate,
      show W.ratio _ _ = _ from scan_ratio P m X, mul_comm (vol x)]

lemma scan_monotone (h : Sends x x (fun i => slide P (m i) ⊗ₖ 1)) :
    Monotone (fun q : Fin P => scan q x) := by
  intro a b e
  rw [← Cell.val_le, scan_val, scan_val]
  exact latRun_monotone _ (h.plate (scan_peer P m X).fits) e

lemma scan_antitone (h : Sends x x (fun i => spin P (m i) ⊗ₖ 1)) :
    Antitone (fun q : Fin P => scan q x) := by
  intro a b e
  rw [← Cell.val_le, scan_val, scan_val]
  exact latRun_antitone _ (h.plate (scan_peer P m X).fits) e

lemma scan_sends {Y : ThermalReg W.thermalScale} {y : Cell W Y}
    {M} (h : Sends y x M)
    (hz : ∀ i j b c, j.val < p.val * m i → M i (j,b) c = 0) :
    Sends y (scan p x) (fun i => (M i).submatrix (Prod.map (port p (m i)) id) id) := by
  refine ⟨h.peer.trans (scan_peer P m X), ?_⟩
  rw [scan_val]
  exact latRun_arrow p _ _ (h.plate (scan_peer P m X).fits) hz

end OAI.NumberTheory.Transcendence.Schanuel.Window
