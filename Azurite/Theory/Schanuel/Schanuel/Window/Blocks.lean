/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Window/Blocks.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Presentation.PushPull
public import Azurite.Theory.Schanuel.Schanuel.Window.Scan
public import Azurite.Theory.Schanuel.Schanuel.Window.Translation
public import Azurite.Theory.Schanuel.Schanuel.Presentation.TensorMaps
public import Azurite.Theory.Schanuel.Schanuel.Presentation.BlockMaps

set_option linter.all false -- as in the upstream build

section

/-!
# Choosing localized windows for a Presentation

Pick sample fineness and window such that:

* the averaging loss from using an early window is at most ε
* jetMatrix cost at most ε, uniformly
* sample spray cost at most ε and cheaper by 2R except near the given
  point; hence at most two coarse labels can contribute at full cost.

We make choices as a function of temperature; valid for any thermalScale,
even if `temp` is extremely small compared to `eps` (which will not enter).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Filter Matrix Metric
open scoped Topology Matrix.Norms.L2Operator

variable {ι : Type}

namespace Presentation

variable {w : ThermalScale ι}

lemma Toll.of_temp_mul {f : ι → ℝ} {C : ℝ} (h : ∀ᶠ i in w.U, w.temp i * f i ≤ C) :
    Toll w f 0 := by
  intro s hs
  filter_upwards [h, Toll.const (w := w) (C / (s / 2)) _ (half_pos hs)] with i hi hk
  calc
    _ ≤ C / w.temp i := (le_div_iff₀' (w.temp_pos i)).mpr hi
    _ = C / (s / 2) * (s / 2 / w.temp i) := by
      rw [← mul_div_assoc, div_mul_cancel₀ _ (half_pos hs).ne']
    _ ≤ Real.exp _ * Real.exp _ :=
      mul_le_mul hk ((lt_add_one _).le.trans (Real.add_one_le_exp _)) (div_nonneg (half_pos hs).le (w.temp_pos i).le)
        (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, ← add_div, add_halves]

lemma Fare.of_entries (X Y : Reg ι) (hx : Toll w X.dim 0) (hy : Toll w Y.dim 0)
    {M : Mats Y.toFrame X} {r : ℝ}
    (h : ∀ᶠ i in w.U, ∀ a b, ‖M i a b‖ ≤ Real.exp (r / w.temp i)) :
    Fare w M r := by
  have e := (hy.mul hx (fun i => (X.dim_pos i).le)).mul (Toll.exp r)
    (fun i => (Real.exp_pos _).le)
  rw [zero_add, zero_add] at e
  exact e.of_eventually_le (h.mono fun i hi => l2_opNorm_le_of_entry _ hi)

end Presentation

namespace Window

open Presentation

/-- Block indexing of a grid of n samples, k per coarse label. -/
def tag {n a k : ℕ} (h : a*k=n) (b : Fin a) (j : Fin k) : Fin n :=
  (finProdFinEquiv (b,j)).cast h

lemma tag_eq {n a k : ℕ} (h : a*k=n) (b c : Fin a) (j l : Fin k) :
    tag h b j = tag h c l ↔ b = c ∧ j = l := by
  subst n; simp [tag]

lemma tag_inj {n a k : ℕ} (h : a*k=n) (b : Fin a) : Function.Injective (tag h b) :=
  fun _ _ e => ((tag_eq ..).mp e).2

def inject {n a k : ℕ} (h : a*k=n) (b : Fin a) : Matrix (Fin n) (Fin k) ℂ :=
  (rd (tag h b))ᴴ

lemma inject_iso {n a k : ℕ} (h : a*k=n) (b : Fin a) :
    (inject h b)ᴴ * inject h b = 1 := by
  rw [inject, conjTranspose_conjTranspose, rd_epi _ (tag_inj ..)]

lemma inject_cross {n a k : ℕ} (h : a*k=n) {b c : Fin a} (e : b ≠ c) :
    (inject h b)ᴴ * inject h c = 0 := by
  ext i j
  rw [inject, inject, conjTranspose_conjTranspose, mul_rd_adj, rd_apply]
  simp only [tag_eq, e, false_and, ↓reduceIte, Matrix.zero_apply]

lemma inject_diagonal {n a k : ℕ} (h : a*k=n) (b : Fin a) (d : Fin n → ℂ) :
    diagonal d * inject h b = inject h b * diagonal (d ∘ tag h b) :=
  diagonal_rd_adj _ _

variable {P : ℕ} (p : Fin P) (m : ι → ℕ)

def jets (z : ι → ℂ) (i : ι) : Matrix (Fin (m i)) (Fin (span p (m i))) ℂ :=
  jetMatrix _ _ (z i)

lemma jets_zero (i : ι) : jets p m 0 i = see p (m i) := by
  ext a b
  simp [jets, jetMatrix_zero, see, rd_apply, Fin.ext_iff]

def jetsBack (z : ι → ℂ) (i : ι) : Matrix (Fin (span p (m i))) (Fin (m i)) ℂ :=
  jetMatrix _ _ (-(z i))

lemma jets_inv (z : ι → ℂ) (i : ι) : jets p m z i * jetsBack p m z i = 1 :=
  jetMatrix_inv (le_span ..) _

def rimSpray (z : ι → Circle) (i : ι) : Matrix (Fin (m i)) (Fin (P * m i)) ℂ :=
  spray _ _ (p.val * m i) (z i)

lemma rimSpray_eq (z : ι → Circle) (i : ι) :
    rimSpray p m z i * (dft (P * m i))ᴴ * cut p (m i) =
      jets p m (fun i => z i) i := by
  ext a b
  rw [cut, mul_rd_adj]
  exact spray_on_tail _ _ _ _ (by rw [val_seat, Nat.add_comm])

/-- Calibration and separation data for a cloud. -/
structure Tune (w : ThermalScale ι) (a : ℕ) (R ε δ : ℝ) {P : ℕ} (p : Fin P)
    (m k : ι → ℕ) : Prop where
  block (i : ι) : a * k i = P * m i
  early : (p.val : ℝ) * (2*R) ≤ P * ε
  fine : Toll w (fun i => m i) 0
  cal : ∀ᶠ i in w.U, Calibrated (w.temp i) R ε δ (P * m i) (m i) (p.val * m i)
  margin : 0 < δ
  sep (z : Circle) : ∃ i j : Fin a,
    dist (sample i) z ≤ 10/a ∧ dist (sample j) z ≤ 10/a ∧
    ∀ (b : Fin a) (j' : ι) (l : Fin (k j')), b ≠ i → b ≠ j →
      2*δ ≤ dist (sample (tag (block j') b l)) z

variable {w : ThermalScale ι} {a : ℕ} {R ε δ : ℝ}

lemma exists_tune (w : ThermalScale ι) (ha : 0 < a) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ (P : ℕ) (p : Fin P) (m k : ι → ℕ) (δ : ℝ),
      (∀ i, NeZero (m i)) ∧ (∀ i, NeZero (k i)) ∧ Tune w a R ε δ p m k := by
  obtain ⟨r,hr,separate⟩ := sample_block_separation ha
  obtain ⟨P,p,M,s,⟨b, hb⟩,early,pos,data⟩ := calibration ha hR hε (half_pos hr)
  have ht : Tendsto w.temp w.U (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero (fun i => (w.temp_pos i).le) w.temp_le w.eps_lim,
      .of_forall w.temp_pos⟩
  let m i := M (w.temp i)
  let k i := b * m i
  have block i : a * k i = P * m i := by unfold k; rw [← mul_assoc, ← hb]
  have mp i : 0 < m i := pos _ (w.temp_pos i)
  have kp i : 0 < k i := Nat.pos_of_mul_pos_left (by rw [block]; exact mul_pos p.pos (mp i))
  obtain ⟨hs,hcal⟩ := eventually_and.mp (ht.eventually data)
  refine ⟨P,p,m,k,r/2,fun i => ⟨(mp i).ne'⟩,fun i => ⟨(kp i).ne'⟩,block,early,
    Toll.of_temp_mul hs,hcal,half_pos hr,?_⟩
  intro z
  obtain ⟨i,j,hi,hj,H⟩ := separate z
  refine ⟨i,j,hi,hj,fun c u l h₁ h₂ => ?_⟩
  have cast (n n' : ℕ) (f : n = n') (v : Fin n) : sample (v.cast f) = sample v := by
    subst n'; rfl
  rw [tag, cast, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact le_of_not_gt fun e => h₂ ((H c _ l e).resolve_left h₁)

namespace Tune

variable {p m} {k : ι → ℕ} (h : Tune w a R ε δ p m k)
    [∀ i, NeZero (m i)]

include h

lemma rack_toll : Toll w (rack m).dim 0 :=
  h.fine.of_le fun _ => (rack_dim ..).le

variable [NeZero P]

lemma belt_toll : Toll w (belt P m).dim 0 := by
  have e := (Toll.const (P : ℝ)).mul h.rack_toll (fun i => ((rack m).dim_pos i).le)
  rw [add_zero] at e
  exact e.of_le fun _ => (belt_dim ..).le

lemma aisle_toll : Toll w (aisle p m).dim 0 :=
  h.belt_toll.of_le fun i => by rw [rack_dim, rack_dim]; exact_mod_cast span_le ..

lemma boundedSurj (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    BoundedSurj w (aisle p m) (rack m) (jets p m z) ε :=
  ⟨aisle_peer p m,
   Fare.of_entries _ _ h.aisle_toll h.rack_toll (h.cal.mono fun i c =>
    c.nozzleCost _ _ (span_le ..) (.inr le_rfl) _ (hz i)),
   jetsBack p m z, jets_inv p m z,
   Fare.of_entries _ _ h.rack_toll h.aisle_toll (h.cal.mono fun i c =>
    c.nozzleCost _ _ ((le_span p _).trans (span_le ..)) (.inl le_rfl) _ (by simpa using hz i))⟩

lemma rim_fare (z : ι → Circle) : Fare w (rimSpray p m z) ε :=
  Fare.of_entries _ _ h.belt_toll h.rack_toll (h.cal.mono fun _ c => c.sprayCost _)

lemma rim_beat (z : ι → Circle) (b : Fin a) :
    Fare w (fun i => rimSpray p m z i * inject (h.block i) b) ε := by
  have e := (h.rim_fare z).mul (Fare.isometry (fun i => inject_iso (h.block i) b))
  rwa [add_zero] at e

variable [∀ i, NeZero (k i)]

lemma block_dim (i) :
    (belt P m).dim i = a * (rack k).dim i := by
  rw [rack_dim, rack_dim, ← h.block, Nat.cast_mul]

lemma block_peer (ha : 0 < a) : ComparableDims w (belt P m) (rack k) :=
  .of_mul (Nat.cast_pos.mpr ha) h.block_dim

lemma rim_far (ha : 0 < a) (z₀ : Circle) (z : ι → Circle)
    (hz : Tendsto z w.U (𝓝 z₀)) :
    ∃ b c : Fin a, dist (sample b) z₀ ≤ 10/a ∧ dist (sample c) z₀ ≤ 10/a ∧
      ∀ d, d ≠ b → d ≠ c →
        Fare w (fun i => rimSpray p m z i * inject (h.block i) d) (ε - 2*R) := by
  obtain ⟨b,c,hb,hc,far⟩ := h.sep z₀
  have hk : Toll w (rack k).dim 0 :=
    h.belt_toll.of_le fun i => by
      rw [h.block_dim]
      exact le_mul_of_one_le_left ((rack k).dim_pos i).le (by exact_mod_cast ha)
  refine ⟨b,c,hb,hc,fun d h₁ h₂ => Fare.of_entries _ _ hk h.rack_toll ?_⟩
  filter_upwards [h.cal, Metric.tendsto_nhds.mp hz δ h.margin] with i hi hz'
  intro j l
  rw [inject, mul_rd_adj]
  apply hi.sprayFar
  linarith only [hz', (far d i l h₁ h₂).trans (dist_triangle _ (z i) _)]

end Tune

end Window

end OAI.NumberTheory.Transcendence.Schanuel
end
end

end

/-!
# A packed sample state

Pack the coarse arcs by `patch_sum`. Weights uniform, in a grid
'block' per arc of length k. Volume and transport under phase
and spray.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Window

open Filter Matrix Metric Presentation ShiftedLattice Circuit
open scoped Topology Matrix.Norms.L2Operator Kronecker

variable {ι : Type} [Sound] [HasCellAction] [HasInterchange] {W : Env ι} {X : ThermalReg W.thermalScale}

open Circuit.LatticeAction

section
variable {A B : ThermalReg W.thermalScale} {M : Mats B.toFrame A} {x y : Cell W X} {r : ℝ}

lemma send_cost (p : ComparableDims W.thermalScale A B) (h : Fare W.thermalScale M r)
    (e : shift x r ≤ y) :
    Sends (cellO W A ⊠ x) (cellO W B ⊠ y) (fun i => M i ⊗ₖ 1) :=
  ((Sends.origin p h).pack_left x).post (by rwa [shift_pack, ← pack_shift, le_pack_left])

lemma send_free (p : ComparableDims W.thermalScale A B) (h : Fare W.thermalScale M 0)
    (e : x ≤ y) :
    Sends (cellO W A ⊠ x) (cellO W B ⊠ y) (fun i => M i ⊗ₖ 1) :=
  send_cost p h (by rwa [shift_zero])

end

namespace Tune

variable {a P : ℕ} [NeZero P] {p : Fin P}
  {m k : ι → ℕ} [∀ i, NeZero (m i)] [∀ i, NeZero (k i)]
  {R ε δ : ℝ} (t : Tune W.thermalScale a R ε δ p m k)

structure Blocked (x : Fin a → Cell W X) (base : Cell W X)
    (s : Cell W (beltP P m ◇ X)) : Prop where
  volume : vol s = (∑ i, vol (x i)) / a
  out : ∀ {C} {z : Cell W C} {T},
    Sends s z T ↔ Sends (cellO W (beltP P m) ⊠ base) z T ∧
      ∀ b, Sends (cellO W (rackP k) ⊠ x b) z
        (fun i => T i * (inject (t.block i) b ⊗ₖ 1))

omit [Sound] [HasCellAction] [HasInterchange] [NeZero P] [∀ i, NeZero (m i)] [∀ i, NeZero (k i)] in
lemma fareInject (b : Fin a) :
    Fare W.thermalScale (fun i => inject (t.block i) b) 0 :=
  .isometry (fun _ => inject_iso ..)

lemma exists_blocked (ha : 0 < a) (x : Fin a → Cell W X) (base : Cell W X)
    (hx : ∀ b, base ≤ x b) :
    ∃ s, t.Blocked x base s := by
  have peer := (t.block_peer ha).symm
  have ha' : (a : ℝ) ≠ 0 := (Nat.cast_pos.mpr ha).ne'
  have ratio : W.ratio (rackP k ◇ X).bulk (beltP P m ◇ X).bulk = 1 / a := by
    apply tendsto_nhds_unique (peer.prod (.refl X.toReg)).limit
    refine tendsto_const_nhds.congr fun i => ?_
    symm
    rw [div_eq_iff ((beltP P m ◇ X).dim_pos i).ne',
        Frame.dim_prod, Frame.dim_prod, t.block_dim, mul_assoc, one_div, inv_mul_cancel_left₀ ha']
  obtain ⟨s,v,o⟩ := patch_sum Finset.univ (fun b => cellO W (rackP k) ⊠ x b)
    _ _
    (y := cellO W (beltP P m) ⊠ base)
    (fun b => send_free peer (t.fareInject b) (le_refl base))
    (fun b => send_free peer.symm (t.fareInject b).conjTranspose le_rfl)
    (fun b i => by rw [← mul_kronecker_mul, inject_iso, Matrix.one_mul, one_kronecker_one])
    (fun b c h i => by rw [← mul_kronecker_mul, inject_cross _ h, zero_kronecker])
    (fun b => le_pack le_rfl (hx b))
  refine ⟨s,?_,by simpa only [Finset.mem_univ, forall_true_left] using @o⟩
  rw [v, ratio]
  simp [Finset.sum_sub_distrib]
  rw [sub_mul, mul_comm _ (vol base), mul_assoc (vol base), mul_inv_cancel₀ ha', mul_one,
    add_sub_cancel, div_eq_mul_inv]

namespace Blocked

variable {t} {x : Fin a → Cell W X} {base : Cell W X}
    {s : Cell W (beltP P m ◇ X)}

omit [HasInterchange] in
lemma base_le (h : t.Blocked x base s) : cellO W (beltP P m) ⊠ base ≤ s :=
  sends_one.mp (h.out.mp (.refl s)).1

omit [HasInterchange] in
lemma summand (h : t.Blocked x base s) (b : Fin a) :
    Sends (cellO W (rackP k) ⊠ x b) s (fun i => inject (t.block i) b ⊗ₖ 1) :=
  ((h.out.mp (.refl s)).2 b).congr fun _ => Matrix.one_mul _

lemma le (h : t.Blocked x base s) (ha : 0 < a) {z : Cell W X}
    (hb : base ≤ z) (hx : ∀ b, x b ≤ z) :
    s ≤ cellO W (beltP P m) ⊠ z := by
  rw [← sends_one, h.out, sends_one, le_pack_left]
  exact ⟨hb, fun b => (send_free (t.block_peer ha).symm (t.fareInject b) (hx b)).congr
    fun i => (Matrix.one_mul _).symm⟩

lemma strip (ha : 0 < a) {y : Cell W X}
    (h : t.Blocked x (shift y (-R)) s) (hx : ∀ b, Strip (x b) y R) :
    Strip s (cellO W (beltP P m) ⊠ y) R := by
  rw [Strip, ← pack_shift, ← shift_neg_le_iff, ← pack_shift]
  have hy := hx ⟨0,ha⟩
  exact ⟨h.le ha (hy.lower.trans hy.1) (fun b => (hx b).1), h.base_le⟩

private lemma contract (A : ThermalReg W.thermalScale) (z : Cell W X) (d : ∀ i, A i → ℂ)
    (hd : ∀ i j, ‖d i j‖ ≤ 1) :
    Sends (cellO W A ⊠ z) (cellO W A ⊠ z) (fun i => diagonal (d i) ⊗ₖ 1) :=
  send_free (.refl _) (.of_bdd (.of_forall fun i => by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (hd i))) le_rfl

lemma phase (h : t.Blocked x base s) (d : ∀ i, Fin (P * m i) → ℂ)
    (hd : ∀ i j, ‖d i j‖ ≤ 1) :
    Sends s s (fun i => diagonal (d i) ⊗ₖ 1) := by
  refine h.out.mpr ⟨(contract _ _ d hd).post h.base_le, fun b => ?_⟩
  exact ((contract (rackP k) (x b) (fun i => d i ∘ tag (t.block i) b)
    (fun i _ => hd i _)).trans (h.summand b)).congr fun i => by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, inject_diagonal]

lemma rim (ha : 0 < a) {y : Cell W X}
    (h : t.Blocked x (shift y (-R)) s) (hx : ∀ b, Strip (x b) y R)
    (z₀ : Circle) (z : ι → Circle) (hz : Tendsto z W.U (𝓝 z₀)) :
    ∃ b c : Fin a, dist (sample b) z₀ ≤ 10/a ∧ dist (sample c) z₀ ≤ 10/a ∧
      Sends s (shift (cellO W (rackP m) ⊠ (x b ⊔ x c)) ε)
        (fun i => rimSpray p m z i ⊗ₖ 1) := by
  obtain ⟨b,c,hb,hc,f⟩ := t.rim_far ha z₀ z hz
  refine ⟨b,c,hb,hc,?_⟩
  rw [← pack_shift, h.out]
  have peer := belt_peer (w := W.thermalScale) P m
  refine ⟨send_cost peer (t.rim_fare z) (shift_le_shift_iff.mpr ((hx b).lower.trans le_sup_left)),
    fun d => ?_⟩
  have p' := (t.block_peer ha).symm.trans peer
  simp_rw [← mul_kronecker_mul, Matrix.one_mul]
  rcases eq_or_ne d b with rfl|e
  · exact send_cost p' (t.rim_beat z d) (shift_le_shift_iff.mpr le_sup_left)
  rcases eq_or_ne d c with rfl|e'
  · exact send_cost p' (t.rim_beat z d) (shift_le_shift_iff.mpr le_sup_right)
  apply send_cost p' (f d e e')
  rw [show ε - 2*R = -(R+R) + ε by ring, ← shift_shift, shift_le_shift_iff]
  exact (((hx b).trans (hx d).symm).lower.trans le_sup_left)

end Blocked

end Tune

end OAI.NumberTheory.Transcendence.Schanuel.Window
