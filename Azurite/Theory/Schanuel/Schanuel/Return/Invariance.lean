/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Return/Invariance.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Return.Stability
public import Azurite.Theory.Schanuel.Schanuel.Register.Step
public import Azurite.Theory.Schanuel.Schanuel.CAT.PointedLimit
public import Azurite.Theory.Schanuel.Schanuel.Return.Products
public import Azurite.Theory.Schanuel.Schanuel.Register.ProductSteps
public import Azurite.Theory.Schanuel.Schanuel.Register.BasisChange
public import Azurite.Theory.Schanuel.Schanuel.Growth.NormalRegister
public import Azurite.Theory.Schanuel.Schanuel.Growth.Projection
public import Azurite.Theory.Schanuel.Schanuel.Return.Bounds
public import Azurite.Theory.Schanuel.Schanuel.FullRegister.Lifts

set_option linter.all false -- as in the upstream build

section

/-!
# Steering in wire coordinates

Rotors act on labels. We also express them as turns, using the
**inverse transpose** rotation of the twin. This wire matrix
is again obtained from a 2×2 matrix and hence commutes with
horizontal matrices (from the other factor). In this file we derive the
wire matrix description by arrows. See also `Return.Twin` for conventions.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Return

open Matrix MovingFlags Growth LimitState Register
open scoped Alphabet

variable {ι α β : Type}

namespace Twin

/-! ## Horizontal matrices -/

def across {R : Type*} [Zero R] (A : Matrix β α R) :
    Matrix (β ⊕ β) (α ⊕ α) R :=
  fromBlocks A 0 0 A

variable {u : Ultrafilter ι}

lemma across_all {r : LogScale u} {q} {A : Matrix β α (UltraGerm u ℂ)}
    (h : r.All q A) : r.All q (across A) := by
  rintro (i|i) (j|j)
  exacts [h i j, r.good_zero, r.good_zero, h i j]

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma across_gl {r : LogScale u} {q} {A : Matrix β α (UltraGerm u ℂ)} {B : Matrix α β (UltraGerm u ℂ)}
    (h : r.TwoWay q A B) :
    r.TwoWay q (across A) (across B) :=
  ⟨h.toInversePair.fromBlocks h.toInversePair, across_all h.fwd, across_all h.bwd⟩

omit [Fintype α] in
@[simp] lemma across_scalar (z : UltraGerm u ℂ) :
    across (z • (1 : Matrix α α (UltraGerm u ℂ))) = z • (1 : Matrix (α ⊕ α) (α ⊕ α) (UltraGerm u ℂ)) := by
  ext i j
  cases i <;> cases j <;> simp [across, Matrix.one_apply]

/-! ## Wire matrix -/

variable (u)
variable (α)

def signal : (ι → GaussianGL) →* Matrix (Fin 2) (Fin 2) (UltraGerm u ℂ) where
  toFun g := matrixGerm u (fun i => (g i).1.map GaussianInt.toComplex)
  map_one' := by simp [matrixGerm_one]
  map_mul' g h := by simp [Matrix.map_mul, matrixGerm_mul]

lemma flicker_mat (A : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    matrixGerm u (fun i => mat α (A i)) = mat α (matrixGerm u A) := by
  ext i j
  cases i <;> cases j <;> simp [mat_apply, matrixGerm_apply, scalar_apply, diagonal_apply] <;>
    split <;> rfl

lemma mat_all {r : LogScale u} {q} {A : Matrix (Fin 2) (Fin 2) (UltraGerm u ℂ)}
    (h : r.All q A) : r.All q (mat α A) := by
  rintro (i|i) (j|j) <;> simp [mat_apply, scalar_apply, diagonal_apply] <;>
    split <;> first | apply h | exact r.good_zero

/-- Inverse transpose. This acts in **wire** coordinates. -/
def wire : (ι → GaussianGL) →* Matrix (α ⊕ α) (α ⊕ α) (UltraGerm u ℂ) where
  toFun g := mat α (signal u g⁻¹)ᵀ
  map_one' := by simp
  map_mul' _ _ := by simp

lemma wire_flicker (g : ι → GaussianGL) :
    wire α u g = matrixGerm u (fun i => ((mat α (g i)⁻¹.val).map GaussianInt.toComplex)ᵀ) := by
  change mat α (matrixGerm u (fun i => (g i)⁻¹.val.map GaussianInt.toComplex))ᵀ = _
  rw [← transpose_mat, ← flicker_mat]
  simp_rw [map_mat]
  rfl

variable {α u}

lemma interchange (g : ι → GaussianGL) (A : Matrix β α (UltraGerm u ℂ)) :
    wire β u g * across A = across A * wire α u g :=
  mat_interchange _ (signal u g⁻¹)ᵀ A

lemma wire_wide {M : DigitScale ι} {g : ι → GaussianGL} (h : BoundedGaussianGL M g) :
    M.WideGL (wire α M.U g) (wire α M.U g⁻¹) := by
  constructor
  · exact ⟨by rw [← _root_.map_mul, mul_inv_cancel, _root_.map_one],
      by rw [← _root_.map_mul, inv_mul_cancel, _root_.map_one]⟩
  · exact mat_all α _ (A := (signal M.U g⁻¹)ᵀ) fun i j => h.2 j i
  · change M.Wide (mat α (signal M.U g⁻¹⁻¹)ᵀ)
    rw [inv_inv]
    exact mat_all α _ fun i j => h.1 j i

end Twin

open Twin

variable {B : ScaledFamily ι} {n : ι → ℕ} [StateSpace.Facts] [Fintype α] [DecidableEq α]
local notation "X" => Register B n (α ⊕ α)

theorem wire_arrow (g : ι → GaussianGL) (x y : X) :
    Arrow (wire α B.U g) x y ↔ rotor g x ≤ y := by
  rw [wire_flicker, arrow_flicker, rotor]
  simp_rw [← rotorAdd_toEquiv]
  rw [relabel_le (.addEquiv _)]
  congr! 3
  funext a
  rw [transpose_transpose, ComplexDigits.round_Gaussian, ← spin_apply, ← rotorAct_eq, map_inv]
  rfl

theorem wire_arrow_inv (g : ι → GaussianGL) (x y : X) :
    Arrow (wire α B.U g⁻¹) x y ↔ x ≤ rotor g y := by
  rw [wire_flicker, arrow_flicker, rotor]
  simp_rw [← rotorAdd_toEquiv]
  rw [le_relabel (.addEquiv _)]
  congr! 3
  funext a
  rw [transpose_transpose, ComplexDigits.round_Gaussian, ← spin_apply, ← rotorAct_eq,
      Pi.inv_apply, inv_inv]
  rfl

end OAI.NumberTheory.Transcendence.Schanuel.Return

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth LimitState Register Filter Topology
open scoped Alphabet

variable {ι α : Type}

namespace FullRegister

variable (M : DigitScale ι) [Finite α]

private def markRaw (s : ι → ℕ) :
    StateFamily M.toScaledFamily (fun i => ComplexDigits (M.width i) α) :=
  StateFamily.forward (fun i => ComplexDigits.place 0 (M.width i)) 1
    (StateFamily.anchor M.toScaledFamily (fun i => ComplexDigits (s i) α) 0)

variable [StateSpace.Facts] [DigitScale.Facts]

private def losses (x : FullRegister M α) (d : ι → ℕ) (i : ι) : ℝ :=
  M.weight i *
    (StateSpace.D (markRaw M (M.N + d) i) (x.rep i) + StateSpace.D (x.rep i) (markRaw M (M.N - d) i))

private lemma boxed_losses (x : FullRegister M α) (d : ι → ℕ) :
    Boxed d x ↔ Tendsto (losses M x d) M.U (𝓝 0) := by
  have s (d) : StateFamily.Represents (markRaw M d) (step M.toScaledFamily M.width α d) :=
    (StateFamily.represents_anchor ..).forward (M.quasi_place ..) 1
  rw [Boxed, LimitState.le_def, LimitState.le_def, ← add_eq_zero_iff_of_nonneg (D_nonneg ..) (D_nonneg ..),
    ← (s _).D_eq x.represents, ← x.represents.D_eq (s _)]
  unfold StateFamily.D StateFamily.defect
  rw [← Scale.eval_add]
  exact M.eval_eq_zero_iff

variable {M}

theorem padded_iff_tests (x : FullRegister M α) :
    Padded x ↔ ∀ n : ℕ, Boxed (fun i => M.N i / (n+1)) x := by
  constructor
  · rintro ⟨d,hd,h⟩ n
    apply h.enlarge
    filter_upwards [hd (n+1)] with i hi
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos _), mul_comm]
    exact_mod_cast hi
  intro h
  have : CAT.UL.Free M.U := ⟨M.N, M.N_tendsto⟩
  obtain ⟨n, hn, hl⟩ := CAT.UL.diagonal (P := fun n i =>
    |losses M x (fun i => M.N i / (n+1)) i| < 1/((n:ℝ)+1)) (fun n =>
      ((boxed_losses M x _).mp (h n)).abs.eventually (gt_mem_nhds (by rw [abs_zero]; positivity)))
  refine ⟨fun i => M.N i / (n i + 1), ?_, (boxed_losses ..).mpr ?_⟩
  · intro c
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hn).eventually (eventually_ge_atTop c)]
      with i hi
    have hci : c ≤ (n i : ℝ)+1 := hi.trans (le_add_of_nonneg_right zero_le_one)
    apply le_trans (mul_le_mul_of_nonneg_right hci (Nat.cast_nonneg _))
    exact_mod_cast Nat.mul_div_le (M.N i) (n i + 1)
  · refine squeeze_zero_norm' ?_ (tendsto_one_div_add_atTop_nhds_zero_nat.comp hn)
    exact hl.mono fun i hi => hi.le

theorem Padded.vgeo {x y : FullRegister M α} (hx : Padded x) (hy : Padded y) (t) :
    Padded (LimitState.vgeo x y t) := by
  rw [padded_iff_tests] at *
  intro n
  exact ⟨le_vgeo (hx n).1 (hy n).1 _, vgeo_le (hx n).2 (hy n).2 _⟩

end FullRegister

open FullRegister

theorem Growth.Disc.padded_of_rim [StateSpace.Facts] [DigitScale.Facts] [Finite α] {M : DigitScale ι}
    {u : (ι → ClosedUnitDisc) → FullRegister M α} (du : Disc u) (h : ∀ z, Padded (u (rim z))) (w) :
    Padded (u w) := by
  rw [padded_iff_tests]
  intro n
  refine ⟨(Disc.const (band_step ..)).le_of_rim du (fun z =>
    ((padded_iff_tests _).mp (h z) n).1) w, ?_⟩
  exact du.le_of_rim (Disc.const (band_step ..)) (fun z =>
    ((padded_iff_tests _).mp (h z) n).2) w

end OAI.NumberTheory.Transcendence.Schanuel
end
end

end

section

/-!
# The return projector: proofs

We prove `Return.Facts`.

* `Stage` (full-width): rotations used in painting commute with horizontal matrices;
  fixed points are stable under changes of horizontal frame. For wide rotations this
  calculation is on *padded* nodes so that composition of arrows applies.
* `ProjectionLaws`: uses joint projection in normal classes. In particular we couple a
  projector with a second projector on the high bits. We use an order-graph
  argument, with order up to zero squared distance (oriented one way only).
-/

public section
namespace OAI.NumberTheory.Transcendence.Schanuel.Return

open Growth Register
open scoped Alphabet

variable [StateSpace.Facts]
variable {ι α β : Type} {M : DigitScale ι}
variable {s : RotationTree ι GaussianGL → Prop}

/-! ## Stage -/

section

open FullRegister MovingFlags Twin

variable [DigitScale.Facts]
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {x : FullRegister M (α ⊕ α)} {y : FullRegister M (β ⊕ β)}
variable {A : Matrix β α (UltraGerm M.U ℂ)}
variable {g : ι → GaussianGL} {p : RotationTree ι GaussianGL}

theorem rotor_eq (hg : BoundedGaussianGL M g) (hx : Padded x) :
    rotor g x = turn (wire α M.U g) x :=
  le_antisymm
    ((wire_arrow ..).mp (arrow_turn ..))
    ((wire_arrow_inv ..).mp (arrow_turn_inv (wire_wide hg) hx))

theorem padded_rotor (hg : BoundedGaussianGL M g) (hx : Padded x) :
    Padded (rotor g x) := by
  rw [rotor_eq hg hx]
  exact hx.turn (wire_wide hg)

theorem horizontal_rotor (hg : BoundedGaussianGL M g) (hx : Padded x) (hy : Padded y)
    (ha : M.Wide A) (h : Arrow (across A) x y) :
    Arrow (across A) (rotor g x) (rotor g y) := by
  rw [rotor_eq hg hx, arrow_from_turn (wire_wide hg).fwd (across_all ha) hx
    (padded_rotor hg hy), ← interchange]
  exact ((wire_arrow g y (rotor g y)).mpr le_rfl).mul_wide h (wire_wide hg).fwd
    (across_all ha) hx (padded_rotor hg hy)

theorem padded_paint (hp : p.Limited (BoundedGaussianGL M)) (hx : Padded x) :
    Padded (paint p x) :=
  paint_prop Padded (fun hg => padded_rotor hg)
    Padded.vgeo (fun du h => du.padded_of_rim h _) hp hx.band hx

theorem horizontal_paint (hp : p.Limited (BoundedGaussianGL M))
    (hx : Padded x) (hy : Padded y) (ha : M.Wide A)
    (h : Arrow (across A) x y) :
    Arrow (across A) (paint p x) (paint p y) := by
  refine (paint_rel (fun x y => Arrow (across A) x y ∧ Padded x ∧ Padded y) ?_ ?_ ?_
    hp hx.band hy.band ⟨h, hx, hy⟩).1
  · rintro g x y hg ⟨h,hx,hy⟩
    exact ⟨horizontal_rotor hg hx hy ha h, padded_rotor hg hx, padded_rotor hg hy⟩
  · rintro x y x' y' ⟨h,hx,hy⟩ ⟨h',hx',hy'⟩ t
    exact ⟨h.map.vgeo h'.map _, hx.vgeo hx' _, hy.vgeo hy' _⟩
  · intro u v du dv hv
    exact ⟨dv.map_of_rim du (fun z => (hv z).1.map) _,
      du.padded_of_rim (fun z => (hv z).2.1) _,
      dv.padded_of_rim (fun z => (hv z).2.2) _⟩

theorem maxwell_paint (hp : p.Limited (BoundedGaussianGL M)) (hx : Padded x)
    (h : Maxwell M x) :
    Maxwell M (paint p x) := by
  rw [maxwell_iff]
  intro z hz
  rw [← across_scalar]
  apply horizontal_paint hp hx hx (DigitScale.Small.wide hz.smul_one)
  rw [across_scalar]
  exact h z hz

variable {A' : Matrix α β (UltraGerm M.U ℂ)}

theorem paint_across (hp : p.Limited (BoundedGaussianGL M)) (ha : M.WideGL A A')
    (hx : Padded x) :
    paint p (turn (across A) x) = turn (across A) (paint p x) :=
  have e := across_gl ha
  have hy := hx.turn e
  ((turn_eq_iff e (padded_paint hp hx) (padded_paint hp hy)).mpr
    ⟨horizontal_paint hp hx hy ha.fwd (arrow_turn ..),
      horizontal_paint hp hy hx ha.bwd (arrow_turn_inv e hx)⟩).symm

theorem fast_across (hw : Modest M s) (ha : M.WideGL A A')
    (hx : Padded x) (h : MetricFixed s x) :
    MetricFixed s (turn (across A) x) := by
  intro p hp
  rw [paint_across (hw p hp) ha hx, sq_turn (across_gl ha) (padded_paint (hw p hp) hx) hx]
  exact h p hp

theorem fast_turn_pair (hw : Modest M s) (ha : M.WideGL A A')
    {a b : FullRegister M α} (hx : Padded a) (hy : Padded b)
    (h : MetricFixed s (pair a b)) :
    MetricFixed s (pair (turn A a) (turn A b)) := by
  rw [← turn_pair]
  exact fast_across hw ha (padded_pair.mpr ⟨hx, hy⟩) h

private theorem theStage : Stage M s α where
  fast_push hw ha hx hy h := by
    rw [← turn_eq_push ha hx, ← turn_eq_push ha hy]
    exact fast_turn_pair hw ha.wide hx hy h

end

/-! ## ProjectionLaws -/

open LimitState

variable {B : ScaledFamily ι} {n m : ι → ℕ} [Finite α]

section

variable {x y r : Register B n (α ⊕ α)}

theorem firm_if_hot (hx : Here (anchor _ _ 1) x) (fx : MetricFixed s x) :
    Firm s x := by
  intro p hp
  have hle := hx.normal.stop_le (paint_band p hx.band).upper (SqLE.of_eq (fx p hp))
  exact eq_of_length_le hle (length_paint ..).ge

private theorem kernel_rel (h : m ≤ n) {z : Register B m (α ⊕ α)}
    (hx : SqLE (highBits m x) z) (p : RotationTree ι GaussianGL) :
    SqLE (highBits m (paint p x)) (paint p z) :=
  (SqLE.of_le (paint_highBits p h x)).trans
    (hx.map (paint p) (paint_mono p) (sq_paint p))

theorem firm_above (h : m ≤ n) {z : Register B m (α ⊕ α)} (hx : MetricFixed s x)
    (hz : MetricFixed s z) (hn : Here (anchor _ _ 1) z)
    (hb : Band 0 1 x) (hle : z ≤ highBits m x) :
    Firm s (highBits m x) := by
  intro p hp
  have floor : z ≤ paint p (highBits m x) :=
    (firm_if_hot hn hz p hp).ge.trans (paint_mono p hle)
  suffices hi : SqLE (highBits m x) (paint p (highBits m x)) from
    (eq_of_length_le (hi.le <| (Soft.of_le (hb.highBits h).upper).trans
      (hn.normal.soft.trans (Soft.of_le floor))) (length_paint ..).le).symm
  refine SqLE.trans ?_ (kernel_rel (x := x) h (.refl _) p)
  rw [highBits_grade h, highBits_grade h]
  exact (SqLE.of_eq (sq_backwards (hx p hp))).gradeKernel (tile_bitsChart _)

/-- Paints treated as candidate recurrent operations. -/
theorem Seat.nice (hr : Seat s r) :
    Nice (fun p : {p // s p} => paint p.val) r where
  band := hr.band
  stays _ _ hb := paint_band _ hb
  seed p := hr.fast p.1 p.2
  D_le _ _ _ _ _ := D_paint ..
  sq_le _ _ _ _ _ _ := sq_paint ..

private theorem fixed_iff :
    Fixed (fun p : {p // s p} => paint p.val) r x ↔ Here r x ∧ MetricFixed s x :=
  ⟨fun h => ⟨h.toHere, fun p hp => h.sq_turn ⟨p,hp⟩⟩,
    fun h => ⟨h.1, fun p => h.2 p.1 p.2⟩⟩

variable [CAT.UL.Free B.U]

theorem Seat.presses (hr : Seat s r) (hx : Here r x) :
    Here r (press s r x) ∧ MetricFixed s (press s r x) :=
  fixed_iff.mp (hr.nice.project_fixed hx)

theorem Seat.press_prop_here (hr : Seat s r) (P : Register B n (α ⊕ α) → Prop)
    (hx : Here r x)
    (hl : ∀ {u a}, (∀ k : ℕ, Here r (u k)) → Here r a →
      (∀ k, P (u k)) → SqLim u a → P a)
    (hg : ∀ {a b}, Here r a → Here r b → P a → P b → ∀ t, P (geo a b t))
    (ht : ∀ p, s p → ∀ {a b}, Here r a → P a → Here r b → LimitState.sq (paint p a) b = 0 → P b) :
    P x → P (press s r x) :=
  hr.nice.project_rel_here hr.nice (fun x _ => P x) hx hx
    (fun hu _ ha _ h l _ => hl hu ha h l) (fun ha _ hc _ => hg ha hc)
    fun p _ _ ha _ h => ht _ p.2 ha h (hr.nice.turn_here p ha) (hr.nice.turn_zero p ha)

theorem presses_highBits (h : m ≤ n) {r' : Register B m (α ⊕ α)}
    (hr : Seat s r) (hr' : Seat s r') (hn : Normal r' (highBits m r)) (hx : Here r x) :
    highBits m (press s r x) ≤ press s r' (highBits m x) := by
  have hi {a} (ha : Here r a) : Here r' (highBits m a) :=
    ⟨ha.band.highBits h, hn.trans (ha.normal.highBits h)⟩
  -- Both sides are in one normal class, so d-order suffices.
  refine ((hi (hr.presses hx).1).normal₂ (hr'.presses (hi hx)).1).le_iff.mpr ?_
  refine hr.nice.project_rel hr'.nice (fun a b => SqLE (highBits m a) b) hx (hi hx)
    ?_ ?_ ?_ (.refl _)
  · intro u _ a _ hu ha hb
    have ha' : SqLim (fun k => highBits m (u k)) (highBits m a) := by
      simp_rw [highBits_grade h]
      exact ha.gradeKernel (tile_bitsChart _)
    exact SqLE.of_lim ha' hb hu
  · intro a _ c _ ha hc t
    refine SqLE.trans (SqLE.of_le ?_) (ha.geo hc t)
    exact (highBits_le h).mpr ((map_high h a).geo (map_high h c) t)
  · intro p _ _ ha
    exact kernel_rel h ha p.val

end

private theorem fast_reflect {r x : Register M.toScaledFamily n (α ⊕ α)}
    (hs : Charged s) (he : ∃ a b, pair a b = r)
    (hx : Here r x) (fx : MetricFixed s x) :
    paint (.const (phase (-1) 1)) x = x := by
  refine Normal.eq ?_ (fx _ hs.reflect_ok)
  have hr := (reflect_iff M r).mpr he
  refine Normal.trans (Normal.symm ?_) hx.normal
  rw [← hr, paint_const, paint_const]
  exact hx.normal.relabel (.addEquiv (fun i => rotorAdd _ _ _))

-- Keep instance local.
omit [StateSpace.Facts] in
theorem free_mantle (M : DigitScale ι) : CAT.UL.Free M.U :=
  ⟨M.N, M.N_tendsto⟩

attribute [local instance] free_mantle

private theorem theStudio : ProjectionLaws M s n α where
  here_press hr hx := (hr.presses hx).1
  fast_press hr hx := (hr.presses hx).2
  press_fast hr hx fx := hr.nice.project_eq (fixed_iff.mpr ⟨hx,fx⟩)
  D_press hr := hr.nice.D_project
  press_rel R hr hx hy hlim hgeo hp :=
    hr.nice.project_rel hr.nice R hx hy hlim hgeo fun p => hp _ p.2
  highBits_press h := presses_highBits h
  firm_hot := firm_if_hot
  firm_highBits h := firm_above h
  pair_fit hs hr he hx :=
    (pair_fit_iff M ..).mpr (fast_reflect hs he (hr.presses hx).1 (hr.presses hx).2)
  fast_pair := MetricFixed.hpair

omit [StateSpace.Facts] in
theorem Facts.of_estimates [DigitScale.Facts] : Facts where
  projectionLaws _ := theStudio
  stage _ := theStage

end OAI.NumberTheory.Transcendence.Schanuel.Return
end

end

/-!
# Preservation of custody

We prove `BoundsStable`. This applies the recurrence machinery to the full-width
projection. For maintaining localization, we establish a channel between tight
stops: these stops are themselves *metric* fixed points by commutation with
scalar dilations (even exponentially large in k, or exponentially small).
The stops need not themselves be marker-normal: since a marker-normal seat
lies between them in the actual order, *any* marker-normal point lies
between them in the actual order if it does so in the metric order.

Our paints preserve Maxwell and liftability on padded inputs,
but we have to check that the same
holds for painting followed by normalization and taking limits.
-/

public section
namespace OAI.NumberTheory.Transcendence.Schanuel.Return

open Growth LimitState Register FullRegister
open scoped Alphabet

variable [StateSpace.Facts]
variable {ι α β : Type} {M : DigitScale ι}
variable [Finite α] [Finite β]

section

variable [DigitScale.Facts]

/-- Closedness of Maxwell under metric limits into the marker normal class. -/
theorem maxwell_closed {a : ℕ → FullRegister M α} {x : FullRegister M α}
    (hl : SqLim a x) (hx : Here (marker M α) x)
    (hb : ∀ n, Band 0 1 (a n)) (ha : ∀ n, Maxwell M (a n)) :
    Maxwell M x := by
  classical
  rw [maxwell_iff]
  intro z hz
  let g : Matrix α α (MovingFlags.UltraGerm M.U ℂ) := z • 1
  have hp : SqLim (fun n => push g (a n)) (push g x) :=
    hl.mono (fun n => sq_push g ..)
  have h : SqLE (push g x) x := SqLE.of_lim hp hl (fun n =>
    SqLE.of_le ((push_le (hb n).lower).mpr (ha n z hz)))
  -- Extract using softness through the marker.
  have hm : push g (marker M α) ≤ marker M α :=
    (push_le (band_marker M α).lower).mpr (maxwell_marker M α z hz)
  rw [← push_le hx.band.lower]
  exact h.le ((hx.normal.back (M.quasi_q _ g) 0).soft'.trans
    ((Soft.of_le hm).trans hx.normal.soft))

end

variable [Microstates.Ready] {s : RotationTree ι GaussianGL → Prop}

/-- Closedness of liftability, sequence form. -/
theorem liftable_closed [Microstates.GLAction] {a : ℕ → FullRegister M α} {x : FullRegister M α}
    (hl : SqLim a x) (ha : ∀ n, Liftable (a n)) :
    Liftable x :=
  liftable_of_approx x fun ε hε =>
    let ⟨n,hn⟩ := (hl ε hε).exists
    ⟨_, ha n, hn⟩

/-- Custody within a channel guarded by fixed stops. -/
structure Canal (lo hi x : FullRegister M α) : Prop where
  regBounds : RegisterBounds x
  lower : lo ≤ x
  upper : x ≤ hi

variable [DigitScale.Facts] [Microstates.GLAction]

section

variable {x y lo hi : FullRegister M α}

omit [Microstates.GLAction] in
theorem Canal.to (hx : Canal lo hi x) (l : Tight lo) (u : Tight hi)
    (hy : Here (marker M α) y) (my : Maxwell M y) (py : Liftable y)
    (hl : SqLE lo y) (hu : SqLE y hi) :
    Canal lo hi y :=
  have n := hx.regBounds.here.normal₂ hy
  have a := n.stop_le hx.lower hl
  have b := n.le_stop hx.upper hu
  ⟨⟨hy, l.between u a b, my, py⟩, a, b⟩

theorem kept_canal (l : Tight lo) (u : Tight hi) :
    ClosedDomain {x | Canal lo hi x} where
  regBounds h := h.regBounds
  closed {v _} h hy lim :=
    have h : ∀ n, Canal lo hi (v n) := h
    (h 0).to l u hy
      (maxwell_closed lim hy (fun n => (h n).regBounds.band) (fun n => (h n).regBounds.maxwell))
      (liftable_closed lim (fun n => (h n).regBounds.liftable))
      (SqLE.of_lim (.const lo) lim (fun n => .of_le (h n).lower))
      (SqLE.of_lim lim (.const hi) (fun n => .of_le (h n).upper))

end

variable [Microstates.RepDistance]

section

variable {x y lo hi : FullRegister M α}

private theorem custInf [Microstates.Paired] (hx : RegisterBounds x) (hy : RegisterBounds y) :
    RegisterBounds (x ⊓ y) :=
  ⟨hx.here.inf hy.here, hx.tight.inf hy.tight, hx.maxwell.inf hy.maxwell,
    hx.liftable.inf hy.liftable hx.band hy.band⟩

theorem RegisterBounds.geo (hx : RegisterBounds x) (hy : RegisterBounds y) (t) :
    RegisterBounds (geo x y t) :=
  ⟨hx.here.geo hy.here _, hx.tight.geo hy.tight _, hx.maxwell.geo hy.maxwell _,
    hx.liftable.geo hy.liftable _⟩

theorem Canal.geo (hx : Canal lo hi x) (hy : Canal lo hi y) (t) :
    Canal lo hi (geo x y t) :=
  ⟨hx.regBounds.geo hy.regBounds _, le_geo hx.lower hy.lower _, geo_le hx.upper hy.upper _⟩

end

section

variable {x lo hi : FullRegister M α} {y lo' hi' : FullRegister M β}

omit [DigitScale.Facts] [Microstates.GLAction] [Microstates.RepDistance] in
private theorem regBounds_iff :
    RegisterBounds x ↔ Here (marker M α) x ∧ Tight x ∧ Maxwell M x ∧ Liftable x :=
  ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩, fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

theorem regBounds_pair : RegisterBounds (pair x y) ↔ RegisterBounds x ∧ RegisterBounds y := by
  rw [regBounds_iff, regBounds_iff, regBounds_iff, ← pair_marker, here_pair,
    tight_pair, maxwell_pair, liftable_pair_iff]
  tauto

omit [DigitScale.Facts] [Microstates.GLAction] [Microstates.RepDistance] in
private theorem canal_iff :
    Canal lo hi x ↔ RegisterBounds x ∧ lo ≤ x ∧ x ≤ hi :=
  ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩, fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩

theorem canal_pair :
    Canal (pair lo lo') (pair hi hi') (pair x y) ↔ Canal lo hi x ∧ Canal lo' hi' y := by
  rw [canal_iff, canal_iff, canal_iff, regBounds_pair, pair_le_pair, pair_le_pair]
  tauto

end

variable [Microstates.Paired]

theorem liftable_paint {p : RotationTree ι GaussianGL} {x : FullRegister M (α ⊕ α)}
    (hp : p.Limited (BoundedGaussianGL M)) (hx : Padded x) (hl : Liftable x) :
    Liftable (paint p x) := by
  classical
  let := Fintype.ofFinite α
  refine (paint_prop (fun x => Padded x ∧ Liftable x) ?_ ?_ ?_ hp hx.band ⟨hx, hl⟩).2
  · rintro g x hg ⟨hx, hl⟩
    rw [rotor_eq hg hx]
    exact ⟨hx.turn (Twin.wire_wide hg), hl.turn hx (Twin.wire_wide hg)⟩
  · rintro x y hx hy t
    exact ⟨hx.1.vgeo hy.1 t, hx.2.vgeo hy.2 t⟩
  · intro u d h
    exact ⟨d.padded_of_rim (fun z => (h z).1) _, liftable_of_rim d (fun z => (h z).2) _⟩

section

attribute [local instance] free_mantle

variable {x lo hi r : FullRegister M (α ⊕ α)}

/-- Projection preserves custody between tight, metrically fixed stops. -/
theorem Canal.press (hx : Canal lo hi x) (hw : Modest M s)
    (l : Tight lo) (u : Tight hi) (fl : MetricFixed s lo) (fu : MetricFixed s hi)
    (hr : Here (marker M (α ⊕ α)) r) (fr : MetricFixed s r) :
    Canal lo hi (press s r x) := by
  have e : Seat s r := ⟨hr.band, fr⟩
  have here {a} (ha : Here r a) : Here (marker M (α ⊕ α)) a :=
    ⟨ha.band, hr.normal.trans ha.normal⟩
  refine e.press_prop_here (Canal lo hi) ⟨hx.regBounds.band, hr.normal₂ hx.regBounds.here⟩
    (fun _ ha h => (kept_canal l u).closed h (here ha))
    (fun _ _ => Canal.geo) ?_ hx
  intro p hp a b _ h hb zero
  classical
  let := Fintype.ofFinite α
  have pa := h.regBounds.tight.padded
  refine h.to l u (here hb) ?_
    ((liftable_paint (hw p hp) pa h.regBounds.liftable).congr_sq zero) ?_ ?_
  · exact maxwell_closed (.of_sq_zero zero) (here hb) (fun _ => paint_band p pa.band)
      (fun _ => maxwell_paint (hw p hp) pa h.regBounds.maxwell)
  · exact (SqLE.of_eq (sq_backwards (fl p hp))).trans
      ((SqLE.of_le (paint_mono p h.lower)).trans (SqLE.of_eq zero))
  · exact (SqLE.of_eq (sq_backwards zero)).trans
      ((SqLE.of_le (paint_mono p h.upper)).trans (SqLE.of_eq (fu p hp)))

end

private theorem canals [Facts]
    {a b q m : FullRegister M α}
    (hs : Charged s) (hw : Modest M s) (hf : MetricFixed s (pair a b))
    (ha : RegisterBounds a) (hb : RegisterBounds b) (hq : RegisterBounds q) (hm : RegisterBounds m) :
    ∃ t u : Set (FullRegister M α), ClosedDomain t ∧ ClosedDomain u ∧ a ∈ t ∧ b ∈ u ∧ q ∈ t ∧ m ∈ u ∧
      ∀ x ∈ t, ∀ y ∈ u,
        (fit s (pair a b) x y).1 ∈ t ∧ (fit s (pair a b) x y).2 ∈ u := by
  classical
  let := Fintype.ofFinite α
  have hr := regBounds_pair.mpr ⟨ha, hb⟩
  -- Stops are common scalar dilations of the two sides, using O(k) bits.
  obtain ⟨d,hd,bx,by'⟩ := hr.tight.common (regBounds_pair.mpr ⟨hq, hm⟩).tight
  obtain ⟨ba,bb⟩ := boxed_pair.mp bx
  obtain ⟨bq,bm⟩ := boxed_pair.mp by'
  let l (x : FullRegister M α) : FullRegister M α := FullRegister.turn ((M.dy (d+d))⁻¹ • 1) x
  let u (x : FullRegister M α) : FullRegister M α := FullRegister.turn (M.dy (d+d) • 1) x
  have eu := (hd.add hd).dyGL α
  have el := eu.symm
  have l₁ : Tight (l a) := ha.tight.turn el
  have l₂ : Tight (l b) := hb.tight.turn el
  have u₁ : Tight (u a) := ha.tight.turn eu
  have u₂ : Tight (u b) := hb.tight.turn eu
  have canal {x y : FullRegister M α} (bx : Boxed d x) (by' : Boxed d y) (cy : RegisterBounds y) :
      Canal (l x) (u x) y :=
    canal_iff.mpr ⟨cy, boxed_frame hd.fringe bx by'⟩
  refine ⟨_, _, kept_canal l₁ u₁, kept_canal l₂ u₂,
    canal ba ba ha, canal bb bb hb, canal ba bq hq, canal bb bm hm, ?_⟩
  -- Since stops are fixed metrically, the pair projection preserves the channel.
  intro x hx y hy
  have cxy := canal_pair.mpr ⟨hx, hy⟩
  apply canal_pair.mp
  rw [(projectionLaws M).pair_fit hs ⟨hr.band, hf⟩ ⟨a, b, rfl⟩
    ⟨cxy.regBounds.band, hr.here.normal₂ cxy.regBounds.here⟩]
  exact cxy.press hw (tight_pair.mpr ⟨l₁, l₂⟩) (tight_pair.mpr ⟨u₁, u₂⟩)
    (fast_turn_pair hw eu.wide.symm ha.tight.padded hb.tight.padded hf)
    (fast_turn_pair hw eu.wide ha.tight.padded hb.tight.padded hf)
    hr.here hf

omit [StateSpace.Facts] [Microstates.Ready] in
theorem BoundsStable.of_estimates [Facts] : BoundsStable where
  regBounds_inf := custInf
  regBounds_kept := canals

end OAI.NumberTheory.Transcendence.Schanuel.Return
