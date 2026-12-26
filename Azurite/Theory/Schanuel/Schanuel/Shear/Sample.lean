/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Shear/Sample.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Shear.Switch
public import Azurite.Theory.Schanuel.Schanuel.Presentation.CellAction
public import Azurite.Theory.Schanuel.Schanuel.Presentation.CellGenerator
import Azurite.Theory.Schanuel.Schanuel.Presentation.ColumnCost
import Azurite.Theory.Schanuel.Schanuel.Presentation.Fiber
public import Azurite.Theory.Schanuel.Schanuel.GHZ.System
public import Azurite.Theory.Schanuel.Schanuel.Broadcast.Pattern
import Azurite.Theory.Schanuel.Schanuel.Presentation.CellProduct
import Azurite.Theory.Schanuel.Schanuel.Presentation.VolumeLimit
public import Azurite.Theory.Schanuel.Schanuel.GHZ.CoreStates

set_option linter.all false -- as in the upstream build

section

/-!
# Bounding a tagged cell

One generator handles both branches of the tagged matrix.
-/

@[expose] public noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Shear
open Tensor Presentation ShiftedLattice Circuit Matrix Filter
open scoped Classical

section Pin
variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

lemma pin (t : ℝ) (net : Layout ℝ X) (y : ℝ) (B A : Matrix X X ℂ)
    (hA : A = 1 ∨ A = B) :
    ∃ E, Cost t (Gen.pulse net).pp.portLayout (packet net y B).pp.portLayout E 0 ∧
      (Gen.pulse net).pp.Action (packet net y B).pp A E := by
  have H : ∃ b : Bool, (packet net y B).mat.submatrix id (fun x => (x,b)) = A := by
    rcases hA with rfl|rfl
    · exact ⟨false, by ext; simp [packet,switch,Matrix.one_apply]⟩
    · exact ⟨true, by ext; simp [packet,switch]⟩
  obtain ⟨b,hb⟩ := H
  refine ⟨(probe (fun x => (x,b)))ᵀ, ?_, ?_⟩
  · apply Cost.transpose
    exact Cost.probe t (fun _ _ h => congrArg Prod.fst h)
      (fun _ _ _ e => ⟨e,fun _ => rfl⟩)
  · intro v x h
    rw [PP.sol_pp] at h ⊢
    rw [mulVec_mulVec, mul_probe, ← h]
    exact (congrArg (fun M : Matrix X X ℂ => M *ᵥ v) hb).trans
      (congrArg (fun w => A *ᵥ w) (Matrix.one_mulVec (v : X → ℂ)).symm)

lemma packet_rad (net : Layout ℝ X) (y : ℝ) (B : Matrix X X ℂ) :
    (packet net y B).portLayout.rad ≤ max (Gen.pulse net).portLayout.rad |y| :=
  le_trans (PortLayout.rad_prod_le (Gen.pulse net).portLayout (PortLayout.atom y Bool))
    (max_le_max le_rfl (PortLayout.rad_atom_le ..))

end Pin

variable {ι : Type} {W : Env ι} [Sound]

lemma vol_song {R : Reg ι} (g : ∀ i, Gen (R i)) (hr) :
    vol (Rep.song W R g hr).lat = trim W.U (fun i => (g i).vol (W.bell i)) := by
  rw [vol_floor_lat]
  congr 1
  funext i
  change (g i).pp.vol _ = _
  rw [PP.vol, Totals.pp, Gen.total, mul_div_cancel_left₀]
  positivity

variable {R : ThermalReg W.thermalScale} {net : ∀ i, Layout ℝ (R i)}
variable {x : Cell W R}

private lemma lat_packet
    (hx : x.Play (fun i => Gen.pulse (net i)))
    (y : ι → ℝ) (B A : Mats R.toFrame R.toFrame)
    (hA : ∀ i, A i = 1 ∨ A i = B i) (hr) :
    x.val.Arrow (Rep.song W R (fun i => packet (net i) (y i) (B i)) hr).lat A := by
  rw [← hx.lat]
  exact Rep.Lit.lat_arrow ⟨fun _ => 0, by simpa using W.mild_const 0,
    Eventually.of_forall (fun i => pin _ _ _ _ _ (hA i))⟩

lemma packet_call [HasCellAction]
    (hx : x.Play (fun i => Gen.pulse (net i)))
    {y : ι → ℝ} (hy : W.Mild (fun i => |y i| / W.eps i))
    (g : R ⇝ R) (s : ℝ) {a : ℝ}
    (h : ∀ᶠ i in W.U,
      (packet (net i) (y i) ((Real.exp (-s / W.t i) : ℂ) • g.mat i)).vol (W.bell i) -
        (Gen.pulse (net i)).vol (W.bell i) ≤ a) :
    call x (run g x) s ≤ a := by
  let B : Mats R.toFrame R.toFrame := fun i =>
    (Real.exp (-s / W.t i) : ℂ) • g.mat i
  let G := fun i => packet (net i) (y i) (B i)
  have hr : W.Mild (fun i => (G i).portLayout.rad / W.eps i) :=
    (hx.mild.max hy).of_le fun i => by
      rw [max_div_div_right (W.eps_pos i).le]
      exact div_le_div_of_nonneg_right (packet_rad ..) (W.eps_pos i).le

  let z := (Rep.song W R G hr).lat
  have hd : x.val ≤ z := (Lat.arrow_one_iff _ _).mp
    (lat_packet hx y B 1 (fun _ => Or.inl rfl) hr)
  have hf : shift (run g x).val (-s) ≤ z := by
    rw [Cell.run_val, MatrixIso.act, Lat.rescale_self, Lat.shift_eq, Lat.push_push, Lat.push_le]
    refine lat_packet hx y B _ (fun i => Or.inr ?_) hr
    rw [dilation, Matrix.smul_mul, Matrix.one_mul]
  have u : call x.val (run g x).val s ≤ algebraMap ℝ _ a := by
    rw [call_eq_gap]
    apply (gap_mono_left hf _).trans
    rw [gap_eq_sub hd, ← hx.lat]
    dsimp only [z]
    rw [vol_song, vol_song, ← trim_sub, ← trim_const]
    exact trim_mono h
  rw [← Cell.liftH_call] at u
  exact (liftH_le (H := RealGerm W.U)).mp u

open MeasureTheory

private lemma tail_bound {u v : Cell W R} {h : ℝ} (hh : 0 < h)
    (hb : ∀ s, 0 ≤ s → call u v s ≤ 15 * (h * Real.exp (-s / (8*h)))) :
    tail u v 0 ^ 2 ≤ 240 * h^2 := by
  have ha : -1 / (8*h) < 0 := by rw [neg_div]; simp; positivity
  calc
    _ ≤ 2 * ∫ s in Set.Ioi 0, 15*h * Real.exp ((-1 / (8*h)) * s) := by
      rw [tail_sq]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply setIntegral_mono_on (integrable_call_Ioi ..)
        ((integrableOn_exp_mul_Ioi ha 0).integrable.const_mul _)
        measurableSet_Ioi
      intro s hs
      rw [div_mul_eq_mul_div, neg_one_mul, mul_assoc]
      exact hb s (le_of_lt hs)
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Ioi ha, mul_zero, Real.exp_zero,
        div_div_eq_mul_div]
      ring

lemma dist_bound [HasCellAction] (x : Cell W R) (g : R ⇝ R) {h : ℝ} (hh : 0 < h)
    (h₁ : ∀ s, 0 ≤ s → call x (run g x) s ≤ 15 * (h * Real.exp (-s / (8*h))))
    (h₂ : ∀ s, 0 ≤ s → call x (run (invG g) x) s ≤ 15 * (h * Real.exp (-s / (8*h)))) :
    dist (run g x) x ≤ 128 * h := by
  have e : call (run g x) x = call x (run (invG g) x) := by
    rw [← LatticeAction.call_run (invG g) (run g x) x, run_inv g x]
  rw [← e] at h₂
  nlinarith [tail_bound hh h₁, tail_bound hh h₂, dist_sq_tail (run g x) x]

end OAI.NumberTheory.Transcendence.Schanuel.Shear
end

end

/-!
# The single-sample bound for a shear
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Shear

open Tensor Presentation Circuit GHZ Filter Topology
open scoped Classical

/-- Single-sample estimate. -/
def SampleBound : Prop :=
  ∀ (r : Tune) {v : Tensor.Flat.Profile}, v.Tight → PeriodRelations.Score.Conic v →
  ∀ (p : Places.Sample v r.t) (c : ℂ), ‖c‖ ≤ Real.exp (-r.a*r.k) →
  (r.shearPacket c (Real.exp (-r.s / r.t))).vol ⟨_, p.P, r.side⟩ ≤ 15*r.tail

private lemma packet_vol_inst {X : Type} (F F' : Fintype X) (d d' : DecidableEq X)
    [Nonempty X] (net : Layout ℝ X) (y : ℝ) (B : Matrix X X ℂ) (b : VolumeData) :
    (letI := F; letI := d; (packet net y B).vol b) =
      (letI := F'; letI := d'; (packet net y B).vol b) := by
  obtain rfl : F = F' := Subsingleton.elim ..
  obtain rfl : d = d' := Subsingleton.elim ..
  rfl

private lemma inverse_inst {X : Type} (F F' : Fintype X) (d d' : DecidableEq X)
    (A B C : Matrix X X ℂ)
    (h : letI := F; letI := d; A * B = 1)
    (k : letI := F'; letI := d'; C * A = 1) :
    B = C := by
  obtain rfl : F = F' := Subsingleton.elim ..
  obtain rfl : d = d' := Subsingleton.elim ..
  let := F
  let := d
  exact (left_inv_eq_right_inv k h).symm

lemma vol_pulse_pair {X Y : Type}
    [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (y z : ℝ) (b : VolumeData) :
    (Gen.pulse ((Layout.atom y X).prod (Layout.atom z Y))).vol b = 0 := by
  rw [← Gen.pulse_prod, ← Gen.wire_pulse, ← Gen.wire_pulse, Gen.vol_prod,
    Gen.vol_wire, Gen.vol_wire, add_zero]

variable {ι : Type} {W : Env ι}

namespace Lantern

variable (P : Pattern W.thermalScale)

abbrev post : ThermalReg W.thermalScale := P.block Quart ◇ P.block Bit
abbrev n (i : ι) : ℕ := 2 ^ P.bits i

def wave (r : OffDiagonal) (i : ι) (c : ℂ) :
    Matrix (post P i) (post P i) ℂ := r.wave (n P i) c

lemma wave_back (r : OffDiagonal) (g : post P ⇝ post P) (i : ι) (c : ℂ)
    (h : g.mat i = wave P r i c) :
    (invG g).mat i = wave P r i (-c) := by
  rw [MatrixIso.mat_invG]
  have hf := g.forward i
  rw [h] at hf
  have hk : r.wave (n P i) (-c) * r.wave (n P i) c = 1 := by
    rw [OffDiagonal.wave_mul, neg_add_cancel, OffDiagonal.wave_zero]
  exact inverse_inst _ _ _ _ _ _ _ hf hk

def y (u : ℝ) (i : ι) := P.k * u * W.eps i

def shore (u v : ℝ) (i : ι) : Layout ℝ (post P i) :=
  (Layout.atom (y P u i) (P.block Quart i)).prod (.atom (y P v i) (P.block Bit i))

lemma gap (te : W.t = W.eps) {u v : ℝ} (hu : |u| ≤ 2) (hv : |v| ≤ 2) (i : ι) :
    |y P u i - y P v i| ≤ 4*P.k*W.t i := by
  have := P.pos
  have := W.eps_pos i
  rw [y,y,← sub_mul,← mul_sub,abs_mul,abs_mul,
    abs_of_pos P.pos, abs_of_pos (W.eps_pos i), te, mul_comm P.k]
  gcongr
  exact (abs_sub _ _).trans (by linarith)

lemma good (te : W.t = W.eps) {a : ℝ} (ha : 0 ≤ a) :
    ∀ᶠ i in W.U, Good P.k a (W.t i) (n P i) := by
  apply eventually_good P.one_lt ha W.t_pos (fun _ => Nat.cast_nonneg _) W.t_zero
  rw [te]
  simp only [n, Nat.cast_pow, Nat.cast_ofNat]
  exact P.law

variable [Sound] [HasCellAction] (T : System W)

def beam (u v : ℝ) : Cell W (post P) :=
  T.ghz (P.block Quart) (P.k*u) (P.k*u) ⊠ T.ghz (P.block Bit) (P.k*v) (P.k*v)

variable [HasInterchange]

lemma play (u v : ℝ) :
    (beam P T u v).Play (fun i => Gen.pulse (shore P u v i)) := by
  rw [beam, Cell.pack_eq_tensor]
  exact (GHZ.System.play_wire T (P.warm_block Quart) (P.k*u)).prod_pulse
    (GHZ.System.play_wire T (P.warm_block Bit) (P.k*v))

lemma bound (lum : SampleBound) (te : W.t = W.eps)
    (r : OffDiagonal) {u v a : ℝ} (hu : |u| ≤ 2) (hv : |v| ≤ 2) (ha : 0 ≤ a)
    {c : ℂ} (hc : ‖c‖ ≤ Real.exp (-a*P.k))
    (g : post P ⇝ post P) (hg : ∀ i, g.mat i = wave P r i c)
    (s : ℝ) (hs : 0 ≤ s) :
    ShiftedLattice.call (beam P T u v) (run g (beam P T u v)) s ≤
      15 * (span P.k a * Real.exp (-s / (8*span P.k a))) := by
  apply packet_call (play P T u v) (mildPos W (P.k*u))
  obtain ⟨prof,ht,hcon,hp⟩ := T.sampled
  filter_upwards [good P te ha] with i hi
  have hpulse : (Gen.pulse (shore P u v i)).vol (W.bell i) = 0 :=
    vol_pulse_pair (X := P.block Quart i) (Y := P.block Bit i) _ _ _
  rw [hpulse, sub_zero, hg]
  obtain ⟨p,pe⟩ := hp i
  let r' : Tune := {
    toOffDiagonal := r, n := n P i, k := P.k, a := a, t := W.t i, s := s
    y := y P u i, z := y P v i, side := W.side i
    good := hi, strike := hs, gap := gap P te hu hv i
  }
  have hv' : (r'.shearPacket c (Real.exp (-s / W.t i))).vol (W.bell i) ≤ 15*r'.tail := by
    rw [Env.bell, ← pe]
    exact lum r' ht hcon p c hc
  exact le_trans (le_of_eq (packet_vol_inst _ _ _ _ _ _ _ _)) hv'

/-- The thermal two-wire bound, in the cell model. -/
lemma flame (lum : SampleBound) (te : W.t = W.eps)
    (r : OffDiagonal) {u v a : ℝ} (hu : |u| ≤ 2) (hv : |v| ≤ 2) (ha : 0 ≤ a)
    (g : post P ⇝ post P) (hg : ∀ i, g.mat i = wave P r i (Real.exp (-a*P.k))) :
    dist (run g (beam P T u v)) (beam P T u v) * arc P.k ≤
      ThermalSystem.peak * Real.exp (-a / ThermalSystem.peak) := by
  apply le_trans _ (span_pay P.one_lt ha)
  apply mul_le_mul_of_nonneg_right _ (arc_pos P.one_lt).le
  have hc : ‖(Real.exp (-a*P.k) : ℂ)‖ ≤ Real.exp (-a*P.k) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact dist_bound _ _ (span_pos P.one_lt a)
    (bound P T lum te r hu hv ha hc g hg)
    (bound P T lum te r hu hv ha (by rw [norm_neg]; exact hc) (invG g)
      (fun i => wave_back P r g i _ (hg i)))

end Lantern

end OAI.NumberTheory.Transcendence.Schanuel.Shear
