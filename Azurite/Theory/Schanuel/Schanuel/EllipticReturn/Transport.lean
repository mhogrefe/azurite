/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/EllipticReturn/Transport.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.EllipticReturn.Stability
import Azurite.Theory.Schanuel.Schanuel.Register.CarryEntropy
import Azurite.Theory.Schanuel.Schanuel.MatrixAction.Carry
public import Azurite.Theory.Schanuel.Schanuel.EllipticTwist.Comparison
public import Azurite.Theory.Schanuel.Schanuel.PhaseTest.CenterBound
public import Azurite.Theory.Schanuel.Schanuel.EllipticReturn.Entropy

set_option linter.all false -- as in the upstream build

section

/-!
# Entropy bounds under a change of basis

Carry estimates bound the errors in the transformed phase and step.
The midpoint inequality then controls the discrepancy between the two
deck actions on near-optimal states.
-/

@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed

open StateSpace Circuit Return CAT DigitPhase
open scoped MatrixGroups

lemma cut_digital (n a b : ℕ) (h : n = a + b) :
    Digital (Bits.cut a b (n := n)) where
  zero := Bits.cut_zero a
  add f g := by
    apply drift_bit 0 1
    intro x
    obtain ⟨⟨p,r⟩, hp⟩ := (Bits.chart a b h).symm.surjective (f x)
    obtain ⟨⟨q,s⟩, hq⟩ := (Bits.chart a b h).symm.surjective (g x)
    have he (z) : Bits.cut a b z = (Bits.chart a b h z).2 := rfl
    rw [← hp, ← hq, Bits.chart_symm_add]
    cases p.carry q <;> simp [he]

/-- Cf `Readout.dist_run_read_sq_le` for the same idea in an earlier setting. -/
lemma drift_read (A : StateSpace) {X Y : Type} [Alphabet X] [AddCommGroup Y]
    (f : X → Y) (σ : Equiv.Perm X) {B} (g : Y → Y)
    (h : Drift (f ∘ σ) (g ∘ f) B) :
    dist (run σ (A.read f 1)) (A.read f 1) ≤ 2 * √B := by
  have e := A.run_read σ (f ∘ σ) zero_le_one
  rw [show (f ∘ σ) ∘ σ.symm = f by ext; simp] at e
  conv_lhs => arg 2; rw [← e]
  rw [dist_run]
  let d (x : X) := f (σ x) - g (f x)
  rw [← zero_add (2 * _), ← Real.sqrt_zero]
  apply PhaseTest.dist_joint _ (t := fun x => (f x, d x)) .fst
  · intro x y r
    simpa [d] using congrArg (fun p : Y × Y => p.2 + g p.1) r
  · rw [add_zero]; exact (shannon_equiv σ f).ge
  · exact (shannon_pair_le f d).trans (add_le_add le_rfl h)

/-- Cf the analogous `Readout.read_snd`. -/
lemma read_snd (A : StateSpace) (X Y : Type) [Alphabet X] [Alphabet Y] :
    A.read (Prod.snd : X × Y → Y) 1 = A.anchor X 0 ⊠ A.anchor Y 1 := by
  let u (_ : X) := ()
  have eu : A.read u 1 = A.anchor X 0 := by
    rw [← A.read_zero u, ← dist_eq_zero]
    apply sq_eq_zero_iff.mp
    rw [A.dist_read_sq _ zero_le_one (le_refl 0)]
    simp [u]
  rw [← eu, ← A.read_id Y zero_le_one, ← A.read_pair _ _ zero_le_one, ← dist_eq_zero]
  have h : Refines Prod.snd (Prod.map u (@id Y)) := fun _ _ e => Prod.ext rfl e
  apply sq_eq_zero_iff.mp
  rw [A.dist_read_of_refines h zero_le_one,
    shannon_eq h (fun _ _ e => congrArg (Prod.snd (α := Unit)) e), sub_self, mul_zero]

namespace ThetaScale
variable {C₀ : ℝ} (F : ThetaScale C₀)

def highBit : Bits F.n → Bits F.hi := Bits.cut F.lo F.hi
def score : Line F.n → Line F.hi := Line.cut F.lo F.hi

lemma step_eq : F.step = F.A.read F.score 1 := by
  rw [step, DigitPhase.step, ← read_snd, F.A.run_read _ _ zero_le_one]
  rfl

lemma score_entropy : shannon F.score = width (Line F.hi) :=
  (shannon_equiv (Line.chart _ _ F.split) Prod.snd).trans (shannon_snd _ _)

lemma digital_high : Digital F.highBit := cut_digital _ _ _ F.split

theorem step_motion (γ : SL(2, ℤ)) :
    dist (run (motion F.n γ) F.step) F.step ≤ 2 * √(motionCost γ) := by
  rw [F.step_eq]
  exact drift_read _ _ _ (motion F.hi γ) (F.digital_high.motion_drift γ)

private lemma step₂_eq : F.step₂ = F.A.read (fourfold F.highBit) 1 := by
  rw [step₂, F.step_eq, ← F.A.read_pair _ _ zero_le_one]
  rfl

private lemma cost_28 : 2 * √28 ≤ 12 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow, Real.sq_sqrt]; norm_num; norm_num

private lemma step_jitter (g : Deck) :
    dist (run (jitter F.n g) F.step₂) F.step₂ ≤ 12 := by
  rw [step₂_eq]
  refine (drift_read _ _ _ id ?_).trans cost_28
  exact (F.digital_high.fourfold (jitter_drift g)).mono (by norm_num)

private lemma step_basis :
    dist (run (basisPerm F.n) F.step₂) F.step₂ ≤ 12 := by
  rw [step₂_eq]
  refine (drift_read _ _ _ (butterfly _) ?_).trans cost_28
  exact (F.digital_high.basis_perm (fun x => x)).mono (by norm_num)

/-! ### Low digits and queries -/

def fractional (x : Bits F.n) : ℝ := (x.cut 0 F.lo).frac

lemma fractional_mem (x) : F.fractional x ∈ Set.Ico 0 1 := Bits.frac_mem _

lemma lo_le : F.lo ≤ F.n := by have := F.split; omega

lemma digital_fractional : Digital F.fractional where
  zero := by simp [fractional]
  add f g := by
    apply drift_bit 0 (-1)
    intro x
    simp only [fractional, Bits.cut_zero_eq_low F.lo_le, map_add]
    rcases Bits.frac_add (Bits.low F.lo_le (f x)) (Bits.low F.lo_le (g x)) with h|h
    · exact .inl (by linarith)
    · exact .inr (by linarith)

lemma ask_eq (v y) :
    F.ask v y = F.fractional y.1 + v * F.fractional y.2 := rfl

lemma norm_fractional (x) : ‖(F.fractional x : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (F.fractional_mem x).1]
  exact (F.fractional_mem x).2.le

lemma ask_norm (v y) : ‖F.ask v y‖ ≤ 1 + ‖v‖ := by
  rw [F.ask_eq]
  refine (norm_add_le ..).trans (add_le_add (F.norm_fractional _) ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (F.norm_fractional _)

lemma ask_norm' {v} (hv : ‖v‖ ≤ 4) (y) : ‖F.ask v y‖ ≤ 5 :=
  (F.ask_norm v y).trans (by linarith)

lemma ask_dist (v w y) : dist (F.ask v y) (F.ask w y) ≤ dist v w := by
  rw [F.ask_eq, F.ask_eq, dist_add_left, dist_eq_norm, ← sub_mul, norm_mul, ← dist_eq_norm]
  exact mul_le_of_le_one_right dist_nonneg (F.norm_fractional _)

private def query (v : ℂ) : ℝ × ℝ →+ ℂ where
  toFun p := p.1 + v * p.2
  map_zero' := by simp
  map_add' := by intros; simp; ring

private lemma pay_transfer {X : Type} [Alphabet X] {x : F.A X} (hx : Lower 0 x)
    (σ : Equiv.Perm X) (f : X → ℂ) (hf : ∀ y, ‖f y‖ ≤ 5)
    (g : X → ℂ) (hg : ∀ y, ‖g y‖ ≤ 10)
    (h : Drift (f ∘ σ) g 28)
    (hm : 42 ≤ F.m)
    (hp : F.T.pay x g ≤ 2 * F.m) :
    F.T.pay (run σ x) f ≤ 4 * F.m := by
  rw [F.T.pay_run]
  let e : X → ℂ := (f ∘ σ) - g
  rw [show (fun y => f (σ y)) = e + g from (sub_add_cancel _ _).symm]
  refine (F.T.pay_add ..).trans ?_
  have he (y) : ‖e y‖ ≤ 15 := (norm_sub_le ..).trans
    ((add_le_add (hf _) (hg _)).trans (by norm_num))
  have h' : 2 * √(shannon e) ≤ 12 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num)).trans cost_28
  linarith [F.T.pay_lower_le hx he]

variable [ControlLaw]

omit [ControlLaw] in
private lemma dist_transfer (hm : 42 ≤ F.m) {v} {x : F.A (Line F.n)} (hx : F.NearOptimal v x)
    (σ : Equiv.Perm (LinePair F.n)) (hs : dist (run σ F.step₂) F.step₂ ≤ 12) :
    dist (run σ (x ⊠ x)) F.step₂ ≤ F.R₂ + 4 * F.m := by
  refine (dist_triangle _ (run σ F.step₂) _).trans ?_
  rw [dist_run]
  linarith [F.pair_dist_le hx.dist_le hx.dist_le]

theorem nearOptimal_jitter (hm : 42 ≤ F.m) {v} (hv : ‖v‖ ≤ 4)
    {x : F.A (Line F.n)} (hx : F.NearOptimal v x) (g : Deck) :
    F.PairNearOptimal v v (run (jitter F.n g) (x ⊠ x)) := by
  have l : Lower 0 (x ⊠ x) := Lower.pack hx.lower hx.lower
  have h := (F.digital_fractional.fourfold (jitter_drift (n := F.n) g)).mono
    (show (4:ℝ) * (1 + 6) ≤ 28 by norm_num)
  have n (y) : ‖F.ask v y‖ ≤ 10 := (F.ask_norm' hv y).trans (by norm_num)
  refine ⟨l.run _, ?_, ?_, F.dist_transfer hm hx _ (F.step_jitter g)⟩
  · apply F.pay_transfer l _ _ (fun _ => F.ask_norm' hv _) (fun y => F.ask v y.1)
      (fun _ => n _) (h.fst.map (query v)) hm
    rw [F.T.pay_left]; linarith [hx.pay]
  · apply F.pay_transfer l _ _ (fun _ => F.ask_norm' hv _) (fun y => F.ask v y.2)
      (fun _ => n _) (h.snd.map (query v)) hm
    rw [F.T.pay_right]; linarith [hx.pay]

theorem nearOptimal_basis (hm : 42 ≤ F.m)
    {x : F.A (Line F.n)} (hx : F.NearOptimal Complex.I x) :
    F.PairNearOptimal (-Complex.I) Complex.I (run (basisPerm F.n) (x ⊠ x)) := by
  have l : Lower 0 (x ⊠ x) := Lower.pack hx.lower hx.lower
  have h := (F.digital_fractional.basis_perm (fun x => x)).mono
    (show (16 : ℝ) ≤ 28 by norm_num)
  let a (y : LinePair F.n) := F.ask Complex.I y.1
  let b (y : LinePair F.n) := F.ask Complex.I y.2
  have ni : ‖Complex.I‖ ≤ 4 := by norm_num
  have n (u : ℂ) (hu : ‖u‖ = 1) (y) : ‖(a + u • b) y‖ ≤ 10 := by
    change ‖a y + u * b y‖ ≤ _
    refine (norm_add_le ..).trans ?_
    rw [norm_mul, hu, one_mul]
    exact (add_le_add (F.ask_norm' ni _) (F.ask_norm' ni _)).trans (by norm_num)
  have p (u : ℂ) (hu : ‖u‖ = 1) : F.T.pay (x ⊠ x) (a + u • b) ≤ 2 * F.m := by
    rw [two_mul]
    refine (F.T.pay_add ..).trans (add_le_add ?_ ((F.T.pay_unit _ _ hu.le).trans ?_))
    · unfold a; rw [F.T.pay_left]; exact hx.pay
    · unfold b; rw [F.T.pay_right]; exact hx.pay
  refine ⟨l.run _, ?_, ?_, F.dist_transfer hm hx _ F.step_basis⟩
  · have nn : ‖-Complex.I‖ = 1 := by simp
    have nn' : ‖-Complex.I‖ ≤ 4 := by norm_num
    apply F.pay_transfer l _ _ (fun _ => F.ask_norm' nn' _) _ (n _ nn) _ hm (p _ nn)
    refine (h.fst.map (query (-Complex.I))).via_eq ?_
    intro y
    apply congrArg (fun z => F.ask (-Complex.I) (basisPerm F.n y).1 - z)
    simp [a, b, ask_eq, query, butterfly_apply, fourfold, twofold]
    linear_combination -(F.fractional y.2.2 : ℂ) * Complex.I_sq
  · apply F.pay_transfer l _ _ (fun _ => F.ask_norm' ni _) _ (n _ Complex.norm_I)
      _ hm (p _ Complex.norm_I)
    refine (h.snd.map (query Complex.I)).via_eq ?_
    intro y
    apply congrArg (fun z => F.ask Complex.I (basisPerm F.n y).2 - z)
    simp [a, b, ask_eq, query, butterfly_apply, fourfold, twofold]
    linear_combination (F.fractional y.2.2 : ℂ) * Complex.I_sq

end ThetaScale

namespace ThetaScale

variable {C₀ : ℝ} (F : ThetaScale C₀)

def braid (x : F.A (Line F.n)) : F.A (PairBus F.n) :=
  run (pairEquiv _) (run (basisPerm _) (x ⊠ x))

lemma dist_braid (x y) : dist (F.braid x) (F.braid y) ≤ 2 * dist x y := by
  rw [braid, braid, dist_run, dist_run, two_mul]
  exact dist_pack_le ..

lemma braid_chord (x y t) :
    F.braid (chord x y t) = chord (F.braid x) (F.braid y) t := by
  unfold braid
  rw [← chord_pack, run_chord, run_chord]

lemma braid_wMap : WMap F.braid := by
  have h : WMap (fun x : F.A (Line F.n) => x ⊠ x) :=
    ⟨continuous_pack.comp (continuous_id.prodMk continuous_id),
      fun u v h => PreservesInterpolation.wMap_pack.map u u v h⟩
  exact (PreservesInterpolation.wMap_run _).comp ((PreservesInterpolation.wMap_run _).comp h)

variable [ControlLaw] [DigitPhase.Facts]

theorem braid_spin (hm : 42 ≤ F.m) {v} (hv : ‖v‖ ≤ 4) {x} (hx : F.NearOptimal v x)
    (g : Deck) :
    dist (run (spin F.n Unit (cayley g)) (F.braid x))
      (F.braid (run (motion F.n g) x)) ≤ 200 * F.loss := by
  have e : (basisPerm F.n ⨟ (pairEquiv F.n ⨟ spin F.n Unit (cayley g)) : LinePair F.n ⇝ PairBus F.n) =
      jitter F.n g ⨟ (couple F.n g ⨟ (basisPerm F.n ⨟ pairEquiv F.n)) := by
    refine Equiv.ext fun y => ?_
    change spin _ Unit _ (pairEquiv _ (basisPerm F.n y)) =
      pairEquiv _ (basisPerm _ (couple _ g (jitter _ g y)))
    rw [jitter_eq, pairEquiv_wing]
  have p : run (motion F.n g) x ⊠ run (motion F.n g) x =
      run (couple F.n g) (x ⊠ x) := (run_par (motion F.n g) (motion F.n g) x x).symm
  rw [braid, braid, p, ← run_seq, ← run_seq, e, run_seq, run_seq, run_seq,
    dist_run, dist_run, dist_run]
  exact (F.nearOptimal_jitter hm hv hx g).close (hx.pair hx) hv hv

theorem braid_brush (hm : 42 ≤ F.m) {v} (hv : ‖v‖ ≤ 4) {x} (hx : F.NearOptimal v x)
    (p : BoundaryRotation Deck) :
    dist (p.run (fun g => run (spin F.n Unit (cayley g))) (F.braid x))
      (F.braid (p.run (fun g => run (motion F.n g)) x)) ≤ 200 * F.loss := by
  let u := p.boundary (fun g => run (motion F.n g)) x
  let b : C(Circle, F.A (PairBus F.n)) :=
    ⟨_, F.braid_wMap.continuous.comp u.continuous⟩
  rw [BoundaryRotation.run, BoundaryRotation.run, F.braid_wMap.map u b (fun _ => rfl)]
  refine (lipschitz_wCenter.dist_le_mul ..).trans ?_
  rw [NNReal.coe_one, one_mul]
  refine (ContinuousMap.dist_le (by linarith [F.loss₀])).mpr fun z => ?_
  change dist _ (F.braid (u z)) ≤ _
  dsimp only [u]
  rw [BoundaryRotation.boundary_apply, BoundaryRotation.boundary_apply, F.braid_chord]
  refine (dist_chord_le ..).trans ?_
  rw [dist_self, mul_zero, zero_add]
  exact (mul_le_of_le_one_left dist_nonneg (p.a z).2.2).trans (F.braid_spin hm hv hx _)

end ThetaScale

theorem ThetaTransport.of_estimates [StateSpace.Facts] [DigitPhase.Facts] (h : SingleReturn) : ThetaTransport := by
  intro C₀ hC₀ S hS
  obtain ⟨C, hC, e⟩ := h C₀ hC₀ S hS
  obtain ⟨B, hB, s⟩ := ThetaScale.spark_nearOptimal C₀
  refine ⟨200 + B + 2 * C, by linarith, ?_⟩
  intro F hr
  obtain ⟨x, hx⟩ := e F (hr.mono (by linarith))
  have hm : 42 ≤ F.m := by linarith [hr.m]
  refine ⟨fun a => F.braid (x a), ?_, ?_⟩
  · specialize s F (by linarith [hr.m])
    have n := (s false).pair (s true)
    rw [twist_true, twist_false, Complex.conj_I] at n
    dsimp only
    rw [ThetaScale.seed, ThetaScale.braid, dist_run]
    refine (n.close (F.nearOptimal_basis hm (hx.nearOptimal regionI)) (by norm_num) (by norm_num)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) F.loss₀.le
  · intro ε a b p r
    refine (dist_triangle ..).trans
      ((add_le_add (F.braid_brush hm a.2.1 (hx.nearOptimal a) p) ((F.dist_braid ..).trans
        (mul_le_mul_of_nonneg_left (hx.transport r) (by norm_num)))).trans ?_)
    have g := mul_nonneg (eps_nonneg r) F.R₀.le
    have hb : 0 ≤ B := by linarith
    linarith only [g, mul_nonneg hb (add_nonneg F.loss₀.le g)]
end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed
end
end

end

section

/-!
# Packing in a modular chart

Low digits determine the elliptic coordinate at the selected scale.
The packing index records the exit displacement used to estimate the
phase and the step after the deck action.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed.ThetaScale

open Circuit EllipticTwist DiskExit PhaseTest
open scoped MatrixGroups UpperHalfPlane

/-! ### Splitting the label at the focus -/

variable {C₀ : ℝ} (F : ThetaScale C₀)

theorem focus_exists :
    ∃ p : ℕ, ((2:ℝ)^p)^2 ≤ F.k ∧ F.k ≤ 4 * ((2:ℝ)^p)^2 := by
  obtain ⟨p,x,y⟩ := exists_nat_pow_near F.k₁ (show (1:ℝ) < 2^2 by norm_num)
  rw [pow_succ, mul_comm, pow_right_comm] at y
  rw [pow_right_comm] at x
  exact ⟨p,x, by linarith⟩

def zoom : ℕ := F.focus_exists.choose
def alpha : ℂ := (2^F.zoom)⁻¹

theorem zoom_sq : ((2:ℝ)^F.zoom)^2 ≤ F.k ∧ F.k ≤ 4 * ((2:ℝ)^F.zoom)^2 :=
  F.focus_exists.choose_spec

lemma alpha_one : ‖F.alpha‖ ≤ 1 := by
  simp [alpha]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

lemma alpha_sq : ‖F.alpha‖^2 * F.k ≤ 4 := by
  simp [alpha]
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ (by positivity)).mpr F.zoom_sq.2

lemma zoom_lo : F.zoom ≤ F.lo :=
  (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    ((le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide : 2 ≠ 0)).trans
      (F.zoom_sq.1.trans F.lk))

lemma zoom_cost : 2 * F.zoom * Real.log 2 ≤ Real.log F.k := by
  simpa [Real.log_pow, mul_assoc] using Real.log_le_log (by positivity) F.zoom_sq.1

def focus := F.lo - F.zoom
def coarse := F.zoom + F.hi

lemma focus_add : F.focus + F.zoom = F.lo :=
  Nat.sub_add_cancel F.zoom_lo

lemma split_focus : F.n = F.focus + F.coarse := by
  rw [coarse, ← add_assoc, F.focus_add]; exact F.split

abbrev PackingIndex := Screen F.focus
abbrev Book := F.PackingIndex × Screen F.coarse

def bind : Line F.n ≃ F.Book :=
  (axis F.n).toEquiv.trans (Chip.chart _ _ F.split_focus _)

def view (γ : SL(2, ℤ)) : F.Book ≃ Line F.n :=
  F.bind.symm.trans (motion F.n γ)

/-! ### The midpoint offset
For the low glyph use physical coordinate in half-shifted units
to ensure off lattice. -/

def level := 2^(F.focus+1)

def spot (g : F.PackingIndex) : Row := fun i => ((g i).val + 1/2) / 2^F.focus

lemma level_pos : 0 < F.level := pow_pos (by decide) _

lemma spot_level (g) : Level F.level (F.spot g) := by
  refine ⟨fun i => 2 * ((g i).val : ℤ) + 1, ?_⟩
  ext i
  simp [inc, spot, level, pow_succ]
  field_simp

lemma spot_off (g) : Off (F.spot g) := by
  intro n h
  have h0 := congrFun h 0
  simp only [spot, inc] at h0
  have b : 2 * ((g 0).val : ℝ) + 1 = 2 * ((n 0 : ℝ) * 2^F.focus) := by
    field_simp at h0
    linarith
  have z : 2 * ((g 0).val : ℤ) + 1 = 2 * (n 0 * 2^F.focus) := by exact_mod_cast b
  omega

def location (γ : SL(2, ℤ)) (v : ℍ) (g : F.PackingIndex) : ℂ :=
  arg v (move γ (F.spot g))

def inspect (γ : SL(2, ℤ)) (v : ℂ) : F.Book → ℂ :=
  F.ask v ∘ F.view γ

def index (γ : SL(2, ℤ)) : F.Book → Line F.hi :=
  F.score ∘ F.view γ

/-! ### Lift calculus -/

private def reprInt {n} (x : Screen n) : IntRow := fun i => (x i).val

private lemma digit_repr {n} (x : Screen n) : digit n (reprInt x) = x := by
  ext; simp [digit, reprInt]

private lemma digit_sub (n) (x y : IntRow) :
    digit n (x - y) = digit n x - digit n y := by
  ext; simp [digit]

private lemma digit_zero_iff (n) (x : IntRow) :
    digit n x = 0 ↔ ∃ z, x = (2^n : ℕ) • z := by
  constructor
  · intro h
    have d (i) : ∃ z : ℤ, x i = ((2^n : ℕ) : ℤ) * z :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h i)
    choose z hz using d
    exact ⟨z, by ext; rw [hz, Pi.smul_apply, nsmul_eq_mul]⟩
  · rintro ⟨z,rfl⟩
    funext i
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      ⟨z i, by rw [Pi.smul_apply, nsmul_eq_mul]⟩

private lemma digit_iff {n} (x : IntRow) (y : Screen n) :
    digit n x = y ↔ ∃ z, x = (2^n : ℕ) • z + reprInt y := by
  simp_rw [← sub_eq_iff_eq_add, ← digit_zero_iff, digit_sub, digit_repr, sub_eq_zero]

private lemma digit_joint {a b n} (h : n = a + b) (y : Screen a × Screen b)
    (w : IntRow) :
    digit n w = (Chip.chart _ _ h _).symm y ↔
      ∃ H, digit b H = y.2 ∧ w = reprInt y.1 + (2^a : ℕ) • H := by
  have s : reprInt ((Chip.chart _ _ h _).symm y) =
      reprInt y.1 + (2^a : ℕ) • reprInt y.2 := by
    ext i
    rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
    simp only [reprInt]
    exact_mod_cast Bits.chart_symm_val _ _ h (y.1 i, y.2 i)
  rw [digit_iff, s]
  simp_rw [digit_iff]
  rw [h, pow_add]
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨_, ⟨z,rfl⟩, ?_⟩
    rw [mul_smul, smul_add]; abel
  · rintro ⟨_,⟨z,rfl⟩,rfl⟩
    refine ⟨z,?_⟩
    rw [mul_smul, smul_add]; abel

/-- Express query on a line in an arbitrary lift; the discarded part
is itself a lift of the high score. -/
private lemma lift_score (v : ℍ) (x : Line F.n)
    (w : IntRow) (hw : digit F.n w = axis F.n x) :
    ∃ H, digit F.hi H = axis F.hi (F.score x) ∧
      lat v w = 2^F.lo * (F.ask v x + lat v H) := by
  let s := Chip.chart _ _ F.split (Fin 2)
  let y := s (axis F.n x)
  obtain ⟨H, h, m⟩ := (digit_joint F.split y w).mp
    (hw.trans (s.symm_apply_apply _).symm)
  have hs : y.2 = axis F.hi (F.score x) := by
    ext i; fin_cases i <;> rfl
  refine ⟨H, h.trans hs, ?_⟩
  have a : F.ask v x = (y.1 1).frac + v * (y.1 0).frac := by
    rw [ask_eq, fractional, fractional,
      Bits.cut_zero_eq_low F.lo_le, Bits.cut_zero_eq_low F.lo_le]
    rfl
  have l : lat v (reprInt y.1) = 2^F.lo * F.ask v x := by
    simp [lat, arg, inc, reprInt, a, Bits.frac]
    field_simp; ring
  rw [m, lat_add, lat_nsmul, l]
  push_cast
  rw [mul_add]

private lemma lift_motion {n} (γ : SL(2, ℤ)) (x : Line n)
    (w : IntRow) (hw : digit n w = axis n x) :
    digit n (shift γ w) = axis n (motion n γ x) := by
  rw [axis_motion, ← hw]
  ext
  simp [shift, digit, Matrix.mulVec, dotProduct]

private lemma move_nsmul (γ : SL(2, ℤ)) (p : Row) (n : ℕ) :
    move γ (n • p) = n • move γ p := by
  simp only [move, Matrix.mulVec_smul]

private def half : Row := fun _ => 1/2

private lemma repr_lat (γ : SL(2, ℤ)) (v : ℍ) (g : F.PackingIndex) :
    arg v (move γ (inc (reprInt g))) =
      2^F.focus * F.location γ v g - arg v (move γ half) := by
  have e : inc (reprInt g) + half = (2^F.focus : ℕ) • F.spot g := by
    ext
    rw [Pi.add_apply, Pi.smul_apply]
    simp [inc, reprInt, half, spot]
    field_simp
  rw [eq_sub_iff_add_eq, ← arg_add, ← move_add, e, move_nsmul, arg_nsmul]
  push_cast
  rfl

private lemma lift_from_reticle (γ : SL(2, ℤ)) (v : ℍ) (y : F.Book)
    (j : F.PackingIndex → IntRow) (r : IntRow)
    (hr : digit F.coarse r = reticle F.coarse γ j y) :
    ∃ w, digit F.n w = axis F.n (F.view γ y) ∧
      lat v w =
        2^F.focus * (F.location γ v y.1 + lat v (shift γ r) - lat v (j y.1)) -
          arg v (move γ half) := by
  let b := r - shift γ⁻¹ (j y.1)
  have hb : digit F.coarse b = y.2 := by
    unfold b
    rw [digit_sub, hr, reticle, add_sub_cancel_right]
  let m := reprInt y.1 + (2^F.focus : ℕ) • b
  have hm : digit F.n m = axis F.n (F.bind.symm y) := by
    exact ((digit_joint F.split_focus y m).mpr ⟨b,hb,rfl⟩).trans
      ((axis F.n).apply_symm_apply _).symm
  refine ⟨shift γ m, lift_motion γ _ m hm, ?_⟩
  rw [lat, ← move_inc]
  unfold m b
  rw [inc_add, inc_nsmul, move_add, move_nsmul, arg_add, arg_nsmul, repr_lat,
    sub_eq_add_neg r, inc_add, inc_neg, move_add, move_neg, move_inc _ r, arg_add,
    arg_neg, ← move_inc γ⁻¹, ← move_mul, mul_inv_cancel, move_one]
  unfold lat
  push_cast
  ring

/-! ### DiskExit coding -/

private def landing (γ : SL(2, ℤ)) (v : ℍ) :=
  latticeCorrection v (F.location γ v) F.alpha Prod.fst (F.inspect γ v)

private def centered (γ : SL(2, ℤ)) (v : ℍ) (s : Screen F.coarse) : ℂ :=
  (2^F.focus * lat v (shift γ (reprInt s)) - arg v (move γ half)) / 2^F.lo

/-- A knot statistic determines the continued query up to lattice; the
lattice ambiguity, in turn, gives the step reading after moving the label.
No smallness of the actual moved coordinates is required. -/
private lemma landing_class (γ : SL(2, ℤ)) (v : ℍ)
    (j : F.PackingIndex → IntRow) (y : F.Book) :
    ∃ H, digit F.hi H = axis F.hi (F.index γ y) ∧
      F.landing γ v j y = F.centered γ v (reticle F.coarse γ j y) - lat v H := by
  obtain ⟨w, hw, a⟩ := F.lift_from_reticle γ v y j _ (digit_repr _)
  obtain ⟨H,h,b⟩ := F.lift_score v _ w hw
  refine ⟨H,h,?_⟩
  have e : 2^F.lo * F.alpha = (2:ℂ)^F.focus := by
    rw [alpha, ← F.focus_add, pow_add]
    field_simp
  simp only [landing, latticeCorrection, inspect, Function.comp_apply, centered]
  rw [eq_sub_iff_add_eq, eq_div_iff (pow_ne_zero F.lo (by norm_num : (2:ℂ) ≠ 0))]
  linear_combination a - b + (lat v (j y.1) - F.location γ v y.1) * e

lemma index_entropy (γ : SL(2, ℤ)) :
    shannon (F.index γ) = width (Line F.hi) :=
  (shannon_equiv (F.view γ) F.score).trans F.score_entropy

theorem code (γ : SL(2, ℤ)) {v : ℍ} (hv : 1/2 ≤ v.im) :
    LatticeCode v (F.location γ v) F.alpha Prod.fst
      (reticle F.coarse γ) (F.index γ) (F.inspect γ v) (Real.log F.k) where
  packed j := by
    change FiberSeparated _ (F.landing γ v j) _
    intro x y h
    obtain ⟨H,-,a⟩ := F.landing_class γ v j x
    obtain ⟨K,-,b⟩ := F.landing_class γ v j y
    rw [a,b,h,dist_sub_left]
    exact fun hn => lat_sep hv (by rintro rfl; exact hn rfl)
  refines j := by
    intro x y h
    obtain ⟨H,m,a⟩ := F.landing_class γ v j x
    obtain ⟨K,n,b⟩ := F.landing_class γ v j y
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    apply (axis F.hi).injective
    rw [← m, ← n]
    by_cases e : H = K
    · rw [e]
    · change F.landing γ v j x = F.landing γ v j y at h₂
      rw [a,b,h₁,sub_right_inj] at h₂
      have s := lat_sep hv e
      rw [h₂, dist_self] at s
      norm_num at s
  entropy j := by
    rw [F.index_entropy, Line.width_eq]
    refine (shannon_le_target _).trans ?_
    rw [Chip.width_eq, Nat.card_fin, coarse]
    push_cast
    linarith [F.zoom_cost]
end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed.ThetaScale
end
end

end

/-!
# Theta transport in a modular chart

An approximate minimizer for the theta distance yields a near-optimal
state at the target. The logarithmic precision on successful exit arcs
is proportional to Y + n, where Y bounds the height and n counts digits.
A second moment estimate controls the cost of the exceptional arcs.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed.ThetaScale

open Circuit CAT EllipticTwist DiskExit PhaseTest Real StateSpace Metric MeasureTheory
open scoped MatrixGroups UpperHalfPlane

variable {C₀ : ℝ} (F : ThetaScale C₀)

def swing (γ : SL(2, ℤ)) : F.A (Line F.n) → F.A (Line F.n) :=
  run (motion F.n γ)

def Near (v : ℍ) (a : CompactRegion) : Prop :=
  ‖(v : ℂ) - (a.1 : ℂ)‖ ≤ Real.exp (-F.H)

lemma radius_small {L : ℝ} (h : 8 * F.k ≤ L) :
    Real.exp (-L) ≤ 1/8 := by
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [F.k₁, add_one_le_exp L])

lemma radius_exit {L : ℝ} (h : 8 * F.k ≤ L) :
    ‖F.alpha‖ * 2 * Real.exp (-L) ≤ Real.exp (-4 * F.k) := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), ← exp_add]
  linarith [F.alpha_one, F.k₁, add_one_le_exp (-4 * F.k + L)]

namespace Near

variable {F : ThetaScale C₀} {v : ℍ} {a : CompactRegion} (h : F.Near v a)
include h

lemma norm : ‖(v : ℂ)‖ ≤ 5 :=
  (norm_le_norm_sub_add _ _).trans
    ((add_le_add (le_trans h (F.radius_small F.kH)) a.2.1).trans (by norm_num))

lemma high : v.im ≤ 5 := (Complex.im_le_norm _).trans h.norm

lemma tile (hy : 5 ≤ F.Y) : InTile F.Y v := by
  refine ⟨?_, h.high.trans hy, (Complex.abs_re_le_norm _).trans h.norm⟩
  have d : |(v:ℂ).im - (a.1:ℂ).im| ≤ 1/8 :=
    (Complex.abs_im_le_norm ((v:ℂ) - (a.1:ℂ))).trans
      (le_trans h (F.radius_small F.kH))
  change |v.im - a.1.im| ≤ _ at d
  linarith [a.2.2, (abs_le.mp d).1]

lemma inspect (γ y) :
    ‖F.inspect γ a.1 y - F.inspect γ v y‖ ≤ Real.exp (-4 * F.k) := by
  rw [← dist_eq_norm, dist_comm]
  refine (F.ask_dist ..).trans ?_
  rw [dist_eq_norm]
  exact le_trans h (exp_le_exp.mpr (by linarith [F.k₀, F.kH]))

end Near

/-- Convenient piece of the proxy behaviour, including
low-distance witnesses in modular charts. -/
structure ThetaApproximation where
  D : ℍ → F.A (Line F.n) → ℝ
  upper (τ) (x y) : D τ x ≤ D τ y + dist y x
  lower (τ) (x y) : dist x y ≤ D τ x + D τ y
  disk (t : ℂ → ℍ) (hol : AnalyticOnNhd ℂ (fun z => (t z : ℂ)) (closedBall 0 1))
      (u : C(Circle, F.A (Line F.n))) :
    Continuous (fun z : Circle => D (t z) (u z)) ∧
    D (t 0) (wCenter u) ≤ ∫ z : Circle, D (t z) (u z) ∂circleMeasure
  look (τ : ℍ) (γ : SL(2, ℤ)) (h : InTile F.Y (γ • τ)) :
    ∃ x, D τ x ≤ F.m ∧ dist (F.swing γ x) F.step ≤ 100 * F.R ∧
      ∀ a : CompactRegion, F.Near (γ • τ) a → F.NearOptimal a.1 (F.swing γ x)

/-! ### Cost estimates -/

lemma m_le_k : F.m ≤ F.k := F.m_le.trans F.R_le_k

lemma k_le_total : F.k ≤ F.Y + F.n :=
  F.kY.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

lemma Room.poly {F : ThetaScale C₀} (h : F.Room 1) :
    F.Y + F.n ≤ F.k ^ 2 := by
  rw [sq]
  simpa only [one_mul] using le_trans h (mul_le_mul_of_nonneg_left F.m_le_k F.k₀.le)

private lemma tariff_bound {v : ℍ} (hv : v.im ≤ F.Y) :
    EllipticTwist.tariff v F.coarse F.level + F.k ≤ 8 * (F.Y + F.n) := by
  unfold EllipticTwist.tariff level
  push_cast
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
  have s : (F.n : ℝ) = F.focus + F.coarse := by exact_mod_cast F.split_focus
  have h : Real.log 2 ≤ 1 :=
    (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  linarith [F.kY, F.k₁, mul_le_of_le_one_right (by positivity : 0 ≤ (F.focus : ℝ) + 1) h]

/-- Choose log precision for proxy fee constant `J` and
exit moment constant `E`. -/
private lemma precision {J E p : ℝ} (hj : 0 ≤ J) (he : 0 ≤ E)
    (hJ : 8 * J ≤ p) (hE : 8 * E ≤ p) (hp : 8 ≤ p) (hr : F.Room (p^2))
    {v : ℍ} (hv : v.im ≤ F.Y) :
    ∃ L : ℝ,
      8 * F.k ≤ L ∧
      J * (EllipticTwist.tariff v F.coarse F.level + F.k) ≤ L ∧
      J * (L / F.k + 1) ≤ F.m ∧
      ‖F.alpha‖^2 * (E * v.im * (v.im + L)) ≤ v.im * F.m := by
  let L := p * (F.Y + F.n)
  have l : 8 * F.k ≤ L := mul_le_mul hp F.k_le_total F.k₀.le (by linarith)
  have l₀ : 0 ≤ L := by linarith [F.k₀]
  have pl : p * L ≤ F.k * F.m := by simpa only [L, ← mul_assoc, ← sq, Room] using hr
  have tp := F.k₀.le.trans F.k_le_total
  refine ⟨L, l, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (F.tariff_bound hv) hj).trans
      (by linarith [mul_le_mul_of_nonneg_right hJ tp, mul_nonneg hj tp])
  · rw [div_add_one F.k₀.ne', ← mul_div_assoc, div_le_iff₀ F.k₀, mul_comm F.m]
    refine le_trans ?_ pl
    linarith only [mul_le_mul_of_nonneg_left (show F.k ≤ L by linarith [F.k₀]) hj,
      mul_le_mul_of_nonneg_right (show 2 * J ≤ p by linarith) l₀]
  · have vl : v.im ≤ L := (hv.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))).trans
      (le_mul_of_one_le_left tp (by linarith))
    apply le_of_mul_le_mul_right _ F.k₀
    have := F.alpha_sq
    calc
      _ = v.im * (‖F.alpha‖^2 * F.k * E * (v.im + L)) := by ring
      _ ≤ v.im * (4 * E * (L + L)) := by gcongr
      _ ≤ v.im * (F.k * F.m) := mul_le_mul_of_nonneg_left
        (by linarith [(mul_le_mul_of_nonneg_right hE l₀).trans pl]) v.im_pos.le
      _ = _ := by ring

private lemma pass_bound {p K B w : ℝ} (hk : 1 ≤ K)
    (hK : 4 * K ≤ p) (hr : F.Room (p^2))
    (hw : w ≤ 1) (hm : ‖F.alpha‖^2 * B ≤ 5 * F.m) :
    K * √(1 + ‖F.alpha‖^2 * B + w) ≤ F.m := by
  have k₀ : 0 ≤ K := by linarith
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (show _ ≤ 16 * F.m by linarith [F.m₁])) k₀).trans ?_
  apply le_of_sq_le_sq _ F.m₀.le
  rw [mul_pow, Real.sq_sqrt (by linarith [F.m₀])]
  have h := (pow_le_pow_left₀ (by positivity) hK 2).trans hr.m
  linarith only [mul_le_mul_of_nonneg_right h F.m₀.le]

private lemma rough_cost {w : ℝ} (hw : w ≤ 1) :
    F.R + 32 * √(1 + Real.log (F.k ^ 3) + w) ≤ 100 * F.R := by
  have b : √(1 + Real.log (F.k ^ 3) + w) ≤ 3 * F.R := by
    rw [Real.sqrt_le_iff, Real.log_pow, ← F.R_sq]
    push_cast
    constructor <;> nlinarith [F.R₁]
  linarith [F.R₀]

private lemma port_rough (hr : F.Room 8) (γ : SL(2, ℤ))
    {v : ℍ} (hv : InTile F.Y v)
    {r B ε : ℝ} (P : SimultaneousExit F.PackingIndex v r (F.location γ v) B ε)
    (small : ‖F.alpha‖ * 2 * r ≤ exp (-4 * F.k))
    (hm : ‖F.alpha‖^2 * B ≤ v.im * F.m) (hw : width F.Book * ε ≤ 1) :
    dist (portrait F.A F.coarse γ P) (F.A.read (F.index γ) 1) ≤ 100 * F.R := by
  have hk : 8 ≤ F.k := hr.m.trans F.m_le_k
  have vi : v.im ≤ F.k ^ 2 := hv.2.1.trans <|
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
      (hr.mono (by norm_num : (1 : ℝ) ≤ 8)).poly
  have k₃ := one_le_pow₀ (n := 3) F.k₁
  refine ((F.code γ hv.1).rough F.A P k₃ ?_ ?_ ?_).trans (F.rough_cost hw)
  · exact small.trans ((exp_le_one_iff.mpr (by linarith)).trans k₃)
  · intro y
    refine (F.ask_norm (v:ℂ) _).trans ?_
    have hn : ‖(v:ℂ)‖ ≤ 5 + v.im :=
      (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hv.2.2
        (abs_of_pos v.im_pos).le)
    nlinarith [mul_le_mul_of_nonneg_left hk (sq_nonneg F.k)]
  · refine hm.trans ((mul_le_mul vi F.m_le_k F.m₀.le (sq_nonneg _)).trans ?_)
    rw [← pow_succ]
    exact le_self_pow₀ k₃ (by decide)

private lemma view_dist (γ : SL(2, ℤ)) (x : F.A F.Book) :
    dist (run (F.view γ) x) F.step = dist x (F.A.read (F.index γ) 1) := by
  have i : F.index γ ∘ (F.view γ).symm = F.score := by funext; simp [index]
  have e : run (F.view γ) (F.A.read (F.index γ) 1) = F.step := by
    rw [F.step_eq, F.A.run_read _ _ zero_le_one, i]
  rw [← e, dist_run]

private lemma choose_eps (a b : ℝ) : ∃ ε > 0, a * ε ≤ 1 ∧ b * ε ≤ 1 := by
  obtain ⟨ε, h, hh⟩ := exists_pos_mul_lt zero_lt_one (max a b)
  exact ⟨ε, h, (mul_le_mul_of_nonneg_right (le_max_left ..) h.le).trans hh.le,
    (mul_le_mul_of_nonneg_right (le_max_right ..) h.le).trans hh.le⟩

/-! ### Construction -/

theorem lens_available [ControlLaw]
    (he : Elliptic) (hp : HasComparison) (hk : CenterEstimate)
    (c : ℝ) (hc : 1 ≤ c) :
    ∃ C : ℝ, ∀ G : ThetaScale c, G.Room C → Nonempty G.ThetaApproximation := by
  obtain ⟨E, he, exit⟩ := he
  obtain ⟨J, hj, proxies⟩ := hp c hc
  obtain ⟨K, hk, pass⟩ := hk c hc
  refine ⟨(8 * (1 + E + J + K)) ^ 2, fun G hr => ?_⟩
  obtain ⟨z⟩ := proxies _ _ G.T G.coarse G.level G.PackingIndex G.spot
    G.level_pos G.spot_off G.spot_level
  refine ⟨⟨fun τ x => z.D τ (run G.bind x), ?_, ?_, ?_, fun τ γ hv => ?_⟩⟩
  · exact fun τ x y => by simpa only [dist_run] using z.upper τ (run G.bind x) (run G.bind y)
  · exact fun τ x y => by simpa only [dist_run] using z.lower τ (run G.bind x) (run G.bind y)
  · intro t hol u
    let u' : C(Circle, G.A G.Book) := ⟨_, (continuous_run G.bind).comp u.continuous⟩
    rw [(PreservesInterpolation.wMap_run G.bind).map u u' (fun _ => rfl)]
    exact z.disk t hol.continuousOn (hol.differentiableOn.mono ball_subset_closedBall) u'
  have j : 0 ≤ J := zero_le_one.trans hj
  obtain ⟨L,hl,hL,hp',hm⟩ := G.precision j he.le (by linarith) (by linarith) (by linarith) hr hv.2.1
  obtain ⟨ε,hε,hw,hw'⟩ := choose_eps (width G.Book) (√(width G.PackingIndex))
  have disks := exit (γ • τ) hv.1 _ (exp_pos (-L))
  rw [log_exp, abs_neg, abs_of_nonneg ((mul_nonneg (by norm_num) G.k₀.le).trans hl)] at disks
  obtain ⟨P⟩ := disks.cast hv.1 (exp_pos _) (G.radius_small hl) (G.location γ (γ • τ)) hε
  let y := portrait G.A G.coarse γ P
  refine ⟨run G.bind.symm y, ?_, ?_⟩
  · rw [show run G.bind (run G.bind.symm y) = y from run_inv G.bind.symm y]
    exact (z.exacting τ γ hv.1 hL P).trans
      ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hw') j).trans hp')
  rw [show G.swing γ (run G.bind.symm y) = run (G.view γ) y from
    (run_seq G.bind.symm (motion G.n γ) y).symm, G.view_dist]
  have rs := G.radius_exit hl
  refine ⟨G.port_rough (hr.mono (by nlinarith)) γ hv P rs hm hw, fun a ha => ?_⟩
  obtain ⟨lo, d, fee⟩ := pass G.T (G.code γ hv.1) P rs (G.inspect γ a.1)
    (fun _ => (G.ask_norm' a.2.1 _).trans (by norm_num)) (ha.inspect γ)
  have b := G.pass_bound hk (by linarith) hr hw
    (hm.trans (mul_le_mul_of_nonneg_right ha.high G.m₀.le))
  exact ⟨lo.run _, (G.T.pay_run ..).trans_le (fee.trans b),
    (G.view_dist _ _).trans_le (d.trans (add_le_add le_rfl b))⟩

/-! ### Return disks -/

lemma dist_swing (γ : SL(2, ℤ)) (x y) :
    dist (F.swing γ x) (F.swing γ y) = dist x y := dist_run ..

lemma swing_one (x) : F.swing 1 x = x := by
  rw [swing, map_one]
  exact run_id x

lemma swing_mul (γ δ) (x) : F.swing (γ * δ) x = F.swing γ (F.swing δ x) := by
  rw [swing, map_mul]
  exact run_seq (motion F.n δ) (motion F.n γ) x

lemma step_cold (hr : F.Room 1) :
    dist F.step (F.A.anchor _ 0) ≤ 2 * F.k := by
  have n : (F.n : ℝ) ≤ F.k ^ 2 :=
    (le_add_of_nonneg_left F.Y₀.le).trans hr.poly
  apply le_of_sq_le_sq _ (by linarith [F.k₀])
  rw [F.step_eq, ← F.A.read_zero F.score, F.A.dist_read_sq _ zero_le_one le_rfl,
    sub_zero, one_pow, one_mul]
  refine (shannon_le_width F.score).trans ?_
  rw [Line.width_eq]
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg F.n)]

lemma NearOptimal.step_rough {F : ThetaScale C₀} {v x} (hx : F.NearOptimal v x) :
    dist x F.step ≤ 2 * F.R :=
  hx.dist_le.trans (by linarith [F.m_le])

lemma nearOptimal_swing (hr : F.Room 1) {v x} (hx : F.NearOptimal v x) (γ) :
    dist (F.swing γ x) x ≤ 8 * F.k := by
  let y := F.A.anchor (Line F.n) 0
  have e : F.swing γ y = y := F.A.run_anchor _ _
  have b : dist x y ≤ 4 * F.k :=
    (dist_triangle ..).trans ((add_le_add hx.step_rough (F.step_cold hr)).trans
      (by linarith [F.R_le_k]))
  refine (dist_triangle_right _ _ y).trans ?_
  have s := F.dist_swing γ x y
  rw [e] at s
  rw [s]
  linarith

namespace ThetaApproximation

variable {F : ThetaScale C₀} (l : F.ThetaApproximation)

include l

lemma exists_nearOptimal (hy : 5 ≤ F.Y) (a : CompactRegion) : ∃ x, F.NearOptimal a.1 x := by
  have h : F.Near ((1 : SL(2, ℤ)) • a.1) a := by
    rw [one_smul, Near, sub_self, norm_zero]; exact (exp_pos _).le
  obtain ⟨x,-,-,e⟩ := l.look _ _ (h.tile hy)
  exact ⟨_, e a h⟩

/-- Rough tile control for bad arcs. -/
lemma poor (τ : ℍ) (δ g : SL(2, ℤ))
    (cost : 2 * √(motionCost δ) ≤ F.R)
    (ht : InTile F.Y (δ • g⁻¹ • τ))
    {v x} (hx : F.NearOptimal v x) :
    l.D τ (F.swing g x) ≤ 104 * F.R := by
  rw [← mul_smul] at ht
  obtain ⟨y,hy,d,-⟩ := l.look _ _ ht
  have s : dist (F.swing δ F.step) F.step ≤ F.R :=
    (F.step_motion δ).trans cost
  have u : dist (F.swing δ x) F.step ≤ 3 * F.R := by
    refine (dist_triangle _ (F.swing δ F.step) _).trans ?_
    rw [F.dist_swing]; linarith [hx.step_rough]
  refine (l.upper τ _ y).trans ?_
  rw [← F.dist_swing (δ * g⁻¹), ← F.swing_mul, inv_mul_cancel_right]
  refine (add_le_add hy ((dist_triangle_right ..).trans (add_le_add d u))).trans ?_
  linarith [F.m_le]

variable [ControlLaw] [DigitPhase.Facts]

/-- On good arcs, use NearOptimal uniqueness. -/
lemma good (hy : 5 ≤ F.Y) (τ : ℍ) (g : SL(2, ℤ))
    {a : CompactRegion} (h : F.Near (g⁻¹ • τ) a) {x} (hx : F.NearOptimal a.1 x) :
    l.D τ (F.swing g x) ≤ 201 * F.loss := by
  obtain ⟨y,e,-,k⟩ := l.look _ _ (h.tile hy)
  refine (l.upper τ _ y).trans ?_
  rw [← F.dist_swing g⁻¹, ← F.swing_mul, inv_mul_cancel, F.swing_one]
  linarith [F.m_loss, (k a h).close hx a.2.1]

open Return

theorem transport (hr : F.Room 1) (hy : 5 ≤ F.Y)
    {S : Set SL(2, ℤ)} (cost : ∀ δ ∈ S, 2 * √(motionCost δ) ≤ F.R)
    {ε a b p} (r : TileReturn S F.H F.Y ε a b p)
    {x y} (hx : F.NearOptimal a.1 x) (hy' : F.NearOptimal b.1 y) :
    dist (p.run (fun g => F.swing g) x) y ≤ 500 * (F.loss + ε * F.R) := by
  let u := p.boundary (fun g => F.swing g) x
  have c : 0 ≤ 216 * F.R := by linarith [F.R₀]
  refine (l.lower (r.τ 0) (wCenter u) y).trans ((add_le_add ((l.disk r.τ r.hol u).2.trans
    (((CircleIntegralBound.const (201 * F.loss)).add (CircleIntegralBound.mul
      ⟨r.q.continuous, r.mean⟩ c)).smaller (l.disk r.τ r.hol u).1 fun z => ?_).le)
    (F.swing_one y ▸ l.good hy (r.τ 0) 1 (by simpa only [inv_one, one_smul, Near] using r.center)
      hy')).trans ?_)
  · rw [show u z = chord x (F.swing (p.g z) x) (p.a z) from rfl]
    rcases lt_or_ge (r.q z) (1/2) with h|h
    · obtain ⟨a1, near⟩ := r.good z h
      rw [a1, chord_one]
      exact (l.good hy _ _ near hx).trans (le_add_of_nonneg_right (mul_nonneg c (r.nonneg z)))
    obtain ⟨δ, hδ, tile⟩ := r.tile z
    have dist : dist (F.swing (p.g z) x) (chord x (F.swing (p.g z) x) (p.a z)) ≤ 8 * r.q z := by
      by_cases one : p.a z = 1
      · simp [one, chord_one, r.nonneg z]
      rw [dist_comm, dist_chord_right, dist_comm]
      exact (mul_le_of_le_one_left dist_nonneg (sub_le_self _ (p.a z).2.1)).trans
        ((F.nearOptimal_swing hr hx (p.g z)).trans (by linarith [F.kY.trans (r.smooth z one)]))
    exact (l.upper _ _ (F.swing (p.g z) x)).trans <| (add_le_add (l.poor _ δ (p.g z) (cost δ hδ)
      tile hx) dist).trans (by linarith only [F.loss₀, mul_le_mul_of_nonneg_left h F.R₀.le,
        mul_le_mul_of_nonneg_right F.R₁ (r.nonneg z)])
  linarith only [F.loss₀, mul_nonneg F.R₀.le (eps_nonneg r)]

end ThetaApproximation

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed.ThetaScale

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed

theorem SingleReturn.of_estimates [StateSpace.Facts] [DigitPhase.Facts]
    (he : DiskExit.Elliptic) (hp : EllipticTwist.HasComparison) (hk : PhaseTest.CenterEstimate) : SingleReturn := by
  intro c hc S hs
  obtain ⟨B,hB⟩ := ThetaScale.lens_available he hp hk c hc
  obtain ⟨J,hJ⟩ := (hs.image (fun δ => 2 * √(motionCost δ))).bddAbove
  let C := max 500 (max B J)
  have t : 500 ≤ C := le_max_left ..
  refine ⟨C, by linarith, ?_⟩
  intro F hr
  have cb : B ≤ C := le_max_of_le_right (le_max_left ..)
  have cj : J ≤ C := le_max_of_le_right (le_max_right ..)
  have r := hr.mono (by linarith : 1 ≤ C)
  have y : 5 ≤ F.Y := (by linarith : 5 ≤ C).trans
    (hr.m.trans (F.m_le_k.trans F.kY))
  have cost (δ) (hδ : δ ∈ S) : 2 * √(motionCost δ) ≤ F.R :=
    (hJ ⟨δ,hδ,rfl⟩).trans (cj.trans (hr.m.trans F.m_le))
  obtain ⟨l⟩ := hB F (hr.mono cb)
  choose x hx using l.exists_nearOptimal y
  refine ⟨x, hx, ?_⟩
  intro ε a b p tile
  exact (l.transport r y cost tile (hx a) (hx b)).trans
    (mul_le_mul_of_nonneg_right t
      (add_nonneg F.loss₀.le (mul_nonneg (eps_nonneg tile) F.R₀.le)))
