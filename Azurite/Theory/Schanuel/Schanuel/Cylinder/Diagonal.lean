/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Cylinder/Diagonal.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Cast
public import Azurite.Theory.Schanuel.Schanuel.WeightCut.Basic
public import Azurite.Theory.Schanuel.Schanuel.Register.PushPull
public import Azurite.Theory.Schanuel.Schanuel.Register.Windows
public import Azurite.Theory.Schanuel.Schanuel.Register.ProductSteps
public import Azurite.Theory.Schanuel.Schanuel.Register.DiskProducts
public import Azurite.Theory.Schanuel.Schanuel.Register.BasisChange
public import Azurite.Theory.Schanuel.Schanuel.Growth.MatrixAction
public import Azurite.Theory.Schanuel.Schanuel.Growth.MetricSlope
public import Azurite.Theory.Schanuel.Schanuel.Cylinder.Polydisk
public import Azurite.Theory.Schanuel.Schanuel.Cylinder.Veronese

set_option linter.all false -- as in the upstream build

section

/-!
# Web cylindrical shifts

On a web orbit of a tight plate, in the interval below marker, we prove
shift symmetry of the finite window: needed for the Tube Principle.

More precisely, parameters bounded on full plates give shifts with
subpower entries. By quietness of the base plate, shifts differing
just by tiny noise in one parameter have arrows in both directions as
though there were no noise. When the noiseless shift difference is
an integer divided by the pitch, those arrows are weight-twistings of
integral shifts. Hence they descend to the window strongly enough to
identify objects via integral shifts (acting by permutations on labels).

Main result: `hedge_shift`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Cylinder

open Growth MovingFlags Register FullRegister WeightCut Filter
open scoped Alphabet Matrix

variable {ι : Type} {M : DigitScale ι} {d : ℕ}

/-! ## Web orbits -/

/-- Small (subpower) parameters. -/
def SmallParam (M : DigitScale ι) (v : Fin d → UltraGerm M.U ℂ) : Prop :=
  ∀ j, M.K.log.Sub (v j)

/-- Web shift of a tray. -/
def act [StateSpace.Facts] (x : FullRegister M (Tips d)) (v : Fin d → UltraGerm M.U ℂ) :
    FullRegister M (Tips d) :=
  push (web v) x

variable {v u : Fin d → UltraGerm M.U ℂ}

lemma SmallParam.neg (hv : SmallParam M v) : SmallParam M (-v) :=
  fun j => (hv j).neg

lemma SmallParam.sub (hv : SmallParam M v) (hu : SmallParam M u) :
    SmallParam M (v-u) :=
  fun j => (hv j).sub (hu j)

lemma small_single (j : Fin d) {z : UltraGerm M.U ℂ} (hz : M.K.log.Sub z) :
    SmallParam M (Pi.single j z) := by
  intro k
  by_cases h : k = j
  · simpa [h] using hz
  · rw [Pi.single_eq_of_ne h]
    exact M.K.log.good_zero

lemma SmallParam.mat (hv : SmallParam M v) : M.Small (web v) := by
  intro s t
  rw [web_apply]
  split
  · exact Subring.prod_mem M.K.log.subRing (f := v) (t := t \ s) (fun j _ => hv j)
  · exact M.K.log.good_zero

lemma SmallParam.gl (hv : SmallParam M v) : M.SmallGL (web v) (web (-v)) :=
  ⟨⟨by rw [← web_add, add_neg_cancel, web_zero],
    by rw [← web_add, neg_add_cancel, web_zero]⟩, hv.mat, hv.neg.mat⟩

/-- Parameter assembled from a sequence. -/
def param (M : DigitScale ι) (v : ι → Fin d → ℂ) (j : Fin d) : UltraGerm M.U ℂ :=
  seqGerm M.U (fun i => v i j)

lemma small_param (M : DigitScale ι) {v : ι → Fin d → ℂ} {L : ℝ}
    (hv : ∀ᶠ i in M.U, ∀ j, ‖v i j‖ ≤ L) : SmallParam M (param M v) :=
  fun j => M.K.log.sub_of_bounded L (hv.mono fun _ h => h j)

lemma flicker_web {R : Type*} [CommSemiring R] (l : Ultrafilter ι) (v : ι → Fin d → R) :
    matrixGerm l (fun i => web (v i)) = web (fun j => seqGerm l (fun i => v i j)) := by
  let w (j : Fin d) (i : ι) := v i j
  rw [show (fun j => seqGerm l (fun i => v i j)) = (Germ.coeRingHom l.toFilter) ∘ w from rfl,
    web_map]
  ext s t
  rw [Matrix.map_apply, matrixGerm_apply]
  change (Germ.coeRingHom _ : (ι → R) →+* _) _ = _
  congr 1
  funext i
  exact congrArg (fun A => A s t) (web_map (Pi.evalRingHom (fun _ : ι => R) i) w)

lemma web_param (M : DigitScale ι) (v : ι → Fin d → ℂ) :
    web (param M v) = matrixGerm M.U (fun i => web (v i)) :=
  (flicker_web ..).symm

lemma continuous_web (d : ℕ) : Continuous (web (R := ℂ) (d := d)) := by
  refine continuous_matrix fun s t => ?_
  simp only [web_apply]
  split
  · exact continuous_finsetProd _ fun j _ => continuous_apply j
  · exact continuous_const

/-- Cube weights. -/
abbrev wt (s : Tips d) : ℕ := (rank s).val

lemma wt_le {d R : ℕ} (hR : d ≤ R) (s : Tips d) : wt s ≤ R := by
  unfold wt; omega

lemma turn_web (v : Fin d → UltraGerm M.U ℂ) :
    (dial M.K).turn wt wt (web v) = web (fun j => v j / (dial M.K).base.val) := by
  ext s t
  rw [WeightScale.turn_apply, Units.val_inv_eq_inv_val, inv_pow, mul_assoc,
    inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ (Units.ne_zero _)), mul_comm (_ ^ wt s)]
  convert web_scale (fun j => v j / (dial M.K).base.val) (dial M.K).base.val s t using 1
  simp

/-- Dyadic frequency. -/
abbrev pitch (M : DigitScale ι) (i : ι) : ℝ := 2 ^ tick (M.k i)

lemma pitch_grows (M : DigitScale ι) : Tendsto (pitch M) M.U atTop :=
  power_tendsto.comp M.K.grows

lemma small_update (M : DigitScale ι) (j : Fin d)
    {v : ι → Fin d → ℂ} {L : ℝ} (hv : ∀ i j, ‖v i j‖ ≤ L)
    {w : ι → ℂ} (hw : ∀ i, ‖w i‖ ≤ L) :
    SmallParam M (param M fun i => Function.update (v i) j (w i)) := by
  refine small_param M (L := L) (.of_forall fun i k => ?_)
  by_cases h : k = j
  · simpa [h] using hw i
  · simpa [h] using hv i k

lemma update_diff (M : DigitScale ι) (j : Fin d) (v : ι → Fin d → ℂ)
    (w w' : ι → ℂ) :
    param M (fun i => Function.update (v i) j (w i)) -
      param M (fun i => Function.update (v i) j (w' i)) =
        Pi.single j (seqGerm M.U (w-w')) := by
  funext k
  by_cases h : k = j <;> simp [h, param]

private abbrev wind (M : DigitScale ι) (n : ι → ℤ) : UltraGerm M.U ℂ :=
  seqGerm M.U (fun i => n i / pitch M i)

private def gust (j : Fin d) (n : ℤ) : GL (Tips d) ℤ :=
  webGL (.ofAdd (Pi.single j n))

private lemma gust_inv (j : Fin d) (n : ℤ) :
    (gust j n)⁻¹ = gust j (-n) := by
  rw [gust, gust, ← map_inv, ← ofAdd_neg, Pi.single_neg]

private lemma turn_gust (M : DigitScale ι) (j : Fin d) (n : ι → ℤ) :
    (dial M.K).turn wt wt
      ((matrixGerm M.U (fun i => (gust j (n i)).val)).map (glow M.U)) =
        web (Pi.single j (wind M n)) := by
  simp only [gust, webGL_val]
  rw [flicker_web, ← web_map, turn_web]
  congr 1
  funext k
  rw [Function.comp_apply, dial_val]
  by_cases h : k = j
  · simp only [h, Pi.single_eq_same]
    apply Germ.coe_eq.mpr
    refine .of_forall fun i => ?_
    simp [pitch]
  · simp only [Pi.single_eq_of_ne h]
    change glow M.U 0 / _ = _
    rw [map_zero, zero_div]

private lemma noise (M : DigitScale ι) {w w' : ι → ℂ} {n : ι → ℤ}
    (hs : ∀ i, ‖w i - w' i - n i / pitch M i‖ ≤ Real.exp (-pitch M i)) :
    M.K.Tiny (seqGerm M.U (w-w') - wind M n) := by
  apply (M.K.tiny_seqGerm (fun i => w i - w' i - n i / pitch M i)).mpr
  intro c _
  filter_upwards [M.K.grows.eventually (power_lower c)] with i hi
  rw [neg_mul]
  exact (hs i).trans (Real.exp_le_exp.mpr (neg_le_neg hi))

lemma single_tiny {z : UltraGerm M.U ℂ} (hz : M.K.Tiny z) (j : Fin d) :
    M.K.All .tiny (web (Pi.single j z) - 1) := by
  intro s t
  rw [Matrix.sub_apply, Matrix.one_apply]
  by_cases h : s = t
  · rw [ite_eq_left h, h, web_self, sub_self]
    exact M.K.good_zero
  · rw [ite_eq_right h, sub_zero, web_single_ne _ _ _ _ h]
    split
    · exact hz
    · exact M.K.good_zero

open Growth.LimitState

variable [StateSpace.Facts] [DigitScale.Facts]
variable {x : FullRegister M (Tips d)}

lemma band_act (hx : Band 0 1 x) (v) : Band 0 1 (act x v) :=
  band_push _ hx

lemma act_add (x : FullRegister M (Tips d))
    (hv : SmallParam M v) (hu : SmallParam M u) :
    act x (v+u) = act (act x u) v := by
  unfold act
  rw [web_add, push_mul hv.mat hu.mat]

/-- For a tight plate this follows by suppression. -/
def Quiet (x : FullRegister M (Tips d)) : Prop :=
  ∀ g, M.K.All .tiny g → Arrow g x x

private lemma quiet_wind (hq : Quiet x)
    (hv : SmallParam M v) (hu : SmallParam M u) (j : Fin d) (n : ι → ℤ)
    {z : UltraGerm M.U ℂ} (hz : M.K.Tiny z)
    (e : v - u = Pi.single j (wind M n) + Pi.single j z) :
    M.Small (web (Pi.single j (wind M n))) ∧
      Arrow (web (Pi.single j (wind M n))) (act x u) (act x v) := by
  have hz' := small_single j ((hz.toLow.stepDn M.sep).toLow.toSub)
  have hw : SmallParam M (Pi.single j (wind M n)) := by
    rw [← sub_eq_of_eq_add e]
    exact (hv.sub hu).sub hz'
  have q : Arrow (web (-(Pi.single j z))) x x := by
    rw [← Pi.single_neg, ← sub_add_cancel (web _) 1]
    exact (hq _ (single_tiny hz.neg j)).add (Arrow.one x)
  refine ⟨hw.mat, (arrow_from_push hu.mat hw.mat (push_lower _ _)).mpr ?_⟩
  rw [← web_add, ← sub_eq_of_eq_add e,
    show v - u - Pi.single j z + u = v + -(Pi.single j z) by abel, web_add]
  exact (arrow_push ..).mul q hv.mat hz'.neg.mat

lemma act_le_marker (hx : x ≤ marker M _) (hv : SmallParam M v) :
    act x v ≤ marker M _ :=
  ((arrow_marker M hv.mat).weaken hx le_rfl).push_le (band_marker ..).lower

variable [Contract] {R : ℕ}

private lemma wind_map (hR : d ≤ R)
    (hx : Band 0 1 x) (hx' : x ≤ marker M _) (hq : Quiet x)
    (hv : SmallParam M v) (hu : SmallParam M u) (j : Fin d) (n : ι → ℤ)
    {z : UltraGerm M.U ℂ} (hz : M.K.Tiny z)
    (e : v - u = Pi.single j (wind M n) + Pi.single j z) :
    Map (fun i => ⇑((ComplexDigits.iDual _ (gust j (n i)))⁻¹))
      (wcut M R wt (act x v)) (wcut M R wt (act x u)) := by
  obtain ⟨hm, h⟩ := quiet_wind hq hv hu j n hz e
  rw [← turn_gust] at hm h
  have a := arrow_wcut (wt_le hR) (wt_le hR) (band_act hx _) (band_act hx _)
    (act_le_marker hx' hu) (act_le_marker hx' hv) hm h
  apply a.map.congr_eventually
  exact (q_glow M.U (outer M R) (fun i => (gust j (n i)).val)).mono fun _ hi => congrFun hi

/-- Field of cut objects on sequences of parameters. -/
abbrev hedge (R : ℕ) (x : FullRegister M (Tips d)) (v : ι → Fin d → ℂ) :=
  wcut M R wt (act x (param M v))

/-- Cylindrical shifts for the Tube principle. -/
lemma hedge_shift (hR : d ≤ R)
    (hx : Band 0 1 x) (hx' : x ≤ marker M _) (hq : Quiet x) (j : Fin d) :
    ∃ g : ∀ i, Equiv.Perm (ComplexDigits (outer M R i) (Tips d)),
    ∀ (v : ι → Fin d → ℂ) (L : ℝ), (∀ i j, ‖v i j‖ ≤ L) →
    ∀ (w w' : ι → ℂ) (n : ι → ℤ),
      (∀ i, ‖w i‖ ≤ L) → (∀ i, ‖w' i‖ ≤ L) →
      (∀ i, ‖w i - w' i - n i / pitch M i‖ ≤ Real.exp (-pitch M i)) →
      ∃ e : ∀ i, ComplexDigits (outer M R i) (Tips d) ≃+ ComplexDigits (outer M R i) (Tips d),
        (∀ i, (e i).toEquiv = (g i) ^ n i) ∧
        hedge R x (fun i => Function.update (v i) j (w i)) =
          relabel (fun i => (e i).toEquiv)
            (hedge R x (fun i => Function.update (v i) j (w' i))) := by
  refine ⟨fun i => ComplexDigits.iDual _ (gust j 1), ?_⟩
  intro v L hv w w' n hw hw' hs
  let e (i : ι) : ComplexDigits (outer M R i) (Tips d) ≃+ ComplexDigits (outer M R i) (Tips d) := {
    toEquiv := ComplexDigits.iDual _ (gust j (n i))
    map_add' := (ComplexDigits.iAct _ ((gust j (n i))⁻¹.val)ᵀ).map_add
  }
  refine ⟨e, fun i => ?_, ?_⟩
  · dsimp only [e]
    rw [← map_zpow]
    congr 1
    simpa only [Int.cast_id] using! webGL_axis_zpow (R := ℤ) j (n i)
  have step {w w' : ι → ℂ} {p : ι → ℤ}
      (a : ∀ i, ‖w i‖ ≤ L) (b : ∀ i, ‖w' i‖ ≤ L)
      (s : ∀ i, ‖w i - w' i - p i / pitch M i‖ ≤ Real.exp (-pitch M i)) :=
    wind_map hR hx hx' hq (small_update M j hv a) (small_update M j hv b) j p (noise M s)
      (by rw [update_diff, ← Pi.single_add, add_sub_cancel])
  apply le_antisymm
  · apply (le_relabel (.addEquiv _)).mpr
    refine (step (p := -n) hw' hw ?_).congr ?_
    · intro i
      rw [Pi.neg_apply, Int.cast_neg, neg_div, ← neg_sub (w i) (w' i),
        neg_sub_neg, ← neg_sub, norm_neg]
      exact hs i
    · intro i
      rw [Pi.neg_apply, ← gust_inv, map_inv, inv_inv]
      exact fun _ => rfl
  · exact (relabel_le (.addEquiv _)).mpr (step hw hw' hs)

end OAI.NumberTheory.Transcendence.Schanuel.Cylinder
end

end

/-!
# Diagonal interpolation via finite-volume cube

Applying the Tube principle, we get interpolation for web actions
along a string of positive edges in an interval resolved at the marker.
Taking quotient gives interpolation for the Veronese shift.

* On the web of the string, each axis interpolation comes from
  simultaneous edge shifts.
* The web orbit stays in the resolved interval (for bounded parameters).
* On a weighted cut, this gives tubular hypotheses.
* Now interpolate web disks jointly along all axes, via Tube and welding.
* Use the algebraic quotient map to descend to the Veronese shift.
-/

public noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Cylinder

open Growth MovingFlags Register FullRegister WeightCut Filter Metric
open scoped Alphabet

variable {ι : Type} {M : DigitScale ι} {d : ℕ}

/-! ## Finite-volume stage

For a batch alphabet with finite mass, the stage conditions in Poly
follow by the Growth slope tool (squared distance separates).
This applies to outer cut trays thanks to the width choice.
-/

lemma stage_of_mass [StateSpace.Facts] (s : Sturdy M.toScaledFamily M.k)
    {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
    {c : ℝ} (h : M.mass X = algebraMap ℝ _ c) :
    SmallStage M.toScaledFamily X M.k where
  sturdy := s
  size := by
    obtain ⟨C, hC, hC'⟩ : ∃ C : ℝ, 0 < C ∧ c < C :=
      ⟨|c|+1, by positivity, by linarith [le_abs_self c]⟩
    refine ⟨C, hC, ?_⟩
    rw [ScaledFamily.mass, Scale.eval_tendsto_iff, tendsto_order] at h
    filter_upwards [h.2 _ hC'] with i hi
    rw [M.weight_eq, ← div_eq_inv_mul] at hi
    exact ⟨M.two_le i, (div_le_iff₀ (M.r_pos i)).mp hi.le⟩
  equal {f g x y} hf hg := by
    rw [← LimitState.sq_eq_zero_iff_of_mass_le h.le, ← hf.sq_eq hg, StateFamily.sq,
      Scale.eval_eq_zero_iff, tendsto_order]
    have key (ε : ℝ) (he : 0 ≤ ε) (i : ι) :
        M.weight i * dist (f i) (g i) ^ 2 ≤ ε ^ 2 ↔
          dist (f i) (g i) ≤ ε * √(M.r i) := by
      rw [M.weight_eq, ← div_eq_inv_mul, div_le_iff₀ (M.r_pos i),
        ← sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ ε * _),
        mul_pow, Real.sq_sqrt (M.r_pos i).le]
    constructor
    · intro p ε he
      filter_upwards [p.2 (ε^2) (pow_pos he _)] with i hi
      exact (key _ he.le i).mp hi.le
    · intro p
      refine ⟨fun _ ha => .of_forall fun i =>
        lt_of_lt_of_le ha (mul_nonneg (M.nonneg i) (sq_nonneg _)), ?_⟩
      intro a ha
      obtain ⟨b, hb, hba⟩ := exists_between ha
      filter_upwards [p √b (Real.sqrt_pos.mpr hb)] with i hi
      exact lt_of_le_of_lt ((key _ (Real.sqrt_nonneg b) i).mpr hi)
        (by rw [Real.sq_sqrt hb.le]; exact hba)

lemma stage_outer [StateSpace.Facts] (s : Sturdy M.toScaledFamily M.k)
    (R : ℕ) (α : Type) [Finite α] :
    SmallStage M.toScaledFamily (fun i => ComplexDigits (outer M R i) α) M.k :=
  stage_of_mass s (c := Nat.card α * (4 * (R : ℝ))) (by simp [mass_outer, map_ofNat])

/-! ## Basic properties along web -/

section
variable [StateSpace.Facts]

@[expose] section

/-- Our positive string hypotheses. -/
structure PositiveChain (x : Fin (d + 1) → FullRegister M Unit) : Prop where
  anti : Antitone x
  top : x 0 ≤ marker M Unit
  tight i : Tight (x i)
  max i : Maxwell M (x i)
  edge (i : Fin d) : Signs.Pos (x i.succ) (x i.castSucc)
  resolved : Signs.Resolved (x (Fin.last d)) (marker M Unit)

/-- Populate the web from the string. -/
def base (x : Fin (d + 1) → FullRegister M Unit) : FullRegister M (Tips d) :=
  lineup (fun s => x (rank s))

end

variable {x : Fin (d + 1) → FullRegister M Unit}

lemma PositiveChain.le_marker (h : PositiveChain x) (i) : x i ≤ marker M Unit :=
  (h.anti (Fin.zero_le _)).trans h.top

variable [DigitScale.Facts]

lemma PositiveChain.tight_base (h : PositiveChain x) : Tight (base x) :=
  tight_lineup.mpr fun _ => h.tight _

lemma PositiveChain.tight_string (h : PositiveChain x) : Tight (lineup x) :=
  tight_lineup.mpr h.tight

lemma PositiveChain.base_le (h : PositiveChain x) : base x ≤ marker M _ := by
  rw [← lineup_marker]
  exact lineup_mono fun s => h.le_marker _

lemma PositiveChain.quiet (h : PositiveChain x) : Quiet (base x) :=
  fun _ => arrow_tiny h.tight_base h.tight_base

/-- Stay in the resolved interval ([lineup of last, marker]). -/
lemma PositiveChain.in_range (h : PositiveChain x) {v : Fin d → UltraGerm M.U ℂ} (hv : SmallParam M v) :
    act (base x) v ∈ Set.Icc (lineup (fun _ => x (Fin.last d))) (marker M _) := by
  refine ⟨(le_push hv.gl h.tight_base.band.lower).mpr ?_, act_le_marker h.base_le hv⟩
  refine arrow_lineup_lineup.mpr fun i j => ?_
  exact (h.max _ _ (hv.gl.bwd i j)).weaken le_rfl (h.anti (Fin.le_last _))

lemma PositiveChain.hasContinuousRep (h : PositiveChain x) {K : Type} [PseudoMetricSpace K] [CompactSpace K]
    {v : ι → K → Fin d → ℂ} (hv : ∀ i, Continuous (v i)) :
    HasContinuousRep (fun z => act (base x) (param M fun i => v i (z i))) := by
  simp only [act, web_param]
  exact (HasContinuousRep.const h.tight_base.band).push_vary
    (g := fun i k => web (v i k)) (.of_forall fun i => (continuous_web d).comp (hv i))

end

/-! ## Edge decomposition -/

section

lemma edge_blocks {R : Type*} [CommSemiring R] (j : Fin d) (u : R) :
    Matrix.reindex (edges j).symm (edges j).symm (web (Pi.single j u)) =
      Matrix.blockDiagonal' (fun _ => Signs.rise u) := by
  refine Matrix.ext fun ⟨e, i⟩ ⟨e', i'⟩ => ?_
  change web _ (tip j e i) (tip j e' i') = _
  by_cases h : e = e'
  · subst e'
    rw [Matrix.blockDiagonal'_apply_eq]
    cases i <;> cases i' <;> simp [Signs.rise]
    · exact web_edge_rise j e u
    · exact web_edge_other j e u
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h, web_edge_off_diag _ _ h]

variable [StateSpace.Facts] [DigitScale.Facts]

/-- Along an axis, act on base as deck of slopes. -/
lemma edge_act (x : Fin (d + 1) → FullRegister M Unit) (j : Fin d) (u : UltraGerm M.U ℂ) :
    act (base x) (Pi.single j u) =
      reindex (edges j) (deck (fun e => Signs.graph
        (x (rank (tip j e (.inl ()))))
        (x (rank (tip j e (.inr ())))) u)) := by
  rw [← reindex_symm_cancel' (edges j) (act ..), act, base,
    ← push_reindex (edges j).symm, edge_blocks, reindex_lineup, lineup_sigma, push_deck]
  simp_rw [lineup_sum, lineup_unit]
  rfl

variable {x : Fin (d + 1) → FullRegister M Unit} {L : ℝ}

omit [DigitScale.Facts] in
lemma PositiveChain.pos (h : PositiveChain x) {i k : Fin (d + 1)} (hi : i.val = k.val + 1) :
    Signs.Pos (x i) (x k) := by
  let k' : Fin d := ⟨k.val, by omega⟩
  rw [show i = k'.succ from Fin.ext hi]
  exact h.edge k'

lemma PositiveChain.single (h : PositiveChain x) (j : Fin d)
    {u : ι → ℂ → ℂ} (hu : ∀ i, Sail L (u i)) :
    Disc (fun z => act (base x) (Pi.single j (seqGerm M.U (fun i => u i (z i))))) := by
  simp only [edge_act]
  apply Disc.reindex
  let X (e : Edge j) (z : ι → ClosedUnitDisc) :=
    Signs.graph (x (rank (tip j e (.inl ())))) (x (rank (tip j e (.inr ()))))
      (seqGerm M.U (fun i => u i (z i)))
  apply Disc.deck (x := X)
  intro e
  refine h.pos (rank_adjacent j e) u (fun i => ?_) ⟨L, fun i z hz => ?_⟩
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ one_ne_zero]
    exact (hu i).analytic.differentiableOn
  · exact (hu i).bound _ (mem_closedBall_zero_iff.mpr hz)

/-- Full tray interpolation along any parallel to a coordinate axis. -/
lemma PositiveChain.vertical (h : PositiveChain x) (j : Fin d)
    {v : ι → Fin d → ℂ} (hv : ∀ i j, ‖v i j‖ ≤ L)
    {u : ι → ℂ → ℂ} (hu : ∀ i, Sail L (u i)) :
    Disc (fun z => act (base x)
      (param M fun i => Function.update (v i) j (u i (z i)))) := by
  let b := param M fun i => Function.update (v i) j 0
  have hb : SmallParam M b := small_update M j hv fun i =>
    norm_zero.trans_le ((norm_nonneg _).trans (hv i j))
  refine ((h.single j hu).push_gl hb.gl).congr fun z => ?_
  let w : ι → ℂ := fun i => u i (z i)
  have hw (i) : ‖w i‖ ≤ L := (hu i).bound _ (z i).property
  have hs := small_single j (M.K.log.sub_of_bounded L (.of_forall hw))
  have e := update_diff M j v w 0
  rw [sub_zero, sub_eq_iff_eq_add'] at e
  rw [e]
  exact (act_add _ hb hs).symm

end

/-! ## Tubularity on the weighted cut -/

section
/- A growing polydisk for producing joint representatives -/

private lemma shrink (M : DigitScale ι) :
    ∃ g : ι → ℂ → ClosedUnitDisc, (∀ i, Continuous (g i)) ∧
      ∀ i z, ‖z‖ ≤ M.k i → (M.k i : ℂ) * g i z = z := by
  let r i (z : ℂ) := max (M.k i) ‖z‖
  have hr i z : 0 < r i z := lt_of_lt_of_le (M.k_pos i) (le_max_left _ _)
  refine ⟨fun i z => ⟨z / r i z, ?_⟩, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hr i z)]
    exact (div_le_one (hr i z)).mpr (le_max_right _ _)
  · intro i
    exact Continuous.subtype_mk
      (continuous_id'.div
        (Complex.continuous_ofReal.comp (continuous_const.max continuous_norm))
        (fun z => Complex.ofReal_ne_zero.mpr (hr i z).ne')) _
  · intro i z hz
    dsimp only [r]
    rw [max_eq_left hz, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (M.k_pos i).ne')]

variable [StateSpace.Facts] [DigitScale.Facts] [WeightCut.Contract]
variable {x : Fin (d + 1) → FullRegister M Unit}

/-- All ingredients of the Tube principle. Shift by the dyadic
wind argument; vertical disks by cutting (discContraction) after edge decomposition;
representatives for bounded parameters jointly by getting first on
growing disks from cloudedness/PP. -/
lemma PositiveChain.tubular (h : PositiveChain x) {R : ℕ} (hR : d ≤ R)
    (he : Exact M R (x (Fin.last d))) :
    Tubular (pitch M) (hedge R (base x)) where
  grows := pitch_grows M
  shift := hedge_shift hR h.tight_base.band h.base_le h.quiet
  vertical j _ _ hv _ hu :=
    (discContraction_strip _ _).disc (he _ _ (wt_le hR)) (h.vertical j hv hu)
      fun z => h.in_range (small_update M j hv (fun i => (hu i).bound _ (z i).property))
  present := by
    obtain ⟨g, cg, eg⟩ := shrink M
    let w i (p : Fin d → ClosedUnitDisc) j := (M.k i : ℂ) * p j
    have cw i : Continuous (w i) :=
      continuous_pi fun j => continuous_const.mul (continuous_subtype_val.comp (continuous_apply j))
    obtain ⟨f, cf, hf, sf⟩ := (h.hasContinuousRep cw).strip (offset M R wt) (outer M R)
    refine ⟨fun i v => f i (fun j => g i (v j)), ?_, fun i _ => hf i _, ?_⟩
    · exact fun i => (cf i).comp (continuous_pi fun j => (cg i).comp (continuous_apply j))
    · intro v L hv
      have e : param M (fun i => w i (fun j => g i (v i j))) = param M v := by
        funext j
        exact Germ.coe_eq.mpr ((M.K.grows.eventually (eventually_ge_atTop L)).mono
          fun i hi => eg i _ ((hv i j).trans hi))
      unfold hedge
      rw [← e]
      exact sf (fun i j => g i (v i j))

/-- Joint interpolation on uniformly bounded analytic disks. -/
theorem PositiveChain.diagonal (h : PositiveChain x) (s : Sturdy M.toScaledFamily M.k)
    {L : ℝ} (u : ι → ℂ → Fin d → ℂ) (hu : ∀ i j, Sail L (fun z => u i z j)) :
    Disc (fun z => act (base x) (param M fun i => u i (z i))) := by
  obtain ⟨R, hR, he⟩ := ((eventually_ge_atTop d).and
    (exact_eventually (h.tight _).band (h.le_marker _) h.resolved)).exists
  have small (z : ι → ClosedUnitDisc) : SmallParam M (param M fun i => u i (z i)) :=
    small_param M (L := L) (.of_forall fun i j => (hu i j).bound _ (z i).property)
  have cu i : Continuous (fun z : ClosedUnitDisc => u i z) :=
    continuous_pi fun j => continuousOn_iff_continuous_domRestrict.mp
      (hu i j).analytic.continuousOn
  apply ((discContraction_strip _ _).disc_iff (he _ _ (wt_le hR)) (h.hasContinuousRep cu)
    (fun z => h.in_range (small z))).mp
  exact (h.tubular hR he).disc (stage_outer s R _) u hu

end

/-! ## Quotient -/

section
open Interpolation (vine vine_add vine_zero)

@[expose] section

/-- Veronese quotient map as matrix over motes. -/
def stemMap (M : DigitScale ι) (d : ℕ) :=
  (stem d ℂ).map (constGerm M.U)

/-- Veronese action on the string. -/
abbrev stringMat (M : DigitScale ι) (d : ℕ) (u : ι → ℂ) :=
  matrixGerm M.U fun i => vine (d + 1) (u i)

/-- Same parameter on all axes. -/
abbrev same (M : DigitScale ι) (d : ℕ) (u : ι → ℂ) :=
  param M (fun i (_ : Fin d) => u i)

end

lemma small_stem (M : DigitScale ι) (d : ℕ) : M.Small (stemMap M d) :=
  LogScale.All.constGerm _

lemma stem_section (M : DigitScale ι) (d : ℕ) :
    ∃ q : Matrix (Tips d) (Fin (d + 1)) (UltraGerm M.U ℂ),
      stemMap M d * q = 1 ∧ M.Small q ∧ ∀ s i, rank s ≠ i → q s i = 0 := by
  obtain ⟨p, hp, hp'⟩ := stem_split d ℂ
  refine ⟨p.map (constGerm M.U), ?_, LogScale.All.constGerm _, fun s i h => by simp [hp' s i h]⟩
  rw [stemMap, ← Matrix.map_mul, hp]
  exact Matrix.map_one _ (map_zero _) (map_one _)

lemma intertwine (M : DigitScale ι) (d : ℕ) (u : ι → ℂ) :
    stemMap M d * web (same M d u) = stringMat M d u * stemMap M d := by
  rw [same, web_param, stemMap, ← matrixGerm_const, stringMat,
    ← matrixGerm_mul, ← matrixGerm_mul]
  exact matrixGerm_congr (.of_forall fun i => stem_web _ _ (Interpolation.vine_apply (u i)))

lemma small_string {u : ι → ℂ} (hu : SmallParam M (same M d u)) :
    M.Small (stringMat M d u) := by
  obtain ⟨q, he, hq, -⟩ := stem_section M d
  rw [← Matrix.mul_one (stringMat M d u), ← he, ← Matrix.mul_assoc, ← intertwine]
  exact ((small_stem M d).mul hu.mat).mul hq

lemma gl_string {u : ι → ℂ} (hu : SmallParam M (same M d u)) :
    M.SmallGL (stringMat M d u) (stringMat M d (-u)) := by
  refine ⟨⟨?_, ?_⟩, small_string hu, small_string hu.neg⟩ <;>
    simp only [stringMat, ← matrixGerm_mul, ← vine_add, Pi.neg_apply, add_neg_cancel,
      neg_add_cancel, vine_zero, matrixGerm_one]

variable [StateSpace.Facts] [DigitScale.Facts]
variable {x : Fin (d + 1) → FullRegister M Unit}

/-- String lineup is a graded quotient of the cube lineup.
Indeed, scalar entries give arrows both ways (via section). -/
lemma PositiveChain.stem_push (h : PositiveChain x) :
    push (stemMap M d) (base x) = lineup x := by
  obtain ⟨q, he, hq, hq'⟩ := stem_section M d
  have a : Arrow (stemMap M d) (base x) (lineup x) := by
    refine arrow_lineup_lineup.mpr fun i s => ?_
    by_cases hi : rank s = i
    · subst i
      exact h.max _ _ (small_stem M d _ _)
    · rw [stemMap, Matrix.map_apply, stem_apply, ite_eq_right hi, map_zero, zero_smul]
      exact .zero _ _
  have b : Arrow q (lineup x) (base x) := by
    refine arrow_lineup_lineup.mpr fun s i => ?_
    by_cases hi : rank s = i
    · subst i
      exact h.max _ _ (hq _ _)
    · rw [hq' s i hi, zero_smul]
      exact .zero _ _
  refine le_antisymm (a.push_le h.tight_string.band.lower) ?_
  rw [← arrow_one, ← he]
  exact (arrow_push ..).mul b (small_stem M d) hq

lemma PositiveChain.orbit (h : PositiveChain x) {u : ι → ℂ} (hu : SmallParam M (same M d u)) :
    push (stemMap M d) (act (base x) (same M d u)) =
      push (stringMat M d u) (lineup x) := by
  rw [act, ← push_mul (small_stem M d) hu.mat, intertwine,
    push_mul (small_string hu) (small_stem M d), h.stem_push]

variable [WeightCut.Contract]

/-- Interpolation of Veronese action on uniformly bounded disks.
By constant length (small GL) of this graded quotient after moving
the other wires. -/
theorem PositiveChain.veronese (h : PositiveChain x) (s : Sturdy M.toScaledFamily M.k)
    {L : ℝ} {u : ι → ℂ → ℂ} (hu : ∀ i, Sail L (u i)) :
    Disc (fun z => push (stringMat M d fun i => u i (z i)) (lineup x)) := by
  have small (z : ι → ClosedUnitDisc) : SmallParam M (same M d fun i => u i (z i)) :=
    small_param M (L := L) (.of_forall fun i _ => (hu i).bound _ (z i).property)
  have hd : Disc (fun z => act (base x) (same M d fun i => u i (z i))) :=
    h.diagonal s (fun i z _ => u i z) fun i _ => hu i
  refine (hd.push (stemMap M d) (a := (lineup x).length) ?_).congr fun z => h.orbit (small z)
  intro z
  rw [h.orbit (small z)]
  exact length_push (gl_string (small z)) h.tight_string.band.lower

theorem PositiveChain.stringDisk (h : PositiveChain x) (s : Sturdy M.toScaledFamily M.k) :
    Interpolation.VeroneseDisk x := by
  intro r hr ht
  let u (i : ι) (z : ℂ) := (min (r i) 1 : ℝ) * z
  have hu i : Sail 1 (u i) := by
    refine ⟨analyticOnNhd_const.mul analyticOnNhd_id, fun z hz => ?_⟩
    dsimp [u]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (le_min (hr i).le zero_le_one)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (min_le_right ..)).trans
      (mem_closedBall_zero_iff.mp hz)
  refine (h.veronese s hu).congr fun z => ?_
  congr 1
  refine matrixGerm_congr ?_
  filter_upwards [(tendsto_order.mp ht).2 _ zero_lt_one] with i hi
  simp only [u, min_eq_left hi.le]

end

theorem VeroneseInterpolation.of_estimates [DigitScale.Facts] [WeightCut.Contract] : VeroneseInterpolation := by
  intro _ _ _ _ x s ha hp ht hm he hr
  exact PositiveChain.stringDisk ⟨ha, hp, ht, hm, he, hr⟩ s

end OAI.NumberTheory.Transcendence.Schanuel.Cylinder
