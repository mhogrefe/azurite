/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/LengthTransfer/Displacement.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Leakage.ModeLimit
public import Azurite.Theory.Schanuel.Schanuel.EllipticReturn.Calibration
public import Azurite.Theory.Schanuel.Schanuel.PathCalibration.Approximation
public import Azurite.Theory.Schanuel.Schanuel.Leakage.PermutationSpan
public import Azurite.Theory.Schanuel.Schanuel.Broadcast.TailBounds
import Azurite.Theory.Schanuel.Schanuel.PathCalibration.Displacement

set_option linter.all false -- as in the upstream build

section

/-!
# Submean estimates for tangent displacement

Nonnegative convex costs vanishing at the basepoint give displacement bounds. The
submean estimate is preserved under rescaling and taking maxima.
-/

@[expose] public section
noncomputable section
open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.LengthTransfer

open Circuit CAT
open scoped unitInterval

variable {Y : Type*} [MetricSpace Y] [Space Y] [WSpace Y]

structure SubmeanCost (b : Y) (Φ : Y → ℝ) : Prop where
  nonneg (x : Y) : 0 ≤ Φ x
  base : Φ b = 0
  lip (x y : Y) : Φ x ≤ Φ y + 2 * dist x y
  chord_le (x y : Y) (t : I) : Φ (chord x y t) ≤ (1 - (t : ℝ)) * Φ x + t * Φ y
  w_le (f : C(Circle, Y)) (a : ℝ) : (∀ z, Φ (f z) ≤ a) → Φ (wCenter f) ≤ a

namespace SubmeanCost

variable {b : Y} {Φ Ψ : Y → ℝ}

lemma sup (h : SubmeanCost b Φ) (g : SubmeanCost b Ψ) : SubmeanCost b (fun x => max (Φ x) (Ψ x)) where
  nonneg x := (h.nonneg x).trans (le_max_left ..)
  base := by rw [h.base, g.base, max_self]
  lip x y := by
    exact max_le ((h.lip x y).trans (add_le_add (le_max_left ..) le_rfl))
      ((g.lip x y).trans (add_le_add (le_max_right ..) le_rfl))
  chord_le x y t := by
    have ht := sub_nonneg.mpr t.2.2
    exact max_le
      ((h.chord_le x y t).trans (add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left ..) ht)
        (mul_le_mul_of_nonneg_left (le_max_left ..) t.2.1)))
      ((g.chord_le x y t).trans (add_le_add
        (mul_le_mul_of_nonneg_left (le_max_right ..) ht)
        (mul_le_mul_of_nonneg_left (le_max_right ..) t.2.1)))
  w_le f a hf := max_le (h.w_le f a fun z => (le_max_left ..).trans (hf z))
    (g.w_le f a fun z => (le_max_right ..).trans (hf z))

lemma pull (h : SubmeanCost b Φ)
    {X : Type*} [MetricSpace X] [Space X] [WSpace X]
    {g : X → Y} {a : X} {c : ℝ}
    (hc : 0 < c) (h0 : g a = b)
    (hd : ∀ x y, dist (g x) (g y) * c = dist x y) (hg : WMap g) :
    SubmeanCost a (fun x => c * Φ (g x)) where
  nonneg x := mul_nonneg hc.le (h.nonneg _)
  base := by rw [h0, h.base, mul_zero]
  lip x y := by
    rw [← hd, mul_comm (dist _ _), mul_left_comm 2, ← mul_add]
    exact mul_le_mul_of_nonneg_left (h.lip ..) hc.le
  chord_le x y t := by
    -- Transport along the chord.
    have hh : g (chord x y t) = chord (g x) (g y) t := by
      apply eq_chord <;> apply le_of_mul_le_mul_right _ hc <;> rw [hd, mul_assoc, hd]
      · exact (dist_chord_left ..).le
      · exact (dist_chord_right ..).le
    rw [hh]
    exact (mul_le_mul_of_nonneg_left (h.chord_le _ _ t) hc.le).trans_eq (by ring)
  w_le f r hr := by
    let v : C(Circle, Y) := ⟨_, hg.continuous.comp f.continuous⟩
    rw [hg.map f v (fun _ => rfl)]
    exact (le_div_iff₀' hc).mp (h.w_le v _ fun z => (le_div_iff₀' hc).mpr (hr z))

end SubmeanCost

open Leakage Presentation MeasureTheory

-- convert integral bound to max bound. Separate to keep defeq checks cheap.
private lemma w_max {Z : Type*} [MetricSpace Z] [WSpace Z] (Φ : Z → Z → ℝ)
    (hc : Continuous (Function.uncurry Φ))
    (f : C(Circle, Z)) (hw : Φ (wCenter f) (wCenter f)
      ≤ ∫ z, Φ (f z) (f z) ∂circleMeasure)
    (a : ℝ) (h : ∀ z, Φ (f z) (f z) ≤ a) :
    Φ (wCenter f) (wCenter f) ≤ a := by
  have hi : Integrable (fun z => Φ (f z) (f z)) circleMeasure :=
    loop_integrable (hc.comp (f.continuous.prodMk f.continuous))
  exact hw.trans (by simpa using integral_mono hi (integrable_const a) h)

lemma submeanCost_of_eventuallyZeroLeakage [ShearLaws] {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w}
    {M V : ThermalReg w} {P : RowMaps E.cold} {f : PostMat (M ◇ V)}
    {α : Type*} {U : Ultrafilter α} [UL.Free U] {o : α → E V}
    (hf : P.EventuallyZeroLeakage M f U o) :
    SubmeanCost (UL.base U o) (fun x => P.limitModeLeak M f x x) where
  nonneg x := hf.nonneg x x
  base := hf.base
  lip x y := by simpa only [max_self] using hf.lip x x y y
  chord_le x y := hf.chord x x y y
  w_le u := w_max _ hf.lipschitz.continuous u (hf.wCenter u u)

open EllipticReturn

variable {A : StateSpace} {X : Type} {ρ : Deck →* Equiv.Perm X} {Δ : A X → ℝ}

lemma SubmeanCost.probe {o : A X} (h : SubmeanCost o Δ)
    (hi : ∀ (e : Equiv.Perm X), (∀ γ, Commute e (ρ γ)) → ∀ x, Δ (run e x) = Δ x) :
    Probe ρ Δ where
  invariant := hi
  w_le := h.w_le
  nonneg := h.nonneg
  lip x y := by
    have h' := h.lip y x
    rw [dist_comm] at h'
    rw [abs_le]
    constructor <;> linarith only [h', h.lip x y, dist_nonneg (x := x) (y := y)]
  chord_le x y t := by
    let r := max (Δ x) (Δ y)
    calc
      _ ≤ _ := h.chord_le x y t
      _ ≤ (1 - (t : ℝ)) * r + t * r :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) (sub_nonneg.mpr t.2.2))
          (mul_le_mul_of_nonneg_left (le_max_right ..) t.2.1)
      _ = r := by ring

variable [A.Buffered] [Alphabet X]

/-- A displacement estimate with a tail error gives the tangent bound at the maximal state. -/
lemma SubmeanCost.tangentBound (h : SubmeanCost (A.anchor X 1) Δ)
    (hi : ∀ (e : Equiv.Perm X), (∀ γ, Commute e (ρ γ)) → ∀ x, Δ (run e x) = Δ x)
    {s : ℝ} (hs : 0 < s)
    (hd : ∀ x, dist (run (ρ M) x) x ≤ 3 * Δ x + 36 * tailNorm (A.anchor X 1) x s) :
    Spinning ρ Δ where
  toProbe := h.probe hi
  spin x hx := by
    let o := A.anchor X 1
    intro ε hε
    obtain ⟨r, hr, hxr⟩ := hx.symm.exists_lt (show 0 < ε / 36 by positivity)
    let t : I := ⟨s / (r + s), by
      constructor
      · positivity
      · exact (div_le_one (by positivity)).mpr (by linarith only [hr])⟩
    have ht : (t:ℝ) * r ≤ s := by
      change s / (r + s) * r ≤ s
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith only [hs]) hs.le
    refine ⟨t, div_pos hs (by positivity), ?_⟩
    have hc := h.chord_le o x t
    rw [h.base, mul_zero, zero_add] at hc
    calc
      _ ≤ _ := hd (chord o x t)
      _ ≤ 3 * (t * Δ x) + 36 * (t * (ε / 36)) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hc (by norm_num))
          (mul_le_mul_of_nonneg_left ((tailNorm_antitone _ _ ht).trans ?_) (by norm_num))
        rw [tailNorm_chord]
        exact mul_le_mul_of_nonneg_left hxr.le t.2.1
      _ = _ := by ring

end OAI.NumberTheory.Transcendence.Schanuel.LengthTransfer
end
end

end

/-!
# Tangent displacement from leakage

Approximate a return and its inverse by matrices. A tail bound controls displacement
along a radius, giving a tangent estimate from the larger of the two leakage bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit Presentation CAT Filter PathCalibration
open scoped Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w}

namespace Leakage.RowMaps

variable [ShearLaws]
variable {M V : ThermalReg w} {P : RowMaps E.cold}
  {α : Type*} {U : Ultrafilter α} {o : α → E V}
  {f g : PostMat (M ◇ V)}

lemma EventuallyZeroLeakage.invariant (hf : P.EventuallyZeroLeakage M f U o) (bf : Moderate w f)
    (d : V ⇝ V)
    (h : ∀ᶠ i in w.U, Commute ((idG (A := M) ⨷ d).mat i) (f i))
    {x x' : UL U o}
    (hx : UL.Lim (fun n => run d (x.rep n)) x') :
    P.limitModeLeak M f x' x' = P.limitModeLeak M f x x := by
  apply tendsto_nhds_unique (hf.tendsto hx hx)
  refine (hf.rep x x).congr fun n => ?_
  have a := (P.law.equiv (idG ⨷ d) (idG ⨷ d)
    (E.cold M ⊠ x.rep n) (E.cold M ⊠ x.rep n) bf bf h).symm
  rw [run_par, run_id] at a
  exact a

variable {band : ∀ i, Band (V i)}

omit [ShearLaws] in
lemma eventuallyZeroLeakage_of_safe (safe : ∀ᶠ n in (U : Filter α), P.BandInvariant band (o n))
    (hf : Bound w f 0) (bf : ∀ᶠ i in w.U, InBand (band i) (f i)) :
    P.EventuallyZeroLeakage M f U o :=
  safe.mono fun _ h => h M f hf bf

variable [E.Buffered]

lemma BandInvariant.perturb {base : E V} (safe : P.BandInvariant band base)
    (tail : P.Tailed tailNorm)
    {s : ℝ} (hs : 0 ≤ s) (h : ExpApprox w f g (-(2 * s)))
    (hf : ∀ᶠ i in w.U, InBand (band i) (f i))
    (hg : ∀ᶠ i in w.U, InBand (band i) (g i))
    (x y : E V) : P.modeLeak M g x y ≤ P.modeLeak M f x y +
      12 * max (tailNorm base x s) (tailNorm base y s) := by
  refine leak_perturb P tail _ _ (E.cold M ⊠ base) hs ?_ ?_
    h.left.moderate h.right.moderate ?_
  · rw [tailNorm_pack_left, tailNorm_comm]; exact le_max_left ..
  · rw [tailNorm_pack_left]; exact le_max_right ..
  · refine safe M _ ((h.symm.error.scale _).mono (by rw [add_neg_cancel])) ?_
    filter_upwards [hf, hg] with i hfi hgi
    exact (hgi.sub hfi).smul _

section

variable [TightFix E]
  (tail : P.Tailed tailNorm) (d : V ⇝ V)
variable
  (mf : ∀ᶠ i in w.U, InBand (band i) ((idG (A := M) ⨷ d).mat i))
  (mg : ∀ᶠ i in w.U, InBand (band i) ((idG (A := M) ⨷ d).back i))
  (bf : ∀ᶠ i in w.U, InBand (band i) (f i))
  (bg : ∀ᶠ i in w.U, InBand (band i) (g i))
include tail mf mg bf bg

lemma BandInvariant.displacement {base : E V} (safe : P.BandInvariant band base)
    {s : ℝ} (hs : 0 ≤ s) (hf : ExpApprox w f (idG (A := M) ⨷ d).mat (-(2 * s)))
    (hg : ExpApprox w g (idG (A := M) ⨷ d).back (-(2 * s))) (x : E V) :
    dist (run d x) x ≤
      3 * max (P.modeLeak M f x x) (P.modeLeak M g x x) + 36 * tailNorm base x s := by
  let z := E.cold M ⊠ x
  let r := max (P.modeLeak M f x x) (P.modeLeak M g x x)
  have h₁ : P.leak z z (idG (A := M) ⨷ d).mat ≤ r + 12 * tailNorm base x s := by
    have h := safe.perturb tail hs hf bf mf x x
    rw [max_self] at h
    exact h.trans (add_le_add (le_max_left ..) le_rfl)
  have h₂ : P.leak z z (idG (A := M) ⨷ d).back ≤ r + 12 * tailNorm base x s := by
    have h := safe.perturb tail hs hg bg mg x x
    rw [max_self] at h
    exact h.trans (add_le_add (le_max_right ..) le_rfl)
  change _ ≤ 3 * r + _
  calc
    _ = dist (run (idG (A := M) ⨷ d) z) z := by unfold z; rw [run_par, run_id, dist_pack_left]
    _ ≤ _ := dist_run_le_leak P z (idG (A := M) ⨷ d) hf.right.moderate hg.right.moderate
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₂).trans_eq (by ring)

lemma ul_displacement
    (safe : ∀ᶠ n in (U : Filter α), P.BandInvariant band (o n))
    (hf : ExpClose w f (idG (A := M) ⨷ d).mat) (hg : ExpClose w g (idG (A := M) ⨷ d).back) :
    ∃ s > (0 : ℝ), ∀ (x x' : UL U o), UL.Lim (fun n => run d (x.rep n)) x' →
      dist x' x ≤ 3 * max (P.limitModeLeak M f x x) (P.limitModeLeak M g x x)
        + 36 * tailNorm (UL.base U o) x s := by
  obtain ⟨r, hr, hf⟩ := hf
  obtain ⟨t, ht, hg⟩ := hg
  let s := -(max r t) / 2
  have hs : 0 < s := half_pos (neg_pos.mpr (max_lt hr ht))
  refine ⟨s, hs, fun x _ hx => ?_⟩
  have hc : max r t ≤ -(2 * s) := le_of_eq (by dsimp only [s]; ring)
  have h₁ := (eventuallyZeroLeakage_of_safe safe hf.left bf).rep x x
  have h₂ := (eventuallyZeroLeakage_of_safe safe hg.left bg).rep x x
  refine le_of_tendsto_of_tendsto (hx.dist x.lim_rep)
    (((h₁.max h₂).const_mul 3).add ((UL.lim_base.tailNorm x.lim_rep s).const_mul 36)) ?_
  filter_upwards [safe] with n hn
  exact hn.displacement tail d mf mg bf bg hs.le (hf.mono ((le_max_left ..).trans hc))
    (hg.mono ((le_max_right ..).trans hc)) _

end

end Leakage.RowMaps

namespace LengthTransfer

open Leakage EllipticReturn

variable {P : Pattern w} {B : Broadcast} {A : StateSpace}
    {X : Type} [Alphabet X]

/-- Scaled maximum of the leakage for the return and its inverse. -/
def delta (T : Transmission E P B A) (pal : RowMaps E.cold)
    (L : ThermalReg w) (f g : PostMat (L ◇ P.block X)) (x : A X) : ℝ :=
  √(Real.log P.k) * max (pal.limitModeLeak L f (T.stone 1 x) (T.stone 1 x))
    (pal.limitModeLeak L g (T.stone 1 x) (T.stone 1 x))

variable [CauchyBound] [TightFix E]

lemma eventually_bandInvariant (P : Pattern w) (pal : RowMaps E.cold)
    (ρ : Deck →* Equiv.Perm X) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), pal.BandInvariant (fun i => imageBand (P.rep X ρ i))
      (P.crust E X 1 n) :=
  (Broadcast.eventually_bottom 1).mono fun _ => P.ghz_safe pal X ρ

lemma eventuallyZeroLeakage_delta (pal : RowMaps E.cold)
    (ρ : Deck →* Equiv.Perm X) (L : ThermalReg w) (f : PostMat (L ◇ P.block X))
    (hf : Bound w f 0) (bf : ∀ᶠ i in w.U, InBand (imageBand (P.rep X ρ i)) (f i)) :
    pal.EventuallyZeroLeakage L f (hyperfilter ℕ) (P.crust E X 1) :=
  RowMaps.eventuallyZeroLeakage_of_safe (eventually_bandInvariant P pal ρ) hf bf

variable [ShearLaws]

private lemma invariant (T : Transmission E P B A) (pal : RowMaps E.cold)
    (ρ : Deck →* Equiv.Perm X) (L : ThermalReg w) (f : PostMat (L ◇ P.block X))
    (hf : Bound w f 0) (bf : ∀ᶠ i in w.U, InBand (imageBand (P.rep X ρ i)) (f i))
    (e : Equiv.Perm X) (he : ∀ γ, Commute e (ρ γ)) (x : A X) :
    pal.limitModeLeak L f (T.stone 1 (run e x)) (T.stone 1 (run e x)) =
      pal.limitModeLeak L f (T.stone 1 x) (T.stone 1 x) :=
  (eventuallyZeroLeakage_delta pal ρ L f hf bf).invariant hf.moderate (P.embed e)
    (bf.mono fun i => P.modeEmbed_commute L ρ e he i)
    (T.lim_stone_run (T.stone 1 x).lim_rep e)

lemma tangentBound_delta [E.Buffered] [B.Buffered] [A.Buffered]
    (T : Transmission E P B A) [T.Buffered]
    (pal : RowMaps E.cold) (tail : pal.Tailed tailNorm)
    (ρ : Deck →* Equiv.Perm X) (L : ThermalReg w) (f g : PostMat (L ◇ P.block X))
    (hf : ExpClose w f (P.modeEmbed L (ρ M)).mat)
    (hg : ExpClose w g (P.modeEmbed L (ρ M⁻¹)).mat)
    (bf : ∀ᶠ i in w.U, InBand (imageBand (P.rep X ρ i)) (f i))
    (bg : ∀ᶠ i in w.U, InBand (imageBand (P.rep X ρ i)) (g i)) :
    Spinning ρ (delta T pal L f g) := by
  have pos := Real.sqrt_pos.mpr P.log_pos
  have toll : SubmeanCost (A.anchor X 1) (delta T pal L f g) :=
    ((submeanCost_of_eventuallyZeroLeakage (eventuallyZeroLeakage_delta pal ρ L f hf.left bf)).sup
      (submeanCost_of_eventuallyZeroLeakage (eventuallyZeroLeakage_delta pal ρ L g hg.left bg))).pull pos
      (T.stone_anchor X 1) (T.dist_stone 1) (T.wMap_stone 1)
  have mg := P.modeEmbed_image L ρ M⁻¹
  rw [map_inv] at hg mg
  obtain ⟨s, hs, hd⟩ := RowMaps.ul_displacement tail (P.embed (ρ M))
    (.of_forall (P.modeEmbed_image L ρ M)) (.of_forall mg) bf bg (eventually_bandInvariant P pal ρ) hf hg
  apply toll.tangentBound _ (mul_pos hs pos)
  · intro x
    rw [← T.dist_stone 1, delta, ← T.tailNorm_stone 1, T.stone_anchor]
    have h := hd _ _ (T.lim_stone_run (T.stone 1 x).lim_rep (ρ M))
    exact (mul_le_mul_of_nonneg_right h pos.le).trans_eq (by ring)
  · intro e he x
    rw [delta, delta, invariant T pal ρ L f hf.left bf e he,
      invariant T pal ρ L g hg.left bg e he]

end LengthTransfer
end OAI.NumberTheory.Transcendence.Schanuel
