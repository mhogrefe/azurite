/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/GHZ/AxialTests.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Places.JointMean
public import Azurite.Theory.Schanuel.Schanuel.GHZ.Metric
public import Azurite.Theory.Schanuel.Schanuel.GHZ.Rates
public import Azurite.Theory.Schanuel.Schanuel.GHZ.Probes

set_option linter.all false -- as in the upstream build

section

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Width

open Places Tensor Tensor.Flat Filter Topology

variable {v : Profile}

/-- From countably many asymptotic tests in mean, deduce existence of
high-mass sets of samples giving convergence on every test separately. -/
def JointConcentration (v : Profile) (p : Law → Prop) {κ : Type*} (f : κ → (t : ℝ) → Sample v t → ℝ) :=
  ∃ good : (t : ℝ) → Set (Sample v t),
    (∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝[>] 0, ∀ μ : Law, p μ → ∀ b : JointMean μ v t,
      1 - δ ≤ b.arch ((good t).indicator (fun _ => 1))) ∧
    (∀ k : κ, ∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝[>] 0, ∀ s ∈ good t, |f k t s| < δ)

/-- Convergence to zero in clipped mean along temperature sequences. -/
def Soft (v : Profile) (p : Law → Prop) (f : (t : ℝ) → Sample v t → ℝ) :=
  ∀ (t : ℕ → ℝ), (∀ i, 0 < t i) → Tendsto t (hyperfilter ℕ) (𝓝 0) →
    ∀ μ : ℕ → Law, (∀ i, p (μ i)) →
      ∀ b : ∀ i, JointMean (μ i) v (t i),
        Tendsto (fun i => (b i).arch fun s => min 1 |f (t i) s|) (hyperfilter ℕ) (𝓝 0)

variable {p : Law → Prop} {κ : Type*} {f : κ → (t : ℝ) → Sample v t → ℝ}

/-- Finite families of soft tests have uniformly small expected total clipped error. -/
private lemma total (hf : ∀ k, Soft v p (f k)) (A : Finset κ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[>] 0, ∀ μ : Law, p μ → ∀ b : JointMean μ v t,
      b.arch (fun s => ∑ k ∈ A, min 1 |f k t s|) ≤ δ := by
  by_contra! h
  obtain ⟨t, ht, hh⟩ := exists_seq_forall_of_frequently h
  choose μ hμ b hb using hh
  have ht' := (ht.mono_left Nat.hyperfilter_le_atTop).mono_right nhdsWithin_le_nhds
  have he : Tendsto (fun i => (b i).arch fun s => ∑ k ∈ A, min 1 |f k (t i) s|)
      (hyperfilter ℕ) (𝓝 0) := by
    simp_rw [mean_sum]
    simpa using tendsto_finsetSum A fun k _ =>
      hf k t (fun i => (b i).tpos) ht' μ hμ b
  exact hδ.not_ge <| ge_of_tendsto' he fun i => (hb i).le

/-- Markov's inequality for the bath mean (form for a high mass conclusion). -/
lemma markov {μ : Law} {t : ℝ} (b : JointMean μ v t) {g : Sample v t → ℝ}
    (lg : SampleLogBounded g) (ng : ∀ s, 0 ≤ g s)
    {r δ : ℝ} (hr : 0 < r) (hg : b.arch g ≤ δ * r) :
    1 - δ ≤ b.arch ({s | g s < r}.indicator (fun _ => 1)) := by
  let A := {s | g s < r}
  have l := (SampleLogBounded.const (v := v) (t := t) 1).indicator A
  have : 1 - δ ≤ b.arch (fun s => 1 - g s / r) := by
    rw [mean_sub, mean_div_const, b.const, sub_le_sub_iff_left, div_le_iff₀ hr]
    exact hg
  refine this.trans <| b.mono ((SampleLogBounded.const 1).sub (lg.div_const _)) l fun s => ?_
  by_cases h : g s < r
  · rw [Set.indicator_of_mem (show s ∈ A from h)]
    exact sub_le_self _ (div_nonneg (ng _) hr.le)
  · rw [Set.indicator_of_notMem (show s ∉ A from h), sub_nonpos]
    exact (one_le_div hr).mpr (not_lt.mp h)

-- As in CAT.UL.diagonal; ordinary rather than ultra filter.
private lemma slow {P : ℕ → ℝ → Prop} (h : ∀ n, ∀ᶠ t in 𝓝[>] 0, P n t) :
    ∃ d : ℝ → ℕ, Tendsto d (𝓝[>] 0) atTop ∧ ∀ᶠ t in 𝓝[>] 0, P (d t) t := by
  classical
  have hl : Tendsto (fun t : ℝ => ⌊t⁻¹⌋₊) (𝓝[>] 0) atTop :=
    tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero
  refine ⟨fun t => Nat.findGreatest (fun n => P n t) ⌊t⁻¹⌋₊,
    tendsto_atTop.2 fun n => ?_, ?_⟩
  · filter_upwards [hl.eventually (eventually_ge_atTop n), h n] with t ht hp
    exact Nat.le_findGreatest ht hp
  · filter_upwards [h 0] with t hp
    exact Nat.findGreatest_spec (P := fun n => P n t) (Nat.zero_le _) hp

theorem jointConcentration [Countable κ] (hf : ∀ k, Soft v p (f k)) : JointConcentration v p f := by
  obtain ⟨A, hA⟩ := exists_seq_tendsto (atTop : Filter (Finset κ))
  obtain ⟨r, _, hr, hr'⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ)
  obtain ⟨d, hd, hp⟩ := slow fun n => total hf (A n) (mul_pos (hr n).1 (hr n).1)
  refine ⟨fun t => {s | ∑ k ∈ A (d t), min 1 |f k t s| < r (d t)}, ?_, ?_⟩
  · intro δ hδ
    filter_upwards [hp, (hr'.comp hd).eventually (gt_mem_nhds hδ)] with t ht lt μ hμ b
    apply le_trans (sub_le_sub_left lt.le _)
    refine markov b ?_ ?_ (hr (d t)).1 (ht μ hμ b)
    · refine LogBoundedOn.sum _ fun k _ => SampleLogBounded.bdd 1 fun s => ?_
      rw [abs_of_nonneg (by positivity)]
      exact min_le_left _ _
    · intro s
      exact Finset.sum_nonneg fun k _ => by positivity
  · intro k δ hδ
    filter_upwards [(hA.comp hd).eventually (eventually_finset_mem_atTop k),
      (hr'.comp hd).eventually (gt_mem_nhds hδ)] with t hk lt s hs
    have h : min 1 |f k t s| < r (d t) :=
      lt_of_le_of_lt (Finset.single_le_sum
        (f := fun k => min 1 |f k t s|) (fun _ _ => by positivity) hk) hs
    exact ((min_lt_iff.mp h).resolve_left (hr _).2.asymm).trans lt

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Width
end
end

end

section

/-!
# Extending the axial metric from dense tests in temperature and rate

All signed intervals are contractions in their two real parameters.
Their distance, at fixed endpoints, also has a modulus of continuity
in the rate: add the excess bits and use contraction and triangle
inequality. This allows testing the axial metric countably.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Width

open Presentation Filter Topology Figure

variable [Sound] [Frames] {ι : Type} {s : Season ι} {X Y : ThermalReg s.thermalScale}

def plane (m : Model s) (hX : X.Warm) (c : ∀ i, Config (X i)) (p : ℝ × ℝ) :
    Space m.W (m.post X) :=
  (signed hX c p.1 p.2).pt m

def len (m : Model s) (hX : X.Warm) (c : ∀ i, Config (X i)) (p q : ℝ × ℝ) :=
  dist (plane m hX c p) (plane m hX c q)

/-- Flat model distance. -/
def model (r : ℝ) (p q : ℝ × ℝ) :=
  Real.sqrt (r / 2 * ((p.1 - q.1)^2 + (p.2 - q.2)^2))

variable {m n : Model s}

lemma len_eq_model (hm : Surface m)
    (hX : X.Warm) (c : ∀ i, Config (X i)) (p q : ℝ × ℝ) :
    len m hX c p q = model X.rate p q := by
  rw [model, ← hm.dist_signed_sq hX c, Real.sqrt_sq dist_nonneg]
  rfl

/-- All distance functions bounded by their model. -/
def Bound (m : Model s) : Prop :=
  ∀ {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i)) (p q : ℝ × ℝ),
    len m hX c p q ≤ model X.rate p q

lemma bound (hm : Surface m) (hn : DistanceContracts m n) : Bound n := by
  intro X hX c p q
  rw [← len_eq_model hm hX c]
  exact hn _ _

lemma Bound.continuous_plane (hm : Bound m) (hX : X.Warm) (c : ∀ i, Config (X i)) :
    Continuous (plane m hX c) := by
  rw [continuous_iff_continuousAt]
  intro q
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => hm hX c p q) ?_
  have h : Continuous (fun p => model X.rate p q) := by unfold model; fun_prop
  simpa [model] using h.tendsto q

variable [HasCellAction] [Basic m]

lemma len_eq (hX : X.Warm) (hY : Y.Warm)
    (c : ∀ i, Config (X i)) (d : ∀ i, Config (Y i))
    (h : ∀ i, (c i).n = (d i).n) (p q : ℝ × ℝ) :
    len m hX c p q = len m hY d p q := by
  obtain ⟨_, e⟩ := Basic.exists_signed_relabel (m := m) hX hY c d h
  unfold len plane
  rw [← e, ← e q.1, Basic.dist_relabel]

lemma Bound.tensor (hm : Bound m) (hX : X.Warm) (hY : Y.Warm)
    (c : ∀ i, Config (X i)) (d : ∀ i, Config (Y i))
    (p q : ℝ × ℝ) :
    dist (len m (hX.pair hY) (fun i => (c i).prod (d i)) p q) (len m hX c p q)
      ≤ model Y.rate p q := by
  apply le_trans _ (hm hY d p q)
  unfold len plane
  rw [Real.dist_eq, ← Basic.pt_prod_signed hX hY, ← Basic.pt_prod_signed hX hY]
  rw [← Basic.dist_prod_right (signed hX c _ _) _ (signed hY d q.1 q.2)]
  exact (abs_dist_sub_le ..).trans (Basic.dist_prod_left ..).le

lemma Bound.modulus (hm : Bound m) (hX : X.Warm) (hY : Y.Warm)
    (c : ∀ i, Config (X i)) (d : ∀ i, Config (Y i))
    (p q : ℝ × ℝ) :
    dist (len m hX c p q) (len m hY d p q)
      ≤ model (max (Y.rate - X.rate) 0) p q + model (max (X.rate - Y.rate) 0) p q := by
  obtain ⟨E, F, e, f, hE, hF, rE, rF, sizes⟩ := common hX hY c d
  rw [← rE, ← rF]
  refine (dist_triangle ..).trans <| add_le_add
    ((dist_comm _ _).le.trans (hm.tensor hX hE c e p q)) ?_
  rw [len_eq _ (hY.pair hF) _ (fun i => (d i).prod (f i)) sizes]
  exact hm.tensor hY hF d f p q

/-- Canonical register at a rational rate (clamped to ≥0). -/
abbrev standard (s : Season ι) (r : ℚ) : ThermalReg s.thermalScale :=
  post s.thermalScale fun i => tally (max (r : ℝ) 0) (s.eps i)

abbrev std (s : Season ι) (r : ℚ) (i : ι) : Config (standard s r i) := Config.bits _

omit [Sound] [Frames] [HasCellAction] in
lemma warm (s : Season ι) (r : ℚ) : (standard s r).Warm :=
  (rate_tally _ (le_max_right _ _)).warm

omit [Sound] [Frames] [HasCellAction] in
lemma rate_standard (s : Season ι) (r : ℚ) : (standard s r).rate = max (r : ℝ) 0 :=
  (rate_tally _ (le_max_right _ _)).hasRate.rate

lemma Bound.extend_width (hm : Bound m) (p q : ℝ × ℝ)
    (h : ∀ r : ℚ, len m (warm s r) (std s r) p q = model (standard s r).rate p q)
    (hX : X.Warm) (c : ∀ i, Config (X i)) :
    len m hX c p q = model X.rate p q := by
  have aux (r : ℝ) :
      dist (len m hX c p q) (model (max r 0) p q)
        ≤ model (max (max r 0 - X.rate) 0) p q + model (max (X.rate - max r 0) 0) p q := by
    induction r using (Rat.denseRange_cast (𝕜 := ℝ)).induction_on with
    | hp =>
      unfold model
      exact isClosed_le (by fun_prop) (by fun_prop)
    | ih r =>
      rw [← rate_standard s r, ← h]
      exact hm.modulus _ _ _ _ _ _
  simpa [max_eq_left hX.nonneg, model] using aux X.rate

theorem Bound.axial (hm : Bound m)
    (h : ∀ r x y y' : ℚ, len m (warm s r) (std s r) (x, y) (x, y') =
      model (standard s r).rate (x, y) (x, y')) :
    Axial m := by
  intro X hX c
  refine Rat.denseRange_cast.induction_on₃ ?_ (fun x y y' => ?_)
  · have hp := hm.continuous_plane hX c
    apply isClosed_eq _ (by fun_prop)
    change Continuous (fun p : ℝ × ℝ × ℝ => len m hX c (p.1, p.2.1) (p.1, p.2.2) ^ 2)
    unfold len
    fun_prop
  · change len m hX c (x, y) (x, y') ^ 2 = _
    rw [hm.extend_width _ _ (fun r => h r x y y')]
    have hr := hX.nonneg
    rw [model, Real.sq_sqrt (by positivity)]
    simp

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Width
end
end

end

/-!
# Testing axial agreement with high probability

Applies simultaneous concentration to gauge errors at the countably
many standard axial probes. Extends axial metric by continuity in
temperatures and widths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ

namespace Width

open Places Tensor Tensor.Flat Filter Topology
open Presentation ShiftedLattice Figure

variable [Sound] [Frames] [HasCellAction] {v : Profile}

theorem pick (g : Gauge v) : Nonempty (Pick v) := by
  let f : Side × ℚ × ℚ × ℚ × ℚ × ℚ → (t : ℝ) → Sample v t → ℝ :=
    fun (side, r, x, y, y', k) t a =>
      g.error a side (Config.bits (tally (max (r : ℝ) 0) t)) x y y' k
  let : Finite Side :=
    Finite.of_surjective (fun b : Bool => if b then Side.east else Side.west)
      (by rintro (_|_); exact ⟨true, rfl⟩; exact ⟨false, rfl⟩)
  have hf : ∀ j, Soft v (fun _ => True) (f j) := by
    rintro ⟨side, r, x, y, y', k⟩ t ht ht0 μ _ b
    let s : Season ℕ := ⟨⟨_, t, ht, ht0⟩, fun _ => side⟩
    exact g.agrees s b (warm s r) (std s r) x y y' k
  obtain ⟨good, mass, ok⟩ := jointConcentration hf
  refine ⟨⟨good, fun {μ} {δ} hd => (mass δ hd).mono fun _ h => h μ trivial, ?_⟩⟩
  intro ι s a ha
  have := g.basic_warm s a
  have h := (g.ridge s).toSurface
  apply Bound.axial (bound h (g.contracts s a))
  intro r x
  let z (y : ℚ) := signed (warm s r) (std s r) x y
  have calls (y y' : ℚ) :
      call ((z y).pt (g.cold s)) ((z y').pt (g.cold s)) =
        call ((z y).pt (s.warm a)) ((z y').pt (s.warm a)) := by
    refine Rat.denseRange_cast.equalizer (continuous_call ..) (continuous_call ..)
      (funext fun k => ?_)
    refine sub_eq_zero.mp <| tendsto_nhds_unique
      (g.detects s a (warm s r) (std s r) x y y' k) ?_
    rw [Metric.tendsto_nhds]
    intro δ hd
    have he : Tendsto s.eps s.U (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨s.eps_zero, .of_forall s.eps_pos⟩
    filter_upwards [he.eventually (eventually_all.mpr fun side =>
      ok (side, r, x, y, y', k) δ hd), ha] with i hok hi
    rw [Real.dist_eq, sub_zero]
    exact hok (s.side i) (a i) hi
  intro y y'
  rw [← len_eq_model h (warm s r) (std s r)]
  exact (dist_eq_of_call (calls y y') (calls y' y)).symm

end Width

theorem TestWidths.of_estimates : TestWidths := fun g => Width.pick g

end OAI.NumberTheory.Transcendence.Schanuel.GHZ
