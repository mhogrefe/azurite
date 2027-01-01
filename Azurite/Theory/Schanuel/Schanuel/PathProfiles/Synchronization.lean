/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/PathProfiles/Synchronization.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.PathTransport.Sheets
import Azurite.Theory.Schanuel.Schanuel.EllipticReturn.FiniteCover
import Azurite.Theory.Schanuel.Schanuel.Holonomy.Analytic
public import Azurite.Theory.Schanuel.Schanuel.DiskReturn.Puncture
public import Azurite.Theory.Schanuel.Schanuel.PathProfiles.Stability
public import Azurite.Theory.Schanuel.Schanuel.Leakage.Calibration
public import Azurite.Theory.Schanuel.Schanuel.Calibration.Cost
public import Azurite.Theory.Schanuel.Schanuel.PathProfiles.Calibration
public import Azurite.Theory.Schanuel.Schanuel.Leakage.Ultralimit
public import Azurite.Theory.Schanuel.Schanuel.Swap.Criterion
public import Azurite.Theory.Schanuel.Schanuel.Calibration.Pattern
import Azurite.Theory.Schanuel.Schanuel.Presentation.Permutation
public import Azurite.Theory.Schanuel.Schanuel.Register.Digits
public import Azurite.Theory.Schanuel.Schanuel.Broadcast.Record
public import Azurite.Theory.Schanuel.Schanuel.PathProfiles.SiteStates
import Azurite.Theory.Schanuel.Schanuel.PathProfiles.Measurement
import Azurite.Theory.Schanuel.Schanuel.Broadcast.RecordBounds
public import Azurite.Theory.Schanuel.Schanuel.Swap.Comparison

set_option linter.all false -- as in the upstream build

section

/-!
# Compact cores and local markings
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.PathProfiles

open Filter Holonomy PathTransport Topology
variable {p : Pole} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {I : Type*} {l : Filter I}

lemma core_limit {d : I → Dot p} {d₀} (h : Tendsto d l (𝓝 d₀)) :
    ∃ H, 1 ≤ H ∧ ∀ᶠ i in l, Meromorphic.Core p.line H (d i).z := by
  obtain ⟨H,c,ge⟩ := ((EllipticReturn.into_core isCompact_singleton
    (Set.singleton_subset_iff.mpr (mem_base d₀))).and (eventually_ge_atTop 0)).exists
  have h₀ := c _ (Set.mem_singleton d₀.z)
  refine ⟨H + 1,by linarith, ?_⟩
  filter_upwards [((Dot.continuous_z.tendsto _).comp h).eventually
    (Metric.closedBall_mem_nhds _ (Real.exp_pos (-(H+1))))] with i hz
  exact h₀.near ge hz

variable [HasMarkedCover]

lemma mark_move (d : Dot p) :
    ∀ᶠ e in 𝓝 d, ∀ n b L (j : ι),
      (mark n b L j d).move e.z = mark n b L j e := by
  filter_upwards [(Dot.continuous_z.tendsto d).eventually d.eventually_sees, d.go_z_near]
    with e h eq n b L j
  rw [← mark_go _ _ _ _ h, eq]

end OAI.NumberTheory.Transcendence.Schanuel.PathProfiles
end

end

section

/-!
# Holomorphic disks with prescribed returns

The disk passes through a given point near one endpoint. Part of its boundary
returns close to a second endpoint up to a locally constant deck transformation.
The two limiting endpoints may coincide.
-/

@[expose] public noncomputable section
open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.PathProfiles
open Holonomy Filter Metric Topology MovingFlags
open Real (exp)
variable {p : Pole} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {I : Type} {u : Ultrafilter I} {K : LogScale u} {n : ℕ}

/-- Smaller star for turning projected closeness into site proximity. -/
def nearPt (j : Coord ι) (P : Holonomy.Site p ι) (w : ℂ) :=
  P.slot j ((P j).go w)

open Classical in
def jump (d e : Dot p) : Holonomy.Loop p :=
  if h : d.Sees e.z then (d.go e.z).deck e (Dot.z_go h) else 1

lemma landed {d e : Dot p} (sees : d.Sees e.z) :
    (d.go e.z).twist (jump d e) = e := by
  rw [jump,dite_eq_left sees,Dot.twist_deck]

lemma local_jump {d e : Dot p} (sees : d.Sees e.z) :
    ∀ᶠ x in 𝓝 e, jump d x = jump d e := by
  obtain ⟨S,op,mem,inj⟩ := Dot.lh.isLocallyInjective e
  have z := Dot.continuous_z.tendsto e
  have z' := tendsto_const_nhds (x := d) |>.prodMk_nhds z
  have t : Tendsto (fun x => (d.go x.z).twist (jump d e)) (𝓝 e) (𝓝 e) := by
    simpa only [landed sees] using! ((Dot.continuous_twist (jump d e)).tendsto _).comp
      ((Dot.continuousAt_go sees).tendsto.comp z')
  filter_upwards [op.eventually_mem mem, t.eventually (op.eventually_mem mem),
    z'.eventually (Dot.sees_open.eventually_mem sees)] with x hx hx' h
  have eq := inj hx' hx (by rw [Dot.z_twist,Dot.z_go h])
  exact (Dot.eq_deck _ _ _ (landed h)).trans (Dot.eq_deck _ _ _ eq).symm

/-- Endpoints from a projected tiny neighborhood. -/
def NearEndpoint (j : Coord ι) (P : Holonomy.Site p ι) (H : ℝ) (w : ℂ) : Prop :=
  dist w (P j).z ≤ exp (-H)

lemma nook_limit {j : Coord ι} {P : I → Holonomy.Site p ι} {P₀} {w : I → ℂ}
    (hp : Tendsto P u (𝓝 P₀))
    (h : ∀ᶠ i in u, NearEndpoint j (P i) (mist K i) (w i)) :
    Tendsto (fun i => nearPt j (P i) (w i)) u (𝓝 P₀) ∧
    (∀ᶠ i in u, (P i j).Sees (w i)) ∧
    RapidlyClose K (fun i => nearPt j (P i) (w i)) P := by
  have t := tendsto_pi_nhds.mp hp j
  have z := ((Dot.continuous_z.tendsto _).comp t)
  have hw : Tendsto w u (𝓝 (P₀ j).z) := z.congr_dist <|
    squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (h.mono fun _ b => by rw [dist_comm]; exact b)
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (mist_grows K))
  have sees := (t.prodMk_nhds hw).eventually
    (Dot.sees_open.eventually_mem (P₀ j).sees_self)
  refine ⟨?_, sees, shy_of_mist ?_⟩
  · have g : Tendsto (fun i => (P i j).go (w i)) u (𝓝 (P₀ j)) := by
      simpa only [Dot.go_self] using!
        (Dot.continuousAt_go (P₀ j).sees_self).tendsto.comp (t.prodMk_nhds hw)
    simpa only [Holonomy.Site.slot_self] using!
      ((Holonomy.Site.continuous_slot j).tendsto _).comp (hp.prodMk_nhds g)
  · filter_upwards [h,sees] with i hi si
    rw [nearPt, Holonomy.Site.slot_z, Dot.z_go si, dist_pi_le_iff (Real.exp_pos _).le]
    intro k
    by_cases hk : k = j
    · subst k; rw [Function.update_self]; exact hi
    rw [Function.update_of_ne hk,dist_self]; exact (Real.exp_pos _).le

/-- Disk package: a family of these at macro indices is to be used for return. -/
structure ReturnDisk (p : Pole) where
  dot : ℂ → Dot p
  gap : C(Circle, ℝ)

namespace ReturnDisk

def z (d : ReturnDisk p) (w : ℂ) : ℂ := (d.dot w).z
def good (d : ReturnDisk p) : Set Circle := {a | d.gap a < 1}

/-- Sweep from fixed endpoint toward a target. -/
structure ReturnDiskBounds (d : ReturnDisk p) (H ε : ℝ) (base target : Dot p) (x : ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ d.z (closedBall 0 1)
  cont : ∀ w ∈ closedBall 0 1, ContinuousAt d.dot w
  sees : base.Sees x
  start : d.dot 0 = base.go x
  avoid : ∀ w ∈ closedBall 0 1, exp (-5 * H) ≤ dist (d.z w) target.z
  exit : ∀ a ∈ d.good, dist (d.z a) target.z ≤ exp (-4 * H) ∧ target.Sees (d.z a)
  nonneg : ∀ a, 0 ≤ d.gap a
  small : (∫ a, d.gap a ∂circleMeasure) < ε

def site (d : ReturnDisk p) (j : Coord ι) (r : Holonomy.Site p ι) (w : ℂ) : Holonomy.Site p ι :=
  r.slot j (d.dot w)

variable {d : ReturnDisk p} {H ε : ℝ} {a b : Dot p} {x : ℂ} {j : Coord ι} {r : Holonomy.Site p ι}

lemma ReturnDiskBounds.center (h : d.ReturnDiskBounds H ε a b x) : d.z 0 = x := by
  rw [z,h.start,Dot.z_go h.sees]

omit [Fintype ι] in
lemma ReturnDiskBounds.base (h : d.ReturnDiskBounds H ε (r j) b x) : d.site j r 0 = nearPt j r x := by
  rw [site,h.start, nearPt]

lemma ReturnDiskBounds.disk (h : d.ReturnDiskBounds H ε a b x) : SiteDisk (d.site j r) := by
  constructor
  · intro w hw
    apply analyticAt_pi_iff.mpr
    intro k
    by_cases eq : k = j
    · subst k; simp only [site,Holonomy.Site.slot_z, Function.update_self]
      exact h.analytic w hw
    simp only [site,Holonomy.Site.slot_z,Function.update_of_ne eq]
    exact analyticAt_const
  · intro w hw
    exact (Holonomy.Site.continuous_slot j).continuousAt.comp
      (continuousAt_const.prodMk (h.cont w hw))

lemma ReturnDiskBounds.local_jump (h : d.ReturnDiskBounds H ε a b x) (w : Circle) (hw : w ∈ d.good) :
    ∀ᶠ v in 𝓝 w, v ∈ d.good ∧ jump b (d.dot v) = jump b (d.dot w) :=
  ((isOpen_lt d.gap.continuous continuous_const).eventually_mem hw).and
    (((h.cont w (by simp)).tendsto.comp (continuous_subtype_val.tendsto w)).eventually
      (PathProfiles.local_jump (h.exit _ hw).2))

omit [Fintype ι] in
lemma ReturnDiskBounds.hit {P : Holonomy.Site p ι} (h : d.ReturnDiskBounds H ε (r j) (P j) x)
    (eq : ∀ k, k ≠ j → r k = P k) {w : Circle} (hw : w ∈ d.good) :
    d.site j r w =
      (nearPt j P (d.z w)).twist (Pi.mulSingle j (jump (P j) (d.dot w))) := by
  rw [site,nearPt,← Holonomy.Site.slot_twist, z, landed (h.exit w hw).2]
  funext k
  by_cases ne : k = j
  · subst k; simp
  simp [Holonomy.Site.slot_ne _ _ _ ne, eq k ne]

end ReturnDisk

lemma nook_sees {P : I → Holonomy.Site p ι} {P₀} (hp : Tendsto P u (𝓝 P₀)) (j : Coord ι) :
    ∀ᶠ i in u, ∀ w ∈ closedBall (P i j).z (exp (-mist K i)), (P i j).Sees w := by
  have neverEmpty (i) : Nonempty (closedBall (P i j).z (exp (-mist K i))) :=
    ⟨⟨_,mem_closedBall_self (Real.exp_pos _).le⟩⟩
  have h : ∀ᶠ i in u, ∀ w : closedBall (P i j).z (exp (-mist K i)), (P i j).Sees w :=
    uniform fun w => (nook_limit hp (.of_forall fun i => (w i).property)).2.1
  exact h.mono fun i hi z hz => hi ⟨z,hz⟩

private lemma bounded_exp {f : I → ℝ} {c} (h : Tendsto f u (𝓝 c)) :
    ∀ᶠ i in u, f i ≤ exp (mist K i) :=
  (h.eventually (ge_mem_nhds (lt_add_one c))).mp
    (((Real.tendsto_exp_atTop.comp (mist_grows K)).eventually
       (eventually_ge_atTop (c+1))).mono fun _ hi h' => h'.trans hi)

lemma clear_limit {d : I → Dot p} {d₀} (hd : Tendsto d u (𝓝 d₀)) :
    ∀ᶠ i in u, DiskReturn.Clear (DiskReturn.puncture p) (mist K i) (d i).z := by
  apply eventually_all.mpr
  intro b
  have pos : 0 < dist d₀.z (DiskReturn.puncture p b) := by
    apply dist_pos.mpr
    cases b
    · simpa [DiskReturn.puncture] using d₀.safe.1
    exact d₀.safe.2
  have t := ((Dot.continuous_z.tendsto _).comp hd).dist
    (tendsto_const_nhds (x := DiskReturn.puncture p b))
  have t₀ := Real.tendsto_exp_neg_atTop_nhds_zero.comp (mist_grows K)
  exact ((t₀.eventually_lt t pos).mono fun _ h => h.le).and (bounded_exp t)

open scoped Matrix.Norms.L2Operator

theorem fly (well : DiskReturn.PathReturns) (K : LogScale u) (n : ℕ) (j : Coord ι)
    {P R : I → Holonomy.Site p ι} {P₀ R₀} {x : I → ℂ}
    (hp : Tendsto P u (𝓝 P₀)) (hr : Tendsto R u (𝓝 R₀))
    (hx : ∀ᶠ i in u, NearEndpoint j (R i) (mist K i) (x i))
    (far : ∀ᶠ i in u, exp (-5 * mist K i) ≤ dist (x i) (P i j).z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d : I → ReturnDisk p, BoundedDisks K n (fun i => (d i).site j (R i)) ∧
      ∀ᶠ i in u, (d i).ReturnDiskBounds (mist K i) ε (R i j) (P i j) (x i) := by
  let y i := nearPt j (R i) (x i)
  obtain ⟨hy,xseen,_⟩ := nook_limit hr hx
  have ty : Tendsto (fun i => y i j) u (𝓝 (R₀ j)) := tendsto_pi_nhds.mp hy j
  have dlim := ((Dot.continuous_z.tendsto _).comp ty).dist
    ((Dot.continuous_z.tendsto _).comp (tendsto_pi_nhds.mp hp j))
  have t := ((Units.continuous_val.tendsto _).comp
    (moving_mist (K := K) (n := n) hy)).norm
  obtain ⟨A,a,ba⟩ : ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ i in u, ‖(moving n (mist K i) (y i)).val‖ ≤ A :=
    ⟨_,le_add_of_nonneg_left (norm_nonneg _), t.eventually (ge_mem_nhds (lt_add_one _))⟩
  obtain ⟨B,_,ret⟩ := well p n ι A a ε hε
  have many : ∀ᶠ i in u, ∃ d : ReturnDisk p, d.ReturnDiskBounds (mist K i) ε (R i j) (P i j) (x i) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ‖(moving n (mist K i) (d.site j (R i) z)).val‖ ≤ B := by
    filter_upwards [ba, (mist_grows K).eventually (eventually_ge_atTop 1),
        far, xseen, clear_limit (K := K) ty, bounded_exp (K := K) dlim, nook_sees (K := K) hp j]
      with i bound high away seen clear close nook
    have amh : mist K i ≤ A * mist K i := le_mul_of_one_le_left (by linarith) a
    obtain ⟨g,cont,start,ctrl,w⟩ := ret _ high _ _ (P i j).z (clear.mono amh)
      (close.trans (Real.exp_le_exp.mpr amh)) bound
    obtain ⟨q,gap,mass,hit⟩ := w.hit
    have eq : y i j = (R i j).go (x i) := Holonomy.Site.slot_eq ..
    refine ⟨⟨g,q⟩, ⟨w.analytic, fun z hz => (cont z hz).self_of_nhds, seen,
      start.trans eq, ?_, ?_, gap, mass⟩, ?_⟩
    · intro z hz
      apply le_trans _ (w.avoid z hz)
      rw [eq, Dot.z_go seen]
      exact le_min away (Real.exp_le_exp.mpr (by linarith))
    · intro z hz
      have h := (hit z hz).le
      exact ⟨h.trans (Real.exp_le_exp.mpr (by linarith)),
        nook _ (h.trans (Real.exp_le_exp.mpr (by linarith)))⟩
    · intro z hz
      simpa only [y, nearPt, ReturnDisk.site, Holonomy.Site.slot,Function.update_idem] using ctrl z hz
  obtain ⟨d,hd⟩ := many.choice
  refine ⟨d, ⟨hd.mono (fun _ h => h.1.disk), fun z => calm_of_mist (B := B)
    (hd.mono fun i h => h.2 (z i) (z i).property)⟩, hd.mono (fun _ h => h.1)⟩

end OAI.NumberTheory.Transcendence.Schanuel.PathProfiles
end

end

section

/-!
# Return tests for holomorphic disks
-/

@[expose] public noncomputable section
open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.PathProfiles

open Holonomy PathTransport Leakage Presentation Circuit Filter Topology
open Real (exp)

variable {p : Pole} {ι : Type} [Fintype ι] [DecidableEq ι]
variable (w : ThermalScale ℕ) (n b : ℕ) (j : ι)

abbrev Ob (ι : Type) [Fintype ι] [DecidableEq ι] : ThermalReg w :=
  ThermalReg.mkOf w (fun i => RegisterFamily b (Calibration.Site i) (Ix n ι))

abbrev Pair (ι : Type) [Fintype ι] [DecidableEq ι] :=
  Ob w n b ι ◇ Ob w n b ι

abbrev pin (d : Dot p) : EndpointFamily (cover p n b) (Pair w n b ι) :=
  fun i => mark n b (Calibration.Site i) j d

namespace ReturnDisk

def perms (d : ReturnDisk p) (P : Dot p) (z : Circle) :
    ∀ i, Equiv.Perm (Pair w n b ι i) :=
  fun i => pairPerm n b (Calibration.Site i) j (jump P (d.dot z))

def mask (d : ReturnDisk p) (P : Dot p) : Mask (Pair w n b ι) where
  good := {z | ∀ᶠ q in 𝓝 z, q ∈ d.good ∧ jump P (d.dot q) = jump P (d.dot z)}
  perm := d.perms w n b j P
  locally_eq := by
    intro z hz
    change (∀ᶠ _q in 𝓝 z, _) at hz
    filter_upwards [hz.eventually_nhds] with q hq
    have eq := hq.self_of_nhds.2
    exact ⟨hq.mono (fun _ h => ⟨h.1,h.2.trans eq.symm⟩), by unfold perms; rw [eq]⟩
  finite := by
    let widen (f : Equiv.Perm (ComplexDigits b (Ix n ι))) :
        ∀ i, Equiv.Perm (Pair w n b ι i) :=
      fun i => innerPerm (replicated (Calibration.Site i) f)
    refine (Set.finite_range widen).subset ?_
    rintro _ ⟨z,_,rfl⟩
    exact ⟨hitBase n b j (jump P (d.dot z)),rfl⟩

variable {d : ReturnDisk p} {R P : Dot p} {x : ℂ} {H ε : ℝ}

lemma ReturnDiskBounds.mask_good (h : d.ReturnDiskBounds H ε R P x) :
    (d.mask w n b j P).good = d.good :=
  Set.ext fun z => ⟨fun hz => (show ∀ᶠ _q in 𝓝 z, _ from hz).self_of_nhds.1,h.local_jump z⟩

variable [HasMarkedCover]

lemma ReturnDiskBounds.voyage (h : d.ReturnDiskBounds H ε R P x) :
    MarkedDisk H P.z (pin w n b j P) (pin w n b j R) x (d.mask w n b j P) d.z where
  analytic := h.analytic
  start := h.center
  base _ _ := mem_base _
  away := h.avoid
  close := by rw [h.mask_good]; exact fun z hz => (h.exit z hz).1
  lifted := by
    rw [h.mask_good]
    refine .of_forall fun i =>
      ⟨fun z => mark n b (Calibration.Site i) j (d.dot z), ⟨fun _ _ => rfl, ?_, ?_, ?_⟩⟩
    · intro z hz
      filter_upwards [(h.cont z hz).tendsto.eventually (mark_move (ι := ι) (d.dot z))]
        with z' hm
      exact (hm _ _ _ _).symm
    · rw [h.start,h.center,mark_go _ _ _ _ h.sees]
    · intro z hz
      change _ = ((mark n b (Calibration.Site i) j P).move (d.z z)).shift
        (pairPerm n b (Calibration.Site i) j (jump P (d.dot z)))
      rw [← mark_go _ _ _ _ (h.exit z hz).2, ← mark_twist, ReturnDisk.z, landed (h.exit z hz).2]

end ReturnDisk

lemma nearMarking_pin (H : ℝ) (d : Dot p) : NearMarking H d.z (pin w n b j d) :=
  nearMarking_of_tendsto H tendsto_const_nhds

abbrev pins (d : ℕ → Dot p) : EndpointFamily (cover p n b) (Pair w n b ι) :=
  fun i => pin w n b j (d i) i

lemma drift_pin [HasMarkedCover] (H : ℝ) {d : ℕ → Dot p} {d₀} (h : Tendsto d w.U (𝓝 d₀)) :
    Drift H d₀.z (pin w n b j d₀) (pins w n b j d) := by
  refine ⟨nearMarking_of_tendsto H ((Dot.continuous_z.tendsto _).comp h), ?_⟩
  filter_upwards [h.eventually (mark_move (ι := ι) d₀)] with i hi
  exact hi _ _ _ _

open MovingFlags
variable {I : Type} {u : Ultrafilter I}
variable {P Q R : I → Holonomy.Site p ι}

lemma uniform_map {J : I → Sort*} [∀ i, Nonempty (J i)] {p q : ∀ i, J i → Prop}
    (h : ∀ f : (i : I) → J i, (∀ᶠ i in u, p i (f i)) → ∀ᶠ i in u, q i (f i)) :
    ∀ᶠ i in u, ∀ x, p i x → q i x := by
  refine uniform fun f => ?_
  by_cases t : ∀ᶠ i in u, p i (f i)
  · exact (h f t).mono fun _ q _ => q
  exact (Ultrafilter.eventually_not.mpr t).mono fun _ n p => (n p).elim

variable {W : I → ThermalScale ℕ} {band : I → ℕ} {n : ℕ}

variable {j : ι}

def Admits (K : LogScale u) (j : ι) (P R : I → Holonomy.Site p ι) (ε : ℝ)
    (test : (i : I) → Mask (Pair (W i) n (band i) ι) → Prop) : Prop :=
  ∀ (x : I → ℂ), (∀ᶠ i in u, NearEndpoint (j,true) (R i) (mist K i) (x i)) →
    ∀ (d : I → ReturnDisk p), BoundedDisks K n (fun i => (d i).site (j,true) (R i)) →
      (∀ᶠ i in u, (d i).ReturnDiskBounds (mist K i) ε (R i (j,true)) (P i (j,true)) (x i)) →
      ∀ᶠ i in u, test i ((d i).mask (W i) n (band i) j (P i (j,true)))

variable {K : LogScale u} [HasMarkedCover] {ε : ℝ}

private lemma offered {test : (i : I) → Mask (Pair (W i) n (band i) ι) → Prop}
    (well : DiskReturn.PathReturns) {P₀ R₀} (hp : Tendsto P u (𝓝 P₀))
    (hr : Tendsto R u (𝓝 R₀)) (hε : 0 < ε)
    (adm : Admits K j P R ε test) :
    ∀ᶠ i in u, ∀ z : ℂ,
      (dist z (R i (j,true)).z ≤ exp (-2 * mist K i) ∧
        exp (-3 * mist K i) ≤ dist z (P i (j,true)).z) →
      ∃ m g, test i m ∧ MarkedDisk (mist K i) (P i (j,true)).z
        (pin (W i) n (band i) j (P i (j,true))) (pin (W i) n (band i) j (R i (j,true))) z m g := by
  apply uniform_map
  intro z h
  have pos := (mist_grows K).eventually (eventually_ge_atTop 0)
  have nook : ∀ᶠ i in u, NearEndpoint (j,true) (R i) (mist K i) (z i) := by
    filter_upwards [pos,h] with i pi hi
    exact hi.1.trans (Real.exp_le_exp.mpr (by linarith))
  have far : ∀ᶠ i in u, exp (-5 * mist K i) ≤ dist (z i) (P i (j,true)).z := by
    filter_upwards [pos,h] with i pi hi
    exact le_trans (Real.exp_le_exp.mpr (by linarith)) hi.2
  obtain ⟨d,safe,flies⟩ := fly well K n _ hp hr nook far hε
  filter_upwards [adm z nook d safe flies,flies] with i t f
  exact ⟨_,_,t, f.voyage ..⟩

lemma ports (well : DiskReturn.PathReturns)
    {test : (i : I) → Bool → Mask (Pair (W i) n (band i) ι) → Prop}
    {P₀ Q₀} (hp : Tendsto P u (𝓝 P₀)) (hq : Tendsto Q u (𝓝 Q₀)) (hε : 0 < ε)
    (pAdm : Admits K j P P ε (fun i => test i false))
    (qAdm : Admits K j P Q ε (fun i => test i true)) :
    ∀ᶠ i in u, Ports (mist K i) (P i (j,true)).z (Q i (j,true)).z
      (pin (W i) n (band i) j (P i (j,true))) (pin (W i) n (band i) j (Q i (j,true)))
      (test i) := by
  obtain ⟨C,_,pCore⟩ := core_limit (tendsto_pi_nhds.mp hp (j,true))
  obtain ⟨D,_,qCore⟩ := core_limit (tendsto_pi_nhds.mp hq (j,true))
  filter_upwards [pCore,qCore, (mist_grows K).eventually (eventually_ge_atTop C),
    (mist_grows K).eventually (eventually_ge_atTop D), (mist_grows K).eventually (eventually_ge_atTop 4),
    offered well hp hp hε pAdm, offered well hp hq hε qAdm]
    with i cp cq c d h op oq
  exact ⟨h,cp.mono c,cq.mono d,nearMarking_pin ..,nearMarking_pin ..,
    fun z x y => op z ⟨x,y⟩, fun z x y => oq z ⟨x,y⟩⟩

end OAI.NumberTheory.Transcendence.Schanuel.PathProfiles
end

end

section

/-!
# Transport estimates from interpolation

The return estimates and tail bounds control displacement along each step of a path.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.PathProfiles

open Presentation Circuit CAT Calibration Pairing Swap Leakage Holonomy PathTransport Filter Topology MovingFlags
open scoped PathTransport.Speed

variable {p : Plan} {f : SelectedScales p} {E : StateFamily f}
variable {P : Pole} {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ → ℕ}

variable {χ : SiteReadout f E P d ι B} {L : Lamp (pathRack d ι B)}

variable (f d B) in
abbrev hitIso (i : f.I) (j : ι) (a : Holonomy.Loop P) :
    (duoRack d ι B).post p (f.n i) ⇝ (duoRack d ι B).post p (f.n i) :=
  MatrixIso.perm (fun b => pairPerm d (B (f.n i)) (Calibration.Site b) j a)

variable (f d ι B) in
abbrev banks (i : f.I) := (duoRack d ι B).post p (f.n i)

variable (χ L)

/-- Compatibility of an observed joint state with the states attached to nodes.
Home: close at very close sites with the same limit.
Twist: transfer along varying deck transformations of a single endpoint. -/
structure TravelEstimate (s : p.P) (M : ℝ) (t : f.I → Holonomy.Site P ι)
    (z : ∀ i, StateLimit (E i s) (banks f d ι B i)) : Prop where
  diameter (x : Node f P ι) :
    ∀ᶠ i in f.V, dist (z i) (χ.join L x i s) ≤ M
  home (x : Node f P ι) (h : Tendsto t f.V (𝓝 x.ref)) (shy : RapidlyClose (Specialization.ramp f) t x.site)
      {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, dist (z i) (χ.join L x i s) ≤ ε
  twist (x : Node f P ι) (j : ι) (a : f.I → Holonomy.Loop P)
      {t' : f.I → Holonomy.Site P ι} (h : Tendsto t' f.V (𝓝 x.ref))
      (shy : RapidlyClose (Specialization.ramp f) t' x.site)
      (mon : ∀ᶠ i in f.V, t i = (t' i).twist (hit j (a i)))
      {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, dist (z i) (run (hitIso f d B i j (a i)) (χ.join L x i s)) ≤ ε

open Metric MeasureTheory

def Passage (s : p.P) (M : ℝ) : Prop :=
  ∀ (k : f.I → ℂ → Holonomy.Site P ι), BoundedDisks (Specialization.ramp f) d k →
  ∃ z : ∀ i, ℂ → StateLimit (E i s) (banks f d ι B i),
    (∀ i, WHolo (z i) (closedBall 0 1)) ∧
    ∀ w : DiscPoints f.I, TravelEstimate χ L s M (fun i => k i (w i)) (fun i => z i (w i))

variable {χ L} {s : p.P} {M τ ω : ℝ}

lemma ReturnDisk.ReturnDiskBounds.failure {k : ReturnDisk P} {x y : Dot P} {w H}
    (h : k.ReturnDiskBounds H ω x y w) :
    circleMeasure.real k.goodᶜ ≤ ω := by
  have I : Integrable k.gap circleMeasure :=
    k.gap.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [show k.goodᶜ = {z | 1 ≤ k.gap z} from Set.ext (fun z => (not_lt (a := k.gap z) (b := 1)))]
  exact (one_mul _).symm.trans_le
    ((mul_meas_ge_le_integral_of_nonneg (.of_forall h.nonneg) I _).trans h.small.le)

lemma liftSuccess_disk {J : Type} {w : ThermalScale J} {e : ThermalSystem w} {V : ThermalReg w}
    {m : Mask V} {x y : StateLimit e V} {g : ℂ → StateLimit e V}
    (fail : circleMeasure.real m.goodᶜ ≤ ω)
    (hg : WHolo g (closedBall 0 1))
    (start : dist (g 0) y ≤ τ)
    (radius : ∀ z : Circle, dist (g z) x ≤ M)
    (visit : ∀ z ∈ m.good, dist (g z) (run (MatrixIso.perm (m.perm z)) x) ≤ τ) :
    m.LiftSuccess x y M τ ω := by
  let u : C(Circle, StateLimit e V) :=
    ⟨_, hg.continuousOn.comp_continuous continuous_subtype_val
      (fun z => sphere_subset_closedBall z.property)⟩
  have eq : wCenter u = g 0 :=
    hg.center _ ⟨continuousOn_id,differentiableOn_id⟩ (fun _ h => h) _ (fun _ => rfl)
  exact ⟨_, ⟨fail, u, eq.symm ▸ start, radius, visit⟩,
    fun _ _ => (UL.lim_rep x).run _⟩

lemma Passage.admits (π : Passage χ L s M)
    (x y : Node f P ι) (j : ι) (eq : ∀ᶠ i in f.V, Replace j (x.site i) (y.site i))
    (ω : ℝ) (hτ : 0 < τ) :
    Admits (W := fun i => p.sky (f.n i)) (band := fun i => B (f.n i)) (n := d)
      (Specialization.ramp f) j x.site y.site ω
      (fun i m => m.LiftSuccess (χ.join L x i s) (χ.join L y i s) M τ ω) := by
  intro w nook k safe flies
  obtain ⟨z,hz,on⟩ := π _ safe
  have start : ∀ᶠ i in f.V, dist (z i 0) (χ.join L y i s) ≤ τ := by
    have eq' := flies.mono fun _ fly => fly.base
    obtain ⟨t,_,shy⟩ := nook_limit y.tendsto nook
    have t' := t.congr' (eq'.mono fun _ h => h.symm)
    refine (on 0).home y t' (fun C hp => ?_) hτ
    filter_upwards [shy C hp, eq'] with i bound e
    rw [← e] at bound
    exact bound
  have zr (a : Circle) : (a : ℂ) ∈ closedBall 0 1 := sphere_subset_closedBall a.2
  have radius : ∀ᶠ i in f.V, ∀ a : Circle, dist (z i a) (χ.join L x i s) ≤ M :=
    uniform fun a => (on fun i => ⟨_,zr (a i)⟩).diameter x
  have visit : ∀ᶠ i in f.V, ∀ a ∈ (k i).good,
      dist (z i a) (run (hitIso f d B i j
        (jump (x.site i (j,true)) ((k i).dot a))) (χ.join L x i s)) ≤ τ := by
    apply uniform_map
    intro a ha
    have ha' : ∀ᶠ i in f.V, NearEndpoint (j,true) (x.site i) (mist (Specialization.ramp f) i) ((k i).z (a i)) := by
      filter_upwards [ha,flies,(mist_grows (Specialization.ramp f)).eventually (eventually_ge_atTop 0)]
        with i good fly pos
      exact (fly.exit _ good).1.trans (Real.exp_le_exp.mpr (by linarith only [pos]))
    obtain ⟨t,_,shy⟩ := nook_limit x.tendsto ha'
    refine (on fun i => ⟨_,zr (a i)⟩).twist x j _ t shy ?_ hτ
    filter_upwards [flies,ha,eq] with i fly good e
    exact fly.hit (fun _ ne => (e _ ne).symm) good
  filter_upwards [flies,start,radius,visit] with i fly a b c
  refine liftSuccess_disk ?_ (hz i) a b ?_
  · rw [fly.mask_good]; exact fly.failure
  rw [fly.mask_good]; exact c

open Curves in
/-- The Leakage estimate anchored at cold; ports supply testing. -/
lemma cold_gate [CauchyBound] [ShearLaws] (diskCalibration : DiskCalibration)
    {J : Type} {w : ThermalScale J} {V : ThermalReg w} {e : ThermalSystem w} [e.Buffered]
    [TightFix e] [HasHol e] {pal : RowMaps e.cold} (laws : pal.Tailed tailNorm)
    {x y : StateLimit e V}
    {k : Type} [Field k] [Algebra k ℂ] {l : Curves.Line k} {F : Cover l} (hF : 0 < F.deg)
    {H η t T ζ : ℝ}
    {D : J → ℕ} [∀ i, NeZero (D i)]
    (tune : Tuned w D η H) (q : ErrorBudget η t T (M * 2) ζ τ ω)
    (short : tailNorm (StateLimit.cold e V) x t ≤ η/2)
    (deep : tailNorm (StateLimit.cold e V) x T ≤ ζ/2)
    {a b : ℂ} {u v u' v' : EndpointFamily F V}
    (port : Ports H a b u v
      (fun c m => m.LiftSuccess x (if c then y else x) M (τ/2) ω))
    (du : Drift H a u u') (dv : Drift H b v v') {xx yy}
    (hx : UL.Lim xx x) (hy : UL.Lim yy y) :
    ∀ᶠ n in hyperfilter ℕ,
      pal.leak (e.cold (mode w D) ⊠ xx n) (e.cold (mode w D) ⊠ yy n)
        (fun i => Meromorphic.exactTransport (u' i) (v' i) (D i)) ≤ 10^6 * η := by
  obtain ⟨menu,good,deck⟩ := diskCalibration.deck hF port
  obtain ⟨blue⟩ := deck D _ _ _ _ (bandOK_top ..) tune.1
    (tune.2.2.mono fun _ h => h.2) du dv
  rw [tailNorm_comm] at short deep
  have estimate := pal.eventually_estimate laws q short deep
    (by rw [mul_div_cancel_right₀ _ two_ne_zero]; exact good)
    (StateLimit.lim_pure e _) hx hy
  exact estimate.mono fun _ h => h blue tune (.cold _ _)

variable [HasMarkedCover] [CauchyBound] [ShearLaws] [∀ i s, (E i s).Buffered]
  [∀ i s, TightFix (E i s)] [∀ i s, HasHol (E i s)]

theorem Passage.travel (diskCalibration : DiskCalibration) (well : DiskReturn.PathReturns)
    {pal : ∀ i s, RowMaps (E i s).cold} (laws : ∀ i s, (pal i s).Tailed tailNorm)
    (π : Passage χ L s M) (hM : 0 < M)
    (tail : ∀ ε : ℝ, 0 < ε → ∃ R > 0, ∀ x : Node f P ι,
      ∀ᶠ i in f.V, tailNorm (StateLimit.cold _ _) (χ.join L x i s) R ≤ ε)
    {η : ℝ} (hη : 0 < η) {D : ℕ → ℕ → ℕ+}
    (hm : ∀ᶠ i in f.V, Modes p (f.n i) η (D (f.n i)))
    (x y : Node f P ι) (j : ι)
    (h : ∀ᶠ i in f.V, Replace j (x.site i) (y.site i)) :
    ∀ᶠ i in f.V, ∀ {u v},
      UL.Lim u (χ.join L x i s) → UL.Lim v (χ.join L y i s) →
      ∀ᶠ n in hyperfilter ℕ,
        let o := (E i s).cold ((modeRack D).post p (f.n i))
        (pal i s).leak (o ⊠ u n) (o ⊠ v n) (voyage d B D x y j i) ≤ 10^6 * η := by
  obtain ⟨t,ht,short⟩ := tail ((η / 2)/2) (by positivity)
  obtain ⟨ζ,hζ,mk⟩ := exists_errorBudget (half_pos hη) ht
  obtain ⟨T,hT,deep⟩ := tail (ζ / 2) (half_pos hζ)
  obtain ⟨τ,hτ,q⟩ := mk T hT (M * 2) (by positivity)
  have port := ports well (j := j)
    (test := fun i c (m : Mask (banks f d ι B i)) => m.LiftSuccess (χ.join L x i s)
      (if c then χ.join L y i s else χ.join L x i s) M (τ/2) τ)
    x.tendsto y.tendsto hτ
    (π.admits x x j (.of_forall fun _ _ _ => rfl) τ (half_pos hτ))
    (π.admits x y j h τ (half_pos hτ))
  filter_upwards [short x, deep x, hm, x.inner_dot (j,true), y.inner_dot (j,true), port]
    with i sh dp mode xlim ylim pt u v hu hv
  exact (cold_gate diskCalibration (laws i s) (cover_deg_pos ..) (mode.tuned hη) q sh dp pt
    (drift_pin _ _ _ _ _ xlim) (drift_pin _ _ _ _ _ ylim) hu hv).mono fun _ le =>
      le.trans (mul_le_mul_of_nonneg_left (half_le_self hη.le) (by positivity))

end OAI.NumberTheory.Transcendence.Schanuel.PathProfiles
end
end

end

/-!
# Synchronization of site measurements

Combine simultaneous representatives with the return estimates to obtain a family
of states that satisfies the calibration conditions along the path.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.PathProfiles

open Circuit CAT Presentation Calibration Pairing Swap Leakage Growth Holonomy PathTransport MovingFlags Specialization
open Filter Topology
open scoped PathTransport.Speed Alphabet

section
variable {p : Plan} {f : SelectedScales p} {E : StateFamily f}
  {Br : f.I → p.P → Broadcast} {A : f.I → p.P → StateSpace}

section
/-! ## Recording objects

`AsymptoticImage`: state families representing a measured object up to
vanishing error in distance, with user-chosen label identification.
-/

variable [StateSpace.Facts] [Recenter.Laws] (T : Relay f E Br A) (s : p.P)
  {U V : ∀ i, ThermalReg (p.sky (f.n i))}
  {X Y : f.I → Type}
  [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)]
  [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)]

def AsymptoticImage (g : ∀ i, (p.pattern (f.n i)).block (X i) ⇝ U i)
    (a : LimitState ((f.venue A).batch s) X) (x : ∀ i, StateLimit (E i s) (U i)) : Prop :=
  ∃ r : StateFamily ((f.venue A).batch s) X, StateFamily.Caps 0 1 r ∧ r.Represents a ∧
    Tendsto (fun i => dist (x i) (run (g i) ((T i s).record (r i)))) f.V (𝓝 0)

variable {T s}
variable {g : ∀ i, (p.pattern (f.n i)).block (X i) ⇝ U i}
  {h : ∀ i, (p.pattern (f.n i)).block (Y i) ⇝ V i}
  {a : LimitState ((f.venue A).batch s) X} {b : LimitState ((f.venue A).batch s) Y}
  {x : ∀ i, StateLimit (E i s) (U i)} {y : ∀ i, StateLimit (E i s) (V i)}

lemma AsymptoticImage.pack (hx : AsymptoticImage T s g a x) (hy : AsymptoticImage T s h b y) :
    AsymptoticImage T s (fun i => invG ((p.pattern (f.n i)).zip (X i) (Y i)) ⨟ g i ⨷ h i)
      (a.pack b) (fun i => x i ⊠ y i) := by
  obtain ⟨r,rc,ra,d⟩ := hx
  obtain ⟨u,uc,ub,d'⟩ := hy
  refine ⟨_,rc.pack uc,ra.pack ub,?_⟩
  have ht := d.add d'
  rw [add_zero] at ht
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [rc,uc] with i p q
  rw [StateFamily.pack, (T i s).record_pack p q, run_seq, run_inv, run_par]
  exact dist_pack_le (x i) _ (y i) _

lemma AsymptoticImage.close_run (hx : AsymptoticImage T s g a x) (hy : AsymptoticImage T s h b y)
    (e : ∀ i, X i ≃+ Y i)
    (eq : a.relabel (fun i => (e i).toEquiv) = b)
    {k : ∀ i, U i ⇝ V i}
    (co : ∀ i, g i ⨟ k i = (p.pattern (f.n i)).embed (e i).toEquiv ⨟ h i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, dist (run (k i) (x i)) (y i) ≤ ε := by
  subst b
  obtain ⟨r,rc,ra,d⟩ := hx
  obtain ⟨u,uc,ub,d'⟩ := hy
  have ht := (d.add d').add (ra.tendsto_record f (fun i => T i s) (.addEquiv e) ub rc uc)
  simp only [add_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds hε)] with i hi
  refine (dist_triangle4_right _ _
    (run (k i) (run (g i) ((T i s).record (r i))))
    (run (h i) ((T i s).record (u i)))).trans ?_
  rw [dist_run, ← run_seq, co, run_seq, dist_run]
  exact hi

lemma AsymptoticImage.close (hx : AsymptoticImage T s g a x)
    {a'} {x'} (hx' : AsymptoticImage T s g a' x') (eq : a = a') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, dist (x i) (x' i) ≤ ε := by
  subst a'
  have id (i) : (p.pattern (f.n i)).embed (AddEquiv.refl (X i)).toEquiv = idG := by
    door!
    intros; rfl
  refine (hx.close_run hx' (fun _ => .refl _) a.relabel_refl
    (k := fun _ => idG) (fun i => by rw [id, seq_id, id_seq]) hε).mono fun i hi => ?_
  rwa [run_id] at hi

end

/-! ## The lamp, diameter and tail estimates

`torch` is the lamp, `fire` its on state, `amount` the limit of
squared distance to cold. `stampAt` is the readout of the record,
as in `SiteStates.card`. For this state, squared distance to cold
is bounded by rescaled length, balanced to match the lamp in
the macroscopic limit.
Both have tail estimates by the general Lamp and recording APIs.
-/

variable {P : Pole} {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {N R : ℕ} {η : ℝ} {S : LogScale f.V}

variable (p d ι R) in
def torch : Lamp (pathRack d ι (band p R)) :=
  busLamp p (band p R) (fun n => WeightCut.radius R (p.K n)) (Ix d ι)

lemma torch_valid : (torch p d ι R).Valid p :=
  busLamp_valid _ _ _ _ (p.sized_bandRack _ ((fitsBand p R).width_bound _))

variable (f d ι R) in
abbrev see (i : f.I) := p.readout (ticker d ι (band p R)) (f.n i)

variable (d ι R) in
def amount : ℝ := 2 * ((R : ℝ) * Fintype.card (Ix d ι))

variable (E d ι R) in
abbrev fire (s : p.P) (i : f.I) := (torch p d ι R).on p (f.n i) (E i s)

variable (E d ι R) in
lemma torch_length (s : p.P) :
    Tendsto (fun i => dist (fire E d ι R s i) (StateLimit.cold _ _) ^ 2)
      f.V (𝓝 (amount d ι R)) := by
  refine ((((WeightCut.radius_tendsto R).comp f.K_grows).mul_const
    (Fintype.card (Ix d ι) : ℝ)).const_mul (2 : ℝ)).congr fun i => ?_
  rw [fire, torch, (eq_div_iff (p.log_K_pos _).ne').mpr (busLamp_dist_sq ..),
    band, WeightCut.band, Nat.add_sub_cancel, ComplexDigits.width_eq, Nat.card_eq_fintype_card,
    Function.comp_apply]
  ring

variable (f d ι R) in
abbrev photo (i : f.I) := ticker d ι (band p R) (f.n i)

variable [Recenter.Laws] (T : Relay f E Br A) {s : p.P}

def stampAt {i} (x : A i s (photo f d ι R i)) :=
  run (see f d ι R i) ((T i s).record x)

omit [Recenter.Laws] in
lemma see_cold (i : f.I) :
    run (see f d ι R i) (StateLimit.cold (E i s) _) = StateLimit.cold _ _ :=
  StateLimit.run_cold ..

variable [StateSpace.Facts]

lemma stamp_length {i : f.I} {x : A i s (photo f d ι R i)} (hx : StateSpace.Caps 0 1 x) :
    dist (stampAt T x) (StateLimit.cold _ _) ^ 2 ≤ f.scale.weight i * (A i s).length x := by
  have cold : (T i s).record ((A i s).anchor (photo f d ι R i) 0) =
      StateLimit.cold _ _ := by
    rw [(T i s).record_anchor _ le_rfl, Pattern.ghz, mul_zero, ThermalSystem.ghz_zero]
    rfl
  rw [stampAt, ← see_cold, dist_run, ← cold,
      (T i s).dist_record_sq hx (StateSpace.caps_anchor _ le_rfl zero_le_one)]
  apply mul_le_mul_of_nonneg_left _ (f.scale.nonneg i)
  simpa only [sub_zero, zero_mul, one_mul] using hx.dist_lower

variable {F : ∀ s, Measurement ((f.venue A).batch s) (ramp f) S N R η}
variable {X : SiteStates f A P d ι (band p R)}

lemma SiteStates.Valid.tail [∀ i s, (E i s).Buffered] (hx : X.Valid F) (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, ∀ s (x : Node f P ι), ∀ᶠ i in f.V,
      tailNorm (StateLimit.cold _ _) ((X.card T).join (torch p d ι R) x i s) r ≤ ε := by
  obtain ⟨L,l⟩ := (torch_valid (p := p) (d := d) (ι := ι) (R := R)).fee
  obtain ⟨W,w⟩ := (fitsBand p R).width_bound (Ix d ι)
  obtain ⟨r,pos,low⟩ := exists_gt (max 0 ((L + 400 * W) / ε)) |>.imp fun _ => max_lt_iff.mp
  refine ⟨r + r, add_pos pos pos, fun s x => ?_⟩
  filter_upwards [f.tendsto.eventually l, f.tendsto.eventually w] with i li wi
  let c := StateLimit.cold (E i s) ((bandRack (ticker d ι (band p R))).post p (f.n i))
  rw [SiteReadout.join, ← StateLimit.pack_cold]
  refine (tailNorm_pack_le c _ c _ pos.le pos.le).trans ?_
  apply le_of_mul_le_mul_left _ pos
  rw [mul_add]
  refine (add_le_add (li (E i s) r) ?_).trans ((div_lt_iff₀ hε).mp low).le
  unfold c
  rw [SiteStates.card, ← see_cold, tailNorm_run (X := StateLimit (E i s)) (see f d ι R i)]
  refine ((T i s).tailNorm_record (hx.cap ..) r).trans ?_
  rw [one_pow, mul_one]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (p.log_K_pos _)).mpr wi) (by positivity)

/-! ## States seen at sites -/

variable (f d ι R) in
abbrev scopeWire (i : f.I) := (pathRack d ι (band p R)).post p (f.n i)

-- Use without_expected_type below as a performance hint,
-- helping with expected-object vs geometry-measurement unification.
variable (s F) in
/-- An observation. Used for both interpolation disks and
individual site samples. The eventual upper bound `length`
lets us read off bounds by constants and by lamp. -/
structure SiteEstimate (t : f.I → Holonomy.Site P ι)
    (y : ∀ i, StateLimit (E i s) (scopeWire f d ι R i)) : Prop where
  gentle : ControlledProfile (ramp f) d t
  main : AsymptoticImage T s (see f d ι R) (without_expected_type body d (F s) t) y
  length {D : f.I → ℝ} {m : ℝ} (hd : Tendsto D f.V (𝓝 m)) (hm : amount d ι R < m) :
    ∀ᶠ i in f.V, dist (y i) (StateLimit.cold _ _) ^ 2 ≤ D i

variable (size : ∀ j : Ix d ι, deg j ≤ N) {t : f.I → Holonomy.Site P ι}

include size in
lemma sight (ht : ControlledProfile (ramp f) d t)
    {x : StateFamily ((f.venue A).batch s) (photo f d ι R)}
    (cap : ∀ i, StateSpace.Caps 0 1 (x i)) (showing : x.Represents (without_expected_type body d (F s) t)) :
    SiteEstimate T s F t (fun i => stampAt T (x i)) where
  gentle := ht
  main := ⟨x,.of_forall cap,showing,tendsto_const_nhds.congr fun _ => (dist_self _).symm⟩
  length hd hm := by
    have len := showing.length_eq.trans (body_length (F s) size ht)
    have upper := (f.scale.eval_tendsto_iff.mp len).eventually_lt hd hm
    exact upper.mono fun i hi => (stamp_length T (cap i)).trans hi.le

include size in
lemma SiteStates.Valid.sightAt (hx : X.Valid F) (s) {r} (ht : Tendsto t f.V (𝓝 r)) :
    SiteEstimate T s F t (fun i => X.card T i s (t i) r) :=
  sight T size (calm ht) (fun _ => hx.cap ..) (hx.represents s ht)

variable {T}
variable {y : ∀ i, StateLimit (E i s) (scopeWire f d ι R i)}
variable {ε : ℝ}

include size in
lemma SiteEstimate.close (ht : SiteEstimate T s F t y) {t' y'} (ht' : SiteEstimate T s F t' y')
    {r} (h : Tendsto t f.V (𝓝 r)) (h' : Tendsto t' f.V (𝓝 r))
    (shy : RapidlyClose (ramp f) t t') (hε : 0 < ε) :
    ∀ᶠ i in f.V, dist (y i) (y' i) ≤ ε :=
  ht.main.close ht'.main (body_stable (F s) size h h' shy) hε

lemma SiteEstimate.bound (ht : SiteEstimate T s F t y) :
    ∀ᶠ i in f.V, dist (y i) (StateLimit.cold _ _) ≤ √(amount d ι R + 1) :=
  (ht.length tendsto_const_nhds (lt_add_one _)).mono fun _ h => Real.le_sqrt_of_sq_le h

variable [DigitScale.Facts]

-- Thermal correspondence with the trivial-profile measurement.
lemma radiates_fire :
    AsymptoticImage T s (see f d ι R) (without_expected_type hood d ι (F s))
      (fire E d ι R s) := by
  obtain ⟨x,represents,cap⟩ := (hood_band (d := d) (ι := ι) (F s)).exists_everywhere
  refine ⟨x,.of_forall cap,represents,?_⟩
  rw [hood_step] at represents
  exact busLamp_record f (fun i => T i s) _ _ _ (.of_forall cap) represents

variable (f d ι R) in
abbrev peer (i : f.I) :=
  invG ((p.pattern (f.n i)).zip (photo f d ι R i) (photo f d ι R i)) ⨟
    see f d ι R i ⨷ see f d ι R i

lemma SiteEstimate.joint (ht : SiteEstimate T s F t y) :
    AsymptoticImage T s (peer f d ι R) (without_expected_type cloth d (F s) t)
      (fun i => fire E d ι R s i ⊠ y i) :=
  (radiates_fire (F := F)).pack ht.main

include size in
lemma SiteStates.Valid.joint (hx : X.Valid F) (x : Node f P ι) :
    AsymptoticImage T s (peer f d ι R) (without_expected_type cloth d (F s) x.site)
      (fun i => (X.card T).join (torch p d ι R) x i s) :=
  (hx.sightAt T size s x.tendsto).joint

/-! ## Returns, interpolation and the calibration loop -/

include size

variable (T)

variable (d ι R) in
def breadth := √(amount d ι R + 1) + √(amount d ι R + 1)

lemma SiteEstimate.report (ht : SiteEstimate T s F t y) (hx : X.Valid F) :
    TravelEstimate (X.card T) (torch p d ι R) s (breadth d ι R) t
      (fun i => fire E d ι R s i ⊠ y i) where
  diameter x := by
    filter_upwards [ht.bound, (hx.sightAt T size s x.tendsto).bound] with i a b
    rw [SiteReadout.join, dist_pack_left]
    exact (dist_triangle_right ..).trans (add_le_add a b)
  home x h shy _ hε := by
    filter_upwards [ht.close size (hx.sightAt T size s x.tendsto) h x.tendsto shy hε] with i hi
    rw [SiteReadout.join, dist_pack_left]
    exact hi
  twist x j a t' h shy mon _ hε := by
    simp only [dist_comm (fire _ _ _ _ _ _ ⊠ _)]
    refine (hx.joint size x).close_run ht.joint (fun i => pairAdd d _ j (a i)) ?_ ?_ hε
    · have q := relabel_pairAdd (F s) size (calm h) ht.gentle j a mon
      rw [cloth,body_stable (F s) size h x.tendsto shy] at q
      exact q
    · intro i
      door!
      intros
      rfl

lemma SiteStates.Valid.passage (hx : X.Valid F) (s) :
    Passage (X.card T) (torch p d ι R) s (breadth d ι R) := by
  intro k safe
  obtain ⟨r,hol,cap,represents⟩ := bodyDisc (F s) size safe
  refine ⟨fun i z => fire E d ι R s i ⊠ stampAt T (d := d) (ι := ι) (R := R) (r i z),
    fun i => ?_, fun w => ?_⟩
  · exact (WHolo.const _ _).map₂
      (((T i s).wholo_record (hol i) (cap i)).map (PreservesInterpolation.wMap_run (see f d ι R i))) PreservesInterpolation.wMap_pack
  · exact (sight T size (safe.calm w) (fun i => cap i _ (w i).2) (represents w)).report T size hx

theorem SiteStates.Valid.contract [∀ i s, (E i s).Kit] [HasMarkedCover] [CauchyBound] [ShearLaws]
    (diskCalibration : DiskCalibration) (well : DiskReturn.PathReturns)
    (hx : X.Valid F) :
    Contract (fun i s => (E i s).pal) (torch p d ι R) (X.card T) where
  valid := torch_valid
  length s _ _ ht ε hε :=
    (hx.sightAt T size s ht).length ((torch_length E d ι R s).add_const ε)
      (lt_add_of_pos_right _ hε)
  stable s _ _ _ ht hu shy _ :=
    (hx.sightAt T size s ht).close size (hx.sightAt T size s hu) ht hu shy
  tail := hx.tail T
  cable s x u v green _ hε := by
    have st := hx.joint (T := T) (s := s) size x
    refine st.close_run st (fun i => cableAdd _ u v)
      (relabel_cable (F s) size (calm x.tendsto) u v green) ?_ hε
    intro i
    door!
    intros
    rfl
  mirror s x _ hε := by
    have st := hx.joint (T := T) (s := s) size x
    refine st.close_run st (fun i => mirrorAdd d ι _) (relabel_mirror (F s)) ?_ hε
    intro i
    door!
    intros
    rfl
  travel s := by
    refine (hx.passage T size s).travel diskCalibration well (fun i s => (E i s).tailed) ?_ ?_
    · unfold breadth amount
      positivity
    · intro ε hε
      obtain ⟨r,h,t⟩ := hx.tail T ε hε
      exact ⟨r,h,t s⟩

end

public theorem Synchronization.of_estimates [DigitScale.Facts] [HasMarkedCover] [CauchyBound] [ShearLaws]
    (diskCalibration : DiskCalibration) (well : DiskReturn.PathReturns) : Synchronization := by
  constructor
  intro P d ι _ _ p f E Br A _ _ _ T N R η S F size
  choose x cap represents using
    fun s (r : Holonomy.Site P ι) => body_near (F s) size r
  let X : SiteStates f A P d ι (band p R) := fun i s t r => x s r i t
  have hx : X.Valid F := ⟨fun _ _ _ _ => cap .., fun _ _ _ ht => represents _ _ _ ht⟩
  exact ⟨X,hx,_,hx.contract T size diskCalibration well⟩

end OAI.NumberTheory.Transcendence.Schanuel.PathProfiles
