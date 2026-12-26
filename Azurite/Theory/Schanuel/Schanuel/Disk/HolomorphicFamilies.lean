/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Disk/HolomorphicFamilies.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Disk.Maximum
public import Azurite.Theory.Schanuel.OAI.Analysis.Harmonic.CircleMeasure
import Mathlib.Analysis.SumIntegralComparisons
public import Azurite.Theory.Schanuel.OAI.Analysis.Harmonic.Poisson
import Azurite.Theory.Schanuel.Schanuel.CAT.Interpolation
public import Azurite.Theory.Schanuel.Schanuel.Presentation.TensorMaps
public import Azurite.Theory.Schanuel.Schanuel.Presentation.CellSum
public import Azurite.Theory.Schanuel.Shared.AnalyticMatrix

set_option linter.all false -- as in the upstream build

section

/-!
# Submean cone on ultralimits of circles

One-sided comparisons by limits of subharmonic functions. The boundary data
needn't be continuous or even measurable; they can depend on full families
of boundary arguments. We obtain mean inequalities using any continuous
majorants that depend only on the limiting boundary argument.

Includes transfer from calls to distance for lattice metric spaces.
-/

@[expose] public noncomputable section
open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Disk

open Filter Topology Metric MeasureTheory ShiftedLattice

variable {ι : Type} {U : Ultrafilter ι}
local notation "𝔻" => closedBall (0 : ℂ) 1

/-- Center or boundary arguments. -/
inductive Menu (U : Ultrafilter ι)
  | mid
  | edge (z : ι → Circle)

namespace Menu

def arg : Menu U → ι → ℂ
  | mid => 0
  | edge z => fun i => z i

@[simp] theorem arg_mid : (mid (U := U)).arg = 0 := rfl
@[simp] theorem arg_edge (z) : (edge (U := U) z).arg = fun i => (z i : ℂ) := rfl

theorem norm_le (m : Menu U) (i) : ‖m.arg i‖ ≤ 1 := by cases m <;> simp

theorem mem (m : Menu U) (i) : m.arg i ∈ 𝔻 := mem_closedBall_zero_iff.mpr (m.norm_le i)

end Menu
open Menu

/-- Standard part of circle arguments. -/
def st (U : Ultrafilter ι) (z : ι → Circle) : Circle := (U.map z).lim

theorem tendsto_st (U : Ultrafilter ι) (z : ι → Circle) :
    Tendsto z U (𝓝 (st U z)) :=
  (U.map z).le_nhds_lim

/-- Assemble menu data from a candidate center and boundary values. -/
def plate {X : Type*} (x : X) (u : Circle → X) : Menu U → X
  | mid => x
  | edge z => u (st U z)

@[simp] theorem plate_mid {X : Type*} (x : X) (u : Circle → X) :
    plate (U := U) x u mid = x := rfl

@[simp] theorem plate_edge {X : Type*} (x : X) (u : Circle → X) (z) :
    plate (U := U) x u (edge z) = u (st U z) := rfl

def Menu.loc (m : Menu U) : ℂ := plate 0 (fun z : Circle => (z : ℂ)) m

theorem Menu.mem_loc (m : Menu U) : m.loc ∈ 𝔻 := by
  cases m <;> simp [Menu.loc]

theorem Menu.tendsto_loc (m : Menu U) : Tendsto m.arg U (𝓝 m.loc) := by
  cases m with
  | mid => exact tendsto_const_nhds
  | edge z => exact (continuous_subtype_val.tendsto _).comp (tendsto_st U z)

/-- Submean comparison. At center allow smaller; at boundary, larger. -/
def Subm (v : Menu U → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ f : ι → ℂ → ℝ, (∀ i, SubharmonicLimit (f i) 𝔻) ∧
    (∀ᶠ i in U, v mid ≤ f i 0 + ε) ∧
    ∀ z : ι → Circle, ∀ᶠ i in U, f i (z i) ≤ v (edge z) + ε

variable {v w : Menu U → ℝ}

namespace Subm

theorem of_subharmonicLimit {f : ι → ℂ → ℝ} (hf : ∀ i, SubharmonicLimit (f i) 𝔻)
    (hv : ∀ m, Tendsto (fun i => f i (m.arg i)) U (𝓝 (v m))) : Subm v := by
  intro ε hε
  refine ⟨f,hf, ?_, fun z => (hv (edge z)).eventually (ge_mem_nhds (by linarith))⟩
  exact ((hv mid).add_const ε).eventually (le_mem_nhds (by linarith))

theorem approx
    (h : ∀ ε : ℝ, 0 < ε → ∃ w : Menu U → ℝ, Subm w ∧ v mid ≤ w mid + ε ∧
      ∀ z, w (edge z) ≤ v (edge z) + ε) :
    Subm v := by
  intro ε hε
  obtain ⟨w,hw,h₀,h₁⟩ := h _ (half_pos hε)
  obtain ⟨f,hf,hf₀,hf₁⟩ := hw _ (half_pos hε)
  exact ⟨f,hf,hf₀.mono (fun i hi => by linarith), fun z =>
    (hf₁ z).mono (fun i hi => by linarith [h₁ z])⟩

theorem congr (hv : Subm v) (h : ∀ m, v m = w m) : Subm w :=
  (funext h : v = w) ▸ hv

theorem const (c : ℝ) : Subm (fun _ : Menu U => c) :=
  of_subharmonicLimit (fun _ => SubharmonicLimit.const c) (fun _ => tendsto_const_nhds)

theorem add (hv : Subm v) (hw : Subm w) : Subm (fun m => v m + w m) := by
  intro ε hε
  obtain ⟨f,hf,h,k⟩ := hv _ (half_pos hε)
  obtain ⟨g,hg,h',k'⟩ := hw _ (half_pos hε)
  refine ⟨_, fun i => (hf i).add (hg i), ?_, fun z => ?_⟩
  · filter_upwards [h,h'] with i hi hi'
    linarith
  · filter_upwards [k z,k' z] with i hi hi'
    linarith

theorem mul (hv : Subm v) {c : ℝ} (hc : 0 < c) : Subm (fun m => c * v m) := by
  intro ε hε
  obtain ⟨f,hf,h,k⟩ := hv _ (div_pos hε hc)
  refine ⟨_, fun i => (hf i).nonneg_mul hc.le, ?_, fun z => ?_⟩
  · filter_upwards [h] with i hi
    simpa only [mul_add, mul_div_cancel₀ _ hc.ne'] using mul_le_mul_of_nonneg_left hi hc.le
  · filter_upwards [k z] with i hi
    simpa only [mul_add, mul_div_cancel₀ _ hc.ne'] using mul_le_mul_of_nonneg_left hi hc.le

/-- The maximum principle holds without regularity hypotheses on the data. -/
theorem le_const (hv : Subm v) {c : ℝ} (h : ∀ z, v (edge z) ≤ c) :
    v mid ≤ c := by
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  obtain ⟨f,hf,h₀,h₁⟩ := hv _ (half_pos hε)
  choose z hz k using fun i => subharmonicLimit_max one_pos (hf i)
  let a (i) : Circle := ⟨z i, mem_sphere_zero_iff_norm.mpr (hz i)⟩
  obtain ⟨i,hi,hi'⟩ := (h₀.and (h₁ a)).exists
  change f i (z i) ≤ _ at hi'
  linarith [k i 0 (by simp), h a]

theorem tsum {β : Type*} {f : Menu U → β → ℝ} (hf : ∀ j, Subm (fun m => f m j))
    (hs : ∀ m, Summable (f m)) (hn : ∀ m j, 0 ≤ f m j) :
    Subm (fun m => ∑' j, f m j) := by
  classical
  have h (s : Finset β) : Subm (fun m => ∑ j ∈ s, f m j) := by
    induction s using Finset.induction_on with
    | empty => simpa using Subm.const (U := U) 0
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hf j).add ih
  refine approx fun ε hε => ?_
  obtain ⟨s,h₀⟩ := ((hs mid).hasSum.eventually (le_mem_nhds
    (sub_lt_self _ hε))).exists
  exact ⟨_,h s, sub_le_iff_le_add.mp h₀, fun z =>
    le_add_of_le_of_nonneg ((hs _).sum_le_tsum _ (fun _ _ => hn _ _)) hε.le⟩

/-- Integral transfer by Riemann sums from below. No uniform tail control
needed as only the center needs approximation from below. -/
theorem integral {f : Menu U → ℝ → ℝ}
    (hf : ∀ t, Subm (fun m => f m t))
    (hi : ∀ m, IntegrableOn (f m) (Set.Ioi 0))
    (hn : ∀ m t, 0 ≤ f m t) (ha : ∀ m, Antitone (f m)) :
    Subm (fun m => ∫ t in Set.Ioi 0, f m t) := by
  refine approx fun ε hε => ?_
  obtain ⟨d,hd,h₀⟩ := exists_pos_mul_lt hε (f mid 0)
  let g m t := f m (d*t)
  have anti m : AntitoneOn (g m) (Set.Ici 0) :=
    fun _ _ _ _ h => ha m (mul_le_mul_of_nonneg_left h hd.le)
  have int m : IntegrableOn (g m) (Set.Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff _ _ hd).mpr (by rw [mul_zero]; exact hi m)
  have sum m : Summable (fun n : ℕ => g m n) :=
    (anti m).summable_of_integrableOn_Ioi_zero (int m) (fun _ _ => hn _ _)
  have sub : Subm (fun m => ∑' n : ℕ, g m (n+1 : ℕ)) :=
    tsum (fun _ => hf _) (fun m => (summable_nat_add_iff (f := fun n => g m n) 1).mpr (sum m))
      (fun _ _ => hn _ _)
  have eq m : (∫ t in Set.Ioi 0, f m t) = d * ∫ t in Set.Ioi 0, g m t := by
    simp [g, integral_comp_mul_left_Ioi _ _ hd, mul_inv_cancel_left₀ hd.ne']
  refine ⟨_, sub.mul hd, ?_, fun z => ?_⟩
  · rw [eq mid]
    refine (mul_le_mul_of_nonneg_left ((anti mid).integral_le_tsum (sum mid)
      (fun _ _ => hn _ _)) hd.le).trans ?_
    rw [(sum mid).tsum_eq_zero_add, mul_add]
    rw [add_comm _ ε]
    exact add_le_add (by simpa [g, mul_comm] using h₀.le) le_rfl
  · rw [eq (edge z)]
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left ((anti _).tsum_add_one_le_integral
        (int _) (fun _ _ => hn _ _)) hd.le) hε.le

end Subm

/-- Continuous real boundary data with mean as center. -/
def Mean (v : Menu U → ℝ) : Prop :=
  ∃ u : Circle → ℝ, Continuous u ∧
    v mid = (∫ z, u z ∂circleMeasure) ∧ ∀ z, v (edge z) = u (st U z)

namespace Mean

theorem const (c : ℝ) : Mean (fun _ : Menu U => c) :=
  ⟨fun _ => c, continuous_const, by simp, fun _ => rfl⟩

theorem add (hv : Mean v) (hw : Mean w) : Mean (fun m => v m + w m) := by
  obtain ⟨f,hf,h,k⟩ := hv
  obtain ⟨g,hg,h',k'⟩ := hw
  exact ⟨fun z => f z + g z, hf.add hg,
    by simp only [integral_add (CAT.loop_integrable hf) (CAT.loop_integrable hg), h,h'],
    fun z => by simp only [k,k']⟩

theorem neg (hv : Mean v) : Mean (fun m => - v m) := by
  obtain ⟨f,hf,h,k⟩ := hv
  exact ⟨fun z => - f z, hf.neg, by simp only [integral_neg,h], fun z => by simp only [k]⟩

theorem mul (hv : Mean v) (c : ℝ) : Mean (fun m => v m * c) := by
  obtain ⟨f,hf,h,k⟩ := hv
  exact ⟨fun z => f z * c, hf.mul continuous_const, by simp only [integral_mul_const,h],
    fun z => by simp only [k]⟩

theorem exists_poisson (hv : Mean v) :
    ∃ f : ℂ → ℝ, ContinuousOn f (sphere 0 1) ∧ ∀ m, v m = poisson f 0 1 m.loc := by
  obtain ⟨u,hu,h,k⟩ := hv
  let f := Function.extend (fun z : Circle => (z : ℂ)) u 0
  have e (z : Circle) : f z = u z := Subtype.val_injective.extend_apply _ _ _
  have hc : ContinuousOn f (sphere 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hu.congr (fun z => (e z).symm)
  refine ⟨f,hc,?_⟩
  rintro (_|z)
  · simp only [loc, plate_mid, poisson.center hc one_pos, avg_eq_integral_one, e, h]
  · simp only [loc, plate_edge, poisson.of_sphere (st U z).property, k, e]

theorem exists_analytic (hv : Mean v) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f 𝔻 ∧ ∀ m, |(f m.loc).re - v m| ≤ ε := by
  obtain ⟨g,hg,e⟩ := hv.exists_poisson
  obtain ⟨f,hf,k⟩ := poisson.exists_analytic_closedBall one_pos hg hε
  refine ⟨f,hf, fun m => ?_⟩
  obtain ⟨hl,hr⟩ := k _ m.mem_loc
  exact abs_le.mpr ⟨by linarith [e m], by linarith [e m]⟩

theorem subm (hv : Mean v) : Subm v := by
  obtain ⟨f,hc,e⟩ := hv.exists_poisson
  have hp := poisson.continuousOn hc
  refine Subm.of_subharmonicLimit (fun _ => SubharmonicLimit.of_subharmonic (Subharmonic.harmonic hp ?_)) (fun m => ?_)
  · rw [interior_closedBall _ one_ne_zero]
    exact poisson.harmonic hc
  · rw [e]
    exact (hp _ m.mem_loc).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨m.tendsto_loc, Eventually.of_forall m.mem⟩)

end Mean

def meanPlate (U : Ultrafilter ι) (u : Circle → ℝ) : Menu U → ℝ :=
  plate (∫ z, u z ∂circleMeasure) u

theorem mean_mk {u : Circle → ℝ} (hu : Continuous u) :
    Mean (meanPlate U u) :=
  ⟨_,hu,rfl, fun _ => rfl⟩

namespace Subm

theorem le (hv : Subm v) (hw : Mean w) (h : ∀ z, v (edge z) ≤ w (edge z)) :
    v mid ≤ w mid :=
  sub_nonpos.mp ((hv.add hw.neg.subm).le_const (fun z => sub_nonpos.mpr (h z)))

end Subm

section Distance

variable {X : Type*} [Lattice X] [Book X]
variable {x y : Menu U → X}

/-- ShiftedLattice comparison at continuous real strikes. -/
def Tested (x y : Menu U → X) : Prop :=
  ∀ s : Menu U → ℝ, Mean s → Subm (fun m => call (x m) (y m) (s m))

namespace Tested

variable [MetricSpace X] [Priced X]

theorem tail_div (h : Tested x y) (hv : Mean v) (hp : ∀ m, 0 < v m) :
    Subm (fun m => tail (x m) (y m) 0 ^ 2 / v m) := by
  have hs : Subm (fun m => ∫ t in Set.Ioi 0, call (x m) (y m) (v m * t)) :=
    Subm.integral (fun t => h _ (hv.mul t))
      (fun m => (integrableOn_Ioi_comp_mul_left_iff _ _ (hp m)).mpr (integrable_call_Ioi ..))
      (fun _ _ => call_nonneg ..)
      (fun m _ _ ha => call_anti _ _ (mul_le_mul_of_nonneg_left ha (hp m).le))
  refine (hs.mul zero_lt_two).congr (fun m => ?_)
  rw [← tail_sq_scaling _ _ _ (hp m), mul_zero]

theorem dist_div (h : Tested x y) (k : Tested y x) (hv : Mean v) (hp : ∀ m, 0 < v m) :
    Subm (fun m => dist (x m) (y m) ^ 2 / v m) := by
  simp_rw [dist_sq_tail, add_div]
  exact (h.tail_div hv hp).add (k.tail_div hv hp)

/-- Upgrade the comparisons for calls in both directions to a comparison
principle for distance itself. -/
theorem dist_le (h : Tested x y) (k : Tested y x) (hv : Mean v)
    (he : ∀ z, dist (x (edge z)) (y (edge z)) ≤ v (edge z)) :
    dist (x mid) (y mid) ≤ v mid := by
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  have hn z := dist_nonneg.trans (he z)
  have hn₀ : 0 ≤ v mid := (Subm.const 0).le hv hn
  have hp (m) : 0 < v m + ε := by
    cases m with
    | mid => exact add_pos_of_nonneg_of_pos hn₀ hε
    | edge z => exact add_pos_of_nonneg_of_pos (hn z) hε
  have hw := hv.add (Mean.const ε)
  refine le_of_sq_le_sq ?_ (hp mid).le
  rw [sq (v mid + ε), ← div_le_iff₀ (hp mid)]
  refine (h.dist_div k hw hp).le hw (fun z => ?_)
  rw [div_le_iff₀ (hp _), ← sq]
  exact pow_le_pow_left₀ dist_nonneg (le_add_of_le_of_nonneg (he z) hε.le) _

theorem dist_le_integral (h : Tested x y) (k : Tested y x)
    {u : Circle → ℝ} (hu : Continuous u)
    (he : ∀ z, dist (x (edge z)) (y (edge z)) ≤ u (st U z)) :
    dist (x mid) (y mid) ≤ ∫ z, u z ∂circleMeasure :=
  h.dist_le k (mean_mk hu) he

end Tested
end Distance

end OAI.NumberTheory.Transcendence.Schanuel.Disk
end

end

/-!
# Holomorphic ribbons

Like pads but without cost restriction. Thus even fixed doors of unbounded
operator cost (involving diagonal scores) can act without the need for
approximations, and we still have good closure properties and volume
comparisons.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Disk

open Filter Topology Metric MeasureTheory ShiftedLattice

open Menu Presentation Circuit

variable {ι : Type} [Sound] {W : Env ι}
variable {A B : ThermalReg W.thermalScale}
local notation "𝔻" => closedBall (0 : ℂ) 1

def Ribbon (s : (ι → ℂ) → Cell W A) : Prop :=
  ∃ (X : ThermalReg W.thermalScale) (x : Cell W X)
    (M : ∀ i, ℂ → Matrix (A i) (X i) ℂ),
    (∀ i j k, AnalyticOnNhd ℂ (fun z => M i z j k) 𝔻) ∧
    ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → Pushes x (s z) (fun i => M i (z i))

theorem Pad.ribbon (S : Pad W A) : Ribbon S :=
  ⟨S.src,S.x,S.mat,S.hol,S.pushes⟩

open scoped Kronecker Matrix.Norms.L2Operator

namespace Ribbon

variable {s : (ι → ℂ) → Cell W A}

theorem eq_of_eventuallyEq (hs : Ribbon s)
    {z w : ι → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1)
    (h : z =ᶠ[W.U] w) : s z = s w := by
  obtain ⟨_,_,_,_,p⟩ := hs
  exact ((p z hz).congr' (p w hw).surj (h.mono fun _ => congrArg _)).unique (p w hw)

theorem const (a : Cell W A) : Ribbon (fun _ => a) :=
  ⟨_,a,fun _ _ => 1, fun _ _ _ => analyticOnNhd_const, fun _ _ => .refl _⟩

theorem comp (hs : Ribbon s) {f : ι → ℂ → ℂ}
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) 𝔻) (hm : ∀ i, Set.MapsTo (f i) 𝔻 𝔻) :
    Ribbon (fun z => s (fun i => f i (z i))) := by
  obtain ⟨X,x,M,h,p⟩ := hs
  exact ⟨X,x,fun i z => M i (f i z), fun i j k => (h i j k).comp (hf i) (hm i),
    fun _ hz => p _ (fun i => mem_closedBall_zero_iff.mp (hm i
      (mem_closedBall_zero_iff.mpr (hz i))))⟩

theorem push (hs : Ribbon s) {M : ∀ i, ℂ → Matrix (B i) (A i) ℂ}
    (hM : ∀ i j k, AnalyticOnNhd ℂ (fun z => M i z j k) 𝔻)
    {t : (ι → ℂ) → Cell W B}
    (p : ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → Pushes (s z) (t z) (fun i => M i (z i))) :
    Ribbon t := by
  obtain ⟨X,x,N,hN,p'⟩ := hs
  exact ⟨X,x,fun i z => M i z * N i z,
    fun i j k z hz => analyticAt_matrix_mul (M i) (N i)
      (fun _ _ => hM i _ _ z hz) (fun _ _ => hN i _ _ z hz) j k,
    fun z hz => (p' z hz).trans (p z hz)⟩

theorem gate [HasCellAction] (hs : Ribbon s) (g : A ⇝ B) :
    Ribbon (fun z => run g (s z)) :=
  hs.push (M := fun i _ => g.mat i) (fun _ _ _ => analyticOnNhd_const)
    (fun _ _ => Cell.pushes_run ..)

theorem tensor [HasCellAction] [HasInterchange] (hs : Ribbon s)
    {t : (ι → ℂ) → Cell W B} (ht : Ribbon t) :
    Ribbon (fun z => s z ⊠ t z) := by
  obtain ⟨X,x,M,h,p⟩ := hs
  obtain ⟨Y,y,N,k,q⟩ := ht
  exact ⟨_,x ⊠ y, fun i z => M i z ⊗ₖ N i z, fun _ _ _ => (h _ _ _).mul (k _ _ _),
    fun z hz => (p z hz).pack (q z hz)⟩

/-- An exponential scalar matrix acts exactly by shift in a cloud. -/
theorem pushes_shift (x : Cell W A)
    {c : ι → ℂ} {r : ℝ} (hc : Tendsto (fun i => (c i).re) W.U (𝓝 r)) :
    Pushes x (ShiftedLattice.shift x r) (fun i => Complex.exp (c i / W.t i) • 1) := by
  have toll {c : ι → ℂ} {r : ℝ} (h : Tendsto (fun i => (c i).re) W.U (𝓝 r)) :
      Toll W.thermalScale (fun i => ‖Complex.exp (c i / W.t i)‖) r := by
    intro a ha
    filter_upwards [h.eventually (ge_mem_nhds ha)] with i hi
    rw [Complex.norm_exp, Complex.div_ofReal_re]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hi (W.t_pos i).le)
  refine Pushes.of_inverse (U := fun i => Complex.exp ((-c i) / W.t i) • 1)
    ?_ ((Sends.refl x).smul (toll hc))
    (shift_sends.mpr ((Sends.refl x).smul (toll hc.neg)))
  intro i
  rw [smul_mul_assoc, Matrix.one_mul, smul_smul, neg_div, ← Complex.exp_add]
  simp

theorem vary (hs : Ribbon s) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f 𝔻) :
    Ribbon (fun z => shift (s z) (f (limUnder W.U z)).re) := by
  refine hs.push (M := fun i z => Complex.exp (f z / W.t i) • 1)
    (fun _ _ _ => hf.div_const.cexp.mul analyticOnNhd_const)
    (fun z hz => pushes_shift _ ?_)
  have hz' : ∀ᶠ i in W.U, z i ∈ 𝔻 :=
    Eventually.of_forall fun i => mem_closedBall_zero_iff.mpr (hz i)
  obtain ⟨ζ,hζ,k⟩ := (isCompact_closedBall ..).ultrafilter_le_nhds' (W.U.map z) hz'
  change Tendsto z W.U (𝓝 ζ) at k
  rw [k.limUnder_eq]
  exact (Complex.continuous_re.tendsto _).comp
    ((hf.continuousOn ζ hζ).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨k,hz'⟩))

end Ribbon

section
omit [Sound]
variable {w : ThermalScale ι} {X : ThermalReg w}

/-- Doors at menu points given by holomorphic matrices on the disk.
Require neither invertibility nor cost bounds elsewhere. -/
def HolGate (g : Menu w.U → (X ⇝ X)) : Prop :=
  ∃ f : ∀ i, ℂ → Matrix (X i) (X i) ℂ,
    (∀ i j k, DiffContOnCl ℂ (fun z => f i z j k) (ball 0 1)) ∧
    ∀ m, ∀ᶠ i in w.U, (g m).mat i = f i (m.arg i)

theorem HolGate.const (g : X ⇝ X) : HolGate (fun _ => g) :=
  ⟨fun i _ => g.mat i, fun _ _ _ => diffContOnCl_const,
    fun _ => Eventually.of_forall fun _ => rfl⟩

theorem HolGate.par_id {g : Menu w.U → (X ⇝ X)} (hg : HolGate g) (Y : ThermalReg w) :
    HolGate (fun m => g m ⨷ (idG : Y ⇝ Y)) := by
  obtain ⟨f,hf,e⟩ := hg
  exact ⟨fun i z => f i z ⊗ₖ 1, fun _ _ _ => (hf _ _ _).smul diffContOnCl_const,
    fun m => (e m).mono fun i hi => by rw [MatrixIso.mat_par, MatrixIso.mat_idG, hi]⟩

theorem HolGate.of_eventually {g : Menu w.U → (X ⇝ X)} {f : ∀ i, ℂ → Matrix (X i) (X i) ℂ}
    (hf : ∀ᶠ i in w.U, ContinuousOn (f i) 𝔻 ∧ AnalyticOnNhd ℂ (f i) (ball 0 1))
    (h : ∀ m, ∀ᶠ i in w.U, (g m).mat i = f i (m.arg i)) :
    HolGate g := by
  classical
  have k : ∀ᶠ i in w.U, DiffContOnCl ℂ (f i) (ball 0 1) :=
    hf.mono fun _ hi => .mk_ball hi.2.differentiableOn hi.1
  refine ⟨fun i => if DiffContOnCl ℂ (f i) (ball 0 1) then f i else fun _ => 0,
    fun i j l => ?_, fun m => ?_⟩
  · dsimp only; split
    · rename_i hi
      exact (Matrix.entryLinearMap ℂ ℂ j l).toContinuousLinearMap.differentiable
        |>.comp_diffContOnCl hi
    · exact diffContOnCl_const
  · filter_upwards [k,h m] with i hi e
    rw [ite_eq_left hi, e]

end

/-- Volume transfer for menu data given by a holomorphic output.
We require full rank throughout, but identity as a cell only on the menu. -/
theorem subm_vol (s : Menu W.U → Cell W A)
    (x : Cell W B) {M : ∀ i, ℂ → Matrix (A i) (B i) ℂ}
    (hd : ∀ i j k, DiffContOnCl ℂ (fun z => M i z j k) (ball 0 1))
    (hs : ∀ i z, ‖z‖ ≤ 1 → Surj (M i z))
    (p : ∀ m, Pushes x (s m) (fun i => M i (m.arg i))) :
    Subm (fun m => vol (s m)) := by
  obtain ⟨f,hf,h⟩ := exists_subharmonicLimit_trim (fun _ => one_pos)
    (x.val.rescale (p mid).peer.fits) A hd hs
  refine Subm.of_subharmonicLimit hf (fun m => OAI.Analysis.trim_tendsto_iff.mp ?_)
  rw [h _ m.norm_le, (p m).push, ← Cell.liftH_vol, liftH_ht]

/-- Volume comparison when acting by a holomorphic gate and adjoining to
another ribbon. The joined output matrix always has full rank, even if the
gate matrix is singular off the menu. -/
theorem Ribbon.subm_join [HasCellAction]
    {s t : (ι → ℂ) → Cell W A} (hs : Ribbon s) (ht : Ribbon t)
    {g : Menu W.U → (A ⇝ A)} (hg : HolGate (X := A) g) :
    Subm (fun m => vol (run (g m) (s m.arg) ⊔ t m.arg)) := by
  obtain ⟨X,x,M,hM,p⟩ := hs
  obtain ⟨Y,y,N,hN,q⟩ := ht
  obtain ⟨f,hf,e⟩ := hg
  have hpeer := (p 0 (by simp)).peer.trans (q 0 (by simp)).peer.symm
  let L i z := Matrix.fromCols (f i z * M i z) (N i z)
  have sur i z (hz : ‖z‖ ≤ 1) : Surj (L i z) := by
    obtain ⟨R,hR⟩ := ((q (fun _ => z) (fun _ => hz)).surj i).right
    refine Surj.of_right (N := Matrix.fromRows 0 R) ?_
    rw [Matrix.fromCols_mul_fromRows, hR, Matrix.mul_zero, zero_add]
  refine subm_vol _ (x.plus y hpeer) ?_ sur (fun m => ?_)
  · rintro i j (k|k)
    · exact diff_mul (hf i)
        (fun _ _ => (hM i _ _).differentiableOn.diffContOnCl_ball Set.Subset.rfl) j k
    · exact (hN i j k).differentiableOn.diffContOnCl_ball Set.Subset.rfl
  · exact (((p _ m.norm_le).trans (Cell.pushes_run (g m) _)).cols (q _ m.norm_le)).congr'
      (fun i => sur _ _ (m.norm_le i))
      ((e m).mono fun i hi => by simp only [hi, L])

/-! ## Permuting pads -/

section
omit [Sound]
variable {w : ThermalScale ι}

theorem boundedSurj_perm (X Y : ThermalReg w) (e : ∀ i, X i ≃ Y i) :
    BoundedSurj w X Y (MatrixIso.perm (X := X) (Y := Y) e).mat 0 := by
  let g : X ⇝ Y := MatrixIso.perm e
  refine ⟨g.peer, Fare.of_bound ?_, g.back, g.forward, Fare.of_bound ?_⟩ <;>
    exact Eventually.of_forall fun i => by rw [zero_div, Real.exp_zero]; exact Equiv.norm_pmat_le _

theorem boundedSurj_swap (X Y : ThermalReg w) :
    BoundedSurj w (X ◇ Y).toReg (Y ◇ X).toReg (swapG : X ◇ Y ⇝ _).mat 0 :=
  boundedSurj_perm ..

theorem boundedSurj_assoc (X Y Z : ThermalReg w) :
    BoundedSurj w ((X ◇ Y) ◇ Z).toReg (X ◇ (Y ◇ Z)).toReg
      (assocG : (X ◇ Y) ◇ Z ⇝ _).mat 0 :=
  boundedSurj_perm ..

end

namespace Pad

def gate [HasCellAction] (S : Pad W A) (g : A ⇝ B) {r : ℝ}
    (h : BoundedSurj W.thermalScale A B g.mat r) :
    Pad W B where
  val z := run g (S z)
  src := S.src
  x := S.x
  mat i z := g.mat i * S.mat i z
  hol i j k z hz := analyticAt_matrix_mul (fun _ => g.mat i) (S.mat i)
    (fun _ _ => analyticAt_const) (fun _ _ => S.hol i _ _ z hz) j k
  cost := S.cost + r
  boundedSurj _ hz := (S.boundedSurj _ hz).trans h
  pushes _ hz := (S.pushes _ hz).trans (Cell.pushes_run ..)

end Pad
end OAI.NumberTheory.Transcendence.Schanuel.Disk
