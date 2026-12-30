/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/EllipticReturn/Lifting.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Analysis.Matrix.Normed
public import Azurite.Theory.Schanuel.Schanuel.EllipticReturn.Deck
public import Azurite.Theory.Schanuel.Schanuel.DiskReturn.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

set_option linter.all false -- as in the upstream build

section

/-!
# Discriminant estimates for elliptic returns

The modular discriminant multiplied by (τ + i)¹² gives a nonvanishing
holomorphic function for the return estimates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
namespace Travel

open UpperHalfPlane MatrixGroups Set Filter Metric Real
open scoped Topology

local notation "SL" => SL(2, ℤ)

/-- Sup of absolute values of entries. -/
def size (g : SL) : ℝ := ‖fun i j => g i j‖

lemma entry_le (g : SL) (i j : Fin 2) : ‖g i j‖ ≤ size g :=
  Matrix.norm_entry_le_entrywise_sup_norm g.val

lemma size_le {g : SL} {r : ℝ} (h : ∀ i j, ‖g i j‖ ≤ r) : size g ≤ r :=
  (pi_norm_le_iff_of_nonempty _).mpr fun i => (pi_norm_le_iff_of_nonempty _).mpr (h i)

lemma one_le_size (g : SL) : 1 ≤ size g := by
  obtain ⟨i, j, h⟩ : ∃ i j, g i j ≠ 0 := by
    by_contra! h
    have h0 : g.val = 0 := Matrix.ext h
    have h1 := g.property
    simp [h0] at h1
  apply le_trans _ (entry_le g i j)
  rw [Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs h

lemma size_pos (g : SL) : 0 < size g := one_pos.trans_le (one_le_size g)

lemma size_mul (g h : SL) : size (g * h) ≤ 2 * (size g * size h) := by
  apply size_le
  intro i j
  change ‖∑ k, g i k * h k j‖ ≤ _
  calc
    _ ≤ ∑ _k : Fin 2, size g * size h := norm_sum_le_of_le _ fun k _ =>
      norm_mul_le_of_le (entry_le g i k) (entry_le h k j)
    _ = _ := by simp

/-- Generous strip containing both the fundamental domain and thickened Kites. -/
def strip : Set ℍ := {τ | |τ.re| ≤ 5 ∧ 1/2 ≤ τ.im}

lemma compact_strip (R : ℝ) : IsCompact (strip ∩ {τ | τ.im ≤ R}) := by
  rw [isEmbedding_coe.isCompact_iff]
  convert (isCompact_Icc (a := (-5 : ℝ)) (b := 5)).reProdIm
    (isCompact_Icc (a := (1/2 : ℝ)) (b := R)) using 1
  ext z
  rw [Complex.mem_reProdIm, mem_Icc, ← abs_le]
  constructor
  · rintro ⟨τ, ⟨⟨h1,h2⟩,h3⟩, rfl⟩
    exact ⟨h1,h2,h3⟩
  · rintro ⟨h1,h2,h3⟩
    exact ⟨⟨z, lt_of_lt_of_le (by norm_num) h2⟩, ⟨⟨h1,h2⟩,h3⟩, rfl⟩

private lemma row_bound {τ : ℍ} (hτ : τ ∈ strip) (a b : ℤ) {r : ℝ}
    (hr : ‖a * (τ : ℂ) + b‖ ≤ r) :
    ‖a‖ ≤ 11*r ∧ ‖b‖ ≤ 11*r := by
  have rn : 0 ≤ r := (norm_nonneg _).trans hr
  have him := (Complex.abs_im_le_norm _).trans hr
  have hre := (Complex.abs_re_le_norm _).trans hr
  simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
    Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, sub_zero, coe_re, coe_im] at him hre
  rw [abs_mul, abs_of_pos τ.im_pos] at him
  rw [Int.norm_eq_abs, Int.norm_eq_abs]
  have ha : |(a : ℝ)| ≤ 2*r := by
    linarith only [him, mul_le_mul_of_nonneg_left hτ.2 (abs_nonneg (a : ℝ))]
  refine ⟨ha.trans (by linarith only [rn]), ?_⟩
  have hb : |a * τ.re| ≤ 2*r * 5 := by
    rw [abs_mul]
    exact mul_le_mul ha hτ.1 (abs_nonneg _) (by positivity)
  rw [abs_le] at hb hre ⊢
  constructor <;> linarith only [hb,hre]

lemma one_le_add_I_norm (τ : ℍ) : 1 ≤ ‖(τ : ℂ) + Complex.I‖ := by
  apply le_trans _ (Complex.im_le_norm _)
  rw [Complex.add_im, Complex.I_im, coe_im]
  exact le_add_of_nonneg_left τ.im_pos.le

lemma add_I_ne (τ : ℍ) : (τ : ℂ) + Complex.I ≠ 0 :=
  norm_pos_iff.mp (one_pos.trans_le (one_le_add_I_norm τ))

private lemma denom_size (g : SL) {τ : ℍ} (hτ : τ ∈ strip) :
    size g ≤ 22 * (‖denom g τ‖ * ‖↑(g • τ) + Complex.I‖) := by
  have hg : ((g • τ : ℍ) : ℂ) = num g τ / denom g τ :=
    coe_smul_of_det_pos (by simp) _
  let D := ‖denom g τ‖
  let R := ‖↑(g • τ : ℍ) + Complex.I‖
  have R1 : 1 ≤ R := one_le_add_I_norm _
  have dh : ‖denom g τ‖ ≤ 2 * (D * R) := by
    rw [mul_left_comm]
    exact le_mul_of_one_le_right (norm_nonneg _) (by linarith only [R1])

  have nh : ‖num g τ‖ ≤ 2 * (D * R) := by
    rw [← (eq_div_iff (denom_ne_zero _ τ)).mp hg, norm_mul, mul_comm, mul_left_comm 2]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← add_sub_cancel_right ((g • τ : ℍ) : ℂ) Complex.I]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_I, two_mul]
    exact add_le_add le_rfl R1
  have d := row_bound hτ (g 1 0) (g 1 1) (r := 2 * (D * R)) (by simpa [denom] using dh)
  have n := row_bound hτ (g 0 0) (g 0 1) (r := 2 * (D * R)) (by simpa [num] using nh)
  rw [show (22:ℝ) = 11 * 2 by norm_num, mul_assoc]
  apply size_le
  intro i j
  fin_cases i <;> fin_cases j
  · exact n.1
  · exact n.2
  · exact d.1
  · exact d.2

private lemma delta_smul (g : SL) (τ : ℍ) :
    ModularForm.discriminant (g • τ) = denom g τ ^ 12 * ModularForm.discriminant τ := by
  have h := SlashInvariantForm.slash_action_eqn' CuspForm.discriminant
    (Γ := 𝒮ℒ) (γ := (g : GL (Fin 2) ℝ)) ⟨g, rfl⟩ τ
  rw [zpow_ofNat] at h
  exact h

local notation "Δ" => ModularForm.discriminant

lemma delta_hol : AnalyticOnNhd ℂ (Δ ∘ ofComplex) upperHalfPlaneSet :=
  (UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo').analyticOnNhd isOpen_upperHalfPlaneSet

lemma delta_cont : Continuous Δ :=
  CuspForm.discriminant.holo'.continuous

lemma delta_pos (τ : ℍ) : 0 < ‖Δ τ‖ := norm_pos_iff.mpr (ModularForm.discriminant_ne_zero τ)

private lemma delta_cost :
    ∃ C : ℝ, ∀ τ ∈ strip, -2 * π * τ.im ≤ C + log ‖Δ τ‖ := by
  obtain ⟨c, hc, h⟩ := ModularForm.exp_isBigO_discriminant.exists_pos
  obtain ⟨R, hR⟩ := (atImInfty_mem _).mp h.bound
  have cont : Continuous fun τ : ℍ => -2 * π * τ.im - log ‖Δ τ‖ :=
    (continuous_const.mul continuous_im).sub (delta_cont.norm.log fun τ => (delta_pos τ).ne')
  obtain ⟨B, hB⟩ := (compact_strip R).bddAbove_image cont.continuousOn
  refine ⟨max (log c) B, fun τ hτ => ?_⟩
  rcases le_total R τ.im with hrt | htr
  · have h : ‖exp (-2 * π * τ.im)‖ ≤ c * ‖Δ τ‖ := hR τ hrt
    rw [Real.norm_of_nonneg (exp_pos _).le] at h
    have l := log_le_log (exp_pos _) h
    rw [log_exp, log_mul hc.ne' (delta_pos τ).ne'] at l
    exact l.trans (add_le_add (le_max_left _ _) le_rfl)
  · apply sub_le_iff_le_add.mp
    exact le_max_of_le_right (hB (mem_image_of_mem _ ⟨hτ, htr⟩))

/-- The Delta factor in the return potential. -/
def scaledDelta (τ : ℍ) : ℂ := Δ τ * ((τ : ℂ) + Complex.I)^12

lemma scaledDelta_ne_zero (τ : ℍ) : scaledDelta τ ≠ 0 :=
  mul_ne_zero (ModularForm.discriminant_ne_zero τ) (pow_ne_zero _ (add_I_ne _))

lemma continuous_scaledDelta : Continuous scaledDelta :=
  delta_cont.mul ((continuous_coe.add continuous_const).pow 12)

lemma analytic_scaledDelta : AnalyticOnNhd ℂ (scaledDelta ∘ ofComplex) upperHalfPlaneSet := by
  refine (delta_hol.mul ((analyticOnNhd_id.add (analyticOnNhd_const (v := Complex.I))).pow 12)).congr
    isOpen_upperHalfPlaneSet ?_
  intro z hz
  simp [Function.comp, scaledDelta, ofComplex_apply_of_im_pos hz]

/-- The scaled discriminant bounds the logarithmic size of a deck transformation in terms of cusp height. -/
lemma scaledDelta_bound :
    ∃ C : ℝ, ∀ (g : SL) (τ), τ ∈ strip →
      log (size g) ≤ log ‖scaledDelta (g • τ)‖ + 2*π * τ.im + C := by
  obtain ⟨C, hC⟩ := delta_cost
  refine ⟨C + 12 * log 22, fun g τ hτ => ?_⟩
  have cost := hC τ hτ
  have hd := log_le_log (size_pos g) (denom_size g hτ)
  have hd0 : ‖denom g τ‖ ≠ 0 := norm_ne_zero_iff.mpr (denom_ne_zero _ _)
  have ht0 := norm_ne_zero_iff.mpr (add_I_ne (g • τ))
  rw [log_mul (by norm_num) (mul_ne_zero hd0 ht0), log_mul hd0 ht0] at hd

  rw [scaledDelta, delta_smul, norm_mul, norm_mul, norm_pow, norm_pow,
      log_mul (mul_ne_zero (pow_ne_zero _ hd0) (delta_pos _).ne') (pow_ne_zero _ ht0),
      log_mul (pow_ne_zero _ hd0) (delta_pos _).ne', log_pow, log_pow, Nat.cast_ofNat]
  linarith only [log_nonneg (one_le_size g), hd, cost]

def inner : Set ℍ := {v | |v.re| < 5 ∧ 1/2 < v.im}

lemma inner_sub : inner ⊆ strip := fun _ h => ⟨h.1.le, h.2.le⟩

lemma isOpen_inner : IsOpen inner :=
  (isOpen_lt continuous_re.abs continuous_const).inter
    (isOpen_lt continuous_const continuous_im)

lemma reduce (τ : ℍ) : ∃ (g : SL), ∃ v ∈ inner, τ = g • v := by
  obtain ⟨g,hg⟩ := ModularGroup.exists_smul_mem_fd τ
  refine ⟨g⁻¹,g • τ,⟨lt_of_le_of_lt hg.2 (by norm_num),?_⟩,(inv_smul_smul g τ).symm⟩
  by_contra! h
  have := pow_le_pow_left₀ (im_pos _).le h 2
  linarith only [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hg,this]

lemma cont_act (g : SL) : Continuous (fun τ : ℍ => g • τ) :=
  continuous_const_smul (g : GL (Fin 2) ℝ)

lemma cosets (Γ : Subgroup SL) [Γ.FiniteIndex] :
    ∃ s : Set SL, s.Finite ∧ ∀ g : SL, ∃ d ∈ s, g * d ∈ Γ := by
  refine ⟨range (fun q : SL ⧸ Γ => q.out),finite_range _,fun g => ?_⟩
  let q : SL ⧸ Γ := (g⁻¹ : SL)
  refine ⟨q.out,mem_range_self q,?_⟩
  rw [← inv_inv g]
  exact QuotientGroup.eq.mp (QuotientGroup.out_eq' q).symm

end Travel
end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
end
end

end

/-! Constructing elliptic return disks with tile bounds. -/

@[expose] public section
noncomputable section
open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
namespace Travel

open UpperHalfPlane MatrixGroups Set Filter Metric Real
open scoped Topology

private lemma inv_eps {s D : Set ℂ} {f : ℂ → ℂ}
    (hs : IsCompact s) (hD : IsOpen D) (hsD : s ⊆ D)
    (hf : ∀ x ∈ s, ∃ d ≠ 0, HasStrictDerivAt f d x) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ y ∈ s, 0 < ε → ∀ w : ℂ, dist w (f y) ≤ ε^2 →
      ∃ z ∈ D, f z = w ∧ dist z y < ε := by
  apply hs.eventually_forall_of_forall_eventually
  intro x hx
  obtain ⟨d,hd,h⟩ := hf x hx
  let g := HasStrictDerivAt.localInverse f d x h hd
  obtain ⟨K,U,hU,hK⟩ := (h.to_localInverse hd).hasStrictFDerivAt.exists_lipschitzOnWith
  have e : g (f x) = x := (h.eventually_left_inverse hd).self_of_nhds
  have gm : ∀ᶠ v in 𝓝 (f x), g v ∈ D :=
    (hK.continuousOn.continuousAt hU).eventually (hD.mem_nhds (show g (f x) ∈ D by rw [e]; exact hsD hx))
  obtain ⟨r,hr,wr⟩ := Metric.mem_nhds_iff.mp
    ((gm.and (h.eventually_right_inverse hd)).and (eventually_mem_set.mpr hU))
  have ty : Tendsto Prod.snd (𝓝 ((0:ℝ),x)) (𝓝 x) := continuous_snd.continuousAt
  have cf := h.hasDerivAt.continuousAt
  have ev : ∀ᶠ p : ℝ × ℂ in 𝓝 (0,x), p.1^2 + dist (f p.2) (f x) < r :=
    ((continuousAt_fst.pow _).add
      ((cf.comp continuousAt_snd).dist continuousAt_const)).eventually
        (gt_mem_nhds (by simpa using hr))
  filter_upwards [ev,ty.eventually (h.eventually_left_inverse hd),
    (cf.tendsto.comp ty).eventually (eventually_mem_set.mpr hU),
    (continuousAt_fst.tendsto.const_mul (K : ℝ)).eventually (gt_mem_nhds (show _ < 1 by simp))]
    with p hp pe pu pk hε w hw
  have bd := (dist_triangle w (f p.2) (f x)).trans_lt
    ((add_le_add hw le_rfl).trans_lt hp)
  obtain ⟨⟨m,b⟩,u⟩ := wr bd
  refine ⟨g w,m,b,?_⟩
  calc
    dist _ _ = dist (g w) (g (f p.2)) := congrArg _ pe.symm
    _ ≤ _ := hK.dist_le_mul w u _ pu
    _ ≤ _ := mul_le_mul_of_nonneg_left hw K.coe_nonneg
    _ < p.1 := by rw [sq, ← mul_assoc]; exact mul_lt_of_lt_one_left hε pk

open DiskReturn

local notation "SL" => SL(2, ℤ)

/-- Open enlargement of CompactRegion, relatively compact in tile interior except
that its closure may touch the tile boundary. -/
def apron : Set ℍ := inner ∩ {v | v.im < 5}

lemma apron_compact_sup : apron ⊆ strip ∩ {v | v.im ≤ 5} :=
  fun v hv => ⟨inner_sub hv.1, show v.im ≤ 5 from le_of_lt hv.2⟩

lemma region_mem (b : CompactRegion) : b.val ∈ apron :=
  ⟨⟨((Complex.abs_re_le_norm _).trans b.prop.1).trans_lt (by norm_num),
    lt_of_lt_of_le (by norm_num) b.prop.2⟩,
    ((Complex.im_le_norm _).trans b.prop.1).trans_lt (by norm_num)⟩

def CanLift (l : ℍ → ℂ) (H : ℝ) : Prop :=
  ∀ (b : CompactRegion) (w : ℂ), ‖w - l b‖ ≤ exp (-2*H) →
    ∃ v ∈ apron, l v = w ∧ ‖(v:ℂ) - (b.val:ℂ)‖ < exp (-H)

variable {l : ℍ → ℂ}

lemma lambda_an (h : Lambda l) :
    AnalyticOnNhd ℂ (l ∘ ofComplex) upperHalfPlaneSet :=
  h.hol.analyticOnNhd isOpen_upperHalfPlaneSet

lemma ev_canLift (h : Lambda l) : ∀ᶠ H in atTop, CanLift l H := by
  have hs := isCompact_region.image continuous_coe
  have ho := isOpenEmbedding_coe.isOpenMap apron
    (isOpen_inner.inter (isOpen_lt continuous_im continuous_const))
  have inv := inv_eps (f := l ∘ ofComplex) hs ho
    (image_mono (fun b hb => region_mem ⟨b,hb⟩))
    (by rintro _ ⟨x,-,rfl⟩
        exact ⟨_,h.der_ne x,(lambda_an h _ x.im_pos).hasStrictDerivAt⟩)
  filter_upwards [tendsto_exp_neg_atTop_nhds_zero.eventually inv] with H hH
  intro b w hw
  have bound : dist w ((l ∘ ofComplex) (b.val : ℂ)) ≤ exp (-H)^2 := by
    rwa [dist_eq_norm,Function.comp_apply,ofComplex_apply,
         ← exp_natCast_mul, Nat.cast_ofNat, mul_neg, ← neg_mul]
  obtain ⟨_,⟨v,hv,rfl⟩,e,hv'⟩ := hH _ (mem_image_of_mem _ b.prop) (exp_pos _) w bound
  rw [Function.comp_apply,ofComplex_apply] at e
  rw [dist_eq_norm] at hv'
  exact ⟨v,hv,e,hv'⟩

private def pair : Bool → ℂ
  | false => 0
  | true => 1

local notation "𝔻" => closedBall (0:ℂ) 1
local notation "𝔻ₒ" => ball (0:ℂ) 1

private lemma unwrap (h : Lambda l) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f 𝔻)
    (hm : ∀ z ∈ 𝔻, f z ≠ 0 ∧ f z ≠ 1)
    (v : ℍ) (e : l v = f 0) :
    ∃ u : ℂ → ℍ,
      ContinuousOn u 𝔻 ∧
      AnalyticOnNhd ℂ (fun z => (u z : ℂ)) 𝔻ₒ ∧
      u 0 = v ∧ ∀ z ∈ 𝔻, l (u z) = f z := by
  let S : Set ℂ := {z | z ≠ 0 ∧ z ≠ 1}
  let F : C(𝔻,S) := ⟨fun z => ⟨f z,hm z z.prop⟩,
    hf.continuousOn.domRestrict.subtype_mk _⟩
  have cov := (h.qcov S (fun _ => Iff.rfl)).isCoveringMap _ _
  have z0 : (0:ℂ) ∈ 𝔻 := mem_closedBall_self zero_le_one
  have := (convex_closedBall ..).contractibleSpace ⟨_,z0⟩
  have := (convex_closedBall (0:ℂ) 1).locallyPathConnectedSpace ℂ
  obtain ⟨U,⟨ue,ul⟩,-⟩ := cov.existsUnique_continuousMap_lifts F ⟨0,z0⟩ v (Subtype.ext e)
  let u := Function.extend Subtype.val U (fun _ => v)
  have ueq (z : 𝔻) : u z = U z := Subtype.val_injective.extend_apply _ _ _
  have lift (z : ℂ) (hz : z ∈ 𝔻) : l (u z) = f z := by
    show l (u (⟨z,hz⟩ : 𝔻)) = _
    rw [ueq]
    exact congrArg Subtype.val (congrFun ul ⟨z,hz⟩)
  have cont : ContinuousOn u 𝔻 := continuousOn_iff_continuous_domRestrict.mpr
    (U.continuous.congr (fun z => (ueq z).symm))
  refine ⟨u,cont,?_,(ueq _).trans ue,lift⟩
  refine DifferentiableOn.analyticOnNhd ?_ isOpen_ball
  intro z hz
  have D := mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
  have cu : ContinuousAt (fun w => (u w : ℂ)) z :=
    continuous_coe.continuousAt.comp (cont.continuousAt D)
  refine (HasDerivAt.of_comp_left cu
    (lambda_an h _ (u z).im_pos).differentiableAt.hasDerivAt
    (hf _ (ball_subset_closedBall hz)).differentiableAt.hasDerivAt
    (h.der_ne _) ?_).differentiableAt.differentiableWithinAt
  filter_upwards [D] with w hw
  simpa using lift w hw

def weight (τ : ℍ) : ℝ := log ‖scaledDelta τ‖

lemma continuous_weight : Continuous weight :=
  continuous_scaledDelta.norm.log (fun τ => norm_ne_zero_iff.mpr (scaledDelta_ne_zero τ))

private lemma ev_start (h : Lambda l) :
    ∀ᶠ H in atTop, ∀ v ∈ apron,
      weight v ≤ H ∧ Clear pair H (l v) ∧ ∀ a : CompactRegion, dist (l v) (l a) ≤ exp H := by
  let K := strip ∩ {τ | τ.im ≤ 5}
  have hc : IsCompact K := compact_strip _
  have distpos (i : Bool) (τ : ℍ) : 0 < dist (l τ) (pair i) :=
    dist_pos.mpr (by cases i; exact h.ne_zero _; exact h.ne_one _)
  have edist : ∀ᶠ H : ℝ in atTop, ∀ i : Bool, ∀ v ∈ apron,
      |log (dist (l v) (pair i))| ≤ H := by
    rw [eventually_all]
    intro i
    obtain ⟨C,hC⟩ := hc.bddAbove_image
      (((h.continuous.dist continuous_const).log
        (fun τ => (distpos i τ).ne')).abs.continuousOn)
    filter_upwards [eventually_ge_atTop C] with H hH
    exact fun v hv => le_trans (hC (mem_image_of_mem _ (apron_compact_sup hv))) hH
  obtain ⟨C,hC⟩ := hc.bddAbove_image continuous_weight.continuousOn
  obtain ⟨R,hR⟩ := (hc.prod hc).bddAbove_image
    ((h.continuous.comp continuous_fst).dist
      (h.continuous.comp continuous_snd)).continuousOn
  filter_upwards [edist,eventually_ge_atTop C,tendsto_exp_atTop.eventually (eventually_ge_atTop R)]
    with H hd ch rh
  intro v hv
  have vk := apron_compact_sup hv
  refine ⟨le_trans (hC (mem_image_of_mem _ vk)) ch, ?_, ?_⟩
  · intro i
    obtain ⟨lo,hi⟩ := abs_le.mp (hd i v hv)
    exact ⟨(le_log_iff_exp_le (distpos ..)).mp lo, (log_le_iff_le_exp (distpos ..)).mp hi⟩
  · intro a
    exact le_trans (hR ⟨(v,a.val),⟨vk,apron_compact_sup (region_mem _)⟩,rfl⟩) rh

private lemma clear_log {r : ℝ} {z : ℂ} (h : Clear pair r z) :
    log (high z) ≤ r := by
  have h0 := h false
  have h1 := h true
  rw [pair, dist_zero_right, exp_neg] at h0
  rw [pair, dist_eq_norm, exp_neg] at h1
  have zp : 0 < ‖z‖ := (inv_pos.mpr (exp_pos _)).trans_le h0.1
  apply (log_le_iff_le_exp (zp.trans_le (le_max_left _ _))).mpr
  exact max_le h0.2 (max_le (inv_le_of_inv_le₀ (exp_pos _) h0.1)
                             (inv_le_of_inv_le₀ (exp_pos _) h1.1))

private lemma cusp_uniform (h : Lambda l) (B : ℝ) :
    ∃ K ≥ 1, ∀ H ≥ 1, ∀ g : SL, ∀ v ∈ inner,
      Clear pair (B*H) (l (g • v)) → v.im ≤ K * H := by
  obtain ⟨s,fs,cos⟩ := cosets Deck
  have ev : ∀ᶠ K in atTop, ∀ d ∈ s, ∀ H ≥ 1, ∀ v ∈ inner,
      Clear pair (B*H) (l (d⁻¹ • v)) → v.im ≤ K * H := by
    rw [eventually_all_finite fs]
    intro d _
    obtain ⟨a,apos,C,bound⟩ := h.cusp d⁻¹
    filter_upwards [eventually_ge_atTop ((B + |C|) / a)] with K hk
    intro H hH v hv hc
    calc
      v.im ≤ (B*H + |C|) / a := by
        rw [le_div_iff₀ apos,mul_comm]
        exact (bound v hv.2.le).trans (add_le_add (clear_log hc) (le_abs_self _))
      _ ≤ ((B + |C|) / a) * H := by
        rw [div_mul_eq_mul_div, add_mul]
        gcongr
        exact le_mul_of_one_le_right (abs_nonneg _) hH
      _ ≤ K * H := mul_le_mul_of_nonneg_right hk (zero_le_one.trans hH)
  obtain ⟨K,bound,k1⟩ := (ev.and (eventually_ge_atTop _)).exists
  refine ⟨K,k1,fun H hH g v hv hc => ?_⟩
  obtain ⟨d,hd,m⟩ := cos g
  apply bound _ hd _ hH _ hv
  rw [← h.invar ⟨_,m⟩]
  change Clear _ _ (l ((g*d) • _))
  rwa [mul_smul,smul_inv_smul]

def Affordable (r : ℝ) (τ : ℍ) : Prop :=
  ∀ (g : SL) (v), v ∈ inner → τ = g • v → log (size g) + v.im ≤ r

lemma Affordable.mono {r r' : ℝ} {τ : ℍ} (h : Affordable r τ) (le : r ≤ r') :
    Affordable r' τ :=
  fun g v hv e => (h g v hv e).trans le

lemma Affordable.nonneg {r : ℝ} {τ : ℍ} (h : Affordable r τ) : 0 ≤ r := by
  obtain ⟨g,v,hv,e⟩ := reduce τ
  exact le_trans (add_nonneg (log_nonneg (one_le_size _)) v.im_pos.le) (h g v hv e)

private lemma afford (h : Lambda l) (B : ℝ) :
    ∃ W ≥ 0, ∀ H ≥ 1, ∀ τ, Clear pair (B*H) (l τ) →
      Affordable (weight τ + W*H) τ := by
  obtain ⟨K,k1,cusp⟩ := cusp_uniform h B
  obtain ⟨C,cost⟩ := scaledDelta_bound
  have k0 := zero_le_one.trans k1
  refine ⟨(2*π+1)*K + |C|, by positivity, ?_⟩
  rintro H hH _ hc g v hv rfl
  have hi := mul_le_mul_of_nonneg_left (cusp _ hH g v hv hc)
    (show 0 ≤ 2*π+1 by positivity)
  have c := (le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg _) hH)
  unfold weight
  linarith only [hi,c,cost g v (inner_sub hv)]

lemma comp_upper {U : ℂ → ℍ} {s : Set ℂ}
    (hU : AnalyticOnNhd ℂ (fun z => (U z : ℂ)) s)
    {f : ℍ → ℂ} (hf : AnalyticOnNhd ℂ (f ∘ ofComplex) upperHalfPlaneSet) :
    AnalyticOnNhd ℂ (fun z => f (U z)) s := by
  simpa only [Function.comp_def,ofComplex_apply]
    using hf.comp hU (fun z _ => (U z).im_pos)

open InnerProductSpace in
private lemma harm {u : ℂ → ℍ} (hu : AnalyticOnNhd ℂ (fun z => (u z : ℂ)) 𝔻ₒ)
    (c d : ℝ) :
    HarmonicOnNhd (fun z => (weight (u z) + c) / d) (interior 𝔻) := by
  rw [interior_closedBall _ one_ne_zero]
  intro z hz
  have hw := (comp_upper hu analytic_scaledDelta z hz).harmonicAt_log_norm (scaledDelta_ne_zero _)
  simp only [div_eq_inv_mul]
  exact (hw.add (harmonicAt_const c)).const_smul (c := d⁻¹)

lemma circle_mem (z : Circle) : (z:ℂ) ∈ 𝔻 := sphere_subset_closedBall z.2

structure Disk (l : ℍ → ℂ) (H budget ε : ℝ) (a : CompactRegion) (v : ℍ) where
  τ : ℂ → ℍ
  hol : AnalyticOnNhd ℂ (fun z => (τ z : ℂ)) 𝔻
  center : τ 0 = v
  avoid (z : ℂ) (hz : z ∈ 𝔻) : exp (-5*H) ≤ ‖l (τ z) - l a‖
  bound (z : Circle) : Affordable budget (τ z)
  q : C(Circle, ℝ)
  nonneg (z : Circle) : 0 ≤ q z
  mean : (∫ z, q z ∂circleMeasure) < ε
  hit (z : Circle) (hz : q z < 1) : ‖l (τ z) - l a‖ ≤ exp (-4*H)

private lemma cut (well : StoppingDisks) (h : Lambda l)
    {H B W R ε : ℝ} (hH : 1 ≤ H) (hR : 0 < R)
    (ratio : (1 + W) / R < min 1 (ε/2))
    (aff : ∀ τ, Clear pair (B*H) (l τ) → Affordable (weight τ + W*H) τ)
    (a : CompactRegion) (v : ℍ) (low : weight v ≤ H)
    (sep : exp (-3*H) ≤ ‖l v - l a‖)
    {f : ℂ → ℂ} (hf : Returns pair H B (ε/2) (l v) (l a) f) :
    Nonempty (Disk l H (R*H) ε a v) := by
  obtain ⟨u,cu,hu,u0,lift⟩ := unwrap h hf.analytic
    (fun z hz => ⟨(hf.core z hz).ne false,(hf.core z hz).ne true⟩)
    v hf.center.symm
  have Hp : 0 < H := one_pos.trans_le hH
  have den := mul_pos hR Hp
  let V (z : ℂ) := (weight (u z) + W*H) / (R*H)
  have small : V 0 < min 1 (ε/2) := by
    refine lt_of_le_of_lt ?_ ratio
    rw [← mul_div_mul_right _ _ Hp.ne']
    unfold V
    rw [u0,add_mul,one_mul]
    gcongr
  have cv : ContinuousOn V 𝔻 :=
    ((continuous_weight.comp_continuousOn cu).add continuousOn_const).div_const _
  have psh := Subharmonic.harmonic cv.neg (harm hu (W*H) (R*H)).neg
  have cost (z) (hz : z ∈ 𝔻) : Affordable (weight (u z) + W*H) (u z) :=
    aff _ (by rw [lift z hz]; exact hf.core z hz)
  obtain ⟨g,hg,g0,gm,cutoff,hfg⟩ := well.cut hf V cv
    (fun z hz => div_nonneg (cost z hz).nonneg den.le) (lt_min_iff.mp small).1
    (psh.mono fun _ hz => hz.1)
  have mem := gm.mono_right ball_subset_closedBall
  obtain ⟨q,qn,qi,qh⟩ := hfg.hit
  refine ⟨⟨fun z => u (g z), hu.comp hg gm, by rw [g0,u0],
    ?_, ?_, q,qn,qi.trans ?_, ?_⟩⟩
  · intro z hz
    rw [lift _ (mem hz), ← dist_eq_norm]
    apply le_trans _ (hfg.avoid z hz)
    rw [dist_eq_norm]
    exact le_min ((exp_le_exp.mpr (by linarith only [hH])).trans sep)
                 (exp_le_exp.mpr (by linarith only [hH]))
  · intro z
    have hz := circle_mem z
    exact (cost _ (mem hz)).mono ((div_lt_one den).mp (cutoff z hz)).le
  · linarith only [(lt_min_iff.mp small).2]
  · intro z hz
    rw [lift _ (mem (circle_mem z)), ← dist_eq_norm]
    exact le_trans (qh z hz).le (exp_le_exp.mpr (by linarith only [hH]))

lemma disks (well : StoppingDisks) (h : Lambda l) (ε : ℝ) (hε : 0 < ε) :
    ∃ R > (0:ℝ), ∀ᶠ H in atTop, ∀ (a : CompactRegion), ∀ v ∈ apron,
      exp (-3*H) ≤ ‖l v - l a‖ → Nonempty (Disk l H (R*H) ε a v) := by
  obtain ⟨B,-,base⟩ := well.base 1 le_rfl (ε/2) (by positivity)
  obtain ⟨W,-,aff⟩ := afford h B
  obtain ⟨R,hR,ratio⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun r : ℝ => (1+W) / r) atTop (𝓝 0)).eventually
      (gt_mem_nhds (show 0 < min 1 (ε/2) by positivity)))).exists
  refine ⟨R,hR,?_⟩
  filter_upwards [eventually_ge_atTop 1,ev_start h] with H hH start
  intro a v hv sep
  obtain ⟨low,hv,diam⟩ := start v hv
  obtain ⟨f,hf⟩ := base pair H hH (l v) (l a) (by rwa [one_mul]) (by rw [one_mul]; exact diam a)
  exact cut well h hH hR ratio (aff H hH) a v low sep hf

end Travel
end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
