/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22QuarterB
public import Azurite.Texts.DLMF.Chapter10.Section22HankelK
public import Azurite.Texts.DLMF.Chapter10.Section21ProdJ
public import Azurite.Texts.DLMF.Chapter10.Section14Paris

@[expose] public section

/-!
# The positive zeros of `J_ν`, `ν > −1`, and the radii `(k + ½ν + ¼)π`

`IsBesselZeroSeq ν j`: `j` enumerates the positive zeros of `J_ν` increasingly. It exists for `ν > −1`
(`exists_isBesselZeroSeq`); for `ν ≥ 0` it is `j_{ν,1}, j_{ν,2}, …` (`isBesselZeroSeq_besselJZero`).
On `|z| = fbRad ν k = (k + ½ν + ¼)π` in the first quadrant `|z^{1/2}J_ν(z)| ≥ ce^{ℑz}` (`exists_sJ_lower`),
and for large `n` one of these radii lies between consecutive zeros (`exists_fbRad_between`): two zeros
between consecutive radii would enclose a zero of `J_{ν+1}`, where `|sin ω| ≤ ½` contradicts
`|cos ω| ≤ ½` at the two zeros.
-/

open Complex Set Filter Topology
open scoped Real

namespace Azurite.DLMF

/-- `(k + ½ν + ¼)π`. -/
noncomputable def fbRad (ν : ℝ) (k : ℕ) : ℝ := (k + ν / 2 + 1 / 4) * π

theorem tendsto_fbRad (ν : ℝ) : Tendsto (fbRad ν) atTop atTop := by
  unfold fbRad
  refine Tendsto.atTop_mul_const Real.pi_pos ?_
  simp only [add_assoc]
  exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

theorem fbRad_succ (ν : ℝ) (k : ℕ) : fbRad ν (k + 1) = fbRad ν k + π := by
  unfold fbRad; push_cast; ring

theorem sJ0_eq_cos (ν z : ℂ) : sJ0 ν z = ((√(2 / π) : ℝ) : ℂ) * Complex.cos (hankelOmega ν z) := by
  rw [sJ0, sH0, sH0', Complex.cos, mul_comm (hankelOmega ν z) I, neg_mul,
    mul_comm (hankelOmega ν z) I]
  ring

theorem exists_sJ_lower (ν : ℝ) : ∃ (c : ℝ) (k₀ : ℕ), 0 < c ∧ ∀ k ≥ k₀, 0 < fbRad ν k ∧
    ∀ z ∈ quadI, ‖z‖ = fbRad ν k → c * Real.exp z.im ≤ ‖sJ ν z‖ := by
  obtain ⟨C, r, hC0, hr, h⟩ := exists_sJ_sH_asymp ν
  set s := √(2 / π) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((tendsto_fbRad ν).eventually_ge_atTop
    (max (max r 2) (C / (s / 5))))
  refine ⟨s / 5, k₀, by positivity, fun k hk => ?_⟩
  have h1 := hk₀ k hk
  have hr' : r ≤ fbRad ν k := (le_max_left _ _).trans ((le_max_left _ _).trans h1)
  have h2 : 2 ≤ fbRad ν k := (le_max_right _ _).trans ((le_max_left _ _).trans h1)
  have h3 : C / (s / 5) ≤ fbRad ν k := (le_max_right _ _).trans h1
  refine ⟨by linarith, fun z hz hzk => ?_⟩
  have hR0 : 0 < fbRad ν k := by linarith
  have h4 := (h z hz (by rw [hzk]; exact hr')).2.1
  have h5 := norm_cos_omega_ge ν (k : ℤ) (ζ := z) (by push_cast; exact h2) (by push_cast; exact hzk) hz.1
  rw [abs_of_nonneg hz.2.1] at h5
  have h6 : C / ‖z‖ ≤ s / 5 := by
    rw [hzk, div_le_iff₀ hR0]
    rw [div_le_iff₀ (by positivity)] at h3
    linarith
  have h7 : ‖sJ0 ν z‖ = s * ‖Complex.cos (hankelOmega ν z)‖ := by
    rw [sJ0_eq_cos, norm_mul, norm_real, Real.norm_of_nonneg hs0.le]
  have h8 := norm_sub_norm_le (sJ0 ν z) (sJ ν z)
  rw [norm_sub_rev] at h8
  have hE := Real.exp_pos z.im
  have h9 := mul_le_mul_of_nonneg_right h6 hE.le
  have h10 := mul_le_mul_of_nonneg_left h5 hs0.le
  linarith

/-- Real asymptotics. -/
theorem exists_jr_asymp (ν : ℝ) : ∃ C r : ℝ, 0 ≤ C ∧ 1 ≤ r ∧ ∀ s : ℝ, r ≤ s →
    |jr ν s - √(2 / π) * Real.cos (s - ν * π / 2 - π / 4)| ≤ C / s := by
  obtain ⟨C, r, hC0, hr, h⟩ := exists_sJ_sH_asymp ν
  refine ⟨C, r, hC0, hr, fun s hs => ?_⟩
  have hs0 : 0 < s := by linarith
  have hn : ‖(s : ℂ)‖ = s := by rw [norm_real, Real.norm_of_nonneg hs0.le]
  have h1 := (h s (ofReal_mem_quad hs0) (by rw [hn]; exact hs)).2.1
  rw [hn, ofReal_im, Real.exp_zero, mul_one, sJ_ofReal ν hs0, sJ0_eq_cos, hankelOmega] at h1
  have e : ((jr ν s : ℂ) - ((√(2 / π) : ℝ) : ℂ) * Complex.cos ((s : ℂ) - ν * π / 2 - π / 4)) =
      ((jr ν s - √(2 / π) * Real.cos (s - ν * π / 2 - π / 4) : ℝ) : ℂ) := by push_cast; ring
  rwa [e, norm_real, Real.norm_eq_abs] at h1

theorem jr_eq_zero_iff (ν : ℝ) {s : ℝ} (hs : 0 < s) : jr ν s = 0 ↔ besselJ ν s = 0 := by
  have h0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  rw [← ofReal_eq_zero, ← sJ_ofReal ν hs, sJ, mul_eq_zero, or_iff_right]
  rw [cpow_eq_zero_iff]; push Not; intro h; exact absurd h h0

/-- At large zeros `|cos ω| ≤ ½`. -/
theorem exists_cos_zero_le (ν : ℝ) : ∃ r : ℝ, 1 ≤ r ∧ ∀ s : ℝ, r ≤ s → besselJ ν s = 0 →
    |Real.cos (s - ν * π / 2 - π / 4)| ≤ 1 / 2 := by
  obtain ⟨C, r, hC0, hr, h⟩ := exists_jr_asymp ν
  have hs0 : 0 < √(2 / π) := Real.sqrt_pos.2 (by positivity)
  refine ⟨max r (C / (√(2 / π) / 2)), hr.trans (le_max_left _ _), fun s hs h0 => ?_⟩
  have hsr : r ≤ s := (le_max_left _ _).trans hs
  have hspos : 0 < s := by linarith
  have h1 := h s hsr
  rw [(jr_eq_zero_iff ν hspos).2 h0, zero_sub, abs_neg, abs_mul, abs_of_pos hs0] at h1
  have h2 : C / s ≤ √(2 / π) / 2 := by
    have := (le_max_right _ _).trans hs
    rw [div_le_iff₀ (by positivity)] at this
    rw [div_le_iff₀ hspos]; linarith
  have h3 : √(2 / π) * |Real.cos (s - ν * π / 2 - π / 4)| ≤ √(2 / π) * (1 / 2) := by linarith
  exact le_of_mul_le_mul_left h3 hs0

/-- Between zeros of `J_ν` there is one of `J_{ν+1}`. -/
theorem exists_zero_succ_between (ν : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b) (h1 : besselJ ν a = 0)
    (h2 : besselJ ν b = 0) : ∃ c ∈ Ioo a b, besselJ ((ν + 1 : ℝ) : ℂ) c = 0 := by
  have hd : ∀ z ∈ Icc a b, HasDerivAt (fun t => t ^ (-ν) * besselJR ν t)
      (-(z ^ (-ν) * besselJR (ν + 1) z)) z := fun z hz =>
    hasDerivAt_rpow_neg_mul_besselJR (ha.trans_le hz.1)
  obtain ⟨c, hc, h3⟩ := exists_hasDerivAt_eq_zero hab
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt) (by simp [besselJR, h1, h2])
    fun z hz => hd z (Ioo_subset_Icc_self hz)
  have hc0 : 0 < c := ha.trans hc.1
  refine ⟨c, hc, ?_⟩
  rw [neg_eq_zero, mul_eq_zero, or_iff_right (Real.rpow_pos_of_pos hc0 _).ne'] at h3
  rw [← besselJR_eq hc0, h3, ofReal_zero]

/-- For large `k` there is at most one zero between consecutive radii. -/
theorem exists_unique_zero (ν : ℝ) : ∃ k₀ : ℕ, ∀ k ≥ k₀, 0 < fbRad ν k ∧ ∀ a ∈ Ioo (fbRad ν k)
    (fbRad ν (k + 1)), ∀ b ∈ Ioo (fbRad ν k) (fbRad ν (k + 1)), besselJ ν a = 0 → besselJ ν b = 0 →
      ¬ a < b := by
  have hπ := Real.pi_pos
  obtain ⟨r, hr, h⟩ := exists_cos_zero_le ν
  obtain ⟨r', hr', h'⟩ := exists_cos_zero_le (ν + 1)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((tendsto_fbRad ν).eventually_ge_atTop (max r r'))
  refine ⟨k₀, fun k hk => ?_⟩
  have h1 := hk₀ k hk
  have hr1 : r ≤ fbRad ν k := (le_max_left _ _).trans h1
  have hr2 : r' ≤ fbRad ν k := (le_max_right _ _).trans h1
  refine ⟨by linarith, fun a ha b hb hJa hJb hab => ?_⟩
  obtain ⟨c, hc, hJc⟩ := exists_zero_succ_between ν (by linarith [ha.1]) hab hJa hJb
  -- the shift `s = y − ω₀ − (k + ½)π`
  set σ : ℝ → ℝ := fun y => y - fbRad ν k - π / 2 with hσ
  have e1 : ∀ y, |Real.cos (y - ν * π / 2 - π / 4)| = |Real.sin (σ y)| := fun y => by
    have : y - ν * π / 2 - π / 4 = (σ y + π / 2) + k * π := by simp only [hσ, fbRad]; ring
    rw [this, Real.cos_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Real.cos_add_pi_div_two, abs_neg]
  have e2 : ∀ y, |Real.cos (y - (ν + 1) * π / 2 - π / 4)| = |Real.cos (σ y)| := fun y => by
    have : y - (ν + 1) * π / 2 - π / 4 = σ y + k * π := by simp only [hσ, fbRad]; ring
    rw [this, Real.cos_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have s1 := h a (by linarith [ha.1]) hJa
  have s2 := h b (by linarith [hb.1]) hJb
  have s3 := h' c (by linarith [ha.1, hc.1]) hJc
  rw [e1] at s1 s2
  rw [e2] at s3
  have big : ∀ y ∈ Ioo (fbRad ν k) (fbRad ν (k + 1)), |Real.sin (σ y)| ≤ 1 / 2 →
      1 / 2 < Real.cos (σ y) := fun y hy h4 => by
    rw [fbRad_succ] at hy
    have h5 : 0 < Real.cos (σ y) := Real.cos_pos_of_mem_Ioo
      ⟨by simp only [hσ]; linarith [hy.1], by simp only [hσ]; linarith [hy.2]⟩
    have h6 := Real.sin_sq_add_cos_sq (σ y)
    have h7 : Real.sin (σ y) ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h4 2
    nlinarith
  have b1 := big a ha s1
  have b2 := big b hb s2
  have b3 : 1 / 2 < Real.cos (σ c) := by
    have hσac : σ a < σ c := by simp only [hσ]; linarith [hc.1]
    have hσcb : σ c < σ b := by simp only [hσ]; linarith [hc.2]
    have hbπ : σ b ≤ π := by simp only [hσ]; have := hb.2; rw [fbRad_succ] at this; linarith
    have haπ : -π ≤ σ a := by simp only [hσ]; have := ha.1; linarith
    rcases le_total 0 (σ c) with h0 | h0
    · exact b2.trans_le (Real.cos_le_cos_of_nonneg_of_le_pi h0 hbπ hσcb.le)
    · rw [← Real.cos_neg] at b1 ⊢
      exact b1.trans_le (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith)
        (by linarith))
  linarith [le_abs_self (Real.cos (σ c))]

/-- For large `k` there is a zero between consecutive radii. -/
theorem exists_zero_between_rad (ν : ℝ) : ∃ k₀ : ℕ, ∀ k ≥ k₀, 0 < fbRad ν k ∧
    ∃ a ∈ Icc (fbRad ν k) (fbRad ν (k + 1)), besselJ ν a = 0 := by
  have hπ := Real.pi_pos
  obtain ⟨C, r, hC0, hr, h⟩ := exists_jr_asymp ν
  set s := √(2 / π) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((tendsto_fbRad ν).eventually_ge_atTop (max r (C / s)))
  have hval : ∀ k ≥ k₀, 0 < fbRad ν k ∧ |jr ν (fbRad ν k) - s * (-1) ^ k| ≤ s := fun k hk => by
    have h1 := hk₀ k hk
    have hr1 : r ≤ fbRad ν k := (le_max_left _ _).trans h1
    have hpos : 0 < fbRad ν k := by linarith
    refine ⟨hpos, ?_⟩
    have h2 := h _ hr1
    rw [show fbRad ν k - ν * π / 2 - π / 4 = 0 + k * π by unfold fbRad; ring,
      Real.cos_add_nat_mul_pi, Real.cos_zero, mul_one] at h2
    refine h2.trans ?_
    have h3 := (le_max_right _ _).trans h1
    rw [div_le_iff₀ hs0] at h3
    rw [div_le_iff₀ hpos]; linarith
  refine ⟨k₀, fun k hk => ⟨(hval k hk).1, ?_⟩⟩
  obtain ⟨hpos, a1⟩ := hval k hk
  obtain ⟨-, a2⟩ := hval (k + 1) (by omega)
  have hle : fbRad ν k ≤ fbRad ν (k + 1) := by rw [fbRad_succ]; linarith
  have hc : ContinuousOn (jr ν) (Icc (fbRad ν k) (fbRad ν (k + 1))) :=
    (continuousOn_jr ν).mono fun y hy => hpos.trans_le hy.1
  have key : (0 : ℝ) ∈ jr ν '' Icc (fbRad ν k) (fbRad ν (k + 1)) := by
    rw [abs_le] at a1 a2
    rcases neg_one_pow_eq_or ℝ k with e | e
    · rw [e] at a1; rw [pow_succ, e] at a2
      exact intermediate_value_Icc' hle hc ⟨by linarith [a2.2], by linarith [a1.1]⟩
    · rw [e] at a1; rw [pow_succ, e] at a2
      exact intermediate_value_Icc hle hc ⟨by linarith [a1.2], by linarith [a2.1]⟩
  obtain ⟨a, ha, h0⟩ := key
  exact ⟨a, ha, (jr_eq_zero_iff ν (hpos.trans_le ha.1)).1 h0⟩

/-! ### The enumeration -/

/-- `j 0 < j 1 < ⋯` are the positive zeros of `J_ν`. -/
structure IsBesselZeroSeq (ν : ℝ) (j : ℕ → ℝ) : Prop where
  strictMono : StrictMono j
  pos : ∀ n, 0 < j n
  zero : ∀ n, besselJ ν (j n) = 0
  complete : ∀ x : ℝ, 0 < x → besselJ ν x = 0 → ∃ n, x = j n

theorem isBesselZeroSeq_besselJZero {ν : ℝ} (hν : 0 ≤ ν) :
    IsBesselZeroSeq ν fun m => besselJZero ν (m + 1) := by
  obtain ⟨h1, h2, h3⟩ := dlmf_10_21_i_J hν
  refine ⟨h2, fun n => (h1 (n + 1) (by omega)).1, fun n => (h1 (n + 1) (by omega)).2, fun x hx h => ?_⟩
  obtain ⟨m, hm, e⟩ := h3 x hx h
  exact ⟨m - 1, by rw [Nat.sub_add_cancel hm]; exact e⟩

theorem exists_zero_gt (ν a : ℝ) : ∃ b, a < b ∧ 0 < b ∧ besselJ ν b = 0 := by
  obtain ⟨k₀, h⟩ := exists_zero_between_rad ν
  obtain ⟨k, hk, hk2⟩ := ((tendsto_fbRad ν).eventually_gt_atTop a).and (eventually_ge_atTop k₀) |>.exists
  obtain ⟨hpos, b, hb, h0⟩ := h k hk2
  exact ⟨b, hk.trans_le hb.1, hpos.trans_le hb.1, h0⟩

theorem finite_zeros {ν : ℝ} (hν : -1 < ν) (R : ℝ) :
    {x : ℝ | 0 < x ∧ x ≤ R ∧ besselJ ν x = 0}.Finite := by
  by_contra hinf
  set A := {x : ℝ | 0 < x ∧ x ≤ R ∧ besselJ ν x = 0} with hA
  have hAinf : ((fun x : ℝ => (x : ℂ)) '' A).Infinite :=
    Set.Infinite.image ofReal_injective.injOn hinf
  have hsub : (fun x : ℝ => (x : ℂ)) '' A ⊆ Metric.closedBall 0 R := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff, norm_real, Real.norm_of_nonneg hx.1.le]; exact hx.2.1
  obtain ⟨c, -, hc⟩ := hAinf.exists_accPt_of_subset_isCompact (isCompact_closedBall 0 R) hsub
  have hfr : ∃ᶠ z in 𝓝[≠] c, besselE ν z = 0 := by
    refine (accPt_iff_frequently_nhdsNE.1 hc).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    have h1 := hx.2.2
    rw [besselJ_eq_mul_besselE, mul_eq_zero, or_iff_right] at h1
    · exact h1
    · rw [cpow_eq_zero_iff]; push Not
      intro h; exact absurd h (mul_ne_zero (by norm_num) (ofReal_ne_zero.2 hx.1.ne'))
  have han : AnalyticOnNhd ℂ (besselE ν) univ :=
    (differentiable_besselE ν).differentiableOn.analyticOnNhd isOpen_univ
  have h2 := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ c) hfr
    (mem_univ 0)
  rw [besselE_zero, show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal] at h2
  exact inv_ne_zero (ofReal_ne_zero.2 (Real.Gamma_pos_of_pos (by linarith)).ne') h2

theorem exists_isBesselZeroSeq {ν : ℝ} (hν : -1 < ν) : ∃ j, IsBesselZeroSeq ν j := by
  have hnext : ∀ a : ℝ, ∃ b, a < b ∧ 0 < b ∧ besselJ ν b = 0 ∧
      ∀ x, a < x → 0 < x → besselJ ν x = 0 → b ≤ x := fun a => by
    obtain ⟨b, hb1, hb2, hb3⟩ := exists_zero_gt ν a
    have hfin : ({x : ℝ | 0 < x ∧ x ≤ b ∧ besselJ ν x = 0} ∩ Ioi a).Finite :=
      (finite_zeros hν b).inter_of_left _
    obtain ⟨m, hm, hmin⟩ := Set.exists_min_image _ id hfin ⟨b, ⟨hb2, le_rfl, hb3⟩, hb1⟩
    refine ⟨m, hm.2, hm.1.1, hm.1.2.2, fun x hx1 hx2 hx3 => ?_⟩
    rcases le_total x b with h | h
    · exact hmin x ⟨⟨hx2, h, hx3⟩, hx1⟩
    · exact hm.1.2.1.trans h
  choose nx h1 h2 h3 h4 using hnext
  set j : ℕ → ℝ := fun n => Nat.rec (nx 0) (fun _ y => nx y) n with hj
  have hjs : ∀ n, j (n + 1) = nx (j n) := fun n => rfl
  have hpos : ∀ n, 0 < j n := fun n => by cases n <;> exact h2 _
  have hmono : StrictMono j := strictMono_nat_of_lt_succ fun n => by rw [hjs]; exact h1 _
  refine ⟨j, hmono, hpos, fun n => by cases n <;> exact h3 _, fun x hx hx0 => ?_⟩
  by_contra hne
  push Not at hne
  have hlt : ∀ n, j n < x := fun n => by
    induction n with
    | zero => exact lt_of_le_of_ne (h4 0 x hx hx hx0) (hne 0).symm
    | succ n ih => exact lt_of_le_of_ne (h4 (j n) x ih hx hx0) (hne (n + 1)).symm
  refine Set.infinite_of_injective_forall_mem hmono.injective (s := {y : ℝ | 0 < y ∧ y ≤ x ∧
    besselJ ν y = 0}) (fun n => ⟨hpos n, (hlt n).le, by cases n <;> exact h3 _⟩) (finite_zeros hν x)

theorem IsBesselZeroSeq.tendsto {ν : ℝ} {j : ℕ → ℝ} (hj : IsBesselZeroSeq ν j) :
    Tendsto j atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone hj.strictMono.monotone fun a => ?_
  obtain ⟨b, h1, h2, h3⟩ := exists_zero_gt ν a
  obtain ⟨n, rfl⟩ := hj.complete b h2 h3
  exact ⟨n, h1.le⟩

/-- For large `n` a radius separates `j n` and `j (n + 1)`. -/
theorem IsBesselZeroSeq.exists_fbRad_between {ν : ℝ} {j : ℕ → ℝ} (hj : IsBesselZeroSeq ν j) :
    ∃ K : ℕ → ℕ, Tendsto K atTop atTop ∧ ∀ᶠ n in atTop, j n < fbRad ν (K n) ∧ fbRad ν (K n) < j (n + 1) := by
  have hπ := Real.pi_pos
  obtain ⟨c, k₁, hc, h1⟩ := exists_sJ_lower ν
  obtain ⟨k₂, h2⟩ := exists_unique_zero ν
  have hrad0 : ∀ k ≥ k₁, besselJ ν (fbRad ν k) ≠ 0 := fun k hk h0 => by
    obtain ⟨a1, a2⟩ := h1 k hk
    have := a2 _ (ofReal_mem_quad a1) (by rw [norm_real, Real.norm_of_nonneg a1.le])
    rw [sJ, h0, mul_zero, norm_zero] at this
    exact absurd this (not_le.2 (by positivity))
  set K : ℕ → ℕ := fun n => ⌊j n / π - ν / 2 - 1 / 4⌋₊ + 1 with hK
  have hKt : Tendsto (fun n => j n / π - ν / 2 - 1 / 4) atTop atTop := by
    simp only [sub_eq_add_neg, add_assoc]
    exact tendsto_atTop_add_const_right _ _ (hj.tendsto.atTop_div_const hπ)
  have hKf : Tendsto (fun n => ⌊j n / π - ν / 2 - 1 / 4⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp hKt
  refine ⟨K, (tendsto_add_atTop_nat 1).comp hKf, ?_⟩
  filter_upwards [hKt.eventually_ge_atTop 0, hKf.eventually_ge_atTop (max k₁ k₂)] with n hn0 hnk
  set k := ⌊j n / π - ν / 2 - 1 / 4⌋₊ with hk
  have hk1 : k₁ ≤ k := (le_max_left _ _).trans hnk
  have hk2 : k₂ ≤ k := (le_max_right _ _).trans hnk
  have hl : fbRad ν k ≤ j n := by
    have := Nat.floor_le hn0
    rw [← hk] at this
    have h3 : (k + ν / 2 + 1 / 4) ≤ j n / π := by linarith
    rw [le_div_iff₀ hπ] at h3; exact h3
  have hu : j n < fbRad ν (k + 1) := by
    have := Nat.lt_floor_add_one (j n / π - ν / 2 - 1 / 4)
    rw [← hk] at this
    have h3 : j n / π < (((k + 1 : ℕ) : ℝ) + ν / 2 + 1 / 4) := by push_cast; linarith
    rw [div_lt_iff₀ hπ] at h3; exact h3
  refine ⟨hu, ?_⟩
  by_contra hcon
  have hlt := hj.strictMono (Nat.lt_succ_self n)
  have hl' : fbRad ν k < j n := lt_of_le_of_ne hl fun e => hrad0 k hk1 (by rw [e]; exact hj.zero n)
  have hu' : j (n + 1) < fbRad ν (k + 1) := lt_of_le_of_ne (not_lt.1 hcon) fun e =>
    hrad0 (k + 1) (by omega) (by rw [← e]; exact hj.zero _)
  exact (h2 k hk2).2 _ ⟨hl', hu⟩ _ ⟨hl'.trans hlt, hu'⟩ (hj.zero _) (hj.zero _) hlt

end Azurite.DLMF
