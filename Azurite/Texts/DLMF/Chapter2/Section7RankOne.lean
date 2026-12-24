/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter2.Section7Ray
public import Azurite.Texts.DLMF.Chapter2.Section7Formal

@[expose] public section

/-!
# DLMF §2.7(ii): the normalized rank-one equation

For a rank-one singularity at infinity (`RankOneData f g a fc gc`, 2.7.7), a root `λ` of 2.7.9
with `f₀ + 2λ ≠ 0`, `μ` from 2.7.10 and `aₛ` from 2.7.11, the substitution `w = e^{λz} z^μ v`
turns 2.7.1 into the branch-free equation

`v″ + (κ + P) v′ + Q v = 0`,  `κ = f₀ + 2λ`,  `P = 2μ/z + f − f₀`,
`Q = (λ + μ/z)² − μ/z² + f (λ + μ/z) + g`.

The truncated formal solution `v_N = ∑_{s≤N} aₛ z^{−s}` (`rkV`) leaves the residual
`ρ_N = v_N″ + (κ + P) v_N′ + Q v_N`, which is the bracket series of 2.7.8 (`rkRho`), so
`ρ_N = O(z^{−N−2})`. Also `P = O(1/z)` and `Q = O(1/z²)` (by 2.7.9–2.7.10), so the Volterra
theory of `Section7Ray` applies along rays (Olver 1997b, Ch. 7, §2).
-/

open Complex Filter Topology Set Metric Finset

namespace Azurite.DLMF

/-! ### Series in `1/z` -/

/-- `∑ bₙ z^{−n}`. -/
noncomputable def invSeries (b : ℕ → ℂ) (z : ℂ) : ℂ := powerSeriesSum b 0 z⁻¹

/-- `d/dz ∑ bₙ z^{−n} = ∑ (Tb)ₙ z^{−n} − (λ + μ/z) ∑ bₙ z^{−n}` for any `λ`, `μ`. -/
theorem HasRadiusGE.hasDerivAt_invSeries {b : ℕ → ℂ} {R : ℝ} (hb : HasRadiusGE b R)
    (lam mu : ℂ) {z : ℂ} (hz : z ≠ 0) (hzR : z⁻¹ ∈ ball (0 : ℂ) R) :
    HasDerivAt (invSeries b)
      (invSeries (frobT lam mu b) z - (lam + mu * z⁻¹) * invSeries b z) z := by
  have hS : HasDerivAt (fun z => powerSeriesSum b 0 z⁻¹)
      (powerSeriesSum (shiftDeriv b) 0 z⁻¹ * -(z ^ 2)⁻¹) z :=
    (hb.hasDerivAt hzR).comp z (hasDerivAt_inv hz)
  refine hS.congr_deriv ?_
  rw [invSeries, invSeries, hb.powerSeriesSum_frobT lam mu hzR]
  field_simp
  ring

/-- A power series minus its first `m` terms is `O(ζ^m)` at `0`. -/
theorem HasRadiusGE.isBigO_sub_sum {c : ℕ → ℂ} {R : ℝ} (h : HasRadiusGE c R) (hR : 0 < R)
    (m : ℕ) : (fun ζ => powerSeriesSum c 0 ζ - ∑ n ∈ range m, c n * ζ ^ n) =O[𝓝 0]
      (fun ζ : ℂ => ζ ^ m) := by
  set c' : ℕ → ℂ := fun n => if n < m then 0 else c n with hc'
  have hR' : HasRadiusGE c' R := fun ρ hρ hρR => by
    obtain ⟨K, hK⟩ := h ρ hρ hρR
    refine ⟨K, fun s => le_trans ?_ (hK s)⟩
    simp only [hc']
    split_ifs
    · simp only [norm_zero, zero_mul]; positivity
    · exact le_rfl
  refine (hR'.isBigO_pow hR fun n hn => by simp [hc', hn]).congr' ?_ EventuallyEq.rfl
  filter_upwards [ball_mem_nhds (0 : ℂ) hR] with ζ hζ
  have hs := h.summable hζ
  have hfin : HasSum (fun n => (if n < m then c n else 0) * (ζ - 0) ^ n)
      (∑ n ∈ range m, c n * ζ ^ n) := by
    have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
      (f := fun n => (if n < m then c n else 0) * (ζ - 0) ^ n) (s := range m)
      (fun n hn => by simp only [Finset.mem_range] at hn; simp [hn])
    convert this using 1
    exact Finset.sum_congr rfl fun n hn => by
      simp only [Finset.mem_range] at hn; simp [hn]
  have := hs.hasSum.sub hfin
  rw [powerSeriesSum, powerSeriesSum, ← this.tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [hc']
  split_ifs <;> ring

/-- A big-O bound at infinity gives an explicit bound outside a disc. -/
theorem exists_bound_of_isBigO_cobounded {F : ℂ → ℂ} {m : ℕ}
    (h : F =O[Bornology.cobounded ℂ] fun z => z⁻¹ ^ m) :
    ∃ M R₀ : ℝ, 0 ≤ M ∧ 0 < R₀ ∧ ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖F z‖ ≤ M * ‖z‖ ^ (-(m : ℝ)) := by
  obtain ⟨c, hc⟩ := h.bound
  rw [← comap_norm_atTop, eventually_comap, eventually_atTop] at hc
  obtain ⟨r, hr⟩ := hc
  refine ⟨max c 0, max r 1, le_max_right _ _, by positivity, fun z hz => ?_⟩
  have hz1 : 0 < ‖z‖ := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hz)
  have := hr _ (le_trans (le_max_left _ _) hz) z rfl
  rw [norm_pow, norm_inv, inv_pow, Real.rpow_neg hz1.le, Real.rpow_natCast] at *
  exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-- Version at `0` composed with `z ↦ 1/z`. -/
theorem exists_bound_of_isBigO_zero {F : ℂ → ℂ} {m : ℕ}
    (h : F =O[𝓝 0] fun ζ => ζ ^ m) :
    ∃ M R₀ : ℝ, 0 ≤ M ∧ 0 < R₀ ∧ ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖F z⁻¹‖ ≤ M * ‖z‖ ^ (-(m : ℝ)) :=
  exists_bound_of_isBigO_cobounded (h.comp_tendsto tendsto_inv₀_cobounded)

/-! ### The normalized equation -/

/-- `P(z) = 2μ/z + f(z) − f₀`. -/
noncomputable def rkP (fc : ℕ → ℂ) (f : ℂ → ℂ) (mu : ℂ) (z : ℂ) : ℂ := 2 * mu * z⁻¹ + (f z - fc 0)

/-- `Q(z) = (λ + μ/z)² − μ/z² + f(z)(λ + μ/z) + g(z)`. -/
noncomputable def rkQ (f g : ℂ → ℂ) (lam mu : ℂ) (z : ℂ) : ℂ :=
  (lam + mu * z⁻¹) ^ 2 - mu * z⁻¹ ^ 2 + f z * (lam + mu * z⁻¹) + g z

/-- The coefficients `a₀, …, a_N` (zero beyond `N`). -/
noncomputable def rkTrunc (fc gc : ℕ → ℂ) (lam : ℂ) (N : ℕ) : ℕ → ℂ :=
  truncSeq (rankOneCoeff fc gc lam (rankOneMu fc gc lam)) N

/-- `v_N(z) = ∑_{s≤N} aₛ z^{−s}`. -/
noncomputable def rkV (fc gc : ℕ → ℂ) (lam : ℂ) (N : ℕ) : ℂ → ℂ := invSeries (rkTrunc fc gc lam N)

/-- `v_N′(z)`, written as `∑ (T a)ₙ z^{−n} − (λ + μ/z) v_N(z)`. -/
noncomputable def rkV1 (fc gc : ℕ → ℂ) (lam : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  invSeries (frobT lam (rankOneMu fc gc lam) (rkTrunc fc gc lam N)) z -
    (lam + rankOneMu fc gc lam * z⁻¹) * rkV fc gc lam N z

/-- The residual `ρ_N = v_N″ + (κ + P) v_N′ + Q v_N`, as the bracket series of 2.7.8. -/
noncomputable def rkRho (fc gc : ℕ → ℂ) (lam : ℂ) (N : ℕ) : ℂ → ℂ :=
  invSeries (bracketSeq fc gc lam (rankOneMu fc gc lam) (rkTrunc fc gc lam N))

section Normalized

variable {f g : ℂ → ℂ} {a : ℝ} {fc gc : ℕ → ℂ} (D : RankOneData f g a fc gc) (lam : ℂ)
include D

theorem RankOneData.inv_mem_ball' {z : ℂ} (hz : a < ‖z‖) : z⁻¹ ∈ ball (0 : ℂ) a⁻¹ :=
  D.inv_mem_ball hz

theorem RankOneData.ne_zero_of_lt {z : ℂ} (hz : a < ‖z‖) : z ≠ 0 := by
  rintro rfl; simp at hz; linarith [D.a_pos]

/-- `∑ cₙ z^{−n} = ∑ (TTr)ₙ z^{−n} + f(z) ∑ (Tr)ₙ z^{−n} + g(z) ∑ rₙ z^{−n}` for `|z| > a`. -/
theorem RankOneData.invSeries_bracket (mu : ℂ) {r : ℕ → ℂ} {M : ℕ}
    (hr0 : ∀ n, M < n → r n = 0) {z : ℂ} (hza : a < ‖z‖) :
    invSeries (bracketSeq fc gc lam mu r) z = invSeries (frobT lam mu (frobT lam mu r)) z +
      f z * invSeries (frobT lam mu r) z + g z * invSeries r z := by
  have hr1 := frobT_support (lam := lam) (mu := mu) hr0
  have hr2 := frobT_support (lam := lam) (mu := mu) hr1
  have hζ := D.inv_mem_ball hza
  have h₁ := ((hasRadiusGE_of_support hr2 a⁻¹).summable hζ).hasSum
  have h₂ := hasSum_mul_powerSeriesSum (D.f_radius.summable_norm hζ)
    ((hasRadiusGE_of_support hr1 a⁻¹).summable_norm hζ)
  have h₃ := hasSum_mul_powerSeriesSum (D.g_radius.summable_norm hζ)
    ((hasRadiusGE_of_support hr0 a⁻¹).summable_norm hζ)
  rw [invSeries, invSeries, invSeries, invSeries, D.f_eq z hza, D.g_eq z hza]
  refine ((h₁.add h₂).add h₃).tsum_eq ▸ ?_
  rw [powerSeriesSum]
  refine tsum_congr fun n => ?_
  simp only [bracketSeq, Pi.add_apply, seqConv]
  ring

/-- **The normalized equation for `v_N`**: `v_N′ = rkV1` and
`(v_N′)′ = −(κ + P) v_N′ − Q v_N + ρ_N` for `|z| > a`, `κ = f₀ + 2λ`. -/
theorem RankOneData.rkV_hasDerivAt (N : ℕ) {z : ℂ} (hza : a < ‖z‖) :
    HasDerivAt (rkV fc gc lam N) (rkV1 fc gc lam N z) z ∧
    HasDerivAt (rkV1 fc gc lam N)
      (-((fc 0 + 2 * lam + rkP fc f (rankOneMu fc gc lam) z) * rkV1 fc gc lam N z) -
        rkQ f g lam (rankOneMu fc gc lam) z * rkV fc gc lam N z + rkRho fc gc lam N z) z := by
  set mu := rankOneMu fc gc lam
  set r := rkTrunc fc gc lam N with hr
  have hr0 : ∀ n, N < n → r n = 0 := fun n hn => truncSeq_of_lt hn
  have hr1 := frobT_support (lam := lam) (mu := mu) hr0
  have hz0 := D.ne_zero_of_lt hza
  have hζ := D.inv_mem_ball hza
  have d0 := (hasRadiusGE_of_support hr0 a⁻¹).hasDerivAt_invSeries lam mu hz0 hζ
  have d1 := (hasRadiusGE_of_support hr1 a⁻¹).hasDerivAt_invSeries lam mu hz0 hζ
  refine ⟨d0, ?_⟩
  have dX : HasDerivAt (fun z => lam + mu * z⁻¹) (mu * -(z ^ 2)⁻¹) z :=
    ((hasDerivAt_inv hz0).const_mul mu).const_add lam
  have := d1.sub (dX.mul d0)
  refine this.congr_deriv ?_
  rw [rkRho, D.invSeries_bracket lam mu hr0 hza]
  simp only [rkV1, rkV, rkP, rkQ]
  rw [← hr]
  field_simp
  ring

end Normalized


/-- `v_N − ∑_{s<K} aₛ z^{−s} = O(z^{−K})` for `K ≤ N + 1`. -/
theorem exists_rkV_sub_bound (fc gc : ℕ → ℂ) (lam : ℂ) (N K : ℕ) (hK : K ≤ N + 1) :
    ∃ M R₀ : ℝ, 0 ≤ M ∧ 0 < R₀ ∧ ∀ z : ℂ, R₀ ≤ ‖z‖ →
      ‖rkV fc gc lam N z - ∑ s ∈ range K,
        rankOneCoeff fc gc lam (rankOneMu fc gc lam) s * z⁻¹ ^ s‖ ≤ M * ‖z‖ ^ (-(K : ℝ)) := by
  have hr0 : ∀ n, N < n → rkTrunc fc gc lam N n = 0 := fun n hn => truncSeq_of_lt hn
  obtain ⟨M, R₀, hM, hR₀, h⟩ := exists_bound_of_isBigO_zero
    ((hasRadiusGE_of_support hr0 1).isBigO_sub_sum one_pos K)
  refine ⟨M, R₀, hM, hR₀, fun z hz => ?_⟩
  have := h z hz
  have hs : ∑ n ∈ range K, rkTrunc fc gc lam N n * z⁻¹ ^ n =
      ∑ s ∈ range K, rankOneCoeff fc gc lam (rankOneMu fc gc lam) s * z⁻¹ ^ s :=
    Finset.sum_congr rfl fun n hn => by
      rw [rkTrunc, truncSeq_of_le (by have := Finset.mem_range.mp hn; omega)]
  rwa [hs] at this

theorem isOpen_normGt (a : ℝ) : IsOpen {z : ℂ | a < ‖z‖} :=
  isOpen_lt continuous_const continuous_norm

/-! ### Bounds at infinity -/

section Bounds

variable {f g : ℂ → ℂ} {a : ℝ} {fc gc : ℕ → ℂ} (D : RankOneData f g a fc gc) (lam : ℂ)
include D

theorem RankOneData.differentiableAt_invSeries {b : ℕ → ℂ} (hb : HasRadiusGE b a⁻¹) {z : ℂ}
    (hza : a < ‖z‖) : DifferentiableAt ℂ (invSeries b) z :=
  (hb.hasDerivAt_invSeries 0 0 (D.ne_zero_of_lt hza) (D.inv_mem_ball hza)).differentiableAt

theorem RankOneData.differentiableOn_f : DifferentiableOn ℂ f {z : ℂ | a < ‖z‖} := fun z hz =>
  ((D.differentiableAt_invSeries D.f_radius hz).congr_of_eventuallyEq
    (by filter_upwards [(isOpen_normGt a).mem_nhds hz] with w hw using D.f_eq w hw)
    ).differentiableWithinAt

theorem RankOneData.differentiableOn_g : DifferentiableOn ℂ g {z : ℂ | a < ‖z‖} := fun z hz =>
  ((D.differentiableAt_invSeries D.g_radius hz).congr_of_eventuallyEq
    (by filter_upwards [(isOpen_normGt a).mem_nhds hz] with w hw using D.g_eq w hw)
    ).differentiableWithinAt

theorem RankOneData.differentiableOn_rkP (mu : ℂ) :
    DifferentiableOn ℂ (rkP fc f mu) {z : ℂ | a < ‖z‖} := by
  unfold rkP
  refine (DifferentiableOn.const_mul (fun z hz => (differentiableAt_inv
    (D.ne_zero_of_lt hz)).differentiableWithinAt) _).add (D.differentiableOn_f.sub_const _)

theorem RankOneData.differentiableOn_rkQ (mu : ℂ) :
    DifferentiableOn ℂ (rkQ f g lam mu) {z : ℂ | a < ‖z‖} := by
  have hinv : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) {z : ℂ | a < ‖z‖} := fun z hz =>
    (differentiableAt_inv (D.ne_zero_of_lt hz)).differentiableWithinAt
  unfold rkQ
  have hX : DifferentiableOn ℂ (fun z : ℂ => lam + mu * z⁻¹) {z : ℂ | a < ‖z‖} :=
    (hinv.const_mul mu).const_add lam
  exact (((hX.pow 2).sub ((hinv.pow 2).const_mul mu)).add (D.differentiableOn_f.mul hX)).add
    D.differentiableOn_g

theorem RankOneData.hasRadiusGE_bracket (N : ℕ) :
    HasRadiusGE (bracketSeq fc gc lam (rankOneMu fc gc lam) (rkTrunc fc gc lam N)) a⁻¹ := by
  have hr0 : ∀ n, N < n → rkTrunc fc gc lam N n = 0 := fun n hn => truncSeq_of_lt hn
  have hr1 := frobT_support (lam := lam) (mu := rankOneMu fc gc lam) hr0
  have hr2 := frobT_support (lam := lam) (mu := rankOneMu fc gc lam) hr1
  exact ((hasRadiusGE_of_support hr2 _).add (D.f_radius.conv (hasRadiusGE_of_support hr1 _))).add
    (D.g_radius.conv (hasRadiusGE_of_support hr0 _))

theorem RankOneData.differentiableOn_rkRho (N : ℕ) :
    DifferentiableOn ℂ (rkRho fc gc lam N) {z : ℂ | a < ‖z‖} := fun _ hz =>
  (D.differentiableAt_invSeries (D.hasRadiusGE_bracket lam N) hz).differentiableWithinAt

/-- `ρ_N = O(z^{−N−2})` (2.7.8). -/
theorem RankOneData.exists_rkRho_bound (hchar : rankOneChar fc gc lam = 0)
    (hne : fc 0 + 2 * lam ≠ 0) (N : ℕ) :
    ∃ M R₀ : ℝ, 0 ≤ M ∧ 0 < R₀ ∧ ∀ z : ℂ, R₀ ≤ ‖z‖ →
      ‖rkRho fc gc lam N z‖ ≤ M * ‖z‖ ^ (-((N + 2 : ℕ) : ℝ)) :=
  exists_bound_of_isBigO_zero (F := powerSeriesSum _ 0)
    ((D.hasRadiusGE_bracket lam N).isBigO_pow (inv_pos.mpr D.a_pos)
      fun _ hn => bracketSeq_truncSeq_eq_zero hchar hne N hn)

/-- `f(z) − f₀ = O(1/z)`, hence `P = O(1/z)`. -/
theorem RankOneData.exists_rkP_bound (mu : ℂ) :
    ∃ β R₀ : ℝ, 0 ≤ β ∧ a < R₀ ∧ ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖rkP fc f mu z‖ ≤ β / ‖z‖ := by
  obtain ⟨M, R₁, hM, hR₁, h⟩ := exists_bound_of_isBigO_zero
    (D.f_radius.isBigO_sub_sum (inv_pos.mpr D.a_pos) 1)
  refine ⟨2 * ‖mu‖ + M, max R₁ (a + 1), by positivity, by
    have := le_max_right R₁ (a + 1); linarith, fun z hz => ?_⟩
  have hza : a < ‖z‖ := by have := le_max_right R₁ (a + 1); linarith
  have hz0 : 0 < ‖z‖ := lt_of_le_of_lt D.a_pos.le hza
  have h1 := h z (le_trans (le_max_left _ _) hz)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, Nat.cast_one] at h1
  rw [← D.f_eq z hza, Real.rpow_neg_one] at h1
  rw [rkP]
  calc ‖2 * mu * z⁻¹ + (f z - fc 0)‖ ≤ ‖2 * mu * z⁻¹‖ + ‖f z - fc 0‖ := norm_add_le _ _
    _ ≤ 2 * ‖mu‖ * ‖z‖⁻¹ + M * ‖z‖⁻¹ := by
        gcongr
        · rw [norm_mul, norm_mul, norm_inv]; norm_num
    _ = (2 * ‖mu‖ + M) / ‖z‖ := by field_simp

/-- `Q = O(1/z²)` (the coefficients of `1` and `1/z` vanish by 2.7.9–2.7.10). -/
theorem RankOneData.exists_rkQ_bound (hchar : rankOneChar fc gc lam = 0)
    (hne : fc 0 + 2 * lam ≠ 0) :
    ∃ β R₀ : ℝ, 0 ≤ β ∧ a < R₀ ∧ ∀ z : ℂ, R₀ ≤ ‖z‖ →
      ‖rkQ f g lam (rankOneMu fc gc lam) z‖ ≤ β * ‖z‖ ^ (-(2 : ℝ)) := by
  set mu := rankOneMu fc gc lam with hmu_def
  have hmu := rankOneMu_mul (gc := gc) hne
  rw [← hmu_def] at hmu
  obtain ⟨M₁, R₁, hM₁, hR₁, h₁⟩ := exists_bound_of_isBigO_zero
    (D.f_radius.isBigO_sub_sum (inv_pos.mpr D.a_pos) 2)
  obtain ⟨M₂, R₂, hM₂, hR₂, h₂⟩ := exists_bound_of_isBigO_zero
    (D.g_radius.isBigO_sub_sum (inv_pos.mpr D.a_pos) 2)
  set R₀ := max (max R₁ R₂) (a + 1) with hR₀
  refine ⟨M₁ * (‖lam‖ + ‖mu‖) + M₂ + ‖mu * fc 1 + mu ^ 2 - mu‖, R₀, by positivity,
    by have := le_max_right (max R₁ R₂) (a + 1); linarith, fun z hz => ?_⟩
  have hza : a < ‖z‖ := by have := le_max_right (max R₁ R₂) (a + 1); linarith
  have hz1 : 1 ≤ ‖z‖ := by have := le_max_right (max R₁ R₂) (a + 1); linarith [D.a_pos]
  have hz0 : 0 < ‖z‖ := by linarith
  have hA := h₁ z (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz)
  have hB := h₂ z (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz)
  rw [← D.f_eq z hza] at hA
  rw [← D.g_eq z hza] at hB
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    mul_one, pow_one, Nat.cast_ofNat] at hA hB
  set ζ := z⁻¹ with hζ
  have hζn : ‖ζ‖ = ‖z‖⁻¹ := norm_inv z
  have hζ1 : ‖ζ‖ ≤ 1 := by rw [hζn]; exact inv_le_one_of_one_le₀ hz1
  have hp2 : ‖z‖ ^ (-(2 : ℝ)) = ‖ζ‖ ^ 2 := by
    rw [hζn, Real.rpow_neg hz0.le, inv_pow]; norm_cast
  have hchar' : lam ^ 2 + fc 0 * lam + gc 0 = 0 := hchar
  have key : rkQ f g lam mu z = (f z - (fc 0 + fc 1 * ζ)) * (lam + mu * ζ) +
      (g z - (gc 0 + gc 1 * ζ)) + (mu * fc 1 + mu ^ 2 - mu) * ζ ^ 2 := by
    simp only [rkQ, ← hζ]
    linear_combination hchar' + ζ * hmu
  rw [key, hp2]
  calc ‖(f z - (fc 0 + fc 1 * ζ)) * (lam + mu * ζ) + (g z - (gc 0 + gc 1 * ζ)) +
        (mu * fc 1 + mu ^ 2 - mu) * ζ ^ 2‖
      ≤ ‖f z - (fc 0 + fc 1 * ζ)‖ * (‖lam‖ + ‖mu‖) + ‖g z - (gc 0 + gc 1 * ζ)‖ +
          ‖mu * fc 1 + mu ^ 2 - mu‖ * ‖ζ‖ ^ 2 := by
        refine (norm_add₃_le).trans ?_
        rw [norm_mul, norm_mul, norm_pow]
        gcongr
        calc ‖lam + mu * ζ‖ ≤ ‖lam‖ + ‖mu‖ * ‖ζ‖ := by
              refine (norm_add_le _ _).trans ?_; rw [norm_mul]
          _ ≤ ‖lam‖ + ‖mu‖ := by nlinarith [norm_nonneg mu]
    _ ≤ M₁ * ‖ζ‖ ^ 2 * (‖lam‖ + ‖mu‖) + M₂ * ‖ζ‖ ^ 2 +
          ‖mu * fc 1 + mu ^ 2 - mu‖ * ‖ζ‖ ^ 2 := by
        rw [← hp2]
        gcongr
    _ = _ := by ring

/-- `v_N′ = O(z^{−2})`. -/
theorem RankOneData.exists_rkV1_bound (N : ℕ) :
    ∃ M R₀ : ℝ, 0 ≤ M ∧ a < R₀ ∧ ∀ z : ℂ, R₀ ≤ ‖z‖ →
      ‖rkV1 fc gc lam N z‖ ≤ M * ‖z‖ ^ (-(2 : ℝ)) := by
  have hr0 : ∀ n, N < n → rkTrunc fc gc lam N n = 0 := fun n hn => truncSeq_of_lt hn
  have hsd : ∀ n, N < n → shiftDeriv (rkTrunc fc gc lam N) n = 0 := fun n hn => by
    simp [shiftDeriv, hr0 (n + 1) (by omega)]
  obtain ⟨M, R₁, hM, hR₁, h⟩ := exists_bound_of_isBigO_zero (m := 0)
    ((hasRadiusGE_of_support hsd 1).isBigO_pow one_pos (fun n hn => absurd hn (Nat.not_lt_zero _)))
  refine ⟨M, max R₁ (a + 1), hM, by have := le_max_right R₁ (a + 1); linarith, fun z hz => ?_⟩
  have hza : a < ‖z‖ := by have := le_max_right R₁ (a + 1); linarith
  have hz0 : 0 < ‖z‖ := lt_of_le_of_lt D.a_pos.le hza
  have hb : HasRadiusGE (rkTrunc fc gc lam N) (‖z⁻¹‖ + 1) := hasRadiusGE_of_support hr0 _
  have hmem : z⁻¹ ∈ ball (0 : ℂ) (‖z⁻¹‖ + 1) := by
    rw [mem_ball, dist_zero_right]; linarith
  have e1 : rkV1 fc gc lam N z = -(z⁻¹ ^ 2 * powerSeriesSum (shiftDeriv (rkTrunc fc gc lam N))
      0 z⁻¹) := by
    rw [rkV1, invSeries, hb.powerSeriesSum_frobT lam _ hmem, rkV, invSeries]
    ring
  have := h z (le_trans (le_max_left _ _) hz)
  simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at this
  rw [e1, norm_neg, norm_mul, norm_pow, norm_inv, Real.rpow_neg hz0.le, mul_comm]
  have hp : ‖z‖ ^ (2 : ℝ) = ‖z‖ ^ 2 := by norm_cast
  rw [hp, ← inv_pow]
  exact mul_le_mul_of_nonneg_right this (by positivity)

end Bounds


/-! ### Solutions on ray regions -/

section RaySolution

variable {f g : ℂ → ℂ} {a : ℝ} {fc gc : ℕ → ℂ} (D : RankOneData f g a fc gc) (lam : ℂ)
include D

/-- **Solutions with prescribed asymptotics on a ray region** (Olver 1997b, Ch. 7, Theorem 2.1,
§2.3): for all large `N` there are `b₀`, `C` such that on every ray region `R ⊆ {|z| ≥ b₀}` for a
direction `e` with `ℜ(κe) ≤ 0` the normalized equation `u″ + (κ + P) u′ + Q u = 0` has a
solution with `|u − v_N|, |u′ − v_N′| ≤ C |z|^{−N−1}`. -/
theorem RankOneData.exists_ray_solution (hchar : rankOneChar fc gc lam = 0)
    (hne : fc 0 + 2 * lam ≠ 0) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∃ b₀ C : ℝ, a < b₀ ∧ 1 ≤ b₀ ∧ 0 ≤ C ∧
      ∀ (e : ℂ) (R : Set ℂ), ‖e‖ = 1 → ((fc 0 + 2 * lam) * e).re ≤ 0 → RayRegion R e →
        (∀ z ∈ R, b₀ ≤ ‖z‖) →
        ∃ u du : ℂ → ℂ, (∀ z ∈ R, HasDerivAt u (du z) z ∧
            HasDerivAt du (-((fc 0 + 2 * lam + rkP fc f (rankOneMu fc gc lam) z) * du z) -
              rkQ f g lam (rankOneMu fc gc lam) z * u z) z) ∧
          ∀ z ∈ R, ‖u z - rkV fc gc lam N z‖ ≤ C * ‖z‖ ^ (-((N + 1 : ℕ) : ℝ)) ∧
            ‖du z - rkV1 fc gc lam N z‖ ≤ C * ‖z‖ ^ (-((N + 1 : ℕ) : ℝ)) := by
  set mu := rankOneMu fc gc lam with hmu
  set κ := fc 0 + 2 * lam with hκ
  obtain ⟨βP, RP, hβP, hRP, hP⟩ := D.exists_rkP_bound mu
  obtain ⟨βQ, RQ, hβQ, hRQ, hQ⟩ := D.exists_rkQ_bound lam hchar hne
  set β := βP + βQ with hβ
  set L := max (2 / ‖κ‖) 1 with hL
  have hL1 : 1 ≤ L := le_max_right _ _
  have hev := (tendsto_rayC.eventually (gt_mem_nhds (by positivity :
    (0 : ℝ) < 1 / (4 * L * (β + 1)))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨M, Rρ, hM, hRρ, hρ⟩ := D.exists_rkRho_bound lam hchar hne N
  set b₀ := max (max RP RQ) (max Rρ 1) with hb₀
  have hb₀P : RP ≤ b₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hb₀Q : RQ ≤ b₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hb₀ρ : Rρ ≤ b₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hb₀1 : 1 ≤ b₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  set c := rayC (((N + 1 : ℕ) : ℝ) + 1) with hc
  have hcN : c = rayC ((N + 2 : ℕ) : ℝ) := by rw [hc]; push_cast; ring_nf
  have hc0 : 0 ≤ c := rayC_nonneg _
  have hcs : c < 1 / (4 * L * (β + 1)) := by rw [hcN]; exact hN₀ (N + 2) (by omega)
  have hsmall : 2 * L * β * c ≤ 1 / 2 := by
    have h4 : 0 < 4 * L * (β + 1) := by positivity
    rw [lt_div_iff₀ h4] at hcs
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ L) hc0) (by positivity : (0:ℝ) ≤ β)]
  refine ⟨b₀, 2 * (L * M * c), by linarith, hb₀1, by positivity, fun e R he hκe hR hRb => ?_⟩
  have hRa : ∀ z ∈ R, a < ‖z‖ := fun z hz => by linarith [hRb z hz]
  have hsub : R ⊆ {z : ℂ | a < ‖z‖} := fun z hz => hRa z hz
  have hκ0 : κ ≠ 0 := hne
  obtain ⟨δ, δ₁, hδ, hδb⟩ := ray_volterra hR he hκ0 hκe
    ((D.differentiableOn_rkP mu).mono hsub) ((D.differentiableOn_rkQ lam mu).mono hsub)
    ((D.differentiableOn_rkRho lam N).mono hsub) (q := ((N + 1 : ℕ) : ℝ)) (β := β) (M := M)
    (by push_cast; linarith)
    (fun t ht => (hP t (le_trans hb₀P (hRb t ht))).trans (by
      have := norm_pos_iff.mpr (hR.ne_zero t ht)
      gcongr; linarith))
    (fun t ht => by
      have ht1 : 1 ≤ ‖t‖ := le_trans hb₀1 (hRb t ht)
      have ht0 : 0 < ‖t‖ := by linarith
      refine (hQ t (le_trans hb₀Q (hRb t ht))).trans ?_
      rw [Real.rpow_neg ht0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [div_eq_mul_inv]
      have : (‖t‖ ^ 2)⁻¹ ≤ ‖t‖⁻¹ := by
        rw [inv_le_inv₀ (by positivity) ht0]; nlinarith
      calc βQ * (‖t‖ ^ 2)⁻¹ ≤ βQ * ‖t‖⁻¹ := mul_le_mul_of_nonneg_left this hβQ
        _ ≤ β * ‖t‖⁻¹ := by gcongr; linarith)
    (fun t ht => by
      have := hρ t (le_trans hb₀ρ (hRb t ht))
      convert this using 3
      push_cast; ring)
    (by rw [← hc]; exact hsmall) (by positivity) hM (by linarith) hRb
  refine ⟨fun z => rkV fc gc lam N z + δ z, fun z => rkV1 fc gc lam N z + δ₁ z,
    fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨d0, d1⟩ := D.rkV_hasDerivAt lam N (hRa z hz)
    obtain ⟨e0, e1⟩ := hδ z hz
    refine ⟨d0.add e0, (d1.add e1).congr_deriv ?_⟩
    simp only [rayRhs]
    ring
  · obtain ⟨b1, b2⟩ := hδb z hz
    simp only [add_sub_cancel_left]
    rw [← hc] at b1 b2
    exact ⟨b1, b2⟩

end RaySolution

end Azurite.DLMF
