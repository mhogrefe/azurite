/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22WSEq
public import Azurite.Texts.DLMF.Chapter10.Section22Log

@[expose] public section

/-!
# DLMF 10.22.65: `∫₀^∞ J₀(at)(J₀(bt) − J₀(ct))dt/t`

10.22.56 with `μ = ν = 0`, `λ = 1 − 2η`, as `η → 0+`: the factor `Γ(η)` has a pole, and
`𝐅(η, η; 1; x) = 1 + O(η²)`, so the difference of the two integrals tends to
`ln max(a, c) − ln max(a, b)` for `b, c ≠ a`. The cases `b = 0` and `c = a` follow by continuity in
`b` and `c`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The integrand -/

theorem norm_besselJ_zero_le_two {y : ℝ} (hy : 0 ≤ y) : ‖besselJ 0 (y : ℂ)‖ ≤ 2 := by
  rcases eq_or_lt_of_le hy with h | h
  · rw [← h, ofReal_zero, besselJ_zero_zero, norm_one]; norm_num
  · have := norm_besselJ_le_two le_rfl h
    rwa [ofReal_zero] at this

/-- `J₀(at)(J₀(bt) − J₀(ct))`. -/
noncomputable def ws65 (a b c : ℝ) (t : ℝ) : ℂ :=
  besselJ 0 (a * t) * (besselJ 0 (b * t) - besselJ 0 (c * t))

theorem exists_ws65_bound {a : ℝ} (ha : 0 < a) {B : ℝ} (hB : 0 ≤ B) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ b ∈ Icc (0 : ℝ) B, ∀ c ∈ Icc (0 : ℝ) B, (∀ t ∈ Ioc (0 : ℝ) 1, ‖ws65 a b c t‖ ≤ C * t ^ 2) ∧
      ∀ t : ℝ, 1 ≤ t → ‖ws65 a b c t‖ ≤ C * t ^ (-(1 / 2) : ℝ) := by
  obtain ⟨D, hD0, hD⟩ := exists_norm_one_sub_besselJ_zero_le B
  obtain ⟨K, hK0, hK⟩ := exists_norm_besselJ_uniform ha 0
  refine ⟨2 * (D * B ^ 2 + D * B ^ 2) + K * 4, by positivity, fun b hb c hc =>
    ⟨fun t ht => ?_, fun t ht => ?_⟩⟩
  · have ht0 := ht.1.le
    have hd : ∀ b ∈ Icc (0 : ℝ) B, ‖1 - besselJ 0 ((b : ℂ) * t)‖ ≤ D * B ^ 2 * t ^ 2 := by
      intro b hb
      have h0 := hb.1
      have h1 := hD (b * t) ⟨by positivity, by
        calc b * t ≤ B * 1 := mul_le_mul hb.2 ht.2 ht0 hB
          _ = B := mul_one B⟩
      rw [ofReal_mul] at h1
      calc _ ≤ D * (b * t) ^ 2 := h1
        _ ≤ D * (B * t) ^ 2 := by gcongr; exact hb.2
        _ = _ := by ring
    have h2 := norm_besselJ_zero_le_two (y := a * t) (by positivity)
    rw [ofReal_mul] at h2
    have h3 : ‖besselJ 0 ((b : ℂ) * t) - besselJ 0 ((c : ℂ) * t)‖ ≤
        D * B ^ 2 * t ^ 2 + D * B ^ 2 * t ^ 2 := by
      have := norm_sub_le (1 - besselJ 0 ((c : ℂ) * t)) (1 - besselJ 0 ((b : ℂ) * t))
      rw [show 1 - besselJ 0 ((c : ℂ) * t) - (1 - besselJ 0 ((b : ℂ) * t)) =
        besselJ 0 ((b : ℂ) * t) - besselJ 0 ((c : ℂ) * t) by ring] at this
      linarith [hd b hb, hd c hc]
    rw [ws65, norm_mul]
    calc _ ≤ 2 * (D * B ^ 2 * t ^ 2 + D * B ^ 2 * t ^ 2) := by gcongr
      _ = 2 * (D * B ^ 2 + D * B ^ 2) * t ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  · have ht0 : 0 < t := one_pos.trans_le ht
    have hp : 0 < t ^ (-(1 / 2) : ℝ) := by positivity
    have h1 := hK 0 (by simp) t ht
    have hJ : ∀ b ∈ Icc (0 : ℝ) B, ‖besselJ 0 ((b : ℂ) * t)‖ ≤ 2 := fun b hb => by
      have := norm_besselJ_zero_le_two (y := b * t) (mul_nonneg hb.1 ht0.le)
      rwa [ofReal_mul] at this
    have h3 : ‖besselJ 0 ((b : ℂ) * t) - besselJ 0 ((c : ℂ) * t)‖ ≤ 4 :=
      (norm_sub_le _ _).trans (by linarith [hJ b hb, hJ c hc])
    rw [ws65, norm_mul]
    calc _ ≤ K * t ^ (-(1 / 2) : ℝ) * 4 := by gcongr
      _ = K * 4 * t ^ (-(1 / 2) : ℝ) := by ring
      _ ≤ _ := by gcongr; linarith [mul_nonneg hD0 (sq_nonneg B)]

theorem continuousOn_besselJ_zero_scaled (b : ℝ) :
    Continuous fun t : ℝ => besselJ 0 ((b : ℂ) * t) := by
  have := continuous_besselJ_zero_ofReal.comp (by fun_prop :
    Continuous fun t : ℝ => b * t)
  refine this.congr fun t => ?_
  simp only [Function.comp_apply]; rw [ofReal_mul]

theorem continuous_ws65 (a b c : ℝ) : Continuous (ws65 a b c) :=
  (continuousOn_besselJ_zero_scaled a).mul
    ((continuousOn_besselJ_zero_scaled b).sub (continuousOn_besselJ_zero_scaled c))

/-- An integrable majorant of `t^{−e}ws65`, `½ < e < 3`. -/
theorem exists_ws65_dom {a : ℝ} (ha : 0 < a) {B : ℝ} (hB : 0 ≤ B) {e : ℝ} (he : 1 / 2 < e)
    (he3 : e < 3) : ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧ ∀ b ∈ Icc (0 : ℝ) B,
      ∀ c ∈ Icc (0 : ℝ) B, ∀ t ∈ Ioi (0 : ℝ), ‖(t : ℂ) ^ (-(e : ℂ)) * ws65 a b c t‖ ≤ g t := by
  obtain ⟨C, hC0, hC⟩ := exists_ws65_bound ha hB
  refine ⟨fun t => if t ≤ 1 then C * t ^ (-e + 2) else C * t ^ (-e - 1 / 2), ?_,
    fun b hb c hc t ht => ?_⟩
  · rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · refine IntegrableOn.congr_fun (f := fun t => C * t ^ (-e + 2))
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul C)
        (fun t ht => ?_) measurableSet_Ioc
      simp only [ht.2, ↓reduceIte]
    · refine IntegrableOn.congr_fun (f := fun t => C * t ^ (-e - 1 / 2))
        ((integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul C)
        (fun t ht => ?_) measurableSet_Ioi
      simp only [not_le.2 ht, ↓reduceIte]
  · have ht0 : (0 : ℝ) < t := ht
    have hre : (-(e : ℂ)).re = -e := by simp
    rw [norm_mul, norm_cpow_ofReal_pos ht0, hre]
    by_cases h1 : t ≤ 1
    · simp only [h1, ↓reduceIte]
      rw [Real.rpow_add ht0, Real.rpow_two]
      calc _ ≤ t ^ (-e) * (C * t ^ 2) := by gcongr; exact (hC b hb c hc).1 t ⟨ht0, h1⟩
        _ = _ := by ring
    · simp only [h1, ↓reduceIte]
      rw [sub_eq_add_neg, Real.rpow_add ht0]
      calc _ ≤ t ^ (-e) * (C * t ^ (-(1 / 2) : ℝ)) := by
            gcongr; exact (hC b hb c hc).2 t (not_le.1 h1).le
        _ = _ := by ring

theorem integrableOn_ws65 {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) {e : ℝ}
    (he : 1 / 2 < e) (he3 : e < 3) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-(e : ℂ)) * ws65 a b c t) (Ioi 0) := by
  obtain ⟨g, hg, hgb⟩ := exists_ws65_dom ha (B := max b c) (le_max_of_le_left hb) he he3
  exact Integrable.mono' hg (((ws_continuousOn_cpow _).mul
    (continuous_ws65 a b c).continuousOn).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      hgb b ⟨hb, le_max_left _ _⟩ c ⟨hc, le_max_right _ _⟩ t ht)

/-! ### `𝐅(η, η; 1; x) = 1 + O(η²)` -/

theorem norm_hypRegSeries_eta_le {η x : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ‖hypRegSeries η η 1 x - 1‖ ≤ η ^ 2 / (1 - x) := by
  have hx : ‖(x : ℂ)‖ < 1 := by rwa [norm_real, Real.norm_of_nonneg hx0]
  have hs := hasSum_hypRegSeries (η : ℂ) η 1 hx
  have hs1 := (hasSum_nat_add_iff' 1).2 hs
  have h00 : hypRegCoeff (η : ℂ) η 1 0 = 1 := by simp [hypRegCoeff, riseProd]
  simp only [Finset.sum_range_one, h00, pow_zero, mul_one] at hs1
  have hg := (hasSum_geometric_of_lt_one hx0 hx1).mul_left (η ^ 2)
  rw [← div_eq_mul_inv] at hg
  rw [← hs1.tsum_eq]
  refine tsum_of_norm_bounded hg fun n => ?_
  have hr : ‖riseProd (η : ℂ) (n + 1)‖ ≤ η * (n + 1)! := by
    rw [riseProd_succ_left, norm_mul, norm_real, Real.norm_of_nonneg h0.le]
    gcongr
    have h2 : (riseProd 2 n : ℂ) = ((n + 1)! : ℂ) := by
      have := riseProd_succ_left 1 n
      rw [one_mul, riseProd_one, show (1 : ℂ) + 1 = 2 by norm_num] at this
      exact this.symm
    have h3 : ‖riseProd ((η : ℂ) + 1) n‖ ≤ ‖(riseProd 2 n : ℂ)‖ := by
      unfold riseProd
      rw [norm_prod, norm_prod]
      gcongr with i _
      rw [show (η : ℂ) + 1 + i = ((η + 1 + i : ℝ) : ℂ) by push_cast; rfl,
        show (2 : ℂ) + i = ((2 + i : ℝ) : ℂ) by push_cast; rfl, norm_real, norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      linarith
    rwa [h2, Complex.norm_natCast] at h3
  have hf : (0 : ℝ) < (n + 1)! := by exact_mod_cast Nat.factorial_pos _
  have hG : Gamma (1 + ((n + 1 : ℕ) : ℂ)) = ((n + 1)! : ℂ) := by
    rw [add_comm]; exact Complex.Gamma_nat_eq_factorial (n + 1)
  rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hx0, hypRegCoeff, hG, norm_div, norm_mul,
    norm_mul, Complex.norm_natCast]
  have h5 : ‖riseProd (η : ℂ) (n + 1)‖ * ‖riseProd (η : ℂ) (n + 1)‖ /
      ((n + 1)! * (n + 1)! : ℝ) ≤ η ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ (η * (n + 1)!) * (η * (n + 1)!) := by gcongr
      _ = _ := by ring
  have h6 : x ^ (n + 1) ≤ x ^ n := pow_le_pow_of_le_one hx0 hx1.le (Nat.le_succ n)
  gcongr

/-! ### The regularized integrals -/

/-- `∫₀^∞ t^{s−1}J₀(at)J₀(dt)dt` for `d ≠ a`, `0 < s < 1`. -/
theorem integral_ws_zero {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (had : d ≠ a) :
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ ∀ s : ℝ, 0 < s → s < 1 →
      IntegrableOn (wsIntegrand a d (1 - s) 0 0) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), wsIntegrand a d (1 - s) 0 0 t =
        Gamma ((s / 2 : ℝ) : ℂ) / ((2 : ℂ) ^ (1 - (s : ℂ)) * Gamma (1 - ((s / 2 : ℝ) : ℂ))) *
          ((max a d : ℝ) : ℂ) ^ (-(s : ℂ)) * hypRegSeries ((s / 2 : ℝ) : ℂ) ((s / 2 : ℝ) : ℂ) 1 x := by
  have key : ∀ a d : ℝ, 0 < a → a < d → ∀ s : ℝ, 0 < s → s < 1 →
      ∫ t in Ioi (0 : ℝ), wsIntegrand a d (1 - s) 0 0 t =
        Gamma ((s / 2 : ℝ) : ℂ) / ((2 : ℂ) ^ (1 - (s : ℂ)) * Gamma (1 - ((s / 2 : ℝ) : ℂ))) *
          (d : ℂ) ^ (-(s : ℂ)) *
            hypRegSeries ((s / 2 : ℝ) : ℂ) ((s / 2 : ℝ) : ℂ) 1 ((a ^ 2 / d ^ 2 : ℝ) : ℂ) := by
    intro a d ha had s hs0 hs1
    have hd := ha.trans had
    have c0 : 0 < (1 - (s : ℂ)).re := by simp; linarith
    have c1 : (1 - (s : ℂ)).re < ((0 : ℂ) + 0 + 1).re := by simp; linarith
    have hi := integrableOn_wsIntegrand ha hd (μ := 0) (ν := 0) c0 c1
    have h := tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id)
      (tendsto_integral_ws ha hd had.ne (by linarith) c1)
    rw [h, wsValue_eq ha had (by linarith) c1, wsRhs, cpow_zero, one_mul,
      show 1 / 2 * (0 : ℂ) + 1 / 2 * 0 - 1 / 2 * (1 - s) + 1 / 2 = ((s / 2 : ℝ) : ℂ) by
        push_cast; ring,
      show 1 / 2 * (0 : ℂ) - 1 / 2 * 0 + 1 / 2 * (1 - s) + 1 / 2 = 1 - ((s / 2 : ℝ) : ℂ) by
        push_cast; ring,
      show 1 / 2 * ((0 : ℂ) + 0 - (1 - s) + 1) = ((s / 2 : ℝ) : ℂ) by push_cast; ring,
      show 1 / 2 * ((0 : ℂ) - 0 - (1 - s) + 1) = ((s / 2 : ℝ) : ℂ) by push_cast; ring,
      show (0 : ℂ) - (1 - s) + 1 = s by ring, zero_add, cpow_neg]
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hint : ∀ s : ℝ, 0 < s → s < 1 → IntegrableOn (wsIntegrand a d (1 - s) 0 0) (Ioi 0) :=
    fun s hs0 hs1 => integrableOn_wsIntegrand ha hd (by simp; linarith) (by simp; linarith)
  rcases lt_or_gt_of_ne had with h | h
  · refine ⟨d ^ 2 / a ^ 2, by positivity, by rw [div_lt_one (by positivity)]; gcongr,
      fun s hs0 hs1 => ⟨hint s hs0 hs1, ?_⟩⟩
    rw [max_eq_left h.le, ← key d a hd h s hs0 hs1]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [wsIntegrand]; ring
  · refine ⟨a ^ 2 / d ^ 2, by positivity, by rw [div_lt_one (by positivity)]; gcongr,
      fun s hs0 hs1 => ⟨hint s hs0 hs1, ?_⟩⟩
    rw [max_eq_right h.le]; exact key a d ha h s hs0 hs1

/-- 10.22.65 for `b, c > 0` different from `a`: the value is `ln max(a, c) − ln max(a, b)`. -/
theorem integral_ws65_of_ne {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : b ≠ a)
    (hac : c ≠ a) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-1 : ℂ) * ws65 a b c t =
      Complex.log (max a c : ℝ) - Complex.log (max a b : ℝ) := by
  obtain ⟨x, hx0, hx1, hx⟩ := integral_ws_zero ha hb hab
  obtain ⟨y, hy0, hy1, hy⟩ := integral_ws_zero ha hc hac
  set mb := max a b with hmb
  set mc := max a c with hmc
  have hmb0 : 0 < mb := lt_max_of_lt_left ha
  have hmc0 : 0 < mc := lt_max_of_lt_left ha
  have hL := tendsto_integral_cpow_sub_one measurableSet_Ioi Subset.rfl
    (continuous_ws65 a b c).continuousOn
    (by have := integrableOn_ws65 ha hb.le hc.le (e := 1) (by norm_num) (by norm_num)
        simpa using this)
    (by have := integrableOn_ws65 ha hb.le hc.le (e := 3 / 4) (by norm_num) (by norm_num)
        refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
        simp only; congr 2; push_cast; ring)
  -- the values for `0 < s < 1`
  set H : ℝ → ℝ → ℂ := fun x s => hypRegSeries ((s / 2 : ℝ) : ℂ) ((s / 2 : ℝ) : ℂ) 1 x with hH
  have hval : ∀ s ∈ Ioo (0 : ℝ) 1, ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((s : ℂ) - 1) * ws65 a b c t =
      2 * Gamma (1 + (s : ℂ) / 2) / ((2 : ℂ) ^ (1 - (s : ℂ)) * Gamma (1 - (s : ℂ) / 2)) *
        ((s : ℂ)⁻¹ * ((mb : ℂ) ^ (-(s : ℂ)) - (mc : ℂ) ^ (-(s : ℂ))) +
          ((mb : ℂ) ^ (-(s : ℂ)) * ((s : ℂ)⁻¹ * (H x s - 1)) -
            (mc : ℂ) ^ (-(s : ℂ)) * ((s : ℂ)⁻¹ * (H y s - 1)))) := by
    intro s hs
    obtain ⟨i1, v1⟩ := hx s hs.1 hs.2
    obtain ⟨i2, v2⟩ := hy s hs.1 hs.2
    have e : ∀ t : ℝ, (t : ℂ) ^ ((s : ℂ) - 1) * ws65 a b c t =
        wsIntegrand a b (1 - s) 0 0 t - wsIntegrand a c (1 - s) 0 0 t := fun t => by
      rw [ws65, wsIntegrand, wsIntegrand, neg_sub]; ring
    simp only [e]
    rw [integral_sub i1 i2, v1, v2]
    have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.1.ne'
    have hG := Complex.Gamma_add_one (s / 2 : ℂ) (div_ne_zero hs0 two_ne_zero)
    rw [show 1 + (s : ℂ) / 2 = s / 2 + 1 by ring, hG, show ((s / 2 : ℝ) : ℂ) = (s : ℂ) / 2 by
      push_cast; rfl]
    simp only [hH]
    rw [show ((s / 2 : ℝ) : ℂ) = (s : ℂ) / 2 by push_cast; rfl]
    simp only [div_eq_mul_inv, mul_inv]
    field_simp
    ring
  -- the limits
  have hs0 : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [ofReal_zero] at this
  have l1 : Tendsto (fun s : ℝ => 2 * Gamma (1 + (s : ℂ) / 2) /
      ((2 : ℂ) ^ (1 - (s : ℂ)) * Gamma (1 - (s : ℂ) / 2))) (𝓝[>] 0) (𝓝 1) := by
    have g1 : ContinuousAt Gamma (1 : ℂ) := (Complex.differentiableAt_Gamma 1 fun m h => by
      have := congrArg re h; simp at this; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]).continuousAt
    have c1 : ContinuousAt (fun s : ℂ => 2 * Gamma (1 + s / 2) /
        ((2 : ℂ) ^ (1 - s) * Gamma (1 - s / 2))) 0 := by
      have d1 : ContinuousAt (fun s : ℂ => Gamma (1 + s / 2)) 0 :=
        ContinuousAt.comp (g := Gamma) (by simpa using g1) (by fun_prop)
      have d2 : ContinuousAt (fun s : ℂ => Gamma (1 - s / 2)) 0 :=
        ContinuousAt.comp (g := Gamma) (by simpa using g1) (by fun_prop)
      have d3 : ContinuousAt (fun s : ℂ => (2 : ℂ) ^ (1 - s)) 0 :=
        ((by fun_prop : Continuous fun s : ℂ => 1 - s).const_cpow (Or.inl two_ne_zero)).continuousAt
      exact (continuousAt_const.mul d1).div (d3.mul d2) (by simp)
    have h := c1.tendsto.comp hs0
    have hv : 2 * Gamma (1 + (0 : ℂ) / 2) / ((2 : ℂ) ^ (1 - (0 : ℂ)) * Gamma (1 - (0 : ℂ) / 2)) =
        1 := by simp
    rw [hv] at h
    exact h
  have l2 : ∀ m : ℝ, 0 < m → Tendsto (fun s : ℝ => (m : ℂ) ^ (-(s : ℂ))) (𝓝[>] 0) (𝓝 1) := by
    intro m hm
    have hc : Continuous fun s : ℂ => (m : ℂ) ^ (-s) :=
      continuous_neg.const_cpow (Or.inl (ofReal_ne_zero.2 hm.ne'))
    have h := (hc.tendsto 0).comp hs0
    rw [neg_zero, cpow_zero] at h
    exact h
  have l3 : Tendsto (fun s : ℝ => (s : ℂ)⁻¹ * ((mb : ℂ) ^ (-(s : ℂ)) - (mc : ℂ) ^ (-(s : ℂ))))
      (𝓝[>] 0) (𝓝 (Complex.log mc - Complex.log mb)) := by
    have hd : ∀ m : ℝ, 0 < m → HasDerivAt (fun s : ℂ => (m : ℂ) ^ (-s)) (-Complex.log m) 0 :=
      fun m hm => by
        have := (hasDerivAt_neg (0 : ℂ)).const_cpow (c := (m : ℂ))
          (Or.inl (ofReal_ne_zero.2 hm.ne'))
        simpa using this
    have h1 := ((hd mb hmb0).sub (hd mc hmc0)).comp_ofReal (z := (0 : ℝ)) |>.tendsto_slope_zero_right
    rw [show -Complex.log mb - -Complex.log mc = Complex.log mc - Complex.log mb by ring] at h1
    refine h1.congr fun s => ?_
    simp [real_smul]
  have l4 : ∀ x : ℝ, 0 ≤ x → x < 1 →
      Tendsto (fun s : ℝ => (s : ℂ)⁻¹ * (H x s - 1)) (𝓝[>] 0) (𝓝 0) := by
    intro x hx0 hx1
    have hx' : 0 < 1 - x := by linarith
    have hb : Tendsto (fun s : ℝ => s * (1 / (4 * (1 - x)))) (𝓝[>] 0) (𝓝 0) := by
      have h := ((by fun_prop : Continuous fun s : ℝ =>
        s * (1 / (4 * (1 - x)))).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [zero_mul] at h
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
    have h1 := norm_hypRegSeries_eta_le (η := s / 2) (by linarith [hs.1]) (by linarith [hs.2]) hx0 hx1
    have hs0 : 0 < s := hs.1
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hs.1.le]
    calc _ ≤ s⁻¹ * ((s / 2) ^ 2 / (1 - x)) := by gcongr
      _ = _ := by field_simp; norm_num
  have hR := l1.mul (l3.add (((l2 mb hmb0).mul (l4 x hx0 hx1)).sub
    ((l2 mc hmc0).mul (l4 y hy0 hy1))))
  rw [mul_zero, sub_zero, add_zero, one_mul] at hR
  refine tendsto_nhds_unique hL (hR.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs using (hval s hs).symm

/-! ### DLMF 10.22.65 -/

theorem tendsto_integral_ws65 {a : ℝ} (ha : 0 < a) {b c : ℝ} {β γ : ℕ → ℝ} {B : ℝ}
    (hβ : ∀ k, β k ∈ Icc 0 B) (hγ : ∀ k, γ k ∈ Icc 0 B) (hb : Tendsto β atTop (𝓝 b))
    (hc : Tendsto γ atTop (𝓝 c)) :
    Tendsto (fun k => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-1 : ℂ) * ws65 a (β k) (γ k) t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-1 : ℂ) * ws65 a b c t)) := by
  obtain ⟨g, hg, hgb⟩ := exists_ws65_dom ha ((hβ 0).1.trans (hβ 0).2) (e := 1) (by norm_num)
    (by norm_num)
  simp only [ofReal_one] at hgb
  refine tendsto_integral_of_dominated_convergence g (fun k => ((ws_continuousOn_cpow _).mul
    (continuous_ws65 a (β k) (γ k)).continuousOn).aestronglyMeasurable measurableSet_Ioi) hg
    (fun k => ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      hgb _ (hβ k) _ (hγ k) t ht) (Eventually.of_forall fun t => ?_)
  have h1 : ∀ {β : ℕ → ℝ} {b : ℝ}, Tendsto β atTop (𝓝 b) →
      Tendsto (fun k => besselJ 0 ((β k : ℂ) * t)) atTop (𝓝 (besselJ 0 ((b : ℂ) * t))) := by
    intro β b hb
    have := (continuous_besselJ_zero_ofReal.tendsto (b * t)).comp (hb.mul_const t)
    simp only [Function.comp_def, ofReal_mul] at this
    exact this
  exact ((((h1 hb).sub (h1 hc)).const_mul _)).const_mul _

/-- **DLMF 10.22.65**: for `a > 0`, `0 ≤ b < a`, `c > 0`,
`∫₀^∞ J₀(at)(J₀(bt) − J₀(ct))dt/t = 0` if `c ≤ a`, and `= ln(c/a)` if `a ≤ c`
(absolutely convergent, `integrableOn_ws65`). -/
theorem dlmf_10_22_65 {a b c : ℝ} (hb : 0 ≤ b) (hab : b < a) (hc : 0 < c) :
    (c ≤ a → ∫ t in Ioi (0 : ℝ), besselJ 0 (a * t) * (besselJ 0 (b * t) - besselJ 0 (c * t)) / t =
      0) ∧
    (a ≤ c → ∫ t in Ioi (0 : ℝ), besselJ 0 (a * t) * (besselJ 0 (b * t) - besselJ 0 (c * t)) / t =
      (Real.log (c / a) : ℝ)) := by
  have ha : 0 < a := hb.trans_lt hab
  have e : ∫ t in Ioi (0 : ℝ), besselJ 0 (a * t) * (besselJ 0 (b * t) - besselJ 0 (c * t)) / t =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-1 : ℂ) * ws65 a b c t := by
    congr 1; funext t; rw [cpow_neg_one, ws65]; ring
  rw [e]
  have hk : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1 + 1) ∧ 1 / ((k : ℝ) + 1 + 1) < 1 := fun k => by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]; linarith
  have hk0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1 + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun k => ?_
    simp only [Function.comp_apply]; push_cast; rfl
  set β : ℕ → ℝ := fun k => b + (a - b) * (1 / ((k : ℝ) + 1 + 1)) with hβ
  have hβl : Tendsto β atTop (𝓝 b) := by
    have h := (hk0.const_mul (a - b)).const_add b
    rwa [mul_zero, add_zero] at h
  have hβ1 : ∀ k, 0 < β k ∧ β k < a := fun k => by
    have h1 := hk k
    have h2 : 0 < (a - b) * (1 / ((k : ℝ) + 1 + 1)) := mul_pos (by linarith) h1.1
    have h3 : (a - b) * (1 / ((k : ℝ) + 1 + 1)) < (a - b) * 1 :=
      mul_lt_mul_of_pos_left h1.2 (by linarith)
    simp only [hβ]; constructor <;> linarith
  constructor
  · intro hca
    set γ : ℕ → ℝ := fun k => c - c * (1 / ((k : ℝ) + 1 + 1)) with hγ
    have hγl : Tendsto γ atTop (𝓝 c) := by
      have h := (hk0.const_mul c).const_sub c
      rwa [mul_zero, sub_zero] at h
    have hγ1 : ∀ k, 0 < γ k ∧ γ k < a := fun k => by
      have h1 := hk k
      have h2 : 0 < c * (1 / ((k : ℝ) + 1 + 1)) := mul_pos hc h1.1
      have h3 : c * (1 / ((k : ℝ) + 1 + 1)) < c * 1 := mul_lt_mul_of_pos_left h1.2 hc
      simp only [hγ]; constructor <;> linarith
    have h := tendsto_integral_ws65 ha (fun k => ⟨(hβ1 k).1.le, (hβ1 k).2.le⟩)
      (fun k => ⟨(hγ1 k).1.le, (hγ1 k).2.le⟩) hβl hγl
    refine tendsto_nhds_unique h (tendsto_const_nhds.congr fun k => ?_)
    rw [integral_ws65_of_ne ha (hβ1 k).1 (hγ1 k).1 (hβ1 k).2.ne (hγ1 k).2.ne,
      max_eq_left (hβ1 k).2.le, max_eq_left (hγ1 k).2.le, sub_self]
  · intro hac
    set γ : ℕ → ℝ := fun k => c + 1 / ((k : ℝ) + 1 + 1) with hγ
    have hγl : Tendsto γ atTop (𝓝 c) := by
      have h := hk0.const_add c
      rwa [add_zero] at h
    have hγ1 : ∀ k, a < γ k ∧ γ k < c + 1 := fun k => by
      have h1 := hk k
      simp only [hγ]; constructor <;> linarith [h1.1, h1.2]
    have h := tendsto_integral_ws65 ha (B := c + 1)
      (fun k => ⟨(hβ1 k).1.le, by linarith [(hβ1 k).2]⟩)
      (fun k => ⟨(ha.trans (hγ1 k).1).le, (hγ1 k).2.le⟩) hβl hγl
    have hlog : Tendsto (fun k => (((Real.log (γ k) - Real.log a : ℝ)) : ℂ)) atTop
        (𝓝 ((Real.log c - Real.log a : ℝ) : ℂ)) :=
      (continuous_ofReal.tendsto _).comp (((Real.continuousAt_log hc.ne').tendsto.comp
        hγl).sub_const _)
    rw [Real.log_div hc.ne' ha.ne']
    refine tendsto_nhds_unique h (hlog.congr fun k => ?_)
    rw [integral_ws65_of_ne ha (hβ1 k).1 (ha.trans (hγ1 k).1) (hβ1 k).2.ne (hγ1 k).1.ne',
      max_eq_left (hβ1 k).2.le, max_eq_right (hγ1 k).1.le, ← ofReal_log ha.le,
      ← ofReal_log (ha.trans (hγ1 k).1).le]
    push_cast; rfl

end Azurite.DLMF
