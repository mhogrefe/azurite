/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section10Scorer
public import Azurite.Texts.DLMF.Chapter9.Section8Phase

@[expose] public section

/-!
# DLMF §9.10(ii): asymptotics of the integrals on the negative axis (9.10.6, 9.10.7)

For a solution `A` of Airy's equation bounded on `(−∞, 0]`, three integrations by parts with
`A = A″/t` give, for `a ≤ b < 0`,

  `∫_a^b A = [A′/t + A/t² + 2A′/t⁴]_a^b + 8 ∫_a^b A′/t⁵`,

and the energy bound `|A′(−t)| ≤ c√t` makes the boundary term at `a → −∞` vanish and the remainder
`O(|b|^{−3})`. The leading term `A′(b)/b` is then read off from 9.7.10 and 9.7.12 on the real axis.

**Erratum.** DLMF 9.10.7 prints `+π^{−1/2}(−x)^{−3/4} sin(⅔(−x)^{3/2} + π/4)`; the true leading
term has a minus sign (`dlmf_9_10_7`), and the printed form fails (`dlmf_9_10_7_printed_false`).
-/

open Complex Filter Topology Set MeasureTheory Asymptotics
open scoped Real

namespace Azurite.DLMF

section Generic

variable {A AD : ℝ → ℝ} (hA : ∀ x, HasDerivAt A (AD x) x) (hAD : ∀ x, HasDerivAt AD (x * A x) x)
  {B : ℝ} (hB : ∀ x ≤ 0, |A x| ≤ B)

/-- The boundary term of the three integrations by parts. -/
noncomputable def ibpF (A AD : ℝ → ℝ) (t : ℝ) : ℝ := AD t / t + A t / t ^ 2 + 2 * AD t / t ^ 4

include hA hAD in
theorem integral_eq_ibpF {a b : ℝ} (hab : a ≤ b) (hb : b < 0) :
    ∫ t in a..b, A t = ibpF A AD b - ibpF A AD a + 8 * ∫ t in a..b, AD t / t ^ 5 := by
  have hcA := continuous_of_hasDerivAt' hA
  have hcD := continuous_of_hasDerivAt' hAD
  have hne : ∀ t ∈ uIcc a b, t ≠ 0 := fun t ht => by
    rw [uIcc_of_le hab] at ht; linarith [ht.2]
  have hd : ∀ t ∈ uIcc a b, HasDerivAt (ibpF A AD) (A t - 8 * (AD t / t ^ 5)) t := by
    intro t ht
    have h0 := hne t ht
    have h1 := (hAD t).div (hasDerivAt_id t) h0
    have h2 := (hA t).div ((hasDerivAt_id t).pow 2) (pow_ne_zero 2 h0)
    have h3 := ((hAD t).const_mul 2).div ((hasDerivAt_id t).pow 4) (pow_ne_zero 4 h0)
    have := (h1.add h2).add h3
    refine this.congr_deriv ?_
    simp only [Pi.pow_apply, id]
    field_simp
    ring
  have hc5 : ContinuousOn (fun t => AD t / t ^ 5) (uIcc a b) :=
    hcD.continuousOn.div (by fun_prop) fun t ht => pow_ne_zero 5 (hne t ht)
  have hcont : ContinuousOn (fun t => A t - 8 * (AD t / t ^ 5)) (uIcc a b) :=
    hcA.continuousOn.sub (hc5.const_smul (8 : ℝ))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  rw [intervalIntegral.integral_sub (hcA.intervalIntegrable a b)
    (hc5.intervalIntegrable.const_mul 8), intervalIntegral.integral_const_mul] at h
  linarith

include hA hAD hB in
theorem abs_deriv_le_neg {t : ℝ} (ht : t ≤ -1) : |AD t| ≤ (|AD 0| + B) * (-t) := by
  have h := abs_neg_deriv_le_sqrt hA hAD hB (t := -t) (by linarith)
  rw [neg_neg] at h
  have hc : 0 ≤ |AD 0| + B := by have := (abs_nonneg _).trans (hB 0 le_rfl); positivity
  have hs : Real.sqrt (-t) ≤ -t := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  exact h.trans (mul_le_mul_of_nonneg_left hs hc)

include hA hAD hB in
theorem abs_integral_ibp_rem_le {a b : ℝ} (hab : a ≤ b) (hb : b ≤ -1) :
    |∫ t in a..b, AD t / t ^ 5| ≤ (|AD 0| + B) / (3 * (-b) ^ 3) := by
  set c := |AD 0| + B
  have hc : 0 ≤ c := by have := (abs_nonneg _).trans (hB 0 le_rfl); positivity
  have hle : ∀ t ∈ Ioc a b, ‖AD t / t ^ 5‖ ≤ c / t ^ 4 := fun t ht => by
    have ht1 : t ≤ -1 := ht.2.trans hb
    have h := abs_deriv_le_neg hA hAD hB ht1
    have ht0 : 0 < -t := by linarith
    rw [Real.norm_eq_abs, abs_div, show |t ^ 5| = (-t) ^ 5 by
      rw [abs_pow, abs_of_neg (by linarith : t < 0)]]
    rw [div_le_div_iff₀ (pow_pos ht0 5) (by rw [show t ^ 4 = (-t) ^ 4 by ring]; positivity)]
    calc |AD t| * t ^ 4 ≤ c * (-t) * t ^ 4 := mul_le_mul_of_nonneg_right h (by positivity)
      _ = c * (-t) ^ 5 := by ring
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hab
    (ae_of_all _ fun t ht => hle t ht) ?_
  · rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun t : ℝ => -(c / (3 * t ^ 3))) (c / t ^ 4) t := by
      intro t ht
      rw [uIcc_of_le hab] at ht
      have h0 : t ≠ 0 := by linarith [ht.2]
      have := (((hasDerivAt_id t).pow 3).const_mul 3).inv (by simp [h0])
      have := (this.const_mul c).neg
      refine this.congr_deriv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      · simp only [Pi.pow_apply, id]; field_simp; ring
      · simp [div_eq_mul_inv]
    have hcont : ContinuousOn (fun t : ℝ => c / t ^ 4) (uIcc a b) :=
      continuousOn_const.div (by fun_prop) fun t ht => by
        rw [uIcc_of_le hab] at ht; exact pow_ne_zero 4 (by linarith [ht.2])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    have ha : a < 0 := by linarith
    have hb0 : b < 0 := by linarith
    have ha0 : 0 < -a := by linarith
    have h1 : 0 ≤ c / (3 * (-a) ^ 3) := by positivity
    have e1 : -(c / (3 * b ^ 3)) = c / (3 * (-b) ^ 3) := by
      rw [show (-b) ^ 3 = -(b ^ 3) by ring]; field_simp
    have e2 : -(c / (3 * a ^ 3)) = c / (3 * (-a) ^ 3) := by
      rw [show (-a) ^ 3 = -(a ^ 3) by ring]; field_simp
    rw [e1, e2]; linarith
  · refine (ContinuousOn.intervalIntegrable ?_)
    exact continuousOn_const.div (by fun_prop) fun t ht => by
      rw [uIcc_of_le hab] at ht; exact pow_ne_zero 4 (by linarith [ht.2])

include hA hAD hB in
theorem tendsto_ibpF_neg : Tendsto (fun R : ℝ => ibpF A AD (-R)) atTop (𝓝 0) := by
  set c := |AD 0| + B
  have hc : 0 ≤ c := by have := (abs_nonneg _).trans (hB 0 le_rfl); positivity
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 le_rfl)
  have hb : ∀ᶠ R : ℝ in atTop, ‖ibpF A AD (-R)‖ ≤ (3 * c + B) * (Real.sqrt R)⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with R hR
    have hR0 : 0 < R := by linarith
    have hs : 0 < Real.sqrt R := Real.sqrt_pos.2 hR0
    have hs1 : 1 ≤ Real.sqrt R := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hR
    have hss : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR0.le
    have hD := abs_neg_deriv_le_sqrt hA hAD hB hR
    have hA' := hB (-R) (by linarith)
    rw [Real.norm_eq_abs, ibpF]
    have e1 : |AD (-R) / -R| ≤ c / Real.sqrt R := by
      rw [abs_div, abs_neg, abs_of_pos hR0, div_le_div_iff₀ hR0 hs]
      calc |AD (-R)| * Real.sqrt R ≤ c * Real.sqrt R * Real.sqrt R :=
            mul_le_mul_of_nonneg_right hD hs.le
        _ = c * R := by rw [mul_assoc, ← sq, hss]
    have e2 : |A (-R) / (-R) ^ 2| ≤ B / Real.sqrt R := by
      rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (-R) ^ 2), neg_sq,
        div_le_div_iff₀ (by positivity) hs]
      calc |A (-R)| * Real.sqrt R ≤ B * Real.sqrt R := mul_le_mul_of_nonneg_right hA' hs.le
        _ ≤ B * R ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hB0
          nlinarith
    have e3 : |2 * AD (-R) / (-R) ^ 4| ≤ 2 * c / Real.sqrt R := by
      have h4 : (-R) ^ 4 = R ^ 4 := by ring
      rw [h4, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ R ^ 4), abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_div_iff₀ (by positivity) hs]
      have hR4 : Real.sqrt R ^ 2 ≤ R ^ 4 := by
        rw [hss]; simpa using pow_le_pow_right₀ hR (by norm_num : 1 ≤ 4)
      calc 2 * |AD (-R)| * Real.sqrt R ≤ 2 * (c * Real.sqrt R) * Real.sqrt R := by gcongr
        _ = 2 * c * Real.sqrt R ^ 2 := by ring
        _ ≤ 2 * c * R ^ 4 := by gcongr
    calc |AD (-R) / -R + A (-R) / (-R) ^ 2 + 2 * AD (-R) / (-R) ^ 4|
        ≤ |AD (-R) / -R| + |A (-R) / (-R) ^ 2| + |2 * AD (-R) / (-R) ^ 4| := abs_add_three _ _ _
      _ ≤ c / Real.sqrt R + B / Real.sqrt R + 2 * c / Real.sqrt R := by linarith
      _ = (3 * c + B) * (Real.sqrt R)⁻¹ := by ring
  refine squeeze_zero_norm' hb ?_
  have := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul (3 * c + B)
  simpa using this

include hA hAD hB in
/-- `∫_{−∞}^b A = A′(b)/b + A(b)/b² + 2A′(b)/b⁴ + O(|b|^{−3})`. -/
theorem abs_head_sub_ibpF_le {L : ℝ} (hL : Tendsto (fun R : ℝ => ∫ t in (-R)..0, A t) atTop (𝓝 L))
    {b : ℝ} (hb : b ≤ -1) :
    |L + (∫ t in (0 : ℝ)..b, A t) - ibpF A AD b| ≤ 8 * ((|AD 0| + B) / (3 * (-b) ^ 3)) := by
  have hcA := continuous_of_hasDerivAt' hA
  have hF := tendsto_ibpF_neg hA hAD hB
  have hlim : Tendsto (fun R : ℝ => |(∫ t in (-R)..0, A t) + (∫ t in (0 : ℝ)..b, A t) -
      ibpF A AD b| - |ibpF A AD (-R)|) atTop
      (𝓝 (|L + (∫ t in (0 : ℝ)..b, A t) - ibpF A AD b| - |0|)) :=
    (((hL.add_const _).sub_const _).abs).sub hF.abs
  rw [abs_zero, sub_zero] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (-b)] with R hR
  have hab : -R ≤ b := by linarith
  rw [intervalIntegral.integral_add_adjacent_intervals (hcA.intervalIntegrable _ _)
    (hcA.intervalIntegrable _ _), integral_eq_ibpF hA hAD hab (by linarith)]
  have h := abs_integral_ibp_rem_le hA hAD hB hab hb
  have : ibpF A AD b - ibpF A AD (-R) + 8 * (∫ t in (-R)..b, AD t / t ^ 5) - ibpF A AD b =
      -ibpF A AD (-R) + 8 * ∫ t in (-R)..b, AD t / t ^ 5 := by ring
  rw [this]
  have h2 := abs_add_le (-ibpF A AD (-R)) (8 * ∫ t in (-R)..b, AD t / t ^ 5)
  rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h2
  linarith

end Generic

/-! ### Quarter powers and the algebraic core -/

theorem quarter_pow {y : ℝ} (hy : 0 < y) (n : ℕ) : (y ^ (1 / 4 : ℝ)) ^ n = y ^ ((n : ℝ) / 4) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]; ring_nf

theorem quarter_facts {y : ℝ} (hy : 0 < y) :
    y = (y ^ (1 / 4 : ℝ)) ^ 4 ∧ Real.sqrt y = (y ^ (1 / 4 : ℝ)) ^ 2 ∧
      y ^ (3 / 2 : ℝ) = (y ^ (1 / 4 : ℝ)) ^ 6 ∧ y ^ (-(3 / 4) : ℝ) = ((y ^ (1 / 4 : ℝ)) ^ 3)⁻¹ ∧
      y ^ (-(9 / 4) : ℝ) = ((y ^ (1 / 4 : ℝ)) ^ 9)⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [quarter_pow hy]; norm_num
  · rw [quarter_pow hy, Real.sqrt_eq_rpow]; norm_num
  · rw [quarter_pow hy]; norm_num
  · rw [quarter_pow hy, Real.rpow_neg hy.le]; norm_num
  · rw [quarter_pow hy, Real.rpow_neg hy.le]; norm_num

theorem one_le_quarter {y : ℝ} (hy : 1 ≤ y) : 1 ≤ y ^ (1 / 4 : ℝ) :=
  Real.one_le_rpow hy (by norm_num)

/-- The algebra behind 9.10.6/9.10.7: combine the three boundary terms with the remainder. -/
theorem neg_asym_core {y q ξ ADv Av σ V E W c Hm : ℝ} (hq : 1 ≤ q) (hyq : y = q ^ 4)
    (hξ : ξ = 2 / 3 * q ^ 6) (h1 : |Real.sqrt π / q * ADv - σ| ≤ V / ξ + E / ξ ^ 2)
    (h2 : |Real.sqrt π * q * Av| ≤ W) (h3 : |ADv| ≤ c * q ^ 2)
    (h4 : |Hm - (ADv / -y + Av / (-y) ^ 2 + 2 * ADv / (-y) ^ 4)| ≤ 8 * (c / (3 * y ^ 3)))
    (hE : 0 ≤ E) (hc : 0 ≤ c) :
    |Hm - -σ / (Real.sqrt π * q ^ 3)| ≤
      (8 * c / 3 + (3 * V / 2 + 9 * E / 4) / Real.sqrt π + W / Real.sqrt π + 2 * c) / q ^ 9 := by
  subst hyq hξ
  have hq0 : 0 < q := by linarith
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have hq6 : q ^ 6 ≤ q ^ 12 := pow_le_pow_right₀ hq (by norm_num)
  have hq9 : q ^ 9 ≤ q ^ 12 := pow_le_pow_right₀ hq (by norm_num)
  have hq9' : q ^ 9 ≤ q ^ 14 := pow_le_pow_right₀ hq (by norm_num)
  -- the four pieces
  have eT1 : ADv / -q ^ 4 + σ / (Real.sqrt π * q ^ 3) =
      -(Real.sqrt π / q * ADv - σ) / (Real.sqrt π * q ^ 3) := by field_simp; ring
  have bT1 : |ADv / -q ^ 4 + σ / (Real.sqrt π * q ^ 3)| ≤
      (3 * V / 2 + 9 * E / 4) / Real.sqrt π / q ^ 9 := by
    rw [eT1, abs_div, abs_neg, abs_of_pos (by positivity : 0 < Real.sqrt π * q ^ 3)]
    have hV' : V / (2 / 3 * q ^ 6) = 3 * V / 2 / q ^ 6 := by field_simp
    have hE' : E / (2 / 3 * q ^ 6) ^ 2 ≤ 9 * E / 4 / q ^ 6 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hq6 hE]
    calc |Real.sqrt π / q * ADv - σ| / (Real.sqrt π * q ^ 3)
        ≤ (3 * V / 2 / q ^ 6 + 9 * E / 4 / q ^ 6) / (Real.sqrt π * q ^ 3) := by
          gcongr; linarith
      _ = (3 * V / 2 + 9 * E / 4) / Real.sqrt π / q ^ 9 := by field_simp
  have bT2 : |Av / (-q ^ 4) ^ 2| ≤ W / Real.sqrt π / q ^ 9 := by
    have e : Av / (-q ^ 4) ^ 2 = (Real.sqrt π * q * Av) / (Real.sqrt π * q ^ 9) := by
      field_simp
    rw [e, abs_div, abs_of_pos (by positivity : 0 < Real.sqrt π * q ^ 9)]
    calc |Real.sqrt π * q * Av| / (Real.sqrt π * q ^ 9) ≤ W / (Real.sqrt π * q ^ 9) := by gcongr
      _ = W / Real.sqrt π / q ^ 9 := by rw [div_div]
  have bT3 : |2 * ADv / (-q ^ 4) ^ 4| ≤ 2 * c / q ^ 9 := by
    rw [show (-q ^ 4) ^ 4 = q ^ 16 by ring, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity : 0 < q ^ 16), div_le_div_iff₀ (by positivity) (by positivity)]
    calc 2 * |ADv| * q ^ 9 ≤ 2 * (c * q ^ 2) * q ^ 9 := by gcongr
      _ = 2 * c * q ^ 11 := by ring
      _ ≤ 2 * c * q ^ 16 := by gcongr; norm_num
  have bH : 8 * (c / (3 * (q ^ 4) ^ 3)) ≤ 8 * c / 3 / q ^ 9 := by
    rw [show (q ^ 4) ^ 3 = q ^ 12 by ring, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hq9 hc]
  have key : Hm - -σ / (Real.sqrt π * q ^ 3) =
      (Hm - (ADv / -q ^ 4 + Av / (-q ^ 4) ^ 2 + 2 * ADv / (-q ^ 4) ^ 4)) +
        (ADv / -q ^ 4 + σ / (Real.sqrt π * q ^ 3)) + Av / (-q ^ 4) ^ 2 +
          2 * ADv / (-q ^ 4) ^ 4 := by ring
  rw [key]
  have t1 := abs_add_le (Hm - (ADv / -q ^ 4 + Av / (-q ^ 4) ^ 2 + 2 * ADv / (-q ^ 4) ^ 4) +
    (ADv / -q ^ 4 + σ / (Real.sqrt π * q ^ 3)) + Av / (-q ^ 4) ^ 2) (2 * ADv / (-q ^ 4) ^ 4)
  have t2 := abs_add_three (Hm - (ADv / -q ^ 4 + Av / (-q ^ 4) ^ 2 + 2 * ADv / (-q ^ 4) ^ 4))
    (ADv / -q ^ 4 + σ / (Real.sqrt π * q ^ 3)) (Av / (-q ^ 4) ^ 2)
  have : (8 * c / 3 + (3 * V / 2 + 9 * E / 4) / Real.sqrt π + W / Real.sqrt π + 2 * c) / q ^ 9 =
      8 * c / 3 / q ^ 9 + (3 * V / 2 + 9 * E / 4) / Real.sqrt π / q ^ 9 + W / Real.sqrt π / q ^ 9 +
        2 * c / q ^ 9 := by ring
  rw [this]
  linarith

/-- The generic negative-axis estimate: if `√π y^{−1/4} A′(−y) = σ(y) + O(1/ξ)` and
`√π y^{1/4} A(−y)` is bounded, then `∫_{−∞}^{−y} A = −σ(y)/(√π y^{3/4}) + O(y^{−9/4})`. -/
theorem neg_head_asym {A AD : ℝ → ℝ} (hA : ∀ x, HasDerivAt A (AD x) x)
    (hAD : ∀ x, HasDerivAt AD (x * A x) x) {B : ℝ} (hB : ∀ x ≤ 0, |A x| ≤ B) {L : ℝ}
    (hL : Tendsto (fun R : ℝ => ∫ t in (-R)..0, A t) atTop (𝓝 L)) {σ : ℝ → ℝ} {V E W : ℝ}
    (hE : 0 ≤ E)
    (h1 : ∀ y, 1 ≤ y → |Real.sqrt π / y ^ (1 / 4 : ℝ) * AD (-y) - σ y| ≤ V / airyXi y + E / airyXi y ^ 2)
    (h2 : ∀ y, 1 ≤ y → |Real.sqrt π * y ^ (1 / 4 : ℝ) * A (-y)| ≤ W) :
    ∃ K, ∀ y, 1 ≤ y → |L + (∫ t in (0 : ℝ)..(-y), A t) - -σ y / Real.sqrt π * y ^ (-(3 / 4) : ℝ)| ≤
      K * y ^ (-(9 / 4) : ℝ) := by
  set c := |AD 0| + B
  have hc : 0 ≤ c := by have := (abs_nonneg _).trans (hB 0 le_rfl); positivity
  refine ⟨8 * c / 3 + (3 * V / 2 + 9 * E / 4) / Real.sqrt π + W / Real.sqrt π + 2 * c,
    fun y hy => ?_⟩
  have hy0 : 0 < y := by linarith
  obtain ⟨e4, e2, e6, e34, e94⟩ := quarter_facts hy0
  set q := y ^ (1 / 4 : ℝ) with hq
  have hq1 : 1 ≤ q := one_le_quarter hy
  have hξ : airyXi y = 2 / 3 * q ^ 6 := by rw [airyXi, e6]
  have hH := abs_head_sub_ibpF_le hA hAD hB hL (b := -y) (by linarith)
  rw [neg_neg, ibpF] at hH
  have h3 : |AD (-y)| ≤ c * q ^ 2 := by rw [← e2]; exact abs_neg_deriv_le_sqrt hA hAD hB hy
  have := neg_asym_core hq1 e4 hξ (h1 y hy) (h2 y hy) h3 hH hE hc
  rw [e34, e94]
  convert this using 2
  · field_simp
  · field_simp

/-! ### Ai and Bi -/

theorem two_thirds_le_airyXi {y : ℝ} (hy : 1 ≤ y) : 2 / 3 ≤ airyXi y := by
  unfold airyXi
  have := Real.one_le_rpow hy (by norm_num : (0 : ℝ) ≤ 3 / 2)
  linarith

theorem approx_h1 {X σ w V M : ℝ} (h : |X - (σ + w)| ≤ M) (hw : |w| ≤ V) : |X - σ| ≤ V + M := by
  have := abs_add_le (X - (σ + w)) w
  rw [show X - (σ + w) + w = X - σ by ring] at this
  linarith

theorem approx_h2 {X a w M : ℝ} (h : |X - (a + w)| ≤ M) (ha : |a| ≤ 1) : |X| ≤ 1 + |w| + M := by
  have := abs_add_three (X - (a + w)) a w
  rw [show X - (a + w) + a + w = X by ring] at this
  linarith

theorem abs_mul_div_le {b U ξ : ℝ} (hb : |b| ≤ 1) (hξ : 0 < ξ) : |b * (U / ξ)| ≤ |U| / ξ := by
  rw [abs_mul, abs_div, abs_of_pos hξ]
  exact mul_le_of_le_one_left (by positivity) hb

theorem err_rewrite (N ξ : ℝ) : N / (ξ ^ 2 * (1 / 2) ^ 6 * Real.sqrt (1 / 2)) =
    N / ((1 / 2) ^ 6 * Real.sqrt (1 / 2)) / ξ ^ 2 := by
  rw [div_div]; ring_nf

theorem err_nonneg {N : ℝ} (hN : 0 ≤ N) : 0 ≤ N / ((1 / 2) ^ 6 * Real.sqrt (1 / 2)) := by positivity

theorem err_le {E ξ : ℝ} (hE : 0 ≤ E) (hξ : 2 / 3 ≤ ξ) : E / ξ ^ 2 ≤ 9 * E / 4 := by
  have h2 : 4 / 9 ≤ ξ ^ 2 := by nlinarith
  rw [div_le_iff₀ (by positivity)]; nlinarith [mul_le_mul_of_nonneg_left h2 hE]

theorem frac_le {U ξ : ℝ} (hξ : 2 / 3 ≤ ξ) : |U| / ξ ≤ 3 * |U| / 2 := by
  rw [div_le_iff₀ (by linarith)]; nlinarith [abs_nonneg U]

theorem airyAi_head_asym : ∃ K, ∀ y, 1 ≤ y →
    |2 / 3 + (∫ t in (0 : ℝ)..(-y), Airy.Ai t) -
      -Real.sin (airyXi y - π / 4) / Real.sqrt π * y ^ (-(3 / 4) : ℝ)| ≤ K * y ^ (-(9 / 4) : ℝ) := by
  have hN1 : 0 ≤ airyU 2 + 7 / 6 * airyU 1 := by have := airyU_pos 2; have := airyU_pos 1; positivity
  have hN2 : 0 ≤ airyU 2 := (airyU_pos 2).le
  refine neg_head_asym Airy.hasDerivAt_Ai Airy.hasDerivAt_AiD airyAi_neg_bounded dlmf_9_10_11_neg
    (V := |airyV 1|) (W := 1 + 3 * |airyU 1| / 2 + 9 * (airyU 2 / ((1 / 2) ^ 6 * Real.sqrt (1 / 2))) / 4)
    (err_nonneg hN1) (fun y hy => ?_) (fun y hy => ?_)
  · have hξ := airyXi_pos (by linarith : (0 : ℝ) < y)
    have h := airyAiD_neg_real_approx (by linarith : (0 : ℝ) < y)
    rw [err_rewrite, sub_eq_add_neg _ (Real.cos _ * _), ← neg_mul] at h
    exact approx_h1 h (abs_mul_div_le (by rw [abs_neg]; exact Real.abs_cos_le_one _) hξ)
  · have hξ := two_thirds_le_airyXi hy
    have h := airyAi_neg_real_approx (by linarith : (0 : ℝ) < y)
    rw [err_rewrite] at h
    have h' := approx_h2 h (Real.abs_cos_le_one _)
    have hw := abs_mul_div_le (U := airyU 1) (ξ := airyXi y) (Real.abs_sin_le_one (airyXi y - π / 4)) (by linarith)
    have := frac_le (U := airyU 1) hξ
    have := err_le (err_nonneg hN2) hξ
    linarith

theorem airyBi_head_asym : ∃ K, ∀ y, 1 ≤ y →
    |0 + (∫ t in (0 : ℝ)..(-y), Airy.Bi t) -
      -Real.cos (airyXi y - π / 4) / Real.sqrt π * y ^ (-(3 / 4) : ℝ)| ≤ K * y ^ (-(9 / 4) : ℝ) := by
  have hN1 : 0 ≤ airyU 2 + 7 / 6 * airyU 1 := by have := airyU_pos 2; have := airyU_pos 1; positivity
  have hN2 : 0 ≤ airyU 2 := (airyU_pos 2).le
  refine neg_head_asym Airy.hasDerivAt_Bi Airy.hasDerivAt_BiD airyBi_neg_bounded dlmf_9_10_12
    (V := |airyV 1|) (W := 1 + 3 * |airyU 1| / 2 + 9 * (airyU 2 / ((1 / 2) ^ 6 * Real.sqrt (1 / 2))) / 4)
    (err_nonneg hN1) (fun y hy => ?_) (fun y hy => ?_)
  · have hξ := airyXi_pos (by linarith : (0 : ℝ) < y)
    have h := airyBiD_neg_real_approx (by linarith : (0 : ℝ) < y)
    rw [err_rewrite] at h
    exact approx_h1 h (abs_mul_div_le (Real.abs_sin_le_one _) hξ)
  · have hξ := two_thirds_le_airyXi hy
    have h := airyBi_neg_real_approx (by linarith : (0 : ℝ) < y)
    rw [err_rewrite] at h
    have h' := approx_h2 h (by rw [abs_neg]; exact Real.abs_sin_le_one _)
    have hw := abs_mul_div_le (U := airyU 1) (ξ := airyXi y) (Real.abs_cos_le_one (airyXi y - π / 4)) (by linarith)
    have := frac_le (U := airyU 1) hξ
    have := err_le (err_nonneg hN2) hξ
    linarith

theorem isBigO_atBot_of_neg {f : ℝ → ℝ} {K : ℝ}
    (h : ∀ y, 1 ≤ y → |f (-y)| ≤ K * y ^ (-(9 / 4) : ℝ)) :
    f =O[atBot] fun x : ℝ => |x| ^ (-(9 / 4) : ℝ) := by
  refine IsBigO.of_bound K ?_
  filter_upwards [eventually_le_atBot (-1)] with x hx
  have := h (-x) (by linarith)
  rw [neg_neg] at this
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _),
    abs_of_neg (by linarith : x < 0)]
  exact this

/-- **DLMF 9.10.6**: `∫_{−∞}^x Ai(t) dt = π^{−1/2}(−x)^{−3/4} cos(⅔(−x)^{3/2} + π/4) + O(|x|^{−9/4})`
as `x → −∞` (`∫_{−∞}^x Ai = 2/3 + ∫_0^x Ai` by 9.10.11, `tendsto_airyAiHead_ofReal`). -/
theorem dlmf_9_10_6 :
    (fun x : ℝ => (2 / 3 + ∫ t in (0 : ℝ)..x, Airy.Ai t) -
      (Real.sqrt π)⁻¹ * (-x) ^ (-(3 / 4) : ℝ) * Real.cos (2 / 3 * (-x) ^ (3 / 2 : ℝ) + π / 4))
      =O[atBot] fun x : ℝ => |x| ^ (-(9 / 4) : ℝ) := by
  obtain ⟨K, hK⟩ := airyAi_head_asym
  refine isBigO_atBot_of_neg (K := K) fun y hy => ?_
  have := hK y hy
  rw [neg_neg]
  have e : Real.cos (2 / 3 * y ^ (3 / 2 : ℝ) + π / 4) = -Real.sin (airyXi y - π / 4) := by
    rw [airyXi, show 2 / 3 * y ^ (3 / 2 : ℝ) + π / 4 = (2 / 3 * y ^ (3 / 2 : ℝ) - π / 4) + π / 2 by ring,
      Real.cos_add_pi_div_two]
  rw [e]
  convert this using 3
  ring

/-- **DLMF 9.10.7**, corrected: `∫_{−∞}^x Bi(t) dt = −π^{−1/2}(−x)^{−3/4} sin(⅔(−x)^{3/2} + π/4) +
O(|x|^{−9/4})` as `x → −∞` (`∫_{−∞}^x Bi = ∫_0^x Bi` by 9.10.12). DLMF prints `+`. -/
theorem dlmf_9_10_7 :
    (fun x : ℝ => (∫ t in (0 : ℝ)..x, Airy.Bi t) -
      -((Real.sqrt π)⁻¹ * (-x) ^ (-(3 / 4) : ℝ) * Real.sin (2 / 3 * (-x) ^ (3 / 2 : ℝ) + π / 4)))
      =O[atBot] fun x : ℝ => |x| ^ (-(9 / 4) : ℝ) := by
  obtain ⟨K, hK⟩ := airyBi_head_asym
  refine isBigO_atBot_of_neg (K := K) fun y hy => ?_
  have := hK y hy
  rw [zero_add] at this
  rw [neg_neg]
  have e : Real.sin (2 / 3 * y ^ (3 / 2 : ℝ) + π / 4) = Real.cos (airyXi y - π / 4) := by
    rw [airyXi, show 2 / 3 * y ^ (3 / 2 : ℝ) + π / 4 = (2 / 3 * y ^ (3 / 2 : ℝ) - π / 4) + π / 2 by ring,
      Real.sin_add_pi_div_two]
  rw [e]
  convert this using 3
  ring

/-- DLMF 9.10.7 as printed (with `+`) is false. -/
theorem dlmf_9_10_7_printed_false :
    ¬ (fun x : ℝ => (∫ t in (0 : ℝ)..x, Airy.Bi t) -
      (Real.sqrt π)⁻¹ * (-x) ^ (-(3 / 4) : ℝ) * Real.sin (2 / 3 * (-x) ^ (3 / 2 : ℝ) + π / 4))
      =O[atBot] fun x : ℝ => |x| ^ (-(9 / 4) : ℝ) := by
  intro h
  have hd := (dlmf_9_10_7.sub h)
  obtain ⟨C, hC⟩ := hd.bound
  -- `|sin(⅔ y^{3/2} + π/4)| ≤ C' y^{−3/2}` for large `y`
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have hev : ∀ᶠ y : ℝ in atTop,
      |Real.sin (2 / 3 * y ^ (3 / 2 : ℝ) + π / 4)| ≤ C * Real.sqrt π / 2 * y ^ (-(3 / 2) : ℝ) := by
    have h' := (tendsto_neg_atTop_atBot.eventually hC)
    filter_upwards [h', eventually_ge_atTop 1] with y hy hy1
    have hy0 : 0 < y := by linarith
    obtain ⟨-, -, -, e34, e94⟩ := quarter_facts hy0
    have hq := one_le_quarter hy1
    set q := y ^ (1 / 4 : ℝ)
    have hq0 : 0 < q := by linarith
    have e32 : y ^ (-(3 / 2) : ℝ) = (q ^ 6)⁻¹ := by
      rw [Real.rpow_neg hy0.le, quarter_pow hy0]; norm_num
    simp only [neg_neg, Real.norm_eq_abs] at hy
    rw [abs_neg, abs_of_pos hy0, abs_of_nonneg (Real.rpow_nonneg hy0.le _), e34, e94] at hy
    rw [e32]
    set S := Real.sin (2 / 3 * y ^ (3 / 2 : ℝ) + π / 4)
    have e : (∫ t in (0 : ℝ)..-y, Airy.Bi t) - -((Real.sqrt π)⁻¹ * (q ^ 3)⁻¹ * S) -
        ((∫ t in (0 : ℝ)..-y, Airy.Bi t) - (Real.sqrt π)⁻¹ * (q ^ 3)⁻¹ * S) =
        2 * S / (Real.sqrt π * q ^ 3) := by field_simp; ring
    rw [e, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity : 0 < Real.sqrt π * q ^ 3), div_le_iff₀ (by positivity)] at hy
    have e2 : C * (q ^ 9)⁻¹ * (Real.sqrt π * q ^ 3) = 2 * (C * Real.sqrt π / 2 * (q ^ 6)⁻¹) := by
      field_simp
    linarith
  have hlim : Tendsto (fun y : ℝ => Real.sin (2 / 3 * y ^ (3 / 2 : ℝ) + π / 4)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hev ?_
    have := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul (C * Real.sqrt π / 2)
    simpa using this
  -- along `y_k = (3(π/4 + 2πk)/2)^{2/3}` the sine is `1`
  set yk : ℕ → ℝ := fun k => (3 / 2 * (π / 4 + 2 * π * k)) ^ (2 / 3 : ℝ)
  have hpos : ∀ k : ℕ, 0 ≤ 3 / 2 * (π / 4 + 2 * π * k) := fun k => by positivity
  have hyk : Tendsto yk atTop atTop := by
    refine (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp ?_
    refine Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 2) ?_
    exact tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : (0 : ℝ) < 2 * π))
  have hval : ∀ k : ℕ, Real.sin (2 / 3 * yk k ^ (3 / 2 : ℝ) + π / 4) = 1 := fun k => by
    simp only [yk]
    rw [← Real.rpow_mul (hpos k), show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one,
      show 2 / 3 * (3 / 2 * (π / 4 + 2 * π * k)) + π / 4 = π / 2 + (k : ℕ) * (2 * π) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have := hlim.comp hyk
  simp only [Function.comp_def, hval] at this
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)

end Azurite.DLMF
