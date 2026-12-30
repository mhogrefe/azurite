/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section9ComplexBetaD

@[expose] public section

/-!
# DLMF 9.9.15: assembling `Bi′(β_k) = (−1)^k √2 e^{−πi/6} V(t_k)`

Along `k → ∞`: `v_k = 3ζ_k/2 = t_k p(t_k^{−2}) + O(|t_k|^{−11})`, `Θ′(ζ_k) = G₆′(v_k) + O(|t_k|^{−12})`,
and `Bi′(β_k)² = 2e^{−πi/3} v_k^{1/3} Θ′(ζ_k)/π` (`airyBiD_airyBeta_sq`). Cubing near `1` and the
identities `zeroHTheta6C_id`, `zeroV6C_H_id` give `Bi′(β_k)² = X_k²(1 + O(|t_k|^{−12}))` with
`X_k = (−1)^k √2 e^{−πi/6} π^{−1/2} t_k^{1/6} V₀(t_k^{−2})`; the sign comes from 9.7.5 (rotated):
`Bi′(β_k)/X_k → 1`.
-/

open Complex Filter Topology Set Metric Asymptotics
open scoped Real

namespace Azurite.DLMF

/-! ### Sequence facts -/

theorem norm_airyBetaT_ge (k : ℕ) : 3 / 8 * π * (4 * k - 1) ≤ ‖airyBetaT k‖ := by
  rw [← airyBetaT_re]; exact re_le_norm _

theorem tendsto_norm_airyBetaT : Tendsto (fun k => ‖airyBetaT k‖) atTop atTop :=
  tendsto_atTop_mono norm_airyBetaT_ge (tendsto_zero_t 1)

theorem airyBetaT_re_pos {k : ℕ} (hk : 1 ≤ k) : 0 < (airyBetaT k).re := by
  rw [airyBetaT_re]
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [Real.pi_pos]

theorem airyBetaT_ne_zero {k : ℕ} (hk : 1 ≤ k) : airyBetaT k ≠ 0 := fun h => by
  have := airyBetaT_re_pos hk; rw [h, zero_re] at this; exact lt_irrefl _ this

theorem airyBetaZeta_re_ge {k : ℕ} (hk : 1 ≤ k) : (k : ℝ) + 1 ≤ (airyBetaZeta k).re := by
  induction k with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; have := (airyBetaZeta_spec (k := 1) le_rfl).1.1; push_cast; linarith
    · have := airyBetaZeta_re_succ (k := n) h
      have := ih h
      push_cast; linarith

/-- `v_k = t_k p(t_k^{−2}) + O(|t_k|^{−11})`. -/
theorem airyBeta_inv : ∃ C₁ : ℝ, ∀ᶠ k : ℕ in atTop,
    ‖3 / 2 * airyBetaZeta k - airyBetaT k * zeroPTheta6C (1 / airyBetaT k ^ 2)‖ ≤
      C₁ / ‖airyBetaT k‖ ^ 11 := by
  have hp : Continuous zeroPTheta6C := by unfold zeroPTheta6C; fun_prop
  have hR : Continuous zeroRTheta6C := by unfold zeroRTheta6C; fun_prop
  obtain ⟨C₁, R₁, hinv⟩ := inv_asympC (K := 3 * nemesMoment 5 * (3 / 2) ^ 11 / π) hp
    (by simp [zeroPTheta6C]) hR zeroPTheta6C_id
  refine ⟨C₁, ?_⟩
  filter_upwards [tendsto_norm_airyBetaT.eventually_ge_atTop R₁, eventually_ge_atTop 1]
    with k hk hk1
  have hs := airyBetaZeta_mem_sector hk1
  have hG := norm_airyThetaC_G_le hs
  rw [airyBetaT_eq hk1] at hG
  have hζ2 : 2 ≤ ‖airyBetaZeta k‖ := two_le_norm_of_re (airyBetaZeta_spec hk1).1.1
  have hvn : ‖3 / 2 * airyBetaZeta k‖ = 3 / 2 * ‖airyBetaZeta k‖ := by rw [norm_mul]; norm_num
  have hv1 : 1 ≤ ‖3 / 2 * airyBetaZeta k‖ := by rw [hvn]; linarith
  refine hinv _ _ hk hv1 (hG.trans_eq ?_)
  rw [hvn]
  have : 0 < ‖airyBetaZeta k‖ := by linarith
  field_simp

/-! ### The sequences `v_k`, `s_k`, `u_k` -/

/-- `v_k = 3ζ_k/2`. -/
noncomputable def bV (k : ℕ) : ℂ := 3 / 2 * airyBetaZeta k
/-- `s_k = t_k^{−2}`. -/
noncomputable def bSq (k : ℕ) : ℂ := 1 / airyBetaT k ^ 2
/-- `u_k = v_k/t_k`. -/
noncomputable def bU (k : ℕ) : ℂ := bV k / airyBetaT k
/-- `|t_k|^{−12}`. -/
noncomputable def bE (k : ℕ) : ℝ := 1 / ‖airyBetaT k‖ ^ 12

theorem norm_bS (k : ℕ) : ‖bSq k‖ = 1 / ‖airyBetaT k‖ ^ 2 := by
  rw [bSq, norm_div, norm_one, norm_pow]

theorem tendsto_bS : Tendsto bSq atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_bS]
  exact (((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp tendsto_norm_airyBetaT).inv_tendsto_atTop).congr fun k => by
    simp [one_div]

theorem tendsto_comp_bS {f : ℂ → ℂ} (hf : Continuous f) : Tendsto (fun k => f (bSq k)) atTop (𝓝 (f 0)) :=
  (hf.tendsto 0).comp tendsto_bS

theorem tendsto_bE : Tendsto bE atTop (𝓝 0) := by
  unfold bE
  exact (((tendsto_pow_atTop (by norm_num : (12 : ℕ) ≠ 0)).comp tendsto_norm_airyBetaT).inv_tendsto_atTop).congr
    fun k => by simp [one_div]

theorem eventually_norm_t_ge (R : ℝ) : ∀ᶠ k : ℕ in atTop, R ≤ ‖airyBetaT k‖ :=
  tendsto_norm_airyBetaT.eventually_ge_atTop R

/-- `u_k − p(s_k) = O(|t_k|^{−12})`. -/
theorem isBigO_bU_sub : (fun k => bU k - zeroPTheta6C (bSq k)) =O[atTop] bE := by
  obtain ⟨C₁, hC₁⟩ := airyBeta_inv
  refine IsBigO.of_bound C₁ ?_
  filter_upwards [hC₁, eventually_ge_atTop 1, eventually_norm_t_ge 1] with k h hk ht1
  have ht0 := airyBetaT_ne_zero hk
  have e : bU k - zeroPTheta6C (bSq k) =
      (3 / 2 * airyBetaZeta k - airyBetaT k * zeroPTheta6C (1 / airyBetaT k ^ 2)) / airyBetaT k := by
    rw [bU, bV, bSq]; field_simp
  rw [e, norm_div, bE, Real.norm_of_nonneg (by positivity)]
  have htp : 0 < ‖airyBetaT k‖ := by linarith
  calc _ ≤ C₁ / ‖airyBetaT k‖ ^ 11 / ‖airyBetaT k‖ := by gcongr
    _ = C₁ * (1 / ‖airyBetaT k‖ ^ 12) := by field_simp

theorem tendsto_bU : Tendsto bU atTop (𝓝 1) := by
  have hp : Continuous zeroPTheta6C := by unfold zeroPTheta6C; fun_prop
  have h1 := isBigO_bU_sub.trans_tendsto tendsto_bE
  have h2 : Tendsto (fun k => zeroPTheta6C (bSq k)) atTop (𝓝 1) := by
    simpa [zeroPTheta6C] using tendsto_comp_bS hp
  have := h1.add h2
  rw [zero_add] at this
  exact this.congr fun k => sub_add_cancel _ _

theorem tendsto_norm_bV : Tendsto (fun k => ‖bV k‖) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1] with k hk
  have h := airyBetaZeta_re_ge hk
  rw [bV, norm_mul, show ‖(3 / 2 : ℂ)‖ = 3 / 2 by norm_num]
  have := re_le_norm (airyBetaZeta k)
  linarith

/-! ### `G₆′` -/

/-- `G₆′` with the coefficients of 9.8.22. -/
noncomputable def phaseGTD (w : ℂ) : ℂ :=
  phaseG6CD (-(5 / 32)) (1105 / 6144) (-(82825 / 65536)) (1282031525 / 58720256)
    (-(1683480621875 / 2415919104)) w

theorem norm_coef_inv_pow_sub_le (c : ℂ) {x y : ℂ} {m : ℝ} (hm : 1 ≤ m) (hx : m ≤ ‖x‖)
    (hy : m ≤ ‖y‖) (n : ℕ) : ‖c * (1 / x ^ n - 1 / y ^ n)‖ ≤ ‖c‖ * n * ‖x - y‖ / m := by
  rw [norm_mul]
  have h := norm_inv_pow_sub_le (by linarith) hx hy n
  have hmn : m ≤ m ^ (n + 1) := le_self_pow₀ hm (by omega)
  calc ‖c‖ * ‖1 / x ^ n - 1 / y ^ n‖ ≤ ‖c‖ * (n * ‖x - y‖ / m ^ (n + 1)) := by gcongr
    _ ≤ ‖c‖ * (n * ‖x - y‖ / m) := by gcongr
    _ = _ := by ring

theorem norm_phaseG6CD_sub_le (a₁ a₃ a₅ a₇ a₉ : ℂ) {x y : ℂ} {m : ℝ} (hm : 1 ≤ m) (hx : m ≤ ‖x‖)
    (hy : m ≤ ‖y‖) :
    ‖phaseG6CD a₁ a₃ a₅ a₇ a₉ x - phaseG6CD a₁ a₃ a₅ a₇ a₉ y‖ ≤
      (2 * ‖a₁‖ + 12 * ‖a₃‖ + 30 * ‖a₅‖ + 56 * ‖a₇‖ + 90 * ‖a₉‖) * ‖x - y‖ / m := by
  have e : phaseG6CD a₁ a₃ a₅ a₇ a₉ x - phaseG6CD a₁ a₃ a₅ a₇ a₉ y =
      (-a₁) * (1 / x ^ 2 - 1 / y ^ 2) + (-(3 * a₃)) * (1 / x ^ 4 - 1 / y ^ 4) +
      (-(5 * a₅)) * (1 / x ^ 6 - 1 / y ^ 6) + (-(7 * a₇)) * (1 / x ^ 8 - 1 / y ^ 8) +
      (-(9 * a₉)) * (1 / x ^ 10 - 1 / y ^ 10) := by unfold phaseG6CD; ring
  rw [e]
  refine (norm_add5_le _ _ _ _ _).trans ?_
  have h1 := norm_coef_inv_pow_sub_le (-a₁) hm hx hy 2
  have h3 := norm_coef_inv_pow_sub_le (-(3 * a₃)) hm hx hy 4
  have h5 := norm_coef_inv_pow_sub_le (-(5 * a₅)) hm hx hy 6
  have h7 := norm_coef_inv_pow_sub_le (-(7 * a₇)) hm hx hy 8
  have h9 := norm_coef_inv_pow_sub_le (-(9 * a₉)) hm hx hy 10
  have c1 : ‖-a₁‖ = ‖a₁‖ := norm_neg _
  have c3 : ‖-(3 * a₃)‖ = 3 * ‖a₃‖ := by rw [norm_neg, norm_mul]; norm_num
  have c5 : ‖-(5 * a₅)‖ = 5 * ‖a₅‖ := by rw [norm_neg, norm_mul]; norm_num
  have c7 : ‖-(7 * a₇)‖ = 7 * ‖a₇‖ := by rw [norm_neg, norm_mul]; norm_num
  have c9 : ‖-(9 * a₉)‖ = 9 * ‖a₉‖ := by rw [norm_neg, norm_mul]; norm_num
  rw [c1] at h1; rw [c3] at h3; rw [c5] at h5; rw [c7] at h7; rw [c9] at h9
  push_cast at h1 h3 h5 h7 h9
  have := add_le_add (add_le_add (add_le_add (add_le_add h1 h3) h5) h7) h9
  refine this.trans_eq ?_
  ring

/-- `G₆′(t p) P^{10} = D′(s)`, `s = t^{−2}`. -/
theorem phaseG6CD_mul_eq (a₁ a₃ a₅ a₇ a₉ : ℂ) {t P : ℂ} (ht : t ≠ 0) (hP : P ≠ 0) :
    phaseG6CD a₁ a₃ a₅ a₇ a₉ (t * P) * P ^ 10 = P ^ 10 - a₁ * (1 / t ^ 2) * P ^ 8 -
      3 * a₃ * (1 / t ^ 2) ^ 2 * P ^ 6 - 5 * a₅ * (1 / t ^ 2) ^ 3 * P ^ 4 -
      7 * a₇ * (1 / t ^ 2) ^ 4 * P ^ 2 - 9 * a₉ * (1 / t ^ 2) ^ 5 := by
  unfold phaseG6CD
  field_simp

theorem tendsto_phaseG6CD_one (a₁ a₃ a₅ a₇ a₉ : ℂ) {f : ℕ → ℂ}
    (hf : Tendsto (fun k => ‖f k‖) atTop atTop) :
    Tendsto (fun k => phaseG6CD a₁ a₃ a₅ a₇ a₉ (f k)) atTop (𝓝 1) := by
  have h0 : ∀ n : ℕ, 0 < n → Tendsto (fun k => 1 / f k ^ n) atTop (𝓝 0) := fun n hn => by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_div, norm_one, norm_pow]
    exact (((tendsto_pow_atTop hn.ne').comp hf).inv_tendsto_atTop).congr fun k => by simp
  have := ((((tendsto_const_nhds (x := (1 : ℂ))).sub ((h0 2 (by norm_num)).const_mul a₁)).sub
    ((h0 4 (by norm_num)).const_mul (3 * a₃))).sub ((h0 6 (by norm_num)).const_mul (5 * a₅))).sub
    ((h0 8 (by norm_num)).const_mul (7 * a₇)) |>.sub ((h0 10 (by norm_num)).const_mul (9 * a₉))
  simp only [mul_zero, sub_zero] at this
  refine this.congr fun k => ?_
  unfold phaseG6CD; ring

/-! ### The cube estimate -/

theorem cont_zeroPTheta6C : Continuous zeroPTheta6C := by unfold zeroPTheta6C; fun_prop
theorem cont_zeroHTheta6C : Continuous zeroHTheta6C := by unfold zeroHTheta6C; fun_prop
theorem cont_zeroV6C : Continuous zeroV6C := by unfold zeroV6C; fun_prop
theorem cont_zeroRaTheta6C : Continuous zeroRaTheta6C := by unfold zeroRaTheta6C; fun_prop
theorem cont_zeroRbTheta6C : Continuous zeroRbTheta6C := by unfold zeroRbTheta6C; fun_prop

theorem tendsto_bP : Tendsto (fun k => zeroPTheta6C (bSq k)) atTop (𝓝 1) := by
  simpa [zeroPTheta6C] using tendsto_comp_bS cont_zeroPTheta6C
theorem tendsto_bH : Tendsto (fun k => zeroHTheta6C (bSq k)) atTop (𝓝 1) := by
  simpa [zeroHTheta6C] using tendsto_comp_bS cont_zeroHTheta6C
theorem tendsto_bV0 : Tendsto (fun k => zeroV6C (bSq k)) atTop (𝓝 1) := by
  simpa [zeroV6C] using tendsto_comp_bS cont_zeroV6C

theorem tendsto_bGv : Tendsto (fun k => phaseGTD (bV k)) atTop (𝓝 1) :=
  tendsto_phaseG6CD_one _ _ _ _ _ tendsto_norm_bV

theorem eventually_norm_bP : ∀ᶠ k : ℕ in atTop, 3 / 4 ≤ ‖zeroPTheta6C (bSq k)‖ := by
  have := (continuous_norm.tendsto 1).comp tendsto_bP
  rw [norm_one] at this
  exact this.eventually (Ici_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))

theorem tendsto_norm_tP : Tendsto (fun k => ‖airyBetaT k * zeroPTheta6C (bSq k)‖) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_norm_airyBetaT.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  filter_upwards [eventually_norm_bP] with k hk
  rw [norm_mul]
  nlinarith [norm_nonneg (airyBetaT k)]

theorem tendsto_bGp : Tendsto (fun k => phaseGTD (airyBetaT k * zeroPTheta6C (bSq k))) atTop (𝓝 1) :=
  tendsto_phaseG6CD_one _ _ _ _ _ tendsto_norm_tP

/-- `|v_k| ≥ |t_k|/2` and `|t_k p| ≥ |t_k|/2` eventually. -/
theorem eventually_norm_v_t : ∀ᶠ k : ℕ in atTop, ‖airyBetaT k‖ / 2 ≤ ‖bV k‖ ∧
    ‖airyBetaT k‖ / 2 ≤ ‖airyBetaT k * zeroPTheta6C (bSq k)‖ ∧ 2 ≤ ‖airyBetaT k‖ := by
  obtain ⟨C₁, hC₁⟩ := airyBeta_inv
  filter_upwards [hC₁, eventually_norm_bP, eventually_norm_t_ge (max 2 (4 * |C₁| + 1))]
    with k h hP ht
  have ht2 : 2 ≤ ‖airyBetaT k‖ := (le_max_left _ _).trans ht
  have ht4 : 4 * |C₁| + 1 ≤ ‖airyBetaT k‖ := (le_max_right _ _).trans ht
  have htP : 3 / 4 * ‖airyBetaT k‖ ≤ ‖airyBetaT k * zeroPTheta6C (bSq k)‖ := by
    rw [norm_mul]; nlinarith [norm_nonneg (airyBetaT k)]
  have hsmall : C₁ / ‖airyBetaT k‖ ^ 11 ≤ ‖airyBetaT k‖ / 4 := by
    have h1 : 1 ≤ ‖airyBetaT k‖ ^ 11 := one_le_pow₀ (by linarith)
    calc C₁ / ‖airyBetaT k‖ ^ 11 ≤ |C₁| / ‖airyBetaT k‖ ^ 11 :=
          div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |C₁| := div_le_self (abs_nonneg _) h1
      _ ≤ ‖airyBetaT k‖ / 4 := by linarith
  have hv : ‖bV k‖ ≥ ‖airyBetaT k * zeroPTheta6C (bSq k)‖ - ‖airyBetaT k‖ / 4 := by
    have := norm_sub_norm_le (airyBetaT k * zeroPTheta6C (bSq k)) (bV k)
    rw [norm_sub_rev] at this
    have h' : ‖bV k - airyBetaT k * zeroPTheta6C (bSq k)‖ ≤ C₁ / ‖airyBetaT k‖ ^ 11 := h
    linarith [h'.trans hsmall]
  exact ⟨by linarith, by linarith, ht2⟩

theorem isBigO_bGv_sub : (fun k => phaseGTD (bV k) - phaseGTD (airyBetaT k * zeroPTheta6C (bSq k)))
    =O[atTop] bE := by
  obtain ⟨C₁, hC₁⟩ := airyBeta_inv
  set K := (2 * ‖(-(5 / 32) : ℂ)‖ + 12 * ‖(1105 / 6144 : ℂ)‖ + 30 * ‖(-(82825 / 65536) : ℂ)‖ +
    56 * ‖(1282031525 / 58720256 : ℂ)‖ + 90 * ‖(-(1683480621875 / 2415919104) : ℂ)‖)
  refine IsBigO.of_bound (2 * K * |C₁|) ?_
  filter_upwards [hC₁, eventually_norm_v_t] with k h ⟨hv, htP, ht2⟩
  have hm : 1 ≤ ‖airyBetaT k‖ / 2 := by linarith
  have hb := norm_phaseG6CD_sub_le (-(5 / 32)) (1105 / 6144) (-(82825 / 65536))
    (1282031525 / 58720256) (-(1683480621875 / 2415919104)) hm hv htP
  have hK : 0 ≤ K := by positivity
  rw [bE, Real.norm_of_nonneg (by positivity)]
  unfold phaseGTD
  refine hb.trans ?_
  have h' : ‖bV k - airyBetaT k * zeroPTheta6C (bSq k)‖ ≤ C₁ / ‖airyBetaT k‖ ^ 11 := h
  have htp : 0 < ‖airyBetaT k‖ := by linarith
  calc K * ‖bV k - airyBetaT k * zeroPTheta6C (bSq k)‖ /
        (‖airyBetaT k‖ / 2) ≤ K * (|C₁| / ‖airyBetaT k‖ ^ 11) / (‖airyBetaT k‖ / 2) := by
        gcongr; exact h'.trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
    _ = 2 * K * |C₁| * (1 / ‖airyBetaT k‖ ^ 12) := by field_simp

theorem norm_bS_pow_six (k : ℕ) : ‖bSq k ^ 6‖ = bE k := by
  rw [norm_pow, norm_bS, bE, div_pow, one_pow, ← pow_mul]

theorem isBigO_bGp_sub : (fun k => phaseGTD (airyBetaT k * zeroPTheta6C (bSq k)) -
    zeroHTheta6C (bSq k)) =O[atTop] bE := by
  have hRa := (tendsto_comp_bS cont_zeroRaTheta6C).isBigO_one ℝ
  have hPi : (fun k => (zeroPTheta6C (bSq k) ^ 10)⁻¹) =O[atTop] (fun _ => (1 : ℝ)) := by
    have := (tendsto_bP.pow 10).inv₀ (by norm_num)
    exact this.isBigO_one ℝ
  have h6 : (fun k => bSq k ^ 6) =O[atTop] bE :=
    IsBigO.of_bound 1 (Eventually.of_forall fun k => by
      rw [norm_bS_pow_six, one_mul, Real.norm_of_nonneg (by unfold bE; positivity)])
  have h := (h6.mul hRa).mul hPi
  simp only [mul_one] at h
  refine h.congr' ?_ (Eventually.of_forall fun k => rfl)
  filter_upwards [eventually_ge_atTop 1, eventually_norm_bP] with k hk hP
  have ht := airyBetaT_ne_zero hk
  have hP0 : zeroPTheta6C (bSq k) ≠ 0 := norm_pos_iff.1 (by linarith)
  have hid := zeroHTheta6C_id (bSq k)
  have hG := phaseG6CD_mul_eq (-(5 / 32)) (1105 / 6144) (-(82825 / 65536)) (1282031525 / 58720256)
    (-(1683480621875 / 2415919104)) ht hP0
  have hGt : phaseGTD (airyBetaT k * zeroPTheta6C (bSq k)) = (zeroPTheta6C (bSq k) ^ 10 -
      -(5 / 32) * bSq k * zeroPTheta6C (bSq k) ^ 8 - 3 * (1105 / 6144) * bSq k ^ 2 * zeroPTheta6C (bSq k) ^ 6 -
      5 * -(82825 / 65536) * bSq k ^ 3 * zeroPTheta6C (bSq k) ^ 4 -
      7 * (1282031525 / 58720256) * bSq k ^ 4 * zeroPTheta6C (bSq k) ^ 2 -
      9 * -(1683480621875 / 2415919104) * bSq k ^ 5) / zeroPTheta6C (bSq k) ^ 10 := by
    rw [eq_div_iff (pow_ne_zero _ hP0)]; exact hG
  show bSq k ^ 6 * zeroRaTheta6C (bSq k) * (zeroPTheta6C (bSq k) ^ 10)⁻¹ = _
  rw [hGt, ← hid]
  field_simp

/-- `X_k = u_k^{1/3} G₆′(v_k)`. -/
noncomputable def bX (k : ℕ) : ℂ := bU k ^ (1 / 3 : ℂ) * phaseGTD (bV k)
/-- `Y_k = V₀(s_k)²`. -/
noncomputable def bY (k : ℕ) : ℂ := zeroV6C (bSq k) ^ 2

theorem cpow_third_cube (u : ℂ) : (u ^ (1 / 3 : ℂ)) ^ 3 = u := by
  rw [← cpow_nat_mul]; norm_num

theorem tendsto_cpow_one {f : ℕ → ℂ} (hf : Tendsto f atTop (𝓝 1)) (c : ℂ) :
    Tendsto (fun k => f k ^ c) atTop (𝓝 1) := by
  have h := ((continuousAt_cpow_const (b := c) (by simp [mem_slitPlane_iff] : (1 : ℂ) ∈ slitPlane)).tendsto).comp hf
  rw [one_cpow] at h; exact h

theorem tendsto_bX : Tendsto bX atTop (𝓝 1) := by
  have := (tendsto_cpow_one tendsto_bU (1 / 3)).mul tendsto_bGv
  rw [mul_one] at this; exact this

theorem tendsto_bY : Tendsto bY atTop (𝓝 1) := by
  have := tendsto_bV0.pow 2
  rw [one_pow] at this; exact this

theorem isBigO_bX_cube : (fun k => bX k ^ 3 - bY k ^ 3) =O[atTop] bE := by
  have hGv := (tendsto_bGv.pow 3).isBigO_one ℝ
  have hP := tendsto_bP.isBigO_one ℝ
  have hGG := (((tendsto_bGv.pow 2).add (tendsto_bGv.mul tendsto_bGp)).add
    (tendsto_bGp.pow 2)).isBigO_one ℝ
  have hGH := (((tendsto_bGp.pow 2).add (tendsto_bGp.mul tendsto_bH)).add
    (tendsto_bH.pow 2)).isBigO_one ℝ
  have hRb := (tendsto_comp_bS cont_zeroRbTheta6C).isBigO_one ℝ
  have h6 : (fun k => bSq k ^ 6) =O[atTop] bE :=
    IsBigO.of_bound 1 (Eventually.of_forall fun k => by
      rw [norm_bS_pow_six, one_mul, Real.norm_of_nonneg (by unfold bE; positivity)])
  have T1 := isBigO_bU_sub.mul hGv
  have T2 := hP.mul (isBigO_bGv_sub.mul hGG)
  have T3 := hP.mul (isBigO_bGp_sub.mul hGH)
  have T4 := h6.mul hRb
  simp only [one_mul, mul_one] at T1 T2 T3 T4
  have hsum := ((T1.add T2).add T3).add T4
  refine hsum.congr' (Eventually.of_forall fun k => ?_) (Eventually.of_forall fun k => rfl)
  simp only [bX, bY, mul_pow, cpow_third_cube]
  have hid := zeroV6C_H_id (bSq k)
  linear_combination -hid

/-- Near `1`, `|X_k − Y_k| ≤ |X_k³ − Y_k³|`. -/
theorem isBigO_bX_sub : (fun k => bX k - bY k) =O[atTop] bE := by
  refine IsBigO.trans ?_ isBigO_bX_cube
  refine IsBigO.of_bound 1 ?_
  have h1 := tendsto_bX.eventually (closedBall_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4))
  have h2 := tendsto_bY.eventually (closedBall_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [h1, h2] with k hx hy
  rw [dist_eq_norm] at hx hy
  rw [one_mul]
  exact norm_sub_le_cube hx hy

/-- `E_k = Θ′(ζ_k) − G₆′(v_k) = O(|t_k|^{−12})`. -/
theorem isBigO_bE_deriv : (fun k => deriv airyThetaC (airyBetaZeta k) - phaseGTD (bV k))
    =O[atTop] bE := by
  set C := 8 * nemesMoment 5 * (4 / 3) ^ 11 / π
  have hC : 0 ≤ C := by have := nemesMoment_nonneg 5; have := Real.pi_pos; positivity
  refine IsBigO.of_bound (C * 3 ^ 12) ?_
  filter_upwards [eventually_ge_atTop 2, eventually_norm_v_t] with k hk hvt
  obtain ⟨hv, -, ht2⟩ := hvt
  have hk1 : 1 ≤ k := by omega
  obtain ⟨⟨hr1, hr2, hr3⟩, -⟩ := airyBetaZeta_spec hk1
  have hre : 3 ≤ (airyBetaZeta k).re := by
    have := airyBetaZeta_re_ge hk1
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hb := norm_deriv_airyThetaC_sub_le hre hr2 hr3
  have hζ : ‖airyBetaT k‖ / 3 ≤ ‖airyBetaZeta k‖ := by
    have : ‖bV k‖ = 3 / 2 * ‖airyBetaZeta k‖ := by rw [bV, norm_mul]; norm_num
    linarith
  have htp : 0 < ‖airyBetaT k‖ := by linarith
  rw [bE, Real.norm_of_nonneg (by positivity)]
  unfold phaseGTD
  rw [bV]
  refine hb.trans ?_
  calc C / ‖airyBetaZeta k‖ ^ 12 ≤ C / (‖airyBetaT k‖ / 3) ^ 12 := by gcongr
    _ = C * 3 ^ 12 * (1 / ‖airyBetaT k‖ ^ 12) := by field_simp

/-! ### The exact square and the ratio -/

/-- `(−1)^k √2 e^{−πi/6} V(t_k)`, `V(t) = π^{−1/2} t^{1/6} V₀(t^{−2})` (9.9.20 through `t^{−10}`). -/
noncomputable def airyBetaV (k : ℕ) : ℂ :=
  (-1) ^ k * (Real.sqrt 2 : ℂ) * cexp (-(π * I / 6)) * (((Real.sqrt π)⁻¹ : ℝ) : ℂ) *
    airyBetaT k ^ (1 / 6 : ℂ) * zeroV6C (bSq k)

theorem airyBetaV_sq (k : ℕ) : airyBetaV k ^ 2 =
    2 * cexp (-(π * I / 3)) / π * airyBetaT k ^ (1 / 3 : ℂ) * zeroV6C (bSq k) ^ 2 := by
  have hp := Real.pi_pos
  have h1 : (airyBetaT k ^ (1 / 6 : ℂ)) ^ 2 = airyBetaT k ^ (1 / 3 : ℂ) := by
    rw [← cpow_nat_mul]; norm_num
  have h2 : cexp (-(π * I / 6)) ^ 2 = cexp (-(π * I / 3)) := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have h3 : ((((Real.sqrt π)⁻¹ : ℝ) : ℂ)) ^ 2 = 1 / π := by
    rw [← ofReal_pow, inv_pow, Real.sq_sqrt hp.le]; push_cast; ring
  have h4 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  have h5 : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [airyBetaV, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, h1, h2, h3, h4, h5]
  ring

theorem airyYD_eq (ζ : ℂ) : airyYD ζ * (3 / 2 * ζ) ^ (1 / 3 : ℂ) = 1 ∨ ζ = 0 := by
  rcases eq_or_ne ζ 0 with h | h
  · exact Or.inr h
  left
  have hv : 3 / 2 * ζ ≠ 0 := three_halves_mul_ne_zero h
  rw [airyYD, show 2 / 3 * (3 / 2 * ζ) ^ ((2 / 3 : ℂ) - 1) * (3 / 2) =
    (3 / 2 * ζ) ^ ((2 / 3 : ℂ) - 1) by ring, ← cpow_add _ _ hv]
  norm_num

/-- **The exact square**: `Bi′(β_k)² = X_k² · Θ′(ζ_k) u_k^{1/3}/V₀(s_k)²`. -/
theorem eventually_airyBiD_sq : ∀ᶠ k : ℕ in atTop, airyBiD (airyBeta k) ^ 2 =
    airyBetaV k ^ 2 * (deriv airyThetaC (airyBetaZeta k) * bU k ^ (1 / 3 : ℂ) / bY k) := by
  have hu := tendsto_bU.eventually (closedBall_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
  have hY := tendsto_bY.eventually (isOpen_ne.mem_nhds (by norm_num : (1 : ℂ) ≠ 0))
  filter_upwards [hu, hY, eventually_ge_atTop 1] with k hu hY hk
  have hp := Real.pi_pos
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hp.ne'
  rw [dist_eq_norm] at hu
  have hure : 0 < (bU k).re := by
    have := abs_le.1 ((abs_re_le_norm (bU k - 1)).trans hu)
    rw [sub_re, one_re] at this; linarith
  have htre := airyBetaT_re_pos hk
  have ht0 := airyBetaT_ne_zero hk
  have hζ := (airyBetaZeta_mem_sector hk).2
  have hv : bV k = airyBetaT k * bU k := by rw [bU]; field_simp
  have hcube : (bV k) ^ (1 / 3 : ℂ) = airyBetaT k ^ (1 / 3 : ℂ) * bU k ^ (1 / 3 : ℂ) := by
    rw [hv, mul_cpow_of_re_pos_C htre hure]
  have hY' := (airyYD_eq (airyBetaZeta k)).resolve_right hζ
  rw [← bV] at hY'
  have hYD : airyYD (airyBetaZeta k) ≠ 0 := airyYD_ne_zero hζ
  rw [airyBiD_airyBeta_sq hk, airyBetaV_sq, bY]
  have hV : zeroV6C (bSq k) ^ 2 ≠ 0 := hY
  have hV0 : zeroV6C (bSq k) ≠ 0 := fun h => hV (by rw [h]; ring)
  field_simp
  rw [hcube] at hY'
  linear_combination (-(deriv airyThetaC (airyBetaZeta k))) * hY'

/-- `W_k = Θ′(ζ_k) u_k^{1/3}/Y_k − 1 = O(|t_k|^{−12})`. -/
theorem isBigO_bW : (fun k => deriv airyThetaC (airyBetaZeta k) * bU k ^ (1 / 3 : ℂ) / bY k - 1)
    =O[atTop] bE := by
  have hYi := (tendsto_bY.inv₀ one_ne_zero).isBigO_one ℝ
  have hu := (tendsto_cpow_one tendsto_bU (1 / 3)).isBigO_one ℝ
  have h2 := isBigO_bE_deriv.mul hu
  simp only [mul_one] at h2
  have h := (isBigO_bX_sub.add h2).mul hYi
  simp only [mul_one] at h
  refine h.congr' ?_ (Eventually.of_forall fun k => rfl)
  filter_upwards [tendsto_bY.eventually (isOpen_ne.mem_nhds (by norm_num : (1 : ℂ) ≠ 0))] with k hY
  simp only [bX]
  field_simp
  ring

/-! ### The sign -/

theorem exp_half_log_two : Real.exp (Real.log 2 / 2) = Real.sqrt 2 := by
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq_of_pos (Real.exp_pos _), ← Real.exp_add, add_halves,
    Real.exp_log (by norm_num)]

/-- `(−1)^k (√2/2) e^{−πi/4} e^{−(2/3)i t_k} = 1`. -/
theorem airyBetaT_phase (k : ℕ) :
    (-1) ^ k * (Real.sqrt 2 : ℂ) / 2 * cexp (-(π * I / 4)) * cexp (-(2 / 3 * I * airyBetaT k)) = 1 := by
  have e : -(2 / 3 * I * airyBetaT k) = (k : ℂ) * (-(π * I)) + π * I / 4 +
      ((Real.log 2 / 2 : ℝ) : ℂ) := by
    rw [airyBetaT]; push_cast; linear_combination (-(Real.log 2 : ℂ) / 2) * I_sq
  have hpi : cexp (-(π * I)) = -1 := by rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  rw [e, Complex.exp_add, Complex.exp_add, Complex.exp_natCast_mul, hpi, ← ofReal_exp, exp_half_log_two]
  have h1 : cexp (-(π * I / 4)) * cexp (π * I / 4) = 1 := by rw [← Complex.exp_add]; simp
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 2 : ℝ) = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  have h3 : ((-1 : ℂ) ^ k) * ((-1) ^ k) = 1 := by rw [← mul_pow]; simp
  linear_combination ((-1) ^ k * (-1) ^ k / 2 * (Real.sqrt 2 : ℝ) * (Real.sqrt 2 : ℝ)) * h1 +
    ((-1) ^ k * (-1) ^ k / 2) * h2 + h3

/-- `ρ_k`: the relative error in 9.7.5 at `β_k = w e^{πi/3}`, `w = (3ζ_k/2)^{2/3}`. -/
noncomputable def bRho (k : ℕ) : ℂ :=
  2 * Real.sqrt π * (airyY (airyBetaZeta k) ^ (1 / 4 : ℂ) * cexp (1 / 4 * ((π / 3 : ℝ) : ℂ) * I)) *
    cexp (airyZeta (airyY (airyBetaZeta k)) * cexp (3 / 2 * ((π / 3 : ℝ) : ℂ) * I)) *
      airyAi (airyBeta k) - 1

theorem eventually_norm_bRho : ∃ c : ℝ, ∀ᶠ k : ℕ in atTop, ‖bRho k‖ ≤ c / ‖airyBetaZeta k‖ := by
  refine ⟨airyU 1 / (Real.sin (π / 3 / 2) ^ 3 * Real.sqrt (Real.sin (π / 3 / 2))), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hs := airyBetaZeta_mem_sector hk
  have hζ := hs.2
  have hw := airyY_ne_zero hζ
  have him := airyBetaZeta_im_pos hk
  have hp := Real.pi_pos
  obtain ⟨a1, -⟩ := arg_mem_of_im_pos him
  have a2 : arg (airyBetaZeta k) < π / 2 := arg_lt_pi_div_two_iff.2 (Or.inl (nemesSector_re_pos hs))
  have harg := arg_airyY hζ
  obtain ⟨r, hr, he⟩ := airyAi_rot_eq hw (θ := π / 3) (δ := π / 3) (by positivity) (by linarith)
    (by rw [harg, abs_le]; constructor <;> nlinarith) 1
  rw [airyZeta_airyY] at hr
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, div_one,
    show airyU 0 = 1 from rfl, ofReal_one] at he
  have hb : bRho k = r := by
    rw [bRho, airyBeta, airyZp]
    linear_combination he
  rw [hb]
  refine hr.trans_eq ?_
  field_simp
  ring

theorem tendsto_bRho : Tendsto bRho atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ := eventually_norm_bRho
  have hz : Tendsto (fun k => ‖airyBetaZeta k‖) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [eventually_ge_atTop 1] with k hk
    have := airyBetaZeta_re_ge hk
    have := re_le_norm (airyBetaZeta k)
    linarith
  refine squeeze_zero_norm' hc ?_
  have := hz.inv_tendsto_atTop.const_mul c
  rw [mul_zero] at this
  exact this.congr fun k => by simp [div_eq_mul_inv]

/-- `t_k − v_k → 0`. -/
theorem tendsto_t_sub_v : Tendsto (fun k => airyBetaT k - bV k) atTop (𝓝 0) := by
  obtain ⟨C₁, hC₁⟩ := airyBeta_inv
  have h1 : Tendsto (fun k => bV k - airyBetaT k * zeroPTheta6C (bSq k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' hC₁ ?_
    have := ((tendsto_pow_atTop (by norm_num : (11 : ℕ) ≠ 0)).comp
      tendsto_norm_airyBetaT).inv_tendsto_atTop.const_mul C₁
    simpa [div_eq_mul_inv] using this
  set Q : ℂ → ℂ := fun s => 5 / 32 - 1255 / 6144 * s + 272075 / 196608 * s ^ 2 -
    4084035425 / 176160768 * s ^ 3 + 4098107432375 / 5637144576 * s ^ 4 with hQ
  have hPQ : ∀ s, zeroPTheta6C s - 1 = s * Q s := fun s => by simp only [hQ, zeroPTheta6C]; ring
  have hQc : Continuous Q := by rw [hQ]; fun_prop
  have hinv : Tendsto (fun k => 1 / airyBetaT k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_norm_airyBetaT.inv_tendsto_atTop.congr fun k => by simp
  have h2 : Tendsto (fun k => 1 / airyBetaT k * Q (bSq k)) atTop (𝓝 0) := by
    simpa using hinv.mul ((hQc.tendsto 0).comp tendsto_bS)
  have h3 := (h1.add h2).neg
  simp only [add_zero, neg_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have ht := airyBetaT_ne_zero hk
  have e : zeroPTheta6C (bSq k) = 1 + bSq k * Q (bSq k) := by linear_combination hPQ (bSq k)
  show -(bV k - airyBetaT k * zeroPTheta6C (bSq k) + 1 / airyBetaT k * Q (bSq k)) = airyBetaT k - bV k
  rw [e, bSq]
  field_simp
  ring

theorem airyY_quarter {k : ℕ} (hk : 1 ≤ k) (hure : 0 < (bU k).re) :
    airyY (airyBetaZeta k) ^ (1 / 4 : ℂ) = airyBetaT k ^ (1 / 6 : ℂ) * bU k ^ (1 / 6 : ℂ) := by
  have hp := Real.pi_pos
  have hv0 : bV k ≠ 0 := three_halves_mul_ne_zero (airyBetaZeta_mem_sector hk).2
  have hv : bV k = airyBetaT k * bU k := by rw [bU]; field_simp [airyBetaT_ne_zero hk]
  have e1 : airyY (airyBetaZeta k) = bV k ^ (2 / 3 : ℂ) := rfl
  rw [e1, ← cpow_mul, show (2 / 3 : ℂ) * (1 / 4) = 1 / 6 by norm_num, hv,
    mul_cpow_of_re_pos_C (airyBetaT_re_pos hk) hure]
  · have := neg_pi_lt_arg (bV k); have := arg_le_pi (bV k)
    simp [log_im]; nlinarith
  · have := neg_pi_lt_arg (bV k); have := arg_le_pi (bV k)
    simp [log_im]; nlinarith

/-- `π Ai(β_k) X_k = (1 + ρ_k) V₀(s_k) u_k^{−1/6} e^{(2/3)i(t_k − v_k)}`. -/
theorem piBX_eq {k : ℕ} (hk : 1 ≤ k) (hure : 0 < (bU k).re) :
    π * airyAi (airyBeta k) * airyBetaV k =
      (1 + bRho k) * zeroV6C (bSq k) * (bU k ^ (1 / 6 : ℂ))⁻¹ *
        cexp (2 / 3 * I * (airyBetaT k - bV k)) := by
  have hp := Real.pi_pos
  have hζ := (airyBetaZeta_mem_sector hk).2
  have hB : 2 * Real.sqrt π * (airyBetaT k ^ (1 / 6 : ℂ) * bU k ^ (1 / 6 : ℂ) *
      cexp (1 / 4 * ((π / 3 : ℝ) : ℂ) * I)) * cexp (airyBetaZeta k * I) * airyAi (airyBeta k) =
      1 + bRho k := by
    rw [bRho, ← airyY_quarter hk hure, airyZeta_airyY]
    have : cexp (3 / 2 * ((π / 3 : ℝ) : ℂ) * I) = I := by
      rw [show 3 / 2 * ((π / 3 : ℝ) : ℂ) * I = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring,
        cexp_pi_div_two_I]
    rw [this]; ring
  have rE1 : cexp (-(π * I / 6)) = cexp (-(π * I / 4)) * cexp (1 / 4 * ((π / 3 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have rC2 : cexp (airyBetaZeta k * I) * cexp (-(2 / 3 * I * airyBetaT k)) *
      cexp (2 / 3 * I * (airyBetaT k - bV k)) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add, bV]; ring_nf; simp
  have rph := airyBetaT_phase k
  have ht6 : airyBetaT k ^ (1 / 6 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => airyBetaT_ne_zero hk h.1
  have hu6 : bU k ^ (1 / 6 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; intro h; rw [h.1, zero_re] at hure; exact lt_irrefl _ hure
  have hs : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hp).ne'
  have hsq : ((Real.sqrt π : ℝ) : ℂ) * (Real.sqrt π : ℝ) = π := by
    rw [← ofReal_mul, Real.mul_self_sqrt hp.le]
  rw [airyBetaV, rE1, ofReal_inv]
  generalize cexp (-(π * I / 4)) = E3 at rph ⊢
  generalize cexp (1 / 4 * ((π / 3 : ℝ) : ℂ) * I) = c₁ at hB ⊢
  generalize cexp (airyBetaZeta k * I) = c₂ at hB rC2
  generalize cexp (-(2 / 3 * I * airyBetaT k)) = Et at rC2 rph
  generalize cexp (2 / 3 * I * (airyBetaT k - bV k)) = Ed at rC2 ⊢
  generalize airyAi (airyBeta k) = B at hB ⊢
  generalize airyBetaT k ^ (1 / 6 : ℂ) = t6 at hB ht6 ⊢
  generalize bU k ^ (1 / 6 : ℂ) = u6 at hB hu6 ⊢
  rw [← hB]
  field_simp
  linear_combination (-((-1) ^ k * (Real.sqrt 2 : ℂ) * E3) * (π * B * zeroV6C (bSq k) * c₁)) * rC2 +
    (2 * (c₂ * Ed) * (π * B * zeroV6C (bSq k) * c₁)) * rph +
    (-(B * zeroV6C (bSq k) * 2 * c₁ * c₂ * Ed)) * hsq

theorem eventually_bU_re : ∀ᶠ k : ℕ in atTop, 0 < (bU k).re := by
  have := (continuous_re.tendsto 1).comp tendsto_bU
  simp only [one_re] at this
  exact this.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))

theorem tendsto_piBX : Tendsto (fun k => π * airyAi (airyBeta k) * airyBetaV k) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k => 1 + bRho k) atTop (𝓝 1) := by
    simpa using tendsto_bRho.const_add 1
  have h3 : Tendsto (fun k => (bU k ^ (1 / 6 : ℂ))⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_cpow_one tendsto_bU (1 / 6)).inv₀ one_ne_zero
  have h4 : Tendsto (fun k => cexp (2 / 3 * I * (airyBetaT k - bV k))) atTop (𝓝 1) := by
    have h0 := tendsto_t_sub_v.const_mul (2 / 3 * I)
    rw [mul_zero] at h0
    have := (Complex.continuous_exp.tendsto 0).comp h0
    rw [Complex.exp_zero] at this
    exact this
  have h := ((h1.mul tendsto_bV0).mul h3).mul h4
  simp only [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1, eventually_bU_re] with k hk hu
  exact (piBX_eq hk hu).symm

/-- `y_k = Bi′(β_k)/X_k → 1`. -/
theorem tendsto_bYk : Tendsto (fun k => airyBiD (airyBeta k) / airyBetaV k) atTop (𝓝 1) := by
  have h := tendsto_piBX.inv₀ one_ne_zero
  rw [inv_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    tendsto_piBX.eventually (isOpen_ne.mem_nhds (by norm_num : (1 : ℂ) ≠ 0))] with k hk hne
  have hW := dlmf_9_2_7 (airyBeta k)
  rw [airyBi_airyBeta hk, mul_zero, sub_zero] at hW
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hX : airyBetaV k ≠ 0 := fun h => hne (by rw [h, mul_zero])
  have hB : airyAi (airyBeta k) ≠ 0 := fun h => hne (by rw [h, mul_zero, zero_mul])
  field_simp at hW ⊢
  linear_combination -hW

theorem norm_airyBetaV_le : ∀ᶠ k : ℕ in atTop,
    ‖airyBetaV k‖ ≤ 2 * ‖airyBetaT k‖ ^ (1 / 6 : ℝ) := by
  filter_upwards [tendsto_bV0.eventually (closedBall_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))]
    with k hV
  rw [dist_eq_norm] at hV
  have hV1 : ‖zeroV6C (bSq k)‖ ≤ 3 / 2 := by
    have := norm_le_norm_add_norm_sub' (zeroV6C (bSq k)) 1
    rw [norm_one] at this; linarith
  have hp := Real.pi_pos
  have hc : Real.sqrt 2 * (Real.sqrt π)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (Real.sqrt_pos.2 hp)]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  rw [airyBetaV, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, show -(π * I / 6) = ((-(π / 6) : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I, mul_one, norm_real, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)),
    show (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real]
  have h6 := Real.rpow_nonneg (norm_nonneg (airyBetaT k)) (1 / 6)
  calc Real.sqrt 2 * (Real.sqrt π)⁻¹ * ‖airyBetaT k‖ ^ (1 / 6 : ℝ) * ‖zeroV6C (bSq k)‖ ≤
      1 * ‖airyBetaT k‖ ^ (1 / 6 : ℝ) * (3 / 2) := by gcongr
    _ ≤ 2 * ‖airyBetaT k‖ ^ (1 / 6 : ℝ) := by nlinarith

/-- **DLMF 9.9.15**: `Bi′(β_k) = (−1)^k √2 e^{−πi/6} V(t_k)`, `t_k = (3π/8)(4k − 1) + (3/4) i ln 2`,
with `V(t) = π^{−1/2} t^{1/6}(1 + (5/48)t^{−2} − (1525/4608)t^{−4} + (2397875/663552)t^{−6}
− (74898940625/891813888)t^{−8} + (144198303734375/42807066624)t^{−10} + O(t^{−12}))` (9.9.20). -/
theorem dlmf_9_9_15 : ∃ C, ∀ᶠ k : ℕ in atTop,
    ‖airyBiD (airyBeta k) - airyBetaV k‖ ≤ C * ‖airyBetaT k‖ ^ (1 / 6 : ℝ) / ‖airyBetaT k‖ ^ 12 := by
  -- `y² = 1 + W`
  have hy := tendsto_bYk
  have hW := isBigO_bW
  have hinv := ((hy.const_add 1).inv₀ (by norm_num : (1 : ℂ) + 1 ≠ 0)).isBigO_one ℝ
  have h := hW.mul hinv
  simp only [mul_one] at h
  obtain ⟨c, hc0, hcw⟩ := h.exists_pos
  have hc := hcw.bound
  refine ⟨2 * c, ?_⟩
  filter_upwards [hc, eventually_airyBiD_sq, norm_airyBetaV_le,
    tendsto_piBX.eventually (isOpen_ne.mem_nhds (by norm_num : (1 : ℂ) ≠ 0)),
    hy.eventually (isOpen_ne.mem_nhds (by norm_num : (1 : ℂ) ≠ -1))] with k hck hsq hV hne hy1
  have hX : airyBetaV k ≠ 0 := fun h => hne (by rw [h, mul_zero])
  have hy1' : airyBiD (airyBeta k) / airyBetaV k + 1 ≠ 0 := fun h => hy1 (by linear_combination h)
  set y := airyBiD (airyBeta k) / airyBetaV k with hydef
  set W := deriv airyThetaC (airyBetaZeta k) * bU k ^ (1 / 3 : ℂ) / bY k - 1
  have hy2 : y ^ 2 = W + 1 := by
    rw [hydef, div_pow, hsq]; field_simp; ring
  have hym : y - 1 = W * (1 + y)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (by rwa [add_comm])]; linear_combination hy2
  have hD : airyBiD (airyBeta k) - airyBetaV k = airyBetaV k * (y - 1) := by
    rw [hydef]; field_simp
  rw [hD, norm_mul, hym]
  have hbE : ‖bE k‖ = 1 / ‖airyBetaT k‖ ^ 12 := by
    rw [bE, Real.norm_of_nonneg (by positivity)]
  rw [hbE] at hck
  calc ‖airyBetaV k‖ * ‖W * (1 + y)⁻¹‖ ≤ (2 * ‖airyBetaT k‖ ^ (1 / 6 : ℝ)) *
      (c * (1 / ‖airyBetaT k‖ ^ 12)) := by gcongr
    _ = 2 * c * ‖airyBetaT k‖ ^ (1 / 6 : ℝ) / ‖airyBetaT k‖ ^ 12 := by ring

end Azurite.DLMF










