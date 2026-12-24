/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20JWr
public import Azurite.Texts.DLMF.Chapter10.Section20Asymp
public import Azurite.Texts.DLMF.Chapter10.Section20Bound
public import Azurite.Texts.DLMF.Chapter10.Section19Debye
public import Azurite.Texts.DLMF.Chapter9.Section7AiDReal
public import Azurite.Texts.DLMF.Chapter3.Section7SL

@[expose] public section

/-!
# The normalising constant of `J_ν(νz)` (10.20.4)

At `z₀ = sech 1` (`ζ₀ = ζ(z₀)`, `(2/3)ζ₀^{3/2} = 1 − tanh 1`) the Debye expansion 10.19.3 of
`J_ν(ν sech 1)` and the Airy expansions 9.7.5–9.7.6 inserted in the `§2.8` solution `W₁` are both
asymptotic to the same series `∑ U_k(coth 1) ν^{−k}`: that is the formal identity
`a𝒜 − εζ^{1/2}b𝓑 = 𝒰` (`ufMatch`) evaluated at `ζ₀`.
-/

open Filter Topology Set Finset
open scoped Real

namespace Azurite.DLMF

/-! ### The matching point `z₀ = sech 1` -/

/-- `z₀ = sech 1`. -/
noncomputable def jz0 : ℝ := (Real.cosh 1)⁻¹

/-- `ζ₀ = ζ(sech 1)`. -/
noncomputable def jζ0 : ℝ := unifZeta jz0

theorem jz0_pos : 0 < jz0 := inv_pos.2 (Real.cosh_pos 1)

theorem jz0_lt_one : jz0 < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_cosh.2 one_ne_zero)

theorem tanh_one_pos : 0 < Real.tanh 1 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 one_pos) (Real.cosh_pos 1)

theorem tanh_one_lt_one : Real.tanh 1 < 1 := Real.tanh_lt_one 1

theorem sqrt_one_sub_jz0 : √(1 - jz0 ^ 2) = Real.tanh 1 := by
  have hc := Real.cosh_pos (1 : ℝ)
  rw [jz0, Real.tanh_eq_sinh_div_cosh, show 1 - (Real.cosh 1)⁻¹ ^ 2 =
    (Real.sinh 1 / Real.cosh 1) ^ 2 by
      field_simp; nlinarith [Real.cosh_sq (1 : ℝ)]]
  exact Real.sqrt_sq (div_pos (Real.sinh_pos_iff.2 one_pos) hc).le

/-- `ξ₀ = (2/3)ζ₀^{3/2} = 1 − tanh 1`. -/
theorem jζ0_xi : 2 / 3 * jζ0 ^ (3 / 2 : ℝ) = 1 - Real.tanh 1 := by
  obtain ⟨h1, h2⟩ := dlmf_10_20_2 jz0_pos jz0_lt_one.le
  rw [jζ0, h1, h2, sqrt_one_sub_jz0, jz0, div_inv_eq_mul, add_mul, one_mul,
    Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos 1).ne', Real.cosh_add_sinh,
    Real.log_exp]

theorem jζ0_pos : 0 < jζ0 := by
  have h := jζ0_xi
  have ht := tanh_one_lt_one
  rcases lt_or_ge 0 jζ0 with h0 | h0
  · exact h0
  · exfalso
    rw [jζ0, unifZeta_of_le jz0_lt_one.le] at h0
    have hp := unifPhiP_pos jz0_pos jz0_lt_one
    have : 0 < (3 / 2 * unifPhiP jz0) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    linarith

theorem unifZOf_jζ0 : unifZOf jζ0 = jz0 := unifZOf_unifZeta jz0_pos

/-- `ξ₀ = (2/3)(√ζ₀)³`. -/
theorem jxi_eq_sqrt : 1 - Real.tanh 1 = 2 / 3 * √jζ0 ^ 3 := by
  rw [← jζ0_xi, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul jζ0_pos.le]; norm_num

/-- The evaluation `ℝ[w, y, p]/(wy − 1) → ℝ` at `ζ₀`. -/
noncomputable def jev : UfQ →+* ℝ := ufEvPos jζ0 jζ0_pos

theorem jev_algebraMap (r : ℝ) : jev (algebraMap ℝ UfQ r) = r := ufEvPos_algebraMap jζ0_pos r

theorem jev_Y : jev ufY = (√jζ0)⁻¹ := ufEvPos_Y jζ0_pos

theorem jev_W : jev ufW = √jζ0 := by simp [jev, ufEvPos, ufW]

theorem jev_P : jev ufP = (Real.tanh 1)⁻¹ := by
  rw [jev, ufEvPos_P, unifZOf_jζ0, sqrt_one_sub_jz0]

/-! ### The real series at `ζ₀` -/

theorem coeff_map_jev_ufA (s : ℕ) : PowerSeries.coeff s (PowerSeries.map jev ufA) =
    (-1) ^ s * airyU s / (1 - Real.tanh 1) ^ s := by
  rw [PowerSeries.coeff_map, ufA, PowerSeries.coeff_mk, map_mul, map_pow, jev_algebraMap, jev_Y,
    jxi_eq_sqrt, ufAc]
  have hs := Real.sqrt_pos.2 jζ0_pos
  field_simp
  have e1 : √jζ0 ^ (s * 3) * (√jζ0)⁻¹ ^ (s * 3) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hs.ne', one_pow]
  have e2 : (2 / 3 : ℝ) ^ s * (3 / 2) ^ s = 1 := by rw [← mul_pow]; norm_num
  linear_combination (airyU s * (2 / 3) ^ s * (3 / 2) ^ s) * e1 + airyU s * e2

theorem coeff_map_jev_ufB (s : ℕ) : PowerSeries.coeff s (PowerSeries.map jev ufB) =
    (-1) ^ s * airyV s / (1 - Real.tanh 1) ^ s := by
  rw [PowerSeries.coeff_map, ufB, PowerSeries.coeff_mk, map_mul, map_pow, jev_algebraMap, jev_Y,
    jxi_eq_sqrt, ufBc]
  have hs := Real.sqrt_pos.2 jζ0_pos
  field_simp
  have e1 : √jζ0 ^ (s * 3) * (√jζ0)⁻¹ ^ (s * 3) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hs.ne', one_pow]
  have e2 : (2 / 3 : ℝ) ^ s * (3 / 2) ^ s = 1 := by rw [← mul_pow]; norm_num
  linear_combination (airyV s * (2 / 3) ^ s * (3 / 2) ^ s) * e1 + airyV s * e2

theorem jev_ufAk (k : ℕ) : jev (ufAk k) = unifAc k jζ0 := by
  rw [unifAc_eq_pos' k jζ0_pos, ← mk_ufAkPoly]; rfl

theorem jev_ufBk (k : ℕ) : jev (ufBk k) = unifBc k jζ0 := by
  rw [unifBc_eq_pos' k jζ0_pos, ← mk_ufBkPoly]; rfl

theorem coeff_map_jev_ufAA (i : ℕ) : PowerSeries.coeff i (PowerSeries.map jev ufAA) =
    if Even i then unifAc (i / 2) jζ0 else 0 := by
  rw [PowerSeries.coeff_map, ufAA, PowerSeries.coeff_mk]
  split_ifs <;> simp [jev_ufAk]

theorem coeff_map_jev_ufBB (i : ℕ) : PowerSeries.coeff i (PowerSeries.map jev ufBB) =
    if Even i then unifBc (i / 2) jζ0 else 0 := by
  rw [PowerSeries.coeff_map, ufBB, PowerSeries.coeff_mk]
  split_ifs <;> simp [jev_ufBk]

theorem coeff_map_jev_ufU (k : ℕ) : PowerSeries.coeff k (PowerSeries.map jev ufU) =
    debyeU k (Real.tanh 1)⁻¹ := by
  rw [PowerSeries.coeff_map, ufU, PowerSeries.coeff_mk, ringHom_aeval_real jev jev_algebraMap,
    jev_P, debyeU_eq_eval]

/-- **`ufMatch` at `ζ₀`**: `a𝒜 − εζ₀^{1/2} b𝓑 = 𝒰` over `ℝ`. -/
theorem jMatch : PowerSeries.map jev ufA * PowerSeries.map jev ufAA +
    PowerSeries.C (-√jζ0) * (PowerSeries.map jev ufB * (PowerSeries.X * PowerSeries.map jev ufBB)) =
      PowerSeries.map jev ufU := by
  have h := congrArg (PowerSeries.map jev) ufMatch
  simp only [map_sub, map_mul, PowerSeries.map_X, PowerSeries.map_C, jev_W] at h
  rw [← h, map_neg]
  ring

/-! ### The three expansions at `ζ₀` -/

theorem AsympTo.trunc (N : ℕ) (f : PowerSeries ℝ) : AsympTo N (psTrunc N f) f :=
  ⟨0, 1, le_rfl, fun ν _ => by simp⟩

/-- `x(ν) = ν^{2/3}ζ₀`. -/
noncomputable def jx (ν : ℝ) : ℝ := ν ^ (2 / 3 : ℝ) * jζ0

theorem jx_pos {ν : ℝ} (hν : 0 < ν) : 0 < jx ν := mul_pos (Real.rpow_pos_of_pos hν _) jζ0_pos

theorem airyXi_jx {ν : ℝ} (hν : 0 < ν) : airyXi (jx ν) = ν * (1 - Real.tanh 1) := by
  rw [airyXi, jx, Real.mul_rpow (Real.rpow_pos_of_pos hν _).le jζ0_pos.le, ← Real.rpow_mul hν.le,
    ← jζ0_xi]
  norm_num; ring

theorem psTrunc_airy {c : ℕ → ℝ} {f : PowerSeries ℝ}
    (hf : ∀ k, PowerSeries.coeff k f = (-1) ^ k * c k / (1 - Real.tanh 1) ^ k) (N : ℕ) {ν : ℝ}
    (hν : 0 < ν) : psTrunc N f ν = ∑ k ∈ range N, (-1) ^ k * c k / airyXi (jx ν) ^ k := by
  unfold psTrunc
  refine sum_congr rfl fun k _ => ?_
  rw [hf, airyXi_jx hν, mul_pow, div_div, mul_comm (ν ^ k)]

theorem abs_le_of_alt {t B : ℝ} (n : ℕ) (h0 : 0 ≤ (-1) ^ n * t) (h1 : (-1) ^ n * t ≤ B) :
    |t| ≤ B := by
  have : |(-1) ^ n * t| = |t| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [← this, abs_of_nonneg h0]; exact h1

/-- `Ai(ν^{2/3}ζ₀)/P(ν) ∼ ∑ (−1)ᵏ u_k ξ₀^{−k} ν^{−k}` (9.7.5). -/
theorem jAi_asymp (N : ℕ) :
    AsympTo N (fun ν => Airy.Ai (jx ν) / airyAiPref (jx ν)) (PowerSeries.map jev ufA) := by
  refine ⟨airyU N / (1 - Real.tanh 1) ^ N, 1, le_rfl, fun ν hν => ?_⟩
  have hν0 : 0 < ν := by linarith
  have hx := jx_pos hν0
  have hP : 0 < airyAiPref (jx ν) := by unfold airyAiPref; positivity
  obtain ⟨h0, h1⟩ := dlmf_9_7_5_real hx N
  have h := abs_le_of_alt N h0 h1
  rw [psTrunc_airy coeff_map_jev_ufA N hν0]
  rw [show Airy.Ai (jx ν) / airyAiPref (jx ν) - ∑ k ∈ range N, (-1) ^ k * airyU k / airyXi (jx ν) ^ k
    = (Airy.Ai (jx ν) - airyAiPref (jx ν) * ∑ k ∈ range N, (-1) ^ k * airyU k / airyXi (jx ν) ^ k)
      / airyAiPref (jx ν) by field_simp, abs_div, abs_of_pos hP, div_le_iff₀ hP]
  refine h.trans (le_of_eq ?_)
  rw [airyXi_jx hν0, mul_pow]; field_simp

/-- `−Ai′(ν^{2/3}ζ₀)/P_D(ν) ∼ ∑ (−1)ᵏ v_k ξ₀^{−k} ν^{−k}` (9.7.6). -/
theorem jAiD_asymp {N : ℕ} (hN : 1 ≤ N) :
    AsympTo N (fun ν => -Airy.AiD (jx ν) / airyAiDPref (jx ν)) (PowerSeries.map jev ufB) := by
  refine ⟨-airyV N / (1 - Real.tanh 1) ^ N, 1, le_rfl, fun ν hν => ?_⟩
  have hν0 : 0 < ν := by linarith
  have hx := jx_pos hν0
  obtain ⟨h0, h1⟩ := dlmf_9_7_6_real hx hN
  have h := abs_le_of_alt (N + 1) h0 h1
  rw [psTrunc_airy coeff_map_jev_ufB N hν0]
  refine h.trans (le_of_eq ?_)
  rw [airyXi_jx hν0, mul_pow]; field_simp

/-- `Q(ν) = J_ν(ν sech 1)(2πν tanh 1)^{1/2}e^{ν(1 − tanh 1)}`. -/
noncomputable def jQ (ν : ℝ) : ℝ :=
  besselJR ν (ν * jz0) * √(2 * π * ν * Real.tanh 1) * Real.exp (-(ν * (Real.tanh 1 - 1)))

/-- **Debye's expansion 10.19.3 at `α = 1`**: `Q(ν) ∼ ∑ U_k(coth 1)ν^{−k}`. -/
theorem jQ_asymp {N : ℕ} (hN : 1 ≤ N) : AsympTo N jQ (PowerSeries.map jev ufU) := by
  obtain ⟨K, hK⟩ := dlmf_10_19_3_J one_pos hN
  obtain ⟨ν₁, h₁⟩ := eventually_atTop.1 hK
  refine ⟨K, max ν₁ 1, le_max_right _ _, fun ν hν => ?_⟩
  have h := h₁ ν (le_of_max_le_left hν)
  have e1 : psTrunc N (PowerSeries.map jev ufU) ν = debyeT N ν (Real.tanh 1)⁻¹ := by
    unfold psTrunc debyeT
    exact sum_congr rfl fun k _ => by rw [coeff_map_jev_ufU]
  have e2 : jQ ν = (besselJ ν ((ν / Real.cosh 1 : ℝ) : ℂ)).re * √(2 * π * ν * Real.tanh 1) *
      Real.exp (-(ν * (Real.tanh 1 - 1))) := by
    rw [jQ, besselJR, jz0, div_eq_mul_inv]
  rw [e1, e2]; exact h

/-! ### The `§2.8` solution `W₁` at `ζ₀` -/

theorem sumA_eq_psTrunc (m : ℕ) (ν : ℝ) :
    sumA unifAc ν (m + 1) jζ0 = psTrunc (2 * m + 1) (PowerSeries.map jev ufAA) ν := by
  induction m with
  | zero =>
    simp only [sumA, psTrunc, zero_add, mul_zero, sum_range_one, pow_zero, div_one,
      coeff_map_jev_ufAA]
    simp
  | succ m ih =>
    have hodd : ¬Even (2 * m + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩
    have hev : Even (2 * m + 1 + 1) := ⟨m + 1, by ring⟩
    rw [sumA] at ih ⊢
    rw [sum_range_succ, ih, show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, psTrunc, psTrunc,
      sum_range_succ _ (2 * m + 1 + 1), sum_range_succ _ (2 * m + 1), coeff_map_jev_ufAA,
      coeff_map_jev_ufAA, show (2 * m + 1 + 1) / 2 = m + 1 by omega]
    simp only [hodd, hev, ↓reduceIte, zero_div, add_zero]
    congr 2

theorem sumB_eq_psTrunc (m : ℕ) {ν : ℝ} (hν : 0 < ν) :
    ν ^ (1 / 3 : ℝ) * sumB unifBc ν (m + 1) jζ0 =
      psTrunc (2 * m + 1) (PowerSeries.X * PowerSeries.map jev ufBB) ν := by
  have h43 : ν ^ (4 / 3 : ℝ) = ν * ν ^ (1 / 3 : ℝ) := by
    rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add hν, Real.rpow_one]
  have h13 : 0 < ν ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hν _
  induction m with
  | zero => simp [sumB, psTrunc]
  | succ m ih =>
    have hodd : ¬Even (2 * m + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩
    have hev : Even (2 * m) := ⟨m, by ring⟩
    have e : sumB unifBc ν (m + 1 + 1) jζ0 = sumB unifBc ν (m + 1) jζ0 +
        unifBc m jζ0 / (ν ^ (2 * m) * ν ^ (4 / 3 : ℝ)) := by
      simp only [sumB, show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega,
        sum_range_succ]
    rw [e, mul_add, ih, psTrunc, psTrunc, show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring,
      sum_range_succ _ (2 * m + 1 + 1), sum_range_succ _ (2 * m + 1),
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, coeff_map_jev_ufBB,
      coeff_map_jev_ufBB, show 2 * m / 2 = m by omega, h43]
    simp only [hodd, hev, ↓reduceIte, zero_div, add_zero]
    congr 1
    field_simp
    ring

theorem airyAiDPref_eq {ν : ℝ} (hν : 0 < ν) :
    airyAiDPref (jx ν) = airyAiPref (jx ν) * (ν ^ (1 / 3 : ℝ) * √jζ0) := by
  have hx := jx_pos hν
  have h4 : 0 < jx ν ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx _
  have hsq : jx ν ^ (1 / 4 : ℝ) * jx ν ^ (1 / 4 : ℝ) = ν ^ (1 / 3 : ℝ) * √jζ0 := by
    rw [← Real.rpow_add hx, jx, Real.mul_rpow (Real.rpow_pos_of_pos hν _).le jζ0_pos.le,
      ← Real.rpow_mul hν.le, Real.sqrt_eq_rpow]
    norm_num
  unfold airyAiDPref airyAiPref
  rw [← hsq]
  field_simp

/-- `E(ν) = (Ai/P)·∑A_s ν^{−2s} + (Ai′/P)·∑B_s ν^{−2s−4/3}` at `ζ₀`. -/
noncomputable def jE (m : ℕ) (ν : ℝ) : ℝ :=
  Airy.Ai (jx ν) / airyAiPref (jx ν) * sumA unifAc ν (m + 1) jζ0 +
    Airy.AiD (jx ν) / airyAiPref (jx ν) * sumB unifBc ν (m + 1) jζ0

/-- **The Airy-side expansion matches Debye's**: `E(ν) ∼ ∑ U_k(coth 1)ν^{−k}`. -/
theorem jE_asymp (m : ℕ) : AsympTo (2 * m + 1) (jE m) (PowerSeries.map jev ufU) := by
  have h := ((jAi_asymp (2 * m + 1)).mul (AsympTo.trunc _ (PowerSeries.map jev ufAA))).add
    (((jAiD_asymp (by omega : 1 ≤ 2 * m + 1)).mul
      (AsympTo.trunc _ (PowerSeries.X * PowerSeries.map jev ufBB))).const_mul (-√jζ0))
  rw [jMatch] at h
  refine h.of_eq (eventually_gt_atTop 0 |>.mono fun ν hν => ?_)
  have hx := jx_pos hν
  have hP : 0 < airyAiPref (jx ν) := by unfold airyAiPref; positivity
  simp only [Pi.add_apply, Pi.mul_apply, jE]
  rw [sumA_eq_psTrunc, ← sumB_eq_psTrunc m hν, airyAiDPref_eq hν]
  have := Real.rpow_pos_of_pos hν (1 / 3 : ℝ)
  have := Real.sqrt_pos.2 jζ0_pos
  field_simp

/-- `R(ν) = W₁(ζ₀)/P(ν)` is asymptotic to the same series. -/
theorem jR_asymp (m : ℕ) (C₁ : ℝ) : ∃ K ν₀ : ℝ, 1 ≤ ν₀ ∧ ∀ ν ≥ ν₀, ∀ w : ℝ,
    |w - (Airy.Ai (jx ν) * sumA unifAc ν (m + 1) jζ0 +
        Airy.AiD (jx ν) * sumB unifBc ν (m + 1) jζ0)| ≤ C₁ / ν ^ (2 * (m + 1) - 1) * eAi (jx ν) →
      |w / airyAiPref (jx ν) - psTrunc (2 * m + 1) (PowerSeries.map jev ufU) ν| ≤
        K / ν ^ (2 * m + 1) := by
  obtain ⟨K, ν₀, h₀, hK⟩ := jE_asymp m
  refine ⟨K + |C₁| * √2, ν₀, h₀, fun ν hν w hw => ?_⟩
  have hν0 : 0 < ν := by linarith
  have hx := jx_pos hν0
  have hP : 0 < airyAiPref (jx ν) := by unfold airyAiPref; positivity
  have hN : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [hN, eAi_of_gt (by linarith [airyC_lt])] at hw
  have hAi : Airy.Ai (jx ν) ≤ airyAiPref (jx ν) := by
    have := (dlmf_9_7_5_real hx 0).2
    simpa [airyU] using this
  have hAi0 : 0 ≤ Airy.Ai (jx ν) := by
    have := (dlmf_9_7_5_real hx 0).1
    simpa using this
  have hE := hK ν hν
  have hpow : 0 < ν ^ (2 * m + 1) := pow_pos hν0 _
  have hsplit : w / airyAiPref (jx ν) - psTrunc (2 * m + 1) (PowerSeries.map jev ufU) ν =
      (jE m ν - psTrunc (2 * m + 1) (PowerSeries.map jev ufU) ν) +
        (w - (Airy.Ai (jx ν) * sumA unifAc ν (m + 1) jζ0 +
          Airy.AiD (jx ν) * sumB unifBc ν (m + 1) jζ0)) / airyAiPref (jx ν) := by
    simp only [jE]; field_simp; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have h2 : |(w - (Airy.Ai (jx ν) * sumA unifAc ν (m + 1) jζ0 +
      Airy.AiD (jx ν) * sumB unifBc ν (m + 1) jζ0)) / airyAiPref (jx ν)| ≤
        |C₁| * √2 / ν ^ (2 * m + 1) := by
    rw [abs_div, abs_of_pos hP, div_le_iff₀ hP]
    refine hw.trans ?_
    have hs := Real.sqrt_nonneg 2
    calc C₁ / ν ^ (2 * m + 1) * (√2 * Airy.Ai (jx ν))
        ≤ |C₁| / ν ^ (2 * m + 1) * (√2 * Airy.Ai (jx ν)) := by
          gcongr; exact le_abs_self _
      _ ≤ |C₁| / ν ^ (2 * m + 1) * (√2 * airyAiPref (jx ν)) := by gcongr
      _ = _ := by ring
  calc _ ≤ K / ν ^ (2 * m + 1) + |C₁| * √2 / ν ^ (2 * m + 1) := add_le_add hE h2
    _ = _ := by ring

/-! ### Proportional solutions -/

/-- Two solutions of `w″ = Pw` with zero Wronskian are proportional. -/
theorem ode_prop {P w₁ w₁' w₂ w₂' : ℝ → ℝ} (hP : Continuous P)
    (h₁ : ∀ x, HasDerivAt w₁ (w₁' x) x) (h₁' : ∀ x, HasDerivAt w₁' (P x * w₁ x) x)
    (h₂ : ∀ x, HasDerivAt w₂ (w₂' x) x) (h₂' : ∀ x, HasDerivAt w₂' (P x * w₂ x) x)
    (hW : ∀ x, w₁ x * w₂' x - w₁' x * w₂ x = 0) {x₀ : ℝ} (hx₀ : w₂ x₀ ≠ 0) (x : ℝ) :
    w₁ x = w₁ x₀ / w₂ x₀ * w₂ x := by
  set c := w₁ x₀ / w₂ x₀
  set D : ℝ → ℝ := fun t => w₁ t - c * w₂ t
  set D' : ℝ → ℝ := fun t => w₁' t - c * w₂' t
  have hD : ∀ t, HasDerivAt D (D' t) t := fun t => (h₁ t).sub ((h₂ t).const_mul c)
  have hD' : ∀ t, HasDerivAt D' (P t * D t) t := fun t =>
    ((h₁' t).sub ((h₂' t).const_mul c)).congr_deriv (by simp only [D]; ring)
  have h0 : D x₀ = 0 := by simp only [D, c]; field_simp; ring
  have h1 : D' x₀ = 0 := by
    have := hW x₀
    simp only [D', c]; field_simp; linear_combination -this
  suffices D x = 0 by simp only [D] at this; linarith
  rcases le_total x₀ x with h | h
  · obtain ⟨K, hK⟩ := (isCompact_Icc (a := x₀) (b := x)).exists_bound_of_continuousOn
      hP.continuousOn
    exact ode2_eq_zero_Icc (fun t ht => by simpa using hK t ht) (fun t _ => hD t)
      (fun t _ => hD' t) h0 h1 x ⟨h, le_rfl⟩
  · obtain ⟨K, hK⟩ := (isCompact_Icc (a := -x₀) (b := -x)).exists_bound_of_continuousOn
      (hP.comp continuous_neg).continuousOn
    have := ode2_eq_zero_Icc (W := fun s => P (-s)) (w := fun s => D (-s))
      (w' := fun s => -D' (-s)) (fun t ht => by simpa using hK t ht)
      (fun s _ => ((hD (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring))
      (fun s _ => ((hD' (-s)).comp s (hasDerivAt_neg s)).neg.congr_deriv (by ring))
      (by simpa using h0) (by simp [h1]) (-x) ⟨by linarith, le_rfl⟩
    simpa using this

/-! ### The constant -/

theorem unifQ_jζ0 : unifQ jζ0 = √jζ0 / Real.tanh 1 := by
  rw [unifQ_eq_pos jζ0_pos, unifZOf_jζ0, sqrt_one_sub_jz0, div_eq_mul_inv]

/-- `q₀^{−1/2}·2√π·x^{1/4} = √2·ν^{−1/3}·(2πν tanh 1)^{1/2}`. -/
theorem jconst_aux {ν : ℝ} (hν : 0 < ν) :
    unifQ jζ0 ^ (-(1 / 2 : ℝ)) * (2 * √π * jx ν ^ (1 / 4 : ℝ)) =
      √2 * ν ^ (-(1 / 3 : ℝ)) * √(2 * π * ν * Real.tanh 1) := by
  have hq := unifQ_pos jζ0
  have hx := jx_pos hν
  have ht := tanh_one_pos
  have hs := Real.sqrt_pos.2 jζ0_pos
  refine (pow_left_inj₀ (by positivity) (by positivity) (two_ne_zero)).1 ?_
  have e1 : (unifQ jζ0 ^ (-(1 / 2 : ℝ))) ^ 2 = Real.tanh 1 / √jζ0 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, unifQ_jζ0]; norm_num
    rw [Real.rpow_neg_one, inv_div]
  have e2 : (jx ν ^ (1 / 4 : ℝ)) ^ 2 = ν ^ (1 / 3 : ℝ) * √jζ0 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, jx,
      Real.mul_rpow (Real.rpow_pos_of_pos hν _).le jζ0_pos.le, ← Real.rpow_mul hν.le,
      Real.sqrt_eq_rpow]
    norm_num
  have e3 : (ν ^ (-(1 / 3 : ℝ))) ^ 2 * ν = ν ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hν.le, ← Real.rpow_add_one hν.ne']; norm_num
  have hc : Real.tanh 1 / √jζ0 * √jζ0 = Real.tanh 1 := div_mul_cancel₀ _ hs.ne'
  simp only [mul_pow]
  rw [e1, e2, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt (by positivity)]
  linear_combination (-4 * π * Real.tanh 1) * e3 + (4 * π * ν ^ (1 / 3 : ℝ)) * hc

/-- **The ratio at `ζ₀`**: `W_J(ζ₀)/P(ν) = √2 ν^{−1/3} Q(ν)`. -/
theorem jW_ratio {ν : ℝ} (hν : 0 < ν) :
    besselWJ ν jζ0 / airyAiPref (jx ν) = √2 * ν ^ (-(1 / 3 : ℝ)) * jQ ν := by
  have hq := unifQ_pos jζ0
  have hx := jx_pos hν
  have h4 : 0 < jx ν ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx _
  have hA := jconst_aux hν
  rw [besselWJ, liouvilleW, unifZOf_jζ0, besselJs, jQ, airyAiPref, airyXi_jx hν,
    show -(ν * (Real.tanh 1 - 1)) = -(-(ν * (1 - Real.tanh 1))) by ring, Real.exp_neg (-_)]
  rw [show √2 * ν ^ (-(1 / 3 : ℝ)) * (besselJR ν (ν * jz0) * √(2 * π * ν * Real.tanh 1) *
    (Real.exp (-(ν * (1 - Real.tanh 1))))⁻¹) = (√2 * ν ^ (-(1 / 3 : ℝ)) *
      √(2 * π * ν * Real.tanh 1)) * besselJR ν (ν * jz0) *
        (Real.exp (-(ν * (1 - Real.tanh 1))))⁻¹ by ring, ← hA]
  have := Real.exp_pos (-(ν * (1 - Real.tanh 1)))
  have := Real.sqrt_pos.2 Real.pi_pos
  field_simp

/-! ### `W_J = √2 ν^{−1/3}(1 + δ) W₁` -/

theorem abs_psTrunc_sub_one_le {f : PowerSeries ℝ} (hf : PowerSeries.coeff 0 f = 1) (N : ℕ)
    {ν : ℝ} (hν : 1 ≤ ν) : |psTrunc (N + 1) f ν - 1| ≤
      (∑ k ∈ range N, |PowerSeries.coeff (k + 1) f|) / ν := by
  have hν0 : 0 < ν := by linarith
  rw [psTrunc, sum_range_succ', hf, pow_zero, div_one, add_sub_cancel_right, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_div, abs_of_pos (pow_pos hν0 _)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hν0 (le_self_pow₀ hν (by omega))

theorem coeff_zero_jU : PowerSeries.coeff 0 (PowerSeries.map jev ufU) = 1 := by
  rw [coeff_map_jev_ufU, debyeU_eq_eval]
  simp [debyeUPoly_zero]

/-- **`W_J` is `√2ν^{−1/3}(1 + δ)` times the `§2.8` solution, `δ = O(ν^{1−2n})`.** -/
theorem besselWJ_eq {n : ℕ} (hn : 1 ≤ n) : ∃ C ν₀ : ℝ, 0 ≤ C ∧ 1 ≤ ν₀ ∧ ∀ ν ≥ ν₀,
    ∃ W W' : ℝ → ℝ, ∃ δ : ℝ, |δ| ≤ C / ν ^ (2 * n - 1) ∧
      (∀ x, besselWJ ν x = √2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δ) * W x) ∧
      (∀ x, |W x - (Airy.Ai (ν ^ (2 / 3 : ℝ) * x) * sumA unifAc ν n x +
          Airy.AiD (ν ^ (2 / 3 : ℝ) * x) * sumB unifBc ν n x)| ≤
        C / ν ^ (2 * n - 1) * eAi (ν ^ (2 / 3 : ℝ) * x)) ∧
      (∀ x, HasDerivAt W (W' x) x) ∧
      ∀ x, |W' x - (Airy.Ai (ν ^ (2 / 3 : ℝ) * x) *
            (sumA (fun s => deriv (unifAc s)) ν n x + ν ^ (4 / 3 : ℝ) * x * sumB unifBc ν n x) +
          Airy.AiD (ν ^ (2 / 3 : ℝ) * x) *
            (ν ^ (2 / 3 : ℝ) * sumA unifAc ν n x + sumB (fun s => deriv (unifBc s)) ν n x))| ≤
        C * ν ^ (2 / 3 : ℝ) / ν ^ (2 * n - 1) * envAiD (ν ^ (2 / 3 : ℝ) * x) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hN : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  obtain ⟨C₁, hC₁⟩ := bessel_J_W1 hn
  obtain ⟨KR, νR, hνR, hR⟩ := jR_asymp m C₁
  obtain ⟨KQ, νQ, hνQ, hQ⟩ := jQ_asymp (N := 2 * m + 1) (by omega)
  set S := ∑ k ∈ range (2 * m), |PowerSeries.coeff (k + 1) (PowerSeries.map jev ufU)|
  have hS : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  set C := max (2 * (|KQ| + |KR|)) |C₁|
  refine ⟨C, max (max νR νQ) (4 * S + 4 * |KR| + 1), le_max_of_le_right (by positivity),
    le_max_of_le_left (le_max_of_le_left hνR), fun ν hν => ?_⟩
  have hνR' : νR ≤ ν := (le_max_left _ _).trans ((le_max_left _ _).trans hν)
  have hνQ' : νQ ≤ ν := (le_max_right _ _).trans ((le_max_left _ _).trans hν)
  have hνS : 4 * S + 4 * |KR| + 1 ≤ ν := (le_max_right _ _).trans hν
  have hν1 : 1 ≤ ν := hνR.trans hνR'
  have hν0 : 0 < ν := by linarith
  obtain ⟨W, W', hW, hWr⟩ := hC₁ ν hν1
  have hx := jx_pos hν0
  have hP : 0 < airyAiPref (jx ν) := by unfold airyAiPref; positivity
  have hpow : ν ≤ ν ^ (2 * m + 1) := le_self_pow₀ hν1 (by omega)
  have hpow0 : 0 < ν ^ (2 * m + 1) := pow_pos hν0 _
  set T := psTrunc (2 * m + 1) (PowerSeries.map jev ufU) ν
  set R := W jζ0 / airyAiPref (jx ν)
  have hRT : |R - T| ≤ |KR| / ν ^ (2 * m + 1) :=
    (hR ν hνR' (W jζ0) (hW jζ0).2.2.1).trans (by gcongr; exact le_abs_self _)
  have hQT : |jQ ν - T| ≤ |KQ| / ν ^ (2 * m + 1) :=
    (hQ ν hνQ').trans (by gcongr; exact le_abs_self _)
  have hT1 : |T - 1| ≤ S / ν := abs_psTrunc_sub_one_le coeff_zero_jU (2 * m) hν1
  have hR4 : |KR| / ν ^ (2 * m + 1) ≤ 1 / 4 := by
    rw [div_le_iff₀ hpow0]; linarith
  have hS4 : S / ν ≤ 1 / 4 := by rw [div_le_iff₀ hν0]; linarith [abs_nonneg KR]
  have hRpos : 1 / 2 ≤ R := by
    have := abs_le.1 hRT; have := abs_le.1 hT1; linarith
  have hW0 : W jζ0 ≠ 0 := by
    intro h; simp only [R, h, zero_div] at hRpos; linarith
  refine ⟨W, W', jQ ν / R - 1, ?_, fun x => ?_, fun x => ?_, fun x => (hW x).1, fun x => ?_⟩
  · have hRp : 0 < R := by linarith
    rw [hN, show jQ ν / R - 1 = (jQ ν - R) / R by rw [sub_div, div_self hRp.ne'], abs_div, abs_of_pos hRp,
      div_le_iff₀ hRp]
    have h1 : |jQ ν - R| ≤ (|KQ| + |KR|) / ν ^ (2 * m + 1) := by
      calc |jQ ν - R| = |(jQ ν - T) - (R - T)| := by congr 1; ring
        _ ≤ |jQ ν - T| + |R - T| := abs_sub _ _
        _ ≤ _ := by rw [add_div]; exact add_le_add hQT hRT
    have hC : 2 * (|KQ| + |KR|) ≤ C := le_max_left _ _
    have h0 : 0 ≤ (|KQ| + |KR|) / ν ^ (2 * m + 1) := by positivity
    calc |jQ ν - R| ≤ (|KQ| + |KR|) / ν ^ (2 * m + 1) * (2 * R) := by nlinarith
      _ = 2 * (|KQ| + |KR|) / ν ^ (2 * m + 1) * R := by ring
      _ ≤ C / ν ^ (2 * m + 1) * R := by gcongr
  · have hprop := ode_prop (P := fun x => ν ^ 2 * x + unifPsiL x)
      ((continuous_const.mul continuous_id).add contDiff_unifPsiL.continuous)
      (fun x => (besselWJ_ode hν0 x).1) (fun x => (besselWJ_ode hν0 x).2)
      (fun x => (hW x).1) (fun x => (hW x).2.1) hWr hW0 x
    rw [hprop]
    congr 1
    have hratio := jW_ratio hν0
    have hR0 : R ≠ 0 := by linarith
    simp only [R] at hR0 ⊢
    rw [show besselWJ ν jζ0 / W jζ0 = (besselWJ ν jζ0 / airyAiPref (jx ν)) /
      (W jζ0 / airyAiPref (jx ν)) by field_simp, hratio]
    field_simp
    ring
  · rw [hN]
    refine ((hW x).2.2.1).trans ?_
    rw [hN]
    have := eAi_pos (ν ^ (2 / 3 : ℝ) * x)
    gcongr
    exact (le_abs_self _).trans (le_max_right _ _)
  · rw [hN]
    refine ((hW x).2.2.2).trans ?_
    rw [hN]
    have := envAiD_nonneg (ν ^ (2 / 3 : ℝ) * x)
    have : 0 ≤ ν ^ (2 / 3 : ℝ) := by positivity
    gcongr
    exact (le_abs_self _).trans (le_max_right _ _)

theorem abs_sumA_le {A : ℕ → ℝ → ℝ} {CA : ℕ → ℝ} (hA : ∀ s x, |A s x| ≤ CA s) {u : ℝ}
    (hu : 1 ≤ u) (n : ℕ) (x : ℝ) : |sumA A u n x| ≤ ∑ s ∈ range n, CA s := by
  unfold sumA
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  have hu0 : 0 < u := by linarith
  rw [abs_div, abs_of_pos (pow_pos hu0 _)]
  exact (div_le_self (abs_nonneg _) (one_le_pow₀ hu)).trans (hA s x)

theorem abs_sumB_le {B : ℕ → ℝ → ℝ} {CB : ℕ → ℝ} (hB : ∀ s x, |B s x| ≤ CB s) {u : ℝ}
    (hu : 1 ≤ u) (n : ℕ) (x : ℝ) : |sumB B u n x| ≤ ∑ s ∈ range (n - 1), CB s := by
  unfold sumB
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  have h1 : 1 ≤ u ^ (2 * s) * u ^ (4 / 3 : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu) (Real.one_le_rpow hu (by norm_num))
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < u ^ (2 * s) * u ^ (4 / 3 : ℝ))]
  exact (div_le_self (abs_nonneg _) h1).trans (hB s x)

/-- **DLMF 10.20.4**, in the form 2.8.15:
`J_ν(νz) = √2 q^{1/2} ν^{−1/3}[Ai(ν^{2/3}ζ)(∑_{k<n} A_k(ζ)ν^{−2k} + η₁) +
Ai′(ν^{2/3}ζ)(∑_{k<n−1} B_k(ζ)ν^{−2k−4/3} + η₂)]`, `|η_i| ≤ Cν^{1−2n}` uniformly for `z > 0`,
where `q = (ζ/(1 − z²))^{1/2}` (so `√2 q^{1/2} = (4ζ/(1 − z²))^{1/4}`, `dlmf_10_20_4`). -/
theorem dlmf_10_20_4_q {n : ℕ} (hn : 1 ≤ n) : ∃ C ν₀ : ℝ, 1 ≤ ν₀ ∧ ∀ ν ≥ ν₀, ∀ z : ℝ, 0 < z →
    ∃ η₁ η₂ : ℝ, besselJR ν (ν * z) = √2 * unifQ (unifZeta z) ^ (1 / 2 : ℝ) *
      ν ^ (-(1 / 3 : ℝ)) *
        (Airy.Ai (ν ^ (2 / 3 : ℝ) * unifZeta z) * (sumA unifAc ν n (unifZeta z) + η₁) +
          Airy.AiD (ν ^ (2 / 3 : ℝ) * unifZeta z) * (sumB unifBc ν n (unifZeta z) + η₂)) ∧
      |η₁| ≤ C / ν ^ (2 * n - 1) ∧ |η₂| ≤ C / ν ^ (2 * n - 1) := by
  obtain ⟨C, ν₀, hC, hν₀, h⟩ := besselWJ_eq hn
  choose CA hCA using unifAc_bounded
  choose CB hCB using unifBc_bounded
  set SA := ∑ s ∈ range n, CA s
  set SB := ∑ s ∈ range (n - 1), CB s
  have hSA : 0 ≤ SA := sum_nonneg fun s _ => (abs_nonneg _).trans (hCA s 0)
  have hSB : 0 ≤ SB := sum_nonneg fun s _ => (abs_nonneg _).trans (hCB s 0)
  set D := decompC * C
  have hD : 0 ≤ D := mul_nonneg (le_trans (Real.sqrt_nonneg 2) (le_max_left _ _)) hC
  refine ⟨C * (SA + SB) + (1 + C) * D, ν₀, hν₀, fun ν hν z hz => ?_⟩
  have hν1 : 1 ≤ ν := hν₀.trans hν
  have hν0 : 0 < ν := by linarith
  obtain ⟨W, -, δ, hδ, hWJ, hWb, -⟩ := h ν hν
  set ζ := unifZeta z
  set N := 2 * n - 1
  have hpow0 : 0 < ν ^ N := pow_pos hν0 _
  have hpow1 : 1 ≤ ν ^ N := one_le_pow₀ hν1
  obtain ⟨η₁, η₂, he, hη₁, hη₂⟩ := exists_decomp_Ai (hWb ζ)
  have hA := abs_sumA_le hCA hν1 n ζ
  have hB := abs_sumB_le hCB hν1 n ζ
  have hδ1 : |δ| ≤ C := hδ.trans (div_le_self hC hpow1)
  have h1δ : |1 + δ| ≤ 1 + C := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  have hη : ∀ {η s S : ℝ}, |η| ≤ decompC * (C / ν ^ N) → |s| ≤ S → 0 ≤ S → S ≤ SA + SB →
      |δ * s + (1 + δ) * η| ≤ (C * (SA + SB) + (1 + C) * D) / ν ^ N := by
    intro η s S hη hs hS hSS
    calc |δ * s + (1 + δ) * η| ≤ |δ| * |s| + |1 + δ| * |η| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_); rw [abs_mul, abs_mul]
      _ ≤ C / ν ^ N * S + (1 + C) * (decompC * (C / ν ^ N)) := by
          gcongr
      _ ≤ C / ν ^ N * (SA + SB) + (1 + C) * (decompC * (C / ν ^ N)) := by
          gcongr
      _ = (C * (SA + SB) + (1 + C) * D) / ν ^ N := by simp only [D]; ring
  have hη₁' : |η₁| ≤ decompC * (C / ν ^ N) := hη₁
  have hη₂' : |η₂| ≤ decompC * (C / ν ^ N) := hη₂
  refine ⟨δ * sumA unifAc ν n ζ + (1 + δ) * η₁, δ * sumB unifBc ν n ζ + (1 + δ) * η₂, ?_,
    hη hη₁' hA hSA (by linarith), hη hη₂' hB hSB (by linarith)⟩
  have hJ : besselJR ν (ν * z) = besselJs ν z := rfl
  rw [hJ, besselJs_eq hz, hWJ]
  have : W ζ = Airy.Ai (ν ^ (2 / 3 : ℝ) * ζ) * sumA unifAc ν n ζ +
      Airy.AiD (ν ^ (2 / 3 : ℝ) * ζ) * sumB unifBc ν n ζ +
      (Airy.Ai (ν ^ (2 / 3 : ℝ) * ζ) * η₁ + Airy.AiD (ν ^ (2 / 3 : ℝ) * ζ) * η₂) := by
    rw [← he]; ring
  rw [this]; ring

/-- `(4ζ/(1 − z²))^{1/4} = √2 q^{1/2}` for `z ≠ 1`. -/
theorem dlmf_10_20_4_pref {z : ℝ} (hz : 0 < z) (h1 : z ≠ 1) :
    (4 * unifZeta z / (1 - z ^ 2)) ^ (1 / 4 : ℝ) = √2 * unifQ (unifZeta z) ^ (1 / 2 : ℝ) := by
  have hq := unifQ_pos (unifZeta z)
  have hsq := unifQ_sq_mul (unifZeta z)
  rw [unifZOf_unifZeta hz] at hsq
  have hz2 : 1 - z ^ 2 ≠ 0 := by
    intro h
    have : (z - 1) * (z + 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h' | h'
    · exact h1 (by linarith)
    · linarith
  have hr : (unifQ (unifZeta z) ^ (1 / 2 : ℝ)) ^ 4 = unifQ (unifZeta z) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]; norm_num
  have e : 4 * unifZeta z / (1 - z ^ 2) = (√2 * unifQ (unifZeta z) ^ (1 / 2 : ℝ)) ^ 4 := by
    rw [mul_pow, hr, show √2 ^ 4 = (√2 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num),
      div_eq_iff hz2]
    linear_combination (-4) * hsq
  rw [e, show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)

/-- **DLMF 10.20.4** (`z ≠ 1`; at `z = 1` see `dlmf_10_20_4_q`):
`J_ν(νz) ∼ (4ζ/(1 − z²))^{1/4}(Ai(ν^{2/3}ζ)/ν^{1/3} ∑ A_k(ζ)/ν^{2k} +
Ai′(ν^{2/3}ζ)/ν^{5/3} ∑ B_k(ζ)/ν^{2k})`, uniformly for `z > 0`, with the remainders in the
form 2.8.15. -/
theorem dlmf_10_20_4 {n : ℕ} (hn : 1 ≤ n) : ∃ C ν₀ : ℝ, 1 ≤ ν₀ ∧ ∀ ν ≥ ν₀, ∀ z : ℝ, 0 < z →
    z ≠ 1 → ∃ η₁ η₂ : ℝ, besselJR ν (ν * z) = (4 * unifZeta z / (1 - z ^ 2)) ^ (1 / 4 : ℝ) *
      ν ^ (-(1 / 3 : ℝ)) *
        (Airy.Ai (ν ^ (2 / 3 : ℝ) * unifZeta z) * (sumA unifAc ν n (unifZeta z) + η₁) +
          Airy.AiD (ν ^ (2 / 3 : ℝ) * unifZeta z) * (sumB unifBc ν n (unifZeta z) + η₂)) ∧
      |η₁| ≤ C / ν ^ (2 * n - 1) ∧ |η₂| ≤ C / ν ^ (2 * n - 1) := by
  obtain ⟨C, ν₀, hν₀, h⟩ := dlmf_10_20_4_q hn
  refine ⟨C, ν₀, hν₀, fun ν hν z hz h1 => ?_⟩
  rw [dlmf_10_20_4_pref hz h1]
  exact h ν hν z hz

end Azurite.DLMF
