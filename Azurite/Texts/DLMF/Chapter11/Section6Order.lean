/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter2.Section1Generalized
public import Azurite.Texts.DLMF.Chapter5.Section11Shift
public import Azurite.Texts.DLMF.Chapter11.Section4

@[expose] public section

/-!
# DLMF §11.6(ii) Large `|ν|`, fixed `z`

Source: <https://dlmf.nist.gov/11.6#ii>. In `|ph ν| ≤ π − δ` the numbers `|ν + 3/2 + j|`, `j ≥ 0`, are at least `sin(½δ)|ν|`, so the terms of 11.2.1 and
11.2.2 decrease in order by a factor `ν` each time.

* "The series can be regarded as generalized asymptotic expansions" (§2.1(v)): `dlmf_11_6_5_generalized`.
* **11.6.5** (`dlmf_11_6_5`): the first term, with 5.11.7. The power `(ez/(2ν))^ν` is `exp(ν(1 + ln(½z) − ln ν))` (`struveOrderLead`); for `z = x > 0` it is
  the principal value (`struveOrderLead_ofReal`).
-/

open Complex Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

/-- The sector `|ph ν| ≤ π − δ`, `ν → ∞`. -/
noncomputable def orderInf (δ : ℝ) : Filter ℂ := Bornology.cobounded ℂ ⊓ 𝓟 (closedSectorDLMF 0 (π - δ))

theorem mem_orderSector {ω : ℝ} {ν : ℂ} : ν ∈ closedSectorDLMF 0 ω ↔ ν ≠ 0 ∧ |arg ν| ≤ ω := by
  simp [closedSectorDLMF]

/-- `|ν + 3/2 + j| ≥ m` for all `j`, for `|ν|` large in the sector. -/
theorem eventually_order_ge {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) (m : ℝ) : ∀ᶠ ν : ℂ in orderInf δ, ∀ j : ℕ, m ≤ ‖ν + 3 / 2 + j‖ := by
  have hs : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have h1 : ∀ᶠ ν : ℂ in orderInf δ, m / Real.sin (δ / 2) ≤ ‖ν‖ := (tendsto_norm_cobounded_atTop.eventually_ge_atTop _).filter_mono inf_le_left
  have h2 : ∀ᶠ ν : ℂ in orderInf δ, ν ∈ closedSectorDLMF 0 (π - δ) := mem_inf_of_right (mem_principal_self _)
  filter_upwards [h1, h2] with ν h1 h2 j
  have h3 := norm_add_ofReal_ge hδ.le hδπ (mem_orderSector.1 h2).2 (t := 3 / 2 + j) (by positivity)
  rw [div_le_iff₀ hs] at h1
  rw [show ν + 3 / 2 + (j : ℂ) = ν + ((3 / 2 + j : ℝ) : ℂ) by push_cast; ring]
  refine le_trans ?_ h3
  nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

theorem struveC_step {ν : ℂ} (k : ℕ) (h : ν + 3 / 2 + k ≠ 0) : struveC ν (k + 1) = -struveC ν k * (((k : ℂ) + 3 / 2) * (ν + 3 / 2 + k))⁻¹ := by
  have n1 : (k : ℂ) + 3 / 2 ≠ 0 := by
    rw [show (k : ℂ) + 3 / 2 = ((k + 3 / 2 : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_ne_zero.2 (by positivity)
  have e1 := inv_Gamma_eq_mul_inv_Gamma_add_one ((k : ℂ) + 3 / 2)
  have e2 := inv_Gamma_eq_mul_inv_Gamma_add_one (ν + 3 / 2 + k)
  rw [struveC, struveC, show ν + (k : ℂ) + 3 / 2 = ν + 3 / 2 + k by ring, e1, e2, pow_succ,
    show ((k + 1 : ℕ) : ℂ) + 3 / 2 = (k : ℂ) + 3 / 2 + 1 by push_cast; ring,
    show ν + ((k + 1 : ℕ) : ℂ) + 3 / 2 = ν + 3 / 2 + k + 1 by push_cast; ring]
  generalize (Gamma ((k : ℂ) + 3 / 2 + 1))⁻¹ = g1
  generalize (Gamma (ν + 3 / 2 + k + 1))⁻¹ = g2
  generalize (k : ℂ) + 3 / 2 = a at *
  generalize ν + 3 / 2 + (k : ℂ) = b at *
  field_simp

theorem norm_struveC_add_le {ν : ℂ} (h : ∀ j : ℕ, 1 ≤ ‖ν + 3 / 2 + j‖) (n j : ℕ) : ‖struveC ν (n + j)‖ ≤ ‖struveC ν n‖ * (1 / (j ! : ℝ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := h (n + j)
    have hn3 : ‖((n + j : ℕ) : ℂ) + 3 / 2‖ = ((n + j : ℕ) : ℝ) + 3 / 2 := by
      rw [show ((n + j : ℕ) : ℂ) + 3 / 2 = ((((n + j : ℕ) : ℝ) + 3 / 2 : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_of_nonneg (by positivity)]
    have h2 : (j : ℝ) + 1 ≤ ‖((n + j : ℕ) : ℂ) + 3 / 2‖ * ‖ν + 3 / 2 + ((n + j : ℕ) : ℂ)‖ := by
      rw [hn3]; push_cast
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      push_cast at h1
      nlinarith
    have hpos : (0 : ℝ) < j + 1 := by positivity
    rw [← add_assoc, struveC_step _ (norm_pos_iff.1 (by linarith)), norm_mul, norm_neg, norm_inv, norm_mul]
    calc _ ≤ ‖struveC ν n‖ * (1 / (j ! : ℝ)) * ((j : ℝ) + 1)⁻¹ := mul_le_mul ih (inv_anti₀ hpos h2) (by positivity) (by positivity)
      _ = _ := by rw [Nat.factorial_succ]; push_cast; field_simp

/-- `|∑_{k≥n} c_k(ν)u^k| ≤ |c_n(ν)uⁿ|e^{|u|}`. -/
theorem norm_pseries_struveC_sub_le {ν : ℂ} (h : ∀ j : ℕ, 1 ≤ ‖ν + 3 / 2 + j‖) (n : ℕ) (u : ℂ) :
    ‖pseries (struveC ν) u - ∑ k ∈ Finset.range n, struveC ν k * u ^ k‖ ≤ ‖struveC ν n * u ^ n‖ * Real.exp ‖u‖ := by
  have hs := (struveC_entire ν).summable u
  have e : pseries (struveC ν) u - ∑ k ∈ Finset.range n, struveC ν k * u ^ k = ∑' j, struveC ν (j + n) * u ^ (j + n) := by
    rw [pseries, ← hs.sum_add_tsum_nat_add n, add_sub_cancel_left]
  have hb : ∀ j, ‖struveC ν (j + n) * u ^ (j + n)‖ ≤ ‖struveC ν n * u ^ n‖ * (‖u‖ ^ j / (j ! : ℝ)) := fun j => by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, add_comm j n, pow_add]
    calc _ ≤ ‖struveC ν n‖ * (1 / (j ! : ℝ)) * (‖u‖ ^ n * ‖u‖ ^ j) := by gcongr; exact norm_struveC_add_le h n j
      _ = _ := by ring
  have hexp : HasSum (fun j : ℕ => ‖struveC ν n * u ^ n‖ * (‖u‖ ^ j / (j ! : ℝ))) (‖struveC ν n * u ^ n‖ * Real.exp ‖u‖) := by
    rw [Real.exp_eq_exp_ℝ]; exact (NormedSpace.expSeries_div_hasSum_exp ‖u‖).mul_left _
  rw [e]
  exact tsum_of_norm_bounded hexp hb

/-- The terms of 11.2.1 (`σ = 1`) and 11.2.2 (`σ = −1`). -/
noncomputable def struveTermO (σ z : ℂ) (k : ℕ) (ν : ℂ) : ℂ := (1 / 2 * z) ^ (ν + 1) * (struveC ν k * (σ * (1 / 4 * z ^ 2)) ^ k)

/-- The remainder after `n` terms is at most `e^{¼|z|²}` times the `n`-th term. -/
theorem norm_sub_struveTermO_le {ν : ℂ} (h1 : ∀ j : ℕ, 1 ≤ ‖ν + 3 / 2 + j‖) (σ z : ℂ) (n : ℕ) :
    ‖(1 / 2 * z) ^ (ν + 1) * pseries (struveC ν) (σ * (1 / 4 * z ^ 2)) - ∑ k ∈ Finset.range n, struveTermO σ z k ν‖ ≤
      Real.exp ‖σ * (1 / 4 * z ^ 2)‖ * ‖struveTermO σ z n ν‖ := by
  set u := σ * (1 / 4 * z ^ 2)
  have h2 := norm_pseries_struveC_sub_le h1 n u
  have e : (1 / 2 * z) ^ (ν + 1) * pseries (struveC ν) u - ∑ k ∈ Finset.range n, struveTermO σ z k ν =
      (1 / 2 * z) ^ (ν + 1) * (pseries (struveC ν) u - ∑ k ∈ Finset.range n, struveC ν k * u ^ k) := by
    rw [mul_sub, Finset.mul_sum]; rfl
  rw [e, norm_mul, struveTermO, norm_mul ((1 / 2 * z) ^ (ν + 1))]
  calc _ ≤ ‖(1 / 2 * z) ^ (ν + 1)‖ * (‖struveC ν n * u ^ n‖ * Real.exp ‖u‖) := by gcongr
    _ = _ := by ring

theorem gen_expansion_aux {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) (σ : ℂ) (z : ℂ) :
    IsGenAsympExpansionDLMF (orderInf δ) (struveTermO σ z) (fun ν => (1 / 2 * z) ^ (ν + 1) * pseries (struveC ν) (σ * (1 / 4 * z ^ 2)))
      (struveTermO σ z) := by
  set u := σ * (1 / 4 * z ^ 2)
  refine ⟨fun s => ?_, fun n => ?_⟩
  · -- the ratio of consecutive terms
    unfold IsLittleODLMF
    refine squeeze_zero_norm' (a := fun ν : ℂ => ‖u‖ * ‖ν + 3 / 2 + s‖⁻¹) ?_ ?_
    · filter_upwards [eventually_order_ge hδ hδπ 1] with ν h1
      have hne : ν + 3 / 2 + s ≠ 0 := norm_pos_iff.1 (by linarith [h1 s])
      have hn3 : 1 ≤ ‖(s : ℂ) + 3 / 2‖ := by
        rw [show (s : ℂ) + 3 / 2 = ((s + 3 / 2 : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_of_nonneg (by positivity)]
        linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
      by_cases h0 : struveTermO σ z s ν = 0
      · rw [h0, div_zero, norm_zero]; positivity
      · have e : struveTermO σ z (s + 1) ν / struveTermO σ z s ν = -(u * (((s : ℂ) + 3 / 2) * (ν + 3 / 2 + s))⁻¹) := by
          rw [div_eq_iff h0, struveTermO, struveTermO, struveC_step s hne, pow_succ]; ring
        rw [e, norm_neg, norm_mul u, norm_inv, norm_mul ((s : ℂ) + 3 / 2)]
        refine mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith [h1 s]) ?_) (norm_nonneg _)
        exact le_mul_of_one_le_left (norm_nonneg _) hn3
    · have h2 : Tendsto (fun ν : ℂ => ‖ν + 3 / 2 + s‖) (orderInf δ) atTop := tendsto_atTop.2 fun b => (eventually_order_ge hδ hδπ b).mono fun ν h => h s
      simpa using h2.inv_tendsto_atTop.const_mul ‖u‖
  · refine ⟨Real.exp ‖u‖, eventually_map.2 ?_⟩
    filter_upwards [eventually_order_ge hδ hδπ 1] with ν h1
    rw [norm_div]
    exact div_le_of_le_mul₀ (norm_nonneg _) (Real.exp_pos _).le (norm_sub_struveTermO_le h1 σ z n)

/-- **DLMF §11.6(ii)**: the series 11.2.1 and 11.2.2 are generalized asymptotic expansions as `ν → ∞` in `|ph ν| ≤ π − δ`: they are asymptotic scales, and
the remainder after `n` terms is `O` of the `n`-th term. -/
theorem dlmf_11_6_5_generalized {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) (z : ℂ) :
    IsGenAsympExpansionDLMF (orderInf δ) (struveTermO 1 z) (fun ν => struveH ν z) (struveTermO 1 z) ∧
      IsGenAsympExpansionDLMF (orderInf δ) (struveTermO (-1) z) (fun ν => struveL ν z) (struveTermO (-1) z) := by
  constructor
  · have h := gen_expansion_aux hδ hδπ 1 z
    rwa [show (fun ν => (1 / 2 * z) ^ (ν + 1) * pseries (struveC ν) (1 * (1 / 4 * z ^ 2))) = fun ν => struveH ν z from funext fun ν => by
      rw [struveH_eq, qser, one_mul]] at h
  · have h := gen_expansion_aux hδ hδπ (-1) z
    rwa [show (fun ν => (1 / 2 * z) ^ (ν + 1) * pseries (struveC ν) (-1 * (1 / 4 * z ^ 2))) = fun ν => struveL ν z from funext fun ν => by
      rw [struveL_eq, neg_one_mul]] at h

/-- `z/(πν√2)·(ez/(2ν))^ν`, the power being `exp(ν(1 + ln(½z) − ln ν))`. -/
noncomputable def struveOrderLead (z ν : ℂ) : ℂ := z / (π * ν * √2) * cexp (ν * (1 + log (1 / 2 * z) - log ν))

/-- For `x > 0` the power in 11.6.5 is the principal value. -/
theorem struveOrderLead_ofReal {x : ℝ} (hx : 0 < x) {ν : ℂ} (hν : ν ≠ 0) (h : arg ν ≠ π) :
    struveOrderLead x ν = x / (π * ν * √2) * ((Real.exp 1 : ℂ) * x / (2 * ν)) ^ ν := by
  have hx2 : 0 < x / 2 := by positivity
  have e : (Real.exp 1 : ℂ) * x / (2 * ν) = ((Real.exp 1 * (x / 2) : ℝ) : ℂ) * ν⁻¹ := by push_cast; field_simp
  rw [struveOrderLead, e, cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 (by positivity)) (inv_ne_zero hν)),
    log_ofReal_mul (by positivity) (inv_ne_zero hν), log_inv _ h, Real.log_mul (Real.exp_pos 1).ne' hx2.ne', Real.log_exp,
    show 1 / 2 * (x : ℂ) = ((x / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_log hx2.le]
  congr 2; push_cast; ring

/-- **DLMF 11.6.5**: `𝐇_ν(z), 𝐋_ν(z) ∼ z/(πν√2)·(ez/(2ν))^ν`, `|ph ν| ≤ π − δ`, `z ≠ 0`. -/
theorem dlmf_11_6_5 {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) {z : ℂ} (hz : z ≠ 0) :
    AsympEqDLMF (orderInf δ) (fun ν => struveH ν z) (struveOrderLead z) ∧ AsympEqDLMF (orderInf δ) (fun ν => struveL ν z) (struveOrderLead z) := by
  have hq := half_mul_ne_zero hz
  have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.pi_pos)
  have hs2 : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hππ : (√π : ℂ) * √π = π := by exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
  have h22 : ((√2 : ℝ) : ℂ) * √2 = 2 := by exact_mod_cast Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hG := dlmf_5_11_7 one_pos (3 / 2) hδ hδπ
  have hν0 : ∀ᶠ ν : ℂ in orderInf δ, ν ≠ 0 := mem_inf_of_right (mem_principal.2 fun ν h => (mem_orderSector.1 h).1)
  have hGne : ∀ᶠ ν : ℂ in orderInf δ, Gamma (ν + 3 / 2) ≠ 0 := (eventually_order_ge hδ hδπ 1).mono fun ν h => Complex.Gamma_ne_zero fun j hj => by
    have := h j; rw [hj, neg_add_cancel, norm_zero] at this; linarith
  -- the first term
  have h0 : ∀ σ : ℂ, Tendsto (fun ν => struveTermO σ z 0 ν / struveOrderLead z ν) (orderInf δ) (𝓝 1) := fun σ => by
    have h1 := hG.inv₀ one_ne_zero
    rw [inv_one] at h1
    refine h1.congr' ?_
    filter_upwards [hν0, hGne] with ν h2 h3
    have e1 : (1 * ν : ℂ) ^ (1 * ν + 3 / 2 - 1 / 2) = cexp (ν * log ν) * ν := by
      rw [one_mul, show ν + 3 / 2 - 1 / 2 = ν + 1 by ring, cpow_add _ _ h2, cpow_one, cpow_def_of_ne_zero h2, mul_comm (log ν)]
    have e2 : struveOrderLead z ν = z / (π * ν * √2) * (cexp ν * (1 / 2 * z) ^ ν * (cexp (ν * log ν))⁻¹) := by
      rw [struveOrderLead, cpow_def_of_ne_zero hq, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
      congr 2; ring
    have hp : (1 / 2 * z) ^ ν ≠ 0 := cpow_ne_zero_of_ne_zero hq _
    have hE := Complex.exp_ne_zero (ν * log ν)
    have hE2 := Complex.exp_ne_zero ν
    simp only [ofReal_one] at *
    rw [e1, e2, struveTermO, struveC]
    simp only [pow_zero, mul_one, one_mul, Nat.cast_zero, zero_add, add_zero]
    rw [half_cpow_add_one hz, Gamma_three_halves, Real.sqrt_mul (by norm_num) π, Complex.exp_neg, ofReal_mul, ← hππ]
    generalize (1 / 2 * z) ^ ν = p at *
    generalize cexp (ν * log ν) = E at *
    generalize cexp ν = E2 at *
    generalize Gamma (ν + 3 / 2) = G at *
    field_simp
  have key : ∀ σ : ℂ, AsympEqDLMF (orderInf δ) (fun ν => (1 / 2 * z) ^ (ν + 1) * pseries (struveC ν) (σ * (1 / 4 * z ^ 2))) (struveOrderLead z) := by
    intro σ
    set F : ℂ → ℂ := fun ν => (1 / 2 * z) ^ (ν + 1) * pseries (struveC ν) (σ * (1 / 4 * z ^ 2)) with hF
    have hs := (gen_expansion_aux hδ hδπ σ z).1
    set K := Real.exp ‖σ * (1 / 4 * z ^ 2)‖
    -- `F − T₀ = O(T₁) = o(T₀)`
    have hT0 : ∀ᶠ ν in orderInf δ, struveTermO σ z 0 ν ≠ 0 := by
      filter_upwards [(h0 σ).eventually_ne one_ne_zero] with ν h1 h2
      exact h1 (by rw [h2, zero_div])
    have h1 : Tendsto (fun ν => (F ν - struveTermO σ z 0 ν) / struveTermO σ z 0 ν) (orderInf δ) (𝓝 0) := by
      have h2 : Tendsto (fun ν => K * ‖struveTermO σ z 1 ν / struveTermO σ z 0 ν‖) (orderInf δ) (𝓝 0) := by
        have h3 := ((hs 0).norm).const_mul K
        rwa [norm_zero, mul_zero] at h3
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [eventually_order_ge hδ hδπ 1] with ν h3
      have h4 := norm_sub_struveTermO_le h3 σ z 1
      rw [Finset.sum_range_one] at h4
      rw [norm_div, norm_div, mul_div_assoc']
      exact div_le_div_of_nonneg_right h4 (norm_nonneg _)
    have h2 := (h1.add_const 1).mul (h0 σ)
    rw [zero_add, one_mul] at h2
    refine h2.congr' ?_
    filter_upwards [hT0] with ν h3
    rw [sub_div, div_self h3, sub_add_cancel, div_mul_div_cancel₀ h3]
  have k1 := key 1
  have k2 := key (-1)
  rw [show (fun ν => (1 / 2 * z) ^ (ν + 1) * pseries (struveC ν) (1 * (1 / 4 * z ^ 2))) = fun ν => struveH ν z from funext fun ν => by
    rw [struveH_eq, qser, one_mul]] at k1
  rw [show (fun ν => (1 / 2 * z) ^ (ν + 1) * pseries (struveC ν) (-1 * (1 / 4 * z ^ 2))) = fun ν => struveL ν z from funext fun ν => by
    rw [struveL_eq, neg_one_mul]] at k2
  exact ⟨k1, k2⟩

end Azurite.DLMF
