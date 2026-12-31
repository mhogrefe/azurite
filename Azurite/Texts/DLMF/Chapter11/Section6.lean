/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section17Hankel
public import Azurite.Texts.DLMF.Chapter10.Section40
public import Azurite.Texts.DLMF.Chapter11.Section5Real

@[expose] public section

/-!
# DLMF §11.6(i) Large `|z|`, fixed `ν`

Source: <https://dlmf.nist.gov/11.6>.

* **11.6.1** (`dlmf_11_6_1`), `|ph z| ≤ π − δ`, every `ν`: Watson's lemma in the enlarged sector (`expansion_of_eq_laplace`) for 11.5.2; `(1 + t²)^{ν−½}`
  is analytic for `|ph t| < ½π`.
* **The remainder** (`dlmf_11_6_1_remainder`), `ν` real, `z = x > 0`, `m + ½ − ν ≥ 0`: `R_m = θT_m`, `T_m` the first neglected term, `0 < θ ≤ 1`, and
  `θ < 1` if `m + ½ − ν > 0`. For `m = ν − ½` the series ends with `T_m`, so `R_m = T_m`: "numerically less" on the page is "at most" there.
* **11.6.2** (`dlmf_11_6_2`), `|ph z| ≤ ½π − δ`, every `ν`, without a loop integral:
  `𝐌_ν(z) = (2/π)sin(νπ)K_ν(z) − (e^{iπν/2}𝐊_ν(−iz) − e^{−iπν/2}𝐊_ν(iz))/(2i)` (`struveM_eq_struveK`), and `K_ν(z)` is exponentially small.
-/

open Complex Filter Topology Set MeasureTheory Asymptotics
open scoped Real Nat Interval

namespace Azurite.DLMF

/-! ### The terms -/

/-- The `k`-th term `π⁻¹Γ(k+½)(½z)^{ν−2k−1}/Γ(ν+½−k)` of 11.6.1. -/
noncomputable def struveKTerm (ν : ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  1 / π * (Gamma ((k : ℂ) + 1 / 2) * (1 / 2 * z) ^ (ν - 2 * k - 1) / Gamma (ν + 1 / 2 - k))

theorem factorial_mul_choose_succ (a : ℂ) (k : ℕ) :
    ((k + 1)! : ℂ) * Ring.choose a (k + 1) = (a - k) * ((k ! : ℂ) * Ring.choose a k) := by
  rw [factorial_mul_choose_eq, factorial_mul_choose_eq, ascPochhammer_succ_eval, pow_succ]; ring

/-- `k! \binom{a}{k}/Γ(a+1) = 1/Γ(a+1−k)`, every `a`. -/
theorem factorial_mul_choose_mul_inv_Gamma (a : ℂ) (k : ℕ) :
    (k ! : ℂ) * Ring.choose a k * (Gamma (a + 1))⁻¹ = (Gamma (a + 1 - k))⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := inv_Gamma_eq_mul_inv_Gamma_add_one (a - k)
    rw [factorial_mul_choose_succ, mul_assoc, ih, show a + 1 - ((k + 1 : ℕ) : ℂ) = a - k by push_cast; ring, h]
    congr 3; ring

/-- The term as `2(½z)^ν/(√πΓ(ν+½)) · (2k)! b/z^{2k+1}` when `k! b/Γ(ν+½) = 1/Γ(ν+½−k)`. -/
theorem struveKTerm_eq {ν b : ℂ} {k : ℕ} (hb : (k ! : ℂ) * b * (Gamma (ν + 1 / 2))⁻¹ = (Gamma (ν + 1 / 2 - k))⁻¹) {z : ℂ} (hz : z ≠ 0) :
    struveKTerm ν k z = 2 * (1 / 2 * z) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) * (((2 * k)! : ℂ) * b / z ^ (2 * k + 1)) := by
  have hq := half_mul_ne_zero hz
  have hππ : (√π : ℂ) * √π = π := by exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
  have hπ : (√π : ℂ) ≠ 0 := by
    have := Real.sqrt_pos.2 Real.pi_pos
    exact_mod_cast this.ne'
  have hk : ((k ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hG := Gamma_nat_add_half_mul_factorial k
  have hG' : Gamma ((k : ℂ) + 1 / 2) = ((2 * k)! : ℂ) / 4 ^ k * ((√π : ℝ) : ℂ) / (k ! : ℂ) := by rw [← hG]; field_simp
  have hp : (1 / 2 * z) ^ (ν - 2 * k - 1) = (1 / 2 * z) ^ ν * (2 * 4 ^ k) / z ^ (2 * k + 1) := by
    rw [show ν - 2 * k - 1 = ν - ((2 * k + 1 : ℕ) : ℂ) by push_cast; ring, cpow_sub _ _ hq, cpow_natCast, mul_pow,
      show (1 / 2 : ℂ) ^ (2 * k + 1) = (2 * 4 ^ k)⁻¹ by
        rw [pow_succ, pow_mul, show (1 / 2 : ℂ) ^ 2 = (4 : ℂ)⁻¹ by norm_num, inv_pow, mul_inv]; ring]
    field_simp
  rw [struveKTerm, div_eq_mul_inv _ (Gamma (ν + 1 / 2 - k)), ← hb, hG', hp, ← hππ]
  simp only [div_eq_mul_inv, mul_inv]
  field_simp

theorem half_mul_cpow_split (z s : ℂ) : (1 / 2 * z) ^ s = (1 / 2) ^ s * z ^ s := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ofReal_pos_mul_cpow (by norm_num)]

/-! ### Watson's lemma -/

/-- `(1 + t²)^{ν−½}`. -/
noncomputable def struveQ (ν t : ℂ) : ℂ := (1 + t ^ 2) ^ (ν - 1 / 2)

theorem watson_exp_half (s : ℕ) : ((s : ℂ) + 1 / 2 - ((1 / 2 : ℝ) : ℂ)) / ((1 / 2 : ℝ) : ℂ) = ((2 * s : ℕ) : ℂ) := by
  push_cast; field_simp; ring

theorem watsonExpC_half (s : ℕ) : watsonExpC (1 / 2) (1 / 2) s = ((2 * s + 1 : ℕ) : ℂ) := by
  rw [watsonExpC]; push_cast; field_simp

theorem one_add_sq_mem_slitPlane_sector {t : ℂ} (ht : t ∈ openSectorC (-(π / 2)) (π / 2)) : 1 + t ^ 2 ∈ slitPlane := by
  have hre : 0 < t.re := by
    have h := abs_arg_lt_pi_div_two_iff.1 (abs_lt.2 ⟨ht.2.1, ht.2.2⟩)
    exact h.resolve_right ht.1
  rw [mem_slitPlane_iff]
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  simp only [add_re, one_re, add_im, one_im, sq, mul_re, mul_im] at h1 h2
  have h3 : t.im = 0 := by
    have : t.re * t.im = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hre.ne'
  rw [h3] at h1; nlinarith

theorem struveWatson (ν : ℂ) :
    WatsonSector (struveQ ν) (fun s => Ring.choose (ν - 1 / 2) s) (1 / 2) (1 / 2) (2 * |(ν - 1 / 2).re|) (-(π / 2)) (π / 2) where
  lam_re := by norm_num
  μ_pos := by norm_num
  α₁_gt := by linarith [Real.pi_pos]
  α₁_neg := by linarith [Real.pi_pos]
  α₂_pos := by positivity
  α₂_le := by linarith [Real.pi_pos]
  differentiableOn := fun t ht => ((by fun_prop : DifferentiableAt ℂ (fun t : ℂ => 1 + t ^ 2) t).cpow_const
    (one_add_sq_mem_slitPlane_sector ht)).differentiableWithinAt
  expansion := fun β₁ β₂ _ _ => by
    set l := 𝓝[closedSectorC β₁ β₂] (0 : ℂ)
    have hne : ∀ᶠ t in l, t ≠ 0 := eventually_nhdsWithin_of_forall fun t ht => ht.1
    have h0 : Tendsto (fun t : ℂ => t ^ 2) (𝓝 0) (𝓝 0) := by
      have : Continuous fun t : ℂ => t ^ 2 := by fun_prop
      simpa using this.tendsto 0
    refine ⟨fun s => ?_, fun n => ?_⟩
    · unfold IsLittleODLMF
      refine (h0.mono_left nhdsWithin_le_nhds).congr' (hne.mono fun t ht => ?_)
      simp only [watson_exp_half, cpow_natCast]
      rw [show 2 * (s + 1) = 2 * s + 2 by ring, pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ ht)]
    · simp only [watson_exp_half, cpow_natCast]
      obtain ⟨C, -, hCw⟩ := (one_add_cpow_sub_sum_isBigO (ν - 1 / 2) n).exists_pos
      have hC' := (h0.eventually hCw.bound).filter_mono (nhdsWithin_le_nhds (s := closedSectorC β₁ β₂))
      refine isBigODLMF_of_bound (K := C) ?_ (hne.mono fun t ht => pow_ne_zero _ ht)
      filter_upwards [hC'] with t ht
      have e : ∑ s ∈ Finset.range n, Ring.choose (ν - 1 / 2) s * t ^ (2 * s) = ∑ s ∈ Finset.range n, Ring.choose (ν - 1 / 2) s * (t ^ 2) ^ s :=
        Finset.sum_congr rfl fun s _ => by rw [pow_mul]
      rw [struveQ, e]
      refine ht.trans (le_of_eq ?_)
      rw [norm_pow, norm_norm, norm_pow t (2 * n), norm_pow, pow_mul]
  growth := fun β₁ β₂ _ _ => by
    set a := ν - 1 / 2
    have hev : ∀ᶠ t in Bornology.cobounded ℂ ⊓ 𝓟 (closedSectorC β₁ β₂), 2 ≤ ‖t‖ :=
      (tendsto_norm_cobounded_atTop.eventually_ge_atTop 2).filter_mono inf_le_left
    refine isBigODLMF_of_bound (K := Real.exp (π * |a.im|)) ?_ (Eventually.of_forall fun t => by simp)
    filter_upwards [hev] with t ht
    have hw1 : 1 ≤ ‖(1 + t ^ 2 : ℂ)‖ := by
      have := norm_sub_norm_le (t ^ 2 : ℂ) (-1)
      rw [sub_neg_eq_add, add_comm, norm_pow, norm_neg, norm_one] at this; nlinarith
    have hw2 : ‖(1 + t ^ 2 : ℂ)‖ ≤ (1 + ‖t‖) ^ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_pow]; nlinarith [norm_nonneg t]
    have hb2 : ‖(1 + t ^ 2 : ℂ) ^ a‖ ≤ ((1 + ‖t‖) ^ 2) ^ |a.re| * Real.exp (π * |a.im|) :=
      (norm_cpow_le_exp _ a).trans (by gcongr; exact rpow_le_of_one_le hw1 hw2)
    have hexp : ((1 + ‖t‖) ^ 2) ^ |a.re| ≤ Real.exp (2 * |a.re| * ‖t‖) := by
      rw [show 2 * |a.re| * ‖t‖ = (2 * ‖t‖) * |a.re| by ring, Real.exp_mul]
      refine Real.rpow_le_rpow (by positivity) ?_ (abs_nonneg _)
      rw [two_mul, Real.exp_add, sq]
      have h1 : 1 + ‖t‖ ≤ Real.exp ‖t‖ := by linarith [Real.add_one_le_exp ‖t‖]
      exact mul_le_mul h1 h1 (by positivity) (Real.exp_pos _).le
    rw [struveQ, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact hb2.trans (by gcongr)

theorem differentiableOn_struveK (ν : ℂ) : DifferentiableOn ℂ (struveK ν) slitPlane := fun z hz => by
  have hY : DifferentiableAt ℂ (besselY ν) z := by
    have h : DifferentiableAt ℂ (fun z => besselYL ν (log z)) z := ((differentiable_besselYL ν) _).comp z (Complex.differentiableAt_log hz)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds (slitPlane_ne_zero hz)] with w hw
    exact (besselYL_log ν hw).symm
  exact ((hasDerivAt_struveH_sub ν hz).differentiableAt.sub hY).differentiableWithinAt

theorem exists_large {P : ℂ → Prop} {T : Set ℂ} (h : ∀ᶠ z in Bornology.cobounded ℂ ⊓ 𝓟 T, P z) : ∃ R : ℝ, 1 ≤ R ∧ ∀ z ∈ T, R ≤ ‖z‖ → P z := by
  rw [eventually_inf_principal] at h
  obtain ⟨R, -, hR⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.1 h
  exact ⟨max R 1, le_max_right _ _, fun z hz h1 => hR ((le_max_left _ _).trans h1) hz⟩

/-- **DLMF 11.6.1**: `𝐊_ν(z) ∼ π⁻¹∑_k Γ(k+½)(½z)^{ν−2k−1}/Γ(ν+½−k)`, `|ph z| ≤ π − δ`; the remainder after `m ≥ 0` terms is
`O(z^{ν−2m−1})`. -/
theorem dlmf_11_6_1 (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) : ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ z : ℂ, |arg z| ≤ π - δ → R ≤ ‖z‖ →
    ‖struveK ν z - ∑ k ∈ Finset.range m, struveKTerm ν k z‖ ≤ C * ‖z ^ (ν - 2 * m - 1)‖ := by
  have hπ := Real.pi_pos
  -- `δ ≤ ½π`
  wlog hδ' : δ ≤ π / 2 generalizing δ
  · obtain ⟨C, R, hC, hR, h⟩ := this (δ := π / 2) (by positivity) le_rfl
    push Not at hδ'
    exact ⟨C, R, hC, hR, fun z hz => h z (by linarith)⟩
  have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hπ)
  have hterm : ∀ (k : ℕ) {z : ℂ}, z ≠ 0 → struveKTerm ν k z =
      2 * (1 / 2 * z) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) * (((2 * k)! : ℂ) * Ring.choose (ν - 1 / 2) k / z ^ (2 * k + 1)) := fun k z hz =>
    struveKTerm_eq (by
      have h := factorial_mul_choose_mul_inv_Gamma (ν - 1 / 2) k
      rwa [show ν - 1 / 2 + 1 = ν + 1 / 2 by ring] at h) hz
  by_cases hG : Gamma (ν + 1 / 2) = 0
  · refine ⟨0, 1, le_rfl, le_rfl, fun z _ h1 => ?_⟩
    have hz : z ≠ 0 := norm_pos_iff.1 (by linarith)
    have hK : struveK ν z = 0 := by
      obtain ⟨n, hn⟩ := (Complex.Gamma_eq_zero_iff _).1 hG
      rw [show ν = -(n : ℂ) - 1 / 2 by linear_combination hn]
      exact struveK_neg_half_odd n hz
    rw [hK, Finset.sum_eq_zero fun k _ => by rw [hterm k hz, hG]; simp]
    simp
  set c : ℂ → ℂ := fun z => 2 * (1 / 2 * z) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) with hc
  have hc0 : ∀ z : ℂ, z ≠ 0 → c z ≠ 0 := fun z hz => div_ne_zero (mul_ne_zero two_ne_zero (cpow_ne_zero_of_ne_zero (half_mul_ne_zero hz) _))
    (mul_ne_zero hsπ hG)
  have hcd : DifferentiableOn ℂ c slitPlane := fun z hz => by
    have h1 : DifferentiableAt ℂ (fun z : ℂ => (1 / 2 : ℂ) ^ ν * z ^ ν) z := (differentiableAt_id.cpow_const hz).const_mul _
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (1 / 2 * z) ^ ν) z := h1.congr_of_eventuallyEq (Eventually.of_forall fun w => half_mul_cpow_split w ν)
    exact ((h2.const_mul 2).div_const _).differentiableWithinAt
  have hW := expansion_of_eq_laplace (struveWatson ν) hδ hδ' (by linarith) (by linarith) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (Φ := fun z => struveK ν z / c z) ((differentiableOn_struveK ν).div hcd fun z hz => hc0 z (slitPlane_ne_zero hz)) (fun z hz => by
      have hz' : 0 < z.re := lt_of_le_of_lt (by positivity) hz
      have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz'; exact lt_irrefl _ hz'
      rw [div_eq_iff (hc0 z hz0), dlmf_11_5_2 ν hz', mul_comm]
      congr 1
      rw [hankRayInt]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [WatsonSector.rayFun_of_pos _ _ ht]
      simp only [ofReal_zero, zero_mul, Complex.exp_zero, mul_one, one_mul, struveQ]
      push_cast; rw [neg_mul])
  obtain ⟨K, hK⟩ := hW.2 m
  obtain ⟨R, hR1, hR⟩ := exists_large (eventually_map.1 hK)
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  refine ⟨‖(1 / 2 : ℂ) ^ ν‖ * (2 / ‖((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)‖) * max K 0, R, by positivity, hR1, fun z hz h1 => ?_⟩
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have h2 := hR z (by rw [abs_le] at hz; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩) h1
  simp only [watsonExpC_half, cpow_neg, cpow_natCast] at h2
  have hzm : 0 < ‖(z ^ (2 * m + 1))⁻¹‖ := norm_pos_iff.2 (inv_ne_zero (pow_ne_zero _ hz0))
  rw [norm_div, div_le_iff₀ hzm] at h2
  have e : struveK ν z - ∑ k ∈ Finset.range m, struveKTerm ν k z = c z * (struveK ν z / c z -
      ∑ s ∈ Finset.range m, Gamma ((2 * s + 1 : ℕ) : ℂ) * Ring.choose (ν - 1 / 2) s * (z ^ (2 * s + 1))⁻¹) := by
    rw [mul_sub, mul_div_cancel₀ _ (hc0 z hz0), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hterm k hz0, show ((2 * k + 1 : ℕ) : ℂ) = ((2 * k : ℕ) : ℂ) + 1 by push_cast; ring, Complex.Gamma_nat_eq_factorial]
    simp only [hc]; ring
  rw [e, norm_mul]
  refine (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right (le_max_left K 0) hzm.le)) (norm_nonneg _)).trans (le_of_eq ?_)
  have e2 : z ^ (ν - 2 * m - 1) = z ^ ν * (z ^ (2 * m + 1))⁻¹ := by
    rw [show ν - 2 * m - 1 = ν - ((2 * m + 1 : ℕ) : ℂ) by push_cast; ring, cpow_sub _ _ hz0, cpow_natCast, div_eq_mul_inv]
  simp only [hc]
  rw [half_mul_cpow_split, e2, norm_div, norm_mul, norm_mul, norm_mul (z ^ ν), Complex.norm_ofNat]
  ring

/-! ### The remainder for real variables -/

/-- `\binom{a}{k}`. -/
noncomputable def binomR : ℝ → ℕ → ℝ
  | _, 0 => 1
  | a, k + 1 => a * binomR (a - 1) k / (k + 1)

/-- `(1 + s)^a − ∑_{k<m} \binom{a}{k}s^k = \binom{a}{m}ρ_m(s)`. -/
noncomputable def binRho : ℕ → ℝ → ℝ → ℝ
  | 0, a, s => (1 + s) ^ a
  | m + 1, a, s => (m + 1) * ∫ u in (0 : ℝ)..s, binRho m (a - 1) u

theorem binomR_mul_inv_Gamma (k : ℕ) : ∀ a : ℝ, (k ! : ℂ) * (binomR a k : ℂ) * (Gamma ((a : ℂ) + 1))⁻¹ = (Gamma ((a : ℂ) + 1 - k))⁻¹ := by
  induction k with
  | zero => intro a; simp [binomR]
  | succ k ih =>
    intro a
    have h := inv_Gamma_eq_mul_inv_Gamma_add_one (a : ℂ)
    have h1 := ih (a - 1)
    push_cast at h1
    rw [sub_add_cancel, h] at h1
    have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
    rw [show (a : ℂ) + 1 - ((k + 1 : ℕ) : ℂ) = a - k by push_cast; ring, ← h1, binomR, Nat.factorial_succ]
    push_cast; field_simp

theorem binRho_props (m : ℕ) : ∀ a : ℝ, ContinuousOn (binRho m a) (Ici 0) ∧
    (∀ s, 0 ≤ s → (1 + s) ^ a = ∑ k ∈ Finset.range m, binomR a k * s ^ k + binomR a m * binRho m a s) ∧ (∀ s, 0 < s → 0 < binRho m a s) ∧
    (a ≤ m → ∀ s, 0 ≤ s → binRho m a s ≤ s ^ m) ∧ (a < m → ∀ s, 0 < s → binRho m a s < s ^ m) := by
  induction m with
  | zero =>
    intro a
    refine ⟨?_, fun s _ => by simp [binomR, binRho], fun s hs => by simp only [binRho]; positivity, fun ha s hs => ?_, fun ha s hs => ?_⟩
    · exact (by fun_prop : ContinuousOn (fun s : ℝ => 1 + s) (Ici 0)).rpow_const fun s hs => Or.inl (by have : 0 ≤ s := hs; positivity)
    · simp only [binRho, pow_zero]; exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by exact_mod_cast ha)
    · simp only [binRho, pow_zero]; exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by exact_mod_cast ha)
  | succ m ih =>
    intro a
    obtain ⟨c1, c2, c3, c4, c5⟩ := ih (a - 1)
    have hm1 : (0 : ℝ) < m + 1 := by positivity
    have hint : ∀ s, 0 ≤ s → IntervalIntegrable (binRho m (a - 1)) volume 0 s := fun s hs =>
      (c1.mono (by rw [uIcc_of_le hs]; exact Icc_subset_Ici_self)).intervalIntegrable
    have hpow : ∀ s : ℝ, (m + 1) * ∫ u in (0 : ℝ)..s, u ^ m = s ^ (m + 1) := fun s => by
      rw [integral_pow]; field_simp; simp
    refine ⟨?_, fun s hs => ?_, fun s hs => ?_, fun ha s hs => ?_, fun ha s hs => ?_⟩
    · have hd : ∀ s ∈ Ici (0 : ℝ), ContinuousWithinAt (fun s => ∫ u in (0 : ℝ)..s, binRho m (a - 1) u) (Ici 0) s := fun s hs => by
        have hs' : (0 : ℝ) ≤ s := hs
        have h := intervalIntegral.continuousWithinAt_primitive (a := 0) (b₀ := s) (b₁ := 0) (b₂ := s + 1) (f := binRho m (a - 1)) (μ := volume)
          (by simp) (by rw [min_self, max_eq_right (by linarith)]; exact hint _ (by linarith))
        refine h.mono_of_mem_nhdsWithin ?_
        rw [← Ici_inter_Iic]
        exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith)))
      exact continuousOn_const.mul hd
    · have h1 : ∫ u in (0 : ℝ)..s, a * (1 + u) ^ (a - 1) = (1 + s) ^ a - 1 := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s) (f := fun u : ℝ => (1 + u) ^ a) (f' := fun u => a * (1 + u) ^ (a - 1))
          (fun u hu => by
            rw [uIcc_of_le hs] at hu
            have hu1 : (1 : ℝ) + u ≠ 0 := by linarith [hu.1]
            simpa using ((hasDerivAt_id u).const_add 1).rpow_const (p := a) (Or.inl hu1)) (ContinuousOn.intervalIntegrable (by
            rw [uIcc_of_le hs]
            exact continuousOn_const.mul ((by fun_prop : ContinuousOn (fun s : ℝ => 1 + s) _).rpow_const fun u hu => Or.inl (by linarith [hu.1]))))
        rw [h]; simp
      have h2 : ∫ u in (0 : ℝ)..s, a * (1 + u) ^ (a - 1) =
          ∑ k ∈ Finset.range m, a * binomR (a - 1) k * (s ^ (k + 1) / (k + 1)) + a * binomR (a - 1) m * ∫ u in (0 : ℝ)..s, binRho m (a - 1) u := by
        rw [intervalIntegral.integral_congr (g := fun u => ∑ k ∈ Finset.range m, a * binomR (a - 1) k * u ^ k + a * binomR (a - 1) m * binRho m (a - 1) u)
          (fun u hu => by
            rw [uIcc_of_le hs] at hu
            simp only
            rw [c2 u hu.1, mul_add, Finset.mul_sum]
            congr 1
            · exact Finset.sum_congr rfl fun k _ => by ring
            · ring),
          intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) ((hint s hs).const_mul _),
          intervalIntegral.integral_finsetSum fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _, intervalIntegral.integral_const_mul]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [intervalIntegral.integral_const_mul, integral_pow]; simp
      have h3 : (1 + s) ^ a = 1 + ∫ u in (0 : ℝ)..s, a * (1 + u) ^ (a - 1) := by rw [h1]; ring
      rw [h3, h2, Finset.sum_range_succ']
      have e : ∀ k ∈ Finset.range m, binomR a (k + 1) * s ^ (k + 1) = a * binomR (a - 1) k * (s ^ (k + 1) / (k + 1)) := fun k _ => by rw [binomR]; ring
      rw [Finset.sum_congr rfl e, show binomR a 0 = 1 from by simp [binomR], binomR, binRho]
      field_simp; ring
    · refine mul_pos hm1 (intervalIntegral.intervalIntegral_pos_of_pos_on (hint s hs.le) (fun u hu => c3 u hu.1) hs)
    · rw [binRho, ← hpow]
      refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hs (hint s hs) (Continuous.intervalIntegrable (by fun_prop) _ _)
        fun u hu => c4 (by push_cast at ha; linarith) u hu.1) hm1.le
    · rw [binRho, ← hpow]
      refine mul_lt_mul_of_pos_left ?_ hm1
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hs (c1.mono Icc_subset_Ici_self) (by fun_prop)
        (fun u hu => c4 (by push_cast at ha; linarith) u hu.1.le) ⟨s, ⟨hs.le, le_rfl⟩, c5 (by push_cast at ha; linarith) s hs⟩

theorem integral_exp_mul_pow {x : ℝ} (hx : 0 < x) (k : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-(x * t)) * t ^ k) (Ioi 0) ∧ ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * t ^ k = k ! / x ^ (k + 1) := by
  have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (r := x) (by positivity) hx
  have h2 : IntegrableOn (fun t : ℝ => t ^ (k : ℝ) * Real.exp (-x * t)) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ)) (b := x) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) one_pos hx |>.congr_fun
      (fun t _ => by simp) measurableSet_Ioi
  constructor
  · refine h2.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_natCast, neg_mul]; ring
  · rw [Real.Gamma_nat_eq_factorial, add_sub_cancel_right] at h1
    rw [show (k ! : ℝ) / x ^ (k + 1) = (1 / x) ^ ((k : ℝ) + 1) * (k ! : ℝ) by
      rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, div_pow, one_pow]; ring, ← h1]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [Real.rpow_natCast]; ring

/-- **DLMF 11.6.1, the remainder**: `ν` real, `x > 0`, `m + ½ − ν ≥ 0`: `R_m(x) = θT_m(x)`, `T_m` the first neglected term, with `0 < θ ≤ 1`, and
`θ < 1` when `m + ½ − ν > 0`. -/
theorem dlmf_11_6_1_remainder {ν x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 0 ≤ m + 1 / 2 - ν) : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ (0 < m + 1 / 2 - ν → θ < 1) ∧
    struveK ν x - ∑ k ∈ Finset.range m, struveKTerm ν k x = θ * struveKTerm ν m x := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  set a := ν - 1 / 2 with ha
  obtain ⟨c1, c2, c3, c4, c5⟩ := binRho_props m a
  have ham : a ≤ m := by linarith
  have hcs : ContinuousOn (fun t : ℝ => binRho m a (t ^ 2)) (Ici 0) := c1.comp (by fun_prop) fun t _ => sq_nonneg t
  have hE : ContinuousOn (fun t : ℝ => Real.exp (-(x * t)) * binRho m a (t ^ 2)) (Ici 0) := (by fun_prop : ContinuousOn (fun t : ℝ => Real.exp (-(x * t))) _).mul hcs
  have hpowint := integral_exp_mul_pow hx (2 * m)
  have hle : ∀ t : ℝ, 0 < t → 0 < Real.exp (-(x * t)) * binRho m a (t ^ 2) ∧
      Real.exp (-(x * t)) * binRho m a (t ^ 2) ≤ Real.exp (-(x * t)) * t ^ (2 * m) := fun t ht => by
    refine ⟨mul_pos (Real.exp_pos _) (c3 _ (by positivity)), mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le⟩
    rw [pow_mul]; exact c4 ham _ (sq_nonneg t)
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-(x * t)) * binRho m a (t ^ 2)) (Ioi 0) :=
    hpowint.1.mono' ((hE.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun t ht => by rw [Real.norm_of_nonneg (hle t ht).1.le]; exact (hle t ht).2))
  set J := ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * binRho m a (t ^ 2) with hJ
  set P := ((2 * m)! : ℝ) / x ^ (2 * m + 1) with hP
  have hP0 : 0 < P := by positivity
  have hJ0 : 0 < J := by
    rw [hJ, setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => (hle t ht).1.le)) hint]
    refine lt_of_lt_of_le (by simp : (0 : ENNReal) < volume (Ioi (0 : ℝ))) (measure_mono fun t ht => ⟨(hle t ht).1.ne', ht⟩)
  have hJP : J ≤ P := by
    rw [← hpowint.2]
    exact setIntegral_mono_on hint hpowint.1 measurableSet_Ioi fun t ht => (hle t ht).2
  refine ⟨J / P, by positivity, (div_le_one hP0).2 hJP, fun hm' => (div_lt_one hP0).2 ?_, ?_⟩
  · rw [← hpowint.2]
    have hlt : ∀ t : ℝ, 0 < t → Real.exp (-(x * t)) * binRho m a (t ^ 2) < Real.exp (-(x * t)) * t ^ (2 * m) := fun t ht =>
      mul_lt_mul_of_pos_left (by rw [pow_mul]; exact c5 (by linarith) _ (by positivity)) (Real.exp_pos _)
    exact setIntegral_lt_of_lt measurableSet_Ioi (by simp) hint hpowint.1 fun t ht => hlt t ht
  -- the identity
  have hterm : ∀ k : ℕ, struveKTerm ν k x =
      2 * (1 / 2 * (x : ℂ)) ^ (ν : ℂ) / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) * ((((2 * k)! : ℝ) * binomR a k / x ^ (2 * k + 1) : ℝ) : ℂ) := fun k => by
    rw [struveKTerm_eq (b := (binomR a k : ℂ)) (by
      have h := binomR_mul_inv_Gamma k a
      rwa [show (a : ℂ) + 1 = (ν : ℂ) + 1 / 2 by rw [ha]; push_cast; ring] at h) hx0]
    push_cast; rfl
  have hKint : ∫ t in Ioi (0 : ℝ), cexp (-((x : ℂ) * t)) * ((1 + t ^ 2 : ℝ) : ℂ) ^ ((ν : ℂ) - 1 / 2) =
      ((∑ k ∈ Finset.range m, ((2 * k)! : ℝ) * binomR a k / x ^ (2 * k + 1) + binomR a m * J : ℝ) : ℂ) := by
    have h1 : ∀ t ∈ Ioi (0 : ℝ), cexp (-((x : ℂ) * t)) * ((1 + t ^ 2 : ℝ) : ℂ) ^ ((ν : ℂ) - 1 / 2) =
        ((∑ k ∈ Finset.range m, binomR a k * (Real.exp (-(x * t)) * t ^ (2 * k)) + binomR a m * (Real.exp (-(x * t)) * binRho m a (t ^ 2)) : ℝ) : ℂ) := by
      intro t _
      rw [show (ν : ℂ) - 1 / 2 = ((a : ℝ) : ℂ) by rw [ha]; push_cast; ring, ← ofReal_cpow (by positivity), c2 _ (sq_nonneg t),
        show -((x : ℂ) * t) = ((-(x * t) : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp, ← ofReal_mul]
      congr 1
      rw [mul_add, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun k _ => by rw [← pow_mul]; ring
      · ring
    rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_complex_ofReal, integral_add
      (integrable_finsetSum _ fun k _ => (integral_exp_mul_pow hx (2 * k)).1.const_mul _) (hint.const_mul _),
      integral_finsetSum _ fun k _ => (integral_exp_mul_pow hx (2 * k)).1.const_mul _, integral_const_mul]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, (integral_exp_mul_pow hx (2 * k)).2]; ring
  rw [dlmf_11_5_2 _ (by simpa using hx), hKint, Finset.sum_congr rfl fun k _ => hterm k, ← Finset.mul_sum, hterm m, ← mul_sub, ← ofReal_sum,
    ← ofReal_sub, add_sub_cancel_left, mul_left_comm, ← ofReal_mul]
  congr 2
  rw [hP]; field_simp

/-! ### 11.6.2 -/

/-- `𝐌_ν(z) = (2/π)sin(νπ)K_ν(z) − (e^{iπν/2}𝐊_ν(−iz) − e^{−iπν/2}𝐊_ν(iz))/(2i)`, `|ph z| < ½π`. -/
theorem struveM_eq_struveK (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (h : |arg z| < π / 2) : struveM ν z = 2 / π * sin (ν * π) * besselK ν z -
    (2 * I)⁻¹ * (cexp (ν * π * I / 2) * struveK ν (-I * z) - cexp (-(ν * π * I / 2)) * struveK ν (I * z)) := by
  rw [abs_lt] at h
  have h1 := besselI_neg_sub_struveL_surface ν (log z)
  rw [besselIL_log _ hz, (struveL_log ν hz).2.1, ← log_neg_I_mul_of_arg hz h.1, ← log_I_mul_of_arg hz h.2.le,
    (struveL_log ν (neg_I_mul_ne hz)).2.2.1, (struveL_log ν (mul_ne_zero I_ne_zero hz)).2.2.1, dlmf_10_27_2 ν hz] at h1
  have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  rw [struveM, ← h1, inv_mul_cancel_left₀ h2I]; ring

theorem half_I_cpow {z : ℂ} (hz : z ≠ 0) (h : |arg z| < π / 2) (s : ℂ) :
    (1 / 2 * (I * z)) ^ s = cexp (s * π * I / 2) * (1 / 2 * z) ^ s ∧ (1 / 2 * (-I * z)) ^ s = cexp (-(s * π * I / 2)) * (1 / 2 * z) ^ s := by
  rw [abs_lt] at h
  constructor
  · rw [half_cpow_eq_exp s (mul_ne_zero I_ne_zero hz), half_cpow_eq_exp s hz, log_I_mul_of_arg hz h.2.le, ← Complex.exp_add]
    congr 1; ring
  · rw [half_cpow_eq_exp s (neg_I_mul_ne hz), half_cpow_eq_exp s hz, log_neg_I_mul_of_arg hz h.1, ← Complex.exp_add]
    congr 1; ring

/-- The terms of 11.6.2 from those of 11.6.1 at `∓iz`. -/
theorem struveKTerm_rot (ν : ℂ) (k : ℕ) {z : ℂ} (hz : z ≠ 0) (h : |arg z| < π / 2) :
    -((2 * I)⁻¹ * (cexp (ν * π * I / 2) * struveKTerm ν k (-I * z) - cexp (-(ν * π * I / 2)) * struveKTerm ν k (I * z))) =
      (-1) ^ (k + 1) * struveKTerm ν k z := by
  have e1 : cexp (ν * π * I / 2) * cexp (-((ν - 2 * k - 1) * π * I / 2)) = (-1) ^ k * I := by
    rw [← Complex.exp_add, show ν * π * I / 2 + -((ν - 2 * k - 1) * π * I / 2) = k * (π * I) + π / 2 * I by ring, Complex.exp_add,
      Complex.exp_natCast_mul, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
  have e2 : cexp (-(ν * π * I / 2)) * cexp ((ν - 2 * k - 1) * π * I / 2) = -((-1) ^ k * I) := by
    have h1 : cexp (-(k * (π * I))) = (-1) ^ k := by
      rw [show -((k : ℂ) * (π * I)) = k * (-(π * I)) by ring, Complex.exp_natCast_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    rw [← Complex.exp_add, show -(ν * π * I / 2) + (ν - 2 * k - 1) * π * I / 2 = -(k * (π * I)) + -(π / 2 * I) by ring, Complex.exp_add, h1,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    ring
  obtain ⟨p1, p2⟩ := half_I_cpow hz h (ν - 2 * k - 1)
  simp only [struveKTerm]
  rw [p1, p2, pow_succ, mul_inv, Complex.inv_I]
  generalize cexp (ν * π * I / 2) = a1 at *
  generalize cexp (-(ν * π * I / 2)) = a2 at *
  generalize cexp ((ν - 2 * k - 1) * π * I / 2) = b1 at *
  generalize cexp (-((ν - 2 * k - 1) * π * I / 2)) = b2 at *
  generalize (1 / 2 * z) ^ (ν - 2 * k - 1) = p
  generalize Gamma (ν + 1 / 2 - k) = G
  generalize Gamma ((k : ℂ) + 1 / 2) = G'
  generalize (-1 : ℂ) ^ k = e at *
  simp only [div_eq_mul_inv]
  linear_combination (2⁻¹ * I * (1 * (π : ℂ)⁻¹) * G' * p * G⁻¹) * (e1 - e2) + (1 * (π : ℂ)⁻¹ * G' * p * G⁻¹ * e) * I_sq

/-- `e^{−cr} = O(r^p)`. -/
theorem exists_exp_neg_le_rpow {c : ℝ} (hc : 0 < c) (p : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → Real.exp (-(c * r)) ≤ C * r ^ p := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-p) c hc).eventually_le_const zero_lt_one)
  set T' := max T 1
  have hcont : ContinuousOn (fun r : ℝ => r ^ (-p) * Real.exp (-c * r)) (Icc 1 T') :=
    ContinuousOn.mul (continuousOn_id.rpow_const fun r hr => Or.inl (by have := hr.1; simp only [id]; linarith)) (by fun_prop)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max B 1, by positivity, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have h1 : r ^ (-p) * Real.exp (-c * r) ≤ max B 1 := by
    rcases le_total T' r with h | h
    · exact (hT r ((le_max_left _ _).trans h)).trans (le_max_right _ _)
    · exact ((le_abs_self _).trans (hB r ⟨hr, h⟩)).trans (le_max_left _ _)
  have h2 : r ^ (-p) * r ^ p = 1 := by rw [← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero]
  calc Real.exp (-(c * r)) = r ^ (-p) * Real.exp (-c * r) * r ^ p := by rw [neg_mul]; linear_combination (-Real.exp (-(c * r))) * h2
    _ ≤ max B 1 * r ^ p := by gcongr

/-- `K_ν(z)` is smaller than every power in `|ph z| ≤ ½π − δ`. -/
theorem exists_besselK_le_cpow (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (s : ℂ) : ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ z : ℂ, |arg z| ≤ π / 2 - δ → R ≤ ‖z‖ →
    ‖besselK ν z‖ ≤ C * ‖z ^ s‖ := by
  have hπ := Real.pi_pos
  by_cases hδ2 : π / 2 < δ
  · exact ⟨0, 1, le_rfl, le_rfl, fun z hz => absurd ((abs_nonneg _).trans hz) (by linarith)⟩
  push Not at hδ2
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith)
  obtain ⟨C, R, h⟩ := dlmf_10_40_2_principal ν 0
  obtain ⟨C', hC', h'⟩ := exists_exp_neg_le_rpow hsin s.re
  refine ⟨max C 0 * C' * Real.exp (π * |s.im|), max R 2, by positivity, le_trans (by norm_num) (le_max_right _ _), fun z hz h1 => ?_⟩
  have hz2 : 2 ≤ ‖z‖ := (le_max_right _ _).trans h1
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  obtain ⟨ρ, hρ, e⟩ := h z (fun h2 => by rw [h2, abs_of_pos hπ] at hz; linarith) ((le_max_left _ _).trans h1)
  rw [Finset.range_zero, Finset.sum_empty, zero_add] at e
  rw [pow_zero, div_one] at hρ
  have hre := re_ge_of_mem_watsonSector hδ.le (show z ∈ watsonSector δ from hz)
  have hp : ‖((π : ℂ) / (2 * z)) ^ (1 / 2 : ℂ)‖ ≤ 1 := by
    have hn : (π : ℂ) / (2 * z) ≠ 0 := div_ne_zero (ofReal_ne_zero.2 hπ.ne') (mul_ne_zero two_ne_zero hz0)
    rw [norm_cpow_of_ne_zero hn]
    have h3 : ‖(π : ℂ) / (2 * z)‖ ≤ 1 := by
      rw [norm_div, norm_mul, norm_real, Real.norm_of_nonneg hπ.le, Complex.norm_ofNat, div_le_one (by positivity)]
      linarith [Real.pi_lt_four]
    have e1 : (1 / 2 : ℂ).re = 1 / 2 ∧ (1 / 2 : ℂ).im = 0 := by norm_num
    rw [e1.1, e1.2, mul_zero, Real.exp_zero, div_one]
    exact Real.rpow_le_one (norm_nonneg _) h3 (by norm_num)
  have hlow : ‖z‖ ^ s.re ≤ Real.exp (π * |s.im|) * ‖z ^ s‖ := by
    rw [norm_cpow_of_ne_zero hz0, mul_div_assoc', le_div_iff₀ (Real.exp_pos _), mul_comm (Real.exp _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_arg_le_pi z) (abs_nonneg _)
  rw [e, norm_mul, norm_mul, Complex.norm_exp, neg_re]
  calc ‖((π : ℂ) / (2 * z)) ^ (1 / 2 : ℂ)‖ * Real.exp (-z.re) * ‖ρ‖ ≤ 1 * (C' * ‖z‖ ^ s.re) * max C 0 := by
        gcongr
        · exact (Real.exp_le_exp.2 (by linarith)).trans (h' ‖z‖ (by linarith))
        · exact hρ.trans (le_max_left _ _)
    _ ≤ 1 * (C' * (Real.exp (π * |s.im|) * ‖z ^ s‖)) * max C 0 := by gcongr
    _ = _ := by ring

theorem norm_rot_cpow_le {z : ℂ} (hz : z ≠ 0) (h : |arg z| < π / 2) (s : ℂ) :
    ‖(I * z) ^ s‖ ≤ Real.exp (π * |s.im|) * ‖z ^ s‖ ∧ ‖(-I * z) ^ s‖ ≤ Real.exp (π * |s.im|) * ‖z ^ s‖ := by
  have h2 : (1 / 2 : ℂ) ^ s ≠ 0 := cpow_ne_zero_of_ne_zero (by norm_num) _
  obtain ⟨p1, p2⟩ := half_I_cpow hz h s
  rw [half_mul_cpow_split, half_mul_cpow_split, mul_left_comm] at p1 p2
  have hb : |s.im * π / 2| ≤ π * |s.im| := by
    rw [show s.im * π / 2 = π / 2 * s.im by ring, abs_mul, abs_of_pos (by positivity)]
    nlinarith [Real.pi_pos, abs_nonneg s.im]
  have r1 : (s * π * I / 2).re = -(s.im * π / 2) := by
    rw [show s * π * I / 2 = ((π / 2 : ℝ) : ℂ) * (s * I) by push_cast; ring, re_ofReal_mul, mul_I_re]; ring
  constructor
  · rw [mul_left_cancel₀ h2 p1, norm_mul, Complex.norm_exp, r1]
    gcongr; exact (neg_le_abs _).trans hb
  · rw [mul_left_cancel₀ h2 p2, norm_mul, Complex.norm_exp, neg_re, r1, neg_neg]
    gcongr; exact (le_abs_self _).trans hb

theorem arg_rot_I {z : ℂ} (hz : z ≠ 0) (h : |arg z| < π / 2) : arg (I * z) = arg z + π / 2 ∧ arg (-I * z) = arg z - π / 2 := by
  rw [abs_lt] at h
  have h1 := congrArg im (log_I_mul_of_arg hz h.2.le)
  have h2 := congrArg im (log_neg_I_mul_of_arg hz h.1)
  rw [log_im] at h1 h2
  constructor
  · rw [h1]; simp [log_im]
  · rw [h2]; simp [log_im]

/-- **DLMF 11.6.2**: `𝐌_ν(z) ∼ π⁻¹∑_k (−1)^{k+1}Γ(k+½)(½z)^{ν−2k−1}/Γ(ν+½−k)`, `|ph z| ≤ ½π − δ`. -/
theorem dlmf_11_6_2 (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) : ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ z : ℂ, |arg z| ≤ π / 2 - δ → R ≤ ‖z‖ →
    ‖struveM ν z - ∑ k ∈ Finset.range m, (-1) ^ (k + 1) * struveKTerm ν k z‖ ≤ C * ‖z ^ (ν - 2 * m - 1)‖ := by
  set s := ν - 2 * m - 1
  obtain ⟨C₁, R₁, hC₁, hR₁, h₁⟩ := dlmf_11_6_1 ν hδ m
  obtain ⟨C₂, R₂, hC₂, hR₂, h₂⟩ := exists_besselK_le_cpow ν hδ s
  set E := Real.exp (π * |s.im|)
  set a1 := cexp (ν * π * I / 2)
  set a2 := cexp (-(ν * π * I / 2))
  refine ⟨‖2 / π * sin (ν * π)‖ * C₂ + (‖a1‖ * (C₁ * E) + ‖a2‖ * (C₁ * E)), max R₁ R₂, by positivity, hR₁.trans (le_max_left _ _), fun z hz h => ?_⟩
  have hz1 : 1 ≤ ‖z‖ := hR₁.trans ((le_max_left _ _).trans h)
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have ha : |arg z| < π / 2 := by linarith
  obtain ⟨r1, r2⟩ := arg_rot_I hz0 ha
  have n1 : ‖I * z‖ = ‖z‖ := by simp
  have n2 : ‖-I * z‖ = ‖z‖ := by simp
  have hz' := abs_le.1 hz
  have k1 := h₁ (I * z) (by rw [r1, abs_le]; constructor <;> linarith [hz'.1, hz'.2]) (by rw [n1]; exact (le_max_left _ _).trans h)
  have k2 := h₁ (-I * z) (by rw [r2, abs_le]; constructor <;> linarith [hz'.1, hz'.2]) (by rw [n2]; exact (le_max_left _ _).trans h)
  obtain ⟨q1, q2⟩ := norm_rot_cpow_le hz0 ha s
  have k3 := h₂ z hz ((le_max_right _ _).trans h)
  have e : struveM ν z - ∑ k ∈ Finset.range m, (-1) ^ (k + 1) * struveKTerm ν k z = 2 / π * sin (ν * π) * besselK ν z -
      (2 * I)⁻¹ * (a1 * (struveK ν (-I * z) - ∑ k ∈ Finset.range m, struveKTerm ν k (-I * z)) -
        a2 * (struveK ν (I * z) - ∑ k ∈ Finset.range m, struveKTerm ν k (I * z))) := by
    rw [struveM_eq_struveK ν hz0 ha, ← Finset.sum_congr rfl fun k _ => struveKTerm_rot ν k hz0 ha, Finset.sum_neg_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hI : ‖(2 * I : ℂ)⁻¹‖ ≤ 1 := by rw [norm_inv, norm_mul, norm_I, Complex.norm_ofNat]; norm_num
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul (2 * I)⁻¹]
  calc _ ≤ ‖2 / π * sin (ν * π)‖ * (C₂ * ‖z ^ s‖) + 1 * (‖a1‖ * (C₁ * (E * ‖z ^ s‖)) + ‖a2‖ * (C₁ * (E * ‖z ^ s‖))) := by
        refine add_le_add (by gcongr) (mul_le_mul hI ?_ (norm_nonneg _) zero_le_one)
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        gcongr
        · exact k2.trans (by gcongr)
        · exact k1.trans (by gcongr)
    _ = _ := by ring

end Azurite.DLMF
