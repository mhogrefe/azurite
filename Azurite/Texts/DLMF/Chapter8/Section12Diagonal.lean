/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12SectorBound
public import Azurite.Texts.DLMF.Chapter8.Section12TFinal

@[expose] public section

/-!
# DLMF §8.12: 8.12.15 in the full sector `|ph a| ≤ π − δ`

`Q(a, a) = ½ + (2πa)^{−1/2} (∑_{k<K} c_k(0) a^{−k} + O(a^{−K}))` as `a → ∞` in
`|ph a| ≤ π − δ` (`dlmf_8_12_15_complex`), from the expansion 8.11.12 of `Γ(z, z)` on the sector
(`saddleG_bound_ext`), Stirling's expansion of `Γ*` (5.11.3) and the formal identity
`∑ Γ(j+1) a_{2j+1} x^j = 1 + (∑ g_k x^k)(∑ c_k(0) x^k)` (`oddSer_eq`, proved from the real case):

* `incGammaQ_self_eq_complex`: `Q(a, a) = (a G(ln a) − 1)/((2πa)^{1/2} Γ*(a))` with
  `G(w) = Γ(z + 1, z) z^{−z−1} e^z` at `z = e^w`;
* `hasPowExpansion_saddle_sector`: `a G(ln a) − ½ (2πa)^{1/2} Γ*(a) ∼ ∑ Γ(j+1) a_{2j+1} a^{−j}`;
* `hasPowExpansion_Q_self_sector`: `(2πa)^{1/2} (Q(a, a) − ½) ∼ ∑ c_k(0) a^{−k}`.
-/

open Complex Filter Topology Set MeasureTheory PowerSeries
open scoped Real

namespace Azurite.DLMF

/-! ### Expansions along a sector at infinity -/

theorem mem_closedSectorDLMF_zero {a : ℂ} {ω : ℝ} :
    a ∈ closedSectorDLMF 0 ω ↔ a ≠ 0 ∧ |arg a| ≤ ω := by
  simp [closedSectorDLMF]

theorem hasPowExpansion_atInf_of_bound {X : Set ℂ} {f : ℂ → ℂ} {c : ℕ → ℂ}
    (h : ∀ n : ℕ, ∃ C R : ℝ, ∀ a ∈ X, R ≤ ‖a‖ →
      ‖f a - ∑ j ∈ Finset.range n, c j * a⁻¹ ^ j‖ ≤ C * ‖a‖⁻¹ ^ n) :
    HasPowExpansion (Bornology.cobounded ℂ ⊓ 𝓟 X) (fun x => x⁻¹) f (PowerSeries.mk c) := fun n => by
  obtain ⟨C, R, hC⟩ := h n
  refine Asymptotics.IsBigO.of_bound C ?_
  rw [Filter.eventually_inf_principal,
    (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff]
  refine ⟨R, trivial, fun a ha haX => ?_⟩
  have hR : R ≤ ‖a‖ := by
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at ha; exact ha.le
  rw [eval_trunc_eq_sum, norm_pow, norm_inv]
  simpa [PowerSeries.coeff_mk] using hC a haX hR

theorem HasPowExpansion.exists_bound_atInf {X : Set ℂ} {f : ℂ → ℂ} {A : PowerSeries ℂ}
    (h : HasPowExpansion (Bornology.cobounded ℂ ⊓ 𝓟 X) (fun x => x⁻¹) f A) (n : ℕ) :
    ∃ C R : ℝ, ∀ a ∈ X, R ≤ ‖a‖ →
      ‖f a - ∑ j ∈ Finset.range n, PowerSeries.coeff j A * a⁻¹ ^ j‖ ≤ C * ‖a‖⁻¹ ^ n := by
  obtain ⟨C, hC⟩ := (h n).bound
  rw [Filter.eventually_inf_principal,
    (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff] at hC
  obtain ⟨R₀, -, hR₀⟩ := hC
  refine ⟨C, R₀ + 1, fun a haX hR => ?_⟩
  have := hR₀ (x := a) (by
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]; linarith) haX
  rwa [eval_trunc_eq_sum, norm_pow, norm_inv] at this

/-! ### `Q(a, a)` through `G` -/

theorem scaledGamma_ne_zero_of_mem_slitPlane {a : ℂ} (ha : a ∈ slitPlane) : scaledGamma a ≠ 0 := by
  have ha0 := slitPlane_ne_zero ha
  have h2π : (0 : ℝ) < Real.sqrt (2 * π) := by positivity
  have hG : Gamma a ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm => ?_
    rw [hm] at ha
    rcases ha with h | h
    · simp at h; linarith [Nat.cast_nonneg (α := ℝ) m]
    · simp at h
  rw [scaledGamma]
  refine div_ne_zero hG
    (mul_ne_zero (mul_ne_zero (by exact_mod_cast h2π.ne') (Complex.exp_ne_zero _)) ?_)
  rw [cpow_def_of_ne_zero ha0]; exact Complex.exp_ne_zero _

/-- **`Q(a, a) = (a G(ln a) − 1)/((2πa)^{1/2} Γ*(a))`** for `a ∉ (−∞, 0]`. -/
theorem incGammaQ_self_eq_complex {a : ℂ} (ha : a ∈ slitPlane) :
    incGammaQ a a = (a * saddleG (Complex.log a) - 1) /
      (2 * (Real.sqrt π : ℂ) * halfSqrt a * scaledGamma a) := by
  have ha0 := slitPlane_ne_zero ha
  have hsg := scaledGamma_ne_zero_of_mem_slitPlane ha
  set L := Complex.log a with hL
  have h1 := gammaDiag_log ha
  rw [gammaDiag_eq, Complex.exp_log ha0, ← hL] at h1
  have h2π : (0 : ℝ) < Real.sqrt (2 * π) := by positivity
  have hpow0 : a ^ (a - 1 / 2) ≠ 0 := by
    rw [cpow_def_of_ne_zero ha0]; exact Complex.exp_ne_zero _
  have hden : (Real.sqrt (2 * π) : ℂ) * cexp (-a) * a ^ (a - 1 / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast h2π.ne') (Complex.exp_ne_zero _)) hpow0
  have hGam : Gamma a = scaledGamma a * ((Real.sqrt (2 * π) : ℂ) * cexp (-a) * a ^ (a - 1 / 2)) := by
    rw [scaledGamma, div_mul_cancel₀ _ hden]
  have hratio : a ^ (a - 1) * cexp (L / 2) = a ^ (a - 1 / 2) := by
    rw [cpow_def_of_ne_zero ha0, cpow_def_of_ne_zero ha0, ← hL, ← Complex.exp_add]
    congr 1; ring
  have hpi : (0 : ℝ) < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hπC : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have h2C : (Real.sqrt 2 : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 2 := by positivity
    exact_mod_cast this.ne'
  have hs2π : (Real.sqrt (2 * π) : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt π : ℂ) := by
    rw [Real.sqrt_mul (by norm_num)]; push_cast; ring
  have hs22 : (2 : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hX0 : cexp (L / 2) ≠ 0 := Complex.exp_ne_zero _
  have hE0 : cexp (-a) ≠ 0 := Complex.exp_ne_zero _
  rw [incGammaQ, h1, hGam, halfSqrt_eq_exp ha0, ← hL, hs2π, ← hratio]
  have hP0 : a ^ (a - 1) ≠ 0 := by
    rw [cpow_def_of_ne_zero ha0]; exact Complex.exp_ne_zero _
  generalize a ^ (a - 1) = P at hP0 ⊢
  generalize cexp (L / 2) = X at hX0 ⊢
  generalize cexp (-a) = E at hE0 ⊢
  generalize a * saddleG L - 1 = N
  generalize (Real.sqrt 2 : ℂ) = s2 at h2C hs22 ⊢
  rw [hs22]
  field_simp

/-! ### The expansions on the sector -/

theorem hasPowExpansion_one_atInf (X : Set ℂ) :
    HasPowExpansion (Bornology.cobounded ℂ ⊓ 𝓟 X) (fun x => x⁻¹) (fun _ => (1 : ℂ)) 1 := by
  have h := hasPowExpansion_polynomial (tendsto_inv_atInf X) (1 : Polynomial ℂ)
  simpa using h

/-- `a G(ln a) − ½ (2πa)^{1/2} Γ*(a) ∼ ∑ Γ(j+1) a_{2j+1} a^{−j}` in `|ph a| ≤ π − δ`. -/
theorem hasPowExpansion_saddle_sector {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) :
    HasPowExpansion (Bornology.cobounded ℂ ⊓ 𝓟 (closedSectorDLMF 0 (π - δ))) (fun x => x⁻¹)
      (fun a => a * saddleG (Complex.log a) -
        (Real.sqrt π : ℂ) * halfSqrt a * scaledGamma a) oddSer := by
  have hΓ : HasPowExpansion (Bornology.cobounded ℂ ⊓ 𝓟 (closedSectorDLMF 0 (π - δ)))
      (fun x => x⁻¹) scaledGamma stirlingSer := isAsympExpansionDLMF_iff.mp (dlmf_5_11_3 hδ hδπ)
  refine hasPowExpansion_atInf_of_bound fun n => ?_
  obtain ⟨C1, R1, h1⟩ := saddleG_bound_ext hδ hδπ (2 * (n + 1))
  obtain ⟨C2, R2, h2⟩ := hΓ.exists_bound_atInf (n + 1)
  refine ⟨|C1| + Real.sqrt π * |C2| + ‖(saddleA (2 * n + 1) : ℂ)‖,
    max (max (Real.exp R1) R2) 1, fun a haX ha => ?_⟩
  obtain ⟨ha0, harg⟩ := mem_closedSectorDLMF_zero.mp haX
  have hn1 : 1 ≤ ‖a‖ := le_trans (le_max_right _ _) ha
  have hn0 : 0 < ‖a‖ := by linarith
  have hinv1 : ‖a‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
  set w := Complex.log a with hw
  have hre : w.re = Real.log ‖a‖ := log_re a
  have hR1 : R1 ≤ w.re := by
    rw [hre, ← Real.log_exp R1]
    exact Real.log_le_log (Real.exp_pos R1)
      (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha)
  have him : |w.im| ≤ 2 * π - δ := by rw [hw, log_im]; linarith [Real.pi_pos]
  have herr := h1 w him hR1
  have hG := h2 a haX (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha)
  have hy : cexp (-w) = a⁻¹ := by rw [Complex.exp_neg, hw, Complex.exp_log ha0]
  have hhalf : a * cexp (-(w / 2)) = (Real.sqrt 2 : ℂ) * halfSqrt a := by
    have h2C : (Real.sqrt 2 : ℂ) ≠ 0 := by
      have : (0 : ℝ) < Real.sqrt 2 := by positivity
      exact_mod_cast this.ne'
    rw [halfSqrt_eq_exp ha0, ← hw, mul_div_cancel₀ _ h2C]
    nth_rewrite 1 [← Complex.exp_log ha0]
    rw [← hw, ← Complex.exp_add]; congr 1; ring
  have hs2 : (Real.sqrt 2 : ℂ) * ((Real.sqrt (2 * π) / 2 : ℝ) : ℂ) = (Real.sqrt π : ℂ) := by
    rw [← ofReal_mul, Real.sqrt_mul (by norm_num)]
    congr 1
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    linear_combination Real.sqrt π / 2 * this
  -- `a · saddleSum`
  have hsum : a * saddleSum (2 * (n + 1)) w =
      (Real.sqrt π : ℂ) * halfSqrt a *
        ∑ j ∈ Finset.range (n + 1), (BZ.stirlingCoeff j : ℂ) * a⁻¹ ^ j +
      ∑ j ∈ Finset.range (n + 1), (saddleA (2 * j + 1) : ℂ) * a⁻¹ ^ j := by
    rw [saddleSum_two_mul, hy, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, hhalf,
      mul_inv_cancel₀ ha0, one_mul, ← hs2]
    ring
  have hsplit : a * saddleG w - (Real.sqrt π : ℂ) * halfSqrt a * scaledGamma a -
      ∑ j ∈ Finset.range n, (saddleA (2 * j + 1) : ℂ) * a⁻¹ ^ j =
      a * (saddleG w - saddleSum (2 * (n + 1)) w) -
        (Real.sqrt π : ℂ) * halfSqrt a * (scaledGamma a -
          ∑ j ∈ Finset.range (n + 1), (BZ.stirlingCoeff j : ℂ) * a⁻¹ ^ j) +
        (saddleA (2 * n + 1) : ℂ) * a⁻¹ ^ n := by
    have hs1 := Finset.sum_range_succ (fun j => (saddleA (2 * j + 1) : ℂ) * a⁻¹ ^ j) n
    rw [mul_sub, hsum, hs1]; ring
  rw [hsplit]
  have hpow : 0 ≤ ‖a‖⁻¹ ^ n := by positivity
  -- the three bounds
  have b1 : ‖a * (saddleG w - saddleSum (2 * (n + 1)) w)‖ ≤ |C1| * ‖a‖⁻¹ ^ n := by
    have hexp : Real.exp (-(((2 * (n + 1) + 1 : ℕ) : ℝ) / 2 * w.re)) ≤ ‖a‖⁻¹ ^ (n + 1) := by
      rw [hre, ← Real.exp_log (inv_pos.mpr hn0), Real.log_inv, ← Real.exp_natCast_mul]
      apply Real.exp_le_exp.mpr
      have := Real.log_nonneg hn1
      push_cast
      nlinarith
    rw [norm_mul]
    calc ‖a‖ * ‖saddleG w - saddleSum (2 * (n + 1)) w‖ ≤ ‖a‖ * (|C1| * ‖a‖⁻¹ ^ (n + 1)) := by
          apply mul_le_mul_of_nonneg_left _ hn0.le
          exact herr.trans ((mul_le_mul_of_nonneg_right (le_abs_self C1) (Real.exp_pos _).le).trans
            (mul_le_mul_of_nonneg_left hexp (abs_nonneg C1)))
      _ = |C1| * ‖a‖⁻¹ ^ n := by rw [pow_succ]; field_simp
  have b2 : ‖(Real.sqrt π : ℂ) * halfSqrt a * (scaledGamma a -
      ∑ j ∈ Finset.range (n + 1), (BZ.stirlingCoeff j : ℂ) * a⁻¹ ^ j)‖ ≤
      Real.sqrt π * |C2| * ‖a‖⁻¹ ^ n := by
    have hG' : ‖scaledGamma a - ∑ j ∈ Finset.range (n + 1), (BZ.stirlingCoeff j : ℂ) * a⁻¹ ^ j‖ ≤
        |C2| * ‖a‖⁻¹ ^ (n + 1) := by
      refine le_trans ?_ ((hG.trans (mul_le_mul_of_nonneg_right (le_abs_self C2)
        (by positivity))))
      apply le_of_eq
      congr 2
      exact Finset.sum_congr rfl fun j _ => by simp [stirlingSer, PowerSeries.coeff_mk]
    have hhs : ‖halfSqrt a‖ ≤ ‖a‖ := by
      rw [norm_halfSqrt, Real.sqrt_le_iff]
      exact ⟨hn0.le, by nlinarith⟩
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt π * ‖halfSqrt a‖ * ‖scaledGamma a -
          ∑ j ∈ Finset.range (n + 1), (BZ.stirlingCoeff j : ℂ) * a⁻¹ ^ j‖
        ≤ Real.sqrt π * ‖a‖ * (|C2| * ‖a‖⁻¹ ^ (n + 1)) := by gcongr
      _ = Real.sqrt π * |C2| * ‖a‖⁻¹ ^ n := by rw [pow_succ]; field_simp
  have b3 : ‖(saddleA (2 * n + 1) : ℂ) * a⁻¹ ^ n‖ = ‖(saddleA (2 * n + 1) : ℂ)‖ * ‖a‖⁻¹ ^ n := by
    rw [norm_mul, norm_pow, norm_inv]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
  rw [b3]
  linarith

theorem mem_slitPlane_of_sector {δ : ℝ} (hδ : 0 < δ) {a : ℂ}
    (ha : a ∈ closedSectorDLMF 0 (π - δ)) : a ∈ slitPlane := by
  obtain ⟨ha0, harg⟩ := mem_closedSectorDLMF_zero.mp ha
  rw [mem_slitPlane_iff_arg]
  refine ⟨fun h => ?_, ha0⟩
  rw [h, abs_of_pos Real.pi_pos] at harg
  linarith

/-- `(2πa)^{1/2} (Q(a, a) − ½) ∼ ∑ c_k(0) a^{−k}` in `|ph a| ≤ π − δ`. -/
theorem hasPowExpansion_Q_self_sector {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) :
    HasPowExpansion (Bornology.cobounded ℂ ⊓ 𝓟 (closedSectorDLMF 0 (π - δ))) (fun x => x⁻¹)
      (fun a => 2 * (Real.sqrt π : ℂ) * halfSqrt a * (incGammaQ a a - 1 / 2)) cZeroSer := by
  have hy := tendsto_inv_atInf (closedSectorDLMF 0 (π - δ))
  have hΓ : HasPowExpansion (Bornology.cobounded ℂ ⊓ 𝓟 (closedSectorDLMF 0 (π - δ)))
      (fun x => x⁻¹) scaledGamma stirlingSer := isAsympExpansionDLMF_iff.mp (dlmf_5_11_3 hδ hδπ)
  have hB : PowerSeries.constantCoeff stirlingSer ≠ 0 := by
    rw [constantCoeff_stirlingSer]; exact one_ne_zero
  have h1 := ((hasPowExpansion_saddle_sector hδ hδπ).sub
    (hasPowExpansion_one_atInf _)).div hy hΓ hB
  have hser : (oddSer - 1) * stirlingSer⁻¹ = cZeroSer := by
    rw [oddSer_eq, add_sub_cancel_left, mul_comm stirlingSer, mul_assoc,
      PowerSeries.mul_inv_cancel _ hB, mul_one]
  rw [hser] at h1
  refine h1.congr' ?_
  have hmem : ∀ᶠ a in Bornology.cobounded ℂ ⊓ 𝓟 (closedSectorDLMF 0 (π - δ)),
      a ∈ closedSectorDLMF 0 (π - δ) := mem_inf_of_right (mem_principal_self _)
  filter_upwards [hmem] with a haX
  have hslit := mem_slitPlane_of_sector hδ haX
  have ha0 := slitPlane_ne_zero hslit
  have hsg := scaledGamma_ne_zero_of_mem_slitPlane hslit
  have hr0 := halfSqrt_ne_zero ha0
  have hpi : (0 : ℝ) < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hπC : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  simp only [Pi.sub_apply, Pi.div_apply]
  rw [incGammaQ_self_eq_complex hslit]
  field_simp
  ring

/-- **DLMF 8.12.15** in the full sector: as `a → ∞` in `|ph a| ≤ π − δ`,
`Q(a, a) = ½ + (2πa)^{−1/2} (∑_{k<K} c_k(0) a^{−k} + O(a^{−K}))`. -/
theorem dlmf_8_12_15_complex {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) (K : ℕ) :
    ∃ C R : ℝ, ∀ a : ℂ, |arg a| ≤ π - δ → R ≤ ‖a‖ →
      ‖incGammaQ a a - 1 / 2 - 1 / (2 * π * a) ^ (1 / 2 : ℂ) *
          ∑ k ∈ Finset.range K, etaC k 1 * a⁻¹ ^ k‖ ≤
        C * ‖1 / (2 * π * a) ^ (1 / 2 : ℂ)‖ * ‖a‖⁻¹ ^ K := by
  obtain ⟨C, R, h⟩ := (hasPowExpansion_Q_self_sector hδ hδπ).exists_bound_atInf K
  refine ⟨C, max R 1, fun a harg ha => ?_⟩
  have hn0 : 0 < ‖a‖ := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) ha)
  have ha0 : a ≠ 0 := norm_pos_iff.mp hn0
  have h1 := h a (mem_closedSectorDLMF_zero.mpr ⟨ha0, harg⟩) (le_trans (le_max_left _ _) ha)
  have hr0 := halfSqrt_ne_zero ha0
  have hpi : (0 : ℝ) < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hπC : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hq0 : 2 * (Real.sqrt π : ℂ) * halfSqrt a ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hπC) hr0
  rw [two_pi_mul_cpow_half ha0]
  set q := 2 * (Real.sqrt π : ℂ) * halfSqrt a with hq
  have hcoef : ∀ j, PowerSeries.coeff j cZeroSer = etaC j 1 := fun j => by
    simp [cZeroSer, PowerSeries.coeff_mk]
  simp only [hcoef] at h1
  have hfac : incGammaQ a a - 1 / 2 - 1 / q * ∑ k ∈ Finset.range K, etaC k 1 * a⁻¹ ^ k =
      1 / q * (q * (incGammaQ a a - 1 / 2) - ∑ k ∈ Finset.range K, etaC k 1 * a⁻¹ ^ k) := by
    field_simp
  rw [hfac, norm_mul]
  calc ‖1 / q‖ * ‖q * (incGammaQ a a - 1 / 2) - ∑ k ∈ Finset.range K, etaC k 1 * a⁻¹ ^ k‖
      ≤ ‖1 / q‖ * (C * ‖a‖⁻¹ ^ K) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = C * ‖1 / q‖ * ‖a‖⁻¹ ^ K := by ring

end Azurite.DLMF
