/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section17Hankel

@[expose] public section

/-!
# DLMF §10.17(i)–(ii): expansions of `J_ν`, `Y_ν` and of the derivatives

* 10.17.3, 10.17.4: `J = (H⁽¹⁾ + H⁽²⁾)/2`, `Y = (H⁽¹⁾ − H⁽²⁾)/(2i)`; the even and odd parts of
  `∑ (±i)^k a_k z^{−k}` give the `cos ω`, `sin ω` series (`split_sum_two_mul`), with remainder
  `O(e^{|ℑz|} |z|^{−2N})` (the factors `e^{±iω}` are not bounded off the real axis).
* 10.17.9–10.17.12: `H′_ν = (ν/z) H_ν − H_{ν+1}` (on the logarithmic surface via the identity theorem,
  `hankelH1L_deriv`) and `b_k(ν) = a_k(ν+1) − ν a_{k−1}(ν)` (`hankelB_succ_eq`).
* 10.7.8 (deferred from §10.7).
-/

open Complex Filter Topology Set Metric
open scoped Real Nat

namespace Azurite.DLMF

/-! ### `b_k` in terms of `a_k` -/

theorem prod_shift_one (ν : ℂ) (m : ℕ) :
    ∏ j ∈ Finset.range (m + 1), (4 * (ν + 1) ^ 2 - (2 * j + 1) ^ 2) =
      (∏ j ∈ Finset.range m, (4 * ν ^ 2 - (2 * j + 1) ^ 2)) * ((2 * ν + 2 * m + 1) * (2 * ν + 2 * m + 3)) := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Finset.prod_range_succ]
    push_cast; ring

/-- `b_{k+1}(ν) = a_{k+1}(ν+1) − ν a_k(ν)`. -/
theorem hankelB_succ_eq (ν : ℂ) (k : ℕ) :
    hankelB ν (k + 1) = hankelA (ν + 1) (k + 1) - ν * hankelA ν k := by
  simp only [hankelB, hankelA]
  rw [prod_shift_one, Nat.factorial_succ]
  push_cast
  have : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp
  ring

theorem hankelB_zero (ν : ℂ) : hankelB ν 0 = 1 := rfl

/-! ### Even and odd parts -/

/-- `∑_{k<2N} (εi)^k c_k u^k = E + εi O`, `E = ∑_{m<N} (−1)^m c_{2m} u^{2m}`,
`O = ∑_{m<N} (−1)^m c_{2m+1} u^{2m+1}` (`ε² = 1`). -/
theorem split_sum_two_mul (ε : ℂ) (hε : ε ^ 2 = 1) (c : ℕ → ℂ) (u : ℂ) (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N), (ε * I) ^ k * c k * u ^ k =
      ∑ m ∈ Finset.range N, (-1) ^ m * c (2 * m) * u ^ (2 * m) +
        ε * I * ∑ m ∈ Finset.range N, (-1) ^ m * c (2 * m + 1) * u ^ (2 * m + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have e1 : (ε * I) ^ (2 * N) = (-1) ^ N := by
      rw [pow_mul, mul_pow, hε, I_sq, one_mul]
    have e2 : (ε * I) ^ (2 * N + 1) = ε * I * (-1) ^ N := by rw [pow_succ, e1]; ring
    rw [e1, e2]
    ring


/-- The even part `∑_{m<N} (−1)^m c_{2m}/z^{2m}`. -/
noncomputable def evenSum (c : ℕ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ m ∈ Finset.range N, (-1) ^ m * c (2 * m) / z ^ (2 * m)

/-- The odd part `∑_{m<N} (−1)^m c_{2m+1}/z^{2m+1}`. -/
noncomputable def oddSum (c : ℕ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ m ∈ Finset.range N, (-1) ^ m * c (2 * m + 1) / z ^ (2 * m + 1)

theorem split_sum_zpow (ε : ℂ) (hε : ε ^ 2 = 1) (c : ℕ → ℂ) (z : ℂ) (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N), (ε * I) ^ k * c k * z ^ (-(k : ℤ)) =
      evenSum c N z + ε * I * oddSum c N z := by
  have h := split_sum_two_mul ε hε c z⁻¹ N
  simp only [zpow_neg, zpow_natCast, ← inv_pow] at h ⊢
  rw [h]
  simp only [evenSum, oddSum, div_eq_mul_inv, inv_pow]

theorem norm_cexp_I_omega_le (ν z : ℂ) :
    ‖cexp (I * hankelOmega ν z)‖ ≤ Real.exp (|z.im| + π / 2 * |ν.im|) ∧
      ‖cexp (-(I * hankelOmega ν z))‖ ≤ Real.exp (|z.im| + π / 2 * |ν.im|) := by
  have hπ := Real.pi_pos
  have hre : (I * hankelOmega ν z).re = -(z.im - ν.im * π / 2) := by
    simp [hankelOmega, mul_re]
  constructor
  · rw [Complex.norm_exp, hre]; apply Real.exp_le_exp.2
    have := neg_abs_le z.im; have := le_abs_self ν.im; have := neg_abs_le ν.im
    nlinarith [abs_nonneg ν.im]
  · rw [Complex.norm_exp, neg_re, hre]; apply Real.exp_le_exp.2
    have := le_abs_self z.im; have := le_abs_self ν.im; have := neg_abs_le ν.im
    nlinarith [abs_nonneg ν.im]

/-- The pointwise combination: if `√(πz/2) A = e^{iω}(E + iO + ρ₁)` and
`√(πz/2) B = e^{−iω}(E − iO + ρ₂)`, then `(A + B)/2` and `(A − B)/(2i)` have the `cos/sin` forms. -/
theorem trig_comb (e1 e2 E O ρ1 ρ2 : ℂ) :
    (e1 * (E + I * O + ρ1) + e2 * (E - I * O + ρ2)) / 2 -
        ((e1 + e2) / 2 * E - (e1 - e2) / (2 * I) * O) = (e1 * ρ1 + e2 * ρ2) / 2 ∧
      (e1 * (E + I * O + ρ1) - e2 * (E - I * O + ρ2)) / (2 * I) -
        ((e1 - e2) / (2 * I) * E + (e1 + e2) / 2 * O) = (e1 * ρ1 - e2 * ρ2) / (2 * I) := by
  constructor
  · field_simp; ring_nf; rw [I_sq]; ring
  · field_simp; ring_nf


theorem cos_omega_eq (ν z : ℂ) :
    Complex.cos (hankelOmega ν z) = (cexp (I * hankelOmega ν z) + cexp (-(I * hankelOmega ν z))) / 2 := by
  rw [cos_eq_exp, mul_comm]

theorem sin_omega_eq (ν z : ℂ) :
    Complex.sin (hankelOmega ν z) =
      (cexp (I * hankelOmega ν z) - cexp (-(I * hankelOmega ν z))) / (2 * I) := by
  rw [sin_eq_exp, mul_comm]

theorem exp_mul_hankNorm1 (ν z : ℂ) : cexp (I * hankelOmega ν z) * hankNorm1 ν z =
    ((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * hankelH1 ν z := by
  have : cexp (I * hankelOmega ν z) * cexp (-(I * hankelOmega ν z)) = 1 := by
    rw [← Complex.exp_add]; simp
  unfold hankNorm1; linear_combination (((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * hankelH1 ν z) * this

theorem exp_mul_hankNorm2 (ν z : ℂ) : cexp (-(I * hankelOmega ν z)) * hankNorm2 ν z =
    ((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * hankelH2 ν z := by
  have : cexp (-(I * hankelOmega ν z)) * cexp (I * hankelOmega ν z) = 1 := by
    rw [← Complex.exp_add]; simp
  unfold hankNorm2; linear_combination (((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * hankelH2 ν z) * this

theorem principal_bounds (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (N : ℕ) :
    ∃ C R : ℝ, 0 ≤ C ∧ ∀ z : ℂ, |arg z| ≤ π - δ → R ≤ ‖z‖ →
      ‖hankNorm1 ν z - (evenSum (hankelA ν) N z + I * oddSum (hankelA ν) N z)‖ ≤
          C * ‖z‖ ^ (-((2 * N : ℕ) : ℤ)) ∧
      ‖hankNorm2 ν z - (evenSum (hankelA ν) N z - I * oddSum (hankelA ν) N z)‖ ≤
          C * ‖z‖ ^ (-((2 * N : ℕ) : ℤ)) := by
  obtain ⟨C1, R1, -, h1⟩ := exists_bound_of_isBigODLMF (hankelH1_expansion_principal ν hδ hδ' (2 * N))
  obtain ⟨C2, R2, -, h2⟩ := exists_bound_of_isBigODLMF (hankelH2_expansion_principal ν hδ hδ' (2 * N))
  refine ⟨|C1| + |C2|, max R1 R2, by positivity, fun z hz hR => ?_⟩
  have hS : z ∈ {z : ℂ | -π + δ ≤ arg z ∧ arg z ≤ π - δ} := by
    rw [abs_le] at hz; exact ⟨by linarith [hz.1], hz.2⟩
  have hp : 0 ≤ ‖z‖ ^ (-((2 * N : ℕ) : ℤ)) := by positivity
  have e1 := h1 z hS ((le_max_left _ _).trans hR)
  have e2 := h2 z hS ((le_max_right _ _).trans hR)
  have s1 := split_sum_zpow 1 (by norm_num) (hankelA ν) z N
  have s2 := split_sum_zpow (-1) (by norm_num) (hankelA ν) z N
  simp only [one_mul, neg_mul] at s1 s2
  push_cast at e1 e2
  rw [s1] at e1; rw [s2] at e2
  refine ⟨e1.trans (mul_le_mul_of_nonneg_right ((le_abs_self C1).trans
    (by linarith [abs_nonneg C2])) hp), ?_⟩
  rw [show evenSum (hankelA ν) N z - I * oddSum (hankelA ν) N z =
    evenSum (hankelA ν) N z + -(I * oddSum (hankelA ν) N z) by ring]
  exact e2.trans (mul_le_mul_of_nonneg_right ((le_abs_self C2).trans
    (by linarith [abs_nonneg C1])) hp)


theorem trig_remainder_le {e1 e2 ρ1 ρ2 : ℂ} {K b : ℝ} (h1 : ‖e1‖ ≤ K) (h2 : ‖e2‖ ≤ K)
    (r1 : ‖ρ1‖ ≤ b) (r2 : ‖ρ2‖ ≤ b) :
    ‖(e1 * ρ1 + e2 * ρ2) / 2‖ ≤ K * b ∧ ‖(e1 * ρ1 - e2 * ρ2) / (2 * I)‖ ≤ K * b := by
  have hb : 0 ≤ b := (norm_nonneg _).trans r1
  have hK : 0 ≤ K := (norm_nonneg _).trans h1
  have m1 : ‖e1 * ρ1‖ ≤ K * b := by rw [norm_mul]; exact mul_le_mul h1 r1 (norm_nonneg _) hK
  have m2 : ‖e2 * ρ2‖ ≤ K * b := by rw [norm_mul]; exact mul_le_mul h2 r2 (norm_nonneg _) hK
  constructor
  · rw [norm_div]; norm_num
    linarith [norm_add_le (e1 * ρ1) (e2 * ρ2)]
  · rw [norm_div, norm_mul, norm_I]; norm_num
    linarith [norm_sub_le (e1 * ρ1) (e2 * ρ2)]

/-- **DLMF 10.17.3**: in `|ph z| ≤ π − δ`,
`J_ν(z) = (2/(πz))^{1/2} (cos ω ∑_{m<N} (−1)^m a_{2m}(ν)/z^{2m} − sin ω ∑_{m<N} (−1)^m a_{2m+1}(ν)/z^{2m+1}
+ O(e^{|ℑz|}|z|^{−2N}))`. -/
theorem dlmf_10_17_3 (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (N : ℕ) :
    ∃ C R : ℝ, ∀ z : ℂ, |arg z| ≤ π - δ → R ≤ ‖z‖ →
      ‖((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * besselJ ν z -
          (Complex.cos (hankelOmega ν z) * evenSum (hankelA ν) N z -
            Complex.sin (hankelOmega ν z) * oddSum (hankelA ν) N z)‖ ≤
        C * Real.exp |z.im| * ‖z‖ ^ (-((2 * N : ℕ) : ℤ)) := by
  obtain ⟨C, R, hC, h⟩ := principal_bounds ν hδ hδ' N
  refine ⟨Real.exp (π / 2 * |ν.im|) * C, R, fun z hz hR => ?_⟩
  obtain ⟨b1, b2⟩ := h z hz hR
  obtain ⟨k1, k2⟩ := norm_cexp_I_omega_le ν z
  set e1 := cexp (I * hankelOmega ν z)
  set e2 := cexp (-(I * hankelOmega ν z))
  set E := evenSum (hankelA ν) N z
  set O := oddSum (hankelA ν) N z
  have hJ : ((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * besselJ ν z =
      (e1 * (E + I * O + (hankNorm1 ν z - (E + I * O))) +
        e2 * (E - I * O + (hankNorm2 ν z - (E - I * O)))) / 2 := by
    simp only [add_sub_cancel]
    rw [exp_mul_hankNorm1, exp_mul_hankNorm2, ← mul_add, hankelH1_add_hankelH2]; ring
  rw [hJ, cos_omega_eq, sin_omega_eq, (trig_comb e1 e2 E O _ _).1]
  refine ((trig_remainder_le k1 k2 b1 b2).1).trans (le_of_eq ?_)
  rw [Real.exp_add]; ring

/-- **DLMF 10.17.4**: in `|ph z| ≤ π − δ`,
`Y_ν(z) = (2/(πz))^{1/2} (sin ω ∑ (−1)^m a_{2m}/z^{2m} + cos ω ∑ (−1)^m a_{2m+1}/z^{2m+1}
+ O(e^{|ℑz|}|z|^{−2N}))`. -/
theorem dlmf_10_17_4 (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (N : ℕ) :
    ∃ C R : ℝ, ∀ z : ℂ, |arg z| ≤ π - δ → R ≤ ‖z‖ →
      ‖((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * besselY ν z -
          (Complex.sin (hankelOmega ν z) * evenSum (hankelA ν) N z +
            Complex.cos (hankelOmega ν z) * oddSum (hankelA ν) N z)‖ ≤
        C * Real.exp |z.im| * ‖z‖ ^ (-((2 * N : ℕ) : ℤ)) := by
  obtain ⟨C, R, hC, h⟩ := principal_bounds ν hδ hδ' N
  refine ⟨Real.exp (π / 2 * |ν.im|) * C, R, fun z hz hR => ?_⟩
  obtain ⟨b1, b2⟩ := h z hz hR
  obtain ⟨k1, k2⟩ := norm_cexp_I_omega_le ν z
  set e1 := cexp (I * hankelOmega ν z)
  set e2 := cexp (-(I * hankelOmega ν z))
  set E := evenSum (hankelA ν) N z
  set O := oddSum (hankelA ν) N z
  have hY : ((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * besselY ν z =
      (e1 * (E + I * O + (hankNorm1 ν z - (E + I * O))) -
        e2 * (E - I * O + (hankNorm2 ν z - (E - I * O)))) / (2 * I) := by
    simp only [add_sub_cancel]
    rw [exp_mul_hankNorm1, exp_mul_hankNorm2]
    simp only [hankelH1, hankelH2]
    field_simp; ring
  rw [hY, cos_omega_eq, sin_omega_eq, (trig_comb e1 e2 E O _ _).2]
  refine ((trig_remainder_le k1 k2 b1 b2).2).trans (le_of_eq ?_)
  rw [Real.exp_add]; ring


/-! ### Derivatives on the logarithmic surface -/

theorem hankelH1_eq_cyl (ν : ℂ) : hankelH1 ν = cylinderC 1 I ν := funext fun z => by
  simp [hankelH1, cylinderC]

theorem hankelH2_eq_cyl (ν : ℂ) : hankelH2 ν = cylinderC 1 (-I) ν := funext fun z => by
  simp [hankelH2, cylinderC]; ring

theorem differentiable_hankelH1L (ν : ℂ) : Differentiable ℂ (hankelH1L ν) := fun w =>
  ((differentiable_besselJL ν w).add ((differentiable_besselYL ν w).const_mul I))

theorem differentiable_hankelH2L (ν : ℂ) : Differentiable ℂ (hankelH2L ν) := fun w =>
  ((differentiable_besselJL ν w).sub ((differentiable_besselYL ν w).const_mul I))

theorem mem_slitPlane_cexp {w : ℂ} (h1 : -π < w.im) (h2 : w.im < π) : cexp w ∈ slitPlane :=
  mem_slitPlane_iff_arg.2 ⟨by rw [arg_cexp h1 h2.le]; exact h2.ne, Complex.exp_ne_zero w⟩

/-- Generic: if `F` is entire and `F(w) = f(eʷ)` on the strip `|ℑw| < π` with `f′ = (ν/z) f − g` and
`G(w) = g(eʷ)` there, `G` entire, then `F′ = νF − eʷ G` everywhere. -/
theorem deriv_eq_of_strip {F G : ℂ → ℂ} {f g : ℂ → ℂ} {ν : ℂ} (hF : Differentiable ℂ F)
    (hG : Differentiable ℂ G)
    (hFf : ∀ w : ℂ, -π < w.im → w.im < π → F w = f (cexp w))
    (hGg : ∀ w : ℂ, -π < w.im → w.im < π → G w = g (cexp w))
    (hf : ∀ z ∈ slitPlane, HasDerivAt f (ν / z * f z - g z) z) (w : ℂ) :
    deriv F w = ν * F w - cexp w * G w := by
  set U := {w : ℂ | -π < w.im ∧ w.im < π}
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_im).inter
    (isOpen_lt continuous_im continuous_const)
  have hpt : ∀ v ∈ U, deriv F v = ν * F v - cexp v * G v := by
    intro v hv
    have hs := mem_slitPlane_cexp hv.1 hv.2
    have hd := (hf _ hs).comp v (Complex.hasDerivAt_exp v)
    have heq : F =ᶠ[𝓝 v] fun w => f (cexp w) :=
      Filter.eventually_of_mem (hUo.mem_nhds hv) fun w hw => hFf w hw.1 hw.2
    rw [(hd.congr_of_eventuallyEq heq).deriv, hFf v hv.1 hv.2, hGg v hv.1 hv.2]
    field_simp [Complex.exp_ne_zero v]
  have hA : AnalyticOnNhd ℂ (deriv F) univ :=
    (hF.differentiableOn.analyticOnNhd isOpen_univ).deriv
  have hB : AnalyticOnNhd ℂ (fun w => ν * F w - cexp w * G w) univ :=
    (((differentiable_const ν).mul hF).sub ((Complex.differentiable_exp).mul hG)).differentiableOn.analyticOnNhd
      isOpen_univ
  have h0 : (0 : ℂ) ∈ U := ⟨by simp [Real.pi_pos], by simp [Real.pi_pos]⟩
  exact hA.eqOn_of_preconnected_of_eventuallyEq hB isPreconnected_univ (mem_univ 0)
    (Filter.eventually_of_mem (hUo.mem_nhds h0) hpt) (mem_univ w)

theorem hankelH1L_strip {ν w : ℂ} (h1 : -π < w.im) (h2 : w.im ≤ π) :
    hankelH1L ν w = hankelH1 ν (cexp w) := by
  rw [← hankelH1L_log ν (Complex.exp_ne_zero w), log_exp h1 h2]

theorem hankelH2L_strip {ν w : ℂ} (h1 : -π < w.im) (h2 : w.im ≤ π) :
    hankelH2L ν w = hankelH2 ν (cexp w) := by
  rw [← hankelH2L_log ν (Complex.exp_ne_zero w), log_exp h1 h2]

/-- `∂_w H⁽¹⁾_ν(eʷ) = ν H⁽¹⁾_ν(eʷ) − eʷ H⁽¹⁾_{ν+1}(eʷ)` on the whole logarithmic surface. -/
theorem hankelH1L_deriv (ν w : ℂ) :
    deriv (hankelH1L ν) w = ν * hankelH1L ν w - cexp w * hankelH1L (ν + 1) w :=
  deriv_eq_of_strip (differentiable_hankelH1L ν) (differentiable_hankelH1L (ν + 1))
    (fun w h1 h2 => hankelH1L_strip h1 h2.le) (fun w h1 h2 => hankelH1L_strip h1 h2.le)
    (fun z hz => by rw [hankelH1_eq_cyl, hankelH1_eq_cyl]; exact hasDerivAt_cylinderC 1 I ν hz) w

theorem hankelH2L_deriv (ν w : ℂ) :
    deriv (hankelH2L ν) w = ν * hankelH2L ν w - cexp w * hankelH2L (ν + 1) w :=
  deriv_eq_of_strip (differentiable_hankelH2L ν) (differentiable_hankelH2L (ν + 1))
    (fun w h1 h2 => hankelH2L_strip h1 h2.le) (fun w h1 h2 => hankelH2L_strip h1 h2.le)
    (fun z hz => by rw [hankelH2_eq_cyl, hankelH2_eq_cyl]; exact hasDerivAt_cylinderC 1 (-I) ν hz) w


/-! ### 10.17.11, 10.17.12 -/

/-- `H⁽¹⁾_ν′(z)` at `z = eʷ` on the logarithmic surface: `e^{−w} ∂_w H⁽¹⁾_ν(eʷ)`. -/
noncomputable def hankD1L (ν w : ℂ) : ℂ := cexp (-w) * deriv (hankelH1L ν) w

noncomputable def hankD2L (ν w : ℂ) : ℂ := cexp (-w) * deriv (hankelH2L ν) w

/-- `√(πz/2) e^{−iω} H⁽¹⁾_ν′(z) / i`. -/
noncomputable def hankDNorm1L (ν w : ℂ) : ℂ :=
  ((√(π / 2) : ℝ) : ℂ) * cexp (w / 2) * cexp (-(I * hankelOmega ν (cexp w))) * hankD1L ν w / I

/-- `√(πz/2) e^{iω} H⁽²⁾_ν′(z) / (−i)`. -/
noncomputable def hankDNorm2L (ν w : ℂ) : ℂ :=
  ((√(π / 2) : ℝ) : ℂ) * cexp (w / 2) * cexp (I * hankelOmega ν (cexp w)) * hankD2L ν w / (-I)

theorem hankelOmega_succ (ν z : ℂ) : hankelOmega (ν + 1) z = hankelOmega ν z - π / 2 := by
  simp only [hankelOmega]; ring

theorem hankDNorm1L_eq (ν w : ℂ) :
    hankDNorm1L ν w = -I * ν * cexp (-w) * hankNorm1L ν w + hankNorm1L (ν + 1) w := by
  unfold hankDNorm1L hankD1L hankNorm1L
  rw [hankelH1L_deriv, hankelOmega_succ]
  have e1 : cexp (-w) * cexp w = 1 := by rw [← Complex.exp_add]; simp
  have e2 : cexp (-(I * (hankelOmega ν (cexp w) - π / 2))) =
      cexp (-(I * hankelOmega ν (cexp w))) * I := by
    rw [show -(I * (hankelOmega ν (cexp w) - π / 2)) = -(I * hankelOmega ν (cexp w)) + π / 2 * I by
      ring, Complex.exp_add, cexp_pi_div_two_mul_I]
  rw [e2]
  field_simp
  linear_combination (-hankelH1L (ν + 1) w) * e1 +
    (cexp (-w) * ν * hankelH1L ν w - hankelH1L (ν + 1) w) * I_sq


theorem hankDNorm2L_eq (ν w : ℂ) :
    hankDNorm2L ν w = I * ν * cexp (-w) * hankNorm2L ν w + hankNorm2L (ν + 1) w := by
  unfold hankDNorm2L hankD2L hankNorm2L
  rw [hankelH2L_deriv, hankelOmega_succ]
  have e1 : cexp (-w) * cexp w = 1 := by rw [← Complex.exp_add]; simp
  have e2 : cexp (I * (hankelOmega ν (cexp w) - π / 2)) =
      cexp (I * hankelOmega ν (cexp w)) * (-I) := by
    rw [show I * (hankelOmega ν (cexp w) - π / 2) = I * hankelOmega ν (cexp w) + -(π / 2 * I) by
      ring, Complex.exp_add, Complex.exp_neg, cexp_pi_div_two_mul_I, inv_I]
  rw [e2]
  field_simp
  linear_combination (hankelH2L (ν + 1) w) * e1 +
    (hankelH2L (ν + 1) w - cexp (-w) * ν * hankelH2L ν w) * I_sq

/-- `∑_{k<n+1} (εi)^k b_k u^k = ∑_{k<n+1} (εi)^k a_k(ν+1) u^k − εiνu ∑_{k<n} (εi)^k a_k(ν) u^k`. -/
theorem sum_hankelB_eq (ε ν u : ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (ε * I) ^ k * hankelB ν k * u ^ k =
      ∑ k ∈ Finset.range (n + 1), (ε * I) ^ k * hankelA (ν + 1) k * u ^ k -
        ε * I * ν * u * ∑ k ∈ Finset.range n, (ε * I) ^ k * hankelA ν k * u ^ k := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.mul_sum, hankelB_zero, hankelA_zero,
    ← sub_add_eq_add_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hankelB_succ_eq]; ring

theorem deriv_expansion_comb (ε ν u N0 N1 : ℂ) (n : ℕ) {e0 e1 : ℝ}
    (h0 : ‖N0 - ∑ k ∈ Finset.range n, (ε * I) ^ k * hankelA ν k * u ^ k‖ ≤ e0)
    (h1 : ‖N1 - ∑ k ∈ Finset.range (n + 1), (ε * I) ^ k * hankelA (ν + 1) k * u ^ k‖ ≤ e1) :
    ‖(-(ε * I) * ν * u * N0 + N1) - ∑ k ∈ Finset.range (n + 1), (ε * I) ^ k * hankelB ν k * u ^ k‖ ≤
      ‖ε‖ * ‖ν‖ * ‖u‖ * e0 + e1 := by
  rw [sum_hankelB_eq]
  have : (-(ε * I) * ν * u * N0 + N1) - (∑ k ∈ Finset.range (n + 1), (ε * I) ^ k * hankelA (ν + 1) k * u ^ k -
      ε * I * ν * u * ∑ k ∈ Finset.range n, (ε * I) ^ k * hankelA ν k * u ^ k) =
      -(ε * I * ν * u) * (N0 - ∑ k ∈ Finset.range n, (ε * I) ^ k * hankelA ν k * u ^ k) +
        (N1 - ∑ k ∈ Finset.range (n + 1), (ε * I) ^ k * hankelA (ν + 1) k * u ^ k) := by ring
  rw [this]
  refine (norm_add_le _ _).trans (add_le_add ?_ h1)
  rw [norm_mul, norm_neg, norm_mul, norm_mul, norm_mul, norm_I, mul_one]
  exact mul_le_mul_of_nonneg_left h0 (by positivity)

theorem cexp_neg_mul_eq_pow (k : ℕ) (w : ℂ) : cexp (-(k : ℂ) * w) = cexp (-w) ^ k := by
  rw [← Complex.exp_natCast_mul]; ring_nf

/-- **DLMF 10.17.11** (normalized form): in `−π + δ ≤ ph z ≤ 2π − δ`,
`√(πz/2) e^{−iω} H⁽¹⁾_ν′(z)/i = ∑_{k≤n} iᵏ b_k(ν) z^{−k} + O(|z|^{−n−1})`. -/
theorem hankelH1_deriv_expansion (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (n : ℕ) :
    ∃ C R : ℝ, ∀ w : ℂ, -π + δ ≤ w.im → w.im ≤ 2 * π - δ → R ≤ w.re →
      ‖hankDNorm1L ν w - ∑ k ∈ Finset.range (n + 1), I ^ k * hankelB ν k * cexp (-(k : ℂ) * w)‖ ≤
        C * Real.exp (-((n + 1 : ℕ) * w.re)) := by
  obtain ⟨C0, R0, h0⟩ := hankelH1_expansion ν hδ hδ' n
  obtain ⟨C1, R1, h1⟩ := hankelH1_expansion (ν + 1) hδ hδ' (n + 1)
  refine ⟨‖ν‖ * C0 + C1, max R0 R1, fun w hlo hhi hre => ?_⟩
  have b0 := h0 w hlo hhi ((le_max_left _ _).trans hre)
  have b1 := h1 w hlo hhi ((le_max_right _ _).trans hre)
  simp only [cexp_neg_mul_eq_pow] at b0 b1 ⊢
  have := deriv_expansion_comb 1 ν (cexp (-w)) (hankNorm1L ν w) (hankNorm1L (ν + 1) w) n
    (by simpa using b0) (by simpa using b1)
  rw [hankDNorm1L_eq]
  simp only [one_mul, norm_one, neg_mul] at this ⊢
  refine this.trans (le_of_eq ?_)
  rw [Complex.norm_exp, neg_re, Real.exp_neg]
  have : Real.exp (-((n + 1 : ℕ) * w.re)) = Real.exp (-(n * w.re)) * (Real.exp w.re)⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; push_cast; ring
  rw [this]; ring_nf; rw [Real.exp_sub]; ring

/-- **DLMF 10.17.12** (normalized form): in `−2π + δ ≤ ph z ≤ π − δ`,
`√(πz/2) e^{iω} H⁽²⁾_ν′(z)/(−i) = ∑_{k≤n} (−i)ᵏ b_k(ν) z^{−k} + O(|z|^{−n−1})`. -/
theorem hankelH2_deriv_expansion (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (n : ℕ) :
    ∃ C R : ℝ, ∀ w : ℂ, -2 * π + δ ≤ w.im → w.im ≤ π - δ → R ≤ w.re →
      ‖hankDNorm2L ν w - ∑ k ∈ Finset.range (n + 1), (-I) ^ k * hankelB ν k * cexp (-(k : ℂ) * w)‖ ≤
        C * Real.exp (-((n + 1 : ℕ) * w.re)) := by
  obtain ⟨C0, R0, h0⟩ := hankelH2_expansion ν hδ hδ' n
  obtain ⟨C1, R1, h1⟩ := hankelH2_expansion (ν + 1) hδ hδ' (n + 1)
  refine ⟨‖ν‖ * C0 + C1, max R0 R1, fun w hlo hhi hre => ?_⟩
  have b0 := h0 w hlo hhi ((le_max_left _ _).trans hre)
  have b1 := h1 w hlo hhi ((le_max_right _ _).trans hre)
  simp only [cexp_neg_mul_eq_pow] at b0 b1 ⊢
  have := deriv_expansion_comb (-1) ν (cexp (-w)) (hankNorm2L ν w) (hankNorm2L (ν + 1) w) n
    (by simpa using b0) (by simpa using b1)
  rw [hankDNorm2L_eq]
  simp only [neg_one_mul, norm_neg, norm_one, one_mul, neg_neg] at this ⊢
  refine this.trans (le_of_eq ?_)
  rw [Complex.norm_exp, neg_re, Real.exp_neg]
  have : Real.exp (-((n + 1 : ℕ) * w.re)) = Real.exp (-(n * w.re)) * (Real.exp w.re)⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; push_cast; ring
  rw [this]; ring_nf; rw [Real.exp_sub]; ring


/-! ### 10.17.9, 10.17.10 (principal sheet) -/

theorem log_im_bounds {z : ℂ} (hz : z ∈ slitPlane) : -π < (log z).im ∧ (log z).im < π := by
  rw [log_im]; exact ⟨neg_pi_lt_arg z, lt_of_le_of_ne (arg_le_pi z) (slitPlane_arg_ne_pi hz)⟩

theorem deriv_hankelH1_eq {ν z : ℂ} (hz : z ∈ slitPlane) :
    deriv (hankelH1 ν) z = hankD1L ν (log z) := by
  have hz0 := slitPlane_ne_zero hz
  obtain ⟨h1, h2⟩ := log_im_bounds hz
  rw [hankD1L, hankelH1L_deriv, exp_log hz0, hankelH1L_strip h1 h2.le, hankelH1L_strip h1 h2.le,
    exp_log hz0, hankelH1_eq_cyl, hankelH1_eq_cyl, deriv_cylinderC_add 1 I ν hz,
    Complex.exp_neg, exp_log hz0]
  field_simp

theorem deriv_hankelH2_eq {ν z : ℂ} (hz : z ∈ slitPlane) :
    deriv (hankelH2 ν) z = hankD2L ν (log z) := by
  have hz0 := slitPlane_ne_zero hz
  obtain ⟨h1, h2⟩ := log_im_bounds hz
  rw [hankD2L, hankelH2L_deriv, exp_log hz0, hankelH2L_strip h1 h2.le, hankelH2L_strip h1 h2.le,
    exp_log hz0, hankelH2_eq_cyl, hankelH2_eq_cyl, deriv_cylinderC_add 1 (-I) ν hz,
    Complex.exp_neg, exp_log hz0]
  field_simp

theorem cexp_log_half {z : ℂ} (hz : z ≠ 0) : cexp (log z / 2) = z ^ (1 / 2 : ℂ) := by
  rw [cpow_def_of_ne_zero hz]; ring_nf

theorem norm_deriv_hankelH1 {ν z : ℂ} (hz : z ∈ slitPlane) :
    ((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * deriv (hankelH1 ν) z =
      I * cexp (I * hankelOmega ν z) * hankDNorm1L ν (log z) := by
  have hz0 := slitPlane_ne_zero hz
  have he : cexp (I * hankelOmega ν z) * cexp (-(I * hankelOmega ν z)) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [deriv_hankelH1_eq hz, hankDNorm1L, exp_log hz0, cexp_log_half hz0]
  field_simp
  linear_combination (-(z ^ (1 / 2 : ℂ) * hankD1L ν (log z))) * he

theorem norm_deriv_hankelH2 {ν z : ℂ} (hz : z ∈ slitPlane) :
    ((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * deriv (hankelH2 ν) z =
      -I * cexp (-(I * hankelOmega ν z)) * hankDNorm2L ν (log z) := by
  have hz0 := slitPlane_ne_zero hz
  have he : cexp (-(I * hankelOmega ν z)) * cexp (I * hankelOmega ν z) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [deriv_hankelH2_eq hz, hankDNorm2L, exp_log hz0, cexp_log_half hz0]
  field_simp
  linear_combination (-(z ^ (1 / 2 : ℂ) * hankD2L ν (log z))) * he


theorem sum_cexp_log_eq (ε : ℂ) (hε : ε ^ 2 = 1) (c : ℕ → ℂ) {z : ℂ} (hz : z ≠ 0) (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N), (ε * I) ^ k * c k * cexp (-(k : ℂ) * log z) =
      evenSum c N z + ε * I * oddSum c N z := by
  simp only [cexp_neg_mul_eq_pow, Complex.exp_neg, exp_log hz]
  rw [split_sum_two_mul ε hε c z⁻¹ N]
  simp only [evenSum, oddSum, div_eq_mul_inv, inv_pow]

theorem principal_deriv_bounds (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (N : ℕ) :
    ∃ C R : ℝ, 0 ≤ C ∧ ∀ z : ℂ, |arg z| ≤ π - δ → R ≤ ‖z‖ →
      ‖hankDNorm1L ν (log z) - (evenSum (hankelB ν) (N + 1) z + I * oddSum (hankelB ν) (N + 1) z)‖ ≤
          C * ‖z‖ ^ (-((2 * (N + 1) : ℕ) : ℤ)) ∧
      ‖hankDNorm2L ν (log z) - (evenSum (hankelB ν) (N + 1) z - I * oddSum (hankelB ν) (N + 1) z)‖ ≤
          C * ‖z‖ ^ (-((2 * (N + 1) : ℕ) : ℤ)) := by
  have hπ := Real.pi_pos
  obtain ⟨C1, R1, h1⟩ := hankelH1_deriv_expansion ν hδ hδ' (2 * N + 1)
  obtain ⟨C2, R2, h2⟩ := hankelH2_deriv_expansion ν hδ hδ' (2 * N + 1)
  refine ⟨|C1| + |C2|, max (Real.exp R1) (Real.exp R2) + 1, by positivity, fun z hz hR => ?_⟩
  have hz0 : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hR; linarith [le_max_left (Real.exp R1) (Real.exp R2), Real.exp_pos R1]
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hzim : (log z).im = arg z := log_im z
  have hzre : (log z).re = Real.log ‖z‖ := log_re z
  rw [abs_le] at hz
  have hR1 : R1 ≤ (log z).re := by
    rw [hzre, Real.le_log_iff_exp_le hzpos]; linarith [le_max_left (Real.exp R1) (Real.exp R2)]
  have hR2 : R2 ≤ (log z).re := by
    rw [hzre, Real.le_log_iff_exp_le hzpos]; linarith [le_max_right (Real.exp R1) (Real.exp R2)]
  have e1 := h1 (log z) (by rw [hzim]; linarith) (by rw [hzim]; linarith) hR1
  have e2 := h2 (log z) (by rw [hzim]; linarith) (by rw [hzim]; linarith) hR2
  have hexp : Real.exp (-((2 * N + 1 + 1 : ℕ) * (log z).re)) = ‖z‖ ^ (-((2 * (N + 1) : ℕ) : ℤ)) := by
    rw [hzre, ← Real.rpow_intCast, Real.rpow_def_of_pos hzpos]
    congr 1; push_cast; ring
  have s1 := sum_cexp_log_eq 1 (by norm_num) (hankelB ν) hz0 (N + 1)
  simp only [one_mul] at s1
  rw [show 2 * N + 1 + 1 = 2 * (N + 1) by ring, s1] at e1
  rw [show 2 * N + 1 + 1 = 2 * (N + 1) by ring] at e2
  rw [show ((2 * (N + 1) : ℕ) : ℝ) = ((2 * N + 1 + 1 : ℕ) : ℝ) by push_cast; ring] at e1 e2
  have s2 := sum_cexp_log_eq (-1) (by norm_num) (hankelB ν) hz0 (N + 1)
  simp only [neg_one_mul] at s2
  rw [s2] at e2
  rw [hexp] at e1 e2
  have hp : 0 ≤ ‖z‖ ^ (-((2 * (N + 1) : ℕ) : ℤ)) := by positivity
  refine ⟨e1.trans (mul_le_mul_of_nonneg_right ((le_abs_self C1).trans
    (by linarith [abs_nonneg C2])) hp), ?_⟩
  rw [show evenSum (hankelB ν) (N + 1) z - I * oddSum (hankelB ν) (N + 1) z =
    evenSum (hankelB ν) (N + 1) z + -I * oddSum (hankelB ν) (N + 1) z by ring]
  exact e2.trans (mul_le_mul_of_nonneg_right ((le_abs_self C2).trans
    (by linarith [abs_nonneg C1])) hp)

theorem deriv_besselJ_eq_hankel {ν z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselJ ν) z = (deriv (hankelH1 ν) z + deriv (hankelH2 ν) z) / 2 := by
  have h1 := (hankelH1_eq_cyl ν ▸ hasDerivAt_cylinderC 1 I ν hz)
  have h2 := (hankelH2_eq_cyl ν ▸ hasDerivAt_cylinderC 1 (-I) ν hz)
  have hJ : besselJ ν = fun z => (hankelH1 ν z + hankelH2 ν z) / 2 := funext fun z => by
    rw [hankelH1_add_hankelH2]; ring
  rw [hJ]
  exact ((h1.add h2).div_const 2).deriv.trans (by rw [h1.deriv, h2.deriv])

theorem deriv_besselY_eq_hankel {ν z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselY ν) z = (deriv (hankelH1 ν) z - deriv (hankelH2 ν) z) / (2 * I) := by
  have h1 := (hankelH1_eq_cyl ν ▸ hasDerivAt_cylinderC 1 I ν hz)
  have h2 := (hankelH2_eq_cyl ν ▸ hasDerivAt_cylinderC 1 (-I) ν hz)
  have hY : besselY ν = fun z => (hankelH1 ν z - hankelH2 ν z) / (2 * I) := funext fun z => by
    simp only [hankelH1, hankelH2]; field_simp; ring
  rw [hY]
  exact ((h1.sub h2).div_const (2 * I)).deriv.trans (by rw [h1.deriv, h2.deriv])

/-- **DLMF 10.17.9**: in `|ph z| ≤ π − δ`,
`J_ν′(z) = −(2/(πz))^{1/2} (sin ω ∑_{m≤N} (−1)^m b_{2m}/z^{2m} + cos ω ∑_{m≤N} (−1)^m b_{2m+1}/z^{2m+1}
+ O(e^{|ℑz|}|z|^{−2N−2}))`. -/
theorem dlmf_10_17_9 (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (N : ℕ) :
    ∃ C R : ℝ, ∀ z : ℂ, |arg z| ≤ π - δ → R ≤ ‖z‖ →
      ‖((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * deriv (besselJ ν) z +
          (Complex.sin (hankelOmega ν z) * evenSum (hankelB ν) (N + 1) z +
            Complex.cos (hankelOmega ν z) * oddSum (hankelB ν) (N + 1) z)‖ ≤
        C * Real.exp |z.im| * ‖z‖ ^ (-((2 * (N + 1) : ℕ) : ℤ)) := by
  obtain ⟨C, R, hC, h⟩ := principal_deriv_bounds ν hδ hδ' N
  refine ⟨Real.exp (π / 2 * |ν.im|) * C, max R 1, fun z hz hR => ?_⟩
  have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hR; linarith [le_max_right R 1]
  have hzs : z ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨by
    rw [abs_le] at hz; linarith [Real.pi_pos, hz.2], hz0⟩
  obtain ⟨b1, b2⟩ := h z hz ((le_max_left _ _).trans hR)
  obtain ⟨k1, k2⟩ := norm_cexp_I_omega_le ν z
  set e1 := cexp (I * hankelOmega ν z)
  set e2 := cexp (-(I * hankelOmega ν z))
  set E := evenSum (hankelB ν) (N + 1) z
  set O := oddSum (hankelB ν) (N + 1) z
  set D1 := hankDNorm1L ν (log z)
  set D2 := hankDNorm2L ν (log z)
  have hJ : ((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * deriv (besselJ ν) z +
      (Complex.sin (hankelOmega ν z) * E + Complex.cos (hankelOmega ν z) * O) =
      -((e1 * (E + I * O + (D1 - (E + I * O))) - e2 * (E - I * O + (D2 - (E - I * O)))) / (2 * I) -
        ((e1 - e2) / (2 * I) * E + (e1 + e2) / 2 * O)) := by
    rw [deriv_besselJ_eq_hankel hzs, cos_omega_eq, sin_omega_eq]
    simp only [add_sub_cancel]
    have a1 := norm_deriv_hankelH1 (ν := ν) hzs
    have a2 := norm_deriv_hankelH2 (ν := ν) hzs
    rw [show ((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * ((deriv (hankelH1 ν) z + deriv (hankelH2 ν) z) / 2)
      = (((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * deriv (hankelH1 ν) z +
        ((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * deriv (hankelH2 ν) z) / 2 by ring, a1, a2]
    field_simp
    ring_nf
    rw [I_sq]; ring
  rw [hJ, norm_neg, (trig_comb e1 e2 E O _ _).2]
  refine ((trig_remainder_le k1 k2 b1 b2).2).trans (le_of_eq ?_)
  rw [Real.exp_add]; ring

/-- **DLMF 10.17.10**: in `|ph z| ≤ π − δ`,
`Y_ν′(z) = (2/(πz))^{1/2} (cos ω ∑_{m≤N} (−1)^m b_{2m}/z^{2m} − sin ω ∑_{m≤N} (−1)^m b_{2m+1}/z^{2m+1}
+ O(e^{|ℑz|}|z|^{−2N−2}))`. -/
theorem dlmf_10_17_10 (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (N : ℕ) :
    ∃ C R : ℝ, ∀ z : ℂ, |arg z| ≤ π - δ → R ≤ ‖z‖ →
      ‖((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * deriv (besselY ν) z -
          (Complex.cos (hankelOmega ν z) * evenSum (hankelB ν) (N + 1) z -
            Complex.sin (hankelOmega ν z) * oddSum (hankelB ν) (N + 1) z)‖ ≤
        C * Real.exp |z.im| * ‖z‖ ^ (-((2 * (N + 1) : ℕ) : ℤ)) := by
  obtain ⟨C, R, hC, h⟩ := principal_deriv_bounds ν hδ hδ' N
  refine ⟨Real.exp (π / 2 * |ν.im|) * C, max R 1, fun z hz hR => ?_⟩
  have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hR; linarith [le_max_right R 1]
  have hzs : z ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨by
    rw [abs_le] at hz; linarith [Real.pi_pos, hz.2], hz0⟩
  obtain ⟨b1, b2⟩ := h z hz ((le_max_left _ _).trans hR)
  obtain ⟨k1, k2⟩ := norm_cexp_I_omega_le ν z
  set e1 := cexp (I * hankelOmega ν z)
  set e2 := cexp (-(I * hankelOmega ν z))
  set E := evenSum (hankelB ν) (N + 1) z
  set O := oddSum (hankelB ν) (N + 1) z
  set D1 := hankDNorm1L ν (log z)
  set D2 := hankDNorm2L ν (log z)
  have hY : ((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * deriv (besselY ν) z =
      (e1 * (E + I * O + (D1 - (E + I * O))) + e2 * (E - I * O + (D2 - (E - I * O)))) / 2 := by
    rw [deriv_besselY_eq_hankel hzs]
    simp only [add_sub_cancel]
    have a1 := norm_deriv_hankelH1 (ν := ν) hzs
    have a2 := norm_deriv_hankelH2 (ν := ν) hzs
    rw [show ((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) *
        ((deriv (hankelH1 ν) z - deriv (hankelH2 ν) z) / (2 * I)) =
      (((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * deriv (hankelH1 ν) z -
        ((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * deriv (hankelH2 ν) z) / (2 * I) by ring, a1, a2]
    field_simp
    ring
  rw [hY, cos_omega_eq, sin_omega_eq, (trig_comb e1 e2 E O _ _).1]
  refine ((trig_remainder_le k1 k2 b1 b2).1).trans (le_of_eq ?_)
  rw [Real.exp_add]; ring


theorem hankD1L_eq_norm (ν w : ℂ) :
    hankD1L ν w = I * (((√(2 / π) : ℝ) : ℂ) * cexp (-(w / 2)) * cexp (I * hankelOmega ν (cexp w))) *
      hankDNorm1L ν w := by
  have hc := sqrt_pi_half_mul_sqrt_two_div_pi
  have e1 : cexp (-(w / 2)) * cexp (w / 2) = 1 := by rw [← Complex.exp_add]; simp
  have e2 : cexp (I * hankelOmega ν (cexp w)) * cexp (-(I * hankelOmega ν (cexp w))) = 1 := by
    rw [← Complex.exp_add]; simp
  unfold hankDNorm1L
  field_simp
  calc hankD1L ν w = (((√(π / 2) : ℝ) : ℂ) * ((√(2 / π) : ℝ) : ℂ)) *
        (cexp (-(w / 2)) * cexp (w / 2)) *
        (cexp (I * hankelOmega ν (cexp w)) * cexp (-(I * hankelOmega ν (cexp w)))) *
        hankD1L ν w := by rw [hc, e1, e2]; ring
    _ = _ := by ring

theorem hankD2L_eq_norm (ν w : ℂ) :
    hankD2L ν w = -I * (((√(2 / π) : ℝ) : ℂ) * cexp (-(w / 2)) * cexp (-(I * hankelOmega ν (cexp w)))) *
      hankDNorm2L ν w := by
  have hc := sqrt_pi_half_mul_sqrt_two_div_pi
  have e1 : cexp (-(w / 2)) * cexp (w / 2) = 1 := by rw [← Complex.exp_add]; simp
  have e2 : cexp (-(I * hankelOmega ν (cexp w))) * cexp (I * hankelOmega ν (cexp w)) = 1 := by
    rw [← Complex.exp_add]; simp
  unfold hankDNorm2L
  field_simp
  calc hankD2L ν w = (((√(π / 2) : ℝ) : ℂ) * ((√(2 / π) : ℝ) : ℂ)) *
        (cexp (-(w / 2)) * cexp (w / 2)) *
        (cexp (-(I * hankelOmega ν (cexp w))) * cexp (I * hankelOmega ν (cexp w))) *
        hankD2L ν w := by rw [hc, e1, e2]; ring
    _ = _ := by ring

/-- **DLMF 10.17.11**: in `−π + δ ≤ ph z ≤ 2π − δ` (`z = eʷ`, `H⁽¹⁾_ν′(z) = e^{−w} ∂_w H⁽¹⁾_ν(eʷ)`),
`H⁽¹⁾_ν′(z) = i (2/(πz))^{1/2} e^{iω} (∑_{k≤n} iᵏ b_k(ν)/zᵏ + ρ)`, `|ρ| ≤ C|z|^{−n−1}`. -/
theorem dlmf_10_17_11 (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (n : ℕ) :
    ∃ C R : ℝ, ∀ w : ℂ, -π + δ ≤ w.im → w.im ≤ 2 * π - δ → R ≤ w.re → ∃ ρ : ℂ,
      ‖ρ‖ ≤ C * Real.exp (-((n + 1 : ℕ) * w.re)) ∧
      hankD1L ν w = I * (((√(2 / π) : ℝ) : ℂ) * cexp (-(w / 2)) * cexp (I * hankelOmega ν (cexp w))) *
        (∑ k ∈ Finset.range (n + 1), I ^ k * hankelB ν k * cexp (-(k : ℂ) * w) + ρ) := by
  obtain ⟨C, R, h⟩ := hankelH1_deriv_expansion ν hδ hδ' n
  exact ⟨C, R, fun w h1 h2 h3 => ⟨_, h w h1 h2 h3, by rw [hankD1L_eq_norm]; ring⟩⟩

/-- **DLMF 10.17.12**: in `−2π + δ ≤ ph z ≤ π − δ`,
`H⁽²⁾_ν′(z) = −i (2/(πz))^{1/2} e^{−iω} (∑_{k≤n} (−i)ᵏ b_k(ν)/zᵏ + ρ)`, `|ρ| ≤ C|z|^{−n−1}`. -/
theorem dlmf_10_17_12 (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (n : ℕ) :
    ∃ C R : ℝ, ∀ w : ℂ, -2 * π + δ ≤ w.im → w.im ≤ π - δ → R ≤ w.re → ∃ ρ : ℂ,
      ‖ρ‖ ≤ C * Real.exp (-((n + 1 : ℕ) * w.re)) ∧
      hankD2L ν w = -I * (((√(2 / π) : ℝ) : ℂ) * cexp (-(w / 2)) * cexp (-(I * hankelOmega ν (cexp w)))) *
        (∑ k ∈ Finset.range (n + 1), (-I) ^ k * hankelB ν k * cexp (-(k : ℂ) * w) + ρ) := by
  obtain ⟨C, R, h⟩ := hankelH2_deriv_expansion ν hδ hδ' n
  exact ⟨C, R, fun w h1 h2 h3 => ⟨_, h w h1 h2 h3, by rw [hankD2L_eq_norm]; ring⟩⟩

/-! ### 10.7.8 -/

theorem norm_sin_cos_omega_le (ν : ℂ) (x : ℝ) :
    ‖Complex.sin (hankelOmega ν x)‖ ≤ Real.exp (π / 2 * |ν.im|) ∧
      ‖Complex.cos (hankelOmega ν x)‖ ≤ Real.exp (π / 2 * |ν.im|) := by
  obtain ⟨k1, k2⟩ := norm_cexp_I_omega_le ν x
  simp only [ofReal_im, abs_zero, zero_add] at k1 k2
  rw [sin_omega_eq, cos_omega_eq]
  constructor
  · rw [norm_div, norm_mul, norm_I]; norm_num
    linarith [norm_sub_le (cexp (I * hankelOmega ν x)) (cexp (-(I * hankelOmega ν x)))]
  · rw [norm_div]; norm_num
    linarith [norm_add_le (cexp (I * hankelOmega ν x)) (cexp (-(I * hankelOmega ν x)))]

/-- **DLMF 10.7.8** (deferred from §10.7): as `x → ∞`,
`J_ν(x) = (2/(πx))^{1/2} (cos(x − ½νπ − ¼π) + e^{|ℑν|} o(1))` and
`Y_ν(x) = (2/(πx))^{1/2} (sin(x − ½νπ − ¼π) + e^{|ℑν|} o(1))`. -/
theorem dlmf_10_7_8 (ν : ℂ) :
    Tendsto (fun x : ℝ => ‖((√(π / 2) : ℝ) : ℂ) * (x : ℂ) ^ (1 / 2 : ℂ) * besselJ ν x -
        Complex.cos (hankelOmega ν x)‖ / Real.exp |ν.im|) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => ‖((√(π / 2) : ℝ) : ℂ) * (x : ℂ) ^ (1 / 2 : ℂ) * besselY ν x -
        Complex.sin (hankelOmega ν x)‖ / Real.exp |ν.im|) atTop (𝓝 0) := by
  have hπ := Real.pi_pos
  obtain ⟨CJ, RJ, hJ⟩ := dlmf_10_17_3 ν (δ := π / 2) (by positivity) le_rfl 1
  obtain ⟨CY, RY, hY⟩ := dlmf_10_17_4 ν (δ := π / 2) (by positivity) le_rfl 1
  set K := Real.exp (π / 2 * |ν.im|)
  have hlim : ∀ C : ℝ, Tendsto (fun x : ℝ => (C * x ^ (-(2 : ℝ)) + K * ‖hankelA ν 1‖ * x⁻¹) /
      Real.exp |ν.im|) atTop (𝓝 0) := fun C => by
    have t1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).const_mul C
    have t2 := tendsto_inv_atTop_zero.const_mul (K * ‖hankelA ν 1‖)
    simpa using (t1.add t2).div_const (Real.exp |ν.im|)
  have hE1 : ∀ x : ℝ, 0 < x → evenSum (hankelA ν) 1 x = 1 := fun x _ => by
    simp [evenSum, hankelA_zero]
  have hO1 : ∀ x : ℝ, oddSum (hankelA ν) 1 x = hankelA ν 1 / x := fun x => by simp [oddSum]
  have hx : ∀ x : ℝ, 1 ≤ x → |arg (x : ℂ)| ≤ π - π / 2 ∧ ‖(x : ℂ)‖ = x := fun x hx => by
    rw [arg_ofReal_of_nonneg (by linarith), abs_zero, norm_real, Real.norm_of_nonneg (by linarith)]
    exact ⟨by linarith, rfl⟩
  have hpow : ∀ x : ℝ, 1 ≤ x → ‖(x : ℂ)‖ ^ (-((2 * 1 : ℕ) : ℤ)) = x ^ (-(2 : ℝ)) := fun x hx1 => by
    rw [(hx x hx1).2, ← Real.rpow_intCast]; norm_num
  have hsc := norm_sin_cos_omega_le ν
  constructor
  · refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ (hlim CJ)
    filter_upwards [eventually_ge_atTop (max RJ 1)] with x hxR
    have hx1 : 1 ≤ x := (le_max_right _ _).trans hxR
    have b := hJ x (hx x hx1).1 (by rw [(hx x hx1).2]; exact (le_max_left _ _).trans hxR)
    rw [hE1 x (by linarith), hO1, ofReal_im, abs_zero, Real.exp_zero, mul_one, hpow x hx1] at b
    simp only [mul_one] at b
    apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
    have hs : ‖Complex.sin (hankelOmega ν x) * (hankelA ν 1 / x)‖ ≤ K * ‖hankelA ν 1‖ * x⁻¹ := by
      rw [norm_mul, norm_div, norm_real, Real.norm_of_nonneg (by linarith), div_eq_mul_inv]
      have := (hsc x).1
      exact (mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (by ring)
    calc ‖((√(π / 2) : ℝ) : ℂ) * (x : ℂ) ^ (1 / 2 : ℂ) * besselJ ν x - Complex.cos (hankelOmega ν x)‖
        = ‖(((√(π / 2) : ℝ) : ℂ) * (x : ℂ) ^ (1 / 2 : ℂ) * besselJ ν x -
            (Complex.cos (hankelOmega ν x) - Complex.sin (hankelOmega ν x) * (hankelA ν 1 / x))) -
            Complex.sin (hankelOmega ν x) * (hankelA ν 1 / x)‖ := by ring_nf
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add b hs)
  · refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ (hlim CY)
    filter_upwards [eventually_ge_atTop (max RY 1)] with x hxR
    have hx1 : 1 ≤ x := (le_max_right _ _).trans hxR
    have b := hY x (hx x hx1).1 (by rw [(hx x hx1).2]; exact (le_max_left _ _).trans hxR)
    rw [hE1 x (by linarith), hO1, ofReal_im, abs_zero, Real.exp_zero, mul_one, hpow x hx1] at b
    simp only [mul_one] at b
    apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
    have hs : ‖Complex.cos (hankelOmega ν x) * (hankelA ν 1 / x)‖ ≤ K * ‖hankelA ν 1‖ * x⁻¹ := by
      rw [norm_mul, norm_div, norm_real, Real.norm_of_nonneg (by linarith), div_eq_mul_inv]
      have := (hsc x).2
      exact (mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (by ring)
    calc ‖((√(π / 2) : ℝ) : ℂ) * (x : ℂ) ^ (1 / 2 : ℂ) * besselY ν x - Complex.sin (hankelOmega ν x)‖
        = ‖(((√(π / 2) : ℝ) : ℂ) * (x : ℂ) ^ (1 / 2 : ℂ) * besselY ν x -
            (Complex.sin (hankelOmega ν x) + Complex.cos (hankelOmega ν x) * (hankelA ν 1 / x))) +
            Complex.cos (hankelOmega ν x) * (hankelA ν 1 / x)‖ := by ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add b hs)

end Azurite.DLMF
