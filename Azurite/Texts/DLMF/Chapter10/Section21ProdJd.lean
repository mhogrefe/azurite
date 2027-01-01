/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21ProdJ
public import Azurite.Texts.DLMF.Chapter10.Section21Sigma

@[expose] public section

/-!
# DLMF 10.21.16: `J′_ν(z) = (½z)^{ν−1}/(2Γ(ν)) ∏_{k≥1}(1 − z²/j′_{ν,k}²)` (`ν > 0`)

`D_ν(z) = (ν/2)E_ν(z) − (z²/4)E_{ν+1}(z)` is even and entire with `J′_ν = (½z)^{ν−1}D_ν` on the cut
plane (`deriv_besselJ_eq_D`) and `D_ν(0) = ν/(2Γ(ν+1)) = 1/(2Γ(ν))`. Its zeros are `±j′_{ν,k}`
(reality: `dlmf_10_21_i_real_Jd`), simple since `J″_ν(j′) ≠ 0` (`j′ > ν`). On
`|ζ| = R_N = (N + (ν+1)/2 + 1/4)π`, `√(πζ/2)J′_ν = −cos ω_{ν+1} + O(e^{|ℑζ|}/|ζ|)` (from
`2J′ = J_{ν−1} − J_{ν+1}`), so `|J_ν/J′_ν| ≤ 10` (the lower bound `norm_cos_omega_ge` at `ν + 1`),
and `D′/D = J″/J′ − (ν−1)/ζ = −ν/ζ − (1 − ν²/ζ²)J/J′` is bounded. `φ_ν(R_N) = (N+1)π + o(1)`
separates `j′_{ν,N+1} < R_N < j′_{ν,N+2}`. Then `even_entire_product`.
-/

open Filter Topology Set Complex Finset Metric
open scoped Real

namespace Azurite.DLMF

/-- `D_ν(z) = (ν/2)E_ν(z) − (z²/4)E_{ν+1}(z)`, so that `J′_ν = (½z)^{ν−1}D_ν`. -/
noncomputable def besselJdE (ν : ℝ) (z : ℂ) : ℂ :=
  (ν : ℂ) / 2 * besselE ν z - z ^ 2 / 4 * besselE ((ν + 1 : ℝ) : ℂ) z

section D

variable (ν : ℝ)

theorem differentiable_besselJdE : Differentiable ℂ (besselJdE ν) := by
  have h0 := differentiable_besselE ν
  have h1 := differentiable_besselE (ν + 1)
  unfold besselJdE; fun_prop

theorem besselJdE_neg (z : ℂ) : besselJdE ν (-z) = besselJdE ν z := by
  simp only [besselJdE, besselE_neg, neg_sq]

theorem besselJdE_zero (hν : 0 < ν) : besselJdE ν 0 = ((1 / (2 * Real.Gamma ν)) : ℝ) := by
  rw [besselJdE, besselE_zero', show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Real.Gamma_add_one hν.ne']
  have hG := (Real.Gamma_pos_of_pos hν).ne'
  have hν0 : (ν : ℂ) ≠ 0 := ofReal_ne_zero.2 hν.ne'
  have hG' : ((Real.Gamma ν : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hG
  push_cast
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul, sub_zero]
  field_simp

theorem besselJdE_zero_ne (hν : 0 < ν) : besselJdE ν 0 ≠ 0 := by
  rw [besselJdE_zero ν hν, ofReal_ne_zero]
  exact one_div_ne_zero (mul_ne_zero two_ne_zero (Real.Gamma_pos_of_pos hν).ne')

theorem qser1_besselC_eq (z : ℂ) :
    qser1 (besselC (ν : ℂ)) z = -(z / 2) * besselE ((ν + 1 : ℝ) : ℂ) z := by
  have h1 := (besselC_entire (ν : ℂ)).hasDerivAt_qser z
  rw [← besselE_eq_qser] at h1
  exact h1.unique (hasDerivAt_besselE ν z)

/-- `J′_ν(z) = (½z)^{ν−1}D_ν(z)` on the cut plane. -/
theorem deriv_besselJ_eq_D {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselJ ν) z = (1 / 2 * z) ^ ((ν : ℂ) - 1) * besselJdE ν z := by
  have hz0 := slitPlane_ne_zero hz
  rw [deriv_besselJ _ hz, besselJ1, qser1_besselC_eq, half_cpow_sub_one hz0, besselJdE]
  field_simp
  ring

end D

/-! ### The zeros of `D_ν` -/

section zeros

variable {ν : ℝ}

theorem besselJdE_besselJdZero (hν : 0 < ν) {m : ℕ} (hm : 1 ≤ m) :
    besselJdE ν (besselJdZero ν m) = 0 := by
  obtain ⟨hpos, hJ⟩ := (dlmf_10_21_i_Jd hν).1 m hm
  rw [deriv_besselJ_eq_D ν (ofReal_mem_slitPlane_pos hpos)] at hJ
  exact (mul_eq_zero.1 hJ).resolve_left (half_cpow_ne_zero (ofReal_ne_zero.2 hpos.ne') _)

theorem besselJdE_eq_zero (hν : 0 < ν) {z : ℂ} (h : besselJdE ν z = 0) :
    ∃ k : ℕ, z = besselJdZero ν (k + 1) ∨ z = -(besselJdZero ν (k + 1) : ℂ) := by
  have hz0 : z ≠ 0 := fun h0 => besselJdE_zero_ne ν hν (h0 ▸ h)
  -- positive real zeros
  have hposz : ∀ x : ℝ, 0 < x → besselJdE ν x = 0 → ∃ m, 1 ≤ m ∧ x = besselJdZero ν m := by
    intro x hx hD
    have hJ : deriv (besselJ ν) x = 0 := by
      rw [deriv_besselJ_eq_D ν (ofReal_mem_slitPlane_pos hx), hD, mul_zero]
    exact (dlmf_10_21_i_Jd hν).2.2.1 x hx hJ
  by_cases hs : z ∈ slitPlane
  · have hJ : deriv (besselJ ν) z = 0 := by rw [deriv_besselJ_eq_D ν hs, h, mul_zero]
    have him := dlmf_10_21_i_real_Jd hν.le hs hJ
    obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = x := ⟨z.re, Complex.ext (by simp) (by simp [him])⟩
    have hx : 0 < x := by simpa [mem_slitPlane_iff] using hs
    obtain ⟨m, hm, hmz⟩ := hposz x hx h
    exact ⟨m - 1, Or.inl (by rw [show m - 1 + 1 = m by omega, ← hmz])⟩
  · rw [mem_slitPlane_iff] at hs
    push Not at hs
    obtain ⟨hre, him0⟩ := hs
    obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = x := ⟨z.re, Complex.ext (by simp) (by simp [him0])⟩
    have hx : x < 0 := by
      have : x ≤ 0 := by simpa using hre
      rcases this.lt_or_eq with h' | h'
      · exact h'
      · exact absurd (by rw [h', ofReal_zero]) hz0
    have hD : besselJdE ν ((-x : ℝ) : ℂ) = 0 := by rw [ofReal_neg, besselJdE_neg, h]
    obtain ⟨m, hm, hmz⟩ := hposz (-x) (by linarith) hD
    refine ⟨m - 1, Or.inr ?_⟩
    rw [show m - 1 + 1 = m by omega, ← hmz]; push_cast; ring

theorem deriv_besselJdE_besselJdZero_ne (hν : 0 < ν) {m : ℕ} (hm : 1 ≤ m) :
    deriv (besselJdE ν) (besselJdZero ν m) ≠ 0 := by
  obtain ⟨hpos, hJ⟩ := (dlmf_10_21_i_Jd hν).1 m hm
  have hνj : ν < besselJdZero ν m := by
    have := (dlmf_10_21_i_Jd hν).2.2.2
    have h1 : besselJdZero ν 1 ≤ besselJdZero ν m := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact (dlmf_10_21_i_Jd hν).2.1.monotone (Nat.zero_le k)
    linarith
  set j := besselJdZero ν m
  have hs : (j : ℂ) ∈ slitPlane := ofReal_mem_slitPlane_pos hpos
  have hj0 : (j : ℂ) ≠ 0 := ofReal_ne_zero.2 hpos.ne'
  have hD0 := besselJdE_besselJdZero hν hm
  intro hd
  -- `J″_ν(j) = 0`, contradiction
  have hc := hasDerivAt_half_cpow ((ν : ℂ) - 1) hs
  have hev : deriv (besselJ ν) =ᶠ[𝓝 (j : ℂ)]
      fun w => (1 / 2 * w) ^ ((ν : ℂ) - 1) * besselJdE ν w :=
    Filter.eventually_of_mem (isOpen_slitPlane.mem_nhds hs) fun w hw => deriv_besselJ_eq_D ν hw
  have h2 : deriv (deriv (besselJ ν)) j = 0 := by
    have hp : HasDerivAt (fun w => (1 / 2 * w) ^ ((ν : ℂ) - 1) * besselJdE ν w) _ (j : ℂ) :=
      hc.mul (differentiable_besselJdE ν j).hasDerivAt
    rw [hev.deriv_eq, hp.deriv, hD0, hd]
    ring
  have h0 : deriv (cylinderC 1 0 ν) j = 0 := by
    rw [show cylinderC 1 0 (ν : ℂ) = besselJ ν from funext fun w => (cylinderC_besselJ _ w).symm]
    exact hJ
  have hne : (j : ℂ) ^ 2 ≠ (ν : ℂ) ^ 2 := by
    rw [← ofReal_pow, ← ofReal_pow, Ne, ofReal_inj]
    intro h'
    have := (pow_left_inj₀ hpos.le (by linarith) two_ne_zero).1 h'
    linarith
  have := cylinderC_deriv2_ne_zero (Or.inl one_ne_zero) (ν : ℂ) hs hne h0
  rw [show cylinderC 1 0 (ν : ℂ) = besselJ ν from funext fun w => (cylinderC_besselJ _ w).symm]
    at this
  exact this h2

end zeros

/-! ### The bound on the circles -/

section circles

variable {ν : ℝ}

theorem deriv_neg_of_even {D : ℂ → ℂ} (hD : Differentiable ℂ D) (heven : ∀ z, D (-z) = D z)
    (c : ℂ) : deriv D (-c) = -deriv D c := by
  have h1 : HasDerivAt (fun w => D (-w)) (deriv D (-c) * (-1)) c :=
    (hD (-c)).hasDerivAt.comp c (hasDerivAt_neg c)
  rw [funext heven] at h1
  rw [h1.deriv]; ring

theorem two_deriv_besselJ {z : ℂ} (hz : z ∈ slitPlane) :
    2 * deriv (besselJ ν) z = besselJ ((ν - 1 : ℝ) : ℂ) z - besselJ ((ν + 1 : ℝ) : ℂ) z := by
  have h := (dlmf_10_6_1 1 0 (ν : ℂ) hz).2
  simp only [← cylinderC_besselJ] at h
  rw [show cylinderC 1 0 (ν : ℂ) = besselJ ν from funext fun w => (cylinderC_besselJ _ w).symm] at h
  push_cast; rw [h]

/-- `|J_ν/J′_ν| ≤ 10` on the right half of `|ζ| = (n + (ν+1)/2 + 1/4)π`, `n` large. -/
theorem besselJd_ratio_bound (hν : 0 < ν) : ∃ M₀ : ℕ, ∀ n : ℕ, M₀ ≤ n → ∀ ζ : ℂ,
    ‖ζ‖ = (n + (ν + 1) / 2 + 1 / 4) * π → 0 ≤ ζ.re →
      deriv (besselJ ν) ζ ≠ 0 ∧ ‖besselJ ν ζ / deriv (besselJ ν) ζ‖ ≤ 10 := by
  obtain ⟨C1, R1, hC1, hR1, h1⟩ := besselJ_cos_asymp (ν - 1)
  obtain ⟨C2, R2, hC2, hR2, h2⟩ := besselJ_cos_asymp ν
  obtain ⟨C3, R3, hC3, hR3, h3⟩ := besselJ_cos_asymp (ν + 1)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt
    (max (max (max R1 R2) R3) (max 2 (max (5 * (C1 + C3)) C2)) / π)
  refine ⟨M₀, fun n hn ζ hζ hre => ?_⟩
  set R := (n + (ν + 1) / 2 + 1 / 4) * π
  have hπ := Real.pi_pos
  have hRbig : max (max (max R1 R2) R3) (max 2 (max (5 * (C1 + C3)) C2)) ≤ R := by
    have : (M₀ : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_lt_iff₀ hπ] at hM₀
    have : (M₀ : ℝ) * π ≤ R := by simp only [R]; nlinarith
    linarith
  have hall := hRbig
  simp only [max_le_iff] at hall
  obtain ⟨⟨⟨hR1', hR2'⟩, hR3'⟩, hR2, hC13, hC2R⟩ := hall
  have hRpos : 0 < R := by linarith
  have hE := Real.exp_pos |ζ.im|
  have hζ0 : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζ; linarith
  have hs : ζ ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    rcases hre.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr fun him => hζ0 (Complex.ext (by rw [zero_re]; linarith) (by rw [zero_im]; exact him))
  set s := ((√(π / 2) : ℝ) : ℂ) * ζ ^ (1 / 2 : ℂ)
  have hsne : s ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne')
    (by rw [Ne, cpow_eq_zero_iff]; push Not; intro h; exact absurd h hζ0)
  have b1 := h1 ζ hre (hζ ▸ hR1')
  have b2 := h2 ζ hre (hζ ▸ hR2')
  have b3 := h3 ζ hre (hζ ▸ hR3')
  rw [hζ] at b1 b2 b3
  have hω : hankelOmega ((ν - 1 : ℝ) : ℂ) ζ = hankelOmega ((ν + 1 : ℝ) : ℂ) ζ + π := by
    simp only [hankelOmega]; push_cast; ring
  rw [hω, Complex.cos_add_pi] at b1
  have hcos := norm_cos_omega_ge (ν + 1) n (by push_cast; exact hR2) (by push_cast; rw [hζ])
    hre
  have hcos2 := (norm_sin_cos_omega_le_exp ν ζ).2
  -- `sJ′ = −cos ω_{ν+1} + O(e^{|y|}/R)`
  have hJd : s * deriv (besselJ ν) ζ =
      (s * besselJ ((ν - 1 : ℝ) : ℂ) ζ - s * besselJ ((ν + 1 : ℝ) : ℂ) ζ) / 2 := by
    rw [← mul_sub, ← two_deriv_besselJ hs]; ring
  have err : ‖s * deriv (besselJ ν) ζ - -Complex.cos (hankelOmega ((ν + 1 : ℝ) : ℂ) ζ)‖ ≤
      (C1 + C3) * Real.exp |ζ.im| / (2 * R) := by
    rw [hJd]
    have e : (s * besselJ ((ν - 1 : ℝ) : ℂ) ζ - s * besselJ ((ν + 1 : ℝ) : ℂ) ζ) / 2 -
        -Complex.cos (hankelOmega ((ν + 1 : ℝ) : ℂ) ζ) =
        ((s * besselJ ((ν - 1 : ℝ) : ℂ) ζ - -Complex.cos (hankelOmega ((ν + 1 : ℝ) : ℂ) ζ)) -
          (s * besselJ ((ν + 1 : ℝ) : ℂ) ζ - Complex.cos (hankelOmega ((ν + 1 : ℝ) : ℂ) ζ))) / 2 := by
      ring
    rw [e, norm_div, Complex.norm_two]
    have hsub := norm_sub_le (s * besselJ ((ν - 1 : ℝ) : ℂ) ζ - -Complex.cos (hankelOmega ((ν + 1 : ℝ) : ℂ) ζ))
      (s * besselJ ((ν + 1 : ℝ) : ℂ) ζ - Complex.cos (hankelOmega ((ν + 1 : ℝ) : ℂ) ζ))
    have hA := mul_le_mul_of_nonneg_right b1 hRpos.le
    have hB := mul_le_mul_of_nonneg_right b3 hRpos.le
    rw [div_mul_cancel₀ _ hRpos.ne'] at hA hB
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [norm_nonneg (s * besselJ ((ν - 1 : ℝ) : ℂ) ζ - -Complex.cos (hankelOmega ((ν + 1 : ℝ) : ℂ) ζ)),
      norm_nonneg (s * besselJ ((ν + 1 : ℝ) : ℂ) ζ - Complex.cos (hankelOmega ((ν + 1 : ℝ) : ℂ) ζ))]
  have e1 : (C1 + C3) * Real.exp |ζ.im| / (2 * R) ≤ Real.exp |ζ.im| / 5 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have e2 : C2 * Real.exp |ζ.im| / R ≤ Real.exp |ζ.im| := by
    rw [div_le_iff₀ hRpos]; nlinarith
  have lo : Real.exp |ζ.im| / 5 ≤ ‖s * deriv (besselJ ν) ζ‖ := by
    have := norm_sub_norm_le (-Complex.cos (hankelOmega ((ν + 1 : ℝ) : ℂ) ζ))
      (s * deriv (besselJ ν) ζ)
    rw [norm_sub_rev, norm_neg] at this
    have hc : 2 / 5 * Real.exp |ζ.im| ≤ ‖Complex.cos (hankelOmega ((ν + 1 : ℝ) : ℂ) ζ)‖ := by
      simpa using hcos
    linarith
  have up : ‖s * besselJ ν ζ‖ ≤ 2 * Real.exp |ζ.im| := by
    have := norm_sub_norm_le (s * besselJ ν ζ) (Complex.cos (hankelOmega ν ζ))
    linarith
  have hJd0 : deriv (besselJ ν) ζ ≠ 0 := by
    intro h; rw [h, mul_zero, norm_zero] at lo; linarith
  refine ⟨hJd0, ?_⟩
  rw [show besselJ ν ζ / deriv (besselJ ν) ζ = (s * besselJ ν ζ) / (s * deriv (besselJ ν) ζ) by
    rw [mul_div_mul_left _ _ hsne], norm_div, div_le_iff₀ (by linarith)]
  linarith

/-- `D′/D = −ν/ζ − (1 − ν²/ζ²)J_ν/J′_ν` on the cut plane where `J′_ν ≠ 0`. -/
theorem logDeriv_besselJdE_eq {ζ : ℂ} (hs : ζ ∈ slitPlane) (hJd : deriv (besselJ ν) ζ ≠ 0) :
    deriv (besselJdE ν) ζ / besselJdE ν ζ =
      -(ν / ζ) - (1 - (ν : ℂ) ^ 2 / ζ ^ 2) * (besselJ ν ζ / deriv (besselJ ν) ζ) := by
  have hζ0 := slitPlane_ne_zero hs
  have hc0 : (1 / 2 * ζ) ^ ((ν : ℂ) - 1) ≠ 0 := half_cpow_ne_zero hζ0 _
  have hJ1 := deriv_besselJ_eq_D ν hs
  have hD0 : besselJdE ν ζ ≠ 0 := fun h => hJd (by rw [hJ1, h, mul_zero])
  have hcd := hasDerivAt_half_cpow ((ν : ℂ) - 1) hs
  rw [half_cpow_sub_one hζ0] at hcd
  have hev : deriv (besselJ ν) =ᶠ[𝓝 ζ] fun w => (1 / 2 * w) ^ ((ν : ℂ) - 1) * besselJdE ν w :=
    Filter.eventually_of_mem (isOpen_slitPlane.mem_nhds hs) fun w hw => deriv_besselJ_eq_D ν hw
  have hp : HasDerivAt (fun w => (1 / 2 * w) ^ ((ν : ℂ) - 1) * besselJdE ν w) _ ζ :=
    hcd.mul (differentiable_besselJdE ν ζ).hasDerivAt
  have hJ2 := hev.deriv_eq.trans hp.deriv
  have hode := (isODESolution_besselJ (ν : ℂ)).2 ζ hs
  rw [hJ2, hJ1] at hode
  rw [hJ1]
  generalize (1 / 2 * ζ) ^ ((ν : ℂ) - 1) = c at hc0 hode ⊢
  field_simp
  field_simp at hode
  linear_combination hode

/-- `|D′/D|` is bounded on the circles `|ζ| = (n + (ν+1)/2 + 1/4)π`, `n` large. -/
theorem besselJdE_logDeriv_bound (hν : 0 < ν) : ∃ M₀ : ℕ, ∀ n : ℕ, M₀ ≤ n → ∀ ζ : ℂ,
    ‖ζ‖ = (n + (ν + 1) / 2 + 1 / 4) * π →
      besselJdE ν ζ ≠ 0 ∧ ‖deriv (besselJdE ν) ζ / besselJdE ν ζ‖ ≤ ν + 10 * (1 + ν ^ 2) := by
  obtain ⟨M₀, h⟩ := besselJd_ratio_bound hν
  refine ⟨M₀ + 1, fun n hn => ?_⟩
  have hR1 : 1 ≤ (n + (ν + 1) / 2 + 1 / 4) * π := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith [Real.pi_gt_three]
  have right : ∀ ζ : ℂ, ‖ζ‖ = (n + (ν + 1) / 2 + 1 / 4) * π → 0 ≤ ζ.re →
      besselJdE ν ζ ≠ 0 ∧ ‖deriv (besselJdE ν) ζ / besselJdE ν ζ‖ ≤ ν + 10 * (1 + ν ^ 2) := by
    intro ζ hζ hre
    have hζ0 : ζ ≠ 0 := fun h' => by rw [h', norm_zero] at hζ; linarith
    have hs : ζ ∈ slitPlane := by
      rw [mem_slitPlane_iff]
      rcases hre.lt_or_eq with h' | h'
      · exact Or.inl h'
      · exact Or.inr fun him => hζ0 (Complex.ext (by rw [zero_re]; linarith) (by rw [zero_im]; exact him))
    obtain ⟨hJd, hb⟩ := h n (by omega) ζ hζ hre
    have hD0 : besselJdE ν ζ ≠ 0 := fun h' => hJd (by rw [deriv_besselJ_eq_D ν hs, h', mul_zero])
    refine ⟨hD0, ?_⟩
    rw [logDeriv_besselJdE_eq hs hJd]
    set R := (n + (ν + 1) / 2 + 1 / 4) * π
    have hRpos : 0 < R := by linarith
    have h1 : ‖-((ν : ℂ) / ζ)‖ ≤ ν := by
      rw [norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg hν.le, hζ, div_le_iff₀ hRpos]
      nlinarith
    have h2 : ‖1 - (ν : ℂ) ^ 2 / ζ ^ 2‖ ≤ 1 + ν ^ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_real, hζ, Real.norm_eq_abs, sq_abs]
      have : ν ^ 2 / R ^ 2 ≤ ν ^ 2 := div_le_self (sq_nonneg _) (one_le_pow₀ hR1)
      linarith
    calc ‖-((ν : ℂ) / ζ) - (1 - (ν : ℂ) ^ 2 / ζ ^ 2) * (besselJ ν ζ / deriv (besselJ ν) ζ)‖
        ≤ ‖-((ν : ℂ) / ζ)‖ + ‖1 - (ν : ℂ) ^ 2 / ζ ^ 2‖ * ‖besselJ ν ζ / deriv (besselJ ν) ζ‖ := by
          refine (norm_sub_le _ _).trans ?_; rw [norm_mul]
      _ ≤ ν + (1 + ν ^ 2) * 10 := by
          gcongr
      _ = ν + 10 * (1 + ν ^ 2) := by ring
  intro ζ hζ
  rcases le_or_gt 0 ζ.re with hre | hre
  · exact right ζ hζ hre
  · obtain ⟨hD, hb⟩ := right (-ζ) (by rw [norm_neg, hζ]) (by simp; linarith)
    rw [besselJdE_neg] at hD hb
    rw [deriv_neg_of_even (differentiable_besselJdE ν) (besselJdE_neg ν), neg_div, norm_neg] at hb
    exact ⟨hD, hb⟩

/-- The circles separate `j′_{ν,N+1} < R_N < j′_{ν,N+2}` eventually. -/
theorem besselJdZero_lt_circle (hν : 0 < ν) : ∀ᶠ N : ℕ in atTop,
    besselJdZero ν (N + 1) < (N + (ν + 1) / 2 + 1 / 4) * π ∧
      (N + (ν + 1) / 2 + 1 / 4) * π < besselJdZero ν (N + 2) := by
  set x : ℕ → ℝ := fun N => (N + (ν + 1) / 2 + 1 / 4) * π
  have hπ := Real.pi_pos
  have hx : Tendsto x atTop atTop := by
    refine Tendsto.atTop_mul_const hπ ?_
    exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop)
  have hφ := (besselPhiD_expansion hν.le).1.comp hx
  rw [besselPhiC_eq hν.le] at hφ
  have hφ' : Tendsto (fun N => besselPhiD ν (x N) - (N + 1 : ℕ) * π) atTop (𝓝 0) := by
    have := hφ.add_const ((ν / 2 - 1 / 4) * π)
    rw [neg_add_cancel] at this
    refine this.congr fun N => ?_
    simp only [Function.comp, x]; push_cast; ring
  filter_upwards [hφ'.eventually (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < π / 2)),
    hx.eventually (eventually_gt_atTop ν)] with N hN hxN
  rw [Real.dist_eq, sub_zero, abs_lt] at hN
  have ha1 : SigmaAdm ν ((N + 1 : ℕ) - 1 : ℝ) := Or.inl ⟨hν, by push_cast; linarith⟩
  have ha2 : SigmaAdm ν ((N + 2 : ℕ) - 1 : ℝ) := Or.inl ⟨hν, by push_cast; linarith⟩
  obtain ⟨hj1, hj1φ⟩ := besselSigma_spec ha1
  obtain ⟨hj2, hj2φ⟩ := besselSigma_spec ha2
  have hm := strictMonoOn_besselPhiD hν.le
  constructor
  · refine (hm.lt_iff_lt (mem_Ioi.2 hj1) (mem_Ioi.2 hxN)).1 ?_
    show besselPhiD ν (besselSigma ν ((N + 1 : ℕ) - 1)) < besselPhiD ν (x N)
    rw [hj1φ]; push_cast at hN ⊢; linarith
  · refine (hm.lt_iff_lt (mem_Ioi.2 hxN) (mem_Ioi.2 hj2)).1 ?_
    show besselPhiD ν (x N) < besselPhiD ν (besselSigma ν ((N + 2 : ℕ) - 1))
    rw [hj2φ]; push_cast at hN ⊢; linarith

end circles

/-! ### 10.21.16 -/

/-- **DLMF 10.21.16**: for `ν > 0` and `z` in the cut plane,
`J′_ν(z) = (½z)^{ν−1}/(2Γ(ν)) ∏_{k=1}^∞ (1 − z²/j′_{ν,k}²)` (partial products converge). -/
theorem dlmf_10_21_16 {ν : ℝ} (hν : 0 < ν) {z : ℂ} (hz : z ∈ slitPlane) :
    Tendsto (fun N => (1 / 2 * z) ^ ((ν : ℂ) - 1) / (2 * ((Real.Gamma ν : ℝ) : ℂ)) *
      ∏ k ∈ range N, (1 - z ^ 2 / (besselJdZero ν (k + 1) : ℂ) ^ 2)) atTop
      (𝓝 (deriv (besselJ ν) z)) := by
  obtain ⟨M₀, hM₀⟩ := besselJdE_logDeriv_bound hν
  have hpos : ∀ k, 0 < besselJdZero ν (k + 1) := fun k =>
    ((dlmf_10_21_i_Jd hν).1 (k + 1) (by omega)).1
  set R : ℕ → ℝ := fun N => (N + (ν + 1) / 2 + 1 / 4) * π
  have hRinf : Tendsto R atTop atTop := by
    refine Tendsto.atTop_mul_const Real.pi_pos ?_
    exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop)
  have hR : ∀ᶠ N in atTop, besselJdZero ν (N + 1) < R N ∧ R N < besselJdZero ν (N + 1 + 1) ∧
      ∀ ζ : ℂ, ‖ζ‖ = R N → ‖deriv (besselJdE ν) ζ / besselJdE ν ζ‖ ≤ ν + 10 * (1 + ν ^ 2) := by
    filter_upwards [besselJdZero_lt_circle hν, eventually_ge_atTop M₀] with N h1 h2
    exact ⟨h1.1, h1.2, fun ζ hζ => (hM₀ N h2 ζ hζ).2⟩
  have h := even_entire_product (differentiable_besselJdE ν) (besselJdE_neg ν)
    (besselJdE_zero_ne ν hν) hpos (dlmf_10_21_i_Jd hν).2.1
    (fun k => besselJdE_besselJdZero hν (by omega)) (fun w hw => besselJdE_eq_zero hν hw)
    (fun k => deriv_besselJdE_besselJdZero_ne hν (by omega)) hR hRinf z
  have h2 := h.const_mul ((1 / 2 * z) ^ ((ν : ℂ) - 1))
  rw [← deriv_besselJ_eq_D ν hz] at h2
  refine h2.congr fun N => ?_
  rw [besselJdE_zero ν hν]
  push_cast
  ring

end Azurite.DLMF
