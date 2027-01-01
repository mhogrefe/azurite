/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter11.Section11Large

@[expose] public section

/-!
# DLMF 11.11.8, 11.11.10, 11.11.14: the expansions of `𝐀_{±ν}(λν)` in sectors

* `dlmf_11_11_8`, `dlmf_11_11_10`: remainder after `m` terms `O(ν^{−2m−1})`, `m ≥ 0`, `|ν| ≥ 1`; the coefficients are `angAk` (11.11.9). `dlmf_11_11_14`.

**The sector of 11.11.8.** For `λ ≥ 1` it is `|ph ν| ≤ π − δ`, as on the page. For `0 < λ < 1` the page's claim is wrong: `J_ν(λν)/sin(πν)`, a part of `𝐀_ν(λν)`, is
exponentially large when `π|sin(ph ν)| < μ cos(ph ν)`, `μ` of 11.11.12 (e.g. `λ = 0.3`, `ph ν = 170°`, `|ν| = 60`: the ratio of both sides is `6·10¹⁰`). The expansion holds in
`|ph ν| ≤ Θ` if `μ cos Θ < π sin Θ` (`dlmf_11_11_8`), in particular for `|ph ν| ≤ ½π`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate Nat

namespace Azurite.DLMF

/-! ### Extension to a sector -/

/-- One step of the interpolation for an entire function of exponential growth in `ν = e^L`, towards negative `ℑL`. -/
theorem IsLogExp.extend_neg {h : ℂ → ℂ} {c : ℕ → ℂ} {ξ a b Y : ℝ} (hξ : 0 < ξ) (hd : Differentiable ℂ h) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg : ∀ L : ℂ, 0 ≤ L.re → |L.im| ≤ Y → ‖h L‖ ≤ A * Real.exp (B * Real.exp L.re)) (ha0 : 0 ≤ a) (hba : b < a + π / 2) (hbY : b ≤ Y)
    (H : IsLogExp h c ξ (-a) 0) {K M : ℝ} (hM : 0 ≤ M) (hK : ∀ L : ℂ, 0 ≤ L.re → L.im = -b → ‖h L‖ ≤ K * Real.exp (M * L.re)) {a' : ℝ} (ha' : a' < b) : IsLogExp h c ξ (-a') 0 := by
  by_cases h1 : a' ≤ a
  · exact H.mono (by linarith) le_rfl
  push Not at h1
  have h2 := IsLogExp.extend (U := univ) (a := -a) (b := -b) (b' := -a') (K := K) (M := M) hξ (fun e => by linarith [neg_injective e]) (by
      rw [show -b - -a = -(b - a) by ring, abs_neg, abs_of_pos (by linarith)]; linarith) hd.differentiableOn (fun _ _ _ _ => mem_univ _) hA hB
    (fun L h0 h3 h4 => hg L h0 (by
      rw [min_eq_right (by linarith)] at h3; rw [max_eq_left (by linarith)] at h4
      rw [abs_le]; constructor <;> linarith)) (H.mono le_rfl (by linarith)) hM hK
    ⟨(a' - a) / (b - a), div_nonneg (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith), by
      have : b - a ≠ 0 := by linarith
      field_simp; ring⟩
  rw [min_eq_right (by linarith), max_eq_left (by linarith)] at h2
  exact h2.union H

theorem IsLogExp.conj_symm {h : ℂ → ℂ} {c : ℕ → ℂ} {ξ a : ℝ} (hc : ∀ L, h (conj L) = conj (h L)) (hcr : ∀ k, conj (c k) = c k) (H : IsLogExp h c ξ (-a) 0) :
    IsLogExp h c ξ (-a) a := by
  by_cases ha : 0 ≤ a
  swap
  · intro n
    obtain ⟨C, hC, -⟩ := H n
    exact ⟨C, hC, fun L _ h1 h2 => absurd (h1.trans h2) (by linarith)⟩
  refine H.union fun n => ?_
  obtain ⟨C, hC, b⟩ := H n
  refine ⟨C, hC, fun L h0 h1 h2 => ?_⟩
  have h3 := b (conj L) (by simpa using h0) (by simpa using h2) (by simpa using h1)
  rw [conj_re] at h3
  refine le_trans (le_of_eq ?_) h3
  rw [← Complex.norm_conj, map_sub, map_sum, hc]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, hcr, ← Complex.exp_conj, map_mul, map_neg, conj_ofReal]

/-! ### The functions -/

/-- The coefficients of `ν^{−j}`: `(1/π)f_{j−1}(0)s^j`. -/
noncomputable def angCoeff (s l : ℝ) : ℕ → ℂ
  | 0 => 0
  | j + 1 => 1 / π * (MvPolynomial.eval (angPt l 0) (angf j) * s ^ (j + 1))

theorem eval_angf_conj (l : ℝ) (j : ℕ) : ∀ t : ℝ, angWp l t ≠ 0 → conj (MvPolynomial.eval (angPt l t) (angf j)) = MvPolynomial.eval (angPt l t) (angf j) := by
  have hW : ∀ t : ℝ, conj (angWp l t) = angWp l t := fun t => by rw [angWp, map_add, map_one, map_mul, conj_ofReal, ← ofReal_cosh, conj_ofReal]
  induction j with
  | zero => intro t _; rw [angf, MvPolynomial.eval_X]; change conj (angWp l t)⁻¹ = (angWp l t)⁻¹; rw [map_inv₀, hW]
  | succ j ih =>
    intro t h
    have d1 := (hasDerivAt_eval_angPt h (angf j)).comp_ofReal
    have d2 := (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t d1
    have hev : ∀ᶠ s : ℝ in 𝓝 t, angWp l s ≠ 0 := (continuous_ofReal.tendsto t).eventually (eventually_angWp_ne h)
    have h3 := d2.unique (d1.congr_of_eventuallyEq (hev.mono fun s hs => ih s hs))
    have h3 : conj (angWp l t * MvPolynomial.eval (angPt l t) (angDelta (angf j))) = angWp l t * MvPolynomial.eval (angPt l t) (angDelta (angf j)) := h3
    rw [map_mul, hW] at h3
    exact mul_left_cancel₀ h h3

theorem conj_angCoeff {s l : ℝ} (hl : 1 + l ≠ 0) (k : ℕ) : conj (angCoeff s l k) = angCoeff s l k := by
  cases k with
  | zero => simp [angCoeff]
  | succ j =>
    have h := eval_angf_conj l j 0 (by simp only [angWp, ofReal_zero, Complex.cosh_zero, mul_one]; exact_mod_cast hl)
    rw [ofReal_zero] at h
    simp only [angCoeff, map_mul, map_div₀, map_one, map_pow, conj_ofReal, h]

/-- `𝐀_{sν}(λν)` with `ν = e^L`. -/
noncomputable def angH (s lam : ℝ) (L : ℂ) : ℂ := angerAL (s * cexp L) (L + (Real.log lam : ℝ))

theorem differentiable_angH (s lam : ℝ) : Differentiable ℂ (angH s lam) := differentiable_angerAL (by fun_prop) (by fun_prop)

theorem angH_conj (s lam : ℝ) (L : ℂ) : angH s lam (conj L) = conj (angH s lam L) := by
  rw [angH, angH, ← angerAL_conj]; congr 1
  · rw [map_mul, conj_ofReal, Complex.exp_conj]
  · rw [map_add, conj_ofReal]

theorem exists_angH_growth {s lam : ℝ} (hs : |s| = 1) (hlam : 0 < lam) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ L : ℂ, 0 ≤ L.re → |L.im| ≤ π →
    ‖angH s lam L‖ ≤ A * Real.exp (B * Real.exp L.re) := by
  obtain ⟨A, B, hA, hB, h⟩ := exists_angerAL_growth hlam hlam.le Real.pi_pos.le
  refine ⟨A, B, hA, hB, fun L h0 h1 => ?_⟩
  have hn : ‖(s * cexp L : ℂ)‖ = Real.exp L.re := by rw [norm_mul, norm_real, Real.norm_eq_abs, hs, one_mul, Complex.norm_exp]
  have hr : Real.exp (L + (Real.log lam : ℝ) : ℂ).re = lam * Real.exp L.re := by rw [add_re, ofReal_re, Real.exp_add, Real.exp_log hlam, mul_comm]
  exact h (s * cexp L) (L + (Real.log lam : ℝ)) (Real.exp L.re) (Real.one_le_exp h0) hn.le hr.ge hr.le (by simpa using h1)

/-- The expansion for real `ν`. -/
theorem angH_real {s lam c : ℝ} (hs : s * s = 1) (hlam : 0 < lam) (hc : 0 < c) (h1 : ∀ x : ℝ, 0 ≤ x → c * Real.cosh x ≤ s * (1 + s * lam * Real.cosh x))
    (h2 : ∀ x : ℝ, 0 ≤ x → c * x ≤ s * (x + s * lam * Real.sinh x)) : IsLogExp (angH s lam) (angCoeff s (s * lam)) 1 0 0 := by
  have hπ := Real.pi_pos
  have hsc : (s : ℂ) * s = 1 := by exact_mod_cast hs
  have hs0 : (s : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one hsc
  have hs1 : |s| = 1 := by
    have : |s| * |s| = 1 := by rw [← abs_mul, hs, abs_one]
    nlinarith [abs_nonneg s]
  intro n
  obtain ⟨C, hC, h⟩ := exists_anger_real_expansion hs hc h1 h2 n
  refine ⟨C + ‖angCoeff s (s * lam) n‖, by positivity, fun L h0 h3 h4 => ?_⟩
  have hL : L = (L.re : ℂ) := Complex.ext (by simp) (by simpa using le_antisymm h4 h3)
  set ν := Real.exp L.re with hν
  have hν0 : 0 < ν := Real.exp_pos _
  have hν1 : 1 ≤ ν := Real.one_le_exp h0
  have hνc : (ν : ℂ) ≠ 0 := ofReal_ne_zero.2 hν0.ne'
  have eL : cexp L = ν := by rw [hν, ofReal_exp, ← hL]
  -- the integral
  have hI : angH s lam L = 1 / π * ∫ x in Ioi (0 : ℝ), angerInt (s * ν) (((s * lam : ℝ) : ℂ) * s * ν) x := by
    have hπc : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
    obtain ⟨G, hG⟩ := exists_angerPrim (s * cexp L) (cexp (L + (Real.log lam : ℝ)))
    have h5 := angerAL_eq_path hG (p := 0) le_rfl (by
      have : L.im = 0 := le_antisymm h4 h3
      simp [this, hπ])
    rw [sub_self, zero_add, cexp_add_log hlam, eL] at h5
    simp only [zero_add] at h5
    rw [angH, eL, show ((s * lam : ℝ) : ℂ) * s * ν = lam * ν by push_cast; linear_combination (lam * ν : ℂ) * hsc, ← h5]
    field_simp
  -- the coefficients
  have hsum : ∀ m : ℕ, 1 / (π : ℂ) * ∑ j ∈ Finset.range m, MvPolynomial.eval (angPt ((s * lam : ℝ) : ℂ) 0) (angf j) / (s * ν) ^ (j + 1) =
      ∑ k ∈ Finset.range (m + 1), angCoeff s (s * lam) k * cexp (-((k * 1 : ℝ) : ℂ) * L) := fun m => by
    rw [Finset.sum_range_succ', angCoeff, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : cexp (-(((j + 1 : ℕ) * 1 : ℝ) : ℂ) * L) = ((ν : ℂ) ^ (j + 1))⁻¹ := by
      rw [← eL, ← Complex.exp_natCast_mul, ← Complex.exp_neg]; congr 1; push_cast; ring
    have e2 : (s : ℂ) ^ (j + 1) * s ^ (j + 1) = 1 := by rw [← mul_pow, hsc, one_pow]
    rw [e1, angCoeff, mul_pow, div_eq_mul_inv (MvPolynomial.eval _ _), mul_inv, inv_eq_of_mul_eq_one_left e2]; ring
  have h6 := h ν hν1
  have h7 : angH s lam L - ∑ k ∈ Finset.range n, angCoeff s (s * lam) k * cexp (-((k * 1 : ℝ) : ℂ) * L) =
      1 / π * ((∫ x in Ioi (0 : ℝ), angerInt (s * ν) (((s * lam : ℝ) : ℂ) * s * ν) x) -
        ∑ j ∈ Finset.range n, MvPolynomial.eval (angPt ((s * lam : ℝ) : ℂ) 0) (angf j) / (s * ν) ^ (j + 1)) + angCoeff s (s * lam) n * cexp (-((n * 1 : ℝ) : ℂ) * L) := by
    rw [mul_sub, hsum, Finset.sum_range_succ, hI]; ring
  have h8 : Real.exp (-(n * 1) * L.re) = 1 / ν ^ n := by
    rw [hν, ← Real.exp_natCast_mul, one_div, ← Real.exp_neg]; congr 1; ring
  have hπn : ‖(1 / π : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_real, Real.norm_of_nonneg hπ.le, div_le_one hπ]; linarith [Real.pi_gt_three]
  rw [h7, h8, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, mul_one_div]
    calc _ ≤ 1 * (C / ν ^ n) := mul_le_mul hπn h6 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  · rw [norm_logExp_term, h8]

/-- The integral on the real axis bounds `𝐀_{sν}(λν)` on `ph ν = −θ`, `0 ≤ θ < ½π`. -/
theorem angH_bound_real {s lam c : ℝ} (hs : s * s = 1) (hlam : 0 < lam) (hc : 0 < c) (h2 : ∀ x : ℝ, 0 ≤ x → c * x ≤ s * (x + s * lam * Real.sinh x))
    {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < π / 2) : ∃ K : ℝ, ∀ L : ℂ, 0 ≤ L.re → L.im = -θ → ‖angH s lam L‖ ≤ K := by
  have hcos : 0 < Real.cos θ := cos_pos_of_abs (by rwa [abs_of_nonneg h0])
  refine ⟨1 / (c * Real.cos θ), fun L hL him => norm_le_of_pi_mul ?_⟩
  have hr : 1 ≤ Real.exp L.re := Real.one_le_exp hL
  obtain ⟨G, hG⟩ := exists_angerPrim (s * cexp L) (cexp (L + (Real.log lam : ℝ)))
  rw [angH, angerAL_eq_path hG (p := 0) le_rfl (by rw [add_im, ofReal_im, add_zero, him, zero_im, add_zero, abs_neg, abs_of_nonneg h0]; exact h1), sub_self, zero_add]
  refine norm_ray_le (by positivity) fun x hx => ?_
  have h3 := norm_angerInt_eq s (s * lam) L x 0
  have hsc : (s : ℂ) * s = 1 := by exact_mod_cast hs
  rw [show ((s * lam : ℝ) : ℂ) * s * cexp L = cexp (L + (Real.log lam : ℝ)) by rw [cexp_add_log hlam]; push_cast; linear_combination (lam * cexp L) * hsc] at h3
  simp only [ofReal_zero, zero_mul, add_zero, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero, him, Real.cos_neg] at h3
  rw [zero_add, h3, Real.exp_le_exp]
  have h4 := mul_le_mul_of_nonneg_right (h2 x hx) hcos.le
  have h5 : 0 ≤ c * x * Real.cos θ := by positivity
  nlinarith

/-- From the real axis and one ray `ph ν = −b` to the sector `|ph ν| ≤ Θ < b`. -/
theorem angH_sector {s lam c b : ℝ} (hs : s * s = 1) (hlam : 0 < lam) (hc : 0 < c) (h1 : ∀ x : ℝ, 0 ≤ x → c * Real.cosh x ≤ s * (1 + s * lam * Real.cosh x))
    (h2 : ∀ x : ℝ, 0 ≤ x → c * x ≤ s * (x + s * lam * Real.sinh x)) (hl : 1 + s * lam ≠ 0) (hb1 : π / 2 < b) (hb2 : b < π)
    (hb : ∃ K : ℝ, ∀ L : ℂ, 0 ≤ L.re → L.im = -b → ‖angH s lam L‖ ≤ K) {Θ : ℝ} (hΘ : Θ < b) : IsLogExp (angH s lam) (angCoeff s (s * lam)) 1 (-Θ) Θ := by
  have hπ := Real.pi_pos
  have hs1 : |s| = 1 := by
    have : |s| * |s| = 1 := by rw [← abs_mul, hs, abs_one]
    nlinarith [abs_nonneg s]
  obtain ⟨A, B, hA, hB, hg⟩ := exists_angH_growth hs1 hlam
  have hd := differentiable_angH s lam
  set ε := (π - b) / 4 with hε
  have hε0 : 0 < ε := by simp only [hε]; linarith
  have hε1 : ε < π / 8 := by simp only [hε]; linarith
  obtain ⟨K₁, hK₁⟩ := angH_bound_real hs hlam hc h2 (θ := π / 2 - ε) (by linarith) (by linarith)
  obtain ⟨K₂, hK₂⟩ := hb
  have s0 : IsLogExp (angH s lam) (angCoeff s (s * lam)) 1 (-0) 0 := by rw [neg_zero]; exact angH_real hs hlam hc h1 h2
  have s1 := s0.extend_neg one_pos hd hA hB hg le_rfl (b := π / 2 - ε) (by linarith) (by linarith) le_rfl (fun L h0 h3 => by simpa using hK₁ L h0 h3) (a' := π / 2 - 2 * ε) (by linarith)
  have s2 := s1.extend_neg one_pos hd hA hB hg (by linarith) (b := b) (by simp only [hε]; linarith) hb2.le le_rfl (fun L h0 h3 => by simpa using hK₂ L h0 h3) hΘ
  exact s2.conj_symm (angH_conj s lam) (conj_angCoeff hl)

/-! ### The conditions on the paths -/

/-- **DLMF 11.11.12**: `μ = √(1 − λ²) − ln((1 + √(1 − λ²))/λ)`. -/
noncomputable def angMu (lam : ℝ) : ℝ := √(1 - lam ^ 2) - Real.log ((1 + √(1 - lam ^ 2)) / lam)

/-- `x − λ sinh x ≤ −μ`, `x ≥ 0`. -/
theorem sub_mul_sinh_le_neg_mu {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {x : ℝ} (hx : 0 ≤ x) : x - lam * Real.sinh x ≤ -angMu lam := by
  set S := √(1 - lam ^ 2) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hS2 : S ^ 2 = 1 - lam ^ 2 := Real.sq_sqrt (by nlinarith)
  set a := Real.log ((1 + S) / lam) with ha
  have hE : Real.exp a = (1 + S) / lam := Real.exp_log (by positivity)
  have hE' : Real.exp (-a) = (1 - S) / lam := by
    rw [Real.exp_neg, hE, inv_div, div_eq_div_iff (by positivity) h0.ne']; linear_combination hS2
  have ha0 : 0 ≤ a := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  have hch : lam * Real.cosh a = 1 := by rw [Real.cosh_eq, hE, hE']; field_simp; norm_num
  have hsh : lam * Real.sinh a = S := by rw [Real.sinh_eq, hE, hE']; field_simp; ring
  have hd : ∀ x : ℝ, HasDerivAt (fun x => x - lam * Real.sinh x) (1 - lam * Real.cosh x) x := fun x => (hasDerivAt_id x).sub ((Real.hasDerivAt_sinh x).const_mul lam)
  have e : -angMu lam = a - lam * Real.sinh a := by rw [hsh, angMu]; ring
  rw [e]
  rcases le_total x a with h | h
  · have hm : MonotoneOn (fun x => x - lam * Real.sinh x) (Icc 0 a) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 a) (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hd x).deriv]
      have : Real.cosh x ≤ Real.cosh a := Real.cosh_le_cosh.2 (by rw [abs_of_pos hx.1, abs_of_nonneg ha0]; exact hx.2.le)
      nlinarith
    exact hm ⟨hx, h⟩ ⟨ha0, le_rfl⟩ h
  · have hm : AntitoneOn (fun x => x - lam * Real.sinh x) (Ici a) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici a) (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Ici] at hx
      have hx' : a < x := hx
      rw [(hd x).deriv]
      have : Real.cosh a ≤ Real.cosh x := Real.cosh_le_cosh.2 (by rw [abs_of_nonneg ha0, abs_of_nonneg (by linarith)]; exact hx'.le)
      nlinarith
    exact hm self_mem_Ici h h

theorem exists_path_pos {lam b : ℝ} (hlam : 0 < lam) (hb1 : π / 2 < b) (hb2 : b < π) (h : 1 ≤ lam ∨ angMu lam * Real.cos b < π * Real.sin b) :
    ∃ y M : ℝ, π / 2 < y ∧ y < π ∧ (∀ x : ℝ, 0 ≤ x → x + lam * (Real.sinh x * Real.cos y) ≤ M) ∧ -Real.cos b * M ≤ Real.sin b * y := by
  have hπ := Real.pi_pos
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi (by linarith) hb2
  have hcb : Real.cos b < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hb1 (by linarith)
  have hcb1 : -1 ≤ Real.cos b := Real.neg_one_le_cos b
  -- `y = arccos(−q)`
  have hy : ∀ q : ℝ, 0 < q → q < 1 → π / 2 < Real.arccos (-q) ∧ Real.arccos (-q) < π ∧ Real.cos (Real.arccos (-q)) = -q := fun q h0 h1 => by
    refine ⟨?_, ?_, Real.cos_arccos (by linarith) (by linarith)⟩
    · rw [Real.arccos_neg]; have := Real.arccos_lt_pi_div_two.2 h0; linarith
    · rw [Real.arccos_neg]; have := Real.arccos_pos.2 h1; linarith
  by_cases hl : 1 ≤ lam
  · -- `κ = 1 − ε`
    set ε := min (1 / 2) (Real.sin b * (π / 8)) with hε
    have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε1 : ε ≤ 1 / 2 := min_le_left _ _
    have hε2 : ε ≤ Real.sin b * (π / 8) := min_le_right _ _
    have hq0 : 0 < (1 - ε) / lam := div_pos (by linarith) hlam
    have hq1 : (1 - ε) / lam < 1 := by rw [div_lt_one hlam]; linarith
    obtain ⟨y1, y2, y3⟩ := hy _ hq0 hq1
    refine ⟨_, 4 * ε, y1, y2, fun x hx => ?_, ?_⟩
    · rw [y3]
      have e : lam * (Real.sinh x * -((1 - ε) / lam)) = -((1 - ε) * Real.sinh x) := by field_simp
      rw [e]
      have h3 := sinh_ge_cubic hx
      have h4 : (1 - ε) * (x + x ^ 3 / 6) ≤ (1 - ε) * Real.sinh x := mul_le_mul_of_nonneg_left h3 (by linarith)
      have h5 : ε * x - x ^ 3 / 12 ≤ 4 * ε := by
        rcases le_total x 4 with h6 | h6
        · have : 0 ≤ x ^ 3 := by positivity
          nlinarith
        · have : 16 * x ≤ x ^ 3 := by nlinarith [mul_nonneg hx (by nlinarith : 0 ≤ x ^ 2 - 16)]
          nlinarith
      have h6 : 0 ≤ x ^ 3 := by positivity
      nlinarith
    · nlinarith
  · push Not at hl
    have hc := h.resolve_left (by linarith)
    set X := √(12 / lam) with hX
    -- `cos y = −(1 − η)`, `η → 0`
    have hlim : Tendsto (fun η : ℝ => -Real.cos b * (-angMu lam + lam * η * Real.sinh X) - Real.sin b * Real.arccos (-(1 - η))) (𝓝[>] 0) (𝓝 (-Real.cos b * -angMu lam - Real.sin b * π)) := by
      have : Continuous fun η : ℝ => -Real.cos b * (-angMu lam + lam * η * Real.sinh X) - Real.sin b * Real.arccos (-(1 - η)) := by
        have := Real.continuous_arccos
        fun_prop
      have h3 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h3
    have hneg : -Real.cos b * -angMu lam - Real.sin b * π < 0 := by nlinarith
    obtain ⟨η, h3, h4, h5⟩ := ((hlim.eventually_lt_const hneg).and ((self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0) |> fun h => (Filter.eventually_mem_set.2 h).and
      (Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num))))).exists
    have h4' : 0 < η := h4
    obtain ⟨y1, y2, y3⟩ := hy (1 - η) (by linarith) (by linarith)
    refine ⟨_, -angMu lam + lam * η * Real.sinh X, y1, y2, fun x hx => ?_, by linarith⟩
    rw [y3]
    have hX0 : 0 ≤ X := Real.sqrt_nonneg _
    have hsX : 0 ≤ Real.sinh X := Real.sinh_nonneg_iff.2 hX0
    have hmu : 0 ≤ -angMu lam := by simpa using sub_mul_sinh_le_neg_mu hlam hl le_rfl
    rcases le_total x X with h6 | h6
    · have h7 := sub_mul_sinh_le_neg_mu hlam hl hx
      have h8 : lam * η * Real.sinh x ≤ lam * η * Real.sinh X := mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.2 h6) (by positivity)
      nlinarith
    · have h7 : 12 / lam ≤ x ^ 2 := by rw [← Real.sq_sqrt (by positivity : 0 ≤ 12 / lam)]; gcongr
      rw [div_le_iff₀ hlam] at h7
      have h8 := sinh_ge_cubic hx
      have h9 : x ≤ lam / 2 * Real.sinh x := by
        have : lam / 2 * (x + x ^ 3 / 6) ≤ lam / 2 * Real.sinh x := by gcongr
        have : 12 * x ≤ x ^ 2 * lam * x := by gcongr
        have : 0 ≤ lam * x := by positivity
        nlinarith
      have hsx : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.2 hx
      have h10 : lam / 2 * Real.sinh x ≤ lam * (1 - η) * Real.sinh x := by gcongr; nlinarith
      have h11 : 0 ≤ lam * η * Real.sinh X := by positivity
      nlinarith

theorem exists_path_neg {lam b : ℝ} (hlam : 1 < lam) (hb1 : π / 2 < b) (hb2 : b < π) :
    ∃ y : ℝ, 0 ≤ y ∧ y < π / 2 ∧ 1 ≤ lam * Real.cos y ∧ (lam * Real.cos y - 1) * (π / 2) ≤ Real.sin b * (lam * Real.sin y - y) := by
  have hπ := Real.pi_pos
  have hl0 : 0 < lam := by linarith
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi (by linarith) hb2
  set β := Real.arccos (1 / lam) with hβ
  have hq0 : 0 < 1 / lam := by positivity
  have hq1 : 1 / lam < 1 := by rw [div_lt_one hl0]; exact hlam
  have hcβ : Real.cos β = 1 / lam := Real.cos_arccos (by linarith) hq1.le
  have hβ0 : 0 < β := Real.arccos_pos.2 hq1
  have hβ1 : β < π / 2 := Real.arccos_lt_pi_div_two.2 hq0
  have hg : 0 < lam * Real.sin β - β := by
    have h1 := Real.lt_tan hβ0 hβ1
    rw [Real.tan_eq_sin_div_cos, hcβ, div_div_eq_mul_div, div_one] at h1; linarith
  have hlim : Tendsto (fun y : ℝ => (lam * Real.cos y - 1) * (π / 2) - Real.sin b * (lam * Real.sin y - y)) (𝓝[<] β) (𝓝 ((lam * Real.cos β - 1) * (π / 2) - Real.sin b * (lam * Real.sin β - β))) :=
    ((by fun_prop : Continuous fun y : ℝ => (lam * Real.cos y - 1) * (π / 2) - Real.sin b * (lam * Real.sin y - y)).tendsto β).mono_left nhdsWithin_le_nhds
  have hneg : (lam * Real.cos β - 1) * (π / 2) - Real.sin b * (lam * Real.sin β - β) < 0 := by
    rw [hcβ, mul_one_div_cancel hl0.ne', sub_self, zero_mul, zero_sub]
    have := mul_pos hsb hg; linarith
  obtain ⟨y, h1, h2, h3⟩ := ((hlim.eventually_lt_const hneg).and ((Filter.eventually_mem_set.2 (self_mem_nhdsWithin : Iio β ∈ 𝓝[<] β)).and
    (Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_gt_nhds hβ0)))).exists
  have h2' : y < β := h2
  refine ⟨y, h3.le, by linarith, ?_, by linarith⟩
  have h4 : Real.cos β < Real.cos y := Real.cos_lt_cos_of_nonneg_of_le_pi h3.le (by linarith) h2'
  rw [hcβ, div_lt_iff₀ hl0] at h4; linarith

/-! ### The expansions -/

/-- `∑_{j<2m+1} c_j ν^{−j} = (1/π)∑_{k<m} (2k)!a_k(ℓ)s/ν^{2k+1}`. -/
theorem sum_angCoeff {s l : ℝ} (hs : s * s = 1) (hl : 1 + l ≠ 0) (L : ℂ) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 1), angCoeff s l j * cexp (-((j * 1 : ℝ) : ℂ) * L) = 1 / π * ∑ k ∈ Finset.range m, ((2 * k)! : ℂ) * angAk k l * s / cexp L ^ (2 * k + 1) := by
  have hlc : (1 : ℂ) + l ≠ 0 := by exact_mod_cast hl
  have hsc : (s : ℂ) * s = 1 := by exact_mod_cast hs
  have he : ∀ j : ℕ, cexp (-((j * 1 : ℝ) : ℂ) * L) = (cexp L ^ j)⁻¹ := fun j => by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_neg]; congr 1; push_cast; ring
  induction m with
  | zero => simp [angCoeff]
  | succ m ih =>
    have h1 : angCoeff s l (2 * m + 1 + 1) = 0 := by rw [angCoeff, angPt_zero, eval_angf_odd hlc]; ring
    have h2 : angCoeff s l (2 * m + 1) = 1 / π * (((2 * m)! : ℂ) * angAk m l * s) := by
      have hf : ((2 * m)! : ℂ) ≠ 0 := by exact_mod_cast (2 * m).factorial_ne_zero
      have : (s : ℂ) ^ (2 * m + 1) = s := by rw [pow_succ, pow_mul, sq, hsc, one_pow, one_mul]
      rw [angCoeff, angPt_zero, angAk, this]; field_simp
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, h1, h2, he, Finset.sum_range_succ]
    ring

theorem angH_log {s lam : ℝ} (hlam : 0 < lam) {ν : ℂ} (hν : ν ≠ 0) (harg : |arg ν| < π) : angH s lam (log ν) = angerAc (s * ν) (lam * ν) := by
  rw [angH, angerAL_eq_angerAc _ (by simpa [log_im] using harg), cexp_add_log hlam, Complex.exp_log hν]

theorem anger_expansion {s lam Θ : ℝ} (hs : s * s = 1) (hlam : 0 < lam) (hl : 1 + s * lam ≠ 0) (hΘ : Θ < π) (H : IsLogExp (angH s lam) (angCoeff s (s * lam)) 1 (-Θ) Θ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : ℂ, |arg ν| ≤ Θ → 1 ≤ ‖ν‖ →
      ‖angerAc (s * ν) (lam * ν) - 1 / π * ∑ k ∈ Finset.range m, ((2 * k)! : ℂ) * angAk k ((s * lam : ℝ) : ℂ) * s / ν ^ (2 * k + 1)‖ ≤ C / ‖ν‖ ^ (2 * m + 1) := by
  obtain ⟨C, hC, h⟩ := H (2 * m + 1)
  refine ⟨C, hC, fun ν h1 h2 => ?_⟩
  have hν : ν ≠ 0 := norm_pos_iff.1 (by linarith)
  have h0 : 0 < ‖ν‖ := by linarith
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  have h3 := h (log ν) (by rw [log_re]; exact Real.log_nonneg h2) (by rwa [log_im]) (by rwa [log_im])
  rw [sum_angCoeff hs hl, angH_log hlam hν (h1.trans_lt hΘ), Complex.exp_log hν, log_re] at h3
  refine h3.trans (le_of_eq ?_)
  rw [div_eq_mul_inv, ← Real.exp_log (pow_pos h0 (2 * m + 1)), ← Real.exp_neg, Real.log_pow]
  congr 2; push_cast; ring

/-- **DLMF 11.11.8**, corrected: `𝐀_ν(λν) ∼ (1/π)∑ (2k)!a_k(λ)/ν^{2k+1}`, `ν → ∞`, `|ph ν| ≤ Θ < π`, for fixed `λ > 0`; for `λ < 1` with the additional condition
`μ cos Θ < π sin Θ`, `μ < 0` as in 11.11.12 (void for `Θ ≤ ½π`). The remainder after `m` terms is `O(ν^{−2m−1})`. -/
theorem dlmf_11_11_8 {lam : ℝ} (hlam : 0 < lam) {Θ : ℝ} (hΘ : Θ < π) (h : 1 ≤ lam ∨ Θ ≤ π / 2 ∨ angMu lam * Real.cos Θ < π * Real.sin Θ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : ℂ, |arg ν| ≤ Θ → 1 ≤ ‖ν‖ →
      ‖angerAc ν (lam * ν) - 1 / π * ∑ k ∈ Finset.range m, ((2 * k)! : ℂ) * angAk k lam / ν ^ (2 * k + 1)‖ ≤ C / ‖ν‖ ^ (2 * m + 1) := by
  have hπ := Real.pi_pos
  have hs : (1 : ℝ) * 1 = 1 := one_mul 1
  -- a ray beyond `Θ`
  obtain ⟨b, hb1, hb2, hb3, hb4⟩ : ∃ b : ℝ, π / 2 < b ∧ b < π ∧ Θ < b ∧ (1 ≤ lam ∨ angMu lam * Real.cos b < π * Real.sin b) := by
    by_cases hl : 1 ≤ lam
    · refine ⟨(max Θ (π / 2) + π) / 2, ?_, ?_, ?_, Or.inl hl⟩ <;> have := le_max_left Θ (π / 2) <;> have := le_max_right Θ (π / 2) <;>
        have := max_lt hΘ (show π / 2 < π by linarith) <;> linarith
    · set Θ' := max Θ (π / 2) with hΘ'
      have h1 : Θ' < π := max_lt hΘ (by linarith)
      have h2 : angMu lam * Real.cos Θ' < π * Real.sin Θ' := by
        by_cases h3 : Θ ≤ π / 2
        · rw [hΘ', max_eq_right h3, Real.cos_pi_div_two, Real.sin_pi_div_two]; linarith
        · rw [hΘ', max_eq_left (by linarith)]
          exact (h.resolve_left hl).resolve_left h3
      have h3 : Tendsto (fun b : ℝ => angMu lam * Real.cos b - π * Real.sin b) (𝓝[>] Θ') (𝓝 (angMu lam * Real.cos Θ' - π * Real.sin Θ')) :=
        ((by fun_prop : Continuous fun b : ℝ => angMu lam * Real.cos b - π * Real.sin b).tendsto Θ').mono_left nhdsWithin_le_nhds
      obtain ⟨b, a1, a2, a3⟩ := ((h3.eventually_lt_const (show angMu lam * Real.cos Θ' - π * Real.sin Θ' < 0 by linarith)).and
        ((Filter.eventually_mem_set.2 (self_mem_nhdsWithin : Ioi Θ' ∈ 𝓝[>] Θ')).and (Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds h1)))).exists
      have a2' : Θ' < b := a2
      exact ⟨b, (le_max_right _ _).trans_lt a2', a3, (le_max_left _ _).trans_lt a2', Or.inr (by linarith)⟩
  obtain ⟨y, M, y1, y2, y3, y4⟩ := exists_path_pos hlam hb1 hb2 hb4
  obtain ⟨K, hK⟩ := anger_ray_pos hlam hb1 hb2 y1 y2 y3 y4
  have H := angH_sector (s := 1) (c := lam) (b := b) hs hlam hlam (fun x _ => by linarith) (fun x hx => by
    have : x ≤ Real.sinh x := Real.self_le_sinh_iff.2 hx
    nlinarith) (by linarith) hb1 hb2 ⟨K, fun L h0 h1 => by rw [angH, ofReal_one, one_mul]; exact hK L h0 h1⟩ hb3
  obtain ⟨C, hC, hf⟩ := anger_expansion hs hlam (by linarith) hΘ H m
  refine ⟨C, hC, fun ν h1 h2 => ?_⟩
  have := hf ν h1 h2
  simpa only [ofReal_one, one_mul, mul_one] using this

/-- **DLMF 11.11.10**: `𝐀_{−ν}(λν) ∼ −(1/π)∑ (2k)!a_k(−λ)/ν^{2k+1}`, `ν → ∞`, `|ph ν| ≤ π − δ`, for fixed `λ > 1`; remainder after `m` terms `O(ν^{−2m−1})`. -/
theorem dlmf_11_11_10 {lam : ℝ} (hlam : 1 < lam) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : ℂ, |arg ν| ≤ π - δ → 1 ≤ ‖ν‖ →
    ‖angerAc (-ν) (lam * ν) - -(1 / π) * ∑ k ∈ Finset.range m, ((2 * k)! : ℂ) * angAk k (-lam) / ν ^ (2 * k + 1)‖ ≤ C / ‖ν‖ ^ (2 * m + 1) := by
  have hπ := Real.pi_pos
  have hl0 : 0 < lam := by linarith
  set b := (max (π - δ) (π / 2) + π) / 2 with hb
  have m1 := le_max_left (π - δ) (π / 2)
  have m2 := le_max_right (π - δ) (π / 2)
  have m3 : max (π - δ) (π / 2) < π := max_lt (by linarith) (by linarith)
  have hb1 : π / 2 < b := by simp only [hb]; linarith
  have hb2 : b < π := by simp only [hb]; linarith
  obtain ⟨y, y1, y2, y3, y4⟩ := exists_path_neg hlam hb1 hb2
  obtain ⟨K, hK⟩ := anger_ray_neg hl0 hb1 hb2 y1 y2 y3 y4
  have hs : (-1 : ℝ) * -1 = 1 := by norm_num
  have H := angH_sector (s := -1) (c := lam - 1) (b := b) (Θ := π - δ) hs hl0 (by linarith) (fun x _ => by nlinarith [Real.one_le_cosh x]) (fun x hx => by
    have : x ≤ Real.sinh x := Real.self_le_sinh_iff.2 hx
    nlinarith) (by linarith) hb1 hb2 ⟨K, fun L h0 h1 => by
      rw [angH, show ((-1 : ℝ) : ℂ) * cexp L = -cexp L by push_cast; ring]; exact hK L h0 h1⟩ (by simp only [hb]; linarith)
  obtain ⟨C, hC, hf⟩ := anger_expansion hs hl0 (by linarith) (by linarith : π - δ < π) H m
  refine ⟨C, hC, fun ν h1 h2 => ?_⟩
  have h3 := hf ν h1 h2
  have e : 1 / (π : ℂ) * ∑ k ∈ Finset.range m, ((2 * k)! : ℂ) * angAk k ((-1 * lam : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) / ν ^ (2 * k + 1) =
      -(1 / π) * ∑ k ∈ Finset.range m, ((2 * k)! : ℂ) * angAk k (-lam) / ν ^ (2 * k + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; rw [neg_one_mul (lam : ℂ)]; ring
  rwa [e, show ((-1 : ℝ) : ℂ) * ν = -ν by push_cast; ring] at h3

/-- **DLMF 11.11.14**: `𝐀_{−ν}(λν) ∼ 1/(πν(λ − 1))`, `λ > 1`, `|ph ν| ≤ π − δ`; relative error `O(ν^{−2})`. -/
theorem dlmf_11_11_14 {lam : ℝ} (hlam : 1 < lam) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : ℂ, |arg ν| ≤ π - δ → 1 ≤ ‖ν‖ →
    ‖angerAc (-ν) (lam * ν) * (π * ν * (lam - 1)) - 1‖ ≤ C / ‖ν‖ ^ 2 := by
  have hπ := Real.pi_pos
  have hπc : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  obtain ⟨C, hC, h⟩ := dlmf_11_11_10 hlam hδ 1
  refine ⟨C * (π * (lam - 1)), mul_nonneg hC (mul_nonneg hπ.le (by linarith)), fun ν h1 h2 => ?_⟩
  have h0 : 0 < ‖ν‖ := by linarith
  have hν : ν ≠ 0 := norm_pos_iff.1 h0
  have hl : (lam : ℂ) - 1 ≠ 0 := by exact_mod_cast (by linarith : lam - 1 ≠ 0)
  have hl' : (1 : ℂ) + -lam ≠ 0 := fun e => hl (by linear_combination -e)
  have h3 := h ν h1 h2
  rw [Finset.sum_range_one, (dlmf_11_11_9 hl').1] at h3
  have e : angerAc (-ν) (lam * ν) * (π * ν * (lam - 1)) - 1 =
      (angerAc (-ν) (lam * ν) - -(1 / π) * (((2 * 0)! : ℂ) * (1 / (1 + -lam)) / ν ^ (2 * 0 + 1))) * (π * ν * (lam - 1)) := by
    have : (1 : ℂ) + -lam = -(lam - 1) := by ring
    rw [this]; simp only [mul_zero, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    field_simp
  have hn : ‖(lam : ℂ) - 1‖ = lam - 1 := by rw [show (lam : ℂ) - 1 = ((lam - 1 : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_of_nonneg (by linarith)]
  rw [e, norm_mul, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hπ.le, hn]
  have hp : 0 ≤ π * ‖ν‖ * (lam - 1) := mul_nonneg (by positivity) (by linarith)
  calc _ ≤ C / ‖ν‖ ^ (2 * 1 + 1) * (π * ‖ν‖ * (lam - 1)) := mul_le_mul_of_nonneg_right h3 hp
    _ = _ := by field_simp

end Azurite.DLMF
