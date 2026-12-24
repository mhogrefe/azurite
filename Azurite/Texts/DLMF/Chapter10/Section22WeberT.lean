/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22HankelExt

@[expose] public section

/-!
# DLMF §10.22(v): the Weber transform, 10.22.78

For `ν ≥ 0` the kernel of 10.22.78 is the Hankel kernel minus
`Re((J_ν(at)/H^{(1)}_ν(at))(xt)^{1/2}H^{(1)}_ν(xt)(yt)^{1/2}H^{(1)}_ν(yt))`, analytic on the closed
first quadrant because `H^{(1)}_ν` has no zeros there. On the quarter circle it is two oscillating
exponentials (frequencies `x + y`, `x + y − 2a`) plus `O(1/R)`. The integrand is even in `ν`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### `1/H^{(1)}_ν` near `0` -/

theorem continuousOn_inv_hankelH1 (ν : ℝ) : ContinuousOn (fun z => (hankelH1 ν z)⁻¹) quadI :=
  fun _ hz => ((differentiableAt_hankelH1 ν (quad_slit hz)).inv
    (hankelH1_ne_zero_quad ν hz)).continuousAt.continuousWithinAt

/-- `‖1/H^{(1)}_ν(cz)‖ ≤ C‖z‖^ν` for `‖z‖ ≤ 1`, `ν ≥ 0`. -/
theorem exists_inv_hankelH1_small {ν : ℝ} (hν : 0 ≤ ν) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ quadI, ‖z‖ ≤ 1 → ‖(hankelH1 ν (c * z))⁻¹‖ ≤ C * ‖z‖ ^ ν := by
  -- near `0`
  have hnear : ∃ A ρ : ℝ, 0 ≤ A ∧ 0 < ρ ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ →
      ‖(hankelH1 ν z)⁻¹‖ ≤ A * ‖z‖ ^ ν := by
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rcases hν.eq_or_lt with h0 | h0
    · have h1 := dlmf_10_7_2.1
      have h2 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), 1 / π ≤ ‖2 * I / π * log z‖ := by
        have h3 := (tendsto_norm_nhdsNE_zero (E := ℂ)).eventually
          (Ioo_mem_nhdsGT (Real.exp_pos (-1)))
        filter_upwards [h3] with z hz
        have h4 : Real.log ‖z‖ < -1 := by
          rw [Real.log_lt_iff_lt_exp hz.1]; exact hz.2
        have h5 : 1 ≤ ‖log z‖ := by
          have := abs_re_le_norm (log z)
          rw [log_re, abs_of_neg (by linarith)] at this; linarith
        rw [norm_mul, norm_div, norm_mul, norm_I, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          mul_one, Complex.norm_two]
        have : 0 < 1 / π := by positivity
        calc 1 / π ≤ 2 / π * 1 := by rw [mul_one]; gcongr; norm_num
          _ ≤ _ := by gcongr
      have h6 := h1.isBigO_symm.bound
      obtain ⟨K, hK⟩ := h6
      obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hK.and h2)
      refine ⟨|K| * π, ρ, by positivity, hρ, fun z hz hzr => ?_⟩
      obtain ⟨b1, b2⟩ := hball ⟨by simpa using hzr, hz⟩
      rw [← h0, Real.rpow_zero, mul_one]
      rw [← h0] at *
      have b3 : 1 / π ≤ |K| * ‖hankelH1 (0 : ℝ) z‖ := by
        rw [ofReal_zero]
        exact b2.trans (b1.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _)))
      have b4 : 0 < ‖hankelH1 (0 : ℝ) z‖ := by
        by_contra h; push Not at h
        have := le_antisymm h (norm_nonneg _)
        rw [this, mul_zero] at b3
        have : 0 < 1 / π := by positivity
        linarith
      rw [norm_inv, inv_le_iff_one_le_mul₀ b4]
      rw [div_le_iff₀ Real.pi_pos] at b3
      linarith
    · have h1 := (dlmf_10_7_7 (ν := (ν : ℂ)) (by rwa [ofReal_re])).1
      obtain ⟨K, hK⟩ := h1.isBigO_symm.bound
      obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hK
      have hΓ : Gamma (ν : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by rwa [ofReal_re])
      set G := ‖-(I / π) * Gamma (ν : ℂ)‖ with hG
      have hG0 : 0 < G := norm_pos_iff.2 (mul_ne_zero (neg_ne_zero.2 (div_ne_zero I_ne_zero hπ)) hΓ)
      refine ⟨|K| * (1 / 2) ^ ν / G, ρ, by positivity, hρ, fun z hz hzr => ?_⟩
      have b1 := hball ⟨by simpa using hzr, hz⟩
      have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
      have hz2 : (1 / 2 * z) ≠ 0 := mul_ne_zero (by norm_num) hz
      have e : ‖-(I / π) * Gamma (ν : ℂ) * (1 / 2 * z) ^ (-(ν : ℂ))‖ =
          G * ((1 / 2) ^ (-ν) * ‖z‖ ^ (-ν)) := by
        rw [norm_mul, ← hG, ← ofReal_neg, norm_cpow_real, norm_mul,
          ← Real.mul_rpow (by norm_num) hn.le]
        norm_num
      have b1' : ‖-(I / π) * Gamma (ν : ℂ) * (1 / 2 * z) ^ (-(ν : ℂ))‖ ≤ K * ‖hankelH1 ν z‖ := b1
      rw [e] at b1'
      have p1 : 0 < (1 / 2 : ℝ) ^ ν := by positivity
      have p2 : 0 < ‖z‖ ^ ν := by positivity
      have b2 : G ≤ |K| * ‖hankelH1 ν z‖ * ((1 / 2) ^ ν * ‖z‖ ^ ν) := by
        have b3 := b1'.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _))
        rw [Real.rpow_neg (by norm_num), Real.rpow_neg hn.le, ← mul_inv, ← div_eq_mul_inv,
          div_le_iff₀ (by positivity)] at b3
        exact b3
      have b4 : 0 < ‖hankelH1 ν z‖ := by
        by_contra h; push Not at h
        rw [le_antisymm h (norm_nonneg _)] at b2; linarith
      rw [norm_inv, inv_le_iff_one_le_mul₀ b4]
      calc 1 = G / G := (div_self hG0.ne').symm
        _ ≤ |K| * ‖hankelH1 ν z‖ * ((1 / 2) ^ ν * ‖z‖ ^ ν) / G := by gcongr
        _ = _ := by ring
  obtain ⟨A, ρ, hA0, hρ, hA⟩ := hnear
  obtain ⟨M, hM0, hM⟩ := exists_bound_annulus (continuousOn_inv_hankelH1 ν) hρ 1
  refine exists_small_bound (F := fun z => (hankelH1 ν z)⁻¹) (continuousOn_inv_hankelH1 ν)
    (A := A + M / ρ ^ ν) (by positivity) (fun z hz hz1 => ?_) hc
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz.2.2
  have p : 0 < ‖z‖ ^ ν := by positivity
  rcases lt_or_ge ‖z‖ ρ with h | h
  · have := hA z hz.2.2 h
    have : 0 ≤ M / ρ ^ ν * ‖z‖ ^ ν := by positivity
    rw [add_mul]; linarith
  · have h1 := hM z hz h hz1
    have h2 : ρ ^ ν ≤ ‖z‖ ^ ν := by gcongr
    have h3 : M ≤ M / ρ ^ ν * ‖z‖ ^ ν := by
      calc M = M / ρ ^ ν * ρ ^ ν := by field_simp
        _ ≤ _ := by gcongr
    have h4 : 0 ≤ A * ‖z‖ ^ ν := by positivity
    rw [add_mul]; linarith

/-! ### The kernel, `ν ≥ 0` -/

/-- `(yt)^{1/2}(J_ν(yt)Y_ν(at) − Y_ν(yt)J_ν(at))/|H^{(1)}_ν(at)|`. -/
noncomputable def webPhi (a ν y t : ℝ) : ℝ :=
  (conj (sH ν (y * t)) * hankelH1 ν (a * t)).im / ‖hankelH1 ν (a * t)‖

noncomputable def webG (a ν x y : ℝ) (z : ℂ) : ℂ :=
  besselJ ν (a * z) / hankelH1 ν (a * z) * (sH ν (x * z) * sH ν (y * z))

theorem webPhi_mul {a ν x y t : ℝ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    webPhi a ν x t * webPhi a ν y t =
      jr ν (x * t) * jr ν (y * t) - (webG a ν x y t).re := by
  have hat := mul_pos ha ht
  set h : ℂ := hankelH1 ν (a * t) with hh
  have hh0 : h ≠ 0 := by
    rw [hh, ← ofReal_mul]; exact hankelH1_ofReal_ne_zero ν hat
  have hJ : besselJ ν (a * t) = (h.re : ℂ) := by
    rw [hh, ← ofReal_mul, hankelH1_re_ofReal ν hat]; exact besselJ_real_ofReal ν hat
  have e1 : ∀ {u : ℝ}, 0 < u → jr ν (u * t) = (sH ν (u * t)).re := fun {u} hu => by
    rw [← ofReal_mul, sH_re_ofReal ν (mul_pos hu ht)]
  set p := sH ν (x * t)
  set q := sH ν (y * t)
  have hn : ‖h‖ * ‖h‖ = h.re * h.re + h.im * h.im := by
    rw [← normSq_apply, normSq_eq_norm_sq]; ring
  have hn0 : h.re * h.re + h.im * h.im ≠ 0 := by
    rw [← hn]; exact mul_ne_zero (norm_ne_zero_iff.2 hh0) (norm_ne_zero_iff.2 hh0)
  have hG : (webG a ν x y t).re = h.re * (h.re * (p.re * q.re - p.im * q.im) +
      h.im * (p.re * q.im + p.im * q.re)) / (h.re * h.re + h.im * h.im) := by
    have : webG a ν x y t = (((h.re / (h.re * h.re + h.im * h.im) : ℝ)) : ℂ) * (conj h * (p * q)) := by
      rw [webG, hJ, ← hh]
      change (h.re : ℂ) / h * (p * q) = _
      have h2 : h * conj h = ((h.re * h.re + h.im * h.im : ℝ) : ℂ) := by
        rw [mul_conj, normSq_apply]
      have h3 : ((h.re * h.re + h.im * h.im : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hn0
      rw [ofReal_div, ← h2]
      have h4 : conj h ≠ 0 := by rw [← h2] at h3; exact right_ne_zero_of_mul h3
      field_simp
    rw [this, re_ofReal_mul]
    simp only [mul_re, mul_im, conj_re, conj_im]
    ring
  rw [hG, webPhi, webPhi, ← hh, div_mul_div_comm, hn, e1 hx, e1 hy]
  simp only [mul_im, conj_re, conj_im]
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hn0]
  ring

theorem exists_webPhi_bound {a ν : ℝ} (ha : 0 < a) (hν : 0 ≤ ν) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ y : ℝ, a < y → ∀ t : ℝ, 0 < t → |webPhi a ν y t| ≤ C := by
  obtain ⟨A, hA0, hA⟩ := exists_jr_bound ν
  obtain ⟨B, r, hB0, hr, hB⟩ := exists_sJ_sH_asymp ν
  obtain ⟨M, hM0, hM⟩ := exists_bound_annulus (continuousOn_sH ν) one_pos r
  obtain ⟨E, hE0, hE⟩ := exists_sH_small ν (δ := 1 / 4) (by norm_num) (by norm_num) one_pos
  obtain ⟨F, hF0, hF⟩ := exists_inv_hankelH1_small hν one_pos
  obtain ⟨G, hG0, hG⟩ := exists_norm_besselJ_disk_le (ρ := ‖(ν : ℂ)‖) (norm_nonneg _)
  refine ⟨2 * A + ((1 + B) + M + E * F * G), by positivity, fun y hy t ht => ?_⟩
  have hy0 : 0 < y := ha.trans hy
  have hat := mul_pos ha ht
  have hyt := mul_pos hy0 ht
  set h : ℂ := hankelH1 ν (a * t) with hh
  have hh0 : h ≠ 0 := by
    rw [hh, ← ofReal_mul]; exact hankelH1_ofReal_ne_zero ν hat
  have hn0 : 0 < ‖h‖ := norm_pos_iff.2 hh0
  have hJ : besselJ ν (a * t) = (h.re : ℂ) := by
    rw [hh, ← ofReal_mul, hankelH1_re_ofReal ν hat]; exact besselJ_real_ofReal ν hat
  have hre : (sH ν (y * t)).re = jr ν (y * t) := by rw [← ofReal_mul, sH_re_ofReal ν hyt]
  have a1 := hA _ hyt
  have hw : htWeight ν (y * t) = 2 := by
    rw [htWeight, min_eq_right (by linarith : (0 : ℝ) ≤ ν + 1 / 2), Real.rpow_zero]; norm_num
  rw [hw] at a1
  have hnyt : ‖((y : ℂ) * t)‖ = y * t := by
    rw [← ofReal_mul, norm_real, Real.norm_of_nonneg hyt.le]
  have hnat : ‖((a : ℂ) * t)‖ = a * t := by
    rw [← ofReal_mul, norm_real, Real.norm_of_nonneg hat.le]
  have hqy : (y : ℂ) * t ∈ quadI := by rw [← ofReal_mul]; exact ofReal_mem_quad hyt
  have hqa : (a : ℂ) * t ∈ quadI := by rw [← ofReal_mul]; exact ofReal_mem_quad hat
  -- the second product
  have key : ‖sH ν (y * t)‖ * (|h.re| / ‖h‖) ≤ (1 + B) + M + E * F * G := by
    have hq1 : |h.re| / ‖h‖ ≤ 1 := by rw [div_le_one hn0]; exact abs_re_le_norm h
    have hq0 : 0 ≤ |h.re| / ‖h‖ := by positivity
    have p0 : 0 ≤ E * F * G := by positivity
    rcases le_total 1 (y * t) with h1 | h1
    · have h2 : ‖sH ν (y * t)‖ ≤ (1 + B) + M := by
        rcases le_total r (y * t) with h3 | h3
        · have := (hB _ hqy (by rwa [hnyt])).2.2.1
          rw [← ofReal_mul, ofReal_im, neg_zero, Real.exp_zero, mul_one, ofReal_mul] at this
          linarith
        · have := hM _ hqy (by rwa [hnyt]) (by rwa [hnyt])
          linarith
      calc _ ≤ ((1 + B) + M) * 1 := by gcongr
        _ ≤ _ := by linarith
    · have hle : a * t ≤ y * t := by gcongr
      have h2 := hE _ hqy (by rwa [hnyt])
      have h3 := hF _ hqa (by rw [hnat]; linarith)
      have h4 := hG ν le_rfl _ hqa.2.2 (by rw [hnat]; linarith)
      rw [ofReal_one, one_mul, hnyt, abs_of_nonneg hν] at h2
      rw [ofReal_one, one_mul, hnat, norm_inv, ← hh] at h3
      rw [hnat, ofReal_re, hJ, norm_real, Real.norm_eq_abs] at h4
      have p1 : (a * t) ^ ν ≤ (y * t) ^ ν := by gcongr
      have p2 : 0 < (y * t) ^ ν := by positivity
      have p3 : (y * t) ^ (1 / 2 - ν - 1 / 4) * ((y * t) ^ ν * (y * t) ^ ν) ≤ 1 := by
        rw [← Real.rpow_add hyt, ← Real.rpow_add hyt]
        exact Real.rpow_le_one hyt.le h1 (by linarith)
      calc _ = ‖sH ν (y * t)‖ * (|h.re| * ‖h‖⁻¹) := by rw [div_eq_mul_inv]
        _ ≤ E * (y * t) ^ (1 / 2 - ν - 1 / 4) * (G * (y * t) ^ ν * (F * (y * t) ^ ν)) := by
            gcongr
            · exact h4.trans (by gcongr)
            · exact h3.trans (by gcongr)
        _ = E * F * G * ((y * t) ^ (1 / 2 - ν - 1 / 4) * ((y * t) ^ ν * (y * t) ^ ν)) := by ring
        _ ≤ E * F * G * 1 := by gcongr
        _ ≤ _ := by linarith
  have him : (conj (sH ν (y * t)) * h).im = jr ν (y * t) * h.im - (sH ν (y * t)).im * h.re := by
    rw [mul_im, conj_re, conj_im, hre]; ring
  rw [webPhi, ← hh, abs_div, abs_of_pos hn0, him, div_le_iff₀ hn0]
  have h5 : |jr ν (y * t) * h.im| ≤ 2 * A * ‖h‖ := by
    rw [abs_mul]
    calc _ ≤ A * 2 * ‖h‖ := by gcongr; exact abs_im_le_norm h
      _ = _ := by ring
  have h6 : |(sH ν (y * t)).im * h.re| ≤ ((1 + B) + M + E * F * G) * ‖h‖ := by
    rw [abs_mul]
    calc _ ≤ ‖sH ν (y * t)‖ * |h.re| := by gcongr; exact abs_im_le_norm _
      _ = ‖sH ν (y * t)‖ * (|h.re| / ‖h‖) * ‖h‖ := by field_simp
      _ ≤ _ := by gcongr
  calc _ ≤ _ := abs_sub _ _
    _ ≤ _ := add_le_add h5 h6
    _ = _ := by ring

/-! ### The arc -/

/-- `J_ν/H^{(1)}_ν = ½(1 + e^{−2iω}) + O(e^{2ℑz}/|z|)`. -/
theorem exists_ratio_asymp (ν : ℝ) : ∃ C r : ℝ, 0 ≤ C ∧ 1 ≤ r ∧ ∀ z ∈ quadI, r ≤ ‖z‖ →
    ‖besselJ ν z / hankelH1 ν z - 1 / 2 * (1 + cexp (-(2 * I * hankelOmega ν z)))‖ ≤
      C / ‖z‖ * Real.exp (2 * z.im) ∧
    ‖besselJ ν z / hankelH1 ν z‖ ≤ (1 + C) * Real.exp (2 * z.im) := by
  obtain ⟨C, r, hC0, hr, h⟩ := exists_sJ_sH_asymp ν
  set s := √(2 / π) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  refine ⟨4 * C / s ^ 2 + 4 * C / s, max r (2 * C / s), by positivity, hr.trans (le_max_left _ _),
    fun z hz hzr => ?_⟩
  obtain ⟨h1, h2, -, -⟩ := h z hz ((le_max_left _ _).trans hzr)
  have hz1 : 1 ≤ ‖z‖ := hr.trans ((le_max_left _ _).trans hzr)
  have hn : 0 < ‖z‖ := by linarith
  have hsq : z ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; push Not; intro h3; exact absurd h3 hz.2.2
  set u := sJ ν z
  set v := sH ν z
  set u0 := sJ0 ν z
  set v0 := sH0 ν z with hv0
  have hvn : ‖v0‖ = s * Real.exp (-z.im) := by
    rw [hv0, sH0, norm_mul, (norm_cexp_omega ν z).1, norm_real, Real.norm_of_nonneg hs0.le]
  have hEp := Real.exp_pos (-z.im)
  have hEp' := Real.exp_pos z.im
  have hCz : C / ‖z‖ ≤ s / 2 := by
    have := (le_max_right _ _).trans hzr
    rw [div_le_iff₀ hs0] at this
    rw [div_le_div_iff₀ hn two_pos]; linarith
  have hvlow : s / 2 * Real.exp (-z.im) ≤ ‖v‖ := by
    have h3 := norm_sub_norm_le v0 (v0 - v)
    rw [sub_sub_cancel, norm_sub_rev, hvn] at h3
    have h4 := h1.trans (mul_le_mul_of_nonneg_right hCz hEp.le)
    linarith
  have hv : v ≠ 0 := norm_pos_iff.1 ((by positivity : 0 < s / 2 * Real.exp (-z.im)).trans_le hvlow)
  have hv0' : v0 ≠ 0 := norm_pos_iff.1 (by rw [hvn]; positivity)
  have e1 : besselJ ν z / hankelH1 ν z = u / v := by
    simp only [u, v, sJ, sH]; rw [mul_div_mul_left _ _ hsq]
  have e2 : 1 / 2 * (1 + cexp (-(2 * I * hankelOmega ν z))) = u0 / v0 := by
    simp only [u0, v0, sJ0, sH0, sH0']
    have hsc : ((√(2 / π) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs0.ne'
    have hE := Complex.exp_ne_zero (I * hankelOmega ν z)
    have e3 : cexp (-(2 * I * hankelOmega ν z)) * cexp (I * hankelOmega ν z) =
        cexp (-(I * hankelOmega ν z)) := by rw [← Complex.exp_add]; congr 1; ring
    rw [eq_div_iff (mul_ne_zero hsc hE), ← e3]; ring
  have hu0 := norm_sJ0_le ν hz
  have hexp2 : Real.exp (2 * z.im) * Real.exp (-z.im) = Real.exp z.im := by
    rw [← Real.exp_add]; congr 1; ring
  have hmain : ‖u / v - u0 / v0‖ ≤ (4 * C / s ^ 2 + 4 * C / s) / ‖z‖ * Real.exp (2 * z.im) := by
    have e4 : u / v - u0 / v0 = (u - u0) / v + u0 * (v0 - v) / (v * v0) := by
      field_simp; ring
    have t1 : ‖(u - u0) / v‖ ≤ 4 * C / s / ‖z‖ * Real.exp (2 * z.im) := by
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hv)]
      calc _ ≤ C / ‖z‖ * Real.exp z.im := h2
        _ ≤ 2 * (C / ‖z‖ * Real.exp z.im) := by
            have : 0 ≤ C / ‖z‖ * Real.exp z.im := by positivity
            linarith
        _ = 4 * C / s / ‖z‖ * Real.exp (2 * z.im) * (s / 2 * Real.exp (-z.im)) := by
            rw [← hexp2]; field_simp; ring
        _ ≤ _ := by gcongr
    have t2 : ‖u0 * (v0 - v) / (v * v0)‖ ≤ 4 * C / s ^ 2 / ‖z‖ * Real.exp (2 * z.im) := by
      rw [norm_div, norm_mul, norm_mul, div_le_iff₀ (mul_pos (norm_pos_iff.2 hv) (norm_pos_iff.2 hv0')),
        norm_sub_rev, hvn]
      calc _ ≤ Real.exp z.im * (C / ‖z‖ * Real.exp (-z.im)) := by gcongr
        _ ≤ 2 * (Real.exp z.im * (C / ‖z‖ * Real.exp (-z.im))) := by
            have : 0 ≤ Real.exp z.im * (C / ‖z‖ * Real.exp (-z.im)) := by positivity
            linarith
        _ = 4 * C / s ^ 2 / ‖z‖ * Real.exp (2 * z.im) *
            (s / 2 * Real.exp (-z.im) * (s * Real.exp (-z.im))) := by
            rw [← hexp2]; field_simp; ring
        _ ≤ _ := by gcongr
    rw [e4]
    refine (norm_add_le _ _).trans ((add_le_add t1 t2).trans (le_of_eq ?_))
    ring
  rw [e1, e2]
  refine ⟨hmain, ?_⟩
  have t3 : ‖u0 / v0‖ ≤ Real.exp (2 * z.im) := by
    rw [← e2, norm_mul]
    have n1 : ‖cexp (-(2 * I * hankelOmega ν z))‖ = Real.exp (2 * z.im) := by
      rw [show -(2 * I * hankelOmega ν z) = -(I * hankelOmega ν z) + -(I * hankelOmega ν z) by ring,
        Complex.exp_add, norm_mul, (norm_cexp_omega ν z).2, ← Real.exp_add]; congr 1; ring
    have n2 := norm_add_le (1 : ℂ) (cexp (-(2 * I * hankelOmega ν z)))
    rw [n1, norm_one] at n2
    have n3 : 1 ≤ Real.exp (2 * z.im) := Real.one_le_exp (by linarith [hz.2.1])
    norm_num
    linarith
  have t4 := norm_add_le (u / v - u0 / v0) (u0 / v0)
  rw [sub_add_cancel] at t4
  have t5 : (4 * C / s ^ 2 + 4 * C / s) / ‖z‖ ≤ 4 * C / s ^ 2 + 4 * C / s :=
    div_le_self (by positivity) hz1
  have t6 := mul_le_mul_of_nonneg_right t5 (Real.exp_pos (2 * z.im)).le
  linarith

theorem web_main_eq (a ν x y : ℝ) (z : ℂ) : 1 / 2 * (1 + cexp (-(2 * I * hankelOmega ν (a * z)))) *
    (sH0 ν (x * z) * sH0 ν (y * z)) =
      htPh ν / π * cexp (I * (((x + y : ℝ) : ℂ) * z)) +
        1 / π * cexp (I * (((x + y - 2 * a : ℝ) : ℂ) * z)) := by
  have hs : ((√(2 / π) : ℝ) : ℂ) * ((√(2 / π) : ℝ) : ℂ) = 2 / π := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  have e1 : cexp (I * hankelOmega ν (x * z)) * cexp (I * hankelOmega ν (y * z)) =
      htPh ν * cexp (I * (((x + y : ℝ) : ℂ) * z)) := by
    rw [htPh, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; unfold hankelOmega; push_cast; ring
  have e2 : cexp (-(2 * I * hankelOmega ν (a * z))) * (cexp (I * hankelOmega ν (x * z)) *
      cexp (I * hankelOmega ν (y * z))) = cexp (I * (((x + y - 2 * a : ℝ) : ℂ) * z)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; unfold hankelOmega; push_cast; ring
  rw [sH0, sH0]
  linear_combination (1 / 2 * (1 + cexp (-(2 * I * hankelOmega ν (a * z)))) *
    (cexp (I * hankelOmega ν (x * z)) * cexp (I * hankelOmega ν (y * z)))) * hs + 1 / π * e1 +
      1 / π * e2

theorem web_axis_aux {k : ℝ} (q s k1 k2 j : ℝ) {E e : ℂ} (h : E * e = 1) (he : e ≠ 0) (hk : k ≠ 0) :
    I * (E * j / (e * (-I * k)) * ((q : ℂ) * (I * s) * (e * (-I * k1) * (e * (-I * k2))))) =
      ((q * s * k1 * k2 * j / k : ℝ) : ℂ) * I := by
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk
  have hI : (-I)⁻¹ = I := by rw [inv_neg, inv_I, neg_neg]
  have hI4 : I ^ 4 = 1 := I_pow_four
  calc _ = (E * e) * (e * e⁻¹) * I ^ 4 * (-I)⁻¹ * ((q : ℂ) * s * k1 * k2 * j * (k : ℂ)⁻¹) := by
        rw [div_eq_mul_inv, mul_inv, mul_inv]; ring
    _ = _ := by
        rw [h, mul_inv_cancel₀ he, hI4, hI, div_eq_mul_inv]; push_cast; ring

theorem web_quarter {a ν x y : ℝ} (ha : 0 < a) (hν : 0 ≤ ν) (hx : 0 < x) (hy : 0 < y) {R : ℝ}
    (hR : 0 < R) : IntervalIntegrable (fun t : ℝ => webG a ν x y t) volume 0 R ∧
      (∫ t in (0 : ℝ)..R, webG a ν x y t).re =
        -(∫ θ in (0 : ℝ)..π / 2, I * arcPt R θ * webG a ν x y (arcPt R θ)).re := by
  obtain ⟨A, hA0, hA⟩ := exists_inv_hankelH1_small hν ha
  obtain ⟨B, hB0, hB⟩ := exists_small_bound (F := besselJ ν)
    (fun z hz => by
      have e : besselJ ν = cylinderC 1 0 ν := funext fun z => cylinderC_besselJ ν z
      rw [e]; exact (hasDerivAt_cylinderC 1 0 ν (quad_slit hz)).continuousAt.continuousWithinAt)
    (A := (exists_norm_besselJ_disk_le (ρ := ‖(ν : ℂ)‖) (norm_nonneg _)).choose) (e := ν)
    (exists_norm_besselJ_disk_le (ρ := ‖(ν : ℂ)‖) (norm_nonneg _)).choose_spec.1
    (fun z hz hz1 => by
      have := (exists_norm_besselJ_disk_le (ρ := ‖(ν : ℂ)‖) (norm_nonneg _)).choose_spec.2 ν le_rfl z
        hz.2.2 hz1
      rwa [ofReal_re] at this) ha
  obtain ⟨X, hX0, hX⟩ := exists_sH_small ν (δ := 1 / 4) (by norm_num) (by norm_num) hx
  obtain ⟨Y, hY0, hY⟩ := exists_sH_small ν (δ := 1 / 4) (by norm_num) (by norm_num) hy
  have hJd : ∀ z ∈ slitPlane, DifferentiableAt ℂ (besselJ ν) z := fun z hz => by
    have e : besselJ ν = cylinderC 1 0 ν := funext fun z => cylinderC_besselJ ν z
    rw [e]; exact (hasDerivAt_cylinderC 1 0 ν hz).differentiableAt
  refine re_integral_quarter' (g := webG a ν x y) (C := B * A * (X * Y)) (η := 3 / 2)
    (fun z hz => ?_) (fun s hs => ?_) (by norm_num) (fun z hz hz1 => ?_) hR
  · exact ((scaled_differentiableAt hJd ha hz).div
      (scaled_differentiableAt (fun z hz => differentiableAt_hankelH1 ν hz) ha hz)
      (hankelH1_ne_zero_quad ν (quad_mul hz ha))).mul
      ((scaled_differentiableAt (fun z hz => differentiableAt_sH ν hz) hx hz).mul
        (scaled_differentiableAt (fun z hz => differentiableAt_sH ν hz) hy hz))
  · obtain ⟨j, hj⟩ := besselJ_I_mul_real ν (mul_pos ha hs)
    obtain ⟨k, hk0, hk⟩ := hankelH1_I_mul_real ν (mul_pos ha hs)
    obtain ⟨k1, -, hk1⟩ := hankelH1_I_mul_real ν (mul_pos hx hs)
    obtain ⟨k2, -, hk2⟩ := hankelH1_I_mul_real ν (mul_pos hy hs)
    have e : ∀ c : ℝ, (c : ℂ) * (I * s) = I * ((c * s : ℝ) : ℂ) := fun c => by push_cast; ring
    have hIs : I * (s : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hs.ne')
    have hsH : sH ν (x * (I * s)) * sH ν (y * (I * s)) = ((√x * √y : ℝ) : ℂ) * (I * s) *
        (hankelH1 ν (x * (I * s)) * hankelH1 ν (y * (I * s))) := by
      rw [sH, sH, ← half_cpow_mul hx hy hIs]; ring
    have hE : cexp (ν * π * I / 2) * cexp (-(ν * π * I / 2)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hE0 := Complex.exp_ne_zero (-(ν * π * I / 2))
    have hkc : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk0
    rw [webG, hsH, e a, e x, e y, hj, hk, hk1, hk2]
    rw [web_axis_aux _ _ _ _ _ hE hE0 hk0, re_ofReal_mul, I_re, mul_zero]
  · have hn : 0 < ‖z‖ := norm_pos_iff.2 hz.2.2
    have a1 := hB z hz hz1
    have a2 := hA z hz hz1
    have a3 := hX z hz hz1
    have a4 := hY z hz hz1
    rw [abs_of_nonneg hν] at a3 a4
    have e : ‖z‖ ^ (3 / 2 - 1 : ℝ) = ‖z‖ ^ ν * ‖z‖ ^ ν * (‖z‖ ^ (1 / 2 - ν - 1 / 4) *
        ‖z‖ ^ (1 / 2 - ν - 1 / 4)) := by
      rw [← Real.rpow_add hn, ← Real.rpow_add hn, ← Real.rpow_add hn]; congr 1; ring
    rw [webG, div_eq_mul_inv, norm_mul, norm_mul, norm_mul, e]
    calc _ ≤ B * ‖z‖ ^ ν * (A * ‖z‖ ^ ν) * (X * ‖z‖ ^ (1 / 2 - ν - 1 / 4) *
          (Y * ‖z‖ ^ (1 / 2 - ν - 1 / 4))) := by gcongr
      _ = _ := by ring

theorem exists_web_arc {a ν : ℝ} (ha : 0 < a) (hν : 0 ≤ ν) : ∃ C R₀ : ℝ, 0 ≤ C ∧ 1 ≤ R₀ ∧
    ∀ x y R : ℝ, a < x → a < y → R₀ ≤ R →
      |(∫ t in (0 : ℝ)..R, webG a ν x y t).re - htOsc (htPh ν / π) R (x + y) -
        htOsc (1 / π) R (x + y - 2 * a)| ≤ 2 * (Real.exp (-(R * (x + y - 2 * a))) / (x + y - 2 * a)) +
          min (C * (π / 2)) (C * (π / (2 * ((x + y - 2 * a) * R)))) := by
  obtain ⟨C, r, hC0, hr, hC⟩ := exists_ratio_asymp ν
  obtain ⟨B, r', hB0, hr', hB⟩ := exists_sJ_sH_asymp ν
  refine ⟨C / a * (1 + B) ^ 2 + (1 + C) * (B / a * (1 + B) + B / a), max 1 (max r r' / a), by positivity,
    le_max_left _ _, fun x y R hxa hya hR => ?_⟩
  have hR0 : 0 < R := by linarith [(le_max_left _ _).trans hR]
  have hx : 0 < x := ha.trans hxa
  have hy : 0 < y := ha.trans hya
  have hrR : max r r' ≤ a * R := by
    have := (le_max_right _ _).trans hR
    rw [div_le_iff₀ ha] at this; linarith
  have hl1 : 0 < x + y := by linarith
  have hl2 : 0 < x + y - 2 * a := by linarith
  set W : ℝ → ℂ := fun θ => 1 / 2 * (1 + cexp (-(2 * I * hankelOmega ν (a * arcPt R θ)))) *
    (sH0 ν (x * arcPt R θ) * sH0 ν (y * arcPt R θ)) with hW
  set E : ℝ → ℂ := fun θ => I * arcPt R θ * (webG a ν x y (arcPt R θ) - W θ) with hE
  have hEb : ∀ θ ∈ Icc (0 : ℝ) (π / 2), ‖E θ‖ ≤
      (C / a * (1 + B) ^ 2 + (1 + C) * (B / a * (1 + B) + B / a)) *
        Real.exp (-((x + y - 2 * a) * (R * Real.sin θ))) := fun θ hθ => by
    have hz := arcPt_mem hR0 hθ
    have hn := norm_arcPt hR0.le θ
    have n1 : ∀ {c : ℝ}, 0 < c → ‖(c : ℂ) * arcPt R θ‖ = c * R := fun {c} hc => by
      rw [norm_mul, hn, norm_real, Real.norm_of_nonneg hc.le]
    have i1 : ∀ c : ℝ, ((c : ℂ) * arcPt R θ).im = c * (R * Real.sin θ) := fun c => by
      rw [im_ofReal_mul, arcPt_im]
    obtain ⟨a1, a2⟩ := hC _ (quad_mul hz ha) (by rw [n1 ha]; exact (le_max_left _ _).trans hrR)
    have hlarge : ∀ {c : ℝ}, a < c → r' ≤ c * R := fun {c} hc => by
      have := (le_max_right _ _).trans hrR
      nlinarith
    obtain ⟨x1, -, x2, -⟩ := hB _ (quad_mul hz hx) (by rw [n1 hx]; exact hlarge hxa)
    obtain ⟨y1, -, y2, -⟩ := hB _ (quad_mul hz hy) (by rw [n1 hy]; exact hlarge hya)
    have x3 := (norm_sH0_le ν (x * arcPt R θ)).1
    have y3 := (norm_sH0_le ν (y * arcPt R θ)).1
    rw [n1 ha, i1] at a1
    rw [i1] at a2 x2 y2 x3 y3
    rw [n1 hx, i1] at x1
    rw [n1 hy, i1] at y1
    have hs0 : 0 ≤ R * Real.sin θ := by have := hz.2.1; rwa [arcPt_im] at this
    set s := R * Real.sin θ
    have hm : ‖1 / 2 * (1 + cexp (-(2 * I * hankelOmega ν (a * arcPt R θ))))‖ ≤
        (1 + C) * Real.exp (2 * (a * s)) := by
      have m1 : ‖cexp (-(2 * I * hankelOmega ν (a * arcPt R θ)))‖ = Real.exp (2 * (a * s)) := by
        rw [show -(2 * I * hankelOmega ν (a * arcPt R θ)) = -(I * hankelOmega ν (a * arcPt R θ)) +
          -(I * hankelOmega ν (a * arcPt R θ)) by ring, Complex.exp_add, norm_mul,
          (norm_cexp_omega ν _).2, ← Real.exp_add, i1]; congr 1; ring
      have m2 := norm_add_le (1 : ℂ) (cexp (-(2 * I * hankelOmega ν (a * arcPt R θ))))
      rw [m1, norm_one] at m2
      have m3 : 1 ≤ Real.exp (2 * (a * s)) := Real.one_le_exp (by positivity)
      rw [norm_mul]
      norm_num
      nlinarith [mul_nonneg hC0 (Real.exp_pos (2 * (a * s))).le]
    have hex : Real.exp (2 * (a * s)) * (Real.exp (-(x * s)) * Real.exp (-(y * s))) =
        Real.exp (-((x + y - 2 * a) * s)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    set q := besselJ ν (a * arcPt R θ) / hankelH1 ν (a * arcPt R θ)
    set q0 := 1 / 2 * (1 + cexp (-(2 * I * hankelOmega ν (a * arcPt R θ))))
    set X := sH ν (x * arcPt R θ)
    set X0 := sH0 ν (x * arcPt R θ)
    set Y := sH ν (y * arcPt R θ)
    set Y0 := sH0 ν (y * arcPt R θ)
    have e : webG a ν x y (arcPt R θ) - W θ =
        (q - q0) * (X * Y) + q0 * ((X - X0) * Y + X0 * (Y - Y0)) := by
      simp only [hW, webG]; ring
    have bx : B / (x * R) ≤ B / (a * R) := by gcongr
    have bY : B / (y * R) ≤ B / (a * R) := by gcongr
    simp only [hE]
    rw [e, norm_mul, norm_mul, norm_I, one_mul, hn]
    calc _ ≤ R * (C / (a * R) * Real.exp (2 * (a * s)) *
            ((1 + B) * Real.exp (-(x * s)) * ((1 + B) * Real.exp (-(y * s)))) +
          (1 + C) * Real.exp (2 * (a * s)) * (B / (a * R) * Real.exp (-(x * s)) *
            ((1 + B) * Real.exp (-(y * s))) + Real.exp (-(x * s)) *
              (B / (a * R) * Real.exp (-(y * s))))) := by
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hR0.le
          refine add_le_add ?_ ?_
          · rw [norm_mul, norm_mul]; gcongr
          · rw [norm_mul]
            refine mul_le_mul hm ((norm_add_le _ _).trans ?_) (norm_nonneg _) (by positivity)
            rw [norm_mul, norm_mul]
            have x1' := x1.trans (mul_le_mul_of_nonneg_right bx (Real.exp_pos _).le)
            have y1' := y1.trans (mul_le_mul_of_nonneg_right bY (Real.exp_pos _).le)
            gcongr
      _ = (C / a * (1 + B) ^ 2 + (1 + C) * (B / a * (1 + B) + B / a)) *
          (Real.exp (2 * (a * s)) * (Real.exp (-(x * s)) * Real.exp (-(y * s)))) := by
          field_simp
      _ = _ := by rw [hex]
  obtain ⟨j1, j2⟩ := norm_quarter_arc_le hR0 hl2.le (by positivity) hEb
  have j3 := j2 hl2
  obtain ⟨-, hq⟩ := web_quarter ha hν hx hy hR0
  have hac := continuous_arcPt R
  have hcG : IntervalIntegrable (fun θ => I * arcPt R θ * webG a ν x y (arcPt R θ)) volume 0
      (π / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by positivity)]
    refine (continuous_const.mul hac).continuousOn.mul (ContinuousOn.mul ?_ (ContinuousOn.mul ?_ ?_))
    · simp only [div_eq_mul_inv]
      refine ContinuousOn.mul (fun θ hθ => ?_) ((continuousOn_inv_hankelH1 ν).comp (by fun_prop)
        fun θ hθ => quad_mul (arcPt_mem hR0 hθ) ha)
      have e : besselJ ν = cylinderC 1 0 ν := funext fun z => cylinderC_besselJ ν z
      rw [e]
      exact (ContinuousAt.comp (f := fun θ => (a : ℂ) * arcPt R θ) (hasDerivAt_cylinderC 1 0 ν
        (quad_slit (quad_mul (arcPt_mem hR0 hθ) ha))).continuousAt
          (by fun_prop)).continuousWithinAt
    · exact (continuousOn_sH ν).comp (by fun_prop) fun θ hθ => quad_mul (arcPt_mem hR0 hθ) hx
    · exact (continuousOn_sH ν).comp (by fun_prop) fun θ hθ => quad_mul (arcPt_mem hR0 hθ) hy
  have hc1 : IntervalIntegrable (fun θ => I * arcPt R θ *
      ((htPh ν / π) * cexp (I * (((x + y : ℝ) : ℂ) * arcPt R θ)))) volume 0 (π / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun θ => I * arcPt R θ *
      ((1 / π : ℂ) * cexp (I * (((x + y - 2 * a : ℝ) : ℂ) * arcPt R θ)))) volume 0 (π / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hEi : ∫ θ in (0 : ℝ)..π / 2, E θ =
      (∫ θ in (0 : ℝ)..π / 2, I * arcPt R θ * webG a ν x y (arcPt R θ)) -
        ((∫ θ in (0 : ℝ)..π / 2, I * arcPt R θ *
          ((htPh ν / π) * cexp (I * (((x + y : ℝ) : ℂ) * arcPt R θ)))) +
        ∫ θ in (0 : ℝ)..π / 2, I * arcPt R θ *
          ((1 / π : ℂ) * cexp (I * (((x + y - 2 * a : ℝ) : ℂ) * arcPt R θ)))) := by
    rw [← intervalIntegral.integral_add hc1 hc2, ← intervalIntegral.integral_sub hcG (hc1.add hc2)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [hE, hW]
    rw [web_main_eq]; ring
  have k1 := arc_exp (R := R) hl1.ne' (htPh ν / π)
  have k2 := arc_exp (R := R) hl2.ne' (1 / π : ℂ)
  have kd : ∀ {κ : ℂ} {lam : ℝ}, ‖κ‖ ≤ 1 → 0 < lam →
      |(κ * cexp (-(R * (lam : ℂ))) / (I * (lam : ℂ))).re| ≤ Real.exp (-(R * lam)) / lam :=
    fun {κ lam} hκ hl => by
      refine (abs_re_le_norm _).trans ?_
      rw [norm_div, norm_mul, norm_mul, norm_I, one_mul,
        show -((R : ℂ) * (lam : ℂ)) = ((-(R * lam) : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_exp, norm_real, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg hl.le]
      gcongr
      exact mul_le_of_le_one_left (Real.exp_pos _).le hκ
  have hπ1 : 1 / π ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  have k3 := kd (κ := htPh ν / π) (lam := x + y) (by
    rwa [norm_div, norm_hankPh, norm_real, Real.norm_of_nonneg Real.pi_pos.le]) hl1
  have k4 := kd (κ := 1 / π) (lam := x + y - 2 * a) (by
    rwa [norm_div, norm_one, norm_real, Real.norm_of_nonneg Real.pi_pos.le]) hl2
  have k3' : Real.exp (-(R * (x + y))) / (x + y) ≤
      Real.exp (-(R * (x + y - 2 * a))) / (x + y - 2 * a) := by
    gcongr <;> linarith
  have hfin : (∫ t in (0 : ℝ)..R, webG a ν x y t).re - htOsc (htPh ν / π) R (x + y) -
        htOsc (1 / π) R (x + y - 2 * a) =
      -(htPh ν / π * cexp (-(R * ((x + y : ℝ) : ℂ))) / (I * ((x + y : ℝ) : ℂ))).re -
        (1 / π * cexp (-(R * ((x + y - 2 * a : ℝ) : ℂ))) / (I * ((x + y - 2 * a : ℝ) : ℂ))).re -
        (∫ θ in (0 : ℝ)..π / 2, E θ).re := by
    rw [hq, hEi, htOsc, htOsc]
    have k5 := congrArg re k1
    have k6 := congrArg re k2
    simp only [neg_re, sub_re, add_re] at k5 k6 ⊢
    linarith
  rw [hfin]
  have k7 := (abs_re_le_norm (∫ θ in (0 : ℝ)..π / 2, E θ)).trans (le_min j1 j3)
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ?_) k7)
  rw [abs_neg]
  linarith

/-! ### DLMF 10.22.78 -/

theorem web_inversion {a ν : ℝ} (ha : 0 < a) (hν : 0 ≤ ν) {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi a))
    {x δ : ℝ} (hδ : 0 < δ) (hδx : a < x - δ) (hbv : BoundedVariationOn f (Icc (x - δ) (x + δ)))
    {Lp Lm : ℂ} (hp : Tendsto f (𝓝[>] x) (𝓝 Lp)) (hm : Tendsto f (𝓝[<] x) (𝓝 Lm)) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, (webPhi a ν x t : ℂ) *
      ∫ y in Ioi a, (webPhi a ν y t : ℂ) * f y) atTop (𝓝 ((Lp + Lm) / 2)) := by
  have hxa : a < x := by linarith
  have hx : 0 < x := ha.trans hxa
  have hν1 : -1 < ν := by linarith
  have hw1 : ∀ y : ℝ, htWeight ν y = 2 := fun y => by
    rw [htWeight, min_eq_right (by linarith : (0 : ℝ) ≤ ν + 1 / 2), Real.rpow_zero]; norm_num
  have hw : IntegrableOn (fun y => htWeight ν y * ‖f y‖) (Ioi a) := by
    simp only [hw1]; exact hf.norm.const_mul 2
  obtain ⟨C, hC0, hC⟩ := exists_webPhi_bound ha hν
  obtain ⟨K, R₀, hK0, hR₀, hK⟩ := exists_web_arc ha hν
  have hcH : ∀ {u : ℝ × ℝ → ℝ}, ContinuousOn u (Ioi a ×ˢ Ioi 0) →
      MapsTo u (Ioi a ×ˢ Ioi 0) (Ioi 0) →
      ContinuousOn (fun p => hankelH1 ν ((u p : ℝ) : ℂ)) (Ioi a ×ˢ Ioi 0) := fun {u} hu hm p hp =>
    ContinuousAt.comp_continuousWithinAt (g := hankelH1 ν)
      (differentiableAt_hankelH1 ν (Complex.ofReal_mem_slitPlane.2 (hm hp))).continuousAt
      ((Complex.continuous_ofReal.comp_continuousOn hu) p hp)
  have hPc : ContinuousOn (Function.uncurry (webPhi a ν)) (Ioi a ×ˢ Ioi 0) := by
    have c1 : ContinuousOn (fun p : ℝ × ℝ => hankelH1 ν ((a : ℂ) * p.2)) (Ioi a ×ˢ Ioi 0) := by
      have := hcH (u := fun p => a * p.2) (by fun_prop) fun p hp => mul_pos ha hp.2
      simpa only [ofReal_mul] using this
    have c2 : ContinuousOn (fun p : ℝ × ℝ => sH ν ((p.1 : ℂ) * p.2)) (Ioi a ×ˢ Ioi 0) :=
      (continuousOn_sH ν).comp (by fun_prop) fun p hp => by
        rw [← ofReal_mul]; exact ofReal_mem_quad (mul_pos (ha.trans hp.1) hp.2)
    refine ContinuousOn.div (Complex.continuous_im.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn c2).mul c1)) c1.norm fun p hp => ?_
    rw [norm_ne_zero_iff, ← ofReal_mul]
    exact hankelH1_ofReal_ne_zero ν (mul_pos ha hp.2)
  have hGi : ∀ R : ℝ, 0 < R → ∀ y : ℝ, 0 < y →
      IntervalIntegrable (fun t : ℝ => webG a ν x y t) volume 0 R := fun R hR y hy =>
    (web_quarter ha hν hx hy hR).1
  obtain ⟨o1, o2⟩ := tendsto_osc (l := a) (s := x) hx (fun y hy => by linarith) hf (htPh ν / π)
  obtain ⟨o3, o4⟩ := tendsto_osc (l := a) (s := x - 2 * a) (c := x - a) (by linarith)
    (fun y hy => by linarith) hf (1 / π)
  have hosc1 : ∀ R y : ℝ, ((htPh ν / π * cexp (I * (R * (y + x))) / (I * (y + x))).re : ℝ) =
      htOsc (htPh ν / π) R (x + y) := fun R y => by
    rw [htOsc]; push_cast; rw [add_comm (y : ℂ) x]
  have hosc2 : ∀ R y : ℝ, ((1 / π * cexp (I * (R * (y + ((x - 2 * a : ℝ) : ℂ)))) /
      (I * (y + ((x - 2 * a : ℝ) : ℂ)))).re : ℝ) = htOsc (1 / π) R (x + y - 2 * a) := fun R y => by
    rw [htOsc]; push_cast; rw [show (y : ℂ) + (x - 2 * a) = x + y - 2 * a by ring]
  simp only [hosc1] at o1 o2
  simp only [hosc2] at o3 o4
  refine inversion_of_perturb (ν := ν) hν1 ha.le hδ hδx hPc hC0
    (fun y hy t ht => (hC y hy t ht).trans (by rw [hw1]; linarith)) hf hw hbv hp hm
    (P := fun R y => (∫ t in (0 : ℝ)..R, webG a ν x y t).re) (fun R hR y hy => ?_) fun hPi => ?_
  · have hy0 : 0 < y := ha.trans hy
    have h2 := Complex.reCLM.intervalIntegral_comp_comm (hGi R hR y hy0)
    simp only [reCLM_apply] at h2
    have h3 : IntervalIntegrable (fun t : ℝ => (webG a ν x y t).re) volume 0 R :=
      ⟨(hGi R hR y hy0).1.re, (hGi R hR y hy0).2.re⟩
    rw [← h2, htK, ← intervalIntegral.integral_sub (intervalIntegrable_jr_mul hν1 hx hy0 hR.le) h3]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le hR.le] at ht
    exact webPhi_mul ha hx hy0 ht.1
  · set d : ℝ → ℝ → ℝ := fun R y => (∫ t in (0 : ℝ)..R, webG a ν x y t).re -
      htOsc (htPh ν / π) R (x + y) - htOsc (1 / π) R (x + y - 2 * a) with hd
    have hdi : ∀ R : ℝ, 0 < R → IntegrableOn (fun y => f y * (d R y : ℂ)) (Ioi a) := fun R hR =>
      (((hPi R hR).sub (o1 R)).sub (o3 R)).congr (Eventually.of_forall fun y => by
        simp only [hd, Pi.sub_apply]; push_cast; ring)
    have hxa' : 0 < x - a := by linarith
    have hmain := tendsto_dominated_error (x := x) (C := 2 * (1 / (x - a)) + K * (π / 2)) hw (d := d)
      (by filter_upwards [eventually_gt_atTop 0] with R hR using (hdi R hR).aestronglyMeasurable)
      (by
        filter_upwards [eventually_ge_atTop R₀] with R hR y hy _
        have hya : a < y := hy
        have hR0 : 0 < R := by linarith
        refine (hK x y R hxa hya hR).trans ?_
        have h1 : Real.exp (-(R * (x + y - 2 * a))) / (x + y - 2 * a) ≤ 1 / (x - a) := by
          exact div_le_div₀ zero_le_one (Real.exp_le_one_iff.2 (by nlinarith)) hxa' (by linarith)
        have h2 := min_le_left (K * (π / 2)) (K * (π / (2 * ((x + y - 2 * a) * R))))
        have h3 : 0 ≤ 2 * (1 / (x - a)) + K * (π / 2) := by positivity
        rw [hw1]
        linarith)
      (fun y hy _ => by
        have hya : a < y := hy
        have hl : 0 < x + y - 2 * a := by linarith
        have t1 : Tendsto (fun R : ℝ => 2 * (Real.exp (-(R * (x + y - 2 * a))) / (x + y - 2 * a)))
            atTop (𝓝 0) := by
          have := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
            (tendsto_id.atTop_mul_const hl)).div_const (x + y - 2 * a)).const_mul 2
          simpa using this
        have t2 : Tendsto (fun R : ℝ => K * (π / (2 * ((x + y - 2 * a) * R)))) atTop (𝓝 0) := by
          have h1 : Tendsto (fun R : ℝ => 2 * ((x + y - 2 * a) * R)) atTop atTop :=
            (tendsto_id.const_mul_atTop hl).const_mul_atTop two_pos
          simpa using (h1.const_div_atTop π).const_mul K
        have t3 := t1.add t2
        rw [add_zero] at t3
        refine squeeze_zero_norm' ?_ t3
        filter_upwards [eventually_ge_atTop R₀] with R hR
        refine (hK x y R hxa hya hR).trans ?_
        gcongr
        exact min_le_right _ _)
    have hsum := (hmain.add o2).add o4
    rw [add_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    have i12 : IntegrableOn (fun y => f y * (d R y : ℂ) + f y * (htOsc (htPh ν / π) R (x + y) : ℂ))
        (Ioi a) := (hdi R hR).add (o1 R)
    rw [← integral_add (hdi R hR) (o1 R), ← integral_add i12 (o3 R)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hd]; push_cast; ring

theorem webPhi_neg {a ν y t : ℝ} (hy : 0 < y) (ha : 0 < a) (ht : 0 < t) :
    webPhi a (-ν) y t = webPhi a ν y t := by
  have h1 : ∀ z : ℂ, hankelH1 ((-ν : ℝ) : ℂ) z = cexp (((ν * π : ℝ) : ℂ) * I) * hankelH1 ν z :=
    fun z => by rw [ofReal_neg, dlmf_10_4_6_H1]; push_cast; rfl
  have hE : conj (cexp (((ν * π : ℝ) : ℂ) * I)) * cexp (((ν * π : ℝ) : ℂ) * I) = 1 := by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]; norm_num
  rw [webPhi, webPhi, sH, sH, h1, h1, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  congr 2
  simp only [map_mul]
  linear_combination (conj (((y : ℂ) * t) ^ (1 / 2 : ℂ)) * conj (hankelH1 ν (y * t)) *
    hankelH1 ν (a * t)) * hE

theorem webPhi_eq {a ν y t : ℝ} (hy : 0 < y) (ha : 0 < a) (ht : 0 < t) :
    (webPhi a ν y t : ℂ) = (√(y * t) : ℝ) * (besselJ ν (y * t) * besselY ν (a * t) -
      besselY ν (y * t) * besselJ ν (a * t)) / ((‖hankelH1 ν (a * t)‖ : ℝ) : ℂ) := by
  have hyt := mul_pos hy ht
  have hat := mul_pos ha ht
  have hY : ∀ {s : ℝ}, 0 < s → conj (hankelH1 ν s) = besselJ ν s - I * besselY ν s := fun {s} hs => by
    have h := conj_hankelH1_ofReal hs (ν : ℂ)
    rw [conj_ofReal] at h
    rw [h, dlmf_10_4_3_H2]
  have hs : sH ν (y * t) = ((√(y * t) : ℝ) : ℂ) * hankelH1 ν (y * t) := by
    rw [sH, ← ofReal_mul, ofReal_cpow_half_sqrt hyt.le]
  have h1 := hY hyt
  have h2 := hY hat
  rw [ofReal_mul] at h1 h2
  rw [webPhi, ofReal_div]
  congr 1
  rw [im_eq_sub_conj, map_mul, conj_conj, h2, hs, map_mul, conj_ofReal, h1, dlmf_10_4_3_H1,
    dlmf_10_4_3_H1]
  have hI := I_ne_zero
  field_simp
  ring

/-- **DLMF 10.22.78** (the Weber transform), `a > 0`, `ν` real: if `∫_a^∞|f| < ∞` and `f` has bounded
variation near `x > a`, then `∫₀^∞ (xt)^{1/2}(J_ν(xt)Y_ν(at) − Y_ν(xt)J_ν(at))/(J_ν²(at) + Y_ν²(at))·
∫_a^∞ (yt)^{1/2}(J_ν(yt)Y_ν(at) − Y_ν(yt)J_ν(at))f(y)dy dt = ½(f(x+) + f(x−))` (as `lim ∫₀^R`). -/
theorem dlmf_10_22_78 {a : ℝ} (ha : 0 < a) (ν : ℝ) {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi a))
    {x δ : ℝ} (hδ : 0 < δ) (hδx : a < x - δ) (hbv : BoundedVariationOn f (Icc (x - δ) (x + δ)))
    {Lp Lm : ℂ} (hp : Tendsto f (𝓝[>] x) (𝓝 Lp)) (hm : Tendsto f (𝓝[<] x) (𝓝 Lm)) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, (√(x * t) : ℝ) *
      ((besselJ ν (x * t) * besselY ν (a * t) - besselY ν (x * t) * besselJ ν (a * t)) /
        (besselJ ν (a * t) ^ 2 + besselY ν (a * t) ^ 2)) *
      ∫ y in Ioi a, (√(y * t) : ℝ) * (besselJ ν (y * t) * besselY ν (a * t) -
        besselY ν (y * t) * besselJ ν (a * t)) * f y) atTop (𝓝 ((Lp + Lm) / 2)) := by
  have hx : 0 < x := by linarith
  have h : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, (webPhi a ν x t : ℂ) *
      ∫ y in Ioi a, (webPhi a ν y t : ℂ) * f y) atTop (𝓝 ((Lp + Lm) / 2)) := by
    rcases le_total 0 ν with h0 | h0
    · exact web_inversion ha h0 hf hδ hδx hbv hp hm
    · refine (web_inversion ha (by linarith : 0 ≤ -ν) hf hδ hδx hbv hp hm).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with R hR
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
      rw [uIoc_of_le hR] at ht
      rw [webPhi_neg hx ha ht.1]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      beta_reduce
      rw [webPhi_neg (ha.trans hy) ha ht.1]
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
  rw [uIoc_of_le hR] at ht
  have hat := mul_pos ha ht.1
  have hn : ((‖hankelH1 ν (a * t)‖ : ℝ) : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero, norm_ne_zero_iff, ← ofReal_mul]; exact hankelH1_ofReal_ne_zero ν hat
  have hn2 : ((‖hankelH1 ν (a * t)‖ : ℝ) : ℂ) * ((‖hankelH1 ν (a * t)‖ : ℝ) : ℂ) =
      besselJ ν (a * t) ^ 2 + besselY ν (a * t) ^ 2 := by
    have h1 := conj_hankelH1_ofReal hat (ν : ℂ)
    rw [conj_ofReal, ofReal_mul] at h1
    rw [← ofReal_mul, ← sq, ← normSq_eq_norm_sq, ← mul_conj, h1, dlmf_10_4_3_H1, dlmf_10_4_3_H2]
    linear_combination (-(besselY ν (a * t)) ^ 2) * I_sq
  have e3 : ∫ y in Ioi a, (webPhi a ν y t : ℂ) * f y = (((‖hankelH1 ν (a * t)‖ : ℝ) : ℂ))⁻¹ *
      ∫ y in Ioi a, (√(y * t) : ℝ) * (besselJ ν (y * t) * besselY ν (a * t) -
        besselY ν (y * t) * besselJ ν (a * t)) * f y := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    beta_reduce
    rw [webPhi_eq (ha.trans hy) ha ht.1]; ring
  rw [e3, webPhi_eq hx ha ht.1, ← hn2]
  field_simp

/-- `∫₀^∞|f| < ∞` alone does not give 10.22.77 at every point: for `f` equal to `1` at `x = 1` and `0`
elsewhere the right side is `0` at `y = 1`. -/
theorem dlmf_10_22_77_counterexample (ν : ℝ) :
    IntegrableOn (({1} : Set ℝ).indicator fun _ => (1 : ℂ)) (Ioi 0) ∧
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R,
      hankelTransform ν (({1} : Set ℝ).indicator fun _ => (1 : ℂ)) x * besselJ ν (x * (1 : ℝ)) *
        (√(x * 1) : ℝ)) atTop (𝓝 0) ∧
    ({1} : Set ℝ).indicator (fun _ => (1 : ℂ)) 1 ≠ 0 := by
  have h0 : (({1} : Set ℝ).indicator fun _ => (1 : ℂ)) =ᵐ[volume] 0 := by
    have : ∀ᵐ y : ℝ, y ≠ 1 := by simp [ae_iff]
    filter_upwards [this] with y hy
    exact indicator_of_notMem (by simpa using hy) _
  refine ⟨((integrable_zero ℝ ℂ volume).congr h0.symm).integrableOn, ?_, by simp⟩
  have h1 : ∀ x : ℝ, hankelTransform ν (({1} : Set ℝ).indicator fun _ => (1 : ℂ)) x = 0 := fun x => by
    refine (integral_congr_ae ((ae_restrict_of_ae h0).mono fun y hy => ?_)).trans (integral_zero _ _)
    beta_reduce
    rw [hy]; simp
  simp only [h1, zero_mul, intervalIntegral.integral_zero]
  exact tendsto_const_nhds

end Azurite.DLMF
