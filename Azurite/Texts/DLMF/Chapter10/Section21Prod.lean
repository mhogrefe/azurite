/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21Rho

@[expose] public section

/-!
# Even entire functions as products over their zeros

**`even_entire_product`**: let `D` be entire and even with `D(0) ≠ 0`, whose zeros are exactly the
simple zeros `±a_k` (`0 < a₀ < a₁ < ⋯`). If `|D′/D| ≤ B` on circles `|ζ| = R_N` with
`a_N < R_N < a_{N+1}`, `R_N → ∞`, then `D(z) = D(0)∏_k(1 − z²/a_k²)`.

Proof (no Hadamard factorization, no residue theorem): `D = ∏_{k≤N}(ζ² − a_k²)·H_N` with `H_N`
entire (`dslope`), zero-free on `|ζ| ≤ R_N`. `F = H_N′/H_N = D′/D − ∑_{k≤N}2ζ/(ζ² − a_k²)`; by
Cauchy's formula `F(z) − F(0) = (z/2πi)∮F(ζ)/(ζ(ζ − z))`, and the rational parts integrate to `0`
(partial fractions, residues summing to `0`), so `|F(z)| ≤ |z|B/(R_N − |z|)` (`F(0) = 0`: `D` even).
Integrating `F` along `[0, z]`, `H_N(z)/H_N(0) → 1`, i.e. the partial products converge to `D`.
-/

open Filter Topology Set Complex Finset Metric
open scoped Real

namespace Azurite.DLMF

/-! ### Factoring out zeros -/

theorem exists_factor_pair {D : ℂ → ℂ} (hD : Differentiable ℂ D) {a : ℂ} (ha : a ≠ 0)
    (h1 : D a = 0) (h2 : D (-a) = 0) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ z, D z = (z ^ 2 - a ^ 2) * H z := by
  have hds : ∀ {f : ℂ → ℂ} (c : ℂ), Differentiable ℂ f → Differentiable ℂ (dslope f c) :=
    fun {f} c hf z => ((differentiableOn_dslope (s := univ) Filter.univ_mem).2
      hf.differentiableOn).differentiableAt Filter.univ_mem
  set H1 := dslope D a
  have e1 : ∀ z, D z = (z - a) * H1 z := fun z => by
    have := sub_smul_dslope D a z
    rw [h1, sub_zero, smul_eq_mul] at this; exact this.symm
  have hH1a : H1 (-a) = 0 := by
    have := e1 (-a)
    rw [h2] at this
    have hne : -a - a ≠ 0 := by
      intro h; apply ha; linear_combination -h / 2
    exact (mul_eq_zero.1 this.symm).resolve_left hne
  refine ⟨dslope H1 (-a), hds _ (hds _ hD), fun z => ?_⟩
  have e2 : H1 z = (z + a) * dslope H1 (-a) z := by
    have := sub_smul_dslope H1 (-a) z
    rw [hH1a, sub_zero, smul_eq_mul, sub_neg_eq_add] at this; exact this.symm
  rw [e1, e2]; ring

theorem exists_factor_pairs {D : ℂ → ℂ} (hD : Differentiable ℂ D) {a : ℕ → ℝ}
    (hpos : ∀ k, 0 < a k) (hinj : Function.Injective a)
    (hz : ∀ k, D (a k) = 0 ∧ D (-(a k : ℂ)) = 0) (N : ℕ) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧
      ∀ z, D z = (∏ k ∈ range N, (z ^ 2 - (a k : ℂ) ^ 2)) * H z := by
  induction N with
  | zero => exact ⟨D, hD, fun z => by simp⟩
  | succ N ih =>
    obtain ⟨H, hH, hfac⟩ := ih
    have hP : ∀ s : ℂ, s ^ 2 = (a N : ℂ) ^ 2 → ∏ k ∈ range N, (s ^ 2 - (a k : ℂ) ^ 2) ≠ 0 := by
      intro s hs
      rw [prod_ne_zero_iff]
      intro k hk h
      rw [hs, sub_eq_zero, ← ofReal_pow, ← ofReal_pow, ofReal_inj] at h
      have := (pow_left_inj₀ (hpos N).le (hpos k).le two_ne_zero).1 h
      exact (Finset.mem_range.1 hk).ne (hinj this).symm
    have h1 : H (a N) = 0 := by
      have := hfac (a N); rw [(hz N).1] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (hP _ rfl)
    have h2 : H (-(a N : ℂ)) = 0 := by
      have := hfac (-(a N : ℂ)); rw [(hz N).2] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (hP _ (by ring))
    obtain ⟨H', hH', hfac'⟩ := exists_factor_pair hH (ofReal_ne_zero.2 (hpos N).ne') h1 h2
    refine ⟨H', hH', fun z => ?_⟩
    rw [hfac z, hfac' z, prod_range_succ]; ring

/-- The logarithmic derivative splits: `D′/D = ∑_{k<N} 2z/(z² − a_k²) + H′/H` where `D z ≠ 0`. -/
theorem logDeriv_split {D H : ℂ → ℂ} {a : ℕ → ℝ} {N : ℕ} (hH : Differentiable ℂ H)
    (hfac : ∀ z, D z = (∏ k ∈ range N, (z ^ 2 - (a k : ℂ) ^ 2)) * H z) {z : ℂ} (hz : D z ≠ 0) :
    deriv D z / D z = (∑ k ∈ range N, 2 * z / (z ^ 2 - (a k : ℂ) ^ 2)) + deriv H z / H z := by
  have hD : D = fun w => (∏ k ∈ range N, (w ^ 2 - (a k : ℂ) ^ 2)) * H w := funext hfac
  rw [hfac] at hz
  have hP := left_ne_zero_of_mul hz
  have hHz := right_ne_zero_of_mul hz
  have hfk : ∀ k ∈ range N, z ^ 2 - (a k : ℂ) ^ 2 ≠ 0 := fun k hk => (prod_ne_zero_iff.1 hP) k hk
  have h := logDeriv_mul (f := fun w => ∏ k ∈ range N, (w ^ 2 - (a k : ℂ) ^ 2)) (g := H) z hP hHz
    (by fun_prop) (hH z)
  have hp := logDeriv_prod (s := range N) (f := fun k w => w ^ 2 - (a k : ℂ) ^ 2) (x := z) hfk
    (fun k _ => by fun_prop)
  rw [← logDeriv_apply, ← logDeriv_apply, hD]
  rw [show (fun w => (∏ k ∈ range N, (w ^ 2 - (a k : ℂ) ^ 2)) * H w) =
    (fun w => ∏ k ∈ range N, (w ^ 2 - (a k : ℂ) ^ 2)) * H from rfl, h]
  congr 1
  rw [show (fun w => ∏ k ∈ range N, (w ^ 2 - (a k : ℂ) ^ 2)) =
    ∏ k ∈ range N, (fun w => w ^ 2 - (a k : ℂ) ^ 2) by
      funext w; rw [Finset.prod_apply], hp]
  refine sum_congr rfl fun k hk => ?_
  rw [logDeriv_apply]
  have hd : HasDerivAt (fun w : ℂ => w ^ 2 - (a k : ℂ) ^ 2) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).sub_const ((a k : ℂ) ^ 2)
  rw [hd.deriv]

/-! ### Circle integrals -/

theorem circleIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ i ∈ s, ContinuousOn (f i) (sphere 0 R)) :
    (∮ ζ in C(0, R), ∑ i ∈ s, f i ζ) = ∑ i ∈ s, ∮ ζ in C(0, R), f i ζ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [circleIntegral]
  | insert i s hi ih =>
    simp only [sum_insert hi]
    have hfi : ContinuousOn (f i) (sphere 0 R) := hf i (mem_insert_self i s)
    have hfs : ContinuousOn (fun ζ => ∑ j ∈ s, f j ζ) (sphere 0 R) :=
      continuousOn_finsetSum _ fun j hj => hf j (mem_insert_of_mem hj)
    rw [circleIntegral.integral_add (hfi.circleIntegrable hR) (hfs.circleIntegrable hR),
      ih fun j hj => hf j (mem_insert_of_mem hj)]

/-- `∮ 2/((ζ² − a²)(ζ − z)) = 0` when `±a`, `z` (distinct) lie inside the circle. -/
theorem circleIntegral_rational_zero {a z : ℂ} {R : ℝ} (ha : ‖a‖ < R) (hz : ‖z‖ < R)
    (ha0 : a ≠ 0) (h1 : z ≠ a) (h2 : z ≠ -a) :
    (∮ ζ in C(0, R), 2 / ((ζ ^ 2 - a ^ 2) * (ζ - z))) = 0 := by
  have hR : 0 ≤ R := (norm_nonneg _).trans ha.le
  have hab : a ∈ ball (0 : ℂ) R := by simpa using ha
  have hab' : -a ∈ ball (0 : ℂ) R := by simpa using ha
  have hzb : z ∈ ball (0 : ℂ) R := by simpa using hz
  have hza : z - a ≠ 0 := sub_ne_zero.2 h1
  have hza' : z + a ≠ 0 := by intro h; apply h2; linear_combination h
  have e : EqOn (fun ζ => 2 / ((ζ ^ 2 - a ^ 2) * (ζ - z)))
      (fun ζ => (1 / (a * (a - z))) * (ζ - a)⁻¹ + (1 / (a * (a + z))) * (ζ - -a)⁻¹ +
        (2 / (z ^ 2 - a ^ 2)) * (ζ - z)⁻¹) (sphere 0 R) := by
    intro ζ hζ
    have hζn : ‖ζ‖ = R := by simpa using hζ
    have n1 : ζ - a ≠ 0 := fun h => by
      rw [sub_eq_zero] at h; rw [h] at hζn; linarith
    have n2 : ζ - -a ≠ 0 := fun h => by
      rw [sub_eq_zero] at h; rw [h, norm_neg] at hζn; linarith
    have n3 : ζ - z ≠ 0 := fun h => by
      rw [sub_eq_zero] at h; rw [h] at hζn; linarith
    have n2' : ζ + a ≠ 0 := by rwa [sub_neg_eq_add] at n2
    have hza2 : z ^ 2 - a ^ 2 ≠ 0 := by
      rw [show z ^ 2 - a ^ 2 = (z - a) * (z + a) by ring]; exact mul_ne_zero hza hza'
    have hq : ζ ^ 2 - a ^ 2 = (ζ - a) * (ζ + a) := by ring
    have hpz : a + z ≠ 0 := by rwa [add_comm]
    have hmz : a - z ≠ 0 := by intro h; apply hza; linear_combination -h
    simp only
    rw [hq, sub_neg_eq_add]
    field_simp
    ring
  have hci : ∀ (c p : ℂ), ‖p‖ < R → CircleIntegrable (fun ζ => c * (ζ - p)⁻¹) 0 R := by
    intro c p hp
    refine (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ h => ?_)).circleIntegrable hR
    have hζn : ‖ζ‖ = R := by simpa using hζ
    simp only [Pi.sub_apply, id] at h; rw [sub_eq_zero] at h; rw [h] at hζn; linarith
  have hna : ‖-a‖ < R := by rwa [norm_neg]
  set c1 := 1 / (a * (a - z))
  set c2 := 1 / (a * (a + z))
  set c3 := 2 / (z ^ 2 - a ^ 2)
  rw [circleIntegral.integral_congr hR e, circleIntegral.integral_add
    (f := fun ζ => c1 * (ζ - a)⁻¹ + c2 * (ζ - -a)⁻¹) (g := fun ζ => c3 * (ζ - z)⁻¹)
    ((hci c1 _ ha).add (hci c2 _ hna)) (hci c3 _ hz),
    circleIntegral.integral_add (f := fun ζ => c1 * (ζ - a)⁻¹) (g := fun ζ => c2 * (ζ - -a)⁻¹)
      (hci c1 _ ha) (hci c2 _ hna),
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
    circleIntegral.integral_const_mul, circleIntegral.integral_sub_inv_of_mem_ball hab,
    circleIntegral.integral_sub_inv_of_mem_ball hab', circleIntegral.integral_sub_inv_of_mem_ball hzb]
  have hza2 : z ^ 2 - a ^ 2 ≠ 0 := by
    rw [show z ^ 2 - a ^ 2 = (z - a) * (z + a) by ring]; exact mul_ne_zero hza hza'
  have ha_z : a - z ≠ 0 := by intro h; apply hza; linear_combination -h
  have hapz : a + z ≠ 0 := by rwa [add_comm]
  simp only [c1, c2, c3]
  field_simp
  ring

/-! ### The Cauchy estimate for `H′/H` -/

theorem logDerivH_bound {D H : ℂ → ℂ} {a : ℕ → ℝ} {N : ℕ} {R B : ℝ} (hR : 0 < R)
    (hH : Differentiable ℂ H) (hfac : ∀ z, D z = (∏ k ∈ range N, (z ^ 2 - (a k : ℂ) ^ 2)) * H z)
    (hHne : ∀ ζ ∈ closedBall (0 : ℂ) R, H ζ ≠ 0)
    (hcirc : ∀ ζ : ℂ, ‖ζ‖ = R → D ζ ≠ 0 ∧ ‖deriv D ζ / D ζ‖ ≤ B)
    (ha : ∀ k < N, 0 < a k ∧ a k < R) (hD0 : D 0 ≠ 0) (hD'0 : deriv D 0 = 0) :
    ∀ z ∈ ball (0 : ℂ) R, ‖deriv H z / H z‖ ≤ ‖z‖ * B / (R - ‖z‖) := by
  set F := fun ζ => deriv H ζ / H ζ with hFdef
  have hDd : Differentiable ℂ D := by
    have e : D = fun w => (∏ k ∈ range N, (w ^ 2 - (a k : ℂ) ^ 2)) * H w := funext hfac
    rw [e]; fun_prop
  have hHd' : Differentiable ℂ (deriv H) := fun w =>
    ((hH.differentiableOn.deriv isOpen_univ) w (mem_univ w)).differentiableAt Filter.univ_mem
  have hDd' : Differentiable ℂ (deriv D) := fun w =>
    ((hDd.differentiableOn.deriv isOpen_univ) w (mem_univ w)).differentiableAt Filter.univ_mem
  have hFat : ∀ ζ ∈ closedBall (0 : ℂ) R, DifferentiableAt ℂ F ζ := fun ζ hζ =>
    (hHd' ζ).div (hH ζ) (hHne ζ hζ)
  have hFc : DiffContOnCl ℂ F (ball 0 R) :=
    ⟨fun ζ hζ => (hFat ζ (ball_subset_closedBall hζ)).differentiableWithinAt, by
      rw [closure_ball 0 hR.ne']
      exact fun ζ hζ => (hFat ζ hζ).continuousAt.continuousWithinAt⟩
  have hF0 : F 0 = 0 := by
    have := logDeriv_split hH hfac hD0
    rw [hD'0, zero_div] at this
    simp only [mul_zero, zero_div, sum_const_zero, zero_add] at this
    exact this.symm
  have hR0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  -- the exceptional points
  set S : Finset ℂ := insert 0 ((range N).image (fun k => (a k : ℂ)) ∪
    (range N).image (fun k => -(a k : ℂ)))
  have main : ∀ z ∈ ball (0 : ℂ) R, z ∉ S → ‖F z‖ ≤ ‖z‖ * B / (R - ‖z‖) := by
    intro z hz hzS
    have hzR : ‖z‖ < R := by simpa using hz
    have hz0 : z ≠ 0 := fun h => hzS (by simp [S, h])
    have hzak : ∀ k < N, z ≠ a k ∧ z ≠ -(a k : ℂ) := fun k hk => ⟨fun h => hzS (by
      simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range]; exact Or.inr (Or.inl ⟨k, hk, h.symm⟩)),
      fun h => hzS (by
      simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range]; exact Or.inr (Or.inr ⟨k, hk, h.symm⟩))⟩
    -- Cauchy
    have c1 := hFc.circleIntegral_sub_inv_smul hz
    have c0 := hFc.circleIntegral_sub_inv_smul hR0
    simp only [smul_eq_mul, sub_zero] at c1 c0
    have hsph : ∀ ζ ∈ sphere (0 : ℂ) R, ζ ≠ 0 ∧ ζ - z ≠ 0 := fun ζ hζ => by
      have hζn : ‖ζ‖ = R := by simpa using hζ
      refine ⟨fun h => by rw [h, norm_zero] at hζn; linarith, fun h => ?_⟩
      rw [sub_eq_zero] at h; rw [h] at hζn; linarith
    have hcF : ContinuousOn F (sphere 0 R) := fun ζ hζ =>
      (hFat ζ (sphere_subset_closedBall hζ)).continuousAt.continuousWithinAt
    have hcinv : ∀ w ∈ ball (0 : ℂ) R, ContinuousOn (fun ζ => (ζ - w)⁻¹) (sphere 0 R) :=
      fun w hw => (continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ h => by
        have hζn : ‖ζ‖ = R := by simpa using hζ
        have hwn : ‖w‖ < R := by simpa using hw
        have h' : ζ = w := by simpa [sub_eq_zero] using h
        rw [h'] at hζn; linarith
    have hI : (∮ ζ in C(0, R), F ζ / (ζ * (ζ - z))) = z⁻¹ * (2 * π * I * F z) := by
      have e : EqOn (fun ζ => F ζ / (ζ * (ζ - z)))
          (fun ζ => z⁻¹ * ((ζ - z)⁻¹ * F ζ) - z⁻¹ * (ζ⁻¹ * F ζ)) (sphere 0 R) := by
        intro ζ hζ
        obtain ⟨h1, h2⟩ := hsph ζ hζ
        field_simp
        ring
      have i1 : CircleIntegrable (fun ζ => z⁻¹ * ((ζ - z)⁻¹ * F ζ)) 0 R :=
        (continuousOn_const.mul ((hcinv z hz).mul hcF)).circleIntegrable hR.le
      have i2 : CircleIntegrable (fun ζ => z⁻¹ * (ζ⁻¹ * F ζ)) 0 R :=
        (continuousOn_const.mul ((continuousOn_id.inv₀ fun ζ hζ => (hsph ζ hζ).1).mul hcF)).circleIntegrable hR.le
      rw [circleIntegral.integral_congr hR.le e, circleIntegral.integral_sub i1 i2,
        circleIntegral.integral_const_mul, circleIntegral.integral_const_mul, c1, c0, hF0]
      ring
    -- the rational parts vanish
    have hsplit : EqOn (fun ζ => F ζ / (ζ * (ζ - z)))
        (fun ζ => deriv D ζ / D ζ / (ζ * (ζ - z)) -
          ∑ k ∈ range N, 2 / ((ζ ^ 2 - (a k : ℂ) ^ 2) * (ζ - z))) (sphere 0 R) := by
      intro ζ hζ
      obtain ⟨h1, h2⟩ := hsph ζ hζ
      have hDζ := (hcirc ζ (by simpa using hζ)).1
      have := logDeriv_split hH hfac hDζ
      have hfk : ∀ k ∈ range N, ζ ^ 2 - (a k : ℂ) ^ 2 ≠ 0 := by
        intro k hk h
        rw [hfac ζ, prod_eq_zero (i := k) hk h, zero_mul] at hDζ; exact hDζ rfl
      simp only [hFdef]
      rw [this, add_div, Finset.sum_div]
      have ht : ∀ k ∈ range N, 2 * ζ / (ζ ^ 2 - (a k : ℂ) ^ 2) / (ζ * (ζ - z)) =
          2 / ((ζ ^ 2 - (a k : ℂ) ^ 2) * (ζ - z)) := fun k hk => by
        have := hfk k hk; field_simp
      rw [Finset.sum_congr rfl ht]; ring
    have hqne : ∀ k ∈ range N, ∀ ζ ∈ sphere (0 : ℂ) R, (ζ ^ 2 - (a k : ℂ) ^ 2) * (ζ - z) ≠ 0 := by
      intro k hk ζ hζ
      have hζn : ‖ζ‖ = R := by simpa using hζ
      obtain ⟨hk0, hkR⟩ := ha k (Finset.mem_range.1 hk)
      refine mul_ne_zero (fun h => ?_) (hsph ζ hζ).2
      have h2 : ‖ζ‖ ^ 2 = a k ^ 2 := by
        have := congrArg norm (sub_eq_zero.1 h)
        rwa [norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk0.le] at this
      rw [hζn] at h2
      nlinarith
    have hrc : ∀ k ∈ range N, ContinuousOn (fun ζ => 2 / ((ζ ^ 2 - (a k : ℂ) ^ 2) * (ζ - z)))
        (sphere 0 R) := fun k hk =>
      continuousOn_const.div (by fun_prop) (hqne k hk)
    have hLc : ContinuousOn (fun ζ => deriv D ζ / D ζ / (ζ * (ζ - z))) (sphere 0 R) :=
      ((hDd'.continuous.continuousOn).div hDd.continuous.continuousOn
        fun ζ hζ => (hcirc ζ (by simpa using hζ)).1).div (by fun_prop)
        fun ζ hζ => mul_ne_zero (hsph ζ hζ).1 (hsph ζ hζ).2
    have hrat : ∀ k ∈ range N, (∮ ζ in C(0, R), 2 / ((ζ ^ 2 - (a k : ℂ) ^ 2) * (ζ - z))) = 0 := by
      intro k hk
      obtain ⟨hk0, hkR⟩ := ha k (Finset.mem_range.1 hk)
      exact circleIntegral_rational_zero (by rwa [Complex.norm_real, Real.norm_of_nonneg hk0.le])
        hzR (ofReal_ne_zero.2 hk0.ne') (hzak k (Finset.mem_range.1 hk)).1
        (hzak k (Finset.mem_range.1 hk)).2
    have hI2 : (∮ ζ in C(0, R), F ζ / (ζ * (ζ - z))) =
        ∮ ζ in C(0, R), deriv D ζ / D ζ / (ζ * (ζ - z)) := by
      rw [circleIntegral.integral_congr hR.le hsplit, circleIntegral.integral_sub
        (hLc.circleIntegrable hR.le) ((continuousOn_finsetSum _ hrc).circleIntegrable hR.le),
        circleIntegral_finset_sum _ hR.le hrc, Finset.sum_eq_zero hrat, sub_zero]
    have hB : 0 ≤ B := le_trans (norm_nonneg _) (hcirc (R : ℂ) (by simp [hR.le])).2
    have hbound : ‖∮ ζ in C(0, R), deriv D ζ / D ζ / (ζ * (ζ - z))‖ ≤
        2 * π * R * (B / (R * (R - ‖z‖))) := by
      refine circleIntegral.norm_integral_le_of_norm_le_const hR.le fun ζ hζ => ?_
      have hζn : ‖ζ‖ = R := by simpa using hζ
      have hd : R - ‖z‖ ≤ ‖ζ - z‖ := by
        have := norm_sub_norm_le ζ z; rw [hζn] at this; exact this
      have hpos : 0 < R - ‖z‖ := by linarith
      rw [norm_div, norm_mul, hζn]
      exact div_le_div₀ hB (hcirc ζ hζn).2 (by positivity) (mul_le_mul_of_nonneg_left hd hR.le)
    rw [hI2] at hI
    have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz0
    have hFz : F z = z * (2 * π * I)⁻¹ * ∮ ζ in C(0, R), deriv D ζ / D ζ / (ζ * (ζ - z)) := by
      rw [hI]; field_simp
    rw [hFz, norm_mul, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hpos : 0 < R - ‖z‖ := by linarith
    calc ‖z‖ * (2 * π)⁻¹ * ‖∮ ζ in C(0, R), deriv D ζ / D ζ / (ζ * (ζ - z))‖
        ≤ ‖z‖ * (2 * π)⁻¹ * (2 * π * R * (B / (R * (R - ‖z‖)))) := by
          gcongr
      _ = ‖z‖ * B / (R - ‖z‖) := by field_simp
  -- the exceptional points, by continuity
  intro z hz
  by_cases hzS : z ∈ S
  · have hzR : ‖z‖ < R := by simpa using hz
    have hg : Tendsto (fun y => ‖F y‖) (𝓝[≠] z) (𝓝 ‖F z‖) :=
      ((hFat z (ball_subset_closedBall hz)).continuousAt.norm).tendsto.mono_left nhdsWithin_le_nhds
    have hh : Tendsto (fun y : ℂ => ‖y‖ * B / (R - ‖y‖)) (𝓝[≠] z) (𝓝 (‖z‖ * B / (R - ‖z‖))) := by
      refine (ContinuousAt.tendsto ?_).mono_left nhdsWithin_le_nhds
      exact ((continuous_norm.mul continuous_const).continuousAt).div
        (continuous_const.sub continuous_norm).continuousAt (by linarith)
    refine le_of_tendsto_of_tendsto hg hh ?_
    have hball : ∀ᶠ y in 𝓝[≠] z, y ∈ ball (0 : ℂ) R :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz)
    have hS : ∀ᶠ y in 𝓝[≠] z, ∀ s ∈ S, y ≠ s := by
      refine (Filter.eventually_all_finset S).2 fun s _ => ?_
      by_cases hsz : s = z
      · subst hsz; exact self_mem_nhdsWithin
      · exact (eventually_ne_nhds (Ne.symm hsz)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hball, hS] with y hy hyS
    exact main y hy fun h => hyS y h rfl
  · exact main z hz hzS

/-! ### Integrating `H′/H` along `[0, z]` -/

theorem gronwallBound_zero_self {K : ℝ} : gronwallBound 0 K K 1 = Real.exp K - 1 := by
  by_cases hK : K = 0
  · subst hK; simp [gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hK]; field_simp; ring

/-- `|H(z)/H(0) − 1| ≤ e^{|z|M} − 1` if `|H′/H| ≤ M` on `[0, z]`. -/
theorem ratio_sub_one_le {H : ℂ → ℂ} (hH : Differentiable ℂ H) {z : ℂ} {M : ℝ} (hM0 : 0 ≤ M)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, H (t * z) ≠ 0)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv H (t * z) / H (t * z)‖ ≤ M) :
    ‖H z / H 0 - 1‖ ≤ Real.exp (‖z‖ * M) - 1 := by
  have h0 : H 0 ≠ 0 := by simpa using hne 0 ⟨le_rfl, zero_le_one⟩
  set w := fun t : ℝ => H (t * z) / H 0 - 1
  have hd : ∀ t : ℝ, HasDerivAt w (deriv H (t * z) * z / H 0) t := by
    intro t
    have h2 : HasDerivAt (fun u : ℂ => u * z) z (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).mul_const z
    have h1 : HasDerivAt (fun u : ℂ => H (u * z)) (deriv H (t * z) * z) (t : ℂ) :=
      (hH (t * z)).hasDerivAt.comp (t : ℂ) h2
    have := (h1.comp_ofReal).div_const (H 0) |>.sub_const 1
    simpa [w] using this
  have hb := norm_le_gronwallBound_of_norm_deriv_right_le (f := w) (a := 0) (b := 1)
    (δ := 0) (K := ‖z‖ * M) (ε := ‖z‖ * M)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
    (by simp [w, div_self h0]) (by
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
      have hHt := hne t ht'
      have e : deriv H (t * z) * z / H 0 = z * (deriv H (t * z) / H (t * z)) * (w t + 1) := by
        simp only [w]; field_simp; ring
      rw [e, norm_mul, norm_mul]
      have hw1 : ‖w t + 1‖ ≤ ‖w t‖ + 1 := by
        have := norm_add_le (w t) 1; rwa [norm_one] at this
      calc ‖z‖ * ‖deriv H (t * z) / H (t * z)‖ * ‖w t + 1‖ ≤ ‖z‖ * M * (‖w t‖ + 1) := by
            gcongr; exact hM t ht'
        _ = ‖z‖ * M * ‖w t‖ + ‖z‖ * M := by ring)
    1 ⟨zero_le_one, le_rfl⟩
  rw [sub_zero, gronwallBound_zero_self] at hb
  simpa [w] using hb

/-! ### The product -/

theorem deriv_zero_of_even {D : ℂ → ℂ} (hD : Differentiable ℂ D) (heven : ∀ z, D (-z) = D z) :
    deriv D 0 = 0 := by
  have h1 : HasDerivAt (fun w => D (-w)) (deriv D (-0) * (-1)) 0 :=
    (hD (-0)).hasDerivAt.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
  rw [neg_zero] at h1
  have e : (fun w => D (-w)) = D := funext heven
  rw [e] at h1
  have := h1.deriv
  linear_combination this / 2

/-- **Even entire functions as products over their zeros.** -/
theorem even_entire_product {D : ℂ → ℂ} (hD : Differentiable ℂ D) (heven : ∀ z, D (-z) = D z)
    (hD0 : D 0 ≠ 0) {a : ℕ → ℝ} (hpos : ∀ k, 0 < a k) (hmono : StrictMono a)
    (hroot : ∀ k, D (a k) = 0) (hzero : ∀ z, D z = 0 → ∃ k, z = a k ∨ z = -(a k : ℂ))
    (hsimple : ∀ k, deriv D (a k) ≠ 0) {R : ℕ → ℝ} {B : ℝ}
    (hR : ∀ᶠ N in atTop, a N < R N ∧ R N < a (N + 1) ∧
      ∀ ζ : ℂ, ‖ζ‖ = R N → ‖deriv D ζ / D ζ‖ ≤ B)
    (hRinf : Tendsto R atTop atTop) (z : ℂ) :
    Tendsto (fun N => D 0 * ∏ k ∈ range N, (1 - z ^ 2 / (a k : ℂ) ^ 2)) atTop (𝓝 (D z)) := by
  have hD'0 := deriv_zero_of_even hD heven
  have hroot' : ∀ k, D (a k) = 0 ∧ D (-(a k : ℂ)) = 0 := fun k => ⟨hroot k, by rw [heven]; exact hroot k⟩
  -- the derivative is odd
  have hodd : ∀ c, deriv D (-c) = -deriv D c := by
    intro c
    have h1 : HasDerivAt (fun w => D (-w)) (deriv D (-c) * (-1)) c :=
      (hD (-c)).hasDerivAt.comp c (hasDerivAt_neg c)
    rw [funext heven] at h1
    rw [h1.deriv]; ring
  -- `K_N → 0`
  set K : ℕ → ℝ := fun N => ‖z‖ * (‖z‖ * B / (R N - ‖z‖))
  have hK : Tendsto K atTop (𝓝 0) := by
    have h1 : Tendsto (fun N => R N - ‖z‖) atTop atTop := tendsto_atTop_add_const_right _ _ hRinf
    have h2 := (h1.inv_tendsto_atTop).const_mul (‖z‖ * (‖z‖ * B))
    rw [mul_zero] at h2
    refine h2.congr fun N => ?_
    simp only [K, div_eq_mul_inv, Pi.inv_apply]; ring
  have hδ : Tendsto (fun N => Real.exp (K N) - 1) atTop (𝓝 0) := by
    have := ((Real.continuous_exp.tendsto 0).comp hK).sub_const 1
    simpa using this
  -- the main estimate, for `N + 1` factors
  have key : ∀ᶠ N in atTop, Real.exp (K N) - 1 ≤ 1 / 2 →
      ‖D 0 * ∏ k ∈ range (N + 1), (1 - z ^ 2 / (a k : ℂ) ^ 2) - D z‖ ≤
        ‖D z‖ * (2 * (Real.exp (K N) - 1)) := by
    filter_upwards [hR, hRinf.eventually (eventually_gt_atTop (2 * ‖z‖ + 1))] with N hN hRN
    obtain ⟨haN, hRa, hBd⟩ := hN
    obtain ⟨H, hH, hfac⟩ := exists_factor_pairs hD hpos hmono.injective hroot' (N + 1)
    have hRpos : 0 < R N := lt_trans (hpos N) haN
    have hzR : ‖z‖ < R N := by linarith [norm_nonneg z]
    have hzeroN : ∀ ζ : ℂ, ‖ζ‖ ≤ R N → D ζ = 0 → ∃ k < N + 1, ζ = a k ∨ ζ = -(a k : ℂ) := by
      intro ζ hζ h
      obtain ⟨k, hk⟩ := hzero ζ h
      refine ⟨k, ?_, hk⟩
      have hak : a k ≤ R N := by
        rcases hk with rfl | rfl
        · simpa [Complex.norm_real, abs_of_pos (hpos k)] using hζ
        · simpa [Complex.norm_real, abs_of_pos (hpos k)] using hζ
      by_contra hk'
      have : a (N + 1) ≤ a k := hmono.monotone (by omega)
      linarith
    have hHne : ∀ ζ ∈ closedBall (0 : ℂ) (R N), H ζ ≠ 0 := by
      intro ζ hζ hH0
      have hζ' : ‖ζ‖ ≤ R N := by simpa using hζ
      have hDζ : D ζ = 0 := by rw [hfac ζ, hH0, mul_zero]
      obtain ⟨k, hk, hkz⟩ := hzeroN ζ hζ' hDζ
      have hP : ∏ j ∈ range (N + 1), (ζ ^ 2 - (a j : ℂ) ^ 2) = 0 :=
        prod_eq_zero (Finset.mem_range.2 hk) (by rcases hkz with rfl | rfl <;> ring)
      -- then `D′(ζ) = 0`
      have hd : HasDerivAt D (deriv (fun w => ∏ j ∈ range (N + 1), (w ^ 2 - (a j : ℂ) ^ 2)) ζ * H ζ +
          (∏ j ∈ range (N + 1), (ζ ^ 2 - (a j : ℂ) ^ 2)) * deriv H ζ) ζ := by
        rw [show D = fun w => (∏ j ∈ range (N + 1), (w ^ 2 - (a j : ℂ) ^ 2)) * H w from funext hfac]
        exact (DifferentiableAt.hasDerivAt (by fun_prop)).mul (hH ζ).hasDerivAt
      rw [hH0, hP, mul_zero, zero_mul, add_zero] at hd
      rcases hkz with rfl | rfl
      · exact hsimple k hd.deriv
      · exact hsimple k (by rw [← neg_eq_zero, ← hodd, hd.deriv])
    have hcirc : ∀ ζ : ℂ, ‖ζ‖ = R N → D ζ ≠ 0 ∧ ‖deriv D ζ / D ζ‖ ≤ B := by
      intro ζ hζ
      refine ⟨fun h => ?_, hBd ζ hζ⟩
      obtain ⟨k, hk, hkz⟩ := hzeroN ζ hζ.le h
      have : a k = R N := by
        rcases hkz with rfl | rfl
        · simpa [Complex.norm_real, abs_of_pos (hpos k)] using hζ
        · simpa [Complex.norm_real, abs_of_pos (hpos k)] using hζ
      have : a k ≤ a N := hmono.monotone (by omega)
      linarith
    have ha' : ∀ k < N + 1, 0 < a k ∧ a k < R N := fun k hk =>
      ⟨hpos k, lt_of_le_of_lt (hmono.monotone (by omega)) haN⟩
    have hFb := logDerivH_bound hRpos hH hfac hHne hcirc ha' hD0 hD'0
    have hB : 0 ≤ B := le_trans (norm_nonneg _) (hBd (R N : ℂ) (by simp [hRpos.le]))
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ‖(t : ℂ) * z‖ ≤ ‖z‖ := fun t ht => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hratio := ratio_sub_one_le hH (M := ‖z‖ * B / (R N - ‖z‖))
      (div_nonneg (mul_nonneg (norm_nonneg _) hB) (by linarith))
      (fun t ht => hHne _ (mem_closedBall_zero_iff.2 ((hseg t ht).trans hzR.le)))
      (fun t ht => by
        have hb := hFb _ (mem_ball_zero_iff.2 (lt_of_le_of_lt (hseg t ht) hzR))
        refine hb.trans ?_
        have h1 := hseg t ht
        have hpos' : 0 < R N - ‖z‖ := by linarith
        have hpos'' : 0 < R N - ‖(t : ℂ) * z‖ := by linarith
        rw [div_le_div_iff₀ hpos'' hpos']
        have := mul_le_mul_of_nonneg_right h1 (mul_nonneg hB hRpos.le)
        nlinarith)
    -- the identity
    have hH0 : H 0 ≠ 0 := hHne 0 (by simp [hRpos.le])
    have hHz : H z ≠ 0 := hHne z (by simpa using hzR.le)
    have hP0 : D 0 = (∏ k ∈ range (N + 1), (-(a k : ℂ) ^ 2)) * H 0 := by rw [hfac 0]; simp
    have hident : D 0 * ∏ k ∈ range (N + 1), (1 - z ^ 2 / (a k : ℂ) ^ 2) = D z * (H 0 / H z) := by
      rw [hP0, hfac z]
      have hak : ∀ k, (a k : ℂ) ≠ 0 := fun k => ofReal_ne_zero.2 (hpos k).ne'
      rw [mul_comm (∏ k ∈ range (N + 1), (-(a k : ℂ) ^ 2)) (H 0), mul_assoc, ← prod_mul_distrib]
      rw [show (∏ k ∈ range (N + 1), (-(a k : ℂ) ^ 2 * (1 - z ^ 2 / (a k : ℂ) ^ 2))) =
          ∏ k ∈ range (N + 1), (z ^ 2 - (a k : ℂ) ^ 2) from
        prod_congr rfl fun k _ => by have := hak k; field_simp; ring]
      field_simp
    rw [hident]
    set δ := ‖H z / H 0 - 1‖
    have hδle : δ ≤ Real.exp (K N) - 1 := hratio
    intro hhalf
    have hδ2 : δ ≤ 1 / 2 := hδle.trans hhalf
    have hq : ‖H z / H 0‖ ≥ 1 / 2 := by
      have := norm_sub_norm_le (1 : ℂ) (1 - H z / H 0)
      rw [sub_sub_cancel, norm_one, norm_sub_rev] at this
      linarith
    have e : H 0 / H z - 1 = -(H z / H 0 - 1) / (H z / H 0) := by field_simp; ring
    rw [show D z * (H 0 / H z) - D z = D z * (H 0 / H z - 1) by ring, norm_mul, e, norm_div,
      norm_neg]
    gcongr
    calc δ / ‖H z / H 0‖ ≤ δ / (1 / 2) := by gcongr
      _ = 2 * δ := by ring
      _ ≤ 2 * (Real.exp (K N) - 1) := by linarith
  -- conclude
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero_norm' (a := fun N => ‖D z‖ * (2 * (Real.exp (K N) - 1))) ?_ ?_)
  · have hev : ∀ᶠ N in atTop, Real.exp (K N) - 1 ≤ 1 / 2 :=
      hδ.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [key, hev] with N h1 h2
    rw [norm_norm]; exact h1 h2
  · have := (hδ.const_mul 2).const_mul ‖D z‖
    simpa using this

end Azurite.DLMF
