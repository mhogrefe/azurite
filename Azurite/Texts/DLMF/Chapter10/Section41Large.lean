/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20Even
public import Azurite.Texts.DLMF.Chapter10.Section41Unif

@[expose] public section

/-!
# DLMF §10.41(iv): double asymptotic properties (10.41.12, 10.41.13)

For fixed `ν > 0` the expansions 10.41.3–10.41.6 hold as `z → ∞`, with error `O(z^{−ℓ})` after `ℓ` terms:
`K_ν(νz)`, `K_ν′(νz)` for `|ph z| ≤ 3π/2 − δ`, `I_ν(νz)`, `I_ν′(νz)` for `|ph z| ≤ ½π − δ`.

* On the positive axis, by the ray comparison of §10.41(iii) (`debye_compare_raw`), since the residual is
  `O(p^{N+1}) = O(z^{−N−1})`: `U_k(p)` is divisible by `p^k` (`X_pow_dvd_debyeUPoly`).
* With `t = 1/z`, the normalized `K_ν(νz)` is `A(t)` times the series of 10.40.2, `A` analytic at `t = 0`, and the truncated
  series in `U_k(p)` is analytic in `t` too. So the error is `h(t) + O(t^ℓ)` in the whole sector of 10.40.2, `h` analytic,
  and the bound on the positive axis forces `h = O(t^ℓ)` (`norm_le_of_real_bound`). DLMF argues by the uniqueness of asymptotic
  expansions.
* `I_ν` is the same `h` at `−t` (`U_k(−p) = (−1)^kU_k(p)`).

For `|z| > 1` the continuations of `(1 + z²)^{¼}`, `η`, `p` from the positive axis are explicit on the log surface: `debyeSM`,
`debyeSEta`, `debyeSP` (`debyeS_eq`).
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### Divisibility and parity of the coefficients -/

theorem X_pow_dvd_debyeUPoly (k : ℕ) : Polynomial.X ^ k ∣ debyeUPoly k ∧
    Polynomial.X ^ k ∣ Polynomial.derivative (debyeUPoly (k + 1)) := by
  have step : ∀ k, Polynomial.X ^ k ∣ debyeUPoly k → Polynomial.X ^ k ∣ Polynomial.derivative (debyeUPoly (k + 1)) :=
      fun k h => by
    rw [derivative_debyeUPoly_succ]
    refine dvd_add (Dvd.dvd.mul_left ?_ _) (Dvd.dvd.mul_left (Dvd.dvd.mul_left h _) _)
    obtain ⟨Q, hQ⟩ := h
    have h1 : Polynomial.X ^ (k + 1) ∣ Polynomial.X ^ 2 * (1 - Polynomial.X ^ 2) * Polynomial.derivative (debyeUPoly k) := by
      rcases k with _ | k
      · exact ⟨Polynomial.X * (1 - Polynomial.X ^ 2) * Polynomial.derivative (debyeUPoly 0), by ring⟩
      · refine ⟨(1 - Polynomial.X ^ 2) * (Polynomial.C ((k + 1 : ℕ) : ℝ) * Q + Polynomial.X * Polynomial.derivative Q), ?_⟩
        rw [hQ, Polynomial.derivative_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel]; ring
    obtain ⟨R, hR⟩ := h1
    rw [hR, Polynomial.derivative_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel]
    exact ⟨Polynomial.C ((k + 1 : ℕ) : ℝ) * R + Polynomial.X * Polynomial.derivative R, by ring⟩
  have h0 : ∀ k, Polynomial.X ^ k ∣ debyeUPoly k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      rcases d with _ | d
      · rw [Polynomial.coeff_zero_eq_eval_zero, debyeUPoly_eval_zero]
      · have h := (Polynomial.X_pow_dvd_iff.1 (step k ih)) d (by omega)
        rw [Polynomial.coeff_derivative] at h
        exact (mul_eq_zero.1 h).resolve_right (by positivity)
  exact ⟨h0 k, step k (h0 k)⟩

/-- `|U_k(p)| ≤ M|p|^k`, `|U_{k+1}′(p)| ≤ M|p|^k` for `|p| ≤ B`. -/
theorem exists_debyeUC_pow_bound (k : ℕ) (B : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ p : ℂ, ‖p‖ ≤ B →
    ‖debyeUC k p‖ ≤ M * ‖p‖ ^ k ∧ ‖debyeUCD (k + 1) p‖ ≤ M * ‖p‖ ^ k := by
  have key : ∀ P : Polynomial ℝ, Polynomial.X ^ k ∣ P → ∃ M : ℝ, 0 ≤ M ∧ ∀ p : ℂ, ‖p‖ ≤ B →
      ‖(P.map (algebraMap ℝ ℂ)).eval p‖ ≤ M * ‖p‖ ^ k := by
    rintro P ⟨Q, rfl⟩
    obtain ⟨M, hM0, hM⟩ := exists_bound_ball (Polynomial.continuous (Q.map (algebraMap ℝ ℂ))) B
    refine ⟨M, hM0, fun p hp => ?_⟩
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, norm_mul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM p hp) (by positivity)
  obtain ⟨M₁, h1, h1'⟩ := key _ (X_pow_dvd_debyeUPoly k).1
  obtain ⟨M₂, h2, h2'⟩ := key _ (X_pow_dvd_debyeUPoly k).2
  refine ⟨M₁ + M₂, by positivity, fun p hp => ⟨(h1' p hp).trans ?_, (h2' p hp).trans ?_⟩⟩ <;> gcongr <;> linarith

theorem debyeUC_neg (k : ℕ) (p : ℂ) : debyeUC k (-p) = (-1) ^ k * debyeUC k p ∧
    debyeUCD k (-p) = -(-1) ^ k * debyeUCD k p := by
  have h : ∀ k p, debyeUC k (-p) = (-1) ^ k * debyeUC k p := by
    intro k
    induction k with
    | zero => intro p; simp [debyeUC_zero]
    | succ k ih =>
      -- the difference has derivative `0` and vanishes at `0`
      have hd : ∀ p, debyeUCD k (-p) = -(-1) ^ k * debyeUCD k p := fun p => by
        have h1 : HasDerivAt (fun p => debyeUC k (-p)) (debyeUCD k (-p) * -1) p :=
          (hasDerivAt_debyeUC k (-p)).comp p (hasDerivAt_neg p)
        have h2 := (hasDerivAt_debyeUC k p).const_mul ((-1 : ℂ) ^ k)
        rw [show (fun p => debyeUC k (-p)) = fun p => (-1) ^ k * debyeUC k p from funext ih] at h1
        linear_combination -(h1.unique h2)
      have hs : ∀ p, 2 * debyeUCD (k + 1) (-p) = 2 * ((-1) ^ k * debyeUCD (k + 1) p) := fun p => by
        have h1 : HasDerivAt (fun p => debyeUCD k (-p) * debyeHC (-p)) _ p :=
          (hasDerivAt_debyeUCD_mul k (-p)).comp p (hasDerivAt_neg p)
        have h2 := (hasDerivAt_debyeUCD_mul k p).const_mul (-(-1 : ℂ) ^ k)
        have e : (fun p => debyeUCD k (-p) * debyeHC (-p)) = fun p => -(-1) ^ k * (debyeUCD k p * debyeHC p) :=
          funext fun p => by rw [hd, debyeHC, debyeHC]; ring
        rw [e] at h1
        have h3 := h1.unique h2
        rw [ih] at h3
        linear_combination h3
      have hdiff : ∀ p, HasDerivAt (fun p => debyeUC (k + 1) (-p) - (-1) ^ (k + 1) * debyeUC (k + 1) p) 0 p := fun p => by
        have h1 : HasDerivAt (fun p => debyeUC (k + 1) (-p)) (debyeUCD (k + 1) (-p) * -1) p :=
          (hasDerivAt_debyeUC (k + 1) (-p)).comp p (hasDerivAt_neg p)
        refine (h1.sub ((hasDerivAt_debyeUC (k + 1) p).const_mul ((-1 : ℂ) ^ (k + 1)))).congr_deriv ?_
        rw [pow_succ]; linear_combination (-1 / 2) * hs p
      intro p
      have hc := is_const_of_deriv_eq_zero (fun p => (hdiff p).differentiableAt) (fun p => (hdiff p).deriv) p 0
      simp only [neg_zero, debyeUC_succ_zero, mul_zero, sub_zero] at hc
      exact sub_eq_zero.1 hc
  refine ⟨h k p, ?_⟩
  have h1 : HasDerivAt (fun p => debyeUC k (-p)) (debyeUCD k (-p) * -1) p :=
    (hasDerivAt_debyeUC k (-p)).comp p (hasDerivAt_neg p)
  have h2 := (hasDerivAt_debyeUC k p).const_mul ((-1 : ℂ) ^ k)
  rw [show (fun p => debyeUC k (-p)) = fun p => (-1) ^ k * debyeUC k p from funext (h k)] at h1
  linear_combination -(h1.unique h2)

theorem debyeVC_neg (k : ℕ) (p : ℂ) : debyeVC k (-p) = (-1) ^ k * debyeVC k p := by
  rcases k with _ | k
  · simp [debyeVC_zero]
  · rw [debyeVC_succ, debyeVC_succ, (debyeUC_neg _ _).1, (debyeUC_neg _ _).1, (debyeUC_neg _ _).2, debyeHC, debyeHC, pow_succ]
    ring

/-! ### The positive axis -/

theorem norm_debyeP_real (x : ℝ) : ‖(debyeQC (x : ℂ))⁻¹‖ ≤ 1 ∧ ‖(debyeQC (x : ℂ))⁻¹‖ ≤ Real.exp (-x) := by
  have hw : |(x : ℂ).im| < π / 2 := by simp [Real.pi_pos]
  obtain ⟨n1, _, _⟩ := debyeQC_ne hw
  have h : ‖debyeQC (x : ℂ)‖ ^ 2 = 1 + Real.exp (2 * x) := by
    rw [← norm_pow, (debyeQC_sq hw).1, show (1 : ℂ) + cexp (2 * x) = ((1 + Real.exp (2 * x) : ℝ) : ℂ) by push_cast; rfl,
      norm_real, Real.norm_of_nonneg (by positivity)]
  have hp : 0 < ‖debyeQC (x : ℂ)‖ := norm_pos_iff.2 n1
  have hE : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  constructor
  · rw [norm_inv]; refine inv_le_one_of_one_le₀ (le_of_sq_le_sq ?_ hp.le)
    rw [h]; nlinarith [Real.exp_pos (2 * x)]
  · rw [norm_inv, Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos x) (le_of_sq_le_sq ?_ hp.le)
    rw [h, hE]; linarith

/-- `K_ν(νz)` on the positive axis, `ν > 0` fixed: `Y − T`, `Y₁ − T₁ = O(z^{−N−1})`. -/
theorem debyeK_real {ν : ℝ} (hν : 0 < ν) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ,
    ‖debyeYC ((1 : ℝ) : ℂ) (√(2 * ν / π) : ℝ) ν (fun w => besselK ν (ν * cexp w)) s -
      debyeTC ((1 : ℝ) : ℂ) (N + 1) ν (debyeQC s)⁻¹‖ ≤ C * Real.exp (-((N + 1 : ℕ) * s)) ∧
    ‖debyeY1C ((1 : ℝ) : ℂ) (√(2 * ν / π) : ℝ) ν (fun w => besselK ν (ν * cexp w))
        (fun w => ν * cexp w * deriv (besselK ν) (ν * cexp w)) s -
      debyeT1C ((1 : ℝ) : ℂ) (N + 1) ν (debyeQC s)⁻¹‖ ≤ C * Real.exp (-((N + 1 : ℕ) * s)) := by
  obtain ⟨M, hM0, hM⟩ := exists_debyeUC_pow_bound N 1
  set n : ℝ := ((N + 1 : ℕ) : ℝ) with hn
  have hn1 : 1 ≤ n := by rw [hn]; exact_mod_cast Nat.le_add_left 1 N
  set f₀ := 4 * M / ν ^ N with hf₀
  have hf0 : 0 ≤ f₀ := by positivity
  refine ⟨f₀ / ν * Real.exp (6 / ν) + (6 * (f₀ / ν * Real.exp (6 / ν)) + f₀), by positivity, fun s => ?_⟩
  have hπ := Real.pi_pos
  have hc : ∀ t : ℝ, (s : ℂ) + ((1 : ℝ) : ℂ) * t = ((s + t : ℝ) : ℂ) := fun t => by push_cast; ring
  have hδ : (0 : ℝ) < π / 2 := by positivity
  have hw : |(s : ℂ).im| ≤ π / 2 - π / 2 := by simp
  obtain ⟨b1, b2⟩ := debyeK_boundary hν hδ N hw
  obtain ⟨i1, i2⟩ := setIntegral_exp_neg_abs_ray s (σ := 1) (Or.inl rfl)
  have hneg : (-n : ℝ) < 0 := by linarith
  have j1 : IntegrableOn (fun t => f₀ * Real.exp (-n * s) * Real.exp (-n * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi hneg 0).const_mul _
  have j2 : ∫ t in Ioi (0 : ℝ), f₀ * Real.exp (-n * s) * Real.exp (-n * t) ≤ f₀ * Real.exp (-n * s) := by
    rw [integral_const_mul, integral_exp_mul_Ioi hneg]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [mul_zero, Real.exp_zero, neg_div_neg_eq]
    exact (div_le_one (by linarith)).2 hn1
  have hv := debye_compare_raw (a := fun t => 3 * Real.exp (-|s + 1 * t|))
    (f := fun t => f₀ * Real.exp (-n * s) * Real.exp (-n * t)) (N := N) (σ := 1) (κ := 1) (c := (√(2 * ν / π) : ℝ)) hν (Or.inl rfl)
    (isDebyeSol_of_mod hν (isModBesselSol_besselK ν)) (w₀ := (s : ℂ)) (by simp [hπ]) (by fun_prop) (fun t => by positivity)
    (i1.const_mul 3) (fun t => by positivity) j1 (fun t => ?_) (fun t => ?_)
    (by simpa only [one_mul] using b1) (by simpa only [one_mul] using b2)
  rotate_left
  · have h := (norm_debyeP_facts hδ (w := ((s + t : ℝ) : ℂ)) (by simp)).2
    have h1 := (norm_debyeP_real (s + t)).1
    rw [hc]
    rw [Real.sin_pi_div_two, Real.sqrt_one, one_pow, div_one, one_mul, ofReal_re] at h
    rw [one_mul]
    refine mul_le_mul ?_ h (norm_nonneg _) (by norm_num)
    have h5 : ‖1 - 5 * (debyeQC ((s + t : ℝ) : ℂ))⁻¹ ^ 2‖ ≤ 1 + 5 * 1 ^ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul, norm_pow, RCLike.norm_ofNat]; gcongr
    rw [norm_mul]
    have : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rw [this]; linarith
  · obtain ⟨p1, p2⟩ := norm_debyeP_real (s + t)
    rw [hc]
    set p := (debyeQC ((s + t : ℝ) : ℂ))⁻¹
    have h2 : ‖p * (1 - p ^ 2)‖ ≤ ‖p‖ * 2 := by
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
      rw [norm_one, norm_pow]; nlinarith [norm_nonneg p]
    have h3 : ‖p‖ ^ (N + 1) ≤ Real.exp (-n * s) * Real.exp (-n * t) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) p2 _).trans (le_of_eq ?_)
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; rw [hn]; ring
    rw [norm_one, one_mul]
    calc 2 * (‖debyeUCD (N + 1) p‖ * ‖p * (1 - p ^ 2)‖) / ν ^ N ≤ 2 * (M * ‖p‖ ^ N * (‖p‖ * 2)) / ν ^ N := by
          have := (hM p p1).2; gcongr
      _ = f₀ * ‖p‖ ^ (N + 1) := by rw [hf₀, pow_succ]; ring
      _ ≤ f₀ * (Real.exp (-n * s) * Real.exp (-n * t)) := by gcongr
      _ = _ := by ring
  rw [integral_const_mul 3] at hv
  set J := ∫ t in Ioi (0 : ℝ), Real.exp (-|s + 1 * t|)
  set F := ∫ t in Ioi (0 : ℝ), f₀ * Real.exp (-n * s) * Real.exp (-n * t)
  have hJ0 : 0 ≤ J := setIntegral_nonneg measurableSet_Ioi fun t _ => (Real.exp_pos _).le
  have hF0 : 0 ≤ F := setIntegral_nonneg measurableSet_Ioi fun t _ => by positivity
  have hA : 3 * J ≤ 6 := by linarith
  simp only [one_mul] at hv
  have hE : Real.exp (-n * s) = Real.exp (-(n * s)) := by rw [neg_mul]
  rw [hE] at j2
  have h1 : F / ν * Real.exp (3 * J / ν) ≤ f₀ * Real.exp (-(n * s)) / ν * Real.exp (6 / ν) := by gcongr
  have hz : 0 ≤ f₀ / ν * Real.exp (6 / ν) := by positivity
  have hee := Real.exp_pos (-(n * s))
  constructor
  · refine hv.1.trans (h1.trans ?_)
    rw [show f₀ * Real.exp (-(n * s)) / ν * Real.exp (6 / ν) = f₀ / ν * Real.exp (6 / ν) * Real.exp (-(n * s)) by ring]
    refine mul_le_mul_of_nonneg_right ?_ hee.le
    linarith
  · refine hv.2.trans ?_
    calc 3 * J * (F / ν * Real.exp (3 * J / ν)) + F
        ≤ 6 * (f₀ * Real.exp (-(n * s)) / ν * Real.exp (6 / ν)) + f₀ * Real.exp (-(n * s)) :=
          add_le_add (mul_le_mul hA h1 (by positivity) (by norm_num)) j2
      _ = (6 * (f₀ / ν * Real.exp (6 / ν)) + f₀) * Real.exp (-(n * s)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hee.le

/-! ### Analytic functions of `t = 1/z` -/

/-- An analytic function that is `O(x^n)` for real `x → 0+` is `O(|t|^n)` at `0`. -/
theorem norm_le_of_real_bound {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) {n : ℕ} {C : ℝ}
    (hb : ∀ᶠ x : ℝ in 𝓝[>] 0, ‖h x‖ ≤ C * x ^ n) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ t in 𝓝 (0 : ℂ), ‖h t‖ ≤ C' * ‖t‖ ^ n := by
  suffices hN : (n : ℕ∞) ≤ analyticOrderAt h 0 by
    obtain ⟨g, hg, he⟩ := (natCast_le_analyticOrderAt hh).1 hN
    refine ⟨‖g 0‖ + 1, by positivity, ?_⟩
    filter_upwards [he, hg.continuousAt.norm.eventually (ge_mem_nhds (lt_add_one ‖g 0‖))] with t h1 h2
    rw [h1, sub_zero, smul_eq_mul, norm_mul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  by_contra hlt
  push Not at hlt
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hlt.ne_top
  have hmn : m < n := by rw [← hm] at hlt; exact_mod_cast hlt
  obtain ⟨g, hg, hg0, he⟩ := (hh.analyticOrderAt_eq_natCast).1 hm.symm
  have hr : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
  have hle : ∀ᶠ x : ℝ in 𝓝[>] 0, ‖g x‖ ≤ C * x ^ (n - m) := by
    filter_upwards [hb, hr.eventually he, self_mem_nhdsWithin] with x h1 h2 hx
    have hx' : (0 : ℝ) < x := hx
    rw [h2, sub_zero, smul_eq_mul, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hx'.le] at h1
    have h3 : x ^ n = x ^ m * x ^ (n - m) := by rw [← pow_add]; congr 1; omega
    rw [h3] at h1
    exact le_of_mul_le_mul_left (by linarith) (pow_pos hx' m)
  have h0 : Tendsto (fun x : ℝ => C * x ^ (n - m)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun x : ℝ => C * x ^ (n - m)) (𝓝 0) (𝓝 (C * 0 ^ (n - m))) := (by fun_prop : Continuous fun x : ℝ =>
      C * x ^ (n - m)).tendsto 0
    rw [zero_pow (by omega), mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have := le_of_tendsto_of_tendsto ((hg.continuousAt.norm.tendsto).comp hr) h0 hle
  exact hg0 (norm_le_zero_iff.1 this)

/-- `r = (1 + t²)^{½}`. -/
noncomputable def debyeRt (t : ℂ) : ℂ := (1 + t ^ 2) ^ (1 / 2 : ℂ)

/-- `η − z = t/(r + 1) − ln(t + r)`, `t = 1/z`. -/
noncomputable def debyeEt (t : ℂ) : ℂ := t / (debyeRt t + 1) - log (t + debyeRt t)

/-- `p = t/r`. -/
noncomputable def debyePt (t : ℂ) : ℂ := t * (1 + t ^ 2) ^ (-1 / 2 : ℂ)

section Small

variable {t : ℂ}

theorem one_add_sq_mem (ht : ‖t‖ < 1) : 0 < (1 + t ^ 2).re := by
  have h1 : ‖t ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht two_ne_zero
  have h2 := abs_lt.1 ((abs_re_le_norm (t ^ 2)).trans_lt h1)
  rw [add_re, one_re]; linarith

theorem debyeRt_facts (ht : ‖t‖ < 1) : debyeRt t ^ 2 = 1 + t ^ 2 ∧ debyeRt t ≠ 0 ∧ 0 < (debyeRt t).re := by
  have hre := one_add_sq_mem ht
  have h0 : (1 + t ^ 2 : ℂ) ≠ 0 := fun h => by rw [h, zero_re] at hre; exact lt_irrefl _ hre
  have hs : debyeRt t ^ 2 = 1 + t ^ 2 := by rw [debyeRt, sq, ← cpow_add _ _ h0]; norm_num
  have hp : 0 < (debyeRt t).re := by
    rw [debyeRt, cpow_def_of_ne_zero h0, exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have e : (log (1 + t ^ 2) * (1 / 2)).im = arg (1 + t ^ 2) / 2 := by
      rw [show log (1 + t ^ 2) * (1 / 2) = ((1 / 2 : ℝ) : ℂ) * log (1 + t ^ 2) by push_cast; ring, im_ofReal_mul, log_im]; ring
    have h := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
    rw [e]; constructor <;> linarith [Real.pi_pos]
  exact ⟨hs, fun h => by rw [h, zero_re] at hp; exact lt_irrefl _ hp, hp⟩

theorem debyeRt_neg (t : ℂ) : debyeRt (-t) = debyeRt t := by rw [debyeRt, debyeRt, neg_sq]

end Small

theorem analyticAt_debyeRt (s : ℂ) : AnalyticAt ℂ (fun t : ℂ => (1 + t ^ 2) ^ s) 0 :=
  AnalyticAt.cpow (by fun_prop) analyticAt_const (by simp)

theorem debyeRt_zero : debyeRt 0 = 1 := by simp [debyeRt]

theorem analyticAt_debyeEt : AnalyticAt ℂ debyeEt 0 := by
  have h1 : AnalyticAt ℂ debyeRt 0 := analyticAt_debyeRt _
  refine (analyticAt_id.div (h1.add analyticAt_const) (by show debyeRt 0 + 1 ≠ 0; rw [debyeRt_zero]; norm_num)).sub
    ((analyticAt_id.add h1).clog ?_)
  simp [debyeRt_zero]

/-- `η` is odd in `t`: replacing `z` by `ze^{±πi}` replaces `η` by `−η`. -/
theorem debyeEt_neg : ∀ᶠ t in 𝓝 (0 : ℂ), debyeEt (-t) = -debyeEt t := by
  have hc : ContinuousAt (fun t => t + debyeRt t) 0 := continuousAt_id.add (analyticAt_debyeRt _).continuousAt
  have h0 : (0 : ℂ) + debyeRt 0 ∈ slitPlane := by simp [debyeRt_zero]
  filter_upwards [hc.eventually (isOpen_slitPlane.mem_nhds h0), Metric.ball_mem_nhds (0 : ℂ) one_pos] with t h1 h2
  obtain ⟨s, _, _⟩ := debyeRt_facts (by simpa using h2)
  have hinv : -t + debyeRt t = (t + debyeRt t)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by linear_combination s)
  rw [debyeEt, debyeEt, debyeRt_neg, hinv, Complex.log_inv _ (slitPlane_arg_ne_pi h1)]
  ring

theorem debyePt_neg (t : ℂ) : debyePt (-t) = -debyePt t := by rw [debyePt, debyePt, neg_sq]; ring

/-- The error as an analytic function of `t`: `(1+t²)^σe^{νE(t)}∑c_kν^{−k}t^k − ∑(−1)^kd_k(p)ν^{−k}`. -/
noncomputable def debyeErr (s : ℂ) (ν : ℝ) (c : ℕ → ℂ) (d : ℕ → ℂ → ℂ) (n : ℕ) (t : ℂ) : ℂ :=
  (1 + t ^ 2) ^ s * cexp (ν * debyeEt t) * ∑ k ∈ Finset.range n, c k / (ν : ℂ) ^ k * t ^ k -
    ∑ k ∈ Finset.range n, (-1) ^ k * d k (debyePt t) / (ν : ℂ) ^ k

theorem analyticAt_debyeErr (s : ℂ) (ν : ℝ) (c : ℕ → ℂ) {d : ℕ → ℂ → ℂ} (hd : ∀ k, Differentiable ℂ (d k)) (n : ℕ) :
    AnalyticAt ℂ (debyeErr s ν c d n) 0 := by
  have hP : AnalyticAt ℂ debyePt 0 := analyticAt_id.mul (analyticAt_debyeRt _)
  refine (((analyticAt_debyeRt s).mul (analyticAt_const.mul analyticAt_debyeEt).cexp).mul ?_).sub ?_
  · exact Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul (analyticAt_id.pow k)
  · refine Finset.analyticAt_fun_sum _ fun k _ => (analyticAt_const.mul ?_).div_const
    exact ((hd k).analyticAt _).comp hP

theorem tendsto_exp_neg_zero {R : ℝ} {P : ℂ → Prop} (h : ∀ᶠ t in 𝓝 (0 : ℂ), P t) :
    ∃ R' : ℝ, R ≤ R' ∧ ∀ w : ℂ, R' ≤ w.re → P (cexp (-w)) := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 h
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hε))
  refine ⟨max R R₁, le_max_left _ _, fun w hw => hP ?_⟩
  rw [dist_zero_right, norm_exp, neg_re]
  exact hR₁ _ ((le_max_right _ _).trans hw)

/-- **Transfer**: a bound for `debyeErr` near `0` and an expansion of `F` give the double asymptotic expansion. -/
theorem debye_transfer {s : ℂ} {ν : ℝ} {c : ℕ → ℂ} {d : ℕ → ℂ → ℂ} {n : ℕ} {F : ℂ → ℂ} {S : Set ℂ} {C₁ C₂ R : ℝ}
    (h1 : ∀ᶠ t in 𝓝 (0 : ℂ), ‖debyeErr s ν c d n t‖ ≤ C₁ * ‖t‖ ^ n)
    (h2 : ∀ w ∈ S, R ≤ w.re → ‖F w - ∑ k ∈ Finset.range n, c k / (ν : ℂ) ^ k * cexp (-w) ^ k‖ ≤ C₂ * Real.exp (-(n * w.re))) :
    ∃ C R' : ℝ, ∀ w ∈ S, R' ≤ w.re → ‖(1 + cexp (-w) ^ 2) ^ s * cexp (ν * debyeEt (cexp (-w))) * F w -
      ∑ k ∈ Finset.range n, (-1) ^ k * d k (debyePt (cexp (-w))) / (ν : ℂ) ^ k‖ ≤ C * Real.exp (-(n * w.re)) := by
  have hA : AnalyticAt ℂ (fun t => (1 + t ^ 2) ^ s * cexp (ν * debyeEt t)) 0 :=
    (analyticAt_debyeRt s).mul (analyticAt_const.mul analyticAt_debyeEt).cexp
  set A₀ := ‖(1 + (0 : ℂ) ^ 2) ^ s * cexp (ν * debyeEt 0)‖
  have h3 := hA.continuousAt.norm.eventually (ge_mem_nhds (lt_add_one A₀))
  obtain ⟨R', hR, h⟩ := tendsto_exp_neg_zero (R := R) (h1.and h3)
  refine ⟨(A₀ + 1) * |C₂| + C₁, R', fun w hw hwR => ?_⟩
  obtain ⟨b1, b3⟩ := h w hwR
  have b2 := (h2 w hw (hR.trans hwR)).trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) (Real.exp_pos _).le)
  have hn : ‖cexp (-w)‖ ^ n = Real.exp (-(n * w.re)) := by rw [norm_exp, neg_re, ← Real.exp_natCast_mul]; congr 1; ring
  rw [hn] at b1
  set t := cexp (-w)
  calc _ = ‖(1 + t ^ 2) ^ s * cexp (ν * debyeEt t) * (F w - ∑ k ∈ Finset.range n, c k / (ν : ℂ) ^ k * t ^ k) +
        debyeErr s ν c d n t‖ := by rw [debyeErr]; congr 1; ring
    _ ≤ (A₀ + 1) * (|C₂| * Real.exp (-(n * w.re))) + C₁ * Real.exp (-(n * w.re)) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ b1)
        rw [norm_mul]
        exact mul_le_mul b3 b2 (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- From the positive axis to `debyeErr`. -/
theorem debyeErr_bound {s : ℂ} {ν : ℝ} {c : ℕ → ℂ} {d : ℕ → ℂ → ℂ} (hd : ∀ k, Differentiable ℂ (d k)) {n : ℕ} {F : ℂ → ℂ}
    {C₁ C₂ R : ℝ}
    (h1 : ∀ x : ℝ, R ≤ x → ‖(1 + cexp (-(x : ℂ)) ^ 2) ^ s * cexp (ν * debyeEt (cexp (-(x : ℂ)))) * F x -
      ∑ k ∈ Finset.range n, (-1) ^ k * d k (debyePt (cexp (-(x : ℂ)))) / (ν : ℂ) ^ k‖ ≤ C₁ * Real.exp (-(n * x)))
    (h2 : ∀ x : ℝ, R ≤ x → ‖F x - ∑ k ∈ Finset.range n, c k / (ν : ℂ) ^ k * cexp (-(x : ℂ)) ^ k‖ ≤ C₂ * Real.exp (-(n * x))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0 : ℂ), ‖debyeErr s ν c d n t‖ ≤ C * ‖t‖ ^ n := by
  have hA : AnalyticAt ℂ (fun t => (1 + t ^ 2) ^ s * cexp (ν * debyeEt t)) 0 :=
    (analyticAt_debyeRt s).mul (analyticAt_const.mul analyticAt_debyeEt).cexp
  set A₀ := ‖(1 + (0 : ℂ) ^ 2) ^ s * cexp (ν * debyeEt 0)‖
  obtain ⟨R', hR, h3⟩ := tendsto_exp_neg_zero (R := R) (hA.continuousAt.norm.eventually (ge_mem_nhds (lt_add_one A₀)))
  refine norm_le_of_real_bound (C := C₁ + (A₀ + 1) * |C₂|) (analyticAt_debyeErr s ν c hd n) ?_
  have hm : Ioo (0 : ℝ) (Real.exp (-R')) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (Real.exp_pos _)
  filter_upwards [hm] with y hy
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, y = Real.exp (-x) := ⟨-Real.log y, by rw [neg_neg, Real.exp_log hy.1]⟩
  have hx : R' ≤ x := by have := Real.exp_lt_exp.1 hy.2; linarith
  have e : ((Real.exp (-x) : ℝ) : ℂ) = cexp (-(x : ℂ)) := by push_cast; rfl
  have b1 := h1 x (hR.trans hx)
  have b2 := (h2 x (hR.trans hx)).trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) (Real.exp_pos _).le)
  have b3 := h3 (x : ℂ) (by simpa using hx)
  have hn : Real.exp (-x) ^ n = Real.exp (-(n * x)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [e, hn]
  set t := cexp (-(x : ℂ))
  calc ‖debyeErr s ν c d n t‖ = ‖((1 + t ^ 2) ^ s * cexp (ν * debyeEt t) * F x -
        ∑ k ∈ Finset.range n, (-1) ^ k * d k (debyePt t) / (ν : ℂ) ^ k) -
        (1 + t ^ 2) ^ s * cexp (ν * debyeEt t) * (F x - ∑ k ∈ Finset.range n, c k / (ν : ℂ) ^ k * t ^ k)‖ := by
          rw [debyeErr]; congr 1; ring
    _ ≤ C₁ * Real.exp (-(n * x)) + (A₀ + 1) * (|C₂| * Real.exp (-(n * x))) := by
        refine (norm_sub_le _ _).trans (add_le_add b1 ?_)
        rw [norm_mul]; exact mul_le_mul b3 b2 (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-! ### The continued quantities on the log surface -/

/-- `(1 + z²)^{¼}`, `|z| > 1`, continued from the positive axis: `z^{½}(1 + z^{−2})^{¼}`. -/
noncomputable def debyeSM (w : ℂ) : ℂ := cexp (w / 2) * (1 + cexp (-w) ^ 2) ^ (1 / 4 : ℂ)

/-- `η`, `|z| > 1`: `z(1 + z^{−2})^{½} − ln(1/z + (1 + z^{−2})^{½})`. -/
noncomputable def debyeSEta (w : ℂ) : ℂ := cexp w * debyeRt (cexp (-w)) - log (cexp (-w) + debyeRt (cexp (-w)))

/-- `p = (1 + z²)^{−½}`, `|z| > 1`: `z^{−1}(1 + z^{−2})^{−½}`. -/
noncomputable def debyeSP (w : ℂ) : ℂ := debyePt (cexp (-w))

theorem norm_exp_neg_lt_one {w : ℂ} (hw : 0 < w.re) : ‖cexp (-w)‖ < 1 := by
  rw [norm_exp, neg_re, Real.exp_lt_one_iff]; linarith

theorem debyeSEta_eq {w : ℂ} (hw : 0 < w.re) : debyeSEta w = cexp w + debyeEt (cexp (-w)) := by
  obtain ⟨s, _, h⟩ := debyeRt_facts (norm_exp_neg_lt_one hw)
  have h1 : debyeRt (cexp (-w)) + 1 ≠ 0 := fun e => by have := congrArg re e; rw [add_re, one_re, zero_re] at this; linarith
  have h2 : cexp w * cexp (-w) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h3 : cexp w * (debyeRt (cexp (-w)) - 1) = cexp (-w) / (debyeRt (cexp (-w)) + 1) := by
    rw [eq_div_iff h1]; linear_combination cexp w * s + cexp (-w) * h2
  rw [debyeSEta, debyeEt]; linear_combination h3

/-- On the principal sheet `|ph z| < ½π` the continued quantities are the principal values of §10.41(ii). -/
theorem debyeS_eq {w : ℂ} (hw : |w.im| < π / 2) (hr : 0 < w.re) :
    debyeSM w = debyeMC w ∧ debyeSEta w = debyeEtaC w ∧ debyeSP w = (debyeQC w)⁻¹ := by
  have hπ := Real.pi_pos
  obtain ⟨l, u⟩ := abs_lt.1 hw
  have hre := one_add_sq_mem (norm_exp_neg_lt_one hr)
  set t := cexp (-w) with ht
  have h0 : (1 + t ^ 2 : ℂ) ≠ 0 := fun h => by rw [h, zero_re] at hre; exact lt_irrefl _ hre
  have hb := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
  have et : t ^ 2 = cexp (-(2 * w)) := by rw [ht, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have him : (1 + t ^ 2).im = -(Real.exp (-(2 * w.re)) * Real.sin (2 * w.im)) := by
    rw [add_im, one_im, zero_add, et, exp_im]; simp
  have e2 : (2 * w).im = 2 * w.im := by simp
  -- `ln(1 + z²) = 2w + ln(1 + z^{−2})`
  have hL : log (1 + cexp (2 * w)) = 2 * w + log (1 + t ^ 2) := by
    have hm : 1 + cexp (2 * w) = cexp (2 * w + log (1 + t ^ 2)) := by
      rw [Complex.exp_add, Complex.exp_log h0, et, mul_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]; ring
    have hi : (2 * w + log (1 + t ^ 2)).im = 2 * w.im + arg (1 + t ^ 2) := by rw [add_im, e2, log_im]
    rw [hm, Complex.log_exp]
    · rw [hi]
      rcases le_total 0 w.im with h | h
      · linarith
      · have : 0 ≤ arg (1 + t ^ 2) := by
          rw [arg_nonneg_iff, him]
          have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith : 2 * w.im ≤ 0) (by linarith)
          nlinarith [Real.exp_pos (-(2 * w.re))]
        linarith
    · rw [hi]
      rcases le_total 0 w.im with h | h
      · have : arg (1 + t ^ 2) ≤ 0 := by
          rcases eq_or_lt_of_le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ 2 * w.im) (by linarith)) with h3 | h3
          · have h4 : (1 + t ^ 2).im = 0 := by rw [him, ← h3]; ring
            rw [show (1 + t ^ 2 : ℂ) = ((1 + t ^ 2).re : ℂ) from Complex.ext (by simp) (by rw [h4]; simp),
              arg_ofReal_of_nonneg hre.le]
          · refine (arg_neg_iff.2 ?_).le
            rw [him]; nlinarith [Real.exp_pos (-(2 * w.re))]
        linarith
      · linarith
  have hs := slitPlane_ne_zero (one_add_exp_mem_slit hw)
  have hq : debyeQC w = cexp w * debyeRt t := by
    rw [debyeQC, debyeRt, cpow_def_of_ne_zero hs, cpow_def_of_ne_zero h0, hL, ← Complex.exp_add]; congr 1; ring
  have hE : cexp w * t = 1 := by rw [ht, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [debyeSM, ← ht, debyeMC, cpow_def_of_ne_zero hs, cpow_def_of_ne_zero h0, hL, ← Complex.exp_add]; congr 1; ring
  · have h := (debye_log_eq hw).2
    rw [debyeSEta, debyeEtaC, ← ht] at *
    rw [show (1 + debyeQC w) * t = t + debyeRt t by rw [hq]; linear_combination debyeRt t * hE] at h
    rw [hq] at h ⊢
    linear_combination h
  · rw [debyeSP, debyePt, ← ht, hq, mul_inv, ← eq_inv_of_mul_eq_one_right hE, debyeRt, ← cpow_neg]; norm_num

/-! ### 10.41.13 and the derivative -/

theorem exp_neg_add_log {ν : ℝ} (hν : 0 < ν) (c : ℕ → ℂ) (n : ℕ) (w : ℂ) :
    ∑ k ∈ Finset.range n, c k * cexp (-(k : ℂ) * (w + Real.log ν)) =
      ∑ k ∈ Finset.range n, c k / (ν : ℂ) ^ k * cexp (-w) ^ k :=
  Finset.sum_congr rfl fun k _ => by
    rw [show -(k : ℂ) * (w + Real.log ν) = k * -(w + Real.log ν) by ring, Complex.exp_natCast_mul, Complex.exp_neg, exp_add_log hν,
      mul_inv, mul_pow, Complex.exp_neg, inv_pow (ν : ℂ)]
    ring

theorem exp_re_add_log {ν : ℝ} (hν : 0 < ν) (n : ℕ) (w : ℂ) :
    Real.exp (-(n * (w + Real.log ν).re)) = (1 / ν) ^ n * Real.exp (-(n * w.re)) := by
  have e : (w + Real.log ν).re = w.re + Real.log ν := by simp
  rw [e, show -((n : ℝ) * (w.re + Real.log ν)) = n * -Real.log ν + -(n * w.re) by ring, Real.exp_add, Real.exp_natCast_mul,
    Real.exp_neg, Real.exp_log hν, one_div]

theorem add_log_re_im (ν : ℝ) (w : ℂ) : (w + Real.log ν).re = w.re + Real.log ν ∧ (w + Real.log ν).im = w.im := by
  constructor <;> simp

/-- `m z^{−½} = (1+t²)^{¼}`, and `e^{ν(η − z)} = e^{νE(t)}`, on the positive axis. -/
theorem debye_real_eq {x : ℝ} (hx : 0 < x) :
    debyeMC (x : ℂ) * cexp (-((x : ℂ) / 2)) = (1 + cexp (-(x : ℂ)) ^ 2) ^ (1 / 4 : ℂ) ∧
    debyeEtaC (x : ℂ) - cexp (x : ℂ) = debyeEt (cexp (-(x : ℂ))) ∧ (debyeQC (x : ℂ))⁻¹ = debyePt (cexp (-(x : ℂ))) := by
  have hw : |(x : ℂ).im| < π / 2 := by simp [Real.pi_pos]
  obtain ⟨a, b, c⟩ := debyeS_eq hw (by simpa using hx)
  refine ⟨?_, ?_, c.symm⟩
  · rw [← a, debyeSM, mul_right_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  · rw [← b, debyeSEta_eq (by simpa using hx)]; ring

/-- The error functions of 10.41.13 and its derivative are `O(|t|^{N+1})`. -/
theorem debyeErr_K {ν : ℝ} (hν : 0 < ν) (N : ℕ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0 : ℂ), ‖debyeErr (1 / 4) ν (hankelA ν) debyeUC (N + 1) t‖ ≤ C * ‖t‖ ^ (N + 1)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0 : ℂ), ‖debyeErr (-1 / 4) ν (hankelB ν) debyeVC (N + 1) t‖ ≤ C * ‖t‖ ^ (N + 1)) := by
  have hπ := Real.pi_pos
  have hνc : (ν : ℂ) ≠ 0 := ofReal_ne_zero.2 hν.ne'
  have hνn : ‖(ν : ℂ)‖ = ν := by rw [norm_real, Real.norm_of_nonneg hν.le]
  obtain ⟨C₀, hC₀, h₀⟩ := debyeK_real hν N
  have hst : ∀ x : ℝ, |((x : ℝ) : ℂ).im| < π / 2 := fun x => by simp [hπ]
  constructor
  · obtain ⟨C, R, h⟩ := besselKN_expansion ν (show 0 < π / 2 by positivity) le_rfl (N + 1)
    refine debyeErr_bound (F := fun w => besselKN ν (w + Real.log ν)) (R := max (R - Real.log ν) 1) (C₁ := C₀)
      (C₂ := C * (1 / ν) ^ (N + 1)) (fun k p => (hasDerivAt_debyeUC k p).differentiableAt) (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨e1, e2, e3⟩ := debye_real_eq (lt_of_lt_of_le one_pos ((le_max_right _ _).trans hx))
      have b := (h₀ x).1
      rw [(debyeYK_eq hν (hst x)).1, e1, e2, e3, debyeTC] at b
      simpa using b
    · obtain ⟨r1, r2⟩ := add_log_re_im ν (x : ℂ)
      have b := h ((x : ℂ) + Real.log ν) (by rw [r2]; simp; linarith) (by
        rw [r1, ofReal_re]; linarith [(le_max_left _ _).trans hx])
      rw [exp_neg_add_log hν, exp_re_add_log hν, ofReal_re] at b
      exact b.trans (le_of_eq (by ring))
  · obtain ⟨C, R, h⟩ := hankelH1_deriv_expansion ν (show 0 < π / 2 by positivity) le_rfl N
    obtain ⟨M₁, m1, hM₁⟩ := exists_debyeUC_pow_bound N 1
    obtain ⟨M₂, m2, hM₂⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ p : ℂ, ‖p‖ ≤ 1 → ‖debyeUCD N p * debyeHC p‖ ≤ M * ‖p‖ ^ (N + 1) := by
      rcases N with _ | N
      · exact ⟨0, le_rfl, fun p _ => by simp [debyeUCD_zero]⟩
      · obtain ⟨M, hM0, hM⟩ := exists_debyeUC_pow_bound N 1
        refine ⟨M * 2, by positivity, fun p hp => ?_⟩
        have hH : ‖debyeHC p‖ ≤ ‖p‖ ^ 2 * 2 := by
          rw [debyeHC, norm_neg, norm_mul, norm_pow]
          refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
          rw [norm_one, norm_pow]; nlinarith [norm_nonneg p]
        rw [norm_mul]
        calc _ ≤ M * ‖p‖ ^ N * (‖p‖ ^ 2 * 2) := mul_le_mul (hM p hp).2 hH (norm_nonneg _) (by positivity)
          _ = _ := by ring
    refine debyeErr_bound (d := debyeVC) (F := fun w => hankDNorm1L ν (w + Real.log ν + π / 2 * I)) (R := max (R - Real.log ν) 1)
      (C₁ := C₀ + (C₀ + C₀) / ν + (M₂ + M₁) / ν ^ (N + 1))
      (C₂ := C * (1 / ν) ^ (N + 1)) (fun k => Polynomial.differentiable _) (fun x hx => ?_) (fun x hx => ?_)
    · have hx0 : 0 < x := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hx)
      obtain ⟨e1, e2, e3⟩ := debye_real_eq hx0
      obtain ⟨n1, n2, _⟩ := debyeQC_ne (hst x)
      obtain ⟨_, s2⟩ := debyeQC_sq (hst x)
      obtain ⟨b0, b1⟩ := h₀ x
      obtain ⟨p1, p2⟩ := norm_debyeP_real x
      -- the derivative in terms of `Y`, `Y₁`
      have hY : (1 + cexp (-(x : ℂ)) ^ 2) ^ (-1 / 4 : ℂ) * cexp (ν * debyeEt (cexp (-(x : ℂ)))) *
          hankDNorm1L ν (x + Real.log ν + π / 2 * I) =
          debyeYC ((1 : ℝ) : ℂ) (√(2 * ν / π) : ℝ) ν (fun w => besselK ν (ν * cexp w)) x -
          ((1 : ℝ) : ℂ) * (debyeY1C ((1 : ℝ) : ℂ) (√(2 * ν / π) : ℝ) ν (fun w => besselK ν (ν * cexp w))
            (fun w => ν * cexp w * deriv (besselK ν) (ν * cexp w)) x -
            1 / 2 * ((debyeQC (x : ℂ))⁻¹ * (1 - (debyeQC (x : ℂ))⁻¹ ^ 2)) *
              debyeYC ((1 : ℝ) : ℂ) (√(2 * ν / π) : ℝ) ν (fun w => besselK ν (ν * cexp w)) x) / ν := by
        have h4 : (1 + cexp (-(x : ℂ)) ^ 2) ^ (-1 / 4 : ℂ) =
            (debyeMC (x : ℂ) * cexp (-((x : ℂ) / 2)))⁻¹ := by rw [e1, ← cpow_neg]; norm_num
        have h5 : cexp (-(x : ℂ)) = cexp (-((x : ℂ) / 2)) ^ 2 := by rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
        rw [(debyeYK_eq hν (hst x)).1, (debyeYK_eq hν (hst x)).2, h4, ← e2, h5]
        have hE := Complex.exp_ne_zero (-((x : ℂ) / 2))
        generalize cexp (ν * (debyeEtaC (x : ℂ) - cexp (x : ℂ))) = E
        rw [← s2] at n1 ⊢
        push_cast
        field_simp
        ring
      have hid := debyeVT_identityC ((1 : ℝ) : ℂ) (ν : ℂ) (debyeQC (x : ℂ))⁻¹ N
      rw [hY, ← e3]
      set p := (debyeQC (x : ℂ))⁻¹
      set Y := debyeYC ((1 : ℝ) : ℂ) (√(2 * ν / π) : ℝ) ν (fun w => besselK ν (ν * cexp w)) x
      set Y₁ := debyeY1C ((1 : ℝ) : ℂ) (√(2 * ν / π) : ℝ) ν (fun w => besselK ν (ν * cexp w))
            (fun w => ν * cexp w * deriv (besselK ν) (ν * cexp w)) x
      set T := debyeTC ((1 : ℝ) : ℂ) (N + 1) ν p
      set T₁ := debyeT1C ((1 : ℝ) : ℂ) (N + 1) ν p
      set e := Real.exp (-((N + 1 : ℕ) * x)) with he
      have he0 : 0 < e := Real.exp_pos _
      have hpn : ‖p‖ ^ (N + 1) ≤ e := by
        refine (pow_le_pow_left₀ (norm_nonneg _) p2 _).trans (le_of_eq ?_)
        rw [← Real.exp_natCast_mul, he]; congr 1; ring
      have hpp : ‖1 / 2 * (p * (1 - p ^ 2))‖ ≤ ‖p‖ := by
        rw [norm_mul, norm_mul]
        have : ‖1 - p ^ 2‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one, norm_pow]; nlinarith [norm_nonneg p])
        have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [h4]; nlinarith [norm_nonneg p, norm_nonneg (1 - p ^ 2), mul_le_mul_of_nonneg_left this (norm_nonneg p)]
      have hdec : Y - ((1 : ℝ) : ℂ) * (Y₁ - 1 / 2 * (p * (1 - p ^ 2)) * Y) / ν -
          ∑ k ∈ Finset.range (N + 1), (-1) ^ k * debyeVC k p / (ν : ℂ) ^ k =
          (Y - T) - ((Y₁ - T₁) - 1 / 2 * (p * (1 - p ^ 2)) * (Y - T)) / ν +
          (-1) ^ (N + 1) * (debyeUCD N p * debyeHC p - 1 / 2 * (p * (1 - p ^ 2)) * debyeUC N p) / (ν : ℂ) ^ (N + 1) := by
        rw [ofReal_one] at hid ⊢
        linear_combination hid
      rw [hdec]
      have c2 : ‖((Y₁ - T₁) - 1 / 2 * (p * (1 - p ^ 2)) * (Y - T)) / ν‖ ≤ (C₀ + C₀) / ν * e := by
        rw [norm_div, hνn, show (C₀ + C₀) / ν * e = (C₀ + C₀) * e / ν by ring]
        refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) hν.le
        rw [add_mul, norm_mul]
        refine add_le_add b1 ?_
        calc _ ≤ 1 * (C₀ * e) := mul_le_mul (hpp.trans p1) b0 (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
      have c3 : ‖(-1) ^ (N + 1) * (debyeUCD N p * debyeHC p - 1 / 2 * (p * (1 - p ^ 2)) * debyeUC N p) / (ν : ℂ) ^ (N + 1)‖ ≤
          (M₂ + M₁) / ν ^ (N + 1) * e := by
        rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, hνn,
          show (M₂ + M₁) / ν ^ (N + 1) * e = (M₂ + M₁) * e / ν ^ (N + 1) by ring]
        refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) (by positivity)
        rw [add_mul, norm_mul (1 / 2 * (p * (1 - p ^ 2)))]
        refine add_le_add ((hM₂ p p1).trans (mul_le_mul_of_nonneg_left hpn m2)) ?_
        calc _ ≤ ‖p‖ * (M₁ * ‖p‖ ^ N) := mul_le_mul hpp (hM₁ p p1).1 (norm_nonneg _) (norm_nonneg _)
          _ = M₁ * ‖p‖ ^ (N + 1) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hpn m1
      calc _ ≤ C₀ * e + (C₀ + C₀) / ν * e + (M₂ + M₁) / ν ^ (N + 1) * e :=
            (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add b0 c2)) c3)
        _ = _ := by ring
    · obtain ⟨r1, r2⟩ := add_log_re_im ν (x : ℂ)
      obtain ⟨e1, e2⟩ := add_half_re_im ((x : ℂ) + Real.log ν)
      have b := h ((x : ℂ) + Real.log ν + π / 2 * I) (by rw [e2, r2, ofReal_im]; linarith) (by rw [e2, r2, ofReal_im]; linarith)
        (by rw [e1, r1, ofReal_re]; linarith [(le_max_left _ _).trans hx])
      rw [sum_shift_half, e1, exp_neg_add_log hν, exp_re_add_log hν, ofReal_re] at b
      exact b.trans (le_of_eq (by ring))

theorem debyeSM_mul_exp (w : ℂ) : debyeSM w * cexp (-(w / 2)) = (1 + cexp (-w) ^ 2) ^ (1 / 4 : ℂ) ∧
    (0 < w.re → debyeSM w ≠ 0 ∧ cexp (w / 2) / debyeSM w = (1 + cexp (-w) ^ 2) ^ (-1 / 4 : ℂ)) := by
  refine ⟨by rw [debyeSM, mul_right_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul], fun hw => ?_⟩
  have hre := one_add_sq_mem (norm_exp_neg_lt_one hw)
  have h0 : (1 + cexp (-w) ^ 2 : ℂ) ≠ 0 := fun h => by rw [h, zero_re] at hre; exact lt_irrefl _ hre
  have h1 : (1 + cexp (-w) ^ 2 : ℂ) ^ (1 / 4 : ℂ) ≠ 0 := by rw [cpow_def_of_ne_zero h0]; exact Complex.exp_ne_zero _
  have hE := Complex.exp_ne_zero (w / 2)
  refine ⟨mul_ne_zero hE h1, ?_⟩
  rw [debyeSM, show (-1 / 4 : ℂ) = -(1 / 4) by ring, cpow_neg]; field_simp

/-- **DLMF 10.41.13**: `K_ν(νz) = (π/(2ν))^{½}e^{−νη}/(1+z²)^{¼} (∑_{k<ℓ}(−1)^kU_k(p)/ν^k + O(z^{−ℓ}))` as `z → ∞` in
`|ph z| ≤ 3π/2 − δ`, with `ℓ ≥ 1` and `ν > 0` fixed. On the log surface, `z = eʷ`; `(1+z²)^{¼}`, `η`, `p` are continued from the
positive axis (`debyeSM`, `debyeSEta`, `debyeSP`). -/
theorem dlmf_10_41_13 {ν : ℝ} (hν : 0 < ν) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : ∃ C R : ℝ, ∀ w : ℂ,
    |w.im| ≤ 3 * π / 2 - δ → R ≤ w.re → ∃ ρ : ℂ, ‖ρ‖ ≤ C * Real.exp (-(ℓ * w.re)) ∧
      besselKL ν (w + Real.log ν) = (√(π / (2 * ν)) : ℝ) * cexp (-(ν * debyeSEta w)) / debyeSM w *
        (∑ k ∈ Finset.range ℓ, (-1) ^ k * debyeUC k (debyeSP w) / (ν : ℂ) ^ k + ρ) := by
  obtain ⟨N, rfl⟩ : ∃ N, ℓ = N + 1 := ⟨ℓ - 1, by omega⟩
  have hπ := Real.pi_pos
  obtain ⟨C₁, _, h1⟩ := (debyeErr_K hν N).1
  obtain ⟨C, R, h⟩ := besselKN_expansion ν hδ hδ' (N + 1)
  obtain ⟨C', R', h'⟩ := debye_transfer (S := {w | |w.im| ≤ 3 * π / 2 - δ}) (F := fun w => besselKN ν (w + Real.log ν))
    (R := R - Real.log ν) (C₂ := C * (1 / ν) ^ (N + 1)) h1 (fun w hw hwR => by
      obtain ⟨r1, r2⟩ := add_log_re_im ν w
      have b := h (w + Real.log ν) (by rw [r2]; exact hw) (by rw [r1]; linarith)
      rw [exp_neg_add_log hν, exp_re_add_log hν] at b
      exact b.trans (le_of_eq (by ring)))
  refine ⟨C', max R' 1, fun w hw hwR => ⟨_, h' w hw ((le_max_left _ _).trans hwR), ?_⟩⟩
  have hw0 : 0 < w.re := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hwR)
  obtain ⟨m1, m2⟩ := debyeSM_mul_exp w
  have hm := (m2 hw0).1
  have hc : ((√(π / 2) : ℝ) : ℂ) * ((1 / √ν : ℝ) : ℂ) = ((√(π / (2 * ν)) : ℝ) : ℂ) := by
    have : √(π / 2) * (1 / √ν) = √(π / (2 * ν)) := by
      rw [show π / (2 * ν) = π / 2 / ν by field_simp, Real.sqrt_div (by positivity : (0 : ℝ) ≤ π / 2) ν]; ring
    exact_mod_cast this
  have he : cexp (-(ν * debyeSEta w)) * cexp (ν * debyeEt (cexp (-w))) = cexp (-(ν * cexp w)) := by
    rw [← Complex.exp_add, debyeSEta_eq hw0]; congr 1; ring
  rw [show debyePt (cexp (-w)) = debyeSP w from rfl, add_sub_cancel, besselKL_eq_KN, besselKPre, exp_neg_half_add_log hν,
    exp_add_log hν, ← m1, ← hc, ← he]
  field_simp

/-- The derivative version of 10.41.13 (10.41.6 as `z → ∞`): `K_ν′(νz) = −(π/(2ν))^{½}(1+z²)^{¼}e^{−νη}/z
(∑_{k<ℓ}(−1)^kV_k(p)/ν^k + O(z^{−ℓ}))`, `|ph z| ≤ 3π/2 − δ`. -/
theorem dlmf_10_41_13_deriv {ν : ℝ} (hν : 0 < ν) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : ∃ C R : ℝ,
    ∀ w : ℂ, |w.im| ≤ 3 * π / 2 - δ → R ≤ w.re → ∃ ρ : ℂ, ‖ρ‖ ≤ C * Real.exp (-(ℓ * w.re)) ∧
      besselKDL ν (w + Real.log ν) = -((√(π / (2 * ν)) : ℝ) * debyeSM w * cexp (-(ν * debyeSEta w)) / cexp w *
        (∑ k ∈ Finset.range ℓ, (-1) ^ k * debyeVC k (debyeSP w) / (ν : ℂ) ^ k + ρ)) := by
  obtain ⟨N, rfl⟩ : ∃ N, ℓ = N + 1 := ⟨ℓ - 1, by omega⟩
  have hπ := Real.pi_pos
  obtain ⟨C₁, _, h1⟩ := (debyeErr_K hν N).2
  obtain ⟨C, R, h⟩ := hankelH1_deriv_expansion ν hδ hδ' N
  obtain ⟨C', R', h'⟩ := debye_transfer (S := {w | |w.im| ≤ 3 * π / 2 - δ})
    (F := fun w => hankDNorm1L ν (w + Real.log ν + π / 2 * I))
    (R := R - Real.log ν) (C₂ := C * (1 / ν) ^ (N + 1)) h1 (fun w hw hwR => by
      obtain ⟨r1, r2⟩ := add_log_re_im ν w
      obtain ⟨e1, e2⟩ := add_half_re_im (w + Real.log ν)
      obtain ⟨l, u⟩ := abs_le.1 (show |w.im| ≤ 3 * π / 2 - δ from hw)
      have b := h (w + Real.log ν + π / 2 * I) (by rw [e2, r2]; linarith) (by rw [e2, r2]; linarith) (by rw [e1, r1]; linarith)
      rw [sum_shift_half, e1, exp_neg_add_log hν, exp_re_add_log hν] at b
      exact b.trans (le_of_eq (by ring)))
  refine ⟨C', max R' 1, fun w hw hwR => ⟨_, h' w hw ((le_max_left _ _).trans hwR), ?_⟩⟩
  have hw0 : 0 < w.re := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hwR)
  obtain ⟨hm, m2⟩ := (debyeSM_mul_exp w).2 hw0
  have hc : ((√(π / 2) : ℝ) : ℂ) * ((1 / √ν : ℝ) : ℂ) = ((√(π / (2 * ν)) : ℝ) : ℂ) := by
    have : √(π / 2) * (1 / √ν) = √(π / (2 * ν)) := by
      rw [show π / (2 * ν) = π / 2 / ν by field_simp, Real.sqrt_div (by positivity : (0 : ℝ) ≤ π / 2) ν]; ring
    exact_mod_cast this
  have he : cexp (-(ν * debyeSEta w)) * cexp (ν * debyeEt (cexp (-w))) = cexp (-(ν * cexp w)) := by
    rw [← Complex.exp_add, debyeSEta_eq hw0]; congr 1; ring
  have h2 : cexp w = cexp (w / 2) * cexp (w / 2) := by rw [← Complex.exp_add]; congr 1; ring
  have h3 : cexp (-(w / 2)) = (cexp (w / 2))⁻¹ := Complex.exp_neg _
  have hE := Complex.exp_ne_zero (w / 2)
  rw [show debyePt (cexp (-w)) = debyeSP w from rfl, add_sub_cancel, besselKDL_eq, besselKPre, exp_neg_half_add_log hν,
    exp_add_log hν, ← m2, ← hc, ← he]
  generalize cexp (-(ν * debyeSEta w)) = X
  rw [h2, h3]
  field_simp

/-! ### 10.41.12 and the derivative -/

/-- `debyeErr` for `I_ν` (`ν ↦ −ν`) is that for `K_ν` at `−t`, if `d_k(−p) = (−1)^kd_k(p)`. -/
theorem debyeErr_neg {s : ℂ} {ν : ℝ} {c : ℕ → ℂ} {d : ℕ → ℂ → ℂ} {n : ℕ} {C : ℝ} (hd : ∀ k p, d k (-p) = (-1) ^ k * d k p)
    (h : ∀ᶠ t in 𝓝 (0 : ℂ), ‖debyeErr s ν c d n t‖ ≤ C * ‖t‖ ^ n) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ‖debyeErr s (-ν) c d n t‖ ≤ C * ‖t‖ ^ n := by
  have hn : Tendsto (fun t : ℂ => -t) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg (G := ℂ)).tendsto 0
  filter_upwards [hn.eventually h, debyeEt_neg] with t h1 h2
  have h11 : ∀ k : ℕ, (-1 : ℂ) ^ k * (-1) ^ k = 1 := fun k => by rw [← mul_pow]; norm_num
  have hi : ∀ (k : ℕ) (x : ℂ), x / (-(ν : ℂ)) ^ k = (-1) ^ k * x / (ν : ℂ) ^ k := fun k x => by
    rw [neg_pow (ν : ℂ), ← div_div, div_eq_mul_inv x, show ((-1 : ℂ) ^ k)⁻¹ = (-1) ^ k from
      inv_eq_of_mul_eq_one_left (h11 k), mul_comm x]
  have e : debyeErr s (-ν) c d n t = debyeErr s ν c d n (-t) := by
    rw [debyeErr, debyeErr, h2, neg_sq, debyePt_neg]
    have a1 : ((-ν : ℝ) : ℂ) * debyeEt t = ν * -debyeEt t := by push_cast; ring
    have a2 : ∀ k : ℕ, c k / ((-ν : ℝ) : ℂ) ^ k * t ^ k = c k / (ν : ℂ) ^ k * (-t) ^ k := fun k => by
      rw [ofReal_neg, hi, neg_pow t]; ring
    have a3 : ∀ k : ℕ, (-1) ^ k * d k (debyePt t) / ((-ν : ℝ) : ℂ) ^ k = (-1) ^ k * d k (-debyePt t) / (ν : ℂ) ^ k := fun k => by
      rw [ofReal_neg, hi, hd]
    simp only [a1, a2, a3]
  rw [e]
  rwa [norm_neg] at h1

theorem sum_neg_nu (d : ℕ → ℂ) (ν : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (-1) ^ k * d k / ((-ν : ℝ) : ℂ) ^ k = ∑ k ∈ Finset.range n, d k / (ν : ℂ) ^ k :=
  Finset.sum_congr rfl fun k _ => by
    rw [ofReal_neg, neg_pow (ν : ℂ), mul_div_mul_left _ _ (pow_ne_zero k (by norm_num : (-1 : ℂ) ≠ 0))]

/-- Principal values for `|ph z| < ½π`, `|z| > 1`. -/
theorem debyeS_at_log {z : ℂ} (hz : 1 < ‖z‖) (ha : |arg z| < π / 2) : 0 < (log z).re ∧
    debyeSM (log z) = (1 + z ^ 2) ^ (1 / 4 : ℂ) ∧ debyeSEta (log z) = besselEta z ∧
    debyePt (cexp (-log z)) = (1 + z ^ 2) ^ (-1 / 2 : ℂ) := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hr : 0 < (log z).re := by rw [Complex.log_re]; exact Real.log_pos hz
  obtain ⟨a, b, c⟩ := debyeS_eq (w := log z) (by rwa [Complex.log_im]) hr
  obtain ⟨_, m, p, η⟩ := debye_at_log hz0 ha
  exact ⟨hr, a.trans m, b.trans η, c.trans p⟩

/-- **DLMF 10.41.12**: `I_ν(νz) = e^{νη}/((2πν)^{½}(1+z²)^{¼}) (∑_{k<ℓ}U_k(p)/ν^k + O(z^{−ℓ}))` as `z → ∞` in
`|ph z| ≤ ½π − δ`, with `ℓ ≥ 1` and `ν > 0` fixed. -/
theorem dlmf_10_41_12 {ν : ℝ} (hν : 0 < ν) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : ∃ C R : ℝ, ∀ z : ℂ,
    |arg z| ≤ π / 2 - δ → R ≤ ‖z‖ → ∃ ρ : ℂ, ‖ρ‖ ≤ C / ‖z‖ ^ ℓ ∧
      besselI ν (ν * z) = cexp (ν * besselEta z) / ((√(2 * π * ν) : ℝ) * (1 + z ^ 2) ^ (1 / 4 : ℂ)) *
        (∑ k ∈ Finset.range ℓ, debyeUC k ((1 + z ^ 2) ^ (-1 / 2 : ℂ)) / (ν : ℂ) ^ k + ρ) := by
  obtain ⟨N, rfl⟩ : ∃ N, ℓ = N + 1 := ⟨ℓ - 1, by omega⟩
  have hπ := Real.pi_pos
  obtain ⟨C₁, _, h1⟩ := (debyeErr_K hν N).1
  obtain ⟨C, R, h⟩ := besselIN_expansion ν hδ hδ' (N + 1)
  obtain ⟨C', R', h'⟩ := debye_transfer (S := {w | |w.im| ≤ π / 2 - δ}) (F := fun w => besselIN ν (w + Real.log ν))
    (R := R - Real.log ν) (C₂ := C * (1 / ν) ^ (N + 1)) (debyeErr_neg (fun k p => (debyeUC_neg k p).1) h1) (fun w hw hwR => by
      obtain ⟨r1, r2⟩ := add_log_re_im ν w
      have b := h (w + Real.log ν) (by rw [r2]; exact hw) (by rw [r1]; linarith)
      rw [exp_neg_add_log hν (fun k => (-1) ^ k * hankelA ν k), exp_re_add_log hν] at b
      have e : ∀ k : ℕ, hankelA ν k / ((-ν : ℝ) : ℂ) ^ k = (-1) ^ k * hankelA ν k / (ν : ℂ) ^ k := fun k => by
        rw [ofReal_neg, neg_pow (ν : ℂ), ← div_div, div_eq_mul_inv _ ((-1 : ℂ) ^ k), show ((-1 : ℂ) ^ k)⁻¹ = (-1) ^ k from
          inv_eq_of_mul_eq_one_left (by rw [← mul_pow]; norm_num), mul_comm (hankelA ν k)]
      simp only [e]
      exact b.trans (le_of_eq (by ring)))
  refine ⟨C', max (Real.exp R') 2, fun z ha hR => ?_⟩
  obtain ⟨hz0, hRe⟩ := log_re_ge ((le_max_left _ _).trans hR)
  have hz1 : 1 < ‖z‖ := lt_of_lt_of_le one_lt_two ((le_max_right _ _).trans hR)
  have ha' : |arg z| < π / 2 := by linarith
  obtain ⟨hr, m, η, p⟩ := debyeS_at_log hz1 ha'
  have hw' : |(log z).im| < π / 2 := by rwa [Complex.log_im]
  have b := h' (log z) (show |(log z).im| ≤ π / 2 - δ by rwa [Complex.log_im]) hRe
  rw [(log_facts hz0 0).2 (N + 1), ← div_eq_mul_inv, p, sum_neg_nu] at b
  refine ⟨_, b, ?_⟩
  obtain ⟨m1, m2⟩ := debyeSM_mul_exp (log z)
  have hm := (m2 hr).1
  have hs : ((√(2 * π * ν) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have hY := debyeYI_eq_top hν hw'
  rw [debyeYC, Complex.exp_log hz0, ← (debyeS_eq hw' hr).1, ← (debyeS_eq hw' hr).2.1, m1] at hY
  have hη := debyeSEta_eq hr
  rw [Complex.exp_log hz0] at hη
  rw [show debyeSEta (log z) - z = debyeEt (cexp (-log z)) by rw [hη]; ring] at hY
  rw [add_sub_cancel, ← m, ← η, show ((-ν : ℝ) : ℂ) * debyeEt (cexp (-log z)) = -(ν * debyeEt (cexp (-log z))) by push_cast; ring,
    ← hY, show ((-1 : ℝ) : ℂ) * ν * debyeSEta (log z) = -(ν * debyeSEta (log z)) by push_cast; ring, Complex.exp_neg]
  have hE := Complex.exp_ne_zero (ν * debyeSEta (log z))
  field_simp

/-- The derivative version of 10.41.12 (10.41.5 as `z → ∞`): `I_ν′(νz) = (1+z²)^{¼}e^{νη}/((2πν)^{½}z)
(∑_{k<ℓ}V_k(p)/ν^k + O(z^{−ℓ}))`, `|ph z| ≤ ½π − δ`. -/
theorem dlmf_10_41_12_deriv {ν : ℝ} (hν : 0 < ν) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : ∃ C R : ℝ,
    ∀ z : ℂ, |arg z| ≤ π / 2 - δ → R ≤ ‖z‖ → ∃ ρ : ℂ, ‖ρ‖ ≤ C / ‖z‖ ^ ℓ ∧
      deriv (besselI ν) (ν * z) = (1 + z ^ 2) ^ (1 / 4 : ℂ) * cexp (ν * besselEta z) / ((√(2 * π * ν) : ℝ) * z) *
        (∑ k ∈ Finset.range ℓ, debyeVC k ((1 + z ^ 2) ^ (-1 / 2 : ℂ)) / (ν : ℂ) ^ k + ρ) := by
  obtain ⟨N, rfl⟩ : ∃ N, ℓ = N + 1 := ⟨ℓ - 1, by omega⟩
  have hπ := Real.pi_pos
  obtain ⟨C₁, _, h1⟩ := (debyeErr_K hν N).2
  obtain ⟨C, R, h⟩ := besselIN_deriv_expansion ν hδ hδ' N
  set F : ℂ → ℂ := fun w => ν * cexp (-(w + Real.log ν)) * besselIN ν (w + Real.log ν) + besselIN (ν + 1) (w + Real.log ν) with hF
  obtain ⟨C', R', h'⟩ := debye_transfer (S := {w | |w.im| ≤ π / 2 - δ}) (F := F)
    (R := R - Real.log ν) (C₂ := C * (1 / ν) ^ (N + 1)) (debyeErr_neg debyeVC_neg h1) (fun w hw hwR => by
      obtain ⟨r1, r2⟩ := add_log_re_im ν w
      have b := h (w + Real.log ν) (by rw [r2]; exact hw) (by rw [r1]; linarith)
      rw [exp_neg_add_log hν (fun k => (-1) ^ k * hankelB ν k), exp_re_add_log hν] at b
      have e : ∀ k : ℕ, hankelB ν k / ((-ν : ℝ) : ℂ) ^ k = (-1) ^ k * hankelB ν k / (ν : ℂ) ^ k := fun k => by
        rw [ofReal_neg, neg_pow (ν : ℂ), ← div_div, div_eq_mul_inv _ ((-1 : ℂ) ^ k), show ((-1 : ℂ) ^ k)⁻¹ = (-1) ^ k from
          inv_eq_of_mul_eq_one_left (by rw [← mul_pow]; norm_num), mul_comm (hankelB ν k)]
      simp only [e]
      exact b.trans (le_of_eq (by ring)))
  refine ⟨C', max (Real.exp R') 2, fun z ha hR => ?_⟩
  obtain ⟨hz0, hRe⟩ := log_re_ge ((le_max_left _ _).trans hR)
  have hz1 : 1 < ‖z‖ := lt_of_lt_of_le one_lt_two ((le_max_right _ _).trans hR)
  have ha' : |arg z| < π / 2 := by linarith
  obtain ⟨hr, m, η, p⟩ := debyeS_at_log hz1 ha'
  have hw' : |(log z).im| < π / 2 := by rwa [Complex.log_im]
  have b := h' (log z) (show |(log z).im| ≤ π / 2 - δ by rwa [Complex.log_im]) hRe
  rw [(log_facts hz0 0).2 (N + 1), ← div_eq_mul_inv, p, sum_neg_nu] at b
  refine ⟨_, b, ?_⟩
  obtain ⟨hm, m2⟩ := (debyeSM_mul_exp (log z)).2 hr
  have hνz : (ν : ℂ) * z ∈ slitPlane := by
    have harg : arg ((ν : ℂ) * z) = arg z := Complex.arg_ofReal_mul hν z
    rw [mem_slitPlane_iff_arg, harg]
    exact ⟨fun e => by rw [e, abs_of_pos hπ] at ha'; linarith, mul_ne_zero (ofReal_ne_zero.2 hν.ne') hz0⟩
  have hl : log ((ν : ℂ) * z) = log z + Real.log ν := by
    have := log_mul_exp hν hw'; rwa [Complex.exp_log hz0] at this
  have hvi : |(log z + Real.log ν : ℂ).im| < π := by rw [(add_log_re_im ν (log z)).2]; linarith
  have hpre : cexp (ν * z) / (2 * π * (ν * z)) ^ (1 / 2 : ℂ) = ((1 / √(2 * π) : ℝ) : ℂ) *
      (((1 / √ν : ℝ) : ℂ) * cexp (-(log z / 2))) * cexp (ν * z) := by
    have h3 := besselIPre_eq hvi
    rw [besselIPre, exp_neg_half_add_log hν, exp_add_log hν, Complex.exp_log hz0] at h3
    exact h3.symm
  have hc : ((1 / √(2 * π) : ℝ) : ℂ) * ((1 / √ν : ℝ) : ℂ) = (((√(2 * π * ν))⁻¹ : ℝ) : ℂ) := by
    rw [← ofReal_mul]; congr 1
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * π) ν, mul_inv, one_div, one_div]
  have hη := debyeSEta_eq hr
  rw [Complex.exp_log hz0] at hη
  have he : cexp (ν * debyeSEta (log z)) * cexp (((-ν : ℝ) : ℂ) * debyeEt (cexp (-log z))) = cexp (ν * z) := by
    rw [← Complex.exp_add, hη]; congr 1; push_cast; ring
  have h2 : z = cexp (log z / 2) * cexp (log z / 2) := by
    rw [← Complex.exp_add, add_halves, Complex.exp_log hz0]
  have hEh := Complex.exp_ne_zero (log z / 2)
  have hs : ((√(2 * π * ν) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have hFe : (ν : ℂ) * cexp (-log ((ν : ℂ) * z)) * besselIN ν (log ((ν : ℂ) * z)) + besselIN (ν + 1) (log ((ν : ℂ) * z)) =
      F (log z) := by rw [hl, hF]
  rw [add_sub_cancel, deriv_besselI_eq_IN _ hνz, hpre, hFe, ← m, ← η, ← m2, ← he,
    show ∀ a b c d e : ℂ, a * (b * c) * d * e = (a * b) * c * d * e from fun a b c d e => by ring, hc, Complex.exp_neg (log z / 2)]
  generalize F (log z) = X
  generalize cexp (ν * debyeSEta (log z)) = E1
  generalize cexp (((-ν : ℝ) : ℂ) * debyeEt (cexp (-log z))) = E2
  generalize debyeSM (log z) = M at hm ⊢
  rw [show (((√(2 * π * ν))⁻¹ : ℝ) : ℂ) * (cexp (log z / 2))⁻¹ * (E1 * E2) * X =
    M * E1 / ((√(2 * π * ν) : ℝ) * (cexp (log z / 2) * cexp (log z / 2))) * (cexp (log z / 2) / M * E2 * X) by
      push_cast; field_simp, ← h2]

/-- 10.41.13 in the sector `|ph z| ≤ ½π − δ`, principal values. -/
theorem dlmf_10_41_13_principal {ν : ℝ} (hν : 0 < ν) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ C R : ℝ, ∀ z : ℂ, |arg z| ≤ π / 2 - δ → R ≤ ‖z‖ → ∃ ρ : ℂ, ‖ρ‖ ≤ C / ‖z‖ ^ ℓ ∧
      besselK ν (ν * z) = (√(π / (2 * ν)) : ℝ) * cexp (-(ν * besselEta z)) / (1 + z ^ 2) ^ (1 / 4 : ℂ) *
        (∑ k ∈ Finset.range ℓ, (-1) ^ k * debyeUC k ((1 + z ^ 2) ^ (-1 / 2 : ℂ)) / (ν : ℂ) ^ k + ρ) := by
  have hπ := Real.pi_pos
  obtain ⟨C, R, h⟩ := dlmf_10_41_13 hν hδ hδ' hℓ
  refine ⟨C, max (Real.exp R) 2, fun z ha hR => ?_⟩
  obtain ⟨hz0, hRe⟩ := log_re_ge ((le_max_left _ _).trans hR)
  have hz1 : 1 < ‖z‖ := lt_of_lt_of_le one_lt_two ((le_max_right _ _).trans hR)
  have ha' : |arg z| < π / 2 := by linarith
  obtain ⟨_, m, η, p⟩ := debyeS_at_log hz1 ha'
  have hw' : |(log z).im| < π / 2 := by rwa [Complex.log_im]
  obtain ⟨ρ, h1, h2⟩ := h (log z) (by rw [Complex.log_im]; linarith) hRe
  rw [(log_facts hz0 0).2 ℓ, ← div_eq_mul_inv] at h1
  refine ⟨ρ, h1, ?_⟩
  have hl := log_mul_exp hν hw'
  rw [Complex.exp_log hz0] at hl
  rw [← besselKL_log _ (mul_ne_zero (ofReal_ne_zero.2 hν.ne') hz0), hl, h2, m, η, show debyeSP (log z) = _ from p]

end Azurite.DLMF
