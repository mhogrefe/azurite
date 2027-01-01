/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section9Products

@[expose] public section

/-!
# DLMF §10.9(iii): the Mellin–Barnes integral for `J_μ(x) J_ν(x)` (10.9.29)

`g(t) = Γ(−t) Γ(2t + λ + 1) (½x)^{λ+2t} / (Γ(t + μ + 1) Γ(t + ν + 1) Γ(t + λ + 1))`, `λ = μ + ν`,
has simple poles at `t = k ∈ ℕ` with residues `−` the terms of 10.8.3. Close the line `ℜt = σ` to
the right: residues on `[σ, N + ½] × [−T, T]`, `T → ∞` by 5.11.9, `N → ∞` by a factorial ratio.
-/

open Complex Filter Topology Set MeasureTheory Metric
open scoped Real Nat Interval

namespace Azurite.DLMF

/-- The integrand of 10.9.29. -/
noncomputable def mbP (μ ν : ℂ) (x : ℝ) (t : ℂ) : ℂ :=
  Gamma (-t) * Gamma (2 * t + (μ + ν) + 1) * ((x : ℂ) / 2) ^ ((μ + ν) + 2 * t) *
    ((Gamma (t + μ + 1))⁻¹ * (Gamma (t + ν + 1))⁻¹ * (Gamma (t + (μ + ν) + 1))⁻¹)

/-- The analytic factor `h(t)`, with `g(t) = Γ(−t) h(t)`. -/
noncomputable def mbPh (μ ν : ℂ) (x : ℝ) (t : ℂ) : ℂ :=
  Gamma (2 * t + (μ + ν) + 1) * ((x : ℂ) / 2) ^ ((μ + ν) + 2 * t) *
    ((Gamma (t + μ + 1))⁻¹ * (Gamma (t + ν + 1))⁻¹ * (Gamma (t + (μ + ν) + 1))⁻¹)

theorem differentiableAt_inv_Gamma_comp {f : ℂ → ℂ} {t : ℂ} (hf : DifferentiableAt ℂ f t) :
    DifferentiableAt ℂ (fun t => (Gamma (f t))⁻¹) t := by
  have := (Complex.differentiable_one_div_Gamma (f t)).comp t hf
  simpa [Function.comp_def, one_div] using this

theorem differentiableAt_mbPh (μ ν : ℂ) {x : ℝ} (hx : 0 < x) {t : ℂ}
    (ht : ∀ m : ℕ, 2 * t + (μ + ν) + 1 ≠ -m) : DifferentiableAt ℂ (mbPh μ ν x) t := by
  have hx2 : (x : ℂ) / 2 ≠ 0 := div_ne_zero (ofReal_ne_zero.2 hx.ne') two_ne_zero
  unfold mbPh
  refine (((differentiableAt_Gamma _ ht).comp t (by fun_prop)).mul
    (((by fun_prop : DifferentiableAt ℂ (fun t : ℂ => (μ + ν) + 2 * t) t)).const_cpow (Or.inl hx2))).mul
    (((differentiableAt_inv_Gamma_comp (by fun_prop)).mul
      (differentiableAt_inv_Gamma_comp (by fun_prop))).mul
      (differentiableAt_inv_Gamma_comp (by fun_prop)))

theorem mbP_eq (μ ν : ℂ) (x : ℝ) (t : ℂ) : mbP μ ν x t = Gamma (-t) * mbPh μ ν x t := by
  unfold mbP mbPh; ring

/-- `res_{t=k} g = −(−1)^k/k! · h(k)`. -/
theorem residue_mbP (μ ν : ℂ) {x : ℝ} (hx : 0 < x) (hl : -1 / 2 < (μ + ν).re) (k : ℕ) :
    residue (mbP μ ν x) (k : ℂ) (1 / 4) = -((-1) ^ k / k ! * mbPh μ ν x k) := by
  have hpole : ∀ t ∈ ball (k : ℂ) (1 / 4), ∀ m : ℕ, 2 * t + (μ + ν) + 1 ≠ -m := by
    intro t ht m h
    have h1 := congrArg re h
    have h2 : |t.re - k| < 1 / 4 := by
      have := (abs_re_le_norm (t - k)).trans_lt (show ‖t - k‖ < 1 / 4 by rwa [← dist_eq_norm])
      simpa using this
    simp at h1
    have hl' : -1 / 2 < μ.re + ν.re := by simpa using hl
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [abs_lt] at h2
    linarith [h2.1]
  set A : ℂ → ℂ := fun t => -(GammaNum k (-t) * mbPh μ ν x t)
  have hA : DifferentiableOn ℂ A (ball (k : ℂ) (1 / 4)) := by
    intro t ht
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.neg (DifferentiableAt.mul ?_
      (differentiableAt_mbPh μ ν hx (hpole t ht))))
    have hb : -t ∈ ball (-(k : ℂ)) 1 := by
      rw [mem_ball, dist_eq_norm, show -t - -(k : ℂ) = -(t - k) by ring, norm_neg]
      exact (mem_ball.1 ht |> fun h => by rw [dist_eq_norm] at h; linarith)
    exact ((differentiableOn_GammaNum k).differentiableAt (isOpen_ball.mem_nhds hb)).comp t
      differentiableAt_id.neg
  have hF : ∀ t ∈ annulus (k : ℂ) 0 (1 / 4), mbP μ ν x t = A t / (t - k) + 0 := by
    intro t ht
    have hpos := ht.1
    have hlt := ht.2
    have hw : ∀ j ≤ k, -t + j ≠ 0 := by
      intro j _ hj
      have htj : t = (j : ℂ) := by linear_combination -hj
      have hjk : j = k := by
        by_contra hne
        have := one_le_norm_natCast_sub hne
        rw [htj, norm_sub_rev] at hlt
        linarith
      rw [htj, hjk, sub_self, norm_zero] at hpos
      exact lt_irrefl 0 hpos
    have hne : t - k ≠ 0 := fun h => by rw [h, norm_zero] at hpos; exact lt_irrefl 0 hpos
    rw [mbP_eq, Gamma_eq_GammaNum_div hw, add_zero]
    simp only [A]
    rw [show -t + (k : ℂ) = -(t - k) by ring]
    field_simp
  rw [residue_eq_of_eq_div_add (by norm_num) hA (differentiableOn_const 0) hF]
  simp only [A]
  rw [GammaNum_neg_nat]


theorem rpow_between_le {Y τ : ℝ} (hτ : 0 < τ) (h1 : τ / 2 ≤ Y) (h2 : Y ≤ 3 * τ) (e : ℝ) :
    Y ^ e ≤ 6 ^ |e| * τ ^ e := by
  have hY : 0 < Y := by linarith
  rcases le_total 0 e with he | he
  · calc Y ^ e ≤ (3 * τ) ^ e := Real.rpow_le_rpow hY.le h2 he
      _ = 3 ^ e * τ ^ e := Real.mul_rpow (by norm_num) hτ.le
      _ ≤ 6 ^ |e| * τ ^ e := by
          gcongr
          rw [abs_of_nonneg he]
          exact Real.rpow_le_rpow (by norm_num) (by norm_num) he
  · calc Y ^ e ≤ (τ / 2) ^ e := Real.rpow_le_rpow_of_nonpos (by positivity) h1 he
      _ = 2 ^ (-e) * τ ^ e := by
          rw [Real.div_rpow hτ.le (by norm_num), Real.rpow_neg (by norm_num)]; ring
      _ ≤ 6 ^ |e| * τ ^ e := by
          gcongr
          rw [abs_of_nonpos he]
          exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by linarith)

theorem prod_five_Phi (s xf p0 p2 pμ pν pl e0 e2 eμ eν el : ℝ) :
    2 * (s * p0 * e0) * (2 * (s * p2 * e2)) * xf *
      ((1 / 2 * (s * pμ * eμ))⁻¹ * (1 / 2 * (s * pν * eν))⁻¹ * (1 / 2 * (s * pl * el))⁻¹) =
    2 ^ 5 * s ^ 2 / s ^ 3 * xf * (p0 * p2 * pμ⁻¹ * pν⁻¹ * pl⁻¹) * (e0 * e2 * eμ⁻¹ * eν⁻¹ * el⁻¹) := by
  simp only [mul_inv]; ring

/-- The vertical bound `|g(σ + iτ)| ≤ C |τ|^{−2σ − ℜ(μ+ν) − 3/2}` for `σ ∈ [σ₁, σ₂]`, `|τ| ≥ T`. -/
theorem exists_bound_mbP_vertical (μ ν : ℂ) {x : ℝ} (hx : 0 < x) (σ₁ σ₂ : ℝ) :
    ∃ T C : ℝ, 1 ≤ T ∧ 0 ≤ C ∧ ∀ σ ∈ Icc σ₁ σ₂, ∀ τ : ℝ, T ≤ |τ| →
      ‖mbP μ ν x (σ + τ * I)‖ ≤ C * |τ| ^ (-2 * σ - (μ + ν).re - 3 / 2) := by
  set X := 2 * (|σ₁| + |σ₂|) + 2 * (|μ.re| + |ν.re|) + 2
  obtain ⟨T₀, hT₀, hG⟩ := exists_Gamma_vertical_bounds X
  set cm := |μ.im| + |ν.im| + 1
  set T := max (T₀ + 2 * cm) (max (4 * cm) 1)
  set E := 4 * (|σ₁| + |σ₂| + |μ.re| + |ν.re| + 2)
  have hx2 : 0 < x / 2 := by positivity
  have hs := Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 2 * π)
  set C := 2 ^ 5 * Real.sqrt (2 * π) ^ 2 / Real.sqrt (2 * π) ^ 3 *
    ((x / 2) ^ ((μ + ν).re + 2 * σ₁) + (x / 2) ^ ((μ + ν).re + 2 * σ₂)) * (6 ^ E) ^ 5 *
    Real.exp (π / 2 * (2 * cm + 2 * cm))
  refine ⟨T, C, le_trans (le_max_right _ _) (le_max_right _ _), by positivity, fun σ hσ τ hτ => ?_⟩
  set A := |τ|
  have hA1 : 1 ≤ A := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hτ
  have hA4 : 4 * cm ≤ A := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hτ
  have hAT : T₀ + 2 * cm ≤ A := le_trans (le_max_left _ _) hτ
  have hA0 : 0 < A := by linarith
  have hcm : 1 ≤ cm := by simp only [cm]; linarith [abs_nonneg μ.im, abs_nonneg ν.im]
  have hlim : |(μ + ν).im| ≤ cm := by
    simp only [cm, add_im]; linarith [abs_add_le μ.im ν.im]
  have hσabs : |σ| ≤ |σ₁| + |σ₂| := by
    rw [abs_le]; constructor <;> linarith [hσ.1, hσ.2, neg_abs_le σ₁, le_abs_self σ₂, abs_nonneg σ₁,
      abs_nonneg σ₂]
  have hlre : |(μ + ν).re| ≤ |μ.re| + |ν.re| := by simp only [add_re]; exact abs_add_le _ _
  -- the imaginary parts
  have hy : ∀ c : ℝ, |c| ≤ cm → A / 2 ≤ |τ + c| ∧ |τ + c| ≤ 3 * A ∧ T₀ ≤ |τ + c| := fun c hc => by
    have h1 := abs_sub_abs_le_abs_sub τ (-c)
    have h2 := abs_add_le τ c
    rw [sub_neg_eq_add, abs_neg] at h1
    refine ⟨by linarith, by linarith, by linarith⟩
  have hy2 : A / 2 ≤ |2 * τ + (μ + ν).im| ∧ |2 * τ + (μ + ν).im| ≤ 3 * A ∧
      T₀ ≤ |2 * τ + (μ + ν).im| := by
    have h1 := abs_sub_abs_le_abs_sub (2 * τ) (-(μ + ν).im)
    have h2 := abs_add_le (2 * τ) (μ + ν).im
    rw [sub_neg_eq_add, abs_neg, abs_mul, abs_two] at h1
    rw [abs_mul, abs_two] at h2
    refine ⟨by linarith, by linarith, by linarith⟩
  have hX : ∀ r : ℝ, |r| ≤ X → r ∈ Icc (-X) X := fun r hr => abs_le.1 hr
  -- the five Gamma bounds
  set Φ : ℝ → ℝ → ℝ := fun r y => Real.sqrt (2 * π) * |y| ^ (r - 1 / 2) * Real.exp (-(π * |y|) / 2)
  have hΦ : ∀ r y, y ≠ 0 → 0 < Φ r y := fun r y hy => by
    simp only [Φ]; have := abs_pos.2 hy; positivity
  have hσ' := abs_le.1 hσabs
  have g0 := (hG (-σ) (hX _ (by rw [abs_le]; simp only [X]; constructor <;> linarith [hσ'.1, hσ'.2, neg_abs_le μ.re, le_abs_self μ.re, neg_abs_le ν.re, le_abs_self ν.re, abs_nonneg σ₁, abs_nonneg σ₂])) (-τ) (by rw [abs_neg]; linarith)).1
  have g2 := (hG (2 * σ + (μ + ν).re + 1) (hX _ (by rw [abs_le]; simp only [X, add_re]; constructor <;> linarith [hσ'.1, hσ'.2, neg_abs_le μ.re, le_abs_self μ.re, neg_abs_le ν.re, le_abs_self ν.re, abs_nonneg σ₁, abs_nonneg σ₂])) (2 * τ + (μ + ν).im) hy2.2.2).1
  have gμ := (hG (σ + μ.re + 1) (hX _ (by rw [abs_le]; simp only [X]; constructor <;> linarith [hσ'.1, hσ'.2, neg_abs_le μ.re, le_abs_self μ.re, neg_abs_le ν.re, le_abs_self ν.re, abs_nonneg σ₁, abs_nonneg σ₂])) (τ + μ.im)
    (hy μ.im (by simp only [cm]; linarith [abs_nonneg ν.im])).2.2).2
  have gν := (hG (σ + ν.re + 1) (hX _ (by rw [abs_le]; simp only [X]; constructor <;> linarith [hσ'.1, hσ'.2, neg_abs_le μ.re, le_abs_self μ.re, neg_abs_le ν.re, le_abs_self ν.re, abs_nonneg σ₁, abs_nonneg σ₂])) (τ + ν.im)
    (hy ν.im (by simp only [cm]; linarith [abs_nonneg μ.im])).2.2).2
  have gl := (hG (σ + (μ + ν).re + 1) (hX _ (by rw [abs_le]; simp only [X, add_re]; constructor <;> linarith [hσ'.1, hσ'.2, neg_abs_le μ.re, le_abs_self μ.re, neg_abs_le ν.re, le_abs_self ν.re, abs_nonneg σ₁, abs_nonneg σ₂])) (τ + (μ + ν).im) (hy _ hlim).2.2).2
  have e0 : -((σ : ℂ) + τ * I) = ((-σ : ℝ) : ℂ) + ((-τ : ℝ) : ℂ) * I := by push_cast; ring
  have e2 : 2 * ((σ : ℂ) + τ * I) + (μ + ν) + 1 =
      ((2 * σ + (μ + ν).re + 1 : ℝ) : ℂ) + ((2 * τ + (μ + ν).im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have eμ : (σ : ℂ) + τ * I + μ + 1 = ((σ + μ.re + 1 : ℝ) : ℂ) + ((τ + μ.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have eν : (σ : ℂ) + τ * I + ν + 1 = ((σ + ν.re + 1 : ℝ) : ℂ) + ((τ + ν.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have el : (σ : ℂ) + τ * I + (μ + ν) + 1 =
      ((σ + (μ + ν).re + 1 : ℝ) : ℂ) + ((τ + (μ + ν).im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have hcp : ‖((x : ℂ) / 2) ^ ((μ + ν) + 2 * ((σ : ℂ) + τ * I))‖ = (x / 2) ^ ((μ + ν).re + 2 * σ) := by
    rw [show ((x : ℂ) / 2) = ((x / 2 : ℝ) : ℂ) by push_cast; ring, norm_cpow_eq_rpow_re_of_pos hx2]
    congr 1; simp
  set y0 : ℝ := -τ
  set y2 : ℝ := 2 * τ + (μ + ν).im
  set yμ : ℝ := τ + μ.im
  set yν : ℝ := τ + ν.im
  set yl : ℝ := τ + (μ + ν).im
  have hyμ := hy μ.im (by simp only [cm]; linarith [abs_nonneg ν.im])
  have hyν := hy ν.im (by simp only [cm]; linarith [abs_nonneg μ.im])
  have hyl := hy _ hlim
  have hy0 : |y0| = A := abs_neg τ
  have pos : ∀ y : ℝ, A / 2 ≤ |y| → y ≠ 0 := fun y h h0 => by rw [h0, abs_zero] at h; linarith
  have hΦμ := hΦ (σ + μ.re + 1) yμ (pos _ hyμ.1)
  have hΦν := hΦ (σ + ν.re + 1) yν (pos _ hyν.1)
  have hΦl := hΦ (σ + (μ + ν).re + 1) yl (pos _ hyl.1)
  unfold mbP
  rw [e0, e2, eμ, eν, el, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv,
    norm_inv, hcp]
  have hup : ‖Gamma (((-σ : ℝ) : ℂ) + ((-τ : ℝ) : ℂ) * I)‖ *
      ‖Gamma (((2 * σ + (μ + ν).re + 1 : ℝ) : ℂ) + ((2 * τ + (μ + ν).im : ℝ) : ℂ) * I)‖ *
      (x / 2) ^ ((μ + ν).re + 2 * σ) *
      (‖Gamma (((σ + μ.re + 1 : ℝ) : ℂ) + ((τ + μ.im : ℝ) : ℂ) * I)‖⁻¹ *
        ‖Gamma (((σ + ν.re + 1 : ℝ) : ℂ) + ((τ + ν.im : ℝ) : ℂ) * I)‖⁻¹ *
        ‖Gamma (((σ + (μ + ν).re + 1 : ℝ) : ℂ) + ((τ + (μ + ν).im : ℝ) : ℂ) * I)‖⁻¹) ≤
      2 * Φ (-σ) y0 * (2 * Φ (2 * σ + (μ + ν).re + 1) y2) * (x / 2) ^ ((μ + ν).re + 2 * σ) *
        ((1 / 2 * Φ (σ + μ.re + 1) yμ)⁻¹ * (1 / 2 * Φ (σ + ν.re + 1) yν)⁻¹ *
          (1 / 2 * Φ (σ + (μ + ν).re + 1) yl)⁻¹) := by
    gcongr
  refine hup.trans ?_
  -- the powers
  have hE : ∀ r : ℝ, |r| ≤ X → |r - 1 / 2| ≤ E := fun r hr => by
    have := abs_sub r (1 / 2); simp only [X, E] at hr ⊢; rw [abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)] at this
    linarith [abs_nonneg σ₁, abs_nonneg σ₂, abs_nonneg μ.re, abs_nonneg ν.re]
  have h6 : (1 : ℝ) ≤ 6 ^ E := Real.one_le_rpow (by norm_num) (by simp only [E]; positivity)
  have hpow : ∀ (r y : ℝ), |r| ≤ X → A / 2 ≤ |y| → |y| ≤ 3 * A →
      |y| ^ (r - 1 / 2) ≤ 6 ^ E * A ^ (r - 1 / 2) ∧ (|y| ^ (r - 1 / 2))⁻¹ ≤ 6 ^ E * A ^ (-(r - 1 / 2)) := by
    intro r y hr h1 h2
    have hy0 : 0 < |y| := by linarith
    have hEr := hE r hr
    constructor
    · refine (rpow_between_le hA0 h1 h2 _).trans ?_
      gcongr
      · norm_num
    · rw [← Real.rpow_neg hy0.le]
      refine (rpow_between_le hA0 h1 h2 _).trans ?_
      gcongr
      · norm_num
      · rw [abs_neg]; exact hEr
  set sq := Real.sqrt (2 * π)
  set xf := (x / 2) ^ ((μ + ν).re + 2 * σ)
  have hp0 := (hpow (-σ) y0 (by rw [abs_le]; simp only [X]; constructor <;> linarith [hσ'.1, hσ'.2, neg_abs_le μ.re, le_abs_self μ.re, neg_abs_le ν.re, le_abs_self ν.re, abs_nonneg σ₁, abs_nonneg σ₂]) (by rw [hy0]; linarith) (by rw [hy0]; linarith)).1
  have hp2 := (hpow (2 * σ + (μ + ν).re + 1) y2 (by rw [abs_le]; simp only [X, add_re]; constructor <;> linarith [hσ'.1, hσ'.2, neg_abs_le μ.re, le_abs_self μ.re, neg_abs_le ν.re, le_abs_self ν.re, abs_nonneg σ₁, abs_nonneg σ₂]) hy2.1 hy2.2.1).1
  have hpμ := (hpow (σ + μ.re + 1) yμ (by rw [abs_le]; simp only [X]; constructor <;> linarith [hσ'.1, hσ'.2, neg_abs_le μ.re, le_abs_self μ.re, neg_abs_le ν.re, le_abs_self ν.re, abs_nonneg σ₁, abs_nonneg σ₂]) hyμ.1 hyμ.2.1).2
  have hpν := (hpow (σ + ν.re + 1) yν (by rw [abs_le]; simp only [X]; constructor <;> linarith [hσ'.1, hσ'.2, neg_abs_le μ.re, le_abs_self μ.re, neg_abs_le ν.re, le_abs_self ν.re, abs_nonneg σ₁, abs_nonneg σ₂]) hyν.1 hyν.2.1).2
  have hpl := (hpow (σ + (μ + ν).re + 1) yl (by rw [abs_le]; simp only [X, add_re]; constructor <;> linarith [hσ'.1, hσ'.2, neg_abs_le μ.re, le_abs_self μ.re, neg_abs_le ν.re, le_abs_self ν.re, abs_nonneg σ₁, abs_nonneg σ₂]) hyl.1 hyl.2.1).2
  have hexp : Real.exp (-(π * |y0|) / 2) * Real.exp (-(π * |y2|) / 2) *
      (Real.exp (-(π * |yμ|) / 2))⁻¹ * (Real.exp (-(π * |yν|) / 2))⁻¹ *
      (Real.exp (-(π * |yl|) / 2))⁻¹ ≤ Real.exp (π / 2 * (2 * cm + 2 * cm)) := by
    simp only [← Real.exp_neg, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 : 2 * A - cm ≤ |y2| := by
      have := abs_sub_abs_le_abs_sub (2 * τ) (-(μ + ν).im)
      rw [sub_neg_eq_add, abs_neg, abs_mul, abs_two] at this
      simp only [y2]; linarith
    have hμc : |μ.im| ≤ cm := by simp only [cm]; linarith [abs_nonneg ν.im]
    have hνc : |ν.im| ≤ cm := by simp only [cm]; linarith [abs_nonneg μ.im]
    have h2 : |yμ| ≤ A + cm := by have := abs_add_le τ μ.im; simp only [yμ]; linarith
    have h3 : |yν| ≤ A + cm := by have := abs_add_le τ ν.im; simp only [yν]; linarith
    have h4 : |yl| ≤ A + cm := by have := abs_add_le τ (μ + ν).im; simp only [yl]; linarith
    rw [hy0]
    have hlin : -A - |y2| + |yμ| + |yν| + |yl| ≤ 2 * cm + 2 * cm := by linarith
    have := mul_le_mul_of_nonneg_left hlin (le_of_lt (by positivity : (0 : ℝ) < π / 2))
    linarith only [this]
  have hxf : xf ≤ (x / 2) ^ ((μ + ν).re + 2 * σ₁) + (x / 2) ^ ((μ + ν).re + 2 * σ₂) := by
    rcases le_total (x / 2) 1 with h1 | h1
    · have := Real.rpow_le_rpow_of_exponent_ge hx2 h1
        (show (μ + ν).re + 2 * σ₁ ≤ (μ + ν).re + 2 * σ by linarith [hσ.1])
      linarith [Real.rpow_nonneg hx2.le ((μ + ν).re + 2 * σ₂)]
    · have := Real.rpow_le_rpow_of_exponent_le h1
        (show (μ + ν).re + 2 * σ ≤ (μ + ν).re + 2 * σ₂ by linarith [hσ.2])
      linarith [Real.rpow_nonneg hx2.le ((μ + ν).re + 2 * σ₁)]
  have hApow : A ^ (-σ - 1 / 2) * A ^ (2 * σ + (μ + ν).re + 1 - 1 / 2) *
      A ^ (-(σ + μ.re + 1 - 1 / 2)) * A ^ (-(σ + ν.re + 1 - 1 / 2)) *
      A ^ (-(σ + (μ + ν).re + 1 - 1 / 2)) = A ^ (-2 * σ - (μ + ν).re - 3 / 2) := by
    simp only [← Real.rpow_add hA0]; congr 1; simp only [add_re]; ring
  have heq : 2 * Φ (-σ) y0 * (2 * Φ (2 * σ + (μ + ν).re + 1) y2) * xf *
      ((1 / 2 * Φ (σ + μ.re + 1) yμ)⁻¹ * (1 / 2 * Φ (σ + ν.re + 1) yν)⁻¹ *
        (1 / 2 * Φ (σ + (μ + ν).re + 1) yl)⁻¹) =
      2 ^ 5 * sq ^ 2 / sq ^ 3 * xf *
        (|y0| ^ (-σ - 1 / 2) * |y2| ^ (2 * σ + (μ + ν).re + 1 - 1 / 2) *
          (|yμ| ^ (σ + μ.re + 1 - 1 / 2))⁻¹ * (|yν| ^ (σ + ν.re + 1 - 1 / 2))⁻¹ *
          (|yl| ^ (σ + (μ + ν).re + 1 - 1 / 2))⁻¹) *
        (Real.exp (-(π * |y0|) / 2) * Real.exp (-(π * |y2|) / 2) *
          (Real.exp (-(π * |yμ|) / 2))⁻¹ * (Real.exp (-(π * |yν|) / 2))⁻¹ *
          (Real.exp (-(π * |yl|) / 2))⁻¹) := by
    exact prod_five_Phi _ _ _ _ _ _ _ _ _ _ _ _
  rw [heq]
  have hP : |y0| ^ (-σ - 1 / 2) * |y2| ^ (2 * σ + (μ + ν).re + 1 - 1 / 2) *
      (|yμ| ^ (σ + μ.re + 1 - 1 / 2))⁻¹ * (|yν| ^ (σ + ν.re + 1 - 1 / 2))⁻¹ *
      (|yl| ^ (σ + (μ + ν).re + 1 - 1 / 2))⁻¹ ≤ (6 ^ E) ^ 5 * A ^ (-2 * σ - (μ + ν).re - 3 / 2) := by
    rw [← hApow]
    calc _ ≤ (6 ^ E * A ^ (-σ - 1 / 2)) * (6 ^ E * A ^ (2 * σ + (μ + ν).re + 1 - 1 / 2)) *
          (6 ^ E * A ^ (-(σ + μ.re + 1 - 1 / 2))) * (6 ^ E * A ^ (-(σ + ν.re + 1 - 1 / 2))) *
          (6 ^ E * A ^ (-(σ + (μ + ν).re + 1 - 1 / 2))) := by gcongr
      _ = _ := by ring
  have hxs : 0 ≤ xf := Real.rpow_nonneg hx2.le _
  calc 2 ^ 5 * sq ^ 2 / sq ^ 3 * xf * _ * _
      ≤ 2 ^ 5 * sq ^ 2 / sq ^ 3 * ((x / 2) ^ ((μ + ν).re + 2 * σ₁) + (x / 2) ^ ((μ + ν).re + 2 * σ₂)) *
          ((6 ^ E) ^ 5 * A ^ (-2 * σ - (μ + ν).re - 3 / 2)) *
          Real.exp (π / 2 * (2 * cm + 2 * cm)) := by gcongr
    _ = C * A ^ (-2 * σ - (μ + ν).re - 3 / 2) := by simp only [C]; ring


/-- 10.8.3 as a `HasSum`. -/
theorem hasSum_dlmf_10_8_3 (ν μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => (1 / 2 * z) ^ (ν + μ) * ((ascPochhammer ℂ k).eval (ν + μ + k + 1) *
      (-(1 / 4 * z ^ 2)) ^ k / (k ! * Gamma (ν + k + 1) * Gamma (μ + k + 1))))
      (besselJ ν z * besselJ μ z) := by
  set u : ℂ := 1 / 4 * z ^ 2
  have hn : ∀ {a : ℕ → ℂ}, IsEntireCoeff a → Summable fun k => ‖a k * u ^ k‖ := fun ha => by
    simpa [norm_mul, norm_pow] using ha ‖u‖ (norm_nonneg u)
  have hs := (summable_norm_sum_mul_antidiagonal_of_summable_norm (hn (besselC_entire ν))
    (hn (besselC_entire μ))).of_norm
  have hval := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hn (besselC_entire ν))
    (hn (besselC_entire μ))
  have hS : HasSum (fun k => ∑ kl ∈ Finset.antidiagonal k,
      besselC ν kl.1 * u ^ kl.1 * (besselC μ kl.2 * u ^ kl.2))
      (pseries (besselC ν) u * pseries (besselC μ) u) := by
    rw [pseries, pseries, hval]; exact hs.hasSum
  have hJ : besselJ ν z * besselJ μ z =
      (1 / 2 * z) ^ (ν + μ) * (pseries (besselC ν) u * pseries (besselC μ) u) := by
    rw [besselJ_eq_G, besselJ_eq_G μ, cpow_add _ _ (half_mul_ne_zero hz)]; ring
  rw [hJ]
  refine (hS.mul_left _).congr_fun fun k => ?_
  congr 1
  have e : ∑ kl ∈ Finset.antidiagonal k, besselC ν kl.1 * u ^ kl.1 * (besselC μ kl.2 * u ^ kl.2) =
      (∑ kl ∈ Finset.antidiagonal k, besselC ν kl.1 * besselC μ kl.2) * u ^ k := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [Finset.mem_antidiagonal] at hkl
    rw [← hkl, pow_add]; ring
  rw [e, besselC_conv, neg_pow]
  ring_nf

theorem differentiableAt_mbP (μ ν : ℂ) {x : ℝ} (hx : 0 < x) {t : ℂ} (h1 : ∀ m : ℕ, t ≠ m)
    (h2 : ∀ m : ℕ, 2 * t + (μ + ν) + 1 ≠ -m) : DifferentiableAt ℂ (mbP μ ν x) t := by
  have he : mbP μ ν x = fun t => Gamma (-t) * mbPh μ ν x t := funext (mbP_eq μ ν x)
  rw [he]
  exact ((differentiableAt_Gamma (-t) fun m h => h1 m (by linear_combination -h)).comp t
    differentiableAt_id.neg).mul (differentiableAt_mbPh μ ν hx h2)

/-- Vertical lines `ℜt = σ` with `σ > −ℜ(μ+ν)/2 − ¼`, `σ ∉ ℕ` are integrable. -/
theorem integrable_mbP_vertical (μ ν : ℂ) {x : ℝ} (hx : 0 < x) {σ : ℝ}
    (hσ : -(μ + ν).re / 2 - 1 / 4 < σ) (hσn : ∀ m : ℕ, σ ≠ m) :
    Integrable fun y : ℝ => mbP μ ν x (σ + y * I) := by
  obtain ⟨T, C, hT, hC, hb⟩ := exists_bound_mbP_vertical μ ν hx σ σ
  set p := -2 * σ - (μ + ν).re - 3 / 2
  have hp : p < -1 := by simp only [p]; linarith
  have hcont : Continuous fun y : ℝ => mbP μ ν x (σ + y * I) := by
    refine continuous_iff_continuousAt.2 fun y => ((differentiableAt_mbP μ ν hx (fun m h => hσn m
      (by have := congrArg re h; simpa using this)) (fun m h => ?_)).continuousAt).comp (by fun_prop)
    have := congrArg re h; simp at this
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have : -1 / 2 < 2 * σ + (μ + ν).re := by linarith
    simp only [add_re] at this; linarith
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn hcont.continuousOn
  set M := max (C * 2 ^ (-p)) (max B 0 * (1 + T) ^ (-p))
  refine ((integrable_one_add_norm (E := ℝ) (r := -p) (by simp; linarith)).const_mul M).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have h1y : 0 < 1 + |y| := by positivity
  rw [Real.norm_eq_abs, Real.rpow_neg h1y.le]
  rcases le_or_gt T |y| with hy | hy
  · have hy1 : 1 ≤ |y| := hT.trans hy
    refine (hb σ ⟨le_rfl, le_rfl⟩ y hy).trans ?_
    have : |y| ^ p ≤ 2 ^ (-p) * (1 + |y|) ^ p := by
      calc |y| ^ p ≤ ((1 + |y|) / 2) ^ p :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        _ = 2 ^ (-p) * (1 + |y|) ^ p := by
            rw [Real.div_rpow h1y.le (by norm_num), Real.rpow_neg (by norm_num)]; ring
    calc C * |y| ^ p ≤ C * (2 ^ (-p) * (1 + |y|) ^ p) := mul_le_mul_of_nonneg_left this hC
      _ = C * 2 ^ (-p) * ((1 + |y|) ^ (-p))⁻¹ := by
          rw [Real.rpow_neg h1y.le, inv_inv]; ring
      _ ≤ M * ((1 + |y|) ^ (-p))⁻¹ := by
          gcongr; exact le_max_left _ _
  · have hyI : y ∈ Icc (-T) T := abs_le.1 hy.le
    have h1 := (hB y hyI).trans (le_max_left B 0)
    have h2 : 1 ≤ (1 + T) ^ (-p) * ((1 + |y|) ^ (-p))⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    calc ‖mbP μ ν x (σ + y * I)‖ ≤ max B 0 * 1 := by rw [mul_one]; exact h1
      _ ≤ max B 0 * ((1 + T) ^ (-p) * ((1 + |y|) ^ (-p))⁻¹) :=
          mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
      _ = max B 0 * (1 + T) ^ (-p) * ((1 + |y|) ^ (-p))⁻¹ := by ring
      _ ≤ M * ((1 + |y|) ^ (-p))⁻¹ := by gcongr; exact le_max_right _ _


/-- One step to the right: `|g(t + 1)| ≤ |g(t)| · (x/2)² (2 + |λ+1|)(2 + |λ|) / d²`. -/
theorem norm_mbP_succ_le (μ ν : ℂ) {x : ℝ} (hx : 0 < x) {t : ℂ} {d : ℝ} (hd : 0 < d)
    (hre : 1 ≤ t.re) (hμ : d ≤ (t + μ + 1).re) (hν : d ≤ (t + ν + 1).re)
    (hl : 1 ≤ (t + (μ + ν) + 1).re) (hl2 : 0 < (2 * t + (μ + ν) + 1).re) :
    ‖mbP μ ν x (t + 1)‖ ≤ ‖mbP μ ν x t‖ *
      ((x / 2) ^ 2 * (2 + ‖μ + ν + 1‖) * (2 + ‖μ + ν‖) / d ^ 2) := by
  have hx2 : (x : ℂ) / 2 ≠ 0 := div_ne_zero (ofReal_ne_zero.2 hx.ne') two_ne_zero
  have ne : ∀ w : ℂ, 0 < w.re → w ≠ 0 := fun w hw h => by rw [h, zero_re] at hw; exact lt_irrefl 0 hw
  have n1 : -(t + 1) ≠ 0 := fun h => by have := congrArg re h; simp at this; linarith
  have n2 : 2 * t + (μ + ν) + 1 ≠ 0 := ne _ hl2
  have n3 : 2 * t + (μ + ν) + 1 + 1 ≠ 0 := ne _ (by simp at hl2 ⊢; linarith)
  have nμ : t + μ + 1 ≠ 0 := ne _ (by linarith)
  have nν : t + ν + 1 ≠ 0 := ne _ (by linarith)
  have nl : t + (μ + ν) + 1 ≠ 0 := ne _ (by linarith)
  have gμ : Gamma (t + μ + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have gν : Gamma (t + ν + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have gl : Gamma (t + (μ + ν) + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have e1 : Gamma (-t) = -(t + 1) * Gamma (-(t + 1)) := by
    rw [← Complex.Gamma_add_one _ n1]; ring_nf
  have e2 : Gamma (2 * (t + 1) + (μ + ν) + 1) =
      (2 * t + (μ + ν) + 1 + 1) * ((2 * t + (μ + ν) + 1) * Gamma (2 * t + (μ + ν) + 1)) := by
    rw [← Complex.Gamma_add_one _ n2, ← Complex.Gamma_add_one _ n3]; ring_nf
  have eμ : Gamma (t + 1 + μ + 1) = (t + μ + 1) * Gamma (t + μ + 1) := by
    rw [← Complex.Gamma_add_one _ nμ]; ring_nf
  have eν : Gamma (t + 1 + ν + 1) = (t + ν + 1) * Gamma (t + ν + 1) := by
    rw [← Complex.Gamma_add_one _ nν]; ring_nf
  have el : Gamma (t + 1 + (μ + ν) + 1) = (t + (μ + ν) + 1) * Gamma (t + (μ + ν) + 1) := by
    rw [← Complex.Gamma_add_one _ nl]; ring_nf
  have ex : ((x : ℂ) / 2) ^ ((μ + ν) + 2 * (t + 1)) = ((x : ℂ) / 2) ^ ((μ + ν) + 2 * t) * ((x : ℂ) / 2) ^ 2 := by
    rw [show (μ + ν) + 2 * (t + 1) = ((μ + ν) + 2 * t) + ((2 : ℕ) : ℂ) by push_cast; ring,
      cpow_add _ _ hx2, cpow_natCast]
  have hrel : mbP μ ν x (t + 1) = mbP μ ν x t * (((x : ℂ) / 2) ^ 2 *
      ((2 * t + (μ + ν) + 1 + 1) * (2 * t + (μ + ν) + 1)) /
      (-(t + 1) * (t + μ + 1) * (t + ν + 1) * (t + (μ + ν) + 1))) := by
    unfold mbP
    rw [e2, eμ, eν, el, ex, e1, show -(t + 1) = -t - 1 by ring]
    have n1' : -t - 1 ≠ 0 := by rw [← show -(t + 1) = -t - 1 by ring]; exact n1
    field_simp
  rw [hrel, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, norm_pow,
    show ‖(x : ℂ) / 2‖ = x / 2 by rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]; norm_num]
  have b1 : ‖2 * t + (μ + ν) + 1 + 1‖ ≤ (2 + ‖μ + ν‖) * ‖t + 1‖ := by
    have h1 : 1 ≤ ‖t + 1‖ := le_trans (by simp; linarith) (re_le_norm _)
    calc ‖2 * t + (μ + ν) + 1 + 1‖ = ‖2 * (t + 1) + (μ + ν)‖ := by ring_nf
      _ ≤ 2 * ‖t + 1‖ + ‖μ + ν‖ := (norm_add_le _ _).trans (by rw [norm_mul, RCLike.norm_ofNat])
      _ ≤ (2 + ‖μ + ν‖) * ‖t + 1‖ := by nlinarith [norm_nonneg (μ + ν)]
  have b2 : ‖2 * t + (μ + ν) + 1‖ ≤ (2 + ‖μ + ν + 1‖) * ‖t + (μ + ν) + 1‖ := by
    have h1 : 1 ≤ ‖t + (μ + ν) + 1‖ := le_trans hl (re_le_norm _)
    calc ‖2 * t + (μ + ν) + 1‖ = ‖2 * (t + (μ + ν) + 1) - (μ + ν + 1)‖ := by ring_nf
      _ ≤ 2 * ‖t + (μ + ν) + 1‖ + ‖μ + ν + 1‖ :=
          (norm_sub_le _ _).trans (by rw [norm_mul, RCLike.norm_ofNat])
      _ ≤ (2 + ‖μ + ν + 1‖) * ‖t + (μ + ν) + 1‖ := by nlinarith [norm_nonneg (μ + ν + 1)]
  have b3 : d ≤ ‖t + μ + 1‖ := hμ.trans (re_le_norm _)
  have b4 : d ≤ ‖t + ν + 1‖ := hν.trans (re_le_norm _)
  have p1 : 0 < ‖t + 1‖ := norm_pos_iff.2 (fun h => n1 (by rw [h, neg_zero]))
  have p2 : 0 < ‖t + (μ + ν) + 1‖ := norm_pos_iff.2 nl
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc (x / 2) ^ 2 * (‖2 * t + (μ + ν) + 1 + 1‖ * ‖2 * t + (μ + ν) + 1‖) * d ^ 2
      ≤ (x / 2) ^ 2 * ((2 + ‖μ + ν‖) * ‖t + 1‖ * ((2 + ‖μ + ν + 1‖) * ‖t + (μ + ν) + 1‖)) *
          (‖t + μ + 1‖ * ‖t + ν + 1‖) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul b1 b2 (norm_nonneg _)
          (by positivity)) (by positivity)) ?_ (by positivity) (by positivity)
        rw [sq]; exact mul_le_mul b3 b4 hd.le (by positivity)
    _ = _ := by ring

/-- `n` steps: on `t₀ + n` with `ℜt₀ = σ₀ ≥ |ℜμ| + |ℜν| + 1`,
`|g(t₀ + n)| ≤ |g(t₀)| Kⁿ/(n!)²`. -/
theorem norm_mbP_add_nat_le (μ ν : ℂ) {x : ℝ} (hx : 0 < x) {t₀ : ℂ}
    (h0 : |μ.re| + |ν.re| + 1 ≤ t₀.re) (n : ℕ) :
    ‖mbP μ ν x (t₀ + n)‖ ≤ ‖mbP μ ν x t₀‖ *
      (((x / 2) ^ 2 * (2 + ‖μ + ν + 1‖) * (2 + ‖μ + ν‖)) ^ n / ((n ! : ℝ) ^ 2)) := by
  set K := (x / 2) ^ 2 * (2 + ‖μ + ν + 1‖) * (2 + ‖μ + ν‖)
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : (0 : ℝ) < n + 1 := by positivity
    have hre : ((t₀ + n).re) = t₀.re + n := by simp
    have hstep := norm_mbP_succ_le μ ν hx (t := t₀ + n) (d := n + 1) hd
      (by rw [hre]; linarith [h0, neg_abs_le μ.re, neg_abs_le ν.re, abs_nonneg μ.re, abs_nonneg ν.re, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      (by simp; linarith [h0, neg_abs_le μ.re, neg_abs_le ν.re, abs_nonneg μ.re, abs_nonneg ν.re, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      (by simp; linarith [h0, neg_abs_le μ.re, neg_abs_le ν.re, abs_nonneg μ.re, abs_nonneg ν.re, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      (by simp; linarith [h0, neg_abs_le μ.re, neg_abs_le ν.re, abs_nonneg μ.re, abs_nonneg ν.re, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      (by simp; linarith [h0, neg_abs_le μ.re, neg_abs_le ν.re, abs_nonneg μ.re, abs_nonneg ν.re, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    rw [show t₀ + ((n + 1 : ℕ) : ℂ) = t₀ + n + 1 by push_cast; ring]
    refine hstep.trans ?_
    have hK : 0 ≤ K := by positivity
    calc ‖mbP μ ν x (t₀ + n)‖ * (K / ((n : ℝ) + 1) ^ 2)
        ≤ ‖mbP μ ν x t₀‖ * (K ^ n / ((n ! : ℝ) ^ 2)) * (K / ((n : ℝ) + 1) ^ 2) := by gcongr
      _ = ‖mbP μ ν x t₀‖ * (K ^ (n + 1) / (((n + 1) ! : ℕ) : ℝ) ^ 2) := by
        rw [Nat.factorial_succ]; push_cast; field_simp; ring


theorem tendsto_mbP_horizontal (μ ν : ℂ) {x : ℝ} (hx : 0 < x) {σ₁ σ₂ : ℝ} (h12 : σ₁ ≤ σ₂)
    (hσ : -2 * σ₁ - (μ + ν).re - 3 / 2 < 0) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    Tendsto (fun T : ℝ => ∫ σ in σ₁..σ₂, mbP μ ν x (σ + (s * T : ℝ) * I)) atTop (𝓝 0) := by
  obtain ⟨T₁, C, hT₁, hC, hb⟩ := exists_bound_mbP_vertical μ ν hx σ₁ σ₂
  set q := -2 * σ₁ - (μ + ν).re - 3 / 2
  refine squeeze_zero_norm' (a := fun T : ℝ => C * T ^ q * |σ₂ - σ₁|) ?_ ?_
  · filter_upwards [eventually_ge_atTop T₁] with T hT
    have hT1 : 1 ≤ T := hT₁.trans hT
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ' => ?_
    have hσI : σ ∈ Icc σ₁ σ₂ := by
      rw [uIoc_of_le h12] at hσ'; exact ⟨hσ'.1.le, hσ'.2⟩
    have habs : |s * T| = T := by
      rcases hs with rfl | rfl <;> simp [abs_of_pos (by linarith : (0 : ℝ) < T)]
    have := hb σ hσI (s * T) (by rw [habs]; exact hT)
    rw [habs] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by simp only [q]; linarith [hσI.1])
  · have := ((tendsto_rpow_neg_atTop (y := -q) (by linarith)).const_mul C).mul_const |σ₂ - σ₁|
    simp only [neg_neg, mul_zero, zero_mul] at this
    exact this

/-- The residue theorem on `[σ, N + ½] × [−T, T]`. -/
theorem rect_mbP (μ ν : ℂ) {x : ℝ} (hx : 0 < x) {σ : ℝ} (hσ : -(μ + ν).re / 2 - 1 / 4 < σ)
    (hσ0 : σ < 0) {T : ℝ} (hT : 0 < T) (N : ℕ) :
    rectBoundary (mbP μ ν x) ⟨σ, -T⟩ ⟨(N : ℝ) + 1 / 2, T⟩ =
      2 * π * I * ∑ k ∈ Finset.range (N + 1), -((-1) ^ k / k ! * mbPh μ ν x k) := by
  have hl : -1 / 2 < (μ + ν).re := by linarith
  set S : Finset ℂ := (Finset.range (N + 1)).image fun k : ℕ => (k : ℂ)
  set U : Set ℂ := {t | σ - 1 / 4 < t.re ∧ t.re < (N : ℝ) + 3 / 4}
  have hinj : Set.InjOn (fun k : ℕ => (k : ℂ)) (Finset.range (N + 1)) := fun a _ b _ h => by
    simpa using h
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [rectBoundary_eq_sum_residues (p := ⟨σ, -T⟩) (q := ⟨(N : ℝ) + 1 / 2, T⟩) (by simp; linarith)
    (by simp; linarith) (U := U)
    ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const))
    (fun t ht => ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩) (S := S)
    (fun s hs => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hs
      have hkN : (k : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      simp only [natCast_re, natCast_im]
      exact ⟨by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)], by linarith, by linarith, hT⟩)
    (fun t ht => (differentiableAt_mbP μ ν hx (fun m hm => ht.2 (by
        have hre := ht.1.2
        rw [hm, natCast_re] at hre
        have : m < N + 1 := by
          have : (m : ℝ) < N + 1 := by linarith
          exact_mod_cast this
        exact Finset.mem_image.2 ⟨m, Finset.mem_range.2 this, hm.symm⟩))
      (fun m hm => by
        have := congrArg re hm
        simp at this
        have hre := ht.1.1
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have : 0 < 2 * t.re + (μ + ν).re + 1 := by linarith
        simp only [add_re] at this; linarith)).differentiableWithinAt)
    (fun _ => 1 / 4) (fun s hs => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hs
      have hkN : (k : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      refine ⟨by norm_num, fun t ht => ?_, fun t ht hne => ?_⟩
      · have := (abs_re_le_norm (t - (k : ℂ))).trans
          (show ‖t - (k : ℂ)‖ ≤ 1 / 4 from by rw [← dist_eq_norm]; exact (mem_ball.1 ht).le)
        rw [abs_le] at this
        simp only [sub_re, natCast_re] at this
        exact ⟨by linarith [this.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)], by linarith [this.2]⟩
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
        have hjk : k ≠ j := fun h => hne (by rw [h])
        rw [dist_eq_norm]
        linarith [one_le_norm_natCast_sub hjk])]
  rw [Finset.sum_image hinj]
  congr 1
  exact Finset.sum_congr rfl fun k _ => residue_mbP μ ν hx hl k


/-- The residue terms are those of 10.8.3. -/
theorem mbPh_term_eq (μ ν : ℂ) {x : ℝ} (hx : 0 < x) (hl : -1 / 2 < (μ + ν).re) (k : ℕ) :
    (-1) ^ k / k ! * mbPh μ ν x k = (1 / 2 * (x : ℂ)) ^ (μ + ν) *
      ((ascPochhammer ℂ k).eval (μ + ν + k + 1) * (-(1 / 4 * (x : ℂ) ^ 2)) ^ k /
        (k ! * Gamma (μ + k + 1) * Gamma (ν + k + 1))) := by
  have hx2 : (x : ℂ) / 2 ≠ 0 := div_ne_zero (ofReal_ne_zero.2 hx.ne') two_ne_zero
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hl' : -1 / 2 < μ.re + ν.re := by simpa using hl
  have hk1 : 0 < (μ + ν + k + 1).re := by simp; linarith
  rw [dlmf_5_2_5 (not_mem_gammaPoles_of_re_pos hk1), mbPh,
    show (μ + ν) + 2 * (k : ℂ) = (μ + ν) + ((2 * k : ℕ) : ℂ) by push_cast; ring,
    cpow_add _ _ hx2, cpow_natCast,
    show (-(1 / 4 * (x : ℂ) ^ 2)) ^ k = (-1) ^ k * ((x : ℂ) / 2) ^ (2 * k) by
      rw [pow_mul, ← mul_pow]; congr 1; ring,
    show 1 / 2 * (x : ℂ) = (x : ℂ) / 2 by ring,
    show μ + ν + k + 1 + k = 2 * (k : ℂ) + (μ + ν) + 1 by ring,
    show (k : ℂ) + μ + 1 = μ + k + 1 by ring, show (k : ℂ) + ν + 1 = ν + k + 1 by ring,
    show (k : ℂ) + (μ + ν) + 1 = μ + ν + k + 1 by ring]
  have hf : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hG : Gamma (μ + ν + k + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hk1
  generalize Gamma (μ + k + 1) = A
  generalize Gamma (ν + k + 1) = B
  by_cases hAB : A * B = 0
  · rcases mul_eq_zero.1 hAB with hA | hB
    · simp [hA]
    · simp [hB]
  · obtain ⟨hA, hB⟩ := mul_ne_zero_iff.1 hAB
    field_simp

/-- **DLMF 10.9.29**: for `x > 0`,
`J_μ(x) J_ν(x) = (2πi)⁻¹ ∫_{−i∞}^{i∞} Γ(−t) Γ(2t + μ + ν + 1) (½x)^{μ+ν+2t} /
(Γ(t + μ + 1) Γ(t + ν + 1) Γ(t + μ + ν + 1)) dt`, along the line `ℜt = σ` with
`−ℜ(μ+ν)/2 − ¼ < σ < 0`, which separates the poles of `Γ(−t)` from those of
`Γ(2t + μ + ν + 1)` (such a line exists when `ℜ(μ + ν) > −½`). -/
theorem dlmf_10_9_29 (μ ν : ℂ) {x : ℝ} (hx : 0 < x) {σ : ℝ}
    (hσ : -(μ + ν).re / 2 - 1 / 4 < σ) (hσ0 : σ < 0) :
    besselJ μ x * besselJ ν x = 1 / (2 * π * I) * (I * ∫ τ : ℝ,
      Gamma (-((σ : ℂ) + τ * I)) * Gamma (2 * ((σ : ℂ) + τ * I) + (μ + ν) + 1) *
        ((x : ℂ) / 2) ^ ((μ + ν) + 2 * ((σ : ℂ) + τ * I)) /
        (Gamma ((σ : ℂ) + τ * I + μ + 1) * Gamma ((σ : ℂ) + τ * I + ν + 1) *
          Gamma ((σ : ℂ) + τ * I + (μ + ν) + 1))) := by
  have hl : -1 / 2 < (μ + ν).re := by linarith
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  set G := mbP μ ν x
  have h0 : (2 * π * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero
  set S : ℕ → ℂ := fun N => ∑ k ∈ Finset.range (N + 1), (-1) ^ k / k ! * mbPh μ ν x k
  have hσn : ∀ m : ℕ, σ ≠ m := fun m h => by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have hL : Integrable fun y : ℝ => G (σ + y * I) := integrable_mbP_vertical μ ν hx hσ hσn
  have hRn : ∀ N : ℕ, Integrable fun y : ℝ => G ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + y * I) := fun N =>
    integrable_mbP_vertical μ ν hx (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) fun m h => by
      have h2 : ((N : ℝ) + 1 / 2) - m = 0 := by linarith
      have h3 : (((N : ℤ) - m : ℤ) : ℝ) = -(1 / 2) := by push_cast; linarith
      have h4 : (-1 : ℝ) < ((N : ℤ) - m : ℤ) := by rw [h3]; norm_num
      have h5 : (((N : ℤ) - m : ℤ) : ℝ) < 0 := by rw [h3]; norm_num
      have h6 : (-1 : ℤ) < (N : ℤ) - m := by exact_mod_cast h4
      have h7 : (N : ℤ) - m < 0 := by exact_mod_cast h5
      omega
  -- step 1: for each `N`
  have hstep : ∀ N : ℕ, I * (∫ y : ℝ, G (σ + y * I)) =
      2 * π * I * S N + I * ∫ y : ℝ, G ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + y * I) := by
    intro N
    have hR : ∀ᶠ T : ℝ in atTop, rectBoundary G ⟨σ, -T⟩ ⟨(N : ℝ) + 1 / 2, T⟩ = 2 * π * I * -S N := by
      filter_upwards [eventually_gt_atTop 0] with T hT
      rw [rect_mbP μ ν hx hσ hσ0 hT N, Finset.sum_neg_distrib]
    have hσN : σ ≤ (N : ℝ) + 1 / 2 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have hb := tendsto_mbP_horizontal μ ν hx hσN (by linarith) (-1) (Or.inr rfl)
    have ht := tendsto_mbP_horizontal μ ν hx hσN (by linarith) 1 (Or.inl rfl)
    have hr := intervalIntegral_tendsto_integral (hRn N) tendsto_neg_atTop_atBot tendsto_id
    have hl' := intervalIntegral_tendsto_integral hL tendsto_neg_atTop_atBot tendsto_id
    have hlim : Tendsto (fun T : ℝ => rectBoundary G ⟨σ, -T⟩ ⟨(N : ℝ) + 1 / 2, T⟩) atTop
        (𝓝 (0 - 0 + I * (∫ y : ℝ, G ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + y * I)) -
          I * ∫ y : ℝ, G (σ + y * I))) := by
      refine (((hb.sub ht).add (hr.const_mul I)).sub (hl'.const_mul I)).congr fun T => ?_
      rw [rectBoundary_strip]
      simp only [id]
      congr 3 <;> refine intervalIntegral.integral_congr fun σ' _ => ?_ <;> congr 1 <;> push_cast <;>
        ring
    have := tendsto_nhds_unique (tendsto_const_nhds.congr' (hR.mono fun T h => h.symm)) hlim
    linear_combination this
  -- step 2: `S N → J_μ J_ν`
  have hS : Tendsto S atTop (𝓝 (besselJ μ x * besselJ ν x)) := by
    have hs := hasSum_dlmf_10_8_3 μ ν hx0
    have hs' : HasSum (fun k : ℕ => (-1) ^ k / k ! * mbPh μ ν x k) (besselJ μ x * besselJ ν x) :=
      hs.congr_fun fun k => mbPh_term_eq μ ν hx hl k
    exact hs'.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  -- step 3: the right lines vanish
  obtain ⟨M, hM⟩ := exists_nat_ge (|μ.re| + |ν.re| + 1)
  set K := (x / 2) ^ 2 * (2 + ‖μ + ν + 1‖) * (2 + ‖μ + ν‖)
  set t₀ : ℝ → ℂ := fun y => (((M : ℝ) + 1 / 2 : ℝ) : ℂ) + y * I
  have hR0 : Tendsto (fun n : ℕ => ∫ y : ℝ, G ((((((M + n : ℕ) : ℝ) + 1 / 2 : ℝ)) : ℂ) + y * I))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ => K ^ n / n ! * ∫ y : ℝ, ‖G (t₀ y)‖)
      (Eventually.of_forall fun n => ?_) ?_
    · refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      refine integral_mono (hRn (M + n)).norm ((hRn M).norm.const_mul _) fun y => ?_
      have hpt : ((((M + n : ℕ) : ℝ) + 1 / 2 : ℝ) : ℂ) + y * I = t₀ y + n := by
        simp only [t₀]; push_cast; ring
      have h0' : |μ.re| + |ν.re| + 1 ≤ (t₀ y).re := by simp [t₀]; linarith
      rw [hpt]
      refine (norm_mbP_add_nat_le μ ν hx h0' n).trans ?_
      rw [mul_comm]
      have hF : (1 : ℝ) ≤ n ! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 n.factorial_ne_zero
      have hK : 0 ≤ K := by positivity
      gcongr
      nlinarith
    · have := (FloorSemiring.tendsto_pow_div_factorial_atTop K).mul_const (∫ y : ℝ, ‖G (t₀ y)‖)
      simpa using this
  have hR : Tendsto (fun N : ℕ => ∫ y : ℝ, G ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + y * I)) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat M]
    refine hR0.congr fun n => ?_
    simp only [add_comm M n]
  -- conclude
  have hlim1 : Tendsto (fun N => 2 * π * I * S N + I * ∫ y : ℝ, G ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + y * I))
      atTop (𝓝 (2 * π * I * (besselJ μ x * besselJ ν x) + I * 0)) :=
    (hS.const_mul _).add (hR.const_mul I)
  rw [mul_zero, add_zero] at hlim1
  have he := tendsto_nhds_unique (hlim1.congr fun N => (hstep N).symm) tendsto_const_nhds
  have hconv : ∫ τ : ℝ, Gamma (-((σ : ℂ) + τ * I)) * Gamma (2 * ((σ : ℂ) + τ * I) + (μ + ν) + 1) *
      ((x : ℂ) / 2) ^ ((μ + ν) + 2 * ((σ : ℂ) + τ * I)) /
      (Gamma ((σ : ℂ) + τ * I + μ + 1) * Gamma ((σ : ℂ) + τ * I + ν + 1) *
        Gamma ((σ : ℂ) + τ * I + (μ + ν) + 1)) = ∫ y : ℝ, G (σ + y * I) := by
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    simp only [G, mbP, div_eq_mul_inv, mul_inv]
  rw [hconv, eq_comm, one_div_mul_eq_div, div_eq_iff h0]
  linear_combination -he

end Azurite.DLMF
