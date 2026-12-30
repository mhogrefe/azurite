/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12ParisInt

@[expose] public section

/-!
# Paris's expansion: the remainder

For `ε = ±1`, `ℜb ≥ 0` and `z → ∞` in `|ph z| ≤ π/2 − δ`,

`∫₀^∞ e^{−bτ − zτ²/2} e^{−z h(ετ)} dτ = ∑_{j≤m} (−z)ʲ ∑_{ℓ≤m} [t^{ℓ+2j}](hʲ/j!) ε^{ℓ+2j} M_{ℓ+2j}(b, z)
  + O(|z|^{−m/2−1})`,

uniformly in `b` (**`parisJ_sub_parisSum_le`**).

* `norm_cexp_sub_expPartialSum_le`: `|e^w − ∑_{j≤m} wʲ/j!| ≤ |w|^{m+1} max(1, e^{ℜw})`.
* `gaussMoment_le`: `∫₀^∞ τᵖ e^{cτ} e^{−κyτ²} dτ ≤ C y^{−(p+1)/2}` for `y ≥ 1`.
* `paris_lower`: `τ²/2 + h(±τ) ≥ τ²/4` on `[0, 1]` and `≥ τ/5` on `[1, ∞)`.
* `paris_pointwise`: the integrand minus its expansion is at most `parisMaj`: the Taylor remainder
  of `e^w` at `w = −z h(ετ)` (note `|e^{−zτ²/2}| max(1, e^{ℜw}) = e^{−ℜz·min(τ²/2, τ²/2 + h)}`), and
  the Taylor remainders of `h(ετ)ʲ` of order `2j + m + 1`.
-/

open Complex Finset Filter Topology MeasureTheory Set
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The remainder of the exponential series -/

theorem expPartialSum_zero_arg (n : ℕ) : expPartialSum n 0 = 1 := by
  rw [expPartialSum, sum_eq_single 0] <;> simp +contextual

theorem expPartialSum_succ_sub (n : ℕ) (u : ℂ) :
    expPartialSum (n + 1) u - u ^ (n + 1) / ((n + 1) ! : ℂ) = expPartialSum n u := by
  rw [expPartialSum, expPartialSum, sum_range_succ _ (n + 1)]; ring

/-- **`|e^w − ∑_{j≤m} wʲ/j!| ≤ |w|^{m+1} max(1, e^{ℜw})`.** -/
theorem norm_cexp_sub_expPartialSum_le : ∀ (m : ℕ) (w : ℂ),
    ‖cexp w - expPartialSum m w‖ ≤ ‖w‖ ^ (m + 1) * max 1 (Real.exp w.re) := by
  have hM : ∀ (w : ℂ) (s : ℝ), s ∈ Ico (0 : ℝ) 1 →
      max 1 (Real.exp (s * w.re)) ≤ max 1 (Real.exp w.re) := by
    intro w s hs
    refine max_le (le_max_left _ _) ?_
    rcases le_or_gt 0 w.re with h | h
    · exact le_max_of_le_right (Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2]))
    · exact le_max_of_le_left (Real.exp_le_one_iff.mpr (by nlinarith [hs.1, hs.2]))
  have hd : ∀ (n : ℕ) (w : ℂ) (s : ℝ), HasDerivAt
      (fun s : ℝ => cexp (s * w) - expPartialSum (n + 1) (s * w))
      ((cexp (s * w) - expPartialSum n (s * w)) * w) s := by
    intro n w s
    have h1 := ((Complex.hasDerivAt_exp ((s : ℂ) * w)).sub
      (hasDerivAt_expPartialSum (n + 1) ((s : ℂ) * w))).comp (s : ℂ) (hasDerivAt_mul_const w)
    have h2 := h1.comp_ofReal
    refine h2.congr_deriv ?_
    rw [← expPartialSum_succ_sub n]
  intro m
  induction m with
  | zero =>
    intro w
    have hd0 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => cexp (s * w)) (cexp (s * w) * w) s := fun s =>
      (((Complex.hasDerivAt_exp ((s : ℂ) * w))).comp (s : ℂ) (hasDerivAt_mul_const w)).comp_ofReal
    have := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun s : ℝ => cexp (s * w)) (C := ‖w‖ ^ 1 * max 1 (Real.exp w.re))
      (fun s _ => (hd0 s).hasDerivWithinAt) (fun s hs => by
        rw [norm_mul, Complex.norm_exp, pow_one, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have : ((s : ℂ) * w).re = s * w.re := by simp
        rw [this]
        exact (le_max_right _ _).trans (hM w s hs))
    simpa [expPartialSum] using this
  | succ m ih =>
    intro w
    have := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun s : ℝ => cexp (s * w) - expPartialSum (m + 1) (s * w))
      (C := ‖w‖ ^ (m + 1 + 1) * max 1 (Real.exp w.re))
      (fun s _ => (hd m w s).hasDerivWithinAt) (fun s hs => by
        rw [norm_mul]
        have h1 := ih ((s : ℂ) * w)
        have hre : ((s : ℂ) * w).re = s * w.re := by simp
        rw [hre] at h1
        have hsw : ‖(s : ℂ) * w‖ ≤ ‖w‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
          exact mul_le_of_le_one_left (norm_nonneg _) hs.2.le
        calc ‖cexp (s * w) - expPartialSum m (s * w)‖ * ‖w‖
            ≤ ‖(s : ℂ) * w‖ ^ (m + 1) * max 1 (Real.exp (s * w.re)) * ‖w‖ := by gcongr
          _ ≤ ‖w‖ ^ (m + 1) * max 1 (Real.exp w.re) * ‖w‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hsw _)
                (hM w s hs) (by positivity) (by positivity)) (norm_nonneg _)
          _ = _ := by ring)
    simpa [expPartialSum_zero_arg] using this

/-! ### Gaussian moments -/

/-- **`∫₀^∞ τᵖ e^{cτ} e^{−κyτ²} dτ ≤ C/(√y)^{p+1}`** for `y ≥ 1`. -/
theorem gaussMoment_le (p : ℕ) {c : ℝ} (hc : 0 ≤ c) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 1 ≤ y →
      ∫ τ in Ioi (0 : ℝ), τ ^ p * Real.exp (c * τ) * Real.exp (-(κ * y * τ ^ 2)) ≤
        C / Real.sqrt y ^ (p + 1) := by
  refine ⟨∫ u in Ioi (0 : ℝ), u ^ p * Real.exp (c * u) * Real.exp (-(κ * u ^ 2)),
    setIntegral_nonneg measurableSet_Ioi fun u hu => by
      have : (0 : ℝ) < u := hu
      positivity, fun y hy => ?_⟩
  have hy0 : 0 < y := by linarith
  have hr : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
  have hr1 : 1 ≤ Real.sqrt y := Real.one_le_sqrt.mpr hy
  have hrr : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy0.le
  set g : ℝ → ℝ := fun u => u ^ p * Real.exp (c / Real.sqrt y * u) * Real.exp (-(κ * u ^ 2))
    with hg
  have hsub := integral_comp_mul_left_Ioi g 0 hr
  rw [mul_zero] at hsub
  have hcongr : ∫ τ in Ioi (0 : ℝ), τ ^ p * Real.exp (c * τ) * Real.exp (-(κ * y * τ ^ 2)) =
      (Real.sqrt y ^ p)⁻¹ * ∫ τ in Ioi (0 : ℝ), g (Real.sqrt y * τ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    simp only [hg]
    have e1 : c / Real.sqrt y * (Real.sqrt y * τ) = c * τ := by field_simp
    have e2 : κ * (Real.sqrt y * τ) ^ 2 = κ * y * τ ^ 2 := by rw [mul_pow, sq (Real.sqrt y), hrr]; ring
    rw [e1, e2, mul_pow]
    field_simp
  rw [hcongr, hsub, smul_eq_mul, pow_succ, div_eq_mul_inv, mul_inv, ← mul_assoc, mul_comm _ ((Real.sqrt y ^ p)⁻¹ * (Real.sqrt y)⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine setIntegral_mono_on (integrableOn_pow_mul_exp_mul_gauss p _ hκ)
    (integrableOn_pow_mul_exp_mul_gauss p c hκ) measurableSet_Ioi fun u hu => ?_
  have hu0 : (0 : ℝ) < u := hu
  simp only [hg]
  gcongr
  exact div_le_self hc hr1

/-! ### A lower bound for `τ²/2 + h(±τ)` -/

theorem paris_lower {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {τ : ℝ} (hτ : 0 ≤ τ) :
    (τ ≤ 1 → τ ^ 2 / 4 ≤ τ ^ 2 / 2 + parisH (ε * τ)) ∧
      (1 ≤ τ → τ / 5 ≤ τ ^ 2 / 2 + parisH (ε * τ)) := by
  rcases hε with rfl | rfl
  · rw [one_mul]
    have := parisH_nonneg hτ
    exact ⟨fun _ => by nlinarith [sq_nonneg τ], fun h1 => by nlinarith⟩
  · have hq : τ ^ 2 / 2 + parisH (-1 * τ) = Real.exp (-τ) - 1 + τ := by
      unfold parisH; ring_nf
    rw [hq]
    constructor
    · intro h1
      have hb := Real.exp_bound (x := -τ) (by rw [abs_neg, abs_of_nonneg hτ]; exact h1)
        (n := 3) (by norm_num)
      rw [abs_neg, abs_of_nonneg hτ] at hb
      have hsum : ∑ m ∈ range 3, (-τ) ^ m / (m ! : ℝ) = 1 - τ + τ ^ 2 / 2 := by
        simp [sum_range_succ, Nat.factorial]; ring
      rw [hsum] at hb
      have hb' := (abs_le.mp hb).1
      have h3 : τ ^ 3 ≤ τ ^ 2 := by nlinarith [sq_nonneg τ]
      norm_num [Nat.factorial] at hb'
      nlinarith
    · intro h1
      have hpos := Real.exp_pos (-τ)
      rcases le_or_gt 2 τ with h2 | h2
      · nlinarith
      · have h3 : 2 - τ ≤ Real.exp (1 - τ) := by linarith [Real.add_one_le_exp (1 - τ)]
        have h4 : Real.exp (1 - τ) = Real.exp 1 * Real.exp (-τ) := by
          rw [← Real.exp_add]; ring_nf
        have h5 := Real.exp_one_lt_three
        have h6 : 2 - τ ≤ 3 * Real.exp (-τ) := by rw [h4] at h3; nlinarith
        nlinarith

/-! ### The integrand and its expansion -/

/-- `∫₀^∞ e^{−bτ − zτ²/2} e^{−z h(ετ)} dτ`. -/
noncomputable def parisJ (ε : ℝ) (b z : ℂ) : ℂ :=
  ∫ τ in Ioi (0 : ℝ), parisKernel b z τ * cexp (-(z * ((parisH (ε * τ) : ℝ) : ℂ)))

/-- The expansion of the integrand: `∑_{j≤m} (−z)ʲ ∑_{ℓ≤m} [t^{ℓ+2j}](hʲ/j!) (ετ)^{ℓ+2j}` times the
kernel. -/
noncomputable def parisTrunc (m : ℕ) (ε : ℝ) (b z : ℂ) (τ : ℝ) : ℂ :=
  ∑ j ∈ range (m + 1), ∑ ℓ ∈ range (m + 1),
    ((-z) ^ j * ((hPowCoeff j (ℓ + 2 * j) : ℂ) / (j ! : ℂ)) * (ε : ℂ) ^ (ℓ + 2 * j)) *
      ((τ : ℂ) ^ (ℓ + 2 * j) * parisKernel b z τ)

/-- The expansion of `parisJ`. -/
noncomputable def parisSum (m : ℕ) (ε : ℝ) (b z : ℂ) : ℂ :=
  ∑ j ∈ range (m + 1), ∑ ℓ ∈ range (m + 1),
    ((-z) ^ j * ((hPowCoeff j (ℓ + 2 * j) : ℂ) / (j ! : ℂ)) * (ε : ℂ) ^ (ℓ + 2 * j)) *
      parisMoment (ℓ + 2 * j) b z

/-- The majorant of the integrand minus its expansion (`x = ℜz`, `A = |z|`). -/
noncomputable def parisMaj (m : ℕ) (x A : ℝ) (τ : ℝ) : ℝ :=
  A ^ (m + 1) * Real.exp (m + 1) *
      (τ ^ (3 * m + 3) * Real.exp ((m + 1) * τ) * Real.exp (-(1 / 4 * x * τ ^ 2)) +
        Real.exp (-(x / 10)) * (τ ^ (3 * m + 3) * Real.exp (-τ))) +
    ∑ j ∈ range (m + 1), A ^ j * Real.exp j *
      (τ ^ (2 * j + m + 1) * Real.exp (j * τ) * Real.exp (-(1 / 2 * x * τ ^ 2)))

/-- The inner sums are Taylor polynomials: the coefficients below `t^{2j}` vanish. -/
theorem sum_hPowCoeff_shift (j m : ℕ) (t : ℝ) :
    ∑ ℓ ∈ range (m + 1), (hPowCoeff j (ℓ + 2 * j) : ℝ) * t ^ (ℓ + 2 * j) =
      ∑ k ∈ range (2 * j + (m + 1)), (hPowCoeff j k : ℝ) * t ^ k := by
  have h0 : ∑ k ∈ range (2 * j), (hPowCoeff j k : ℝ) * t ^ k = 0 :=
    sum_eq_zero fun k hk => by
      rw [hPowCoeff_eq_zero (by have := mem_range.mp hk; omega)]; simp
  rw [sum_range_add (fun k => (hPowCoeff j k : ℝ) * t ^ k) (2 * j) (m + 1), h0, zero_add]
  exact sum_congr rfl fun ℓ _ => by rw [add_comm]

theorem abs_parisH_le (t : ℝ) : |parisH t| ≤ |t| ^ 3 * Real.exp (1 + |t|) := by
  have h := parisH_pow_sub_le 1 3 t
  have h0 : ∑ k ∈ range 3, (hPowCoeff 1 k : ℝ) * t ^ k = 0 :=
    sum_eq_zero fun k hk => by
      rw [hPowCoeff_eq_zero (by have := mem_range.mp hk; omega)]; simp
  rw [h0, sub_zero, pow_one] at h
  simpa using h

/-- **The pointwise bound.** -/
theorem paris_pointwise (m : ℕ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {b z : ℂ} (hb : 0 ≤ b.re)
    (hx : 10 * ((m : ℝ) + 2) ≤ z.re) {τ : ℝ} (hτ : 0 < τ) :
    ‖parisKernel b z τ * cexp (-(z * ((parisH (ε * τ) : ℝ) : ℂ))) - parisTrunc m ε b z τ‖ ≤
      parisMaj m z.re ‖z‖ τ := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hx0 : 0 < z.re := by nlinarith
  set t := ε * τ with ht
  have habs : |t| = τ := by
    rcases hε with rfl | rfl <;> simp [ht, abs_of_pos hτ]
  set H := parisH t with hH
  set K := parisKernel b z τ with hK
  set w : ℂ := -(z * (H : ℂ)) with hw
  have hwre : w.re = -(z.re * H) := by simp [hw]
  have hwn : ‖w‖ = ‖z‖ * |H| := by rw [hw, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hH3 : |H| ≤ τ ^ 3 * Real.exp (1 + τ) := by have := abs_parisH_le t; rwa [habs] at this
  have hKn : ‖K‖ ≤ Real.exp (-(1 / 2 * z.re * τ ^ 2)) := by
    rw [hK, norm_parisKernel]
    have h1 : Real.exp (-(b.re * τ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc Real.exp (-(b.re * τ)) * Real.exp (-(z.re / 2 * τ ^ 2))
        ≤ 1 * Real.exp (-(z.re / 2 * τ ^ 2)) := by gcongr
      _ = _ := by rw [one_mul]; congr 1; ring
  -- the expansion in terms of `t`
  have htr : parisTrunc m ε b z τ = K * ∑ j ∈ range (m + 1), (-z) ^ j / (j ! : ℂ) *
      ((∑ k ∈ range (2 * j + (m + 1)), (hPowCoeff j k : ℝ) * t ^ k : ℝ) : ℂ) := by
    rw [parisTrunc, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_hPowCoeff_shift, Complex.ofReal_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun ℓ _ => ?_
    rw [ht]
    push_cast
    rw [mul_pow]
    ring
  have hsplit : K * cexp w - parisTrunc m ε b z τ = K * (cexp w - expPartialSum m w) +
      K * ∑ j ∈ range (m + 1), (-z) ^ j / (j ! : ℂ) *
        ((H ^ j - ∑ k ∈ range (2 * j + (m + 1)), (hPowCoeff j k : ℝ) * t ^ k : ℝ) : ℂ) := by
    rw [htr, expPartialSum, ← mul_add, ← mul_sub]
    congr 1
    have e : ∑ k ∈ range (m + 1), w ^ k / (k ! : ℂ) =
        ∑ j ∈ range (m + 1), (-z) ^ j / (j ! : ℂ) * ((H ^ j : ℝ) : ℂ) :=
      sum_congr rfl fun j _ => by
        rw [hw]; push_cast; rw [neg_mul_eq_neg_mul, mul_pow]; ring
    rw [e]
    simp only [Complex.ofReal_sub, mul_sub, sum_sub_distrib]
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  unfold parisMaj
  refine add_le_add ?_ ?_
  · -- the Taylor remainder of the exponential
    rw [norm_mul]
    have hE := norm_cexp_sub_expPartialSum_le m w
    rw [hwre, hwn] at hE
    -- `|K| max(1, e^{−xH}) ≤ e^{−xℓ}` when `ℓ ≤ τ²/2` and `ℓ ≤ τ²/2 + H`
    have hBr : ∀ ℓ : ℝ, ℓ ≤ τ ^ 2 / 2 → ℓ ≤ τ ^ 2 / 2 + H →
        Real.exp (-(1 / 2 * z.re * τ ^ 2)) * max 1 (Real.exp (-(z.re * H))) ≤
          Real.exp (-(z.re * ℓ)) := by
      intro ℓ h1 h2
      rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_one, ← Real.exp_add]
      exact max_le (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_le_exp.mpr (by nlinarith))
    obtain ⟨hL1, hL2⟩ := paris_lower hε hτ.le
    have hbr : Real.exp ((m + 1) * τ) * (Real.exp (-(1 / 2 * z.re * τ ^ 2)) *
        max 1 (Real.exp (-(z.re * H)))) ≤
        Real.exp ((m + 1) * τ) * Real.exp (-(1 / 4 * z.re * τ ^ 2)) +
          Real.exp (-(z.re / 10)) * Real.exp (-τ) := by
      rcases le_or_gt τ 1 with h1 | h1
      · have := hBr (τ ^ 2 / 4) (by nlinarith [sq_nonneg τ]) (hL1 h1)
        have e : -(z.re * (τ ^ 2 / 4)) = -(1 / 4 * z.re * τ ^ 2) := by ring
        rw [e] at this
        have hpos : 0 ≤ Real.exp (-(z.re / 10)) * Real.exp (-τ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left this (Real.exp_pos ((m + 1) * τ)).le]
      · have := hBr (τ / 5) (by nlinarith) (hL2 h1.le)
        have h2 : Real.exp ((m + 1) * τ) * Real.exp (-(z.re * (τ / 5))) ≤
            Real.exp (-(z.re / 10)) * Real.exp (-τ) := by
          rw [← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          nlinarith [mul_nonneg (sub_nonneg.mpr hx) hτ.le, mul_nonneg hx0.le (sub_nonneg.mpr h1.le)]
        have hpos : 0 ≤ Real.exp ((m + 1) * τ) * Real.exp (-(1 / 4 * z.re * τ ^ 2)) := by
          positivity
        nlinarith [mul_le_mul_of_nonneg_left this (Real.exp_pos ((m + 1) * τ)).le]
    have hwp : (‖z‖ * |H|) ^ (m + 1) ≤
        ‖z‖ ^ (m + 1) * Real.exp (m + 1) * (τ ^ (3 * m + 3) * Real.exp ((m + 1) * τ)) := by
      have h1 : (‖z‖ * |H|) ^ (m + 1) ≤ (‖z‖ * (τ ^ 3 * Real.exp (1 + τ))) ^ (m + 1) :=
        pow_le_pow_left₀ (by positivity) (by gcongr) _
      refine h1.trans (le_of_eq ?_)
      rw [mul_pow, mul_pow, ← pow_mul, ← Real.exp_natCast_mul]
      have e1 : Real.exp (((m + 1 : ℕ) : ℝ) * (1 + τ)) =
          Real.exp (m + 1) * Real.exp ((m + 1) * τ) := by
        rw [← Real.exp_add]; push_cast; ring_nf
      rw [e1, show 3 * (m + 1) = 3 * m + 3 by ring]
      ring
    calc ‖K‖ * ‖cexp w - expPartialSum m w‖
        ≤ Real.exp (-(1 / 2 * z.re * τ ^ 2)) *
          ((‖z‖ * |H|) ^ (m + 1) * max 1 (Real.exp (-(z.re * H)))) :=
          mul_le_mul hKn hE (norm_nonneg _) (Real.exp_pos _).le
      _ = (‖z‖ * |H|) ^ (m + 1) * (Real.exp (-(1 / 2 * z.re * τ ^ 2)) *
          max 1 (Real.exp (-(z.re * H)))) := by ring
      _ ≤ ‖z‖ ^ (m + 1) * Real.exp (m + 1) * (τ ^ (3 * m + 3) * Real.exp ((m + 1) * τ)) *
          (Real.exp (-(1 / 2 * z.re * τ ^ 2)) * max 1 (Real.exp (-(z.re * H)))) :=
          mul_le_mul_of_nonneg_right hwp (by positivity)
      _ = ‖z‖ ^ (m + 1) * Real.exp (m + 1) * (τ ^ (3 * m + 3) *
          (Real.exp ((m + 1) * τ) * (Real.exp (-(1 / 2 * z.re * τ ^ 2)) *
            max 1 (Real.exp (-(z.re * H)))))) := by ring
      _ ≤ ‖z‖ ^ (m + 1) * Real.exp (m + 1) * (τ ^ (3 * m + 3) *
          (Real.exp ((m + 1) * τ) * Real.exp (-(1 / 4 * z.re * τ ^ 2)) +
            Real.exp (-(z.re / 10)) * Real.exp (-τ))) := by gcongr
      _ = _ := by ring
  · -- the Taylor remainders of `h(t)ʲ`
    rw [norm_mul]
    have hsum : ‖∑ j ∈ range (m + 1), (-z) ^ j / (j ! : ℂ) *
        ((H ^ j - ∑ k ∈ range (2 * j + (m + 1)), (hPowCoeff j k : ℝ) * t ^ k : ℝ) : ℂ)‖ ≤
        ∑ j ∈ range (m + 1), ‖z‖ ^ j * Real.exp j * (τ ^ (2 * j + m + 1) * Real.exp (j * τ)) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      rw [norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast]
      have h1 := parisH_pow_sub_le j (2 * j + (m + 1)) t
      rw [habs] at h1
      have h2 : ‖z‖ ^ j / (j ! : ℝ) ≤ ‖z‖ ^ j :=
        div_le_self (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero j))
      have e1 : Real.exp ((j : ℝ) * (1 + τ)) = Real.exp j * Real.exp (j * τ) := by
        rw [← Real.exp_add]; ring_nf
      calc ‖z‖ ^ j / (j ! : ℝ) * |H ^ j - ∑ k ∈ range (2 * j + (m + 1)), (hPowCoeff j k : ℝ) * t ^ k|
          ≤ ‖z‖ ^ j * (τ ^ (2 * j + (m + 1)) * Real.exp ((j : ℝ) * (1 + τ))) :=
            mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
        _ = _ := by rw [e1, ← add_assoc]; ring
    calc ‖K‖ * ‖∑ j ∈ range (m + 1), (-z) ^ j / (j ! : ℂ) *
          ((H ^ j - ∑ k ∈ range (2 * j + (m + 1)), (hPowCoeff j k : ℝ) * t ^ k : ℝ) : ℂ)‖
        ≤ Real.exp (-(1 / 2 * z.re * τ ^ 2)) *
          ∑ j ∈ range (m + 1), ‖z‖ ^ j * Real.exp j * (τ ^ (2 * j + m + 1) * Real.exp (j * τ)) :=
          mul_le_mul hKn hsum (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by
          rw [mul_sum]
          exact sum_congr rfl fun j _ => by ring

/-! ### Integrating the bound -/

theorem integrableOn_pow_mul_exp_neg (p : ℕ) :
    IntegrableOn (fun τ : ℝ => τ ^ p * Real.exp (-τ)) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (p : ℝ) + 1) (by positivity)
  refine h.congr_fun (fun τ hτ => ?_) measurableSet_Ioi
  have hτ0 : (0 : ℝ) < τ := hτ
  simp only [add_sub_cancel_right, Real.rpow_natCast]
  ring

theorem integrableOn_parisMaj (m : ℕ) {x : ℝ} (hx : 0 < x) (A : ℝ) :
    IntegrableOn (parisMaj m x A) (Ioi 0) := by
  unfold parisMaj
  refine Integrable.add (Integrable.const_mul (Integrable.add ?_ ?_) _)
    (integrable_finsetSum _ fun j _ => Integrable.const_mul ?_ _)
  · exact integrableOn_pow_mul_exp_mul_gauss _ _ (by positivity)
  · exact (integrableOn_pow_mul_exp_neg _).const_mul _
  · exact integrableOn_pow_mul_exp_mul_gauss _ _ (by positivity)

theorem continuous_parisH : Continuous parisH := by unfold parisH; fun_prop

/-- `Aʲ/(√x)^{2j+n} ≤ (√δ)^{−(2j+n)}/(√A)ⁿ` when `x ≥ δA`. -/
theorem pow_div_sqrt_pow_le {δ A x : ℝ} (hδ : 0 < δ) (hA : 0 < A) (hx : δ * A ≤ x) (j n : ℕ) :
    A ^ j / Real.sqrt x ^ (2 * j + n) ≤ (Real.sqrt δ)⁻¹ ^ (2 * j + n) / Real.sqrt A ^ n := by
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hle : Real.sqrt δ * Real.sqrt A ≤ Real.sqrt x := by
    rw [← Real.sqrt_mul hδ.le]; exact Real.sqrt_le_sqrt hx
  have hAj : A ^ j = Real.sqrt A ^ (2 * j) := by
    rw [pow_mul, Real.sq_sqrt hA.le]
  have hpow : (Real.sqrt δ * Real.sqrt A) ^ (2 * j + n) ≤ Real.sqrt x ^ (2 * j + n) :=
    pow_le_pow_left₀ (by positivity) hle _
  rw [div_le_div_iff₀ (by have := lt_of_lt_of_le (by positivity) hpow; exact this) (by positivity)]
  calc A ^ j * Real.sqrt A ^ n
      = (Real.sqrt δ)⁻¹ ^ (2 * j + n) * (Real.sqrt δ * Real.sqrt A) ^ (2 * j + n) := by
        rw [hAj, mul_pow, pow_add (Real.sqrt A), ← mul_assoc, ← mul_pow,
          inv_mul_cancel₀ hsδ.ne', one_pow, one_mul]
    _ ≤ _ := by gcongr

/-- **The expansion of `parisJ`**, uniformly in `b` with `ℜb ≥ 0`: for `ℜz ≥ δ|z|`,
`|J − ∑| ≤ C |z|^{−(m+2)/2}`. -/
theorem parisJ_sub_parisSum_le {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∃ C X : ℝ, 0 ≤ C ∧ 1 ≤ X ∧ ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∀ b z : ℂ, 0 ≤ b.re → X ≤ ‖z‖ →
      δ * ‖z‖ ≤ z.re →
      IntegrableOn (fun τ : ℝ => parisKernel b z τ * cexp (-(z * ((parisH (ε * τ) : ℝ) : ℂ))))
          (Ioi 0) ∧
        ‖parisJ ε b z - parisSum m ε b z‖ ≤ C / Real.sqrt ‖z‖ ^ (m + 2) := by
  obtain ⟨C1, hC10, hC1⟩ := gaussMoment_le (3 * m + 3) (c := (m : ℝ) + 1) (by positivity)
    (κ := 1 / 4) (by norm_num)
  choose C2 hC20 hC2 using fun j : ℕ => gaussMoment_le (2 * j + m + 1) (c := (j : ℝ))
    (by positivity) (κ := 1 / 2) (by norm_num)
  set G : ℝ := ∫ τ in Ioi (0 : ℝ), τ ^ (3 * m + 3) * Real.exp (-τ) with hG
  have hG0 : 0 ≤ G := setIntegral_nonneg measurableSet_Ioi fun τ hτ => by
    have : (0 : ℝ) < τ := hτ
    positivity
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  set N := 2 * m + 3 with hN
  refine ⟨Real.exp (m + 1) * (C1 * (Real.sqrt δ)⁻¹ ^ (2 * (m + 1) + (m + 2)) +
      G * ((N ! : ℝ) / (δ / 10) ^ N)) +
      ∑ j ∈ range (m + 1), Real.exp j * (C2 j * (Real.sqrt δ)⁻¹ ^ (2 * j + (m + 2))),
    max 1 (10 * ((m : ℝ) + 2) / δ),
    add_nonneg (mul_nonneg (Real.exp_pos _).le (add_nonneg (mul_nonneg hC10 (by positivity))
      (mul_nonneg hG0 (by positivity))))
      (sum_nonneg fun j _ => mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (hC20 j) (by positivity))), le_max_left _ _,
    fun ε hε b z hb hX hsec => ?_⟩
  have hA1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hX
  have hA0 : 0 < ‖z‖ := by linarith
  have hx10 : 10 * ((m : ℝ) + 2) ≤ z.re := by
    have h1 : 10 * ((m : ℝ) + 2) / δ ≤ ‖z‖ := (le_max_right _ _).trans hX
    rw [div_le_iff₀ hδ] at h1
    linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hx1 : 1 ≤ z.re := by nlinarith
  have hx0 : 0 < z.re := by linarith
  set r := Real.sqrt ‖z‖ with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hA0
  have hr1 : 1 ≤ r := Real.one_le_sqrt.mpr hA1
  have hKc := continuous_parisKernel b z
  have hHc := continuous_parisH
  have hMajInt := integrableOn_parisMaj m hx0 ‖z‖
  -- the difference `D` is integrable and bounded by the majorant
  set D : ℝ → ℂ := fun τ => parisKernel b z τ * cexp (-(z * ((parisH (ε * τ) : ℝ) : ℂ))) -
    parisTrunc m ε b z τ with hD
  have hDc : Continuous D := by
    rw [hD]; unfold parisTrunc; fun_prop
  have hDb : ∀ᵐ τ ∂(volume.restrict (Ioi (0 : ℝ))), ‖D τ‖ ≤ parisMaj m z.re ‖z‖ τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    exact paris_pointwise m hε hb hx10 hτ
  have hDint : IntegrableOn D (Ioi 0) := Integrable.mono' hMajInt hDc.aestronglyMeasurable hDb
  have hTint : IntegrableOn (parisTrunc m ε b z) (Ioi 0) := by
    unfold parisTrunc
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun ℓ _ =>
      (integrableOn_pow_mul_parisKernel _ b hx0).const_mul _
  have hTval : ∫ τ in Ioi (0 : ℝ), parisTrunc m ε b z τ = parisSum m ε b z := by
    unfold parisTrunc parisSum
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun ℓ _ =>
      (integrableOn_pow_mul_parisKernel _ b hx0).const_mul _]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun ℓ _ => (integrableOn_pow_mul_parisKernel _ b hx0).const_mul _]
    refine sum_congr rfl fun ℓ _ => ?_
    rw [integral_const_mul, parisMoment]
  have hIint : IntegrableOn
      (fun τ : ℝ => parisKernel b z τ * cexp (-(z * ((parisH (ε * τ) : ℝ) : ℂ)))) (Ioi 0) := by
    have := hDint.add hTint
    refine this.congr_fun (fun τ _ => ?_) measurableSet_Ioi
    simp only [hD, Pi.add_apply]; ring
  refine ⟨hIint, ?_⟩
  have hdiff : parisJ ε b z - parisSum m ε b z = ∫ τ in Ioi (0 : ℝ), D τ := by
    rw [parisJ, ← hTval, ← integral_sub hIint hTint]
  rw [hdiff]
  refine (norm_integral_le_of_norm_le hMajInt hDb).trans ?_
  -- the integral of the majorant
  have hf1 := integrableOn_pow_mul_exp_mul_gauss (3 * m + 3) ((m : ℝ) + 1)
    (κ := 1 / 4 * z.re) (by positivity)
  have hf3 := (integrableOn_pow_mul_exp_neg (3 * m + 3)).const_mul (Real.exp (-(z.re / 10)))
  have hf2 : ∀ j : ℕ, IntegrableOn (fun τ : ℝ => τ ^ (2 * j + m + 1) * Real.exp (j * τ) *
      Real.exp (-(1 / 2 * z.re * τ ^ 2))) (Ioi 0) := fun j =>
    integrableOn_pow_mul_exp_mul_gauss _ _ (by positivity)
  have hval : ∫ τ in Ioi (0 : ℝ), parisMaj m z.re ‖z‖ τ =
      ‖z‖ ^ (m + 1) * Real.exp (m + 1) *
        ((∫ τ in Ioi (0 : ℝ), τ ^ (3 * m + 3) * Real.exp ((m + 1) * τ) *
            Real.exp (-(1 / 4 * z.re * τ ^ 2))) + Real.exp (-(z.re / 10)) * G) +
      ∑ j ∈ range (m + 1), ‖z‖ ^ j * Real.exp j *
        ∫ τ in Ioi (0 : ℝ), τ ^ (2 * j + m + 1) * Real.exp (j * τ) *
          Real.exp (-(1 / 2 * z.re * τ ^ 2)) := by
    have hI13 : IntegrableOn (fun τ : ℝ => τ ^ (3 * m + 3) * Real.exp ((m + 1) * τ) *
        Real.exp (-(1 / 4 * z.re * τ ^ 2)) +
        Real.exp (-(z.re / 10)) * (τ ^ (3 * m + 3) * Real.exp (-τ))) (Ioi 0) := hf1.add hf3
    have hI1 : IntegrableOn (fun τ : ℝ => ‖z‖ ^ (m + 1) * Real.exp (m + 1) *
        (τ ^ (3 * m + 3) * Real.exp ((m + 1) * τ) * Real.exp (-(1 / 4 * z.re * τ ^ 2)) +
        Real.exp (-(z.re / 10)) * (τ ^ (3 * m + 3) * Real.exp (-τ)))) (Ioi 0) :=
      hI13.const_mul _
    have hI2 : IntegrableOn (fun τ : ℝ => ∑ j ∈ range (m + 1), ‖z‖ ^ j * Real.exp j *
        (τ ^ (2 * j + m + 1) * Real.exp (j * τ) * Real.exp (-(1 / 2 * z.re * τ ^ 2)))) (Ioi 0) :=
      integrable_finsetSum _ fun j _ => (hf2 j).const_mul _
    unfold parisMaj
    rw [integral_add hI1 hI2, integral_const_mul, integral_add hf1 hf3, integral_const_mul,
      integral_finsetSum _ fun j _ => (hf2 j).const_mul _]
    congr 1
    exact sum_congr rfl fun j _ => integral_const_mul _ _
  rw [hval]
  -- the three kinds of terms
  have hT1 : ‖z‖ ^ (m + 1) * (∫ τ in Ioi (0 : ℝ), τ ^ (3 * m + 3) * Real.exp ((m + 1) * τ) *
      Real.exp (-(1 / 4 * z.re * τ ^ 2))) ≤
      C1 * (Real.sqrt δ)⁻¹ ^ (2 * (m + 1) + (m + 2)) / r ^ (m + 2) := by
    have h1 := hC1 z.re hx1
    have h2 := pow_div_sqrt_pow_le hδ hA0 hsec (m + 1) (m + 2)
    have e : 3 * m + 3 + 1 = 2 * (m + 1) + (m + 2) := by ring
    rw [e] at h1
    calc ‖z‖ ^ (m + 1) * _ ≤ ‖z‖ ^ (m + 1) * (C1 / Real.sqrt z.re ^ (2 * (m + 1) + (m + 2))) := by
          gcongr
      _ = C1 * (‖z‖ ^ (m + 1) / Real.sqrt z.re ^ (2 * (m + 1) + (m + 2))) := by ring
      _ ≤ C1 * ((Real.sqrt δ)⁻¹ ^ (2 * (m + 1) + (m + 2)) / r ^ (m + 2)) := by gcongr
      _ = _ := by ring
  have hT2 : ∀ j : ℕ, ‖z‖ ^ j * (∫ τ in Ioi (0 : ℝ), τ ^ (2 * j + m + 1) * Real.exp (j * τ) *
      Real.exp (-(1 / 2 * z.re * τ ^ 2))) ≤
      C2 j * (Real.sqrt δ)⁻¹ ^ (2 * j + (m + 2)) / r ^ (m + 2) := by
    intro j
    have h1 := hC2 j z.re hx1
    have h2 := pow_div_sqrt_pow_le hδ hA0 hsec j (m + 2)
    have e : 2 * j + m + 1 + 1 = 2 * j + (m + 2) := by ring
    rw [e] at h1
    calc ‖z‖ ^ j * _ ≤ ‖z‖ ^ j * (C2 j / Real.sqrt z.re ^ (2 * j + (m + 2))) := by gcongr
      _ = C2 j * (‖z‖ ^ j / Real.sqrt z.re ^ (2 * j + (m + 2))) := by ring
      _ ≤ C2 j * ((Real.sqrt δ)⁻¹ ^ (2 * j + (m + 2)) / r ^ (m + 2)) := by
          gcongr; exact hC20 j
      _ = _ := by ring
  have hT3 : ‖z‖ ^ (m + 1) * Real.exp (-(z.re / 10)) ≤
      (N ! : ℝ) / (δ / 10) ^ N / r ^ (m + 2) := by
    set y := δ / 10 * ‖z‖ with hy
    have hy0 : 0 < y := by positivity
    have h1 : Real.exp (-(z.re / 10)) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by rw [hy]; linarith)
    have h2 : Real.exp (-y) ≤ (N ! : ℝ) / y ^ N := by
      have := Real.pow_div_factorial_le_exp y hy0.le N
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    have h3 : r ^ (m + 2) ≤ ‖z‖ ^ (m + 2) := by
      refine pow_le_pow_left₀ hr0.le ?_ _
      rw [hr]; exact Real.sqrt_le_self_iff.mpr (Or.inr hA1)
    have e : ‖z‖ ^ (m + 1) * ((N ! : ℝ) / y ^ N) = (N ! : ℝ) / (δ / 10) ^ N / ‖z‖ ^ (m + 2) := by
      rw [hy, mul_pow, hN, show 2 * m + 3 = (m + 1) + (m + 2) by ring]
      field_simp
      ring
    calc ‖z‖ ^ (m + 1) * Real.exp (-(z.re / 10)) ≤ ‖z‖ ^ (m + 1) * ((N ! : ℝ) / y ^ N) := by
          gcongr; exact h1.trans h2
      _ = (N ! : ℝ) / (δ / 10) ^ N / ‖z‖ ^ (m + 2) := e
      _ ≤ _ := by gcongr
  have hE0 : 0 ≤ Real.exp ((m : ℝ) + 1) := (Real.exp_pos _).le
  have hsum : ∑ j ∈ range (m + 1), ‖z‖ ^ j * Real.exp j *
      (∫ τ in Ioi (0 : ℝ), τ ^ (2 * j + m + 1) * Real.exp (j * τ) *
        Real.exp (-(1 / 2 * z.re * τ ^ 2))) ≤
      (∑ j ∈ range (m + 1), Real.exp j * (C2 j * (Real.sqrt δ)⁻¹ ^ (2 * j + (m + 2)))) /
        r ^ (m + 2) := by
    rw [sum_div]
    refine sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (hT2 j) (Real.exp_pos (j : ℝ)).le
    calc ‖z‖ ^ j * Real.exp j * _ = Real.exp j * (‖z‖ ^ j * ∫ τ in Ioi (0 : ℝ),
          τ ^ (2 * j + m + 1) * Real.exp (j * τ) * Real.exp (-(1 / 2 * z.re * τ ^ 2))) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have hmain : ‖z‖ ^ (m + 1) * Real.exp (m + 1) *
      ((∫ τ in Ioi (0 : ℝ), τ ^ (3 * m + 3) * Real.exp ((m + 1) * τ) *
          Real.exp (-(1 / 4 * z.re * τ ^ 2))) + Real.exp (-(z.re / 10)) * G) ≤
      Real.exp (m + 1) * (C1 * (Real.sqrt δ)⁻¹ ^ (2 * (m + 1) + (m + 2)) +
        G * ((N ! : ℝ) / (δ / 10) ^ N)) / r ^ (m + 2) := by
    have h3 := mul_le_mul_of_nonneg_left hT3 hG0
    have e : ∀ I : ℝ, ‖z‖ ^ (m + 1) * Real.exp (m + 1) * (I + Real.exp (-(z.re / 10)) * G) =
        Real.exp (m + 1) * (‖z‖ ^ (m + 1) * I + G * (‖z‖ ^ (m + 1) * Real.exp (-(z.re / 10)))) :=
      fun I => by ring
    rw [e, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hE0
    rw [add_div]
    refine add_le_add hT1 ?_
    calc G * (‖z‖ ^ (m + 1) * Real.exp (-(z.re / 10))) ≤ G * ((N ! : ℝ) / (δ / 10) ^ N / r ^ (m + 2)) := h3
      _ = _ := by ring
  rw [add_div]
  exact add_le_add hmain hsum

end Azurite.DLMF
