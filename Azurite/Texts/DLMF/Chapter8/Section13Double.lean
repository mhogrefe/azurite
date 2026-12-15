/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section13K

@[expose] public section

/-!
# DLMF §8.13(iii)(b): the positive `a`-zeros and the double zeros `(a_n^*, x_n^*)`

Fix `n ≥ 1` and `I = (−2n, 1 − 2n)`, where `Γ(a) > 0`. For `x > 0` and `a ∈ I`,

`γ*(a, x) = x^{−a} (1 − e^{Φ(a)})`, `Φ(a) = ln(Γ(a, x)/Γ(a)) = ln(1/Γ(a)) + ln K(a, x) + a ln x`.

**`Φ` is strictly concave on `I`** (`strictConcaveOn_phiD`): with `N = 2n + 1`,
`ln(1/Γ(a)) = ∑_{i<N} ln|a + i| − ln Γ(a + N)`; the last term is concave (Bohr–Mollerup), and
`(∑ ln|a + i| + ln K)'' = −∑ 1/(a + i)² + (ln K)'' ≤ −8 + 7 < 0`: the two nearest poles give
`1/d² + 1/(1 − d)² ≥ 8`, and `(ln K)'' ≤ K''/K ≤ 7` (`kM_two_le`).

So for each `x > 0` there are at most two zeros in `I`, and between two zeros `γ* < 0`.
`x_n^*` is the supremum of the `x > 0` for which `γ*(·, x)` is somewhere `≤ 0` on `I`; a
compactness argument shows it is attained at some `a_n^*` (`exists_doubleZero`).

* **`dlmf_8_13_iii_b`**: for `0 < x < x_n^*` exactly two zeros in `I`; at `x = x_n^*` exactly
  one, `a_n^*`, a double zero (`γ*(·, x_n^*) ≥ 0` on `I`); for `x > x_n^*` none.
-/

open Complex Finset Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### `1/Γ` as a product -/

theorem rG_eq_prod (a : ℝ) : ∀ N : ℕ, rG a = (∏ i ∈ range N, (a + i)) * rG (a + N)
  | 0 => by simp
  | N + 1 => by
    rw [rG_eq_prod a N, rG_eq_mul (a + N), prod_range_succ]
    push_cast
    ring

/-! ### The interval -/

theorem rG_pos_of_mem {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (h1 : -2 * (n : ℝ) < a)
    (h2 : a < 1 - 2 * (n : ℝ)) : 0 < rG a := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hl : -(((2 * j + 1 : ℕ) : ℝ) + 1) < a := by push_cast at h1 ⊢; linarith
  have hr : a < -((2 * j + 1 : ℕ) : ℝ) := by push_cast at h2 ⊢; linarith
  have hs := rG_sign (2 * j + 1) hl hr
  rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, pow_mul] at hs
  norm_num at hs
  exact hs

theorem ne_neg_nat_of_mem_I {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (h1 : -2 * (n : ℝ) < a)
    (h2 : a < 1 - 2 * (n : ℝ)) : ∀ k : ℕ, a ≠ -k := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  exact ne_neg_nat_of_mem (m := 2 * j + 1) (by push_cast at h1 ⊢; linarith)
    (by push_cast at h2 ⊢; linarith)

/-! ### `Φ` and its strict concavity -/

/-- `Φ(a) = ln(1/Γ(a)) + ln K(a, x) + a ln x = ln(Γ(a, x)/Γ(a))`. -/
noncomputable def phiD (x a : ℝ) : ℝ := Real.log (rG a) + Real.log (kM 0 x a) + a * Real.log x

/-- The smooth part `∑_{i<N} ln|a + i| + ln K(a, x) + a ln x`. -/
noncomputable def psiDz (N : ℕ) (x a : ℝ) : ℝ :=
  ∑ i ∈ range N, Real.log (a + i) + Real.log (kM 0 x a) + a * Real.log x

theorem phiD_eq {n : ℕ} (hn : 1 ≤ n) {x a : ℝ} (_hx : 0 < x) (h1 : -2 * (n : ℝ) < a)
    (h2 : a < 1 - 2 * (n : ℝ)) :
    phiD x a = psiDz (2 * n + 1) x a - Real.log (Real.Gamma (a + ((2 * n + 1 : ℕ) : ℝ))) := by
  have hna := ne_neg_nat_of_mem_I hn h1 h2
  have hN : 0 < a + ((2 * n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hprod : ∏ i ∈ range (2 * n + 1), (a + i) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => natCast_ne_of_ne_neg hna i
  have hrg : rG (a + ((2 * n + 1 : ℕ) : ℝ)) ≠ 0 := (rG_pos hN).ne'
  rw [phiD, psiDz, rG_eq_prod a (2 * n + 1), Real.log_mul hprod hrg,
    Real.log_prod fun i _ => natCast_ne_of_ne_neg hna i, rG, Real.log_inv]
  ring

theorem hasDerivAt_psiDz (N : ℕ) {x a : ℝ} (hx : 0 < x) (ha : ∀ i ∈ range N, a + i ≠ 0) :
    HasDerivAt (psiDz N x)
      (∑ i ∈ range N, (a + i)⁻¹ + kM 1 x a / kM 0 x a + Real.log x) a := by
  have h1 : HasDerivAt (fun b => ∑ i ∈ range N, Real.log (b + i)) (∑ i ∈ range N, (a + i)⁻¹) a :=
    HasDerivAt.fun_sum fun i hi => by
      have := ((hasDerivAt_id' a).add_const (i : ℝ)).log (ha i hi)
      rwa [one_div] at this
  have h2 := (hasDerivAt_kM 0 hx a).log (kM_pos 0 hx a).ne'
  have h3 := (hasDerivAt_id a).mul_const (Real.log x)
  have := (h1.add h2).add h3
  simp only [id, one_mul] at this
  exact this

theorem hasDerivAt_psiDz' (N : ℕ) {x a : ℝ} (hx : 0 < x) (ha : ∀ i ∈ range N, a + i ≠ 0) :
    HasDerivAt (fun b : ℝ => ∑ i ∈ range N, (b + i)⁻¹ + kM 1 x b / kM 0 x b + Real.log x)
      (∑ i ∈ range N, -((a + i) ^ 2)⁻¹ +
        (kM 2 x a * kM 0 x a - kM 1 x a * kM 1 x a) / kM 0 x a ^ 2) a := by
  have h1 : HasDerivAt (fun b : ℝ => ∑ i ∈ range N, (b + i)⁻¹)
      (∑ i ∈ range N, -((a + i) ^ 2)⁻¹) a :=
    HasDerivAt.fun_sum fun i hi => by
      have := ((hasDerivAt_id' a).add_const (i : ℝ)).inv (ha i hi)
      rwa [neg_div, one_div] at this
  have h2 := (hasDerivAt_kM 1 hx a).div (hasDerivAt_kM 0 hx a) (kM_pos 0 hx a).ne'
  have := (h1.add h2).add_const (Real.log x)
  exact this

/-- `1/d² + 1/(1 − d)² ≥ 8` on `(0, 1)`. -/
theorem inv_sq_add_inv_sq_ge {d : ℝ} (h0 : 0 < d) (h1 : d < 1) :
    8 ≤ (d ^ 2)⁻¹ + ((d - 1) ^ 2)⁻¹ := by
  have he : 0 < 1 - d := by linarith
  have hde : d * (1 - d) ≤ 1 / 4 := by nlinarith [sq_nonneg (d - 1 / 2)]
  have hp : 0 < d * (1 - d) := mul_pos h0 he
  have hsq : (d - 1) ^ 2 = (1 - d) ^ 2 := by ring
  rw [hsq]
  have h2 : 2 / (d * (1 - d)) ≤ (d ^ 2)⁻¹ + ((1 - d) ^ 2)⁻¹ := by
    have := sq_nonneg (d⁻¹ - (1 - d)⁻¹)
    rw [div_eq_mul_inv, mul_inv]
    have e1 : (d ^ 2)⁻¹ = d⁻¹ ^ 2 := by rw [inv_pow]
    have e2 : ((1 - d) ^ 2)⁻¹ = (1 - d)⁻¹ ^ 2 := by rw [inv_pow]
    rw [e1, e2]
    nlinarith
  have h3 : 8 ≤ 2 / (d * (1 - d)) := by
    rw [le_div_iff₀ hp]; linarith
  linarith

theorem psiDz_deriv2_neg {n : ℕ} (hn : 1 ≤ n) {x a : ℝ} (hx : 0 < x) (h1 : -2 * (n : ℝ) < a)
    (h2 : a < 1 - 2 * (n : ℝ)) :
    ∑ i ∈ range (2 * n + 1), -((a + i) ^ 2)⁻¹ +
      (kM 2 x a * kM 0 x a - kM 1 x a * kM 1 x a) / kM 0 x a ^ 2 < 0 := by
  have hK0 := kM_pos 0 hx a
  have hK2 := kM_two_le hx (show a ≤ -1 by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  -- the poles at `−2n` and `−2n + 1`
  have hsum : 8 ≤ ∑ i ∈ range (2 * n + 1), ((a + i) ^ 2)⁻¹ := by
    have hsub : ({2 * n - 1, 2 * n} : Finset ℕ) ⊆ range (2 * n + 1) := by
      intro i hi; simp at hi; simp; omega
    have hne : 2 * n - 1 ≠ 2 * n := by omega
    have hle := sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
      (f := fun i : ℕ => ((a + i) ^ 2)⁻¹)
    rw [sum_pair hne] at hle
    have e1 : a + ((2 * n - 1 : ℕ) : ℝ) = (a + 2 * n) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have e2 : a + ((2 * n : ℕ) : ℝ) = a + 2 * n := by push_cast; ring
    rw [e1, e2] at hle
    have := inv_sq_add_inv_sq_ge (d := a + 2 * n) (by linarith) (by linarith)
    linarith
  have hK : (kM 2 x a * kM 0 x a - kM 1 x a * kM 1 x a) / kM 0 x a ^ 2 ≤ 7 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (kM 1 x a)]
  rw [sum_neg_distrib]
  linarith

theorem strictConcaveOn_psiD {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    StrictConcaveOn ℝ (Ioo (-2 * (n : ℝ)) (1 - 2 * (n : ℝ))) (psiDz (2 * n + 1) x) := by
  have hne : ∀ a ∈ Ioo (-2 * (n : ℝ)) (1 - 2 * (n : ℝ)), ∀ i ∈ range (2 * n + 1), a + i ≠ 0 :=
    fun a ha i _ => natCast_ne_of_ne_neg (ne_neg_nat_of_mem_I hn ha.1 ha.2) i
  refine strictConcaveOn_of_deriv2_neg (convex_Ioo _ _)
    (fun a ha => (hasDerivAt_psiDz _ hx (hne a ha)).continuousAt.continuousWithinAt)
    fun a ha => ?_
  rw [interior_Ioo] at ha
  have hev : deriv (psiDz (2 * n + 1) x) =ᶠ[𝓝 a]
      fun b : ℝ => ∑ i ∈ range (2 * n + 1), (b + i)⁻¹ + kM 1 x b / kM 0 x b + Real.log x := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with b hb
    exact (hasDerivAt_psiDz _ hx (hne b hb)).deriv
  rw [Function.iterate_succ_apply, Function.iterate_one, hev.deriv_eq,
    (hasDerivAt_psiDz' _ hx (hne a ha)).deriv]
  exact psiDz_deriv2_neg hn hx ha.1 ha.2

theorem concaveOn_neg_logGamma (N : ℕ) {s : Set ℝ} (hs : Convex ℝ s)
    (hpos : ∀ a ∈ s, 0 < a + N) :
    ConcaveOn ℝ s fun a => -Real.log (Real.Gamma (a + N)) := by
  refine ConvexOn.neg ⟨hs, fun a ha b hb α β hα hβ hαβ => ?_⟩
  have h := Real.convexOn_log_Gamma.2 (x := a + N) (y := b + N) (hpos a ha) (hpos b hb) hα hβ hαβ
  simp only [Function.comp_apply, smul_eq_mul] at h ⊢
  have e : α * (a + N) + β * (b + N) = α * a + β * b + N := by
    linear_combination (N : ℝ) * hαβ
  rw [e] at h
  exact h

/-- **`Φ` is strictly concave on `I`.** -/
theorem strictConcaveOn_phiD {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    StrictConcaveOn ℝ (Ioo (-2 * (n : ℝ)) (1 - 2 * (n : ℝ))) (phiD x) := by
  have h := (strictConcaveOn_psiD hn hx).add_concaveOn
    (concaveOn_neg_logGamma (2 * n + 1) (convex_Ioo _ _) fun a ha => by
      push_cast; linarith [ha.1])
  refine h.congr fun a ha => ?_
  rw [phiD_eq hn hx ha.1 ha.2]
  simp only [Pi.add_apply]
  ring

/-! ### The sign of `γ*` from `Φ` -/

theorem gStar_eq_phiD {n : ℕ} (hn : 1 ≤ n) {x a : ℝ} (hx : 0 < x) (h1 : -2 * (n : ℝ) < a)
    (h2 : a < 1 - 2 * (n : ℝ)) : gStar a x = x ^ (-a) * (1 - Real.exp (phiD x a)) := by
  have hrg := rG_pos_of_mem hn h1 h2
  have hK := kM_pos 0 hx a
  rw [gStar_eq_kM a hx, phiD, Real.exp_add, Real.exp_add, Real.exp_log hrg, Real.exp_log hK,
    mul_comm a, ← Real.rpow_def_of_pos hx]
  have hxa : x ^ (-a) * x ^ a = 1 := by rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  linear_combination (rG a * kM 0 x a) * hxa

theorem gStar_neg_iff {n : ℕ} (hn : 1 ≤ n) {x a : ℝ} (hx : 0 < x) (h1 : -2 * (n : ℝ) < a)
    (h2 : a < 1 - 2 * (n : ℝ)) : gStar a x < 0 ↔ 0 < phiD x a := by
  rw [gStar_eq_phiD hn hx h1 h2]
  have hp := Real.rpow_pos_of_pos hx (-a)
  constructor
  · intro h
    have : 1 - Real.exp (phiD x a) < 0 := neg_of_mul_neg_right h hp.le
    by_contra hc
    push Not at hc
    have := Real.exp_le_one_iff.mpr hc
    linarith
  · intro h
    exact mul_neg_of_pos_of_neg hp (by linarith [Real.one_lt_exp_iff.mpr h])

theorem gStar_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) {x a : ℝ} (hx : 0 < x) (h1 : -2 * (n : ℝ) < a)
    (h2 : a < 1 - 2 * (n : ℝ)) : gStar a x = 0 ↔ phiD x a = 0 := by
  rw [gStar_eq_phiD hn hx h1 h2]
  have hp := (Real.rpow_pos_of_pos hx (-a)).ne'
  rw [mul_eq_zero, or_iff_right hp, sub_eq_zero, eq_comm, Real.exp_eq_one_iff]

/-- Strict concavity: three zeros are impossible. -/
theorem not_three_zeros {s : Set ℝ} {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ s f) {p q r : ℝ}
    (hp : p ∈ s) (hr : r ∈ s) (hpq : p < q) (hqr : q < r) (hfp : f p = 0) (hfq : f q = 0)
    (hfr : f r = 0) : False := by
  set θ := (r - q) / (r - p) with hθ
  have hrp : 0 < r - p := by linarith
  have hθ0 : 0 < θ := div_pos (by linarith) hrp
  have hθ1 : 0 < 1 - θ := by rw [hθ, one_sub_div hrp.ne']; exact div_pos (by linarith) hrp
  have hq : θ • p + (1 - θ) • r = q := by
    rw [smul_eq_mul, smul_eq_mul, hθ]; field_simp; ring
  have := hf.2 hp hr (by linarith) hθ0 hθ1 (by ring)
  rw [hq, hfp, hfr, hfq, smul_eq_mul, smul_eq_mul] at this
  linarith

/-- Strict concavity: between two zeros `f > 0`. -/
theorem pos_between_zeros {s : Set ℝ} {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ s f) {p r : ℝ}
    (hp : p ∈ s) (hr : r ∈ s) (hpr : p < r) (hfp : f p = 0) (hfr : f r = 0) :
    0 < f ((p + r) / 2) := by
  have := hf.2 hp hr hpr.ne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  simp only [hfp, hfr, smul_eq_mul, mul_zero, add_zero] at this
  have e : 1 / 2 * p + 1 / 2 * r = (p + r) / 2 := by ring
  rw [e] at this
  linarith

/-! ### The positive zero `x₊(a)` -/

theorem exists_xPlus {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (h1 : -2 * (n : ℝ) < a)
    (h2 : a < 1 - 2 * (n : ℝ)) :
    ∃ xp : ℝ, 0 < xp ∧ gStar a xp = 0 ∧ ∀ x, 0 < x → (gStar a x ≤ 0 ↔ x ≤ xp) := by
  have hc := rG_pos_of_mem hn h1 h2
  obtain ⟨xm, xp, hxm, hxp, hset⟩ := dlmf_8_13_i_b hn h1 h2
  have hz : gStar a xp = 0 := (hset xp).mpr (Or.inr rfl)
  have hmono := phiPos_strictMonoOn hc
  have hφ : xp ^ a * gStar a xp = 0 := by rw [hz, mul_zero]
  refine ⟨xp, hxp, hz, fun x hx => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hgt
    push Not at hgt
    have := hmono (show xp ∈ Set.Ioi 0 from hxp) (show x ∈ Set.Ioi 0 from hx) hgt
    simp only [hφ] at this
    have hpos := pos_of_mul_pos_right this (Real.rpow_pos_of_pos hx a).le
    linarith
  · rcases h.eq_or_lt with rfl | hlt
    · exact hz.le
    · have := hmono (show x ∈ Set.Ioi 0 from hx) (show xp ∈ Set.Ioi 0 from hxp) hlt
      simp only [hφ] at this
      exact (neg_of_mul_neg_right this (Real.rpow_pos_of_pos hx a).le).le

/-! ### The double zero -/

/-- The set of `x > 0` at which `γ*(·, x)` is somewhere `≤ 0` on `I`. -/
def zeroXSet (n : ℕ) : Set ℝ :=
  {x | 0 < x ∧ ∃ a, -2 * (n : ℝ) < a ∧ a < 1 - 2 * (n : ℝ) ∧ gStar a x ≤ 0}

theorem gStar_end_pos {n : ℕ} {x : ℝ} (hx : 0 < x) :
    0 < gStar (-2 * (n : ℝ)) x ∧ 0 < gStar (1 - 2 * (n : ℝ)) x := by
  constructor
  · have := gStar_neg_nat (2 * n) x
    rw [show -((2 * n : ℕ) : ℝ) = -2 * (n : ℝ) by push_cast; ring] at this
    rw [this]; positivity
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [CharP.cast_eq_zero, mul_zero, sub_zero]
      have := gStar_neg_nat 0 x
      simp at this
      rw [show (1 : ℝ) = -((0 : ℕ) : ℝ) + 1 by simp] at *
      have h1 := dlmf_8_13_i_nonneg (a := 1) (by norm_num) x
      simpa using h1
    · have := gStar_neg_nat (2 * n - 1) x
      rw [show -((2 * n - 1 : ℕ) : ℝ) = 1 - 2 * (n : ℝ) by
        rw [Nat.cast_sub (by omega)]; push_cast; ring] at this
      rw [this]; positivity

theorem zeroXSet_nonempty {n : ℕ} (hn : 1 ≤ n) : (zeroXSet n).Nonempty := by
  set a₀ := -2 * (n : ℝ) + 1 / 2 with ha₀
  have h1 : -2 * (n : ℝ) < a₀ := by linarith
  have h2 : a₀ < 1 - 2 * (n : ℝ) := by linarith
  have hc := rG_pos_of_mem hn h1 h2
  have ha0 : a₀ < 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hF0 : gStar a₀ 0 < 0 := by
    rw [gStar_zero_right_eq a₀ ha0.ne]; exact div_neg_of_pos_of_neg hc ha0
  obtain ⟨x, hx, hxneg⟩ := exists_pos_near_zero
    ((continuous_gStar a₀).continuousAt.eventually (gt_mem_nhds hF0))
  exact ⟨x, hx, a₀, h1, h2, hxneg.le⟩

theorem zeroXSet_bddAbove {n : ℕ} (hn : 1 ≤ n) : BddAbove (zeroXSet n) := by
  -- a bound for `1/Γ` on `[−2n, 1 − 2n]`
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -2 * (n : ℝ)) (b := 1 - 2 * (n : ℝ))).exists_bound_of_continuousOn
    continuous_rG.continuousOn
  set C := kM 0 1 0 with hC
  have hC0 : 0 < C := kM_pos 0 one_pos 0
  refine ⟨max 1 (1 + Real.log (|M| * C + 1)), fun x ⟨hx, a, h1, h2, hz⟩ => ?_⟩
  by_contra hgt
  push Not at hgt
  have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hgt
  have hxl : 1 + Real.log (|M| * C + 1) < x := lt_of_le_of_lt (le_max_right _ _) hgt
  -- `K(a, x) ≤ e^{1 − x} K(0, 1)`
  have hK : kM 0 x a ≤ Real.exp (1 - x) * C := by
    rw [kM, hC, kM, ← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_kM_integrand 0 a (by linarith))
      ((integrableOn_kM_integrand 0 0 one_pos).const_mul _) measurableSet_Ioi fun σ hσ => ?_
    have hσ0 : (0 : ℝ) < σ := hσ
    simp only [pow_zero, one_mul, zero_mul, zero_sub]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have ha0 : a ≤ 0 := by linarith
    have he1 : 1 ≤ Real.exp σ := Real.one_le_exp hσ0.le
    nlinarith
  have hrg : rG a ≤ |M| := (le_abs_self _).trans' (by
    have := hM a ⟨h1.le, h2.le⟩
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this)
  have hrg0 := rG_pos_of_mem hn h1 h2
  have hxa : 1 ≤ x ^ (-a) := Real.one_le_rpow hx1.le (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have hexp : Real.exp (1 - x) * (|M| * C + 1) < 1 := by
    have hlog : Real.log (|M| * C + 1) < x - 1 := by linarith
    have h3 : |M| * C + 1 < Real.exp (x - 1) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < |M| * C + 1)]
      exact Real.exp_lt_exp.mpr hlog
    calc Real.exp (1 - x) * (|M| * C + 1) < Real.exp (1 - x) * Real.exp (x - 1) :=
          mul_lt_mul_of_pos_left h3 (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add]; simp
  rw [gStar_eq_kM a hx] at hz
  have : rG a * kM 0 x a ≤ |M| * (Real.exp (1 - x) * C) :=
    mul_le_mul hrg hK (kM_pos 0 hx a).le (abs_nonneg _)
  nlinarith [Real.exp_pos (1 - x), abs_nonneg M]

/-- **The double zero**: `x_n^* = sup (zeroXSet n)` is attained at some `a_n^*`. -/
theorem exists_doubleZero {n : ℕ} (hn : 1 ≤ n) :
    ∃ as : ℝ, -2 * (n : ℝ) < as ∧ as < 1 - 2 * (n : ℝ) ∧ 0 < sSup (zeroXSet n) ∧
      gStar as (sSup (zeroXSet n)) = 0 := by
  set S := zeroXSet n with hS
  have hne := zeroXSet_nonempty hn
  have hbdd := zeroXSet_bddAbove hn
  set A : S → Set ℝ := fun x => {a | a ∈ Icc (-2 * (n : ℝ)) (1 - 2 * (n : ℝ)) ∧ gStar a x ≤ 0}
    with hA
  have hinI : ∀ x : S, ∀ a ∈ A x, -2 * (n : ℝ) < a ∧ a < 1 - 2 * (n : ℝ) := by
    intro x a ha
    have hx := x.2.1
    obtain ⟨e1, e2⟩ := gStar_end_pos (n := n) hx
    refine ⟨lt_of_le_of_ne ha.1.1 fun h => ?_, lt_of_le_of_ne ha.1.2 fun h => ?_⟩
    · rw [← h] at ha; linarith [ha.2]
    · rw [h] at ha; linarith [ha.2]
  have hanti : ∀ x y : S, (x : ℝ) ≤ y → A y ⊆ A x := by
    intro x y hxy a ha
    obtain ⟨h1, h2⟩ := hinI y a ha
    obtain ⟨xp, -, -, hsign⟩ := exists_xPlus hn h1 h2
    refine ⟨ha.1, (hsign x x.2.1).mpr ((hxy).trans ((hsign y y.2.1).mp ha.2))⟩
  have : Nonempty S := ⟨⟨hne.some, hne.some_mem⟩⟩
  obtain ⟨as, has⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A
    (fun x y => ⟨if (x : ℝ) ≤ y then y else x, by
      split_ifs with h
      · exact ⟨hanti x y h, subset_refl _⟩
      · exact ⟨subset_refl _, hanti y x (le_of_lt (not_le.mp h))⟩⟩)
    (fun x => by
      obtain ⟨-, a, h1, h2, hz⟩ := x.2
      exact ⟨a, ⟨h1.le, h2.le⟩, hz⟩)
    (fun x => (isCompact_Icc.inter_right
      (isClosed_le (continuous_gStar_param x.2.1) continuous_const)))
    (fun x => isClosed_Icc.inter (isClosed_le (continuous_gStar_param x.2.1) continuous_const))
  rw [mem_iInter] at has
  obtain ⟨h1, h2⟩ := hinI ⟨hne.some, hne.some_mem⟩ as (has _)
  obtain ⟨xp, hxp, hzp, hsign⟩ := exists_xPlus hn h1 h2
  have hle : sSup S ≤ xp := csSup_le hne fun x hx => (hsign x hx.1).mp (has ⟨x, hx⟩).2
  have hmem : xp ∈ S := ⟨hxp, as, h1, h2, hzp.le⟩
  have hge : xp ≤ sSup S := le_csSup hbdd hmem
  have heq : sSup S = xp := le_antisymm hle hge
  exact ⟨as, h1, h2, heq ▸ hxp, by rw [heq]; exact hzp⟩

/-- The properties of §8.13(iii)(b) for a zero `a_n^*` at `x_n^* = sup (zeroXSet n)`. -/
theorem dlmf_8_13_iii_b_of {n : ℕ} (hn : 1 ≤ n) {as : ℝ} (h1 : -2 * (n : ℝ) < as)
    (h2 : as < 1 - 2 * (n : ℝ)) (hxs : 0 < sSup (zeroXSet n))
    (hzs : gStar as (sSup (zeroXSet n)) = 0) :
    (∀ x, 0 < x → x < sSup (zeroXSet n) → ∃ a₁ a₂ : ℝ, -2 * (n : ℝ) < a₁ ∧ a₁ < a₂ ∧
        a₂ < 1 - 2 * (n : ℝ) ∧
        ∀ a, -2 * (n : ℝ) < a → a < 1 - 2 * (n : ℝ) → (gStar a x = 0 ↔ a = a₁ ∨ a = a₂)) ∧
      (∀ a, -2 * (n : ℝ) < a → a < 1 - 2 * (n : ℝ) → (gStar a (sSup (zeroXSet n)) = 0 ↔ a = as)) ∧
      (∀ a, -2 * (n : ℝ) < a → a < 1 - 2 * (n : ℝ) → 0 ≤ gStar a (sSup (zeroXSet n))) ∧
      (∀ x, sSup (zeroXSet n) < x → ∀ a, -2 * (n : ℝ) < a → a < 1 - 2 * (n : ℝ) →
        gStar a x ≠ 0) := by
  set xs := sSup (zeroXSet n) with hxsdef
  have hbdd := zeroXSet_bddAbove hn
  set I := Ioo (-2 * (n : ℝ)) (1 - 2 * (n : ℝ)) with hI
  -- below `xs`, no point of `I` is negative at `xs`
  have hnonneg : ∀ a, -2 * (n : ℝ) < a → a < 1 - 2 * (n : ℝ) → 0 ≤ gStar a xs := by
    intro a ha1 ha2
    by_contra hneg
    push Not at hneg
    obtain ⟨xp, hxp, hzp, hsign⟩ := exists_xPlus hn ha1 ha2
    have hle : xs ≤ xp := (hsign xs hxs).mp hneg.le
    have hlt : xs < xp := by
      rcases hle.lt_or_eq with h | h
      · exact h
      · rw [h] at hneg; linarith
    have hmem : xp ∈ zeroXSet n := ⟨hxp, a, ha1, ha2, hzp.le⟩
    have := le_csSup hbdd hmem
    linarith
  refine ⟨fun x hx hxlt => ?_, fun a ha1 ha2 => ?_, hnonneg,
    fun x hx a ha1 ha2 hz => ?_⟩
  · -- two zeros
    have hneg : gStar as x < 0 := by
      obtain ⟨xp, hxp, hzp, hsign⟩ := exists_xPlus hn h1 h2
      -- `xp = xs`
      have hxpeq : xp = xs := by
        have h3 := (hsign xs hxs).mp hzs.le
        have hmem : xp ∈ zeroXSet n := ⟨hxp, as, h1, h2, hzp.le⟩
        have := le_csSup hbdd hmem
        linarith
      have hle := (hsign x hx).mpr (by linarith)
      rcases hle.lt_or_eq with h | h
      · exact h
      · exfalso
        obtain ⟨xm', xp', hxm', hxp', hset⟩ := dlmf_8_13_i_b hn h1 h2
        have e1 := (hset x).mp h
        have e2 := (hset xp).mp hzp
        rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> linarith
    obtain ⟨e1, e2⟩ := gStar_end_pos (n := n) hx
    have hc := continuous_gStar_param hx
    obtain ⟨a₁, ha₁, hz₁⟩ := intermediate_value_Icc' h1.le hc.continuousOn ⟨hneg.le, e1.le⟩
    obtain ⟨a₂, ha₂, hz₂⟩ := intermediate_value_Icc h2.le hc.continuousOn ⟨hneg.le, e2.le⟩
    have ha₁' : -2 * (n : ℝ) < a₁ ∧ a₁ < as := by
      refine ⟨lt_of_le_of_ne ha₁.1 fun h => ?_, lt_of_le_of_ne ha₁.2 fun h => ?_⟩
      · rw [← h] at hz₁; linarith
      · rw [h] at hz₁; linarith
    have ha₂' : as < a₂ ∧ a₂ < 1 - 2 * (n : ℝ) := by
      refine ⟨lt_of_le_of_ne ha₂.1 fun h => ?_, lt_of_le_of_ne ha₂.2 fun h => ?_⟩
      · rw [← h] at hz₂; linarith
      · rw [h] at hz₂; linarith
    have hconc := strictConcaveOn_phiD hn hx
    have hz₁' := (gStar_eq_zero_iff hn hx ha₁'.1 (by linarith)).mp hz₁
    have hz₂' := (gStar_eq_zero_iff hn hx (by linarith) ha₂'.2).mp hz₂
    refine ⟨a₁, a₂, ha₁'.1, by linarith, ha₂'.2, fun a ha1 ha2 => ⟨fun hz => ?_, fun h => ?_⟩⟩
    · have hz' := (gStar_eq_zero_iff hn hx ha1 ha2).mp hz
      by_contra hne
      push Not at hne
      have hmem₁ : a₁ ∈ I := ⟨ha₁'.1, by linarith⟩
      have hmem₂ : a₂ ∈ I := ⟨by linarith, ha₂'.2⟩
      have hmem : a ∈ I := ⟨ha1, ha2⟩
      rcases lt_or_gt_of_ne hne.1 with hlt | hgt
      · exact not_three_zeros hconc hmem hmem₂ hlt (by linarith) hz' hz₁' hz₂'
      · rcases lt_or_gt_of_ne hne.2 with hlt2 | hgt2
        · exact not_three_zeros hconc hmem₁ hmem₂ hgt hlt2 hz₁' hz' hz₂'
        · exact not_three_zeros hconc hmem₁ hmem (by linarith) hgt2 hz₁' hz₂' hz'
    · rcases h with rfl | rfl
      · exact hz₁
      · exact hz₂
  · -- one zero at `xs`
    constructor
    · intro hz
      by_contra hne
      have hconc := strictConcaveOn_phiD hn hxs
      have hz' := (gStar_eq_zero_iff hn hxs ha1 ha2).mp hz
      have hzs' := (gStar_eq_zero_iff hn hxs h1 h2).mp hzs
      have hpos : 0 < phiD xs ((min a as + max a as) / 2) := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]
          exact pos_between_zeros hconc ⟨ha1, ha2⟩ ⟨h1, h2⟩ hlt hz' hzs'
        · rw [min_eq_right hgt.le, max_eq_left hgt.le]
          exact pos_between_zeros hconc ⟨h1, h2⟩ ⟨ha1, ha2⟩ hgt hzs' hz'
      have hm1 : -2 * (n : ℝ) < (min a as + max a as) / 2 := by
        have := lt_min ha1 h1; have := le_max_left a as; linarith
      have hm2 : (min a as + max a as) / 2 < 1 - 2 * (n : ℝ) := by
        have := max_lt ha2 h2; have := min_le_left a as; linarith
      have := (gStar_neg_iff hn hxs hm1 hm2).mpr hpos
      linarith [hnonneg _ hm1 hm2]
    · rintro rfl; exact hzs
  · -- none beyond `xs`
    have hmem : x ∈ zeroXSet n := ⟨by linarith, a, ha1, ha2, hz.le⟩
    have := le_csSup hbdd hmem
    linarith

/-- **DLMF §8.13(iii)(b)**: for `n ≥ 1` there is `x_n^* > 0` such that, on
`I = (−2n, 1 − 2n)`, `γ*(·, x)` has exactly two zeros for `0 < x < x_n^*`, exactly one, a double
zero `a_n^*` (`γ*(·, x_n^*) ≥ 0` on `I`), for `x = x_n^*`, and none for `x > x_n^*`. -/
theorem dlmf_8_13_iii_b {n : ℕ} (hn : 1 ≤ n) :
    ∃ xs as : ℝ, 0 < xs ∧ -2 * (n : ℝ) < as ∧ as < 1 - 2 * (n : ℝ) ∧
      (∀ x, 0 < x → x < xs → ∃ a₁ a₂ : ℝ, -2 * (n : ℝ) < a₁ ∧ a₁ < a₂ ∧ a₂ < 1 - 2 * (n : ℝ) ∧
        ∀ a, -2 * (n : ℝ) < a → a < 1 - 2 * (n : ℝ) → (gStar a x = 0 ↔ a = a₁ ∨ a = a₂)) ∧
      (∀ a, -2 * (n : ℝ) < a → a < 1 - 2 * (n : ℝ) → (gStar a xs = 0 ↔ a = as)) ∧
      (∀ a, -2 * (n : ℝ) < a → a < 1 - 2 * (n : ℝ) → 0 ≤ gStar a xs) ∧
      (∀ x, xs < x → ∀ a, -2 * (n : ℝ) < a → a < 1 - 2 * (n : ℝ) → gStar a x ≠ 0) := by
  obtain ⟨as, h1, h2, hxs, hzs⟩ := exists_doubleZero hn
  exact ⟨_, as, hxs, h1, h2, dlmf_8_13_iii_b_of hn h1 h2 hxs hzs⟩

end Azurite.DLMF
