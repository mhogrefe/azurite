/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20Bound
public import Azurite.Texts.DLMF.Chapter10.Section20Liouville

@[expose] public section

/-!
# Bounds on `(−∞, 0]` for the uniform approximations of the zeros (§10.21(viii))

As `ζ → −∞`: `B_k(ζ) = O(|ζ|^{−1/2})` (every monomial of `B_k` carries `y = ζ^{−1/2}`: weight
`≤ −1`, `UfWt.bkPoly'`), `B_k′ = O(|ζ|^{−3/2})` (`d/dζ` lowers the weight by `2`), so
`|B_k| ≤ C(1 + |ζ|)^{−1/2}` and `|B_k′| ≤ C` on `(−∞, 0]` (`unifBc_decay`, `deriv_unifBc_bound`).
-/

open MvPolynomial Set

namespace Azurite.DLMF

theorem UfWt.bkPoly' (k : ℕ) : UfWt (-3) (-1) (ufBkPoly k) := by
  unfold ufBkPoly
  refine UfWt.neg (((UfWt.X1 (c := -3)).mul (UfWt.sum _ fun j _ => ((((UfWt.X1 (c := -3)).pow
    (3 * j)).mono (L := 0) (by push_cast; nlinarith [j.cast_nonneg (α := ℤ)])).C_mul _).mul
      (UfWt.aeval_X2 (by norm_num) _) |>.mono (L := 0) (by norm_num))).mono (by norm_num))

theorem deriv_unifBc_eq_neg' (k : ℕ) {ζ : ℝ} (hζ : ζ < 0) :
    ((deriv (unifBc k) ζ : ℝ) : ℂ) = MvPolynomial.aeval (ptNeg ζ) (ufDpoly (ufBkPoly k)) := by
  rw [deriv_eq_ueFun (fun t ht => (unifBc_eq ht).symm) hζ.ne, ueFun_eq hζ.ne,
    ← ufEvNeg_ueι hζ, ← ufD_ueι, ueι_ueB, ← mk_ufBkPoly, ufD_mk, ufEvNeg_mk]

/-- **`|B_k(ζ)| √(1 − ζ) ≤ C` on `(−∞, 0]`**. -/
theorem unifBc_decay (k : ℕ) : ∃ C : ℝ, ∀ ζ ≤ 0, |unifBc k ζ| * √(1 - ζ) ≤ C := by
  obtain ⟨C₁, h₁⟩ := norm_aeval_ptNeg_le (UfWt.bkPoly' k)
  obtain ⟨C₂, h₂⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    (contDiff_unifBc k).continuous.continuousOn
  refine ⟨max (C₁ * √2) (C₂ * √2), fun ζ hζ => ?_⟩
  rcases le_or_gt ζ (-1) with h | h
  · have hb := h₁ ζ h
    rw [← unifBc_eq_neg' k (by linarith), Complex.norm_real, Real.norm_eq_abs] at hb
    have hs : 0 < √(-ζ) := Real.sqrt_pos.2 (by linarith)
    have h2 : √(1 - ζ) ≤ √2 * √(-ζ) := by
      rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
    have hC₁ : 0 ≤ C₁ := by
      have := (abs_nonneg _).trans hb
      rw [zpow_neg_one] at this
      exact nonneg_of_mul_nonneg_left this (inv_pos.2 hs)
    rw [zpow_neg_one] at hb
    calc |unifBc k ζ| * √(1 - ζ) ≤ C₁ * (√(-ζ))⁻¹ * (√2 * √(-ζ)) :=
          mul_le_mul hb h2 (Real.sqrt_nonneg _) (by positivity)
      _ = C₁ * √2 := by field_simp
      _ ≤ _ := le_max_left _ _
  · have hb := h₂ ζ ⟨h.le, hζ⟩
    rw [Real.norm_eq_abs] at hb
    have h2 : √(1 - ζ) ≤ √2 := Real.sqrt_le_sqrt (by linarith)
    calc |unifBc k ζ| * √(1 - ζ) ≤ C₂ * √2 :=
          mul_le_mul hb h2 (Real.sqrt_nonneg _) ((abs_nonneg _).trans hb)
      _ ≤ _ := le_max_right _ _

/-- **`|B_k′(ζ)| ≤ C` on `(−∞, 0]`**. -/
theorem deriv_unifBc_bound (k : ℕ) : ∃ C : ℝ, ∀ ζ ≤ 0, |deriv (unifBc k) ζ| ≤ C := by
  obtain ⟨C₁, h₁⟩ := norm_aeval_ptNeg_le ((UfWt.bkPoly' k).dpoly)
  obtain ⟨C₂, h₂⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    ((contDiff_unifBc k).continuous_deriv (by simp)).continuousOn
  refine ⟨max |C₁| C₂, fun ζ hζ => ?_⟩
  rcases le_or_gt ζ (-1) with h | h
  · have hb := h₁ ζ h
    rw [← deriv_unifBc_eq_neg' k (by linarith), Complex.norm_real, Real.norm_eq_abs] at hb
    have hs : 1 ≤ √(-ζ) := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
    have hp : (√(-ζ)) ^ ((-1 : ℤ) - 2) ≤ 1 := by
      rw [show ((-1 : ℤ) - 2) = -3 by norm_num, zpow_neg, zpow_ofNat]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hs)
    calc |deriv (unifBc k) ζ| ≤ C₁ * (√(-ζ)) ^ ((-1 : ℤ) - 2) := hb
      _ ≤ |C₁| * 1 := by
        rcases le_or_gt 0 C₁ with hc | hc
        · rw [abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left hp hc
        · have : 0 ≤ (√(-ζ)) ^ ((-1 : ℤ) - 2) := by positivity
          nlinarith [abs_nonneg C₁]
      _ ≤ _ := by rw [mul_one]; exact le_max_left _ _
  · have hb := h₂ ζ ⟨h.le, hζ⟩
    rw [Real.norm_eq_abs] at hb
    exact hb.trans (le_max_right _ _)

/-! ### The coordinate `z(ζ)` on `(−∞, 0]` -/

theorem unifZeta_of_one_lt {z : ℝ} (hz : 1 < z) :
    unifZeta z = -(3 / 2 * unifPhiN z) ^ (2 / 3 : ℝ) := by
  rw [unifZeta, ite_eq_right (not_le.2 hz)]

/-- `(−ζ)³ ≤ (9/4)(z² − 1)` for `ζ < 0`, `z = z(ζ)`. -/
theorem neg_cube_le {ζ : ℝ} (hζ : ζ < 0) : (-ζ) ^ 3 ≤ 9 / 4 * (unifZOf ζ ^ 2 - 1) := by
  have hz := one_lt_unifZOf hζ
  have hζz : -ζ = (3 / 2 * unifPhiN (unifZOf ζ)) ^ (2 / 3 : ℝ) := by
    have := unifZeta_unifZOf ζ
    rw [unifZeta_of_one_lt hz] at this; linarith
  have hφ0 := unifPhiN_nonneg hz.le
  have hφ : unifPhiN (unifZOf ζ) ≤ √(unifZOf ζ ^ 2 - 1) := by
    rw [unifPhiN]; linarith [Real.arccos_nonneg (1 / unifZOf ζ)]
  have h3 : (-ζ) ^ 3 = (3 / 2 * unifPhiN (unifZOf ζ)) ^ 2 := by
    rw [hζz, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rw [h3]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ unifZOf ζ ^ 2 - 1 by nlinarith)
  nlinarith [Real.sqrt_nonneg (unifZOf ζ ^ 2 - 1)]

theorem zq_sq (ζ : ℝ) : (unifZOf ζ * unifQ ζ) ^ 2 = -ζ + unifQ ζ ^ 2 := by
  have := unifQ_sq_mul ζ; linear_combination -this

/-- `q` is bounded on `(−∞, 0]`. -/
theorem unifQ_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ≤ 0, unifQ ζ ≤ C := by
  obtain ⟨C₂, h₂⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    contDiff_unifQ.continuous.continuousOn
  refine ⟨max (3 / 2) C₂, le_max_of_le_left (by norm_num), fun ζ hζ => ?_⟩
  rcases le_or_gt ζ (-1) with h | h
  · have hζ0 : ζ < 0 := by linarith
    have hq := unifQ_pos ζ
    have hc := neg_cube_le hζ0
    have hsq := unifQ_sq_mul ζ
    have hz := one_lt_unifZOf hζ0
    have hq2 : unifQ ζ ^ 2 * (unifZOf ζ ^ 2 - 1) = -ζ := by linear_combination -hsq
    -- `q² ≤ (9/4)/ζ² ≤ 9/4`
    have h1 : unifQ ζ ^ 2 * (4 / 9 * (-ζ) ^ 3) ≤ -ζ := by
      have := mul_le_mul_of_nonneg_left (show 4 / 9 * (-ζ) ^ 3 ≤ unifZOf ζ ^ 2 - 1 by linarith)
        (sq_nonneg (unifQ ζ))
      rwa [hq2] at this
    set u := -ζ with hu
    have hu1 : 1 ≤ u := by linarith
    have h1' : 4 / 9 * (unifQ ζ ^ 2 * u ^ 2) ≤ 1 := by
      have e : unifQ ζ ^ 2 * (4 / 9 * u ^ 3) = u * (4 / 9 * (unifQ ζ ^ 2 * u ^ 2)) := by ring
      rw [e] at h1
      have := le_of_mul_le_mul_left (h1.trans_eq (mul_one u).symm) (by linarith)
      exact this
    have hu2 : 1 ≤ u ^ 2 := one_le_pow₀ hu1
    have h2 : unifQ ζ ^ 2 ≤ 9 / 4 := by
      have := mul_le_mul_of_nonneg_left hu2 (sq_nonneg (unifQ ζ))
      linarith only [this, h1']
    have : unifQ ζ ≤ 3 / 2 := by nlinarith
    exact this.trans (le_max_left _ _)
  · have := h₂ ζ ⟨h.le, hζ⟩
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_right _ _))

/-- **`zq ≤ C√(1 − ζ)` on `(−∞, 0]`** (`z′ = −zq`). -/
theorem zq_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ≤ 0, unifZOf ζ * unifQ ζ ≤ C * √(1 - ζ) := by
  obtain ⟨Cq, hCq, hq⟩ := unifQ_bound
  refine ⟨1 + Cq, by positivity, fun ζ hζ => ?_⟩
  have h0 : 0 ≤ unifZOf ζ * unifQ ζ := (mul_pos (unifZOf_pos ζ) (unifQ_pos ζ)).le
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - ζ by linarith)
  have hs1 : 1 ≤ √(1 - ζ) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 - ζ by linarith); rwa [Real.sqrt_one] at this
  have hqζ := hq ζ hζ
  have hq0 := (unifQ_pos ζ).le
  have hsq := zq_sq ζ
  have : (unifZOf ζ * unifQ ζ) ^ 2 ≤ ((1 + Cq) * √(1 - ζ)) ^ 2 := by
    rw [hsq, mul_pow, hs]
    have hq2 : unifQ ζ ^ 2 ≤ Cq ^ 2 := pow_le_pow_left₀ hq0 hqζ 2
    have h1 : 1 ≤ (1 + Cq) ^ 2 := by nlinarith
    have h2 : Cq ^ 2 ≤ (1 + Cq) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ -ζ by linarith)]
  exact (pow_le_pow_iff_left₀ h0 (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 this

theorem hasDerivAt_zq (ζ : ℝ) :
    HasDerivAt (fun s => unifZOf s * unifQ s)
      (-(unifZOf ζ * unifQ ζ) * unifQ ζ + unifZOf ζ * deriv unifQ ζ) ζ :=
  (hasDerivAt_unifZOf ζ).mul (contDiff_unifQ.differentiable (by simp) ζ).hasDerivAt

/-- **`(zq)′` is bounded on `(−∞, 0]`** (so `z″ = −(zq)′` is). -/
theorem deriv_zq_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ≤ 0,
    |-(unifZOf ζ * unifQ ζ) * unifQ ζ + unifZOf ζ * deriv unifQ ζ| ≤ C := by
  obtain ⟨Cq, hCq, hq⟩ := unifQ_bound
  obtain ⟨Cz, hCz, hz⟩ := zq_bound
  have hcont : Continuous fun ζ => -(unifZOf ζ * unifQ ζ) * unifQ ζ + unifZOf ζ * deriv unifQ ζ :=
    ((contDiff_unifZOf.continuous.mul contDiff_unifQ.continuous).neg.mul
      contDiff_unifQ.continuous).add
      (contDiff_unifZOf.continuous.mul (contDiff_unifQ.continuous_deriv (by simp)))
  obtain ⟨C₂, h₂⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max (Cz * √2 * (1 / 2 + Cq ^ 3)) |C₂|, le_max_of_le_right (abs_nonneg _),
    fun ζ hζ => ?_⟩
  rcases le_or_gt ζ (-1) with h | h
  · have hζ0 : ζ < 0 := by linarith
    have hode := unifQ_ode ζ
    set z := unifZOf ζ
    set q := unifQ ζ
    have hq0 : 0 < q := unifQ_pos ζ
    have hz0 : 0 < z := unifZOf_pos ζ
    have e : -(z * q) * q + z * deriv unifQ ζ = z * q * (1 / 2 - q ^ 3) / ζ := by
      rw [eq_div_iff hζ0.ne]
      linear_combination z * hode
    rw [e, abs_div, abs_mul, abs_of_neg hζ0, abs_of_pos (mul_pos hz0 hq0)]
    have hzq := hz ζ hζ
    have hqb := hq ζ hζ
    have h13 : |1 / 2 - q ^ 3| ≤ 1 / 2 + Cq ^ 3 := by
      rw [abs_le]; constructor <;> nlinarith [pow_le_pow_left₀ hq0.le hqb 3, pow_pos hq0 3]
    have hs : √(1 - ζ) ≤ √2 * (-ζ) := by
      have h1 : √(1 - ζ) ≤ √2 * √(-ζ) := by
        rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
      have h2 : √(-ζ) ≤ -ζ := by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg (-ζ)]
    rw [div_le_iff₀ (by linarith)]
    calc z * q * |1 / 2 - q ^ 3| ≤ Cz * √(1 - ζ) * (1 / 2 + Cq ^ 3) :=
          mul_le_mul hzq h13 (abs_nonneg _) (by positivity)
      _ ≤ Cz * (√2 * (-ζ)) * (1 / 2 + Cq ^ 3) := by gcongr
      _ = Cz * √2 * (1 / 2 + Cq ^ 3) * -ζ := by ring
      _ ≤ max (Cz * √2 * (1 / 2 + Cq ^ 3)) |C₂| * -ζ := by
          gcongr; · linarith
          exact le_max_left _ _
  · have := h₂ ζ ⟨h.le, hζ⟩
    rw [Real.norm_eq_abs] at this
    exact this.trans ((le_abs_self _).trans (le_max_right _ _))

/-- **Second-order Taylor bound for `z(ζ)` on `(−∞, 0]`**. -/
theorem unifZOf_taylor : ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, a ≤ 0 → b ≤ 0 →
    |unifZOf b - unifZOf a + unifZOf a * unifQ a * (b - a)| ≤ C * (b - a) ^ 2 := by
  obtain ⟨C, hC, hd⟩ := deriv_zq_bound
  refine ⟨C, hC, fun a b ha hb => ?_⟩
  have hconv : Convex ℝ (uIcc a b) := convex_uIcc a b
  have hsub : uIcc a b ⊆ Iic 0 := fun x hx => by
    rcases le_total a b with h | h
    · rw [uIcc_of_le h] at hx; exact hx.2.trans hb
    · rw [uIcc_of_ge h] at hx; exact hx.2.trans ha
  -- `|zq(s) − zq(a)| ≤ C|s − a|` on the segment
  have hlip : ∀ s ∈ uIcc a b, ‖unifZOf s * unifQ s - unifZOf a * unifQ a‖ ≤ C * |b - a| := by
    intro s hs
    have := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => unifZOf s * unifQ s) (C := C)
      (fun x _ => (hasDerivAt_zq x).hasDerivWithinAt)
      (fun x hx => by rw [Real.norm_eq_abs]; exact hd x (hsub hx)) left_mem_uIcc hs
    rw [Real.norm_eq_abs] at this ⊢
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [Real.norm_eq_abs]
    exact abs_sub_left_of_mem_uIcc hs
  have hg := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => unifZOf s + unifZOf a * unifQ a * s)
    (f' := fun s => -(unifZOf s * unifQ s) + unifZOf a * unifQ a) (C := C * |b - a|)
    (fun x _ => ((hasDerivAt_unifZOf x).add ((hasDerivAt_id x).const_mul _)).hasDerivWithinAt.congr_deriv
      (by simp))
    (fun x hx => by
      have := hlip x hx
      rw [Real.norm_eq_abs] at this ⊢
      rw [show -(unifZOf x * unifQ x) + unifZOf a * unifQ a =
        -(unifZOf x * unifQ x - unifZOf a * unifQ a) by ring, abs_neg]
      exact this)
    left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hg
  have e : unifZOf b - unifZOf a + unifZOf a * unifQ a * (b - a) =
      (unifZOf b + unifZOf a * unifQ a * b) - (unifZOf a + unifZOf a * unifQ a * a) := by ring
  rw [e]
  calc _ ≤ C * |b - a| * |b - a| := hg
    _ = C * (b - a) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

theorem deriv_unifAc_eq_neg' (k : ℕ) {ζ : ℝ} (hζ : ζ < 0) :
    ((deriv (unifAc k) ζ : ℝ) : ℂ) = MvPolynomial.aeval (ptNeg ζ) (ufDpoly (ufAkPoly k)) := by
  rw [deriv_eq_ueFun (fun t ht => (unifAc_eq ht).symm) hζ.ne, ueFun_eq hζ.ne,
    ← ufEvNeg_ueι hζ, ← ufD_ueι, ueι_ueA, ← mk_ufAkPoly, ufD_mk, ufEvNeg_mk]

/-- **`|A_k′(ζ)| ≤ C` on `(−∞, 0]`**. -/
theorem deriv_unifAc_bound (k : ℕ) : ∃ C : ℝ, ∀ ζ ≤ 0, |deriv (unifAc k) ζ| ≤ C := by
  obtain ⟨C₁, h₁⟩ := norm_aeval_ptNeg_le ((UfWt.akPoly (c := -3) (by norm_num) k).dpoly)
  obtain ⟨C₂, h₂⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    ((contDiff_unifAc k).continuous_deriv (by simp)).continuousOn
  refine ⟨max |C₁| C₂, fun ζ hζ => ?_⟩
  rcases le_or_gt ζ (-1) with h | h
  · have hb := h₁ ζ h
    rw [← deriv_unifAc_eq_neg' k (by linarith), Complex.norm_real, Real.norm_eq_abs] at hb
    have hs : 1 ≤ √(-ζ) := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
    have hp : (√(-ζ)) ^ ((0 : ℤ) - 2) ≤ 1 := by
      rw [show ((0 : ℤ) - 2) = -2 by norm_num, zpow_neg, zpow_ofNat]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hs)
    calc |deriv (unifAc k) ζ| ≤ C₁ * (√(-ζ)) ^ ((0 : ℤ) - 2) := hb
      _ ≤ |C₁| * 1 := by
        rcases le_or_gt 0 C₁ with hc | hc
        · rw [abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left hp hc
        · have : 0 ≤ (√(-ζ)) ^ ((0 : ℤ) - 2) := by positivity
          nlinarith [abs_nonneg C₁]
      _ ≤ _ := by rw [mul_one]; exact le_max_left _ _
  · have hb := h₂ ζ ⟨h.le, hζ⟩
    rw [Real.norm_eq_abs] at hb
    exact hb.trans (le_max_right _ _)

end Azurite.DLMF
