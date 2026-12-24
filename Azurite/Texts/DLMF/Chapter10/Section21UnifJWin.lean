/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21UnifWindow
public import Azurite.Texts.DLMF.Chapter10.Section20JConst

@[expose] public section

/-!
# The zeros of `J_ν(νz)` in the windows (§10.21(viii))

For the three-term sums of 10.20.4 (`n = 3`): `|S_A − 1| ≤ c/ν²`, `|S_B|√(1 − ζ) ≤ c/ν^{4/3}`,
`|S_A′| ≤ c/ν²`, `|S_B′| ≤ c/ν^{4/3}` on `ζ ≤ 0` (`sumA_sub_one`, `sumB_scale`, …).
-/

open Set Filter Topology Finset
open scoped Real

namespace Azurite.DLMF

theorem abs_add_div_le {a b p q A B : ℝ} (hp : 0 < p) (hpq : p ≤ q) (ha : |a| ≤ A)
    (hb : |b| ≤ B) : |a / p + b / q| ≤ (A + B) / p := by
  have hq : 0 < q := hp.trans_le hpq
  have hB : 0 ≤ B := (abs_nonneg _).trans hb
  calc |a / p + b / q| ≤ |a| / p + |b| / q := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_div, abs_div, abs_of_pos hp, abs_of_pos hq]
    _ ≤ A / p + B / p := by
        gcongr
    _ = _ := by ring

theorem sumA_three (A : ℕ → ℝ → ℝ) (ν ζ : ℝ) :
    sumA A ν 3 ζ = A 0 ζ + A 1 ζ / ν ^ 2 + A 2 ζ / ν ^ 4 := by
  simp only [sumA, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring_nf

theorem sumB_three (B : ℕ → ℝ → ℝ) (ν ζ : ℝ) :
    sumB B ν 3 ζ = B 0 ζ / ν ^ (4 / 3 : ℝ) + B 1 ζ / (ν ^ 2 * ν ^ (4 / 3 : ℝ)) := by
  simp only [sumB, show 3 - 1 = 2 from rfl, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty]; ring_nf

theorem sumA_sub_one : ∃ c : ℝ, 0 ≤ c ∧ ∀ ν : ℝ, 1 ≤ ν → ∀ ζ,
    |sumA unifAc ν 3 ζ - 1| ≤ c / ν ^ 2 := by
  obtain ⟨C₁, h₁⟩ := unifAc_bounded 1
  obtain ⟨C₂, h₂⟩ := unifAc_bounded 2
  refine ⟨|C₁| + |C₂|, by positivity, fun ν hν ζ => ?_⟩
  rw [sumA_three, unifAc_zero, show 1 + unifAc 1 ζ / ν ^ 2 + unifAc 2 ζ / ν ^ 4 - 1 =
    unifAc 1 ζ / ν ^ 2 + unifAc 2 ζ / ν ^ 4 by ring]
  exact abs_add_div_le (by positivity) (pow_le_pow_right₀ hν (by norm_num))
    ((h₁ ζ).trans (le_abs_self _)) ((h₂ ζ).trans (le_abs_self _))

theorem sumB_scale : ∃ c : ℝ, 0 ≤ c ∧ ∀ ν : ℝ, 1 ≤ ν → ∀ ζ ≤ 0,
    |sumB unifBc ν 3 ζ| * √(1 - ζ) ≤ c / ν ^ (4 / 3 : ℝ) := by
  obtain ⟨C₀, h₀⟩ := unifBc_decay 0
  obtain ⟨C₁, h₁⟩ := unifBc_decay 1
  refine ⟨|C₀| + |C₁|, by positivity, fun ν hν ζ hζ => ?_⟩
  have hν0 : 0 < ν := by linarith
  have hp : 0 < ν ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hν0 _
  have hs : 0 < √(1 - ζ) := Real.sqrt_pos.2 (by linarith)
  have e : |sumB unifBc ν 3 ζ| * √(1 - ζ) = |sumB unifBc ν 3 ζ * √(1 - ζ)| := by
    rw [abs_mul, abs_of_pos hs]
  rw [e, sumB_three, add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div]
  refine abs_add_div_le hp (le_mul_of_one_le_left hp.le (one_le_pow₀ hν)) ?_ ?_
  · rw [abs_mul, abs_of_pos hs]; exact (h₀ ζ hζ).trans (le_abs_self _)
  · rw [abs_mul, abs_of_pos hs]; exact (h₁ ζ hζ).trans (le_abs_self _)

theorem sumA_deriv_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ ν : ℝ, 1 ≤ ν → ∀ ζ ≤ 0,
    |sumA (fun s => deriv (unifAc s)) ν 3 ζ| ≤ c / ν ^ 2 := by
  obtain ⟨C₁, h₁⟩ := deriv_unifAc_bound 1
  obtain ⟨C₂, h₂⟩ := deriv_unifAc_bound 2
  refine ⟨|C₁| + |C₂|, by positivity, fun ν hν ζ hζ => ?_⟩
  have h0 : deriv (unifAc 0) ζ = 0 := by
    rw [show unifAc 0 = fun _ => 1 from funext unifAc_zero]; simp
  rw [sumA_three, h0, zero_add]
  exact abs_add_div_le (by positivity) (pow_le_pow_right₀ hν (by norm_num))
    ((h₁ ζ hζ).trans (le_abs_self _)) ((h₂ ζ hζ).trans (le_abs_self _))

theorem sumB_deriv_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ ν : ℝ, 1 ≤ ν → ∀ ζ ≤ 0,
    |sumB (fun s => deriv (unifBc s)) ν 3 ζ| ≤ c / ν ^ (4 / 3 : ℝ) := by
  obtain ⟨C₀, h₀⟩ := deriv_unifBc_bound 0
  obtain ⟨C₁, h₁⟩ := deriv_unifBc_bound 1
  refine ⟨|C₀| + |C₁|, by positivity, fun ν hν ζ hζ => ?_⟩
  have hν0 : 0 < ν := by linarith
  have hp : 0 < ν ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hν0 _
  rw [sumB_three]
  exact abs_add_div_le hp (le_mul_of_one_le_left hp.le (one_le_pow₀ hν))
    ((h₀ ζ hζ).trans (le_abs_self _)) ((h₁ ζ hζ).trans (le_abs_self _))

/-! ### Powers of `ν` through `w = ν^{1/3}` -/

theorem rpow_two_thirds_eq {ν : ℝ} (hν : 0 ≤ ν) : ν ^ (2 / 3 : ℝ) = (ν ^ (1 / 3 : ℝ)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hν]; norm_num

theorem rpow_four_thirds_eq {ν : ℝ} (hν : 0 ≤ ν) : ν ^ (4 / 3 : ℝ) = (ν ^ (1 / 3 : ℝ)) ^ 4 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hν]; norm_num

theorem one_le_rpow_third {ν : ℝ} (hν : 1 ≤ ν) : 1 ≤ ν ^ (1 / 3 : ℝ) :=
  Real.one_le_rpow hν (by norm_num)

theorem rpow_third_pow_three {ν : ℝ} (hν : 0 ≤ ν) : (ν ^ (1 / 3 : ℝ)) ^ 3 = ν := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hν]; norm_num

/-- `√(1 − w²ζ) ≤ w√(1 − ζ)` for `w ≥ 1`. -/
theorem sqrt_one_sub_sq_mul_le {w : ℝ} (hw : 1 ≤ w) (ζ : ℝ) :
    √(1 - w ^ 2 * ζ) ≤ w * √(1 - ζ) := by
  rw [show w * √(1 - ζ) = √(w ^ 2 * (1 - ζ)) by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- `√(1 − ζ) ≤ √(1 − w²ζ)` for `w ≥ 1`, `ζ ≤ 0`. -/
theorem sqrt_one_sub_le_sq_mul {w ζ : ℝ} (hw : 1 ≤ w) (hζ : ζ ≤ 0) :
    √(1 - ζ) ≤ √(1 - w ^ 2 * ζ) :=
  Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonpos_left (show 1 ≤ w ^ 2 by nlinarith) hζ])

/-! ### The `Ai′·S_B` term is `O(M/ν)` -/

theorem airyD_sumB_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ ν : ℝ, 1 ≤ ν → ∀ ζ ≤ 0,
    |Airy.AiD ((ν ^ (1 / 3 : ℝ)) ^ 2 * ζ) * sumB unifBc ν 3 ζ| ≤
      K / ν * airyM ((ν ^ (1 / 3 : ℝ)) ^ 2 * ζ) := by
  obtain ⟨cM, hcM, hM⟩ := airyM_sq_scale_lower
  obtain ⟨KN, hKN0, hKN⟩ := airyMN_le
  obtain ⟨cB, hcB0, hcB⟩ := sumB_scale
  refine ⟨KN * cB / cM, by positivity, fun ν hν ζ hζ => ?_⟩
  set w := ν ^ (1 / 3 : ℝ)
  have hw : 1 ≤ w := one_le_rpow_third hν
  have hν0 : 0 < ν := by linarith
  have hw3 : w ^ 3 = ν := rpow_third_pow_three hν0.le
  set x := w ^ 2 * ζ
  have hx : x ≤ 0 := by have : 0 ≤ w ^ 2 := by positivity
                        nlinarith
  have hMx := airyM_pos x
  have hs : 0 < √(1 - x) := Real.sqrt_pos.2 (by linarith)
  have h1 : |Airy.AiD x| ≤ airyN x := (airyN_envelope x).1
  have h2 : airyN x ≤ KN / airyM x := by
    rw [le_div_iff₀ hMx, mul_comm]; exact hKN x hx
  have h3 : 1 / airyM x ≤ airyM x * √(1 - x) / cM := by
    rw [div_le_div_iff₀ hMx hcM]; nlinarith [hM x hx]
  have hSB := hcB ν hν ζ hζ
  have h4 : |sumB unifBc ν 3 ζ| * √(1 - x) ≤ cB / ν := by
    have h5 := sqrt_one_sub_sq_mul_le hw ζ
    have hp : ν ^ (4 / 3 : ℝ) = ν * w := by
      rw [rpow_four_thirds_eq hν0.le]
      show w ^ 4 = ν * w
      rw [← hw3]; ring
    calc |sumB unifBc ν 3 ζ| * √(1 - x) ≤ |sumB unifBc ν 3 ζ| * (w * √(1 - ζ)) :=
          mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
      _ = w * (|sumB unifBc ν 3 ζ| * √(1 - ζ)) := by ring
      _ ≤ w * (cB / ν ^ (4 / 3 : ℝ)) := mul_le_mul_of_nonneg_left hSB (by linarith)
      _ = cB / ν := by rw [hp]; field_simp
  rw [abs_mul]
  calc |Airy.AiD x| * |sumB unifBc ν 3 ζ| ≤ KN / airyM x * |sumB unifBc ν 3 ζ| :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (abs_nonneg _)
    _ = KN * (1 / airyM x) * |sumB unifBc ν 3 ζ| := by ring
    _ ≤ KN * (airyM x * √(1 - x) / cM) * |sumB unifBc ν 3 ζ| := by gcongr
    _ = KN / cM * airyM x * (|sumB unifBc ν 3 ζ| * √(1 - x)) := by ring
    _ ≤ KN / cM * airyM x * (cB / ν) := by gcongr
    _ = KN * cB / cM / ν * airyM x := by ring

/-! ### The data of 10.20.4 (envelope form, `n = 3`) -/

/-- What `besselWJ_eq` (`n = 3`) provides for one `ν`. -/
structure UnifJData (ν C : ℝ) (W W' : ℝ → ℝ) : Prop where
  approx : ∀ ζ, |W ζ - (Airy.Ai (ν ^ (2 / 3 : ℝ) * ζ) * sumA unifAc ν 3 ζ +
      Airy.AiD (ν ^ (2 / 3 : ℝ) * ζ) * sumB unifBc ν 3 ζ)| ≤
    C / ν ^ (2 * 3 - 1) * eAi (ν ^ (2 / 3 : ℝ) * ζ)
  hasDeriv : ∀ ζ, HasDerivAt W (W' ζ) ζ
  approxD : ∀ ζ, |W' ζ - (Airy.Ai (ν ^ (2 / 3 : ℝ) * ζ) *
        (sumA (fun s => deriv (unifAc s)) ν 3 ζ + ν ^ (4 / 3 : ℝ) * ζ * sumB unifBc ν 3 ζ) +
      Airy.AiD (ν ^ (2 / 3 : ℝ) * ζ) *
        (ν ^ (2 / 3 : ℝ) * sumA unifAc ν 3 ζ + sumB (fun s => deriv (unifBc s)) ν 3 ζ))| ≤
    C * ν ^ (2 / 3 : ℝ) / ν ^ (2 * 3 - 1) * envAiD (ν ^ (2 / 3 : ℝ) * ζ)

/-- **`W ≈ Ai·S_A`**: `|W − Ai(x)S_A| ≤ (K/ν)M(x)` on `ζ ≤ 0`. -/
theorem UnifJData.approx_Ai : ∃ K : ℝ, 0 ≤ K ∧ ∀ ν C : ℝ, 1 ≤ ν → ∀ W W' : ℝ → ℝ,
    UnifJData ν C W W' → ∀ ζ ≤ 0,
      |W ζ - Airy.Ai ((ν ^ (1 / 3 : ℝ)) ^ 2 * ζ) * sumA unifAc ν 3 ζ| ≤
        (K + √2 * |C|) / ν * airyM ((ν ^ (1 / 3 : ℝ)) ^ 2 * ζ) := by
  obtain ⟨K, hK0, hK⟩ := airyD_sumB_le
  refine ⟨K, hK0, fun ν C hν W W' hD ζ hζ => ?_⟩
  have hν0 : 0 < ν := by linarith
  have h1 := hD.approx ζ
  rw [rpow_two_thirds_eq hν0.le] at h1
  set x := (ν ^ (1 / 3 : ℝ)) ^ 2 * ζ
  have h2 := hK ν hν ζ hζ
  have he := eAi_le_sqrt_two_mul_airyM x
  have hM := airyM_pos x
  have hν5 : ν ≤ ν ^ (2 * 3 - 1) := by
    calc ν = ν ^ 1 := (pow_one ν).symm
      _ ≤ ν ^ (2 * 3 - 1) := pow_le_pow_right₀ hν (by norm_num)
  have hp5 : 0 < ν ^ (2 * 3 - 1) := by positivity
  have h3 : C / ν ^ (2 * 3 - 1) * eAi x ≤ √2 * |C| / ν * airyM x := by
    calc C / ν ^ (2 * 3 - 1) * eAi x ≤ |C| / ν ^ (2 * 3 - 1) * eAi x :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self C) hp5.le)
            (eAi_pos x).le
      _ ≤ |C| / ν ^ (2 * 3 - 1) * (√2 * airyM x) :=
          mul_le_mul_of_nonneg_left he (div_nonneg (abs_nonneg _) hp5.le)
      _ ≤ |C| / ν * (√2 * airyM x) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (abs_nonneg _) hν0 hν5)
            (by positivity)
      _ = √2 * |C| / ν * airyM x := by ring
  have e : W ζ - Airy.Ai x * sumA unifAc ν 3 ζ =
      (W ζ - (Airy.Ai x * sumA unifAc ν 3 ζ + Airy.AiD x * sumB unifBc ν 3 ζ)) +
        Airy.AiD x * sumB unifBc ν 3 ζ := by ring
  rw [e]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ √2 * |C| / ν * airyM x + K / ν * airyM x := add_le_add (h1.trans h3) h2
    _ = _ := by ring

/-- **`W′ ≈ w²Ai′`**: `|W′ − w²Ai′(x)| ≤ K/M(x)` on `ζ ≤ 0`. -/
theorem UnifJData.approx_AiD : ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ ∀ ν C : ℝ, 1 ≤ ν → ∀ W W' : ℝ → ℝ,
    UnifJData ν C W W' → ∀ ζ ≤ 0,
      |W' ζ - (ν ^ (1 / 3 : ℝ)) ^ 2 * Airy.AiD ((ν ^ (1 / 3 : ℝ)) ^ 2 * ζ)| ≤
        (K + L * |C|) / airyM ((ν ^ (1 / 3 : ℝ)) ^ 2 * ζ) := by
  obtain ⟨CM, hCM⟩ := airyM_sq_scale_upper
  obtain ⟨KN, hKN0, hKN⟩ := airyMN_le
  obtain ⟨cA, hcA0, hcA⟩ := sumA_sub_one
  obtain ⟨cB, hcB0, hcB⟩ := sumB_scale
  obtain ⟨cA', hcA'0, hcA'⟩ := sumA_deriv_bound
  obtain ⟨cB', hcB'0, hcB'⟩ := sumB_deriv_bound
  refine ⟨cA' * |CM| + cB * |CM| + KN * cA + KN * cB', 2 * KN, by positivity, by positivity,
    fun ν C hν W W' hD ζ hζ => ?_⟩
  have hν0 : 0 < ν := by linarith
  set w := ν ^ (1 / 3 : ℝ) with hwdef
  have hw : 1 ≤ w := one_le_rpow_third hν
  have hw3 : w ^ 3 = ν := rpow_third_pow_three hν0.le
  have h43 : ν ^ (4 / 3 : ℝ) = w ^ 4 := rpow_four_thirds_eq hν0.le
  have h1 := hD.approxD ζ
  rw [rpow_two_thirds_eq hν0.le, h43] at h1
  set x := w ^ 2 * ζ with hxdef
  have hx : x ≤ 0 := by have : 0 ≤ w ^ 2 := by positivity
                        nlinarith
  have hM := airyM_pos x
  have hs1 : 1 ≤ √(1 - x) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 - x by linarith); rwa [Real.sqrt_one] at this
  have hMsq : airyM x ^ 2 ≤ |CM| := by
    have := hCM x hx
    calc airyM x ^ 2 ≤ airyM x ^ 2 * √(1 - x) := le_mul_of_one_le_right (sq_nonneg _) hs1
      _ ≤ |CM| := this.trans (le_abs_self _)
  have hN : airyN x ≤ KN / airyM x := by rw [le_div_iff₀ hM, mul_comm]; exact hKN x hx
  have hAi := (airyM_envelope x).1
  have hAiD := (airyN_envelope x).1
  -- the four coefficient terms
  set SA := sumA unifAc ν 3 ζ
  set SB := sumB unifBc ν 3 ζ
  set SA' := sumA (fun s => deriv (unifAc s)) ν 3 ζ
  set SB' := sumB (fun s => deriv (unifBc s)) ν 3 ζ
  have hw2 : (1 : ℝ) ≤ w ^ 2 := by nlinarith
  have hν2 : (1 : ℝ) ≤ ν ^ 2 := one_le_pow₀ hν
  have t1 : |Airy.Ai x * SA'| ≤ cA' * |CM| / airyM x := by
    rw [abs_mul, le_div_iff₀ hM]
    have := hcA' ν hν ζ hζ
    have h2 : |SA'| ≤ cA' := this.trans (div_le_self hcA'0 hν2)
    calc |Airy.Ai x| * |SA'| * airyM x ≤ airyM x * cA' * airyM x := by gcongr
      _ = cA' * airyM x ^ 2 := by ring
      _ ≤ cA' * |CM| := mul_le_mul_of_nonneg_left hMsq hcA'0
  have t2 : |Airy.Ai x * (w ^ 4 * ζ * SB)| ≤ cB * |CM| / airyM x := by
    rw [le_div_iff₀ hM]
    have hSB := hcB ν hν ζ hζ
    rw [h43] at hSB
    have hζ1 : |ζ| ≤ 1 - ζ := by rw [abs_of_nonpos hζ]; linarith
    have hs : √(1 - ζ) ≤ √(1 - x) := sqrt_one_sub_le_sq_mul hw hζ
    have hsq : (1 - ζ) = √(1 - ζ) * √(1 - ζ) := (Real.mul_self_sqrt (by linarith)).symm
    have hw4 : 0 < w ^ 4 := by positivity
    have hs0 : 0 ≤ √(1 - ζ) := Real.sqrt_nonneg _
    have h3 : w ^ 4 * |ζ| * |SB| ≤ cB * √(1 - ζ) := by
      calc w ^ 4 * |ζ| * |SB| ≤ w ^ 4 * (1 - ζ) * |SB| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hζ1 hw4.le) (abs_nonneg _)
        _ = w ^ 4 * √(1 - ζ) * (|SB| * √(1 - ζ)) := by
            rw [show w ^ 4 * (1 - ζ) * |SB| = w ^ 4 * (√(1 - ζ) * √(1 - ζ)) * |SB| by
              rw [Real.mul_self_sqrt (by linarith)]]
            ring
        _ ≤ w ^ 4 * √(1 - ζ) * (cB / w ^ 4) :=
            mul_le_mul_of_nonneg_left hSB (mul_nonneg hw4.le hs0)
        _ = cB * √(1 - ζ) := by field_simp
    have h4 : w ^ 4 * |ζ| * |SB| ≤ cB * √(1 - x) := h3.trans (mul_le_mul_of_nonneg_left hs hcB0)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hw4]
    calc |Airy.Ai x| * (w ^ 4 * |ζ| * |SB|) * airyM x ≤ airyM x * (cB * √(1 - x)) * airyM x :=
          mul_le_mul_of_nonneg_right (mul_le_mul hAi h4 (by positivity) hM.le) hM.le
      _ = cB * (airyM x ^ 2 * √(1 - x)) := by ring
      _ ≤ cB * |CM| := mul_le_mul_of_nonneg_left ((hCM x hx).trans (le_abs_self _)) hcB0
  have t3 : |Airy.AiD x * (w ^ 2 * (SA - 1))| ≤ KN * cA / airyM x := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < w ^ 2)]
    have hSA := hcA ν hν ζ
    have h2 : w ^ 2 * |SA - 1| ≤ cA := by
      calc w ^ 2 * |SA - 1| ≤ w ^ 2 * (cA / ν ^ 2) := by gcongr
        _ = cA * (w ^ 2 / ν ^ 2) := by ring
        _ ≤ cA * 1 := by
          gcongr
          rw [div_le_one (by positivity), ← hw3]
          nlinarith [pow_le_pow_right₀ hw (show 2 ≤ 6 by norm_num)]
        _ = cA := mul_one _
    calc |Airy.AiD x| * (w ^ 2 * |SA - 1|) ≤ KN / airyM x * cA := by
          gcongr; exact hAiD.trans hN
      _ = KN * cA / airyM x := by ring
  have t4 : |Airy.AiD x * SB'| ≤ KN * cB' / airyM x := by
    rw [abs_mul]
    have := hcB' ν hν ζ hζ
    have h2 : |SB'| ≤ cB' := this.trans (div_le_self hcB'0 (Real.one_le_rpow hν (by norm_num)))
    calc |Airy.AiD x| * |SB'| ≤ KN / airyM x * cB' := by
          gcongr; exact hAiD.trans hN
      _ = KN * cB' / airyM x := by ring
  have t5 : C * w ^ 2 / ν ^ (2 * 3 - 1) * envAiD x ≤ 2 * KN * |C| / airyM x := by
    have hE := envAiD_le_two_airyN x
    have heBi : 0 < eBi x := lt_of_lt_of_le (eAi_pos x) (eAi_le_eBi x)
    have hE0 : 0 ≤ envAiD x := by
      unfold envAiD
      exact add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (div_nonneg (eAi_pos x).le heBi.le))
    have hp5 : 0 < ν ^ (2 * 3 - 1) := by positivity
    have hν5 : w ^ 2 ≤ ν ^ (2 * 3 - 1) := by
      rw [← hw3]
      calc w ^ 2 ≤ w ^ 15 := pow_le_pow_right₀ hw (by norm_num)
        _ = (w ^ 3) ^ (2 * 3 - 1) := by ring
    have hq : w ^ 2 / ν ^ (2 * 3 - 1) ≤ 1 := (div_le_one hp5).2 hν5
    calc C * w ^ 2 / ν ^ (2 * 3 - 1) * envAiD x = C * (w ^ 2 / ν ^ (2 * 3 - 1)) * envAiD x := by ring
      _ ≤ |C| * 1 * (2 * airyN x) :=
          mul_le_mul (mul_le_mul (le_abs_self _) hq (by positivity) (abs_nonneg _)) hE hE0
            (by positivity)
      _ ≤ |C| * 1 * (2 * (KN / airyM x)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hN]) (by positivity)
      _ = 2 * KN * |C| / airyM x := by ring
  have e : W' ζ - w ^ 2 * Airy.AiD x =
      (W' ζ - (Airy.Ai x * (SA' + w ^ 4 * ζ * SB) + Airy.AiD x * (w ^ 2 * SA + SB'))) +
        Airy.Ai x * SA' + Airy.Ai x * (w ^ 4 * ζ * SB) + Airy.AiD x * (w ^ 2 * (SA - 1)) +
        Airy.AiD x * SB' := by ring
  rw [e]
  set A0 := W' ζ - (Airy.Ai x * (SA' + w ^ 4 * ζ * SB) + Airy.AiD x * (w ^ 2 * SA + SB'))
  have a1 := abs_add_le (A0 + Airy.Ai x * SA' + Airy.Ai x * (w ^ 4 * ζ * SB) +
    Airy.AiD x * (w ^ 2 * (SA - 1))) (Airy.AiD x * SB')
  have a2 := abs_add_le (A0 + Airy.Ai x * SA' + Airy.Ai x * (w ^ 4 * ζ * SB))
    (Airy.AiD x * (w ^ 2 * (SA - 1)))
  have a3 := abs_add_le (A0 + Airy.Ai x * SA') (Airy.Ai x * (w ^ 4 * ζ * SB))
  have a4 := abs_add_le A0 (Airy.Ai x * SA')
  have h0 : |A0| ≤ 2 * KN * |C| / airyM x := h1.trans t5
  have e2 : (cA' * |CM| + cB * |CM| + KN * cA + KN * cB' + 2 * KN * |C|) / airyM x =
      2 * KN * |C| / airyM x + cA' * |CM| / airyM x + cB * |CM| / airyM x +
        KN * cA / airyM x + KN * cB' / airyM x := by ring
  rw [e2]
  linarith only [a1, a2, a3, a4, h0, t1, t2, t3, t4]

/-! ### Zeros: none off the windows, exactly one in each -/

set_option maxHeartbeats 1000000 in
/-- **The zeros of `W`** (for `ν ≥ ν₁`): none on `ζ ≤ 0` off the windows, exactly one with
`ν^{2/3}ζ` in the `k`-th window. -/
theorem UnifJData.zeros (C : ℝ) : ∃ ν₁ : ℝ, 1 ≤ ν₁ ∧ ∀ ν ≥ ν₁, ∀ W W' : ℝ → ℝ,
    UnifJData ν C W W' →
      (∀ ζ ≤ 0, (∀ k : ℕ, 1 ≤ k → windowTheta <
          |airyTheta ((ν ^ (1 / 3 : ℝ)) ^ 2 * ζ) - k * π|) → W ζ ≠ 0) ∧
      (∀ k : ℕ, 1 ≤ k → ∃! ζ, (ν ^ (1 / 3 : ℝ)) ^ 2 * ζ ∈ Icc (winL k) (winR k) ∧ W ζ = 0) := by
  obtain ⟨K1, hK10, hK1⟩ := UnifJData.approx_Ai
  obtain ⟨K2, L2, hK20, hL20, hK2⟩ := UnifJData.approx_AiD
  obtain ⟨cA, hcA0, hcA⟩ := sumA_sub_one
  have hϑ := windowTheta_pos
  have hp := Real.pi_pos
  set E1 := K1 + √2 * |C|
  have hE1 : 0 ≤ E1 := by positivity
  set E2 := K2 + L2 * |C|
  have hE2 : 0 ≤ E2 := by positivity
  set T := max 1 (4 * π * E2)
  refine ⟨max (max (2 * cA + 1) (π * E1 / windowTheta + 1)) (T ^ 3), ?_, fun ν hν W W' hD => ?_⟩
  · exact le_max_of_le_left (le_max_of_le_left (by linarith))
  have hν1 : 2 * cA + 1 ≤ ν := (le_max_left _ _).trans ((le_max_left _ _).trans hν)
  have hν2 : π * E1 / windowTheta + 1 ≤ ν := (le_max_right _ _).trans ((le_max_left _ _).trans hν)
  have hν3 : T ^ 3 ≤ ν := (le_max_right _ _).trans hν
  have hν : 1 ≤ ν := by linarith
  have hν0 : 0 < ν := by linarith
  set w := ν ^ (1 / 3 : ℝ) with hwdef
  have hw : 1 ≤ w := one_le_rpow_third hν
  have hw3 : w ^ 3 = ν := rpow_third_pow_three hν0.le
  have hwT : T ≤ w := by
    by_contra hc; push Not at hc
    have hT0 : 0 ≤ w := by linarith
    have := pow_lt_pow_left₀ hc hT0 (by norm_num : (3 : ℕ) ≠ 0)
    linarith
  have hw2 : 4 * π * E2 ≤ w ^ 2 := by
    have : 4 * π * E2 ≤ w := (le_max_right _ _).trans hwT
    nlinarith
  -- `S_A ≥ 1/2`
  have hSA : ∀ ζ, 1 / 2 ≤ sumA unifAc ν 3 ζ := by
    intro ζ
    have h := hcA ν hν ζ
    have : cA / ν ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith [(abs_le.1 (h.trans this)).1]
  -- the size of the error
  have hE1ν : E1 / ν < windowTheta / π := by
    rw [div_lt_div_iff₀ hν0 hp]
    have : π * E1 / windowTheta < ν := by linarith
    rw [div_lt_iff₀ hϑ] at this; linarith
  have hsin : 2 / π * windowTheta ≤ Real.sin windowTheta :=
    Real.mul_le_sin hϑ.le (by linarith [windowTheta_le_pi_six])
  refine ⟨fun ζ hζ hoff => ?_, fun k hk => ?_⟩
  · -- off the windows
    have hx : w ^ 2 * ζ ≤ 0 := by nlinarith
    have h1 := hK1 ν C hν W W' hD ζ hζ
    have h2 := off_window_airyAi hx hoff
    have hM := airyM_pos (w ^ 2 * ζ)
    intro h0
    rw [h0, zero_sub, abs_neg, abs_mul] at h1
    have h3 : 2 / π * windowTheta * airyM (w ^ 2 * ζ) * (1 / 2) ≤
        |Airy.Ai (w ^ 2 * ζ)| * |sumA unifAc ν 3 ζ| :=
      mul_le_mul h2 ((hSA ζ).trans (le_abs_self _)) (by norm_num) (abs_nonneg _)
    have h4 : E1 / ν * airyM (w ^ 2 * ζ) < windowTheta / π * airyM (w ^ 2 * ζ) :=
      mul_lt_mul_of_pos_right hE1ν hM
    have h5 : 2 / π * windowTheta * airyM (w ^ 2 * ζ) * (1 / 2) =
        windowTheta / π * airyM (w ^ 2 * ζ) := by ring
    linarith
  · -- the `k`-th window
    obtain ⟨hL0, hLθ⟩ := winL_spec hk
    obtain ⟨hR0, hRθ⟩ := winR_spec hk
    set l := winL k
    set r := winR k
    have hlr : l ≤ r := (airyZeroA_mem_win hk).1.trans (airyZeroA_mem_win hk).2
    have hw2pos : 0 < w ^ 2 := by positivity
    set g : ℝ → ℝ := fun x => W (x / w ^ 2)
    have hgD : ∀ x, HasDerivAt g (W' (x / w ^ 2) / w ^ 2) x := fun x => by
      have := (hD.hasDeriv (x / w ^ 2)).comp x ((hasDerivAt_id x).div_const (w ^ 2))
      simpa [g, Function.comp_def, div_eq_mul_inv, mul_comm] using this
    have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => (hgD x).continuousAt
    -- signs at the ends: `(−1)^k g(l) > 0 > (−1)^k g(r)`
    have hend : ∀ x : ℝ, x ≤ 0 → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
        σ * Real.sin (airyTheta x) = Real.sin windowTheta → 0 < σ * g x := by
      intro x hx σ hσ hs
      have hζ : x / w ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx hw2pos.le
      have h1 := hK1 ν C hν W W' hD (x / w ^ 2) hζ
      rw [show w ^ 2 * (x / w ^ 2) = x by field_simp] at h1
      have hM := airyM_pos x
      have hAi : σ * Airy.Ai x = airyM x * Real.sin windowTheta := by
        rw [dlmf_9_8_1, ← hs]; ring
      have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
      have h2 : σ * (Airy.Ai x * sumA unifAc ν 3 (x / w ^ 2)) ≥
          airyM x * Real.sin windowTheta * (1 / 2) := by
        rw [← mul_assoc, hAi]
        exact mul_le_mul_of_nonneg_left (hSA _) (mul_nonneg hM.le (le_trans (by positivity) hsin))
      have h3 : |σ * (g x - Airy.Ai x * sumA unifAc ν 3 (x / w ^ 2))| ≤ E1 / ν * airyM x := by
        rw [abs_mul, hσ1, one_mul]; exact h1
      have h4 : E1 / ν * airyM x < windowTheta / π * airyM x := mul_lt_mul_of_pos_right hE1ν hM
      have h5 : windowTheta / π * airyM x ≤ airyM x * Real.sin windowTheta * (1 / 2) := by
        have : windowTheta / π ≤ Real.sin windowTheta * (1 / 2) := by
          have : windowTheta / π = 2 / π * windowTheta * (1 / 2) := by ring
          rw [this]; linarith
        nlinarith
      have h6 := (abs_le.1 h3).1
      have e : σ * g x = σ * (Airy.Ai x * sumA unifAc ν 3 (x / w ^ 2)) +
          σ * (g x - Airy.Ai x * sumA unifAc ν 3 (x / w ^ 2)) := by ring
      rw [e]; linarith
    have hσk : ((-1 : ℝ) ^ k = 1 ∨ (-1 : ℝ) ^ k = -1) := by
      rcases neg_one_pow_eq_or ℝ k with h | h <;> simp [h]
    have hgl : 0 < (-1) ^ k * g l := hend l hL0 _ hσk (by
      rw [hLθ, Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
      rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> ring)
    have hgr : 0 < (-(-1) ^ k) * g r := hend r hR0 _ (by rcases hσk with h | h <;> simp [h]) (by
      rw [hRθ, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
      rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> ring)
    -- the derivative does not vanish in the window
    have hderiv : ∀ x ∈ Icc l r, W' (x / w ^ 2) ≠ 0 := by
      intro x hx
      have hx0 : x ≤ 0 := hx.2.trans hR0
      have hζ : x / w ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx0 hw2pos.le
      have h1 := hK2 ν C hν W W' hD (x / w ^ 2) hζ
      rw [show w ^ 2 * (x / w ^ 2) = x by field_simp] at h1
      have hM := airyM_pos x
      have h2 := window_airyAiD hx0 ((mem_win_iff hk x).1 hx)
      have h3 : E2 / airyM x ≤ w ^ 2 / (4 * π * airyM x) := by
        rw [div_le_div_iff₀ hM (by positivity)]
        nlinarith
      have h4 : w ^ 2 / (2 * π * airyM x) ≤ w ^ 2 * |Airy.AiD x| := by
        rw [div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ w ^ 2 * (2 * π))
        calc w ^ 2 = w ^ 2 * (2 * π) * (1 / (2 * π)) := by field_simp
          _ ≤ w ^ 2 * (2 * π) * (|Airy.AiD x| * airyM x) := this
          _ = w ^ 2 * |Airy.AiD x| * (2 * π * airyM x) := by ring
      intro h0
      rw [h0, zero_sub, abs_neg, abs_mul, abs_of_pos hw2pos] at h1
      have h5 : w ^ 2 / (4 * π * airyM x) < w ^ 2 / (2 * π * airyM x) := by
        apply div_lt_div_of_pos_left hw2pos (by positivity); nlinarith
      linarith
    -- existence (IVT) and uniqueness (Rolle)
    have hf : ContinuousOn (fun x => (-1 : ℝ) ^ k * g x) (Icc l r) :=
      (continuous_const.mul hgc).continuousOn
    have hgr' : (-1 : ℝ) ^ k * g r < 0 := by rw [neg_mul] at hgr; linarith
    obtain ⟨x₀, hx₀, hgx₀⟩ := intermediate_value_Icc' hlr hf
      (show (0 : ℝ) ∈ Icc ((-1) ^ k * g r) ((-1) ^ k * g l) from ⟨hgr'.le, hgl.le⟩)
    have hg0 : g x₀ = 0 := by
      rcases hσk with h | h <;> rw [h] at hgx₀ <;> linarith
    refine ⟨x₀ / w ^ 2, ⟨by rw [show w ^ 2 * (x₀ / w ^ 2) = x₀ by field_simp]; exact hx₀, hg0⟩, ?_⟩
    rintro ζ ⟨hζw, hWζ⟩
    set x₁ := w ^ 2 * ζ
    have hζe : ζ = x₁ / w ^ 2 := by simp only [x₁]; field_simp
    have hg1 : g x₁ = 0 := by simp only [g]; rw [← hζe]; exact hWζ
    by_contra hne
    have hx01 : x₁ ≠ x₀ := fun h => hne (by rw [hζe, h])
    rcases lt_or_gt_of_ne hx01 with h | h
    · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope g (fun x => W' (x / w ^ 2) / w ^ 2) h
        hgc.continuousOn fun x _ => hgD x
      rw [hg1, hg0, sub_self, zero_div, div_eq_zero_iff] at hcd
      rcases hcd with hcd | hcd
      · exact hderiv c ⟨hζw.1.trans hc.1.le, hc.2.le.trans hx₀.2⟩ hcd
      · exact hw2pos.ne' hcd
    · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope g (fun x => W' (x / w ^ 2) / w ^ 2) h
        hgc.continuousOn fun x _ => hgD x
      rw [hg1, hg0, sub_self, zero_div, div_eq_zero_iff] at hcd
      rcases hcd with hcd | hcd
      · exact hderiv c ⟨hx₀.1.trans hc.1.le, hc.2.le.trans hζw.2⟩ hcd
      · exact hw2pos.ne' hcd

/-! ### Comparability near `a ≤ −1` and second-order steps for `Ai` -/

theorem near_one_sub {a y : ℝ} (ha : a ≤ -1) (hy : |y - a| ≤ 1) :
    (1 - a) / 2 ≤ 1 - y ∧ 1 - y ≤ 2 * (1 - a) := by
  have := abs_le.1 hy
  constructor <;> linarith

theorem airyM_sq_near : ∃ K : ℝ, 0 ≤ K ∧ ∀ a y : ℝ, a ≤ -1 → |y - a| ≤ 1 →
    airyM y ^ 2 * √(1 - a) ≤ K := by
  obtain ⟨CM, hCM⟩ := airyM_sq_scale_upper
  refine ⟨√2 * |CM|, by positivity, fun a y ha hy => ?_⟩
  obtain ⟨h1, -⟩ := near_one_sub ha hy
  have hy0 : y ≤ 0 := by linarith [(abs_le.1 hy).2]
  have hs : √(1 - a) ≤ √2 * √(1 - y) := by
    rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
  calc airyM y ^ 2 * √(1 - a) ≤ airyM y ^ 2 * (√2 * √(1 - y)) :=
        mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = √2 * (airyM y ^ 2 * √(1 - y)) := by ring
    _ ≤ √2 * |CM| := mul_le_mul_of_nonneg_left ((hCM y hy0).trans (le_abs_self _))
        (Real.sqrt_nonneg _)

theorem airyN_sq_near : ∃ K : ℝ, 0 ≤ K ∧ ∀ a y : ℝ, a ≤ -1 → |y - a| ≤ 1 →
    airyN y ^ 2 ≤ K * √(1 - a) := by
  obtain ⟨CN, hCN⟩ := airyN_sq_scale_upper
  refine ⟨√2 * |CN|, by positivity, fun a y ha hy => ?_⟩
  obtain ⟨-, h2⟩ := near_one_sub ha hy
  have hy0 : y ≤ 0 := by linarith [(abs_le.1 hy).2]
  have hs : √(1 - y) ≤ √2 * √(1 - a) := by
    rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
  calc airyN y ^ 2 ≤ CN * √(1 - y) := hCN y hy0
    _ ≤ |CN| * √(1 - y) := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)
    _ ≤ |CN| * (√2 * √(1 - a)) := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    _ = √2 * |CN| * √(1 - a) := by ring

/-- `|Ai′(y) − Ai′(a)| ≤ |y − a|²·sup|t|·sup N` near a zero `a` of `Ai`, and
`|Ai(y) − Ai′(a)(y − a)| ≤ |y − a|³·sup|t|·sup N`. -/
theorem airy_second_order {a y Y Nb : ℝ} (ha : Airy.Ai a = 0)
    (hY : ∀ t ∈ uIcc a y, |t| ≤ Y) (hN : ∀ t ∈ uIcc a y, airyN t ≤ Nb) :
    |Airy.AiD y - Airy.AiD a| ≤ |y - a| ^ 2 * (Y * Nb) ∧
      |Airy.Ai y - Airy.AiD a * (y - a)| ≤ |y - a| ^ 3 * (Y * Nb) := by
  have hY0 : 0 ≤ Y := (abs_nonneg _).trans (hY a left_mem_uIcc)
  have hNb0 : 0 ≤ Nb := (airyN_pos a).le.trans (hN a left_mem_uIcc)
  have hconv : Convex ℝ (uIcc a y) := convex_uIcc a y
  -- `|Ai(t)| ≤ |t − a| Nb` on the segment
  have hAi : ∀ t ∈ uIcc a y, |Airy.Ai t| ≤ |t - a| * Nb := by
    intro t ht
    have hsub : uIcc a t ⊆ uIcc a y := uIcc_subset_uIcc left_mem_uIcc ht
    have := (convex_uIcc a t).norm_image_sub_le_of_norm_hasDerivWithin_le (f := Airy.Ai)
      (f' := Airy.AiD) (C := Nb) (fun s _ => (Airy.hasDerivAt_Ai s).hasDerivWithinAt)
      (fun s hs => (Real.norm_eq_abs _).trans_le ((airyN_envelope s).1.trans (hN s (hsub hs))))
      left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ha, sub_zero] at this
    linarith [this]
  have hdist : ∀ t ∈ uIcc a y, |t - a| ≤ |y - a| := fun t ht => abs_sub_left_of_mem_uIcc ht
  -- `|Ai′(t) − Ai′(a)| ≤ |y − a|² Y Nb`, via `(Ai′)′ = tAi`
  have hD : ∀ t ∈ uIcc a y, |Airy.AiD t - Airy.AiD a| ≤ |y - a| ^ 2 * (Y * Nb) := by
    intro t ht
    have hsub : uIcc a t ⊆ uIcc a y := uIcc_subset_uIcc left_mem_uIcc ht
    have := (convex_uIcc a t).norm_image_sub_le_of_norm_hasDerivWithin_le (f := Airy.AiD)
      (f' := fun s => s * Airy.Ai s) (C := Y * (|y - a| * Nb))
      (fun s _ => (Airy.hasDerivAt_AiD s).hasDerivWithinAt)
      (fun s hs => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hY s (hsub hs)) ((hAi s (hsub hs)).trans
          (mul_le_mul_of_nonneg_right (hdist s (hsub hs)) hNb0)) (abs_nonneg _) hY0)
      left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    calc |Airy.AiD t - Airy.AiD a| ≤ Y * (|y - a| * Nb) * |t - a| := this
      _ ≤ Y * (|y - a| * Nb) * |y - a| :=
          mul_le_mul_of_nonneg_left (hdist t ht) (by positivity)
      _ = |y - a| ^ 2 * (Y * Nb) := by ring
  refine ⟨hD y right_mem_uIcc, ?_⟩
  have := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => Airy.Ai t - Airy.AiD a * (t - a)) (f' := fun t => Airy.AiD t - Airy.AiD a)
    (C := |y - a| ^ 2 * (Y * Nb))
    (fun s _ => by
      have h := (Airy.hasDerivAt_Ai s).fun_sub
        (((hasDerivAt_id s).sub_const a).const_mul (Airy.AiD a))
      exact (h.congr_deriv (by simp)).hasDerivWithinAt)
    (fun s hs => (Real.norm_eq_abs _).trans_le (hD s hs)) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ha] at this
  simp only [sub_self, mul_zero, sub_zero] at this
  calc _ ≤ _ := this
    _ = |y - a| ^ 3 * (Y * Nb) := by ring

/-! ### Locating the zero in the `k`-th window -/

theorem airyAi_airyZeroA {k : ℕ} (hk : 1 ≤ k) : Airy.Ai (airyZeroA k) = 0 :=
  (airyAi_eq_zero_iff _).2 ⟨k, hk, rfl⟩

/-- `|θ(y) − θ(a)| ≤ |y − a|√(2(1 − a))/(πc)` for `|y − a| ≤ 1`, `a ≤ −1`. -/
theorem airyTheta_lip_near {cM : ℝ} (hcM : 0 < cM) (hM : ∀ x ≤ 0, cM ≤ airyM x ^ 2 * √(1 - x))
    {a y : ℝ} (ha : a ≤ -1) (hy : |y - a| ≤ 1) :
    |airyTheta y - airyTheta a| ≤ |y - a| * (√(2 * (1 - a)) / (π * cM)) := by
  have hconv : Convex ℝ (uIcc a y) := convex_uIcc a y
  have := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := airyTheta)
    (f' := fun t => -1 / (π * airyM t ^ 2)) (C := √(2 * (1 - a)) / (π * cM))
    (fun t _ => (hasDerivAt_airyTheta t).hasDerivWithinAt)
    (fun t ht => by
      have htd : |t - a| ≤ 1 := (abs_sub_left_of_mem_uIcc ht).trans hy
      obtain ⟨h1, h2⟩ := near_one_sub ha htd
      have ht0 : t ≤ 0 := by linarith [(abs_le.1 htd).2]
      have hMt := airyM_pos t
      have hp := Real.pi_pos
      have hst : √(1 - t) ≤ √(2 * (1 - a)) := Real.sqrt_le_sqrt h2
      have hinv : 1 / airyM t ^ 2 ≤ √(1 - t) / cM := by
        rw [div_le_div_iff₀ (by positivity) hcM]; linarith [hM t ht0]
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
      calc 1 / (π * airyM t ^ 2) = 1 / π * (1 / airyM t ^ 2) := by field_simp
        _ ≤ 1 / π * (√(1 - t) / cM) := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ ≤ 1 / π * (√(2 * (1 - a)) / cM) := by gcongr
        _ = √(2 * (1 - a)) / (π * cM) := by field_simp)
    left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_comm] at this
  exact this

/-- **In a window, `|W′(x/w²)| ≥ w²/(4πM(x))`** once `w² ≥ 4π(K + L|C|)`. -/
theorem UnifJData.deriv_lower {K L : ℝ}
    (hK : ∀ ν C : ℝ, 1 ≤ ν → ∀ W W' : ℝ → ℝ, UnifJData ν C W W' → ∀ ζ ≤ 0,
      |W' ζ - (ν ^ (1 / 3 : ℝ)) ^ 2 * Airy.AiD ((ν ^ (1 / 3 : ℝ)) ^ 2 * ζ)| ≤
        (K + L * |C|) / airyM ((ν ^ (1 / 3 : ℝ)) ^ 2 * ζ))
    {ν C : ℝ} (hν : 1 ≤ ν) {W W' : ℝ → ℝ} (hD : UnifJData ν C W W')
    (hw2 : 4 * π * (K + L * |C|) ≤ (ν ^ (1 / 3 : ℝ)) ^ 2) {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Icc (winL k) (winR k)) :
    (ν ^ (1 / 3 : ℝ)) ^ 2 / (4 * π * airyM x) ≤ |W' (x / (ν ^ (1 / 3 : ℝ)) ^ 2)| := by
  set w := ν ^ (1 / 3 : ℝ)
  have hw : 1 ≤ w := one_le_rpow_third hν
  have hw2pos : 0 < w ^ 2 := by positivity
  have hp := Real.pi_pos
  have hx0 : x ≤ 0 := hx.2.trans (winR_spec hk).1
  have hζ : x / w ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx0 hw2pos.le
  have h1 := hK ν C hν W W' hD (x / w ^ 2) hζ
  rw [show w ^ 2 * (x / w ^ 2) = x by field_simp] at h1
  have hM := airyM_pos x
  have h2 := window_airyAiD hx0 ((mem_win_iff hk x).1 hx)
  have hE : 0 ≤ K + L * |C| := by
    have := (abs_nonneg _).trans h1
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 hM))
  have h3 : (K + L * |C|) / airyM x ≤ w ^ 2 / (4 * π * airyM x) := by
    rw [div_le_div_iff₀ hM (by positivity)]
    nlinarith
  have h4 : w ^ 2 / (2 * π * airyM x) ≤ w ^ 2 * |Airy.AiD x| := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ w ^ 2 * (2 * π))
    calc w ^ 2 = w ^ 2 * (2 * π) * (1 / (2 * π)) := by field_simp
      _ ≤ w ^ 2 * (2 * π) * (|Airy.AiD x| * airyM x) := this
      _ = w ^ 2 * |Airy.AiD x| * (2 * π * airyM x) := by ring
  have h5 : w ^ 2 / (4 * π * airyM x) = w ^ 2 / (2 * π * airyM x) - w ^ 2 / (4 * π * airyM x) := by
    field_simp; ring
  have h6 := abs_sub_abs_le_abs_sub (w ^ 2 * Airy.AiD x) (W' (x / w ^ 2))
  rw [abs_mul, abs_of_pos hw2pos, abs_sub_comm] at h6
  linarith

set_option maxHeartbeats 4000000 in
/-- **The zero in the `k`-th window**: `x* = a_k − B₀(ζ_k)ν^{−4/3} + O(ν^{−10/3}(1 − ζ_k)^{−1/2})`,
`ζ_k = ν^{−2/3}a_k`, uniformly in `k`. -/
theorem UnifJData.locate (C : ℝ) : ∃ ν₂ K : ℝ, 1 ≤ ν₂ ∧ 0 ≤ K ∧ ∀ ν ≥ ν₂, ∀ W W' : ℝ → ℝ,
    UnifJData ν C W W' → ∀ k : ℕ, 1 ≤ k → ∀ ζ,
      (ν ^ (1 / 3 : ℝ)) ^ 2 * ζ ∈ Icc (winL k) (winR k) → W ζ = 0 →
      |(ν ^ (1 / 3 : ℝ)) ^ 2 * ζ - (airyZeroA k -
          unifBc 0 (airyZeroA k / (ν ^ (1 / 3 : ℝ)) ^ 2) / (ν ^ (1 / 3 : ℝ)) ^ 4)| *
        ((ν ^ (1 / 3 : ℝ)) ^ 10 * √(1 - airyZeroA k / (ν ^ (1 / 3 : ℝ)) ^ 2)) ≤ K := by
  obtain ⟨K2, L2, hK20, hL20, hK2⟩ := UnifJData.approx_AiD
  obtain ⟨cA, hcA0, hcA⟩ := sumA_sub_one
  obtain ⟨cB, hcB0, hcB⟩ := sumB_scale
  obtain ⟨cB0, hcB0'⟩ := unifBc_decay 0
  obtain ⟨cB1, hcB1⟩ := unifBc_decay 1
  obtain ⟨LB, hLB⟩ := deriv_unifBc_bound 0
  obtain ⟨KMs, hKMs0, hKMs⟩ := airyM_sq_near
  obtain ⟨KNs, hKNs0, hKNs⟩ := airyN_sq_near
  obtain ⟨cM, hcM, hM⟩ := airyM_sq_scale_lower
  have hϑ := windowTheta_pos
  have hp := Real.pi_pos
  set E2 := K2 + L2 * |C|
  have hE2 : 0 ≤ E2 := by positivity
  set b0 := |cB0|
  set b1 := |cB1|
  set lb := |LB|
  set KPN := √(KMs * KNs)
  set T := max 1 (max (4 * π * E2) (max (2 * b0) (max (√2 * b0 / (π * cM * windowTheta)) cA)))
  have hT1 : 1 ≤ T := le_max_left _ _
  refine ⟨T ^ 3, 4 * π * (KPN * (4 * b0 ^ 3 + b0 * cA + 2 * √2 * b0 ^ 2 * cB + lb * b0 +
      √2 * b1) + √2 * |C| * KMs), one_le_pow₀ hT1, by positivity,
    fun ν hν W W' hD k hk ζ hζw hWζ => ?_⟩
  have hν1 : 1 ≤ ν := (one_le_pow₀ hT1).trans hν
  have hν0 : 0 < ν := by linarith
  set w := ν ^ (1 / 3 : ℝ) with hwdef
  have hw : 1 ≤ w := one_le_rpow_third hν1
  have hw3 : w ^ 3 = ν := rpow_third_pow_three hν0.le
  have hwT : T ≤ w := by
    by_contra hc; push Not at hc
    have := pow_lt_pow_left₀ hc (by linarith) (by norm_num : (3 : ℕ) ≠ 0)
    linarith
  have hw0 : 0 < w := by linarith
  have hwge : ∀ n : ℕ, 1 ≤ n → T ≤ w ^ n := fun n hn =>
    hwT.trans (le_self_pow₀ hw (by omega))
  have hw2 : 4 * π * E2 ≤ w ^ 2 :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (hwge 2 (by norm_num))
  -- the zero and the candidate
  set x := w ^ 2 * ζ with hxdef
  set a := airyZeroA k
  have ha0 : Airy.Ai a = 0 := airyAi_airyZeroA hk
  have haw := airyZeroA_mem_win hk
  have ha1 : a < -1 := (win_sub hk haw).1
  have hxa : |x - a| ≤ windowTheta := (win_sub hk hζw).2
  set ζk := a / w ^ 2
  have hζk : ζk ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  set sk := √(1 - ζk)
  have hsk : 1 ≤ sk := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 - ζk by linarith); rwa [Real.sqrt_one] at this
  have ha_sk : sk ^ 2 ≤ 1 - a := by
    rw [Real.sq_sqrt (by linarith)]
    have : a = w ^ 2 * ζk := by simp only [ζk]; field_simp
    rw [this]; nlinarith [mul_le_mul_of_nonpos_left (show 1 ≤ w ^ 2 by nlinarith) hζk]
  have ha_sk' : 1 - a ≤ w ^ 2 * sk ^ 2 := by
    rw [Real.sq_sqrt (by linarith)]
    have : a = w ^ 2 * ζk := by simp only [ζk]; field_simp
    rw [this]; nlinarith
  have hsa : sk ≤ √(1 - a) := by
    rw [show sk = √(sk ^ 2) from (Real.sqrt_sq (by linarith)).symm]; exact Real.sqrt_le_sqrt ha_sk
  set τ := -(unifBc 0 ζk / w ^ 4) with hτdef
  have hτb : |τ| * (w ^ 4 * sk) ≤ b0 := by
    have := hcB0' ζk hζk
    rw [hτdef, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < w ^ 4)]
    calc |unifBc 0 ζk| / w ^ 4 * (w ^ 4 * sk) = |unifBc 0 ζk| * sk := by field_simp
      _ ≤ b0 := this.trans (le_abs_self _)
  have hτ : |τ| ≤ b0 / (w ^ 4 * sk) := by
    rw [le_div_iff₀ (by positivity)]; exact hτb
  have hτ2 : |τ| ≤ 1 / 2 := by
    have h1 : b0 / (w ^ 4 * sk) ≤ b0 / w ^ 4 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (le_mul_of_one_le_right (by positivity) hsk)
    have h2 : 2 * b0 ≤ w ^ 4 := (((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (hwge 4 (by norm_num))
    have h3 : b0 / w ^ 4 ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  set X := a + τ with hXdef
  have hXa : |X - a| ≤ 1 / 2 := by rw [hXdef, add_sub_cancel_left]; exact hτ2
  -- `X` is in the window
  have hXw : X ∈ Icc (winL k) (winR k) := by
    rw [mem_win_iff hk, ← (airyZeroA_spec hk).2]
    have h1 := airyTheta_lip_near hcM hM ha1.le (hXa.trans (by norm_num))
    refine h1.trans ?_
    have h2 : √(2 * (1 - a)) ≤ √2 * (w * sk) := by
      rw [← Real.sqrt_sq (show 0 ≤ w * sk by positivity), ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have h3 : √2 * b0 / (π * cM * windowTheta) ≤ w ^ 3 := (((le_max_left _ _).trans
      (le_max_right _ _)).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
      (hwge 3 (by norm_num))
    rw [hXdef, add_sub_cancel_left]
    calc |τ| * (√(2 * (1 - a)) / (π * cM)) ≤ b0 / (w ^ 4 * sk) * (√2 * (w * sk) / (π * cM)) := by
          gcongr
      _ = √2 * b0 / (π * cM) / w ^ 3 := by field_simp
      _ ≤ windowTheta := by
          rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
          rw [div_le_iff₀ (by positivity)] at h3
          linarith
  -- target is `|x − X|`
  have htarget : x - (a - unifBc 0 ζk / w ^ 4) = x - X := by rw [hXdef, hτdef]; ring
  rw [htarget]
  have hK0 : 0 ≤ 4 * π * (KPN * (4 * b0 ^ 3 + b0 * cA + 2 * √2 * b0 ^ 2 * cB + lb * b0 +
      √2 * b1) + √2 * |C| * KMs) := by positivity
  rcases eq_or_ne x X with hxX | hxX
  · rw [hxX, sub_self, abs_zero, zero_mul]; exact hK0
  -- the mean value step
  have hw2pos : 0 < w ^ 2 := by positivity
  set g : ℝ → ℝ := fun t => W (t / w ^ 2)
  have hgD : ∀ t, HasDerivAt g (W' (t / w ^ 2) / w ^ 2) t := fun t => by
    have := (hD.hasDeriv (t / w ^ 2)).comp t ((hasDerivAt_id t).div_const (w ^ 2))
    simpa [g, Function.comp_def, div_eq_mul_inv, mul_comm] using this
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hgD t).continuousAt
  have hgx : g x = 0 := by simp only [g, hxdef]; rw [show w ^ 2 * ζ / w ^ 2 = ζ by field_simp]; exact hWζ
  obtain ⟨ξ, hξw, hslope⟩ : ∃ ξ ∈ Icc (winL k) (winR k),
      W' (ξ / w ^ 2) / w ^ 2 * (x - X) = g x - g X := by
    rcases lt_or_gt_of_ne hxX with h | h
    · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope g _ h hgc.continuousOn fun t _ => hgD t
      refine ⟨c, ⟨hζw.1.trans hc.1.le, hc.2.le.trans hXw.2⟩, ?_⟩
      rw [hcd]; field_simp [sub_ne_zero.2 (ne_of_lt h).symm]; ring
    · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope g _ h hgc.continuousOn fun t _ => hgD t
      refine ⟨c, ⟨hXw.1.trans hc.1.le, hc.2.le.trans hζw.2⟩, ?_⟩
      rw [hcd]; field_simp [sub_ne_zero.2 (ne_of_lt h).symm]
  have hξa : |ξ - a| ≤ 1 := (win_sub hk hξw).2.trans (windowTheta_le_pi_six.trans (by
    linarith [Real.pi_lt_four]))
  set P := airyM ξ
  have hP : 0 < P := airyM_pos ξ
  have hlow := UnifJData.deriv_lower hK2 hν1 hD hw2 hk hξw
  -- `|x − X| ≤ 4πP|g(X)|`
  have hDle : |x - X| ≤ 4 * π * P * |g X| := by
    rw [hgx, zero_sub] at hslope
    have h1 : |W' (ξ / w ^ 2)| / w ^ 2 * |x - X| = |g X| := by
      have := congrArg abs hslope
      rw [abs_neg, abs_mul, abs_div, abs_of_pos hw2pos] at this
      exact this
    have h2 : 1 / (4 * π * P) ≤ |W' (ξ / w ^ 2)| / w ^ 2 := by
      rw [le_div_iff₀ hw2pos]; calc 1 / (4 * π * P) * w ^ 2 = w ^ 2 / (4 * π * P) := by ring
        _ ≤ _ := hlow
    have h3 : 1 / (4 * π * P) * |x - X| ≤ |g X| := by
      rw [← h1]; exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at h3
    linarith
  -- bound `|g(X)|`
  set ζX := X / w ^ 2 with hζXdef
  have hX0 : X ≤ 0 := by linarith [(abs_le.1 hXa).2]
  have hζX : ζX ≤ 0 := div_nonpos_of_nonpos_of_nonneg hX0 hw2pos.le
  have hζXk : |ζX - ζk| ≤ 1 / 2 := by
    have : ζX - ζk = τ / w ^ 2 := by simp only [ζX, ζk, hXdef]; field_simp; ring
    rw [this, abs_div, abs_of_pos hw2pos, div_le_iff₀ hw2pos]
    nlinarith
  have hsX : sk ≤ √2 * √(1 - ζX) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith [(abs_le.1 hζXk).1, (abs_le.1 hζXk).2, hζk])
  have hν43 : ν ^ (4 / 3 : ℝ) = w ^ 4 := rpow_four_thirds_eq hν0.le
  have hν2w : ν ^ 2 = w ^ 6 := by rw [← hw3]; ring
  have hν5w : ν ^ (2 * 3 - 1) = w ^ 15 := by rw [← hw3]; ring
  -- the expansion at `X`
  have happ := hD.approx ζX
  rw [rpow_two_thirds_eq hν0.le, show w ^ 2 * ζX = X by simp only [ζX]; field_simp, hν5w] at happ
  have he : |C| / w ^ 15 * eAi X ≤ √2 * |C| * airyM X / w ^ 15 := by
    have := eAi_le_sqrt_two_mul_airyM X
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
    calc |C| * eAi X ≤ |C| * (√2 * airyM X) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = √2 * |C| * airyM X := by ring
  have hem : |W ζX - (Airy.Ai X * sumA unifAc ν 3 ζX + Airy.AiD X * sumB unifBc ν 3 ζX)| ≤
      √2 * |C| * airyM X / w ^ 15 :=
    happ.trans ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self _)
      (by positivity)) (eAi_pos X).le).trans he)
  -- coefficients
  have hSA1 : |sumA unifAc ν 3 ζX - 1| ≤ cA / w ^ 6 := by rw [← hν2w]; exact hcA ν hν1 ζX
  have hcAw : cA ≤ w ^ 6 := ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))).trans (hwge 6 (by norm_num))
  have hSA2 : |sumA unifAc ν 3 ζX| ≤ 2 := by
    have : cA / w ^ 6 ≤ 1 := (div_le_one (by positivity)).2 hcAw
    have := abs_sub_abs_le_abs_sub (sumA unifAc ν 3 ζX) 1
    rw [abs_one] at this; linarith
  have hSBs : |sumB unifBc ν 3 ζX| * (w ^ 4 * sk) ≤ √2 * cB := by
    have h1 := hcB ν hν1 ζX hζX
    rw [hν43, le_div_iff₀ (by positivity)] at h1
    calc |sumB unifBc ν 3 ζX| * (w ^ 4 * sk) ≤ |sumB unifBc ν 3 ζX| * (w ^ 4 * (√2 * √(1 - ζX))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsX (by positivity)) (abs_nonneg _)
      _ = √2 * (|sumB unifBc ν 3 ζX| * √(1 - ζX) * w ^ 4) := by ring
      _ ≤ √2 * cB := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
  have hB1s : |unifBc 1 ζX| * sk ≤ √2 * b1 := by
    have h1 := hcB1 ζX hζX
    calc |unifBc 1 ζX| * sk ≤ |unifBc 1 ζX| * (√2 * √(1 - ζX)) :=
          mul_le_mul_of_nonneg_left hsX (abs_nonneg _)
      _ = √2 * (|unifBc 1 ζX| * √(1 - ζX)) := by ring
      _ ≤ √2 * b1 := mul_le_mul_of_nonneg_left (h1.trans (le_abs_self _)) (Real.sqrt_nonneg _)
  have hB0L : |unifBc 0 ζX - unifBc 0 ζk| ≤ lb * |τ| / w ^ 2 := by
    have hsub : uIcc ζk ζX ⊆ Iic 0 := fun t ht => by
      rcases le_total ζk ζX with h | h
      · rw [uIcc_of_le h] at ht; exact ht.2.trans hζX
      · rw [uIcc_of_ge h] at ht; exact ht.2.trans hζk
    have := (convex_uIcc ζk ζX).norm_image_sub_le_of_norm_hasDerivWithin_le (f := unifBc 0)
      (C := lb) (fun t _ => ((contDiff_unifBc 0).differentiable (by simp) t).hasDerivAt.hasDerivWithinAt)
      (fun t ht => (Real.norm_eq_abs _).trans_le ((hLB t (hsub ht)).trans (le_abs_self _)))
      left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    have e : ζX - ζk = τ / w ^ 2 := by simp only [ζX, ζk, hXdef]; field_simp; ring
    rw [e, abs_div, abs_of_pos hw2pos] at this
    calc _ ≤ _ := this
      _ = lb * |τ| / w ^ 2 := by ring
  -- Airy
  set Nb := √(KNs * √(1 - a))
  have hNb : ∀ t, |t - a| ≤ 1 → airyN t ≤ Nb := fun t ht => by
    rw [← Real.sqrt_sq (airyN_pos t).le]; exact Real.sqrt_le_sqrt (hKNs a t ha1.le ht)
  have hPN : P * Nb ≤ KPN := by
    rw [show P * Nb = √(P ^ 2 * (KNs * √(1 - a))) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hP.le]]
    refine Real.sqrt_le_sqrt ?_
    calc P ^ 2 * (KNs * √(1 - a)) = (P ^ 2 * √(1 - a)) * KNs := by ring
      _ ≤ KMs * KNs := mul_le_mul_of_nonneg_right (hKMs a ξ ha1.le hξa) hKNs0
  have hPX : P * airyM X * √(1 - a) ≤ KMs := by
    have h1 := hKMs a ξ ha1.le hξa
    have h2 := hKMs a X ha1.le (hXa.trans (by norm_num))
    have hs0 : 0 < √(1 - a) := Real.sqrt_pos.2 (by linarith)
    have : (P * airyM X * √(1 - a)) ^ 2 ≤ KMs ^ 2 := by
      calc (P * airyM X * √(1 - a)) ^ 2 = (P ^ 2 * √(1 - a)) * (airyM X ^ 2 * √(1 - a)) := by ring
        _ ≤ KMs * KMs := mul_le_mul h1 h2 (by positivity) hKMs0
        _ = KMs ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (by have := airyM_pos X; positivity) hKMs0
      (by norm_num : (2 : ℕ) ≠ 0)).1 this
  have hYb : ∀ t ∈ uIcc a X, |t| ≤ 2 * (1 - a) := fun t ht => by
    have htd : |t - a| ≤ 1 := (abs_sub_left_of_mem_uIcc ht).trans (hXa.trans (by norm_num))
    obtain ⟨-, h2⟩ := near_one_sub ha1.le htd
    have : t ≤ 0 := by linarith [(abs_le.1 htd).2]
    rw [abs_of_nonpos this]; linarith
  obtain ⟨hAD, hAi⟩ := airy_second_order (y := X) ha0 hYb fun t ht =>
    hNb t ((abs_sub_left_of_mem_uIcc ht).trans (hXa.trans (by norm_num)))
  rw [show X - a = τ by rw [hXdef]; ring] at hAD hAi
  have hAa : |Airy.AiD a| ≤ Nb := ((airyN_envelope a).1).trans (hNb a (by simp))
  have hY2 : 2 * (1 - a) ≤ 2 * (w ^ 2 * sk ^ 2) := by linarith
  -- the decomposition of `g(X)`
  have hSB3 := sumB_three unifBc ν ζX
  rw [hν43, hν2w] at hSB3
  have hdec : g X = (W ζX - (Airy.Ai X * sumA unifAc ν 3 ζX + Airy.AiD X * sumB unifBc ν 3 ζX)) +
      (Airy.Ai X - Airy.AiD a * τ) * sumA unifAc ν 3 ζX +
      Airy.AiD a * τ * (sumA unifAc ν 3 ζX - 1) +
      (Airy.AiD X - Airy.AiD a) * sumB unifBc ν 3 ζX +
      Airy.AiD a * ((unifBc 0 ζX - unifBc 0 ζk) / w ^ 4 + unifBc 1 ζX / (w ^ 6 * w ^ 4)) := by
    simp only [g]
    rw [hSB3, hτdef]; ring
  set SA := sumA unifAc ν 3 ζX
  set SB := sumB unifBc ν 3 ζX
  set Y := 2 * (1 - a)
  have hNb0 : 0 ≤ Nb := Real.sqrt_nonneg _
  have hY0 : 0 ≤ Y := by simp only [Y]; linarith
  set T0 := √2 * |C| * airyM X / w ^ 15
  set T1 := |τ| ^ 3 * (Y * Nb) * 2
  set T2 := Nb * (|τ| * (cA / w ^ 6))
  set T3 := |τ| ^ 2 * (Y * Nb) * |SB|
  set T4 := Nb * (lb * |τ| / w ^ 2 / w ^ 4 + |unifBc 1 ζX| / (w ^ 6 * w ^ 4))
  have hg : |g X| ≤ T0 + T1 + T2 + T3 + T4 := by
    rw [hdec]
    have a1 : |(Airy.Ai X - Airy.AiD a * τ) * SA| ≤ T1 := by
      rw [abs_mul]; exact mul_le_mul hAi hSA2 (abs_nonneg _) (by positivity)
    have a2 : |Airy.AiD a * τ * (SA - 1)| ≤ T2 := by
      rw [abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul hAa (mul_le_mul_of_nonneg_left hSA1 (abs_nonneg _)) (by positivity) hNb0
    have a3 : |(Airy.AiD X - Airy.AiD a) * SB| ≤ T3 := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hAD (abs_nonneg _)
    have a4 : |Airy.AiD a * ((unifBc 0 ζX - unifBc 0 ζk) / w ^ 4 + unifBc 1 ζX / (w ^ 6 * w ^ 4))| ≤
        T4 := by
      rw [abs_mul]
      refine mul_le_mul hAa ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _) hNb0
      · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < w ^ 4)]
        exact div_le_div_of_nonneg_right hB0L (by positivity)
      · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < w ^ 6 * w ^ 4)]
    linarith only [abs_add_le (W ζX - (Airy.Ai X * SA + Airy.AiD X * SB) +
        (Airy.Ai X - Airy.AiD a * τ) * SA + Airy.AiD a * τ * (SA - 1) +
        (Airy.AiD X - Airy.AiD a) * SB)
        (Airy.AiD a * ((unifBc 0 ζX - unifBc 0 ζk) / w ^ 4 + unifBc 1 ζX / (w ^ 6 * w ^ 4))),
      abs_add_le (W ζX - (Airy.Ai X * SA + Airy.AiD X * SB) +
        (Airy.Ai X - Airy.AiD a * τ) * SA + Airy.AiD a * τ * (SA - 1))
        ((Airy.AiD X - Airy.AiD a) * SB),
      abs_add_le (W ζX - (Airy.Ai X * SA + Airy.AiD X * SB) +
        (Airy.Ai X - Airy.AiD a * τ) * SA) (Airy.AiD a * τ * (SA - 1)),
      abs_add_le (W ζX - (Airy.Ai X * SA + Airy.AiD X * SB)) ((Airy.Ai X - Airy.AiD a * τ) * SA),
      hem, a1, a2, a3, a4]
  -- scaled bounds
  set u := |τ| * (w ^ 4 * sk)
  have hu0 : 0 ≤ u := by positivity
  have hsk0 : 0 < sk := by linarith
  have hw10 : 0 < w ^ 10 := by positivity
  have hYw : Y ≤ 2 * (w ^ 2 * sk ^ 2) := hY2
  have E0 : P * T0 * (w ^ 10 * sk) ≤ √2 * |C| * KMs := by
    have h1 : P * airyM X * sk ≤ KMs :=
      (mul_le_mul_of_nonneg_left hsa (by have := airyM_pos X; positivity)).trans hPX
    have e : P * T0 * (w ^ 10 * sk) = √2 * |C| * (P * airyM X * sk) / w ^ 5 := by
      simp only [T0]; field_simp
    rw [e, div_le_iff₀ (by positivity)]
    calc √2 * |C| * (P * airyM X * sk) ≤ √2 * |C| * KMs := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ √2 * |C| * KMs * w ^ 5 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hw)
  have E1 : P * T1 * (w ^ 10 * sk) ≤ KPN * (4 * b0 ^ 3) := by
    have e : P * T1 * (w ^ 10 * sk) = 2 * (P * Nb) * Y * |τ| ^ 3 * w ^ 10 * sk := by
      simp only [T1]; ring
    have h1 : 2 * (P * Nb) * Y * |τ| ^ 3 * w ^ 10 * sk ≤ 2 * KPN * (2 * (w ^ 2 * sk ^ 2)) *
        |τ| ^ 3 * w ^ 10 * sk := by gcongr
    have e2 : 2 * KPN * (2 * (w ^ 2 * sk ^ 2)) * |τ| ^ 3 * w ^ 10 * sk = KPN * 4 * u ^ 3 := by
      simp only [u]; ring
    have h2 : u ^ 3 ≤ b0 ^ 3 := pow_le_pow_left₀ hu0 hτb 3
    rw [e]; linarith only [h1, e2, mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ KPN * 4)]
  have E2 : P * T2 * (w ^ 10 * sk) ≤ KPN * (b0 * cA) := by
    have e : P * T2 * (w ^ 10 * sk) = (P * Nb) * cA * u := by
      simp only [T2, u]; field_simp
    rw [e]
    calc P * Nb * cA * u ≤ KPN * cA * b0 := mul_le_mul (mul_le_mul_of_nonneg_right hPN hcA0) hτb hu0
          (by positivity)
      _ = KPN * (b0 * cA) := by ring
  have E3 : P * T3 * (w ^ 10 * sk) ≤ KPN * (2 * √2 * b0 ^ 2 * cB) := by
    have e : P * T3 * (w ^ 10 * sk) =
        (P * Nb) * Y * |τ| ^ 2 * |SB| * w ^ 10 * sk := by simp only [T3]; ring
    have h1 : (P * Nb) * Y * |τ| ^ 2 * |SB| * w ^ 10 * sk ≤ KPN * (2 * (w ^ 2 * sk ^ 2)) *
        |τ| ^ 2 * |SB| * w ^ 10 * sk := by gcongr
    have e2 : KPN * (2 * (w ^ 2 * sk ^ 2)) * |τ| ^ 2 * |SB| * w ^ 10 * sk =
        2 * KPN * u ^ 2 * (|SB| * (w ^ 4 * sk)) := by simp only [u]; ring
    have h2 : u ^ 2 ≤ b0 ^ 2 := pow_le_pow_left₀ hu0 hτb 2
    have h3 : 2 * KPN * u ^ 2 * (|SB| * (w ^ 4 * sk)) ≤ 2 * KPN * b0 ^ 2 * (√2 * cB) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) hSBs (by positivity) (by positivity)
    rw [e]; linarith only [h1, e2, h3]
  have E4 : P * T4 * (w ^ 10 * sk) ≤ KPN * (lb * b0 + √2 * b1) := by
    have e : P * T4 * (w ^ 10 * sk) = (P * Nb) * (lb * u + |unifBc 1 ζX| * sk) := by
      simp only [T4, u]; field_simp
    rw [e]
    refine mul_le_mul hPN (add_le_add (mul_le_mul_of_nonneg_left hτb (abs_nonneg _)) hB1s)
      (by positivity) (Real.sqrt_nonneg _)
  -- combine
  have hfin : |x - X| * (w ^ 10 * sk) ≤ 4 * π * (P * |g X|) * (w ^ 10 * sk) := by
    have := mul_le_mul_of_nonneg_right hDle (by positivity : (0 : ℝ) ≤ w ^ 10 * sk)
    linarith only [this]
  have hsum : P * |g X| * (w ^ 10 * sk) ≤ P * T0 * (w ^ 10 * sk) + P * T1 * (w ^ 10 * sk) +
      P * T2 * (w ^ 10 * sk) + P * T3 * (w ^ 10 * sk) + P * T4 * (w ^ 10 * sk) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hP.le)
      (by positivity : (0 : ℝ) ≤ w ^ 10 * sk)
    linarith only [this]
  have hfin2 : |x - X| * (w ^ 10 * sk) ≤ 4 * π * (P * |g X| * (w ^ 10 * sk)) := by
    linarith only [hfin]
  calc |x - X| * (w ^ 10 * sk) ≤ 4 * π * (P * |g X| * (w ^ 10 * sk)) := hfin2
    _ ≤ 4 * π * (√2 * |C| * KMs + KPN * (4 * b0 ^ 3) + KPN * (b0 * cA) +
        KPN * (2 * √2 * b0 ^ 2 * cB) + KPN * (lb * b0 + √2 * b1)) := by
        gcongr; linarith only [hsum, E0, E1, E2, E3, E4]
    _ = _ := by ring

end Azurite.DLMF
