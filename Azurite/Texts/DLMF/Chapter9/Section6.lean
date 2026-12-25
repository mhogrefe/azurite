/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section4
public import Azurite.Texts.DLMF.Chapter9.Section7
public import Azurite.Texts.DLMF.Chapter10.Section27
public import Azurite.Texts.DLMF.Chapter10.Section16

@[expose] public section

/-!
# DLMF §9.6: Airy functions as Bessel functions (logarithmic surface)

With `ζ = ⅔z^{3/2}` (9.6.1), the Maclaurin series of `Ai`, `Bi` and those of `I_{±1/3}`, `I_{±2/3}`,
    `J_{±1/3}`,
`J_{±2/3}` at `ζ` coincide term by term: `¼ζ² = z³/9`, `d_k = 9ᵏk!Γ(k + ⅔)/Γ(⅔)`,
`e_k = 9ᵏk!Γ(k + 4/3)/Γ(4/3)` (`airyF_eq_besselE`, …).

The formulas of §9.6(i)–(ii) hold for all phases of `z` when `ζ` and the powers of `z` are continued along with `z`.
This file states them so: `z = eʷ`, `ln ζ = airyLogZeta w = (3/2)w + ln(⅔)`, `z^{1/2} = e^{w/2}`, and
`J_ν(ζe^{iα}) = besselJL ν (airyLogZeta w + iα)` etc. (theorems `dlmf_9_6_2_L`–`dlmf_9_6_20_L`,
    every `w ∈ ℂ`). The
principal-value forms, with their sectors, are in `Section6Principal`.
-/

open Complex Filter Topology
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The Maclaurin series -/

theorem fDen_eq_Gamma (k : ℕ) :
    (Airy.fDen k : ℂ) * Gamma (2 / 3) = 9 ^ k * k ! * Gamma (2 / 3 + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (2 / 3 + k : ℂ) ≠ 0 := by
      have : (2 / 3 + k : ℂ) = ((2 / 3 + k : ℝ) : ℂ) := by push_cast; ring
      rw [this]; exact ofReal_ne_zero.2 (by positivity)
    rw [Airy.fDen_succ, show (2 / 3 + ((k + 1 : ℕ) : ℂ)) = 2 / 3 + k + 1 by push_cast; ring,
      Complex.Gamma_add_one _ h, Nat.factorial_succ]
    push_cast
    linear_combination ((3 * k + 2) * (3 * k + 3)) * ih

theorem gDen_eq_Gamma (k : ℕ) :
    (Airy.gDen k : ℂ) * Gamma (4 / 3) = 9 ^ k * k ! * Gamma (4 / 3 + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (4 / 3 + k : ℂ) ≠ 0 := by
      have : (4 / 3 + k : ℂ) = ((4 / 3 + k : ℝ) : ℂ) := by push_cast; ring
      rw [this]; exact ofReal_ne_zero.2 (by positivity)
    rw [Airy.gDen_succ, show (4 / 3 + ((k + 1 : ℕ) : ℂ)) = 4 / 3 + k + 1 by push_cast; ring,
      Complex.Gamma_add_one _ h, Nat.factorial_succ]
    push_cast
    linear_combination ((3 * k + 3) * (3 * k + 4)) * ih

theorem Gamma_ratCast_ne_zero {x : ℝ} (hx : 0 < x) : Gamma (x : ℂ) ≠ 0 := by
  rw [Complex.Gamma_ofReal]; exact ofReal_ne_zero.2 (Real.Gamma_pos_of_pos hx).ne'

theorem besselE_term (ν : ℂ) {z u : ℂ} (hu : 1 / 4 * u ^ 2 = -(z ^ 3 / 9)) (k : ℕ) :
    besselC ν k * (1 / 4 * u ^ 2) ^ k = z ^ (3 * k) / (9 ^ k * k ! * Gamma (ν + k + 1)) := by
  have h : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [hu, besselC, show (-(z ^ 3 / 9)) ^ k = (-1) ^ k * (z ^ (3 * k) / 9 ^ k) by
    rw [neg_pow, div_pow, pow_mul]]
  calc _ = ((-1 : ℂ) ^ k * (-1) ^ k) * (z ^ (3 * k) / (9 ^ k * k ! * Gamma (ν + k + 1))) := by ring
    _ = _ := by rw [h, one_mul]

/-- `f(z) = Γ(⅔)∑ (z³/9)ᵏ/(k!Γ(k + ⅔))`. -/
theorem airyF_eq_besselE {z u : ℂ} (hu : 1 / 4 * u ^ 2 = -(z ^ 3 / 9)) :
    airyF z = Gamma (2 / 3) * besselE (-(1 / 3)) u := by
  rw [airyF, besselE, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hd : (Airy.fDen k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Airy.fDen_pos k).ne'
  have hk : ((k ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos k).ne'
  have hG : Gamma (2 / 3 + k) ≠ 0 := by
    have := Gamma_ratCast_ne_zero (x := 2 / 3 + k) (by positivity); push_cast at this; exact this
  rw [besselE_term _ hu, airyFTerm, show (-(1 / 3) + k + 1 : ℂ) = 2 / 3 + k by ring, ← mul_div_assoc,
    div_eq_div_iff hd (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hk) hG)]
  linear_combination (-(z ^ (3 * k))) * fDen_eq_Gamma k

/-- `g(z) = zΓ(4/3)∑ (z³/9)ᵏ/(k!Γ(k + 4/3))`. -/
theorem airyG_eq_besselE {z u : ℂ} (hu : 1 / 4 * u ^ 2 = -(z ^ 3 / 9)) :
    airyG z = z * (Gamma (4 / 3) * besselE (1 / 3) u) := by
  rw [airyG, besselE, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hd : (Airy.gDen k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Airy.gDen_pos k).ne'
  have hk : ((k ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos k).ne'
  have hG : Gamma (4 / 3 + k) ≠ 0 := by
    have := Gamma_ratCast_ne_zero (x := 4 / 3 + k) (by positivity); push_cast at this; exact this
  rw [besselE_term _ hu, airyGTerm, show (1 / 3 + k + 1 : ℂ) = 4 / 3 + k by ring, ← mul_div_assoc,
    ← mul_div_assoc, div_eq_div_iff hd (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hk) hG),
        pow_succ]
  linear_combination (-(z * z ^ (3 * k))) * gDen_eq_Gamma k

/-- `f′(z) = ⅓z²Γ(⅔)∑ (z³/9)ᵏ/(k!Γ(k + 5/3))`. -/
theorem airyFD_eq_besselE {z u : ℂ} (hu : 1 / 4 * u ^ 2 = -(z ^ 3 / 9)) :
    airyFD z = z ^ 2 / 3 * (Gamma (2 / 3) * besselE (2 / 3) u) := by
  have hz : ∀ k ∉ Set.range Nat.succ, airyFDTerm z k = 0 := fun k hk => by
    cases k with
    | zero => simp [airyFDTerm]
    | succ k => exact absurd ⟨k, rfl⟩ hk
  rw [airyFD, ← Function.Injective.tsum_eq Nat.succ_injective (fun k hk => by
    by_contra h; exact hk (hz k h)), besselE, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hd : (Airy.fDen (k + 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Airy.fDen_pos _).ne'
  have hk : ((k ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos k).ne'
  have hG : Gamma (5 / 3 + k) ≠ 0 := by
    have := Gamma_ratCast_ne_zero (x := 5 / 3 + k) (by positivity); push_cast at this; exact this
  have h := fDen_eq_Gamma (k + 1)
  rw [show (2 / 3 + ((k + 1 : ℕ) : ℂ)) = 5 / 3 + k by push_cast; ring, Nat.factorial_succ, pow_succ] at h
  rw [besselE_term _ hu, airyFDTerm, show (2 / 3 + k + 1 : ℂ) = 5 / 3 + k by ring, ← mul_div_assoc,
    ← mul_div_assoc, Nat.succ_eq_add_one, show 3 * (k + 1) - 1 = 3 * k + 2 by omega,
    div_eq_div_iff hd (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hk) hG), pow_add]
  push_cast at h ⊢
  linear_combination (-(z ^ 2 * z ^ (3 * k)) / 3) * h

/-- `g′(z) = Γ(⅓)∑ (z³/9)ᵏ/(k!Γ(k + ⅓))`. -/
theorem airyGD_eq_besselE {z u : ℂ} (hu : 1 / 4 * u ^ 2 = -(z ^ 3 / 9)) :
    airyGD z = Gamma (1 / 3) * besselE (-(2 / 3)) u := by
  rw [airyGD, besselE, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hd : (Airy.gDen k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Airy.gDen_pos k).ne'
  have hk : ((k ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos k).ne'
  have hG : Gamma (1 / 3 + k) ≠ 0 := by
    have := Gamma_ratCast_ne_zero (x := 1 / 3 + k) (by positivity); push_cast at this; exact this
  have h0 : (1 / 3 + k : ℂ) ≠ 0 := by
    have : (1 / 3 + k : ℂ) = ((1 / 3 + k : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact ofReal_ne_zero.2 (by positivity)
  have h := gDen_eq_Gamma k
  rw [show (4 / 3 + k : ℂ) = 1 / 3 + k + 1 by ring, Complex.Gamma_add_one _ h0,
    show (4 / 3 : ℂ) = 1 / 3 + 1 by norm_num, Complex.Gamma_add_one _ (by norm_num)] at h
  rw [besselE_term _ hu, airyGDTerm, show (-(2 / 3) + k + 1 : ℂ) = 1 / 3 + k by ring, ← mul_div_assoc,
    div_eq_div_iff hd (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hk) hG)]
  push_cast
  linear_combination (-3 * z ^ (3 * k)) * h

/-! ### The surface variables -/

/-- `ln ζ = (3/2)ln z + ln(⅔)` for `ζ = ⅔z^{3/2}` (9.6.1), continued: `w = ln z`. -/
noncomputable def airyLogZeta (w : ℂ) : ℂ := 3 / 2 * w + Real.log (2 / 3)

/-- **DLMF 9.6.1** on the surface: `ζ = ⅔z^{3/2}`. -/
theorem cexp_airyLogZeta (w : ℂ) : cexp (airyLogZeta w) = 2 / 3 * cexp (3 / 2 * w) := by
  rw [airyLogZeta, Complex.exp_add, ← ofReal_exp, Real.exp_log (by norm_num)]; push_cast; ring

theorem airyLogZeta_sq (w : ℂ) : cexp (airyLogZeta w) ^ 2 = 4 / 9 * cexp w ^ 3 := by
  rw [cexp_airyLogZeta, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  rw [show ((2 : ℕ) : ℂ) * (3 / 2 * w) = ((3 : ℕ) : ℂ) * w by push_cast; ring]; norm_num

theorem cexp_order (a w : ℂ) :
    cexp (a * (airyLogZeta w - Real.log 2)) = cexp (3 / 2 * a * w) * (3 : ℂ) ^ (-a) := by
  rw [airyLogZeta, Real.log_div (by norm_num) (by norm_num), cpow_def_of_ne_zero (by norm_num),
    ← Complex.exp_add, show log (3 : ℂ) = (Real.log 3 : ℂ) by rw [ofReal_log (by norm_num)]; norm_num]
  congr 1; push_cast; ring

theorem c₁_cast : (Airy.c₁ : ℂ) = (3 : ℂ) ^ (-(2 / 3) : ℂ) / Gamma (2 / 3) := by
  rw [Airy.c₁, ofReal_div, ofReal_cpow (by norm_num), ← Complex.Gamma_ofReal]; push_cast; rfl

theorem c₂_cast : (Airy.c₂ : ℂ) = (3 : ℂ) ^ (-(1 / 3) : ℂ) / Gamma (1 / 3) := by
  rw [Airy.c₂, ofReal_div, ofReal_cpow (by norm_num), ← Complex.Gamma_ofReal]; push_cast; rfl

theorem three_cpow_add_one (a : ℂ) : (3 : ℂ) ^ (a + 1) = 3 ^ a * 3 := by
  rw [cpow_add _ _ (by norm_num), cpow_one]

section core

/-- Common computation for `±z`: `E ν` stands for the entire factor of `I_ν(ζ)` or `J_ν(ζ)`. -/
theorem airy_core (z w u : ℂ) (hu : 1 / 4 * u ^ 2 = -(z ^ 3 / 9)) :
    (Airy.c₁ : ℂ) * airyF z = cexp (w / 2) / 3 *
      (cexp (-(1 / 3) * (airyLogZeta w - Real.log 2)) * besselE (-(1 / 3)) u) ∧
    (Airy.c₂ : ℂ) * airyG z * cexp w = z * (cexp (w / 2) / 3 *
      (cexp (1 / 3 * (airyLogZeta w - Real.log 2)) * besselE (1 / 3) u)) ∧
    (Airy.c₁ : ℂ) * airyFD z * cexp w ^ 2 = z ^ 2 * (cexp w / 3 *
      (cexp (2 / 3 * (airyLogZeta w - Real.log 2)) * besselE (2 / 3) u)) ∧
    (Airy.c₂ : ℂ) * airyGD z = cexp w / 3 *
      (cexp (-(2 / 3) * (airyLogZeta w - Real.log 2)) * besselE (-(2 / 3)) u) := by
  have g1 : Gamma (1 / 3) ≠ 0 := by
    have := Gamma_ratCast_ne_zero (x := 1 / 3) (by norm_num); push_cast at this; exact this
  have g2 : Gamma (2 / 3) ≠ 0 := by
    have := Gamma_ratCast_ne_zero (x := 2 / 3) (by norm_num); push_cast at this; exact this
  have g4 : Gamma (4 / 3) = 1 / 3 * Gamma (1 / 3) := by
    rw [show (4 / 3 : ℂ) = 1 / 3 + 1 by norm_num, Complex.Gamma_add_one _ (by norm_num)]
  have t1 : (3 : ℂ) ^ (1 / 3 : ℂ) = 3 ^ (-(2 / 3) : ℂ) * 3 := by
    rw [← three_cpow_add_one]; norm_num
  have t2 : (3 : ℂ) ^ (2 / 3 : ℂ) = 3 ^ (-(1 / 3) : ℂ) * 3 := by
    rw [← three_cpow_add_one]; norm_num
  have q : cexp (w / 2) * cexp (-(w / 2)) = 1 := by rw [← Complex.exp_add]; simp
  have q2 : cexp (w / 2) * cexp (w / 2) = cexp w := by rw [← Complex.exp_add]; ring_nf
  have q3 : cexp w * cexp (-w) = 1 := by rw [← Complex.exp_add]; simp
  rw [airyF_eq_besselE hu, airyG_eq_besselE hu, airyFD_eq_besselE hu, airyGD_eq_besselE hu,
    cexp_order, cexp_order, cexp_order, cexp_order, c₁_cast, c₂_cast, g4, neg_neg, neg_neg, t1, t2,
    show 3 / 2 * -(1 / 3) * w = -(w / 2) by ring, show 3 / 2 * (1 / 3) * w = w / 2 by ring,
    show 3 / 2 * (2 / 3) * w = w by ring, show 3 / 2 * -(2 / 3) * w = -w by ring]
  generalize Gamma (1 / 3) = G₁ at *
  generalize Gamma (2 / 3) = G₂ at *
  generalize (3 : ℂ) ^ (-(1 / 3) : ℂ) = a at *
  generalize (3 : ℂ) ^ (-(2 / 3) : ℂ) = b at *
  generalize besselE (-(1 / 3)) u = e₁
  generalize besselE (1 / 3) u = e₂
  generalize besselE (-(2 / 3)) u = e₃
  generalize besselE (2 / 3) u = e₄
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp
  · linear_combination (-(b * e₁)) * q
  · linear_combination (-(z * a * e₂)) * q2
  · linear_combination (-(a * e₃)) * q3

end core

/-- `c₁f(z)`, `c₂g(z)`, `c₁f′(z)`, `c₂g′(z)` through `I_{±1/3}(ζ)`, `I_{±2/3}(ζ)`. -/
theorem airy_pieces_I (w : ℂ) :
    (Airy.c₁ : ℂ) * airyF (cexp w) = cexp (w / 2) / 3 * besselIL (-(1 / 3)) (airyLogZeta w) ∧
    (Airy.c₂ : ℂ) * airyG (cexp w) = cexp (w / 2) / 3 * besselIL (1 / 3) (airyLogZeta w) ∧
    (Airy.c₁ : ℂ) * airyFD (cexp w) = cexp w / 3 * besselIL (2 / 3) (airyLogZeta w) ∧
    (Airy.c₂ : ℂ) * airyGD (cexp w) = cexp w / 3 * besselIL (-(2 / 3)) (airyLogZeta w) := by
  have h0 := Complex.exp_ne_zero w
  obtain ⟨h1, h2, h3, h4⟩ := airy_core (cexp w) w (I * cexp (airyLogZeta w))
    (by rw [mul_pow, I_sq, airyLogZeta_sq]; ring)
  exact ⟨h1, mul_right_cancel₀ h0 (by rw [h2, besselIL]; ring),
    mul_right_cancel₀ (pow_ne_zero 2 h0) (by rw [h3, besselIL]; ring), h4⟩

/-- The same at `−z`, through `J_{±1/3}(ζ)`, `J_{±2/3}(ζ)`. -/
theorem airy_pieces_J (w : ℂ) :
    (Airy.c₁ : ℂ) * airyF (-cexp w) = cexp (w / 2) / 3 * besselJL (-(1 / 3)) (airyLogZeta w) ∧
    (Airy.c₂ : ℂ) * airyG (-cexp w) = -(cexp (w / 2) / 3 * besselJL (1 / 3) (airyLogZeta w)) ∧
    (Airy.c₁ : ℂ) * airyFD (-cexp w) = cexp w / 3 * besselJL (2 / 3) (airyLogZeta w) ∧
    (Airy.c₂ : ℂ) * airyGD (-cexp w) = cexp w / 3 * besselJL (-(2 / 3)) (airyLogZeta w) := by
  have h0 := Complex.exp_ne_zero w
  obtain ⟨h1, h2, h3, h4⟩ := airy_core (-cexp w) w (cexp (airyLogZeta w)) (by rw [airyLogZeta_sq]; ring)
  exact ⟨h1, mul_right_cancel₀ h0 (by rw [h2, besselJL]; ring),
    mul_right_cancel₀ (pow_ne_zero 2 h0) (by rw [h3, besselJL]; ring), h4⟩

/-! ### Constants in `ℚ(√3, i)` -/

theorem ofReal_sqrt3_sq : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem ofReal_sqrt3_ne : ((√3 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)

theorem one_div_sqrt3 (x : ℂ) : x / ((√3 : ℝ) : ℂ) = x * ((√3 : ℝ) : ℂ) / 3 := by
  have := ofReal_sqrt3_ne
  field_simp; linear_combination (-x) * ofReal_sqrt3_sq

/-- `e^{±πi/6}`, `e^{±πi/3}`, `e^{±2πi/3}`, `e^{±5πi/6}` in terms of `√3` and `i`. -/
theorem cexp_table :
    (cexp (π * I / 6) = (((√3 : ℝ) : ℂ) + I) / 2 ∧ cexp (-(π * I / 6)) = (((√3 : ℝ) : ℂ) - I) / 2) ∧
    (cexp (π * I / 3) = (1 + ((√3 : ℝ) : ℂ) * I) / 2 ∧ cexp (-(π * I / 3)) = (1 - ((√3 : ℝ) : ℂ) * I) / 2) ∧
    (cexp (2 * π * I / 3) = (-1 + ((√3 : ℝ) : ℂ) * I) / 2 ∧
      cexp (-(2 * π * I / 3)) = (-1 - ((√3 : ℝ) : ℂ) * I) / 2) ∧
    (cexp (5 * π * I / 6) = (-((√3 : ℝ) : ℂ) + I) / 2 ∧
      cexp (-(5 * π * I / 6)) = (-((√3 : ℝ) : ℂ) - I) / 2) := by
  have h6 : cexp (π * I / 6) = (((√3 : ℝ) : ℂ) + I) / 2 := by
    rw [show (π * I / 6 : ℂ) = ((π / 6 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I, ← ofReal_cos,
      ← ofReal_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]
    push_cast; ring
  have h6' : cexp (-(π * I / 6)) = (((√3 : ℝ) : ℂ) - I) / 2 := by
    rw [show (-(π * I / 6) : ℂ) = ((-(π / 6) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
        ← ofReal_cos,
      ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_six, Real.sin_pi_div_six]
    push_cast; ring
  have s := ofReal_sqrt3_sq
  have i := I_sq
  have h3 : cexp (π * I / 3) = (1 + ((√3 : ℝ) : ℂ) * I) / 2 := by
    rw [show (π * I / 3 : ℂ) = π * I / 6 + π * I / 6 by ring, Complex.exp_add, h6]
    linear_combination s / 4 + i / 4
  have h3' : cexp (-(π * I / 3)) = (1 - ((√3 : ℝ) : ℂ) * I) / 2 := by
    rw [show (-(π * I / 3) : ℂ) = -(π * I / 6) + -(π * I / 6) by ring, Complex.exp_add, h6']
    linear_combination s / 4 + i / 4
  refine ⟨⟨h6, h6'⟩, ⟨h3, h3'⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [show (2 * π * I / 3 : ℂ) = π * I / 3 + π * I / 3 by ring, Complex.exp_add, h3]
    linear_combination (I ^ 2 / 4) * s + 3 / 4 * i
  · rw [show (-(2 * π * I / 3) : ℂ) = -(π * I / 3) + -(π * I / 3) by ring, Complex.exp_add, h3']
    linear_combination (I ^ 2 / 4) * s + 3 / 4 * i
  · rw [show (5 * π * I / 6 : ℂ) = π * I / 3 + π * I / 3 + π * I / 6 by ring, Complex.exp_add,
      Complex.exp_add,
      h3, h6]
    grind
  · rw [show (-(5 * π * I / 6) : ℂ) = -(π * I / 3) + -(π * I / 3) + -(π * I / 6) by ring, Complex.exp_add,
      Complex.exp_add, h3', h6']
    grind

theorem third_ne_int (a : ℤ) (ha : ¬ (3 : ℤ) ∣ a) (n : ℤ) : (a / 3 : ℂ) ≠ n := fun h => ha ⟨n, by
  have h2 : (a : ℂ) = 3 * n := by rw [← h]; ring
  exact_mod_cast h2⟩

theorem trig_thirds : (sin (1 / 3 * π : ℂ) = ((√3 : ℝ) : ℂ) / 2 ∧ cos (1 / 3 * π : ℂ) = 1 / 2) ∧
    (sin (2 / 3 * π : ℂ) = ((√3 : ℝ) : ℂ) / 2 ∧ cos (2 / 3 * π : ℂ) = -1 / 2) := by
  have h1 : (1 / 3 * π : ℂ) = ((π / 3 : ℝ) : ℂ) := by push_cast; ring
  have h2 : (2 / 3 * π : ℂ) = ((π - π / 3 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, ← ofReal_sin, ← ofReal_sin, ← ofReal_cos, ← ofReal_cos, Real.sin_pi_sub, Real.cos_pi_sub,
    Real.sin_pi_div_three, Real.cos_pi_div_three]
  push_cast
  exact ⟨⟨rfl, rfl⟩, rfl, by ring⟩

/-- `H⁽¹⁾_{±1/3}`, `H⁽²⁾_{±1/3}` through `J_{±1/3}`. -/
theorem hankelL_third (w : ℂ) :
    hankelH1L (1 / 3) w = besselJL (1 / 3) w + I * ((besselJL (1 / 3) w - 2 * besselJL (-(1 / 3)) w) *
      ((√3 : ℝ) : ℂ) / 3) ∧
    hankelH2L (1 / 3) w = besselJL (1 / 3) w - I * ((besselJL (1 / 3) w - 2 * besselJL (-(1 / 3)) w) *
      ((√3 : ℝ) : ℂ) / 3) ∧
    hankelH1L (-(1 / 3)) w = besselJL (-(1 / 3)) w - I * ((besselJL (-(1 / 3)) w - 2 * besselJL (1 / 3) w) *
      ((√3 : ℝ) : ℂ) / 3) ∧
    hankelH2L (-(1 / 3)) w = besselJL (-(1 / 3)) w + I * ((besselJL (-(1 / 3)) w - 2 * besselJL (1 / 3) w) *
      ((√3 : ℝ) : ℂ) / 3) := by
  have h1 : ∀ n : ℤ, (1 / 3 : ℂ) ≠ n := fun n => by simpa using third_ne_int 1 (by decide) n
  have h2 : ∀ n : ℤ, (-(1 / 3) : ℂ) ≠ n := fun n => by
    simpa [neg_div] using third_ne_int (-1) (by decide) n
  obtain ⟨⟨s1, c1⟩, -⟩ := trig_thirds
  have e1 : besselYL (1 / 3) w = (besselJL (1 / 3) w - 2 * besselJL (-(1 / 3)) w) * ((√3 : ℝ) : ℂ) / 3 := by
    rw [besselYL_of_not_int h1, s1, c1, div_div_eq_mul_div, one_div_sqrt3]; ring
  have e2 : besselYL (-(1 / 3)) w = -((besselJL (-(1 / 3)) w - 2 * besselJL (1 / 3) w) *
      ((√3 : ℝ) : ℂ) / 3) := by
    rw [besselYL_of_not_int h2, neg_mul, Complex.sin_neg, Complex.cos_neg, s1, c1, neg_neg, div_neg,
      div_div_eq_mul_div, one_div_sqrt3]; ring
  refine ⟨by rw [hankelH1L, e1], by rw [hankelH2L, e1], ?_, ?_⟩
  · rw [hankelH1L, e2]; ring
  · rw [hankelH2L, e2]; ring

/-- `H⁽¹⁾_{±2/3}`, `H⁽²⁾_{±2/3}` through `J_{±2/3}`. -/
theorem hankelL_two_thirds (w : ℂ) :
    hankelH1L (2 / 3) w = besselJL (2 / 3) w - I * ((besselJL (2 / 3) w + 2 * besselJL (-(2 / 3)) w) *
      ((√3 : ℝ) : ℂ) / 3) ∧
    hankelH2L (2 / 3) w = besselJL (2 / 3) w + I * ((besselJL (2 / 3) w + 2 * besselJL (-(2 / 3)) w) *
      ((√3 : ℝ) : ℂ) / 3) ∧
    hankelH1L (-(2 / 3)) w = besselJL (-(2 / 3)) w + I * ((besselJL (-(2 / 3)) w + 2 * besselJL (2 / 3) w) *
      ((√3 : ℝ) : ℂ) / 3) ∧
    hankelH2L (-(2 / 3)) w = besselJL (-(2 / 3)) w - I * ((besselJL (-(2 / 3)) w + 2 * besselJL (2 / 3) w) *
      ((√3 : ℝ) : ℂ) / 3) := by
  have h1 : ∀ n : ℤ, (2 / 3 : ℂ) ≠ n := fun n => by simpa using third_ne_int 2 (by decide) n
  have h2 : ∀ n : ℤ, (-(2 / 3) : ℂ) ≠ n := fun n => by
    simpa [neg_div] using third_ne_int (-2) (by decide) n
  obtain ⟨-, ⟨s1, c1⟩⟩ := trig_thirds
  have e1 : besselYL (2 / 3) w = -((besselJL (2 / 3) w + 2 * besselJL (-(2 / 3)) w) *
      ((√3 : ℝ) : ℂ) / 3) := by
    rw [besselYL_of_not_int h1, s1, c1, div_div_eq_mul_div, one_div_sqrt3]; ring
  have e2 : besselYL (-(2 / 3)) w = (besselJL (-(2 / 3)) w + 2 * besselJL (2 / 3) w) *
      ((√3 : ℝ) : ℂ) / 3 := by
    rw [besselYL_of_not_int h2, neg_mul, Complex.sin_neg, Complex.cos_neg, s1, c1, neg_neg, div_neg,
      div_div_eq_mul_div, one_div_sqrt3]; ring
  refine ⟨?_, ?_, by rw [hankelH1L, e2], by rw [hankelH2L, e2]⟩
  · rw [hankelH1L, e1]; ring
  · rw [hankelH2L, e1]; ring

/-- `J_ν(ζe^{±½πi}) = e^{±½νπi}I_ν(ζ)`. -/
theorem besselJL_shift (ν w : ℂ) :
    besselJL ν (w + π / 2 * I) = cexp (ν * π * I / 2) * besselIL ν w ∧
      besselJL ν (w - π / 2 * I) = cexp (-(ν * π * I / 2)) * besselIL ν w := by
  obtain ⟨h1, h2⟩ := dlmf_10_27_6_L ν w
  constructor
  · rw [h1, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  · rw [h2, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

/-- The eight values used below. -/
theorem besselJL_shift_table (w : ℂ) :
    (besselJL (1 / 3) (w + π / 2 * I) = (((√3 : ℝ) : ℂ) + I) / 2 * besselIL (1 / 3) w ∧
      besselJL (-(1 / 3)) (w + π / 2 * I) = (((√3 : ℝ) : ℂ) - I) / 2 * besselIL (-(1 / 3)) w ∧
      besselJL (1 / 3) (w - π / 2 * I) = (((√3 : ℝ) : ℂ) - I) / 2 * besselIL (1 / 3) w ∧
      besselJL (-(1 / 3)) (w - π / 2 * I) = (((√3 : ℝ) : ℂ) + I) / 2 * besselIL (-(1 / 3)) w) ∧
    (besselJL (2 / 3) (w + π / 2 * I) = (1 + ((√3 : ℝ) : ℂ) * I) / 2 * besselIL (2 / 3) w ∧
      besselJL (-(2 / 3)) (w + π / 2 * I) = (1 - ((√3 : ℝ) : ℂ) * I) / 2 * besselIL (-(2 / 3)) w ∧
      besselJL (2 / 3) (w - π / 2 * I) = (1 - ((√3 : ℝ) : ℂ) * I) / 2 * besselIL (2 / 3) w ∧
      besselJL (-(2 / 3)) (w - π / 2 * I) = (1 + ((√3 : ℝ) : ℂ) * I) / 2 * besselIL (-(2 / 3)) w) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, -, -⟩ := cexp_table
  have e1 : (1 / 3 * π * I / 2 : ℂ) = π * I / 6 := by ring
  have e2 : (-(1 / 3) * π * I / 2 : ℂ) = -(π * I / 6) := by ring
  have e3 : (2 / 3 * π * I / 2 : ℂ) = π * I / 3 := by ring
  have e4 : (-(2 / 3) * π * I / 2 : ℂ) = -(π * I / 3) := by ring
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [(besselJL_shift _ w).1, e1, a1]
  · rw [(besselJL_shift _ w).1, e2, a2]
  · rw [(besselJL_shift _ w).2, e1, a2]
  · rw [(besselJL_shift _ w).2, e2, neg_neg, a1]
  · rw [(besselJL_shift _ w).1, e3, b1]
  · rw [(besselJL_shift _ w).1, e4, b2]
  · rw [(besselJL_shift _ w).2, e3, b2]
  · rw [(besselJL_shift _ w).2, e4, neg_neg, b1]

/-- `K_{±1/3}`, `K_{±2/3}` through `I`. -/
theorem besselKL_thirds (w : ℂ) :
    (besselKL (1 / 3) w = π * ((√3 : ℝ) : ℂ) / 3 * (besselIL (-(1 / 3)) w - besselIL (1 / 3) w) ∧
      besselKL (-(1 / 3)) w = besselKL (1 / 3) w) ∧
    (besselKL (2 / 3) w = π * ((√3 : ℝ) : ℂ) / 3 * (besselIL (-(2 / 3)) w - besselIL (2 / 3) w) ∧
      besselKL (-(2 / 3)) w = besselKL (2 / 3) w) := by
  have h1 : ∀ n : ℤ, (1 / 3 : ℂ) ≠ n := fun n => by simpa using third_ne_int 1 (by decide) n
  have h2 : ∀ n : ℤ, (2 / 3 : ℂ) ≠ n := fun n => by simpa using third_ne_int 2 (by decide) n
  obtain ⟨⟨s1, -⟩, ⟨s2, -⟩⟩ := trig_thirds
  refine ⟨⟨?_, dlmf_10_27_3_L _ w⟩, ?_, dlmf_10_27_3_L _ w⟩
  · rw [besselKL_of_not_int h1, s1, div_div_eq_mul_div, one_div_sqrt3]; ring
  · rw [besselKL_of_not_int h2, s2, div_div_eq_mul_div, one_div_sqrt3]; ring

/-! ### 9.6.2–9.6.9 on the surface -/

/-- **DLMF 9.6.2** for all phases: `z = eʷ`, `ln ζ = airyLogZeta w`. -/
theorem dlmf_9_6_2_L (w : ℂ) :
    airyAi (cexp w) = (π : ℂ)⁻¹ * (cexp (w / 2) / ((√3 : ℝ) : ℂ)) * besselKL (1 / 3) (airyLogZeta w) ∧
    airyAi (cexp w) = (π : ℂ)⁻¹ * (cexp (w / 2) / ((√3 : ℝ) : ℂ)) * besselKL (-(1 / 3)) (airyLogZeta w) ∧
    airyAi (cexp w) = 1 / 3 * cexp (w / 2) * (besselIL (-(1 / 3)) (airyLogZeta w) - besselIL (1 / 3)
        (airyLogZeta w)) ∧
    airyAi (cexp w) = 1 / 2 * (cexp (w / 2) / ((√3 : ℝ) : ℂ)) * cexp (2 * π * I / 3) * hankelH1L (1 / 3)
        (airyLogZeta w + π / 2 * I) ∧
    airyAi (cexp w) = 1 / 2 * (cexp (w / 2) / ((√3 : ℝ) : ℂ)) * cexp (π * I / 3) * hankelH1L (-(1 / 3))
        (airyLogZeta w + π / 2 * I) ∧
    airyAi (cexp w) = 1 / 2 * (cexp (w / 2) / ((√3 : ℝ) : ℂ)) * cexp (-(2 * π * I / 3)) * hankelH2L
        (1 / 3) (airyLogZeta w - π / 2 * I) ∧
    airyAi (cexp w) = 1 / 2 * (cexp (w / 2) / ((√3 : ℝ) : ℂ)) * cexp (-(π * I / 3)) * hankelH2L (-(1 / 3))
        (airyLogZeta w - π / 2 * I) := by
  obtain ⟨p1, p2, p3, p4⟩ := airy_pieces_I w
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := cexp_table
  obtain ⟨⟨t1, t2, t3, t4⟩, -⟩ := besselJL_shift_table (airyLogZeta w)
  obtain ⟨⟨k1, k2⟩, -⟩ := besselKL_thirds (airyLogZeta w)
  obtain ⟨u1, u2, u3, u4⟩ := hankelL_third (airyLogZeta w + π / 2 * I)
  obtain ⟨v1, v2, v3, v4⟩ := hankelL_third (airyLogZeta w - π / 2 * I)
  have hb : airyAi (cexp w) = 1 / 3 * cexp (w / 2) * (besselIL (-(1 / 3)) (airyLogZeta w) - besselIL
      (1 / 3) (airyLogZeta w)) := by
    rw [airyAi, p1, p2]
    try simp only [one_div_sqrt3]
    ring
  have s := ofReal_sqrt3_sq
  have i := I_sq
  refine ⟨hb.trans ?_, hb.trans ?_, hb, hb.trans ?_, hb.trans ?_, hb.trans ?_, hb.trans ?_⟩
  · have hπ : (π : ℂ)⁻¹ * (π : ℂ) = 1 := inv_mul_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero)
    rw [k1, one_div_sqrt3]
    generalize (π : ℂ)⁻¹ = p at hπ ⊢
    linear_combination (-(cexp (w / 2) * (besselIL (-(1 / 3)) (airyLogZeta w) - besselIL (1 / 3)
        (airyLogZeta w))) * ((√3 : ℝ) : ℂ) ^ 2 / 9) * hπ - (cexp (w / 2) * (besselIL (-(1 / 3))
        (airyLogZeta w) - besselIL (1 / 3) (airyLogZeta w))) / 9 * s
  · have hπ : (π : ℂ)⁻¹ * (π : ℂ) = 1 := inv_mul_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero)
    rw [k2, k1, one_div_sqrt3]
    generalize (π : ℂ)⁻¹ = p at hπ ⊢
    linear_combination (-(cexp (w / 2) * (besselIL (-(1 / 3)) (airyLogZeta w) - besselIL (1 / 3)
        (airyLogZeta w))) * ((√3 : ℝ) : ℂ) ^ 2 / 9) * hπ - (cexp (w / 2) * (besselIL (-(1 / 3))
        (airyLogZeta w) - besselIL (1 / 3) (airyLogZeta w))) / 9 * s
  all_goals
    simp only [u1, u2, u3, u4, v1, v2, v3, v4, t1, t2, t3, t4, a1, a2, b1, b2, c1, c2, d1, d2, one_div_sqrt3]
    generalize besselIL (1 / 3) (airyLogZeta w) = A
    generalize besselIL (-(1 / 3)) (airyLogZeta w) = B
    generalize cexp (w / 2) = q
    generalize ((√3 : ℝ) : ℂ) = r at *
    clear p1 p2 p3 p4 hb a1 a2 b1 b2 c1 c2 d1 d2
    grind

/-- **DLMF 9.6.3** for all phases: `z = eʷ`, `ln ζ = airyLogZeta w`. -/
theorem dlmf_9_6_3_L (w : ℂ) :
    airyAiD (cexp w) = -((π : ℂ)⁻¹ * (cexp w / ((√3 : ℝ) : ℂ)) * besselKL (2 / 3) (airyLogZeta w)) ∧
    airyAiD (cexp w) = -((π : ℂ)⁻¹ * (cexp w / ((√3 : ℝ) : ℂ)) * besselKL (-(2 / 3)) (airyLogZeta w)) ∧
    airyAiD (cexp w) = cexp w / 3 * (besselIL (2 / 3) (airyLogZeta w) - besselIL (-(2 / 3)) (airyLogZeta w)) ∧
    airyAiD (cexp w) = 1 / 2 * (cexp w / ((√3 : ℝ) : ℂ)) * cexp (-(π * I / 6)) * hankelH1L (2 / 3)
        (airyLogZeta w + π / 2 * I) ∧
    airyAiD (cexp w) = 1 / 2 * (cexp w / ((√3 : ℝ) : ℂ)) * cexp (-(5 * π * I / 6)) * hankelH1L (-(2 / 3))
        (airyLogZeta w + π / 2 * I) ∧
    airyAiD (cexp w) = 1 / 2 * (cexp w / ((√3 : ℝ) : ℂ)) * cexp (π * I / 6) * hankelH2L (2 / 3)
        (airyLogZeta w - π / 2 * I) ∧
    airyAiD (cexp w) = 1 / 2 * (cexp w / ((√3 : ℝ) : ℂ)) * cexp (5 * π * I / 6) * hankelH2L (-(2 / 3))
        (airyLogZeta w - π / 2 * I) := by
  obtain ⟨p1, p2, p3, p4⟩ := airy_pieces_I w
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := cexp_table
  obtain ⟨-, ⟨t1, t2, t3, t4⟩⟩ := besselJL_shift_table (airyLogZeta w)
  obtain ⟨-, k1, k2⟩ := besselKL_thirds (airyLogZeta w)
  obtain ⟨u1, u2, u3, u4⟩ := hankelL_two_thirds (airyLogZeta w + π / 2 * I)
  obtain ⟨v1, v2, v3, v4⟩ := hankelL_two_thirds (airyLogZeta w - π / 2 * I)
  have hb : airyAiD (cexp w) = cexp w / 3 * (besselIL (2 / 3) (airyLogZeta w) - besselIL (-(2 / 3))
      (airyLogZeta w)) := by
    rw [airyAiD, p3, p4]
    try simp only [one_div_sqrt3]
    ring
  have s := ofReal_sqrt3_sq
  have i := I_sq
  refine ⟨hb.trans ?_, hb.trans ?_, hb, hb.trans ?_, hb.trans ?_, hb.trans ?_, hb.trans ?_⟩
  · have hπ : (π : ℂ)⁻¹ * (π : ℂ) = 1 := inv_mul_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero)
    rw [k1, one_div_sqrt3]
    generalize (π : ℂ)⁻¹ = p at hπ ⊢
    linear_combination ((cexp w * (besselIL (-(2 / 3)) (airyLogZeta w) - besselIL (2 / 3)
        (airyLogZeta w))) * ((√3 : ℝ) : ℂ) ^ 2 / 9) * hπ + (cexp w * (besselIL (-(2 / 3)) (airyLogZeta w) -
        besselIL (2 / 3) (airyLogZeta w))) / 9 * s
  · have hπ : (π : ℂ)⁻¹ * (π : ℂ) = 1 := inv_mul_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero)
    rw [k2, k1, one_div_sqrt3]
    generalize (π : ℂ)⁻¹ = p at hπ ⊢
    linear_combination ((cexp w * (besselIL (-(2 / 3)) (airyLogZeta w) - besselIL (2 / 3)
        (airyLogZeta w))) * ((√3 : ℝ) : ℂ) ^ 2 / 9) * hπ + (cexp w * (besselIL (-(2 / 3)) (airyLogZeta w) -
        besselIL (2 / 3) (airyLogZeta w))) / 9 * s
  all_goals
    simp only [u1, u2, u3, u4, v1, v2, v3, v4, t1, t2, t3, t4, a1, a2, b1, b2, c1, c2, d1, d2, one_div_sqrt3]
    generalize besselIL (2 / 3) (airyLogZeta w) = A
    generalize besselIL (-(2 / 3)) (airyLogZeta w) = B
    generalize cexp w = q
    generalize ((√3 : ℝ) : ℂ) = r at *
    clear p1 p2 p3 p4 hb a1 a2 b1 b2 c1 c2 d1 d2
    grind

/-- **DLMF 9.6.4** for all phases: `z = eʷ`, `ln ζ = airyLogZeta w`. -/
theorem dlmf_9_6_4_L (w : ℂ) :
    airyBi (cexp w) = (cexp (w / 2) / ((√3 : ℝ) : ℂ)) * (besselIL (1 / 3) (airyLogZeta w) + besselIL
        (-(1 / 3)) (airyLogZeta w)) ∧
    airyBi (cexp w) = 1 / 2 * (cexp (w / 2) / ((√3 : ℝ) : ℂ)) * (cexp (π * I / 6) * hankelH1L (1 / 3)
        (airyLogZeta w - π / 2 * I) + cexp (-(π * I / 6)) * hankelH2L (1 / 3) (airyLogZeta w + π / 2 * I)) ∧
    airyBi (cexp w) = 1 / 2 * (cexp (w / 2) / ((√3 : ℝ) : ℂ)) * (cexp (-(π * I / 6)) * hankelH1L
        (-(1 / 3)) (airyLogZeta w - π / 2 * I) + cexp (π * I / 6) * hankelH2L (-(1 / 3)) (airyLogZeta w +
        π / 2 * I)) := by
  obtain ⟨p1, p2, p3, p4⟩ := airy_pieces_I w
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := cexp_table
  obtain ⟨⟨t1, t2, t3, t4⟩, -⟩ := besselJL_shift_table (airyLogZeta w)
  obtain ⟨u1, u2, u3, u4⟩ := hankelL_third (airyLogZeta w + π / 2 * I)
  obtain ⟨v1, v2, v3, v4⟩ := hankelL_third (airyLogZeta w - π / 2 * I)
  have hb : airyBi (cexp w) = (cexp (w / 2) / ((√3 : ℝ) : ℂ)) * (besselIL (1 / 3) (airyLogZeta w) +
      besselIL (-(1 / 3)) (airyLogZeta w)) := by
    rw [airyBi, p1, p2]
    try simp only [one_div_sqrt3]
    ring
  have s := ofReal_sqrt3_sq
  have i := I_sq
  refine ⟨hb, hb.trans ?_, hb.trans ?_⟩
  all_goals
    simp only [u1, u2, u3, u4, v1, v2, v3, v4, t1, t2, t3, t4, a1, a2, b1, b2, c1, c2, d1, d2, one_div_sqrt3]
    generalize besselIL (1 / 3) (airyLogZeta w) = A
    generalize besselIL (-(1 / 3)) (airyLogZeta w) = B
    generalize cexp (w / 2) = q
    generalize ((√3 : ℝ) : ℂ) = r at *
    clear p1 p2 p3 p4 hb a1 a2 b1 b2 c1 c2 d1 d2
    grind

/-- **DLMF 9.6.5** for all phases: `z = eʷ`, `ln ζ = airyLogZeta w`. -/
theorem dlmf_9_6_5_L (w : ℂ) :
    airyBiD (cexp w) = (cexp w / ((√3 : ℝ) : ℂ)) * (besselIL (2 / 3) (airyLogZeta w) + besselIL (-(2 / 3))
        (airyLogZeta w)) ∧
    airyBiD (cexp w) = 1 / 2 * (cexp w / ((√3 : ℝ) : ℂ)) * (cexp (π * I / 3) * hankelH1L (2 / 3)
        (airyLogZeta w - π / 2 * I) + cexp (-(π * I / 3)) * hankelH2L (2 / 3) (airyLogZeta w + π / 2 * I)) ∧
    airyBiD (cexp w) = 1 / 2 * (cexp w / ((√3 : ℝ) : ℂ)) * (cexp (-(π * I / 3)) * hankelH1L (-(2 / 3))
        (airyLogZeta w - π / 2 * I) + cexp (π * I / 3) * hankelH2L (-(2 / 3)) (airyLogZeta w + π / 2 *
        I)) := by
  obtain ⟨p1, p2, p3, p4⟩ := airy_pieces_I w
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := cexp_table
  obtain ⟨-, ⟨t1, t2, t3, t4⟩⟩ := besselJL_shift_table (airyLogZeta w)
  obtain ⟨u1, u2, u3, u4⟩ := hankelL_two_thirds (airyLogZeta w + π / 2 * I)
  obtain ⟨v1, v2, v3, v4⟩ := hankelL_two_thirds (airyLogZeta w - π / 2 * I)
  have hb : airyBiD (cexp w) = (cexp w / ((√3 : ℝ) : ℂ)) * (besselIL (2 / 3) (airyLogZeta w) + besselIL
      (-(2 / 3)) (airyLogZeta w)) := by
    rw [airyBiD, p3, p4]
    try simp only [one_div_sqrt3]
    ring
  have s := ofReal_sqrt3_sq
  have i := I_sq
  refine ⟨hb, hb.trans ?_, hb.trans ?_⟩
  all_goals
    simp only [u1, u2, u3, u4, v1, v2, v3, v4, t1, t2, t3, t4, a1, a2, b1, b2, c1, c2, d1, d2, one_div_sqrt3]
    generalize besselIL (2 / 3) (airyLogZeta w) = A
    generalize besselIL (-(2 / 3)) (airyLogZeta w) = B
    generalize cexp w = q
    generalize ((√3 : ℝ) : ℂ) = r at *
    clear p1 p2 p3 p4 hb a1 a2 b1 b2 c1 c2 d1 d2
    grind

/-- **DLMF 9.6.6** for all phases: `z = eʷ`, `ln ζ = airyLogZeta w`. -/
theorem dlmf_9_6_6_L (w : ℂ) :
    airyAi (-cexp w) = cexp (w / 2) / 3 * (besselJL (1 / 3) (airyLogZeta w) + besselJL (-(1 / 3))
        (airyLogZeta w)) ∧
    airyAi (-cexp w) = 1 / 2 * (cexp (w / 2) / ((√3 : ℝ) : ℂ)) * (cexp (π * I / 6) * hankelH1L (1 / 3)
        (airyLogZeta w) + cexp (-(π * I / 6)) * hankelH2L (1 / 3) (airyLogZeta w)) ∧
    airyAi (-cexp w) = 1 / 2 * (cexp (w / 2) / ((√3 : ℝ) : ℂ)) * (cexp (-(π * I / 6)) * hankelH1L
        (-(1 / 3)) (airyLogZeta w) + cexp (π * I / 6) * hankelH2L (-(1 / 3)) (airyLogZeta w)) := by
  obtain ⟨p1, p2, p3, p4⟩ := airy_pieces_J w
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := cexp_table
  obtain ⟨u1, u2, u3, u4⟩ := hankelL_third (airyLogZeta w)
  have hb : airyAi (-cexp w) = cexp (w / 2) / 3 * (besselJL (1 / 3) (airyLogZeta w) + besselJL (-(1 / 3))
      (airyLogZeta w)) := by
    rw [airyAi, p1, p2]
    try simp only [one_div_sqrt3]
    ring
  have s := ofReal_sqrt3_sq
  have i := I_sq
  refine ⟨hb, hb.trans ?_, hb.trans ?_⟩
  all_goals
    simp only [u1, u2, u3, u4, a1, a2, b1, b2, c1, c2, d1, d2, one_div_sqrt3]
    generalize besselJL (1 / 3) (airyLogZeta w) = A
    generalize besselJL (-(1 / 3)) (airyLogZeta w) = B
    generalize cexp (w / 2) = q
    generalize ((√3 : ℝ) : ℂ) = r at *
    clear p1 p2 p3 p4 hb a1 a2 b1 b2 c1 c2 d1 d2
    grind

/-- **DLMF 9.6.7** for all phases: `z = eʷ`, `ln ζ = airyLogZeta w`. -/
theorem dlmf_9_6_7_L (w : ℂ) :
    airyAiD (-cexp w) = cexp w / 3 * (besselJL (2 / 3) (airyLogZeta w) - besselJL (-(2 / 3))
        (airyLogZeta w)) ∧
    airyAiD (-cexp w) = 1 / 2 * (cexp w / ((√3 : ℝ) : ℂ)) * (cexp (-(π * I / 6)) * hankelH1L (2 / 3)
        (airyLogZeta w) + cexp (π * I / 6) * hankelH2L (2 / 3) (airyLogZeta w)) ∧
    airyAiD (-cexp w) = 1 / 2 * (cexp w / ((√3 : ℝ) : ℂ)) * (cexp (-(5 * π * I / 6)) * hankelH1L
        (-(2 / 3)) (airyLogZeta w) + cexp (5 * π * I / 6) * hankelH2L (-(2 / 3)) (airyLogZeta w)) := by
  obtain ⟨p1, p2, p3, p4⟩ := airy_pieces_J w
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := cexp_table
  obtain ⟨u1, u2, u3, u4⟩ := hankelL_two_thirds (airyLogZeta w)
  have hb : airyAiD (-cexp w) = cexp w / 3 * (besselJL (2 / 3) (airyLogZeta w) - besselJL (-(2 / 3))
      (airyLogZeta w)) := by
    rw [airyAiD, p3, p4]
    try simp only [one_div_sqrt3]
    ring
  have s := ofReal_sqrt3_sq
  have i := I_sq
  refine ⟨hb, hb.trans ?_, hb.trans ?_⟩
  all_goals
    simp only [u1, u2, u3, u4, a1, a2, b1, b2, c1, c2, d1, d2, one_div_sqrt3]
    generalize besselJL (2 / 3) (airyLogZeta w) = A
    generalize besselJL (-(2 / 3)) (airyLogZeta w) = B
    generalize cexp w = q
    generalize ((√3 : ℝ) : ℂ) = r at *
    clear p1 p2 p3 p4 hb a1 a2 b1 b2 c1 c2 d1 d2
    grind

/-- **DLMF 9.6.8** for all phases: `z = eʷ`, `ln ζ = airyLogZeta w`. -/
theorem dlmf_9_6_8_L (w : ℂ) :
    airyBi (-cexp w) = (cexp (w / 2) / ((√3 : ℝ) : ℂ)) * (besselJL (-(1 / 3)) (airyLogZeta w) - besselJL
        (1 / 3) (airyLogZeta w)) ∧
    airyBi (-cexp w) = 1 / 2 * (cexp (w / 2) / ((√3 : ℝ) : ℂ)) * (cexp (2 * π * I / 3) * hankelH1L (1 / 3)
        (airyLogZeta w) + cexp (-(2 * π * I / 3)) * hankelH2L (1 / 3) (airyLogZeta w)) ∧
    airyBi (-cexp w) = 1 / 2 * (cexp (w / 2) / ((√3 : ℝ) : ℂ)) * (cexp (π * I / 3) * hankelH1L (-(1 / 3))
        (airyLogZeta w) + cexp (-(π * I / 3)) * hankelH2L (-(1 / 3)) (airyLogZeta w)) := by
  obtain ⟨p1, p2, p3, p4⟩ := airy_pieces_J w
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := cexp_table
  obtain ⟨u1, u2, u3, u4⟩ := hankelL_third (airyLogZeta w)
  have hb : airyBi (-cexp w) = (cexp (w / 2) / ((√3 : ℝ) : ℂ)) * (besselJL (-(1 / 3)) (airyLogZeta w) -
      besselJL (1 / 3) (airyLogZeta w)) := by
    rw [airyBi, p1, p2]
    try simp only [one_div_sqrt3]
    ring
  have s := ofReal_sqrt3_sq
  have i := I_sq
  refine ⟨hb, hb.trans ?_, hb.trans ?_⟩
  all_goals
    simp only [u1, u2, u3, u4, a1, a2, b1, b2, c1, c2, d1, d2, one_div_sqrt3]
    generalize besselJL (1 / 3) (airyLogZeta w) = A
    generalize besselJL (-(1 / 3)) (airyLogZeta w) = B
    generalize cexp (w / 2) = q
    generalize ((√3 : ℝ) : ℂ) = r at *
    clear p1 p2 p3 p4 hb a1 a2 b1 b2 c1 c2 d1 d2
    grind

/-- **DLMF 9.6.9** for all phases: `z = eʷ`, `ln ζ = airyLogZeta w`. -/
theorem dlmf_9_6_9_L (w : ℂ) :
    airyBiD (-cexp w) = (cexp w / ((√3 : ℝ) : ℂ)) * (besselJL (-(2 / 3)) (airyLogZeta w) + besselJL
        (2 / 3) (airyLogZeta w)) ∧
    airyBiD (-cexp w) = 1 / 2 * (cexp w / ((√3 : ℝ) : ℂ)) * (cexp (π * I / 3) * hankelH1L (2 / 3)
        (airyLogZeta w) + cexp (-(π * I / 3)) * hankelH2L (2 / 3) (airyLogZeta w)) ∧
    airyBiD (-cexp w) = 1 / 2 * (cexp w / ((√3 : ℝ) : ℂ)) * (cexp (-(π * I / 3)) * hankelH1L (-(2 / 3))
        (airyLogZeta w) + cexp (π * I / 3) * hankelH2L (-(2 / 3)) (airyLogZeta w)) := by
  obtain ⟨p1, p2, p3, p4⟩ := airy_pieces_J w
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := cexp_table
  obtain ⟨u1, u2, u3, u4⟩ := hankelL_two_thirds (airyLogZeta w)
  have hb : airyBiD (-cexp w) = (cexp w / ((√3 : ℝ) : ℂ)) * (besselJL (-(2 / 3)) (airyLogZeta w) +
      besselJL (2 / 3) (airyLogZeta w)) := by
    rw [airyBiD, p3, p4]
    try simp only [one_div_sqrt3]
    ring
  have s := ofReal_sqrt3_sq
  have i := I_sq
  refine ⟨hb, hb.trans ?_, hb.trans ?_⟩
  all_goals
    simp only [u1, u2, u3, u4, a1, a2, b1, b2, c1, c2, d1, d2, one_div_sqrt3]
    generalize besselJL (2 / 3) (airyLogZeta w) = A
    generalize besselJL (-(2 / 3)) (airyLogZeta w) = B
    generalize cexp w = q
    generalize ((√3 : ℝ) : ℂ) = r at *
    clear p1 p2 p3 p4 hb a1 a2 b1 b2 c1 c2 d1 d2
    grind

/-! ### 9.6.11–9.6.20 on the surface -/

/-- **DLMF 9.6.11** for all phases: `z = eʷ`, `ln ζ = airyLogZeta w`. -/
theorem dlmf_9_6_11_L (w : ℂ) :
    besselJL (1 / 3) (airyLogZeta w) = 1 / 2 * (((√3 : ℝ) : ℂ) * cexp (-(w / 2))) * (((√3 : ℝ) : ℂ) *
        airyAi (-cexp w) - airyBi (-cexp w)) ∧
    besselJL (-(1 / 3)) (airyLogZeta w) = 1 / 2 * (((√3 : ℝ) : ℂ) * cexp (-(w / 2))) * (((√3 : ℝ) : ℂ) *
        airyAi (-cexp w) + airyBi (-cexp w)) := by
  have h1 := (dlmf_9_6_6_L w).1
  have h2 := (dlmf_9_6_8_L w).1
  have hq : cexp (w / 2) * cexp (-(w / 2)) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have s := ofReal_sqrt3_sq
  have i := I_sq
  constructor <;>
  · simp only [h1, h2, one_div_sqrt3]
    generalize besselJL (1 / 3) (airyLogZeta w) = A
    generalize besselJL (-(1 / 3)) (airyLogZeta w) = B
    generalize cexp (-(w / 2)) = p at *
    generalize cexp (w / 2) = q at *
    generalize ((√3 : ℝ) : ℂ) = r at *
    clear h1 h2
    grind

/-- **DLMF 9.6.12** for all phases: `z = eʷ`, `ln ζ = airyLogZeta w`. -/
theorem dlmf_9_6_12_L (w : ℂ) :
    besselJL (2 / 3) (airyLogZeta w) = 1 / 2 * (((√3 : ℝ) : ℂ) * cexp (-w)) * (((√3 : ℝ) : ℂ) * airyAiD
        (-cexp w) + airyBiD (-cexp w)) ∧
    besselJL (-(2 / 3)) (airyLogZeta w) = 1 / 2 * (((√3 : ℝ) : ℂ) * cexp (-w)) * (-(((√3 : ℝ) : ℂ) *
        airyAiD (-cexp w)) + airyBiD (-cexp w)) := by
  have h1 := (dlmf_9_6_7_L w).1
  have h2 := (dlmf_9_6_9_L w).1
  have hq : cexp w * cexp (-w) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have s := ofReal_sqrt3_sq
  have i := I_sq
  constructor <;>
  · simp only [h1, h2, one_div_sqrt3]
    generalize besselJL (2 / 3) (airyLogZeta w) = A
    generalize besselJL (-(2 / 3)) (airyLogZeta w) = B
    generalize cexp (-w) = p at *
    generalize cexp w = q at *
    generalize ((√3 : ℝ) : ℂ) = r at *
    clear h1 h2
    grind

/-- **DLMF 9.6.13** for all phases: `z = eʷ`, `ln ζ = airyLogZeta w`. -/
theorem dlmf_9_6_13_L (w : ℂ) :
    besselIL (1 / 3) (airyLogZeta w) = 1 / 2 * (((√3 : ℝ) : ℂ) * cexp (-(w / 2))) * (-(((√3 : ℝ) : ℂ) *
        airyAi (cexp w)) + airyBi (cexp w)) ∧
    besselIL (-(1 / 3)) (airyLogZeta w) = 1 / 2 * (((√3 : ℝ) : ℂ) * cexp (-(w / 2))) * (((√3 : ℝ) : ℂ) *
        airyAi (cexp w) + airyBi (cexp w)) := by
  have h1 := (dlmf_9_6_2_L w).2.2.1
  have h2 := (dlmf_9_6_4_L w).1
  have hq : cexp (w / 2) * cexp (-(w / 2)) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have s := ofReal_sqrt3_sq
  have i := I_sq
  constructor <;>
  · simp only [h1, h2, one_div_sqrt3]
    generalize besselIL (1 / 3) (airyLogZeta w) = A
    generalize besselIL (-(1 / 3)) (airyLogZeta w) = B
    generalize cexp (-(w / 2)) = p at *
    generalize cexp (w / 2) = q at *
    generalize ((√3 : ℝ) : ℂ) = r at *
    clear h1 h2
    grind

/-- **DLMF 9.6.14** for all phases: `z = eʷ`, `ln ζ = airyLogZeta w`. -/
theorem dlmf_9_6_14_L (w : ℂ) :
    besselIL (2 / 3) (airyLogZeta w) = 1 / 2 * (((√3 : ℝ) : ℂ) * cexp (-w)) * (((√3 : ℝ) : ℂ) * airyAiD
        (cexp w) + airyBiD (cexp w)) ∧
    besselIL (-(2 / 3)) (airyLogZeta w) = 1 / 2 * (((√3 : ℝ) : ℂ) * cexp (-w)) * (-(((√3 : ℝ) : ℂ) *
        airyAiD (cexp w)) + airyBiD (cexp w)) := by
  have h1 := (dlmf_9_6_3_L w).2.2.1
  have h2 := (dlmf_9_6_5_L w).1
  have hq : cexp w * cexp (-w) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have s := ofReal_sqrt3_sq
  have i := I_sq
  constructor <;>
  · simp only [h1, h2, one_div_sqrt3]
    generalize besselIL (2 / 3) (airyLogZeta w) = A
    generalize besselIL (-(2 / 3)) (airyLogZeta w) = B
    generalize cexp (-w) = p at *
    generalize cexp w = q at *
    generalize ((√3 : ℝ) : ℂ) = r at *
    clear h1 h2
    grind

/-- **DLMF 9.6.15** for all phases: `z = eʷ`, `ln ζ = airyLogZeta w`. -/
theorem dlmf_9_6_15_L (w : ℂ) :
    besselKL (1 / 3) (airyLogZeta w) = π * (((√3 : ℝ) : ℂ) * cexp (-(w / 2))) * airyAi (cexp w) ∧
    besselKL (-(1 / 3)) (airyLogZeta w) = π * (((√3 : ℝ) : ℂ) * cexp (-(w / 2))) * airyAi (cexp w) := by
  have h1 := (dlmf_9_6_2_L w).2.2.1
  obtain ⟨⟨k1, k2⟩, -⟩ := besselKL_thirds (airyLogZeta w)
  have hq : cexp (w / 2) * cexp (-(w / 2)) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have s := ofReal_sqrt3_sq
  have i := I_sq
  constructor <;>
  · simp only [k2, k1, h1]
    generalize besselIL (1 / 3) (airyLogZeta w) = A
    generalize besselIL (-(1 / 3)) (airyLogZeta w) = B
    generalize cexp (-(w / 2)) = p at *
    generalize cexp (w / 2) = q at *
    generalize ((√3 : ℝ) : ℂ) = r at *
    generalize (π : ℂ) = P
    clear k2 k1 h1
    grind

/-- **DLMF 9.6.16** for all phases: `z = eʷ`, `ln ζ = airyLogZeta w`. -/
theorem dlmf_9_6_16_L (w : ℂ) :
    besselKL (2 / 3) (airyLogZeta w) = -(π * (((√3 : ℝ) : ℂ) * cexp (-w)) * airyAiD (cexp w)) ∧
    besselKL (-(2 / 3)) (airyLogZeta w) = -(π * (((√3 : ℝ) : ℂ) * cexp (-w)) * airyAiD (cexp w)) := by
  have h1 := (dlmf_9_6_3_L w).2.2.1
  obtain ⟨-, k1, k2⟩ := besselKL_thirds (airyLogZeta w)
  have hq : cexp w * cexp (-w) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have s := ofReal_sqrt3_sq
  have i := I_sq
  constructor <;>
  · simp only [k2, k1, h1]
    generalize besselIL (2 / 3) (airyLogZeta w) = A
    generalize besselIL (-(2 / 3)) (airyLogZeta w) = B
    generalize cexp (-w) = p at *
    generalize cexp w = q at *
    generalize ((√3 : ℝ) : ℂ) = r at *
    generalize (π : ℂ) = P
    clear k2 k1 h1
    grind

/-- **DLMF 9.6.17** for all phases: `z = eʷ`, `ln ζ = airyLogZeta w`. -/
theorem dlmf_9_6_17_L (w : ℂ) :
    hankelH1L (1 / 3) (airyLogZeta w) = cexp (-(π * I / 3)) * hankelH1L (-(1 / 3)) (airyLogZeta w) ∧
    hankelH1L (1 / 3) (airyLogZeta w) = cexp (-(π * I / 6)) * (((√3 : ℝ) : ℂ) * cexp (-(w / 2))) * (airyAi
        (-cexp w) - I * airyBi (-cexp w)) := by
  have h1 := (dlmf_9_6_6_L w).1
  have h2 := (dlmf_9_6_8_L w).1
  have hq : cexp (w / 2) * cexp (-(w / 2)) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, -⟩ := cexp_table
  obtain ⟨u1, u2, u3, u4⟩ := hankelL_third (airyLogZeta w)
  have s := ofReal_sqrt3_sq
  have i := I_sq
  constructor <;>
  · simp only [u1, u2, u3, u4, a1, a2, b1, b2, c1, c2, h1, h2, one_div_sqrt3]
    generalize besselJL (1 / 3) (airyLogZeta w) = A
    generalize besselJL (-(1 / 3)) (airyLogZeta w) = B
    generalize cexp (-(w / 2)) = p at *
    generalize cexp (w / 2) = q at *
    generalize ((√3 : ℝ) : ℂ) = r at *
    clear u1 u2 u3 u4 a1 a2 b1 b2 c1 c2 h1 h2
    grind

/-- **DLMF 9.6.18** for all phases: `z = eʷ`, `ln ζ = airyLogZeta w`. -/
theorem dlmf_9_6_18_L (w : ℂ) :
    hankelH1L (2 / 3) (airyLogZeta w) = cexp (-(2 * π * I / 3)) * hankelH1L (-(2 / 3)) (airyLogZeta w) ∧
    hankelH1L (2 / 3) (airyLogZeta w) = cexp (π * I / 6) * (((√3 : ℝ) : ℂ) * cexp (-w)) * (airyAiD
        (-cexp w) - I * airyBiD (-cexp w)) := by
  have h1 := (dlmf_9_6_7_L w).1
  have h2 := (dlmf_9_6_9_L w).1
  have hq : cexp w * cexp (-w) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, -⟩ := cexp_table
  obtain ⟨u1, u2, u3, u4⟩ := hankelL_two_thirds (airyLogZeta w)
  have s := ofReal_sqrt3_sq
  have i := I_sq
  constructor <;>
  · simp only [u1, u2, u3, u4, a1, a2, b1, b2, c1, c2, h1, h2, one_div_sqrt3]
    generalize besselJL (2 / 3) (airyLogZeta w) = A
    generalize besselJL (-(2 / 3)) (airyLogZeta w) = B
    generalize cexp (-w) = p at *
    generalize cexp w = q at *
    generalize ((√3 : ℝ) : ℂ) = r at *
    clear u1 u2 u3 u4 a1 a2 b1 b2 c1 c2 h1 h2
    grind

/-- **DLMF 9.6.19** for all phases: `z = eʷ`, `ln ζ = airyLogZeta w`. -/
theorem dlmf_9_6_19_L (w : ℂ) :
    hankelH2L (1 / 3) (airyLogZeta w) = cexp (π * I / 3) * hankelH2L (-(1 / 3)) (airyLogZeta w) ∧
    hankelH2L (1 / 3) (airyLogZeta w) = cexp (π * I / 6) * (((√3 : ℝ) : ℂ) * cexp (-(w / 2))) * (airyAi
        (-cexp w) + I * airyBi (-cexp w)) := by
  have h1 := (dlmf_9_6_6_L w).1
  have h2 := (dlmf_9_6_8_L w).1
  have hq : cexp (w / 2) * cexp (-(w / 2)) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, -⟩ := cexp_table
  obtain ⟨u1, u2, u3, u4⟩ := hankelL_third (airyLogZeta w)
  have s := ofReal_sqrt3_sq
  have i := I_sq
  constructor <;>
  · simp only [u1, u2, u3, u4, a1, a2, b1, b2, c1, c2, h1, h2, one_div_sqrt3]
    generalize besselJL (1 / 3) (airyLogZeta w) = A
    generalize besselJL (-(1 / 3)) (airyLogZeta w) = B
    generalize cexp (-(w / 2)) = p at *
    generalize cexp (w / 2) = q at *
    generalize ((√3 : ℝ) : ℂ) = r at *
    clear u1 u2 u3 u4 a1 a2 b1 b2 c1 c2 h1 h2
    grind

/-- **DLMF 9.6.20** for all phases: `z = eʷ`, `ln ζ = airyLogZeta w`. -/
theorem dlmf_9_6_20_L (w : ℂ) :
    hankelH2L (2 / 3) (airyLogZeta w) = cexp (2 * π * I / 3) * hankelH2L (-(2 / 3)) (airyLogZeta w) ∧
    hankelH2L (2 / 3) (airyLogZeta w) = cexp (-(π * I / 6)) * (((√3 : ℝ) : ℂ) * cexp (-w)) * (airyAiD
        (-cexp w) + I * airyBiD (-cexp w)) := by
  have h1 := (dlmf_9_6_7_L w).1
  have h2 := (dlmf_9_6_9_L w).1
  have hq : cexp w * cexp (-w) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, -⟩ := cexp_table
  obtain ⟨u1, u2, u3, u4⟩ := hankelL_two_thirds (airyLogZeta w)
  have s := ofReal_sqrt3_sq
  have i := I_sq
  constructor <;>
  · simp only [u1, u2, u3, u4, a1, a2, b1, b2, c1, c2, h1, h2, one_div_sqrt3]
    generalize besselJL (2 / 3) (airyLogZeta w) = A
    generalize besselJL (-(2 / 3)) (airyLogZeta w) = B
    generalize cexp (-w) = p at *
    generalize cexp w = q at *
    generalize ((√3 : ℝ) : ℂ) = r at *
    clear u1 u2 u3 u4 a1 a2 b1 b2 c1 c2 h1 h2
    grind

end Azurite.DLMF
