/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section7

@[expose] public section

/-!
# DLMF §12.7(iv): Confluent hypergeometric functions

`kummerU a b z` is Kummer's `U(a, b, z)`: 13.2.42,
`U(a, b, z) = Γ(1 − b)/Γ(a − b + 1) M(a, b, z) + Γ(b − 1)/Γ(a) z^{1−b}M(a − b + 1, 2 − b, z)`, for `b ∉ ℤ`, and its limit in `b` for `b ∈ ℤ`
(not used in this section, where `b = ½, 3/2`). `whittakerW` is 13.14.3. `kummerUL`, `whittakerWL` are the same functions on the logarithmic surface, `z = eʷ`.

* 12.7.12, 12.7.13: the first forms are the definitions of `u₁`, `u₂`; the second follow from `pcu_mul_I`.
* 12.7.14: on the surface for every `z = eʷ` (`dlmf_12_7_14_L`); principal values for `−½π < ph z ≤ ½π`, the first form also at `z = 0`.
* "`z` cannot be replaced simply by `−z`": the right-hand side with principal values is even in `z`, and `U(a, x) ≠ U(a, −x)`; `dlmf_12_7_14_not_neg`.
* 7.18.10, deferred in §7.18.
-/

open Complex Set Filter Topology
open scoped Real

namespace Azurite.DLMF

/-! ### Kummer's `U` and Whittaker's `W` -/

/-- The right side of 13.2.42 with `q` in place of `z^{1−b}`. -/
noncomputable def kummerUPre (a b z q : ℂ) : ℂ :=
  Gamma (1 - b) / Gamma (a - b + 1) * kummerM a b z + Gamma (b - 1) / Gamma a * q * kummerM (a - b + 1) (2 - b) z

open Classical in
/-- **DLMF 13.2.42**: Kummer's function `U(a, b, z)`, principal value (for `b ∈ ℤ`: the limit in `b`). -/
noncomputable def kummerU (a b z : ℂ) : ℂ :=
  if ∃ n : ℤ, b = n then limUnder (𝓝[≠] b) fun β => kummerUPre a β z (z ^ (1 - β)) else kummerUPre a b z (z ^ (1 - b))

open Classical in
/-- `U(a, b, eʷ)` on the logarithmic surface. -/
noncomputable def kummerUL (a b w : ℂ) : ℂ :=
  if ∃ n : ℤ, b = n then limUnder (𝓝[≠] b) fun β => kummerUPre a β (cexp w) (cexp ((1 - β) * w)) else kummerUPre a b (cexp w) (cexp ((1 - b) * w))

/-- **DLMF 13.14.3**: Whittaker's function `W_{κ,μ}(z) = e^{−½z}z^{½+μ}U(½ + μ − κ, 1 + 2μ, z)`. -/
noncomputable def whittakerW (κ μ z : ℂ) : ℂ := cexp (-z / 2) * z ^ (1 / 2 + μ) * kummerU (1 / 2 + μ - κ) (1 + 2 * μ) z

/-- `W_{κ,μ}(eʷ)` on the logarithmic surface. -/
noncomputable def whittakerWL (κ μ w : ℂ) : ℂ := cexp (-cexp w / 2) * cexp ((1 / 2 + μ) * w) * kummerUL (1 / 2 + μ - κ) (1 + 2 * μ) w

theorem kummerUL_log (a b : ℂ) {z : ℂ} (hz : z ≠ 0) : kummerUL a b (log z) = kummerU a b z := by
  simp only [kummerUL, kummerU, cpow_def_of_ne_zero hz, Complex.exp_log hz, mul_comm (log z)]

theorem whittakerWL_log (κ μ : ℂ) {z : ℂ} (hz : z ≠ 0) : whittakerWL κ μ (log z) = whittakerW κ μ z := by
  rw [whittakerWL, whittakerW, kummerUL_log _ _ hz, Complex.exp_log hz, cpow_def_of_ne_zero hz, mul_comm (log z)]

theorem half_odd_ne_int (k n : ℤ) : (k : ℂ) + 1 / 2 ≠ n := fun h => by
  have h1 : ((2 * k + 1 : ℤ) : ℂ) = ((2 * n : ℤ) : ℂ) := by push_cast; linear_combination 2 * h
  have h2 : 2 * k + 1 = 2 * n := by exact_mod_cast h1
  omega

theorem kummer_b_not_int : (¬ ∃ n : ℤ, (1 / 2 : ℂ) = n) ∧ ¬ ∃ n : ℤ, (3 / 2 : ℂ) = n :=
  ⟨fun ⟨n, h⟩ => half_odd_ne_int 0 n (by rw [← h]; norm_num), fun ⟨n, h⟩ => half_odd_ne_int 1 n (by rw [← h]; norm_num)⟩

/-! ### 12.7.12, 12.7.13 -/

/-- **DLMF 12.7.12**: `u₁(a, z) = e^{−¼z²}M(½a + ¼, ½, ½z²) = e^{¼z²}M(−½a + ¼, ½, −½z²)`. -/
theorem dlmf_12_7_12 (a z : ℂ) : pcu1 a z = cexp (-(1 / 4) * z ^ 2) * kummerM (1 / 2 * a + 1 / 4) (1 / 2) (1 / 2 * z ^ 2) ∧
    pcu1 a z = cexp (1 / 4 * z ^ 2) * kummerM (-(1 / 2) * a + 1 / 4) (1 / 2) (-(1 / 2) * z ^ 2) := by
  constructor
  · rw [pcu1]; congr 2 <;> ring
  · rw [(pcu_mul_I a z).1, pcu1, mul_pow, I_sq]; congr 2 <;> ring

/-- **DLMF 12.7.13**: `u₂(a, z) = ze^{−¼z²}M(½a + ¾, 3/2, ½z²) = ze^{¼z²}M(−½a + ¾, 3/2, −½z²)`. -/
theorem dlmf_12_7_13 (a z : ℂ) : pcu2 a z = z * cexp (-(1 / 4) * z ^ 2) * kummerM (1 / 2 * a + 3 / 4) (3 / 2) (1 / 2 * z ^ 2) ∧
    pcu2 a z = z * cexp (1 / 4 * z ^ 2) * kummerM (-(1 / 2) * a + 3 / 4) (3 / 2) (-(1 / 2) * z ^ 2) := by
  constructor
  · rw [pcu2, mul_assoc]; congr 3 <;> ring
  · rw [(pcu_mul_I a z).2, pcu2, mul_pow, I_sq, show -(1 / 4 * (-1 * z ^ 2)) = 1 / 4 * z ^ 2 by ring, show 1 / 2 * (-1 * z ^ 2) = -(1 / 2) * z ^ 2 by ring,
      show -a / 2 + 3 / 4 = -(1 / 2) * a + 3 / 4 by ring]
    linear_combination (-(z * cexp (1 / 4 * z ^ 2) * kummerM (-(1 / 2) * a + 3 / 4) (3 / 2) (-(1 / 2) * z ^ 2))) * I_sq

/-! ### 12.7.14 -/

theorem Gamma_neg_half : Gamma (-(1 / 2) : ℂ) = -2 * √π := by
  have h := Complex.Gamma_add_one (-(1 / 2)) (by norm_num)
  have hG : Gamma (1 / 2 : ℂ) = √π := by
    rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]; push_cast; rfl
  rw [show (-(1 / 2) + 1 : ℂ) = 1 / 2 by norm_num, hG] at h
  linear_combination 2 * h

/-- 12.7.14 with `q` in place of `(½z²)^{½}`. -/
theorem pcfU_eq_kummerUPre (a z : ℂ) : pcfU a z = 2 ^ (-(1 / 4) - 1 / 2 * a) * cexp (-(1 / 4) * z ^ 2) *
    kummerUPre (1 / 2 * a + 1 / 4) (1 / 2) (1 / 2 * z ^ 2) (z / (√2 : ℝ)) := by
  have h20 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hs := sqrt_two_sq_c
  have hs0 := sqrt_two_ne_zero_c
  have hG : Gamma (1 / 2 : ℂ) = √π := by
    rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]; push_cast; rfl
  have hT0 : (2 : ℂ) ^ (a / 2 - 1 / 4) ≠ 0 := fun h => h20 ((cpow_eq_zero_iff _ _).1 h).1
  have h2 : (2 : ℂ) ^ (1 / 2 : ℂ) = (√2 : ℝ) := by simpa using two_cpow_half_int 1
  have e1 : (2 : ℂ) ^ (a / 2 + 1 / 4) = (2 : ℂ) ^ (a / 2 - 1 / 4) * (√2 : ℝ) := by rw [← h2, ← cpow_add _ _ h20]; congr 1; ring
  have e2 : (2 : ℂ) ^ (-(1 / 4) - 1 / 2 * a) = ((2 : ℂ) ^ (a / 2 - 1 / 4) * (√2 : ℝ))⁻¹ := by rw [← e1, ← cpow_neg]; congr 1; ring
  rw [kummerUPre, pcfU, pcfU0, pcfU1, pcu1, pcu2, e2, e1, show (1 - 1 / 2 : ℂ) = 1 / 2 by norm_num, show (1 / 2 - 1 : ℂ) = -(1 / 2) by norm_num, Gamma_neg_half, hG,
    show (2 - 1 / 2 : ℂ) = 3 / 2 by norm_num, show 1 / 2 * a + 1 / 4 - 1 / 2 + 1 = a / 2 + 3 / 4 by ring, show 1 / 2 * a + 1 / 4 = a / 2 + 1 / 4 by ring,
    show 3 / 4 + a / 2 = a / 2 + 3 / 4 by ring, show 1 / 4 + a / 2 = a / 2 + 1 / 4 by ring, show -(1 / 4) * z ^ 2 = -(1 / 4 * z ^ 2) by ring]
  generalize (2 : ℂ) ^ (a / 2 - 1 / 4) = T at *
  simp only [div_eq_mul_inv, mul_inv]
  generalize kummerM _ (1 * 2⁻¹) _ = M₁
  generalize kummerM _ (3 * 2⁻¹) _ = M₂
  generalize (Gamma _)⁻¹ = G₁
  generalize (Gamma _)⁻¹ = G₂
  generalize ((√2 : ℝ) : ℂ) = s at *
  have hi : s⁻¹ * s⁻¹ = 1 / 2 := by rw [← mul_inv, ← sq, hs]; norm_num
  linear_combination (2 * √π * T⁻¹ * G₂ * z * cexp (-(1 * 4⁻¹ * z ^ 2)) * M₂) * hi

/-- `U(a + ½, 3/2, z) = z^{−½}U(a, ½, z)`, a case of 13.2.40. -/
theorem kummerUPre_half (a z : ℂ) {q : ℂ} (hq : q ≠ 0) : q * kummerUPre (a + 1 / 2) (3 / 2) z q⁻¹ = kummerUPre a (1 / 2) z q := by
  rw [kummerUPre, kummerUPre, show a + 1 / 2 - 3 / 2 + 1 = a by ring, show (2 - 3 / 2 : ℂ) = 1 / 2 by norm_num, show (1 - 3 / 2 : ℂ) = 1 / 2 - 1 by norm_num,
    show (3 / 2 - 1 : ℂ) = 1 - 1 / 2 by norm_num, show a - 1 / 2 + 1 = a + 1 / 2 by ring, show (2 - 1 / 2 : ℂ) = 3 / 2 by norm_num]
  linear_combination (Gamma (1 - 1 / 2) / Gamma (a + 1 / 2) * kummerM a (1 / 2) z) * mul_inv_cancel₀ hq

theorem exp_two_mul_sub_log_two (w : ℂ) : cexp (2 * w - Real.log 2) = 1 / 2 * cexp w ^ 2 ∧ cexp (1 / 2 * (2 * w - Real.log 2)) = cexp w / (√2 : ℝ) := by
  have h : cexp (Real.log 2) = 2 := by rw [← ofReal_exp, Real.exp_log two_pos]; simp
  have h' : cexp (Real.log 2 / 2) = (√2 : ℝ) := by
    rw [show (Real.log 2 / 2 : ℂ) = ((Real.log 2 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_exp, ← Real.log_sqrt two_pos.le, Real.exp_log (by positivity)]
  constructor
  · rw [Complex.exp_sub, two_mul, Complex.exp_add, h]; ring
  · rw [show 1 / 2 * (2 * w - Real.log 2) = w - Real.log 2 / 2 by ring, Complex.exp_sub, h']

/-- **DLMF 12.7.14** on the surface, `z = eʷ`, `½z² = e^{2w − ln 2}`, for every `w ∈ ℂ`:
`U(a, z) = 2^{−¼−½a}e^{−¼z²}U(½a + ¼, ½, ½z²) = 2^{−¾−½a}ze^{−¼z²}U(½a + ¾, 3/2, ½z²) = 2^{−½a}z^{−½}W_{−½a,±¼}(½z²)`. -/
theorem dlmf_12_7_14_L (a w : ℂ) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) :
    pcfU a (cexp w) = 2 ^ (-(1 / 4) - 1 / 2 * a) * cexp (-(1 / 4) * cexp w ^ 2) * kummerUL (1 / 2 * a + 1 / 4) (1 / 2) (2 * w - Real.log 2) ∧
    pcfU a (cexp w) = 2 ^ (-(3 / 4) - 1 / 2 * a) * cexp w * cexp (-(1 / 4) * cexp w ^ 2) * kummerUL (1 / 2 * a + 3 / 4) (3 / 2) (2 * w - Real.log 2) ∧
    pcfU a (cexp w) = 2 ^ (-(1 / 2) * a) * cexp (-(1 / 2) * w) * whittakerWL (-(1 / 2) * a) (σ * (1 / 4)) (2 * w - Real.log 2) := by
  obtain ⟨x1, x2⟩ := exp_two_mul_sub_log_two w
  have h20 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hs := sqrt_two_sq_c
  have hs0 := sqrt_two_ne_zero_c
  have hq0 : cexp w / (√2 : ℝ) ≠ 0 := div_ne_zero (Complex.exp_ne_zero w) hs0
  have h2 : (2 : ℂ) ^ (1 / 2 : ℂ) = (√2 : ℝ) := by simpa using two_cpow_half_int 1
  have k1 : pcfU a (cexp w) = 2 ^ (-(1 / 4) - 1 / 2 * a) * cexp (-(1 / 4) * cexp w ^ 2) * kummerUL (1 / 2 * a + 1 / 4) (1 / 2) (2 * w - Real.log 2) := by
    rw [kummerUL, ite_eq_right kummer_b_not_int.1, x1, show (1 - 1 / 2 : ℂ) = 1 / 2 by norm_num, x2]; exact pcfU_eq_kummerUPre a _
  have k2 : cexp w / (√2 : ℝ) * kummerUL (1 / 2 * a + 3 / 4) (3 / 2) (2 * w - Real.log 2) = kummerUL (1 / 2 * a + 1 / 4) (1 / 2) (2 * w - Real.log 2) := by
    rw [kummerUL, kummerUL, ite_eq_right kummer_b_not_int.1, ite_eq_right kummer_b_not_int.2, x1, show (1 - 1 / 2 : ℂ) = 1 / 2 by norm_num, x2,
      show (1 - 3 / 2) * (2 * w - Real.log 2) = -(1 / 2 * (2 * w - Real.log 2)) by ring, Complex.exp_neg, x2, ← kummerUPre_half _ _ hq0,
      show 1 / 2 * a + 1 / 4 + 1 / 2 = 1 / 2 * a + 3 / 4 by ring]
  have e3 : (2 : ℂ) ^ (-(1 / 4) - 1 / 2 * a) = 2 ^ (-(3 / 4) - 1 / 2 * a) * (√2 : ℝ) := by rw [← h2, ← cpow_add _ _ h20]; congr 1; ring
  have hl : (2 : ℂ) = cexp (Real.log 2) := by rw [← ofReal_exp, Real.exp_log two_pos]; simp
  have hc (x : ℂ) : (2 : ℂ) ^ x = cexp (Real.log 2 * x) := by rw [cpow_def_of_ne_zero h20, ← ofReal_ofNat, ofReal_log two_pos.le]
  have k3 : pcfU a (cexp w) = 2 ^ (-(3 / 4) - 1 / 2 * a) * cexp w * cexp (-(1 / 4) * cexp w ^ 2) * kummerUL (1 / 2 * a + 3 / 4) (3 / 2) (2 * w - Real.log 2) := by
    rw [k1, ← k2, e3]; field_simp
  refine ⟨k1, k3, ?_⟩
  rcases hσ with rfl | rfl
  · have e : (2 : ℂ) ^ (-(3 / 4) - 1 / 2 * a) * cexp w = 2 ^ (-(1 / 2) * a) * cexp (-(1 / 2) * w) * cexp ((1 / 2 + 1 / 4) * (2 * w - Real.log 2)) := by
      rw [hc, hc, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [k3, whittakerWL, x1, one_mul, show 1 / 2 + 1 / 4 - -(1 / 2) * a = 1 / 2 * a + 3 / 4 by ring, show (1 + 2 * (1 / 4) : ℂ) = 3 / 2 by norm_num, e,
      show -(1 / 2 * cexp w ^ 2) / 2 = -(1 / 4) * cexp w ^ 2 by ring]
    ring
  · have e : (2 : ℂ) ^ (-(1 / 4) - 1 / 2 * a) = 2 ^ (-(1 / 2) * a) * cexp (-(1 / 2) * w) * cexp ((1 / 2 + -1 * (1 / 4)) * (2 * w - Real.log 2)) := by
      rw [hc, hc, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [k1, whittakerWL, x1, show 1 / 2 + -1 * (1 / 4) - -(1 / 2) * a = 1 / 2 * a + 1 / 4 by ring, show (1 + 2 * (-1 * (1 / 4)) : ℂ) = 1 / 2 by norm_num, e,
      show -(1 / 2 * cexp w ^ 2) / 2 = -(1 / 4) * cexp w ^ 2 by ring]
    ring

/-- `ln(½z²) = 2 ln z − ln 2` for `−½π < ph z ≤ ½π`. -/
theorem log_half_sq {z : ℂ} (hz : z ≠ 0) (h1 : -(π / 2) < arg z) (h2 : arg z ≤ π / 2) : log (1 / 2 * z ^ 2) = 2 * log z - Real.log 2 := by
  have e : 1 / 2 * z ^ 2 = cexp (2 * log z - Real.log 2) := by rw [(exp_two_mul_sub_log_two _).1, Complex.exp_log hz]
  have hi : (2 * log z - Real.log 2).im = 2 * arg z := by simp [log_im]
  rw [e, Complex.log_exp] <;> rw [hi] <;> linarith

/-- **DLMF 12.7.14**, first form, principal values: `U(a, z) = 2^{−¼−½a}e^{−¼z²}U(½a + ¼, ½, ½z²)`, `−½π < ph z ≤ ½π` or `z = 0`. -/
theorem dlmf_12_7_14 (a : ℂ) {z : ℂ} (h1 : -(π / 2) < arg z) (h2 : arg z ≤ π / 2) :
    pcfU a z = 2 ^ (-(1 / 4) - 1 / 2 * a) * cexp (-(1 / 4) * z ^ 2) * kummerU (1 / 2 * a + 1 / 4) (1 / 2) (1 / 2 * z ^ 2) := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [pcfU_eq_kummerUPre, kummerU, ite_eq_right kummer_b_not_int.1]; norm_num
  · have h := (dlmf_12_7_14_L a (log z) (Or.inl rfl)).1
    rwa [← log_half_sq hz h1 h2, kummerUL_log _ _ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hz)), Complex.exp_log hz] at h

/-- **DLMF 12.7.14**, the other forms, principal values:
`U(a, z) = 2^{−¾−½a}ze^{−¼z²}U(½a + ¾, 3/2, ½z²) = 2^{−½a}z^{−½}W_{−½a,±¼}(½z²)`, `−½π < ph z ≤ ½π`, `z ≠ 0`. -/
theorem dlmf_12_7_14' (a : ℂ) {z : ℂ} (hz : z ≠ 0) (h1 : -(π / 2) < arg z) (h2 : arg z ≤ π / 2) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) :
    pcfU a z = 2 ^ (-(3 / 4) - 1 / 2 * a) * z * cexp (-(1 / 4) * z ^ 2) * kummerU (1 / 2 * a + 3 / 4) (3 / 2) (1 / 2 * z ^ 2) ∧
    pcfU a z = 2 ^ (-(1 / 2) * a) * z ^ (-(1 / 2) : ℂ) * whittakerW (-(1 / 2) * a) (σ * (1 / 4)) (1 / 2 * z ^ 2) := by
  obtain ⟨-, k1, k2⟩ := dlmf_12_7_14_L a (log z) hσ
  have hq : 1 / 2 * z ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hz)
  rw [← log_half_sq hz h1 h2, Complex.exp_log hz] at k1 k2
  rw [kummerUL_log _ _ hq] at k1
  rw [whittakerWL_log _ _ hq, mul_comm (-(1 / 2)) (log z), ← cpow_def_of_ne_zero hz] at k2
  exact ⟨k1, k2⟩

/-- "`z` cannot be replaced simply by `−z`": 12.7.14 with principal values fails at `−x` for every `x > 0`, `a ≥ 0`. -/
theorem dlmf_12_7_14_not_neg {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) :
    pcfU a (-x) ≠ 2 ^ (-(1 / 4) - 1 / 2 * a : ℂ) * cexp (-(1 / 4) * (-x) ^ 2) * kummerU (1 / 2 * a + 1 / 4) (1 / 2) (1 / 2 * (-x) ^ 2) := by
  have hp := Real.pi_pos
  have h := dlmf_12_7_14 a (z := x) (by rw [arg_ofReal_of_nonneg hx.le]; linarith) (by rw [arg_ofReal_of_nonneg hx.le]; linarith)
  rw [neg_sq, ← h, ← ofReal_neg, (pcf_ofReal a x).1, (pcf_ofReal a (-x)).1, Ne, ofReal_inj]
  exact (pcfUr_strictAnti ha (by linarith : -x < x)).ne'

/-- **DLMF 7.18.10**: `iⁿerfc(z) = (e^{−z²}/(2ⁿ√π))U(½n + ½, ½, z²)`, `n = −1, 0, 1, …`, `−½π < ph z ≤ ½π` or `z = 0`. -/
theorem dlmf_7_18_10 {n : ℤ} (hn : -1 ≤ n) {z : ℂ} (h1 : -(π / 2) < arg z) (h2 : arg z ≤ π / 2) :
    ierfc n z = cexp (-z ^ 2) / (2 ^ n * √π) * kummerU (1 / 2 * n + 1 / 2) (1 / 2) (z ^ 2) := by
  have hs := sqrt_two_sq_c
  have hs0 := sqrt_two_ne_zero_c
  have hp0 : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have ha : arg (z * (√2 : ℝ)) = arg z := by rw [mul_comm, arg_ofReal_mul (by positivity)]
  have hx : cexp (-z ^ 2 / 2) * cexp (-(1 / 4) * (z * (√2 : ℝ)) ^ 2) = cexp (-z ^ 2) := by
    rw [← Complex.exp_add, mul_pow, hs]; congr 1; ring
  have hc : ((√((2 : ℝ) ^ (n - 1) * π) : ℝ) : ℂ) = ((√2 : ℝ) : ℂ) ^ (n - 1) * √π := by
    have : √((2 : ℝ) ^ (n - 1) * π) = √2 ^ (n - 1) * √π := by
      rw [Real.sqrt_mul (by positivity)]; congr 1
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_zpow, Real.mul_self_sqrt (by norm_num)]
    rw [this]; push_cast; rfl
  have hp : (2 : ℂ) ^ (-(1 / 4) - 1 / 2 * ((n : ℂ) + 1 / 2)) = ((√2 : ℝ) : ℂ) ^ (-(n + 1)) := by
    rw [← two_cpow_half_int]; congr 1; push_cast; ring
  have h2n : (2 : ℂ) ^ n = ((√2 : ℝ) : ℂ) ^ (n - 1) * ((√2 : ℝ) : ℂ) ^ (n + 1) := by
    rw [← zpow_add₀ hs0, show n - 1 + (n + 1) = (2 : ℕ) * n by push_cast; ring, zpow_mul, zpow_natCast, hs]
  rw [dlmf_7_18_11 hn, dlmf_12_7_14 _ (by rw [ha]; exact h1) (by rw [ha]; exact h2), hc, hp, h2n, ← hx, zpow_neg,
    show 1 / 2 * ((n : ℂ) + 1 / 2) + 1 / 4 = 1 / 2 * n + 1 / 2 by ring, show 1 / 2 * (z * (√2 : ℝ)) ^ 2 = z ^ 2 by rw [mul_pow, hs]; ring]
  simp only [div_eq_mul_inv, mul_inv]
  ring

end Azurite.DLMF
