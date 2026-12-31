/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter6.Section18
public import Azurite.Texts.DLMF.Chapter6.Section18Miller

@[expose] public section

/-!
# Acton's integrals 6.18.1 for `z = x > 0`

`A_n`, `B_n`, `C_n` as real numbers, the inequalities `A_m² ≤ B_mC_{m+1}`, `2mB_m² ≤ xA_mC_m` (Cauchy–Schwarz), the weights `p_n, q_n, r_n` of the
ratio recursion and their comparison (`acton_weights_compare`), `p_n → 0` and `N^kC_N → 0`. Used in `Section18ActonMiller.lean`.
-/

open Complex Set MeasureTheory Filter Topology
open scoped Real

namespace Azurite.DLMF

/-! ### The integrals for `z = x > 0` -/

/-- `∫₀^∞e^{−xt}φ(t)dt`. -/
noncomputable def lapReal (x : ℝ) (φ : ℝ → ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * φ t

/-- `A_n`, `B_n`, `C_n` for `z = x`. -/
noncomputable def actonAr (x : ℝ) (n : ℕ) : ℝ := lapReal x fun t => t / (1 + t ^ 2) * actonU t ^ n
@[inherit_doc actonAr]
noncomputable def actonBr (x : ℝ) (n : ℕ) : ℝ := lapReal x fun t => 1 / (1 + t ^ 2) * actonU t ^ n
@[inherit_doc actonAr]
noncomputable def actonCr (x : ℝ) (n : ℕ) : ℝ := lapReal x fun t => actonU t ^ n

theorem lapReal_cast (x : ℝ) (φ : ℝ → ℝ) : ((lapReal x φ : ℝ) : ℂ) = ∫ t in Ioi (0 : ℝ), cexp (-((x : ℂ) * t)) * ((φ t : ℝ) : ℂ) := by
  rw [lapReal, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  push_cast; rfl

theorem actonAr_eq (x : ℝ) (n : ℕ) : ((actonAr x n : ℝ) : ℂ) = actonA n x := lapReal_cast x _
theorem actonBr_eq (x : ℝ) (n : ℕ) : ((actonBr x n : ℝ) : ℂ) = actonB n x := lapReal_cast x _
theorem actonCr_eq (x : ℝ) (n : ℕ) : ((actonCr x n : ℝ) : ℂ) = actonC n x := lapReal_cast x _

section

variable {x : ℝ} (hx : 0 < x)
include hx

theorem integrableOn_lapReal {φ : ℝ → ℝ} (hφ : Continuous φ) (hb : ∀ t, 0 ≤ t → |φ t| ≤ 1) :
    IntegrableOn (fun t : ℝ => Real.exp (-(x * t)) * φ t) (Ioi 0) := by
  have h := (integrableOn_lapR (z := (x : ℂ)) (by simpa using hx) hφ hb).re
  refine h.congr (Eventually.of_forall fun t => ?_)
  have e : cexp (-((x : ℂ) * t)) * ((φ t : ℝ) : ℂ) = ((Real.exp (-(x * t)) * φ t : ℝ) : ℂ) := by push_cast; rfl
  simp only [e, RCLike.re_to_complex, ofReal_re]

theorem lapReal_pos {φ : ℝ → ℝ} (hφ : Continuous φ) (hb : ∀ t, 0 ≤ t → |φ t| ≤ 1) (hp : ∀ t, 0 < t → 0 < φ t) : 0 < lapReal x φ := by
  have hi := integrableOn_lapReal hx hφ hb
  have hpt : ∀ t ∈ Ioi (0 : ℝ), 0 < Real.exp (-(x * t)) * φ t := fun t ht => mul_pos (Real.exp_pos _) (hp t ht)
  rw [lapReal, setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => (hpt t ht).le) hi]
  have : Ioi (0 : ℝ) ⊆ Function.support fun t : ℝ => Real.exp (-(x * t)) * φ t := fun t ht => (hpt t ht).ne'
  rw [inter_eq_right.2 this, Real.volume_Ioi]; exact ENNReal.zero_lt_top

theorem lapReal_mono {φ ψ : ℝ → ℝ} (hφ : Continuous φ) (hb : ∀ t, 0 ≤ t → |φ t| ≤ 1) (hψ : Continuous ψ) (hb' : ∀ t, 0 ≤ t → |ψ t| ≤ 1)
    (h : ∀ t, 0 < t → φ t ≤ ψ t) : lapReal x φ ≤ lapReal x ψ :=
  setIntegral_mono_on (integrableOn_lapReal hx hφ hb) (integrableOn_lapReal hx hψ hb') measurableSet_Ioi fun t ht =>
    mul_le_mul_of_nonneg_left (h t ht) (Real.exp_pos _).le

/-- The Cauchy–Schwarz inequality in the form needed here. -/
theorem lapReal_cs {f₀ f₁ f₂ : ℝ → ℝ} (c₀ : Continuous f₀) (c₁ : Continuous f₁) (c₂ : Continuous f₂) (b₀ : ∀ t, 0 ≤ t → |f₀ t| ≤ 1)
    (b₁ : ∀ t, 0 ≤ t → |f₁ t| ≤ 1) (b₂ : ∀ t, 0 ≤ t → |f₂ t| ≤ 1) (h : ∀ c t, 0 < t → 0 ≤ f₂ t - 2 * c * f₁ t + c ^ 2 * f₀ t)
    (hpos : 0 < lapReal x f₀) : lapReal x f₁ ^ 2 ≤ lapReal x f₀ * lapReal x f₂ := by
  have i₀ := integrableOn_lapReal hx c₀ b₀
  have i₁ := integrableOn_lapReal hx c₁ b₁
  have i₂ := integrableOn_lapReal hx c₂ b₂
  set c := lapReal x f₁ / lapReal x f₀ with hc
  have i12 : IntegrableOn (fun t : ℝ => Real.exp (-(x * t)) * f₂ t - 2 * c * (Real.exp (-(x * t)) * f₁ t)) (Ioi 0) := i₂.sub (i₁.const_mul _)
  have h1 : 0 ≤ lapReal x f₂ - 2 * c * lapReal x f₁ + c ^ 2 * lapReal x f₀ := by
    have e : lapReal x f₂ - 2 * c * lapReal x f₁ + c ^ 2 * lapReal x f₀ =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * (f₂ t - 2 * c * f₁ t + c ^ 2 * f₀ t) := by
      rw [lapReal, lapReal, lapReal, ← integral_const_mul, ← integral_const_mul, ← integral_sub i₂ (i₁.const_mul _),
        ← integral_add i12 (i₀.const_mul _)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      ring
    rw [e]
    exact setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (Real.exp_pos _).le (h c t ht)
  have e2 : lapReal x f₁ = c * lapReal x f₀ := (div_mul_cancel₀ _ hpos.ne').symm
  rw [e2] at h1 ⊢
  nlinarith

omit hx in
theorem acton_bounds (n : ℕ) (t : ℝ) (ht : 0 ≤ t) : |t / (1 + t ^ 2) * actonU t ^ n| ≤ 1 ∧ |1 / (1 + t ^ 2) * actonU t ^ n| ≤ 1 ∧
    |actonU t ^ n| ≤ 1 := by
  have h0 := pow_nonneg (actonU_nonneg t) n
  have h1 := pow_le_one₀ (n := n) (actonU_nonneg t) (actonU_le_one t)
  have h2 := one_add_sq_pos t
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity)]; exact (mul_le_mul (div_one_add_sq_le ht) h1 h0 zero_le_one).trans (one_mul _).le
  · rw [abs_of_nonneg (by positivity)]; exact (mul_le_mul (one_div_one_add_sq_le t) h1 h0 zero_le_one).trans (one_mul _).le
  · rwa [abs_of_nonneg h0]

omit hx in
theorem acton_continuous (n : ℕ) : Continuous (fun t : ℝ => t / (1 + t ^ 2) * actonU t ^ n) ∧
    Continuous (fun t : ℝ => 1 / (1 + t ^ 2) * actonU t ^ n) ∧ Continuous (fun t : ℝ => actonU t ^ n) :=
  ⟨continuous_div_one_add_sq.mul (continuous_actonU.pow n), continuous_one_div_one_add_sq.mul (continuous_actonU.pow n), continuous_actonU.pow n⟩

omit hx in
theorem actonU_pos {t : ℝ} (ht : 0 < t) : 0 < actonU t := by unfold actonU; positivity

theorem acton_pos (n : ℕ) : 0 < actonAr x n ∧ 0 < actonBr x n ∧ 0 < actonCr x n := by
  obtain ⟨c1, c2, c3⟩ := acton_continuous n
  refine ⟨lapReal_pos hx c1 (fun t ht => (acton_bounds n t ht).1) fun t ht => ?_, lapReal_pos hx c2 (fun t ht => (acton_bounds n t ht).2.1) fun t ht => ?_,
    lapReal_pos hx c3 (fun t ht => (acton_bounds n t ht).2.2) fun t ht => ?_⟩ <;>
  · have := pow_pos (actonU_pos ht) n
    positivity

/-- 6.18.2 for `z = x`. -/
theorem acton_rec {n : ℕ} (hn : 1 ≤ n) : actonAr x (n - 1) = actonAr x n + x / (2 * n) * actonCr x n ∧
    actonBr x (n - 1) = (2 * n * actonBr x n + x * actonAr x (n - 1)) / (2 * n - 1) ∧ actonCr x (n - 1) = actonCr x n + actonBr x (n - 1) := by
  obtain ⟨h1, h2, h3⟩ := dlmf_6_18_2 (z := (x : ℂ)) (by simpa using hx) hn
  simp only [← actonAr_eq, ← actonBr_eq, ← actonCr_eq] at h1 h2 h3
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

/-- `A_m² ≤ B_mC_{m+1}`. -/
theorem acton_cs1 (m : ℕ) : actonAr x m ^ 2 ≤ actonBr x m * actonCr x (m + 1) := by
  obtain ⟨c1, c2, -⟩ := acton_continuous m
  refine lapReal_cs hx c2 c1 (acton_continuous (m + 1)).2.2 (fun t ht => (acton_bounds m t ht).2.1) (fun t ht => (acton_bounds m t ht).1)
    (fun t ht => (acton_bounds (m + 1) t ht).2.2) (fun c t _ => ?_) (acton_pos hx m).2.1
  have h0 := pow_nonneg (actonU_nonneg t) m
  have h1 := one_add_sq_pos t
  have e : actonU t ^ (m + 1) - 2 * c * (t / (1 + t ^ 2) * actonU t ^ m) + c ^ 2 * (1 / (1 + t ^ 2) * actonU t ^ m) =
      (t - c) ^ 2 / (1 + t ^ 2) * actonU t ^ m := by rw [pow_succ (actonU t) m]; nth_rewrite 2 [actonU]; field_simp; ring
  rw [e]; positivity

/-- `2mB_m² ≤ xA_mC_m`, `m ≥ 1`. -/
theorem acton_cs2 {m : ℕ} (hm : 1 ≤ m) : 2 * m * actonBr x m ^ 2 ≤ x * (actonAr x m * actonCr x m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨c1, c2, -⟩ := acton_continuous (k + 1)
  have c0 := (acton_continuous k).1
  have hD : lapReal x (fun t => t / (1 + t ^ 2) * actonU t ^ k - t / (1 + t ^ 2) * actonU t ^ (k + 1)) = actonAr x k - actonAr x (k + 1) := by
    rw [actonAr, actonAr, lapReal, lapReal, lapReal, ← integral_sub (integrableOn_lapReal hx c0 fun t ht => (acton_bounds k t ht).1)
      (integrableOn_lapReal hx c1 fun t ht => (acton_bounds (k + 1) t ht).1)]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
  have h := lapReal_cs hx (f₂ := fun t => t / (1 + t ^ 2) * actonU t ^ k - t / (1 + t ^ 2) * actonU t ^ (k + 1)) c1 c2 (c0.sub c1)
    (fun t ht => (acton_bounds (k + 1) t ht).1) (fun t ht => (acton_bounds (k + 1) t ht).2.1) (fun t ht => by
      obtain ⟨a1, a2⟩ := abs_le.1 (acton_bounds k t ht).1
      have h0 := pow_nonneg (actonU_nonneg t) (k + 1)
      have h1 := pow_le_pow_of_le_one (actonU_nonneg t) (actonU_le_one t) (show k ≤ k + 1 by omega)
      have h2 := one_add_sq_pos t
      have h3 : 0 ≤ t / (1 + t ^ 2) := by positivity
      have h4 := mul_le_mul_of_nonneg_left h1 h3
      have h5 := mul_nonneg h3 h0
      rw [abs_of_nonneg (by linarith)]; linarith) (fun c t ht => by
      have h0 := pow_nonneg (actonU_nonneg t) k
      have h1 := one_add_sq_pos t
      have e : t / (1 + t ^ 2) * actonU t ^ k - t / (1 + t ^ 2) * actonU t ^ (k + 1) - 2 * c * (1 / (1 + t ^ 2) * actonU t ^ (k + 1)) +
          c ^ 2 * (t / (1 + t ^ 2) * actonU t ^ (k + 1)) = t * (1 - c * t) ^ 2 / (1 + t ^ 2) ^ 2 * actonU t ^ k := by
        rw [pow_succ (actonU t) k]
        generalize actonU t ^ k = w
        rw [actonU]; field_simp; ring
      rw [e]; positivity) (acton_pos hx (k + 1)).1
  rw [hD] at h
  have hr := (acton_rec hx hm).1
  rw [Nat.add_sub_cancel] at hr
  rw [hr, add_sub_cancel_left] at h
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  change actonBr x (k + 1) ^ 2 ≤ actonAr x (k + 1) * (x / (2 * ((k + 1 : ℕ) : ℝ)) * actonCr x (k + 1)) at h
  calc _ ≤ 2 * ((k + 1 : ℕ) : ℝ) * (actonAr x (k + 1) * (x / (2 * ((k + 1 : ℕ) : ℝ)) * actonCr x (k + 1))) := by gcongr
    _ = _ := by field_simp

/-! ### The weights -/

/-- `p_n = zC_n/(2nA_{n−1})`. -/
noncomputable def actonP (x : ℝ) (n : ℕ) : ℝ := x * actonCr x n / (2 * n * actonAr x (n - 1))
/-- `q_n = zA_{n−1}/((2n−1)B_{n−1})`. -/
noncomputable def actonQ (x : ℝ) (n : ℕ) : ℝ := x * actonAr x (n - 1) / ((2 * n - 1) * actonBr x (n - 1))
/-- `r_n = B_{n−1}/C_{n−1}`. -/
noncomputable def actonR (x : ℝ) (n : ℕ) : ℝ := actonBr x (n - 1) / actonCr x (n - 1)

theorem acton_weights {n : ℕ} (hn : 1 ≤ n) : 0 ≤ actonP x n ∧ 0 ≤ actonQ x n ∧ 0 ≤ actonR x n ∧ 1 - actonP x n = actonAr x n / actonAr x (n - 1) ∧
    1 - actonQ x n = 2 * n * actonBr x n / ((2 * n - 1) * actonBr x (n - 1)) ∧ 1 - actonR x n = actonCr x n / actonCr x (n - 1) := by
  obtain ⟨a, b, c⟩ := acton_pos hx n
  obtain ⟨a', b', c'⟩ := acton_pos hx (n - 1)
  obtain ⟨r1, r2, r3⟩ := acton_rec hx hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (0 : ℝ) < 2 * n - 1 := by linarith
  refine ⟨by rw [actonP]; positivity, by rw [actonQ]; positivity, by rw [actonR]; positivity, ?_, ?_, ?_⟩
  · rw [actonP, eq_div_iff a'.ne', sub_mul, one_mul, div_mul_eq_mul_div, mul_div_mul_right _ _ a'.ne']
    rw [r1]; ring
  · rw [eq_div_iff (by positivity), sub_mul, one_mul, actonQ, div_mul_cancel₀ _ (by positivity)]
    rw [eq_div_iff hn2.ne'] at r2; linarith
  · rw [actonR, eq_div_iff c'.ne', sub_mul, one_mul, div_mul_cancel₀ _ c'.ne']; linarith

theorem acton_weights_le_one {n : ℕ} (hn : 1 ≤ n) : actonP x n ∈ Icc (0 : ℝ) 1 ∧ actonQ x n ∈ Icc (0 : ℝ) 1 ∧ actonR x n ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := acton_weights hx hn
  obtain ⟨a, b, c⟩ := acton_pos hx n
  obtain ⟨a', b', c'⟩ := acton_pos hx (n - 1)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (0 : ℝ) < 2 * n - 1 := by linarith
  have k4 : 0 ≤ 1 - actonP x n := by rw [h4]; positivity
  have k5 : 0 ≤ 1 - actonQ x n := by rw [h5]; positivity
  have k6 : 0 ≤ 1 - actonR x n := by rw [h6]; positivity
  exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩, h3, by linarith⟩

/-- `q ≤ 2p`, `r ≤ (3/2)q`, `r ≥ 1/(1 + 4n²/x²)`. -/
theorem acton_weights_compare {n : ℕ} (hn : 2 ≤ n) : actonQ x n ≤ 2 * actonP x n ∧ actonR x n ≤ 3 / 2 * actonQ x n ∧
    1 / (1 + 4 * n ^ 2 / x ^ 2) ≤ actonR x n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have hm : 1 ≤ m := by omega
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨-, -, c1⟩ := acton_pos hx (m + 1)
  obtain ⟨a, b, c⟩ := acton_pos hx m
  have s1 := acton_cs1 hx m
  have s2 := acton_cs2 hx hm
  obtain ⟨r1, -, r3⟩ := acton_rec hx (show 1 ≤ m + 1 by omega)
  obtain ⟨a1, -, -⟩ := acton_pos hx (m + 1)
  rw [actonP, actonQ, actonR]
  rw [Nat.add_sub_cancel] at r1 r3 ⊢
  set A := actonAr x m
  set B := actonBr x m
  set C := actonCr x m
  set C' := actonCr x (m + 1)
  push_cast at r1 ⊢
  have e1 : (2 : ℝ) * (m + 1) - 1 = 2 * m + 1 := by ring
  rw [e1]
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (m + 1 : ℝ) * A ^ 2 ≤ (2 * m + 1) * (B * C') := mul_le_mul (by linarith) s1 (sq_nonneg _) (by linarith)
    calc x * A * (2 * (m + 1) * A) = 2 * x * ((m + 1) * A ^ 2) := by ring
      _ ≤ 2 * x * ((2 * m + 1) * (B * C')) := by gcongr
      _ = _ := by ring
  · rw [← mul_div_assoc, div_le_div_iff₀ c (by positivity)]
    have h1 : (2 * m + 1) * B ^ 2 ≤ 3 / 2 * (2 * m * B ^ 2) := by nlinarith [sq_nonneg B]
    calc B * ((2 * m + 1) * B) = (2 * m + 1) * B ^ 2 := by ring
      _ ≤ 3 / 2 * (x * (A * C)) := h1.trans (by gcongr)
      _ = _ := by ring
  · have h1 : x * C' ≤ 2 * (m + 1) * A := by
      have h2 : x / (2 * (m + 1)) * C' ≤ A := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h2; linarith
    have h3 : x ^ 2 * C' ≤ 4 * (m + 1) ^ 2 * B := by
      have h4 : (x * C') ^ 2 ≤ (2 * (m + 1) * A) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      have h5 : x ^ 2 * C' * C' ≤ 4 * (m + 1) ^ 2 * B * C' := by
        calc x ^ 2 * C' * C' = (x * C') ^ 2 := by ring
          _ ≤ 4 * (m + 1) ^ 2 * A ^ 2 := h4.trans (le_of_eq (by ring))
          _ ≤ 4 * (m + 1) ^ 2 * (B * C') := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_right h5 c1
    have h6 : C ≤ (1 + 4 * (m + 1) ^ 2 / x ^ 2) * B := by
      have : C' ≤ 4 * (m + 1) ^ 2 / x ^ 2 * B := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
      rw [r3]; linarith
    rw [div_le_div_iff₀ (by positivity) c, one_mul, mul_comm B]; exact h6

/-- `p_n → 0`. -/
theorem tendsto_actonP : Tendsto (actonP x) atTop (𝓝 0) := by
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := exists_nat_gt (2 / ε)
  have hT0 : (0 : ℝ) < T := lt_trans (by positivity) hT
  have hTε : 1 / (1 + (T : ℝ) ^ 2) ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 2 < ε * T := by rwa [div_lt_iff₀ hε, mul_comm] at hT
    nlinarith [sq_nonneg ((T : ℝ) - 1)]
  have hmono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : actonU s ≤ actonU t := by
    rw [actonU, actonU, div_le_div_iff₀ (one_add_sq_pos s) (one_add_sq_pos t)]; nlinarith
  set u := actonU T
  set v := actonU (T + 1)
  have hv0 : 0 < v := actonU_pos (by positivity)
  have huv : u < v := by
    simp only [u, v]; rw [actonU, actonU, div_lt_div_iff₀ (one_add_sq_pos _) (one_add_sq_pos _)]; nlinarith
  -- lower bound of `A_n`
  set κ := ∫ t in Ioi ((T : ℝ) + 1), Real.exp (-(x * t)) * (t / (1 + t ^ 2) * actonU t ^ 0)
  have hsub : Ioi ((T : ℝ) + 1) ⊆ Ioi 0 := Ioi_subset_Ioi (by positivity)
  have hi (n : ℕ) := integrableOn_lapReal hx (acton_continuous n).1 fun t ht => (acton_bounds n t ht).1
  have hκ : 0 < κ := by
    have hpt : ∀ t ∈ Ioi ((T : ℝ) + 1), 0 < Real.exp (-(x * t)) * (t / (1 + t ^ 2) * actonU t ^ 0) := fun t ht => by
      have : 0 < t := hsub ht
      rw [pow_zero]; positivity
    rw [setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => (hpt t ht).le) ((hi 0).mono_set hsub)]
    have : Ioi ((T : ℝ) + 1) ⊆ Function.support fun t : ℝ => Real.exp (-(x * t)) * (t / (1 + t ^ 2) * actonU t ^ 0) := fun t ht => (hpt t ht).ne'
    rw [inter_eq_right.2 this, Real.volume_Ioi]; exact ENNReal.zero_lt_top
  have hlow (n : ℕ) : v ^ n * κ ≤ actonAr x n := by
    have h1 : ∫ t in Ioi ((T : ℝ) + 1), Real.exp (-(x * t)) * (t / (1 + t ^ 2) * actonU t ^ n) ≤ actonAr x n :=
      setIntegral_mono_set (hi n) ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
        have h2 := one_add_sq_pos t
        have h3 := pow_nonneg (actonU_nonneg t) n
        have : (0 : ℝ) < t := ht
        simp only [Pi.zero_apply]; positivity) (Eventually.of_forall fun t h => hsub h)
    refine le_trans ?_ h1
    rw [← integral_const_mul]
    refine setIntegral_mono_on (((hi 0).mono_set hsub).const_mul _) ((hi n).mono_set hsub) measurableSet_Ioi fun t ht => ?_
    have h2 := one_add_sq_pos t
    have h3 : 0 < t := hsub ht
    have h4 : v ^ n ≤ actonU t ^ n := pow_le_pow_left₀ hv0.le (hmono (by positivity) (le_of_lt ht)) n
    calc v ^ n * (Real.exp (-(x * t)) * (t / (1 + t ^ 2) * actonU t ^ 0)) = Real.exp (-(x * t)) * (t / (1 + t ^ 2) * v ^ n) := by rw [pow_zero]; ring
      _ ≤ _ := by gcongr
  -- upper bound of `A_n − A_{n+1}`
  have hone : ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) = 1 / x := by
    have := integral_exp_neg_mul_Ioi_zero hx
    simpa [one_div] using this
  have hie : IntegrableOn (fun t : ℝ => Real.exp (-(x * t))) (Ioi 0) := by
    simpa using integrableOn_lapReal hx (φ := fun _ => 1) continuous_const fun _ _ => by simp
  have hup (n : ℕ) : actonAr x n - actonAr x (n + 1) ≤ u ^ n * (1 / x) + 1 / (1 + (T : ℝ) ^ 2) * actonAr x n := by
    rw [← hone, actonAr, actonAr, lapReal, lapReal, ← integral_sub (hi n) (hi (n + 1)), ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hie.const_mul _) ((hi n).const_mul _)]
    refine setIntegral_mono_on ((hi n).sub (hi (n + 1))) ((hie.const_mul _).add ((hi n).const_mul _)) measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    have h2 := one_add_sq_pos t
    have hE := Real.exp_pos (-(x * t))
    have hU0 := pow_nonneg (actonU_nonneg t) n
    have e : Real.exp (-(x * t)) * (t / (1 + t ^ 2) * actonU t ^ n) - Real.exp (-(x * t)) * (t / (1 + t ^ 2) * actonU t ^ (n + 1)) =
        1 / (1 + t ^ 2) * (Real.exp (-(x * t)) * (t / (1 + t ^ 2) * actonU t ^ n)) := by
      rw [pow_succ (actonU t) n]; generalize actonU t ^ n = w; rw [actonU]; field_simp; ring
    rw [e]
    have hg : 0 ≤ Real.exp (-(x * t)) * (t / (1 + t ^ 2) * actonU t ^ n) := by positivity
    rcases le_total t T with h | h
    · have h3 : actonU t ^ n ≤ u ^ n := pow_le_pow_left₀ (actonU_nonneg t) (hmono ht0.le h) n
      have h4 : 1 / (1 + t ^ 2) * (Real.exp (-(x * t)) * (t / (1 + t ^ 2) * actonU t ^ n)) ≤ u ^ n * Real.exp (-(x * t)) := by
        calc _ ≤ 1 * (Real.exp (-(x * t)) * (1 * u ^ n)) := by
              gcongr
              · exact one_div_one_add_sq_le t
              · exact div_one_add_sq_le ht0.le
          _ = _ := by ring
      have : 0 ≤ 1 / (1 + (T : ℝ) ^ 2) * (Real.exp (-(x * t)) * (t / (1 + t ^ 2) * actonU t ^ n)) := by positivity
      linarith
    · have h3 : 1 / (1 + t ^ 2) ≤ 1 / (1 + (T : ℝ) ^ 2) := by gcongr
      have h4 := mul_le_mul_of_nonneg_right h3 hg
      have : 0 ≤ u ^ n * Real.exp (-(x * t)) := mul_nonneg (pow_nonneg (actonU_nonneg _) n) hE.le
      linarith
  have hgeo : Tendsto (fun n : ℕ => (u / v) ^ n * (1 / (x * κ))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (actonU_nonneg _) hv0.le) ((div_lt_one hv0).2 huv)).mul_const (1 / (x * κ))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hgeo.eventually_lt_const (half_pos hε))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨w1, -, -, w4, -, -⟩ := acton_weights hx (show 1 ≤ n + 1 by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg w1]
  have hA := (acton_pos hx n).1
  rw [Nat.add_sub_cancel] at w4
  have h1 : actonP x (n + 1) = (actonAr x n - actonAr x (n + 1)) / actonAr x n := by rw [sub_div, div_self hA.ne', ← w4]; ring
  rw [h1, div_lt_iff₀ hA]
  have h2 : u ^ n * (1 / x) ≤ (u / v) ^ n * (1 / (x * κ)) * actonAr x n := by
    calc u ^ n * (1 / x) = (u / v) ^ n * (1 / (x * κ)) * (v ^ n * κ) := by rw [div_pow]; field_simp
      _ ≤ _ := by have := actonU_nonneg (T : ℝ); have := hlow n; gcongr
  have h3 := mul_lt_mul_of_pos_right (hn₀ n hn) hA
  have h4 := mul_le_mul_of_nonneg_right hTε hA.le
  linarith [hup n]

/-- `C_N` decreases faster than every power of `N`. -/
theorem tendsto_pow_mul_actonCr (k : ℕ) : Tendsto (fun N : ℕ => (N : ℝ) ^ k * actonCr x N) atTop (𝓝 0) := by
  have key (k : ℕ) : ∃ K : ℝ, ∀ N : ℕ, (N : ℝ) ^ k * actonCr x N ≤ K := by
    set M : ℝ := Nat.factorial k * (Nat.factorial (2 * k) * (2 / x) ^ (2 * k) * Real.exp (x / 2))
    have hie : IntegrableOn (fun t : ℝ => Real.exp (-(x / 2 * t))) (Ioi 0) := by
      simpa using integrableOn_lapReal (half_pos hx) (φ := fun _ => 1) continuous_const fun _ _ => by simp
    refine ⟨∫ t in Ioi (0 : ℝ), M * Real.exp (-(x / 2 * t)), fun N => ?_⟩
    rw [actonCr, lapReal, ← integral_const_mul]
    refine setIntegral_mono_on ((integrableOn_lapReal hx (acton_continuous N).2.2 fun t ht => (acton_bounds N t ht).2.2).const_mul _)
      (hie.const_mul _) measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    have h2 := one_add_sq_pos t
    -- `N^kU^N ≤ k!(1 + t²)^k`
    have h3 : (N : ℝ) ^ k * actonU t ^ N ≤ Nat.factorial k * (1 + t ^ 2) ^ k := by
      set y := (N : ℝ) / (1 + t ^ 2) with hy
      have hy0 : 0 ≤ y := by positivity
      have h4 := Real.pow_div_factorial_le_exp y hy0 k
      have h5 : actonU t ^ N ≤ Real.exp (-y) := by
        have h6 : actonU t ≤ Real.exp (-(1 / (1 + t ^ 2))) := by
          have h7 : actonU t = -(1 / (1 + t ^ 2)) + 1 := by rw [actonU]; field_simp; ring
          rw [h7]; exact Real.add_one_le_exp _
        calc actonU t ^ N ≤ Real.exp (-(1 / (1 + t ^ 2))) ^ N := pow_le_pow_left₀ (actonU_nonneg t) h6 N
          _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; rw [hy]; ring
      have hf : (0 : ℝ) < Nat.factorial k := by positivity
      have hU0 := pow_nonneg (actonU_nonneg t) N
      have h8 : y ^ k ≤ Nat.factorial k * Real.exp y := by rwa [div_le_iff₀ hf, mul_comm] at h4
      have h9 : (N : ℝ) ^ k = y ^ k * (1 + t ^ 2) ^ k := by rw [← mul_pow, hy, div_mul_cancel₀ _ h2.ne']
      calc (N : ℝ) ^ k * actonU t ^ N ≤ (Nat.factorial k * Real.exp y) * (1 + t ^ 2) ^ k * Real.exp (-y) := by rw [h9]; gcongr
        _ = Nat.factorial k * (1 + t ^ 2) ^ k * (Real.exp y * Real.exp (-y)) := by ring
        _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    -- `(1 + t²)^k ≤ (1 + t)^{2k} ≤ …e^{xt/2}`
    have h4 : (1 + t ^ 2) ^ k ≤ Nat.factorial (2 * k) * (2 / x) ^ (2 * k) * Real.exp (x / 2) * Real.exp (x / 2 * t) := by
      have h5 : (1 + t ^ 2) ^ k ≤ (1 + t) ^ (2 * k) := by rw [pow_mul]; exact pow_le_pow_left₀ h2.le (by nlinarith) k
      have h6 := Real.pow_div_factorial_le_exp (x / 2 * (1 + t)) (by positivity) (2 * k)
      rw [div_le_iff₀ (by positivity)] at h6
      have h7 : (1 + t) ^ (2 * k) = (2 / x) ^ (2 * k) * (x / 2 * (1 + t)) ^ (2 * k) := by rw [← mul_pow]; congr 1; field_simp
      calc _ ≤ (1 + t) ^ (2 * k) := h5
        _ ≤ (2 / x) ^ (2 * k) * (Real.exp (x / 2 * (1 + t)) * Nat.factorial (2 * k)) := by rw [h7]; gcongr
        _ = _ := by rw [mul_add, mul_one, Real.exp_add]; ring
    have h5 : Real.exp (-(x * t)) * Real.exp (x / 2 * t) = Real.exp (-(x / 2 * t)) := by rw [← Real.exp_add]; congr 1; ring
    calc (N : ℝ) ^ k * (Real.exp (-(x * t)) * actonU t ^ N) = Real.exp (-(x * t)) * ((N : ℝ) ^ k * actonU t ^ N) := by ring
      _ ≤ Real.exp (-(x * t)) * (Nat.factorial k * (Nat.factorial (2 * k) * (2 / x) ^ (2 * k) * Real.exp (x / 2) * Real.exp (x / 2 * t))) := by
          exact mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _))) (Real.exp_pos _).le
      _ = M * (Real.exp (-(x * t)) * Real.exp (x / 2 * t)) := by simp only [M]; ring
      _ = _ := by rw [h5]
  obtain ⟨K, hK⟩ := key (k + 1)
  refine squeeze_zero' (Eventually.of_forall fun N => by have := (acton_pos hx N).2.2; positivity) ?_ (tendsto_const_div_atTop_nhds_zero_nat K)
  filter_upwards [eventually_ge_atTop 1] with N hN
  have : (0 : ℝ) < N := by exact_mod_cast hN
  rw [le_div_iff₀ this]
  calc _ = (N : ℝ) ^ (k + 1) * actonCr x N := by rw [pow_succ]; ring
    _ ≤ K := hK N

end

end Azurite.DLMF
