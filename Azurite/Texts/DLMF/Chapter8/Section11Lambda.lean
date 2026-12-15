/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section11

@[expose] public section

/-!
# §8.11(iii), (v): large `a` with `z/a = λ` fixed, and `S_n(x)`

**The coefficients.** `b_k(λ)` (8.11.8–8.11.9) are polynomials (`temmeB`) of degree at most `k + 1`.
`c_k(λ) = (−1)^k b_k(λ)/(λ − 1)^{2k+1}` (`temmeC`) and its derivative `D_k` (`temmeD`) satisfy
`(λ − 1) c₀ = 1` and `(λ − 1) c_{k+1} = λ D_k` (`temmeC_succ`): 8.11.9 is the formal solution
of the differential equation below.

**The method.** With `z = λa`, `G(λ) = z^{−a} e^z γ(a, z) = e^{λa} J_{a−1}(λa)` (`temmeG`, defined
for every real `λ`) satisfies `λG′ − a(λ − 1)G = 1` (`temmeG_ode`), and
`F(λ) = z^{−a} e^z Γ(a, z)` satisfies the same equation with `−1`. The remainder
`E = G + ∑_{k<n} c_k a^{−k−1}` then satisfies `λE′ − a(λ − 1)E = λ D_{n−1} a^{−n}`. Multiplied by
the integrating factor `I(λ) = λ^a e^{−aλ}` this is `(IE)′ = I D_{n−1} a^{−n}`, and
`|I|′ = |I| ℜa (1/λ − 1)` gives `|E(λ)| ≤ sup|D_{n−1}| |a|^{−n} λ/(ℜa (1 − λ))`
(`temme_bound_left`); similarly for `λ > 1` from `∞` and for `λ < 0` from `0⁻`. This gives
8.11.6, 8.11.7 for `|ph a| ≤ π/2 − δ` and 8.11.18 uniformly in `x ∈ (−∞, 1 − δ]`.
-/

open Complex Filter Topology Set MeasureTheory Polynomial
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The polynomials `b_k` (8.11.8, 8.11.9) -/

/-- **DLMF 8.11.8–8.11.9**: `b₀ = 1`, `b_k(λ) = λ(1 − λ) b′_{k−1}(λ) + (2k − 1) λ b_{k−1}(λ)`. -/
noncomputable def temmeB : ℕ → ℝ[X]
  | 0 => 1
  | k + 1 => X * (1 - X) * derivative (temmeB k) + C (2 * ((k : ℝ) + 1) - 1) * X * temmeB k

/-- **DLMF 8.11.9**. -/
theorem dlmf_8_11_9 (k : ℕ) (l : ℝ) :
    (temmeB (k + 1)).eval l = l * (1 - l) * (derivative (temmeB k)).eval l +
      (2 * ((k + 1 : ℕ) : ℝ) - 1) * l * (temmeB k).eval l := by
  simp [temmeB]

/-- **DLMF 8.11.8**: `b₀ = 1`, `b₁ = λ`, `b₂ = λ(2λ + 1)`. -/
theorem dlmf_8_11_8 (l : ℝ) :
    (temmeB 0).eval l = 1 ∧ (temmeB 1).eval l = l ∧ (temmeB 2).eval l = l * (2 * l + 1) := by
  refine ⟨by simp [temmeB], by simp [temmeB]; norm_num, ?_⟩
  simp [temmeB]
  ring

theorem natDegree_temmeB_le : ∀ k : ℕ, (temmeB k).natDegree ≤ k + 1
  | 0 => by simp [temmeB]
  | k + 1 => by
    have ih := natDegree_temmeB_le k
    have h1 : (X * (1 - X) : ℝ[X]).natDegree ≤ 2 := by
      refine (natDegree_mul_le).trans ?_
      have : ((1 : ℝ[X]) - X).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (by simp)
      have hX : (X : ℝ[X]).natDegree ≤ 1 := natDegree_X_le
      omega
    have h2 := natDegree_derivative_le (temmeB k)
    rw [temmeB]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_mul_le).trans ?_
      omega
    · refine (natDegree_mul_le).trans ?_
      have : (C (2 * ((k : ℝ) + 1) - 1) * X : ℝ[X]).natDegree ≤ 1 :=
        (natDegree_C_mul_le _ _).trans natDegree_X_le
      omega

/-- The numerator of `c_k′`: `b_k′ (λ − 1) − (2k + 1) b_k`. -/
noncomputable def temmeQ (k : ℕ) : ℝ[X] :=
  derivative (temmeB k) * (X - 1) - C (2 * (k : ℝ) + 1) * temmeB k

theorem natDegree_temmeQ_le (k : ℕ) : (temmeQ k).natDegree ≤ k + 1 := by
  have ih := natDegree_temmeB_le k
  have h2 := natDegree_derivative_le (temmeB k)
  rw [temmeQ]
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (natDegree_mul_le).trans ?_
    have : (X - 1 : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    omega
  · exact (natDegree_C_mul_le _ _).trans ih

/-- `|p(λ)| ≤ (∑ |coefficients|) (1 + |λ|)^d` for `deg p ≤ d`. -/
theorem abs_eval_le_of_natDegree_le (p : ℝ[X]) {d : ℕ} (hd : p.natDegree ≤ d) (l : ℝ) :
    |p.eval l| ≤ (∑ i ∈ Finset.range (d + 1), |p.coeff i|) * (1 + |l|) ^ d := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow]
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : |l| ^ i ≤ (1 + |l|) ^ d :=
    (pow_le_pow_left₀ (abs_nonneg _) (by linarith) i).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg l]) hi')
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

/-! ### `c_k` and its derivative -/

/-- `c_k(λ) = (−1)^k b_k(λ)/(λ − 1)^{2k+1}`: `(−a)^k b_k(λ)/(z − a)^{2k+1} = c_k(λ)/a^{k+1}`. -/
noncomputable def temmeC (k : ℕ) (l : ℝ) : ℝ :=
  (-1) ^ k * (temmeB k).eval l / (l - 1) ^ (2 * k + 1)

/-- `D_k = c_k′ = (−1)^k Q_k(λ)/(λ − 1)^{2k+2}`. -/
noncomputable def temmeD (k : ℕ) (l : ℝ) : ℝ :=
  (-1) ^ k * (temmeQ k).eval l / (l - 1) ^ (2 * k + 2)

theorem hasDerivAt_temmeC (k : ℕ) {l : ℝ} (hl : l ≠ 1) :
    HasDerivAt (temmeC k) (temmeD k l) l := by
  have hl1 : l - 1 ≠ 0 := sub_ne_zero.2 hl
  have hb := ((temmeB k).hasDerivAt l).const_mul ((-1 : ℝ) ^ k)
  have hp := ((hasDerivAt_id l).sub_const 1).pow (2 * k + 1)
  have h := hb.div hp (pow_ne_zero _ hl1)
  refine h.congr_deriv ?_
  simp only [temmeD, temmeQ, eval_sub, eval_mul, eval_C, eval_X, eval_one, id]
  simp only [Pi.pow_apply]
  push_cast
  field_simp
  ring

theorem temmeC_zero_mul {l : ℝ} (hl : l ≠ 1) : temmeC 0 l * (l - 1) = 1 := by
  have hl1 : l - 1 ≠ 0 := sub_ne_zero.2 hl
  simp [temmeC, temmeB]
  field_simp

/-- 8.11.9 as `(λ − 1) c_{k+1} = λ D_k`. -/
theorem temmeC_succ_mul (k : ℕ) {l : ℝ} (hl : l ≠ 1) :
    temmeC (k + 1) l * (l - 1) = l * temmeD k l := by
  have hl1 : l - 1 ≠ 0 := sub_ne_zero.2 hl
  simp only [temmeC, temmeD, temmeQ, dlmf_8_11_9, eval_sub, eval_mul, eval_C, eval_X, eval_one]
  push_cast
  rw [show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by ring]
  field_simp
  ring

theorem continuousAt_temmeC (k : ℕ) {l : ℝ} (hl : l ≠ 1) : ContinuousAt (temmeC k) l :=
  (hasDerivAt_temmeC k hl).continuousAt

/-- Uniform bounds on `c_k` and `D_k` where `|λ − 1| ≥ κ(1 + |λ|)`. -/
theorem temme_bounds (k : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ l : ℝ, κ * (1 + |l|) ≤ |l - 1| → |temmeC k l| ≤ M ∧ |temmeD k l| ≤ M := by
  set B := ∑ i ∈ Finset.range (k + 1 + 1), |(temmeB k).coeff i| with hB
  set Q := ∑ i ∈ Finset.range (k + 1 + 1), |(temmeQ k).coeff i| with hQ
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨B / κ ^ (2 * k + 1) + Q / κ ^ (2 * k + 2), by positivity, fun l hl => ?_⟩
  have h1 : 1 ≤ 1 + |l| := by linarith [abs_nonneg l]
  have hpos : 0 < κ * (1 + |l|) := by positivity
  have hb := abs_eval_le_of_natDegree_le _ (natDegree_temmeB_le k) l
  have hq := abs_eval_le_of_natDegree_le _ (natDegree_temmeQ_le k) l
  have hd1 : (κ * (1 + |l|)) ^ (2 * k + 1) ≤ |l - 1| ^ (2 * k + 1) := pow_le_pow_left₀ hpos.le hl _
  have hd2 : (κ * (1 + |l|)) ^ (2 * k + 2) ≤ |l - 1| ^ (2 * k + 2) := pow_le_pow_left₀ hpos.le hl _
  have hc : |temmeC k l| ≤ B / κ ^ (2 * k + 1) := by
    rw [temmeC, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow]
    rw [div_le_div_iff₀ (lt_of_lt_of_le (pow_pos hpos _) hd1) (by positivity)]
    calc |(temmeB k).eval l| * κ ^ (2 * k + 1) ≤ B * (1 + |l|) ^ (k + 1) * κ ^ (2 * k + 1) := by
          gcongr
      _ ≤ B * (κ * (1 + |l|)) ^ (2 * k + 1) := by
          rw [mul_pow, show B * (1 + |l|) ^ (k + 1) * κ ^ (2 * k + 1) =
              (B * κ ^ (2 * k + 1)) * (1 + |l|) ^ (k + 1) by ring,
            show B * (κ ^ (2 * k + 1) * (1 + |l|) ^ (2 * k + 1)) = (B * κ ^ (2 * k + 1)) * (1 + |l|) ^ (2 * k + 1) by ring]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) (by positivity)
      _ ≤ B * |l - 1| ^ (2 * k + 1) := by gcongr
  have hd : |temmeD k l| ≤ Q / κ ^ (2 * k + 2) := by
    rw [temmeD, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow]
    rw [div_le_div_iff₀ (lt_of_lt_of_le (pow_pos hpos _) hd2) (by positivity)]
    calc |(temmeQ k).eval l| * κ ^ (2 * k + 2) ≤ Q * (1 + |l|) ^ (k + 1) * κ ^ (2 * k + 2) := by
          gcongr
      _ ≤ Q * (κ * (1 + |l|)) ^ (2 * k + 2) := by
          rw [mul_pow, show Q * (1 + |l|) ^ (k + 1) * κ ^ (2 * k + 2) =
              (Q * κ ^ (2 * k + 2)) * (1 + |l|) ^ (k + 1) by ring,
            show Q * (κ ^ (2 * k + 2) * (1 + |l|) ^ (2 * k + 2)) = (Q * κ ^ (2 * k + 2)) * (1 + |l|) ^ (2 * k + 2) by ring]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) (by positivity)
      _ ≤ Q * |l - 1| ^ (2 * k + 2) := by gcongr
  have hBk : 0 ≤ B / κ ^ (2 * k + 1) := by positivity
  have hQk : 0 ≤ Q / κ ^ (2 * k + 2) := by positivity
  exact ⟨hc.trans (by linarith), hd.trans (by linarith)⟩

/-! ### `G(λ) = e^{λa} J_{a−1}(λa)` and its differential equation -/

/-- `G(λ) = e^{λa} J_{a−1}(λa) = ∫₀¹ t^{a−1} e^{λa(1−t)} dt`; `γ(a, z) = z^a e^{−z} G(λ)`. -/
noncomputable def temmeG (a : ℂ) (l : ℝ) : ℂ := cexp (l * a) * incGammaJ (a - 1) (l * a)

/-- The derivative of `G`. -/
noncomputable def temmeG' (a : ℂ) (l : ℝ) : ℂ :=
  a * cexp (l * a) * (incGammaJ (a - 1) (l * a) - incGammaJ a (l * a))

theorem hasDerivAt_ofReal_mul_const (a : ℂ) (l : ℝ) : HasDerivAt (fun l : ℝ => (l : ℂ) * a) a l := by
  simpa using ((hasDerivAt_id l).ofReal_comp).mul_const a

theorem hasDerivAt_temmeG {a : ℂ} (ha : 0 < a.re) (l : ℝ) :
    HasDerivAt (temmeG a) (temmeG' a l) l := by
  have hb : -1 < (a - 1).re := by simp; linarith
  have hlin := hasDerivAt_ofReal_mul_const a l
  have hJ := (hasDerivAt_incGammaJ' hb ((l : ℂ) * a)).comp l hlin
  have hE := (Complex.hasDerivAt_exp ((l : ℂ) * a)).comp l hlin
  refine (hE.mul hJ).congr_deriv ?_
  rw [temmeG', show a - 1 + 1 = a by ring]
  simp only [Function.comp_apply]
  ring

/-- `λG′ − a(λ − 1)G = 1`. -/
theorem temmeG_ode {a : ℂ} (ha : 0 < a.re) (l : ℝ) :
    l * temmeG' a l - a * (l - 1) * temmeG a l = 1 := by
  have h := incGammaJ_ibp ha ((l : ℂ) * a)
  have he : cexp ((l : ℂ) * a) * cexp (-((l : ℂ) * a)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [temmeG', temmeG]
  linear_combination cexp ((l : ℂ) * a) * h + he

/-! ### The remainder `E = G + ∑ c_k a^{−k−1}` -/

noncomputable def temmeE (a : ℂ) (n : ℕ) (l : ℝ) : ℂ :=
  temmeG a l + ∑ k ∈ Finset.range n, (temmeC k l : ℂ) / a ^ (k + 1)

noncomputable def temmeE' (a : ℂ) (n : ℕ) (l : ℝ) : ℂ :=
  temmeG' a l + ∑ k ∈ Finset.range n, (temmeD k l : ℂ) / a ^ (k + 1)

theorem hasDerivAt_temmeE {a : ℂ} (ha : 0 < a.re) (n : ℕ) {l : ℝ} (hl : l ≠ 1) :
    HasDerivAt (temmeE a n) (temmeE' a n l) l := by
  have hs : HasDerivAt (fun l : ℝ => ∑ k ∈ Finset.range n, (temmeC k l : ℂ) / a ^ (k + 1))
      (∑ k ∈ Finset.range n, (temmeD k l : ℂ) / a ^ (k + 1)) l :=
    HasDerivAt.fun_sum fun k _ => ((hasDerivAt_temmeC k hl).ofReal_comp).div_const _
  exact (hasDerivAt_temmeG ha l).add hs

theorem temmeE_succ (a : ℂ) (n : ℕ) (l : ℝ) :
    temmeE a (n + 1) l = temmeE a n l + (temmeC n l : ℂ) / a ^ (n + 1) := by
  rw [temmeE, temmeE, Finset.sum_range_succ, add_assoc]

theorem temmeE'_succ (a : ℂ) (n : ℕ) (l : ℝ) :
    temmeE' a (n + 1) l = temmeE' a n l + (temmeD n l : ℂ) / a ^ (n + 1) := by
  rw [temmeE', temmeE', Finset.sum_range_succ, add_assoc]

/-- `λE′ − a(λ − 1)E = λ D_n a^{−n−1}` for `n + 1` terms. -/
theorem temmeE_ode {a : ℂ} (ha0 : a ≠ 0) (ha : 0 < a.re) {l : ℝ} (hl : l ≠ 1) :
    ∀ m : ℕ, l * temmeE' a (m + 1) l - a * (l - 1) * temmeE a (m + 1) l =
      l * (temmeD m l : ℂ) / a ^ (m + 1)
  | 0 => by
    have h0 := temmeC_zero_mul hl
    have hG := temmeG_ode ha l
    rw [temmeE'_succ, temmeE_succ]
    simp only [temmeE', temmeE, Finset.range_zero, Finset.sum_empty, add_zero, zero_add, pow_one]
    have h0' : (temmeC 0 l : ℂ) * ((l : ℂ) - 1) = 1 := by exact_mod_cast h0
    field_simp
    linear_combination a * hG - a * h0'
  | m + 1 => by
    have ih := temmeE_ode ha0 ha hl m
    have hc := temmeC_succ_mul m hl
    have hc' : (temmeC (m + 1) l : ℂ) * ((l : ℂ) - 1) = l * temmeD m l := by exact_mod_cast hc
    rw [temmeE'_succ, temmeE_succ]
    generalize temmeE' a (m + 1) l = X at *
    generalize temmeE a (m + 1) l = Y at *
    have hp : a ^ (m + 1) ≠ 0 := pow_ne_zero _ ha0
    field_simp at ih ⊢
    linear_combination a * ih - a * hc'

/-! ### A comparison lemma -/

theorem norm_le_of_deriv_le {f fd : ℝ → ℂ} {J J' : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hf : ∀ s ∈ Icc u v, HasDerivAt f (fd s) s) (hJ : ∀ s ∈ Icc u v, HasDerivAt J (J' s) s)
    (hb : ∀ s ∈ Icc u v, ‖fd s‖ ≤ J' s) : ‖f v‖ ≤ ‖f u‖ + (J v - J u) := by
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := f) (a := u) (b := v)
    (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hf s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (B := fun s => ‖f u‖ + (J s - J u)) (B' := J') (by simp)
    (fun s hs => ((hJ s hs).continuousAt.continuousWithinAt.sub
      continuousWithinAt_const).const_add _)
    (fun s hs => (((hJ s (Ico_subset_Icc_self hs)).sub_const (J u)).const_add _).hasDerivWithinAt)
    (fun s hs => hb s (Ico_subset_Icc_self hs))
  exact h ⟨huv, le_rfl⟩

theorem norm_le_of_deriv_le_rev {f fd : ℝ → ℂ} {J J' : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hf : ∀ s ∈ Icc u v, HasDerivAt f (fd s) s) (hJ : ∀ s ∈ Icc u v, HasDerivAt J (J' s) s)
    (hb : ∀ s ∈ Icc u v, ‖fd s‖ ≤ -J' s) : ‖f u‖ ≤ ‖f v‖ + (J u - J v) := by
  have h := norm_le_of_deriv_le (f := fun s => f (-s)) (fd := fun s => -fd (-s))
    (J := fun s => J (-s)) (J' := fun s => -J' (-s)) (u := -v) (v := -u) (by linarith)
    (fun s hs => by
      have h1 := (hf (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).scomp s (hasDerivAt_neg s)
      simp only [neg_smul, one_smul] at h1
      exact h1)
    (fun s hs => by
      have h1 := (hJ (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s (hasDerivAt_neg s)
      exact h1.congr_deriv (by ring))
    (fun s hs => by
      rw [norm_neg]; exact hb (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  simpa using h

/-! ### The weight `|I(μ)| = |μ|^{ℜa} e^{−ℜa μ}` -/

theorem hasDerivAt_weight (A : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    HasDerivAt (fun μ : ℝ => μ ^ A * Real.exp (-(A * μ)))
      (μ ^ A * Real.exp (-(A * μ)) * (A / μ - A)) μ := by
  have hp := Real.hasDerivAt_rpow_const (x := μ) (p := A) (Or.inl hμ.ne')
  have he := ((hasDerivAt_id μ).const_mul A).neg.exp
  refine (hp.mul he).congr_deriv ?_
  rw [Real.rpow_sub hμ, Real.rpow_one]
  simp only [id, Pi.neg_apply]
  field_simp
  ring

theorem hasDerivAt_weight_neg (A : ℝ) {μ : ℝ} (hμ : μ < 0) :
    HasDerivAt (fun μ : ℝ => (-μ) ^ A * Real.exp (-(A * μ)))
      ((-μ) ^ A * Real.exp (-(A * μ)) * (A / μ - A)) μ := by
  have hp := (Real.hasDerivAt_rpow_const (x := -μ) (p := A) (Or.inl (by linarith))).comp μ
    (hasDerivAt_neg μ)
  have he := ((hasDerivAt_id μ).const_mul A).neg.exp
  refine (hp.mul he).congr_deriv ?_
  rw [Real.rpow_sub (by linarith), Real.rpow_one]
  simp only [id, Pi.neg_apply, Function.comp_apply]
  have : -μ ≠ 0 := by linarith
  field_simp
  ring

/-- The integrating factor for `μ > 0`: `I(μ) = μ^a e^{−aμ}`. -/
theorem hasDerivAt_intFactor (a : ℂ) {μ : ℝ} (hμ : 0 < μ) :
    HasDerivAt (fun μ : ℝ => (μ : ℂ) ^ a * cexp (-((μ : ℂ) * a)))
      ((μ : ℂ) ^ a * cexp (-((μ : ℂ) * a)) * (a / μ - a)) μ := by
  have hs : ((μ : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 hμ
  have hp := (Complex.hasStrictDerivAt_cpow_const (c := a) hs).hasDerivAt.comp_ofReal
  have he := (hasDerivAt_ofReal_mul_const a μ).neg.cexp
  refine (hp.mul he).congr_deriv ?_
  have hμ0 : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ.ne'
  rw [cpow_sub _ _ hμ0, cpow_one]
  simp only [Pi.neg_apply]
  field_simp
  ring

/-- The integrating factor for `μ < 0`: `I(μ) = (−μ)^a e^{−aμ}`. -/
theorem hasDerivAt_intFactor_neg (a : ℂ) {μ : ℝ} (hμ : μ < 0) :
    HasDerivAt (fun μ : ℝ => ((-μ : ℝ) : ℂ) ^ a * cexp (-((μ : ℂ) * a)))
      (((-μ : ℝ) : ℂ) ^ a * cexp (-((μ : ℂ) * a)) * (a / μ - a)) μ := by
  have hs : ((-μ : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 (by linarith)
  have hp := ((Complex.hasStrictDerivAt_cpow_const (c := a) hs).hasDerivAt.comp_ofReal
    (z := -μ)).scomp μ (hasDerivAt_neg μ)
  have he := (hasDerivAt_ofReal_mul_const a μ).neg.cexp
  refine (hp.mul he).congr_deriv ?_
  have hμ0 : ((-μ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  rw [cpow_sub _ _ hμ0, cpow_one]
  simp only [Pi.neg_apply, Function.comp_apply, neg_smul, one_smul]
  push_cast at hμ0 ⊢
  field_simp
  ring

theorem norm_intFactor (a : ℂ) {μ : ℝ} (hμ : 0 < μ) :
    ‖(μ : ℂ) ^ a * cexp (-((μ : ℂ) * a))‖ = μ ^ a.re * Real.exp (-(a.re * μ)) := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hμ, Complex.norm_exp]
  congr 2
  simp [mul_comm]

theorem norm_intFactor_neg (a : ℂ) {μ : ℝ} (hμ : μ < 0) :
    ‖((-μ : ℝ) : ℂ) ^ a * cexp (-((μ : ℂ) * a))‖ = (-μ) ^ a.re * Real.exp (-(a.re * μ)) := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.norm_exp]
  congr 2
  simp [mul_comm]

/-! ### The three bounds -/

theorem tendsto_weight_zero {A : ℝ} (hA : 0 < A) :
    Tendsto (fun ε : ℝ => ε ^ A * Real.exp (-(A * ε))) (𝓝[>] 0) (𝓝 0) := by
  have hc := (Real.continuousAt_rpow_const 0 A (Or.inr hA.le)).tendsto
  rw [Real.zero_rpow hA.ne'] at hc
  have he : Tendsto (fun ε : ℝ => Real.exp (-(A * ε))) (𝓝 0) (𝓝 1) := by
    have h : Continuous (fun ε : ℝ => Real.exp (-(A * ε))) := by fun_prop
    simpa using h.tendsto 0
  simpa using (hc.mul he).mono_left nhdsWithin_le_nhds

theorem intFactor_deriv_identity {a I Ed E ρ : ℂ} {s : ℝ} (hs : (s : ℂ) ≠ 0)
    (hode : s * Ed - a * (s - 1) * E = s * ρ) :
    I * ρ = I * (a / s - a) * E + I * Ed := by
  have : ρ = Ed + (a / s - a) * E := by
    field_simp
    linear_combination -hode
  rw [this]; ring

/-- **The bound for `0 < λ < 1`**, from `0⁺`. -/
theorem temme_bound_left {a : ℂ} (ha : 0 < a.re) {E Ed ρ : ℝ → ℂ} {M l : ℝ} (hl0 : 0 < l)
    (hl1 : l < 1) (hE : ∀ μ, 0 < μ → μ ≤ l → HasDerivAt E (Ed μ) μ)
    (hode : ∀ μ, 0 < μ → μ ≤ l → μ * Ed μ - a * (μ - 1) * E μ = μ * ρ μ)
    (hρ : ∀ μ, 0 < μ → μ ≤ l → ‖ρ μ‖ ≤ M) (hB : ∃ B, ∀ μ, 0 < μ → μ ≤ l → ‖E μ‖ ≤ B) :
    ‖E l‖ ≤ M * l / (a.re * (1 - l)) := by
  obtain ⟨B, hB⟩ := hB
  set A := a.re with hAdef
  have hM : 0 ≤ M := (norm_nonneg _).trans (hρ l hl0 le_rfl)
  have h1l : 0 < 1 - l := by linarith
  set K := M * l / (A * (1 - l)) with hK
  have hK0 : 0 ≤ K := div_nonneg (mul_nonneg hM hl0.le) (mul_pos ha h1l).le
  set I : ℝ → ℂ := fun μ => (μ : ℂ) ^ a * cexp (-((μ : ℂ) * a)) with hI
  set w : ℝ → ℝ := fun μ => μ ^ A * Real.exp (-(A * μ)) with hw
  have hIw : ∀ μ, 0 < μ → ‖I μ‖ = w μ := fun μ hμ => norm_intFactor a hμ
  have key : ∀ ε, 0 < ε → ε ≤ l → ‖I l * E l‖ ≤ ‖I ε * E ε‖ + K * w l := by
    intro ε hε hεl
    have h := norm_le_of_deriv_le (f := fun μ => I μ * E μ) (fd := fun μ => I μ * ρ μ)
      (J := fun μ => K * w μ) (J' := fun μ => K * (w μ * (A / μ - A))) hεl
      (fun s hs => by
        have hs0 : 0 < s := lt_of_lt_of_le hε hs.1
        refine ((hasDerivAt_intFactor a hs0).mul (hE s hs0 hs.2)).congr_deriv ?_
        exact (intFactor_deriv_identity (ofReal_ne_zero.2 hs0.ne') (hode s hs0 hs.2)).symm)
      (fun s hs => (hasDerivAt_weight A (lt_of_lt_of_le hε hs.1)).const_mul K)
      (fun s hs => by
        have hs0 : 0 < s := lt_of_lt_of_le hε hs.1
        rw [norm_mul, hIw s hs0]
        have hws : 0 ≤ w s := by positivity
        have hMK : M ≤ K * (A / s - A) := by
          have h2 : A * (1 - l) / l ≤ A / s - A := by
            rw [div_sub' hs0.ne', div_le_div_iff₀ hl0 hs0]
            nlinarith [hs.2]
          calc M = K * (A * (1 - l) / l) := by rw [hK]; field_simp
            _ ≤ K * (A / s - A) := mul_le_mul_of_nonneg_left h2 hK0
        calc w s * ‖ρ s‖ ≤ w s * M := mul_le_mul_of_nonneg_left (hρ s hs0 hs.2) hws
          _ ≤ w s * (K * (A / s - A)) := mul_le_mul_of_nonneg_left hMK hws
          _ = K * (w s * (A / s - A)) := by ring)
    have hwε : 0 ≤ w ε := by positivity
    nlinarith [mul_nonneg hK0 hwε]
  have hlim : Tendsto (fun ε => ‖I ε * E ε‖ + K * w l) (𝓝[>] 0) (𝓝 (K * w l)) := by
    have h0 : Tendsto (fun ε => ‖I ε * E ε‖) (𝓝[>] 0) (𝓝 0) := by
      have hW := (tendsto_weight_zero ha).mul_const B
      rw [zero_mul] at hW
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hW
      filter_upwards [Ioo_mem_nhdsGT hl0] with ε hε
      rw [norm_mul, hIw ε hε.1]
      exact mul_le_mul_of_nonneg_left (hB ε hε.1 hε.2.le) (mul_nonneg (Real.rpow_nonneg hε.1.le _) (Real.exp_pos _).le)
    simpa using h0.add_const (K * w l)
  have hfin : ‖I l * E l‖ ≤ K * w l :=
    ge_of_tendsto hlim (by
      filter_upwards [Ioo_mem_nhdsGT hl0] with ε hε
      exact key ε hε.1 hε.2.le)
  rw [norm_mul, hIw l hl0] at hfin
  have hwl : 0 < w l := by positivity
  rw [mul_comm] at hfin
  exact le_of_mul_le_mul_right hfin hwl

/-- **The bound for `λ > 1`**, from `+∞`. -/
theorem temme_bound_right {a : ℂ} (ha : 0 < a.re) {E Ed ρ : ℝ → ℂ} {M l : ℝ} (hl1 : 1 < l)
    (hE : ∀ μ, l ≤ μ → HasDerivAt E (Ed μ) μ)
    (hode : ∀ μ, l ≤ μ → μ * Ed μ - a * (μ - 1) * E μ = μ * ρ μ)
    (hρ : ∀ μ, l ≤ μ → ‖ρ μ‖ ≤ M) (hB : ∃ B, ∀ μ, l ≤ μ → ‖E μ‖ ≤ B) :
    ‖E l‖ ≤ M * l / (a.re * (l - 1)) := by
  obtain ⟨B, hB⟩ := hB
  set A := a.re with hAdef
  have hl0 : 0 < l := by linarith
  have hM : 0 ≤ M := (norm_nonneg _).trans (hρ l le_rfl)
  have hl1' : 0 < l - 1 := by linarith
  set K := M * l / (A * (l - 1)) with hK
  have hK0 : 0 ≤ K := div_nonneg (mul_nonneg hM hl0.le) (mul_pos ha hl1').le
  set I : ℝ → ℂ := fun μ => (μ : ℂ) ^ a * cexp (-((μ : ℂ) * a)) with hI
  set w : ℝ → ℝ := fun μ => μ ^ A * Real.exp (-(A * μ)) with hw
  have hIw : ∀ μ, 0 < μ → ‖I μ‖ = w μ := fun μ hμ => norm_intFactor a hμ
  have key : ∀ T, l ≤ T → ‖I l * E l‖ ≤ ‖I T * E T‖ + K * w l := by
    intro T hT
    have h := norm_le_of_deriv_le_rev (f := fun μ => I μ * E μ) (fd := fun μ => I μ * ρ μ)
      (J := fun μ => K * w μ) (J' := fun μ => K * (w μ * (A / μ - A))) hT
      (fun s hs => by
        have hs0 : 0 < s := lt_of_lt_of_le hl0 hs.1
        refine ((hasDerivAt_intFactor a hs0).mul (hE s hs.1)).congr_deriv ?_
        exact (intFactor_deriv_identity (ofReal_ne_zero.2 hs0.ne') (hode s hs.1)).symm)
      (fun s hs => (hasDerivAt_weight A (lt_of_lt_of_le hl0 hs.1)).const_mul K)
      (fun s hs => by
        have hs0 : 0 < s := lt_of_lt_of_le hl0 hs.1
        rw [norm_mul, hIw s hs0]
        have hws : 0 ≤ w s := by positivity
        have hMK : M ≤ -(K * (A / s - A)) := by
          have h2 : A * (l - 1) / l ≤ -(A / s - A) := by
            rw [neg_sub, sub_div' hs0.ne', div_le_div_iff₀ hl0 hs0]
            nlinarith [hs.1]
          calc M = K * (A * (l - 1) / l) := by rw [hK]; field_simp
            _ ≤ K * -(A / s - A) := mul_le_mul_of_nonneg_left h2 hK0
            _ = _ := by ring
        calc w s * ‖ρ s‖ ≤ w s * M := mul_le_mul_of_nonneg_left (hρ s hs.1) hws
          _ ≤ w s * -(K * (A / s - A)) := mul_le_mul_of_nonneg_left hMK hws
          _ = -(K * (w s * (A / s - A))) := by ring)
    have hwT : 0 ≤ w T := mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le
    nlinarith [mul_nonneg hK0 hwT]
  have hlim : Tendsto (fun T => ‖I T * E T‖ + K * w l) atTop (𝓝 (K * w l)) := by
    have hw0 : Tendsto w atTop (𝓝 0) := by
      simpa [hw, neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero A A ha
    have h0 : Tendsto (fun T => ‖I T * E T‖) atTop (𝓝 0) := by
      have hW := hw0.mul_const B
      rw [zero_mul] at hW
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hW
      filter_upwards [eventually_ge_atTop l] with T hT
      rw [norm_mul, hIw T (by linarith)]
      exact mul_le_mul_of_nonneg_left (hB T hT) (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le)
    simpa using h0.add_const (K * w l)
  have hfin : ‖I l * E l‖ ≤ K * w l :=
    ge_of_tendsto hlim (by
      filter_upwards [eventually_ge_atTop l] with T hT
      exact key T hT)
  rw [norm_mul, hIw l hl0] at hfin
  have hwl : 0 < w l := by positivity
  rw [mul_comm] at hfin
  exact le_of_mul_le_mul_right hfin hwl

/-- **The bound for `λ < 0`**, from `0⁻`. -/
theorem temme_bound_neg {a : ℂ} (ha : 0 < a.re) {E Ed ρ : ℝ → ℂ} {M l : ℝ} (hl0 : l < 0)
    (hE : ∀ μ, l ≤ μ → μ < 0 → HasDerivAt E (Ed μ) μ)
    (hode : ∀ μ, l ≤ μ → μ < 0 → μ * Ed μ - a * (μ - 1) * E μ = μ * ρ μ)
    (hρ : ∀ μ, l ≤ μ → μ < 0 → ‖ρ μ‖ ≤ M) (hB : ∃ B, ∀ μ, l ≤ μ → μ < 0 → ‖E μ‖ ≤ B) :
    ‖E l‖ ≤ M / a.re := by
  obtain ⟨B, hB⟩ := hB
  set A := a.re with hAdef
  have hM : 0 ≤ M := (norm_nonneg _).trans (hρ l le_rfl hl0)
  set K := M / A with hK
  have hK0 : 0 ≤ K := by positivity
  set I : ℝ → ℂ := fun μ => ((-μ : ℝ) : ℂ) ^ a * cexp (-((μ : ℂ) * a)) with hI
  set w : ℝ → ℝ := fun μ => (-μ) ^ A * Real.exp (-(A * μ)) with hw
  have hIw : ∀ μ, μ < 0 → ‖I μ‖ = w μ := fun μ hμ => norm_intFactor_neg a hμ
  have key : ∀ ε, 0 < ε → -ε ≤ 0 → l ≤ -ε → ‖I l * E l‖ ≤ ‖I (-ε) * E (-ε)‖ + K * w l := by
    intro ε hε _ hεl
    have h := norm_le_of_deriv_le_rev (f := fun μ => I μ * E μ) (fd := fun μ => I μ * ρ μ)
      (J := fun μ => K * w μ) (J' := fun μ => K * (w μ * (A / μ - A))) hεl
      (fun s hs => by
        have hs0 : s < 0 := lt_of_le_of_lt hs.2 (by linarith)
        refine ((hasDerivAt_intFactor_neg a hs0).mul (hE s hs.1 hs0)).congr_deriv ?_
        exact (intFactor_deriv_identity (ofReal_ne_zero.2 hs0.ne) (hode s hs.1 hs0)).symm)
      (fun s hs => (hasDerivAt_weight_neg A (lt_of_le_of_lt hs.2 (by linarith))).const_mul K)
      (fun s hs => by
        have hs0 : s < 0 := lt_of_le_of_lt hs.2 (by linarith)
        rw [norm_mul, hIw s hs0]
        have hws : 0 ≤ w s := by
          have : 0 < -s := by linarith
          positivity
        have hMK : M ≤ -(K * (A / s - A)) := by
          have h2 : A ≤ -(A / s - A) := by
            have : A / s < 0 := div_neg_of_pos_of_neg ha hs0
            linarith
          calc M = K * A := by rw [hK]; field_simp
            _ ≤ K * -(A / s - A) := mul_le_mul_of_nonneg_left h2 hK0
            _ = _ := by ring
        calc w s * ‖ρ s‖ ≤ w s * M := mul_le_mul_of_nonneg_left (hρ s hs.1 hs0) hws
          _ ≤ w s * -(K * (A / s - A)) := mul_le_mul_of_nonneg_left hMK hws
          _ = -(K * (w s * (A / s - A))) := by ring)
    have hwε : 0 ≤ w (-ε) := by
      have : 0 < -(-ε) := by linarith
      positivity
    nlinarith [mul_nonneg hK0 hwε]
  have hlim : Tendsto (fun ε => ‖I (-ε) * E (-ε)‖ + K * w l) (𝓝[>] 0) (𝓝 (K * w l)) := by
    have hw0 : Tendsto (fun ε : ℝ => ε ^ A * Real.exp (A * ε)) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const 0 A (Or.inr ha.le)).tendsto
      rw [Real.zero_rpow ha.ne'] at hc
      have he : Tendsto (fun ε : ℝ => Real.exp (A * ε)) (𝓝 0) (𝓝 1) := by
        have h : Continuous (fun ε : ℝ => Real.exp (A * ε)) := by fun_prop
        simpa using h.tendsto 0
      simpa using (hc.mul he).mono_left nhdsWithin_le_nhds
    have h0 : Tendsto (fun ε => ‖I (-ε) * E (-ε)‖) (𝓝[>] 0) (𝓝 0) := by
      have hW := hw0.mul_const B
      rw [zero_mul] at hW
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hW
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < -l by linarith)] with ε hε
      rw [norm_mul, hIw (-ε) (by linarith [hε.1])]
      have hwe : w (-ε) = ε ^ A * Real.exp (A * ε) := by simp [hw]
      rw [hwe]
      exact mul_le_mul_of_nonneg_left (hB (-ε) (by linarith [hε.2]) (by linarith [hε.1]))
        (by have := hε.1; positivity)
    simpa using h0.add_const (K * w l)
  have hfin : ‖I l * E l‖ ≤ K * w l :=
    ge_of_tendsto hlim (by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < -l by linarith)] with ε hε
      exact key ε hε.1 (by linarith [hε.1]) (by linarith [hε.2]))
  rw [norm_mul, hIw l hl0] at hfin
  have hwl : 0 < w l := by
    have : 0 < -l := by linarith
    positivity
  rw [mul_comm] at hfin
  exact le_of_mul_le_mul_right hfin hwl

/-! ### 8.11.6 -/

theorem temme_term {a : ℂ} (ha : a ≠ 0) {l : ℝ} (hl : l ≠ 1) (k : ℕ) :
    (-a) ^ k * (((temmeB k).eval l : ℝ) : ℂ) / ((l : ℂ) * a - a) ^ (2 * k + 1) =
      (temmeC k l : ℂ) / a ^ (k + 1) := by
  have hl1 : (l : ℂ) - 1 ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast hl
  rw [temmeC, show (l : ℂ) * a - a = (l - 1) * a by ring, mul_pow, neg_pow]
  push_cast
  field_simp
  ring

theorem temme_sum {a : ℂ} (ha : a ≠ 0) {l : ℝ} (hl : l ≠ 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, (-a) ^ k * (((temmeB k).eval l : ℝ) : ℂ) / ((l : ℂ) * a - a) ^ (2 * k + 1) =
      ∑ k ∈ Finset.range n, (temmeC k l : ℂ) / a ^ (k + 1) :=
  Finset.sum_congr rfl fun k _ => temme_term ha hl k

theorem re_ge_of_arg {a : ℂ} {δ : ℝ} (hδ0 : 0 ≤ δ) (ha : |arg a| ≤ π / 2 - δ) :
    ‖a‖ * Real.sin δ ≤ a.re := by
  rw [← norm_mul_cos_arg a]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← Real.cos_abs (arg a), ← Real.cos_pi_div_two_sub]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ha

theorem re_pos_of_arg {a : ℂ} (ha0 : a ≠ 0) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2)
    (ha : |arg a| ≤ π / 2 - δ) : 0 < a.re :=
  lt_of_lt_of_le (mul_pos (norm_pos_iff.2 ha0)
    (Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos]))) (re_ge_of_arg hδ.le ha)

theorem continuous_temmeG {a : ℂ} (ha : 0 < a.re) : Continuous (temmeG a) :=
  continuous_iff_continuousAt.2 fun l => (hasDerivAt_temmeG ha l).continuousAt

theorem continuousOn_temmeE {a : ℂ} (ha : 0 < a.re) (n : ℕ) {s : Set ℝ} (hs : ∀ l ∈ s, l ≠ 1) :
    ContinuousOn (temmeE a n) s :=
  fun l hl => (hasDerivAt_temmeE ha n (hs l hl)).continuousAt.continuousWithinAt

/-- The remainder for `0 < λ < 1`: `|E_{m+1}(λ)| ≤ C |a|^{−m−2}` in `|ph a| ≤ π/2 − δ`. -/
theorem temmeE_bound_left {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (m : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ π / 2) :
    ∃ C : ℝ, ∀ a : ℂ, a ≠ 0 → |arg a| ≤ π / 2 - δ →
      ‖temmeE a (m + 1) l‖ ≤ C / ‖a‖ ^ (m + 2) := by
  have hκ : 0 < (1 - l) / 2 := by linarith
  obtain ⟨MD, hMD0, hMD⟩ := temme_bounds m hκ
  have hsd : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  refine ⟨MD * l / (Real.sin δ * (1 - l)), fun a ha0 ha => ?_⟩
  have hA := re_pos_of_arg ha0 hδ hδ' ha
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hreg : ∀ μ : ℝ, 0 < μ → μ ≤ l → μ ≠ 1 := fun μ _ hμ => by intro h; linarith
  have hreg' : ∀ μ : ℝ, 0 < μ → μ ≤ l → (1 - l) / 2 * (1 + |μ|) ≤ |μ - 1| := by
    intro μ hμ hμl
    rw [abs_of_pos hμ, abs_of_neg (by linarith)]
    nlinarith
  have hb := temme_bound_left hA (E := temmeE a (m + 1)) (Ed := temmeE' a (m + 1))
    (ρ := fun μ => (temmeD m μ : ℂ) / a ^ (m + 1)) (M := MD / ‖a‖ ^ (m + 1)) hl0 hl1
    (fun μ h0 h1 => hasDerivAt_temmeE hA _ (hreg μ h0 h1))
    (fun μ h0 h1 => by rw [temmeE_ode ha0 hA (hreg μ h0 h1) m]; ring)
    (fun μ h0 h1 => by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact div_le_div_of_nonneg_right (hMD μ (hreg' μ h0 h1)).2 (by positivity))
    (by
      obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := l)).exists_bound_of_continuousOn
        (continuousOn_temmeE hA (m + 1) fun μ hμ h => by linarith [hμ.2])
      exact ⟨B, fun μ h0 h1 => hB μ ⟨h0.le, h1⟩⟩)
  have hAs := re_ge_of_arg hδ.le ha
  calc ‖temmeE a (m + 1) l‖ ≤ MD / ‖a‖ ^ (m + 1) * l / (a.re * (1 - l)) := hb
    _ ≤ MD / ‖a‖ ^ (m + 1) * l / (‖a‖ * Real.sin δ * (1 - l)) := by
        gcongr
    _ = MD * l / (Real.sin δ * (1 - l)) / ‖a‖ ^ (m + 2) := by
        field_simp
        ring

theorem incGammaLower_eq_temmeG {a : ℂ} {l : ℝ} (hl : l ≠ 0) (ha0 : a ≠ 0) :
    incGammaLower a (l * a) = ((l : ℂ) * a) ^ a * cexp (-((l : ℂ) * a)) * temmeG a l := by
  have hz : (l : ℂ) * a ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hl) ha0
  rw [incGammaLower_eq_cpow_mul hz, temmeG]
  have : cexp (-((l : ℂ) * a)) * cexp ((l : ℂ) * a) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  linear_combination -(((l : ℂ) * a) ^ a * incGammaJ (a - 1) ((l : ℂ) * a)) * this

/-- **DLMF 8.11.6**: `γ(a, z) ∼ −z^a e^{−z} ∑ (−a)^k b_k(λ)/(z − a)^{2k+1}`, `z = λa`,
`0 < λ < 1`, as `a → ∞` in `|ph a| ≤ π/2 − δ`. -/
theorem dlmf_8_11_6 {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ π / 2) :
    ∃ C : ℝ, ∀ a : ℂ, 1 ≤ ‖a‖ → |arg a| ≤ π / 2 - δ →
      ‖incGammaLower a (l * a) - -(((l : ℂ) * a) ^ a * cexp (-((l : ℂ) * a)) *
          ∑ k ∈ Finset.range n, (-a) ^ k * (((temmeB k).eval l : ℝ) : ℂ) /
            ((l : ℂ) * a - a) ^ (2 * k + 1))‖ ≤
        C * ‖((l : ℂ) * a) ^ a * cexp (-((l : ℂ) * a))‖ / ‖a‖ ^ (n + 1) := by
  obtain ⟨C, hC⟩ := temmeE_bound_left hl0 hl1 n hδ hδ'
  have hl1' : l ≠ 1 := by intro h; linarith
  refine ⟨C + |temmeC n l|, fun a ha1 ha => ?_⟩
  have ha0 : a ≠ 0 := by intro h; rw [h, norm_zero] at ha1; linarith
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hb := hC a ha0 ha
  rw [incGammaLower_eq_temmeG hl0.ne' ha0, temme_sum ha0 hl1', sub_neg_eq_add, ← mul_add]
  have hE : temmeG a l + ∑ k ∈ Finset.range n, (temmeC k l : ℂ) / a ^ (k + 1) =
      temmeE a (n + 1) l - (temmeC n l : ℂ) / a ^ (n + 1) := by
    rw [temmeE_succ, temmeE]; ring
  rw [hE, norm_mul]
  have hX : ‖temmeE a (n + 1) l - (temmeC n l : ℂ) / a ^ (n + 1)‖ ≤
      (C + |temmeC n l|) / ‖a‖ ^ (n + 1) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hC0 : 0 ≤ C := by
      have := (norm_nonneg _).trans hb
      exact (div_nonneg_iff.mp this).elim (fun h => h.1) fun h => by
        exfalso; have := pow_pos hna (n + 2); linarith [h.2]
    have : C / ‖a‖ ^ (n + 2) ≤ C / ‖a‖ ^ (n + 1) :=
      div_le_div_of_nonneg_left hC0 (by positivity) (pow_le_pow_right₀ ha1 (by omega))
    calc _ ≤ C / ‖a‖ ^ (n + 2) + |temmeC n l| / ‖a‖ ^ (n + 1) := by gcongr
      _ ≤ C / ‖a‖ ^ (n + 1) + |temmeC n l| / ‖a‖ ^ (n + 1) := by gcongr
      _ = _ := by ring
  calc ‖((l : ℂ) * a) ^ a * cexp (-((l : ℂ) * a))‖ * ‖_‖ ≤
      ‖((l : ℂ) * a) ^ a * cexp (-((l : ℂ) * a))‖ * ((C + |temmeC n l|) / ‖a‖ ^ (n + 1)) := by
        gcongr
    _ = _ := by ring

/-! ### 8.11.7 -/

theorem integrableOn_exp_mul_one_add_rpow (q : ℝ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => Real.exp (-(b * t)) * (1 + t) ^ q) (Ioi 0) :=
  (integrableOn_one_add_rpow_mul_exp_neg_mul q hb).congr_fun (fun t _ => by ring) measurableSet_Ioi

/-- `|L(a, ζ)| ≤ ∫₀^∞ e^{−bt} (1 + t)^{ℜa−1} dt` for `ℜζ ≥ b > 0`. -/
theorem norm_incGammaRayIntegral_le_of_re (a ζ : ℂ) {b : ℝ} (hb : 0 < b) (hζ : b ≤ ζ.re) :
    ‖incGammaRayIntegral a ζ‖ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-(b * t)) * (1 + t) ^ (a.re - 1) := by
  refine (norm_integral_le_integral_norm _).trans ?_
  refine setIntegral_mono_on ?_ (integrableOn_exp_mul_one_add_rpow _ hb) measurableSet_Ioi
    fun t ht => ?_
  · refine ((integrableOn_exp_mul_one_add_rpow (a.re - 1) (lt_of_lt_of_le hb hζ)).congr_fun
      (fun t ht => ?_) measurableSet_Ioi)
    rw [norm_mul, norm_ray_cpow (le_of_lt ht), Complex.norm_exp]
    simp
  · have ht0 : (0 : ℝ) < t := ht
    rw [norm_mul, norm_ray_cpow ht0.le, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg (by linarith) _)
    simp only [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    nlinarith

/-- `H(λ) = Γ(a) e^z z^{−a}`, `z = λa`: `H = F + G`. -/
noncomputable def temmeH (a : ℂ) (l : ℝ) : ℂ := Gamma a * cexp (l * a) * ((l : ℂ) * a) ^ (-a)

theorem mem_slitPlane_ofReal_mul {a : ℂ} (ha : 0 < a.re) {l : ℝ} (hl : 0 < l) :
    (l : ℂ) * a ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inl (by simp; positivity))

theorem hasDerivAt_temmeH {a : ℂ} (ha : 0 < a.re) {l : ℝ} (hl : 0 < l) :
    HasDerivAt (temmeH a) (temmeH a l * (a - a / l)) l := by
  have hz := mem_slitPlane_ofReal_mul ha hl
  have hz0 := slitPlane_ne_zero hz
  have hlin := hasDerivAt_ofReal_mul_const a l
  have hp := (Complex.hasStrictDerivAt_cpow_const (c := -a) hz).hasDerivAt.comp l hlin
  have he := (Complex.hasDerivAt_exp ((l : ℂ) * a)).comp l hlin
  refine ((he.const_mul (Gamma a)).mul hp).congr_deriv ?_
  have hl0 : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'
  have ha0 : a ≠ 0 := by intro h; rw [h, zero_re] at ha; exact lt_irrefl _ ha
  rw [temmeH, cpow_sub _ _ hz0, cpow_one]
  simp only [Function.comp_apply]
  field_simp
  ring

theorem temmeH_ode (a : ℂ) {l : ℝ} (hl : l ≠ 0) :
    l * (temmeH a l * (a - a / l)) - a * (l - 1) * temmeH a l = 0 := by
  have : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl
  field_simp; ring

/-- `F = H − G` with `F(λ) = L(a, λa) = z^{−a} e^z Γ(a, z)`. -/
theorem incGammaRayIntegral_eq_temmeH {a : ℂ} (ha : 0 < a.re) {l : ℝ} (hl : 0 < l) :
    incGammaRayIntegral a (l * a) = temmeH a l - temmeG a l := by
  have hz := mem_slitPlane_ofReal_mul ha hl
  have hz0 := slitPlane_ne_zero hz
  have ha0 : a ≠ 0 := by intro h; rw [h, zero_re] at ha; exact lt_irrefl _ ha
  have hre : 0 < ((l : ℂ) * a).re := by simp; positivity
  have h1 := incGammaUpper_eq_ray a hre
  have h2 := incGammaLower_eq_temmeG hl.ne' ha0
  have h3 := dlmf_8_2_3 ha hz
  have hza := cpow_ne_zero_of_ne hz0 a
  have he : cexp (-((l : ℂ) * a)) * cexp ((l : ℂ) * a) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hinv : ((l : ℂ) * a) ^ (-a) * ((l : ℂ) * a) ^ a = 1 := by
    rw [cpow_neg, inv_mul_cancel₀ hza]
  rw [temmeH]
  rw [h1, h2] at h3
  linear_combination (cexp ((l : ℂ) * a) * ((l : ℂ) * a) ^ (-a)) * h3 -
    (incGammaRayIntegral a (↑l * a) + temmeG a l) * (((l : ℂ) * a) ^ (-a) * ((l : ℂ) * a) ^ a) * he -
    (incGammaRayIntegral a (↑l * a) + temmeG a l) * hinv

/-- The remainder for `λ > 1`: `|F − ∑_{k≤m} c_k a^{−k−1}| ≤ C |a|^{−m−2}`. -/
theorem temmeF_bound_right {l : ℝ} (hl1 : 1 < l) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) :
    ∃ C : ℝ, ∀ a : ℂ, a ≠ 0 → |arg a| ≤ π / 2 - δ →
      ‖temmeH a l - temmeE a (m + 1) l‖ ≤ C / ‖a‖ ^ (m + 2) := by
  have hl0 : 0 < l := by linarith
  have hκ : 0 < (l - 1) / (l + 1) := div_pos (by linarith) (by linarith)
  obtain ⟨MD, hMD0, hMD⟩ := temme_bounds m hκ
  have hsd : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  refine ⟨MD * l / (Real.sin δ * (l - 1)), fun a ha0 ha => ?_⟩
  have hA := re_pos_of_arg ha0 hδ hδ' ha
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hreg : ∀ μ : ℝ, l ≤ μ → μ ≠ 1 := fun μ hμ h => by linarith
  have hreg' : ∀ μ : ℝ, l ≤ μ → (l - 1) / (l + 1) * (1 + |μ|) ≤ |μ - 1| := by
    intro μ hμ
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith), div_mul_eq_mul_div,
      div_le_iff₀ (by linarith)]
    nlinarith
  have hb := temme_bound_right hA (E := fun μ => temmeH a μ - temmeE a (m + 1) μ)
    (Ed := fun μ => temmeH a μ * (a - a / μ) - temmeE' a (m + 1) μ)
    (ρ := fun μ => -((temmeD m μ : ℂ) / a ^ (m + 1))) (M := MD / ‖a‖ ^ (m + 1)) hl1
    (fun μ hμ => (hasDerivAt_temmeH hA (by linarith)).sub (hasDerivAt_temmeE hA _ (hreg μ hμ)))
    (fun μ hμ => by
      have h1 := temmeH_ode a (show μ ≠ 0 by linarith)
      have h2 := temmeE_ode ha0 hA (hreg μ hμ) m
      linear_combination h1 - h2)
    (fun μ hμ => by
      rw [norm_neg, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact div_le_div_of_nonneg_right (hMD μ (hreg' μ hμ)).2 (by positivity))
    (by
      obtain ⟨MC, hMC0, hMC⟩ := temme_bounds 0 hκ
      refine ⟨(∫ t in Ioi (0 : ℝ), Real.exp (-(l * a.re * t)) * (1 + t) ^ (a.re - 1)) +
        ∑ k ∈ Finset.range (m + 1),
          (Classical.choose (temme_bounds k hκ)) / ‖a‖ ^ (k + 1), fun μ hμ => ?_⟩
      have hμ0 : 0 < μ := by linarith
      have hF := incGammaRayIntegral_eq_temmeH hA hμ0
      have hrw : temmeH a μ - temmeE a (m + 1) μ = incGammaRayIntegral a (μ * a) -
          ∑ k ∈ Finset.range (m + 1), (temmeC k μ : ℂ) / a ^ (k + 1) := by
        rw [hF, temmeE]; ring
      rw [hrw]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · refine norm_incGammaRayIntegral_le_of_re a _ (by positivity) ?_
        simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        exact mul_le_mul_of_nonneg_right hμ hA.le
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact div_le_div_of_nonneg_right
          ((Classical.choose_spec (temme_bounds k hκ)).2 μ (hreg' μ hμ)).1 (by positivity))
  have hAs := re_ge_of_arg hδ.le ha
  calc ‖temmeH a l - temmeE a (m + 1) l‖ ≤ MD / ‖a‖ ^ (m + 1) * l / (a.re * (l - 1)) := hb
    _ ≤ MD / ‖a‖ ^ (m + 1) * l / (‖a‖ * Real.sin δ * (l - 1)) := by
        have : 0 < l - 1 := by linarith
        gcongr
    _ = MD * l / (Real.sin δ * (l - 1)) / ‖a‖ ^ (m + 2) := by
        have : l - 1 ≠ 0 := by linarith
        field_simp
        ring

/-- **DLMF 8.11.7**: `Γ(a, z) ∼ z^a e^{−z} ∑ (−a)^k b_k(λ)/(z − a)^{2k+1}`, `z = λa`, `λ > 1`, as
`a → ∞` in `|ph a| ≤ π/2 − δ`, principal values. DLMF's sector `|ph a| ≤ 3π/2 − δ` (on the
Riemann surface) is `dlmf_8_11_7_sector` (`Section11EndExt.lean`). -/
theorem dlmf_8_11_7 {l : ℝ} (hl1 : 1 < l) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) :
    ∃ C : ℝ, ∀ a : ℂ, 1 ≤ ‖a‖ → |arg a| ≤ π / 2 - δ →
      ‖incGammaUpper a (l * a) - ((l : ℂ) * a) ^ a * cexp (-((l : ℂ) * a)) *
          ∑ k ∈ Finset.range n, (-a) ^ k * (((temmeB k).eval l : ℝ) : ℂ) /
            ((l : ℂ) * a - a) ^ (2 * k + 1)‖ ≤
        C * ‖((l : ℂ) * a) ^ a * cexp (-((l : ℂ) * a))‖ / ‖a‖ ^ (n + 1) := by
  obtain ⟨C, hC⟩ := temmeF_bound_right hl1 n hδ hδ'
  have hl0 : 0 < l := by linarith
  have hl1' : l ≠ 1 := by intro h; linarith
  refine ⟨C + |temmeC n l|, fun a ha1 ha => ?_⟩
  have ha0 : a ≠ 0 := by intro h; rw [h, norm_zero] at ha1; linarith
  have hA := re_pos_of_arg ha0 hδ hδ' ha
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hb := hC a ha0 ha
  have hre : 0 < ((l : ℂ) * a).re := by simp; positivity
  rw [incGammaUpper_eq_ray a hre, incGammaRayIntegral_eq_temmeH hA hl0, temme_sum ha0 hl1',
    ← mul_sub]
  have hE : temmeH a l - temmeG a l - ∑ k ∈ Finset.range n, (temmeC k l : ℂ) / a ^ (k + 1) =
      (temmeH a l - temmeE a (n + 1) l) + (temmeC n l : ℂ) / a ^ (n + 1) := by
    rw [temmeE_succ, temmeE]; ring
  rw [hE, norm_mul]
  have hX : ‖(temmeH a l - temmeE a (n + 1) l) + (temmeC n l : ℂ) / a ^ (n + 1)‖ ≤
      (C + |temmeC n l|) / ‖a‖ ^ (n + 1) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hC0 : 0 ≤ C := by
      have := (norm_nonneg _).trans hb
      exact (div_nonneg_iff.mp this).elim (fun h => h.1) fun h => by
        exfalso; have := pow_pos hna (n + 2); linarith [h.2]
    have : C / ‖a‖ ^ (n + 2) ≤ C / ‖a‖ ^ (n + 1) :=
      div_le_div_of_nonneg_left hC0 (by positivity) (pow_le_pow_right₀ ha1 (by omega))
    calc _ ≤ C / ‖a‖ ^ (n + 2) + |temmeC n l| / ‖a‖ ^ (n + 1) := by gcongr
      _ ≤ C / ‖a‖ ^ (n + 1) + |temmeC n l| / ‖a‖ ^ (n + 1) := by gcongr
      _ = _ := by ring
  calc ‖((l : ℂ) * a) ^ a * cexp (-((l : ℂ) * a))‖ * ‖_‖ ≤
      ‖((l : ℂ) * a) ^ a * cexp (-((l : ℂ) * a))‖ * ((C + |temmeC n l|) / ‖a‖ ^ (n + 1)) := by
        gcongr
    _ = _ := by ring

/-! ### §8.11(v): `S_n(x)` -/

/-- **DLMF 8.11.15**: `S_n(x) = γ(n + 1, nx)/((nx)^n e^{−nx})`. -/
noncomputable def ramanujanS (n : ℕ) (x : ℝ) : ℂ :=
  incGammaLower ((n : ℂ) + 1) ((n : ℂ) * x) / (((n : ℂ) * x) ^ n * cexp (-((n : ℂ) * x)))

theorem expPartialSum_zero (n : ℕ) : expPartialSum n 0 = 1 := by
  rw [expPartialSum, Finset.sum_range_succ']
  simp

/-- **DLMF 8.11.14**: `e^{nx} = e_n(nx) + ((nx)^n/n!) S_n(x)`. -/
theorem dlmf_8_11_14 (n : ℕ) (x : ℝ) :
    cexp ((n : ℂ) * x) = expPartialSum n ((n : ℂ) * x) + ((n : ℂ) * x) ^ n / n ! * ramanujanS n x := by
  have h47 := dlmf_8_4_7 n ((n : ℂ) * x)
  have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [ramanujanS]
  generalize (n : ℂ) * x = z at *
  by_cases hz : z ^ n = 0
  · have hz0 : z = 0 := pow_eq_zero_iff'.mp hz |>.1
    rw [hz, hz0, Complex.exp_zero, expPartialSum_zero]
    simp
  · have he : cexp z * cexp (-z) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have he0 := Complex.exp_ne_zero (-z)
    rw [h47]
    field_simp
    linear_combination he

/-- `S_n(x) = n G(x) − 1` with `a = n`. -/
theorem ramanujanS_eq {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ramanujanS n x = n * temmeG n x - 1 := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hre : 0 < (n : ℂ).re := by simp; omega
  rw [ramanujanS, temmeG, mul_comm (x : ℂ) (n : ℂ)]
  by_cases hx : x = 0
  · subst hx
    have hJ := incGammaJ_zero (b := (n : ℂ) - 1) (by simp; linarith [(show (1 : ℝ) ≤ n by exact_mod_cast hn)])
    rw [ofReal_zero, mul_zero, zero_pow (by omega), zero_mul, div_zero, Complex.exp_zero, one_mul,
      hJ, sub_add_cancel]
    field_simp
    ring
  · have hz : (n : ℂ) * x ≠ 0 := mul_ne_zero hn0 (ofReal_ne_zero.2 hx)
    have hibp := incGammaJ_ibp hre ((n : ℂ) * x)
    rw [incGammaLower_eq_cpow_mul hz, show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
      cpow_natCast, show ((n + 1 : ℕ) : ℂ) - 1 = (n : ℂ) by push_cast; ring]
    generalize (n : ℂ) * x = z at *
    have he : cexp z * cexp (-z) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have he0 := Complex.exp_ne_zero (-z)
    field_simp
    linear_combination (-(z ^ n)) * hibp - z ^ n * (n : ℂ) * incGammaJ ((n : ℂ) - 1) z * he

/-- **DLMF 8.11.19**: `d₀(x) = x/(1 − x)`, `d_k(x) = (−1)^k b_k(x)/(1 − x)^{2k+1}`. -/
noncomputable def ramanujanD (k : ℕ) (x : ℝ) : ℝ :=
  if k = 0 then x / (1 - x) else (-1) ^ k * (temmeB k).eval x / (1 - x) ^ (2 * k + 1)

/-- **DLMF 8.11.19**. -/
theorem dlmf_8_11_19 (x : ℝ) :
    ramanujanD 0 x = x / (1 - x) ∧
      ∀ k : ℕ, 1 ≤ k → ramanujanD k x = (-1) ^ k * (temmeB k).eval x / (1 - x) ^ (2 * k + 1) :=
  ⟨by simp [ramanujanD], fun k hk => by simp [ramanujanD, show k ≠ 0 by omega]⟩

theorem ramanujanD_eq (k : ℕ) {x : ℝ} (hx : x ≠ 1) :
    ramanujanD k x = -temmeC k x - if k = 0 then 1 else 0 := by
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.2 hx
  have hx1' : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [ramanujanD, temmeC, temmeB]
    field_simp
    ring
  · have hk0 : k ≠ 0 := by omega
    simp only [ramanujanD, hk0, ↓reduceIte, sub_zero, temmeC]
    rw [show 1 - x = -(x - 1) by ring, Odd.neg_pow (⟨k, rfl⟩ : Odd (2 * k + 1))]
    field_simp

/-- `S_n(x) − ∑_{k≤m} d_k(x) n^{−k} = n E_{m+1}(x)` (`a = n`). -/
theorem ramanujanS_sub_sum {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ≠ 1) (m : ℕ) :
    ramanujanS n x - ∑ k ∈ Finset.range (m + 1), (ramanujanD k x : ℂ) / (n : ℂ) ^ k =
      n * temmeE n (m + 1) x := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hd : ∑ k ∈ Finset.range (m + 1), (ramanujanD k x : ℂ) / (n : ℂ) ^ k =
      -(∑ k ∈ Finset.range (m + 1), (temmeC k x : ℂ) / (n : ℂ) ^ k) - 1 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun k => (temmeC k x : ℂ) / (n : ℂ) ^ k)]
    simp only [ramanujanD_eq _ hx, pow_zero, div_one, Nat.succ_ne_zero, ↓reduceIte, sub_zero]
    push_cast
    rw [neg_add, ← Finset.sum_neg_distrib]
    simp only [neg_div]
    ring
  rw [hd, ramanujanS_eq hn, temmeE, mul_add, Finset.mul_sum]
  have : ∀ k ∈ Finset.range (m + 1), (n : ℂ) * ((temmeC k x : ℂ) / (n : ℂ) ^ (k + 1)) =
      (temmeC k x : ℂ) / (n : ℂ) ^ k := fun k _ => by
    rw [pow_succ]; field_simp
  rw [Finset.sum_congr rfl this]
  ring

/-- The uniform bound behind 8.11.18: `|E_{m+1}(x)| ≤ C n^{−m−2}` for `x ≤ 1 − δ`. -/
theorem temmeE_bound_uniform (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, x ≤ 1 - δ →
      ‖temmeE n (m + 1) x‖ ≤ C / (n : ℝ) ^ (m + 2) := by
  have hκ : 0 < δ / 2 := by linarith
  obtain ⟨MD, hMD0, hMD⟩ := temme_bounds m hκ
  have hreg' : ∀ μ : ℝ, μ ≤ 1 - δ → δ / 2 * (1 + |μ|) ≤ |μ - 1| := by
    intro μ hμ
    rw [abs_of_neg (show μ - 1 < 0 by linarith)]
    rcases le_or_gt 0 μ with h0 | h0
    · rw [abs_of_nonneg h0]; nlinarith
    · rw [abs_of_neg h0]; nlinarith
  refine ⟨MD / δ, fun n hn x hx => ?_⟩
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hre : 0 < (n : ℂ).re := by simp; linarith
  have hreN : (n : ℂ).re = n := by simp
  have hnorm : ‖(n : ℂ) ^ (m + 1)‖ = (n : ℝ) ^ (m + 1) := by simp
  have hreg : ∀ μ : ℝ, μ ≤ 1 - δ → μ ≠ 1 := fun μ hμ h => by linarith
  have hρ : ∀ μ : ℝ, μ ≤ 1 - δ → ‖(temmeD m μ : ℂ) / (n : ℂ) ^ (m + 1)‖ ≤ MD / (n : ℝ) ^ (m + 1) :=
    fun μ hμ => by
      rw [norm_div, hnorm, Complex.norm_real, Real.norm_eq_abs]
      exact div_le_div_of_nonneg_right (hMD μ (hreg' μ hμ)).2 (by positivity)
  have hode : ∀ μ : ℝ, μ ≤ 1 - δ → μ * temmeE' n (m + 1) μ - n * (μ - 1) * temmeE n (m + 1) μ =
      μ * ((temmeD m μ : ℂ) / (n : ℂ) ^ (m + 1)) := fun μ hμ => by
    rw [temmeE_ode hn0 hre (hreg μ hμ) m]; ring
  have hgoal : MD / (n : ℝ) ^ (m + 1) / n / δ = MD / δ / (n : ℝ) ^ (m + 2) := by
    field_simp; ring
  -- the bound for `x < 0`
  have hneg : ∀ y : ℝ, y < 0 → ‖temmeE n (m + 1) y‖ ≤ MD / (n : ℝ) ^ (m + 1) / n := by
    intro y hy
    have h := temme_bound_neg hre (E := temmeE n (m + 1)) (Ed := temmeE' n (m + 1))
      (ρ := fun μ => (temmeD m μ : ℂ) / (n : ℂ) ^ (m + 1)) (M := MD / (n : ℝ) ^ (m + 1)) hy
      (fun μ _ h1 => hasDerivAt_temmeE hre _ (by intro h; linarith))
      (fun μ _ h1 => hode μ (by linarith)) (fun μ _ h1 => hρ μ (by linarith))
      (by
        obtain ⟨B, hB⟩ := (isCompact_Icc (a := y) (b := 0)).exists_bound_of_continuousOn
          (continuousOn_temmeE hre (m + 1) fun μ hμ h => by linarith [hμ.2])
        exact ⟨B, fun μ h0 h1 => hB μ ⟨h0, h1.le⟩⟩)
    rwa [hreN] at h
  have hδn : MD / (n : ℝ) ^ (m + 1) / n ≤ MD / (n : ℝ) ^ (m + 1) / n / δ :=
    le_div_self (by positivity) hδ hδ1
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · rw [← hgoal]; exact (hneg x hx0).trans hδn
  · -- continuity at `0`
    rw [← hgoal]
    have hc : ContinuousAt (temmeE n (m + 1)) 0 :=
      (hasDerivAt_temmeE hre _ (by norm_num)).continuousAt
    have hl : Tendsto (fun y => ‖temmeE n (m + 1) y‖) (𝓝[<] 0) (𝓝 ‖temmeE n (m + 1) 0‖) :=
      (hc.norm.tendsto).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hl ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
    exact (hneg y hy).trans hδn
  · have h := temme_bound_left hre (E := temmeE n (m + 1)) (Ed := temmeE' n (m + 1))
      (ρ := fun μ => (temmeD m μ : ℂ) / (n : ℂ) ^ (m + 1)) (M := MD / (n : ℝ) ^ (m + 1)) hx0
      (by linarith) (fun μ _ h1 => hasDerivAt_temmeE hre _ (by intro h; linarith))
      (fun μ _ h1 => hode μ (by linarith)) (fun μ _ h1 => hρ μ (by linarith))
      (by
        obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := x)).exists_bound_of_continuousOn
          (continuousOn_temmeE hre (m + 1) fun μ hμ h => by linarith [hμ.2])
        exact ⟨B, fun μ h0 h1 => hB μ ⟨h0.le, h1⟩⟩)
    rw [hreN] at h
    rw [← hgoal]
    refine h.trans ?_
    have h1x : 0 < 1 - x := by linarith
    have hxd : x / (1 - x) ≤ 1 / δ := by
      rw [div_le_div_iff₀ h1x hδ]; nlinarith
    calc MD / (n : ℝ) ^ (m + 1) * x / (n * (1 - x)) =
        MD / (n : ℝ) ^ (m + 1) / n * (x / (1 - x)) := by field_simp
      _ ≤ MD / (n : ℝ) ^ (m + 1) / n * (1 / δ) := by gcongr
      _ = _ := by ring

/-- **DLMF 8.11.18**: `S_n(x) ∼ ∑ d_k(x) n^{−k}` as `n → ∞`, uniformly for `x ∈ (−∞, 1 − δ]`:
`|S_n(x) − ∑_{k<N} d_k(x) n^{−k}| ≤ C n^{−N}` (`N ≥ 1`). -/
theorem dlmf_8_11_18 {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (N : ℕ) (hN : 1 ≤ N) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, x ≤ 1 - δ →
      ‖ramanujanS n x - ∑ k ∈ Finset.range N, (ramanujanD k x : ℂ) / (n : ℂ) ^ k‖ ≤
        C / (n : ℝ) ^ N := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  obtain ⟨C, hC⟩ := temmeE_bound_uniform m hδ hδ1
  refine ⟨C, fun n hn x hx => ?_⟩
  have hx1 : x ≠ 1 := by intro h; linarith
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [ramanujanS_sub_sum hn hx1, norm_mul, Complex.norm_natCast]
  calc (n : ℝ) * ‖temmeE n (m + 1) x‖ ≤ n * (C / (n : ℝ) ^ (m + 2)) :=
        mul_le_mul_of_nonneg_left (hC n hn x hx) hnr.le
    _ = C / (n : ℝ) ^ (m + 1) := by field_simp; ring

/-- **DLMF 8.11.17**: `S_n(−1) ∼ −½ + ⅛n^{−1} + (1/32)n^{−2} − (1/128)n^{−3} − (13/512)n^{−4} + ⋯`. -/
theorem dlmf_8_11_17 :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ‖ramanujanS n (-1) - (-1 / 2 + 1 / 8 * (n : ℂ)⁻¹ + 1 / 32 * (n : ℂ)⁻¹ ^ 2 -
        1 / 128 * (n : ℂ)⁻¹ ^ 3 - 13 / 512 * (n : ℂ)⁻¹ ^ 4)‖ ≤ C / (n : ℝ) ^ 5 := by
  obtain ⟨C, hC⟩ := dlmf_8_11_18 one_pos le_rfl 5 (by norm_num)
  refine ⟨C, fun n hn => ?_⟩
  have h := hC n hn (-1) (by norm_num)
  have hb : (temmeB 1).eval (-1 : ℝ) = -1 ∧ (temmeB 2).eval (-1 : ℝ) = 1 ∧
      (temmeB 3).eval (-1 : ℝ) = 1 ∧ (temmeB 4).eval (-1 : ℝ) = -13 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [temmeB, derivative_mul]
  have hsum : ∑ k ∈ Finset.range 5, (ramanujanD k (-1) : ℂ) / (n : ℂ) ^ k =
      -1 / 2 + 1 / 8 * (n : ℂ)⁻¹ + 1 / 32 * (n : ℂ)⁻¹ ^ 2 - 1 / 128 * (n : ℂ)⁻¹ ^ 3 -
        13 / 512 * (n : ℂ)⁻¹ ^ 4 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, ramanujanD]
    norm_num [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
    ring
  rwa [hsum] at h

end Azurite.DLMF
