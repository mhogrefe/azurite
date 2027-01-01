/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter2.Section11TerminantStirling
public import Azurite.Texts.DLMF.Chapter5.Section11Ratio
public import Azurite.Texts.DLMF.Chapter10.Section18Coeff
public import Azurite.Texts.DLMF.Chapter10.Section40

@[expose] public section

/-!
# DLMF §10.40: products (10.40.6, 10.40.7)

`2zI_νK_ν` and `−2zI_ν′K_ν′` have the expansions `(∑(−1)^ja_jz^{−j})(∑a_lz^{−l})` and `(∑(−1)^jb_jz^{−j})(∑b_lz^{−l})`. With
`ζ = −iz` these are `∑c_pζ^{−p}`, `∑d_pζ^{−p}`, where `c_p = hankelConv ν p` is evaluated in §10.18 (10.18.17), and
`d_{p+2} = c_{p+2} + (½(p+1)² − ν²)c_p` (`hankelConvB_add_two`) from `b_{k+1} = a_{k+1} + (k+½)a_k`. This gives the general
terms, which DLMF only describes ("by analogy with 10.18.17, 10.18.19, and 10.18.20").
-/

open Complex Finset
open scoped Real

namespace Azurite.DLMF

/-! ### Coefficients -/

/-- `b_{k+1} = a_{k+1} + (k + ½)a_k`. -/
theorem hankelB_succ' (ν : ℂ) (k : ℕ) : hankelB ν (k + 1) = hankelA ν (k + 1) + (k + 1 / 2) * hankelA ν k := by
  have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  have hf : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h8 : (8 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hankelA_succ, hankelB, hankelA, Nat.factorial_succ, pow_succ]
  push_cast
  field_simp
  ring

/-- `d_p = ∑_{j+l=p} i^jb_j(−i)^lb_l`. -/
noncomputable def hankelConvB (ν : ℂ) (p : ℕ) : ℂ :=
  convC (fun k => I ^ k * hankelB ν k) (fun k => (-I) ^ k * hankelB ν k) p

/-- `d_{p+2} = c_{p+2} + (½(p+1)² − ν²)c_p`. -/
theorem hankelConvB_add_two (ν : ℂ) (p : ℕ) :
    hankelConvB ν (p + 2) = hankelConv ν (p + 2) + (((p : ℂ) + 1) ^ 2 / 2 - ν ^ 2) * hankelConv ν p := by
  set α : ℕ → ℂ := fun k => I ^ k * hankelA ν k with hα
  set β : ℕ → ℂ := fun k => (-I) ^ k * hankelA ν k with hβ
  have hA := convA (μ := 4 * ν ^ 2) (α := α) (β := β) (hankel_alpha_rec ν) (hankel_beta_rec ν) (p + 1)
  have hB := convB (μ := 4 * ν ^ 2) (α := α) (β := β) (hankel_alpha_rec ν) (hankel_beta_rec ν) p
  set Sα : ℕ → ℂ := fun j => match j with | 0 => 0 | j + 1 => I * (j + 1 / 2) * α j with hSα
  set Sβ : ℕ → ℂ := fun j => match j with | 0 => 0 | j + 1 => -I * (j + 1 / 2) * β j with hSβ
  have e1 : ∀ k, I ^ k * hankelB ν k = α k + Sα k := fun k => by
    cases k with
    | zero => simp [hα, hSα, hankelB_zero, hankelA_zero]
    | succ k => simp only [hα, hSα]; rw [hankelB_succ', pow_succ]; ring
  have e2 : ∀ k, (-I) ^ k * hankelB ν k = β k + Sβ k := fun k => by
    cases k with
    | zero => simp [hβ, hSβ, hankelB_zero, hankelA_zero]
    | succ k => simp only [hβ, hSβ]; rw [hankelB_succ', pow_succ]; ring
  have h0 : hankelConvB ν (p + 2) = convC α β (p + 2) + ∑ x ∈ antidiagonal (p + 2), Sα x.1 * β x.2 +
      ∑ x ∈ antidiagonal (p + 2), α x.1 * Sβ x.2 + ∑ x ∈ antidiagonal (p + 2), Sα x.1 * Sβ x.2 := by
    rw [hankelConvB, convC, convC, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by rw [e1, e2]; ring
  have h1 : ∑ x ∈ antidiagonal (p + 2), Sα x.1 * β x.2 =
      ∑ x ∈ antidiagonal (p + 1), I * (x.1 + 1 / 2) * α x.1 * β x.2 := by
    rw [Nat.sum_antidiagonal_succ]; simp [hSα]
  have h2 : ∑ x ∈ antidiagonal (p + 2), α x.1 * Sβ x.2 =
      ∑ x ∈ antidiagonal (p + 1), -I * (x.2 + 1 / 2) * α x.1 * β x.2 := by
    rw [Nat.sum_antidiagonal_succ']
    simp only [hSβ, mul_zero, zero_add]
    exact sum_congr rfl fun x _ => by ring
  have h3 : ∑ x ∈ antidiagonal (p + 2), Sα x.1 * Sβ x.2 =
      ∑ x ∈ antidiagonal p, ((x.1 : ℂ) + 1 / 2) * (x.2 + 1 / 2) * α x.1 * β x.2 := by
    rw [Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ']
    simp only [hSα, hSβ, mul_zero, zero_mul, zero_add]
    exact sum_congr rfl fun x _ => by linear_combination (-((x.1 + 1 / 2) * α x.1 * ((x.2 + 1 / 2) * β x.2))) * I_sq
  have h4 : ∑ x ∈ antidiagonal (p + 1), I * (x.1 + 1 / 2) * α x.1 * β x.2 +
      ∑ x ∈ antidiagonal (p + 1), -I * (x.2 + 1 / 2) * α x.1 * β x.2 = I * convV α β (p + 1) := by
    rw [convV, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  have h5 : ∑ x ∈ antidiagonal p, ((x.1 : ℂ) + 1 / 2) * (x.2 + 1 / 2) * α x.1 * β x.2 =
      ((p : ℂ) + 1) ^ 2 / 4 * convC α β p - convW α β p / 4 := by
    rw [convC, convW, mul_sum, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun x hx => ?_
    have h' : (x.1 : ℂ) + x.2 = p := by exact_mod_cast mem_antidiagonal.mp hx
    rw [← h']; ring
  have hp : ((p : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : p + 2 ≠ 0)
  have hA' : I * convV α β (p + 1) = -2 * convC α β (p + 2) := by
    refine mul_left_cancel₀ hp ?_
    push_cast at hA
    linear_combination (1 / 4) * hA
  change _ = convC α β (p + 2) + _ * convC α β p
  rw [h0, add_assoc (convC α β (p + 2)), h1, h2, h4, h3, h5]
  linear_combination (I / 8) * hB - (-(convC α β p) / 4 * (4 * ν ^ 2 - ((p : ℂ) + 1) ^ 2) +
    convW α β p / 4) * I_sq

/-- The coefficient of `(−1)^k(2z)^{−2k}` in 10.40.7: `e_0 = 1`,
`e_{k+1} = −((2k−1)!!/(2k+2)!!) (μ − 1)(μ − 9)⋯(μ − (2k−1)²)(μ − (2k+3)(2k+1)²)`, `μ = 4ν²`, as 10.18.20
(`besselM2Coeff ν k = ((2k−1)!!/(2k)!!)(μ − 1)⋯(μ − (2k−1)²)`). -/
noncomputable def besselN2Coeff (ν : ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => -(besselM2Coeff ν k / (2 * k + 2) * (4 * ν ^ 2 - (2 * k + 3) * (2 * k + 1) ^ 2))

/-- `d_{2k} = e_k/4^k`, `d_{2k+1} = 0`. -/
theorem hankelConvB_closed (ν : ℂ) (k : ℕ) :
    hankelConvB ν (2 * k) = besselN2Coeff ν k / 4 ^ k ∧ hankelConvB ν (2 * k + 1) = 0 := by
  cases k with
  | zero =>
    refine ⟨by simp [hankelConvB, convC, besselN2Coeff, hankelB_zero], ?_⟩
    simp only [hankelConvB, convC, mul_zero, zero_add]
    rw [Nat.sum_antidiagonal_succ]
    simp [hankelB_zero]
  | succ k =>
    have hk : (2 * (k : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 2 ≠ 0)
    constructor
    · rw [show 2 * (k + 1) = 2 * k + 2 by ring, hankelConvB_add_two, show 2 * k + 2 = 2 * (k + 1) by ring,
        (hankelConv_closed ν (k + 1)).1, (hankelConv_closed ν k).1, besselM2Coeff_succ, besselN2Coeff, pow_succ]
      push_cast
      field_simp
      ring
    · rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, hankelConvB_add_two,
        show (2 * k + 1) + 2 = 2 * (k + 1) + 1 by ring, (hankelConv_closed ν (k + 1)).2, (hankelConv_closed ν k).2]
      ring

/-! ### Products of expansions at a complex point -/

theorem norm_cauchy_trunc_complex (g a : ℕ → ℂ) (K : ℕ) {ζ : ℂ} (hζ : 1 ≤ ‖ζ‖) :
    ‖(∑ k ∈ range K, g k / ζ ^ k) * (∑ s ∈ range K, a s / ζ ^ s) - ∑ s ∈ range K, convC g a s / ζ ^ s‖ ≤
      (∑ k ∈ range K, ∑ s ∈ range K, ‖g k‖ * ‖a s‖) / ‖ζ‖ ^ K := by
  have hn : 0 < ‖ζ‖ := by linarith
  have hζ0 : ζ ≠ 0 := norm_pos_iff.1 hn
  have hnc : ((‖ζ‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hn.ne'
  set v : ℂ := (‖ζ‖ : ℂ) / ζ with hv
  have hv1 : ‖v‖ = 1 := by rw [hv, norm_div, norm_real, norm_norm, div_self hn.ne']
  have e : ∀ (c : ℂ) (k : ℕ), c * v ^ k / (‖ζ‖ : ℂ) ^ k = c / ζ ^ k := fun c k => by
    rw [hv, div_pow]; field_simp
  have h := norm_cauchy_trunc_sub_le (fun k => g k * v ^ k) (fun k => a k * v ^ k) K hζ
  have hc : ∀ s, ∑ k ∈ range (s + 1), g k * v ^ k * (a (s - k) * v ^ (s - k)) = convC g a s * v ^ s := fun s => by
    rw [convC, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => g i * a j) s, sum_mul]
    refine sum_congr rfl fun k hk => ?_
    have : v ^ s = v ^ k * v ^ (s - k) := by rw [← pow_add]; congr 1; have := mem_range.1 hk; omega
    rw [this]; ring
  simpa only [hc, e, norm_mul, norm_pow, hv1, one_pow, mul_one] using h

theorem prod_expansion (g a : ℕ → ℂ) (n : ℕ) (C₁ C₂ : ℝ) : ∃ D : ℝ, ∀ ζ N₁ N₂ : ℂ, 1 ≤ ‖ζ‖ →
    ‖N₁ - ∑ k ∈ range n, g k / ζ ^ k‖ ≤ C₁ / ‖ζ‖ ^ n → ‖N₂ - ∑ k ∈ range n, a k / ζ ^ k‖ ≤ C₂ / ‖ζ‖ ^ n →
      ‖N₁ * N₂ - ∑ s ∈ range n, convC g a s / ζ ^ s‖ ≤ D / ‖ζ‖ ^ n := by
  set Bg := ∑ k ∈ range n, ‖g k‖
  set Ba := ∑ k ∈ range n, ‖a k‖
  refine ⟨|C₁| * (Ba + |C₂|) + Bg * |C₂| + ∑ k ∈ range n, ∑ s ∈ range n, ‖g k‖ * ‖a s‖,
    fun ζ N₁ N₂ hζ h1 h2 => ?_⟩
  have hp : 0 < ‖ζ‖ ^ n := pow_pos (by linarith) n
  have hs : ∀ c : ℕ → ℂ, ‖∑ k ∈ range n, c k / ζ ^ k‖ ≤ ∑ k ∈ range n, ‖c k‖ := fun c =>
    (norm_sum_le _ _).trans (sum_le_sum fun k _ => by
      rw [norm_div, norm_pow]; exact div_le_self (norm_nonneg _) (one_le_pow₀ hζ))
  set S₁ := ∑ k ∈ range n, g k / ζ ^ k
  set S₂ := ∑ k ∈ range n, a k / ζ ^ k
  have a1 : ‖N₁ - S₁‖ ≤ |C₁| / ‖ζ‖ ^ n := h1.trans (by gcongr; exact le_abs_self _)
  have a2 : ‖N₂ - S₂‖ ≤ |C₂| / ‖ζ‖ ^ n := h2.trans (by gcongr; exact le_abs_self _)
  have a3 : ‖N₂‖ ≤ Ba + |C₂| := by
    calc ‖N₂‖ = ‖S₂ + (N₂ - S₂)‖ := by rw [add_sub_cancel]
      _ ≤ Ba + |C₂| := (norm_add_le _ _).trans (add_le_add (hs a) (a2.trans
          (div_le_self (abs_nonneg _) (one_le_pow₀ hζ))))
  calc ‖N₁ * N₂ - ∑ s ∈ range n, convC g a s / ζ ^ s‖
      = ‖(N₁ - S₁) * N₂ + S₁ * (N₂ - S₂) + (S₁ * S₂ - ∑ s ∈ range n, convC g a s / ζ ^ s)‖ := by congr 1; ring
    _ ≤ |C₁| / ‖ζ‖ ^ n * (Ba + |C₂|) + Bg * (|C₂| / ‖ζ‖ ^ n) +
          (∑ k ∈ range n, ∑ s ∈ range n, ‖g k‖ * ‖a s‖) / ‖ζ‖ ^ n := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_))
          (norm_cauchy_trunc_complex g a n hζ))
        · rw [norm_mul]; gcongr
        · rw [norm_mul]; gcongr; exact hs g
    _ = _ := by ring

/-! ### 10.40.6, 10.40.7 -/

/-- `∑(−1)^kc_kz^{−k}` and `∑c_kz^{−k}` in terms of `ζ = −iz`. -/
theorem sums_neg_I (c : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    ∑ k ∈ range n, (-1) ^ k * c k / z ^ k = ∑ k ∈ range n, I ^ k * c k / (-I * z) ^ k ∧
    ∑ k ∈ range n, c k / z ^ k = ∑ k ∈ range n, (-I) ^ k * c k / (-I * z) ^ k := by
  have h1 : (-I) ^ 2 = -1 := by rw [neg_sq, I_sq]
  have hI : ∀ k : ℕ, (-I) ^ k ≠ 0 := fun k => pow_ne_zero _ (neg_ne_zero.2 I_ne_zero)
  constructor <;> refine sum_congr rfl fun k _ => ?_
  · have : (-1 : ℂ) ^ k * (-I) ^ k = I ^ k := by rw [← mul_pow]; congr 1; ring
    rw [mul_pow, ← this, mul_right_comm, mul_comm ((-I) ^ k), mul_div_mul_right _ _ (hI k)]
  · rw [mul_pow, mul_div_mul_left _ _ (hI k)]

theorem even_sum_neg_I {d e : ℕ → ℂ} (h : ∀ k, d (2 * k) = e k / 4 ^ k ∧ d (2 * k + 1) = 0) (K : ℕ) (z : ℂ) :
    ∑ s ∈ range (2 * K), d s / (-I * z) ^ s = ∑ k ∈ range K, (-1) ^ k * e k / (2 * z) ^ (2 * k) := by
  rw [sum_range_two_mul_split]
  refine sum_congr rfl fun k _ => ?_
  rw [(h k).1, (h k).2, zero_div, add_zero, pow_mul, pow_mul, mul_pow, mul_pow, neg_sq, I_sq, mul_pow, mul_pow]
  have h1 : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  have h2 : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  rcases eq_or_ne ((z ^ 2) ^ k) 0 with h0 | h0
  · rw [h0]; simp
  · rw [show ((2 : ℂ) ^ 2) ^ k = 4 ^ k by norm_num]
    field_simp
    linear_combination (-(e k)) * h1

theorem besselIPre_mul_KPre {z : ℂ} (hz : z ≠ 0) : besselIPre (log z) * besselKPre (log z) = 1 / (2 * z) := by
  have hπ := Real.pi_pos
  have h1 : ((1 / √(2 * π) : ℝ) : ℂ) * ((√(π / 2) : ℝ) : ℂ) = 1 / 2 := by
    have : 1 / √(2 * π) * √(π / 2) = 1 / 2 := by
      rw [show 2 * π = 4 * (π / 2) by ring, Real.sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have : 0 < √(π / 2) := Real.sqrt_pos.2 (by positivity)
      field_simp
    rw [← ofReal_mul, this]; push_cast; rfl
  have h2 : cexp (-(log z / 2)) * cexp (-(log z / 2)) = z⁻¹ := by
    rw [← Complex.exp_add, show -(log z / 2) + -(log z / 2) = -log z by ring, Complex.exp_neg, Complex.exp_log hz]
  have h3 : cexp (cexp (log z)) * cexp (-cexp (log z)) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [besselIPre, besselKPre, show 1 / (2 * z) = 1 / 2 * z⁻¹ by field_simp, ← h1, ← h2]
  linear_combination (((1 / √(2 * π) : ℝ) : ℂ) * ((√(π / 2) : ℝ) : ℂ) *
    (cexp (-(log z / 2)) * cexp (-(log z / 2)))) * h3

/-- **DLMF 10.40.6** with the general term (`besselM2Coeff ν k = (1·3⋯(2k−1))/(2·4⋯2k)(μ − 1)(μ − 9)⋯(μ − (2k−1)²)`,
`μ = 4ν²`): as `z → ∞` in `|ph z| ≤ ½π − δ`,
`I_ν(z)K_ν(z) = (1/(2z))(∑_{k<K}(−1)^k besselM2Coeff ν k/(2z)^{2k} + O(z^{−2K}))`. -/
theorem dlmf_10_40_6 (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (K : ℕ) :
    ∃ C R : ℝ, ∀ z : ℂ, |arg z| ≤ π / 2 - δ → R ≤ ‖z‖ → ∃ ρ : ℂ, ‖ρ‖ ≤ C / ‖z‖ ^ (2 * K) ∧
      besselI ν z * besselK ν z =
        1 / (2 * z) * (∑ k ∈ range K, (-1) ^ k * besselM2Coeff ν k / (2 * z) ^ (2 * k) + ρ) := by
  have hπ := Real.pi_pos
  obtain ⟨C₁, R₁, h₁⟩ := besselIN_expansion ν hδ hδ' (2 * K)
  obtain ⟨C₂, R₂, h₂⟩ := besselKN_expansion ν hδ hδ' (2 * K)
  obtain ⟨C, h⟩ := prod_expansion (fun k => I ^ k * hankelA ν k) (fun k => (-I) ^ k * hankelA ν k) (2 * K) C₁ C₂
  refine ⟨C, max (Real.exp R₁) (max (Real.exp R₂) 1), fun z hz hR => ?_⟩
  obtain ⟨hz0, hR1⟩ := log_re_ge ((le_max_left _ _).trans hR)
  obtain ⟨_, hR2⟩ := log_re_ge (((le_max_left _ _).trans (le_max_right _ _)).trans hR)
  have hz1 : 1 ≤ ‖z‖ := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hn : ‖-I * z‖ = ‖z‖ := by rw [norm_mul, norm_neg, norm_I, one_mul]
  have a1 := h₁ (log z) (by rwa [Complex.log_im]) hR1
  have a2 := h₂ (log z) (by rw [Complex.log_im]; linarith) hR2
  rw [sum_log hz0, (log_facts hz0 0).2, ← div_eq_mul_inv, (sums_neg_I _ _ _).1, ← hn] at a1
  rw [sum_log hz0, (log_facts hz0 0).2, ← div_eq_mul_inv, (sums_neg_I _ _ _).2, ← hn] at a2
  have b := h (-I * z) _ _ (by rwa [hn]) a1 a2
  have hc := even_sum_neg_I (d := hankelConv ν) (e := besselM2Coeff ν) (hankelConv_closed ν) K z
  rw [show (∑ s ∈ range (2 * K), convC (fun k => I ^ k * hankelA ν k) (fun k => (-I) ^ k * hankelA ν k) s /
    (-I * z) ^ s) = _ from hc, hn] at b
  refine ⟨_, b, ?_⟩
  rw [add_sub_cancel, ← besselIPre_mul_KPre hz0, ← besselIL_log ν hz0, ← besselKL_log ν hz0, besselIL_eq_IN,
    besselKL_eq_KN]
  ring

/-- `K_ν′(z)` on the principal sheet. -/
theorem deriv_besselK_eq_KDL (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) : deriv (besselK ν) z = besselKDL ν (log z) := by
  have hz0 := slitPlane_ne_zero hz
  have h : HasDerivAt (fun z => besselKL ν (log z)) (deriv (besselKL ν) (log z) * z⁻¹) z :=
    (differentiable_besselKL ν (log z)).hasDerivAt.comp z (Complex.hasDerivAt_log hz)
  have e : besselK ν =ᶠ[nhds z] fun z => besselKL ν (log z) :=
    (isOpen_slitPlane.mem_nhds hz |> Filter.eventually_of_mem) fun x hx => (besselKL_log ν (slitPlane_ne_zero hx)).symm
  rw [e.deriv_eq, h.deriv, besselKDL, Complex.exp_neg, Complex.exp_log hz0, mul_comm]

/-- **DLMF 10.40.7** with the general term (`besselN2Coeff`): as `z → ∞` in `|ph z| ≤ ½π − δ`,
`I_ν′(z)K_ν′(z) = −(1/(2z))(∑_{k≤K}(−1)^k besselN2Coeff ν k/(2z)^{2k} + O(z^{−2K−2}))`. -/
theorem dlmf_10_40_7 (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (K : ℕ) :
    ∃ C R : ℝ, ∀ z : ℂ, |arg z| ≤ π / 2 - δ → R ≤ ‖z‖ → ∃ ρ : ℂ, ‖ρ‖ ≤ C / ‖z‖ ^ (2 * (K + 1)) ∧
      deriv (besselI ν) z * deriv (besselK ν) z =
        -(1 / (2 * z) * (∑ k ∈ range (K + 1), (-1) ^ k * besselN2Coeff ν k / (2 * z) ^ (2 * k) + ρ)) := by
  have hπ := Real.pi_pos
  obtain ⟨C₁, R₁, h₁⟩ := besselIN_deriv_expansion ν hδ hδ' (2 * K + 1)
  obtain ⟨C₂, R₂, h₂⟩ := hankelH1_deriv_expansion ν hδ hδ' (2 * K + 1)
  obtain ⟨C, h⟩ := prod_expansion (fun k => I ^ k * hankelB ν k) (fun k => (-I) ^ k * hankelB ν k) (2 * (K + 1)) C₁ C₂
  refine ⟨C, max (Real.exp R₁) (max (Real.exp R₂) 1), fun z hz hR => ?_⟩
  obtain ⟨hz0, hR1⟩ := log_re_ge ((le_max_left _ _).trans hR)
  obtain ⟨_, hR2⟩ := log_re_ge (((le_max_left _ _).trans (le_max_right _ _)).trans hR)
  have hz1 : 1 ≤ ‖z‖ := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hs : z ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨fun h => by rw [h, abs_of_pos hπ] at hz; linarith, hz0⟩
  have hn : ‖-I * z‖ = ‖z‖ := by rw [norm_mul, norm_neg, norm_I, one_mul]
  obtain ⟨e1, e2⟩ := add_half_re_im (log z)
  obtain ⟨l, u⟩ := abs_le.1 hz
  have a1 := h₁ (log z) (by rwa [Complex.log_im]) hR1
  have a2 := h₂ (log z + π / 2 * I) (by rw [e2, Complex.log_im]; linarith) (by rw [e2, Complex.log_im]; linarith)
    (by rwa [e1])
  rw [show 2 * K + 1 + 1 = 2 * (K + 1) by ring] at a1 a2
  rw [sum_log hz0, (log_facts hz0 0).2, ← div_eq_mul_inv, (sums_neg_I _ _ _).1, ← hn] at a1
  rw [sum_shift_half, e1, sum_log hz0, (log_facts hz0 0).2, ← div_eq_mul_inv, (sums_neg_I _ _ _).2, ← hn] at a2
  have b := h (-I * z) _ _ (by rwa [hn]) a1 a2
  have hc := even_sum_neg_I (d := hankelConvB ν) (e := besselN2Coeff ν) (hankelConvB_closed ν) (K + 1) z
  rw [show (∑ s ∈ range (2 * (K + 1)), convC (fun k => I ^ k * hankelB ν k) (fun k => (-I) ^ k * hankelB ν k) s /
    (-I * z) ^ s) = _ from hc, hn] at b
  refine ⟨_, b, ?_⟩
  have hp : besselIPre (log z) = cexp z / (2 * π * z) ^ (1 / 2 : ℂ) := by
    rw [besselIPre_eq (by rw [Complex.log_im]; linarith), Complex.exp_log hz0]
  rw [add_sub_cancel, ← besselIPre_mul_KPre hz0, deriv_besselI_eq_IN ν hs, deriv_besselK_eq_KDL ν hs, besselKDL_eq, hp]
  ring

/-- The coefficients printed in 10.40.6 and 10.40.7 (`μ = 4ν²`). -/
theorem dlmf_10_40_6_7_coeffs (ν : ℂ) :
    besselM2Coeff ν 0 = 1 ∧ besselM2Coeff ν 1 = 1 / 2 * (4 * ν ^ 2 - 1) ∧
    besselM2Coeff ν 2 = 1 * 3 / (2 * 4) * ((4 * ν ^ 2 - 1) * (4 * ν ^ 2 - 9)) ∧
    besselN2Coeff ν 0 = 1 ∧ besselN2Coeff ν 1 = -(1 / 2 * (4 * ν ^ 2 - 3)) ∧
    besselN2Coeff ν 2 = -(1 / (2 * 4) * ((4 * ν ^ 2 - 1) * (4 * ν ^ 2 - 45))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [besselN2Coeff, besselM2Coeff, prod_range_succ, prod_range_zero] <;>
    push_cast <;> ring

end Azurite.DLMF
