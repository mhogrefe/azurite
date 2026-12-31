/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter5.Section4Series
public import Azurite.Texts.DLMF.Chapter10.Section63

@[expose] public section

/-!
# DLMF §10.65: Power series of the Kelvin functions

With `u = ¼x²` and `c_k = 1/(k! Γ(ν+k+1))`: `ber_ν x + i bei_ν x = (½x)^ν e^{3νπi/4} ∑ c_k (iu)^k`.

* **10.65.1**, **10.65.2**: real and imaginary parts.
* **10.65.3–5**: real and imaginary parts of 10.31.1.
* **10.65.6**: the product of the series with its conjugate. The coefficients are `∑_{i+j=n} (−1)^j c_i c_j`, which vanish for odd
  `n` and are `(−1)^m/(m! Γ(ν+m+1)Γ(ν+2m+1))` for `n = 2m` (`altConv_even`): a recurrence for `ν > 0`, from
  `k(k+ν)c_k = c_{k−1}`, and then for all `ν` by analyticity.
* **10.65.7–9**: from 10.65.6, `p′ = 2r` and 10.63.6.
-/

open Complex Filter Topology Finset
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The convolution identity -/

/-- `∑_{i+j=n} (−1)^j w(i,j) c_i c_j`, `c_k = 1/(k! Γ(ν+k+1))`. -/
noncomputable def altConv (ν : ℂ) (w : ℕ → ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ antidiagonal n, (-1) ^ p.2 * w p.1 p.2 * (besselIC ν p.1 * besselIC ν p.2)

theorem besselIC_succ (ν : ℂ) (k : ℕ) : ((k : ℂ) + 1) * (k + 1 + ν) * besselIC ν (k + 1) = besselIC ν k := by
  have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hf : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have h := inv_Gamma_eq_mul_inv_Gamma_add_one (ν + k + 1)
  rw [besselIC_eq, besselIC_eq, one_div, one_div, mul_inv, mul_inv, h, Nat.factorial_succ]
  push_cast
  rw [show ν + (k + 1 : ℂ) + 1 = ν + k + 1 + 1 by ring]
  field_simp
  ring

theorem altConv_shift_left (ν : ℂ) (w : ℕ → ℕ → ℂ) (n : ℕ) :
    altConv ν (fun i j => (i : ℂ) * (i + ν) * w i j) (n + 1) = altConv ν (fun i j => w (i + 1) j) n := by
  rw [altConv, Finset.Nat.sum_antidiagonal_succ, altConv]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
  refine sum_congr rfl fun p _ => ?_
  rw [← besselIC_succ ν p.1]; push_cast; ring

theorem altConv_shift_right (ν : ℂ) (w : ℕ → ℕ → ℂ) (n : ℕ) :
    altConv ν (fun i j => (j : ℂ) * (j + ν) * w i j) (n + 1) = -altConv ν (fun i j => w i (j + 1)) n := by
  rw [altConv, Finset.Nat.sum_antidiagonal_succ', altConv, ← sum_neg_distrib]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
  refine sum_congr rfl fun p _ => ?_
  rw [← besselIC_succ ν p.2]; push_cast; ring

/-- Linear relations between weights on `i + j = n`. -/
theorem altConv_congr (ν : ℂ) {n : ℕ} {w w' : ℕ → ℕ → ℂ} (h : ∀ i j : ℕ, i + j = n → w i j = w' i j) :
    altConv ν w n = altConv ν w' n :=
  sum_congr rfl fun p hp => by rw [h p.1 p.2 (mem_antidiagonal.1 hp)]

theorem altConv_add (ν : ℂ) (w w' : ℕ → ℕ → ℂ) (n : ℕ) :
    altConv ν (fun i j => w i j + w' i j) n = altConv ν w n + altConv ν w' n := by
  simp only [altConv, ← sum_add_distrib]; exact sum_congr rfl fun p _ => by ring

theorem altConv_smul (ν c : ℂ) (w : ℕ → ℕ → ℂ) (n : ℕ) :
    altConv ν (fun i j => c * w i j) n = c * altConv ν w n := by
  simp only [altConv, mul_sum]; exact sum_congr rfl fun p _ => by ring

/-- `(n+1)(n+2)(…)`: the recurrence of the convolution. -/
theorem altConv_rec (ν : ℂ) (n : ℕ) :
    (n + 1 + ν) * (n + 2) * (n + 2 + ν) * (n + 2 + 2 * ν) * altConv ν (fun _ _ => 1) (n + 2) =
      -4 * altConv ν (fun _ _ => 1) n := by
  -- `2∑ij = N(N+ν)∑1`
  have h1 : 2 * altConv ν (fun i j => (i : ℂ) * j) (n + 2) =
      (n + 2) * (n + 2 + ν) * altConv ν (fun _ _ => 1) (n + 2) := by
    have a := altConv_shift_left ν (fun _ _ => 1) (n + 1)
    have b := altConv_shift_right ν (fun _ _ => 1) (n + 1)
    have c : altConv ν (fun i j => (n + 2) * (n + 2 + ν) * 1) (n + 2) =
        altConv ν (fun i j => (2 * ((i : ℂ) * j) + (i * (i + ν) * 1)) + j * (j + ν) * 1) (n + 2) :=
      altConv_congr ν fun i j hij => by
        have : (i : ℂ) + j = n + 2 := by exact_mod_cast hij
        rw [← this]; ring
    rw [altConv_smul, altConv_add, altConv_add, altConv_smul, a, b] at c
    linear_combination -c
  -- `(N+2ν)∑ij = −∑(i−j)` one step down
  have h2 : (n + 2 + 2 * ν) * altConv ν (fun i j => (i : ℂ) * j) (n + 2) =
      -altConv ν (fun i j => (i : ℂ) - j) (n + 1) := by
    have a := altConv_shift_left ν (fun _ j => (j : ℂ)) (n + 1)
    have b := altConv_shift_right ν (fun i _ => (i : ℂ)) (n + 1)
    have c : altConv ν (fun i j => (n + 2 + 2 * ν) * ((i : ℂ) * j)) (n + 2) =
        altConv ν (fun i j => (i : ℂ) * (i + ν) * j + j * (j + ν) * i) (n + 2) :=
      altConv_congr ν fun i j hij => by
        have : (i : ℂ) + j = n + 2 := by exact_mod_cast hij
        rw [← this]; ring
    rw [altConv_smul, altConv_add, a, b] at c
    have d := altConv_add ν (fun i _ => (i : ℂ)) (fun _ j => (-1 : ℂ) * j) (n + 1)
    rw [altConv_smul] at d
    have e : altConv ν (fun i j => (i : ℂ) - j) (n + 1) = altConv ν (fun i j => (i : ℂ) + -1 * j) (n + 1) :=
      altConv_congr ν fun i j _ => by ring
    rw [c, e, d]; ring
  -- `(N+ν)∑(i−j) = 2∑1` one step down
  have h3 : (n + 1 + ν) * altConv ν (fun i j => (i : ℂ) - j) (n + 1) = 2 * altConv ν (fun _ _ => 1) n := by
    have a := altConv_shift_left ν (fun _ _ => 1) n
    have b := altConv_shift_right ν (fun _ _ => 1) n
    have c : altConv ν (fun i j => (n + 1 + ν) * ((i : ℂ) - j)) (n + 1) =
        altConv ν (fun i j => (i : ℂ) * (i + ν) * 1 + -1 * (j * (j + ν) * 1)) (n + 1) :=
      altConv_congr ν fun i j hij => by
        have : (i : ℂ) + j = n + 1 := by exact_mod_cast hij
        rw [← this]; ring
    rw [altConv_smul, altConv_add, altConv_smul, a, b] at c
    rw [c]; ring
  linear_combination -((n + 1 + ν) * (n + 2 + 2 * ν)) * h1 + 2 * (n + 1 + ν) * h2 - 2 * h3

theorem altConv_odd (ν : ℂ) {n : ℕ} (hn : Odd n) : altConv ν (fun _ _ => 1) n = 0 := by
  have h : altConv ν (fun _ _ => 1) n = -altConv ν (fun _ _ => 1) n := by
    conv_lhs => rw [altConv, ← Finset.Nat.sum_antidiagonal_swap]
    rw [altConv, ← sum_neg_distrib]
    refine sum_congr rfl fun p hp => ?_
    have hp' := mem_antidiagonal.1 hp
    have e : (-1 : ℂ) ^ p.1 = -(-1) ^ p.2 := by
      have h1 : (-1 : ℂ) ^ p.1 * (-1) ^ p.2 = -1 := by rw [← pow_add, hp', hn.neg_one_pow]
      have h2 : (-1 : ℂ) ^ p.2 * (-1) ^ p.2 = 1 := by rw [← mul_pow]; norm_num
      linear_combination (-1 : ℂ) ^ p.2 * h1 - (-1 : ℂ) ^ p.1 * h2
    rw [Prod.snd_swap, Prod.fst_swap, e]; ring
  exact self_eq_neg.1 h

/-- `∑_{i+j=2m} (−1)^j c_i c_j = (−1)^m/(m! Γ(ν+m+1)Γ(ν+2m+1))`, every complex `ν`. -/
theorem altConv_even (ν : ℂ) (m : ℕ) : altConv ν (fun _ _ => 1) (2 * m) =
    (-1) ^ m * ((Gamma (ν + m + 1))⁻¹ * (Gamma (ν + 2 * m + 1))⁻¹ / m !) := by
  have hpos : ∀ ν : ℂ, 0 < ν.re → ∀ m : ℕ, altConv ν (fun _ _ => 1) (2 * m) =
      (-1) ^ m * ((Gamma (ν + m + 1))⁻¹ * (Gamma (ν + 2 * m + 1))⁻¹ / m !) := by
    intro ν hν m
    induction m with
    | zero => simp [altConv, besselIC_eq]
    | succ m ih =>
      have h := altConv_rec ν (2 * m)
      rw [ih] at h
      have ne (a : ℝ) (ha : 0 ≤ a) : (a : ℂ) + ν ≠ 0 := fun h0 => by
        have := congrArg re h0; rw [add_re, ofReal_re, zero_re] at this; linarith
      have n1 : (2 * m + 1 : ℂ) + ν ≠ 0 := by simpa using ne (2 * m + 1) (by positivity)
      have n2 : (2 * m + 2 : ℂ) + ν ≠ 0 := by simpa using ne (2 * m + 2) (by positivity)
      have n3 : (m + 1 : ℂ) + ν ≠ 0 := by simpa using ne (m + 1) (by positivity)
      have n4 : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      have hf : (m ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
      have g1 := inv_Gamma_eq_mul_inv_Gamma_add_one (ν + m + 1)
      have g2 := inv_Gamma_eq_mul_inv_Gamma_add_one (ν + 2 * m + 1)
      have g3 := inv_Gamma_eq_mul_inv_Gamma_add_one (ν + 2 * m + 1 + 1)
      rw [g1, g2, g3] at h
      push_cast at h
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, Nat.factorial_succ]
      push_cast
      rw [show ν + (m + 1 : ℂ) + 1 = ν + m + 1 + 1 by ring,
        show ν + 2 * (m + 1 : ℂ) + 1 = ν + 2 * m + 1 + 1 + 1 by ring]
      generalize (Gamma (ν + m + 1 + 1))⁻¹ = A at h ⊢
      generalize (Gamma (ν + 2 * m + 1 + 1 + 1))⁻¹ = B at h ⊢
      have n5 : ((2 * m + 1 : ℂ) + ν) * (2 * m + 2) * (2 * m + 2 + ν) * (2 * m + 2 + 2 * ν) ≠ 0 := by
        have n6 : (2 * m + 2 : ℂ) ≠ 0 := by
          rw [show (2 * m + 2 : ℂ) = 2 * (m + 1) by ring]; exact mul_ne_zero two_ne_zero n4
        have n7 : (2 * m + 2 + 2 * ν : ℂ) ≠ 0 := by
          rw [show (2 * m + 2 + 2 * ν : ℂ) = 2 * (m + 1 + ν) by ring]; exact mul_ne_zero two_ne_zero n3
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero n1 n6) n2) n7
      refine mul_left_cancel₀ n5 (h.trans ?_)
      rw [pow_succ]
      field_simp
      ring
  -- analytic continuation in `ν`
  have hc (k : ℕ) : Differentiable ℂ fun ν : ℂ => besselIC ν k := by
    have : (fun ν : ℂ => besselIC ν k) = fun ν => (k ! : ℂ)⁻¹ * (Gamma (ν + k + 1))⁻¹ :=
      funext fun ν => by rw [besselIC_eq, one_div, mul_inv]
    rw [this]
    exact (Complex.differentiable_one_div_Gamma.comp (by fun_prop : Differentiable ℂ fun ν : ℂ => ν + k + 1)).const_mul _
  have hL : Differentiable ℂ fun ν => altConv ν (fun _ _ => 1) (2 * m) := by
    unfold altConv
    exact Differentiable.fun_sum fun p _ => ((hc p.1).mul (hc p.2)).const_mul _
  have hR : Differentiable ℂ fun ν : ℂ => (-1) ^ m * ((Gamma (ν + m + 1))⁻¹ * (Gamma (ν + 2 * m + 1))⁻¹ / m !) :=
    (((Complex.differentiable_one_div_Gamma.comp (by fun_prop : Differentiable ℂ fun ν : ℂ => ν + m + 1)).mul
      (Complex.differentiable_one_div_Gamma.comp (by fun_prop : Differentiable ℂ fun ν : ℂ => ν + 2 * m + 1))).div_const
        _).const_mul _
  have h := AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 1) (fun z _ => hL.analyticAt z) (fun z _ => hR.analyticAt z) (by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (show (0 : ℝ) < (1 : ℂ).re by simp)] with μ hμ
    exact hpos μ hμ m)
  exact congrFun h ν

/-! ### (i) `ber_ν` and `bei_ν` -/

/-- `c_k = 1/(k! Γ(ν+k+1))`, real. -/
noncomputable def kelvinC (ν : ℝ) (k : ℕ) : ℝ := 1 / (k ! * Real.Gamma (ν + k + 1))

theorem kelvinC_ofReal (ν : ℝ) (k : ℕ) : (kelvinC ν k : ℂ) = besselIC ν k := by
  rw [besselIC_eq, kelvinC, show (ν : ℂ) + k + 1 = ((ν + k + 1 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
  push_cast; rfl

/-- `ber_ν x + i bei_ν x = (½x)^ν e^{3νπi/4} ∑ c_k(iu)^k`, `u = ¼x²`; for `x ≥ 0`, or for `ν = 0`. -/
theorem kelvinJ_eq_pseries (ν : ℝ) {x : ℝ} (hx : 0 ≤ x ∨ ν = 0) : kelvinJ ν x =
    (((1 / 2 * x) ^ ν : ℝ) : ℂ) * cexp ((3 / 4 * ν * π : ℝ) * I) *
      pseries (besselIC ν) (I * ((1 / 4 * x ^ 2 : ℝ) : ℂ)) := by
  have hp := Real.pi_pos
  have h1 : (1 / 2 * ((x : ℂ) * cexp (3 * π / 4 * I))) ^ (ν : ℂ) =
      (((1 / 2 * x) ^ ν : ℝ) : ℂ) * cexp ((3 / 4 * ν * π : ℝ) * I) := by
    rcases hx with hx | rfl
    · rw [show 1 / 2 * ((x : ℂ) * cexp (3 * π / 4 * I)) = ((1 / 2 * x : ℝ) : ℂ) * cexp (3 * π / 4 * I) by
        push_cast; ring, Complex.ofReal_mul_cpow (by positivity), ofReal_cpow (by positivity),
        cpow_def_of_ne_zero (Complex.exp_ne_zero _),
        show (3 * π / 4 * I : ℂ) = ((3 * π / 4 : ℝ) : ℂ) * I by push_cast; rfl,
        Complex.log_exp (by simp; linarith) (by simp; linarith)]
      congr 2; push_cast; ring
    · simp
  have h2 : (1 / 4 * ((x : ℂ) * cexp (3 * π / 4 * I)) ^ 2) = -(I * ((1 / 4 * x ^ 2 : ℝ) : ℂ)) := by
    have : cexp (3 * π / 4 * I) ^ 2 = -I := by
      rw [sq, ← Complex.exp_add, show (3 * π / 4 * I + 3 * π / 4 * I : ℂ) = π * I + π / 2 * I by ring, Complex.exp_add,
        Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]; ring
    rw [mul_pow, this]; push_cast; ring
  rw [kelvinJ, besselJ, h1, h2, pseries]
  congr 1
  refine tsum_congr fun k => ?_
  rw [besselIC_eq, ← mul_pow, neg_one_mul, neg_neg]; ring

/-- `i^k = e^{½kπi}`. -/
theorem I_pow_eq_exp (k : ℕ) : I ^ k = cexp ((1 / 2 * k * π : ℝ) * I) := by
  rw [show ((1 / 2 * k * π : ℝ) : ℂ) * I = k * (π / 2 * I) by push_cast; ring, Complex.exp_natCast_mul,
    Complex.exp_pi_div_two_mul_I]

/-- The series of `ber_ν + i bei_ν` termwise, with its summability. -/
theorem kelvinJ_series (ν x : ℝ) :
    HasSum (fun k : ℕ => ((kelvinC ν k * (1 / 4 * x ^ 2) ^ k : ℝ) : ℂ) * cexp ((3 / 4 * ν * π + 1 / 2 * k * π : ℝ) * I))
      (cexp ((3 / 4 * ν * π : ℝ) * I) * pseries (besselIC ν) (I * ((1 / 4 * x ^ 2 : ℝ) : ℂ))) := by
  have h := ((besselIC_entire ν).summable (I * ((1 / 4 * x ^ 2 : ℝ) : ℂ))).hasSum.mul_left (cexp ((3 / 4 * ν * π : ℝ) * I))
  refine h.congr_fun fun k => ?_
  rw [mul_pow I, I_pow_eq_exp, ← kelvinC_ofReal, ofReal_add, add_mul, Complex.exp_add]
  push_cast; ring

/-- **DLMF 10.65.1**, `x ≥ 0`, real `ν`. -/
theorem dlmf_10_65_1 (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    kelvinBer ν x = (1 / 2 * x) ^ ν * ∑' k : ℕ, Real.cos (3 / 4 * ν * π + 1 / 2 * k * π) /
      (k ! * Real.Gamma (ν + k + 1)) * (1 / 4 * x ^ 2) ^ k ∧
    kelvinBei ν x = (1 / 2 * x) ^ ν * ∑' k : ℕ, Real.sin (3 / 4 * ν * π + 1 / 2 * k * π) /
      (k ! * Real.Gamma (ν + k + 1)) * (1 / 4 * x ^ 2) ^ k := by
  have h := kelvinJ_series ν x
  rw [kelvinBer, kelvinBei, kelvinJ_eq_pseries ν (Or.inl hx), mul_assoc, re_ofReal_mul, im_ofReal_mul]
  constructor
  · rw [← (Complex.hasSum_re h).tsum_eq]
    congr 1; refine tsum_congr fun k => ?_
    rw [re_ofReal_mul, exp_ofReal_mul_I_re, kelvinC]; ring
  · rw [← (Complex.hasSum_im h).tsum_eq]
    congr 1; refine tsum_congr fun k => ?_
    rw [im_ofReal_mul, exp_ofReal_mul_I_im, kelvinC]; ring

/-- Even and odd parts of `∑ a_k cos(½kπ)`, `∑ a_k sin(½kπ)`. -/
theorem tsum_cos_half_pi (a : ℕ → ℝ) :
    ∑' k : ℕ, Real.cos (1 / 2 * k * π) * a k = ∑' k : ℕ, (-1) ^ k * a (2 * k) ∧
    ∑' k : ℕ, Real.sin (1 / 2 * k * π) * a k = ∑' k : ℕ, (-1) ^ k * a (2 * k + 1) := by
  constructor
  · have hi : Function.Injective fun k : ℕ => 2 * k := fun a b h => by simpa using h
    rw [← hi.tsum_eq]
    · refine tsum_congr fun k => ?_
      rw [show 1 / 2 * ((2 * k : ℕ) : ℝ) * π = k * π by push_cast; ring, Real.cos_nat_mul_pi]
    · intro k hk
      by_contra hne
      refine hk ?_
      have ho : Odd k := by
        rw [← Nat.not_even_iff_odd]; exact fun ⟨m, hm⟩ => hne ⟨m, by dsimp only; omega⟩
      obtain ⟨m, rfl⟩ := ho
      have : Real.cos (1 / 2 * ((2 * m + 1 : ℕ) : ℝ) * π) = 0 := by
        rw [show 1 / 2 * ((2 * m + 1 : ℕ) : ℝ) * π = m * π + π / 2 by push_cast; ring, Real.cos_add_pi_div_two,
          Real.sin_nat_mul_pi, neg_zero]
      dsimp only; rw [this, zero_mul]
  · have hi : Function.Injective fun k : ℕ => 2 * k + 1 := fun a b h => by simpa using h
    rw [← hi.tsum_eq]
    · refine tsum_congr fun k => ?_
      rw [show 1 / 2 * ((2 * k + 1 : ℕ) : ℝ) * π = k * π + π / 2 by push_cast; ring, Real.sin_add_pi_div_two,
        Real.cos_nat_mul_pi]
    · intro k hk
      by_contra hne
      refine hk ?_
      have he : Even k := by
        rw [← Nat.not_odd_iff_even]; exact fun ⟨m, hm⟩ => hne ⟨m, by dsimp only; omega⟩
      obtain ⟨m, rfl⟩ := he
      have : Real.sin (1 / 2 * ((m + m : ℕ) : ℝ) * π) = 0 := by
        rw [show 1 / 2 * ((m + m : ℕ) : ℝ) * π = m * π by push_cast; ring, Real.sin_nat_mul_pi]
      dsimp only; rw [this, zero_mul]

/-- **DLMF 10.65.2**, every real `x`. -/
theorem dlmf_10_65_2 (x : ℝ) :
    kelvinBer 0 x = ∑' k : ℕ, (-1) ^ k * ((1 / 4 * x ^ 2) ^ (2 * k) / ((2 * k) ! : ℝ) ^ 2) ∧
    kelvinBei 0 x = ∑' k : ℕ, (-1) ^ k * ((1 / 4 * x ^ 2) ^ (2 * k + 1) / ((2 * k + 1) ! : ℝ) ^ 2) := by
  have h := kelvinJ_series 0 x
  have hc (k : ℕ) : kelvinC 0 k = 1 / (k ! : ℝ) ^ 2 := by
    rw [kelvinC, zero_add, Real.Gamma_nat_eq_factorial, sq]
  have e := kelvinJ_eq_pseries 0 (x := x) (Or.inr rfl)
  rw [Real.rpow_zero, ofReal_one, one_mul] at e
  obtain ⟨a, b⟩ := tsum_cos_half_pi fun k => (1 / 4 * x ^ 2) ^ k / (k ! : ℝ) ^ 2
  constructor
  · rw [← a, kelvinBer, e, ← (Complex.hasSum_re h).tsum_eq]
    refine tsum_congr fun k => ?_
    rw [re_ofReal_mul, exp_ofReal_mul_I_re, hc, mul_zero, zero_mul, zero_add]; ring
  · rw [← b, kelvinBei, e, ← (Complex.hasSum_im h).tsum_eq]
    refine tsum_congr fun k => ?_
    rw [im_ofReal_mul, exp_ofReal_mul_I_im, hc, mul_zero, zero_mul, zero_add]; ring

/-! ### (ii) `ker_n` and `kei_n` -/

theorem abs_psiR_nat_le (k : ℕ) : |psiR (k + 1)| ≤ 2 * k ! := by
  have h : psiR (k + 1) = harmonic k - Real.eulerMascheroniConstant := by
    have h1 := digamma_nat_add_one k
    rw [show ((k : ℂ) + 1) = ((k + 1 : ℝ) : ℂ) by push_cast; rfl, digamma_ofReal] at h1
    exact_mod_cast h1
  have h1 := harmonic_nonneg' k
  have h2 := harmonic_le_factorial k
  have h3 := Real.one_half_lt_eulerMascheroniConstant
  have h4 := Real.eulerMascheroniConstant_lt_two_thirds
  have h5 : (1 : ℝ) ≤ k ! := by exact_mod_cast Nat.factorial_pos k
  rw [h, abs_le]; constructor <;> linarith

/-- The coefficients `(ψ(k+1) + ψ(n+k+1))/(k! (n+k)!)`. -/
noncomputable def kelvinPsiC (n k : ℕ) : ℝ := (psiR (k + 1) + psiR (n + k + 1)) / (k ! * (n + k) !)

theorem summable_kelvinPsiC (n : ℕ) (u : ℝ) : Summable fun k : ℕ => ‖kelvinPsiC n k * u ^ k‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    ((Real.summable_pow_div_factorial |u|).mul_left 4)
  have h1 := abs_psiR_nat_le k
  have h2 := abs_psiR_nat_le (n + k)
  push_cast at h2
  have f1 : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have f2 : (0 : ℝ) < (n + k) ! := by exact_mod_cast Nat.factorial_pos (n + k)
  have f3 : (k ! : ℝ) ≤ (n + k) ! := by exact_mod_cast Nat.factorial_le (Nat.le_add_left k n)
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, kelvinPsiC, abs_div, abs_of_pos (mul_pos f1 f2),
    mul_div_assoc', mul_comm (4 : ℝ), div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos f1 f2) f1]
  have h3 : |psiR (k + 1) + psiR (n + k + 1)| ≤ 4 * (n + k) ! := (abs_add_le _ _).trans (by linarith)
  calc _ ≤ 4 * (n + k) ! * |u| ^ k * k ! := by gcongr
    _ = _ := by ring

/-- 10.31.1 on the ray: `ker_n x + i kei_n x`, `x > 0`. -/
theorem kelvinK_nat_series (n : ℕ) {x : ℝ} (hx : 0 < x) : kelvinK n x =
    ((1 / 2 * (1 / 2 * x) ^ (-(n : ℝ)) : ℝ) : ℂ) * ∑ k ∈ range n,
        (((n - k - 1) ! / k ! * (1 / 4 * x ^ 2) ^ k : ℝ) : ℂ) * cexp ((-(3 / 4 * n * π + 1 / 2 * k * π) : ℝ) * I) -
      ((Real.log (1 / 2 * x) : ℝ) + ((1 / 4 * π : ℝ) : ℂ) * I) * kelvinJ n x +
      ((1 / 2 * (1 / 2 * x) ^ (n : ℝ) : ℝ) : ℂ) * ∑' k : ℕ,
        ((kelvinPsiC n k * (1 / 4 * x ^ 2) ^ k : ℝ) : ℂ) * cexp ((3 / 4 * n * π + 1 / 2 * k * π : ℝ) * I) := by
  have hz := slitPlane_ne_zero (ray_mem_slitPlane hx)
  have hx2 : 0 < 1 / 2 * x := by positivity
  have hp := Real.pi_pos
  have h := dlmf_10_31_1 n hz
  -- `½z = (½x)e^{πi/4}`
  have e0 : 1 / 2 * ((x : ℂ) * cexp (π / 4 * I)) = ((1 / 2 * x : ℝ) : ℂ) * cexp ((π / 4 : ℝ) * I) := by push_cast; ring
  have hpow (s : ℝ) : (1 / 2 * ((x : ℂ) * cexp (π / 4 * I))) ^ (s : ℂ) =
      (((1 / 2 * x) ^ s : ℝ) : ℂ) * cexp ((1 / 4 * s * π : ℝ) * I) := by
    rw [e0, Complex.ofReal_mul_cpow hx2.le, ofReal_cpow hx2.le, cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simp; linarith) (by simp; linarith)]
    congr 2; push_cast; ring
  have hlog : log (1 / 2 * ((x : ℂ) * cexp (π / 4 * I))) = (Real.log (1 / 2 * x) : ℝ) + ((1 / 4 * π : ℝ) : ℂ) * I := by
    rw [e0, log_ofReal_mul hx2 (Complex.exp_ne_zero _), Complex.log_exp (by simp; linarith) (by simp; linarith)]
    push_cast; ring
  have hsq : 1 / 4 * ((x : ℂ) * cexp (π / 4 * I)) ^ 2 = I * ((1 / 4 * x ^ 2 : ℝ) : ℂ) := by
    have : cexp (π / 4 * I) ^ 2 = I := by
      rw [sq, ← Complex.exp_add, show (π / 4 * I + π / 4 * I : ℂ) = π / 2 * I by ring, Complex.exp_pi_div_two_mul_I]
    rw [mul_pow, this]; push_cast; ring
  have hW : kelvinJ n x = cexp ((1 / 2 * n * π : ℝ) * I) * besselI n (x * cexp (π / 4 * I)) := by
    have := (dlmf_10_61_1 n hx.le).2.2.1
    rw [kelvinBer_add_bei] at this
    rw [this]; push_cast; ring_nf
  have hneg (k : ℕ) : (-I) ^ k = cexp ((-(1 / 2 * k * π) : ℝ) * I) := by
    rw [neg_pow, I_pow_eq_exp, show (-1 : ℂ) ^ k = cexp ((-(k * π) : ℝ) * I) by
      rw [ofReal_neg, neg_mul, Complex.exp_neg, ← inv_inv ((-1 : ℂ) ^ k), inv_inj, ← inv_pow, inv_neg_one,
        ← Complex.exp_pi_mul_I, ← Complex.exp_natCast_mul]
      congr 1; push_cast; ring, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hs (m : ℕ) : (-1 : ℂ) ^ m = cexp ((m * π : ℝ) * I) := by
    rw [← Complex.exp_pi_mul_I, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have p1 := hpow (-(n : ℝ))
  have p2 := hpow n
  rw [ofReal_neg, ofReal_natCast] at p1
  rw [ofReal_natCast] at p2
  rw [p1, p2, hlog, hsq] at h
  rw [kelvinK, ofReal_natCast, h, hW]
  have E : cexp (-(n * π * I / 2)) = cexp ((-(1 / 2 * n * π) : ℝ) * I) := by congr 1; push_cast; ring
  obtain ⟨T1, hT1⟩ : ∃ T1 : ℂ, T1 = ∑' k : ℕ, ((kelvinPsiC n k * (1 / 4 * x ^ 2) ^ k : ℝ) : ℂ) * cexp ((1 / 2 * k * π : ℝ) * I) :=
    ⟨_, rfl⟩
  -- the finite sum
  have f1 : ∑ k ∈ range n, ((n - k - 1) ! : ℂ) / k ! * (-(I * ((1 / 4 * x ^ 2 : ℝ) : ℂ))) ^ k =
      ∑ k ∈ range n, (((n - k - 1) ! / k ! * (1 / 4 * x ^ 2) ^ k : ℝ) : ℂ) * cexp ((-(1 / 2 * k * π) : ℝ) * I) :=
    sum_congr rfl fun k _ => by rw [← neg_mul, mul_pow, hneg]; push_cast; ring
  have f2 : ∑' k : ℕ, (digamma (k + 1) + digamma ((n + k : ℕ) + 1)) * (I * ((1 / 4 * x ^ 2 : ℝ) : ℂ)) ^ k /
      (k ! * (n + k) !) =
      T1 := by
    rw [hT1]
    refine tsum_congr fun k => ?_
    rw [show ((k : ℂ) + 1) = ((k + 1 : ℝ) : ℂ) by push_cast; rfl,
      show (((n + k : ℕ) : ℂ) + 1) = ((n + k + 1 : ℝ) : ℂ) by push_cast; rfl, digamma_ofReal, digamma_ofReal,
      mul_pow, I_pow_eq_exp, kelvinPsiC]
    push_cast; ring
  have g1 : ∑ k ∈ range n, (((n - k - 1) ! / k ! * (1 / 4 * x ^ 2) ^ k : ℝ) : ℂ) *
      cexp ((-(3 / 4 * n * π + 1 / 2 * k * π) : ℝ) * I) = cexp ((-(3 / 4 * n * π) : ℝ) * I) *
      ∑ k ∈ range n, (((n - k - 1) ! / k ! * (1 / 4 * x ^ 2) ^ k : ℝ) : ℂ) * cexp ((-(1 / 2 * k * π) : ℝ) * I) := by
    rw [mul_sum]; refine sum_congr rfl fun k _ => ?_
    rw [neg_add, ofReal_add, add_mul, Complex.exp_add]; ring
  have g2 : ∑' k : ℕ, ((kelvinPsiC n k * (1 / 4 * x ^ 2) ^ k : ℝ) : ℂ) *
      cexp ((3 / 4 * n * π + 1 / 2 * k * π : ℝ) * I) = cexp ((3 / 4 * n * π : ℝ) * I) *
      T1 := by
    rw [hT1, ← tsum_mul_left]; refine tsum_congr fun k => ?_
    rw [ofReal_add, add_mul, Complex.exp_add]; ring
  rw [f1, f2, g1, g2, E, pow_succ]
  have c1 : cexp ((-(1 / 2 * n * π) : ℝ) * I) * cexp ((1 / 4 * -(n : ℝ) * π : ℝ) * I) = cexp ((-(3 / 4 * n * π) : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have c2 : cexp ((-(1 / 2 * n * π) : ℝ) * I) * cexp ((n * π : ℝ) * I) = cexp ((1 / 2 * n * π : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have c3 : cexp ((1 / 2 * n * π : ℝ) * I) * cexp ((1 / 4 * (n : ℝ) * π : ℝ) * I) = cexp ((3 / 4 * n * π : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← c1, ← c3, ← c2, ofReal_mul (1 / 2) ((1 / 2 * x) ^ (-(n : ℝ))), ofReal_mul (1 / 2) ((1 / 2 * x) ^ (n : ℝ)),
    show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; rfl]
  have hsn := hs n
  set a3 := cexp ((n * π : ℝ) * I)
  linear_combination (cexp ((-(1 / 2 * n * π) : ℝ) * I) * (1 / 2 * (((1 / 2 * x) ^ (n : ℝ) : ℝ) : ℂ) *
    cexp ((1 / 4 * (n : ℝ) * π : ℝ) * I) * T1 -
      ((Real.log (1 / 2 * x) : ℝ) + ((1 / 4 * π : ℝ) : ℂ) * I) * besselI n (x * cexp (π / 4 * I)))) * hsn

/-- **DLMF 10.65.3**, `x > 0`. -/
theorem dlmf_10_65_3 (n : ℕ) {x : ℝ} (hx : 0 < x) : kelvinKer n x =
    1 / 2 * (1 / 2 * x) ^ (-(n : ℝ)) * ∑ k ∈ range n,
        ((n - k - 1) ! : ℝ) / k ! * Real.cos (3 / 4 * n * π + 1 / 2 * k * π) * (1 / 4 * x ^ 2) ^ k -
      Real.log (1 / 2 * x) * kelvinBer n x + 1 / 4 * π * kelvinBei n x +
      1 / 2 * (1 / 2 * x) ^ (n : ℝ) * ∑' k : ℕ, (psiR (k + 1) + psiR (n + k + 1)) / (k ! * (n + k) !) *
        Real.cos (3 / 4 * n * π + 1 / 2 * k * π) * (1 / 4 * x ^ 2) ^ k := by
  have hs : Summable fun k : ℕ => ((kelvinPsiC n k * (1 / 4 * x ^ 2) ^ k : ℝ) : ℂ) *
      cexp ((3 / 4 * n * π + 1 / 2 * k * π : ℝ) * I) :=
    .of_norm ((summable_kelvinPsiC n (1 / 4 * x ^ 2)).congr fun k => (norm_real _).symm.trans (by
      conv_rhs => rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]))
  rw [kelvinKer, kelvinK_nat_series n hx, add_re, sub_re, re_ofReal_mul, re_ofReal_mul, re_sum, Complex.re_tsum hs,
    add_mul, add_re, re_ofReal_mul, mul_assoc ((1 / 4 * π : ℝ) : ℂ) I, re_ofReal_mul, I_mul_re, ← kelvinBer, ← kelvinBei]
  have e1 : ∑ k ∈ range n, ((((n - k - 1) ! / k ! * (1 / 4 * x ^ 2) ^ k : ℝ) : ℂ) *
      cexp ((-(3 / 4 * n * π + 1 / 2 * k * π) : ℝ) * I)).re = ∑ k ∈ range n,
        ((n - k - 1) ! : ℝ) / k ! * Real.cos (3 / 4 * n * π + 1 / 2 * k * π) * (1 / 4 * x ^ 2) ^ k :=
    sum_congr rfl fun k _ => by rw [re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_neg]; ring
  have e2 : ∑' k : ℕ, (((kelvinPsiC n k * (1 / 4 * x ^ 2) ^ k : ℝ) : ℂ) *
      cexp ((3 / 4 * n * π + 1 / 2 * k * π : ℝ) * I)).re = ∑' k : ℕ, (psiR (k + 1) + psiR (n + k + 1)) / (k ! * (n + k) !) *
        Real.cos (3 / 4 * n * π + 1 / 2 * k * π) * (1 / 4 * x ^ 2) ^ k :=
    tsum_congr fun k => by rw [re_ofReal_mul, exp_ofReal_mul_I_re, kelvinPsiC]; ring
  rw [e1, e2]; ring

/-- **DLMF 10.65.4**, `x > 0`. -/
theorem dlmf_10_65_4 (n : ℕ) {x : ℝ} (hx : 0 < x) : kelvinKei n x =
    -(1 / 2) * (1 / 2 * x) ^ (-(n : ℝ)) * ∑ k ∈ range n,
        ((n - k - 1) ! : ℝ) / k ! * Real.sin (3 / 4 * n * π + 1 / 2 * k * π) * (1 / 4 * x ^ 2) ^ k -
      Real.log (1 / 2 * x) * kelvinBei n x - 1 / 4 * π * kelvinBer n x +
      1 / 2 * (1 / 2 * x) ^ (n : ℝ) * ∑' k : ℕ, (psiR (k + 1) + psiR (n + k + 1)) / (k ! * (n + k) !) *
        Real.sin (3 / 4 * n * π + 1 / 2 * k * π) * (1 / 4 * x ^ 2) ^ k := by
  have hs : Summable fun k : ℕ => ((kelvinPsiC n k * (1 / 4 * x ^ 2) ^ k : ℝ) : ℂ) *
      cexp ((3 / 4 * n * π + 1 / 2 * k * π : ℝ) * I) :=
    .of_norm ((summable_kelvinPsiC n (1 / 4 * x ^ 2)).congr fun k => (norm_real _).symm.trans (by
      conv_rhs => rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]))
  rw [kelvinKei, kelvinK_nat_series n hx, add_im, sub_im, im_ofReal_mul, im_ofReal_mul, im_sum, Complex.im_tsum hs,
    add_mul, add_im, im_ofReal_mul, mul_assoc ((1 / 4 * π : ℝ) : ℂ) I, im_ofReal_mul, I_mul_im, ← kelvinBer, ← kelvinBei]
  have e1 : ∑ k ∈ range n, ((((n - k - 1) ! / k ! * (1 / 4 * x ^ 2) ^ k : ℝ) : ℂ) *
      cexp ((-(3 / 4 * n * π + 1 / 2 * k * π) : ℝ) * I)).im = -∑ k ∈ range n,
        ((n - k - 1) ! : ℝ) / k ! * Real.sin (3 / 4 * n * π + 1 / 2 * k * π) * (1 / 4 * x ^ 2) ^ k := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun k _ => by rw [im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_neg]; ring
  have e2 : ∑' k : ℕ, (((kelvinPsiC n k * (1 / 4 * x ^ 2) ^ k : ℝ) : ℂ) *
      cexp ((3 / 4 * n * π + 1 / 2 * k * π : ℝ) * I)).im = ∑' k : ℕ, (psiR (k + 1) + psiR (n + k + 1)) / (k ! * (n + k) !) *
        Real.sin (3 / 4 * n * π + 1 / 2 * k * π) * (1 / 4 * x ^ 2) ^ k :=
    tsum_congr fun k => by rw [im_ofReal_mul, exp_ofReal_mul_I_im, kelvinPsiC]; ring
  rw [e1, e2]; ring

/-- **DLMF 10.65.5**, `x > 0`. -/
theorem dlmf_10_65_5 {x : ℝ} (hx : 0 < x) :
    kelvinKer 0 x = -Real.log (1 / 2 * x) * kelvinBer 0 x + 1 / 4 * π * kelvinBei 0 x +
      ∑' k : ℕ, (-1) ^ k * (psiR (2 * k + 1) / ((2 * k) ! : ℝ) ^ 2) * (1 / 4 * x ^ 2) ^ (2 * k) ∧
    kelvinKei 0 x = -Real.log (1 / 2 * x) * kelvinBei 0 x - 1 / 4 * π * kelvinBer 0 x +
      ∑' k : ℕ, (-1) ^ k * (psiR (2 * k + 2) / ((2 * k + 1) ! : ℝ) ^ 2) * (1 / 4 * x ^ 2) ^ (2 * k + 1) := by
  have a := dlmf_10_65_3 0 hx
  have b := dlmf_10_65_4 0 hx
  obtain ⟨c, d⟩ := tsum_cos_half_pi fun k => psiR (k + 1) / (k ! : ℝ) ^ 2 * (1 / 4 * x ^ 2) ^ k
  simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, range_zero, sum_empty, mul_zero, zero_mul, zero_sub, zero_add] at a b
  constructor
  · rw [a, show (∑' k : ℕ, (-1) ^ k * (psiR (2 * k + 1) / ((2 * k) ! : ℝ) ^ 2) * (1 / 4 * x ^ 2) ^ (2 * k)) =
      ∑' k : ℕ, (-1) ^ k * (psiR ((2 * k : ℕ) + 1) / ((2 * k) ! : ℝ) ^ 2 * (1 / 4 * x ^ 2) ^ (2 * k)) from
      tsum_congr fun k => by push_cast; ring, ← c, mul_one, ← tsum_mul_left]
    congr 1
    · ring
    · exact tsum_congr fun k => by ring
  · rw [b, show (∑' k : ℕ, (-1) ^ k * (psiR (2 * k + 2) / ((2 * k + 1) ! : ℝ) ^ 2) * (1 / 4 * x ^ 2) ^ (2 * k + 1)) =
      ∑' k : ℕ, (-1) ^ k * (psiR ((2 * k + 1 : ℕ) + 1) / ((2 * k + 1) ! : ℝ) ^ 2 * (1 / 4 * x ^ 2) ^ (2 * k + 1)) from
      tsum_congr fun k => by
        rw [show (((2 * k + 1 : ℕ) : ℝ) + 1) = 2 * k + 2 by push_cast; ring]; ring, ← d, mul_one, ← tsum_mul_left]
    congr 1
    · ring
    · exact tsum_congr fun k => by ring

/-! ### (iii) Cross-products and sums of squares -/

/-- `1/(Γ(ν+k+1)Γ(ν+2k+1)k!)`, the coefficients of 10.65.6. -/
noncomputable def kelvinPC (ν : ℝ) (k : ℕ) : ℝ :=
  1 / (Real.Gamma (ν + k + 1) * Real.Gamma (ν + 2 * k + 1)) / k !

theorem kelvinPC_ofReal (ν : ℝ) (k : ℕ) :
    (kelvinPC ν k : ℂ) = (Gamma (ν + k + 1))⁻¹ * (Gamma (ν + 2 * k + 1))⁻¹ / k ! := by
  rw [kelvinPC, show (ν : ℂ) + k + 1 = ((ν + k + 1 : ℝ) : ℂ) by push_cast; ring,
    show (ν : ℂ) + 2 * k + 1 = ((ν + 2 * k + 1 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    one_div, mul_inv]
  push_cast; rfl

/-- `S(iu)S(−iu) = ∑ (u²)^k/(k! Γ(ν+k+1)Γ(ν+2k+1))`, with absolute convergence. -/
theorem pseries_mul_conj (ν u : ℝ) : (Summable fun k : ℕ => ‖kelvinPC ν k * u ^ (2 * k)‖) ∧
    pseries (besselIC ν) (I * u) * pseries (besselIC ν) (-(I * u)) = ((∑' k : ℕ, kelvinPC ν k * u ^ (2 * k) : ℝ) : ℂ) := by
  have hn (z : ℂ) : Summable fun k => ‖besselIC ν k * z ^ k‖ := by
    simpa [norm_mul, norm_pow] using besselIC_entire ν ‖z‖ (norm_nonneg z)
  have e (n : ℕ) : ∑ p ∈ antidiagonal n, besselIC ν p.1 * (I * u) ^ p.1 * (besselIC ν p.2 * (-(I * u)) ^ p.2) =
      altConv ν (fun _ _ => 1) n * (I * u) ^ n := by
    rw [altConv, sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [← mem_antidiagonal.1 hp, pow_add, neg_pow]; ring
  have hi : Function.Injective fun k : ℕ => 2 * k := fun a b h => by simpa using h
  have t (k : ℕ) : altConv ν (fun _ _ => 1) (2 * k) * (I * u) ^ (2 * k) = ((kelvinPC ν k * u ^ (2 * k) : ℝ) : ℂ) := by
    rw [altConv_even, mul_pow, pow_mul I, I_sq, ofReal_mul, kelvinPC_ofReal]
    have : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    push_cast
    linear_combination (Gamma (ν + k + 1))⁻¹ * (Gamma (ν + 2 * k + 1))⁻¹ / k ! * (u : ℂ) ^ (2 * k) * this
  constructor
  · have h := (summable_norm_sum_mul_antidiagonal_of_summable_norm (hn (I * u)) (hn (-(I * u)))).comp_injective hi
    refine h.congr fun k => ?_
    rw [Function.comp_apply, e, t, norm_real]
  · rw [pseries, pseries, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hn _) (hn _), ofReal_tsum]
    simp only [e]
    rw [← hi.tsum_eq]
    · exact tsum_congr t
    · intro n hk
      by_contra hne
      refine hk ?_
      have ho : Odd n := by
        rw [← Nat.not_even_iff_odd]; exact fun ⟨m, hm⟩ => hne ⟨m, by dsimp only; omega⟩
      dsimp only
      rw [altConv_odd _ ho, zero_mul]

/-- **DLMF 10.65.6**, `x ≥ 0`, real `ν`. -/
theorem dlmf_10_65_6 (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) : kelvinBer ν x ^ 2 + kelvinBei ν x ^ 2 = (1 / 2 * x) ^ (2 * ν) *
    ∑' k : ℕ, 1 / (Real.Gamma (ν + k + 1) * Real.Gamma (ν + 2 * k + 1)) * ((1 / 4 * x ^ 2) ^ (2 * k) / k !) := by
  have h := kelvinJ_eq_pseries ν (Or.inl hx)
  set u : ℝ := 1 / 4 * x ^ 2
  have hc : starRingEnd ℂ (pseries (besselIC ν) (I * u)) = pseries (besselIC ν) (-(I * u)) := by
    rw [pseries, conj_tsum, pseries]
    refine tsum_congr fun k => ?_
    rw [map_mul, map_pow, map_mul, conj_I, conj_ofReal, ← kelvinC_ofReal, conj_ofReal, neg_mul]
  have h1 : ((kelvinBer ν x ^ 2 + kelvinBei ν x ^ 2 : ℝ) : ℂ) = kelvinJ ν x * starRingEnd ℂ (kelvinJ ν x) := by
    rw [mul_conj, normSq_apply, kelvinBer, kelvinBei, sq, sq]
  have h2 : cexp ((3 / 4 * ν * π : ℝ) * I) * starRingEnd ℂ (cexp ((3 / 4 * ν * π : ℝ) * I)) = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]; norm_num
  have h3 : ((1 / 2 * x) ^ (2 * ν) : ℝ) = (1 / 2 * x) ^ ν * (1 / 2 * x) ^ ν := by
    rw [show 2 * ν = ν * 2 by ring, Real.rpow_mul (by positivity), Real.rpow_two, sq]
  apply ofReal_injective
  rw [h1, h, map_mul, map_mul, conj_ofReal, hc, h3, ofReal_mul ((1 / 2 * x) ^ ν * (1 / 2 * x) ^ ν), ofReal_mul ((1 / 2 * x) ^ ν)]
  have h4 := (pseries_mul_conj ν u).2
  have h5 : ∑' k : ℕ, 1 / (Real.Gamma (ν + k + 1) * Real.Gamma (ν + 2 * k + 1)) * (u ^ (2 * k) / k !) =
      ∑' k : ℕ, kelvinPC ν k * u ^ (2 * k) := tsum_congr fun k => by rw [kelvinPC]; ring
  rw [h5, ← h4]
  linear_combination ((((1 / 2 * x) ^ ν : ℝ) : ℂ) ^ 2 * pseries (besselIC ν) (I * u) * pseries (besselIC ν) (-(I * u))) * h2

/-! #### Manipulation of the series -/

theorem summable_kelvinPC (ν : ℝ) {v : ℝ} (hv : 0 ≤ v) : Summable (fun k : ℕ => kelvinPC ν k * v ^ k) ∧
    Summable fun k : ℕ => (k : ℝ) * kelvinPC ν k * v ^ k := by
  have h (w : ℝ) (hw : 0 ≤ w) : Summable fun k : ℕ => ‖kelvinPC ν k * w ^ k‖ :=
    (pseries_mul_conj ν √w).1.congr fun k => by rw [pow_mul, Real.sq_sqrt hw]
  refine ⟨(h v hv).of_norm, Summable.of_norm_bounded (h (2 * v) (by positivity)) fun k => ?_⟩
  have h2 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
  rw [mul_assoc, norm_mul, norm_mul, norm_mul, mul_pow, norm_mul, Real.norm_natCast, norm_pow (2 : ℝ), Real.norm_two]
  calc _ ≤ 2 ^ k * (‖kelvinPC ν k‖ * ‖v ^ k‖) := by gcongr
    _ = _ := by ring

theorem inv_Gamma_real_eq (s : ℝ) : (Real.Gamma s)⁻¹ = s * (Real.Gamma (s + 1))⁻¹ := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [Real.Gamma_zero]
  · rw [Real.Gamma_add_one hs, mul_inv, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

/-- `v ∑ a_k v^k` as a series in which the term `k` is `k b_k`. -/
theorem tsum_shift_mul {a b : ℕ → ℝ} {v : ℝ} (h : ∀ k : ℕ, a k = (k + 1) * b (k + 1))
    (hs : Summable fun k : ℕ => (k : ℝ) * b k * v ^ k) : v * ∑' k : ℕ, a k * v ^ k = ∑' k : ℕ, (k : ℝ) * b k * v ^ k := by
  rw [hs.tsum_eq_zero_add, ← tsum_mul_left, Nat.cast_zero, zero_mul, zero_mul, zero_add]
  refine tsum_congr fun k => ?_
  rw [h, pow_succ]; push_cast; ring

/-- `P(v) = ∑ v^k/(k! Γ(ν+k+1)Γ(ν+2k+1))` and `vP′(v)`. -/
theorem hasDerivAt_kelvinP (ν : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun v => ∑' k : ℕ, kelvinPC ν k * v ^ k) (v⁻¹ * ∑' k : ℕ, (k : ℝ) * kelvinPC ν k * v ^ k) v := by
  have ha : IsEntireCoeff fun k => (kelvinPC ν k : ℂ) := fun R hR =>
    ((pseries_mul_conj ν √R).1).congr fun k => by
      rw [pow_mul, Real.sq_sqrt hR, norm_mul, norm_real, norm_pow, Real.norm_of_nonneg hR]
  have h := (ha.hasDerivAt (v : ℂ)).real_of_complex
  have e1 : (fun x : ℝ => (pseries (fun k => (kelvinPC ν k : ℂ)) x).re) = fun v => ∑' k : ℕ, kelvinPC ν k * v ^ k :=
    funext fun x => by
      rw [pseries, show (∑' k : ℕ, (kelvinPC ν k : ℂ) * (x : ℂ) ^ k) = ((∑' k : ℕ, kelvinPC ν k * x ^ k : ℝ) : ℂ) by
        push_cast; rfl, ofReal_re]
  have e2 : (pseries (pshift fun k => (kelvinPC ν k : ℂ)) v).re = v⁻¹ * ∑' k : ℕ, (k : ℝ) * kelvinPC ν k * v ^ k := by
    rw [← tsum_shift_mul (a := fun k : ℕ => ((k : ℝ) + 1) * kelvinPC ν (k + 1)) (fun _ => rfl) (summable_kelvinPC ν hv.le).2,
      inv_mul_cancel_left₀ hv.ne', pseries,
      show (∑' k : ℕ, pshift (fun k => (kelvinPC ν k : ℂ)) k * (v : ℂ) ^ k) =
        ((∑' k : ℕ, ((k : ℝ) + 1) * kelvinPC ν (k + 1) * v ^ k : ℝ) : ℂ) by simp only [pshift]; push_cast; rfl, ofReal_re]
  rw [e1, e2] at h
  exact h

/-- `p_ν = (½x)^{2ν}P(v)`, `v = (½x)⁴`, for `x ≥ 0`. -/
theorem kelvinCrossP_eq (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) : kelvinCrossP kelvinBer kelvinBei ν x =
    (1 / 2 * x) ^ (2 * ν) * ∑' k : ℕ, kelvinPC ν k * ((1 / 2 * x) ^ 4) ^ k := by
  rw [kelvinCrossP, dlmf_10_65_6 ν hx]
  congr 1
  refine tsum_congr fun k => ?_
  rw [kelvinPC, pow_mul, show (1 / 4 * x ^ 2) ^ 2 = (1 / 2 * x) ^ 4 by ring]; ring

/-- `x r_ν = (½x)^{2ν} ∑ (ν+2k) v^k/(k! Γ(ν+k+1)Γ(ν+2k+1))`. -/
theorem kelvinCrossR_eq (ν : ℝ) {x : ℝ} (hx : 0 < x) : x * kelvinCrossR kelvinBer kelvinBei ν x =
    (1 / 2 * x) ^ (2 * ν) * ∑' k : ℕ, (ν + 2 * k) * kelvinPC ν k * ((1 / 2 * x) ^ 4) ^ k := by
  have hv : 0 < (1 / 2 * x) ^ 4 := by positivity
  have hx2 : 0 < 1 / 2 * x := by positivity
  obtain ⟨-, -, d1, d2⟩ := kelvinPairs_rel (p := (kelvinBer, kelvinBei)) (.inl rfl) ν hx
  dsimp only at d1 d2
  have h1 : HasDerivAt (fun y => kelvinCrossP kelvinBer kelvinBei ν y) (2 * kelvinCrossR kelvinBer kelvinBei ν x) x := by
    refine ((d1.fun_pow 2).add (d2.fun_pow 2)).congr_deriv ?_
    rw [kelvinCrossR, d1.deriv, d2.deriv]; push_cast; ring
  have hl : HasDerivAt (fun y : ℝ => 1 / 2 * y) (1 / 2) x :=
    ((hasDerivAt_id x).const_mul (1 / 2)).congr_deriv (mul_one _)
  have h2 := (hl.rpow_const (p := 2 * ν) (Or.inl hx2.ne')).mul ((hasDerivAt_kelvinP ν hv).comp x (hl.fun_pow 4))
  have h3 := h1.unique (h2.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds hx] with y hy using kelvinCrossP_eq ν hy.le))
  obtain ⟨s1, s2⟩ := summable_kelvinPC ν hv.le
  have h4 : ∑' k : ℕ, (ν + 2 * k) * kelvinPC ν k * ((1 / 2 * x) ^ 4) ^ k =
      ν * ∑' k : ℕ, kelvinPC ν k * ((1 / 2 * x) ^ 4) ^ k + 2 * ∑' k : ℕ, (k : ℝ) * kelvinPC ν k * ((1 / 2 * x) ^ 4) ^ k := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (s1.mul_left ν).tsum_add (s2.mul_left 2)]
    exact tsum_congr fun k => by ring
  rw [h4]
  have h5 : (1 / 2 * x) ^ (2 * ν - 1) = (1 / 2 * x) ^ (2 * ν) / (1 / 2 * x) := Real.rpow_sub_one hx2.ne' _
  rw [h5] at h3
  simp only [Function.comp_apply] at h3
  have h6 : kelvinCrossR kelvinBer kelvinBei ν x = 1 / 2 * (2 * kelvinCrossR kelvinBer kelvinBei ν x) := by ring
  rw [h6, h3]
  field_simp
  push_cast
  ring

/-- The powers of `½x` in 10.65.7–9. -/
theorem half_rpow_facts (ν : ℝ) {y : ℝ} (hy : 0 < y) :
    y ^ (2 * ν + 1) = y ^ (2 * ν) * y ∧ y ^ (2 * ν - 1) = y ^ (2 * ν) / y ∧ y ^ (2 * ν - 2) = y ^ (2 * ν) / y ^ 2 ∧
    y ^ (2 * (ν + 1)) = y ^ (2 * ν) * y ^ 2 ∧ y ^ (2 * (ν - 1)) = y ^ (2 * ν) / y ^ 2 := by
  have a := Real.rpow_add_natCast hy.ne' (2 * ν) 2
  have b := Real.rpow_sub_natCast hy.ne' (2 * ν) 2
  push_cast at a b
  refine ⟨Real.rpow_add_one hy.ne' _, Real.rpow_sub_one hy.ne' _, b, ?_, ?_⟩
  · rw [← a]; congr 1; ring
  · rw [← b]; congr 1; ring

/-- **DLMF 10.65.8**, `x > 0`, real `ν`. -/
theorem dlmf_10_65_8 (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    kelvinBer ν x * deriv (kelvinBer ν) x + kelvinBei ν x * deriv (kelvinBei ν) x =
      1 / 2 * (1 / 2 * x) ^ (2 * ν - 1) *
        ∑' k : ℕ, 1 / (Real.Gamma (ν + k + 1) * Real.Gamma (ν + 2 * k)) * ((1 / 4 * x ^ 2) ^ (2 * k) / k !) := by
  have hx2 : 0 < 1 / 2 * x := by positivity
  have h := kelvinCrossR_eq ν hx
  have e : ∑' k : ℕ, 1 / (Real.Gamma (ν + k + 1) * Real.Gamma (ν + 2 * k)) * ((1 / 4 * x ^ 2) ^ (2 * k) / k !) =
      ∑' k : ℕ, (ν + 2 * k) * kelvinPC ν k * ((1 / 2 * x) ^ 4) ^ k := tsum_congr fun k => by
    rw [kelvinPC, one_div, mul_inv, inv_Gamma_real_eq (ν + 2 * k), pow_mul,
      show (1 / 4 * x ^ 2) ^ 2 = (1 / 2 * x) ^ 4 by ring]
    ring
  rw [e, (half_rpow_facts ν hx2).2.1]
  change kelvinCrossR kelvinBer kelvinBei ν x = _
  rw [eq_div_of_mul_eq hx.ne' ((mul_comm _ _).trans h)]
  field_simp

/-- **DLMF 10.65.7**, `x > 0`, real `ν`. -/
theorem dlmf_10_65_7 (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    kelvinBer ν x * deriv (kelvinBei ν) x - deriv (kelvinBer ν) x * kelvinBei ν x =
      (1 / 2 * x) ^ (2 * ν + 1) *
        ∑' k : ℕ, 1 / (Real.Gamma (ν + k + 1) * Real.Gamma (ν + 2 * k + 2)) * ((1 / 4 * x ^ 2) ^ (2 * k) / k !) := by
  have hx2 : 0 < 1 / 2 * x := by positivity
  have hv : 0 ≤ (1 / 2 * x) ^ 4 := by positivity
  change kelvinCrossQ kelvinBer kelvinBei ν x = _
  have h := (dlmf_10_63_6 (f := kelvinBer) (g := kelvinBei) (.inl rfl) ν hx).2.2.2.1
  have hP := kelvinCrossP_eq (ν + 1) hx.le
  have hR := kelvinCrossR_eq (ν + 1) hx
  obtain ⟨s1, s2⟩ := summable_kelvinPC (ν + 1) hv
  have s3 : Summable fun k : ℕ => (ν + 1 + 2 * k) * kelvinPC (ν + 1) k * ((1 / 2 * x) ^ 4) ^ k :=
    ((s1.mul_left (ν + 1)).add (s2.mul_left 2)).congr fun k => by ring
  have e : 2 * ∑' k : ℕ, 1 / (Real.Gamma (ν + k + 1) * Real.Gamma (ν + 2 * k + 2)) * ((1 / 4 * x ^ 2) ^ (2 * k) / k !) =
      (∑' k : ℕ, (ν + 1 + 2 * k) * kelvinPC (ν + 1) k * ((1 / 2 * x) ^ 4) ^ k) +
        (ν + 1) * ∑' k : ℕ, kelvinPC (ν + 1) k * ((1 / 2 * x) ^ 4) ^ k := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← s3.tsum_add (s1.mul_left (ν + 1))]
    refine tsum_congr fun k => ?_
    rw [kelvinPC, one_div, mul_inv, inv_Gamma_real_eq (ν + k + 1), pow_mul,
      show (1 / 4 * x ^ 2) ^ 2 = (1 / 2 * x) ^ 4 by ring, show ν + 1 + k + 1 = ν + k + 1 + 1 by ring,
      show ν + 1 + 2 * k + 1 = ν + 2 * k + 2 by ring]
    ring
  have h2 : x * kelvinCrossQ kelvinBer kelvinBei ν x = x * kelvinCrossR kelvinBer kelvinBei (ν + 1) x +
      (ν + 1) * kelvinCrossP kelvinBer kelvinBei (ν + 1) x := by rw [h]; field_simp; ring
  rw [hP, hR, (half_rpow_facts ν hx2).2.2.2.1] at h2
  rw [(half_rpow_facts ν hx2).1]
  refine mul_left_cancel₀ hx.ne' (h2.trans ?_)
  linear_combination -((1 / 2 * x) ^ (2 * ν) * (1 / 2 * x) ^ 2) * e

/-- **DLMF 10.65.9**, `x > 0`, real `ν`. -/
theorem dlmf_10_65_9 (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (kelvinBer ν) x ^ 2 + deriv (kelvinBei ν) x ^ 2 = (1 / 2 * x) ^ (2 * ν - 2) *
      ∑' k : ℕ, (2 * k ^ 2 + 2 * ν * k + 1 / 4 * ν ^ 2) / (Real.Gamma (ν + k + 1) * Real.Gamma (ν + 2 * k + 1)) *
        ((1 / 4 * x ^ 2) ^ (2 * k) / k !) := by
  have hx2 : 0 < 1 / 2 * x := by positivity
  have hv : 0 ≤ (1 / 2 * x) ^ 4 := by positivity
  change kelvinCrossS kelvinBer kelvinBei ν x = _
  have h := (dlmf_10_63_6 (f := kelvinBer) (g := kelvinBei) (.inl rfl) ν hx).2.2.2.2
  rw [kelvinCrossP_eq (ν + 1) hx.le, kelvinCrossP_eq (ν - 1) hx.le, kelvinCrossP_eq ν hx.le] at h
  obtain ⟨-, -, r2, r3, r4⟩ := half_rpow_facts ν hx2
  rw [r3, r4] at h
  rw [r2, h]
  obtain ⟨s0, -⟩ := summable_kelvinPC ν hv
  obtain ⟨sm, -⟩ := summable_kelvinPC (ν - 1) hv
  obtain ⟨sp, -⟩ := summable_kelvinPC (ν + 1) hv
  -- the coefficients of `v p_{ν+1}` and `p_{ν−1}` in terms of those of `p_ν`
  have cm (k : ℕ) : kelvinPC (ν - 1) k = (ν + k) * (ν + 2 * k) * kelvinPC ν k := by
    rw [kelvinPC, kelvinPC, one_div, mul_inv, show ν - 1 + k + 1 = ν + k by ring,
      show ν - 1 + 2 * k + 1 = ν + 2 * k by ring, inv_Gamma_real_eq (ν + k), inv_Gamma_real_eq (ν + 2 * k)]
    ring
  have cp (k : ℕ) : kelvinPC (ν + 1) k = (k + 1) * ((ν + 2 * (k + 1 : ℕ)) * kelvinPC ν (k + 1)) := by
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hf : (k ! : ℝ) ≠ 0 := by positivity
    rw [kelvinPC, kelvinPC, one_div, mul_inv, one_div, mul_inv, Nat.factorial_succ]
    push_cast
    rw [show ν + 1 + k + 1 = ν + (k + 1) + 1 by ring, show ν + 1 + 2 * k + 1 = ν + 2 * (k + 1) by ring,
      inv_Gamma_real_eq (ν + 2 * (k + 1))]
    field_simp
  have sk : Summable fun k : ℕ => (k : ℝ) * ((ν + 2 * k) * kelvinPC ν k) * ((1 / 2 * x) ^ 4) ^ k := by
    rw [← summable_nat_add_iff 1]
    refine (sp.mul_left ((1 / 2 * x) ^ 4)).congr fun k => ?_
    rw [cp, pow_succ ((1 / 2 * x) ^ 4)]; push_cast; ring
  have hp := tsum_shift_mul (v := (1 / 2 * x) ^ 4) cp sk
  have e : ∑' k : ℕ, (2 * k ^ 2 + 2 * ν * k + 1 / 4 * ν ^ 2) / (Real.Gamma (ν + k + 1) * Real.Gamma (ν + 2 * k + 1)) *
        ((1 / 4 * x ^ 2) ^ (2 * k) / k !) =
      1 / 2 * ∑' k : ℕ, (k : ℝ) * ((ν + 2 * k) * kelvinPC ν k) * ((1 / 2 * x) ^ 4) ^ k +
        1 / 2 * ∑' k : ℕ, kelvinPC (ν - 1) k * ((1 / 2 * x) ^ 4) ^ k -
        ν ^ 2 / 4 * ∑' k : ℕ, kelvinPC ν k * ((1 / 2 * x) ^ 4) ^ k := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← (sk.mul_left _).tsum_add (sm.mul_left _),
      ← ((sk.mul_left _).add (sm.mul_left _)).tsum_sub (s0.mul_left _)]
    refine tsum_congr fun k => ?_
    rw [cm, kelvinPC, pow_mul, show (1 / 4 * x ^ 2) ^ 2 = (1 / 2 * x) ^ 4 by ring]
    ring
  rw [e, ← hp]
  field_simp
  ring

end Azurite.DLMF
