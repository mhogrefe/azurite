/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section17Hyp
public import Azurite.Texts.DLMF.Chapter1.Section12

@[expose] public section

/-!
# DLMF §8.17(v): the continued fraction 8.17.22

By 8.17.8, `I_x(a, b) = P · F(a + b, 1; a + 1; x)`, `P = x^a(1 − x)^b/(a B(a, b))`, and 8.17.22 is
Gauss's continued fraction for `F(a + b, 1; a + 1; x) = g₁/g₀` with
`gₙ = F(a + b + ⌊n/2⌋, ⌈n/2⌉; a + n; x)` (`cfG`).

* `hypCoef_contig_i`, `hypCoef_contig_ii`: Gauss's two contiguous relations, coefficientwise;
  they give `gₙ = g_{n+1} + d_{n+1} g_{n+2}` (`cfG_rec`).
* For `0 ≤ x < 1` all `gₙ ≥ 1`. Coefficientwise comparison gives `g_{n+1} ≤ Rₙ gₙ` with `Rₙ → 2`
  (`cfG_odd_le`, `cfG_even_le`), and `dₙ → −x/4` (`eventually_ibD`). So the exact tails
  `τₙ = dₙ g_{n+1}/gₙ` eventually lie in `[−(1 − s), 0]`, `s = 1/4 + (1 + x)/8`, where the tail
  maps `u ↦ d/(1 + u)` contract by `δ/s² < 1` (`rtailw_contract`).
* **`dlmf_8_17_22`** (`a, b > 0`, `0 ≤ x < 1`), **`dlmf_8_17_23`** (the `dₙ`).
* **`dlmf_8_17_23_order_fails`**: the claimed ordering of the convergents is false (ERRATUM).
-/

open Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Hypergeometric coefficients over `ℝ` -/

/-- The coefficient `(α)ₖ(β)ₖ/((γ)ₖ k!)` of `F(α, β; γ; x)`. -/
noncomputable def hypCoef (α β γ : ℝ) (k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval α * (ascPochhammer ℝ k).eval β / ((ascPochhammer ℝ k).eval γ * k !)

theorem poch_succ_left (p : ℝ) (j : ℕ) :
    (ascPochhammer ℝ (j + 1)).eval p = p * (ascPochhammer ℝ j).eval (p + 1) := by
  rw [ascPochhammer_succ_left]; simp [Polynomial.eval_comp]

theorem poch_succ_right (p : ℝ) (j : ℕ) :
    (ascPochhammer ℝ (j + 1)).eval p = (ascPochhammer ℝ j).eval p * (p + j) :=
  ascPochhammer_succ_eval j p

theorem poch_pos {p : ℝ} (hp : 0 < p) (j : ℕ) : 0 < (ascPochhammer ℝ j).eval p := by
  induction j with
  | zero => simp
  | succ j ih => rw [poch_succ_right]; exact mul_pos ih (by positivity)

theorem poch_nonneg {p : ℝ} (hp : 0 ≤ p) (j : ℕ) : 0 ≤ (ascPochhammer ℝ j).eval p := by
  induction j with
  | zero => simp
  | succ j ih => rw [poch_succ_right]; exact mul_nonneg ih (by positivity)

/-- `(p + 1)_j = p (p + 1)_j... `: the shift `(p)_j (p + j) = p (p + 1)_j`. -/
theorem poch_shift (p : ℝ) (j : ℕ) :
    (ascPochhammer ℝ j).eval p * (p + j) = p * (ascPochhammer ℝ j).eval (p + 1) := by
  rw [← poch_succ_right, poch_succ_left]

theorem hypCoef_zero (α β γ : ℝ) : hypCoef α β γ 0 = 1 := by simp [hypCoef]

theorem hypCoef_succ (α β γ : ℝ) (hγ : 0 < γ) (k : ℕ) :
    hypCoef α β γ (k + 1) = hypCoef α β γ k * ((α + k) * (β + k) / ((γ + k) * (k + 1))) := by
  have h1 := (poch_pos hγ k).ne'
  have h2 : (γ + k) ≠ 0 := by positivity
  have h3 : (k ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [hypCoef, hypCoef, poch_succ_right, poch_succ_right, poch_succ_right, Nat.factorial_succ]
  push_cast
  field_simp

theorem hypCoef_nonneg {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 < γ) (k : ℕ) :
    0 ≤ hypCoef α β γ k :=
  div_nonneg (mul_nonneg (poch_nonneg hα k) (poch_nonneg hβ k))
    (mul_nonneg (poch_pos hγ k).le (by positivity))

/-- Gauss's contiguous relation (i), coefficientwise:
`F(α, β; γ) − F(α, β + 1; γ + 1) = −(α(γ − β)/(γ(γ + 1))) x F(α + 1, β + 1; γ + 2)`. -/
theorem hypCoef_contig_i (α β : ℝ) {γ : ℝ} (hγ : 0 < γ) (j : ℕ) :
    hypCoef α β γ (j + 1) - hypCoef α (β + 1) (γ + 1) (j + 1) =
      -(α * (γ - β) / (γ * (γ + 1))) * hypCoef (α + 1) (β + 1) (γ + 2) j := by
  have hC2 := (poch_pos (by linarith : 0 < γ + 2) j).ne'
  have h1j : (γ + 1 + j) ≠ 0 := by positivity
  have hC1 : (ascPochhammer ℝ j).eval (γ + 1) =
      (γ + 1) * (ascPochhammer ℝ j).eval (γ + 2) / (γ + 1 + j) := by
    rw [eq_div_iff h1j, poch_shift, show γ + 1 + 1 = γ + 2 by ring]
  have hj : (j ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have h0 : γ ≠ 0 := hγ.ne'
  have h1 : γ + 1 ≠ 0 := by linarith
  simp only [hypCoef]
  rw [poch_succ_left α, poch_succ_left β, poch_succ_right (β + 1), poch_succ_left γ,
    poch_succ_left (γ + 1), show γ + 1 + 1 = γ + 2 by ring, hC1, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- Gauss's contiguous relation (ii), coefficientwise:
`F(α, β + 1; γ + 1) − F(α + 1, β + 1; γ + 2) =
−((β + 1)(γ − α + 1)/((γ + 1)(γ + 2))) x F(α + 1, β + 2; γ + 3)`. -/
theorem hypCoef_contig_ii (α β : ℝ) {γ : ℝ} (hγ : 0 < γ) (j : ℕ) :
    hypCoef α (β + 1) (γ + 1) (j + 1) - hypCoef (α + 1) (β + 1) (γ + 2) (j + 1) =
      -((β + 1) * (γ - α + 1) / ((γ + 1) * (γ + 2))) * hypCoef (α + 1) (β + 2) (γ + 3) j := by
  have hC3 := (poch_pos (by linarith : 0 < γ + 3) j).ne'
  have h2j : (γ + 2 + j) ≠ 0 := by positivity
  have hC2 : (ascPochhammer ℝ j).eval (γ + 2) =
      (γ + 2) * (ascPochhammer ℝ j).eval (γ + 3) / (γ + 2 + j) := by
    rw [eq_div_iff h2j, poch_shift, show γ + 2 + 1 = γ + 3 by ring]
  have hj : (j ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have h1 : γ + 1 ≠ 0 := by linarith
  have h2 : γ + 2 ≠ 0 := by linarith
  simp only [hypCoef]
  rw [poch_succ_left α, poch_succ_right (α + 1), poch_succ_left (β + 1),
    poch_succ_left (γ + 1), poch_succ_left (γ + 2), show β + 1 + 1 = β + 2 by ring,
    show γ + 1 + 1 = γ + 2 by ring, show γ + 2 + 1 = γ + 3 by ring, hC2, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- `F(α, β + 1; γ + 1)`'s coefficient is at most `γ/β` times `F(α, β; γ)`'s (`0 < β ≤ γ`). -/
theorem hypCoef_shift_b_le {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hβγ : β ≤ γ) (k : ℕ) :
    hypCoef α (β + 1) (γ + 1) k ≤ γ / β * hypCoef α β γ k := by
  have hγ : 0 < γ := lt_of_lt_of_le hβ hβγ
  have hPb := poch_shift β k
  have hPg := poch_shift γ k
  have hg0 := poch_pos hγ k
  have hb0 := poch_pos hβ k
  have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have hPg1 : (ascPochhammer ℝ k).eval (γ + 1) = (ascPochhammer ℝ k).eval γ * (γ + k) / γ := by
    rw [eq_div_iff hγ.ne']; linarith
  have hPb1 : (ascPochhammer ℝ k).eval (β + 1) = (ascPochhammer ℝ k).eval β * (β + k) / β := by
    rw [eq_div_iff hβ.ne']; linarith
  have hc := hypCoef_nonneg hα hβ.le hγ k
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [show hypCoef α (β + 1) (γ + 1) k = hypCoef α β γ k * ((β + k) * γ / (β * (γ + k))) by
    simp only [hypCoef]; rw [hPg1, hPb1]; field_simp]
  rw [mul_comm (γ / β)]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [div_le_div_iff₀ (by positivity) hβ]
  nlinarith [mul_nonneg (mul_nonneg hγ.le hβ.le) (sub_nonneg.2 hβγ)]

/-- `F(α + 1, β; γ + 1)`'s coefficient is at most `γ/α` times `F(α, β; γ)`'s (`0 < α ≤ γ`). -/
theorem hypCoef_shift_a_le {α β γ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hαγ : α ≤ γ) (k : ℕ) :
    hypCoef (α + 1) β (γ + 1) k ≤ γ / α * hypCoef α β γ k := by
  have h := hypCoef_shift_b_le (α := β) (β := α) (γ := γ) hβ hα hαγ k
  simpa [hypCoef, mul_comm] using h

/-! ### The contiguous sequence `gₙ = F(a + b + ⌊n/2⌋, ⌈n/2⌉; a + n; x)` -/

section Seq

variable (a b x : ℝ)

/-- The parameters of `gₙ`. -/
noncomputable def cfAl (n : ℕ) : ℝ := a + b + ((n / 2 : ℕ) : ℝ)
noncomputable def cfBe (n : ℕ) : ℝ := (((n + 1) / 2 : ℕ) : ℝ)
noncomputable def cfGa (n : ℕ) : ℝ := a + n

/-- `gₙ = F(a + b + ⌊n/2⌋, ⌈n/2⌉; a + n; x)`. -/
noncomputable def cfG (n : ℕ) : ℝ := ∑' k, hypCoef (cfAl a b n) (cfBe n) (cfGa a n) k * x ^ k

/-- DLMF 8.17.23 without the factor `x`: `d_n = −k_n x`. -/
noncomputable def ibK (n : ℕ) : ℝ :=
  if n % 2 = 0 then -(((n / 2 : ℕ) : ℝ) * (b - (n / 2 : ℕ))) / ((a + n - 1) * (a + n))
  else (a + (n / 2 : ℕ)) * (a + b + (n / 2 : ℕ)) / ((a + n - 1) * (a + n))

/-- **DLMF 8.17.23**: `d_{2m} = m(b − m)x/((a + 2m − 1)(a + 2m))`,
`d_{2m+1} = −(a + m)(a + b + m)x/((a + 2m)(a + 2m + 1))`. -/
noncomputable def ibD (n : ℕ) : ℝ := -(ibK a b n * x)

theorem ibD_even (m : ℕ) :
    ibD a b x (2 * m) = m * (b - m) * x / ((a + 2 * m - 1) * (a + 2 * m)) := by
  simp only [ibD, ibK, show 2 * m % 2 = 0 by omega, show 2 * m / 2 = m by omega, ↓reduceIte]
  push_cast; ring

theorem ibD_odd (m : ℕ) :
    ibD a b x (2 * m + 1) = -((a + m) * (a + b + m) * x / ((a + 2 * m) * (a + 2 * m + 1))) := by
  simp only [ibD, ibK, show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega,
    one_ne_zero, ↓reduceIte]
  push_cast; ring

variable {a b}

theorem cfG_coef_contig (ha : 0 < a) (n j : ℕ) :
    hypCoef (cfAl a b n) (cfBe n) (cfGa a n) (j + 1) -
        hypCoef (cfAl a b (n + 1)) (cfBe (n + 1)) (cfGa a (n + 1)) (j + 1) =
      -ibK a b (n + 1) * hypCoef (cfAl a b (n + 2)) (cfBe (n + 2)) (cfGa a (n + 2)) j := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hγ : 0 < a + 2 * (m : ℝ) := by positivity
    have h := hypCoef_contig_i (a + b + m) m hγ j
    simp only [cfAl, cfBe, cfGa, ibK, show (2 * m + 1) % 2 = 1 by omega,
      show 2 * m / 2 = m by omega, show (2 * m + 1) / 2 = m by omega,
      show (2 * m + 2) / 2 = m + 1 by omega,
      show (2 * m + 2 + 1) / 2 = m + 1 by omega, one_ne_zero, ↓reduceIte]
    push_cast
    convert h using 3 <;> ring_nf
  · have hγ : 0 < a + 2 * (m : ℝ) := by positivity
    have h := hypCoef_contig_ii (a + b + m) m hγ j
    simp only [cfAl, cfBe, cfGa, ibK, show (2 * m + 1 + 1) % 2 = 0 by omega,
      show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
      show (2 * m + 1 + 2) / 2 = m + 1 by omega,
      show (2 * m + 1 + 2 + 1) / 2 = m + 2 by omega, ↓reduceIte]
    push_cast
    convert h using 3 <;> ring_nf

end Seq

theorem tendsto_add_div_add_cf (c d : ℝ) :
    Tendsto (fun k : ℕ => (c + k) / (d + k)) atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ => (c - d) / (d + k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ d tendsto_natCast_atTop_atTop)
  have h1 := h.const_add 1
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop ⌈-d⌉₊] with k hk
  have : (0 : ℝ) < d + k := by
    have := Nat.lt_of_ceil_lt hk; linarith
  field_simp
  ring

theorem summable_hypCoef {α β γ x : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 < γ) (hx0 : 0 ≤ x)
    (hx1 : x < 1) : Summable fun k => hypCoef α β γ k * x ^ k := by
  have hr : (1 + x) / 2 < 1 := by linarith
  refine summable_of_ratio_norm_eventually_le hr ?_
  have hρ : Tendsto (fun k : ℕ => (α + k) / (1 + k) * ((β + k) / (γ + k)) * x) atTop (𝓝 x) := by
    simpa using ((tendsto_add_div_add_cf α 1).mul (tendsto_add_div_add_cf β γ)).mul_const x
  filter_upwards [hρ.eventually (gt_mem_nhds (show x < (1 + x) / 2 by linarith))] with k hk
  have hc := hypCoef_nonneg hα hβ hγ k
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set ρ := (α + k) * (β + k) / ((γ + k) * (k + 1)) with hρdef
  have hρ0 : 0 ≤ ρ := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  have hfs : hypCoef α β γ (k + 1) * x ^ (k + 1) = (hypCoef α β γ k * x ^ k) * (ρ * x) := by
    rw [hypCoef_succ α β γ hγ k, pow_succ]; ring
  have hρ' : ρ * x ≤ (1 + x) / 2 := by
    have : ρ = (α + k) / (1 + k) * ((β + k) / (γ + k)) := by
      rw [hρdef, div_mul_div_comm, add_comm 1 (k : ℝ), mul_comm (γ + k)]
    rw [this]; exact hk.le
  rw [hfs, norm_mul, Real.norm_of_nonneg (mul_nonneg hρ0 hx0), mul_comm]
  exact mul_le_mul_of_nonneg_right hρ' (norm_nonneg _)

theorem cfAl_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) : 0 < cfAl a b n := by
  simp only [cfAl]; positivity
theorem cfBe_nonneg (n : ℕ) : 0 ≤ cfBe n := by simp only [cfBe]; positivity
theorem cfGa_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < cfGa a n := by simp only [cfGa]; positivity

theorem cfG_zero (a b x : ℝ) : cfG a b x 0 = 1 := by
  have h : ∀ k, hypCoef (cfAl a b 0) (cfBe 0) (cfGa a 0) k * x ^ k = if k = 0 then 1 else 0 := by
    intro k
    rcases k with _ | k
    · simp [hypCoef_zero]
    · simp [hypCoef, cfBe]
  rw [cfG, tsum_congr h, tsum_ite_eq]

section Seq2

variable {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx0 : 0 ≤ x) (hx1 : x < 1)
include ha hb hx0 hx1

theorem summable_cfG (n : ℕ) :
    Summable fun k => hypCoef (cfAl a b n) (cfBe n) (cfGa a n) k * x ^ k :=
  summable_hypCoef (cfAl_pos ha hb n).le (cfBe_nonneg n) (cfGa_pos ha n) hx0 hx1

theorem one_le_cfG (n : ℕ) : 1 ≤ cfG a b x n := by
  have h := (summable_cfG ha hb hx0 hx1 n).le_tsum 0 (fun j _ => mul_nonneg
    (hypCoef_nonneg (cfAl_pos ha hb n).le (cfBe_nonneg n) (cfGa_pos ha n) j) (pow_nonneg hx0 _))
  simpa [hypCoef_zero, cfG] using h

/-- **The three-term recurrence** `g_n = g_{n+1} + d_{n+1} g_{n+2}`. -/
theorem cfG_rec (n : ℕ) : cfG a b x n = cfG a b x (n + 1) + ibD a b x (n + 1) * cfG a b x (n + 2) := by
  have hS := summable_cfG ha hb hx0 hx1
  have h1 := (summable_nat_add_iff 1).2 (hS n)
  have h2 := (summable_nat_add_iff 1).2 (hS (n + 1))
  rw [cfG, cfG, cfG, (hS n).tsum_eq_zero_add, (hS (n + 1)).tsum_eq_zero_add, hypCoef_zero,
    hypCoef_zero]
  have hd := h1.tsum_sub h2
  have hc : ∑' k, (hypCoef (cfAl a b n) (cfBe n) (cfGa a n) (k + 1) * x ^ (k + 1) -
      hypCoef (cfAl a b (n + 1)) (cfBe (n + 1)) (cfGa a (n + 1)) (k + 1) * x ^ (k + 1)) =
      ibD a b x (n + 1) * ∑' k, hypCoef (cfAl a b (n + 2)) (cfBe (n + 2)) (cfGa a (n + 2)) k *
        x ^ k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [← sub_mul, cfG_coef_contig ha n k, ibD, pow_succ]
    ring
  linear_combination hd.symm + hc

/-- `g_{2m+1} ≤ ((a + 2m)/m) g_{2m}` (`m ≥ 1`). -/
theorem cfG_odd_le {m : ℕ} (hm : 1 ≤ m) :
    cfG a b x (2 * m + 1) ≤ (a + 2 * m) / m * cfG a b x (2 * m) := by
  have hS := summable_cfG ha hb hx0 hx1
  rw [cfG, cfG, ← tsum_mul_left]
  refine (hS _).tsum_le_tsum (fun k => ?_) ((hS _).mul_left _)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h := hypCoef_shift_b_le (α := cfAl a b (2 * m)) (β := m) (γ := a + 2 * m) (cfAl_pos ha hb _).le hm0
    (by linarith) k
  simp only [cfAl, cfBe, cfGa, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
    show 2 * m / 2 = m by omega, show (2 * m + 1) / 2 = m by omega] at h ⊢
  push_cast at h ⊢
  rw [show a + (2 * (m : ℝ) + 1) = a + 2 * m + 1 by ring]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (pow_nonneg hx0 _)

/-- `g_{2m+2} ≤ ((a + 2m + 1)/(a + b + m)) g_{2m+1}` (`b ≤ m + 1`). -/
theorem cfG_even_le {m : ℕ} (hbm : b ≤ m + 1) :
    cfG a b x (2 * m + 2) ≤ (a + 2 * m + 1) / (a + b + m) * cfG a b x (2 * m + 1) := by
  have hS := summable_cfG ha hb hx0 hx1
  rw [cfG, cfG, ← tsum_mul_left]
  refine (hS _).tsum_le_tsum (fun k => ?_) ((hS _).mul_left _)
  have h := hypCoef_shift_a_le (α := a + b + m) (β := ((m + 1 : ℕ) : ℝ)) (γ := a + 2 * m + 1)
    (by positivity) (by positivity) (by linarith) k
  simp only [cfAl, cfBe, cfGa, show (2 * m + 2) / 2 = m + 1 by omega,
    show (2 * m + 2 + 1) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega] at h ⊢
  push_cast at h ⊢
  rw [show a + (2 * (m : ℝ) + 2) = a + 2 * m + 1 + 1 by ring,
    show a + b + ((m : ℝ) + 1) = a + b + m + 1 by ring,
    show a + (2 * (m : ℝ) + 1) = a + 2 * m + 1 by ring, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (pow_nonneg hx0 _)

end Seq2

theorem tendsto_add_div_two_mul (c d : ℝ) :
    Tendsto (fun m : ℕ => (c + m) / (d + 2 * m)) atTop (𝓝 (1 / 2)) := by
  have h : Tendsto (fun m : ℕ => (2 * c - d) / (2 * (d + 2 * m))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num)
      (tendsto_atTop_add_const_left _ d (tendsto_natCast_atTop_atTop.const_mul_atTop
        (by norm_num))))
  have h1 := h.const_add (1 / 2)
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop ⌈-d⌉₊] with m hm
  have : (0 : ℝ) < d + 2 * m := by
    have := Nat.lt_of_ceil_lt hm; linarith
  field_simp
  ring

theorem tendsto_two_mul_add_div (c d : ℝ) :
    Tendsto (fun m : ℕ => (c + 2 * m) / (d + m)) atTop (𝓝 2) := by
  have h := (tendsto_add_div_add_cf (c / 2) d).const_mul 2
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop ⌈-d⌉₊] with m hm
  have : (0 : ℝ) < d + m := by
    have := Nat.lt_of_ceil_lt hm; linarith
  field_simp

/-- Eventually `−δ ≤ dₙ ≤ 0` with `δ = (1 + x)/8` (`dₙ → −x/4`). -/
theorem eventually_ibD {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∃ N : ℕ, ∀ n, N ≤ n → -((1 + x) / 8) ≤ ibD a b x n ∧ ibD a b x n ≤ 0 := by
  have hlt : x / 4 < (1 + x) / 8 := by linarith
  have hodd : Tendsto (fun m : ℕ => (a + m) / (a + 2 * m) * ((a + b + m) / (a + 1 + 2 * m)) * x)
      atTop (𝓝 (x / 4)) := by
    have := ((tendsto_add_div_two_mul a a).mul (tendsto_add_div_two_mul (a + b) (a + 1))).mul_const x
    convert this using 2; ring
  have heven : Tendsto (fun m : ℕ => (0 + m) / (a - 1 + 2 * m) * ((-b + m) / (a + 2 * m)) * x)
      atTop (𝓝 (x / 4)) := by
    have := ((tendsto_add_div_two_mul 0 (a - 1)).mul (tendsto_add_div_two_mul (-b) a)).mul_const x
    convert this using 2; ring
  obtain ⟨M1, hM1⟩ := eventually_atTop.1 (hodd.eventually (gt_mem_nhds hlt))
  obtain ⟨M2, hM2⟩ := eventually_atTop.1 (heven.eventually (gt_mem_nhds hlt))
  refine ⟨2 * (M1 + M2 + ⌈b⌉₊ + 1), fun n hn => ?_⟩
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hm2 := hM2 m (by omega)
    have hbm : b ≤ m := by
      have := Nat.le_ceil b
      have : (⌈b⌉₊ : ℝ) ≤ m := by exact_mod_cast (show ⌈b⌉₊ ≤ m by omega)
      linarith
    have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hp1 : 0 < a - 1 + 2 * (m : ℝ) := by linarith
    have hp2 : 0 < a + 2 * (m : ℝ) := by linarith
    rw [ibD_even]
    simp only [zero_add] at hm2
    constructor
    · rw [show (m : ℝ) * (b - m) * x / ((a + 2 * m - 1) * (a + 2 * m)) =
        -((m : ℝ) / (a - 1 + 2 * m) * ((-b + m) / (a + 2 * m)) * x) by field_simp; ring]
      linarith
    · apply div_nonpos_of_nonpos_of_nonneg
      · have : (m : ℝ) * (b - m) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        exact mul_nonpos_of_nonpos_of_nonneg this hx0
      · exact (mul_pos (by linarith) hp2).le
  · have hm1 := hM1 m (by omega)
    have hp1 : 0 < a + 2 * (m : ℝ) := by positivity
    rw [ibD_odd]
    constructor
    · rw [neg_le_neg_iff, show (a + m) * (a + b + m) * x / ((a + 2 * m) * (a + 2 * m + 1)) =
        (a + m) / (a + 2 * m) * ((a + b + m) / (a + 1 + 2 * m)) * x by field_simp; ring]
      linarith
    · rw [neg_nonpos]
      exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hx0) (by positivity)

/-- Eventually `g_{n+1} ≤ g_n/s` with `s = 1/4 + (1 + x)/8` (`g_{n+1}/g_n → 2/(1 + √(1 − x)) < 1/s`). -/
theorem eventually_cfG_ratio {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∃ N : ℕ, ∀ n, N ≤ n → cfG a b x (n + 1) ≤ 1 / (1 / 4 + (1 + x) / 8) * cfG a b x n := by
  have hs : 2 < 1 / (1 / 4 + (1 + x) / 8) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  obtain ⟨M1, hM1⟩ := eventually_atTop.1 ((tendsto_two_mul_add_div a 0).eventually (gt_mem_nhds hs))
  obtain ⟨M2, hM2⟩ := eventually_atTop.1
    ((tendsto_two_mul_add_div (a + 1) (a + b)).eventually (gt_mem_nhds hs))
  refine ⟨2 * (M1 + M2 + ⌈b⌉₊ + 1), fun n hn => ?_⟩
  have hg := (zero_lt_one.trans_le (one_le_cfG ha hb hx0 hx1 n)).le
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h := cfG_odd_le ha hb hx0 hx1 (m := m) (by omega)
    have hr := hM1 m (by omega)
    simp only [zero_add] at hr
    exact h.trans (mul_le_mul_of_nonneg_right hr.le hg)
  · have hbm : b ≤ m + 1 := by
      have := Nat.le_ceil b
      have : (⌈b⌉₊ : ℝ) ≤ m := by exact_mod_cast (show ⌈b⌉₊ ≤ m by omega)
      linarith
    have h := cfG_even_le ha hb hx0 hx1 hbm
    have hr := hM2 m (by omega)
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hg)
    rw [show a + 2 * (m : ℝ) + 1 = a + 1 + 2 * m by ring]
    exact hr.le

/-! ### The continued fraction -/

/-- The prefactor `x^a (1 − x)^b/(a B(a, b))` of 8.17.22. -/
noncomputable def ibP (a b x : ℝ) : ℝ := x ^ a * (1 - x) ^ b / (a * betaR a b)

/-- The partial numerators of 8.17.22 (with the prefactor folded into `a₁`):
`a₁ = x^a(1 − x)^b/(a B(a, b))`, `a_{n+1} = dₙ`. -/
noncomputable def ibA (a b x : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else if n = 1 then ibP a b x else ibD a b x (n - 1)

/-- The partial denominators of 8.17.22: `b₀ = 0`, `bₙ = 1`. -/
noncomputable def ibB (n : ℕ) : ℝ := if n = 0 then 0 else 1

/-- The exact tails `τₙ = a_{n+1} g_{n+1}/gₙ`. -/
noncomputable def ibTau (a b x : ℝ) (n : ℕ) : ℝ := ibA a b x (n + 1) * cfG a b x (n + 1) / cfG a b x n

/-- The real tail map from level `N`. -/
noncomputable def rtailw (a b : ℕ → ℝ) (N : ℕ) : ℕ → ℝ → ℝ
  | 0, w => w
  | k + 1, w => rtailw a b N k (a (N + k + 1) / (b (N + k + 1) + w))

theorem cfw_add_rtailw (a b : ℕ → ℝ) (N : ℕ) :
    ∀ k w, cfw a b (N + k) w = cfw a b N (rtailw a b N k w)
  | 0, w => rfl
  | k + 1, w => by
    show cfw a b (N + k) (a (N + k + 1) / (b (N + k + 1) + w)) = _
    rw [cfw_add_rtailw a b N k]
    rfl

/-- **Contraction on `[−(1 − s), 0]`**: if `−δ ≤ aₙ ≤ 0` and `bₙ = 1` beyond `N`, with
`δ ≤ s(1 − s)`, the tail maps keep `[−(1 − s), 0]` and contract it by `q = δ/s²`. -/
theorem rtailw_contract {a b : ℕ → ℝ} {N : ℕ} {δ s : ℝ} (hs : 0 < s) (hδ : 0 ≤ δ)
    (hδs : δ ≤ s * (1 - s)) (ha : ∀ n, N < n → -δ ≤ a n ∧ a n ≤ 0) (hb : ∀ n, N < n → b n = 1) :
    ∀ (k : ℕ) (u v : ℝ), u ∈ Icc (-(1 - s)) 0 → v ∈ Icc (-(1 - s)) 0 →
      rtailw a b N k u ∈ Icc (-(1 - s)) 0 ∧
        |rtailw a b N k u - rtailw a b N k v| ≤ (δ / s ^ 2) ^ k * |u - v| := by
  intro k
  induction k with
  | zero => intro u v hu _; exact ⟨hu, by simp [rtailw]⟩
  | succ k ih =>
    intro u v hu hv
    have hn : N < N + k + 1 := by omega
    obtain ⟨hc1, hc2⟩ := ha _ hn
    set c := a (N + k + 1) with hc
    have h1u : s ≤ 1 + u := by linarith [hu.1]
    have h1v : s ≤ 1 + v := by linarith [hv.1]
    have hmem : ∀ w : ℝ, s ≤ 1 + w → c / (1 + w) ∈ Icc (-(1 - s)) 0 := by
      intro w hw
      have hw0 : 0 < 1 + w := by linarith
      refine ⟨?_, div_nonpos_of_nonpos_of_nonneg hc2 hw0.le⟩
      rw [le_div_iff₀ hw0]
      have : -(1 - s) * (1 + w) ≤ -(1 - s) * s := by
        have : 0 ≤ 1 - s := by nlinarith
        nlinarith
      nlinarith
    have hdiff : |c / (1 + u) - c / (1 + v)| ≤ δ / s ^ 2 * |u - v| := by
      have hu0 : 0 < 1 + u := by linarith
      have hv0 : 0 < 1 + v := by linarith
      rw [show c / (1 + u) - c / (1 + v) = c * (v - u) / ((1 + u) * (1 + v)) by field_simp; ring,
        abs_div, abs_mul, abs_of_pos (mul_pos hu0 hv0), abs_sub_comm v u,
        div_le_iff₀ (mul_pos hu0 hv0)]
      have hcabs : |c| ≤ δ := abs_le.2 ⟨hc1, by linarith⟩
      have hss : s ^ 2 ≤ (1 + u) * (1 + v) := by nlinarith
      calc |c| * |u - v| ≤ δ * |u - v| := mul_le_mul_of_nonneg_right hcabs (abs_nonneg _)
        _ = δ / s ^ 2 * |u - v| * s ^ 2 := by field_simp
        _ ≤ δ / s ^ 2 * |u - v| * ((1 + u) * (1 + v)) :=
            mul_le_mul_of_nonneg_left hss (by positivity)
    show rtailw a b N k (c / (b (N + k + 1) + u)) ∈ Icc (-(1 - s)) 0 ∧
      |rtailw a b N k (c / (b (N + k + 1) + u)) - rtailw a b N k (c / (b (N + k + 1) + v))| ≤
        (δ / s ^ 2) ^ (k + 1) * |u - v|
    rw [hb _ hn]
    obtain ⟨h1, h2⟩ := ih (c / (1 + u)) (c / (1 + v)) (hmem u h1u) (hmem v h1v)
    refine ⟨h1, h2.trans ?_⟩
    rw [pow_succ (δ / s ^ 2) k, mul_assoc]
    exact mul_le_mul_of_nonneg_left hdiff (pow_nonneg (by positivity) _)

theorem continuousAt_cfw_real (a b : ℕ → ℝ) : ∀ (n : ℕ) (w : ℝ), CfNonzero a b n w →
    ContinuousAt (cfw a b n) w
  | 0, w, _ => by show ContinuousAt (fun w => b 0 + w) w; fun_prop
  | n + 1, w, h => by
    have hc : ContinuousAt (fun w => a (n + 1) / (b (n + 1) + w)) w :=
      continuousAt_const.div (continuousAt_const.add continuousAt_id) h.1
    have e : cfw a b (n + 1) = cfw a b n ∘ fun w => a (n + 1) / (b (n + 1) + w) := rfl
    rw [e]
    exact ContinuousAt.comp (f := fun w => a (n + 1) / (b (n + 1) + w))
      (continuousAt_cfw_real a b n _ h.2) hc

section Tails

variable {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx0 : 0 ≤ x) (hx1 : x < 1)
include ha hb hx0 hx1

theorem cfG_pos (n : ℕ) : 0 < cfG a b x n := zero_lt_one.trans_le (one_le_cfG ha hb hx0 hx1 n)

theorem one_add_ibTau (n : ℕ) : 1 + ibTau a b x (n + 1) = cfG a b x n / cfG a b x (n + 1) := by
  have h := cfG_rec ha hb hx0 hx1 n
  have h1 := (cfG_pos ha hb hx0 hx1 (n + 1)).ne'
  rw [ibTau, eq_div_iff h1]
  simp only [ibA, show n + 1 + 1 ≠ 0 by omega, show n + 1 + 1 ≠ 1 by omega, ↓reduceIte,
    show n + 1 + 1 - 1 = n + 1 by omega]
  field_simp
  linear_combination -h

theorem ibA_div_tail (n : ℕ) :
    ibA a b x (n + 2) / (ibB (n + 2) + ibTau a b x (n + 2)) = ibTau a b x (n + 1) := by
  have h := one_add_ibTau ha hb hx0 hx1 (n + 1)
  simp only [ibB, show n + 2 ≠ 0 by omega, ↓reduceIte]
  rw [h, ibTau]
  have := (cfG_pos ha hb hx0 hx1 (n + 1)).ne'
  have := (cfG_pos ha hb hx0 hx1 (n + 2)).ne'
  field_simp

theorem cfw_ibTau (n : ℕ) :
    cfw (ibA a b x) ibB (n + 1) (ibTau a b x (n + 1)) = ibP a b x * cfG a b x 1 := by
  induction n with
  | zero =>
    have h := one_add_ibTau ha hb hx0 hx1 0
    simp only [zero_add] at h
    show ibB 0 + ibA a b x 1 / (ibB 1 + ibTau a b x 1) = _
    simp only [ibA, ibB, one_ne_zero, ↓reduceIte]
    rw [h, cfG_zero]
    have := (cfG_pos ha hb hx0 hx1 1).ne'
    field_simp
    ring
  | succ n ih =>
    show cfw (ibA a b x) ibB (n + 1)
      (ibA a b x (n + 2) / (ibB (n + 2) + ibTau a b x (n + 2))) = _
    rw [ibA_div_tail ha hb hx0 hx1, ih]

theorem cfNonzero_ibTau (n : ℕ) : CfNonzero (ibA a b x) ibB (n + 1) (ibTau a b x (n + 1)) := by
  induction n with
  | zero =>
    refine ⟨?_, trivial⟩
    have h := one_add_ibTau ha hb hx0 hx1 0
    simp only [ibB, one_ne_zero, ↓reduceIte, zero_add] at h ⊢
    rw [h]
    exact div_ne_zero (cfG_pos ha hb hx0 hx1 0).ne' (cfG_pos ha hb hx0 hx1 1).ne'
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · have h := one_add_ibTau ha hb hx0 hx1 (n + 1)
      simp only [ibB, show n + 1 + 1 ≠ 0 by omega, ↓reduceIte]
      rw [h]
      exact div_ne_zero (cfG_pos ha hb hx0 hx1 _).ne' (cfG_pos ha hb hx0 hx1 _).ne'
    · show CfNonzero (ibA a b x) ibB (n + 1)
        (ibA a b x (n + 2) / (ibB (n + 2) + ibTau a b x (n + 2)))
      rw [ibA_div_tail ha hb hx0 hx1]
      exact ih

theorem ibTau_eq_rtailw (N : ℕ) : ∀ k, ibTau a b x (N + 1) =
    rtailw (ibA a b x) ibB (N + 1) k (ibTau a b x (N + 1 + k))
  | 0 => rfl
  | k + 1 => by
    show _ = rtailw (ibA a b x) ibB (N + 1) k (ibA a b x (N + 1 + k + 1) /
      (ibB (N + 1 + k + 1) + ibTau a b x (N + 1 + (k + 1))))
    rw [show N + 1 + (k + 1) = (N + k) + 2 by ring, show N + 1 + k + 1 = (N + k) + 2 by ring,
      ibA_div_tail ha hb hx0 hx1, show N + k + 1 = N + 1 + k by ring]
    exact ibTau_eq_rtailw N k

/-- **Convergence**: the continued fraction of 8.17.22 converges to `P g₁`. -/
theorem ibCF_converges : CfConverges (ibA a b x) ibB (ibP a b x * cfG a b x 1) := by
  set δ : ℝ := (1 + x) / 8 with hδ
  set s : ℝ := 1 / 4 + δ with hs
  have hs0 : 0 < s := by positivity
  have hδ0 : 0 ≤ δ := by positivity
  have hδs : δ ≤ s * (1 - s) := by rw [hs]; nlinarith
  have hq : δ / s ^ 2 < 1 := by rw [div_lt_one (by positivity), hs]; nlinarith
  have hq0 : 0 ≤ δ / s ^ 2 := by positivity
  obtain ⟨N1, hN1⟩ := eventually_ibD (b := b) ha hb hx0 hx1
  obtain ⟨N2, hN2⟩ := eventually_cfG_ratio ha hb hx0 hx1
  set N0 := N1 + N2 + 1 with hN0
  set L := N0 + 1 with hL
  have hA : ∀ n, L < n → -δ ≤ ibA a b x n ∧ ibA a b x n ≤ 0 := fun n hn => by
    simp only [ibA, show n ≠ 0 by omega, show n ≠ 1 by omega, ↓reduceIte]
    exact hN1 _ (by omega)
  have hB : ∀ n, L < n → ibB n = 1 := fun n hn => by simp [ibB, show n ≠ 0 by omega]
  -- the exact tails lie in the invariant interval
  have hτ : ∀ n, L ≤ n → ibTau a b x n ∈ Icc (-(1 - s)) 0 := by
    intro n hn
    have hd := hN1 n (by omega)
    have hr := hN2 n (by omega)
    have hg0 := cfG_pos ha hb hx0 hx1 n
    have hg1 := cfG_pos ha hb hx0 hx1 (n + 1)
    simp only [ibTau, ibA, show n + 1 ≠ 0 by omega, show n + 1 ≠ 1 by omega, ↓reduceIte,
      show n + 1 - 1 = n by omega]
    have hratio : cfG a b x (n + 1) / cfG a b x n ≤ 1 / s := by
      rw [div_le_iff₀ hg0]; exact hr
    refine ⟨?_, div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hd.2 hg1.le)
      hg0.le⟩
    rw [mul_div_assoc]
    have h1 : ibD a b x n * (cfG a b x (n + 1) / cfG a b x n) ≥ -δ * (1 / s) := by
      have : 0 ≤ cfG a b x (n + 1) / cfG a b x n := (div_pos hg1 hg0).le
      nlinarith [hd.1, hd.2]
    have h2 : -δ * (1 / s) ≥ -(1 - s) := by
      have : δ / s ≤ 1 - s := by rw [div_le_iff₀ hs0]; linarith [hδs]
      have e : -δ * (1 / s) = -(δ / s) := by ring
      linarith
    linarith
  -- the tails from level `L` converge to `τ_L`
  have htail : Tendsto (fun k => rtailw (ibA a b x) ibB L k 0) atTop (𝓝 (ibTau a b x L)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
      (by have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const (1 : ℝ)
          rwa [zero_mul] at this)
    obtain ⟨-, hc⟩ := rtailw_contract hs0 hδ0 hδs hA hB k (ibTau a b x (L + k)) 0
      (hτ _ (by omega)) ⟨by linarith, le_rfl⟩
    have hrep := ibTau_eq_rtailw ha hb hx0 hx1 N0 k
    have hτk := hτ (L + k) (by omega)
    rw [Real.norm_eq_abs]
    calc |rtailw (ibA a b x) ibB L k 0 - ibTau a b x L|
        = |rtailw (ibA a b x) ibB L k (ibTau a b x (L + k)) - rtailw (ibA a b x) ibB L k 0| := by
          rw [abs_sub_comm, hL, hrep]
      _ ≤ (δ / s ^ 2) ^ k * |ibTau a b x (L + k) - 0| := hc
      _ ≤ (δ / s ^ 2) ^ k * 1 := by
          gcongr
          rw [sub_zero, abs_le]; constructor <;> linarith [hτk.1, hτk.2]
  have hcont := continuousAt_cfw_real (ibA a b x) ibB L (ibTau a b x L)
    (cfNonzero_ibTau ha hb hx0 hx1 N0)
  have hlim := hcont.tendsto.comp htail
  rw [hL, cfw_ibTau ha hb hx0 hx1 N0, ← hL] at hlim
  have hconv : ∀ k, cfConv (ibA a b x) ibB (k + L) =
      (cfw (ibA a b x) ibB L ∘ fun k => rtailw (ibA a b x) ibB L k 0) k := fun k => by
    rw [cfConv, add_comm, cfw_add_rtailw]; rfl
  exact (tendsto_add_atTop_iff_nat L).mp (hlim.congr fun k => (hconv k).symm)

end Tails

/-! ### 8.17.22, 8.17.23 -/

theorem ofReal_poch (k : ℕ) (r : ℝ) :
    (((ascPochhammer ℝ k).eval r : ℝ) : ℂ) = (ascPochhammer ℂ k).eval (r : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [poch_succ_right, ascPochhammer_succ_eval]; push_cast; rw [ih]

theorem ofReal_cfG_one {a b x : ℝ} (ha : 0 < a) :
    ((cfG a b x 1 : ℝ) : ℂ) = ₂F₁ ((a : ℂ) + b) 1 ((a : ℂ) + 1) (x : ℂ) := by
  rw [cfG, Complex.ofReal_tsum, ordinaryHypergeometric_eq_tsum]
  refine tsum_congr fun k => ?_
  simp only [cfAl, cfBe, cfGa, show (1 : ℕ) / 2 = 0 by norm_num, show (1 + 1) / 2 = 1 by norm_num,
    Nat.cast_zero, add_zero, Nat.cast_one, hypCoef]
  push_cast
  rw [ofReal_poch, ofReal_poch, ofReal_poch, smul_eq_mul, ascPochhammer_eval_one]
  push_cast
  have hc : (ascPochhammer ℂ k).eval ((a : ℂ) + 1) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← ofReal_poch]
    exact Complex.ofReal_ne_zero.2 (poch_pos (by linarith) k).ne'
  have hf : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp
  rw [ascPochhammer_eval_one]

/-- `I_x(a, b) = P g₁` with `P = x^a(1 − x)^b/(a B(a, b))` and `g₁ = F(a + b, 1; a + 1; x)`
(8.17.8). -/
theorem regIncBeta_eq_ibP_mul {a b x : ℝ} (ha : 0 < a) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    regIncBeta a b x = ibP a b x * cfG a b x 1 := by
  have h8 := dlmf_8_17_8 (b := b) ha ⟨hx0, hx1⟩
  rw [← ofReal_cfG_one (b := b) (x := x) ha, ← Complex.ofReal_cpow hx0,
    ← Complex.ofReal_cpow (sub_nonneg.2 hx1.le)] at h8
  have hreal : incBeta a b x = x ^ a * (1 - x) ^ b / a * cfG a b x 1 := by
    apply Complex.ofReal_injective
    rw [h8]
    push_cast; ring
  rw [regIncBeta, hreal, ibP]
  field_simp

/-- **DLMF 8.17.22**: `I_x(a, b) = x^a(1 − x)^b/(a B(a, b)) · 1/(1 + d₁/(1 + d₂/(1 + d₃/(1 + ⋯))))`,
`a, b > 0`, `0 ≤ x < 1`, with `dₙ` as in 8.17.23 (`ibD`); here the prefactor is the first partial
numerator `a₁`, and `I_x(a, b)` is the limit of the convergents `Cₙ` (1.12.4). -/
theorem dlmf_8_17_22 {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Ico (0 : ℝ) 1) :
    CfConverges (ibA a b x) ibB (regIncBeta a b x) := by
  rw [regIncBeta_eq_ibP_mul ha hx.1 hx.2]
  exact ibCF_converges ha hb hx.1 hx.2

/-- **DLMF 8.17.23**: `d_{2m} = m(b − m)x/((a + 2m − 1)(a + 2m))`,
`d_{2m+1} = −(a + m)(a + b + m)x/((a + 2m)(a + 2m + 1))`. -/
theorem dlmf_8_17_23 (a b x : ℝ) (m : ℕ) :
    ibD a b x (2 * m) = m * (b - m) * x / ((a + 2 * m - 1) * (a + 2 * m)) ∧
      ibD a b x (2 * m + 1) = -((a + m) * (a + b + m) * x / ((a + 2 * m) * (a + 2 * m + 1))) :=
  ⟨ibD_even a b x m, ibD_odd a b x m⟩

/-! ### The convergent ordering of §8.17(v) fails -/

theorem betaR_one_left {b : ℝ} (hb : 0 < b) : betaR 1 b = 1 / b := by
  rw [betaR, Real.Gamma_one, one_mul, add_comm, Real.Gamma_add_one hb.ne']
  have := (Real.Gamma_pos_of_pos hb).ne'
  field_simp

theorem incBeta_one_left {b : ℝ} (hb : 0 < b) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    incBeta 1 b x = (1 - (1 - x) ^ b) / b := by
  have hd : ∀ t ∈ Ioo 0 x, HasDerivAt (fun t : ℝ => -((1 - t) ^ b) / b)
      (t ^ ((1 : ℝ) - 1) * (1 - t) ^ (b - 1)) t := by
    intro t ht
    have ht1 : 0 < 1 - t := by linarith [ht.2, hx.2]
    have h := (((hasDerivAt_id t).const_sub 1).rpow_const (p := b) (Or.inl ht1.ne')).neg.div_const b
    refine h.congr_deriv ?_
    simp only [id, sub_self, Real.rpow_zero, one_mul]
    field_simp
  have hc : ContinuousOn (fun t : ℝ => -((1 - t) ^ b) / b) (Icc 0 x) :=
    (((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ => Or.inr hb.le).neg).div_const b
  rw [incBeta, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hc hd
    (intervalIntegrable_beta (a := 1) one_pos hb hx)]
  simp only [sub_zero, Real.one_rpow]
  ring

/-- **ERRATUM (§8.17(v))**: DLMF states that the `4m + 2` and `4m + 3` convergents of 8.17.22 are
greater than `I_x(a, b)`.  For `a = 1`, `b = 1/2`, `x = 1/2` the convergent `C₂ = 2√2/10`
is less than `I_{1/2}(1, 1/2) = 1 − 1/√2`.  (Numerically, once `n ≳ 2b` the convergents are
monotone, so the stated pattern fails for every `a`, `b`, `x` with `0 < x` at large `n`; it holds in
the examples tried only while `d_{2m} > 0`, i.e. `m < b`, and not always even then.) -/
theorem dlmf_8_17_23_order_fails :
    cfConv (ibA 1 (1 / 2) (1 / 2)) ibB 2 < regIncBeta 1 (1 / 2) (1 / 2) := by
  have hI : regIncBeta 1 (1 / 2) (1 / 2) = 1 - (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [regIncBeta, incBeta_one_left (by norm_num) ⟨by norm_num, by norm_num⟩,
      betaR_one_left (by norm_num)]
    norm_num
    ring
  have hC : cfConv (ibA 1 (1 / 2) (1 / 2)) ibB 2 = 2 * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) / 5 := by
    show ibB 0 + ibA 1 (1 / 2) (1 / 2) 1 / (ibB 1 + ibA 1 (1 / 2) (1 / 2) 2 / (ibB 2 + 0)) = _
    simp only [ibA, ibB, one_ne_zero, ↓reduceIte, show (2 : ℕ) ≠ 0 by norm_num,
      show (2 : ℕ) ≠ 1 by norm_num, show 2 - 1 = 2 * 0 + 1 by norm_num, ibD_odd, ibP,
      betaR_one_left (show (0 : ℝ) < 1 / 2 by norm_num), Real.rpow_one]
    norm_num
    ring
  rw [hI, hC]
  set r : ℝ := (1 / 2 : ℝ) ^ (1 / 2 : ℝ) with hr
  have hr0 : 0 < r := by positivity
  have hr2 : r ^ 2 = 1 / 2 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  nlinarith

end Azurite.DLMF
