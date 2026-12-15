/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section9

@[expose] public section

/-!
# §8.9: the continued fraction 8.9.1 (Gauss)

`Γ(a + 1) e^z γ*(a, z) = M(1, a + 1, z) = ∑ zᵏ/(a + 1)ₖ`, and 8.9.1 is Gauss's continued
fraction for it.

* **Exact tails.** With `Mₙ = M(⌈n/2⌉, a + n, z)` (`gaussM`) and the normalized partial
  numerators `eₙ = aₙ/(b_{n−1} bₙ)` (`gaussE`), the contiguous relations of Kummer's function
  give `M_{n−1} = Mₙ + e_{n+1} M_{n+1}` (`gaussM_rec`). So `τₙ = e_{n+1} M_{n+1}/Mₙ` are the tails
  of
  the normalized fraction `1/(1 + e₂/(1 + e₃/(1 + ⋯)))`, and its value is `M₁/M₀ = M(1, a + 1, z)`.
* **Convergence.**
  - `|eₙ| ≤ 8|z|/n` (`norm_gaussE_le`).
  - `Mₙ → e^{z/2}` by dominated convergence (`tendsto_gaussM`), so `τₙ → 0`.
  - Far out, the tail maps `u ↦ eₙ/(1 + u)` contract the disk `|u| ≤ 1/2` by `1/2`
    (`tailw_contract`).
  - The finite head is continuous at the true tail (`continuousAt_cfw`).
* DLMF's form is an equivalence transformation of the normalized one (`cfw_equiv`).

The tails are defined when no `Mₙ(z)` vanishes, the hypothesis of `dlmf_8_9_1`.
-/

open Complex Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Kummer's series -/

/-- The terms of Kummer's series `M(α, β, z)`. -/
noncomputable def kummerTerm (α β z : ℂ) (s : ℕ) : ℂ :=
  (ascPochhammer ℂ s).eval α / (ascPochhammer ℂ s).eval β * z ^ s / s !

theorem kummerM_eq_tsum (α β z : ℂ) : kummerM α β z = ∑' s, kummerTerm α β z s := rfl

theorem norm_natCast_add_ge (c : ℂ) (s : ℕ) : (s : ℝ) - ‖c‖ ≤ ‖c + s‖ := by
  have h := norm_sub_le (c + s) c
  rw [add_sub_cancel_left, Complex.norm_natCast] at h
  linarith

/-- Kummer's series converges for every `α`, `β`, `z`. -/
theorem summable_kummerTerm (α β z : ℂ) : Summable (kummerTerm α β z) := by
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * ‖α‖ + 2 * ‖β‖ + 4 * ‖z‖ + 4)
  filter_upwards [eventually_ge_atTop N] with s hs
  have hs' : 2 * ‖α‖ + 2 * ‖β‖ + 4 * ‖z‖ + 4 ≤ (s : ℝ) := hN.trans (by exact_mod_cast hs)
  simp only [kummerTerm]
  rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, pow_succ, Nat.factorial_succ]
  by_cases h0 : (ascPochhammer ℂ s).eval β * (β + s) = 0
  · rw [h0, div_zero, zero_mul, zero_div, norm_zero]; positivity
  have hP : (ascPochhammer ℂ s).eval β ≠ 0 := left_ne_zero_of_mul h0
  have hb : β + s ≠ 0 := right_ne_zero_of_mul h0
  have hs1 : ((s + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
  have hf : (s ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos s).ne'
  have heq : (ascPochhammer ℂ s).eval α * (α + s) / ((ascPochhammer ℂ s).eval β * (β + s)) *
      (z ^ s * z) / (((s + 1 : ℕ) : ℂ) * s !) =
      ((ascPochhammer ℂ s).eval α / (ascPochhammer ℂ s).eval β * z ^ s / s !) *
        ((α + s) * z / ((β + s) * ((s + 1 : ℕ) : ℂ))) := by
    push_cast
    field_simp
  push_cast at heq ⊢
  rw [heq, norm_mul, mul_comm (1 / 2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hβs : (s : ℝ) - ‖β‖ ≤ ‖β + s‖ := norm_natCast_add_ge β s
  have hαs : ‖α + s‖ ≤ ‖α‖ + s := by
    calc ‖α + s‖ ≤ ‖α‖ + ‖(s : ℂ)‖ := norm_add_le _ _
      _ = ‖α‖ + s := by rw [Complex.norm_natCast]
  have hns : ‖(s : ℂ) + 1‖ = s + 1 := by
    rw [show (s : ℂ) + 1 = ((s + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]; push_cast
    ring
  rw [norm_div, norm_mul, norm_mul, hns, div_le_iff₀ (by
    have : 0 < ‖β + s‖ := by linarith [norm_nonneg α, norm_nonneg z]
    positivity)]
  have h1 : ‖α + s‖ ≤ 2 * ‖β + s‖ := by nlinarith [norm_nonneg α, norm_nonneg z]
  have h2 : ‖z‖ ≤ ((s : ℝ) + 1) / 4 := by nlinarith [norm_nonneg α, norm_nonneg β]
  calc ‖α + s‖ * ‖z‖ ≤ (2 * ‖β + s‖) * (((s : ℝ) + 1) / 4) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = 1 / 2 * (‖β + s‖ * ((s : ℝ) + 1)) := by ring

/-- `∑ f = ∑ g + w ∑ h` from `f₀ = g₀` and `f_{k+1} = g_{k+1} + w h_k`. -/
theorem tsum_eq_add_mul_shift {f g h : ℕ → ℂ} (hf : Summable f) (hg : Summable g)
    (hh : Summable h) (w : ℂ) (h0 : f 0 = g 0) (hs : ∀ k, f (k + 1) = g (k + 1) + w * h k) :
    ∑' k, f k = ∑' k, g k + w * ∑' k, h k := by
  rw [hf.tsum_eq_zero_add, hg.tsum_eq_zero_add, h0]
  have hf' := (summable_nat_add_iff 1).mpr hf
  have hg' := (summable_nat_add_iff 1).mpr hg
  rw [tsum_congr hs, hg'.tsum_add (hh.mul_left w), tsum_mul_left]
  ring

theorem ne_neg_shift {β : ℂ} (hb : ∀ n : ℕ, β ≠ -n) (j : ℕ) : ∀ n : ℕ, β + j ≠ -n :=
  fun n h => hb (n + j) (by push_cast; linear_combination h)

theorem add_nat_ne_zero_of {β : ℂ} (hb : ∀ n : ℕ, β ≠ -n) (j : ℕ) : β + j ≠ 0 := fun h =>
  hb j (by linear_combination h)

/-- **Contiguous relation** `M(α, β) = M(α + 1, β + 1) − ((β − α)/(β(β + 1))) z M(α + 1, β + 2)`. -/
theorem kummerM_contig_A (α : ℂ) {β : ℂ} (hb : ∀ n : ℕ, β ≠ -n) (z : ℂ) :
    kummerM α β z = kummerM (α + 1) (β + 1) z +
      (-(β - α) / (β * (β + 1)) * z) * kummerM (α + 1) (β + 2) z := by
  refine tsum_eq_add_mul_shift (summable_kummerTerm _ _ _) (summable_kummerTerm _ _ _)
    (summable_kummerTerm _ _ _) _ (by simp [kummerTerm]) fun k => ?_
  have hβ0 : β ≠ 0 := by simpa using add_nat_ne_zero_of hb 0
  have hβ1 : β + 1 ≠ 0 := by simpa using add_nat_ne_zero_of hb 1
  have hβk : β + 1 + k ≠ 0 := by
    have := add_nat_ne_zero_of hb (k + 1); push_cast at this
    intro h; apply this; linear_combination h
  have hR := ascPochhammer_eval_ne_zero_of_ne_neg (by simpa using ne_neg_shift hb 1) k
  have hQ := ascPochhammer_eval_ne_zero_of_ne_neg (by simpa using ne_neg_shift hb 2) k
  have hRQ : (ascPochhammer ℂ k).eval (β + 1) * (β + 1 + k) =
      (β + 1) * (ascPochhammer ℂ k).eval (β + 2) := by
    rw [← ascPochhammer_succ_eval, ascPochhammer_succ_eval_left,
      show β + 1 + 1 = β + 2 by ring]
  have hf : (k ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  simp only [kummerTerm]
  rw [ascPochhammer_succ_eval_left α, ascPochhammer_succ_eval_left β, ascPochhammer_succ_eval,
    ascPochhammer_succ_eval_left (β + 1), show β + 1 + 1 = β + 2 by ring, Nat.factorial_succ,
    pow_succ]
  have hR' : (ascPochhammer ℂ k).eval (β + 1) =
      (β + 1) * (ascPochhammer ℂ k).eval (β + 2) / (β + 1 + k) := by
    rw [eq_div_iff hβk, hRQ]
  rw [hR']
  push_cast
  field_simp
  ring

/-- **Contiguous relation** `M(α + 1, β + 1) = M(α + 1, β + 2) +
((α + 1)/((β + 1)(β + 2))) z M(α + 2, β + 3)`. -/
theorem kummerM_contig_B {α : ℂ} (hα : α + 1 ≠ 0) {β : ℂ} (hb : ∀ n : ℕ, β + 1 ≠ -n) (z : ℂ) :
    kummerM (α + 1) (β + 1) z = kummerM (α + 1) (β + 2) z +
      ((α + 1) / ((β + 1) * (β + 2)) * z) * kummerM (α + 2) (β + 3) z := by
  refine tsum_eq_add_mul_shift (summable_kummerTerm _ _ _) (summable_kummerTerm _ _ _)
    (summable_kummerTerm _ _ _) _ (by simp [kummerTerm]) fun k => ?_
  have hβ1 : β + 1 ≠ 0 := by simpa using add_nat_ne_zero_of hb 0
  have hβ2 : β + 2 ≠ 0 := by
    have := add_nat_ne_zero_of hb 1; push_cast at this; intro h; apply this; linear_combination h
  have hβk : β + 2 + k ≠ 0 := by
    have := add_nat_ne_zero_of hb (k + 1); push_cast at this
    intro h; apply this; linear_combination h
  have hQ := ascPochhammer_eval_ne_zero_of_ne_neg (a := β + 2)
    (by have := ne_neg_shift hb 1; intro n h; exact this n (by push_cast; linear_combination h)) k
  have hP3 : (ascPochhammer ℂ k).eval (α + 2) =
      (ascPochhammer ℂ k).eval (α + 1) * (α + 1 + k) / (α + 1) := by
    rw [eq_div_iff hα]
    have h1 := ascPochhammer_succ_eval_left (α + 1) k
    have h2 := ascPochhammer_succ_eval k (α + 1)
    rw [show α + 1 + 1 = α + 2 by ring] at h1
    linear_combination h2 - h1
  have hQ3 : (ascPochhammer ℂ k).eval (β + 3) =
      (ascPochhammer ℂ k).eval (β + 2) * (β + 2 + k) / (β + 2) := by
    rw [eq_div_iff hβ2]
    have h1 := ascPochhammer_succ_eval_left (β + 2) k
    have h2 := ascPochhammer_succ_eval k (β + 2)
    rw [show β + 2 + 1 = β + 3 by ring] at h1
    linear_combination h2 - h1
  have hf : (k ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  simp only [kummerTerm]
  rw [ascPochhammer_succ_eval k (α + 1), ascPochhammer_succ_eval_left (β + 1) k,
    show β + 1 + 1 = β + 2 by ring, ascPochhammer_succ_eval k (β + 2), hP3, hQ3,
    Nat.factorial_succ, pow_succ]
  push_cast
  field_simp
  ring

/-- `M(0, β, z) = 1`. -/
theorem kummerM_zero_left (β z : ℂ) : kummerM 0 β z = 1 := by
  rw [kummerM_eq_tsum, tsum_eq_single 0]
  · simp [kummerTerm]
  · intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp [kummerTerm, ascPochhammer_succ_eval_left]

/-- The first step: `1 = M(1, a + 1, z) − (z/(a + 1)) M(1, a + 2, z)`. -/
theorem kummerM_first_step {a : ℂ} (ha : ∀ n : ℕ, a + 1 ≠ -n) (z : ℂ) :
    kummerM 0 a z = kummerM 1 (a + 1) z + (-z / (a + 1)) * kummerM 1 (a + 2) z := by
  refine tsum_eq_add_mul_shift (summable_kummerTerm _ _ _) (summable_kummerTerm _ _ _)
    (summable_kummerTerm _ _ _) _ (by simp [kummerTerm]) fun k => ?_
  have ha1 : a + 1 ≠ 0 := by simpa using add_nat_ne_zero_of ha 0
  have hQ := ascPochhammer_eval_ne_zero_of_ne_neg (a := a + 2)
    (by have := ne_neg_shift ha 1; intro n h; exact this n (by push_cast; linear_combination h)) k
  have hf : (k ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  simp only [kummerTerm]
  rw [ascPochhammer_succ_eval_left (0 : ℂ) k, ascPochhammer_succ_eval_left (a + 1) k,
    show a + 1 + 1 = a + 2 by ring, ascPochhammer_eval_one, ascPochhammer_eval_one,
    Nat.factorial_succ, pow_succ]
  push_cast
  field_simp
  ring

/-! ### The tails -/

/-- `Mₙ = M(⌈n/2⌉, a + n, z)`. -/
noncomputable def gaussM (a z : ℂ) (n : ℕ) : ℂ := kummerM (((n + 1) / 2 : ℕ) : ℂ) (a + n) z

/-- The normalized partial numerators of 8.9.1: `e₂ = −z/(a + 1)`,
`e_{2m+2} = −(a + m) z/((a + 2m)(a + 2m + 1))`,
`e_{2m+3} = (m + 1) z/((a + 2m + 1)(a + 2m + 2))`. -/
noncomputable def gaussE (a z : ℂ) (n : ℕ) : ℂ :=
  if n = 2 then -z / (a + 1)
  else if n % 2 = 0 then -(a + ((n / 2 - 1 : ℕ) : ℂ)) * z / ((a + n - 2) * (a + n - 1))
  else ((n / 2 : ℕ) : ℂ) * z / ((a + n - 2) * (a + n - 1))

theorem gaussE_odd (a z : ℂ) (m : ℕ) :
    gaussE a z (2 * m + 3) = (m + 1) * z / ((a + 2 * m + 1) * (a + 2 * m + 2)) := by
  simp only [gaussE, show 2 * m + 3 ≠ 2 by omega, show (2 * m + 3) % 2 = 1 by omega,
    show (2 * m + 3) / 2 = m + 1 by omega, ↓reduceIte, one_ne_zero]
  push_cast
  ring_nf

theorem gaussE_even (a z : ℂ) (m : ℕ) :
    gaussE a z (2 * m + 4) = -(a + (m + 1)) * z / ((a + 2 * m + 2) * (a + 2 * m + 3)) := by
  simp only [gaussE, show 2 * m + 4 ≠ 2 by omega, show (2 * m + 4) % 2 = 0 by omega,
    show (2 * m + 4) / 2 - 1 = m + 1 by omega, ↓reduceIte]
  push_cast
  ring_nf

/-- **The tail relation** `M_{n−1} = Mₙ + e_{n+1} M_{n+1}`, `a ≠ −1, −2, …`. -/
theorem gaussM_rec {a : ℂ} (ha : ∀ k : ℕ, a ≠ -(k + 1)) (z : ℂ) (n : ℕ) :
    gaussM a z n = gaussM a z (n + 1) + gaussE a z (n + 2) * gaussM a z (n + 2) := by
  have ha1 : ∀ k : ℕ, a + 1 ≠ -k := fun k h => ha k (by linear_combination h)
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [gaussM, gaussE, ↓reduceIte]
      norm_num
      have := kummerM_first_step ha1 z
      simpa using this
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      -- `n = 2j + 2`: relation (A) with `α = j + 1`, `β = a + 2j + 2`
      have hb : ∀ k : ℕ, a + 2 * j + 2 ≠ -k := fun k h =>
        ha (k + 2 * j + 1) (by push_cast; linear_combination h)
      have h := kummerM_contig_A (j + 1 : ℂ) hb z
      rw [show j + 1 + (j + 1) = 2 * j + 2 by ring, show 2 * j + 2 + 2 = 2 * j + 4 by ring,
        gaussE_even]
      simp only [gaussM]
      rw [show (2 * j + 2 + 1) / 2 = j + 1 by omega, show (2 * j + 2 + 1 + 1) / 2 = j + 2 by omega,
        show (2 * j + 4 + 1) / 2 = j + 2 by omega]
      push_cast
      rw [show a + (2 * (j : ℂ) + 2) = a + 2 * j + 2 by ring,
        show a + (2 * (j : ℂ) + 2 + 1) = a + 2 * j + 2 + 1 by ring,
        show a + (2 * (j : ℂ) + 4) = a + 2 * j + 2 + 2 by ring,
        show ((j : ℂ) + 2) = (j : ℂ) + 1 + 1 by ring, h]
      ring_nf
  · -- `n = 2m + 1`: relation (B) with `α = m`, `β = a + 2m`
    have hb : ∀ k : ℕ, a + 2 * m + 1 ≠ -k := fun k h =>
      ha (k + 2 * m) (by push_cast; linear_combination h)
    have hα : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have h := kummerM_contig_B hα (β := a + 2 * m) hb z
    rw [show 2 * m + 1 + 2 = 2 * m + 3 by ring, gaussE_odd]
    simp only [gaussM]
    rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1 + 1 + 1) / 2 = m + 1 by omega,
      show (2 * m + 3 + 1) / 2 = m + 2 by omega]
    push_cast
    rw [show a + (2 * (m : ℂ) + 1) = a + 2 * m + 1 by ring,
      show a + (2 * (m : ℂ) + 1 + 1) = a + 2 * m + 2 by ring,
      show a + (2 * (m : ℂ) + 3) = a + 2 * m + 3 by ring, h]
    ring_nf

/-! ### Tails of a continued fraction (generic) -/

/-- The tail map from level `N`: `tailw N k w = a_{N+1}/(b_{N+1} + ⋯ a_{N+k}/(b_{N+k} + w))`. -/
noncomputable def tailw (a b : ℕ → ℂ) (N : ℕ) : ℕ → ℂ → ℂ
  | 0, w => w
  | k + 1, w => tailw a b N k (a (N + k + 1) / (b (N + k + 1) + w))

theorem cfw_add_tailw (a b : ℕ → ℂ) (N : ℕ) : ∀ k w, cfw a b (N + k) w = cfw a b N (tailw a b N k w)
  | 0, w => rfl
  | k + 1, w => by
    show cfw a b (N + k) (a (N + k + 1) / (b (N + k + 1) + w)) = _
    rw [cfw_add_tailw a b N k]
    rfl

/-- **Contraction of the tails**: if `|aₙ| ≤ 1/8` and `bₙ = 1` beyond `N`, the tail maps keep the
disk `|u| ≤ 1/2` and contract it by `1/2` per level. -/
theorem tailw_contract {a b : ℕ → ℂ} {N : ℕ} (ha : ∀ n, N < n → ‖a n‖ ≤ 1 / 8)
    (hb : ∀ n, N < n → b n = 1) : ∀ (k : ℕ) (u v : ℂ), ‖u‖ ≤ 1 / 2 → ‖v‖ ≤ 1 / 2 →
      ‖tailw a b N k u‖ ≤ 1 / 2 ∧ ‖tailw a b N k u - tailw a b N k v‖ ≤ (1 / 2) ^ k * ‖u - v‖ := by
  intro k
  induction k with
  | zero => intro u v hu _; exact ⟨by simpa [tailw] using hu, by simp [tailw]⟩
  | succ k ih =>
    intro u v hu hv
    have hn : N < N + k + 1 := by omega
    have h1u : 1 / 2 ≤ ‖1 + u‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-u); rw [sub_neg_eq_add, norm_neg, norm_one] at this
      linarith
    have h1v : 1 / 2 ≤ ‖1 + v‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-v); rw [sub_neg_eq_add, norm_neg, norm_one] at this
      linarith
    have hu0 : 1 + u ≠ 0 := fun h => by rw [h, norm_zero] at h1u; linarith
    have hv0 : 1 + v ≠ 0 := fun h => by rw [h, norm_zero] at h1v; linarith
    set c := a (N + k + 1) with hc
    have hcn : ‖c‖ ≤ 1 / 8 := ha _ hn
    have hσ : ∀ w : ℂ, 1 / 2 ≤ ‖1 + w‖ → ‖c / (1 + w)‖ ≤ 1 / 4 := by
      intro w hw
      rw [norm_div, div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg c]
    have hdiff : c / (1 + u) - c / (1 + v) = c * (v - u) / ((1 + u) * (1 + v)) := by
      field_simp; ring
    have hσd : ‖c / (1 + u) - c / (1 + v)‖ ≤ 1 / 2 * ‖u - v‖ := by
      rw [hdiff, norm_div, norm_mul, norm_mul, norm_sub_rev v u,
        div_le_iff₀ (by positivity)]
      have : 1 / 4 ≤ ‖1 + u‖ * ‖1 + v‖ := by nlinarith
      nlinarith [norm_nonneg (u - v), norm_nonneg c]
    show ‖tailw a b N k (c / (b (N + k + 1) + u))‖ ≤ 1 / 2 ∧
      ‖tailw a b N k (c / (b (N + k + 1) + u)) - tailw a b N k (c / (b (N + k + 1) + v))‖ ≤
        (1 / 2) ^ (k + 1) * ‖u - v‖
    rw [hb _ hn]
    obtain ⟨h1, h2⟩ := ih (c / (1 + u)) (c / (1 + v)) (by linarith [hσ u h1u])
      (by linarith [hσ v h1v])
    refine ⟨h1, h2.trans ?_⟩
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left hσd (by positivity)

/-- The approximant is continuous in the tail value where no denominator vanishes. -/
theorem continuousAt_cfw (a b : ℕ → ℂ) : ∀ (n : ℕ) (w : ℂ), CfNonzero a b n w →
    ContinuousAt (cfw a b n) w
  | 0, w, _ => by show ContinuousAt (fun w => b 0 + w) w; fun_prop
  | n + 1, w, h => by
    have hc : ContinuousAt (fun w => a (n + 1) / (b (n + 1) + w)) w :=
      continuousAt_const.div (continuousAt_const.add continuousAt_id) h.1
    have e : cfw a b (n + 1) = cfw a b n ∘ fun w => a (n + 1) / (b (n + 1) + w) := rfl
    rw [e]
    exact ContinuousAt.comp (f := fun w => a (n + 1) / (b (n + 1) + w))
      (continuousAt_cfw a b n _ h.2) hc

/-! ### Asymptotics -/

/-- `|eₙ| ≤ 8|z|/n` for `n ≥ max(4, 2|a| + 4)`. -/
theorem norm_gaussE_le (a z : ℂ) {n : ℕ} (hn4 : 4 ≤ n) (hna : 2 * ‖a‖ + 4 ≤ n) :
    ‖gaussE a z n‖ ≤ 8 * ‖z‖ / n := by
  have hn2 : n ≠ 2 := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd1 : (n : ℝ) / 2 ≤ ‖a + n - 2‖ := by
    have h := norm_natCast_add_ge a (n - 2)
    push_cast [Nat.cast_sub (show 2 ≤ n by omega)] at h
    rw [show a + (n : ℂ) - 2 = a + ((n : ℂ) - 2) by ring]
    linarith
  have hd2 : (n : ℝ) / 2 ≤ ‖a + n - 1‖ := by
    have h := norm_natCast_add_ge a (n - 1)
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at h
    rw [show a + (n : ℂ) - 1 = a + ((n : ℂ) - 1) by ring]
    linarith
  have key : ∀ num : ℂ, ‖num‖ ≤ 2 * n * ‖z‖ →
      ‖num / ((a + n - 2) * (a + n - 1))‖ ≤ 8 * ‖z‖ / n := by
    intro num hnum
    rw [norm_div, norm_mul]
    calc ‖num‖ / (‖a + n - 2‖ * ‖a + n - 1‖) ≤ (2 * n * ‖z‖) / ((n / 2) * (n / 2)) :=
          div_le_div₀ (by positivity) hnum (by positivity)
            (mul_le_mul hd1 hd2 (by positivity) (norm_nonneg _))
      _ = 8 * ‖z‖ / n := by field_simp; ring
  have hra : ‖a‖ ≤ n := by linarith [norm_nonneg a]
  simp only [gaussE, hn2, ↓reduceIte]
  split_ifs with hpar
  · rw [neg_mul, neg_div]
    rw [norm_neg]
    refine key _ ?_
    rw [norm_mul]
    have hc : ‖a + ((n / 2 - 1 : ℕ) : ℂ)‖ ≤ ‖a‖ + n := by
      calc ‖a + ((n / 2 - 1 : ℕ) : ℂ)‖ ≤ ‖a‖ + ‖((n / 2 - 1 : ℕ) : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖a‖ + n := by
          rw [Complex.norm_natCast]
          have : n / 2 - 1 ≤ n := by omega
          have : ((n / 2 - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
          linarith
    nlinarith [norm_nonneg z]
  · refine key _ ?_
    rw [norm_mul, Complex.norm_natCast]
    have : ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n 2
    nlinarith [norm_nonneg z]

theorem tendsto_gaussE (a z : ℂ) : Tendsto (gaussE a z) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (8 * ‖z‖))
  filter_upwards [eventually_ge_atTop (max 4 ⌈2 * ‖a‖ + 4⌉₊)] with n hn
  refine norm_gaussE_le a z (le_of_max_le_left hn) ?_
  exact (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hn)

/-- `⌈n/2⌉ = (n + 1)/2` satisfies `n ≤ 2⌈n/2⌉ ≤ n + 1`. -/
theorem two_mul_half_ceil (n : ℕ) :
    (n : ℝ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) ∧ 2 * (((n + 1) / 2 : ℕ) : ℝ) ≤ n + 1 := by
  constructor
  · have : n ≤ 2 * ((n + 1) / 2) := by omega
    exact_mod_cast this
  · have : 2 * ((n + 1) / 2) ≤ n + 1 := by omega
    exact_mod_cast this

/-- `(⌈n/2⌉ + j)/(a + n + j) → 1/2`. -/
theorem tendsto_half_factor (a : ℂ) (j : ℕ) :
    Tendsto (fun n : ℕ => ((((n + 1) / 2 : ℕ) : ℂ) + j) / (a + n + j)) atTop (𝓝 (1 / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (2 * (1 + j + ‖a‖)))
  filter_upwards [eventually_ge_atTop (⌈2 * ‖a‖⌉₊ + 1)] with n hn
  have hn' : 2 * ‖a‖ + 1 ≤ (n : ℝ) :=
    by have := Nat.le_ceil (2 * ‖a‖); have : ((⌈2 * ‖a‖⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
       push_cast at this; linarith
  have hnpos : (0 : ℝ) < n := by linarith [norm_nonneg a]
  have hden : (n : ℝ) / 2 ≤ ‖a + n + j‖ := by
    have h := norm_natCast_add_ge a (n + j)
    push_cast at h
    rw [show a + (n : ℂ) + j = a + ((n : ℂ) + j) by ring]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hden0 : a + n + j ≠ 0 := fun h => by
    rw [h, norm_zero] at hden; linarith
  obtain ⟨h1, h2⟩ := two_mul_half_ceil n
  set c : ℝ := (((n + 1) / 2 : ℕ) : ℝ) with hc
  have heq : ((((n + 1) / 2 : ℕ) : ℂ) + j) / (a + n + j) - 1 / 2 =
      ((2 * c - n : ℝ) + j - a) / (2 * (a + n + j)) := by
    rw [hc]; push_cast; field_simp; ring
  rw [heq, norm_div, norm_mul, Complex.norm_two]
  have hnum : ‖((2 * c - n : ℝ) : ℂ) + j - a‖ ≤ 1 + j + ‖a‖ := by
    calc ‖((2 * c - n : ℝ) : ℂ) + j - a‖ ≤ ‖((2 * c - n : ℝ) : ℂ)‖ + ‖(j : ℂ)‖ + ‖a‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ 1 + j + ‖a‖ := by
          rw [Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
            abs_of_nonneg (by linarith)]
          linarith
  calc ‖((2 * c - n : ℝ) : ℂ) + j - a‖ / (2 * ‖a + n + j‖) ≤ (1 + j + ‖a‖) / (2 * (n / 2)) :=
        div_le_div₀ (by positivity) hnum (by positivity) (by linarith)
    _ = 2 * (1 + j + ‖a‖) / n / 2 := by field_simp
    _ ≤ 2 * (1 + j + ‖a‖) / n := by
        have : 0 ≤ 2 * (1 + j + ‖a‖) / n := by positivity
        linarith

/-- `(⌈n/2⌉)ⱼ/(a + n)ⱼ → 2^{−j}`. -/
theorem tendsto_poch_ratio (a : ℂ) (j : ℕ) :
    Tendsto (fun n : ℕ => (ascPochhammer ℂ j).eval (((n + 1) / 2 : ℕ) : ℂ) /
      (ascPochhammer ℂ j).eval (a + n)) atTop (𝓝 ((1 / 2) ^ j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := ih.mul (tendsto_half_factor a j)
    rw [← pow_succ] at h
    refine h.congr fun n => ?_
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm,
      show a + (n : ℂ) + j = a + n + j from rfl]

/-- `|(⌈n/2⌉)ⱼ| ≤ |(a + n)ⱼ|` for `n ≥ 2|a| + 1`. -/
theorem norm_poch_le (a : ℂ) {n : ℕ} (hn : 2 * ‖a‖ + 1 ≤ (n : ℝ)) (j : ℕ) :
    ‖(ascPochhammer ℂ j).eval (((n + 1) / 2 : ℕ) : ℂ)‖ ≤ ‖(ascPochhammer ℂ j).eval (a + n)‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul, norm_mul]
    refine mul_le_mul ih ?_ (norm_nonneg _) (norm_nonneg _)
    obtain ⟨-, h2⟩ := two_mul_half_ceil n
    have h := norm_natCast_add_ge a (n + j)
    push_cast at h
    rw [show ((((n + 1) / 2 : ℕ) : ℂ) + j) = (((n + 1) / 2 + j : ℕ) : ℂ) by push_cast; ring,
      Complex.norm_natCast, show a + (n : ℂ) + j = a + ((n : ℂ) + j) by ring]
    push_cast
    linarith

/-- **`Mₙ → e^{z/2}`**, by dominated convergence. -/
theorem tendsto_gaussM (a z : ℂ) : Tendsto (gaussM a z) atTop (𝓝 (cexp (z / 2))) := by
  have hexp : cexp (z / 2) = ∑' j : ℕ, (z / 2) ^ j / j ! := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rw [hexp]
  refine tendsto_tsum_of_dominated_convergence (f := fun n j => kummerTerm
    (((n + 1) / 2 : ℕ) : ℂ) (a + n) z j) (bound := fun j => ‖z‖ ^ j / j !)
    (Real.summable_pow_div_factorial ‖z‖) (fun j => ?_) ?_
  · have h := ((tendsto_poch_ratio a j).mul_const (z ^ j)).div_const (j ! : ℂ)
    rw [show (1 / 2 : ℂ) ^ j * z ^ j / (j ! : ℂ) = (z / 2) ^ j / (j ! : ℂ) by
      rw [← mul_pow, show (1 / 2 : ℂ) * z = z / 2 by ring]] at h
    exact h
  · filter_upwards [eventually_ge_atTop (⌈2 * ‖a‖ + 1⌉₊)] with n hn j
    have hn' : 2 * ‖a‖ + 1 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have hle := norm_poch_le a hn' j
    simp only [kummerTerm, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
    have hr : ‖(ascPochhammer ℂ j).eval (((n + 1) / 2 : ℕ) : ℂ)‖ /
        ‖(ascPochhammer ℂ j).eval (a + n)‖ ≤ 1 := by
      by_cases hP : ‖(ascPochhammer ℂ j).eval (a + n)‖ = 0
      · rw [hP, div_zero]; norm_num
      · rw [div_le_one (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hP))]; exact hle
    have hf : (0 : ℝ) < j ! := by exact_mod_cast Nat.factorial_pos j
    calc ‖(ascPochhammer ℂ j).eval (((n + 1) / 2 : ℕ) : ℂ)‖ /
          ‖(ascPochhammer ℂ j).eval (a + n)‖ * ‖z‖ ^ j / j !
        ≤ 1 * ‖z‖ ^ j / j ! := by gcongr
      _ = ‖z‖ ^ j / j ! := by rw [one_mul]

/-! ### The normalized continued fraction and its tails -/

/-- Normalized partial numerators: `a′₁ = 1`, `a′ₙ = eₙ` (`n ≥ 2`). -/
noncomputable def gcfA (a z : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else if n = 1 then 1 else gaussE a z n

/-- Normalized partial denominators: `b′₀ = 0`, `b′ₙ = 1`. -/
def gcfB (n : ℕ) : ℂ := if n = 0 then 0 else 1

/-- The tails `τₙ = e_{n+1} M_{n+1}/Mₙ`. -/
noncomputable def gaussTau (a z : ℂ) (n : ℕ) : ℂ :=
  gaussE a z (n + 1) * gaussM a z (n + 1) / gaussM a z n

theorem gaussM_zero (a z : ℂ) : gaussM a z 0 = 1 := by
  simp [gaussM, kummerM_zero_left]

theorem gaussM_one (a z : ℂ) : gaussM a z 1 = kummerM 1 (a + 1) z := by
  simp [gaussM]

section Tails

variable {a : ℂ} (ha : ∀ k : ℕ, a ≠ -(k + 1)) {z : ℂ} (hM : ∀ n, gaussM a z n ≠ 0)
include ha hM

theorem one_add_gaussTau (n : ℕ) :
    1 + gaussTau a z (n + 1) = gaussM a z n / gaussM a z (n + 1) := by
  have h := gaussM_rec ha z n
  have h1 := hM (n + 1)
  rw [gaussTau, eq_div_iff h1]
  field_simp
  linear_combination -h

theorem gcfA_div_tail (n : ℕ) :
    gcfA a z (n + 2) / (gcfB (n + 2) + gaussTau a z (n + 2)) = gaussTau a z (n + 1) := by
  have h := one_add_gaussTau ha hM (n + 1)
  simp only [gcfA, gcfB, show n + 2 ≠ 0 by omega, show n + 2 ≠ 1 by omega, ↓reduceIte]
  rw [h, gaussTau]
  have := hM (n + 1); have := hM (n + 2)
  field_simp

theorem cfw_gaussTau (n : ℕ) :
    cfw (gcfA a z) gcfB (n + 1) (gaussTau a z (n + 1)) = kummerM 1 (a + 1) z := by
  induction n with
  | zero =>
    have h := one_add_gaussTau ha hM 0
    simp only [zero_add] at h
    show gcfB 0 + gcfA a z 1 / (gcfB 1 + gaussTau a z 1) = _
    simp only [gcfA, gcfB, one_ne_zero, ↓reduceIte]
    rw [h, gaussM_zero, ← gaussM_one]
    have := hM 1
    field_simp
    ring
  | succ n ih =>
    show cfw (gcfA a z) gcfB (n + 1)
      (gcfA a z (n + 2) / (gcfB (n + 2) + gaussTau a z (n + 2))) = _
    rw [gcfA_div_tail ha hM, ih]

theorem cfNonzero_gaussTau (n : ℕ) :
    CfNonzero (gcfA a z) gcfB (n + 1) (gaussTau a z (n + 1)) := by
  induction n with
  | zero =>
    refine ⟨?_, trivial⟩
    have h := one_add_gaussTau ha hM 0
    simp only [gcfB, one_ne_zero, ↓reduceIte, zero_add] at h ⊢
    rw [h]
    exact div_ne_zero (hM 0) (hM 1)
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · have h := one_add_gaussTau ha hM (n + 1)
      simp only [gcfB, show n + 1 + 1 ≠ 0 by omega, ↓reduceIte]
      rw [h]
      exact div_ne_zero (hM _) (hM _)
    · show CfNonzero (gcfA a z) gcfB (n + 1)
        (gcfA a z (n + 2) / (gcfB (n + 2) + gaussTau a z (n + 2)))
      rw [gcfA_div_tail ha hM]
      exact ih

theorem gaussTau_eq_tailw (N : ℕ) : ∀ k, gaussTau a z (N + 1) =
    tailw (gcfA a z) gcfB (N + 1) k (gaussTau a z (N + 1 + k))
  | 0 => rfl
  | k + 1 => by
    show _ = tailw (gcfA a z) gcfB (N + 1) k (gcfA a z (N + 1 + k + 1) /
      (gcfB (N + 1 + k + 1) + gaussTau a z (N + 1 + (k + 1))))
    rw [show N + 1 + (k + 1) = (N + k) + 2 by ring, show N + 1 + k + 1 = (N + k) + 2 by ring,
      gcfA_div_tail ha hM, show N + k + 1 = N + 1 + k by ring]
    exact gaussTau_eq_tailw N k

end Tails

theorem tendsto_gaussTau (a z : ℂ) : Tendsto (gaussTau a z) atTop (𝓝 0) := by
  have hM := tendsto_gaussM a z
  have hM1 := hM.comp (tendsto_add_atTop_nat 1)
  have he1 := (tendsto_gaussE a z).comp (tendsto_add_atTop_nat 1)
  have h := (he1.mul hM1).div hM (Complex.exp_ne_zero _)
  rw [zero_mul, zero_div] at h
  exact h

/-- **Convergence of the normalized fraction** `1/(1 + e₂/(1 + e₃/(1 + ⋯)))` to `M(1, a + 1, z)`. -/
theorem gaussCF_converges {a : ℂ} (ha : ∀ k : ℕ, a ≠ -(k + 1)) {z : ℂ}
    (hM : ∀ n, gaussM a z n ≠ 0) :
    CfConverges (gcfA a z) gcfB (kummerM 1 (a + 1) z) := by
  have hev : ∀ᶠ n in atTop, ‖gaussE a z n‖ ≤ 1 / 8 ∧ ‖gaussTau a z n‖ ≤ 1 / 2 := by
    have h1 := (tendsto_gaussE a z).norm
    have h2 := (tendsto_gaussTau a z).norm
    rw [norm_zero] at h1 h2
    exact (h1.eventually (ge_mem_nhds (by norm_num))).and
      (h2.eventually (ge_mem_nhds (by norm_num)))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  set L := N0 + 1 with hL
  have hA : ∀ n, L < n → ‖gcfA a z n‖ ≤ 1 / 8 := fun n hn => by
    simp only [gcfA, show n ≠ 0 by omega, show n ≠ 1 by omega, ↓reduceIte]
    exact (hN0 n (by omega)).1
  have hB : ∀ n, L < n → gcfB n = 1 := fun n hn => by simp [gcfB, show n ≠ 0 by omega]
  -- the tails from level `L` converge to `τ_L`
  have htail : Tendsto (fun k => tailw (gcfA a z) gcfB L k 0) atTop
      (𝓝 (gaussTau a z L)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).mul_const (1 / 2 : ℝ))
    have hτ : ‖gaussTau a z (L + k)‖ ≤ 1 / 2 := (hN0 _ (by omega)).2
    obtain ⟨-, hc⟩ := tailw_contract hA hB k (gaussTau a z (L + k)) 0 hτ (by simp)
    rw [sub_zero] at hc
    have hrep := gaussTau_eq_tailw ha hM N0 k
    calc ‖tailw (gcfA a z) gcfB L k 0 - gaussTau a z L‖
        = ‖tailw (gcfA a z) gcfB L k (gaussTau a z (L + k)) - tailw (gcfA a z) gcfB L k 0‖ := by
          rw [norm_sub_rev, hL, hrep]
      _ ≤ (1 / 2) ^ k * ‖gaussTau a z (L + k)‖ := hc
      _ ≤ (1 / 2) ^ k * (1 / 2) := by gcongr
      _ = (2 ^ k)⁻¹ * 2⁻¹ := by rw [one_div, inv_pow]
  -- the head is continuous at `τ_L`
  have hcont := continuousAt_cfw (gcfA a z) gcfB L (gaussTau a z L)
    (cfNonzero_gaussTau ha hM N0)
  have hlim := hcont.tendsto.comp htail
  rw [hL, cfw_gaussTau ha hM N0, ← hL] at hlim
  have hconv : ∀ k, cfConv (gcfA a z) gcfB (k + L) =
      (cfw (gcfA a z) gcfB L ∘ fun k => tailw (gcfA a z) gcfB L k 0) k := fun k => by
    rw [cfConv, add_comm, cfw_add_tailw]; rfl
  exact (tendsto_add_atTop_iff_nat L).mp (hlim.congr fun k => (hconv k).symm)

/-! ### 8.9.1 -/

/-- The partial numerators of 8.9.1: `a₁ = 1`, `a₂ = −z`, `a_{2m+1} = m z`,
`a_{2m+2} = −(a + m) z` (`m ≥ 1`). -/
noncomputable def incGammaStarCFa (a z : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else if n = 1 then 1 else if n = 2 then -z
  else if n % 2 = 1 then ((n / 2 : ℕ) : ℂ) * z else -(a + ((n / 2 - 1 : ℕ) : ℂ)) * z

/-- The partial denominators of 8.9.1: `b₀ = 0`, `b₁ = 1`, `bₙ = a + n − 1` (`n ≥ 2`). -/
noncomputable def incGammaStarCFb (a : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else if n = 1 then 1 else a + n - 1

/-- **8.9.1 as a function of `z`**: the continued fraction converges to `M(1, a + 1, z) =
∑ zᵏ/(a + 1)ₖ`, for `a ≠ −1, −2, …` and every `z` with no `M(⌈n/2⌉, a + n, z)` zero. -/
theorem incGammaStarCF_converges {a : ℂ} (ha : ∀ k : ℕ, a ≠ -(k + 1)) {z : ℂ}
    (hM : ∀ n, gaussM a z n ≠ 0) :
    CfConverges (incGammaStarCFa a z) (incGammaStarCFb a) (kummerM 1 (a + 1) z) := by
  set e : ℕ → ℂ := fun n => if n = 0 then 1 else incGammaStarCFb a n with he
  have hb2 : ∀ n : ℕ, 2 ≤ n → a + n - 1 ≠ 0 := fun n hn h =>
    ha (n - 2) (by rw [Nat.cast_sub hn]; push_cast; linear_combination h)
  have heq := cfw_equiv (a := incGammaStarCFa a z) (b := incGammaStarCFb a) (a' := gcfA a z)
    (b' := gcfB) (e := e) (by simp [he])
    (fun n => by
      simp only [he, incGammaStarCFb]
      split_ifs with h0 h1 <;> first | exact one_ne_zero | exact hb2 n (by omega))
    (by simp [gcfB, incGammaStarCFb])
    (fun n => by simp [he, gcfB, incGammaStarCFb])
    (fun n => by
      rcases Nat.lt_or_ge n 2 with hn | hn
      · interval_cases n
        · simp [gcfA, incGammaStarCFa, he, incGammaStarCFb]
        · simp [gcfA, incGammaStarCFa, he, incGammaStarCFb, gaussE]; ring
      · obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m + 2 ∨ n = 2 * m + 3 :=
          ⟨(n - 2) / 2, by omega⟩
        · rw [show 2 * m + 2 + 1 = 2 * m + 3 by ring]
          simp only [gcfA, incGammaStarCFa, he, incGammaStarCFb,
            show 2 * m + 3 ≠ 0 by omega, show 2 * m + 3 ≠ 1 by omega,
            show 2 * m + 3 ≠ 2 by omega, show 2 * m + 2 ≠ 0 by omega,
            show 2 * m + 2 ≠ 1 by omega, show (2 * m + 3) % 2 = 1 by omega,
            show (2 * m + 3) / 2 = m + 1 by omega, ↓reduceIte]
          rw [gaussE_odd]
          push_cast
          ring
        · rw [show 2 * m + 3 + 1 = 2 * m + 4 by ring]
          simp only [gcfA, incGammaStarCFa, he, incGammaStarCFb,
            show 2 * m + 4 ≠ 0 by omega, show 2 * m + 4 ≠ 1 by omega,
            show 2 * m + 4 ≠ 2 by omega, show 2 * m + 3 ≠ 0 by omega,
            show 2 * m + 3 ≠ 1 by omega, show (2 * m + 4) % 2 = 0 by omega,
            show (2 * m + 4) / 2 - 1 = m + 1 by omega, ↓reduceIte]
          rw [gaussE_even]
          push_cast
          ring)
  have hconv : ∀ n, cfConv (incGammaStarCFa a z) (incGammaStarCFb a) n =
      cfConv (gcfA a z) gcfB n := fun n => by
    have := (heq n 0).1
    simp only [zero_div] at this
    exact this.symm
  exact (gaussCF_converges ha hM).congr fun n => (hconv n).symm

/-- `Γ(a + 1) e^z γ*(a, z) = M(1, a + 1, z)`, `a ≠ −1, −2, …`, `z ∉ (−∞, 0]`. -/
theorem Gamma_mul_exp_mul_incGammaStarCont {a : ℂ} (ha : ∀ k : ℕ, a ≠ -(k + 1)) {z : ℂ}
    (hz : z ∈ slitPlane) :
    Gamma (a + 1) * cexp z * incGammaStarCont a z = kummerM 1 (a + 1) z := by
  have hb : ∀ n : ℕ, a + 1 ≠ -n := fun n h => ha n (by linear_combination h)
  have hG := Complex.Gamma_ne_zero hb
  have hee : cexp z * cexp (-z) = 1 := by rw [← Complex.exp_add, add_neg_cancel, exp_zero]
  rw [dlmf_8_7_1 a hz, ← mul_assoc, mul_assoc (Gamma (a + 1)), hee, mul_one, ← tsum_mul_left,
    kummerM]
  refine tsum_congr fun k => ?_
  have hP := ascPochhammer_eval_ne_zero_of_ne_neg hb k
  have hk : (k ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  rw [ascPochhammer_eval_one, show a + k + 1 = (a + 1) + k by ring, Gamma_add_natCast_eq hb k]
  field_simp

/-- **DLMF 8.9.1**: `Γ(a + 1) e^z γ*(a, z) = 1/(1 − z/(a + 1 + z/(a + 2 − (a + 1)z/(a + 3 +
2z/(a + 4 − ⋯)))))`, `a ≠ −1, −2, …`, for `z ∉ (−∞, 0]` such that no `M(⌈n/2⌉, a + n, z)`
vanishes (the tails of the fraction are ratios of these). -/
theorem dlmf_8_9_1 {a : ℂ} (ha : ∀ k : ℕ, a ≠ -(k + 1)) {z : ℂ} (hz : z ∈ slitPlane)
    (hM : ∀ n, gaussM a z n ≠ 0) :
    CfConverges (incGammaStarCFa a z) (incGammaStarCFb a)
      (Gamma (a + 1) * cexp z * incGammaStarCont a z) := by
  rw [Gamma_mul_exp_mul_incGammaStarCont ha hz]
  exact incGammaStarCF_converges ha hM

end Azurite.DLMF
