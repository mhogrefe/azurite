/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section8
public import Azurite.Texts.DLMF.Chapter12.Section7
public import Azurite.Texts.DLMF.Chapter10.Section17Real
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

/-!
# DLMF 12.13.1–12.13.4, 12.13.6

* 12.13.1–12.13.4 are the Taylor series of `e^{∓¼z²}U(a, z)`, `e^{∓¼z²}V(a, z)` at `x` (12.8.9–12.8.12); they hold for all complex `a`, `x`, `y`.
* 12.13.6 (as corrected in DLMF V1.2.9): each of the three parts satisfies the recurrence `nLₙ = Lₙ₋₂ − zLₙ₋₁` of `Lₙ = U(n + ½, z)` (`dlmf_12_13_6`).
-/

open Complex Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

/-- `C(c, m)` for complex `c`. -/
theorem choose_eq_ascPochhammer (c : ℂ) (m : ℕ) : Ring.choose c m = (-1) ^ m * (ascPochhammer ℂ m).eval (-c) / m ! := by
  rw [← factorial_mul_choose_eq, mul_div_cancel_left₀ _ (by exact_mod_cast m.factorial_ne_zero)]

/-- Taylor's theorem for an entire function with known derivatives. -/
theorem hasSum_of_iteratedDeriv {f : ℂ → ℂ} (hf : Differentiable ℂ f) {x y : ℂ} {d : ℕ → ℂ} (h : ∀ m, iteratedDeriv m f x = d m) : HasSum (fun m : ℕ => y ^ m / m ! * d m) (f (x + y)) := by
  have := Complex.hasSum_taylorSeries_of_entire hf x (x + y)
  refine this.congr_fun fun m => ?_
  rw [h, add_sub_cancel_left, smul_eq_mul, smul_eq_mul]; ring

theorem differentiable_quarter_mul (σ : ℂ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Differentiable ℂ fun z => cexp (σ * (1 / 4 * z ^ 2)) * f z := by fun_prop

theorem exp_shift_pos (x y : ℂ) : cexp (1 / 2 * x * y + 1 / 4 * y ^ 2) * cexp (-(1 / 4 * (x + y) ^ 2)) = cexp (-(1 / 4 * x ^ 2)) := by rw [← Complex.exp_add]; congr 1; ring
theorem exp_shift_neg (x y : ℂ) : cexp (-(1 / 2 * x * y) - 1 / 4 * y ^ 2) * cexp (1 / 4 * (x + y) ^ 2) = cexp (1 / 4 * x ^ 2) := by rw [← Complex.exp_add]; congr 1; ring

/-- **DLMF 12.13.1**: `U(a, x + y) = e^{½xy+¼y²}∑ₘ(−y)ᵐ/m! U(a − m, x)`. -/
theorem dlmf_12_13_1 (a x y : ℂ) : HasSum (fun m : ℕ => cexp (1 / 2 * x * y + 1 / 4 * y ^ 2) * ((-y) ^ m / m ! * pcfU (a - m) x)) (pcfU a (x + y)) := by
  have hf : Differentiable ℂ fun z => cexp (-(1 / 4 * z ^ 2)) * pcfU a z := by have := (dlmf_12_2_i_entire a 0 0).1.1; fun_prop
  have h := (hasSum_of_iteratedDeriv hf (x := x) (y := y) fun m => dlmf_12_8_10 m a x).mul_left (cexp (1 / 2 * x * y + 1 / 4 * y ^ 2) * cexp (1 / 4 * x ^ 2))
  have e1 := exp_shift_pos x y
  have e2 := exp_quarter_mul x
  have e3 := exp_quarter_mul (x + y)
  have e4 : cexp (1 / 2 * x * y + 1 / 4 * y ^ 2) * cexp (1 / 4 * x ^ 2) = cexp (1 / 4 * (x + y) ^ 2) := by rw [← Complex.exp_add]; congr 1; ring
  have e5 : cexp (1 / 2 * x * y + 1 / 4 * y ^ 2) * cexp (1 / 4 * x ^ 2) * (cexp (-(1 / 4 * (x + y) ^ 2)) * pcfU a (x + y)) = pcfU a (x + y) := by rw [e4, ← mul_assoc, e3, one_mul]
  rw [e5] at h
  refine h.congr_fun fun m => ?_
  rw [neg_pow]
  linear_combination (-(cexp (1 / 2 * x * y + 1 / 4 * y ^ 2) * (y ^ m / m ! * (-1) ^ m * pcfU (a - m) x))) * e2

/-- **DLMF 12.13.2**: `U(a, x + y) = e^{−½xy−¼y²}∑ₘC(−a − ½, m)yᵐU(a + m, x)`. -/
theorem dlmf_12_13_2 (a x y : ℂ) : HasSum (fun m : ℕ => cexp (-(1 / 2 * x * y) - 1 / 4 * y ^ 2) * (Ring.choose (-a - 1 / 2) m * y ^ m * pcfU (a + m) x)) (pcfU a (x + y)) := by
  have hf : Differentiable ℂ fun z => cexp (1 / 4 * z ^ 2) * pcfU a z := by have := (dlmf_12_2_i_entire a 0 0).1.1; fun_prop
  have h := (hasSum_of_iteratedDeriv hf (x := x) (y := y) fun m => dlmf_12_8_9 m a x).mul_left (cexp (-(1 / 2 * x * y) - 1 / 4 * y ^ 2) * cexp (-(1 / 4 * x ^ 2)))
  have e2 := exp_quarter_mul x
  have e3 := exp_quarter_mul (x + y)
  have e4 : cexp (-(1 / 2 * x * y) - 1 / 4 * y ^ 2) * cexp (-(1 / 4 * x ^ 2)) = cexp (-(1 / 4 * (x + y) ^ 2)) := by rw [← Complex.exp_add]; congr 1; ring
  have e5 : cexp (-(1 / 2 * x * y) - 1 / 4 * y ^ 2) * cexp (-(1 / 4 * x ^ 2)) * (cexp (1 / 4 * (x + y) ^ 2) * pcfU a (x + y)) = pcfU a (x + y) := by
    rw [e4]; linear_combination pcfU a (x + y) * e3
  rw [e5] at h
  refine h.congr_fun fun m => ?_
  rw [choose_eq_ascPochhammer, show -(-a - 1 / 2) = 1 / 2 + a by ring]
  linear_combination (-(cexp (-(1 / 2 * x * y) - 1 / 4 * y ^ 2) * (y ^ m / m ! * ((-1) ^ m * (ascPochhammer ℂ m).eval (1 / 2 + a)) * pcfU (a + m) x))) * e2

/-- **DLMF 12.13.3**: `V(a, x + y) = e^{½xy+¼y²}∑ₘC(a − ½, m)yᵐV(a − m, x)`. -/
theorem dlmf_12_13_3 (a x y : ℂ) : HasSum (fun m : ℕ => cexp (1 / 2 * x * y + 1 / 4 * y ^ 2) * (Ring.choose (a - 1 / 2) m * y ^ m * pcfV (a - m) x)) (pcfV a (x + y)) := by
  have hf : Differentiable ℂ fun z => cexp (-(1 / 4 * z ^ 2)) * pcfV a z := by have := (dlmf_12_2_i_entire a 0 0).1.2.1; fun_prop
  have h := (hasSum_of_iteratedDeriv hf (x := x) (y := y) fun m => dlmf_12_8_12 m a x).mul_left (cexp (1 / 2 * x * y + 1 / 4 * y ^ 2) * cexp (1 / 4 * x ^ 2))
  have e2 := exp_quarter_mul x
  have e3 := exp_quarter_mul (x + y)
  have e4 : cexp (1 / 2 * x * y + 1 / 4 * y ^ 2) * cexp (1 / 4 * x ^ 2) = cexp (1 / 4 * (x + y) ^ 2) := by rw [← Complex.exp_add]; congr 1; ring
  have e5 : cexp (1 / 2 * x * y + 1 / 4 * y ^ 2) * cexp (1 / 4 * x ^ 2) * (cexp (-(1 / 4 * (x + y) ^ 2)) * pcfV a (x + y)) = pcfV a (x + y) := by rw [e4, ← mul_assoc, e3, one_mul]
  rw [e5] at h
  refine h.congr_fun fun m => ?_
  rw [choose_eq_ascPochhammer, show -(a - 1 / 2) = 1 / 2 - a by ring]
  linear_combination (-(cexp (1 / 2 * x * y + 1 / 4 * y ^ 2) * (y ^ m / m ! * ((-1) ^ m * (ascPochhammer ℂ m).eval (1 / 2 - a)) * pcfV (a - m) x))) * e2

/-- **DLMF 12.13.4**: `V(a, x + y) = e^{−½xy−¼y²}∑ₘyᵐ/m! V(a + m, x)`. -/
theorem dlmf_12_13_4 (a x y : ℂ) : HasSum (fun m : ℕ => cexp (-(1 / 2 * x * y) - 1 / 4 * y ^ 2) * (y ^ m / m ! * pcfV (a + m) x)) (pcfV a (x + y)) := by
  have hf : Differentiable ℂ fun z => cexp (1 / 4 * z ^ 2) * pcfV a z := by have := (dlmf_12_2_i_entire a 0 0).1.2.1; fun_prop
  have h := (hasSum_of_iteratedDeriv hf (x := x) (y := y) fun m => dlmf_12_8_11 m a x).mul_left (cexp (-(1 / 2 * x * y) - 1 / 4 * y ^ 2) * cexp (-(1 / 4 * x ^ 2)))
  have e2 := exp_quarter_mul x
  have e3 := exp_quarter_mul (x + y)
  have e4 : cexp (-(1 / 2 * x * y) - 1 / 4 * y ^ 2) * cexp (-(1 / 4 * x ^ 2)) = cexp (-(1 / 4 * (x + y) ^ 2)) := by rw [← Complex.exp_add]; congr 1; ring
  have e5 : cexp (-(1 / 2 * x * y) - 1 / 4 * y ^ 2) * cexp (-(1 / 4 * x ^ 2)) * (cexp (1 / 4 * (x + y) ^ 2) * pcfV a (x + y)) = pcfV a (x + y) := by
    rw [e4]; linear_combination pcfV a (x + y) * e3
  rw [e5] at h
  refine h.congr_fun fun m => ?_
  linear_combination (-(cexp (-(1 / 2 * x * y) - 1 / 4 * y ^ 2) * (y ^ m / m ! * pcfV (a + m) x))) * e2

/-! ### 12.13.6 -/

/-- `Dₙ(z) = U(−n − ½, z)`: `D_{n+2} = zD_{n+1} − (n + 1)Dₙ`, `D₁ = zD₀`. -/
theorem pcfD_rec (z : ℂ) : (∀ n : ℕ, pcfU (-((n + 2 : ℕ) : ℂ) - 1 / 2) z = z * pcfU (-((n + 1 : ℕ) : ℂ) - 1 / 2) z - (n + 1) * pcfU (-(n : ℂ) - 1 / 2) z) ∧ pcfU (-((1 : ℕ) : ℂ) - 1 / 2) z = z * pcfU (-((0 : ℕ) : ℂ) - 1 / 2) z := by
  constructor
  · intro n
    have h := pcfU_three_term (-((n + 1 : ℕ) : ℂ) - 1 / 2) z
    rw [show -((n + 1 : ℕ) : ℂ) - 1 / 2 - 1 = -((n + 2 : ℕ) : ℂ) - 1 / 2 by push_cast; ring, show -((n + 1 : ℕ) : ℂ) - 1 / 2 + 1 = -(n : ℂ) - 1 / 2 by push_cast; ring] at h
    push_cast at h ⊢; linear_combination -h
  · have h := pcfU_three_term (-((0 : ℕ) : ℂ) - 1 / 2) z
    rw [show -((0 : ℕ) : ℂ) - 1 / 2 - 1 = -((1 : ℕ) : ℂ) - 1 / 2 by push_cast; ring] at h
    push_cast at h ⊢; linear_combination -h

/-- The terms of the finite sum in 12.13.6 (`0` for `2m + 1 > n`). -/
noncomputable def pcfErfT (D : ℕ → ℂ) (n m : ℕ) : ℂ := if 2 * m + 1 ≤ n then D (n - 2 * m - 1) / (m ! * (n - 2 * m - 1)! * (n - m)) else 0

/-- The finite sum in 12.13.6 satisfies `(n + 2)Q_{n+2} = Qₙ + zQ_{n+1}`. -/
theorem pcfErfQ_rec {D : ℕ → ℂ} {z : ℂ} (hD : ∀ n, D (n + 2) = z * D (n + 1) - (n + 1) * D n) (hD1 : D 1 = z * D 0) (n : ℕ) : (n + 2) * ∑ m ∈ Finset.range (n + 3), pcfErfT D (n + 2) m = ∑ m ∈ Finset.range (n + 3), pcfErfT D n m + z * ∑ m ∈ Finset.range (n + 3), pcfErfT D (n + 1) m := by
  set α : ℕ → ℂ := fun m => if 2 * m + 1 ≤ n + 1 then D (n + 1 - 2 * m) / (m ! * (n - 2 * m)! * (n + 1 - m)) else 0 with hα
  set β : ℕ → ℂ := fun m => if 2 * m + 1 ≤ n + 1 then ((n - 2 * m : ℕ) : ℂ) * D (n - 2 * m - 1) / (m ! * (n - 2 * m)! * (n + 1 - m)) else 0 with hβ
  -- `zT_{n+1,m} = α_m + β_m`
  have h1 (m : ℕ) : z * pcfErfT D (n + 1) m = α m + β m := by
    simp only [pcfErfT, hα, hβ]
    split_ifs with h
    · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * m + j := ⟨n - 2 * m, by omega⟩
      rw [show 2 * m + j + 1 - 2 * m - 1 = j by omega, show 2 * m + j + 1 - 2 * m = j + 1 by omega, show 2 * m + j - 2 * m = j by omega]
      have hz : z * D j = D (j + 1) + j * D (j - 1) := by
        rcases j with _ | j
        · rw [zero_add, hD1]; push_cast; ring
        · rw [show j + 1 + 1 = j + 2 by ring, hD j, Nat.add_sub_cancel]; push_cast; ring
      rw [← mul_div_assoc, hz]; push_cast; ring
    · ring
  -- `(n + 2)T_{n+2,m+1} = α_{m+1} + β_m + T_{n,m}`, `(n + 2)T_{n+2,0} = α₀`
  have h2 (m : ℕ) : (n + 2) * pcfErfT D (n + 2) (m + 1) = α (m + 1) + β m + pcfErfT D n m := by
    simp only [pcfErfT, hα, hβ]
    rcases Nat.lt_or_ge n (2 * m + 1) with h | h
    · rw [ite_eq_right (show ¬2 * (m + 1) + 1 ≤ n + 2 by omega), ite_eq_right (show ¬2 * (m + 1) + 1 ≤ n + 1 by omega), ite_eq_right (show ¬2 * m + 1 ≤ n by omega)]
      split_ifs with h3
      · rw [show n - 2 * m = 0 by omega]; push_cast; ring
      · ring
    · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * m + 1 + j := ⟨n - (2 * m + 1), by omega⟩
      rw [ite_eq_left (show 2 * (m + 1) + 1 ≤ 2 * m + 1 + j + 2 by omega), ite_eq_left (show 2 * m + 1 ≤ 2 * m + 1 + j + 1 by omega), ite_eq_left (show 2 * m + 1 ≤ 2 * m + 1 + j by omega), show 2 * m + 1 + j + 2 - 2 * (m + 1) - 1 = j by omega, show 2 * m + 1 + j + 1 - 2 * (m + 1) = j by omega,
        show 2 * m + 1 + j - 2 * m = j + 1 by omega, Nat.add_sub_cancel]
      have hm : (m ! : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
      have hj : (j ! : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
      have a1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast m.succ_ne_zero
      have a2 : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast j.succ_ne_zero
      have a3 : ((m : ℂ) + j + 1) ≠ 0 := by exact_mod_cast (m + j).succ_ne_zero
      have a4 : ((m : ℂ) + j + 2) ≠ 0 := by exact_mod_cast (m + j + 1).succ_ne_zero
      have e1 : ((2 * m + 1 + j + 2 : ℕ) : ℂ) - ((m + 1 : ℕ) : ℂ) = m + j + 2 := by push_cast; ring
      have e2 : ((2 * m + 1 + j : ℕ) : ℂ) + 1 - ((m + 1 : ℕ) : ℂ) = m + j + 1 := by push_cast; ring
      have e3 : ((2 * m + 1 + j : ℕ) : ℂ) + 1 - (m : ℂ) = m + j + 2 := by push_cast; ring
      have e4 : ((2 * m + 1 + j : ℕ) : ℂ) - (m : ℂ) = m + j + 1 := by push_cast; ring
      rw [e1, e2, e3, e4, Nat.factorial_succ, Nat.factorial_succ]
      rcases j with _ | j
      · rw [ite_eq_right (by omega)]; push_cast at a3 a4 ⊢; field_simp; ring
      · rw [ite_eq_left (by omega), show 2 * m + 1 + (j + 1) - 2 * (m + 1) = j by omega, Nat.factorial_succ]
        have hj' : (j ! : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
        have a5 : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast j.succ_ne_zero
        push_cast at a2 a3 a4 ⊢; field_simp; ring
  have h3 : (n + 2) * pcfErfT D (n + 2) 0 = α 0 := by
    simp only [pcfErfT, hα]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), show n + 2 - 2 * 0 - 1 = n + 1 by omega, show n + 1 - 2 * 0 = n + 1 by omega, show n - 2 * 0 = n by omega, Nat.factorial_succ]
    have hn : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have a1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have a2 : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast (n + 1).succ_ne_zero
    push_cast; field_simp; ring
  have hβl : β (n + 2) = 0 := by simp only [hβ]; exact ite_eq_right (by omega)
  have hTl : pcfErfT D n (n + 2) = 0 := by rw [pcfErfT]; exact ite_eq_right (by omega)
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_congr rfl fun m _ => h1 m, Finset.sum_add_distrib, Finset.sum_range_succ' _ (n + 2), Finset.sum_congr rfl fun m _ => h2 m, h3, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_range_succ (fun m => pcfErfT D n m) (n + 2), hTl, Finset.sum_range_succ β (n + 2), hβl, Finset.sum_range_succ' α (n + 2)]
  ring

/-- **DLMF 12.13.6** (V1.2.9): `U(n + ½, z) = (iⁿ√(π/2)/n!) erfc(z/√2)U(−n − ½, iz) − (−1)ⁿ∑_{m=0}^{⌊½n−½⌋}U(2m − n + ½, z)/(m!(n − 2m − 1)!(n − m))`; the sum is over `m < ⌊(n + 1)/2⌋`. -/
theorem dlmf_12_13_6 (n : ℕ) (z : ℂ) : pcfU (n + 1 / 2) z = I ^ n * √(π / 2) / n ! * erfc (z / (√2 : ℝ)) * pcfU (-n - 1 / 2) (I * z) -
    (-1) ^ n * ∑ m ∈ Finset.range ((n + 1) / 2), pcfU (2 * m - n + 1 / 2) z / (m ! * (n - 2 * m - 1)! * (n - m)) := by
  set T := pcfErfT (fun k => pcfU (-(k : ℂ) - 1 / 2) z) with hTd
  have hsum (n : ℕ) : ∑ m ∈ Finset.range ((n + 1) / 2), pcfU (2 * m - n + 1 / 2) z / (m ! * (n - 2 * m - 1)! * (n - m)) = ∑ m ∈ Finset.range (n + 1), T n m := by
    rw [← Finset.sum_subset (Finset.range_mono (show (n + 1) / 2 ≤ n + 1 by omega)) fun m _ hm => by
      rw [hTd, pcfErfT]; exact ite_eq_right (by have := Finset.mem_range.not.1 hm; omega)]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : 2 * m + 1 ≤ n := by have := Finset.mem_range.1 hm; omega
    rw [hTd, pcfErfT, ite_eq_left hm']
    obtain ⟨j, rfl⟩ : ∃ j, n = 2 * m + 1 + j := ⟨n - (2 * m + 1), by omega⟩
    rw [show 2 * m + 1 + j - 2 * m - 1 = j by omega, show (2 * (m : ℂ) - ((2 * m + 1 + j : ℕ) : ℂ) + 1 / 2) = -(j : ℂ) - 1 / 2 by push_cast; ring]
  have hext (n k : ℕ) : ∑ m ∈ Finset.range (n + 1), T n m = ∑ m ∈ Finset.range (n + 1 + k), T n m :=
    Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm => by rw [hTd, pcfErfT]; exact ite_eq_right (by have := Finset.mem_range.not.1 hm; omega)
  rw [hsum]
  set E := √(π / 2) * erfc (z / (√2 : ℝ)) with hE
  have hU0 : pcfU (1 / 2) z = cexp (1 / 4 * z ^ 2) * E := by rw [(dlmf_12_7_5 z).1, (dlmf_12_7_5 z).2, hE]; ring
  have hm (w : ℂ) : pcfU (-(1 / 2)) w = cexp (-(1 / 4 * w ^ 2)) := by rw [(dlmf_12_7_1 w).1, (dlmf_12_7_1 w).2]
  have hI : cexp (-(1 / 4 * (I * z) ^ 2)) = cexp (1 / 4 * z ^ 2) := by congr 1; rw [mul_pow, I_sq]; ring
  obtain ⟨r1, r2⟩ := pcfD_rec (I * z)
  have key : ∀ n : ℕ, (pcfU (n + 1 / 2) z = I ^ n / n ! * E * pcfU (-n - 1 / 2) (I * z) - (-1) ^ n * ∑ m ∈ Finset.range (n + 1), T n m) ∧
      pcfU ((n + 1 : ℕ) + 1 / 2) z = I ^ (n + 1) / (n + 1)! * E * pcfU (-((n + 1 : ℕ) : ℂ) - 1 / 2) (I * z) - (-1) ^ (n + 1) * ∑ m ∈ Finset.range (n + 1 + 1), T (n + 1) m := by
    intro n
    induction n with
    | zero =>
      have hT0 : T 0 0 = 0 := by rw [hTd, pcfErfT]; exact ite_eq_right (by omega)
      have hT1 : T 1 0 = pcfU (-(1 / 2)) z := by rw [hTd, pcfErfT, ite_eq_left (by omega)]; simp
      have hT1' : T 1 1 = 0 := by rw [hTd, pcfErfT]; exact ite_eq_right (by omega)
      have e0 : pcfU (-((0 : ℕ) : ℂ) - 1 / 2) (I * z) = cexp (1 / 4 * z ^ 2) := by rw [show -((0 : ℕ) : ℂ) - 1 / 2 = -(1 / 2) by push_cast; ring, hm, hI]
      constructor
      · rw [Finset.sum_range_one, hT0, e0, show ((0 : ℕ) : ℂ) + 1 / 2 = 1 / 2 by push_cast; ring, hU0]; simp; ring
      · have h := pcfU_three_term (1 / 2) z
        rw [show (1 / 2 : ℂ) - 1 = -(1 / 2) by ring, hU0] at h
        rw [zero_add, Finset.sum_range_succ, Finset.sum_range_one, hT1, hT1', r2, e0, show ((1 : ℕ) : ℂ) + 1 / 2 = 1 / 2 + 1 by push_cast; ring]
        simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
        linear_combination h - (cexp (1 / 4 * z ^ 2) * E * z) * I_sq
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h := pcfU_three_term ((n + 1 : ℕ) + 1 / 2) z
      rw [show ((n + 1 : ℕ) : ℂ) + 1 / 2 - 1 = n + 1 / 2 by push_cast; ring, show ((n + 1 : ℕ) : ℂ) + 1 / 2 + 1 = ((n + 1 + 1 : ℕ) : ℂ) + 1 / 2 by push_cast; ring, ih.1, ih.2, hext n 2, hext (n + 1) 1] at h
      have hQ := pcfErfQ_rec (D := fun k => pcfU (-(k : ℂ) - 1 / 2) z) (pcfD_rec z).1 (pcfD_rec z).2 n
      have hr := r1 n
      have hn2 : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast (n + 1).succ_ne_zero
      have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
      have hn : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      refine mul_left_cancel₀ hn2 ?_
      rw [show n + 1 + 1 = n + 2 by ring, hr]
      rw [show n + 1 + 1 = n + 2 by ring] at h
      have hf2 : ((n + 2)! : ℂ) = (n + 2) * ((n + 1) * n !) := by rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      have hf1 : ((n + 1)! : ℂ) = (n + 1) * n ! := by rw [Nat.factorial_succ]; push_cast; ring
      rw [hf1] at h
      rw [hf2]
      push_cast at h ⊢
      generalize pcfU (n + 2 + 1 / 2) z = X at h ⊢
      generalize pcfU (-(n + 1) - 1 / 2) (I * z) = Y at h ⊢
      generalize pcfU (-n - 1 / 2) (I * z) = Z at h ⊢
      generalize ∑ m ∈ Finset.range (n + 2 + 1), T (n + 2) m = q₂ at hQ ⊢
      generalize ∑ m ∈ Finset.range (n + 2 + 1), T (n + 1) m = q₁ at hQ h
      generalize ∑ m ∈ Finset.range (n + 2 + 1), T n m = q₀ at hQ h
      have e : (n + 2) * (I ^ (n + 2) / ((n + 2) * ((n + 1) * n !)) * E * (I * z * Y - (n + 1) * Z)) = -(I ^ (n + 1) / ((n + 1) * n !) * E * Y * z) + I ^ n / n ! * E * Z := by
        rw [pow_add I n 2, I_sq, pow_succ]; field_simp; ring
      linear_combination h + (-1) ^ n * hQ - e
  have := (key n).1
  rw [this, hE]; ring

end Azurite.DLMF
