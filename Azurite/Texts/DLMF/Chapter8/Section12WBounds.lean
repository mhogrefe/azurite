/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12WCoeff

@[expose] public section

/-!
# DLMF §8.12: bounds for `c_k` in the variable `w = ln λ`

The monomials `λ^a η^b μ^{−c}` of `qRep` have weight `2a + b − 2c ≤ −1` (`Good1`,
`allGood1_qRep`). With `λ = e^w`:

* for `ℜw ≥ 5`, `|ℑw| < 2π`: `|η|² ∈ [|λ|, 3|λ|]`, `|μ| ≥ |λ| − 1`, so each monomial is
  `O(|λ|^{−1/2})` (`evalMonW_bound_right`);
* for `ℜw ≤ −2`: `|η| ≥ 1`, `|μ| ≥ ½`, so each monomial is `O((1 + |ℑw|)^N)`
  (`evalMonW_bound_left`).

Hence `c_k(w) = O(e^{−ℜw/2})` on the right (`etaCW_bound_right`), polynomially bounded on the
left half-plane (`etaCW_bound_left`), and on every closed strip `|ℑw| ≤ 2π − δ`
(`etaCW_bound_strip`): `|c_k| ≤ C`, `|(e^w − 1) c_k| ≤ C (1 + e^{ℜw})^{1/2}`.
-/

open Complex Filter Topology Set Metric
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Weight `≤ −1` -/

/-- Weight `2a + b − 2c ≤ −1`, and a positive power of `η` only with a factor `λ`. -/
def Good1 (m : EMon) : Prop :=
  2 * (m.1 : ℤ) + m.2.1 + 1 ≤ 2 * m.2.2 ∧ (1 ≤ m.1 ∨ m.2.1 ≤ 0)

def AllGood1 (p : List (ℂ × EMon)) : Prop := ∀ x ∈ p, Good1 x.2

theorem allGood1_dMon {m : EMon} (hm : Good1 m) : AllGood1 (dMon m) := by
  obtain ⟨a, b, c⟩ := m
  obtain ⟨hw, hc⟩ := hm
  dsimp only at hw hc
  intro x hx
  simp only [dMon, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with hx | hx | hx
  · split_ifs at hx with ha
    · simp at hx
    · simp only [List.mem_singleton] at hx
      subst hx
      refine ⟨by dsimp only; push_cast at hw ⊢; omega, Or.inl (by dsimp only; omega)⟩
  · subst hx
    refine ⟨by dsimp only; omega, ?_⟩
    dsimp only
    rcases hc with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  · subst hx
    exact ⟨by dsimp only; push_cast at hw ⊢; omega, Or.inl (by dsimp only; omega)⟩

theorem allGood1_dE {p : List (ℂ × EMon)} (hp : AllGood1 p) : AllGood1 (dE p) := by
  intro x hx
  simp only [dE, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  exact allGood1_dMon (hp y hy) z hz

theorem allGood1_shiftE {p : List (ℂ × EMon)} (hp : AllGood1 p) : AllGood1 (shiftE p) := by
  intro x hx
  simp only [shiftE, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨hw, hc⟩ := hp y hy
  refine ⟨by dsimp only; omega, ?_⟩
  dsimp only
  rcases hc with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem allGood1_qRep : ∀ k : ℕ, AllGood1 (qRep k)
  | 0 => by
    intro x hx
    simp only [qRep, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact ⟨by norm_num, Or.inr (by norm_num)⟩
  | k + 1 => by
    intro x hx
    simp only [qRep, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact allGood1_shiftE (allGood1_dE (allGood1_qRep k)) x hx
    · exact ⟨by norm_num, Or.inr (by norm_num)⟩

/-! ### Sizes of `λ`, `η`, `μ` -/

theorem norm_evalMonW (a c : ℕ) (b : ℤ) (w : ℂ) :
    ‖evalMonW (a, b, c) w‖ =
      Real.exp w.re ^ a * ‖etaW w‖ ^ b * ‖cexp w - 1‖ ^ (-(c : ℤ)) := by
  rw [evalMonW]
  dsimp only
  rw [norm_mul, norm_mul, norm_pow, norm_zpow, norm_zpow, Complex.norm_exp]

theorem norm_etaW_sq {w : ℂ} (hw : w ∈ etaOm) : ‖etaW w‖ ^ 2 = 2 * ‖phiW w‖ := by
  rw [← norm_pow, etaW_sq hw, norm_mul, Complex.norm_ofNat]

/-- On the right: `e^u ≤ |η|² ≤ 3e^u`. -/
theorem norm_etaW_sq_right {w : ℂ} (hu : 4 < w.re) (hv : |w.im| < 2 * π) :
    Real.exp w.re ≤ ‖etaW w‖ ^ 2 ∧ ‖etaW w‖ ^ 2 ≤ 3 * Real.exp w.re := by
  rw [norm_etaW_sq (Or.inl hv)]
  have hε := norm_epsW_le hu hv
  have hE := Real.exp_pos w.re
  have h1 : ‖1 + w‖ ≤ Real.exp w.re / 2 := by
    rw [epsW, norm_mul, Complex.norm_exp, neg_re, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ hE] at hε
    linarith
  have he : ‖cexp w‖ = Real.exp w.re := Complex.norm_exp w
  have hφ : phiW w = cexp w - (1 + w) := by rw [phiW]; ring
  constructor
  · have := norm_sub_norm_le (cexp w) (1 + w)
    rw [hφ]; rw [he] at this; linarith
  · have := norm_sub_le (cexp w) (1 + w)
    rw [hφ]; rw [he] at this; linarith

theorem norm_exp_sub_one_ge (w : ℂ) : Real.exp w.re - 1 ≤ ‖cexp w - 1‖ := by
  have := norm_sub_norm_le (cexp w) 1
  rwa [Complex.norm_exp, norm_one] at this

theorem norm_exp_sub_one_ge' (w : ℂ) : 1 - Real.exp w.re ≤ ‖cexp w - 1‖ := by
  have := norm_sub_norm_le (1 : ℂ) (cexp w)
  rwa [Complex.norm_exp, norm_one, norm_sub_rev] at this

theorem norm_exp_sub_one_le (w : ℂ) : ‖cexp w - 1‖ ≤ Real.exp w.re + 1 := by
  have := norm_sub_le (cexp w) 1
  rwa [Complex.norm_exp, norm_one] at this

theorem exp_neg_two_le : Real.exp (-2) ≤ 1 / 3 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
  have := Real.add_one_le_exp (2 : ℝ)
  norm_num at this ⊢
  linarith

/-- On the left: `1 ≤ |η|² ≤ 4(1 + |w|)`. -/
theorem norm_etaW_sq_left {w : ℂ} (hu : w.re ≤ -2) :
    1 ≤ ‖etaW w‖ ^ 2 ∧ ‖etaW w‖ ^ 2 ≤ 4 * (1 + ‖w‖) := by
  rw [norm_etaW_sq (Or.inr (by linarith))]
  have hE : Real.exp w.re ≤ 1 / 3 := (Real.exp_le_exp.mpr hu).trans exp_neg_two_le
  have he : ‖cexp w‖ = Real.exp w.re := Complex.norm_exp w
  have hφ : phiW w = cexp w - (1 + w) := by rw [phiW]; ring
  constructor
  · have h1 : 1 ≤ ‖1 + w‖ := by
      have := Complex.abs_re_le_norm (1 + w)
      rw [add_re, one_re] at this
      have h2 : 1 ≤ |1 + w.re| := by rw [abs_of_nonpos (by linarith)]; linarith
      linarith
    have := norm_sub_norm_le (1 + w) (cexp w)
    rw [hφ, norm_sub_rev]; rw [he] at this; linarith
  · have := norm_sub_le (cexp w) (1 + w)
    have h2 : ‖1 + w‖ ≤ 1 + ‖w‖ := (norm_add_le _ _).trans (by rw [norm_one])
    rw [hφ]; rw [he] at this; linarith [Real.exp_pos w.re, norm_nonneg w]

/-! ### Monomials on the right -/

theorem evalMonW_bound_right {m : EMon} (hm : Good1 m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, 5 ≤ w.re → |w.im| < 2 * π →
      ‖evalMonW m w‖ ≤ C * Real.exp (-w.re / 2) := by
  obtain ⟨a, b, c⟩ := m
  obtain ⟨hwt, -⟩ := hm
  dsimp only at hwt
  refine ⟨Real.sqrt (8 ^ (b + 1).natAbs * 4 ^ c), Real.sqrt_nonneg _, fun w hu hv => ?_⟩
  have hu4 : 4 < w.re := by linarith
  obtain ⟨hs1, hs2⟩ := norm_etaW_sq_right hu4 hv
  set x := Real.exp w.re with hx
  have hx5 : 5 ≤ x := by
    have := Real.add_one_le_exp w.re
    linarith
  have hx0 : 0 < x := by linarith
  have hη0 : 0 < ‖etaW w‖ := by
    by_contra h
    have : ‖etaW w‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _)
    rw [this] at hs1
    norm_num at hs1
    linarith
  have hμ : x - 1 ≤ ‖cexp w - 1‖ := norm_exp_sub_one_ge w
  have hμ0 : 0 < ‖cexp w - 1‖ := by linarith
  set P := x ^ a * ‖etaW w‖ ^ (b + 1) * ‖cexp w - 1‖ ^ (-(c : ℤ)) with hP
  have hP0 : 0 ≤ P := by positivity
  have hPsq : P ^ 2 ≤ 8 ^ (b + 1).natAbs * 4 ^ c := by
    have h1 : P ^ 2 = x ^ (2 * a) * (‖etaW w‖ ^ 2) ^ (b + 1) * (‖cexp w - 1‖ ^ 2) ^ (-(c : ℤ)) := by
      rw [hP, mul_pow, mul_pow, zpow_sq_comm, zpow_sq_comm, ← pow_mul, mul_comm a 2]
    rw [h1]
    have hlarge := monomial_sq_le_large (t := 8 / 5 * x) (s := ‖etaW w‖ ^ 2)
      (u := ‖cexp w - 1‖ ^ 2) (by linarith) (by linarith) (by linarith) (by nlinarith)
      (a := a) (c := c) (b := b + 1) (by linarith)
    refine le_trans ?_ hlarge
    have hxt : x ^ (2 * a) ≤ (8 / 5 * x) ^ (2 * a) := by gcongr; linarith
    have hs0 : 0 < ‖etaW w‖ ^ 2 := by positivity
    have hu0 : 0 < ‖cexp w - 1‖ ^ 2 := by positivity
    have := zpow_pos hs0 (b + 1)
    have := zpow_pos hu0 (-(c : ℤ))
    gcongr
  have hmon : ‖evalMonW (a, b, c) w‖ * ‖etaW w‖ = P := by
    rw [norm_evalMonW, hP, zpow_add_one₀ hη0.ne']
    ring
  have hPle : P ≤ Real.sqrt (8 ^ (b + 1).natAbs * 4 ^ c) := Real.le_sqrt_of_sq_le hPsq
  have hηge : Real.exp (w.re / 2) ≤ ‖etaW w‖ := by
    have h1 : Real.exp (w.re / 2) ^ 2 = x := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    exact le_of_sq_le_sq (by rw [h1]; exact hs1) hη0.le
  have hexp : Real.exp (-w.re / 2) = (Real.exp (w.re / 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hexp, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  calc ‖evalMonW (a, b, c) w‖ * Real.exp (w.re / 2)
      ≤ ‖evalMonW (a, b, c) w‖ * ‖etaW w‖ := by gcongr
    _ = P := hmon
    _ ≤ _ := hPle

/-! ### Monomials on the left -/

theorem exp_mul_pow_le (n : ℕ) {d u : ℝ} (hd : 0 ≤ d) (hu : u ≤ 0) :
    Real.exp u * (d - u) ^ n ≤ n ! * Real.exp d := by
  have hy : 0 ≤ d - u := by linarith
  have h := Real.pow_div_factorial_le_exp (d - u) hy n
  rw [div_le_iff₀ (by positivity)] at h
  have he : Real.exp u * Real.exp (d - u) = Real.exp d := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp u * (d - u) ^ n
      ≤ Real.exp u * (Real.exp (d - u) * n !) := by gcongr
    _ = n ! * Real.exp d := by rw [← he]; ring

theorem evalMonW_bound_left {m : EMon} (hm : Good1 m) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ w : ℂ, w.re ≤ -2 →
      ‖evalMonW m w‖ ≤ C * (1 + |w.im|) ^ N := by
  obtain ⟨a, b, c⟩ := m
  obtain ⟨-, hc⟩ := hm
  dsimp only at hc
  set n := b.toNat with hn
  refine ⟨2 ^ c * 4 ^ n * (n ! * Real.exp 1 + 1), n, by positivity, fun w hu => ?_⟩
  obtain ⟨hs1, hs2⟩ := norm_etaW_sq_left hu
  set x := Real.exp w.re with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx3 : x ≤ 1 / 3 := (Real.exp_le_exp.mpr hu).trans exp_neg_two_le
  have hη1 : 1 ≤ ‖etaW w‖ := by
    have h0 := norm_nonneg (etaW w)
    nlinarith
  have hμ : 1 / 2 ≤ ‖cexp w - 1‖ := by
    have := norm_exp_sub_one_ge' w
    linarith
  have hμc : ‖cexp w - 1‖ ^ (-(c : ℤ)) ≤ 2 ^ c := by
    rw [zpow_neg, zpow_natCast, inv_le_comm₀ (by positivity) (by positivity), ← inv_pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) c
  have hμ0 : 0 ≤ ‖cexp w - 1‖ ^ (-(c : ℤ)) := by positivity
  have hv1 : 1 ≤ 1 + |w.im| := by linarith [abs_nonneg w.im]
  have hfac : (1 : ℝ) ≤ n ! * Real.exp 1 + 1 := by
    have : 0 ≤ (n ! : ℝ) * Real.exp 1 := by positivity
    linarith
  rw [norm_evalMonW]
  by_cases hb : b ≤ 0
  · -- nonpositive power of `η`
    have hn0 : n = 0 := by rw [hn]; exact Int.toNat_eq_zero.mpr hb
    have hηb : ‖etaW w‖ ^ b ≤ 1 := zpow_le_one_of_nonpos₀ hη1 hb
    have hxa : x ^ a ≤ 1 := pow_le_one₀ hx0.le (by linarith)
    have hηb0 : 0 ≤ ‖etaW w‖ ^ b := by positivity
    have hmain : x ^ a * ‖etaW w‖ ^ b * ‖cexp w - 1‖ ^ (-(c : ℤ)) ≤ 2 ^ c := by
      calc x ^ a * ‖etaW w‖ ^ b * ‖cexp w - 1‖ ^ (-(c : ℤ)) ≤ 1 * 1 * 2 ^ c := by gcongr
        _ = 2 ^ c := by ring
    refine hmain.trans ?_
    rw [hn0]; simp only [pow_zero, mul_one]
    exact le_mul_of_one_le_right (by positivity) (by rw [hn0] at hfac; exact hfac)
  · -- positive power: a factor `λ` is present
    push Not at hb
    have ha : 1 ≤ a := hc.resolve_right (by omega)
    have hbn : b = (n : ℤ) := by rw [hn]; exact (Int.toNat_of_nonneg hb.le).symm
    have hηb : ‖etaW w‖ ^ b ≤ (4 * (1 + ‖w‖)) ^ n := by
      rw [hbn, zpow_natCast]
      calc ‖etaW w‖ ^ n ≤ (‖etaW w‖ ^ 2) ^ n := by
            rw [← pow_mul]; exact pow_le_pow_right₀ hη1 (by omega)
        _ ≤ (4 * (1 + ‖w‖)) ^ n := by gcongr
    have hηb0 : 0 ≤ ‖etaW w‖ ^ b := by positivity
    have hxa : x ^ a ≤ x := by
      calc x ^ a ≤ x ^ 1 := pow_le_pow_of_le_one hx0.le (by linarith) ha
        _ = x := pow_one x
    have hmain : x ^ a * ‖etaW w‖ ^ b * ‖cexp w - 1‖ ^ (-(c : ℤ)) ≤
        x * (4 * (1 + ‖w‖)) ^ n * 2 ^ c := by gcongr
    have hnw : 1 + ‖w‖ ≤ (1 - w.re) * (1 + |w.im|) := by
      have := Complex.norm_le_abs_re_add_abs_im w
      rw [abs_of_nonpos (by linarith)] at this
      nlinarith [abs_nonneg w.im]
    have hpow := exp_mul_pow_le n (d := 1) (u := w.re) (by norm_num) (by linarith)
    have h1u : 0 ≤ 1 - w.re := by linarith
    calc x ^ a * ‖etaW w‖ ^ b * ‖cexp w - 1‖ ^ (-(c : ℤ))
        ≤ x * (4 * (1 + ‖w‖)) ^ n * 2 ^ c := hmain
      _ ≤ x * (4 * ((1 - w.re) * (1 + |w.im|))) ^ n * 2 ^ c := by gcongr
      _ = 2 ^ c * 4 ^ n * (x * (1 - w.re) ^ n) * (1 + |w.im|) ^ n := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ 2 ^ c * 4 ^ n * (n ! * Real.exp 1) * (1 + |w.im|) ^ n := by gcongr
      _ ≤ 2 ^ c * 4 ^ n * (n ! * Real.exp 1 + 1) * (1 + |w.im|) ^ n := by gcongr; linarith

/-! ### Linear combinations -/

theorem evalEW_bound_right {p : List (ℂ × EMon)} (hp : AllGood1 p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, 5 ≤ w.re → |w.im| < 2 * π →
      ‖evalEW p w‖ ≤ C * Real.exp (-w.re / 2) := by
  induction p with
  | nil => exact ⟨0, le_rfl, fun w _ _ => by simp [evalEW]⟩
  | cons x p ih =>
    obtain ⟨C₁, hC₁, h₁⟩ := evalMonW_bound_right (hp x List.mem_cons_self)
    obtain ⟨C₂, hC₂, h₂⟩ := ih fun y hy => hp y (List.mem_cons_of_mem _ hy)
    refine ⟨‖x.1‖ * C₁ + C₂, by positivity, fun w hu hv => ?_⟩
    rw [evalEW_cons, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (h₂ w hu hv))
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h₁ w hu hv) (norm_nonneg _)

theorem evalEW_bound_left {p : List (ℂ × EMon)} (hp : AllGood1 p) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ w : ℂ, w.re ≤ -2 →
      ‖evalEW p w‖ ≤ C * (1 + |w.im|) ^ N := by
  induction p with
  | nil => exact ⟨0, 0, le_rfl, fun w _ => by simp [evalEW]⟩
  | cons x p ih =>
    obtain ⟨C₁, N₁, hC₁, h₁⟩ := evalMonW_bound_left (hp x List.mem_cons_self)
    obtain ⟨C₂, N₂, hC₂, h₂⟩ := ih fun y hy => hp y (List.mem_cons_of_mem _ hy)
    refine ⟨‖x.1‖ * C₁ + C₂, max N₁ N₂, by positivity, fun w hu => ?_⟩
    have hw1 : 1 ≤ 1 + |w.im| := by linarith [abs_nonneg w.im]
    have hp1 : (1 + |w.im|) ^ N₁ ≤ (1 + |w.im|) ^ max N₁ N₂ :=
      pow_le_pow_right₀ hw1 (le_max_left _ _)
    have hp2 : (1 + |w.im|) ^ N₂ ≤ (1 + |w.im|) ^ max N₁ N₂ :=
      pow_le_pow_right₀ hw1 (le_max_right _ _)
    rw [evalEW_cons, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((h₁ w hu).trans (mul_le_mul_of_nonneg_left hp1 hC₁)) (norm_nonneg _)
    · exact (h₂ w hu).trans (mul_le_mul_of_nonneg_left hp2 hC₂)

/-! ### `c_k` -/

/-- **`c_k = O(λ^{−1/2})` on the right part of the strip.** -/
theorem etaCW_bound_right (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, 5 ≤ w.re → |w.im| < 2 * π →
      ‖etaCW K w‖ ≤ C * Real.exp (-w.re / 2) := by
  choose C hC0 hC using fun j => evalEW_bound_right (allGood1_qRep j)
  refine ⟨∑ j ∈ Finset.range (K + 1), ‖etaEps (K - j)‖ * C j,
    Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (hC0 j), fun w hu hv => ?_⟩
  have h0 : w ≠ 0 := fun h => by rw [h] at hu; norm_num at hu
  rw [etaCW_of_ne K h0, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC j w hu hv) (norm_nonneg _)

/-- **`c_k` on the left half-plane**: `O((1 + |ℑw|)^N)`. -/
theorem etaCW_bound_left (K : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ w : ℂ, w.re ≤ -2 →
      ‖etaCW K w‖ ≤ C * (1 + |w.im|) ^ N := by
  choose C N hC0 hC using fun j => evalEW_bound_left (allGood1_qRep j)
  refine ⟨∑ j ∈ Finset.range (K + 1), ‖etaEps (K - j)‖ * C j,
    (Finset.range (K + 1)).sup N,
    Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (hC0 j), fun w hu => ?_⟩
  have h0 : w ≠ 0 := fun h => by rw [h] at hu; norm_num at hu
  have hw1 : 1 ≤ 1 + |w.im| := by linarith [abs_nonneg w.im]
  rw [etaCW_of_ne K h0, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hC j w hu).trans ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw1 (Finset.le_sup hj)) (hC0 j)

theorem etaCW_bound_mid (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, -2 ≤ w.re → w.re ≤ 5 → |w.im| ≤ 2 * π - δ → ‖etaCW K w‖ ≤ C := by
  have hcomp : IsCompact (Icc (-2 : ℝ) 5 ×ℂ Icc (-(2 * π - δ)) (2 * π - δ)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hsub : (Icc (-2 : ℝ) 5 ×ℂ Icc (-(2 * π - δ)) (2 * π - δ)) ⊆ etaOm := by
    intro w hw
    left
    have := hw.2
    rw [mem_preimage, mem_Icc] at this
    rw [abs_lt]; constructor <;> linarith [this.1, this.2]
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn
    ((differentiableOn_etaCW K).continuousOn.mono hsub)
  refine ⟨max C 0, le_max_right _ _, fun w h1 h2 h3 => (hC w ?_).trans (le_max_left _ _)⟩
  exact ⟨⟨h1, h2⟩, by rw [mem_preimage, mem_Icc]; exact abs_le.mp h3⟩

/-- **`c_k` on a closed strip** `|ℑw| ≤ 2π − δ`: `|c_k| ≤ C` and
`|(e^w − 1) c_k| ≤ C (1 + e^{ℜw})^{1/2}`. -/
theorem etaCW_bound_strip (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, |w.im| ≤ 2 * π - δ →
      ‖etaCW K w‖ ≤ C ∧ ‖(cexp w - 1) * etaCW K w‖ ≤ C * Real.sqrt (1 + Real.exp w.re) := by
  obtain ⟨C₁, hC₁, h₁⟩ := etaCW_bound_right K
  obtain ⟨C₂', N, hC₂', h₂'⟩ := etaCW_bound_left K
  set C₂ := C₂' * (1 + 2 * π) ^ N with hC₂def
  have hC₂ : 0 ≤ C₂ := by positivity
  obtain ⟨C₃, hC₃, h₃⟩ := etaCW_bound_mid K hδ
  refine ⟨2 * C₁ + 2 * C₂ + (1 + Real.exp 5) * C₃, by positivity, fun w hv => ?_⟩
  have hv' : |w.im| < 2 * π := by linarith
  have hv'' : |w.im| ≤ 2 * π := hv'.le
  set x := Real.exp w.re with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hsq1 : 1 ≤ Real.sqrt (1 + x) := Real.one_le_sqrt.mpr (by linarith)
  have hμ : ‖cexp w - 1‖ ≤ x + 1 := norm_exp_sub_one_le w
  have hE5 : (0 : ℝ) < Real.exp 5 := Real.exp_pos 5
  rw [norm_mul]
  rcases le_or_gt 5 w.re with hu | hu
  · -- right
    have hc := h₁ w hu hv'
    have hx1 : 1 ≤ x := Real.one_le_exp (by linarith)
    have hhalf : Real.exp (-w.re / 2) = (Real.sqrt x)⁻¹ := by
      rw [hx, Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_neg]; congr 1; ring
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    have hle1 : Real.exp (-w.re / 2) ≤ 1 := by
      rw [hhalf]; exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hx1)
    constructor
    · calc ‖etaCW K w‖ ≤ C₁ * Real.exp (-w.re / 2) := hc
        _ ≤ C₁ * 1 := by gcongr
        _ ≤ _ := by nlinarith
    · have hkey : (x + 1) * (Real.sqrt x)⁻¹ ≤ 2 * Real.sqrt (1 + x) := by
        rw [← div_eq_mul_inv, div_le_iff₀ hsx]
        have h1 : Real.sqrt (1 + x) * Real.sqrt x = Real.sqrt ((1 + x) * x) := by
          rw [Real.sqrt_mul (by linarith)]
        have h2 : (x + 1) / 2 ≤ Real.sqrt ((1 + x) * x) := by
          rw [Real.le_sqrt' (by linarith)]; nlinarith
        nlinarith
      calc ‖cexp w - 1‖ * ‖etaCW K w‖ ≤ (x + 1) * (C₁ * Real.exp (-w.re / 2)) := by gcongr
        _ = C₁ * ((x + 1) * (Real.sqrt x)⁻¹) := by rw [hhalf]; ring
        _ ≤ C₁ * (2 * Real.sqrt (1 + x)) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg hC₂ (Real.sqrt_nonneg (1 + x)),
            mul_nonneg hC₃ (Real.sqrt_nonneg (1 + x))]
  · rcases le_or_gt w.re (-2) with hu2 | hu2
    · -- left
      have hc : ‖etaCW K w‖ ≤ C₂ := by
        refine (h₂' w hu2).trans ?_
        rw [hC₂def]
        gcongr
      have hx3 : x ≤ 1 / 3 := (Real.exp_le_exp.mpr hu2).trans exp_neg_two_le
      constructor
      · nlinarith
      · calc ‖cexp w - 1‖ * ‖etaCW K w‖ ≤ (x + 1) * C₂ := by gcongr
          _ ≤ 2 * C₂ * 1 := by nlinarith
          _ ≤ 2 * C₂ * Real.sqrt (1 + x) := by gcongr
          _ ≤ _ := by nlinarith [mul_nonneg hC₁ (Real.sqrt_nonneg (1 + x)),
              mul_nonneg hC₃ (Real.sqrt_nonneg (1 + x))]
    · -- middle
      have hc := h₃ w hu2.le hu.le hv
      have hx5 : x ≤ Real.exp 5 := Real.exp_le_exp.mpr hu.le
      constructor
      · nlinarith
      · calc ‖cexp w - 1‖ * ‖etaCW K w‖ ≤ (x + 1) * C₃ := by gcongr
          _ ≤ (1 + Real.exp 5) * C₃ * 1 := by nlinarith
          _ ≤ (1 + Real.exp 5) * C₃ * Real.sqrt (1 + x) := by gcongr
          _ ≤ _ := by nlinarith [mul_nonneg hC₁ (Real.sqrt_nonneg (1 + x)),
              mul_nonneg hC₂ (Real.sqrt_nonneg (1 + x))]

end Azurite.DLMF
