/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter6.Section18

@[expose] public section

/-!
# The ratio recursion behind Miller's algorithm for 6.18.2

A purely real lemma used in `Section18Acton.lean`: weighted means `α′ = (1−p)α + pγ`, `β′ = (1−q)β + qα′`, `γ′ = (1−r)γ + rβ′` with `q ≤ 2p`,
`r ≤ (3/2)q` and `q` small bring `α, β, γ` together: `(α−γ)² + (β−γ)²` decreases by the factor `1 − r/16` (`acton_energy`,
`RatioRec.energy_le`).
-/

open Complex Set MeasureTheory Filter Topology
open scoped Real

namespace Azurite.DLMF

/-! ### One step -/

/-- The energy decreases by `1 − r/16`. -/
theorem acton_energy {p q r : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 20) (hqp : q ≤ 2 * p) (hp : p ≤ 1) (hr0 : 0 ≤ r) (hr : r ≤ 3 / 2 * q) (u s : ℝ) :
    ((1 - p) * u - r * ((1 - q) * s + q * ((1 - p) * u))) ^ 2 + ((1 - r) * ((1 - q) * s + q * ((1 - p) * u))) ^ 2 ≤
      (1 - r / 16) * (u ^ 2 + s ^ 2) := by
  set U := (1 - p) * u with hU
  have h1 : (1 + q) * U ^ 2 ≤ u ^ 2 := by
    have h2 : (1 - p) ^ 2 ≤ (1 - q / 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h3 : (1 + q) * (1 - q / 2) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hq0 hq0]
    calc (1 + q) * U ^ 2 = (1 + q) * (1 - p) ^ 2 * u ^ 2 := by rw [hU]; ring
      _ ≤ (1 + q) * (1 - q / 2) ^ 2 * u ^ 2 := by gcongr
      _ ≤ 1 * u ^ 2 := by gcongr
      _ = _ := one_mul _
  have hr1 : 0 ≤ 1 - r / 16 := by linarith
  set W := 1 - 2 * r + 2 * r ^ 2 with hW
  have hrq : 0 ≤ r * q := mul_nonneg hr0 hq0
  have hW1 : W ≤ 1 := by rw [hW]; nlinarith
  have hW0 : 1 - 3 * q ≤ W := by rw [hW]; nlinarith [sq_nonneg r]
  have hqq : q ^ 2 ≤ q / 20 := by nlinarith
  have hWq : W * q ^ 2 ≤ q ^ 2 := mul_le_of_le_one_left (sq_nonneg q) hW1
  set P := (1 - r / 16) * (1 + q) - 1 + 2 * r * q - W * q ^ 2 with hP
  set Q := 2 * r * (1 - q) - 2 * W * q * (1 - q) with hQ
  set S := (1 - r / 16) - W * (1 - q) ^ 2 with hS
  have bP : 4 / 5 * q ≤ P := by rw [hP]; nlinarith
  have bS : 9 / 5 * q ≤ S := by
    have : W * (1 - q) ^ 2 ≤ (1 - q) ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hW1
    rw [hS]; nlinarith
  have hq1 : 0 ≤ 1 - q := by linarith
  have bQ : |Q| ≤ 2 * q := by
    have e : Q = 2 * ((r - W * q) * (1 - q)) := by rw [hQ]; ring
    have h4 : r - W * q ≤ q := by nlinarith
    have h5 : -q ≤ r - W * q := by nlinarith
    rw [e, abs_mul, abs_two, abs_mul, abs_of_nonneg hq1]
    have h6 : |r - W * q| ≤ q := abs_le.2 ⟨h5, h4⟩
    have h7 : |r - W * q| * (1 - q) ≤ q * 1 := mul_le_mul h6 (by linarith) hq1 hq0
    linarith
  have hform : 0 ≤ P * U ^ 2 + Q * (U * s) + S * s ^ 2 := by
    have h8 : -(2 * q * (|U| * |s|)) ≤ Q * (U * s) := by
      have := neg_abs_le (Q * (U * s))
      rw [abs_mul, abs_mul] at this
      have h9 := mul_le_mul_of_nonneg_right bQ (mul_nonneg (abs_nonneg U) (abs_nonneg s))
      linarith
    have h10 : 4 / 5 * q * U ^ 2 ≤ P * U ^ 2 := by gcongr
    have h11 : 9 / 5 * q * s ^ 2 ≤ S * s ^ 2 := by gcongr
    have h12 : 0 ≤ q * (4 / 5 * |U| ^ 2 - 2 * (|U| * |s|) + 9 / 5 * |s| ^ 2) :=
      mul_nonneg hq0 (by nlinarith [sq_nonneg (4 * |U| - 5 * |s|), sq_nonneg (|s|)])
    rw [sq_abs, sq_abs] at h12
    linarith
  have h13 : (1 - r / 16) * ((1 + q) * U ^ 2 + s ^ 2) ≤ (1 - r / 16) * (u ^ 2 + s ^ 2) := by gcongr
  refine le_trans ?_ h13
  have e : (1 - r / 16) * ((1 + q) * U ^ 2 + s ^ 2) - ((U - r * ((1 - q) * s + q * U)) ^ 2 + ((1 - r) * ((1 - q) * s + q * U)) ^ 2) =
      P * U ^ 2 + Q * (U * s) + S * s ^ 2 := by simp only [hP, hQ, hS, hW]; ring
  linarith

/-- The data of the ratio recursion, step `n → n − 1`, `n ≥ 1`. -/
structure RatioRec (p q r α β γ : ℕ → ℝ) (N : ℕ) : Prop where
  hα : ∀ n, 1 ≤ n → n ≤ N → α (n - 1) = (1 - p n) * α n + p n * γ n
  hβ : ∀ n, 1 ≤ n → n ≤ N → β (n - 1) = (1 - q n) * β n + q n * α (n - 1)
  hγ : ∀ n, 1 ≤ n → n ≤ N → γ (n - 1) = (1 - r n) * γ n + r n * β (n - 1)

theorem mean_mem {t a b m M : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (ha : a ∈ Icc m M) (hb : b ∈ Icc m M) : (1 - t) * a + t * b ∈ Icc m M :=
  ⟨by nlinarith [ha.1, hb.1, mul_nonneg h0 (sub_nonneg.2 hb.1), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ha.1)],
    by nlinarith [ha.2, hb.2, mul_nonneg h0 (sub_nonneg.2 hb.2), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ha.2)]⟩

/-- The range of the ratios shrinks. -/
theorem RatioRec.mem_Icc {p q r α β γ : ℕ → ℝ} {N : ℕ} (h : RatioRec p q r α β γ N) (hp : ∀ n, 1 ≤ n → p n ∈ Icc (0 : ℝ) 1)
    (hq : ∀ n, 1 ≤ n → q n ∈ Icc (0 : ℝ) 1) (hr : ∀ n, 1 ≤ n → r n ∈ Icc (0 : ℝ) 1) {m M : ℝ} {k : ℕ} (hk : k ≤ N)
    (hk0 : α k ∈ Icc m M ∧ β k ∈ Icc m M ∧ γ k ∈ Icc m M) : ∀ n ≤ k, α n ∈ Icc m M ∧ β n ∈ Icc m M ∧ γ n ∈ Icc m M := by
  have key : ∀ j ≤ k, α (k - j) ∈ Icc m M ∧ β (k - j) ∈ Icc m M ∧ γ (k - j) ∈ Icc m M := by
    intro j
    induction j with
    | zero => intro _; exact hk0
    | succ j ih =>
      intro hj
      obtain ⟨a, b, c⟩ := ih (by omega)
      have h1 : 1 ≤ k - j := by omega
      have h2 : k - j ≤ N := by omega
      have e : k - (j + 1) = k - j - 1 := by omega
      rw [e]
      have a' : α (k - j - 1) ∈ Icc m M := by rw [h.hα _ h1 h2]; exact mean_mem (hp _ h1).1 (hp _ h1).2 a c
      have b' : β (k - j - 1) ∈ Icc m M := by rw [h.hβ _ h1 h2]; exact mean_mem (hq _ h1).1 (hq _ h1).2 b a'
      exact ⟨a', b', by rw [h.hγ _ h1 h2]; exact mean_mem (hr _ h1).1 (hr _ h1).2 c b'⟩
  intro n hn
  have := key (k - n) (by omega)
  rwa [show k - (k - n) = n by omega] at this

theorem pow_32_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) : (1 - r / 16) ^ 32 ≤ 1 - r := by
  have h2 : 1 - r / 16 ≤ Real.exp (-(r / 16)) := by have := Real.add_one_le_exp (-(r / 16)); linarith
  have h3 : Real.exp (-(2 * r)) ≤ 1 - r := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
    refine le_trans ?_ (Real.add_one_le_exp (2 * r))
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
  calc (1 - r / 16) ^ 32 ≤ Real.exp (-(r / 16)) ^ 32 := pow_le_pow_left₀ (by linarith) h2 32
    _ = Real.exp (-(2 * r)) := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    _ ≤ _ := h3

/-- `E_k^{32}C_k ≤ E_N^{32}C_N`, `E = (α − γ)² + (β − γ)²`. -/
theorem RatioRec.energy_le {p q r α β γ c : ℕ → ℝ} {N n₀ : ℕ} (h : RatioRec p q r α β γ N) (hc : ∀ n, 0 < c n)
    (hcr : ∀ n, 1 ≤ n → c n = (1 - r n) * c (n - 1))
    (hb : ∀ n, n₀ < n → 0 ≤ q n ∧ q n ≤ 1 / 20 ∧ q n ≤ 2 * p n ∧ p n ≤ 1 ∧ 0 ≤ r n ∧ r n ≤ 3 / 2 * q n) :
    ∀ j k, n₀ ≤ k → k + j = N → ((α k - γ k) ^ 2 + (β k - γ k) ^ 2) ^ 32 * c k ≤ ((α N - γ N) ^ 2 + (β N - γ N) ^ 2) ^ 32 * c N := by
  intro j
  induction j with
  | zero => intro k _ hk; rw [show k = N by omega]
  | succ j ih =>
    intro k hk hkj
    refine le_trans ?_ (ih (k + 1) (by omega) (by omega))
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb (k + 1) (by omega)
    have h1 := h.hα (k + 1) (by omega) (by omega)
    have h2 := h.hβ (k + 1) (by omega) (by omega)
    have h3 := h.hγ (k + 1) (by omega) (by omega)
    have h4 := hcr (k + 1) (by omega)
    rw [Nat.add_sub_cancel] at h1 h2 h3 h4
    have he := acton_energy b1 b2 b3 b4 b5 b6 (α (k + 1) - γ (k + 1)) (β (k + 1) - γ (k + 1))
    set E := (α (k + 1) - γ (k + 1)) ^ 2 + (β (k + 1) - γ (k + 1)) ^ 2
    have e1 : (α k - γ k) ^ 2 + (β k - γ k) ^ 2 ≤ (1 - r (k + 1) / 16) * E := by
      refine le_trans (le_of_eq ?_) he
      rw [h3, h2, h1]; ring
    have hr2 : r (k + 1) ≤ 1 / 2 := by linarith
    have hck := (hc k).le
    have hE : 0 ≤ E := by positivity
    have e2 : ((α k - γ k) ^ 2 + (β k - γ k) ^ 2) ^ 32 ≤ (1 - r (k + 1) / 16) ^ 32 * E ^ 32 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) e1 32
    have hE32 : 0 ≤ E ^ 32 := pow_nonneg hE 32
    have e3 := pow_32_le b5 hr2
    generalize E ^ 32 = F at e2 hE32 ⊢
    generalize (1 - r (k + 1) / 16) ^ 32 = G at e2 e3
    rw [h4]
    calc _ ≤ G * F * c k := by gcongr
      _ ≤ (1 - r (k + 1)) * F * c k := by gcongr
      _ = _ := by ring

end Azurite.DLMF
