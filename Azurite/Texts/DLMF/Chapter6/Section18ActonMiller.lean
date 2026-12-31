/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter6.Section18Acton

@[expose] public section

/-!
# DLMF §6.18(ii): Miller's algorithm for Acton's recurrence 6.18.2

"`A₀`, `B₀`, and `C₀` can be computed by Miller's algorithm (§3.6(iii)), starting with initial values `(A_N, B_N, C_N) = (1, 0, 0)`, say, where `N`
is an arbitrary large integer, and normalizing via `C₀ = 1/z`" (`dlmf_6_18_ii_miller`, `z > 0`: the normalized trial values converge to `A_n`,
`B_n`, `C_n` for every `n`; `dlmf_6_18_ii_miller_aux`: the values at `n = 0` converge to `g(z)`, `f(z)`).

Let `α, β, γ` be the ratios of the trial solution to `A_n, B_n, C_n`. A backward step replaces them by weighted means,
`α′ = (1−p)α + pγ`, `β′ = (1−q)β + qα′`, `γ′ = (1−r)γ + rβ′`, `p = zC_n/(2nA_{n−1})`, `q = zA_{n−1}/((2n−1)B_{n−1})`, `r = B_{n−1}/C_{n−1}`. By the
Cauchy–Schwarz inequality `q ≤ 2p`, `r ≤ (3/2)q`, and `p → 0`; then `(α−γ)² + (β−γ)²` decreases at each step by the factor `1 − r/16`
(`acton_energy`), which makes it `O(C_N^{1/32})`. `C_N` is smaller than every power of `1/N`, while the smallest of the three ratios
after the first step is at least a constant times `N^{−4}` of the largest: the ratios become equal.
-/

open Complex Set Filter Topology
open scoped Real

namespace Azurite.DLMF

/-- The trial solution of 6.18.2: `j` backward steps from `(A_N, B_N, C_N) = (1, 0, 0)`. -/
noncomputable def actonTrial (x : ℝ) (N : ℕ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (1, 0, 0)
  | j + 1 =>
    let n : ℝ := ((N - j : ℕ) : ℝ)
    let s := actonTrial x N j
    let a := s.1 + x / (2 * n) * s.2.2
    let b := (2 * n * s.2.1 + x * a) / (2 * n - 1)
    (a, b, s.2.2 + b)

/-- The trial values with index `n`. -/
noncomputable def actonTrialAt (x : ℝ) (N n : ℕ) : ℝ × ℝ × ℝ := actonTrial x N (N - n)

theorem actonTrialAt_pred (x : ℝ) {N n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ N) :
    (actonTrialAt x N (n - 1)).1 = (actonTrialAt x N n).1 + x / (2 * n) * (actonTrialAt x N n).2.2 ∧
    (actonTrialAt x N (n - 1)).2.1 = (2 * n * (actonTrialAt x N n).2.1 + x * (actonTrialAt x N (n - 1)).1) / (2 * n - 1) ∧
    (actonTrialAt x N (n - 1)).2.2 = (actonTrialAt x N n).2.2 + (actonTrialAt x N (n - 1)).2.1 := by
  have e1 : N - (n - 1) = N - n + 1 := by omega
  have e2 : N - (N - n) = n := by omega
  simp only [actonTrialAt, e1, actonTrial, e2, and_self]

/-- The energy bound against the lower bound `g ≥ aρ²/3`, `ρ^{−1} ≤ Y`. -/
theorem acton_energy_small {E a ρ η g Ck CN Y : ℝ} (M : ℕ) (ha : 0 < a) (hρ : 0 < ρ) (hη : 0 < η) (hCk : 0 < Ck)
    (hen : E ^ M * Ck ≤ (a ^ 2) ^ M * CN) (hg : a * ρ ^ 2 / 3 ≤ g) (hY : 1 ≤ ρ * Y) (hN : (9 * Y ^ 4) ^ M * CN < (η ^ 2) ^ M * Ck) :
    E ≤ (η * g) ^ 2 := by
  by_contra hcon
  push Not at hcon
  have h1 : a ^ 2 * (η ^ 2 * ρ ^ 4 / 9) ≤ E := by
    refine le_trans ?_ hcon.le
    calc a ^ 2 * (η ^ 2 * ρ ^ 4 / 9) = (η * (a * ρ ^ 2 / 3)) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have h2 : (a ^ 2) ^ M * ((η ^ 2 * ρ ^ 4 / 9) ^ M * Ck) ≤ (a ^ 2) ^ M * CN := by
    refine le_trans ?_ hen
    rw [← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 M) hCk.le
  have h3 := le_of_mul_le_mul_left h2 (by positivity)
  have h4 : η ^ 2 ≤ 9 * Y ^ 4 * (η ^ 2 * ρ ^ 4 / 9) := by
    have h5 : 1 ≤ (ρ * Y) ^ 4 := one_le_pow₀ hY
    calc η ^ 2 = η ^ 2 * 1 := (mul_one _).symm
      _ ≤ η ^ 2 * (ρ * Y) ^ 4 := by gcongr
      _ = _ := by ring
  have h6 : (η ^ 2) ^ M ≤ (9 * Y ^ 4) ^ M * (η ^ 2 * ρ ^ 4 / 9) ^ M := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h4 M
  refine absurd hN (not_lt.2 ?_)
  calc (η ^ 2) ^ M * Ck ≤ (9 * Y ^ 4) ^ M * (η ^ 2 * ρ ^ 4 / 9) ^ M * Ck := mul_le_mul_of_nonneg_right h6 hCk.le
    _ = (9 * Y ^ 4) ^ M * ((η ^ 2 * ρ ^ 4 / 9) ^ M * Ck) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- If the ratios are close at the index `k`, they are close at every `n ≤ k` to `γ_0`. -/
theorem RatioRec.close {p q r α β γ : ℕ → ℝ} {N : ℕ} (h : RatioRec p q r α β γ N) (hp : ∀ n, 1 ≤ n → p n ∈ Icc (0 : ℝ) 1)
    (hq : ∀ n, 1 ≤ n → q n ∈ Icc (0 : ℝ) 1) (hr : ∀ n, 1 ≤ n → r n ∈ Icc (0 : ℝ) 1) {k n : ℕ} (hk : k ≤ N) (hn : n ≤ k) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1 / 2) (hγ : 0 < γ k) (hE : (α k - γ k) ^ 2 + (β k - γ k) ^ 2 ≤ (η * γ k) ^ 2) :
    0 < γ 0 ∧ |α n - γ 0| ≤ 4 * η * γ 0 ∧ |β n - γ 0| ≤ 4 * η * γ 0 ∧ |γ n - γ 0| ≤ 4 * η * γ 0 := by
  have hηγ : 0 ≤ η * γ k := by positivity
  have b1 := abs_le.1 (abs_le_of_sq_le_sq (show (α k - γ k) ^ 2 ≤ (η * γ k) ^ 2 by linarith [sq_nonneg (β k - γ k)]) hηγ)
  have b2 := abs_le.1 (abs_le_of_sq_le_sq (show (β k - γ k) ^ 2 ≤ (η * γ k) ^ 2 by linarith [sq_nonneg (α k - γ k)]) hηγ)
  have hin := h.mem_Icc hp hq hr (k := k) (m := (1 - η) * γ k) (M := (1 + η) * γ k) hk
    ⟨⟨by linarith [b1.1], by linarith [b1.2]⟩, ⟨by linarith [b2.1], by linarith [b2.2]⟩, by linarith, by linarith⟩
  obtain ⟨-, -, z1, z2⟩ := hin 0 (Nat.zero_le _)
  obtain ⟨⟨y1, y2⟩, ⟨y3, y4⟩, y5, y6⟩ := hin n hn
  have z3 : γ k / 2 ≤ γ 0 := by nlinarith
  have z4 : 2 * η * γ k ≤ 4 * η * γ 0 := by nlinarith
  exact ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- The quantity in `acton_energy_small` tends to `0`. -/
theorem tendsto_acton_small {x : ℝ} (hx : 0 < x) (M : ℕ) (K : ℝ) :
    Tendsto (fun N : ℕ => (9 * (K * (N : ℝ) ^ 2) ^ 4) ^ M * actonCr x N) atTop (𝓝 0) := by
  have h := (tendsto_pow_mul_actonCr hx (8 * M)).const_mul ((9 * K ^ 4) ^ M)
  rw [mul_zero] at h
  refine h.congr fun N => ?_
  rw [pow_mul, ← mul_assoc, ← mul_pow]
  congr 2; ring

section

variable {x : ℝ} (hx : 0 < x)
include hx

/-- The ratios of the trial values to `A_n, B_n, C_n`. -/
theorem acton_ratioRec (N : ℕ) : RatioRec (actonP x) (actonQ x) (actonR x) (fun n => (actonTrialAt x N n).1 / actonAr x n)
    (fun n => (actonTrialAt x N n).2.1 / actonBr x n) (fun n => (actonTrialAt x N n).2.2 / actonCr x n) N := by
  have pos (n : ℕ) := acton_pos hx n
  refine ⟨fun n h1 h2 => ?_, fun n h1 h2 => ?_, fun n h1 h2 => ?_⟩ <;>
  · obtain ⟨t1, t2, t3⟩ := actonTrialAt_pred x h1 h2
    obtain ⟨-, -, -, w4, w5, w6⟩ := acton_weights hx h1
    obtain ⟨a, b, c⟩ := pos n
    obtain ⟨a', b', c'⟩ := pos (n - 1)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h1
    have hn2 : (0 : ℝ) < 2 * n - 1 := by linarith
    first
    | (rw [w4, actonP, t1]; field_simp)
    | (rw [w5, actonQ, t2]; field_simp)
    | (rw [w6, actonR, t3]; field_simp)

/-- The ratios agree in the limit. -/
theorem acton_ratios_close (n : ℕ) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) : ∀ᶠ N : ℕ in atTop,
    0 < (actonTrialAt x N 0).2.2 / actonCr x 0 ∧
    |(actonTrialAt x N n).1 / actonAr x n - (actonTrialAt x N 0).2.2 / actonCr x 0| ≤ 4 * η * ((actonTrialAt x N 0).2.2 / actonCr x 0) ∧
    |(actonTrialAt x N n).2.1 / actonBr x n - (actonTrialAt x N 0).2.2 / actonCr x 0| ≤ 4 * η * ((actonTrialAt x N 0).2.2 / actonCr x 0) ∧
    |(actonTrialAt x N n).2.2 / actonCr x n - (actonTrialAt x N 0).2.2 / actonCr x 0| ≤ 4 * η * ((actonTrialAt x N 0).2.2 / actonCr x 0) := by
  -- the index from which the weights are small
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((tendsto_actonP hx).eventually_lt_const (show (0 : ℝ) < 1 / 40 by norm_num))
  set k := max n (max n₀ 2)
  have hkn : n ≤ k := le_max_left _ _
  have hkn₀ : n₀ ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hk2 : 2 ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  have hCk := (acton_pos hx k).2.2
  set K := 1 + 4 / x ^ 2 with hK
  have hK0 : 0 < K := by positivity
  filter_upwards [(tendsto_acton_small hx 32 K).eventually_lt_const (show 0 < (η ^ 2) ^ 32 * actonCr x k by positivity),
    eventually_ge_atTop (k + 2)] with N hN hNk
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hrec := acton_ratioRec hx N
  have hAN := (acton_pos hx N).1
  have sα : (actonTrialAt x N N).1 / actonAr x N = 1 / actonAr x N := by simp only [actonTrialAt, Nat.sub_self, actonTrial]
  have sβ : (actonTrialAt x N N).2.1 / actonBr x N = 0 := by simp only [actonTrialAt, Nat.sub_self, actonTrial, zero_div]
  have sγ : (actonTrialAt x N N).2.2 / actonCr x N = 0 := by simp only [actonTrialAt, Nat.sub_self, actonTrial, zero_div]
  obtain ⟨α, hα⟩ : ∃ α : ℕ → ℝ, α = fun n => (actonTrialAt x N n).1 / actonAr x n := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℝ, β = fun n => (actonTrialAt x N n).2.1 / actonBr x n := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℕ → ℝ, γ = fun n => (actonTrialAt x N n).2.2 / actonCr x n := ⟨_, rfl⟩
  rw [← hα, ← hβ, ← hγ] at hrec
  rw [← congrFun hα N] at sα
  rw [← congrFun hβ N] at sβ
  rw [← congrFun hγ N] at sγ
  have w1 (n : ℕ) (hn : 1 ≤ n) := acton_weights_le_one hx hn
  have hrange := fun {m M : ℝ} {k : ℕ} (hk : k ≤ N) hk0 =>
    hrec.mem_Icc (fun n hn => (w1 n hn).1) (fun n hn => (w1 n hn).2.1) (fun n hn => (w1 n hn).2.2) (m := m) (M := M) (k := k) hk hk0
  -- the start
  have ha0 : 0 < 1 / actonAr x N := by positivity
  generalize 1 / actonAr x N = a at sα ha0
  -- the first step
  obtain ⟨c1, c2, c3⟩ := acton_weights_compare hx (show 2 ≤ N by omega)
  obtain ⟨⟨p0, p1⟩, ⟨q0, q1⟩, r0, r1⟩ := w1 N (by omega)
  have hpN : actonP x N < 1 / 40 := hn₀ N (by omega)
  set ρ := 1 / (1 + 4 * (N : ℝ) ^ 2 / x ^ 2) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hα1 : α (N - 1) = (1 - actonP x N) * a := by rw [hrec.hα N (by omega) le_rfl, sα, sγ]; ring
  have hβ1 : β (N - 1) = actonQ x N * α (N - 1) := by rw [hrec.hβ N (by omega) le_rfl, sβ]; ring
  have hγ1 : γ (N - 1) = actonR x N * β (N - 1) := by rw [hrec.hγ N (by omega) le_rfl, sγ]; ring
  have g1 : a / 2 ≤ α (N - 1) := by rw [hα1]; nlinarith
  have g2 : α (N - 1) ≤ a := by rw [hα1]; nlinarith
  have hq' : 2 / 3 * ρ ≤ actonQ x N := by linarith
  have g3 : 2 / 3 * ρ * (a / 2) ≤ β (N - 1) := by rw [hβ1]; exact mul_le_mul hq' g1 (by positivity) q0
  have hβ0 : 0 ≤ β (N - 1) := le_trans (by positivity) g3
  have hα0 : 0 ≤ α (N - 1) := le_trans (by positivity) g1
  have g4 : β (N - 1) ≤ α (N - 1) := by rw [hβ1]; exact mul_le_of_le_one_left hα0 q1
  have g5 : γ (N - 1) ≤ β (N - 1) := by rw [hγ1]; exact mul_le_of_le_one_left hβ0 r1
  set m := a * ρ ^ 2 / 3 with hm
  have hm0 : 0 < m := by positivity
  have g6 : m ≤ γ (N - 1) := by
    rw [hγ1]
    calc m = ρ * (2 / 3 * ρ * (a / 2)) := by rw [hm]; ring
      _ ≤ _ := mul_le_mul c3 g3 (by positivity) r0
  have hk1 := hrange (k := N - 1) (m := m) (M := a) (by omega) ⟨⟨by linarith, g2⟩, ⟨by linarith, by linarith⟩, g6, by linarith⟩ k (by omega)
  obtain ⟨-, -, hγk, -⟩ := hk1
  have hγk0 : 0 < γ k := hm0.trans_le hγk
  -- the energy
  have hen := hrec.energy_le (n₀ := k) (fun n => (acton_pos hx n).2.2) (fun n hn => by
      obtain ⟨-, -, -, -, -, w6⟩ := acton_weights hx hn
      rw [w6, div_mul_cancel₀ _ (acton_pos hx (n - 1)).2.2.ne']) (fun n hn => by
      obtain ⟨d1, d2, -⟩ := acton_weights_compare hx (show 2 ≤ n by omega)
      obtain ⟨⟨e0, e1⟩, ⟨f0, f1⟩, h0, h1⟩ := w1 n (by omega)
      have := hn₀ n (by omega)
      exact ⟨f0, by linarith, d1, e1, h0, d2⟩) (N - k) k le_rfl (by omega)
  have e1 : (α N - γ N) ^ 2 + (β N - γ N) ^ 2 = a ^ 2 := by rw [sα, sβ, sγ]; ring
  rw [e1] at hen
  obtain ⟨E, hE⟩ : ∃ E, E = (α k - γ k) ^ 2 + (β k - γ k) ^ 2 := ⟨_, rfl⟩
  rw [← hE] at hen
  have hE2 : E ≤ (η * γ k) ^ 2 := by
    have h3 : 1 ≤ ρ * (K * (N : ℝ) ^ 2) := by
      rw [hρ, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), one_mul, hK, add_mul, one_mul, div_mul_eq_mul_div]
      have : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hNR
      linarith
    exact acton_energy_small 32 ha0 hρ0 hη0 hCk hen hγk h3 hN
  rw [hE] at hE2
  have hfin := hrec.close (fun n hn => (w1 n hn).1) (fun n hn => (w1 n hn).2.1) (fun n hn => (w1 n hn).2.2) (show k ≤ N by omega) hkn hη0 hη1
    hγk0 hE2
  rwa [hα, hβ, hγ] at hfin

/-- The normalized trial values converge: `A`, `B`, `C` with index `n`. -/
theorem acton_miller_real (n : ℕ) :
    Tendsto (fun N => (actonTrialAt x N n).1 / (x * (actonTrialAt x N 0).2.2)) atTop (𝓝 (actonAr x n)) ∧
    Tendsto (fun N => (actonTrialAt x N n).2.1 / (x * (actonTrialAt x N 0).2.2)) atTop (𝓝 (actonBr x n)) ∧
    Tendsto (fun N => (actonTrialAt x N n).2.2 / (x * (actonTrialAt x N 0).2.2)) atTop (𝓝 (actonCr x n)) := by
  obtain ⟨hA, hB, hC⟩ := acton_pos hx n
  have hC0 : actonCr x 0 = 1 / x := by
    have h := (acton_initial (z := (x : ℂ)) (by simpa using hx)).2.2
    rw [← actonCr_eq] at h; exact_mod_cast h
  -- from ratios to values
  have key {t : ℕ → ℝ} {V : ℝ} (hV : 0 < V) (h : ∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ᶠ N : ℕ in atTop, 0 < (actonTrialAt x N 0).2.2 / actonCr x 0 ∧
      |t N / V - (actonTrialAt x N 0).2.2 / actonCr x 0| ≤ 4 * η * ((actonTrialAt x N 0).2.2 / actonCr x 0)) :
      Tendsto (fun N => t N / (x * (actonTrialAt x N 0).2.2)) atTop (𝓝 V) := by
    rw [Metric.tendsto_atTop']
    intro ε hε
    set η := min (1 / 4) (ε / (8 * V))
    have hη0 : 0 < η := by positivity
    have hη1 : η < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    have hηε : 4 * η * V < ε := by
      have h1 : η ≤ ε / (8 * V) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h1; linarith
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h η hη0 hη1)
    refine ⟨N₀, fun N hN => ?_⟩
    obtain ⟨g0, g1⟩ := hN₀ N hN.le
    rw [hC0, div_div_eq_mul_div, div_one, mul_comm] at g0 g1
    set g := x * (actonTrialAt x N 0).2.2
    rw [Real.dist_eq]
    have e : t N / g - V = V / g * (t N / V - g) := by field_simp
    rw [e, abs_mul, abs_of_pos (by positivity)]
    calc V / g * |t N / V - g| ≤ V / g * (4 * η * g) := by gcongr
      _ = 4 * η * V := by field_simp
      _ < ε := hηε
  exact ⟨key hA fun η h0 h1 => (acton_ratios_close hx n h0 h1).mono fun N h => ⟨h.1, h.2.1⟩,
    key hB fun η h0 h1 => (acton_ratios_close hx n h0 h1).mono fun N h => ⟨h.1, h.2.2.1⟩,
    key hC fun η h0 h1 => (acton_ratios_close hx n h0 h1).mono fun N h => ⟨h.1, h.2.2.2⟩⟩

end

/-- **DLMF §6.18(ii)**, Miller's algorithm for 6.18.2, `z > 0`: the backward recurrence from `(A_N, B_N, C_N) = (1, 0, 0)`, normalized by
`C₀ = 1/z`, converges to `A_n, B_n, C_n` for every `n`. -/
theorem dlmf_6_18_ii_miller {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Tendsto (fun N => (((actonTrialAt x N n).1 / (x * (actonTrialAt x N 0).2.2) : ℝ) : ℂ)) atTop (𝓝 (actonA n x)) ∧
    Tendsto (fun N => (((actonTrialAt x N n).2.1 / (x * (actonTrialAt x N 0).2.2) : ℝ) : ℂ)) atTop (𝓝 (actonB n x)) ∧
    Tendsto (fun N => (((actonTrialAt x N n).2.2 / (x * (actonTrialAt x N 0).2.2) : ℝ) : ℂ)) atTop (𝓝 (actonC n x)) := by
  obtain ⟨h1, h2, h3⟩ := acton_miller_real hx n
  rw [← actonAr_eq, ← actonBr_eq, ← actonCr_eq]
  exact ⟨(continuous_ofReal.tendsto _).comp h1, (continuous_ofReal.tendsto _).comp h2, (continuous_ofReal.tendsto _).comp h3⟩

/-- In particular the values with index `0` converge to `g(z) = A₀` and `f(z) = B₀`, `z > 0`. -/
theorem dlmf_6_18_ii_miller_aux {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N => (((actonTrialAt x N 0).1 / (x * (actonTrialAt x N 0).2.2) : ℝ) : ℂ)) atTop (𝓝 (auxG x)) ∧
    Tendsto (fun N => (((actonTrialAt x N 0).2.1 / (x * (actonTrialAt x N 0).2.2) : ℝ) : ℂ)) atTop (𝓝 (auxF x)) := by
  obtain ⟨h1, h2, -⟩ := dlmf_6_18_ii_miller hx 0
  obtain ⟨e1, e2, -⟩ := acton_initial (z := (x : ℂ)) (by simpa using hx)
  rw [e1, e2]; exact ⟨h1, h2⟩

end Azurite.DLMF
