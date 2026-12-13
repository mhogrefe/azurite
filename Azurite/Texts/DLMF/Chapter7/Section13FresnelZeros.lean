/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section13FresnelSqrt
public import Azurite.Texts.DLMF.Chapter7.Section13Generic

@[expose] public section

/-!
# §7.13(iii): DLMF 7.13.5–7.13.7

This file enumerates the zeros `z_n` of `C` (resp. `S`) with `0 < ph z < π/4` by increasing
modulus, and proves
* `x_n = λ + (α² − 4α/π + 8/π²)/(8λ³) + O((1 + α)/λ⁵)`,
* `y_n = α/(2λ) + O(λ⁻³)`,

with `α = (2/π) ln(πλ)` and `λ = √(4n − 1)` for `C`, `λ = 2√n` for `S`. The argument is
`enum_generic` applied to the octant count (`fresnelC_card`, `fresnelS_card`) and the
localization (`fresnelC_loc`, `fresnelS_loc`, `fres_from_loc`).

**DLMF imprecisions** (`docs/dlmf_errata.md`):
* The `z_n` are the zeros in `0 < ph z < π/4`, not all first-quadrant zeros. The rest are the
  `i z̄_n` (`dlmf_7_13_iii_C_quadrant`, `dlmf_7_13_iii_S_quadrant`).
* The `λ⁻³` coefficient of `x_n` in 7.13.5 is printed as `α(απ − 4)/(8π)`. The correct
  coefficient is `(α² − 4α/π + 8/π²)/8`. The printed form misses `1/(π²λ³)`, which is
  `o(α²/λ³)`, so 7.13.5 holds only in the generalized sense (`dlmf_7_13_5_C_printed`,
  `dlmf_7_13_5_S_printed`).
-/

open Complex Filter Topology Set
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-- **Generic enumeration of the Fresnel zeros** (`δ = 1` for `C`, `δ = 0` for `S`). -/
theorem fres_enum {F : ℂ → ℂ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hcard : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ Z : Finset ℂ, (∀ u, u ∈ Z ↔
      (u.re ∈ Ioo 0 √(4 * N + (2 - δ)) ∧ u.im ∈ Ioo 0 √(4 * N + (2 - δ)) ∧ u.im < u.re) ∧
        F u = 0) ∧ (Z.card : ℝ) = N)
    (hloc : ∃ R K : ℝ, 8 ≤ R ∧ 0 ≤ K ∧ ∀ z : ℂ, 0 < z.im → z.im < z.re → R ≤ ‖z‖ → F z = 0 →
      ∃ k : ℤ, ‖z ^ 2 - ((4 * k - δ : ℝ) : ℂ) - (fresAlpha ‖z‖ : ℂ) * I +
        ((2 / π * arg z : ℝ) : ℂ) - (((2 / π ^ 2 : ℝ) : ℂ) - ((2 / π ^ 3 : ℝ) : ℂ) * I) / z ^ 2‖ ≤
          K / ‖z‖ ^ 4) :
    ∃ z : ℕ → ℂ, (∀ n, F (z n) = 0 ∧ 0 < (z n).im ∧ (z n).im < (z n).re) ∧
      (∀ w, F w = 0 → 0 < w.im → w.im < w.re → ∃! n, z n = w) ∧
      Monotone (fun n => ‖z n‖) ∧ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        |(z n).re - (√(4 * (n + 1) - δ) + (fresAlpha √(4 * (n + 1) - δ) ^ 2 -
          4 * fresAlpha √(4 * (n + 1) - δ) / π + 8 / π ^ 2) / (8 * √(4 * (n + 1) - δ) ^ 3))| ≤
            C * (1 + fresAlpha √(4 * (n + 1) - δ)) / √(4 * (n + 1) - δ) ^ 5 ∧
        |(z n).im - fresAlpha √(4 * (n + 1) - δ) / (2 * √(4 * (n + 1) - δ))| ≤
          80 / √(4 * (n + 1) - δ) ^ 3 := by
  classical
  obtain ⟨R, K, hR, hK, hl⟩ := hloc
  obtain ⟨R', hR'⟩ := fres_from_loc hK
  set P : Set ℂ := {v | F v = 0 ∧ 0 < v.im ∧ v.im < v.re} with hP
  set X : ℕ → ℝ := fun N => √(4 * N - 2 - δ) with hX
  set p : ℕ → ℝ := fun k => 4 * k - δ with hp
  set Q : ℂ → ℕ → Prop := fun v k =>
    |v.re - (√(4 * k - δ) + (fresAlpha √(4 * k - δ) ^ 2 - 4 * fresAlpha √(4 * k - δ) / π +
      8 / π ^ 2) / (8 * √(4 * k - δ) ^ 3))| ≤
        (8 * K + 300) * (1 + fresAlpha √(4 * k - δ)) / √(4 * k - δ) ^ 5 ∧
    |v.im - fresAlpha √(4 * k - δ) / (2 * √(4 * k - δ))| ≤ 80 / √(4 * k - δ) ^ 3 with hQ
  have hX2 : ∀ N : ℕ, 1 ≤ N → X N ^ 2 = 4 * N - 2 - δ := fun N hN => by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact Real.sq_sqrt (by linarith)
  obtain ⟨z, hzP, huniq, hmono, n₀, hQn⟩ := enum_generic (P := P) (r := fun v => v.re) (X := X)
    (p := p) (Q := Q)
    (fun v => by
      have := Complex.sq_norm v; rw [Complex.normSq_apply] at this; nlinarith [sq_nonneg v.im])
    (fun a b h => Real.sqrt_le_sqrt (by
      have : (a : ℝ) ≤ b := by exact_mod_cast h
      linarith))
    (fun N => Real.sqrt_nonneg _)
    (fun t => by
      refine ⟨⌈max t 0⌉₊ + 1, ?_⟩
      rw [hX2 _ (by omega)]
      have h1 := Nat.le_ceil (max t 0)
      have h2 := le_max_left t 0
      have h3 := le_max_right t 0
      push_cast
      linarith)
    (fun N hN => by rw [hX2 N hN]; simp only [hp]; linarith)
    (fun k => by simp only [hp]; push_cast; linarith)
    (fun v hv k N hN hk => by
      have hre : 0 < v.re := hv.2.1.trans hv.2.2
      simp only [hp] at hk
      show v.re < √(4 * N - 2 - δ) ↔ _
      rw [Real.lt_sqrt hre.le]
      obtain ⟨k1, k2⟩ := abs_le.1 hk
      constructor
      · intro h
        have : (k : ℝ) < N := by linarith
        exact_mod_cast (Nat.cast_lt.1 this : k < N)
      · intro h
        have : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast h
        push_cast at this
        linarith)
    (by
      obtain ⟨N₀, hN₀⟩ := hcard
      refine ⟨N₀ + 1, fun N hN => ?_⟩
      obtain ⟨Z, hZ, hc⟩ := hN₀ (N - 1) (by omega)
      have hN1 : ((N - 1 : ℕ) : ℝ) = N - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hXN : √(4 * ((N - 1 : ℕ) : ℝ) + (2 - δ)) = X N := by
        rw [hN1, hX]; congr 1; ring
      rw [hXN] at hZ
      have hset : {v | v ∈ P ∧ (fun v : ℂ => v.re) v < X N} = ↑Z := by
        ext v
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, hZ, hP, mem_Ioo]
        constructor
        · rintro ⟨⟨h0, h1, h2⟩, h3⟩
          exact ⟨⟨⟨h1.trans h2, h3⟩, ⟨h1, h2.trans h3⟩, h2⟩, h0⟩
        · rintro ⟨⟨⟨h1, h3⟩, ⟨h4, -⟩, h2⟩, h0⟩
          exact ⟨⟨h0, h4, h2⟩, h3⟩
      rw [hset, Set.ncard_coe_finset, hc, hN1]
      exact ⟨Z.finite_toSet, rfl⟩)
    (by
      refine ⟨max R R' ^ 2, fun v hv hS => ?_⟩
      obtain ⟨h0, h1, h2⟩ := hv
      have hRv : max R R' ≤ ‖v‖ :=
        (pow_le_pow_iff_left₀ (by linarith [le_max_left R R']) (norm_nonneg _) two_ne_zero).1 hS
      obtain ⟨k, hk⟩ := hl v h1 h2 ((le_max_left _ _).trans hRv) h0
      obtain ⟨hp0, hn, hr, hx, hy⟩ := hR' v (4 * k - δ) h1 h2 ((le_max_right _ _).trans hRv) hk
      have hk1 : 1 ≤ k := by
        by_contra hc; push Not at hc
        have : (k : ℝ) ≤ 0 := by exact_mod_cast (by omega : k ≤ 0)
        linarith
      refine ⟨k.toNat, by omega, ?_⟩
      have hkc : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
        have : ((k.toNat : ℤ)) = k := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      simp only [hp, hQ, hkc]
      exact ⟨hn, hr, hx, hy⟩)
  refine ⟨z, fun n => hzP n, fun w h0 h1 h2 => huniq w ⟨h0, h1, h2⟩, hmono, 8 * K + 300, n₀,
    fun n hn => ?_⟩
  have := hQn n hn
  simp only [hQ] at this
  push_cast at this
  exact this

/-- The printed coefficient `α(απ − 4)/(8π)` of 7.13.5 differs from the correct one by `1/π²`. -/
theorem fres_printed {x lam α B : ℝ} (hlam : 0 < lam)
    (h : |x - (lam + (α ^ 2 - 4 * α / π + 8 / π ^ 2) / (8 * lam ^ 3))| ≤ B) :
    |x - (lam + α * (α * π - 4) / (8 * π * lam ^ 3))| ≤ 1 / (π ^ 2 * lam ^ 3) + B := by
  have hπ := Real.pi_pos
  have e : x - (lam + α * (α * π - 4) / (8 * π * lam ^ 3)) =
      (x - (lam + (α ^ 2 - 4 * α / π + 8 / π ^ 2) / (8 * lam ^ 3))) + 1 / (π ^ 2 * lam ^ 3) := by
    field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (π ^ 2 * lam ^ 3))]
  linarith

theorem sqrt_four_mul (t : ℝ) : √(4 * t) = 2 * √t := by
  rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **DLMF 7.13.5–7.13.6** (`C`). The zeros `z_n = x_n + iy_n` of `C` with `0 < ph z < π/4`,
ordered by modulus, satisfy, with `λ = √(4n − 1)`, `α = (2/π) ln(πλ)`:
* `x_n = λ + (α² − 4α/π + 8/π²)/(8λ³) + O((1 + α)/λ⁵)`;
* the printed form `x_n = λ + α(απ − 4)/(8πλ³) + O(λ⁻³)`, i.e. up to `o(α²/λ³)`;
* `y_n = α/(2λ) + O(λ⁻³)`.

(`z n` is DLMF's `z_{n+1}`.) -/
theorem dlmf_7_13_5_C :
    ∃ z : ℕ → ℂ, (∀ n, fresnelC (z n) = 0 ∧ 0 < (z n).im ∧ (z n).im < (z n).re) ∧
      (∀ w, fresnelC w = 0 → 0 < w.im → w.im < w.re → ∃! n, z n = w) ∧
      Monotone (fun n => ‖z n‖) ∧ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        let lam := √(4 * (n + 1) - 1)
        let α := 2 / π * Real.log (π * lam)
        |(z n).re - (lam + (α ^ 2 - 4 * α / π + 8 / π ^ 2) / (8 * lam ^ 3))| ≤
            C * (1 + α) / lam ^ 5 ∧
          |(z n).re - (lam + α * (α * π - 4) / (8 * π * lam ^ 3))| ≤
            1 / (π ^ 2 * lam ^ 3) + C * (1 + α) / lam ^ 5 ∧
          |(z n).im - α / (2 * lam)| ≤ 80 / lam ^ 3 := by
  obtain ⟨z, hz, huniq, hmono, C, n₀, h⟩ := fres_enum (F := fresnelC) (δ := 1) zero_le_one le_rfl
    (by
      obtain ⟨N₀, h⟩ := fresnelC_card
      refine ⟨N₀, fun N hN => ?_⟩
      obtain ⟨Z, hZ, hc⟩ := h N hN
      exact ⟨Z, fun u => by rw [hZ]; norm_num, hc⟩)
    fresnelC_loc
  refine ⟨z, hz, huniq, hmono, C, n₀, fun n hn => ?_⟩
  intro lam α
  obtain ⟨h1, h2⟩ := h n hn
  have hlam : 0 < lam := Real.sqrt_pos.2 (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
  exact ⟨h1, fres_printed hlam h1, h2⟩

/-- **DLMF 7.13.5 + 7.13.7** (`S`): as `dlmf_7_13_5_C`, with `λ = 2√n`. -/
theorem dlmf_7_13_5_S :
    ∃ z : ℕ → ℂ, (∀ n, fresnelS (z n) = 0 ∧ 0 < (z n).im ∧ (z n).im < (z n).re) ∧
      (∀ w, fresnelS w = 0 → 0 < w.im → w.im < w.re → ∃! n, z n = w) ∧
      Monotone (fun n => ‖z n‖) ∧ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        let lam := 2 * √(n + 1)
        let α := 2 / π * Real.log (π * lam)
        |(z n).re - (lam + (α ^ 2 - 4 * α / π + 8 / π ^ 2) / (8 * lam ^ 3))| ≤
            C * (1 + α) / lam ^ 5 ∧
          |(z n).re - (lam + α * (α * π - 4) / (8 * π * lam ^ 3))| ≤
            1 / (π ^ 2 * lam ^ 3) + C * (1 + α) / lam ^ 5 ∧
          |(z n).im - α / (2 * lam)| ≤ 80 / lam ^ 3 := by
  obtain ⟨z, hz, huniq, hmono, C, n₀, h⟩ := fres_enum (F := fresnelS) (δ := 0) le_rfl zero_le_one
    (by
      obtain ⟨N₀, h⟩ := fresnelS_card
      refine ⟨N₀, fun N hN => ?_⟩
      obtain ⟨Z, hZ, hc⟩ := h N hN
      exact ⟨Z, fun u => by rw [hZ]; norm_num, hc⟩)
    fresnelS_loc
  refine ⟨z, hz, huniq, hmono, C, n₀, fun n hn => ?_⟩
  intro lam α
  obtain ⟨h1, h2⟩ := h n hn
  have e : √(4 * ((n : ℝ) + 1) - 0) = lam := by rw [sub_zero, sqrt_four_mul]
  rw [e] at h1 h2
  have hlam : 0 < lam := by positivity
  exact ⟨h1, fres_printed hlam h1, h2⟩

/-- **§7.13(iii)**: a zero of `C` with `ℜw > 0` is off the diagonal, and its mirror
image `i w̄` is again a zero. So the first-quadrant zeros are the `z_n` of `dlmf_7_13_5_C`
(`0 < ph z < π/4`) together with the `i z̄_n`. -/
theorem dlmf_7_13_iii_C_quadrant {w : ℂ} (hw : fresnelC w = 0) (h1 : 0 < w.re) :
    w.im ≠ w.re ∧ fresnelC (I * conj w) = 0 ∧ (I * conj w).re = w.im ∧
      (I * conj w).im = w.re := by
  refine ⟨fun hd => ?_, by rw [dlmf_7_4_6_C, fresnelC_conj, hw]; simp, by simp, by simp⟩
  have e : w = (w.re : ℂ) + w.re * I := Complex.ext (by simp) (by simp [hd])
  have h0 : w ≠ 0 := fun h => by rw [h, zero_re] at h1; exact lt_irrefl _ h1
  apply fresCDiv_diag h1
  rw [← e, fresCDiv_of_ne h0, hw, zero_div]

/-- **§7.13(iii)**: the same for `S`. -/
theorem dlmf_7_13_iii_S_quadrant {w : ℂ} (hw : fresnelS w = 0) (h1 : 0 < w.re) :
    w.im ≠ w.re ∧ fresnelS (I * conj w) = 0 ∧ (I * conj w).re = w.im ∧
      (I * conj w).im = w.re := by
  refine ⟨fun hd => ?_, by rw [dlmf_7_4_6_S, fresnelS_conj, hw]; simp, by simp, by simp⟩
  have e : w = (w.re : ℂ) + w.re * I := Complex.ext (by simp) (by simp [hd])
  have h0 : w ≠ 0 := fun h => by rw [h, zero_re] at h1; exact lt_irrefl _ h1
  apply fresSDiv_diag h1
  rw [← e, fresSDiv_of_ne h0, hw, zero_div]

end Azurite.DLMF
