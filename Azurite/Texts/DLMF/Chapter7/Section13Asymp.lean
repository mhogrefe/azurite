/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section13Enum

@[expose] public section

/-!
# DLMF 7.13.1–7.13.4: the zeros of `erf` and `erfc`

**`erf` (§7.13(i)).** The first-quadrant zeros all satisfy `ℜz < ℑz`, so they form `Sol 1`.
`enum_of_count` enumerates them in order of increasing modulus, with 7.13.1–7.13.2
(`dlmf_7_13_1`).

**`erfc` (§7.13(ii)).** The zeros with `ℑz > 0` are the `z = −v̄` with `v ∈ Sol 2`. They lie in
`π/2 < ph z < 3π/4`, and satisfy 7.13.3–7.13.4 (`dlmf_7_13_3`).

DLMF's index starts at `1`; the enumeration `z : ℕ → ℂ` here starts at `0`, so `z n` is DLMF's
`z_{n+1}`. The asymptotic expansions are proved with the explicit error `O(μ³/λ⁵)`.
-/

open Complex Filter Topology Set
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-- `μ_k = ln(cλ_k√(2π))`, `λ_k = √ℓ_k`. -/
theorem muK_eq {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    muK c k = Real.log (c * √(ellK k) * √(2 * π)) := by
  have hℓ : 0 < ellK k := by
    unfold ellK; have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [Real.pi_pos]
  have hπ := Real.pi_pos
  have hs1 : √π ≠ 0 := (Real.sqrt_pos.2 hπ).ne'
  have hs2 : √(ellK k) ≠ 0 := (Real.sqrt_pos.2 hℓ).ne'
  have hs3 : √(2 * π) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  unfold muK
  rw [Real.log_mul hc.ne' hs1, Real.log_sqrt hπ.le, Real.log_mul two_ne_zero hℓ.ne',
    Real.log_mul (mul_ne_zero hc.ne' hs2) hs3, Real.log_mul hc.ne' hs2, Real.log_sqrt hℓ.le,
    Real.log_sqrt (by positivity), Real.log_mul two_ne_zero hπ.ne']
  ring

/-- The first-quadrant zeros of `erf` satisfy `ℜz < ℑz`. -/
theorem re_lt_im_of_erf_eq_zero {z : ℂ} (hz : erf z = 0) (hre : 0 < z.re) (him : 0 < z.im) :
    z.re < z.im := by
  by_contra h
  push Not at h
  rcases eq_or_lt_of_le h with heq | hlt
  · -- the diagonal: `erf(e^{iπ/4} r) = (1 + i)(C − iS) ≠ 0`
    have hzω : z = ω8 * (((√2 * z.re : ℝ)) : ℂ) := by
      rw [ω8_eq]
      apply Complex.ext <;> simp
      · have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num); nlinarith
      · have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num); rw [← heq]; nlinarith
    have h1 := re_one_add_erf_ω8 (r := √2 * z.re) (by positivity)
    rw [← hzω] at h1
    have h2 := erf_ω8_mul (√2 * z.re)
    rw [← hzω, hz] at h2
    have hτ : 0 < fresnelVar (√2 * z.re) := mul_pos (by positivity) (by positivity)
    have := congrArg Complex.re h2
    simp at this
    linarith [(fresnelR_pos hτ).1, (fresnelR_pos hτ).2]
  · -- `|ph z| < π/4`: `|erfc z| < 1`
    have hsq : 0 < (z ^ 2).re := by rw [sq]; simp; nlinarith
    have h1 : erfc z = 1 := by rw [dlmf_7_2_2, hz, sub_zero]
    have h2 := congrArg norm (erfc_eq_exp_mul_faddeeva z)
    rw [h1, norm_one, norm_mul, Complex.norm_exp, neg_re] at h2
    have h3 := norm_faddeeva_le_one (ζ := I * z) (by simpa using hre.le)
    have h4 : Real.exp (-(z ^ 2).re) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
    nlinarith [Real.exp_pos (-(z ^ 2).re), norm_nonneg (faddeeva (I * z))]

theorem mem_sol_one_iff {z : ℂ} : z ∈ Sol 1 ↔ erf z = 0 ∧ 0 < z.re ∧ 0 < z.im := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h1, by linarith⟩
    have := dlmf_7_2_2 z
    rw [h3] at this
    push_cast at this
    linear_combination this
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, re_lt_im_of_erf_eq_zero h1 h2 h3, by rw [dlmf_7_2_2, h1]; simp⟩

/-- **DLMF §7.13(i), 7.13.1–7.13.2**: the zeros of `erf` in the open first quadrant form an infinite
sequence `z_n` (here `z n = z_{n+1}`), arranged by increasing modulus, with
`x_n = λ − ¼μλ⁻¹ + (1/16)(1 − μ + ½μ²)λ⁻³ + O(μ³λ⁻⁵)`,
`y_n = λ + ¼μλ⁻¹ + (1/16)(1 − μ + ½μ²)λ⁻³ + O(μ³λ⁻⁵)`, `λ = √((n − ⅛)π)`, `μ = ln(λ√(2π))`. -/
theorem dlmf_7_13_1 :
    ∃ z : ℕ → ℂ, (∀ n, erf (z n) = 0 ∧ 0 < (z n).re ∧ 0 < (z n).im) ∧
      (∀ w, erf w = 0 → 0 < w.re → 0 < w.im → ∃! n, z n = w) ∧
      Monotone (fun n => ‖z n‖) ∧ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        let lam := √((n + 1 - 1 / 8) * π)
        let μ := Real.log (lam * √(2 * π))
        |(z n).re - (lam - μ / (4 * lam) + (1 - μ + μ ^ 2 / 2) / (16 * lam ^ 3))| ≤
            C * μ ^ 3 / lam ^ 5 ∧
          |(z n).im - (lam + μ / (4 * lam) + (1 - μ + μ ^ 2 / 2) / (16 * lam ^ 3))| ≤
            C * μ ^ 3 / lam ^ 5 := by
  obtain ⟨z, hz, huniq, hmono, C, n₀, hasy⟩ := enum_of_count one_pos solCount_one
  refine ⟨z, fun n => mem_sol_one_iff.1 (hz n), fun w h1 h2 h3 =>
    huniq w (mem_sol_one_iff.2 ⟨h1, h2, h3⟩), hmono, C, n₀, fun n hn => ?_⟩
  intro lam μ
  have hμ : muK 1 (n + 1) = μ := by
    rw [muK_eq one_pos (by omega)]
    simp only [μ, lam, ellK, one_mul]
    push_cast
    ring_nf
  have hlam : √(ellK (n + 1)) = lam := by simp only [lam, ellK]; push_cast; ring_nf
  obtain ⟨h1, h2⟩ := hasy n hn
  rw [hμ, hlam] at h1 h2
  exact ⟨h1, h2⟩

/-- The set of first-quadrant zeros of `erf` is infinite. -/
theorem dlmf_7_13_i_infinite : {z : ℂ | erf z = 0 ∧ 0 < z.re ∧ 0 < z.im}.Infinite := by
  obtain ⟨z, hz, huniq, -⟩ := dlmf_7_13_1
  refine Set.infinite_of_injective_forall_mem (f := z) (fun a b hab => ?_) hz
  obtain ⟨h1, h2, h3⟩ := hz b
  exact (huniq (z b) h1 h2 h3).unique hab rfl

/-! ### `erfc` -/

theorem neg_conj_mem_sol_two {z : ℂ} (hz : erfc z = 0) (him : 0 < z.im) : -conj z ∈ Sol 2 := by
  obtain ⟨h1, h2⟩ := dlmf_7_13_ii_sector hz
  have hre : z.re < 0 := by
    by_contra h; push Not at h
    have := abs_arg_le_pi_div_two_iff.2 h; linarith
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (fun h => by rw [h] at him; simp at him)
  have hθ0 : 0 < arg z := by
    by_contra h
    push Not at h
    have h3 := Real.sin_nonpos_of_nonpos_of_neg_pi_le h (neg_pi_lt_arg z).le
    rw [sin_arg] at h3
    have : 0 < z.im / ‖z‖ := div_pos him hz0
    linarith
  have hθ : arg z < 3 * π / 4 := by rw [abs_of_pos hθ0] at h2; exact h2
  have hsum : 0 < z.im + z.re := by
    have hs : 0 < Real.sin (arg z + π / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four] at hs
    rw [← norm_mul_cos_arg z, ← norm_mul_sin_arg z]
    have : 0 < Real.sin (arg z) + Real.cos (arg z) := by
      have h2' : (0 : ℝ) < √2 / 2 := by positivity
      nlinarith
    nlinarith
  refine ⟨by simp; linarith, by simp; linarith, ?_⟩
  rw [dlmf_7_4_2, erfc_conj, hz, map_zero, sub_zero]
  push_cast
  rfl

theorem erfc_neg_conj_of_mem {v : ℂ} (hv : v ∈ Sol 2) : erfc (-conj v) = 0 ∧ 0 < (-conj v).im := by
  obtain ⟨h1, h2, h3⟩ := hv
  refine ⟨?_, by simp; linarith⟩
  rw [dlmf_7_4_2, erfc_conj, h3, Complex.conj_ofReal]
  push_cast
  ring

/-- **DLMF §7.13(ii), 7.13.3–7.13.4**: the zeros of `erfc` in the upper half-plane (which lie in
`π/2 < ph z < 3π/4`) form an infinite sequence `z_n` (here `z n = z_{n+1}`), arranged by increasing
modulus, with
`x_n = −λ + ¼μλ⁻¹ − (1/16)(1 − μ + ½μ²)λ⁻³ + O(μ³λ⁻⁵)`,
`y_n = λ + ¼μλ⁻¹ + (1/16)(1 − μ + ½μ²)λ⁻³ + O(μ³λ⁻⁵)`, `λ = √((n − ⅛)π)`, `μ = ln(2λ√(2π))`. -/
theorem dlmf_7_13_3 :
    ∃ z : ℕ → ℂ, (∀ n, erfc (z n) = 0 ∧ 0 < (z n).im) ∧
      (∀ w, erfc w = 0 → 0 < w.im → ∃! n, z n = w) ∧
      Monotone (fun n => ‖z n‖) ∧ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        let lam := √((n + 1 - 1 / 8) * π)
        let μ := Real.log (2 * lam * √(2 * π))
        |(z n).re - (-lam + μ / (4 * lam) - (1 - μ + μ ^ 2 / 2) / (16 * lam ^ 3))| ≤
            C * μ ^ 3 / lam ^ 5 ∧
          |(z n).im - (lam + μ / (4 * lam) + (1 - μ + μ ^ 2 / 2) / (16 * lam ^ 3))| ≤
            C * μ ^ 3 / lam ^ 5 := by
  obtain ⟨v, hv, huniq, hmono, C, n₀, hasy⟩ := enum_of_count two_pos solCount_two
  refine ⟨fun n => -conj (v n), fun n => erfc_neg_conj_of_mem (hv n), fun w h1 h2 => ?_,
    fun a b hab => by simpa using hmono hab, C, n₀, fun n hn => ?_⟩
  · obtain ⟨n, hn, hu⟩ := huniq (-conj w) (neg_conj_mem_sol_two h1 h2)
    refine ⟨n, by simp only; rw [hn]; simp, fun m hm => hu m ?_⟩
    have hm' : -conj (v m) = w := hm
    rw [← hm']; simp
  · intro lam μ
    have hμ : muK 2 (n + 1) = μ := by
      rw [muK_eq two_pos (by omega)]
      simp only [μ, lam, ellK]
      push_cast
      ring_nf
    have hlam : √(ellK (n + 1)) = lam := by simp only [lam, ellK]; push_cast; ring_nf
    obtain ⟨h1, h2⟩ := hasy n hn
    rw [hμ, hlam] at h1 h2
    have e2 : (-conj (v n)).im - (lam + μ / (4 * lam) + (1 - μ + μ ^ 2 / 2) / (16 * lam ^ 3)) =
        (v n).im - zeroY lam μ := by simp [zeroY]
    refine ⟨?_, by rw [e2]; exact h2⟩
    have e : (-conj (v n)).re - (-lam + μ / (4 * lam) - (1 - μ + μ ^ 2 / 2) / (16 * lam ^ 3)) =
        -((v n).re - zeroX lam μ) := by simp [zeroX]; ring
    rw [e, abs_neg]; exact h1

/-- The set of zeros of `erfc` in the upper half-plane is infinite. -/
theorem dlmf_7_13_ii_infinite : {z : ℂ | erfc z = 0 ∧ 0 < z.im}.Infinite := by
  obtain ⟨z, hz, huniq, -⟩ := dlmf_7_13_3
  refine Set.infinite_of_injective_forall_mem (f := z) (fun a b hab => ?_) hz
  obtain ⟨h1, h2⟩ := hz b
  exact (huniq (z b) h1 h2).unique hab rfl

end Azurite.DLMF
