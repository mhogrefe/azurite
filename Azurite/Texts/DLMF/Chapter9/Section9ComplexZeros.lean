/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section9ComplexPhase

@[expose] public section

/-!
# DLMF §9.9(i): the complex zeros `β_k` of `Bi`

`β_k = airyZp ζ_k`, where `ζ_k` is the unique point of the sector `|ℑζ| ≤ ℜζ`, `|ζ| ≥ 2` with
`Θ(ζ_k) = kπ + (i/2) ln 2` (`Section9ComplexPhase`). These are exactly the zeros of `Bi` in the upper
half-plane, they lie in `π/3 < ph z < π/2`, and `|β_k|` is strictly increasing, so `β_k` is the `k`-th
zero in ascending order of modulus; the zeros in the lower half-plane are the conjugates.
-/

open Complex Filter Topology Set
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-- `ζ_k` (`k ≥ 1`): the point of the rectangle with `Θ(ζ_k) = kπ + (i/2) ln 2`. -/
noncomputable def airyBetaZeta (k : ℕ) : ℂ :=
  if h : 1 ≤ k then (exists_airyThetaC_eq_tau (k := (k : ℤ)) (by exact_mod_cast h)).choose else 0

/-- **`β_k`**: the `k`-th complex zero of `Bi` in the upper half-plane. -/
noncomputable def airyBeta (k : ℕ) : ℂ := airyZp (airyBetaZeta k)

theorem airyBetaZeta_spec {k : ℕ} (hk : 1 ≤ k) :
    airyBetaZeta k ∈ airyRect ∧ airyThetaC (airyBetaZeta k) = airyTau k := by
  simp only [airyBetaZeta, hk, ↓reduceDIte]
  exact (exists_airyThetaC_eq_tau (k := (k : ℤ)) (by exact_mod_cast hk)).choose_spec

theorem airyBetaZeta_mem_sector {k : ℕ} (hk : 1 ≤ k) : airyBetaZeta k ∈ nemesSector :=
  airyRect_sub (airyBetaZeta_spec hk).1

theorem airyBetaZeta_im_pos {k : ℕ} (hk : 1 ≤ k) : 0 < (airyBetaZeta k).im :=
  (mem_airyRect_of_tau (airyBetaZeta_mem_sector hk) (airyBetaZeta_spec hk).1.2.1
    (airyBetaZeta_spec hk).2).2

theorem mem_closedRHP_of_sector {ζ : ℂ} (h : ζ ∈ nemesSector) : ζ ∈ closedRHP :=
  (nemesSector_re_pos h).le

/-- `Bi(β_k) = 0`. -/
theorem airyBi_airyBeta {k : ℕ} (hk : 1 ≤ k) : airyBi (airyBeta k) = 0 :=
  (airyBi_airyZp_eq_zero_iff (mem_closedRHP_of_sector (airyBetaZeta_mem_sector hk))).2
    ⟨k, (airyBetaZeta_spec hk).2⟩

/-! ### Moduli -/

theorem norm_airyY (ζ : ℂ) : ‖airyY ζ‖ = (3 / 2 * ‖ζ‖) ^ (2 / 3 : ℝ) := by
  rw [airyY, show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real, norm_mul]
  norm_num

theorem norm_airyZp (ζ : ℂ) : ‖airyZp ζ‖ = (3 / 2 * ‖ζ‖) ^ (2 / 3 : ℝ) := by
  rw [airyZp, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_airyY]

/-- Consecutive `ζ_k` are about `π` apart: `ℜζ_{k+1} ≥ ℜζ_k + 1`. -/
theorem airyBetaZeta_re_succ {k : ℕ} (hk : 1 ≤ k) :
    (airyBetaZeta k).re + 1 ≤ (airyBetaZeta (k + 1)).re := by
  have hk' : 1 ≤ k + 1 := by omega
  obtain ⟨h1, e1⟩ := airyBetaZeta_spec hk
  obtain ⟨h2, e2⟩ := airyBetaZeta_spec hk'
  set a := airyBetaZeta k
  set b := airyBetaZeta (k + 1)
  have hb := norm_nemesPhi_sub_le (airyRect_sub h2) (airyRect_sub h1) (by norm_num : (0 : ℝ) < 2)
    (two_le_norm_of_re h2.1) (two_le_norm_of_re h1.1)
  have e : b - a = π - (nemesPhi b - nemesPhi a) := by
    have := congrArg₂ (· - ·) e2 e1
    simp only [airyThetaC, airyTau] at this
    push_cast at this
    linear_combination this
  set d := nemesPhi b - nemesPhi a
  have hp := Real.pi_lt_d2
  have hp' := Real.pi_gt_three
  -- `|b − a| ≤ π + π|b − a|/12`, so `|b − a| ≤ 12π/(12 − π) < 5`
  have h0 : ‖b - a‖ ≤ π + ‖d‖ := by
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hn : ‖b - a‖ ≤ π + π * ‖b - a‖ / 12 := by
    have : π * ‖b - a‖ / (6 * 2) = π * ‖b - a‖ / 12 := by ring
    linarith
  have hn5 : ‖b - a‖ < 5 := by nlinarith
  have hd : ‖d‖ ≤ π * 5 / 12 := by
    refine hb.trans ?_
    rw [show π * ‖b - a‖ / (6 * 2) = π / 12 * ‖b - a‖ by ring, show π * 5 / 12 = π / 12 * 5 by ring]
    gcongr
  have hre : (b - a).re = π - d.re := by rw [e]; simp
  have hdre := (abs_le.1 ((abs_re_le_norm d).trans hd)).2
  rw [sub_re] at hre
  nlinarith

theorem norm_airyBetaZeta_lt_succ {k : ℕ} (hk : 1 ≤ k) :
    ‖airyBetaZeta k‖ < ‖airyBetaZeta (k + 1)‖ := by
  have hr := airyBetaZeta_re_succ hk
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := airyBetaZeta_spec hk
  have hb := airyBetaZeta_spec (by omega : 1 ≤ k + 1)
  set a := airyBetaZeta k
  set b := airyBetaZeta (k + 1)
  have hb2 : 0 ≤ b.re := by linarith [hb.1.1]
  have e1 : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := norm_sq_eq_re_im a
  have e2 : ‖b‖ ^ 2 = b.re ^ 2 + b.im ^ 2 := norm_sq_eq_re_im b
  have : ‖a‖ ^ 2 < ‖b‖ ^ 2 := by nlinarith [sq_nonneg b.im]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

/-- **Ascending moduli**: `|β_k| < |β_{k+1}|`. -/
theorem norm_airyBeta_lt_succ {k : ℕ} (hk : 1 ≤ k) : ‖airyBeta k‖ < ‖airyBeta (k + 1)‖ := by
  rw [airyBeta, airyBeta, norm_airyZp, norm_airyZp]
  exact Real.rpow_lt_rpow (by positivity) (by linarith [norm_airyBetaZeta_lt_succ hk])
    (by norm_num)

theorem norm_airyBeta_lt {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) : ‖airyBeta j‖ < ‖airyBeta k‖ := by
  induction k with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with h | h
    · exact (ih h).trans (norm_airyBeta_lt_succ (by omega))
    · subst h; exact norm_airyBeta_lt_succ hj

theorem norm_airyBeta_strictMonoOn : StrictMonoOn (fun k => ‖airyBeta k‖) (Ici 1) :=
  fun _ ha _ _ hab => norm_airyBeta_lt ha hab

/-! ### Every zero in the upper half-plane is some `β_k` -/

/-- `(ρe^{iψ})^c = ρ^c e^{icψ}` for `ρ > 0`, `ψ ∈ (−π, π]`, real `c`. -/
theorem polar_cpow {ρ ψ : ℝ} (hρ : 0 < ρ) (hψ : ψ ∈ Ioc (-π) π) (c : ℝ) :
    ((ρ : ℂ) * cexp (ψ * I)) ^ (c : ℂ) = ((ρ ^ c : ℝ) : ℂ) * cexp ((c * ψ : ℝ) * I) := by
  have hne : (ρ : ℂ) * cexp (ψ * I) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hρ.ne') (exp_ne_zero _)
  rw [cpow_def_of_ne_zero hne, log_ofReal_mul hρ (exp_ne_zero _), log_exp (by simpa using hψ.1)
    (by simpa using hψ.2), Real.rpow_def_of_pos hρ, ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- A point with `π/3 < ph z < π/2` is `airyZp ζ` for some `ζ` in the sector with `ℑζ > 0`. -/
theorem exists_airyZp_eq {z : ℂ} (h1 : π / 3 < arg z) (h2 : arg z < π / 2) :
    ∃ ζ ∈ nemesSector, 0 < ζ.im ∧ airyZp ζ = z := by
  have hp := Real.pi_pos
  have hz : z ≠ 0 := fun h => by rw [h, arg_zero] at h1; linarith
  set r := ‖z‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 hz
  set φ := arg z - π / 3 with hφ
  set ζ : ℂ := ((2 / 3 * r ^ (3 / 2 : ℝ) : ℝ) : ℂ) * cexp ((3 / 2 * φ : ℝ) * I) with hζ
  have hc : 0 < 2 / 3 * r ^ (3 / 2 : ℝ) := by positivity
  have hre : ζ.re = 2 / 3 * r ^ (3 / 2 : ℝ) * Real.cos (3 / 2 * φ) := by
    rw [hζ, re_ofReal_mul, exp_ofReal_mul_I_re]
  have him : ζ.im = 2 / 3 * r ^ (3 / 2 : ℝ) * Real.sin (3 / 2 * φ) := by
    rw [hζ, im_ofReal_mul, exp_ofReal_mul_I_im]
  have hφ0 : 0 < 3 / 2 * φ := by rw [hφ]; linarith
  have hφ1 : 3 / 2 * φ < π / 4 := by rw [hφ]; linarith
  have hsin : 0 < Real.sin (3 / 2 * φ) := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  have hsc : Real.sin (3 / 2 * φ) ≤ Real.cos (3 / 2 * φ) := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  refine ⟨ζ, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hre, him, abs_of_pos (mul_pos hc hsin)]
    exact mul_le_mul_of_nonneg_left hsc hc.le
  · intro h0
    have := congrArg im h0
    rw [him, zero_im] at this
    exact (mul_pos hc hsin).ne' this
  · rw [him]; exact mul_pos hc hsin
  · have e1 : 3 / 2 * ζ = ((r ^ (3 / 2 : ℝ) : ℝ) : ℂ) * cexp ((3 / 2 * φ : ℝ) * I) := by
      rw [hζ]; push_cast; ring
    have hY : airyY ζ = (r : ℂ) * cexp (φ * I) := by
      rw [airyY, e1, show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring,
        polar_cpow (by positivity) ⟨by linarith, by linarith⟩, ← Real.rpow_mul hr0.le,
        show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, Real.rpow_one,
        show (2 / 3 : ℝ) * (3 / 2 * φ) = φ by ring]
    rw [airyZp, hY, mul_assoc, ← Complex.exp_add]
    conv_rhs => rw [ray_form (z := z)]
    congr 2; rw [hφ]; push_cast; ring

/-- **The zeros of `Bi` in the upper half-plane are exactly the `β_k`, `k ≥ 1`.** -/
theorem airyBi_eq_zero_iff_upper {z : ℂ} (hz : 0 < z.im) :
    airyBi z = 0 ↔ ∃ k : ℕ, 1 ≤ k ∧ z = airyBeta k := by
  constructor
  · intro h
    obtain ⟨ha1, ha2⟩ := airyBi_zero_arg hz h
    obtain ⟨ζ, hζ, hζim, rfl⟩ := exists_airyZp_eq ha1 ha2
    obtain ⟨k, hk⟩ := (airyBi_airyZp_eq_zero_iff (mem_closedRHP_of_sector hζ)).1 h
    obtain ⟨hk1, -⟩ := airyThetaC_eq_tau_bounds hζ hk
    obtain ⟨hrect, -⟩ := mem_airyRect_of_tau hζ hζim.le hk
    lift k to ℕ using (by omega)
    have hk1' : 1 ≤ k := by exact_mod_cast hk1
    refine ⟨k, hk1', ?_⟩
    obtain ⟨hr, hθ⟩ := airyBetaZeta_spec hk1'
    rw [airyBeta, airyThetaC_injOn hζ (airyRect_sub hr) (two_le_norm_of_re hrect.1)
      (two_le_norm_of_re hr.1) (hk.trans hθ.symm)]
  · rintro ⟨k, hk, rfl⟩
    exact airyBi_airyBeta hk

theorem im_airyZp_pos {ζ : ℂ} (h : ζ ∈ nemesSector) (him : 0 < ζ.im) : 0 < (airyZp ζ).im := by
  have hp := Real.pi_pos
  have hζ := h.2
  obtain ⟨a1, -⟩ := arg_mem_of_im_pos him
  have a2 : arg ζ < π / 2 := arg_lt_pi_div_two_iff.2 (Or.inl (nemesSector_re_pos h))
  have hY := arg_airyY hζ
  have hY0 : airyY ζ ≠ 0 := airyY_ne_zero hζ
  rw [airyZp]
  conv_rhs => rw [ray_form (z := airyY ζ)]
  rw [mul_assoc, ← Complex.exp_add, ← add_mul, im_ofReal_mul, ← ofReal_add,
    exp_ofReal_mul_I_im, hY]
  exact mul_pos (norm_pos_iff.2 hY0) (Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith))

theorem airyBeta_im_pos {k : ℕ} (hk : 1 ≤ k) : 0 < (airyBeta k).im :=
  im_airyZp_pos (airyBetaZeta_mem_sector hk) (airyBetaZeta_im_pos hk)

/-- `π/3 < ph β_k < π/2`. -/
theorem arg_airyBeta {k : ℕ} (hk : 1 ≤ k) : π / 3 < arg (airyBeta k) ∧ arg (airyBeta k) < π / 2 :=
  airyBi_zero_arg (airyBeta_im_pos hk) (airyBi_airyBeta hk)

/-- **The zeros of `Bi` in the lower half-plane are the conjugates `β̄_k`.** -/
theorem airyBi_eq_zero_iff_lower {z : ℂ} (hz : z.im < 0) :
    airyBi z = 0 ↔ ∃ k : ℕ, 1 ≤ k ∧ z = conj (airyBeta k) := by
  have hc : 0 < (conj z).im := by simpa using hz
  have e : airyBi z = 0 ↔ airyBi (conj z) = 0 := by
    rw [airyBi_conj, map_eq_zero]
  rw [e, airyBi_eq_zero_iff_upper hc]
  constructor
  · rintro ⟨k, hk, h⟩; exact ⟨k, hk, by rw [← h, conj_conj]⟩
  · rintro ⟨k, hk, h⟩; exact ⟨k, hk, by rw [h, conj_conj]⟩

/-- **§9.9(i)**: `Bi` has infinitely many non-real zeros. -/
theorem airyBi_complex_zeros_infinite : {z : ℂ | airyBi z = 0 ∧ z.im ≠ 0}.Infinite := by
  have hinj : InjOn airyBeta (Ici 1) := fun a ha b hb h => by
    rcases lt_trichotomy a b with hab | hab | hab
    · have := norm_airyBeta_lt ha hab; rw [h] at this; exact absurd this (lt_irrefl _)
    · exact hab
    · have := norm_airyBeta_lt hb hab; rw [h] at this; exact absurd this (lt_irrefl _)
  refine Set.infinite_of_injOn_mapsTo hinj (fun k hk => ⟨airyBi_airyBeta hk,
    (airyBeta_im_pos hk).ne'⟩) (Set.Ici_infinite 1)

end Azurite.DLMF


