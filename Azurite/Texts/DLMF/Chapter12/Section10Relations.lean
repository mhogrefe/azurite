/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section10Airy

@[expose] public section

/-!
# DLMF 12.10.1, 12.10.2, 12.10.44, 12.10.45; the envelope of `U`, `Ū` (§12.2(vi))

* `dζ/dt = 1/φ²` (`hasDerivAt_pcfζ`), so that `d/dζ = φ² d/dt` along the real axis; 12.10.45 (`dlmf_12_10_45`).
* 12.10.44 (`dlmf_12_10_44`): with `d/dζ = ζ^{½}d/dξ` and `V_{k+1} = Q_{k+1} + ½p(p² − 1)Q_k − Q_{k,ξ}` it reduces to `u_{k+1} − v_{k+1} = (k + 1/6)u_k` for the
  coefficients of 9.7.2.
* `pcfF_envelope`: for large `|a|`, `U` and `Ū` have the envelope `2g(μ)(1 − t²)^{−¼}` between the turning points.
-/

open Complex Set Filter Topology Polynomial
open scoped Real Interval

namespace Azurite.DLMF

/-- **DLMF 12.10.1, 12.10.2**: with `a = ±½μ²`, `z = μt√2`, 12.2.2 becomes `d²w/dt² = μ⁴(t² ± 1)w`. -/
theorem dlmf_12_10_2 {μ : ℝ} (hμ : 0 < μ) {σ : ℂ} (w w₁ : ℂ → ℂ) : IsPCFOn univ (σ * (1 / 2 * μ ^ 2)) w w₁ ↔
    ∀ t : ℂ, HasDerivAt (fun t => w (μ * t * (√2 : ℝ))) (μ * (√2 : ℝ) * w₁ (μ * t * (√2 : ℝ))) t ∧
      HasDerivAt (fun t => μ * (√2 : ℝ) * w₁ (μ * t * (√2 : ℝ))) (μ ^ 4 * (t ^ 2 + σ) * w (μ * t * (√2 : ℝ))) t := by
  have hs := sqrt_two_sq_c
  have hs0 := sqrt_two_ne_zero_c
  have hμc : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ.ne'
  have hm (t : ℂ) : HasDerivAt (fun t : ℂ => μ * t * (√2 : ℝ)) (μ * (√2 : ℝ)) t := by
    simpa using ((hasDerivAt_id t).const_mul (μ : ℂ)).mul_const ((√2 : ℝ) : ℂ)
  constructor
  · intro h t
    obtain ⟨h1, h2⟩ := h (μ * t * (√2 : ℝ)) (mem_univ _)
    refine ⟨(h1.comp t (hm t)).congr_deriv (mul_comm _ _), ((h2.comp t (hm t)).const_mul _).congr_deriv ?_⟩
    linear_combination (μ ^ 4 * w (μ * t * (√2 : ℝ)) * (1 / 4 * t ^ 2 * ((√2 : ℝ) ^ 2 + 2) + σ / 2)) * hs
  · intro h z _
    obtain ⟨h1, h2⟩ := h (z / (μ * (√2 : ℝ)))
    have hc : HasDerivAt (fun z : ℂ => z / (μ * (√2 : ℝ))) (1 / (μ * (√2 : ℝ))) z := (hasDerivAt_id z).div_const _
    have e (z : ℂ) : (μ : ℂ) * (z / (μ * (√2 : ℝ))) * (√2 : ℝ) = z := by field_simp
    have k1 := h1.comp z hc
    have k2 := (h2.comp z hc).const_mul (1 / (μ * (√2 : ℝ)) : ℂ)
    simp only [Function.comp_def, e] at k1 k2
    refine ⟨k1.congr_deriv (by field_simp), (k2.congr_of_eventuallyEq (Eventually.of_forall fun z => by field_simp)).congr_deriv ?_⟩
    field_simp
    linear_combination (-(2 * w z * (z ^ 2 * ((√2 : ℝ) ^ 2 + 2) + 2 * σ * μ ^ 2 * (√2 : ℝ) ^ 2))) * hs

/-! ### Derivatives along the real axis -/

/-- `r = (t² − 1)^{½}`, `ξ`, `p` as functions of a real variable `t > −1`, `t ≠ 1`. -/
theorem hasDerivAt_lg_line {t : ℝ} (h1 : -1 < t) (ht : t ≠ 1) : HasDerivAt (fun x : ℝ => lgξ 1 x) (lgr 1 t) t ∧
    HasDerivAt (fun x : ℝ => lgp 1 x) (-(lgr 1 t * (lgp 1 t ^ 2 - 1) ^ 2)) t := by
  -- `r′ = t/r`
  have hr : lgr 1 (t : ℂ) ≠ 0 ∧ HasDerivAt (fun x : ℝ => lgr 1 x) (t / lgr 1 t) t ∧ HasDerivAt (fun x : ℝ => lgξ 1 x) (lgr 1 t) t := by
    rcases lt_or_gt_of_ne ht with h | h
    · have h0 : 0 < 1 - t ^ 2 := by nlinarith
      have hs0 := Real.sqrt_pos.2 h0
      have hev : ∀ᶠ x : ℝ in 𝓝 t, |x| < 1 := by filter_upwards [Ioo_mem_nhds h1 h] with x hx using abs_lt.2 hx
      have e := lg_real_lt (abs_lt.2 ⟨h1, h⟩)
      have d1 : HasDerivAt (fun x : ℝ => √(1 - x ^ 2)) (-t / √(1 - t ^ 2)) t := by
        refine (((hasDerivAt_pow 2 t).const_sub 1).sqrt h0.ne').congr_deriv ?_
        push_cast; field_simp
      have hsc : ((√(1 - t ^ 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs0.ne'
      refine ⟨by rw [e.1]; exact mul_ne_zero I_ne_zero hsc, ?_, ?_⟩
      · refine ((d1.ofReal_comp.const_mul I).congr_of_eventuallyEq (hev.mono fun x hx => (lg_real_lt hx).1)).congr_deriv ?_
        rw [e.1]; push_cast; field_simp; linear_combination (-(t : ℂ)) * I_sq
      · refine ((((hasDerivAt_pcfη h1 h).ofReal_comp.const_mul I).neg).congr_of_eventuallyEq (hev.mono fun x hx => (lg_real_lt hx).2.2)).congr_deriv ?_
        rw [e.1]; push_cast; ring
    · obtain ⟨s1, s2⟩ := lg_sqrt h
      have hev : ∀ᶠ x : ℝ in 𝓝 t, 1 < x := Ioi_mem_nhds h
      have e := lg_real_gt h
      refine ⟨by rw [e.1]; exact ofReal_ne_zero.2 s2.ne', ?_, ?_⟩
      · refine ((hasDerivAt_lgP 0 h).1.ofReal_comp.congr_of_eventuallyEq (hev.mono fun x hx => (lg_real_gt hx).1)).congr_deriv ?_
        rw [e.1]; push_cast; rfl
      · refine ((hasDerivAt_pcfξ h).ofReal_comp.congr_of_eventuallyEq (hev.mono fun x hx => (lg_real_gt hx).2.2.1)).congr_deriv ?_
        rw [e.1]
  obtain ⟨r0, d1, d2⟩ := hr
  refine ⟨d2, (((hasDerivAt_id (t : ℂ)).comp_ofReal).div d1 r0).congr_deriv ?_⟩
  have hq : lgr 1 (t : ℂ) ^ 2 = (t : ℂ) ^ 2 - 1 := lgr_sq 1 t
  have e : lgp 1 (t : ℂ) ^ 2 - 1 = 1 / lgr 1 (t : ℂ) ^ 2 := by rw [lgp, div_pow]; field_simp; linear_combination -hq
  rw [e]
  simp only [id]
  field_simp
  linear_combination hq

/-- `dζ/dt = 1/φ²`. -/
theorem hasDerivAt_pcfζ {t : ℝ} (h1 : -1 < t) (ht : t ≠ 1) : HasDerivAt pcfζ (1 / pcfφ t ^ 2) t := by
  have key {X X' : ℝ} (hX : 0 < X) (q : ℝ) (hq : 0 < q) (hz : pcfφ t = ((3 / 2 * X) ^ (2 / 3 : ℝ) / q) ^ (1 / 4 : ℝ)) (hX' : X' = √q) :
      3 / 2 * X' * (2 / 3) * (3 / 2 * X) ^ (2 / 3 - 1 : ℝ) = 1 / pcfφ t ^ 2 := by
    have hY : 0 < 3 / 2 * X := by positivity
    have h3 : pcfφ t ^ 2 = (3 / 2 * X) ^ (1 / 3 : ℝ) / √q := by
      rw [hz, ← Real.rpow_mul_natCast (by positivity), Real.div_rpow (by positivity) hq.le, ← Real.rpow_mul hY.le, Real.sqrt_eq_rpow]; norm_num
    have hs := Real.sqrt_pos.2 hq
    have h4 : (3 / 2 * X) ^ (2 / 3 - 1 : ℝ) = ((3 / 2 * X) ^ (1 / 3 : ℝ))⁻¹ := by rw [← Real.rpow_neg hY.le]; norm_num
    rw [h3, h4, hX']; field_simp
  rcases lt_or_gt_of_ne ht with h | h
  · have hη := pcfη_pos h1.le h
    have hq : 0 < 1 - t ^ 2 := by nlinarith
    have d := ((((hasDerivAt_pcfη h1 h).const_mul (3 / 2)).rpow_const (p := 2 / 3) (Or.inl (by positivity)))).neg
    refine (d.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioo_mem_nhds h1 h] with x hx using (pcfζ_lt hx.1.le hx.2).1
    · rw [← key hη (1 - t ^ 2) hq (by rw [pcfφ_ne ht, (pcfζ_lt h1.le h).1, ← neg_div_neg_eq, neg_neg]; congr 2; ring) rfl]; ring
  · have hξ := pcfξ_pos h
    have hq : 0 < t ^ 2 - 1 := by nlinarith
    have d := (((hasDerivAt_pcfξ h).const_mul (3 / 2)).rpow_const (p := 2 / 3) (Or.inl (by positivity)))
    refine (d.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds h] with x hx using (pcfζ_gt hx).1
    · rw [← key hξ (t ^ 2 - 1) hq (by rw [pcfφ_ne ht, (pcfζ_gt h).1]) rfl]

/-- **DLMF 12.10.45**: `χ(ζ) = (1 − 2t(φ(ζ))⁶)/(4ζ)`. -/
noncomputable def pcfχζ (t : ℝ) : ℝ := (1 - 2 * t * pcfφ t ^ 6) / (4 * pcfζ t)

theorem pcfφ_pow_four {t : ℝ} (h1 : -1 < t) (ht : t ≠ 1) : pcfφ t ^ 4 = pcfζ t / (t ^ 2 - 1) := by
  rw [pcfφ_ne ht, ← Real.rpow_mul_natCast (pcfζ_div_pos h1 ht).le]; norm_num

/-- **DLMF 12.10.45**: `χ(ζ) = φ′(ζ)/φ(ζ)`; the derivative with respect to `ζ` is `φ² d/dt`. -/
theorem dlmf_12_10_45 {t : ℝ} (h1 : -1 < t) (ht : t ≠ 1) : DifferentiableAt ℝ pcfφ t ∧ deriv pcfφ t / deriv pcfζ t / pcfφ t = pcfχζ t := by
  have hφ := pcfφ_pos h1
  have hpos := pcfζ_div_pos h1 ht
  have hq : t ^ 2 - 1 ≠ 0 := fun h => by rw [h, div_zero] at hpos; exact lt_irrefl _ hpos
  have hz : pcfζ t ≠ 0 := fun h => by rw [h, zero_div] at hpos; exact lt_irrefl _ hpos
  have h4 := pcfφ_pow_four h1 ht
  have dz := hasDerivAt_pcfζ h1 ht
  have d1 : HasDerivAt (fun x : ℝ => pcfζ x / (x ^ 2 - 1)) ((1 / pcfφ t ^ 2 * (t ^ 2 - 1) - pcfζ t * (2 * t)) / (t ^ 2 - 1) ^ 2) t := by
    have := dz.div ((hasDerivAt_pow 2 t).sub_const 1) hq
    exact this.congr_deriv (by push_cast; ring)
  have hev : ∀ᶠ x in 𝓝 t, x ≠ 1 ∧ -1 < x := inter_mem (isOpen_ne.mem_nhds ht) (Ioi_mem_nhds h1)
  have dφ : HasDerivAt pcfφ (pcfφ t / (4 * (pcfζ t / (t ^ 2 - 1))) * ((1 / pcfφ t ^ 2 * (t ^ 2 - 1) - pcfζ t * (2 * t)) / (t ^ 2 - 1) ^ 2)) t := by
    refine ((d1.rpow_const (p := 1 / 4) (Or.inl hpos.ne')).congr_of_eventuallyEq (hev.mono fun x hx => pcfφ_ne hx.1)).congr_deriv ?_
    rw [Real.rpow_sub hpos, Real.rpow_one, ← pcfφ_ne ht]; field_simp
  refine ⟨dφ.differentiableAt, ?_⟩
  rw [dφ.deriv, dz.deriv, pcfχζ]
  have h5 : pcfζ t = pcfφ t ^ 4 * (t ^ 2 - 1) := by rw [h4]; field_simp
  rw [h5]
  field_simp

/-! ### 12.10.44 -/

/-- `u_{k+1} − v_{k+1} = (k + 1/6)u_k = (1/6 − k)v_k`. -/
theorem airyU_sub_airyV (k : ℕ) : airyU (k + 1) - airyV (k + 1) = (k + 1 / 6) * airyU k ∧ airyU (k + 1) - airyV (k + 1) = (1 / 6 - k) * airyV k := by
  have h3 : (1 - 6 * (k : ℝ)) ≠ 0 := fun h => by
    have : (6 * k : ℝ) = 1 := by linarith
    have : 6 * k = 1 := by exact_mod_cast this
    omega
  have h4 : (1 - 6 * ((k + 1 : ℕ) : ℝ)) ≠ 0 := by push_cast; have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
  have e : airyU (k + 1) - airyV (k + 1) = (k + 1 / 6) * airyU k := by
    rw [airyV, show airyU (k + 1) = (6 * k + 1) * (6 * k + 3) * (6 * k + 5) / ((2 * k + 1) * 216 * (k + 1)) * airyU k from rfl]
    push_cast at h4 ⊢
    have h5 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have h6 : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp; ring
  refine ⟨e, e.trans ?_⟩
  have h5 : (1 / 6 - (k : ℝ)) * ((6 * k + 1) / (1 - 6 * k)) = k + 1 / 6 := by field_simp
  rw [airyV, ← mul_assoc, h5]

/-- `Q_{s,ξ}`. -/
noncomputable def lgcQD (t : ℂ) (s : ℕ) : ℂ := -(lgp 1 t ^ 2 - 1) ^ 2 * aeval (lgp 1 t) (derivative (lgQ s))

/-- `V_{k+1} = Q_{k+1} + ½p(p² − 1)Q_k − Q_{k,ξ}` in the convolutions. -/
theorem lgConv_V (t : ℂ) (w : ℕ → ℂ) (N : ℕ) : lgConv (lgcV t) w (N + 1) = lgConv (lgcQ t) w (N + 1) + 1 / 2 * lgp 1 t * (lgp 1 t ^ 2 - 1) * lgConv (lgcQ t) w N - lgConv (lgcQD t) w N := by
  rw [lgConv, lgConv, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ, lgConv, lgConv, Finset.mul_sum, add_assoc, add_sub_assoc, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun p _ => ?_)
  have : lgcV t (p.1 + 1) = lgcQ t (p.1 + 1) + 1 / 2 * lgp 1 t * (lgp 1 t ^ 2 - 1) * lgcQ t p.1 - lgcQD t p.1 := by
    simp only [lgcV, lgcQ, lgcQD, lgDer, map_add, map_mul, map_sub, map_pow, aeval_X, aeval_C, map_one, eq_ratCast]; push_cast; ring
  simp only [this]; ring

/-- The derivative of a convolution with `aₛ/ξˢ` along the real axis. -/
theorem hasDerivAt_lgConv {t : ℝ} (h1 : -1 < t) (ht : t ≠ 1) (a : ℕ → ℝ) (N : ℕ) : HasDerivAt (fun x : ℝ => lgConv (lgcQ x) (fun s => (a s : ℂ) / lgξ 1 x ^ s) N)
    (lgr 1 t * (lgConv (lgcQD t) (fun s => (a s : ℂ) / lgξ 1 t ^ s) N - lgConv (lgcQ t) (fun s => (s : ℂ) * ((a s : ℂ) / lgξ 1 t ^ s) / lgξ 1 t) N)) t := by
  obtain ⟨d1, d2⟩ := hasDerivAt_lg_line h1 ht
  have hL := (lgAiry_real h1 ht).1
  have hξ0 : lgξ 1 (t : ℂ) ≠ 0 := by rw [← hL.xi]; exact mul_ne_zero (by norm_num) fun h0 => hL.ζ_ne ((cpow_eq_zero_iff _ _).1 h0).1
  unfold lgConv
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine HasDerivAt.fun_sum fun p _ => ?_
  have e1 : HasDerivAt (fun x : ℝ => lgcQ x p.1) (lgr 1 t * lgcQD t p.1) t :=
    (HasDerivAt.comp (h₂ := fun z : ℂ => aeval z (lgQ p.1)) t (Polynomial.hasDerivAt_aeval (lgQ p.1) (lgp 1 (t : ℂ))) d2).congr_deriv (by rw [lgcQD]; ring)
  have e2 : HasDerivAt (fun x : ℝ => (a p.2 : ℂ) / lgξ 1 x ^ p.2) (-(lgr 1 t * ((p.2 : ℂ) * ((a p.2 : ℂ) / lgξ 1 t ^ p.2) / lgξ 1 t))) t := by
    refine ((hasDerivAt_const t (a p.2 : ℂ)).div (d1.pow p.2) (pow_ne_zero _ hξ0)).congr_deriv ?_
    rcases p.2 with _ | j
    · simp
    · simp only [Pi.pow_apply, Nat.add_sub_cancel]; push_cast; field_simp; ring
  exact (e1.mul e2).congr_deriv (by ring)

/-- `∑Qᵢ(u_j − v_j)ξ^{−j}` with `u_{j+1} − v_{j+1} = c_j`. -/
theorem lgConv_sub (t : ℂ) (Q : ℕ → ℂ) (c : ℕ → ℂ) (hc : ∀ j, ((airyU (j + 1) : ℝ) : ℂ) - (airyV (j + 1) : ℝ) = c j) (N : ℕ) :
    lgConv Q (lgcu t) (N + 1) - lgConv Q (lgcv t) (N + 1) = lgConv Q (fun j => c j / lgξ 1 t ^ j / lgξ 1 t) N := by
  rw [lgConv, lgConv, ← Finset.sum_sub_distrib, Finset.Nat.sum_antidiagonal_succ', lgConv]
  have h0 : airyU 0 = airyV 0 := by simp [airyV]
  rw [show Q (N + 1) * lgcu t 0 - Q (N + 1) * lgcv t 0 = 0 by rw [lgcu, lgcv, h0, sub_self], zero_add]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← hc]; simp only [lgcu, lgcv]; rw [pow_succ]; ring

/-- **DLMF 12.10.44**: `Cₛ = χAₛ + Aₛ′ + ζBₛ`, `D₀ = A₀`, `Dₛ₊₁ = Aₛ₊₁ + χBₛ + Bₛ′`; the derivatives with respect to `ζ` are `φ² d/dt`. -/
theorem dlmf_12_10_44 {t : ℝ} (h1 : -1 < t) (ht : t ≠ 1) (s : ℕ) : (DifferentiableAt ℝ (pcfAs' s) t ∧ DifferentiableAt ℝ (pcfBs' s) t) ∧
    pcfCs' s t = pcfχζ t * pcfAs' s t + deriv (pcfAs' s) t / deriv pcfζ t + pcfζ t * pcfBs' s t ∧ pcfDs' 0 t = pcfAs' 0 t ∧
    pcfDs' (s + 1) t = pcfAs' (s + 1) t + pcfχζ t * pcfBs' s t + deriv (pcfBs' s) t / deriv pcfζ t := by
  have hev : ∀ᶠ x : ℝ in 𝓝 t, x ≠ 1 ∧ -1 < x := inter_mem (isOpen_ne.mem_nhds ht) (Ioi_mem_nhds h1)
  have hL := (lgAiry_real h1 ht).1
  have dz := hasDerivAt_pcfζ h1 ht
  have hφ := pcfφ_pos h1
  have hφc : (pcfφ t : ℂ) ≠ 0 := ofReal_ne_zero.2 hφ.ne'
  set w : ℂ := pcfφ t * lgρ 1 t with hw
  have hw0 : w ≠ 0 := mul_ne_zero hL.φ_ne hL.ρ_ne
  have hζ : (pcfζ t : ℂ) = w ^ 4 := by rw [hw, hL.rho, ← cpow_nat_mul]; norm_num
  have hξ : lgξ 1 (t : ℂ) = 2 / 3 * w ^ 6 := by rw [← hL.xi, hw, hL.rho, ← cpow_nat_mul]; congr 2; norm_num
  have hwr : w ^ 2 = pcfφ t ^ 2 * lgr 1 t := by rw [hw, mul_pow, lgρ_sq]
  have hr0 : lgr 1 (t : ℂ) ≠ 0 := by rw [← lgρ_sq]; exact pow_ne_zero 2 hL.ρ_ne
  -- `χ = w²(1/(6ξ) − ½p(p² − 1))`
  have hχ : (pcfχζ t : ℂ) = w ^ 2 * (1 / (6 * lgξ 1 t) - 1 / 2 * lgp 1 t * (lgp 1 t ^ 2 - 1)) := by
    have hq : lgr 1 (t : ℂ) ^ 2 = (t : ℂ) ^ 2 - 1 := lgr_sq 1 t
    have e : lgp 1 (t : ℂ) ^ 2 - 1 = 1 / lgr 1 (t : ℂ) ^ 2 := by rw [lgp, div_pow]; field_simp; linear_combination -hq
    have hφ6 : (pcfφ t : ℂ) ^ 6 = w ^ 6 / lgr 1 (t : ℂ) ^ 3 := by rw [show w ^ 6 = (w ^ 2) ^ 3 by ring, hwr]; field_simp
    rw [pcfχζ]; push_cast
    rw [hφ6, hζ, hξ, e, lgp]; field_simp; ring
  -- the functions near `t`
  have cA (s : ℕ) : ∀ᶠ x : ℝ in 𝓝 t, ((pcfAs' s x : ℝ) : ℂ) = pcfcoA s x := hev.mono fun x hx => by rw [pcfAs', pcfAtOne_ne hx.1]; exact (pcf_coeff_eq hx.2 hx.1 s).1.symm
  have cB (s : ℕ) : ∀ᶠ x : ℝ in 𝓝 t, ((pcfBs' s x : ℝ) : ℂ) = -pcfcoB s x / (pcfφ x * lgρ 1 x) ^ 2 := hev.mono fun x hx => by
    rw [pcfBs', pcfAtOne_ne hx.1]; exact (pcf_coeff_eq hx.2 hx.1 s).2.1.symm
  have vC : ((pcfCs' s t : ℝ) : ℂ) = -w ^ 2 * pcfcoC s t := by rw [pcfCs', pcfAtOne_ne ht]; exact (pcf_coeff_eq h1 ht s).2.2.1.symm
  have vD (s : ℕ) : ((pcfDs' s t : ℝ) : ℂ) = pcfcoD s t := by rw [pcfDs', pcfAtOne_ne ht]; exact (pcf_coeff_eq h1 ht s).2.2.2.symm
  have vA (s : ℕ) := (cA s).self_of_nhds
  have vB := (cB s).self_of_nhds
  have dA : HasDerivAt (fun x : ℝ => ((pcfAs' s x : ℝ) : ℂ)) (lgr 1 t * (lgConv (lgcQD t) (lgcv t) (2 * s) - lgConv (lgcQ t) (fun s => (s : ℂ) * ((airyV s : ℂ) / lgξ 1 t ^ s) / lgξ 1 t) (2 * s))) t :=
    (hasDerivAt_lgConv h1 ht airyV (2 * s)).congr_of_eventuallyEq (cA s)
  have dB0 : HasDerivAt (fun x : ℝ => pcfcoB s x) (lgr 1 t * (lgConv (lgcQD t) (lgcu t) (2 * s + 1) - lgConv (lgcQ t) (fun s => (s : ℂ) * ((airyU s : ℂ) / lgξ 1 t ^ s) / lgξ 1 t) (2 * s + 1))) t :=
    hasDerivAt_lgConv h1 ht airyU (2 * s + 1)
  -- `W = (φρ)² = ζ^{½}`
  have dW : HasDerivAt (fun x : ℝ => ((pcfφ x : ℂ) * lgρ 1 x) ^ 2) (1 / (2 * w ^ 2 * pcfφ t ^ 2)) t := by
    have hW {x : ℝ} (hx : -1 < x) : ((pcfφ x : ℂ) * lgρ 1 x) ^ 2 = pcfφ x ^ 2 * lgr 1 x := by rw [mul_pow, lgρ_sq]
    rcases lt_or_gt_of_ne ht with h | h
    · have e {x : ℝ} (hx : -1 < x) (hx1 : x < 1) : ((pcfφ x : ℂ) * lgρ 1 x) ^ 2 = I * (√(-pcfζ x) : ℝ) := by
        have h0 : 0 < 1 - x ^ 2 := by nlinarith
        have h5 : pcfφ x ^ 2 * √(1 - x ^ 2) = √(-pcfζ x) := by
          refine ((Real.sqrt_eq_iff_mul_self_eq (by linarith [(pcfζ_lt hx.le hx1).2]) (by positivity)).2 ?_).symm
          have h6 := pcfφ_pow_four hx hx1.ne
          have h7 : x ^ 2 - 1 ≠ 0 := by linarith
          rw [eq_div_iff h7] at h6
          have h8 := Real.sq_sqrt h0.le
          linear_combination h6 - pcfφ x ^ 4 * h8
        rw [hW hx, (lg_real_lt (abs_lt.2 ⟨hx, hx1⟩)).1, ← h5]; push_cast; ring
      have hneg : 0 < -pcfζ t := by linarith [(pcfζ_lt h1.le h).2]
      have d := ((dz.neg.sqrt hneg.ne').ofReal_comp.const_mul I).congr_of_eventuallyEq (f₁ := fun x : ℝ => ((pcfφ x : ℂ) * lgρ 1 x) ^ 2)
        (by filter_upwards [Ioo_mem_nhds h1 h] with x hx using e hx.1 hx.2)
      refine d.congr_deriv ?_
      have hsc : ((√(-pcfζ t) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hneg).ne'
      rw [hw, e h1 h]; push_cast; field_simp; linear_combination (-1 : ℂ) * I_sq - I ^ 2 * mul_inv_cancel₀ hsc
    · have e {x : ℝ} (hx1 : 1 < x) : ((pcfφ x : ℂ) * lgρ 1 x) ^ 2 = (√(pcfζ x) : ℝ) := by
        have h0 : 0 < x ^ 2 - 1 := by nlinarith
        have hx : -1 < x := by linarith
        have h5 : pcfφ x ^ 2 * √(x ^ 2 - 1) = √(pcfζ x) := by
          refine ((Real.sqrt_eq_iff_mul_self_eq (pcfζ_gt hx1).2.le (by positivity)).2 ?_).symm
          have h6 := pcfφ_pow_four hx hx1.ne'
          rw [eq_div_iff h0.ne'] at h6
          have h8 := Real.sq_sqrt h0.le
          linear_combination -(pcfφ x ^ 4 * h8) - h6
        rw [hW hx, (lg_real_gt hx1).1, ← h5]; push_cast; ring
      have hpos := (pcfζ_gt h).2
      have d := (dz.sqrt hpos.ne').ofReal_comp.congr_of_eventuallyEq (f₁ := fun x : ℝ => ((pcfφ x : ℂ) * lgρ 1 x) ^ 2)
        (by filter_upwards [Ioi_mem_nhds h] with x hx using e hx)
      refine d.congr_deriv ?_
      have hsc : ((√(pcfζ t) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hpos).ne'
      rw [hw, e h]; push_cast; field_simp
  have dB : HasDerivAt (fun x : ℝ => ((pcfBs' s x : ℝ) : ℂ)) _ t := ((dB0.neg.div dW (pow_ne_zero 2 hw0))).congr_of_eventuallyEq (cB s)
  -- real derivatives
  have real {f : ℝ → ℝ} {D : ℂ} (h : HasDerivAt (fun x : ℝ => ((f x : ℝ) : ℂ)) D t) : HasDerivAt f D.re t ∧ ((D.re : ℝ) : ℂ) = D := by
    have k1 := reCLM.hasFDerivAt.comp_hasDerivAt t h
    have k2 := imCLM.hasFDerivAt.comp_hasDerivAt t h
    have k3 : HasDerivAt f D.re t := by simpa [Function.comp_def] using k1
    have k4 : D.im = 0 := by
      have k5 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) D.im t := by simpa [Function.comp_def] using k2
      exact k5.unique (hasDerivAt_const t 0)
    exact ⟨k3, Complex.ext (by simp) (by simp [k4])⟩
  obtain ⟨rA, eA⟩ := real dA
  obtain ⟨rB, eB⟩ := real dB
  -- the convolutions
  have q1 : lgConv (lgcQ t) (lgcv t) (2 * s + 1) = pcfcoB s t - (1 / (6 * lgξ 1 t) * pcfcoA s t - lgConv (lgcQ t) (fun s => (s : ℂ) * ((airyV s : ℂ) / lgξ 1 t ^ s) / lgξ 1 t) (2 * s)) := by
    have h5 := lgConv_sub t (lgcQ t) (fun j => ((1 / 6 - j) * airyV j : ℝ)) (fun j => by rw [← ofReal_sub, (airyU_sub_airyV j).2]) (2 * s)
    have h6 : lgConv (lgcQ t) (fun j => (((1 / 6 - j) * airyV j : ℝ) : ℂ) / lgξ 1 t ^ j / lgξ 1 t) (2 * s) =
        1 / (6 * lgξ 1 t) * pcfcoA s t - lgConv (lgcQ t) (fun s => (s : ℂ) * ((airyV s : ℂ) / lgξ 1 t ^ s) / lgξ 1 t) (2 * s) := by
      rw [pcfcoA, lgConv, lgConv, lgConv, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [lgcv]; push_cast; ring
    rw [h6] at h5
    rw [pcfcoB]; linear_combination -h5
  have q2 : lgConv (lgcQ t) (lgcu t) (2 * (s + 1)) = pcfcoA (s + 1) t + (1 / (6 * lgξ 1 t) * pcfcoB s t + lgConv (lgcQ t) (fun s => (s : ℂ) * ((airyU s : ℂ) / lgξ 1 t ^ s) / lgξ 1 t) (2 * s + 1)) := by
    have h5 := lgConv_sub t (lgcQ t) (fun j => ((j + 1 / 6) * airyU j : ℝ)) (fun j => by rw [← ofReal_sub, (airyU_sub_airyV j).1]) (2 * s + 1)
    have h6 : lgConv (lgcQ t) (fun j => (((j + 1 / 6) * airyU j : ℝ) : ℂ) / lgξ 1 t ^ j / lgξ 1 t) (2 * s + 1) =
        1 / (6 * lgξ 1 t) * pcfcoB s t + lgConv (lgcQ t) (fun s => (s : ℂ) * ((airyU s : ℂ) / lgξ 1 t ^ s) / lgξ 1 t) (2 * s + 1) := by
      rw [pcfcoB, lgConv, lgConv, lgConv, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [lgcu]; push_cast; ring
    rw [h6, show 2 * s + 1 + 1 = 2 * (s + 1) by ring] at h5
    rw [pcfcoA]; linear_combination h5
  have q3 : pcfcoC s t = lgConv (lgcQ t) (lgcv t) (2 * s + 1) + 1 / 2 * lgp 1 t * (lgp 1 t ^ 2 - 1) * pcfcoA s t - lgConv (lgcQD t) (lgcv t) (2 * s) := lgConv_V t (lgcv t) (2 * s)
  have q4 : pcfcoD (s + 1) t = lgConv (lgcQ t) (lgcu t) (2 * (s + 1)) + 1 / 2 * lgp 1 t * (lgp 1 t ^ 2 - 1) * pcfcoB s t - lgConv (lgcQD t) (lgcu t) (2 * s + 1) := lgConv_V t (lgcu t) (2 * s + 1)
  have hξ0 : lgξ 1 (t : ℂ) ≠ 0 := by rw [hξ]; exact mul_ne_zero (by norm_num) (pow_ne_zero 6 hw0)
  have hφr : lgr 1 (t : ℂ) = w ^ 2 / pcfφ t ^ 2 := by rw [hwr]; field_simp
  refine ⟨⟨rA.differentiableAt, rB.differentiableAt⟩, ofReal_injective ?_, ?_, ofReal_injective ?_⟩
  · push_cast
    rw [rA.deriv, dz.deriv, eA, vC, vA s, vB, hχ, hζ, q3, q1, ← hw, hφr]
    push_cast
    field_simp
    ring
  · refine ofReal_injective ?_
    rw [vD 0, vA 0, pcfcoD, pcfcoA]
    simp [lgConv, lgcV, lgcQ, lgcu, lgcv, lgDer, airyV]
  · push_cast
    rw [rB.deriv, dz.deriv, eB, vD (s + 1), vA (s + 1), vB, hχ, q4, q2, ← hw, hφr]
    generalize lgConv (lgcQ t) (fun s => (s : ℂ) * ((airyU s : ℂ) / lgξ 1 t ^ s) / lgξ 1 t) (2 * s + 1) = E
    rw [hξ]
    simp only [Pi.neg_apply]
    push_cast
    field_simp
    ring

/-! ### The envelope of `U` and `Ū` -/

/-- **§12.2(vi)**, large `|a|`: `U = F cos θ`, `Ū = F sin θ` (12.2.22) have the same envelope `F(−½μ², μt√2) = 2g(μ)(1 − t²)^{−¼}(1 + O(μ^{−2}))`, uniformly for `|t| ≤ 1 − δ`. -/
theorem pcfF_envelope {δ : ℝ} (hδ : 0 < δ) : ∃ C u₀ : ℝ, ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ∀ t : ℝ, |t| ≤ 1 - δ →
    |pcfF (-(1 / 2 * μ ^ 2)) (μ * t * √2) / (2 * pcfg μ / (1 - t ^ 2) ^ (1 / 4 : ℝ)) - 1| ≤ C / μ ^ 2 := by
  obtain ⟨C, u₀, -, -, h⟩ := exists_pcfNm_bound hδ 1
  refine ⟨C, u₀, fun μ hμ hu t ht => ?_⟩
  have ht1 : |t| < 1 := by linarith
  have h0 : 0 < 1 - t ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  have k := (h μ hμ hu t (lgUp_of_real ht1) (by rwa [ofReal_re])).1
  obtain ⟨-, e1, e2⟩ := lg_real_lt ht1
  obtain ⟨u1, u2, -, -⟩ := pcfμ_real μ t
  have hg := pcfg_pos hμ
  have hr0 : 0 < (1 - t ^ 2) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos h0 _
  have hS : lgS lgQ 1 1 (μ ^ 2) (lgp 1 t) = 1 := by simp [lgS, lgQ_zero]
  rw [hS, pow_one] at k
  have hF : ‖pcfNm μ t‖ = pcfF (-(1 / 2 * μ ^ 2)) (μ * t * √2) / (2 * pcfg μ / (1 - t ^ 2) ^ (1 / 4 : ℝ)) := by
    have n1 : ‖cexp (((μ ^ 2 : ℝ) : ℂ) * lgξ 1 t)‖ = 1 := by
      rw [e2, show ((μ ^ 2 : ℝ) : ℂ) * -(I * (pcfη t : ℝ)) = ((-(μ ^ 2 * pcfη t) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
    have n2 : ‖cexp (π / 4 * I)‖ = 1 := by rw [show (π / 4 * I : ℂ) = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
    have n3 : ‖pcfVμ μ t + I * pcfUμ μ t‖ = pcfF (-(1 / 2 * μ ^ 2)) (μ * t * √2) := by
      rw [u1, u2, mul_comm I, Complex.norm_add_mul_I, pcfF, pcfUbar, show 1 / 2 - -(1 / 2 * μ ^ 2) = 1 / 2 + 1 / 2 * μ ^ 2 by ring, add_comm]
    rw [pcfNm, norm_mul, norm_neg, norm_I, one_mul, norm_div, norm_mul, norm_mul, n1, n3, e1, norm_mul, n2, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg hg.le]
    field_simp
  rw [← hF]
  have := abs_norm_sub_norm_le (pcfNm μ t) 1
  rw [norm_one] at this
  exact this.trans k

end Azurite.DLMF
