/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20Smooth

@[expose] public section

/-!
# Bessel's equation in the variable `ζ` (DLMF §10.20)

If `u` solves `z²u″ + zu′ + ν²(z² − 1)u = 0` on `z > 0` (e.g. `u(z) = 𝒞_ν(νz)`), then
`W(ζ) = q(ζ)^{−1/2} u(z(ζ))` solves `W″ = (ν²ζ + ψ(ζ))W` on all of `ℝ` (`liouville_bessel`), with
`ψ = ¾(q′/q)² − ½q″/q` (`unifPsiL`), `C^∞` on `ℝ` and equal to the `ψ` of 10.20.10–10.20.11 off
`ζ = 0` (`unifPsiL_eq`). Note `q^{−1/2} = ((1 − z²)/ζ)^{1/4}`, DLMF's prefactor.
-/

open Filter Topology Set
open scoped ContDiff Real

namespace Azurite.DLMF

/-- `ψ = ¾(q′/q)² − ½q″/q`. -/
noncomputable def unifPsiL (ζ : ℝ) : ℝ :=
  3 / 4 * (deriv unifQ ζ / unifQ ζ) ^ 2 - 1 / 2 * (deriv (deriv unifQ) ζ / unifQ ζ)

theorem contDiff_unifPsiL : ContDiff ℝ ∞ unifPsiL := by
  have hq := contDiff_unifQ
  have h1 : ContDiff ℝ ∞ (deriv unifQ) := hq.iterate_deriv 1
  have h2 : ContDiff ℝ ∞ (deriv (deriv unifQ)) := hq.iterate_deriv 2
  have hne : ∀ ζ, unifQ ζ ≠ 0 := fun ζ => (unifQ_pos ζ).ne'
  unfold unifPsiL
  exact (contDiff_const.mul ((h1.div hq hne).pow 2)).sub (contDiff_const.mul (h2.div hq hne))

theorem hasDerivAt_deriv_unifQ (ζ : ℝ) :
    HasDerivAt (deriv unifQ) (deriv (deriv unifQ) ζ) ζ :=
  ((contDiff_unifQ.iterate_deriv 1).differentiable (by simp) ζ).hasDerivAt

/-- `q′ = q/(2ζ) + q² − q⁴/ζ` off `0`. -/
theorem deriv_unifQ_eq {ζ : ℝ} (hζ : ζ ≠ 0) :
    deriv unifQ ζ = unifQ ζ / (2 * ζ) + unifQ ζ ^ 2 - unifQ ζ ^ 4 / ζ := by
  have h := unifQ_ode ζ
  field_simp
  linear_combination 2 * h

theorem unifPsi_eq_explicit {ζ : ℝ} (hζ : ζ ≠ 0) :
    unifPsi ζ = (5 / ζ ^ 2 + 4 * unifQ ζ ^ 2 * (1 - unifQ ζ ^ 2 / ζ) * (5 * unifQ ζ ^ 2 / ζ - 1)) /
      16 := by
  have h := ueFun_uePsi16 hζ
  simp only [unifPsi, unifPsiNum] at h ⊢
  have : ζ ^ 2 ≠ 0 := pow_ne_zero 2 hζ
  field_simp
  linear_combination h

/-- **`ψ = ¾(q′/q)² − ½q″/q` is DLMF's `ψ`** off `ζ = 0`. -/
theorem unifPsiL_eq {ζ : ℝ} (hζ : ζ ≠ 0) : unifPsiL ζ = unifPsi ζ := by
  have hq := unifQ_pos ζ
  -- `q″` from differentiating `q′ = q/(2ζ) + q² − q⁴/ζ`
  have hev : deriv unifQ =ᶠ[𝓝 ζ] fun t => unifQ t / (2 * t) + unifQ t ^ 2 - unifQ t ^ 4 / t := by
    filter_upwards [isOpen_ne.mem_nhds hζ] with t ht using deriv_unifQ_eq ht
  have hq1 := hasDerivAt_unifQ ζ
  have hd : HasDerivAt (fun t => unifQ t / (2 * t) + unifQ t ^ 2 - unifQ t ^ 4 / t)
      ((deriv unifQ ζ * (2 * ζ) - unifQ ζ * 2) / (2 * ζ) ^ 2 + 2 * unifQ ζ * deriv unifQ ζ -
        (4 * unifQ ζ ^ 3 * deriv unifQ ζ * ζ - unifQ ζ ^ 4) / ζ ^ 2) ζ := by
    have h1 := hq1.div ((hasDerivAt_id ζ).const_mul 2) (by simpa using hζ)
    have h2 := hq1.pow 2
    have h3 := (hq1.pow 4).div (hasDerivAt_id ζ) hζ
    refine ((h1.add h2).sub h3).congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
    ring
  have hq2 : deriv (deriv unifQ) ζ = _ := hev.deriv_eq.trans hd.deriv
  rw [unifPsi_eq_explicit hζ, unifPsiL, hq2, deriv_unifQ_eq hζ]
  field_simp
  ring

theorem unifQ_rpow_three_halves (ζ : ℝ) :
    unifQ ζ ^ (-(1 / 2 : ℝ) - 1) = unifQ ζ ^ (-(1 / 2 : ℝ)) / unifQ ζ := by
  rw [Real.rpow_sub_one (unifQ_pos ζ).ne']

theorem unifQ_rpow_five_halves (ζ : ℝ) :
    unifQ ζ ^ (-(1 / 2 : ℝ) - 1 - 1) = unifQ ζ ^ (-(1 / 2 : ℝ)) / unifQ ζ ^ 2 := by
  rw [Real.rpow_sub_one (unifQ_pos ζ).ne', Real.rpow_sub_one (unifQ_pos ζ).ne']; ring

/-- `W = q^{−1/2}u(z(ζ))`. -/
noncomputable def liouvilleW (u : ℝ → ℝ) (t : ℝ) : ℝ := unifQ t ^ (-(1 / 2 : ℝ)) * u (unifZOf t)

/-- `W′ = −½q^{−3/2}q′u(z) − q^{1/2} z u′(z)`. -/
noncomputable def liouvilleWd (u u' : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv unifQ t * (-(1 / 2)) * unifQ t ^ (-(1 / 2 : ℝ) - 1) * u (unifZOf t) +
    unifQ t ^ (-(1 / 2 : ℝ)) * (u' (unifZOf t) * -(unifZOf t * unifQ t))

/-- **The Liouville transformation of Bessel's equation** (DLMF §10.20): if
`z²u″ + zu′ + ν²(z² − 1)u = 0` on `z > 0`, then `W = q^{−1/2} u(z(ζ))` solves
`W″ = (ν²ζ + ψ)W` on `ℝ`. -/
theorem liouville_bessel {ν : ℝ} {u u' : ℝ → ℝ} (hu : ∀ x, 0 < x → HasDerivAt u (u' x) x)
    (hu' : ∀ x, 0 < x → HasDerivAt u' (-(x * u' x + ν ^ 2 * (x ^ 2 - 1) * u x) / x ^ 2) x)
    (ζ : ℝ) : HasDerivAt (liouvilleW u) (liouvilleWd u u' ζ) ζ ∧
      HasDerivAt (liouvilleWd u u') ((ν ^ 2 * ζ + unifPsiL ζ) * liouvilleW u ζ) ζ := by
  set W' : ℝ → ℝ := liouvilleWd u u'
  refine ⟨?_, ?_⟩
  · have hR := (hasDerivAt_unifQ ζ).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (unifQ_pos ζ).ne')
    have hU := (hu _ (unifZOf_pos ζ)).comp ζ (hasDerivAt_unifZOf ζ)
    exact (hR.mul hU).congr_deriv (by simp only [W', liouvilleWd, Function.comp_apply])
  · have hq := unifQ_pos ζ
    have hz := unifZOf_pos ζ
    have hZ := hasDerivAt_unifZOf ζ
    have hQ := hasDerivAt_unifQ ζ
    have hQ2 := hasDerivAt_deriv_unifQ ζ
    have hR := hQ.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hq.ne')
    have hR3 := hQ.rpow_const (p := -(1 / 2 : ℝ) - 1) (Or.inl hq.ne')
    have hU := (hu _ hz).comp ζ hZ
    have hU' := (hu' _ hz).comp ζ hZ
    have hd := (((hQ2.mul_const (-(1 / 2))).mul hR3).mul hU).add
      (hR.mul (hU'.mul (hZ.mul hQ).neg))
    refine hd.congr_deriv ?_
    have hsq := unifQ_sq_mul ζ
    simp only [Function.comp_apply, Pi.mul_apply, Pi.neg_apply, liouvilleW]
    rw [unifQ_rpow_five_halves, unifQ_rpow_three_halves, unifPsiL]
    field_simp
    linear_combination 16 * u (unifZOf ζ) * unifQ ζ ^ 2 * ν ^ 2 * hsq

/-! ### The coefficients as `C^∞` functions on `ℝ` -/

/-- **`A_k(ζ)`** (10.20.10), the `C^∞` function on `ℝ`. -/
noncomputable def unifAc (k : ℕ) : ℝ → ℝ := Classical.choose (unifA_smooth k)

/-- **`B_k(ζ)`** (10.20.11), the `C^∞` function on `ℝ`. -/
noncomputable def unifBc (k : ℕ) : ℝ → ℝ := Classical.choose (unifB_smooth k)

theorem contDiff_unifAc (k : ℕ) : ContDiff ℝ ∞ (unifAc k) := (Classical.choose_spec (unifA_smooth k)).1
theorem contDiff_unifBc (k : ℕ) : ContDiff ℝ ∞ (unifBc k) := (Classical.choose_spec (unifB_smooth k)).1

theorem unifAc_eq {k : ℕ} {ζ : ℝ} (hζ : ζ ≠ 0) : unifAc k ζ = unifA k ζ :=
  ((Classical.choose_spec (unifA_smooth k)).2 ζ hζ).symm

theorem unifBc_eq {k : ℕ} {ζ : ℝ} (hζ : ζ ≠ 0) : unifBc k ζ = unifB k ζ :=
  ((Classical.choose_spec (unifB_smooth k)).2 ζ hζ).symm

theorem deriv_eq_ueFun {F : UfQ} {Â : ℝ → ℝ} (hF : ∀ ζ ≠ 0, ueFun F ζ = Â ζ) {ζ : ℝ}
    (hζ : ζ ≠ 0) : deriv Â ζ = ueFun (ueD F) ζ := by
  have : Â =ᶠ[𝓝 ζ] ueFun F := by
    filter_upwards [isOpen_ne.mem_nhds hζ] with s hs using (hF s hs).symm
  rw [this.deriv_eq, (hasDerivAt_ueFun F hζ).deriv]

/-- Two continuous functions agreeing off `0` agree everywhere. -/
theorem eq_of_ne_zero {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ ζ ≠ 0, f ζ = g ζ) (ζ : ℝ) : f ζ = g ζ :=
  congrFun (hf.ext_on (dense_compl_singleton 0) hg fun x hx => h x hx) ζ

/-- **2.8.17 on `ℝ`**: `B_k + 2ζB_k′ = ψA_k − A_k″`. -/
theorem unifABc_rec1 (k : ℕ) (ζ : ℝ) :
    unifBc k ζ + 2 * ζ * deriv (unifBc k) ζ =
      unifPsiL ζ * unifAc k ζ - deriv (deriv (unifAc k)) ζ := by
  have hA := contDiff_unifAc k
  have hB := contDiff_unifBc k
  refine eq_of_ne_zero (f := fun ζ => unifBc k ζ + 2 * ζ * deriv (unifBc k) ζ)
    (g := fun ζ => unifPsiL ζ * unifAc k ζ - deriv (deriv (unifAc k)) ζ)
    (hB.continuous.add (continuous_const.mul continuous_id |>.mul
      (hB.continuous_deriv (by simp))))
    (contDiff_unifPsiL.continuous.mul hA.continuous |>.sub (hA.iterate_deriv 2).continuous)
    (fun ζ hζ => ?_) ζ
  have h := unifAB_rec1 k hζ
  rw [unifBc_eq hζ, unifAc_eq hζ, unifPsiL_eq hζ,
    deriv_eq_ueFun (fun t ht => (unifBc_eq ht).symm) hζ,
    deriv_deriv_eq_ueFun (fun t ht => (unifAc_eq ht).symm) hζ]
  exact h

/-- **2.8.18 on `ℝ`**: `2A_{k+1}′ = −B_k″ + ψB_k`. -/
theorem unifABc_rec2 (k : ℕ) (ζ : ℝ) :
    2 * deriv (unifAc (k + 1)) ζ = -deriv (deriv (unifBc k)) ζ + unifPsiL ζ * unifBc k ζ := by
  have hA := contDiff_unifAc (k + 1)
  have hB := contDiff_unifBc k
  refine eq_of_ne_zero (f := fun ζ => 2 * deriv (unifAc (k + 1)) ζ)
    (g := fun ζ => -deriv (deriv (unifBc k)) ζ + unifPsiL ζ * unifBc k ζ)
    (continuous_const.mul (hA.continuous_deriv (by simp)))
    ((hB.iterate_deriv 2).continuous.neg.add (contDiff_unifPsiL.continuous.mul hB.continuous))
    (fun ζ hζ => ?_) ζ
  have h := unifAB_rec2 k hζ
  rw [unifBc_eq hζ, unifPsiL_eq hζ, deriv_eq_ueFun (fun t ht => (unifAc_eq ht).symm) hζ,
    deriv_deriv_eq_ueFun (fun t ht => (unifBc_eq ht).symm) hζ]
  exact h

theorem unifAc_zero (ζ : ℝ) : unifAc 0 ζ = 1 :=
  eq_of_ne_zero (contDiff_unifAc 0).continuous continuous_const
    (fun ζ hζ => by rw [unifAc_eq hζ, unifA_zero_eq hζ]) ζ

theorem hasDerivAt_of_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt f (deriv f x) x := (hf.differentiable (by simp) x).hasDerivAt

/-- `A_k`, `B_k` satisfy the hypotheses `CaseIIData` of §2.8(iii) on `ℝ`, with Bessel's `ψ`. -/
theorem caseIIData_unif (n : ℕ) :
    CaseIIData univ unifPsiL unifAc (fun s => deriv (unifAc s)) (fun s => deriv (deriv (unifAc s)))
      unifBc (fun s => deriv (unifBc s)) (fun s => deriv (deriv (unifBc s))) n where
  A_zero := unifAc_zero
  A_deriv := fun s _ x _ => hasDerivAt_of_smooth (contDiff_unifAc s) x
  A'_deriv := fun s _ x _ => hasDerivAt_of_smooth ((contDiff_unifAc s).iterate_deriv 1) x
  B_deriv := fun s _ x _ => hasDerivAt_of_smooth (contDiff_unifBc s) x
  B'_deriv := fun s _ x _ => hasDerivAt_of_smooth ((contDiff_unifBc s).iterate_deriv 1) x
  Beq := fun s _ x _ => by rw [unifABc_rec1 s x]
  Aeq := fun s _ x _ => by rw [unifABc_rec2 s x]

end Azurite.DLMF
