/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section62
public import Azurite.Texts.DLMF.Chapter10.Section63

@[expose] public section

/-!
# DLMF §10.71(i): Indefinite integrals of the Kelvin functions

`(f, g)` and `(F, G)` (DLMF: `f̂, ĝ`) are any of the four ordered pairs 10.63.1 (`kelvinPairs`), equal or not; `ν` is real, `x > 0`.
An indefinite integral `∫ φ dx = Φ` is the statement that `Φ` has the derivative `φ` (`HasDerivAt`); where DLMF gives two forms of
`Φ`, their equality is the second part.

The proofs differentiate, with the three forms of 10.63.2 for the derivatives (`kelvinPairs_derivs`); for 10.71.4, 10.71.6, 10.71.7
the orders `ν − 1`, `ν`, `ν + 1` are differentiated upwards, symmetrically and downwards, and everything cancels.
-/

open Real

namespace Azurite.DLMF

/-- The derivatives in terms of `ν − 1`, and in terms of `ν − 1` and `ν + 1`; `x > 0`. -/
theorem kelvinPairs_derivs {f g : ℝ → ℝ → ℝ} (h : (f, g) ∈ kelvinPairs) (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (f ν) (-(1 / √2) * (f (ν - 1) x + g (ν - 1) x) - ν / x * f ν x) x ∧
    HasDerivAt (g ν) (-(1 / √2) * (g (ν - 1) x - f (ν - 1) x) - ν / x * g ν x) x ∧
    HasDerivAt (f ν) (1 / √2 / 2 * (f (ν + 1) x + g (ν + 1) x - f (ν - 1) x - g (ν - 1) x)) x ∧
    HasDerivAt (g ν) (1 / √2 / 2 * (g (ν + 1) x - f (ν + 1) x - g (ν - 1) x + f (ν - 1) x)) x := by
  obtain ⟨r1, r2, d1, d2⟩ := kelvinPairs_rel h ν hx
  obtain ⟨hs, hu⟩ := sqrt_two_eq
  dsimp only at r1 r2 d1 d2
  rw [hs] at r1 r2
  set u := 1 / √2
  have hν : ν * (2 * u) / x = 2 * u * (ν / x) := by ring
  rw [hν] at r1 r2
  refine ⟨d1.congr_deriv ?_, d2.congr_deriv ?_, d1.congr_deriv ?_, d2.congr_deriv ?_⟩
  · linear_combination u * r1 + u * r2 - 4 * (ν / x) * f ν x * hu
  · linear_combination u * r2 - u * r1 - 4 * (ν / x) * g ν x * hu
  · linear_combination u / 2 * r1 + u / 2 * r2 - 2 * (ν / x) * f ν x * hu
  · linear_combination u / 2 * r2 - u / 2 * r1 - 2 * (ν / x) * g ν x * hu

section Pair

variable {f g : ℝ → ℝ → ℝ} (h : (f, g) ∈ kelvinPairs)
include h

/-- **DLMF 10.71.1**: `∫ x^{1+ν}f_ν dx`. -/
theorem dlmf_10_71_1 (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => -(x ^ (1 + ν) / √2) * (f (ν + 1) x - g (ν + 1) x)) (x ^ (1 + ν) * f ν x) x ∧
    -(x ^ (1 + ν) / √2) * (f (ν + 1) x - g (ν + 1) x) = -x ^ (1 + ν) * (ν / x * g ν x - deriv (g ν) x) := by
  obtain ⟨d1, d2, -, -⟩ := kelvinPairs_derivs h (ν + 1) hx
  obtain ⟨-, -, -, e2⟩ := kelvinPairs_rel h ν hx
  obtain ⟨-, hu⟩ := sqrt_two_eq
  rw [add_sub_cancel_right] at d1 d2
  have hp := Real.hasDerivAt_rpow_const (p := 1 + ν) (Or.inl hx.ne')
  rw [Real.rpow_sub_one hx.ne'] at hp
  constructor
  · refine ((hp.div_const (√2)).neg.mul (d1.sub d2)).congr_deriv ?_
    simp only [Pi.neg_apply, Pi.sub_apply]
    generalize x ^ (1 + ν) = X
    linear_combination 2 * X * f ν x * hu
  · rw [e2.deriv]; ring

/-- **DLMF 10.71.2**: `∫ x^{1−ν}f_ν dx`. -/
theorem dlmf_10_71_2 (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => x ^ (1 - ν) / √2 * (f (ν - 1) x - g (ν - 1) x)) (x ^ (1 - ν) * f ν x) x ∧
    x ^ (1 - ν) / √2 * (f (ν - 1) x - g (ν - 1) x) = x ^ (1 - ν) * (ν / x * g ν x + deriv (g ν) x) := by
  obtain ⟨-, -, d1, d2⟩ := kelvinPairs_rel h (ν - 1) hx
  obtain ⟨-, e2, -, -⟩ := kelvinPairs_derivs h ν hx
  obtain ⟨-, hu⟩ := sqrt_two_eq
  dsimp only at d1 d2
  rw [sub_add_cancel] at d1 d2
  have hp := Real.hasDerivAt_rpow_const (p := 1 - ν) (Or.inl hx.ne')
  rw [Real.rpow_sub_one hx.ne'] at hp
  constructor
  · refine ((hp.div_const (√2)).mul (d1.sub d2)).congr_deriv ?_
    simp only [Pi.sub_apply]
    generalize x ^ (1 - ν) = X
    linear_combination 2 * X * f ν x * hu
  · rw [e2.deriv]; ring

/-- **DLMF 10.71.5**: `∫ x(f_ν² + g_ν²) dx`. -/
theorem dlmf_10_71_5 (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => x * (f ν x * deriv (g ν) x - deriv (f ν) x * g ν x)) (x * (f ν x ^ 2 + g ν x ^ 2)) x ∧
    x * (f ν x * deriv (g ν) x - deriv (f ν) x * g ν x) =
      -(x / √2) * (f ν x * f (ν + 1) x + g ν x * g (ν + 1) x - f ν x * g (ν + 1) x + f (ν + 1) x * g ν x) := by
  obtain ⟨-, hu⟩ := sqrt_two_eq
  have e : ∀ t, 0 < t → t * (f ν t * deriv (g ν) t - deriv (f ν) t * g ν t) =
      -(t / √2) * (f ν t * f (ν + 1) t + g ν t * g (ν + 1) t - f ν t * g (ν + 1) t + f (ν + 1) t * g ν t) := fun t ht => by
    obtain ⟨-, -, e1, e2⟩ := kelvinPairs_rel h ν ht
    rw [e1.deriv, e2.deriv]; ring
  refine ⟨?_, e x hx⟩
  obtain ⟨-, -, a1, a2⟩ := kelvinPairs_rel h ν hx
  obtain ⟨b1, b2, -, -⟩ := kelvinPairs_derivs h (ν + 1) hx
  rw [add_sub_cancel_right] at b1 b2
  dsimp only at a1 a2
  have hd := ((hasDerivAt_id x).div_const (√2)).neg.mul ((((a1.mul b1).add (a2.mul b2)).sub (a1.mul b2)).add (b1.mul a2))
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq (by filter_upwards [lt_mem_nhds hx] with t ht using e t ht)
  simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, id_eq]
  have hx1 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
  linear_combination (2 * x * (f ν x ^ 2 + g ν x ^ 2)) * hu + 1 / √2 * (f ν x * f (ν + 1) x + g ν x * g (ν + 1) x -
    f ν x * g (ν + 1) x + f (ν + 1) x * g ν x) * hx1

section Hat

variable {F G : ℝ → ℝ → ℝ} (H : (F, G) ∈ kelvinPairs)
include H

/-- **DLMF 10.71.3**: `∫ x(f_νĝ_ν − g_νf̂_ν) dx`. -/
theorem dlmf_10_71_3 (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => x / (2 * √2) * (F ν x * (f (ν + 1) x + g (ν + 1) x) - G ν x * (f (ν + 1) x - g (ν + 1) x) -
      f ν x * (F (ν + 1) x + G (ν + 1) x) + g ν x * (F (ν + 1) x - G (ν + 1) x))) (x * (f ν x * G ν x - g ν x * F ν x)) x ∧
    x / (2 * √2) * (F ν x * (f (ν + 1) x + g (ν + 1) x) - G ν x * (f (ν + 1) x - g (ν + 1) x) -
      f ν x * (F (ν + 1) x + G (ν + 1) x) + g ν x * (F (ν + 1) x - G (ν + 1) x)) =
      1 / 2 * x * (deriv (f ν) x * F ν x - f ν x * deriv (F ν) x + deriv (g ν) x * G ν x - g ν x * deriv (G ν) x) := by
  obtain ⟨-, hu⟩ := sqrt_two_eq
  obtain ⟨-, -, a1, a2⟩ := kelvinPairs_rel h ν hx
  obtain ⟨-, -, A1, A2⟩ := kelvinPairs_rel H ν hx
  obtain ⟨b1, b2, -, -⟩ := kelvinPairs_derivs h (ν + 1) hx
  obtain ⟨B1, B2, -, -⟩ := kelvinPairs_derivs H (ν + 1) hx
  rw [add_sub_cancel_right] at b1 b2 B1 B2
  dsimp only at a1 a2 A1 A2
  constructor
  · refine (((hasDerivAt_id x).div_const (2 * √2)).mul ((((A1.mul (b1.add b2)).sub (A2.mul (b1.sub b2))).sub
      (a1.mul (B1.add B2))).add (a2.mul (B1.sub B2)))).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, id_eq]
    have hx1 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
    linear_combination (2 * x * (f ν x * G ν x - g ν x * F ν x)) * hu - 1 / (2 * √2) * (F ν x * (f (ν + 1) x + g (ν + 1) x) -
      G ν x * (f (ν + 1) x - g (ν + 1) x) - f ν x * (F (ν + 1) x + G (ν + 1) x) + g ν x * (F (ν + 1) x - G (ν + 1) x)) * hx1
  · rw [a1.deriv, a2.deriv, A1.deriv, A2.deriv]; ring

/-- **DLMF 10.71.4**: `∫ x(f_νĝ_ν + g_νf̂_ν) dx`. -/
theorem dlmf_10_71_4 (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => 1 / 4 * x ^ 2 * (2 * f ν x * G ν x - f (ν - 1) x * G (ν + 1) x - f (ν + 1) x * G (ν - 1) x +
      2 * g ν x * F ν x - g (ν - 1) x * F (ν + 1) x - g (ν + 1) x * F (ν - 1) x)) (x * (f ν x * G ν x + g ν x * F ν x)) x := by
  obtain ⟨-, -, a1, a2⟩ := kelvinPairs_derivs h ν hx
  obtain ⟨-, -, A1, A2⟩ := kelvinPairs_derivs H ν hx
  obtain ⟨b1, b2, -, -⟩ := kelvinPairs_derivs h (ν + 1) hx
  obtain ⟨B1, B2, -, -⟩ := kelvinPairs_derivs H (ν + 1) hx
  obtain ⟨-, -, c1, c2⟩ := kelvinPairs_rel h (ν - 1) hx
  obtain ⟨-, -, C1, C2⟩ := kelvinPairs_rel H (ν - 1) hx
  dsimp only at c1 c2 C1 C2
  rw [add_sub_cancel_right] at b1 b2 B1 B2
  rw [sub_add_cancel] at c1 c2 C1 C2
  refine (((hasDerivAt_pow 2 x).const_mul (1 / 4 : ℝ)).mul (((((((a1.const_mul 2).mul A2).sub (c1.mul B2)).sub (b1.mul C2)).add
    ((a2.const_mul 2).mul A1)).sub (c2.mul B1)).sub (b2.mul C1))).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
  field_simp
  ring

end Hat

/-- **DLMF 10.71.6**: `∫ xf_νg_ν dx`. -/
theorem dlmf_10_71_6 (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => 1 / 4 * x ^ 2 * (2 * f ν x * g ν x - f (ν - 1) x * g (ν + 1) x - f (ν + 1) x * g (ν - 1) x))
      (x * f ν x * g ν x) x :=
  (((dlmf_10_71_4 h h ν hx).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => by ring)

/-- **DLMF 10.71.7**: `∫ x(f_ν² − g_ν²) dx`. -/
theorem dlmf_10_71_7 (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => 1 / 2 * x ^ 2 * (f ν x ^ 2 - f (ν - 1) x * f (ν + 1) x - g ν x ^ 2 + g (ν - 1) x * g (ν + 1) x))
      (x * (f ν x ^ 2 - g ν x ^ 2)) x := by
  obtain ⟨-, -, a1, a2⟩ := kelvinPairs_derivs h ν hx
  obtain ⟨b1, b2, -, -⟩ := kelvinPairs_derivs h (ν + 1) hx
  obtain ⟨-, -, c1, c2⟩ := kelvinPairs_rel h (ν - 1) hx
  dsimp only at c1 c2
  rw [add_sub_cancel_right] at b1 b2
  rw [sub_add_cancel] at c1 c2
  refine (((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).mul ((((a1.pow 2).sub (c1.mul b1)).sub (a2.pow 2)).add
    (c2.mul b2))).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

end Pair

/-- **DLMF 10.71.8**: `∫ xM_ν² dx` and `∫ xN_ν² dx`. -/
theorem dlmf_10_71_8 (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => x * (kelvinBer ν x * deriv (kelvinBei ν) x - deriv (kelvinBer ν) x * kelvinBei ν x))
      (x * kelvinM ν x ^ 2) x ∧
    HasDerivAt (fun x => x * (kelvinKer ν x * deriv (kelvinKei ν) x - deriv (kelvinKer ν) x * kelvinKei ν x))
      (x * kelvinN ν x ^ 2) x := by
  rw [kelvinM, kelvinN, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  exact ⟨(dlmf_10_71_5 (f := kelvinBer) (g := kelvinBei) (.inl rfl) ν hx).1,
    (dlmf_10_71_5 (f := kelvinKer) (g := kelvinKei) (.inr (.inr (.inl rfl))) ν hx).1⟩

end Azurite.DLMF
