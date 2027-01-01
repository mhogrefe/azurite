/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/PolynomialGap/Fixed.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/- This file was written for this repository. -/
module

public import Azurite.Theory.Schanuel.Schanuel.PolynomialGap.Sheets
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Topology.Algebra.Polynomial

set_option linter.all false -- as in the upstream build

/-! # Algebraic coordinates on sheets

At all large scales, the sheet through the center keeps every algebraic coordinate at its value.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap

open Polynomial Filter Metric

variable {ι : Type} [Fintype ι] {m : ℕ} {x : ι → ℂ} {idx : Fin m → ι}

/-- An algebraic coordinate is fixed by the sheet at the center, eventually. -/
public theorem Family.fixed (S : Family x idx) {s : ι} (ha : IsAlgebraic ℚ (x s)) :
    ∀ᶠ n in atTop, S.w n (x ∘ idx) s = x s := by
  classical
  obtain ⟨p, hp0, hp⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr ha
  set a := x s
  let q : ℂ[X] := p.map (algebraMap ℤ ℂ)
  have hq0 : q ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hp0
  have hroot : q.IsRoot a := by rw [Polynomial.IsRoot, eval_map_algebraMap]; exact hp
  let r := q /ₘ (X - C a)
  have fac (w : ℂ) : q.eval w = (w - a) * r.eval w := by
    conv_lhs => rw [← mul_divByMonic_eq_iff_isRoot.mpr hroot]
    rw [eval_mul, eval_sub, eval_X, eval_C]
  obtain ⟨B, hB⟩ := (isCompact_closedBall a 1).exists_bound_of_continuousOn
    r.continuous.continuousOn
  let P : MvPolynomial ι ℤ := Polynomial.aeval (MvPolynomial.X s) p
  have hP (w : ι → ℂ) : MvPolynomial.aeval w P = q.eval (w s) := by
    simp only [P, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, q, eval_map_algebraMap]
  let c : ℝ := ∑ j ∈ P.support, ‖P.coeff j‖
  let T := q.roots.toFinset.erase a
  let ε n := Real.exp (-((S.k n : ℝ) ^ (1 + S.ξ)))
  have kt : Tendsto (fun n => (S.k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp S.scales
  have εt : Tendsto ε atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_rpow_atTop (by linarith [S.hξ.1])).comp kt))
  have far : ∀ᶠ n in atTop, ∀ b ∈ T, ε n < dist b a :=
    (eventually_all_finset T).mpr fun b hb =>
      εt.eventually (gt_mem_nhds (dist_pos.mpr (Finset.ne_of_mem_erase hb)))
  filter_upwards [far, kt.eventually_ge_atTop 1,
    ((tendsto_rpow_atTop S.hξ.1).comp kt).eventually_ge_atTop
      (max (max P.totalDegree c) (Real.log (max B 1) + 2))] with n far hk big
  simp only [Function.comp_apply, max_le_iff] at big
  obtain ⟨⟨hd, hc⟩, hb⟩ := big
  have sheet := S.sheet n
  have cball := mem_ball_self (x := x ∘ idx) sheet.radius
  set w := S.w n (x ∘ idx)
  have hε : dist (w s) a ≤ ε n := (dist_le_pi_dist _ _ s).trans (sheet.close _ cball)
  have hε1 : ε n ≤ 1 := Real.exp_le_one_iff.mpr (by have := S.hξ.1; simp only [neg_nonpos]; positivity)
  have small : ‖q.eval (w s)‖ < Real.exp (-((S.k n : ℝ) ^ (1 - S.ξ))) := by
    have hrB := hB (w s) (mem_closedBall.mpr (hε.trans hε1))
    have hk0 : (0 : ℝ) < S.k n := one_pos.trans_le hk
    have hl := Real.log_nonneg (le_max_right B 1)
    have e1 : (S.k n : ℝ) ^ (1 - S.ξ) ≤ S.k n :=
      (Real.rpow_le_rpow_of_exponent_le hk (by linarith [S.hξ.1])).trans_eq (Real.rpow_one _)
    have e2 : (S.k n : ℝ) ^ (1 + S.ξ) = S.k n * (S.k n : ℝ) ^ S.ξ := by
      rw [Real.rpow_add hk0, Real.rpow_one]
    calc ‖q.eval (w s)‖ = dist (w s) a * ‖r.eval (w s)‖ := by rw [fac, norm_mul, dist_eq_norm]
      _ ≤ ε n * max B 1 := mul_le_mul hε (hrB.trans (le_max_left _ _)) (norm_nonneg _)
          (Real.exp_pos _).le
      _ = Real.exp (Real.log (max B 1) - (S.k n : ℝ) ^ (1 + S.ξ)) := by
        show Real.exp _ * _ = _
        rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_neg, div_eq_mul_inv, mul_comm]
      _ < _ := Real.exp_lt_exp.mpr (by rw [e2]; nlinarith)
  have zero : q.eval (w s) = 0 := by
    by_contra hne
    have hc' (j) : ‖P.coeff j‖ ≤ Real.exp ((S.k n : ℝ) ^ S.ξ) := by
      refine le_trans ?_ (hc.trans ((le_add_of_nonneg_right zero_le_one).trans
        (Real.add_one_le_exp _)))
      by_cases hj : j ∈ P.support
      · exact Finset.single_le_sum (f := fun j => ‖P.coeff j‖) (fun _ _ => norm_nonneg _) hj
      · rw [MvPolynomial.notMem_support_iff.mp hj, norm_zero]
        exact Finset.sum_nonneg fun _ _ => norm_nonneg _
    have g := sheet.gap P hd hc' _ cball (by rwa [hP])
    rw [hP] at g
    exact absurd small (not_lt.mpr g)
  by_contra hne
  have hmem : w s ∈ T := Finset.mem_erase.mpr ⟨hne, Multiset.mem_toFinset.mpr
    ((mem_roots hq0).mpr zero)⟩
  exact absurd hε (not_le.mpr (far _ hmem))

end OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap
