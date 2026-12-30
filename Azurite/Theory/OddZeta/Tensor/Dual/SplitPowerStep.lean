/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Tensor/Dual/SplitPowerStep.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Tensor.Dual.SplitPowerLocal
public import Azurite.Theory.OddZeta.Arith.Adelic.Defs
import Azurite.Theory.OddZeta.Arith.AlgHeight.Logs
import Azurite.Theory.OddZeta.Arith.Adelic.Basic

set_option linter.all false -- as in the upstream build

/-!
# The split-power arithmetic step

This is a dual transfer. Each use spends a bit of multiplicity.
No degree or counting of branches, nor limits, enter here. We use this to
implement quantitative transfer rules (e.g., in the single-gate sensor).
-/

public section
namespace OAI.NumberTheory.ZetaValues.Tensor.Dual
open Real (exp)
open Arith Arith.Emb

theorem ArchCost.emb {K : Type*} [Field K] (v : Emb K) :
    ArchCost (completedAt v.base) (v.arch 1) := by
  unfold arch
  split
  case isTrue => exact Or.inl rfl
  case isFalse h => exact Or.inr ⟨rfl, completedAt.isUltrametricDist h⟩

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

theorem vanish_adelic {x : K} {H : Emb K → ℝ} (hH : light H) (h : mean K H < 0)
    (hx : ∀ v : Emb K, ‖v.cHom x‖ ≤ exp (H v)) :
    x = 0 := by
  by_contra hx'
  apply not_le.mpr h
  rw [← Emb.product_formula x]
  apply Emb.mean_mono (light_log x) hH
  intro v
  exact (Real.log_le_iff_le_exp (v.abv.pos hx')).mpr (by simpa using hx v)

variable {I : Type*} [Fintype I] {n : ℕ}

/-- Spend multiplicity in return for errors at suitable places. The errors are paid
for in the exponent with multiplicity equal to the budget spent. -/
theorem PairVanishes.step {f : (Fin n → I) → ℤ} {a b : I → K}
    {D F θ θ' : ℝ} {H P : Emb K → ℝ}
    (hn : 0 < n) (hD : (Fintype.card I : ℝ) ≤ exp D)
    (hf : ∀ i, |(f i : ℝ)| ≤ exp (F*n))
    (hH : light H) (hP : light P) (hP₀ : ∀ v, 0 ≤ P v)
    (ha : ∀ (v : Emb K) i, ‖v.cHom (a i)‖ ≤ exp (H v))
    (hb : ∀ (v : Emb K) i, ‖v.cHom (b i)‖ ≤ exp (H v))
    (hcost : D + F + 4 + mean K H < (θ'-θ)*mean K P)
    (hstep : ∀ v : Emb K, 0 < P v →
      ∃ e, (∀ i, ‖e i‖ ≤ exp (H v - P v)) ∧
        (∀ t : completedAt v.base, PairVanishes f θ' (v.cHom ∘ a - e) (v.cHom ∘ b + t • e))) :
    PairVanishes f θ a b := by
  intro j hj
  have hd := light_arch (K := K) (D+F+4)
  apply vanish_adelic (((hd.add hH).sub (hP.const_mul (θ'-θ))).const_mul n)
  · rw [mean_const_mul, mean_sub, mean_add, mean_arch, mean_const_mul]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast hn) (sub_neg.mpr hcost)
  intro v
  have heq : v.arch (D+F+4) = v.arch 1 * (D+F+4) := by
    unfold arch; split <;> simp
  rw [map_splitDot, mul_comm (n : ℝ), heq]
  by_cases h : 0 < P v
  · obtain ⟨e, he, hv⟩ := hstep v h
    exact norm_splitDot_step (ArchCost.emb v) hD hf (ha v) (hb v) (hP₀ v) he (fun _ => hv) hj
  · exact norm_splitDot_step (e := 0) (ArchCost.emb v) hD hf (ha v) (hb v) (hP₀ v)
      (fun _ => by simpa using (Real.exp_pos _).le) (fun h' => (h h').elim) hj

end OAI.NumberTheory.ZetaValues.Tensor.Dual
