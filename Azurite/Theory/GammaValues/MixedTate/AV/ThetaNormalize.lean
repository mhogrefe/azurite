/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/MixedTate/AV/ThetaNormalize.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.GammaValues.MixedTate.AV.LineHol
import Mathlib.Analysis.RCLike.Extend

set_option linter.all false -- as in the upstream build

/-!
# Normalizing a theta frame by a linear exponential

After obtaining a frame with Hermitian multiplier cross-terms,
we can normalize the absolute values by multiplying by exp of
a complex-linear functional.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped ComplexConjugate

namespace OAI.NumberTheory.ZetaValues.AGp
open Analytic

variable [ExpTheory] {k : Type} [Field k] {s : (Sp k).pt ℂ} {A : AGp (Sp k)}
    {L : A.alg.X.Line}

lemma extend_lattice {F : Type*} [AddCommGroup F] [Module ℝ F]
    (h : A.AbVar) (f : A.lattice s →+ F) :
    ∃ l : A.Lie s →ₗ[ℝ] F, ∀ v : A.lattice s, l v = f v := by
  let b := Module.Free.chooseBasis ℤ (A.lattice s)
  let l := (h.basisReal (latticeBasisQ b)).constr ℝ (fun i => f (b i))
  have eq : (l.restrictScalars ℤ).comp (A.lattice s).subtype = f.toIntLinearMap := by
    refine b.ext fun i => ?_
    change l (b i) = f (b i)
    simpa only [AbVar.basisReal_apply,latticeBasisQ_apply,incQ_val] using (h.basisReal (latticeBasisQ b)).constr_basis ℝ (fun i => f (b i)) i
  exact ⟨l,fun v => DFunLike.congr_fun eq v⟩

lemma Theta.normalize (h : A.AbVar)
    (H : A.Lie s →ₗ[ℝ] A.Lie s →ₗ[ℂ] ℂ) (sym : ∀ v w, conj (H v w) = H w v)
    (p : A.Lie s → ℂˣ) (hol : ∀ z, LineHol A.alg L (A.expAlg s) p z) (o : p 0 = 1)
    (shift : ∀ z, ∀ v ∈ A.lattice s, p (z+v) = p z * p v * expU (H v z)) :
    ∃ (l : A.Lie s →ₗ[ℂ] ℂ) (T : A.Theta s L),
      T.H = H ∧ ∀ z, T.p z = p z * expU (l z) := by
  let f : A.lattice s →+ ℝ :=
    AddMonoidHom.mk' (fun v => (H v v).re / 2 - logU (p v)) (fun v w => by
      simp [shift _ _ w.property, logU_mul]
      rw [← sym w v,Complex.conj_re]
      ring)
  obtain ⟨b,hb⟩ := extend_lattice h f
  let l := Module.Dual.extendRCLike (𝕜 := ℂ) b
  refine ⟨l,⟨H,sym,fun z => p z * expU (l z), by simp [o], ?_, ?_, ?_⟩,
    rfl, fun _ => rfl⟩
  · exact fun z => (hol z).mul_fun
      ((hol_expU _).comp (regAt_clm l.toContinuousLinearMap))
  · intro z v hv
    simp only [shift _ _ hv,map_add,expU_add]
    ac_rfl
  · intro v hv
    have e : (l v).re = (H v v).re / 2 - logU (p v) :=
      (Module.Dual.re_extendRCLike_apply (𝕜 := ℂ) b v).trans (hb ⟨v,hv⟩)
    rw [logU_mul,logU_expU,e]
    ring

end OAI.NumberTheory.ZetaValues.AGp
