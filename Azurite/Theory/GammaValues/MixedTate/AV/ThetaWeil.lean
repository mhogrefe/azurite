/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/MixedTate/AV/ThetaWeil.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.GammaValues.MixedTate.AV.ThetaDifference
public import Azurite.Theory.GammaValues.MixedTate.AV.Appell

set_option linter.all false -- as in the upstream build

/-!
# Weil pairing compatibility via theta

Fixing one division point, the power of the difference frame descends
to the AV, holomorphic in the other variable. Since it is normalized,
it is conjugation-equivariant; and its ratio upon switching the
variables computes the analytic Weil pairing.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.ZetaValues.AGp
open Analytic

variable [ExpTheory]
    {k : Type} [Field k] {s : (Sp k).pt ℂ} {A : AGp (Sp k)}
    {L : A.alg.X.Line}

namespace Theta

lemma descend_diff (h : A.AbVar) (T : A.Theta s L) (n : ℕ) {w : A.Lie s}
    (hw : n • w ∈ A.lattice s) :
    ∃ a : A.pt s → ℂˣ,
      (∀ x, LineHol (A.alg.prod A.alg) ((lineDefect A L)^n)
        (fun x => A.duo x (A.exp s w)) a x) ∧
      a 0 = 1 ∧ ∀ z, a (A.exp s z) = T.diff z w ^ n := by
  obtain ⟨a,ha,e⟩ := descend_frame h (fun z => (T.diff_hol w z).pow n)
    (y := fun x => A.duo x (A.exp s w)) (fun z v hv => by
      rw [T.diff_shift _ _ hv,mul_pow,← expU_nat_mul,← bracket_nsmul,
        bracket, expU_eq_one.mpr (T.integral _ _ hv hw),mul_one])
  exact ⟨a,ha,by simpa using e 0,e⟩

lemma conjugate_diff [AlgebraizeMap] (h : A.AbVar) (T : A.Theta s L) (n : ℕ)
    (σ : ℂ ≃+* ℂ) (e : s.map σ.toRingHom = s)
    {v w v' w' : A.Lie s}
    (hw : n • w ∈ A.lattice s) (hw' : n • w' ∈ A.lattice s)
    (ev : A.map _ e (A.exp s v) = A.exp s v')
    (ew : A.map _ e (A.exp s w) = A.exp s w') :
    Units.map σ.toRingHom (T.diff v w ^ n) = T.diff v' w' ^ n := by
  obtain ⟨a,ha,oa,ea⟩ := T.descend_diff h n hw
  obtain ⟨b,hb,ob,eb⟩ := T.descend_diff h n hw'
  have : IsProjective (A.alg.prod A.alg).π := (h.prod h).projective
  have := IsProjective.isQuasiProjective (A.alg.prod A.alg).π
  rw [← ea, ← eb, ← ev,
    frame_conjugacy h ha hb σ e (fun x => by rw [transfer_duo,ew]) (by simp [oa,ob])]

lemma weil [AlgebraizeMap] (h : A.AbVar) (T : A.Theta s L) (p : T.Positive) :
    (T.riemann h p).Weil := by
  intro σ e n hn v w v' w' ev ew
  let d (x : A.lattice s) := (n : ℂ)⁻¹ • x.val
  have nz : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have nd (x) : n • d x = x.val := by
    rw [← Nat.cast_smul_eq_nsmul ℂ]
    exact smul_inv_smul₀ nz _
  have per (x) : n • d x ∈ A.lattice s := by rw [nd]; exact x.property
  have eq (x y) :
      (T.riemann h p).cyclo n x y =
        (T.diff (d x) (d y) ^ n / T.diff (d y) (d x) ^ n).val := by
    rw [Riemann.cyclo,← div_pow,T.diff_ratio,← expU_nat_mul,val_expU]
    congr 1
    apply mul_left_cancel₀ nz
    rw [← T.nsmul_bracket,← T.bracket_nsmul,nd,nd,bracket,T.pair h p,
      ← Riemann.intForm_cast,Complex.ofReal_intCast]
    field_simp
  rw [eq, eq]
  change (Units.map σ.toRingHom.toMonoidHom (_ / _)).val = _
  erw [map_div,T.conjugate_diff h n σ e (per w) (per w') ev ew,
    T.conjugate_diff h n σ e (per v) (per v') ew ev]

end Theta

theorem WeilTheory.assemblyStep [AppellTheory] [AlgebraizeMap] : WeilTheory where
  exists_weil h s := by
    obtain ⟨_,T,p⟩ := exists_positive h s
    exact ⟨_,T.weil h p⟩

end OAI.NumberTheory.ZetaValues.AGp
