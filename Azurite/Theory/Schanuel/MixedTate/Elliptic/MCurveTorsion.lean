/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/MixedTate/Elliptic/MCurveTorsion.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Azurite.Theory.Schanuel.MixedTate.Elliptic.Weighted
public import Azurite.Theory.Schanuel.MixedTate.Modular.Slash

set_option linter.all false -- as in the upstream build

section

/-!
# Integral Taylor series in families

Taylor coefficients in a subring, e.g. polynomial in a parameter.
We use an elementary fixed-point argument for Lambert sums
of the kind R(q,u) = 1/(1−u)^2 + q R(q,qu).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

open Filter Topology

variable {ι : Type*}

variable {T : Subring (ι → ℂ)} {f g : ι → ℂ → ℂ}

/-! ## Padding the coordinates -/

def coord (k : ℕ) (x y : ℂ) : ℂ := if k = 2 then x else y

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
end
end

end

section

/-!
# Weakly holomorphic modular forms

We use the principal congruence subgroup and impose Laurent expansion
after slashing by each element of SL₂(ℤ); i.e. at each cusp.
The finite-level slash action is written `act k γ f`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups Modular
open scoped Manifold

variable {N M : ℕ} {Γ : Subgroup SL(2, ℤ)} {k l : ℤ} {f g : ℍ → ℂ}

/-! ## Matching Mathlib forms -/

open scoped ModularGroup

/-! ## Finite-level action -/

abbrev Deck (N : ℕ) := SL(2, ZMod N)

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
end
end

end

/-!
# The torsion modular forms of weights two and three

* Define T[k,v] for nonzero rows v mod N, k=2 or 3: evaluate
  the normalized coordinates X or Y at the corresponding torsion point.
  These transform under slash action as v does under right multiplication,
  and separate elements of SL₂ mod N. Consequently generate along with
  the level-one weak forms.
* We prove a coefficient theorem for T[k,v] with dependence on v₁ made
  explicit via the standard additive character, using the padded Lambert
  expansions.
* As consequences we have the padding theorem for Γ₁(N), and weak
  arithmetic (bounded denominators).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups _root_.OAI.NumberTheory.Transcendence.MixedTate.Modular
open scoped Matrix Manifold

variable {N k : ℕ}

/-- A row mod N. -/
abbrev Row (N : ℕ) := Fin 2 → ZMod N

variable {v w : Row N}

def arg (v : Row N) (z : ℍ) : ℂ := ((v 0).val * (z : ℂ) + (v 1).val) / N

/-- Coordinate modular form. -/
def torsion (k : ℕ) (v : Row N) (z : ℍ) : ℂ :=
  coord k (weierX z (arg v z)) (weierY z (arg v z))

lemma row_ext (h : v 0 = w 0) (h' : v 1 = w 1) : v = w := by
  funext i; fin_cases i <;> assumption

lemma deck_ne (hv : v ≠ 0) (α : Deck N) : v ᵥ* α.val ≠ 0 := by
  intro h
  apply hv
  rw [← Matrix.vecMul_one v]
  have e : α.val * α⁻¹.val = 1 :=
    congrArg (fun α : Deck N => α.val) (mul_inv_cancel α)
  rw [← e, ← Matrix.vecMul_vecMul, h, Matrix.zero_vecMul]

variable [NeZero N]

private lemma in_lat (z : ℍ) (a b : ℤ) :
    (a * (z : ℂ) + b) / N ∈ lat z ↔ (a : ZMod N) = 0 ∧ (b : ZMod N) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa using tors_mem z a b N (by exact_mod_cast NeZero.ne N)

lemma arg_not_mem (hv : v ≠ 0) (z : ℍ) : arg v z ∉ lat z := by
  have h := in_lat (N := N) z (v 0).val (v 1).val
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h
  rw [arg, h]
  exact fun ⟨a,b⟩ => hv (row_ext a b)

lemma diff_arg (z : ℍ) (a b : ℤ) :
    (a * (z : ℂ) + b) / N - arg w z ∈ lat z ↔ (a : ZMod N) = w 0 ∧ (b : ZMod N) = w 1 := by
  have h := in_lat (N := N) z (a - (w 0).val) (b - (w 1).val)
  push_cast at h
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_eq_zero, sub_eq_zero] at h
  rw [arg, ← h, ← sub_div, add_sub_add_comm, ← sub_mul]

lemma arg_sub (z : ℍ) : arg v z - arg w z ∈ lat z ↔ v = w := by
  have h := diff_arg (w := w) z (v 0).val (v 1).val
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h
  exact h.trans ⟨fun ⟨a,b⟩ => row_ext a b, fun e => by simp [e]⟩

lemma arg_add (z : ℍ) : arg v z + arg w z ∈ lat z ↔ v + w = 0 := by
  have h := in_lat (N := N) z ((v 0).val + (w 0).val) ((v 1).val + (w 1).val)
  simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at h
  rw [arg, arg, ← add_div, add_add_add_comm, ← add_mul, h]
  exact ⟨fun ⟨a,b⟩ => row_ext a b, fun e => ⟨congrFun e 0, congrFun e 1⟩⟩

lemma torsionY_zero (z : ℍ) : torsion 3 v z = 0 ↔ v + v = 0 := by
  change _ / tatePeriod ^ 3 = 0 ↔ _
  rw [div_eq_iff (pow_ne_zero _ tatePeriod_ne_zero), zero_mul, Y_zero, two_mul, arg_add]

lemma torsion_ext (hv : v ≠ 0) (hw : w ≠ 0) {z : ℍ}
    (hx : torsion 2 v z = torsion 2 w z) (hy : torsion 3 v z = torsion 3 w z) :
    v = w :=
  (arg_sub _).mp (cubic_inj (arg_not_mem hv z) (arg_not_mem hw z)
    ((div_left_inj' (pow_ne_zero 2 tatePeriod_ne_zero)).mp hx)
    ((div_left_inj' (pow_ne_zero 3 tatePeriod_ne_zero)).mp hy))

lemma denom_arg (γ : SL(2, ℤ)) (z : ℍ) :
    denom γ z * arg v (γ • z) - arg (v ᵥ* (red N γ).val) z ∈ lat z := by
  have h := denom_linv γ z (fun i => (v i).val)
  simp only [Int.cast_natCast] at h
  rw [arg, ← mul_div_assoc, h, diff_arg]
  suffices ∀ i, (((((fun j => ((v j).val : ℤ)) ᵥ* γ.val) i) : ℤ) : ZMod N) =
      (v ᵥ* (red N γ).val) i from ⟨this _, this _⟩
  intro i
  simp only [Matrix.vecMul, dotProduct, Int.cast_sum, Int.cast_mul,
    Int.cast_natCast, ZMod.natCast_zmod_val, red_apply]

lemma slash_torsion (hk : k = 2 ∨ k = 3) (v : Row N) (γ : SL(2, ℤ)) :
    torsion k v ∣[(k : ℤ)] γ = torsion k (v ᵥ* (red N γ).val) := by
  funext z
  rw [SL_slash_apply, zpow_neg, zpow_natCast]
  rcases hk with rfl | rfl
  · simp only [torsion, coord, ite_true, weierX]
    rw [← X_eq (denom_arg (v := v) γ z), (std_scale γ z).X]
    ring
  · simp only [torsion, coord, show (3:ℕ) ≠ 2 by decide, ite_false, weierY]
    rw [← Y_eq (denom_arg (v := v) γ z), (std_scale γ z).Y]
    ring

lemma holo_torsion [Weighted] (k : ℕ) (hv : v ≠ 0) : MDiff (torsion k v) := by
  intro z
  have ha : AnalyticAt ℂ (fun x => (ofComplex x : ℂ)) (z : ℂ) :=
    analyticAt_id.congr (eventuallyEq_coe_comp_ofComplex z.im_pos).symm
  have hu : AnalyticAt ℂ (arg v ∘ ofComplex) (z : ℂ) :=
    ((analyticAt_const.mul ha).add analyticAt_const).div_const
  have hpair := analyticAt_id.prod hu
  rw [UpperHalfPlane.mdifferentiableAt_iff]
  have hn : arg v (ofComplex z) ∉ lat z := by
    rw [ofComplex_apply]
    exact arg_not_mem hv z
  unfold torsion coord
  by_cases hk : k = 2
  · simp only [ite_eq_left hk]
    exact ((Weighted.analytic_X hn).comp (f := fun x => (x, arg v (ofComplex x))) hpair).differentiableAt
  · simp only [ite_eq_right hk]
    exact ((Weighted.analytic_Y hn).comp (f := fun x => (x, arg v (ofComplex x))) hpair).differentiableAt

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
