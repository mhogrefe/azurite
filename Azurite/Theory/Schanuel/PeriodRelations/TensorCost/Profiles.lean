/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/PeriodRelations/TensorCost/Profiles.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Tensor.Flat.Compact
public import Azurite.Theory.Schanuel.PeriodRelations.TensorCost.Basic
public import Azurite.Theory.Schanuel.Tensor.Flat.Upgrade

set_option linter.all false -- as in the upstream build

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost

open Tensor Tensor.Flat
open scoped Classical

open Filter

/-- Price bound at one profile. -/
def Cost (v : Profile) {X : Type} (L : Layout Plane X) (t : X → ℂ) (c : ℝ) : Prop :=
  v.ρ L t ≤ 2 ^ c

variable {X Y : Type} {v : Profile} {c d : ℝ} {L : Layout Plane X} {M : Layout Plane Y}
variable {t t' : X → ℂ} {u : Y → ℂ}

lemma flatTest_iff : FTP L t c ↔ ∀ v : Profile, v.Tight → Cost v L t c :=
  Profile.ftp_iff

namespace Cost

lemma mono (h : Cost v L t c) (le : c ≤ d) : Cost v L t d :=
  le_trans h (Real.rpow_le_rpow_of_exponent_le (by norm_num) le)

lemma congr (h : Cost v L t c) (e : ∀ x, t x = t' x) : Cost v L t' c :=
  (funext e : t = t') ▸ h

lemma of_forall (h : ∀ ε : ℝ, 0 < ε → Cost v L t (c + ε)) : Cost v L t c := by
  have e : Continuous (fun ε => (2 : ℝ) ^ (c + ε)) :=
    continuous_const.rpow (continuous_const.add continuous_id) (fun _ => .inl (by norm_num))
  unfold Cost
  simpa using ge_of_tendsto (e.continuousWithinAt (s := Set.Ioi 0) (x := 0))
    (eventually_mem_nhdsWithin.mono fun _ => h _)

variable [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

lemma zero (v : Profile) (L : Layout Plane X) (c : ℝ) : Cost v L 0 c := by
  unfold Cost
  rw [v.zero]
  positivity

lemma pure (hp : L.Pure t) : Cost v L t 0 := by simpa [Cost] using v.le_one hp

lemma smul (h : Cost v L t c) (z : ℂ) : Cost v L (z • t) c := (v.smul_le L t z).trans h

lemma res (h : Cost v L t c) (hr : L.Res t M u) : Cost v M u c :=
  (v.mono hr).trans h

lemma mul_pure (h : Cost v L t c) (hp : L.Pure t') : Cost v L (fun x => t x * t' x) c :=
  h.res (Layout.res_mul _ hp)

lemma pull (h : Cost v L t c) {f : Y → X} (hf : M.Local L f) :
    Cost v M (fun y => t (f y)) c := h.res (Layout.res_pull _ hf)

lemma tmul' (h : Cost v L t c) (k : Cost v M u d) :
    Cost v (L.prod M) (tmul t u) (c + d) := by
  rw [Cost, v.mul, Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul h k (v.nonneg ..) (by positivity)

lemma mul (h : Cost v L t c) (k : Cost v L t' d) :
    Cost v L (fun x => t x * t' x) (c + d) :=
  (h.tmul' k).pull (L.local_id.prod L.local_id)

lemma contract {Z : Type} [Fintype Z] [Nonempty Z] {N : Layout Plane Z} {t : X × Z → ℂ}
    (h : Cost v (L.prod N) t c) : Cost v L (fun x => ∑ z, t (x,z)) c :=
  h.res (Layout.res_contract ..)

lemma act {Z : Type} [Fintype Z] [Nonempty Z] {N : Layout Plane Z}
    {t : Z → ℂ} {k : Z × X → ℂ}
    (h : Cost v N t c) (hk : Cost v (N.prod L) k d) :
    Cost v L (fun x => ∑ z, t z * k (z,x)) (c+d) :=
  ((h.pull (L.local_snd N)).mul (hk.pull ((L.local_snd N).prod (L.local_fst N)))).contract

lemma pow (h : Cost v L t c) (n : ℕ) : Cost v (L.pow n) (tpow t n) (c * n) := by
  rw [Cost, v.pow, Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  exact pow_le_pow_left₀ (v.nonneg ..) h _

lemma of_pow {n : ℕ} (hn : 0 < n)
    (h : Cost v (L.pow n) (tpow t n) (c * n)) : Cost v L t c := by
  rw [Cost, v.pow, Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)] at h
  exact le_of_pow_le_pow_left₀ hn.ne' (by positivity) h

variable {I : Type} [Fintype I]

lemma pi {Z : I → Type} [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]
    {N : ∀ i, Layout Plane (Z i)} {a} {p : I → ℝ}
    (h : ∀ i, Cost v (N i) (a i) (p i)) :
    Cost v (Layout.pi N) (tpi a) (∑ i, p i) := by
  rw [Cost, v.prod, Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
  exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg ..) (fun i _ => h i)

variable {S : Finset Plane}

lemma sum {a : I → X → ℂ} (hS : L.supp ⊆ S) (h : ∀ i, Cost v L (a i) c) :
    Cost v L (∑ i, a i) (c + v.overhead S * bits I) := v.bound_sum hS h

lemma share (S : Finset Plane) (A : Type) [Finite A] [Nonempty A] :
    Cost v (OAI.NumberTheory.Transcendence.Tensor.broadcast S A) (shared S A ℂ) (v.overhead S * bits A) := (v.sh_eq_exp S A).le

lemma payback (S : Finset Plane) (A : Type) [Finite A] [Nonempty A] :
    Cost v (L.prod (OAI.NumberTheory.Transcendence.Tensor.broadcast S A)) (tmul t (shared S A ℂ)) (c + v.overhead S * bits A) ↔
      Cost v L t c := by
  change Cost v (L.prod (OAI.NumberTheory.Transcendence.Tensor.broadcast S A)) .. ↔ _
  rw [Cost, v.mul, v.sh_eq_exp, Real.rpow_add (by norm_num : (0:ℝ)<2),
    mul_le_mul_iff_left₀ (by positivity)]
  rfl

lemma closed (hv : v.Good) (L : Layout Plane X) (c : ℝ) : IsClosed {t | Cost v L t c} := by
  apply isClosed_of_closure_subset
  intro t ht
  refine of_forall (fun ε he => ?_)
  obtain ⟨n, hn, span⟩ := ((eventually_gt_atTop 0).and (Profile.eventually_span L he)).exists
  apply of_pow hn
  let cheap := {w | Cost v L w c}
  let A := (fun w => tpow w n) '' cheap
  apply span _ hv c A
  · rintro _ ⟨_, _, rfl⟩
    exact isSymmetric_tpow _ _
  · rintro _ ⟨_, hw, rfl⟩
    exact pow hw n
  let D := Submodule.span ℂ A
  have cont : Continuous (fun w : X → ℂ => tpow w n) := by
    refine continuous_pi (fun x => ?_)
    simp only [tpow_apply]
    fun_prop
  refine closure_minimal ?_
    (D.closed_of_finiteDimensional.preimage cont) ht
  exact fun w hw => Submodule.subset_span ⟨w,hw,rfl⟩

end Cost

end OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost
