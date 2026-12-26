/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Tensor/Flat/Compact.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Tensor.Flat.Profile
public import Azurite.Theory.Schanuel.Tensor.Price.Width
public import Azurite.Theory.Schanuel.Tensor.Robust.BlockSpec

set_option linter.all false -- as in the upstream build

/-!
# Approximation of ordinary flats by probes

* Compactness (in ultralimit form) of profiles with capacity constraints.
* A directed family of products of wires to *probe* flatness. If
  total defect stays bounded, the limit prices wires exactly.
* Relative to two assembly nodes (TP characterization and block
  obstruction), existence of an ordinary flat: wires cannot be
  discounted in TP, so there are profiles paying close to full cost
  even for large probes.
* Eventual approximation of a fixed flat upper-bound test among general
  profiles on adding a probe.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open Filter Topology
open scoped Classical

namespace Profile

variable {ι : Type}

lemma compact (u : Ultrafilter ι) (w : ι → Profile)
    (h : ∀ {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X} {T : X → ℂ} {p : ℝ},
      TP L T p → ∀ᶠ i in u, (w i).ρ L T ≤ 2 ^ p) :
    ∃ v : Profile, v.Good ∧
      ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (T : X → ℂ),
        Tendsto (fun i => (w i).ρ L T) u (𝓝 (v.ρ L T)) := by
  have lim {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (T) :
      Tendsto (fun i => (w i).ρ L T) u (𝓝 (limUnder (u : Filter ι) fun i => (w i).ρ L T)) := by
    obtain ⟨p, hp⟩ := exists_tp_format L
    obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map (fun i => (w i).ρ L T))
      (le_principal_iff.mpr ((h (hp T)).mono fun i hi => ⟨(w i).nonneg .., hi⟩))
    exact tendsto_nhds_limUnder ⟨x, hx⟩
  let v : Profile :=
    { ρ := fun L T => limUnder (u : Filter ι) fun i => (w i).ρ L T
      nonneg := fun _ _ => ge_of_tendsto' (lim _ _) fun i => (w i).nonneg ..
      zero := fun _ => tendsto_nhds_unique (lim _ _)
        (tendsto_const_nhds.congr fun i => ((w i).zero ..).symm)
      mono := fun e => le_of_tendsto_of_tendsto' (lim _ _) (lim _ _) fun i => (w i).mono e
      prod := fun L T => tendsto_nhds_unique (lim _ _)
        ((tendsto_finsetProd _ fun j _ => lim (L j) (T j)).congr fun i => ((w i).prod L T).symm)
      weak := fun s => by
        obtain ⟨c, hc⟩ := exists_width s.finite_toSet
        refine ⟨c, hc.nonneg, fun L hL I _ _ T => ?_⟩
        obtain ⟨j, hj⟩ := frequently_exists.mp (Eventually.of_forall (f := (u : Filter ι))
          fun i => (w i).sum hL T).frequently
        refine ⟨j, le_of_tendsto_of_tendsto_of_frequently (lim _ _)
          ((lim _ _).mul tendsto_const_nhds) ?_⟩
        have hg : TP (OAI.NumberTheory.Transcendence.Tensor.broadcast s I) (shared _ _ ℂ) (c * bits I) := hc.tp _ (fun a => a.property) _
        refine (hj.and_eventually (h hg)).mono fun i hi =>
          hi.1.trans (mul_le_mul_of_nonneg_left ?_ ((w i).nonneg ..))
        exact ((w i).sh_eq_exp _ _).symm.trans_le hi.2 }
  refine ⟨v, fun a b => ?_, lim⟩
  have hg : v.ρ (Layout.wire a b Bool) (wire Bool ℂ) ≤ _ :=
    le_of_tendsto (lim _ _) (h (tp_wire a b Bool))
  simpa [v.wire_eq, Real.rpow_le_rpow_left_iff one_lt_two, bits_bool] using hg

lemma overhead_bounded (s : Finset Plane) :
    ∃ c, 0 ≤ c ∧ ∀ v : Profile, v.Good → v.overhead s ≤ c := by
  obtain ⟨c, hc⟩ := exists_width s.finite_toSet
  refine ⟨c, hc.nonneg, fun v hv => ?_⟩
  have hg : TP (OAI.NumberTheory.Transcendence.Tensor.broadcast s Bool) (shared _ _ ℂ) (c * bits Bool) := hc.tp _ (fun a => a.property) _
  have hp := hv.tp hg
  rwa [v.sh_eq_exp, bits_bool, mul_one, mul_one,
    Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)] at hp

variable {X : Type} [Finite X] [Nonempty X]

def SpanLaw (L : Layout Plane X) (ε : ℝ) (n : ℕ) : Prop :=
  ∀ v : Profile, v.Good → ∀ (p : ℝ) (A : Set ((Fin n → X) → ℂ)),
    (∀ T ∈ A, IsSymmetric T) →
    (∀ T ∈ A, v.ρ (L.pow n) T ≤ 2 ^ (p * n)) →
    ∀ T ∈ Submodule.span ℂ A, v.ρ (L.pow n) T ≤ 2 ^ ((p+ε) * n)

theorem eventually_span (L : Layout Plane X) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, SpanLaw L ε n := by
  let s := L.finite_supp.toFinset
  have sub : L.supp ⊆ s := by simp [s]
  obtain ⟨c, hc0, hc⟩ := overhead_bounded s
  filter_upwards [eventually_compress (I := X) (K := ℂ)
    (by positivity : 0 < ε/(c + 1))] with n hn
  intro v hv p A hs hp T hT
  obtain ⟨k, U, a, hk, hU, rfl⟩ := hn A hs T hT

  refine (v.bound_sum ((L.supp_pow n).trans sub)
    (fun i => (v.smul_le _ _ (a i)).trans (hp _ (hU i)))).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rw [add_mul]
  refine add_le_add_right ((mul_le_mul ((hc _ hv).trans (le_add_of_nonneg_right zero_le_one))
    hk (bits_nonneg _) (by positivity)).trans_eq ?_) _
  field_simp

end Profile
end OAI.NumberTheory.Transcendence.Tensor.Flat
