/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Specialization/Simultaneous.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Calibration.Realization
public import Azurite.Theory.Schanuel.Schanuel.Specialization.Scale
public import Azurite.Theory.Schanuel.Schanuel.Register.Basic
public import Azurite.Theory.Schanuel.Schanuel.MovingFlags.Filtration

set_option linter.all false -- as in the upstream build

section

/-!
# Growth of the digit depth

The depth `reserve k` is the ceiling of `k * (log k) ^ (1 / 4)`. It eventually exceeds every
fixed multiple of `k`, and its ratio to `k * √(log k)` tends to zero. Both bounds hold along
the selected scales, independently of the degree cutoff.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization

open Calibration Filter Topology

def reserve (k : ℝ) : ℕ :=
  ⌈k * √√(Real.log k)⌉₊

private lemma tendsto_cushion :
    Tendsto (fun k => √√(Real.log k)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)

lemma deep (c : ℝ) : ∀ᶠ k in atTop, c * k ≤ reserve k := by
  filter_upwards [eventually_ge_atTop 0, tendsto_cushion.eventually (eventually_ge_atTop c)]
    with k hk h
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left h hk).trans (Nat.le_ceil _)

lemma shallow :
    Tendsto (fun k : ℝ => (reserve k : ℝ) / (k * √(Real.log k))) atTop (𝓝 0) := by
  have hc : Tendsto (fun k => k * √√(Real.log k)) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ tendsto_cushion
  refine ((tendsto_nat_ceil_div_atTop.comp hc).div_atTop tendsto_cushion).congr ?_
  intro k
  rw [Function.comp_apply, div_div, mul_assoc, ← sq,
    Real.sq_sqrt (Real.sqrt_nonneg _)]
  rfl

variable {p : Plan} (f : SelectedScales p) (A : f.I → p.P → StateSpace) (v : p.P)

abbrev mantle : DigitScale f.I where
  toScaledFamily := (f.venue A).batch v
  K := ramp f
  two_le _ := p.two_le_K _
  weight_eq _ := rfl
  N i := reserve ((ramp f).height i)
  deep c := f.K_grows.eventually (deep c)

lemma mantle_shallow :
    let M := mantle f A v
    Tendsto (fun i => (M.N i : ℝ) / (M.k i * √(M.r i))) M.U (𝓝 0) :=
  shallow.comp f.K_grows

end OAI.NumberTheory.Transcendence.Schanuel.Specialization
end
end

end

/-!
# Simultaneous choice of exponent and radius

For finitely many active filtrations, the union of the exceptional sets of exponents is
countable. Choose an exponent outside this union in the prescribed interval, then a radius
large enough for every filtration.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization

open Calibration MovingFlags Filter

variable [StateSpace.Facts] {p : Plan}

lemma simultaneous [MeasurementExistence] (f : SelectedScales p) (A : f.I → p.P → StateSpace)
    {β δ : ℝ} (lo : 1 - p.a < β) (hi : β < 1)
    (h : ∀ v, Nonempty (ActiveFiltration (mantle f A v) β δ)) (N : ℕ) :
    ∃ (w : Waist p) (R : ℕ), Nonempty
      (∀ v, Measurement ((f.venue A).batch v) (ramp f) (special f w) N R δ) := by
  choose bad count fire using fun v => MeasurementExistence.measure (h v).some hi N
  have hc : ¬ Set.Ioo (1 - p.a) β ⊆ ⋃ v, bad v := fun sub =>
    lo.not_ge (Cardinal.Real.Ioo_countable_iff.mp ((Set.countable_iUnion count).mono sub))
  obtain ⟨x, ⟨hxl, hxu⟩, hx⟩ := Set.not_subset.mp hc
  let w : Waist p := ⟨x, hxl, hxu.trans hi⟩
  have hR : ∀ᶠ R in atTop, ∀ v : p.P,
      Nonempty (Measurement ((f.venue A).batch v) (ramp f) (special f w) N R δ) :=
    eventually_all.mpr fun v =>
      fire v x w.β_pos hxu (fun hb => hx (Set.mem_iUnion_of_mem v hb))
  obtain ⟨R, hR⟩ := hR.exists
  exact ⟨w, R, ⟨fun v => (hR v).some⟩⟩

end OAI.NumberTheory.Transcendence.Schanuel.Specialization
