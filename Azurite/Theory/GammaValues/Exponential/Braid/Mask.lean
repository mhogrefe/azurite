/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Exponential/Braid/Mask.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.GammaValues.Shared.LogCard

set_option linter.all false -- as in the upstream build

/-!
# Mask interface for exponential circuits (P3/P4)

This shared interface abstracts the two-stage read restrictions used to obtain
an embedding-local price drop in P4, §§12–14. A label splits (up to tiny padding)
into controllers (`c`, `d`) and followers (`E`, `F`). The first phase A may read
the followers, each translated by the corresponding mask `μ` or `ν` depending
on slot and controllers (both controllers for `F`, just `c` for `E`). The
second phase B may read `c` and the untranslated `E`.

We allow arbitrary masks and no exceptions (a simplification in applications).
To handle wraps, the pricing argument internally adds catalysts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ZetaValues.Exponential.Braid

/-- Digits in pairs, for a follower step via a chord and a detour wire. -/
abbrev Digs (n e : ℕ) := Fin e → ZMod n × ZMod n

theorem logCard_digs (n e : ℕ) [NeZero n] :
    logCard (Digs n e) = e * (2 * Real.log n) := by
  rw [logCard_fun, Nat.card_fin, logCard_prod, logCard_zmod, two_mul]

/-- Read restriction data for labels `I`, slots `K`. -/
structure Mask (n : ℕ) (I K : Type) where
  C : Type
  D : Type
  [finC : Fintype C]
  [finD : Fintype D]
  [neC : Nonempty C]
  [neD : Nonempty D]
  e : ℕ
  f : ℕ
  c : I → C
  d : I → D
  E : I → Digs n e
  F : I → Digs n f
  μ : K → C → Digs n e
  ν : K → C → D → Digs n f
  inj : Function.Injective (fun i => (c i, d i, E i, F i))

attribute [instance] Mask.finC Mask.finD Mask.neC Mask.neD

namespace Mask

variable {n : ℕ} {I K : Type} (L : Mask n I K)

/-- First phase read, controlled by slot. -/
def front (k : K) (i : I) : Digs n L.e × Digs n L.f :=
  (L.E i + L.μ k (L.c i), L.F i + L.ν k (L.c i) (L.d i))

/-- Second phase read. -/
def back (i : I) : L.C × Digs n L.e :=
  (L.c i, L.E i)

/-- Capacity conditions; A payload `a`, total payload `N` (both in nats). -/
structure Valid (s : ℕ) (a N : ℝ) : Prop where
  padding : logCard L.C + logCard L.D + logCard (Digs n L.e) + logCard (Digs n L.f)
    ≤ logCard I + (s : ℝ) ^ (-30 : ℤ)
  budget : logCard (Digs n L.e) + logCard (Digs n L.f) ≤ a + N / (s : ℝ)^30
  saving : N / (s : ℝ)^2 ≤ logCard L.D

end Mask

end OAI.NumberTheory.ZetaValues.Exponential.Braid
