/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Growth/MetricSlope.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Growth.Contractions

set_option linter.all false -- as in the upstream build

section

/-!
# Quasilinearization of limit states

The bracket pairs two increments using squared distances. Comparable
increases have nonnegative pairing.
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter Circuit
open scoped Alphabet unitInterval

namespace LimitState

variable {ι : Type*} {B : ScaledFamily ι} {X : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)]
variable [∀ i, Alphabet (X i)]

/-- Polarization on two increments a→b and c→d. -/
@[expose] def bracket (a b c d : LimitState B X) : RealGerm B.U :=
  (sq a d + sq b c - sq a c - sq b d) / 2

theorem bracket_rep (a b c d : LimitState B X) :
    bracket a b c d =
      B.eval (fun i => CAT.cross (a.rep i) (b.rep i) (c.rep i) (d.rep i)) := by
  simp only [CAT.cross, Scale.eval_div_const, Scale.eval_sub, Scale.eval_add,
    map_ofNat, bracket, sq, StateFamily.sq]

theorem bracket_comm (a b c d : LimitState B X) :
    bracket a b c d = bracket c d a b := by
  rw [bracket_rep, bracket_rep]
  exact B.eval_congr (Eventually.of_forall fun _ => CAT.cross_symm ..)

@[simp] theorem bracket_self (a b : LimitState B X) : bracket a b a b = sq a b := by
  rw [bracket_rep]
  simp only [CAT.cross_self, sq, StateFamily.sq]

@[simp] theorem bracket_base (a b c : LimitState B X) : bracket a b c c = 0 := by
  rw [bracket]
  ring

theorem bracket_add (a b c d e : LimitState B X) :
    bracket a b c e + bracket a b e d = bracket a b c d := by
  simp only [bracket_rep, ← Scale.eval_add]
  exact B.eval_congr (Eventually.of_forall fun _ => (CAT.cross_add ..).symm)

theorem bracket_neg (a b c d : LimitState B X) :
    -bracket a b c d = bracket a b d c := by
  rw [neg_eq_iff_add_eq_zero, bracket_add, bracket_base]

theorem bracket_square (a b c : LimitState B X) :
    sq a c = sq a b + sq b c + 2 * bracket a b b c := by
  rw [bracket, sq_self]
  ring

theorem bracket_shift (a b c : LimitState B X) (s : ℝ) :
    bracket a b c (shift c s) =
      algebraMap ℝ _ s * (length b - length a) := by
  rw [bracket_comm, bracket, sq_shift, sq_shift]
  ring

theorem bracket_unshift (a b c : LimitState B X) (s : ℝ) :
    bracket a b (shift c (-s)) c =
      algebraMap ℝ _ s * (length b - length a) := by
  rw [← bracket_neg, bracket_shift, map_neg, neg_mul, neg_neg]

theorem bracket_young (a b c d : LimitState B X) (r : ℝ) :
    2 * algebraMap ℝ _ r * bracket a b c d ≤ algebraMap ℝ _ r ^ 2 * sq a b + sq c d := by
  rw [bracket_rep, ← map_ofNat (algebraMap ℝ (RealGerm B.U)) 2, ← map_mul, ← map_pow]
  simp only [sq, StateFamily.sq, ← Scale.eval_const_mul, ← Scale.eval_add]
  apply B.eval_mono
  filter_upwards with i
  generalize a.rep i = x, b.rep i = y, c.rep i = z, d.rep i = w
  have h : r * CAT.cross x y z w ≤ |r| * (dist x y * dist z w) :=
    (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact CAT.abs_cross_le ..)
  linear_combination 2*h + sq_nonneg (|r| * dist x y - dist z w) +
    (dist x y)^2 * sq_abs r

theorem bracket_le (a b c d : LimitState B X) :
    2 * bracket a b c d ≤ sq a b + sq c d := by
  simpa using bracket_young a b c d 1

theorem sq_quad (a b c d : LimitState B X) :
    sq a d + sq b c ≤ sq a c + sq b d + sq a b + sq c d := by
  have h := bracket_le a b c d
  rw [bracket] at h
  linear_combination h

variable {a b c d : LimitState B X} {s : ℝ}

/-- Monge inequality. -/
theorem sq_monge (h : a ≤ b) (k : c ≤ d) :
    sq a c + sq b d ≤ sq a d + sq b c := by
  simpa only [inf_eq_left.mpr h, sup_eq_right.mpr h, inf_eq_right.mpr k,
    sup_eq_left.mpr k] using sq_compare a d b c

theorem bracket_nonneg (h : a ≤ b) (k : c ≤ d) : 0 ≤ bracket a b c d := by
  rw [bracket, sub_sub]
  exact div_nonneg (sub_nonneg.mpr (sq_monge h k)) zero_le_two

theorem bracket_mono (h : a ≤ b) (k : c ≤ d) (e : LimitState B X) :
    bracket a b e c ≤ bracket a b e d := by
  rw [← bracket_add a b e d c]
  exact le_add_of_nonneg_right (bracket_nonneg h k)

theorem sq_via (h : a ≤ b) (k : b ≤ c) : sq a b + sq b c ≤ sq a c := by
  rw [bracket_square a b c]
  exact le_add_of_nonneg_right (mul_nonneg zero_le_two (bracket_nonneg h k))

theorem bracket_le_of_shift (h : a ≤ b) (k : d ≤ shift c s) :
    bracket a b c d ≤ algebraMap ℝ _ s * D b a :=
  (bracket_mono h k c).trans_eq (by rw [bracket_shift, D_of_le h])

theorem sq_le_of_shift (h : a ≤ b) (k : b ≤ shift a s) :
    sq a b ≤ algebraMap ℝ _ s * D b a := by
  rw [← bracket_self]
  exact bracket_le_of_shift h k

/-! Diamonds -/

/-- Opposite sides have equal length squared. -/
theorem sq_opposite (a b : LimitState B X) :
    sq b (a ⊔ b) = sq (a ⊓ b) a := by
  apply le_antisymm
  · simpa using sq_sup_left (a ⊓ b) a b
  · rw [sup_comm, inf_comm]
    simpa using sq_inf_left b (b ⊔ a) a

theorem sq_via_inf (a b : LimitState B X) :
    sq a b = sq (a ⊓ b) a + sq (a ⊓ b) b := by
  apply le_antisymm
  · have h := sq_monge (inf_le_left (a := a) (b := b)) (inf_le_right (a := a) (b := b))
    rw [sq_self, zero_add, add_comm, sq_comm a (a ⊓ b)] at h
    exact h
  · have h := sq_compare a b b b
    rw [inf_idem, sup_idem, sq_comm (a ⊔ b), sq_opposite, sq_self, add_zero, add_comm] at h
    exact h

theorem sq_via_sup (a b : LimitState B X) :
    sq a b = sq a (a ⊔ b) + sq b (a ⊔ b) := by
  rw [sq_opposite, sup_comm, sq_opposite, inf_comm b, add_comm, ← sq_via_inf]

theorem sq_diagonal (a b : LimitState B X) : sq (a ⊓ b) (a ⊔ b) = sq a b := by
  apply le_antisymm
  · have h := sq_quad (a ⊓ b) a b (a ⊔ b)
    linear_combination h - sq_via_inf a b - sq_via_sup a b
  · rw [sq_via_inf a b, ← sq_opposite, add_comm]
    exact sq_via inf_le_right le_sup_right

theorem bracket_inf (a b : LimitState B X) : bracket (a ⊓ b) a (a ⊓ b) b = 0 := by
  rw [bracket, sq_self, sq_via_inf a b, sq_comm a]
  ring

theorem bracket_sup (a b : LimitState B X) : bracket a (a ⊔ b) b (a ⊔ b) = 0 := by
  rw [bracket, sq_self, sq_via_sup a b, sq_comm (a ⊔ b)]
  ring
end LimitState
end OAI.NumberTheory.Transcendence.Schanuel.Growth
end
end

end

/-!
# Metric slope inequality for limit states
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter Circuit
open scoped Alphabet unitInterval

namespace LimitState

variable {ι : Type*} {B : ScaledFamily ι} {X : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)]
variable [∀ i, Alphabet (X i)]

theorem bracket_cut (a b : LimitState B X) (s : ℝ) :
    let c := b ⊓ shift a s
    bracket a c c b = algebraMap ℝ _ s * D b c := by
  dsimp only
  rw [bracket_comm, D_of_le inf_le_left, ← bracket_shift _ _ a s,
    ← bracket_add _ _ a (shift a s) (b ⊓ shift a s), bracket_inf, add_zero]

theorem bracket_cut' (a b : LimitState B X) (s : ℝ) :
    let c := a ⊔ shift b (-s)
    bracket a c c b = algebraMap ℝ _ s * D c a := by
  dsimp only
  rw [D_of_le le_sup_left, ← bracket_unshift _ _ b s,
    ← bracket_add _ _ (shift b (-s)) b (a ⊔ shift b (-s)), bracket_sup, zero_add]

theorem sq_cut (a b : LimitState B X) (s : ℝ) :
    let c := b ⊓ shift a s
    sq a b = sq a c + sq c b + 2 * algebraMap ℝ _ s * D b c := by
  dsimp only
  rw [mul_assoc, ← bracket_cut]
  exact bracket_square ..

theorem sq_cut' (a b : LimitState B X) (s : ℝ) :
    let c := a ⊔ shift b (-s)
    sq a b = sq a c + sq c b + 2 * algebraMap ℝ _ s * D c a := by
  dsimp only
  rw [mul_assoc, ← bracket_cut']
  exact bracket_square ..

variable {a b : LimitState B X} {s : ℝ}

/-- Upper and lower slope bounds, cutting from below. -/
theorem slope (h : a ≤ b) (hs : 0 ≤ s) :
    let c := b ⊓ shift a s
    2 * algebraMap ℝ _ s * D b c ≤ sq b a - sq b c ∧
    sq b a - sq b c ≤ 2 * algebraMap ℝ _ s * D b a := by
  let c := b ⊓ shift a s
  have h₁ : a ≤ c := le_inf h (le_shift _ hs)
  have h₂ : c ≤ b := inf_le_left
  rw [sq_comm b a, sq_cut a b s, sq_comm c b]
  constructor
  · linear_combination sq_ge_zero a c
  · have bound := sq_le_of_shift h₁ (show c ≤ shift a s from inf_le_right)
    have key := sq_ge_zero a c
    rw [D_of_le h₁] at bound
    rw [D_of_le h₂, D_of_le h]
    linear_combination 2 * bound + key

theorem D_shift_bound (a b : LimitState B X) (s : ℝ) :
    2 * algebraMap ℝ _ s * D (shift a (-s)) b ≤ sq a b := by
  rw [sq_comm, sq_cut' b a s, sup_comm, D_sup_left_of_le (le_refl b)]
  exact le_add_of_nonneg_left (add_nonneg (sq_ge_zero ..) (sq_ge_zero ..))

theorem D_shift_le (a b : LimitState B X) (_hs : 0 ≤ s) :
    2 * algebraMap ℝ _ s * D (shift a (-s)) b ≤ sq a b :=
  D_shift_bound a b s

theorem shift_le_of_sq_eq_zero (h : sq a b = 0) (hs : 0 < s) :
    shift a (-s) ≤ b := by
  have p : (0 : RealGerm B.U) < algebraMap ℝ _ s := by
    simpa using (algebraMap_strictMono (RealGerm B.U)) hs
  rw [le_def]
  by_contra k
  exact (D_shift_bound a b s).not_gt (by
    rw [h]; exact mul_pos (by positivity) (lt_of_le_of_ne (D_nonneg ..) (Ne.symm k)))

theorem D_gain (h : ¬ a ≤ b) :
    ∃ r > (0 : ℝ), algebraMap ℝ _ r ≤ D a b := by
  have k : 0 < D a b := lt_of_le_of_ne (D_nonneg ..) (fun e => h (le_def.mpr e.symm))
  obtain ⟨r, p, hr⟩ := trim_pos_iff.mp k
  refine ⟨r, p, ?_⟩
  rw [← trim_const]
  exact trim_mono hr

theorem D_young (a b : LimitState B X) (r : ℝ) :
    2 * algebraMap ℝ _ r * D a b ≤ algebraMap ℝ _ r ^ 2 * sq a b + B.mass X := by
  have h := bracket_young (a ⊓ b) a a (shift a 1) r
  rw [bracket_shift, map_one, one_mul, ← D_via_inf, sq_comm a, sq_shift] at h
  simp only [sq_self, map_one, sub_self, mul_zero, one_pow, one_mul, zero_add] at h
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) le_rfl)
  rw [sq_via_inf a b]
  exact le_add_of_nonneg_right (sq_ge_zero ..)

private theorem le_of_mass {c : ℝ} (h : B.mass X ≤ algebraMap ℝ _ c)
    (k : sq a b = 0) : a ≤ b := by
  by_contra l
  obtain ⟨r, p, hr⟩ := D_gain l
  let t := (|c|+1) / r
  have ord := algebraMap_strictMono (α := ℝ) (RealGerm B.U)
  have pt : 0 < algebraMap ℝ (RealGerm B.U) t := by
    simpa using ord (by unfold t; positivity : 0 < t)
  have hx := D_young a b t
  rw [k, mul_zero, zero_add] at hx
  have low : c < 2 * t * r := by
    rw [mul_assoc, show t * r = |c|+1 from div_mul_cancel₀ _ p.ne']
    linarith [le_abs_self c, abs_nonneg c]
  apply (ord low).not_ge
  rw [map_mul, map_mul, map_ofNat]
  exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans (hx.trans h)

/-- At finite mass, squared distance separates. -/
theorem sq_eq_zero_iff_of_mass_le {c : ℝ} (h : B.mass X ≤ algebraMap ℝ _ c) :
    sq a b = 0 ↔ a = b :=
  ⟨fun k => le_antisymm (le_of_mass h k) (le_of_mass h ((sq_comm b a).trans k)),
    by rintro rfl; exact sq_self _⟩
