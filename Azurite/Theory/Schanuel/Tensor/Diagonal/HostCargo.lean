/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostCargo.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.MinMax
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Data.Nat.Bitwise
public import Azurite.Theory.Schanuel.Tensor.Diagonal.Host
public import Mathlib.Logic.Equiv.Fin.Basic
import Azurite.Theory.Schanuel.Tensor.Diagonal.DSLLogic
import Mathlib.Algebra.BigOperators.Fin
public import Azurite.Theory.Schanuel.Tensor.Diagonal.DSLArithmetic
import Azurite.Theory.Schanuel.Tensor.Diagonal.Bound
public import Azurite.Theory.Schanuel.Shared.Batcher

set_option linter.all false -- as in the upstream build

section

/-!
# Distributed verification of traces

We are constructing the diagonalizing host. The state guessed at each
processor will include blocks of records; the global specifications
include sorting and scanning copies of the distributed records. We need
the host tensors to check these specs from data in their immediate
neighborhoods, at bounded costs, and with unique trace witnesses.

Here we formalize this for **networks**. Each layer is given by
an update rule on each entry which can peek at the partner (index
toggling one bit). Records are distributed in blocks at processors
of the hypercube, so layer correctness is checkable locally.

Our networks:

* distributed Batcher sorting from the VP vs VNP release;
* cyclic shift to access predecessor (so we can verify a recurrence
  in a scan of the array).

Thus the traces and their verification can be very simple: logarithmic
or squared-logarithmic layers and direct checks of each update.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

open Codec Batcher
variable {s : Scale} {α : Type} {b h : ℕ}

/-! ## Layout -/

abbrev Pos (b : ℕ) := Fin (2 ^ b)

abbrev Block (h : ℕ) (α : Type) := Pos h → α

abbrev blockCodec (h : ℕ) (c : Codec α) : Codec (Block h α) :=
  pi fun _ => c

theorem testBit_hi (i : Pos b) {j : ℕ} (hj : b ≤ j) : i.val.testBit j = false :=
  Nat.testBit_lt_two_pow (i.isLt.trans_le <| Nat.pow_le_pow_right (by decide) hj)

theorem pos_ext {i i' : Pos b} (e : ∀ j, j < b → i.val.testBit j = i'.val.testBit j) : i = i' :=
  Fin.ext (Nat.eq_of_testBit_eq (fun j => (lt_or_ge j b).elim (e j)
    fun hj => by rw [testBit_hi i hj, testBit_hi i' hj]))

def bitEquiv (b : ℕ) : Pos b ≃ (Fin b → Bool) :=
  Equiv.ofBijective (fun i j => i.val.testBit j.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => pos_ext (fun j hj => congrFun e ⟨j, hj⟩), by simp [Pos]⟩)

def site (s : Scale) : s.pid ≃ Pos s.L := (bitEquiv _).symm

theorem site_testBit (p : s.pid) (j : ℕ) (hj : j < s.L) :
    (site s p).val.testBit j = p ⟨j, hj⟩ :=
  congrFun ((site s).symm_apply_apply p) ⟨j, hj⟩

theorem xorBit_bit (j : Fin b) (i : Pos b) (t : ℕ) :
    (xorBit j i).val.testBit t = (i.val.testBit t ^^ decide (j.val = t)) := by
  simp [xorBit, partner, Nat.testBit_two_pow]

theorem site_neighbor (p : s.pid) (j : Fin s.L) :
    site s (s.neighbor p j) = xorBit j (site s p) := by
  apply pos_ext
  intro t ht
  rw [xorBit_bit, site_testBit _ _ ht, site_testBit _ _ ht]
  rcases j with ⟨j, hj⟩
  by_cases h : j = t
  · subst j; simp [Scale.neighbor]
  · simp [Scale.neighbor, Ne.symm h, h]

def slot (s : Scale) (h : ℕ) : (s.pid × Pos h) ≃ Pos (s.L+h) :=
  (((site s).prodCongr (.refl _)).trans finProdFinEquiv).trans (finCongr (pow_add ..).symm)

theorem slot_val (p : s.pid) (i : Pos h) :
    (slot s h (p, i)).val = (site s p).val * 2^h + i.val := by
  rw [mul_comm, add_comm _ i.val]
  rfl

def flatten (s : Scale) (h : ℕ) : (s.pid → Block h α) ≃ Block (s.L+h) α :=
  (Equiv.curry ..).symm.trans ((slot s h).arrowCongr (.refl _))

theorem flatten_slot (x : s.pid → Block h α) (p : s.pid) (i : Pos h) :
    flatten s h x (slot s h (p, i)) = x p i :=
  congrFun (congrFun ((flatten s h).symm_apply_apply x) p) i

variable {σ : Type} {w k : ℕ} {S : Signals σ}

theorem bit_slot {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p) (i : Pos h) (j : ℕ) :
    Bit w S k (fun x => (slot s h (p x, i)).val.testBit j) := by
  simp only [slot_val, mul_comm _ (2^h), Nat.testBit_two_pow_mul_add _ i.isLt]
  by_cases hj : j < h
  · simp only [ite_eq_left hj]; exact Bit.const _
  · simp only [ite_eq_right hj]
    by_cases hj' : j-h < s.L
    · simp only [site_testBit _ _ hj']
      exact hp _
    · simp only [testBit_hi _ (le_of_not_gt hj')]
      exact Bit.const _

abbrev Dir (s : Scale) := Option (Fin s.L)

/-- Direction `none` looks at own processor. -/
def look (p : s.pid) : Dir s → s.pid := fun d => Option.elim d p (s.neighbor p)

theorem look_none (p : s.pid) : look p none = p := rfl

abbrev star (x : s.pid → α) (p : s.pid) : Dir s → α := x ∘ look p

def partnerIndex (s : Scale) (h : ℕ) (j : Fin (s.L+h)) (i : Pos h) : Dir s × Pos h :=
  if hj : j.val < h then (none, xorBit ⟨_, hj⟩ i)
  else (some ⟨j.val-h, by omega⟩, i)

theorem xorBit_slot (p : s.pid) (i : Pos h) (j : Fin (s.L+h)) :
    xorBit j (slot s h (p, i)) =
      slot s h (look p (partnerIndex s h j i).1, (partnerIndex s h j i).2) := by
  apply Fin.ext
  change partner _ _ = _
  rw [slot_val, slot_val]
  unfold partnerIndex
  split
  · rename_i hj
    exact partner_local _ i.isLt hj
  · rename_i hj
    simp only [look, Option.elim_some, site_neighbor]
    exact partner_cross _ i.isLt (le_of_not_gt hj)

theorem test_all_fin {n : ℕ} {R : Fin n → σ → Prop} (h : ∀ i, Test w S k (R i)) :
    Test w S (n*(k+1)) (fun x => ∀ i, R i x) := by
  simpa only [Nat.card_fin] using Test.all h

theorem fast_pi_fin {c : Codec α} (n : ℕ) (h : c.Fast w k) :
    (pi (fun _ : Fin n => c)).Fast w (n * (k+1)) := by
  simpa only [Nat.card_fin] using Fast.pi (fun _ : Fin n => h)

/-! ## Networks -/

structure Net (b : ℕ) (α : Type) where
  depth : ℕ
  dir : Fin depth → Fin b
  upd : Fin depth → Pos b → α → α → α
  run : Block b α → Fin (depth+1) → Block b α
  zero (x) : run x 0 = x
  succ (x) (t : Fin depth) (i : Pos b) :
    run x t.succ i = upd t i (run x t.castSucc i) (run x t.castSucc (xorBit (dir t) i))

namespace Net

def output (N : Net b α) (x : Block b α) : Block b α :=
  N.run x (Fin.last _)

variable (N : Net (s.L+h) α)

abbrev Trace := Fin (N.depth+1) → Block h α

abbrev traceCodec (c : Codec α) : Codec N.Trace :=
  pi (fun _ => blockCodec h c)

/-- The mathematically correct trace. -/
def trace (x : s.pid → Block h α) (p : s.pid) : N.Trace :=
  fun t i => N.run (flatten s h x) t (slot s h (p, i))

/-- Owner `p` starts with block `x`. `v` is a neighborhood of traces. -/
def Check (p : s.pid) (x : Block h α) (v : Dir s → N.Trace) : Prop :=
  (∀ i, v none 0 i = x i) ∧
    ∀ (t : Fin N.depth) (i : Pos h),
      let a := partnerIndex s h (N.dir t) i
      v none t.succ i =
        N.upd t (slot s h (p, i)) (v none t.castSucc i) (v a.1 t.castSucc a.2)

theorem trace_check (x : s.pid → Block h α) (p : s.pid) :
    N.Check p (x p) (star (N.trace x) p) := by
  constructor
  · intro i
    change N.run _ 0 (slot s h (p, i)) = _
    rw [N.zero, flatten_slot]
  · intro t i
    dsimp only [star, Function.comp_apply, look_none, trace]
    rw [N.succ, xorBit_slot]

theorem check_iff (x : s.pid → Block h α) (v : s.pid → N.Trace) :
    (∀ p, N.Check p (x p) (star v p)) ↔ v = N.trace x := by
  refine ⟨fun hv => ?_, by rintro rfl; exact N.trace_check _⟩
  funext p t i
  induction t using Fin.induction generalizing p i with
  | zero =>
      exact ((hv p).1 i).trans ((N.trace_check x p).1 i).symm
  | succ t ih =>
      refine ((hv p).2 t i).trans (Eq.trans ?_ ((N.trace_check x p).2 t i).symm)
      exact congrArg₂ _ (ih _ _) (ih _ _)

def last (v : N.Trace) : Block h α := v (Fin.last _)

theorem last_trace (x : s.pid → Block h α) (p : s.pid) (i : Pos h) :
    N.last (N.trace x p) i = N.output (flatten s h x) (slot s h (p, i)) := rfl

/-! ### Verification costs

With accessor costs bounded by `k` and update result bit costs bounded by `j`
(under these costs), the following suffices to check correctness.
-/

def testCost (c : Codec α) (k j : ℕ) :=
  2^h * (c.len * (k+k+2) + 1) + N.depth * (2^h * (c.len * (k+j+2)+1) + 1) + 1

variable {c : Codec α}

theorem fast_trace (hc : c.Fast w k) :
    (N.traceCodec c).Fast w ((N.depth+1) * (2^h * (k+1) + 1)) :=
  fast_pi_fin _ (fast_pi_fin _ hc)

/-- Cheap update rule (at processor `p`). -/
def Quick (c : Codec α) (w : ℕ) (S : Signals σ) (p : σ → s.pid) (k j : ℕ) : Prop :=
  ∀ t i (f g : σ → α), c.Easy w S k f → c.Easy w S k g →
    c.Easy w S j (fun x => N.upd t (slot s h (p x, i)) (f x) (g x))

theorem test {p : σ → s.pid} {x : σ → Block h α} {v : σ → Dir s → N.Trace} {j : ℕ}
    (hu : N.Quick c w S p k j)
    (hx : (blockCodec h c).Easy w S k x)
    (hv : ∀ d, (N.traceCodec c).Easy w S k (fun a => v a d)) :
    Test w S (N.testCost c k j) (fun a => N.Check (p a) (x a) (v a)) := by
  have he (d t i) : c.Easy w S k (fun a => v a d t i) := ((hv d).apply t).apply i
  exact (test_all_fin fun i => (he none 0 i).eq (hx.apply i)).and (test_all_fin fun t =>
    test_all_fin fun i => (he _ _ _).eq (hu t i _ _ (he _ _ _) (he _ _ _)))

end Net

/-! ## Sorting -/

@[no_expose] def sorter (b : ℕ) (α : Type) [LinearOrder α] : Net b α where
  depth := (layers b).length
  dir t := ((layers b).get t).j
  upd t i x y := if ((layers b).get t).minSel i then min x y else max x y
  run := logbook
  zero := logbook_first
  succ x t i := congrFun (logbook_succ x t) i

section
variable [LinearOrder α]

private theorem sorter_output (x : Block b α) :
    (sorter b α).output x = sort b true x :=
  logbook_last x

theorem sorter_depth (b : ℕ) (α : Type) [LinearOrder α] :
    (sorter b α).depth ≤ b ^ 2 :=
  length_layers _

theorem sorter_monotone (x : Block b α) : Monotone ((sorter b α).output x) := by
  rw [sorter_output]
  exact sort_monotone ..

theorem sorter_sum {A : Type*} [AddCommMonoid A] (x : Block b α) (f : α → A) :
    ∑ i, f ((sorter b α).output x i) = ∑ i, f (x i) := by
  rw [sorter_output]
  simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using ((sort_perm b true x).map f).sum_eq

theorem sorter_eq_iff (x : Block b α) : (sorter b α).output x = x ↔ Monotone x := by
  refine ⟨fun h => h ▸ sorter_monotone x, fun hx => ?_⟩
  rw [sorter_output]
  exact List.ofFn_injective ((sort_perm b true x).eq_of_pairwise' (r := (· ≤ ·))
    (List.pairwise_ofFn.mpr (fun _ _ h => sort_monotone _ _ h.le))
    (List.pairwise_ofFn.mpr (fun _ _ h => hx h.le)))

theorem sorter_quick {p : σ → s.pid} {c : Codec α} {j : ℕ}
    (hp : s.pidCodec.Easy w S k p)
    (hle : ∀ (x y : σ → α), c.Easy w S k x → c.Easy w S k y →
      Test w S j (fun a => x a ≤ y a)) :
    (sorter (s.L+h) α).Quick c w S p k (4*k+j+3) := by
  intro t i f g hf hg
  let l := (layers (s.L+h)).get t
  have hm : Test w S (k+k+1) (fun a => l.minSel (slot s h (p a, i)) = true) :=
    ((bit_slot hp i l.j).eq (bit_slot hp i l.a)).congr (by simp [Layer.minSel])
  have ht := hm.iff (hle _ _ hf hg)
  classical
  refine ((Easy.ite ht hf hg).mono (by omega)).congr ?_
  intro a
  change _ = (if l.minSel _ then min _ _ else max _ _)
  by_cases hl : f a ≤ g a
  · simp [hl]
  · simp [hl, min_eq_right (not_le.mp hl).le, max_eq_left (not_le.mp hl).le]
    cases l.minSel _ <;> simp


/-- Local certificate that a distributed array is sorted. -/
def CheckSorted (p : s.pid) (x : Block h α) (v : Dir s → (sorter (s.L+h) α).Trace) : Prop :=
  (sorter (s.L+h) α).Check p x v ∧ ∀ i, (sorter (s.L+h) α).last (v none) i = x i

theorem checkSorted_iff (x : s.pid → Block h α) (v : s.pid → (sorter (s.L+h) α).Trace) :
    (∀ p, CheckSorted p (x p) (star v p)) ↔
      v = (sorter (s.L+h) α).trace x ∧ Monotone (flatten s h x) := by
  unfold CheckSorted
  rw [forall_and, Net.check_iff, ← sorter_eq_iff]
  apply and_congr_right
  rintro rfl
  simp only [star, Function.comp_apply, look_none, Net.last_trace]
  constructor
  · intro h'
    funext j
    obtain ⟨⟨p, i⟩, rfl⟩ := (slot s h).surjective j
    rw [h', flatten_slot]
  · intro e p i
    rw [e, flatten_slot]

theorem test_sorted {p : σ → s.pid} {x : σ → Block h α}
    {v : σ → Dir s → (sorter (s.L+h) α).Trace} {c : Codec α} {j : ℕ}
    (hu : (sorter (s.L+h) α).Quick c w S p k j)
    (hx : (blockCodec h c).Easy w S k x)
    (hv : ∀ d, ((sorter (s.L+h) α).traceCodec c).Easy w S k (fun a => v a d)) :
    Test w S ((sorter (s.L+h) α).testCost c k j + 2^h * (c.len * (k+k+2)+1)+1)
      (fun a => CheckSorted (p a) (x a) (v a)) :=
  (Net.test _ hu hx hv).and (test_all_fin fun i =>
    (((hv none).apply (Fin.last _)).apply i).eq (hx.apply i))

end

/-! ## Cyclic shift -/

/-- Predecessor with wraparound. -/
def prev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n - 1 else i.val - 1, by split <;> omega⟩

namespace Shift

open Classical

/-- A borrow enters bit `j` when all lower bits are zero. -/
private def Owe (x j : ℕ) : Prop := ∀ t < j, x.testBit t = false

private theorem owe_succ (x j : ℕ) :
    Owe x (j+1) ↔ x % 2 = 0 ∧ Owe (x/2) j := by
  constructor
  · intro h
    have := h 0 (by omega)
    rw [Nat.testBit_zero, decide_eq_false_iff_not] at this
    exact ⟨by omega, fun t ht => by rw [← Nat.testBit_add_one]; exact h _ (by omega)⟩
  · rintro ⟨hx, h⟩ (_|t) ht
    · simp [Nat.testBit_zero, hx]
    · rw [Nat.testBit_add_one]
      exact h _ (by omega)

private theorem borrow {x : ℕ} (hx : 0 < x) (j : ℕ) :
    (x-1).testBit j = (x.testBit j ^^ decide (Owe x j)) := by
  induction j generalizing x with
  | zero =>
      by_cases e : x % 2 = 1
      · simp [Owe, Nat.testBit_zero, e, show (x-1) % 2 = 0 by omega]
      · simp [Owe, Nat.testBit_zero, e, show (x-1) % 2 = 1 by omega]
  | succ j ih =>
      simp only [owe_succ, Nat.testBit_add_one]
      by_cases e : x % 2 = 0
      · rw [show (x-1)/2 = x/2 - 1 by omega]
        simpa [e] using (ih (x := x/2) (by omega))
      · rw [show (x-1)/2 = x/2 by omega]
        simp [e]

private theorem owe_xor_iff (i : Pos b) (t : Fin b) {j : ℕ} (hj : j ≤ t.val) :
    Owe (xorBit t i) j ↔ Owe i j := by
  unfold Owe
  refine forall_congr' fun a => imp_congr_right fun ha => ?_
  simp [xorBit_bit, (ha.trans_le hj).ne']

private def source (t : ℕ) (i : Pos b) : Pos b :=
  (bitEquiv b).symm fun j => i.val.testBit j.val ^^ decide (j.val < t ∧ Owe i j.val)

private theorem source_test (t : ℕ) (i : Pos b) {j : ℕ} (hj : j < b) :
    (source t i).val.testBit j = (i.val.testBit j ^^ decide (j < t ∧ Owe i j)) :=
  congrFun ((bitEquiv b).apply_symm_apply _) ⟨j, hj⟩

private theorem source_zero (i : Pos b) : source 0 i = i := by
  apply pos_ext; intro j hj
  simp [source_test _ _ hj]

private theorem source_last (i : Pos b) : source b i = prev i := by
  apply pos_ext
  intro j hj
  by_cases hi : i.val = 0
  · simp [source_test _ _ hj, hj, prev, hi, Owe, Nat.testBit_two_pow_sub_one]
  · simpa [source_test _ _ hj, hj, prev, hi] using (borrow (Nat.pos_of_ne_zero hi) j).symm

private theorem source_succ (t : Fin b) (i : Pos b) :
    source (t.val+1) i = if Owe i t then source t (xorBit t i) else source t i := by
  split
  · rename_i hi
    apply pos_ext; intro j hj
    rw [source_test _ _ hj, source_test _ _ hj, xorBit_bit]
    rcases lt_trichotomy j t.val with h|h|h
    · simp [h, h.ne', show j < t.val+1 by omega, owe_xor_iff i t h.le]
    · subst j; simp [hi]
    · simp [h.ne, not_lt_of_ge h.le, show ¬ j < t.val+1 by omega]
  · rename_i hi
    apply pos_ext; intro j hj
    rw [source_test _ _ hj, source_test _ _ hj]
    by_cases h : j = t.val
    · subst j; simp [hi]
    · simp only [show (j < t.val+1) = (j < t.val) by exact propext (by omega)]

end Shift

open Shift

open Classical in
@[no_expose] def shift (b : ℕ) (α : Type) : Net b α where
  depth := b
  dir t := t
  upd t i a y := if Owe i t then y else a
  run x t i := x (source t i)
  zero x := by funext i; simp [source_zero]
  succ x t i := by
    change x (source (t.val+1) i) = _
    rw [source_succ, apply_ite x]
    rfl

theorem shift_depth (b : ℕ) (α : Type) : (shift b α).depth = b := by unfold shift; rfl

theorem shift_output (x : Block b α) (i : Pos b) :
    (shift b α).output x i = x (prev i) :=
  congrArg x (source_last i)

private theorem test_owe {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p)
    (i : Pos h) (t : ℕ) :
    Test w S (t*(k+2)) (fun a => Owe (slot s h (p a, i)) t) := by
  have hm (j : Fin t) := (bit_slot hp i j.val).eq (Bit.const (k := 0) false)
  apply (test_all_fin hm).congr
  intro a
  exact ⟨fun e j hj => e ⟨j, hj⟩, fun e j => e _ j.isLt⟩

theorem shift_quick {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p) (c : Codec α) :
    (shift (s.L+h) α).Quick c w S p k ((s.L+h)*(k+2)+k+k+1) := by
  classical
  intro t i f g hf hg
  exact Easy.ite ((test_owe hp i t.val).mono (Nat.mul_le_mul_right _ t.isLt.le)) hg hf

theorem test_slot_zero {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p) (i : Pos h) :
    Test w S ((s.L+h)*(k+2)) (fun a => (slot s h (p a, i)).val = 0) := by
  refine (test_owe hp i _).congr (fun a => ⟨fun h' => congrArg Fin.val (pos_ext (i' := 0) ?_), ?_⟩)
  · intro j hj
    rw [h' j hj]
    exact (Nat.zero_testBit _).symm
  · intro e _ _
    rw [e, Nat.zero_testBit]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end

end

/-!
# Distributed cargo check

Each site fields a block of letters: signed amounts addressed to named
addresses. A global condition ("fit") asks, for each address, that the
total addressed to it is at most its threshold (0 or 1).

Certificate: traces. Sort all letters by address. For each segment of
equal-address letters, take the running sum (the certificate includes
these accumulator values). Shift a copy of this array by one to enable
local checking of

* correspondence with the sorted array;
* accumulator recurrence, including resets;
* bound at each segment end.

We prove this works with unique witnesses, a small enough certificate,
and a cheap local predicate. Later this will check global additive conditions
in the signed count computed by our host.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

open Codec
variable (s : Scale)

/-- Bit length for amounts and labels. -/
def span := s.B (10^610)

/-- Log letters per site. -/
def ch := (peak-gap/20) * s.T

theorem pow_ch : 2 ^ ch s = s.B (peak-gap/20) := (s.B_eq _).symm

abbrev Label := Fin (span s) → Bool
abbrev labelCodec : Codec (Label s) := word _

/-- Address used to model a soup coordinate; includes threshold. -/
abbrev Box := Bool × Label s
abbrev boxCodec : Codec (Box s) := bool.prod (labelCodec s)

/-- Address space; besides boxes, three specials (cardinality
and two directions of exponent) and a space for permission requests. -/
abbrev Addr := Box s ⊕ (Fin 3 ⊕ s.pid)
abbrev addrCodec : Codec (Addr s) := (boxCodec s).sum ((fin 3).sum s.pidCodec)

abbrev Amt := Signed (span s)
abbrev amtCodec : Codec (Amt s) := signed _

structure Letter where
  addr : Addr s
  amt : Amt s

def letterEquiv : Letter s ≃ Addr s × Amt s where
  toFun l := (l.addr, l.amt)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev letterCodec := ((addrCodec s).prod (amtCodec s)).equiv (letterEquiv s)

variable {s}

def threshold : Addr s → Bool
  | .inl p => p.1
  | .inr _ => false

def limit (d : Addr s) : ℤ := (threshold d).toNat

theorem limit_nonneg (d : Addr s) : 0 ≤ limit d := Int.natCast_nonneg _

theorem limit_small (d : Addr s) : (limit d).natAbs ≤ 1 := by
  unfold limit
  cases threshold d <;> decide

def charge (l : Letter s) (d : Addr s) : ℤ :=
  postAt l.addr l.amt.val d

theorem charge_self (l : Letter s) : charge l l.addr = l.amt.val := by simp [charge, postAt_apply]
theorem charge_eq_zero (l : Letter s) {d} (h : d ≠ l.addr) : charge l d = 0 := ite_eq_right h

/-- Our global condition on a collection of letter blocks. -/
def Fits (x : s.pid → Block (ch s) (Letter s)) : Prop :=
  ∀ d, ∑ p, ∑ i, charge (x p i) d ≤ limit d

namespace Letter

def rank (l : Letter s) :=
  toLex ((addrCodec s).encNat l.addr, (amtCodec s).encNat l.amt)

instance : LinearOrder (Letter s) :=
  LinearOrder.lift' rank (fun _ _ h =>
    let h1 := Prod.mk.inj (toLex.injective h)
    (letterEquiv s).injective <| Prod.ext
      ((addrCodec s).encNat.injective h1.1)
      ((amtCodec s).encNat.injective h1.2))

private theorem key_mono {l m : Letter s} (h : l ≤ m) :
    (addrCodec s).encNat l.addr ≤ (addrCodec s).encNat m.addr :=
  Prod.Lex.monotone_fst l.rank m.rank h

theorem addr_middle {l m n : Letter s} (hl : l ≤ m) (hn : m ≤ n) (e : l.addr = n.addr) :
    l.addr = m.addr :=
  (addrCodec s).encNat.injective (le_antisymm (key_mono hl) (by rw [e]; exact key_mono hn))

end Letter

instance (s : Scale) : Finite (Letter s) := (letterCodec s).finite_dom


@[to_additive]
theorem prod_flatten {α M : Type} [CommMonoid M] {h : ℕ} (x : s.pid → Block h α) (f : α → M) :
    ∏ i, f (flatten s h x i) = ∏ p, ∏ i, f (x p i) := by
  rw [← (slot s h).prod_comp, Fintype.prod_prod_type]
  simp only [flatten_slot]

namespace Cargo

abbrev b (s : Scale) := s.L + ch s
def accBits (s : Scale) := b s + span s
abbrev Acc (s : Scale) := Signed (accBits s)
abbrev accCodec (s : Scale) : Codec (Acc s) := signed _

abbrev Bundle (s : Scale) := Letter s × Acc s
abbrev bundleCodec (s : Scale) : Codec (Bundle s) := (letterCodec s).prod (accCodec s)

/-- New segment? -/
def Cut (i : Pos (b s)) (l m : Letter s) : Prop :=
  i.val = 0 ∨ l.addr ≠ m.addr

open Classical

/-- The accumulator recurrence plus the test at segment end. -/
def Step (i : Pos (b s)) (curr before : Bundle s) : Prop :=
  curr.2.val = curr.1.amt.val + (if Cut i curr.1 before.1 then 0 else before.2.val) ∧
    (Cut i curr.1 before.1 → before.2.val ≤ limit before.1.addr)

section Running
variable (a : Block (b s) (Letter s))

/-- Correct accumulator value on a sorted array. -/
def running (i : Pos (b s)) : Acc s :=
  ⟨∑ j, if j ≤ i then charge (a j) (a i).addr else 0, by
    apply (Int.natAbs_sum_le ..).trans
    apply (Finset.sum_le_sum (g := fun _ => 2 ^ span s) _).trans
    · simp [Pos, accBits, pow_add]
    · intro j _
      rw [charge, postAt_apply]
      split_ifs
      · exact (a j).amt.property
      all_goals exact Nat.zero_le _⟩

private theorem reset_left (ha : Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) {j} (hj : j < i) :
    (a i).addr ≠ (a j).addr := by
  change j.val < i.val at hj
  have hi : i.val ≠ 0 := by omega
  have hp : (prev i).val = i.val - 1 := ite_eq_right hi
  intro e
  exact hc.resolve_left hi <| e.trans <| Letter.addr_middle (ha (show j.val ≤ (prev i).val by omega))
    (ha (show (prev i).val ≤ i.val by omega)) e.symm

private theorem recurrence (ha : Monotone a) (i) :
    (running a i).val = (a i).amt.val +
      (if Cut i (a i) (a (prev i)) then 0 else (running a (prev i)).val) := by
  calc
    _ = (a i).amt.val + ∑ j, if j < i then charge (a j) (a i).addr else 0 := by
      dsimp only [running]
      have h := Fintype.sum_ite_eq' i (fun _ => (a i).amt.val)
      rw [← h, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy j i with e|rfl|e
      · simp [e, e.le, e.ne]
      · simp [charge_self]
      · simp [not_lt_of_ge e.le, not_le_of_gt e, e.ne']
    _ = _ := by
      congr 1
      split
      next hc =>
        refine Finset.sum_eq_zero fun j _ => ?_
        split
        next hj => exact charge_eq_zero _ (reset_left a ha hc hj)
        next => rfl
      next hn =>
        unfold Cut at hn
        push Not at hn
        have hp : (prev i).val = i.val - 1 := ite_eq_right hn.1
        dsimp only [running]
        refine Finset.sum_congr rfl fun j _ => ?_
        have he : j < i ↔ j ≤ prev i := show j.val < i.val ↔ j.val ≤ (prev i).val by omega
        simp only [he, hn.2]

private theorem reset_right (ha : Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) {j} (hj : prev i < j) :
    (a (prev i)).addr ≠ (a j).addr := by
  change (prev i).val < j.val at hj
  by_cases hi : i.val = 0
  · have hp : (prev i).val = 2^(b s) - 1 := ite_eq_left hi
    omega
  have hp : (prev i).val = i.val - 1 := ite_eq_right hi
  intro e
  exact hc.resolve_left hi <| (Letter.addr_middle (ha (show (prev i).val ≤ i.val by omega))
    (ha (show i.val ≤ j.val by omega)) e).symm

private theorem total_at_cut (ha : Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) :
    (running a (prev i)).val = ∑ j, charge (a j) (a (prev i)).addr := by
  dsimp only [running]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rfl
  · exact (charge_eq_zero _ (reset_right a ha hc (not_le.mp ‹_›))).symm

private theorem exists_cut {d} (hd : ∃ j, d = (a j).addr) :
    ∃ i, Cut i (a i) (a (prev i)) ∧ d = (a (prev i)).addr := by
  obtain ⟨j, hj, hmax⟩ := (Finset.univ.filter fun j => d = (a j).addr).exists_max_image Fin.val
    (by simpa [Finset.Nonempty])
  have e := (Finset.mem_filter.mp hj).2
  by_cases hl : j.val + 1 < 2^(b s)
  · let i := (⟨_, hl⟩ : Pos (b s))
    have hp : prev i = j := Fin.ext (by simp [prev, i])
    refine ⟨i, ?_⟩
    rw [hp]
    exact ⟨Or.inr fun h => (Nat.not_succ_le_self j.val)
      (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.trans h.symm⟩)), e⟩
  · have hp : prev (0 : Pos (b s)) = j := Fin.ext (by simp [prev]; omega)
    exact ⟨0, Or.inl rfl, by rwa [hp]⟩

theorem steps_iff (ha : Monotone a) (z : Block (b s) (Acc s)) :
    (∀ i, Step i (a i, z i) (a (prev i), z (prev i))) ↔
      z = running a ∧ ∀ d, ∑ i, charge (a i) d ≤ limit d := by
  constructor
  · intro h
    have e : z = running a := by
      funext i
      induction i using (wellFounded_lt (α := Pos (b s))).induction with
      | _ i ih =>
        apply Subtype.ext
        refine (h i).1.trans ?_
        rw [recurrence _ ha]
        dsimp only
        split
        · rfl
        next hn =>
          have hi : i.val ≠ 0 := fun he => hn (Or.inl he)
          have hp : (prev i).val = i.val - 1 := ite_eq_right hi
          rw [ih (prev i) (show (prev i).val < i.val by omega)]
    refine ⟨e, ?_⟩
    subst z
    intro d
    by_cases hd : ∃ j, d = (a j).addr
    · obtain ⟨i, hc, rfl⟩ := exists_cut a hd
      rw [← total_at_cut a ha hc]
      exact (h i).2 hc
    · rw [Finset.sum_eq_zero (fun j _ => charge_eq_zero _ (fun he => hd ⟨j, he⟩))]
      exact limit_nonneg _
  · rintro ⟨rfl, h⟩ i
    exact ⟨recurrence a ha i, fun hc => (total_at_cut a ha hc).le.trans (h _)⟩

end Running

/-! ## Certificate -/

abbrev sortNet (s : Scale) := sorter (s.L + ch s) (Letter s)
abbrev shiftNet (s : Scale) := shift (s.L + ch s) (Bundle s)

abbrev CargoBlock (s : Scale) := Block (ch s) (Letter s)
abbrev AccBlock (s : Scale) := Block (ch s) (Acc s)

abbrev Cert (s : Scale) := (sortNet s).Trace × AccBlock s × (shiftNet s).Trace

abbrev certCodec (s : Scale) : Codec (Cert s) :=
  ((sortNet s).traceCodec (letterCodec s)).prod <|
    (blockCodec _ (accCodec s)).prod ((shiftNet s).traceCodec (bundleCodec s))

def bundle (t : (sortNet s).Trace) (z : AccBlock s) : Block (ch s) (Bundle s) :=
  fun i => ((sortNet s).last t i, z i)

def Check (p : s.pid) (x : CargoBlock s) (v : Dir s → Cert s) : Prop :=
  let y := bundle (v none).1 (v none).2.1
  (sortNet s).Check p x (fun d => (v d).1) ∧
  (shiftNet s).Check p y (fun d => (v d).2.2) ∧
  ∀ i, Step (slot s _ (p, i)) (y i) ((shiftNet s).last (v none).2.2 i)

section
variable (x : s.pid → CargoBlock s)

def sorted := (sortNet s).output (flatten s _ x)

def totals := (flatten s _).symm (running (sorted x))

def message (z : s.pid → AccBlock s) (p : s.pid) :=
  bundle ((sortNet s).trace x p) (z p)

def cert (p : s.pid) : Cert s :=
  ((sortNet s).trace x p, totals x p, (shiftNet s).trace (message x (totals x)) p)

theorem fits_sorted :
    (∀ d, ∑ i, charge (sorted x i) d ≤ limit d) ↔ Fits x := by
  have e d : ∑ i, charge (sorted x i) d = ∑ p, ∑ i, charge (x p i) d :=
    (sorter_sum _ (charge · d)).trans (sum_flatten x (charge · d))
  simp only [e, Fits]

theorem flatten_message (z) (i) :
    flatten s _ (message x z) i = (sorted x i, flatten s _ z i) := by
  obtain ⟨⟨p, j⟩, rfl⟩ := (slot s _).surjective i
  rw [flatten_slot, flatten_slot]
  rfl

theorem pass_iff (z : s.pid → AccBlock s) :
    (∀ p i, Step (slot s _ (p, i)) (message x z p i)
      ((shiftNet s).last ((shiftNet s).trace (message x z) p) i)) ↔
      z = totals x ∧ Fits x := by
  rw [totals, ← (flatten s _).injective.eq_iff, Equiv.apply_symm_apply, ← fits_sorted,
    ← steps_iff (sorted x) (sorter_monotone _)]
  conv => rhs; rw [← (slot s (ch s)).forall_congr_right, Prod.forall]
  refine forall_congr' fun p => forall_congr' fun i => ?_
  rw [Net.last_trace, shift_output, flatten_message, flatten_slot]
  rfl

theorem check_iff (v : s.pid → Cert s) :
    (∀ p, Check p (x p) (star v p)) ↔ v = cert x ∧ Fits x := by
  constructor
  · intro h
    have ht := ((sortNet s).check_iff x (fun p => (v p).1)).mp (fun p => (h p).1)
    let z p := (v p).2.1
    have ey p : bundle (star v p none).1 (star v p none).2.1 = message x z p :=
      congrArg (bundle · (z p)) (congrFun ht p)
    have hu := ((shiftNet s).check_iff (message x z) (fun p => (v p).2.2)).mp
      (fun p => ey p ▸ (h p).2.1)
    obtain ⟨ez, hf⟩ := (pass_iff x z).mp fun p i => by
      rw [← hu, ← ey]
      exact (h p).2.2 i
    rw [ez] at hu
    exact ⟨funext fun p => Prod.ext (congrFun ht p)
      (Prod.ext (congrFun ez p) (congrFun hu p)), hf⟩
  · rintro ⟨rfl, hf⟩ p
    exact ⟨(sortNet s).trace_check x p, (shiftNet s).trace_check (message x (totals x)) p,
      (pass_iff x _).mpr ⟨rfl, hf⟩ p⟩

end
end Cargo

/-! ## Complexity -/

theorem fast_word_fin (w n : ℕ) : (word (Fin n)).Fast w n := by
  simpa only [Nat.card_fin] using fast_word (Fin n) (w := w)

section

variable (s) (w : ℕ)

theorem fast_label : (labelCodec s).Fast w (span s) :=
  fast_word_fin ..

theorem fast_box : (boxCodec s).Fast w (s.B (10^611)) :=
  (fast_bool.prod (fast_label s w)).mono (by diag_bound s)

theorem fast_addr : (addrCodec s).Fast w (s.B (10^612)) :=
  ((fast_box s w).sum ((fast_fin 3).sum (fast_word_fin w s.L))).mono (by
    rw [show Nat.clog 2 3 = 2 by decide]
    diag_bound s)

theorem fast_amt : (amtCodec s).Fast w (s.B (10^612)) :=
  (fast_signed (span s)).mono (by diag_bound s)

theorem fast_letter : (letterCodec s).Fast w (s.B (10^613)) :=
  (((fast_addr s w).prod (fast_amt s w)).equiv _).mono (by diag_bound s)

namespace Cargo

theorem fast_acc : (accCodec s).Fast w (s.B (10^613)) :=
  (fast_signed (accBits s)).mono (by diag_bound s)

theorem fast_bundle : (bundleCodec s).Fast w (s.B (10^614)) :=
  ((fast_letter s w).prod (fast_acc s w)).mono (by diag_bound s)

theorem sort_depth : (sortNet s).depth ≤ (b s)^2 := sorter_depth ..
theorem sh_depth : (shiftNet s).depth ≤ b s := (shift_depth ..).le

theorem fast_cert : (certCodec s).Fast w (s.B (peak-gap/30)) :=
  (((sortNet s).fast_trace (fast_letter s w)).prod
    ((fast_pi_fin _ (fast_acc s w)).prod ((shiftNet s).fast_trace (fast_bundle s w)))).mono (by
      rw [pow_ch]
      diag_bound s [sort_depth s, sh_depth s])

end Cargo
end

variable {σ : Type} {w k : ℕ} {S : Signals σ}

theorem bit_threshold {d : σ → Addr s} (hd : (addrCodec s).Easy w S k d) :
    Bit w S k (fun a => threshold (d a)) := by
  refine (hd (Sum.inl (Sum.inr (Sum.inl ())))).congr (fun a => ?_)
  cases d a <;> rfl

theorem digits_limit {d : σ → Addr s} (hd : (addrCodec s).Easy w S k d) :
    Digits w S (k+1) (fun a => limit (d a)) :=
  fun i => (bit_threshold hd).map (fun b => (b.toNat : ℤ).testBit i)

theorem easy_letter_iff {f : σ → Letter s} :
    (letterCodec s).Easy w S k f ↔
      (addrCodec s).Easy w S k (fun a => (f a).addr) ∧
      (amtCodec s).Easy w S k (fun a => (f a).amt) :=
  easy_equiv_iff.trans easy_prod_iff

namespace Cargo

theorem test_letter_le {f g : σ → Letter s}
    (hf : (letterCodec s).Easy w S 1 f) (hg : (letterCodec s).Easy w S 1 g) :
    Test w S (s.B (10^615)) (fun a => f a ≤ g a) := by
  obtain ⟨fx, fy⟩ := easy_letter_iff.mp hf
  obtain ⟨gx, gy⟩ := easy_letter_iff.mp hg
  refine (((fx.order_lt gx).or ((fx.eq gx).and (fy.order_le gy))).congr ?_).mono
    (by diag_bound s [(fast_addr s w).len_le, (fast_amt s w).len_le])
  intro a
  change _ ↔ (f a).rank ≤ (g a).rank
  rw [Prod.Lex.le_iff]
  simp only [Letter.rank, ofLex_toLex, EmbeddingLike.apply_eq_iff_eq]
  rfl

variable {p : σ → s.pid}

open Classical

theorem test_step {x y : σ → Bundle s}
    (hp : s.pidCodec.Easy w S 1 p)
    (hx : (bundleCodec s).Easy w S 1 x)
    (hy : (bundleCodec s).Easy w S 1 y) (i : Pos (ch s)) :
    Test w S (s.B (10^620)) (fun a => Step (slot s _ (p a, i)) (x a) (y a)) := by
  obtain ⟨xd, xm⟩ := easy_letter_iff.mp hx.fst
  obtain ⟨yd, _⟩ := easy_letter_iff.mp hy.fst
  let C a := Cut (slot s _ (p a, i)) (x a).1 (y a).1
  have hc : Test w S (s.B (10^615)) C :=
    ((test_slot_zero hp i).or (xd.eq yd).not).mono (by diag_bound s [(fast_addr s w).len_le])
  have hd := Digits.ite hc (.const (k := 0) 0) hy.snd.signed_val
  have hbd a : ((x a).1.amt.val + (if C a then 0 else (y a).2.val)).natAbs ≤ 2^(accBits s + 1) := by
    apply (Int.natAbs_add_le ..).trans
    rw [pow_succ, mul_two]
    apply Nat.add_le_add
    · exact (x a).1.amt.property.trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
    · split
      · exact Nat.zero_le _
      · exact (y a).2.property
  have he := hx.snd.signed_val.eq (xm.signed_val.add hd _ hbd) _
    (fun a => (x a).2.property.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) hbd
  have hl := hy.snd.signed_val.le (digits_limit yd) _ (fun a => (y a).2.property)
    (fun _ => (limit_small _).trans (Nat.one_le_two_pow))
  exact (he.and (hc.imp hl)).mono (by diag_bound s)

theorem test {x : σ → CargoBlock s} {v : σ → Dir s → Cert s}
    (hp : s.pidCodec.Easy w S 1 p)
    (hx : (blockCodec _ (letterCodec s)).Easy w S 1 x)
    (hv : ∀ d, (certCodec s).Easy w S 1 (fun a => v a d)) :
    Test w S (s.B (10^1020)) (fun a => Check (p a) (x a) (v a)) := by
  have hy : (blockCodec _ (bundleCodec s)).Easy w S 1
      (fun a => bundle (v a none).1 (v a none).2.1) :=
    easy_pi_iff.mpr fun i =>
      (((hv none).fst.apply (Fin.last _)).apply i).prod ((hv none).snd.fst.apply i)
  have hstep (i) := test_step hp (hy.apply i) (((hv none).snd.snd.apply (Fin.last _)).apply i) i
  have hsort := (sortNet s).test (v := fun a d => (v a d).1)
    (sorter_quick hp (fun _ _ => test_letter_le)) hx (fun d => (hv d).fst)
  have hshift := (shiftNet s).test (v := fun a d => (v a d).2.2)
    (shift_quick hp (bundleCodec s)) hy (fun d => (hv d).snd.snd)
  exact (hsort.and (hshift.and (test_all_fin hstep))).mono (by
    unfold Net.testCost
    rw [pow_ch]
    diag_bound s [sort_depth s, sh_depth s, (fast_letter s w).len_le, (fast_bundle s w).len_le])

end Cargo

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
