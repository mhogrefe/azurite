/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/MixedTate/Obstruction/RelayFinal.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.MixedTate.Obstruction.RelaySpec
import Azurite.Theory.Schanuel.MixedTate.Obstruction.RelayStep
import Azurite.Theory.Schanuel.Tensor.Price.Basic

set_option linter.all false -- as in the upstream build

/-!
# Adaptive midpoint relay

Final ingredient for `Relay.Principle`, for P2 prop:obstruction.
Implements the price bisection in P2, tracking an ℓ¹ mass estimate
per row as well.
-/

namespace OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Relay

open Tensor

noncomputable section

namespace Single

variable {I A B : Type} [Fintype I]

/-! ## Serial composition of transfers -/

def serial (T : Gate I A) (U : Gate I B) : Gate I (A × B) :=
  fun ⟨⟨i, k⟩, ⟨a, b⟩, ⟨a', b'⟩⟩ =>
    ∑ j, T ((i, j), a, a') * U ((j, k), b, b')

theorem serial_expand {S : Type} [Fintype S] {T : S → Gate I A} {U : S → Bool → Gate I B}
    (hT : ∑ s, T s = idGate I A)
    (hU : ∀ s, ∑ e, U s e = idGate I B) :
    ∑ p : S × Bool, serial (T p.1) (U p.1 p.2) = idGate I (A × B) := by
  classical
  have step (s : S) :
      ∑ e, serial (T s) (U s e) = serial (T s) (idGate I B) := by
    rw [← hU s]
    funext ⟨⟨i, k⟩, ⟨a, b⟩, ⟨a', b'⟩⟩
    simp only [Finset.sum_apply, serial, Finset.mul_sum]
    exact Finset.sum_comm
  rw [Fintype.sum_prod_type]
  simp only [step]
  trans serial (idGate I A) (idGate I B)
  · rw [← hT]
    funext ⟨⟨i, k⟩, ⟨a, b⟩, ⟨a', b'⟩⟩
    simp only [Finset.sum_apply, serial, Finset.sum_mul]
    exact Finset.sum_comm
  funext ⟨⟨i, k⟩, ⟨a, b⟩, ⟨a', b'⟩⟩
  by_cases ha : a = a' <;> by_cases hb : b = b' <;>
    simp [serial, idGate, wire, ha, hb]

theorem mass_serial [Fintype A] [Fintype B] {T : Gate I A} {U : Gate I B} {r : ℝ}
    (hT : Mass T r) (hU : Mass U 1) :
    Mass (serial T U) (r * Fintype.card I) := by
  rintro i k ⟨a, b⟩
  simp only [serial, Int.cast_sum, Int.cast_mul]
  refine (Finset.sum_le_sum fun _ _ => norm_sum_le ..).trans ?_
  rw [Finset.sum_comm]
  trans ∑ _j : I, r
  · refine Finset.sum_le_sum fun j _ => ?_
    rw [Fintype.sum_prod_type]
    simp_rw [norm_mul, ← Finset.mul_sum]
    apply le_trans _ (hT i j a)
    exact Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right (norm_nonneg _) (hU j k b)
  · simp [mul_comm]

variable {u : Bool → Plane}

theorem price_serial [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    {T : Gate I A} {U : Gate I B} {x y z : Plane} {a b w : ℝ}
    (hT : Price T u x y a) (hU : Price U u y z b) (h : a + b ≤ w) :
    Price (serial T U) u x z w := by
  let M := ((Layout.wire x z I).prod (Layout.wire (u false) (u true) (A × B))).prod
    (Layout.atom y I)
  have hf : M.Local ((Layout.wire x y I).prod (Layout.wire (u false) (u true) A))
      (fun p => ((p.1.1.1, p.2), p.1.2.1.1, p.1.2.2.1)) :=
    fun _ _ _ e => ⟨⟨e.1.1.1, e.2⟩, fun h => by dsimp; exact congrArg Prod.fst (e.1.2.1 h),
      fun h => by dsimp; exact congrArg Prod.fst (e.1.2.2 h)⟩
  have hg : M.Local ((Layout.wire y z I).prod (Layout.wire (u false) (u true) B))
      (fun p => ((p.2, p.1.1.2), p.1.2.1.2, p.1.2.2.2)) :=
    fun _ _ _ e => ⟨⟨e.2, e.1.1.2⟩, fun h => by dsimp; exact congrArg Prod.snd (e.1.2.1 h),
      fun h => by dsimp; exact congrArg Prod.snd (e.1.2.2 h)⟩
  unfold Price at *
  refine (((hT.pull hf).mul (hU.pull hg)).contract.mono ?_).congr ?_
  · rw [bits_prod]; linarith only [h]
  · intro p; simp [serial]

/-- No excess charge for endpoint colocations, whatever the gate. -/
theorem same [Finite A] (T : Gate I A) (b : Bool) :
    Price T u (u b) (u b) 0 := by
  let L := (Layout.wire (u b) (u b) I).prod (Layout.wire (u false) (u true) A)
  cases b
  · have f : (L.prod (Layout.atom (u false) A)).At (u false)
        (fun p => (T (p.1.1, p.1.2.1, p.2) : ℂ)) := by
      intro x y e; dsimp
      have he : x.1.1 = y.1.1 := Prod.ext (e.1.1.1 rfl) (e.1.1.2 rfl)
      rw [he, e.1.2.1 rfl, e.2 rfl]
    have g : L.At (u true) (fun p => p.2.2) := fun _ _ e => e.2.2 rfl
    exact (f.tp.send g).mono (by rw [dist_comm, Gap, zero_add, add_zero])
  · have f : (L.prod (Layout.atom (u true) A)).At (u true)
        (fun p => (T (p.1.1, p.2, p.1.2.2) : ℂ)) := by
      intro x y e; dsimp
      have he : x.1.1 = y.1.1 := Prod.ext (e.1.1.1 rfl) (e.1.1.2 rfl)
      rw [he, e.1.2.2 rfl, e.2 rfl]
    have g : L.At (u false) (fun p => p.2.1) := fun _ _ e => e.2.1 rfl
    exact (f.tp.send g).mono (by rw [Gap, zero_add, add_zero])

/-! ## Price bisection

If we can transfer in either direction at a price interval, splitting
bisects that interval. Both sub-branches can keep the old bounds;
each gets a better bound in one direction, via the corresponding
factorization cut. With each such improvement all earlier work can
be priced at same-site positions, so even padding losses do not
accumulate.
-/

def Span (T : Gate I A) (c r : ℝ) : Prop :=
  ∀ (u : Bool → Plane) (b : Bool),
    Price T u (u b) (u (!b)) (Gap u * (signed b c + r + 1))

theorem across (u : Bool → Plane) (e : Bool) :
    dist (u e) (u (!e)) = Gap u := by
  cases e
  · rfl
  · exact dist_comm ..

section Prices
variable [Finite A] [Fintype B] [Nonempty A] [Nonempty B] {T : Gate I A} {c r : ℝ}

theorem bisect (h : Span T c r) (S : Split I B c) (e : Bool) :
    Span (serial T (S.T e)) (c - signed e (r / 2)) (r / 2) := by
  intro u b
  by_cases he : e = b
  · subst b
    refine price_serial (same T e)
      (S.price e u (u (!e)) (by rw [across, dist_self, add_zero])) ?_
    rw [across]
    cases e <;> dsimp [signed] <;> apply le_of_eq <;> ring
  · refine price_serial (h u b) (same _ (!b)) ?_
    have : e = (!b) := by cases e <;> cases b <;> (first | rfl | contradiction)
    rw [this]
    cases b <;> dsimp [signed, Bool.not] <;> apply le_of_eq <;> ring

/-- For the last split, move the output to a midpoint. -/
theorem bisect_last (h : Span T c r) (S : Split I B c) (e : Bool)
    (u : Bool → Plane) (y : Plane) (hy : ∀ b, dist (u b) y = Gap u / 2) :
    ∃ w : Bool → ℝ, w false + w true = Gap u * (r + 2) ∧
      ∀ b, Price (serial T (S.T e)) u (u b) y (w b) := by
  refine ⟨fun b => (if e = b then 0 else Gap u * (signed b c + r + 1)) +
    dist (u e) y * (signed e c + 1), ?_, fun b => ?_⟩
  · cases e <;> simp [signed, hy] <;> ring
  · dsimp only
    refine price_serial ?_ (S.price e u y (by rw [hy, hy]; ring)) le_rfl
    split
    next he =>
      subst b
      exact same T e
    next he =>
      have : e = (!b) := by cases e <;> cases b <;> (first | rfl | contradiction)
      rw [this]
      exact h u b

end Prices

/-! ## Iterating -/

structure Bundle (I : Type) [Fintype I] (t : ℕ) where
  C : Type
  [finC : Fintype C]
  [addC : AddCommGroup C]
  binary : ∀ x : C, x + x = 0
  J : Type
  [fin : Fintype J]
  [ne : Nonempty J]
  size : bits J = t
  T : J → Gate I C
  sum : ∑ j, T j = idGate I C
  mass : ∀ j, Mass (T j) ((Fintype.card I : ℝ) ^ t)

attribute [instance] Bundle.finC Bundle.addC Bundle.fin Bundle.ne

def base (I : Type) [Fintype I] : Bundle I 0 where
  C := Unit
  binary _ := rfl
  J := Unit
  size := by rw [bits_subsingleton, Nat.cast_zero]
  T _ := idGate I _
  sum := by simp
  mass _ := by
    intro i j _
    simp [idGate, wire]
    split <;> simp

variable {t p : ℕ}

def Bundle.step (d : Bundle I t) [Fintype B] [AddCommGroup B]
    (bin : ∀ b : B, b + b = 0) {c : d.J → ℝ}
    (S : ∀ j, Split I B (c j)) : Bundle I (t + 1) where
  C := d.C × B
  binary x := Prod.ext (d.binary _) (bin _)
  J := d.J × Bool
  size := by rw [bits_prod, d.size, bits_bool, Nat.cast_add, Nat.cast_one]
  T q := serial (d.T q.1) ((S q.1).T q.2)
  sum := (serial_expand d.sum fun j => (S j).sum :)
  mass q := by
    rw [pow_succ]
    exact mass_serial (d.mass _) ((S q.1).mass _)

def radius (p t : ℕ) := (p : ℝ) / 2 ^ t

theorem width (p t : ℕ) : 0 ≤ radius p t := by unfold radius; positivity

theorem middle (hp : Fintype.card I = 2 ^ p) (t : ℕ) :
    ∃ (d : Bundle I t) (c : d.J → ℝ), ∀ j,
      |c j| + radius p t ≤ p ∧ Span (d.T j) (c j) (radius p t) := by
  induction t with
  | zero =>
      refine ⟨base I, fun _ => 0, fun j => ⟨by simp [radius],
        show Span (idGate I Unit) 0 (radius p 0) from fun u b => ?_⟩⟩
      refine (((tp_wire (u b) (u (!b)) I).tmul
        (tp_wire (u false) (u true) Unit)).mono ?_).congr fun x => by simp [idGate, wire]
      cases b <;> norm_num [across, bits_eq, hp, Real.logb_pow, radius, signed, Gap,
        dist_comm (u true)] <;> linarith [dist_nonneg (x := u false) (y := u true)]
  | succ t ih =>
      obtain ⟨d, c, h⟩ := ih
      obtain ⟨B, _, _, bin, avail⟩ := exists_split I p hp
      let S (j) := (avail (c j) (by linarith only [(h j).1, width p t])).some
      refine ⟨d.step bin S, fun q => c q.1 - signed q.2 (radius p t / 2), fun ⟨j, e⟩ => ?_⟩
      have hr : radius p (t + 1) = radius p t / 2 := by simp [radius, pow_succ, div_div]
      refine ⟨?_, hr ▸ bisect (h j).2 (S j) e⟩
      have absE : |signed e (radius p t / 2)| = radius p t / 2 := by
        cases e <;> simp [signed, abs_of_nonneg (div_nonneg (width p t) zero_le_two)]
      linarith only [(h j).1, abs_sub (c j) (signed e (radius p t / 2)), absE, hr]

/-- Mean excess price loss is bounded per distance once 2 ^ t ≥ p; depth
(i.e., log split count) can be taken logarithmic in 2 + p. -/
theorem last (hp : Fintype.card I = 2 ^ p) (t : ℕ) :
    ∃ d : Bundle I (t + 1), ∀ j (u : Bool → Plane) (y : Plane),
      (∀ b, dist (u b) y = Gap u / 2) →
      ∃ w : Bool → ℝ, w false + w true = Gap u * (radius p t + 2) ∧
        ∀ b, Price (d.T j) u (u b) y (w b) := by
  obtain ⟨d, c, h⟩ := middle hp t
  obtain ⟨B, _, _, bin, avail⟩ := exists_split I p hp
  let S (j) := (avail (c j) (by linarith only [(h j).1, width p t])).some
  exact ⟨d.step bin S, fun ⟨j, e⟩ => bisect_last (h j).2 (S j) e⟩

end Single

open Single

public theorem assemblyStep : Principle := by
  intro U hu I _ hI
  let t := Nat.clog 2 (U ^ 30)
  have short : (t : ℝ) ≤ U * 30 := mod_cast (Nat.clog_le_iff_le_pow (by decide)).mpr
    ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le 30).trans_eq (pow_mul 2 U 30).symm)
  have rooms : 2 + 2 * ((t : ℝ) + 1) ≤ (U : ℝ) ^ 2 := by nlinarith only [short, hu]
  refine (last hI t).elim fun d hd ↦ ⟨⟨d.C, d.J,
    d.size.trans_le (by linarith only [rooms, (Nat.cast_succ (R := ℝ) t).le]), d.T, d.sum,
    fun j u y hy diam ↦ (hd j u y hy).elim fun w e ↦ ⟨fun b => Gap u * bits d.C + w b, ?_, e.2⟩⟩⟩
  · rw [← Gap] at diam ⊢
    nlinarith only [e.1, hu, diam, mul_le_mul_of_nonneg_left (show radius (U ^ 30) t ≤ 1 from
      (div_le_one (by positivity)).mpr (mod_cast Nat.le_pow_clog (by decide) _))
      (show 0 ≤ Gap u from dist_nonneg)]

end
end OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Relay
