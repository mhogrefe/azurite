/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Amplification.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.TensorPrice.Menu
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Monoid.TypeTags
public import Azurite.Theory.Schanuel.Schanuel.TensorHeight.Powers
public import Azurite.Theory.Schanuel.Schanuel.TensorPrice.Duality
public import Azurite.Theory.Schanuel.Schanuel.TensorHeight.Defect
public import Azurite.Theory.Schanuel.Schanuel.Cube.Basic

set_option linter.all false -- as in the upstream build

section

/-!
# Boundary coupons

We allow all three resources to be menus.
A penalty is obtained by a difference of pay functions,
zero at a reference price but arbitrarily high away from it
(on a normalized cross section outside a neighborhood).
Contrast also `Tensor/Flat/Compact` on probes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open TensorPrice
open Filter Topology

variable {K S : Type} [Field K]

private lemma separate_of_lt {p q : Price K S} (base : Menu K S)
    (same : p.pay base = q.pay base) (pos : 0 < p.pay base)
    (x : Menu K S) (lt : p.pay x < q.pay x) :
    ∃ y z : Menu K S, p.pay y < p.pay z ∧ q.pay z < q.pay y := by
  obtain ⟨r, hr, lr⟩ := exists_rat_btwn
    ((div_lt_div_iff_of_pos_right pos).mpr lt)
  let a : ℚ≥0 := ⟨r, by
    exact_mod_cast (div_nonneg (p.pay_nonneg _) pos.le).trans hr.le⟩
  have ad : (0:ℝ) < a.den := by exact_mod_cast a.den_pos
  rw [show (r:ℝ) = (a:ℝ) by simp [a], NNRat.cast_def] at hr lr
  rw [div_lt_div_iff₀ pos ad] at hr
  rw [div_lt_div_iff₀ ad pos] at lr
  refine ⟨x^a.den, base^a.num, ?_, ?_⟩
  · rwa [p.pay_pow, p.pay_pow, mul_comm]
  · rwa [q.pay_pow, q.pay_pow, ← same, mul_comm _ (q.pay x)]

private lemma separate {p q : Price K S} (base : Menu K S)
    (same : p.pay base = q.pay base) (pos : 0 < p.pay base)
    (ne : p ≠ q) :
    ∃ y z : Menu K S, p.pay y < p.pay z ∧ q.pay z < q.pay y := by
  obtain ⟨x, hx⟩ := not_forall.mp (mt Price.ext_pay ne)
  rcases lt_or_gt_of_ne hx with lt|gt
  · exact separate_of_lt base same pos x lt
  obtain ⟨y, z, h, g⟩ := separate_of_lt base same.symm (pos.trans_eq same) x gt
  exact ⟨z, y, g, h⟩

theorem penalty (p : Price K S) (base : Menu K S) (pos : 0 < p.pay base)
    {R : Set (Price K S)} (compact : IsCompact R)
    (norm : ∀ q ∈ R, q.pay base = p.pay base)
    (away : p ∉ R)
    {f : Price K S → ℝ} (cont : Continuous f) :
    ∃ x y : Menu K S, p.pay x = p.pay y ∧ (∀ q : Price K S, q.pay x ≤ q.pay y) ∧
      ∀ q ∈ R, f q ≤ q.pay y - q.pay x := by
  refine compact.induction_on (p:=fun s =>
    ∃ x y : Menu K S, p.pay x = p.pay y ∧ (∀ q : Price K S, q.pay x ≤ q.pay y) ∧
      ∀ q ∈ s, f q ≤ q.pay y - q.pay x) ?_ ?_ ?_ ?_
  · exact ⟨1, 1, rfl, fun _ => le_rfl, by simp⟩
  · rintro s t le ⟨x,y,h,g,k⟩
    exact ⟨x,y,h,g, fun _ hq => k _ (le hq)⟩
  · rintro s t ⟨x,y,h,g,k⟩ ⟨x',y',h',g',k'⟩
    refine ⟨x*x', y*y', by simp [h,h'], fun q => ?_, fun q hq => ?_⟩
    · rw [q.pay_mul, q.pay_mul]
      exact add_le_add (g _) (g' _)
    · rw [q.pay_mul, q.pay_mul]
      rcases hq with hq | hq
      · linarith only [k _ hq, g' q]
      · linarith only [k' _ hq, g q]
  · intro q hq
    obtain ⟨y,x,h,g⟩ := separate base (norm q hq).symm pos (by rintro rfl; contradiction)
    obtain ⟨n, hn⟩ := exists_nat_gt (f q / (q.pay y - q.pay x))
    rw [div_lt_iff₀ (by exact sub_pos.mpr g), mul_sub] at hn
    let z := x^n ⊔ y^n
    have loc : f q < q.pay z - q.pay (x^n) := by
      simp only [z, q.pay_sup, q.pay_pow]
      exact hn.trans_le (sub_le_sub (le_max_right ..) le_rfl)
    refine ⟨{q | f q < q.pay z - q.pay (x^n)}, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt cont ((Price.pay_continuous z).sub
          (Price.pay_continuous (x^n)))).mem_nhds loc),
      x^n, z, ?_, fun q => q.pay_mono le_sup_left, fun _ e => le_of_lt e⟩
    simp only [z, p.pay_sup, p.pay_pow]
    exact (max_eq_left (mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg n))).symm

variable [Finite S]

private def ruler : Menu K S :=
  Menu.single (Raw.label K id (Fin 2)).obj (Raw.label_ne _ _ _)

private lemma ruler_pay (p : Price K S) : p.pay ruler = p.width id :=
  p.pay_single _

private lemma width_cont : Continuous (fun p : Price K S => p.width id) :=
  Price.continuous_eval _

/-- Inner/outer alternative on a boundary price, in terms of
three menu resources (demand, credit, yield). -/
def BoundaryBound (U : Set (Price K S)) (γ R : ℝ) (D C Y : Menu K S) (q : Price K S) : Prop :=
  (∃ (t : ℝ) (ht : 0 < t), q.scale t ht.le ∈ U ∧
    t * q.pay D ≤ t * q.pay C + (γ - 1) ∧
    t * q.pay C + (γ - 10) ≤ t * q.pay Y)
    ∨ (q.pay D ≤ q.pay C ∧ q.pay C + R * q.width id ≤ q.pay Y)

namespace BoundaryBound

variable {p : Price K S} {U : Set (Price K S)} {γ R : ℝ} {D C Y : Menu K S}

lemma unscale {t : ℝ} (ht : 0 < t) (h : BoundaryBound U γ R D C Y (p.scale t ht.le)) :
    BoundaryBound U γ R D C Y p := by
  rcases h with ⟨u, hu, mem, d, y⟩ | ⟨d,y⟩
  · left
    have eq : p.scale (u*t) (mul_pos hu ht).le =
        (p.scale t ht.le).scale u hu.le := by
      ext
      simp [mul_assoc]
    refine ⟨u*t, mul_pos hu ht, by rwa [eq], ?_, ?_⟩
    · simpa only [Price.pay_scale, mul_assoc] using d
    · simpa only [Price.pay_scale, mul_assoc] using y
  · right
    simp only [Price.pay_scale, Price.width_scale] at d y
    refine ⟨(mul_le_mul_iff_right₀ ht).mp d, (mul_le_mul_iff_right₀ ht).mp ?_⟩
    rwa [mul_add, mul_left_comm t R]

variable [Laws]

lemma all {w : ℝ} (hw : 0 < w) (h : ∀ q : Price K S, q.width id = w → BoundaryBound U γ R D C Y q)
    (p : Price K S) : BoundaryBound U γ R D C Y p := by
  rcases (p.width_nonneg id).eq_or_lt with he | hp
  · have zero : p = 0 := by
      ext x
      rw [Price.zero_apply]
      apply le_antisymm _ (p.nonneg _)
      obtain ⟨r, rfl⟩ := x.exists_rep
      exact (Laws.cost p r id (by simp)).trans (by rw [← he, zero_mul])
    right
    rw [← he, zero]
    simp
  · exact unscale (div_pos hw hp)
      (h _ (by rw [Price.width_scale, div_mul_cancel₀ _ hp.ne']))

end BoundaryBound

private lemma compact_slice [Laws] (w : ℝ) :
    IsCompact {p : Price K S | p.width id = w} :=
  (Laws.compact (fun _ _ => w)).of_isClosed_subset
    (isClosed_eq width_cont continuous_const)
    (fun p hp a b => (Laws.d_width p id a b).trans (le_of_eq hp))

omit [Finite S] in
private lemma seed_coupon (p : Price K S) {γ : ℝ} (hg : 0 ≤ γ)
    {a b : S} (one : p.d a b = 1) :
    ∃ d c y : Menu K S, p.pay y < p.pay d ∧
      p.pay d < p.pay c + (γ - 1) ∧ p.pay c + (γ - 10) < p.pay y := by
  let A := Menu.single (Raw.edge K a b (Fin 2)).obj (Raw.edge_ne _ _ _ _)
  have anchor : p.pay A = 1 := (p.pay_single _).trans one
  refine ⟨A^(⌊γ⌋₊+1), A^4, A^⌊γ⌋₊, ?_⟩
  simp only [p.pay_pow, anchor, mul_one, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  exact ⟨lt_add_one _, by linarith only [Nat.floor_le hg],
    by linarith only [Nat.lt_floor_add_one γ]⟩

theorem coupons [Laws] (p : Price K S) {a b : S} (one : p.d a b = 1)
    {U : Set (Price K S)} (mem : U ∈ 𝓝 p)
    {γ : ℝ} (hg : 0 ≤ γ) (R : ℝ) :
    ∃ D C Y : Menu K S, p.pay Y < p.pay D ∧ ∀ q, BoundaryBound U γ R D C Y q := by
  have pos : 0 < p.width id := (zero_lt_one.trans_eq one.symm).trans_le (Laws.d_width p id a b)
  obtain ⟨d, c, y, gap, hd, hy⟩ := seed_coupon p hg one
  let near := U ∩ {q | q.pay d < q.pay c + (γ - 1) ∧ q.pay c + (γ - 10) < q.pay y}
  have pc := Price.pay_continuous (K := K) (S := S)
  obtain ⟨N, sub, opn, pin⟩ := mem_nhds_iff.mp (inter_mem mem <| Filter.Eventually.and
    ((isOpen_lt (pc d) ((pc c).add continuous_const)).mem_nhds hd)
    ((isOpen_lt ((pc c).add continuous_const) (pc y)).mem_nhds hy) : near ∈ 𝓝 p)
  have cont : Continuous (fun q : Price K S =>
      max (q.pay d - q.pay c) (q.pay c + R*q.width id - q.pay y)) :=
    ((pc d).sub (pc c)).max (((pc c).add (continuous_const.mul width_cont)).sub (pc y))
  obtain ⟨x, z, eq, mono, big⟩ := penalty p ruler (by rwa [ruler_pay])
    ((compact_slice (p.width id)).diff opn)
    (fun _ h => by rw [ruler_pay, ruler_pay]; exact h.1) (fun h => h.2 pin) cont
  refine ⟨d*x*x, c*x*z, y*z*z, ?_, BoundaryBound.all pos fun q norm => (em (q ∈ N)).elim
    (fun h => (sub h).elim fun mem ⟨low, high⟩ =>
      .inl ⟨1, zero_lt_one, by rwa [(Price.ext fun _ => by simp : q.scale 1 _ = q)], ?_, ?_⟩)
    fun h => .inr ((max_le_iff.mp (big q ⟨norm,h⟩)).imp (fun low => ?_) fun high => ?_)⟩
  all_goals simp only [Price.pay_mul, one_mul, eq]
  all_goals first | linarith [mono q] | linarith

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end

end

section

/-!
# Finite generation and grouping words into blocks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Multiplicative
variable {M : Type*} [CommMonoid M]

/-- Nonnegative-weight lines of a finitely generated inventory. -/
def cut (w : M →* Multiplicative ℤ) (P : Submonoid M) : Submonoid M where
  carrier := {x ∈ P | 0 ≤ toAdd (w x)}
  one_mem' := ⟨P.one_mem, by simp⟩
  mul_mem' := by
    rintro x y ⟨hx, h⟩ ⟨hy, k⟩
    exact ⟨P.mul_mem hx hy, by rw [map_mul, toAdd_mul]; exact add_nonneg h k⟩

/-- Gordan's lemma, here with a single inequality. -/
theorem fg_cut (w : M →* Multiplicative ℤ) {P : Submonoid M} (hP : P.FG) :
    (cut w P).FG := by
  obtain ⟨S, hS, hSfin⟩ := P.fg_iff.mp hP
  obtain ⟨s, rfl⟩ : ∃ s : Finset M, (s : Set M) = S := ⟨hSfin.toFinset, hSfin.coe_toFinset⟩
  subst hS
  -- Use multiplicity vectors on s plus a slot for leftover weight.
  let G := Multiplicative (Option s → ℕ)
  have : WellQuasiOrderedLE G := inferInstanceAs (WellQuasiOrderedLE (Option s → ℕ))
  let eval : G →* M :=
    { toFun := fun x => ∏ a : s, (a:M) ^ (toAdd x (some a))
      map_one' := by simp [G]
      map_mul' := by
        intro x y
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun _ _ => pow_add .. }
  let balance : G →* Multiplicative ℤ :=
    { toFun := fun x => ofAdd (toAdd x none)
      map_one' := rfl
      map_mul' := by
        intro x y
        exact congrArg ofAdd (Int.natCast_add ..) }
  suffices cut w (Submonoid.closure s) =
      Submonoid.map eval ((w.comp eval).eqLocusM balance) by
    rw [this]
    exact (Submonoid.fg_eqLocusM ..).map _
  ext x
  constructor
  · rintro ⟨hx, hw⟩
    obtain ⟨n, _, hn⟩ := Submonoid.mem_closure_finset.mp hx
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hw
    let v : G := ofAdd (fun i => i.elim a (fun j => n j))
    have eq : eval v = x := (s.prod_attach (fun i => i ^ n i)).trans hn
    refine ⟨v, ?_, eq⟩
    change w (eval v) = ofAdd (a:ℤ)
    rw [eq, ← ha]
    rfl
  · rintro ⟨v, hv, rfl⟩
    refine ⟨Submonoid.prod_mem _ fun a _ => pow_mem
      (Submonoid.subset_closure a.property) _, ?_⟩
    change w (eval v) = balance v at hv
    rw [hv]
    exact Int.natCast_nonneg _

variable {A : Type*}

/-- A scheme for extending evidence from letters to words, with two
parameters: available tokens (of type A), and a bit overhead.
The same tokens may be reused; the bit overhead adds. -/
structure Batch (P : M → Set A → ℝ → Prop) : Prop where
  mono {x s t b c} : P x s b → s ⊆ t → b ≤ c → P x t c
  one : P 1 ∅ 0
  mul {s x y b c} : P x s b → P y s c → P (x*y) s (b+c)

namespace Batch

variable {P : M → Set A → ℝ → Prop} (h : Batch P)
include h

theorem pow {x s b} (hx : P x s b) (n : ℕ) :
    P (x ^ n) s (n*b) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact h.mono h.one (Set.empty_subset s) le_rfl
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact h.mul ih hx

theorem allpowers {x : M} {s : Set A} {b : ℝ} {d : ℕ}
    (hx : P x s b) (hd : 0 < d) (hfree : P (x^d) s 0) :
    ∃ c : ℝ, ∀ n : ℕ, P (x^n) s c := by
  refine ⟨d * max 0 b, fun n => ?_⟩
  rw [← Nat.mod_add_div n d, pow_add, pow_mul]
  refine h.mono (h.mul (h.pow hx _) (h.pow hfree _)) Set.Subset.rfl ?_
  rw [mul_zero, add_zero]
  exact mul_le_mul_of_nonneg (Nat.cast_le.mpr (Nat.mod_lt n hd).le)
    (le_max_right _ _) (Nat.cast_nonneg _) (le_max_left _ _)

private theorem uniformly_finset
    (U : Finset M)
    (g : ∀ x ∈ U,
      ∃ (s : Set A) (_ : s.Finite) (b : ℝ), ∀ n : ℕ, P (x^n) s b) :
    ∃ (s : Set A) (_ : s.Finite) (b : ℝ),
      ∀ x ∈ Submonoid.closure (U : Set M), P x s b := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    simp only [Finset.coe_empty, Submonoid.closure_empty]
    refine ⟨∅, Set.finite_empty, 0, ?_⟩
    rintro _ rfl
    exact h.one
  | insert x s hx ih =>
    obtain ⟨u, hu, b, p⟩ := g x (Finset.mem_insert_self ..)
    obtain ⟨v, hv, c, q⟩ := ih fun y hy => g y (Finset.mem_insert_of_mem hy)
    refine ⟨u ∪ v, hu.union hv, b+c, fun a ha => ?_⟩
    obtain ⟨n, _, rfl⟩ := Submonoid.mem_closure_finset.mp ha
    rw [Finset.prod_insert hx]
    exact h.mul (h.mono (p _) Set.subset_union_left le_rfl)
      (h.mono (q _ (Submonoid.prod_mem _ fun y hy =>
        pow_mem (Submonoid.subset_closure hy) _)) Set.subset_union_right le_rfl)

/-- Given evidence for each generator and cost-free evidence for
some positive power of each generator, each with some finite stock
of tokens, get uniform overhead and stock for all words. -/
theorem uniformly {U : Set M} (hf : U.Finite)
    (single : ∀ x ∈ U, ∃ (s : Set A) (_ : s.Finite) (b : ℝ), P x s b)
    (large : ∀ x ∈ U, ∃ (s : Set A) (_ : s.Finite) (n : ℕ), 0 < n ∧ P (x^n) s 0) :
    ∃ (s : Set A) (_ : s.Finite) (b : ℝ), ∀ x ∈ Submonoid.closure U, P x s b := by
  rw [← hf.coe_toFinset]
  refine h.uniformly_finset _ fun x hx => ?_
  have hx' : x ∈ U := hf.mem_toFinset.mp hx
  obtain ⟨s, hs, b, p⟩ := single x hx'
  obtain ⟨t, ht, n, hn, q⟩ := large x hx'
  exact ⟨s ∪ t, hs.union ht,
    h.allpowers (h.mono p Set.subset_union_left le_rfl) hn
      (h.mono q Set.subset_union_right le_rfl)⟩

end Batch

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end

end

section

/-!
# Grouping words and restricting to nonnegative weights
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Classical
open Filter Multiplicative

abbrev GradedTensor (K S : Type) [Field K] :=
  (Multiplicative ℕ × Obj K S) × Multiplicative ℤ

variable {K S : Type} [Field K] {I : Type*}

abbrev issue (n : ℕ) (x : Obj K S) (j : ℤ) : GradedTensor K S :=
  ((ofAdd n, x), ofAdd j)

/-- Tokens meeting the price cut; only unit object at zero length. -/
def WeightedPrices.bank (P : WeightedPrices K S I) (b : I → ℝ) : Submonoid (GradedTensor K S) where
  carrier := {t | P.within (fun i => toAdd t.1.1 * b i) t.1.2 (toAdd t.2) ∧
    (toAdd t.1.1 = 0 → t.1.2 = 1)}
  one_mem' := by
    refine ⟨fun i => ?_, fun _ => rfl⟩
    change P.price i 1 + _ ≤ _
    simp
  mul_mem' := by
    rintro ⟨⟨n, x⟩, j⟩ ⟨⟨m, y⟩, k⟩ ⟨h, hx⟩ ⟨g, hy⟩
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, Int.cast_add, Nat.cast_add]
      linarith only [h i, g i, (P.price i).mul_le x y]
    · change toAdd (n*m) = 0 → x * y = 1
      rw [toAdd_mul]
      intro e
      rcases Nat.add_eq_zero_iff.mp e with ⟨a, b⟩
      exact (congrArg₂ (· * ·) (hx a) (hy b)).trans (one_mul _)

/-- Payouts from an inventory, at a given length. -/
def issues (M : Submonoid (GradedTensor K S)) (n : ℕ) : WeightTest K S :=
  fun x j => issue n x j ∈ M

variable [NumberField K]

private def reserve (P : WeightedPrices K S I) (b : I → ℝ)
    (s : Set (GradedTensor K S)) : Submonoid (GradedTensor K S) :=
  Submonoid.closure (s ∩ P.bank b)

private def Cashable (P : WeightedPrices K S I) (b : I → ℝ) (a δ : ℝ)
    (t : Multiplicative ℕ × Obj K S) (s : Set (GradedTensor K S)) (c : ℝ) : Prop :=
  let n := toAdd t.1
  HasSpanBound t.2 (n*a + (n*δ+c)) (n*δ+c) (issues (reserve P b s) n)

private lemma batch (P : WeightedPrices K S I) (b : I → ℝ) (a δ : ℝ) :
    Batch (Cashable P b a δ) where
  mono h hs le := by
    unfold Cashable at *
    exact h.mono (by gcongr) (by gcongr)
      (fun _ _ hx => Submonoid.closure_mono (Set.inter_subset_inter_left _ hs) hx)
  one := by
    simp only [Cashable, Prod.snd_one, Prod.fst_one, toAdd_one, Nat.cast_zero,
      zero_mul, add_zero]
    exact HasSpanBound.one (Submonoid.one_mem _)
  mul hx hy := by
    simp only [Cashable, Prod.snd_mul, Prod.fst_mul, toAdd_mul, Nat.cast_add,
      add_mul] at *
    rw [add_add_add_comm (_*δ), add_add_add_comm (_*a)]
    exact hx.mul hy (fun _ _ _ _ hr hs _ => Submonoid.mul_mem _ hr hs)

variable {P : WeightedPrices K S I} {b : I → ℝ} {a δ : ℝ}

private lemma cash {n : ℕ} {x : Obj K S} {e c : ℝ}
    (hn : 0 < n)
    (h : HasSpanBound x (n*a + e) e (P.within (fun i => n * b i)))
    (le : e ≤ n*δ + c) :
    ∃ s, s.Finite ∧ Cashable P b a δ (ofAdd n, x) s c := by
  have key : ∀ᶠ s : Finset (GradedTensor K S) in atTop,
      HasSpanBound x (n*a + e) e (issues (reserve P b s) n) := by
    apply h.finite_mono
    intro y j _ hy
    filter_upwards [eventually_finset_mem_atTop (issue n y j)] with s hs
    exact Submonoid.subset_closure ⟨hs, hy, fun z => (hn.ne' z).elim⟩
  obtain ⟨s, hs⟩ := key.exists
  exact ⟨s, s.finite_toSet, hs.mono (add_le_add_right le _) le (fun _ _ => id)⟩

/-- Uniform inventory funding words at the stated liquidity, up to
a per-unit charge δ and a constant charge. -/
theorem stock [Finite S] {A : Alpha K S} (hf : A.Finite)
    (hb : ∀ n x, (n,x) ∈ A → PowerBound P x (n*a) (fun i => n * b i))
    (hd : 0 < δ) :
    ∃ M : Submonoid (GradedTensor K S), M.FG ∧ M ≤ P.bank b ∧
      ∃ c : ℝ, ∀ n, ∀ x ∈ Words A n,
        HasSpanBound x (n*a + (n*δ+c)) (n*δ+c) (issues M n) := by
  refine (fun H => ?_) ((batch P b a δ).uniformly
    (Alpha.generators_finite hf) ?_ ?_)
  · obtain ⟨s, fs, c, g⟩ := H
    refine ⟨reserve P b s, ?_,
      Submonoid.closure_le.mpr Set.inter_subset_right,
      c, fun n x hx => g (ofAdd n, x) (words_iff.mp hx)⟩
    exact (reserve P b s).fg_iff.mpr ⟨_, rfl, fs.inter_of_left (P.bank b)⟩
  · rintro _ ⟨⟨n,x⟩, ⟨hx, hn⟩, rfl⟩
    obtain ⟨c, h⟩ := (hb n x hx).liquid
    obtain ⟨s, fs, g⟩ := cash (δ:=δ) (c:=c) hn h
      (le_add_of_nonneg_left (by positivity))
    exact ⟨s, fs, c, g⟩
  · rintro _ ⟨⟨n,x⟩, ⟨hx, hn⟩, rfl⟩
    change 0 < n at hn
    obtain ⟨m, hm, h⟩ := (hb n x hx).liquid_pow
      (by positivity : (0:ℝ) < n*δ)
    simp only [← mul_assoc (m:ℝ), ← Nat.cast_mul] at h
    obtain ⟨s, fs, g⟩ := cash (δ:=δ) (c:=0) (Nat.mul_pos hm hn) h
      (by rw [Nat.cast_mul, add_zero]; exact le_of_eq (by ring))
    refine ⟨s, fs, m, hm, ?_⟩
    have eq : (ofAdd n, x)^m = (ofAdd (m*n), x^m) :=
      Prod.ext (ofAdd_nsmul m n).symm rfl
    rw [eq]
    exact g

omit [NumberField K] in
/-- Nonnegative-weight payouts from the stock have a uniform finite
alphabet at the target prices. -/
theorem withdraw {M : Submonoid (GradedTensor K S)}
    (fg : M.FG) (ok : M ≤ P.bank b) :
    ∃ B : Alpha K S, B.Finite ∧
      (∀ n x, (n,x) ∈ B → ∀ i, P.price i x ≤ n * b i) ∧
      ∀ n x j, issues M n x j → 0 ≤ j → x ∈ Words B n := by
  let w : GradedTensor K S →* _ := MonoidHom.snd _ _
  obtain ⟨s, hs, sfin⟩ := (cut w M).fg_iff.mp (fg_cut w fg)
  let B : Alpha K S := (fun t : GradedTensor K S => (toAdd t.1.1, t.1.2)) '' s
  have good (t) (ht : t ∈ s) :
      t ∈ P.bank b ∧ 0 ≤ toAdd t.2 := by
    have h : t ∈ cut w M := by rw [← hs]; exact Submonoid.subset_closure ht
    exact ⟨ok h.1, h.2⟩
  refine ⟨B, sfin.image _, ?_, ?_⟩
  · rintro n x ⟨t, ht, e⟩ i
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨⟨h, _⟩, pos⟩ := good t ht
    refine le_trans ?_ (h i)
    exact le_add_of_nonneg_right (mul_nonneg (P.nonneg _) (by exact_mod_cast pos))
  · have all (t) (ht : t ∈ cut w M) : t.1.2 ∈ Words B (toAdd t.1.1) := by
      rw [← hs] at ht
      induction ht using Submonoid.closure_induction with
      | mem t ht =>
        rcases Nat.eq_zero_or_pos (toAdd t.1.1) with hz | hp
        · rw [(good t ht).1.2 hz, hz]; exact word_one
        · exact word_single ⟨t, ht, rfl⟩ hp
      | one => exact word_one
      | mul _ _ _ _ h k => exact word_mul h k
    exact fun n x j h hj => all (issue n x j) ⟨h,hj⟩

/-- Cash a funded ticket using a single finite alphabet (uniform as
power varies), with small overhead rate. -/
theorem redeem [Finite S] {A : Alpha K S} (hf : A.Finite)
    (hb : ∀ n x, (n,x) ∈ A → PowerBound P x (n*a) (fun i => n * b i))
    (r : Raw K S) {c ε : ℝ} (hc : 0 < c) (he : 0 < ε)
    (room : a + ε/2 + c + 2 * bits r.X ≤ 0) :
    ∃ B : Alpha K S, B.Finite ∧
      (∀ n x, (n,x) ∈ B → ∀ i, P.price i x ≤ n * b i) ∧
      ∀ᶠ n in atTop,
        DualBound (Words A n) (c*n) (ε/2*n) (r.obj ^ n) →
        DualBound (Words B n) (c*n) (ε*n) (r.obj ^ n) := by
  have hd : 0 < ε/8 := by positivity
  obtain ⟨M, fg, ok, d, stock⟩ := stock hf hb hd
  obtain ⟨B, fb, cheap, bank⟩ := withdraw fg ok
  refine ⟨B, fb, cheap, ?_⟩
  have large (x : ℝ) : ∀ᶠ n : ℕ in atTop, x < n*(ε/8) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hd).eventually (eventually_gt_atTop _)
  filter_upwards [large (-d), large (d + bits (LocalIndex K))] with n h1 h2
  let := Fintype.ofFinite r.X
  rw [← r.power_obj]
  intro t
  apply Tests.ticket (L := r.lay.pow n) (t := tpow r.val n)
  rw [show ε*n = ε/2*n + ε/2*n by ring]
  refine (t _ _ _ rfl).trans (fun w hw => ?_)
  have g := stock n _ hw (r.lay.pow n) w rfl
  refine (g.exit (by linarith only [h1])
    (mul_nonneg hc.le (Nat.cast_nonneg n)) ?_
    (fun y j hy _ hj => bank n y j hy hj)).mono
    Set.Subset.rfl le_rfl ?_
  · rw [bits_fun, Nat.card_fin]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) room,
      h2, bits_nonneg (LocalIndex K)]
  · linarith only [h2, bits_nonneg (LocalIndex K)]

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end

end

section

/-!
# Uniform bounds for powers of a family of tensors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Classical

variable {K S T : Type} [Field K] [NumberField K] {I : Type*}

open Filter
open scoped Pointwise

/-- Bonds uniformly across a menu. -/
def UniformBound (P : WeightedPrices K S I) (U : Set (Obj K S)) (a : ℝ) (b : I → ℝ) : Prop :=
  ∀ x ∈ U, PowerBound P x a b

namespace UniformBound

variable {P : WeightedPrices K S I} {U V : Set (Obj K S)}
variable {a a' : ℝ} {b b' : I → ℝ}

lemma singleton {x : Obj K S} (h : PowerBound P x a b) : UniformBound P {x} a b := by
  rintro _ rfl
  exact h

lemma mono (h : UniformBound P U a b) (ha : a ≤ a') (hb : ∀ i, b i ≤ b' i) :
    UniformBound P U a' b' :=
  fun _ hx => (h _ hx).mono ha hb

lemma mul (h : UniformBound P U a b) (k : UniformBound P V a' b') :
    UniformBound P (U*V) (a+a') (fun i => b i + b' i) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact (h _ hx).mul (k _ hy)

lemma pow (h : UniformBound P U a b) (n : ℕ) :
    UniformBound P (U^n) (n*a) (fun i => n * b i) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact singleton PowerBound.one
  | succ n ih =>
    simp only [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

private lemma pad {x : Obj K S} {J : ℕ}
    (hj : 0 < J) (h : UniformBound P U (J*a) (fun i => J * b i))
    (buy : AsymptoticSpan (x^J) U) (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ A : Alpha K S, A.Finite ∧
      (∀ n y, (n,y) ∈ A → PowerBound P y (n*a) (fun i => n * b i)) ∧
      ∀ᶠ n in atTop,
        DualBound (Words A (J*n)) (c*(J*n : ℕ)) (ε*(J*n : ℕ)) (x^(J*n)) := by
  obtain ⟨B, fb, hb, yes⟩ := buy (c*J) (ε*J) (by positivity)
  refine ⟨TensorPrice.pad J B, fb.image _, ?_, yes.mono ?_⟩
  · rintro n y ⟨⟨m,z⟩, hz, e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨w, hw, rel⟩ := hb hz
    simp only [Nat.mul_comm J, Nat.cast_mul, mul_assoc]
    exact (h.pow m w hw).res rel
  · intro n t
    rw [pow_mul, Nat.cast_mul, ← mul_assoc, ← mul_assoc ε]
    exact t.mono (words_pad hj) le_rfl le_rfl

end UniformBound

/-- ThermalSystem principle. It suffices to finance a purchase with
sufficiently negative mass per unit. In that financing we may
add hidden sites and choose extensions and slopes.

We ask that all powers of the requested menu be finite; this is
automatic if the menu is finite. -/
theorem engine [Laws] [Finite S] [Nonempty S]
    (x : Obj K S) (V : Set (Obj K S)) (b : Price K S → ℝ)
    (live : Live V) (finite : ∀ n : ℕ, (V^n).Finite)
    (budget : ∀ i, ∃ y ∈ V, b i ≤ i y)
    (finance : ∀ a : ℝ,
      ∃ (J : ℕ) (_ : 0 < J),
      ∃ (T : Type) (_ : Finite T) (f : S → T) (_ : Function.Injective f),
      ∃ (P : WeightedPrices K T (Price K S)) (_ : ∀ i, (P.price i).pull f = i),
      ∃ (U : Set (Obj K T)), UniformBound P U (J*a) (fun i => J * b i) ∧
        AsymptoticSpan ((Obj.map f x)^J) U) :
    AsymptoticSpan x V := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  apply Laws.splice _ _ live
  intro c hc ε he
  let a := -(ε/2 + c + 2 * bits r.X)
  obtain ⟨J, hj, T, _, f, hf, P, ext, U, fund, buy⟩ := finance a
  obtain ⟨g, hg⟩ := hf.hasLeftInverse
  obtain ⟨A, fa, hb, tickets⟩ := UniformBound.pad hj fund buy c (half_pos he)
  have room : a + ε/2 + c + 2 * bits r.X ≤ 0 := by unfold a; linarith only
  obtain ⟨B, fb, cheap, upgrade⟩ := redeem fa hb (r.map f) hc he room
  refine ⟨J, hj, B.pre f, Alpha.finite_pre fb hg, fun m y hy _ => ?_, ?_⟩
  · refine buy_of_prices _ _ (finite m) (live.pow m) (fun i => ?_)
    obtain ⟨z, hz, low⟩ := budget i
    have hi : i y ≤ m * b i :=
      (congrArg (fun q : Price K S => q y) (ext i)).symm.trans_le
        (cheap m (Obj.map f y) hy i)
    exact ⟨z^m, Set.pow_mem_pow hz, hi.trans (by rw [i.pow]; gcongr)⟩
  · have tend : Tendsto (J * ·) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hj) tendsto_id
    filter_upwards [tickets, tend.eventually upgrade] with n t u
    apply DualBound.word_unmap hg
    rw [map_pow]
    exact u t

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end

end

section

/-!
# Asymptotic order from price comparisons after arbitrary site maps
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Pointwise Classical

variable {K S : Type} [Field K] [NumberField K]

/-- Finance a lower target via an upper budget at arbitrarily
negative mass, via an extended menu. -/
def PriceComparison (lo hi : Price K S → ℝ) : Prop :=
  ∀ a : ℝ,
    ∃ (J : ℕ) (_ : 0 < J),
    ∃ (T : Type) (_ : Finite T) (i : S → T) (_ : Function.Injective i),
    ∃ (P : WeightedPrices K T (Price K S)) (_ : ∀ p, (P.price p).pull i = p),
    ∃ U : Menu K T, UniformBound P U (J*a) (fun p => J * hi p) ∧
      ∀ q : Price K T, J * lo (q.pull i) ≤ q.pay U

def Finance (D Y : Menu K S) : Prop :=
  PriceComparison (fun p => p.pay D) (fun p => p.pay Y)

universe u

/-- Crude finance of a menu, with no discount. -/
theorem crude (d : Menu K S) :
    ∃ a, ∀ {T} {I : Type u} (P : WeightedPrices K T I) (i : S → T),
      UniformBound P (Menu.map i d) a (fun p => ((P.price p).pull i).pay d) := by
  choose mass h using fun x : d => PowerBound.crude.{u} x.val
  obtain ⟨y, hy⟩ := Finite.exists_max mass
  refine ⟨mass y, fun P i => ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (h ⟨x,hx⟩ P i).mono (hy _) (fun p => ((P.price p).pull i).le_pay hx)

namespace Finance

variable {D Y : Menu K S}

lemma pow (h : Finance D Y) {n : ℕ} (hn : 0 < n) :
    Finance (D^n) (Y^n) := by
  intro a
  obtain ⟨J, hj, T, ft, i, hi, P, ext, U, fund, low⟩ := h (a/n)
  refine ⟨J, hj, T, ft, i, hi, P, ext, U^n, (fund.pow n).mono ?_ ?_, fun q => ?_⟩
  · rw [mul_left_comm, mul_div_cancel₀ _ (by positivity)]
  · intro p
    dsimp only
    rw [mul_left_comm, p.pay_pow]
  · dsimp only
    rw [Price.pay_pow, q.pay_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (low q) (Nat.cast_nonneg _)

lemma credit (s : Menu K S)
    (h : PriceComparison (fun p => p.pay D - p.pay s) (fun p => p.pay Y - p.pay s)) :
    Finance D Y := by
  obtain ⟨b, crude⟩ := crude.{1} s
  intro a
  obtain ⟨J, hj, T, ft, i, hi, P, ext, U, fund, low⟩ := h (a-b)
  refine ⟨J, hj, T, ft, i, hi, P, ext, (Menu.map i s)^J * U,
    (((crude P i).pow J).mul fund).mono (by linarith only) ?_, fun q => ?_⟩
  · intro p
    rw [ext]
    linarith only
  · rw [q.pay_mul, q.pay_pow, ← q.pay_pull]
    linarith only [low q]

lemma spectator (h : Finance D Y) (s : Menu K S) :
    Finance (s*D) (s*Y) := by
  apply credit s
  simpa only [Finance, Price.pay_mul, add_sub_cancel_left] using h

variable [Laws]

lemma buy [Finite S] [Nonempty S] (h : Finance D Y)
    {x z : Obj K S} (hx : x ∈ D) (rel : x.Res z) :
    AsymptoticSpan z Y := by
  apply engine z Y (fun p => p.pay Y) Y.live (Menu.finite_pow Y.finite)
  · intro p
    obtain ⟨y, hy, _, eq⟩ := p.pay_achieve Y
    exact ⟨y, hy, eq.le⟩
  · intro a
    obtain ⟨J, hj, T, ft, i, hi, P, ext, U, fund, low⟩ := h a
    have : Nonempty T := Nonempty.map i inferInstance
    refine ⟨J, hj, T, ft, i, hi, P, ext, U, fund,
      buy_of_prices _ _ U.finite U.live (fun q => ?_)⟩
    obtain ⟨y, hy, _, eq⟩ := q.pay_achieve U
    refine ⟨y, hy, le_trans ?_ ((low q).trans eq.le)⟩
    rw [q.pow, ← q.pull_apply]
    exact mul_le_mul_of_nonneg_left (((q.pull i).res rel).trans
      ((q.pull i).le_pay hx)) (Nat.cast_nonneg _)

lemma tx (h : ∀ {T} [Finite T] [Nonempty T] (f : S → T),
    Finance (Menu.map f D) (Menu.map f Y)) :
    AsymptoticOrder (D : Set (Obj K S)) Y := by
  intro T ft nt f m x hx s z rel
  rcases Nat.eq_zero_or_pos m with rfl | pos
  · rw [pow_zero] at hx ⊢
    exact AsymptoticSpan.res ⟨_, Set.mul_mem_mul (Set.mem_singleton _) hx, rel⟩
  by_cases hz : z = 0
  · rw [hz]
    exact AsymptoticSpan.zero _
  have hs := left_ne_zero_of_mul (rel.ne hz)
  exact (((h f).pow pos).spectator (Menu.single s hs)).buy
    (Menu.mul_mem (Menu.mem_single hs |>.mpr rfl) hx) rel

end Finance

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end

end

/-!
# No tile discount

The square estimates, the boundary coupons, and transaction
finance give a short-selling contradiction if there's a discount.
This proves the height obstruction on all finite sets of sites.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice Cube
open scoped Classical

variable {K S B : Type} [Field K]

private lemma bond_sparse [NumberField K] (r : Raw K S)
    (ind : ∀ x, r.val x = 0 ∨ r.val x = 1) {n : ℕ}
    (sp : (Function.support r.val).ncard ≤ 2 ^ n)
    {I : Type*} (P : WeightedPrices K S I) :
    PowerBound P r.obj n (fun i => P.price i r.obj) := by
  let := Fintype.ofFinite r.X
  have solid : IntegralEntries r.val := fun x => by
    rcases ind x with h | h <;> simp [h, isIntegral_zero, isIntegral_one]
  refine PowerBound.of_fits (L:=r.lay) solid ?_
  rintro (_ | σ)
  · exact fun x => (DyadicBound.of_int (solid x)).mono (by positivity)
  rw [Set.ncard_eq_toFinset_card] at sp
  let s := (Function.support r.val).toFinite.toFinset
  calc
    ∑ x, ‖σ (r.val x)‖ ^ 2 = ∑ x ∈ s, ‖σ (r.val x)‖ ^ 2 :=
      (Finset.sum_subset (Finset.subset_univ s) fun x _ hx => by simp_all [s]).symm
    _ ≤ ∑ _x ∈ s, (1 : ℝ) := Finset.sum_le_sum fun x _ => by rcases ind x with h | h <;> simp [h]
    _ ≤ (2:ℝ) ^ (n:ℝ) := by simpa [Real.rpow_natCast, s] using (Nat.cast_le (α := ℝ)).2 sp
    _ ≤ _ := le_self_pow₀ (Real.one_le_rpow (by norm_num) (Nat.cast_nonneg _)) two_ne_zero

private def grid (d : Device K S B) (z : Obj K S) : Obj K (B ⊕ d.X) :=
  d.scaffold.obj * ∏ i, d.place i z

private lemma placed {d : Device K S B} {z : Obj K S} (hz : z ≠ 0) (i) :
    d.place i z ≠ 0 := by simpa [Device.place] using hz

private lemma grid_live (d : Device K S B) {z : Obj K S} (hz : z ≠ 0) :
    grid d z ≠ 0 :=
  mul_ne_zero d.live (Finset.prod_ne_zero_iff.mpr fun i _ => placed hz i)

private lemma grid_price (d : Device K S B) {z : Obj K S} (hz : z ≠ 0)
    (q : Price K (B ⊕ d.X)) :
    q (grid d z) = q d.scaffold.obj + ∑ i, q (d.place i z) := by
  have live := grid_live d hz
  unfold grid at *
  rw [q.mul d.live (right_ne_zero_of_mul live),
    q.prod _ _ (fun i _ => placed hz i)]

section Square
variable {H : Price K Plane} {w : Outline H} {s : S → Plane}
  {z : Obj K S} {L : Finset (Obj K S)} {d : Device K S w.B}
  {D C Y : Menu K w.B}

private lemma lower (h : Good w s z L d) (hz : z ≠ 0)
    (q : Price K (w.B ⊕ d.X))
    (off : BoundaryBound w.U (w.β + H.pull s z) w.C D C Y (q.pull Sum.inl)) :
    d.J * ((q.pull Sum.inl).pay D - (q.pull Sum.inl).pay C) ≤
      q (grid d z) := by
  rcases off with ⟨t, ht, mem, low, _⟩ | ⟨low, _⟩
  · have g := h.lower (q.scale t ht.le) mem
    rw [← grid_price d hz, q.scale_apply] at g
    apply (mul_le_mul_iff_right₀ ht).mp
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (by linarith only [low]) (Nat.cast_nonneg _)).trans g
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (sub_nonpos.mpr low)).trans (q.nonneg _)

private lemma rates {I : Type} [Fintype I] {N J : ℕ}
    (card : Fintype.card I = N*J) (npos : 0 < N)
    {t : ℝ} (ht : 0 < t)
    {e : I → ℝ} (he : (∑ i, e i) ≤ (N:ℝ)*J)
    (x : ℝ) :
    t * ∑ i, (t⁻¹ * (N:ℝ)⁻¹ * (x - 20) + 2 * (t⁻¹ * (N:ℝ)⁻¹ * e i)) ≤
      J * (x - 18) := by
  have np : (0:ℝ) < N := by positivity
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card,
    nsmul_eq_mul, Nat.cast_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  calc
    _ ≤ t * ((N:ℝ) * J * (t⁻¹ * (N:ℝ)⁻¹ * (x - 20)) +
        2 * (t⁻¹ * (N:ℝ)⁻¹ * (N*J))) := by gcongr
    _ = _ := by
      rw [show (N:ℝ) * J * (t⁻¹ * (N:ℝ)⁻¹ * (x - 20)) +
          2 * (t⁻¹ * (N:ℝ)⁻¹ * (N*J)) =
          t⁻¹ * ((N:ℝ) * (N:ℝ)⁻¹ * (J * (x - 18))) by ring,
        mul_inv_cancel₀ np.ne', one_mul, mul_inv_cancel_left₀ ht.ne']

/-- Upper estimate / budget of an extending price.
Its pullback is tested on scaffold and placements.
The scale and error here are already in the units needed
for the tile discount lemma. -/
private lemma upper (h : Good w s z L d)
    [Finite B] (f : w.B → B) (p : Price K B)
    (off : BoundaryBound w.U (w.β + H.pull s z) w.C D C Y (p.pull f)) :
    ∃ (q' : Price K (B ⊕ d.X)) (scale : ℝ) (err : d.Tile → ℝ),
      q'.pull Sum.inl = p ∧ 0 ≤ scale ∧
      let q := q'.pull (Sum.map f id)
      (∀ i, ∀ x ∈ L, q (d.place i x) ≤ scale * H.pull s x + err i) ∧
      q d.scaffold.obj +
        ∑ i, (scale * (H.pull s z - 20) + 2 * err i) ≤
          d.J * ((p.pull f).pay Y - (p.pull f).pay C) := by
  rcases off with ⟨t, ht, mem, _, yield⟩ | ⟨_, yield⟩
  · obtain ⟨q', ext, sp, e, _, he, low⟩ := h.upper f (p.scale t ht.le) mem
    refine ⟨q'.scale t⁻¹ (by positivity), t⁻¹ * (d.N:ℝ)⁻¹,
      (fun i => t⁻¹ * (d.N:ℝ)⁻¹ * e i), ?_, by positivity, fun i x hx => ?_, ?_⟩
    · ext x
      simpa [inv_mul_cancel_left₀ ht.ne'] using congrArg (fun q => t⁻¹ * q x) ext
    · exact (mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ (by exact_mod_cast d.Npos)).mpr
        (low i x hx)) (inv_nonneg.mpr ht.le)).trans_eq (by ring)
    change t⁻¹ * q'.pull (Sum.map f id) d.scaffold.obj + _ ≤ _
    rw [← mul_le_mul_iff_right₀ ht, mul_add, mul_inv_cancel_left₀ ht.ne']
    refine (add_le_add sp (rates d.card d.Npos ht he _)).trans ?_
    nlinarith only [yield, Nat.cast_nonneg (α := ℝ) d.J]
  · obtain ⟨q', ext, sp, low⟩ := h.rough f p
    refine ⟨q', 0, fun _ => 0, ext, le_rfl, fun i x _ => by rw [low, zero_mul, add_zero], ?_⟩
    rw [Price.width_pull, Function.comp_id] at yield
    simp only [zero_mul, mul_zero, add_zero, Finset.sum_const_zero]
    exact sp.trans (by linarith [mul_le_mul_of_nonneg_left yield (Nat.cast_nonneg (α := ℝ) d.J)])

end Square

variable [NumberField K]
variable {H : Price K Plane} {w : Outline H} {s : S → Plane}
  {D C Y : Menu K w.B}

private lemma grid_finance (sale : PriceDefect (H.pull s))
    (supply : ∀ t : ℕ, ∃ d, t ≤ d.N ∧ Good w s sale.tile sale.tests d)
    (off : ∀ p, BoundaryBound w.U (w.β + H.pull s sale.tile) w.C D C Y p)
    [Finite B] (f : w.B → B) :
    Finance (Menu.map f D) (Menu.map f Y) := by
  refine Finance.credit (Menu.map f C) fun a => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ((w.C:ℝ) - a)
  obtain ⟨d, nd, h⟩ := supply n
  have ha : (w.C:ℝ) - d.N ≤ a := sub_le_comm.mp (hn.le.trans (Nat.cast_le.mpr nd))
  let F := Sum.map f (id : d.X → d.X)
  choose q scale err ext nn track hi using fun p => upper h f p (off (p.pull f))
  let P : WeightedPrices K (B ⊕ d.X) (Price K B) :=
    ⟨q, (fun p => scale p * sale.slope), fun p => mul_nonneg (nn p) sale.nonneg⟩
  have live : Obj.map F (grid d sale.tile) ≠ 0 := by simpa using grid_live d sale.live
  refine ⟨d.J, d.Jpos, _, inferInstance, Sum.inl, Sum.inl_injective, P, ext,
    Menu.single _ live, UniformBound.singleton ?_, fun q' => ?_⟩
  · have tiles (i : d.Tile) :
        PowerBound P (Obj.map F (d.place i sale.tile)) (-1)
          (fun p => scale p * (H.pull s sale.tile - 20) + 2 * err p i) := by
      rw [Device.place, Obj.map_map]
      exact sale.bond _ P scale (fun p => err p i) nn (fun _ => rfl) fun p x hx => by
        rw [← Obj.map_map]
        exact track p i x hx
    rw [grid, map_mul, map_prod]
    refine ((bond_sparse (d.scaffold.map F) d.indicator h.sparse P).mul
      (PowerBound.prod _ _ _ _ (fun i _ => tiles i))).mono ?_ fun p => ?_
    · rw [Finset.sum_const, Finset.card_univ, d.card, nsmul_eq_mul,
        Nat.cast_mul, Nat.cast_mul]
      linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg d.J)]
    · dsimp only
      rw [← p.pay_pull, ← p.pay_pull]
      exact hi p
  · dsimp only
    rw [q'.pay_single, ← Price.pay_pull, ← Price.pay_pull, ← q'.pull_comp,
      show Sum.inl ∘ f = F ∘ Sum.inl from rfl, q'.pull_comp]
    exact lower h sale.live (q'.pull F) (off _)

/-- The fence on all finite arrangements from a square price. -/
theorem fence_square [Laws] (H : Price K Plane) (metric : H.d = dist)
    (sq : Square H) [Finite S] [Nonempty S] (s : S → Plane) :
    FiniteObstruction K S (H.pull s) := by
  apply fence_of_no_discount
  intro sale
  obtain ⟨w, supply⟩ := sq s sale.tile sale.tests
  obtain ⟨a, b, unit⟩ := w.unit
  have one : (H.pull w.b).d a b = 1 := by rw [H.d_pull, metric, unit]
  obtain ⟨D, C, Y, gap, off⟩ := coupons _ one w.nhds
    (add_nonneg w.nonneg ((H.pull s).nonneg sale.tile)) w.C
  apply gap.not_ge
  apply Price.pay_tx
  apply Finance.tx
  intro T _ _ f
  exact grid_finance sale supply off f

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
