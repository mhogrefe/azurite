/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Defect.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.TensorHeight.Powers

set_option linter.all false -- as in the upstream build

section

/-!
# Tile expansion

A bond criterion by splitting per column with two weights.
Products give an expansion indexed by words for each power; we
compress by their histograms, as in `Tensor/Price/Sums`.
Price width and one bit of column bound per factor pay for the
summation along each fiber; weights are consistent by histogram.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Classical

variable {K S X Y : Type} [Field K] [Fintype X] [Fintype Y]

variable {t : LocalIndex K}

lemma LocalBound.sum [CharZero K] {v : Y → X → K} {a : ℝ}
    (h : ∀ y, LocalBound t (v y) a) :
    LocalBound t (∑ y, v y) (a + bits Y) := by
  cases t with
  | none =>
    intro x
    rw [Finset.sum_apply]
    exact (DyadicBound.sum _ _ (fun y _ => h y x)).mono
      (le_add_of_nonneg_right (bits_nonneg _))
  | some σ =>
    have entry (x : X) :
        ‖σ ((∑ y, v y) x)‖ ^ 2 ≤ 2 ^ bits Y * ∑ y, ‖σ (v y x)‖ ^ 2 := by
      rw [Finset.sum_apply, map_sum]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
      have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ))
        (fun y => ‖σ (v y x)‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one] at cs
      exact cs.trans (mul_le_mul_of_nonneg_right (card_le_rpow_bits Y) (by positivity))
    refine (Finset.sum_le_sum (fun x _ => entry x)).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun y _ => (show ∑ x, ‖σ (v y x)‖ ^ 2 ≤ _ from h y)))
      (by positivity)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_comm, two_add,
      mul_pow, pow_two ((2:ℝ)^bits Y), mul_assoc]
    gcongr
    exact card_le_rpow_bits _

lemma DyadicBound.prod [CharZero K] {I : Type*} (s : Finset I)
    (a : I → ℝ) (v : I → K) (h : ∀ i, DyadicBound (a i) (v i)) :
    DyadicBound (∑ i ∈ s, a i) (∏ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty]; exact .of_int isIntegral_one
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i).mul ih

lemma LocalBound.pi [CharZero K] [DecidableEq Y] {v : Y → X → K} {a : Y → ℝ}
    (h : ∀ y, LocalBound t (v y) (a y)) :
    LocalBound t (tpi v) (∑ y, a y) := by
  cases t with
  | none => exact fun x => .prod _ _ _ (fun y => h y _)
  | some σ =>
    simp only [LocalBound, tpi_apply, map_prod, norm_prod,
      Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2), ← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun y x => ‖σ (v y x)‖ ^ 2)]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun y _ => h y)

/-- Price bound, required only on nonzero tensors. -/
def AtMost (p : Price K S) (x : Obj K S) (b : ℝ) : Prop :=
  x ≠ 0 → p x ≤ b

variable {p : Price K S} {x : Obj K S} {b b' : ℝ}
  {I : Type} [Finite I] {L : Layout S X} {g : I → S}

lemma AtMost.mono (h : AtMost p x b) (le : b ≤ b') : AtMost p x b' :=
  fun hx => (h hx).trans le

lemma AtMost.prod {x : Y → Obj K S} {b : Y → ℝ} (h : ∀ i, AtMost p (x i) (b i)) :
    AtMost p (∏ i, x i) (∑ i, b i) := by
  intro hn
  exact (p.prod_le _ _).trans
    (Finset.sum_le_sum fun i hi => h i (Finset.prod_ne_zero_iff.mp hn i hi))

lemma AtMost.pi {n : ℕ} {v : Fin n → X → K} {b : Fin n → ℝ}
    (h : ∀ i, AtMost p (Raw.of L (v i)).obj (b i)) :
    AtMost p (Raw.of (L.pow n) (tpi v)).obj (∑ i, b i) := by
  change AtMost p (Raw.pi (fun i => Raw.of L (v i))).obj _
  rw [Raw.pi_obj]
  exact prod h

variable [Laws]

lemma AtMost.sum (hg : L.supp ⊆ Set.range g)
    {v : Y → X → K} (h : ∀ i, AtMost p (Raw.of L (v i)).obj b) :
    AtMost p (Raw.of L (∑ i, v i)).obj (b + p.width g * bits Y) := by
  intro hn
  obtain ⟨i, hi⟩ : ∃ i, (Raw.of L (v i)).obj ≠ 0 := by
    by_contra! he
    exact hn (Raw.obj_zero.mpr (Finset.sum_eq_zero fun i _ => Raw.obj_zero.mp (he i)))
  have : Nonempty Y := ⟨i⟩
  obtain ⟨j, hj⟩ := Laws.summation p L v g hg
  refine hj.trans (add_le_add_left ?_ _)
  by_cases e : (Raw.of L (v j)).obj = 0
  · rw [e, p.zero]
    exact (p.nonneg _).trans (h i hi)
  · exact h j e

omit [Laws] in
private lemma tally [DecidableEq Y] {n : ℕ} (f : Fin n → Y) (j : Y → ℤ) :
    ∑ i, j (f i) = ∑ y, ((wordType f y).val : ℤ) * j y := by
  rw [← Fintype.sum_fiberwise f]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only [wordType]
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul,
    ← Finset.sum_const]
  exact Finset.sum_congr rfl fun i _ => congrArg j i.property

omit [Laws] in
private lemma fiber_le {n : ℕ} (a : Bool → Fin (n+1)) :
    bits {f // wordType f = a} ≤ n := by
  rcases isEmpty_or_nonempty {f // wordType f = a} with he | ⟨⟨f, rfl⟩⟩
  · simp [bits]
  · simpa using bits_wordType_fiber f (fun _ => 1)
      (by rw [Fintype.sum_bool, Real.rpow_neg_one]; norm_num)

/-- Criterion for getting a bond from binary splittings. The hypothesis
budgets for one bit of summation (width on the pricing side, one on the
size side) per copy. -/
theorem PowerBound.binary [NumberField K]
    {D : Type*} {P : WeightedPrices K S D} {v : X → K} {u : LocalIndex K → ℝ}
    {a : ℝ} {b : D → ℝ}
    (hv : IntegralEntries v) (hg : L.supp ⊆ Set.range g) (hu : tax u ≤ a)
    (split : ∀ t, ∃ (w : Bool → X → K) (j : Bool → ℤ),
      v = ∑ i, w i ∧
      ∀ i, LocalBound t (w i) (u t - 1 + j i) ∧
        ∀ k, AtMost (P.price k) (Raw.of L (w i)).obj
          (b k - (P.price k).width g - P.slope k * j i)) :
    PowerBound P (Raw.of L v).obj a b := by
  intro _
  refine ⟨X, inferInstance, L, v, .refl _, Fintype.card Bool, fun n =>
    ⟨hv.pow n, (fun t => n * u t), by rw [tax_scale]; gcongr, fun t => ?_⟩⟩
  obtain ⟨w, j, eq, e⟩ := split t
  let T := Bool → Fin (n+1)
  let wt (r : T) : ℤ := ∑ i, ((r i).val : ℤ) * j i
  let word (f : Fin n → Bool) := tpi (fun i => w (f i))
  refine ⟨T, inferInstance, by rw [two_charge]; simp [T],
    (fun r => ∑ f : {f // wordType f = r}, word f.val), wt, fun x => ?_, fun r => ?_⟩
  · simp only [tpow_apply, eq, Finset.sum_apply]
    exact (Fintype.prod_sum (fun i k => w k (x i))).trans
      (Fintype.sum_fiberwise wordType (fun f => word f x)).symm
  let F := {f // wordType f = r}
  have wt_eq (f : F) : ∑ i, (j (f.val i) : ℝ) = (wt r : ℝ) := by
    rw [← Int.cast_sum, tally, f.property]
  have low : bits F ≤ _ := fiber_le r
  constructor
  · have each (f : F) : LocalBound t (word f.val) (n * (u t - 1) + wt r) := by
      simpa only [Finset.sum_add_distrib, wt_eq f,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        using LocalBound.pi (fun i => (e (f.val i)).1)
    exact (LocalBound.sum each).mono (by linarith only [low])
  · intro hn k
    have each (f : F) : AtMost (P.price k) (Raw.of (L.pow n) (word f.val)).obj
        (n * (b k - (P.price k).width g) - P.slope k * wt r) := by
      simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum, wt_eq f,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_sub] using AtMost.pi (fun i => (e (f.val i)).2 k)
    have est := AtMost.sum ((L.supp_pow n).trans hg) each hn
    linarith only [est, mul_le_mul_of_nonneg_left low ((P.price k).width_nonneg g)]

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end

end

/-!
# Price defects from local approximations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Classical

variable {K S X Y : Type} [Field K] [NumberField K] [Fintype X] [Fintype Y]

/-- One tile paying a discounted bill. -/
structure PriceDefect (p : Price K S) where
  tile : Obj K S
  live : tile ≠ 0
  tests : Finset (Obj K S)
  slope : ℝ
  nonneg : 0 ≤ slope
  bond {T : Type} {I : Type 1}
      (f : S → T) (P : WeightedPrices K T I) (scale err : I → ℝ) :
    (∀ i, 0 ≤ scale i) →
    (∀ i, P.slope i = scale i * slope) →
    (∀ i, ∀ x ∈ tests, P.price i (Obj.map f x) ≤ scale i * p x + err i) →
    PowerBound P (Obj.map f tile) (-1)
      (fun i => scale i * (p tile - 20) + 2 * err i)

variable [Laws] [Finite S] {p : Price K S} {L : Layout S X} {v : X → K}

private lemma discount_binary (hn : (Raw.of L v).obj ≠ 0)
    (hv : IntegralEntries v) {u : LocalIndex K → ℝ} (hu : tax u ≤ -1)
    {r : ℝ} (hr : 0 ≤ r)
    (split : ∀ t, ∃ (w : Bool → X → K) (j : Bool → ℤ),
      v = ∑ i, w i ∧
      ∀ i, LocalBound t (w i) (u t - 1 + j i) ∧
        AtMost p (Raw.of L (w i)).obj
          (p (Raw.of L v).obj - 20 - p.width id - r * j i)) :
    Nonempty (PriceDefect p) := by
  choose w j eq h using split
  let bit : Obj K S := (Raw.label K id (Fin 2)).obj
  let F := fun a : LocalIndex K × Bool => (Raw.of L (w a.1 a.2)).obj
  refine ⟨⟨_, hn, insert bit (Finset.univ.image F), _, hr, ?_⟩⟩
  intro T I f P scale err nn sl low
  have supp : (L.map f).supp ⊆ Set.range f := by
    rw [Layout.supp_map]
    exact Set.image_subset_range _ _
  refine PowerBound.binary hv supp hu (fun t => ⟨w t, j t, eq t, fun i =>
    ⟨(h t i).1, fun k live => ?_⟩⟩)
  have width : (P.price k).width f ≤ scale k * p.width id + err k := by
    refine ((P.price k).width_pull f id).symm.le.trans ?_
    exact low k bit (Finset.mem_insert_self ..)
  let x := (Raw.of L (w t i)).obj
  change Obj.map f x ≠ 0 at live
  have lx : x ≠ 0 := fun e => live (by rw [e, map_zero])
  apply (low k x (Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨(t,i), Finset.mem_univ _, rfl⟩))).trans
  rw [sl]
  linarith only [width, mul_le_mul_of_nonneg_left ((h t i).2 lx) (nn k)]

omit [NumberField K] in
private lemma cost_other (e : X → K)
    (h : AtMost p (Raw.of L (v-e)).obj (p (Raw.of L v).obj)) :
    p (Raw.of L e).obj ≤ p (Raw.of L v).obj + p.width id := by
  have rel : Obj.Res (Raw.of L (v-e)).obj (Raw.of L (-(v-e))).obj := by
    apply Obj.res_obj.mpr
    rw [show -(v-e) = (fun i => (v-e) i * (-1)) from
      funext fun _ => (mul_neg_one _).symm]
    exact Layout.res_mul _ (L.pure_const _)
  calc
    _ = p (Raw.of L (v + -(v-e))).obj := by rw [← sub_eq_add_neg, sub_sub_cancel]
    _ ≤ _ := by
      refine (p.add_le L _ _ id (by simp)).trans
        (add_le_add_left (max_le le_rfl ((p.res rel).trans ?_)) _)
      by_cases n : (Raw.of L (v-e)).obj = 0
      · rw [n, p.zero]; exact p.nonneg _
      · exact h n

open Filter

/-- Height obstruction on a finite site set. -/
def FiniteObstruction (K S : Type) [Field K] [NumberField K] (p : Price K S) : Prop :=
  ∀ {X} [Fintype X] (L : Layout S X) (v : X → K),
    v ≠ 0 → IntegralEntries v →
    ∀ (a : LocalIndex K → ℝ), tax a < 0 → ∀ δ : ℝ, 0 < δ →
      ¬ ∀ᶠ n : ℕ in atTop, ∀ t, ∃ e, LocalBound t e (n * a t) ∧
        AtMost p (Raw.of (L.pow n) (tpow v n - e)).obj
          (n * (p (Raw.of L v).obj - δ))

omit [Laws] in
lemma eventually_large {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, a ≤ n * c := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (a / c))] with _ hn
  exact (div_le_iff₀ hc).mp hn

omit [Laws] in
private theorem fits_shift (hv : IntegralEntries v) (a : LocalIndex K → ℝ) :
    ∃ C : ℕ, (0:ℝ) < C ∧ ∀ t, LocalBound t v (a t + C) := by
  obtain ⟨b, hb⟩ := hv.fits
  obtain ⟨m, hm⟩ := (Set.finite_range (fun t => b - a t)).bddAbove
  obtain ⟨C, hc⟩ := exists_nat_gt (max m 0)
  exact ⟨C, (le_max_right ..).trans_lt hc, fun t => (hb t).mono
    (by have h : b - a t ≤ m := hm ⟨t,rfl⟩
        linarith only [h, (le_max_left ..).trans hc.le])⟩

/-- If a discount tile is impossible, the height obstruction holds. -/
theorem fence_of_no_discount (ng : PriceDefect p → False) : FiniteObstruction K S p := by
  intro X tX L v hn hv a ha δ hd fail
  obtain ⟨C, hc, fit⟩ := fits_shift hv a
  let r := δ/2 / C
  have hr : 0 < r := div_pos (half_pos hd) hc
  have rC : r * C = δ / 2 := div_mul_cancel₀ _ hc.ne'
  obtain ⟨M, hM⟩ := (eventually_large hr (20 + 2 * p.width id)).exists
  obtain ⟨n, choose, taxroom, room⟩ := (fail.and
    ((eventually_large (neg_pos.mpr ha) (M+3)).and
    (eventually_large (half_pos hd) (20 + p.width id)))).exists
  have block : (Raw.of (L.pow n) (tpow v n)).obj = (Raw.of L v).obj ^ n :=
    (Raw.of L v).power_obj n
  have live : (Raw.of (L.pow n) (tpow v n)).obj ≠ 0 :=
    block.symm ▸ pow_ne_zero n (mt Raw.obj_zero.mp hn)
  let u := fun t => n * a t + ((M:ℝ)+2)
  have hu : tax u ≤ -1 := by
    rw [tax_add, tax_const, tax_scale]
    linarith only [taxroom]
  apply ng
  apply Classical.choice
  refine discount_binary live (hv.pow n) hu hr.le ?_
  intro t
  obtain ⟨e, he, low⟩ := choose t
  refine ⟨(fun i => if i then tpow v n - e else e),
    (fun i => if i then n*C else -(M:ℤ)),
    by simp, ?_⟩
  intro i
  cases i with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
    refine ⟨he.mono (by unfold u; linarith only), fun _ => ?_⟩
    have weak : AtMost p (Raw.of (L.pow n) (tpow v n - e)).obj
        (p (Raw.of (L.pow n) (tpow v n)).obj) := by
      refine low.mono ?_
      rw [block, p.pow]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ hd.le) (Nat.cast_nonneg _)
    exact (cost_other e weak).trans (by linarith only [hM])
  | true =>
    simp only [↓reduceIte, Int.cast_mul, Int.cast_natCast]
    refine ⟨?_, low.mono ?_⟩
    · rw [sub_eq_add_neg (tpow v n)]
      refine (((fit t).pow n).add (he.neg.mono ?_)).mono ?_
      · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hc.le)
          (Nat.cast_nonneg _)
      · unfold u
        linarith only [Nat.cast_nonneg (α:=ℝ) M]
    · rw [block, p.pow, mul_left_comm r, rC]
      linarith only [room]

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
