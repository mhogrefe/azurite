/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/GridAction/Lifts.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.StateSpace.Entropy
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Azurite.Theory.Schanuel.Schanuel.Register.Digits
public import Azurite.Theory.Schanuel.Schanuel.Register.Coordinates

set_option linter.all false -- as in the upstream build

section

/-!
# Entropy germs

The filter on pairs of sequences tests eventual agreement of statistics
whose entropies tend to zero along a free ultrafilter. Agreement controls
the entropy cost of composing finite permutations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GridAction

open Filter Topology

abbrev gridFilter : Filter ℕ := Filter.hyperfilter ℕ

abbrev Pairs (A : ℕ → Type) := (∀ n, A n) × (∀ n, A n)

variable {A B : ℕ → Type} [∀ n, Alphabet (A n)]

/-- Tagging: partition with entropy tending to zero. -/
structure Tag (A : ℕ → Type) [∀ n, Alphabet (A n)] where
  val : ℕ → Type
  mark : ∀ n, A n → val n
  small : Tendsto (fun n => shannon (mark n)) gridFilter (𝓝 0)

instance : Nonempty (Tag A) := ⟨{
  val := fun _ => Unit
  mark := fun _ _ => ()
  small := by simp [shannon_const]
}⟩

def Tag.zip (p q : Tag A) : Tag A where
  val n := p.val n × q.val n
  mark n a := (p.mark n a, q.mark n a)
  small := squeeze_zero (fun _ => shannon_nonneg _)
    (fun n => shannon_pair_le (p.mark n) (q.mark n))
    (by simpa using p.small.add q.small)

def Tag.Agree (p : Tag A) (x : Pairs A) : Prop :=
  ∀ᶠ n in gridFilter, p.mark n (x.1 n) = p.mark n (x.2 n)

/-- Germwise (`∀ᶠ x in germ A, ...`) means: given suitable tagging, holds
on every pair of label sequences agreeing on tag. -/
def germ (A : ℕ → Type) [∀ n, Alphabet (A n)] : Filter (Pairs A) where
  sets := {s | ∃ p : Tag A, ∀ x, p.Agree x → x ∈ s}
  univ_sets := ⟨Classical.ofNonempty, fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro s t ⟨p,h⟩ i
    exact ⟨p, fun x e => i (h x e)⟩
  inter_sets := by
    rintro s t ⟨p,h⟩ ⟨q,k⟩
    refine ⟨p.zip q, fun x e => ⟨h x ?_, k x ?_⟩⟩
    · exact e.mono fun _ h => congrArg Prod.fst h
    · exact e.mono fun _ h => congrArg Prod.snd h

lemma Tag.agree (p : Tag A) : ∀ᶠ x in germ A, p.Agree x :=
  ⟨p, fun _ h => h⟩

lemma agree_of_small (t : ∀ n, A n → B n)
    (h : Tendsto (fun n => shannon (t n)) gridFilter (𝓝 0)) :
    ∀ᶠ x in germ A, ∀ᶠ n in gridFilter, t n (x.1 n) = t n (x.2 n) :=
  Tag.agree ⟨B, t, h⟩

section Fair

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation

variable {X Y Z : Type} [Alphabet X] [Alphabet Y] [Alphabet Z]

/-- Label map carrying uniform law to uniform law. -/
def Fair (f : X → Y) : Prop := (unif X).map f = unif Y

lemma Fair.equivalence (e : X ≃ Y) : Fair e := map_unif e

lemma Fair.comp {f : X → Y} {g : Y → Z} (hg : Fair g) (hf : Fair f) :
    Fair (fun x => g (f x)) := by
  rw [Fair, ← Law.map_map, hf, hg]

lemma Fair.fst : Fair (Prod.fst : X × Y → X) := by
  rw [Fair, unif_prod, Law.map_fst_prod]

lemma Fair.snd : Fair (Prod.snd : X × Y → Y) := by
  rw [Fair, unif_prod, Law.map_snd_prod]

lemma Fair.eval {ι : Type} [Finite ι] {F : ι → Type} [∀ i, Alphabet (F i)]
    (i : ι) : Fair (fun x : ∀ i, F i => x i) := by
  classical
  exact Fair.fst.comp (.equivalence (Equiv.piSplitAt i F))

lemma Fair.shannon_comp {f : X → Y} (hf : Fair f) {S : Type} (p : Y → S) :
    shannon (fun x => p (f x)) = shannon p := by
  unfold shannon
  change (unif X).H (p ∘ f) = _
  rw [← Law.H_map, hf]

lemma Fair.shannon {f : X → Y} (hf : Fair f) : shannon f = width Y :=
  (hf.shannon_comp id).trans (shannon_id Y)

end Fair

omit [∀ n, Alphabet (A n)] in
def both (f : ∀ n, A n → B n) (x : Pairs A) : Pairs B :=
  (fun n => f n (x.1 n), fun n => f n (x.2 n))

section

variable [∀ n, Alphabet (B n)]

lemma tendsto_germ (f : ∀ n, A n → B n) (hf : ∀ᶠ n in gridFilter, Fair (f n)) :
    Tendsto (both f) (germ A) (germ B) := by
  rintro s ⟨p, h⟩
  let t : Tag A := {
    val := p.val
    mark n x := p.mark n (f n x)
    small := p.small.congr' (hf.mono fun _ hn => (hn.shannon_comp _).symm)
  }
  exact ⟨t, fun x e => h (both f x) e⟩

lemma germ_pull (f : ∀ n, A n → B n) (hf : ∀ n, Fair (f n))
    {P : Pairs B → Prop} (h : ∀ᶠ x in germ B, P x) :
    ∀ᶠ x in germ A, P (both f x) :=
  (tendsto_germ f (.of_forall hf)).eventually h

end

/-! ## Transfer -/

open scoped Alphabet

lemma forall_gridFilter {P : ∀ n, B n → Prop} [∀ n, Nonempty (B n)]
    (h : ∀ x : ∀ n, B n, ∀ᶠ n in gridFilter, P n (x n)) :
    ∀ᶠ n in gridFilter, ∀ b, P n b := by
  classical
  have this (n) : ∃ b, P n b → ∀ c, P n c := by
    by_cases w : ∀ c, P n c
    · exact ⟨Classical.ofNonempty, fun _ => w⟩
    · obtain ⟨b,w⟩ := not_forall.mp w
      exact ⟨b, fun e => (w e).elim⟩
  choose x w using this
  exact (h x).mono w

lemma Tag.transfer (p : Tag A) (P : ∀ n, A n → A n → Prop)
    (h : ∀ x : Pairs A, p.Agree x → ∀ᶠ n in gridFilter, P n (x.1 n) (x.2 n)) :
    ∀ᶠ n in gridFilter, ∀ a b, p.mark n a = p.mark n b → P n a b := by
  apply forall_gridFilter
  intro x
  apply forall_gridFilter
  intro y
  exact Ultrafilter.eventually_imp.mpr (h (x,y))

lemma cost_of_germ {C : ℕ → Type} (f : ∀ n, A n → B n) (g : ∀ n, A n → C n)
    (h : ∀ᶠ x in germ A,
      (∀ᶠ n in gridFilter, f n (x.1 n) = f n (x.2 n)) →
      ∀ᶠ n in gridFilter, g n (x.1 n) = g n (x.2 n)) :
    Tendsto (fun n => shannon (fun a => (f n a, g n a)) - shannon (f n))
      gridFilter (𝓝 0) := by
  obtain ⟨p,h⟩ := h
  refine squeeze_zero' (.of_forall fun n => sub_nonneg.mpr
    (shannon_mono Refines.fst)) ?_ p.small
  filter_upwards [p.transfer (fun n a b => f n a = f n b → g n a = g n b)
    (fun x hx => Ultrafilter.eventually_imp.mpr (h x hx))]
    with n hn
  refine (sub_le_iff_le_add'.mpr (le_trans (shannon_mono ?_)
    (shannon_pair_le (f n) (p.mark n))))
  refine Refines.fst.pair ?_
  intro a b e
  exact hn a b (congrArg Prod.snd e) (congrArg Prod.fst e)

lemma slow (P : ℕ → ℕ → Prop) (h : ∀ k, ∀ᶠ n in gridFilter, P n k) :
    ∃ t : ℕ → ℕ, Tendsto t gridFilter atTop ∧ (∀ n, t n ≤ n) ∧ ∀ᶠ n in gridFilter, P n (t n) := by
  classical
  refine ⟨fun n => Nat.findGreatest (P n) n, tendsto_atTop.2 (fun k => ?_),
    fun _ => Nat.findGreatest_le _, (h 0).mono (fun n => Nat.findGreatest_spec (Nat.zero_le n))⟩
  have hk : ∀ᶠ n in gridFilter, k ≤ n := (eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop
  exact (hk.and (h k)).mono fun n hw => Nat.le_findGreatest hw.1 hw.2

/-- Germwise overspill with a fixed tagging witness across k. -/
lemma slow_germ {P : ∀ n, ℕ → A n → A n → Prop}
    (h : ∀ᶠ x in germ A, ∀ k, ∀ᶠ n in gridFilter, P n k (x.1 n) (x.2 n)) :
    ∃ t : ℕ → ℕ, Tendsto t gridFilter atTop ∧ (∀ n, t n ≤ n) ∧
      ∀ᶠ x in germ A, ∀ᶠ n in gridFilter, P n (t n) (x.1 n) (x.2 n) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨t,ht,hle,w⟩ := slow
    (fun n k => ∀ a b, p.mark n a = p.mark n b → P n k a b)
    (fun k => p.transfer _ (fun x hx => h x hx k))
  refine ⟨t,ht,hle,p,fun x hx => ?_⟩
  exact (w.and hx).mono fun _ e => e.1 _ _ e.2

end OAI.NumberTheory.Transcendence.Schanuel.GridAction
end

end

section

/-!
# Boundary estimates for uniform digits

A sufficiently small displacement of a uniform digit agrees germwise with
the actual displacement. Uniformity before and after a small shift also
controls the wrap around the boundary.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GridAction

open Filter Topology

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation in
lemma ent_bool (μ : Law Bool) : μ.ent = Real.binEntropy (μ.weight true) := by
  have h := μ.avg_eq_sum (fun _ => (1 : ℝ)) (Finset.subset_univ _)
  simp at h
  have w : μ.weight false = 1 - μ.weight true := by linarith
  rw [Law.ent, μ.avg_eq_sum _ (Finset.subset_univ _)]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp [Real.negMulLog, w]
  ring

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation in
lemma shannon_bool {X : Type} [Alphabet X] (p : X → Bool) :
    shannon p = Real.binEntropy
      (Nat.card {x // p x = true} / (Nat.card X : ℝ)) := by
  rw [shannon, Law.H, ent_bool, weight_map_unif]

variable {A : ℕ → Type} [∀ n, Alphabet (A n)] {b r : ℕ → ℕ}

/-- A negligible zone near an edge, in bits of varying width. -/
def SmallBoundary (b r : ℕ → ℕ) : Prop :=
  Tendsto (fun n => (r n : ℝ) / 2 ^ b n) gridFilter (𝓝 0)

lemma SmallBoundary.valid (h : SmallBoundary b r) :
    ∀ᶠ n in gridFilter, 3 * r n < 2 ^ b n := by
  filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 1/3 by norm_num))] with n hn
  have := (div_lt_iff₀ (by positivity)).mp hn
  exact_mod_cast (show 3 * (r n : ℝ) < 2 ^ b n by linarith)

lemma SmallBoundary.agree (h : SmallBoundary b r) {f : ∀ n, A n → Bits (b n)}
    (hf : ∀ᶠ n in gridFilter, Fair (f n)) (p : ∀ n, Bits (b n) → Bool)
    (hp : ∀ n, Nat.card {x // p n x = true} ≤ r n) :
    ∀ᶠ x in germ A, ∀ᶠ n in gridFilter, p n (f n (x.1 n)) = p n (f n (x.2 n)) := by
  have s : Tendsto (fun n => (Nat.card {x // p n x = true} : ℝ) /
      Nat.card (Bits (b n))) gridFilter (𝓝 0) := by
    simp only [Nat.card_zmod, Nat.cast_pow, Nat.cast_ofNat]
    refine squeeze_zero (fun _ => by positivity) (fun n => ?_) h
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hp n)) (by positivity)
  refine (tendsto_germ f hf).eventually (agree_of_small p ?_)
  simp_rw [shannon_bool]
  exact Real.binEntropy_zero ▸ (Real.binEntropy_continuous.tendsto 0).comp s

private lemma left_card (b t : ℕ) :
    Nat.card {x : Bits b // decide (x.val < t) = true} ≤ t := by
  let f (x : {x : Bits b // decide (x.val < t) = true}) : Fin t :=
    ⟨x.1.val, of_decide_eq_true x.2⟩
  refine (Nat.card_le_card_of_injective f (fun x y e => ?_)).trans_eq (Nat.card_fin _)
  exact Subtype.ext (ZMod.val_injective _ (congrArg Fin.val e))

private lemma right_card (b t : ℕ) :
    Nat.card {x : Bits b // decide (2 ^ b ≤ x.val + t) = true} ≤ t := by
  let f (x : {x : Bits b // decide (2 ^ b ≤ x.val + t) = true}) : Fin t :=
    ⟨2 ^ b - x.1.val - 1, by
      have := of_decide_eq_true x.2
      have := ZMod.val_lt x.1
      omega⟩
  refine (Nat.card_le_card_of_injective f (fun x y e => ?_)).trans_eq (Nat.card_fin _)
  have he : 2 ^ b - x.1.val - 1 = 2 ^ b - y.1.val - 1 := congrArg Fin.val e
  have := ZMod.val_lt x.1
  have := ZMod.val_lt y.1
  exact Subtype.ext (ZMod.val_injective _ (by omega))

private lemma wrap {b t : ℕ} (ht : 3 * t < 2 ^ b)
    (x y : Bits b) (z : ℤ) (hz : |z| ≤ t) (e : (z : Bits b) = x - y) :
    (x.val : ℤ) - y.val - z =
      if x.val < t ∧ 2 ^ b ≤ y.val + t then -((2 ^ b : ℕ) : ℤ)
      else if y.val < t ∧ 2 ^ b ≤ x.val + t then (2 ^ b : ℕ)
      else 0 := by
  have h : ((2 ^ b : ℕ) : ℤ) ∣ (x.val : ℤ) - y.val - z :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [e])
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  rw [abs_le] at hz
  split_ifs
  · exact sub_eq_zero.mp <| Int.eq_zero_of_abs_lt_dvd (dvd_sub h (dvd_neg.mpr dvd_rfl)) (by rw [abs_lt]; omega)
  · exact sub_eq_zero.mp <| Int.eq_zero_of_abs_lt_dvd (dvd_sub h dvd_rfl) (by rw [abs_lt]; omega)
  · exact Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega)

private lemma edge (h : SmallBoundary b r) {f : ∀ n, A n → Bits (b n)}
    (hf : ∀ᶠ n in gridFilter, Fair (f n)) :
    ∀ᶠ x in germ A, ∀ᶠ n in gridFilter,
      ((f n (x.1 n)).val < r n ↔ (f n (x.2 n)).val < r n) ∧
      (2 ^ b n ≤ (f n (x.1 n)).val + r n ↔ 2 ^ b n ≤ (f n (x.2 n)).val + r n) := by
  filter_upwards [
    h.agree hf (fun n a => decide (a.val < r n)) (fun _ => left_card ..),
    h.agree hf (fun n a => decide (2 ^ b n ≤ a.val + r n)) (fun _ => right_card ..)]
    with x hx hx'
  simpa using hx.and hx'

lemma SmallBoundary.straight (h : SmallBoundary b r) {f : ∀ n, A n → Bits (b n)}
    (hf : ∀ᶠ n in gridFilter, Fair (f n)) :
    ∀ᶠ x in germ A, ∀ᶠ n in gridFilter, ∀ z : ℤ, |z| ≤ r n →
      (z : Bits (b n)) = f n (x.1 n) - f n (x.2 n) →
      ((f n (x.1 n)).val : ℤ) - (f n (x.2 n)).val = z := by
  filter_upwards [edge h hf] with x hx
  filter_upwards [hx, h.valid] with n he hn z hz e
  rw [← sub_eq_zero, wrap hn _ _ z hz e]
  split_ifs
  · omega
  · omega
  · rfl

lemma SmallBoundary.wrap_eq (h : SmallBoundary b r) {f g : ∀ n, A n → Bits (b n)}
    (hf : ∀ᶠ n in gridFilter, Fair (f n)) (hg : ∀ᶠ n in gridFilter, Fair (g n)) :
    ∀ᶠ x in germ A, ∀ᶠ n in gridFilter, ∀ z z' : ℤ, |z| ≤ r n → |z'| ≤ r n →
      (z : Bits (b n)) = f n (x.1 n) - g n (x.1 n) →
      (z' : Bits (b n)) = f n (x.2 n) - g n (x.2 n) →
      ((f n (x.1 n)).val : ℤ) - (g n (x.1 n)).val - z =
        ((f n (x.2 n)).val : ℤ) - (g n (x.2 n)).val - z' := by
  filter_upwards [edge h hf, edge h hg] with x hx hx'
  filter_upwards [hx, hx', h.valid] with n he he' hn z z' hz hz' e e'
  rw [wrap hn _ _ z hz e, wrap hn _ _ z' hz' e']
  simp only [he.1, he.2, he'.1, he'.2]

lemma SmallBoundary.pow {b k : ℕ → ℕ} (h : Tendsto (fun n => b n - k n) gridFilter atTop) :
    SmallBoundary b (fun n => 2 ^ k n) := by
  refine (tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).comp h)).congr' ?_
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with n hn
  simp [pow_sub₀ (2 : ℝ) (by norm_num) (show k n ≤ b n by omega), div_eq_mul_inv]

end OAI.NumberTheory.Transcendence.Schanuel.GridAction
end

end

/-!
# Lifts of dyadic grid points

Rescaling integer coordinates by powers of two converts convergence on the
grid into convergence of complex displacements.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GridAction

open Filter Topology

/-- Vector of integer pixel coordinates. -/
abbrev GridPoint (ι : Type) := ι ⊕ ι → ℤ

variable {ι : Type} {b : ℕ}

/-- ThermalReg to bus labels. -/
def post (b : ℕ) : GridPoint ι →+ ComplexDigits b ι where
  toFun z := (ComplexDigits.bits b ι).symm (fun i => (z i : Bits b))
  map_zero' := by ext i <;> simp [ComplexDigits.bits_symm_apply]
  map_add' z z' := by rw [← map_add]; simp; rfl

lemma post_bits (z : GridPoint ι) :
    ComplexDigits.bits b ι (post b z) = fun i => (z i : Bits b) :=
  AddEquiv.apply_symm_apply _ _

/-- Unsigned representative. -/
def raw (x : ComplexDigits b ι) : GridPoint ι := fun i => (ComplexDigits.bits b ι x i).val

lemma post_raw (x : ComplexDigits b ι) : post b (raw x) = x := by
  apply (ComplexDigits.bits b ι).injective
  rw [post_bits]
  funext i
  simp [raw]

/-- Physical value with mesh 2⁻ⁿ. -/
def phys (n : ℕ) : GridPoint ι →+ (ι → ℂ) where
  toFun z := (ComplexDigits.parts ι).symm (fun i => z i / (2 : ℝ) ^ n)
  map_zero' := by
    rw [← map_zero (ComplexDigits.parts ι).symm]
    simp; rfl
  map_add' z z' := by rw [← map_add]; simp [add_div]; rfl

lemma phys_coord (n) (z : GridPoint ι) (i) :
    ComplexDigits.parts ι (phys n z) i = z i / (2 : ℝ) ^ n :=
  congrFun ((ComplexDigits.parts ι).apply_symm_apply _) i

/-- Physical value with mesh 2⁻ⁿ. -/
def loc (n : ℕ) (x : ComplexDigits b ι) : ι → ℂ :=
  phys n (raw x)

lemma loc_value (n) (x : ComplexDigits b ι) :
    loc n x = (2 ^ n : ℝ)⁻¹ • ComplexDigits.value x := by
  apply (ComplexDigits.parts ι).injective
  rw [map_smul, ComplexDigits.parts_value]
  funext i
  rw [loc, phys_coord, Pi.smul_apply, smul_eq_mul]
  simp [raw, Chip.value, div_eq_inv_mul]

lemma continuous_parts : Continuous (ComplexDigits.parts ι) := by
  refine continuous_pi fun i => ?_
  cases i <;> simp <;> fun_prop

lemma continuous_parts_symm : Continuous (ComplexDigits.parts ι).symm := by
  refine continuous_pi fun i => ?_
  simp [ComplexDigits.parts_symm]
  simp_rw [Complex.mk_eq_add_mul_I]
  fun_prop

lemma tendsto_via_parts {x : ℕ → ι → ℂ} {v : ι → ℂ} :
    Tendsto x gridFilter (𝓝 v) ↔ ∀ i,
      Tendsto (fun n => ComplexDigits.parts ι (x n) i) gridFilter (𝓝 (ComplexDigits.parts ι v i)) := by
  refine ⟨fun h => tendsto_pi_nhds.mp ((continuous_parts.tendsto _).comp h), fun h => ?_⟩
  simpa [Function.comp_def] using
    (continuous_parts_symm.tendsto _).comp
      (tendsto_pi_nhds.mpr h)

lemma tendsto_phys {z : ℕ → GridPoint ι} {v : ι → ℂ} :
    Tendsto (fun n => phys n (z n)) gridFilter (𝓝 v) ↔ ∀ i,
      Tendsto (fun n => z n i / (2 : ℝ)^n) gridFilter (𝓝 (ComplexDigits.parts ι v i)) := by
  simp only [tendsto_via_parts, phys_coord]

def Fits (r : ℕ) (z : GridPoint ι) : Prop :=
  ∀ i, |z i| ≤ r

lemma fits_sub_raw (x y : ComplexDigits b ι) : Fits (2^b) (raw x - raw y) := by
  intro i
  rw [Pi.sub_apply, abs_le]
  unfold raw
  have := ZMod.val_lt (ComplexDigits.bits b ι x i)
  have := ZMod.val_lt (ComplexDigits.bits b ι y i)
  omega

lemma fits_div {n k : ℕ} {z : GridPoint ι} :
    Fits (2 ^ (n + k)) z ↔ ∀ i, |z i / (2 : ℝ)^n| ≤ 2^k := by
  apply forall_congr'
  intro i
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 2^n by positivity),
    div_le_iff₀ (by positivity), mul_comm, ← pow_add]
  norm_cast

lemma fits_div_sub {n k : ℕ} {z : GridPoint ι} (hk : k ≤ n) :
    Fits (2 ^ (n - k)) z ↔ ∀ i, |z i / (2 : ℝ)^n| ≤ (2^k)⁻¹ := by
  apply forall_congr'
  intro i
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 2^n by positivity),
    div_le_iff₀ (by positivity), mul_comm, ← pow_sub₀ 2 (by norm_num) hk]
  norm_cast

lemma fits_of_tendsto_zero [Finite ι] {z : ℕ → GridPoint ι}
    (h : Tendsto (fun n => phys n (z n)) gridFilter (𝓝 0)) (k : ℕ) :
    ∀ᶠ n in gridFilter, Fits (2 ^ (n - k)) (z n) := by
  have ge : ∀ᶠ n in gridFilter, k ≤ n := (eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop
  have small : ∀ᶠ n in gridFilter, ∀ i, |z n i / (2 : ℝ)^n| ≤ (2^k)⁻¹ := by
    refine eventually_all.mpr fun i => ?_
    have hh := (tendsto_phys.mp h i).abs
    rw [map_zero, Pi.zero_apply, abs_zero] at hh
    exact hh.eventually (ge_mem_nhds (by positivity))
  exact (ge.and small).mono fun _ e => (fits_div_sub e.1).mpr e.2

lemma fits_of_tendsto [Finite ι] {z : ℕ → GridPoint ι} {v : ι → ℂ}
    (h : Tendsto (fun n => phys n (z n)) gridFilter (𝓝 v))
    {k : ℕ → ℕ} (hk : Tendsto k gridFilter atTop) :
    ∀ᶠ n in gridFilter, Fits (2 ^ (n + k n)) (z n) := by
  have hk' := (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).comp hk
  simp_rw [fits_div]
  refine eventually_all.mpr fun i => ?_
  obtain ⟨c,hc⟩ := exists_gt |ComplexDigits.parts ι v i|
  exact (((tendsto_phys.mp h i).abs.eventually (ge_mem_nhds hc)).and
    (hk'.eventually (eventually_ge_atTop c))).mono fun _ e => le_trans e.1 e.2

lemma converge_of_fits {z : ℕ → GridPoint ι} {k : ℕ}
    (h : ∀ᶠ n in gridFilter, Fits (2 ^ (n + k)) (z n)) :
    ∃ v, Tendsto (fun n => phys n (z n)) gridFilter (𝓝 v) := by
  have each (i) : ∃ c, Tendsto (fun n => z n i / (2 : ℝ)^n) gridFilter (𝓝 c) := by
    obtain ⟨c, -, hc⟩ := isCompact_iff_ultrafilter_le_nhds.mp
      (isCompact_Icc (a := -(2^k)) (b := 2^k))
      (Ultrafilter.map (fun n => z n i / (2 : ℝ)^n) (hyperfilter ℕ))
      (le_principal_iff.mpr (h.mono fun _ e => abs_le.mp (fits_div.mp e i)))
    exact ⟨c,hc⟩
  choose c hc using each
  refine ⟨(ComplexDigits.parts ι).symm c, tendsto_phys.mpr ?_⟩
  simpa using hc

lemma vanish_of_fits {z : ℕ → GridPoint ι} {k : ℕ → ℕ}
    (hk : Tendsto k gridFilter atTop) (kle : ∀ᶠ n in gridFilter, k n ≤ n)
    (h : ∀ᶠ n in gridFilter, Fits (2 ^ (n - k n)) (z n)) :
    Tendsto (fun n => phys n (z n)) gridFilter (𝓝 0) := by
  rw [tendsto_phys, map_zero]
  intro i
  rw [Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (.of_forall fun _ => abs_nonneg _)
    ((kle.and h).mono fun _ e => (fits_div_sub e.1).mp e.2 i)
    (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp hk))

section Edge

variable {A : ℕ → Type} [∀ n, Alphabet (A n)]

private lemma fair_bits [Finite ι] {b : ℕ → ℕ} {f : ∀ n, A n → ComplexDigits (b n) ι}
    (hf : ∀ᶠ n in gridFilter, Fair (f n)) (i) :
    ∀ᶠ n in gridFilter, Fair (fun x => ComplexDigits.bits (b n) ι (f n x) i) :=
  hf.mono fun _ hn => (Fair.eval i).comp ((Fair.equivalence (ComplexDigits.bits _ _).toEquiv).comp hn)

lemma zone_straight [Finite ι] {b r : ℕ → ℕ} (h : SmallBoundary b r)
    {f : ∀ n, A n → ComplexDigits (b n) ι} (hf : ∀ᶠ n in gridFilter, Fair (f n)) :
    ∀ᶠ x in germ A, ∀ᶠ n in gridFilter, ∀ z, Fits (r n) z →
      post (b n) z = f n (x.1 n) - f n (x.2 n) →
      raw (f n (x.1 n)) - raw (f n (x.2 n)) = z := by
  filter_upwards [eventually_all.mpr (fun i => h.straight (fair_bits hf i))] with x hx
  filter_upwards [eventually_all.mpr hx] with n hn z hz e
  funext i
  apply hn i _ (hz i)
  rw [← Pi.sub_apply, ← map_sub, ← e, post_bits]

lemma zone_wrap [Finite ι] {b r : ℕ → ℕ} (h : SmallBoundary b r)
    {f g : ∀ n, A n → ComplexDigits (b n) ι}
    (hf : ∀ᶠ n in gridFilter, Fair (f n)) (hg : ∀ᶠ n in gridFilter, Fair (g n)) :
    ∀ᶠ x in germ A, ∀ᶠ n in gridFilter, ∀ z z',
      Fits (r n) z → Fits (r n) z' →
      post (b n) z = f n (x.1 n) - g n (x.1 n) →
      post (b n) z' = f n (x.2 n) - g n (x.2 n) →
      raw (f n (x.1 n)) - raw (g n (x.1 n)) - z =
        raw (f n (x.2 n)) - raw (g n (x.2 n)) - z' := by
  filter_upwards [eventually_all.mpr
    (fun i => h.wrap_eq (fair_bits hf i) (fair_bits hg i))] with x hx
  filter_upwards [eventually_all.mpr hx] with n hn z z' hz hz' e e'
  funext i
  apply hn i _ _ (hz i) (hz' i)
  · rw [← Pi.sub_apply, ← map_sub, ← e, post_bits]
  · rw [← Pi.sub_apply, ← map_sub, ← e', post_bits]

lemma straight [Finite ι] {b : ℕ → ℕ} (h : Tendsto (fun n => b n - n) gridFilter atTop)
    {f : ∀ n, A n → ComplexDigits (b n) ι} (hf : ∀ᶠ n in gridFilter, Fair (f n)) :
    ∀ᶠ x in germ A, ∀ (z : ℕ → GridPoint ι) v,
      Tendsto (fun n => phys n (z n)) gridFilter (𝓝 v) →
      (∀ᶠ n in gridFilter, post (b n) (z n) = f n (x.1 n) - f n (x.2 n)) →
      ∀ᶠ n in gridFilter, raw (f n (x.1 n)) - raw (f n (x.2 n)) = z n := by
  let t n := (b n - n) / 2
  have ht : Tendsto t gridFilter atTop := tendsto_atTop.2 fun k =>
    (tendsto_atTop.1 h (2*k)).mono fun n hn => by dsimp [t]; omega
  have hgap : Tendsto (fun n => b n - (n + t n)) gridFilter atTop :=
    tendsto_atTop_mono (fun n => by dsimp [t]; omega) ht
  filter_upwards [zone_straight (SmallBoundary.pow hgap) hf] with x hx z v hz e
  filter_upwards [hx, fits_of_tendsto hz ht, e] with n hn hr hp
  exact hn _ hr hp

end Edge

def chop (x : ι → ℂ) : GridPoint ι :=
  fun i => ⌊ComplexDigits.parts ι x i⌋

lemma post_chop (x : ι → ℂ) : post b (chop x) = ComplexDigits.rd b x := by
  apply (ComplexDigits.bits b ι).injective
  rw [post_bits, ComplexDigits.bits_rd]
  rfl

lemma chop_limit (x : ℕ → ι → ℂ) :
    Tendsto (fun n => (2 ^ n : ℝ)⁻¹ • x n - phys n (chop (x n))) gridFilter (𝓝 0) := by
  rw [tendsto_via_parts, map_zero]
  intro i
  simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    phys_coord, chop, Pi.zero_apply, ← div_eq_inv_mul, ← sub_div]
  have van : Tendsto (fun n => 1 / (2 : ℝ)^n) gridFilter (𝓝 0) :=
    (tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))).mono_left Nat.hyperfilter_le_atTop
  refine squeeze_zero
    (fun _ => div_nonneg (sub_nonneg.mpr (Int.floor_le _)) (by positivity))
    (fun _ => div_le_div_of_nonneg_right ?_ (by positivity)) van
  exact (Int.fract_lt_one _).le

end OAI.NumberTheory.Transcendence.Schanuel.GridAction
