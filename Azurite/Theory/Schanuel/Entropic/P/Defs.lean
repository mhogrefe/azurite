/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Entropic/P/Defs.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Geometry.Convex.ConvexSpace.Module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Azurite.Theory.Schanuel.MixedTate.Interpolation.Law

set_option linter.all false -- as in the upstream build

/-!
# Finite Shannon entropy

For `Entropic`, extending `Law` (expectation, product, iid etc., on Mathlib's
simplex) with an entropy calculus for joint laws of finite-valued observations of a
finite-support random variable. Same basic entropy as the released Matrix proofs
(`ComplexFiniteEntropy` etc.), including chain rule as there; we give the arguments
here as we need entropy on arbitrary alphabets (bins, real-valued observations,
varying labels that live in large spaces) rather than finite types.

* Law notation: `μ.avg f`, `μ.prob (fun x => ...)`, `μ.map X`.
* Nat-log entropies: `μ.ent`, `μ.H X`, `μ.CE X Y` (X given Y), `μ.MI X Y`,
  `μ.CMI X Y Z` (X and Y given Z).
* Joint observation notation `X ⊔ᵣ Y` (pairs), right associative.
* `μ.Reads X Y`: Y determined by X on support.
* `μ.cond X a`: law given X=a; defaults to μ if probability zero.
* Structural lemmas include `CE_eq_avg`, `CE_mono`, `CE_anti`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Interpolation

open Finset

variable {Ω A B C D : Type*} (μ : Law Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C)

/-- Pair of observations. -/
def Law.pair : Ω → A × B :=
  fun ω => (X ω, Y ω)

scoped infixr:68 " ⊔ᵣ " => Law.pair

namespace Law

@[simp] theorem pair_apply (ω : Ω) : (X ⊔ᵣ Y) ω = (X ω, Y ω) := rfl

/-- On support, X determines Y. -/
def Reads : Prop :=
  ∀ ⦃s⦄, s ∈ μ.supp → ∀ ⦃t⦄, t ∈ μ.supp → X s = X t → Y s = Y t

open Classical in
/-- Conditional law given X=a, or μ if zero probability. -/
def cond (a : A) : Law Ω :=
  if h : 0 < μ.prob (fun s => X s = a) then μ.given _ h else μ

/-- Shannon entropy. -/
def ent : ℝ := μ.avg fun s => -Real.log (μ.weight s)

/-- Entropy of an observation. -/
def H : ℝ := (μ.map X).ent

/-- Conditional entropy of X given Y. -/
def CE : ℝ := μ.H (X ⊔ᵣ Y) - μ.H Y

/-! ## Determination -/

section Reads

variable {μ X Y Z}

theorem Reads.trans (h : μ.Reads X Y) (k : μ.Reads Y Z) : μ.Reads X Z :=
  fun _ hs _ ht e => k hs ht (h hs ht e)

theorem Reads.fst : μ.Reads (X ⊔ᵣ Y) X :=
  fun _ _ _ _ e => congrArg Prod.fst e

theorem Reads.snd : μ.Reads (X ⊔ᵣ Y) Y :=
  fun _ _ _ _ e => congrArg Prod.snd e

theorem Reads.pair (h : μ.Reads X Y) (k : μ.Reads X Z) : μ.Reads X (Y ⊔ᵣ Z) :=
  fun _ hs _ ht e => Prod.ext (h hs ht e) (k hs ht e)

theorem Reads.swap : μ.Reads (X ⊔ᵣ Y) (Y ⊔ᵣ X) :=
  .pair .snd .fst

theorem Reads.id : μ.Reads id X :=
  fun _ _ _ _ e => congrArg X e

theorem Reads.factors (h : μ.Reads X Y) : ∃ f : A → B, ∀ s ∈ μ.supp, Y s = f (X s) := by
  have h₀ (a : A) : ∃ b, ∀ s ∈ μ.supp, X s = a → Y s = b := by
    by_cases e : ∃ s ∈ μ.supp, X s = a
    · obtain ⟨t, ht, rfl⟩ := e
      exact ⟨Y t, fun _ hs => h hs ht⟩
    · obtain ⟨t,_⟩ := μ.nonempty
      exact ⟨Y t, fun s hs he => (e ⟨s,hs,he⟩).elim⟩
  choose f hf using h₀
  exact ⟨f, fun s hs => hf _ s hs rfl⟩

end Reads

/-! ## Conditioning -/

theorem mem_map {s : Ω} (hs : s ∈ μ.supp) : X s ∈ (μ.map X).supp :=
  mem_supp_map.mpr ⟨s, hs, rfl⟩

theorem map_pos {s : Ω} (hs : s ∈ μ.supp) : 0 < (μ.map X).weight (X s) :=
  mem_supp_pos.mp (μ.mem_map X hs)

section Cond

variable {μ X} {a : A} {s : Ω}

theorem cond_pos (ha : a ∈ (μ.map X).supp) : 0 < μ.prob (fun s => X s = a) := by
  rw [← weight_map]
  exact mem_supp_pos.mp ha

theorem cond_eq_given (ha : a ∈ (μ.map X).supp) :
    μ.cond X a = μ.given (fun s => X s = a) (cond_pos ha) :=
  dite_eq_left _

theorem mem_supp_cond (ha : a ∈ (μ.map X).supp) :
    s ∈ (μ.cond X a).supp ↔ s ∈ μ.supp ∧ X s = a := by
  rw [cond_eq_given ha, mem_supp_given]

theorem mem_cond (μ : Law Ω) (X : Ω → A) (hs : s ∈ μ.supp) :
    s ∈ (μ.cond X (X s)).supp :=
  (mem_supp_cond (μ.mem_map X hs)).mpr ⟨hs, rfl⟩

theorem weight_zero (hs : s ∉ μ.supp) : μ.weight s = 0 :=
  not_not.mp (mt mem_supp.mpr hs)

end Cond

theorem mul_weight_cond [DecidableEq A] (a : A) (s : Ω) :
    (μ.map X).weight a * (μ.cond X a).weight s = if X s = a then μ.weight s else 0 := by
  by_cases ha : a ∈ (μ.map X).supp
  · rw [cond_eq_given ha, weight_given, weight_map, mul_div_cancel₀ _ (cond_pos ha).ne']
  · rw [weight_zero ha, zero_mul]
    split
    · rename_i h; subst a
      exact (weight_zero (mt (mem_map μ X) ha)).symm
    · rfl

theorem bind_cond : (μ.map X).bind (μ.cond X) = μ := by
  classical
  ext s
  simp only [weight_bind, avg, smul_eq_mul, mul_weight_cond, sum_ite_eq]
  split
  · rfl
  · rename_i h
    exact (weight_zero (mt (mem_map μ X) h)).symm

theorem disintegrate {M : Type*} [AddCommMonoid M] [Module ℝ M] (f : A → Ω → M) :
    (μ.map X).avg (fun a => (μ.cond X a).avg (f a)) = μ.avg (fun s => f (X s) s) := by
  conv => rhs; rw [← bind_cond μ X, avg_bind]
  exact avg_congr fun a ha => avg_congr fun s hs => by rw [((mem_supp_cond ha).mp hs).2]

theorem weight_pair (a : A) (b : B) :
    (μ.map (X ⊔ᵣ Y)).weight (a,b) =
    (μ.map Y).weight b * ((μ.cond Y b).map X).weight a := by
  classical
  rw [weight_map, prob_eq]
  refine (disintegrate μ Y (fun c s => if (X s,c) = (a,b) then (1 : ℝ) else 0)).symm.trans ?_
  rw [← smul_eq_mul, ← avg_ite_eq _ b (fun c => ((μ.cond Y c).map X).weight a)]
  refine avg_congr fun c _ => ?_
  split
  · rename_i h; subst c
    rw [weight_map, prob_eq]
    simp
  · rename_i h
    simp [h]

/-! ## Unconditional entropy -/

theorem weight_le_one (s : Ω) : μ.weight s ≤ 1 := by
  rw [← prob_eq_weight]
  exact prob_le_one ..

theorem ent_nonneg : 0 ≤ μ.ent :=
  μ.avg_nonneg fun s _ => neg_nonneg.mpr (Real.log_nonpos (μ.nonneg s) (μ.weight_le_one s))

theorem H_nonneg : 0 ≤ μ.H X := (μ.map X).ent_nonneg

/-- Coding bound (Gibbs inequality). `q` only need be a sub-probability on the support. -/
theorem gibbs (q : Ω → ℝ) (pos : ∀ s ∈ μ.supp, 0 < q s)
    (hsum : ∑ s ∈ μ.supp, q s ≤ 1) :
    μ.ent ≤ μ.avg (fun s => -Real.log (q s)) := by
  rw [← sub_nonpos, ent, ← avg_sub]
  calc
    _ ≤ ∑ s ∈ μ.supp, (q s - μ.weight s) := by
      apply sum_le_sum
      intro s hs
      dsimp only
      rw [smul_eq_mul, neg_sub_neg, ← Real.log_div (pos s hs).ne' (mem_supp.mp hs)]
      have hp := mem_supp_pos.mp hs
      refine (mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (pos s hs) hp)) hp.le).trans_eq ?_
      rw [mul_sub, mul_div_cancel₀ _ hp.ne', mul_one]
    _ ≤ 0 := by rwa [sum_sub_distrib, μ.total, sub_nonpos]

theorem cross_entropy (ν : Law Ω) (h : μ.supp ⊆ ν.supp) :
    μ.ent ≤ μ.avg (fun s => -Real.log (ν.weight s)) :=
  μ.gibbs _ (fun _ hs => mem_supp_pos.mp (h hs)) <|
    (sum_le_sum_of_subset_of_nonneg h (fun s _ _ => ν.nonneg s)).trans_eq ν.total

theorem H_eq_avg : μ.H X = μ.avg (fun s => -Real.log ((μ.map X).weight (X s))) :=
  avg_map ..

theorem H_cross_entropy (ν : Law A) (h : ∀ s ∈ μ.supp, X s ∈ ν.supp) :
    μ.H X ≤ μ.avg (fun s => -Real.log (ν.weight (X s))) := by
  refine ((μ.map X).cross_entropy ν ?_).trans_eq (avg_map ..)
  intro a ha
  obtain ⟨s,hs,rfl⟩ := mem_supp_map.mp ha
  exact h s hs

theorem H_id : μ.H id = μ.ent := congrArg ent μ.map_id

theorem H_map (Y : A → B) :
    (μ.map X).H Y = μ.H (Y ∘ X) := by rw [H, H, map_map]; rfl

theorem ent_le_log_card : μ.ent ≤ Real.log #μ.supp := by
  classical
  refine (μ.cross_entropy (uniformOn μ.supp μ.nonempty) (by simp)).trans (μ.avg_le ?_)
  intro s hs
  rw [weight_uniformOn, ite_eq_left hs, Real.log_inv, neg_neg]

theorem ent_le_of_card {r : ℝ} (h : (#μ.supp : ℝ) ≤ Real.exp r) :
    μ.ent ≤ r :=
  μ.ent_le_log_card.trans ((Real.log_le_iff_le_exp
    (by exact_mod_cast card_pos.mpr μ.nonempty)).mpr h)

theorem H_le_log_card : μ.H X ≤ Real.log #(μ.map X).supp := (μ.map X).ent_le_log_card

theorem H_le_of_card {r : ℝ} (h : (#(μ.map X).supp : ℝ) ≤ Real.exp r) :
    μ.H X ≤ r := (μ.map X).ent_le_of_card h

theorem supp_map_subset {t : Finset A} (h : ∀ s ∈ μ.supp, X s ∈ t) : (μ.map X).supp ⊆ t := by
  intro a ha
  obtain ⟨s,hs,rfl⟩ := mem_supp_map.mp ha
  exact h s hs

theorem H_le_log_card_of_mem (t : Finset A) (h : ∀ s ∈ μ.supp, X s ∈ t) :
    μ.H X ≤ Real.log #t :=
  (μ.H_le_log_card X).trans <| Real.log_le_log
    (by exact_mod_cast card_pos.mpr (μ.map X).nonempty)
    (by exact_mod_cast card_le_card (μ.supp_map_subset X h))

theorem H_le_of_mem {r : ℝ} (t : Finset A) (ht : (#t : ℝ) ≤ Real.exp r)
    (h : ∀ s ∈ μ.supp, X s ∈ t) : μ.H X ≤ r :=
  μ.H_le_of_card X ((Nat.cast_le.mpr (card_le_card (μ.supp_map_subset X h))).trans ht)

theorem H_le_log_fintype [Fintype A] : μ.H X ≤ Real.log (Fintype.card A) :=
  μ.H_le_log_card_of_mem X univ (fun _ _ => mem_univ _)

theorem H_const (a : A) : μ.H (fun _ => a) = 0 := by
  refine le_antisymm (μ.H_le_of_mem _ {a} (by simp) (fun _ _ => mem_singleton_self _)) (μ.H_nonneg _)

theorem ent_uniformOn (t : Finset A) (ht : t.Nonempty) :
    (uniformOn t ht).ent = Real.log #t := by
  classical
  refine (avg_congr ?_).trans ((uniformOn t ht).avg_const _)
  intro a ha
  rw [supp_uniformOn] at ha
  rw [weight_uniformOn, ite_eq_left ha, Real.log_inv, neg_neg]

theorem ent_uniform [Fintype A] [Nonempty A] : (uniform A).ent = Real.log (Fintype.card A) :=
  ent_uniformOn ..

section
variable {μ X Y}

theorem H_mono (h : μ.Reads Y X) : μ.H X ≤ μ.H Y := by
  rw [H_eq_avg, H_eq_avg]
  refine μ.avg_mono fun s hs => neg_le_neg (Real.log_le_log (μ.map_pos Y hs) ?_)
  rw [weight_map, weight_map]
  exact μ.prob_mono fun t ht => h ht hs

theorem H_eq (h : μ.Reads Y X) (k : μ.Reads X Y) :
    μ.H X = μ.H Y :=
  le_antisymm (H_mono h) (H_mono k)

theorem H_congr {W : Ω → A} (h : ∀ s ∈ μ.supp, X s = W s) :
    μ.H X = μ.H W :=
  congrArg ent (map_congr h)

end

theorem H_pair_comm : μ.H (X ⊔ᵣ Y) = μ.H (Y ⊔ᵣ X) :=
  H_eq .swap .swap

theorem H_pair_assoc : μ.H ((X ⊔ᵣ Y) ⊔ᵣ Z) = μ.H (X ⊔ᵣ Y ⊔ᵣ Z) :=
  H_eq
    (.pair (.pair .fst (.trans .snd .fst)) (.trans .snd .snd))
    (.pair (.trans .fst .fst) (.pair (.trans .fst .snd) .snd))

theorem H_le_ent : μ.H X ≤ μ.ent :=
  (H_mono .id).trans_eq μ.H_id

/-! ## Conditional entropy -/

theorem CE_eq_avg_log : μ.CE X Y = μ.avg
    (fun s => -Real.log (((μ.cond Y (Y s)).map X).weight (X s))) := by
  rw [CE, H_eq_avg, H_eq_avg, ← avg_sub]
  refine avg_congr fun s hs => ?_
  rw [pair_apply, weight_pair,
    Real.log_mul (μ.map_pos Y hs).ne' (map_pos _ X (μ.mem_cond Y hs)).ne']
  ring

theorem CE_eq_avg : μ.CE X Y = (μ.map Y).avg (fun b => (μ.cond Y b).H X) := by
  simp only [CE_eq_avg_log, H_eq_avg]
  exact (μ.disintegrate Y
    (fun b s => -Real.log (((μ.cond Y b).map X).weight (X s)))).symm

theorem CE_eq_avg' : μ.CE X Y = μ.avg (fun s => (μ.cond Y (Y s)).H X) := by
  rw [CE_eq_avg, avg_map]

theorem CE_cross_entropy (ν : B → Law A) (h : ∀ s ∈ μ.supp, X s ∈ (ν (Y s)).supp) :
    μ.CE X Y ≤ μ.avg (fun s => -Real.log ((ν (Y s)).weight (X s))) := by
  rw [CE_eq_avg, ← μ.disintegrate Y (fun b s => -Real.log ((ν b).weight (X s)))]
  refine avg_mono _ fun b hb => H_cross_entropy _ X (ν b) (fun s hs => ?_)
  obtain ⟨h₀,rfl⟩ := (mem_supp_cond hb).mp hs
  exact h s h₀

theorem CE_le_H : μ.CE X Y ≤ μ.H X := by
  rw [H_eq_avg]
  exact μ.CE_cross_entropy X Y (fun _ => μ.map X) (fun _ hs => μ.mem_map X hs)

section
variable {μ X Y Z}

/-- Conditioning on more can only lower the conditional entropy. -/
theorem CE_anti (h : μ.Reads Y Z) : μ.CE X Y ≤ μ.CE X Z := by
  obtain ⟨f,hf⟩ := h.factors
  refine (μ.CE_cross_entropy X Y (fun b => (μ.cond Z (f b)).map X) ?_).trans_eq ?_
  · intro s hs
    rw [← hf s hs]
    exact mem_map _ X (μ.mem_cond Z hs)
  · rw [CE_eq_avg_log]
    exact avg_congr fun s hs => by rw [hf s hs]

theorem CE_mono' (h : μ.Reads (Y ⊔ᵣ Z) X) : μ.CE X Z ≤ μ.CE Y Z :=
  sub_le_sub (H_mono (.pair h .snd)) le_rfl

theorem CE_mono (h : μ.Reads Y X) : μ.CE X Z ≤ μ.CE Y Z :=
  CE_mono' (.trans .fst h)

end

theorem H_pair : μ.H (X ⊔ᵣ Y) = μ.CE X Y + μ.H Y :=
  (sub_add_cancel _ _).symm

theorem CE_pair : μ.CE (X ⊔ᵣ Y) Z = μ.CE X (Y ⊔ᵣ Z) + μ.CE Y Z := by
  rw [CE, CE, CE, H_pair_assoc, sub_add_sub_cancel]

theorem H_pair_le : μ.H (X ⊔ᵣ Y) ≤ μ.H X + μ.H Y := by
  rw [H_pair]
  gcongr
  exact CE_le_H ..

theorem CE_triangle : μ.CE X Z ≤ μ.CE X Y + μ.CE Y Z := by
  calc
    _ ≤ μ.CE (X ⊔ᵣ Y) Z := CE_mono .fst
    _ = _ := μ.CE_pair X Y Z
    _ ≤ _ := add_le_add (CE_anti .fst) le_rfl

/-! ## Mutual information -/

/-! ## Extending by kernels -/

section Extend
variable (p : Ω → Law A)

/-- Joint law of a sample and a downstream draw. Marginalizing out the sample gives `bind`. -/
def addVar : Law (Ω × A) :=
  μ.bind fun s => (p s).map (Prod.mk s)

theorem avg_addVar {M : Type*} [AddCommMonoid M] [Module ℝ M] (f : Ω × A → M) :
    (μ.addVar p).avg f = μ.avg (fun s => (p s).avg (fun a => f (s,a))) := by
  simp [addVar]

theorem map_fst_addVar : (μ.addVar p).map Prod.fst = μ :=
  ext_avg fun _ => by simp [avg_addVar]

theorem weight_addVar (z : Ω × A) :
    (μ.addVar p).weight z = μ.weight z.1 * (p z.1).weight z.2 := by
  classical
  rcases z with ⟨s,a⟩
  rw [weight_eq, avg_addVar, ← smul_eq_mul, ← avg_ite_eq μ s (fun t => (p t).weight a)]
  refine avg_congr fun t _ => ?_
  by_cases h : t = s
  · rw [h]
    simp [weight_eq]
  · simp [h]

theorem cond_addVar {s : Ω} (hs : s ∈ μ.supp) :
    (μ.addVar p).cond Prod.fst s = (p s).map (Prod.mk s) := by
  classical
  ext ⟨t,a⟩
  apply mul_left_cancel₀ (mem_supp.mp hs)
  have e := mul_weight_cond (μ.addVar p) Prod.fst s (t,a)
  rw [map_fst_addVar, weight_addVar] at e
  rw [e, weight_map]
  by_cases h : t = s
  · simp [h]
  · simp [h, Ne.symm h, prob]

theorem CE_addVar (F : Ω × A → B) :
    (μ.addVar p).CE F Prod.fst = μ.avg (fun s => (p s).H (fun a => F (s,a))) := by
  rw [CE_eq_avg, map_fst_addVar]
  exact avg_congr fun s hs => by rw [cond_addVar μ p hs, H_map]; rfl

theorem ent_addVar :
    (μ.addVar p).ent = μ.ent + μ.avg (fun s => (p s).ent) := by
  let v := μ.addVar p
  change v.ent = _
  rw [← v.H_id, show id = Prod.fst ⊔ᵣ Prod.snd from rfl, H_pair_comm, H_pair]
  unfold v
  rw [CE_addVar, H, map_fst_addVar, add_comm]
  exact congrArg (_ + ·) (avg_congr fun _ _ => H_id _)

theorem ent_prod (ν : Law A) :
    (μ.prod ν).ent = μ.ent + ν.ent := by
  change (μ.addVar (fun _ => ν)).ent = _
  rw [ent_addVar, avg_const]

end Extend

/-! ## Products -/

theorem map_fst_prod (ν : Law A) : (μ.prod ν).map Prod.fst = μ :=
  μ.map_fst_addVar _

theorem map_snd_prod (ν : Law A) : (μ.prod ν).map Prod.snd = ν :=
  ext_avg fun _ => by simp [avg_prod]

variable {ι : Type*} [Fintype ι] {T : ι → Type*}

private theorem cross_pi (v : Law (∀ i, T i)) (p : ∀ i, Law (T i))
    (h : ∀ i, v.map (fun x => x i) = p i) :
    v.avg (fun x => -Real.log ((pi p).weight x)) = ∑ i, (p i).ent := by
  calc
    _ = v.avg (fun x => ∑ i, -Real.log ((p i).weight (x i))) := by
      refine avg_congr fun x hx => ?_
      rw [weight_pi, Real.log_prod, sum_neg_distrib]
      exact fun i _ => by rw [← h i]; exact mem_supp.mp (mem_map _ _ hx)
    _ = _ := by
      rw [avg_sum]
      exact sum_congr rfl fun i _ => by rw [← h i, ent, avg_map]

theorem ent_pi (p : ∀ i, Law (T i)) : (pi p).ent = ∑ i, (p i).ent :=
  cross_pi _ p (pi_proj p)

theorem ent_iid (n : ℕ) : (μ.iid n).ent = n * μ.ent := by
  simp [iid, ent_pi]

theorem H_pi_le (F : Ω → ∀ i, T i) :
    μ.H F ≤ ∑ i, μ.H (fun s => F s i) := by
  let p i := μ.map (fun s => F s i)
  refine (cross_entropy (μ.map F) (pi p) ?_).trans_eq (cross_pi _ p (fun _ => map_map ..))
  intro x hx
  obtain ⟨s,hs,rfl⟩ := mem_supp_map.mp hx
  exact mem_supp_pi.mpr fun _ => mem_map _ _ hs

end Law
end OAI.NumberTheory.Transcendence.MixedTate.Interpolation
