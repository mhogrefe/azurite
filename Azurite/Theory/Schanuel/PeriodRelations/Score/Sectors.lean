/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/PeriodRelations/Score/Sectors.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Tensor.Flat.Profile

set_option linter.all false -- as in the upstream build

section

/-!
# Cold score extension of a plane price

Towards Schanuel, following MH §B7 “Scored tensors and the cold wire”.
Here we extend the Tensor.Flat.Profile API for scores.

Scores on a tensor format are just a function of the index. We
particularly want scores that are sums of per-leg contributions
(`IsScore`). For flexibility some definitions don't require `IsScore`.

Main prices:

* `rate`: exponential units, like Profile's `ρ`. Pairing be much less
  than one even on nonzero tensors (negative scores).
* `fee`: evaluated on **nonzero** tensors, the natural logarithm,
  i.e. MH's H⁎.

Scores are in nats. Beware `Profile.log` in bits.
`Profile.overhead` on a finite set of sites is the temperature/width
parameter, i.e. price in bits of one shared bit. So sharp (direct) sum
rules should use exponent inverse-overhead on exponential prices;
coarse sum incurs fee increment at most overhead × log (term count).

We formulate the sector supremum using all pure masks (and score lower
bounds on the mask's support) for simplicity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Score
open Tensor Tensor.Flat
open scoped Classical

variable {S X Y : Type}

/-! ### Scores -/

/-- Additive score: sum of per-site contributions (and a constant). -/
def IsScore (L : Layout S X) (s : X → ℝ) : Prop :=
  L.Pure (fun x => Multiplicative.ofAdd (s x))

/-- Scores at a power. -/
abbrev total (s : X → ℝ) (n : ℕ) : (Fin n → X) → ℝ := fun x => ∑ i, s (x i)

namespace IsScore

open Multiplicative
variable {L : Layout S X} {M : Layout S Y} {s : X → ℝ}

theorem const (L : Layout S X) (c : ℝ) : IsScore L (fun _ => c) :=
  L.pure_const _

theorem zero (L : Layout S X) : IsScore L 0 := const L 0

theorem of_at {a : S} (h : L.At a s) : IsScore L s :=
  (h.then_apply ofAdd).pure

theorem atom (a : S) (s : X → ℝ) : IsScore (Layout.atom a X) s :=
  of_at (Layout.at_atom a s)

theorem congr (hs : IsScore L s) {t} (h : ∀ x, s x = t x) : IsScore L t :=
  funext h ▸ hs

theorem add (hs : IsScore L s) {t} (ht : IsScore L t) :
    IsScore L (fun x => s x + t x) :=
  Layout.Pure.mul hs ht

theorem mul (hs : IsScore L s) (c : ℝ) : IsScore L (fun x => c * s x) :=
  Layout.Pure.hom hs
    (⟨⟨fun x => ofAdd (c * x.toAdd), by simp⟩, by simp [mul_add]⟩ :
      Multiplicative ℝ →* Multiplicative ℝ)

theorem neg (hs : IsScore L s) : IsScore L (fun x => -s x) :=
  (hs.mul (-1)).congr (fun _ => neg_one_mul _)

theorem sub (hs : IsScore L s) {t} (ht : IsScore L t) :
    IsScore L (fun x => s x - t x) :=
  (hs.add ht.neg).congr (fun _ => (sub_eq_add_neg _ _).symm)

theorem finset_sum {I : Type*} {B : Finset I} {t : I → X → ℝ}
    (h : ∀ i ∈ B, IsScore L (t i)) :
    IsScore L (fun x => ∑ i ∈ B, t i x) :=
  (Layout.pure_prod h).congr fun _ => by simp

theorem sum {I : Type*} [Fintype I] {t : I → X → ℝ}
    (h : ∀ i, IsScore L (t i)) :
    IsScore L (fun x => ∑ i, t i x) :=
  finset_sum (fun i _ => h i)

theorem pull (hs : IsScore L s) {f : Y → X} (hf : M.Local L f) :
    IsScore M (fun y => s (f y)) :=
  Layout.Pure.pull (T := fun x => ofAdd (s x)) hs hf

theorem prod (hs : IsScore L s) {t} (ht : IsScore M t) :
    IsScore (L.prod M) (fun z => s z.1 + t z.2) :=
  Layout.Pure.tmul hs ht

theorem pi {I : Type} [Fintype I] {A : I → Type} {D : ∀ i, Layout S (A i)}
    {u : ∀ i, A i → ℝ} (h : ∀ i, IsScore (D i) (u i)) :
    IsScore (Layout.pi D) (fun x => ∑ i, u i (x i)) :=
  sum fun i => (h i).pull (Layout.local_eval D i)

theorem pow (hs : IsScore L s) (n : ℕ) : IsScore (L.pow n) (total s n) :=
  pi fun _ => hs

theorem map (hs : IsScore L s) {S' : Type} (f : S → S') : IsScore (L.map f) s :=
  Layout.Pure.map hs f

theorem factor (hs : IsScore L s) (A : Finset S) (hA : L.supp ⊆ A) :
    ∃ c : ℝ, ∃ f : S → X → ℝ, (∀ a, L.At a (f a)) ∧
      ∀ x, s x = c + ∑ a ∈ A, f a x := by
  obtain ⟨c, f, hf, he⟩ := Layout.Pure.factor hs A hA
  refine ⟨c.toAdd, fun a x => (f a x).toAdd, hf, fun x => ?_⟩
  simpa using congrArg toAdd (he x)

end IsScore

/-! ### Rates -/

/-- A price witnessed by a pure mask and lower bound on its scores. -/
def Hit (v : Profile) (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ)
    (r : ℝ) : Prop :=
  ∃ (M : X → ℂ) (c : ℝ), L.Pure M ∧
    (∀ x, M x ≠ 0 → c ≤ s x) ∧ r = v.ρ L (T * M) * Real.exp c

/-- Organization of lower bounds on `rate`. -/
def Bid (v : Profile) (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ)
    (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ n : ℕ, 0 < n ∧ Hit v (L.pow n) (tpow T n) (total s n) (r ^ n)

/-- Exponential-unit cold price with scores. -/
def rate (v : Profile) (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ) : ℝ :=
  sSup {r | Bid v L T s r}

/-- Cold price with scores, for use on **nonzero** tensors.
In natural logarithmic units. -/
def fee (v : Profile) (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ) : ℝ :=
  Real.log (rate v L T s)

variable [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {v : Profile} {L : Layout Plane X} {T : X → ℂ} {s : X → ℝ} {r : ℝ}

lemma Hit.nonneg (h : Hit v L T s r) : 0 ≤ r := by
  obtain ⟨M, c, -, -, rfl⟩ := h
  exact mul_nonneg (v.nonneg ..) (Real.exp_pos _).le

lemma Hit.bound (h : Hit v L T s r) {b} (hb : ∀ x, T x ≠ 0 → s x ≤ b) :
    r ≤ v.ρ L T * Real.exp b := by
  obtain ⟨M, c, hM, hc, rfl⟩ := h
  by_cases hz : T * M = 0
  · rw [hz, v.zero, zero_mul]
    exact mul_nonneg (v.nonneg ..) (Real.exp_pos _).le
  obtain ⟨x, hx⟩ : ∃ x, (T * M) x ≠ 0 :=
    not_forall.mp fun e => hz (funext e)
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hx
  exact mul_le_mul (v.mono (Layout.res_mul _ hM))
    (Real.exp_le_exp.mpr ((hc x h2).trans (hb x h1)))
    (Real.exp_pos _).le (v.nonneg ..)

lemma Bid.bound (h : Bid v L T s r) {b} (hb : ∀ x, T x ≠ 0 → s x ≤ b) :
    r ≤ v.ρ L T * Real.exp b := by
  obtain ⟨hr,n,hn,hb'⟩ := h
  apply (pow_le_pow_iff_left₀ hr (mul_nonneg (v.nonneg ..) (Real.exp_pos _).le) hn.ne').mp
  rw [mul_pow, ← v.pow, ← Real.exp_natCast_mul]
  apply hb'.bound
  intro x hx
  simpa using (Finset.sum_le_sum fun i hi => hb _ (Finset.prod_ne_zero_iff.mp hx i hi))

lemma Hit.pi {I : Type} [Fintype I] {A : I → Type}
    [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {D : ∀ i, Layout Plane (A i)} {U : ∀ i, A i → ℂ} {t : ∀ i, A i → ℝ} {b : I → ℝ}
    (h : ∀ i, Hit v (D i) (U i) (t i) (b i)) :
    Hit v (Layout.pi D) (tpi U) (fun x => ∑ i, t i (x i)) (∏ i, b i) := by
  choose M c hM hc he using h
  refine ⟨tpi M, ∑ i, c i, Layout.pure_tpi hM, fun x hx => ?_, ?_⟩
  · exact Finset.sum_le_sum fun i hi => hc i _ (Finset.prod_ne_zero_iff.mp hx i hi)
  · have hh : tpi U * tpi M = tpi (fun i => U i * M i) := by
      ext x; simp [Finset.prod_mul_distrib]
    rw [hh, v.prod, Real.exp_sum, ← Finset.prod_mul_distrib]
    simp only [he]

lemma Hit.pow (h : Hit v L T s r) (n : ℕ) :
    Hit v (L.pow n) (tpow T n) (total s n) (r ^ n) := by
  simpa using Hit.pi fun (_ : Fin n) => h

lemma Hit.bid (h : Hit v L T s r) : Bid v L T s r :=
  ⟨h.nonneg, 1, by simp, h.pow _⟩

lemma Bid.le (h : Bid v L T s r) : r ≤ rate v L T s := by
  obtain ⟨x,hx⟩ := Finite.exists_max s
  exact le_csSup ⟨_, fun _ hr => Bid.bound hr (fun y _ => hx y)⟩ h

lemma Hit.le (h : Hit v L T s r) : r ≤ rate v L T s := h.bid.le

lemma Bid.zero : Bid v L T s 0 :=
  Hit.bid ⟨0, 0, L.pure_const _, fun _ h => (h rfl).elim, by rw [mul_zero, v.zero, zero_mul]⟩

lemma rate_le (h : ∀ a, Bid v L T s a → a ≤ r) : rate v L T s ≤ r :=
  csSup_le ⟨_, Bid.zero⟩ h

variable (v L T s)

lemma rate_nonneg : 0 ≤ rate v L T s := Bid.zero.le

lemma rate_le_of_bound {b} (hb : ∀ x, T x ≠ 0 → s x ≤ b) :
    rate v L T s ≤ v.ρ L T * Real.exp b :=
  rate_le fun _ hr => hr.bound hb

lemma mask_le_rate {M : X → ℂ} {c} (hM : L.Pure M) (hc : ∀ x, M x ≠ 0 → c ≤ s x) :
    v.ρ L (T * M) * Real.exp c ≤ rate v L T s :=
  Hit.le ⟨M, c, hM, hc, rfl⟩

lemma le_rate {b} (hb : ∀ x, b ≤ s x) : v.ρ L T * Real.exp b ≤ rate v L T s := by
  simpa using mask_le_rate v L T s (M := 1) (L.pure_const _) (fun x _ => hb x)

lemma entry_le_rate (x) (hx : T x ≠ 0) : Real.exp (s x) ≤ rate v L T s := by
  let M : X → ℂ := fun y => if y = x then 1 else 0
  have hM : L.Pure M := Layout.pure_eq L.local_id (L.local_const L x)
  refine le_trans ?_ (mask_le_rate v L T s (c := s x) hM ?_)
  · refine le_mul_of_one_le_left (Real.exp_pos _).le (v.one_le L ?_)
    intro h
    exact hx (by simpa [M] using congrFun h x)
  · simp [M]

lemma rate_const (c : ℝ) : rate v L T (fun _ => c) = v.ρ L T * Real.exp c :=
  le_antisymm (rate_le_of_bound v L T _ (fun _ _ => le_rfl)) (le_rate v L T _ (fun _ => le_rfl))

lemma rate_plain : rate v L T 0 = v.ρ L T :=
  (rate_const v L T 0).trans (by simp)

@[simp] lemma rate_zero : rate v L 0 s = 0 := by
  apply le_antisymm _ (rate_nonneg ..)
  exact (rate_le_of_bound v L 0 s (b := 0) (by simp)).trans (by rw [v.zero, zero_mul])

variable {T}
lemma rate_pos (h : T ≠ 0) : 0 < rate v L T s := by
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := not_forall.mp (fun e => h (funext e))
  exact (Real.exp_pos _).trans_le (entry_le_rate v L T s x hx)

lemma exp_fee (h : T ≠ 0) : Real.exp (fee v L T s) = rate v L T s :=
  Real.exp_log (rate_pos v L s h)

variable {v L s} {M : Layout Plane Y} {U : Y → ℂ} {t : Y → ℝ}

lemma Hit.equiv (h : Hit v L T s r)
    (e : Y ≃ X) (he : M.Local L e)
    (hU : ∀ y, U y = T (e y)) (ht : ∀ y, t y = s (e y)) :
    Hit v M U t r := by
  obtain ⟨m,c,hm,hc,rfl⟩ := h
  refine ⟨_, c, hm.pull he, fun y hy => (ht y).symm ▸ hc _ hy, ?_⟩
  symm
  congr 1
  exact v.equiv e he (fun y => by simp [hU])

lemma Hit.equiv_iff
    (e : Y ≃ X) (he : M.Local L e)
    (hU : ∀ y, U y = T (e y)) (ht : ∀ y, t y = s (e y)) :
    Hit v M U t r ↔ Hit v L T s r :=
  ⟨fun h => h.equiv e.symm he.symm (by simp [hU]) (by simp [ht]),
    fun h => h.equiv e he hU ht⟩

lemma rate_equiv (v : Profile)
    (e : Y ≃ X) (he : M.Local L e)
    (hU : ∀ y, U y = T (e y)) (ht : ∀ y, t y = s (e y)) :
    rate v M U t = rate v L T s := by
  unfold rate Bid
  congr 1
  ext r
  refine and_congr_right fun _ => exists_congr fun n => and_congr_right fun _ =>
    Hit.equiv_iff (Equiv.piCongrRight fun _ => e) (fun _ _ _ h i => he _ (h i)) ?_ ?_
  · simp [hU]
  · simp [total, ht]

lemma hit_pow_mul (m n : ℕ) :
    Hit v (L.pow (m*n)) (tpow T (m*n)) (total s (m*n)) r ↔
    Hit v ((L.pow n).pow m) (tpow (tpow T n) m) (total (total s n) m) r := by
  refine Hit.equiv_iff ((finProdFinEquiv.symm.arrowCongr (.refl _)).trans
    (Equiv.curry ..)) (fun _ _ _ h i j => h _) (fun x => ?_) (fun x => ?_)
  · simpa only [Fintype.prod_prod_type] using!
      (finProdFinEquiv.prod_comp (fun i => T (x i))).symm
  · simpa only [Fintype.sum_prod_type] using!
      (finProdFinEquiv.sum_comp (fun i => s (x i))).symm

lemma Hit.repeat {n : ℕ} (h : Hit v (L.pow n) (tpow T n) (total s n) (r ^ n))
    {m : ℕ} (hm : n ∣ m) :
    Hit v (L.pow m) (tpow T m) (total s m) (r ^ m) := by
  obtain ⟨k,rfl⟩ := hm
  rw [mul_comm n, hit_pow_mul, pow_mul']
  exact h.pow k

open Filter Topology

lemma rate_limit (v : Profile) (L : Layout Plane X) (T s) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (rate v L T s)) ∧ ∀ n, Bid v L T s (a n) := by
  obtain ⟨a, -, ht, ha⟩ := exists_seq_tendsto_sSup (S := {r | Bid v L T s r})
    ⟨_,Bid.zero⟩ ⟨_,fun _ => Bid.le⟩
  exact ⟨a,ht,ha⟩

section Product
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
variable {D : ∀ i, Layout Plane (A i)} {V : ∀ i, A i → ℂ} {u : ∀ i, A i → ℝ}

lemma hit_transpose (n : ℕ) :
    Hit v ((Layout.pi D).pow n) (tpow (tpi V) n) (total (fun x => ∑ i, u i (x i)) n) r ↔
    Hit v (Layout.pi fun i => (D i).pow n) (tpi fun i => tpow (V i) n)
      (fun x => ∑ i, total (u i) n (x i)) r :=
  Hit.equiv_iff (Equiv.piComm _) (fun _ _ _ h i j => h j i)
   (fun _ => Finset.prod_comm) (fun _ => Finset.sum_comm)

lemma Bid.pi {b : I → ℝ} (h : ∀ i, Bid v (D i) (V i) (u i) (b i)) :
    Bid v (Layout.pi D) (tpi V) (fun x => ∑ i, u i (x i)) (∏ i, b i) := by
  choose n hn he using fun i => (h i).2
  refine ⟨Finset.prod_nonneg (fun i _ => (h i).1), ∏ i, n i,
    Finset.prod_pos (fun i _ => hn i), ?_⟩
  rw [hit_transpose, ← Finset.prod_pow]
  exact Hit.pi fun i => (he i).repeat (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

variable (v D V u)
lemma le_rate_pi :
    ∏ i, rate v (D i) (V i) (u i) ≤
    rate v (Layout.pi D) (tpi V) (fun x => ∑ i, u i (x i)) := by
  choose a ht ha using fun i => rate_limit v (D i) (V i) (u i)
  exact le_of_tendsto (tendsto_finsetProd _ (fun i _ => ht i))
    (Eventually.of_forall fun n => (Bid.pi fun i => ha i n).le)

end Product

lemma rate_pow (v : Profile) (L : Layout Plane X) (T s) (n : ℕ) :
    rate v (L.pow n) (tpow T n) (total s n) = rate v L T s ^ n := by
  apply le_antisymm
  · rcases eq_or_ne n 0 with rfl | hn
    · apply le_trans (rate_le_of_bound v _ _ _ (b := 0) (by simp [total]))
      simp [v.pow]
    refine rate_le fun r ⟨hr,m,hm,he⟩ => ?_
    let a := r ^ (n : ℝ)⁻¹
    have ha : a ^ n = r := Real.rpow_inv_natCast_pow hr hn
    rw [← ha]
    refine pow_le_pow_left₀ (Real.rpow_nonneg hr _) (Bid.le ?_) _
    refine ⟨Real.rpow_nonneg hr _, m*n, mul_pos hm (Nat.pos_of_ne_zero hn), ?_⟩
    rw [hit_pow_mul, pow_mul', ha]; exact he
  · simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      using! le_rate_pi v (fun _ : Fin n => L) (fun _ => T) (fun _ => s)

section Sum
variable {I : Type} [Fintype I] {B : Finset Plane}

/-- Coarse sum estimate from word bounds. -/
lemma sum_words (hL : L.supp ⊆ B) (w : I → X → ℂ) (hr : 0 ≤ r)
    (h : ∀ n (f : Fin n → I),
      rate v (L.pow n) (Profile.word w f) (total s n) ≤ r ^ n) :
    rate v L (∑ i, w i) s ≤ r * 2 ^ (v.overhead B * bits I) := by
  cases isEmpty_or_nonempty I
  · rw [Finset.univ_eq_empty, Finset.sum_empty, rate_zero]; positivity
  refine rate_le fun a ⟨_,n,hn,M,c,hM,hc,he⟩ => ?_
  refine le_of_pow_le_pow_left₀ hn.ne' (by positivity) ?_
  rw [he, Profile.pow_words, Finset.sum_mul, mul_pow,
    ← Real.rpow_mul_natCast (by norm_num), mul_assoc]
  obtain ⟨f,hf⟩ := v.sum ((L.supp_pow n).trans hL) (fun f => Profile.word w f * M)
  apply le_trans (mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le)
  rw [mul_right_comm, bits_fun, Nat.card_fin, mul_comm (n : ℝ)]
  gcongr
  exact (mask_le_rate _ _ _ _ hM hc).trans (h n f)

/-- Coarse upper estimate from a decomposition. No score additivity assumptions. -/
lemma rate_le_ticket (hL : L.supp ⊆ B) (w : I → X → ℂ) (hr : 0 ≤ r)
    (hw : ∑ i, w i = T)
    (h : ∀ i, ∃ c, (∀ x, w i x ≠ 0 → s x ≤ c) ∧ v.ρ L (w i) * Real.exp c ≤ r) :
    rate v L T s ≤ r * 2 ^ (v.overhead B * bits I) := by
  rw [← hw]
  choose c hc hp using h
  apply sum_words hL w hr
  intro n f
  refine le_trans (rate_le_of_bound _ _ _ _ (b := ∑ j, c (f j)) ?_) ?_
  · intro x hx
    exact Finset.sum_le_sum fun j hj => hc _ _ (Finset.prod_ne_zero_iff.mp hx j hj)
  · rw [Profile.word, Layout.pow, v.prod, Real.exp_sum, ← Finset.prod_mul_distrib]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ)
      (fun _ _ => mul_nonneg (v.nonneg ..) (Real.exp_pos _).le)
      (fun j _ => hp (f j))

end Sum
end OAI.NumberTheory.Transcendence.PeriodRelations.Score
end
end

end

/-!
# Sector formula and price comparison

Universal sector decomposition, compatible with all additive scores.
A word has a local type at each site, hence an overall marginal type
`sect` in an index set `Sector` (polynomial size for fixed tensor format).
Each sector gives a pure mask, usable not only at the original
layout but with the sites arbitrarily repositioned.

For additive scores, `rate` is precisely given by MH §B7's sector formula
(version with basis multiplicities), in the sense of
`rate_le_iff_sector`. The lower bound is immediate from the definition;
the upper bound is done via decomposition. This formula allows us,
for instance, to transfer convexity properties from plain prices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Score
open Tensor Tensor.Flat
open scoped Classical

variable {S X Y : Type}

/-- Alphabet on which we count occurrences: site and local leg index. -/
structure Keys (L : Layout S X) where
  site : L.supp
  idx : L.Leg site.1

noncomputable instance [Finite X] (L : Layout S X) : Fintype (Keys L) := by
  haveI : Finite L.supp := L.finite_supp
  haveI : Finite (Keys L) := Finite.of_surjective
    (fun k : Σ a : L.supp, L.Leg a.1 => (⟨k.1,k.2⟩ : Keys L)) (fun k => ⟨⟨k.1,k.2⟩, rfl⟩)
  exact Fintype.ofFinite _

/-- Sector index (including possibly empty sectors). -/
abbrev Sector (L : Layout S X) (n : ℕ) := Keys L → Fin (n+1)

variable {n : ℕ}

/-- Fine sector decomposition by local types. -/
def sect (L : Layout S X) (x : Fin n → X) : Sector L n :=
  fun k => wordType (fun i => L.coord k.1.1 (x i)) k.2

variable {L : Layout S X}

lemma sect_at (k : Keys L) :
    (L.pow n).At k.1.1 (fun x => sect L x k) := by
  intro x y h
  unfold sect
  beta_reduce
  rw [show (fun i => L.coord k.1.1 (x i)) =
      (fun i => L.coord k.1.1 (y i)) from funext fun i => L.at_coord _ _ _ (h i)]

lemma sect_local :
    (L.pow n).Local (Layout.shared (fun k : Keys L => k.1.1) (Fin (n+1))) (sect L) :=
  Layout.local_pi fun k => (sect_at k).local_atom

variable [Finite X]

lemma IsScore.total_eq {s} (hs : IsScore L s) {x y : Fin n → X}
    (h : sect L x = sect L y) : total s n x = total s n y := by
  obtain ⟨c, f, hf, he⟩ := hs.factor L.finite_supp.toFinset (by simp)
  unfold total
  simp only [he, Finset.sum_add_distrib]
  congr 1
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  have happ : wordType (fun i => L.coord a (x i)) = wordType (fun i => L.coord a (y i)) :=
    funext fun σ => congrFun h ⟨⟨a,by simpa using ha⟩,σ⟩
  obtain ⟨e,hperm⟩ := perm_of_wordType_eq happ
  exact Fintype.sum_equiv e _ _ fun i => hf a _ _ ((L.coord_eq_iff ..).mp (hperm i).symm)

def mask (K : Type) [Zero K] [One K] (q : Sector L n) (x : Fin n → X) : K :=
  if sect L x = q then 1 else 0

theorem mask_pure (K : Type) [CommMonoidWithZero K] (q : Sector L n) :
    (L.pow n).Pure (mask K q) :=
  Layout.pure_eq sect_local ((L.pow n).local_const _ q)

/-- Representative of a sector (if nonempty). -/
def sample [Nonempty X] (q : Sector L n) : Fin n → X := Function.invFun (sect L) q

lemma total_mask [Nonempty X] {s} (hs : IsScore L s)
    {K : Type} [Zero K] [One K] {q : Sector L n} {x}
    (hx : mask K q x ≠ 0) : total s n x = total s n (sample q) := by
  have he : sect L x = q := by_contra fun h => hx (ite_eq_right h)
  exact hs.total_eq (he.trans (Function.invFun_eq ⟨x,he⟩).symm)

section
variable {K : Type} [CommSemiring K]

theorem sum_mask (U : (Fin n → X) → K) :
    ∑ q : Sector L n, U * mask K q = U := by
  ext x
  simp [mask]

/-- Sector of a power. -/
def piece (q : Sector L n) (T : X → K) := tpow T n * mask K q

theorem sum_piece (L : Layout S X) (T : X → K) (n : ℕ) :
    ∑ q : Sector L n, piece q T = tpow T n := sum_mask _

lemma total_piece [Nonempty X] {s} (hs : IsScore L s)
    {q : Sector L n} {T : X → K} {x} (hx : piece q T x ≠ 0) :
    total s n x = total s n (sample q) :=
  total_mask hs (right_ne_zero_of_mul hx)

lemma piece_ne {q : Sector L n} {T : X → K} {x} (hx : piece q T x ≠ 0) (i : Fin n) :
    T (x i) ≠ 0 := by
  have h : tpow T n x ≠ 0 := left_ne_zero_of_mul hx
  intro e
  exact h (Finset.prod_eq_zero (Finset.mem_univ i) e)

end

/-! ### Sector formula -/

variable [Nonempty X]
variable {v : Profile} {T : X → ℂ} {s : X → ℝ} {b : ℝ}

lemma piece_le_map (v : Profile) (hs : IsScore L s) (f : S → Plane)
    (q : Sector L n) (T : X → ℂ) :
    v.ρ ((L.map f).pow n) (piece q T) * Real.exp (total s n (sample q)) ≤
      rate v (L.map f) T s ^ n := by
  rw [← rate_pow]
  apply mask_le_rate
  · simpa only [Layout.pow, Layout.map_pi] using (mask_pure ℂ q).map f
  · exact fun _ hx => (total_mask hs hx).ge

/-- Asymptotic sector decomposition estimate, also useful with custom
decompositions. -/
lemma rate_le_of_tickets {A : Layout Plane X} (hb : 0 ≤ b) (I : Type) [Finite I]
    (h : ∀ n : ℕ, 0 < n → ∃ (J : Type) (_ : Fintype J) (w : J → (Fin n → X) → ℂ),
      bits J ≤ bits (I → Fin (n+1)) ∧ (∑ i, w i) = tpow T n ∧
      ∀ i, ∃ c, (∀ x, w i x ≠ 0 → total s n x ≤ c) ∧
        v.ρ (A.pow n) (w i) * Real.exp c ≤ b ^ n) :
    rate v A T s ≤ b := by
  let B := A.finite_supp.toFinset
  refine Profile.le_of_slow I hb (v.overhead_nn B) (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, pow_zero, one_mul]
    exact Real.one_le_rpow (by norm_num) (mul_nonneg (v.overhead_nn B) (bits_nonneg _))
  rw [← rate_pow]
  obtain ⟨J, _, w, hJ, hw, he⟩ := h n hn
  have hB : (A.pow n).supp ⊆ B := (A.supp_pow n).trans (by simp [B])
  refine (rate_le_ticket hB w (pow_nonneg hb n) hw he).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left hJ (v.overhead_nn B))) (pow_nonneg hb n)

lemma rate_le_of_sector {A : Layout Plane X} (hs : IsScore L s)
    (hb : 0 ≤ b)
    (h : ∀ n, 0 < n → ∀ q : Sector L n,
      v.ρ (A.pow n) (piece q T) * Real.exp (total s n (sample q)) ≤ b ^ n) :
    rate v A T s ≤ b :=
  rate_le_of_tickets hb (Keys L) fun n hn =>
    ⟨Sector L n, inferInstance, fun q => piece q T, le_rfl, sum_piece ..,
     fun q => ⟨_, fun _ hx => (total_piece hs hx).le, h n hn q⟩⟩

/-- Exact sector formula (fine sectors, abstract layout positioned
by `f`). -/
theorem rate_le_iff_sector_map (hs : IsScore L s) (hb : 0 ≤ b) (f : S → Plane) :
    rate v (L.map f) T s ≤ b ↔
    ∀ n, 0 < n → ∀ q : Sector L n,
      v.ρ ((L.map f).pow n) (piece q T) * Real.exp (total s n (sample q)) ≤ b ^ n :=
  ⟨fun h n _ q => (piece_le_map v hs f q T).trans
    (pow_le_pow_left₀ (rate_nonneg ..) h n), rate_le_of_sector hs hb⟩

variable {A : Layout Plane X}

lemma piece_le (v : Profile) (hs : IsScore A s)
    (q : Sector A n) (T : X → ℂ) :
    v.ρ (A.pow n) (piece q T) * Real.exp (total s n (sample q)) ≤
      rate v A T s ^ n := by
  simpa using piece_le_map v hs id q T

theorem rate_le_iff_sector (hs : IsScore A s) (hb : 0 ≤ b) :
    rate v A T s ≤ b ↔ ∀ n, 0 < n → ∀ q : Sector A n,
      v.ρ (A.pow n) (piece q T) * Real.exp (total s n (sample q)) ≤ b ^ n := by
  simpa using rate_le_iff_sector_map (v := v) (T := T) hs hb id

theorem fee_le_iff_sector_map (hs : IsScore L s) (hT : T ≠ 0)
    (f : S → Plane) :
    fee v (L.map f) T s ≤ b ↔ ∀ n, 0 < n → ∀ q : Sector L n, piece q T ≠ 0 →
      Real.log (v.ρ ((L.map f).pow n) (piece q T)) + total s n (sample q) ≤ n * b := by
  rw [← Real.exp_le_exp, exp_fee _ _ _ hT, rate_le_iff_sector_map hs (Real.exp_pos _).le]
  refine forall_congr' fun n => forall_congr' fun _ => forall_congr' fun q => ?_
  by_cases h : piece q T = 0
  · rw [h, v.zero, zero_mul]
    exact iff_of_true (by positivity) (by simp)
  · have hp : 0 < v.ρ ((L.map f).pow n) (piece q T) :=
      zero_lt_one.trans_le (v.one_le _ h)
    rw [imp_iff_right h, ← Real.exp_natCast_mul, ← Real.log_le_log_iff (by positivity)
      (Real.exp_pos _), Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]

theorem fee_le_iff_sector (hs : IsScore A s) (hT : T ≠ 0) :
    fee v A T s ≤ b ↔ ∀ n, 0 < n → ∀ q : Sector A n, piece q T ≠ 0 →
      Real.log (v.ρ (A.pow n) (piece q T)) + total s n (sample q) ≤ n * b := by
  simpa using fee_le_iff_sector_map (v := v) (b := b) hs hT id

/-! ### Convex geometry -/

/-- Conic convexity of a profile (unscored). All layouts are abstract,
positioned by maps into the plane. Includes positive homogeneity:
decomposing `a • p` semi-trivially gives one direction, then writing
`p` in terms of `a • p` gives the reverse. -/
def Conic (v : Profile) : Prop :=
  ∀ {S X : Type} [Finite X] [Nonempty X] (L : Layout S X) (T : X → ℂ)
  (p q : S → Plane) {a b : ℝ}, 0 ≤ a → 0 ≤ b →
    v.log (L.map fun i => a • p i + b • q i) T ≤
      a * v.log (L.map p) T + b * v.log (L.map q) T

lemma fee_plain (v : Profile) (A : Layout Plane X) (T : X → ℂ) :
    fee v A T 0 = Real.log (v.ρ A T) := by rw [fee, rate_plain]

@[simp] lemma fee_zero (v : Profile) (A : Layout Plane X) (s) : fee v A 0 s = 0 := by
  rw [fee, rate_zero, Real.log_zero]

omit [Finite X] [Nonempty X] in
lemma logρ_eq (v : Profile) (A : Layout Plane X) (T) :
    Real.log (v.ρ A T) = v.log A T * Real.log 2 :=
  (div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne').symm

/-- Joint convexity in positions and scores. -/
theorem Conic.fee_joint (hv : Conic v) (hs : IsScore L s) {t} (ht : IsScore L t)
    (T : X → ℂ) (p q : S → Plane) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    fee v (L.map fun i => a • p i + b • q i) T (fun x => a * s x + b * t x) ≤
      a * fee v (L.map p) T s + b * fee v (L.map q) T t := by
  by_cases hz : T = 0
  · simp [hz]
  rw [fee_le_iff_sector_map ((hs.mul a).add (ht.mul b)) hz]
  intro n hn k hk
  have h1 := (fee_le_iff_sector_map (v := v) hs hz p).mp le_rfl n hn k hk
  have h2 := (fee_le_iff_sector_map (v := v) ht hz q).mp le_rfl n hn k hk
  have h3 := hv (L.pow n) (piece k T) p q ha hb
  simp only [Layout.pow, Layout.map_pi] at h3
  rw [logρ_eq] at h1 h2 ⊢
  unfold total at h1 h2 ⊢
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Layout.pow] at h1 h2 ⊢
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  linear_combination a * h1 + b * h2 + Real.log 2 * h3

lemma logρ_const (v : Profile) (L : Layout S X) (z : Plane) (T : X → ℂ) :
    Real.log (v.ρ (L.map fun _ => z) T) = 0 := by
  by_cases h : T = 0
  · rw [h, v.zero, Real.log_zero]
  have ha : (L.map fun _ => z).At z T := fun _ _ e =>
    congrArg T (L.separate fun i => e i rfl)
  rw [le_antisymm (v.le_one ha.pure) (v.one_le _ h), Real.log_one]

lemma Conic.fee_smul_le (hv : Conic v) (hs : IsScore L s)
    (T : X → ℂ) (p : S → Plane) {a : ℝ} (ha : 0 ≤ a) :
    fee v (L.map fun i => a • p i) T (fun x => a * s x) ≤
      a * fee v (L.map p) T s := by
  simpa using hv.fee_joint hs hs T p p ha (le_refl 0)

theorem Conic.fee_smul (hv : Conic v) (hs : IsScore L s)
    (T : X → ℂ) (p : S → Plane) {a : ℝ} (ha : 0 ≤ a) :
    fee v (L.map fun i => a • p i) T (fun x => a * s x) =
      a * fee v (L.map p) T s := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using! (fee_plain v (L.map fun _ => 0) T).trans (logρ_const ..)
  refine le_antisymm (hv.fee_smul_le hs T p ha.le) ((le_inv_mul_iff₀ ha).mp ?_)
  simpa [ha.ne'] using hv.fee_smul_le (hs.mul a) T (fun i => a • p i) (inv_nonneg.mpr ha.le)

theorem Conic.fee_translate (hv : Conic v) (hs : IsScore L s)
    (T : X → ℂ) (p : S → Plane) (z : Plane) :
    fee v (L.map fun i => p i + z) T s = fee v (L.map p) T s := by
  have h (q : S → Plane) (w : Plane) :
      fee v (L.map fun i => q i + w) T s ≤ fee v (L.map q) T s := by
    simpa [fee_plain, logρ_const] using
      hv.fee_joint hs (IsScore.zero L) T q (fun _ => w) zero_le_one zero_le_one
  refine le_antisymm (h p z) ?_
  simpa using h (fun i => p i + z) (-z)

theorem Conic.log_smul (hv : Conic v)
    (L : Layout S X) (T : X → ℂ) (p : S → Plane) {a : ℝ} (ha : 0 ≤ a) :
    v.log (L.map fun i => a • p i) T = a * v.log (L.map p) T := by
  have h := hv.fee_smul (IsScore.zero L) T p ha
  rw [show (fun x : X => a * (0 : X → ℝ) x) = 0 by ext; simp,
    fee_plain, fee_plain] at h
  unfold Profile.log Real.logb
  rw [h, mul_div_assoc]

theorem Conic.log_translate (hv : Conic v)
    (L : Layout S X) (T : X → ℂ) (p : S → Plane) (z : Plane) :
    v.log (L.map fun i => p i + z) T = v.log (L.map p) T := by
  have h := hv.fee_translate (IsScore.zero L) T p z
  rw [fee_plain, fee_plain] at h
  unfold Profile.log Real.logb
  rw [h]

end OAI.NumberTheory.Transcendence.PeriodRelations.Score
