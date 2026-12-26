/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/ModeTests/RowTests.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Tensor.Layout.Restrictions
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Azurite.Theory.Schanuel.Tensor.Price.Sums
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Basic
public import Azurite.Theory.Schanuel.Schanuel.Places.ProductFormula

set_option linter.all false -- as in the upstream build

attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

section

/-! # Rectangular sectors

K5 concentration tests general row systems with *variable wire counts* at
each site (avoiding the baseline synchronization of §K5.1). For the bridge
one needs room control at the **joint** dimension scale.

Certificate: a site-product density, with mass ≥ 1/d on the supported port
indices. This file gives the power trick used to turn such a room certificate
into rectangular regions (sector projectors) of small enough dimension.

Sectors can record all local histogram data at once. They depend only on
the layout, not the certificate or score. See also the global word type
calculation of `OAI.NumberTheory.Transcendence.Tensor.Price.Sums`, which we use here to count.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Classical

variable {S X : Type} (L : Layout S X) (n : ℕ)

/-- Certify space for a set of port indices. Usually this is the set of columns
used by a row test. On test powers, sectors meeting the product of these sets
admit compression to the corresponding power of d. -/
def Room [Fintype X] (d : ℝ) (u : X → Prop) : Prop :=
  ∃ p : X → ℝ, L.Pure p ∧ (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1 ∧
    ∀ x, u x → 1 ≤ d * p x

def relation : Setoid (Fin n → X) where
  r x y := ∀ a, ∃ σ : Equiv.Perm (Fin n), ∀ i, L.rel a (x i) (y (σ i))
  iseqv := by
    constructor
    · exact fun x a => ⟨.refl _, fun _ => L.refl _ _⟩
    · intro x y h a
      obtain ⟨σ, hσ⟩ := h a
      exact ⟨σ.symm, fun i => L.symm (by simpa using hσ (σ.symm i))⟩
    · intro x y z h k a
      obtain ⟨σ, hσ⟩ := h a
      obtain ⟨τ, hτ⟩ := k a
      exact ⟨σ.trans τ, fun i => L.trans (hσ i) (hτ _)⟩

/-- Histograms at each site. -/
def Sector := Quotient (relation L n)

instance [Finite X] : Fintype (Sector L n) :=
  letI : Finite (Sector L n) := by unfold Sector; infer_instance
  .ofFinite _

instance [Nonempty X] : Nonempty (Sector L n) := by
  unfold Sector
  exact ⟨Quotient.mk _ (fun _ => Classical.arbitrary _)⟩

variable {n}

def sector (x : Fin n → X) : Sector L n := Quotient.mk _ x

theorem sector_eq_iff {x y : Fin n → X} : sector L x = sector L y ↔
    ∀ a, ∃ σ : Equiv.Perm (Fin n), ∀ i, L.rel a (x i) (y (σ i)) :=
  ⟨Quotient.exact, @Quotient.sound _ (relation L n) x y⟩

variable {L}

def Sector.rep (s : Sector L n) : Fin n → X := Quotient.out s

@[simp] theorem Sector.sector_rep (s : Sector L n) : sector L s.rep = s :=
  Quotient.out_eq s

variable (L n) in
theorem card_sector [Fintype X] :
    Fintype.card (Sector L n) ≤ (n+1) ^ Fintype.card X := by
  rw [← Fintype.card_fin (n+1), ← Fintype.card_fun]
  apply Fintype.card_le_of_injective (fun s => wordType s.rep)
  intro s t h
  obtain ⟨σ, hσ⟩ := perm_of_wordType_eq h
  rw [← s.sector_rep, ← t.sector_rep]
  exact (sector_eq_iff L).mpr (fun _ => ⟨σ, fun i => by rw [hσ]⟩)

theorem sector_tpow_eq {x y : Fin n → X} {K : Type} [CommMonoid K]
    {p : X → K} (hp : L.Pure p) (h : sector L x = sector L y) :
    tpow p n x = tpow p n y := by
  obtain ⟨s,c,f,hf,hp⟩ := hp
  simp only [tpow_apply, hp, Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f := fun i a => f a (x i)), Finset.prod_comm (f := fun i a => f a (y i))]
  congr 1
  apply Finset.prod_congr rfl
  intro a _
  obtain ⟨σ,hσ⟩ := (sector_eq_iff L).mp h a
  apply Fintype.prod_equiv σ
  exact fun i => hf a _ _ (hσ i)

namespace Sector

variable (s : Sector L n)

/-- Port indices in the sector. -/
abbrev Seat := {x // sector L x = s}

instance : Nonempty s.Seat := ⟨⟨_, s.sector_rep⟩⟩

/-- Sector layout restricted to its rectangle. -/
def net : Layout S s.Seat where
  rel a x y := (L.pow n).rel a x.val y.val
  equivalence a := ((L.pow n).equivalence a).comap _
  separate h := Subtype.ext ((L.pow n).separate h)
  glue x f := by
    obtain ⟨y,hy⟩ := (L.pow n).glue x.val (fun a => (f a).val)
    refine ⟨⟨y, ?_⟩, hy⟩
    apply Eq.trans _ x.property
    rw [sector_eq_iff]
    intro a
    obtain ⟨σ,hσ⟩ := (sector_eq_iff L).mp ((f a).property.trans x.property.symm) a
    exact ⟨σ, fun i => L.trans (hy a i) (hσ i)⟩

end Sector

/-- A sector meeting the allowed columns admits dimension control. This is
a site-local version of the Kraft/type class calculation of
`OAI.NumberTheory.Transcendence.Tensor.Price.Sums`. -/
theorem Room.card_seat [Fintype X] {d : ℝ} {u : X → Prop}
    (h : Room L d u) (hd : 0 ≤ d) {s : Sector L n} (y : s.Seat)
    (hy : ∀ i, u (y.val i)) :
    (Nat.card s.Seat : ℝ) ≤ d ^ n := by
  obtain ⟨p,hp,h0,h1,hm⟩ := h
  have nn (x : Fin n → X) : 0 ≤ d ^ n * tpow p n x :=
    mul_nonneg (pow_nonneg hd _) (Finset.prod_nonneg fun _ _ => h0 _)
  calc
    _ = ∑ _ : s.Seat, (1:ℝ) := by simp [Nat.card_eq_fintype_card]
    _ ≤ ∑ x : s.Seat, d ^ n * tpow p n x.val := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [sector_tpow_eq hp (x.property.trans y.property.symm)]
      simpa [Finset.prod_mul_distrib, tpow_apply] using
        Finset.one_le_prod₀ (s := Finset.univ) (fun i _ => hm (y.val i) (hy i))
    _ ≤ ∑ x : Fin n → X, d ^ n * tpow p n x := by
      let f x := d ^ n * tpow p n x
      simpa [f] using (Finset.sum_le_sum_of_subset_of_nonneg (f := f)
        (Finset.subset_univ (Finset.univ.map (Function.Embedding.subtype
          (fun x => sector L x = s))))
        (fun x _ _ => nn x))
    _ = _ := by
      rw [← Finset.mul_sum]
      unfold tpow tpi
      rw [← Fintype.prod_sum (fun _ : Fin n => p)]
      simp [h1]

namespace Room

variable {Y : Type} [Fintype X] [Fintype Y] {M : Layout S Y} {u : X → Prop} {d : ℝ}

theorem mono {v : X → Prop} {e : ℝ} (h : Room L d u)
    (he : d ≤ e) (hv : ∀ x, v x → u x) : Room L e v := by
  obtain ⟨p,hp,h0,h1,hm⟩ := h
  exact ⟨p,hp,h0,h1, fun x hx => (hm x (hv x hx)).trans
    (mul_le_mul_of_nonneg_right he (h0 _))⟩

theorem full [Nonempty X] (L : Layout S X) (u : X → Prop) :
    Room L (Fintype.card X) u := by
  have : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact ⟨_, L.pure_const (Fintype.card X : ℝ)⁻¹,
    fun _ => inv_nonneg.mpr (Nat.cast_nonneg _), by simp [this], fun _ _ =>
      (mul_inv_cancel₀ this).ge⟩

private theorem via {w : Y → Prop} (p : X → ℝ) (hp : L.Pure p) (h0 : ∀ x, 0 ≤ p x)
    (h1 : (∑ x, p x) = 1) {f : X → Y} (hf : L.Local M f)
    (hm : ∀ y, w y → 1 ≤ d * ∑ x, if f x = y then p x else 0) :
    Room M d w := by
  refine ⟨fun y => ∑ x, if f x = y then p x else 0, ?_, ?_, ?_, hm⟩
  · have r := Layout.res_kernel p (Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M))
    exact (hp.res r).congr fun y => by simp
  · exact fun y => Finset.sum_nonneg fun _ _ => ite_nonneg (h0 _) le_rfl
  · rw [Finset.sum_comm]
    simpa using h1

theorem push {v : Y → Prop} {f : X → Y} (h : Room L d u) (hd : 0 ≤ d)
    (hf : L.Local M f)
    (hv : ∀ y, v y → ∃ x, u x ∧ f x = y) : Room M d v := by
  obtain ⟨p,hp,h0,h1,hm⟩ := h
  apply via p hp h0 h1 hf
  intro y hy
  obtain ⟨x,hx,hxy⟩ := hv y hy
  apply (hm x hx).trans
  refine mul_le_mul_of_nonneg_left ?_ hd
  exact le_trans (ite_eq_left hxy).ge
    (Finset.single_le_sum (f := fun x => if f x = y then p x else 0)
      (fun _ _ => ite_nonneg (h0 _) le_rfl) (Finset.mem_univ x))

/-- Merge two certificates at cost two per site.

Sample both port indices independently, then at each site choose by a private
coin between them, to produce an output port index. Each marginal is dominated
up to this cost (by choosing all the coins one way). The output law is pure
because the samplings and the selector are site-wise independent. -/
theorem merge (A : Finset S) (hA : L.supp ⊆ A) (hd : 0 ≤ d)
    {v : X → Prop} (hu : Room L d u) (hv : Room L d v) :
    Room L (d * 2 ^ A.card) (fun x => u x ∨ v x) := by
  let U := (A → Bool)
  let coin : Layout S U := Layout.shared (fun a : ↥A => a.val) Bool
  let input := coin.prod (L.prod L)
  obtain ⟨choose,hchoose⟩ := Classical.axiomOfChoice fun r : U × X × X =>
    L.glue r.2.1 (fun a => if hm : a ∈ A then
      if r.1 ⟨a, hm⟩ then r.2.1 else r.2.2 else r.2.1)
  have hl : input.Local L choose := by
    intro a r s hrs
    apply L.trans (hchoose r a)
    refine L.trans ?_ (L.symm (hchoose s a))
    split
    · rw [hrs.1 ⟨a, ‹_›⟩ rfl]
      split
      · exact hrs.2.1
      exact hrs.2.2
    exact hrs.2.1
  have const (x y : X) (b : Bool) :
      choose ((fun _ => b), x,y) = if b then x else y := by
    apply L.separate
    intro a
    by_cases hm : a ∈ A
    · simpa [hm] using hchoose ((fun _ => b),x,y) a
    exact L.rel_of_notMem (fun ha => hm (hA ha)) _ _
  obtain ⟨p,hp,hp0,hp1,hpm⟩ := hu
  obtain ⟨q,hq,hq0,hq1,hqm⟩ := hv
  have nne : 0 < (2:ℝ)^A.card := pow_pos (by norm_num) _
  have mass (x y : X) : 0 ≤ ((2:ℝ)^A.card)⁻¹ * (p x * q y) :=
    mul_nonneg (inv_nonneg.mpr nne.le) (mul_nonneg (hp0 _) (hq0 _))
  apply via _ ((coin.pure_const (((2:ℝ)^A.card)⁻¹)).tmul (hp.tmul hq))
    (fun _ => mass _ _) _ hl
  · intro z hz
    simp only [Fintype.sum_prod_type, tmul_apply]
    obtain ⟨b,hb⟩ : ∃ b : Bool, if b then u z else v z := by
      cases hz with
      | inl h => exact ⟨true, h⟩
      | inr h => exact ⟨false, h⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        ite_nonneg (mass _ _) le_rfl) (Finset.mem_univ (fun _ => b)))
      (mul_nonneg hd nne.le))
    simp_rw [const]
    cases b
    · simpa [← Finset.mul_sum, ← Finset.sum_mul, hp1, mul_assoc,
        mul_inv_cancel_left₀ nne.ne'] using hqm z (by simpa using hb)
    · rw [Finset.sum_comm]
      simpa [← Finset.mul_sum, ← Finset.sum_mul, hq1, mul_assoc,
        mul_inv_cancel_left₀ nne.ne'] using hpm z (by simpa using hb)
  · simp [Fintype.sum_prod_type, U, ← Finset.mul_sum, hq1, hp1, nne.ne']

end Room

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests
end
end

end

/-! # Scored generator tests for the arithmetic comparison step (§K5)

The coefficient matrix of the generator has full row rank.
Scores are on columns, with **log units**: applying embedding σ to the
coefficients and multiplying columns by exponentials of scores gives the
actual generator. Typically the score function factors through the port
at one site, for the rectangular sector method.

This file gives the test data and evaluation, and basic operations to
compile PP presentation row systems into these tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Presentation Matrix Classical

variable {I X Y : Type}

/-- A row test with arbitrary real log-scores on its columns. -/
structure RowTest (X : Type) where
  g : Gen X
  score : g.portLayout.port → ℝ

namespace RowTest

variable (t : RowTest X)

/-- Volume bridge room certificate. -/
def HasRoom (d : ℝ) : Prop :=
  Room t.g.portLayout.net d (fun j => ∃ i, t.g.mat i j ≠ 0)

/-- Actual generator: coefficient image followed by scoring the columns. -/
@[implicit_reducible]
def eval (σ : Places.Arch) : Gen X where
  portLayout := t.g.portLayout
  mat := Matrix.of (fun i j => σ (t.g.mat i j) * Real.exp (t.score j))
  surj := by
    intro y
    obtain ⟨x,hx⟩ := t.g.surj (σ.symm ∘ y)
    refine ⟨fun j => (Real.exp (t.score j) : ℂ)⁻¹ * σ (x j), ?_⟩
    ext i
    have e (j) : (Real.exp (t.score j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.exp_pos _).ne'
    simpa only [mulVec, dotProduct, of_apply, mul_assoc, mul_inv_cancel_left₀ (e _),
      map_sum, map_mul, Function.comp_apply, AlgEquiv.apply_symm_apply] using
      congrArg σ (congrFun hx i)

theorem eval_mat (σ : Places.Arch) (i : X) (j : t.g.portLayout.port) :
    (t.eval σ).mat i j = σ (t.g.mat i j) * Real.exp (t.score j) :=
  rfl

theorem hasRoom_mono {d e : ℝ} (h : t.HasRoom d) (hle : d ≤ e) : t.HasRoom e :=
  Room.mono h hle (fun _ => id)

theorem hasRoom_port : t.HasRoom (Fintype.card t.g.portLayout.port) :=
  Room.full _ _

@[implicit_reducible]
def rows (r : Y → X) (hr : Function.Injective r) : RowTest Y where
  g := t.g.rows r hr
  score := t.score

theorem eval_rows (r : Y → X) (hr : Function.Injective r) (σ : Places.Arch) :
    (t.rows r hr).eval σ = (t.eval σ).rows r hr := rfl

theorem hasRoom_rows (r : Y → X) (hr : Function.Injective r)
    {d : ℝ} (h : t.HasRoom d) : (t.rows r hr).HasRoom d :=
  Room.mono h le_rfl (fun _ ⟨i,hi⟩ => ⟨r i,hi⟩)

private theorem gen_congr {m : PortLayout} {A B : Matrix X m.port ℂ}
    {ha : Surj A} {hb : Surj B} (h : ∀ i j, A i j = B i j) :
    Gen.mk m A ha = Gen.mk m B hb := by
  cases Matrix.ext h
  rfl

section
variable [Fintype X] (M : Matrix Y X ℂ) (hM : Surj M)

@[implicit_reducible]
def push : RowTest Y where
  g := t.g.push M hM
  score := t.score

theorem eval_push (σ : Places.Arch)
    (hσ : ∀ i j, σ (M i j) = M i j) :
    (t.push M hM).eval σ = (t.eval σ).push M hM := by
  apply gen_congr
  intro i j
  change σ ((M * t.g.mat) i j) * Real.exp (t.score j) = (M * (t.eval σ).mat) i j
  simp only [Matrix.mul_apply, map_sum, map_mul, hσ, eval_mat, Finset.sum_mul, mul_assoc]

theorem hasRoom_push {d : ℝ} (h : t.HasRoom d) :
    (t.push M hM).HasRoom d := by
  apply Room.mono h le_rfl
  rintro j ⟨i,hi⟩
  by_contra! h
  exact hi (show (M * t.g.mat) i j = 0 by simp [Matrix.mul_apply, h])

end

section

variable [Fintype I] [Nonempty I] {A : I → Type} (ts : ∀ i, RowTest (A i))

/-- Tagged row test; read tags to inherit scores at site zero. -/
@[implicit_reducible]
def sigma : RowTest (Sigma A) where
  g := Gen.sigma (fun i => (ts i).g)
  score q :=
    let i := q.2 ⟨0, PortLayout.zero_mem_tagSites _⟩
    (ts i).score (q.1 i)

theorem sigma_score_tag (i : I) (p : (ts i).g.portLayout.port) :
    (sigma ts).score (PortLayout.tag (fun i => (ts i).g.portLayout) i p) = (ts i).score p := by
  simp [sigma, PortLayout.tag]

theorem at_sigma (h : ∀ i, (ts i).g.portLayout.net.At 0 (ts i).score) :
    (sigma ts).g.portLayout.net.At 0 (sigma ts).score := by
  intro p q hpq
  simp only [sigma]
  rw [hpq.2 ⟨0, PortLayout.zero_mem_tagSites _⟩ rfl]
  exact h _ _ _ (hpq.1 _)

theorem eval_sigma (σ : Places.Arch) :
    (sigma ts).eval σ = Gen.sigma (fun i => (ts i).eval σ) := by
  apply gen_congr
  rintro ⟨i,x⟩ q
  change σ ((Gen.sigma (fun i => (ts i).g)).mat ⟨i,x⟩ q) *
      Real.exp ((sigma ts).score q) =
      (Gen.sigma (fun i => (ts i).eval σ)).mat ⟨i,x⟩ q
  by_cases hq : q ∈ Set.range (PortLayout.tag (fun i => (ts i).g.portLayout) i)
  · obtain ⟨p,rfl⟩ := hq
    rw [Gen.sigma_mat_tag, sigma_score_tag]
    exact (Gen.sigma_mat_tag (fun i => (ts i).eval σ) i x p).symm
  rw [Gen.sigma_mat_eq_zero _ _ _ _ hq,
      Gen.sigma_mat_eq_zero (fun i => (ts i).eval σ) _ _ _ hq, map_zero, zero_mul]

private theorem slice (i : I) {d : ℝ} (hd : 0 ≤ d) (h : (ts i).HasRoom d) :
    Room (sigma ts).g.portLayout.net d (fun q => ∃ x, (sigma ts).g.mat ⟨i,x⟩ q ≠ 0) := by
  refine Room.push h hd (f := PortLayout.tag (fun i => (ts i).g.portLayout) i)
    (fun _ _ _ => (PortLayout.tag_rel (fun i => (ts i).g.portLayout) i _ _ _).mpr) ?_
  rintro q ⟨x,hx⟩
  have hq : q ∈ Set.range (PortLayout.tag (fun i => (ts i).g.portLayout) i) := by
    by_contra h
    exact hx (Gen.sigma_mat_eq_zero (fun i => (ts i).g) i x q h)
  obtain ⟨p,rfl⟩ := hq
  exact ⟨p, ⟨x, fun he => hx ((Gen.sigma_mat_tag (fun i => (ts i).g) i x p).trans he)⟩, rfl⟩

end

theorem hasRoom_sigma_bool {A : Bool → Type} (ts : ∀ i, RowTest (A i))
    {d : ℝ} (hd : 0 ≤ d) (h : ∀ i, (ts i).HasRoom d) :
    (sigma ts).HasRoom (d * 2 ^ (sigma ts).g.portLayout.sites.card) := by
  apply Room.mono (Room.merge _ (fun _ ha => (PortLayout.mem_sites ..).mpr (.inr ha)) hd
    (slice ts false hd (h _)) (slice ts true hd (h _))) le_rfl
  rintro q ⟨⟨i,x⟩,hx⟩
  cases i
  · exact Or.inl ⟨x,hx⟩
  exact Or.inr ⟨x,hx⟩

end RowTest

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests
