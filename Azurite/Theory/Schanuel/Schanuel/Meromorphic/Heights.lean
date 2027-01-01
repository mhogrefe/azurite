/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Meromorphic/Heights.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Meromorphic.Averages
import Azurite.Theory.Schanuel.Schanuel.Leakage.Jets
import Azurite.Theory.Schanuel.Curves.Taylor.FiberMap
public import Azurite.Theory.Schanuel.Schanuel.Places.Height
import Azurite.Theory.Schanuel.Arith.AlgHeight.Roots
public import Azurite.Theory.Schanuel.Curves.Cover.Defs
import Azurite.Theory.Schanuel.Curves.SolMaps
public import Azurite.Theory.Schanuel.Curves.Taylor.SpectralKit
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Azurite.Theory.Schanuel.OAI.Analysis.PermutationMatrix
public import Azurite.Theory.Schanuel.Schanuel.Meromorphic.MarkedPoint
import Azurite.Theory.Schanuel.Schanuel.Meromorphic.MatrixBounds
import Azurite.Theory.Schanuel.Schanuel.MatrixHeight.Coefficients
import Azurite.Theory.Schanuel.Curves.Taylor.Disk

set_option linter.all false -- as in the upstream build

section

/-! # Galois covariance -/

@[expose] public noncomputable section

open Equiv
namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves

universe u
variable {L : Line ℚ}
variable {A : Cover L} {Z : Type u}
open scoped Matrix Matrix.Norms.L2Operator

open Places

namespace Build
open PowerSeries

lemma lift_coeff (P : Vertex A Z) (x : P.Sheets) (b : A) (n : ℕ) :
    coeff n (lift P.toPoint x P.path 0 b) =
      P.slope ^ n * x.val (A.hasse n b) := by
  let f (z) := Ride P.toPoint x z b
  have hf : AnalyticAt ℂ (fun s => f (P.z + s)) 0 :=
    (show AnalyticAt ℂ f (P.z + 0) by
      rw [add_zero]
      exact analytic_ride P.toPoint x b (seg_self _)).comp
        (f := fun s => P.z + s) (analyticAt_const.add analyticAt_id)
  change coeff n (taylorSeries 0 (fun s => f (P.z + s * P.slope))) = _
  rw [Leakage.coeff_taylor_scale hf, taylorSeries_comp_const_add, add_zero]
  exact congrArg (P.slope ^ n * ·) (by rw [show taylorSeries P.z f = _
    from series_ride _ x b, Cover.coeff_taylor])

lemma series_path (P : Vertex A Z) :
    taylorSeries 0 P.path = C P.z + X * C P.slope := by
  unfold Vertex.path
  rw [taylorSeries_fun_add, taylorSeries_const,
    taylorSeries_fun_mul, taylorSeries_fun_id, taylorSeries_const, map_zero, add_zero]
    <;> fun_prop

private abbrev r (σ : Arch) := σ.toAlgHom.toRingHom

variable {σ : Arch} {e f g : Perm Z} {P P' Q Q' : Vertex A Z}

private abbrev τ (h : Vertex.Mirror σ e f P P') :
    P.Sheets ≃ P'.Sheets :=
  A.mapFiberOf (r σ) (Subsingleton.elim _ _) h.1

private lemma map_lift (h : Vertex.Mirror σ e f P P') (x : P.Sheets) :
    map (r σ) ∘ lift P.toPoint x P.path 0 =
      lift P'.toPoint (τ h x) P'.path 0 := by
  funext b
  ext n
  rw [Function.comp_apply, coeff_map, lift_coeff, lift_coeff, map_mul, map_pow]
  rw [show r σ P.slope = _ from h.2.1]
  erw [τ, Cover.mapFiberOf_apply]

private lemma map_path (h : Vertex.Mirror σ e f P P') :
    map (r σ) (taylorSeries 0 P.path) = taylorSeries 0 P'.path := by
  rw [series_path, series_path, map_add, map_mul, map_X, map_C, map_C]
  rw [show r σ P.slope = _ from h.2.1, show r σ P.z = _ from h.1]

private lemma map_curl (hp : Vertex.Mirror σ e f P P')
    (hq : Vertex.Mirror σ e g Q Q') (x : P.Sheets) (y : Q.Sheets) (D j i n) :
    r σ (coeff n (curl P Q D j i x y)) =
      coeff n (curl P' Q' D j i (τ hp x) (τ hq y)) := by
  rw [← coeff_map, curl, map_join, map_lift hp, map_lift hq, map_path hq]
  rfl

private lemma mark (h : Vertex.Mirror σ e f P P') (x : P.Sheets) :
    P'.mark (τ h x) = f * P.mark x * e⁻¹ := by
  rw [h.2.2 x (τ h x) (fun a => by erw [τ, Cover.mapFiberOf_apply]; rfl)]
  group

lemma mirror_entry [DecidableEq Z]
    (hp : Vertex.Mirror σ e f P P') (hq : Vertex.Mirror σ e g Q Q')
    (D M : ℕ) (i j : Fin D) (a b : Z) :
    Polynomial.map σ.toAlgHom.toRingHom (trip P Q D M (i,a) (j,b)) =
      trip P' Q' D M (i,g a) (j,f b) := by
  ext n
  rw [Polynomial.coeff_map]
  by_cases hn : n ≤ M
  · rw [trip_coeff _ _ _ _ hn, trip_coeff _ _ _ _ hn, mix_apply, mix_apply,
      map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    refine Fintype.sum_equiv (τ hp) _ _ fun x => ?_
    rw [map_sum]
    refine Fintype.sum_equiv (τ hq) _ _ fun y => ?_
    rw [map_mul, map_curl hp hq, mark hp, mark hq, relabel_entry]
    simp [Equiv.pmat_apply]
  · replace hn := Nat.lt_of_not_le hn
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((trip_degree ..).trans_lt hn),
        Polynomial.coeff_eq_zero_of_natDegree_lt ((trip_degree ..).trans_lt hn), map_zero]

lemma mirror [DecidableEq Z]
    (hp : Vertex.Mirror σ e f P P') (hq : Vertex.Mirror σ e g Q Q')
    (D M : ℕ) :
    Matrix.reindex (Equiv.prodCongr (.refl _) g) (Equiv.prodCongr (.refl _) f)
      ((trip P Q D M).map (Polynomial.map σ.toAlgHom.toRingHom)) =
        trip P' Q' D M := by
  apply Matrix.ext
  rintro ⟨i,a⟩ ⟨j,b⟩
  simpa using mirror_entry hp hq D M i j (g.symm a) (f.symm b)

end Build
end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
end

end

section

/-!
# Clearing height budgets by closure properties

Functions of a place and of parameters (samples) are managed
if bounded with expense of mean O(1+height(center)) uniformly;
place-expense can depend only on the center (zone) and the place.
Managed quantities form an integrally closed-in-ambient-ring
subalgebra in the sense of the `roots` lemma below. At full samples
(center and place, no restrictions), complex-valued functions of the
center alone can furthermore be inverted, by product formula.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build
open Places Real Polynomial

structure Fund (b : ℂ → Place → ℝ) : Prop where
  nonneg (t v) : 0 ≤ b t v
  light (t) : Light (b t)
  bound : ∃ C, 0 ≤ C ∧ ∀ (t) (μ : Law), μ.mean (b t) ≤ C * (1 + μ.h t)

variable {b c : ℂ → Place → ℝ}

lemma Fund.a : Fund (fun _ v => v.a) where
  nonneg _ := Place.a_nonneg
  light _ := .a
  bound := ⟨1, zero_le_one, fun t μ => by simpa using μ.h_nonneg t⟩

lemma Fund.add (hb : Fund b) (hc : Fund c) : Fund (fun t v => b t v + c t v) where
  nonneg t v := add_nonneg (hb.nonneg t v) (hc.nonneg t v)
  light t := (hb.light t).add (hc.light t)
  bound := by
    obtain ⟨B,hB,h⟩ := hb.bound; obtain ⟨C,hC,k⟩ := hc.bound
    refine ⟨B+C, add_nonneg hB hC, fun t μ => ?_⟩
    rw [mean_add, add_mul]
    exact add_le_add (h ..) (k ..)

variable {S T : Type*}

def BoundBy (s : S → ℂ × Place) (b : ℂ → Place → ℝ) (x : S → ℂ) : Prop :=
  ∀ i, (s i).2.abv (x i) ≤ exp (b (s i).1 (s i).2)

def Managed (s : S → ℂ × Place) (x : S → ℂ) : Prop :=
  ∃ b, Fund b ∧ BoundBy s b x

variable {s : S → ℂ × Place} {x y : S → ℂ}

lemma BoundBy.mono (h : BoundBy s b x) (le : ∀ t v, b t v ≤ c t v) : BoundBy s c x :=
  fun i => (h i).trans (exp_le_exp.mpr (le ..))

namespace Managed

lemma comp (h : Managed s x) (g : T → S) : Managed (fun i => s (g i)) (fun i => x (g i)) := by
  obtain ⟨_,hb,b⟩ := h; exact ⟨_,hb,fun i => b _⟩

lemma small (h : ∀ i, (s i).2.abv (x i) ≤ 1) : Managed s x :=
  ⟨_,.a,fun i => (h i).trans (one_le_exp_iff.mpr (Place.a_nonneg _))⟩

lemma zero : Managed s (fun _ => 0) := small (by simp)
lemma one : Managed s (fun _ => 1) := small (by simp)

lemma neg (h : Managed s x) : Managed s (fun i => -x i) := by
  obtain ⟨_,hb,b⟩ := h; exact ⟨_,hb,fun i => by simpa using b i⟩

lemma mul (h : Managed s x) (k : Managed s y) : Managed s (fun i => x i * y i) := by
  obtain ⟨_,hb,b⟩ := h; obtain ⟨_,hc,c⟩ := k
  exact ⟨_,hb.add hc,fun i => Place.mul_le _ (b i) (c i)⟩

lemma add (h : Managed s x) (k : Managed s y) : Managed s (fun i => x i + y i) := by
  obtain ⟨b,hb,h⟩ := h; obtain ⟨c,hc,k⟩ := k
  refine ⟨_, Fund.a.add (hb.add hc), fun i => ?_⟩
  let both t v := b t v + c t v
  have b' : BoundBy s both x := h.mono fun t v => le_add_of_nonneg_right (hc.nonneg t v)
  have c' : BoundBy s both y := k.mono fun t v => le_add_of_nonneg_left (hb.nonneg t v)
  refine (Place.add_le _ (b' i) (c' i)).trans (exp_le_exp.mpr (add_le_add ?_ le_rfl))
  exact mul_le_of_le_one_right (Place.a_nonneg _)
    (by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)])

def ring (s : S → ℂ × Place) : Subring (S → ℂ) where
  carrier := {x | Managed s x}
  add_mem' := add
  mul_mem' := mul
  neg_mem' := neg
  zero_mem' := zero
  one_mem' := one

lemma pow (h : Managed s x) (n : ℕ) : Managed s (fun i => x i ^ n) :=
  (ring s).pow_mem (x := x) h n

abbrev Full (z : ℂ → ℂ) := Managed id (fun i : ℂ × Place => z i.1)

lemma of_full {z} (h : Full z) : Managed s (fun i => z (s i).1) :=
  h.comp s

lemma full_iff (z) : Full z ↔
    ∃ C, 0 ≤ C ∧ ∀ (t) (μ : Law), μ.h (z t) ≤ C * (1 + μ.h t) := by
  constructor
  · rintro ⟨b,hb,h⟩
    obtain ⟨C,hC,k⟩ := hb.bound
    exact ⟨C,hC,fun t μ =>
      (μ.h_le (hb.light t) (hb.nonneg t) (fun v => h (t,v))).trans (k t μ)⟩
  · exact fun k =>
      ⟨(fun t v => max (v.log (z t)) 0), ⟨fun _ _ => le_max_right ..,
        fun _ => (LogBoundedOn.log _).max .zero,k⟩,
        fun _ => Place.le_exp_max_log ..⟩

lemma center : Managed s (fun i => (s i).1) :=
  of_full ((full_iff id).mpr ⟨1,zero_le_one,by intros; dsimp; linarith⟩)

lemma full_inv {z} (h : Full z) : Full (fun t => (z t)⁻¹) := by
  simpa only [full_iff, Law.h_inv] using h

lemma intCast (n : ℤ) : Managed s (fun _ => (n : ℂ)) := by
  have t : Managed s (n : S → ℂ) := intCast_mem (ring s) n
  exact t

lemma ratCast (q : ℚ) : Managed s (fun _ => (q : ℂ)) := by
  rw [Rat.cast_def, div_eq_mul_inv]
  exact mul (intCast _) (of_full (full_inv (z := fun _ => q.den) (by
    simpa using intCast (s := id) (q.den : ℤ))))

lemma eval (h : Managed s x) (P : ℚ[X]) :
    Managed s (fun i => P.eval₂ (algebraMap ℚ ℂ) (x i)) := by
  induction P using Polynomial.induction_on' with
  | add _ _ p q => simp only [eval₂_add]; exact p.add q
  | monomial n a =>
    simp only [eval₂_monomial, eq_ratCast]
    exact (ratCast a).mul (h.pow n)

lemma diff_geo (h : Managed s x) (k : Managed s y) (P : ℚ[X]) :
    ∃ z : S → ℂ, Managed s z ∧ ∀ i,
      P.eval₂ (algebraMap ℚ ℂ) (x i) - P.eval₂ (algebraMap ℚ ℂ) (y i) =
        (x i-y i)*z i := by
  induction P using Polynomial.induction_on with
  | C a => exact ⟨_,zero,by simp⟩
  | add p q hp hq =>
    obtain ⟨a,ha,ea⟩ := hp; obtain ⟨b,hb,eb⟩ := hq
    refine ⟨_,ha.add hb,fun i => ?_⟩
    rw [eval₂_add, eval₂_add, mul_add, ← ea, ← eb]
    ring
  | monomial n a hn =>
    obtain ⟨r,hr,e⟩ := hn
    refine ⟨_, (h.mul hr).add (k.eval (C a * X^n)), fun i => ?_⟩
    rw [pow_succ, ← mul_assoc, eval₂_mul_X, eval₂_mul_X]
    linear_combination x i * e i

lemma all {ι : Type*} (f : ι → S → ℂ) (hf : ∀ k, Managed s (f k)) (w : Finset ι) :
    ∃ b, Fund b ∧ ∀ k ∈ w, BoundBy s b (f k) := by
  classical
  induction w using Finset.induction_on with
  | empty => exact ⟨_,.a,by simp⟩
  | @insert a w _ ih =>
    obtain ⟨b,hb,h⟩ := hf a; obtain ⟨c,hc,k⟩ := ih
    refine ⟨_,hb.add hc,fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl|hw
    · exact h.mono (fun t v => le_add_of_nonneg_right (hc.nonneg t v))
    · exact (k _ hw).mono (fun t v => le_add_of_nonneg_left (hb.nonneg t v))

lemma root (v : Place) {P : ℂ[X]} (hp : P.Monic) {z : ℂ} (hz : P.IsRoot z)
    {h : ℝ} (hc : ∀ n, v.abv (P.coeff n) ≤ exp h) :
    v.abv z ≤ exp (v.a + h) := by
  cases v with
  | arch σ =>
    rw [Place.a_arch, exp_add, ← Place.norm_hom]
    refine (Arith.norm_root_le (a := exp h) (hp.map _).ne_zero (hz.map _) ?_).trans ?_
    · intro n
      rw [coeff_map, (hp.map _).leadingCoeff, norm_one, mul_one]
      exact hc n
    · gcongr
      linarith [add_one_le_exp 1]
  | fin v =>
    rw [Place.a_fin, zero_add]
    exact Arith.abv_root_le v.abv v.nonarch hp.ne_zero hz (fun i => by simpa [hp.leadingCoeff] using hc i)

/-- Monic equations over a fixed ring of managed functions. -/
lemma roots {R : Type*} [CommRing R] (f : S → R →+* ℂ)
    (hf : ∀ a, Managed s (fun i => f i a))
    {P : R[X]} (hp : P.Monic)
    (hx : ∀ i, (P.map (f i)).IsRoot (x i)) : Managed s x := by
  obtain ⟨b,hb,h⟩ := all _ (fun n => hf (P.coeff n)) P.support
  refine ⟨_,.add .a hb,fun i => root _ (hp.map _) (hx i) (fun n => ?_)⟩
  rw [coeff_map]
  by_cases e : P.coeff n = 0
  · simp [e,exp_nonneg]
  · exact h n (mem_support_iff.mpr e) i

end Managed
end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build
end

end

section

/-! # Local bounds, truncated series at a place -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build

universe u

open Curves PowerSeries Places Real

variable {L : Line ℚ} {A : Cover L} {Z : Type u}
variable {v : Place} {b c h : ℝ} {M : ℕ}

def Safe (v : Place) (M : ℕ) (b : ℝ) (f : ℂ⟦X⟧) : Prop :=
  ∀ n ≤ M, v.abv (coeff n f) ≤ exp b

lemma log_nat (n : ℕ) : log n ≤ (n : ℝ) := by
  obtain rfl|hn := n.eq_zero_or_pos
  · simp
  · linarith [log_le_sub_one_of_pos (show (0:ℝ) < n by positivity)]

lemma log_succ (n : ℕ) : log ((n:ℝ)+1) ≤ n := by
  linarith [log_le_sub_one_of_pos (show 0 < (n:ℝ)+1 by positivity)]

namespace Safe
variable {f g : ℂ⟦X⟧}

lemma mono (hf : Safe v M b f) (le : b ≤ c) : Safe v M c f :=
  fun n hn => (hf n hn).trans (exp_le_exp.mpr le)

lemma zero : Safe v M b 0 := fun n _ => by rw [map_zero, map_zero]; positivity

lemma neg (hf : Safe v M b f) : Safe v M b (-f) :=
  fun n hn => by rw [map_neg, AbsoluteValue.map_neg]; exact hf n hn

lemma add (hf : Safe v M b f) (hg : Safe v M b g) :
    Safe v M (b+v.a) (f+g) := by
  intro n hn
  rw [map_add]
  refine (v.add_le (hf n hn) (hg n hn)).trans ?_
  have h : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  rw [exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left h v.a_nonneg]

lemma sub (hf : Safe v M b f) (hg : Safe v M b g) :
    Safe v M (b+v.a) (f-g) := sub_eq_add_neg f g ▸ hf.add hg.neg

lemma mul_X (hf : Safe v M b f) : Safe v M b (f*X) := by
  intro n hn
  cases n with
  | zero =>
    simp [coeff_zero_eq_constantCoeff, exp_nonneg]
  | succ n =>
    rw [coeff_succ_mul_X]
    exact hf n (by omega)

lemma mul_C (hf : Safe v M b f) {z : ℂ} (hz : v.abv z ≤ exp h) :
    Safe v M (b+h) (f*C z) :=
  fun n hn => by rw [coeff_mul_C]; exact v.mul_le (hf n hn) hz

lemma mul_path (hf : Safe v M b f) {P : Vertex A Z}
    (hz : v.abv P.z ≤ exp h) (hs : v.abv P.slope ≤ exp h) :
    Safe v M (b+h+v.a) (f * taylorSeries 0 P.path) := by
  rw [series_path, mul_add, ← mul_assoc]
  exact (hf.mul_C hz).add (hf.mul_X.mul_C hs)

lemma sum {ι : Type*} {s : Finset ι} {F : ι → ℂ⟦X⟧}
    (h : ∀ i ∈ s, Safe v M b (F i)) :
    Safe v M (v.a*s.card + b) (∑ i ∈ s, F i) := by
  intro n hn
  rw [map_sum]
  refine (v.sum_le (fun i hi => h i hi n hn)).trans ?_
  rw [exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (log_nat s.card) v.a_nonneg]

lemma mul (hf : Safe v M b f) (hg : Safe v M c g) :
    Safe v M (v.a*M + (b+c)) (f*g) := by
  intro n hn
  rw [coeff_mul]
  refine (v.sum_le (r := b+c) (fun i hi => ?_)).trans ?_
  · have : i.1+i.2=n := by simpa using hi
    exact v.mul_le (hf i.1 (by omega)) (hg i.2 (by omega))
  · rw [exp_le_exp, Finset.Nat.card_antidiagonal]
    push_cast
    exact add_le_add (mul_le_mul_of_nonneg_left
      ((log_succ _).trans (by exact_mod_cast hn)) v.a_nonneg) le_rfl

end Safe

lemma choose_le (v : Place) (n k : ℕ) :
    v.abv (n.choose k) ≤ exp (n*v.a) := by
  by_cases e : n.choose k = 0
  · simp [e,exp_nonneg]
  have h := v.int_le (n.choose k)
  push_cast at h
  rw [abs_of_nonneg (Nat.cast_nonneg _)] at h
  refine h.trans ?_
  have c : (n.choose k : ℝ) ≤ (2:ℝ)^n := by exact_mod_cast Nat.choose_le_two_pow n k
  rw [exp_le_exp, mul_comm _ v.a]
  refine mul_le_mul_of_nonneg_left ((log_le_iff_le_exp (by positivity)).mpr ?_) v.a_nonneg
  rw [← mul_one (n : ℝ), exp_natCast_mul]
  exact c.trans (pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _)

lemma power_le {x : ℂ} (hx : v.abv x ≤ exp h) (n : ℕ) :
    v.abv (x^n) ≤ exp (n*h) := by
  rw [map_pow, exp_natCast_mul]
  exact pow_le_pow_left₀ (AbsoluteValue.nonneg ..) hx _

lemma lift_t (P : Vertex A Z) (x : P.Sheets) :
    lift P.toPoint x P.path 0 A.t = taylorSeries 0 P.path := by
  apply taylorSeries_congr
  have h : P.path 0 ∈ Base L := P.path_zero.symm ▸ P.base.property
  exact ((P.path_analytic 0).continuousAt.eventually ((isOpen_U _).eventually_mem h)).mono
    fun z hz => A.z_directSection x hz

end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build
end

end

section

/-! # Managed radii for ordinary disks; section bounds -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build

open Curves Places Real

variable {v : Place} {S : Type*} {s : S → ℂ × Place}
variable {L : Line ℚ} {A : Cover L}

/-- Reciprocal control via managing a divided difference. -/
private lemma margin {x y : ℂ} {r : ℝ} (h : exp (-r) ≤ v.abv x)
    (hd : v.abv (x-y) < exp (-(v.a+r))) :
    exp (-(v.a+r)) ≤ v.abv y := by
  by_contra! k
  cases v with
  | arch σ =>
    have le := (Place.arch σ).abv.add_le (x-y) y
    rw [sub_add_cancel] at le
    rw [Place.a_arch] at hd k
    refine (not_lt_of_ge (h.trans le)) ((add_lt_add hd k).trans_le ?_)
    rw [← mul_two, show -r = -(1+r)+1 by ring, exp_add _ 1]
    gcongr; linarith [add_one_le_exp 1]
  | fin w =>
    have le := w.nonarch (x-y) y
    rw [sub_add_cancel] at le
    rw [Place.a_fin, zero_add] at hd k
    exact (not_lt_of_ge (h.trans le)) (max_lt hd k)

abbrev pe (L : Line ℚ) (z : ℂ) := L.d.eval₂ (algebraMap ℚ ℂ) z

lemma Managed.near {y : S → ℂ} (h : ∀ i, (s i).2.abv (y i - (s i).1) ≤ 1) :
    Managed s y := by
  simpa using (Managed.small h).add Managed.center

structure Radius (L : Line ℚ) (r : ℂ → Place → ℝ) : Prop extends Fund r where
  lower {t : ℂ} {v : Place} (ht : pe L t ≠ 0)
    {y : ℂ} (hy : v.abv (y-t) < exp (-r t v)) :
      exp (-r t v) ≤ v.abv (pe L y)

private structure Near where
  t : ℂ
  v : Place
  y : ℂ
  near : v.abv (y-t) ≤ 1

lemma radius (L : Line ℚ) : ∃ r, Radius L r := by
  have h : Managed (fun i : Near => (i.t,i.v)) Near.y := Managed.near Near.near
  obtain ⟨z,⟨c,hc,k⟩,e⟩ := Managed.center.diff_geo h L.d
  have hinv : Managed.Full (fun t => (pe L t)⁻¹) :=
    Managed.full_inv (z := pe L) (Managed.center.eval _)
  obtain ⟨b,hb,h⟩ := hinv
  refine ⟨_, (Fund.a.add hb).add hc, ?_⟩
  intro t v ht y hy
  let i : Near := ⟨t,v,y,hy.le.trans (exp_le_one_iff.mpr (neg_nonpos.mpr
    (((Fund.a.add hb).add hc).nonneg t v)))⟩
  have t0 : exp (-b t v) ≤ v.abv (pe L t) := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (v.abv.pos_iff.mpr ht), ← map_inv₀]
    exact h (t,v)
  have diff : pe L t - pe L y = (t-y)*z i := e i
  refine le_trans ?_ (margin t0 ?_)
  · rw [exp_le_exp]; linarith [hc.nonneg t v]
  · rw [diff, map_mul, show t-y = -(y-t) by ring, AbsoluteValue.map_neg]
    calc
      _ ≤ v.abv (y-t) * exp (c t v) :=
        mul_le_mul_of_nonneg_left (k i) (AbsoluteValue.nonneg ..)
      _ < exp (-(v.a+b t v+c t v)) * exp (c t v) :=
        mul_lt_mul_of_pos_right hy (exp_pos _)
      _ = _ := by rw [← exp_add]; ring_nf

namespace Radius
variable {r : ℂ → Place → ℝ} (h : Radius L r)
include h

lemma ordinary {t : ℂ} (ht : pe L t ≠ 0)
    {y : ℂ} (hy : v.abv (y-t) < exp (-r t v)) : pe L y ≠ 0 :=
  v.abv.pos_iff.mp ((exp_pos _).trans_le (h.lower ht hy))

lemma line (p : S → Sol (algebraMap ℚ ℂ) L.R) (ht : ∀ i, pe L (s i).1 ≠ 0)
    (hp : ∀ i, (s i).2.abv (p i L.t - (s i).1) < exp (-r (s i).1 (s i).2))
    (a : L.R) :
    Managed s (fun i => p i a) := by
  have hm : Managed s (fun i => p i L.t) :=
    Managed.near (fun i => (hp i).le.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (h.nonneg ..))))
  have inv : Managed s (fun i => (pe L (p i L.t))⁻¹) := by
    refine ⟨r,h.toFund,fun i => ?_⟩
    have l := h.lower (ht i) (hp i)
    dsimp only
    rw [map_inv₀, inv_le_comm₀ ((exp_pos _).trans_le l) (exp_pos _), ← exp_neg]
    exact l
  obtain ⟨n,b,e⟩ := IsLocalization.Away.surj L.d a
  have eq i : p i a = b.eval₂ (algebraMap ℚ ℂ) (p i L.t) * ((pe L (p i L.t))⁻¹)^n := by
    rw [pe, ← L.sol_poly, ← L.sol_poly, ← e, map_mul, map_pow, inv_pow]
    exact (mul_inv_cancel_right₀ (pow_ne_zero n
      ((L.d_unit.map (p i)).ne_zero)) _).symm
  rw [funext eq]
  exact (hm.eval b).mul (inv.pow n)

lemma sheetValue (p : S → A.Pt (algebraMap ℚ ℂ)) (ht : ∀ i, pe L (s i).1 ≠ 0)
    (hp : ∀ i, (s i).2.abv (A.z (p i) - (s i).1) < exp (-r (s i).1 (s i).2))
    (a : A) :
    Managed s (fun i => p i a) := by
  obtain ⟨P,hP,e⟩ := Algebra.IsIntegral.isIntegral (R := L.R) a
  exact Managed.roots (fun i => ((p i).restrict L.R).toRingHom)
    (h.line (fun i => (p i).restrict L.R) ht hp) hP
    (fun i => Sol.isRoot_restrict e (p i))

end Radius

private structure Sample (A : Cover L) (r : ℂ → Place → ℝ) where
  t : ℂ
  v : Place
  p : A.Pt (algebraMap ℚ ℂ)
  good : pe L t ≠ 0
  near : v.abv (A.z p - t) < exp (-r t v)

lemma Radius.uniform {r} (h : Radius L r) {ι : Type*} [Fintype ι] (a : ι → A) :
    ∃ b, Fund b ∧ ∀ (t) (v : Place) (p : A.Pt (algebraMap ℚ ℂ)), pe L t ≠ 0 →
      v.abv (A.z p - t) < exp (-r t v) → ∀ i, v.abv (p (a i)) ≤ exp (b t v) := by
  have f := h.sheetValue (s := fun x : Sample A r => (x.t,x.v)) Sample.p Sample.good Sample.near
  obtain ⟨b,hb,k⟩ := Managed.all _ (fun i => f (a i)) Finset.univ
  exact ⟨b,hb,fun t v p ht hp i => k i (Finset.mem_univ _) ⟨t,v,p,ht,hp⟩⟩

end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build
end

end

section

/-! # Local spectral estimates and height cost -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build

open Curves Places Real

universe u
variable {L : Line ℚ} {A : Cover L} {Z : Type u}
variable {g : ℕ} {b c : ℝ}

def ht (x : ℂ) (v : Place) := max (v.log x) 0

lemma ht_nn (x : ℂ) (v : Place) : 0 ≤ ht x v := le_max_right _ _

lemma ht_light (x : ℂ) : Light (ht x) := (LogBoundedOn.log x).max .zero

private lemma onto (v : Place) : Function.Surjective v.hom := by
  cases v with
  | arch σ => exact σ.surjective
  | fin w => exact fun y => ⟨y,rfl⟩

private abbrev inc (v : Place) := v.hom.comp (algebraMap ℚ ℂ)

variable [Cover.SpectralKit]

private lemma db (hg : A.SplittingBudget g) (v : Place) {t : v.Ω}
    (hd : ∀ z, ‖z-t‖ < exp (-c) → L.d.eval₂ (inc v) z ≠ 0) :
    ∃ S, A.DiskBounds (inc v) t (exp (-c)) S ∧
      exp (-(c+2*ht ((g : ℂ)⁻¹) v)) ≤ S := by
  cases v with
  | arch σ =>
    refine ⟨_,Cover.SpectralKit.diskComplex _ _ (exp_pos _) hd,?_⟩
    rw [exp_le_exp]
    linarith [ht_nn ((g : ℂ)⁻¹) (.arch σ)]
  | fin w =>
    let v := Place.fin w
    have hp : 0 < v.abv g := v.abv.pos_iff.mpr (by exact_mod_cast hg.ne_zero)
    have t' : exp (- ht ((g : ℂ)⁻¹) v) ≤ ‖(g : v.Ω)‖ := by
      rw [← map_natCast v.hom, Place.norm_hom,
        exp_neg, inv_le_comm₀ (exp_pos _) hp, ← map_inv₀]
      exact v.le_exp_max_log _
    refine ⟨_,Cover.SpectralKit.diskFinite _ _ hg (exp_pos _) hd,?_⟩
    rw [neg_add, ← mul_neg, exp_add, two_mul, exp_add, ← sq]
    gcongr

lemma place_cauchy (hg : A.SplittingBudget g) (v : Place) {t : ℂ}
    (hd : ∀ z, v.abv (z-t) < exp (-c) → pe L z ≠ 0)
    {a : A} (hb : ∀ y : A.Pt (algebraMap ℚ ℂ), v.abv (A.z y - t) < exp (-c) →
      v.abv (y a) ≤ exp b)
    (x : A.Fiber (algebraMap ℚ ℂ) t) (n : ℕ) :
    v.abv (x.val (A.hasse n a)) ≤ exp (b + n*(c+2*ht ((g : ℂ)⁻¹) v)) := by
  have hd' : ∀ z, ‖z - v.hom t‖ < exp (-c) → L.d.eval₂ (inc v) z ≠ 0 := by
    intro z h
    obtain ⟨w,rfl⟩ := onto v z
    rw [← map_sub, Place.norm_hom] at h
    rw [inc, ← Polynomial.hom_eval₂]
    exact (map_ne_zero v.hom).mpr (hd w h)
  have hb' : ∀ y : A.Pt (inc v), ‖A.z y - v.hom t‖ < exp (-c) → ‖y a‖ ≤ exp b := by
    intro y h
    obtain ⟨w,e⟩ := onto v (A.z y)
    rw [← e, ← map_sub, Place.norm_hom] at h
    let z := (A.mapFiber v.hom (x := w) (ι := algebraMap ℚ ℂ)).symm ⟨y,e.symm⟩
    have ez : v.hom (z.val a) = y a := A.mapFiber_symm_apply ..
    rw [← ez, Place.norm_hom]
    exact hb _ (by rwa [z.property])
  obtain ⟨_,d,k⟩ := db hg v hd'
  have h := d.cauchy (exp_nonneg b) hb' (A.pushFiber v.hom x) n
  rw [Cover.coeff_taylor] at h
  change ‖v.hom (x.val (A.hasse n a))‖ * _ ≤ _ at h
  rw [Place.norm_hom] at h
  set m := c+2*ht ((g : ℂ)⁻¹) v
  apply le_of_mul_le_mul_right _ (show 0 < exp (-m) ^ n by positivity)
  rw [← exp_natCast_mul, ← exp_add, show b+n*m+n*-m = b by ring, exp_natCast_mul]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exp_nonneg _) k _) (AbsoluteValue.nonneg ..)).trans h

end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build
end

end

section

/-! # Local cost of the Taylor-truncated gate -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build

universe u

open Curves PowerSeries Places Real

variable {L : Line ℚ} {A : Cover L} {Z : Type u}
variable {v : Place} {b c h : ℝ} {M : ℕ}

/-- Sections used in our gates. -/
def wing (A : Cover L) : (Fin A.deg ⊕ Fin A.deg) → A :=
  Sum.elim (A.traceDual A.basis) A.basis

/-- Input estimates at one end of the step.
`h` is the local cost per Taylor order; `b` a surcharge
allowed more dependence on the cover. -/
structure Spot (v : Place) (P : Vertex A Z) (h b : ℝ) : Prop where
  fee : v.a ≤ h
  z : v.abv P.z ≤ exp h
  slope : v.abv P.slope ≤ exp h
  slots (i) (x : P.Sheets) (n : ℕ) :
    v.abv (x.val (A.hasse n (wing A i))) ≤ exp (b+n*h)
  deg : v.a * A.deg ≤ b
  inv : v.log ((A.deg : ℂ)⁻¹) ≤ b

variable {P Q : Vertex A Z}
namespace Spot

lemma nonneg (p : Spot v P h b) : 0 ≤ h := v.a_nonneg.trans p.fee

lemma surcharge (p : Spot v P h b) : 0 ≤ b :=
  (mul_nonneg v.a_nonneg (Nat.cast_nonneg _)).trans p.deg

lemma mono (p : Spot v P h b) {h' b'} (hh : h ≤ h') (hb : b ≤ b') : Spot v P h' b' where
  fee := p.fee.trans hh
  z := p.z.trans (exp_le_exp.mpr hh)
  slope := p.slope.trans (exp_le_exp.mpr hh)
  slots i x n := (p.slots i x n).trans (by gcongr)
  deg := p.deg.trans hb
  inv := p.inv.trans hb

lemma abv_lift (p : Spot v P h b) (x : P.Sheets) (w) (i n : ℕ) :
    v.abv (coeff n (lift P.toPoint x P.path 0 (A.hasse i (wing A w)))) ≤
      exp (b+3*(n+i)*h) := by
  rw [lift_coeff, Cover.hasse_hasse, map_mul x.val, map_natCast]
  refine (v.mul_le (power_le p.slope _) (v.mul_le (choose_le ..) (p.slots _ _ _))).trans ?_
  rw [exp_le_exp, Nat.cast_add]
  linarith [mul_nonneg (Nat.cast_nonneg i) p.nonneg,
    mul_le_mul_of_nonneg_left p.fee (show (0:ℝ) ≤ n+i by positivity)]

lemma safe_seat (p : Spot v P h b) (q : Spot v Q h b)
    (M K : ℕ) (x : P.Sheets) (w) (j : ℕ) {i : ℕ} (hi : i ≤ K) :
    Safe v M (b+3*(M+K)*h + 4*j*h)
      (seat (lift P.toPoint x P.path 0) (wing A w) (taylorSeries 0 Q.path) j i) := by
  induction j generalizing i with
  | zero =>
    rw [seat_base]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    intro n hn
    have := p.nonneg
    exact (p.abv_lift _ _ _ _).trans (by gcongr)
  | succ j ih =>
    rw [seat_rec, lift_t, mul_sub]
    have r := ((ih hi).mul_path p.z p.slope).sub ((ih hi).mul_path q.z q.slope)
    refine (Safe.add ?_ r).mono ?_
    · split
      · exact (ih (by omega)).mono (by linarith [p.nonneg,v.a_nonneg])
      · exact Safe.zero
    · push_cast
      linarith [p.fee]

lemma safe_seat' (p : Spot v P h b) (q : Spot v Q h b)
    (M D : ℕ) (x : P.Sheets) (w) {j i : ℕ} (hj : j ≤ 2*D) (hi : i ≤ 2*D) :
    Safe v M (b+20*(D+M)*h)
      (seat (lift P.toPoint x P.path 0) (wing A w) (taylorSeries 0 Q.path) j i) := by
  refine (p.safe_seat q M _ x w j hi).mono ?_
  have hj' : (j : ℝ) ≤ 2*D := by exact_mod_cast hj
  push_cast
  linarith [mul_le_mul_of_nonneg_right hj' p.nonneg, mul_nonneg (Nat.cast_nonneg D) p.nonneg,
    mul_nonneg (Nat.cast_nonneg M) p.nonneg]

lemma fee_mul (p : Spot v P h b) (n : ℕ) : 0 ≤ v.a*n ∧ v.a*n ≤ h*n :=
  ⟨mul_nonneg v.a_nonneg (by positivity), mul_le_mul_of_nonneg_right p.fee (by positivity)⟩

lemma safe_curl (p : Spot v P h b) (q : Spot v Q h b)
    (M D : ℕ) (j i : Fin D) (x : P.Sheets) (y : Q.Sheets) :
    Safe v M (3*b+50*(D+M)*h) (curl P Q D j i x y) := by
  have hj : j.val ≤ 2*D := by omega
  have hi : i.val ≤ 2*D := by omega
  simp only [curl, join, lift_t]
  have t := Safe.sum (s := Finset.univ) fun w _ =>
    Safe.sum (s := Finset.range (2*D)) fun r hr =>
      (p.safe_seat' q M D x (.inl w) hj (Finset.mem_range.mp hr).le).mul
        (q.safe_seat' p M D y (.inr w) (Finset.mem_range.mp hr).le hi)
  simp only [Finset.card_range, Finset.card_univ, Fintype.card_fin, wing,
    Sum.elim_inl, Sum.elim_inr, Nat.cast_mul, Nat.cast_ofNat] at t
  exact t.mono (by linarith [p.deg,p.fee_mul M,p.fee_mul D])

open MatrixHeight
variable [Fintype Z] [DecidableEq Z]

lemma trip_coeff_pays (p : Spot v P h b) (q : Spot v Q h b)
    (D M : ℕ) {n : ℕ} (hn : n ≤ M) :
    LocalBound v (6*b+60*(D+M)*h) ((trip P Q D M).map fun r => r.coeff n) := by
  let c := v.log ((A.deg : ℂ)⁻¹) +
    (2*log A.deg * v.a + (3*b+50*(D+M)*h))
  refine (pays_blocks (b := c) (fun i j => ?_)).mono ?_
  · let f x y := coeff n (curl P Q D j i x y)
    have e : ((trip P Q D M).map fun r => r.coeff n).submatrix (Prod.mk i) (Prod.mk j) =
        mix P.toPoint Q.toPoint f :=
      Matrix.ext fun a d => trip_coeff P Q D M hn (i,a) (j,d)
    rw [e]
    exact pays_mix _ _ _ fun x y => p.safe_curl q M D j i x y n hn
  · dsimp [c]
    linarith [p.inv,p.deg,p.fee_mul D,p.fee_mul M,
      mul_le_mul_of_nonneg_left (log_nat A.deg) v.a_nonneg]

lemma pays (p : Spot v P h b) (q : Spot v Q h b) (D M : ℕ) :
    LocalPolyBound v M (6*b+100*(D+M)*h) (trip P Q D M) := by
  refine (LocalPolyBound.of_coeff (trip_degree P Q D M)
    (fun _ => p.trip_coeff_pays q D M)).mono le_rfl ?_
  linarith [mul_le_mul_of_nonneg_left (log_succ M) v.a_nonneg,
    p.fee_mul D,p.fee_mul M]

end Spot
end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build
end

end

/-! # HeightEstimates -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build

open Curves Places Real

universe u
variable {L : Line ℚ} {A : Cover L} {Z : Type u}
variable {g : ℕ} {b c : ℝ}

open MatrixHeight

variable {μ : Law} {P Q : Vertex A Z}

def PaidSpot (μ : Law) (P : Vertex A Z) (C B : ℝ) : Prop :=
  ∃ h b, Light h ∧ Light b ∧ μ.mean h ≤ C ∧ μ.mean b ≤ B ∧
    ∀ v, Spot v P (h v) (b v)

lemma PaidSpot.trip [Fintype Z] [DecidableEq Z]
    (hp : PaidSpot μ P c b) (hq : PaidSpot μ Q c b) (D M : ℕ) :
    MeanPolyBound μ M (6*(b+b)+100*(D+M)*(c+c)) (trip P Q D M) := by
  obtain ⟨h,a,lh,la,mh,ma,p⟩ := hp
  obtain ⟨i,d,li,ld,mi,md,q⟩ := hq
  refine ⟨(fun v => 6*(a v+d v)+100*(D+M)*(h v+i v)), ?_, ?_, ?_, ?_⟩
  · exact ((la.add ld).const_mul _).add ((lh.add li).const_mul _)
  · intro v
    have := (p v).surcharge; have := (q v).surcharge
    have := (p v).nonneg; have := (q v).nonneg
    positivity
  · rw [mean_add, mean_const_mul, mean_const_mul, mean_add, mean_add]
    gcongr
  · intro v
    exact ((p v).mono (le_add_of_nonneg_right (q v).nonneg)
      (le_add_of_nonneg_right (q v).surcharge)).pays
        ((q v).mono (le_add_of_nonneg_left (p v).nonneg)
          (le_add_of_nonneg_left (p v).surcharge)) D M

lemma height_nat (μ : Law) (n : ℕ) : μ.h n ≤ log n := by
  rw [← one_mul (log _), ← μ.mean_a, ← mean_mul_const]
  refine μ.h_le (LogBoundedOn.a.mul_const (log n))
    (fun v => mul_nonneg v.a_nonneg (Real.log_natCast_nonneg n)) ?_
  intro v
  simpa using v.int_le n

lemma height_nat_inv (μ : Law) (n : ℕ) :
    μ.mean (ht ((n:ℂ)⁻¹)) ≤ log n := (μ.h_inv _).le.trans (height_nat ..)

variable [Cover.SpectralKit]

lemma paidSpot (L : Line ℚ) :
    ∃ C, 1 ≤ C ∧ ∀ A : Cover L,
    ∃ B, 0 ≤ B ∧ ∀ (g : ℕ), A.SplittingBudget g →
      ∀ (μ : Law) (H : ℝ) (Z : Type u) (P : Vertex A Z),
        μ.h P.z ≤ H → μ.h P.slope ≤ H →
        PaidSpot μ P (C*(1+H+log g)) (B*(1+H+log g)) := by
  obtain ⟨r,R⟩ := radius L
  obtain ⟨C,hC,cost⟩ := R.bound
  refine ⟨C+4,by linarith,fun A => ?_⟩
  obtain ⟨e,E,k⟩ := R.uniform (wing A)
  obtain ⟨B,hB,surcharge⟩ := E.bound
  refine ⟨B+2*A.deg, by positivity, ?_⟩
  intro g hg μ H Z P hz hs
  have hH := (μ.h_nonneg P.z).trans hz
  have hn := Real.log_natCast_nonneg g
  refine ⟨(fun v => v.a + ht P.z v + ht P.slope v + (r P.z v + 2*ht ((g:ℂ)⁻¹) v)),
    (fun v => e P.z v + v.a*A.deg + ht ((A.deg:ℂ)⁻¹) v), ?_, ?_, ?_, ?_, ?_⟩
  · exact ((LogBoundedOn.a.add (ht_light _)).add (ht_light _)).add
      ((R.light _).add ((ht_light _).const_mul _))
  · exact ((E.light _).add (LogBoundedOn.a.mul_const _)).add (ht_light _)
  · rw [mean_add, mean_add, mean_add, mean_add, mean_const_mul, μ.mean_a]
    have hc : μ.mean (r P.z) ≤ C * (1+H+log g) :=
      (cost P.z μ).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
    change μ.mean (ht P.z) ≤ H at hz
    change μ.mean (ht P.slope) ≤ H at hs
    linarith [height_nat_inv μ g]
  · rw [mean_add, mean_add, mean_mul_const, μ.mean_a]
    have hc : μ.mean (e P.z) ≤ B * (1+H+log g) :=
      (surcharge P.z μ).trans (mul_le_mul_of_nonneg_left (by linarith) hB)
    linarith [(height_nat_inv μ A.deg).trans (log_nat _),
      mul_nonneg (Nat.cast_nonneg A.deg) (add_nonneg hH hn)]
  · intro v
    have := v.a_nonneg; have := ht_nn P.z v; have := ht_nn P.slope v
    have := R.nonneg P.z v; have := ht_nn ((g:ℂ)⁻¹) v
    have := E.nonneg P.z v; have := mul_nonneg v.a_nonneg (Nat.cast_nonneg A.deg)
    have := ht_nn ((A.deg:ℂ)⁻¹) v
    constructor
    · linarith
    · exact (show v.abv P.z ≤ exp (ht P.z v) from v.le_exp_max_log _).trans
        (exp_le_exp.mpr (by linarith))
    · exact (show v.abv P.slope ≤ exp (ht P.slope v) from v.le_exp_max_log _).trans
        (exp_le_exp.mpr (by linarith))
    · intro i x n
      refine (place_cauchy hg v (fun _ h => R.ordinary P.toPoint.good h)
        (fun y h => k _ v y P.toPoint.good h i) x n).trans ?_
      exact exp_le_exp.mpr (add_le_add (by linarith)
        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)))
    · linarith
    · exact (le_max_left ..).trans (le_add_of_nonneg_left (by linarith))

end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves Build
universe u

theorem HeightEstimates.of_estimates [Cover.SpectralKit] : HeightEstimates.{u} where
  mirror _ := Build.mirror
  height L := by
    obtain ⟨C,hC,k⟩ := paidSpot.{u} L
    refine ⟨200*C, by linarith, fun A _ => ?_⟩
    obtain ⟨B,hB,l⟩ := k A
    refine ⟨12*B,by positivity,?_⟩
    intro g hg μ H Z _ _ P Q hp hp' hq hq' D M
    specialize l g hg μ H Z
    exact ((l P hp hp').trip (l Q hq hq') D M).mono le_rfl (le_of_eq (by ring))

end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
