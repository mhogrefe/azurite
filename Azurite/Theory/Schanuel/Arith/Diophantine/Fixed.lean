/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Arith/Diophantine/Fixed.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Arith.Diophantine.Eliminate
import Azurite.Theory.Schanuel.Arith.AlgHeight.Roots
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Azurite.Theory.Schanuel.OAI.Analysis.RealBounds

set_option linter.all false -- as in the upstream build

/-!
# Diophantine transfer and fixed degrees

* Pay fixed powers in degrees and a fixed degree-polynomial factor in height
  to eliminate any fixed number of successive root choices. The bound
  on absolute log size of nonzero values then grows by a constant factor.
* Similar transfer from integer coefficients, paying also with number field degree.
* First application: finite-type measures. (Later also used for growing degrees.)
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Arith.Dioph

open MvPolynomial Real Elim

variable {K ι κ : Type*} [NormedField K]

lemma log2_le : log 2 ≤ 1 := by
  exact (log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)

lemma le_log2 : 2⁻¹ ≤ log 2 := by
  refine le_trans ?_ (one_sub_inv_le_log_of_pos (by norm_num))
  norm_num

lemma log_bounds {z : K} (hz : z ≠ 0) {B : ℝ} :
    |log ‖z‖| ≤ B ↔ exp (-B) ≤ ‖z‖ ∧ ‖z‖ ≤ exp B := by
  rw [abs_le, le_log_iff_exp_le (norm_pos_iff.mpr hz), log_le_iff_le_exp (norm_pos_iff.mpr hz)]

lemma two_pow_neg_le {M B : ℝ} (hM : 0 ≤ M) (h : 2 * M ≤ B) :
    (2 : ℝ) ^ (-B) ≤ exp (-M) := by
  rw [rpow_def_of_pos zero_lt_two, exp_le_exp, mul_neg, neg_le_neg_iff]
  exact le_trans (by simp) (mul_le_mul le_log2 h (by positivity) OAI.Analysis.zero_lt_log_two.le)

lemma two_pow_le (B : ℝ) (hB : 0 ≤ B) :
    (2 : ℝ) ^ B ≤ exp B := by
  rw [rpow_def_of_pos zero_lt_two, exp_le_exp]
  exact mul_le_of_le_one_left hB log2_le

lemma le_two_pow {M B : ℝ} (hM : 0 ≤ M) (h : 2 * M ≤ B) :
    exp M ≤ (2 : ℝ) ^ B := by
  have q := two_pow_neg_le hM h
  rwa [rpow_neg zero_le_two, exp_neg, inv_le_inv₀ (by positivity) (by positivity)] at q

lemma holds_cost {R : Type*} [CommRing R] [Algebra R K]
    {x : ι → K} {A : MvPolynomial (Option ι) R} {y : K} {M : ℝ}
    (hy : Holds x A y) (hy0 : y ≠ 0) (hM : 1 ≤ M)
    (hb : ∀ j, aeval x ((optionEquivLeft R ι A).coeff j) ≠ 0 →
      |log ‖aeval x ((optionEquivLeft R ι A).coeff j)‖| ≤ M) :
    |log ‖y‖| ≤ 3 * M := by
  simp_rw [← coeff_atTuple] at hb
  exact (abs_log_norm_root_le hy.1 hy.2 hy0 hb).trans (by linarith [log2_le])

def BiInt (x : ι → K) (d h M : ℝ) : Prop :=
  ∀ ⦃f⦄, IntMvSize d h f → aeval x f ≠ 0 → |log ‖aeval x f‖| ≤ M


variable [CharZero K]

/-- Bound on absolute log modulus for all nonzero evaluations at the given
degree, coefficient-field degree and height bounds. -/
def Bi (x : ι → K) (d e h M : ℝ) : Prop :=
  ∀ ⦃f : MvPolynomial ι (algebraicClosure ℚ K)⦄, MvSize d e h f →
    aeval x f ≠ 0 → |log ‖aeval x f‖| ≤ M

variable {x : ι → K} {d e h M : ℝ}

namespace Bi

lemma mono (hb : Bi x d e h M) {d' e' h' M' : ℝ}
    (hd : d' ≤ d) (he : e' ≤ e) (hh : h' ≤ h) (hM : M ≤ M') :
    Bi x d' e' h' M' :=
  fun {_} hf hne ↦ (hb (hf.mono hd he hh) hne).trans hM

lemma comp (hb : Bi x d e h M) {r : κ → ι} (hr : Function.Injective r) :
    Bi (x ∘ r) d e h M := by
  intro f hf
  rw [← aeval_rename]
  exact hb (hf.rename hr)

lemma of_surj {r : κ → ι} (hr : Function.Surjective r) (hb : Bi (x ∘ r) d e h M) :
    Bi x d e h M := by
  obtain ⟨g, hg⟩ := hr.hasRightInverse
  have := hb.comp hg.injective
  rwa [Function.comp_assoc, hg.id, Function.comp_id] at this

variable [Finite ι]

lemma snoc (hd : Nat.card ι + (2 : ℝ) ≤ d) (he : 1 ≤ e) (hh : 1 ≤ h) (hM : 1 ≤ M)
    (hb : Bi x (d^6) (e^6) (d^6 * h) M)
    {A : MvPolynomial (Option ι) (algebraicClosure ℚ K)}
    (hA : MvSize d e h A) {y : K} (hy : Holds x A y) :
    Bi (snoc x y) d e h (3 * M) := by
  intro f hf hne
  obtain ⟨R, hR, hr⟩ := eliminate_root hy hd he hh hA hf
  exact holds_cost hr hne hM (fun j ↦ hb (hR.optionCoeff j))

lemma of_int (hd : Nat.card ι + (2 : ℝ) ≤ d) (hh : 1 ≤ h) (hM : 1 ≤ M)
    (hb : BiInt x (d^6) (d^6 * h) M) :
    Bi x d d h (3 * M) := by
  intro f hf hne
  obtain ⟨R, hR, hr⟩ := eliminate_coeff x hd hh hf
  exact holds_cost hr hne hM (fun j ↦ hb (hR.optionCoeff j))

end Bi

/-- Successive choices with bounded equations. -/
def Paths (x : ι → K) {s : ℕ} (y : Fin s → K) (d e h : ℝ) : Prop :=
  ∀ i : Fin s, ∃ A : MvPolynomial (Option (ι ⊕ Fin i.val)) (algebraicClosure ℚ K),
    MvSize d e h A ∧
    Holds (Sum.elim x (fun j ↦ y (Fin.castLE i.isLt.le j))) A (y i)

private lemma Bi.shift {k : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) (he : 1 ≤ e) (hh : 1 ≤ h)
    (hb : Bi x (d^(12*k)) (e^(12*k)) (d^(12*k) * h) M) :
    Bi x ((d^6)^k) ((e^6)^k) ((d^6)^k * (d^6 * h)) M := by
  rw [← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
  exact hb.mono (pow_le_pow_right₀ hd (by omega)) (pow_le_pow_right₀ he (by omega))
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd (by omega)) (by positivity)) le_rfl

private lemma regroup {s : ℕ} {y : Fin (s+1) → K}
    (hb : Bi (snoc (Sum.elim x (fun j ↦ y (Fin.castSucc j))) (y (Fin.last s))) d e h M) :
    Bi (Sum.elim x y) d e h M := by
  let r : Option (ι ⊕ Fin s) → ι ⊕ Fin (s+1) :=
    snoc (Sum.map id Fin.castSucc) (.inr (Fin.last s))
  have hr : Function.Surjective r := by
    rintro (i|j)
    · exact ⟨some (.inl i), rfl⟩
    · induction j using Fin.lastCases
      · exact ⟨none, rfl⟩
      · exact ⟨some (.inr _), rfl⟩
  apply Bi.of_surj hr
  convert hb using 1
  funext i
  rcases i with _ | (i | j) <;> rfl

lemma Bi.paths [Finite ι] {s : ℕ} {y : Fin s → K}
    (hy : Paths x y d e h)
    (hd : (Nat.card ι : ℝ) + s + 2 ≤ d) (he : 1 ≤ e) (hh : 1 ≤ h) (hM : 1 ≤ M)
    (hb : Bi x (d^(12^s : ℕ)) (e^(12^s : ℕ)) (d^(12^s : ℕ) * h) M) :
    Bi (Sum.elim x y) d e h (3^s * M) := by
  induction s generalizing d e h with
  | zero =>
    have hd' : 1 ≤ d := by linarith [Nat.cast_nonneg (α := ℝ) (Nat.card ι)]
    simp only [pow_zero, one_mul, pow_one] at hb ⊢
    exact Bi.of_surj (r := Sum.inl) (fun | .inl i => ⟨i, rfl⟩ | .inr j => j.elim0)
      (hb.mono le_rfl le_rfl (le_mul_of_one_le_left (by positivity) hd') le_rfl)
  | succ s ih =>
    have hd' : (Nat.card ι : ℝ) + s + 2 ≤ d := by linarith [Nat.cast_succ (R := ℝ) s]
    have d1 : 1 ≤ d := by linarith [show (0 : ℝ) ≤ Nat.card ι + s by positivity]
    have d6 : d ≤ d^6 := le_self_pow₀ d1 (by decide)
    have e6 : e ≤ e^6 := le_self_pow₀ he (by decide)
    have h6 : h ≤ d^6 * h := le_mul_of_one_le_left (by positivity) (d1.trans d6)
    have hb' := ih (y := fun i ↦ y i.castSucc) (fun i => (hy i.castSucc).imp fun A ⟨hA, ha⟩ =>
      ⟨hA.mono d6 e6 h6, ha⟩) (hd'.trans d6) (he.trans e6) (hh.trans h6)
      ((pow_succ' 12 s ▸ hb).shift (by exact Nat.one_le_pow _ _ (by decide)) d1 he hh)
    obtain ⟨A, hA, ha⟩ := hy (Fin.last s)
    rw [pow_succ', mul_assoc]
    exact regroup (Bi.snoc (by simpa [Nat.card_sum, Nat.card_fin] using hd') he hh
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hM) hb' hA ha)

lemma paths_of_individual {s : ℕ} {y : Fin s → K}
    (hy : ∀ i, ∃ A : MvPolynomial (Option ι) (algebraicClosure ℚ K),
      MvSize d e h A ∧ Holds x A (y i)) :
    Paths x y d e h := by
  intro i
  obtain ⟨A, hA, ha⟩ := hy i
  exact ⟨_, hA.rename (Option.map_injective Sum.inl_injective), (holds_rename ..).mpr ha⟩

end OAI.NumberTheory.Transcendence.Arith.Dioph
