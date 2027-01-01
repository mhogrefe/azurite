/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.PsiCell
public import Azurite.AzBigExpFloat.Equiv.DigammaBracket
public import Azurite.AzBigExpFloat.Equiv.GammaQuotNear
public import Azurite.AzBigExpFloat.Equiv.RoundToInteger

@[expose] public section

/-!
# Equivalence: bounds of `ψ` on an interval without poles

`sameCell_spec`, `psiOn_spec`.
-/

namespace Azurite.AzBigExpFloat

open Azurite.DLMF (psiR)

/-- What `sameCell` says. -/
theorem sameCell_spec {lo hi : AzBigExpFloat} {lv hv : ℝ} (hl : lo.toVal = some (lv : EReal))
    (hh : hi.toVal = some (hv : EReal)) (h : sameCell lo hi = true) :
    (∀ t ∈ Set.Icc lv hv, ∀ m : ℕ, t ≠ -m) ∧ MonotoneOn psiR (Set.Icc lv hv) := by
  unfold sameCell at h
  rw [Bool.or_eq_true, lt_eq_true_iff toVal_zero' hl] at h
  rcases h with h | h
  · exact ⟨fun t ht => pos_ne_neg_nat (h.trans_le ht.1), DLMF.psiR_mono.mono fun t ht => h.trans_le ht.1⟩
  · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, lt_eq_true_iff hh toVal_zero', Bool.not_eq_true',
      Bool.not_eq_true', beq_iff_eq] at h
    obtain ⟨⟨⟨h0, hi1⟩, hi2⟩, ht⟩ := h
    rcases lt_or_ge hv lv with hlt | hle
    · rw [Set.Icc_eq_empty (not_le.mpr hlt)]
      exact ⟨fun t ht => absurd ht (Set.notMem_empty _), fun t ht => absurd ht (Set.notMem_empty _)⟩
    have n1 : ¬ ∃ k : ℤ, lv = k := fun h => by rw [(isInteger_iff_of_toVal hl).mpr h] at hi1; cases hi1
    have n2 : ¬ ∃ k : ℤ, hv = k := fun h => by rw [(isInteger_iff_of_toVal hh).mpr h] at hi2; cases hi2
    obtain ⟨a1, a2⟩ := truncToAzInt_spec hl
    obtain ⟨b1, b2⟩ := truncToAzInt_spec hh
    rw [← ht] at b1 b2
    obtain ⟨z, hz⟩ : ∃ z : ℤ, z = (truncToAzInt lo).toInt := ⟨_, rfl⟩
    rw [← hz] at a1 a2 b1 b2
    rw [abs_of_neg h0] at b2
    have hz0 : z ≤ 0 := by
      have h1 := abs_lt.mp b1
      have : (z : ℝ) < 1 := by linarith
      have : z < 1 := by exact_mod_cast this
      omega
    have hz0' : (z : ℝ) ≤ 0 := by exact_mod_cast hz0
    rw [abs_of_nonpos hz0'] at b2
    have hhz : hv < z := lt_of_le_of_ne (by linarith) fun h => n2 ⟨z, h⟩
    have hlz : (z : ℝ) - 1 < lv := by linarith [(abs_lt.mp a1).1, (abs_lt.mp a1).2]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, z = -(n : ℤ) := ⟨z.natAbs, by omega⟩
    rw [hn] at hhz hlz
    push_cast at hhz hlz
    have hsub : Set.Icc lv hv ⊆ Set.Ioo (-((n + 1 : ℕ) : ℝ)) (-((n + 1 : ℕ) : ℝ) + 1) := fun t ht =>
      ⟨by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩
    exact ⟨fun t ht => DLMF.not_neg_nat_of_mem_Ioo (hsub ht), (DLMF.psiR_strictMonoOn (by omega)).monotoneOn.mono hsub⟩

/-- **`psiOn` bounds `ψ`.** -/
theorem psiOn_spec {lo hi l u : AzBigExpFloat} {lv hv : ℝ} (hl : lo.toVal = some (lv : EReal)) (hh : hi.toVal = some (hv : EReal)) (hle : lv ≤ hv)
    (h : psiOn lo hi = some (l, u)) : ∃ a b : ℝ, l.toVal = some (a : EReal) ∧ u.toVal = some (b : EReal) ∧
      (∀ t ∈ Set.Icc lv hv, ∀ m : ℕ, t ≠ -m) ∧ ∀ t ∈ Set.Icc lv hv, a ≤ psiR t ∧ psiR t ≤ b := by
  unfold psiOn at h
  split at h
  swap
  · cases h
  rename_i hc
  obtain ⟨hnp, hmono⟩ := sameCell_spec hl hh hc
  split at h
  swap
  · cases h
  rename_i A C hA hC
  rw [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have val {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal)) (hn : ∀ m : ℕ, xv ≠ -m) {D : Encl}
      (hD : digammaEncl x (expOf x) (lt zero x) 64 = some D) : IsEncl D (psiR xv) := by
    refine digammaEncl_spec hx (fun h => (lt_eq_true_iff toVal_zero' hx).mp h) (fun h => ?_) _ le_rfl hD
    have h0 : ¬ 0 < xv := fun h' => by rw [(lt_eq_true_iff toVal_zero' hx).mpr h'] at h; cases h
    have hz : xv ≠ 0 := by simpa using hn 0
    have hlt : xv < 0 := lt_of_le_of_ne (not_lt.mp h0) hz
    refine ⟨hlt, fun k hk => ?_⟩
    have hk0 : k ≤ 0 := by
      have : (k : ℝ) < 0 := hk ▸ hlt
      have : k < 0 := by exact_mod_cast this
      omega
    exact hn k.natAbs (by rw [hk, Nat.cast_natAbs, abs_of_nonpos hk0]; push_cast; ring)
  have ml : lv ∈ Set.Icc lv hv := ⟨le_rfl, hle⟩
  have mh : hv ∈ Set.Icc lv hv := ⟨hle, le_rfl⟩
  obtain ⟨a, -, ha, -, ha1, -⟩ := val hl (hnp lv ml) hA
  obtain ⟨-, b, -, hb, -, hb1⟩ := val hh (hnp hv mh) hC
  exact ⟨a, b, ha, hb, hnp, fun t ht => ⟨ha1.trans (hmono ml ht ht.1), (hmono ht mh ht.2).trans hb1⟩⟩

end Azurite.AzBigExpFloat
