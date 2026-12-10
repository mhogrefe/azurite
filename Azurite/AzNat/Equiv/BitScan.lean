/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.BitScan
public import Azurite.AzNat.Equiv.SetBit
public import Azurite.UInt64.Equiv.TrailingZeros

@[expose] public section

/-!
# Correctness of bit scanning

`indexOfNextTrueBit_eq_some_iff`, `indexOfNextTrueBit_eq_none_iff`, and
`indexOfNextFalseBit_eq_iff` characterize the results by the bits of `n.toNat`.
-/

namespace Azurite.AzNat

lemma testBit_limb (n : AzNat) {j : Nat} (hj : j < n.limbs.size) {m : Nat} (hm : m < 64) :
    n.toNat.testBit (j * 64 + m) = n.limbs[j].toBitVec.getLsbD m := by
  rw [testBit_toNat_limbs]
  have h1 : (j * 64 + m) / 64 = j := by omega
  have h2 : (j * 64 + m) % 64 = m := by omega
  have hl : (j * 64 + m) / 64 < n.limbs.toList.length := by
    rw [h1, Array.length_toList]; exact hj
  rw [dite_eq_left hl]
  simp only [h1, h2, Array.getElem_toList]
  rfl

lemma testBit_of_size_le (n : AzNat) {k : Nat} (hk : n.limbs.size * 64 ≤ k) :
    n.toNat.testBit k = false := by
  rw [testBit_toNat_limbs]
  have hl : ¬ k / 64 < n.limbs.toList.length := by rw [Array.length_toList]; omega
  rw [dite_eq_right hl]

lemma trailingZeros_spec (x : UInt64) (hx : x ≠ 0) :
    x.trailingZeros < 64 ∧ x.toBitVec.getLsbD x.trailingZeros = true ∧
      ∀ m < x.trailingZeros, x.toBitVec.getLsbD m = false := by
  have hbv : x.toBitVec ≠ 0#64 := fun h => hx (UInt64.eq_of_toBitVec_eq h)
  rw [UInt64.trailingZeros_eq_ctz x hx]
  exact ⟨UInt64.toNat_ctz_lt x hx, BitVec.getLsbD_true_ctz_of_ne_zero hbv,
    fun m hm => BitVec.getLsbD_false_of_lt_ctz hm⟩

lemma getLsbD_shiftRight (x : UInt64) {r : Nat} (hr : r < 64) (m : Nat) :
    (x >>> UInt64.ofNat r).toBitVec.getLsbD m = x.toBitVec.getLsbD (r + m) := by
  rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight]
  congr 2
  rw [BitVec.toNat_umod]
  simp [Nat.mod_eq_of_lt hr]

lemma getLsbD_scanLimb (n : AzNat) (flip : Bool) {j : Nat} (hj : j < n.limbs.size) {m : Nat}
    (hm : m < 64) :
    (scanLimb n.limbs flip j hj).toBitVec.getLsbD m = (n.toNat.testBit (j * 64 + m) != flip) := by
  rw [testBit_limb n hj hm]
  cases flip <;> simp [scanLimb, hm]

private lemma eq_of_bne_false {a b : Bool} (h : (a != b) = false) : a = b := by
  cases a <;> cases b <;> simp_all

private lemma eq_not_of_bne_true {a b : Bool} (h : (a != b) = true) : a = !b := by
  cases a <;> cases b <;> simp_all

theorem scanLimbs_spec (n : AzNat) (flip : Bool) (j : Nat) :
    (∀ k, scanLimbs n.limbs flip j = some k →
      j * 64 ≤ k ∧ k < n.limbs.size * 64 ∧ n.toNat.testBit k = !flip ∧
        ∀ m, j * 64 ≤ m → m < k → n.toNat.testBit m = flip) ∧
    (scanLimbs n.limbs flip j = none →
      ∀ m, j * 64 ≤ m → m < n.limbs.size * 64 → n.toNat.testBit m = flip) := by
  by_cases hj : j < n.limbs.size
  · have hunf : scanLimbs n.limbs flip j =
        if scanLimb n.limbs flip j hj ≠ 0 then
          some (j * 64 + (scanLimb n.limbs flip j hj).trailingZeros)
        else scanLimbs n.limbs flip (j + 1) := by
      rw [scanLimbs, dite_eq_left hj]
    by_cases hx : scanLimb n.limbs flip j hj = 0
    · rw [hunf, ite_eq_right_of_eq_false _ _ (eq_false (not_not.mpr hx))]
      obtain ⟨ih1, ih2⟩ := scanLimbs_spec n flip (j + 1)
      have hlimb : ∀ m, j * 64 ≤ m → m < (j + 1) * 64 → n.toNat.testBit m = flip := by
        intro m h1 h2
        have h := getLsbD_scanLimb n flip hj (m := m - j * 64) (by omega)
        rw [hx, Nat.add_sub_cancel' h1] at h
        rw [show (0 : UInt64).toBitVec.getLsbD (m - j * 64) = false by simp] at h
        exact eq_of_bne_false h.symm
      refine ⟨fun k hk => ?_, fun hk m h1 h2 => ?_⟩
      · obtain ⟨a, b, c, d⟩ := ih1 k hk
        refine ⟨by omega, b, c, fun m h1 h2 => ?_⟩
        by_cases hm : m < (j + 1) * 64
        · exact hlimb m h1 hm
        · exact d m (by omega) h2
      · by_cases hm : m < (j + 1) * 64
        · exact hlimb m h1 hm
        · exact ih2 hk m (by omega) h2
    · rw [hunf, ite_eq_left_of_eq_true _ _ (eq_true hx)]
      obtain ⟨ht, htrue, hfalse⟩ := trailingZeros_spec _ hx
      refine ⟨fun k hk => ?_, fun hk => absurd hk (by simp)⟩
      cases hk
      refine ⟨by omega, by omega, ?_, fun m h1 h2 => ?_⟩
      · have h := getLsbD_scanLimb n flip hj ht
        rw [htrue] at h
        exact eq_not_of_bne_true h.symm
      · have h := getLsbD_scanLimb n flip hj (m := m - j * 64) (by omega)
        rw [hfalse _ (by omega), Nat.add_sub_cancel' h1] at h
        exact eq_of_bne_false h.symm
  · have hnone : scanLimbs n.limbs flip j = none := by
      rw [scanLimbs, dite_eq_right hj]
    refine ⟨fun k hk => (by rw [hnone] at hk; cases hk), fun _ m h1 h2 => by omega⟩
  termination_by n.limbs.size - j

/-- Specification of `indexOfNextTrueBit` as a search result. -/
theorem indexOfNextTrueBit_spec (n : AzNat) (i : Nat) :
    (∀ k, n.indexOfNextTrueBit i = some k →
      i ≤ k ∧ n.toNat.testBit k = true ∧
        ∀ m, i ≤ m → m < k → n.toNat.testBit m = false) ∧
    (n.indexOfNextTrueBit i = none → ∀ m, i ≤ m → n.toNat.testBit m = false) := by
  unfold indexOfNextTrueBit
  have hr : i % 64 < 64 := Nat.mod_lt _ (by omega)
  have hi : i = i / 64 * 64 + i % 64 := by omega
  by_cases hq : i / 64 < n.limbs.size
  · rw [dite_eq_left hq]
    set x := n.limbs[i / 64] >>> UInt64.ofNat (i % 64) with hx_def
    have hxbit : ∀ t, i % 64 + t < 64 →
        x.toBitVec.getLsbD t = n.toNat.testBit (i + t) := by
      intro t ht
      rw [hx_def, getLsbD_shiftRight _ hr, ← testBit_limb n hq ht]
      congr 1; omega
    have hxhigh : ∀ t, 64 ≤ i % 64 + t → x.toBitVec.getLsbD t = false := by
      intro t ht
      rw [hx_def, getLsbD_shiftRight _ hr]
      exact BitVec.getLsbD_of_ge _ _ ht
    by_cases hx0 : x = 0
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (not_not.mpr hx0))]
      obtain ⟨ih1, ih2⟩ := scanLimbs_spec n false (i / 64 + 1)
      have hlow : ∀ m, i ≤ m → m < (i / 64 + 1) * 64 → n.toNat.testBit m = false := by
        intro m h1 h2
        have h := hxbit (m - i) (by omega)
        rw [hx0, Nat.add_sub_cancel' h1] at h
        simpa using h.symm
      refine ⟨fun k hk => ?_, fun hk m h1 => ?_⟩
      · obtain ⟨a, _, c, d⟩ := ih1 k hk
        refine ⟨by omega, c, fun m h1 h2 => ?_⟩
        by_cases hm : m < (i / 64 + 1) * 64
        · exact hlow m h1 hm
        · exact d m (by omega) h2
      · by_cases hm : m < (i / 64 + 1) * 64
        · exact hlow m h1 hm
        · by_cases hm2 : m < n.limbs.size * 64
          · exact ih2 hk m (by omega) hm2
          · exact testBit_of_size_le n (by omega)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hx0)]
      obtain ⟨_, htrue, hfalse⟩ := trailingZeros_spec _ hx0
      have hin : i % 64 + x.trailingZeros < 64 := by
        by_contra h
        rw [hxhigh _ (by omega)] at htrue
        exact Bool.false_ne_true htrue
      refine ⟨fun k hk => ?_, fun hk => absurd hk (by simp)⟩
      cases hk
      refine ⟨by omega, by rw [← hxbit _ hin, htrue], fun m h1 h2 => ?_⟩
      have h := hxbit (m - i) (by omega)
      rw [hfalse _ (by omega), Nat.add_sub_cancel' h1] at h
      exact h.symm
  · rw [dite_eq_right hq]
    exact ⟨fun k hk => (by cases hk), fun _ m h1 => testBit_of_size_le n (by omega)⟩

/-- Specification of `indexOfNextFalseBit` as a search result. -/
theorem indexOfNextFalseBit_spec (n : AzNat) (i : Nat) :
    i ≤ n.indexOfNextFalseBit i ∧ n.toNat.testBit (n.indexOfNextFalseBit i) = false ∧
      ∀ m, i ≤ m → m < n.indexOfNextFalseBit i → n.toNat.testBit m = true := by
  unfold indexOfNextFalseBit
  have hr : i % 64 < 64 := Nat.mod_lt _ (by omega)
  by_cases hq : i / 64 < n.limbs.size
  · rw [dite_eq_left hq]
    set x := (~~~n.limbs[i / 64]) >>> UInt64.ofNat (i % 64) with hx_def
    have hxbit : ∀ t, i % 64 + t < 64 →
        x.toBitVec.getLsbD t = !n.toNat.testBit (i + t) := by
      intro t ht
      rw [hx_def, getLsbD_shiftRight _ hr, UInt64.toBitVec_not, BitVec.getLsbD_not,
        ← testBit_limb n hq ht]
      simp only [decide_eq_true ht, Bool.true_and]
      congr 2; omega
    have hxhigh : ∀ t, 64 ≤ i % 64 + t → x.toBitVec.getLsbD t = false := by
      intro t ht
      rw [hx_def, getLsbD_shiftRight _ hr]
      exact BitVec.getLsbD_of_ge _ _ ht
    by_cases hx0 : x = 0
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (not_not.mpr hx0))]
      obtain ⟨ih1, ih2⟩ := scanLimbs_spec n true (i / 64 + 1)
      have hlow : ∀ m, i ≤ m → m < (i / 64 + 1) * 64 → n.toNat.testBit m = true := by
        intro m h1 h2
        have h := hxbit (m - i) (by omega)
        rw [hx0, Nat.add_sub_cancel' h1] at h
        simpa using h.symm
      rcases hs : scanLimbs n.limbs true (i / 64 + 1) with _ | k
      · simp only [Option.getD_none]
        refine ⟨by omega, testBit_of_size_le n le_rfl, fun m h1 h2 => ?_⟩
        by_cases hm : m < (i / 64 + 1) * 64
        · exact hlow m h1 hm
        · exact ih2 hs m (by omega) h2
      · simp only [Option.getD_some]
        obtain ⟨a, _, c, d⟩ := ih1 k hs
        refine ⟨by omega, c, fun m h1 h2 => ?_⟩
        by_cases hm : m < (i / 64 + 1) * 64
        · exact hlow m h1 hm
        · exact d m (by omega) h2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hx0)]
      obtain ⟨_, htrue, hfalse⟩ := trailingZeros_spec _ hx0
      have hin : i % 64 + x.trailingZeros < 64 := by
        by_contra h
        rw [hxhigh _ (by omega)] at htrue
        exact Bool.false_ne_true htrue
      refine ⟨by omega, ?_, fun m h1 h2 => ?_⟩
      · have h := hxbit _ hin
        rw [htrue] at h
        simpa using h.symm
      · have h := hxbit (m - i) (by omega)
        rw [hfalse _ (by omega), Nat.add_sub_cancel' h1] at h
        simpa using h.symm
  · rw [dite_eq_right hq]
    exact ⟨le_rfl, testBit_of_size_le n (by omega), fun m h1 h2 => by omega⟩

theorem indexOfNextTrueBit_eq_some_iff (n : AzNat) (i k : Nat) :
    n.indexOfNextTrueBit i = some k ↔
      i ≤ k ∧ n.toNat.testBit k = true ∧
        ∀ m, i ≤ m → m < k → n.toNat.testBit m = false := by
  obtain ⟨h1, h2⟩ := indexOfNextTrueBit_spec n i
  refine ⟨h1 k, fun ⟨hik, hk, hlt⟩ => ?_⟩
  rcases h : n.indexOfNextTrueBit i with _ | k'
  · rw [h2 h k hik] at hk; cases hk
  · obtain ⟨hik', hk', hlt'⟩ := h1 k' h
    congr 1
    rcases Nat.lt_trichotomy k' k with hlt2 | heq | hgt
    · rw [hlt k' hik' hlt2] at hk'; cases hk'
    · exact heq
    · rw [hlt' k hik hgt] at hk; cases hk

theorem indexOfNextTrueBit_eq_none_iff (n : AzNat) (i : Nat) :
    n.indexOfNextTrueBit i = none ↔ ∀ m, i ≤ m → n.toNat.testBit m = false := by
  obtain ⟨h1, h2⟩ := indexOfNextTrueBit_spec n i
  refine ⟨h2, fun h => ?_⟩
  rcases hk : n.indexOfNextTrueBit i with _ | k
  · rfl
  · obtain ⟨hik, hkt, _⟩ := h1 k hk
    rw [h k hik] at hkt; cases hkt

theorem indexOfNextFalseBit_eq_iff (n : AzNat) (i k : Nat) :
    n.indexOfNextFalseBit i = k ↔
      i ≤ k ∧ n.toNat.testBit k = false ∧
        ∀ m, i ≤ m → m < k → n.toNat.testBit m = true := by
  obtain ⟨hik', hk', hlt'⟩ := indexOfNextFalseBit_spec n i
  refine ⟨fun h => h ▸ ⟨hik', hk', hlt'⟩, fun ⟨hik, hk, hlt⟩ => ?_⟩
  rcases Nat.lt_trichotomy (n.indexOfNextFalseBit i) k with hlt2 | heq | hgt
  · rw [hlt _ hik' hlt2] at hk'; cases hk'
  · exact heq
  · rw [hlt' k hik hgt] at hk; cases hk

end Azurite.AzNat
