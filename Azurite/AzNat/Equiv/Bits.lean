/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Bits
public import Azurite.AzNat.Equiv.Size
public import Azurite.AzNat.Equiv.TestBit
public import Azurite.AzNat.Equiv.ShiftRight
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Digits.Defs

@[expose] public section

/-!
# Correctness of the bit-list conversions

* `toBitsAsc_eq`: `toBitsAsc n` is Mathlib's `Nat.bits` of `n`; `toBitsDesc_eq`: its reverse.
* `getLast?_toBitsAsc_ne_false`: no trailing `false`.
* `toNat_fromBitsAsc`: `fromBitsAsc bs` is `Nat.ofDigits 2` of the bits as `0`/`1`;
  `toNat_fromBitsDesc`: the same on the reversed list.
* Round trips: `fromBitsAsc_toBitsAsc`, `fromBitsDesc_toBitsDesc`, and
  `toBitsAsc_fromBitsAsc` / `toBitsDesc_fromBitsDesc` for lists without a trailing (resp.
  leading) `false`.
-/

namespace Azurite.AzNat

theorem toBitsAscGo_eq (n : AzNat) (j : Nat) (acc : List Bool) :
    toBitsAscGo n j acc = (List.range j).map n.testBit ++ acc := by
  induction j generalizing acc with
  | zero => rfl
  | succ j ih => simp [toBitsAscGo, ih, List.range_succ]

theorem toBitsDescGo_eq (n : AzNat) (i k : Nat) (acc : List Bool) :
    toBitsDescGo n i k acc = ((List.range' i k).map n.testBit).reverse ++ acc := by
  induction k generalizing i acc with
  | zero => rfl
  | succ k ih => simp [toBitsDescGo, ih, List.range'_succ]

/-- `toBitsAsc n` is the list of bits of `n`, least significant first (Mathlib's `Nat.bits`). -/
theorem toBitsAsc_eq (n : AzNat) : n.toBitsAsc = n.toNat.bits := by
  rw [toBitsAsc, toBitsAscGo_eq, List.append_nil]
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, Nat.size_eq_bits_len, size_toNat]
  · intro j h1 h2
    rw [List.getElem_map, List.getElem_range, testBit_eq_toNat_testBit, Nat.testBit_eq_inth,
      List.getI_eq_getElem _ h2]

theorem toBitsDesc_eq (n : AzNat) : n.toBitsDesc = n.toNat.bits.reverse := by
  rw [← toBitsAsc_eq, toBitsDesc, toBitsDescGo_eq, toBitsAsc, toBitsAscGo_eq,
    List.range_eq_range', List.append_nil, List.append_nil]

/-- The value of a little-endian bit list. -/
lemma ofDigits_bits (n : ℕ) : Nat.ofDigits 2 (n.bits.map Bool.toNat) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · rw [Nat.bit0_bits m hm.ne', List.map_cons, Nat.ofDigits_cons, ih m (by omega)]
        simp
    · rw [Nat.bit1_bits, List.map_cons, Nat.ofDigits_cons, ih m (by omega)]
      simp [Nat.add_comm]

lemma getLast?_bits_ne_false (n : ℕ) : n.bits.getLast? ≠ some false := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · rw [Nat.bit0_bits m hm.ne', List.getLast?_cons]
        have hne : m.bits ≠ [] := by
          intro h
          have := ofDigits_bits m
          rw [h] at this
          simp at this
          omega
        rcases hl : m.bits.getLast? with _ | x
        · exact absurd (List.getLast?_eq_none_iff.mp hl) hne
        · have := ih m (by omega)
          rw [hl] at this
          simpa using this
    · rw [Nat.bit1_bits, List.getLast?_cons]
      rcases hl : m.bits.getLast? with _ | x
      · simp
      · have := ih m (by omega)
        rw [hl] at this
        simpa using this

theorem getLast?_toBitsAsc_ne_false (n : AzNat) : n.toBitsAsc.getLast? ≠ some false := by
  rw [toBitsAsc_eq]
  exact getLast?_bits_ne_false _

theorem head?_toBitsDesc_ne_false (n : AzNat) : n.toBitsDesc.head? ≠ some false := by
  rw [toBitsDesc_eq, List.head?_reverse]
  exact getLast?_bits_ne_false _

private lemma one_shiftLeft_toNat {k : Nat} (hk : k < 64) :
    ((1 : UInt64) <<< UInt64.ofNat k).toNat = 2 ^ k := by
  rw [UInt64.toNat_shiftLeft, show ((1 : UInt64).toNat = 1) from rfl]
  have hofNat : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
  rw [hofNat, Nat.one_shiftLeft, Nat.mod_eq_of_lt hk]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num : (1 : Nat) < 2) hk)

theorem fromBitsAscGo_spec (bs : List Bool) : ∀ (limbs : Array UInt64) (cur : UInt64) (k : ℕ),
    k < 64 → cur.toNat < 2 ^ k →
    toNatLimbsList (fromBitsAscGo bs limbs cur k).toList =
      toNatLimbsList limbs.toList +
        2 ^ (64 * limbs.size) * (cur.toNat + 2 ^ k * Nat.ofDigits 2 (bs.map Bool.toNat)) := by
  induction bs with
  | nil =>
    intro limbs cur k _ _
    rw [fromBitsAscGo, Array.toList_push, toNatLimbsList_append_singleton, Array.length_toList]
    simp only [List.map_nil, Nat.ofDigits_nil]
    ring
  | cons b bs ih =>
    intro limbs cur k hk hcur
    have hpow : 2 ^ k * 2 ≤ 2 ^ 64 := by
      rw [← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by norm_num) hk
    set c' : UInt64 := if b then cur + ((1 : UInt64) <<< UInt64.ofNat k) else cur with hc'_def
    have hc' : c'.toNat = cur.toNat + 2 ^ k * b.toNat := by
      cases b
      · simp [hc'_def]
      · simp only [hc'_def, ite_true, UInt64.toNat_add, one_shiftLeft_toNat hk, Bool.toNat_true,
          Nat.mul_one]
        exact Nat.mod_eq_of_lt (by omega)
    have hc'lt : c'.toNat < 2 ^ (k + 1) := by
      rw [hc', Nat.pow_succ]
      have : 2 ^ k * b.toNat ≤ 2 ^ k := by cases b <;> simp
      omega
    have hval : Nat.ofDigits 2 ((b :: bs).map Bool.toNat) =
        b.toNat + 2 * Nat.ofDigits 2 (bs.map Bool.toNat) := by
      simp [Nat.ofDigits_cons]
    rw [hval]
    by_cases hk63 : k = 63
    · have hgo : fromBitsAscGo (b :: bs) limbs cur k = fromBitsAscGo bs (limbs.push c') 0 0 := by
        rw [fromBitsAscGo]
        exact ite_eq_left_of_eq_true _ _ (eq_true hk63)
      rw [hgo, ih _ _ _ (by omega) (by simp), Array.toList_push, toNatLimbsList_append_singleton,
        Array.size_push, Array.length_toList, hc', hk63]
      rw [show 64 * (limbs.size + 1) = 64 * limbs.size + 63 + 1 by ring, pow_add, pow_add]
      simp only [UInt64.toNat_zero, pow_zero]
      ring
    · have hgo : fromBitsAscGo (b :: bs) limbs cur k = fromBitsAscGo bs limbs c' (k + 1) := by
        rw [fromBitsAscGo]
        exact ite_eq_right_of_eq_false _ _ (eq_false hk63)
      rw [hgo, ih _ _ _ (by omega) hc'lt, hc', pow_succ]
      ring

/-- `fromBitsAsc bs` is the number with little-endian bits `bs`. -/
theorem toNat_fromBitsAsc (bs : List Bool) :
    (fromBitsAsc bs).toNat = Nat.ofDigits 2 (bs.map Bool.toNat) := by
  rw [fromBitsAsc, toNat_ofLimbs, fromBitsAscGo_spec _ _ _ _ (by norm_num) (by simp)]
  simp [toNatLimbsList]

/-- `fromBitsDesc bs` is the number with big-endian bits `bs`. -/
theorem toNat_fromBitsDesc (bs : List Bool) :
    (fromBitsDesc bs).toNat = Nat.ofDigits 2 (bs.reverse.map Bool.toNat) :=
  toNat_fromBitsAsc _

lemma bits_ofDigits (l : List Bool) (h : l.getLast? ≠ some false) :
    (Nat.ofDigits 2 (l.map Bool.toNat)).bits = l := by
  induction l with
  | nil => simp
  | cons b l ih =>
    cases l with
    | nil =>
      cases b
      · simp at h
      · simp
    | cons x l' =>
      rw [List.getLast?_cons_cons] at h
      have ih' := ih h
      rw [List.map_cons, Nat.ofDigits_cons]
      cases b
      · have hv : Nat.ofDigits 2 ((x :: l').map Bool.toNat) ≠ 0 := by
          intro h0
          rw [h0, Nat.zero_bits] at ih'
          exact List.cons_ne_nil _ _ ih'.symm
        simp only [Bool.toNat_false, Nat.zero_add]
        rw [Nat.bit0_bits _ hv, ih']
      · simp only [Bool.toNat_true]
        rw [Nat.add_comm, Nat.bit1_bits, ih']

theorem fromBitsAsc_toBitsAsc (n : AzNat) : fromBitsAsc n.toBitsAsc = n := by
  apply toNat_injective
  rw [toNat_fromBitsAsc, toBitsAsc_eq, ofDigits_bits]

theorem fromBitsDesc_toBitsDesc (n : AzNat) : fromBitsDesc n.toBitsDesc = n := by
  rw [fromBitsDesc, toBitsDesc_eq, List.reverse_reverse, ← toBitsAsc_eq, fromBitsAsc_toBitsAsc]

/-- A bit list without a trailing `false` is recovered by `toBitsAsc ∘ fromBitsAsc`. -/
theorem toBitsAsc_fromBitsAsc (bs : List Bool) (h : bs.getLast? ≠ some false) :
    (fromBitsAsc bs).toBitsAsc = bs := by
  rw [toBitsAsc_eq, toNat_fromBitsAsc, bits_ofDigits bs h]

/-- A bit list without a leading `false` is recovered by `toBitsDesc ∘ fromBitsDesc`. -/
theorem toBitsDesc_fromBitsDesc (bs : List Bool) (h : bs.head? ≠ some false) :
    (fromBitsDesc bs).toBitsDesc = bs := by
  rw [toBitsDesc_eq, toNat_fromBitsDesc, bits_ofDigits _ (by rwa [List.getLast?_reverse]),
    List.reverse_reverse]

end Azurite.AzNat
