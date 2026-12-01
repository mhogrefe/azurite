/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.FusedMulAdd
public import Azurite.AzNat.Equiv.ShiftRight
public import Azurite.AzNat.Equiv.ModPow2
public import Azurite.AzNat.Equiv.Size
public import Azurite.UInt64.Equiv.MulAddWithCarry
public import Azurite.UInt64.Equiv.MulWithCarry
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.PSub

@[expose] public section

/-!
# Correctness of the fused limb passes

`addMulLimbsAt_toNat` and `subMulLimbPass_spec` are the invariants of the two passes; from them
`toNat_addMulLimbsShifted` (`x + f · b · 2^(64q)`), `checkedSubMulLimb_map_toNat`
(`Nat.psub x (f · b)`), `toNat_addMulUInt64` and `toNat_subMulUInt64`.
-/

namespace Azurite.AzNat

/-- One more limb of a prefix: `take (i + 1)` adds limb `i` (or nothing past the end). -/
theorem toNatLimbsList_take_add_one_getD (l : List UInt64) (i : Nat) :
    toNatLimbsList (l.take (i + 1))
      = toNatLimbsList (l.take i) + (l.getD i 0).toNat * 2 ^ (64 * i) := by
  by_cases h : i < l.length
  · rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some,
      toNatLimbsList_append_singleton, List.length_take, Nat.min_eq_left h.le,
      List.getD_eq_getElem _ _ h]
    ring
  · have h' : l.length ≤ i := by omega
    rw [List.take_of_length_le (by omega), List.take_of_length_le h',
      List.getD_eq_default _ _ h']
    simp

/-- `Array.getD` reads the list. -/
theorem getD_eq_toList_getD (a : Array UInt64) (i : Nat) : a.getD i 0 = a.toList.getD i 0 := by
  unfold Array.getD
  split
  · rename_i h; rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp
  · rename_i h; rw [List.getD_eq_default _ _ (by simp at h ⊢; omega)]

/-- The invariant of the fused pass. -/
theorem addMulLimbsAt_toNat (x : Array UInt64) (off : Nat) (f : Array UInt64) (b : UInt64)
    (n s : Nat) (i : Nat) (carry : UInt64) (out : Array UInt64) (hout : out.size = s + i) :
    toNatLimbsList (addMulLimbsAt x off f b n i carry out).toList
        + 2 ^ (64 * s) * (toNatLimbsList ((x.toList.drop off).take i)
          + toNatLimbsList (f.toList.take i) * b.toNat)
      = toNatLimbsList out.toList + 2 ^ (64 * (s + i)) * carry.toNat
        + 2 ^ (64 * s) * (toNatLimbsList ((x.toList.drop off).take (max i n))
          + toNatLimbsList (f.toList.take (max i n)) * b.toNat) := by
  induction h : n - i generalizing i carry out with
  | zero =>
    have hle : n ≤ i := by omega
    rw [addMulLimbsAt]
    simp only [show ¬ i < n by omega, ↓reduceIte]
    rw [Nat.max_eq_left hle, Array.toList_push,
      toNatLimbsList_append_singleton, Array.length_toList, hout]
    ring
  | succ m ih =>
    have hlt : i < n := by omega
    rw [addMulLimbsAt]
    simp only [hlt, ↓reduceIte]
    set r := UInt64.mulAddWithCarry (f.getD i 0) b (x.getD (off + i) 0) carry with hr
    have hlimb := UInt64.mulAddWithCarry_eq (f.getD i 0) b (x.getD (off + i) 0) carry
    rw [← hr] at hlimb
    have hih := ih (i + 1) r.1 (out.push r.2) (by rw [Array.size_push, hout]; ring) (by omega)
    rw [Nat.max_eq_right (by omega)] at hih ⊢
    rw [toNatLimbsList_take_add_one_getD, toNatLimbsList_take_add_one_getD, Array.toList_push,
      toNatLimbsList_append_singleton, Array.length_toList, hout] at hih
    have hx : (x.toList.drop off).getD i 0 = x.getD (off + i) 0 := by
      rw [getD_eq_toList_getD]
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
    have hf : f.toList.getD i 0 = f.getD i 0 := (getD_eq_toList_getD f i).symm
    rw [hx, hf] at hih
    have hp : (2 : Nat) ^ (64 * (s + (i + 1))) = 2 ^ (64 * s) * 2 ^ (64 * i) * 2 ^ 64 := by
      ring
    have hq : (2 : Nat) ^ (64 * (s + i)) = 2 ^ (64 * s) * 2 ^ (64 * i) := by
      ring
    rw [hp] at hih
    rw [hq] at hih ⊢
    generalize (2 : Nat) ^ (64 * s) = A at hih ⊢
    generalize (2 : Nat) ^ (64 * i) = C at hih ⊢
    generalize (2 : Nat) ^ 64 = W at hih hlimb ⊢
    zify at hih hlimb ⊢
    linear_combination hih + A * C * hlimb

/-- `pushLowLimbs` appends limbs `i` to `q - 1` of `x` (zero past its end). -/
theorem pushLowLimbs_spec (x : Array UInt64) (q i : Nat) (out : Array UInt64)
    (hout : out.size = i) :
    (pushLowLimbs x q i out).size = max i q ∧
      toNatLimbsList (pushLowLimbs x q i out).toList + toNatLimbsList (x.toList.take i)
        = toNatLimbsList out.toList + toNatLimbsList (x.toList.take (max i q)) := by
  induction h : q - i generalizing i out with
  | zero =>
    rw [pushLowLimbs]
    simp only [show ¬ i < q by omega, ↓reduceIte, Nat.max_eq_left (show q ≤ i by omega)]
    simp [hout]
  | succ m ih =>
    have hlt : i < q := by omega
    rw [pushLowLimbs]
    simp only [hlt, ↓reduceIte]
    obtain ⟨hs, hv⟩ := ih (i + 1) (out.push (x.getD i 0)) (by rw [Array.size_push, hout])
      (by omega)
    rw [Nat.max_eq_right (by omega)] at hs hv ⊢
    refine ⟨hs, ?_⟩
    rw [Array.toList_push, toNatLimbsList_append_singleton, Array.length_toList, hout,
      toNatLimbsList_take_add_one_getD, ← getD_eq_toList_getD] at hv
    omega

/-- `addMulLimbsShifted x q f b` is `x + f · b · 2^(64q)`. -/
theorem toNat_addMulLimbsShifted (x : Array UInt64) (q : Nat) (f : Array UInt64) (b : UInt64) :
    (addMulLimbsShifted x q f b).toNat
      = toNatLimbsList x.toList + toNatLimbsList f.toList * b.toNat * 2 ^ (64 * q) := by
  unfold addMulLimbsShifted
  rw [toNat_ofLimbs]
  set n := max (x.size - q) f.size
  set low := pushLowLimbs x q 0 (Array.emptyWithCapacity (q + n + 1)) with hlow
  obtain ⟨hs, hv⟩ := pushLowLimbs_spec x q 0 (Array.emptyWithCapacity (q + n + 1)) (by simp)
  rw [← hlow, Nat.zero_max] at hs hv
  have h0 : toNatLimbsList ([] : List UInt64) = 0 := rfl
  have hlowv : toNatLimbsList low.toList = toNatLimbsList (x.toList.take q) := by
    simpa [h0] using hv
  have h := addMulLimbsAt_toNat x q f b n q 0 0 low (by rw [hs]; rfl)
  have hX : (x.toList.drop q).take n = x.toList.drop q :=
    List.take_of_length_le (by simp [n])
  have hF : f.toList.take n = f.toList := List.take_of_length_le (by simp [n])
  simp only [List.take_zero, Nat.zero_max, hX, hF, Nat.add_zero, hlowv] at h
  have hc : (0 : UInt64).toNat = 0 := rfl
  rw [h0, hc] at h
  rw [toNatLimbsList_take, toNatLimbsList_drop] at h
  have hdm := Nat.mod_add_div (toNatLimbsList x.toList) (2 ^ (64 * q))
  nlinarith [h, hdm]

/-- One step: `x_i + c' · 2^64 = r + f_i · b + c` (the carry `c'` never overflows). -/
theorem subMulLimbStep_eq (xi fi b c : UInt64) :
    xi.toNat + (subMulLimbStep xi fi b c).1.toNat * 2 ^ 64
      = (subMulLimbStep xi fi b c).2.toNat + fi.toNat * b.toNat + c.toNat := by
  unfold subMulLimbStep
  have hm := UInt64.mulWithCarry_eq fi b c
  generalize UInt64.mulWithCarry fi b c = m at hm ⊢
  obtain ⟨hi, lo⟩ := m
  simp only at hm ⊢
  have hfb : fi.toNat * b.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by have := fi.toNat_lt; omega) (by have := b.toNat_lt; omega)
  have hc := c.toNat_lt
  have hx := xi.toNat_lt
  have hl := lo.toNat_lt
  have hh := hi.toNat_lt
  generalize fi.toNat * b.toNat = P at hm hfb ⊢
  split
  · rename_i hlt
    rw [UInt64.lt_iff_toNat_lt] at hlt
    rw [UInt64.toNat_add, UInt64.toNat_sub]
    simp only [UInt64.toNat_one]
    have hhi : hi.toNat + 1 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hhi]
    omega
  · rename_i hlt
    rw [UInt64.lt_iff_toNat_lt] at hlt
    rw [UInt64.toNat_add, UInt64.toNat_sub]
    simp only [UInt64.toNat_zero, Nat.add_zero, Nat.mod_eq_of_lt hh]
    omega

/-- The invariant of the fused pass. -/
theorem subMulLimbPass_spec (x f : Array UInt64) (b : UInt64) (n i : Nat) (c : UInt64)
    (out : Array UInt64) (hout : out.size = i) :
    (subMulLimbPass x f b n i c out).1.size = max i n ∧
      toNatLimbsList (x.toList.take (max i n))
          + (subMulLimbPass x f b n i c out).2.toNat * 2 ^ (64 * max i n)
          + toNatLimbsList out.toList + toNatLimbsList (f.toList.take i) * b.toNat
        = toNatLimbsList (subMulLimbPass x f b n i c out).1.toList
          + toNatLimbsList (f.toList.take (max i n)) * b.toNat
          + c.toNat * 2 ^ (64 * i) + toNatLimbsList (x.toList.take i) := by
  induction h : n - i generalizing i c out with
  | zero =>
    rw [subMulLimbPass]
    simp only [show ¬ i < n by omega, ↓reduceIte, Nat.max_eq_left (show n ≤ i by omega)]
    exact ⟨hout, by ring⟩
  | succ m ih =>
    have hlt : i < n := by omega
    rw [subMulLimbPass]
    simp only [hlt, ↓reduceIte]
    set r := subMulLimbStep (x.getD i 0) (f.getD i 0) b c with hr
    have hstep := subMulLimbStep_eq (x.getD i 0) (f.getD i 0) b c
    rw [← hr] at hstep
    obtain ⟨hs, hv⟩ := ih (i + 1) r.1 (out.push r.2) (by rw [Array.size_push, hout]) (by omega)
    rw [Nat.max_eq_right (by omega)] at hs hv ⊢
    refine ⟨hs, ?_⟩
    rw [Array.toList_push, toNatLimbsList_append_singleton, Array.length_toList, hout,
      toNatLimbsList_take_add_one_getD, toNatLimbsList_take_add_one_getD,
      ← getD_eq_toList_getD, ← getD_eq_toList_getD] at hv
    have hp : (2 : Nat) ^ (64 * (i + 1)) = 2 ^ (64 * i) * 2 ^ 64 := by ring
    rw [hp] at hv
    generalize (2 : Nat) ^ (64 * i) = C at hv ⊢
    generalize (2 : Nat) ^ 64 = W at hv hstep ⊢
    zify at hv hstep ⊢
    linear_combination hv + C * hstep

/-- `checkedSubMulLimb x f b` is partial subtraction of `f · b` from `x`. -/
theorem checkedSubMulLimb_map_toNat (x f : Array UInt64) (b : UInt64) :
    (checkedSubMulLimb x f b).map toNat
      = Nat.psub (toNatLimbsList x.toList) (toNatLimbsList f.toList * b.toNat) := by
  unfold checkedSubMulLimb
  dsimp only
  set n := max x.size f.size
  have he : (Array.emptyWithCapacity n : Array UInt64).toList = [] := by simp
  obtain ⟨hs, hv⟩ := subMulLimbPass_spec x f b n 0 0 (Array.emptyWithCapacity n) (by simp)
  set r := subMulLimbPass x f b n 0 0 (Array.emptyWithCapacity n)
  rw [Nat.zero_max] at hs hv
  have hX : x.toList.take n = x.toList := List.take_of_length_le (by simp [n])
  have hF : f.toList.take n = f.toList := List.take_of_length_le (by simp [n])
  have h0 : toNatLimbsList ([] : List UInt64) = 0 := rfl
  simp only [hX, hF, List.take_zero, h0, he, UInt64.toNat_zero,
    Nat.zero_mul, Nat.add_zero, Nat.mul_zero] at hv
  have hlt : toNatLimbsList r.1.toList < 2 ^ (64 * n) := by
    have := toNatLimbsList_lt_pow r.1.toList
    rwa [Array.length_toList, hs] at this
  by_cases hc : r.2 = 0
  · rw [ite_eq_left hc]
    simp only [Option.map_some, toNat_ofLimbs]
    rw [hc, UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero] at hv
    rw [Nat.psub_eq_sub (by omega)]
    congr 1; omega
  · rw [ite_eq_right hc, Option.map_none]
    have hpos : 0 < r.2.toNat := by
      rcases Nat.eq_zero_or_pos r.2.toNat with h | h
      · exact absurd (UInt64.toNat_inj.mp (by rw [h]; rfl)) hc
      · exact h
    have : 2 ^ (64 * n) ≤ r.2.toNat * 2 ^ (64 * n) := Nat.le_mul_of_pos_left _ hpos
    exact (Nat.psub_eq_none.mpr (by omega)).symm

/-- `addMulUInt64 x f b` is `x + f · b`. -/
theorem toNat_addMulUInt64 (x f : AzNat) (b : UInt64) :
    (addMulUInt64 x f b).toNat = x.toNat + f.toNat * b.toNat := by
  rw [addMulUInt64, toNat_addMulLimbsShifted]; simp; rfl

/-- `subMulUInt64 x f b` is `x - f · b`, truncated at `0`. -/
theorem toNat_subMulUInt64 (x f : AzNat) (b : UInt64) :
    (subMulUInt64 x f b).toNat = x.toNat - f.toNat * b.toNat := by
  have h := checkedSubMulLimb_map_toNat x.limbs f.limbs b
  have hx : toNatLimbsList x.limbs.toList = x.toNat := rfl
  have hf : toNatLimbsList f.limbs.toList = f.toNat := rfl
  rw [hx, hf] at h
  unfold subMulUInt64
  cases hc : checkedSubMulLimb x.limbs f.limbs b with
  | none =>
    rw [hc, Option.map_none] at h
    have := Nat.psub_eq_none.mp h.symm
    simp only [Option.getD_none, toNat_zero]; omega
  | some v =>
    rw [hc, Option.map_some] at h
    have := Nat.psub_eq_some.mp h.symm
    simp only [Option.getD_some]; omega

end Azurite.AzNat
