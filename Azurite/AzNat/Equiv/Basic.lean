/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Basic
public import Azurite.UInt64.Equiv.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Logic.Equiv.Basic
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

namespace Azurite.AzNat

def toNatLimbsList (l : List UInt64) : Nat :=
  l.foldr (fun limb acc => acc * (2 ^ 64) + limb.toNat) 0

lemma toNatLimbsList_cons (x : UInt64) (xs : List UInt64) :
  toNatLimbsList (x :: xs) = toNatLimbsList xs * 2^64 + x.toNat := rfl

lemma toNatLimbsList_append (l1 l2 : List UInt64) :
  toNatLimbsList (l1 ++ l2) = toNatLimbsList l2 * 2^(64 * l1.length) + toNatLimbsList l1 := by
  induction l1 with
  | nil =>
    simp [toNatLimbsList]
  | cons x xs ih =>
    rw [List.cons_append, toNatLimbsList_cons, ih, toNatLimbsList_cons, List.length_cons]
    have h : (toNatLimbsList l2 * 2 ^ (64 * xs.length) + toNatLimbsList xs) * 2 ^ 64 + x.toNat =
      toNatLimbsList l2 * 2 ^ (64 * xs.length) * 2 ^ 64 + toNatLimbsList xs * 2 ^ 64 + x.toNat := by ring
    rw [h]
    have hp : 64 * (xs.length + 1) = 64 * xs.length + 64 := by ring
    rw [hp, Nat.pow_add, Nat.mul_assoc]
    omega

lemma toNatLimbsList_lt_pow (l : List UInt64) : toNatLimbsList l < 2 ^ (64 * l.length) := by
  induction l with
  | nil => decide
  | cons x xs ih =>
    rw [toNatLimbsList_cons, List.length_cons]
    have h1 : 64 * (xs.length + 1) = 64 * xs.length + 64 := by omega
    rw [h1, Nat.pow_add]
    have h2 : toNatLimbsList xs * 2^64 + x.toNat < 2^(64 * xs.length) * 2^64 := by
      have h3 : x.toNat < 2^64 := UInt64.toNat_lt _
      have hc1 : toNatLimbsList xs + 1 ≤ 2 ^ (64 * xs.length) := ih
      have hc2 : (toNatLimbsList xs + 1) * 2 ^ 64 ≤ 2 ^ (64 * xs.length) * 2 ^ 64 := Nat.mul_le_mul_right (2 ^ 64) hc1
      have hc3 : toNatLimbsList xs * 2 ^ 64 + x.toNat < toNatLimbsList xs * 2 ^ 64 + 2 ^ 64 := Nat.add_lt_add_left h3 _
      have hc4 : toNatLimbsList xs * 2 ^ 64 + 2 ^ 64 = (toNatLimbsList xs + 1) * 2 ^ 64 := by ring
      rw [hc4] at hc3
      exact Nat.lt_of_lt_of_le hc3 hc2
    exact h2

def ofNatAux (n : Nat) (acc : Array UInt64) : Array UInt64 :=
  if _h : n = 0 then acc
  else
    ofNatAux (n / (2 ^ 64)) (acc.push (UInt64.ofNat n))
decreasing_by
  apply Nat.div_lt_self
  · omega
  · decide

private lemma toNatLimbs_ofNatAux (n : Nat) (acc : Array UInt64) :
  toNatLimbsList (ofNatAux n acc).toList = n * 2^(64 * acc.size) + toNatLimbsList acc.toList := by
  induction n using Nat.strongRecOn generalizing acc with
  | ind n ih =>
    unfold ofNatAux
    split
    · rename_i h_zero
      rw [h_zero]
      simp
    · rename_i h_nzero
      have h_lt : n / 2^64 < n := by apply Nat.div_lt_self; omega; decide
      have ih_call := ih (n / 2^64) h_lt (acc.push (UInt64.ofNat n))
      rw [ih_call]
      rw [Array.toList_push]
      rw [toNatLimbsList_append]
      change _ + (toNatLimbsList [UInt64.ofNat n] * 2 ^ (64 * acc.toList.length) + toNatLimbsList acc.toList) = _
      have hl2 : toNatLimbsList [UInt64.ofNat n] = n % 2^64 := by
        unfold toNatLimbsList; simp
      rw [hl2]
      have h_size : (acc.push (UInt64.ofNat n)).size = acc.size + 1 := by simp
      rw [h_size]
      have h_len : acc.toList.length = acc.size := rfl
      rw [h_len]
      have h_pow : 2 ^ (64 * (acc.size + 1)) = 2 ^ 64 * 2 ^ (64 * acc.size) := by
        have : 64 * (acc.size + 1) = 64 * acc.size + 64 := by ring
        rw [this, Nat.pow_add, Nat.mul_comm]
      rw [h_pow]
      have eqN : n / 2^64 * 2^64 + n % 2^64 = n := by omega
      have eqT : n / 2 ^ 64 * (2 ^ 64 * 2 ^ (64 * acc.size)) + (n % 2 ^ 64 * 2 ^ (64 * acc.size) + toNatLimbsList acc.toList) =
        (n / 2^64 * 2^64 + n % 2^64) * 2 ^ (64 * acc.size) + toNatLimbsList acc.toList := by ring
      rw [eqT, eqN]

theorem ofNatAux_back_ne_zero_of_pos (n : Nat) (hn : 0 < n) (acc : Array UInt64) :
  (ofNatAux n acc).back? ≠ some 0 := by
  unfold ofNatAux
  split
  · rename_i h; omega
  · by_cases hn_div : n / 2^64 = 0
    · have h1 : ofNatAux (n / 2^64) (acc.push (UInt64.ofNat n)) = acc.push (UInt64.ofNat n) := by
        rw [hn_div]
        unfold ofNatAux
        split <;> trivial
      rw [h1]
      rw [Array.back?_push]
      intro hc
      injection hc with hc'
      have ht : (UInt64.ofNat n).toNat = (0 : UInt64).toNat := by rw [hc']
      have hUInt64_size : UInt64.size = 2^64 := rfl
      change n % UInt64.size = 0 at ht
      rw [hUInt64_size] at ht
      have h_lt : n < 2^64 := by omega
      have h_mod : n % 2^64 = n := Nat.mod_eq_of_lt h_lt
      rw [h_mod] at ht
      omega
    · apply ofNatAux_back_ne_zero_of_pos
      · exact Nat.pos_of_ne_zero hn_div
decreasing_by
  apply Nat.div_lt_self
  · omega
  · decide

def ofNat (n : Nat) : AzNat :=
  let arr := ofNatAux n #[]
  ⟨arr, by
    change (ofNatAux n #[]).back? ≠ some 0
    by_cases hn : n = 0
    · rw [hn]
      unfold ofNatAux
      simp
    · apply ofNatAux_back_ne_zero_of_pos n
      omega
  ⟩

def toNat (n : AzNat) : Nat :=
  toNatLimbsList n.limbs.toList

theorem toNat_ofNat (n : Nat) : toNat (ofNat n) = n := by
  unfold toNat ofNat
  change toNatLimbsList (ofNatAux n #[]).toList = n
  have ht := toNatLimbs_ofNatAux n #[]
  rw [ht]
  simp [toNatLimbsList]

lemma base_2_64_unique (A B x y : Nat) (hx : x < 2^64) (hy : y < 2^64)
  (h : A * 2^64 + x = B * 2^64 + y) : x = y ∧ A = B := by
  omega

lemma toNatLimbsList_eq_zero_of_getLast_ne_zero (l : List UInt64) (hl : l.getLast? ≠ some 0) (h : toNatLimbsList l = 0) : l = [] := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have h_cons : toNatLimbsList (x :: xs) = toNatLimbsList xs * 2^64 + x.toNat := rfl
    rw [h_cons] at h
    have hz : 0 * 2^64 + 0 = toNatLimbsList xs * 2^64 + x.toNat := by
      rw [h]; simp
    have hunq := base_2_64_unique 0 (toNatLimbsList xs) 0 x.toNat (by decide) (UInt64.toNat_lt _) hz
    rcases hunq with ⟨hx0, hxs0⟩
    have hx_eq_0 : x = 0 := UInt64.eq_of_toNat_eq hx0.symm
    subst hx_eq_0
    have hl_xs : xs.getLast? ≠ some 0 := by
      cases xs
      · contradiction
      · rename_i y ys
        have hh : (0 :: y :: ys ++ []).getLast? = (y :: ys).getLast? := by simp
        exact hl
    have ih_zero := ih hl_xs hxs0.symm
    subst ih_zero
    have hhx : ([0] : List UInt64).getLast? = some 0 := rfl
    contradiction

lemma toNatLimbsList_inj (l1 l2 : List UInt64)
  (hl1 : l1.getLast? ≠ some 0) (hl2 : l2.getLast? ≠ some 0)
  (h : toNatLimbsList l1 = toNatLimbsList l2) : l1 = l2 := by
  revert l2
  induction l1 with
  | nil =>
    intro l2 hl2 h
    symm
    apply toNatLimbsList_eq_zero_of_getLast_ne_zero l2 hl2 h.symm
  | cons x xs ih =>
    intro l2 hl2 h
    cases l2 with
    | nil =>
      have hz := toNatLimbsList_eq_zero_of_getLast_ne_zero (x :: xs) hl1 h
      contradiction
    | cons y ys =>
      have hc1 : toNatLimbsList (x :: xs) = toNatLimbsList xs * 2^64 + x.toNat := rfl
      have hc2 : toNatLimbsList (y :: ys) = toNatLimbsList ys * 2^64 + y.toNat := rfl
      rw [hc1, hc2] at h
      have hunq := base_2_64_unique (toNatLimbsList xs) (toNatLimbsList ys) x.toNat y.toNat (UInt64.toNat_lt _) (UInt64.toNat_lt _) h
      rcases hunq with ⟨hx, hxs⟩
      have eq_x : x = y := UInt64.eq_of_toNat_eq hx
      subst eq_x
      have hl1_xs : xs.getLast? ≠ some 0 := by
        cases xs
        · intro hc; contradiction
        · rename_i a as
          have hh : (x :: a :: as).getLast? = (a :: as).getLast? := by simp
          rw [← hh]; exact hl1
      have hl2_ys : ys.getLast? ≠ some 0 := by
        cases ys
        · intro hc; contradiction
        · rename_i a as
          have hh : (x :: a :: as).getLast? = (a :: as).getLast? := by simp
          rw [← hh]; exact hl2
      have eq_xs := ih hl1_xs ys hl2_ys hxs
      subst eq_xs
      rfl

theorem toNat_injective {a b : AzNat} (h : toNat a = toNat b) : a = b := by
  have ha : a.limbs.toList.getLast? ≠ some 0 := by
    have h1 := a.last_ne_zero
    have h2 : a.limbs.back? = a.limbs.toList.getLast? := by cases a.limbs; simp
    rw [← h2]
    exact h1
  have hb : b.limbs.toList.getLast? ≠ some 0 := by
    have h1 := b.last_ne_zero
    have h2 : b.limbs.back? = b.limbs.toList.getLast? := by cases b.limbs; simp
    rw [← h2]
    exact h1
  have h_list := toNatLimbsList_inj a.limbs.toList b.limbs.toList ha hb h
  have h_arr : a.limbs = b.limbs := by apply Array.ext'; exact h_list
  cases a
  cases b
  simp at h_arr
  subst h_arr
  rfl

theorem ofNat_toNat (n : AzNat) : ofNat (toNat n) = n := by
  apply toNat_injective
  rw [toNat_ofNat]

def equivNat : AzNat ≃ Nat where
  toFun := toNat
  invFun := ofNat
  left_inv := ofNat_toNat
  right_inv := toNat_ofNat

@[simp] lemma toNat_zero : toNat (0 : AzNat) = 0 := rfl

@[simp] lemma ofNat_zero : ofNat (0 : Nat) = 0 := by
  apply toNat_injective
  rw [toNat_ofNat, toNat_zero]

@[simp] lemma toNat_one : toNat (1 : AzNat) = 1 := rfl

@[simp] lemma ofNat_one : ofNat (1 : Nat) = 1 := by
  apply toNat_injective
  rw [toNat_ofNat, toNat_one]

/-- Two numbers are equal exactly when their values are. -/
theorem eq_iff_toNat {a b : AzNat} : a = b ↔ a.toNat = b.toNat :=
  ⟨fun h => h ▸ rfl, fun h => toNat_injective h⟩

theorem eq_zero_iff_toNat (a : AzNat) : a = 0 ↔ a.toNat = 0 := eq_iff_toNat

theorem eq_one_iff_toNat (a : AzNat) : a = 1 ↔ a.toNat = 1 := eq_iff_toNat

@[simp] lemma beqUInt64_eq (a : AzNat) (u : UInt64) :
  a.beqUInt64 u = true ↔ a.toNat = u.toNat := by
  rcases a with ⟨⟨l⟩, hl⟩
  have h_size : ({ toList := l} : Array UInt64).size = l.length := rfl
  unfold beqUInt64 toNat
  rw [h_size]
  cases l
  · unfold toNatLimbsList
    simp
    constructor
    · intro h; rw [h]; rfl
    · intro h; have h2 : u.toBitVec = (0 : UInt64).toBitVec := BitVec.eq_of_toNat_eq h.symm
      cases u; simp at h2; subst h2; rfl
  · rename_i x ys
    cases ys
    · have h_back : ({ toList := [x] } : Array UInt64).back? = some x := rfl
      rw [h_back]
      unfold toNatLimbsList
      simp
      constructor
      · intro h; rw [h]
      · intro h; have h2 : x.toBitVec = u.toBitVec := BitVec.eq_of_toNat_eq h
        cases x; cases u; simp at h2; subst h2; rfl
    · rename_i y ys
      have hl_y : (y :: ys).getLast? ≠ some 0 := by
        have hh : ({ toList := x :: y :: ys} : Array UInt64).back? = (x :: y :: ys).getLast? :=
          List.back?_toArray (x :: y :: ys)
        rw [hh] at hl
        have hh2 : (x :: y :: ys).getLast? = (y :: ys).getLast? := rfl
        rw [← hh2]
        exact hl
      simp
      intro hc
      have h_u : u.toNat < 2^64 := UInt64.toNat_lt u
      have h_toNat_y_ys : toNatLimbsList (y :: ys) ≠ 0 := by
        intro h_zero
        have h_nil := toNatLimbsList_eq_zero_of_getLast_ne_zero (y :: ys) hl_y h_zero
        contradiction
      have h_toNat_y_ys_pos : toNatLimbsList (y :: ys) > 0 := Nat.pos_of_ne_zero h_toNat_y_ys
      change toNatLimbsList (y :: ys) * 2^64 + x.toNat = u.toNat at hc
      have h_x_nonneg : x.toNat ≥ 0 := Nat.zero_le _
      omega

@[simp] lemma beqInt64_eq (a : AzNat) (i : Int64) :
  a.beqInt64 i = true ↔ (a.toNat : Int) = i.toInt := by
  unfold beqInt64
  simp only [Bool.and_eq_true, beqUInt64_eq]
  constructor
  · rintro ⟨h1, h2⟩
    change decide (decide ((0 : Int64).toBitVec.toInt ≤ i.toBitVec.toInt) = true) = true at h1
    have h1_cast : decide ((0 : Int64).toBitVec.toInt ≤ i.toBitVec.toInt) = true := of_decide_eq_true h1
    have h0 : (0 : Int64).toBitVec.toInt = 0 := rfl
    rw [h0] at h1_cast
    have hh_nonneg : 0 ≤ i.toBitVec.toInt := of_decide_eq_true h1_cast
    have h_toInt : i.toInt = i.toBitVec.toInt := rfl
    have h_toNat : (i.toUInt64.toNat : Int) = i.toBitVec.toNat := rfl
    unfold Int64.toInt BitVec.toInt at *
    split_ifs at hh_nonneg
    · omega
    · omega
  · intro h_eq
    have h_toInt : i.toInt = i.toBitVec.toInt := rfl
    have h_toNat : (i.toUInt64.toNat : Int) = i.toBitVec.toNat := rfl
    have hh_nonneg : 0 ≤ i.toBitVec.toInt := by
      rw [← h_toInt, ← h_eq]
      exact Int.natCast_nonneg a.toNat
    have h1_cast : decide ((0 : Int64).toBitVec.toInt ≤ i.toBitVec.toInt) = true := by
      have h0 : (0 : Int64).toBitVec.toInt = 0 := rfl
      rw [h0]
      exact decide_eq_true hh_nonneg
    have h1_final : decide (decide ((0 : Int64).toBitVec.toInt ≤ i.toBitVec.toInt) = true) = true :=
      decide_eq_true h1_cast
    have h1 : decide (i ≥ 0) = true := by
      change decide (decide ((0 : Int64).toBitVec.toInt ≤ i.toBitVec.toInt) = true) = true
      exact h1_final
    refine ⟨h1, ?_⟩
    unfold Int64.toInt BitVec.toInt at *
    split_ifs at hh_nonneg
    · omega
    · omega


/-- `unsignedAbsInt64 i` is `|i|`. -/
@[simp] theorem toNat_unsignedAbsInt64 (i : Int64) :
    (unsignedAbsInt64 i).toNat = i.toInt.natAbs := by
  unfold unsignedAbsInt64
  have h1 : i.toUInt64.toNat = i.toBitVec.toNat := rfl
  have h2 : i.toInt = i.toBitVec.toInt := rfl
  have hlt : i.toBitVec.toNat < 2 ^ 64 := i.toBitVec.isLt
  have hti : i.toBitVec.toInt =
      if 2 * i.toBitVec.toNat < 2 ^ 64 then (i.toBitVec.toNat : Int)
      else (i.toBitVec.toNat : Int) - 2 ^ 64 := BitVec.toInt_eq_toNat_cond _
  have hneg : i < 0 ↔ i.toBitVec.toInt < 0 := by
    rw [Int64.lt_iff_toInt_lt, h2]; rfl
  rw [h2]
  by_cases hi : i < 0
  · simp only [hi, ↓reduceIte]
    have hsub : (0 - i.toUInt64).toNat = (2 ^ 64 - i.toUInt64.toNat) % 2 ^ 64 := by
      rw [UInt64.toNat_sub]; simp
    rw [hsub, h1]
    have := hneg.mp hi
    split_ifs at hti <;> omega
  · simp only [hi, ↓reduceIte]
    rw [h1]
    have := mt hneg.mpr hi
    split_ifs at hti <;> omega

/-- `eqAbsUInt64 a u` decides `a = |u|`. -/
@[simp] theorem eqAbsUInt64_eq (a : AzNat) (u : UInt64) :
    a.eqAbsUInt64 u = true ↔ a.toNat = u.toNat :=
  beqUInt64_eq a u

/-- `eqAbsInt64 a i` decides `a = |i|`. -/
@[simp] theorem eqAbsInt64_eq (a : AzNat) (i : Int64) :
    a.eqAbsInt64 i = true ↔ a.toNat = i.toInt.natAbs := by
  rw [eqAbsInt64, beqUInt64_eq, toNat_unsignedAbsInt64]
/-- `(drop lo).take (j+1) = (drop lo).take j ++ [a[lo+j]]`-style decomposition for arrays. -/
lemma toNatLimbsList_drop_take_succ (a : Array UInt64) (lo j : Nat)
    (h_idx : lo + j < a.size) :
    toNatLimbsList ((a.toList.drop lo).take (j + 1))
      = toNatLimbsList ((a.toList.drop lo).take j)
        + (a[lo + j]'h_idx).toNat * 2 ^ (64 * j) := by
  have h_drop_len : (a.toList.drop lo).length = a.size - lo := by
    rw [List.length_drop, Array.length_toList]
  have hj_drop : j < (a.toList.drop lo).length := by rw [h_drop_len]; omega
  rw [List.take_succ_eq_append_getElem hj_drop]
  rw [toNatLimbsList_append, List.length_take, Nat.min_eq_left (by omega)]
  have h_get_drop : (a.toList.drop lo)[j]'hj_drop = a[lo + j]'h_idx := by
    rw [List.getElem_drop, Array.getElem_toList]
  rw [h_get_drop]
  have h_single : toNatLimbsList [a[lo + j]'h_idx] = (a[lo + j]'h_idx).toNat := by
    rw [show ([a[lo + j]'h_idx] : List UInt64) = a[lo + j]'h_idx :: [] from rfl,
        toNatLimbsList_cons]
    simp [toNatLimbsList]
  rw [h_single]; ring

/-- A nonempty `AzNat` has positive `toNat`: the top limb is nonzero (by
    `last_ne_zero`), so the whole number is at least `2 ^ (64 * (n - 1))`. -/
theorem toNat_pos_of_size_pos (V : AzNat) (h : 0 < V.limbs.size) :
    2 ^ (64 * (V.limbs.size - 1)) ≤ V.toNat := by
  have h_top_idx : V.limbs.size - 1 < V.limbs.size := Nat.sub_lt h Nat.zero_lt_one
  have h_top_ne : V.limbs[V.limbs.size - 1]'h_top_idx ≠ 0 := by
    intro h0
    apply V.last_ne_zero
    rw [Array.back?_eq_getElem?, Array.getElem?_eq_getElem h_top_idx]
    exact congrArg some h0
  have h_top_pos : 0 < (V.limbs[V.limbs.size - 1]'h_top_idx).toNat := by
    by_contra h_le
    have : (V.limbs[V.limbs.size - 1]'h_top_idx).toNat = 0 := by omega
    exact h_top_ne (UInt64.eq_of_toNat_eq this)
  show toNatLimbsList V.limbs.toList ≥ _
  have h_lt : V.limbs.size - 1 < V.limbs.toList.length := by
    rw [Array.length_toList]; exact h_top_idx
  have h_take_succ_eq : V.limbs.toList.take (V.limbs.size - 1) ++
        [V.limbs.toList[V.limbs.size - 1]'h_lt]
      = V.limbs.toList.take (V.limbs.size - 1 + 1) := by
    rw [List.take_succ_eq_append_getElem]
  have h_take_full : V.limbs.toList.take (V.limbs.size - 1 + 1) = V.limbs.toList := by
    apply List.take_of_length_le
    rw [Array.length_toList]; omega
  have h_arr_eq : V.limbs.toList[V.limbs.size - 1]'h_lt
                    = V.limbs[V.limbs.size - 1]'h_top_idx := Array.getElem_toList _
  have h_decomp : V.limbs.toList
                    = V.limbs.toList.take (V.limbs.size - 1)
                        ++ [V.limbs[V.limbs.size - 1]'h_top_idx] := by
    rw [← h_arr_eq, h_take_succ_eq, h_take_full]
  rw [h_decomp, toNatLimbsList_append]
  have h_take_len : (V.limbs.toList.take (V.limbs.size - 1)).length = V.limbs.size - 1 := by
    rw [List.length_take, Array.length_toList]; omega
  rw [h_take_len]
  have h_single : toNatLimbsList [V.limbs[V.limbs.size - 1]'h_top_idx]
                    = (V.limbs[V.limbs.size - 1]'h_top_idx).toNat := by
    show toNatLimbsList ((V.limbs[V.limbs.size - 1]'h_top_idx) :: []) = _
    rw [toNatLimbsList_cons]; simp [toNatLimbsList]
  rw [h_single]
  calc 2 ^ (64 * (V.limbs.size - 1))
      = 1 * 2 ^ (64 * (V.limbs.size - 1)) := by ring
    _ ≤ (V.limbs[V.limbs.size - 1]'h_top_idx).toNat * 2 ^ (64 * (V.limbs.size - 1)) :=
        Nat.mul_le_mul_right _ h_top_pos
    _ ≤ (V.limbs[V.limbs.size - 1]'h_top_idx).toNat * 2 ^ (64 * (V.limbs.size - 1)) +
          toNatLimbsList (V.limbs.toList.take (V.limbs.size - 1)) := Nat.le_add_right _ _

/-- `U.toNat = 0` iff `U.limbs` is empty. -/
theorem toNat_eq_zero_iff (U : AzNat) : U.toNat = 0 ↔ U.limbs.size = 0 := by
  constructor
  · intro h
    by_contra h_ne
    have h_pos : 0 < U.limbs.size := Nat.pos_of_ne_zero h_ne
    have h_lb := toNat_pos_of_size_pos U h_pos
    have h_pow_pos : 0 < (2 : Nat) ^ (64 * (U.limbs.size - 1)) := Nat.two_pow_pos _
    omega
  · intro h
    have h_nil : U.limbs.toList = [] := by
      have : U.limbs.toList.length = 0 := h
      exact List.length_eq_zero_iff.mp this
    show toNatLimbsList U.limbs.toList = 0
    rw [h_nil]; rfl

/-- `U.toNat < 2 ^ (64 * U.limbs.size)`. -/
theorem toNat_lt_pow (U : AzNat) : U.toNat < 2 ^ (64 * U.limbs.size) := by
  show toNatLimbsList U.limbs.toList < _
  have h := toNatLimbsList_lt_pow U.limbs.toList
  have h_len : U.limbs.toList.length = U.limbs.size := rfl
  rw [h_len] at h; exact h

/-- For a divisor of size ≥ 1, `V.toNat` strictly exceeds anything with fewer limbs. -/
theorem toNat_lt_of_size_lt (U V : AzNat) (h : U.limbs.size < V.limbs.size) :
    U.toNat < V.toNat := by
  have hV_pos : 0 < V.limbs.size := by omega
  have h_U_lt : U.toNat < 2 ^ (64 * U.limbs.size) := toNat_lt_pow U
  have h_V_lb : 2 ^ (64 * (V.limbs.size - 1)) ≤ V.toNat :=
    toNat_pos_of_size_pos V hV_pos
  have h_pow_le : 2 ^ (64 * U.limbs.size) ≤ 2 ^ (64 * (V.limbs.size - 1)) := by
    apply Nat.pow_le_pow_right (by decide)
    omega
  omega

/-- Shorthand: limb-list value of the slice `a[lo, lo+len)`. -/
@[reducible] def sliceVal (a : Array UInt64) (lo len : Nat) : Nat :=
  toNatLimbsList ((a.toList.drop lo).take len)

/-! ### Narrower machine integers -/

@[simp] theorem beqUInt32_eq (a : AzNat) (u : UInt32) :
    a.beqUInt32 u = true ↔ a.toNat = u.toNat := by
  rw [beqUInt32, beqUInt64_eq, UInt32.toNat_toUInt64]

@[simp] theorem beqUInt16_eq (a : AzNat) (u : UInt16) :
    a.beqUInt16 u = true ↔ a.toNat = u.toNat := by
  rw [beqUInt16, beqUInt64_eq, UInt16.toNat_toUInt64]

@[simp] theorem beqUInt8_eq (a : AzNat) (u : UInt8) :
    a.beqUInt8 u = true ↔ a.toNat = u.toNat := by
  rw [beqUInt8, beqUInt64_eq, UInt8.toNat_toUInt64]

@[simp] theorem beqUSize_eq (a : AzNat) (u : USize) :
    a.beqUSize u = true ↔ a.toNat = u.toNat := by
  rw [beqUSize, beqUInt64_eq, USize.toNat_toUInt64]

@[simp] theorem beqInt32_eq (a : AzNat) (i : Int32) :
    a.beqInt32 i = true ↔ (a.toNat : Int) = i.toInt := by
  rw [beqInt32, beqInt64_eq, Int32.toInt_toInt64]

@[simp] theorem beqInt16_eq (a : AzNat) (i : Int16) :
    a.beqInt16 i = true ↔ (a.toNat : Int) = i.toInt := by
  rw [beqInt16, beqInt64_eq, Int16.toInt_toInt64]

@[simp] theorem beqInt8_eq (a : AzNat) (i : Int8) :
    a.beqInt8 i = true ↔ (a.toNat : Int) = i.toInt := by
  rw [beqInt8, beqInt64_eq, Int8.toInt_toInt64]

@[simp] theorem beqISize_eq (a : AzNat) (i : ISize) :
    a.beqISize i = true ↔ (a.toNat : Int) = i.toInt := by
  rw [beqISize, beqInt64_eq, ISize.toInt_toInt64]

/-! ### `eqAbs` against narrower machine integers -/

@[simp] theorem eqAbsUInt32_eq (a : AzNat) (u : UInt32) :
    a.eqAbsUInt32 u = true ↔ a.toNat = u.toNat := by
  rw [eqAbsUInt32, eqAbsUInt64_eq, UInt32.toNat_toUInt64]

@[simp] theorem eqAbsUInt16_eq (a : AzNat) (u : UInt16) :
    a.eqAbsUInt16 u = true ↔ a.toNat = u.toNat := by
  rw [eqAbsUInt16, eqAbsUInt64_eq, UInt16.toNat_toUInt64]

@[simp] theorem eqAbsUInt8_eq (a : AzNat) (u : UInt8) :
    a.eqAbsUInt8 u = true ↔ a.toNat = u.toNat := by
  rw [eqAbsUInt8, eqAbsUInt64_eq, UInt8.toNat_toUInt64]

@[simp] theorem eqAbsUSize_eq (a : AzNat) (u : USize) :
    a.eqAbsUSize u = true ↔ a.toNat = u.toNat := by
  rw [eqAbsUSize, eqAbsUInt64_eq, USize.toNat_toUInt64]

@[simp] theorem eqAbsInt32_eq (a : AzNat) (i : Int32) :
    a.eqAbsInt32 i = true ↔ a.toNat = i.toInt.natAbs := by
  rw [eqAbsInt32, eqAbsInt64_eq, Int32.toInt_toInt64]

@[simp] theorem eqAbsInt16_eq (a : AzNat) (i : Int16) :
    a.eqAbsInt16 i = true ↔ a.toNat = i.toInt.natAbs := by
  rw [eqAbsInt16, eqAbsInt64_eq, Int16.toInt_toInt64]

@[simp] theorem eqAbsInt8_eq (a : AzNat) (i : Int8) :
    a.eqAbsInt8 i = true ↔ a.toNat = i.toInt.natAbs := by
  rw [eqAbsInt8, eqAbsInt64_eq, Int8.toInt_toInt64]

@[simp] theorem eqAbsISize_eq (a : AzNat) (i : ISize) :
    a.eqAbsISize i = true ↔ a.toNat = i.toInt.natAbs := by
  rw [eqAbsISize, eqAbsInt64_eq, ISize.toInt_toInt64]

end Azurite.AzNat
