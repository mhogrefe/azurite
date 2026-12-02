/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.DivExact
public import Azurite.AzNat.Equiv.TrailingZeros
public import Azurite.AzNat.Equiv.ShiftRight
public import Azurite.AzNat.Equiv.Div.SubMulLimbs
public import Azurite.AzNat.Equiv.Div.Schoolbook2
public import Azurite.AzNat.Equiv.Sub
public import Azurite.AzNat.Equiv.SubMul
public import Mathlib.RingTheory.Coprime.Lemmas
public import Azurite.UInt64.Equiv.WideMul
public import Azurite.AzNat.Equiv.Size
public import Azurite.AzNat.Equiv.AddMul
public import Azurite.AzNat.Equiv.Div.DivMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Correctness of `divExact`

`limbInverse_spec`: for odd `u`, `u · limbInverse u = 1` in `UInt64` (computed in `ZMod (2^64)`,
where `1 − u x` squares at each Newton step).  `toNat_divExact`, `divExact_eq`: when `y ∣ x`,
`divExact x y = x / y` (the common power of two cancels).
-/

namespace Azurite.AzNat

private abbrev Z := ZMod (2 ^ 64)

private def cast (u : UInt64) : Z := (u.toNat : Z)

private theorem cast_mul (a b : UInt64) : cast (a * b) = cast a * cast b := by
  simp [cast, UInt64.toNat_mul, Nat.cast_mul]
private theorem cast_sub (a b : UInt64) : cast (a - b) = cast a - cast b := by
  unfold cast
  rw [UInt64.toNat_sub]
  rw [ZMod.natCast_mod]
  have hb := b.toNat_lt
  have hb := b.toNat_lt
  rw [Nat.cast_add, Nat.cast_sub hb.le]
  have h0 : ((2 ^ 64 : Nat) : Z) = 0 := ZMod.natCast_self _
  rw [h0]; ring
private theorem cast_inj {a b : UInt64} (h : cast a = cast b) : a = b := by
  unfold cast at h
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [Nat.mod_eq_of_lt a.toNat_lt, Nat.mod_eq_of_lt b.toNat_lt] at h
  exact UInt64.toNat_inj.mp h

/-- `limbInverse u` inverts an odd `u` modulo `2^64`: `1 − u x` squares at each Newton step
and `(1 − u)^64 ≡ 0` for odd `u`. -/
theorem limbInverse_spec (u : UInt64) (hu : u.toNat % 2 = 1) : u * limbInverse u = 1 := by
  apply cast_inj
  have step : ∀ x, 1 - cast u * cast (limbInvStep u x) = (1 - cast u * cast x) ^ 2 := by
    intro x; simp only [limbInvStep, cast_mul, cast_sub]
    have : cast 2 = 2 := rfl
    rw [this]; ring
  have h1 : (1 - cast u) ^ 64 = 0 := by
    obtain ⟨c, hc⟩ : ∃ c, u.toNat = 2 * c + 1 := ⟨u.toNat / 2, by omega⟩
    have : 1 - cast u = 2 * (-(c : Z)) := by unfold cast; rw [hc]; push_cast; ring
    rw [this, mul_pow]
    have h2 : (2 : Z) ^ 64 = 0 := by
      have := ZMod.natCast_self (2 ^ 64); push_cast at this; exact this
    rw [h2, zero_mul]
  have key : 1 - cast u * cast (limbInverse u) = 0 := by
    unfold limbInverse
    rw [step, step, step, step, step, step]
    have : cast 1 = 1 := rfl
    rw [this, mul_one, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    norm_num; exact h1
  rw [cast_mul]
  have : cast 1 = 1 := rfl
  rw [this]
  linear_combination -key

/-- `mulHiSmall q d small` is the high word of `q · d` (the two-product form needs `d < 2^32`). -/
theorem toNat_mulHiSmall (q d : UInt64) (small : Bool) (hs : small = true → d.toNat < 2 ^ 32) :
    (mulHiSmall q d small).toNat = q.toNat * d.toNat / 2 ^ 64 := by
  unfold mulHiSmall
  split_ifs with h
  · have hd := hs h
    have hq := q.toNat_lt
    set Q := q.toNat
    set D := d.toNat
    have h1 : (q >>> 32).toNat = Q / 2 ^ 32 := by
      rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow, Q]
    have h0 : (q &&& 0xFFFFFFFF).toNat = Q % 2 ^ 32 := by
      rw [UInt64.toNat_and]
      have : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := rfl
      rw [this, Nat.and_two_pow_sub_one_eq_mod]
    have hm1 : ((q >>> 32) * d).toNat = Q / 2 ^ 32 * D := by
      rw [UInt64.toNat_mul, h1]; apply Nat.mod_eq_of_lt
      calc Q / 2 ^ 32 * D < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' (by omega) hd
        _ = 2 ^ 64 := by norm_num
    have hm0 : ((q &&& 0xFFFFFFFF) * d).toNat = Q % 2 ^ 32 * D := by
      rw [UInt64.toNat_mul, h0]; apply Nat.mod_eq_of_lt
      calc Q % 2 ^ 32 * D < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' (Nat.mod_lt _ (by norm_num)) hd
        _ = 2 ^ 64 := by norm_num
    have hs0 : (((q &&& 0xFFFFFFFF) * d) >>> 32).toNat = Q % 2 ^ 32 * D / 2 ^ 32 := by
      rw [UInt64.toNat_shiftRight, hm0]; simp [Nat.shiftRight_eq_div_pow]
    have hsum : ((q >>> 32) * d + (((q &&& 0xFFFFFFFF) * d) >>> 32)).toNat
        = Q / 2 ^ 32 * D + Q % 2 ^ 32 * D / 2 ^ 32 := by
      rw [UInt64.toNat_add, hm1, hs0]; apply Nat.mod_eq_of_lt
      have a1 : Q / 2 ^ 32 * D ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have a2 : Q % 2 ^ 32 * D / 2 ^ 32 < 2 ^ 32 := by
        apply Nat.div_lt_of_lt_mul
        calc Q % 2 ^ 32 * D < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' (Nat.mod_lt _ (by norm_num)) hd
          _ = 2 ^ 32 * 2 ^ 32 := rfl
      omega
    rw [UInt64.toNat_shiftRight, hsum]
    have h32 : (32 : UInt64).toNat % 64 = 32 := rfl
    rw [h32, Nat.shiftRight_eq_div_pow]
    have hQ := Nat.div_add_mod Q (2 ^ 32)
    have e : Q * D = (Q % 2 ^ 32 * D) + (Q / 2 ^ 32 * D) * 2 ^ 32 := by
      conv_lhs => rw [← hQ]
      ring
    rw [e, show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by norm_num, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ (by norm_num), Nat.add_comm]
  · have := UInt64.toNat_wideMul q d
    have h2 := (UInt64.wideMul q d).2.toNat_lt
    omega

/-- The invariant of Jebelean's loop: `d · Q = X + c · 2^(64 i)` for the quotient limbs `Q`, the
low `i` limbs `X` of the dividend and the carry `c`. -/
theorem jebLoop_spec (d dinv : UInt64) (small : Bool) (hinv : d * dinv = 1)
    (hs : small = true → d.toNat < 2 ^ 32) (a : Array UInt64) (i : Nat) (c : UInt64)
    (acc : Array UInt64) (hacc : acc.size = i) (hi : i ≤ a.size)
    (H : d.toNat * toNatLimbsList acc.toList
      = toNatLimbsList (a.toList.take i) + c.toNat * 2 ^ (64 * i)) :
    (jebLoop d dinv small a i c acc).1.size = a.size ∧
      d.toNat * toNatLimbsList (jebLoop d dinv small a i c acc).1.toList
        = toNatLimbsList a.toList
          + (jebLoop d dinv small a i c acc).2.toNat * 2 ^ (64 * a.size) := by
  induction h : a.size - i generalizing i c acc with
  | zero =>
    have hia : i = a.size := by omega
    rw [jebLoop]; simp only [show ¬ i < a.size by omega, ↓reduceDIte]
    subst hia
    rw [List.take_of_length_le (by simp)] at H
    exact ⟨hacc, H⟩
  | succ m ih =>
    have hlt : i < a.size := by omega
    rw [jebLoop]; simp only [hlt, ↓reduceDIte]
    set ai := a[i]
    set q := (ai - c) * dinv with hqdef
    set b : UInt64 := if ai < c then 1 else 0 with hb
    -- facts about the step
    have hdinv : (d.toNat * dinv.toNat) % 2 ^ 64 = 1 := by
      have := congrArg UInt64.toNat hinv; rw [UInt64.toNat_mul] at this; exact this
    have hr : (ai - c).toNat + c.toNat = ai.toNat + b.toNat * 2 ^ 64 := by
      rw [UInt64.toNat_sub]
      have := ai.toNat_lt; have := c.toNat_lt
      by_cases hlt : ai < c
      · rw [UInt64.lt_iff_toNat_lt] at hlt
        have : b.toNat = 1 := by simp [hb, UInt64.lt_iff_toNat_lt, hlt]
        rw [this]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [UInt64.lt_iff_toNat_lt] at hlt
        have : b.toNat = 0 := by simp [hb, UInt64.lt_iff_toNat_lt, hlt]
        rw [this]; rw [show 2 ^ 64 - c.toNat + ai.toNat = ai.toNat - c.toNat + 1 * 2 ^ 64 by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hqd : q.toNat * d.toNat % 2 ^ 64 = (ai - c).toNat := by
      rw [hqdef, UInt64.toNat_mul, Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod,
        Nat.mul_comm dinv.toNat, hdinv, Nat.mul_one, Nat.mod_mod,
        Nat.mod_eq_of_lt (UInt64.toNat_lt _)]
    have hhi := toNat_mulHiSmall q d small hs
    have hqdlt : q.toNat * d.toNat / 2 ^ 64 + 1 < 2 ^ 64 := by
      have := q.toNat_lt; have := d.toNat_lt
      have : q.toNat * d.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
      have : q.toNat * d.toNat / 2 ^ 64 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) / 2 ^ 64 :=
        Nat.div_le_div_right this
      have : (2 ^ 64 - 1) * (2 ^ 64 - 1) / 2 ^ 64 = 2 ^ 64 - 2 := by norm_num
      omega
    have hb1 : b.toNat ≤ 1 := by simp only [hb]; split <;> simp
    have hc' : (mulHiSmall q d small + b).toNat = q.toNat * d.toNat / 2 ^ 64 + b.toNat := by
      rw [UInt64.toNat_add, hhi]; apply Nat.mod_eq_of_lt; omega
    have H' : d.toNat * toNatLimbsList (acc.push q).toList
        = toNatLimbsList (a.toList.take (i + 1))
          + (mulHiSmall q d small + b).toNat * 2 ^ (64 * (i + 1)) := by
      rw [Array.toList_push, toNatLimbsList_append_singleton, Array.length_toList, hacc,
        toNatLimbsList_take_add_one_getD, ← getD_eq_toList_getD, hc']
      have hget : a.getD i 0 = ai := by simp [Array.getD, hlt, ai]
      rw [hget]
      have hdm := Nat.div_add_mod (q.toNat * d.toNat) (2 ^ 64)
      rw [hqd] at hdm
      have hp : (2 : Nat) ^ (64 * (i + 1)) = 2 ^ (64 * i) * 2 ^ 64 := by ring
      rw [hp]
      generalize (2 : Nat) ^ (64 * i) = P at H ⊢
      generalize (2 : Nat) ^ 64 = W at hdm hr ⊢
      zify at H hdm hr ⊢
      linear_combination H - P * hdm + P * hr
    exact ih (i + 1) (mulHiSmall q d small + b) (acc.push q)
      (by rw [Array.size_push, hacc]) (by omega) H' (by omega)

/-- **`divExactLimb` is the exact quotient**: `d` odd and dividing `x` give `x / d`.  From the
invariant, `d (Q − x/d) = c · 2^(64n)`, and `d` is coprime to `2^(64n)` with `Q < 2^(64n)`. -/
theorem toNat_divExactLimb (x : AzNat) (d : UInt64) (hodd : d.toNat % 2 = 1)
    (hdx : d.toNat ∣ x.toNat) : (divExactLimb x d).toNat = x.toNat / d.toNat := by
  unfold divExactLimb
  rw [toNat_ofLimbs]
  have hs : (decide (d < 4294967296)) = true → d.toNat < 2 ^ 32 := by
    intro h; simp only [decide_eq_true_eq] at h; rw [UInt64.lt_iff_toNat_lt] at h; exact h
  obtain ⟨hsz, hv⟩ := jebLoop_spec d (limbInverse d) _ (limbInverse_spec d hodd) hs x.limbs 0 0
    (Array.emptyWithCapacity x.limbs.size) (by simp) (Nat.zero_le _) (by simp [toNatLimbsList])
  set R := jebLoop d (limbInverse d) (decide (d < 4294967296)) x.limbs 0 0
    (Array.emptyWithCapacity x.limbs.size)
  have hx : toNatLimbsList x.limbs.toList = x.toNat := rfl
  rw [hx] at hv
  set Q := toNatLimbsList R.1.toList
  set n := x.limbs.size
  have hQ : Q < 2 ^ (64 * n) := by
    have := toNatLimbsList_lt_pow R.1.toList; rwa [Array.length_toList, hsz] at this
  obtain ⟨k, hk⟩ := hdx
  have hd0 : 0 < d.toNat := by omega
  have hkle : k ≤ Q := by
    by_contra hc; push Not at hc
    have : d.toNat * Q < d.toNat * k := Nat.mul_lt_mul_of_pos_left hc hd0
    omega
  have hcop : Nat.Coprime d.toNat (2 ^ (64 * n)) := by
    apply Nat.Coprime.pow_right
    exact (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)))
  have hdiv : 2 ^ (64 * n) ∣ d.toNat * (Q - k) :=
    ⟨R.2.toNat, by rw [Nat.mul_sub, hv, hk]; ring_nf; omega⟩
  have h2 : 2 ^ (64 * n) ∣ Q - k := (Nat.Coprime.dvd_of_dvd_mul_left hcop.symm hdiv)
  have hlt : Q - k < 2 ^ (64 * n) := by omega
  have : Q - k = 0 := Nat.eq_zero_of_dvd_of_lt h2 hlt
  rw [hk, Nat.mul_div_cancel_left _ hd0]
  omega

/-- A limb list's value from a prefix, a window and a suffix. -/
theorem val_split3 (l : List UInt64) (i k : Nat) (h : i + k ≤ l.length) :
    toNatLimbsList l = toNatLimbsList (l.take i)
      + 2 ^ (64 * i) * toNatLimbsList ((l.drop i).take k)
      + 2 ^ (64 * (i + k)) * toNatLimbsList (l.drop (i + k)) := by
  rw [toNatLimbsList_take_drop l i (by omega),
    toNatLimbsList_take_drop (l.drop i) k (by simp; omega), List.drop_drop]
  have : (2 : Nat) ^ (64 * (i + k)) = 2 ^ (64 * i) * 2 ^ (64 * k) := by ring
  rw [this]; ring

/-- The value of a limb list with its last limb replaced. -/
theorem val_set_last (l : List UInt64) (v : UInt64) (h : 0 < l.length) :
    toNatLimbsList (l.set (l.length - 1) v)
      = toNatLimbsList (l.take (l.length - 1)) + v.toNat * 2 ^ (64 * (l.length - 1)) := by
  have hl : l.set (l.length - 1) v = l.take (l.length - 1) ++ [v] := by
    rw [List.set_eq_take_append_cons_drop, ite_eq_left (by omega),
      List.drop_of_length_le (by omega : l.length ≤ l.length - 1 + 1)]
  rw [hl, toNatLimbsList_append_singleton, List.length_take, Nat.min_eq_left (by omega)]
  ring

/-- Regime A: subtracting `q · y` (with borrow out `r.2`) at `i`, then propagating the borrow. -/
theorem jebFixA_spec (R : Array UInt64) (r : Array UInt64 × Bool) (i n q Y : Nat)
    (hrs : r.1.size = R.size) (hin : i + n + 1 ≤ R.size)
    (hpre : r.1.toList.take i = R.toList.take i)
    (hsuf : r.1.toList.drop (i + (n + 1)) = R.toList.drop (i + (n + 1)))
    (hmid : toNatLimbsList ((R.toList.drop i).take (n + 1)) + r.2.toNat * 2 ^ (64 * (n + 1))
      = toNatLimbsList ((r.1.toList.drop i).take (n + 1)) + q * Y) :
    ((2 : ℤ) ^ (64 * R.size)) ∣ (toNatLimbsList R.toList : ℤ)
      - toNatLimbsList (jebFixA r (i + n + 1)).toList - q * Y * 2 ^ (64 * i) := by
  set m := R.size with hm
  have splitR := val_split3 R.toList i (n + 1) (by simp; omega)
  have splitr := val_split3 r.1.toList i (n + 1) (by simp [hrs]; omega)
  rw [hpre, hsuf] at splitr
  have hpow : (2 : ℤ) ^ (64 * m)
      = 2 ^ (64 * i) * 2 ^ (64 * (n + 1)) * 2 ^ (64 * (m - (i + (n + 1)))) := by
    rw [← pow_add, ← pow_add, show 64 * i + 64 * (n + 1) + 64 * (m - (i + (n + 1))) = 64 * m by
      omega]
  have hpow2 : (2 : ℤ) ^ (64 * (i + (n + 1))) = 2 ^ (64 * i) * 2 ^ (64 * (n + 1)) := by ring
  unfold jebFixA
  split_ifs with hb
  · obtain ⟨hb1, hlt⟩ := hb
    have hsl := subLimb_toNat r.1 (i + n + 1) r.1.size 1 (Nat.le_of_lt hlt) le_rfl hlt
    have hspre := subLimb_toList_take r.1 (i + n + 1) r.1.size 1 (Nat.le_of_lt hlt) le_rfl
    have hss := subLimb_size r.1 (i + n + 1) r.1.size 1 (Nat.le_of_lt hlt) le_rfl
    set s := subLimb r.1 (i + n + 1) r.1.size 1 (Nat.le_of_lt hlt) le_rfl
    rw [hrs] at hss hsl
    have splits := val_split3 s.1.toList i (n + 1) (by simp [hss]; omega)
    have hsP : s.1.toList.take i = R.toList.take i := by
      have h1 := congrArg (List.take i) hspre
      rw [List.take_take, List.take_take, Nat.min_eq_left (by omega : i ≤ i + n + 1)] at h1
      rw [h1, hpre]
    have hsW : (s.1.toList.drop i).take (n + 1) = (r.1.toList.drop i).take (n + 1) := by
      have e : ∀ l : List UInt64, (l.drop i).take (n + 1) = (l.take (i + n + 1)).drop i := by
        intro l; rw [List.drop_take, show i + n + 1 - i = n + 1 by omega]
      rw [e, e, hspre]
    rw [hsP, hsW] at splits
    have hdS : (s.1.toList.drop (i + n + 1)).take (m - (i + n + 1))
        = s.1.toList.drop (i + (n + 1)) := by
      rw [Nat.add_assoc]; exact List.take_of_length_le (by simp [hss])
    have hdS' : (r.1.toList.drop (i + n + 1)).take (m - (i + n + 1))
        = R.toList.drop (i + (n + 1)) := by
      rw [Nat.add_assoc, hsuf]; exact List.take_of_length_le (by simp; omega)
    simp only [] at hsl
    rw [hdS, hdS'] at hsl
    rw [hb1] at hmid
    simp only [Bool.toNat_true, Nat.one_mul, UInt64.toNat_one] at hmid hsl
    rw [splitR, splits]
    refine ⟨-(s.2.toNat : ℤ), ?_⟩
    rw [hpow]
    push_cast
    rw [hpow2]
    rw [show m - (i + n + 1) = m - (i + (n + 1)) by omega] at hsl
    zify at hmid hsl
    linear_combination (2 : ℤ) ^ (64 * i) * hmid + (2 : ℤ) ^ (64 * i) * 2 ^ (64 * (n + 1)) * hsl
  · rw [splitR, splitr]
    by_cases hb2 : r.2 = true
    · have hmn : i + (n + 1) = m := by
        have : ¬ i + n + 1 < r.1.size := fun h => hb ⟨hb2, h⟩
        rw [hrs] at this; omega
      have hS : R.toList.drop (i + (n + 1)) = [] := List.drop_of_length_le (by simp; omega)
      rw [hS]
      rw [hb2] at hmid
      simp only [Bool.toNat_true, Nat.one_mul] at hmid
      refine ⟨-1, ?_⟩
      rw [show 64 * m = 64 * i + 64 * (n + 1) by omega, pow_add]
      zify at hmid
      have h0 : toNatLimbsList ([] : List UInt64) = 0 := rfl
      rw [h0]
      push_cast
      linear_combination (2 : ℤ) ^ (64 * i) * hmid
    · have hb3 : r.2 = false := by simpa using hb2
      rw [hb3] at hmid
      simp only [Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at hmid
      refine ⟨0, ?_⟩
      zify at hmid
      push_cast
      linear_combination (2 : ℤ) ^ (64 * i) * hmid

/-- Wrapping subtraction of limbs: `(a − x) + x = a + e · 2^64` for some `e`. -/
theorem uint64_sub_add (a x : UInt64) :
    ∃ e : Nat, (a - x).toNat + x.toNat = a.toNat + e * 2 ^ 64 := by
  rw [UInt64.toNat_sub]
  have ha := a.toNat_lt; have hx := x.toNat_lt
  by_cases h : x.toNat ≤ a.toNat
  · refine ⟨0, ?_⟩
    rw [show 2 ^ 64 - x.toNat + a.toNat = a.toNat - x.toNat + 1 * 2 ^ 64 by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
  · refine ⟨1, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- Regime B: subtracting `q · (y mod β^(L−1))` over the top window `[i, m)` (`L = m − i`
limbs), then the low word of `q · y_(L−1)` from the top limb, removes `q · y · β^i` modulo `β^m`. -/
theorem jebFixB_spec (R a : Array UInt64) (y : Array UInt64) (i : Nat) (q : UInt64) (b : Nat)
    (hi : i < R.size) (has : a.size = R.size) (hy : R.size - i ≤ y.size)
    (hpre : a.toList.take i = R.toList.take i)
    (hmid : toNatLimbsList (R.toList.drop i) + b * 2 ^ (64 * (R.size - i))
      = toNatLimbsList (a.toList.drop i)
        + q.toNat * toNatLimbsList (y.toList.take (R.size - i - 1))) :
    ((2 : ℤ) ^ (64 * R.size)) ∣ (toNatLimbsList R.toList : ℤ)
      - toNatLimbsList (jebFixB a q (y.getD (R.size - i - 1) 0)).toList
      - q.toNat * toNatLimbsList y.toList * 2 ^ (64 * i) := by
  set m := R.size with hm
  set nB := m - i - 1 with hnB
  set yTop := y.getD nB 0 with hyTop
  set atop := a.getD (m - 1) 0 with hatop
  unfold jebFixB
  rw [has]
  have hlen : a.toList.length = m := by simp [has]
  have hset : (a.setIfInBounds (m - 1) (atop - q * yTop)).toList
      = a.toList.set (a.toList.length - 1) (atop - q * yTop) := by
    rw [Array.toList_setIfInBounds, hlen]
  rw [hset, val_set_last _ _ (by omega), hlen]
  -- the value of `a` around its top limb
  have hVa : toNatLimbsList a.toList
      = toNatLimbsList (a.toList.take (m - 1)) + atop.toNat * 2 ^ (64 * (m - 1)) := by
    have := val_set_last a.toList atop (by omega)
    rw [hlen] at this
    rw [← this]
    congr 1
    apply List.ext_getElem (by simp)
    intro j h1 h2
    rw [List.getElem_set]
    split_ifs with hj
    · subst hj; simp [hatop, Array.getD, has]; intro h; omega
    · rfl
  -- prefix / window splits
  have hR := toNatLimbsList_take_drop R.toList i (by simp; omega)
  have ha := toNatLimbsList_take_drop a.toList i (by simp [has]; omega)
  rw [hpre] at ha
  -- the divisor around limb `nB`
  have hY := val_split3 y.toList nB 1 (by simp; omega)
  have hYtop : toNatLimbsList ((y.toList.drop nB).take 1) = yTop.toNat := by
    rw [List.drop_eq_getElem_cons (by simp; omega)]
    simp [toNatLimbsList, hyTop, Array.getD, show nB < y.size by omega]
  rw [hYtop] at hY
  -- the top-limb subtraction
  obtain ⟨e, he⟩ := uint64_sub_add atop (q * yTop)
  have hlo : (q * yTop).toNat = q.toNat * yTop.toNat % 2 ^ 64 := UInt64.toNat_mul _ _
  have hdm := Nat.div_add_mod (q.toNat * yTop.toNat) (2 ^ 64)
  rw [← hlo] at hdm
  have p1 : (2 : ℤ) ^ (64 * m) = 2 ^ (64 * i) * 2 ^ (64 * (m - i)) := by
    rw [← pow_add, show 64 * i + 64 * (m - i) = 64 * m by omega]
  have p2 : (2 : ℤ) ^ (64 * (m - 1)) = 2 ^ (64 * i) * 2 ^ (64 * nB) := by
    rw [← pow_add, show 64 * i + 64 * nB = 64 * (m - 1) by omega]
  have p3 : (2 : ℤ) ^ (64 * (nB + 1)) = 2 ^ (64 * nB) * 2 ^ 64 := by ring
  have p4 : (2 : ℤ) ^ (64 * (m - i)) = 2 ^ (64 * nB) * 2 ^ 64 := by
    rw [← pow_add, show 64 * nB + 64 = 64 * (m - i) by omega]
  refine ⟨-((b : ℤ) + e + (q.toNat * yTop.toNat / 2 ^ 64 : ℕ)
      + q.toNat * toNatLimbsList (y.toList.drop (nB + 1))), ?_⟩
  rw [hR]
  generalize q.toNat * yTop.toNat / 2 ^ 64 = H at hdm ⊢
  zify at hmid hVa ha hY he hdm
  rw [hVa] at ha
  push_cast
  rw [p4] at hmid
  rw [p2] at ha ⊢
  rw [p3] at hY
  rw [p4] at p1
  rw [p1]
  generalize (2 : ℤ) ^ (64 * i) = B at *
  generalize (2 : ℤ) ^ (64 * nB) = C at *
  generalize (2 : ℤ) ^ 64 = W at *
  linear_combination B * hmid - ha - B * C * he + B * C * hdm - (q.toNat : ℤ) * B * hY


/-- One row removes `q · y · β^i` modulo `β^m`, `q` being the row's quotient limb. -/
theorem jebRow_spec (y : Array UInt64) (dinv : UInt64) (R : Array UInt64) (i : Nat)
    (hi : i < R.size) :
    ((2 : ℤ) ^ (64 * R.size)) ∣ (toNatLimbsList R.toList : ℤ)
      - toNatLimbsList (jebRow y dinv R i hi).1.toList
      - (jebRow y dinv R i hi).2.toNat * toNatLimbsList y.toList * 2 ^ (64 * i) := by
  unfold jebRow
  dsimp only
  split_ifs with hA
  · have hmid := subMulLimbs_toNat R y i 0 y.size (R[i] * dinv) hA (by omega)
    have hYfull : (y.toList.drop 0).take y.size = y.toList := by simp
    rw [hYfull] at hmid
    have hsuf := subMulLimbs_toList_drop R y i 0 y.size (R[i] * dinv) hA (by omega)
    rw [Nat.add_assoc] at hsuf
    exact jebFixA_spec R _ i y.size (R[i] * dinv).toNat _
      (subMulLimbs_size _ _ _ _ _ _ _ _) hA
      (subMulLimbs_toList_take_le R y i 0 y.size (R[i] * dinv) hA (by omega) i le_rfl) hsuf hmid
  · have hn1 : R.size - i - 1 + 1 = R.size - i := by omega
    have hmid := subMulLimbs_toNat R y i 0 (R.size - i - 1) (R[i] * dinv) (by omega) (by omega)
    rw [hn1, List.take_of_length_le (by simp : (R.toList.drop i).length ≤ R.size - i),
      List.take_of_length_le (by simp [subMulLimbs_size] :
        ((subMulLimbs R y i 0 (R.size - i - 1) (R[i] * dinv) (by omega) (by omega)).1.toList.drop
          i).length ≤ R.size - i),
      List.drop_zero] at hmid
    exact jebFixB_spec R _ y i (R[i] * dinv) _ hi (subMulLimbs_size _ _ _ _ _ _ _ _) (by omega)
      (subMulLimbs_toList_take_le R y i 0 _ (R[i] * dinv) (by omega) (by omega) i le_rfl) hmid


/-- The row's quotient limb is `R[i] · dinv`. -/
theorem jebRow_q (y : Array UInt64) (dinv : UInt64) (R : Array UInt64) (i : Nat)
    (hi : i < R.size) : (jebRow y dinv R i hi).2 = R[i] * dinv := by
  unfold jebRow; dsimp only; split_ifs <;> rfl

/-- If `β^i ∣ V`, then `V ≡ R[i] β^i (mod β^(i+1))`. -/
theorem digit_dvd (R : Array UInt64) (i : Nat) (hi : i < R.size)
    (H : ((2 : ℤ) ^ (64 * i)) ∣ (toNatLimbsList R.toList : ℤ)) :
    ((2 : ℤ) ^ (64 * (i + 1))) ∣ (toNatLimbsList R.toList : ℤ) - R[i].toNat * 2 ^ (64 * i) := by
  have hsplit := toNatLimbsList_take_drop R.toList (i + 1) (by simp; omega)
  have hstep := toNatLimbsList_take_add_one_getD R.toList i
  have hget : R.toList.getD i 0 = R[i] := by simp [List.getD_eq_getElem?_getD, hi]
  rw [hget] at hstep
  have htake : toNatLimbsList (R.toList.take i) = toNatLimbsList R.toList % 2 ^ (64 * i) :=
    toNatLimbsList_take _ _
  have h0 : toNatLimbsList R.toList % 2 ^ (64 * i) = 0 := by
    have := Int.emod_emod_of_dvd (toNatLimbsList R.toList : ℤ) H
    exact_mod_cast (Int.emod_eq_zero_of_dvd H : _)
  rw [h0] at htake
  refine ⟨toNatLimbsList (R.toList.drop (i + 1)), ?_⟩
  rw [hsplit, hstep, htake]
  push_cast; ring

/-- `q · y ≡ R[i] (mod β)` for `q = R[i] · dinv`, `y₀ · dinv = 1`. -/
theorem qy_mod (y : Array UInt64) (dinv u : UInt64) (hy : 0 < y.size)
    (hinv : y[0] * dinv = 1) :
    ((2 : ℤ) ^ 64) ∣ ((u * dinv).toNat * toNatLimbsList y.toList : ℤ) - u.toNat := by
  have hY := toNatLimbsList_take_drop y.toList 1 (by simp; omega)
  have hY1 : toNatLimbsList (y.toList.take 1) = y[0].toNat := by
    have := toNatLimbsList_take_add_one_getD y.toList 0
    rw [List.take_zero] at this
    rw [this]
    simp [toNatLimbsList, List.getD_eq_getElem?_getD, hy]
  rw [hY1] at hY
  have hinv' : (y[0].toNat * dinv.toNat) % 2 ^ 64 = 1 := by
    have := congrArg UInt64.toNat hinv; rw [UInt64.toNat_mul] at this; exact this
  have hq : (u * dinv).toNat * y[0].toNat % 2 ^ 64 = u.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod, Nat.mul_comm dinv.toNat,
      hinv', Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (UInt64.toNat_lt _)]
  have hdm := Nat.div_add_mod ((u * dinv).toNat * y[0].toNat) (2 ^ 64)
  rw [hq] at hdm
  generalize (u * dinv).toNat * y[0].toNat / 2 ^ 64 = H at hdm
  refine ⟨(u * dinv).toNat * toNatLimbsList (y.toList.drop 1) + H, ?_⟩
  rw [hY]
  zify at hdm
  push_cast
  linear_combination -hdm


/-- The loop invariant: `β^m ∣ X − R − y Q` and `β^i ∣ R`; at the end `β^m ∣ X − y Q`. -/
theorem jebMulti_spec (y : Array UInt64) (dinv : UInt64) (hy : 0 < y.size)
    (hinv : y[0] * dinv = 1) (m : Nat) (X : ℤ) (R : Array UInt64) (i : Nat)
    (acc : Array UInt64) (hR : R.size = m) (hacc : acc.size = i) (hi : i ≤ m)
    (H2 : ((2 : ℤ) ^ (64 * m)) ∣ X - toNatLimbsList R.toList
      - toNatLimbsList y.toList * toNatLimbsList acc.toList)
    (H3 : ((2 : ℤ) ^ (64 * i)) ∣ (toNatLimbsList R.toList : ℤ)) :
    (jebMulti y dinv R i acc).size = m ∧
      ((2 : ℤ) ^ (64 * m)) ∣ X - toNatLimbsList y.toList
        * toNatLimbsList (jebMulti y dinv R i acc).toList := by
  induction h : m - i generalizing R i acc with
  | zero =>
    have him : i = m := by omega
    rw [jebMulti]; simp only [show ¬ i < R.size by omega, ↓reduceDIte]
    refine ⟨by omega, ?_⟩
    have hV0 : (toNatLimbsList R.toList : ℤ) = 0 := by
      have hlt := toNatLimbsList_lt_pow R.toList
      rw [Array.length_toList, hR] at hlt
      rw [him] at H3
      obtain ⟨c, hc⟩ := H3
      have hc0 : c = 0 := by
        rcases lt_trichotomy c 0 with h' | h' | h'
        · have : (toNatLimbsList R.toList : ℤ) < 0 := by
            rw [hc]; exact mul_neg_of_pos_of_neg (by positivity) h'
          omega
        · exact h'
        · have : (2 : ℤ) ^ (64 * m) ≤ toNatLimbsList R.toList := by
            rw [hc]; exact le_mul_of_one_le_right (by positivity) h'
          have : ((toNatLimbsList R.toList : ℕ) : ℤ) < ((2 ^ (64 * m) : ℕ) : ℤ) := by
            exact_mod_cast hlt
          push_cast at this
          omega
      rw [hc, hc0, mul_zero]
    rw [hV0, sub_zero] at H2
    exact H2
  | succ k ih =>
    have hlt : i < R.size := by omega
    rw [jebMulti]; simp only [hlt, ↓reduceDIte]
    have hrow := jebRow_spec y dinv R i hlt
    have hsz := jebRow_size y dinv R i hlt
    have hq := jebRow_q y dinv R i hlt
    set R' := (jebRow y dinv R i hlt).1
    set q := (jebRow y dinv R i hlt).2
    rw [hR] at hrow
    apply ih R' (i + 1) (acc.push q) (by rw [hsz, hR]) (by simp [hacc]) (by omega) ?_ ?_ (by omega)
    · -- H2 for the next state
      rw [Array.toList_push, toNatLimbsList_append_singleton, Array.length_toList, hacc]
      have : X - (toNatLimbsList R'.toList : ℤ)
          - (toNatLimbsList y.toList : ℤ)
            * ((q.toNat * 2 ^ (64 * i) + toNatLimbsList acc.toList : ℕ) : ℤ)
          = (X - toNatLimbsList R.toList - toNatLimbsList y.toList * toNatLimbsList acc.toList)
            + ((toNatLimbsList R.toList : ℤ) - toNatLimbsList R'.toList
              - q.toNat * toNatLimbsList y.toList * 2 ^ (64 * i)) := by push_cast; ring
      rw [this]; exact dvd_add H2 hrow
    · -- H3: the low `i + 1` limbs vanish
      have hd := digit_dvd R i hlt H3
      have hqy := qy_mod y dinv R[i] hy hinv
      rw [← hq] at hqy
      have hpi : ((2 : ℤ) ^ (64 * (i + 1))) ∣ (2 : ℤ) ^ (64 * m) :=
        pow_dvd_pow 2 (by omega)
      have h1 := dvd_trans hpi hrow
      have h2 : ((2 : ℤ) ^ (64 * (i + 1))) ∣ (2 : ℤ) ^ (64 * i)
          * ((q.toNat * toNatLimbsList y.toList : ℤ) - R[i].toNat) := by
        rw [show 64 * (i + 1) = 64 * i + 64 by ring, pow_add]
        exact mul_dvd_mul_left _ hqy
      have : (toNatLimbsList R'.toList : ℤ)
          = ((toNatLimbsList R.toList : ℤ) - R[i].toNat * 2 ^ (64 * i))
            - ((toNatLimbsList R.toList : ℤ) - toNatLimbsList R'.toList
              - q.toNat * toNatLimbsList y.toList * 2 ^ (64 * i))
            - (2 : ℤ) ^ (64 * i) * ((q.toNat * toNatLimbsList y.toList : ℤ) - R[i].toNat) := by
        ring
      rw [this]
      exact dvd_sub (dvd_sub hd h1) h2


local macro "sl(" a:term ", " lo:term ", " len:term ")" : term =>
  `(toNatLimbsList (List.take $len (List.drop $lo (Array.toList $a))))

/-- `jeb2Pass.go` leaves the limbs below `loA + k` alone. -/
theorem jeb2Pass.go_take (b : Array UInt64) (n : Nat) (q₀ q₁ : UInt64)
    (a : Array UInt64) (loA k : Nat) (c₀ c₁ bw : UInt64)
    (hA : loA + n + 2 ≤ a.size) (hB : n ≤ b.size) (m : Nat) (hm : m ≤ loA + k) (hk : k ≤ n) :
    (jeb2Pass.go b n q₀ q₁ a loA k c₀ c₁ bw hA hB).1.toList.take m = a.toList.take m := by
  induction h_sub : n - k generalizing a k c₀ c₁ bw with
  | zero =>
    rw [jeb2Pass.go]; simp only [show ¬ k < n by omega, ↓reduceDIte]
    rw [Array.toList_set, Array.toList_set, List.take_set_of_le (by omega),
      List.take_set_of_le (by omega)]
  | succ p ih =>
    rw [jeb2Pass.go]; simp only [show k < n by omega, ↓reduceDIte]
    rw [ih _ _ _ _ _ _ (by omega) (by omega) (by omega), Array.toList_set,
      List.take_set_of_le (by omega)]

/-- `jeb2Pass.go` leaves the limbs above its window alone. -/
theorem jeb2Pass.go_drop (b : Array UInt64) (n : Nat) (q₀ q₁ : UInt64)
    (a : Array UInt64) (loA k : Nat) (c₀ c₁ bw : UInt64)
    (hA : loA + n + 2 ≤ a.size) (hB : n ≤ b.size) :
    (jeb2Pass.go b n q₀ q₁ a loA k c₀ c₁ bw hA hB).1.toList.drop (loA + n + 2)
      = a.toList.drop (loA + n + 2) := by
  induction h_sub : n - k generalizing a k c₀ c₁ bw with
  | zero =>
    rw [jeb2Pass.go]; simp only [show ¬ k < n by omega, ↓reduceDIte]
    rw [Array.toList_set, Array.toList_set, List.drop_set, List.drop_set]
    simp
  | succ p ih =>
    rw [jeb2Pass.go]; simp only [show k < n by omega, ↓reduceDIte]
    rw [ih _ _ _ _ _ _ (by omega), Array.toList_set, List.drop_set]
    simp; omega


/-- A slice is its first limb plus `β` times the rest. -/
theorem slice_cons' (A : Array UInt64) (i m : Nat) (hi : i < A.size) :
    sl(A, i, m + 1) = A[i].toNat + sl(A, i + 1, m) * 2 ^ 64 := by
  have h_lt_list : i < A.toList.length := hi
  rw [List.drop_eq_getElem_cons h_lt_list, List.take_succ_cons, toNatLimbsList_cons]
  rw [show A.toList[i] = A[i] from (Array.getElem_toList hi).symm]
  ring

/-- A borrow limb `≤ 1` as a `Bool`. -/
theorem bne_zero_toNat (u : UInt64) (h : u.toNat ≤ 1) : (u != 0).toNat = u.toNat := by
  have h0 : (0 : UInt64).toNat = 0 := rfl
  by_cases hu : u = 0
  · subst hu; rfl
  · have : u.toNat ≠ 0 := fun h' => hu (UInt64.toNat_inj.mp (h'.trans h0.symm))
    have hb : (u != 0) = true := by simpa using hu
    rw [hb]; simp only [Bool.toNat_true]; omega

/-- The invariant of the two-row pass: the window (with its two top limbs) plus the borrow out
equals the new window plus `(q₀ + q₁ β) · b` and the incoming carry `c₀ + c₁ β + bw`. -/
theorem jeb2Pass.go_correct (b : Array UInt64) (n : Nat) (q₀ q₁ : UInt64) :
    ∀ (p : ℕ) (a : Array UInt64) (loA k : Nat) (c₀ c₁ bw : UInt64)
      (hA : loA + n + 2 ≤ a.size) (hB : n ≤ b.size), n - k = p → k ≤ n → bw.toNat ≤ 1 →
      sl(a, loA + k, p + 2) + (jeb2Pass.go b n q₀ q₁ a loA k c₀ c₁ bw hA hB).2.toNat
          * 2 ^ (64 * (p + 2))
        = sl((jeb2Pass.go b n q₀ q₁ a loA k c₀ c₁ bw hA hB).1, loA + k, p + 2)
          + (q₀.toNat + q₁.toNat * 2 ^ 64) * sl(b, k, p)
          + (c₀.toNat + c₁.toNat * 2 ^ 64 + bw.toNat) := by
  intro p
  induction p with
  | zero =>
    intro a loA k c₀ c₁ bw hA hB hp hk hbw
    have hkn : k = n := by omega
    subst hkn
    have h0 : loA + k < a.size := by omega
    have h1 : loA + k + 1 < a.size := by omega
    have s0 := subBorrowLimb_spec (a[loA + k]'h0) c₀ bw hbw
    have s1 := subBorrowLimb_spec (a[loA + k + 1]'h1) c₁
      (subBorrowLimb (a[loA + k]'h0) c₀ bw).2 s0.2
    rw [jeb2Pass.go]; simp only [show ¬ k < k by omega, ↓reduceDIte]
    rw [bne_zero_toNat _ s1.2]
    set t₀ := subBorrowLimb (a[loA + k]'h0) c₀ bw
    set t₁ := subBorrowLimb (a[loA + k + 1]'h1) c₁ t₀.2
    set a2 := (a.set (loA + k) t₀.1).set (loA + k + 1) t₁.1 (by rw [Array.size_set]; omega)
    have ha2s : a2.size = a.size := by simp [a2]
    rw [slice_cons' a (loA + k) 1 h0, slice_cons' a (loA + k + 1) 0 h1,
      slice_cons' a2 (loA + k) 1 (by omega), slice_cons' a2 (loA + k + 1) 0 (by omega)]
    have g0 : a2[loA + k]'(by omega) = t₀.1 := by
      simp [a2, Array.getElem_set]
    have g1 : a2[loA + k + 1]'(by omega) = t₁.1 := by simp [a2]
    rw [g0, g1]
    have hnil : toNatLimbsList ([] : List UInt64) = 0 := rfl
    simp only [List.take_zero, hnil]
    have e0 := s0.1
    have e1 := s1.1
    linear_combination -e0 - (2 ^ 64) * e1
  | succ p ih =>
    intro a loA k c₀ c₁ bw hA hB hp hk hbw
    have h_lt : k < n := by omega
    have h_iA : loA + k < a.size := by omega
    have h_iB : k < b.size := by omega
    set m₁ := UInt64.mulWithCarry b[k] q₀ c₀ with hm₁
    set m₂ := UInt64.mulAddWithCarry b[k] q₁ m₁.1 c₁ with hm₂
    set s := subBorrowLimb a[loA + k] m₁.2 bw with hs
    set a' := a.set (loA + k) s.1 with ha'
    have hA' : loA + n + 2 ≤ a'.size := by rw [ha', Array.size_set]; exact hA
    have h_eq : jeb2Pass.go b n q₀ q₁ a loA k c₀ c₁ bw hA hB
        = jeb2Pass.go b n q₀ q₁ a' loA (k + 1) m₂.2 m₂.1 s.2 hA' hB := by
      conv_lhs => rw [jeb2Pass.go]
      simp only [h_lt, ↓reduceDIte]
      rfl
    have hs_spec := subBorrowLimb_spec a[loA + k] m₁.2 bw hbw
    rw [← hs] at hs_spec
    have h_ih := ih a' loA (k + 1) m₂.2 m₂.1 s.2 hA' hB (by omega) (by omega) hs_spec.2
    have h_mc1 := UInt64.mulWithCarry_eq b[k] q₀ c₀
    rw [← hm₁] at h_mc1
    have h_mc2 := UInt64.mulAddWithCarry_eq b[k] q₁ m₁.1 c₁
    rw [← hm₂] at h_mc2
    set res := jeb2Pass.go b n q₀ q₁ a' loA (k + 1) m₂.2 m₂.1 s.2 hA' hB
    have h_res_size : res.1.size = a.size := by
      rw [jeb2Pass.go_size, ha', Array.size_set]
    have h_res_i : res.1[loA + k]'(by rw [h_res_size]; exact h_iA) = s.1 := by
      have ht := jeb2Pass.go_take b n q₀ q₁ a' loA (k + 1) m₂.2 m₂.1 s.2 hA' hB (loA + k + 1)
        (by omega) (by omega)
      have h1 := congrArg (fun l => l[loA + k]?) ht
      simp only [List.getElem?_take, show loA + k < loA + k + 1 by omega, ↓reduceIte,
        Array.getElem?_toList] at h1
      rw [Array.getElem?_eq_getElem (by rw [h_res_size]; omega),
        Array.getElem?_eq_getElem (by rw [ha', Array.size_set]; omega)] at h1
      simp only [Option.some.injEq] at h1
      rw [h1]; simp [ha']
    have h_drop_eq : a'.toList.drop (loA + (k + 1)) = a.toList.drop (loA + (k + 1)) := by
      rw [ha', Array.toList_set, List.drop_set]; simp
    rw [show loA + (k + 1) = loA + k + 1 by ring] at h_drop_eq h_ih
    rw [h_drop_eq] at h_ih
    rw [h_eq, show p + 1 + 2 = (p + 2) + 1 by ring,
      slice_cons' res.1 (loA + k) (p + 2) (by rw [h_res_size]; exact h_iA), h_res_i,
      slice_cons' a (loA + k) (p + 2) h_iA, slice_cons' b k p h_iB,
      show 64 * (p + 2 + 1) = 64 * (p + 2) + 64 by ring, pow_add]
    have e := hs_spec.1
    linear_combination (2 ^ 64) * h_ih + h_mc1 + (2 ^ 64) * h_mc2 - e


/-- `(q₀ + q₁ β) · y ≡ R[i] + R[i+1] β (mod β²)`. -/
theorem jeb2Digits_mod (y : Array UInt64) (dinv r0 r1 : UInt64) (hy : 2 ≤ y.size)
    (hinv : y[0] * dinv = 1) :
    ((2 : ℤ) ^ 128) ∣
      (((jeb2Digits r0 r1 y[0] y[1] dinv).1.toNat
          + (jeb2Digits r0 r1 y[0] y[1] dinv).2.toNat * 2 ^ 64 : ℕ) : ℤ)
        * toNatLimbsList y.toList - r0.toNat - r1.toNat * 2 ^ 64 := by
  unfold jeb2Digits
  dsimp only
  set q₀ := r0 * dinv with hq₀
  set H := (UInt64.wideMul q₀ y[0]).1
  set L := q₀ * y[1]
  set D := r1 - H - L
  set q₁ := D * dinv
  -- the divisor's low two limbs
  have hY := val_split3 y.toList 0 2 (by simp; omega)
  have hY2 : toNatLimbsList ((y.toList.drop 0).take 2) = y[0].toNat + y[1].toNat * 2 ^ 64 := by
    rw [List.drop_zero]
    have e : y.toList.take 2 = [y[0], y[1]] := by
      apply List.ext_getElem (by simp; omega)
      intro j h1 h2
      simp at h2
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp
    rw [e]; simp [toNatLimbsList]; ring
  rw [hY2] at hY
  simp only [List.take_zero, Nat.mul_zero, pow_zero, Nat.one_mul, Nat.zero_add] at hY
  have hnil : toNatLimbsList ([] : List UInt64) = 0 := rfl
  rw [hnil, Nat.zero_add] at hY
  -- `dinv` inverts `y₀`
  have hinv' : (y[0].toNat * dinv.toNat) % 2 ^ 64 = 1 := by
    have := congrArg UInt64.toNat hinv; rw [UInt64.toNat_mul] at this; exact this
  have hmulinv : ∀ u : UInt64, (u * dinv).toNat * y[0].toNat % 2 ^ 64 = u.toNat := by
    intro u
    rw [UInt64.toNat_mul, Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod, Nat.mul_comm dinv.toNat,
      hinv', Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (UInt64.toNat_lt _)]
  -- q₀ y₀ = H β + r0
  have hw := UInt64.toNat_wideMul q₀ y[0]
  have hlo : (UInt64.wideMul q₀ y[0]).2.toNat = r0.toNat := by
    have h1 := hmulinv r0
    rw [← hq₀] at h1
    rw [← h1]
    have := (UInt64.wideMul q₀ y[0]).2.toNat_lt
    omega
  rw [hlo] at hw
  -- q₁ y₀ ≡ D, L ≡ q₀ y₁, D + H + L ≡ r1
  have hq1 := hmulinv D
  have hdm1 := Nat.div_add_mod (q₁.toNat * y[0].toNat) (2 ^ 64)
  rw [hq1] at hdm1
  have hL : L.toNat = q₀.toNat * y[1].toNat % 2 ^ 64 := UInt64.toNat_mul _ _
  have hdmL := Nat.div_add_mod (q₀.toNat * y[1].toNat) (2 ^ 64)
  rw [← hL] at hdmL
  obtain ⟨e1, he1⟩ := uint64_sub_add (r1 - H) L
  obtain ⟨e2, he2⟩ := uint64_sub_add r1 H
  generalize q₁.toNat * y[0].toNat / 2 ^ 64 = A at hdm1
  generalize q₀.toNat * y[1].toNat / 2 ^ 64 = B at hdmL
  rw [hY]
  refine ⟨(q₁.toNat * y[1].toNat : ℤ) + (A : ℤ) + B + e1 + e2 - 0
      + ((q₀.toNat + q₁.toNat * 2 ^ 64 : ℕ) : ℤ) * toNatLimbsList (y.toList.drop 2)
      - 0, ?_⟩
  zify at hw hdm1 hdmL he1 he2
  push_cast
  linear_combination -hw - (2 : ℤ) ^ 64 * hdm1 - (2 : ℤ) ^ 64 * hdmL + (2 : ℤ) ^ 64 * he1
    + (2 : ℤ) ^ 64 * he2


/-- Regime A for a window of `w` limbs. -/
theorem jebFixA_specW (R : Array UInt64) (r : Array UInt64 × Bool) (i w q Y : Nat)
    (hrs : r.1.size = R.size) (hin : i + w ≤ R.size)
    (hpre : r.1.toList.take i = R.toList.take i)
    (hsuf : r.1.toList.drop (i + w) = R.toList.drop (i + w))
    (hmid : toNatLimbsList ((R.toList.drop i).take w) + r.2.toNat * 2 ^ (64 * w)
      = toNatLimbsList ((r.1.toList.drop i).take w) + q * Y) :
    ((2 : ℤ) ^ (64 * R.size)) ∣ (toNatLimbsList R.toList : ℤ)
      - toNatLimbsList (jebFixA r (i + w)).toList - q * Y * 2 ^ (64 * i) := by
  set m := R.size with hm
  have splitR := val_split3 R.toList i w (by simp; omega)
  have splitr := val_split3 r.1.toList i w (by simp [hrs]; omega)
  rw [hpre, hsuf] at splitr
  have hpow : (2 : ℤ) ^ (64 * m)
      = 2 ^ (64 * i) * 2 ^ (64 * w) * 2 ^ (64 * (m - (i + w))) := by
    rw [← pow_add, ← pow_add, show 64 * i + 64 * w + 64 * (m - (i + w)) = 64 * m by
      omega]
  have hpow2 : (2 : ℤ) ^ (64 * (i + w)) = 2 ^ (64 * i) * 2 ^ (64 * w) := by ring
  unfold jebFixA
  split_ifs with hb
  · obtain ⟨hb1, hlt⟩ := hb
    have hsl := subLimb_toNat r.1 (i + w) r.1.size 1 (Nat.le_of_lt hlt) le_rfl hlt
    have hspre := subLimb_toList_take r.1 (i + w) r.1.size 1 (Nat.le_of_lt hlt) le_rfl
    have hss := subLimb_size r.1 (i + w) r.1.size 1 (Nat.le_of_lt hlt) le_rfl
    set s := subLimb r.1 (i + w) r.1.size 1 (Nat.le_of_lt hlt) le_rfl
    rw [hrs] at hss hsl
    have splits := val_split3 s.1.toList i w (by simp [hss]; omega)
    have hsP : s.1.toList.take i = R.toList.take i := by
      have h1 := congrArg (List.take i) hspre
      rw [List.take_take, List.take_take, Nat.min_eq_left (by omega : i ≤ i + w)] at h1
      rw [h1, hpre]
    have hsW : (s.1.toList.drop i).take w = (r.1.toList.drop i).take w := by
      have e : ∀ l : List UInt64, (l.drop i).take w = (l.take (i + w)).drop i := by
        intro l; rw [List.drop_take, show i + w - i = w by omega]
      rw [e, e, hspre]
    rw [hsP, hsW] at splits
    have hdS : (s.1.toList.drop (i + w)).take (m - (i + w))
        = s.1.toList.drop (i + w) := by
      exact List.take_of_length_le (by simp [hss])
    have hdS' : (r.1.toList.drop (i + w)).take (m - (i + w))
        = R.toList.drop (i + w) := by
      rw [hsuf]; exact List.take_of_length_le (by simp; omega)
    simp only [] at hsl
    rw [hdS, hdS'] at hsl
    rw [hb1] at hmid
    simp only [Bool.toNat_true, Nat.one_mul, UInt64.toNat_one] at hmid hsl
    rw [splitR, splits]
    refine ⟨-(s.2.toNat : ℤ), ?_⟩
    rw [hpow]
    push_cast
    rw [hpow2]
    zify at hmid hsl
    linear_combination (2 : ℤ) ^ (64 * i) * hmid + (2 : ℤ) ^ (64 * i) * 2 ^ (64 * w) * hsl
  · rw [splitR, splitr]
    by_cases hb2 : r.2 = true
    · have hmn : i + w = m := by
        have : ¬ i + w < r.1.size := fun h => hb ⟨hb2, h⟩
        rw [hrs] at this; omega
      have hS : R.toList.drop (i + w) = [] := List.drop_of_length_le (by simp; omega)
      rw [hS]
      rw [hb2] at hmid
      simp only [Bool.toNat_true, Nat.one_mul] at hmid
      refine ⟨-1, ?_⟩
      rw [show 64 * m = 64 * i + 64 * w by omega, pow_add]
      zify at hmid
      have h0 : toNatLimbsList ([] : List UInt64) = 0 := rfl
      rw [h0]
      push_cast
      linear_combination (2 : ℤ) ^ (64 * i) * hmid
    · have hb3 : r.2 = false := by simpa using hb2
      rw [hb3] at hmid
      simp only [Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at hmid
      refine ⟨0, ?_⟩
      zify at hmid
      push_cast
      linear_combination (2 : ℤ) ^ (64 * i) * hmid

/-- A double row removes `(q₀ + q₁ β) · y · β^i` modulo `β^m`. -/
theorem jeb2Row_spec (y : Array UInt64) (dinv : UInt64) (R : Array UInt64) (i : Nat)
    (h : 2 ≤ y.size ∧ i + y.size + 2 ≤ R.size) :
    ((2 : ℤ) ^ (64 * R.size)) ∣ (toNatLimbsList R.toList : ℤ)
      - toNatLimbsList (jeb2Row y dinv R i h).1.toList
      - (((jeb2Row y dinv R i h).2.1.toNat + (jeb2Row y dinv R i h).2.2.toNat * 2 ^ 64 : ℕ) : ℤ)
        * toNatLimbsList y.toList * 2 ^ (64 * i) := by
  unfold jeb2Row
  dsimp only
  set qs := jeb2Digits (R[i]'(by omega)) (R[i + 1]'(by omega)) (y[0]'(by omega))
    (y[1]'(by omega)) dinv
  have hc := jeb2Pass.go_correct y y.size qs.1 qs.2 y.size R i 0 0 0 0 h.2 (Nat.le_refl _)
    (by simp) (Nat.zero_le _) (by simp)
  have z : (0 : UInt64).toNat = 0 := rfl
  have hyl : y.toList.take y.size = y.toList := List.take_of_length_le (by simp)
  simp only [add_zero, List.drop_zero, hyl, z, zero_mul] at hc
  have hpre := jeb2Pass.go_take y y.size qs.1 qs.2 R i 0 0 0 0 h.2 (Nat.le_refl _) i
    (by omega) (Nat.zero_le _)
  have hsuf0 := jeb2Pass.go_drop y y.size qs.1 qs.2 R i 0 0 0 0 h.2 (Nat.le_refl _)
  have hsuf : (jeb2Pass.go y y.size qs.1 qs.2 R i 0 0 0 0 h.2 (Nat.le_refl _)).1.toList.drop
      (i + (y.size + 2)) = R.toList.drop (i + (y.size + 2)) := by
    rw [← Nat.add_assoc]; exact hsuf0
  have hsz := jeb2Pass.go_size y y.size qs.1 qs.2 R i 0 0 0 0 h.2 (Nat.le_refl _)
  generalize jeb2Pass.go y y.size qs.1 qs.2 R i 0 0 0 0 h.2 (Nat.le_refl _) = r
    at hc hpre hsuf hsz ⊢
  generalize qs.1.toNat + qs.2.toNat * 2 ^ 64 = Q at hc ⊢
  exact jebFixA_specW R r i (y.size + 2) Q _ hsz (by omega) hpre hsuf hc


/-- If `β^i ∣ V`, then `V ≡ (R[i] + R[i+1] β) β^i (mod β^(i+2))`. -/
theorem digit2_dvd (R : Array UInt64) (i : Nat) (hi : i + 1 < R.size)
    (H : ((2 : ℤ) ^ (64 * i)) ∣ (toNatLimbsList R.toList : ℤ)) :
    ((2 : ℤ) ^ (64 * (i + 2))) ∣ (toNatLimbsList R.toList : ℤ)
      - ((R[i].toNat + R[i + 1].toNat * 2 ^ 64 : ℕ) : ℤ) * 2 ^ (64 * i) := by
  have hsplit := toNatLimbsList_take_drop R.toList (i + 2) (by simp; omega)
  have hstep1 := toNatLimbsList_take_add_one_getD R.toList i
  have hstep2 := toNatLimbsList_take_add_one_getD R.toList (i + 1)
  have hg1 : R.toList.getD i 0 = R[i] := by
    simp [List.getD_eq_getElem?_getD, show i < R.size by omega]
  have hg2 : R.toList.getD (i + 1) 0 = R[i + 1] := by simp [List.getD_eq_getElem?_getD, hi]
  rw [hg1] at hstep1
  rw [hg2] at hstep2
  have htake : toNatLimbsList (R.toList.take i) = toNatLimbsList R.toList % 2 ^ (64 * i) :=
    toNatLimbsList_take _ _
  have h0 : toNatLimbsList R.toList % 2 ^ (64 * i) = 0 := by
    exact_mod_cast (Int.emod_eq_zero_of_dvd H : _)
  rw [h0] at htake
  refine ⟨toNatLimbsList (R.toList.drop (i + 2)), ?_⟩
  rw [hsplit, show i + 2 = i + 1 + 1 by ring, hstep2, hstep1, htake]
  push_cast; ring

/-- `x * y` on `UInt64` up to a multiple of `2^64`. -/
theorem uint64_mul_cong (x y : UInt64) :
    ∃ k : ℤ, ((x * y).toNat : ℤ) = ((x.toNat * y.toNat : ℕ) : ℤ) + k * 2 ^ 64 := by
  rw [UInt64.toNat_mul]
  refine ⟨-((x.toNat * y.toNat / 2 ^ 64 : ℕ) : ℤ), ?_⟩
  have := Nat.mod_add_div (x.toNat * y.toNat) (2 ^ 64)
  generalize x.toNat * y.toNat = P at *
  push_cast
  omega

/-- `x + y` on `UInt64` up to a multiple of `2^64`. -/
theorem uint64_add_cong (x y : UInt64) :
    ∃ k : ℤ, ((x + y).toNat : ℤ) = x.toNat + y.toNat + k * 2 ^ 64 := by
  rw [UInt64.toNat_add]
  refine ⟨-((x.toNat + y.toNat) / 2 ^ 64 : ℕ), ?_⟩
  have := Nat.mod_add_div (x.toNat + y.toNat) (2 ^ 64)
  push_cast
  omega

/-- A list of length at least two is its prefix and its top two limbs. -/
theorem toList_top2 (l : List UInt64) (h : 2 ≤ l.length) :
    toNatLimbsList l = toNatLimbsList (l.take (l.length - 2))
      + (l.getD (l.length - 2) 0).toNat * 2 ^ (64 * (l.length - 2))
      + (l.getD (l.length - 1) 0).toNat * 2 ^ (64 * (l.length - 2)) * 2 ^ 64 := by
  have e1 := toNatLimbsList_take_add_one_getD l (l.length - 2)
  have e2 := toNatLimbsList_take_add_one_getD l (l.length - 2 + 1)
  rw [show l.length - 2 + 1 + 1 = l.length by omega, List.take_length, e1,
    show l.length - 2 + 1 = l.length - 1 by omega] at e2
  rw [e2, show 64 * (l.length - 1) = 64 * (l.length - 2) + 64 by omega, pow_add]
  ring

/-- The top fix subtracts `(q₀ + q₁ β)(y₀ + y₁ β) β^(M−2)` modulo `β^M`, keeping the prefix. -/
theorem jebFixB2_spec (a : Array UInt64) (q₀ q₁ y₀ y₁ : UInt64) (h : 2 ≤ a.size) :
    (jebFixB2 a q₀ q₁ y₀ y₁).toList.take (a.size - 2) = a.toList.take (a.size - 2) ∧
    ∃ e : ℤ, (toNatLimbsList (jebFixB2 a q₀ q₁ y₀ y₁).toList : ℤ)
      = toNatLimbsList a.toList
        - ((q₀.toNat + q₁.toNat * 2 ^ 64 : ℕ) : ℤ) * ((y₀.toNat + y₁.toNat * 2 ^ 64 : ℕ) : ℤ)
          * 2 ^ (64 * (a.size - 2))
        + e * 2 ^ (64 * (a.size - 2)) * 2 ^ 128 := by
  set p := UInt64.wideMul q₀ y₀ with hp
  set s := subBorrowLimb (a.getD (a.size - 2) 0) p.2 0 with hs
  set t := subBorrowLimb (a.getD (a.size - 1) 0) (p.1 + q₁ * y₀ + q₀ * y₁) s.2 with ht
  have hf : jebFixB2 a q₀ q₁ y₀ y₁
      = (a.setIfInBounds (a.size - 2) s.1).setIfInBounds (a.size - 1) t.1 := rfl
  have hl : (jebFixB2 a q₀ q₁ y₀ y₁).toList.length = a.size := by simp [jebFixB2_size]
  have htake : (jebFixB2 a q₀ q₁ y₀ y₁).toList.take (a.size - 2) = a.toList.take (a.size - 2) := by
    rw [hf]
    apply List.ext_getElem (by simp)
    intro j h1 h2
    simp only [List.getElem_take, Array.getElem_toList]
    simp at h1
    rw [Array.getElem_setIfInBounds_ne, Array.getElem_setIfInBounds_ne]
    all_goals (try simp only [Array.size_setIfInBounds]); omega
  refine ⟨htake, ?_⟩
  have g0 : (jebFixB2 a q₀ q₁ y₀ y₁).toList.getD (a.size - 2) 0 = s.1 := by
    rw [hf]
    simp [List.getD_eq_getElem?_getD, show a.size - 2 < a.size by omega,
      show a.size - 1 ≠ a.size - 2 by omega]
  have g1 : (jebFixB2 a q₀ q₁ y₀ y₁).toList.getD (a.size - 1) 0 = t.1 := by
    rw [hf]
    simp [List.getD_eq_getElem?_getD, show a.size - 1 < a.size by omega]
  have vf := toList_top2 (jebFixB2 a q₀ q₁ y₀ y₁).toList (by omega)
  rw [hl, htake, g0, g1] at vf
  have va := toList_top2 a.toList (by simp; omega)
  simp only [Array.length_toList] at va
  have ga0 : a.toList.getD (a.size - 2) 0 = a.getD (a.size - 2) 0 := by
    simp [List.getD_eq_getElem?_getD, Array.getD, show 0 < a.size by omega]
  have ga1 : a.toList.getD (a.size - 1) 0 = a.getD (a.size - 1) 0 := by
    simp [List.getD_eq_getElem?_getD, Array.getD, show 0 < a.size by omega]
  rw [ga0, ga1] at va
  obtain ⟨sp, sb⟩ := subBorrowLimb_spec (a.getD (a.size - 2) 0) p.2 0 (by simp)
  obtain ⟨tp, -⟩ := subBorrowLimb_spec (a.getD (a.size - 1) 0) (p.1 + q₁ * y₀ + q₀ * y₁) s.2 sb
  rw [← hs] at sp sb
  rw [← ht] at tp
  have hw := UInt64.toNat_wideMul q₀ y₀
  rw [← hp] at hw
  obtain ⟨k1, hk1⟩ := uint64_mul_cong q₁ y₀
  obtain ⟨k2, hk2⟩ := uint64_mul_cong q₀ y₁
  obtain ⟨k3, hk3⟩ := uint64_add_cong p.1 (q₁ * y₀)
  obtain ⟨k4, hk4⟩ := uint64_add_cong (p.1 + q₁ * y₀) (q₀ * y₁)
  refine ⟨t.2.toNat - k4 - k3 - k1 - k2 + q₁.toNat * y₁.toNat, ?_⟩
  zify at vf va sp tp hw
  push_cast at hk1 hk2
  rw [vf, va]
  have z : ((0 : UInt64).toNat : ℤ) = 0 := rfl
  rw [z] at sp
  push_cast
  generalize (2 : ℤ) ^ (64 * (a.size - 2)) = B at *
  linear_combination B * sp + B * 2 ^ 64 * tp - B * 2 ^ 64 * hk4 - B * 2 ^ 64 * hk3
    - B * 2 ^ 64 * hk1 - B * 2 ^ 64 * hk2 - B * hw

/-- `getD` on an array and on its list agree. -/
theorem array_toList_getD (a : Array UInt64) (j : Nat) : a.toList.getD j 0 = a.getD j 0 := by
  by_cases h : j < a.size
  · simp [List.getD_eq_getElem?_getD, Array.getD, h]
  · simp [List.getD_eq_getElem?_getD, Array.getD, h]

/-- A truncated double row removes `(q₀ + q₁ β) · y · β^i` modulo `β^m`. -/
theorem jeb2RowB_spec (y : Array UInt64) (dinv : UInt64) (R : Array UInt64) (i : Nat)
    (h : 2 ≤ y.size ∧ i + 2 ≤ R.size ∧ R.size < i + y.size + 2) :
    ((2 : ℤ) ^ (64 * R.size)) ∣ (toNatLimbsList R.toList : ℤ)
      - toNatLimbsList (jeb2RowB y dinv R i h).1.toList
      - (((jeb2RowB y dinv R i h).2.1.toNat + (jeb2RowB y dinv R i h).2.2.toNat * 2 ^ 64 : ℕ) : ℤ)
        * toNatLimbsList y.toList * 2 ^ (64 * i) := by
  unfold jeb2RowB
  dsimp only
  set qs := jeb2Digits (R[i]'(by omega)) (R[i + 1]'(by omega)) (y[0]'(by omega))
    (y[1]'(by omega)) dinv
  set n := R.size - i - 2 with hn
  have hM : R.size = i + n + 2 := by omega
  have hc := jeb2Pass.go_correct y n qs.1 qs.2 n R i 0 0 0 0 (by omega) (by omega)
    (by simp) (Nat.zero_le _) (by simp)
  have z : (0 : UInt64).toNat = 0 := rfl
  simp only [add_zero, List.drop_zero, z, zero_mul] at hc
  have hpre := jeb2Pass.go_take y n qs.1 qs.2 R i 0 0 0 0 (by omega) (by omega) i
    (by omega) (Nat.zero_le _)
  have hsz := jeb2Pass.go_size y n qs.1 qs.2 R i 0 0 0 0 (by omega) (by omega)
  generalize jeb2Pass.go y n qs.1 qs.2 R i 0 0 0 0 (by omega) (by omega) = r at hc hpre hsz ⊢
  obtain ⟨-, e, hf⟩ := jebFixB2_spec r.1 qs.1 qs.2 (y.getD n 0) (y.getD (n + 1) 0) (by omega)
  rw [hf]
  -- the windows are the whole tops
  have hwR : (R.toList.drop i).take (n + 2) = R.toList.drop i :=
    List.take_of_length_le (by simp; omega)
  have hwr : (r.1.toList.drop i).take (n + 2) = r.1.toList.drop i :=
    List.take_of_length_le (by simp; omega)
  rw [hwR, hwr] at hc
  have hR := toNatLimbsList_take_drop R.toList i (by simp; omega)
  have hr := toNatLimbsList_take_drop r.1.toList i (by simp; omega)
  rw [hpre] at hr
  -- the divisor modulo `β^(n+2)`
  have hY1 := toNatLimbsList_take_add_one_getD y.toList n
  have hY2 := toNatLimbsList_take_add_one_getD y.toList (n + 1)
  rw [hY1, array_toList_getD, array_toList_getD] at hY2
  have hYm := toNatLimbsList_take y.toList (n + 1 + 1)
  have hdm := Nat.mod_add_div (toNatLimbsList y.toList) (2 ^ (64 * (n + 1 + 1)))
  rw [← hYm, hY2] at hdm
  rw [hsz, show R.size - 2 = i + n by omega, hM]
  refine ⟨-((r.2.toNat : ℤ) + e + ((qs.1.toNat + qs.2.toNat * 2 ^ 64 : ℕ) : ℤ)
    * ((toNatLimbsList y.toList / 2 ^ (64 * (n + 1 + 1)) : ℕ) : ℤ)), ?_⟩
  generalize toNatLimbsList y.toList / 2 ^ (64 * (n + 1 + 1)) = K at hdm ⊢
  generalize qs.1.toNat + qs.2.toNat * 2 ^ 64 = Q at hc ⊢
  zify at hc hR hr hdm
  rw [hR, hr]
  have p1 : (2 : ℤ) ^ (64 * (i + n + 2)) = 2 ^ (64 * i) * 2 ^ (64 * n) * 2 ^ 64 * 2 ^ 64 := by
    rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
  have p2 : (2 : ℤ) ^ (64 * (i + n)) = 2 ^ (64 * i) * 2 ^ (64 * n) := by
    rw [← pow_add]; ring_nf
  have p3 : (2 : ℤ) ^ (64 * (n + 2)) = 2 ^ (64 * n) * 2 ^ 64 * 2 ^ 64 := by
    rw [← pow_add, ← pow_add]; ring_nf
  have p4 : (2 : ℤ) ^ (64 * (n + 1 + 1)) = 2 ^ (64 * n) * 2 ^ 64 * 2 ^ 64 := by
    rw [← pow_add, ← pow_add]; ring_nf
  have p5 : (2 : ℤ) ^ (64 * (n + 1)) = 2 ^ (64 * n) * 2 ^ 64 := by
    rw [← pow_add]; ring_nf
  rw [p3] at hc
  rw [p4, p5] at hdm
  rw [p1, p2]
  push_cast at hc hdm ⊢
  generalize (2 : ℤ) ^ (64 * i) = B at *
  generalize (2 : ℤ) ^ (64 * n) = C at *
  linear_combination B * hc + B * (Q : ℤ) * hdm

/-- The invariant of `jebMulti2`, as for `jebMulti`. -/
theorem jebMulti2_spec (y : Array UInt64) (dinv : UInt64) (hy : 0 < y.size)
    (hinv : y[0] * dinv = 1) (m : Nat) (X : ℤ) (R : Array UInt64) (i : Nat)
    (acc : Array UInt64) (hR : R.size = m) (hacc : acc.size = i) (hi : i ≤ m)
    (H2 : ((2 : ℤ) ^ (64 * m)) ∣ X - toNatLimbsList R.toList
      - toNatLimbsList y.toList * toNatLimbsList acc.toList)
    (H3 : ((2 : ℤ) ^ (64 * i)) ∣ (toNatLimbsList R.toList : ℤ)) :
    (jebMulti2 y dinv R i acc).size = m ∧
      ((2 : ℤ) ^ (64 * m)) ∣ X - toNatLimbsList y.toList
        * toNatLimbsList (jebMulti2 y dinv R i acc).toList := by
  induction h : m - i using Nat.strong_induction_on generalizing R i acc with
  | _ k ih =>
  by_cases hlt : i < R.size
  · rw [jebMulti2]; simp only [hlt, ↓reduceDIte]
    split_ifs with h2 hB
    · -- a double row
      have hrow := jeb2Row_spec y dinv R i h2
      have hsz := jeb2Row_size y dinv R i h2
      set R' := (jeb2Row y dinv R i h2).1
      set q₀ := (jeb2Row y dinv R i h2).2.1
      set q₁ := (jeb2Row y dinv R i h2).2.2
      have hq : (q₀, q₁) = jeb2Digits (R[i]'(by omega)) (R[i + 1]'(by omega)) (y[0]'(by omega))
          (y[1]'(by omega)) dinv := rfl
      rw [hR] at hrow
      refine ih (m - (i + 2)) (by omega) R' (i + 2) ((acc.push q₀).push q₁) (by rw [hsz, hR])
        (by simp [hacc]) (by omega) ?_ ?_ rfl
      · have hl : ((acc.push q₀).push q₁).toList = (acc.toList ++ [q₀]) ++ [q₁] := by simp
        rw [hl, toNatLimbsList_append_singleton, toNatLimbsList_append_singleton,
          List.length_append,
          Array.length_toList, List.length_singleton, hacc]
        have e : X - (toNatLimbsList R'.toList : ℤ) - (toNatLimbsList y.toList : ℤ)
            * ((q₁.toNat * 2 ^ (64 * (i + 1)) + (q₀.toNat * 2 ^ (64 * i)
              + toNatLimbsList acc.toList) : ℕ) : ℤ)
            = (X - toNatLimbsList R.toList - toNatLimbsList y.toList * toNatLimbsList acc.toList)
              + ((toNatLimbsList R.toList : ℤ) - toNatLimbsList R'.toList
                - ((q₀.toNat + q₁.toNat * 2 ^ 64 : ℕ) : ℤ) * toNatLimbsList y.toList
                  * 2 ^ (64 * i)) := by
          push_cast; ring
        rw [e]; exact dvd_add H2 hrow
      · have hd := digit2_dvd R i (by omega) H3
        have hqy := jeb2Digits_mod y dinv (R[i]'(by omega)) (R[i + 1]'(by omega)) h2.1 hinv
        rw [← hq] at hqy
        have hpi : ((2 : ℤ) ^ (64 * (i + 2))) ∣ (2 : ℤ) ^ (64 * m) := pow_dvd_pow 2 (by omega)
        have h1 := dvd_trans hpi hrow
        have h3 : ((2 : ℤ) ^ (64 * (i + 2))) ∣ (2 : ℤ) ^ (64 * i)
            * ((((q₀.toNat + q₁.toNat * 2 ^ 64 : ℕ) : ℤ) * toNatLimbsList y.toList)
              - R[i].toNat - R[i + 1].toNat * 2 ^ 64) := by
          rw [show 64 * (i + 2) = 64 * i + 128 by ring, pow_add]
          exact mul_dvd_mul_left _ hqy
        have : (toNatLimbsList R'.toList : ℤ)
            = ((toNatLimbsList R.toList : ℤ)
                - ((R[i].toNat + R[i + 1].toNat * 2 ^ 64 : ℕ) : ℤ) * 2 ^ (64 * i))
              - ((toNatLimbsList R.toList : ℤ) - toNatLimbsList R'.toList
                - ((q₀.toNat + q₁.toNat * 2 ^ 64 : ℕ) : ℤ) * toNatLimbsList y.toList
                  * 2 ^ (64 * i))
              - (2 : ℤ) ^ (64 * i) * ((((q₀.toNat + q₁.toNat * 2 ^ 64 : ℕ) : ℤ)
                  * toNatLimbsList y.toList) - R[i].toNat - R[i + 1].toNat * 2 ^ 64) := by
          push_cast; ring
        rw [this]
        exact dvd_sub (dvd_sub hd h1) h3
    · -- a truncated double row
      have hB' : 2 ≤ y.size ∧ i + 2 ≤ R.size ∧ R.size < i + y.size + 2 :=
        ⟨hB.1, hB.2, by omega⟩
      have hrow := jeb2RowB_spec y dinv R i hB'
      have hsz := jeb2RowB_size y dinv R i hB'
      set R' := (jeb2RowB y dinv R i hB').1
      set q₀ := (jeb2RowB y dinv R i hB').2.1
      set q₁ := (jeb2RowB y dinv R i hB').2.2
      have hq : (q₀, q₁) = jeb2Digits (R[i]'(by omega)) (R[i + 1]'(by omega)) (y[0]'(by omega))
          (y[1]'(by omega)) dinv := rfl
      rw [hR] at hrow
      refine ih (m - (i + 2)) (by omega) R' (i + 2) ((acc.push q₀).push q₁) (by rw [hsz, hR])
        (by simp [hacc]) (by omega) ?_ ?_ rfl
      · have hl : ((acc.push q₀).push q₁).toList = (acc.toList ++ [q₀]) ++ [q₁] := by simp
        rw [hl, toNatLimbsList_append_singleton, toNatLimbsList_append_singleton,
          List.length_append,
          Array.length_toList, List.length_singleton, hacc]
        have e : X - (toNatLimbsList R'.toList : ℤ) - (toNatLimbsList y.toList : ℤ)
            * ((q₁.toNat * 2 ^ (64 * (i + 1)) + (q₀.toNat * 2 ^ (64 * i)
              + toNatLimbsList acc.toList) : ℕ) : ℤ)
            = (X - toNatLimbsList R.toList - toNatLimbsList y.toList * toNatLimbsList acc.toList)
              + ((toNatLimbsList R.toList : ℤ) - toNatLimbsList R'.toList
                - ((q₀.toNat + q₁.toNat * 2 ^ 64 : ℕ) : ℤ) * toNatLimbsList y.toList
                  * 2 ^ (64 * i)) := by
          push_cast; ring
        rw [e]; exact dvd_add H2 hrow
      · have hd := digit2_dvd R i (by omega) H3
        have hqy := jeb2Digits_mod y dinv (R[i]'(by omega)) (R[i + 1]'(by omega)) hB'.1 hinv
        rw [← hq] at hqy
        have hpi : ((2 : ℤ) ^ (64 * (i + 2))) ∣ (2 : ℤ) ^ (64 * m) := pow_dvd_pow 2 (by omega)
        have h1 := dvd_trans hpi hrow
        have h3 : ((2 : ℤ) ^ (64 * (i + 2))) ∣ (2 : ℤ) ^ (64 * i)
            * ((((q₀.toNat + q₁.toNat * 2 ^ 64 : ℕ) : ℤ) * toNatLimbsList y.toList)
              - R[i].toNat - R[i + 1].toNat * 2 ^ 64) := by
          rw [show 64 * (i + 2) = 64 * i + 128 by ring, pow_add]
          exact mul_dvd_mul_left _ hqy
        have : (toNatLimbsList R'.toList : ℤ)
            = ((toNatLimbsList R.toList : ℤ)
                - ((R[i].toNat + R[i + 1].toNat * 2 ^ 64 : ℕ) : ℤ) * 2 ^ (64 * i))
              - ((toNatLimbsList R.toList : ℤ) - toNatLimbsList R'.toList
                - ((q₀.toNat + q₁.toNat * 2 ^ 64 : ℕ) : ℤ) * toNatLimbsList y.toList
                  * 2 ^ (64 * i))
              - (2 : ℤ) ^ (64 * i) * ((((q₀.toNat + q₁.toNat * 2 ^ 64 : ℕ) : ℤ)
                  * toNatLimbsList y.toList) - R[i].toNat - R[i + 1].toNat * 2 ^ 64) := by
          push_cast; ring
        rw [this]
        exact dvd_sub (dvd_sub hd h1) h3
    · -- a single row
      have hrow := jebRow_spec y dinv R i hlt
      have hsz := jebRow_size y dinv R i hlt
      have hq := jebRow_q y dinv R i hlt
      set R' := (jebRow y dinv R i hlt).1
      set q := (jebRow y dinv R i hlt).2
      rw [hR] at hrow
      refine ih (m - (i + 1)) (by omega) R' (i + 1) (acc.push q) (by rw [hsz, hR])
        (by simp [hacc]) (by omega) ?_ ?_ rfl
      · rw [Array.toList_push, toNatLimbsList_append_singleton, Array.length_toList, hacc]
        have e : X - (toNatLimbsList R'.toList : ℤ)
            - (toNatLimbsList y.toList : ℤ) * ((q.toNat * 2 ^ (64 * i)
              + toNatLimbsList acc.toList : ℕ) : ℤ)
            = (X - toNatLimbsList R.toList - toNatLimbsList y.toList * toNatLimbsList acc.toList)
              + ((toNatLimbsList R.toList : ℤ) - toNatLimbsList R'.toList
                - q.toNat * toNatLimbsList y.toList * 2 ^ (64 * i)) := by push_cast; ring
        rw [e]; exact dvd_add H2 hrow
      · have hd := digit_dvd R i hlt H3
        have hqy := qy_mod y dinv R[i] hy hinv
        rw [← hq] at hqy
        have hpi : ((2 : ℤ) ^ (64 * (i + 1))) ∣ (2 : ℤ) ^ (64 * m) := pow_dvd_pow 2 (by omega)
        have h1 := dvd_trans hpi hrow
        have h3 : ((2 : ℤ) ^ (64 * (i + 1))) ∣ (2 : ℤ) ^ (64 * i)
            * ((q.toNat * toNatLimbsList y.toList : ℤ) - R[i].toNat) := by
          rw [show 64 * (i + 1) = 64 * i + 64 by ring, pow_add]
          exact mul_dvd_mul_left _ hqy
        have : (toNatLimbsList R'.toList : ℤ)
            = ((toNatLimbsList R.toList : ℤ) - R[i].toNat * 2 ^ (64 * i))
              - ((toNatLimbsList R.toList : ℤ) - toNatLimbsList R'.toList
                - q.toNat * toNatLimbsList y.toList * 2 ^ (64 * i))
              - (2 : ℤ) ^ (64 * i) * ((q.toNat * toNatLimbsList y.toList : ℤ) - R[i].toNat) := by
          ring
        rw [this]
        exact dvd_sub (dvd_sub hd h1) h3
  · -- done
    rw [jebMulti2]; simp only [hlt, ↓reduceDIte]
    have him : i = m := by omega
    refine ⟨by omega, ?_⟩
    have hV0 : (toNatLimbsList R.toList : ℤ) = 0 := by
      have hlt' := toNatLimbsList_lt_pow R.toList
      rw [Array.length_toList, hR] at hlt'
      rw [him] at H3
      obtain ⟨c, hc⟩ := H3
      have hc0 : c = 0 := by
        rcases lt_trichotomy c 0 with h' | h' | h'
        · have : (toNatLimbsList R.toList : ℤ) < 0 := by
            rw [hc]; exact mul_neg_of_pos_of_neg (by positivity) h'
          omega
        · exact h'
        · have : (2 : ℤ) ^ (64 * m) ≤ toNatLimbsList R.toList := by
            rw [hc]; exact le_mul_of_one_le_right (by positivity) h'
          have : ((toNatLimbsList R.toList : ℕ) : ℤ) < ((2 ^ (64 * m) : ℕ) : ℤ) := by
            exact_mod_cast hlt'
          push_cast at this
          omega
      rw [hc, hc0, mul_zero]
    rw [hV0, sub_zero] at H2
    exact H2

/-- **`divExactMulti` is the exact quotient** for an odd divisor `y ∣ x`: the loop gives
`y Q ≡ x (mod β^m)`; `y` is coprime to `β^m` and both `Q` and `x / y` are below `β^m`. -/
theorem toNat_divExactMulti (x y : AzNat) (hy0 : y.limbs.size ≠ 0)
    (hodd : (y.limbs.getD 0 0).toNat % 2 = 1)
    (hdx : y.toNat ∣ x.toNat) : (divExactMulti x y).toNat = x.toNat / y.toNat := by
  obtain ⟨k, hk⟩ := hdx
  have hypos : 0 < y.toNat :=
    lt_of_lt_of_le (Nat.two_pow_pos _) (toNat_pos_of_size_pos y (Nat.pos_of_ne_zero hy0))
  have hdiv : x.toNat / y.toNat = k := by rw [hk, Nat.mul_div_cancel_left _ hypos]
  rw [hdiv]
  unfold divExactMulti
  split_ifs with hs
  · -- `x` shorter than `y`: then `x < y`, so `k = 0`
    have hx := toNat_lt_pow x
    have hyl := pow_size_sub_one_le_toNat y hy0
    have : 2 ^ (64 * x.limbs.size) ≤ 2 ^ (64 * (y.limbs.size - 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hk0 : k = 0 := by
      by_contra hk0
      have : y.toNat ≤ y.toNat * k := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hk0)
      omega
    rw [hk0]; rfl
  · set n := y.limbs.size
    set m := x.limbs.size - n + 1
    have hy00 : 0 < y.limbs.size := Nat.pos_of_ne_zero hy0
    have hg : y.limbs.getD 0 0 = y.limbs[0] := by simp [Array.getD, hy00]
    have hodd0 : y.limbs[0].toNat % 2 = 1 := by rw [← hg]; exact hodd
    have hinv := limbInverse_spec y.limbs[0] hodd0
    rw [hg]
    have hR0 : (x.limbs.extract 0 m).size = m := by simp; omega
    have hX : (toNatLimbsList (x.limbs.extract 0 m).toList : ℤ)
        = ((x.toNat % 2 ^ (64 * m) : ℕ) : ℤ) := by
      rw [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero,
        toNatLimbsList_take]; rfl
    obtain ⟨hsz, hdvd⟩ := jebMulti2_spec y.limbs (limbInverse y.limbs[0]) hy00 hinv m
      (toNatLimbsList (x.limbs.extract 0 m).toList) (x.limbs.extract 0 m) 0
      (Array.emptyWithCapacity m) hR0 (by simp) (Nat.zero_le _) (by simp [toNatLimbsList])
      (by simp)
    rw [toNat_ofLimbs]
    set Q := toNatLimbsList (jebMulti2 y.limbs (limbInverse y.limbs[0]) (x.limbs.extract 0 m) 0
      (Array.emptyWithCapacity m)).toList
    have hyv : (toNatLimbsList y.limbs.toList : ℤ) = y.toNat := rfl
    rw [hX, hyv] at hdvd
    have hQ : Q < 2 ^ (64 * m) := by
      have := toNatLimbsList_lt_pow (jebMulti2 y.limbs (limbInverse y.limbs[0])
        (x.limbs.extract 0 m) 0 (Array.emptyWithCapacity m)).toList
      rwa [Array.length_toList, hsz] at this
    have hkm : k < 2 ^ (64 * m) := by
      have hx := toNat_lt_pow x
      have hyl := pow_size_sub_one_le_toNat y hy0
      have e : 2 ^ (64 * x.limbs.size) = 2 ^ (64 * m) * 2 ^ (64 * (n - 1)) := by
        rw [← Nat.pow_add]; congr 1; omega
      by_contra hc; push Not at hc
      have : 2 ^ (64 * m) * 2 ^ (64 * (n - 1)) ≤ k * y.toNat := Nat.mul_le_mul hc hyl
      rw [← e] at this
      rw [hk] at hx
      have : y.toNat * k = k * y.toNat := Nat.mul_comm _ _
      omega
    -- `β^m ∣ y (k − Q)`
    have hd2 : ((2 : ℤ) ^ (64 * m)) ∣ (y.toNat : ℤ) * ((k : ℤ) - Q) := by
      have hxm : ((2 : ℤ) ^ (64 * m)) ∣ (x.toNat : ℤ) - ((x.toNat % 2 ^ (64 * m) : ℕ) : ℤ) := by
        refine ⟨((x.toNat / 2 ^ (64 * m) : ℕ) : ℤ), ?_⟩
        have := Nat.div_add_mod x.toNat (2 ^ (64 * m))
        zify at this; push_cast; linarith
      have : (y.toNat : ℤ) * ((k : ℤ) - Q) = ((x.toNat : ℤ) - ((x.toNat % 2 ^ (64 * m) : ℕ) : ℤ))
          + (((x.toNat % 2 ^ (64 * m) : ℕ) : ℤ) - y.toNat * Q) := by
        rw [hk]; push_cast; ring
      rw [this]; exact dvd_add hxm hdvd
    have hcop : IsCoprime ((2 : ℤ) ^ (64 * m)) (y.toNat : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hyodd : y.toNat % 2 = 1 := by
        have := toNatLimbsList_take_drop y.limbs.toList 1 (by simp; omega)
        have h1 : toNatLimbsList (y.limbs.toList.take 1) = y.limbs[0].toNat := by
          have := toNatLimbsList_take_add_one_getD y.limbs.toList 0
          rw [List.take_zero] at this
          rw [this]; simp [toNatLimbsList, List.getD_eq_getElem?_getD, hy00]
        have hyv : y.toNat = toNatLimbsList y.limbs.toList := rfl
        rw [h1] at this
        rw [hyv, this]
        omega
      have : Nat.Coprime (2 ^ (64 * m)) y.toNat :=
        Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
      simpa [Int.gcd] using this
    have hd3 := hcop.dvd_of_dvd_mul_left hd2
    have h0 : (k : ℤ) - Q = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd hd3
      have hk' : (k : ℤ) < (2 : ℤ) ^ (64 * m) := by exact_mod_cast hkm
      have hQ' : (Q : ℤ) < (2 : ℤ) ^ (64 * m) := by exact_mod_cast hQ
      have hk0 : (0 : ℤ) ≤ k := by positivity
      have hQ0 : (0 : ℤ) ≤ Q := by positivity
      rw [abs_lt]; constructor <;> linarith
    omega

/-- **Correctness of `divExact`**: when `y ∣ x`, it is `x / y`. -/
theorem toNat_divExact (x y : AzNat) (h : y.toNat ∣ x.toNat) :
    (divExact x y).toNat = x.toNat / y.toNat := by
  unfold divExact
  by_cases hy : y.limbs.size = 0
  · have : y.toNat = 0 := (toNat_eq_zero_iff y).mpr hy
    simp [hy, this]
  · simp only [hy, ↓reduceIte]
    by_cases hsm : x.limbs.size < 16 ∧ y.limbs.size ≤ 2
    · simp only [eq_true hsm, ↓reduceIte]; exact toNat_div x y
    simp only [eq_false hsm, ↓reduceIte]
    have hy0 : y ≠ 0 := fun h0 => hy (by rw [h0]; rfl)
    have ht : y.trailingZeros.getD 0 = multiplicity 2 y.toNat := by
      rw [trailingZeros_eq_padicValNat y hy0]; rfl
    rw [ht]
    set t := multiplicity 2 y.toNat
    have hyn : y.toNat ≠ 0 := fun h0 => hy ((toNat_eq_zero_iff y).mp h0)
    obtain ⟨a, ha⟩ : 2 ^ t ∣ y.toNat := pow_multiplicity_dvd 2 y.toNat
    obtain ⟨b, hb⟩ := h
    have hp : 0 < 2 ^ t := Nat.two_pow_pos t
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha; exact hyn ha
    have hya : y.toNat / 2 ^ t = a := by rw [ha, Nat.mul_div_cancel_left _ hp]
    have hxa : x.toNat / 2 ^ t = a * b := by
      rw [hb, ha, Nat.mul_assoc, Nat.mul_div_cancel_left _ hp]
    have hx' : (if t = 0 then x else x >>> t).toNat = a * b := by
      rw [← hxa]; split_ifs with h0
      · rw [h0, Nat.pow_zero, Nat.div_one]
      · rw [toNat_hShiftRight, Nat.shiftRight_eq_div_pow]
    have hy' : (if t = 0 then y else y >>> t).toNat = a := by
      rw [← hya]; split_ifs with h0
      · rw [h0, Nat.pow_zero, Nat.div_one]
      · rw [toNat_hShiftRight, Nat.shiftRight_eq_div_pow]
    have hres : x.toNat / y.toNat = b := by
      rw [hb, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hyn)]
    rw [hres]
    generalize (if t = 0 then x else x >>> t) = x' at hx' ⊢
    generalize (if t = 0 then y else y >>> t) = y' at hy' ⊢
    split_ifs with hc
    · obtain ⟨-, h1, hodd⟩ := hc
      have hu : y'.toNat = (y'.limbs.getD 0 0).toNat := toNat_eq_getD_of_size_eq_one _ h1
      rw [toNat_divExactLimb _ _ hodd (by rw [← hu, hx', hy']; exact Nat.dvd_mul_right a b),
        ← hu, hx', hy', Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha0)]
    · obtain ⟨h2, hodd, -⟩ := ‹2 ≤ y'.limbs.size ∧ _ ∧ _›
      rw [toNat_divExactMulti _ _ (by omega) hodd (by rw [hx', hy']; exact Nat.dvd_mul_right a b),
        hx', hy', Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha0)]
    · rw [toNat_div, hx', hy', Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha0)]

/-- `divExact x y = x / y` when `y ∣ x`. -/
theorem divExact_eq (x y : AzNat) (h : y.toNat ∣ x.toNat) : divExact x y = x / y :=
  toNat_injective (by rw [toNat_divExact x y h, toNat_div])

end Azurite.AzNat
