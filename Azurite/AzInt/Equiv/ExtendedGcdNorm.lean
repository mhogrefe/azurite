/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzInt.ExtendedGcdNorm
public import Azurite.AzInt.Equiv.ExtendedGcd
public import Azurite.AzInt.Equiv.BalancedMod
public import Azurite.AzInt.Equiv.DivMod
public import Azurite.AzInt.Equiv.Sub
public import Azurite.AzInt.Equiv.Mul
public import Azurite.AzInt.Instances

@[expose] public section

/-!
# Correctness of `AzNat.extendedGcd`

`extendedGcd_zero_zero`, `extendedGcd_of_dvd_left`, `extendedGcd_of_dvd_right` (the special
cases), `extendedGcd_general` (`g = gcd`, Bézout, `−b' < 2x ≤ b'`, `−a' < 2y ≤ a'`) and
`extendedGcd_unique` (the bound on `x` and the Bézout identity determine the pair), so the
result is Malachite's.
-/

namespace Azurite.AzNat

/-- The case split of `extendedGcd`, in terms of `ℕ`. -/
theorem extendedGcd_eq (a b : AzNat) : extendedGcd a b =
    if a.toNat = 0 ∧ b.toNat = 0 then (0, 0, 0)
    else if b.toNat ≠ 0 ∧ b.toNat ∣ a.toNat then (b, 0, 1)
    else if a.toNat ≠ 0 ∧ a.toNat ∣ b.toNat then (a, 1, 0)
    else
      let e := AzInt.egcd a b
      let g := e.1
      let b' := b / g
      let x := balancedMod (e.2.1.emod b'.toAzInt).abs b'
      (g, x, (g.toAzInt - a.toAzInt * x).ediv b.toAzInt) := by
  simp only [extendedGcd, ← toNat_eq_zero_iff, ne_eq, toNat_mod, Nat.dvd_iff_mod_eq_zero]

theorem extendedGcd_zero_zero {a b : AzNat} (ha : a.toNat = 0) (hb : b.toNat = 0) :
    extendedGcd a b = (0, 0, 0) := by
  rw [extendedGcd_eq]
  split_ifs with h1 <;> first | rfl | exact absurd ⟨ha, hb⟩ h1

/-- `b > 0` divides `a`: `(b, 0, 1)` (this includes `a = 0` and `a = b`). -/
theorem extendedGcd_of_dvd_left {a b : AzNat} (hb : b.toNat ≠ 0) (h : b.toNat ∣ a.toNat) :
    extendedGcd a b = (b, 0, 1) := by
  rw [extendedGcd_eq]
  split_ifs with h1 h2
  · exact absurd h1.2 hb
  · rfl
  all_goals exact absurd ⟨hb, h⟩ h2

/-- `a > 0` divides `b`, `a ≠ b`: `(a, 1, 0)` (this includes `b = 0`). -/
theorem extendedGcd_of_dvd_right {a b : AzNat} (ha : a.toNat ≠ 0) (h : a.toNat ∣ b.toNat)
    (hab : a.toNat ≠ b.toNat) : extendedGcd a b = (a, 1, 0) := by
  have h2 : ¬ (b.toNat ≠ 0 ∧ b.toNat ∣ a.toNat) := fun h' => hab (Nat.dvd_antisymm h h'.2)
  rw [extendedGcd_eq]
  split_ifs with h1 h3
  · exact absurd h1.1 ha
  · rfl
  · exact absurd ⟨ha, h⟩ h3

/-- **The general case**: neither of `a, b > 0` divides the other. -/
theorem extendedGcd_general {a b : AzNat} (ha : a.toNat ≠ 0) (hb : b.toNat ≠ 0)
    (hba : ¬ b.toNat ∣ a.toNat) (hab : ¬ a.toNat ∣ b.toNat) :
    let r := extendedGcd a b
    let g := Nat.gcd a.toNat b.toNat
    r.1.toNat = g ∧
      r.2.1.toInt * a.toNat + r.2.2.toInt * b.toNat = g ∧
      -((b.toNat / g : ℕ) : ℤ) < 2 * r.2.1.toInt ∧ 2 * r.2.1.toInt ≤ ((b.toNat / g : ℕ) : ℤ) ∧
      -((a.toNat / g : ℕ) : ℤ) < 2 * r.2.2.toInt ∧ 2 * r.2.2.toInt ≤ ((a.toNat / g : ℕ) : ℤ) := by
  intro r g
  have hr : r = (let e := AzInt.egcd a b
      let g := e.1
      let b' := b / g
      let x := balancedMod (e.2.1.emod b'.toAzInt).abs b'
      (g, x, (g.toAzInt - a.toAzInt * x).ediv b.toAzInt)) := by
    show extendedGcd a b = _
    rw [extendedGcd_eq]
    split_ifs with h1 h2 h3
    · exact absurd h1.1 ha
    · exact absurd h2.2 hba
    · exact absurd h3.2 hab
    · rfl
  simp only at hr
  set e := AzInt.egcd a b with he
  have hbez := AzInt.egcd_bezout a b
  have hg := AzInt.egcd_gcd a b
  rw [← he] at hbez hg
  set s := e.2.1.toInt with hs
  set t := e.2.2.toInt with ht
  rw [hg] at hbez
  -- the integers
  set A := a.toNat with hA
  set B := b.toNat with hB
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ha)
  obtain ⟨a', ha'⟩ := Nat.gcd_dvd_left A B
  obtain ⟨b', hb'⟩ := Nat.gcd_dvd_right A B
  rw [← show g = Nat.gcd A B from rfl] at ha' hb'
  have hadiv : A / g = a' := by rw [ha', Nat.mul_div_cancel_left _ hg0]
  have hbdiv : B / g = b' := by rw [hb', Nat.mul_div_cancel_left _ hg0]
  have hb'2 : 2 ≤ b' := by
    rcases Nat.lt_or_ge b' 2 with h | h
    · interval_cases b'
      · rw [hb', mul_zero] at hb; exact absurd rfl hb
      · exact absurd (by rw [hb', mul_one]; exact Nat.gcd_dvd_left A B) hba
    · exact h
  have ha'1 : 1 ≤ a' := by
    rcases Nat.eq_zero_or_pos a' with h | h
    · rw [ha', h, mul_zero] at ha; exact absurd rfl ha
    · exact h
  -- `x`
  have hbz : (b / e.1).toNat = b' := by rw [toNat_div, hg, ← hbdiv]
  have hb'0 : (b / e.1).toNat ≠ 0 := by rw [hbz]; omega
  set x := balancedMod (e.2.1.emod (b / e.1).toAzInt).abs (b / e.1) with hx
  obtain ⟨hx1, hx2⟩ := balancedMod_bounds (e.2.1.emod (b / e.1).toAzInt).abs (b / e.1) hb'0
  rw [← hx, hbz] at hx1 hx2
  have hxm := balancedMod_modEq (e.2.1.emod (b / e.1).toAzInt).abs (b / e.1)
  rw [← hx, hbz, ← AzInt.toNat_abs, AzInt.toInt_emod, toInt_toAzInt, hbz, ← hs] at hxm
  have hb'z : (0 : ℤ) < b' := by exact_mod_cast (by omega : 0 < b')
  have hnn : 0 ≤ s % (b' : ℤ) := Int.emod_nonneg _ hb'z.ne'
  rw [Int.natAbs_of_nonneg hnn] at hxm
  have hxs : x.toInt ≡ s [ZMOD b'] := hxm.trans (Int.mod_modEq _ _)
  obtain ⟨k, hk⟩ := (Int.ModEq.dvd hxs.symm)
  -- `g − a x = b (a' k + t)`
  have hAg : (A : ℤ) = a' * g := by rw [ha']; push_cast; ring
  have hBg : (B : ℤ) = b' * g := by rw [hb']; push_cast; ring
  have hnum : (g : ℤ) - A * x.toInt = B * (t - a' * k) := by
    rw [← hbez, hAg, hBg]
    have : x.toInt = s + b' * k := by linarith
    rw [this]; ring
  have hB0 : (B : ℤ) ≠ 0 := by exact_mod_cast hb
  have hy : ((e.1.toAzInt - a.toAzInt * x).ediv b.toAzInt).toInt = t - a' * k := by
    rw [AzInt.toInt_ediv, AzInt.toInt_sub, AzInt.toInt_mul, toInt_toAzInt, toInt_toAzInt,
      toInt_toAzInt, hg, ← hA, ← hB, hnum, Int.mul_ediv_cancel_left _ hB0]
  rw [hr]
  simp only
  rw [hy, hg, hadiv, hbdiv]
  set y := t - (a' : ℤ) * k with hydef
  have hbez' : x.toInt * A + y * B = g := by linear_combination -hnum
  have hgz : (0 : ℤ) < g := by exact_mod_cast hg0
  have h1 : ((b' : ℤ) * y - (1 - a' * x.toInt)) * g = 0 := by
    rw [hAg, hBg] at hbez'; linear_combination hbez'
  have h2 : (b' : ℤ) * (2 * y) = 2 - 2 * a' * x.toInt := by
    have := (mul_eq_zero.mp h1).resolve_right hgz.ne'
    linear_combination 2 * this
  have ha'z : (1 : ℤ) ≤ a' := by exact_mod_cast ha'1
  have hb2 : (2 : ℤ) ≤ b' := by exact_mod_cast hb'2
  have hbpos : (0 : ℤ) < b' := by linarith
  refine ⟨rfl, hbez', hx1, hx2, ?_, ?_⟩
  · -- `2a'x ≤ a'b'`, so `b'(2y) ≥ 2 − a'b' > −a'b'`
    have h3 : (a' : ℤ) * (2 * x.toInt) ≤ a' * b' := mul_le_mul_of_nonneg_left hx2 (by linarith)
    have h4 : (b' : ℤ) * (-(a' : ℤ)) < b' * (2 * y) := by linarith
    exact lt_of_mul_lt_mul_left h4 hbpos.le
  · -- `2x ≥ 1 − b'`, so `b'(2y) ≤ 2 + a'b' − a' < b'(a' + 1)`
    have hx1' : 1 - (b' : ℤ) ≤ 2 * x.toInt := by linarith
    have h3 : (a' : ℤ) * (1 - b') ≤ a' * (2 * x.toInt) := mul_le_mul_of_nonneg_left hx1' (by linarith)
    have h4 : (b' : ℤ) * (2 * y) < b' * (a' + 1) := by linarith
    have := lt_of_mul_lt_mul_left h4 hbpos.le
    linarith

/-- **Uniqueness**: in the general case a Bézout pair with `−b' < 2x ≤ b'` is the one returned. -/
theorem extendedGcd_unique {a b : AzNat} (ha : a.toNat ≠ 0) (hb : b.toNat ≠ 0)
    (hba : ¬ b.toNat ∣ a.toNat) (hab : ¬ a.toNat ∣ b.toNat) {x y : ℤ}
    (hbez : x * a.toNat + y * b.toNat = Nat.gcd a.toNat b.toNat)
    (h1 : -((b.toNat / Nat.gcd a.toNat b.toNat : ℕ) : ℤ) < 2 * x)
    (h2 : 2 * x ≤ ((b.toNat / Nat.gcd a.toNat b.toNat : ℕ) : ℤ)) :
    (extendedGcd a b).2.1.toInt = x ∧ (extendedGcd a b).2.2.toInt = y := by
  obtain ⟨-, hbez', hx1, hx2, -, -⟩ := extendedGcd_general ha hb hba hab
  set x' := (extendedGcd a b).2.1.toInt
  set y' := (extendedGcd a b).2.2.toInt
  set A := a.toNat
  set B := b.toNat
  set g := Nat.gcd A B
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ha)
  have hcop := Nat.coprime_div_gcd_div_gcd (m := A) (n := B) hg0
  set a' := A / g
  set b' := B / g
  have hAg : (A : ℤ) = a' * g := by
    rw [show a' = A / g from rfl]; exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_left A B)).symm
  have hBg : (B : ℤ) = b' * g := by
    rw [show b' = B / g from rfl]; exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_right A B)).symm
  have hgz : (0 : ℤ) < g := by exact_mod_cast hg0
  -- `(x − x') a' = (y' − y) b'`
  have hd : ((x - x') * a' - (y' - y) * b') * g = 0 := by
    rw [hAg, hBg] at hbez hbez'; linear_combination hbez - hbez'
  have hd' : (x - x') * a' = (y' - y) * b' := by
    have := (mul_eq_zero.mp hd).resolve_right hgz.ne'
    linarith
  have hdvd : (b' : ℤ) ∣ (x - x') * a' := ⟨y' - y, by rw [hd']; ring⟩
  have hcopZ : IsCoprime (b' : ℤ) (a' : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
  obtain ⟨k, hk⟩ := hcopZ.dvd_of_dvd_mul_right hdvd
  have hb'pos : (0 : ℤ) < b' := by
    have : 0 < b' := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) (Nat.gcd_dvd_right A B)) hg0
    exact_mod_cast this
  have hk0 : k = 0 := by
    rcases lt_trichotomy k 0 with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  rw [hk0, mul_zero, sub_eq_zero] at hk
  refine ⟨hk.symm, ?_⟩
  rw [hk, sub_self, zero_mul] at hd'
  have hb'0 : (b' : ℤ) ≠ 0 := hb'pos.ne'
  have := (mul_eq_zero.mp hd'.symm).resolve_right hb'0
  linarith

end Azurite.AzNat
