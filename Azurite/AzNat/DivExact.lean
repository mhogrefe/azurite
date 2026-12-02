/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.TrailingZeros
public import Azurite.AzNat.OfLimbs
public import Azurite.UInt64.WideMul
public import Azurite.AzNat.ShiftRight
public import Azurite.AzNat.Div
public import Azurite.AzNat.Div.Schoolbook
public import Azurite.AzNat.Div.Schoolbook2

@[expose] public section

/-!
# Exact division

`divExact x y` is `x / y` whenever `y ∣ x` (Malachite's `div_exact`); for other inputs its value
is unspecified.  Exactness allows:

* removing the common power of two by shifts (the `t` trailing zeros of `y` also divide `x`);
* for a one-limb odd divisor, Jebelean's low-end division (Jebelean 1993; MCA Algorithm 1.10),
  `divExactLimb`: each quotient limb is `(x_i − c) · d⁻¹ mod 2^64`, and the next carry is the
  high word of `q · d` plus the borrow — one word of state, no division.  The high word takes two
  32-bit products when `d < 2^32` (`mulHiSmall`), four otherwise; `d⁻¹` comes from six Newton
  steps (`limbInverse`).

* for a multi-limb odd divisor `y` (`jebRow`, `jebMulti`, `divExactMulti`) the same from the low
  end on the low `m` limbs of `x` (`m` the quotient length), computing `x · y⁻¹ mod β^m`: row `i`
  takes `q = R[i] · y₀⁻¹` and subtracts `q · y · β^i` in place (`subMulLimbs` and a short borrow
  propagation when `y` fits below the top, else only its limbs below `β^m`).  Exactness means
  only the low limbs are ever touched: about `m · min(m, |y|)` products against `m · |y|`.  Its
  inner loop is slower per product than ordinary division's, so it is used where the saving
  dominates (TIMED 2026-12-01): quotient at most about half the divisor (1.3–23× faster than
  `/`), or a divisor of at most 16 limbs and a quotient no longer (1.2–2.6×); quotients up to
  129 limbs (`m` below is `|x| + 1 − |y|`, one more than the quotient's length half the time).

Short operands (`x` below 16 limbs with `y` of at most two) and the remaining cases use ordinary
division.  TIMED 2026-12-01 against `/`: one-limb odd divisor 1.3–1.7× from 64 limbs, 1.9×
for `d < 2^32` from 16 limbs; divisors with trailing zeros 1.5–6×.

Correctness: `Equiv/DivExact.lean`.
-/

namespace Azurite.AzNat

/-- One Newton step for the inverse modulo `2^64`: `x (2 − u x)`. -/
@[inline] def limbInvStep (u x : UInt64) : UInt64 := x * (2 - u * x)

/-- `u⁻¹ mod 2^64` for odd `u`: six Newton steps from `1` (`limbInverse_spec`). -/
def limbInverse (u : UInt64) : UInt64 :=
  limbInvStep u (limbInvStep u (limbInvStep u (limbInvStep u (limbInvStep u (limbInvStep u 1)))))

/-- The high word of `q · d`; two 32-bit products when `small` (meant for `d < 2^32`). -/
@[inline] def mulHiSmall (q d : UInt64) (small : Bool) : UInt64 :=
  if small then ((q >>> 32) * d + (((q &&& 0xFFFFFFFF) * d) >>> 32)) >>> 32
  else (UInt64.wideMul q d).1

/-- Jebelean's exact division by one odd limb `d` (inverse `dinv`), low limb first.  State: the
carry `c` (high word of the last `q · d` plus the borrow), one word. -/
def jebLoop (d dinv : UInt64) (small : Bool) (a : Array UInt64) (i : Nat) (c : UInt64)
    (acc : Array UInt64) : Array UInt64 × UInt64 :=
  if h : i < a.size then
    let ai := a[i]
    let q := (ai - c) * dinv
    jebLoop d dinv small a (i + 1) (mulHiSmall q d small + (if ai < c then 1 else 0)) (acc.push q)
  else (acc, c)
termination_by a.size - i

/-- `x / d` for an odd limb `d` dividing `x`: Jebelean's loop with the inverse from
`limbInverse`, the high words by two 32-bit products when `d < 2^32`. -/
def divExactLimb (x : AzNat) (d : UInt64) : AzNat :=
  ofLimbs (jebLoop d (limbInverse d) (d < 4294967296) x.limbs 0 0
    (Array.emptyWithCapacity x.limbs.size)).1

/-- Regime A's second step: propagate a borrow `r.2` from position `pos` to the top. -/
def jebFixA (r : Array UInt64 × Bool) (pos : Nat) : Array UInt64 :=
  if hb : r.2 = true ∧ pos < r.1.size then
    (subLimb r.1 pos r.1.size 1 (Nat.le_of_lt hb.2) (Nat.le_refl _)).1
  else r.1

/-- Regime B's second step: subtract the low word of `q · yTop` from the top limb. -/
def jebFixB (a : Array UInt64) (q yTop : UInt64) : Array UInt64 :=
  a.setIfInBounds (a.size - 1) (a.getD (a.size - 1) 0 - q * yTop)

/-- One row of the multi-limb exact division: `q := R[i] · dinv`, then `R -= q · y · β^i`
modulo `β^(R.size)` (the whole of `y` when it fits below the top, else its low limbs). -/
def jebRow (y : Array UInt64) (dinv : UInt64) (R : Array UInt64) (i : Nat) (hi : i < R.size) :
    Array UInt64 × UInt64 :=
  let q := R[i] * dinv
  if hA : i + y.size + 1 ≤ R.size then
    (jebFixA (subMulLimbs R y i 0 y.size q hA (by omega)) (i + y.size + 1), q)
  else
    (jebFixB (subMulLimbs R y i 0 (R.size - i - 1) q (by omega) (by omega)).1 q
      (y.getD (R.size - i - 1) 0), q)

theorem jebRow_size (y : Array UInt64) (dinv : UInt64) (R : Array UInt64) (i : Nat)
    (hi : i < R.size) : (jebRow y dinv R i hi).1.size = R.size := by
  unfold jebRow jebFixA jebFixB
  dsimp only
  split_ifs
  · rw [subLimb_size, subMulLimbs_size]
  · rw [subMulLimbs_size]
  · rw [Array.size_setIfInBounds, subMulLimbs_size]

/-- The rows `i, i + 1, …`, collecting the quotient limbs. -/
def jebMulti (y : Array UInt64) (dinv : UInt64) (R : Array UInt64) (i : Nat)
    (acc : Array UInt64) : Array UInt64 :=
  if h : i < R.size then
    let r := jebRow y dinv R i h
    jebMulti y dinv r.1 (i + 1) (acc.push r.2)
  else acc
termination_by R.size - i
decreasing_by rw [jebRow_size]; omega

/-- The two-row pass of the multi-limb exact division: subtracts `(q₀ + q₁ β) · b[0 : n)` from
the `n + 2` limbs `a[loA : loA + n + 2)`, writing all of them; returns the borrow out. -/
def jeb2Pass.go (b : Array UInt64) (n : Nat) (q₀ q₁ : UInt64)
    (a : Array UInt64) (loA k : Nat) (c₀ c₁ bw : UInt64)
    (hA : loA + n + 2 ≤ a.size) (hB : n ≤ b.size) : Array UInt64 × Bool :=
  if h : k < n then
    have hAi : loA + k < a.size := by omega
    have hBi : k < b.size := by omega
    let m₁ := UInt64.mulWithCarry b[k] q₀ c₀
    let m₂ := UInt64.mulAddWithCarry b[k] q₁ m₁.1 c₁
    let s := subBorrowLimb a[loA + k] m₁.2 bw
    jeb2Pass.go b n q₀ q₁ (a.set (loA + k) s.1) loA (k + 1) m₂.2 m₂.1 s.2
      (by rw [Array.size_set]; exact hA) hB
  else
    let t₀ := subBorrowLimb (a[loA + n]'(by omega)) c₀ bw
    let t₁ := subBorrowLimb (a[loA + n + 1]'(by omega)) c₁ t₀.2
    ((a.set (loA + n) t₀.1).set (loA + n + 1) t₁.1 (by rw [Array.size_set]; omega), t₁.2 != 0)
  termination_by n - k

theorem jeb2Pass.go_size (b : Array UInt64) (n : Nat) (q₀ q₁ : UInt64)
    (a : Array UInt64) (loA k : Nat) (c₀ c₁ bw : UInt64)
    (hA : loA + n + 2 ≤ a.size) (hB : n ≤ b.size) :
    (jeb2Pass.go b n q₀ q₁ a loA k c₀ c₁ bw hA hB).1.size = a.size := by
  induction h_sub : n - k generalizing a k c₀ c₁ bw with
  | zero =>
    rw [jeb2Pass.go]; simp [show ¬ k < n by omega]
  | succ p ih =>
    rw [jeb2Pass.go]
    simp only [show k < n by omega, ↓reduceDIte]
    rw [ih _ _ _ _ _ _ (by omega), Array.size_set]

/-- The two quotient limbs of a double row: `q₀ = R[i] · dinv` and
`q₁ = (R[i+1] − hi(q₀ y₀) − lo(q₀ y₁)) · dinv`. -/
@[inline] def jeb2Digits (r0 r1 y0 y1 dinv : UInt64) : UInt64 × UInt64 :=
  let q₀ := r0 * dinv
  (q₀, (r1 - (UInt64.wideMul q₀ y0).1 - q₀ * y1) * dinv)

/-- A double row: both quotient limbs, one pass subtracting `(q₀ + q₁ β) · y · β^i`, then the
borrow propagated to the top. -/
def jeb2Row (y : Array UInt64) (dinv : UInt64) (R : Array UInt64) (i : Nat)
    (h : 2 ≤ y.size ∧ i + y.size + 2 ≤ R.size) : Array UInt64 × UInt64 × UInt64 :=
  let qs := jeb2Digits (R[i]'(by omega)) (R[i + 1]'(by omega)) (y[0]'(by omega))
    (y[1]'(by omega)) dinv
  (jebFixA (jeb2Pass.go y y.size qs.1 qs.2 R i 0 0 0 0 h.2 (Nat.le_refl _)) (i + (y.size + 2)),
    qs.1, qs.2)

theorem jeb2Row_size (y : Array UInt64) (dinv : UInt64) (R : Array UInt64) (i : Nat)
    (h : 2 ≤ y.size ∧ i + y.size + 2 ≤ R.size) : (jeb2Row y dinv R i h).1.size = R.size := by
  unfold jeb2Row jebFixA
  dsimp only
  split_ifs
  · rw [subLimb_size, jeb2Pass.go_size]
  · rw [jeb2Pass.go_size]

/-- The top fix of a truncated double row: subtract `(q₀ + q₁ β)(y₀ + y₁ β) mod β²` from the top
two limbs of `a` (borrow out dropped). -/
def jebFixB2 (a : Array UInt64) (q₀ q₁ y₀ y₁ : UInt64) : Array UInt64 :=
  let p := UInt64.wideMul q₀ y₀
  let s := subBorrowLimb (a.getD (a.size - 2) 0) p.2 0
  let t := subBorrowLimb (a.getD (a.size - 1) 0) (p.1 + q₁ * y₀ + q₀ * y₁) s.2
  (a.setIfInBounds (a.size - 2) s.1).setIfInBounds (a.size - 1) t.1

/-- The top fix keeps the size. -/
theorem jebFixB2_size (a : Array UInt64) (q₀ q₁ y₀ y₁ : UInt64) :
    (jebFixB2 a q₀ q₁ y₀ y₁).size = a.size := by
  simp [jebFixB2]

/-- A truncated double row (the divisor reaching past the top): both quotient limbs, one pass up
to the top limb but one, then the top fix (`jebFixB2`); everything modulo `β^(R.size)`. -/
def jeb2RowB (y : Array UInt64) (dinv : UInt64) (R : Array UInt64) (i : Nat)
    (h : 2 ≤ y.size ∧ i + 2 ≤ R.size ∧ R.size < i + y.size + 2) :
    Array UInt64 × UInt64 × UInt64 :=
  let qs := jeb2Digits (R[i]'(by omega)) (R[i + 1]'(by omega)) (y[0]'(by omega))
    (y[1]'(by omega)) dinv
  let n := R.size - i - 2
  (jebFixB2 (jeb2Pass.go y n qs.1 qs.2 R i 0 0 0 0 (by omega) (by omega)).1 qs.1 qs.2
    (y.getD n 0) (y.getD (n + 1) 0), qs.1, qs.2)

/-- A truncated double row keeps the size. -/
theorem jeb2RowB_size (y : Array UInt64) (dinv : UInt64) (R : Array UInt64) (i : Nat)
    (h : 2 ≤ y.size ∧ i + 2 ≤ R.size ∧ R.size < i + y.size + 2) :
    (jeb2RowB y dinv R i h).1.size = R.size := by
  unfold jeb2RowB
  dsimp only
  rw [jebFixB2_size, jeb2Pass.go_size]

/-- The rows two at a time: whole (`jeb2Row`) while the divisor fits below the top, truncated
(`jeb2RowB`) once it reaches past it; a single row (`jebRow`) for the last limb. -/
def jebMulti2 (y : Array UInt64) (dinv : UInt64) (R : Array UInt64) (i : Nat)
    (acc : Array UInt64) : Array UInt64 :=
  if h : i < R.size then
    if h2 : 2 ≤ y.size ∧ i + y.size + 2 ≤ R.size then
      let r := jeb2Row y dinv R i h2
      jebMulti2 y dinv r.1 (i + 2) ((acc.push r.2.1).push r.2.2)
    else if hB : 2 ≤ y.size ∧ i + 2 ≤ R.size then
      let r := jeb2RowB y dinv R i ⟨hB.1, hB.2, by omega⟩
      jebMulti2 y dinv r.1 (i + 2) ((acc.push r.2.1).push r.2.2)
    else
      let r := jebRow y dinv R i h
      jebMulti2 y dinv r.1 (i + 1) (acc.push r.2)
  else acc
termination_by R.size - i
decreasing_by
  · rw [jeb2Row_size]; omega
  · rw [jeb2RowB_size]; omega
  · rw [jebRow_size]; omega

/-- `x / y` for an odd `y` dividing `x`: the quotient has `m = |x| − |y| + 1` limbs, computed from
the low end as `x · y⁻¹ mod β^m` by `jebMulti2` on the low `m` limbs of `x` (two rows per pass
while the divisor fits below the top). -/
def divExactMulti (x y : AzNat) : AzNat :=
  if x.limbs.size < y.limbs.size then 0
  else
    let m := x.limbs.size - y.limbs.size + 1
    ofLimbs (jebMulti2 y.limbs (limbInverse (y.limbs.getD 0 0)) (x.limbs.extract 0 m) 0
      (Array.emptyWithCapacity m))

/-- `x / y` when `y ∣ x` (Malachite's `div_exact`): the common power of two removed by shifts,
then Jebelean's low-end division: `divExactLimb` for a one-limb odd divisor, `divExactMulti` for a
multi-limb odd divisor (two limbs: quotient ≤ 3 limbs; 3 to 64 limbs: always; larger: quotient at
most twice a divisor of ≤ 1024 limbs, as long as one of ≤ 2048 limbs, at most half one of ≤ 4096
limbs, or at most half the divisor and ≤ 129 limbs); ordinary division otherwise. -/
def divExact (x y : AzNat) : AzNat :=
  if y.limbs.size = 0 then 0
  else if x.limbs.size < 16 ∧ y.limbs.size ≤ 2 then x / y
  else
    let t := y.trailingZeros.getD 0
    let x' := if t = 0 then x else x >>> t
    let y' := if t = 0 then y else y >>> t
    let u := y'.limbs.getD 0 0
    if 16 ≤ x'.limbs.size ∧ y'.limbs.size = 1 ∧ u.toNat % 2 = 1 then divExactLimb x' u
    else if 2 ≤ y'.limbs.size ∧ u.toNat % 2 = 1 ∧
        (let m := x'.limbs.size + 1 - y'.limbs.size
         let d := y'.limbs.size
         (d = 2 ∧ m ≤ 3) ∨ (3 ≤ d ∧ (d ≤ 64 ∨ (d ≤ 1024 ∧ m ≤ 2 * d + 1) ∨
           (d ≤ 2048 ∧ m ≤ d + 1) ∨ (2 * m ≤ d + 2 ∧ (d ≤ 4096 ∨ m ≤ 129)))))
      then
      divExactMulti x' y'
    else x' / y'

end Azurite.AzNat
