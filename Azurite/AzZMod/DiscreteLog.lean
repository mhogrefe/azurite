/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Algorithm.DiscreteLog
public import Azurite.AzZMod.Instances
public import Azurite.AzZMod.Pow
public import Azurite.AzNat.Factor.Totient
public import Azurite.AzNat.Gcd
public import Azurite.AzNat.Equiv.Div.DivMod
public import Azurite.AzNat.Equiv.Gcd

@[expose] public section

/-!
# Discrete logarithms modulo `m`

`AzZMod.discreteLog b a` (Malachite's `mod_discrete_log`): the least `x ≥ 0` with `aˣ ≡ b (mod m)`,
or `none`. Any base is allowed:

* `m = m₁ m₂` with `m₁ ∣ a^t` and `gcd(m₂, a) = 1`, by dividing `gcd(m₂, a)` out of `m₂` until it
  is `1` (`split`, `t` steps);
* a solution below `t` is found by trying `x = 0, 1, …, t − 1`;
* for `x ≥ t`, `aˣ ≡ 0 (mod m₁)`, so `aˣ ≡ b (mod m)` iff `m₁ ∣ b` and `aˣ ≡ b (mod m₂)`, where `a`
  is invertible: the order of `a` modulo `m₂` from `φ(m₂)` and its factorization, then
  Pohlig–Hellman with baby-step giant-step (`DiscreteLog.invLog`), and the least solution `≥ t`.

Correctness (minimality proven): `Equiv/DiscreteLog.lean`.
-/

namespace Azurite.AzZMod

variable {m : AzNat}

/-- Hashing for the baby-step tables. -/
instance : Hashable (AzZMod m) := ⟨fun a => hash a.val.limbs⟩

/-- Split `m₂` while `gcd(m₂, a) ≠ 1`: returns `(m₁, m₂, t)` with `m₁ m₂` unchanged, `m₁ ∣ a^t`
and `gcd(m₂, a) = 1`. -/
def split (a m1 m2 : AzNat) (t : ℕ) : AzNat × AzNat × ℕ :=
  if h : AzNat.gcd m2 a ≠ 1 ∧ m2.limbs.size ≠ 0 then
    split a (m1 * AzNat.gcd m2 a) (m2 / AzNat.gcd m2 a) (t + 1)
  else (m1, m2, t)
termination_by m2.toNat
decreasing_by
  rw [AzNat.toNat_div]
  have hm2 : 0 < m2.toNat := by
    rcases Nat.eq_zero_or_pos m2.toNat with h0 | h0
    · exact absurd ((AzNat.toNat_eq_zero_iff _).mp h0) h.2
    · exact h0
  have hg1 : (AzNat.gcd m2 a).toNat ≠ 1 := fun h1 =>
    h.1 (AzNat.toNat_injective (by rw [h1, AzNat.toNat_one]))
  have hgdvd : (AzNat.gcd m2 a).toNat ∣ m2.toNat := by
    rw [AzNat.toNat_gcd]; exact Nat.gcd_dvd_left _ _
  have hg0 : (AzNat.gcd m2 a).toNat ≠ 0 := fun h0 => by
    rw [h0] at hgdvd; exact hm2.ne' (Nat.eq_zero_of_zero_dvd hgdvd)
  exact Nat.div_lt_self hm2 (by omega)

/-- The least `x` (of `k` candidates from `x₀`, `p = a^x₀`) with `a^x = b`. -/
def bruteLog [NeZero m.toNat] (b a : AzZMod m) : ℕ → ℕ → AzZMod m → Option ℕ
  | 0, _, _ => none
  | k + 1, x, p => if p = b then some x else bruteLog b a k (x + 1) (p * a)

/-- The least `x ≥ t` with `x ≡ x₀ (mod n)` (`x₀ < n`). -/
def liftLog (x0 n t : AzNat) : AzNat :=
  if t ≤ x0 then x0 else x0 + (t - x0 + n - 1) / n * n

/-- `aᵏ` with an `AzNat` exponent. -/
def powA [NeZero m.toNat] (x : AzZMod m) (n : AzNat) : AzZMod m := x.powAzNat n

/-- The least `x` with `aˣ = b` (`a` invertible), with the order of `a`. -/
def invertibleLog [NeZero m.toNat] (b a : AzZMod m) : Option (AzNat × AzNat) :=
  let N := AzNat.totient m
  let ord := DiscreteLog.order powA a N (AzNat.factor N)
  (DiscreteLog.invLog powA b a ord.1 ord.2).map fun x => (x, ord.1)

/-- The solutions `x ≥ t` in `ℤ/m₂` (`a` invertible modulo `m₂`): the least `x ≥ t` with
`aˣ ≡ b (mod m₂)`. -/
def tailLog (b a m2 : AzNat) (t : ℕ) (h : ¬ m2.limbs.size = 0) : Option AzNat :=
  haveI : NeZero m2.toNat := ⟨fun h0 => h ((AzNat.toNat_eq_zero_iff _).mp h0)⟩
  match invertibleLog (ofAzNat m2 b) (ofAzNat m2 a) with
  | none => none
  | some (x0, n) => some (liftLog x0 n (AzNat.ofNat t))

/-- **The discrete logarithm modulo `m`** (Malachite's `mod_discrete_log`): the least `x ≥ 0`
with `aˣ ≡ b (mod m)`, or `none` if there is none. The base need not be invertible. -/
def discreteLog [NeZero m.toNat] (b a : AzZMod m) : Option AzNat :=
  let sp := split a.val 1 m 0
  match bruteLog b a sp.2.2 0 1 with
  | some x => some (AzNat.ofNat x)
  | none =>
    if (b.val % sp.1).limbs.size ≠ 0 then none
    else if h : sp.2.1.limbs.size = 0 then none
    else tailLog b.val a.val sp.2.1 sp.2.2 h

end Azurite.AzZMod
