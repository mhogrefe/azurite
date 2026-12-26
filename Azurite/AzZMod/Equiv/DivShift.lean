/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzZMod.DivShift
public import Azurite.AzZMod.Equiv.DivList
public import Azurite.AzZMod.Equiv.AddMul

@[expose] public section

/-! # Correctness of `AzZMod.div?`, `AzZMod.shl`, `AzZMod.shr` -/

namespace Azurite.AzZMod

variable {m : AzNat}

theorem val_toZMod [NeZero m.toNat] (a : AzZMod m) : (toZMod a).val = a.val.toNat := by
  rw [toZMod, ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt]

/-- `q b = a` in `AzZMod m` is the congruence `q b ≡ a (mod m)` of the residues. -/
theorem mul_eq_iff_modEq [NeZero m.toNat] (q b a : AzZMod m) :
    q * b = a ↔ q.val.toNat * b.val.toNat ≡ a.val.toNat [MOD m.toNat] := by
  rw [← ZMod.natCast_eq_natCast_iff, ← toZMod_injective.eq_iff, toZMod_mul]
  push_cast; rfl

/-- Some residue is a quotient exactly when some natural is. -/
theorem exists_mul_eq_iff [NeZero m.toNat] (b a : AzZMod m) :
    (∃ q : AzZMod m, q * b = a) ↔ ∃ n : ℕ, n * b.val.toNat ≡ a.val.toNat [MOD m.toNat] := by
  constructor
  · rintro ⟨q, hq⟩; exact ⟨_, (mul_eq_iff_modEq q b a).mp hq⟩
  · rintro ⟨n, hn⟩
    refine ⟨ofAzNat m (AzNat.ofNat n), (mul_eq_iff_modEq _ b a).mpr ?_⟩
    have hv : (ofAzNat m (AzNat.ofNat n)).val.toNat = n % m.toNat := by
      show (AzNat.ofNat n % m).toNat = _
      rw [AzNat.toNat_mod, AzNat.toNat_ofNat]
    rw [hv]
    exact ((Nat.mod_modEq n m.toNat).mul_right _).trans hn

/-- **`div?` is the least quotient**: `div? a b = some q` exactly when `q b = a` and every
quotient `q'` has `q ≤ q'`. -/
theorem div?_eq_some_iff [NeZero m.toNat] (a b q : AzZMod m) :
    div? a b = some q ↔ q * b = a ∧ ∀ q' : AzZMod m, q' * b = a → q.val.toNat ≤ q'.val.toNat := by
  have hm : 0 < m.toNat := Nat.pos_of_ne_zero (NeZero.ne _)
  -- the common description of a `divList` result
  have key : ∀ st d l, divList a b = some (st, d, l) →
      st * b = a ∧ ∀ q' : AzZMod m, q' * b = a → st.val.toNat ≤ q'.val.toNat := by
    intro st d l h
    obtain ⟨-, hl, -, hq⟩ := divList_spec a b h
    have hl0 : 0 < l.toNat := by rw [hl]; exact Nat.gcd_pos_of_pos_right _ hm
    refine ⟨(mul_eq_iff_modEq _ _ _).mpr ((hq _ st.isLt).mpr ⟨0, hl0, by simp⟩), ?_⟩
    intro q' hq'
    obtain ⟨i, -, hi⟩ := (hq _ q'.isLt).mp ((mul_eq_iff_modEq _ _ _).mp hq')
    omega
  unfold div?
  constructor
  · intro h
    obtain ⟨⟨st, d, l⟩, hs, rfl⟩ := Option.map_eq_some_iff.mp h
    exact key st d l hs
  · rintro ⟨hq, hmin⟩
    have hsome : (divList a b).isSome := (isSome_divList_iff a b).mpr
      ⟨q.val.toNat, (mul_eq_iff_modEq _ _ _).mp hq⟩
    obtain ⟨⟨st, d, l⟩, hs⟩ := Option.isSome_iff_exists.mp hsome
    rw [hs, Option.map_some]
    obtain ⟨hst, hmin'⟩ := key st d l hs
    have e : st.val.toNat = q.val.toNat := le_antisymm (hmin' q hq) (hmin st hst)
    exact congrArg some (ext (AzNat.toNat_injective e))

/-- `div?` fails exactly when there is no quotient. -/
theorem div?_eq_none_iff [NeZero m.toNat] (a b : AzZMod m) :
    div? a b = none ↔ ¬ ∃ q : AzZMod m, q * b = a := by
  rw [div?, Option.map_eq_none_iff, ← Option.not_isSome_iff_eq_none, isSome_divList_iff,
    exists_mul_eq_iff]

/-- `div?` returns a quotient. -/
theorem div?_mul [NeZero m.toNat] {a b q : AzZMod m} (h : div? a b = some q) : q * b = a :=
  ((div?_eq_some_iff a b q).mp h).1

/-! ### Shifts -/

theorem val_toNat_shlMod [NeZero m.toNat] (t : AzNat) (s : ℕ) :
    (shlMod (m := m) t s).val.toNat = t.toNat * 2 ^ s % m.toNat := by
  rw [← val_toZMod, toZMod_shlMod,
    show (t.toNat : ZMod m.toNat) * 2 ^ s = ((t.toNat * 2 ^ s : ℕ) : ZMod m.toNat) by push_cast; rfl,
    ZMod.val_natCast]

/-- **`shl`**: `a 2^s mod m` for `s ≥ 0`, `⌊a / 2^(−s)⌋` for `s < 0`. -/
theorem val_toNat_shl [NeZero m.toNat] (a : AzZMod m) (s : ℤ) :
    (shl a s).val.toNat = if 0 ≤ s then a.val.toNat * 2 ^ s.toNat % m.toNat
      else a.val.toNat / 2 ^ (-s).toNat := by
  unfold shl
  split_ifs
  · exact val_toNat_shlMod _ _
  · show (a.val >>> (-s).toNat).toNat = _
    rw [AzNat.toNat_hShiftRight, Nat.shiftRight_eq_div_pow]

/-- `shl` with a nonnegative count is multiplication by `2^s`. -/
theorem shl_eq_mul [NeZero m.toNat] (a : AzZMod m) {s : ℤ} (hs : 0 ≤ s) :
    shl a s = a * 2 ^ s.toNat := by
  apply toZMod_injective
  unfold shl
  rw [ite_eq_left hs, toZMod_shlMod]
  have h := map_mul (ringEquivZMod (m := m)) a (2 ^ s.toNat)
  rw [map_pow, map_ofNat] at h
  simp only [ringEquivZMod_apply] at h
  rw [h]; rfl

/-- **`shr`**: `⌊a / 2^s⌋` for `s ≥ 0`, `a 2^(−s) mod m` for `s < 0`. -/
theorem val_toNat_shr [NeZero m.toNat] (a : AzZMod m) (s : ℤ) :
    (shr a s).val.toNat = if 0 ≤ s then a.val.toNat / 2 ^ s.toNat
      else a.val.toNat * 2 ^ (-s).toNat % m.toNat := by
  rw [shr, val_toNat_shl]
  by_cases h0 : s = 0
  · subst h0; simp [Nat.mod_eq_of_lt a.isLt]
  by_cases hs : 0 ≤ s
  · rw [ite_eq_right (by omega), ite_eq_left hs, neg_neg]
  · rw [ite_eq_left (by omega), ite_eq_right hs]

end Azurite.AzZMod
