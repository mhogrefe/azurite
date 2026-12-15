/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Sci
public import Azurite.AzRat.Equiv.Round
public import Azurite.AzRat.Equiv.Conversion
public import Azurite.AzRat.Equiv.FromSci

@[expose] public section

/-!
# Correctness of the `AzNat` scientific strings

* `fromSciRound_eq_some_iff`: `fromSciRound s b mode = some n` exactly when `s` parses to a `q`
  whose rounding is `n`; `val_fromSciRound`: that rounding is `round intSet mode q`.
* `fromSciExact_eq_some_iff`: `some n` exactly when `s` parses to the value `n`.
* `toSci_eq`, `toSciExact_eq`: agreement with the `AzRat` functions on `n`, whose value is `n`
  (`toRat_toAzRat`); `fromSciExact_toSci`: the round trip when the conversion is exact.
-/

namespace Azurite.AzNat

open RoundingTarget

theorem sign_abs_iff (z : AzInt) (n : AzNat) :
    (z.sign = true ∧ z.abs = n) ↔ z.toInt = (n.toNat : ℤ) := by
  constructor
  · rintro ⟨hs, rfl⟩
    simp [AzInt.toInt, hs]
  · intro h
    by_cases hs : z.sign = true
    · refine ⟨hs, toNat_injective ?_⟩
      simp only [AzInt.toInt, hs, ↓reduceIte] at h
      exact_mod_cast h
    · exfalso
      simp only [AzInt.toInt, hs, Bool.false_eq_true, ↓reduceIte] at h
      have h0 : z.abs.toNat = 0 := by omega
      exact hs (z.zero_sign (toNat_injective (h0.trans toNat_zero.symm)))

/-- **`fromSciRound`**: `some n` exactly when `s` parses to a `q` that rounds to `n`. -/
theorem fromSciRound_eq_some_iff (s : String) (b : UInt64) (mode : RoundingMode) (n : AzNat) :
    fromSciRound s b mode = some n ↔
      ∃ q, AzRat.fromSci s b = some q ∧ (AzRat.round q mode).1.toInt = (n.toNat : ℤ) := by
  unfold fromSciRound
  cases h : AzRat.fromSci s b with
  | none => simp
  | some q =>
    simp only [Option.some.injEq, exists_eq_left']
    rw [← sign_abs_iff]
    split_ifs with hs
    · simp [hs]
    · simp [hs]

/-- The value: the rounding of the parsed rational to an integer. -/
theorem val_fromSciRound {s : String} {b : UInt64} {mode : RoundingMode} {n : AzNat}
    (h : fromSciRound s b mode = some n) :
    ∃ q, AzRat.fromSci s b = some q ∧
      (((n.toNat : ℝ)) : EReal) = (round intSet mode ((AzRat.toRat q : ℚ) : ℝ)).val := by
  obtain ⟨q, hq, hr⟩ := (fromSciRound_eq_some_iff s b mode n).mp h
  refine ⟨q, hq, ?_⟩
  rw [← AzRat.toInt_round, hr]
  simp

theorem toRat_eq_natCast_iff (q : AzRat) (n : AzNat) :
    AzRat.toRat q = (n.toNat : ℚ) ↔ (q.sign = true ∧ q.den = 1 ∧ q.num = n) := by
  have hden : (AzRat.toRat q).den = q.den.toNat := rfl
  have hnum : (AzRat.toRat q).num = if q.sign then (q.num.toNat : ℤ) else -(q.num.toNat : ℤ) := rfl
  constructor
  · intro h
    have hd : q.den.toNat = 1 := by rw [← hden, h]; simp
    have hn : (if q.sign then (q.num.toNat : ℤ) else -(q.num.toNat : ℤ)) = n.toNat := by
      rw [← hnum, h]; simp
    have hd1 : q.den = 1 := toNat_injective (hd.trans toNat_one.symm)
    by_cases hs : q.sign = true
    · rw [ite_eq_left hs] at hn
      exact ⟨hs, hd1, toNat_injective (by exact_mod_cast hn)⟩
    · rw [ite_eq_right hs] at hn
      have h0 : q.num.toNat = 0 := by omega
      exact absurd (q.zero_sign (toNat_injective (h0.trans toNat_zero.symm))) hs
  · rintro ⟨hs, hd, rfl⟩
    apply Rat.ext
    · rw [hnum, ite_eq_left hs]; simp
    · rw [hden, hd, toNat_one]; simp

/-- **`fromSciExact`**: `some n` exactly when `s` parses to the value `n`. -/
theorem fromSciExact_eq_some_iff (s : String) (b : UInt64) (n : AzNat) :
    fromSciExact s b = some n ↔ ∃ q, AzRat.fromSci s b = some q ∧ AzRat.toRat q = n.toNat := by
  unfold fromSciExact
  cases h : AzRat.fromSci s b with
  | none => simp
  | some q =>
    simp only [Option.some.injEq, exists_eq_left']
    rw [toRat_eq_natCast_iff]
    split_ifs with hc
    · simp [hc.1, hc.2]
    · simp only [false_iff]
      rintro ⟨hs, hd, -⟩; exact hc ⟨hs, hd⟩

/-- **Agreement with `AzRat.toSci`**, on the rational `n / 1` of value `n`. -/
theorem toSci_eq (n : AzNat) (o : SciOptions) : n.toSci o = n.toAzRat.toSci o := rfl

theorem toSciExact_eq (n : AzNat) (o : SciOptions) : n.toSciExact o = n.toAzRat.toSciExact o :=
  rfl

/-- **Round trip**: when `toSci` is exact, `fromSciExact` recovers `n` (scale and exponent
fitting in a signed 64-bit integer). -/
theorem fromSciExact_toSci (n : AzNat) (o : SciOptions) (x : SciNumber)
    (hx : n.toSciNumber o = some x) (hs : x.scale.natAbs < 2 ^ 63)
    (he : x.exponent.natAbs < 2 ^ 63) (hex : n.toSciExact o = true) :
    (n.toSci o).bind (fun s => fromSciExact s o.base) = some n := by
  have h := AzRat.fromSci_toSci_of_exact n.toAzRat o x hx hs he hex
  unfold toSci
  cases ht : n.toAzRat.toSci o with
  | none => rw [ht] at h; simp at h
  | some str =>
    rw [ht] at h
    simp only [Option.bind_some] at h ⊢
    unfold fromSciExact
    rw [h]
    simp [AzNat.toAzRat]

end Azurite.AzNat
