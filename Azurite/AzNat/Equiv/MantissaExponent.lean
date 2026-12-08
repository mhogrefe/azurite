/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.MantissaExponent
public import Azurite.AzNat.Equiv.ShiftRight
public import Azurite.AzNat.Equiv.TrailingZeros

@[expose] public section

/-!
# Equivalence: integer mantissa and exponent

`integerMantissaAndExponent_eq_some_iff`: the result is `some (m, e)` exactly when `m` is odd
and `m · 2^e = n` (so never for `n = 0`, and the decomposition is unique);
`integerMantissaAndExponent_eq_none_iff` (`none` exactly for `0`).  The parts:
`integerExponent_eq` (`= some (multiplicity 2 n)` for `n ≠ 0`), `toNat_integerMantissa`
(`n / 2^(multiplicity 2 n)`), and `integerMantissa_eq_map`, `integerExponent_eq_map` (the parts
of the pair).
-/

namespace Azurite.AzNat

theorem integerMantissa_eq_map (n : AzNat) :
    n.integerMantissa = n.integerMantissaAndExponent.map Prod.fst := by
  unfold integerMantissa integerMantissaAndExponent
  rw [Option.map_map]
  rfl

theorem integerExponent_eq_map (n : AzNat) :
    n.integerExponent = n.integerMantissaAndExponent.map Prod.snd := by
  unfold integerExponent integerMantissaAndExponent
  rw [Option.map_map]
  cases n.trailingZeros <;> rfl

theorem integerMantissaAndExponent_eq_none_iff (n : AzNat) :
    n.integerMantissaAndExponent = none ↔ n.toNat = 0 := by
  unfold integerMantissaAndExponent
  rw [Option.map_eq_none_iff]
  constructor
  · intro h
    by_contra h0
    have hn : n ≠ 0 := fun h' => h0 ((eq_zero_iff_toNat n).mp h')
    rw [trailingZeros_eq_padicValNat n hn] at h
    cases h
  · intro h
    rw [(eq_zero_iff_toNat n).mpr h, trailingZeros_zero]

/-- The exponent of `m · 2^e` with `m` odd is `e`. -/
theorem multiplicity_odd_mul_two_pow {m : ℕ} (hm : m % 2 = 1) (e : ℕ) :
    multiplicity 2 (m * 2 ^ e) = e := by
  apply multiplicity_eq_of_dvd_of_not_dvd (Dvd.intro_left _ rfl)
  intro h
  rw [pow_succ, Nat.mul_comm m, Nat.mul_dvd_mul_iff_left (by positivity)] at h
  omega

/-- **The decomposition**: `some (m, e)` exactly when `m` is odd and `m · 2^e = n`. -/
theorem integerMantissaAndExponent_eq_some_iff (n m : AzNat) (e : ℕ) :
    n.integerMantissaAndExponent = some (m, e) ↔ m.toNat % 2 = 1 ∧ m.toNat * 2 ^ e = n.toNat := by
  by_cases h0 : n = 0
  · have hz : n.toNat = 0 := (eq_zero_iff_toNat n).mp h0
    rw [(integerMantissaAndExponent_eq_none_iff n).mpr hz, hz]
    constructor
    · intro h; cases h
    · rintro ⟨hodd, hmul⟩
      have : 0 < m.toNat * 2 ^ e := Nat.mul_pos (by omega) (by positivity)
      omega
  · have hn : n.toNat ≠ 0 := fun h => h0 ((eq_zero_iff_toNat n).mpr h)
    unfold integerMantissaAndExponent
    rw [trailingZeros_eq_padicValNat n h0, Option.map_some, Option.some_inj, Prod.mk.injEq]
    set v := multiplicity 2 n.toNat with hv
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hdvd : 2 ^ v ∣ n.toNat := pow_multiplicity_dvd 2 n.toNat
    have hsh : (n >>> v).toNat = n.toNat / 2 ^ v := by
      rw [toNat_hShiftRight, Nat.shiftRight_eq_div_pow]
    constructor
    · rintro ⟨rfl, rfl⟩
      rw [hsh, Nat.div_mul_cancel hdvd]
      refine ⟨?_, rfl⟩
      by_contra hodd
      have h2 : 2 ^ (v + 1) ∣ n.toNat := by
        obtain ⟨c, hc⟩ := hdvd
        rw [hc, pow_succ]
        apply Nat.mul_dvd_mul_left
        have : n.toNat / 2 ^ v = c := by rw [hc, Nat.mul_div_cancel_left _ (by positivity)]
        omega
      exact pow_succ_multiplicity_not_dvd (p := 2) hn h2
    · rintro ⟨hodd, hmul⟩
      have he : v = e := by rw [hv, ← hmul, multiplicity_odd_mul_two_pow hodd]
      subst he
      refine ⟨?_, rfl⟩
      apply toNat_injective
      rw [hsh, ← hmul, Nat.mul_div_cancel _ (by positivity)]

/-- The exponent is the multiplicity of `2`. -/
theorem integerExponent_eq (n : AzNat) (hn : n ≠ 0) :
    n.integerExponent = some (multiplicity 2 n.toNat) := by
  rw [integerExponent, trailingZeros_eq_padicValNat n hn]

/-- The mantissa is the odd part `n / 2^(multiplicity 2 n)`. -/
theorem toNat_integerMantissa (n : AzNat) (hn : n ≠ 0) :
    (n.integerMantissa.map toNat) = some (n.toNat / 2 ^ multiplicity 2 n.toNat) := by
  rw [integerMantissa, trailingZeros_eq_padicValNat n hn, Option.map_some, Option.map_some,
    toNat_hShiftRight, Nat.shiftRight_eq_div_pow]

end Azurite.AzNat
