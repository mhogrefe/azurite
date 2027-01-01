/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Crt
public import Azurite.AzNat.Equiv.Gcd
public import Azurite.AzNat.Equiv.InvMod
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! # Correctness of `AzNat.crt` -/

namespace Azurite.AzNat

/-- The value `crt` computes satisfies both congruences and lies below `m1·m2`. -/
private theorem crt_value_spec (r1 m1 r2 m2 : AzNat) (h1 : 0 < m1.toNat) (h2 : 0 < m2.toNat)
    (hc : Nat.Coprime m1.toNat m2.toNat) :
    let a := r1 % m1
    let inv := invMod (m1 % m2) m2
    let s := (r2 % m2 + m2 - a % m2) * inv % m2
    (a + m1 * s).toNat < m1.toNat * m2.toNat ∧
      (a + m1 * s).toNat ≡ r1.toNat [MOD m1.toNat] ∧
      (a + m1 * s).toNat ≡ r2.toNat [MOD m2.toNat] := by
  intro a inv s
  have hA : a.toNat = r1.toNat % m1.toNat := toNat_mod _ _
  have hAlt : a.toNat < m1.toNat := by rw [hA]; exact Nat.mod_lt _ h1
  have hS : s.toNat = (r2.toNat % m2.toNat + m2.toNat - a.toNat % m2.toNat) * (inv.toNat) %
      m2.toNat := by
    simp only [s, toNat_mod, toNat_mul, toNat_sub, toNat_add]
  have hSlt : s.toNat < m2.toNat := by rw [hS]; exact Nat.mod_lt _ h2
  have hv : (a + m1 * s).toNat = a.toNat + m1.toNat * s.toNat := by rw [toNat_add, toNat_mul]
  have hcop : Nat.Coprime (m1 % m2).toNat m2.toNat := by
    rw [toNat_mod]; exact (ZMod.coprime_mod_iff_coprime _ _).mpr hc
  have hinv := mul_invMod hcop h2
  rw [hv]
  refine ⟨?_, ?_, ?_⟩
  · have : m1.toNat * s.toNat ≤ m1.toNat * (m2.toNat - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have : m1.toNat * (m2.toNat - 1) = m1.toNat * m2.toNat - m1.toNat := by
      rw [Nat.mul_sub, mul_one]
    have : m1.toNat ≤ m1.toNat * m2.toNat := Nat.le_mul_of_pos_right _ h2
    omega
  · calc a.toNat + m1.toNat * s.toNat ≡ a.toNat + 0 [MOD m1.toNat] :=
          Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))
      _ = r1.toNat % m1.toNat := by rw [add_zero, hA]
      _ ≡ r1.toNat [MOD m1.toNat] := Nat.mod_modEq _ _
  · rw [← ZMod.natCast_eq_natCast_iff]
    have hinvZ : ((m1.toNat : ZMod m2.toNat)) * (inv.toNat : ZMod m2.toNat) = 1 := by
      have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hinv
      rw [toNat_mod] at this
      push_cast at this
      rwa [ZMod.natCast_mod] at this
    have hle : a.toNat % m2.toNat ≤ r2.toNat % m2.toNat + m2.toNat := by
      have := Nat.mod_lt a.toNat h2; omega
    push_cast
    rw [hS, ZMod.natCast_mod]
    push_cast [Nat.cast_sub hle]
    rw [ZMod.natCast_mod, ZMod.natCast_mod, ZMod.natCast_self]
    linear_combination ((r2.toNat : ZMod m2.toNat) - a.toNat) * hinvZ

/-- **CRT for two congruences**: `crt r1 m1 r2 m2 = some x` exactly when `m1`, `m2` are nonzero
and coprime and `x` is the solution below `m1·m2`. -/
theorem crt_eq_some_iff (r1 m1 r2 m2 x : AzNat) :
    crt r1 m1 r2 m2 = some x ↔
      0 < m1.toNat ∧ 0 < m2.toNat ∧ Nat.Coprime m1.toNat m2.toNat ∧
        x.toNat < m1.toNat * m2.toNat ∧ x.toNat ≡ r1.toNat [MOD m1.toNat] ∧
          x.toNat ≡ r2.toNat [MOD m2.toNat] := by
  have hz : ∀ n : AzNat, n.limbs.size = 0 ↔ ¬ 0 < n.toNat := fun n => by
    rw [← toNat_eq_zero_iff]; omega
  have hg : gcd m1 m2 = 1 ↔ Nat.Coprime m1.toNat m2.toNat := by
    rw [Nat.Coprime, ← toNat_gcd]
    exact ⟨fun h => by rw [h, toNat_one], fun h => toNat_injective (by rw [h, toNat_one])⟩
  unfold crt
  by_cases h0 : m1.limbs.size = 0 ∨ m2.limbs.size = 0
  · rw [ite_eq_left h0]
    simp only [reduceCtorEq, false_iff]
    rintro ⟨h1, h2, -⟩
    rcases h0 with h | h
    · exact (hz m1).mp h h1
    · exact (hz m2).mp h h2
  rw [ite_eq_right h0]
  have h1 : 0 < m1.toNat := by by_contra h; exact h0 (Or.inl ((hz m1).mpr h))
  have h2 : 0 < m2.toNat := by by_contra h; exact h0 (Or.inr ((hz m2).mpr h))
  by_cases hc : gcd m1 m2 = 1
  · rw [ite_eq_left hc]
    have hcop := hg.mp hc
    obtain ⟨v1, v2, v3⟩ := crt_value_spec r1 m1 r2 m2 h1 h2 hcop
    simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨h1, h2, hcop, v1, v2, v3⟩
    · rintro ⟨-, -, -, x1, x2, x3⟩
      apply toNat_injective
      have e1 := (v2.trans x2.symm)
      have e2 := (v3.trans x3.symm)
      have := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨e1, e2⟩
      rw [Nat.ModEq, Nat.mod_eq_of_lt v1, Nat.mod_eq_of_lt x1] at this
      exact this
  · rw [ite_eq_right hc]
    simp only [reduceCtorEq, false_iff]
    rintro ⟨-, -, hcop, -⟩
    exact hc (hg.mpr hcop)

/-- `crt` is `none` exactly when the moduli are not nonzero and coprime. -/
theorem crt_eq_none_iff (r1 m1 r2 m2 : AzNat) :
    crt r1 m1 r2 m2 = none ↔
      ¬ (0 < m1.toNat ∧ 0 < m2.toNat ∧ Nat.Coprime m1.toNat m2.toNat) := by
  constructor
  · intro h ⟨h1, h2, hc⟩
    obtain ⟨v1, v2, v3⟩ := crt_value_spec r1 m1 r2 m2 h1 h2 hc
    have := (crt_eq_some_iff r1 m1 r2 m2 _).mpr ⟨h1, h2, hc, v1, v2, v3⟩
    rw [h] at this; cases this
  · intro h
    cases hx : crt r1 m1 r2 m2 with
    | none => rfl
    | some x =>
      obtain ⟨h1, h2, hc, -⟩ := (crt_eq_some_iff r1 m1 r2 m2 x).mp hx
      exact absurd ⟨h1, h2, hc⟩ h

end Azurite.AzNat
