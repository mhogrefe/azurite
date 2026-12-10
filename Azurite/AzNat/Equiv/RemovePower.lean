/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.RemovePower
public import Azurite.AzNat.Equiv.Div.DivMod
public import Azurite.AzNat.Equiv.Mul.Dispatch
public import Azurite.AzNat.Equiv.Size
public import Mathlib.RingTheory.Multiplicity

@[expose] public section

/-!
# Correctness of `removePower`

* `removePower_eq_none_iff`: `none` exactly for `f ≤ 1`;
* `removePower_spec`: for `f ≥ 2` and `n ≠ 0` the result `(q, k)` has `n = f^k · q` with
  `f ∤ q`; for `n = 0` it is `(0, 0)`;
* `removePower_snd_eq_multiplicity`: `k` is Mathlib's `multiplicity f n`.
-/

namespace Azurite.AzNat

lemma divMod_snd_eq_zero_iff (U V : AzNat) (hV : V.toNat ≠ 0) :
    (divMod U V).2.limbs.size = 0 ↔ V.toNat ∣ U.toNat := by
  obtain ⟨h1, h2⟩ := divMod_toNat U V
  rw [← toNat_eq_zero_iff]
  constructor
  · intro h
    rw [h, Nat.add_zero] at h1
    exact ⟨_, by rw [← h1, Nat.mul_comm]⟩
  · rintro ⟨c, hc⟩
    have hlt := h2 hV
    have : U.toNat % V.toNat = (divMod U V).2.toNat := by
      rw [← h1, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [← this, hc, Nat.mul_mod_right]

lemma removePowerAux_spec (fuel : Nat) : ∀ f n : AzNat, 2 ≤ f.toNat → 0 < n.toNat →
    n.toNat < 2 ^ fuel →
    n.toNat = f.toNat ^ (removePowerAux f n fuel).2 * (removePowerAux f n fuel).1.toNat ∧
      ¬ f.toNat ∣ (removePowerAux f n fuel).1.toNat := by
  induction fuel with
  | zero => intro f n _ hn hlt; simp at hlt; omega
  | succ fuel ih =>
    intro f n hf hn hlt
    have hf0 : f.toNat ≠ 0 := by omega
    obtain ⟨hqr, _⟩ := divMod_toNat n f
    by_cases hd : f.toNat ∣ n.toNat
    · have hr : (divMod n f).2.limbs.size = 0 := (divMod_snd_eq_zero_iff n f hf0).mpr hd
      have hr0 : (divMod n f).2.toNat = 0 := (toNat_eq_zero_iff _).mpr hr
      rw [hr0, Nat.add_zero] at hqr
      set q := (divMod n f).1 with hq_def
      have hqpos : 0 < q.toNat := by
        rcases Nat.eq_zero_or_pos q.toNat with h | h
        · rw [h, Nat.zero_mul] at hqr; omega
        · exact h
      have hqlt : q.toNat < 2 ^ fuel := by
        have : q.toNat * 2 ≤ q.toNat * f.toNat := Nat.mul_le_mul_left _ hf
        rw [pow_succ] at hlt
        omega
      have hff : 2 ≤ (f * f).toNat := by
        rw [toNat_mul]; nlinarith
      obtain ⟨hk, hndvd⟩ := ih (f * f) q hff hqpos hqlt
      set rk := removePowerAux (f * f) q fuel with hrk
      rw [toNat_mul] at hk hndvd
      obtain ⟨hqr2, hlt2⟩ := divMod_toNat rk.1 f
      have hlt2 := hlt2 hf0
      have hunf : removePowerAux f n (fuel + 1) =
          if (divMod rk.1 f).2.limbs.size = 0 then ((divMod rk.1 f).1, 2 * rk.2 + 2)
          else (rk.1, 2 * rk.2 + 1) := by
        rw [removePowerAux]
        exact ite_eq_left_of_eq_true _ _ (eq_true hr)
      rw [hunf]
      by_cases hd2 : f.toNat ∣ rk.1.toNat
      · have hr2 := (divMod_snd_eq_zero_iff rk.1 f hf0).mpr hd2
        rw [ite_eq_left_of_eq_true _ _ (eq_true hr2)]
        have hr20 : (divMod rk.1 f).2.toNat = 0 := (toNat_eq_zero_iff _).mpr hr2
        rw [hr20, Nat.add_zero] at hqr2
        refine ⟨?_, fun ⟨c, hc⟩ => hndvd ⟨c, ?_⟩⟩
        · rw [← hqr, hk, ← hqr2, ← pow_two, ← pow_mul]
          ring
        · rw [← hqr2, hc]; ring
      · have hr2 : ¬ (divMod rk.1 f).2.limbs.size = 0 :=
          fun h => hd2 ((divMod_snd_eq_zero_iff rk.1 f hf0).mp h)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hr2)]
        refine ⟨?_, hd2⟩
        rw [← hqr, hk, ← pow_two, ← pow_mul]
        ring
    · have hr : ¬ (divMod n f).2.limbs.size = 0 :=
        fun h => hd ((divMod_snd_eq_zero_iff n f hf0).mp h)
      have hunf : removePowerAux f n (fuel + 1) = (n, 0) := by
        rw [removePowerAux]
        exact ite_eq_right_of_eq_false _ _ (eq_false hr)
      rw [hunf]
      exact ⟨by simp, hd⟩

theorem removePower_eq_none_iff (n f : AzNat) : removePower n f = none ↔ f.toNat ≤ 1 := by
  have hs : f.size ≤ 1 ↔ f.toNat ≤ 1 := by
    rw [← size_toNat, Nat.size_le]; omega
  unfold removePower
  by_cases h : f.size ≤ 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    exact ⟨fun _ => hs.mp h, fun _ => rfl⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    constructor
    · intro h'
      split at h' <;> cases h'
    · intro h'; exact absurd (hs.mpr h') h

/-- For `f ≥ 2` the result is `(q, k)` with `n = f^k · q` and `f ∤ q` when `n ≠ 0`, and
`(0, 0)` when `n = 0`. -/
theorem removePower_spec (n f : AzNat) (hf : 2 ≤ f.toNat) :
    ∃ q k, removePower n f = some (q, k) ∧
      (n.toNat = 0 → q.toNat = 0 ∧ k = 0) ∧
      (n.toNat ≠ 0 → n.toNat = f.toNat ^ k * q.toNat ∧ ¬ f.toNat ∣ q.toNat) := by
  have hs : ¬ f.size ≤ 1 := by
    rw [← size_toNat, Nat.size_le]; omega
  unfold removePower
  rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
  by_cases hn : n.limbs.size = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hn)]
    have hn0 : n.toNat = 0 := (toNat_eq_zero_iff n).mpr hn
    exact ⟨0, 0, rfl, fun _ => ⟨rfl, rfl⟩, fun h => absurd hn0 h⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hn)]
    have hn0 : n.toNat ≠ 0 := fun h => hn ((toNat_eq_zero_iff n).mp h)
    refine ⟨_, _, rfl, fun h => absurd h hn0, fun _ => ?_⟩
    apply removePowerAux_spec _ _ _ hf (Nat.pos_of_ne_zero hn0)
    rw [← size_toNat]
    exact Nat.lt_size_self _

/-- The exponent is the multiplicity of `f` in `n` (for `n ≠ 0`, `f ≥ 2`). -/
theorem removePower_snd_eq_multiplicity (n f : AzNat) (hf : 2 ≤ f.toNat) (hn : n.toNat ≠ 0)
    {q : AzNat} {k : Nat} (h : removePower n f = some (q, k)) :
    k = multiplicity f.toNat n.toNat := by
  obtain ⟨q', k', h', _, hspec⟩ := removePower_spec n f hf
  rw [h] at h'
  cases h'
  obtain ⟨heq, hndvd⟩ := hspec hn
  symm
  apply multiplicity_eq_of_dvd_of_not_dvd
  · exact ⟨q.toNat, heq⟩
  · rintro ⟨c, hc⟩
    apply hndvd
    refine ⟨c, ?_⟩
    have hpos : 0 < f.toNat ^ k := Nat.pow_pos (by omega)
    rw [heq, pow_succ, Nat.mul_assoc] at hc
    exact Nat.eq_of_mul_eq_mul_left hpos hc

end Azurite.AzNat
