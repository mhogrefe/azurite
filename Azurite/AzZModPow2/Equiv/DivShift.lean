/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzZModPow2.DivShift
public import Azurite.AzZModPow2.Equiv.Inv
public import Azurite.AzNat.Equiv.ShiftLeft
public import Azurite.AzNat.Equiv.ShiftRight
public import Azurite.AzNat.Equiv.TrailingZeros
public import Azurite.AzNat.Equiv.IsMultipleOfPow2
public import Azurite.AzNat.Equiv.Parity
public import Azurite.AzNat.Equiv.Mul.Dispatch

@[expose] public section

/-! # Correctness of `AzZModPow2.div?`, `AzZModPow2.shl`, `AzZModPow2.shr` -/

namespace Azurite.AzZModPow2

variable {k : ℕ}

theorem val_toNat_ofAzNat (n : AzNat) : (ofAzNat k n).val.toNat = n.toNat % 2 ^ k :=
  AzNat.toNat_modPow2 _ _

theorem val_toNat_mul (a b : AzZModPow2 k) :
    (a * b).val.toNat = a.val.toNat * b.val.toNat % 2 ^ k :=
  AzNat.toNat_mulDispatchModPow2 _ _ _

/-- `q y = x` in `AzZModPow2 k` is the congruence `q y ≡ x (mod 2^k)` of the residues. -/
theorem mul_eq_iff_modEq (q y x : AzZModPow2 k) :
    q * y = x ↔ q.val.toNat * y.val.toNat ≡ x.val.toNat [MOD 2 ^ k] := by
  rw [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, ← val_toNat_mul]
  exact ⟨fun h => by rw [h], fun h => ext (AzNat.toNat_injective h)⟩

/-! ### Shifts -/

/-- **`shl`**: `a 2^s mod 2^k` for `s ≥ 0`, `⌊a / 2^(−s)⌋` for `s < 0`. -/
theorem val_toNat_shl (a : AzZModPow2 k) (s : ℤ) :
    (shl a s).val.toNat = if 0 ≤ s then a.val.toNat * 2 ^ s.toNat % 2 ^ k
      else a.val.toNat / 2 ^ (-s).toNat := by
  unfold shl
  split_ifs with h1 h2
  · rw [val_toNat_ofAzNat, AzNat.toNat_zero, Nat.zero_mod, eq_comm]
    apply Nat.mod_eq_zero_of_dvd
    exact Dvd.dvd.mul_left (pow_dvd_pow 2 h2) _
  · rw [val_toNat_ofAzNat, AzNat.toNat_hShiftLeft, Nat.shiftLeft_eq]
  · show (a.val >>> (-s).toNat).toNat = _
    rw [AzNat.toNat_hShiftRight, Nat.shiftRight_eq_div_pow]

/-- **`shr`**: `⌊a / 2^s⌋` for `s ≥ 0`, `a 2^(−s) mod 2^k` for `s < 0`. -/
theorem val_toNat_shr (a : AzZModPow2 k) (s : ℤ) :
    (shr a s).val.toNat = if 0 ≤ s then a.val.toNat / 2 ^ s.toNat
      else a.val.toNat * 2 ^ (-s).toNat % 2 ^ k := by
  rw [shr, val_toNat_shl]
  by_cases h0 : s = 0
  · subst h0; simp [Nat.mod_eq_of_lt a.isLt]
  by_cases hs : 0 ≤ s
  · rw [ite_eq_right (by omega), ite_eq_left hs, neg_neg]
  · rw [ite_eq_left (by omega), ite_eq_right hs]

/-! ### Division -/

/-- `Q·2^s Y' ≡ X (mod 2^k)` iff `2^s ∣ X` and `Q Y' ≡ X/2^s (mod 2^(k−s))`. -/
theorem modEq_two_pow_iff {Q Y' X s k : ℕ} (hs : s ≤ k) :
    Q * (2 ^ s * Y') ≡ X [MOD 2 ^ k] ↔ 2 ^ s ∣ X ∧ Q * Y' ≡ X / 2 ^ s [MOD 2 ^ (k - s)] := by
  have hk : 2 ^ k = 2 ^ s * 2 ^ (k - s) := by rw [← pow_add]; congr 1; omega
  have h0 : (2 : ℕ) ^ s ≠ 0 := by positivity
  constructor
  · intro h
    have hd : 2 ^ s ∣ X := by
      have h1 := (Nat.ModEq.of_mul_right (2 ^ (k - s)) (hk ▸ h))
      have h2 : 2 ^ s ∣ Q * (2 ^ s * Y') := Dvd.intro (Q * Y') (by ring)
      exact (Nat.ModEq.dvd_iff h1 (dvd_refl _)).mp h2
    obtain ⟨X', rfl⟩ := hd
    refine ⟨dvd_mul_right _ _, ?_⟩
    rw [Nat.mul_div_cancel_left _ (by positivity)]
    rw [hk, show Q * (2 ^ s * Y') = 2 ^ s * (Q * Y') by ring] at h
    exact Nat.ModEq.mul_left_cancel' h0 h
  · rintro ⟨⟨X', rfl⟩, h⟩
    rw [Nat.mul_div_cancel_left _ (by positivity)] at h
    rw [hk, show Q * (2 ^ s * Y') = 2 ^ s * (Q * Y') by ring]
    exact Nat.ModEq.mul_left' _ h

/-- With `Y' I ≡ 1 (mod n)`: `Q Y' ≡ X' ↔ Q ≡ X' I`. -/
theorem modEq_mul_inv_iff {Q Y' X' I n : ℕ} (hI : Y' * I ≡ 1 [MOD n]) :
    Q * Y' ≡ X' [MOD n] ↔ Q ≡ X' * I [MOD n] := by
  constructor
  · intro h
    calc Q = Q * 1 := (mul_one Q).symm
      _ ≡ Q * (Y' * I) [MOD n] := (Nat.ModEq.mul_left Q hI).symm
      _ = Q * Y' * I := by ring
      _ ≡ X' * I [MOD n] := h.mul_right I
  · intro h
    calc Q * Y' ≡ X' * I * Y' [MOD n] := h.mul_right Y'
      _ = X' * (Y' * I) := by ring
      _ ≡ X' * 1 [MOD n] := Nat.ModEq.mul_left X' hI
      _ = X' := mul_one X'

/-- The two properties of a `div?` result: a quotient, and the least one. -/
def IsLeastQuot (x y q : AzZModPow2 k) : Prop :=
  q * y = x ∧ ∀ q' : AzZModPow2 k, q' * y = x → q.val.toNat ≤ q'.val.toNat

/-- **`div?` is correct**: a result is the least quotient, and `none` means there is none. -/
theorem div?_spec (x y : AzZModPow2 k) :
    (∀ q, div? x y = some q → IsLeastQuot x y q) ∧ (div? x y = none → ¬ ∃ q, q * y = x) := by
  set X := x.val.toNat with hX
  set Y := y.val.toNat with hY
  have hXlt : X < 2 ^ k := x.isLt
  have hYlt : Y < 2 ^ k := y.isLt
  unfold div?
  by_cases hy0 : Y = 0
  · -- `y = 0`
    have hyv : y.val = 0 := AzNat.toNat_injective (by rw [AzNat.toNat_zero]; exact hy0)
    have ht : y.val.trailingZeros = none := by rw [hyv]; exact AzNat.trailingZeros_zero
    rw [ht]
    have hsol : ∀ q : AzZModPow2 k, q * y = x ↔ X = 0 := by
      intro q
      rw [mul_eq_iff_modEq, ← hY, hy0, mul_zero, Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hXlt,
        eq_comm]
    by_cases hx0 : x.val.limbs.size = 0
    · have hX0 : X = 0 := (AzNat.toNat_eq_zero_iff _).mpr hx0
      rw [ite_eq_left hx0]
      refine ⟨fun q hq => ?_, fun h => by cases h⟩
      cases hq
      refine ⟨(hsol _).mpr hX0, fun q' _ => ?_⟩
      rw [val_toNat_ofAzNat, AzNat.toNat_zero, Nat.zero_mod]; exact Nat.zero_le _
    · have hX0 : X ≠ 0 := fun h => hx0 ((AzNat.toNat_eq_zero_iff _).mp h)
      rw [ite_eq_right hx0]
      refine ⟨fun q hq => (by cases hq), fun _ hex => ?_⟩
      obtain ⟨q, hq⟩ := hex
      exact hX0 ((hsol q).mp hq)
  · -- `y ≠ 0`, `s` trailing zeros
    have hyne : y.val ≠ 0 := fun h => hy0 (by rw [hY, h, AzNat.toNat_zero])
    rw [AzNat.trailingZeros_eq_padicValNat _ hyne]
    set s := multiplicity 2 Y with hs
    have hf : FiniteMultiplicity 2 Y :=
      Nat.finiteMultiplicity_iff.mpr ⟨by norm_num, Nat.pos_of_ne_zero hy0⟩
    obtain ⟨Y', hYY'⟩ := pow_multiplicity_dvd 2 Y
    rw [← hs] at hYY'
    have hY'odd : ¬ 2 ∣ Y' := by
      rintro ⟨c, hc⟩
      have h2 : 2 ^ (s + 1) ∣ Y := ⟨c, by rw [hYY', hc]; ring⟩
      exact hf.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _) h2
    have hsk : s < k := by
      by_contra hc
      have : 2 ^ k ≤ Y := by
        have h1 : 2 ^ k ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 0 < Y' := Nat.pos_of_ne_zero (by rintro rfl; simp at hY'odd)
        rw [hYY']; nlinarith
      omega
    have hY'eq : (y.val >>> s).toNat = Y' := by
      rw [AzNat.toNat_hShiftRight, Nat.shiftRight_eq_div_pow, ← hY, hYY',
        Nat.mul_div_cancel_left _ (by positivity)]
    have hsol : ∀ Q : ℕ, Q * Y ≡ X [MOD 2 ^ k] ↔
        2 ^ s ∣ X ∧ Q * Y' ≡ X / 2 ^ s [MOD 2 ^ (k - s)] := fun Q => by
      rw [hYY']; exact modEq_two_pow_iff hsk.le
    simp only [AzNat.isMultipleOfPow2_eq]
    by_cases hd : 2 ^ s ∣ X
    · rw [ite_eq_left (by simpa using hd)]
      set yo : AzZModPow2 (k - s) := ofAzNat (k - s) (y.val >>> s) with hyo
      have hyov : yo.val.toNat = Y' % 2 ^ (k - s) := by rw [hyo, val_toNat_ofAzNat, hY'eq]
      have hodd : yo.isOdd = true := by
        rw [isOdd_iff, hyov, Nat.odd_iff]
        have h2 : 2 ∣ 2 ^ (k - s) := dvd_pow_self 2 (by omega)
        rw [Nat.mod_mod_of_dvd _ h2]
        omega
      rw [dite_eq_left hodd]
      set I := (yo.invOdd hodd).val.toNat with hI
      have hinv : Y' * I ≡ 1 [MOD 2 ^ (k - s)] := by
        have h := congrArg (fun z : AzZModPow2 (k - s) => z.val.toNat) (mul_invOdd yo hodd)
        simp only [val_toNat_mul, hyov] at h
        have h1 : (1 : AzZModPow2 (k - s)).val.toNat = 1 % 2 ^ (k - s) := by
          show (ofAzNat (k - s) 1).val.toNat = _
          rw [val_toNat_ofAzNat, AzNat.toNat_one]
        rw [h1] at h
        exact ((Nat.mod_modEq Y' _).mul_right I).symm.trans h
      set X' := X / 2 ^ s with hX'
      have hX'eq : (x.val >>> s).toNat = X' := by
        rw [AzNat.toNat_hShiftRight, Nat.shiftRight_eq_div_pow]
      set r := X' * I % 2 ^ (k - s) with hr
      have hrv : (ofAzNat (k - s) ((x.val >>> s) * (yo.invOdd hodd).val)).val.toNat = r := by
        rw [val_toNat_ofAzNat, AzNat.toNat_mul, hX'eq]
      -- every quotient is `≡ r (mod 2^(k−s))`
      have hiff : ∀ q : AzZModPow2 k, q * y = x ↔ q.val.toNat ≡ r [MOD 2 ^ (k - s)] := by
        intro q
        rw [mul_eq_iff_modEq, ← hY, ← hX, hsol, and_iff_right hd, modEq_mul_inv_iff hinv]
        exact ⟨fun h => h.trans (Nat.mod_modEq _ _).symm, fun h => h.trans (Nat.mod_modEq _ _)⟩
      refine ⟨fun q hq => ?_, fun h => by cases h⟩
      cases hq
      have hrlt : r < 2 ^ (k - s) := Nat.mod_lt _ (by positivity)
      refine ⟨(hiff _).mpr ?_, fun q' hq' => ?_⟩
      · show (ofAzNat (k - s) ((x.val >>> s) * (yo.invOdd hodd).val)).val.toNat ≡ r [MOD _]
        rw [hrv]
      · have h := (hiff q').mp hq'
        show (ofAzNat (k - s) ((x.val >>> s) * (yo.invOdd hodd).val)).val.toNat ≤ _
        rw [hrv]
        have : q'.val.toNat % 2 ^ (k - s) = r := by
          rw [Nat.ModEq, Nat.mod_eq_of_lt hrlt] at h; exact h
        rw [← this]; exact Nat.mod_le _ _
    · rw [ite_eq_right (by simpa using hd)]
      refine ⟨fun q hq => (by cases hq), fun _ hex => ?_⟩
      obtain ⟨q, hq⟩ := hex
      exact hd ((hsol _).mp ((mul_eq_iff_modEq _ _ _).mp hq)).1

/-- **`div?` is the least quotient.** -/
theorem div?_eq_some_iff (x y q : AzZModPow2 k) :
    div? x y = some q ↔ q * y = x ∧ ∀ q' : AzZModPow2 k, q' * y = x → q.val.toNat ≤ q'.val.toNat := by
  obtain ⟨h1, h2⟩ := div?_spec x y
  constructor
  · exact h1 q
  · rintro ⟨hq, hmin⟩
    cases hd : div? x y with
    | none => exact absurd ⟨q, hq⟩ (h2 hd)
    | some q0 =>
      obtain ⟨hq0, hmin0⟩ := h1 q0 hd
      exact congrArg some (ext (AzNat.toNat_injective (le_antisymm (hmin0 q hq) (hmin q0 hq0))))

/-- `div?` fails exactly when there is no quotient (`x ≠ 0` and `y = 0`, or `2^s ∤ x`). -/
theorem div?_eq_none_iff (x y : AzZModPow2 k) : div? x y = none ↔ ¬ ∃ q, q * y = x := by
  obtain ⟨h1, h2⟩ := div?_spec x y
  refine ⟨h2, fun h => ?_⟩
  cases hd : div? x y with
  | none => rfl
  | some q => exact absurd ⟨q, (h1 q hd).1⟩ h

end Azurite.AzZModPow2
