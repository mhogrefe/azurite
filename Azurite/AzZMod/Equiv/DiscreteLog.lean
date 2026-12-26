/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzZMod.DiscreteLog
public import Azurite.AzZMod.Equiv.RingEquiv
public import Azurite.AzZMod.Equiv.DivShift
public import Azurite.Algorithm.Equiv.DiscreteLog
public import Azurite.AzNat.Equiv.Factor.Totient
public import Azurite.AzNat.Equiv.Compare
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-!
# Correctness of `AzZMod.discreteLog`

`discreteLog_eq_some_iff`: `discreteLog b a = some x` exactly when `aˣ = b` and every `y` with
`aʸ = b` has `x ≤ y`; `discreteLog_eq_none_iff`: `none` exactly when no power of `a` is `b`.
-/

namespace Azurite.AzZMod

variable {m : AzNat}

/-- `aˣ = b` is the congruence `Aˣ ≡ B (mod m)` of the residues. -/
theorem pow_eq_iff_modEq [NeZero m.toNat] (a b : AzZMod m) (x : ℕ) :
    a ^ x = b ↔ a.val.toNat ^ x ≡ b.val.toNat [MOD m.toNat] := by
  rw [← ZMod.natCast_eq_natCast_iff, ← toZMod_injective.eq_iff]
  have hp : toZMod (a ^ x) = toZMod a ^ x := map_pow (ringEquivZMod (m := m)) a x
  rw [hp]
  push_cast; rfl

theorem powA_eq [NeZero m.toNat] (x : AzZMod m) (n : AzNat) : powA x n = x ^ n.toNat :=
  powAzNat_eq_pow x n

/-! ### The split `m = m₁ m₂` -/

theorem split_spec (a : AzNat) {M : ℕ} :
    ∀ (k : ℕ) (m1 m2 : AzNat) (t : ℕ), m2.toNat = k → m1.toNat * m2.toNat = M →
      m1.toNat ∣ a.toNat ^ t → 0 < m2.toNat →
      let r := split a m1 m2 t
      r.1.toNat * r.2.1.toNat = M ∧ r.1.toNat ∣ a.toNat ^ r.2.2 ∧ 0 < r.2.1.toNat ∧
        Nat.gcd r.2.1.toNat a.toNat = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro m1 m2 t hk hM hdvd hpos
    rw [split]
    have hgdvd : (AzNat.gcd m2 a).toNat ∣ m2.toNat := by
      rw [AzNat.toNat_gcd]; exact Nat.gcd_dvd_left _ _
    have hgdvda : (AzNat.gcd m2 a).toNat ∣ a.toNat := by
      rw [AzNat.toNat_gcd]; exact Nat.gcd_dvd_right _ _
    have hsz : m2.limbs.size ≠ 0 := fun h => by
      rw [← AzNat.toNat_eq_zero_iff] at h; omega
    split_ifs with h
    · have hg1 : (AzNat.gcd m2 a).toNat ≠ 1 := fun h1 =>
        h.1 (AzNat.toNat_injective (by rw [h1, AzNat.toNat_one]))
      have hg0 : (AzNat.gcd m2 a).toNat ≠ 0 := fun h0 => by
        rw [h0] at hgdvd; exact hpos.ne' (Nat.eq_zero_of_zero_dvd hgdvd)
      have hdiv : (m2 / AzNat.gcd m2 a).toNat = m2.toNat / (AzNat.gcd m2 a).toNat :=
        AzNat.toNat_div _ _
      refine ih _ (by rw [hk.symm, hdiv]; exact Nat.div_lt_self hpos (by omega)) _ _ _ rfl ?_ ?_ ?_
      · rw [AzNat.toNat_mul, hdiv, mul_assoc, Nat.mul_div_cancel' hgdvd, hM]
      · rw [AzNat.toNat_mul, pow_succ]; exact Nat.mul_dvd_mul hdvd hgdvda
      · rw [hdiv]; exact Nat.div_pos (Nat.le_of_dvd hpos hgdvd) (by omega)
    · have hg : AzNat.gcd m2 a = 1 := by
        by_contra hc; exact h ⟨hc, hsz⟩
      refine ⟨hM, hdvd, hpos, ?_⟩
      rw [← AzNat.toNat_gcd, hg, AzNat.toNat_one]

/-! ### The brute-force search -/

theorem bruteLog_spec [NeZero m.toNat] (b a : AzZMod m) :
    ∀ (k x : ℕ) (p : AzZMod m), p = a ^ x → (∀ y < x, a ^ y ≠ b) →
      (∀ r, bruteLog b a k x p = some r → a ^ r = b ∧ ∀ y < r, a ^ y ≠ b) ∧
        (bruteLog b a k x p = none → ∀ y < x + k, a ^ y ≠ b)
  | 0, x, p, _, hlt => ⟨fun r h => (by cases h), fun _ y hy => hlt y (by omega)⟩
  | k + 1, x, p, hp, hlt => by
    unfold bruteLog
    by_cases hb : p = b
    · rw [ite_eq_left hb]
      exact ⟨fun r h => (by cases h; exact ⟨hp ▸ hb, hlt⟩), fun h => (by cases h)⟩
    · rw [ite_eq_right hb]
      have hlt' : ∀ y < x + 1, a ^ y ≠ b := fun y hy hy' => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hy with h | rfl
        · exact hlt y h hy'
        · exact hb (hp.trans hy')
      have := bruteLog_spec b a k (x + 1) (p * a) (by rw [hp, pow_succ]) hlt'
      exact ⟨this.1, fun h y hy => this.2 h y (by omega)⟩

/-! ### Lifting to `x ≥ t` -/

theorem liftLog_nat {x0 n t : ℕ} (hx0 : x0 < n) :
    let r := if t ≤ x0 then x0 else x0 + (t - x0 + n - 1) / n * n
    t ≤ r ∧ r ≡ x0 [MOD n] ∧ ∀ y, t ≤ y → y ≡ x0 [MOD n] → r ≤ y := by
  intro r
  have hn : 0 < n := by omega
  -- every `y ≡ x0` is `x0 + j n`
  have hform : ∀ y, y ≡ x0 [MOD n] → ∃ j, y = x0 + j * n := fun y hy => by
    have h1 : y % n = x0 := by rw [Nat.ModEq, Nat.mod_eq_of_lt hx0] at hy; exact hy
    exact ⟨y / n, by have := Nat.mod_add_div y n; rw [h1] at this; linarith⟩
  by_cases ht : t ≤ x0
  · simp only [r, ite_eq_left ht]
    refine ⟨ht, rfl, fun y _ hy => ?_⟩
    obtain ⟨j, rfl⟩ := hform y hy
    omega
  · simp only [r, ite_eq_right ht]
    set D := t - x0 with hD
    set c := (D + n - 1) / n with hc
    have hcD : D ≤ c * n := by
      have h1 := Nat.mod_add_div (D + n - 1) n
      have h2 := Nat.mod_lt (D + n - 1) hn
      rw [← hc, mul_comm] at h1
      omega
    refine ⟨by omega, ?_, fun y hty hy => ?_⟩
    · exact ((Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr (by
        rw [Nat.add_sub_cancel_left]; exact Dvd.intro_left c rfl)).symm
    · obtain ⟨j, rfl⟩ := hform y hy
      have hjD : D ≤ j * n := by omega
      have hcj : c ≤ j := by
        have : (D + n - 1) / n < j + 1 := by
          rw [Nat.div_lt_iff_lt_mul hn, add_mul, one_mul]; omega
        omega
      have := Nat.mul_le_mul_right n hcj
      omega

theorem toNat_liftLog (x0 n t : AzNat) :
    (liftLog x0 n t).toNat = if t.toNat ≤ x0.toNat then x0.toNat
      else x0.toNat + (t.toNat - x0.toNat + n.toNat - 1) / n.toNat * n.toNat := by
  unfold liftLog
  by_cases h : t ≤ x0
  · rw [ite_eq_left h, ite_eq_left ((AzNat.le_iff_toNat_le _ _).mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((AzNat.le_iff_toNat_le _ _).mpr h'))]
    rw [AzNat.toNat_add, AzNat.toNat_mul, AzNat.toNat_div, AzNat.toNat_sub, AzNat.toNat_add,
      AzNat.toNat_sub, AzNat.toNat_one]

/-! ### The invertible case -/

/-- `a^φ(m) = 1` for `a` coprime to `m`. -/
theorem pow_totient_eq_one [NeZero m.toNat] (a : AzZMod m)
    (h : Nat.Coprime a.val.toNat m.toNat) : a ^ (AzNat.totient m).toNat = 1 := by
  apply toZMod_injective
  rw [AzNat.toNat_totient, ← ringEquivZMod_apply, map_pow, ringEquivZMod_apply, toZMod_one]
  have hu := ZMod.pow_totient (ZMod.unitOfCoprime a.val.toNat h)
  have := congrArg Units.val hu
  rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at this
  exact this

/-- **The invertible case**: for `a` coprime to `m`, a result `(x, n)` has `n` the order of `a`,
`aˣ = b`, `x < n`, and the solutions are exactly the `y ≡ x (mod n)`; `none` means there is none. -/
theorem invertibleLog_spec [NeZero m.toNat] (b a : AzZMod m)
    (h : Nat.Coprime a.val.toNat m.toNat) :
    (∀ x n, invertibleLog b a = some (x, n) →
      0 < n.toNat ∧ x.toNat < n.toNat ∧ ∀ y, a ^ y = b ↔ y ≡ x.toNat [MOD n.toNat]) ∧
    (invertibleLog b a = none → ∀ y, a ^ y ≠ b) := by
  have hm : 0 < m.toNat := Nat.pos_of_ne_zero (NeZero.ne _)
  set N := AzNat.totient m with hNdef
  have hN0 : 0 < N.toNat := by rw [hNdef, AzNat.toNat_totient]; exact Nat.totient_pos.mpr hm
  have hN : a ^ N.toNat = 1 := pow_totient_eq_one a h
  obtain ⟨hord, hL⟩ := DiscreteLog.order_spec powA powA_eq (fN := AzNat.factor N) hN hN0
    (DiscreteLog.isFact_factor N hN0.ne')
  set ord := DiscreteLog.order powA a N (AzNat.factor N) with hord_def
  have hn0 : 0 < ord.1.toNat := by
    rw [hord]; exact (DiscreteLog.isOfFinOrder_of_pow_eq_one hN0 hN).orderOf_pos
  unfold invertibleLog
  dsimp only
  constructor
  · intro x n hx
    obtain ⟨x', hx', hxx⟩ := Option.map_eq_some_iff.mp hx
    simp only [Prod.mk.injEq] at hxx
    obtain ⟨rfl, rfl⟩ := hxx
    obtain ⟨-, hlt, hall⟩ := DiscreteLog.invLog_least powA powA_eq hord.symm hn0 hx'
    exact ⟨hn0, hlt, hall⟩
  · intro hnone y hy
    rw [Option.map_eq_none_iff] at hnone
    have := DiscreteLog.invLog_complete powA powA_eq hord.symm hn0 hL ⟨y, hy⟩
    rw [hnone] at this
    cases this

/-! ### The tail `x ≥ t` -/

/-- **The tail**: for `a` coprime to `m₂`, `tailLog` returns the least `x ≥ t` with
`Aˣ ≡ B (mod m₂)`, and `none` when there is no solution at all. -/
theorem tailLog_spec (b a m2 : AzNat) (t : ℕ) (h : ¬ m2.limbs.size = 0)
    (hcop : Nat.Coprime a.toNat m2.toNat) :
    (∀ x, tailLog b a m2 t h = some x → t ≤ x.toNat ∧
      a.toNat ^ x.toNat ≡ b.toNat [MOD m2.toNat] ∧
      ∀ y, t ≤ y → a.toNat ^ y ≡ b.toNat [MOD m2.toNat] → x.toNat ≤ y) ∧
    (tailLog b a m2 t h = none → ∀ y, ¬ a.toNat ^ y ≡ b.toNat [MOD m2.toNat]) := by
  have : NeZero m2.toNat := ⟨fun h0 => h ((AzNat.toNat_eq_zero_iff _).mp h0)⟩
  set a2 : AzZMod m2 := ofAzNat m2 a with ha2
  set b2 : AzZMod m2 := ofAzNat m2 b with hb2
  have ha2v : a2.val.toNat = a.toNat % m2.toNat := by rw [ha2]; exact AzNat.toNat_mod _ _
  have hb2v : b2.val.toNat = b.toNat % m2.toNat := by rw [hb2]; exact AzNat.toNat_mod _ _
  have hcop2 : Nat.Coprime a2.val.toNat m2.toNat := by
    rw [ha2v]; exact (ZMod.coprime_mod_iff_coprime _ _).mpr hcop
  have h2 : ∀ y, a2 ^ y = b2 ↔ a.toNat ^ y ≡ b.toNat [MOD m2.toNat] := fun y => by
    rw [pow_eq_iff_modEq, ha2v, hb2v]
    have key : (a.toNat % m2.toNat) ^ y ≡ a.toNat ^ y [MOD m2.toNat] := (Nat.mod_modEq _ _).pow y
    exact ⟨fun h => key.symm.trans (h.trans (Nat.mod_modEq _ _)),
      fun h => key.trans (h.trans (Nat.mod_modEq _ _).symm)⟩
  obtain ⟨hinvs, hinvn⟩ := invertibleLog_spec b2 a2 hcop2
  unfold tailLog
  rw [← ha2, ← hb2]
  cases hiv : invertibleLog b2 a2 with
  | none =>
    exact ⟨fun x hx => (by cases hx), fun _ y hy => hinvn hiv y ((h2 y).mpr hy)⟩
  | some p =>
    obtain ⟨x0, n⟩ := p
    obtain ⟨hn0, hx0, hall⟩ := hinvs x0 n hiv
    refine ⟨fun x hx => ?_, fun h => (by cases h)⟩
    cases hx
    obtain ⟨l1, l2, l3⟩ := liftLog_nat (t := t) hx0
    rw [toNat_liftLog, AzNat.toNat_ofNat]
    exact ⟨l1, (h2 _).mp ((hall _).mpr l2), fun y hy hsol => l3 y hy ((hall y).mp ((h2 y).mpr hsol))⟩

/-! ### The discrete logarithm -/

/-- **`discreteLog` is correct**: a result is the least exponent, and `none` means no power of `a`
is `b`. -/
theorem discreteLog_spec [NeZero m.toNat] (b a : AzZMod m) :
    (∀ x, discreteLog b a = some x → a ^ x.toNat = b ∧ ∀ y, a ^ y = b → x.toNat ≤ y) ∧
      (discreteLog b a = none → ∀ y, a ^ y ≠ b) := by
  have hm : 0 < m.toNat := Nat.pos_of_ne_zero (NeZero.ne _)
  obtain ⟨hM, hdvd, hpos, hgcd⟩ := split_spec a.val m.toNat 1 m 0 rfl
    (by rw [AzNat.toNat_one, one_mul]) (by rw [AzNat.toNat_one, pow_zero]) hm
  unfold discreteLog
  dsimp only
  generalize split a.val 1 m 0 = sp at *
  obtain ⟨m1, m2, t⟩ := sp
  simp only at hM hdvd hpos hgcd ⊢
  set A := a.val.toNat with hA
  set B := b.val.toNat with hB
  -- `m₁` and `m₂` are coprime
  have hcop : Nat.Coprime m1.toNat m2.toNat := by
    have h1 : Nat.Coprime m2.toNat (A ^ t) := Nat.Coprime.pow_right _ hgcd
    exact (Nat.Coprime.coprime_dvd_right hdvd h1).symm
  -- for `x ≥ t`: `aˣ = b ↔ m₁ ∣ B ∧ Aˣ ≡ B (mod m₂)`
  have hbig : ∀ x, t ≤ x → (a ^ x = b ↔ m1.toNat ∣ B ∧ A ^ x ≡ B [MOD m2.toNat]) := by
    intro x hx
    rw [pow_eq_iff_modEq, ← hM, ← Nat.modEq_and_modEq_iff_modEq_mul hcop]
    have h0 : A ^ x ≡ 0 [MOD m1.toNat] :=
      Nat.modEq_zero_iff_dvd.mpr (hdvd.trans (pow_dvd_pow A hx))
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Nat.modEq_zero_iff_dvd.mp (h0.symm.trans h1).symm, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h0.trans (Nat.modEq_zero_iff_dvd.mpr h1).symm, h2⟩
  -- brute force below `t`
  have hbr := bruteLog_spec b a t 0 1 (pow_zero a).symm (fun y hy => by omega)
  cases hbl : bruteLog b a t 0 1 with
  | some r =>
    obtain ⟨hr, hmin⟩ := hbr.1 r hbl
    refine ⟨fun x hx => ?_, fun h => (by cases h)⟩
    cases hx
    rw [AzNat.toNat_ofNat]
    refine ⟨hr, fun y hy => ?_⟩
    by_contra hc
    exact hmin y (by omega) hy
  | none =>
    have hsmall : ∀ y < t, a ^ y ≠ b := fun y hy => hbr.2 hbl y (by omega)
    simp only
    by_cases hd : (b.val % m1).limbs.size ≠ 0
    · rw [ite_eq_left hd]
      refine ⟨fun x hx => (by cases hx), fun _ y hy => ?_⟩
      rcases Nat.lt_or_ge y t with hyt | hyt
      · exact hsmall y hyt hy
      · have := ((hbig y hyt).mp hy).1
        apply hd
        rw [← AzNat.toNat_eq_zero_iff, AzNat.toNat_mod]
        exact Nat.mod_eq_zero_of_dvd this
    · rw [ite_eq_right hd]
      have hm1B : m1.toNat ∣ B := by
        push Not at hd
        rw [← AzNat.toNat_eq_zero_iff, AzNat.toNat_mod] at hd
        exact Nat.dvd_of_mod_eq_zero hd
      have hsz : ¬ m2.limbs.size = 0 := fun h => by
        rw [← AzNat.toNat_eq_zero_iff] at h; omega
      rw [dite_eq_right hsz]
      obtain ⟨ht1, ht2⟩ := tailLog_spec b.val a.val m2 t hsz (Nat.Coprime.symm hgcd)
      refine ⟨fun x hx => ?_, fun hn y hy => ?_⟩
      · obtain ⟨hxt, hxs, hxmin⟩ := ht1 x hx
        refine ⟨(hbig _ hxt).mpr ⟨hm1B, hxs⟩, fun y hy => ?_⟩
        rcases Nat.lt_or_ge y t with hyt | hyt
        · exact absurd hy (hsmall y hyt)
        · exact hxmin y hyt ((hbig y hyt).mp hy).2
      · rcases Nat.lt_or_ge y t with hyt | hyt
        · exact hsmall y hyt hy
        · exact ht2 hn y ((hbig y hyt).mp hy).2

/-- **The discrete logarithm is the least exponent.** -/
theorem discreteLog_eq_some_iff [NeZero m.toNat] (b a : AzZMod m) (x : AzNat) :
    discreteLog b a = some x ↔ a ^ x.toNat = b ∧ ∀ y, a ^ y = b → x.toNat ≤ y := by
  obtain ⟨h1, h2⟩ := discreteLog_spec b a
  refine ⟨h1 x, fun ⟨hx, hmin⟩ => ?_⟩
  cases hd : discreteLog b a with
  | none => exact absurd hx (h2 hd _)
  | some x' =>
    obtain ⟨hx', hmin'⟩ := h1 x' hd
    exact congrArg some (AzNat.toNat_injective (le_antisymm (hmin' _ hx) (hmin _ hx')))

/-- `discreteLog` is `none` exactly when no power of `a` is `b`. -/
theorem discreteLog_eq_none_iff [NeZero m.toNat] (b a : AzZMod m) :
    discreteLog b a = none ↔ ∀ y, a ^ y ≠ b := by
  obtain ⟨h1, h2⟩ := discreteLog_spec b a
  refine ⟨h2, fun h => ?_⟩
  cases hd : discreteLog b a with
  | none => rfl
  | some x => exact absurd (h1 x hd).1 (h x.toNat)

end Azurite.AzZMod
