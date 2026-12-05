/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzZMod.DivList
public import Azurite.AzInt.Equiv.Basic
public import Azurite.AzNat.Equiv.Sub
public import Azurite.AzNat.Equiv.Mul.Dispatch

@[expose] public section

/-!
# Correctness of `AzZMod.divList`

With `g = gcd(y, m)`: `divList_eq_none_iff` (`none` iff `g ∤ x`), `divList_spec` (for
`some (s, d, l)`: `d = m / g`, `l = g`, `s < d`, and for `q < m`,
`q y ≡ x (mod m)` iff `q = s + d i` for some `i < l`), and `isSome_divList_iff` (a result
iff some quotient exists).

The core is `dvd_iff_of_bezout`: from `s y + t m = g`, `y = g y'`, `m = g m'`, `x = g x'`,
`m ∣ x - q y` iff `m' ∣ x' s - q`.
-/

namespace Azurite.AzZMod

variable {m : AzNat}

/-- **The reduction to a congruence modulo `m / g`.** -/
theorem dvd_iff_of_bezout {M X Y G m' x' y' s t q : ℤ} (hG : G ≠ 0) (hY : Y = G * y')
    (hM : M = G * m') (hX : X = G * x') (hb : s * Y + t * M = G) :
    M ∣ X - q * Y ↔ m' ∣ x' * s - q := by
  have hb' : s * y' + t * m' = 1 := by
    apply mul_left_cancel₀ hG
    rw [hY, hM] at hb; linear_combination hb
  constructor
  · rintro ⟨c, hc⟩
    have hc' : x' - q * y' = m' * c := by
      apply mul_left_cancel₀ hG
      rw [hX, hY, hM] at hc; linear_combination hc
    exact ⟨s * c - q * t, by linear_combination s * hc' + q * hb'⟩
  · rintro ⟨c, hc⟩
    refine ⟨y' * c + x' * t, ?_⟩
    rw [hX, hY, hM]
    linear_combination G * y' * hc - G * x' * hb'

/-- For `q < g m'` and `st < m'`: `q ≡ st (mod m')` iff `q = st + m' i` for some `i < g`. -/
theorem mod_eq_iff_exists {q st m' g : ℕ} (hq : q < g * m') (hst : st < m') :
    q % m' = st ↔ ∃ i < g, q = st + m' * i := by
  constructor
  · intro h
    refine ⟨q / m', ?_, ?_⟩
    · exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hq)
    · rw [← h]; exact (Nat.mod_add_div q m').symm
  · rintro ⟨i, -, rfl⟩
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hst]

/-- The reduced cofactor: congruent to `s` modulo `m'`. -/
theorem cofactorMod_dvd (s : AzInt) (m' : AzNat) (hm : 0 < m'.toNat) :
    (m'.toNat : ℤ) ∣ ((cofactorMod s m').toNat : ℤ) - s.toInt := by
  unfold cofactorMod
  set a := s.abs % m'
  have ha : a.toNat = s.abs.toNat % m'.toNat := AzNat.toNat_mod _ _
  have hdiv : (m'.toNat : ℤ) ∣ ((s.abs.toNat % m'.toNat : ℕ) : ℤ) - s.abs.toNat := by
    have e : ((s.abs.toNat % m'.toNat : ℕ) : ℤ)
        + m'.toNat * ((s.abs.toNat / m'.toNat : ℕ) : ℤ)
        = s.abs.toNat := by exact_mod_cast Nat.mod_add_div _ _
    exact ⟨-((s.abs.toNat / m'.toNat : ℕ) : ℤ), by linear_combination e⟩
  unfold AzInt.toInt
  cases hs : s.sign
  · by_cases h0 : a.limbs.size = 0
    · have ha0 : a.toNat = 0 := (AzNat.toNat_eq_zero_iff a).mpr h0
      simp only [Bool.false_or, h0, decide_true, ↓reduceIte, ha0, Nat.cast_zero, zero_sub,
        Bool.false_eq_true, neg_neg]
      rw [ha] at ha0
      exact Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero ha0)
    · simp only [Bool.false_or, h0, decide_false, Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add]
      have hlt : a.toNat < m'.toNat := by rw [ha]; exact Nat.mod_lt _ hm
      rw [AzNat.toNat_sub, Nat.cast_sub hlt.le, ha]
      have := hdiv
      obtain ⟨c, hc⟩ := this
      exact ⟨1 - c, by push_cast at hc ⊢; linear_combination -hc⟩
  · simp only [Bool.true_or, ↓reduceIte]
    rw [ha]; exact hdiv

/-- `A mod n - A` is a multiple of `n`. -/
theorem dvd_mod_sub (A n : ℕ) : (n : ℤ) ∣ ((A % n : ℕ) : ℤ) - A := by
  have e : ((A % n : ℕ) : ℤ) + n * ((A / n : ℕ) : ℤ) = A := by
    exact_mod_cast Nat.mod_add_div _ _
  exact ⟨-((A / n : ℕ) : ℤ), by linear_combination e⟩

theorem divListWith_eq_none_iff [NeZero m.toNat] (x y : AzZMod m) (g : AzNat) (s : AzInt)
    (hg : g.toNat = Nat.gcd y.val.toNat m.toNat) :
    divListWith x y g s hg = none ↔ ¬ Nat.gcd y.val.toNat m.toNat ∣ x.val.toNat := by
  have hiff : (x.val % g).limbs.size = 0 ↔ Nat.gcd y.val.toNat m.toNat ∣ x.val.toNat := by
    rw [← AzNat.toNat_eq_zero_iff, AzNat.toNat_mod, hg, Nat.dvd_iff_mod_eq_zero]
  unfold divListWith
  by_cases h : (x.val % g).limbs.size = 0
  · simp only [h, ↓reduceIte, reduceCtorEq, false_iff, not_not]; exact hiff.mp h
  · simp only [h, ↓reduceIte, true_iff]; exact fun hd => h (hiff.mpr hd)

/-- **`none` exactly when `gcd(y, m) ∤ x`**, i.e. when no quotient exists. -/
theorem divList_eq_none_iff [NeZero m.toNat] (x y : AzZMod m) :
    divList x y = none ↔ ¬ Nat.gcd y.val.toNat m.toNat ∣ x.val.toNat :=
  divListWith_eq_none_iff x y _ _ (AzInt.egcd_gcd y.val m)

theorem divListWith_spec [NeZero m.toNat] (x y : AzZMod m) (g : AzNat) (s t : AzInt)
    (hg : g.toNat = Nat.gcd y.val.toNat m.toNat)
    (hb : s.toInt * (y.val.toNat : ℤ) + t.toInt * (m.toNat : ℤ) = (g.toNat : ℤ))
    {st : AzZMod m} {d l : AzNat} (h : divListWith x y g s hg = some (st, d, l)) :
    d.toNat = m.toNat / Nat.gcd y.val.toNat m.toNat ∧ l.toNat = Nat.gcd y.val.toNat m.toNat ∧
      st.val.toNat < d.toNat ∧
      ∀ q : ℕ, q < m.toNat → (q * y.val.toNat ≡ x.val.toNat [MOD m.toNat] ↔
        ∃ i < l.toNat, q = st.val.toNat + d.toNat * i) := by
  unfold divListWith at h
  split_ifs at h with hx
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  dsimp only
  have hMpos : 0 < m.toNat := Nat.pos_of_ne_zero (NeZero.ne _)
  have hGM : Nat.gcd y.val.toNat m.toNat ∣ m.toNat := Nat.gcd_dvd_right _ _
  have hGY : Nat.gcd y.val.toNat m.toNat ∣ y.val.toNat := Nat.gcd_dvd_left _ _
  have hGX : Nat.gcd y.val.toNat m.toNat ∣ x.val.toNat := by
    rw [← AzNat.toNat_eq_zero_iff, AzNat.toNat_mod, hg] at hx; exact Nat.dvd_of_mod_eq_zero hx
  have hm' : (m.divExact g).toNat = m.toNat / Nat.gcd y.val.toNat m.toNat := by
    rw [AzNat.toNat_divExact _ _ (hg ▸ hGM), hg]
  have hx' : (x.val.divExact g).toNat = x.val.toNat / Nat.gcd y.val.toNat m.toNat := by
    rw [AzNat.toNat_divExact _ _ (hg ▸ hGX), hg]
  generalize Nat.gcd y.val.toNat m.toNat = G at hg hGM hGY hGX hm' hx'
  rw [hg] at hb
  have hGpos : 0 < G := Nat.pos_of_dvd_of_pos hGM hMpos
  have hm'pos : 0 < m.toNat / G := Nat.div_pos (Nat.le_of_dvd hMpos hGM) hGpos
  have hu := cofactorMod_dvd s (m.divExact g) (hm' ▸ hm'pos)
  generalize cofactorMod s (m.divExact g) = u at hu ⊢
  generalize m.divExact g = m' at hm' hu ⊢
  generalize x.val.divExact g = x' at hx' ⊢
  have hlt : (u * x' % m').toNat < m.toNat / G := by
    rw [AzNat.toNat_mod, hm']; exact Nat.mod_lt _ hm'pos
  refine ⟨hm', hg, hm' ▸ hlt, ?_⟩
  intro q hq
  show _ ↔ ∃ i < g.toNat, q = (u * x' % m').toNat + m'.toNat * i
  rw [hg, hm']
  -- the start is `x' s` modulo `m'`
  have hst : ((m.toNat / G : ℕ) : ℤ) ∣ (((u * x' % m').toNat : ℕ) : ℤ)
      - (x.val.toNat / G : ℕ) * s.toInt := by
    rw [AzNat.toNat_mod, AzNat.toNat_mul, hx', hm']
    have h1 := dvd_mod_sub (u.toNat * (x.val.toNat / G)) (m.toNat / G)
    rw [hm'] at hu
    have h2 :
        ((m.toNat / G : ℕ) : ℤ) ∣ (x.val.toNat / G : ℕ) * ((u.toNat : ℤ) - s.toInt) :=
      Dvd.dvd.mul_left hu _
    have := dvd_add h1 h2
    convert this using 1; push_cast; ring
  -- the congruence modulo `m`, by Bézout
  have hkey := dvd_iff_of_bezout (M := (m.toNat : ℤ)) (X := (x.val.toNat : ℤ))
    (Y := (y.val.toNat : ℤ)) (G := (G : ℤ)) (m' := ((m.toNat / G : ℕ) : ℤ))
    (x' := ((x.val.toNat / G : ℕ) : ℤ)) (y' := ((y.val.toNat / G : ℕ) : ℤ))
    (s := s.toInt) (t := t.toInt) (q := (q : ℤ)) (by exact_mod_cast hGpos.ne')
    (by exact_mod_cast (Nat.mul_div_cancel' hGY).symm)
    (by exact_mod_cast (Nat.mul_div_cancel' hGM).symm)
    (by exact_mod_cast (Nat.mul_div_cancel' hGX).symm) hb
  rw [Nat.modEq_iff_dvd]
  push_cast
  rw [hkey]
  have hcong : ((m.toNat / G : ℕ) : ℤ) ∣ (x.val.toNat / G : ℕ) * s.toInt - q
      ↔ ((m.toNat / G : ℕ) : ℤ) ∣ (((u * x' % m').toNat : ℕ) : ℤ) - q := by
    rw [← dvd_add_right hst]; ring_nf
  rw [hcong, ← Nat.modEq_iff_dvd]
  show q % (m.toNat / G) = (u * x' % m').toNat % (m.toNat / G) ↔ _
  rw [Nat.mod_eq_of_lt hlt]
  exact mod_eq_iff_exists (by rwa [Nat.mul_div_cancel' hGM]) hlt

/-- **Correctness of `divList`**: for `some (s, d, l)`, `d = m / g` and `l = g` with
`g = gcd(y, m)`, `s < d`, and the `q < m` with `q y ≡ x (mod m)` are exactly
`s + d i` for `i < l`. -/
theorem divList_spec [NeZero m.toNat] (x y : AzZMod m) {st : AzZMod m} {d l : AzNat}
    (h : divList x y = some (st, d, l)) :
    d.toNat = m.toNat / Nat.gcd y.val.toNat m.toNat ∧ l.toNat = Nat.gcd y.val.toNat m.toNat ∧
      st.val.toNat < d.toNat ∧
      ∀ q : ℕ, q < m.toNat → (q * y.val.toNat ≡ x.val.toNat [MOD m.toNat] ↔
        ∃ i < l.toNat, q = st.val.toNat + d.toNat * i) :=
  divListWith_spec x y _ _ _ (AzInt.egcd_gcd y.val m) (AzInt.egcd_bezout y.val m) h

/-- **A result exactly when some quotient exists.** -/
theorem isSome_divList_iff [NeZero m.toNat] (x y : AzZMod m) :
    (divList x y).isSome ↔ ∃ q, q * y.val.toNat ≡ x.val.toNat [MOD m.toNat] := by
  constructor
  · intro h
    obtain ⟨⟨st, d, l⟩, hs⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨-, hl, -, hq⟩ := divList_spec x y hs
    refine ⟨st.val.toNat, (hq _ st.isLt).mpr ⟨0, ?_, by simp⟩⟩
    rw [hl]; exact Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))
  · rintro ⟨q, hq⟩
    have hd : Nat.gcd y.val.toNat m.toNat ∣ x.val.toNat :=
      (Nat.ModEq.dvd_iff hq (Nat.gcd_dvd_right _ _)).mp
        (Dvd.dvd.mul_left (Nat.gcd_dvd_left _ _) q)
    cases h : divList x y
    · exact absurd hd ((divList_eq_none_iff x y).mp h)
    · rfl

end Azurite.AzZMod
