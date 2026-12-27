/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/
module

public import Azurite.AzGaussianRat.Root
public import Azurite.AzGaussianRat.Equiv.Sqrt
public import Azurite.AzGaussianInt.Equiv.PowContent

@[expose] public section

/-!
# Roots of Gaussian rationals: specification

* `checkedRoot_eq_some_iff`: for `n ≠ 0`, `checkedRoot z n = some w` exactly when `wⁿ = z` and the numerator of `w` is
  principal (`AzGaussianInt.IsPrincipalRoot`; the denominator is positive, so this is the same condition on `w`).
* `checkedRoot_eq_none_iff`: `checkedRoot z n = none` exactly when `z` is not an `n`-th power in `ℚ(i)`.
* `mem_checkedRoots`, `checkedRoots_sorted`: the list has exactly the `n`-th roots, in strictly increasing order.

The completeness (`checkedRoot_isSome`) is the analysis of the denominator.  Let `w = R/D` in lowest terms, with the
content `c` of `R` and `D = 2^t o` for an odd `o`.  Then `Rⁿ = cⁿ 2^h Q` for a primitive `Q` and `h = 0` or `h = ⌊n/2⌋`
(`AzGaussianInt.pow_content`), so the lowest terms `S/L` of `wⁿ` have `Dⁿ = 2^j L` with `j = 0`, or `j = ⌊n/2⌋` and
`t ≥ 1` (`den_pow_aux`).  So the odd part of `L` is `oⁿ`, the power of `2` in `L` is `nt − j`, from which the function finds
`t` (`root_twos_aux`), and `S 2^j = Rⁿ`.

Two Gaussian rationals with the same `n`-th power differ by a power of `i` (`exists_mulIPow_of_pow_eq`); this gives the
uniqueness of the principal root and the list of all roots.
-/

namespace Azurite.AzGaussianRat

open AzGaussianInt (IsPrincipalRoot ext_toInt eq_zero_iff_toInt mul_re_toInt mul_im_toInt natCast_re_toInt natCast_im_toInt
  mulIPow Primitive)

/-! ### Natural numbers -/

theorem multiplicity_two_pow_mul_odd (a : ℕ) {o : ℕ} (ho : Odd o) : multiplicity 2 (2 ^ a * o) = a := by
  have hpos : 0 < 2 ^ a * o := Nat.mul_pos (by positivity) ho.pos
  have hfin : FiniteMultiplicity 2 (2 ^ a * o) := Nat.finiteMultiplicity_iff.mpr ⟨by norm_num, hpos⟩
  have h1 : 2 ^ multiplicity 2 (2 ^ a * o) ∣ 2 ^ a :=
    (Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr ho)).dvd_of_dvd_mul_right (pow_multiplicity_dvd 2 _)
  have h2 := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp h1
  have h3 : ¬ 2 ^ (multiplicity 2 (2 ^ a * o) + 1) ∣ 2 ^ a * o :=
    hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
  by_contra hne
  exact h3 (Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) o)

/-- **The denominator of a power**: see the module doc. -/
theorem den_pow_aux {s c D L n h t o : ℕ} (hL : L ≠ 0) (hsL : Nat.Coprime s L) (hcD : Nat.Coprime c D)
    (hD : D = 2 ^ t * o) (ho : Odd o) (hh : h = 0 ∨ h = n / 2) (heq : s * D ^ n = c ^ n * 2 ^ h * L) :
    ∃ j, D ^ n = L * 2 ^ j ∧ L = 2 ^ (n * t - j) * o ^ n ∧ j ≤ n * t ∧ (j = 0 ∨ (j = n / 2 ∧ 1 ≤ t)) := by
  have h1 : L ∣ D ^ n := hsL.symm.dvd_of_dvd_mul_left ⟨c ^ n * 2 ^ h, by rw [heq]; ring⟩
  obtain ⟨g, hg⟩ := h1
  have h2 : s * g = c ^ n * 2 ^ h := by
    have : L * (s * g) = L * (c ^ n * 2 ^ h) := by
      rw [← mul_assoc, mul_comm L s, mul_assoc, ← hg, heq]; ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hL) this
  have h3 : Nat.Coprime g (c ^ n) :=
    Nat.Coprime.coprime_dvd_left ⟨L, by rw [hg, mul_comm]⟩ (Nat.Coprime.pow n n hcD.symm)
  have h4 : g ∣ 2 ^ h := h3.dvd_of_dvd_mul_left ⟨s, by rw [← h2, mul_comm]⟩
  obtain ⟨j, hjh, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h4
  have hon : Odd (o ^ n) := ho.pow
  have hDn : D ^ n = 2 ^ (n * t) * o ^ n := by rw [hD, mul_pow, ← pow_mul, mul_comm t n]
  have h5 : j ≤ n * t := by
    have : 2 ^ j ∣ 2 ^ (n * t) * o ^ n := ⟨L, by rw [← hDn, hg, mul_comm]⟩
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp
      ((Nat.Coprime.pow_left j (Nat.coprime_two_left.mpr hon)).dvd_of_dvd_mul_right this)
  have h6 : L = 2 ^ (n * t - j) * o ^ n := by
    have : L * 2 ^ j = 2 ^ (n * t - j) * o ^ n * 2 ^ j := by
      rw [← hg, hDn]
      conv_lhs => rw [show n * t = (n * t - j) + j by omega, pow_add]
      ring
    exact Nat.eq_of_mul_eq_mul_right (by positivity) this
  refine ⟨j, hg, h6, h5, ?_⟩
  rcases hh with hh | hh
  · left; omega
  · by_cases hj0 : j = 0
    · exact Or.inl hj0
    · have ht : 1 ≤ t := by
        by_contra ht0
        have : t = 0 := by omega
        rw [this, mul_zero] at h5
        omega
      rcases Nat.lt_or_ge j h with hlt | hge
      · exfalso
        have hs2 : 2 ∣ s := by
          have : s * 2 ^ j = c ^ n * 2 ^ (h - j) * 2 ^ j := by
            rw [h2]
            conv_lhs => rw [show h = (h - j) + j by omega, pow_add]
            ring
          rw [Nat.eq_of_mul_eq_mul_right (by positivity) this]
          exact Dvd.dvd.mul_left (dvd_pow_self 2 (by omega)) _
        have hLodd : Odd L := Nat.coprime_two_left.mp (Nat.Coprime.coprime_dvd_left hs2 hsL)
        have h0 : n * t - j = 0 := by
          by_contra hpos
          refine Nat.not_even_iff_odd.mpr hLodd (even_iff_two_dvd.mpr ?_)
          rw [h6]
          exact Dvd.dvd.mul_right (dvd_pow_self 2 hpos) _
        have : n ≤ n * t := Nat.le_mul_of_pos_right n ht
        omega
      · right; exact ⟨by omega, ht⟩

/-- **The power of `2` in the denominator of the root** is found from that of the power. -/
theorem root_twos_aux {n t j : ℕ} (hn : n ≠ 0) (h : j = 0 ∨ (j = n / 2 ∧ 1 ≤ t)) :
    (n * (2 * (n * t - j) / n) + 1) / 2 = n * t - j ∧ (2 * (n * t - j) / n + 1) / 2 = t := by
  by_cases hj0 : j = 0
  · subst hj0
    have he : 2 * (n * t - 0) / n = 2 * t := by
      rw [Nat.sub_zero, show 2 * (n * t) = n * (2 * t) by ring]
      exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hn)
    rw [he, show n * (2 * t) = 2 * (n * t) by ring]
    omega
  · obtain ⟨hjn, ht⟩ := h.resolve_left hj0
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hY : n * (t' + 1) = n * t' + n := by ring
    have he : 2 * (n * (t' + 1) - j) / n = 2 * t' + 1 := by
      apply Nat.div_eq_of_lt_le
      · rw [hY, show (2 * t' + 1) * n = 2 * (n * t') + n by ring]; omega
      · rw [hY, show (2 * t' + 1 + 1) * n = 2 * (n * t') + 2 * n by ring]; omega
    rw [he, hY, show n * (2 * t' + 1) = 2 * (n * t') + n by ring]
    omega

theorem four_div_gcd_mul (n : ℕ) : 4 / Nat.gcd n 4 * n % 4 = 0 := by
  have hg : Nat.gcd n 4 = Nat.gcd (n % 4) 4 := by rw [Nat.gcd_comm, Nat.gcd_rec]
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h4 with h | h | h | h <;> rw [hg, h] <;> norm_num <;> omega

/-- The units `u` with `uⁿ = 1` are the powers of `i^(4/gcd(n, 4))`. -/
theorem exists_rotation {n m : ℕ} (h : m * n % 4 = 0) : ∃ j < Nat.gcd n 4, m % 4 = j * (4 / Nat.gcd n 4) % 4 := by
  have hg : Nat.gcd n 4 = Nat.gcd (n % 4) 4 := by rw [Nat.gcd_comm, Nat.gcd_rec]
  rw [Nat.mul_mod] at h
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h4 with h' | h' | h' | h' <;> rw [hg, h'] <;> rw [h'] at h <;> norm_num
  · exact ⟨m % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  · omega
  · exact ⟨m % 4 / 2, by omega, by omega⟩
  · omega

/-! ### The principal root -/

theorem shift_eq_mul (S : AzGaussianInt) (k : ℕ) :
    (⟨S.re <<< k, S.im <<< k⟩ : AzGaussianInt) = S * ((2 ^ k : ℕ) : AzGaussianInt) := by
  apply ext_toInt <;>
    simp only [mul_re_toInt, mul_im_toInt, natCast_re_toInt, natCast_im_toInt, AzInt.toInt_hShiftLeft] <;>
    push_cast <;> ring

/-- **The root is a principal `n`-th root.** -/
theorem checkedRoot_sound {z w : AzGaussianRat} {n : ℕ} (h : checkedRoot z n = some w) :
    w ^ n = z ∧ IsPrincipalRoot n w.num := by
  unfold checkedRoot at h
  by_cases hn : n = 0
  · rw [ite_eq_left hn] at h; exact absurd h (by simp)
  rw [ite_eq_right hn] at h
  by_cases hz : z = 0
  · rw [ite_eq_left hz, Option.some.injEq] at h
    rw [← h, hz, zero_num]
    exact ⟨zero_pow hn, Or.inl rfl⟩
  rw [ite_eq_right hz] at h
  dsimp only at h
  have hL0 := z.den_toNat_ne_zero
  have ht0 : z.den.trailingZeros.getD 0 = multiplicity 2 z.den.toNat := by
    rw [AzNat.trailingZeros_eq_padicValNat _ z.den_nz]; rfl
  rw [ht0] at h
  set t0 := multiplicity 2 z.den.toNat
  cases hk : AzNat.kthRoot? (z.den >>> t0) n with
  | none => rw [hk] at h; exact absurd h (by simp)
  | some dOdd =>
    rw [hk] at h
    dsimp only at h
    by_cases hchk : (n * (2 * t0 / n) + 1) / 2 ≠ t0
    · rw [ite_eq_left hchk] at h; exact absurd h (by simp)
    rw [ite_eq_right hchk] at h
    rw [not_not] at hchk
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨h1, h2⟩ := AzGaussianInt.checkedRoot_sound hr
    set e := 2 * t0 / n
    set dTwos := (e + 1) / 2
    -- the denominator
    have hdo : dOdd.toNat ^ n = z.den.toNat / 2 ^ t0 := by
      have := (AzNat.kthRoot?_spec (z.den >>> t0) (Nat.pos_of_ne_zero hn)).1 dOdd hk
      rwa [AzNat.toNat_hShiftRight, Nat.shiftRight_eq_div_pow] at this
    have hLd : z.den.toNat = 2 ^ t0 * dOdd.toNat ^ n := by
      rw [hdo, Nat.mul_div_cancel' (pow_multiplicity_dvd 2 _)]
    have hdo0 : dOdd.toNat ≠ 0 := by
      intro h0
      rw [h0, zero_pow hn, mul_zero] at hLd
      exact hL0 hLd
    have hle : t0 ≤ n * dTwos := by
      have : n * e ≤ n * (2 * dTwos) := Nat.mul_le_mul_left n (by omega)
      rw [show n * (2 * dTwos) = 2 * (n * dTwos) by ring] at this
      omega
    have hD' : (dOdd <<< dTwos).toNat = dOdd.toNat * 2 ^ dTwos := by
      rw [AzNat.toNat_hShiftLeft, Nat.shiftLeft_eq]
    have hD'0 : (dOdd <<< dTwos).toNat ≠ 0 := by rw [hD']; exact mul_ne_zero hdo0 (by positivity)
    have hD'nz : dOdd <<< dTwos ≠ 0 := ne_zero_of_toNat_ne hD'0
    have hN : (dOdd <<< dTwos).toNat ^ n = z.den.toNat * 2 ^ (n * dTwos - t0) := by
      rw [hD', hLd, mul_pow, ← pow_mul]
      conv_lhs => rw [show dTwos * n = t0 + (n * dTwos - t0) by rw [mul_comm]; omega, pow_add]
      ring
    refine ⟨toGaussianRat_injective ?_, ?_⟩
    · have hv := toGaussianRat_ofNumDen_mul r hD'nz
      have hT := congrArg gaussianIntVal h1
      rw [shift_eq_mul, gaussianIntVal_npow, gaussianIntVal_mul, gaussianIntVal_natCast, ← toGaussianRat_mul_den,
        ← hv, mul_pow, ← Nat.cast_pow, hN] at hT
      rw [toGaussianRat_pow']
      have hne : ((z.den.toNat * 2 ^ (n * dTwos - t0) : ℕ) : GaussianRat) ≠ 0 :=
        natCast_ne_zero_gaussianRat (mul_ne_zero hL0 (by positivity))
      refine mul_right_cancel₀ hne ?_
      rw [hT]
      push_cast
      ring
    · obtain ⟨p1, p2⟩ := ofNumDen_prop r hD'nz
      exact (isPrincipalRoot_of_prop (Nat.pos_of_ne_zero hD'0)
        (Nat.pos_of_ne_zero (ofNumDen r (dOdd <<< dTwos)).den_toNat_ne_zero) p1 p2 n).mpr h2

/-- **An `n`-th power has a root.** -/
theorem checkedRoot_isSome {z w : AzGaussianRat} {n : ℕ} (hn : n ≠ 0) (h : w ^ n = z) :
    (checkedRoot z n).isSome = true := by
  unfold checkedRoot
  rw [ite_eq_right hn]
  by_cases hz : z = 0
  · rw [ite_eq_left hz]; rfl
  rw [ite_eq_right hz]
  dsimp only
  have hw0 : w ≠ 0 := by rintro rfl; exact hz (by rw [← h, zero_pow hn])
  have hR0 : w.num ≠ 0 := fun h0 => hw0 (eq_zero_of_num h0)
  have hS0 : z.num ≠ 0 := fun h0 => hz (eq_zero_of_num h0)
  have hL0 := z.den_toNat_ne_zero
  have hD0 := w.den_toNat_ne_zero
  -- `S Dⁿ = Rⁿ L`
  have hv := congrArg toGaussianRat h
  rw [toGaussianRat_pow'] at hv
  have E1 : z.num * ((w.den.toNat ^ n : ℕ) : AzGaussianInt) = w.num ^ n * ((z.den.toNat : ℕ) : AzGaussianInt) :=
    gaussianIntVal_injective (by
      simp only [gaussianIntVal_mul, gaussianIntVal_npow, gaussianIntVal_natCast]
      rw [← toGaussianRat_mul_den z, ← toGaussianRat_mul_den w, ← hv]
      push_cast
      ring)
  -- the contents
  obtain ⟨hh, Q, hRn, hQ, hh'⟩ := AzGaussianInt.pow_content hR0 n
  obtain ⟨hs0, Qs, hSs, hQs⟩ := AzGaussianInt.exists_primitive hS0
  have hc0 : Int.gcd w.num.re.toInt w.num.im.toInt ≠ 0 := (AzGaussianInt.exists_primitive hR0).1
  set c := Int.gcd w.num.re.toInt w.num.im.toInt
  set s := Int.gcd z.num.re.toInt z.num.im.toInt
  have hcD : Nat.Coprime c w.den.toNat := coprime_gcd w
  have hsL : Nat.Coprime s z.den.toNat := coprime_gcd z
  have hnat : s * w.den.toNat ^ n = c ^ n * 2 ^ hh * z.den.toNat := by
    refine (AzGaussianInt.content_unique (q := Qs) (q' := Q) (mul_ne_zero hs0 (pow_ne_zero _ hD0))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc0) (by positivity)) hL0) hQs hQ ?_).1
    have : ((s * w.den.toNat ^ n : ℕ) : AzGaussianInt) * Qs = z.num * ((w.den.toNat ^ n : ℕ) : AzGaussianInt) := by
      conv_rhs => rw [hSs]
      push_cast; ring
    rw [this, E1, hRn]
    push_cast; ring
  obtain ⟨t, o, ho, hDo⟩ := Nat.exists_eq_two_pow_mul_odd hD0
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ := den_pow_aux hL0 hsL hcD hDo ho hh' hnat
  obtain ⟨a1, a2⟩ := root_twos_aux (t := t) hn hj4
  -- the function
  have ht0 : z.den.trailingZeros.getD 0 = n * t - j := by
    rw [AzNat.trailingZeros_eq_padicValNat _ z.den_nz]
    show multiplicity 2 z.den.toNat = _
    rw [hj2, multiplicity_two_pow_mul_odd _ ho.pow]
  rw [ht0]
  obtain ⟨dOdd, hk, hdv⟩ := AzGaussianInt.kthRoot?_pow (m := z.den >>> (n * t - j)) (r := o) hn (by
    rw [AzNat.toNat_hShiftRight, Nat.shiftRight_eq_div_pow, hj2]
    exact Nat.mul_div_cancel_left _ (by positivity))
  rw [hk]
  dsimp only
  rw [ite_eq_right (not_not.mpr a1), a2, Option.isSome_map]
  -- the Gaussian integer is `Rⁿ`
  have hsh : n * t - (n * t - j) = j := by omega
  rw [hsh, shift_eq_mul]
  have hroot : w.num ^ n = z.num * ((2 ^ j : ℕ) : AzGaussianInt) := by
    refine mul_right_cancel₀ (natCast_ne_zero_gaussianInt hL0) ?_
    rw [← E1, hj1]
    push_cast; ring
  cases hc : AzGaussianInt.checkedRoot (z.num * ((2 ^ j : ℕ) : AzGaussianInt)) n with
  | none => exact absurd ⟨w.num, hroot⟩ ((AzGaussianInt.checkedRoot_eq_none_iff _ hn).mp hc)
  | some r => rfl

/-- **Gaussian rationals with the same `n`-th power differ by a power of `i`.** -/
theorem exists_mulIPow_of_pow_eq {w w' : AzGaussianRat} {n : ℕ} (hn : n ≠ 0) (h : w ^ n = w' ^ n) :
    ∃ m, w = ofNumDen (mulIPow w'.num m) w'.den ∧ mulIPow w'.num m ^ n = w'.num ^ n := by
  have hv := congrArg toGaussianRat h
  rw [toGaussianRat_pow', toGaussianRat_pow'] at hv
  have hD := natCast_ne_zero_gaussianRat w.den_toNat_ne_zero
  have hD' := natCast_ne_zero_gaussianRat w'.den_toNat_ne_zero
  have key : (w.num * ((w'.den.toNat : ℕ) : AzGaussianInt)) ^ n = (w'.num * ((w.den.toNat : ℕ) : AzGaussianInt)) ^ n :=
    gaussianIntVal_injective (by
      simp only [gaussianIntVal_mul, gaussianIntVal_npow, gaussianIntVal_natCast]
      rw [← toGaussianRat_mul_den w, ← toGaussianRat_mul_den w', mul_pow, mul_pow, mul_pow, mul_pow, hv]
      ring)
  obtain ⟨m, hm⟩ := AzGaussianInt.exists_mulIPow_of_pow_eq hn key
  have hval : w.toGaussianRat * (w'.den.toNat : GaussianRat) = gaussianIntVal (mulIPow w'.num m) := by
    have h1 := congrArg gaussianIntVal hm
    rw [AzGaussianInt.mulIPow_eq, gaussianIntVal_mul, gaussianIntVal_mul, gaussianIntVal_mul, gaussianIntVal_natCast,
      gaussianIntVal_natCast, ← toGaussianRat_mul_den w] at h1
    rw [AzGaussianInt.mulIPow_eq, gaussianIntVal_mul]
    refine mul_right_cancel₀ hD ?_
    linear_combination h1
  refine ⟨m, toGaussianRat_injective (mul_right_cancel₀ hD' ?_), gaussianIntVal_injective ?_⟩
  · rw [hval, toGaussianRat_ofNumDen_mul _ w'.den_nz]
  · rw [gaussianIntVal_npow, gaussianIntVal_npow, ← hval, mul_pow, hv, ← mul_pow, toGaussianRat_mul_den]

/-- **The principal root is unique.** -/
theorem isPrincipalRoot_unique {w w' : AzGaussianRat} {n : ℕ} (hn : n ≠ 0) (h : w ^ n = w' ^ n)
    (hw : IsPrincipalRoot n w.num) (hw' : IsPrincipalRoot n w'.num) : w = w' := by
  obtain ⟨m, hm, hpow⟩ := exists_mulIPow_of_pow_eq hn h
  obtain ⟨p1, p2⟩ := ofNumDen_prop (mulIPow w'.num m) w'.den_nz
  rw [← hm] at p1 p2
  have hp : IsPrincipalRoot n (mulIPow w'.num m) :=
    (isPrincipalRoot_of_prop (Nat.pos_of_ne_zero w'.den_toNat_ne_zero) (Nat.pos_of_ne_zero w.den_toNat_ne_zero) p1 p2 n).mp hw
  rw [hm, hp.eq_of_pow_eq hn hw' hpow, ofNumDen_num_den]

/-- **`checkedRoot z n = some w`** exactly when `w` is the principal `n`-th root of `z`, for `n ≠ 0`. -/
theorem checkedRoot_eq_some_iff (z w : AzGaussianRat) {n : ℕ} (hn : n ≠ 0) :
    checkedRoot z n = some w ↔ w ^ n = z ∧ IsPrincipalRoot n w.num := by
  refine ⟨checkedRoot_sound, fun ⟨h1, h2⟩ => ?_⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (checkedRoot_isSome hn h1)
  obtain ⟨h3, h4⟩ := checkedRoot_sound hr
  rw [hr, isPrincipalRoot_unique hn (h3.trans h1.symm) h4 h2]

/-- **`checkedRoot z n = none`** exactly when `z` is not an `n`-th power, for `n ≠ 0`. -/
theorem checkedRoot_eq_none_iff (z : AzGaussianRat) {n : ℕ} (hn : n ≠ 0) :
    checkedRoot z n = none ↔ ¬ ∃ w, w ^ n = z := by
  constructor
  · rintro h ⟨w, hw⟩
    have := checkedRoot_isSome hn hw
    rw [h] at this
    exact absurd this (by simp)
  · intro h
    cases hc : checkedRoot z n with
    | none => rfl
    | some r => exact absurd ⟨r, (checkedRoot_sound hc).1⟩ h

/-! ### The list of all roots -/

/-- **The list has exactly the `n`-th roots**, for `n ≠ 0`. -/
theorem mem_checkedRoots (z y : AzGaussianRat) {n : ℕ} (hn : n ≠ 0) : y ∈ checkedRoots z n ↔ y ^ n = z := by
  unfold checkedRoots
  cases hc : checkedRoot z n with
  | none => simpa using fun h => (checkedRoot_eq_none_iff z hn).mp hc ⟨y, h⟩
  | some w =>
    have hw := (checkedRoot_sound hc).1
    dsimp only
    by_cases h0 : w = 0
    · rw [ite_eq_left h0, List.mem_singleton, ← hw, h0, zero_pow hn]
      exact ⟨fun h => by rw [h, zero_pow hn], fun h => (pow_eq_zero_iff hn).mp h⟩
    rw [ite_eq_right h0, List.mem_map]
    have hR0 : w.num ≠ 0 := fun h => h0 (eq_zero_of_num h)
    constructor
    · rintro ⟨r, hr, rfl⟩
      rw [AzGaussianInt.mem_foldr_lexInsert, List.mem_map] at hr
      obtain ⟨j, -, rfl⟩ := hr
      have hpow : mulIPow w.num (j * (4 / Nat.gcd n 4)) ^ n = w.num ^ n := by
        rw [AzGaussianInt.mulIPow_pow]
        have := AzGaussianInt.mulIPow_congr (w.num ^ n) (show j * (4 / Nat.gcd n 4) * n % 4 = 0 % 4 by
          rw [mul_assoc, Nat.mul_mod, four_div_gcd_mul, mul_zero])
        rw [this]; rfl
      rw [← hw]
      apply toGaussianRat_injective
      rw [toGaussianRat_pow', toGaussianRat_pow']
      have hD := natCast_ne_zero_gaussianRat w.den_toNat_ne_zero
      refine mul_right_cancel₀ (pow_ne_zero n hD) ?_
      rw [← mul_pow, ← mul_pow, toGaussianRat_ofNumDen_mul _ w.den_nz, toGaussianRat_mul_den, ← gaussianIntVal_npow,
        hpow, gaussianIntVal_npow]
    · intro hy
      obtain ⟨m, hm, hpow⟩ := exists_mulIPow_of_pow_eq hn (hy.trans hw.symm)
      rw [AzGaussianInt.mulIPow_pow] at hpow
      have h4 := AzGaussianInt.mulIPow_eq_self (pow_ne_zero n hR0) hpow
      obtain ⟨j, hj, hjm⟩ := exists_rotation h4
      refine ⟨mulIPow w.num m, ?_, hm.symm⟩
      rw [AzGaussianInt.mem_foldr_lexInsert, List.mem_map]
      exact ⟨j, List.mem_range.mpr hj, AzGaussianInt.mulIPow_congr _ hjm.symm⟩

/-- **The list is strictly increasing.** -/
theorem checkedRoots_sorted (z : AzGaussianRat) (n : ℕ) : (checkedRoots z n).Pairwise LexLt := by
  unfold checkedRoots
  cases hc : checkedRoot z n with
  | none => simp
  | some w =>
    dsimp only
    split_ifs
    · simp
    · exact List.Pairwise.map _ (fun a b hab => lexLt_ofNumDen w.den_nz hab) (AzGaussianInt.foldr_lexInsert_sorted _)

end Azurite.AzGaussianRat
