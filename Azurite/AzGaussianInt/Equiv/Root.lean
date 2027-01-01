/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianInt.Root
public import Azurite.AzGaussianInt.Equiv.Div
public import Azurite.AzNat.Equiv.TrailingZeros
public import Azurite.AzNat.Equiv.PerfectPower
public import Azurite.AzNat.Equiv.Gcd
public import Azurite.AzInt.Equiv.ShiftLeft
public import Azurite.AzInt.Equiv.ShiftRight

@[expose] public section

/-!
# Specifications of the roots of Gaussian integers

* `removeOnePlusI_spec`: `z = (1 + i)^e x` with an odd norm of `x`, and `onePlusI_pow_mul_unique`: this determines `e` and `x`.
* `contentAndPrimitivePart_spec`: `z = c q` with coprime parts of `q` (`Primitive`), and `content_unique`.
* `isCoprime_conj`: a primitive number with an odd norm is coprime to its conjugate; so its powers are primitive
  (`primitive_pow`), and it is a greatest common divisor of its `k`-th power and its norm (`isGcd_pow_norm`).
* `oddRoot_eq_some_iff`: for an odd `k` and `z ≠ 0`, `oddRoot z k = some w` exactly when `w^k = z`.
* `mem_rootCandidates`: the candidates are exactly the `n`-th roots.
* `checkedRoot_eq_some_iff`: `checkedRoot z n = some w` exactly when `w^n = z` and `w` is the principal root
  (`IsPrincipalRoot`); `checkedRoot_eq_none_iff`; the principal root is unique (`IsPrincipalRoot.eq_of_pow_eq`), since numbers
  with the same `n`-th power are associates (`exists_mulIPow_of_pow_eq`).
* `mem_checkedRoots`, `checkedRoots_sorted`: the list has exactly the `n`-th roots, in strictly increasing order.
-/

namespace Azurite.AzGaussianInt

/-! ### Parts of some numbers -/

theorem natCast_re_toInt (n : ℕ) : ((n : AzGaussianInt)).re.toInt = n := by
  simp

theorem natCast_im_toInt (n : ℕ) : ((n : AzGaussianInt)).im.toInt = 0 := by
  simp

theorem i_re : (i : AzGaussianInt).re.toInt = 0 := AzInt.toInt_zero
theorem i_im : (i : AzGaussianInt).im.toInt = 1 := AzInt.toInt_one
theorem onePlusI_re : onePlusI.re.toInt = 1 := AzInt.toInt_one
theorem onePlusI_im : onePlusI.im.toInt = 1 := AzInt.toInt_one

/-- `(1 + i)² = 2i`. -/
theorem onePlusI_sq : onePlusI * onePlusI = ((2 : ℕ) : AzGaussianInt) * i := by
  apply ext_toInt <;>
    simp only [mul_re_toInt, mul_im_toInt, onePlusI_re, onePlusI_im, natCast_re_toInt, natCast_im_toInt, i_re, i_im] <;>
    norm_num

theorem onePlusI_pow_two_mul (s : ℕ) : onePlusI ^ (2 * s) = ((2 ^ s : ℕ) : AzGaussianInt) * i ^ s := by
  rw [pow_mul, sq, onePlusI_sq, mul_pow, Nat.cast_pow]

theorem i_pow_mod (k : ℕ) : (i : AzGaussianInt) ^ k = i ^ (k % 4) := by
  conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, i_pow_four, one_pow, one_mul]

theorem norm_onePlusI : (absSquared onePlusI).toNat = 2 := by
  have h := normInt onePlusI
  rw [onePlusI_re, onePlusI_im] at h
  exact_mod_cast h

theorem absSquared_pow (z : AzGaussianInt) (n : ℕ) : (absSquared (z ^ n)).toNat = (absSquared z).toNat ^ n := by
  induction n with
  | zero =>
    have h := normInt 1
    rw [show (1 : AzGaussianInt).re.toInt = 1 from AzInt.toInt_one,
      show (1 : AzGaussianInt).im.toInt = 0 from AzInt.toInt_zero] at h
    rw [pow_zero, pow_zero]
    exact_mod_cast h
  | succ n ih => rw [pow_succ, absSquared_mul, ih, pow_succ]

theorem absSquared_mulIPow (z : AzGaussianInt) (k : ℕ) : (absSquared (mulIPow z k)).toNat = (absSquared z).toNat := by
  have : ((absSquared (mulIPow z k)).toNat : ℤ) = (absSquared z).toNat := by
    rw [normInt, normInt]
    rcases mulIPow_cases z k with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;>
      simp only [mulI_re, mulI_im, divI_re, divI_im, neg_re_toInt, neg_im_toInt] <;> ring
  exact_mod_cast this

/-- The norm of `(1 + i)^e x`. -/
theorem norm_onePlusI_pow_mul (e : ℕ) (x : AzGaussianInt) :
    (absSquared (onePlusI ^ e * x)).toNat = 2 ^ e * (absSquared x).toNat := by
  rw [absSquared_mul, absSquared_pow, norm_onePlusI]

/-- **The decomposition is unique.** -/
theorem onePlusI_pow_mul_unique {e e' : ℕ} {x x' : AzGaussianInt} (h : onePlusI ^ e * x = onePlusI ^ e' * x')
    (hx : Odd (absSquared x).toNat) (hx' : Odd (absSquared x').toNat) : e = e' ∧ x = x' := by
  have hn : 2 ^ e * (absSquared x).toNat = 2 ^ e' * (absSquared x').toNat := by
    rw [← norm_onePlusI_pow_mul, ← norm_onePlusI_pow_mul, h]
  have key : ∀ {a b c d : ℕ}, 2 ^ a * c = 2 ^ b * d → Odd c → Odd d → a ≤ b := by
    intro a b c d h hc hd
    by_contra hlt
    obtain ⟨t, rfl⟩ : ∃ t, a = b + (t + 1) := ⟨a - b - 1, by omega⟩
    rw [pow_add, mul_assoc] at h
    have h2 := Nat.eq_of_mul_eq_mul_left (by positivity) h
    rw [← h2, pow_succ] at hd
    exact absurd hd (by simp [Nat.odd_iff, Nat.mul_assoc, Nat.mul_mod])
  have he : e = e' := le_antisymm (key hn hx hx') (key hn.symm hx' hx)
  subst he
  have hp : onePlusI ^ e ≠ 0 := pow_ne_zero _ (by decide)
  exact ⟨rfl, mul_left_cancel₀ hp h⟩

/-- `(1 + i)^e w`. -/
theorem mulOnePlusIPow_eq (w : AzGaussianInt) (e : ℕ) : mulOnePlusIPow w e = onePlusI ^ e * w := by
  have h2 : (⟨w.re <<< (e / 2), w.im <<< (e / 2)⟩ : AzGaussianInt) = ((2 ^ (e / 2) : ℕ) : AzGaussianInt) * w := by
    apply ext_toInt <;>
      simp only [mul_re_toInt, mul_im_toInt, natCast_re_toInt, natCast_im_toInt, AzInt.toInt_hShiftLeft] <;>
      push_cast <;> ring
  have hu : mulIPow (⟨w.re <<< (e / 2), w.im <<< (e / 2)⟩ : AzGaussianInt) (e / 2) = onePlusI ^ (2 * (e / 2)) * w := by
    rw [mulIPow_eq, h2, onePlusI_pow_two_mul]; ring
  unfold mulOnePlusIPow
  dsimp only
  rw [hu]
  split_ifs with ho
  · have he : e = 2 * (e / 2) + 1 := by omega
    conv_rhs => rw [he, pow_succ, mul_assoc, mul_comm onePlusI, ← mul_assoc]
    generalize onePlusI ^ (2 * (e / 2)) * w = u
    apply ext_toInt
    · show (AzInt.sub _ _).toInt = _
      rw [mul_re_toInt, onePlusI_re, onePlusI_im]
      exact (AzInt.toInt_sub _ _).trans (by ring)
    · show (AzInt.add _ _).toInt = _
      rw [mul_im_toInt, onePlusI_re, onePlusI_im]
      exact (AzInt.toInt_add _ _).trans (by ring)
  · have he : e = 2 * (e / 2) := by omega
    rw [← he]

/-! ### Removing `1 + i` -/

theorem trailingZeros_zero : (0 : AzNat).trailingZeros = none := by
  unfold AzNat.trailingZeros
  rw [ite_eq_left ((AzNat.toNat_eq_zero_iff 0).mp AzNat.toNat_zero)]

/-- The power of `2` in two natural numbers that are not both `0`. -/
theorem commonTwos_spec {A B : AzNat} (h : ¬ (A = 0 ∧ B = 0)) :
    2 ^ commonTwos A B ∣ A.toNat ∧ 2 ^ commonTwos A B ∣ B.toNat ∧
      ¬ (2 ^ (commonTwos A B + 1) ∣ A.toNat ∧ 2 ^ (commonTwos A B + 1) ∣ B.toNat) := by
  have fin : ∀ {n : AzNat}, n ≠ 0 → FiniteMultiplicity 2 n.toNat := fun {n} hn =>
    Nat.finiteMultiplicity_iff.mpr ⟨by norm_num, Nat.pos_of_ne_zero fun h0 => hn ((AzNat.eq_zero_iff_toNat n).mpr h0)⟩
  have nd : ∀ {n : AzNat}, n ≠ 0 → ¬ 2 ^ (multiplicity 2 n.toNat + 1) ∣ n.toNat := fun {n} hn =>
    (fin hn).not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
  unfold commonTwos
  by_cases hA : A = 0
  · have hB : B ≠ 0 := fun hB => h ⟨hA, hB⟩
    rw [hA, trailingZeros_zero, AzNat.trailingZeros_eq_padicValNat B hB]
    dsimp only
    exact ⟨by rw [AzNat.toNat_zero]; exact dvd_zero _, pow_multiplicity_dvd 2 _, fun h' => nd hB h'.2⟩
  · rw [AzNat.trailingZeros_eq_padicValNat A hA]
    by_cases hB : B = 0
    · rw [hB, trailingZeros_zero]
      dsimp only
      exact ⟨pow_multiplicity_dvd 2 _, by rw [AzNat.toNat_zero]; exact dvd_zero _, fun h' => nd hA h'.1⟩
    · rw [AzNat.trailingZeros_eq_padicValNat B hB]
      dsimp only
      refine ⟨(pow_dvd_pow 2 (min_le_left _ _)).trans (pow_multiplicity_dvd 2 _),
        (pow_dvd_pow 2 (min_le_right _ _)).trans (pow_multiplicity_dvd 2 _), fun h' => ?_⟩
      rcases min_choice (multiplicity 2 A.toNat) (multiplicity 2 B.toNat) with hm | hm
      · rw [hm] at h'; exact nd hA h'.1
      · rw [hm] at h'; exact nd hB h'.2

theorem isOdd_abs_iff (a : AzInt) : a.abs.isOdd = true ↔ Odd a.toInt := by
  rw [AzNat.isOdd_iff, ← AzInt.toNat_abs, Int.natAbs_odd]

theorem odd_absSquared_iff (z : AzGaussianInt) :
    Odd (absSquared z).toNat ↔ Odd (z.re.toInt * z.re.toInt + z.im.toInt * z.im.toInt) := by
  rw [← normInt, Int.odd_natCast]

theorem toInt_shiftRight_one (a : AzInt) : (a >>> 1).toInt = a.toInt / 2 := by
  rw [AzInt.toInt_hShiftRight, Int.shiftRight_eq_div_pow]; rfl

/-- **`z = (1 + i)^e x`**, and the norm of `x` is odd. -/
theorem removeOnePlusI_spec {z : AzGaussianInt} (hz : z ≠ 0) :
    z = onePlusI ^ (removeOnePlusI z).2 * (removeOnePlusI z).1 ∧ Odd (absSquared (removeOnePlusI z).1).toNat := by
  have hne : ¬ (z.re.abs = 0 ∧ z.im.abs = 0) := fun h =>
    hz ((eq_zero_iff_toInt z).mpr ⟨(abs_eq_zero_iff _).mp h.1, (abs_eq_zero_iff _).mp h.2⟩)
  obtain ⟨d1, d2, d3⟩ := commonTwos_spec hne
  set s := commonTwos z.re.abs z.im.abs with hs
  rw [← AzInt.toNat_abs, ← AzInt.toNat_abs] at d3
  rw [← AzInt.toNat_abs] at d1 d2
  -- the parts without the common power of `2`
  have key : ∀ a : AzInt, 2 ^ s ∣ a.toInt.natAbs → (a >>> s).toInt * 2 ^ s = a.toInt := fun a h => by
    rw [AzInt.toInt_hShiftRight, Int.shiftRight_eq_div_pow]
    exact Int.ediv_mul_cancel (by
      have := Int.natAbs_dvd_natAbs.mp (show ((2 : ℤ) ^ s).natAbs ∣ a.toInt.natAbs by
        rw [Int.natAbs_pow]; exact h)
      exact this)
  have e1 := key z.re d1
  have e2 := key z.im d2
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : AzGaussianInt, y₀ = ⟨z.re >>> s, z.im >>> s⟩ := ⟨_, rfl⟩
  have hz2 : z = ((2 ^ s : ℕ) : AzGaussianInt) * y₀ := by
    rw [hy₀]
    apply ext_toInt <;> simp only [mul_re_toInt, mul_im_toInt, natCast_re_toInt, natCast_im_toInt] <;>
      push_cast <;> linarith
  have hpar : ¬ (Even y₀.re.toInt ∧ Even y₀.im.toInt) := by
    rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    rw [hy₀] at hp hq
    dsimp only at hp hq
    refine d3 ⟨?_, ?_⟩
    · have : z.re.toInt = 2 ^ (s + 1) * p := by rw [← e1, hp, pow_succ]; ring
      rw [this, Int.natAbs_mul, Int.natAbs_pow]; exact Dvd.intro _ rfl
    · have : z.im.toInt = 2 ^ (s + 1) * q := by rw [← e2, hq, pow_succ]; ring
      rw [this, Int.natAbs_mul, Int.natAbs_pow]; exact Dvd.intro _ rfl
  -- the unit
  obtain ⟨y, hy⟩ : ∃ y, y = mulIPow y₀ (4 - s % 4) := ⟨_, rfl⟩
  have hzy : z = onePlusI ^ (2 * s) * y := by
    rw [hz2, hy, mulIPow_eq, onePlusI_pow_two_mul, mul_assoc, ← mul_assoc (i ^ s), ← pow_add, i_pow_mod,
      show (s + (4 - s % 4)) % 4 = 0 by omega, pow_zero, one_mul]
  have hpar' : ¬ (Even y.re.toInt ∧ Even y.im.toInt) := by
    rw [hy]
    rcases mulIPow_cases y₀ (4 - s % 4) with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    · exact hpar
    · rw [mulI_re, mulI_im, even_neg]; tauto
    · rw [neg_re_toInt, neg_im_toInt, even_neg, even_neg]; exact hpar
    · rw [divI_re, divI_im, even_neg]; tauto
  unfold removeOnePlusI
  rw [ite_eq_right hz]
  dsimp only
  rw [← hs, ← hy₀, ← hy]
  by_cases hodd : (y.re.abs.isOdd && y.im.abs.isOdd) = true
  · rw [ite_eq_left hodd]
    rw [Bool.and_eq_true, isOdd_abs_iff, isOdd_abs_iff] at hodd
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hodd
    dsimp only
    obtain ⟨x, hx⟩ : ∃ x : AzGaussianInt, x = ⟨(y.re + y.im) >>> 1, (y.im - y.re) >>> 1⟩ := ⟨_, rfl⟩
    rw [← hx]
    have x1 : x.re.toInt = p + q + 1 := by
      rw [hx]; dsimp only; rw [toInt_shiftRight_one, AzInt.toInt_add, hp, hq]; omega
    have x2 : x.im.toInt = q - p := by
      rw [hx]; dsimp only; rw [toInt_shiftRight_one, AzInt.toInt_sub, hp, hq]; omega
    have hyx : y = onePlusI * x := by
      apply ext_toInt <;> simp only [mul_re_toInt, mul_im_toInt, onePlusI_re, onePlusI_im] <;> rw [x1, x2] <;>
        first | (rw [hp]; ring) | (rw [hq]; ring)
    refine ⟨by rw [hzy, hyx, pow_succ, mul_assoc], ?_⟩
    rw [odd_absSquared_iff, x1, x2]
    exact ⟨p * p + p + q * q + q, by ring⟩
  · rw [ite_eq_right hodd]
    refine ⟨hzy, ?_⟩
    rw [Bool.and_eq_true, isOdd_abs_iff, isOdd_abs_iff] at hodd
    rw [odd_absSquared_iff]
    rcases Int.even_or_odd y.re.toInt with ⟨p, hp⟩ | ⟨p, hp⟩ <;> rcases Int.even_or_odd y.im.toInt with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact absurd ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ hpar'
    · rw [hp, hq]; exact ⟨2 * p * p + 2 * q * q + 2 * q, by ring⟩
    · rw [hp, hq]; exact ⟨2 * p * p + 2 * p + 2 * q * q, by ring⟩
    · exact absurd ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ hodd

/-! ### The content and the primitive part -/

/-- The parts have no common divisor. -/
def Primitive (q : AzGaussianInt) : Prop := Int.gcd q.re.toInt q.im.toInt = 1

/-- **`z = c q`** with a primitive `q`. -/
theorem contentAndPrimitivePart_spec {z : AzGaussianInt} (hz : z ≠ 0) :
    (contentAndPrimitivePart z).1.toNat ≠ 0 ∧
      z = (((contentAndPrimitivePart z).1.toNat : ℕ) : AzGaussianInt) * (contentAndPrimitivePart z).2 ∧
      Primitive (contentAndPrimitivePart z).2 := by
  have hg : (AzNat.gcd z.re.abs z.im.abs).toNat = Int.gcd z.re.toInt z.im.toInt := by
    rw [AzNat.toNat_gcd, ← AzInt.toNat_abs, ← AzInt.toNat_abs]; rfl
  have hg0 : Int.gcd z.re.toInt z.im.toInt ≠ 0 := fun h => by
    rw [Int.gcd_eq_zero_iff] at h
    exact hz ((eq_zero_iff_toInt z).mpr h)
  unfold contentAndPrimitivePart
  dsimp only
  rw [ite_eq_right (fun h => hg0 (by rw [← hg, h, AzNat.toNat_zero]))]
  dsimp only
  rw [hg]
  have q1 : (z.re.ediv (AzNat.gcd z.re.abs z.im.abs).toAzInt).toInt = z.re.toInt / Int.gcd z.re.toInt z.im.toInt := by
    rw [AzInt.toInt_ediv, toInt_toAzInt', hg]
  have q2 : (z.im.ediv (AzNat.gcd z.re.abs z.im.abs).toAzInt).toInt = z.im.toInt / Int.gcd z.re.toInt z.im.toInt := by
    rw [AzInt.toInt_ediv, toInt_toAzInt', hg]
  refine ⟨hg0, ?_, ?_⟩
  · apply ext_toInt <;> simp only [mul_re_toInt, mul_im_toInt, natCast_re_toInt, natCast_im_toInt]
    · rw [q1, zero_mul, sub_zero, mul_comm]
      exact (Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)).symm
    · rw [q2, zero_mul, add_zero, mul_comm]
      exact (Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)).symm
  · unfold Primitive
    rw [q1, q2]
    exact Int.gcd_div_gcd_div_gcd (Nat.pos_of_ne_zero hg0)

theorem conj_pow (z : AzGaussianInt) (n : ℕ) : (z ^ n).conj = z.conj ^ n :=
  toGaussianInt_injective (by
    rw [toGaussianInt_conj, toGaussianInt_pow', toGaussianInt_pow', toGaussianInt_conj, star_pow])

/-- **A primitive number with an odd norm is coprime to its conjugate.**  With `ua + vb = 1` and `N = 2t + 1`:
`2 = u (P + P̄) − vi (P − P̄)` and `1 = P P̄ − 2t`. -/
theorem isCoprime_conj {P : AzGaussianInt} (hp : Primitive P) (ho : Odd (absSquared P).toNat) :
    IsCoprime P P.conj := by
  set a := P.re.toInt
  set b := P.im.toInt
  have hb : a * Int.gcdA a b + b * Int.gcdB a b = 1 := by
    have := Int.gcd_eq_gcd_ab a b
    unfold Primitive at hp
    rw [hp] at this
    exact_mod_cast this.symm
  rw [odd_absSquared_iff] at ho
  obtain ⟨t, ht⟩ := ho
  set u := Int.gcdA a b
  set v := Int.gcdB a b
  refine ⟨P.conj - ⟨AzInt.ofInt (t * u), AzInt.ofInt (-(t * v))⟩, -⟨AzInt.ofInt (t * u), AzInt.ofInt (t * v)⟩, ?_⟩
  have one_re : (1 : AzGaussianInt).re.toInt = 1 := AzInt.toInt_one
  have one_im : (1 : AzGaussianInt).im.toInt = 0 := AzInt.toInt_zero
  have add_re : ∀ x y : AzGaussianInt, (x + y).re.toInt = x.re.toInt + y.re.toInt := fun x y => AzInt.toInt_add _ _
  have add_im : ∀ x y : AzGaussianInt, (x + y).im.toInt = x.im.toInt + y.im.toInt := fun x y => AzInt.toInt_add _ _
  apply ext_toInt
  · simp only [add_re, mul_re_toInt, sub_re_toInt, sub_im_toInt, neg_re_toInt, neg_im_toInt, conj_re_toInt,
      conj_im_toInt, AzInt.toInt_ofInt, one_re]
    linear_combination ht - 2 * t * hb
  · simp only [add_im, mul_im_toInt, sub_re_toInt, sub_im_toInt, neg_re_toInt, neg_im_toInt, conj_re_toInt,
      conj_im_toInt, AzInt.toInt_ofInt, one_im]
    ring

/-- A natural number that divides `1` is `1`. -/
theorem natCast_dvd_one {g : ℕ} (h : ((g : ℕ) : AzGaussianInt) ∣ 1) : g = 1 := by
  obtain ⟨y, hy⟩ := h
  have h1 := congrArg (fun z => (absSquared z).toNat) hy
  rw [absSquared_mul] at h1
  have h2 : (absSquared ((g : ℕ) : AzGaussianInt)).toNat = g * g := by
    have := normInt ((g : ℕ) : AzGaussianInt)
    rw [natCast_re_toInt, natCast_im_toInt] at this
    have : ((absSquared ((g : ℕ) : AzGaussianInt)).toNat : ℤ) = ((g * g : ℕ) : ℤ) := by rw [this]; push_cast; ring
    exact_mod_cast this
  have h3 : (absSquared (1 : AzGaussianInt)).toNat = 1 := by
    have h := normInt 1
    rw [show (1 : AzGaussianInt).re.toInt = 1 from AzInt.toInt_one,
      show (1 : AzGaussianInt).im.toInt = 0 from AzInt.toInt_zero] at h
    exact_mod_cast h
  rw [h2, h3] at h1
  have h4 := Nat.eq_one_of_mul_eq_one_right h1.symm
  exact Nat.eq_one_of_mul_eq_one_right h4

/-- A number is its content times a Gaussian integer. -/
theorem natCast_gcd_dvd (z : AzGaussianInt) : ((Int.gcd z.re.toInt z.im.toInt : ℕ) : AzGaussianInt) ∣ z := by
  refine ⟨⟨AzInt.ofInt (z.re.toInt / Int.gcd z.re.toInt z.im.toInt),
    AzInt.ofInt (z.im.toInt / Int.gcd z.re.toInt z.im.toInt)⟩, ?_⟩
  apply ext_toInt <;> simp only [mul_re_toInt, mul_im_toInt, natCast_re_toInt, natCast_im_toInt, AzInt.toInt_ofInt]
  · rw [zero_mul, sub_zero, mul_comm]; exact (Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)).symm
  · rw [zero_mul, add_zero, mul_comm]; exact (Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)).symm

theorem natCast_conj (g : ℕ) : ((g : ℕ) : AzGaussianInt).conj = g := by
  apply ext_toInt
  · rw [conj_re_toInt]
  · rw [conj_im_toInt, natCast_im_toInt, neg_zero]

theorem conj_mul (x y : AzGaussianInt) : (x * y).conj = x.conj * y.conj :=
  toGaussianInt_injective (by simp [toGaussianInt_conj])

/-- **Powers of a number that is coprime to its conjugate are primitive.** -/
theorem primitive_pow {P : AzGaussianInt} (h : IsCoprime P P.conj) (k : ℕ) : Primitive (P ^ k) := by
  have hc : IsCoprime (P ^ k) (P.conj ^ k) := h.pow
  obtain ⟨y, hy⟩ := natCast_gcd_dvd (P ^ k)
  have h1 : ((Int.gcd (P ^ k).re.toInt (P ^ k).im.toInt : ℕ) : AzGaussianInt) ∣ P ^ k := ⟨y, hy⟩
  have h2 : ((Int.gcd (P ^ k).re.toInt (P ^ k).im.toInt : ℕ) : AzGaussianInt) ∣ P.conj ^ k := by
    refine ⟨y.conj, ?_⟩
    rw [← conj_pow]
    conv_lhs => rw [hy]
    rw [conj_mul, natCast_conj]
  exact natCast_dvd_one (hc.isUnit_of_dvd' h1 h2).dvd

/-- **The content is unique.** -/
theorem content_unique {c c' : ℕ} {q q' : AzGaussianInt} (hc : c ≠ 0) (hc' : c' ≠ 0) (hq : Primitive q)
    (hq' : Primitive q') (h : ((c : ℕ) : AzGaussianInt) * q = ((c' : ℕ) : AzGaussianInt) * q') : c = c' ∧ q = q' := by
  have h1 := congrArg (fun z : AzGaussianInt => z.re.toInt) h
  have h2 := congrArg (fun z : AzGaussianInt => z.im.toInt) h
  simp only [mul_re_toInt, mul_im_toInt, natCast_re_toInt, natCast_im_toInt, zero_mul, sub_zero, add_zero] at h1 h2
  have hg : Int.gcd (c * q.re.toInt) (c * q.im.toInt) = Int.gcd (c' * q'.re.toInt) (c' * q'.im.toInt) := by rw [h1, h2]
  rw [Int.gcd_mul_left, Int.gcd_mul_left] at hg
  unfold Primitive at hq hq'
  rw [hq, hq', mul_one, mul_one, Int.natAbs_natCast, Int.natAbs_natCast] at hg
  subst hg
  have hc0 : (c : ℤ) ≠ 0 := by exact_mod_cast hc
  exact ⟨rfl, ext_toInt (mul_left_cancel₀ hc0 h1) (mul_left_cancel₀ hc0 h2)⟩

/-- **`P` is a greatest common divisor of `P^k` and its norm**, if it is coprime to its conjugate. -/
theorem isGcd_pow_norm {P : AzGaussianInt} (h : IsCoprime P P.conj) {k : ℕ} (hk : k ≠ 0) :
    IsGcd P (P ^ k) ((absSquared P).toNat : AzGaussianInt) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [← mul_conj]
  refine ⟨Dvd.intro_left _ (pow_succ P j).symm, Dvd.intro _ rfl, fun d d1 d2 => ?_⟩
  obtain ⟨α, β, hαβ⟩ : IsCoprime (P ^ j) P.conj := h.pow_left
  have : P = α * P ^ (j + 1) + β * (P * P.conj) := by
    rw [pow_succ]
    linear_combination (-P) * hαβ
  rw [this]
  exact dvd_add (Dvd.dvd.mul_left d1 _) (Dvd.dvd.mul_left d2 _)

/-! ### The odd root -/

theorem mulIPow_congr (z : AzGaussianInt) {m n : ℕ} (h : m % 4 = n % 4) : mulIPow z m = mulIPow z n := by
  rw [mulIPow_eq, mulIPow_eq, i_pow_mod m, i_pow_mod n, h]

theorem mulIPow_pow (w : AzGaussianInt) (m k : ℕ) : mulIPow w m ^ k = mulIPow (w ^ k) (m * k) := by
  rw [mulIPow_eq, mulIPow_eq, mul_pow, pow_mul]

theorem mulIPow_mulIPow (w : AzGaussianInt) (m n : ℕ) : mulIPow (mulIPow w m) n = mulIPow w (m + n) := by
  rw [mulIPow_eq, mulIPow_eq, mulIPow_eq, ← mul_assoc, ← pow_add, add_comm]

theorem sq_mod_four_of_odd {k : ℕ} (hk : k % 2 = 1) : k * k % 4 = 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t + 1 := ⟨k / 2, by omega⟩
  have : (2 * t + 1) * (2 * t + 1) = 4 * (t * t + t) + 1 := by ring
  rw [this]; omega

/-- `i^n z = z` only for a multiple `n` of `4`, if `z ≠ 0`. -/
theorem mulIPow_eq_self {z : AzGaussianInt} (hz : z ≠ 0) {n : ℕ} (h : mulIPow z n = z) : n % 4 = 0 := by
  have hne : ¬ (z.re.toInt = 0 ∧ z.im.toInt = 0) := fun h' => hz ((eq_zero_iff_toInt z).mpr h')
  rcases mulIPow_cases z n with ⟨h4, -⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
  · exact h4
  all_goals
    rw [e] at h
    have h1 := congrArg (fun y : AzGaussianInt => y.re.toInt) h
    have h2 := congrArg (fun y : AzGaussianInt => y.im.toInt) h
    simp only [mulI_re, mulI_im, divI_re, divI_im, neg_re_toInt, neg_im_toInt] at h1 h2
    exact absurd ⟨by omega, by omega⟩ hne

/-- **The unit is fixed**: the result is a `k`-th root of `z`. -/
theorem fixUnit_sound {w z R : AzGaussianInt} {k : ℕ} (hk : k % 2 = 1) (h : fixUnit w z k = some R) : R ^ k = z := by
  unfold fixUnit at h
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
  have hj' := List.find?_some hj
  rw [beq_iff_eq, pow_eq] at hj'
  rw [mulIPow_pow, ← hj']
  refine mulIPow_congr _ ?_
  rw [mul_assoc, Nat.mul_mod, sq_mod_four_of_odd hk, mul_one, Nat.mod_mod]

/-- **The unit is fixed**: an associate of a `k`-th root `W` of `z ≠ 0` is turned into `W`. -/
theorem fixUnit_complete {W z : AzGaussianInt} {k : ℕ} (hk : k % 2 = 1) (hz : z ≠ 0) (h : W ^ k = z) (a : ℕ) :
    fixUnit (mulIPow W a) z k = some W := by
  have hW0 : W ≠ 0 := by rintro rfl; exact hz (by rw [← h, zero_pow (by omega)])
  have hex : ∃ j ∈ List.range 4, (mulIPow ((mulIPow W a).pow k) j == z) = true := by
    refine ⟨(4 - a * k % 4) % 4, List.mem_range.mpr (Nat.mod_lt _ (by norm_num)), ?_⟩
    rw [beq_iff_eq, pow_eq, mulIPow_pow, mulIPow_mulIPow, h]
    have := mulIPow_congr z (show (a * k + (4 - a * k % 4) % 4) % 4 = 0 % 4 by omega)
    rw [this]; rfl
  cases hf : (List.range 4).find? fun j => mulIPow ((mulIPow W a).pow k) j == z with
  | none =>
    obtain ⟨j, hj, hj'⟩ := hex
    exact absurd hj' (by simpa using List.find?_eq_none.mp hf j hj)
  | some j =>
    have hR : fixUnit (mulIPow W a) z k = some (mulIPow (mulIPow W a) (j * k)) := by
      unfold fixUnit; rw [hf]; rfl
    rw [hR]
    have hs := fixUnit_sound hk hR
    rw [mulIPow_mulIPow] at hs ⊢
    -- `(i^b W)^k = W^k`, so `4` divides `bk`, and `b`
    rw [mulIPow_pow, h] at hs
    have h4 := mulIPow_eq_self hz hs
    have hb : (a + j * k) % 4 = 0 := by
      have h5 : (a + j * k) * k * k % 4 = 0 := by
        rw [Nat.mul_mod, h4, zero_mul, Nat.zero_mod]
      rw [mul_assoc, Nat.mul_mod, sq_mod_four_of_odd hk, mul_one, Nat.mod_mod] at h5
      exact h5
    have := mulIPow_congr W (show (a + j * k) % 4 = 0 % 4 from hb)
    rw [this]; rfl

theorem absSquared_natCast (g : ℕ) : (absSquared ((g : ℕ) : AzGaussianInt)).toNat = g * g := by
  have := normInt ((g : ℕ) : AzGaussianInt)
  rw [natCast_re_toInt, natCast_im_toInt] at this
  have : ((absSquared ((g : ℕ) : AzGaussianInt)).toNat : ℤ) = ((g * g : ℕ) : ℤ) := by rw [this]; push_cast; ring
  exact_mod_cast this

/-- The root of a perfect power. -/
theorem kthRoot?_pow {m : AzNat} {r k : ℕ} (hk : k ≠ 0) (h : m.toNat = r ^ k) :
    ∃ x, AzNat.kthRoot? m k = some x ∧ x.toNat = r := by
  obtain ⟨h1, h2⟩ := AzNat.kthRoot?_spec m (Nat.pos_of_ne_zero hk)
  cases hc : AzNat.kthRoot? m k with
  | none => exact absurd ⟨r, h.symm⟩ (h2 hc)
  | some x => exact ⟨x, rfl, Nat.pow_left_injective hk ((h1 x hc).trans h)⟩

/-- **The candidate is an associate of the root.** -/
theorem oddRootCandidate_complete {W z : AzGaussianInt} {k : ℕ} (hk : k % 2 = 1) (hz : z ≠ 0) (h : W ^ k = z) :
    ∃ a, oddRootCandidate z k = some (mulIPow W a) := by
  have hk0 : k ≠ 0 := by omega
  have hW0 : W ≠ 0 := by rintro rfl; exact hz (by rw [← h, zero_pow hk0])
  -- the powers of `1 + i`
  obtain ⟨hW, hWo⟩ := removeOnePlusI_spec hW0
  obtain ⟨hzx, hxo⟩ := removeOnePlusI_spec hz
  set v := (removeOnePlusI W).2
  set W₀ := (removeOnePlusI W).1
  have hpow : onePlusI ^ (removeOnePlusI z).2 * (removeOnePlusI z).1 = onePlusI ^ (v * k) * W₀ ^ k := by
    rw [← hzx, ← h]
    conv_lhs => rw [hW]
    rw [mul_pow, ← pow_mul]
  obtain ⟨he, hx⟩ := onePlusI_pow_mul_unique hpow hxo (by rw [absSquared_pow]; exact hWo.pow)
  have hW₀0 : W₀ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hW; exact hW0 hW
  -- the contents
  obtain ⟨c0ne, hW₀, hP⟩ := contentAndPrimitivePart_spec hW₀0
  set c₀ := (contentAndPrimitivePart W₀).1.toNat
  set P := (contentAndPrimitivePart W₀).2
  have hPo : Odd (absSquared P).toNat := by
    have : Odd (absSquared W₀).toNat := hWo
    rw [hW₀, absSquared_mul, absSquared_natCast] at this
    exact (Nat.odd_mul.mp this).2
  have hcop := isCoprime_conj hP hPo
  have hx0 : (removeOnePlusI z).1 ≠ 0 := by rw [hx]; exact pow_ne_zero _ hW₀0
  obtain ⟨cne, hxc, hq⟩ := contentAndPrimitivePart_spec hx0
  obtain ⟨hc, hqP⟩ := content_unique (c' := c₀ ^ k) cne (pow_ne_zero _ c0ne) hq (primitive_pow hcop k) (by
    rw [← hxc, hx]
    conv_lhs => rw [hW₀]
    rw [mul_pow, Nat.cast_pow])
  -- the two roots of natural numbers
  obtain ⟨wc, hwc, hwcv⟩ := kthRoot?_pow hk0 hc
  obtain ⟨pn, hpn, hpnv⟩ := kthRoot?_pow (m := absSquared (contentAndPrimitivePart (removeOnePlusI z).1).2)
    (r := (absSquared P).toNat) hk0 (by rw [hqP, absSquared_pow])
  -- the greatest common divisor
  have hgcd : gcd (contentAndPrimitivePart (removeOnePlusI z).1).2 ⟨pn.toAzInt, 0⟩ = canonicalizeUnit P := by
    have e : (⟨pn.toAzInt, 0⟩ : AzGaussianInt) = ((absSquared P).toNat : AzGaussianInt) := by
      apply ext_toInt
      · rw [natCast_re_toInt, ← hpnv]; rfl
      · rw [natCast_im_toInt]; exact AzInt.toInt_zero
    rw [e, hqP]
    exact (gcd_unique (isGcd_pow_norm hcop hk0).canonicalizeUnit (canonicalizeUnit_isCanonical P)).symm
  refine ⟨canonicalUnitIPow P, ?_⟩
  unfold oddRootCandidate
  dsimp only
  rw [ite_eq_right (by rw [he, Nat.mul_mod_left]; simp), hwc, hpn]
  dsimp only
  rw [hgcd, he, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk0), mulOnePlusIPow_eq]
  congr 1
  have e2 : (⟨(canonicalizeUnit P).re * wc.toAzInt, (canonicalizeUnit P).im * wc.toAzInt⟩ : AzGaussianInt)
      = ((c₀ : ℕ) : AzGaussianInt) * canonicalizeUnit P := by
    apply ext_toInt <;> simp only [mul_re_toInt, mul_im_toInt, natCast_re_toInt, natCast_im_toInt]
    · rw [AzInt.toInt_mul, toInt_toAzInt', hwcv]; ring
    · rw [AzInt.toInt_mul, toInt_toAzInt', hwcv]; ring
  rw [e2]
  unfold canonicalizeUnit
  rw [mulIPow_eq, mulIPow_eq]
  conv_rhs => rw [hW, hW₀]
  ring

/-- **`oddRoot z k = some w`** exactly when `w^k = z`, for an odd `k` and `z ≠ 0`. -/
theorem oddRoot_eq_some_iff {z : AzGaussianInt} (hz : z ≠ 0) {k : ℕ} (hk : k % 2 = 1) (w : AzGaussianInt) :
    oddRoot z k = some w ↔ w ^ k = z := by
  unfold oddRoot
  constructor
  · intro h
    obtain ⟨c, -, hc⟩ := Option.bind_eq_some_iff.mp h
    exact fixUnit_sound hk hc
  · intro h
    obtain ⟨a, ha⟩ := oddRootCandidate_complete hk hz h
    rw [ha, Option.bind_some]
    exact fixUnit_complete hk hz h a

/-! ### All roots -/

theorem mem_sqrtStep (l : List AzGaussianInt) (w : AzGaussianInt) : w ∈ sqrtStep l ↔ w * w ∈ l := by
  unfold sqrtStep
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨r, hr, hw⟩
    obtain ⟨s, hs, hsr⟩ := List.mem_filterMap.mp hr
    have h1 := (checkedSqrt_sound hsr).1
    have : w = -r ∨ w = r := by simpa using hw
    rcases this with rfl | rfl
    · rw [neg_mul_neg, h1]; exact hs
    · rw [h1]; exact hs
  · intro h
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (checkedSqrt_complete (z := w * w) rfl)
    refine ⟨r, List.mem_filterMap.mpr ⟨_, h, hr⟩, ?_⟩
    rcases (sq_eq_iff_of_checkedSqrt hr w).mp rfl with h' | h' <;> simp [h']

theorem mem_iterate_sqrtStep (e : ℕ) (l : List AzGaussianInt) (w : AzGaussianInt) :
    w ∈ sqrtStep^[e] l ↔ w ^ 2 ^ e ∈ l := by
  induction e generalizing w with
  | zero => simp
  | succ e ih => rw [Function.iterate_succ_apply', mem_sqrtStep, ih, pow_succ, pow_mul', sq]

/-- **The candidates are exactly the `n`-th roots.** -/
theorem mem_rootCandidates {z : AzGaussianInt} (hz : z ≠ 0) {n : ℕ} (hn : n ≠ 0) (w : AzGaussianInt) :
    w ∈ rootCandidates z n ↔ w ^ n = z := by
  have hne : AzNat.ofNat n ≠ 0 := fun h => hn (by
    have := congrArg AzNat.toNat h
    rwa [AzNat.toNat_ofNat, AzNat.toNat_zero] at this)
  have he : (AzNat.ofNat n).trailingZeros.getD 0 = multiplicity 2 n := by
    rw [AzNat.trailingZeros_eq_padicValNat _ hne, AzNat.toNat_ofNat]; rfl
  have hfin : FiniteMultiplicity 2 n := Nat.finiteMultiplicity_iff.mpr ⟨by norm_num, Nat.pos_of_ne_zero hn⟩
  obtain ⟨m, hm⟩ := pow_multiplicity_dvd 2 n
  have hmodd : m % 2 = 1 := by
    by_contra hc
    obtain ⟨t, ht⟩ : ∃ t, m = 2 * t := ⟨m / 2, by omega⟩
    exact hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _) ⟨t, by rw [pow_succ, mul_assoc, ← ht]; exact hm⟩
  have hshift : n >>> multiplicity 2 n = m := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_eq_mul_right (by positivity) hm
  unfold rootCandidates
  dsimp only
  rw [he, hshift, mem_iterate_sqrtStep]
  have hstart : ∀ y : AzGaussianInt, y ∈ (if m = 1 then [z] else (oddRoot z m).toList) ↔ y ^ m = z := fun y => by
    split_ifs with h1
    · rw [h1, pow_one, List.mem_singleton]
    · rw [Option.mem_toList, oddRoot_eq_some_iff hz hmodd]
  rw [hstart, ← pow_mul, ← hm]

/-! ### The principal root -/

/-- **The principal `n`-th root**: any root for an odd `n`; a positive real part, or the real part `0` and a positive
imaginary part, for `n ≡ 2 (mod 4)`; canonical unit form if `4` divides `n`.  `0` is principal. -/
def IsPrincipalRoot (n : ℕ) (w : AzGaussianInt) : Prop :=
  w = 0 ∨ (if n % 2 = 1 then True
    else if n % 4 = 2 then 0 < w.re.toInt ∨ (w.re.toInt = 0 ∧ 0 < w.im.toInt)
    else 0 < w.re.toInt ∧ -w.re.toInt < w.im.toInt ∧ w.im.toInt ≤ w.re.toInt)

theorem mulIPow_zero_right (z : AzGaussianInt) : mulIPow z 0 = z := rfl

/-- Numbers that divide each other are associates. -/
theorem exists_mulIPow_of_dvd_dvd {g g' : AzGaussianInt} (h1 : g ∣ g') (h2 : g' ∣ g) : ∃ k, g = mulIPow g' k := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  by_cases h0 : g = 0
  · rw [h0, zero_mul] at ha
    exact ⟨0, by rw [h0, ha]; rfl⟩
  · have hab : b * a = 1 := by
      have : g * (b * a) = g * 1 := by
        rw [mul_one, mul_comm b a, ← mul_assoc, ← ha, ← hb]
      exact mul_left_cancel₀ h0 this
    obtain ⟨k, hk⟩ := exists_mulIPow_of_mul_eq_one hab
    exact ⟨k, by rw [← hk, hb, mul_comm]⟩

/-- **`xⁿ ∣ yⁿ` gives `x ∣ y`**: the Gaussian integers are integrally closed. -/
theorem dvd_of_pow_dvd_pow {x y : AzGaussianInt} {n : ℕ} (hn : n ≠ 0) (h : x ^ n ∣ y ^ n) : x ∣ y := by
  have h1 : x.toGaussianInt ^ n ∣ y.toGaussianInt ^ n := by
    rw [← toGaussianInt_pow', ← toGaussianInt_pow']
    exact (map_dvd_iff ringEquivGaussianInt).mpr h
  exact (map_dvd_iff ringEquivGaussianInt).mp ((IsIntegrallyClosed.pow_dvd_pow_iff hn).mp h1)

/-- **Numbers with the same `n`-th power are associates.** -/
theorem exists_mulIPow_of_pow_eq {w r : AzGaussianInt} {n : ℕ} (hn : n ≠ 0) (h : w ^ n = r ^ n) :
    ∃ j, w = mulIPow r j := by
  exact exists_mulIPow_of_dvd_dvd (dvd_of_pow_dvd_pow hn (h ▸ dvd_refl _)) (dvd_of_pow_dvd_pow hn (h ▸ dvd_refl _))

/-- **The principal root is unique.** -/
theorem IsPrincipalRoot.eq_of_pow_eq {w r : AzGaussianInt} {n : ℕ} (hn : n ≠ 0) (hw : IsPrincipalRoot n w)
    (hr : IsPrincipalRoot n r) (h : w ^ n = r ^ n) : w = r := by
  by_cases hr0 : r = 0
  · rw [hr0, zero_pow hn] at h
    rw [hr0]; exact pow_eq_zero_iff hn |>.mp h
  have hw0 : w ≠ 0 := fun h0 => hr0 (by
    rw [h0, zero_pow hn] at h; exact (pow_eq_zero_iff hn).mp h.symm)
  obtain ⟨j, hj⟩ := exists_mulIPow_of_pow_eq hn h
  have hjn : j * n % 4 = 0 := by
    rw [hj, mulIPow_pow] at h
    exact mulIPow_eq_self (pow_ne_zero n hr0) h
  unfold IsPrincipalRoot at hw hr
  have hw' := hw.resolve_left hw0
  have hr' := hr.resolve_left hr0
  by_cases h1 : n % 2 = 1
  · have hj4 : j % 4 = 0 := by
      have h5 : j * n * n % 4 = 0 := by rw [Nat.mul_mod, hjn, zero_mul, Nat.zero_mod]
      rw [mul_assoc, Nat.mul_mod, sq_mod_four_of_odd h1, mul_one, Nat.mod_mod] at h5
      exact h5
    rw [hj, mulIPow_congr r (show j % 4 = 0 % 4 from hj4)]; rfl
  rw [ite_eq_right h1] at hw' hr'
  have hne : ¬ (r.re.toInt = 0 ∧ r.im.toInt = 0) := fun h' => hr0 ((eq_zero_iff_toInt r).mpr h')
  by_cases h2 : n % 4 = 2
  · rw [ite_eq_left h2] at hw' hr'
    have hj2 : j % 4 = 0 ∨ j % 4 = 2 := by
      rw [Nat.mul_mod, h2] at hjn
      have := Nat.mod_lt j (show 0 < 4 by norm_num)
      omega
    rw [hj] at hw' ⊢
    rcases mulIPow_cases r j with ⟨-, e⟩ | ⟨h4, -⟩ | ⟨-, e⟩ | ⟨h4, -⟩
    · exact e
    · omega
    · rw [e] at hw'
      simp only [neg_re_toInt, neg_im_toInt] at hw'
      omega
    · omega
  · rw [ite_eq_right h2] at hw' hr'
    have c1 : IsCanonical w := Or.inr hw'
    have c2 : IsCanonical r := Or.inr hr'
    rw [← c1.canonicalizeUnit_eq, ← c2.canonicalizeUnit_eq, hj, canonicalizeUnit_mulIPow]

theorem compare_zero_gt (a : AzInt) : AzInt.compare a 0 = .gt ↔ 0 < a.toInt := by
  rw [AzInt.compare_eq_compare_toInt, AzInt.toInt_zero]; exact compare_gt_iff_gt

theorem compare_zero_eq (a : AzInt) : AzInt.compare a 0 = .eq ↔ a.toInt = 0 := by
  rw [AzInt.compare_eq_compare_toInt, AzInt.toInt_zero]; exact compare_eq_iff_eq

/-- **The root is a principal `n`-th root.** -/
theorem checkedRoot_sound {z w : AzGaussianInt} {n : ℕ} (h : checkedRoot z n = some w) :
    w ^ n = z ∧ IsPrincipalRoot n w := by
  unfold checkedRoot at h
  by_cases hn : n = 0
  · rw [ite_eq_left hn] at h; exact absurd h (by simp)
  rw [ite_eq_right hn] at h
  by_cases hz : z = 0
  · rw [ite_eq_left hz, Option.some.injEq] at h
    rw [← h, hz]
    exact ⟨zero_pow hn, Or.inl rfl⟩
  rw [ite_eq_right hz] at h
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  have hcn : c ^ n = z := (mem_rootCandidates hz hn c).mp (List.mem_of_getLast? hc)
  have hc0 : c ≠ 0 := by rintro rfl; exact hz (by rw [← hcn, zero_pow hn])
  have hne : ¬ (c.re.toInt = 0 ∧ c.im.toInt = 0) := fun h' => hc0 ((eq_zero_iff_toInt c).mpr h')
  unfold IsPrincipalRoot
  by_cases h1 : n % 2 = 1
  · rw [ite_eq_left h1, ite_eq_left h1]
    exact ⟨hcn, Or.inr trivial⟩
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : n % 4 = 2
  · rw [ite_eq_left h2, ite_eq_left h2]
    have ht : (AzInt.compare c.re 0 = .gt || (AzInt.compare c.re 0 = .eq && AzInt.compare c.im 0 = .gt)) = true
        ↔ (0 < c.re.toInt ∨ (c.re.toInt = 0 ∧ 0 < c.im.toInt)) := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff, compare_zero_gt, compare_zero_eq]
    by_cases hT : (AzInt.compare c.re 0 = .gt || (AzInt.compare c.re 0 = .eq && AzInt.compare c.im 0 = .gt)) = true
    · rw [ite_eq_left hT]
      exact ⟨hcn, Or.inr (ht.mp hT)⟩
    · rw [ite_eq_right hT]
      have hev : Even n := Nat.even_iff.mpr (by omega)
      refine ⟨by rw [hev.neg_pow, hcn], Or.inr ?_⟩
      have h5 : ¬ (0 < c.re.toInt ∨ (c.re.toInt = 0 ∧ 0 < c.im.toInt)) := fun h' => hT (ht.mpr h')
      simp only [neg_re_toInt, neg_im_toInt]
      omega
  · rw [ite_eq_right h2, ite_eq_right h2]
    have h4 : n % 4 = 0 := by omega
    refine ⟨?_, ?_⟩
    · unfold canonicalizeUnit
      rw [mulIPow_pow, hcn, mulIPow_congr z (show canonicalUnitIPow c * n % 4 = 0 % 4 by
        rw [Nat.mul_mod, h4, mul_zero])]
      rfl
    · rcases canonicalizeUnit_isCanonical c with h' | h'
      · exact Or.inl h'
      · exact Or.inr h'

/-- **`checkedRoot z n = none`** exactly when `z` is not an `n`-th power, for `n ≠ 0`. -/
theorem checkedRoot_eq_none_iff (z : AzGaussianInt) {n : ℕ} (hn : n ≠ 0) :
    checkedRoot z n = none ↔ ¬ ∃ w, w ^ n = z := by
  constructor
  · rintro h ⟨w, hw⟩
    unfold checkedRoot at h
    rw [ite_eq_right hn] at h
    by_cases hz : z = 0
    · rw [ite_eq_left hz] at h; exact absurd h (by simp)
    rw [ite_eq_right hz, Option.map_eq_none_iff, List.getLast?_eq_none_iff] at h
    have := (mem_rootCandidates hz hn w).mpr hw
    rw [h] at this
    exact absurd this (by simp)
  · intro h
    cases hc : checkedRoot z n with
    | none => rfl
    | some r => exact absurd ⟨r, (checkedRoot_sound hc).1⟩ h

/-- **`checkedRoot z n = some w`** exactly when `w` is the principal `n`-th root of `z`, for `n ≠ 0`. -/
theorem checkedRoot_eq_some_iff (z w : AzGaussianInt) {n : ℕ} (hn : n ≠ 0) :
    checkedRoot z n = some w ↔ w ^ n = z ∧ IsPrincipalRoot n w := by
  refine ⟨checkedRoot_sound, fun ⟨h1, h2⟩ => ?_⟩
  cases hc : checkedRoot z n with
  | none => exact absurd ⟨w, h1⟩ ((checkedRoot_eq_none_iff z hn).mp hc)
  | some r =>
    obtain ⟨h3, h4⟩ := checkedRoot_sound hc
    rw [h4.eq_of_pow_eq hn h2 (h3.trans h1.symm)]

/-! ### The list of all roots -/

theorem mem_lexInsert (w y : AzGaussianInt) (l : List AzGaussianInt) : y ∈ lexInsert w l ↔ y = w ∨ y ∈ l := by
  induction l with
  | nil => simp [lexInsert]
  | cons x l ih =>
    unfold lexInsert
    split_ifs with h1 h2
    · rw [h1]; simp
    · simp
    · rw [List.mem_cons, ih, List.mem_cons]; tauto

theorem lexInsert_sorted (w : AzGaussianInt) {l : List AzGaussianInt} (h : l.Pairwise LexLt) :
    (lexInsert w l).Pairwise LexLt := by
  induction l with
  | nil => simp [lexInsert]
  | cons x l ih =>
    rw [List.pairwise_cons] at h
    unfold lexInsert
    split_ifs with h1 h2
    · exact List.pairwise_cons.mpr h
    · have hwx : LexLt w x := by
        rw [lexLe_iff] at h2
        have : ¬ (w.re.toInt = x.re.toInt ∧ w.im.toInt = x.im.toInt) := fun h' => h1 (ext_toInt h'.1 h'.2)
        unfold LexLt; omega
      refine List.pairwise_cons.mpr ⟨fun y hy => ?_, List.pairwise_cons.mpr h⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hwx
      · have := h.1 y hy
        unfold LexLt at hwx this ⊢; omega
    · have hxw : LexLt x w := by
        have h5 : ¬ (w.re.toInt < x.re.toInt ∨ (w.re.toInt = x.re.toInt ∧ w.im.toInt ≤ x.im.toInt)) :=
          fun h' => h2 ((lexLe_iff w x).mpr h')
        unfold LexLt; omega
      refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih h.2⟩
      rcases (mem_lexInsert w y l).mp hy with rfl | hy
      · exact hxw
      · exact h.1 y hy

theorem mem_foldr_lexInsert (l : List AzGaussianInt) (y : AzGaussianInt) : y ∈ l.foldr lexInsert [] ↔ y ∈ l := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.foldr_cons, mem_lexInsert, ih, List.mem_cons]

theorem foldr_lexInsert_sorted (l : List AzGaussianInt) : (l.foldr lexInsert []).Pairwise LexLt := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.foldr_cons]; exact lexInsert_sorted x ih

/-- **The list has exactly the `n`-th roots**, for `n ≠ 0`. -/
theorem mem_checkedRoots (z w : AzGaussianInt) {n : ℕ} (hn : n ≠ 0) : w ∈ checkedRoots z n ↔ w ^ n = z := by
  unfold checkedRoots
  rw [ite_eq_right hn]
  by_cases hz : z = 0
  · rw [ite_eq_left hz, hz, List.mem_singleton]
    exact ⟨fun h => by rw [h, zero_pow hn], fun h => (pow_eq_zero_iff hn).mp h⟩
  · rw [ite_eq_right hz, mem_foldr_lexInsert, mem_rootCandidates hz hn]

/-- **The list is strictly increasing.** -/
theorem checkedRoots_sorted (z : AzGaussianInt) (n : ℕ) : (checkedRoots z n).Pairwise LexLt := by
  unfold checkedRoots
  split_ifs
  · simp
  · simp
  · exact foldr_lexInsert_sorted _

end Azurite.AzGaussianInt
