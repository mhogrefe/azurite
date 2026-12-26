/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianInt.Sqrt
public import Azurite.AzGaussianInt.Equiv.Units
public import Azurite.AzGaussianInt.Instances
public import Azurite.AzNat.Equiv.CeilingSqrt
public import Azurite.AzNat.Equiv.Parity
public import Azurite.AzNat.Equiv.ShiftRight

@[expose] public section

/-!
# Specifications of the square roots of Gaussian integers

* `checkedSqrt_eq_some_iff`: `checkedSqrt z = some w` exactly when `w² = z` and `w` is the principal root (`SqrtPrincipal`).
* `checkedSqrt_eq_none_iff`: `checkedSqrt z = none` exactly when `z` is not a square.
* `mem_checkedSqrts`, `checkedSqrts_sorted`: the list has exactly the square roots, in strictly increasing order.
-/

namespace Azurite.AzGaussianInt

/-- The principal one of two opposite numbers: a positive real part, or the real part `0` and a nonnegative imaginary
part. -/
def SqrtPrincipal (w : AzGaussianInt) : Prop := 0 < w.re.toInt ∨ (w.re.toInt = 0 ∧ 0 ≤ w.im.toInt)

/-- The strict order by the real part and then the imaginary part. -/
def LexLt (z w : AzGaussianInt) : Prop :=
  z.re.toInt < w.re.toInt ∨ (z.re.toInt = w.re.toInt ∧ z.im.toInt < w.im.toInt)

theorem mul_re_toInt (z w : AzGaussianInt) : (z * w).re.toInt = z.re.toInt * w.re.toInt - z.im.toInt * w.im.toInt := by
  have := congrArg Zsqrtd.re (toGaussianInt_mul z w)
  rw [toGaussianInt_re, Zsqrtd.re_mul] at this
  simp only [toGaussianInt_re, toGaussianInt_im] at this
  linarith

theorem mul_im_toInt (z w : AzGaussianInt) : (z * w).im.toInt = z.re.toInt * w.im.toInt + z.im.toInt * w.re.toInt := by
  have := congrArg Zsqrtd.im (toGaussianInt_mul z w)
  rw [toGaussianInt_im, Zsqrtd.im_mul] at this
  simp only [toGaussianInt_re, toGaussianInt_im] at this
  linarith

theorem eq_iff_toInt (z w : AzGaussianInt) : z = w ↔ z.re.toInt = w.re.toInt ∧ z.im.toInt = w.im.toInt :=
  ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => ext_toInt h.1 h.2⟩

theorem mul_self_eq_iff (w z : AzGaussianInt) : w * w = z ↔
    w.re.toInt * w.re.toInt - w.im.toInt * w.im.toInt = z.re.toInt ∧ 2 * (w.re.toInt * w.im.toInt) = z.im.toInt := by
  rw [eq_iff_toInt, mul_re_toInt, mul_im_toInt]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

/-- The value of an integer with a given sign. -/
theorem toInt_mkNorm' (s : Bool) (n : AzNat) :
    (AzInt.mkNorm s n).toInt = if s then (n.toNat : ℤ) else -(n.toNat : ℤ) := by
  unfold AzInt.mkNorm AzInt.toInt
  split_ifs <;> simp_all [AzNat.toNat_zero]

/-- The sign and the absolute value of an integer. -/
theorem sign_abs (a : AzInt) : (a.sign = true ∧ a.toInt = a.abs.toNat) ∨
    (a.sign = false ∧ a.toInt = -(a.abs.toNat : ℤ) ∧ 0 < a.abs.toNat) := by
  have h : a.toInt = if a.sign then (a.abs.toNat : ℤ) else -(a.abs.toNat : ℤ) := rfl
  cases hs : a.sign
  · right
    rw [hs] at h
    refine ⟨rfl, by simpa using h, Nat.pos_of_ne_zero fun h0 => ?_⟩
    have := a.zero_sign ((AzNat.eq_zero_iff_toNat _).mpr h0)
    rw [hs] at this
    exact absurd this (by simp)
  · left
    rw [hs] at h
    exact ⟨rfl, by simpa using h⟩

theorem abs_eq_zero_iff (a : AzInt) : a.abs = 0 ↔ a.toInt = 0 := by
  rw [AzNat.eq_zero_iff_toNat]
  rcases sign_abs a with ⟨-, h⟩ | ⟨-, h, -⟩ <;> rw [h] <;> omega

theorem toNat_absSquared_eq (z : AzGaussianInt) :
    ((absSquared z).toNat : ℤ) = z.re.toInt * z.re.toInt + z.im.toInt * z.im.toInt := by
  rw [toNat_absSquared_cast, Zsqrtd.norm_def]
  simp only [toGaussianInt_re, toGaussianInt_im]
  ring

theorem toInt_toAzInt' (n : AzNat) : n.toAzInt.toInt = n.toNat := rfl

/-- The two halves as integers. -/
theorem sqrtHalves_spec {a : AzInt} {n : AzNat} (h : a.abs.toNat ≤ n.toNat) :
    ((sqrtHalves a n).1.toNat : ℤ) = n.toNat + a.toInt ∧ ((sqrtHalves a n).2.toNat : ℤ) = n.toNat - a.toInt := by
  unfold sqrtHalves
  rcases sign_abs a with ⟨hs, ha⟩ | ⟨hs, ha, -⟩
  · rw [hs, ite_eq_left rfl, AzNat.toNat_add, AzNat.toNat_sub, ha]
    omega
  · rw [hs, ite_eq_right (by simp), AzNat.toNat_add, AzNat.toNat_sub, ha]
    omega

/-- **The square root is a principal square root.** -/
theorem checkedSqrt_sound {z w : AzGaussianInt} (h : checkedSqrt z = some w) : w * w = z ∧ SqrtPrincipal w := by
  unfold checkedSqrt at h
  rw [mul_self_eq_iff]
  unfold SqrtPrincipal
  by_cases hb : z.im.abs = 0
  · rw [ite_eq_left hb] at h
    have hb0 := (abs_eq_zero_iff _).mp hb
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    have hr2 : ((r.toNat : ℤ)) ^ 2 = z.re.abs.toNat := by
      exact_mod_cast (AzNat.checkedSqrt_eq_some_iff _ _).mp hr
    rcases sign_abs z.re with ⟨hs, ha⟩ | ⟨hs, ha, -⟩
    · rw [ite_eq_left hs]
      simp only [toInt_toAzInt', AzInt.toInt_zero]
      exact ⟨⟨by rw [ha, ← hr2]; ring, by rw [hb0]; ring⟩, by omega⟩
    · rw [ite_eq_right (by rw [hs]; simp)]
      simp only [toInt_toAzInt', AzInt.toInt_zero]
      exact ⟨⟨by rw [ha, ← hr2]; ring, by rw [hb0]; ring⟩, Or.inr ⟨by trivial, Int.natCast_nonneg _⟩⟩
  · rw [ite_eq_right hb] at h
    have hb0 : z.im.toInt ≠ 0 := fun h' => hb ((abs_eq_zero_iff _).mpr h')
    cases hn : AzNat.checkedSqrt (absSquared z) with
    | none => rw [hn] at h; exact absurd h (by simp)
    | some n =>
    rw [hn] at h
    dsimp only at h
    have hn2 := (AzNat.checkedSqrt_eq_some_iff _ _).mp hn
    have hN : (n.toNat : ℤ) ^ 2 = z.re.toInt * z.re.toInt + z.im.toInt * z.im.toInt := by
      rw [← toNat_absSquared_eq, ← hn2]; push_cast; rfl
    -- `|a| ≤ n`
    have hle : z.re.abs.toNat ≤ n.toNat := by
      have h1 : (z.re.abs.toNat : ℤ) ^ 2 ≤ (n.toNat : ℤ) ^ 2 := by
        rw [hN]
        rcases sign_abs z.re with ⟨-, ha⟩ | ⟨-, ha, -⟩ <;> rw [ha] <;> nlinarith [mul_self_nonneg z.im.toInt]
      have := abs_le_of_sq_le_sq' h1 (by positivity)
      exact_mod_cast this.2
    obtain ⟨hX, hY⟩ := sqrtHalves_spec hle
    generalize sqrtHalves z.re n = H at h hX hY
    by_cases hodd : H.1.isOdd = true
    · rw [ite_eq_left hodd] at h; exact absurd h (by simp)
    rw [ite_eq_right hodd] at h
    have hev : Even H.1.toNat := Nat.not_odd_iff_even.mp fun h' => hodd ((AzNat.isOdd_iff _).mpr h')
    cases hx : AzNat.checkedSqrt (H.1 >>> 1) with
    | none => rw [hx] at h; exact absurd h (by simp)
    | some x =>
    cases hy : AzNat.checkedSqrt (H.2 >>> 1) with
    | none => rw [hx, hy] at h; exact absurd h (by simp)
    | some y =>
    rw [hx, hy] at h
    obtain rfl := Option.some.inj h
    have hx2 := (AzNat.checkedSqrt_eq_some_iff _ _).mp hx
    have hy2 := (AzNat.checkedSqrt_eq_some_iff _ _).mp hy
    rw [AzNat.toNat_hShiftRight, Nat.shiftRight_eq_div_pow, pow_one] at hx2 hy2
    obtain ⟨t, ht⟩ := hev
    have ev2 : Even H.2.toNat := by
      have : (H.2.toNat : ℤ) = 2 * t - 2 * z.re.toInt := by rw [hY]; omega
      exact ⟨(t - z.re.toInt).toNat, by omega⟩
    obtain ⟨t', ht'⟩ := ev2
    have k1 : 2 * (x.toNat : ℤ) ^ 2 = n.toNat + z.re.toInt := by
      have : x.toNat ^ 2 = t := by rw [hx2]; omega
      have : ((x.toNat ^ 2 : ℕ) : ℤ) = t := by exact_mod_cast this
      push_cast at this
      omega
    have k2 : 2 * (y.toNat : ℤ) ^ 2 = n.toNat - z.re.toInt := by
      have : y.toNat ^ 2 = t' := by rw [hy2]; omega
      have : ((y.toNat ^ 2 : ℕ) : ℤ) = t' := by exact_mod_cast this
      push_cast at this
      omega
    simp only [toInt_toAzInt', toInt_mkNorm']
    -- `(2xy)² = b²`
    have hsq : (2 * ((x.toNat : ℤ) * y.toNat)) ^ 2 = z.im.toInt ^ 2 := by nlinarith
    have hxy : 2 * ((x.toNat : ℤ) * y.toNat) = |z.im.toInt| := by
      have := abs_eq_abs.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp hsq)
      rwa [abs_of_nonneg (by positivity)] at this
    have hx0 : 0 < (x.toNat : ℤ) := by
      by_contra hc
      have : (x.toNat : ℤ) = 0 := by omega
      rw [this] at hxy
      simp only [zero_mul, mul_zero] at hxy
      exact hb0 (abs_eq_zero.mp hxy.symm)
    refine ⟨?_, Or.inl hx0⟩
    rcases sign_abs z.im with ⟨hs, hbv⟩ | ⟨hs, hbv, -⟩
    · rw [ite_eq_left hs]
      rw [abs_of_nonneg (by omega)] at hxy
      exact ⟨by nlinarith, hxy⟩
    · rw [ite_eq_right (by rw [hs]; simp)]
      rw [abs_of_neg (by omega)] at hxy
      exact ⟨by nlinarith, by linarith⟩

/-- **A square has a square root.** -/
theorem checkedSqrt_complete {z w : AzGaussianInt} (h : w * w = z) : (checkedSqrt z).isSome = true := by
  rw [mul_self_eq_iff] at h
  obtain ⟨h1, h2⟩ := h
  set c := w.re.toInt
  set d := w.im.toInt
  have some_of : ∀ (m : AzNat) (t : ℕ), t ^ 2 = m.toNat → ∃ r, AzNat.checkedSqrt m = some r := fun m t ht => by
    cases hc : AzNat.checkedSqrt m with
    | some r => exact ⟨r, rfl⟩
    | none => exact absurd ⟨t, ht⟩ ((AzNat.checkedSqrt_eq_none_iff m).mp hc)
  have habs : ∀ a : AzInt, ((a.abs.toNat : ℕ) : ℤ) = |a.toInt| := fun a => by
    rcases sign_abs a with ⟨-, ha⟩ | ⟨-, ha, -⟩ <;> rw [ha]
    · rw [abs_of_nonneg (by positivity)]
    · rw [abs_neg, abs_of_nonneg (by positivity)]
  unfold checkedSqrt
  by_cases hb : z.im.abs = 0
  · rw [ite_eq_left hb]
    have hb0 := (abs_eq_zero_iff _).mp hb
    have hcd : c = 0 ∨ d = 0 := by
      rw [hb0] at h2
      rcases mul_eq_zero.mp (by linarith : c * d = 0) with h | h
      · exact Or.inl h
      · exact Or.inr h
    obtain ⟨r, hr⟩ := some_of z.re.abs (c.natAbs + d.natAbs) (by
      have h4 : (((c.natAbs + d.natAbs) ^ 2 : ℕ) : ℤ) = (z.re.abs.toNat : ℤ) := by
        rw [habs, ← h1]
        push_cast
        rcases hcd with h | h <;> rw [h] <;> simp [sq]
      exact_mod_cast h4)
    rw [hr]; rfl
  · rw [ite_eq_right hb]
    have hb0 : z.im.toInt ≠ 0 := fun h' => hb ((abs_eq_zero_iff _).mpr h')
    have hN : ((absSquared z).toNat : ℤ) = (c * c + d * d) ^ 2 := by
      rw [toNat_absSquared_eq, ← h1, ← h2]; ring
    obtain ⟨n, hn⟩ := some_of (absSquared z) (c.natAbs ^ 2 + d.natAbs ^ 2) (by
      have : (((c.natAbs ^ 2 + d.natAbs ^ 2) ^ 2 : ℕ) : ℤ) = ((absSquared z).toNat : ℤ) := by
        rw [hN]; push_cast; rw [sq_abs, sq_abs]; ring
      exact_mod_cast this)
    rw [hn]
    dsimp only
    have hn2 := (AzNat.checkedSqrt_eq_some_iff _ _).mp hn
    have hnv : (n.toNat : ℤ) = c * c + d * d := by
      have h3 : (n.toNat : ℤ) ^ 2 = (c * c + d * d) ^ 2 := by rw [← hN, ← hn2]; push_cast; rfl
      have h4 := abs_eq_abs.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp h3)
      rwa [abs_of_nonneg (by positivity), abs_of_nonneg (by nlinarith [mul_self_nonneg c, mul_self_nonneg d])] at h4
    have hle : z.re.abs.toNat ≤ n.toNat := by
      have : ((z.re.abs.toNat : ℕ) : ℤ) ≤ n.toNat := by
        rw [habs, hnv, ← h1, abs_le]
        constructor <;> nlinarith [mul_self_nonneg c, mul_self_nonneg d]
      exact_mod_cast this
    obtain ⟨hX, hY⟩ := sqrtHalves_spec hle
    generalize sqrtHalves z.re n = H at hX hY
    have hX' : H.1.toNat = 2 * c.natAbs ^ 2 := by
      have : (((2 * c.natAbs ^ 2 : ℕ)) : ℤ) = H.1.toNat := by
        rw [hX, hnv, ← h1]; push_cast; rw [sq_abs]; ring
      exact_mod_cast this.symm
    have hY' : H.2.toNat = 2 * d.natAbs ^ 2 := by
      have : (((2 * d.natAbs ^ 2 : ℕ)) : ℤ) = H.2.toNat := by
        rw [hY, hnv, ← h1]; push_cast; rw [sq_abs]; ring
      exact_mod_cast this.symm
    rw [ite_eq_right (fun ho => by
      have := (AzNat.isOdd_iff _).mp ho
      rw [hX'] at this
      exact absurd this (by simp))]
    obtain ⟨x, hx⟩ := some_of (H.1 >>> 1) c.natAbs (by
      rw [AzNat.toNat_hShiftRight, Nat.shiftRight_eq_div_pow, hX']; omega)
    obtain ⟨y, hy⟩ := some_of (H.2 >>> 1) d.natAbs (by
      rw [AzNat.toNat_hShiftRight, Nat.shiftRight_eq_div_pow, hY']; omega)
    rw [hx, hy]; rfl

/-- Two principal numbers with the same square are equal. -/
theorem SqrtPrincipal.eq_of_sq {w w' : AzGaussianInt} (hw : SqrtPrincipal w) (hw' : SqrtPrincipal w')
    (h : w * w = w' * w') : w = w' := by
  have h1 : (w - w') * (w + w') = 0 := by rw [sub_mul, mul_add, mul_add, h]; ring
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact sub_eq_zero.mp h2
  · have e : w = -w' := eq_neg_of_add_eq_zero_left h2
    unfold SqrtPrincipal at hw hw'
    rw [e] at hw
    simp only [neg_re_toInt, neg_im_toInt] at hw
    have h3 : w' = 0 := (eq_zero_iff_toInt _).mpr (by omega)
    rw [e, h3]; rfl

/-- **`checkedSqrt z = some w`** exactly when `w` is the principal square root of `z`. -/
theorem checkedSqrt_eq_some_iff (z w : AzGaussianInt) : checkedSqrt z = some w ↔ w * w = z ∧ SqrtPrincipal w := by
  refine ⟨checkedSqrt_sound, fun ⟨h1, h2⟩ => ?_⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (checkedSqrt_complete h1)
  obtain ⟨h3, h4⟩ := checkedSqrt_sound hr
  rw [hr, h4.eq_of_sq h2 (h3.trans h1.symm)]

/-- **`checkedSqrt z = none`** exactly when `z` is not a square. -/
theorem checkedSqrt_eq_none_iff (z : AzGaussianInt) : checkedSqrt z = none ↔ ¬ ∃ w, w * w = z := by
  constructor
  · rintro h ⟨w, hw⟩
    have := checkedSqrt_complete hw
    rw [h] at this
    exact absurd this (by simp)
  · intro h
    cases hc : checkedSqrt z with
    | none => rfl
    | some r => exact absurd ⟨r, (checkedSqrt_sound hc).1⟩ h

/-- The square roots of `z` are a principal root and its negative. -/
theorem sq_eq_iff_of_checkedSqrt {z r : AzGaussianInt} (h : checkedSqrt z = some r) (w : AzGaussianInt) :
    w * w = z ↔ w = r ∨ w = -r := by
  have hr := (checkedSqrt_sound h).1
  constructor
  · intro hw
    have h1 : (w - r) * (w + r) = 0 := by rw [sub_mul, mul_add, mul_add, hw, hr]; ring
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inl (sub_eq_zero.mp h2)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  · rintro (rfl | rfl)
    · exact hr
    · rw [neg_mul_neg, hr]

/-- **The list has exactly the square roots.** -/
theorem mem_checkedSqrts (z w : AzGaussianInt) : w ∈ checkedSqrts z ↔ w * w = z := by
  unfold checkedSqrts
  cases hc : checkedSqrt z with
  | none => simpa using fun h => (checkedSqrt_eq_none_iff z).mp hc ⟨w, h⟩
  | some r =>
    dsimp only
    rw [sq_eq_iff_of_checkedSqrt hc]
    split_ifs with h0 h1
    · rw [h0]; simp
    · simp
    · simp [or_comm]

/-- **The list is strictly increasing.** -/
theorem checkedSqrts_sorted (z : AzGaussianInt) : (checkedSqrts z).Pairwise LexLt := by
  unfold checkedSqrts
  cases hc : checkedSqrt z with
  | none => simp
  | some r =>
    dsimp only
    have hp := (checkedSqrt_sound hc).2
    unfold SqrtPrincipal at hp
    split_ifs with h0 h1
    · simp
    · exfalso
      rw [lexLe_iff] at h1
      simp only [neg_re_toInt, neg_im_toInt] at h1
      exact h0 ((eq_zero_iff_toInt _).mpr (by omega))
    · rw [List.pairwise_pair]
      unfold LexLt
      simp only [neg_re_toInt, neg_im_toInt]
      have : ¬ (r.re.toInt = 0 ∧ r.im.toInt = 0) := fun h => h0 ((eq_zero_iff_toInt _).mpr h)
      omega

end Azurite.AzGaussianInt
