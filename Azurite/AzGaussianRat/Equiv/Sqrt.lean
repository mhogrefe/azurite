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

public import Azurite.AzGaussianRat.Sqrt
public import Azurite.AzGaussianRat.Instances
public import Azurite.AzGaussianRat.Equiv.Pow
public import Azurite.AzGaussianInt.Equiv.Root

@[expose] public section

/-!
# Square roots of Gaussian rationals: specification

* `checkedSqrt_eq_some_iff`: `checkedSqrt z = some w` exactly when `w * w = z` and the numerator of `w` is principal
  (`AzGaussianInt.SqrtPrincipal`: a positive real part, or the real part `0` and a non-negative imaginary part; the
  denominator is positive, so this is the same condition on `w`).
* `checkedSqrt_eq_none_iff`: `checkedSqrt z = none` exactly when `z` is not a square in `ℚ(i)`.
* `mem_checkedSqrts`, `checkedSqrts_sorted`: the list has exactly the square roots, in strictly increasing order (`LexLt`).

For the completeness: if `(R/D)² = S/L` then `(R L)² = (S L) D²`, so `D` divides `R L` because the Gaussian integers are
integrally closed (`AzGaussianInt.dvd_of_pow_dvd_pow`), and `S L` is the square of `R L / D`.

The file also has the tools shared with the `n`-th root: the value `gaussianIntVal` is injective, `ofNumDen n d` has a
numerator proportional to `n` (`ofNumDen_prop`), and the principal conditions do not change under a positive proportion.
-/

namespace Azurite.AzGaussianRat

open AzGaussianInt (SqrtPrincipal IsPrincipalRoot ext_toInt eq_zero_iff_toInt mul_re_toInt mul_im_toInt natCast_re_toInt
  natCast_im_toInt)

/-! ### Values -/

theorem gaussianIntVal_injective : Function.Injective gaussianIntVal := fun a b h => by
  have h1 := congrArg QuadraticAlgebra.re h
  have h2 := congrArg QuadraticAlgebra.im h
  simp only [gaussianIntVal] at h1 h2
  exact ext_toInt (by exact_mod_cast h1) (by exact_mod_cast h2)

theorem gaussianIntVal_natCast (n : ℕ) : gaussianIntVal (n : AzGaussianInt) = (n : GaussianRat) := by
  ext
  · simp only [gaussianIntVal, natCast_re_toInt, QuadraticAlgebra.re_natCast]; norm_cast
  · simp only [gaussianIntVal, natCast_im_toInt, QuadraticAlgebra.im_natCast]; norm_cast

theorem gaussianIntVal_zero : gaussianIntVal 0 = 0 := by
  have := gaussianIntVal_natCast 0
  rwa [Nat.cast_zero, Nat.cast_zero] at this

theorem gaussianIntVal_npow (n : AzGaussianInt) (k : ℕ) : gaussianIntVal (n ^ k) = gaussianIntVal n ^ k := by
  rw [← AzGaussianInt.pow_eq, gaussianIntVal_pow]

theorem natCast_ne_zero_gaussianInt {n : ℕ} (h : n ≠ 0) : ((n : ℕ) : AzGaussianInt) ≠ 0 := fun h' => by
  have := ((eq_zero_iff_toInt _).mp h').1
  rw [natCast_re_toInt] at this
  exact h (by exact_mod_cast this)

/-- The numerator `0` is the number `0`. -/
theorem eq_zero_of_num {z : AzGaussianRat} (h : z.num = 0) : z = 0 := by
  apply toGaussianRat_injective
  have := toGaussianRat_mul_den z
  rw [h, gaussianIntVal_zero] at this
  rw [toGaussianRat_zero]
  exact (mul_eq_zero.mp this).resolve_right (natCast_ne_zero_gaussianRat z.den_toNat_ne_zero)

theorem zero_num : (0 : AzGaussianRat).num = 0 := rfl

theorem ofNumDen_num_den (z : AzGaussianRat) : ofNumDen z.num z.den = z := by
  apply toGaussianRat_injective
  have hD := natCast_ne_zero_gaussianRat z.den_toNat_ne_zero
  exact mul_right_cancel₀ hD ((toGaussianRat_ofNumDen_mul z.num z.den_nz).trans (toGaussianRat_mul_den z).symm)

theorem neg_eq_ofNumDen (z : AzGaussianRat) : -z = ofNumDen (-z.num) z.den := by
  have := ofNumDen_num_den (-z)
  rw [neg_num, neg_den] at this
  exact this.symm

/-- **The numerator of `ofNumDen n d` is proportional to `n`.** -/
theorem ofNumDen_prop (n : AzGaussianInt) {d : AzNat} (hd : d ≠ 0) :
    (ofNumDen n d).num.re.toInt * d.toNat = n.re.toInt * (ofNumDen n d).den.toNat ∧
      (ofNumDen n d).num.im.toInt * d.toNat = n.im.toInt * (ofNumDen n d).den.toNat := by
  have h := toGaussianRat_ofNumDen n d hd
  have hd' : (d.toNat : ℚ) ≠ 0 := by exact_mod_cast toNat_ne_zero_of_ne hd
  have hD : ((ofNumDen n d).den.toNat : ℚ) ≠ 0 := by exact_mod_cast (ofNumDen n d).den_toNat_ne_zero
  have h1 := congrArg QuadraticAlgebra.re h
  have h2 := congrArg QuadraticAlgebra.im h
  rw [toGaussianRat_re, div_eq_div_iff hD hd'] at h1
  rw [toGaussianRat_im, div_eq_div_iff hD hd'] at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-! ### The principal conditions under a positive proportion -/

theorem lt_iff_of_prop {a b a' b' : ℤ} {d D : ℕ} (hd : 0 < d) (hD : 0 < D) (ha : a * d = a' * D) (hb : b * d = b' * D) :
    a < b ↔ a' < b' := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hD' : (0 : ℤ) < D := by exact_mod_cast hD
  constructor
  · intro h
    have := mul_lt_mul_of_pos_right h hd'
    rw [ha, hb] at this
    exact lt_of_mul_lt_mul_right this hD'.le
  · intro h
    have := mul_lt_mul_of_pos_right h hD'
    rw [← ha, ← hb] at this
    exact lt_of_mul_lt_mul_right this hd'.le

section Proportion

variable {x y : AzGaussianInt} {d D : ℕ} (hd : 0 < d) (hD : 0 < D) (hre : x.re.toInt * d = y.re.toInt * D)
  (him : x.im.toInt * d = y.im.toInt * D)

include hd hD hre him

theorem sqrtPrincipal_of_prop : SqrtPrincipal x ↔ SqrtPrincipal y := by
  have h1 := lt_iff_of_prop (a := 0) (a' := 0) hd hD (by ring) hre
  have h2 := lt_iff_of_prop (b := 0) (b' := 0) hd hD hre (by ring)
  have h3 := lt_iff_of_prop (b := 0) (b' := 0) hd hD him (by ring)
  have h0 : x.re.toInt = 0 ↔ y.re.toInt = 0 := by omega
  unfold SqrtPrincipal
  simp only [← not_lt, h0, h1, h3]

theorem isPrincipalRoot_of_prop (n : ℕ) : IsPrincipalRoot n x ↔ IsPrincipalRoot n y := by
  have h1 := lt_iff_of_prop (a := 0) (a' := 0) hd hD (by ring) hre
  have h2 := lt_iff_of_prop (b := 0) (b' := 0) hd hD hre (by ring)
  have h3 := lt_iff_of_prop (a := 0) (a' := 0) hd hD (by ring) him
  have h4 := lt_iff_of_prop (b := 0) (b' := 0) hd hD him (by ring)
  have h5 := lt_iff_of_prop (a := -x.re.toInt) (a' := -y.re.toInt) hd hD (by rw [neg_mul, neg_mul, hre]) him
  have h6 := lt_iff_of_prop hd hD hre him
  have h0 : x.re.toInt = 0 ↔ y.re.toInt = 0 := by omega
  have h0' : x.im.toInt = 0 ↔ y.im.toInt = 0 := by omega
  unfold IsPrincipalRoot
  rw [eq_zero_iff_toInt, eq_zero_iff_toInt]
  simp only [← not_lt, h0, h0', h1, h3, h5, h6]

end Proportion

/-! ### The principal square root -/

/-- **The root is a principal square root.** -/
theorem checkedSqrt_sound {z w : AzGaussianRat} (h : checkedSqrt z = some w) : w * w = z ∧ SqrtPrincipal w.num := by
  unfold checkedSqrt at h
  by_cases hz : z = 0
  · rw [ite_eq_left hz, Option.some.injEq] at h
    rw [← h, hz, zero_num]
    exact ⟨mul_zero 0, Or.inr ⟨AzInt.toInt_zero, le_of_eq AzInt.toInt_zero.symm⟩⟩
  rw [ite_eq_right hz] at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨h1, h2⟩ := AzGaussianInt.checkedSqrt_sound hr
  have hL := natCast_ne_zero_gaussianRat z.den_toNat_ne_zero
  refine ⟨toGaussianRat_injective ?_, ?_⟩
  · have hv := toGaussianRat_ofNumDen_mul r z.den_nz
    have hT := congrArg gaussianIntVal h1
    rw [gaussianIntVal_mul, show (⟨z.num.re * z.den.toAzInt, z.num.im * z.den.toAzInt⟩ : AzGaussianInt)
      = scaleNum z.num z.den from rfl, gaussianIntVal_scaleNum, ← toGaussianRat_mul_den, ← hv] at hT
    rw [toGaussianRat_mul]
    refine mul_right_cancel₀ (mul_ne_zero hL hL) ?_
    linear_combination hT
  · obtain ⟨p1, p2⟩ := ofNumDen_prop r z.den_nz
    exact (sqrtPrincipal_of_prop (Nat.pos_of_ne_zero z.den_toNat_ne_zero)
      (Nat.pos_of_ne_zero (ofNumDen r z.den).den_toNat_ne_zero) p1 p2).mpr h2

/-- **A square has a root.** -/
theorem checkedSqrt_isSome {z w : AzGaussianRat} (h : w * w = z) : (checkedSqrt z).isSome = true := by
  unfold checkedSqrt
  by_cases hz : z = 0
  · rw [ite_eq_left hz]; rfl
  rw [ite_eq_right hz, Option.isSome_map]
  have hD0 := w.den_toNat_ne_zero
  have hD := natCast_ne_zero_gaussianRat hD0
  have hL := natCast_ne_zero_gaussianRat z.den_toNat_ne_zero
  have hT : (⟨z.num.re * z.den.toAzInt, z.num.im * z.den.toAzInt⟩ : AzGaussianInt)
      = z.num * ((z.den.toNat : ℕ) : AzGaussianInt) := gaussianIntVal_injective (by
    rw [show (⟨z.num.re * z.den.toAzInt, z.num.im * z.den.toAzInt⟩ : AzGaussianInt) = scaleNum z.num z.den from rfl,
      gaussianIntVal_scaleNum, gaussianIntVal_mul, gaussianIntVal_natCast])
  rw [hT]
  -- `(R L)² = (S L) D²`
  have hv := congrArg toGaussianRat h
  rw [toGaussianRat_mul] at hv
  have key : (w.num * ((z.den.toNat : ℕ) : AzGaussianInt)) ^ 2
      = z.num * ((z.den.toNat : ℕ) : AzGaussianInt) * ((w.den.toNat : ℕ) : AzGaussianInt) ^ 2 :=
    gaussianIntVal_injective (by
      simp only [gaussianIntVal_npow, gaussianIntVal_mul, gaussianIntVal_natCast]
      rw [← toGaussianRat_mul_den w, ← toGaussianRat_mul_den z, ← hv]
      ring)
  obtain ⟨m, hm⟩ := AzGaussianInt.dvd_of_pow_dvd_pow (n := 2) (by norm_num) (Dvd.intro_left _ key.symm)
  have hD' : ((w.den.toNat : ℕ) : AzGaussianInt) ^ 2 ≠ 0 := pow_ne_zero _ (natCast_ne_zero_gaussianInt hD0)
  have hm2 : m * m = z.num * ((z.den.toNat : ℕ) : AzGaussianInt) := by
    refine mul_right_cancel₀ hD' ?_
    rw [← key, hm]
    ring
  exact AzGaussianInt.checkedSqrt_complete hm2

/-- The principal square root is unique. -/
theorem sqrtPrincipal_unique {w w' : AzGaussianRat} (h : w * w = w' * w') (hw : SqrtPrincipal w.num)
    (hw' : SqrtPrincipal w'.num) : w = w' := by
  rcases mul_self_eq_mul_self_iff.mp h with h1 | h1
  · exact h1
  · have hn : w.num = -w'.num := by rw [h1, neg_num]
    unfold SqrtPrincipal at hw hw'
    rw [hn, AzGaussianInt.neg_re_toInt, AzGaussianInt.neg_im_toInt] at hw
    have h0 : w'.num = 0 := (eq_zero_iff_toInt _).mpr ⟨by omega, by omega⟩
    rw [h1, eq_zero_of_num h0, neg_zero]

/-- **`checkedSqrt z = some w`** exactly when `w` is the principal square root of `z`. -/
theorem checkedSqrt_eq_some_iff (z w : AzGaussianRat) : checkedSqrt z = some w ↔ w * w = z ∧ SqrtPrincipal w.num := by
  refine ⟨checkedSqrt_sound, fun ⟨h1, h2⟩ => ?_⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (checkedSqrt_isSome h1)
  obtain ⟨h3, h4⟩ := checkedSqrt_sound hr
  rw [hr, sqrtPrincipal_unique (h3.trans h1.symm) h4 h2]

/-- **`checkedSqrt z = none`** exactly when `z` is not a square. -/
theorem checkedSqrt_eq_none_iff (z : AzGaussianRat) : checkedSqrt z = none ↔ ¬ ∃ w, w * w = z := by
  constructor
  · rintro h ⟨w, hw⟩
    have := checkedSqrt_isSome hw
    rw [h] at this
    exact absurd this (by simp)
  · intro h
    cases hc : checkedSqrt z with
    | none => rfl
    | some r => exact absurd ⟨r, (checkedSqrt_sound hc).1⟩ h

/-! ### The list of all square roots -/

/-- The strict order by the real part and then the imaginary part. -/
def LexLt (z w : AzGaussianRat) : Prop :=
  z.toGaussianRat.re < w.toGaussianRat.re ∨
    (z.toGaussianRat.re = w.toGaussianRat.re ∧ z.toGaussianRat.im < w.toGaussianRat.im)

/-- With a common denominator, the order is the order of the numerators. -/
theorem lexLt_ofNumDen {a b : AzGaussianInt} {d : AzNat} (hd : d ≠ 0) (h : AzGaussianInt.LexLt a b) :
    LexLt (ofNumDen a d) (ofNumDen b d) := by
  have hpos : (0 : ℚ) < d.toNat := by exact_mod_cast Nat.pos_of_ne_zero (toNat_ne_zero_of_ne hd)
  unfold LexLt
  rw [toGaussianRat_ofNumDen a d hd, toGaussianRat_ofNumDen b d hd]
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl (div_lt_div_of_pos_right (by exact_mod_cast h) hpos)
  · exact Or.inr ⟨by show (a.re.toInt : ℚ) / _ = (b.re.toInt : ℚ) / _; rw [h1],
      div_lt_div_of_pos_right (by exact_mod_cast h2) hpos⟩

/-- **The list has exactly the square roots.** -/
theorem mem_checkedSqrts (z w : AzGaussianRat) : w ∈ checkedSqrts z ↔ w * w = z := by
  unfold checkedSqrts
  cases hc : checkedSqrt z with
  | none => simpa using fun h => (checkedSqrt_eq_none_iff z).mp hc ⟨w, h⟩
  | some r =>
    have hr := (checkedSqrt_sound hc).1
    dsimp only
    by_cases h0 : r = 0
    · rw [ite_eq_left h0, List.mem_singleton, ← hr, h0, mul_zero]
      exact ⟨fun h => by rw [h, mul_zero], fun h => mul_self_eq_zero.mp h⟩
    · rw [ite_eq_right h0, ← hr, mul_self_eq_mul_self_iff]
      split_ifs <;> simp [or_comm]

/-- **The list is strictly increasing.** -/
theorem checkedSqrts_sorted (z : AzGaussianRat) : (checkedSqrts z).Pairwise LexLt := by
  unfold checkedSqrts
  cases hc : checkedSqrt z with
  | none => simp
  | some r =>
    dsimp only
    by_cases h0 : r = 0
    · rw [ite_eq_left h0]; simp
    · rw [ite_eq_right h0]
      have hn : ¬ (r.num.re.toInt = 0 ∧ r.num.im.toInt = 0) := fun h =>
        h0 (eq_zero_of_num ((eq_zero_iff_toInt _).mpr h))
      by_cases hl : AzGaussianInt.lexLe r.num (-r.num) = true
      · rw [ite_eq_left hl]
        have h1 := (AzGaussianInt.lexLe_iff _ _).mp hl
        rw [AzGaussianInt.neg_re_toInt, AzGaussianInt.neg_im_toInt] at h1
        have : LexLt r (-r) := by
          rw [neg_eq_ofNumDen]
          conv_lhs => rw [← ofNumDen_num_den r]
          refine lexLt_ofNumDen r.den_nz ?_
          unfold AzGaussianInt.LexLt
          rw [AzGaussianInt.neg_re_toInt, AzGaussianInt.neg_im_toInt]
          omega
        simpa using this
      · rw [ite_eq_right hl]
        have h1 : ¬ (r.num.re.toInt < -r.num.re.toInt ∨ (r.num.re.toInt = -r.num.re.toInt ∧ r.num.im.toInt ≤ -r.num.im.toInt)) :=
          fun h => hl ((AzGaussianInt.lexLe_iff _ _).mpr (by
            rw [AzGaussianInt.neg_re_toInt, AzGaussianInt.neg_im_toInt]; exact h))
        have : LexLt (-r) r := by
          rw [neg_eq_ofNumDen]
          conv_rhs => rw [← ofNumDen_num_den r]
          refine lexLt_ofNumDen r.den_nz ?_
          unfold AzGaussianInt.LexLt
          rw [AzGaussianInt.neg_re_toInt, AzGaussianInt.neg_im_toInt]
          omega
        simpa using this

end Azurite.AzGaussianRat
