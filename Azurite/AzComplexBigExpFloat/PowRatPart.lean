/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.PowRatRoot
public import Azurite.AzRat.Equiv.Shift
public import Azurite.AzGaussianRat.ToString

@[expose] public section

/-!
# A part of `z ^ w` for Gaussian rationals

`powRatPart sn z w` is the real part (the imaginary part for `sn`) of `z ^ w` for Gaussian rationals `z ≠ 0` and `w`, correctly
rounded (`powRatPart_eq`).

`exactPart?` finds the parts that are rational, and their values, in the form `q · part(r ^ h) · 2 ^ s` (`RatPow`):

* `w` real, `z` on an axis or a diagonal: the part is `|z|^u c`.  It is rational if and only if `c = 0`, or `4c²` is an integer,
  `|z|² = t ^ n` with a rational `t`, and `t ^ m c²` is a square, where `u = m / n`.
* `w` real, another `z`: both parts are rational if the principal `n`-th root of `z` is in `ℚ(i)`, otherwise they are both
  irrational.
* `w` not real: a part is rational only for `z = 1`, or if it is `0`, which needs `|z| = 1`.  This uses Schanuel's conjecture.

A rational part is rounded once.  If it has many digits, a bracket is tried first.  The certified loop for an irrational part ends.
-/

namespace Azurite

open AzBigExpFloat AzComplexBigExpFloat Filter Topology

/-! ### Rational values -/

/-- The rational number `q · part(r ^ h) · 2 ^ s`. -/
structure RatPow where
  /-- Is it the imaginary part of `r ^ h`? -/
  sn : Bool
  /-- The factor. -/
  q : AzRat
  /-- The base. -/
  r : AzGaussianRat
  /-- The exponent. -/
  h : ℤ
  /-- The exponent of `2`. -/
  s : ℤ

namespace RatPow

/-- A rational number. -/
def const (q : AzRat) : RatPow := ⟨false, q, 1, 0, 0⟩

/-- `q · part(r ^ h)`. -/
def value (e : RatPow) : AzRat :=
  let x := e.r.zpow e.h
  e.q * if e.sn then x.im else x.re

/-- The number. -/
noncomputable def real (e : RatPow) : ℝ := (e.value.toRat : ℝ) * 2 ^ e.s

/-- A bound for the number of bits of `q · part(r ^ h)`. -/
def size (e : RatPow) : ℕ :=
  e.q.num.size + e.q.den.size + e.h.natAbs * (e.r.num.re.abs.size + e.r.num.im.abs.size + e.r.den.size)

/-- The number, rounded. -/
def round (e : RatPow) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  let r := ofAzRatRound e.value p mode
  (r.1 <<< AzInt.ofInt e.s, r.2)

theorem real_eq (e : RatPow) : e.real = e.q.toRat * partOf e.sn (e.r.toComplex ^ e.h) * 2 ^ e.s := by
  have h : ∀ x : AzGaussianRat, (((if e.sn then x.im else x.re : AzRat).toRat : ℚ) : ℝ) = partOf e.sn x.toComplex :=
    fun x => by cases e.sn <;> rfl
  unfold real value
  dsimp only
  rw [AzRat.toRat_mul, Rat.cast_mul, h, AzGaussianRat.toComplex_zpow]

theorem real_const (q : AzRat) : (const q).real = q.toRat := by
  rw [real_eq]
  show (q.toRat : ℝ) * partOf false ((1 : AzGaussianRat).toComplex ^ (0 : ℤ)) * 2 ^ (0 : ℤ) = _
  rw [zpow_zero, zpow_zero, mul_one]
  show (q.toRat : ℝ) * (1 : ℂ).re = _
  rw [Complex.one_re, mul_one]

theorem round_eq (e : RatPow) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    e.round p mode = roundVal p mode (some ((e.real : ℝ) : EReal)) := by
  have h := roundVal_mul_two_zpow p mode (e.value.toRat : ℝ) (AzInt.ofInt e.s)
  rw [AzInt.toInt_ofInt] at h
  unfold round real
  dsimp only
  rw [ofAzRatRound_eq_roundVal]
  exact h.symm

end RatPow

/-! ### On an axis or a diagonal -/

/-- The exponent of `2` in a rational number. -/
def ratTwoVal (t : AzRat) : ℕ × ℕ := (t.num.trailingZeros.getD 0, t.den.trailingZeros.getD 0)

/-- `t` without its power of `2`. -/
def ratOddPart (t : AzRat) : AzRat := (t >>> (ratTwoVal t).1) <<< (ratTwoVal t).2

theorem ratOddPart_mul (t : AzRat) :
    (t.toRat : ℝ) = (ratOddPart t).toRat * 2 ^ (((ratTwoVal t).1 : ℤ) - ((ratTwoVal t).2 : ℤ)) := by
  unfold ratOddPart
  rw [AzRat.toRat_shiftLeft, AzRat.toRat_shiftRight, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
  push_cast
  field_simp

/-- A part of `z ^ (m/n)` for `arg z = k π / 4`, if it is rational. -/
def exactAxis? (sn : Bool) (z : AzGaussianRat) (k m : ℤ) (n : ℕ) : Option RatPow :=
  match axisClass? sn k m n with
  | none => none
  | some g =>
    if g.2 = 0 then some (.const 0)
    else
      match ratRoot? z.absSquared n with
      | none => none
      | some t =>
        match ratRoot? (t.pow (m % 2).toNat * AzRat.ofAzInts (AzInt.ofInt g.2) (AzInt.ofInt 4)) 2 with
        | none => none
        | some q => some ⟨false, if g.1 then q else -q, .ofParts (ratOddPart t) 0, m / 2,
            (((ratTwoVal t).1 : ℤ) - ((ratTwoVal t).2 : ℤ)) * (m / 2)⟩

section

variable {z : AzGaussianRat}

theorem absSquared_nonneg (z : AzGaussianRat) : 0 ≤ (AzGaussianRat.absSquared z).toRat := by
  have h := AzGaussianRat.toRat_absSquared_eq z
  have h1 : (0 : ℝ) ≤ (AzGaussianRat.absSquared z).toRat := by rw [h]; positivity
  exact_mod_cast h1

/-- `|z ^ (m/n)|² = t ^ m` for `|z|² = t ^ n`. -/
theorem norm_sq_cpow_of_root {x : ℂ} {t : ℝ} (ht : 0 ≤ t) {m : ℤ} {n : ℕ} (hn : n ≠ 0) (h : t ^ n = ‖x‖ ^ 2) :
    ‖x ^ ((m / n : ℝ) : ℂ)‖ ^ 2 = t ^ m := by
  refine (pow_left_inj₀ (by positivity) (by positivity) hn).mp ?_
  rw [← pow_mul, mul_comm, pow_mul, norm_cpow_real_pow hn, ← zpow_natCast (t ^ m), zpow_comm, zpow_natCast t, h,
    ← zpow_natCast, zpow_comm, zpow_natCast]

theorem exactAxis?_spec (sn : Bool) (h0 : z.toComplex ≠ 0) {k m : ℤ} {n : ℕ} (hn : n ≠ 0)
    (hk : Complex.arg z.toComplex = k * Real.pi / 4) (hc : IsCoprime m (n : ℤ)) :
    match exactAxis? sn z k m n with
    | some e => partOf sn (z.toComplex ^ ((m / n : ℝ) : ℂ)) = e.real
    | none => Irrational (partOf sn (z.toComplex ^ ((m / n : ℝ) : ℂ))) := by
  have hpart := partOf_cpow_real sn h0 (m / n)
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = if sn then Real.sin (m / n * Complex.arg z.toComplex)
    else Real.cos (m / n * Complex.arg z.toComplex) := ⟨_, rfl⟩
  have hcd' := hcd
  rw [← hcd] at hpart
  rw [hk] at hcd
  have hR : 0 < ‖z.toComplex ^ ((m / n : ℝ) : ℂ)‖ := norm_pos_iff.mpr fun h => by
    have := norm_cpow_real_pow (z := z.toComplex) (m := m) hn
    rw [h, norm_zero, zero_pow hn] at this
    exact (zpow_ne_zero m (norm_ne_zero_iff.mpr h0)) this.symm
  -- an irrational part
  have irr : (∀ q : ℚ, q ≠ 0 → partOf sn (z.toComplex ^ ((m / n : ℝ) : ℂ)) = q →
      (c ^ 2 = 1 / 4 ∨ c ^ 2 = 1 / 2 ∨ c ^ 2 = 3 / 4 ∨ c ^ 2 = 1) →
      (∃ t : ℚ, 0 < t ∧ (t : ℝ) ^ n = ‖z.toComplex‖ ^ 2) → False) → c ≠ 0 →
      Irrational (partOf sn (z.toComplex ^ ((m / n : ℝ) : ℂ))) := fun hf hc0 => by
    rintro ⟨q, hq⟩
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [Rat.cast_zero, hpart] at hq
      exact mul_ne_zero hR.ne' hc0 hq.symm
    obtain ⟨h1, h2⟩ := cpow_axis_rational sn z.toComplex_mem h0 hk hn hc hq.symm hq0 hcd'
    exact hf q hq0 hq.symm h1 h2
  have hs := AzGaussianRat.toRat_absSquared_eq z
  unfold exactAxis?
  cases hcl : axisClass? sn k m n with
  | none =>
    have hno := axisClass?_none hn hcl hcd
    refine irr (fun q _ _ h _ => hno (Or.inr h)) (fun h => hno (Or.inl (by rw [h]; ring)))
  | some g =>
    obtain ⟨σ, g⟩ := g
    have hcv := axisClass?_some hn hcl
    rw [← hcd] at hcv
    dsimp only
    by_cases hg : g = 0
    · rw [ite_eq_left hg]
      dsimp only
      rw [RatPow.real_const, hpart, hcv, hg]
      simp
    rw [ite_eq_right hg]
    have hgp : (0 : ℝ) < (g : ℝ) / 4 := by
      have : (0 : ℝ) < g := by exact_mod_cast Nat.pos_of_ne_zero hg
      positivity
    have hc2 : c ^ 2 = (g : ℝ) / 4 := by
      rw [hcv, mul_pow, Real.sq_sqrt hgp.le]; cases σ <;> simp
    have hc0 : c ≠ 0 := fun h => by
      rw [h, zero_pow two_ne_zero] at hc2
      exact hgp.ne hc2
    cases ht : ratRoot? z.absSquared n with
    | none =>
      refine irr (fun q _ _ _ ⟨t, ht0, ht'⟩ => ?_) hc0
      refine ratRoot?_none (absSquared_nonneg z) hn ht ⟨t, ht0.le, ?_⟩
      have : (t : ℝ) ^ n = ((AzGaussianRat.absSquared z).toRat : ℝ) := by rw [ht', hs]
      exact_mod_cast this
    | some t =>
      obtain ⟨t1, t2⟩ := ratRoot?_some (absSquared_nonneg z) hn ht
      have t1' : (0 : ℝ) ≤ t.toRat := by exact_mod_cast t1
      have t2' : (t.toRat : ℝ) ^ n = ‖z.toComplex‖ ^ 2 := by rw [← hs]; exact_mod_cast t2
      have t0 : (0 : ℝ) < t.toRat := lt_of_le_of_ne t1' fun h => by
        rw [← h, zero_pow hn] at t2'
        exact pow_ne_zero 2 (norm_ne_zero_iff.mpr h0) t2'.symm
      have hR2 := norm_sq_cpow_of_root (m := m) t1' hn t2'
      have hb : (((t.pow (m % 2).toNat * AzRat.ofAzInts (AzInt.ofInt g) (AzInt.ofInt 4)).toRat : ℚ) : ℝ)
          = (t.toRat : ℝ) ^ (m % 2) * (g / 4) := by
        rw [AzRat.toRat_mul, AzRat.toRat_pow, AzRat.toRat_ofAzInts, AzInt.toInt_ofInt, AzInt.toInt_ofInt]
        push_cast
        rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ two_ne_zero)]
      have hb0 : 0 ≤ (t.pow (m % 2).toNat * AzRat.ofAzInts (AzInt.ofInt g) (AzInt.ofInt 4)).toRat := by
        have : (0 : ℝ) ≤ (((t.pow (m % 2).toNat * AzRat.ofAzInts (AzInt.ofInt g) (AzInt.ofInt 4)).toRat : ℚ) : ℝ) := by
          rw [hb]; positivity
        exact_mod_cast this
      have hm : (t.toRat : ℝ) ^ m = (t.toRat : ℝ) ^ (m % 2) * ((t.toRat : ℝ) ^ (m / 2)) ^ 2 := by
        rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ t0.ne']
        congr 1; push_cast; omega
      dsimp only
      cases hq : ratRoot? (t.pow (m % 2).toNat * AzRat.ofAzInts (AzInt.ofInt g) (AzInt.ofInt 4)) 2 with
      | none =>
        refine irr (fun q hq0 hq' _ _ => ?_) hc0
        refine ratRoot?_none hb0 two_ne_zero hq ⟨|q| * (t.toRat ^ (m / 2))⁻¹, by positivity, ?_⟩
        have h1 : (q : ℝ) ^ 2 = (t.toRat : ℝ) ^ m * (g / 4) := by rw [← hq', hpart, mul_pow, hR2, hc2]
        have h2 : (((|q| * (t.toRat ^ (m / 2))⁻¹ : ℚ) ^ 2 : ℚ) : ℝ)
            = (((t.pow (m % 2).toNat * AzRat.ofAzInts (AzInt.ofInt g) (AzInt.ofInt 4)).toRat : ℚ) : ℝ) := by
          rw [hb]
          push_cast
          rw [mul_pow, sq_abs, h1, hm, inv_pow]
          have : ((t.toRat : ℝ) ^ (m / 2)) ^ 2 ≠ 0 := by positivity
          field_simp
        exact_mod_cast h2
      | some q =>
        obtain ⟨q1, q2⟩ := ratRoot?_some hb0 two_ne_zero hq
        have q1' : (0 : ℝ) ≤ q.toRat := by exact_mod_cast q1
        have q2' : (q.toRat : ℝ) ^ 2 = (t.toRat : ℝ) ^ (m % 2) * (g / 4) := by rw [← hb]; exact_mod_cast q2
        have key : ‖z.toComplex ^ ((m / n : ℝ) : ℂ)‖ * √((g : ℝ) / 4) = q.toRat * (t.toRat : ℝ) ^ (m / 2) := by
          refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
          rw [mul_pow, mul_pow, hR2, Real.sq_sqrt hgp.le, q2', hm]; ring
        dsimp only
        rw [RatPow.real_eq, hpart, hcv]
        have hodd := ratOddPart_mul t
        have h3 : partOf false ((AzGaussianRat.ofParts (ratOddPart t) 0).toComplex ^ (m / 2))
            = ((ratOddPart t).toRat : ℝ) ^ (m / 2) := by
          have : (AzGaussianRat.ofParts (ratOddPart t) 0).toComplex = (((ratOddPart t).toRat : ℝ) : ℂ) := by
            rw [AzGaussianRat.toComplex_ofParts]; apply Complex.ext <;> simp
          rw [this, ← Complex.ofReal_zpow]; rfl
        have h4 : (((if σ then q else -q : AzRat).toRat : ℚ) : ℝ) = (if σ then 1 else -1) * (q.toRat : ℝ) := by
          cases σ <;> simp
        dsimp only
        rw [h3, h4, zpow_mul, mul_left_comm, key]
        rw [hodd, mul_zpow]
        ring

/-! ### Off the axes and the diagonals -/

/-- A part of `z ^ (m/n)` for `z` off the axes and the diagonals, if it is rational. -/
def exactOff? (sn : Bool) (z : AzGaussianRat) (h0 : z.toComplex ≠ 0) (m : ℤ) (n : ℕ) (hn : n ≠ 0) : Option RatPow :=
  if n = 1 then some ⟨sn, 1, z, m, 0⟩
  else if (ratRoot? z.absSquared n).isNone then none
  else (gaussRoot? z h0 n hn).map fun r => ⟨sn, 1, r, m, 0⟩

theorem exactOff?_spec (sn : Bool) (h0 : z.toComplex ≠ 0) {m : ℤ} {n : ℕ} (hn : n ≠ 0)
    (ho : OffAxes z.toComplex) (hc : IsCoprime m (n : ℤ)) :
    match exactOff? sn z h0 m n hn with
    | some e => partOf sn (z.toComplex ^ ((m / n : ℝ) : ℂ)) = e.real
    | none => Irrational (partOf sn (z.toComplex ^ ((m / n : ℝ) : ℂ))) := by
  have val : ∀ r : AzGaussianRat, r.toComplex = z.toComplex ^ ((n : ℕ) : ℂ)⁻¹ →
      partOf sn (z.toComplex ^ ((m / n : ℝ) : ℂ)) = (⟨sn, 1, r, m, 0⟩ : RatPow).real := fun r hr => by
    rw [RatPow.real_eq, cpow_div_eq, ← hr]
    simp
  unfold exactOff?
  by_cases h1 : n = 1
  · rw [ite_eq_left h1]
    exact val z (by rw [h1]; simp)
  rw [ite_eq_right h1]
  by_cases h2 : (ratRoot? z.absSquared n).isNone = true
  · rw [ite_eq_left h2]
    refine irrational_cpow_offAxes sn z.toComplex_mem ho hn hc fun hK => ?_
    obtain ⟨a, b, hab⟩ := hK
    refine ratRoot?_none (absSquared_nonneg z) hn (Option.isNone_iff_eq_none.mp h2) ⟨a * a + b * b,
      add_nonneg (mul_self_nonneg a) (mul_self_nonneg b), ?_⟩
    have h3 : (((a * a + b * b : ℚ) ^ n : ℚ) : ℝ) = ((AzGaussianRat.absSquared z).toRat : ℝ) := by
      rw [AzGaussianRat.toRat_absSquared_eq]
      conv_rhs => rw [← Complex.cpow_nat_inv_pow z.toComplex hn]
      rw [norm_pow, ← pow_mul, mul_comm n 2, pow_mul, hab, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      push_cast; rfl
    exact_mod_cast h3
  rw [ite_eq_right h2]
  cases h3 : gaussRoot? z h0 n hn with
  | some r => exact val r (gaussRoot?_some h0 hn h3)
  | none => exact irrational_cpow_offAxes sn z.toComplex_mem ho hn hc (gaussRoot?_none h0 hn h3)

/-! ### Exponents that are not real -/

/-- A part of `z ^ (m/n + vi)`, `v ≠ 0`, if it is rational. -/
def exactNonreal? (sn : Bool) (z : AzGaussianRat) (m : ℤ) (n : ℕ) : Option RatPow :=
  if z = 1 then some (.const (if sn then 0 else 1))
  else if z.absSquared ≠ 1 then none
  else
    match octant? z with
    | some k => if (axisClass? sn k m n).any (·.2 = 0) then some (.const 0) else none
    | none => if sn && m = 0 then some (.const 0) else none

theorem partOf_cpow_parts (sn : Bool) {x : ℂ} (h0 : x ≠ 0) (u v : ℝ) : partOf sn (x ^ (⟨u, v⟩ : ℂ))
    = Real.exp (Real.log ‖x‖ * u - Complex.arg x * v) * cosSin sn (Real.log ‖x‖ * v + Complex.arg x * u) := by
  rw [Complex.cpow_def_of_ne_zero h0]
  have e : Complex.log x * ⟨u, v⟩ = ⟨Real.log ‖x‖ * u - Complex.arg x * v, Real.log ‖x‖ * v + Complex.arg x * u⟩ := by
    apply Complex.ext
    · rw [Complex.mul_re, Complex.log_re, Complex.log_im]
    · rw [Complex.mul_im, Complex.log_re, Complex.log_im]
  rw [e, partOf_exp]
  rfl

theorem exactNonreal?_spec (sn : Bool) (h0 : z.toComplex ≠ 0) {m : ℤ} {n : ℕ} (hn : n ≠ 0) {v : ℚ} (hv : v ≠ 0) :
    match exactNonreal? sn z m n with
    | some e => partOf sn (z.toComplex ^ (⟨m / n, v⟩ : ℂ)) = e.real
    | none => Irrational (partOf sn (z.toComplex ^ (⟨m / n, v⟩ : ℂ))) := by
  obtain ⟨a, b, hab⟩ : ∃ a b : ℚ, z.toComplex = ⟨a, b⟩ := z.toComplex_mem
  have hu : ((m : ℝ) / n) = ((m / n : ℚ) : ℝ) := by push_cast; rfl
  have hs := AzGaussianRat.toRat_absSquared_eq z
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  unfold exactNonreal?
  by_cases h1 : z = 1
  · rw [ite_eq_left h1, h1, AzGaussianRat.toComplex_one]
    dsimp only
    rw [RatPow.real_const, Complex.one_cpow]
    cases sn <;> simp [partOf]
  rw [ite_eq_right h1]
  by_cases h2 : z.absSquared ≠ 1
  · rw [ite_eq_left h2]
    dsimp only
    rw [hu, hab]
    refine irrational_cpow_part sn (hab ▸ h0) (fun h => h2 (AzRat.toRat_injective ?_)) hv
    have : ((AzGaussianRat.absSquared z).toRat : ℝ) = 1 := by
      rw [hs, hab, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      show (a : ℝ) * a + b * b = 1
      exact_mod_cast h
    rw [AzRat.toRat_one]; exact_mod_cast this
  rw [ite_eq_right h2]
  have h2' : z.absSquared = 1 := not_not.mp h2
  have hnorm : ‖z.toComplex‖ = 1 := by
    rw [h2', AzRat.toRat_one, Rat.cast_one] at hs
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hs.symm
  have hval : partOf sn (z.toComplex ^ (⟨m / n, v⟩ : ℂ))
      = Real.exp (-(Complex.arg z.toComplex * v)) * (if sn then Real.sin (m / n * Complex.arg z.toComplex)
        else Real.cos (m / n * Complex.arg z.toComplex)) := by
    rw [partOf_cpow_parts sn h0, hnorm, Real.log_one, zero_mul, zero_mul, zero_sub, zero_add,
      mul_comm (Complex.arg z.toComplex) (m / n : ℝ)]
    rfl
  have irr : (if sn then Real.sin (m / n * Complex.arg z.toComplex) else Real.cos (m / n * Complex.arg z.toComplex)) ≠ 0 →
      Irrational (partOf sn (z.toComplex ^ (⟨m / n, v⟩ : ℂ))) := fun h => by
    have hne : partOf sn (z.toComplex ^ (⟨m / n, v⟩ : ℂ)) ≠ 0 := by
      rw [hval]; exact mul_ne_zero (Real.exp_pos _).ne' h
    have h3 : a * a + b * b = 1 := by
      have h4 := Complex.normSq_eq_norm_sq z.toComplex
      rw [hnorm, hab, Complex.normSq_apply, one_pow] at h4
      have h5 : (a : ℝ) * a + b * b = 1 := h4
      exact_mod_cast h5
    rw [hu, hab] at hne ⊢
    refine irrational_cpow_part_unit sn h3 (fun ha => h1 ?_) hv hne
    have hb : b = 0 := by rw [ha] at h3; nlinarith
    apply AzGaussianRat.toGaussianRat_injective
    have h5 : z.toComplex = (1 : AzGaussianRat).toComplex := by
      rw [AzGaussianRat.toComplex_one, hab, ha, hb]; apply Complex.ext <;> simp
    rw [AzGaussianRat.toComplex_eq_hom, AzGaussianRat.toComplex_eq_hom] at h5
    exact gaussianRatHom.injective h5
  have zer : (if sn then Real.sin (m / n * Complex.arg z.toComplex) else Real.cos (m / n * Complex.arg z.toComplex)) = 0 →
      partOf sn (z.toComplex ^ (⟨m / n, v⟩ : ℂ)) = (RatPow.const 0).real := fun h => by
    rw [hval, h, mul_zero, RatPow.real_const, AzRat.toRat_zero, Rat.cast_zero]
  cases ho : octant? z with
  | some k =>
    have hk := octant?_some h0 ho
    rw [hk] at irr zer
    dsimp only
    cases hcl : axisClass? sn k m n with
    | none =>
      have hno := axisClass?_none hn hcl rfl
      rw [ite_eq_right (by simp)]
      exact irr fun h => hno (Or.inl (by rw [h]; ring))
    | some g =>
      obtain ⟨σ, g⟩ := g
      have hcv := axisClass?_some hn hcl
      by_cases hg : g = 0
      · rw [ite_eq_left (by simp [hg])]
        exact zer (by rw [hcv, hg]; simp)
      · rw [ite_eq_right (by simp [hg])]
        refine irr ?_
        have : (0 : ℝ) < g := by exact_mod_cast Nat.pos_of_ne_zero hg
        rw [hcv]
        refine mul_ne_zero (by cases σ <;> simp) (by positivity)
  | none =>
    have hoff := octant?_none ho
    dsimp only
    by_cases hm : (sn && decide (m = 0)) = true
    · rw [ite_eq_left hm]
      rw [Bool.and_eq_true, decide_eq_true_iff] at hm
      exact zer (by rw [hm.1, hm.2]; simp)
    · rw [ite_eq_right hm]
      refine irr ?_
      by_cases hm0 : m = 0
      · have hsn : sn = false := by simpa [hm0] using hm
        rw [hm0, hsn]; simp
      · have h3 := trig_mul_arg_ne_zero sn z.toComplex_mem hnorm hoff.1 hoff.2.1 (u := m / n)
          (div_ne_zero (by exact_mod_cast hm0) hn')
        push_cast at h3
        exact h3

/-! ### All parts -/

/-- A part of `z ^ w`, if it is rational. -/
def exactPart? (sn : Bool) (z : AzGaussianRat) (h0 : z.toComplex ≠ 0) (w : AzGaussianRat) : Option RatPow :=
  let m := w.re.numInt.toInt
  let n := w.re.den.toNat
  if w.im = 0 then
    match octant? z with
    | some k => exactAxis? sn z k m n
    | none => exactOff? sn z h0 m n (AzGaussianRat.toNat_ne_zero_of_ne w.re.den_nz)
  else exactNonreal? sn z m n

theorem exactPart?_spec (sn : Bool) (h0 : z.toComplex ≠ 0) (w : AzGaussianRat) :
    match exactPart? sn z h0 w with
    | some e => partOf sn (z.toComplex ^ w.toComplex) = e.real
    | none => Irrational (partOf sn (z.toComplex ^ w.toComplex)) := by
  have hn := AzGaussianRat.toNat_ne_zero_of_ne w.re.den_nz
  have hu : ((w.re.toRat : ℚ) : ℝ) = (w.re.numInt.toInt : ℝ) / w.re.den.toNat := by
    rw [AzRat.toRat_eq_numInt_div]; push_cast; rfl
  have hw : w.toComplex = ⟨(w.re.numInt.toInt : ℝ) / w.re.den.toNat, ((w.im.toRat : ℚ) : ℝ)⟩ := by rw [← hu]; rfl
  have hc : IsCoprime w.re.numInt.toInt (w.re.den.toNat : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact w.re.toRat.reduced
  unfold exactPart?
  dsimp only
  by_cases hv : w.im = 0
  · rw [ite_eq_left hv]
    have hw' : w.toComplex = (((w.re.numInt.toInt : ℝ) / w.re.den.toNat : ℝ) : ℂ) := by
      rw [hw, hv, AzRat.toRat_zero]; apply Complex.ext <;> simp
    rw [hw']
    cases ho : octant? z with
    | some k => exact exactAxis?_spec sn h0 hn (octant?_some h0 ho) hc
    | none => exact exactOff?_spec sn h0 hn (octant?_none ho) hc
  · rw [ite_eq_right hv, hw]
    refine exactNonreal?_spec sn h0 hn fun h => hv (AzRat.toRat_injective (by rw [h, AzRat.toRat_zero]))

/-! ### The brackets -/

/-- The enclosures of a part of `z ^ w`. -/
def powRatEncl (sn : Bool) (z w : AzGaussianRat) : ℕ → Encl :=
  let u := ofAzInt w.num.re
  let v := ofAzInt w.num.im
  let d := ofAzNat w.den
  expTrigEncl sn (linEncl u (-v) d (lnRatEncl z) (argRatEncl z)) (linEncl v u d (lnRatEncl z) (argRatEncl z))

theorem powRatEncl_eCv (sn : Bool) (h0 : z.toComplex ≠ 0) (w : AzGaussianRat) :
    ECv (powRatEncl sn z w) (partOf sn (z.toComplex ^ w.toComplex)) := by
  have hL := lnRatEncl_eCv h0
  have hA := argRatEncl_eCv h0
  have hu := toVal_ofAzInt w.num.re
  have hv := toVal_ofAzInt w.num.im
  have hd := toVal_ofAzNat w.den
  have h := expTrigEncl_eCv sn (ECv.lin hu (toVal_neg_of_coe hv) hd (den_pos w) hL hA)
    (ECv.lin hv hu hd (den_pos w) hL hA)
  unfold powRatEncl
  convert h using 1
  have e : w.toComplex = ⟨w.toComplex.re, w.toComplex.im⟩ := rfl
  rw [e, partOf_cpow_parts sn h0, toComplex_re_eq, toComplex_im_eq]
  congr 2 <;> ring

/-- The bracket at the working precision `w`. -/
def powRatApprox (sn : Bool) (z w : AzGaussianRat) : ℕ → Roundable × Roundable := listApprox [] (powRatEncl sn z w)

theorem powRatApprox_spec (sn : Bool) (h0 : z.toComplex ≠ 0) (w : AzGaussianRat) (W : ℕ) (hW : 64 ≤ W) :
    IsBracket (powRatApprox sn z w W) (partOf sn (z.toComplex ^ w.toComplex)) := by
  obtain ⟨ε, -, hA⟩ := powRatEncl_eCv sn h0 w
  obtain ⟨lv, hv, h1, h2, h3, h4, -⟩ := listApprox_spec (l := []) (fun x hx => by simp at hx) (hA W hW) hW
  rw [realSum_nil, zero_add] at h3 h4
  exact ⟨lv, hv, h1, h2, h3, h4⟩

theorem powRatApprox_isSome_exists (sn : Bool) (h0 : z.toComplex ≠ 0) (w : AzGaussianRat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) (hirr : Irrational (partOf sn (z.toComplex ^ w.toComplex))) (w₀ : ℕ) (hw₀ : 0 < w₀) :
    ∃ f : ℕ, (roundingPossible (powRatApprox sn z w (w₀ * 2 ^ f)).1 (powRatApprox sn z w (w₀ * 2 ^ f)).2 p
      mode).isSome = true := by
  obtain ⟨ε, hε, hA⟩ := powRatEncl_eCv sn h0 w
  set x := partOf sn (z.toComplex ^ w.toComplex)
  have hη : Tendsto (fun w => ε w + (5 * (2 * (|x| + ε w) + 1)) * (1 / 2 : ℝ) ^ w) atTop (𝓝 0) := by
    have := hε.add (((((hε.const_add |x|).const_mul 2).add_const 1).const_mul 5).mul tendsto_half_pow)
    simpa using this
  exact exists_isSome_of_irrational_threshold p mode _ hirr _ hη 64 (fun W hW => by
    obtain ⟨lv, hv, h1, h2, h3, h4, h5⟩ := listApprox_spec (l := []) (fun x hx => by simp at hx) (hA W hW) hW
    rw [realSum_nil, zero_add] at h3 h4
    exact ⟨lv, hv, h1, h2, h3.le, h4, h5⟩) w₀ hw₀

/-! ### The part -/

/-- The working precision at the start: large parts of the exponent need more bits. -/
def powRatStart (w : AzGaussianRat) (p : ℕ) : ℕ :=
  p + zivGuardBits + (w.num.re.abs.size - w.den.size) + (w.num.im.abs.size - w.den.size)

/-- A part of `z ^ w` for Gaussian rationals `z ≠ 0` and `w`, rounded to precision `p` with `mode`, and the comparison with the
exact value. -/
def powRatPart (sn : Bool) (z w : AzGaussianRat) (h0 : z.toComplex ≠ 0) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  match hex : exactPart? sn z h0 w with
  | some e =>
    if e.size ≤ 8 * p + 65536 then e.round p mode
    else
      match zivLoopOpt (powRatApprox sn z w) p mode 3 (powRatStart w p) with
      | some r => r
      | none => e.round p mode
  | none =>
    zivLoopCertified (powRatApprox sn z w) p mode (powRatStart w p)
      (powRatApprox_isSome_exists sn h0 w p mode (by have h := exactPart?_spec sn h0 w; rw [hex] at h; exact h) _
        (by unfold powRatStart zivGuardBits; omega))

/-- **A part of `z ^ w` is correctly rounded** for Gaussian rationals `z ≠ 0` and `w`. -/
theorem powRatPart_eq (sn : Bool) (h0 : z.toComplex ≠ 0) (w : AzGaussianRat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : powRatPart sn z w h0 p mode
      = roundVal p mode (some ((partOf sn (z.toComplex ^ w.toComplex) : ℝ) : EReal)) := by
  have hst : 64 ≤ powRatStart w p := by unfold powRatStart zivGuardBits; omega
  unfold powRatPart
  split
  · next e hex =>
    have h := exactPart?_spec sn h0 w
    rw [hex] at h
    dsimp only at h
    split_ifs
    · rw [e.round_eq, h]
    · split
      · next r hr => exact zivLoopOpt_some (powRatApprox_spec sn h0 w) _ _ hst r hr
      · rw [e.round_eq, h]
  · next hex =>
    have h := exactPart?_spec sn h0 w
    rw [hex] at h
    exact zivLoopCertified_eq_threshold' p mode _ _ (not_mem_floatSet_of_irrational p h) _ (by omega)
      (fun W hW => by
        obtain ⟨lv, hv, h1, h2, h3, h4⟩ := powRatApprox_spec sn h0 w W (by omega)
        exact ⟨lv, hv, h1, h2, h3.le, h4⟩) _

end

end Azurite
