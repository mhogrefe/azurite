/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.PowRatPart
public import Azurite.Theory.Transcendental.TinyPower
public import Azurite.AzBigExpFloat.Equiv.AddSubRat
public import Azurite.AzBigExpFloat.Equiv.BetaFloatRat

@[expose] public section

/-!
# A part of `z ^ w` for a Gaussian rational `z` and floats `w`

`ratPowFloatPart sn z u v` is the real part (the imaginary part for `sn`) of `z ^ (u + vi)` for a Gaussian rational `z ≠ 0` and
finite floats `u`, `v`, correctly rounded (`ratPowFloatPart_eq`).

If no part of the exponent is extremely small (`isTinyFor`: below `2^(−B)`, where `B` is a few times the number of bits of `z`),
the exponent is converted to a Gaussian rational (`powRatPart`).  Otherwise write `w = w₀ + δ` with the small parts in `δ`:

* `exactTiny?` decides which parts are rational.  For a small real part `u ≠ 0` only `z = 1` gives rational parts, and the
  imaginary part `0` for `z > 0` and a real `w`.  A small `v ≠ 0` does not change which parts are rational.
* The other parts are irrational, and the certified loop on the enclosure `ratFloatEncl` ends.  If a part of `z ^ w₀` is a rational
  number `t`, the part of `z ^ w` is extremely close to it, and the loop also tries the bracket `t + d`, where `d` is the part
  of `z ^ w₀ (e^(δ ln z) − 1)`, enclosed with a small error relative to its size.  For `|z| = 1` the logarithm `0` is exact.
-/

namespace Azurite

open AzBigExpFloat Filter Topology
open AzComplexBigExpFloat hiding one isZero

/-! ### Small parts of the exponent -/

/-- The number of bits below which a part of the exponent counts as extremely small for `z`. -/
def tinyBound (z : AzGaussianRat) : ℕ := 2 * (z.num.re.abs.size + z.num.im.abs.size + z.den.size) + 8

/-- Is `x ≠ 0` below `2^(−tinyBound z)`? -/
def isTinyFor (z : AzGaussianRat) (x : AzBigExpFloat) : Bool :=
  x.isNormal && decide ((expOf x).toInt < -(tinyBound z : ℤ))

/-- `x`, or `0` if it is extremely small. -/
def dropTiny (z : AzGaussianRat) (x : AzBigExpFloat) : AzBigExpFloat := if isTinyFor z x then zero else x

/-- `x` if it is extremely small, otherwise `0`. -/
def keepTiny (z : AzGaussianRat) (x : AzBigExpFloat) : AzBigExpFloat := if isTinyFor z x then x else zero

/-- A finite float as a rational number. -/
def ratOf (x : AzBigExpFloat) : AzRat := x.toAzRat?.getD 0

/-- Two finite floats as a Gaussian rational. -/
def gaussOf (u v : AzBigExpFloat) : AzGaussianRat := .ofParts (ratOf u) (ratOf v)

section

variable {z : AzGaussianRat} {x u v : AzBigExpFloat}

theorem toRat_ratOf (hx : x.isFinite = true) : (((ratOf x).toRat : ℚ) : ℝ) = fval x := by
  obtain ⟨q, hq, hv⟩ := exists_toAzRat? (toVal_of_isFinite hx)
  unfold ratOf
  rw [hq, Option.getD_some, hv]

theorem toComplex_gaussOf (hu : u.isFinite = true) (hv : v.isFinite = true) :
    (gaussOf u v).toComplex = ⟨fval u, fval v⟩ := by
  unfold gaussOf
  rw [AzGaussianRat.toComplex_ofParts, toRat_ratOf hu, toRat_ratOf hv]

theorem isTinyFor_spec (h : isTinyFor z x = true) :
    x.isFinite = true ∧ fval x ≠ 0 ∧ |fval x| < (1 / 2 : ℝ) ^ tinyBound z := by
  unfold isTinyFor at h
  rw [Bool.and_eq_true, decide_eq_true_iff] at h
  refine ⟨((isNormal_iff_isFinite_ne_zero x).mp h.1).1, fval_normal_ne_zero h.1, ?_⟩
  refine (abs_fval_bounds h.1).2.trans_le ?_
  rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
  exact zpow_le_zpow_right₀ (by norm_num) h.2.le

theorem dropTiny_spec (hx : x.isFinite = true) : (dropTiny z x).isFinite = true ∧ (keepTiny z x).isFinite = true ∧
    fval x = fval (dropTiny z x) + fval (keepTiny z x) := by
  unfold dropTiny keepTiny
  split_ifs
  · exact ⟨rfl, hx, by rw [show fval zero = 0 from rfl, zero_add]⟩
  · exact ⟨hx, rfl, by rw [show fval zero = 0 from rfl, add_zero]⟩

/-- An extremely small float is `m / n` in lowest terms with a large `n`. -/
theorem tiny_rat (h : isTinyFor z x = true) : ∃ q : ℚ, fval x = q ∧ q ≠ 0 ∧ |(q : ℝ)| ≤ 1 / 8 ∧
    2 ^ tinyBound z ≤ q.den := by
  obtain ⟨hf, h0, hlt⟩ := isTinyFor_spec h
  obtain ⟨q, hq⟩ := exists_rat_fval hf
  rw [hq] at h0 hlt
  have hq0 : q ≠ 0 := by rintro rfl; exact h0 (by simp)
  refine ⟨q, hq, hq0, ?_, ?_⟩
  · refine hlt.le.trans ?_
    have h8 : (1 / 2 : ℝ) ^ tinyBound z ≤ (1 / 2) ^ 3 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold tinyBound; omega)
    norm_num at h8 ⊢
    exact h8
  · -- `1/den ≤ |q|`
    have hden : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    have hnum : (1 : ℝ) ≤ |(q.num : ℝ)| := by exact_mod_cast Int.one_le_abs (Rat.num_ne_zero.mpr hq0)
    have hqv : |(q : ℝ)| = |(q.num : ℝ)| / q.den := by
      conv_lhs => rw [← Rat.num_div_den q]
      push_cast
      rw [abs_div, abs_of_pos hden]
    rw [hqv, div_lt_iff₀ hden, one_div, inv_pow] at hlt
    have h2 : (0 : ℝ) < 2 ^ tinyBound z := by positivity
    have h3 : (2 : ℝ) ^ tinyBound z < q.den := by
      have := mul_lt_mul_of_pos_left hlt h2
      rw [← mul_assoc, mul_inv_cancel₀ h2.ne', one_mul] at this
      linarith [mul_le_mul_of_nonneg_left hnum h2.le]
    have h4 : 2 ^ tinyBound z < q.den := by exact_mod_cast h3
    exact h4.le

/-! ### Which parts are rational -/

/-- Is `z` a positive real number? -/
def isPosReal (z : AzGaussianRat) : Bool := decide (z.num.im.abs = 0) && decide (z.num.re.abs ≠ 0) && z.num.re.sign

theorem isPosReal_iff (h0 : z.toComplex ≠ 0) : isPosReal z = true ↔ Complex.arg z.toComplex = 0 := by
  have hd := den_pos z
  have hx := toComplex_re_eq z
  have hy := toComplex_im_eq z
  rw [Complex.arg_eq_zero_iff, hx, hy]
  unfold isPosReal
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rcases AzInt.sign_cases z.num.im with ⟨-, b1⟩ | ⟨b0, -⟩ | ⟨b0, -⟩
    · rcases AzInt.sign_cases z.num.re with ⟨a0, -⟩ | ⟨-, -, a2, -⟩ | ⟨-, a1, -⟩
      · exact absurd a0 h2
      · exact ⟨div_nonneg (by exact_mod_cast a2.le) hd.le, by rw [b1]; simp⟩
      · rw [a1] at h3; exact absurd h3 (by simp)
    · exact absurd h1 b0
    · exact absurd h1 b0
  · rintro ⟨h1, h2⟩
    have hb : z.num.im.toInt = 0 := by
      rcases div_eq_zero_iff.mp h2 with h | h
      · exact_mod_cast h
      · exact absurd h hd.ne'
    have ha : 0 ≤ z.num.re.toInt := by
      have := (div_nonneg_iff.mp h1).resolve_right (fun h => absurd h.2 (not_le.mpr hd))
      exact_mod_cast this.1
    rcases AzInt.sign_cases z.num.im with ⟨b0, -⟩ | ⟨-, -, b2, -⟩ | ⟨-, -, b2, -⟩
    · rcases AzInt.sign_cases z.num.re with ⟨-, a1⟩ | ⟨a0, a1, -⟩ | ⟨-, -, a2, -⟩
      · exact absurd (Complex.ext (by rw [hx, a1]; simp) (by rw [hy, hb]; simp)) h0
      · exact ⟨⟨b0, a0⟩, a1⟩
      · omega
    · omega
    · omega

/-- A part of `z ^ (u + vi)` if it is rational, when `u` or `v` is extremely small. -/
def exactTiny? (sn : Bool) (z : AzGaussianRat) (u v : AzBigExpFloat) : Option RatPow :=
  if z = 1 then some (.const (if sn then 0 else 1))
  else if isTinyFor z u then (if v.isZero && sn && isPosReal z then some (.const 0) else none)
  else exactNonreal? sn z (ratOf u).numInt.toInt (ratOf u).den.toNat

theorem toComplex_eq_one_iff : z.toComplex = 1 ↔ z = 1 := by
  constructor
  · intro h
    apply AzGaussianRat.toGaussianRat_injective
    rw [← AzGaussianRat.toComplex_one, AzGaussianRat.toComplex_eq_hom, AzGaussianRat.toComplex_eq_hom] at h
    exact gaussianRatHom.injective h
  · rintro rfl; exact AzGaussianRat.toComplex_one

/-- The bounds on the numerator and the denominator of `|z|²`. -/
theorem norm_sq_bounds (h0 : z.toComplex ≠ 0) : ∃ A : ℕ, A ≠ 0 ∧ A < 2 ^ tinyBound z ∧
    z.den.toNat ^ 2 < 2 ^ tinyBound z ∧ 4 * z.den.toNat ≤ 2 ^ tinyBound z ∧
    ‖z.toComplex‖ ^ 2 = (A : ℝ) / ((z.den.toNat ^ 2 : ℕ) : ℝ) := by
  have hd := den_pos z
  set a := z.num.re.toInt.natAbs with had
  set b := z.num.im.toInt.natAbs with hbd
  have ha : a < 2 ^ z.num.re.abs.size := by rw [had, AzInt.toNat_abs]; exact toNat_lt_two_pow_size _
  have hb : b < 2 ^ z.num.im.abs.size := by rw [hbd, AzInt.toNat_abs]; exact toNat_lt_two_pow_size _
  have hD : z.den.toNat < 2 ^ z.den.size := toNat_lt_two_pow_size _
  have hval : ‖z.toComplex‖ ^ 2 = ((a ^ 2 + b ^ 2 : ℕ) : ℝ) / ((z.den.toNat ^ 2 : ℕ) : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, toComplex_re_eq, toComplex_im_eq]
    push_cast
    rw [had, hbd, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs, sq_abs, sq_abs]
    field_simp
  have hB : tinyBound z = 2 * (z.num.re.abs.size + z.num.im.abs.size + z.den.size) + 8 := rfl
  generalize z.num.re.abs.size = sa at ha hB
  generalize z.num.im.abs.size = sb at hb hB
  generalize z.den.size = sd at hD hB
  have sq_lt : ∀ {x k : ℕ}, x < 2 ^ k → x ^ 2 < 2 ^ (2 * k) := fun {x k} h => by
    rw [pow_mul', sq, sq]; exact Nat.mul_self_lt_mul_self h
  refine ⟨a ^ 2 + b ^ 2, fun h => ?_, ?_, ?_, ?_, hval⟩
  · rw [h, Nat.cast_zero, zero_div] at hval
    exact h0 (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hval))
  · have h1 := sq_lt ha
    have h2 := sq_lt hb
    have h3 : 2 ^ (2 * sa) ≤ 2 ^ (2 * (sa + sb + sd) + 7) := Nat.pow_le_pow_right two_pos (by omega)
    have h4 : 2 ^ (2 * sb) ≤ 2 ^ (2 * (sa + sb + sd) + 7) := Nat.pow_le_pow_right two_pos (by omega)
    have h5 : 2 ^ (2 * (sa + sb + sd) + 8) = 2 * 2 ^ (2 * (sa + sb + sd) + 7) := by rw [pow_succ]; ring
    rw [hB, h5]
    omega
  · have h1 := sq_lt hD
    exact h1.trans_le (Nat.pow_le_pow_right two_pos (by rw [hB]; omega))
  · have h1 : 2 ^ (sd + 2) ≤ 2 ^ tinyBound z := Nat.pow_le_pow_right two_pos (by rw [hB]; omega)
    rw [pow_add] at h1
    omega

theorem exactTiny?_spec (sn : Bool) (h0 : z.toComplex ≠ 0) (hu : u.isFinite = true) (hv : v.isFinite = true)
    (ht : (isTinyFor z u || isTinyFor z v) = true) :
    match exactTiny? sn z u v with
    | some e => partOf sn (z.toComplex ^ (⟨fval u, fval v⟩ : ℂ)) = e.real
    | none => Irrational (partOf sn (z.toComplex ^ (⟨fval u, fval v⟩ : ℂ))) := by
  unfold exactTiny?
  by_cases h1 : z = 1
  · rw [ite_eq_left h1, h1, AzGaussianRat.toComplex_one]
    dsimp only
    rw [RatPow.real_const, Complex.one_cpow]
    cases sn <;> simp [partOf]
  rw [ite_eq_right h1]
  have hz1 : z.toComplex ≠ 1 := fun h => h1 (toComplex_eq_one_iff.mp h)
  obtain ⟨qv, hqv⟩ := exists_rat_fval hv
  by_cases htu : isTinyFor z u = true
  · rw [ite_eq_left htu]
    obtain ⟨q, hq, hq0, hq8, hden⟩ := tiny_rat htu
    by_cases hv0 : v.isZero = true
    · -- a real exponent
      have hvz : fval v = 0 := by cases v <;> simp [isZero] at hv0; rfl
      have hw : (⟨fval u, fval v⟩ : ℂ) = (((q.num : ℝ) / q.den : ℝ) : ℂ) := by
        rw [hq, hvz]
        apply Complex.ext
        · have := Rat.num_div_den q
          rw [Complex.ofReal_re]
          conv_lhs => rw [← this]
          push_cast; rfl
        · simp
      rw [hw]
      by_cases hsp : (v.isZero && sn && isPosReal z) = true
      · rw [ite_eq_left hsp]
        simp only [Bool.and_eq_true] at hsp
        dsimp only
        rw [RatPow.real_const, partOf_cpow_real sn h0, hsp.1.2, (isPosReal_iff h0).mp hsp.2]
        simp
      · rw [ite_eq_right hsp]
        have hn0 : q.den ≠ 0 := q.den_ne_zero
        obtain ⟨A, hA0, hA, hD2, hD4, hval⟩ := norm_sq_bounds h0
        have hnB : tinyBound z < q.den := (Nat.lt_two_pow_self).trans_le hden
        refine irrational_cpow_tiny_real sn z.toComplex_mem h0 hn0 ?_ (Rat.num_ne_zero.mpr hq0) ?_ ?_ ?_ hz1 ?_
        · rw [Int.isCoprime_iff_gcd_eq_one]; exact q.reduced
        · have := Rat.num_div_den q
          have e : ((q.num : ℝ) / q.den) = (q : ℝ) := by
            conv_rhs => rw [← this]
            push_cast; rfl
          rw [e]; exact hq8
        · intro hnorm t ht0 htn
          have ht1 : t ≠ 1 := by
            rintro rfl
            rw [Rat.cast_one, one_pow] at htn
            exact hnorm ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp htn.symm)
          have hD0 : z.den.toNat ^ 2 ≠ 0 := pow_ne_zero 2 z.den_toNat_ne_zero
          have h2 := two_pow_le_of_rat_pow ht0 ht1 (n := q.den) hA0 hD0 (by
            have : ((t ^ q.den : ℚ) : ℝ) = (((A : ℚ) / ((z.den.toNat ^ 2 : ℕ) : ℚ) : ℚ) : ℝ) := by
              push_cast; rw [htn, hval]; push_cast; rfl
            exact_mod_cast this)
          have h3 : max A (z.den.toNat ^ 2) < 2 ^ tinyBound z := max_lt hA hD2
          have h4 : 2 ^ tinyBound z < 2 ^ q.den := Nat.pow_lt_pow_right (by norm_num) hnB
          omega
        · intro hnorm
          refine root_not_mem_of_large hnorm hz1 z.den_toNat_ne_zero (a := z.num.re.toInt) (b := z.num.im.toInt) ?_
            (hD4.trans hden)
          have := toComplex_num z
          rw [toComplex_ofAzGaussianInt, mul_comm] at this
          rw [this]; push_cast; rfl
        · rintro ⟨ha, hs⟩
          exact hsp (by rw [hv0, hs, (isPosReal_iff h0).mpr ha]; rfl)
    · rw [ite_eq_right (by simp [hv0])]
      have hv0' : fval v ≠ 0 := fun h => hv0 ((isZero_iff_fval hv).mpr h)
      rw [hq, hqv] at *
      exact irrational_cpow_tiny_nonreal sn h0 hz1 hq0 hq8 (by
        rintro rfl; exact hv0' (by simp))
  · rw [ite_eq_right htu]
    have htv : isTinyFor z v = true := by simpa [htu] using ht
    have hv0 := (isTinyFor_spec htv).2.1
    have hn := AzGaussianRat.toNat_ne_zero_of_ne (ratOf u).den_nz
    have h := exactNonreal?_spec sn h0 hn (m := (ratOf u).numInt.toInt) (v := qv) (by
      rintro rfl; exact hv0 (by rw [hqv]; simp))
    have e : ((ratOf u).numInt.toInt : ℝ) / (ratOf u).den.toNat = fval u := by
      rw [← toRat_ratOf hu, AzRat.toRat_eq_numInt_div]; push_cast; rfl
    rw [e, ← hqv] at h
    exact h

/-! ### Enclosures -/

/-- The enclosures of `ln |z|`, exact for `|z| = 1`. -/
def lnExactEncl (z : AzGaussianRat) : ℕ → Encl :=
  if z.absSquared = 1 then fun _ => (zero, zero) else lnRatEncl z

theorem lnExactEncl_eCv (h0 : z.toComplex ≠ 0) : ECv (lnExactEncl z) (Real.log ‖z.toComplex‖) := by
  unfold lnExactEncl
  split_ifs with h
  · have hn : ‖z.toComplex‖ = 1 := by
      have hs := AzGaussianRat.toRat_absSquared_eq z
      rw [h, AzRat.toRat_one, Rat.cast_one] at hs
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hs.symm
    rw [hn, Real.log_one]
    exact ECv.exact (by rw [toVal_zero, EReal.coe_zero])
  · exact lnRatEncl_eCv h0

/-- The enclosures of the two parts of `(u + vi) ln z`. -/
def ratExpo (z : AzGaussianRat) (u v : AzBigExpFloat) : (ℕ → Encl) × (ℕ → Encl) :=
  (linEncl u (-v) one (lnExactEncl z) (argRatEncl z), linEncl v u one (lnExactEncl z) (argRatEncl z))

theorem ratExpo_eCv (h0 : z.toComplex ≠ 0) (hu : u.isFinite = true) (hv : v.isFinite = true) :
    ECv (ratExpo z u v).1 (Real.log ‖z.toComplex‖ * fval u - Complex.arg z.toComplex * fval v) ∧
      ECv (ratExpo z u v).2 (Real.log ‖z.toComplex‖ * fval v + Complex.arg z.toComplex * fval u) := by
  have hL := lnExactEncl_eCv h0
  have hA := argRatEncl_eCv h0
  have huv := toVal_of_isFinite hu
  have hvv := toVal_of_isFinite hv
  constructor
  · have h := ECv.lin huv (toVal_neg_of_coe hvv) toVal_one' one_pos hL hA
    unfold ratExpo
    convert h using 1
    ring
  · have h := ECv.lin hvv huv toVal_one' one_pos hL hA
    unfold ratExpo
    convert h using 1
    ring

/-- The enclosures of a part of `z ^ (u + vi)`. -/
def ratFloatEncl (sn : Bool) (z : AzGaussianRat) (u v : AzBigExpFloat) : ℕ → Encl :=
  expTrigEncl sn (ratExpo z u v).1 (ratExpo z u v).2

theorem ratFloatEncl_eCv (sn : Bool) (h0 : z.toComplex ≠ 0) (hu : u.isFinite = true) (hv : v.isFinite = true) :
    ECv (ratFloatEncl sn z u v) (partOf sn (z.toComplex ^ (⟨fval u, fval v⟩ : ℂ))) := by
  obtain ⟨h1, h2⟩ := ratExpo_eCv h0 hu hv
  rw [partOf_cpow_parts sn h0]
  exact expTrigEncl_eCv sn h1 h2

/-- The enclosures of a rational number. -/
def ratPowEncl (e : RatPow) (w : ℕ) : Encl :=
  if w = 0 then (zero, zero) else ((e.round w .Floor).1, (e.round w .Ceiling).1)

theorem ratPowEncl_eCv (e : RatPow) : ECv (ratPowEncl e) e.real := by
  refine ⟨fun w => 4 * |e.real| * (1 / 2 : ℝ) ^ w, by simpa using tendsto_half_pow.const_mul (4 * |e.real|),
    fun w hw => ?_⟩
  have : NeZero w := ⟨by omega⟩
  obtain ⟨l, hl, hl1, hl2⟩ := roundVal_floor_abs w e.real
  obtain ⟨h, hh, hh1, hh2⟩ := roundVal_ceiling_abs w e.real
  unfold ratPowEncl
  rw [ite_eq_right (by omega), e.round_eq, e.round_eq]
  exact ⟨l, h, hl, hh, hl1, hh1, by linarith⟩

/-- The sign of a number from its rounding to two bits. -/
theorem sign_of_round {x : ℝ} {r : AzBigExpFloat × Ordering} (h : r = roundVal 2 .Nearest (some (x : EReal))) :
    if r.1.isNegative then x ≤ 0 else 0 ≤ x := by
  obtain ⟨y, hy, hy1⟩ := roundVal_nearest_abs 2 x
  rw [← h] at hy
  have hs := toVal_sign_of_isNegative hy
  have h2 : |y - x| ≤ |x| / 2 := by linarith
  obtain ⟨h3, h4⟩ := abs_le.mp h2
  split_ifs with hn
  · by_contra hc
    rw [abs_of_pos (not_le.mp hc)] at h3
    linarith [hs.1 hn, not_le.mp hc]
  · by_contra hc
    rw [abs_of_neg (not_le.mp hc)] at h4
    linarith [hs.2 (by simpa using hn), not_le.mp hc]

/-- The enclosures of a part of `z ^ w₀`, exact if it is rational, and whether it is negative. -/
def baseEncl (sn : Bool) (z : AzGaussianRat) (h0 : z.toComplex ≠ 0) (w₀ : AzGaussianRat) : (ℕ → Encl) × Bool :=
  (match exactPart? sn z h0 w₀ with
    -- a huge rational number is not computed
    | some e => if e.size ≤ 65536 then ratPowEncl e else powRatEncl sn z w₀
    | none => powRatEncl sn z w₀,
    (powRatPart sn z w₀ h0 2 .Nearest).1.isNegative)

theorem baseEncl_spec (sn : Bool) (h0 : z.toComplex ≠ 0) (w₀ : AzGaussianRat) :
    ECv (baseEncl sn z h0 w₀).1 (partOf sn (z.toComplex ^ w₀.toComplex)) ∧
      (if (baseEncl sn z h0 w₀).2 then partOf sn (z.toComplex ^ w₀.toComplex) ≤ 0
        else 0 ≤ partOf sn (z.toComplex ^ w₀.toComplex)) := by
  refine ⟨?_, sign_of_round (powRatPart_eq sn h0 w₀ 2 .Nearest)⟩
  have h := exactPart?_spec sn h0 w₀
  unfold baseEncl
  dsimp only
  cases hex : exactPart? sn z h0 w₀ with
  | some e =>
    rw [hex] at h
    dsimp only at h ⊢
    split_ifs
    · rw [h]; exact ratPowEncl_eCv e
    · exact powRatEncl_eCv sn h0 w₀
  | none => exact powRatEncl_eCv sn h0 w₀

/-- The enclosures of a part of `z ^ w − z ^ w₀`, where `w₀` is `w` without its extremely small parts. -/
def tinyDiffEncl (sn : Bool) (z : AzGaussianRat) (h0 : z.toComplex ≠ 0) (u v : AzBigExpFloat) : ℕ → Encl :=
  let w₀ := gaussOf (dropTiny z u) (dropTiny z v)
  let E := ratExpo z (keepTiny z u) (keepTiny z v)
  let A := baseEncl sn z h0 w₀
  let B := baseEncl (!sn) z h0 w₀
  linEncl one (if sn then one else -one) one (mulEncl A.2 A.1 (expReM1Encl E)) (mulEncl B.2 B.1 (expImEncl E))

theorem tinyDiffEncl_spec (sn : Bool) (h0 : z.toComplex ≠ 0) (hu : u.isFinite = true) (hv : v.isFinite = true) :
    ECv (tinyDiffEncl sn z h0 u v) (partOf sn (z.toComplex ^ (⟨fval u, fval v⟩ : ℂ))
      - partOf sn (z.toComplex ^ (gaussOf (dropTiny z u) (dropTiny z v)).toComplex)) := by
  obtain ⟨u1, u2, u3⟩ := dropTiny_spec (z := z) hu
  obtain ⟨v1, v2, v3⟩ := dropTiny_spec (z := z) hv
  set w₀ := gaussOf (dropTiny z u) (dropTiny z v) with hw₀
  have hw₀c : w₀.toComplex = ⟨fval (dropTiny z u), fval (dropTiny z v)⟩ := toComplex_gaussOf u1 v1
  obtain ⟨hX, hY⟩ := ratExpo_eCv h0 u2 v2
  set X := Real.log ‖z.toComplex‖ * fval (keepTiny z u) - Complex.arg z.toComplex * fval (keepTiny z v) with hXd
  set Y := Real.log ‖z.toComplex‖ * fval (keepTiny z v) + Complex.arg z.toComplex * fval (keepTiny z u) with hYd
  set P := z.toComplex ^ w₀.toComplex with hP
  have hS : ECv (expImEncl (ratExpo z (keepTiny z u) (keepTiny z v))) (Real.exp X * Real.sin Y) :=
    hX.exp.prod (Real.exp_pos X).le hY.sin
  have hC : ECv (expReM1Encl (ratExpo z (keepTiny z u) (keepTiny z v))) (Real.exp X * Real.cos Y - 1) := by
    have h := ECv.lin toVal_one' toVal_one' toVal_one' one_pos (hX.exp.prod (Real.exp_pos X).le hY.cosM1) hX.expM1
    unfold expReM1Encl
    convert h using 1
    ring
  have hσ : (if sn then one else -one : AzBigExpFloat).toVal
      = some (((if sn then 1 else -1 : ℝ)) : EReal) := by
    cases sn
    · exact toVal_neg_of_coe toVal_one'
    · exact toVal_one'
  obtain ⟨a1, a2⟩ := baseEncl_spec sn h0 w₀
  obtain ⟨b1, b2⟩ := baseEncl_spec (!sn) h0 w₀
  have hA := ECv.lin toVal_one' hσ toVal_one' one_pos (a1.mul hC _ a2) (b1.mul hS _ b2)
  have hval : partOf sn (z.toComplex ^ (⟨fval u, fval v⟩ : ℂ)) - partOf sn P
      = (1 * (partOf sn P * (Real.exp X * Real.cos Y - 1))
        + (if sn then 1 else -1) * (partOf (!sn) P * (Real.exp X * Real.sin Y))) / 1 := by
    have e1 : (⟨fval u, fval v⟩ : ℂ) = w₀.toComplex + ⟨fval (keepTiny z u), fval (keepTiny z v)⟩ := by
      rw [hw₀c, u3, v3]; apply Complex.ext <;> simp
    have e2 : z.toComplex ^ (⟨fval (keepTiny z u), fval (keepTiny z v)⟩ : ℂ) = Complex.exp ⟨X, Y⟩ := by
      rw [Complex.cpow_def_of_ne_zero h0]
      congr 1
      apply Complex.ext
      · rw [Complex.mul_re, Complex.log_re, Complex.log_im]
      · rw [Complex.mul_im, Complex.log_re, Complex.log_im]
    rw [e1, Complex.cpow_add _ _ h0, e2, ← hP]
    unfold partOf
    cases sn
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Complex.mul_re, Complex.exp_re, Complex.exp_im]
      ring
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Complex.mul_im, Complex.exp_re, Complex.exp_im]
      ring
  rw [hval]
  exact hA

/-! ### Brackets -/

/-- The rounding procedure of `e + y`. -/
def ratPlus (e : RatPow) (y : AzBigExpFloat) : Roundable := fun p mode =>
  let r := addRatPrecRound (y <<< AzInt.ofInt (-e.s)) e.value p mode
  (r.1 <<< AzInt.ofInt e.s, r.2)

theorem ratPlus_rounds (e : RatPow) {y : AzBigExpFloat} {yv : ℝ} (hy : y.toVal = some (yv : EReal)) :
    Rounds (ratPlus e y) (e.real + yv) := fun p _ mode => by
  have hs := toVal_shiftLeft_of_toVal hy (AzInt.ofInt (-e.s))
  rw [AzInt.toInt_ofInt] at hs
  have h := roundVal_mul_two_zpow p mode (yv * 2 ^ (-e.s) + e.value.toRat) (AzInt.ofInt e.s)
  rw [AzInt.toInt_ofInt] at h
  unfold ratPlus RatPow.real
  dsimp only
  rw [addRatPrecRound_eq_liftVal, liftVal, hs, Option.bind_some, Spec.add_coe_coe, ← h]
  congr 3
  rw [add_mul, mul_assoc, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, mul_one, add_comm]

/-- The bracket `e + A w`, with a lower end that is strictly lower. -/
def ratApprox (e : RatPow) (A : ℕ → Encl) (w : ℕ) : Roundable × Roundable :=
  let q := A w
  (ratPlus e (strictLow q w), ratPlus e q.2)

theorem ratApprox_spec (e : RatPow) {A : ℕ → Encl} {w : ℕ} {x δ : ℝ} (h : IsEnclW (A w) x δ) (hw : 64 ≤ w) :
    IsBracket (ratApprox e A w) (e.real + x) := by
  obtain ⟨lo, hlo, h1, hi, hhi, h2, -⟩ := strictLow_spec h hw
  exact ⟨_, _, ratPlus_rounds e hlo, ratPlus_rounds e hhi, by linarith, by linarith⟩

/-- The bracket next to a rational part of `z ^ w₀`, if there is one. -/
def tinyAlt (sn : Bool) (z : AzGaussianRat) (h0 : z.toComplex ≠ 0) (u v : AzBigExpFloat) :
    Option (RatPow × (ℕ → Encl)) :=
  (exactPart? sn z h0 (gaussOf (dropTiny z u) (dropTiny z v))).map fun e => (e, tinyDiffEncl sn z h0 u v)

/-- The bracket at the working precision `w`. -/
def ratFloatApprox (sn : Bool) (z : AzGaussianRat) (u v : AzBigExpFloat) (alt : Option (RatPow × (ℕ → Encl)))
    (p : ℕ) (mode : RoundingMode) (w : ℕ) : Roundable × Roundable :=
  let r := listApprox [] (ratFloatEncl sn z u v) w
  if (roundingPossible r.1 r.2 p mode).isSome then r
  else firstDeciding p mode r [fun _ => alt.map fun a => ratApprox a.1 a.2 w]

theorem ratFloatNear_spec (sn : Bool) (h0 : z.toComplex ≠ 0) (hu : u.isFinite = true) (hv : v.isFinite = true) {w : ℕ} (hw : 64 ≤ w) :
    IsBracket (listApprox [] (ratFloatEncl sn z u v) w) (partOf sn (z.toComplex ^ (⟨fval u, fval v⟩ : ℂ))) := by
  obtain ⟨ε, -, hA⟩ := ratFloatEncl_eCv sn h0 hu hv
  obtain ⟨lv, hv', h1, h2, h3, h4, -⟩ := listApprox_spec (l := []) (fun x hx => by simp at hx) (hA w hw) hw
  rw [realSum_nil, zero_add] at h3 h4
  exact ⟨lv, hv', h1, h2, h3, h4⟩

theorem ratFloatApprox_spec (sn : Bool) (h0 : z.toComplex ≠ 0) (hu : u.isFinite = true) (hv : v.isFinite = true)
    (p : ℕ) (mode : RoundingMode) {w : ℕ} (hw : 64 ≤ w) :
    IsBracket (ratFloatApprox sn z u v (tinyAlt sn z h0 u v) p mode w)
      (partOf sn (z.toComplex ^ (⟨fval u, fval v⟩ : ℂ))) := by
  have near := ratFloatNear_spec sn h0 hu hv hw
  unfold ratFloatApprox
  dsimp only
  split_ifs
  · exact near
  refine firstDeciding_spec near fun f hf q hq => ?_
  rw [List.mem_singleton] at hf
  subst hf
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hq
  unfold tinyAlt at ha
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp ha
  have hs := exactPart?_spec sn h0 (gaussOf (dropTiny z u) (dropTiny z v))
  rw [he] at hs
  dsimp only at hs
  obtain ⟨ε, -, hD⟩ := tinyDiffEncl_spec sn h0 hu hv
  have := ratApprox_spec e (hD w hw) hw
  rwa [← hs, add_sub_cancel] at this

theorem ratFloatApprox_isSome_exists (sn : Bool) (h0 : z.toComplex ≠ 0) (hu : u.isFinite = true)
    (hv : v.isFinite = true) (alt : Option (RatPow × (ℕ → Encl))) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hirr : Irrational (partOf sn (z.toComplex ^ (⟨fval u, fval v⟩ : ℂ)))) (w₀ : ℕ) (hw₀ : 0 < w₀) :
    ∃ f : ℕ, (roundingPossible (ratFloatApprox sn z u v alt p mode (w₀ * 2 ^ f)).1
      (ratFloatApprox sn z u v alt p mode (w₀ * 2 ^ f)).2 p mode).isSome = true := by
  obtain ⟨ε, hε, hA⟩ := ratFloatEncl_eCv sn h0 hu hv
  set x := partOf sn (z.toComplex ^ (⟨fval u, fval v⟩ : ℂ))
  have hη : Tendsto (fun w => ε w + (5 * (2 * (|x| + ε w) + 1)) * (1 / 2 : ℝ) ^ w) atTop (𝓝 0) := by
    have := hε.add (((((hε.const_add |x|).const_mul 2).add_const 1).const_mul 5).mul tendsto_half_pow)
    simpa using this
  obtain ⟨f, hf⟩ := exists_isSome_of_irrational_threshold p mode _ hirr _ hη 64 (fun W hW => by
    obtain ⟨lv, hv', h1, h2, h3, h4, h5⟩ := listApprox_spec (l := []) (fun x hx => by simp at hx) (hA W hW) hW
    rw [realSum_nil, zero_add] at h3 h4
    exact ⟨lv, hv', h1, h2, h3.le, h4, h5⟩) w₀ hw₀
  refine ⟨f, ?_⟩
  unfold ratFloatApprox
  dsimp only
  rw [ite_eq_left hf]
  exact hf

/-! ### The part -/

/-- The working precision at the start: large parts of the exponent need more bits. -/
def ratFloatStart (u v : AzBigExpFloat) (p : ℕ) : ℕ :=
  let big := fun x : AzBigExpFloat => if (expOf x).sign then (expOf x).abs.toNat else 0
  p + zivGuardBits + big u + big v

/-- A part of `z ^ (u + vi)` for a Gaussian rational `z ≠ 0` and finite floats `u`, `v`, rounded to precision `p` with
`mode`, and the comparison with the exact value. -/
def ratPowFloatPart (sn : Bool) (z : AzGaussianRat) (h0 : z.toComplex ≠ 0) (u v : AzBigExpFloat)
    (hu : u.isFinite = true) (hv : v.isFinite = true) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if ht : (isTinyFor z u || isTinyFor z v) = true then
    match hex : exactTiny? sn z u v with
    | some e => e.round p mode
    | none =>
      -- usually this decides, without the rational number `z ^ w₀`, which can be huge
      match zivLoopOpt (listApprox [] (ratFloatEncl sn z u v)) p mode 1 (ratFloatStart u v p) with
      | some r => r
      | none => zivLoopCertified (ratFloatApprox sn z u v (tinyAlt sn z h0 u v) p mode) p mode (ratFloatStart u v p)
        (ratFloatApprox_isSome_exists sn h0 hu hv _ p mode
          (by have h := exactTiny?_spec sn h0 hu hv ht; rw [hex] at h; exact h) _
          (by unfold ratFloatStart zivGuardBits; dsimp only; omega))
  else powRatPart sn z (gaussOf u v) h0 p mode

/-- **A part of `z ^ w` is correctly rounded** for a Gaussian rational `z ≠ 0` and finite floats. -/
theorem ratPowFloatPart_eq (sn : Bool) (h0 : z.toComplex ≠ 0) (hu : u.isFinite = true) (hv : v.isFinite = true)
    (p : ℕ) [NeZero p] (mode : RoundingMode) : ratPowFloatPart sn z h0 u v hu hv p mode
      = roundVal p mode (some ((partOf sn (z.toComplex ^ (⟨fval u, fval v⟩ : ℂ)) : ℝ) : EReal)) := by
  unfold ratPowFloatPart
  split_ifs with ht
  · split
    · next e hex =>
      have h := exactTiny?_spec sn h0 hu hv ht
      rw [hex] at h
      dsimp only at h
      rw [e.round_eq, h]
    · next hex =>
      have h := exactTiny?_spec sn h0 hu hv ht
      rw [hex] at h
      split
      · next r hr =>
        exact zivLoopOpt_some (fun w hw => ratFloatNear_spec sn h0 hu hv hw) _ _ (by unfold ratFloatStart zivGuardBits; dsimp only; omega) r hr
      exact zivLoopCertified_eq_threshold' p mode _ _ (not_mem_floatSet_of_irrational p h) _
        (by unfold ratFloatStart zivGuardBits; dsimp only; omega)
        (fun W hW => by
          obtain ⟨lv, hv', h1, h2, h3, h4⟩ := ratFloatApprox_spec sn h0 hu hv p mode (w := W)
            (by unfold ratFloatStart zivGuardBits at hW; dsimp only at hW; omega)
          exact ⟨lv, hv', h1, h2, h3.le, h4⟩) _
  · rw [powRatPart_eq, toComplex_gaussOf hu hv]

end

end Azurite
