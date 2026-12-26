/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.PowIntPart

@[expose] public section

/-!
# `z ^ u` for finite floats `z ≠ 0` and `u ≠ 0`

`cpowRealPart sn a b u` is the real part (the imaginary part for `sn`) of `(a + bi) ^ u`, correctly rounded
(`cpowRealPart_eq`).  Write `u = ±o · 2^E` with an odd `o` (`oddForm`).

* For `z > 0` it is the real power.
* For `E ≥ 0` the exponent is an integer (`powIntPart`).
* For `E < 0` the principal `2^(−E)`-th root of `z` is taken exactly if its parts are floats (`exactRoot?`), and raised to the
  power `±o`.
* Otherwise that root is not in `ℚ(i)`, and a part of the power is `0` or irrational.  It is `0` only for the
  real part at `z < 0` and `E = −1`, where the imaginary part is `±|z|^u`.  In all other cases the certified loop of
  `PowLoop.lean` ends.
-/

namespace Azurite.AzBigExpFloat

open AzComplexBigExpFloat

/-- The sign, the odd integer `o` and the exponent `E` with `u = ±o · 2^E`, for a finite `u ≠ 0`. -/
def oddForm (u : AzBigExpFloat) : Bool × AzNat × AzInt :=
  match u with
  | .finite s e _ m _ =>
    let c := m.trailingZeros.getD 0
    (s, m.shiftRight c, e - (AzNat.ofNat m.size).toAzInt + (AzNat.ofNat c).toAzInt)
  | _ => (true, 1, 0)

theorem oddForm_spec {u : AzBigExpFloat} (hu : u.isNormal = true) : (oddForm u).2.1.toNat % 2 = 1 ∧
    fval u = (if (oddForm u).1 then 1 else -1) * (oddForm u).2.1.toNat * 2 ^ (oddForm u).2.2.toInt := by
  cases u with
  | finite s e q m hv =>
    have hm : m ≠ 0 := finiteValid_ne_zero hv
    have h1 := toNat_eq_shiftRight_trailingZeros_mul m hm
    unfold oddForm
    dsimp only
    constructor
    · rw [AzNat.trailingZeros_eq_padicValNat m hm, Option.getD_some, AzNat.toNat_shiftRight] at *
      have h2 := Nat.not_dvd_ordCompl Nat.prime_two (toNat_ne_zero_of_ne_zero hm)
      rw [Nat.factorization_def _ Nat.prime_two] at h2
      omega
    · generalize m.trailingZeros.getD 0 = c at h1
      generalize m.shiftRight c = o at h1
      show finiteVal s e m = _
      unfold finiteVal
      rw [AzInt.toInt_add, AzInt.toInt_sub, AzNat.toInt_toAzInt, AzNat.toInt_toAzInt, AzNat.toNat_ofNat,
        AzNat.toNat_ofNat, zpow_add₀ two_ne_zero, zpow_natCast]
      have h3 : (m.toNat : ℝ) = o.toNat * 2 ^ c := by exact_mod_cast h1
      rw [h3]; ring
  | _ => simp [isNormal] at hu

/-- `±o`. -/
def signedInt (s : Bool) (o : AzNat) : AzInt := AzInt.mkNorm s o

theorem toInt_signedInt (s : Bool) (o : AzNat) :
    (signedInt s o).toInt = (if s then 1 else -1) * (o.toNat : ℤ) := by
  unfold signedInt
  rw [AzInt.toInt_mkNorm]
  cases s <;> simp

section

variable {a b u : AzBigExpFloat}

theorem cval_ne_zero (h0 : fval a ≠ 0 ∨ fval b ≠ 0) : cval a b ≠ 0 := fun h => by
  rcases h0 with h' | h'
  · exact h' (by have := congrArg Complex.re h; simpa [cval] using this)
  · exact h' (by have := congrArg Complex.im h; simpa [cval] using this)

theorem cval_mem_gaussField (ha : a.isFinite = true) (hb : b.isFinite = true) : cval a b ∈ gaussField := by
  obtain ⟨p, hp⟩ := exists_rat_fval ha
  obtain ⟨q, hq⟩ := exists_rat_fval hb
  exact ⟨p, q, by unfold cval; rw [hp, hq]; apply Complex.ext <;> simp⟩

/-- If the principal `2^k`-th root of `z` is not in `ℚ(i)` and `n` is odd, the parts of its `n`-th power are irrational, unless
`z < 0` and `k = 1`. -/
theorem irrational_root_zpow (sn : Bool) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h0 : fval a ≠ 0 ∨ fval b ≠ 0) (hneg : fval b = 0 → fval a < 0) {k : ℕ} {x : ℂ}
    (hx : x ^ 2 ^ k = cval a b) (hK : x ∉ gaussField) {n : ℤ} (hn : n % 2 = 1) (h1 : ¬ (fval b = 0 ∧ k = 1)) :
    Irrational (partOf sn (x ^ n)) := by
  have hz := cval_ne_zero h0
  have hzK := cval_mem_gaussField ha hb
  have hk0 : k ≠ 0 := by rintro rfl; rw [pow_zero, pow_one] at hx; exact hK (hx ▸ hzK)
  have hx0 : x ≠ 0 := fun h => hz (by rw [← hx, h, zero_pow (by positivity)])
  -- the power is not in `ℚ(i)`
  have hy : x ^ n ∉ gaussField := fun h => hK (by
    have hc : IsCoprime n ((2 ^ k : ℕ) : ℤ) := by
      push_cast
      exact (show IsCoprime n 2 from ⟨1, -(n / 2), by omega⟩).pow_right
    obtain ⟨r, s, hrs⟩ := hc
    have : x = (x ^ n) ^ r * (cval a b) ^ s := by
      rw [← hx, ← zpow_natCast x, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hx0]
      conv_lhs => rw [← zpow_one x]
      congr 1; rw [← hrs]; ring
    rw [this]
    exact gaussField.mul_mem (zpow_mem h r) (zpow_mem hzK s))
  have hpow : (x ^ n) ^ 2 ^ k = cval a b ^ n := by
    rw [← hx, ← zpow_natCast, ← zpow_mul, ← zpow_natCast x, ← zpow_mul, mul_comm]
  refine (irrational_or_zero_of_two_pow sn hy (hpow ▸ zpow_mem hzK n)).resolve_left fun hp => ?_
  -- the square of the power is real
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (x ^ n) ^ 2 = (r : ℂ) := by
    refine ⟨((x ^ n) ^ 2).re, ?_⟩
    apply Complex.ext
    · simp
    · rw [Complex.ofReal_im, pow_two, Complex.mul_im]
      unfold partOf at hp
      cases sn
      · simp only [Bool.false_eq_true, ↓reduceIte] at hp; rw [hp]; ring
      · simp only [↓reduceIte] at hp; rw [hp]; ring
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hreal : cval a b ^ n = ((r ^ 2 ^ j : ℝ) : ℂ) := by
    rw [← hpow, Nat.succ_eq_add_one, pow_succ', pow_mul, hr]; push_cast; rfl
  -- so `z` is real
  obtain ⟨qa, ea⟩ := exists_rat_fval ha
  obtain ⟨qb, eb⟩ := exists_rat_fval hb
  have ezq : cval a b = ⟨qa, qb⟩ := by unfold cval; rw [ea, eb]; apply Complex.ext <;> simp
  have hodd : n.natAbs % 2 = 1 := by omega
  have hb0 : fval b = 0 := by
    by_contra hc
    have hq : qb ≠ 0 := fun h => hc (by rw [eb, h, Rat.cast_zero])
    have h2 := im_pow_ne_zero_of_odd (a := qa) hq hodd
    rw [← ezq] at h2
    have h3 : (cval a b ^ n.natAbs).im = 0 := by
      rcases Int.natAbs_eq n with h | h
      · rw [h, zpow_natCast] at hreal; rw [hreal, Complex.ofReal_im]
      · rw [h, zpow_neg, zpow_natCast, inv_eq_iff_eq_inv, ← Complex.ofReal_inv] at hreal
        rw [hreal, Complex.ofReal_im]
    exact h2 h3
  have ha0 := hneg hb0
  have hj : j ≠ 0 := fun h => h1 ⟨hb0, by rw [h]⟩
  -- an even power is positive, and an odd power of a negative number is negative
  have h4 : (fval a) ^ n = r ^ 2 ^ j := by
    have : cval a b = ((fval a : ℝ) : ℂ) := by unfold cval; rw [hb0]; simp
    rw [this] at hreal
    exact_mod_cast hreal
  have h5 : fval a ^ n < 0 := (Int.odd_iff.mpr hn).zpow_neg ha0
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  rw [h4, Nat.succ_eq_add_one, pow_succ, pow_mul] at h5
  exact absurd h5 (not_lt.mpr (sq_nonneg _))

/-- `z ^ u = (z ^ (1/2^k)) ^ n` for `u = n / 2^k`. -/
theorem cpow_eq_root_zpow (z : ℂ) {w : ℝ} {n : ℤ} {k : ℕ} (h : w = n * (2 ^ k : ℝ)⁻¹) :
    z ^ (w : ℂ) = (z ^ ((2 ^ k : ℕ) : ℂ)⁻¹) ^ n := by
  rw [← Complex.cpow_int_mul]
  congr 1
  rw [h]; push_cast; rfl

/-- The data of `u = n / 2^k`: `n = ±o` and `k = −E`. -/
theorem oddForm_neg (hu : u.isNormal = true) (hE : ¬ (oddForm u).2.2.sign = true) :
    fval u = ((signedInt (oddForm u).1 (oddForm u).2.1).toInt : ℝ) * (2 ^ (oddForm u).2.2.abs.toNat : ℝ)⁻¹ ∧
      (signedInt (oddForm u).1 (oddForm u).2.1).toInt % 2 = 1 := by
  obtain ⟨h1, h2⟩ := oddForm_spec hu
  rw [toInt_signedInt]
  constructor
  · rw [h2]
    have : (oddForm u).2.2.toInt = -((oddForm u).2.2.abs.toNat : ℤ) := by
      unfold AzInt.toInt; rw [ite_eq_right hE]
    rw [this, zpow_neg, zpow_natCast]
    cases (oddForm u).1 <;> push_cast <;> ring
  · cases (oddForm u).1 <;> simp <;> omega

theorem irrational_cpow_real (sn : Bool) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hu : u.isNormal = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0) (hpos : ¬ (b.isZero && a.isPositive) = true)
    (hE : ¬ (oddForm u).2.2.sign = true) (hr : exactRoot? (oddForm u).2.2.abs.toNat a b = none)
    (h1 : ¬ (b.isZero && (oddForm u).2.2.abs.toNat == 1) = true) : Irrational (cpowVal sn a b u zero) := by
  obtain ⟨e1, e2⟩ := oddForm_neg hu hE
  have hK := exactRoot?_none _ ha hb hr
  have hsp := toVal_sign_of_isPositive (toVal_of_isFinite ha)
  have hbz := isZero_iff_toVal (x := b)
  rw [toVal_of_isFinite hb] at hbz
  have hbz' : b.isZero = true ↔ fval b = 0 := by rw [hbz]; norm_cast; simp
  have := irrational_root_zpow sn ha hb h0 (fun h => by
      have hp : ¬ a.isPositive = true := fun h' => hpos (by rw [Bool.and_eq_true]; exact ⟨hbz'.mpr h, h'⟩)
      exact lt_of_le_of_ne (hsp.2 (by simpa using hp)) (h0.resolve_right (not_not.mpr h)))
    (Complex.cpow_nat_inv_pow (cval a b) (by positivity)) hK e2
    (fun h => h1 (by rw [Bool.and_eq_true]; exact ⟨hbz'.mpr h.1, by rw [h.2]; rfl⟩))
  rw [← cpow_eq_root_zpow _ e1] at this
  rw [cpowVal_real]; exact this

/-- A part of `(a + bi) ^ u` for finite floats with `a + bi ≠ 0` and `u ≠ 0`, rounded to precision `p` with `mode`, and the
comparison with the exact value. -/
def cpowRealPart (sn : Bool) (a b u : AzBigExpFloat) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hu : u.isNormal = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if hpos : (b.isZero && a.isPositive) = true then (if sn then (zero, .eq) else powPrecRound a u p mode)
  else if hE : (oddForm u).2.2.sign = true then
    if b.isZero then (if sn then (zero, .eq) else powPrecRound a u p mode)
    else if a.isZero then signTimes (quarterTurn sn u).1 (powPrecRound b u p) mode
    else powIntPart sn a b
      (signedInt (oddForm u).1 ((oddForm u).2.1 <<< (oddForm u).2.2.abs.toNat)) p mode
  else
    match hr : exactRoot? (oddForm u).2.2.abs.toNat a b with
    | some r => powIntPart sn r.1 r.2 (signedInt (oddForm u).1 (oddForm u).2.1) p mode
    | none =>
      if h1 : (b.isZero && (oddForm u).2.2.abs.toNat == 1) = true then
        signTimes (quarterTurn sn (ofAzInt (signedInt (oddForm u).1 (oddForm u).2.1))).1
          (powPrecRound (-a) u p) mode
      else cpowPartPrecRound sn a b u zero (axisSeriesAlt sn p a b u) ha hb h0 ((isNormal_iff_isFinite_ne_zero u).mp hu).1 rfl
        (irrational_cpow_real sn ha hb hu h0 hpos hE hr h1) p mode

/-- **A part of `z ^ u` is correctly rounded** for finite floats `z ≠ 0` and `u ≠ 0`. -/
theorem cpowRealPart_eq (sn : Bool) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hu : u.isNormal = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    cpowRealPart sn a b u ha hb hu h0 p mode
      = roundVal p mode (some ((partOf sn (cval a b ^ ((fval u : ℝ) : ℂ)) : ℝ) : EReal)) := by
  have huf := ((isNormal_iff_isFinite_ne_zero u).mp hu).1
  have hz : ∀ {x : AzBigExpFloat}, x.isZero = true → fval x = 0 := fun {x} h => by
    cases x <;> simp [isZero] at h; rfl
  have hp : ∀ (r : ℝ) (w : ℂ), partOf sn ((r : ℂ) * w) = r * partOf sn w := fun r w => by
    unfold partOf; rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]; cases sn <;> rfl
  have hcv := cval_ne_zero h0
  have hreal : ∀ {r : ℝ} {o : AzBigExpFloat × Ordering}, cval a b ^ ((fval u : ℝ) : ℂ) = ((r : ℝ) : ℂ) →
      o = roundVal p mode (some (r : EReal)) → (if sn then (zero, .eq) else o)
        = roundVal p mode (some ((partOf sn (cval a b ^ ((fval u : ℝ) : ℂ)) : ℝ) : EReal)) := fun {r o} e ho => by
    rw [e]
    unfold partOf
    split_ifs
    · rw [Complex.ofReal_im, EReal.coe_zero, roundVal_zero]
    · rw [Complex.ofReal_re, ho]
  have hsp := toVal_sign_of_isPositive (toVal_of_isFinite ha)
  unfold cpowRealPart
  by_cases hpos : (b.isZero && a.isPositive) = true
  · rw [dite_eq_left hpos]
    rw [Bool.and_eq_true] at hpos
    have ha0 := hsp.1 hpos.2
    refine hreal ?_ (pow_float_of_pos ha huf ha0 p mode)
    have : cval a b = ((fval a : ℝ) : ℂ) := by unfold cval; rw [hz hpos.1]; simp
    rw [this, Complex.ofReal_cpow ha0.le]
  rw [dite_eq_right hpos]
  by_cases hE : (oddForm u).2.2.sign = true
  · rw [dite_eq_left hE]
    -- the exponent is an integer
    have hn : fval u
        = ((signedInt (oddForm u).1 ((oddForm u).2.1 <<< (oddForm u).2.2.abs.toNat)).toInt : ℝ) := by
      rw [(oddForm_spec hu).2, toInt_signedInt, toNat_shiftLeft']
      have : (oddForm u).2.2.toInt = ((oddForm u).2.2.abs.toNat : ℤ) := by
        unfold AzInt.toInt; rw [ite_eq_left hE]
      rw [this, zpow_natCast]
      cases (oddForm u).1 <;> push_cast <;> ring
    set n := signedInt (oddForm u).1 ((oddForm u).2.1 <<< (oddForm u).2.2.abs.toNat)
    have hval : cval a b ^ ((fval u : ℝ) : ℂ) = cval a b ^ n.toInt := by
      rw [hn]; push_cast; exact Complex.cpow_intCast _ _
    split_ifs with h1 h2 h3
    · rw [hval]
      have : cval a b = ((fval a : ℝ) : ℂ) := by unfold cval; rw [hz h1]; simp
      rw [this, ← Complex.ofReal_zpow, partOf, ite_eq_left h2, Complex.ofReal_im, EReal.coe_zero, roundVal_zero]
    · rw [hval]
      have : cval a b = ((fval a : ℝ) : ℂ) := by unfold cval; rw [hz h1]; simp
      rw [this, ← Complex.ofReal_zpow, partOf, ite_eq_right h2, Complex.ofReal_re]
      exact pow_float_integer ha (h0.resolve_right (not_not.mpr (hz h1))) huf hn p mode
    · have hb0 := h0.resolve_left (not_not.mpr (hz h3))
      rw [signTimes_eq (quarterTurn_int sn huf hn) (cosSin_int sn _)
        (fun m => pow_float_integer hb hb0 huf hn p m), hval]
      congr 4
      have e : cval a b ^ n.toInt = ((fval b ^ n.toInt : ℝ) : ℂ) * Complex.I ^ n.toInt := by
        unfold cval; rw [hz h3, Complex.ofReal_zero, zero_add, mul_zpow]; push_cast; rfl
      rw [e, hp, I_zpow_part]; ring
    · rw [hval]; exact powIntPart_eq sn ha hb h0 n p mode
  · rw [dite_eq_right hE]
    obtain ⟨e1, e2⟩ := oddForm_neg hu hE
    split
    · next r hr =>
      obtain ⟨r1, r2, r3⟩ := exactRoot?_some _ (x := r.1) (y := r.2) ha hb hr
      have hr0 : fval r.1 ≠ 0 ∨ fval r.2 ≠ 0 := by
        by_contra hc
        push Not at hc
        have h4 : cval r.1 r.2 = 0 := by unfold cval; rw [hc.1, hc.2]; simp
        rw [h4] at r3
        exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero
          (inv_ne_zero (Nat.cast_ne_zero.mpr (by positivity)))).mpr hcv r3.symm
      rw [powIntPart_eq sn r1 r2 hr0, r3, ← cpow_eq_root_zpow _ e1]
    · next hr =>
      split_ifs with h1
      · -- the square root of a negative number
        rw [Bool.and_eq_true] at h1
        have hb0 := hz h1.1
        have hk : (oddForm u).2.2.abs.toNat = 1 := beq_iff_eq.mp h1.2
        have ha0 : fval a < 0 := by
          have hp' : ¬ a.isPositive = true := fun h' => hpos (by rw [Bool.and_eq_true]; exact ⟨h1.1, h'⟩)
          exact lt_of_le_of_ne (hsp.2 (by simpa using hp')) (h0.resolve_right (not_not.mpr hb0))
        have hna := toVal_neg_of_coe (toVal_of_isFinite ha)
        have hn := toVal_ofAzInt (signedInt (oddForm u).1 (oddForm u).2.1)
        rw [signTimes_eq (quarterTurn_int sn (isFinite_of_toVal_coe hn) (fval_of_toVal_coe hn)) (cosSin_int sn _)
          (fun m => pow_float_of_pos (isFinite_of_toVal_coe hna) huf
            (by rw [fval_of_toVal_coe hna]; linarith) p m)]
        congr 4
        rw [fval_of_toVal_coe hna]
        rw [hk, pow_one] at e1
        have hv : cval a b ^ ((fval u : ℝ) : ℂ) = (((-fval a) ^ fval u : ℝ) : ℂ)
            * Complex.exp (((Real.pi / 2 * (signedInt (oddForm u).1 (oddForm u).2.1).toInt : ℝ) : ℂ) * Complex.I) := by
          have h5 : cval a b = ((fval a : ℝ) : ℂ) := by unfold cval; rw [hb0]; simp
          rw [h5, Complex.ofReal_cpow_of_nonpos ha0.le]
          have h6 : (-(fval a : ℂ)) = ((-fval a : ℝ) : ℂ) := by push_cast; rfl
          rw [h6, ← Complex.ofReal_cpow (by linarith)]
          congr 2
          rw [show Real.pi / 2 * ((signedInt (oddForm u).1 (oddForm u).2.1).toInt : ℝ) = Real.pi * fval u by
            rw [e1]; ring]
          push_cast; ring_nf
        rw [hv, hp]
        have h7 : ∀ t : ℝ, partOf sn (Complex.exp ((t : ℂ) * Complex.I)) = cosSin sn t := fun t => by
          unfold partOf cosSin; rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
        rw [h7]; ring
      · rw [cpowPartPrecRound_eq sn ha hb h0 huf rfl _ p mode fun _ _ _ hq => by
          rw [cpowVal_real]; exact axisSeriesAlt_spec sn p ha hb huf hq, cpowVal_real]

/-! ### Next to a real power -/

/-- The enclosures of a part of `z ^ u`. -/
def realPartEncl (sn : Bool) (a b u : AzBigExpFloat) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hu : u.isNormal = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0) (w : ℕ) : Encl :=
  if h : w = 0 then (zero, zero)
  else
    haveI : NeZero w := ⟨h⟩
    ((cpowRealPart sn a b u ha hb hu h0 w .Floor).1, (cpowRealPart sn a b u ha hb hu h0 w .Ceiling).1)

theorem realPartEncl_eCv (sn : Bool) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hu : u.isNormal = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0) :
    ECv (realPartEncl sn a b u ha hb hu h0) (partOf sn (cval a b ^ ((fval u : ℝ) : ℂ))) := by
  set x := partOf sn (cval a b ^ ((fval u : ℝ) : ℂ))
  refine ⟨fun w => 4 * |x| * (1 / 2 : ℝ) ^ w, by simpa using tendsto_half_pow.const_mul (4 * |x|), fun w hw => ?_⟩
  have : NeZero w := ⟨by omega⟩
  obtain ⟨l, hl, hl1, hl2⟩ := roundVal_floor_abs w x
  obtain ⟨h, hh, hh1, hh2⟩ := roundVal_ceiling_abs w x
  unfold realPartEncl
  rw [dite_eq_right (by omega), cpowRealPart_eq, cpowRealPart_eq]
  exact ⟨l, h, hl, hh, hl1, hh1, by linarith⟩

/-- Is the part negative? -/
def realPartIsNeg (sn : Bool) (a b u : AzBigExpFloat) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hu : u.isNormal = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0) : Bool :=
  (cpowRealPart sn a b u ha hb hu h0 2 .Nearest).1.isNegative

theorem realPartIsNeg_spec (sn : Bool) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hu : u.isNormal = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0) :
    if realPartIsNeg sn a b u ha hb hu h0 then partOf sn (cval a b ^ ((fval u : ℝ) : ℂ)) ≤ 0
      else 0 ≤ partOf sn (cval a b ^ ((fval u : ℝ) : ℂ)) := by
  set x := partOf sn (cval a b ^ ((fval u : ℝ) : ℂ)) with hx
  obtain ⟨y, hy, hy1⟩ := roundVal_nearest_abs 2 x
  rw [hx, ← cpowRealPart_eq sn ha hb hu h0] at hy
  have hs := toVal_sign_of_isNegative hy
  have h2 : |y - x| ≤ |x| / 2 := by linarith
  obtain ⟨h3, h4⟩ := abs_le.mp h2
  unfold realPartIsNeg
  split_ifs with h
  · by_contra hc
    rw [abs_of_pos (not_le.mp hc)] at h3
    linarith [hs.1 h, not_le.mp hc]
  · by_contra hc
    rw [abs_of_neg (not_le.mp hc)] at h4
    linarith [hs.2 (by simpa using h), not_le.mp hc]

/-- The enclosures of a part of `z ^ u (e^(iv ln z) − 1)`. -/
def rotDiffEncl (sn : Bool) (a b u v : AzBigExpFloat) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hu : u.isNormal = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0) (p : ℕ) (w : ℕ) : Encl :=
  let F := powExpoAt p a b zero v one w
  linEncl one (if sn then one else -one) one
    (mulEncl (realPartIsNeg sn a b u ha hb hu h0) (realPartEncl sn a b u ha hb hu h0) (expReM1Encl F))
    (mulEncl (realPartIsNeg (!sn) a b u ha hb hu h0) (realPartEncl (!sn) a b u ha hb hu h0) (expImEncl F)) w

theorem rotDiffEncl_spec (sn : Bool) {v : AzBigExpFloat} (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hu : u.isNormal = true) (hv : v.isFinite = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0) (p : ℕ) :
    ECv (rotDiffEncl sn a b u v ha hb hu h0 p)
      (cpowVal sn a b u v - partOf sn (cval a b ^ ((fval u : ℝ) : ℂ))) := by
  have hz := cval_ne_zero h0
  have ec : ∀ x y : AzBigExpFloat, (⟨fval x, fval y⟩ : ℂ) = cval x y := fun x y => by
    unfold cval; apply Complex.ext <;> simp
  set P := cval a b ^ ((fval u : ℝ) : ℂ) with hP
  have hzv : zero.toVal = some ((0 : ℝ) : EReal) := by rw [toVal_zero, EReal.coe_zero]
  have hvv := toVal_of_isFinite hv
  have hL := lnAbsRel_eCv p ha hb h0
  have hT := argEncl_eCv ha hb h0
  have hX : ECv (powExpo p a b zero v one).1 _ := ECv.lin hzv (toVal_neg_of_coe hvv) toVal_one' one_pos hL hT
  have hY : ECv (powExpo p a b zero v one).2 _ := ECv.lin hvv hzv toVal_one' one_pos hL hT
  set L := Real.log ‖(⟨fval a, fval b⟩ : ℂ)‖ with hLd
  set θ := Complex.arg ⟨fval a, fval b⟩ with hθd
  set X := (0 * L + -fval v * θ) / 1 with hXd
  set Y := (fval v * L + 0 * θ) / 1 with hYd
  have hS : ECv (expImEncl (powExpo p a b zero v one)) (Real.exp X * Real.sin Y) :=
    hX.exp.prod (Real.exp_pos X).le hY.sin
  have hC : ECv (expReM1Encl (powExpo p a b zero v one)) (Real.exp X * Real.cos Y - 1) := by
    have h := ECv.lin toVal_one' toVal_one' toVal_one' one_pos (hX.exp.prod (Real.exp_pos X).le hY.cosM1) hX.expM1
    unfold expReM1Encl
    convert h using 1
    ring
  have hσ : (if sn then one else -one : AzBigExpFloat).toVal
      = some (((if sn then 1 else -1 : ℝ)) : EReal) := by
    cases sn
    · exact toVal_neg_of_coe toVal_one'
    · exact toVal_one'
  have hA := ECv.lin toVal_one' hσ toVal_one' one_pos
    ((realPartEncl_eCv sn ha hb hu h0).mul hC _ (realPartIsNeg_spec sn ha hb hu h0))
    ((realPartEncl_eCv (!sn) ha hb hu h0).mul hS _ (realPartIsNeg_spec (!sn) ha hb hu h0))
  have hval : cpowVal sn a b u v - partOf sn P = (1 * (partOf sn P * (Real.exp X * Real.cos Y - 1))
      + (if sn then 1 else -1) * (partOf (!sn) P * (Real.exp X * Real.sin Y))) / 1 := by
    have e1 : (⟨fval u, fval v⟩ : ℂ) = ((fval u : ℝ) : ℂ) + (fval v : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have e2 : cval a b ^ ((fval v : ℂ) * Complex.I) = Complex.exp ⟨X, Y⟩ := by
      rw [Complex.cpow_def_of_ne_zero hz]
      congr 1
      rw [hXd, hYd, hLd, hθd, ec]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.mul_im, Complex.log_re, Complex.log_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]; ring
      · simp only [Complex.mul_re, Complex.mul_im, Complex.log_re, Complex.log_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]; ring
    unfold cpowVal
    rw [ec, e1, Complex.cpow_add _ _ hz, e2, ← hP]
    unfold partOf
    cases sn
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Complex.mul_re, Complex.exp_re, Complex.exp_im]
      ring
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Complex.mul_im, Complex.exp_re, Complex.exp_im]
      ring
  rw [hval]
  have e : rotDiffEncl sn a b u v ha hb hu h0 p = _ := funext fun w => by
    unfold rotDiffEncl
    rw [powExpoAt_eq]
  rw [e]
  exact hA

/-- The bracket of a part of `z ^ (u + vi) = z ^ u e^(iv ln z)`: that of `z ^ u`, if it is a float with `p + 1` bits or next to an
axis, and the enclosure of the difference. -/
def realAlt (sn : Bool) (a b u v : AzBigExpFloat) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hu : u.isNormal = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0) (p : ℕ) [NeZero p] (w : ℕ) :
    Option (Roundable × Roundable) :=
  let r := cpowRealPart sn a b u ha hb hu h0 (p + 1) .Floor
  if r.2 = .eq then some (listApprox [r.1] (rotDiffEncl sn a b u v ha hb hu h0 p) w)
  else (axisSeriesAt? sn p a b u w).map fun d => d.approx (rotDiffEncl sn a b u v ha hb hu h0 p w)

theorem realAlt_spec (sn : Bool) {v : AzBigExpFloat} (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hu : u.isNormal = true) (hv : v.isFinite = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0) (p : ℕ) [NeZero p] {w : ℕ}
    (hw : 64 ≤ w) {q : Roundable × Roundable} (hq : realAlt sn a b u v ha hb hu h0 p w = some q) :
    IsBracket q (cpowVal sn a b u v) := by
  have : NeZero (p + 1) := ⟨Nat.succ_ne_zero p⟩
  obtain ⟨ε, -, hA⟩ := rotDiffEncl_spec sn ha hb hu hv h0 p
  have hA := hA w hw
  unfold realAlt at hq
  dsimp only at hq
  split_ifs at hq with hr
  · rw [Option.some.injEq] at hq
    subst hq
    rw [cpowRealPart_eq] at hr
    have ht := toVal_of_roundVal_eq hr
    rw [← cpowRealPart_eq sn ha hb hu h0] at ht
    have hl : AllFinite [(cpowRealPart sn a b u ha hb hu h0 (p + 1) .Floor).1] := fun x hx => by
      rw [List.mem_singleton.mp hx]; exact isFinite_of_toVal_coe ht
    obtain ⟨lv, hv', r1, r2, b1, b2, -⟩ := listApprox_spec hl hA hw
    rw [realSum_cons, realSum_nil, add_zero, fval_of_toVal_coe ht, add_sub_cancel] at b1 b2
    exact ⟨lv, hv', r1, r2, b1, b2⟩
  · obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hq
    have := (axisSeriesAt?_spec sn p ha hb ((isNormal_iff_isFinite_ne_zero u).mp hu).1 hd).approx_spec hA
    rwa [add_sub_cancel] at this

end

end Azurite.AzBigExpFloat
