/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Equiv.Sqrt
public import Azurite.AzComplexBigExpFloat.PowSeries
public import Azurite.Theory.Transcendental.DyadicPower
public import Azurite.AzBigExpFloat.Equiv.PowInt

@[expose] public section

/-!
# Exact principal `2^k`-th roots of floats

`exactRoot? k a b` takes `k` principal square roots of `a + bi`, each exactly, and fails as soon as one is not a
pair of floats.  Then the principal `2^k`-th root of `a + bi` is not even in `ℚ(i)` (`exactRoot?_none`): the parts of a
square root in `ℚ(i)` are dyadic, with no more bits than those of `a` and `b`.
-/

namespace Azurite.AzBigExpFloat

open AzComplexBigExpFloat

/-! ### Dyadic numbers -/

/-- A rational number whose square is dyadic is `0` or an odd number times a power of `2`. -/
theorem rat_of_sq_dyadic {q : ℚ} (h : ∃ k j : ℤ, (q : ℝ) * q = k * 2 ^ j) (h0 : q ≠ 0) :
    ∃ X i : ℤ, X % 2 = 1 ∧ (q : ℝ) = X * 2 ^ i := by
  obtain ⟨k, j, h⟩ := h
  -- the denominator is a power of `2`
  obtain ⟨t, ht⟩ : ∃ t : ℕ, q.den = 2 ^ t := by
    have hd : ((q.den * q.den : ℕ) : ℤ) ∣ q.num * q.num * 2 ^ j.natAbs := by
      have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
      have hq : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
      rw [hq] at h
      field_simp at h
      rcases le_total 0 j with hj | hj
      · refine Dvd.dvd.mul_right ⟨k * 2 ^ j.natAbs, ?_⟩ _
        have h2 : (2 : ℝ) ^ j = 2 ^ j.natAbs := by rw [← zpow_natCast]; congr 1; omega
        rw [h2] at h
        have : ((q.num * q.num : ℤ) : ℝ) = ((q.den * q.den : ℕ) : ℤ) * (k * 2 ^ j.natAbs : ℤ) := by
          push_cast; linarith
        exact_mod_cast this
      · refine ⟨k, ?_⟩
        have h2 : (2 : ℝ) ^ j * 2 ^ j.natAbs = 1 := by
          rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
          convert zpow_zero (2 : ℝ) using 2
          omega
        have : ((q.num * q.num * 2 ^ j.natAbs : ℤ) : ℝ) = ((q.den * q.den : ℕ) : ℤ) * (k : ℤ) := by
          push_cast
          calc (q.num : ℝ) * q.num * 2 ^ j.natAbs = (q.den * q.den * k * 2 ^ j) * 2 ^ j.natAbs := by
                congr 1; linarith
            _ = q.den * q.den * k * (2 ^ j * 2 ^ j.natAbs) := by ring
            _ = _ := by rw [h2]; ring
        exact_mod_cast this
    have hcop : IsCoprime ((q.den * q.den : ℕ) : ℤ) (q.num * q.num) := by
      have : IsCoprime (q.den : ℤ) q.num := by
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
        exact_mod_cast q.reduced
      push_cast
      exact (this.mul_left this).mul_right (this.mul_left this)
    have h3 := hcop.dvd_of_dvd_mul_left hd
    have h4 : q.den ∣ 2 ^ j.natAbs := (Dvd.intro _ rfl).trans (by exact_mod_cast h3)
    obtain ⟨t, -, ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h4
    exact ⟨t, ht⟩
  obtain ⟨s, o, ho, hs⟩ := Nat.exists_eq_two_pow_mul_odd (n := q.num.natAbs)
    (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr h0))
  have ho' := Nat.odd_iff.mp ho
  refine ⟨q.num.sign * o, s - t, ?_, ?_⟩
  · rcases lt_or_gt_of_ne (Rat.num_ne_zero.mpr h0) with hn | hn
    · rw [Int.sign_eq_neg_one_of_neg hn]; omega
    · rw [Int.sign_eq_one_of_pos hn]; omega
  · have hq : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
    have hn : (q.num : ℝ) = q.num.sign * (2 ^ s * o) := by
      have : q.num = q.num.sign * q.num.natAbs := (Int.sign_mul_natAbs _).symm
      rw [hs] at this
      exact_mod_cast this
    rw [hq, ht, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
    rw [hn]
    push_cast
    ring

/-- `X` divides the integer part of `X Y 2^s` for odd `X`, `Y`, so it is not larger. -/
theorem abs_odd_le_of_mul {X Y k : ℤ} {s j : ℤ} (hX : X % 2 = 1) (hY : Y % 2 = 1)
    (h : (X * Y : ℝ) * 2 ^ s = k * 2 ^ j) : |X| ≤ |k| := by
  have hXY : (X * Y) % 2 = 1 := by rw [Int.mul_emod, hX, hY]; rfl
  have hY1 : 1 ≤ |Y| := Int.one_le_abs (by omega)
  have key : ∃ n : ℕ, k = X * Y * 2 ^ n := by
    rcases le_total j s with hjs | hjs
    · refine ⟨(s - j).toNat, ?_⟩
      have h2 : (2 : ℝ) ^ s = 2 ^ (s - j).toNat * 2 ^ j := by
        rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; omega
      rw [h2, ← mul_assoc] at h
      have := mul_right_cancel₀ (by positivity : (2 : ℝ) ^ j ≠ 0) h
      exact_mod_cast this.symm
    · have h2 : (2 : ℝ) ^ j = 2 ^ (j - s).toNat * 2 ^ s := by
        rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; omega
      rw [h2, ← mul_assoc] at h
      have h3 := mul_right_cancel₀ (by positivity : (2 : ℝ) ^ s ≠ 0) h
      have h4 : X * Y = k * 2 ^ (j - s).toNat := by exact_mod_cast h3
      have h5 : (j - s).toNat = 0 := by
        by_contra hc
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hc
        rw [hn, pow_succ, ← mul_assoc] at h4
        rw [h4, Int.mul_emod_left] at hXY
        exact absurd hXY (by norm_num)
      exact ⟨0, by rw [h4, h5]; simp⟩
  obtain ⟨n, rfl⟩ := key
  rw [abs_mul, abs_mul]
  have h2 : (1 : ℤ) ≤ |2 ^ n| := by rw [abs_of_pos (by positivity)]; exact one_le_pow₀ (by norm_num)
  calc |X| = |X| * 1 * 1 := by ring
    _ ≤ |X| * |Y| * |2 ^ n| := by gcongr

/-- The precision used for the exact square root. -/
def rootPrec (a b : AzBigExpFloat) : ℕ := max 1 (max (a.precision?.getD 1) (b.precision?.getD 1))

theorem exists_int_of_prec {x : AzBigExpFloat} (hx : x.isFinite = true) {P : ℕ} (hP : x.precision?.getD 1 ≤ P) : ∃ k j : ℤ, |k| ≤ 2 ^ P ∧ fval x = k * 2 ^ j := by
  have hm : ((fval x : ℝ) : EReal) ∈ floatSet (x.precision?.getD 1) := by
    refine ⟨x, ?_, toVal_of_isFinite hx⟩
    cases x.precision? with
    | none => exact Or.inr rfl
    | some q => exact Or.inl rfl
  obtain ⟨k, j, hk, h⟩ := exists_int_mul_zpow_of_mem_floatSet hm
  exact ⟨k, j, hk.trans (pow_le_pow_right₀ (by norm_num) hP), h⟩

/-- If the principal square root of `a + bi` is in `ℚ(i)`, its parts are floats with the precision `rootPrec a b`. -/
theorem root_mem_floatSet {a b : AzBigExpFloat} (ha : a.isFinite = true) (hb : b.isFinite = true) {x y : ℚ}
    (h : ((⟨x, y⟩ : ℂ)) ^ 2 = ⟨fval a, fval b⟩) :
    (((x : ℝ) : ℝ) : EReal) ∈ floatSet (rootPrec a b) ∧ (((y : ℝ) : ℝ) : EReal) ∈ floatSet (rootPrec a b) := by
  set P := rootPrec a b with hPd
  have hP1 : 1 ≤ P := le_max_left _ _
  have : NeZero P := ⟨by omega⟩
  obtain ⟨ka, ja, hka, ea⟩ := exists_int_of_prec ha (P := P) ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨kb, jb, hkb, eb⟩ := exists_int_of_prec hb (P := P) ((le_max_right _ _).trans (le_max_right _ _))
  have h1 : (x : ℝ) * x - y * y = fval a := by
    have := congrArg Complex.re h; simpa [pow_two] using this
  have h2 : 2 * ((x : ℝ) * y) = fval b := by
    have := congrArg Complex.im h
    simp only [pow_two, Complex.mul_im] at this
    linarith
  have hmem0 : ((0 : ℝ) : EReal) ∈ floatSet P := by
    have := mem_floatSet_mul_zpow P 0 0 (by simp)
    simpa using this
  have hmem : ∀ {q : ℚ} {X i k : ℤ}, (q : ℝ) = X * 2 ^ i → |X| ≤ |k| → |k| ≤ 2 ^ P →
      ((q : ℝ) : EReal) ∈ floatSet P := fun {q X i k} e h h' => by
    rw [e]; exact mem_floatSet_mul_zpow P X i (h.trans h')
  -- the sum of the squares is dyadic too
  by_cases hx0 : x = 0
  · subst hx0
    refine ⟨by simpa using hmem0, ?_⟩
    by_cases hy0 : y = 0
    · subst hy0; simpa using hmem0
    have e : (y : ℝ) * y = (-ka : ℤ) * 2 ^ ja := by
      push_cast; rw [Rat.cast_zero] at h1; linarith
    obtain ⟨Y, i, hY, hq⟩ := rat_of_sq_dyadic ⟨_, _, e⟩ hy0
    refine hmem hq ?_ (by rwa [abs_neg] : |(-ka)| ≤ 2 ^ P)
    refine abs_odd_le_of_mul hY hY (s := i + i) (j := ja) ?_
    rw [← e, hq, zpow_add₀ two_ne_zero]; ring
  by_cases hy0 : y = 0
  · subst hy0
    refine ⟨?_, by simpa using hmem0⟩
    have e : (x : ℝ) * x = (ka : ℤ) * 2 ^ ja := by rw [Rat.cast_zero] at h1; linarith
    obtain ⟨X, i, hX, hq⟩ := rat_of_sq_dyadic ⟨_, _, e⟩ hx0
    refine hmem hq ?_ hka
    refine abs_odd_le_of_mul hX hX (s := i + i) (j := ja) ?_
    rw [← e, hq, zpow_add₀ two_ne_zero]; ring
  -- `s = x² + y²` is rational with the dyadic square `a² + b²`
  have dy : ∀ {r s : ℝ} {k j k' j' : ℤ}, r = k * 2 ^ j → s = k' * 2 ^ j' →
      ∃ m n : ℤ, r + s = m * 2 ^ n := fun {r s k j k' j'} hr hs => by
    refine ⟨k * 2 ^ (j - min j j').toNat + k' * 2 ^ (j' - min j j').toNat, min j j', ?_⟩
    have h3 : ∀ l, min j j' ≤ l → (2 : ℝ) ^ l = 2 ^ (l - min j j').toNat * 2 ^ min j j' := fun l hl => by
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; omega
    rw [hr, hs, h3 j (min_le_left _ _), h3 j' (min_le_right _ _)]
    push_cast; ring
  have hs0 : x * x + y * y ≠ 0 := by
    have := mul_self_pos.mpr hx0; have := mul_self_nonneg y; linarith
  obtain ⟨m, n, hmn⟩ := dy (r := fval a * fval a) (s := fval b * fval b) (k := ka * ka) (j := ja + ja)
    (k' := kb * kb) (j' := jb + jb) (by rw [ea, zpow_add₀ two_ne_zero]; push_cast; ring)
    (by rw [eb, zpow_add₀ two_ne_zero]; push_cast; ring)
  obtain ⟨S, i, -, hS⟩ := rat_of_sq_dyadic (q := x * x + y * y) ⟨m, n, by
    rw [← hmn, ← h1, ← h2]; push_cast; ring⟩ hs0
  push_cast at hS
  have hx2 : ∃ k j : ℤ, (x : ℝ) * x = k * 2 ^ j := by
    obtain ⟨m, n, hm⟩ := dy hS ea
    refine ⟨m, n - 1, ?_⟩
    rw [zpow_sub_one₀ two_ne_zero, ← mul_assoc, ← hm, ← h1]; ring
  have hy2 : ∃ k j : ℤ, (y : ℝ) * y = k * 2 ^ j := by
    obtain ⟨m, n, hm⟩ := dy hS (s := -fval a) (k' := -ka) (j' := ja) (by rw [ea]; push_cast; ring)
    refine ⟨m, n - 1, ?_⟩
    rw [zpow_sub_one₀ two_ne_zero, ← mul_assoc, ← hm, ← h1]; ring
  obtain ⟨X, i1, hX, hqx⟩ := rat_of_sq_dyadic hx2 hx0
  obtain ⟨Y, i2, hY, hqy⟩ := rat_of_sq_dyadic hy2 hy0
  have hXY : (X * Y : ℝ) * 2 ^ (i1 + i2 + 1) = kb * 2 ^ jb := by
    rw [← eb, ← h2, hqx, hqy, zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_one]; ring
  exact ⟨hmem hqx (abs_odd_le_of_mul hX hY hXY) hkb,
    hmem hqy (abs_odd_le_of_mul hY hX (by rw [mul_comm (Y : ℝ)]; exact hXY)) hkb⟩

/-! ### The roots -/

/-- The principal square root of `a + bi`, if its parts are floats. -/
def exactSqrt? (a b : AzBigExpFloat) : Option (AzBigExpFloat × AzBigExpFloat) :=
  let P := rootPrec a b
  let r := AzComplexBigExpFloat.sqrtPrecRound ⟨a, b⟩ P P .Floor .Floor
  if r.2.1 = .eq ∧ r.2.2 = .eq then some (r.1.re, r.1.im) else none

theorem exactSqrt?_some {a b x y : AzBigExpFloat} (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h : exactSqrt? a b = some (x, y)) : x.isFinite = true ∧ y.isFinite = true ∧
      cval x y = cval a b ^ ((2 : ℕ) : ℂ)⁻¹ := by
  have : NeZero (rootPrec a b) := ⟨by have := le_max_left 1 (max (a.precision?.getD 1) (b.precision?.getD 1)); unfold rootPrec; omega⟩
  have hz : (⟨a, b⟩ : AzComplexBigExpFloat).isFinite = true := (isFinite_iff _).mpr ⟨ha, hb⟩
  have e : toComplex ⟨a, b⟩ = cval a b := by unfold cval; apply Complex.ext <;> simp
  unfold exactSqrt? at h
  dsimp only at h
  rw [sqrtPrecRound_eq_roundC _ _ _ _ _ hz, roundC_eq, e] at h
  split_ifs at h with hc
  obtain ⟨h1, h2⟩ := hc
  rw [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have t1 := toVal_of_roundVal_eq h1
  have t2 := toVal_of_roundVal_eq h2
  refine ⟨isFinite_of_toVal_coe t1, isFinite_of_toVal_coe t2, ?_⟩
  unfold cval
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
    rw [mul_zero, zero_mul, sub_zero, add_zero]
    exact fval_of_toVal_coe t1
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.ofReal_re, Complex.I_im]
    rw [mul_one, zero_mul, zero_add, add_zero]
    exact fval_of_toVal_coe t2

theorem exactSqrt?_none {a b : AzBigExpFloat} (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h : exactSqrt? a b = none) : cval a b ^ ((2 : ℕ) : ℂ)⁻¹ ∉ gaussField := by
  have : NeZero (rootPrec a b) := ⟨by have := le_max_left 1 (max (a.precision?.getD 1) (b.precision?.getD 1)); unfold rootPrec; omega⟩
  have hz : (⟨a, b⟩ : AzComplexBigExpFloat).isFinite = true := (isFinite_iff _).mpr ⟨ha, hb⟩
  have e : toComplex ⟨a, b⟩ = cval a b := by unfold cval; apply Complex.ext <;> simp
  rintro ⟨x, y, hxy⟩
  have hsq : ((⟨x, y⟩ : ℂ)) ^ 2 = ⟨fval a, fval b⟩ := by
    rw [← hxy, Complex.cpow_nat_inv_pow _ two_ne_zero]
    unfold cval; apply Complex.ext <;> simp
  obtain ⟨m1, m2⟩ := root_mem_floatSet ha hb hsq
  unfold exactSqrt? at h
  dsimp only at h
  rw [sqrtPrecRound_eq_roundC _ _ _ _ _ hz, roundC_eq, e, hxy] at h
  rw [ite_eq_left ⟨(roundVal_of_mem _ .Floor _ m1).2, (roundVal_of_mem _ .Floor _ m2).2⟩] at h
  exact absurd h (by simp)

/-- The principal `2^k`-th root of `a + bi`, if its parts and those of the square roots before it are floats. -/
def exactRoot? : ℕ → AzBigExpFloat → AzBigExpFloat → Option (AzBigExpFloat × AzBigExpFloat)
  | 0, a, b => some (a, b)
  | k + 1, a, b =>
    match exactSqrt? a b with
    | some r => exactRoot? k r.1 r.2
    | none => none

/-- `(z^(1/2))^(1/n) = z^(1/(2n))` for principal roots. -/
theorem cpow_inv_two_cpow_inv (z : ℂ) (n : ℕ) :
    (z ^ ((2 : ℕ) : ℂ)⁻¹) ^ ((n : ℕ) : ℂ)⁻¹ = z ^ ((2 * n : ℕ) : ℂ)⁻¹ := by
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := Complex.arg_le_pi z
  have hp := Real.pi_pos
  have him : (Complex.log z * ((2 : ℕ) : ℂ)⁻¹).im = Complex.arg z / 2 := by
    have : ((2 : ℕ) : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) := by push_cast; norm_num
    rw [this, Complex.im_mul_ofReal, Complex.log_im]; ring
  rw [← Complex.cpow_mul _ (by rw [him]; linarith) (by rw [him]; linarith)]
  congr 1
  push_cast
  rw [mul_inv]

theorem exactRoot?_some (k : ℕ) : ∀ {a b x y : AzBigExpFloat}, a.isFinite = true → b.isFinite = true →
    exactRoot? k a b = some (x, y) → x.isFinite = true ∧ y.isFinite = true ∧
      cval x y = cval a b ^ ((2 ^ k : ℕ) : ℂ)⁻¹ := by
  induction k with
  | zero =>
    intro a b x y ha hb h
    rw [exactRoot?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨ha, hb, by simp⟩
  | succ k ih =>
    intro a b x y ha hb h
    unfold exactRoot? at h
    split at h
    · next r hr =>
      obtain ⟨h1, h2, h3⟩ := exactSqrt?_some (x := r.1) (y := r.2) ha hb hr
      obtain ⟨h4, h5, h6⟩ := ih h1 h2 h
      refine ⟨h4, h5, ?_⟩
      rw [h6, h3, cpow_inv_two_cpow_inv, pow_succ']
    · simp at h

theorem exactRoot?_none (k : ℕ) : ∀ {a b : AzBigExpFloat}, a.isFinite = true → b.isFinite = true →
    exactRoot? k a b = none → cval a b ^ ((2 ^ k : ℕ) : ℂ)⁻¹ ∉ gaussField := by
  induction k with
  | zero => intro a b _ _ h; simp [exactRoot?] at h
  | succ k ih =>
    intro a b ha hb h
    unfold exactRoot? at h
    split at h
    · next r hr =>
      obtain ⟨h1, h2, h3⟩ := exactSqrt?_some (x := r.1) (y := r.2) ha hb hr
      have := ih h1 h2 h
      rwa [h3, cpow_inv_two_cpow_inv, ← pow_succ'] at this
    · next hr =>
      intro hm
      refine exactSqrt?_none ha hb hr ?_
      have e : cval a b ^ ((2 : ℕ) : ℂ)⁻¹ = (cval a b ^ ((2 ^ (k + 1) : ℕ) : ℂ)⁻¹) ^ 2 ^ k := by
        rw [pow_succ', ← cpow_inv_two_cpow_inv, Complex.cpow_nat_inv_pow _ (by positivity)]
      rw [e]
      exact gaussField.pow_mem hm _

end Azurite.AzBigExpFloat
