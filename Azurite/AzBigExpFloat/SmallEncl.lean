/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.ExpPolar

@[expose] public section

/-!
# Enclosures of `e^x − 1`, `cos y − 1` and `sin y` that are accurate for tiny arguments

The enclosures of `ExpPolar.lean` have small absolute errors.  For an argument like `2^(−10^22)` a small
error relative to the value is needed.  So up to a working precision that depends on its exponent the function is
enclosed by the first term of its series and a bound for the rest:

* `|e^x − 1 − x| ≤ x²`, `|sin y − y| ≤ |y|³` and `|cos y − 1 + y²/2| ≤ y⁴` for arguments up to `1`.

`mulEncl` is the product of two enclosures of any signs.
-/

namespace Azurite.AzBigExpFloat

open Filter Topology

/-! ### Products -/

theorem ECv.negEncl {A : ℕ → Encl} {x : ℝ} (hA : ECv A x) : ECv (fun w => (-(A w).2, -(A w).1)) (-x) := by
  obtain ⟨ε, hε, h⟩ := hA
  refine ⟨ε, hε, fun w hw => ?_⟩
  obtain ⟨lo, hi, hlo, hhi, h1, h2, h3⟩ := h w hw
  exact ⟨-hi, -lo, toVal_neg_of_coe hhi, toVal_neg_of_coe hlo, by linarith, by linarith, by linarith⟩

theorem ECv.nonneg_width {A : ℕ → Encl} {x : ℝ} {ε : ℕ → ℝ} (h : ∀ w, 64 ≤ w → IsEnclW (A w) x (ε w))
    {w : ℕ} (hw : 64 ≤ w) : 0 ≤ ε w := by
  obtain ⟨lo, hi, -, -, h1, h2, h3⟩ := h w hw
  linarith

theorem ECv.halfEncl {A : ℕ → Encl} {x : ℝ} (hA : ECv A x) : ECv (fun w => Encl.half (A w)) (x / 2) := by
  obtain ⟨ε, hε, h⟩ := hA
  refine ⟨fun w => ε w / 2, by simpa using hε.div_const 2, fun w hw => ?_⟩
  obtain ⟨lo, hi, hlo, hhi, h1, h2, h3⟩ := h w hw
  have hs : ∀ {y : AzBigExpFloat} {r : ℝ}, y.toVal = some (r : EReal) →
      (y <<< AzInt.ofInt (-1)).toVal = some ((r / 2 : ℝ) : EReal) := fun {y r} hy => by
    rw [toVal_shiftLeft_of_toVal hy, AzInt.toInt_ofInt, zpow_neg_one, ← div_eq_mul_inv]
  exact ⟨lo / 2, hi / 2, hs hlo, hs hhi, by linarith, by linarith, by linarith⟩

/-- A sequence that agrees with one of several convergent enclosures at every `w`. -/
theorem ECv.ite {A B : ℕ → Encl} {x : ℝ} (hA : ECv A x) (hB : ECv B x) (c : ℕ → Prop) [DecidablePred c] :
    ECv (fun w => if c w then A w else B w) x := by
  obtain ⟨δ, hδ, h1⟩ := hA
  obtain ⟨ε, hε, h2⟩ := hB
  refine ⟨fun w => |δ w| + |ε w|, by simpa using hδ.abs.add hε.abs, fun w hw => ?_⟩
  have mono : ∀ {a : Encl} {r s : ℝ}, r ≤ s → IsEnclW a x r → IsEnclW a x s :=
    fun hrs ⟨lo, hi, hlo, hhi, h3, h4, h5⟩ => ⟨lo, hi, hlo, hhi, h3, h4, h5.trans hrs⟩
  beta_reduce
  split_ifs
  · exact mono (by linarith [le_abs_self (δ w), abs_nonneg (ε w)]) (h1 w hw)
  · exact mono (by linarith [le_abs_self (ε w), abs_nonneg (δ w)]) (h2 w hw)

/-- The product of enclosures of `x` and `y` for `x` of known sign (`neg`: `x ≤ 0`). -/
def mulEncl (neg : Bool) (A B : ℕ → Encl) (w : ℕ) : Encl :=
  if neg then
    let t := prodEncl (fun w => (-(A w).2, -(A w).1)) B w
    (-t.2, -t.1)
  else prodEncl A B w

theorem ECv.mul {A B : ℕ → Encl} {x y : ℝ} (hA : ECv A x) (hB : ECv B y) (neg : Bool)
    (hs : if neg then x ≤ 0 else 0 ≤ x) : ECv (mulEncl neg A B) (x * y) := by
  cases neg with
  | false => exact hA.prod hs hB
  | true =>
    have h := (hA.negEncl.prod (by simp only [↓reduceIte] at hs; linarith) hB).negEncl
    rwa [neg_mul, neg_neg] at h

/-! ### Values close to an enclosed one -/

/-- `[lo − δ, hi + δ]`, rounded outwards. -/
def padEncl (A : Encl) (δ : AzBigExpFloat) (w : ℕ) : Encl :=
  ((subPrecRound A.1 δ w .Floor).1, (addPrecRound A.2 δ w .Ceiling).1)

/-- An exponent `e` with `|x| < 2^e` for all numbers in the enclosure. -/
def endExp (A : Encl) : AzInt :=
  if A.1.isZero then expOf A.2 else if A.2.isZero then expOf A.1 else max (expOf A.1) (expOf A.2)

/-- Is the enclosed number exactly `0`? -/
def isZeroEncl (A : Encl) : Bool := A.1.isZero && A.2.isZero

theorem abs_lt_endExp {A : Encl} {x δ : ℝ} (h : IsEnclW A x δ) : |x| < (2 : ℝ) ^ (endExp A).toInt := by
  obtain ⟨lo, hi, hlo, hhi, h1, h2, -⟩ := h
  have b1 := abs_fval_lt_expOf (isFinite_of_toVal_coe hlo)
  have b2 := abs_fval_lt_expOf (isFinite_of_toVal_coe hhi)
  rw [fval_of_toVal_coe hlo] at b1
  rw [fval_of_toVal_coe hhi] at b2
  have hm : ∀ {k : AzInt}, k ≤ endExp A → (2 : ℝ) ^ k.toInt ≤ (2 : ℝ) ^ (endExp A).toInt := fun hk =>
    zpow_le_zpow_right₀ (by norm_num) (azInt_toInt_mono hk)
  have hz : ∀ {y : AzBigExpFloat} {r : ℝ}, y.toVal = some (r : EReal) → y.isZero = true → r = 0 :=
    fun {y r} hy h => by
      cases y <;> simp [isZero] at h
      rw [toVal_zero, Option.some.injEq, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at hy
      exact hy.symm
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (endExp A).toInt := by positivity
  have c1 : |lo| < (2 : ℝ) ^ (endExp A).toInt := by
    by_cases h : A.1.isZero = true
    · rw [hz hlo h, abs_zero]; exact hpos
    · refine b1.trans_le (hm ?_)
      unfold endExp
      rw [ite_eq_right h]
      split_ifs
      exacts [le_rfl, le_max_left _ _]
  have c2 : |hi| < (2 : ℝ) ^ (endExp A).toInt := by
    by_cases h : A.2.isZero = true
    · rw [hz hhi h, abs_zero]; exact hpos
    · refine b2.trans_le (hm ?_)
      unfold endExp
      split_ifs
      exacts [le_rfl, le_max_right _ _]
  rw [abs_lt] at c1 c2 ⊢
  exact ⟨by linarith [c1.1], by linarith [c2.2]⟩

/-- Is `w ≤ −c e`?  Then `2^(k e)` is a small error. -/
def tinyAt (c : ℕ) (e : AzInt) (w : ℕ) : Bool := decide (w ≤ c * tinyExtra e)

theorem tinyExtra_toInt {e : AzInt} (h : 0 < tinyExtra e) : e.toInt = -(tinyExtra e : ℤ) := by
  unfold tinyExtra at h ⊢
  unfold AzInt.toInt
  split_ifs at h ⊢
  · omega
  · omega

/-- `f` is within `2^(k e)` of `a` whenever `|x| < 2^e ≤ 1`: enclose it by `a` and that bound while `w ≤ −c e`, and
by `F` otherwise.  For `x = 0` it is `a`. -/
def nearEncl (c k : ℕ) (X A F : ℕ → Encl) (w : ℕ) : Encl :=
  let e := endExp (X w)
  if isZeroEncl (X w) then A w
  else if tinyAt c e w then padEncl (A w) (powerOf2 (AzInt.ofInt k * e)) w else F w

theorem nearEncl_eCv {c k : ℕ} (hc1 : 1 ≤ c) (hck : c ≤ k) {X A F : ℕ → Encl} {x a f : ℝ} (hX : ECv X x) (hA : ECv A a)
    (hF : ECv F f) (hf : ∀ r : ℝ, |x| < r → r ≤ 1 → |f - a| ≤ r ^ k) : ECv (nearEncl c k X A F) f := by
  obtain ⟨ξ, -, h0⟩ := hX
  obtain ⟨δ, hδ, h1⟩ := hA
  obtain ⟨ε, hε, h2⟩ := hF
  set u : ℕ → ℝ := fun w => (1 / 2 : ℝ) ^ w with hu
  have hut : Tendsto u atTop (𝓝 0) := tendsto_half_pow
  refine ⟨fun w => (|δ w| + 2 * u w + 4 * (|a| + |δ w| + 1) * u w) + |ε w|, ?_, fun w hw => ?_⟩
  · have := ((hδ.abs.add (hut.const_mul 2)).add
      ((((hδ.abs.const_add |a|).add_const 1).const_mul 4).mul hut)).add hε.abs
    simpa using this
  have hu0 : 0 < u w := by positivity
  unfold nearEncl
  dsimp only
  split_ifs with hx0 ht
  · -- `x = 0`, so `f` is within `r^k` of `a` for all `r > 0`
    obtain ⟨l, h, hl, hh, h3, h4, -⟩ := h0 w hw
    unfold isZeroEncl at hx0
    rw [Bool.and_eq_true] at hx0
    have hz : ∀ {y : AzBigExpFloat} {r : ℝ}, y.toVal = some (r : EReal) → y.isZero = true → r = 0 :=
      fun {y r} hy h => by
        cases y <;> simp [isZero] at h
        rw [toVal_zero, Option.some.injEq, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at hy
        exact hy.symm
    rw [hz hl hx0.1] at h3
    rw [hz hh hx0.2] at h4
    have hx : x = 0 := le_antisymm h4 h3
    have hfa : f = a := by
      have h5 : |f - a| ≤ 0 := le_of_forall_pos_le_add fun η hη => by
        have hr0 : 0 < min η 1 := lt_min hη one_pos
        have h6 := hf (min η 1) (by rw [hx, abs_zero]; exact hr0) (min_le_right _ _)
        have h7 := pow_le_of_le_one hr0.le (min_le_right η 1) (n := k) (by omega)
        linarith [min_le_left η 1]
      linarith [abs_eq_zero.mp (le_antisymm h5 (abs_nonneg _))]
    obtain ⟨lo, hi, hlo, hhi, h5, h6, h7⟩ := h1 w hw
    refine ⟨lo, hi, hlo, hhi, by linarith, by linarith, h7.trans ?_⟩
    have := le_abs_self (δ w)
    have := abs_nonneg (ε w)
    have : 0 ≤ 4 * (|a| + |δ w| + 1) * u w := by positivity
    linarith
  · have : NeZero w := ⟨by omega⟩
    have ht' : w ≤ c * tinyExtra (endExp (X w)) := of_decide_eq_true ht
    set e := endExp (X w)
    have hc0 : 0 < tinyExtra e := Nat.pos_of_ne_zero fun h => by rw [h] at ht'; omega
    have he := tinyExtra_toInt hc0
    have hx := abs_lt_endExp (h0 w hw)
    have hr1 : (2 : ℝ) ^ e.toInt ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have hd := hf _ hx hr1
    have hpow : (2 : ℝ) ^ (AzInt.ofInt k * e).toInt = ((2 : ℝ) ^ e.toInt) ^ k := by
      rw [AzInt.toInt_mul, AzInt.toInt_ofInt, mul_comm, zpow_mul, zpow_natCast]
    have hru : ((2 : ℝ) ^ e.toInt) ^ k ≤ u w := by
      rw [he, zpow_neg, zpow_natCast, ← inv_pow, ← pow_mul, hu, one_div]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (ht'.trans ((Nat.mul_le_mul_right _ hck).trans_eq (Nat.mul_comm _ _)))
    set r := ((2 : ℝ) ^ e.toInt) ^ k
    have hr0 : 0 ≤ r := by positivity
    have hP : (powerOf2 (AzInt.ofInt k * e)).toVal = some (r : EReal) := by rw [toVal_powerOf2, hpow]
    obtain ⟨lo, hi, hlo, hhi, h3, h4, h5⟩ := h1 w hw
    obtain ⟨l, hl, hl1, hl2⟩ := subFloor_abs hlo hP w
    obtain ⟨v, hv, hv1, hv2⟩ := addCeiling_abs hhi hP w
    have hu1 : u w ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hδ0 : 0 ≤ δ w := by linarith
    rw [abs_of_nonneg hδ0]
    have b1 : |lo - r| ≤ |a| + δ w + 1 := by
      rw [abs_le]; constructor <;> linarith [neg_abs_le a, le_abs_self a]
    have b2 : |hi + r| ≤ |a| + δ w + 1 := by
      rw [abs_le]; constructor <;> linarith [neg_abs_le a, le_abs_self a]
    have b1' := mul_le_mul_of_nonneg_right b1 hu0.le
    have b2' := mul_le_mul_of_nonneg_right b2 hu0.le
    obtain ⟨d1, d2⟩ := abs_le.mp hd
    refine ⟨l, v, hl, hv, by linarith, by linarith, ?_⟩
    have := abs_nonneg (ε w)
    simp only [hu] at *
    nlinarith
  · obtain ⟨lo, hi, hlo, hhi, h3, h4, h5⟩ := h2 w hw
    refine ⟨lo, hi, hlo, hhi, h3, h4, h5.trans ?_⟩
    have := le_abs_self (ε w)
    have := abs_nonneg (δ w)
    have := abs_nonneg a
    have : 0 ≤ 4 * (|a| + |δ w| + 1) * u w := by positivity
    linarith

/-! ### The functions -/

theorem ECv.absEncl {A : ℕ → Encl} {x : ℝ} (hA : ECv A x) : ECv (fun w => enclAbs (A w)) |x| := by
  obtain ⟨ε, hε, h⟩ := hA
  refine ⟨ε, hε, fun w hw => ?_⟩
  obtain ⟨lo, hi, hlo, hhi, -, h1, h2, h3⟩ := enclAbs_spec (h w hw)
  exact ⟨lo, hi, hlo, hhi, h1, h2, h3⟩

/-- `x − 1` for an enclosure of `x`. -/
def subOneEncl (A : ℕ → Encl) : ℕ → Encl := linEncl one (-one) one A (fun _ => (one, one))

theorem ECv.subOne {A : ℕ → Encl} {x : ℝ} (hA : ECv A x) : ECv (subOneEncl A) (x - 1) := by
  have h := ECv.lin toVal_one' (toVal_neg_of_coe toVal_one') toVal_one' one_pos hA (ECv.exact toVal_one')
  rwa [div_one, one_mul, mul_one, ← sub_eq_add_neg] at h

/-- `e^x − 1`, accurate for a tiny `x`. -/
def expM1EnclOf (A : ℕ → Encl) : ℕ → Encl := nearEncl 1 2 A A (subOneEncl (expEnclOf A))

theorem ECv.expM1 {A : ℕ → Encl} {x : ℝ} (hA : ECv A x) : ECv (expM1EnclOf A) (Real.exp x - 1) := by
  refine nearEncl_eCv (by norm_num) (by norm_num) hA hA hA.exp.subOne fun r hr hr1 => ?_
  refine (Real.abs_exp_sub_one_sub_id_le (hr.le.trans hr1)).trans ?_
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg x) hr.le 2

/-- `sin y`, accurate for a tiny `y`. -/
def sinEnclOf (A : ℕ → Encl) : ℕ → Encl := nearEncl 2 3 A A (trigEnclOf true A)

theorem ECv.sin {A : ℕ → Encl} {y : ℝ} (hA : ECv A y) : ECv (sinEnclOf A) (Real.sin y) := by
  refine nearEncl_eCv (by norm_num) (by norm_num) hA hA (hA.trig true) fun r hr hr1 => ?_
  have hy := hr.le.trans hr1
  have h := Real.sin_bound hy
  have h0 := abs_nonneg y
  have h3 : |y| ^ 5 ≤ |y| ^ 3 := pow_le_pow_of_le_one h0 hy (by norm_num)
  have h4 : |y| ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ h0 hr.le 3
  have h5 : |y ^ 3 / 6| = |y| ^ 3 / 6 := by rw [abs_div, abs_pow]; norm_num
  have h6 : 0 ≤ |y| ^ 3 := by positivity
  calc |Real.sin y - y| = |(Real.sin y - (y - y ^ 3 / 6)) - y ^ 3 / 6| := by ring_nf
    _ ≤ |Real.sin y - (y - y ^ 3 / 6)| + |y ^ 3 / 6| := abs_sub _ _
    _ ≤ r ^ 3 := by rw [h5]; linarith

/-- `cos y − 1`, accurate for a tiny `y`. -/
def cosM1EnclOf (A : ℕ → Encl) : ℕ → Encl :=
  let B := fun w => enclAbs (A w)
  let H := fun w => Encl.half (prodEncl B B w)
  nearEncl 2 4 A (fun w => (-(H w).2, -(H w).1)) (subOneEncl (trigEnclOf false A))

theorem ECv.cosM1 {A : ℕ → Encl} {y : ℝ} (hA : ECv A y) : ECv (cosM1EnclOf A) (Real.cos y - 1) := by
  have hH := (hA.absEncl.prod (abs_nonneg y) hA.absEncl).halfEncl.negEncl
  refine nearEncl_eCv (by norm_num) (by norm_num) hA hH (hA.trig false).subOne fun r hr hr1 => ?_
  have hy := hr.le.trans hr1
  have h := Real.cos_bound hy
  have h0 := abs_nonneg y
  have h4 : |y| ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ h0 hr.le 4
  have h6 : 0 ≤ |y| ^ 4 := by positivity
  rw [abs_mul_abs_self]
  calc |Real.cos y - 1 - -(y * y / 2)| = |Real.cos y - (1 - y ^ 2 / 2)| := by ring_nf
    _ ≤ r ^ 4 := by linarith

end Azurite.AzBigExpFloat
