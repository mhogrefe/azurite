/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.SinCosParts
public import Azurite.AzBigExpFloat.Equiv.TanhBracket
public import Azurite.Theory.Transcendental.Tanh

@[expose] public section

/-!
# The parts of `tanh z`

For `z = a + ib` with finite `a ≠ 0` and `b ≠ 0`, and `D = sinh² a + cos² b`, the parts of `tanh z` are

  `sinh a cosh a / D = sinh 2a / 2D`,  `sin b cos b / D = sin 2b / 2D`.

`tanhPartRound im a b` is the real part, or the imaginary part for `im`, correctly rounded (`tanhPartRound_eq`).  Both are
irrational (`irrational_tanhPart_fval`, from the Lindemann–Weierstrass theorem), so the certified loop ends.

* `tanhEncl`: the quotient of enclosures (`divEncl`).  `D` is a sum of squares, so nothing cancels, also next to a pole; the
  lower end of the enclosure of `2D` is at least `2a² > 0`.
* `tanhSmallEncl`: for small `a` and `b` a part is extremely close to `a` or `b`.  The difference is an exact quotient too, with
  `sinh 2a − 2a` or `sin 2b − 2b` in the numerator (`sinhSubEncl`, `sinSubEncl`), accurate for tiny arguments.
* `tanhLargeEncl`: for large `|a|` the real part is close to `±1`, with the difference `∓(e^(∓2a) + cos 2b) / 2D`.
* `tanhFar?`: for a huge `|a|` only the sign of `e^(−2|a|) + cos 2b` is needed, and no exponential is computed.
-/

namespace Azurite.AzBigExpFloat

open Filter Topology

/-- The quotient of an enclosure by an enclosure of a positive number. -/
def divEncl (A B : ℕ → Encl) (w : ℕ) : Encl :=
  ((divPrecRound (A w).1 (if (A w).1.isNegative then (B w).1 else (B w).2) w .Floor).1,
    (divPrecRound (A w).2 (if (A w).2.isNegative then (B w).2 else (B w).1) w .Ceiling).1)

theorem div_err {x y n d β δ ε : ℝ} (hβ : 0 < β) (hy : β ≤ y) (hd : β ≤ d) (hn : |n - x| ≤ δ) (hdy : |d - y| ≤ ε) :
    |n / d - x / y| ≤ δ / β + |x| * ε / β ^ 2 := by
  have hy0 : 0 < y := lt_of_lt_of_le hβ hy
  have hd0 : 0 < d := lt_of_lt_of_le hβ hd
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hn
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hdy
  have e : n / d - x / y = (n - x) / d + x * (y - d) / (d * y) := by field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hd0]
    exact div_le_div₀ hδ0 hn hβ hd
  · rw [abs_div, abs_mul, abs_of_pos (mul_pos hd0 hy0), abs_sub_comm]
    have h1 : β ^ 2 ≤ d * y := by rw [sq]; exact mul_le_mul hd hy hβ.le hd0.le
    exact div_le_div₀ (mul_nonneg (abs_nonneg _) hε0) (mul_le_mul_of_nonneg_left hdy (abs_nonneg _)) (by positivity) h1

theorem ECv.div {A B : ℕ → Encl} {x y β : ℝ} (hA : ECv A x) (hB : ECv B y) (hβ : 0 < β)
    (hB0 : ∀ w, 64 ≤ w → ∃ l : ℝ, (B w).1.toVal = some (l : EReal) ∧ β ≤ l) : ECv (divEncl A B) (x / y) := by
  obtain ⟨δ, hδ, hA'⟩ := hA
  obtain ⟨ε, hε, hB'⟩ := hB
  refine ⟨fun w => 2 * (δ w / β + |x| * ε w / β ^ 2) + 4 * ((|x| + δ w) / β) * (1 / 2 : ℝ) ^ w, ?_, fun w hw => ?_⟩
  · have h1 := ((hδ.div_const β).add ((hε.const_mul |x|).div_const (β ^ 2))).const_mul 2
    have h2 := (((hδ.const_add |x|).div_const β).const_mul 4).mul tendsto_half_pow
    have := h1.add h2
    simp only [mul_zero, zero_div, add_zero] at this
    refine this.congr fun w => ?_
    ring
  · have : NeZero w := ⟨by omega⟩
    obtain ⟨nl, nh, hnl, hnh, n1, n2, n3⟩ := hA' w hw
    obtain ⟨dl, dh, hdl, hdh, d1, d2, d3⟩ := hB' w hw
    obtain ⟨l, hl, hlβ⟩ := hB0 w hw
    have hll : l = dl := by
      rw [hdl, Option.some.injEq, EReal.coe_eq_coe_iff] at hl; exact hl.symm
    rw [hll] at hlβ
    have hyβ : β ≤ y := hlβ.trans d1
    have hhβ : β ≤ dh := hyβ.trans d2
    have hy0 : 0 < y := lt_of_lt_of_le hβ hyβ
    have hδ0 : 0 ≤ δ w := by linarith
    -- the two divisors
    set dA := if (A w).1.isNegative then (B w).1 else (B w).2 with hdA
    set dB := if (A w).2.isNegative then (B w).2 else (B w).1 with hdB
    obtain ⟨va, hva, ha1, ha2, ha3⟩ : ∃ va : ℝ, dA.toVal = some (va : EReal) ∧ β ≤ va ∧ |va - y| ≤ ε w ∧ nl / va ≤ x / y := by
      have hs := toVal_sign_of_isNegative hnl
      rw [hdA]
      split_ifs with hneg
      · refine ⟨dl, hdl, hlβ, by rw [abs_le]; constructor <;> linarith, ?_⟩
        have hn0 := hs.1 hneg
        calc nl / dl ≤ nl / y := by
              rw [div_le_div_iff₀ (lt_of_lt_of_le hβ hlβ) hy0]
              nlinarith
          _ ≤ x / y := div_le_div_of_nonneg_right n1 hy0.le
      · refine ⟨dh, hdh, hhβ, by rw [abs_le]; constructor <;> linarith, ?_⟩
        have hn0 := hs.2 (by simpa using hneg)
        calc nl / dh ≤ nl / y := div_le_div_of_nonneg_left hn0 hy0 d2
          _ ≤ x / y := div_le_div_of_nonneg_right n1 hy0.le
    obtain ⟨vb, hvb, hb1, hb2, hb3⟩ : ∃ vb : ℝ, dB.toVal = some (vb : EReal) ∧ β ≤ vb ∧ |vb - y| ≤ ε w ∧ x / y ≤ nh / vb := by
      have hs := toVal_sign_of_isNegative hnh
      rw [hdB]
      split_ifs with hneg
      · refine ⟨dh, hdh, hhβ, by rw [abs_le]; constructor <;> linarith, ?_⟩
        have hn0 := hs.1 hneg
        calc x / y ≤ nh / y := div_le_div_of_nonneg_right n2 hy0.le
          _ ≤ nh / dh := by
              rw [div_le_div_iff₀ hy0 (lt_of_lt_of_le hβ hhβ)]
              nlinarith
      · refine ⟨dl, hdl, hlβ, by rw [abs_le]; constructor <;> linarith, ?_⟩
        have hn0 := hs.2 (by simpa using hneg)
        calc x / y ≤ nh / y := div_le_div_of_nonneg_right n2 hy0.le
          _ ≤ nh / dl := div_le_div_of_nonneg_left hn0 (lt_of_lt_of_le hβ hlβ) d1
    obtain ⟨r1, hr1, r1a, r1b⟩ := divFloor_abs hnl hva (lt_of_lt_of_le hβ ha1).ne' w
    obtain ⟨r2, hr2, r2a, r2b⟩ := divCeiling_abs hnh hvb (lt_of_lt_of_le hβ hb1).ne' w
    have e1 := div_err hβ hyβ ha1 (show |nl - x| ≤ δ w by rw [abs_le]; constructor <;> linarith) ha2
    have e2 := div_err hβ hyβ hb1 (show |nh - x| ≤ δ w by rw [abs_le]; constructor <;> linarith) hb2
    have q1 : |nl / va| ≤ (|x| + δ w) / β := by
      rw [abs_div, abs_of_pos (lt_of_lt_of_le hβ ha1)]
      refine div_le_div₀ (by positivity) ?_ hβ ha1
      have := abs_sub_abs_le_abs_sub nl x
      have : |nl - x| ≤ δ w := by rw [abs_le]; constructor <;> linarith
      linarith
    have q2 : |nh / vb| ≤ (|x| + δ w) / β := by
      rw [abs_div, abs_of_pos (lt_of_lt_of_le hβ hb1)]
      refine div_le_div₀ (by positivity) ?_ hβ hb1
      have := abs_sub_abs_le_abs_sub nh x
      have : |nh - x| ≤ δ w := by rw [abs_le]; constructor <;> linarith
      linarith
    have hu : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ w := by positivity
    refine ⟨r1, r2, hr1, hr2, r1a.trans ha3, hb3.trans r2a, ?_⟩
    have f1 := (abs_le.mp e1).1
    have f2 := (abs_le.mp e2).2
    have g1 := mul_le_mul_of_nonneg_right q1 hu
    have g2 := mul_le_mul_of_nonneg_right q2 hu
    nlinarith

/-! ### Small arguments -/

variable {x : AzBigExpFloat}

/-- The enclosures of `x³/6` for an exact `x`. -/
def cubeSixthEncl (x : AzBigExpFloat) : ℕ → Encl :=
  linEncl (exactMul x (exactMul x x)) zero (ofAzNat (AzNat.ofNat 6)) (fun _ => (one, one)) (fun _ => (zero, zero))

theorem cubeSixthEncl_eCv (hx : x.isFinite = true) : ECv (cubeSixthEncl x) (fval x ^ 3 / 6) := by
  have hxv := toVal_of_isFinite hx
  have h3 := toVal_exactMul_coe hxv (toVal_exactMul_coe hxv hxv)
  have hz : zero.toVal = some ((0 : ℝ) : EReal) := by rw [toVal_zero, EReal.coe_zero]
  have h := ECv.lin h3 hz (toVal_ofAzNat_ofNat 6) (by norm_num) (ECv.exact toVal_one') (ECv.exact hz)
  unfold cubeSixthEncl
  convert h using 1
  push_cast
  ring

/-- `sin x − x`, accurate for a tiny `x`. -/
def sinSubEncl (x : AzBigExpFloat) : ℕ → Encl :=
  nearEncl 2 5 (fun _ => (x, x)) (fun w => (-(cubeSixthEncl x w).2, -(cubeSixthEncl x w).1))
    (linEncl one (-one) one (sinEncl x) (fun _ => (x, x)))

theorem sinSubEncl_eCv (hx : x.isNormal = true) : ECv (sinSubEncl x) (Real.sin (fval x) - fval x) := by
  have hxf := ((isNormal_iff_isFinite_ne_zero x).mp hx).1
  have hxv := toVal_of_isFinite hxf
  have hF := ECv.lin toVal_one' (toVal_neg_of_coe toVal_one') toVal_one' one_pos (sinEncl_eCv hx) (ECv.exact hxv)
  rw [div_one, one_mul, neg_one_mul, ← sub_eq_add_neg] at hF
  refine nearEncl_eCv (by norm_num) (by norm_num) (ECv.exact hxv) (cubeSixthEncl_eCv hxf).negEncl hF fun r hr hr1 => ?_
  have hy := hr.le.trans hr1
  have h := Real.sin_bound hy
  have h5 : |fval x| ^ 5 ≤ r ^ 5 := pow_le_pow_left₀ (abs_nonneg _) hr.le 5
  have h6 : 0 ≤ |fval x| ^ 5 := by positivity
  calc |Real.sin (fval x) - fval x - -(fval x ^ 3 / 6)| = |Real.sin (fval x) - (fval x - fval x ^ 3 / 6)| := by ring_nf
    _ ≤ r ^ 5 := by linarith

theorem abs_sinh_sub_le {y : ℝ} (hy : |y| ≤ 1) : |Real.sinh y - y - y ^ 3 / 6| ≤ |y| ^ 5 / 100 := by
  have h1 := Real.exp_bound hy (n := 5) (by norm_num)
  have h2 := Real.exp_bound (x := -y) (by rwa [abs_neg]) (n := 5) (by norm_num)
  rw [abs_neg] at h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1 h2
  norm_num at h1 h2
  have e : Real.sinh y - y - y ^ 3 / 6
      = ((Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24))
        - (Real.exp (-y) - (1 + -y + y ^ 2 / 2 + (-y) ^ 3 / 6 + y ^ 4 / 24))) / 2 := by
    rw [Real.sinh_eq]; ring
  rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h3 := abs_sub (Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24))
    (Real.exp (-y) - (1 + -y + y ^ 2 / 2 + (-y) ^ 3 / 6 + y ^ 4 / 24))
  linarith

/-- `sinh x − x`, accurate for a tiny `x`. -/
def sinhSubEncl (x : AzBigExpFloat) : ℕ → Encl :=
  nearEncl 2 5 (fun _ => (x, x)) (cubeSixthEncl x) (linEncl one (-one) one (hypEncl true x) (fun _ => (x, x)))

theorem sinhSubEncl_eCv (hx : x.isFinite = true) : ECv (sinhSubEncl x) (Real.sinh (fval x) - fval x) := by
  have hxv := toVal_of_isFinite hx
  have hF := ECv.lin toVal_one' (toVal_neg_of_coe toVal_one') toVal_one' one_pos (hypEncl_eCv true hx) (ECv.exact hxv)
  simp only [↓reduceIte] at hF
  rw [div_one, one_mul, neg_one_mul, ← sub_eq_add_neg] at hF
  refine nearEncl_eCv (by norm_num) (by norm_num) (ECv.exact hxv) (cubeSixthEncl_eCv hx) hF fun r hr hr1 => ?_
  have h := abs_sinh_sub_le (hr.le.trans hr1)
  have h5 : |fval x| ^ 5 ≤ r ^ 5 := pow_le_pow_left₀ (abs_nonneg _) hr.le 5
  have h6 : 0 ≤ |fval x| ^ 5 := by positivity
  linarith

/-- `cosh x − 1 = 2 sinh² (x/2)`, accurate for a tiny `x`. -/
def coshM1Encl (x : AzBigExpFloat) : ℕ → Encl :=
  let B := fun w => enclAbs (hypEncl true (x <<< AzInt.ofInt (-1)) w)
  linEncl two zero one (prodEncl B B) (fun _ => (zero, zero))

theorem coshM1Encl_eCv (hx : x.isFinite = true) : ECv (coshM1Encl x) (Real.cosh (fval x) - 1) := by
  have hh := toVal_shiftLeft_of_toVal (toVal_of_isFinite hx) (AzInt.ofInt (-1))
  rw [AzInt.toInt_ofInt] at hh
  have hS := (hypEncl_eCv true (isFinite_of_toVal_coe hh)).absEncl
  simp only [↓reduceIte] at hS
  rw [fval_of_toVal_coe hh] at hS
  have hz : zero.toVal = some ((0 : ℝ) : EReal) := by rw [toVal_zero, EReal.coe_zero]
  have h := ECv.lin toVal_two' hz toVal_one' one_pos (hS.prod (abs_nonneg _) hS) (ECv.exact hz)
  unfold coshM1Encl
  convert h using 1
  rw [abs_mul_abs_self]
  have e : fval x = 2 * (fval x * 2 ^ (-1 : ℤ)) := by rw [zpow_neg, zpow_one]; ring
  conv_lhs => rw [e, Real.cosh_two_mul, Real.cosh_sq]
  ring

/-! ### The enclosures of `tanh` -/

variable {a b : AzBigExpFloat}

theorem ECv.maxLow {A : ℕ → Encl} {x cv : ℝ} {c : AzBigExpFloat} (hA : ECv A x) (hc : c.toVal = some (cv : EReal))
    (hcx : cv ≤ x) : ECv (fun w => (maxOf (A w).1 c, (A w).2)) x := by
  obtain ⟨ε, hε, h⟩ := hA
  refine ⟨ε, hε, fun w hw => ?_⟩
  obtain ⟨lo, hi, hlo, hhi, h1, h2, h3⟩ := h w hw
  exact ⟨max lo cv, hi, toVal_maxOf hlo hc, hhi, max_le h1 hcx, h2, by have := le_max_left lo cv; linarith⟩

/-- The square of an enclosure. -/
def sqEncl (A : ℕ → Encl) : ℕ → Encl := prodEncl (fun w => enclAbs (A w)) (fun w => enclAbs (A w))

theorem ECv.sq {A : ℕ → Encl} {x : ℝ} (hA : ECv A x) : ECv (sqEncl A) (x ^ 2) := by
  have h := hA.absEncl.prod (abs_nonneg x) hA.absEncl
  rwa [abs_mul_abs_self, ← _root_.sq] at h

/-- `2a`. -/
def dbl (a : AzBigExpFloat) : AzBigExpFloat := a <<< AzInt.ofInt 1

theorem dbl_spec (ha : a.isNormal = true) : (dbl a).isNormal = true ∧ fval (dbl a) = 2 * fval a := by
  obtain ⟨h1, h2⟩ := fval_shiftLeft ((isNormal_iff_isFinite_ne_zero a).mp ha).1 (AzInt.ofInt 1)
  rw [AzInt.toInt_ofInt, zpow_one, mul_comm] at h2
  refine ⟨(isNormal_iff_isFinite_ne_zero _).mpr ⟨h1, fun h => ?_⟩, h2⟩
  have h3 : fval (a <<< AzInt.ofInt 1) = 0 := by
    have h4 : a <<< AzInt.ofInt 1 = zero := h
    rw [h4]; rfl
  rw [h2] at h3
  exact fval_normal_ne_zero ha (by linarith)

/-- The enclosures of `2D = 2 sinh² a + 2 cos² b`, with lower ends that are at least `2a²`. -/
def tanhDenEncl (a b : AzBigExpFloat) : ℕ → Encl := fun w =>
  let d := linEncl two two one (sqEncl (hypEncl true a)) (sqEncl (sinCosEncl false b)) w
  (maxOf d.1 (exactMul (dbl a) a), d.2)

theorem toVal_dbl_mul (ha : a.isNormal = true) :
    (exactMul (dbl a) a).toVal = some ((2 * fval a ^ 2 : ℝ) : EReal) := by
  have haf := ((isNormal_iff_isFinite_ne_zero a).mp ha).1
  obtain ⟨h1, h2⟩ := dbl_spec ha
  have h := toVal_exactMul_coe (toVal_of_isFinite ((isNormal_iff_isFinite_ne_zero _).mp h1).1) (toVal_of_isFinite haf)
  rw [h2] at h
  rw [h]; congr 2; ring

theorem tanhDenEncl_eCv (ha : a.isNormal = true) (hb : b.isNormal = true) :
    ECv (tanhDenEncl a b) (2 * Real.sinh (fval a) ^ 2 + 2 * Real.cos (fval b) ^ 2) := by
  have haf := ((isNormal_iff_isFinite_ne_zero a).mp ha).1
  have hS := (hypEncl_eCv true haf).sq
  have hc := (sinCosEncl_eCv false hb).sq
  simp only [↓reduceIte, Bool.false_eq_true] at hS hc
  have h := ECv.lin toVal_two' toVal_two' toVal_one' one_pos hS hc
  rw [div_one] at h
  refine h.maxLow (toVal_dbl_mul ha) ?_
  have h1 : fval a ^ 2 ≤ Real.sinh (fval a) ^ 2 := by
    rw [← sq_abs (fval a), ← sq_abs (Real.sinh _), Real.abs_sinh]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.self_le_sinh_iff.mpr (abs_nonneg _)) 2
  have h2 := sq_nonneg (Real.cos (fval b))
  linarith

theorem tanhDenEncl_low (ha : a.isNormal = true) (hb : b.isNormal = true) (w : ℕ) (hw : 64 ≤ w) :
    ∃ l : ℝ, (tanhDenEncl a b w).1.toVal = some (l : EReal) ∧ 2 * fval a ^ 2 ≤ l := by
  have haf := ((isNormal_iff_isFinite_ne_zero a).mp ha).1
  have hS := (hypEncl_eCv true haf).sq
  have hc := (sinCosEncl_eCv false hb).sq
  obtain ⟨ε, -, h⟩ := ECv.lin toVal_two' toVal_two' toVal_one' one_pos hS hc
  obtain ⟨lo, hi, hlo, -, -⟩ := h w hw
  exact ⟨_, toVal_maxOf hlo (toVal_dbl_mul ha), le_max_right _ _⟩

theorem two_sq_pos (ha : a.isNormal = true) : 0 < 2 * fval a ^ 2 := by
  have := fval_normal_ne_zero ha
  positivity

/-- The enclosures of `sinh 2a` or of `sin 2b`. -/
def tanhNumEncl (im : Bool) (a b : AzBigExpFloat) : ℕ → Encl :=
  if im then sinEncl (dbl b) else hypEncl true (dbl a)

/-- The enclosures of a part of `tanh (a + bi)`. -/
def tanhEncl (im : Bool) (a b : AzBigExpFloat) : ℕ → Encl := divEncl (tanhNumEncl im a b) (tanhDenEncl a b)

theorem tanhPart_eq_div (im : Bool) (x y : ℝ) :
    tanhPart im x y = (if im then Real.sin (2 * y) else Real.sinh (2 * x))
      / (2 * Real.sinh x ^ 2 + 2 * Real.cos y ^ 2) := by
  unfold tanhPart
  rw [Real.sin_two_mul, Real.sinh_two_mul, ← mul_add, ← mul_div_mul_left _ _ (two_ne_zero (α := ℝ))]
  cases im <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

theorem tanhEncl_eCv (im : Bool) (ha : a.isNormal = true) (hb : b.isNormal = true) :
    ECv (tanhEncl im a b) (tanhPart im (fval a) (fval b)) := by
  obtain ⟨a1, a2⟩ := dbl_spec ha
  obtain ⟨b1, b2⟩ := dbl_spec hb
  have hN : ECv (tanhNumEncl im a b) (if im then Real.sin (2 * fval b) else Real.sinh (2 * fval a)) := by
    unfold tanhNumEncl
    cases im
    · have := hypEncl_eCv true ((isNormal_iff_isFinite_ne_zero _).mp a1).1
      simpa only [↓reduceIte, Bool.false_eq_true, a2] using this
    · have := sinEncl_eCv b1
      simpa only [↓reduceIte, b2] using this
  rw [tanhPart_eq_div]
  exact hN.div (tanhDenEncl_eCv ha hb) (two_sq_pos ha) (tanhDenEncl_low ha hb)

theorem irrational_tanhPart_fval (im : Bool) (ha : a.isNormal = true) (hb : b.isNormal = true) :
    Irrational (tanhPart im (fval a) (fval b)) := by
  obtain ⟨x, hx⟩ := exists_rat_fval ((isNormal_iff_isFinite_ne_zero a).mp ha).1
  obtain ⟨y, hy⟩ := exists_rat_fval ((isNormal_iff_isFinite_ne_zero b).mp hb).1
  have hx0 : x ≠ 0 := by rintro rfl; exact fval_normal_ne_zero ha (by rw [hx, Rat.cast_zero])
  have hy0 : y ≠ 0 := by rintro rfl; exact fval_normal_ne_zero hb (by rw [hy, Rat.cast_zero])
  rw [hx, hy]
  exact irrational_tanhPart im hx0 hy0

/-! ### Small arguments -/

/-- The enclosures of the difference between a part of `tanh (a + bi)` and `a` or `b`: the quotient of
`sinh 2a − 2a − aK` or `sin 2b − 2b − bK` and `2D`, where `K = 2D − 2 = 2 sinh² a − 2 sin² b`. -/
def tanhSmallEncl (im : Bool) (a b : AzBigExpFloat) : ℕ → Encl :=
  let K := linEncl two (-two) one (sqEncl (hypEncl true a)) (sqEncl (sinEncl b))
  divEncl (linEncl one (-(if im then b else a)) one (if im then sinSubEncl (dbl b) else sinhSubEncl (dbl a)) K)
    (tanhDenEncl a b)

theorem tanhPart_sub (im : Bool) {x y : ℝ} (hx : x ≠ 0) :
    ((if im then Real.sin (2 * y) - 2 * y else Real.sinh (2 * x) - 2 * x)
        - (if im then y else x) * (2 * Real.sinh x ^ 2 - 2 * Real.sin y ^ 2))
      / (2 * Real.sinh x ^ 2 + 2 * Real.cos y ^ 2) = tanhPart im x y - if im then y else x := by
  have hD := tanhPart_den_pos hx y
  rw [tanhPart_eq_div, div_sub' (by positivity)]
  congr 1
  have := Real.sin_sq_add_cos_sq y
  cases im <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · linear_combination 2 * x * this
  · linear_combination 2 * y * this

theorem tanhSmallEncl_eCv (im : Bool) (ha : a.isNormal = true) (hb : b.isNormal = true) :
    ECv (tanhSmallEncl im a b) (tanhPart im (fval a) (fval b) - fval (if im then b else a)) := by
  have haf := ((isNormal_iff_isFinite_ne_zero a).mp ha).1
  have hbf := ((isNormal_iff_isFinite_ne_zero b).mp hb).1
  obtain ⟨a1, a2⟩ := dbl_spec ha
  obtain ⟨b1, b2⟩ := dbl_spec hb
  have hS := (hypEncl_eCv true haf).sq
  have hs := (sinEncl_eCv hb).sq
  simp only [↓reduceIte] at hS
  have hK := ECv.lin toVal_two' (toVal_neg_of_coe toVal_two') toVal_one' one_pos hS hs
  have hlead : (if im then b else a).isFinite = true := by cases im <;> simpa
  have hM : ECv (if im then sinSubEncl (dbl b) else sinhSubEncl (dbl a))
      (if im then Real.sin (2 * fval b) - 2 * fval b else Real.sinh (2 * fval a) - 2 * fval a) := by
    cases im
    · have := sinhSubEncl_eCv ((isNormal_iff_isFinite_ne_zero _).mp a1).1
      simpa only [Bool.false_eq_true, ↓reduceIte, a2] using this
    · have := sinSubEncl_eCv b1
      simpa only [↓reduceIte, b2] using this
  have hN := ECv.lin toVal_one' (toVal_neg_of_coe (toVal_of_isFinite hlead)) toVal_one' one_pos hM hK
  have h := hN.div (tanhDenEncl_eCv ha hb) (two_sq_pos ha) (tanhDenEncl_low ha hb)
  unfold tanhSmallEncl
  convert h using 1
  have hl : fval (if im then b else a) = if im then fval b else fval a := by cases im <;> rfl
  rw [hl, ← tanhPart_sub im (fval_normal_ne_zero ha)]
  congr 1
  cases im <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

/-! ### Large `|a|` -/

/-- The enclosures of the difference between the real part of `tanh (a + bi)` and the sign of `a`:
`∓(e^(∓2a) + cos 2b) / 2D`. -/
def tanhLargeEncl (a b : AzBigExpFloat) : ℕ → Encl :=
  let s := if a.isNegative then one else -one
  divEncl (linEncl s s one (expBracketAt (if a.isNegative then dbl a else -dbl a)) (sinCosEncl false (dbl b)))
    (tanhDenEncl a b)

theorem tanhPart_sub_sign {x : ℝ} (hx : x ≠ 0) (y σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (-σ * Real.exp (-σ * (2 * x)) + -σ * Real.cos (2 * y)) / (2 * Real.sinh x ^ 2 + 2 * Real.cos y ^ 2)
      = tanhPart false x y - σ := by
  have hD := tanhPart_den_pos hx y
  rw [tanhPart_eq_div, div_sub' (by positivity)]
  congr 1
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h1 : 2 * Real.sinh x ^ 2 = Real.cosh (2 * x) - 1 := by rw [Real.cosh_two_mul, Real.cosh_sq]; ring
  have h2 : 2 * Real.cos y ^ 2 = Real.cos (2 * y) + 1 := by rw [Real.cos_two_mul]; ring
  rw [h1, h2, Real.sinh_eq, Real.cosh_eq]
  rcases hσ with rfl | rfl
  · rw [neg_one_mul (2 * x)]; ring
  · rw [neg_neg, one_mul (2 * x)]; ring

theorem tanhLargeEncl_eCv (ha : a.isNormal = true) (hb : b.isNormal = true) :
    ECv (tanhLargeEncl a b) (tanhPart false (fval a) (fval b) - fval (if a.isNegative then -one else one)) := by
  obtain ⟨a1, a2⟩ := dbl_spec ha
  obtain ⟨b1, b2⟩ := dbl_spec hb
  have hav := toVal_of_isFinite ((isNormal_iff_isFinite_ne_zero _).mp a1).1
  have hc := sinCosEncl_eCv false b1
  simp only [Bool.false_eq_true, ↓reduceIte, b2] at hc
  have key : ∀ (e s : AzBigExpFloat) (σ : ℝ), (σ = 1 ∨ σ = -1) → s.toVal = some ((-σ : ℝ) : EReal) →
      e.toVal = some ((-σ * (2 * fval a) : ℝ) : EReal) →
      ECv (divEncl (linEncl s s one (expBracketAt e) (sinCosEncl false (dbl b))) (tanhDenEncl a b))
        (tanhPart false (fval a) (fval b) - σ) := fun e s σ hσ hs he => by
    have hE := expEncl_eCv (isFinite_of_toVal_coe he)
    rw [fval_of_toVal_coe he] at hE
    have h := (ECv.lin hs hs toVal_one' one_pos hE hc).div (tanhDenEncl_eCv ha hb) (two_sq_pos ha)
      (tanhDenEncl_low ha hb)
    rwa [div_one, tanhPart_sub_sign (fval_normal_ne_zero ha) _ _ hσ] at h
  rw [a2] at hav
  unfold tanhLargeEncl
  cases a.isNegative
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [fval_of_toVal_coe toVal_one']
    exact key _ _ 1 (Or.inl rfl) (toVal_neg_of_coe toVal_one') (by rw [toVal_neg_of_coe hav]; congr 2; ring)
  · simp only [↓reduceIte]
    rw [fval_of_toVal_coe (toVal_neg_of_coe toVal_one')]
    exact key _ _ (-1) (Or.inr rfl) (by rw [toVal_one', neg_neg]) (by rw [hav]; congr 2; ring)

/-! ### The part -/

/-- The second bracket: for small `a` and `b` the short number `a` or `b` and the difference; for the real part and
`|a| ≥ 1` the number `±1` and the difference. -/
def tanhAlt (im : Bool) (a b : AzBigExpFloat) (W : ℕ) : Option (Roundable × Roundable) :=
  if decide (normExp b a ≤ AzInt.ofInt (-1)) then
    some (listApprox [if im then b else a] (tanhSmallEncl im a b) W)
  else if !im && le one a.abs then
    some (listApprox [if a.isNegative then -one else one] (tanhLargeEncl a b) W)
  else none

theorem isBracket_listApprox_one {c : AzBigExpFloat} (hc : c.isFinite = true) {A : ℕ → Encl} {x : ℝ}
    (hA : ECv A (x - fval c)) {W : ℕ} (hW : 64 ≤ W) : IsBracket (listApprox [c] A W) x := by
  obtain ⟨ε, -, h⟩ := hA
  obtain ⟨lv, hv, h1, h2, h3, h4, -⟩ := listApprox_spec (l := [c])
    (fun x hx => by rw [List.mem_singleton] at hx; rw [hx]; exact hc) (h W hW) hW
  rw [realSum_cons, realSum_nil, add_zero, add_sub_cancel] at h3 h4
  exact ⟨lv, hv, h1, h2, h3, h4⟩

theorem tanhAlt_spec (im : Bool) (ha : a.isNormal = true) (hb : b.isNormal = true) {W : ℕ} (hW : 64 ≤ W)
    {q : Roundable × Roundable} (hq : tanhAlt im a b W = some q) : IsBracket q (tanhPart im (fval a) (fval b)) := by
  have haf := ((isNormal_iff_isFinite_ne_zero a).mp ha).1
  have hbf := ((isNormal_iff_isFinite_ne_zero b).mp hb).1
  unfold tanhAlt at hq
  by_cases h1 : decide (normExp b a ≤ AzInt.ofInt (-1)) = true
  · rw [ite_eq_left h1, Option.some.injEq] at hq
    subst hq
    exact isBracket_listApprox_one (by cases im <;> simpa) (tanhSmallEncl_eCv im ha hb) hW
  · rw [ite_eq_right h1] at hq
    by_cases h2 : (!im && le one a.abs) = true
    · rw [ite_eq_left h2, Option.some.injEq] at hq
      subst hq
      have him : im = false := by cases im <;> simp_all
      subst him
      refine isBracket_listApprox_one ?_ (tanhLargeEncl_eCv ha hb) hW
      cases a.isNegative
      · exact isFinite_of_toVal_coe toVal_one'
      · exact isFinite_of_toVal_coe (toVal_neg_of_coe toVal_one')
    · rw [ite_eq_right h2] at hq
      exact absurd hq (by simp)

/-! ### Huge `|a|`: next to `±1` -/

theorem tanhPart_neg (x y : ℝ) : tanhPart false (-x) y = -tanhPart false x y := by
  unfold tanhPart
  simp only [Bool.false_eq_true, ↓reduceIte, Real.sinh_neg, Real.cosh_neg, neg_sq, neg_mul, neg_div]

/-- For `4 ≤ M ≤ 2x` the real part is `e^T` with `0 < |T| < 2^(3 − M)`, unless `e^(−2x) + cos 2y = 0`, and `T > 0` exactly
if `e^(−2x) + cos 2y < 0`. -/
theorem log_tanhPart_bound {x y : ℝ} {M : ℕ} (hM : 4 ≤ M) (h : (M : ℝ) ≤ 2 * x) :
    0 < tanhPart false x y ∧ |Real.log (tanhPart false x y)| < (2 : ℝ) ^ ((3 : ℤ) - M) ∧
      (0 < Real.log (tanhPart false x y) ↔ Real.exp (-(2 * x)) + Real.cos (2 * y) < 0) ∧
      (Real.exp (-(2 * x)) + Real.cos (2 * y) ≠ 0 → Real.log (tanhPart false x y) ≠ 0) := by
  set X := Real.exp (2 * x) with hX
  have hXM : (2 : ℝ) ^ M < X := by
    have h1 : Real.exp (M : ℝ) ≤ X := Real.exp_le_exp.mpr h
    have h2 : (2 : ℝ) ^ M < Real.exp 1 ^ M :=
      pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by omega)
    rw [← Real.exp_natCast_mul, mul_one] at h2
    linarith
  have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ M := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) hM
  have hX0 : 0 < X := by linarith
  have hx0 : x ≠ 0 := by
    have : (4 : ℝ) ≤ M := by exact_mod_cast hM
    intro h0; rw [h0] at h; linarith
  have hE : Real.exp (-(2 * x)) = 1 / X := by rw [Real.exp_neg, one_div]
  set c := Real.cos (2 * y) with hc
  have hc1 : -1 ≤ c := Real.neg_one_le_cos _
  have hc2 : c ≤ 1 := Real.cos_le_one _
  have hiX : 1 / X ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hiX0 : 0 < 1 / X := by positivity
  set d := 2 * Real.sinh x ^ 2 + 2 * Real.cos y ^ 2 with hd
  have hde : d = (X + 1 / X) / 2 + c := by
    have h1 : 2 * Real.sinh x ^ 2 = Real.cosh (2 * x) - 1 := by rw [Real.cosh_two_mul, Real.cosh_sq]; ring
    have h2 : 2 * Real.cos y ^ 2 = c + 1 := by rw [hc, Real.cos_two_mul]; ring
    rw [hd, h1, h2, Real.cosh_eq, hE]; ring
  have hd1 : 7 / 16 * X ≤ d := by rw [hde]; linarith
  have hd0 : 0 < d := by linarith
  set t := tanhPart false x y with ht
  have htd : t - 1 = -(1 / X + c) / d := by
    have := tanhPart_sub_sign hx0 y 1 (Or.inl rfl)
    rw [neg_one_mul (2 * x), hE] at this
    rw [ht, ← this]; congr 1; ring
  have hbd : |t - 1| * X ≤ 17 / 7 := by
    have h1 : |t - 1| * d ≤ 17 / 16 := by
      rw [htd, abs_div, abs_of_pos hd0, div_mul_cancel₀ _ hd0.ne', abs_neg, abs_le]
      constructor <;> linarith
    have h2 := mul_le_mul_of_nonneg_left hd1 (abs_nonneg (t - 1))
    linarith
  have hb1 : |t - 1| ≤ 17 / 112 := by
    have := mul_le_mul_of_nonneg_left (show (16 : ℝ) ≤ X by linarith) (abs_nonneg (t - 1))
    linarith
  obtain ⟨hl, hu⟩ := abs_le.mp hb1
  have ht0 : 0 < t := by linarith
  have hsgn : (0 < t - 1 ↔ 1 / X + c < 0) := by
    rw [htd, div_pos_iff_of_pos_right hd0]; constructor <;> intro <;> linarith
  refine ⟨ht0, ?_, ?_, ?_⟩
  · have h1 : |Real.log t| ≤ 112 / 95 * |t - 1| := by
      have u1 := Real.log_le_sub_one_of_pos ht0
      have u2 := Real.one_sub_inv_le_log_of_pos ht0
      have u3 : 1 - t⁻¹ = (t - 1) / t := by field_simp
      rw [u3] at u2
      have u4 : |(t - 1) / t| ≤ 112 / 95 * |t - 1| := by
        rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
        have := mul_le_mul_of_nonneg_left (show (95 : ℝ) / 112 ≤ t by linarith) (abs_nonneg (t - 1))
        nlinarith
      have u5 := (abs_le.mp u4).1
      have u6 := le_abs_self (t - 1)
      have u7 := abs_nonneg (t - 1)
      rw [abs_le]; constructor <;> linarith
    have h2 : (2 : ℝ) ^ ((3 : ℤ) - M) = 8 / 2 ^ M := by
      rw [zpow_sub₀ two_ne_zero, zpow_natCast]; norm_num
    rw [h2, lt_div_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 ^ M by positivity)
    have h4 := mul_le_mul_of_nonneg_left hXM.le (abs_nonneg (t - 1))
    linarith
  · rw [hE, Real.log_pos_iff ht0.le, ← hsgn, sub_pos]
  · intro hne hlog
    rw [hE] at hne
    rcases Real.log_eq_zero.mp hlog with h1 | h1 | h1
    · linarith
    · rw [h1, sub_self, eq_comm, div_eq_zero_iff] at htd
      rcases htd with h2 | h2
      · exact hne (by linarith)
      · linarith
    · linarith

/-- The real part of `tanh (x + yi)` for a huge `|x|`: it is `±1`, nudged up or down by the sign of `e^(−2|x|) + cos 2y`.
`neg` is the sign of `x`, `N ≤ 2|x|`, and `c` encloses `cos 2y`.  `none` if `N` is not large enough or if `c` does not show
the sign. -/
def tanhFarAt? (neg : Bool) (N : ℕ) (c : Unit → Encl) (p : ℕ) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  let M := min N 4611686018427387904
  if M < p + 4 then none
  else
    let q := c ()
    let E := AzInt.ofInt (3 - (M : Int))
    let go : Bool → Option (AzBigExpFloat × Ordering) := fun s =>
      if neg then (expNearOne? s E p (-mode)).map fun r => (-r.1, r.2.swap) else expNearOne? s E p mode
    if le zero q.1 then go false
    else if lt q.2 (-powerOf2 (AzInt.ofInt (-(M : Int)))) then go true
    else none

theorem tanhFarAt?_eq {neg : Bool} {N : ℕ} {c : Unit → Encl} {x y : ℝ} (hx : if neg then x < 0 else 0 ≤ x)
    (hN : (N : ℝ) ≤ 2 * |x|) (hc : IsEncl (c ()) (Real.cos (2 * y))) {p : ℕ} [NeZero p] {mode : RoundingMode}
    {r : AzBigExpFloat × Ordering} (h : tanhFarAt? neg N c p mode = some r) :
    r = roundVal p mode (some ((tanhPart false x y : ℝ) : EReal)) := by
  obtain ⟨lo, hi, hlo, hhi, c1, c2⟩ := hc
  unfold tanhFarAt? at h
  dsimp only at h
  set M := min N 4611686018427387904 with hM
  have hMa : (M : ℝ) ≤ 2 * |x| := le_trans (by exact_mod_cast min_le_left _ _) hN
  by_cases hMp : M < p + 4
  · rw [ite_eq_left hMp] at h; exact absurd h (by simp)
  rw [ite_eq_right hMp] at h
  obtain ⟨t0, t1, t2, t3⟩ := log_tanhPart_bound (y := y) (show 4 ≤ M by omega) hMa
  have hexp : Real.exp (-(2 * |x|)) ≤ (2 : ℝ) ^ (-(M : ℤ)) := by
    have e1 : Real.exp (-(2 * |x|)) ≤ Real.exp (-(M : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    have e2 : Real.exp (-(M : ℝ)) ≤ (2 : ℝ) ^ (-(M : ℤ)) := by
      rw [Real.exp_neg, zpow_neg, zpow_natCast]
      refine inv_anti₀ (by positivity) ?_
      have := pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) M
      rwa [← Real.exp_natCast_mul, mul_one] at this
    exact e1.trans e2
  have hpos := Real.exp_pos (-(2 * |x|))
  -- the rounding, for the right sign `s`
  have key : ∀ s : Bool, (s = true ↔ Real.exp (-(2 * |x|)) + Real.cos (2 * y) < 0) →
      Real.exp (-(2 * |x|)) + Real.cos (2 * y) ≠ 0 →
      (if neg then (expNearOne? s (AzInt.ofInt (3 - (M : Int))) p (-mode)).map fun r => (-r.1, r.2.swap)
        else expNearOne? s (AzInt.ofInt (3 - (M : Int))) p mode) = some r →
      r = roundVal p mode (some ((tanhPart false x y : ℝ) : EReal)) := fun s hs hne hr => by
    have hb' : |Real.log (tanhPart false |x| y)| < (2 : ℝ) ^ (AzInt.ofInt (3 - (M : Int))).toInt := by
      rw [AzInt.toInt_ofInt]; exact t1
    have hk : ∀ {m' : RoundingMode} {r' : AzBigExpFloat × Ordering},
        expNearOne? s (AzInt.ofInt (3 - (M : Int))) p m' = some r' →
        r' = roundVal p m' (some ((tanhPart false |x| y : ℝ) : EReal)) := fun h' => by
      have := expNearOne?_eq hb' (t3 hne) (hs.trans t2.symm) h'
      rwa [Real.exp_log t0] at this
    cases neg
    · rw [ite_eq_right Bool.false_ne_true] at hr hx
      rw [hk hr, abs_of_nonneg hx]
    · rw [ite_eq_left rfl] at hr hx
      obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp hr
      have e : tanhPart false x y = -tanhPart false |x| y := by rw [abs_of_neg hx, tanhPart_neg, neg_neg]
      rw [hk hr', e, roundVal_neg]
  have hz : zero.toVal = some ((0 : ℝ) : EReal) := by rw [toVal_zero, EReal.coe_zero]
  by_cases h1 : le zero (c ()).1 = true
  · rw [ite_eq_left h1] at h
    have h2 := (le_eq_true_iff hz hlo).mp h1
    exact key false (by constructor <;> intro h3; exacts [absurd h3 (by simp), by linarith]) (by linarith) h
  · rw [ite_eq_right h1] at h
    by_cases h3 : lt (c ()).2 (-powerOf2 (AzInt.ofInt (-(M : Int)))) = true
    · rw [ite_eq_left h3] at h
      have h4 := (lt_eq_true_iff hhi (toVal_neg_of_coe (toVal_powerOf2 _))).mp h3
      rw [AzInt.toInt_ofInt] at h4
      have h5 : Real.exp (-(2 * |x|)) + Real.cos (2 * y) < 0 := by linarith
      exact key true (by simp [h5]) h5.ne h
    · rw [ite_eq_right h3] at h; exact absurd h (by simp)

/-- `tanhFarAt?` for floats, with `64 + prec b` bits of `cos 2b`. -/
def tanhFar? (a b : AzBigExpFloat) (p : ℕ) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  tanhFarAt? a.isNegative (tanhFloatN a (expOf a))
    (fun _ => cosBracket (dbl b) (expOf (dbl b)) (64 + b.precision?.getD 0)) p mode

theorem tanhFar?_eq (ha : a.isNormal = true) (hb : b.isNormal = true) {p : ℕ} [NeZero p] {mode : RoundingMode}
    {r : AzBigExpFloat × Ordering} (h : tanhFar? a b p mode = some r) :
    r = roundVal p mode (some ((tanhPart false (fval a) (fval b) : ℝ) : EReal)) := by
  obtain ⟨b1, b2⟩ := dbl_spec hb
  obtain ⟨lo, hi, hlo, hhi, c1, c2, -⟩ := cosBracket_spec
    (toVal_of_isFinite ((isNormal_iff_isFinite_ne_zero _).mp b1).1) (abs_fval_bounds b1).2
    (w := 64 + b.precision?.getD 0) (by omega)
  rw [b2] at c1 c2
  refine tanhFarAt?_eq ?_ (tanhFloatN_le (toVal_of_isFinite ((isNormal_iff_isFinite_ne_zero _).mp ha).1)
    (abs_fval_bounds ha).1) ⟨lo, hi, hlo, hhi, c1, c2⟩ h
  split_ifs with hn
  · exact (fval_neg_iff_isNegative ha).mp hn
  · exact not_lt.mp fun h => hn ((fval_neg_iff_isNegative ha).mpr h)

/-! ### The rounded part -/

/-- A part of `tanh (a + bi)` for finite nonzero `a` and `b`, rounded to precision `p` with `mode`, and the comparison
with the exact value. -/
def tanhPartRound (im : Bool) (a b : AzBigExpFloat) (ha : a.isNormal = true) (hb : b.isNormal = true) (p : ℕ)
    [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  match if im then none else tanhFar? a b p mode with
  | some r => r
  | none => zivLoopCertified (altApprox (tanhEncl im a b) (tanhAlt im a b) p mode) p mode (p + zivGuardBits)
    (altApprox_isSome_exists (tanhEncl_eCv im ha hb) _ p mode (irrational_tanhPart_fval im ha hb) _
      (by unfold zivGuardBits; omega))

/-- **The parts of `tanh (a + bi)` are correctly rounded.** -/
theorem tanhPartRound_eq (im : Bool) (ha : a.isNormal = true) (hb : b.isNormal = true) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : tanhPartRound im a b ha hb p mode
      = roundVal p mode (some ((tanhPart im (fval a) (fval b) : ℝ) : EReal)) := by
  unfold tanhPartRound
  split
  · next r hr =>
    cases im
    · exact tanhFar?_eq ha hb hr
    · exact absurd hr (by simp)
  exact zivLoopCertified_eq_threshold' p mode _ _ (not_mem_floatSet_of_irrational p (irrational_tanhPart_fval im ha hb)) _
    (by unfold zivGuardBits; omega)
    (fun W hW => by
      have hW' : 64 ≤ W := by unfold zivGuardBits at hW; omega
      obtain ⟨lv, hv', h1, h2, h3, h4⟩ := altApprox_spec (tanhEncl_eCv im ha hb) p mode (w := W) hW'
        (fun q hq => tanhAlt_spec im ha hb hW' hq)
      exact ⟨lv, hv', h1, h2, h3.le, h4⟩) _

end Azurite.AzBigExpFloat
