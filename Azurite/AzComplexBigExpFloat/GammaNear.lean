/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.GammaBracket
public import Azurite.AzComplexBigExpFloat.Equiv.Agm
public import Azurite.AzBigExpFloat.Equiv.EulerGamma
public import Azurite.AzBigExpFloat.Equiv.SumQuot
public import Azurite.AzBigExpFloat.Equiv.NegRound

@[expose] public section

/-!
# The complex gamma function next to short numbers

The enclosure `cgamBox` has small relative errors in both parts.  That does not decide the rounding of a part that is extremely close to
a number with a short binary expansion: the loop would need as many bits as the difference is small.  For `Γ(a + ib)`, `b > 0`, this
happens in three places, and there the difference is enclosed (`Theory/Transcendental/GammaComplexNear.lean`):

* **`a = n` a positive integer, the real part** (`cgamIntRe?`): `(n−1)! (1 − 2(n+2) b) ≤ Re Γ(n + ib) < (n−1)!`.  One test decides the
  rounding, on the negated value, so that the short number `(n−1)!` is at the open end.
* **Next to the pole at `0`** (`cgamTinyRe`, `cgamTinyIm`), for `|a|, |b| < 2^(−17)`: `Γ(z) = 1/z + h(z)` with `Re h(z) = −γ` up to
  `192 |z|` and `b/16 ≤ Im h(z) ≤ 97 b`.  The ends of the brackets are the exact quotients `(a + |z|² g)/|z|²` and
  `(−b + |z|² k)/|z|²` (`sumQuotPrecRound`): neither `1/z` nor `|z|²` is formed.
* **`a = −1` and `a = −2`, the imaginary part** (`cgamPole1`, `cgamPole2`), for `b < 2^(−17)`: `(1 + E)/b` and `(−1 + E)/(2b)` with
  enclosures of `E`, of the size of `b²`, from the parts of `Γ(ib)` (`CGamma.im_gamma_neg_one`, `im_gamma_neg_two`).  At the other
  poles `∓1/(n! b)` is not a short number.

`cgamApprox` tries the special bracket first and the enclosure `cgamBox` if that does not decide (`cgamApprox_spec`).
-/

namespace Azurite.AzBigExpFloat

open Complex (I)

/-! ### Rounding procedures -/

theorem rounds_sum {l : List AzBigExpFloat} {u : ℝ} (hl : ListV l u) : Rounds (fun P M => sumPrecRound l P M) u := fun P _ M => by
  beta_reduce
  rw [sumPrecRound_eq, spec_sum_of_finite hl.1, hl.2]

theorem rounds_sumQuot {xs ys : List AzBigExpFloat} {u v : ℝ} (hx : ListV xs u) (hy : ListV ys v) (hv : 0 < v) :
    Rounds (fun P M => sumQuotPrecRound xs ys P M) (u / v) := fun P _ M => by
  beta_reduce
  rw [sumQuotPrecRound_eq hx.1 hy.1 (by rw [hy.2]; exact hv), hx.2, hy.2]

/-! ### Next to a positive integer -/

/-- **The real part of `Γ(n + ib)`** for a positive integer `n` and a tiny `b > 0`, by one test: `−Re Γ(n + ib)` is in
`(−(n−1)!, −(n−1)! + 2(n+3) b (n−1)!]`. -/
def cgamIntRe? (a b : AzBigExpFloat) (p : ℕ) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  if isInteger a && lt zero a && le a (ofAzNat (AzNat.ofNat (gammaIntBound p))) then
    (roundingPossible (fun P M => setPrecRound (-(ofAzNat (AzNat.factorial ((truncToAzInt a).abs.toNat - 1)))) P M)
      (fun P M => sumPrecRound [-(ofAzNat (AzNat.factorial ((truncToAzInt a).abs.toNat - 1))),
        exactMul (exactMul (ofAzNat (AzNat.factorial ((truncToAzInt a).abs.toNat - 1)))
          (ofAzNat (AzNat.ofNat (2 * ((truncToAzInt a).abs.toNat + 3))))) b] P M) p (-mode)).map fun r => (-r.1, r.2.swap)
  else none

theorem cgamIntRe?_eq {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal)) (hb : b.toVal = some (bv : EReal))
    (hb0 : 0 < bv) (p : ℕ) [NeZero p] (mode : RoundingMode) {r : AzBigExpFloat × Ordering} (h : cgamIntRe? a b p mode = some r) :
    r = roundVal p mode (some (((Complex.Gamma ⟨av, bv⟩).re : ℝ) : EReal)) := by
  unfold cgamIntRe? at h
  split_ifs at h with hc
  rw [Bool.and_eq_true, Bool.and_eq_true] at hc
  obtain ⟨⟨hint, hpos⟩, -⟩ := hc
  obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
  have hav0 : 0 < av := (lt_eq_true_iff toVal_zero_real ha).mp hpos
  set n := (truncToAzInt a).abs.toNat with hn
  have hnv : (n : ℝ) = av := by rw [truncToAzInt_abs_of_int ha hint, abs_of_pos hav0]
  have hn1 : 1 ≤ n := by
    have : (0 : ℝ) < n := by rw [hnv]; exact hav0
    exact_mod_cast this
  set F := ofAzNat (AzNat.factorial (n - 1)) with hF
  have hFv : F.toVal = some ((((n - 1).factorial : ℕ) : ℝ) : EReal) := by rw [hF, toVal_ofAzNat, AzNat.toNat_factorial]
  have hF0 : (0 : ℝ) < ((n - 1).factorial : ℕ) := by exact_mod_cast Nat.factorial_pos _
  have hz : (⟨av, bv⟩ : ℂ) = (n : ℂ) + bv * I := by apply Complex.ext <;> simp [hnv]
  obtain ⟨h1, h2⟩ := CGamma.re_gamma_nat_add hn1 hb0.ne'
  rw [← hz] at h1 h2
  rw [abs_of_pos hb0] at h2
  have hR1 : Rounds (fun P M => setPrecRound (-F) P M) (-(((n - 1).factorial : ℕ) : ℝ)) := by
    have := rounds_setPrecRound (isFinite_of_toVal_coe (toVal_neg_of_coe hFv))
    rwa [fval_of_toVal_coe (toVal_neg_of_coe hFv)] at this
  have hR2 := rounds_sum (ListV.cons (toVal_neg_of_coe hFv)
    (ListV.single (toVal_exactMul_coe (toVal_exactMul_coe hFv (toVal_ofAzNat_ofNat (2 * (n + 3)))) hb)))
  have hr := roundingPossible_eq p (-mode) (v := -(Complex.Gamma ⟨av, bv⟩).re) hR1 hR2 (by linarith)
    (by push_cast; nlinarith [mul_pos hF0 hb0]) (fun h => absurd h (by linarith)) hr'
  rw [hr]
  have hneg := roundVal_neg p mode (-(Complex.Gamma ⟨av, bv⟩).re)
  rw [neg_neg] at hneg
  exact hneg.symm

/-! ### Next to the pole at `0` -/

/-- Is `|x| < 2^(−17)`? -/
def isTiny17 (x : AzBigExpFloat) : Bool := x.isZero || (!(expOf x).sign && decide (17 ≤ (expOf x).abs.toNat))

theorem isTiny17_spec {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal)) (h : isTiny17 x = true) : |xv| < 1 / 131072 := by
  unfold isTiny17 at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · have := (isZero_iff_toVal x).mp h
    rw [hx] at this
    have : xv = 0 := by exact_mod_cast Option.some.inj this
    rw [this, abs_zero]; norm_num
  · rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at h
    have hb := abs_fval_lt_expOf (isFinite_of_toVal_coe hx)
    rw [fval_of_toVal_coe hx] at hb
    have he : (expOf x).toInt = if (expOf x).sign then ((expOf x).abs.toNat : ℤ) else -((expOf x).abs.toNat : ℤ) := rfl
    rw [h.1] at he
    simp only [Bool.false_eq_true, ↓reduceIte] at he
    have hle : (expOf x).toInt ≤ -17 := by rw [he]; omega
    calc |xv| < (2 : ℝ) ^ (expOf x).toInt := hb
      _ ≤ (2 : ℝ) ^ (-17 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hle
      _ = 1 / 131072 := by norm_num

/-- The facts about a tiny `z = a + ib`, `b > 0`. -/
theorem tiny_facts (av : ℝ) {bv : ℝ} (hb0 : 0 < bv) :
    (⟨av, bv⟩ : ℂ) ≠ 0 ∧ ‖(⟨av, bv⟩ : ℂ)‖ ≤ |av| + |bv| ∧ 0 < ‖(⟨av, bv⟩ : ℂ)‖ ∧ ‖(⟨av, bv⟩ : ℂ)‖ ^ 2 = av * av + bv * bv ∧
      0 < av * av + bv * bv := by
  have hz0 : (⟨av, bv⟩ : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  refine ⟨hz0, by simpa using Complex.norm_le_abs_re_add_abs_im (⟨av, bv⟩ : ℂ), norm_pos_iff.mpr hz0, ?_, by nlinarith⟩
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

/-- **The bracket of `Re Γ(a + ib)` next to the pole at `0`**: `(a + |z|² g)/|z|²` at the ends `g` of an enclosure of
`−γ ± 193 (|a| + |b|)`. -/
def cgamTinyRe (a b : AzBigExpFloat) (w : ℕ) : Roundable × Roundable :=
  let t := mulUp 64 (ofAzNat (AzNat.ofNat 193)) (addPrecRound a.abs b.abs 64 .Ceiling).1
  let glo := (subPrecRound (-(eulerGammaBracket w).2) t w .Floor).1
  let ghi := (addPrecRound (-(eulerGammaBracket w).1) t w .Ceiling).1
  (fun P M => sumQuotPrecRound [a, exactMul (exactMul a a) glo, exactMul (exactMul b b) glo] [exactMul a a, exactMul b b] P M,
    fun P M => sumQuotPrecRound [a, exactMul (exactMul a a) ghi, exactMul (exactMul b b) ghi] [exactMul a a, exactMul b b] P M)

/-- The ends `(c + |z|² g)/|z|²` as rounding procedures. -/
theorem rounds_tinyEnd {a b c g : AzBigExpFloat} {av bv cv gv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) (hc : c.toVal = some (cv : EReal)) (hg : g.toVal = some (gv : EReal))
    (hN : 0 < av * av + bv * bv) :
    Rounds (fun P M => sumQuotPrecRound [c, exactMul (exactMul a a) g, exactMul (exactMul b b) g] [exactMul a a, exactMul b b] P M)
      (cv / (av * av + bv * bv) + gv) := by
  have ha2 := toVal_exactMul_coe ha ha
  have hb2 := toVal_exactMul_coe hb hb
  have := rounds_sumQuot (ListV.cons hc (ListV.cons (toVal_exactMul_coe ha2 hg) (ListV.single (toVal_exactMul_coe hb2 hg))))
    (ListV.cons ha2 (ListV.single hb2)) hN
  have e : (cv + (av * av * gv + bv * bv * gv)) / (av * av + bv * bv) = cv / (av * av + bv * bv) + gv := by
    rw [div_add' _ _ _ hN.ne']
    congr 1
    ring
  rwa [e] at this

/-- The enclosure `[−γ_hi − t, −γ_lo + t]` of the numbers within `t` of `−γ`. -/
theorem gamma_ends {t : AzBigExpFloat} {tv : ℝ} (ht : t.toVal = some (tv : EReal)) {w : ℕ} (hw : 64 ≤ w) :
    ∃ g1 g2 : ℝ, (subPrecRound (-(eulerGammaBracket w).2) t w .Floor).1.toVal = some (g1 : EReal) ∧
      (addPrecRound (-(eulerGammaBracket w).1) t w .Ceiling).1.toVal = some (g2 : EReal) ∧
      g1 ≤ -Real.eulerMascheroniConstant - tv ∧ -Real.eulerMascheroniConstant + tv < g2 := by
  have : NeZero w := ⟨by omega⟩
  obtain ⟨lo, hi, hlo, hhi, h1, h2⟩ := eulerGammaBracket_spec hw
  obtain ⟨g1, hg1, k1, -⟩ := subFloor_le (toVal_neg_of_coe hhi) ht w
  obtain ⟨g2, hg2, k2⟩ := addCeiling_ge (toVal_neg_of_coe hlo) ht w
  exact ⟨g1, g2, hg1, hg2, by linarith, by linarith⟩

theorem cgamTinyRe_spec {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal)) (hb : b.toVal = some (bv : EReal))
    (hb0 : 0 < bv) (hta : isTiny17 a = true) (htb : isTiny17 b = true) {w : ℕ} (hw : 64 ≤ w) :
    IsBracket (cgamTinyRe a b w) (Complex.Gamma ⟨av, bv⟩).re := by
  have h64 : NeZero 64 := ⟨by norm_num⟩
  have hza := isTiny17_spec ha hta
  have hzb := isTiny17_spec hb htb
  obtain ⟨hz0, hnz, hnpos, hN, hNpos⟩ := tiny_facts av hb0
  have hG := CGamma.re_gamma_tiny hz0 (by linarith)
  rw [hN] at hG
  have ha' := toVal_abs_of_isFinite (isFinite_of_toVal_coe ha)
  have hb' := toVal_abs_of_isFinite (isFinite_of_toVal_coe hb)
  rw [fval_of_toVal_coe ha] at ha'
  rw [fval_of_toVal_coe hb] at hb'
  obtain ⟨sv, hs, hs1⟩ := addCeiling_ge ha' hb' 64
  obtain ⟨tv, ht, ht1⟩ := mulUp_spec (W := 64) (by norm_num) (toVal_ofAzNat_ofNat 193) hs (a := 193) (b := |av| + |bv|)
    (by norm_num) (by norm_num) (by positivity) hs1
  obtain ⟨g1, g2, hg1, hg2, k1, k2⟩ := gamma_ends ht hw
  refine ⟨_, _, rounds_tinyEnd ha hb ha hg1 hNpos, rounds_tinyEnd ha hb ha hg2 hNpos, ?_, ?_⟩
  · have := (abs_le.mp hG).1
    simp only at this
    linarith
  · have := (abs_le.mp hG).2
    simp only at this
    linarith

/-- **The bracket of `Im Γ(a + ib)` next to the pole at `0`**: `(−b + |z|² k)/|z|²` for `k = b/32` and `k = 97b`. -/
def cgamTinyIm (a b : AzBigExpFloat) : Roundable × Roundable :=
  (fun P M => sumQuotPrecRound [-b, exactMul (exactMul a a) (b <<< AzInt.ofInt (-5)), exactMul (exactMul b b) (b <<< AzInt.ofInt (-5))]
      [exactMul a a, exactMul b b] P M,
    fun P M => sumQuotPrecRound [-b, exactMul (exactMul a a) (exactMul (ofAzNat (AzNat.ofNat 97)) b),
      exactMul (exactMul b b) (exactMul (ofAzNat (AzNat.ofNat 97)) b)] [exactMul a a, exactMul b b] P M)

theorem toVal_shift_neg {b : AzBigExpFloat} {bv : ℝ} (hb : b.toVal = some (bv : EReal)) (k : ℕ) :
    (b <<< AzInt.ofInt (-(k : ℤ))).toVal = some ((bv / 2 ^ k : ℝ) : EReal) := by
  rw [toVal_shiftLeft_of_toVal hb, AzInt.toInt_ofInt, zpow_neg, zpow_natCast, div_eq_mul_inv]

theorem cgamTinyIm_spec {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal)) (hb : b.toVal = some (bv : EReal))
    (hb0 : 0 < bv) (hta : isTiny17 a = true) (htb : isTiny17 b = true) :
    IsBracket (cgamTinyIm a b) (Complex.Gamma ⟨av, bv⟩).im := by
  have hza := isTiny17_spec ha hta
  have hzb := isTiny17_spec hb htb
  obtain ⟨hz0, hnz, hnpos, hN, hNpos⟩ := tiny_facts av hb0
  obtain ⟨h1, h2⟩ := CGamma.im_gamma_tiny (z := ⟨av, bv⟩) (by linarith) hb0
  rw [hN] at h1 h2
  have hlo := toVal_shift_neg hb 5
  have hhi := toVal_exactMul_coe (toVal_ofAzNat_ofNat 97) hb
  refine ⟨_, _, rounds_tinyEnd ha hb (toVal_neg_of_coe hb) hlo hNpos, rounds_tinyEnd ha hb (toVal_neg_of_coe hb) hhi hNpos, ?_, ?_⟩
  · simp only at h1
    have : bv / 2 ^ 5 < bv / 16 := by norm_num; linarith
    rw [neg_div]
    linarith
  · simp only at h2
    rw [neg_div]
    push_cast
    linarith

/-! ### The poles at `−1` and `−2` -/

/-- The enclosures of `Re Γ(ib)` and of `Im Γ(ib) + 1/b` for a tiny `b > 0`: `−γ ± 192 b` and `[b/16, 97b]`. -/
def cgamPoleParts (b : AzBigExpFloat) (w : ℕ) : Encl × Encl :=
  (((subPrecRound (-(eulerGammaBracket w).2) (mulUp 64 (ofAzNat (AzNat.ofNat 192)) b) w .Floor).1,
      (addPrecRound (-(eulerGammaBracket w).1) (mulUp 64 (ofAzNat (AzNat.ofNat 192)) b) w .Ceiling).1),
    (b <<< AzInt.ofInt (-4), exactMul (ofAzNat (AzNat.ofNat 97)) b))

theorem cgamPoleParts_spec {b : AzBigExpFloat} {bv : ℝ} (hb : b.toVal = some (bv : EReal)) (hb0 : 0 < bv)
    (htb : isTiny17 b = true) {w : ℕ} (hw : 64 ≤ w) :
    IsEncl (cgamPoleParts b w).1 (Complex.Gamma (bv * I)).re ∧
      IsEncl (cgamPoleParts b w).2 ((Complex.Gamma (bv * I)).im + 1 / bv) := by
  have hzb := isTiny17_spec hb htb
  rw [abs_of_pos hb0] at hzb
  set z : ℂ := (bv : ℂ) * I with hz
  have hz0 : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hb0.ne') Complex.I_ne_zero
  have hn : ‖z‖ = bv := by rw [hz, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb0]
  have hre : z.re = 0 := by simp [hz]
  have him : z.im = bv := by simp [hz]
  have hG := CGamma.re_gamma_tiny hz0 (by rw [hn]; linarith)
  rw [hre, zero_div, sub_zero, hn] at hG
  obtain ⟨h1, h2⟩ := CGamma.im_gamma_tiny (z := z) (by rw [hn]; linarith) (by rw [him]; exact hb0)
  rw [him, hn, show bv / bv ^ 2 = 1 / bv by field_simp] at h1 h2
  obtain ⟨tv, ht, ht1⟩ := mulUp_spec (W := 64) (by norm_num) (toVal_ofAzNat_ofNat 192) hb (a := 192) (b := bv)
    (by norm_num) (by norm_num) hb0.le le_rfl
  obtain ⟨g1, g2, hg1, hg2, k1, k2⟩ := gamma_ends ht hw
  have hG' := abs_le.mp hG
  have h16 : bv / 2 ^ 4 = bv / 16 := by norm_num
  refine ⟨⟨g1, g2, hg1, hg2, by linarith, by linarith⟩, ⟨bv / 2 ^ 4, 97 * bv, toVal_shift_neg hb 4, ?_, by rw [h16]; exact h1, h2⟩⟩
  have := toVal_exactMul_coe (toVal_ofAzNat_ofNat 97) hb
  rw [show (97 : ℝ) = ((97 : ℕ) : ℝ) by norm_num]
  exact this

/-- **The bracket of `Im Γ(−1 + ib)`**: `(1 + E)/b` with `E = −(b h_i + b² h_r + b²)/(1 + b²)`, `h_r = Re Γ(ib)`,
`h_i = Im Γ(ib) + 1/b`. -/
def cgamPole1 (b : AzBigExpFloat) (w : ℕ) : Roundable × Roundable :=
  AzComplexBigExpFloat.sumDivBracket [one] b
    (negE (divE w (addE w (addE w (enclMulAny w (ptEncl b) (cgamPoleParts b w).2)
        (enclMulAny w (ptEncl (exactMul b b)) (cgamPoleParts b w).1)) (ptEncl (exactMul b b)))
      (Encl.add w (Encl.exact one) (Encl.exact (exactMul b b))))) w

theorem isBracket_sumDiv {l : List AzBigExpFloat} {u : ℝ} (hl : ListV l u) {d : AzBigExpFloat} {D : ℝ} (hd : d.toVal = some (D : EReal))
    (hD : 0 < D) {E : Encl} {x : ℝ} {W : ℕ} (hW : 64 ≤ W) (hE : IsEncl E x) :
    IsBracket (AzComplexBigExpFloat.sumDivBracket l d E W) ((u + x) / D) := by
  obtain ⟨δ, hE'⟩ := isEnclW_of_isEncl hE
  obtain ⟨lv, hv, h1, h2, h3, h4, -⟩ := sumDivBracket_spec hl.1 hd hD hW hE'
  rw [hl.2] at h3 h4
  exact ⟨lv, hv, h1, h2, h3, h4⟩

theorem cgamPole1_spec {b : AzBigExpFloat} {bv : ℝ} (hb : b.toVal = some (bv : EReal)) (hb0 : 0 < bv)
    (htb : isTiny17 b = true) {w : ℕ} (hw : 64 ≤ w) : IsBracket (cgamPole1 b w) (Complex.Gamma (-1 + bv * I)).im := by
  have : NeZero w := ⟨by omega⟩
  have hw0 : w ≠ 0 := by omega
  obtain ⟨hr, hi⟩ := cgamPoleParts_spec hb hb0 htb hw
  have hb2 := toVal_exactMul_coe hb hb
  have hden : IsEnclPos (Encl.add w (Encl.exact one) (Encl.exact (exactMul b b))) (1 + bv * bv) :=
    (isEnclPos_exact toVal_one' one_pos).add (w := w) (by omega) ⟨_, _, hb2, hb2, mul_self_nonneg bv, le_rfl, le_rfl⟩
  have hnum := addE_isEncl hw (addE_isEncl hw (enclMulAny_spec (ptEncl_spec hb) hi hw0) (enclMulAny_spec (ptEncl_spec hb2) hr hw0))
    (ptEncl_spec hb2)
  have hE := isEncl_neg (divEncl_isEncl (A := fun _ => addE w (addE w (enclMulAny w (ptEncl b) (cgamPoleParts b w).2)
    (enclMulAny w (ptEncl (exactMul b b)) (cgamPoleParts b w).1)) (ptEncl (exactMul b b)))
    (B := fun _ => Encl.add w (Encl.exact one) (Encl.exact (exactMul b b))) hw hnum hden)
  have := isBracket_sumDiv (ListV.single toVal_one') hb hb0 hw hE
  have e : (Complex.Gamma (-1 + bv * I)).im = (1 + -((bv * ((Complex.Gamma (bv * I)).im + 1 / bv)
      + bv * bv * (Complex.Gamma (bv * I)).re + bv * bv) / (1 + bv * bv))) / bv := by
    rw [CGamma.im_gamma_neg_one hb0.ne']; ring
  rw [e]
  exact this

/-- **The bracket of `Im Γ(−2 + ib)`**: `(−1 + E)/(2b)` with `E = (7b² + b⁴ + 2 b h_i (2 − b²) + 6 b² h_r)/(4 + 5b² + b⁴)`. -/
def cgamPole2 (b : AzBigExpFloat) (w : ℕ) : Roundable × Roundable :=
  AzComplexBigExpFloat.sumDivBracket [-one] (b <<< AzInt.ofInt 1)
    (divE w
      (addE w (addE w (sumEncl [exactMul (ofAzNat (AzNat.ofNat 7)) (exactMul b b), exactMul (exactMul b b) (exactMul b b)] w)
          (enclMulAny w (enclMulAny w (ptEncl (b <<< AzInt.ofInt 1)) (cgamPoleParts b w).2)
            (sumEncl [ofAzNat (AzNat.ofNat 2), -(exactMul b b)] w)))
        (enclMulAny w (ptEncl (exactMul (ofAzNat (AzNat.ofNat 6)) (exactMul b b))) (cgamPoleParts b w).1))
      (Encl.add w (Encl.add w (Encl.exact (ofAzNat (AzNat.ofNat 4))) (Encl.exact (exactMul (ofAzNat (AzNat.ofNat 5)) (exactMul b b))))
        (Encl.exact (exactMul (exactMul b b) (exactMul b b))))) w

theorem cgamPole2_spec {b : AzBigExpFloat} {bv : ℝ} (hb : b.toVal = some (bv : EReal)) (hb0 : 0 < bv)
    (htb : isTiny17 b = true) {w : ℕ} (hw : 64 ≤ w) : IsBracket (cgamPole2 b w) (Complex.Gamma (-2 + bv * I)).im := by
  have : NeZero w := ⟨by omega⟩
  have hw0 : w ≠ 0 := by omega
  obtain ⟨hr, hi⟩ := cgamPoleParts_spec hb hb0 htb hw
  have hb2 := toVal_exactMul_coe hb hb
  have hb4 := toVal_exactMul_coe hb2 hb2
  have h2b : (b <<< AzInt.ofInt 1).toVal = some ((bv * 2 : ℝ) : EReal) := by
    rw [toVal_shiftLeft_of_toVal hb, AzInt.toInt_ofInt]; norm_num
  have h7 := toVal_exactMul_coe (toVal_ofAzNat_ofNat 7) hb2
  have h6 := toVal_exactMul_coe (toVal_ofAzNat_ofNat 6) hb2
  have h5 := toVal_exactMul_coe (toVal_ofAzNat_ofNat 5) hb2
  have hpoly := (ListV.cons h7 (ListV.single hb4)).isEncl (w := w) hw0
  have h2m := (ListV.cons (toVal_ofAzNat_ofNat 2) (ListV.single (toVal_neg_of_coe hb2))).isEncl (w := w) hw0
  have hden : IsEnclPos (Encl.add w (Encl.add w (Encl.exact (ofAzNat (AzNat.ofNat 4)))
      (Encl.exact (exactMul (ofAzNat (AzNat.ofNat 5)) (exactMul b b)))) (Encl.exact (exactMul (exactMul b b) (exactMul b b))))
      (((4 : ℕ) : ℝ) + ((5 : ℕ) : ℝ) * (bv * bv) + bv * bv * (bv * bv)) :=
    ((isEnclPos_exact (toVal_ofAzNat_ofNat 4) (by norm_num)).add (w := w) (by omega)
      ⟨_, _, h5, h5, by positivity, le_rfl, le_rfl⟩).add (w := w) (by omega) ⟨_, _, hb4, hb4, by positivity, le_rfl, le_rfl⟩
  have hnum := addE_isEncl hw (addE_isEncl hw hpoly (enclMulAny_spec (enclMulAny_spec (ptEncl_spec h2b) hi hw0) h2m hw0))
    (enclMulAny_spec (ptEncl_spec h6) hr hw0)
  have hE := divEncl_isEncl (A := fun _ => addE w (addE w (sumEncl [exactMul (ofAzNat (AzNat.ofNat 7)) (exactMul b b),
      exactMul (exactMul b b) (exactMul b b)] w)
    (enclMulAny w (enclMulAny w (ptEncl (b <<< AzInt.ofInt 1)) (cgamPoleParts b w).2)
      (sumEncl [ofAzNat (AzNat.ofNat 2), -(exactMul b b)] w)))
    (enclMulAny w (ptEncl (exactMul (ofAzNat (AzNat.ofNat 6)) (exactMul b b))) (cgamPoleParts b w).1))
    (B := fun _ => Encl.add w (Encl.add w (Encl.exact (ofAzNat (AzNat.ofNat 4)))
      (Encl.exact (exactMul (ofAzNat (AzNat.ofNat 5)) (exactMul b b)))) (Encl.exact (exactMul (exactMul b b) (exactMul b b)))) hw hnum hden
  have := isBracket_sumDiv (ListV.single (toVal_neg_of_coe toVal_one')) h2b (by linarith) hw hE
  have e : (Complex.Gamma (-2 + bv * I)).im = (-1 + (((7 : ℕ) : ℝ) * (bv * bv) + bv * bv * (bv * bv)
      + bv * 2 * ((Complex.Gamma (bv * I)).im + 1 / bv) * (((2 : ℕ) : ℝ) + -(bv * bv)) + ((6 : ℕ) : ℝ) * (bv * bv)
        * (Complex.Gamma (bv * I)).re) / (((4 : ℕ) : ℝ) + ((5 : ℕ) : ℝ) * (bv * bv) + bv * bv * (bv * bv))) / (bv * 2) := by
    rw [CGamma.im_gamma_neg_two hb0.ne']; push_cast; ring
  rw [e]
  exact this

/-! ### The bracket of the loop -/

/-- The special bracket at the working precision `w`, if `a + ib` is one of the arguments that have one. -/
def cgamNear? (im : Bool) (a b : AzBigExpFloat) (w : ℕ) : Option (Roundable × Roundable) :=
  if isTiny17 b then
    if isTiny17 a then some (if im then cgamTinyIm a b else cgamTinyRe a b w)
    else if im && eqIEEE a (-one) then some (cgamPole1 b w)
    else if im && eqIEEE a (-(ofAzNat (AzNat.ofNat 2))) then some (cgamPole2 b w)
    else none
  else none

theorem eq_of_eqIEEE {a c : AzBigExpFloat} {av cv : ℝ} (ha : a.toVal = some (av : EReal)) (hc : c.toVal = some (cv : EReal))
    (h : eqIEEE a c = true) : av = cv := by
  obtain ⟨v, h1, h2⟩ := (eqIEEE_iff a c).mp h
  rw [ha] at h1
  rw [hc] at h2
  have := h1.trans h2.symm
  exact_mod_cast Option.some.inj this

theorem cgamNear?_spec {im : Bool} {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) (hb0 : 0 < bv) {w : ℕ} (hw : 64 ≤ w) {q : Roundable × Roundable}
    (h : cgamNear? im a b w = some q) : IsBracket q (partC im (Complex.Gamma ⟨av, bv⟩)) := by
  unfold cgamNear? at h
  by_cases htb : isTiny17 b = true
  swap
  · rw [ite_eq_right htb] at h
    exact absurd h (by simp)
  rw [ite_eq_left htb] at h
  by_cases hta : isTiny17 a = true
  · rw [ite_eq_left hta] at h
    rw [← Option.some.inj h]
    cases im
    · exact cgamTinyRe_spec ha hb hb0 hta htb hw
    · exact cgamTinyIm_spec ha hb hb0 hta htb
  rw [ite_eq_right hta] at h
  by_cases h1 : (im && eqIEEE a (-one)) = true
  · rw [ite_eq_left h1] at h
    rw [← Option.some.inj h]
    rw [Bool.and_eq_true] at h1
    obtain ⟨rfl, h1⟩ := h1
    have hav : av = -1 := eq_of_eqIEEE ha (toVal_neg_of_coe toVal_one') h1
    have hz : (⟨av, bv⟩ : ℂ) = -1 + bv * I := by apply Complex.ext <;> simp [hav]
    rw [hz]
    exact cgamPole1_spec hb hb0 htb hw
  rw [ite_eq_right h1] at h
  by_cases h2 : (im && eqIEEE a (-(ofAzNat (AzNat.ofNat 2)))) = true
  · rw [ite_eq_left h2] at h
    rw [← Option.some.inj h]
    rw [Bool.and_eq_true] at h2
    obtain ⟨rfl, h2⟩ := h2
    have hav : av = -((2 : ℕ) : ℝ) := eq_of_eqIEEE ha (toVal_neg_of_coe (toVal_ofAzNat_ofNat 2)) h2
    have hz : (⟨av, bv⟩ : ℂ) = -2 + bv * I := by apply Complex.ext <;> simp [hav]
    rw [hz]
    exact cgamPole2_spec hb hb0 htb hw
  · rw [ite_eq_right h2] at h
    exact absurd h (by simp)

/-- **The bracket of a part of `Γ(a + ib)`**, `b > 0`, at the working precision `w`: the special one if it decides the rounding, else
that of the enclosure `cgamBox`. -/
def cgamApprox (im : Bool) (a b : AzBigExpFloat) (p : ℕ) (mode : RoundingMode) (w : ℕ) : Roundable × Roundable :=
  firstBracket p mode [fun _ => cgamNear? im a b w,
    fun _ => (cgamBox a b w).map fun q => listApprox [] (fun _ => CEncl.part im q) w]

theorem cgamApprox_spec {im : Bool} {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) (hb0 : 0 < bv) {p : ℕ} {mode : RoundingMode} {w : ℕ} (hw : 64 ≤ w)
    (h : (roundingPossible (cgamApprox im a b p mode w).1 (cgamApprox im a b p mode w).2 p mode).isSome = true) :
    IsBracket (cgamApprox im a b p mode w) (partC im (Complex.Gamma ⟨av, bv⟩)) := by
  refine firstBracket_spec (fun f hf q hq => ?_) h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact cgamNear?_spec ha hb hb0 hw hq
  · obtain ⟨box, hbox, rfl⟩ := Option.map_eq_some_iff.mp hq
    have hC := cgamBox_spec ha hb hb0 hw hbox
    refine isBracket_listApprox_nil (A := fun _ => CEncl.part im box) hw ?_
    cases im
    · exact hC.1
    · exact hC.2

end Azurite.AzBigExpFloat
