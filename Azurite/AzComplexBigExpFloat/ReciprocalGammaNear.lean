/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.ReciprocalGammaBracket
public import Azurite.AzComplexBigExpFloat.GammaNear
public import Azurite.Theory.Transcendental.ReciprocalGammaNear

@[expose] public section

/-!
# The reciprocal of the complex gamma function next to short numbers

As for `Γ` (`GammaNear.lean`), the enclosure `crgamBox` does not decide the rounding of a part that is extremely close to a number with a
short binary expansion.  For `1/Γ(a + ib)` with a tiny `b > 0` this happens in three places, and there the difference is enclosed
(`Theory/Transcendental/ReciprocalGammaNear.lean`); each bracket is a short number plus an enclosure of the difference (`listApprox`):

* **Next to the zero at `0`** (`crgamTiny`), for `|a|, |b| < 2^(−17)`: `1/Γ(z) = z + γz² + c₃z³` up to `2^17 |z|⁴`, with
  `c₃ = γ²/2 − π²/12`, so the real part is `a` plus an enclosure of `γ(a² − b²) + c₃(a³ − 3ab²)`, and the imaginary part is `b` plus one
  of `2γab + c₃(3a²b − b³)`.  The third term decides the imaginary part on the imaginary axis.
* **`a = −m`, the imaginary part** (`crgamNegIm`): `(−1)^m b (m! + b² x)`.
* **`a = 1, 2, 3`, the real part** (`crgamPosRe`): `(m! + b² x)/∏_{j=1}^m (j² + b²)` for `a = m + 1`, next to `1`, `1`, `1/2`.  From
  `a = 4` on `1/(a−1)!` is not a short number.

Here `x = α + m! σ + b² α σ + β τ`, where `∏_{j=1}^m (j − ib) = (m! + b² α) − i b β` (the enclosures `crgamChain` follow the recurrence
of the product) and `1/Γ(1 + ib) = (1 + b² σ) + i b τ` with `σ = −c₃` and `τ = γ` up to `2^17 b`.

`crgamApprox` tries the special bracket first and the enclosure `crgamBox` if that does not decide (`crgamApprox_spec`).
-/

namespace Azurite.AzBigExpFloat

open Complex (I)
open Finset

/-! ### The constants -/

/-- The enclosure of Euler's constant `γ`. -/
def gammaE (w : ℕ) : Encl := eulerGammaBracket w

theorem gammaE_spec {w : ℕ} (hw : 64 ≤ w) : IsEncl (gammaE w) Real.eulerMascheroniConstant := by
  obtain ⟨lo, hi, hlo, hhi, h1, h2⟩ := eulerGammaBracket_spec hw
  exact ⟨lo, hi, hlo, hhi, h1.le, h2⟩

/-- The enclosure of `c₃ = γ²/2 − π²/12`. -/
def c3E (w : ℕ) : Encl :=
  subE w (enclMulAny w (ptEncl halfF) (enclMulAny w (gammaE w) (gammaE w)))
    (divE w (enclMulAny w (Encl.pi w) (Encl.pi w)) (Encl.exact (ofAzNat (AzNat.ofNat 12))))

theorem c3E_spec {w : ℕ} (hw : 64 ≤ w) : IsEncl (c3E w) CGamma.recipC3 := by
  have hw0 : w ≠ 0 := by omega
  have hg := gammaE_spec hw
  have hπ := (enclosesPos_pi hw).encloses0.encloses
  have h := subE_isEncl hw (enclMulAny_spec (ptEncl_spec toVal_halfF) (enclMulAny_spec hg hg hw0) hw0)
    (divEncl_isEncl (A := fun _ => enclMulAny w (Encl.pi w) (Encl.pi w)) (B := fun _ => Encl.exact (ofAzNat (AzNat.ofNat 12))) hw
      (enclMulAny_spec hπ hπ hw0) (isEnclPos_exact (toVal_ofAzNat_ofNat 12) (by norm_num)))
  have e : CGamma.recipC3 = 1 / 2 * (Real.eulerMascheroniConstant * Real.eulerMascheroniConstant) - Real.pi * Real.pi / ((12 : ℕ) : ℝ) := by
    unfold CGamma.recipC3; push_cast; ring
  rw [e]
  exact h

/-- The enclosure `[−t, t]`. -/
def pmE (t : AzBigExpFloat) : Encl := (-t, t)

theorem pmE_spec {t : AzBigExpFloat} {tv ρ : ℝ} (ht : t.toVal = some (tv : EReal)) (h : |ρ| ≤ tv) : IsEncl (pmE t) ρ :=
  ⟨-tv, tv, toVal_neg_of_coe ht, ht, (abs_le.mp h).1, (abs_le.mp h).2⟩

/-! ### Next to the zero at `0` -/

/-- An upper bound of `2^17 (|a| + |b|)⁴`. -/
def crgamTinyT (a b : AzBigExpFloat) : AzBigExpFloat :=
  mulUp 64 (ofAzNat (AzNat.ofNat 131072))
    (mulUp 64 (mulUp 64 (addPrecRound a.abs b.abs 64 .Ceiling).1 (addPrecRound a.abs b.abs 64 .Ceiling).1)
      (mulUp 64 (addPrecRound a.abs b.abs 64 .Ceiling).1 (addPrecRound a.abs b.abs 64 .Ceiling).1))

/-- The enclosure of the difference of a part of `1/Γ(a + ib)` and that part of `a + ib`, next to `0`. -/
def crgamTinyE (im : Bool) (a b : AzBigExpFloat) (w : ℕ) : Encl :=
  addE w
    (addE w
      (enclMulAny w (gammaE w)
        (if im then ptEncl (exactMul (ofAzNat (AzNat.ofNat 2)) (exactMul a b)) else sumEncl [exactMul a a, -(exactMul b b)] w))
      (enclMulAny w (c3E w)
        (if im then sumEncl [exactMul (ofAzNat (AzNat.ofNat 3)) (exactMul (exactMul a a) b), -(exactMul (exactMul b b) b)] w
          else sumEncl [exactMul (exactMul a a) a, -(exactMul (ofAzNat (AzNat.ofNat 3)) (exactMul a (exactMul b b)))] w)))
    (pmE (crgamTinyT a b))

/-- **The bracket of a part of `1/Γ(a + ib)` next to `0`**: that part of `a + ib` plus `crgamTinyE`. -/
def crgamTiny (im : Bool) (a b : AzBigExpFloat) (w : ℕ) : Roundable × Roundable :=
  listApprox [if im then b else a] (fun _ => crgamTinyE im a b w) w

theorem crgamTinyT_spec {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal)) (hb : b.toVal = some (bv : EReal)) :
    ∃ tv : ℝ, (crgamTinyT a b).toVal = some (tv : EReal) ∧ 131072 * (|av| + |bv|) ^ 4 ≤ tv := by
  have h64 : NeZero 64 := ⟨by norm_num⟩
  have ha' := toVal_abs_of_isFinite (isFinite_of_toVal_coe ha)
  have hb' := toVal_abs_of_isFinite (isFinite_of_toVal_coe hb)
  rw [fval_of_toVal_coe ha] at ha'
  rw [fval_of_toVal_coe hb] at hb'
  obtain ⟨sv, hs, hs1⟩ := addCeiling_ge ha' hb' 64
  have hS0 : 0 ≤ |av| + |bv| := by positivity
  obtain ⟨s2, hs2, k2⟩ := mulUp_spec (W := 64) (by norm_num) hs hs hS0 hs1 hS0 hs1
  have hS2 : 0 ≤ (|av| + |bv|) * (|av| + |bv|) := by positivity
  obtain ⟨s4, hs4, k4⟩ := mulUp_spec (W := 64) (by norm_num) hs2 hs2 hS2 k2 hS2 k2
  obtain ⟨tv, ht, kt⟩ := mulUp_spec (W := 64) (by norm_num) (toVal_ofAzNat_ofNat 131072) hs4 (a := 131072)
    (b := (|av| + |bv|) * (|av| + |bv|) * ((|av| + |bv|) * (|av| + |bv|))) (by norm_num) (by norm_num) (by positivity) k4
  exact ⟨tv, ht, by rw [show (|av| + |bv|) ^ 4 = (|av| + |bv|) * (|av| + |bv|) * ((|av| + |bv|) * (|av| + |bv|)) by ring]; exact kt⟩

theorem crgamTiny_spec (im : Bool) {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) (hta : isTiny17 a = true) (htb : isTiny17 b = true) {w : ℕ} (hw : 64 ≤ w) :
    IsBracket (crgamTiny im a b w) (partC im (Complex.Gamma ⟨av, bv⟩)⁻¹) := by
  have hw0 : w ≠ 0 := by omega
  have hza := isTiny17_spec ha hta
  have hzb := isTiny17_spec hb htb
  have hnz : ‖(⟨av, bv⟩ : ℂ)‖ ≤ |av| + |bv| := by simpa using Complex.norm_le_abs_re_add_abs_im (⟨av, bv⟩ : ℂ)
  have hn0 := norm_nonneg (⟨av, bv⟩ : ℂ)
  obtain ⟨tv, ht, kt⟩ := crgamTinyT_spec ha hb
  have hT : 131072 * ‖(⟨av, bv⟩ : ℂ)‖ ^ 4 ≤ tv :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn0 hnz 4) (by norm_num)) kt
  have hg := gammaE_spec hw
  have hc := c3E_spec hw
  have ha2 := toVal_exactMul_coe ha ha
  have hb2 := toVal_exactMul_coe hb hb
  unfold crgamTiny crgamTinyE
  cases im
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine isBracket_listApprox_encl (isFinite_of_toVal_coe ha) ?_ hw
    rw [fval_of_toVal_coe ha]
    have hm2 := (ListV.cons ha2 (ListV.single (toVal_neg_of_coe hb2))).isEncl (w := w) hw0
    have hm3 := (ListV.cons (toVal_exactMul_coe ha2 ha)
      (ListV.single (toVal_neg_of_coe (toVal_exactMul_coe (toVal_ofAzNat_ofNat 3) (toVal_exactMul_coe ha hb2))))).isEncl (w := w) hw0
    have hR := CGamma.re_recip_gamma_tiny (a := av) (b := bv) (by linarith)
    have h := addE_isEncl hw (addE_isEncl hw (enclMulAny_spec hg hm2 hw0) (enclMulAny_spec hc hm3 hw0)) (pmE_spec ht (hR.trans hT))
    have e : partC false (Complex.Gamma ⟨av, bv⟩)⁻¹ - av = Real.eulerMascheroniConstant * (av * av + -(bv * bv))
        + CGamma.recipC3 * (av * av * av + -(((3 : ℕ) : ℝ) * (av * (bv * bv))))
        + ((Complex.Gamma ⟨av, bv⟩)⁻¹.re - av - (Real.eulerMascheroniConstant * (av ^ 2 - bv ^ 2)
          + CGamma.recipC3 * (av ^ 3 - 3 * av * bv ^ 2))) := by
      simp only [partC, Bool.false_eq_true, ↓reduceIte]; push_cast; ring
    rw [e]
    exact h
  · simp only [↓reduceIte]
    refine isBracket_listApprox_encl (isFinite_of_toVal_coe hb) ?_ hw
    rw [fval_of_toVal_coe hb]
    have hm2 := ptEncl_spec (toVal_exactMul_coe (toVal_ofAzNat_ofNat 2) (toVal_exactMul_coe ha hb))
    have hm3 := (ListV.cons (toVal_exactMul_coe (toVal_ofAzNat_ofNat 3) (toVal_exactMul_coe ha2 hb))
      (ListV.single (toVal_neg_of_coe (toVal_exactMul_coe hb2 hb)))).isEncl (w := w) hw0
    have hR := CGamma.im_recip_gamma_tiny (a := av) (b := bv) (by linarith)
    have h := addE_isEncl hw (addE_isEncl hw (enclMulAny_spec hg hm2 hw0) (enclMulAny_spec hc hm3 hw0)) (pmE_spec ht (hR.trans hT))
    have e : partC true (Complex.Gamma ⟨av, bv⟩)⁻¹ - bv = Real.eulerMascheroniConstant * (((2 : ℕ) : ℝ) * (av * bv))
        + CGamma.recipC3 * (((3 : ℕ) : ℝ) * (av * av * bv) + -(bv * bv * bv))
        + ((Complex.Gamma ⟨av, bv⟩)⁻¹.im - bv - (Real.eulerMascheroniConstant * (2 * av * bv)
          + CGamma.recipC3 * (3 * av ^ 2 * bv - bv ^ 3))) := by
      simp only [partC, ↓reduceIte]; push_cast; ring
    rw [e]
    exact h

/-! ### The integers -/

/-- The enclosures of `α_m` and `β_m` with `∏_{j=1}^m (j − ib) = (m! + b² α_m) − i b β_m`, and `m!`; `b2` is `b²`. -/
def crgamChain (w : ℕ) (b2 : AzBigExpFloat) : ℕ → Encl × Encl × AzNat
  | 0 => (ptEncl zero, ptEncl zero, AzNat.ofNat 1)
  | m + 1 =>
    ((subE w (enclMulAny w (ptEncl (ofAzNat (AzNat.ofNat (m + 1)))) (crgamChain w b2 m).1) (crgamChain w b2 m).2.1,
      addE w (addE w (enclMulAny w (ptEncl (ofAzNat (AzNat.ofNat (m + 1)))) (crgamChain w b2 m).2.1)
        (ptEncl (ofAzNat (crgamChain w b2 m).2.2))) (enclMulAny w (ptEncl b2) (crgamChain w b2 m).1),
      (crgamChain w b2 m).2.2 * AzNat.ofNat (m + 1)))

theorem crgamChain_spec {w : ℕ} (hw : 64 ≤ w) {b2 : AzBigExpFloat} {bv : ℝ} (hb2 : b2.toVal = some ((bv * bv : ℝ) : EReal)) (m : ℕ) :
    IsEncl (crgamChain w b2 m).1 (CGamma.recipChain bv m).1 ∧ IsEncl (crgamChain w b2 m).2.1 (CGamma.recipChain bv m).2 ∧
      (crgamChain w b2 m).2.2.toNat = m.factorial := by
  have hw0 : w ≠ 0 := by omega
  induction m with
  | zero => exact ⟨ptEncl_spec toVal_zero_real, ptEncl_spec toVal_zero_real, by simp [crgamChain]⟩
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hk := ptEncl_spec (toVal_ofAzNat_ofNat (m + 1))
    have hF : IsEncl (ptEncl (ofAzNat (crgamChain w b2 m).2.2)) ((m.factorial : ℕ) : ℝ) := by
      have := ptEncl_spec (toVal_ofAzNat (crgamChain w b2 m).2.2)
      rwa [h3] at this
    refine ⟨?_, ?_, ?_⟩
    · have h := subE_isEncl hw (enclMulAny_spec hk h1 hw0) h2
      have e : (CGamma.recipChain bv (m + 1)).1 = ((m + 1 : ℕ) : ℝ) * (CGamma.recipChain bv m).1 - (CGamma.recipChain bv m).2 := by
        rw [CGamma.recipChain]; push_cast; ring
      rw [e]
      exact h
    · have h := addE_isEncl hw (addE_isEncl hw (enclMulAny_spec hk h2 hw0) hF) (enclMulAny_spec (ptEncl_spec hb2) h1 hw0)
      have e : (CGamma.recipChain bv (m + 1)).2 = ((m + 1 : ℕ) : ℝ) * (CGamma.recipChain bv m).2 + ((m.factorial : ℕ) : ℝ)
          + bv * bv * (CGamma.recipChain bv m).1 := by
        rw [CGamma.recipChain]; push_cast; ring
      rw [e]
      exact h
    · show ((crgamChain w b2 m).2.2 * AzNat.ofNat (m + 1)).toNat = (m + 1).factorial
      rw [AzNat.toNat_mul, h3, AzNat.toNat_ofNat, Nat.factorial_succ, Nat.mul_comm]

/-- **The enclosure of `x`** with `Re (∏_{j=1}^m (j − ib) / Γ(1 + ib)) = m! + b² x`, and `m!`. -/
def crgamIntX (w : ℕ) (b : AzBigExpFloat) (m : ℕ) : Encl × AzNat :=
  let c := crgamChain w (exactMul b b) m
  let t := pmE (mulUp 64 (ofAzNat (AzNat.ofNat 131072)) b)
  let σ := addE w (negE (c3E w)) t
  (addE w (addE w (addE w c.1 (enclMulAny w (ptEncl (ofAzNat c.2.2)) σ)) (enclMulAny w (ptEncl (exactMul b b)) (enclMulAny w c.1 σ)))
    (enclMulAny w c.2.1 (addE w (gammaE w) t)), c.2.2)

theorem crgamIntX_spec {b : AzBigExpFloat} {bv : ℝ} (hb : b.toVal = some (bv : EReal)) (hb0 : 0 < bv) (htb : isTiny17 b = true)
    {w : ℕ} (hw : 64 ≤ w) (m : ℕ) :
    ∃ x : ℝ, IsEncl (crgamIntX w b m).1 x ∧ (crgamIntX w b m).2.toNat = m.factorial ∧
      (Complex.Gamma (-(m : ℂ) + bv * I))⁻¹.im = (-1) ^ m * bv * (m.factorial + bv ^ 2 * x) ∧
      (Complex.Gamma (1 + (m : ℂ) + bv * I))⁻¹.re * ∏ j ∈ range m, (((j : ℝ) + 1) ^ 2 + bv ^ 2) = m.factorial + bv ^ 2 * x := by
  have hw0 : w ≠ 0 := by omega
  have hzb := isTiny17_spec hb htb
  rw [abs_of_pos hb0] at hzb
  have hb2 := toVal_exactMul_coe hb hb
  obtain ⟨σ, τ, hσ, hτ, hall⟩ := CGamma.recip_gamma_int_parts hb0.ne' (by rw [abs_of_pos hb0]; linarith)
  rw [abs_of_pos hb0] at hσ hτ
  obtain ⟨h1, h2, h3⟩ := crgamChain_spec hw hb2 m
  obtain ⟨tv, ht, kt⟩ := mulUp_spec (W := 64) (by norm_num) (toVal_ofAzNat_ofNat 131072) hb (a := 131072) (b := bv)
    (by norm_num) (by norm_num) hb0.le le_rfl
  have hσE : IsEncl (addE w (negE (c3E w)) (pmE (mulUp 64 (ofAzNat (AzNat.ofNat 131072)) b))) σ := by
    have := addE_isEncl hw (isEncl_neg (c3E_spec hw)) (pmE_spec ht (hσ.trans kt))
    rwa [show -CGamma.recipC3 + (σ + CGamma.recipC3) = σ by ring] at this
  have hτE : IsEncl (addE w (gammaE w) (pmE (mulUp 64 (ofAzNat (AzNat.ofNat 131072)) b))) τ := by
    have := addE_isEncl hw (gammaE_spec hw) (pmE_spec ht (hτ.trans kt))
    rwa [show Real.eulerMascheroniConstant + (τ - Real.eulerMascheroniConstant) = τ by ring] at this
  have hF : IsEncl (ptEncl (ofAzNat (crgamChain w (exactMul b b) m).2.2)) ((m.factorial : ℕ) : ℝ) := by
    have := ptEncl_spec (toVal_ofAzNat (crgamChain w (exactMul b b) m).2.2)
    rwa [h3] at this
  have hX := addE_isEncl hw (addE_isEncl hw (addE_isEncl hw h1 (enclMulAny_spec hF hσE hw0))
    (enclMulAny_spec (ptEncl_spec hb2) (enclMulAny_spec h1 hσE hw0) hw0)) (enclMulAny_spec h2 hτE hw0)
  obtain ⟨k1, k2⟩ := hall m
  refine ⟨_, hX, h3, ?_, ?_⟩
  · rw [k1]; ring
  · rw [k2]; ring

/-- **The bracket of `Im (1/Γ(−m + ib))`**: `(−1)^m m! b` plus an enclosure of `(−1)^m b³ x`. -/
def crgamNegIm (b : AzBigExpFloat) (m : ℕ) (w : ℕ) : Roundable × Roundable :=
  listApprox [exactMul (ofAzNat (crgamIntX w b m).2) (if m % 2 = 1 then -b else b)]
    (fun _ => enclMulAny w (ptEncl (exactMul (exactMul b b) (if m % 2 = 1 then -b else b))) (crgamIntX w b m).1) w

theorem crgamNegIm_spec {b : AzBigExpFloat} {bv : ℝ} (hb : b.toVal = some (bv : EReal)) (hb0 : 0 < bv) (htb : isTiny17 b = true)
    {w : ℕ} (hw : 64 ≤ w) (m : ℕ) : IsBracket (crgamNegIm b m w) (Complex.Gamma (-(m : ℂ) + bv * I))⁻¹.im := by
  have hw0 : w ≠ 0 := by omega
  obtain ⟨x, hX, hF, k1, -⟩ := crgamIntX_spec hb hb0 htb hw m
  have hs : (if m % 2 = 1 then -b else b).toVal = some ((((-1) ^ m * bv : ℝ) : ℝ) : EReal) := by
    rcases Nat.even_or_odd m with he | ho
    · rw [ite_eq_right (by have := Nat.even_iff.mp he; omega), he.neg_one_pow, one_mul]; exact hb
    · rw [ite_eq_left (Nat.odd_iff.mp ho), ho.neg_one_pow, neg_one_mul]; exact toVal_neg_of_coe hb
  have hc := toVal_exactMul_coe (toVal_ofAzNat (crgamIntX w b m).2) hs
  rw [hF] at hc
  unfold crgamNegIm
  refine isBracket_listApprox_encl (isFinite_of_toVal_coe hc) ?_ hw
  rw [fval_of_toVal_coe hc]
  have h := enclMulAny_spec (ptEncl_spec (toVal_exactMul_coe (toVal_exactMul_coe hb hb) hs)) hX hw0
  have e : (Complex.Gamma (-(m : ℂ) + bv * I))⁻¹.im - ((m.factorial : ℕ) : ℝ) * ((-1) ^ m * bv) = bv * bv * ((-1) ^ m * bv) * x := by
    rw [k1]; ring
  rw [e]
  exact h

/-- The short number, the numerator and the denominator for the real part at `a = m + 1`, `m ≤ 2`: the real part is
`c + b² N/D`. -/
def crgamPosParts (w : ℕ) (b2 : AzBigExpFloat) (X : Encl) (m : ℕ) : AzBigExpFloat × Encl × Encl :=
  match m with
  | 0 => (one, X, Encl.exact one)
  | 1 => (one, subE w X (ptEncl one), Encl.add w (Encl.exact one) (Encl.exact b2))
  | _ => (halfF, subE w (enclMulAny w (ptEncl (ofAzNat (AzNat.ofNat 2))) X) (sumEncl [ofAzNat (AzNat.ofNat 5), b2] w),
      Encl.add w (Encl.add w (Encl.exact (ofAzNat (AzNat.ofNat 8))) (Encl.exact (exactMul (ofAzNat (AzNat.ofNat 10)) b2)))
        (Encl.exact (exactMul (ofAzNat (AzNat.ofNat 2)) (exactMul b2 b2))))

/-- **The bracket of `Re (1/Γ(m + 1 + ib))`** for `m ≤ 2`: the short number `1`, `1` or `1/2` plus an enclosure of the difference. -/
def crgamPosRe (b : AzBigExpFloat) (m : ℕ) (w : ℕ) : Roundable × Roundable :=
  listApprox [(crgamPosParts w (exactMul b b) (crgamIntX w b m).1 m).1]
    (fun _ => divE w (enclMulAny w (ptEncl (exactMul b b)) (crgamPosParts w (exactMul b b) (crgamIntX w b m).1 m).2.1)
      (crgamPosParts w (exactMul b b) (crgamIntX w b m).1 m).2.2) w

theorem crgamPosRe_spec {b : AzBigExpFloat} {bv : ℝ} (hb : b.toVal = some (bv : EReal)) (hb0 : 0 < bv) (htb : isTiny17 b = true)
    {w : ℕ} (hw : 64 ≤ w) {m : ℕ} (hm : m ≤ 2) : IsBracket (crgamPosRe b m w) (Complex.Gamma (1 + (m : ℂ) + bv * I))⁻¹.re := by
  have : NeZero w := ⟨by omega⟩
  have hw0 : w ≠ 0 := by omega
  obtain ⟨x, hX, -, -, k2⟩ := crgamIntX_spec hb hb0 htb hw m
  have hb2 := toVal_exactMul_coe hb hb
  have hbb : 0 < bv * bv := mul_pos hb0 hb0
  -- the three cases give a short number `c`, and enclosures of `n` and of `d > 0` with `value = c + b² n/d`
  obtain ⟨cv, n, d, hc, hN, hD, hval⟩ : ∃ cv n d : ℝ,
      (crgamPosParts w (exactMul b b) (crgamIntX w b m).1 m).1.toVal = some (cv : EReal) ∧
      IsEncl (crgamPosParts w (exactMul b b) (crgamIntX w b m).1 m).2.1 n ∧
      IsEnclPos (crgamPosParts w (exactMul b b) (crgamIntX w b m).1 m).2.2 d ∧
      (Complex.Gamma (1 + (m : ℂ) + bv * I))⁻¹.re - cv = bv * bv * n / d := by
    obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    · refine ⟨1, x, 1, toVal_one', hX, isEnclPos_exact toVal_one' one_pos, ?_⟩
      simp only [range_zero, prod_empty, mul_one, Nat.factorial_zero, Nat.cast_one] at k2
      rw [k2]; ring
    · have hd : IsEnclPos (Encl.add w (Encl.exact one) (Encl.exact (exactMul b b))) (1 + bv * bv) :=
        (isEnclPos_exact toVal_one' one_pos).add (w := w) (by omega) ⟨_, _, hb2, hb2, hbb.le, le_rfl, le_rfl⟩
      refine ⟨1, x - 1, 1 + bv * bv, toVal_one', subE_isEncl hw hX (ptEncl_spec toVal_one'), hd, ?_⟩
      set G := (Complex.Gamma (1 + ((1 : ℕ) : ℂ) + bv * I))⁻¹.re with hG
      simp only [range_one, prod_singleton, CharP.cast_eq_zero, zero_add, one_pow, Nat.factorial_one, Nat.cast_one] at k2
      have hd0 : (1 : ℝ) + bv * bv ≠ 0 := by positivity
      have hv : G = (1 + bv ^ 2 * x) / (1 + bv * bv) := by
        rw [eq_div_iff hd0, ← k2]; ring
      rw [hv]
      field_simp
      ring
    · have h10 := toVal_exactMul_coe (toVal_ofAzNat_ofNat 10) hb2
      have h2b := toVal_exactMul_coe (toVal_ofAzNat_ofNat 2) (toVal_exactMul_coe hb2 hb2)
      have hd : IsEnclPos (Encl.add w (Encl.add w (Encl.exact (ofAzNat (AzNat.ofNat 8)))
          (Encl.exact (exactMul (ofAzNat (AzNat.ofNat 10)) (exactMul b b))))
          (Encl.exact (exactMul (ofAzNat (AzNat.ofNat 2)) (exactMul (exactMul b b) (exactMul b b)))))
          (((8 : ℕ) : ℝ) + ((10 : ℕ) : ℝ) * (bv * bv) + ((2 : ℕ) : ℝ) * (bv * bv * (bv * bv))) :=
        ((isEnclPos_exact (toVal_ofAzNat_ofNat 8) (by norm_num)).add (w := w) (by omega)
          ⟨_, _, h10, h10, by positivity, le_rfl, le_rfl⟩).add (w := w) (by omega) ⟨_, _, h2b, h2b, by positivity, le_rfl, le_rfl⟩
      have h5 := (ListV.cons (toVal_ofAzNat_ofNat 5) (ListV.single hb2)).isEncl (w := w) hw0
      refine ⟨1 / 2, ((2 : ℕ) : ℝ) * x - (((5 : ℕ) : ℝ) + bv * bv), _, toVal_halfF,
        subE_isEncl hw (enclMulAny_spec (ptEncl_spec (toVal_ofAzNat_ofNat 2)) hX hw0) h5, hd, ?_⟩
      set G := (Complex.Gamma (1 + ((2 : ℕ) : ℂ) + bv * I))⁻¹.re with hG
      simp only [prod_range_succ, range_zero, prod_empty, one_mul, CharP.cast_eq_zero, zero_add, one_pow, Nat.cast_one,
        Nat.factorial] at k2
      have hd0 : ((1 : ℝ) + bv ^ 2) * ((1 + 1) ^ 2 + bv ^ 2) ≠ 0 := by positivity
      have hv : G = (((2 : ℕ) : ℝ) + bv ^ 2 * x) / ((1 + bv ^ 2) * ((1 + 1) ^ 2 + bv ^ 2)) := by
        rw [eq_div_iff hd0, ← k2]
      rw [hv]
      push_cast
      field_simp
      ring
  unfold crgamPosRe
  refine isBracket_listApprox_encl (isFinite_of_toVal_coe hc) ?_ hw
  rw [fval_of_toVal_coe hc, hval]
  exact divEncl_isEncl (A := fun _ => enclMulAny w (ptEncl (exactMul b b)) (crgamPosParts w (exactMul b b) (crgamIntX w b m).1 m).2.1)
    (B := fun _ => (crgamPosParts w (exactMul b b) (crgamIntX w b m).1 m).2.2) hw (enclMulAny_spec (ptEncl_spec hb2) hN hw0) hD

/-! ### The bracket of the loop -/

/-- The special bracket at the working precision `w`, if `a + ib` is one of the arguments that have one. -/
def crgamNear? (im : Bool) (a b : AzBigExpFloat) (p w : ℕ) : Option (Roundable × Roundable) :=
  if isTiny17 b then
    if isTiny17 a then some (crgamTiny im a b w)
    else if im then
      if isInteger a && lt a zero && le (-(ofAzNat (AzNat.ofNat (gammaIntBound p)))) a then
        some (crgamNegIm b (truncToAzInt a).abs.toNat w)
      else none
    else if eqIEEE a one then some (crgamPosRe b 0 w)
    else if eqIEEE a (ofAzNat (AzNat.ofNat 2)) then some (crgamPosRe b 1 w)
    else if eqIEEE a (ofAzNat (AzNat.ofNat 3)) then some (crgamPosRe b 2 w)
    else none
  else none

theorem crgamNear?_spec {im : Bool} {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) (hb0 : 0 < bv) {p w : ℕ} (hw : 64 ≤ w) {q : Roundable × Roundable}
    (h : crgamNear? im a b p w = some q) : IsBracket q (partC im (Complex.Gamma ⟨av, bv⟩)⁻¹) := by
  unfold crgamNear? at h
  by_cases htb : isTiny17 b = true
  swap
  · rw [ite_eq_right htb] at h
    exact absurd h (by simp)
  rw [ite_eq_left htb] at h
  by_cases hta : isTiny17 a = true
  · rw [ite_eq_left hta] at h
    rw [← Option.some.inj h]
    exact crgamTiny_spec im ha hb hta htb hw
  rw [ite_eq_right hta] at h
  cases im
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    have key : ∀ (m : ℕ), m ≤ 2 → av = ((m + 1 : ℕ) : ℝ) →
        IsBracket (crgamPosRe b m w) (partC false (Complex.Gamma ⟨av, bv⟩)⁻¹) := fun m hm hav => by
      have hz : (⟨av, bv⟩ : ℂ) = 1 + (m : ℂ) + bv * I := by apply Complex.ext <;> simp [hav]; ring
      rw [hz]
      simpa [partC] using crgamPosRe_spec hb hb0 htb hw hm
    by_cases h1 : eqIEEE a one = true
    · rw [ite_eq_left h1] at h
      rw [← Option.some.inj h]
      exact key 0 (by norm_num) (by rw [eq_of_eqIEEE ha toVal_one' h1]; norm_num)
    rw [ite_eq_right h1] at h
    by_cases h2 : eqIEEE a (ofAzNat (AzNat.ofNat 2)) = true
    · rw [ite_eq_left h2] at h
      rw [← Option.some.inj h]
      exact key 1 (by norm_num) (by rw [eq_of_eqIEEE ha (toVal_ofAzNat_ofNat 2) h2])
    rw [ite_eq_right h2] at h
    by_cases h3 : eqIEEE a (ofAzNat (AzNat.ofNat 3)) = true
    · rw [ite_eq_left h3] at h
      rw [← Option.some.inj h]
      exact key 2 (by norm_num) (by rw [eq_of_eqIEEE ha (toVal_ofAzNat_ofNat 3) h3])
    · rw [ite_eq_right h3] at h
      exact absurd h (by simp)
  · simp only [↓reduceIte] at h
    by_cases hc : (isInteger a && lt a zero && le (-(ofAzNat (AzNat.ofNat (gammaIntBound p)))) a) = true
    · rw [ite_eq_left hc] at h
      rw [← Option.some.inj h]
      rw [Bool.and_eq_true, Bool.and_eq_true] at hc
      obtain ⟨⟨hint, hneg⟩, -⟩ := hc
      have hav0 : av < 0 := (lt_eq_true_iff ha toVal_zero_real).mp hneg
      have hm := truncToAzInt_abs_of_int ha hint
      rw [abs_of_neg hav0] at hm
      have hz : (⟨av, bv⟩ : ℂ) = -(((truncToAzInt a).abs.toNat : ℕ) : ℂ) + bv * I := by
        apply Complex.ext
        · simp only [Complex.add_re, Complex.neg_re, Complex.natCast_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
            mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          linarith
        · simp
      rw [hz]
      simpa [partC] using crgamNegIm_spec hb hb0 htb hw (truncToAzInt a).abs.toNat
    · rw [ite_eq_right hc] at h
      exact absurd h (by simp)

/-- **The bracket of a part of `1/Γ(a + ib)`**, `b > 0`, at the working precision `w`: the special one if it decides the rounding, else
that of the enclosure `crgamBox`. -/
def crgamApprox (im : Bool) (a b : AzBigExpFloat) (p : ℕ) (mode : RoundingMode) (w : ℕ) : Roundable × Roundable :=
  firstBracket p mode [fun _ => crgamNear? im a b p w,
    fun _ => (crgamBox a b w).map fun q => listApprox [] (fun _ => CEncl.part im q) w]

theorem crgamApprox_spec {im : Bool} {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) (hb0 : 0 < bv) {p : ℕ} {mode : RoundingMode} {w : ℕ} (hw : 64 ≤ w)
    (h : (roundingPossible (crgamApprox im a b p mode w).1 (crgamApprox im a b p mode w).2 p mode).isSome = true) :
    IsBracket (crgamApprox im a b p mode w) (partC im (Complex.Gamma ⟨av, bv⟩)⁻¹) := by
  refine firstBracket_spec (fun f hf q hq => ?_) h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact crgamNear?_spec ha hb hb0 hw hq
  · obtain ⟨box, hbox, rfl⟩ := Option.map_eq_some_iff.mp hq
    have hC := crgamBox_spec ha hb hbox
    refine isBracket_listApprox_nil (A := fun _ => CEncl.part im box) hw ?_
    cases im
    · exact hC.1
    · exact hC.2

end Azurite.AzBigExpFloat
