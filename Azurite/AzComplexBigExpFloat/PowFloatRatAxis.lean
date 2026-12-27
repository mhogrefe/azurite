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

public import Azurite.AzComplexBigExpFloat.PowRatFloat
public import Azurite.AzComplexBigExpFloat.PowAxisGen

@[expose] public section

/-!
# Brackets of `z ^ w` for a float `z` next to an axis and a Gaussian rational `w`

Let `z = i^k (s + ti)` as in `PowAxis.lean`, with `t` small compared with `s`, and `c = ln s + i kπ/2`.  Then

  `z ^ w = P e^E`,  `P = e^(wc)`,  `E = w (λ + iδ)`,  `λ = ln |s + ti| − ln s`,  `δ = arg (s + ti)`.

`P` is the power `(i^k s) ^ w` of a Gaussian rational, or the conjugate of `(−s) ^ w̄` for `k = −2`.  If a part of `P` is a
rational number `e` (`exactPart?`), the part of `z ^ w` is extremely close to it:

  `part (z ^ w) = e + part (P (e^E − 1))`,

and the second term is enclosed with a small error relative to its size (`axisRatAlt`), as in `PowRatFloat.lean`.  So
`(−8 + εi) ^ (1/3)`, whose real part is `1 + √3 ε/24`, is rounded at once for `ε = 2^(−10^22)`.  Only the validity of the
bracket is claimed (`axisRatBracket_spec`).
-/

namespace Azurite

open AzBigExpFloat Filter Topology
open AzComplexBigExpFloat hiding one isZero

variable {a b s t : AzBigExpFloat}

/-- The negative. -/
def RatPow.neg (e : RatPow) : RatPow := { e with q := -e.q }

theorem RatPow.real_neg (e : RatPow) : e.neg.real = -e.real := by
  rw [RatPow.real_eq, RatPow.real_eq]
  show (((-e.q).toRat : ℚ) : ℝ) * partOf e.sn (e.r.toComplex ^ e.h) * 2 ^ e.s = _
  rw [AzRat.toRat_neg]
  push_cast
  ring

/-- The enclosures of the two parts of `w (λ + iδ)`, where `λ = ln |s + ti| − ln s` and `δ = arg (s + ti)`. -/
def axisExpo (p : ℕ) (s t : AzBigExpFloat) (w : AzGaussianRat) : (ℕ → Encl) × (ℕ → Encl) :=
  (linEncl (ofAzInt w.num.re) (-ofAzInt w.num.im) (ofAzNat w.den) (axisLnEncl p s t) (argEncl s t),
    linEncl (ofAzInt w.num.im) (ofAzInt w.num.re) (ofAzNat w.den) (axisLnEncl p s t) (argEncl s t))

theorem axisExpo_eCv (p : ℕ) (hs : s.isFinite = true) (ht : t.isFinite = true) (h0 : 0 < fval s) (w : AzGaussianRat) :
    ECv (axisExpo p s t w).1 (w.toComplex.re * (Real.log ‖(⟨fval s, fval t⟩ : ℂ)‖ - Real.log (fval s))
        - w.toComplex.im * Complex.arg ⟨fval s, fval t⟩) ∧
      ECv (axisExpo p s t w).2 (w.toComplex.im * (Real.log ‖(⟨fval s, fval t⟩ : ℂ)‖ - Real.log (fval s))
        + w.toComplex.re * Complex.arg ⟨fval s, fval t⟩) := by
  have hL := axisLnEncl_eCv p hs ht h0
  have hA := argEncl_eCv hs ht (Or.inl h0.ne')
  have hu := toVal_ofAzInt w.num.re
  have hv := toVal_ofAzInt w.num.im
  have hd := toVal_ofAzNat w.den
  have hD := den_pos w
  constructor
  · have h := ECv.lin hu (toVal_neg_of_coe hv) hd hD hL hA
    unfold axisExpo
    convert h using 1
    rw [toComplex_re_eq, toComplex_im_eq]
    field_simp
    ring
  · have h := ECv.lin hv hu hd hD hL hA
    unfold axisExpo
    convert h using 1
    rw [toComplex_re_eq, toComplex_im_eq]
    field_simp

theorem axisPoint_gauss {k : ℤ} (hk : k = 0 ∨ k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2) (hs : s.isFinite = true)
    (hs0 : 0 < fval s) : (gaussOf (axisPoint k s).1 (axisPoint k s).2).toComplex
      = Complex.exp ((Real.log (fval s) : ℂ) + (((if k = -2 then 2 else k : ℤ) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨f1, f2, e⟩ := axisPoint_spec hk hs hs0
  rw [toComplex_gaussOf f1 f2, ← e]
  unfold cval
  apply Complex.ext <;> simp

theorem axisPoint_gauss_ne_zero {k : ℤ} (hk : k = 0 ∨ k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2)
    (h : s.isPositive = true ∧ s.isFinite = true) : (gaussOf (axisPoint k s).1 (axisPoint k s).2).toComplex ≠ 0 := by
  rw [axisPoint_gauss hk h.2 (fval_pos_of_isPositive h.1 h.2)]
  exact Complex.exp_ne_zero _

/-- A part of `e^(wc)` is that of the power of a Gaussian rational, up to the sign. -/
theorem partOf_exp_axis {k : ℤ} (hk : k = 0 ∨ k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2)
    (h : s.isPositive = true ∧ s.isFinite = true) (w : AzGaussianRat) (sn : Bool) :
    partOf sn (Complex.exp (((Real.log (fval s) : ℂ) + ((k * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) * w.toComplex))
      = (if decide (k = -2) && sn then -1 else 1) * partOf sn ((gaussOf (axisPoint k s).1 (axisPoint k s).2).toComplex
        ^ (if decide (k = -2) then w.conj else w).toComplex) := by
  have hs := fval_pos_of_isPositive h.1 h.2
  have hz0 := axisPoint_gauss hk h.2 hs
  have h0 := axisPoint_gauss_ne_zero hk h
  set z0 := gaussOf (axisPoint k s).1 (axisPoint k s).2
  have hlog0 : Complex.log z0.toComplex = (Real.log (fval s) : ℂ)
      + (((if k = -2 then 2 else k : ℤ) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
    rw [hz0]
    apply Complex.log_exp
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_add, add_zero]
      rcases hk with h' | h' | h' | h' | h' <;> rw [h'] <;> norm_num <;> linarith [Real.pi_pos]
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_add, add_zero]
      rcases hk with h' | h' | h' | h' | h' <;> rw [h'] <;> norm_num <;> linarith [Real.pi_pos]
  rw [Complex.cpow_def_of_ne_zero h0, hlog0]
  by_cases hk2 : k = -2
  · rw [decide_eq_true hk2, ite_eq_left rfl, toComplex_conj, hk2, ite_eq_left rfl]
    have e3 : ((Real.log (fval s) : ℂ) + ((((-2 : ℤ) : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) * w.toComplex
        = (starRingEnd ℂ) (((Real.log (fval s) : ℂ) + ((((2 : ℤ) : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I)
          * (starRingEnd ℂ) w.toComplex) := by
      rw [map_mul, Complex.conj_conj, map_add, Complex.conj_ofReal, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    rw [e3, Complex.exp_conj]
    unfold partOf
    cases sn <;> simp
  · rw [decide_eq_false hk2, ite_eq_right Bool.false_ne_true, ite_eq_right hk2]
    simp

/-- The exact part of `e^(wc)`, `c = ln s + i kπ/2`, next to which the power of `z = i^k (s + ti)` is, if there is one, and the
enclosures of the difference. -/
def axisRatAltAt (sn : Bool) (p : ℕ) (k : ℤ) (s t : AzBigExpFloat) (hk : k = 0 ∨ k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2)
    (h : s.isPositive = true ∧ s.isFinite = true) (w : AzGaussianRat) : Option (RatPow × (ℕ → Encl)) :=
  let cj := decide (k = -2)
  let w' := if cj then w.conj else w
  let z0 := gaussOf (axisPoint k s).1 (axisPoint k s).2
  (exactPart? sn z0 (axisPoint_gauss_ne_zero hk h) w').map fun e =>
    (if cj && sn then e.neg else e,
      linEncl (if cj && sn then -one else one) (if sn || cj then one else -one) one
        (mulEncl (baseEncl sn z0 (axisPoint_gauss_ne_zero hk h) w').2 (baseEncl sn z0 (axisPoint_gauss_ne_zero hk h) w').1
          (expReM1Encl (axisExpo p s t w)))
        (mulEncl (baseEncl (!sn) z0 (axisPoint_gauss_ne_zero hk h) w').2
          (baseEncl (!sn) z0 (axisPoint_gauss_ne_zero hk h) w').1 (expImEncl (axisExpo p s t w))))

theorem axisRatAltAt_spec (sn : Bool) (p : ℕ) {k : ℤ} (hk : k = 0 ∨ k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2)
    (h : s.isPositive = true ∧ s.isFinite = true) (htf : t.isFinite = true) (w : AzGaussianRat) {z : ℂ} (hz : z ≠ 0)
    (hlog : Complex.log z = Complex.log (cval s t) + ((k * (Real.pi / 2) : ℝ) : ℂ) * Complex.I)
    {r : RatPow × (ℕ → Encl)} (hr : axisRatAltAt sn p k s t hk h w = some r) :
    ∃ x : ℝ, ECv r.2 x ∧ r.1.real + x = partOf sn (z ^ w.toComplex) := by
  unfold axisRatAltAt at hr
  dsimp only at hr
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hr
  have hs := fval_pos_of_isPositive h.1 h.2
  have hsf := h.2
  have h0 := axisPoint_gauss_ne_zero hk h
  set cj := decide (k = -2) with hcj
  set w' := if cj then w.conj else w with hw'
  set z0 := gaussOf (axisPoint k s).1 (axisPoint k s).2
  have ec : ∀ x y : AzBigExpFloat, (⟨fval x, fval y⟩ : ℂ) = cval x y := fun x y => by
    unfold cval; apply Complex.ext <;> simp
  have hζ : cval s t ≠ 0 := fun h' => by
    have := congrArg Complex.re h'
    simp [cval] at this
    linarith
  -- the exponent
  obtain ⟨hX, hY⟩ := axisExpo_eCv p hsf htf hs w
  rw [ec s t] at hX hY
  set Λ := Real.log ‖cval s t‖ - Real.log (fval s) with hΛ
  set δ := Complex.arg (cval s t) with hδ
  set X := w.toComplex.re * Λ - w.toComplex.im * δ with hXd
  set Y := w.toComplex.im * Λ + w.toComplex.re * δ with hYd
  set c : ℂ := (Real.log (fval s) : ℂ) + ((k * (Real.pi / 2) : ℝ) : ℂ) * Complex.I with hc
  set P := Complex.exp (c * w.toComplex) with hP
  have hpow : z ^ w.toComplex = P * Complex.exp ⟨X, Y⟩ := by
    rw [Complex.cpow_def_of_ne_zero hz, hlog, hP, ← Complex.exp_add]
    congr 1
    have hl : Complex.log (cval s t) = (Real.log (fval s) : ℂ) + ⟨Λ, δ⟩ := by
      apply Complex.ext
      · rw [Complex.log_re, hΛ]; simp
      · rw [Complex.log_im, hδ]; simp
    rw [hl, hc]
    have e2 : (⟨Λ, δ⟩ : ℂ) * w.toComplex = ⟨X, Y⟩ := by
      apply Complex.ext
      · rw [Complex.mul_re, hXd]; ring
      · rw [Complex.mul_im, hYd]; ring
    rw [← e2]
    ring
  -- the factor `P`
  have hQ : ∀ sn', partOf sn' P = (if cj && sn' then -1 else 1) * partOf sn' (z0.toComplex ^ w'.toComplex) :=
    partOf_exp_axis hk h w
  -- the enclosures
  have hS : ECv (expImEncl (axisExpo p s t w)) (Real.exp X * Real.sin Y) := hX.exp.prod (Real.exp_pos X).le hY.sin
  have hC : ECv (expReM1Encl (axisExpo p s t w)) (Real.exp X * Real.cos Y - 1) := by
    have h := ECv.lin toVal_one' toVal_one' toVal_one' one_pos (hX.exp.prod (Real.exp_pos X).le hY.cosM1) hX.expM1
    unfold expReM1Encl
    convert h using 1
    ring
  obtain ⟨a1, a2⟩ := baseEncl_spec sn h0 w'
  obtain ⟨b1, b2⟩ := baseEncl_spec (!sn) h0 w'
  have hσ1 : (if cj && sn then -one else one : AzBigExpFloat).toVal
      = some (((if cj && sn then -1 else 1 : ℝ)) : EReal) := by
    split_ifs
    · exact toVal_neg_of_coe toVal_one'
    · exact toVal_one'
  have hσ2 : (if sn || cj then one else -one : AzBigExpFloat).toVal
      = some (((if sn || cj then 1 else -1 : ℝ)) : EReal) := by
    split_ifs
    · exact toVal_one'
    · exact toVal_neg_of_coe toVal_one'
  have hA := ECv.lin hσ1 hσ2 toVal_one' one_pos (a1.mul hC _ a2) (b1.mul hS _ b2)
  refine ⟨_, hA, ?_⟩
  have hex := exactPart?_spec sn h0 w'
  rw [he] at hex
  dsimp only at hex
  have hreal : (if (cj && sn) = true then e.neg else e).real
      = (if cj && sn then -1 else 1) * partOf sn (z0.toComplex ^ w'.toComplex) := by
    split_ifs
    · rw [RatPow.real_neg, hex]; ring
    · rw [← hex]; ring
  rw [hreal, hpow]
  have h1 := hQ sn
  have h2 := hQ (!sn)
  generalize partOf sn (z0.toComplex ^ w'.toComplex) = α at h1 ⊢
  generalize partOf (!sn) (z0.toComplex ^ w'.toComplex) = β at h2 ⊢
  unfold partOf at h1 h2 ⊢
  cases sn <;> rcases Bool.eq_false_or_eq_true cj with hcc | hcc <;>
    simp only [hcc, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true,
      Bool.and_self, Bool.or_false, Bool.or_true, Bool.or_self, Complex.mul_re, Complex.mul_im, Complex.exp_re,
      Complex.exp_im] at h1 h2 ⊢ <;>
    rw [h1, h2] <;> ring

theorem axisRot_of_positive (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h : (axisRot a b).2.1.isPositive = true ∧ (axisRot a b).2.1.isFinite = true) : cval a b ≠ 0 ∧
      (axisRot a b).2.2.isFinite = true ∧ Complex.log (cval a b)
        = Complex.log (cval (axisRot a b).2.1 (axisRot a b).2.2) + (((axisRot a b).1 * (Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
  have hs := fval_pos_of_isPositive h.1 h.2
  have hab : fval a ≠ 0 ∨ fval b ≠ 0 := by
    by_contra hc
    push Not at hc
    unfold axisRot at hs
    have fa := fval_of_toVal_coe (toVal_neg_of_coe (toVal_of_isFinite ha))
    have fb := fval_of_toVal_coe (toVal_neg_of_coe (toVal_of_isFinite hb))
    split_ifs at hs <;> simp only [fa, fb, hc.1, hc.2, neg_zero, lt_self_iff_false] at hs
  exact ⟨cval_ne_zero hab, (axisRot_spec ha hb hs).2⟩

/-- The exact part next to which the power is, if one part of `a + bi` is much smaller than the other. -/
def axisRatAlt (sn : Bool) (p : ℕ) (a b : AzBigExpFloat) (w : AzGaussianRat) : Option (RatPow × (ℕ → Encl)) :=
  if h : ((axisRot a b).2.1.isPositive = true ∧ (axisRot a b).2.1.isFinite = true) ∧
      decide (expOf (axisRot a b).2.2 + AzInt.ofInt 8 ≤ expOf (axisRot a b).2.1) = true then
    axisRatAltAt sn p (axisRot a b).1 (axisRot a b).2.1 (axisRot a b).2.2 (axisRot_cases a b) h.1 w
  else none

theorem axisRatAlt_spec (sn : Bool) (p : ℕ) (ha : a.isFinite = true) (hb : b.isFinite = true) (w : AzGaussianRat)
    {r : RatPow × (ℕ → Encl)} (hr : axisRatAlt sn p a b w = some r) :
    ∃ x : ℝ, ECv r.2 x ∧ r.1.real + x = partOf sn ((⟨fval a, fval b⟩ : ℂ) ^ w.toComplex) := by
  unfold axisRatAlt at hr
  by_cases h : ((axisRot a b).2.1.isPositive = true ∧ (axisRot a b).2.1.isFinite = true) ∧
      decide (expOf (axisRot a b).2.2 + AzInt.ofInt 8 ≤ expOf (axisRot a b).2.1) = true
  swap
  · rw [dite_eq_right h] at hr; exact absurd hr (by simp)
  rw [dite_eq_left h] at hr
  obtain ⟨hab, htf, hlog⟩ := axisRot_of_positive ha hb h.1
  have ec : (⟨fval a, fval b⟩ : ℂ) = cval a b := by
    unfold cval; apply Complex.ext <;> simp
  rw [ec]
  exact axisRatAltAt_spec sn p (axisRot_cases a b) h.1 htf w hab hlog hr

/-- The bracket next to an axis. -/
def axisRatBracket (sn : Bool) (p : ℕ) (a b : AzBigExpFloat) (w : AzGaussianRat) (W : ℕ) : Option (Roundable × Roundable) :=
  (axisRatAlt sn p a b w).map fun x => ratApprox x.1 x.2 W

theorem axisRatBracket_spec (sn : Bool) (p : ℕ) (ha : a.isFinite = true) (hb : b.isFinite = true) (w : AzGaussianRat)
    (W : ℕ) (hW : 64 ≤ W) (q : Roundable × Roundable) (hq : axisRatBracket sn p a b w W = some q) :
    IsBracket q (partOf sn ((⟨fval a, fval b⟩ : ℂ) ^ w.toComplex)) := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hq
  obtain ⟨y, hy, hxy⟩ := axisRatAlt_spec sn p ha hb w hx
  obtain ⟨ε, -, hD⟩ := hy
  rw [← hxy]
  exact ratApprox_spec x.1 (hD W hW) hW

end Azurite
