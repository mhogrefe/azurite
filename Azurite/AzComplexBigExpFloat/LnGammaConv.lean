/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.LnGammaAxis

@[expose] public section

/-!
# The enclosure of the logarithm of the complex gamma function converges

`clgamBox_conv`: for finite floats `a` and `b > 0` the enclosure `clgamBox a b w` is found from some working precision on, and its
widths tend to `0`.  With the soundness of the brackets this gives the completeness of the loop (`Equiv/LnGamma.lean`).

The families of enclosures are those of `Γ` (`GammaConv.lean`): `CoreFam.pre` gives the enclosure of Stirling's logarithm with a
width that tends to `0`, and rising products with relative widths that tend to `0`.  What is new:

* `clgamRising_at`: **the count of quarter turns never fails** once the relative widths `ρ` of the partial products are at most
  `1/16`.  The invariant is `|Im Q| ≤ Re Q + 2ρ |Q|` for `Q = P (−i)^m`: a factor of the closed first quadrant keeps
  `Im Q' + Re Q' ≥ −2ρ |Q'|`, the test of the turn decides `Im Q' ≤ Re Q' + 2ρ |Q'|` or `Re Q' < Im Q'`, and in both cases the part
  that must be positive is at least `7/16 |Q'|`.
* `RC.cNorm_lencl`, `turnsArg_w`, `argQ1_at`: the widths of the modulus and of the arguments.
* `clgamDirect_at`, `CoreFam.lbox_direct`, `CoreFam.lbox_refl`: the two cases of the enclosure.
-/

namespace Azurite.AzBigExpFloat

open Finset Filter Topology
open Complex (I)

/-! ### Rotations and the modulus -/

theorem rotC_cw {p : CEncl} {z : ℂ} {ε : ℝ} (h : CW p z ε) (m : ℕ) : CW (rotC m p) (z * (-I) ^ m) ε := by
  have e : (-I : ℂ) ^ m = (-I) ^ (m % 4) := by
    conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, neg_I_pow_four, one_pow, one_mul]
  have hlt : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [e]
  unfold rotC
  generalize m % 4 = r at hlt
  interval_cases r
  · simpa using h
  · exact ⟨by simpa using h.2, by simpa using h.1.negE⟩
  · have e2 : (-I : ℂ) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
    rw [e2]
    exact ⟨by simpa using h.1.negE, by simpa using h.2.negE⟩
  · have e3 : (-I : ℂ) ^ 3 = I := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, neg_sq, Complex.I_sq]; ring
    rw [e3]
    exact ⟨by simpa using h.2.negE, by simpa using h.1⟩

theorem norm_mul_neg_I_pow (z : ℂ) (m : ℕ) : ‖z * (-I) ^ m‖ = ‖z‖ := by simp

theorem mul_neg_I_re (z : ℂ) : (z * -I).re = z.im := by simp

theorem mul_neg_I_im (z : ℂ) : (z * -I).im = -z.re := by simp

/-- **The squared modulus has a small relative width.** -/
theorem RC.cNorm_lencl {V : ℕ} {q : CEncl} {z : ℂ} {r : ℝ} (hV : V ≠ 0) (hu : (1 / 2 : ℝ) ^ V ≤ 1 / 512) (hq : RC q z r) (hz : z ≠ 0)
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 64) : LEncl (cNorm V q) (Complex.normSq z) (6 * r + 18 * (1 / 2 : ℝ) ^ V) := by
  have : NeZero V := ⟨hV⟩
  set u := (1 / 2 : ℝ) ^ V with hudef
  have hu0 : (0 : ℝ) ≤ u := by positivity
  set n := ‖z‖ with hn
  have hn0 : 0 < n := norm_pos_iff.mpr hz
  have x1 := Complex.abs_re_le_norm z
  have y1 := Complex.abs_im_le_norm z
  rw [← hn] at x1 y1
  have hrn : 0 ≤ r * n := by positivity
  have mx := AEncl.mulAny hV hq.1 hq.1 (Bx := (1 + r) * n) (By := (1 + r) * n) (by linarith) (by linarith)
  have my := AEncl.mulAny hV hq.2 hq.2 (Bx := (1 + r) * n) (By := (1 + r) * n) (by linarith) (by linarith)
  rw [← hudef] at mx my
  set m := r * n * ((1 + r) * n) + (1 + r) * n * (r * n) + 4 * ((1 + r) * n) * ((1 + r) * n) * u with hm
  have hm0 : 0 ≤ m := by positivity
  have hmle : m ≤ n ^ 2 * (33 / 16 * r + 9 / 2 * u) := by
    have e : m = n ^ 2 * (2 * r * (1 + r) + 4 * (1 + r) ^ 2 * u) := by rw [hm]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : 2 * r * (1 + r) ≤ 33 / 16 * r := by nlinarith
    have h2 : 4 * (1 + r) ^ 2 ≤ 9 / 2 := by nlinarith
    nlinarith
  have hns : z.re * z.re + z.im * z.im = n ^ 2 := by
    rw [hn, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hmn : m ≤ n ^ 2 * (1 / 12) := by
    refine hmle.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith
  have hN := mx.add (w := V) my (B := n ^ 2 + 2 * m) (by rw [hns, abs_of_nonneg (by positivity)]; linarith)
  rw [hns, ← hudef] at hN
  set e := m + m + 4 * (n ^ 2 + 2 * m) * u with he
  have hele : e ≤ n ^ 2 * (33 / 8 * r + 14 * u) := by
    have : 4 * (n ^ 2 + 2 * m) * u ≤ n ^ 2 * (5 * u) := by nlinarith [sq_nonneg n]
    rw [he]; nlinarith
  have he5 : e ≤ n ^ 2 * (1 / 5) := by
    refine hele.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith
  have hn2 : 0 < n ^ 2 := by positivity
  obtain ⟨l, h, hl, hh, h1, h2, h3⟩ := hN
  have hl0 : 0 < l := by nlinarith
  rw [Complex.normSq_eq_norm_sq, ← hn]
  refine ⟨l, h, hl, hh, hl0, h1, h2, ?_⟩
  have h4 : n ^ 2 ≤ 5 / 4 * l := by nlinarith
  have h5 : e ≤ l * (6 * r + 18 * u) := by
    have h6 : n ^ 2 * (33 / 8 * r + 14 * u) ≤ 5 / 4 * l * (33 / 8 * r + 14 * u) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    nlinarith [mul_nonneg hl0.le hr0, mul_nonneg hl0.le hu0]
  have h7 := Real.add_one_le_exp (6 * r + 18 * u)
  nlinarith [mul_le_mul_of_nonneg_left h7 hl0.le]

/-! ### The count of quarter turns -/

/-- A factor of the closed first quadrant: the sum of the parts of the product stays above `−2 ρ |Q| |w|`. -/
theorem track_sum_ge {p q c s rN W : ℝ} (hp : 0 < p) (hq : |q| ≤ p + 2 * rN) (hc : 0 < c) (hs : 0 ≤ s) (hcW : c ≤ W) (hsW : s ≤ W)
    (hrN : 0 ≤ rN) : -(2 * (rN * W)) ≤ (p * s + q * c) + (p * c - q * s) := by
  obtain ⟨q1, q2⟩ := abs_le.mp hq
  rcases le_total s c with h | h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ q + (p + 2 * rN)), mul_nonneg hp.le hs,
      mul_nonneg hrN (by linarith : 0 ≤ W - (c - s))]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ (p + 2 * rN) - q), mul_nonneg hp.le hc.le,
      mul_nonneg hrN (by linarith : 0 ≤ W - (s - c))]

/-- **The count of quarter turns never fails** once the partial products have relative widths `ρ ≤ 1/16`. -/
theorem clgamRising_at {V : ℕ} (hV : 64 ≤ V) {X B : Encl} {x bv ρ : ℝ} (hx : 0 < x) (hb : 0 < bv) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 16) :
    ∀ δ : ℕ, (∀ j ≤ δ, RC (cgamRising V X B j) (∏ i ∈ range j, ((⟨x, bv⟩ : ℂ) + i)) ρ) →
      ∃ m : ℕ, clgamRising V X B δ = some (cgamRising V X B δ, m) ∧
        0 < ((∏ i ∈ range δ, ((⟨x, bv⟩ : ℂ) + i)) * (-I) ^ m).re ∧
        |((∏ i ∈ range δ, ((⟨x, bv⟩ : ℂ) + i)) * (-I) ^ m).im| ≤ ((∏ i ∈ range δ, ((⟨x, bv⟩ : ℂ) + i)) * (-I) ^ m).re
          + 2 * (ρ * ‖∏ i ∈ range δ, ((⟨x, bv⟩ : ℂ) + i)‖)
  | 0, _ => by
    refine ⟨0, rfl, ?_, ?_⟩
    · simp
    · simp only [range_zero, prod_empty, pow_zero, mul_one, Complex.one_im, abs_zero, Complex.one_re, norm_one]
      positivity
  | δ + 1, hRC => by
    obtain ⟨m, hm, hQre, hQim⟩ := clgamRising_at hV hx hb hρ0 hρ δ fun j hj => hRC j (by omega)
    set P : ℂ := ∏ i ∈ range δ, ((⟨x, bv⟩ : ℂ) + i) with hP
    set wv : ℂ := (⟨x, bv⟩ : ℂ) + δ with hwv
    have hprod : ∏ i ∈ range (δ + 1), ((⟨x, bv⟩ : ℂ) + i) = P * wv := prod_range_succ _ _
    have hne := prod_add_ne_zero (x := x) hb.ne' (δ + 1)
    rw [hprod] at hne ⊢
    have hcw := rotC_cw (hRC (δ + 1) le_rfl) m
    rw [hprod] at hcw
    set Q : ℂ := P * (-I) ^ m with hQ
    have hQ' : P * wv * (-I) ^ m = Q * wv := by rw [hQ]; ring
    rw [hQ'] at hcw
    have hc : 0 < wv.re := by
      simp only [hwv, Complex.add_re, Complex.natCast_re]; linarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)]
    have hs : 0 ≤ wv.im := by simp [hwv, hb.le]
    have hnQ : ‖Q‖ = ‖P‖ := norm_mul_neg_I_pow P m
    have hn' : ‖P * wv‖ = ‖P‖ * ‖wv‖ := norm_mul _ _
    have hnpos : 0 < ‖P‖ * ‖wv‖ := by rw [← hn']; exact norm_pos_iff.mpr hne
    have hsum := track_sum_ge (rN := ρ * ‖P‖) (W := ‖wv‖) hQre hQim hc hs
      ((le_abs_self _).trans (Complex.abs_re_le_norm wv)) ((le_abs_self _).trans (Complex.abs_im_le_norm wv)) (by positivity)
    have hre : (Q * wv).re = Q.re * wv.re - Q.im * wv.im := Complex.mul_re _ _
    have him : (Q * wv).im = Q.re * wv.im + Q.im * wv.re := Complex.mul_im _ _
    rw [← him, ← hre] at hsum
    have hnle : ‖P‖ * ‖wv‖ ≤ |(Q * wv).re| + |(Q * wv).im| := by
      have := Complex.norm_le_abs_re_add_abs_im (Q * wv)
      rwa [norm_mul, hnQ] at this
    set t := ρ * (‖P‖ * ‖wv‖) with ht
    have ht0 : 0 ≤ t := by positivity
    have ht16 : t ≤ (‖P‖ * ‖wv‖) / 16 := by rw [ht]; nlinarith
    have hsum' : -(2 * t) ≤ (Q * wv).im + (Q * wv).re := by rw [ht]; linarith
    rw [hn'] at hcw
    change CW _ _ t at hcw
    obtain ⟨l1, h1, hl1, hh1, a1, a2, a3⟩ := hcw.1
    obtain ⟨l2, h2, hl2, hh2, b1, b2, b3⟩ := hcw.2
    have hstep : cgamRising V X B (δ + 1) = cMul V (cgamRising V X B δ) (Encl.add V X (Encl.nat δ), B) := rfl
    rw [clgamRising, hm]
    simp only
    rw [← hstep]
    by_cases c1 : lt (rotC m (cgamRising V X B (δ + 1))).1.2 (rotC m (cgamRising V X B (δ + 1))).2.1 = true
    · have hlt := (lt_eq_true_iff hh1 hl2).mp c1
      have hIpos : (7 / 16 : ℝ) * (‖P‖ * ‖wv‖) ≤ (Q * wv).im := by
        rcases abs_cases (Q * wv).re with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rcases abs_cases (Q * wv).im with ⟨e2, -⟩ | ⟨e2, -⟩ <;>
          rw [e1, e2] at hnle <;> linarith
      have c2 : lt zero (rotC m (cgamRising V X B (δ + 1))).2.1 = true :=
        (lt_eq_true_iff toVal_zero_real hl2).mpr (by linarith)
      rw [ite_eq_left c1, ite_eq_left c2]
      refine ⟨m + 1, rfl, ?_, ?_⟩
      · rw [pow_succ, ← mul_assoc, hQ', mul_neg_I_re]
        linarith
      · rw [pow_succ, ← mul_assoc, hQ', hn', mul_neg_I_im, mul_neg_I_re, abs_neg, abs_le]
        constructor <;> linarith
    · have hge : l2 ≤ h1 := not_lt.mp fun h => c1 ((lt_eq_true_iff hh1 hl2).mpr h)
      have hRpos : (7 / 16 : ℝ) * (‖P‖ * ‖wv‖) ≤ (Q * wv).re := by
        rcases abs_cases (Q * wv).re with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rcases abs_cases (Q * wv).im with ⟨e2, -⟩ | ⟨e2, -⟩ <;>
          rw [e1, e2] at hnle <;> linarith
      have c3 : lt zero (rotC m (cgamRising V X B (δ + 1))).1.1 = true :=
        (lt_eq_true_iff toVal_zero_real hl1).mpr (by linarith)
      rw [ite_eq_right c1, ite_eq_left c3]
      refine ⟨m, rfl, ?_, ?_⟩
      · rw [hQ']; linarith
      · rw [hQ', hn', abs_le]
        constructor <;> linarith

/-- The real part of `Q = P (−i)^m` is at least a quarter of the modulus. -/
theorem track_re_ge {Q : ℂ} {ρ : ℝ} (hρ : ρ ≤ 1 / 16) (h1 : 0 < Q.re) (h2 : |Q.im| ≤ Q.re + 2 * (ρ * ‖Q‖)) :
    ‖Q‖ ≤ 4 * Q.re := by
  have h3 := Complex.norm_le_abs_re_add_abs_im Q
  rw [abs_of_pos h1] at h3
  have h4 : ρ * ‖Q‖ ≤ ‖Q‖ / 16 := by nlinarith [norm_nonneg Q]
  linarith

/-! ### The arguments -/

/-- The arctangent of a quotient whose denominator is at least an eighth of the scale `n`. -/
theorem atanQuot_w {V : ℕ} (hV : 64 ≤ V) {A D : Encl} {xv yv n ε : ℝ} (hA : AEncl A xv ε) (hD : AEncl D yv ε) (hn : 0 < n)
    (hy : n / 8 ≤ yv - ε) (hx : |xv| + ε ≤ 2 * n) :
    AEncl (monoEncl atanPrecRound (Encl.divPos V A D) V) (Real.arctan (xv / yv)) (136 * (ε / n) + 72 * (1 / 2 : ℝ) ^ V) := by
  have : NeZero V := ⟨by omega⟩
  have hdiv := AEncl.divPos (W := V) hA hD (m := n / 8) (Ba := 2 * n) (by positivity) hy hx
  have e : ε / (n / 8) + 2 * n * ε / (n / 8) ^ 2 + 4 * (2 * n / (n / 8)) * (1 / 2 : ℝ) ^ V
      = 136 * (ε / n) + 64 * (1 / 2 : ℝ) ^ V := by
    field_simp
    ring
  rw [e] at hdiv
  have hat := monoEncl_w roundsOn_atan (Real.arctan_strictMono.monotone.monotoneOn _) hdiv (endsIn_univ _ _) (by omega : V ≠ 0)
    (K := 1) (Bf := 2) (fun a _ b _ hab => by simpa using arctan_sub_le hab) zero_le_one (fun a _ => abs_arctan_le_two a)
  exact hat.mono (by linarith)

/-- **The argument on the branch of the count**, with its width: `Q` encloses `q = P (−i)^m` with the relative width `ρ`, and
`Re q ≥ |q|/4`. -/
theorem turnsArg_w {V : ℕ} (hV : 64 ≤ V) {m : ℕ} {Q : CEncl} {qv : ℂ} {ρ Bθ : ℝ} (hQ : CW Q qv (ρ * ‖qv‖)) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ 1 / 64) (hq : ‖qv‖ ≤ 4 * qv.re) (hq0 : 0 < ‖qv‖) (hBθ : (m : ℝ) * Real.pi ≤ Bθ) :
    lt zero Q.1.1 = true ∧ AEncl (turnsArg V m Q) (m * (Real.pi / 2) + Real.arctan (qv.im / qv.re))
      (136 * ρ + (13 * Bθ + 104) * (1 / 2 : ℝ) ^ V) := by
  have : NeZero V := ⟨by omega⟩
  have hu := half_pow_le_4096 hV
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V := by positivity
  have hρn : ρ * ‖qv‖ ≤ ‖qv‖ / 64 := by nlinarith
  have hρn0 : 0 ≤ ρ * ‖qv‖ := by positivity
  have hBθ0 : 0 ≤ Bθ := le_trans (by positivity) hBθ
  have hpos : lt zero Q.1.1 = true := by
    obtain ⟨l, h, hl, -, h1, h2, h3⟩ := hQ.1
    exact (lt_eq_true_iff toVal_zero_real hl).mpr (by linarith)
  refine ⟨hpos, ?_⟩
  have hat := atanQuot_w hV hQ.2 hQ.1 hq0 (by linarith) (by linarith [Complex.abs_im_le_norm qv])
  rw [mul_div_assoc, div_self hq0.ne', mul_one] at hat
  unfold turnsArg
  by_cases hm : m = 0
  · rw [ite_eq_left hm, hm]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    exact hat.mono (by nlinarith)
  · rw [ite_eq_right hm]
    have hmπ : 0 ≤ (m : ℝ) * Real.pi := by positivity
    have hq1 := (LEncl.mul (w := V) (by linarith) (LEncl.nat (Nat.pos_of_ne_zero hm)) (LEncl.pi hV)).toA (by positivity)
      (by linarith)
    have hq2 := hq1.toA.half
    rw [show (m : ℝ) * Real.pi / 2 = m * (Real.pi / 2) by ring] at hq2
    have hatn := abs_arctan_le_two (qv.im / qv.re)
    have hadd := AEncl.add (w := V) hq2 hat (B := Bθ + 8) (by
      have h1 : |(m : ℝ) * (Real.pi / 2) + Real.arctan (qv.im / qv.re)| ≤ (m : ℝ) * Real.pi / 2 + 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (by positivity)]
        linarith
      nlinarith [mul_nonneg hmπ hu0, mul_le_mul hBθ hu hu0 hBθ0])
    exact hadd.mono (by nlinarith [mul_nonneg hmπ hu0, mul_le_mul_of_nonneg_right hBθ hu0])

/-! ### Without the reflection -/

/-- **Without the reflection, at one working precision**: with an enclosure of Stirling's logarithm of the width `εT` and partial
products of the relative widths `ρ`, the tests succeed and the widths are small. -/
theorem clgamDirect_at {V w : ℕ} (hV : 64 ≤ V) {X B : Encl} {x bv εT ρ Bd : ℝ} {S : CEncl} (hX : IsEncl X x) (hB : IsEncl B bv)
    (hx : 0 < x) (hb : 0 < bv)
    (hcond : (lt zero X.1 && lt zero (cgamY V X B (cgamShift V X.1 B.1 (lnGammaShiftExp w))).1.1
      && lt zero (cNorm V (cgamY V X B (cgamShift V X.1 B.1 (lnGammaShiftExp w)))).1) = true)
    (hS : cgamMain V (cgamY V X B (cgamShift V X.1 B.1 (lnGammaShiftExp w))) = some S)
    (hT : CW (cAdd V S (cgamMu V w (cgamTermCount w X B) (cgamY V X B (cgamShift V X.1 B.1 (lnGammaShiftExp w)))))
      (CGamma.stirlingLog ((⟨x, bv⟩ : ℂ) + (cgamShift V X.1 B.1 (lnGammaShiftExp w) : ℕ))) εT)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 64)
    (hRC : ∀ j ≤ cgamShift V X.1 B.1 (lnGammaShiftExp w), RC (cgamRising V X B j) (∏ i ∈ range j, ((⟨x, bv⟩ : ℂ) + i)) ρ)
    (hBd : ‖CGamma.stirlingLog ((⟨x, bv⟩ : ℂ) + (cgamShift V X.1 B.1 (lnGammaShiftExp w) : ℕ))‖ + ‖CGamma.logGamma ⟨x, bv⟩‖ + 4
      ≤ Bd) (hεT : εT ≤ 1) (hlnW : lnW (2 * Bd) V ≤ 1) :
    ∃ q : CEncl, clgamDirect V w X B = some q ∧
      CW q (CGamma.logGamma ⟨x, bv⟩) (εT + 136 * ρ + lnW (2 * Bd) V + 200 * Bd * (1 / 2 : ℝ) ^ V) := by
  have : NeZero V := ⟨by omega⟩
  have hV0 : V ≠ 0 := by omega
  have hu := half_pow_le_4096 hV
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V := by positivity
  set δ := cgamShift V X.1 B.1 (lnGammaShiftExp w) with hδ
  set uv : ℂ := ⟨x, bv⟩ with huv
  set pv : ℂ := ∏ i ∈ range δ, (uv + i) with hpv
  set tv : ℂ := CGamma.stirlingLog (uv + (δ : ℕ)) with htv
  obtain ⟨m, hm, hQre, hQim⟩ := clgamRising_at hV hx hb hρ0 (by linarith) δ hRC
  have hP : RC (cgamRising V X B δ) pv ρ := hRC δ le_rfl
  have hpv0 : pv ≠ 0 := prod_add_ne_zero (x := x) hb.ne' δ
  have hn0 : 0 < ‖pv‖ := norm_pos_iff.mpr hpv0
  have hBd4 : 4 ≤ Bd := by linarith [norm_nonneg tv, norm_nonneg (CGamma.logGamma uv)]
  have hW0 : 0 ≤ lnW (2 * Bd) V := lnW_nonneg (by linarith) V
  have hcore : clgamCore V w X B
      = some (cAdd V S (cgamMu V w (cgamTermCount w X B) (cgamY V X B δ)), cgamRising V X B δ, m) := by
    unfold clgamCore
    rw [← hδ, ite_eq_left hcond, hS, hm]
  have htr := clgamRising_spec hV hX hB hx hb.le δ hm
  obtain ⟨e1, e2⟩ := CGamma.logGamma_direct (u := uv) hx δ htr
  rw [← hpv, ← htv] at e1 e2
  -- the real part
  have hN := RC.cNorm_lencl hV0 (by linarith) hP hpv0 hρ0 hρ
  have hNpos : lt zero (cNorm V (cgamRising V X B δ)).1 = true := by
    obtain ⟨l, h, hl, -, hl0, -⟩ := hN
    exact (lt_eq_true_iff toVal_zero_real hl).mpr hl0
  have ht1 := Complex.abs_re_le_norm tv
  have ht2 := Complex.abs_im_le_norm tv
  have hg1 := Complex.abs_re_le_norm (CGamma.logGamma uv)
  have hg2 := Complex.abs_im_le_norm (CGamma.logGamma uv)
  have hlog : |Real.log (Complex.normSq pv)| ≤ 2 * Bd := by
    have e : Real.log (Complex.normSq pv) = 2 * (tv.re - (CGamma.logGamma uv).re) := by linarith
    rw [e, abs_mul, abs_two]
    have := abs_sub tv.re (CGamma.logGamma uv).re
    linarith
  have hln := (hN.lnOfEncl (by positivity) (by linarith) hlog hV).half
  have hnt := norm_nonneg tv
  have hre := hT.1.sub (w := V) hln (B := Bd) (by rw [← e1]; linarith)
  rw [← e1] at hre
  -- the imaginary part
  set qv : ℂ := pv * (-I) ^ m with hqv
  have hnq : ‖qv‖ = ‖pv‖ := norm_mul_neg_I_pow pv m
  have hQ : CW (rotC m (cgamRising V X B δ)) qv (ρ * ‖qv‖) := by rw [hnq]; exact rotC_cw hP m
  have hq4 : ‖qv‖ ≤ 4 * qv.re := track_re_ge (ρ := ρ) (by linarith) hQre (by rw [hnq]; exact hQim)
  have hθB : (m : ℝ) * Real.pi ≤ 2 * Bd := by
    have h1 := Real.neg_pi_div_two_lt_arctan (qv.im / qv.re)
    have h2 := abs_le.mp ht2
    have h3 := abs_le.mp hg2
    linarith [Real.pi_lt_four]
  obtain ⟨hQpos, hθ⟩ := turnsArg_w hV hQ hρ0 hρ hq4 (by rw [hnq]; exact hn0) hθB
  have him := hT.2.sub (w := V) hθ (B := 2 * Bd) (by
    rw [← e2]
    nlinarith [mul_le_mul_of_nonneg_left hu (by linarith : (0 : ℝ) ≤ 13 * (2 * Bd) + 104)])
  rw [← e2] at him
  refine ⟨(Encl.sub V (cAdd V S (cgamMu V w (cgamTermCount w X B) (cgamY V X B δ))).1
      (Encl.half (lnOfEncl (cNorm V (cgamRising V X B δ)) V)),
    Encl.sub V (cAdd V S (cgamMu V w (cgamTermCount w X B) (cgamY V X B δ))).2 (turnsArg V m (rotC m (cgamRising V X B δ)))),
    ?_, hre.mono ?_, him.mono ?_⟩
  · unfold clgamDirect
    rw [hcore]
    simp only
    rw [ite_eq_left (by rw [hNpos, hQpos]; rfl)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Bd - 4) hu0]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Bd - 4) hu0]

/-! ### The families -/

section Fam

variable {V : ℕ → ℕ} {X B : ℕ → Encl} {x b : ℝ}

theorem gs_lnW (hV : ∀ w, w + 64 ≤ V w) (hVpb : PB fun w => (V w : ℝ)) {G : ℕ → ℝ} (hG : PB G) :
    GS fun w => lnW (G w) (V w) := by
  unfold lnW
  exact GS.pb_mul ((((hVpb.add (hG.const_mul 2)).add (PB.const 10)).pow 5).const_mul _) (GS.half_pow hV)

/-- **Without the reflection the enclosure of `logGamma (x + ib)` converges.** -/
theorem CoreFam.lbox_direct (F : CoreFam V X B x b) :
    ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop,
      clgamDirect (V w) w (X w) (B w) = some (Q w) ∧ CW (Q w) (CGamma.logGamma ⟨x, b⟩) (ε w) := by
  have hV := F.hV
  obtain ⟨K, S, εS, εe, ρb, G, hK0, tε, tG, hpre⟩ := F.pre
  obtain ⟨-, -, -, pbS, -⟩ := F.main
  obtain ⟨Cb, -, hB⟩ := F.hB
  obtain ⟨Bd, hBd⟩ : ∃ Bd : ℕ → ℝ, Bd = fun w =>
      ‖CGamma.stirlingMain ((⟨x, b⟩ : ℂ) + (famShift V X B w : ℕ))‖ + 21 / 10 + ‖CGamma.logGamma ⟨x, b⟩‖ + 4 := ⟨_, rfl⟩
  have pbBd : PB Bd := by rw [hBd]; exact ((pbS.add (PB.const _)).add (PB.const _)).add (PB.const _)
  have gu := GS.half_pow hV
  have gW : GS fun w => lnW (2 * Bd w) (V w) := gs_lnW hV F.hVpb (pbBd.const_mul 2)
  have gB : GS fun w => 200 * Bd w * (1 / 2 : ℝ) ^ V w := GS.pb_mul (pbBd.const_mul 200) gu
  have tGa : Tendsto (fun w => |G w|) atTop (𝓝 0) := by simpa using tG.abs
  refine ⟨fun w => (clgamDirect (V w) w (X w) (B w)).getD (ptEncl zero, ptEncl zero),
    fun w => εe w + 136 * |G w| + lnW (2 * Bd w) (V w) + 200 * Bd w * (1 / 2 : ℝ) ^ V w, ?_, ?_⟩
  · have := ((tε.add (tGa.const_mul 136)).add gW.tendsto).add gB.tendsto
    simpa using this
  filter_upwards [hpre, hB, tε.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    tGa.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 64)), gW.eventually_le one_pos] with w hw aB e1 e2 e3
  obtain ⟨aX, hxl, hf, Hμ, hS, hSw, hεle, hK4, hPb⟩ := hw
  have hV64 : 64 ≤ V w := by have := hV w; omega
  have hV0 : V w ≠ 0 := by omega
  obtain ⟨t2, t3, hJ, hμ⟩ := Hμ.width
  have htri := norm_add_le (CGamma.stirlingMain ((⟨x, b⟩ : ℂ) + (cgamShift (V w) (X w).1 (B w).1 (lnGammaShiftExp w) : ℕ)))
    (DLMF.stirlingJ ((⟨x, b⟩ : ℂ) + (cgamShift (V w) (X w).1 (B w).1 (lnGammaShiftExp w) : ℕ)))
  have hadd := CW.add hV0 hSw hμ
    (B := ‖CGamma.stirlingMain ((⟨x, b⟩ : ℂ) + (cgamShift (V w) (X w).1 (B w).1 (lnGammaShiftExp w) : ℕ))‖ + 21 / 10 + εS w
      + muSigma (V w) (cgamTermCount w (X w) (B w)) (K * (1 / 2 : ℝ) ^ V w) (ρb w)) (by linarith)
  have hT : CW (cAdd (V w) (S w) (cgamMu (V w) w (cgamTermCount w (X w) (B w))
        (cgamY (V w) (X w) (B w) (cgamShift (V w) (X w).1 (B w).1 (lnGammaShiftExp w)))))
      (CGamma.stirlingLog ((⟨x, b⟩ : ℂ) + (cgamShift (V w) (X w).1 (B w).1 (lnGammaShiftExp w) : ℕ))) (εe w) :=
    hadd.mono hεle
  have hRC : ∀ j ≤ cgamShift (V w) (X w).1 (B w).1 (lnGammaShiftExp w),
      RC (cgamRising (V w) (X w) (B w) j) (∏ i ∈ range j, ((⟨x, b⟩ : ℂ) + i)) |G w| := fun j hj => by
    have h3 : (3 : ℝ) ^ j ≤ 3 ^ cgamShift (V w) (X w).1 (B w).1 (lnGammaShiftExp w) := pow_le_pow_right₀ (by norm_num) hj
    have hnn : 0 ≤ K * (1 / 2 : ℝ) ^ V w + 64 * (1 / 2 : ℝ) ^ V w := by positivity
    have hle : 3 ^ j * (K * (1 / 2 : ℝ) ^ V w + 64 * (1 / 2 : ℝ) ^ V w) ≤ G w := (mul_le_mul_of_nonneg_right h3 hnn).trans hPb
    obtain ⟨R, -, hR, hRC⟩ := cgamRising_rc hV64 Hμ.hr0 hK4 (fun j => hf j) j
      (hle.trans ((le_abs_self _).trans (e2.trans (by norm_num))))
    refine hRC.mono ?_
    have h1 : (1 : ℝ) ≤ 3 ^ j := one_le_pow₀ (by norm_num)
    nlinarith [le_abs_self (G w)]
  have hBdw : ‖CGamma.stirlingLog ((⟨x, b⟩ : ℂ) + (cgamShift (V w) (X w).1 (B w).1 (lnGammaShiftExp w) : ℕ))‖
      + ‖CGamma.logGamma ⟨x, b⟩‖ + 4 ≤ Bd w := by
    have e : Bd w = ‖CGamma.stirlingMain ((⟨x, b⟩ : ℂ) + (cgamShift (V w) (X w).1 (B w).1 (lnGammaShiftExp w) : ℕ))‖ + 21 / 10
        + ‖CGamma.logGamma ⟨x, b⟩‖ + 4 := by rw [hBd]; rfl
    rw [e]
    unfold CGamma.stirlingLog
    linarith
  obtain ⟨q, hq, hcw⟩ := clgamDirect_at hV64 aX aB.isEncl F.hx F.hb (by rw [hxl, t2, t3]; rfl) hS hT (abs_nonneg _) e2 hRC hBdw e1
    ((le_abs_self _).trans e3)
  rw [hq]
  exact ⟨rfl, hcw⟩

/-! ### The reflection formula -/

/-- **The argument in the closed first quadrant**, with its width: the test of `argQ1` succeeds once the widths are below an eighth of
the modulus. -/
theorem argQ1_at {W : ℕ} (hW : 64 ≤ W) {R I' : Encl} {t : ℂ} {ε : ℝ} (hR : AEncl R t.re ε) (hI : AEncl I' t.im ε) (hr : 0 ≤ t.re)
    (hi : 0 ≤ t.im) (ht : 0 < ‖t‖) (hε : 8 * ε ≤ ‖t‖) :
    ∃ θ : Encl, argQ1 W R I' = some θ ∧ AEncl θ (Complex.arg t) (136 * (ε / ‖t‖) + 200 * (1 / 2 : ℝ) ^ W) := by
  have : NeZero W := ⟨by omega⟩
  have hu := half_pow_le_4096 hW
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ W := by positivity
  have hn : ‖t‖ ≤ t.re + t.im := by
    have := Complex.norm_le_abs_re_add_abs_im t
    rwa [abs_of_nonneg hr, abs_of_nonneg hi] at this
  have hε0 := hR.width_nonneg
  have hre := Complex.abs_re_le_norm t
  have him := Complex.abs_im_le_norm t
  rw [abs_of_nonneg hr] at hre
  rw [abs_of_nonneg hi] at him
  have hεn : ε / ‖t‖ ≤ 1 / 8 := by rw [div_le_iff₀ ht]; linarith
  have hεn0 : 0 ≤ ε / ‖t‖ := by positivity
  obtain ⟨lR, uR, hlR, huR, r1, r2, r3⟩ := id hR
  obtain ⟨lI, uI, hlI, huI, i1, i2, i3⟩ := id hI
  unfold argQ1
  by_cases c1 : le I'.2 R.2 = true
  · have h1 := (le_eq_true_iff huI huR).mp c1
    have c2 : lt zero R.1 = true := (lt_eq_true_iff toVal_zero_real hlR).mpr (by linarith)
    rw [ite_eq_left c1, ite_eq_left c2]
    refine ⟨_, rfl, ?_⟩
    have hat := atanQuot_w hW hI hR ht (by linarith) (by rw [abs_of_nonneg hi]; linarith)
    rw [CGamma.arg_eq_arctan (by linarith : 0 < t.re)]
    exact hat.mono (by linarith)
  · have h1 : uR < uI := not_le.mp fun h => c1 ((le_eq_true_iff huI huR).mpr h)
    have c3 : lt zero I'.1 = true := (lt_eq_true_iff toVal_zero_real hlI).mpr (by linarith)
    rw [ite_eq_right c1, ite_eq_left c3]
    refine ⟨_, rfl, ?_⟩
    have hat := atanQuot_w hW hR hI ht (by linarith) (by rw [abs_of_nonneg hr]; linarith)
    have hπ := ((LEncl.pi hW).toA (by positivity) (by linarith)).toA.half
    have hatn := abs_arctan_le_two (t.re / t.im)
    have hsub := hπ.sub (w := W) hat (B := 24) (by
      have h2 : |Real.pi / 2 - Real.arctan (t.re / t.im)| ≤ Real.pi / 2 + 2 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_pos (by positivity)]
        linarith
      nlinarith [Real.pi_lt_four, Real.pi_pos, mul_nonneg Real.pi_pos.le hu0])
    have harg := CGamma.arg_mk_of_im_pos hr (by linarith : 0 < t.im)
    rw [Complex.eta] at harg
    rw [harg]
    exact hsub.mono (by nlinarith [Real.pi_lt_four, Real.pi_pos, mul_nonneg Real.pi_pos.le hu0])

/-- **With the reflection the enclosure of `logGamma (a + ib)` converges**: `X w` encloses `1 − a`, and `a = k + d` with
`|d| ≤ 1/2`. -/
theorem CoreFam.lbox_refl {a : ℝ} (F : CoreFam V X B (1 - a) b) {A A' : ℕ → Encl} {d : ℝ} {k : AzInt} {neg : Bool}
    (hav : a = k.toInt + d) (hd : |d| ≤ 1 / 2) (hneg : if neg then d ≤ 0 else 0 ≤ d)
    (hA : ∃ ε : ℕ → ℝ, GS ε ∧ ∀ᶠ w in atTop, AEncl0 (A w) |d| (ε w))
    (hA' : ∃ ε : ℕ → ℝ, GS ε ∧ ∀ᶠ w in atTop, AEncl0 (A' w) (1 / 2 - |d|) (ε w)) :
    ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop,
      clgamBoxE (V w) w true (X w) (B w) neg k (A w) (A' w) = some (Q w) ∧ CW (Q w) (CGamma.logGamma ⟨a, b⟩) (ε w) := by
  have hV := F.hV
  have hb := F.hb
  obtain ⟨L, εL, tL, hL⟩ := F.lbox_direct
  obtain ⟨s, εs, gs, hsin⟩ := F.sin hd hA hA' false false
  obtain ⟨εA, -, eA⟩ := hA
  obtain ⟨εA', -, eA'⟩ := hA'
  obtain ⟨lB, -, eB⟩ := F.awB.toLW_of_pos hb (Eventually.of_forall fun _ => le_rfl)
  obtain ⟨tv, htv⟩ : ∃ tv : ℂ, tv = CGamma.sinPiParts |d| b := ⟨_, rfl⟩
  have htv0 : tv ≠ 0 := by
    have hw : 0 < (((|d| : ℝ) : ℂ) + b * I).im := by simp [hb]
    rw [htv, ← CGamma.sin_pi_eq_parts,
      ← CGamma.exp_logSinPi (Complex.slitPlane_ne_zero (CGamma.one_sub_exp_mem_slitPlane hw))]
    exact Complex.exp_ne_zero _
  have hn : 0 < ‖tv‖ := norm_pos_iff.mpr htv0
  have hdl := abs_le.mp hd
  have hre0 : 0 ≤ tv.re := by
    rw [htv]
    exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos, abs_nonneg d]))
      (Real.cosh_pos _).le
  have him0 : 0 ≤ tv.im := by
    rw [htv]
    exact mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, abs_nonneg d], by nlinarith [Real.pi_pos, abs_nonneg d]⟩)
      (Real.sinh_nonneg_iff.mpr (by positivity))
  obtain ⟨e1, e2⟩ := CGamma.logGamma_reflect_parts (a := a) (k := k.toInt) hb hav hd hneg
  rw [← htv] at e1 e2
  obtain ⟨zv, hzv⟩ : ∃ zv : ℂ, zv = CGamma.logGamma ⟨a, b⟩ := ⟨_, rfl⟩
  obtain ⟨lv, hlv⟩ : ∃ lv : ℂ, lv = CGamma.logGamma ⟨1 - a, b⟩ := ⟨_, rfl⟩
  rw [← hzv, ← hlv] at e1 e2
  obtain ⟨Gs, hGs⟩ : ∃ Gs : ℝ, Gs = |Real.log (Complex.normSq tv)| := ⟨_, rfl⟩
  obtain ⟨Bc, hBc⟩ : ∃ Bc : ℝ, Bc = |Real.log Real.pi| + Gs + ‖zv‖ + ‖lv‖ + 4 * |Real.pi * k.toInt| + 40 := ⟨_, rfl⟩
  have hGs0 : 0 ≤ Gs := by rw [hGs]; exact abs_nonneg _
  have hBc40 : |Real.log Real.pi| + Gs + ‖zv‖ + ‖lv‖ + 4 * |Real.pi * k.toInt| + 40 ≤ Bc := by rw [hBc]
  have hnz := norm_nonneg zv
  have hnl := norm_nonneg lv
  have hnπ := abs_nonneg (Real.log Real.pi)
  have hnk := abs_nonneg (Real.pi * (k.toInt : ℝ))
  have gu := GS.half_pow hV
  have gW3 : GS fun w => lnW 3 (V w) := gs_lnW hV F.hVpb (PB.const 3)
  have gWs : GS fun w => lnW Gs (V w) := gs_lnW hV F.hVpb (PB.const Gs)
  have hlogπ : |Real.log Real.pi| ≤ 3 := by
    have h1 : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
    have h2 := Real.log_le_sub_one_of_pos Real.pi_pos
    rw [abs_of_nonneg h1]
    linarith [Real.pi_lt_four]
  refine ⟨fun w => (clgamBoxE (V w) w true (X w) (B w) neg k (A w) (A' w)).getD (ptEncl zero, ptEncl zero),
    fun w => εL w + 1000 * (εs w / ‖tv‖) + lnW 3 (V w) + lnW Gs (V w) + 1000 * Bc * (1 / 2 : ℝ) ^ V w, ?_, ?_⟩
  · have := (((tL.add ((gs.tendsto.div_const ‖tv‖).const_mul 1000)).add gW3.tendsto).add gWs.tendsto).add
      (gu.const_mul (1000 * Bc)).tendsto
    simpa using this
  filter_upwards [hL, hsin, eA, eA', eB, F.lt_zero_B, tL.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    gs.eventually_le (by positivity : (0 : ℝ) < ‖tv‖ / 64), gW3.eventually_le one_pos, gWs.eventually_le one_pos]
    with w hl hs kA kA' kB hB l1 s1 w1 w2
  obtain ⟨hLs, hLw⟩ := hl
  obtain ⟨t, hs, hw⟩ := hs
  rw [← hlv] at hLw
  have hV64 : 64 ≤ V w := by have := hV w; omega
  have hV0 : V w ≠ 0 := by omega
  have : NeZero (V w) := ⟨hV0⟩
  have hu := half_pow_le_4096 hV64
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V w := by positivity
  have hSs := cgamSinPi_spec (k := 0) (d := |d|) (av := |d|) hV64 (by simp) (by simp) (by simp) (by simpa using kA.toA.isEncl)
    (by simpa using kA'.toA.isEncl) kB.2.isEnclPos hs
  have hmk : (⟨|d|, b⟩ : ℂ) = ((|d| : ℝ) : ℂ) + b * I := by apply Complex.ext <;> simp
  rw [hmk, CGamma.sin_pi_eq_parts, ← htv] at hSs
  have hsw : CW (s w) tv (εs w) := hw.retarget hSs
  have hεs0 := hsw.nonneg
  have hεs : εs w ≤ ‖tv‖ / 64 := (le_abs_self _).trans s1
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = εs w / ‖tv‖ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr64 : r ≤ 1 / 64 := by rw [hr, div_le_iff₀ hn]; linarith
  have hrn : r * ‖tv‖ = εs w := by rw [hr, div_mul_cancel₀ _ hn.ne']
  have hsRC : RC (s w) tv r := hsw.mono (by rw [hrn])
  have hW3 : 0 ≤ lnW 3 (V w) := lnW_nonneg (by norm_num) _
  have hWs : 0 ≤ lnW Gs (V w) := lnW_nonneg hGs0 _
  have hw1 := (le_abs_self _).trans w1
  have hw2 := (le_abs_self _).trans w2
  have hBc0 : 0 ≤ Bc := by linarith
  have hπu : Real.pi * (1 / 2 : ℝ) ^ V w ≤ 4 * (1 / 2 : ℝ) ^ V w := mul_le_mul_of_nonneg_right Real.pi_lt_four.le hu0
  have hBcu : Bc * (1 / 2 : ℝ) ^ V w ≤ Bc / 4096 := by nlinarith
  have hBcu0 : 0 ≤ Bc * (1 / 2 : ℝ) ^ V w := by positivity
  have hBcu40 : 40 * (1 / 2 : ℝ) ^ V w ≤ Bc * (1 / 2 : ℝ) ^ V w := mul_le_mul_of_nonneg_right (by linarith) hu0
  have hz1 := Complex.abs_re_le_norm zv
  have hz2 := Complex.abs_im_le_norm zv
  have hl1 := Complex.abs_re_le_norm lv
  have hl2 := Complex.abs_im_le_norm lv
  -- the real part
  have hN := RC.cNorm_lencl hV0 (by linarith) hsRC htv0 hr0 hr64
  have hNpos : lt zero (cNorm (V w) (s w)).1 = true := by
    obtain ⟨l, h, hl, -, hl0, -⟩ := hN
    exact (lt_eq_true_iff toVal_zero_real hl).mpr hl0
  have hlns := (hN.lnOfEncl (by positivity) (by linarith) (le_of_eq hGs.symm) hV64).half
  have hlnπ := (LEncl.pi hV64).lnOfEncl (by positivity) (by linarith) hlogπ hV64
  have hGs' : |Real.log (Complex.normSq tv)| = Gs := hGs.symm
  have hre1 := hlnπ.sub (w := V w) hlns (B := Bc) (by
    have h1 := abs_sub (Real.log Real.pi) (Real.log (Complex.normSq tv) / 2)
    rw [abs_div, abs_two, hGs'] at h1
    linarith only [h1, hBc40, hnz, hnl, hnk, hw1, hw2, hr64, hu, hu0, hGs0])
  have hre2 := hre1.sub (w := V w) hLw.1 (B := 2 * Bc) (by
    rw [← e1]
    linarith only [hz1, hBc40, hnz, hnl, hnk, hnπ, hGs0, hw1, hw2, hr64, hu, hu0, l1, hBcu, hBcu0])
  rw [← e1] at hre2
  -- the imaginary part
  obtain ⟨θ, hθs, hθ⟩ := argQ1_at hV64 hsw.1 hsw.2 hre0 him0 hn (by linarith)
  rw [← hr] at hθ
  have hπ := ((LEncl.pi hV64).toA (by positivity) (by linarith)).toA
  have hargπ := Complex.abs_arg_le_pi tv
  have harg : AEncl (if neg then Encl.sub (V w) (Encl.pi (V w)) θ else θ)
      (if neg then Real.pi - Complex.arg tv else Complex.arg tv) (136 * r + 6 * Bc * (1 / 2 : ℝ) ^ V w + 4 * Bc * (1 / 2 : ℝ) ^ V w) := by
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hθ.mono (by linarith only [hBcu40, hBcu0])
    · simp only [↓reduceIte]
      have h1 := hπ.sub (w := V w) hθ (B := Bc) (by
        have h2 := abs_sub Real.pi (Complex.arg tv)
        rw [abs_of_pos Real.pi_pos] at h2
        linarith only [h2, hargπ, Real.pi_lt_four, hπu, hu, hu0, hr64, hBc40, hnz, hnl, hnk, hnπ, hGs0])
      exact h1.mono (by linarith only [hπu, hBcu40, hBcu0, hu0])
  have hargB : |if neg then Real.pi - Complex.arg tv else Complex.arg tv| ≤ 8 := by
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte]
      linarith [Real.pi_lt_four]
    · simp only [↓reduceIte]
      have h2 := abs_sub Real.pi (Complex.arg tv)
      rw [abs_of_pos Real.pi_pos] at h2
      linarith [Real.pi_lt_four]
  have hk := piInt_aencl hV64 k
  have hkabs : |Real.pi * (k.toInt : ℝ)| = Real.pi * |(k.toInt : ℝ)| := by rw [abs_mul, abs_of_pos Real.pi_pos]
  have hk0 := abs_nonneg (k.toInt : ℝ)
  have hkπ : |(k.toInt : ℝ)| ≤ |Real.pi * (k.toInt : ℝ)| := by rw [hkabs]; nlinarith [Real.pi_gt_three]
  have hku : 48 * |(k.toInt : ℝ)| * (1 / 2 : ℝ) ^ V w ≤ 12 * (Bc * (1 / 2 : ℝ) ^ V w) := by
    have h48 : 48 * |(k.toInt : ℝ)| ≤ 12 * Bc := by linarith only [hkπ, hBc40, hnz, hnl, hnπ, hGs0]
    have := mul_le_mul_of_nonneg_right h48 hu0
    linarith only [this]
  have him1 := hk.sub (w := V w) harg (B := Bc) (by
    have h1 := abs_sub (Real.pi * (k.toInt : ℝ)) (if neg then Real.pi - Complex.arg tv else Complex.arg tv)
    linarith only [h1, hargB, hku, hBcu, hBcu0, hr64, hBc40, hnz, hnl, hnπ, hnk, hGs0])
  have him2 := him1.add (w := V w) hLw.2 (B := 2 * Bc) (by
    rw [← e2]
    linarith only [hz2, hku, hBcu, hBcu0, hr64, hBc40, hnz, hnl, hnπ, hnk, hGs0, l1])
  rw [← e2] at him2
  have hbox : clgamBoxE (V w) w true (X w) (B w) neg k (A w) (A' w)
      = some (Encl.sub (V w) (Encl.sub (V w) (lnOfEncl (Encl.pi (V w)) (V w)) (Encl.half (lnOfEncl (cNorm (V w) (s w)) (V w)))) (L w).1,
        Encl.add (V w) (Encl.sub (V w) (piInt (V w) k) (if neg then Encl.sub (V w) (Encl.pi (V w)) θ else θ)) (L w).2) := by
    unfold clgamBoxE
    rw [ite_eq_left hB, ite_eq_left rfl, hLs, hs]
    simp only
    rw [ite_eq_left hNpos, hθs]
  rw [hbox]
  simp only [Option.getD_some]
  rw [← hzv]
  exact ⟨trivial, hre2.mono (by linarith only [hW3, hWs, hr0, hu0, hBcu40, hBcu0, hr, hr64]),
    him2.mono (by linarith only [hW3, hWs, hr0, hu0, hBcu40, hBcu0, hku, hr, hr64])⟩

end Fam

/-! ### Floats -/

/-- **The enclosure of `logGamma (a + ib)` for floats converges**: from some working precision on it is found, and its widths tend to
`0`. -/
theorem clgamBox_conv {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal)) (hb : b.toVal = some (bv : EReal))
    (hb0 : 0 < bv) :
    ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop,
      clgamBox a b w = some (Q w) ∧ CW (Q w) (CGamma.logGamma ⟨av, bv⟩) (ε w) := by
  have hBf : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w in atTop, AEncl (ptEncl b) bv (C * (1 / 2 : ℝ) ^ cgamPrec a b w) :=
    ⟨0, le_rfl, Eventually.of_forall fun w => ⟨bv, bv, hb, hb, le_rfl, le_rfl, by simp⟩⟩
  by_cases hhalf : le halfF a = true
  · have hx : 1 / 2 ≤ av := (le_eq_true_iff toVal_halfF ha).mp hhalf
    have F : CoreFam (cgamPrec a b) (fun _ => ptEncl a) (fun _ => ptEncl b) av bv :=
      { hV := le_cgamPrec a b, hVpb := pb_cgamPrecOf _, hx := by linarith, hb := hb0
        hX := ⟨0, le_rfl, Eventually.of_forall fun w => ⟨av, av, ha, ha, le_rfl, le_rfl, by simp⟩⟩, hB := hBf }
    obtain ⟨Q, ε, tε, h⟩ := F.lbox_direct
    refine ⟨Q, ε, tε, ?_⟩
    filter_upwards [h, F.lt_zero_B] with w hw hB
    unfold clgamBox
    rw [ite_eq_left hhalf]
    unfold clgamBoxE
    rw [ite_eq_left hB, ite_eq_right (by simp)]
    exact hw
  · have hx : av < 1 / 2 := not_le.mp fun h => hhalf ((le_eq_true_iff toVal_halfF ha).mpr h)
    have hV0 : ∀ w, cgamPrec a b w ≠ 0 := fun w => by have := le_cgamPrec a b w; omega
    have hXl : ListV [one, -a] (1 - av) := (ListV.cons toVal_one' (ListV.single (toVal_neg_of_coe ha))).congr (by ring)
    have F : CoreFam (cgamPrec a b) (fun w => sumEncl [one, -a] (cgamPrec a b w)) (fun _ => ptEncl b) (1 - av) bv :=
      { hV := le_cgamPrec a b, hVpb := pb_cgamPrecOf _, hx := by linarith, hb := hb0
        hX := ⟨4 * |1 - av|, by positivity, Eventually.of_forall fun w => (sumEncl_aencl hXl (hV0 w)).1⟩, hB := hBf }
    obtain ⟨hD, hneg⟩ := cgamAbsD_spec ha
    have hd := cgamNearInt_spec ha
    have hA'l : ListV (halfF :: negL (cgamAbsD a)) (1 / 2 - |av - (cgamNearInt a).toInt|) :=
      (ListV.cons toVal_halfF hD.neg).congr (by ring)
    have gu := GS.half_pow (le_cgamPrec a b)
    obtain ⟨Q, ε, tε, h⟩ := F.lbox_refl (k := cgamNearInt a) (d := av - (cgamNearInt a).toInt)
      (neg := sumIsNeg [a, -(ofAzInt (cgamNearInt a))])
      (A := fun w => sumEncl (cgamAbsD a) (cgamPrec a b w)) (A' := fun w => sumEncl (halfF :: negL (cgamAbsD a)) (cgamPrec a b w))
      (by ring) hd hneg
      ⟨_, gu.const_mul _, Eventually.of_forall fun w =>
        (sumEncl_aencl hD (hV0 w)).2 (abs_nonneg _)⟩
      ⟨_, gu.const_mul _, Eventually.of_forall fun w =>
        (sumEncl_aencl hA'l (hV0 w)).2 (by linarith)⟩
    refine ⟨Q, ε, tε, ?_⟩
    filter_upwards [h] with w hw
    unfold clgamBox
    rw [ite_eq_right hhalf]
    exact hw

end Azurite.AzBigExpFloat
