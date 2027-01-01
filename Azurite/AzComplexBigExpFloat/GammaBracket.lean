/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.CBox
public import Azurite.AzComplexBigExpFloat.InvTrigParts
public import Azurite.AzBigExpFloat.Equiv.GammaBracket
public import Azurite.AzBigExpFloat.Equiv.Sin
public import Azurite.AzBigExpFloat.Equiv.Cos
public import Azurite.AzBigExpFloat.Equiv.Sinh
public import Azurite.AzBigExpFloat.Equiv.Cosh
public import Azurite.AzBigExpFloat.Equiv.Atan
public import Azurite.AzBigExpFloat.Equiv.Atan2Bracket
public import Azurite.Theory.Transcendental.GammaComplexNear

@[expose] public section

/-!
# The enclosure of the complex gamma function

`cgamBox a b w` encloses the two parts of `Γ(a + ib)` for finite floats `a` and `b > 0`, at the working precision `w`
(`cgamBox_spec`); it answers `none` if a test fails, which only costs another attempt at a higher precision.  It is `cgamBoxE` at
exact enclosures; `cgamBoxE` takes enclosures of the parts and of the reduced real part, and serves Gaussian rationals as well
(`cgamBoxE_spec`).  The method is that of the
real function (`AzBigExpFloat/LnGammaBracket.lean`, `GammaBracket.lean`), on enclosures of the real and of the imaginary part
(`CEncl`):

* **Stirling's series after a shift** (`cgamCore`), for `Re u ≥ 1/2`: `Γ(u) = E/P` with `P = ∏_{j<δ} (u + j)` and
  `E = exp ((y − ½) Log y − y + ½ ln 2π + J(y))`, `y = u + δ`.  The series of `J` is closed by the bound of its remainder for a complex
  argument, `U^k a_k / |y|^(2k−1)` with `U = 2|y| / (|y| + Re y)` (`cgamSeries`), so the enclosure is valid whatever the shift and the
  number of terms are.
* **The reflection formula** for `a < 1/2`: `Γ(z) = π conj P / (sin (πz) conj E)` with `E/P = Γ(1 − conj z)`.  The sine is
  `(−1)^k (sin (πd) cosh (πb) + i cos (πd) sinh (πb))` for `a = k + d`, with the arguments of the circular functions reduced to
  `[0, π/4]` exactly.

**The imaginary part keeps its relative accuracy for a tiny `b`**, where it is about `b Γ'(a)`: the arguments of an almost real number
are common, and a loop that needed as many bits as `b` is small would not end in practice.  For that

* the arctangent, the sine and the hyperbolic sine are enclosed by the correctly rounded real functions at the two ends of the
  enclosure of the argument (`monoEncl`, `antiEncl`), whose errors are relative;
* the imaginary part of the remainder of the series has its own bound, `b U^(k+1) (2k−1) a_k / (Re y)^(2k)`
  (`CGamma.abs_im_stirlingSeriesRem_le`): the remainder is real on the real axis.

The parts that are next to a short number are not decided by this enclosure; they are the subject of `GammaNear.lean`.
-/

namespace Azurite.AzBigExpFloat

open Finset
open Complex (I)

/-! ### The rounded functions -/

theorem roundsOn_sin : RoundsOn sinPrecRound Real.sin Set.univ := fun {y r} hy _ p _ mode => by
  rw [sinPrecRound_eq_liftVal, liftVal, hy, Option.bind_some, Spec.sin_coe]

theorem roundsOn_cos : RoundsOn cosPrecRound Real.cos Set.univ := fun {y r} hy _ p _ mode => by
  rw [cosPrecRound_eq_liftVal, liftVal, hy, Option.bind_some, Spec.cos_coe]

theorem roundsOn_sinh : RoundsOn sinhPrecRound Real.sinh Set.univ := fun {y r} hy _ p _ mode => by
  rw [sinhPrecRound_eq_liftVal, liftVal, hy, Option.bind_some, Spec.sinh_coe]

theorem roundsOn_cosh : RoundsOn coshPrecRound Real.cosh Set.univ := fun {y r} hy _ p _ mode => by
  rw [coshPrecRound_eq_liftVal, liftVal, hy, Option.bind_some, Spec.cosh_coe]

theorem roundsOn_atan : RoundsOn atanPrecRound Real.arctan Set.univ := fun {y r} hy _ p _ mode => by
  rw [atanPrecRound_eq_liftVal, liftVal, hy, Option.bind_some, Spec.atan_coe]

/-- The widening of the two parts of an enclosure. -/
def widenC (V : ℕ) (q : CEncl) (ρ ρi : AzBigExpFloat) : CEncl := (Encl.widen V q.1 (Encl.exact ρ), Encl.widen V q.2 (Encl.exact ρi))

theorem widenC_isC {V : ℕ} (hV : V ≠ 0) {q : CEncl} {z z' : ℂ} (hq : IsC q z) {ρ ρi : AzBigExpFloat} (hρ : UpperOf ρ |z'.re - z.re|)
    (hρi : UpperOf ρi |z'.im - z.im|) : IsC (widenC V q ρ ρi) z' := by
  have : NeZero V := ⟨hV⟩
  obtain ⟨r, hr, h1⟩ := hρ
  obtain ⟨s, hs, h2⟩ := hρi
  exact ⟨IsEncl.widen hq.1 (e := Encl.exact ρ) ⟨r, r, hr, hr, (abs_nonneg _).trans h1, le_rfl, le_rfl⟩ h1,
    IsEncl.widen hq.2 (e := Encl.exact ρi) ⟨s, s, hs, hs, (abs_nonneg _).trans h2, le_rfl, le_rfl⟩ h2⟩

theorem pos_of_isEnclPos {q : Encl} {x : ℝ} (h : IsEnclPos q x) : 0 < x := by
  obtain ⟨l, u, -, -, h0, h1, -⟩ := h
  linarith

/-! ### Stirling's series -/

/-- The enclosure of the positive coefficient `a_k` of Stirling's series, from the table `T` of tangent numbers. -/
def cgamCoeff (V : ℕ) (T : Array AzNat) (k : ℕ) : Encl :=
  Encl.div V (Encl.exact (ofAzNat (T.getD (k - 1) 0)))
    (Encl.exact (ofAzNat (AzNat.mulNat (((1 : AzNat) <<< (4 * k)) - ((1 : AzNat) <<< (2 * k))) (2 * k - 1))))

theorem cgamCoeff_lencl {V : ℕ} (hV : 64 ≤ V) {M k : ℕ} (hk : 1 ≤ k) (hkM : k ≤ M) :
    LEncl (cgamCoeff V (AzNat.tangentNumbers M) k) (stirlingCoeffT k) (6 * (1 / 2 : ℝ) ^ V) := by
  have : NeZero V := ⟨by omega⟩
  have hu : (1 / 2 : ℝ) ^ V ≤ 1 / 8 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 3 ≤ V)).trans (by norm_num)
  have hT := AzNat.toNat_tangentNumbers hk hkM
  have hTr : ((((AzNat.tangentNumbers M).getD (k - 1) 0).toNat : ℕ) : ℝ) = (BZ.tangentNumber k : ℝ) := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < (BZ.tangentNumber k : ℝ) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact_mod_cast BZ.tangentNumber_pos j
  have hle : 2 ^ (2 * k) ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hD : ((AzNat.mulNat (((1 : AzNat) <<< (4 * k)) - ((1 : AzNat) <<< (2 * k))) (2 * k - 1)).toNat : ℝ)
      = (2 * k - 1) * ((4 : ℝ) ^ (2 * k) - 2 ^ (2 * k)) := by
    rw [AzNat.toNat_mulNat, AzNat.toNat_sub, AzNat.toNat_hShiftLeft, AzNat.toNat_hShiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
      AzNat.toNat_one, one_mul, one_mul]
    push_cast [Nat.cast_sub hle, Nat.cast_sub (by omega : 1 ≤ 2 * k)]
    rw [show (4 : ℝ) ^ (2 * k) = 2 ^ (4 * k) by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf]
    ring
  have hDpos : (0 : ℝ) < (2 * k - 1) * ((4 : ℝ) ^ (2 * k) - 2 ^ (2 * k)) := by
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact mul_pos (by linarith) (four_pow_sub_two_pow_pos hk)
  have hnum : LEncl (Encl.exact (ofAzNat ((AzNat.tangentNumbers M).getD (k - 1) 0))) (BZ.tangentNumber k : ℝ) 0 := by
    rw [← hTr]
    exact LEncl.exact (toVal_ofAzNat _) (by rw [hTr]; exact hTpos)
  have hden : LEncl (Encl.exact (ofAzNat (AzNat.mulNat (((1 : AzNat) <<< (4 * k)) - ((1 : AzNat) <<< (2 * k))) (2 * k - 1))))
      ((2 * k - 1) * ((4 : ℝ) ^ (2 * k) - 2 ^ (2 * k))) 0 := by
    rw [← hD]
    exact LEncl.exact (toVal_ofAzNat _) (by rw [hD]; exact hDpos)
  have := hnum.div (w := V) hu hden
  rw [zero_add, zero_add] at this
  exact this

theorem cgamCoeff_spec {V : ℕ} (hV : 64 ≤ V) {M k : ℕ} (hk : 1 ≤ k) (hkM : k ≤ M) :
    IsEnclPos (cgamCoeff V (AzNat.tangentNumbers M) k) (stirlingCoeffT k) := (cgamCoeff_lencl hV hk hkM).isEnclPos

/-- The term of index `k` without its sign, `a_k / y^(2k−1)`, from the enclosure `p` of `y^(−(2k−1))`. -/
def cgamTerm (V : ℕ) (T : Array AzNat) (k : ℕ) (p : CEncl) : CEncl :=
  (Encl.mulPos V p.1 (cgamCoeff V T k), Encl.mulPos V p.2 (cgamCoeff V T k))

/-- The series is closed before the term of index `k`: the remainder is at most `u |τ_k|`, `u ≥ U^k`, and its imaginary part at most
`b U^(k+1) (2k−1) a_k q`, `q ≥ (Re y)^(−2k)`. -/
def cgamClose (V : ℕ) (T : Array AzNat) (U bhi : AzBigExpFloat) (k : ℕ) (p acc : CEncl) (u q : AzBigExpFloat) : CEncl :=
  let ρ := mulUp V u (radE V (cgamTerm V T k p))
  let ρi := mulUp V (mulUp V (mulUp V bhi (mulUp V u U)) (mulUp V (ofAzNat (AzNat.ofNat (2 * k - 1))) (cgamCoeff V T k).2)) q
  widenC V acc ρ (minOf ρ ρi)

/-- **Stirling's series** from the term of index `k` on: `p` encloses `y^(−(2k−1))`, `acc` the terms before `k`, `u ≥ U^k`,
`q ≥ (Re y)^(−2k)`.  It ends when the bound of the remainder is below `tol`, or with the table. -/
def cgamSeries (V : ℕ) (T : Array AzNat) (inv2 : CEncl) (U xi2 bhi tol : AzBigExpFloat) :
    ℕ → ℕ → CEncl → CEncl → AzBigExpFloat → AzBigExpFloat → CEncl
  | 0, k, p, acc, u, q => cgamClose V T U bhi k p acc u q
  | fuel + 1, k, p, acc, u, q =>
    if le (mulUp V u (radE V (cgamTerm V T k p))) tol then cgamClose V T U bhi k p acc u q
    else
      cgamSeries V T inv2 U xi2 bhi tol fuel (k + 1) (cMul V p inv2)
        (if k % 2 = 1 then cAdd V acc (cgamTerm V T k p) else cSub V acc (cgamTerm V T k p)) (mulUp V u U) (mulUp V q xi2)

section Series

variable {V : ℕ} {y : ℂ} {inv2 : CEncl} {U xi2 bhi : AzBigExpFloat} {M : ℕ}

/-- `U = 2|y| / (|y| + Re y)`. -/
noncomputable def secSq (y : ℂ) : ℝ := 2 * ‖y‖ / (‖y‖ + y.re)

theorem cgamTerm_spec (hV : 64 ≤ V) {k : ℕ} (hk : 1 ≤ k) (hkM : k ≤ M) {p : CEncl} (hp : IsC p ((y ^ (2 * k - 1))⁻¹)) :
    IsC (cgamTerm V (AzNat.tangentNumbers M) k p) ((stirlingCoeffT k : ℂ) * (y ^ (2 * k - 1))⁻¹) := by
  have : NeZero V := ⟨by omega⟩
  have hc := (cgamCoeff_spec (V := V) hV hk hkM).encloses0
  unfold IsC
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_comm, mul_comm (stirlingCoeffT k)]
  exact ⟨hp.1.mulPos hc, hp.2.mulPos hc⟩

/-- The term without its sign, and the term of the series. -/
theorem coeff_mul_inv_eq {k : ℕ} (hk : 1 ≤ k) (y : ℂ) :
    (stirlingCoeffT k : ℂ) * (y ^ (2 * k - 1))⁻¹ = (((-1 : ℝ) ^ (k - 1) : ℝ) : ℂ) * CGamma.stirlingTermC (k - 1) y := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [CGamma.stirlingTermC, show j + 1 - 1 = j by omega, show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
  have h : ((-1 : ℝ) ^ j) * ((-1 : ℝ) ^ j) = 1 := by rw [← mul_pow]; norm_num
  have h' : (((-1 : ℝ) ^ j : ℝ) : ℂ) * (((-1 : ℝ) ^ j : ℝ) : ℂ) = 1 := by exact_mod_cast h
  push_cast at h' ⊢
  rw [div_eq_mul_inv]
  linear_combination (-(stirlingCoeffT (j + 1) : ℂ) * (y ^ (2 * j + 1))⁻¹) * h'

/-- The bounds of the remainder before the term of index `k`: the values `v` and `v'` of the two bounds. -/
theorem cgamClose_bounds (hV : 64 ≤ V) (hy : 0 < y.re) (hU : UpperOf U (secSq y)) (hb : UpperOf bhi |y.im|) {k : ℕ} (hk : 1 ≤ k)
    (hkM : k ≤ M) {p : CEncl} {u q : AzBigExpFloat} (hp : IsC p ((y ^ (2 * k - 1))⁻¹)) (hu : UpperOf u (secSq y ^ k))
    (hq : UpperOf q ((y.re ^ (2 * k))⁻¹)) :
    ∃ v v' : ℝ, (mulUp V u (radE V (cgamTerm V (AzNat.tangentNumbers M) k p))).toVal = some (v : EReal) ∧
      (minOf (mulUp V u (radE V (cgamTerm V (AzNat.tangentNumbers M) k p)))
        (mulUp V (mulUp V (mulUp V bhi (mulUp V u U)) (mulUp V (ofAzNat (AzNat.ofNat (2 * k - 1)))
          (cgamCoeff V (AzNat.tangentNumbers M) k).2)) q)).toVal = some (v' : EReal) ∧
      ‖DLMF.stirlingSeriesRem k y‖ ≤ v ∧ |(DLMF.stirlingSeriesRem k y).im| ≤ v' ∧ v' ≤ v := by
  have hV0 : V ≠ 0 := by omega
  have hys := CGamma.mem_slitPlane_of_re_pos hy
  have hy0 := Complex.slitPlane_ne_zero hys
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hU1 : 1 ≤ secSq y := CGamma.one_le_secSq hy
  have hU0 : 0 ≤ secSq y := by linarith
  have ha := stirlingCoeffT_pos hk
  set R := DLMF.stirlingSeriesRem k y with hR
  have hτ := cgamTerm_spec hV hk hkM hp
  have hτn : ‖(stirlingCoeffT k : ℂ) * (y ^ (2 * k - 1))⁻¹‖ = stirlingCoeffT k / ‖y‖ ^ (2 * k - 1) := by
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, div_eq_mul_inv]
  have hRn : ‖R‖ ≤ secSq y ^ k * (stirlingCoeffT k / ‖y‖ ^ (2 * k - 1)) := CGamma.norm_stirlingSeriesRem_le hk hys
  obtain ⟨r, hr, hr1⟩ := radE_spec hV hτ
  rw [hτn] at hr1
  obtain ⟨v, hv, hv1⟩ := hu.mul hV0 ⟨r, hr, hr1⟩ (by positivity) (by positivity)
  have hIm := CGamma.abs_im_stirlingSeriesRem_le hk hy
  have hc := cgamCoeff_spec (V := V) hV hk hkM
  have h2k : UpperOf (ofAzNat (AzNat.ofNat (2 * k - 1))) (((2 * k - 1 : ℕ) : ℝ)) := ⟨_, toVal_ofAzNat_ofNat _, le_rfl⟩
  have h1 := hu.mul hV0 hU (by positivity) hU0
  have h2 := hb.mul hV0 h1 (abs_nonneg _) (by positivity)
  have h3 := h2k.mul hV0 hc.encloses0.encloses.upperOf (Nat.cast_nonneg _) ha.le
  have h4 := h2.mul hV0 h3 (by positivity) (by positivity)
  obtain ⟨vi, hvi, hvi1⟩ := h4.mul hV0 hq (by positivity) (by positivity)
  have hvi2 : |R.im| ≤ vi := by
    refine hIm.trans (le_trans (le_of_eq ?_) hvi1)
    rw [secSq, pow_succ, div_eq_mul_inv]
    ring
  exact ⟨v, min v vi, hv, toVal_minOf hv hvi, hRn.trans hv1, le_min ((Complex.abs_im_le_norm R).trans (hRn.trans hv1)) hvi2,
    min_le_left _ _⟩

theorem cgamClose_spec (hV : 64 ≤ V) (hy : 0 < y.re) (hU : UpperOf U (secSq y)) (hb : UpperOf bhi |y.im|) {k : ℕ} (hk : 1 ≤ k)
    (hkM : k ≤ M) {p acc : CEncl} {u q : AzBigExpFloat} (hp : IsC p ((y ^ (2 * k - 1))⁻¹))
    (hacc : IsC acc (∑ i ∈ range (k - 1), CGamma.stirlingTermC i y)) (hu : UpperOf u (secSq y ^ k))
    (hq : UpperOf q ((y.re ^ (2 * k))⁻¹)) :
    IsC (cgamClose V (AzNat.tangentNumbers M) U bhi k p acc u q) (DLMF.stirlingJ y) := by
  have hV0 : V ≠ 0 := by omega
  obtain ⟨v, v', hv, hv', h1, h2, -⟩ := cgamClose_bounds hV hy hU hb hk hkM hp hu hq
  have hJ := CGamma.stirlingJ_eq_sum_add hk y
  unfold cgamClose
  refine widenC_isC hV0 hacc ⟨v, hv, ?_⟩ ⟨v', hv', ?_⟩
  · rw [hJ, ← Complex.sub_re, add_sub_cancel_left]
    exact (Complex.abs_re_le_norm _).trans h1
  · rwa [hJ, ← Complex.sub_im, add_sub_cancel_left]

/-- **The series encloses Binet's function.** -/
theorem cgamSeries_spec (hV : 64 ≤ V) (hy : 0 < y.re) (hinv2 : IsC inv2 ((y ^ 2)⁻¹)) (hU : UpperOf U (secSq y))
    (hx : UpperOf xi2 ((y.re ^ 2)⁻¹)) (hb : UpperOf bhi |y.im|) (tol : AzBigExpFloat) :
    ∀ (fuel k : ℕ) (p acc : CEncl) (u q : AzBigExpFloat), 1 ≤ k → k + fuel = M → IsC p ((y ^ (2 * k - 1))⁻¹) →
      IsC acc (∑ i ∈ range (k - 1), CGamma.stirlingTermC i y) → UpperOf u (secSq y ^ k) → UpperOf q ((y.re ^ (2 * k))⁻¹) →
      IsC (cgamSeries V (AzNat.tangentNumbers M) inv2 U xi2 bhi tol fuel k p acc u q) (DLMF.stirlingJ y)
  | 0, k, p, acc, u, q, hk, hkM, hp, hacc, hu, hq => by
    rw [cgamSeries]
    exact cgamClose_spec hV hy hU hb hk (by omega) hp hacc hu hq
  | fuel + 1, k, p, acc, u, q, hk, hkM, hp, hacc, hu, hq => by
    rw [cgamSeries]
    by_cases hc : le (mulUp V u (radE V (cgamTerm V (AzNat.tangentNumbers M) k p))) tol = true
    · rw [ite_eq_left hc]
      exact cgamClose_spec hV hy hU hb hk (by omega) hp hacc hu hq
    · rw [ite_eq_right hc]
      have hV0 : V ≠ 0 := by omega
      have hU0 : 0 ≤ secSq y := by
        have := CGamma.one_le_secSq hy
        unfold secSq
        linarith
      have hτ := cgamTerm_spec (M := M) hV hk (by omega) hp
      rw [coeff_mul_inv_eq hk] at hτ
      have hacc' : IsC (if k % 2 = 1 then cAdd V acc (cgamTerm V (AzNat.tangentNumbers M) k p)
          else cSub V acc (cgamTerm V (AzNat.tangentNumbers M) k p)) (∑ i ∈ range (k + 1 - 1), CGamma.stirlingTermC i y) := by
        rw [show k + 1 - 1 = (k - 1) + 1 by omega, sum_range_succ]
        by_cases hodd : k % 2 = 1
        · rw [ite_eq_left hodd]
          have e : (((-1 : ℝ) ^ (k - 1) : ℝ) : ℂ) = 1 := by
            have : Even (k - 1) := by rw [Nat.even_iff]; omega
            rw [this.neg_one_pow]; simp
          rw [e, one_mul] at hτ
          exact cAdd_isC hV0 hacc hτ
        · rw [ite_eq_right hodd]
          have e : (((-1 : ℝ) ^ (k - 1) : ℝ) : ℂ) = -1 := by
            have : Odd (k - 1) := by rw [Nat.odd_iff]; omega
            rw [this.neg_one_pow]; simp
          rw [e, neg_one_mul] at hτ
          have := cSub_isC hV0 hacc hτ
          rwa [sub_neg_eq_add] at this
      refine cgamSeries_spec hV hy hinv2 hU hx hb tol fuel (k + 1) _ _ _ _ (by omega) (by omega) ?_ hacc' ?_ ?_
      · have := cMul_isC hV0 hp hinv2
        rwa [← mul_inv, ← pow_add, show 2 * k - 1 + 2 = 2 * (k + 1) - 1 by omega] at this
      · have := hu.mul hV0 hU (by positivity) hU0
        rwa [← pow_succ] at this
      · have := hq.mul hV0 hx (by positivity) (by positivity)
        rwa [← mul_inv, ← pow_add, show 2 * k + 2 = 2 * (k + 1) by ring] at this

end Series

/-! ### Stirling's formula -/

theorem ListV.isEncl {l : List AzBigExpFloat} {v : ℝ} (hl : ListV l v) {w : ℕ} (hw : w ≠ 0) : IsEncl (sumEncl l w) v :=
  hl.2 ▸ sumEncl_spec hl.1 hw

/-- `1/2`. -/
def halfF : AzBigExpFloat := one <<< AzInt.ofInt (-1)

theorem toVal_halfF : halfF.toVal = some (((1 / 2 : ℝ) : ℝ) : EReal) := by
  have := toVal_shiftLeft_of_toVal toVal_one' (AzInt.ofInt (-1))
  rw [halfF, this, AzInt.toInt_ofInt]
  norm_num

/-- `½ ln (2π)`. -/
def halfLnTwoPi (V : ℕ) : Encl := Encl.half (lnOfEncl (Encl.mul V (Encl.nat 2) (Encl.pi V)) V)

theorem halfLnTwoPi_spec {V : ℕ} (hV : 64 ≤ V) : IsEncl (halfLnTwoPi V) (Real.log (2 * Real.pi) / 2) := by
  have : NeZero V := ⟨by omega⟩
  have h := (isEnclPos_nat (n := 2) (by norm_num)).mul (w := V) (by omega) (enclosesPos_pi hV)
  have h2 := lnOfEncl_pos h hV
  rw [Nat.cast_ofNat] at h2
  exact half_isEncl h2

/-- The enclosure of `(y − ½) Log y − y + ½ ln 2π` for `Re y > 0`; `none` if the real part or `|y|²` has no positive lower end. -/
def cgamMain (V : ℕ) (y : CEncl) : Option CEncl :=
  if lt zero y.1.1 && lt zero (cNorm V y).1 then
    some (cAdd V (cSub V (cMul V (Encl.sub V y.1 (ptEncl halfF), y.2)
      (Encl.half (lnOfEncl (cNorm V y) V), monoEncl atanPrecRound (Encl.divPos V y.2 y.1) V)) y) (halfLnTwoPi V, ptEncl zero))
  else none

theorem cgamMain_spec {V : ℕ} (hV : 64 ≤ V) {y : CEncl} {yv : ℂ} (hy : IsC y yv) {q : CEncl} (h : cgamMain V y = some q) :
    0 < yv.re ∧ IsC q (CGamma.stirlingMain yv) := by
  have : NeZero V := ⟨by omega⟩
  have hV0 : V ≠ 0 := by omega
  unfold cgamMain at h
  split_ifs at h with hc
  rw [Bool.and_eq_true] at hc
  obtain ⟨h1, h2⟩ := hc
  obtain rfl := Option.some.inj h
  have hre := isEnclPos_of_lt' hy.1 h1
  have hx : 0 < yv.re := pos_of_isEnclPos hre
  have hn := isEnclPos_of_lt' (cNorm_isEncl hV0 hy) h2
  have hlog : IsC (Encl.half (lnOfEncl (cNorm V y) V), monoEncl atanPrecRound (Encl.divPos V y.2 y.1) V) (Complex.log yv) := by
    constructor
    · rw [Complex.log_re, Complex.norm_def, Real.log_sqrt (Complex.normSq_nonneg _)]
      exact half_isEncl (lnOfEncl_pos hn hV)
    · rw [Complex.log_im, arg_of_re_pos hx]
      exact monoEncl_spec roundsOn_atan (Real.arctan_strictMono.monotone.monotoneOn _) (hy.2.divPos hre) (endsIn_univ _ _) hV0
  have hym : IsC (Encl.sub V y.1 (ptEncl halfF), y.2) (yv - 1 / 2) := by
    constructor
    · have := hy.1.sub (w := V) (ptEncl_spec toVal_halfF)
      simpa using this
    · simpa using hy.2
  have hc : IsC (halfLnTwoPi V, ptEncl zero) (((Real.log (2 * Real.pi) / 2 : ℝ) : ℝ) : ℂ) :=
    ⟨by simpa using halfLnTwoPi_spec hV, by simpa using ptEncl_spec toVal_zero_real⟩
  exact ⟨hx, cAdd_isC hV0 (cSub_isC hV0 (cMul_isC hV0 hym hlog) hy) hc⟩

/-! ### The exponential -/

/-- The cosine or the sine of `θ`, for an enclosure of `θ`: that of the lower end, widened. -/
def trigEncl1 (sn : Bool) (θ : Encl) (w : ℕ) : Encl :=
  Encl.widen w (cosSinAt sn θ.1 (expOf θ.1) w) (Encl.exact (subPrecRound θ.2 θ.1 64 .Ceiling).1)

theorem trigEncl1_spec (sn : Bool) {θ : Encl} {x : ℝ} (h : IsEncl θ x) {w : ℕ} (hw : 64 ≤ w) :
    IsEncl (trigEncl1 sn θ w) (cosSin sn x) := by
  have : NeZero w := ⟨by omega⟩
  obtain ⟨lo, hi, hlo, hhi, h1, h2⟩ := h
  have hb := abs_fval_lt_expOf (isFinite_of_toVal_coe hlo)
  rw [fval_of_toVal_coe hlo] at hb
  have hat := isEncl_of_isEnclW (cosSinAt_spec sn hlo hb hw)
  obtain ⟨r, hr, hr1⟩ := subCeiling_ge hhi hlo 64
  refine IsEncl.widen hat (e := Encl.exact _) ⟨r, r, hr, hr, by linarith, le_rfl, le_rfl⟩ ?_
  refine (abs_cosSin_sub_le sn x lo).trans ?_
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- `(cos θ, sin θ)`: by the correctly rounded functions at the ends if `θ` is in `[0, 1]`, so that a small sine keeps its relative
accuracy. -/
def cgamCis (V : ℕ) (θ : Encl) : CEncl :=
  if le zero θ.1 && le θ.2 one then (antiEncl cosPrecRound θ V, monoEncl sinPrecRound θ V)
  else (trigEncl1 false θ V, trigEncl1 true θ V)

theorem icc_zero_one_subset_cos : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc 0 Real.pi :=
  Set.Icc_subset_Icc le_rfl (by linarith [Real.pi_gt_three])

theorem icc_zero_one_subset_sin : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
  Set.Icc_subset_Icc (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])

theorem endsIn_unit {θ : Encl} {x : ℝ} (h : IsEncl θ x) (h0 : le zero θ.1 = true) (h1 : le θ.2 one = true) :
    EndsIn θ x (Set.Icc (0 : ℝ) 1) := fun {l u} hl hu => by
  obtain ⟨l', u', hl', hu', k1, k2⟩ := h
  rw [hl, Option.some.injEq, EReal.coe_eq_coe_iff] at hl'
  rw [hu, Option.some.injEq, EReal.coe_eq_coe_iff] at hu'
  subst hl' hu'
  have a := (le_eq_true_iff toVal_zero_real hl).mp h0
  have b := (le_eq_true_iff hu toVal_one').mp h1
  exact ⟨⟨a, by linarith⟩, ⟨by linarith, b⟩, ⟨by linarith, by linarith⟩⟩

/-- The enclosures of the sine and of the cosine by the rounded functions, for an enclosure in `[0, 1]`. -/
theorem sinCos_unit_spec {θ : Encl} {x : ℝ} (h : IsEncl θ x) (h0 : le zero θ.1 = true) (h1 : le θ.2 one = true) {V : ℕ} (hV : V ≠ 0) :
    IsEncl (monoEncl sinPrecRound θ V) (Real.sin x) ∧ IsEncl (antiEncl cosPrecRound θ V) (Real.cos x) :=
  ⟨monoEncl_spec (roundsOn_sin.mono (Set.subset_univ _)) (Real.strictMonoOn_sin.monotoneOn.mono icc_zero_one_subset_sin) h
      (endsIn_unit h h0 h1) hV,
    antiEncl_spec (roundsOn_cos.mono (Set.subset_univ _)) (Real.strictAntiOn_cos.antitoneOn.mono icc_zero_one_subset_cos) h
      (endsIn_unit h h0 h1) hV⟩

theorem cgamCis_spec {V : ℕ} (hV : 64 ≤ V) {θ : Encl} {x : ℝ} (h : IsEncl θ x) :
    IsEncl (cgamCis V θ).1 (Real.cos x) ∧ IsEncl (cgamCis V θ).2 (Real.sin x) := by
  unfold cgamCis
  split_ifs with hc
  · rw [Bool.and_eq_true] at hc
    obtain ⟨a, b⟩ := sinCos_unit_spec h hc.1 hc.2 (V := V) (by omega)
    exact ⟨b, a⟩
  · exact ⟨trigEncl1_spec false h hV, trigEncl1_spec true h hV⟩

/-- The exponential of a complex enclosure; `none` if the modulus has no positive enclosure. -/
def cgamExp (V : ℕ) (S : CEncl) : Option CEncl :=
  (expEnclPos? S.1 V).map fun m => (Encl.mulPos V (cgamCis V S.2).1 m, Encl.mulPos V (cgamCis V S.2).2 m)

theorem cgamExp_spec {V : ℕ} (hV : 64 ≤ V) {S q : CEncl} {s : ℂ} (hS : IsC S s) (h : cgamExp V S = some q) : IsC q (Complex.exp s) := by
  have : NeZero V := ⟨by omega⟩
  unfold cgamExp at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨m, hm, rfl⟩ := h
  have hmod := (expEnclPos?_spec hS.1 hV hm).encloses0
  obtain ⟨c1, c2⟩ := cgamCis_spec hV hS.2
  unfold IsC
  rw [Complex.exp_re, Complex.exp_im, mul_comm, mul_comm (Real.exp s.re)]
  exact ⟨c1.mulPos hmod, c2.mulPos hmod⟩

/-! ### The shift -/

/-- The exponent as a natural number, `0` for a negative one. -/
def posExpNat (e : AzInt) : ℕ := if e.sign then e.abs.toNat else 0

/-- The shift `δ` for the real part `x` and the imaginary part `b > 0`: none if `b > 2^(L+1)` or `x ≥ 2^L`, else such that
`x + δ ≥ 2^L`. -/
def cgamShift (V : ℕ) (x b : AzBigExpFloat) (L : ℕ) : ℕ :=
  if lt (powerOf2 (AzNat.ofNat (L + 1)).toAzInt) b || le (powerOf2 (AzNat.ofNat L).toAzInt) x then 0
  else (truncToAzInt (subPrecRound (powerOf2 (AzNat.ofNat L).toAzInt) x V .Ceiling).1).abs.toNat + 1

/-- The rising product `∏_{j<δ} (x + j + ib)`. -/
def cgamRising (V : ℕ) (X B : Encl) : ℕ → CEncl
  | 0 => (ptEncl one, ptEncl zero)
  | j + 1 => cMul V (cgamRising V X B j) (Encl.add V X (Encl.nat j), B)

theorem isC_one : IsC (ptEncl one, ptEncl zero) 1 :=
  ⟨by simpa using ptEncl_spec toVal_one', by simpa using ptEncl_spec toVal_zero_real⟩

theorem cgamRising_spec {V : ℕ} (hV : 64 ≤ V) {X B : Encl} {x bv : ℝ} (hX : IsEncl X x) (hB : IsEncl B bv) :
    ∀ δ : ℕ, IsC (cgamRising V X B δ) (∏ j ∈ range δ, ((⟨x, bv⟩ : ℂ) + j))
  | 0 => by rw [prod_range_zero]; exact isC_one
  | δ + 1 => by
    have : NeZero V := ⟨by omega⟩
    rw [prod_range_succ, cgamRising]
    refine cMul_isC (by omega) (cgamRising_spec hV hX hB δ) ⟨?_, ?_⟩
    · simpa using hX.add (w := V) (isEncl0_nat δ).encloses
    · simpa using hB

/-! ### The core -/

/-- The number of terms of the table of Stirling's series at the working precision `w`. -/
def cgamTermCount (w : ℕ) (X B : Encl) : ℕ :=
  lnGammaTerms w (max (lnGammaShiftExp w + 1) (posExpNat (max (expOf X.2) (expOf B.2))) - 1) + 2

/-- The upper bound of `U = 2|y|/(|y| + Re y)`. -/
def cgamU (V : ℕ) (y : CEncl) : AzBigExpFloat :=
  (Encl.div V (Encl.add V (Encl.sqrt V (cNorm V y)) (Encl.sqrt V (cNorm V y))) (Encl.add V (Encl.sqrt V (cNorm V y)) y.1)).2

/-- The upper bound of `(Re y)^(−2)`. -/
def cgamXi (V : ℕ) (y : CEncl) : AzBigExpFloat := (Encl.div V (Encl.exact one) (Encl.mul V y.1 y.1)).2

/-- **The enclosure of Binet's function `J(y)`** by Stirling's series with `M` terms in the table, for an enclosure `y` with a positive
real part. -/
def cgamMu (V w M : ℕ) (y : CEncl) : CEncl :=
  cgamSeries V (AzNat.tangentNumbers M) (cMul V (cInv V y) (cInv V y)) (cgamU V y) (cgamXi V y) y.2.2
    (powerOf2 (-(AzNat.ofNat (w + 16)).toAzInt)) (M - 1) 1 (cInv V y) (ptEncl zero, ptEncl zero) (cgamU V y) (cgamXi V y)

theorem cgamU_spec {V : ℕ} (hV : 64 ≤ V) {y : CEncl} {yv : ℂ} (hyre : IsEnclPos y.1 yv.re)
    (hn : IsEnclPos (cNorm V y) (Complex.normSq yv)) : UpperOf (cgamU V y) (secSq yv) := by
  have : NeZero V := ⟨by omega⟩
  have hr : IsEnclPos (Encl.sqrt V (cNorm V y)) ‖yv‖ := by rw [Complex.norm_def]; exact hn.sqrt (by omega)
  have := ((hr.add (w := V) (by omega) hr.encloses0).div (w := V) (by omega) (hr.add (w := V) (by omega) hyre.encloses0))
  have e : (‖yv‖ + ‖yv‖) / (‖yv‖ + yv.re) = secSq yv := by rw [secSq]; ring
  rw [e] at this
  exact this.encloses0.encloses.upperOf

theorem cgamXi_spec {V : ℕ} (hV : 64 ≤ V) {y : CEncl} {yv : ℂ} (hyre : IsEnclPos y.1 yv.re) :
    UpperOf (cgamXi V y) ((yv.re ^ 2)⁻¹) := by
  have : NeZero V := ⟨by omega⟩
  have := (isEnclPos_exact toVal_one' one_pos).div (w := V) (by omega) (hyre.mul (w := V) (by omega) hyre)
  rw [one_div, ← sq] at this
  exact this.encloses0.encloses.upperOf

theorem isC_zero : IsC (ptEncl zero, ptEncl zero) 0 :=
  ⟨by simpa using ptEncl_spec toVal_zero_real, by simpa using ptEncl_spec toVal_zero_real⟩

theorem cgamMu_spec {V w M : ℕ} (hV : 64 ≤ V) (hM : 1 ≤ M) {y : CEncl} {yv : ℂ} (hy : IsC y yv) (hyre : IsEnclPos y.1 yv.re)
    (h3 : lt zero (cNorm V y).1 = true) (him : 0 ≤ yv.im) : IsC (cgamMu V w M y) (DLMF.stirlingJ yv) := by
  have hV0 : V ≠ 0 := by omega
  have hn := isEnclPos_of_lt' (cNorm_isEncl hV0 hy) h3
  have hinv : IsC (cInv V y) yv⁻¹ := cInv_isC hV0 hy h3
  have hinv2 : IsC (cMul V (cInv V y) (cInv V y)) ((yv ^ 2)⁻¹) := by
    have := cMul_isC hV0 hinv hinv
    rwa [← mul_inv, ← sq] at this
  have hbU : UpperOf y.2.2 |yv.im| := by
    have := hy.2.upperOf
    rwa [abs_of_nonneg him]
  exact cgamSeries_spec (M := M) hV (pos_of_isEnclPos hyre) hinv2 (cgamU_spec hV hyre hn) (cgamXi_spec hV hyre) hbU _ (M - 1) 1
    (cInv V y) (ptEncl zero, ptEncl zero) (cgamU V y) (cgamXi V y) le_rfl (by omega) (by simpa using hinv)
    (by rw [show (1 : ℕ) - 1 = 0 from rfl, range_zero, sum_empty]; exact isC_zero)
    (by simpa using cgamU_spec hV hyre hn) (by simpa using cgamXi_spec hV hyre)

/-- The shifted argument `y = x + δ + ib`. -/
def cgamY (V : ℕ) (X B : Encl) (δ : ℕ) : CEncl := (Encl.add V X (Encl.nat δ), B)

/-- **`(E, P)` with `Γ(x + ib) = E/P`**, for enclosures `X` of `x > 0` and `B` of `b > 0`: `P` is the rising product of the shift and
`E` the exponential of Stirling's formula at `y = x + δ + ib`. -/
def cgamCore (V w : ℕ) (X B : Encl) : Option (CEncl × CEncl) :=
  let δ := cgamShift V X.1 B.1 (lnGammaShiftExp w)
  let y := cgamY V X B δ
  if lt zero X.1 && lt zero y.1.1 && lt zero (cNorm V y).1 then
    match cgamMain V y with
    | some S => (cgamExp V (cAdd V S (cgamMu V w (cgamTermCount w X B) y))).map fun E => (E, cgamRising V X B δ)
    | none => none
  else none

theorem cgamCore_spec {V w : ℕ} (hV : 64 ≤ V) {X B : Encl} {x bv : ℝ} (hX : IsEncl X x) (hB : IsEncl B bv) (hb0 : 0 < bv)
    {E P : CEncl} (h : cgamCore V w X B = some (E, P)) :
    0 < x ∧ ∃ δ : ℕ, IsC P (∏ j ∈ range δ, ((⟨x, bv⟩ : ℂ) + j)) ∧
      IsC E (Complex.Gamma ⟨x, bv⟩ * ∏ j ∈ range δ, ((⟨x, bv⟩ : ℂ) + j)) := by
  have : NeZero V := ⟨by omega⟩
  have hV0 : V ≠ 0 := by omega
  unfold cgamCore at h
  dsimp only at h
  split_ifs at h with hc
  rw [Bool.and_eq_true, Bool.and_eq_true] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  set δ := cgamShift V X.1 B.1 (lnGammaShiftExp w) with hδ
  set y : CEncl := cgamY V X B δ with hyd
  set yv : ℂ := (⟨x, bv⟩ : ℂ) + δ with hyv
  have hx : 0 < x := pos_of_isEnclPos (isEnclPos_of_lt' hX h1)
  have hy : IsC y yv := ⟨by simpa [hyv, hyd, cgamY] using hX.add (w := V) (isEncl0_nat δ).encloses, by simpa [hyv, hyd, cgamY] using hB⟩
  have hyre := isEnclPos_of_lt' hy.1 h2
  have hμ := cgamMu_spec (w := w) (M := cgamTermCount w X B) hV (by unfold cgamTermCount; omega) hy hyre h3 (by simp [hyv, hb0.le])
  split at h
  · next S hS =>
    obtain ⟨-, hS'⟩ := cgamMain_spec hV hy hS
    rw [Option.map_eq_some_iff] at h
    obtain ⟨E', hE', hEP⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEP
    have hE := cgamExp_spec hV (cAdd_isC hV0 hS' hμ) hE'
    refine ⟨hx, δ, cgamRising_spec hV hX hB δ, ?_⟩
    rw [CGamma.gamma_mul_prod_eq_exp (by simpa using hx) δ]
    exact hE
  · exact absurd h (by simp)

/-! ### The sine of the reflection formula -/

/-- `1/4`. -/
def quarterF : AzBigExpFloat := one <<< AzInt.ofInt (-2)

theorem toVal_quarterF : quarterF.toVal = some (((1 / 4 : ℝ) : ℝ) : EReal) := by
  have := toVal_shiftLeft_of_toVal toVal_one' (AzInt.ofInt (-2))
  rw [quarterF, this, AzInt.toInt_ofInt]
  norm_num

/-- `π` times a nonnegative enclosure. -/
def piMul (V : ℕ) (A : Encl) : Encl := Encl.mulPos V A (clampNonneg (Encl.pi V).1, (Encl.pi V).2)

theorem isEncl0_pi {V : ℕ} (hV : 64 ≤ V) : IsEncl0 (clampNonneg (Encl.pi V).1, (Encl.pi V).2) Real.pi :=
  (enclosesPos_pi hV).encloses0.encloses.clamp0 Real.pi_pos.le

theorem piMul_spec {V : ℕ} (hV : 64 ≤ V) {A : Encl} {D : ℝ} (hA : IsEncl A D) : IsEncl (piMul V A) (Real.pi * D) := by
  have : NeZero V := ⟨by omega⟩
  rw [mul_comm]
  exact hA.mulPos (isEncl0_pi hV)

/-- The enclosures of `sin (πD)` and `cos (πD)` for `0 ≤ D ≤ 1/2`, from enclosures `A` of `D` and `A'` of `1/2 − D`: the circular
functions are taken at `πD` for `D ≤ 1/4` and at `π(1/2 − D)` beyond, so that their arguments are in `[0, 1]`, where the correctly
rounded functions at the ends give enclosures; `none` if a test fails. -/
def cgamTrigPi (V : ℕ) (A A' : Encl) : Option (Encl × Encl) :=
  if le A.2 quarterF then
    if le zero (piMul V A).1 && le (piMul V A).2 one then
      some (monoEncl sinPrecRound (piMul V A) V, antiEncl cosPrecRound (piMul V A) V)
    else none
  else
    if le zero (piMul V A').1 && le (piMul V A').2 one then
      some (antiEncl cosPrecRound (piMul V A') V, monoEncl sinPrecRound (piMul V A') V)
    else none

theorem cgamTrigPi_spec {V : ℕ} (hV : 64 ≤ V) {A A' : Encl} {D : ℝ} (hA : IsEncl A D) (hA' : IsEncl A' (1 / 2 - D)) {s c : Encl}
    (h : cgamTrigPi V A A' = some (s, c)) : IsEncl s (Real.sin (Real.pi * D)) ∧ IsEncl c (Real.cos (Real.pi * D)) := by
  have hV0 : V ≠ 0 := by omega
  unfold cgamTrigPi at h
  split_ifs at h with h1 h2 h3
  · rw [Bool.and_eq_true] at h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact sinCos_unit_spec (piMul_spec hV hA) h2.1 h2.2 hV0
  · rw [Bool.and_eq_true] at h3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨k1, k2⟩ := sinCos_unit_spec (piMul_spec hV hA') h3.1 h3.2 hV0
    have e : Real.pi * (1 / 2 - D) = Real.pi / 2 - Real.pi * D := by ring
    rw [e, Real.sin_pi_div_two_sub] at k1
    rw [e, Real.cos_pi_div_two_sub] at k2
    exact ⟨k2, k1⟩

/-- The enclosure with a nonnegative lower end by an increasing nonnegative function. -/
theorem monoEncl_spec0 {F : RoundFn} {f : ℝ → ℝ} {S : Set ℝ} (hF : RoundsOn F f S) (hf : MonotoneOn f S) (h0 : ∀ a ∈ S, 0 ≤ f a)
    {q : Encl} {x : ℝ} (hq : IsEncl q x) (hS : EndsIn q x S) {w : ℕ} (hw : w ≠ 0) : IsEncl0 (monoEncl F q w) (f x) := by
  have : NeZero w := ⟨hw⟩
  obtain ⟨l, h, hl, hh, h1, h2⟩ := hq
  obtain ⟨sl, sh, sx⟩ := hS hl hh
  obtain ⟨u, hu, u1, u0⟩ := roundVal_floor_spec w (f l)
  obtain ⟨v, hv, v1, -⟩ := roundVal_ceiling_abs w (f h)
  refine ⟨u, v, ?_, ?_, u0 (h0 l sl), u1.trans (hf sl sx h1), (hf sx sh h2).trans v1⟩
  · show (F q.1 w .Floor).1.toVal = _
    rw [hF hl sl]; exact hu
  · show (F q.2 w .Ceiling).1.toVal = _
    rw [hF hh sh]; exact hv

theorem monotoneOn_cosh : MonotoneOn Real.cosh (Set.Ici 0) := fun x hx y hy hxy =>
  Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hx, abs_of_nonneg hy]; exact hxy)

theorem endsIn_ici {q : Encl} {x : ℝ} (h : IsEnclPos q x) : EndsIn q x (Set.Ici (0 : ℝ)) := fun {l u} hl hu => by
  obtain ⟨l', u', hl', hu', k0, k1, k2⟩ := h
  rw [hl, Option.some.injEq, EReal.coe_eq_coe_iff] at hl'
  rw [hu, Option.some.injEq, EReal.coe_eq_coe_iff] at hu'
  subst hl' hu'
  exact ⟨k0.le, by simp only [Set.mem_Ici]; linarith, by simp only [Set.mem_Ici]; linarith⟩

/-- **The enclosure of `sin (π (a + ib))`** for `b > 0`: `(−1)^k (sin (πd) cosh (πb) + i cos (πd) sinh (πb))` for `a = k + d`, from
the enclosures `A` of `|d|`, `A'` of `1/2 − |d|` and `B` of `b`; `neg` tells whether `d < 0`, and `odd` whether `k` is odd. -/
def cgamSinPi (V : ℕ) (neg odd : Bool) (A A' B : Encl) : Option CEncl :=
  match cgamTrigPi V A A' with
  | none => none
  | some (s, c) =>
    let q : CEncl := (Encl.mulPos V (if neg then negE s else s) (monoEncl coshPrecRound (Encl.mul V B (Encl.pi V)) V),
      Encl.mulPos V c (monoEncl sinhPrecRound (Encl.mul V B (Encl.pi V)) V))
    some (if odd then negC q else q)

theorem cgamSinPi_spec {V : ℕ} (hV : 64 ≤ V) {neg odd : Bool} {A A' B : Encl} {av bv d : ℝ} {k : ℤ} (hav : av = k + d)
    (hneg : if neg then d ≤ 0 else 0 ≤ d) (hodd : odd = true ↔ Odd k) (hA : IsEncl A |d|) (hA' : IsEncl A' (1 / 2 - |d|))
    (hB : IsEnclPos B bv) {q : CEncl} (h : cgamSinPi V neg odd A A' B = some q) :
    IsC q (Complex.sin (Real.pi * (⟨av, bv⟩ : ℂ))) := by
  have : NeZero V := ⟨by omega⟩
  have hV0 : V ≠ 0 := by omega
  unfold cgamSinPi at h
  split at h
  · exact absurd h (by simp)
  · next s c hsc =>
    obtain ⟨hs, hc⟩ := cgamTrigPi_spec hV hA hA' hsc
    obtain rfl := Option.some.inj h
    have hBπ : IsEnclPos (Encl.mul V B (Encl.pi V)) (bv * Real.pi) := hB.mul (w := V) (by omega) (enclosesPos_pi hV)
    have hBπ0 : 0 < bv * Real.pi := pos_of_isEnclPos hBπ
    have hch := monoEncl_spec0 (roundsOn_cosh.mono (Set.subset_univ _)) monotoneOn_cosh (fun a _ => (Real.cosh_pos a).le)
      hBπ.encloses0.encloses (endsIn_ici hBπ) hV0
    have hsh := monoEncl_spec0 (roundsOn_sinh.mono (Set.subset_univ _)) (Real.sinh_strictMono.monotone.monotoneOn _)
      (fun a ha => Real.sinh_nonneg_iff.mpr ha) hBπ.encloses0.encloses (endsIn_ici hBπ) hV0
    have hs' : IsEncl (if neg then negE s else s) (Real.sin (Real.pi * d)) := by
      cases neg
      · simp only [Bool.false_eq_true, ↓reduceIte] at hneg ⊢
        rwa [abs_of_nonneg hneg] at hs
      · simp only [↓reduceIte] at hneg ⊢
        have := isEncl_neg hs
        rwa [abs_of_nonpos hneg, mul_neg, Real.sin_neg, neg_neg] at this
    have hc' : IsEncl c (Real.cos (Real.pi * d)) := by
      rcases le_total 0 d with hd0 | hd0
      · rwa [abs_of_nonneg hd0] at hc
      · rwa [abs_of_nonpos hd0, mul_neg, Real.cos_neg] at hc
    have hq : IsC (Encl.mulPos V (if neg then negE s else s) (monoEncl coshPrecRound (Encl.mul V B (Encl.pi V)) V),
        Encl.mulPos V c (monoEncl sinhPrecRound (Encl.mul V B (Encl.pi V)) V))
        (⟨Real.sin (Real.pi * d) * Real.cosh (Real.pi * bv), Real.cos (Real.pi * d) * Real.sinh (Real.pi * bv)⟩ : ℂ) := by
      constructor
      · have := hs'.mulPos (W := V) hch
        rwa [mul_comm bv] at this
      · have := hc'.mulPos (W := V) hsh
        rwa [mul_comm bv] at this
    have hz : (⟨av, bv⟩ : ℂ) = ((k : ℤ) : ℂ) + (d : ℂ) + (bv : ℂ) * I := by
      apply Complex.ext <;> simp [hav]
    rw [hz, CGamma.sin_pi_mul_eq]
    by_cases ho : odd = true
    · rw [ite_eq_left ho, (hodd.mp ho).neg_one_zpow]
      simpa using negC_isC hq
    · have heven : Even k := Int.not_odd_iff_even.mp fun h' => ho (hodd.mpr h')
      rw [ite_eq_right ho, heven.neg_one_zpow]
      simpa using hq

/-! ### The enclosure -/

theorem ne_zero_of_cNorm_pos {V : ℕ} (hV : V ≠ 0) {p : CEncl} {z : ℂ} (hp : IsC p z) (h : lt zero (cNorm V p).1 = true) : z ≠ 0 :=
  Complex.normSq_pos.mp (pos_of_isEnclPos (isEnclPos_of_lt' (cNorm_isEncl hV hp) h))

/-- **The enclosure of `Γ(a + ib)`** from enclosures: `B` of `b > 0`; without the reflection (`refl = false`) `X` of `a ≥ 1/2`; with
it `X` of `1 − a`, and `A`, `A'`, `neg`, `odd` for the sine as in `cgamSinPi`. -/
def cgamBoxE (V w : ℕ) (refl : Bool) (X B : Encl) (neg odd : Bool) (A A' : Encl) : Option CEncl :=
  if lt zero B.1 then
    if refl then
      match cgamCore V w X B, cgamSinPi V neg odd A A' B with
      | some (E, P), some s =>
        if lt zero (cNorm V (cMul V s (conjC E))).1 then
          some (cDiv V (cMul V (Encl.pi V, ptEncl zero) (conjC P)) (cMul V s (conjC E)))
        else none
      | _, _ => none
    else
      match cgamCore V w X B with
      | some (E, P) => if lt zero (cNorm V P).1 then some (cDiv V E P) else none
      | none => none
  else none

/-- `cgamBoxE` without the reflection encloses `Γ`. -/
theorem cgamBoxE_spec_direct {V w : ℕ} (hV : 64 ≤ V) {X B : Encl} {neg odd : Bool} {A A' : Encl} {av bv : ℝ} (hX : IsEncl X av)
    (hB : IsEncl B bv) {q : CEncl} (h : cgamBoxE V w false X B neg odd A A' = some q) : IsC q (Complex.Gamma ⟨av, bv⟩) := by
  have hV0 : V ≠ 0 := by omega
  unfold cgamBoxE at h
  by_cases hb : lt zero B.1 = true
  swap
  · rw [ite_eq_right hb] at h
    exact absurd h (by simp)
  rw [ite_eq_left hb, ite_eq_right (by simp)] at h
  have hb0 : 0 < bv := pos_of_isEnclPos (isEnclPos_of_lt' hB hb)
  split at h
  · next E P hEP =>
    split_ifs at h with hpos
    obtain rfl := Option.some.inj h
    obtain ⟨-, δ, hP, hE⟩ := cgamCore_spec hV hX hB hb0 hEP
    have hP0 := ne_zero_of_cNorm_pos hV0 hP hpos
    have := cDiv_isC hV0 hE hP hpos
    rwa [mul_div_cancel_right₀ _ hP0] at this
  · exact absurd h (by simp)

/-- `cgamBoxE` with the reflection encloses `Γ`. -/
theorem cgamBoxE_spec_refl {V w : ℕ} (hV : 64 ≤ V) {X B : Encl} {neg odd : Bool} {A A' : Encl} {av bv d : ℝ} {k : ℤ}
    (hX : IsEncl X (1 - av)) (hB : IsEncl B bv) (hav : av = k + d) (hneg : if neg then d ≤ 0 else 0 ≤ d) (hodd : odd = true ↔ Odd k)
    (hA : IsEncl A |d|) (hA' : IsEncl A' (1 / 2 - |d|)) {q : CEncl} (h : cgamBoxE V w true X B neg odd A A' = some q) :
    IsC q (Complex.Gamma ⟨av, bv⟩) := by
  have hV0 : V ≠ 0 := by omega
  unfold cgamBoxE at h
  by_cases hb : lt zero B.1 = true
  swap
  · rw [ite_eq_right hb] at h
    exact absurd h (by simp)
  rw [ite_eq_left hb, ite_eq_left rfl] at h
  have hBp := isEnclPos_of_lt' hB hb
  have hb0 : 0 < bv := pos_of_isEnclPos hBp
  split at h
  · next E P s hEP hs =>
    split_ifs at h with hpos
    obtain rfl := Option.some.inj h
    obtain ⟨-, δ, hP, hE⟩ := cgamCore_spec hV hX hB hb0 hEP
    have hS := cgamSinPi_spec hV hav hneg hodd hA hA' hBp hs
    set z : ℂ := ⟨av, bv⟩ with hz
    set u : ℂ := ⟨1 - av, bv⟩ with hu
    have h1z : 1 - z = (starRingEnd ℂ) u := by apply Complex.ext <;> simp [hz, hu]
    have hrefl := CGamma.gamma_reflect (z := z) (by simp [hz, hb0.ne'])
    rw [h1z, Complex.Gamma_conj] at hrefl
    have hden := cMul_isC hV0 hS (conjC_isC hE)
    have hnum := cMul_isC hV0 (p := (Encl.pi V, ptEncl zero)) (z := (Real.pi : ℂ))
      ⟨by simpa using (enclosesPos_pi hV).encloses0.encloses, by simpa using ptEncl_spec toVal_zero_real⟩ (conjC_isC hP)
    have hden0 := ne_zero_of_cNorm_pos hV0 hden hpos
    have := cDiv_isC hV0 hnum hden hpos
    have e : Complex.Gamma z = (Real.pi : ℂ) * (starRingEnd ℂ) (∏ j ∈ range δ, (u + j))
        / (Complex.sin (Real.pi * z) * (starRingEnd ℂ) (Complex.Gamma u * ∏ j ∈ range δ, (u + j))) := by
      rw [eq_div_iff hden0, map_mul]
      linear_combination ((starRingEnd ℂ) (∏ j ∈ range δ, (u + j))) * hrefl
    rw [e]
    exact this
  · exact absurd h (by simp)

/-! ### Floats -/

/-- The precision of the computation at the working precision `w`: the bits that Stirling's formula loses to the size of the argument
and to the shift are added. -/
def cgamPrecOf (e w : ℕ) : ℕ := w + 2 * lnGammaShiftExp w + 2 * w.log2 + e + 2 * (e + lnGammaShiftExp w).log2 + 64

/-- The precision of the computation for the float `a + ib`. -/
def cgamPrec (a b : AzBigExpFloat) (w : ℕ) : ℕ := cgamPrecOf (posExpNat (max (expOf a) (expOf b))) w

/-- An integer within `1/2` of `a`. -/
def cgamNearInt (a : AzBigExpFloat) : AzInt :=
  if sumIsNeg [a, -(ofAzInt (truncToAzInt a)), halfF] then truncToAzInt a - 1
  else if sumIsNeg [ofAzInt (truncToAzInt a), halfF, -a] then truncToAzInt a + 1
  else truncToAzInt a

/-- The exact terms of `|a − k|` for `k = cgamNearInt a`. -/
def cgamAbsD (a : AzBigExpFloat) : List AzBigExpFloat :=
  if sumIsNeg [a, -(ofAzInt (cgamNearInt a))] then negL [a, -(ofAzInt (cgamNearInt a))] else [a, -(ofAzInt (cgamNearInt a))]

/-- **The enclosure of `Γ(a + ib)`** for finite floats `a` and `b > 0` at the working precision `w`; `none` if a test fails. -/
def cgamBox (a b : AzBigExpFloat) (w : ℕ) : Option CEncl :=
  if le halfF a then
    cgamBoxE (cgamPrec a b w) w false (ptEncl a) (ptEncl b) false false (ptEncl zero) (ptEncl zero)
  else
    cgamBoxE (cgamPrec a b w) w true (sumEncl [one, -a] (cgamPrec a b w)) (ptEncl b) (sumIsNeg [a, -(ofAzInt (cgamNearInt a))])
      (cgamNearInt a).isOdd (sumEncl (cgamAbsD a) (cgamPrec a b w)) (sumEncl (halfF :: negL (cgamAbsD a)) (cgamPrec a b w))

theorem le_cgamPrec (a b : AzBigExpFloat) (w : ℕ) : w + 64 ≤ cgamPrec a b w := by unfold cgamPrec cgamPrecOf; omega

/-- The facts about the reduction of the real part. -/
theorem cgamAbsD_spec {a : AzBigExpFloat} {av : ℝ} (ha : a.toVal = some (av : EReal)) :
    ListV (cgamAbsD a) |av - (cgamNearInt a).toInt| ∧
      (if sumIsNeg [a, -(ofAzInt (cgamNearInt a))] then av - (cgamNearInt a).toInt ≤ 0 else 0 ≤ av - (cgamNearInt a).toInt) := by
  set k := cgamNearInt a with hk
  set d : ℝ := av - k.toInt with hd
  have hdl : ListV [a, -(ofAzInt k)] d :=
    (ListV.cons ha (ListV.single (toVal_neg_of_coe (toVal_ofAzInt k)))).congr (by rw [hd]; ring)
  have hneg := hdl.isNeg
  unfold cgamAbsD
  rw [← hk]
  by_cases hc : sumIsNeg [a, -(ofAzInt k)] = true
  · rw [ite_eq_left hc, ite_eq_left hc]
    exact ⟨hdl.neg.congr (abs_of_neg (hneg.mp hc)).symm, (hneg.mp hc).le⟩
  · rw [ite_eq_right hc, ite_eq_right hc]
    have h0 : 0 ≤ d := not_lt.mp fun hlt => hc (hneg.mpr hlt)
    exact ⟨hdl.congr (abs_of_nonneg h0).symm, h0⟩

/-- **`cgamBox` encloses `Γ(a + ib)`.** -/
theorem cgamBox_spec {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal)) (hb : b.toVal = some (bv : EReal))
    (_hb0 : 0 < bv) {w : ℕ} (_hw : 64 ≤ w) {q : CEncl} (h : cgamBox a b w = some q) : IsC q (Complex.Gamma ⟨av, bv⟩) := by
  have hV : 64 ≤ cgamPrec a b w := by have := le_cgamPrec a b w; omega
  have hV0 : cgamPrec a b w ≠ 0 := by omega
  unfold cgamBox at h
  by_cases hhalf : le halfF a = true
  · rw [ite_eq_left hhalf] at h
    exact cgamBoxE_spec_direct hV (ptEncl_spec ha) (ptEncl_spec hb) h
  · rw [ite_eq_right hhalf] at h
    obtain ⟨hD, hneg⟩ := cgamAbsD_spec ha
    have hX : ListV [one, -a] (1 - av) := (ListV.cons toVal_one' (ListV.single (toVal_neg_of_coe ha))).congr (by ring)
    have hA' : ListV (halfF :: negL (cgamAbsD a)) (1 / 2 - |av - (cgamNearInt a).toInt|) :=
      (ListV.cons toVal_halfF hD.neg).congr (by ring)
    exact cgamBoxE_spec_refl hV (hX.isEncl hV0) (ptEncl_spec hb) (k := (cgamNearInt a).toInt)
      (d := av - (cgamNearInt a).toInt) (by ring) hneg (AzInt.isOdd_iff _) (hD.isEncl hV0) (hA'.isEncl hV0) h

end Azurite.AzBigExpFloat
