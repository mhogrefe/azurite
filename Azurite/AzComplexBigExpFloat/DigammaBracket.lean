/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.LnGammaConv
public import Azurite.Theory.Transcendental.DigammaComplex

@[expose] public section

/-!
# The enclosure of the complex digamma function

`cpsiBox a b w` encloses the two parts of `ψ(a + ib)` for finite floats `a` and `b > 0`, at the working precision `w`
(`cpsiBox_spec`); `none` if a test fails.  It is `cpsiBoxE` at exact enclosures.  The pieces are those of the enclosure of `Γ`
(`GammaBracket.lean`):

* **Without the reflection**, `Re u > 0`: `ψ(u) = Log y − 1/(2y) + ν(y) − ∑_{j<δ} 1/(u + j)` with `y = u + δ` (the shift of `Γ`),
  and `ν(y) = ∑_{k<n} (−1)^k c_k / y^(2k) + R_n(y)`, `c_k = |B_{2k}|/(2k)`, the series of DLMF 5.11.2, summed until the bound
  `U^(n+1) c_n / |y|^(2n)` of its remainder (`CGamma.norm_psiRem_le`) is below the tolerance, or to the end of the table.
* **The reflection formula**, `a < 1/2`, `a = k + d`: with `s = sin (π|d|)`, `c = cos (π|d|)`, `S = sinh (πb)`, `C = cosh (πb)`,
  `Re ψ(a + ib) = Re ψ(1 − a + ib) ∓ π s c/(s² + S²)` (the sign that of `d`) and
  `Im ψ(a + ib) = −Im ψ(1 − a + ib) + π S C/(s² + S²)` (`CGamma.digamma_reflect_parts`): the cotangent is formed without a
  cancellation.

The working precision is that of `Γ` with as many bits more as `b` is below `1` (at most `w/2 + 8`): the imaginary part is about
`b ψ′(a)` for a small `b`, and this enclosure is accurate to an absolute error.  A still smaller `b` is the subject of
`DigammaNear.lean`.
-/

namespace Azurite.AzBigExpFloat

open Finset
open Complex (I)

/-! ### The series -/

/-- The enclosure of the positive coefficient `c_k = T_k / (4^(2k) − 2^(2k))` of the series of `ψ`, from the table `T` of tangent
numbers. -/
def cpsiCoeff (V : ℕ) (T : Array AzNat) (k : ℕ) : Encl :=
  Encl.div V (Encl.exact (ofAzNat (T.getD (k - 1) 0)))
    (Encl.exact (ofAzNat (((1 : AzNat) <<< (4 * k)) - ((1 : AzNat) <<< (2 * k)))))

theorem cpsiCoeff_spec {V : ℕ} [NeZero V] {M k : ℕ} (hk : 1 ≤ k) (hkM : k ≤ M) :
    IsEncl0 (cpsiCoeff V (AzNat.tangentNumbers M) k) (psiCoeffT k) := by
  have hT := AzNat.toNat_tangentNumbers hk hkM
  have hTr : ((((AzNat.tangentNumbers M).getD (k - 1) 0).toNat : ℕ) : ℝ) = (BZ.tangentNumber k : ℝ) := by exact_mod_cast hT
  have hle : 2 ^ (2 * k) ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hD : (((((1 : AzNat) <<< (4 * k)) - ((1 : AzNat) <<< (2 * k))).toNat : ℕ) : ℝ) = (4 : ℝ) ^ (2 * k) - 2 ^ (2 * k) := by
    rw [AzNat.toNat_sub, AzNat.toNat_hShiftLeft, AzNat.toNat_hShiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq, AzNat.toNat_one,
      one_mul, one_mul]
    push_cast [Nat.cast_sub hle]
    rw [show (4 : ℝ) ^ (2 * k) = 2 ^ (4 * k) by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf]
  have hDpos := four_pow_sub_two_pow_pos hk
  have hnum : IsEncl0 (Encl.exact (ofAzNat ((AzNat.tangentNumbers M).getD (k - 1) 0))) (BZ.tangentNumber k : ℝ) := by
    rw [← hTr]
    exact ⟨_, _, toVal_ofAzNat _, toVal_ofAzNat _, Nat.cast_nonneg _, le_rfl, le_rfl⟩
  have hden : IsEnclPos (Encl.exact (ofAzNat (((1 : AzNat) <<< (4 * k)) - ((1 : AzNat) <<< (2 * k)))))
      ((4 : ℝ) ^ (2 * k) - 2 ^ (2 * k)) := by
    rw [← hD]
    exact ⟨_, _, toVal_ofAzNat _, toVal_ofAzNat _, by rw [hD]; exact hDpos, le_rfl, le_rfl⟩
  exact hnum.div (w := V) hden

/-- The term of index `k` without its sign, `c_k / y^(2k)`, from the enclosure `p` of `y^(−2k)`. -/
def cpsiTerm (V : ℕ) (T : Array AzNat) (k : ℕ) (p : CEncl) : CEncl :=
  (Encl.mulPos V p.1 (cpsiCoeff V T k), Encl.mulPos V p.2 (cpsiCoeff V T k))

/-- The series is closed before the term of index `k`: the remainder is at most `u |τ_k|`, `u ≥ U^(k+1)`. -/
def cpsiClose (V : ℕ) (T : Array AzNat) (k : ℕ) (p acc : CEncl) (u : AzBigExpFloat) : CEncl :=
  widenC V acc (mulUp V u (radE V (cpsiTerm V T k p))) (mulUp V u (radE V (cpsiTerm V T k p)))

/-- **The series of `ν(y) = ψ(y) − Log y + 1/(2y)`** from the term of index `k` on: `p` encloses `y^(−2k)`, `acc` the terms before
`k`, `u ≥ U^(k+1)`.  It ends when the bound of the remainder is below `tol`, or with the table. -/
def cpsiSeries (V : ℕ) (T : Array AzNat) (inv2 : CEncl) (U tol : AzBigExpFloat) : ℕ → ℕ → CEncl → CEncl → AzBigExpFloat → CEncl
  | 0, k, p, acc, u => cpsiClose V T k p acc u
  | fuel + 1, k, p, acc, u =>
    if le (mulUp V u (radE V (cpsiTerm V T k p))) tol then cpsiClose V T k p acc u
    else
      cpsiSeries V T inv2 U tol fuel (k + 1) (cMul V p inv2)
        (if k % 2 = 1 then cSub V acc (cpsiTerm V T k p) else cAdd V acc (cpsiTerm V T k p)) (mulUp V u U)

section Series

variable {V : ℕ} {y : ℂ} {inv2 : CEncl} {U : AzBigExpFloat} {M : ℕ}

theorem cpsiTerm_spec (hV : 64 ≤ V) {k : ℕ} (hk : 1 ≤ k) (hkM : k ≤ M) {p : CEncl} (hp : IsC p ((y ^ (2 * k))⁻¹)) :
    IsC (cpsiTerm V (AzNat.tangentNumbers M) k p) ((psiCoeffT k : ℂ) * (y ^ (2 * k))⁻¹) := by
  have : NeZero V := ⟨by omega⟩
  have hc := cpsiCoeff_spec (V := V) hk hkM
  unfold IsC
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_comm, mul_comm (psiCoeffT k)]
  exact ⟨hp.1.mulPos hc, hp.2.mulPos hc⟩

/-- The term without its sign, and the term of the series. -/
theorem psiCoeff_mul_inv_eq {k : ℕ} (hk : 1 ≤ k) (y : ℂ) :
    (psiCoeffT k : ℂ) * (y ^ (2 * k))⁻¹ = (((-1 : ℝ) ^ k : ℝ) : ℂ) * CGamma.psiTermC (k - 1) y := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [CGamma.psiTermC, show j + 1 - 1 = j by omega, show 2 * (j + 1) = 2 * j + 2 by ring]
  have h : ((-1 : ℝ) ^ (j + 1)) * ((-1 : ℝ) ^ (j + 1)) = 1 := by rw [← mul_pow]; norm_num
  have h' : (((-1 : ℝ) ^ (j + 1) : ℝ) : ℂ) * (((-1 : ℝ) ^ (j + 1) : ℝ) : ℂ) = 1 := by exact_mod_cast h
  push_cast at h' ⊢
  rw [div_eq_mul_inv]
  linear_combination (-(psiCoeffT (j + 1) : ℂ) * (y ^ (2 * j + 2))⁻¹) * h'

theorem cpsiClose_spec (hV : 64 ≤ V) (hy : 0 < y.re) {k : ℕ} (hk : 1 ≤ k) (hkM : k ≤ M) {p acc : CEncl} {u : AzBigExpFloat}
    (hp : IsC p ((y ^ (2 * k))⁻¹)) (hacc : IsC acc (∑ i ∈ range (k - 1), CGamma.psiTermC i y))
    (hu : UpperOf u (secSq y ^ (k + 1))) :
    IsC (cpsiClose V (AzNat.tangentNumbers M) k p acc u) (CGamma.psiNuC y) := by
  have hV0 : V ≠ 0 := by omega
  have hys := CGamma.mem_slitPlane_of_re_pos hy
  have hy0 := Complex.slitPlane_ne_zero hys
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hU1 : 1 ≤ secSq y := CGamma.one_le_secSq hy
  have hc := psiCoeffT_pos hk
  have hτ := cpsiTerm_spec hV hk hkM hp
  have hτn : ‖(psiCoeffT k : ℂ) * (y ^ (2 * k))⁻¹‖ = psiCoeffT k / ‖y‖ ^ (2 * k) := by
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, div_eq_mul_inv]
  have hRn : ‖DLMF.psiRem k y‖ ≤ secSq y ^ (k + 1) * (psiCoeffT k / ‖y‖ ^ (2 * k)) := CGamma.norm_psiRem_le hk hy
  obtain ⟨r, hr, hr1⟩ := radE_spec hV hτ
  rw [hτn] at hr1
  obtain ⟨v, hv, hv1⟩ := hu.mul hV0 ⟨r, hr, hr1⟩ (by positivity) (by positivity)
  have hN := CGamma.psiNuC_eq_sum_add hk y
  unfold cpsiClose
  refine widenC_isC hV0 hacc ⟨v, hv, ?_⟩ ⟨v, hv, ?_⟩
  · rw [hN, ← Complex.sub_re, add_sub_cancel_left]
    exact (Complex.abs_re_le_norm _).trans (hRn.trans hv1)
  · rw [hN, ← Complex.sub_im, add_sub_cancel_left]
    exact (Complex.abs_im_le_norm _).trans (hRn.trans hv1)

/-- **The series encloses `ν(y)`.** -/
theorem cpsiSeries_spec (hV : 64 ≤ V) (hy : 0 < y.re) (hinv2 : IsC inv2 ((y ^ 2)⁻¹)) (hU : UpperOf U (secSq y))
    (tol : AzBigExpFloat) :
    ∀ (fuel k : ℕ) (p acc : CEncl) (u : AzBigExpFloat), 1 ≤ k → k + fuel = M → IsC p ((y ^ (2 * k))⁻¹) →
      IsC acc (∑ i ∈ range (k - 1), CGamma.psiTermC i y) → UpperOf u (secSq y ^ (k + 1)) →
      IsC (cpsiSeries V (AzNat.tangentNumbers M) inv2 U tol fuel k p acc u) (CGamma.psiNuC y)
  | 0, k, p, acc, u, hk, hkM, hp, hacc, hu => by
    rw [cpsiSeries]
    exact cpsiClose_spec hV hy hk (by omega) hp hacc hu
  | fuel + 1, k, p, acc, u, hk, hkM, hp, hacc, hu => by
    rw [cpsiSeries]
    by_cases hc : le (mulUp V u (radE V (cpsiTerm V (AzNat.tangentNumbers M) k p))) tol = true
    · rw [ite_eq_left hc]
      exact cpsiClose_spec hV hy hk (by omega) hp hacc hu
    · rw [ite_eq_right hc]
      have hV0 : V ≠ 0 := by omega
      have hU0 : 0 ≤ secSq y := by
        have := CGamma.one_le_secSq hy
        unfold secSq
        linarith
      have hτ := cpsiTerm_spec (M := M) hV hk (by omega) hp
      rw [psiCoeff_mul_inv_eq hk] at hτ
      have hacc' : IsC (if k % 2 = 1 then cSub V acc (cpsiTerm V (AzNat.tangentNumbers M) k p)
          else cAdd V acc (cpsiTerm V (AzNat.tangentNumbers M) k p)) (∑ i ∈ range (k + 1 - 1), CGamma.psiTermC i y) := by
        rw [show k + 1 - 1 = (k - 1) + 1 by omega, sum_range_succ]
        by_cases hodd : k % 2 = 1
        · rw [ite_eq_left hodd]
          have e : (((-1 : ℝ) ^ k : ℝ) : ℂ) = -1 := by
            have : Odd k := by rw [Nat.odd_iff]; omega
            rw [this.neg_one_pow]; simp
          rw [e, neg_one_mul] at hτ
          have := cSub_isC hV0 hacc hτ
          rwa [sub_neg_eq_add] at this
        · rw [ite_eq_right hodd]
          have e : (((-1 : ℝ) ^ k : ℝ) : ℂ) = 1 := by
            have : Even k := by rw [Nat.even_iff]; omega
            rw [this.neg_one_pow]; simp
          rw [e, one_mul] at hτ
          exact cAdd_isC hV0 hacc hτ
      refine cpsiSeries_spec hV hy hinv2 hU tol fuel (k + 1) _ _ _ (by omega) (by omega) ?_ hacc' ?_
      · have := cMul_isC hV0 hp hinv2
        rwa [← mul_inv, ← pow_add, show 2 * k + 2 = 2 * (k + 1) by ring] at this
      · have := hu.mul hV0 hU (by positivity) hU0
        rwa [← pow_succ] at this

end Series

/-- **The enclosure of `ν(y) = ψ(y) − Log y + 1/(2y)`** by its series with `M` terms in the table, for an enclosure `y` with a positive
real part. -/
def cpsiNu (V w M : ℕ) (y : CEncl) : CEncl :=
  cpsiSeries V (AzNat.tangentNumbers M) (cMul V (cInv V y) (cInv V y)) (cgamU V y)
    (powerOf2 (-(AzNat.ofNat (w + 16)).toAzInt)) (M - 1) 1 (cMul V (cInv V y) (cInv V y)) (ptEncl zero, ptEncl zero)
    (mulUp V (cgamU V y) (cgamU V y))

theorem cpsiNu_spec {V w M : ℕ} (hV : 64 ≤ V) (hM : 1 ≤ M) {y : CEncl} {yv : ℂ} (hy : IsC y yv) (hyre : IsEnclPos y.1 yv.re)
    (h3 : lt zero (cNorm V y).1 = true) : IsC (cpsiNu V w M y) (CGamma.psiNuC yv) := by
  have hV0 : V ≠ 0 := by omega
  have hn := isEnclPos_of_lt' (cNorm_isEncl hV0 hy) h3
  have hinv : IsC (cInv V y) yv⁻¹ := cInv_isC hV0 hy h3
  have hinv2 : IsC (cMul V (cInv V y) (cInv V y)) ((yv ^ 2)⁻¹) := by
    have := cMul_isC hV0 hinv hinv
    rwa [← mul_inv, ← sq] at this
  have hU := cgamU_spec hV hyre hn
  have hU0 : 0 ≤ secSq yv := by
    have := CGamma.one_le_secSq (pos_of_isEnclPos hyre)
    unfold secSq
    linarith
  have hU2 : UpperOf (mulUp V (cgamU V y) (cgamU V y)) (secSq yv ^ (1 + 1)) := by
    have := hU.mul hV0 hU hU0 hU0
    rwa [← sq] at this
  exact cpsiSeries_spec (M := M) hV (pos_of_isEnclPos hyre) hinv2 hU _ (M - 1) 1 _ (ptEncl zero, ptEncl zero) _ le_rfl (by omega)
    (by simpa using hinv2) (by rw [show (1 : ℕ) - 1 = 0 from rfl, range_zero, sum_empty]; exact isC_zero) hU2

/-! ### Without the reflection -/

/-- The sum `∑_{j<δ} 1/(x + j + ib)`; `none` if a term has no positive lower end of its squared modulus. -/
def cpsiHarm (V : ℕ) (X B : Encl) : ℕ → Option CEncl
  | 0 => some (ptEncl zero, ptEncl zero)
  | j + 1 =>
    match cpsiHarm V X B j with
    | some H =>
      if lt zero (cNorm V (Encl.add V X (Encl.nat j), B)).1 then some (cAdd V H (cInv V (Encl.add V X (Encl.nat j), B))) else none
    | none => none

theorem cpsiHarm_spec {V : ℕ} (hV : 64 ≤ V) {X B : Encl} {x bv : ℝ} (hX : IsEncl X x) (hB : IsEncl B bv) :
    ∀ (δ : ℕ) {H : CEncl}, cpsiHarm V X B δ = some H → IsC H (∑ j ∈ range δ, 1 / ((⟨x, bv⟩ : ℂ) + j))
  | 0, H, h => by
    rw [cpsiHarm] at h
    obtain rfl := Option.some.inj h
    rw [sum_range_zero]
    exact isC_zero
  | δ + 1, H, h => by
    have : NeZero V := ⟨by omega⟩
    have hV0 : V ≠ 0 := by omega
    rw [cpsiHarm] at h
    split at h
    · next H' hH' =>
      by_cases hc : lt zero (cNorm V (Encl.add V X (Encl.nat δ), B)).1 = true
      · rw [ite_eq_left hc] at h
        obtain rfl := Option.some.inj h
        have hf : IsC (Encl.add V X (Encl.nat δ), B) ((⟨x, bv⟩ : ℂ) + δ) :=
          ⟨by simpa using hX.add (w := V) (isEncl0_nat δ).encloses, by simpa using hB⟩
        rw [sum_range_succ, one_div]
        exact cAdd_isC hV0 (cpsiHarm_spec hV hX hB δ hH') (cInv_isC hV0 hf hc)
      · rw [ite_eq_right hc] at h
        exact absurd h (by simp)
    · exact absurd h (by simp)

/-- The enclosure of `Log y − 1/(2y)` for an enclosure `y` with a positive real part. -/
def cpsiMain (V : ℕ) (y : CEncl) : CEncl :=
  cSub V (Encl.half (lnOfEncl (cNorm V y) V), monoEncl atanPrecRound (Encl.divPos V y.2 y.1) V)
    (Encl.half (cInv V y).1, Encl.half (cInv V y).2)

theorem cpsiMain_spec {V : ℕ} (hV : 64 ≤ V) {y : CEncl} {yv : ℂ} (hy : IsC y yv) (hyre : IsEnclPos y.1 yv.re)
    (h3 : lt zero (cNorm V y).1 = true) : IsC (cpsiMain V y) (Complex.log yv - 1 / (2 * yv)) := by
  have : NeZero V := ⟨by omega⟩
  have hV0 : V ≠ 0 := by omega
  have hx : 0 < yv.re := pos_of_isEnclPos hyre
  have hn := isEnclPos_of_lt' (cNorm_isEncl hV0 hy) h3
  have hlog : IsC (Encl.half (lnOfEncl (cNorm V y) V), monoEncl atanPrecRound (Encl.divPos V y.2 y.1) V) (Complex.log yv) := by
    constructor
    · rw [Complex.log_re, Complex.norm_def, Real.log_sqrt (Complex.normSq_nonneg _)]
      exact half_isEncl (lnOfEncl_pos hn hV)
    · rw [Complex.log_im, arg_of_re_pos hx]
      exact monoEncl_spec roundsOn_atan (Real.arctan_strictMono.monotone.monotoneOn _) (hy.2.divPos hyre) (endsIn_univ _ _) hV0
  have hinv : IsC (cInv V y) yv⁻¹ := cInv_isC hV0 hy h3
  have hh : IsC (Encl.half (cInv V y).1, Encl.half (cInv V y).2) (1 / (2 * yv)) := by
    have e : (1 : ℂ) / (2 * yv) = ⟨yv⁻¹.re / 2, yv⁻¹.im / 2⟩ := by
      rw [one_div, mul_inv]
      apply Complex.ext <;> simp <;> ring
    rw [e]
    exact ⟨half_isEncl hinv.1, half_isEncl hinv.2⟩
  exact cSub_isC hV0 hlog hh

/-- **The enclosure of `ψ(x + ib)`** for enclosures `X` of `x > 0` and `B` of `b`: Stirling's series at `y = x + δ + ib`, less the sum
of the shift. -/
def cpsiDirect (V w : ℕ) (X B : Encl) : Option CEncl :=
  if lt zero X.1 && lt zero (cgamY V X B (cgamShift V X.1 B.1 (lnGammaShiftExp w))).1.1
      && lt zero (cNorm V (cgamY V X B (cgamShift V X.1 B.1 (lnGammaShiftExp w)))).1 then
    match cpsiHarm V X B (cgamShift V X.1 B.1 (lnGammaShiftExp w)) with
    | some H =>
      some (cSub V (cAdd V (cpsiMain V (cgamY V X B (cgamShift V X.1 B.1 (lnGammaShiftExp w))))
        (cpsiNu V w (cgamTermCount w X B) (cgamY V X B (cgamShift V X.1 B.1 (lnGammaShiftExp w))))) H)
    | none => none
  else none

theorem cpsiDirect_spec {V w : ℕ} (hV : 64 ≤ V) {X B : Encl} {x bv : ℝ} (hX : IsEncl X x) (hB : IsEncl B bv) {q : CEncl}
    (h : cpsiDirect V w X B = some q) : 0 < x ∧ IsC q (Complex.digamma ⟨x, bv⟩) := by
  have : NeZero V := ⟨by omega⟩
  have hV0 : V ≠ 0 := by omega
  unfold cpsiDirect at h
  split_ifs at h with hc
  rw [Bool.and_eq_true, Bool.and_eq_true] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  set δ := cgamShift V X.1 B.1 (lnGammaShiftExp w) with hδ
  set y : CEncl := cgamY V X B δ with hyd
  set yv : ℂ := (⟨x, bv⟩ : ℂ) + δ with hyv
  have hx : 0 < x := pos_of_isEnclPos (isEnclPos_of_lt' hX h1)
  have hy : IsC y yv := ⟨by simpa [hyv, hyd, cgamY] using hX.add (w := V) (isEncl0_nat δ).encloses, by simpa [hyv, hyd, cgamY] using hB⟩
  have hyre := isEnclPos_of_lt' hy.1 h2
  have hν := cpsiNu_spec (w := w) (M := cgamTermCount w X B) hV (by unfold cgamTermCount; omega) hy hyre h3
  have hm := cpsiMain_spec hV hy hyre h3
  split at h
  · next H hH =>
    obtain rfl := Option.some.inj h
    have hHs := cpsiHarm_spec hV hX hB δ hH
    refine ⟨hx, ?_⟩
    have hu : 0 < (⟨x, bv⟩ : ℂ).re := hx
    have e : Complex.digamma ⟨x, bv⟩ = Complex.log yv - 1 / (2 * yv) + CGamma.psiNuC yv - ∑ j ∈ range δ, 1 / ((⟨x, bv⟩ : ℂ) + j) := by
      have := CGamma.digamma_add_nat hu δ
      rw [CGamma.psiNuC, hyv, this]
      ring
    rw [e]
    exact cSub_isC hV0 (cAdd_isC hV0 hm hν) hHs
  · exact absurd h (by simp)

/-! ### The enclosure -/

/-- **The enclosure of `ψ(a + ib)`** from enclosures: `B` of `b > 0`; without the reflection (`refl = false`) `X` of `a > 0`; with it,
`X` of `1 − a`, the sign of `d = a − k` for an integer `k` (`neg`: `d ≤ 0`), `A` of `|d| ≤ 1/2` and `A'` of `1/2 − |d|`. -/
def cpsiBoxE (V w : ℕ) (refl : Bool) (X B : Encl) (neg : Bool) (A A' : Encl) : Option CEncl :=
  if lt zero B.1 then
    if refl then
      match cpsiDirect V w X B, cgamTrigPi V A A' with
      | some L, some (s, c) =>
        if lt zero (cNorm V (s, monoEncl sinhPrecRound (Encl.mul V B (Encl.pi V)) V)).1 then
          some (if neg then
              Encl.add V L.1 (piMul V (Encl.divPos V (enclMulAny V s c)
                (cNorm V (s, monoEncl sinhPrecRound (Encl.mul V B (Encl.pi V)) V))))
            else
              Encl.sub V L.1 (piMul V (Encl.divPos V (enclMulAny V s c)
                (cNorm V (s, monoEncl sinhPrecRound (Encl.mul V B (Encl.pi V)) V)))),
            Encl.sub V (piMul V (Encl.divPos V (enclMulAny V (monoEncl sinhPrecRound (Encl.mul V B (Encl.pi V)) V)
                (monoEncl coshPrecRound (Encl.mul V B (Encl.pi V)) V))
              (cNorm V (s, monoEncl sinhPrecRound (Encl.mul V B (Encl.pi V)) V)))) L.2)
        else none
      | _, _ => none
    else cpsiDirect V w X B
  else none

/-- `cpsiBoxE` without the reflection encloses `ψ`. -/
theorem cpsiBoxE_spec_direct {V w : ℕ} (hV : 64 ≤ V) {X B : Encl} {neg : Bool} {A A' : Encl} {av bv : ℝ}
    (hX : IsEncl X av) (hB : IsEncl B bv) {q : CEncl} (h : cpsiBoxE V w false X B neg A A' = some q) :
    IsC q (Complex.digamma ⟨av, bv⟩) := by
  unfold cpsiBoxE at h
  by_cases hb : lt zero B.1 = true
  swap
  · rw [ite_eq_right hb] at h
    exact absurd h (by simp)
  rw [ite_eq_left hb, ite_eq_right (by simp)] at h
  exact (cpsiDirect_spec hV hX hB h).2

/-- `cpsiBoxE` with the reflection encloses `ψ`. -/
theorem cpsiBoxE_spec_refl {V w : ℕ} (hV : 64 ≤ V) {X B : Encl} {neg : Bool} {A A' : Encl} {av bv d : ℝ} {k : ℤ}
    (hX : IsEncl X (1 - av)) (hB : IsEncl B bv) (hav : av = k + d) (hneg : if neg then d ≤ 0 else 0 ≤ d)
    (hA : IsEncl A |d|) (hA' : IsEncl A' (1 / 2 - |d|)) {q : CEncl} (h : cpsiBoxE V w true X B neg A A' = some q) :
    IsC q (Complex.digamma ⟨av, bv⟩) := by
  have : NeZero V := ⟨by omega⟩
  have hV0 : V ≠ 0 := by omega
  unfold cpsiBoxE at h
  by_cases hb : lt zero B.1 = true
  swap
  · rw [ite_eq_right hb] at h
    exact absurd h (by simp)
  rw [ite_eq_left hb, ite_eq_left rfl] at h
  have hBp := isEnclPos_of_lt' hB hb
  have hb0 : 0 < bv := pos_of_isEnclPos hBp
  split at h
  · next L s c hL hsc =>
    set sh := monoEncl sinhPrecRound (Encl.mul V B (Encl.pi V)) V with hshd
    set ch := monoEncl coshPrecRound (Encl.mul V B (Encl.pi V)) V with hchd
    by_cases hpos : lt zero (cNorm V (s, sh)).1 = true
    swap
    · rw [ite_eq_right hpos] at h
      exact absurd h (by simp)
    rw [ite_eq_left hpos] at h
    obtain rfl := Option.some.inj h
    obtain ⟨-, hLC⟩ := cpsiDirect_spec hV hX hB hL
    obtain ⟨hs, hc⟩ := cgamTrigPi_spec hV hA hA' hsc
    have hBπ : IsEnclPos (Encl.mul V B (Encl.pi V)) (bv * Real.pi) := hBp.mul (w := V) (by omega) (enclosesPos_pi hV)
    have hch : IsEncl ch (Real.cosh (Real.pi * bv)) := by
      have := (monoEncl_spec0 (roundsOn_cosh.mono (Set.subset_univ _)) monotoneOn_cosh (fun a _ => (Real.cosh_pos a).le)
        hBπ.encloses0.encloses (endsIn_ici hBπ) hV0).encloses
      rwa [mul_comm bv] at this
    have hsh : IsEncl sh (Real.sinh (Real.pi * bv)) := by
      have := (monoEncl_spec0 (roundsOn_sinh.mono (Set.subset_univ _)) (Real.sinh_strictMono.monotone.monotoneOn _)
        (fun a ha => Real.sinh_nonneg_iff.mpr ha) hBπ.encloses0.encloses (endsIn_ici hBπ) hV0).encloses
      rwa [mul_comm bv] at this
    have hden : IsEnclPos (cNorm V (s, sh)) (Real.sin (Real.pi * |d|) ^ 2 + Real.sinh (Real.pi * bv) ^ 2) := by
      have hC : IsC (s, sh) (⟨Real.sin (Real.pi * |d|), Real.sinh (Real.pi * bv)⟩ : ℂ) := ⟨hs, hsh⟩
      have := isEnclPos_of_lt' (cNorm_isEncl hV0 hC) hpos
      rwa [Complex.normSq_mk, ← sq, ← sq] at this
    have hre := piMul_spec hV ((enclMulAny_spec hs hc hV0).divPos (W := V) hden)
    have him := piMul_spec hV ((enclMulAny_spec hsh hch hV0).divPos (W := V) hden)
    obtain ⟨e1, e2⟩ := CGamma.digamma_reflect_parts (a := av) (k := k) hb0 hav
    have hsq : Real.sin (Real.pi * d) ^ 2 = Real.sin (Real.pi * |d|) ^ 2 := by
      rcases le_total 0 d with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, mul_neg, Real.sin_neg, neg_sq]
    rw [hsq] at e1 e2
    constructor
    · rw [e1]
      cases neg
      · simp only [Bool.false_eq_true, ↓reduceIte] at hneg ⊢
        rw [abs_of_nonneg hneg] at hre ⊢
        exact hLC.1.sub hre
      · simp only [↓reduceIte] at hneg ⊢
        have e : Real.sin (Real.pi * d) * Real.cos (Real.pi * d) = -(Real.sin (Real.pi * |d|) * Real.cos (Real.pi * |d|)) := by
          rw [abs_of_nonpos hneg, mul_neg, Real.sin_neg, Real.cos_neg]
          ring
        rw [e, neg_div, mul_neg, sub_neg_eq_add]
        exact hLC.1.add hre
    · rw [e2, neg_add_eq_sub]
      exact him.sub hLC.2
  · exact absurd h (by simp)

/-! ### Floats -/

/-- The working precision of the enclosure of `ψ(a + ib)`: that of `Γ` at an argument of moderate size, and as many bits as `b` is
below `1`, at most `w/2 + 8`.  It does not grow with the exponents of large arguments: `ψ(z)` is about `ln z` there, and a relative
accuracy is enough. -/
def cpsiPrec (_a b : AzBigExpFloat) (w : ℕ) : ℕ := cgamPrecOf 0 w + min (w / 2 + 8) (posExpNat (-(expOf b)))

theorem le_cpsiPrec (a b : AzBigExpFloat) (w : ℕ) : w + 64 ≤ cpsiPrec a b w := by
  unfold cpsiPrec cgamPrecOf
  omega

/-- `2^(−V)`. -/
def tinyHalf (V : ℕ) : AzBigExpFloat := one <<< AzInt.ofInt (-(V : ℤ))

theorem toVal_tinyHalf (V : ℕ) : (tinyHalf V).toVal = some ((((1 / 2 : ℝ) ^ V : ℝ) : ℝ) : EReal) := by
  have := toVal_shift_neg toVal_one' V
  rw [one_div_pow]
  exact this

/-- **The enclosure of `ψ(a + ib)` by the reflection formula for `b ≥ V`**, from enclosures `X` of `1 − a` and `B` of `b`: the
trigonometric factors are `0` and `1` up to `2^(−V)` (`CGamma.refl_factors_big`), and no hyperbolic function of `πb` is computed. -/
def cpsiBigB (V w : ℕ) (X B : Encl) : Option CEncl :=
  (cpsiDirect V w X B).map fun L =>
    (Encl.add V L.1 (-(tinyHalf V), tinyHalf V),
      Encl.sub V (piMul V ((subPrecRound one (tinyHalf V) V .Floor).1, (addPrecRound one (tinyHalf V) V .Ceiling).1)) L.2)

theorem cpsiBigB_spec {V w : ℕ} (hV : 64 ≤ V) {X B : Encl} {av bv : ℝ} (hX : IsEncl X (1 - av)) (hB : IsEncl B bv)
    (hb : (V : ℝ) ≤ bv) {q : CEncl} (h : cpsiBigB V w X B = some q) : IsC q (Complex.digamma ⟨av, bv⟩) := by
  have : NeZero V := ⟨by omega⟩
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
  have hb0 : 0 < bv := by
    have : (64 : ℝ) ≤ V := by exact_mod_cast hV
    linarith
  obtain ⟨-, hLC⟩ := cpsiDirect_spec hV hX hB hL
  obtain ⟨e1, e2⟩ := CGamma.digamma_reflect_parts (a := av) (k := 0) (d := av) hb0 (by simp)
  obtain ⟨f1, f2⟩ := CGamma.refl_factors_big av hV hb
  have hρ := toVal_tinyHalf V
  have f1' := abs_le.mp f1
  have f2' := abs_le.mp f2
  constructor
  · rw [e1, sub_eq_add_neg]
    refine hLC.1.add ⟨-(1 / 2 : ℝ) ^ V, (1 / 2 : ℝ) ^ V, toVal_neg_of_coe hρ, hρ, by linarith, by linarith⟩
  · rw [e2, neg_add_eq_sub]
    obtain ⟨r1, hr1, k1, -⟩ := subFloor_le toVal_one' hρ V
    obtain ⟨r2, hr2, k2⟩ := addCeiling_ge toVal_one' hρ V
    exact (piMul_spec hV ⟨r1, r2, hr1, hr2, by linarith, by linarith⟩).sub hLC.2

/-- **The enclosure of `ψ(a + ib)`** for finite floats `a` and `b > 0` at the working precision `w`; `none` if a test fails. -/
def cpsiBox (a b : AzBigExpFloat) (w : ℕ) : Option CEncl :=
  if le halfF a then
    cpsiBoxE (cpsiPrec a b w) w false (ptEncl a) (ptEncl b) false (ptEncl zero) (ptEncl zero)
  else if le (ofAzNat (AzNat.ofNat (cpsiPrec a b w))) b then
    cpsiBigB (cpsiPrec a b w) w (sumEncl [one, -a] (cpsiPrec a b w)) (ptEncl b)
  else if isInteger a then
    cpsiBoxE (cpsiPrec a b w) w true (sumEncl [one, -a] (cpsiPrec a b w)) (ptEncl b) false (ptEncl zero) (ptEncl halfF)
  else
    cpsiBoxE (cpsiPrec a b w) w true (sumEncl [one, -a] (cpsiPrec a b w)) (ptEncl b) (sumIsNeg [a, -(ofAzInt (cgamNearInt a))])
      (sumEncl (cgamAbsD a) (cpsiPrec a b w)) (sumEncl (halfF :: negL (cgamAbsD a)) (cpsiPrec a b w))

/-- **`cpsiBox` encloses `ψ(a + ib)`.** -/
theorem cpsiBox_spec {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal)) (hb : b.toVal = some (bv : EReal))
    {w : ℕ} {q : CEncl} (h : cpsiBox a b w = some q) : IsC q (Complex.digamma ⟨av, bv⟩) := by
  have hV : 64 ≤ cpsiPrec a b w := by have := le_cpsiPrec a b w; omega
  have hV0 : cpsiPrec a b w ≠ 0 := by omega
  unfold cpsiBox at h
  by_cases hhalf : le halfF a = true
  · rw [ite_eq_left hhalf] at h
    exact cpsiBoxE_spec_direct hV (ptEncl_spec ha) (ptEncl_spec hb) h
  · rw [ite_eq_right hhalf] at h
    have hX : ListV [one, -a] (1 - av) := (ListV.cons toVal_one' (ListV.single (toVal_neg_of_coe ha))).congr (by ring)
    by_cases hbig : le (ofAzNat (AzNat.ofNat (cpsiPrec a b w))) b = true
    · rw [ite_eq_left hbig] at h
      exact cpsiBigB_spec hV (hX.isEncl hV0) (ptEncl_spec hb) ((le_eq_true_iff (toVal_ofAzNat_ofNat _) hb).mp hbig) h
    rw [ite_eq_right hbig] at h
    by_cases hi : isInteger a = true
    · rw [ite_eq_left hi] at h
      obtain ⟨k, hk⟩ := (isInteger_iff_of_toVal ha).mp hi
      exact cpsiBoxE_spec_refl hV (hX.isEncl hV0) (ptEncl_spec hb) (k := k) (d := 0) (by rw [hk]; ring) (by simp)
        (by simpa using ptEncl_spec toVal_zero_real) (by simpa using ptEncl_spec toVal_halfF) h
    rw [ite_eq_right hi] at h
    obtain ⟨hD, hneg⟩ := cgamAbsD_spec ha
    have hA' : ListV (halfF :: negL (cgamAbsD a)) (1 / 2 - |av - (cgamNearInt a).toInt|) :=
      (ListV.cons toVal_halfF hD.neg).congr (by ring)
    exact cpsiBoxE_spec_refl hV (hX.isEncl hV0) (ptEncl_spec hb) (k := (cgamNearInt a).toInt)
      (d := av - (cgamNearInt a).toInt) (by ring) hneg (hD.isEncl hV0) (hA'.isEncl hV0) h

end Azurite.AzBigExpFloat
