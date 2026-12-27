/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.PowFloatRatAxis

@[expose] public section

/-!
# Brackets of `z ^ w` next to an axis from the binomial series, for a Gaussian rational `w`

Let `z = i^k (s + ti)`, `c = ln s + i kπ/2` and `P = e^(wc)` as in `PowFloatRatAxis.lean`, so that

  `z ^ w = P (1 + ti/s)^w`.

`axisRatBracket` encloses the difference between a part of `z ^ w` and the part of `P`.  That is not enough if both parts of
`P` are rational, because the difference can be extremely close to a short number itself: the imaginary part of
`(1 − 3εi) ^ (1/3)` is `−ε − 5ε³/3 + …`, and that of `(1 + εi) ^ (2 + i/3)` starts with `2ε − ε²/2`.  So the
terms of the series are kept exact here.  For `w = (U + Vi) / D` the term of degree `n` is

  `∏_{j<n} (U + Vi − jD) · (ti)^n / (n! (Ds)^n)`,

with integers `U`, `V` and `D`, and all terms are floats over a common divisor (`ratAxisMono`, `ratAxisData`).  The number of
terms grows with the working precision, since the first ones can cancel: the imaginary part of the second term is
`0` for `w = 1/2 + iv`.

If a part of `P` is irrational, the leading term of the difference is irrational too, or there is none next to a short number,
and `axisRatBracket` is enough.  `axisRatBest` tries the series first.  Only the validity of the brackets is claimed
(`axisRatBest_spec`).
-/

namespace Azurite

open AzBigExpFloat Filter Topology Finset
open AzComplexBigExpFloat hiding one isZero

variable {a b s t : AzBigExpFloat}

/-! ### The exact power of the point on the axis -/

/-- A part of `e^(wc)`, `c = ln s + i kπ/2`, if it is rational. -/
def axisPowRat? (sn : Bool) (k : ℤ) (s : AzBigExpFloat) (hk : k = 0 ∨ k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2)
    (h : s.isPositive = true ∧ s.isFinite = true) (w : AzGaussianRat) : Option RatPow :=
  let cj := decide (k = -2)
  (exactPart? sn (gaussOf (axisPoint k s).1 (axisPoint k s).2) (axisPoint_gauss_ne_zero hk h)
    (if cj then w.conj else w)).map fun e => if cj && sn then e.neg else e

theorem axisPowRat?_spec (sn : Bool) {k : ℤ} (hk : k = 0 ∨ k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2)
    (h : s.isPositive = true ∧ s.isFinite = true) (w : AzGaussianRat) {e : RatPow} (he : axisPowRat? sn k s hk h w = some e) :
    e.real = partOf sn (Complex.exp (((Real.log (fval s) : ℂ) + ((k * (Real.pi / 2) : ℝ) : ℂ) * Complex.I)
      * w.toComplex)) := by
  unfold axisPowRat? at he
  dsimp only at he
  obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
  have hex := exactPart?_spec sn (axisPoint_gauss_ne_zero hk h) (if decide (k = -2) then w.conj else w)
  rw [he'] at hex
  dsimp only at hex
  rw [partOf_exp_axis hk h w sn, hex]
  split_ifs
  · rw [RatPow.real_neg]; ring
  · ring

/-- The number as a quotient of floats. -/
def RatPow.floatDiv (e : RatPow) : AzBigExpFloat × AzBigExpFloat :=
  (ofAzInt e.value.numInt <<< AzInt.ofInt e.s, ofAzNat e.value.den)

theorem RatPow.floatDiv_spec (e : RatPow) : ∃ n d : ℝ, e.floatDiv.1.toVal = some (n : EReal) ∧
    e.floatDiv.2.toVal = some (d : EReal) ∧ 0 < d ∧ e.real = n / d := by
  have hd : (0 : ℝ) < e.value.den.toNat := by exact_mod_cast AzRat.den_toNat_pos e.value
  refine ⟨_, _, toVal_shiftLeft_of_toVal (toVal_ofAzInt e.value.numInt) (AzInt.ofInt e.s), toVal_ofAzNat e.value.den, hd, ?_⟩
  unfold RatPow.real
  rw [AzRat.toRat_eq_numInt_div, AzInt.toInt_ofInt]
  push_cast
  ring

/-! ### The terms for an exponent `(U + Vi) / D` -/

/-- `∏_{j<n} (U + Vi − jD)`. -/
def fallGauss (U V : AzInt) (D : AzNat) : ℕ → AzInt × AzInt
  | 0 => (1, 0)
  | n + 1 =>
    let r := fallGauss U V D n
    let x := U - D.toAzInt * AzInt.ofInt n
    (r.1 * x - r.2 * V, r.1 * V + r.2 * x)

theorem fallGauss_spec (U V : AzInt) {D : AzNat} (hD : D.toNat ≠ 0) (n : ℕ) :
    ((fallGauss U V D n).1.toInt : ℂ) + (fallGauss U V D n).2.toInt * Complex.I
      = (D.toNat : ℂ) ^ n * fallC (((U.toInt : ℂ) + V.toInt * Complex.I) / D.toNat) n := by
  have hD' : (D.toNat : ℂ) ≠ 0 := by exact_mod_cast hD
  induction n with
  | zero => simp [fallGauss, fallC, AzInt.toInt_one, AzInt.toInt_zero]
  | succ n ih =>
    have e : (D.toNat : ℂ) ^ (n + 1) * fallC (((U.toInt : ℂ) + V.toInt * Complex.I) / D.toNat) (n + 1)
        = (((fallGauss U V D n).1.toInt : ℂ) + (fallGauss U V D n).2.toInt * Complex.I)
          * ((U.toInt : ℂ) + V.toInt * Complex.I - D.toNat * n) := by
      rw [ih, fallC_succ, pow_succ]; field_simp
    rw [e, fallGauss]
    dsimp only
    rw [AzInt.toInt_sub, AzInt.toInt_add, AzInt.toInt_mul, AzInt.toInt_mul, AzInt.toInt_mul, AzInt.toInt_mul,
      AzInt.toInt_sub, AzInt.toInt_mul, AzInt.toInt_ofInt, AzNat.toInt_toAzInt]
    push_cast
    linear_combination (-(fallGauss U V D n).2.toInt * V.toInt : ℂ) * Complex.I_sq

/-- The monomials of `M! (Ds)^M ∑_{n<m} w(w−1)⋯(w−n+1)/n! (ti/s)^n` for `w = (U + Vi) / D`, for `m ≤ M + 1`. -/
def ratAxisMono (U V : AzInt) (D : AzNat) (s t : AzBigExpFloat) (M : ℕ) : ℕ → List Mono
  | 0 => []
  | m + 1 =>
    let c := exactMul (ofAzNat (AzNat.factorialQuotient M m))
      (exactMul ((exactMul (ofAzNat D) s).exactPowBin (M - m)) (t.exactPowBin m))
    let r := fallGauss U V D m
    ratAxisMono U V D s t M m ++ [(m, exactMul c (ofAzInt r.1)), (m + 1, exactMul c (ofAzInt r.2))]

theorem ratAxisMono_spec (U V : AzInt) {D : AzNat} (hD : D.toNat ≠ 0) (hs : s.isFinite = true) (ht : t.isFinite = true)
    (hs0 : 0 < fval s) (M m : ℕ) (hm : m ≤ M + 1) : MonoFinite (ratAxisMono U V D s t M m) ∧
      monoSum (ratAxisMono U V D s t M m) = ((M.factorial * (D.toNat * fval s) ^ M : ℝ) : ℂ)
        * ∑ n ∈ range m, fallC (((U.toInt : ℂ) + V.toInt * Complex.I) / D.toNat) n / n.factorial
          * (((fval t / fval s : ℝ) : ℂ) * Complex.I) ^ n := by
  induction m with
  | zero => exact ⟨fun x hx => by simp [ratAxisMono] at hx, by simp [ratAxisMono, monoSum]⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hDs := toVal_exactMul_coe (toVal_ofAzNat D) (toVal_of_isFinite hs)
    have hc := toVal_exactMul_coe (toVal_ofAzNat (AzNat.factorialQuotient M m))
      (toVal_exactMul_coe (exactPowBin_spec (isFinite_of_toVal_coe hDs) (M - m)) (exactPowBin_spec ht m))
    rw [fval_of_toVal_coe hDs] at hc
    have hr1 := toVal_exactMul_coe hc (toVal_ofAzInt (fallGauss U V D m).1)
    have hr2 := toVal_exactMul_coe hc (toVal_ofAzInt (fallGauss U V D m).2)
    rw [ratAxisMono]
    refine ⟨h1.append fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact isFinite_of_toVal_coe hr1
      · rw [List.mem_singleton.mp hx]; exact isFinite_of_toVal_coe hr2
    have hq : ((AzNat.factorialQuotient M m).toNat : ℂ) = M.factorial / m.factorial := by
      rw [eq_div_iff (by exact_mod_cast m.factorial_ne_zero)]
      rw [AzNat.toNat_factorialQuotient M m (by omega)]
      exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial (show m ≤ M by omega))
    have hsM : ((D.toNat : ℂ) * fval s) ^ M = (D.toNat * fval s : ℂ) ^ (M - m) * (D.toNat * fval s : ℂ) ^ m := by
      rw [← pow_add]; congr 1; omega
    have hsc : (fval s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
    have hf := fallGauss_spec U V hD m
    rw [monoSum_append, h2, monoSum_cons, monoSum_cons, sum_range_succ, mul_add]
    congr 1
    simp only [monoVal, fval_of_toVal_coe hr1, fval_of_toVal_coe hr2, monoSum, List.map_nil, List.sum_nil, add_zero]
    push_cast
    rw [hq, hsM, mul_pow (D.toNat : ℂ) (fval s : ℂ) m, mul_pow ((fval t : ℂ) / fval s) Complex.I m, div_pow, pow_succ]
    trans (M.factorial / m.factorial * ((D.toNat * fval s : ℂ) ^ (M - m) * (fval t : ℂ) ^ m)) * Complex.I ^ m
      * (((fallGauss U V D m).1.toInt : ℂ) + (fallGauss U V D m).2.toInt * Complex.I)
    · ring
    · rw [hf]; field_simp

/-- The bounds `max(1, |w|) |t/s|` and `|w| |w − 1| |t/s|²`, for `w = (U + Vi) / D`. -/
def ratAxisBounds (U V : AzInt) (D : AzNat) (s t : AzBigExpFloat) : AzBigExpFloat × AzBigExpFloat :=
  let ρ := upDiv t.abs s
  let v := (ofAzInt V).abs
  let ω := upDiv (upAdd (ofAzInt U).abs v) (ofAzNat D)
  let η := upDiv (upAdd (ofAzInt (U - D.toAzInt)).abs v) (ofAzNat D)
  (upMul (maxOf one ω) ρ, upMul (upMul ω η) (upMul ρ ρ))

theorem ratAxisBounds_spec (U V : AzInt) {D : AzNat} (hD : D.toNat ≠ 0) (hs : s.isFinite = true)
    (ht : t.isFinite = true) (hs0 : 0 < fval s) {w x : ℂ} (hw : w = ((U.toInt : ℂ) + V.toInt * Complex.I) / D.toNat)
    (hx : x = ((fval t / fval s : ℝ) : ℂ) * Complex.I) : ∃ W : ℝ, 1 ≤ W ∧ ‖w‖ ≤ W ∧
      AtLeast (ratAxisBounds U V D s t).1 (W * ‖x‖) ∧ AtLeast (ratAxisBounds U V D s t).2 (‖w‖ * ‖w - 1‖ * ‖x‖ ^ 2) := by
  have hDp : (0 : ℝ) < D.toNat := by exact_mod_cast Nat.pos_of_ne_zero hD
  have hDc : (D.toNat : ℂ) ≠ 0 := by exact_mod_cast hD
  have hn : ‖x‖ = |fval t| / fval s := by
    rw [hx, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hs0]
  have hρ : AtLeast (upDiv t.abs s) ‖x‖ := by rw [hn]; exact (atLeast_abs ht).div (toVal_of_isFinite hs) hs0
  -- the norm of a quotient
  have key : ∀ A : AzInt, AtLeast (upDiv (upAdd (ofAzInt A).abs (ofAzInt V).abs) (ofAzNat D))
      ‖((A.toInt : ℂ) + V.toInt * Complex.I) / D.toNat‖ := fun A => by
    have hA := toVal_ofAzInt A
    have hV := toVal_ofAzInt V
    have h1 := ((atLeast_abs (isFinite_of_toVal_coe hA)).add (atLeast_abs (isFinite_of_toVal_coe hV))).div
      (toVal_ofAzNat D) hDp
    refine h1.mono (norm_nonneg _) ?_
    rw [fval_of_toVal_coe hA, fval_of_toVal_coe hV, norm_div, Complex.norm_natCast]
    refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans_eq ?_) hDp.le
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_intCast]
  have hω := key U
  have hη := key (U - D.toAzInt)
  rw [← hw] at hω
  have e1 : (((U - D.toAzInt).toInt : ℂ) + V.toInt * Complex.I) / D.toNat = w - 1 := by
    rw [hw, AzInt.toInt_sub, AzNat.toInt_toAzInt]; push_cast; field_simp; ring
  rw [e1] at hη
  obtain ⟨o, ho, ho1, ho2⟩ := hω
  refine ⟨max 1 o, le_max_left _ _, ho2.trans (le_max_right _ _), ?_, ?_⟩
  · exact AtLeast.mul ⟨_, toVal_maxOf toVal_one' ho, zero_le_one.trans (le_max_left _ _), le_rfl⟩ hρ
  · rw [pow_two]
    exact (AtLeast.mul ⟨o, ho, ho1, ho2⟩ hη).mul (hρ.mul hρ)

/-! ### The bracket -/

/-- Exact terms, remainder and divisor for a part of `(P₁ + P₂ i)/Δ (1 + ti/s)^w`, `w = (U + Vi) / D`. -/
def ratAxisData (sn : Bool) (P₁ P₂ Δ : AzBigExpFloat) (U V : AzInt) (D : AzNat) (s t : AzBigExpFloat) (N : ℕ) :
    SeriesData :=
  let c := ratAxisBounds U V D s t
  let T := upDiv (upMul (upAdd P₁.abs P₂.abs) (upMul c.2 (upPow c.1 N))) Δ
  ⟨partMono sn (mulMono [(0, P₁), (1, P₂)] (ratAxisMono U V D s t (N + 1) (N + 2))), exactAdd T (powerOf2 (expOf T)),
    exactMul Δ (exactMul (ofAzNat (AzNat.factorial (N + 1))) ((exactMul (ofAzNat D) s).exactPowBin (N + 1)))⟩

theorem ratAxisData_spec (sn : Bool) {P₁ P₂ Δ : AzBigExpFloat} (hP₁ : P₁.isFinite = true) (hP₂ : P₂.isFinite = true)
    {δ : ℝ} (hΔ : Δ.toVal = some (δ : EReal)) (hδ : 0 < δ) (U V : AzInt) {D : AzNat} (hD : D.toNat ≠ 0)
    (hs : s.isFinite = true) (ht : t.isFinite = true) (hs0 : 0 < fval s)
    (hok : le (ratAxisBounds U V D s t).1 (powerOf2 (AzInt.ofInt (-1))) = true) (N : ℕ) {w x : ℂ}
    (hw : w = ((U.toInt : ℂ) + V.toInt * Complex.I) / D.toNat) (hx : x = ((fval t / fval s : ℝ) : ℂ) * Complex.I) :
    (ratAxisData sn P₁ P₂ Δ U V D s t N).IsFor (partOf sn (cval P₁ P₂ / (δ : ℂ) * (1 + x) ^ w)) := by
  have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hDp : (0 : ℝ) < D.toNat := by exact_mod_cast Nat.pos_of_ne_zero hD
  set G : ℂ := cval P₁ P₂ / (δ : ℂ) with hG
  obtain ⟨Wb, hWb, hwW, b1, b2⟩ := ratAxisBounds_spec U V hD hs ht hs0 hw hx
  have hGn : AtLeast (upAdd P₁.abs P₂.abs) ‖cval P₁ P₂‖ :=
    ((atLeast_abs hP₁).add (atLeast_abs hP₂)).mono (norm_nonneg _) (norm_cval_le P₁ P₂)
  have hT := (hGn.mul (b2.mul (b1.pow N))).div hΔ hδ
  obtain ⟨cc, hcc, -, hc1⟩ := b1
  have hc2 : cc ≤ 1 / 2 := by
    have := (le_eq_true_iff hcc (toVal_powerOf2 (AzInt.ofInt (-1)))).mp hok
    rw [AzInt.toInt_ofInt] at this
    norm_num at this ⊢
    exact this
  have htail := norm_one_add_cpow_sub_sum_le hWb hwW (hc1.trans hc2) N
  obtain ⟨m1, m2⟩ := ratAxisMono_spec U V hD hs ht hs0 (N + 1) (N + 2) le_rfl
  rw [← hw, ← hx] at m2
  have hGm : MonoFinite [((0 : ℕ), P₁), ((1 : ℕ), P₂)] := fun m hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hP₁
    · rw [List.mem_singleton.mp hm]; exact hP₂
  have hGv : monoSum [((0 : ℕ), P₁), ((1 : ℕ), P₂)] = cval P₁ P₂ := by
    rw [monoSum_cons, monoSum_cons]
    simp only [monoVal, pow_zero, pow_one, monoSum, List.map_nil, List.sum_nil, add_zero, mul_one]
    rfl
  obtain ⟨m3, m4⟩ := mulMono_spec hGm m1
  obtain ⟨m5, m6⟩ := partMono_spec sn m3
  have hDs := toVal_exactMul_coe (toVal_ofAzNat D) (toVal_of_isFinite hs)
  have hDv := toVal_exactMul_coe hΔ
    (toVal_exactMul_coe (toVal_ofAzNat (AzNat.factorial (N + 1))) (exactPowBin_spec (isFinite_of_toVal_coe hDs) (N + 1)))
  rw [AzNat.toNat_factorial, fval_of_toVal_coe hDs] at hDv
  have hD0 : (0 : ℝ) < δ * ((N + 1).factorial * (D.toNat * fval s) ^ (N + 1)) :=
    mul_pos hδ (mul_pos (by exact_mod_cast (N + 1).factorial_pos) (pow_pos (mul_pos hDp hs0) _))
  obtain ⟨T, hT1, -, hT2⟩ := hT
  rw [show ∀ X : ℝ, ‖cval P₁ P₂‖ * X / δ = ‖G‖ * X from fun X => by
    rw [hG, norm_div, Complex.norm_real, Real.norm_of_nonneg hδ.le]; ring] at hT2
  set Tf := upDiv (upMul (upAdd P₁.abs P₂.abs)
    (upMul (ratAxisBounds U V D s t).2 (upPow (ratAxisBounds U V D s t).1 N))) Δ with hTf
  have hPw := toVal_powerOf2 (expOf Tf)
  set A := ∑ n ∈ range (N + 2), fallC w n / n.factorial * x ^ n with hA
  refine ⟨m5, _, _, toVal_exactAdd (isFinite_of_toVal_coe hT1) (isFinite_of_toVal_coe hPw), hDv, hD0, ?_⟩
  rw [fval_of_toVal_coe hT1, fval_of_toVal_coe hPw]
  refine lt_of_le_of_lt ?_ (lt_add_of_pos_right T (by positivity))
  refine le_trans ?_ hT2
  unfold ratAxisData
  dsimp only
  rw [m6, m4, hGv, m2]
  have hp : ∀ y : ℂ, partOf sn (cval P₁ P₂ * (((N + 1).factorial * (D.toNat * fval s) ^ (N + 1) : ℝ) * y))
      / (δ * ((N + 1).factorial * (D.toNat * fval s) ^ (N + 1))) = partOf sn (G * y) := fun y => by
    rw [show cval P₁ P₂ * ((((N + 1).factorial * (D.toNat * fval s) ^ (N + 1) : ℝ) : ℂ) * y)
      = ((δ * ((N + 1).factorial * (D.toNat * fval s) ^ (N + 1)) : ℝ) : ℂ) * (G * y) by
        rw [hG]; push_cast; field_simp]
    unfold partOf
    rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    cases sn
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [mul_div_cancel_left₀ _ hD0.ne']
    · simp only [↓reduceIte]; rw [mul_div_cancel_left₀ _ hD0.ne']
  rw [hp]
  have hsub : partOf sn (G * (1 + x) ^ w) - partOf sn (G * A) = partOf sn (G * ((1 + x) ^ w - A)) := by
    rw [mul_sub]; cases sn <;> simp [partOf]
  rw [hsub]
  refine (abs_partOf_le sn _).trans ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left htail (norm_nonneg _)

/-- Is the number short enough to be used in exact terms?  A multiple of a long one is not a short number, so that
`axisRatBracket` is enough for it.  The base is `1` for a power of `2`, whose exponent is separate. -/
def RatPow.isShort (e : RatPow) (p : ℕ) : Bool := e.r = 1 || decide (e.size ≤ 4 * p + 4096)

/-- The bracket at the working precision `W` from the terms of the binomial series, if both parts of `P` are rational
numbers of a moderate length and the base is close enough to the axis. -/
def axisRatSeriesAt (sn : Bool) (p : ℕ) (k : ℤ) (s t : AzBigExpFloat) (hk : k = 0 ∨ k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2)
    (h : s.isPositive = true ∧ s.isFinite = true) (w : AzGaussianRat) (W : ℕ) : Option (Roundable × Roundable) :=
  let c := (ratAxisBounds w.num.re w.num.im w.den s t).1
  let j := tinyExtra (expOf c)
  let N := W / j + 7
  if !t.isZero && decide (8 ≤ j) && decide (N ≤ 40) && le c (powerOf2 (AzInt.ofInt (-1))) then
    match axisPowRat? false k s hk h w, axisPowRat? true k s hk h w with
    | some x, some y =>
      if x.isShort p && y.isShort p then
        let X := x.floatDiv
        let Y := y.floatDiv
        some ((ratAxisData sn (exactMul X.1 Y.2) (exactMul Y.1 X.2) (exactMul X.2 Y.2) w.num.re w.num.im w.den s t
          N).approx (zero, zero))
      else none
    | _, _ => none
  else none

theorem axisRatSeriesAt_spec (sn : Bool) (p : ℕ) {k : ℤ} (hk : k = 0 ∨ k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2)
    (h : s.isPositive = true ∧ s.isFinite = true) (htf : t.isFinite = true) (w : AzGaussianRat) {z : ℂ} (hz : z ≠ 0)
    (hlog : Complex.log z = Complex.log (cval s t) + ((k * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) {W : ℕ}
    {q : Roundable × Roundable} (hq : axisRatSeriesAt sn p k s t hk h w W = some q) :
    IsBracket q (partOf sn (z ^ w.toComplex)) := by
  have hs := fval_pos_of_isPositive h.1 h.2
  have hDn : w.den.toNat ≠ 0 := by
    have := den_pos w
    intro h0; rw [h0] at this; simp at this
  unfold axisRatSeriesAt at hq
  dsimp only at hq
  split_ifs at hq with hc
  simp only [Bool.and_eq_true] at hc
  split at hq
  swap
  · exact absurd hq (by simp)
  next x y hx hy =>
  split_ifs at hq
  rw [Option.some.injEq] at hq
  subst hq
  have ex := axisPowRat?_spec false hk h w hx
  have ey := axisPowRat?_spec true hk h w hy
  set P := Complex.exp (((Real.log (fval s) : ℂ) + ((k * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) * w.toComplex) with hP
  obtain ⟨n1, d1, a1, a2, a3, a4⟩ := x.floatDiv_spec
  obtain ⟨n2, d2, b1, b2, b3, b4⟩ := y.floatDiv_spec
  have q1 := toVal_exactMul_coe a1 b2
  have q2 := toVal_exactMul_coe b1 a2
  have q3 := toVal_exactMul_coe a2 b2
  have hwv : w.toComplex = ((w.num.re.toInt : ℂ) + w.num.im.toInt * Complex.I) / w.den.toNat := by
    have e1 : ((w.num.re.toInt : ℂ) + w.num.im.toInt * Complex.I) / w.den.toNat
        = (((w.num.re.toInt : ℝ) / w.den.toNat : ℝ) : ℂ) + (((w.num.im.toInt : ℝ) / w.den.toNat : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e1, ← toComplex_re_eq, ← toComplex_im_eq, Complex.re_add_im]
  have hd := ratAxisData_spec sn (isFinite_of_toVal_coe q1) (isFinite_of_toVal_coe q2) q3 (mul_pos a3 b3) w.num.re
    w.num.im hDn h.2 htf hs hc.2 (W / tinyExtra (expOf (ratAxisBounds w.num.re w.num.im w.den s t).1) + 7) hwv rfl
  have hG : cval (exactMul x.floatDiv.1 y.floatDiv.2) (exactMul y.floatDiv.1 x.floatDiv.2) / ((d1 * d2 : ℝ) : ℂ) = P := by
    have h1 : P = ((n1 / d1 : ℝ) : ℂ) + ((n2 / d2 : ℝ) : ℂ) * Complex.I := by
      rw [← a4, ← b4, ex, ey]
      unfold partOf
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (Complex.re_add_im P).symm
    have c1 : (d1 : ℂ) ≠ 0 := by exact_mod_cast a3.ne'
    have c2 : (d2 : ℂ) ≠ 0 := by exact_mod_cast b3.ne'
    unfold cval
    rw [h1, fval_of_toVal_coe q1, fval_of_toVal_coe q2]
    push_cast
    field_simp
  rw [hG] at hd
  have hz0 : zero.toVal = some ((0 : ℝ) : EReal) := by rw [toVal_zero, EReal.coe_zero]
  have := hd.approx_spec (q := (zero, zero)) (y := 0) (δ := 0) ⟨0, 0, hz0, hz0, le_rfl, le_rfl, by simp⟩
  rw [add_zero] at this
  -- the value
  set X : ℂ := ((fval t / fval s : ℝ) : ℂ) * Complex.I with hXd
  have h1x : (1 + X) ≠ 0 := fun h => by have := congrArg Complex.re h; simp [hXd] at this
  have hval : z ^ w.toComplex = P * (1 + X) ^ w.toComplex := by
    have hζ : cval s t = ((fval s : ℝ) : ℂ) * (1 + X) := by
      have hsc : (fval s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      unfold cval; rw [hXd]; push_cast; field_simp
    rw [Complex.cpow_def_of_ne_zero hz, hlog, hζ, Complex.log_ofReal_mul hs h1x, Complex.cpow_def_of_ne_zero h1x, hP,
      ← Complex.exp_add]
    congr 1
    ring
  rwa [hval]

/-- The bracket from the binomial series for a base `a + bi` next to an axis. -/
def axisRatSeries (sn : Bool) (p : ℕ) (a b : AzBigExpFloat) (w : AzGaussianRat) (W : ℕ) : Option (Roundable × Roundable) :=
  if h : (axisRot a b).2.1.isPositive = true ∧ (axisRot a b).2.1.isFinite = true then
    axisRatSeriesAt sn p (axisRot a b).1 (axisRot a b).2.1 (axisRot a b).2.2 (axisRot_cases a b) h w W
  else none

theorem axisRatSeries_spec (sn : Bool) (p : ℕ) (ha : a.isFinite = true) (hb : b.isFinite = true) (w : AzGaussianRat)
    (W : ℕ) (q : Roundable × Roundable) (hq : axisRatSeries sn p a b w W = some q) :
    IsBracket q (partOf sn ((⟨fval a, fval b⟩ : ℂ) ^ w.toComplex)) := by
  unfold axisRatSeries at hq
  by_cases h : (axisRot a b).2.1.isPositive = true ∧ (axisRot a b).2.1.isFinite = true
  swap
  · rw [dite_eq_right h] at hq; exact absurd hq (by simp)
  rw [dite_eq_left h] at hq
  obtain ⟨hab, htf, hlog⟩ := axisRot_of_positive ha hb h
  have ec : (⟨fval a, fval b⟩ : ℂ) = cval a b := by
    unfold cval; apply Complex.ext <;> simp
  rw [ec]
  exact axisRatSeriesAt_spec sn p (axisRot_cases a b) h htf w hab hlog hq

/-- The bracket next to an axis: from the series if it decides the rounding, and next to a rational part of `P` otherwise. -/
def axisRatBest (sn : Bool) (p : ℕ) (mode : RoundingMode) (a b : AzBigExpFloat) (w : AzGaussianRat) :
    ℕ → Option (Roundable × Roundable) :=
  altFirst p mode (axisRatSeries sn p a b w) (axisRatBracket sn p a b w)

theorem axisRatBest_spec (sn : Bool) (p : ℕ) (mode : RoundingMode) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (w : AzGaussianRat) (W : ℕ) (hW : 64 ≤ W) (q : Roundable × Roundable) (hq : axisRatBest sn p mode a b w W = some q) :
    IsBracket q (partOf sn ((⟨fval a, fval b⟩ : ℂ) ^ w.toComplex)) :=
  altFirst_spec (axisRatSeries_spec sn p ha hb w W) (axisRatBracket_spec sn p ha hb w W hW) hq

end Azurite
