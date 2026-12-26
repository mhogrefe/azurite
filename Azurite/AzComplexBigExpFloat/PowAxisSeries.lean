/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.PowAxis

@[expose] public section

/-!
# The binomial series next to an axis, with exact terms

Let `z = i^k (s + ti)` as in `PowAxis.lean`, and let `ku` be an integer and `R = s^u` a float with `axisPrec p s` bits.  Both parts of

  `z ^ u = i^(ku) R ∑ u(u−1)⋯(u−n+1)/n! (ti/s)^n`

can be extremely close to a short number: `(4 + ei)^(1/2) = 2 + e²/64 + … + (e/4 − e³/512 + …) i`.  Multiplied by `M! s^M`,
the terms up to degree `M` are exact floats (`axisSeries?`).
-/

namespace Azurite.AzBigExpFloat

open AzComplexBigExpFloat Finset

/-- Exact terms, a bound for the remainder and a positive divisor: the number is within `T` of `(∑ l) / D`. -/
structure SeriesData where
  terms : List AzBigExpFloat
  rest : AzBigExpFloat
  divisor : AzBigExpFloat

/-- The data describes `x`. -/
def SeriesData.IsFor (d : SeriesData) (x : ℝ) : Prop :=
  AllFinite d.terms ∧ ∃ T D : ℝ, d.rest.toVal = some (T : EReal) ∧ d.divisor.toVal = some (D : EReal) ∧ 0 < D ∧
    |x - realSum d.terms / D| < T

/-- The bracket of `x + y` from the data for `x` and the ends of an enclosure of `y`. -/
def SeriesData.approx (d : SeriesData) (y : Encl) : Roundable × Roundable :=
  let T := exactMul d.rest d.divisor
  (fun p mode => sumDivPrecRound (d.terms ++ [-T, exactMul y.1 d.divisor]) d.divisor p mode,
    fun p mode => sumDivPrecRound (d.terms ++ [T, exactMul y.2 d.divisor]) d.divisor p mode)

theorem SeriesData.IsFor.approx_spec {d : SeriesData} {x : ℝ} (hd : d.IsFor x) {q : Encl} {y δ : ℝ}
    (hq : IsEnclW q y δ) : IsBracket (d.approx q) (x + y) := by
  obtain ⟨hl, T, D, hT, hD, hD0, hx⟩ := hd
  obtain ⟨lo, hi, hlo, hhi, h1, h2, -⟩ := hq
  have hTD := toVal_exactMul_coe hT hD
  have key : ∀ {r t : AzBigExpFloat} {c e : ℝ}, r.toVal = some ((c * D : ℝ) : EReal) → t.toVal = some (e : EReal) →
      Rounds (fun p mode => sumDivPrecRound (d.terms ++ [r, exactMul t d.divisor]) d.divisor p mode)
        (realSum d.terms / D + c + e) := fun {r t c e} hr ht p _ mode => by
    have ht' := toVal_exactMul_coe ht hD
    have hf : AllFinite (d.terms ++ [r, exactMul t d.divisor]) := fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · exact hl x h
      · rcases List.mem_cons.mp h with rfl | h
        · exact isFinite_of_toVal_coe hr
        · rw [List.mem_singleton.mp h]; exact isFinite_of_toVal_coe ht'
    have hs : realSum (d.terms ++ [r, exactMul t d.divisor]) = realSum d.terms + c * D + e * D := by
      unfold realSum
      rw [List.map_append, List.sum_append]
      simp [fval_of_toVal_coe hr, fval_of_toVal_coe ht']
      ring
    beta_reduce
    rw [sumDivPrecRound_eq _ (isFinite_of_toVal_coe hD) (by rw [fval_of_toVal_coe hD]; exact hD0),
      spec_sum_of_finite hf, fval_of_toVal_coe hD, Option.bind_some, Spec.div_coe_coe _ _ hD0.ne', hs]
    congr 4
    field_simp
  obtain ⟨d1, d2⟩ := abs_lt.mp hx
  refine ⟨_, _, key (c := -T) ?_ hlo, key hTD hhi, by linarith, by linarith⟩
  rw [toVal_neg_of_coe hTD, neg_mul]

/-- An upper bound for `x / y`, `y > 0`. -/
def upDiv (x y : AzBigExpFloat) : AzBigExpFloat := (divPrecRound x y 64 .Ceiling).1

/-- The monomials of `M! s^M ∑_{n<m} u(u−1)⋯(u−n+1)/n! (ti/s)^n`, for `m ≤ M + 1`. -/
def axisMono (u s t : AzBigExpFloat) (M : ℕ) : ℕ → List Mono
  | 0 => []
  | m + 1 => axisMono u s t M m ++
      scaleMono (m, exactMul (ofAzNat (AzNat.factorialQuotient M m)) (exactMul (s.exactPowBin (M - m)) (t.exactPowBin m)))
        (polyMono u zero (fallCoeffs m) 0)

theorem axisMono_spec {u s t : AzBigExpFloat} (hu : u.isFinite = true) (hs : s.isFinite = true)
    (ht : t.isFinite = true) (hs0 : 0 < fval s) (M m : ℕ) (hm : m ≤ M + 1) :
    MonoFinite (axisMono u s t M m) ∧ monoSum (axisMono u s t M m)
      = ((M.factorial * fval s ^ M : ℝ) : ℂ) * ∑ n ∈ range m, fallC (cval u zero) n / n.factorial
          * (((fval t / fval s : ℝ) : ℂ) * Complex.I) ^ n := by
  induction m with
  | zero => exact ⟨fun x hx => by simp [axisMono] at hx, by simp [axisMono, monoSum]⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := polyMono_spec hu (v := zero) rfl (fallCoeffs m) 0
    have hc := toVal_exactMul_coe (toVal_ofAzNat (AzNat.factorialQuotient M m))
      (toVal_exactMul_coe (exactPowBin_spec hs (M - m)) (exactPowBin_spec ht m))
    obtain ⟨h9, h10⟩ := scaleMono_spec (c := (m, exactMul (ofAzNat (AzNat.factorialQuotient M m))
      (exactMul (s.exactPowBin (M - m)) (t.exactPowBin m)))) (isFinite_of_toVal_coe hc) h3
    refine ⟨h1.append h9, ?_⟩
    have hq : ((AzNat.factorialQuotient M m).toNat : ℂ) = M.factorial / m.factorial := by
      rw [eq_div_iff (by exact_mod_cast m.factorial_ne_zero)]
      rw [AzNat.toNat_factorialQuotient M m (by omega)]
      exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial (show m ≤ M by omega))
    have hsM : (fval s : ℂ) ^ M = (fval s : ℂ) ^ (M - m) * (fval s : ℂ) ^ m := by
      rw [← pow_add]; congr 1; omega
    have hsc : (fval s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
    rw [axisMono, monoSum_append, h2, h10, h4, fallCoeffs_spec, sum_range_succ]
    simp only [monoVal, fval_of_toVal_coe hc, pow_zero, one_mul]
    push_cast
    rw [hq, hsM, mul_pow, div_pow]
    field_simp

theorem cval_zero_right (u : AzBigExpFloat) : cval u zero = ((fval u : ℝ) : ℂ) := by
  unfold cval; rw [show fval zero = 0 from rfl]; simp

/-- The bounds `max(1, |u|) |t/s|` and `|u| |u − 1| |t/s|²`. -/
def axisBounds (u s t : AzBigExpFloat) : AzBigExpFloat × AzBigExpFloat :=
  let ρ := upDiv t.abs s
  (upMul (maxOf one u.abs) ρ, upMul (upMul u.abs (subOneUp u)) (upMul ρ ρ))

theorem axisBounds_spec {u s t : AzBigExpFloat} (hu : u.isFinite = true) (hs : s.isFinite = true)
    (ht : t.isFinite = true) (hs0 : 0 < fval s) : ∃ W : ℝ, 1 ≤ W ∧ ‖cval u zero‖ ≤ W ∧
      AtLeast (axisBounds u s t).1 (W * ‖((fval t / fval s : ℝ) : ℂ) * Complex.I‖) ∧
      AtLeast (axisBounds u s t).2
        (‖cval u zero‖ * ‖cval u zero - 1‖ * ‖((fval t / fval s : ℝ) : ℂ) * Complex.I‖ ^ 2) := by
  have hn : ‖((fval t / fval s : ℝ) : ℂ) * Complex.I‖ = |fval t| / fval s := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hs0]
  have hρ : AtLeast (upDiv t.abs s) (|fval t| / fval s) := by
    obtain ⟨r, hr, hr1, -⟩ := roundVal_ceiling_abs 64 (|fval t| / fval s)
    refine ⟨r, ?_, by positivity, hr1⟩
    unfold upDiv
    rw [divPrecRound_eq_liftVal₂, liftVal₂, toVal_abs_of_isFinite ht, toVal_of_isFinite hs, Option.bind_some,
      Option.bind_some, Spec.div_coe_coe _ _ hs0.ne']
    exact hr
  have hc : ‖cval u zero‖ = |fval u| := by rw [cval_zero_right, Complex.norm_real, Real.norm_eq_abs]
  have hc1 : ‖cval u zero - 1‖ = |fval u - 1| := by
    rw [cval_zero_right, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hn, hc, hc1]
  refine ⟨max 1 |fval u|, le_max_left _ _, le_max_right _ _, ?_, ?_⟩
  · exact AtLeast.mul ⟨_, toVal_maxOf toVal_one' (toVal_abs_of_isFinite hu),
      zero_le_one.trans (le_max_left _ _), le_rfl⟩ hρ
  · rw [pow_two]
    exact ((atLeast_abs hu).mul (subOneUp_spec hu)).mul (hρ.mul hρ)

/-- The terms up to degree `N + 1` of a part of `z ^ u` next to an axis. -/
def axisSeries? (sn : Bool) (p : ℕ) [NeZero p] (a b u : AzBigExpFloat) (N : ℕ) : Option SeriesData :=
  let k := axisRot a b
  let s := k.2.1
  let t := k.2.2
  let q := exactMul (ofAzInt (AzInt.ofInt k.1)) u
  let g := quarterTurn false q
  let h := quarterTurn true q
  let r := powPrecRound s u (axisPrec p s) .Floor
  let c := axisBounds u s t
  if s.isPositive ∧ g.2 = .eq ∧ h.2 = .eq ∧ r.2 = .eq ∧ le c.1 (powerOf2 (AzInt.ofInt (-1))) then
    let T := upMul r.1 (upMul c.2 (upPow c.1 N))
    some ⟨partMono sn (mulMono [(0, exactMul r.1 g.1), (1, exactMul r.1 h.1)] (axisMono u s t (N + 1) (N + 2))),
      exactAdd T (powerOf2 (expOf T)),
      exactMul (ofAzNat (AzNat.factorial (N + 1))) (s.exactPowBin (N + 1))⟩
  else none

theorem axisSeries?_spec (sn : Bool) (p : ℕ) [NeZero p] {a b u : AzBigExpFloat} (ha : a.isFinite = true)
    (hb : b.isFinite = true) (hu : u.isFinite = true) {N : ℕ} {d : SeriesData}
    (hd : axisSeries? sn p a b u N = some d) : d.IsFor (partOf sn (cval a b ^ ((fval u : ℝ) : ℂ))) := by
  unfold axisSeries? at hd
  dsimp only at hd
  split_ifs at hd with hc
  obtain ⟨hs0, h1, h2, h3, h4⟩ := hc
  rw [Option.some.injEq] at hd
  have hsf : (axisRot a b).2.1.isFinite = true := by
    unfold axisRot at hs0 ⊢
    split_ifs at hs0 ⊢
    exacts [ha, isFinite_of_toVal_coe (toVal_neg_of_coe (toVal_of_isFinite ha)),
      isFinite_of_toVal_coe (toVal_neg_of_coe (toVal_of_isFinite ha)), hb,
      isFinite_of_toVal_coe (toVal_neg_of_coe (toVal_of_isFinite hb))]
  have hs := fval_pos_of_isPositive hs0 hsf
  obtain ⟨-, htf, hlog⟩ := axisRot_spec ha hb hs
  have hab : cval a b ≠ 0 := fun h => by
    have ha0 : fval a = 0 := by have := congrArg Complex.re h; simpa [cval] using this
    have hb0 : fval b = 0 := by have := congrArg Complex.im h; simpa [cval] using this
    unfold axisRot at hs
    have fa := fval_of_toVal_coe (toVal_neg_of_coe (toVal_of_isFinite ha))
    have fb := fval_of_toVal_coe (toVal_neg_of_coe (toVal_of_isFinite hb))
    split_ifs at hs <;> simp only [fa, fb, ha0, hb0, neg_zero, lt_self_iff_false] at hs
  set k := (axisRot a b).1
  set s := (axisRot a b).2.1
  set t := (axisRot a b).2.2
  have hk := toVal_ofAzInt (AzInt.ofInt k)
  rw [AzInt.toInt_ofInt] at hk
  have hq := toVal_exactMul_coe hk (toVal_of_isFinite hu)
  have hqf := isFinite_of_toVal_coe hq
  have hqv := fval_of_toVal_coe hq
  set q := exactMul (ofAzInt (AzInt.ofInt k)) u
  have g1 := quarterTurn_toVal false hqf h1
  have g2 := quarterTurn_toVal true hqf h2
  rw [pow_float_of_pos hsf hu hs] at h3
  have hR := toVal_of_roundVal_eq h3
  rw [← pow_float_of_pos hsf hu hs] at hR
  set R := fval s ^ fval u with hRd
  have hR0 : 0 < R := Real.rpow_pos_of_pos hs _
  set x : ℂ := ((fval t / fval s : ℝ) : ℂ) * Complex.I with hxd
  -- the value
  set G : ℂ := (R : ℂ) * Complex.exp (((Real.pi / 2 * fval q : ℝ) : ℂ) * Complex.I) with hG
  have hsc : (fval s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h1x : (1 + x) ≠ 0 := fun h => by have := congrArg Complex.re h; simp [hxd] at this
  have hval : cval a b ^ ((fval u : ℝ) : ℂ) = G * (1 + x) ^ cval u zero := by
    have hζ : cval s t = ((fval s : ℝ) : ℂ) * (1 + x) := by
      unfold cval; rw [hxd]; push_cast; field_simp
    rw [Complex.cpow_def_of_ne_zero hab, hlog, hζ, Complex.log_ofReal_mul hs h1x, cval_zero_right,
      Complex.cpow_def_of_ne_zero h1x, hG, hRd, Real.rpow_def_of_pos hs, Complex.ofReal_exp, ← Complex.exp_add,
      ← Complex.exp_add, hqv]
    congr 1
    push_cast; ring
  -- the bounds
  obtain ⟨W, hW, hwW, b1, b2⟩ := axisBounds_spec hu hsf htf hs
  have hT := (show AtLeast (powPrecRound s u (axisPrec p s) .Floor).1 R from ⟨R, hR, hR0.le, le_rfl⟩).mul (b2.mul (b1.pow N))
  obtain ⟨c, hc, -, hc1⟩ := b1
  have hc2 : c ≤ 1 / 2 := by
    have := (le_eq_true_iff hc (toVal_powerOf2 (AzInt.ofInt (-1)))).mp h4
    rw [AzInt.toInt_ofInt] at this
    norm_num at this ⊢
    exact this
  have htail := norm_one_add_cpow_sub_sum_le hW hwW (hc1.trans hc2) N
  -- the terms
  obtain ⟨m1, m2⟩ := axisMono_spec hu hsf htf hs (N + 1) (N + 2) le_rfl
  have r1 := toVal_exactMul_coe hR g1
  have r2 := toVal_exactMul_coe hR g2
  have hGm : MonoFinite [((0 : ℕ), exactMul (powPrecRound s u (axisPrec p s) .Floor).1 (quarterTurn false q).1),
      ((1 : ℕ), exactMul (powPrecRound s u (axisPrec p s) .Floor).1 (quarterTurn true q).1)] := fun m hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact isFinite_of_toVal_coe r1
    · rw [List.mem_singleton.mp hm]; exact isFinite_of_toVal_coe r2
  have hGv : monoSum [((0 : ℕ), exactMul (powPrecRound s u (axisPrec p s) .Floor).1 (quarterTurn false q).1),
      ((1 : ℕ), exactMul (powPrecRound s u (axisPrec p s) .Floor).1 (quarterTurn true q).1)] = G := by
    rw [monoSum_cons, monoSum_cons]
    simp only [monoVal, fval_of_toVal_coe r1, fval_of_toVal_coe r2, pow_zero, pow_one, monoSum, List.map_nil,
      List.sum_nil, add_zero, mul_one]
    rw [hG, Complex.exp_mul_I]
    unfold cosSin
    simp only [Bool.false_eq_true, ↓reduceIte]
    push_cast; ring
  obtain ⟨m3, m4⟩ := mulMono_spec hGm m1
  obtain ⟨m5, m6⟩ := partMono_spec sn m3
  have hDv := toVal_exactMul_coe (toVal_ofAzNat (AzNat.factorial (N + 1))) (exactPowBin_spec hsf (N + 1))
  rw [AzNat.toNat_factorial] at hDv
  have hD0 : (0 : ℝ) < (N + 1).factorial * fval s ^ (N + 1) :=
    mul_pos (by exact_mod_cast (N + 1).factorial_pos) (pow_pos hs _)
  obtain ⟨T, hT1, -, hT2⟩ := hT
  subst hd
  have hP := toVal_powerOf2 (expOf (upMul (powPrecRound s u (axisPrec p s) .Floor).1
    (upMul (axisBounds u s t).2 (upPow (axisBounds u s t).1 N))))
  refine ⟨m5, _, _, toVal_exactAdd (isFinite_of_toVal_coe hT1) (isFinite_of_toVal_coe hP), hDv, hD0, ?_⟩
  rw [fval_of_toVal_coe hT1, fval_of_toVal_coe hP]
  refine lt_of_le_of_lt ?_ (lt_add_of_pos_right T (by positivity))
  refine le_trans ?_ hT2
  dsimp only
  rw [m6, m4, hGv, m2, hval]
  set A := ∑ n ∈ range (N + 2), fallC (cval u zero) n / n.factorial * x ^ n
  have hp : ∀ w : ℂ, partOf sn (G * (((N + 1).factorial * fval s ^ (N + 1) : ℝ) * w))
      / ((N + 1).factorial * fval s ^ (N + 1)) = partOf sn (G * w) := fun w => by
    rw [show G * ((((N + 1).factorial * fval s ^ (N + 1) : ℝ) : ℂ) * w)
      = (((N + 1).factorial * fval s ^ (N + 1) : ℝ) : ℂ) * (G * w) by ring]
    unfold partOf
    rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    cases sn
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [mul_div_cancel_left₀ _ hD0.ne']
    · simp only [↓reduceIte]; rw [mul_div_cancel_left₀ _ hD0.ne']
  rw [hp]
  have hsub : partOf sn (G * (1 + x) ^ cval u zero) - partOf sn (G * A)
      = partOf sn (G * ((1 + x) ^ cval u zero - A)) := by
    rw [mul_sub]; cases sn <;> simp [partOf]
  rw [hsub]
  refine (abs_partOf_le sn _).trans ?_
  have hGn : ‖G‖ = R := by
    rw [hG, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0]
  rw [norm_mul, hGn]
  exact mul_le_mul_of_nonneg_left htail hR0.le

/-- The data for the working precision `w`, if the base is close enough to an axis. -/
def axisSeriesAt? (sn : Bool) (p : ℕ) [NeZero p] (a b u : AzBigExpFloat) (w : ℕ) : Option SeriesData :=
  let k := axisRot a b
  if k.2.2.isZero || decide (expOf k.2.1 < expOf k.2.2 + AzInt.ofInt 8) then none
  else
    let j := tinyExtra (expOf (axisBounds u k.2.1 k.2.2).1)
    let N := w / j + 7
    if 8 ≤ j ∧ N ≤ 40 then axisSeries? sn p a b u N else none

theorem axisSeriesAt?_spec (sn : Bool) (p : ℕ) [NeZero p] {a b u : AzBigExpFloat} (ha : a.isFinite = true)
    (hb : b.isFinite = true) (hu : u.isFinite = true) {w : ℕ} {d : SeriesData}
    (hd : axisSeriesAt? sn p a b u w = some d) : d.IsFor (partOf sn (cval a b ^ ((fval u : ℝ) : ℂ))) := by
  unfold axisSeriesAt? at hd
  dsimp only at hd
  split_ifs at hd
  exact axisSeries?_spec sn p ha hb hu hd

/-- The bracket of a part of `z ^ u`. -/
def axisSeriesAlt (sn : Bool) (p : ℕ) [NeZero p] (a b u : AzBigExpFloat) (w : ℕ) : Option (Roundable × Roundable) :=
  (axisSeriesAt? sn p a b u w).map fun d => d.approx (zero, zero)

theorem axisSeriesAlt_spec (sn : Bool) (p : ℕ) [NeZero p] {a b u : AzBigExpFloat} (ha : a.isFinite = true)
    (hb : b.isFinite = true) (hu : u.isFinite = true) {w : ℕ} {q : Roundable × Roundable}
    (hq : axisSeriesAlt sn p a b u w = some q) : IsBracket q (partOf sn (cval a b ^ ((fval u : ℝ) : ℂ))) := by
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hq
  have h0 : zero.toVal = some ((0 : ℝ) : EReal) := by rw [toVal_zero, EReal.coe_zero]
  have := (axisSeriesAt?_spec sn p ha hb hu hd).approx_spec (q := (zero, zero)) (y := 0) (δ := 0)
    ⟨0, 0, h0, h0, le_rfl, le_rfl, by simp⟩
  rwa [add_zero] at this

end Azurite.AzBigExpFloat
