/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.PowIntPart

@[expose] public section

/-!
# Brackets next to an axis, with exact terms: the general case

Let `z = i^k (s + ti)` as in `PowAxis.lean`, with `x = ti/s` small, and `w = u + vi`.  With `c = ln s + i kπ/2`,

  `z ^ w = P e^A (1 + x)^w`,

where either `P = e^(uc)` is a Gaussian rational whose parts are short floats and `A = ivc` (`exactAxisPow?`: for example
`P = 1 + i` for `z = −4 + ei`, `u = 1/4`), or the inverse of such a number for `u < 0`, kept as floats over a float divisor
(`exactAxisPowDiv?`: `P = 3/9` for `z = 9 + ei`, `u = −1/2`), or `P = 1` and `A = wc`.  The terms of `Q = P (1 + x)^w` up to some degree are exact
floats over a common divisor (`axisMonoW`), and

  `z ^ w = Q + Q (e^A − 1)`,

where `e^A − 1` is enclosed with a small relative error, and is exactly `0` for `A = 0`.  So a part of `z ^ w` is bracketed by
exact terms and a small enclosure, also if it is extremely close to a short number that is not a part of `P`: the
imaginary part of `(4 + ei)^e` is close to `e²/4`.  Only the validity of the bracket is claimed (`axisGen?_spec`).
-/

namespace Azurite.AzBigExpFloat

open AzComplexBigExpFloat Finset

/-! ### The odd form of an exponent -/

/-- The sign, the odd integer `o` and the exponent `E` with `u = ±o · 2^E`, for a finite `u ≠ 0`. -/
def oddForm (u : AzBigExpFloat) : Bool × AzNat × AzInt :=
  match u with
  | .finite s e _ m _ =>
    let c := m.trailingZeros.getD 0
    (s, m.shiftRight c, e - (AzNat.ofNat m.size).toAzInt + (AzNat.ofNat c).toAzInt)
  | _ => (true, 1, 0)

theorem oddForm_spec {u : AzBigExpFloat} (hu : u.isNormal = true) : (oddForm u).2.1.toNat % 2 = 1 ∧
    fval u = (if (oddForm u).1 then 1 else -1) * (oddForm u).2.1.toNat * 2 ^ (oddForm u).2.2.toInt := by
  cases u with
  | finite s e q m hv =>
    have hm : m ≠ 0 := finiteValid_ne_zero hv
    have h1 := toNat_eq_shiftRight_trailingZeros_mul m hm
    unfold oddForm
    dsimp only
    constructor
    · rw [AzNat.trailingZeros_eq_padicValNat m hm, Option.getD_some, AzNat.toNat_shiftRight] at *
      have h2 := Nat.not_dvd_ordCompl Nat.prime_two (toNat_ne_zero_of_ne_zero hm)
      rw [Nat.factorization_def _ Nat.prime_two] at h2
      omega
    · generalize m.trailingZeros.getD 0 = c at h1
      generalize m.shiftRight c = o at h1
      show finiteVal s e m = _
      unfold finiteVal
      rw [AzInt.toInt_add, AzInt.toInt_sub, AzNat.toInt_toAzInt, AzNat.toInt_toAzInt, AzNat.toNat_ofNat,
        AzNat.toNat_ofNat, zpow_add₀ two_ne_zero, zpow_natCast]
      have h3 : (m.toNat : ℝ) = o.toNat * 2 ^ c := by exact_mod_cast h1
      rw [h3]; ring
  | _ => simp [isNormal] at hu

/-- `±o`. -/
def signedInt (s : Bool) (o : AzNat) : AzInt := AzInt.mkNorm s o

theorem toInt_signedInt (s : Bool) (o : AzNat) :
    (signedInt s o).toInt = (if s then 1 else -1) * (o.toNat : ℤ) := by
  unfold signedInt
  rw [AzInt.toInt_mkNorm]
  cases s <;> simp

section

variable {a b u : AzBigExpFloat}

theorem cval_ne_zero (h0 : fval a ≠ 0 ∨ fval b ≠ 0) : cval a b ≠ 0 := fun h => by
  rcases h0 with h' | h'
  · exact h' (by have := congrArg Complex.re h; simpa [cval] using this)
  · exact h' (by have := congrArg Complex.im h; simpa [cval] using this)

/-- `z ^ u = (z ^ (1/2^k)) ^ n` for `u = n / 2^k`. -/
theorem cpow_eq_root_zpow (z : ℂ) {w : ℝ} {n : ℤ} {k : ℕ} (h : w = n * (2 ^ k : ℝ)⁻¹) :
    z ^ (w : ℂ) = (z ^ ((2 ^ k : ℕ) : ℂ)⁻¹) ^ n := by
  rw [← Complex.cpow_int_mul]
  congr 1
  rw [h]; push_cast; rfl

/-- The data of `u = n / 2^k`: `n = ±o` and `k = −E`. -/
theorem oddForm_neg (hu : u.isNormal = true) (hE : ¬ (oddForm u).2.2.sign = true) :
    fval u = ((signedInt (oddForm u).1 (oddForm u).2.1).toInt : ℝ) * (2 ^ (oddForm u).2.2.abs.toNat : ℝ)⁻¹ ∧
      (signedInt (oddForm u).1 (oddForm u).2.1).toInt % 2 = 1 := by
  obtain ⟨h1, h2⟩ := oddForm_spec hu
  rw [toInt_signedInt]
  constructor
  · rw [h2]
    have : (oddForm u).2.2.toInt = -((oddForm u).2.2.abs.toNat : ℤ) := by
      unfold AzInt.toInt; rw [ite_eq_right hE]
    rw [this, zpow_neg, zpow_natCast]
    cases (oddForm u).1 <;> push_cast <;> ring
  · cases (oddForm u).1 <;> simp <;> omega

end

/-! ### Enclosures at one precision -/

/-- The product of two enclosures of any signs. -/
def enclMulAny (W : ℕ) (a b : Encl) : Encl :=
  (minOf (minOf (mulPrecRound a.1 b.1 W .Floor).1 (mulPrecRound a.1 b.2 W .Floor).1)
      (minOf (mulPrecRound a.2 b.1 W .Floor).1 (mulPrecRound a.2 b.2 W .Floor).1),
    maxOf (maxOf (mulPrecRound a.1 b.1 W .Ceiling).1 (mulPrecRound a.1 b.2 W .Ceiling).1)
      (maxOf (mulPrecRound a.2 b.1 W .Ceiling).1 (mulPrecRound a.2 b.2 W .Ceiling).1))

/-- The sum of two enclosures. -/
def enclAddAny (W : ℕ) (a b : Encl) : Encl :=
  ((addPrecRound a.1 b.1 W .Floor).1, (addPrecRound a.2 b.2 W .Ceiling).1)

/-- A product is between the smallest and the largest product of the ends. -/
theorem mul_mem_corners {x y a b c d : ℝ} (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  constructor
  · rcases le_total 0 y with hy | hy
    · -- `x y ≥ a y`, and `a y` is between `a c` and `a d`
      have h1 : a * y ≤ x * y := mul_le_mul_of_nonneg_right hx1 hy
      rcases le_total 0 a with ha | ha
      · exact (min_le_left _ _).trans ((min_le_left _ _).trans ((mul_le_mul_of_nonneg_left hy1 ha).trans h1))
      · exact (min_le_left _ _).trans ((min_le_right _ _).trans ((mul_le_mul_of_nonpos_left hy2 ha).trans h1))
    · have h1 : b * y ≤ x * y := mul_le_mul_of_nonpos_right hx2 hy
      rcases le_total 0 b with hb | hb
      · exact (min_le_right _ _).trans ((min_le_left _ _).trans ((mul_le_mul_of_nonneg_left hy1 hb).trans h1))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((mul_le_mul_of_nonpos_left hy2 hb).trans h1))
  · rcases le_total 0 y with hy | hy
    · have h1 : x * y ≤ b * y := mul_le_mul_of_nonneg_right hx2 hy
      rcases le_total 0 b with hb | hb
      · exact h1.trans ((mul_le_mul_of_nonneg_left hy2 hb).trans ((le_max_right _ _).trans (le_max_right _ _)))
      · exact h1.trans ((mul_le_mul_of_nonpos_left hy1 hb).trans ((le_max_left _ _).trans (le_max_right _ _)))
    · have h1 : x * y ≤ a * y := mul_le_mul_of_nonpos_right hx1 hy
      rcases le_total 0 a with ha | ha
      · exact h1.trans ((mul_le_mul_of_nonneg_left hy2 ha).trans ((le_max_right _ _).trans (le_max_left _ _)))
      · exact h1.trans ((mul_le_mul_of_nonpos_left hy1 ha).trans ((le_max_left _ _).trans (le_max_left _ _)))

theorem enclMulAny_spec {a b : Encl} {x y : ℝ} (ha : IsEncl a x) (hb : IsEncl b y) {W : ℕ} (hW : W ≠ 0) :
    IsEncl (enclMulAny W a b) (x * y) := by
  have : NeZero W := ⟨hW⟩
  obtain ⟨a1, a2, ha1, ha2, hx1, hx2⟩ := ha
  obtain ⟨b1, b2, hb1, hb2, hy1, hy2⟩ := hb
  obtain ⟨f11, e11, l11, -⟩ := mulFloor_abs ha1 hb1 W
  obtain ⟨f12, e12, l12, -⟩ := mulFloor_abs ha1 hb2 W
  obtain ⟨f21, e21, l21, -⟩ := mulFloor_abs ha2 hb1 W
  obtain ⟨f22, e22, l22, -⟩ := mulFloor_abs ha2 hb2 W
  obtain ⟨c11, d11, u11, -⟩ := mulCeiling_abs ha1 hb1 W
  obtain ⟨c12, d12, u12, -⟩ := mulCeiling_abs ha1 hb2 W
  obtain ⟨c21, d21, u21, -⟩ := mulCeiling_abs ha2 hb1 W
  obtain ⟨c22, d22, u22, -⟩ := mulCeiling_abs ha2 hb2 W
  obtain ⟨m1, m2⟩ := mul_mem_corners hx1 hx2 hy1 hy2
  refine ⟨_, _, toVal_minOf (toVal_minOf e11 e12) (toVal_minOf e21 e22),
    toVal_maxOf (toVal_maxOf d11 d12) (toVal_maxOf d21 d22), le_trans ?_ m1, m2.trans ?_⟩
  · exact min_le_min (min_le_min l11 l12) (min_le_min l21 l22)
  · exact max_le_max (max_le_max u11 u12) (max_le_max u21 u22)

theorem enclAddAny_spec {a b : Encl} {x y : ℝ} (ha : IsEncl a x) (hb : IsEncl b y) {W : ℕ} (hW : W ≠ 0) :
    IsEncl (enclAddAny W a b) (x + y) := by
  have : NeZero W := ⟨hW⟩
  obtain ⟨a1, a2, ha1, ha2, hx1, hx2⟩ := ha
  obtain ⟨b1, b2, hb1, hb2, hy1, hy2⟩ := hb
  obtain ⟨f, ef, lf, -⟩ := addFloor_abs ha1 hb1 W
  obtain ⟨c, ec, uc, -⟩ := addCeiling_abs ha2 hb2 W
  exact ⟨f, c, ef, ec, by linarith, by linarith⟩

theorem isEncl_neg {a : Encl} {x : ℝ} (ha : IsEncl a x) : IsEncl (-a.2, -a.1) (-x) := by
  obtain ⟨a1, a2, ha1, ha2, hx1, hx2⟩ := ha
  exact ⟨-a2, -a1, toVal_neg_of_coe ha2, toVal_neg_of_coe ha1, by linarith, by linarith⟩

theorem isEncl_of_eCv {A : ℕ → Encl} {x : ℝ} (hA : ECv A x) {W : ℕ} (hW : 64 ≤ W) : IsEncl (A W) x := by
  obtain ⟨ε, -, h⟩ := hA
  obtain ⟨lo, hi, h1, h2, h3, h4, -⟩ := h W hW
  exact ⟨lo, hi, h1, h2, h3, h4⟩

/-- An enclosure from exact terms and a bound for the remainder. -/
def SeriesData.encl (d : SeriesData) (W : ℕ) : Encl :=
  let T := exactMul d.rest d.divisor
  ((sumDivPrecRound (d.terms ++ [-T]) d.divisor W .Floor).1, (sumDivPrecRound (d.terms ++ [T]) d.divisor W .Ceiling).1)

theorem SeriesData.IsFor.encl_spec {d : SeriesData} {x : ℝ} (hd : d.IsFor x) {W : ℕ} (hW : W ≠ 0) :
    IsEncl (d.encl W) x := by
  have : NeZero W := ⟨hW⟩
  obtain ⟨hl, T, D, hT, hD, hD0, hx⟩ := hd
  have hTD := toVal_exactMul_coe hT hD
  have key : ∀ {r : AzBigExpFloat} {c : ℝ} (mode : RoundingMode), r.toVal = some ((c * D : ℝ) : EReal) →
      sumDivPrecRound (d.terms ++ [r]) d.divisor W mode
        = roundVal W mode (some ((realSum d.terms / D + c : ℝ) : EReal)) := fun {r c} mode hr => by
    have hf : AllFinite (d.terms ++ [r]) := fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · exact hl x h
      · rw [List.mem_singleton.mp h]; exact isFinite_of_toVal_coe hr
    have hs : realSum (d.terms ++ [r]) = realSum d.terms + c * D := by
      unfold realSum
      rw [List.map_append, List.sum_append]
      simp [fval_of_toVal_coe hr]
    rw [sumDivPrecRound_eq _ (isFinite_of_toVal_coe hD) (by rw [fval_of_toVal_coe hD]; exact hD0),
      spec_sum_of_finite hf, fval_of_toVal_coe hD, Option.bind_some, Spec.div_coe_coe _ _ hD0.ne', hs]
    congr 4
    field_simp
  obtain ⟨d1, d2⟩ := abs_lt.mp hx
  obtain ⟨lo, hlo, hlo1, -⟩ := roundVal_floor_abs W (realSum d.terms / D + -T)
  obtain ⟨hi, hhi, hhi1, -⟩ := roundVal_ceiling_abs W (realSum d.terms / D + T)
  unfold SeriesData.encl
  dsimp only
  rw [key .Floor (c := -T) (by rw [toVal_neg_of_coe hTD, neg_mul]), key .Ceiling hTD]
  exact ⟨lo, hi, hlo, hhi, by linarith, by linarith⟩

/-! ### The series for a complex exponent -/

/-- The monomials of `M! s^M ∑_{n<m} w(w−1)⋯(w−n+1)/n! (ti/s)^n` for `w = u + vi`, for `m ≤ M + 1`. -/
def axisMonoW (u v s t : AzBigExpFloat) (M : ℕ) : ℕ → List Mono
  | 0 => []
  | m + 1 => axisMonoW u v s t M m ++
      scaleMono (m, exactMul (ofAzNat (AzNat.factorialQuotient M m)) (exactMul (s.exactPowBin (M - m)) (t.exactPowBin m)))
        (polyMono u v (fallCoeffs m) 0)

theorem axisMonoW_spec {u v s t : AzBigExpFloat} (hu : u.isFinite = true) (hv : v.isFinite = true)
    (hs : s.isFinite = true) (ht : t.isFinite = true) (hs0 : 0 < fval s) (M m : ℕ) (hm : m ≤ M + 1) :
    MonoFinite (axisMonoW u v s t M m) ∧ monoSum (axisMonoW u v s t M m)
      = ((M.factorial * fval s ^ M : ℝ) : ℂ) * ∑ n ∈ range m, fallC (cval u v) n / n.factorial
          * (((fval t / fval s : ℝ) : ℂ) * Complex.I) ^ n := by
  induction m with
  | zero => exact ⟨fun x hx => by simp [axisMonoW] at hx, by simp [axisMonoW, monoSum]⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := polyMono_spec hu hv (fallCoeffs m) 0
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
    rw [axisMonoW, monoSum_append, h2, h10, h4, fallCoeffs_spec, sum_range_succ]
    simp only [monoVal, fval_of_toVal_coe hc, pow_zero, one_mul]
    push_cast
    rw [hq, hsM, mul_pow, div_pow]
    field_simp

/-- The bounds `max(1, |u| + |v|) |t/s|` and `(|u| + |v|) (|u − 1| + |v|) |t/s|²`. -/
def axisBoundsW (u v s t : AzBigExpFloat) : AzBigExpFloat × AzBigExpFloat :=
  let ρ := upDiv t.abs s
  let ω := upAdd u.abs v.abs
  (upMul (maxOf one ω) ρ, upMul (upMul ω (upAdd (subOneUp u) v.abs)) (upMul ρ ρ))

theorem axisBoundsW_spec {u v s t : AzBigExpFloat} (hu : u.isFinite = true) (hv : v.isFinite = true)
    (hs : s.isFinite = true) (ht : t.isFinite = true) (hs0 : 0 < fval s) : ∃ W : ℝ, 1 ≤ W ∧ ‖cval u v‖ ≤ W ∧
      AtLeast (axisBoundsW u v s t).1 (W * ‖((fval t / fval s : ℝ) : ℂ) * Complex.I‖) ∧
      AtLeast (axisBoundsW u v s t).2
        (‖cval u v‖ * ‖cval u v - 1‖ * ‖((fval t / fval s : ℝ) : ℂ) * Complex.I‖ ^ 2) := by
  have hn : ‖((fval t / fval s : ℝ) : ℂ) * Complex.I‖ = |fval t| / fval s := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hs0]
  have hρ : AtLeast (upDiv t.abs s) (|fval t| / fval s) := by
    obtain ⟨r, hr, hr1, -⟩ := roundVal_ceiling_abs 64 (|fval t| / fval s)
    refine ⟨r, ?_, by positivity, hr1⟩
    unfold upDiv
    rw [divPrecRound_eq_liftVal₂, liftVal₂, toVal_abs_of_isFinite ht, toVal_of_isFinite hs, Option.bind_some,
      Option.bind_some, Spec.div_coe_coe _ _ hs0.ne']
    exact hr
  obtain ⟨o, ho, ho1, ho2⟩ := (atLeast_abs hu).add (atLeast_abs hv)
  have hω : AtLeast (upAdd u.abs v.abs) ‖cval u v‖ :=
    ⟨o, ho, norm_nonneg _, (norm_cval_le u v).trans ho2⟩
  have hη : AtLeast (upAdd (subOneUp u) v.abs) ‖cval u v - 1‖ := by
    refine ((subOneUp_spec hu).add (atLeast_abs hv)).mono (norm_nonneg _) ?_
    have e : cval u v - 1 = ((fval u - 1 : ℝ) : ℂ) + fval v * Complex.I := by unfold cval; push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  rw [hn]
  refine ⟨max 1 o, le_max_left _ _, ((norm_cval_le u v).trans ho2).trans (le_max_right _ _), ?_, ?_⟩
  · exact AtLeast.mul ⟨_, toVal_maxOf toVal_one' ho, zero_le_one.trans (le_max_left _ _), le_rfl⟩ hρ
  · rw [pow_two]
    exact (hω.mul hη).mul (hρ.mul hρ)

/-! ### An exact power of the point on the axis -/

/-- `i^k s`, with `−s` for `k = ±2`. -/
def axisPoint (k : ℤ) (s : AzBigExpFloat) : AzBigExpFloat × AzBigExpFloat :=
  if k = 0 then (s, zero) else if k = 1 then (zero, s) else if k = -1 then (zero, -s) else (-s, zero)

/-- A Gaussian rational `r` and an integer `n` with `r^n = (i^k s)^u`, if there are such with a root that is not too deep. -/
def axisPowBase (k : ℤ) (s u : AzBigExpFloat) : Option ((AzBigExpFloat × AzBigExpFloat) × AzInt) :=
  if (oddForm u).2.2.sign then
    some (axisPoint k s, signedInt (oddForm u).1 ((oddForm u).2.1 <<< (oddForm u).2.2.abs.toNat))
  else (exactRoot? (oddForm u).2.2.abs.toNat (axisPoint k s).1 (axisPoint k s).2).map
    fun r => (r, signedInt (oddForm u).1 (oddForm u).2.1)

/-- The parts of `r^n`, if they are floats with `B` bits; the conjugate for `k = −2`. -/
def axisPowParts (k : ℤ) (rn : (AzBigExpFloat × AzBigExpFloat) × AzInt) (B : ℕ) [NeZero B] :
    Option (AzBigExpFloat × AzBigExpFloat) :=
  if (powIntPart false rn.1.1 rn.1.2 rn.2 B .Floor).2 = .eq ∧ (powIntPart true rn.1.1 rn.1.2 rn.2 B .Floor).2 = .eq then
    some ((powIntPart false rn.1.1 rn.1.2 rn.2 B .Floor).1,
      if k = -2 then -(powIntPart true rn.1.1 rn.1.2 rn.2 B .Floor).1 else (powIntPart true rn.1.1 rn.1.2 rn.2 B .Floor).1)
  else none

/-- `e^(u (ln s + i kπ/2))`, if `u ≠ 0` and its parts are floats with `B` bits. -/
def exactAxisPow? (k : ℤ) (s u : AzBigExpFloat) (B : ℕ) [NeZero B] : Option (AzBigExpFloat × AzBigExpFloat) :=
  if u.isNormal ∧ (oddForm u).2.2.abs.toNat ≤ B + 64 + (expOf s).abs.size then
    (axisPowBase k s u).bind fun rn => axisPowParts k rn B
  else none

theorem cval_re (x y : AzBigExpFloat) : (cval x y).re = fval x := by simp [cval]

theorem cval_im (x y : AzBigExpFloat) : (cval x y).im = fval y := by simp [cval]

theorem axisPoint_spec {k : ℤ} (hk : k = 0 ∨ k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2) {s : AzBigExpFloat}
    (hs : s.isFinite = true) (hs0 : 0 < fval s) :
    (axisPoint k s).1.isFinite = true ∧ (axisPoint k s).2.isFinite = true ∧
      cval (axisPoint k s).1 (axisPoint k s).2 = Complex.exp ((Real.log (fval s) : ℂ)
        + (((if k = -2 then 2 else k : ℤ) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
  have hns := toVal_neg_of_coe (toVal_of_isFinite hs)
  have hnf := isFinite_of_toVal_coe hns
  have hnv := fval_of_toVal_coe hns
  have hz : fval zero = 0 := rfl
  have hexp : ∀ κ : ℤ, Complex.exp ((Real.log (fval s) : ℂ) + ((κ * (Real.pi / 2) : ℝ) : ℂ) * Complex.I)
      = (fval s : ℂ) * Complex.I ^ κ := fun κ => by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hs0]
    congr 1
    rw [show ((κ * (Real.pi / 2) : ℝ) : ℂ) * Complex.I = (κ : ℂ) * (Real.pi / 2 * Complex.I) by push_cast; ring,
      Complex.exp_intCast_mul, Complex.exp_pi_div_two_mul_I]
  unfold axisPoint
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · refine ⟨hs, rfl, ?_⟩
    simp only [↓reduceIte]
    rw [show (if (0 : ℤ) = -2 then (2 : ℤ) else 0) = 0 by decide, hexp, zpow_zero, mul_one]
    unfold cval; rw [hz]; simp
  · refine ⟨rfl, hs, ?_⟩
    simp only [show ¬ (1 : ℤ) = 0 by decide, ↓reduceIte]
    rw [show (if (1 : ℤ) = -2 then (2 : ℤ) else 1) = 1 by decide, hexp, zpow_one]
    unfold cval; rw [hz]; simp
  · refine ⟨rfl, hnf, ?_⟩
    simp only [show ¬ (-1 : ℤ) = 0 by decide, show ¬ (-1 : ℤ) = 1 by decide, ↓reduceIte]
    rw [show (if (-1 : ℤ) = -2 then (2 : ℤ) else -1) = -1 by decide, hexp, zpow_neg_one, Complex.inv_I]
    unfold cval; rw [hz, hnv]; push_cast; ring
  · refine ⟨hnf, rfl, ?_⟩
    simp only [show ¬ (2 : ℤ) = 0 by decide, show ¬ (2 : ℤ) = 1 by decide, show ¬ (2 : ℤ) = -1 by decide, ↓reduceIte]
    rw [show (if (2 : ℤ) = -2 then (2 : ℤ) else 2) = 2 by decide, hexp,
      show Complex.I ^ (2 : ℤ) = -1 by rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Complex.I_sq]]
    unfold cval; rw [hz, hnv]; push_cast; ring
  · refine ⟨hnf, rfl, ?_⟩
    simp only [show ¬ (-2 : ℤ) = 0 by decide, show ¬ (-2 : ℤ) = 1 by decide, show ¬ (-2 : ℤ) = -1 by decide, ↓reduceIte]
    rw [hexp, show Complex.I ^ (2 : ℤ) = -1 by rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Complex.I_sq]]
    unfold cval; rw [hz, hnv]; push_cast; ring

/-- **The exact power**: `P = e^(u (ln s + i kπ/2))`. -/
theorem exactAxisPow?_spec {k : ℤ} (hk : k = 0 ∨ k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2) {s u : AzBigExpFloat}
    (hs : s.isFinite = true) (hs0 : 0 < fval s) {B : ℕ} [NeZero B] {P : AzBigExpFloat × AzBigExpFloat}
    (h : exactAxisPow? k s u B = some P) : P.1.isFinite = true ∧ P.2.isFinite = true ∧
      cval P.1 P.2 = Complex.exp ((fval u : ℂ) * ((Real.log (fval s) : ℂ)
        + ((k * (Real.pi / 2) : ℝ) : ℂ) * Complex.I)) := by
  have hpi := Real.pi_pos
  obtain ⟨z1, z2, hz⟩ := axisPoint_spec hk hs hs0
  obtain ⟨κ, hκ⟩ : ∃ κ : ℤ, κ = if k = -2 then 2 else k := ⟨_, rfl⟩
  rw [← hκ] at hz
  have hκb : -Real.pi < κ * (Real.pi / 2) ∧ (κ : ℝ) * (Real.pi / 2) ≤ Real.pi := by
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp at hκ <;> rw [hκ] <;> push_cast <;> constructor <;> linarith
  set c : ℂ := (Real.log (fval s) : ℂ) + ((κ * (Real.pi / 2) : ℝ) : ℂ) * Complex.I with hc
  have hcim : c.im = κ * (Real.pi / 2) := by
    rw [hc, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
  have hlogz : Complex.log (cval (axisPoint k s).1 (axisPoint k s).2) = c := by
    rw [hz]; exact Complex.log_exp (by rw [hcim]; exact hκb.1) (by rw [hcim]; exact hκb.2)
  have hz0 : cval (axisPoint k s).1 (axisPoint k s).2 ≠ 0 := by rw [hz]; exact Complex.exp_ne_zero _
  unfold exactAxisPow? at h
  by_cases hcond : u.isNormal = true ∧ (oddForm u).2.2.abs.toNat ≤ B + 64 + (expOf s).abs.size
  swap
  · rw [ite_eq_right hcond] at h; exact absurd h (by simp)
  rw [ite_eq_left hcond] at h
  obtain ⟨hn, -⟩ := hcond
  obtain ⟨rn, hb, hparts⟩ := Option.bind_eq_some_iff.mp h
  -- the base and the integer exponent
  have core : rn.1.1.isFinite = true ∧ rn.1.2.isFinite = true ∧ (fval rn.1.1 ≠ 0 ∨ fval rn.1.2 ≠ 0) ∧
      cval rn.1.1 rn.1.2 ^ rn.2.toInt = Complex.exp ((fval u : ℂ) * c) := by
    have ne0 : ∀ {x y : AzBigExpFloat}, cval x y ≠ 0 → fval x ≠ 0 ∨ fval y ≠ 0 := fun {x y} h0 => by
      by_contra hc'
      push Not at hc'
      exact h0 (by unfold cval; rw [hc'.1, hc'.2]; simp)
    unfold axisPowBase at hb
    by_cases hE : (oddForm u).2.2.sign = true
    · rw [ite_eq_left hE, Option.some.injEq] at hb
      subst hb
      have hnv : fval u
          = ((signedInt (oddForm u).1 ((oddForm u).2.1 <<< (oddForm u).2.2.abs.toNat)).toInt : ℝ) := by
        rw [(oddForm_spec hn).2, toInt_signedInt, toNat_shiftLeft']
        have : (oddForm u).2.2.toInt = ((oddForm u).2.2.abs.toNat : ℤ) := by
          unfold AzInt.toInt; rw [ite_eq_left hE]
        rw [this, zpow_natCast]
        cases (oddForm u).1 <;> push_cast <;> ring
      refine ⟨z1, z2, ne0 hz0, ?_⟩
      dsimp only
      rw [hz, ← Complex.exp_intCast_mul, hnv]
      push_cast; rfl
    · rw [ite_eq_right hE] at hb
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hb
      obtain ⟨r1, r2, r3⟩ := exactRoot?_some _ (x := r.1) (y := r.2) z1 z2 hr
      obtain ⟨e1, -⟩ := oddForm_neg hn hE
      have hr0 : cval r.1 r.2 ≠ 0 := by
        rw [r3]
        exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero
          (inv_ne_zero (Nat.cast_ne_zero.mpr (by positivity)))).mpr hz0
      refine ⟨r1, r2, ne0 hr0, ?_⟩
      dsimp only
      rw [r3, ← cpow_eq_root_zpow _ e1, Complex.cpow_def_of_ne_zero hz0, hlogz, mul_comm]
  obtain ⟨f1, f2, f3, f4⟩ := core
  unfold axisPowParts at hparts
  by_cases hex : (powIntPart false rn.1.1 rn.1.2 rn.2 B .Floor).2 = .eq ∧
      (powIntPart true rn.1.1 rn.1.2 rn.2 B .Floor).2 = .eq
  swap
  · rw [ite_eq_right hex] at hparts; exact absurd hparts (by simp)
  rw [ite_eq_left hex] at hparts
  obtain rfl := Option.some.inj hparts
  obtain ⟨hx, hy⟩ := hex
  rw [powIntPart_eq false f1 f2 f3] at hx
  rw [powIntPart_eq true f1 f2 f3] at hy
  have tx := toVal_of_roundVal_eq hx
  have ty := toVal_of_roundVal_eq hy
  rw [← powIntPart_eq false f1 f2 f3] at tx
  rw [← powIntPart_eq true f1 f2 f3] at ty
  have vx := fval_of_toVal_coe tx
  have vy := fval_of_toVal_coe ty
  have hxy : cval (powIntPart false rn.1.1 rn.1.2 rn.2 B .Floor).1 (powIntPart true rn.1.1 rn.1.2 rn.2 B .Floor).1
      = Complex.exp ((fval u : ℂ) * c) := by
    rw [← f4]
    apply Complex.ext
    · rw [cval_re, vx]; rfl
    · rw [cval_im, vy]; rfl
  dsimp only
  by_cases hk2 : k = -2
  · have hκ2 : κ = 2 := by rw [hκ, ite_eq_left hk2]
    rw [ite_eq_left hk2]
    refine ⟨isFinite_of_toVal_coe tx, isFinite_of_toVal_coe (toVal_neg_of_coe ty), ?_⟩
    have e : cval (powIntPart false rn.1.1 rn.1.2 rn.2 B .Floor).1 (-(powIntPart true rn.1.1 rn.1.2 rn.2 B .Floor).1)
        = (starRingEnd ℂ) (Complex.exp ((fval u : ℂ) * c)) := by
      rw [← hxy]
      apply Complex.ext
      · rw [cval_re, Complex.conj_re, cval_re]
      · rw [cval_im, Complex.conj_im, cval_im, fval_of_toVal_coe (toVal_neg_of_coe ty), vy]
    rw [e, ← Complex.exp_conj, hc, hκ2, hk2]
    congr 1
    simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  · have hκk : κ = k := by rw [hκ, ite_eq_right hk2]
    rw [ite_eq_right hk2]
    exact ⟨isFinite_of_toVal_coe tx, isFinite_of_toVal_coe ty, by rw [hxy, hc, hκk]⟩

/-! ### The bracket -/

/-- The possible rotations. -/
theorem axisRot_cases (a b : AzBigExpFloat) : (axisRot a b).1 = 0 ∨ (axisRot a b).1 = 1 ∨ (axisRot a b).1 = -1 ∨
    (axisRot a b).1 = 2 ∨ (axisRot a b).1 = -2 := by
  unfold axisRot
  split_ifs <;> simp

/-- `e^(u (ln s + i kπ/2))` as `(P₁ + P₂ i) / Δ` with floats `P₁`, `P₂`, `Δ > 0`, if there are such with `B` bits: the power
itself, or for `u < 0` the inverse `conj Q / |Q|²` of a `Q` whose parts are floats, as `9^(−1/2) = 1/3`. -/
def exactAxisPowDiv? (k : ℤ) (s u : AzBigExpFloat) (B : ℕ) [NeZero B] :
    Option ((AzBigExpFloat × AzBigExpFloat) × AzBigExpFloat) :=
  match exactAxisPow? k s u B with
  | some P => some (P, one)
  | none =>
    if u.isNegative then
      (exactAxisPow? k s (-u) B).map fun Q => ((Q.1, -Q.2), exactAdd (exactMul Q.1 Q.1) (exactMul Q.2 Q.2))
    else none

theorem exactAxisPowDiv?_spec {k : ℤ} (hk : k = 0 ∨ k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2) {s u : AzBigExpFloat}
    (hs : s.isFinite = true) (hs0 : 0 < fval s) (hu : u.isFinite = true) {B : ℕ} [NeZero B]
    {R : (AzBigExpFloat × AzBigExpFloat) × AzBigExpFloat} (h : exactAxisPowDiv? k s u B = some R) :
    R.1.1.isFinite = true ∧ R.1.2.isFinite = true ∧ ∃ δ : ℝ, R.2.toVal = some (δ : EReal) ∧ 0 < δ ∧
      cval R.1.1 R.1.2 / (δ : ℂ) = Complex.exp ((fval u : ℂ) * ((Real.log (fval s) : ℂ)
        + ((k * (Real.pi / 2) : ℝ) : ℂ) * Complex.I)) := by
  unfold exactAxisPowDiv? at h
  cases hP : exactAxisPow? k s u B with
  | some P =>
    rw [hP] at h
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨p1, p2, p3⟩ := exactAxisPow?_spec hk hs hs0 hP
    exact ⟨p1, p2, 1, toVal_one', one_pos, by rw [Complex.ofReal_one, div_one]; exact p3⟩
  | none =>
    rw [hP] at h
    dsimp only at h
    by_cases hn : u.isNegative = true
    swap
    · rw [ite_eq_right hn] at h; exact absurd h (by simp)
    rw [ite_eq_left hn] at h
    obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨q1, q2, q3⟩ := exactAxisPow?_spec hk hs hs0 hQ
    rw [fval_neg hu] at q3
    have hq0 : cval Q.1 Q.2 ≠ 0 := by rw [q3]; exact Complex.exp_ne_zero _
    have h11 := toVal_exactMul_coe (toVal_of_isFinite q1) (toVal_of_isFinite q1)
    have h22 := toVal_exactMul_coe (toVal_of_isFinite q2) (toVal_of_isFinite q2)
    have hd := toVal_exactAdd (isFinite_of_toVal_coe h11) (isFinite_of_toVal_coe h22)
    rw [fval_of_toVal_coe h11, fval_of_toVal_coe h22] at hd
    have hns : fval Q.1 * fval Q.1 + fval Q.2 * fval Q.2 = Complex.normSq (cval Q.1 Q.2) := by
      rw [Complex.normSq_apply, cval_re, cval_im]
    have hnq := toVal_neg_of_coe (toVal_of_isFinite q2)
    refine ⟨q1, isFinite_of_toVal_coe hnq, _, hd, by rw [hns]; exact Complex.normSq_pos.mpr hq0, ?_⟩
    have hc : cval Q.1 (-Q.2) = (starRingEnd ℂ) (cval Q.1 Q.2) := by
      apply Complex.ext
      · rw [cval_re, Complex.conj_re, cval_re]
      · rw [cval_im, Complex.conj_im, cval_im, fval_of_toVal_coe hnq]
    rw [hc, hns, div_eq_mul_inv, ← Complex.ofReal_inv, ← Complex.inv_def, q3, ← Complex.exp_neg]
    congr 1
    push_cast
    ring

theorem AtLeast.div {x y : AzBigExpFloat} {t δ : ℝ} (hx : AtLeast x t) (hy : y.toVal = some (δ : EReal))
    (hδ : 0 < δ) : AtLeast (upDiv x y) (t / δ) := by
  obtain ⟨a, ha, h1, h2⟩ := hx
  obtain ⟨r, hr, hr1, -⟩ := divCeiling_abs ha hy hδ.ne' 64
  exact ⟨r, hr, div_nonneg h1 hδ.le, (div_le_div_of_nonneg_right h2 hδ.le).trans hr1⟩

/-- The bracket of a part of `(a + bi) ^ (u + vi)` next to an axis from the terms of `Q` up to degree `N + 1`, at the
working precision `W`. -/
def axisGen? (sn : Bool) (p : ℕ) [NeZero p] (a b u v : AzBigExpFloat) (N W : ℕ) : Option (Roundable × Roundable) :=
  let k := axisRot a b
  let s := k.2.1
  let t := k.2.2
  let c := axisBoundsW u v s t
  if s.isPositive ∧ le c.1 (powerOf2 (AzInt.ofInt (-1))) then
    let Pe := exactAxisPowDiv? k.1 s u (axisPrec (p + t.precision?.getD 1) s)
    let P := (Pe.getD ((one, zero), one)).1
    let Δ := (Pe.getD ((one, zero), one)).2
    let u' := if Pe.isSome then zero else u
    let mono := mulMono [(0, P.1), (1, P.2)] (axisMonoW u v s t (N + 1) (N + 2))
    let T := upDiv (upMul (upAdd P.1.abs P.2.abs) (upMul c.2 (upPow c.1 N))) Δ
    let rest := exactAdd T (powerOf2 (expOf T))
    let D := exactMul Δ (exactMul (ofAzNat (AzNat.factorial (N + 1))) (s.exactPowBin (N + 1)))
    let d : SeriesData := ⟨partMono sn mono, rest, D⟩
    if (u'.isZero && v.isZero) || (decide (k.1 = 0) && eqIEEE s one) then some (d.approx (zero, zero))
    else
      let d' : SeriesData := ⟨partMono (!sn) mono, rest, D⟩
      let kf := ofAzInt (AzInt.ofInt k.1)
      let LS := lnAbsRel p s zero
      let HP : ℕ → Encl := fun w => Encl.half (piBracket w)
      let E : (ℕ → Encl) × (ℕ → Encl) :=
        (linEncl u' (-(exactMul kf v)) one LS HP, linEncl v (exactMul kf u') one LS HP)
      let y1 := enclMulAny W (d.encl W) (expReM1Encl E W)
      let y2 := enclMulAny W (d'.encl W) (expImEncl E W)
      some (d.approx (enclAddAny W y1 (if sn then y2 else (-y2.2, -y2.1))))
  else none

theorem axisGen?_spec (sn : Bool) (p : ℕ) [NeZero p] {a b u v : AzBigExpFloat} (ha : a.isFinite = true)
    (hb : b.isFinite = true) (hu : u.isFinite = true) (hv : v.isFinite = true) {N W : ℕ} (hW : 64 ≤ W)
    {q : Roundable × Roundable} (hq : axisGen? sn p a b u v N W = some q) :
    IsBracket q (partOf sn (cval a b ^ cval u v)) := by
  have hW0 : W ≠ 0 := by omega
  unfold axisGen? at hq
  dsimp only at hq
  by_cases hc : (axisRot a b).2.1.isPositive = true ∧
      le (axisBoundsW u v (axisRot a b).2.1 (axisRot a b).2.2).1 (powerOf2 (AzInt.ofInt (-1))) = true
  swap
  · rw [ite_eq_right hc] at hq; exact absurd hq (by simp)
  rw [ite_eq_left hc] at hq
  obtain ⟨hs0, h4⟩ := hc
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
  have hkc := axisRot_cases a b
  set k := (axisRot a b).1
  set s := (axisRot a b).2.1
  set t := (axisRot a b).2.2
  -- the exact factor
  obtain ⟨⟨P, Δ⟩, hP⟩ : ∃ R, R = (exactAxisPowDiv? k s u (axisPrec (p + t.precision?.getD 1) s)).getD
      ((one, zero), one) := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u', u' = if (exactAxisPowDiv? k s u (axisPrec (p + t.precision?.getD 1) s)).isSome then zero
      else u := ⟨_, rfl⟩
  rw [← hP, ← hu'] at hq
  dsimp only at hq
  set ck : ℂ := (Real.log (fval s) : ℂ) + ((k * (Real.pi / 2) : ℝ) : ℂ) * Complex.I with hck
  have hPs : P.1.isFinite = true ∧ P.2.isFinite = true ∧ u'.isFinite = true ∧ ∃ δ : ℝ, Δ.toVal = some (δ : EReal) ∧
      0 < δ ∧ cval P.1 P.2 / (δ : ℂ) * Complex.exp (cval u' v * ck) = Complex.exp (cval u v * ck) := by
    cases hPe : exactAxisPowDiv? k s u (axisPrec (p + t.precision?.getD 1) s) with
    | some R₀ =>
      obtain ⟨p1, p2, δ, d1, d2, p3⟩ := exactAxisPowDiv?_spec hkc hsf hs hu hPe
      rw [hPe] at hP hu'
      simp only [Option.getD_some, Option.isSome_some, ↓reduceIte] at hP hu'
      subst hP hu'
      refine ⟨p1, p2, rfl, δ, d1, d2, ?_⟩
      rw [p3, ← hck, ← Complex.exp_add]
      congr 1
      unfold cval
      rw [show fval zero = 0 from rfl]
      push_cast; ring
    | none =>
      rw [hPe] at hP hu'
      simp only [Option.getD_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hP hu'
      obtain ⟨rfl, rfl⟩ := hP
      subst hu'
      refine ⟨isFinite_of_toVal_coe toVal_one', rfl, hu, 1, toVal_one', one_pos, ?_⟩
      have : cval one zero = 1 := by
        unfold cval; rw [fval_of_toVal_coe toVal_one', show fval zero = 0 from rfl]; simp
      rw [this, Complex.ofReal_one, div_one, one_mul]
  obtain ⟨hP1, hP2, hu'f, δ, hΔ, hδ, hPv⟩ := hPs
  have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  set G : ℂ := cval P.1 P.2 / (δ : ℂ) with hG
  set x : ℂ := ((fval t / fval s : ℝ) : ℂ) * Complex.I with hxd
  set w : ℂ := cval u v with hw
  have h1x : (1 + x) ≠ 0 := fun h => by have := congrArg Complex.re h; simp [hxd] at this
  -- the value
  have hval : cval a b ^ w = G * (1 + x) ^ w * Complex.exp (cval u' v * ck) := by
    have hζ : cval s t = ((fval s : ℝ) : ℂ) * (1 + x) := by
      have hsc : (fval s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      unfold cval; rw [hxd]; push_cast; field_simp
    rw [mul_right_comm, hPv, Complex.cpow_def_of_ne_zero hab, hlog, hζ, Complex.log_ofReal_mul hs h1x,
      Complex.cpow_def_of_ne_zero h1x, ← Complex.exp_add]
    congr 1
    rw [hck]; push_cast; ring
  set Q : ℂ := G * (1 + x) ^ w with hQ
  -- the bounds
  obtain ⟨Wb, hWb, hwW, b1, b2⟩ := axisBoundsW_spec hu hv hsf htf hs
  have hGn : AtLeast (upAdd P.1.abs P.2.abs) ‖cval P.1 P.2‖ :=
    ((atLeast_abs hP1).add (atLeast_abs hP2)).mono (norm_nonneg _) (norm_cval_le P.1 P.2)
  have hT := (hGn.mul (b2.mul (b1.pow N))).div hΔ hδ
  obtain ⟨cc, hcc, -, hc1⟩ := b1
  have hc2 : cc ≤ 1 / 2 := by
    have := (le_eq_true_iff hcc (toVal_powerOf2 (AzInt.ofInt (-1)))).mp h4
    rw [AzInt.toInt_ofInt] at this
    norm_num at this ⊢
    exact this
  have htail := norm_one_add_cpow_sub_sum_le hWb hwW (hc1.trans hc2) N
  -- the terms
  obtain ⟨m1, m2⟩ := axisMonoW_spec hu hv hsf htf hs (N + 1) (N + 2) le_rfl
  have hGm : MonoFinite [((0 : ℕ), P.1), ((1 : ℕ), P.2)] := fun m hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hP1
    · rw [List.mem_singleton.mp hm]; exact hP2
  have hGv : monoSum [((0 : ℕ), P.1), ((1 : ℕ), P.2)] = cval P.1 P.2 := by
    rw [monoSum_cons, monoSum_cons]
    simp only [monoVal, pow_zero, pow_one, monoSum, List.map_nil, List.sum_nil, add_zero, mul_one]
    rfl
  obtain ⟨m3, m4⟩ := mulMono_spec hGm m1
  have hDv := toVal_exactMul_coe hΔ
    (toVal_exactMul_coe (toVal_ofAzNat (AzNat.factorial (N + 1))) (exactPowBin_spec hsf (N + 1)))
  rw [AzNat.toNat_factorial] at hDv
  have hF0 : (0 : ℝ) < (N + 1).factorial * fval s ^ (N + 1) :=
    mul_pos (by exact_mod_cast (N + 1).factorial_pos) (pow_pos hs _)
  have hD0 : (0 : ℝ) < δ * ((N + 1).factorial * fval s ^ (N + 1)) := mul_pos hδ hF0
  obtain ⟨T, hT1, -, hT2⟩ := hT
  rw [show ∀ X : ℝ, ‖cval P.1 P.2‖ * X / δ = ‖G‖ * X from fun X => by
    rw [hG, norm_div, Complex.norm_real, Real.norm_of_nonneg hδ.le]; ring] at hT2
  set mono := mulMono [((0 : ℕ), P.1), ((1 : ℕ), P.2)] (axisMonoW u v s t (N + 1) (N + 2)) with hmono
  set Tf := upDiv (upMul (upAdd P.1.abs P.2.abs)
    (upMul (axisBoundsW u v s t).2 (upPow (axisBoundsW u v s t).1 N))) Δ with hTf
  have hPw := toVal_powerOf2 (expOf Tf)
  set A := ∑ n ∈ range (N + 2), fallC w n / n.factorial * x ^ n with hA
  -- the data for both parts
  have isFor : ∀ sn' : Bool, SeriesData.IsFor ⟨partMono sn' mono, exactAdd Tf (powerOf2 (expOf Tf)),
      exactMul Δ (exactMul (ofAzNat (AzNat.factorial (N + 1))) (s.exactPowBin (N + 1)))⟩ (partOf sn' Q) := by
    intro sn'
    obtain ⟨m5, m6⟩ := partMono_spec sn' m3
    refine ⟨m5, _, _, toVal_exactAdd (isFinite_of_toVal_coe hT1) (isFinite_of_toVal_coe hPw), hDv, hD0, ?_⟩
    rw [fval_of_toVal_coe hT1, fval_of_toVal_coe hPw]
    refine lt_of_le_of_lt ?_ (lt_add_of_pos_right T (by positivity))
    refine le_trans ?_ hT2
    dsimp only
    rw [m6, m4, hGv, m2]
    have hp : ∀ y : ℂ, partOf sn' (cval P.1 P.2 * (((N + 1).factorial * fval s ^ (N + 1) : ℝ) * y))
        / (δ * ((N + 1).factorial * fval s ^ (N + 1))) = partOf sn' (G * y) := fun y => by
      rw [show cval P.1 P.2 * ((((N + 1).factorial * fval s ^ (N + 1) : ℝ) : ℂ) * y)
        = ((δ * ((N + 1).factorial * fval s ^ (N + 1)) : ℝ) : ℂ) * (G * y) by
          rw [hG]; push_cast; field_simp]
      unfold partOf
      rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      cases sn'
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [mul_div_cancel_left₀ _ hD0.ne']
      · simp only [↓reduceIte]; rw [mul_div_cancel_left₀ _ hD0.ne']
    rw [hp]
    have hsub : partOf sn' Q - partOf sn' (G * A) = partOf sn' (G * ((1 + x) ^ w - A)) := by
      rw [hQ, mul_sub]; cases sn' <;> simp [partOf]
    rw [hsub]
    refine (abs_partOf_le sn' _).trans ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left htail (norm_nonneg _)
  have hz0 : zero.toVal = some ((0 : ℝ) : EReal) := by rw [toVal_zero, EReal.coe_zero]
  by_cases hzero : ((u'.isZero && v.isZero) || (decide (k = 0) && eqIEEE s one)) = true
  · -- the exponent `A` is `0`
    rw [ite_eq_left hzero, Option.some.injEq] at hq
    subst hq
    have hA0 : cval u' v * ck = 0 := by
      rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff] at hzero
      have fz : ∀ {y : AzBigExpFloat}, y.isZero = true → fval y = 0 := fun {y} h => by
        cases y <;> simp [isZero] at h; rfl
      rcases hzero with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · unfold cval; rw [fz h1, fz h2]; simp
      · obtain ⟨vv, e1, e2⟩ := (eqIEEE_iff _ _).mp h2
        rw [toVal_of_isFinite hsf] at e1
        rw [toVal_one'] at e2
        have hs1 : fval s = 1 := by exact_mod_cast (Option.some.inj e1).trans (Option.some.inj e2).symm
        rw [hck, hs1, h1]; simp
    have := (isFor sn).approx_spec (q := (zero, zero)) (y := 0) (δ := 0) ⟨0, 0, hz0, hz0, le_rfl, le_rfl, by simp⟩
    rw [hval, hA0, Complex.exp_zero, mul_one]
    rwa [add_zero] at this
  · rw [ite_eq_right hzero, Option.some.injEq] at hq
    subst hq
    -- the exponent
    have hkv := toVal_ofAzInt (AzInt.ofInt k)
    rw [AzInt.toInt_ofInt] at hkv
    have hLS : ECv (lnAbsRel p s zero) (Real.log (fval s)) := by
      have h := lnAbsRel_eCv p hsf (b := zero) rfl (Or.inl hs.ne')
      have e1 : Real.log ‖(⟨fval s, fval zero⟩ : ℂ)‖ = Real.log (fval s) := by
        have : (⟨fval s, fval zero⟩ : ℂ) = (fval s : ℂ) := by
          apply Complex.ext <;> simp [show fval zero = 0 from rfl]
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
      rwa [e1] at h
    have hHP : ECv (fun w => Encl.half (piBracket w)) (Real.pi / 2) := piBracket_eCv.halfEncl
    have hX := ECv.lin (toVal_of_isFinite hu'f) (toVal_neg_of_coe (toVal_exactMul_coe hkv (toVal_of_isFinite hv)))
      toVal_one' one_pos hLS hHP
    have hY := ECv.lin (toVal_of_isFinite hv) (toVal_exactMul_coe hkv (toVal_of_isFinite hu'f))
      toVal_one' one_pos hLS hHP
    set X := (fval u' * Real.log (fval s) + -(k * fval v) * (Real.pi / 2)) / 1 with hXd
    set Y := (fval v * Real.log (fval s) + k * fval u' * (Real.pi / 2)) / 1 with hYd
    have hS := hX.exp.prod (Real.exp_pos X).le hY.sin
    have hC : ECv (expReM1Encl (linEncl u' (-(exactMul (ofAzInt (AzInt.ofInt k)) v)) one (lnAbsRel p s zero)
        (fun w => Encl.half (piBracket w)), linEncl v (exactMul (ofAzInt (AzInt.ofInt k)) u') one (lnAbsRel p s zero)
        (fun w => Encl.half (piBracket w)))) (Real.exp X * Real.cos Y - 1) := by
      have h := ECv.lin toVal_one' toVal_one' toVal_one' one_pos (hX.exp.prod (Real.exp_pos X).le hY.cosM1) hX.expM1
      unfold expReM1Encl
      convert h using 1
      ring
    have hexp : Complex.exp (cval u' v * ck) = Complex.exp ⟨X, Y⟩ := by
      congr 1
      rw [hck, hXd, hYd]
      apply Complex.ext
      · simp only [cval, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero, sub_zero]
        ring
      · simp only [cval, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero, sub_zero]
        ring
    have e1 := enclMulAny_spec ((isFor sn).encl_spec hW0) (isEncl_of_eCv hC hW) hW0
    have e2 := enclMulAny_spec ((isFor (!sn)).encl_spec hW0) (isEncl_of_eCv hS hW) hW0
    have e3 : IsEncl (if sn then enclMulAny W (SeriesData.encl ⟨partMono (!sn) mono, exactAdd Tf (powerOf2 (expOf Tf)),
          exactMul Δ (exactMul (ofAzNat (AzNat.factorial (N + 1))) (s.exactPowBin (N + 1)))⟩ W) (expImEncl
          (linEncl u' (-(exactMul (ofAzInt (AzInt.ofInt k)) v)) one (lnAbsRel p s zero)
            (fun w => Encl.half (piBracket w)), linEncl v (exactMul (ofAzInt (AzInt.ofInt k)) u') one
            (lnAbsRel p s zero) (fun w => Encl.half (piBracket w))) W)
        else (-(enclMulAny W (SeriesData.encl ⟨partMono (!sn) mono, exactAdd Tf (powerOf2 (expOf Tf)),
          exactMul Δ (exactMul (ofAzNat (AzNat.factorial (N + 1))) (s.exactPowBin (N + 1)))⟩ W) (expImEncl
          (linEncl u' (-(exactMul (ofAzInt (AzInt.ofInt k)) v)) one (lnAbsRel p s zero)
            (fun w => Encl.half (piBracket w)), linEncl v (exactMul (ofAzInt (AzInt.ofInt k)) u') one
            (lnAbsRel p s zero) (fun w => Encl.half (piBracket w))) W)).2,
          -(enclMulAny W (SeriesData.encl ⟨partMono (!sn) mono, exactAdd Tf (powerOf2 (expOf Tf)),
          exactMul Δ (exactMul (ofAzNat (AzNat.factorial (N + 1))) (s.exactPowBin (N + 1)))⟩ W) (expImEncl
          (linEncl u' (-(exactMul (ofAzInt (AzInt.ofInt k)) v)) one (lnAbsRel p s zero)
            (fun w => Encl.half (piBracket w)), linEncl v (exactMul (ofAzInt (AzInt.ofInt k)) u') one
            (lnAbsRel p s zero) (fun w => Encl.half (piBracket w))) W)).1))
        ((if sn then 1 else -1) * (partOf (!sn) Q * (Real.exp X * Real.sin Y))) := by
      cases sn
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul]
        exact isEncl_neg e2
      · simp only [↓reduceIte, one_mul]
        exact e2
    obtain ⟨lo, hi, y1, y2, y3, y4⟩ := enclAddAny_spec e1 e3 hW0
    have := (isFor sn).approx_spec (δ := hi - lo) ⟨lo, hi, y1, y2, y3, y4, le_rfl⟩
    convert this using 1
    rw [hval, hexp]
    unfold partOf
    cases sn
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Complex.mul_re, Complex.exp_re, Complex.exp_im]
      ring
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Complex.mul_im, Complex.exp_re, Complex.exp_im]
      ring

/-- The bracket for the working precision `W`, if the base is close enough to an axis. -/
def axisGenAlt (sn : Bool) (p : ℕ) [NeZero p] (a b u v : AzBigExpFloat) (W : ℕ) : Option (Roundable × Roundable) :=
  let k := axisRot a b
  if k.2.2.isZero || decide (expOf k.2.1 < expOf k.2.2 + AzInt.ofInt 8) then none
  else
    let j := tinyExtra (expOf (axisBoundsW u v k.2.1 k.2.2).1)
    let N := W / j + 7
    if 8 ≤ j ∧ N ≤ 40 then axisGen? sn p a b u v N W else none

theorem axisGenAlt_spec (sn : Bool) (p : ℕ) [NeZero p] {a b u v : AzBigExpFloat} (ha : a.isFinite = true)
    (hb : b.isFinite = true) (hu : u.isFinite = true) (hv : v.isFinite = true) {W : ℕ} (hW : 64 ≤ W)
    {q : Roundable × Roundable} (hq : axisGenAlt sn p a b u v W = some q) :
    IsBracket q (partOf sn (cval a b ^ cval u v)) := by
  unfold axisGenAlt at hq
  dsimp only at hq
  split_ifs at hq
  exact axisGen?_spec sn p ha hb hu hv hW hq

theorem cpowVal_eq_cval (sn : Bool) (a b u v : AzBigExpFloat) :
    cpowVal sn a b u v = partOf sn (cval a b ^ cval u v) := by
  have ec : ∀ x y : AzBigExpFloat, (⟨fval x, fval y⟩ : ℂ) = cval x y := fun x y => by
    unfold cval; apply Complex.ext <;> simp
  unfold cpowVal
  rw [ec, ec]

/-- The first of two brackets that decides the rounding, or the second one. -/
def altFirst (p : ℕ) (mode : RoundingMode) (f g : ℕ → Option (Roundable × Roundable)) (W : ℕ) :
    Option (Roundable × Roundable) :=
  match f W with
  | some q => if (roundingPossible q.1 q.2 p mode).isSome then some q else g W
  | none => g W

theorem altFirst_spec {p : ℕ} {mode : RoundingMode} {f g : ℕ → Option (Roundable × Roundable)} {W : ℕ} {x : ℝ}
    (hf : ∀ q, f W = some q → IsBracket q x) (hg : ∀ q, g W = some q → IsBracket q x) {q : Roundable × Roundable}
    (hq : altFirst p mode f g W = some q) : IsBracket q x := by
  unfold altFirst at hq
  split at hq
  · next r hr =>
    split_ifs at hq
    · rw [Option.some.injEq] at hq; subst hq; exact hf r hr
    · exact hg q hq
  · exact hg q hq

end Azurite.AzBigExpFloat
