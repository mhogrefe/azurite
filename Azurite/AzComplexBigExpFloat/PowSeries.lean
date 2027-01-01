/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.PowNear
public import Azurite.Theory.BinomialTail

@[expose] public section

/-!
# Brackets of `(1 + x) ^ w` from the binomial series with exact terms

For a tiny `x = r + si` the parts of `(1 + x) ^ w`, `w = u + vi`, may differ from a short number by much less than the
largest terms of the series: the real part of `(1 + ei) ^ (2 − ei)` is `1 + e⁴/6 + …`, and its terms of
degree 2 cancel.  So the terms are kept exactly: `(N!/n!) w(w−1)⋯(w−n+1) xⁿ` is a polynomial in `u`, `v`, `r`, `s` with integer
coefficients, and is expanded into monomials, exact floats times powers of `i` (`Mono`).  Their sum is
never formed, only rounded.  The remainder is bounded by `norm_one_add_cpow_sub_sum_le`.

`powSeriesApprox` is only claimed to be a valid bracket (`powSeriesApprox_spec`); the certified loop tries it
where `PowNear.lean` fails.
-/

namespace Azurite.AzBigExpFloat

open AzComplexBigExpFloat Finset

/-- A rounding that is exact returns the value. -/
theorem toVal_of_roundVal_eq {p : ℕ} [NeZero p] {mode : RoundingMode} {r : ℝ}
    (h : (roundVal p mode (some (r : EReal))).2 = .eq) :
    (roundVal p mode (some (r : EReal))).1.toVal = some (r : EReal) := by
  obtain ⟨h1, h2⟩ := roundVal_coe p mode r
  rw [h2, compare_eq_iff_eq] at h
  rw [h1, h]

/-- A bracket of `x`, strict at the lower end. -/
def IsBracket (r : Roundable × Roundable) (x : ℝ) : Prop :=
  ∃ lv hv : ℝ, Rounds r.1 lv ∧ Rounds r.2 hv ∧ lv < x ∧ x ≤ hv

/-! ### Monomials -/

/-- `i^k x`, for an exact float `x`. -/
abbrev Mono : Type := ℕ × AzBigExpFloat

noncomputable def monoVal (m : Mono) : ℂ := (fval m.2 : ℂ) * Complex.I ^ m.1

noncomputable def monoSum (l : List Mono) : ℂ := (l.map monoVal).sum

def MonoFinite (l : List Mono) : Prop := ∀ m ∈ l, m.2.isFinite = true

theorem monoSum_cons (m : Mono) (l : List Mono) : monoSum (m :: l) = monoVal m + monoSum l := by simp [monoSum]

theorem monoSum_append (l m : List Mono) : monoSum (l ++ m) = monoSum l + monoSum m := by simp [monoSum]

theorem MonoFinite.append {l m : List Mono} (hl : MonoFinite l) (hm : MonoFinite m) : MonoFinite (l ++ m) :=
  fun x hx => (List.mem_append.mp hx).elim (hl x) (hm x)

/-- `c · i^k x`, exactly, for all terms. -/
def scaleMono (c : Mono) (l : List Mono) : List Mono := l.map fun x => (c.1 + x.1, exactMul c.2 x.2)

theorem scaleMono_spec {c : Mono} (hc : c.2.isFinite = true) {l : List Mono} (hl : MonoFinite l) :
    MonoFinite (scaleMono c l) ∧ monoSum (scaleMono c l) = monoVal c * monoSum l := by
  induction l with
  | nil => exact ⟨fun x hx => by simp [scaleMono] at hx, by simp [scaleMono, monoSum]⟩
  | cons y l ih =>
    obtain ⟨h1, h2⟩ := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hy := hl y List.mem_cons_self
    have e : scaleMono c (y :: l) = (c.1 + y.1, exactMul c.2 y.2) :: scaleMono c l := rfl
    rw [e]
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact isFinite_exactMul hc hy
      · exact h1 x hx
    · rw [monoSum_cons, h2, monoSum_cons]
      unfold monoVal
      rw [fval_exactMul hc hy, pow_add]; push_cast; ring

/-- The product of two sums of monomials. -/
def mulMono (l m : List Mono) : List Mono :=
  match l with
  | [] => []
  | x :: l => scaleMono x m ++ mulMono l m

theorem mulMono_spec {l m : List Mono} (hl : MonoFinite l) (hm : MonoFinite m) :
    MonoFinite (mulMono l m) ∧ monoSum (mulMono l m) = monoSum l * monoSum m := by
  induction l with
  | nil => exact ⟨fun x hx => by simp [mulMono] at hx, by simp [mulMono, monoSum]⟩
  | cons y l ih =>
    obtain ⟨h1, h2⟩ := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    obtain ⟨h3, h4⟩ := scaleMono_spec (hl y List.mem_cons_self) hm
    exact ⟨h3.append h1, by rw [mulMono, monoSum_append, h2, h4, monoSum_cons]; ring⟩

/-- The monomials of `(a + bi)^k`. -/
def binMono (a b : AzBigExpFloat) (k : ℕ) : List Mono :=
  (List.range (k + 1)).map fun j => (j, exactMul (ofAzNat (AzNat.binomial (AzNat.ofNat k) j))
    (exactMul (a.exactPowBin (k - j)) (b.exactPowBin j)))

theorem complex_list_sum_map_range (f : ℕ → ℂ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ k ∈ range m, f k := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- The value of a float with finite parts. -/
noncomputable def cval (a b : AzBigExpFloat) : ℂ := (fval a : ℂ) + fval b * Complex.I

theorem binMono_spec {a b : AzBigExpFloat} (ha : a.isFinite = true) (hb : b.isFinite = true) (k : ℕ) :
    MonoFinite (binMono a b k) ∧ monoSum (binMono a b k) = cval a b ^ k := by
  have h : ∀ j, (exactMul (ofAzNat (AzNat.binomial (AzNat.ofNat k) j))
      (exactMul (a.exactPowBin (k - j)) (b.exactPowBin j))).toVal
        = some (((k.choose j : ℝ) * (fval a ^ (k - j) * fval b ^ j) : ℝ) : EReal) := fun j => by
    have := toVal_ofAzNat (AzNat.binomial (AzNat.ofNat k) j)
    rw [AzNat.toNat_binomial, AzNat.toNat_ofNat] at this
    exact toVal_exactMul_coe this (toVal_exactMul_coe (exactPowBin_spec ha _) (exactPowBin_spec hb _))
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    exact isFinite_of_toVal_coe (h j)
  · unfold monoSum binMono cval
    rw [List.map_map, complex_list_sum_map_range, add_comm (fval a : ℂ), add_pow]
    refine sum_congr rfl fun j _ => ?_
    simp only [Function.comp, monoVal, fval_of_toVal_coe (h j)]
    rw [mul_pow]; push_cast; ring

/-! ### Falling factorials -/

/-- The coefficients of `p + (X − n) c`, in ascending order. -/
def fallStep (n : AzInt) (p : AzInt) : List AzInt → List AzInt
  | [] => [p]
  | c :: t => (p - n * c) :: fallStep n c t

/-- The coefficients of `X (X − 1) ⋯ (X − n + 1)`, in ascending order. -/
def fallCoeffs : ℕ → List AzInt
  | 0 => [1]
  | n + 1 => fallStep (AzInt.ofInt n) 0 (fallCoeffs n)

/-- The value of a polynomial. -/
noncomputable def polyVal (w : ℂ) : List AzInt → ℂ
  | [] => 0
  | c :: t => (c.toInt : ℂ) + w * polyVal w t

theorem fallStep_spec (w : ℂ) (n : AzInt) (l : List AzInt) : ∀ p : AzInt,
    polyVal w (fallStep n p l) = p.toInt + (w - n.toInt) * polyVal w l := by
  induction l with
  | nil => intro p; simp [fallStep, polyVal]
  | cons c t ih =>
    intro p
    rw [fallStep, polyVal, ih, polyVal, AzInt.toInt_sub, AzInt.toInt_mul]
    push_cast; ring

theorem fallCoeffs_spec (w : ℂ) (n : ℕ) : polyVal w (fallCoeffs n) = fallC w n := by
  induction n with
  | zero => simp [fallCoeffs, polyVal, fallC, AzInt.toInt_one]
  | succ n ih =>
    rw [fallCoeffs, fallStep_spec, ih, fallC_succ, AzInt.toInt_ofInt, AzInt.toInt_zero]
    push_cast; ring

/-- The monomials of `∑ c_j w^(k+j)`. -/
def polyMono (u v : AzBigExpFloat) : List AzInt → ℕ → List Mono
  | [], _ => []
  | c :: t, k => (if c = 0 then [] else scaleMono (0, ofAzInt c) (binMono u v k)) ++ polyMono u v t (k + 1)

theorem polyMono_spec {u v : AzBigExpFloat} (hu : u.isFinite = true) (hv : v.isFinite = true) (l : List AzInt) :
    ∀ k, MonoFinite (polyMono u v l k)
      ∧ monoSum (polyMono u v l k) = cval u v ^ k * polyVal (cval u v) l := by
  induction l with
  | nil => intro k; exact ⟨fun x hx => by simp [polyMono] at hx, by simp [polyMono, monoSum, polyVal]⟩
  | cons c t ih =>
    intro k
    obtain ⟨h1, h2⟩ := ih (k + 1)
    obtain ⟨h3, h4⟩ := binMono_spec hu hv k
    have hc := toVal_ofAzInt c
    obtain ⟨h5, h6⟩ := scaleMono_spec (c := (0, ofAzInt c)) (isFinite_of_toVal_coe hc) h3
    have key : MonoFinite (if c = 0 then [] else scaleMono (0, ofAzInt c) (binMono u v k)) ∧
        monoSum (if c = 0 then [] else scaleMono (0, ofAzInt c) (binMono u v k))
          = (c.toInt : ℂ) * cval u v ^ k := by
      split_ifs with h0
      · exact ⟨fun x hx => by simp at hx, by rw [h0, AzInt.toInt_zero]; simp [monoSum]⟩
      · refine ⟨h5, ?_⟩
        rw [h6, h4]
        simp [monoVal, fval_of_toVal_coe hc]
    refine ⟨key.1.append h1, ?_⟩
    rw [polyMono, monoSum_append, key.2, h2, polyVal, pow_succ]; ring

/-! ### The series -/

/-- The monomials of `M! ∑_{n<m} w(w−1)⋯(w−n+1)/n! xⁿ`, for `m ≤ M + 1`. -/
def seriesMono (u v r s : AzBigExpFloat) (M : ℕ) : ℕ → List Mono
  | 0 => []
  | m + 1 => seriesMono u v r s M m ++
      scaleMono (0, ofAzNat (AzNat.factorialQuotient M m)) (mulMono (polyMono u v (fallCoeffs m) 0) (binMono r s m))

theorem seriesMono_spec {u v r s : AzBigExpFloat} (hu : u.isFinite = true) (hv : v.isFinite = true)
    (hr : r.isFinite = true) (hs : s.isFinite = true) (M m : ℕ) (hm : m ≤ M + 1) :
    MonoFinite (seriesMono u v r s M m) ∧ monoSum (seriesMono u v r s M m)
      = M.factorial * ∑ n ∈ range m, fallC (cval u v) n / n.factorial * cval r s ^ n := by
  induction m with
  | zero => exact ⟨fun x hx => by simp [seriesMono] at hx, by simp [seriesMono, monoSum]⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := polyMono_spec hu hv (fallCoeffs m) 0
    obtain ⟨h5, h6⟩ := binMono_spec hr hs m
    obtain ⟨h7, h8⟩ := mulMono_spec h3 h5
    have hc := toVal_ofAzNat (AzNat.factorialQuotient M m)
    obtain ⟨h9, h10⟩ := scaleMono_spec (c := (0, ofAzNat (AzNat.factorialQuotient M m)))
      (isFinite_of_toVal_coe hc) h7
    refine ⟨h1.append h9, ?_⟩
    have hq : ((AzNat.factorialQuotient M m).toNat : ℂ) = M.factorial / m.factorial := by
      rw [eq_div_iff (by exact_mod_cast m.factorial_ne_zero)]
      rw [AzNat.toNat_factorialQuotient M m (by omega)]
      exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial (show m ≤ M by omega))
    rw [seriesMono, monoSum_append, h2, h10, h8, h4, h6, fallCoeffs_spec, sum_range_succ]
    simp only [monoVal, fval_of_toVal_coe hc, pow_zero, mul_one, one_mul, Complex.ofReal_natCast, hq]
    ring

/-- The terms of a part. -/
def partMono (sn : Bool) (l : List Mono) : List AzBigExpFloat :=
  l.map fun m => if iPowSign sn m.1 = 0 then .zero else if iPowSign sn m.1 < 0 then -m.2 else m.2

theorem partMono_spec (sn : Bool) {l : List Mono} (hl : MonoFinite l) :
    AllFinite (partMono sn l) ∧ realSum (partMono sn l) = partOf sn (monoSum l) := by
  induction l with
  | nil => exact ⟨fun x hx => by simp [partMono] at hx, by cases sn <;> simp [partMono, monoSum, partOf]⟩
  | cons m l ih =>
    obtain ⟨h1, h2⟩ := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hm := toVal_of_isFinite (hl m List.mem_cons_self)
    have ht : (if iPowSign sn m.1 = 0 then .zero else if iPowSign sn m.1 < 0 then -m.2 else m.2
        : AzBigExpFloat).toVal = some (((iPowSign sn m.1 : ℝ) * fval m.2 : ℝ) : EReal) := by
      rcases iPowSign_cases sn m.1 with h | h | h
      · simp [h]
      · simp [h, hm]
      · simp [h, toVal_neg_of_coe hm]
    have e : partMono sn (m :: l) = _ :: partMono sn l := rfl
    rw [e]
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact isFinite_of_toVal_coe ht
      · exact h1 x hx
    · rw [realSum_cons, fval_of_toVal_coe ht, h2, monoSum_cons, iPowSign_eq]
      unfold partOf monoVal
      cases sn
      · simp only [Bool.false_eq_true, ↓reduceIte, Complex.add_re, Complex.re_ofReal_mul]; ring
      · simp only [↓reduceIte, Complex.add_im, Complex.im_ofReal_mul]; ring

/-! ### The remainder -/

/-- `x` is a float that is at least the number `t ≥ 0`. -/
def AtLeast (x : AzBigExpFloat) (t : ℝ) : Prop := ∃ v : ℝ, x.toVal = some (v : EReal) ∧ 0 ≤ t ∧ t ≤ v

def upAdd (x y : AzBigExpFloat) : AzBigExpFloat := (addPrecRound x y 64 .Ceiling).1
def upMul (x y : AzBigExpFloat) : AzBigExpFloat := (mulPrecRound x y 64 .Ceiling).1
def upPow (x : AzBigExpFloat) : ℕ → AzBigExpFloat
  | 0 => one
  | n + 1 => upMul (upPow x n) x

theorem AtLeast.mono {x : AzBigExpFloat} {s t : ℝ} (h : AtLeast x t) (hs : 0 ≤ s) (hst : s ≤ t) : AtLeast x s := by
  obtain ⟨v, hv, -, h1⟩ := h
  exact ⟨v, hv, hs, hst.trans h1⟩

theorem AtLeast.add {x y : AzBigExpFloat} {s t : ℝ} (hx : AtLeast x s) (hy : AtLeast y t) :
    AtLeast (upAdd x y) (s + t) := by
  obtain ⟨a, ha, h1, h2⟩ := hx
  obtain ⟨b, hb, h3, h4⟩ := hy
  obtain ⟨r, hr, hr1, -⟩ := addCeiling_abs ha hb 64
  exact ⟨r, hr, by linarith, by linarith⟩

theorem AtLeast.mul {x y : AzBigExpFloat} {s t : ℝ} (hx : AtLeast x s) (hy : AtLeast y t) :
    AtLeast (upMul x y) (s * t) := by
  obtain ⟨a, ha, h1, h2⟩ := hx
  obtain ⟨b, hb, h3, h4⟩ := hy
  obtain ⟨r, hr, hr1, -⟩ := mulCeiling_abs ha hb 64
  exact ⟨r, hr, mul_nonneg h1 h3, (mul_le_mul h2 h4 h3 (h1.trans h2)).trans hr1⟩

theorem AtLeast.pow {x : AzBigExpFloat} {t : ℝ} (hx : AtLeast x t) (n : ℕ) : AtLeast (upPow x n) (t ^ n) := by
  induction n with
  | zero => exact ⟨1, toVal_one', by simp, by simp⟩
  | succ n ih => rw [pow_succ]; exact ih.mul hx

theorem atLeast_abs {x : AzBigExpFloat} (hx : x.isFinite = true) : AtLeast x.abs |fval x| :=
  ⟨_, toVal_abs_of_isFinite hx, abs_nonneg _, le_rfl⟩

/-- An upper bound for `|u − 1|`. -/
def subOneUp (u : AzBigExpFloat) : AzBigExpFloat :=
  (enclAbs ((subPrecRound u one 64 .Floor).1, (subPrecRound u one 64 .Ceiling).1)).2

theorem subOneUp_spec {u : AzBigExpFloat} (hu : u.isFinite = true) : AtLeast (subOneUp u) |fval u - 1| := by
  obtain ⟨l, hl, hl1, -⟩ := subFloor_abs (toVal_of_isFinite hu) toVal_one' 64
  obtain ⟨h, hh, hh1, -⟩ := subCeiling_abs (toVal_of_isFinite hu) toVal_one' 64
  obtain ⟨a, b, -, hb, -, -, h2, -⟩ := enclAbs_spec (a := ((subPrecRound u one 64 .Floor).1,
    (subPrecRound u one 64 .Ceiling).1)) (x := fval u - 1) ⟨l, h, hl, hh, hl1, hh1, le_rfl⟩
  exact ⟨b, hb, abs_nonneg _, h2⟩

/-- The bounds `W ≥ max(1, |w|)` times `|x|`, and `|w| |w − 1| |x|²`. -/
def seriesBounds (u v r s : AzBigExpFloat) : AzBigExpFloat × AzBigExpFloat :=
  let ω := upAdd u.abs v.abs
  let ρ := upAdd r.abs s.abs
  (upMul (maxOf one ω) ρ, upMul (upMul ω (upAdd (subOneUp u) v.abs)) (upMul ρ ρ))

theorem norm_cval_le (a b : AzBigExpFloat) : ‖cval a b‖ ≤ |fval a| + |fval b| := by
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]

theorem seriesBounds_spec {u v r s : AzBigExpFloat} (hu : u.isFinite = true) (hv : v.isFinite = true)
    (hr : r.isFinite = true) (hs : s.isFinite = true) : ∃ W : ℝ, 1 ≤ W ∧ ‖cval u v‖ ≤ W ∧
      AtLeast (seriesBounds u v r s).1 (W * ‖cval r s‖) ∧
      AtLeast (seriesBounds u v r s).2 (‖cval u v‖ * ‖cval u v - 1‖ * ‖cval r s‖ ^ 2) := by
  obtain ⟨o, ho, ho1, ho2⟩ := (atLeast_abs hu).add (atLeast_abs hv)
  have hω : AtLeast (upAdd u.abs v.abs) ‖cval u v‖ :=
    ⟨o, ho, norm_nonneg _, (norm_cval_le u v).trans ho2⟩
  have hρ : AtLeast (upAdd r.abs s.abs) ‖cval r s‖ :=
    ((atLeast_abs hr).add (atLeast_abs hs)).mono (norm_nonneg _) (norm_cval_le r s)
  have hη : AtLeast (upAdd (subOneUp u) v.abs) ‖cval u v - 1‖ := by
    refine ((subOneUp_spec hu).add (atLeast_abs hv)).mono (norm_nonneg _) ?_
    have e : cval u v - 1 = ((fval u - 1 : ℝ) : ℂ) + fval v * Complex.I := by unfold cval; push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  refine ⟨max 1 o, le_max_left _ _, ((norm_cval_le u v).trans ho2).trans (le_max_right _ _), ?_, ?_⟩
  · exact AtLeast.mul ⟨_, toVal_maxOf toVal_one' ho, zero_le_one.trans (le_max_left _ _), le_rfl⟩ hρ
  · rw [pow_two]
    exact (hω.mul hη).mul (hρ.mul hρ)

/-! ### The bracket -/

/-- Does the bound allow the series? -/
def seriesOk (u v r s : AzBigExpFloat) : Bool := le (seriesBounds u v r s).1 (powerOf2 (AzInt.ofInt (-1)))

/-- The bracket of a part of `(1 + r + si) ^ (u + vi)` from the terms of degree at most `N + 1`. -/
def powSeriesApprox (sn : Bool) (u v r s : AzBigExpFloat) (N : ℕ) : Roundable × Roundable :=
  let b := seriesBounds u v r s
  let D := ofAzNat (AzNat.factorial (N + 1))
  let t := upMul b.2 (upPow b.1 N)
  let T := exactMul (exactAdd t (powerOf2 (expOf t))) D
  let l := partMono sn (seriesMono u v r s (N + 1) (N + 2))
  (fun p mode => sumDivPrecRound (l ++ [-T]) D p mode, fun p mode => sumDivPrecRound (l ++ [T]) D p mode)

theorem abs_partOf_le (sn : Bool) (c : ℂ) : |partOf sn c| ≤ ‖c‖ := by
  cases sn
  · exact Complex.abs_re_le_norm c
  · exact Complex.abs_im_le_norm c

theorem powSeriesApprox_spec (sn : Bool) {u v r s : AzBigExpFloat} (hu : u.isFinite = true)
    (hv : v.isFinite = true) (hr : r.isFinite = true) (hs : s.isFinite = true)
    (hok : seriesOk u v r s = true) (N : ℕ) : ∃ lv hv : ℝ,
      Rounds (powSeriesApprox sn u v r s N).1 lv ∧ Rounds (powSeriesApprox sn u v r s N).2 hv ∧
      lv < partOf sn ((1 + cval r s) ^ cval u v) ∧ partOf sn ((1 + cval r s) ^ cval u v) ≤ hv := by
  obtain ⟨W, hW, hwW, h1, h2⟩ := seriesBounds_spec hu hv hr hs
  have hT := h2.mul (h1.pow N)
  obtain ⟨q, hq, -, hq1⟩ := h1
  have hq2 : q ≤ 1 / 2 := by
    have := (le_eq_true_iff hq (toVal_powerOf2 (AzInt.ofInt (-1)))).mp hok
    rw [AzInt.toInt_ofInt] at this
    norm_num at this ⊢
    exact this
  have htail := norm_one_add_cpow_sub_sum_le hW hwW (hq1.trans hq2) N
  obtain ⟨t', ht', -, ht1'⟩ := hT
  obtain ⟨t, ht, ht1⟩ : ∃ t : ℝ, (exactAdd (upMul (seriesBounds u v r s).2 (upPow (seriesBounds u v r s).1 N))
      (powerOf2 (expOf (upMul (seriesBounds u v r s).2 (upPow (seriesBounds u v r s).1 N))))).toVal
        = some (t : EReal) ∧ ‖cval u v‖ * ‖cval u v - 1‖ * ‖cval r s‖ ^ 2 * (W * ‖cval r s‖) ^ N < t := by
    have hP := toVal_powerOf2 (expOf (upMul (seriesBounds u v r s).2 (upPow (seriesBounds u v r s).1 N)))
    refine ⟨_, toVal_exactAdd (isFinite_of_toVal_coe ht') (isFinite_of_toVal_coe hP), ?_⟩
    rw [fval_of_toVal_coe ht', fval_of_toVal_coe hP]
    exact ht1'.trans_lt (lt_add_of_pos_right _ (by positivity))
  obtain ⟨m1, m2⟩ := seriesMono_spec hu hv hr hs (N + 1) (N + 2) le_rfl
  obtain ⟨p1, p2⟩ := partMono_spec sn m1
  set A := ∑ n ∈ range (N + 2), fallC (cval u v) n / n.factorial * cval r s ^ n with hA
  set F := (1 + cval r s) ^ cval u v with hF
  have hD := toVal_ofAzNat (AzNat.factorial (N + 1))
  rw [AzNat.toNat_factorial] at hD
  have hD0 : (0 : ℝ) < (N + 1).factorial := by exact_mod_cast (N + 1).factorial_pos
  have hTD := toVal_exactMul_coe ht hD
  have key : ∀ {y : AzBigExpFloat} {c : ℝ}, y.toVal = some ((c * (N + 1).factorial : ℝ) : EReal) →
      Rounds (fun p mode => sumDivPrecRound (partMono sn (seriesMono u v r s (N + 1) (N + 2)) ++ [y])
        (ofAzNat (AzNat.factorial (N + 1))) p mode) (partOf sn A + c) := fun {y c} hy p _ mode => by
    have hf : AllFinite (partMono sn (seriesMono u v r s (N + 1) (N + 2)) ++ [y]) := fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · exact p1 x h
      · rw [List.mem_singleton.mp h]; exact isFinite_of_toVal_coe hy
    have hsum : realSum (partMono sn (seriesMono u v r s (N + 1) (N + 2)) ++ [y])
        = (partOf sn A + c) * (N + 1).factorial := by
      have : realSum (partMono sn (seriesMono u v r s (N + 1) (N + 2)) ++ [y])
          = realSum (partMono sn (seriesMono u v r s (N + 1) (N + 2))) + c * (N + 1).factorial := by
        unfold realSum
        rw [List.map_append, List.sum_append]
        simp [fval_of_toVal_coe hy]
      rw [this, p2, m2]
      have e : ((N + 1).factorial : ℂ) = (((N + 1).factorial : ℝ) : ℂ) := by push_cast; rfl
      rw [e]
      unfold partOf
      cases sn
      · simp only [Bool.false_eq_true, ↓reduceIte, Complex.re_ofReal_mul]; ring
      · simp only [↓reduceIte, Complex.im_ofReal_mul]; ring
    beta_reduce
    rw [sumDivPrecRound_eq _ (isFinite_of_toVal_coe hD) (by rw [fval_of_toVal_coe hD]; exact hD0),
      spec_sum_of_finite hf, fval_of_toVal_coe hD, Option.bind_some, Spec.div_coe_coe _ _ hD0.ne', hsum,
      mul_div_cancel_right₀ _ hD0.ne']
  have hdiff : |partOf sn F - partOf sn A| < t := by
    have : partOf sn F - partOf sn A = partOf sn (F - A) := by cases sn <;> simp [partOf]
    rw [this]
    exact ((abs_partOf_le sn _).trans htail).trans_lt ht1
  obtain ⟨d1, d2⟩ := abs_lt.mp hdiff
  refine ⟨partOf sn A + -t, partOf sn A + t, key ?_, key hTD, by linarith, by linarith⟩
  rw [toVal_neg_of_coe hTD, neg_mul]

end Azurite.AzBigExpFloat
