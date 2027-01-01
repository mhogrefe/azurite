/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.PowReal
public import Azurite.AzComplexBigExpFloat.Equiv.Ln

@[expose] public section

/-!
# `(1 + z)^n` for a finite complex float `z` and an integer `n`

`compoundPart sn a b n` is the real part (the imaginary part for `sn`) of `(1 + a + bi)^n`, correctly rounded
(`compoundPart_eq`).  If the exact `1 + a` is short, it is a part of an integer power (`powIntPart`).  The sum is long if `a` is tiny or
huge, and then it is not formed.  Let `L` be the larger and `l` the smaller one of `1` and `a`, so that `1 + z = L + l + bi`.

The parts of `e^(n ln(1 + z))` are enclosed, from the correctly rounded parts of `ln(1 + z)`.  This cannot decide the rounding if a part
is extremely close to a number with few bits, as `n b` is to the imaginary part for tiny `a` and `b`.  That happens next to a power of a
simpler number `c`, and for `1 + z = c + r`

  `(1 + z)^n = c^n ∑ C(n, j) (r/c)^j`.

The first terms of the sum are exact fractions of sums of floats, however different the exponents are, and the rest is bounded:

* `c = L` (`axisBracket?`).  The imaginary part can be much smaller than the terms that are left out, so for it the bound has the factor
  `b` (`norm_im_tail_le`);
* `c = bi` (`axisBracket?`);
* `c = L + bi` for `|L| = |b|`, where `c² = 2Lbi` (`diagBracket?`);
* `c = L + bi` for `0 < n ≤ p + 64`, where `c^n` can have few bits (`polyBracket?`).

If `c^n` is long for the first three, `|c|^n` is enclosed, and the sum for `c/|c|` is still exact (`scaledBracket`): then a part that is much
smaller than the absolute value has a small relative error.

The first three are tried first, since they are cheap.  If nothing decides at a precision as large as the size of `1 + a`, the exact `1 + a` is used after all.
-/

namespace Azurite.AzBigExpFloat

open AzComplexBigExpFloat Filter Topology Finset

/-! ### The rest of the binomial series -/

theorem fallC_succ' (w : ℂ) (n : ℕ) : fallC w (n + 1) = w * fallC (w - 1) n := by
  unfold fallC
  rw [prod_range_succ', mul_comm]
  congr 1
  · simp
  · refine prod_congr rfl fun j _ => ?_
    push_cast; ring

/-- The binomial series without its first `m` terms. -/
noncomputable def binTail (w : ℂ) (m : ℕ) (x : ℂ) : ℂ := (1 + x) ^ w - ∑ n ∈ range m, fallC w n / n.factorial * x ^ n

theorem hasDerivAt_binTail (w : ℂ) (m : ℕ) {x : ℂ} (hx : ‖x‖ < 1) :
    HasDerivAt (binTail w (m + 1)) (w * binTail (w - 1) m x) x := by
  have hs : 1 + x ∈ Complex.slitPlane := by
    refine Or.inl ?_
    have := (abs_le.mp (Complex.abs_re_le_norm x)).1
    simp only [Complex.add_re, Complex.one_re]; linarith
  have h1 : HasDerivAt (fun y : ℂ => (1 + y) ^ w) (w * (1 + x) ^ (w - 1)) x := by
    simpa using ((hasDerivAt_id x).const_add 1).cpow_const (c := w) hs
  have h2 : HasDerivAt (fun y : ℂ => ∑ n ∈ range (m + 1), fallC w n / n.factorial * y ^ n)
      (∑ n ∈ range (m + 1), fallC w n / n.factorial * (n * x ^ (n - 1))) x :=
    HasDerivAt.fun_sum fun n _ => (hasDerivAt_pow n x).const_mul _
  refine (h1.sub h2).congr_deriv ?_
  unfold binTail
  rw [mul_sub, sum_range_succ', mul_sum]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [fallC_succ', Nat.factorial_succ]
  have h3 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h4 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  push_cast at h4 ⊢
  field_simp

theorem binTail_ofReal_im (n : ℤ) (m : ℕ) (r : ℝ) : (binTail n m r).im = 0 := by
  have hf : ∀ j : ℕ, fallC (n : ℂ) j = ((∏ i ∈ range j, ((n : ℝ) - i) : ℝ) : ℂ) := fun j => by
    unfold fallC; push_cast; rfl
  have : binTail n m r = (((1 + r) ^ n - ∑ j ∈ range m, (∏ i ∈ range j, ((n : ℝ) - i)) / j.factorial * r ^ j : ℝ) : ℂ) := by
    unfold binTail
    simp only [hf, Complex.cpow_intCast]
    push_cast; rfl
  rw [this, Complex.ofReal_im]

/-- **The imaginary part of the rest** has the factor `|Im x|`. -/
theorem norm_im_tail_le (n : ℤ) {x : ℂ} {W : ℝ} (h1 : 1 ≤ W) (hn : ‖(n : ℂ)‖ + 2 ≤ W) (hx : W * ‖x‖ ≤ 1 / 2) (N : ℕ) :
    |(binTail n (N + 3) x).im| ≤ W ^ 3 * ‖x‖ ^ 2 * (W * ‖x‖) ^ N * |x.im| := by
  set R := ‖x‖ with hR
  have hR0 : 0 ≤ R := norm_nonneg x
  have hn0 := norm_nonneg (n : ℂ)
  have hn1 : ‖(n : ℂ) - 1‖ ≤ W := by
    refine (norm_sub_le _ _).trans ?_; rw [norm_one]; linarith
  have hn2 : ‖(n : ℂ) - 1 - 1‖ ≤ W := by
    refine (norm_sub_le _ _).trans ?_
    have := norm_sub_le (n : ℂ) 1
    rw [norm_one] at this ⊢; linarith
  have key : ‖binTail n (N + 3) x - binTail n (N + 3) (x.re : ℂ)‖
      ≤ W ^ 3 * R ^ 2 * (W * R) ^ N * ‖x - (x.re : ℂ)‖ := by
    refine (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ)
      (f' := fun y => n * binTail (n - 1) (N + 2) y) (fun y hy => ?_) (fun y hy => ?_) ?_ ?_
    · rw [mem_closedBall_zero_iff] at hy
      exact (hasDerivAt_binTail n (N + 2) (by nlinarith)).hasDerivWithinAt
    · rw [mem_closedBall_zero_iff] at hy
      have hy0 := norm_nonneg y
      have hWy : W * ‖y‖ ≤ W * R := mul_le_mul_of_nonneg_left hy (by linarith)
      have h := norm_one_add_cpow_sub_sum_le h1 hn1 (hWy.trans hx) N
      rw [norm_mul]
      calc ‖(n : ℂ)‖ * ‖binTail (n - 1) (N + 2) y‖
          ≤ W * (W * W * R ^ 2 * (W * R) ^ N) := by
            refine mul_le_mul (by linarith) (h.trans ?_) (norm_nonneg _) (by linarith)
            gcongr
        _ = _ := by ring
    · rw [mem_closedBall_zero_iff, Complex.norm_real]; exact Complex.abs_re_le_norm x
    · rw [mem_closedBall_zero_iff]
  have h2 : x - (x.re : ℂ) = (x.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
  rw [h2, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at key
  refine le_trans ?_ key
  have h3 := Complex.abs_im_le_norm (binTail n (N + 3) x - binTail n (N + 3) (x.re : ℂ))
  rwa [Complex.sub_im, binTail_ofReal_im, sub_zero] at h3

/-- The rest itself. -/
theorem norm_tail_le (n : ℤ) {x : ℂ} {W : ℝ} (h1 : 1 ≤ W) (hn : ‖(n : ℂ)‖ + 2 ≤ W) (hx : W * ‖x‖ ≤ 1 / 2) (N : ℕ) :
    ‖binTail n (N + 2) x‖ ≤ W ^ 2 * ‖x‖ ^ 2 * (W * ‖x‖) ^ N := by
  have hn0 := norm_nonneg (n : ℂ)
  have hn1 : ‖(n : ℂ) - 1‖ ≤ W := by
    refine (norm_sub_le _ _).trans ?_; rw [norm_one]; linarith
  refine (norm_one_add_cpow_sub_sum_le h1 (by linarith) hx N).trans ?_
  have : ‖(n : ℂ)‖ * ‖(n : ℂ) - 1‖ ≤ W ^ 2 := by
    rw [pow_two]; exact mul_le_mul (by linarith) hn1 (norm_nonneg _) (by linarith)
  gcongr

/-! ### Exact terms -/

/-- `n (n − 1) ⋯ (n − j + 1)`. -/
def fallInt (n : AzInt) : ℕ → AzInt
  | 0 => 1
  | j + 1 => fallInt n j * (n - AzInt.ofInt j)

theorem fallInt_spec (n : AzInt) (j : ℕ) : ((fallInt n j).toInt : ℂ) = fallC (n.toInt : ℂ) j := by
  induction j with
  | zero => simp [fallInt, fallC, AzInt.toInt_one]
  | succ j ih =>
    rw [fallInt, fallC_succ, AzInt.toInt_mul, AzInt.toInt_sub, AzInt.toInt_ofInt]
    push_cast; rw [ih]

/-- The monomials of `(m₁ + m₂)^j`. -/
def twoMono (m₁ m₂ : Mono) (j : ℕ) : List Mono :=
  (List.range (j + 1)).map fun k => (m₁.1 * (j - k) + m₂.1 * k, exactMul (ofAzNat (AzNat.binomial (AzNat.ofNat j) k))
    (exactMul (m₁.2.exactPowBin (j - k)) (m₂.2.exactPowBin k)))

theorem twoMono_spec {m₁ m₂ : Mono} (h1 : m₁.2.isFinite = true) (h2 : m₂.2.isFinite = true) (j : ℕ) :
    MonoFinite (twoMono m₁ m₂ j) ∧ monoSum (twoMono m₁ m₂ j) = (monoVal m₁ + monoVal m₂) ^ j := by
  have h : ∀ k, (exactMul (ofAzNat (AzNat.binomial (AzNat.ofNat j) k))
      (exactMul (m₁.2.exactPowBin (j - k)) (m₂.2.exactPowBin k))).toVal
        = some (((j.choose k : ℝ) * (fval m₁.2 ^ (j - k) * fval m₂.2 ^ k) : ℝ) : EReal) := fun k => by
    have := toVal_ofAzNat (AzNat.binomial (AzNat.ofNat j) k)
    rw [AzNat.toNat_binomial, AzNat.toNat_ofNat] at this
    exact toVal_exactMul_coe this (toVal_exactMul_coe (exactPowBin_spec h1 _) (exactPowBin_spec h2 _))
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
    exact isFinite_of_toVal_coe (h k)
  · unfold monoSum twoMono
    rw [List.map_map, complex_list_sum_map_range, add_comm (monoVal m₁), add_pow]
    refine sum_congr rfl fun k _ => ?_
    simp only [Function.comp, monoVal, fval_of_toVal_coe (h k)]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add]; push_cast; ring

/-- The monomials of `M! X^M ∑_{j<m} n(n−1)⋯(n−j+1)/j! ((m₁ + m₂)/X)^j`, for `m ≤ M + 1`. -/
def ratioMono (n : AzInt) (m₁ m₂ : Mono) (X : AzBigExpFloat) (M : ℕ) : ℕ → List Mono
  | 0 => []
  | m + 1 => ratioMono n m₁ m₂ X M m ++
      scaleMono (0, exactMul (ofAzNat (AzNat.factorialQuotient M m)) (exactMul (X.exactPowBin (M - m)) (ofAzInt (fallInt n m))))
        (twoMono m₁ m₂ m)

theorem ratioMono_spec (n : AzInt) {m₁ m₂ : Mono} (h1 : m₁.2.isFinite = true) (h2 : m₂.2.isFinite = true)
    {X : AzBigExpFloat} (hX : X.isFinite = true) (hX0 : 0 < fval X) (M m : ℕ) (hm : m ≤ M + 1) :
    MonoFinite (ratioMono n m₁ m₂ X M m) ∧ monoSum (ratioMono n m₁ m₂ X M m)
      = ((M.factorial * fval X ^ M : ℝ) : ℂ) * ∑ j ∈ range m, fallC (n.toInt : ℂ) j / j.factorial
          * ((monoVal m₁ + monoVal m₂) / (fval X : ℂ)) ^ j := by
  induction m with
  | zero => exact ⟨fun x hx => by simp [ratioMono] at hx, by simp [ratioMono, monoSum]⟩
  | succ m ih =>
    obtain ⟨i1, i2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := twoMono_spec h1 h2 m
    have hc := toVal_exactMul_coe (toVal_ofAzNat (AzNat.factorialQuotient M m))
      (toVal_exactMul_coe (exactPowBin_spec hX (M - m)) (toVal_ofAzInt (fallInt n m)))
    obtain ⟨h9, h10⟩ := scaleMono_spec (c := (0, exactMul (ofAzNat (AzNat.factorialQuotient M m))
      (exactMul (X.exactPowBin (M - m)) (ofAzInt (fallInt n m))))) (isFinite_of_toVal_coe hc) h3
    refine ⟨i1.append h9, ?_⟩
    have hq : ((AzNat.factorialQuotient M m).toNat : ℂ) = M.factorial / m.factorial := by
      rw [eq_div_iff (by exact_mod_cast m.factorial_ne_zero), AzNat.toNat_factorialQuotient M m (by omega)]
      exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial (show m ≤ M by omega))
    have hXM : (fval X : ℂ) ^ M = (fval X : ℂ) ^ (M - m) * (fval X : ℂ) ^ m := by
      rw [← pow_add]; congr 1; omega
    have hXc : (fval X : ℂ) ≠ 0 := by exact_mod_cast hX0.ne'
    rw [ratioMono, monoSum_append, i2, h10, h4, sum_range_succ, ← fallInt_spec]
    simp only [monoVal, fval_of_toVal_coe hc, pow_zero, mul_one]
    push_cast
    rw [hq, hXM, div_pow]
    field_simp

/-- The sum of the absolute values, rounded up. -/
def absUp : List Mono → AzBigExpFloat
  | [] => zero
  | m :: l => upAdd m.2.abs (absUp l)

theorem norm_monoVal {m : Mono} : ‖monoVal m‖ = |fval m.2| := by
  unfold monoVal
  rw [norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem absUp_spec {l : List Mono} (hl : MonoFinite l) : AtLeast (absUp l) ‖monoSum l‖ := by
  induction l with
  | nil => exact ⟨0, by rw [EReal.coe_zero]; exact toVal_zero, by simp [monoSum], by simp [monoSum]⟩
  | cons m l ih =>
    rw [monoSum_cons]
    refine ((atLeast_abs (hl m List.mem_cons_self)).add (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))).mono
      (norm_nonneg _) ?_
    exact (norm_add_le _ _).trans_eq (by rw [norm_monoVal])

/-! ### Brackets -/

/-- The bracket of a number that is within `t` of `(∑ l) / D`. -/
def withinBracket (l : List AzBigExpFloat) (t D : AzBigExpFloat) : Roundable × Roundable :=
  SeriesData.approx ⟨l, exactAdd t (powerOf2 (expOf t)), D⟩ (zero, zero)

theorem withinBracket_spec {l : List AzBigExpFloat} (hl : AllFinite l) {t D : AzBigExpFloat} {V d : ℝ}
    (hD : D.toVal = some (d : EReal)) (hd : 0 < d) (ht : AtLeast t |V - realSum l / d|) :
    IsBracket (withinBracket l t D) V := by
  obtain ⟨u, hu, -, hu1⟩ := ht
  have hP := toVal_powerOf2 (expOf t)
  have hz0 : zero.toVal = some ((0 : ℝ) : EReal) := by rw [toVal_zero, EReal.coe_zero]
  have h : SeriesData.IsFor ⟨l, exactAdd t (powerOf2 (expOf t)), D⟩ V := by
    refine ⟨hl, _, _, toVal_exactAdd (isFinite_of_toVal_coe hu) (isFinite_of_toVal_coe hP), hD, hd, ?_⟩
    rw [fval_of_toVal_coe hu, fval_of_toVal_coe hP]
    exact hu1.trans_lt (lt_add_of_pos_right _ (by positivity))
  have := h.approx_spec (q := (zero, zero)) (y := 0) (δ := 0) ⟨0, 0, hz0, hz0, le_rfl, le_rfl, by simp⟩
  rwa [add_zero] at this

/-- The bracket of a part of `(C/Δ) (1 + (m₁ + m₂)/X)^n` from the first terms of the binomial series.  For `rel` the bound for the others has
the factor `m₂`. -/
def ratioBracket? (sn rel : Bool) (n : AzInt) (C : List Mono) (Δ : AzBigExpFloat) (m₁ m₂ : Mono) (X : AzBigExpFloat)
    (w : ℕ) : Option (Roundable × Roundable) :=
  let ρ := upDiv (upAdd m₁.2.abs m₂.2.abs) X
  let W := upAdd (ofAzInt n).abs two
  let c := upMul W ρ
  let j := tinyExtra (expOf c)
  let N := w / j + 5
  if le c (powerOf2 (AzInt.ofInt (-1))) && decide (4 ≤ j) && decide (N ≤ 40) then
    let q := upMul (upMul (upPow W 2) (upPow ρ 2)) (upPow c N)
    let f := if rel then upMul (upMul W q) (upDiv m₂.2.abs X) else q
    some (withinBracket (partMono sn (mulMono C (ratioMono n m₁ m₂ X (N + 2) (N + 3))))
      (upDiv (upMul (absUp C) f) Δ) (exactMul Δ (exactMul (ofAzNat (AzNat.factorial (N + 2))) (X.exactPowBin (N + 2)))))
  else none

theorem two_toVal' : two.toVal = some ((2 : ℝ) : EReal) := by
  exact toVal_two

theorem partOf_ofReal_mul (sn : Bool) (r : ℝ) (z : ℂ) : partOf sn ((r : ℂ) * z) = r * partOf sn z := by
  unfold partOf; rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]; cases sn <;> rfl

theorem partOf_sub (sn : Bool) (y z : ℂ) : partOf sn (y - z) = partOf sn y - partOf sn z := by
  cases sn <;> simp [partOf]

theorem ratioBracket?_spec {sn rel : Bool} {n : AzInt} {C : List Mono} {Δ : AzBigExpFloat} {m₁ m₂ : Mono} {X : AzBigExpFloat}
    {w : ℕ} {δ : ℝ} (hC : MonoFinite C) (hΔ : Δ.toVal = some (δ : EReal)) (hδ : 0 < δ) (h1 : m₁.2.isFinite = true)
    (h2 : m₂.2.isFinite = true) (hX : X.isFinite = true) (hX0 : 0 < fval X)
    (hrel : rel = true → sn = true ∧ (monoSum C).im = 0 ∧ (monoVal m₁).im = 0) {q : Roundable × Roundable}
    (hq : ratioBracket? sn rel n C Δ m₁ m₂ X w = some q) :
    IsBracket q (partOf sn (monoSum C / (δ : ℂ) * (1 + (monoVal m₁ + monoVal m₂) / (fval X : ℂ)) ^ n.toInt)) := by
  unfold ratioBracket? at hq
  dsimp only at hq
  generalize w / tinyExtra (expOf (upMul (upAdd (ofAzInt n).abs two) (upDiv (upAdd m₁.2.abs m₂.2.abs) X))) + 5 = N at hq
  split at hq
  swap
  · simp at hq
  rename_i hc
  rw [Option.some.injEq] at hq
  subst hq
  simp only [Bool.and_eq_true] at hc
  set x : ℂ := (monoVal m₁ + monoVal m₂) / (fval X : ℂ) with hx
  have hXv := toVal_of_isFinite hX
  -- the bounds
  have hρ : AtLeast (upDiv (upAdd m₁.2.abs m₂.2.abs) X) ‖x‖ := by
    refine (((atLeast_abs h1).add (atLeast_abs h2)).div hXv hX0).mono (norm_nonneg _) ?_
    rw [hx, norm_div, Complex.norm_real, Real.norm_of_nonneg hX0.le, ← norm_monoVal, ← norm_monoVal]
    exact div_le_div_of_nonneg_right (norm_add_le _ _) hX0.le
  have hnv := toVal_ofAzInt n
  have hW0 := (atLeast_abs (isFinite_of_toVal_coe hnv)).add (y := two) (t := 2) ⟨2, two_toVal', by norm_num, le_rfl⟩
  rw [fval_of_toVal_coe hnv] at hW0
  obtain ⟨W, hWv, -, hW1⟩ := hW0
  have hnn : ‖(n.toInt : ℂ)‖ = |(n.toInt : ℝ)| := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]; push_cast; rfl
  have hWn : ‖(n.toInt : ℂ)‖ + 2 ≤ W := by rw [hnn]; exact hW1
  have hW2 : 1 ≤ W := by linarith [norm_nonneg (n.toInt : ℂ)]
  have hWa : AtLeast (upAdd (ofAzInt n).abs two) W := ⟨W, hWv, by linarith, le_rfl⟩
  have hca := hWa.mul hρ
  have hc2 : W * ‖x‖ ≤ 1 / 2 := by
    obtain ⟨cc, hcc, -, hc1⟩ := hca
    have := (le_eq_true_iff hcc (toVal_powerOf2 (AzInt.ofInt (-1)))).mp hc.1.1
    rw [AzInt.toInt_ofInt] at this
    norm_num at this
    linarith
  have hqa := ((hWa.pow 2).mul (hρ.pow 2)).mul (hca.pow N)
  -- the tail
  have htail : AtLeast (if rel then upMul (upMul (upAdd (ofAzInt n).abs two)
        (upMul (upMul (upPow (upAdd (ofAzInt n).abs two) 2) (upPow (upDiv (upAdd m₁.2.abs m₂.2.abs) X) 2))
          (upPow (upMul (upAdd (ofAzInt n).abs two) (upDiv (upAdd m₁.2.abs m₂.2.abs) X)) N))) (upDiv m₂.2.abs X)
      else upMul (upMul (upPow (upAdd (ofAzInt n).abs two) 2) (upPow (upDiv (upAdd m₁.2.abs m₂.2.abs) X) 2))
          (upPow (upMul (upAdd (ofAzInt n).abs two) (upDiv (upAdd m₁.2.abs m₂.2.abs) X)) N))
      (if rel then |(binTail n.toInt (N + 3) x).im| else ‖binTail n.toInt (N + 3) x‖) := by
    cases hr : rel
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine hqa.mono (norm_nonneg _) ((norm_tail_le n.toInt hW2 hWn hc2 (N + 1)).trans ?_)
      rw [pow_succ]
      have : 0 ≤ (W * ‖x‖) ^ N := by positivity
      have h3 : (W * ‖x‖) ^ N * (W * ‖x‖) ≤ (W * ‖x‖) ^ N := mul_le_of_le_one_right this (by linarith)
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    · simp only [↓reduceIte]
      refine ((hWa.mul hqa).mul ((atLeast_abs h2).div hXv hX0)).mono (abs_nonneg _)
        ((norm_im_tail_le n.toInt hW2 hWn hc2 N).trans ?_)
      have hi : |x.im| ≤ |fval m₂.2| / fval X := by
        rw [hx, Complex.div_ofReal_im, Complex.add_im, (hrel hr).2.2, zero_add, abs_div, abs_of_pos hX0]
        refine div_le_div_of_nonneg_right ?_ hX0.le
        rw [← norm_monoVal]; exact Complex.abs_im_le_norm _
      calc W ^ 3 * ‖x‖ ^ 2 * (W * ‖x‖) ^ N * |x.im| ≤ W ^ 3 * ‖x‖ ^ 2 * (W * ‖x‖) ^ N * (|fval m₂.2| / fval X) := by
            gcongr
        _ = _ := by ring
  -- the terms
  obtain ⟨m1, m2⟩ := ratioMono_spec n h1 h2 hX hX0 (N + 2) (N + 3) le_rfl
  obtain ⟨m3, m4⟩ := mulMono_spec hC m1
  obtain ⟨m5, m6⟩ := partMono_spec sn m3
  have hDv := toVal_exactMul_coe hΔ
    (toVal_exactMul_coe (toVal_ofAzNat (AzNat.factorial (N + 2))) (exactPowBin_spec hX (N + 2)))
  rw [AzNat.toNat_factorial] at hDv
  have hF0 : (0 : ℝ) < (N + 2).factorial * fval X ^ (N + 2) :=
    mul_pos (by exact_mod_cast (N + 2).factorial_pos) (pow_pos hX0 _)
  refine withinBracket_spec m5 hDv (mul_pos hδ hF0) ?_
  refine (((absUp_spec hC).mul htail).div hΔ hδ).mono (abs_nonneg _) ?_
  rw [m6, m4, m2, ← hx]
  set A := ∑ j ∈ range (N + 3), fallC (n.toInt : ℂ) j / j.factorial * x ^ j with hA
  have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have e1 : partOf sn (monoSum C * (((N + 2).factorial * fval X ^ (N + 2) : ℝ) * A))
      / (δ * ((N + 2).factorial * fval X ^ (N + 2))) = partOf sn (monoSum C / (δ : ℂ) * A) := by
    rw [show monoSum C * ((((N + 2).factorial * fval X ^ (N + 2) : ℝ) : ℂ) * A)
      = ((δ * ((N + 2).factorial * fval X ^ (N + 2)) : ℝ) : ℂ) * (monoSum C / (δ : ℂ) * A) by
        push_cast; field_simp, partOf_ofReal_mul, mul_div_cancel_left₀ _ (mul_pos hδ hF0).ne']
  rw [e1, ← partOf_sub, ← mul_sub]
  have e2 : (1 + x) ^ n.toInt - A = binTail n.toInt (N + 3) x := by
    unfold binTail; rw [Complex.cpow_intCast]
  rw [e2]
  cases hr : rel
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine (abs_partOf_le sn _).trans_eq ?_
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hδ.le]; ring
  · simp only [↓reduceIte]
    obtain ⟨r1, r2, -⟩ := hrel hr
    subst r1
    have e3 : monoSum C / (δ : ℂ) = (((monoSum C).re / δ : ℝ) : ℂ) := by
      have : monoSum C = ((monoSum C).re : ℂ) := by apply Complex.ext <;> simp [r2]
      rw [this]; push_cast; simp
    rw [e3, partOf_ofReal_mul, abs_mul, abs_div, abs_of_pos hδ]
    show |(monoSum C).re| / δ * |(binTail n.toInt (N + 3) x).im| ≤ _
    rw [mul_div_right_comm]
    have := Complex.abs_re_le_norm (monoSum C)
    gcongr

/-! ### The centres -/

/-- The exact power `c^n` as a sum of monomials and a divisor, for `c = i^k y`. -/
def monoPow (c : Mono) (n : AzInt) : List Mono × AzBigExpFloat :=
  let m := n.abs.toNat
  if n.sign then ([(c.1 * m % 4, c.2.exactPowBin m)], one)
  else ([(3 * c.1 * m % 4, c.2.exactPowBin m)], (exactMul c.2 c.2).exactPowBin m)

theorem I_pow_three_mul (k : ℕ) : Complex.I ^ (3 * k) = (Complex.I ^ k)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_add, show 3 * k + k = 4 * k by ring, pow_mul,
    Complex.I_pow_four, one_pow]

theorem monoSum_singleton (m : Mono) : monoSum [m] = monoVal m := by simp [monoSum]

theorem monoPow_spec {c : Mono} (hc : c.2.isFinite = true) (h0 : fval c.2 ≠ 0) (n : AzInt) :
    MonoFinite (monoPow c n).1 ∧ ∃ δ : ℝ, (monoPow c n).2.toVal = some (δ : EReal) ∧ 0 < δ ∧
      monoSum (monoPow c n).1 / (δ : ℂ) = monoVal c ^ n.toInt := by
  have hp := exactPowBin_spec hc n.abs.toNat
  have hn : n.toInt = if n.sign then (n.abs.toNat : ℤ) else -(n.abs.toNat : ℤ) := rfl
  unfold monoPow
  dsimp only
  split_ifs with hs
  · refine ⟨fun x hx => by rw [List.mem_singleton.mp hx]; exact isFinite_of_toVal_coe hp, 1, toVal_one', one_pos, ?_⟩
    rw [monoSum_singleton, hn, ite_eq_left hs, zpow_natCast, Complex.ofReal_one, div_one]
    unfold monoVal
    dsimp only
    rw [← Complex.I_pow_eq_pow_mod, fval_of_toVal_coe hp, mul_pow, pow_mul]
    push_cast; rfl
  · have hq := exactPowBin_spec (isFinite_exactMul hc hc) n.abs.toNat
    rw [fval_exactMul hc hc] at hq
    refine ⟨fun x hx => by rw [List.mem_singleton.mp hx]; exact isFinite_of_toVal_coe hp, _, hq,
      pow_pos (mul_self_pos.mpr h0) _, ?_⟩
    rw [monoSum_singleton, hn, ite_eq_right hs, zpow_neg, zpow_natCast]
    unfold monoVal
    dsimp only
    rw [← Complex.I_pow_eq_pow_mod, fval_of_toVal_coe hp, mul_assoc 3, I_pow_three_mul, mul_pow, pow_mul]
    have h0c : (fval c.2 : ℂ) ≠ 0 := by exact_mod_cast h0
    have hI : (Complex.I ^ c.1) ^ n.abs.toNat ≠ 0 := pow_ne_zero _ (pow_ne_zero _ Complex.I_ne_zero)
    push_cast
    rw [mul_pow]
    field_simp

/-- Is the exact power `y^n` cheap? -/
def powCheap (p : ℕ) (a b y : AzBigExpFloat) (n : AzInt) : Bool :=
  decide (n.abs.toNat * ((oddForm y).2.1.size - 1) ≤ 8 * (p + 64 + a.precision?.getD 1 + b.precision?.getD 1 + n.abs.size))

/-- The bracket of `|y|^n v` from one of `v`.  The relative width stays small. -/
def scaledBracket (y : AzBigExpFloat) (n : AzInt) (w : ℕ) (q : Roundable × Roundable) : Roundable × Roundable :=
  let Y : Encl := ((powPrecRound y.abs (ofAzInt n) w .Floor).1, (powPrecRound y.abs (ofAzInt n) w .Ceiling).1)
  let P := enclMulAny w Y ((q.1 w .Floor).1, (q.2 w .Ceiling).1)
  listApprox [] (fun _ => P) w

theorem scaledBracket_spec {y : AzBigExpFloat} (hy : y.isFinite = true) (h0 : fval y ≠ 0) (n : AzInt) {w : ℕ} (hw : 64 ≤ w)
    {q : Roundable × Roundable} {v : ℝ} (hq : IsBracket q v) : IsBracket (scaledBracket y n w q) (|fval y| ^ n.toInt * v) := by
  have hw0 : w ≠ 0 := by omega
  have : NeZero w := ⟨hw0⟩
  obtain ⟨lv, hv, h1, h2, h3, h4⟩ := hq
  obtain ⟨l, hl, hl1, -⟩ := roundVal_floor_abs w lv
  obtain ⟨h, hh, hh1, -⟩ := roundVal_ceiling_abs w hv
  have hya := toVal_abs_of_isFinite hy
  have hyf := isFinite_of_toVal_coe hya
  have hy0 : fval y.abs ≠ 0 := by rw [fval_of_toVal_coe hya]; exact abs_ne_zero.mpr h0
  obtain ⟨l', hl', hl1', -⟩ := roundVal_floor_abs w (fval y.abs ^ n.toInt)
  obtain ⟨h', hh', hh1', -⟩ := roundVal_ceiling_abs w (fval y.abs ^ n.toInt)
  rw [← pow_float_int hyf hy0] at hl' hh'
  rw [← h1 w .Floor] at hl
  rw [← h2 w .Ceiling] at hh
  rw [← fval_of_toVal_coe hya]
  obtain ⟨lo, hi, e1, e2, e3, e4⟩ := enclMulAny_spec (a := ((powPrecRound y.abs (ofAzInt n) w .Floor).1,
    (powPrecRound y.abs (ofAzInt n) w .Ceiling).1)) (b := ((q.1 w .Floor).1, (q.2 w .Ceiling).1))
    ⟨l', h', hl', hh', hl1', hh1'⟩ ⟨l, h, hl, hh, (hl1.trans h3.le : l ≤ v), h4.trans hh1⟩ hw0
  obtain ⟨a1, a2, r1, r2, b1, b2, -⟩ := listApprox_spec (l := []) (fun x hx => by simp at hx)
    (A := fun _ => enclMulAny w ((powPrecRound y.abs (ofAzInt n) w .Floor).1, (powPrecRound y.abs (ofAzInt n) w .Ceiling).1)
      ((q.1 w .Floor).1, (q.2 w .Ceiling).1)) (δ := hi - lo) ⟨lo, hi, e1, e2, e3, e4, le_rfl⟩ hw
  rw [show realSum [] = 0 from realSum_nil, zero_add] at b1 b2
  exact ⟨a1, a2, r1, r2, b1, b2⟩

/-- `±1`, with the sign of `y`. -/
def unitSign (y : AzBigExpFloat) : AzBigExpFloat := if y.isNegative then -one else one

theorem unitSign_spec {y : AzBigExpFloat} (hy : y.isFinite = true) : (unitSign y).isFinite = true ∧ |fval (unitSign y)| = 1 ∧
    fval y = |fval y| * fval (unitSign y) := by
  have hs := toVal_sign_of_isNegative (toVal_of_isFinite hy)
  have h1 := toVal_one'
  have hn := toVal_neg_of_coe h1
  unfold unitSign
  split_ifs with h
  · rw [fval_of_toVal_coe hn, abs_of_neg (hs.1 h)]
    exact ⟨isFinite_of_toVal_coe hn, by norm_num, by ring⟩
  · rw [fval_of_toVal_coe h1, abs_of_nonneg (hs.2 (by simpa using h))]
    exact ⟨isFinite_of_toVal_coe h1, by norm_num, by ring⟩

/-- The bracket of a part of `(c + r₁ + r₂)^n` next to a real or imaginary number `c`.  If the exact `c^n` is long, the absolute value of
`c^n` is enclosed. -/
def axisBracket? (sn : Bool) (p : ℕ) (a b : AzBigExpFloat) (c r₁ r₂ : Mono) (n : AzInt) (w : ℕ) :
    Option (Roundable × Roundable) :=
  if c.2.isZero then none
  else
    let t (r : Mono) : Mono := (3 * c.1 + r.1, exactMul c.2 r.2)
    let B (c' : Mono) := ratioBracket? sn (sn && decide (c.1 = 0) && decide (r₁.1 = 0)) n (monoPow c' n).1 (monoPow c' n).2
      (t r₁) (t r₂) (exactMul c.2 c.2) w
    if powCheap p a b c.2 n then B c else (B (c.1, unitSign c.2)).map (scaledBracket c.2 n w)

theorem fval_eq_zero_of_isZero {x : AzBigExpFloat} (h : x.isZero = true) : fval x = 0 := by
  cases x <;> simp [isZero] at h; rfl

theorem fval_ne_zero_of_not_isZero {x : AzBigExpFloat} (hx : x.isFinite = true) (h : ¬ x.isZero = true) : fval x ≠ 0 := by
  refine fval_normal_ne_zero ((isNormal_iff_isFinite_ne_zero x).mpr ⟨hx, fun h' => h (by rw [h']; rfl)⟩)

theorem axisBracket?_spec {sn : Bool} {p : ℕ} {a b : AzBigExpFloat} {c r₁ r₂ : Mono} (hc : c.2.isFinite = true)
    (h1 : r₁.2.isFinite = true) (h2 : r₂.2.isFinite = true) {n : AzInt} {w : ℕ} (hw : 64 ≤ w) {q : Roundable × Roundable}
    (hq : axisBracket? sn p a b c r₁ r₂ n w = some q) :
    IsBracket q (partOf sn ((monoVal c + monoVal r₁ + monoVal r₂) ^ n.toInt)) := by
  unfold axisBracket? at hq
  dsimp only at hq
  by_cases hz : c.2.isZero = true
  · rw [ite_eq_left hz] at hq; exact absurd hq (by simp)
  rw [ite_eq_right hz] at hq
  have h0 := fval_ne_zero_of_not_isZero hc hz
  have hX : 0 < fval (exactMul c.2 c.2) := by rw [fval_exactMul hc hc]; exact mul_self_pos.mpr h0
  have ht : ∀ {r : Mono}, r.2.isFinite = true →
      monoVal (3 * c.1 + r.1, exactMul c.2 r.2) / (fval (exactMul c.2 c.2) : ℂ) = monoVal r / monoVal c := fun {r} hr => by
    unfold monoVal
    dsimp only
    rw [fval_exactMul hc hr, fval_exactMul hc hc, pow_add, I_pow_three_mul]
    have h0c : (fval c.2 : ℂ) ≠ 0 := by exact_mod_cast h0
    have hI : Complex.I ^ c.1 ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    push_cast
    field_simp
  have hcv : monoVal c ≠ 0 := by
    unfold monoVal
    exact mul_ne_zero (by exact_mod_cast h0) (pow_ne_zero _ Complex.I_ne_zero)
  -- the bracket with the power of a number `c'` on the same axis
  have key : ∀ c' : Mono, c'.1 = c.1 → c'.2.isFinite = true → fval c'.2 ≠ 0 → ∀ q,
      ratioBracket? sn (sn && decide (c.1 = 0) && decide (r₁.1 = 0)) n (monoPow c' n).1 (monoPow c' n).2
        (3 * c.1 + r₁.1, exactMul c.2 r₁.2) (3 * c.1 + r₂.1, exactMul c.2 r₂.2) (exactMul c.2 c.2) w = some q →
      IsBracket q (partOf sn (monoVal c' ^ n.toInt * (1 + (monoVal r₁ + monoVal r₂) / monoVal c) ^ n.toInt)) := by
    intro c' e1 e2 e3 q hq
    obtain ⟨p1, δ, p2, p3, p4⟩ := monoPow_spec e2 e3 n
    have := ratioBracket?_spec p1 p2 p3 (isFinite_exactMul hc h1) (isFinite_exactMul hc h2) (isFinite_exactMul hc hc) hX
      (fun hr => ?_) hq
    · rwa [add_div, ht h1, ht h2, p4, ← add_div] at this
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      refine ⟨hr.1.1, ?_, ?_⟩
      · unfold monoPow
        dsimp only
        split_ifs <;> simp [monoSum_singleton, monoVal, e1, hr.1.2]
      · simp [monoVal, hr.1.2, hr.2]
  have hv : monoVal c ^ n.toInt * (1 + (monoVal r₁ + monoVal r₂) / monoVal c) ^ n.toInt
      = (monoVal c + monoVal r₁ + monoVal r₂) ^ n.toInt := by
    rw [← mul_zpow]; congr 1; field_simp; ring
  split_ifs at hq with hch
  · have := key c rfl hc h0 q hq
    rwa [hv] at this
  · obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp hq
    obtain ⟨u1, u2, u3⟩ := unitSign_spec hc
    have := scaledBracket_spec hc h0 n hw (key (c.1, unitSign c.2) rfl u1 (fun h => by rw [h] at u2; norm_num at u2) q' hq')
    convert this using 1
    have e : monoVal c = ((|fval c.2| : ℝ) : ℂ) * monoVal (c.1, unitSign c.2) := by
      unfold monoVal
      dsimp only
      rw [← mul_assoc, ← Complex.ofReal_mul, ← u3]
    rw [← partOf_ofReal_mul, ← hv]
    conv_lhs => rw [e]
    rw [mul_zpow, mul_assoc]
    push_cast
    rw [← e]

/-- The exact power `(L + bi)^n` for `|L| = |b|`, as a sum of monomials and a divisor. -/
def diagPow (L b : AzBigExpFloat) (n : AzInt) : List Mono × AzBigExpFloat :=
  let m := n.abs.toNat
  let s := (exactMul two (exactMul L b)).exactPowBin (m / 2)
  let k := if n.sign then 1 else 3
  (if m % 2 = 0 then [(k * (m / 2) % 4, s)]
    else scaleMono (k * (m / 2) % 4, s) [(0, L), (k, b)],
    if n.sign then one else (exactAdd (exactMul L L) (exactMul b b)).exactPowBin m)

theorem diag_pow {x y : ℂ} (h : x ^ 2 = y ^ 2) (m : ℕ) :
    (x + y * Complex.I) ^ m = (2 * (x * y)) ^ (m / 2) * Complex.I ^ (m / 2) * (x + y * Complex.I) ^ (m % 2) := by
  have h2 : (x + y * Complex.I) ^ 2 = 2 * (x * y) * Complex.I := by
    linear_combination h + y ^ 2 * Complex.I_sq
  conv_lhs => rw [← Nat.div_add_mod m 2, pow_add, pow_mul, h2, mul_pow]

theorem diagPow_spec {L b : AzBigExpFloat} (hL : L.isFinite = true) (hb : b.isFinite = true) (h0 : fval L ≠ 0)
    (h : |fval L| = |fval b|) (n : AzInt) :
    MonoFinite (diagPow L b n).1 ∧ ∃ δ : ℝ, (diagPow L b n).2.toVal = some (δ : EReal) ∧ 0 < δ ∧
      monoSum (diagPow L b n).1 / (δ : ℂ) = cval L b ^ n.toInt := by
  have hsq : ((fval L : ℝ) : ℂ) ^ 2 = ((fval b : ℝ) : ℂ) ^ 2 := by
    have := congrArg (· ^ 2) h
    simp only [sq_abs] at this
    exact_mod_cast this
  have hm : (exactMul two (exactMul L b)).toVal = some ((2 * (fval L * fval b) : ℝ) : EReal) :=
    toVal_exactMul_coe two_toVal' (toVal_exactMul_coe (toVal_of_isFinite hL) (toVal_of_isFinite hb))
  have hs := exactPowBin_spec (isFinite_of_toVal_coe hm) (n.abs.toNat / 2)
  rw [fval_of_toVal_coe hm] at hs
  -- the power of `L ± bi`
  have key : ∀ k : ℕ, (k = 1 ∨ k = 3) →
      MonoFinite (if n.abs.toNat % 2 = 0 then
        [(k * (n.abs.toNat / 2) % 4, (exactMul two (exactMul L b)).exactPowBin (n.abs.toNat / 2))]
        else scaleMono (k * (n.abs.toNat / 2) % 4, (exactMul two (exactMul L b)).exactPowBin (n.abs.toNat / 2))
          [(0, L), (k, b)]) ∧
      monoSum (if n.abs.toNat % 2 = 0 then
        [(k * (n.abs.toNat / 2) % 4, (exactMul two (exactMul L b)).exactPowBin (n.abs.toNat / 2))]
        else scaleMono (k * (n.abs.toNat / 2) % 4, (exactMul two (exactMul L b)).exactPowBin (n.abs.toNat / 2))
          [(0, L), (k, b)]) = ((fval L : ℂ) + (if k = 1 then (fval b : ℂ) else -fval b) * Complex.I) ^ n.abs.toNat := by
    intro k hk
    generalize n.abs.toNat = m at hs ⊢
    have hv : monoVal (k * (m / 2) % 4, (exactMul two (exactMul L b)).exactPowBin (m / 2))
        = (2 * ((fval L : ℂ) * (if k = 1 then (fval b : ℂ) else -fval b))) ^ (m / 2) * Complex.I ^ (m / 2) := by
      unfold monoVal
      dsimp only
      rw [← Complex.I_pow_eq_pow_mod, fval_of_toVal_coe hs]
      rcases hk with rfl | rfl
      · simp
      · rw [ite_eq_right (by norm_num), pow_mul, Complex.I_pow_three, mul_neg, mul_neg, neg_pow Complex.I,
          neg_pow (2 * ((fval L : ℂ) * fval b))]
        push_cast; ring
    have hl : MonoFinite [((0 : ℕ), L), (k, b)] := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hL
      · rw [List.mem_singleton.mp hx]; exact hb
    have hlv : monoSum [((0 : ℕ), L), (k, b)] = (fval L : ℂ) + (if k = 1 then (fval b : ℂ) else -fval b) * Complex.I := by
      rw [monoSum_cons, monoSum_singleton]
      unfold monoVal
      rcases hk with rfl | rfl <;> simp [Complex.I_pow_three]
    have hd : ((fval L : ℂ)) ^ 2 = (if k = 1 then (fval b : ℂ) else -fval b) ^ 2 := by
      split_ifs
      · exact hsq
      · rw [neg_sq]; exact hsq
    rw [diag_pow hd]
    by_cases h2 : m % 2 = 0
    · rw [ite_eq_left h2]
      refine ⟨fun x hx => by rw [List.mem_singleton.mp hx]; exact isFinite_of_toVal_coe hs, ?_⟩
      rw [monoSum_singleton, hv, h2, pow_zero, mul_one]
    · rw [ite_eq_right h2]
      obtain ⟨s1, s2⟩ := scaleMono_spec (c := (k * (m / 2) % 4, (exactMul two (exactMul L b)).exactPowBin (m / 2)))
        (isFinite_of_toVal_coe hs) hl
      refine ⟨s1, ?_⟩
      rw [s2, hv, hlv, show m % 2 = 1 by omega, pow_one]
  have hn : n.toInt = if n.sign then (n.abs.toNat : ℤ) else -(n.abs.toNat : ℤ) := rfl
  unfold diagPow
  dsimp only
  rw [hn]
  by_cases hsg : n.sign = true
  · simp only [hsg, ↓reduceIte]
    obtain ⟨k1, k2⟩ := key 1 (Or.inl rfl)
    refine ⟨k1, 1, toVal_one', one_pos, ?_⟩
    rw [k2, Complex.ofReal_one, div_one, ite_eq_left rfl, zpow_natCast]
    rfl
  · simp only [hsg, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨k1, k2⟩ := key 3 (Or.inr rfl)
    have hN := toVal_exactAdd (isFinite_exactMul hL hL) (isFinite_exactMul hb hb)
    rw [fval_exactMul hL hL, fval_exactMul hb hb] at hN
    have hNp := exactPowBin_spec (isFinite_of_toVal_coe hN) n.abs.toNat
    rw [fval_of_toVal_coe hN] at hNp
    have hN0 : 0 < fval L * fval L + fval b * fval b := by
      have := mul_self_pos.mpr h0; nlinarith [mul_self_nonneg (fval b)]
    refine ⟨k1, _, hNp, pow_pos hN0 _, ?_⟩
    rw [k2, ite_eq_right (by norm_num), zpow_neg, zpow_natCast, div_eq_iff (by exact_mod_cast (pow_pos hN0 _).ne'),
      ← div_eq_inv_mul, eq_div_iff (pow_ne_zero _ ?_)]
    · unfold cval
      rw [← mul_pow]
      push_cast
      congr 1
      linear_combination (-(fval b : ℂ) ^ 2) * Complex.I_sq
    · exact cval_ne_zero (Or.inl h0)

/-- The bracket of a part of `(L + l + bi)^n` for `|L| = |b|`.  If the exact power of `L` is long, its absolute value is enclosed. -/
def diagBracket? (sn : Bool) (p : ℕ) (a b L l : AzBigExpFloat) (n : AzInt) (w : ℕ) : Option (Roundable × Roundable) :=
  if L.isZero || !eqIEEE L.abs b.abs then none
  else
    let B (x y : AzBigExpFloat) := ratioBracket? sn false n (diagPow x y n).1 (diagPow x y n).2 (0, exactMul L l) (3, exactMul b l)
      (exactAdd (exactMul L L) (exactMul b b)) w
    if powCheap p a b L n then B L b else (B (unitSign L) (unitSign b)).map (scaledBracket L n w)

theorem diagBracket?_spec {sn : Bool} {p : ℕ} {a b L l : AzBigExpFloat} (hL : L.isFinite = true)
    (hb : b.isFinite = true) (hl : l.isFinite = true) {n : AzInt} {w : ℕ} (hw : 64 ≤ w) {q : Roundable × Roundable}
    (hq : diagBracket? sn p a b L l n w = some q) :
    IsBracket q (partOf sn ((cval L b + fval l) ^ n.toInt)) := by
  unfold diagBracket? at hq
  dsimp only at hq
  by_cases hz : (L.isZero || !eqIEEE L.abs b.abs) = true
  · rw [ite_eq_left hz] at hq; exact absurd hq (by simp)
  rw [ite_eq_right hz] at hq
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at hz
  have h0 := fval_ne_zero_of_not_isZero hL (by simpa using hz.1)
  have hab : |fval L| = |fval b| := by
    obtain ⟨x, e1, e2⟩ := (eqIEEE_iff _ _).mp hz.2
    rw [toVal_abs_of_isFinite hL] at e1
    rw [toVal_abs_of_isFinite hb] at e2
    exact_mod_cast (Option.some.inj e1).trans (Option.some.inj e2).symm
  have hN := toVal_exactAdd (isFinite_exactMul hL hL) (isFinite_exactMul hb hb)
  rw [fval_exactMul hL hL, fval_exactMul hb hb] at hN
  have hN0 : 0 < fval L * fval L + fval b * fval b := by
    have := mul_self_pos.mpr h0; nlinarith [mul_self_nonneg (fval b)]
  have hcv : cval L b ≠ 0 := cval_ne_zero (Or.inl h0)
  have hx : (monoVal (0, exactMul L l) + monoVal (3, exactMul b l)) / (fval (exactAdd (exactMul L L) (exactMul b b)) : ℂ)
      = (fval l : ℂ) / cval L b := by
    unfold monoVal
    dsimp only
    rw [fval_of_toVal_coe hN, fval_exactMul hL hl, fval_exactMul hb hl, pow_zero, mul_one, Complex.I_pow_three]
    have hNc : (((fval L * fval L + fval b * fval b : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
    rw [div_eq_div_iff hNc hcv]
    unfold cval
    push_cast
    linear_combination (-(fval l : ℂ) * (fval b : ℂ) ^ 2) * Complex.I_sq
  -- the bracket with the power of a number `x + yi` on the same diagonal
  have key : ∀ x y : AzBigExpFloat, x.isFinite = true → y.isFinite = true → fval x ≠ 0 → |fval x| = |fval y| → ∀ q,
      ratioBracket? sn false n (diagPow x y n).1 (diagPow x y n).2 (0, exactMul L l) (3, exactMul b l)
        (exactAdd (exactMul L L) (exactMul b b)) w = some q →
      IsBracket q (partOf sn (cval x y ^ n.toInt * (1 + (fval l : ℂ) / cval L b) ^ n.toInt)) := by
    intro x y e1 e2 e3 e4 q hq
    obtain ⟨p1, δ, p2, p3, p4⟩ := diagPow_spec e1 e2 e3 e4 n
    have := ratioBracket?_spec p1 p2 p3 (isFinite_exactMul hL hl) (isFinite_exactMul hb hl) (isFinite_of_toVal_coe hN)
      (by rw [fval_of_toVal_coe hN]; exact hN0) (fun hr => absurd hr (by simp)) hq
    rwa [p4, hx] at this
  have hv : cval L b ^ n.toInt * (1 + (fval l : ℂ) / cval L b) ^ n.toInt = (cval L b + fval l) ^ n.toInt := by
    rw [← mul_zpow]; congr 1; field_simp
  split_ifs at hq with hch
  · have := key L b hL hb h0 hab q hq
    rwa [hv] at this
  · obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp hq
    obtain ⟨u1, u2, u3⟩ := unitSign_spec hL
    obtain ⟨v1, v2, v3⟩ := unitSign_spec hb
    have := scaledBracket_spec hL h0 n hw (key (unitSign L) (unitSign b) u1 v1 (fun h => by rw [h] at u2; norm_num at u2)
      (u2.trans v2.symm) q' hq')
    convert this using 1
    have e : cval L b = ((|fval L| : ℝ) : ℂ) * cval (unitSign L) (unitSign b) := by
      unfold cval
      rw [mul_add, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← u3]
      conv_rhs => rw [hab, ← v3]
    rw [← partOf_ofReal_mul, ← hv]
    conv_lhs => rw [e]
    rw [mul_zpow, mul_assoc]
    push_cast
    rw [← e]

/-- The monomials of `∑_{j<m} C(n, j) l^j (L + bi)^(n−j)`. -/
def polyTerms (n : ℕ) (L b l : AzBigExpFloat) : ℕ → List Mono
  | 0 => []
  | j + 1 => polyTerms n L b l j ++ (if j ≤ n then
      scaleMono (0, exactMul (ofAzNat (AzNat.binomial (AzNat.ofNat n) j)) (l.exactPowBin j)) (binMono L b (n - j)) else [])

theorem fallC_natCast (n j : ℕ) : fallC (n : ℂ) j / j.factorial = (n.choose j : ℂ) := by
  have h : fallC (n : ℂ) j = (n.descFactorial j : ℂ) := by
    induction j with
    | zero => simp [fallC]
    | succ j ih =>
      rw [fallC_succ, ih, Nat.descFactorial_succ]
      rcases le_or_gt j n with hj | hj
      · push_cast [Nat.cast_sub hj]; ring
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hj]; simp
  rw [h, Nat.descFactorial_eq_factorial_mul_choose, div_eq_iff (by exact_mod_cast j.factorial_ne_zero)]
  push_cast; ring

theorem polyTerms_spec (n : ℕ) {L b l : AzBigExpFloat} (hL : L.isFinite = true) (hb : b.isFinite = true)
    (hl : l.isFinite = true) (h0 : cval L b ≠ 0) (m : ℕ) :
    MonoFinite (polyTerms n L b l m) ∧ monoSum (polyTerms n L b l m)
      = cval L b ^ n * ∑ j ∈ range m, fallC (n : ℂ) j / j.factorial * ((fval l : ℂ) / cval L b) ^ j := by
  induction m with
  | zero => exact ⟨fun x hx => by simp [polyTerms] at hx, by simp [polyTerms, monoSum]⟩
  | succ j ih =>
    obtain ⟨i1, i2⟩ := ih
    rw [polyTerms, monoSum_append, i2, sum_range_succ, mul_add, fallC_natCast n j]
    split_ifs with hj
    · obtain ⟨h1, h2⟩ := binMono_spec hL hb (n - j)
      have hc := toVal_ofAzNat (AzNat.binomial (AzNat.ofNat n) j)
      rw [AzNat.toNat_binomial, AzNat.toNat_ofNat] at hc
      have hc' := toVal_exactMul_coe hc (exactPowBin_spec hl j)
      obtain ⟨h3, h4⟩ := scaleMono_spec (c := (0, exactMul (ofAzNat (AzNat.binomial (AzNat.ofNat n) j)) (l.exactPowBin j)))
        (isFinite_of_toVal_coe hc') h1
      refine ⟨i1.append h3, ?_⟩
      rw [h4, h2, add_right_inj]
      have e : cval L b ^ n = cval L b ^ (n - j) * cval L b ^ j := by rw [← pow_add]; congr 1; omega
      unfold monoVal
      dsimp only
      rw [fval_of_toVal_coe hc', e, div_pow]
      push_cast
      field_simp
    · refine ⟨i1.append fun x hx => by simp at hx, ?_⟩
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp [monoSum]

/-- The bracket of a part of `(L + l + bi)^n` for a small `n > 0`. -/
def polyBracket? (sn : Bool) (p : ℕ) (b L l : AzBigExpFloat) (n : AzInt) (w : ℕ) : Option (Roundable × Roundable) :=
  let m := n.abs.toNat
  if L.isZero || !n.sign || decide (p + 64 < m) then none
  else
    let ρ := upDiv l.abs (maxOf L.abs b.abs)
    let W := upAdd (ofAzInt n).abs two
    let c := upMul W ρ
    let j := tinyExtra (expOf c)
    let N := w / j + 1
    if le c (powerOf2 (AzInt.ofInt (-1))) && decide (4 ≤ j) && decide (N ≤ 40) then
      some (withinBracket (partMono sn (polyTerms m L b l (N + 2)))
        (upMul (upPow (upAdd L.abs b.abs) m) (upMul (upMul (upPow W 2) (upPow ρ 2)) (upPow c N))) one)
    else none

theorem polyBracket?_spec {sn : Bool} {p : ℕ} {b L l : AzBigExpFloat} (hL : L.isFinite = true)
    (hb : b.isFinite = true) (hl : l.isFinite = true) {n : AzInt} {w : ℕ} {q : Roundable × Roundable}
    (hq : polyBracket? sn p b L l n w = some q) :
    IsBracket q (partOf sn ((cval L b + fval l) ^ n.toInt)) := by
  unfold polyBracket? at hq
  dsimp only at hq
  generalize w / tinyExtra (expOf (upMul (upAdd (ofAzInt n).abs two) (upDiv l.abs (maxOf L.abs b.abs)))) + 1 = N at hq
  split_ifs at hq with hz hc
  rw [Option.some.injEq] at hq
  subst hq
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at hz
  simp only [Bool.and_eq_true] at hc
  have h0 := fval_ne_zero_of_not_isZero hL (by simpa using hz.1.1)
  have hcv : cval L b ≠ 0 := cval_ne_zero (Or.inl h0)
  have hn : n.toInt = (n.abs.toNat : ℤ) := by
    have : n.toInt = if n.sign then (n.abs.toNat : ℤ) else -(n.abs.toNat : ℤ) := rfl
    rw [this, ite_eq_left hz.1.2]
  set x : ℂ := (fval l : ℂ) / cval L b with hx
  have hM := toVal_maxOf (toVal_abs_of_isFinite hL) (toVal_abs_of_isFinite hb)
  have hM0 : 0 < max |fval L| |fval b| := lt_max_of_lt_left (abs_pos.mpr h0)
  have hMc : max |fval L| |fval b| ≤ ‖cval L b‖ := by
    refine max_le ?_ ?_
    · have := Complex.abs_re_le_norm (cval L b); rwa [cval_re] at this
    · have := Complex.abs_im_le_norm (cval L b); rwa [cval_im] at this
  have hρ : AtLeast (upDiv l.abs (maxOf L.abs b.abs)) ‖x‖ := by
    refine ((atLeast_abs hl).div hM hM0).mono (norm_nonneg _) ?_
    rw [hx, norm_div, Complex.norm_real, Real.norm_eq_abs]
    gcongr
  have hnv := toVal_ofAzInt n
  have hW0 := (atLeast_abs (isFinite_of_toVal_coe hnv)).add (y := two) (t := 2) ⟨2, two_toVal', by norm_num, le_rfl⟩
  rw [fval_of_toVal_coe hnv] at hW0
  obtain ⟨W, hWv, -, hW1⟩ := hW0
  have hnn : ‖(n.toInt : ℂ)‖ = |(n.toInt : ℝ)| := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]; push_cast; rfl
  have hWn : ‖(n.toInt : ℂ)‖ + 2 ≤ W := by rw [hnn]; exact hW1
  have hW2 : 1 ≤ W := by linarith [norm_nonneg (n.toInt : ℂ)]
  have hWa : AtLeast (upAdd (ofAzInt n).abs two) W := ⟨W, hWv, by linarith, le_rfl⟩
  have hca := hWa.mul hρ
  have hc2 : W * ‖x‖ ≤ 1 / 2 := by
    obtain ⟨cc, hcc, -, hc1⟩ := hca
    have := (le_eq_true_iff hcc (toVal_powerOf2 (AzInt.ofInt (-1)))).mp hc.1.1
    rw [AzInt.toInt_ofInt] at this
    norm_num at this
    linarith
  have hS : AtLeast (upAdd L.abs b.abs) ‖cval L b‖ :=
    ((atLeast_abs hL).add (atLeast_abs hb)).mono (norm_nonneg _) (norm_cval_le L b)
  have hT := (hS.pow n.abs.toNat).mul (((hWa.pow 2).mul (hρ.pow 2)).mul (hca.pow N))
  obtain ⟨m1, m2⟩ := polyTerms_spec n.abs.toNat hL hb hl hcv (N + 2)
  obtain ⟨m5, m6⟩ := partMono_spec sn m1
  refine withinBracket_spec m5 toVal_one' one_pos (hT.mono (abs_nonneg _) ?_)
  rw [m6, m2, div_one, ← partOf_sub]
  have e : (cval L b + (fval l : ℂ)) ^ n.toInt = cval L b ^ n.abs.toNat * (1 + x) ^ (n.toInt : ℂ) := by
    rw [Complex.cpow_intCast, hn, zpow_natCast, zpow_natCast, ← mul_pow, hx]
    congr 1
    field_simp
  have hnc : ((n.abs.toNat : ℕ) : ℂ) = (n.toInt : ℂ) := by rw [hn]; push_cast; rfl
  rw [e, ← mul_sub, hnc]
  refine (abs_partOf_le sn _).trans ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (norm_tail_le n.toInt hW2 hWn hc2 N) (by positivity)

/-! ### The loop -/

/-- The enclosures from correctly rounded values. -/
def roundedEncl (f : (w : ℕ) → [NeZero w] → RoundingMode → AzBigExpFloat × Ordering) (w : ℕ) : Encl :=
  if h : w = 0 then (zero, zero) else haveI : NeZero w := ⟨h⟩; ((f w .Floor).1, (f w .Ceiling).1)

theorem roundedEncl_eCv {f : (w : ℕ) → [NeZero w] → RoundingMode → AzBigExpFloat × Ordering} {x : ℝ}
    (hf : ∀ (w : ℕ) [NeZero w] (m : RoundingMode), f w m = roundVal w m (some (x : EReal))) : ECv (roundedEncl f) x := by
  refine ⟨fun w => 4 * |x| * (1 / 2 : ℝ) ^ w, by simpa using tendsto_half_pow.const_mul (4 * |x|), fun w hw => ?_⟩
  have : NeZero w := ⟨by omega⟩
  obtain ⟨a, ha, ha1, ha2⟩ := roundVal_floor_abs w x
  obtain ⟨b, hb, hb1, hb2⟩ := roundVal_ceiling_abs w x
  unfold roundedEncl
  rw [dite_eq_right (NeZero.ne w)]
  simp only [hf]
  exact ⟨a, b, ha, hb, ha1, hb1, by linarith⟩

/-- The enclosures of a part of `(1 + z)^n = e^(n ln(1 + z))`. -/
def compoundEncl (sn : Bool) (a b : AzBigExpFloat) (n : AzInt) : ℕ → Encl :=
  let lnE := roundedEncl fun w [NeZero w] m => AzComplexBigExpFloat.lnAbsPrecRound true ⟨a, b⟩ w m
  let argE := roundedEncl fun w [NeZero w] m => AzComplexBigExpFloat.argOnePlusPrecRound ⟨a, b⟩ w m
  let O : ℕ → Encl := fun _ => (zero, zero)
  expTrigEncl sn (linEncl (ofAzInt n) zero one lnE O) (linEncl (ofAzInt n) zero one argE O)

theorem toComplex_mk (a b : AzBigExpFloat) : toComplex ⟨a, b⟩ = cval a b := by
  unfold cval; apply Complex.ext <;> simp

theorem compoundEncl_eCv (sn : Bool) {a b : AzBigExpFloat} (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h0 : 1 + cval a b ≠ 0) (n : AzInt) : ECv (compoundEncl sn a b n) (partOf sn ((1 + cval a b) ^ n.toInt)) := by
  have hz : (⟨a, b⟩ : AzComplexBigExpFloat).isFinite = true := (isFinite_iff _).mpr ⟨ha, hb⟩
  have hv : CSpec.lnP1 (toCVal ⟨a, b⟩) = CVal.ofComplex (Complex.log (1 + cval a b)) := by
    rw [toCVal_of_isFinite hz, toComplex_mk, lnP1_ofComplex h0]
  have h1 : ECv (roundedEncl fun w [NeZero w] m => AzComplexBigExpFloat.lnAbsPrecRound true ⟨a, b⟩ w m)
      (Complex.log (1 + cval a b)).re := roundedEncl_eCv fun w _ m => by
    rw [AzComplexBigExpFloat.lnAbsPrecRound_eq]
    exact congrArg (roundVal w m) (congrArg Prod.fst hv)
  have h2 : ECv (roundedEncl fun w [NeZero w] m => AzComplexBigExpFloat.argOnePlusPrecRound ⟨a, b⟩ w m)
      (Complex.log (1 + cval a b)).im := roundedEncl_eCv fun w _ m => by
    rw [AzComplexBigExpFloat.argOnePlusPrecRound_eq]
    exact congrArg (roundVal w m) (congrArg Prod.snd hv)
  have hz0 : zero.toVal = some ((0 : ℝ) : EReal) := by rw [toVal_zero, EReal.coe_zero]
  have hn := toVal_ofAzInt n
  have hO : ECv (fun _ => (zero, zero)) 0 :=
    ⟨fun _ => 0, tendsto_const_nhds, fun w _ => ⟨0, 0, hz0, hz0, le_rfl, le_rfl, by simp⟩⟩
  have := expTrigEncl_eCv sn (ECv.lin hn hz0 toVal_one' one_pos h1 hO) (ECv.lin hn hz0 toVal_one' one_pos h2 hO)
  unfold compoundEncl
  convert this using 1
  rw [← Complex.cpow_intCast, Complex.cpow_def_of_ne_zero h0]
  unfold partOf cosSin
  rw [Complex.exp_re, Complex.exp_im, mul_comm (Complex.log _), show ((n.toInt : ℤ) : ℂ) = ((n.toInt : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  simp only [zero_mul, add_zero, div_one]
  cases sn <;> rfl

/-- The larger and the smaller one of `1` and `a`. -/
def largeSmall (a : AzBigExpFloat) : AzBigExpFloat × AzBigExpFloat := if 0 < expOf a then (a, one) else (one, a)

/-- The first bracket of the list that decides the rounding, or `r`. -/
def decidingOr (p : ℕ) (mode : RoundingMode) (r : Unit → Roundable × Roundable) :
    List (Unit → Option (Roundable × Roundable)) → Roundable × Roundable
  | [] => r ()
  | f :: t =>
    match f () with
    | some q => if (roundingPossible q.1 q.2 p mode).isSome then q else decidingOr p mode r t
    | none => decidingOr p mode r t

theorem decidingOr_spec {p : ℕ} {mode : RoundingMode} {r : Unit → Roundable × Roundable} {x : ℝ} (hr : IsBracket (r ()) x)
    {l : List (Unit → Option (Roundable × Roundable))} (hl : ∀ f ∈ l, ∀ q, f () = some q → IsBracket q x) :
    IsBracket (decidingOr p mode r l) x := by
  induction l with
  | nil => exact hr
  | cons f t ih =>
    have ih' := ih fun g hg => hl g (List.mem_cons_of_mem _ hg)
    unfold decidingOr
    split
    · next q hq =>
      split_ifs
      · exact hl f List.mem_cons_self q hq
      · exact ih'
    · exact ih'

/-- The bracket at the working precision `w`.  The exact terms are cheap, so most of them are tried first. -/
def compoundApprox (sn : Bool) (p : ℕ) (mode : RoundingMode) (a b : AzBigExpFloat) (n : AzInt) (w : ℕ) :
    Roundable × Roundable :=
  let L := (largeSmall a).1
  let l := (largeSmall a).2
  decidingOr p mode (fun _ =>
      let r := listApprox [] (compoundEncl sn a b n) w
      if (roundingPossible r.1 r.2 p mode).isSome then r else firstDeciding p mode r [fun _ => polyBracket? sn p b L l n w])
    [fun _ => axisBracket? sn p a b (0, L) (0, l) (1, b) n w,
      fun _ => diagBracket? sn p a b L l n w,
      fun _ => axisBracket? sn p a b (1, b) (0, L) (0, l) n w]

theorem compoundApprox_spec (sn : Bool) (p : ℕ) (mode : RoundingMode) {a b : AzBigExpFloat} (ha : a.isFinite = true)
    (hb : b.isFinite = true) (h0 : 1 + cval a b ≠ 0) (n : AzInt) {w : ℕ} (hw : 64 ≤ w) :
    IsBracket (compoundApprox sn p mode a b n w) (partOf sn ((1 + cval a b) ^ n.toInt)) := by
  have near : IsBracket (listApprox [] (compoundEncl sn a b n) w) (partOf sn ((1 + cval a b) ^ n.toInt)) := by
    obtain ⟨ε, -, hA⟩ := compoundEncl_eCv sn ha hb h0 n
    obtain ⟨lv, hv, r1, r2, b1, b2, -⟩ := listApprox_spec (l := []) (fun x hx => by simp at hx) (hA w hw) hw
    rw [show realSum [] = 0 from realSum_nil, zero_add] at b1 b2
    exact ⟨lv, hv, r1, r2, b1, b2⟩
  have hone : one.isFinite = true := isFinite_of_toVal_coe toVal_one'
  have hone' : fval one = 1 := fval_of_toVal_coe toVal_one'
  obtain ⟨hL, hl, hs⟩ : (largeSmall a).1.isFinite = true ∧ (largeSmall a).2.isFinite = true ∧
      (fval (largeSmall a).1 : ℂ) + fval (largeSmall a).2 = 1 + fval a := by
    unfold largeSmall
    split_ifs
    · exact ⟨ha, hone, by rw [hone']; push_cast; ring⟩
    · exact ⟨hone, ha, by rw [hone']; push_cast; rfl⟩
  unfold compoundApprox
  dsimp only
  have poly : ∀ q, polyBracket? sn p b (largeSmall a).1 (largeSmall a).2 n w = some q →
      IsBracket q (partOf sn ((1 + cval a b) ^ n.toInt)) := fun q hq => by
    have := polyBracket?_spec hL hb hl hq
    convert this using 3
    unfold cval; linear_combination -hs
  refine decidingOr_spec ?_ fun f hf q hq => ?_
  · split_ifs
    · exact near
    · exact firstDeciding_spec near fun f hf q hq => poly q (by rw [List.mem_singleton.mp hf] at hq; exact hq)
  have v0 : ∀ x : AzBigExpFloat, monoVal (0, x) = (fval x : ℂ) := fun x => by simp [monoVal]
  have v1 : ∀ x : AzBigExpFloat, monoVal (1, x) = (fval x : ℂ) * Complex.I := fun x => by simp [monoVal]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · have := axisBracket?_spec (c := (0, _)) (r₁ := (0, _)) (r₂ := (1, _)) hL hl hb hw hq
    rw [v0, v0, v1, hs] at this
    convert this using 3
    unfold cval; ring
  · have := diagBracket?_spec hL hb hl hw hq
    convert this using 3
    unfold cval; linear_combination -hs
  · have := axisBracket?_spec (c := (1, _)) (r₁ := (0, _)) (r₂ := (0, _)) hb hL hl hw hq
    rw [v0, v0, v1] at this
    convert this using 3
    unfold cval; linear_combination -hs

/-- Is the exact `1 + a` long?  Then it has more bits than `p`, `b` and `n` together, and a part of the power for `n ≠ 0, 1` is not a number with
few bits, unless it is `0`. -/
def longSum (p : ℕ) (a b : AzBigExpFloat) (n : AzInt) : Bool :=
  !a.isZero && decide (AzNat.ofNat (p + 64 + a.precision?.getD 1 + b.precision?.getD 1 + 2 * n.abs.size) < (expOf a).abs)

/-- A part of `(1 + a + bi)^n`, rounded to precision `p` with `mode`, and the comparison with the exact value. -/
def compoundPart (sn : Bool) (a b : AzBigExpFloat) (n : AzInt) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if longSum p a b n then
    if sn && b.isZero then (zero, .eq)
    else if n = 1 then (if sn then setPrecRound b p mode else addPrecRound one a p mode)
    else
      match zivLoopOpt (compoundApprox sn p mode a b n) p mode (Nat.log2 (expOf a).abs.toNat) (p + zivGuardBits) with
      | some r => r
      | none => powIntPart sn (exactAdd one a) b n p mode
  else powIntPart sn (exactAdd one a) b n p mode

/-- **A part of `(1 + z)^n` is correctly rounded** for a finite `z ≠ −1`. -/
theorem compoundPart_eq (sn : Bool) {a b : AzBigExpFloat} (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h0 : 1 + cval a b ≠ 0) (n : AzInt) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    compoundPart sn a b n p mode = roundVal p mode (some ((partOf sn ((1 + cval a b) ^ n.toInt) : ℝ) : EReal)) := by
  have hone : one.isFinite = true := isFinite_of_toVal_coe toVal_one'
  have hone' : fval one = 1 := fval_of_toVal_coe toVal_one'
  have hs := toVal_exactAdd hone ha
  rw [hone'] at hs
  have hv : cval (exactAdd one a) b = 1 + cval a b := by
    unfold cval; rw [fval_of_toVal_coe hs]; push_cast; ring
  have hex : powIntPart sn (exactAdd one a) b n p mode
      = roundVal p mode (some ((partOf sn ((1 + cval a b) ^ n.toInt) : ℝ) : EReal)) := by
    rw [powIntPart_eq sn (isFinite_of_toVal_coe hs) hb ?_, hv]
    by_contra hc
    push Not at hc
    exact h0 (by rw [← hv]; unfold cval; rw [hc.1, hc.2]; simp)
  unfold compoundPart
  split_ifs with hl h1 h2 h3
  · rw [Bool.and_eq_true] at h1
    have : 1 + cval a b = ((1 + fval a : ℝ) : ℂ) := by
      unfold cval; rw [fval_eq_zero_of_isZero h1.2]; push_cast; ring
    rw [this, ← Complex.ofReal_zpow, partOf, ite_eq_left h1.1, Complex.ofReal_im, EReal.coe_zero, roundVal_zero]
  · rw [h2, AzInt.toInt_one, zpow_one, partOf, ite_eq_left h3, setPrecRound_eq_roundVal (toVal_of_isFinite hb)]
    simp [cval]
  · rw [h2, AzInt.toInt_one, zpow_one, partOf, ite_eq_right h3, addPrecRound_eq_liftVal₂, liftVal₂, toVal_one', toVal_of_isFinite ha]
    simp [cval, Spec.add]
  · split
    · next r hr =>
      exact zivLoopOpt_some (fun w hw => compoundApprox_spec sn p mode ha hb h0 n hw) _ _ (by unfold zivGuardBits; omega) r hr
    · exact hex
  · exact hex

end Azurite.AzBigExpFloat
