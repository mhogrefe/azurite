/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.RelEncl
public import Azurite.Theory.Transcendental.InverseTrig

@[expose] public section

/-!
# The parts of `arcsin z`, `arccos z` and `arctan z` for finite `z = x + yi`

Five real functions of `x = a/d` and `y = b/d`, for floats `a`, `b` and the exact sum `d > 0` of a list of floats, so that Gaussian
rationals `(a + bi)/d` and the numbers `z/|z|² = 1/conj z` are included, without forming a long `d = a² + b²`: the real parts of the three functions (`asinRe`, `acosRe`, `atanRe`) and the imaginary parts of `arcsin` and
`arctan` (`asinIm`, `atanIm`; that of `arccos` is the negative of that of `arcsin`).  `invPartRound k a b ds` is the value `invVal k x y`,
correctly rounded (`invPartRound_eq`), without fuel: the values are irrational (`Theory/Transcendental/InverseTrig.lean`).

**Formulas.**  With `h = x² + y² − 1` and `R = |h| + √(h² + 4y²)`, the larger one of `δ` and `γ` is `√(R/2)` (`δ` for `h ≥ 0`), and the
other one follows from `δγ = |y|`.  Then `α = √(1 + δ²)`, `|β| = |x|/α`, and

* `arcsin |β| = 2 arctan (|β|/(1 + γ))`, `arccos |β| = 2 arctan (γ/(1 + |β|))`, `arccos (−|β|) = π − arccos |β|`;
* the imaginary part of `arcsin` is `ln (δ + α)`, in absolute value;
* the real part of `arctan`, for `x > 0`, is `arctan r` for `h < 0` and `π/2 − arctan r` otherwise, with
  `r = 2x/(|h| + √(h² + 4x²))`;
* the imaginary part of `arctan` is `ln ((1 + x² + y² + 2y)/(1 + x² + y² − 2y))/4`.

The sum `h` is rounded once from exact terms, and after it only positive numbers are added, multiplied and divided, so that all
relative errors stay small, also next to the branch points and for extreme exponents (`RelEncl.lean`).  The arguments of
`arctan` are at most `1`.

**Tiny values.**  A tiny value is extremely close to its first approximation `q`: `β`, `γ`, `δ`, `x/(1 − x² − y²)` or `y/(1 + x² + y²)`.
That can be a short number, or extremely close to one: for `ε = 2^(−10^22)` the real part of `arccos (5/4 + 3εi)` is `4ε` up to terms
of order `ε³`.  There the enclosures above would need `10^22` bits.  So a second bracket (`tinyAlt`) takes `t`, `q` rounded to `p + 1`
bits, and encloses the difference `(q − t) + (f − q)`:

* `q − t` is a quotient with an *exact* sum as the numerator.  For the last two `q` that is clear; for the others the numerator is
  the polynomial `P(t) = t⁴ − (1 + x² + y²) t² + x² = (α² − t²)(β² − t²)`, or `y² − t⁴ ∓ (x² + y² − 1) t²` for `γ` and `δ`
  (`quartic_beta`, `quartic_gamma`, `quartic_delta`), so `β − t = P(t)/((α² − t²)(β + t))`.  There is no cancellation.
* `f − q = ±q³/6 + O(q⁵)`, or `±8q³/6 + O(q⁵)` for `arctan`.

The two terms do not cancel for extreme exponents: where `q` is short, the difference `f − t` starts with a term like `ε³` times a
polynomial in the other part, `1 − 2y²` for `arcsin (ε + yi)`, whose zeros are irrational.
-/

namespace Azurite

/-! ### Half angles, and the first two terms -/

/-- `2 arctan (sin θ/(1 + cos θ)) = θ` for `|θ| < π`. -/
theorem two_mul_arctan_half {θ : ℝ} (h1 : -Real.pi < θ) (h2 : θ < Real.pi) :
    2 * Real.arctan (Real.sin θ / (1 + Real.cos θ)) = θ := by
  have hc : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e : Real.sin θ / (1 + Real.cos θ) = Real.tan (θ / 2) := by
    have e1 : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [e1, Real.sin_two_mul, Real.cos_two_mul]
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    ring
  rw [e, Real.arctan_tan (by linarith) (by linarith)]
  ring

theorem arcsin_eq_half {β γ : ℝ} (hβ0 : 0 ≤ β) (hγ : 0 ≤ γ) (h : β ^ 2 = 1 - γ ^ 2) :
    Real.arcsin β = 2 * Real.arctan (β / (1 + γ)) := by
  have hβ1 : β ≤ 1 := by nlinarith [sq_nonneg γ]
  have hc : Real.cos (Real.arcsin β) = γ := by
    rw [Real.cos_arcsin, h, sub_sub_cancel, Real.sqrt_sq hγ]
  have h1 := Real.neg_pi_div_two_le_arcsin β
  have h2 := Real.arcsin_le_pi_div_two β
  have h3 := Real.pi_pos
  have := two_mul_arctan_half (θ := Real.arcsin β) (by linarith) (by linarith)
  rw [Real.sin_arcsin (by linarith) hβ1, hc] at this
  exact this.symm

theorem arccos_eq_half {β γ : ℝ} (hβ0 : 0 ≤ β) (hγ : 0 ≤ γ) (h : β ^ 2 = 1 - γ ^ 2) :
    Real.arccos β = 2 * Real.arctan (γ / (1 + β)) := by
  have hγ1 : γ ≤ 1 := by nlinarith [sq_nonneg β]
  rw [← arcsin_eq_half hγ hβ0 (by linarith), Real.arccos_eq_arcsin hβ0]
  congr 1
  rw [h, sub_sub_cancel, Real.sqrt_sq hγ]

/-- `arg (c + ui)/2` for `u > 0`, `n = √(c² + u²)`. -/
theorem arg_half {c u : ℝ} (hu : 0 < u) :
    Complex.arg ⟨c, u⟩ / 2 = if 0 < c then Real.arctan (u / (|c| + √(c ^ 2 + u ^ 2)))
      else Real.pi / 2 - Real.arctan (u / (|c| + √(c ^ 2 + u ^ 2))) := by
  set z : ℂ := ⟨c, u⟩ with hz
  have hz0 : z ≠ 0 := fun h => hu.ne' (by have := congrArg Complex.im h; simpa [hz] using this)
  have hn : ‖z‖ = √(c ^ 2 + u ^ 2) := by rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp [hz]; ring
  have hn0 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hs : Real.sin z.arg = u / ‖z‖ := Complex.sin_arg z
  have hc : Real.cos z.arg = c / ‖z‖ := Complex.cos_arg hz0
  have h1 : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr hu.le
  have h2 : z.arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi z) fun h => hu.ne' (Complex.arg_eq_pi_iff.mp h).2
  have h3 := Real.pi_pos
  have hsp : 0 < z.arg := lt_of_le_of_ne h1 fun h => by
    rw [← h, Real.sin_zero, eq_comm, div_eq_zero_iff] at hs
    rcases hs with h | h <;> linarith
  rw [← hn]
  split_ifs with hc0
  · have := two_mul_arctan_half (θ := z.arg) (by linarith) h2
    rw [hs, hc] at this
    rw [abs_of_pos hc0]
    have e : u / ‖z‖ / (1 + c / ‖z‖) = u / (c + ‖z‖) := by field_simp; ring
    rw [e] at this
    linarith
  · have hc' : c ≤ 0 := not_lt.mp hc0
    have := two_mul_arctan_half (θ := Real.pi - z.arg) (by linarith) (by linarith)
    rw [Real.sin_pi_sub, Real.cos_pi_sub, hs, hc] at this
    rw [abs_of_nonpos hc']
    have e : u / ‖z‖ / (1 + -(c / ‖z‖)) = u / (-c + ‖z‖) := by field_simp; ring
    rw [e] at this
    linarith

theorem abs_arcsin_sub_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1 / 8) : |Real.arcsin q - q - q ^ 3 / 6| ≤ 8 * q ^ 5 := by
  set θ := Real.arcsin q with hθ
  have hs : Real.sin θ = q := Real.sin_arcsin (by linarith) (by linarith)
  have t0 : 0 ≤ θ := Real.arcsin_nonneg.mpr h0
  have t1 : θ ≤ 2 * q := by
    have := Real.arcsin_le_pi_div_two q
    have h := Real.mul_le_sin t0 this
    rw [hs] at h
    have h3 := Real.pi_lt_four
    have h4 : (1 : ℝ) / 2 ≤ 2 / Real.pi := by rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith
    nlinarith
  have hb := Real.sin_bound (x := θ) (by rw [abs_of_nonneg t0]; linarith)
  rw [hs, abs_of_nonneg t0] at hb
  have t2 : θ ^ 2 ≤ 1 / 16 := by nlinarith
  obtain ⟨b1, b2⟩ := abs_le.mp hb
  have p5 : θ ^ 5 = θ ^ 3 * θ ^ 2 := by ring
  have p3 : 0 ≤ θ ^ 3 := by positivity
  have t3 : θ ≤ q + θ ^ 3 / 5 := by nlinarith
  have t4 : q ≤ θ := by rw [← hs]; exact Real.sin_le t0
  -- `θ ≤ 1.02 q`
  have t5 : θ ≤ 81 / 80 * q := by nlinarith [mul_le_mul_of_nonneg_left t2 t0]
  have q3 : θ ^ 3 ≤ 5 / 4 * q ^ 3 := by
    calc θ ^ 3 ≤ (81 / 80 * q) ^ 3 := pow_le_pow_left₀ t0 t5 3
      _ ≤ 5 / 4 * q ^ 3 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have q5 : θ ^ 5 ≤ 5 / 4 * q ^ 5 := by
    calc θ ^ 5 ≤ (81 / 80 * q) ^ 5 := pow_le_pow_left₀ t0 t5 5
      _ ≤ 5 / 4 * q ^ 5 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have d : θ ^ 3 - q ^ 3 = (θ - q) * (θ ^ 2 + θ * q + q ^ 2) := by ring
  have d1 : θ - q ≤ q ^ 3 / 4 := by linarith
  have d2 : θ ^ 2 + θ * q + q ^ 2 ≤ 4 * q ^ 2 := by nlinarith
  have d3 : (θ - q) * (θ ^ 2 + θ * q + q ^ 2) ≤ q ^ 3 / 4 * (4 * q ^ 2) :=
    mul_le_mul d1 d2 (by positivity) (by positivity)
  have d4 : q ^ 3 / 4 * (4 * q ^ 2) = q ^ 5 := by ring
  have d5 : 0 ≤ (θ - q) * (θ ^ 2 + θ * q + q ^ 2) := mul_nonneg (by linarith) (by positivity)
  have q50 : 0 ≤ q ^ 5 := by positivity
  rw [abs_le]
  constructor <;> linarith

theorem abs_arsinh_sub_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1 / 8) : |Real.arsinh q - q + q ^ 3 / 6| ≤ 8 * q ^ 5 := by
  set θ := Real.arsinh q with hθ
  have hs : Real.sinh θ = q := Real.sinh_arsinh q
  have t0 : 0 ≤ θ := Real.arsinh_nonneg_iff.mpr h0
  have t4 : θ ≤ q := by rw [← hs]; exact Real.self_le_sinh_iff.mpr t0
  have hb := AzBigExpFloat.abs_sinh_sub_le (y := θ) (by rw [abs_of_nonneg t0]; linarith)
  rw [hs, abs_of_nonneg t0] at hb
  obtain ⟨b1, b2⟩ := abs_le.mp hb
  have q3 : θ ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ t0 t4 3
  have q5 : θ ^ 5 ≤ q ^ 5 := pow_le_pow_left₀ t0 t4 5
  have q50 : 0 ≤ q ^ 5 := by positivity
  have e5 : q ^ 5 ≤ q ^ 3 * (1 / 64) := by
    rw [show q ^ 5 = q ^ 3 * q ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have d : q ^ 3 - θ ^ 3 = (q - θ) * (q ^ 2 + θ * q + θ ^ 2) := by ring
  have d1 : q - θ ≤ q ^ 3 / 4 := by nlinarith [pow_nonneg h0 3]
  have d2 : q ^ 2 + θ * q + θ ^ 2 ≤ 4 * q ^ 2 := by nlinarith
  have d3 : (q - θ) * (q ^ 2 + θ * q + θ ^ 2) ≤ q ^ 3 / 4 * (4 * q ^ 2) :=
    mul_le_mul d1 d2 (by positivity) (by positivity)
  have d4 : q ^ 3 / 4 * (4 * q ^ 2) = q ^ 5 := by ring
  have d5 : 0 ≤ (q - θ) * (q ^ 2 + θ * q + θ ^ 2) := mul_nonneg (by linarith) (by positivity)
  rw [abs_le]
  constructor <;> linarith

theorem abs_half_arctan_sub_le {q : ℝ} (h0 : 0 ≤ q) : |Real.arctan (2 * q) / 2 - q + 8 * q ^ 3 / 6| ≤ 8 * q ^ 5 := by
  have h2 : 0 ≤ 2 * q := by linarith
  have t1 := AzBigExpFloat.sub_cube_div_three_le_arctan h2
  have t2 := AzBigExpFloat.arctan_le_sub_cube_add_fifth h2
  have q50 : 0 ≤ q ^ 5 := by positivity
  have e3 : (2 * q) ^ 3 = 8 * q ^ 3 := by ring
  have e5 : (2 * q) ^ 5 = 32 * q ^ 5 := by ring
  rw [e3] at t1 t2
  rw [e5] at t2
  rw [abs_le]
  constructor <;> linarith

theorem abs_quarter_log_sub_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1 / 16) :
    |Real.log ((1 + 2 * q) / (1 - 2 * q)) / 4 - q - 8 * q ^ 3 / 6| ≤ 8 * q ^ 5 := by
  have a1 := Real.abs_log_sub_add_sum_range_le (x := 2 * q) (by rw [abs_of_nonneg (by linarith)]; linarith) 5
  have a2 := Real.abs_log_sub_add_sum_range_le (x := -(2 * q)) (by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith) 5
  rw [abs_neg] at a2
  rw [abs_of_nonneg (by linarith : 0 ≤ 2 * q)] at a1 a2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at a1 a2
  norm_num at a1 a2
  rw [Real.log_div (by linarith) (by linarith)]
  have hE : (2 * q) ^ 6 / (1 - 2 * q) ≤ 8 * q ^ 5 := by
    rw [div_le_iff₀ (by linarith)]
    have : (2 * q) ^ 6 = 64 * q * q ^ 5 := by ring
    rw [this]
    have : 0 ≤ q ^ 5 := by positivity
    nlinarith
  obtain ⟨b1, b2⟩ := abs_le.mp a1
  obtain ⟨c1, c2⟩ := abs_le.mp a2
  have q50 : 0 ≤ q ^ 5 := by positivity
  rw [abs_le]
  constructor <;> ring_nf at * <;> linarith

namespace AzBigExpFloat

open Filter Topology

/-! ### Exact sums -/

/-- A list of finite floats with the sum `v`. -/
def ListV (l : List AzBigExpFloat) (v : ℝ) : Prop := AllFinite l ∧ realSum l = v

theorem ListV.nil : ListV [] 0 := ⟨fun x hx => by simp at hx, realSum_nil⟩

theorem ListV.cons {x : AzBigExpFloat} {l : List AzBigExpFloat} {u v : ℝ} (hx : x.toVal = some (u : EReal)) (hl : ListV l v) :
    ListV (x :: l) (u + v) :=
  ⟨fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    exacts [isFinite_of_toVal_coe hx, hl.1 y hy], by rw [realSum_cons, hl.2, fval_of_toVal_coe hx]⟩

theorem ListV.congr {l : List AzBigExpFloat} {u v : ℝ} (hl : ListV l u) (h : u = v) : ListV l v := h ▸ hl

theorem ListV.rcv {l : List AzBigExpFloat} {v : ℝ} (hl : ListV l v) (h0 : 0 < v) : RCv (sumEncl l) v := by
  obtain ⟨h1, rfl⟩ := hl
  exact RCv.sum h1 h0

theorem ListV.isNeg {l : List AzBigExpFloat} {v : ℝ} (hl : ListV l v) : sumIsNeg l = true ↔ v < 0 := by
  obtain ⟨h1, rfl⟩ := hl
  have : NeZero 2 := ⟨by norm_num⟩
  exact isNegative_sum h1 2

/-- The terms `t x`. -/
def scaleL (t : AzBigExpFloat) (l : List AzBigExpFloat) : List AzBigExpFloat := l.map (exactMul t)

/-- The terms `−x`. -/
def negL (l : List AzBigExpFloat) : List AzBigExpFloat := l.map (-·)

/-- The products of the terms. -/
def mulL : List AzBigExpFloat → List AzBigExpFloat → List AzBigExpFloat
  | [], _ => []
  | x :: l, m => scaleL x m ++ mulL l m

theorem ListV.single {x : AzBigExpFloat} {u : ℝ} (hx : x.toVal = some (u : EReal)) : ListV [x] u :=
  (ListV.cons hx ListV.nil).congr (add_zero u)

theorem ListV.append {l m : List AzBigExpFloat} {u v : ℝ} (hl : ListV l u) (hm : ListV m v) : ListV (l ++ m) (u + v) :=
  ⟨fun x hx => (List.mem_append.mp hx).elim (hl.1 x) (hm.1 x), by
    rw [← hl.2, ← hm.2]; unfold realSum; rw [List.map_append, List.sum_append]⟩

theorem ListV.scale {t : AzBigExpFloat} {l : List AzBigExpFloat} {τ v : ℝ} (ht : t.toVal = some (τ : EReal)) (hl : ListV l v) :
    ListV (scaleL t l) (τ * v) := by
  induction l generalizing v with
  | nil => rw [← hl.2, realSum_nil, mul_zero]; exact ListV.nil
  | cons x l ih =>
    have hx := toVal_of_isFinite (hl.1 x List.mem_cons_self)
    have h := ListV.cons (toVal_exactMul_coe ht hx) (ih ⟨fun y hy => hl.1 y (List.mem_cons_of_mem _ hy), rfl⟩)
    refine h.congr ?_
    rw [← hl.2, realSum_cons, mul_add]

theorem ListV.neg {l : List AzBigExpFloat} {v : ℝ} (hl : ListV l v) : ListV (negL l) (-v) := by
  induction l generalizing v with
  | nil => rw [← hl.2, realSum_nil, neg_zero]; exact ListV.nil
  | cons x l ih =>
    have hx := toVal_of_isFinite (hl.1 x List.mem_cons_self)
    have h := ListV.cons (toVal_neg_of_coe hx) (ih ⟨fun y hy => hl.1 y (List.mem_cons_of_mem _ hy), rfl⟩)
    refine h.congr ?_
    rw [← hl.2, realSum_cons, neg_add]

theorem ListV.mul {l m : List AzBigExpFloat} {u v : ℝ} (hl : ListV l u) (hm : ListV m v) : ListV (mulL l m) (u * v) := by
  induction l generalizing u with
  | nil => rw [← hl.2, realSum_nil, zero_mul]; exact ListV.nil
  | cons x l ih =>
    have hx := toVal_of_isFinite (hl.1 x List.mem_cons_self)
    refine ((ListV.scale hx hm).append (ih ⟨fun y hy => hl.1 y (List.mem_cons_of_mem _ hy), rfl⟩)).congr ?_
    rw [← hl.2, realSum_cons, add_mul]

/-! ### `|c| + √(c² + 4e²)` -/

/-- `|c| + √(c² + 4e²)` for the sum `c` of a list and enclosures of `e > 0`. -/
def invRoot (l : List AzBigExpFloat) (e : ℕ → Encl) (w : ℕ) : Encl :=
  let q := absSumEncl l w
  let f := Encl.mul w (ptEncl two) (e w)
  let u := Encl.mul w f f
  if q.1.isZero then Encl.sqrt w u else Encl.add w q (Encl.sqrt w (Encl.add w (Encl.mul w q q) u))

theorem RCv.of_eq {A B : ℕ → Encl} {x : ℝ} (hB : RCv B x) (h : ∀ w, 64 ≤ w → A w = B w) : RCv A x := by
  obtain ⟨C, hC, h1⟩ := hB
  exact ⟨C, hC, fun w hw => by rw [h w hw]; exact h1 w hw⟩

theorem invRoot_rcv {l : List AzBigExpFloat} {e : ℕ → Encl} {c ev : ℝ} (hl : ListV l c) (he : RCv e ev) : RCv (invRoot l e) (|c| + √(c ^ 2 + (2 * ev) ^ 2)) := by
  obtain ⟨hf, hs⟩ := hl
  have h2e := (RCv.exact toVal_two' two_pos).mul he
  have hu := h2e.mul h2e
  rcases eq_or_ne c 0 with hc | hc
  · refine RCv.of_eq (hu.sqrt.congr ?_) fun w hw => ?_
    · rw [hc, abs_zero, zero_add, ← sq]; congr 1; ring
    · have : NeZero w := ⟨by omega⟩
      have hz : absSumEncl l w = (zero, zero) := by
        unfold absSumEncl sumEncl
        rw [sumPrecRound_eq, sumPrecRound_eq, spec_sum_of_finite hf, hs, hc, EReal.coe_zero, roundVal_zero, roundVal_zero]
        rfl
      unfold invRoot
      rw [hz]
      rfl
  · have hq := RCv.absSum hf (by rwa [hs])
    rw [hs] at hq
    refine RCv.of_eq ((hq.add (((hq.mul hq).add hu).sqrt)).congr ?_) fun w hw => ?_
    · rw [abs_mul_abs_self, ← sq, ← sq]
    · obtain ⟨C, -, h⟩ := hq
      obtain ⟨lo, hi, hlo, -, p, -⟩ := h w hw
      have : (absSumEncl l w).1.isZero = false := by
        cases hx : (absSumEncl l w).1 <;> simp only [isZero]
        rw [hx, toVal_zero, Option.some.injEq, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at hlo
        exact absurd hlo p.ne
      unfold invRoot
      dsimp only
      rw [this, ite_eq_right Bool.false_ne_true]

/-! ### `δ`, `γ`, `α` and `β` -/

/-- Terms with the sum `a² + b² − d² = d² (x² + y² − 1)`, for `x = a/d` and `y = b/d`, where `d` is the sum of `ds`. -/
def invTerms (a b : AzBigExpFloat) (ds : List AzBigExpFloat) : List AzBigExpFloat :=
  exactMul a a :: exactMul b b :: negL (mulL ds ds)

/-- The larger one of `dδ` and `dγ`. -/
def invBig (a b : AzBigExpFloat) (ds : List AzBigExpFloat) (w : ℕ) : Encl :=
  Encl.sqrt w (Encl.half (invRoot (invTerms a b ds) (sumEncl (scaleL b.abs ds)) w))

/-- The smaller one, from `δγ = |y|`. -/
def invSmall (a b : AzBigExpFloat) (ds : List AzBigExpFloat) (w : ℕ) : Encl :=
  Encl.div w (sumEncl (scaleL b.abs ds) w) (invBig a b ds w)

/-- `dδ`. -/
def deltaEncl (a b : AzBigExpFloat) (ds : List AzBigExpFloat) : ℕ → Encl :=
  if sumIsNeg (invTerms a b ds) then invSmall a b ds else invBig a b ds

/-- `dγ`. -/
def gammaEncl (a b : AzBigExpFloat) (ds : List AzBigExpFloat) : ℕ → Encl :=
  if sumIsNeg (invTerms a b ds) then invBig a b ds else invSmall a b ds

/-- `dα`. -/
def alphaEncl (a b : AzBigExpFloat) (ds : List AzBigExpFloat) (w : ℕ) : Encl :=
  let q := deltaEncl a b ds w
  Encl.sqrt w (Encl.add w (Encl.mul w q q) (sumEncl (mulL ds ds) w))

/-- `d|β|`. -/
def betaEncl (a b : AzBigExpFloat) (ds : List AzBigExpFloat) (w : ℕ) : Encl :=
  Encl.div w (sumEncl (scaleL a.abs ds) w) (alphaEncl a b ds w)

variable {a b t : AzBigExpFloat} {ds : List AzBigExpFloat} {A B D x y : ℝ}

/-- `a`, `b` and the sum `d > 0` of `ds` have the values `dx`, `dy` and `d`. -/
structure InvArgs (a b : AzBigExpFloat) (ds : List AzBigExpFloat) (x y D : ℝ) : Prop where
  ha : a.toVal = some ((D * x : ℝ) : EReal)
  hb : b.toVal = some ((D * y : ℝ) : EReal)
  hd : ListV ds D
  h0 : 0 < D

theorem toVal_abs_coe {x : AzBigExpFloat} {v : ℝ} (h : x.toVal = some (v : EReal)) : x.abs.toVal = some ((|v| : ℝ) : EReal) := by
  rw [fval_abs_spec (isFinite_of_toVal_coe h), fval_of_toVal_coe h]

namespace InvArgs

variable (h : InvArgs a b ds x y D)

include h

theorem absA : ListV (scaleL a.abs ds) (D ^ 2 * |x|) :=
  (ListV.scale (toVal_abs_coe h.ha) h.hd).congr (by rw [abs_mul, abs_of_pos h.h0]; ring)

theorem absB : ListV (scaleL b.abs ds) (D ^ 2 * |y|) :=
  (ListV.scale (toVal_abs_coe h.hb) h.hd).congr (by rw [abs_mul, abs_of_pos h.h0]; ring)

theorem aa : (exactMul a a).toVal = some ((D ^ 2 * x ^ 2 : ℝ) : EReal) := by
  rw [toVal_exactMul_coe h.ha h.ha]; congr 2; ring

theorem bb : (exactMul b b).toVal = some ((D ^ 2 * y ^ 2 : ℝ) : EReal) := by
  rw [toVal_exactMul_coe h.hb h.hb]; congr 2; ring

theorem dd : ListV (mulL ds ds) (D ^ 2) := (h.hd.mul h.hd).congr (by ring)

theorem terms : ListV (invTerms a b ds) (D ^ 2 * (x ^ 2 + y ^ 2 - 1)) :=
  (ListV.cons h.aa (ListV.cons h.bb h.dd.neg)).congr (by ring)

theorem isNeg : sumIsNeg (invTerms a b ds) = true ↔ x ^ 2 + y ^ 2 - 1 < 0 := by
  rw [h.terms.isNeg, mul_neg_iff]
  have := pow_pos h.h0 2
  constructor
  · rintro (h1 | h1)
    exacts [h1.2, by linarith]
  · exact fun h1 => Or.inl ⟨this, h1⟩

theorem big (hy : y ≠ 0) : RCv (invBig a b ds) (D * if x ^ 2 + y ^ 2 - 1 < 0 then invGamma x y else invDelta x y) := by
  have hD := h.h0
  refine (invRoot_rcv h.terms (h.absB.rcv (by positivity))).half.sqrt.congr ?_
  have e1 : √((D ^ 2 * (x ^ 2 + y ^ 2 - 1)) ^ 2 + (2 * (D ^ 2 * |y|)) ^ 2) = D ^ 2 * invD x y := by
    rw [show (D ^ 2 * (x ^ 2 + y ^ 2 - 1)) ^ 2 + (2 * (D ^ 2 * |y|)) ^ 2
      = (D ^ 2) ^ 2 * ((x ^ 2 + y ^ 2 - 1) ^ 2 + 4 * |y| ^ 2) by ring, sq_abs, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rfl
  rw [e1, abs_mul, abs_of_pos (by positivity : 0 < D ^ 2)]
  have e2 : ∀ s : ℝ, √((D ^ 2 * s + D ^ 2 * invD x y) / 2) = D * √((invD x y + s) / 2) := fun s => by
    rw [show (D ^ 2 * s + D ^ 2 * invD x y) / 2 = D ^ 2 * ((invD x y + s) / 2) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hD.le]
  rw [e2]
  split_ifs with hc
  · rw [abs_of_neg hc, ← sub_eq_add_neg]; rfl
  · rw [abs_of_nonneg (not_lt.mp hc)]; rfl

theorem small (hy : y ≠ 0) : RCv (invSmall a b ds) (D * if x ^ 2 + y ^ 2 - 1 < 0 then invDelta x y else invGamma x y) := by
  have hD := h.h0
  refine ((h.absB.rcv (by positivity)).div (h.big hy)).congr ?_
  have := invDelta_mul_invGamma x y
  obtain ⟨g1, g2⟩ := invGamma_ne_zero hy x
  rw [← this]
  split_ifs <;> field_simp

theorem delta (hy : y ≠ 0) : RCv (deltaEncl a b ds) (D * invDelta x y) := by
  have h1 := h.big hy
  have h2 := h.small hy
  unfold deltaEncl
  by_cases hc : x ^ 2 + y ^ 2 - 1 < 0
  · rw [ite_eq_left hc] at h1 h2; rwa [ite_eq_left (h.isNeg.mpr hc)]
  · rw [ite_eq_right hc] at h1 h2; rwa [ite_eq_right (fun h' => hc (h.isNeg.mp h'))]

theorem gamma (hy : y ≠ 0) : RCv (gammaEncl a b ds) (D * invGamma x y) := by
  have h1 := h.big hy
  have h2 := h.small hy
  unfold gammaEncl
  by_cases hc : x ^ 2 + y ^ 2 - 1 < 0
  · rw [ite_eq_left hc] at h1 h2; rwa [ite_eq_left (h.isNeg.mpr hc)]
  · rw [ite_eq_right hc] at h1 h2; rwa [ite_eq_right (fun h' => hc (h.isNeg.mp h'))]

theorem alpha (hy : y ≠ 0) : RCv (alphaEncl a b ds) (D * invAlpha x y) := by
  have hD := h.h0
  have h1 := h.delta hy
  refine (((h1.mul h1).add (h.dd.rcv (by positivity))).sqrt).congr ?_
  rw [show D * invDelta x y * (D * invDelta x y) + D ^ 2 = D ^ 2 * (1 + invDelta x y ^ 2) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hD.le]
  rfl

theorem beta (hx : x ≠ 0) (hy : y ≠ 0) : RCv (betaEncl a b ds) (D * |invBeta x y|) := by
  have hD := h.h0
  refine ((h.absA.rcv (by positivity)).div (h.alpha hy)).congr ?_
  have := one_le_invAlpha x y
  unfold invBeta
  rw [abs_div, abs_of_pos (by linarith : 0 < invAlpha x y)]
  field_simp

end InvArgs

/-! ### The general enclosures -/

/-- The five functions: the real parts of `arcsin`, `arccos` and `arctan`, and the imaginary parts of `arcsin` and
`arctan`. -/
inductive InvKind | asinRe | acosRe | asinIm | atanRe | atanIm
  deriving DecidableEq

/-- The value at `x + yi`; `asinRe` and `atanRe` at `|x|`, `atanIm` at `|y|`, for the signs. -/
noncomputable def invVal (k : InvKind) (x y : ℝ) : ℝ :=
  match k with
  | .asinRe => Real.arcsin |invBeta x y|
  | .acosRe => Real.arccos (invBeta x y)
  | .asinIm => Real.arsinh (invDelta x y)
  | .atanRe => atanRe |x| y
  | .atanIm => atanIm x |y|

/-- The numbers for which the loops are used; the others belong to real functions. -/
def InvOk (k : InvKind) (x y : ℝ) : Prop :=
  match k with
  | .asinRe => x ≠ 0 ∧ y ≠ 0
  | .acosRe => x ≠ 0 ∧ y ≠ 0
  | .asinIm => y ≠ 0
  | .atanRe => x ≠ 0
  | .atanIm => y ≠ 0 ∧ (x ≠ 0 ∨ y ^ 2 ≠ 1)

/-- `2 arctan`. -/
def twoAtan (q : ℕ → Encl) : ℕ → Encl := linEncl two zero one (atanOfEncl q) (fun _ => (zero, zero))

/-- `π − 2 arctan` or `π/2 − arctan`. -/
def piSubAtan (e : AzBigExpFloat) (q : ℕ → Encl) : ℕ → Encl := linEncl one (-two) e piBracket (atanOfEncl q)

/-- The denominators and numerators `d² + a² + b² ± 2|b|d` of the logarithm in the imaginary part of `arctan`. -/
def atanImTerms (neg : Bool) (a b : AzBigExpFloat) (ds : List AzBigExpFloat) : List AzBigExpFloat :=
  let m := scaleL two (scaleL b.abs ds)
  exactMul a a :: exactMul b b :: (mulL ds ds ++ if neg then negL m else m)

/-- The enclosures of `invVal k`. -/
def invEncl (k : InvKind) (a b : AzBigExpFloat) (ds : List AzBigExpFloat) : ℕ → Encl :=
  match k with
  | .asinRe => twoAtan fun w => Encl.div w (betaEncl a b ds w) (Encl.add w (sumEncl ds w) (gammaEncl a b ds w))
  | .acosRe =>
    let q := fun w => Encl.div w (gammaEncl a b ds w) (Encl.add w (sumEncl ds w) (betaEncl a b ds w))
    if a.isNegative then piSubAtan one q else twoAtan q
  | .asinIm => fun w => lnOfEncl (Encl.div w (Encl.add w (deltaEncl a b ds w) (alphaEncl a b ds w)) (sumEncl ds w)) w
  | .atanRe =>
    let e := scaleL a.abs ds
    let q := fun w => Encl.div w (sumEncl (scaleL two e) w) (invRoot (invTerms a b ds) (sumEncl e) w)
    if sumIsNeg (invTerms a b ds) then atanOfEncl q else piSubAtan two q
  | .atanIm => fun w => Encl.half (Encl.half
      (lnOfEncl (Encl.div w (sumEncl (atanImTerms false a b ds) w) (sumEncl (atanImTerms true a b ds) w)) w))

theorem RCv.twoAtan {q : ℕ → Encl} (hq : RCv q x) : ECv (twoAtan q) (2 * Real.arctan x) := by
  have hz : zero.toVal = some ((0 : ℝ) : EReal) := by rw [toVal_zero, EReal.coe_zero]
  have h := ECv.lin toVal_two' hz toVal_one' one_pos hq.atan (ECv.exact hz)
  unfold AzBigExpFloat.twoAtan
  convert h using 1
  ring

theorem RCv.piSubAtan {q : ℕ → Encl} (hq : RCv q x) {e : AzBigExpFloat} {ev : ℝ} (he : e.toVal = some (ev : EReal))
    (h0 : 0 < ev) : ECv (piSubAtan e q) ((Real.pi - 2 * Real.arctan x) / ev) := by
  have h := ECv.lin toVal_one' (toVal_neg_of_coe toVal_two') he h0 piBracket_eCv hq.atan
  unfold AzBigExpFloat.piSubAtan
  convert h using 1
  ring

theorem atanIm_eq_abs (x y : ℝ) : atanIm x |y| = Real.log ((1 + x ^ 2 + y ^ 2 + 2 * |y|) / (1 + x ^ 2 + y ^ 2 - 2 * |y|)) / 4 := by
  unfold atanIm
  have := sq_abs y
  congr 3 <;> linear_combination this

theorem atanImTerms_spec (h : InvArgs a b ds x y D) (neg : Bool) : ListV (atanImTerms neg a b ds)
    (D ^ 2 * if neg then 1 + x ^ 2 + y ^ 2 - 2 * |y| else 1 + x ^ 2 + y ^ 2 + 2 * |y|) := by
  have hm := ListV.scale toVal_two' h.absB
  unfold atanImTerms
  cases neg
  · exact (ListV.cons h.aa (ListV.cons h.bb (h.dd.append hm))).congr
      (by simp only [Bool.false_eq_true, ↓reduceIte]; ring)
  · exact (ListV.cons h.aa (ListV.cons h.bb (h.dd.append hm.neg))).congr
      (by simp only [↓reduceIte]; ring)

theorem atanIm_pos {x y : ℝ} (h : x ≠ 0 ∨ y ^ 2 ≠ 1) : 0 < 1 + x ^ 2 + y ^ 2 - 2 * |y| := by
  have := (atanIm_den (x := x) (y := |y|) (by rwa [sq_abs])).2
  have e := sq_abs y
  nlinarith

/-- **The enclosures converge.** -/
theorem invEncl_eCv (h : InvArgs a b ds x y D) (k : InvKind) (hk : InvOk k x y) : ECv (invEncl k a b ds) (invVal k x y) := by
  have hD := h.h0
  have hdE := h.hd.rcv hD
  have hB1 := invBeta_sq x y
  rw [← sq_abs] at hB1
  have hG := invGamma_nonneg x y
  have hB := abs_nonneg (invBeta x y)
  have sc : ∀ u v : ℝ, D * u / (D + D * v) = u / (1 + v) := fun u v => by
    rw [← mul_one_add, mul_div_mul_left _ _ hD.ne']
  cases k with
  | asinRe =>
    have := ((h.beta hk.1 hk.2).div (hdE.add (h.gamma hk.2))).twoAtan
    rw [sc, ← arcsin_eq_half hB hG hB1] at this
    exact this
  | acosRe =>
    have hq := (h.gamma hk.2).div (hdE.add (h.beta hk.1 hk.2))
    rw [sc] at hq
    have hs := toVal_sign_of_isNegative h.ha
    have hα := one_le_invAlpha x y
    unfold invEncl invVal
    dsimp only
    by_cases hn : a.isNegative = true
    · rw [ite_eq_left hn]
      have hx : x < 0 := by
        have := hs.1 hn
        by_contra hc
        have := mul_nonneg hD.le (not_lt.mp hc)
        linarith
      have hb : invBeta x y ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx.le (by linarith)
      have := hq.piSubAtan toVal_one' one_pos
      rw [← arccos_eq_half hB hG hB1, abs_of_nonpos hb, Real.arccos_neg, div_one, sub_sub_cancel] at this
      exact this
    · rw [ite_eq_right hn]
      have hx : 0 ≤ x := by
        have := hs.2 (by simpa using hn)
        exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ D * x) hD
      have hb : 0 ≤ invBeta x y := div_nonneg hx (by linarith)
      have := hq.twoAtan
      rw [← arccos_eq_half hB hG hB1, abs_of_nonneg hb] at this
      exact this
  | asinIm =>
    have := (((h.delta hk).add (h.alpha hk)).div hdE).ln
    rw [← mul_add, mul_div_cancel_left₀ _ hD.ne'] at this
    exact this
  | atanRe =>
    have hx0 : 0 < |x| := abs_pos.mpr hk
    have hq := ((ListV.scale toVal_two' h.absA).rcv (by positivity)).div (invRoot_rcv h.terms (h.absA.rcv (by positivity)))
    have e1 : √((D ^ 2 * (x ^ 2 + y ^ 2 - 1)) ^ 2 + (2 * (D ^ 2 * |x|)) ^ 2)
        = D ^ 2 * √((1 - |x| ^ 2 - y ^ 2) ^ 2 + (2 * |x|) ^ 2) := by
      rw [sq_abs, show (D ^ 2 * (x ^ 2 + y ^ 2 - 1)) ^ 2 + (2 * (D ^ 2 * |x|)) ^ 2
        = (D ^ 2) ^ 2 * ((1 - x ^ 2 - y ^ 2) ^ 2 + (2 * |x|) ^ 2) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    have e2 : |D ^ 2 * (x ^ 2 + y ^ 2 - 1)| = D ^ 2 * |1 - |x| ^ 2 - y ^ 2| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < D ^ 2), sq_abs, ← abs_neg]; congr 2; ring
    rw [e1, e2, ← mul_add, show 2 * (D ^ 2 * |x|) = D ^ 2 * (2 * |x|) by ring,
      mul_div_mul_left _ _ (by positivity : D ^ 2 ≠ 0)] at hq
    have ha := arg_half (c := 1 - |x| ^ 2 - y ^ 2) (u := 2 * |x|) (by positivity)
    unfold invEncl invVal atanRe
    dsimp only
    rw [ha]
    have hiff : 0 < 1 - |x| ^ 2 - y ^ 2 ↔ x ^ 2 + y ^ 2 - 1 < 0 := by rw [sq_abs]; constructor <;> intro <;> linarith
    by_cases hc : x ^ 2 + y ^ 2 - 1 < 0
    · rw [ite_eq_left (h.isNeg.mpr hc), ite_eq_left (hiff.mpr hc)]
      exact hq.atan
    · rw [ite_eq_right (fun h' => hc (h.isNeg.mp h')), ite_eq_right (fun h' => hc (hiff.mp h'))]
      have := hq.piSubAtan toVal_two' two_pos
      convert this using 1
      ring
  | atanIm =>
    have hp := atanIm_pos hk.2
    have hy := abs_nonneg y
    have h1 := (atanImTerms_spec h false).rcv (by simp only [Bool.false_eq_true, ↓reduceIte]; positivity)
    have h2 := (atanImTerms_spec h true).rcv (by simp only [↓reduceIte]; positivity)
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    have := (h1.div h2).ln.halfEncl.halfEncl
    rw [mul_div_mul_left _ _ (by positivity : D ^ 2 ≠ 0)] at this
    unfold invVal
    dsimp only
    rw [atanIm_eq_abs]
    refine (congrArg (ECv _) ?_).mp this
    ring

/-! ### Tiny values -/

/-- `±k q³/6 ± 8q⁵` for `k = 1` or `k = 8`. -/
def cubicEncl (neg eight : Bool) (q : Encl) (w : ℕ) : Encl :=
  let c := Encl.mul w (Encl.mul w q q) q
  let u := Encl.div w (if eight then Encl.mul w (Encl.nat 8) c else c) (Encl.nat 6)
  let e := (Encl.mul w (Encl.mul w c q) (Encl.mul w (Encl.nat 8) q)).2
  enclAddAny w (if neg then (-u.2, -u.1) else u) (-e, e)

theorem cubicEncl_spec (neg eight : Bool) {q : Encl} {v f : ℝ} (hq : IsEnclPos q v) {w : ℕ} (hw : 64 ≤ w)
    (hf : |f - (if neg then -((if eight then 8 else 1) * v ^ 3 / 6) else (if eight then 8 else 1) * v ^ 3 / 6)| ≤ 8 * v ^ 5) :
    IsEncl (cubicEncl neg eight q w) f := by
  have : NeZero w := ⟨by omega⟩
  have hw2 : 2 ≤ w := by omega
  have h8 : IsEnclPos (Encl.nat 8) ((8 : ℕ) : ℝ) := (LEncl.nat (by norm_num)).isEnclPos
  have h6 : IsEnclPos (Encl.nat 6) ((6 : ℕ) : ℝ) := (LEncl.nat (by norm_num)).isEnclPos
  have hc := (hq.mul hw2 hq).mul hw2 hq
  have hu : IsEncl (Encl.div w (if eight then Encl.mul w (Encl.nat 8) (Encl.mul w (Encl.mul w q q) q)
      else Encl.mul w (Encl.mul w q q) q) (Encl.nat 6)) ((if eight then 8 else 1) * v ^ 3 / 6) := by
    cases eight
    · have := (hc.div hw2 h6).encloses0.encloses
      refine (congrArg (IsEncl _) ?_).mp this
      show v * v * v / ((6 : ℕ) : ℝ) = (1 : ℝ) * v ^ 3 / 6
      push_cast; ring
    · have := ((h8.mul hw2 hc).div hw2 h6).encloses0.encloses
      refine (congrArg (IsEncl _) ?_).mp this
      show ((8 : ℕ) : ℝ) * (v * v * v) / ((6 : ℕ) : ℝ) = (8 : ℝ) * v ^ 3 / 6
      push_cast; ring
  obtain ⟨-, e, -, he, -, -, he2⟩ := (hc.mul hw2 hq).mul hw2 (h8.mul hw2 hq)
  have he2' : 8 * v ^ 5 ≤ e := by push_cast at he2; nlinarith
  obtain ⟨f1, f2⟩ := abs_le.mp hf
  have hs : IsEncl (if neg then (-(Encl.div w (if eight then Encl.mul w (Encl.nat 8) (Encl.mul w (Encl.mul w q q) q)
      else Encl.mul w (Encl.mul w q q) q) (Encl.nat 6)).2, -(Encl.div w (if eight then Encl.mul w (Encl.nat 8) (Encl.mul w (Encl.mul w q q) q)
      else Encl.mul w (Encl.mul w q q) q) (Encl.nat 6)).1) else (Encl.div w (if eight then Encl.mul w (Encl.nat 8) (Encl.mul w (Encl.mul w q q) q)
      else Encl.mul w (Encl.mul w q q) q) (Encl.nat 6)))
      (if neg then -((if eight then 8 else 1) * v ^ 3 / 6) else (if eight then 8 else 1) * v ^ 3 / 6) := by
    cases neg
    · exact hu
    · exact isEncl_neg hu
  have := enclAddAny_spec hs (⟨-e, e, toVal_neg_of_coe he, he, by linarith, by linarith⟩ :
    IsEncl (-_, _) (f - (if neg then -((if eight then 8 else 1) * v ^ 3 / 6) else (if eight then 8 else 1) * v ^ 3 / 6)))
    (W := w) (by omega)
  rw [add_sub_cancel] at this
  exact this

/-- The second bracket, for a value `q ± k q³/6 ± 8q⁵` with a tiny `q`: a short number `t` next to `q`, and the enclosure of the
difference, where `q − t` is the quotient of the exact sum `num t` by `den t`. -/
def tinyAlt (neg eight : Bool) (q : ℕ → Encl) (num : AzBigExpFloat → List AzBigExpFloat) (den : AzBigExpFloat → ℕ → Encl)
    (p W : ℕ) : Option (Roundable × Roundable) :=
  let Q := q W
  if le Q.2 (powerOf2 (AzInt.ofInt (-4))) then
    let t := (setPrecRound Q.1 (p + 1) .Nearest).1
    (enclDivPos? W (sumEncl (num t) W) (den t W)).map fun D =>
      listApprox [t] (fun _ => enclAddAny W D (cubicEncl neg eight Q W)) W
  else none

theorem tinyAlt_spec (neg eight : Bool) {q : ℕ → Encl} {num : AzBigExpFloat → List AzBigExpFloat}
    {den : AzBigExpFloat → ℕ → Encl} {v f : ℝ} (hq : RCv q v)
    (hf : v ≤ 1 / 16 → |f - v - (if neg then -((if eight then 8 else 1) * v ^ 3 / 6) else (if eight then 8 else 1) * v ^ 3 / 6)|
      ≤ 8 * v ^ 5)
    (hnd : ∀ (t : AzBigExpFloat) (τ : ℝ), t.toVal = some (τ : EReal) → 0 < τ → τ ≤ 1 / 8 →
      ∃ N M : ℝ, ListV (num t) N ∧ RCv (den t) M ∧ N / M = v - τ)
    (p : ℕ) [NeZero p] {W : ℕ} (hW : 64 ≤ W) {r : Roundable × Roundable} (hr : tinyAlt neg eight q num den p W = some r) :
    IsBracket r f := by
  have : NeZero (p + 1) := ⟨by omega⟩
  have hp := NeZero.pos p
  obtain ⟨C, -, hL⟩ := hq
  have hQ := (hL W hW).isEnclPos
  obtain ⟨lo, hi, hlo, hhi, p0, a1, a2⟩ := hQ
  unfold tinyAlt at hr
  dsimp only at hr
  by_cases hc : le (q W).2 (powerOf2 (AzInt.ofInt (-4))) = true
  swap
  · rw [ite_eq_right hc] at hr; exact absurd hr (by simp)
  rw [ite_eq_left hc] at hr
  have hv : v ≤ 1 / 16 := by
    have := (le_eq_true_iff hhi (toVal_powerOf2 _)).mp hc
    rw [AzInt.toInt_ofInt] at this
    norm_num at this
    linarith
  obtain ⟨τ, hτ, h1⟩ := roundVal_nearest_abs (p + 1) lo
  rw [← setPrecRound_eq_roundVal hlo] at hτ
  have hu : (1 / 2 : ℝ) ^ (p + 1) ≤ 1 / 4 := by
    calc (1 / 2 : ℝ) ^ (p + 1) ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  rw [abs_of_pos p0] at h1
  have h2 : 2 * lo * (1 / 2 : ℝ) ^ (p + 1) ≤ lo / 2 := by nlinarith
  obtain ⟨b1, b2⟩ := abs_le.mp h1
  obtain ⟨N, M, hN, hM, hNM⟩ := hnd _ τ hτ (by linarith) (by linarith)
  obtain ⟨E, hE, rfl⟩ := Option.map_eq_some_iff.mp hr
  have hNe : IsEncl (sumEncl (num (setPrecRound (q W).1 (p + 1) .Nearest).1) W) N := by
    rw [← hN.2]; exact isEncl_of_eCv (sumEncl_eCv hN.1) hW
  have e1 := enclDivPos?_spec hNe (hM.isEncl hW) (by omega) hE
  rw [hNM] at e1
  have e2 := cubicEncl_spec neg eight ⟨lo, hi, hlo, hhi, p0, a1, a2⟩ hW (hf hv)
  refine isBracket_listApprox_encl (isFinite_of_toVal_coe hτ) ?_ hW
  have := enclAddAny_spec e1 e2 (W := W) (by omega)
  rw [fval_of_toVal_coe hτ]
  convert this using 1
  ring

/-- The numerators of `q − t`, for `T = td`. -/
def invNum (k : InvKind) (a b : AzBigExpFloat) (ds : List AzBigExpFloat) (t : AzBigExpFloat) : List AzBigExpFloat :=
  let D2 := mulL ds ds
  let T2 := scaleL (exactMul t t) D2
  let A2 := exactMul a a
  let B2 := exactMul b b
  match k with
  | .asinRe => scaleL A2 D2 ++ (mulL T2 T2 ++ (negL (mulL D2 T2) ++ (negL (scaleL A2 T2) ++ negL (scaleL B2 T2))))
  | .acosRe => scaleL B2 D2 ++ (negL (mulL T2 T2) ++ (negL (scaleL A2 T2) ++ (negL (scaleL B2 T2) ++ mulL D2 T2)))
  | .asinIm => scaleL B2 D2 ++ (negL (mulL T2 T2) ++ (scaleL A2 T2 ++ (scaleL B2 T2 ++ negL (mulL D2 T2))))
  | .atanRe => scaleL a.abs ds ++ (negL (scaleL t D2) ++ [exactMul t A2, exactMul t B2])
  | .atanIm => scaleL b.abs ds ++ (negL (scaleL t D2) ++ [-exactMul t A2, -exactMul t B2])

/-- The denominators of `q − t`. -/
def invDen (k : InvKind) (a b : AzBigExpFloat) (ds : List AzBigExpFloat) (t : AzBigExpFloat) : ℕ → Encl :=
  let D2 := mulL ds ds
  let T2 := scaleL (exactMul t t) D2
  let go := fun (r : ℕ → Encl) s (l : ℕ → Encl) => fun w =>
    let q := r w
    Encl.mul w (sumEncl ds w) (Encl.mul w (Encl.add w (Encl.mul w q q) (l w)) (Encl.add w (s w) (sumEncl (scaleL t ds) w)))
  match k with
  | .asinRe => go (deltaEncl a b ds) (betaEncl a b ds) (sumEncl (D2 ++ negL T2))
  | .acosRe => go (deltaEncl a b ds) (gammaEncl a b ds) (sumEncl T2)
  | .asinIm => go (gammaEncl a b ds) (deltaEncl a b ds) (sumEncl T2)
  | .atanRe => sumEncl (-exactMul a a :: -exactMul b b :: D2)
  | .atanIm => sumEncl (exactMul a a :: exactMul b b :: D2)

/-- The number `q` next to the value, when that is tiny. -/
def invLead (k : InvKind) (a b : AzBigExpFloat) (ds : List AzBigExpFloat) (w : ℕ) : Encl :=
  match k with
  | .asinRe => Encl.div w (betaEncl a b ds w) (sumEncl ds w)
  | .acosRe => Encl.div w (gammaEncl a b ds w) (sumEncl ds w)
  | .asinIm => Encl.div w (deltaEncl a b ds w) (sumEncl ds w)
  | .atanRe => Encl.div w (sumEncl (scaleL a.abs ds) w) (sumEncl (-exactMul a a :: -exactMul b b :: mulL ds ds) w)
  | .atanIm => Encl.div w (sumEncl (scaleL b.abs ds) w) (sumEncl (exactMul a a :: exactMul b b :: mulL ds ds) w)

/-- The second bracket. -/
def invAlt (k : InvKind) (a b : AzBigExpFloat) (ds : List AzBigExpFloat) (p W : ℕ) : Option (Roundable × Roundable) :=
  if (match k with | .acosRe => a.isNegative | .atanRe => !sumIsNeg (invTerms a b ds) | _ => false) then none
  else tinyAlt (match k with | .asinIm => true | .atanRe => true | _ => false)
    (match k with | .atanRe => true | .atanIm => true | _ => false) (invLead k a b ds) (invNum k a b ds) (invDen k a b ds) p W

theorem invAlt_spec (h : InvArgs a b ds x y D) (k : InvKind) (hk : InvOk k x y) (p : ℕ) [NeZero p] {W : ℕ} (hW : 64 ≤ W)
    {r : Roundable × Roundable} (hr : invAlt k a b ds p W = some r) : IsBracket r (invVal k x y) := by
  have hD := h.h0
  have hdE := h.hd.rcv hD
  unfold invAlt at hr
  split_ifs at hr with hc
  -- products with `t`
  have tT : ∀ {t : AzBigExpFloat} {τ : ℝ}, t.toVal = some (τ : EReal) → ListV (scaleL t ds) (D * τ) ∧
      ListV (scaleL (exactMul t t) (mulL ds ds)) (D ^ 2 * τ ^ 2) := fun {t τ} ht =>
    ⟨(ListV.scale ht h.hd).congr (by ring), (ListV.scale (toVal_exactMul_coe ht ht) h.dd).congr (by ring)⟩
  cases k with
  | asinRe =>
    have hβ := h.beta hk.1 hk.2
    have hβ0 : 0 < |invBeta x y| := by have := hβ.pos; exact pos_of_mul_pos_right this hD.le
    refine tinyAlt_spec false false (v := |invBeta x y|) ((hβ.div hdE).congr (mul_div_cancel_left₀ _ hD.ne')) (fun hv => ?_)
      (fun t τ ht h0 h1 => ?_) p hW hr
    · have := abs_arcsin_sub_le (abs_nonneg (invBeta x y)) (by linarith)
      simpa [invVal] using this
    · obtain ⟨hT, hT2⟩ := tT ht
      have hN := (ListV.scale h.aa h.dd).append ((hT2.mul hT2).append ((h.dd.mul hT2).neg.append
        ((ListV.scale h.aa hT2).neg.append (ListV.scale h.bb hT2).neg)))
      have hS := (h.dd.append hT2.neg).congr (show D ^ 2 + -(D ^ 2 * τ ^ 2) = D ^ 2 * (1 - τ ^ 2) by ring)
      have h1' : 0 < 1 - τ ^ 2 := by nlinarith
      have hdl := h.delta hk.2
      have hM := hdE.mul (((hdl.mul hdl).add (hS.rcv (by positivity))).mul (hβ.add (hT.rcv (by positivity))))
      refine ⟨_, _, hN, hM, ?_⟩
      have hq := quartic_beta x y τ
      rw [← sq_abs (invBeta x y)] at hq
      rw [div_eq_iff hM.pos.ne']
      linear_combination D ^ 4 * hq
  | acosRe =>
    have hγ := h.gamma hk.2
    have hγ0 : 0 < invGamma x y := by have := hγ.pos; exact pos_of_mul_pos_right this hD.le
    have hs := toVal_sign_of_isNegative h.ha
    have hx : 0 ≤ x := by
      have := hs.2 (by simpa using hc)
      exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ D * x) hD
    have hb : 0 ≤ invBeta x y := div_nonneg hx (by linarith [one_le_invAlpha x y])
    have hval : Real.arccos (invBeta x y) = Real.arcsin (invGamma x y) := by
      rw [Real.arccos_eq_arcsin hb, invBeta_sq, sub_sub_cancel, Real.sqrt_sq hγ0.le]
    refine tinyAlt_spec false false (v := invGamma x y) ((hγ.div hdE).congr (mul_div_cancel_left₀ _ hD.ne')) (fun hv => ?_)
      (fun t τ ht h0 h1 => ?_) p hW hr
    · have := abs_arcsin_sub_le hγ0.le (by linarith)
      simpa [invVal, hval] using this
    · obtain ⟨hT, hT2⟩ := tT ht
      have hN := (ListV.scale h.bb h.dd).append ((hT2.mul hT2).neg.append ((ListV.scale h.aa hT2).neg.append
        ((ListV.scale h.bb hT2).neg.append (h.dd.mul hT2))))
      have hdl := h.delta hk.2
      have hM := hdE.mul (((hdl.mul hdl).add (hT2.rcv (by positivity))).mul (hγ.add (hT.rcv (by positivity))))
      refine ⟨_, _, hN, hM, ?_⟩
      have hq := quartic_gamma x y τ
      rw [div_eq_iff hM.pos.ne']
      linear_combination D ^ 4 * hq
  | asinIm =>
    have hδ := h.delta hk
    have hδ0 : 0 < invDelta x y := by have := hδ.pos; exact pos_of_mul_pos_right this hD.le
    refine tinyAlt_spec true false (v := invDelta x y) ((hδ.div hdE).congr (mul_div_cancel_left₀ _ hD.ne')) (fun hv => ?_)
      (fun t τ ht h0 h1 => ?_) p hW hr
    · have := abs_arsinh_sub_le hδ0.le (by linarith)
      simpa [invVal] using this
    · obtain ⟨hT, hT2⟩ := tT ht
      have hN := (ListV.scale h.bb h.dd).append ((hT2.mul hT2).neg.append ((ListV.scale h.aa hT2).append
        ((ListV.scale h.bb hT2).append (h.dd.mul hT2).neg)))
      have hgm := h.gamma hk
      have hM := hdE.mul (((hgm.mul hgm).add (hT2.rcv (by positivity))).mul (hδ.add (hT.rcv (by positivity))))
      refine ⟨_, _, hN, hM, ?_⟩
      have hq := quartic_delta x y τ
      rw [div_eq_iff hM.pos.ne']
      linear_combination D ^ 4 * hq
  | atanRe =>
    have hx0 : 0 < |x| := abs_pos.mpr hk
    have hneg : x ^ 2 + y ^ 2 - 1 < 0 := h.isNeg.mp (by simpa using hc)
    have hS : ListV (-exactMul a a :: -exactMul b b :: mulL ds ds) (D ^ 2 * (1 - x ^ 2 - y ^ 2)) :=
      (ListV.cons (toVal_neg_of_coe h.aa) (ListV.cons (toVal_neg_of_coe h.bb) h.dd)).congr (by ring)
    have hs0 : 0 < 1 - x ^ 2 - y ^ 2 := by linarith
    have hSR := hS.rcv (by positivity)
    have hval : invVal .atanRe x y = Real.arctan (2 * (|x| / (1 - x ^ 2 - y ^ 2))) / 2 := by
      show Complex.arg ⟨1 - |x| ^ 2 - y ^ 2, 2 * |x|⟩ / 2 = _
      rw [sq_abs, Complex.arg_of_re_nonneg (by simpa using hs0.le), ← mul_div_assoc]
      congr 1
      rw [Real.arctan_eq_arcsin]
      congr 1
      have e : ‖(⟨1 - x ^ 2 - y ^ 2, 2 * |x|⟩ : ℂ)‖ = (1 - x ^ 2 - y ^ 2) * √(1 + (2 * |x| / (1 - x ^ 2 - y ^ 2)) ^ 2) := by
        have e1 : (1 - x ^ 2 - y ^ 2) * √(1 + (2 * |x| / (1 - x ^ 2 - y ^ 2)) ^ 2)
            = √((1 - x ^ 2 - y ^ 2) ^ 2 * (1 + (2 * |x| / (1 - x ^ 2 - y ^ 2)) ^ 2)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs0.le]
        rw [e1, Complex.norm_def, Complex.normSq_apply]
        congr 1
        field_simp
      rw [e]
      have : 0 < √(1 + (2 * |x| / (1 - x ^ 2 - y ^ 2)) ^ 2) := Real.sqrt_pos.mpr (by positivity)
      field_simp
    refine tinyAlt_spec true true (v := |x| / (1 - x ^ 2 - y ^ 2))
      (((h.absA.rcv (by positivity)).div hSR).congr (mul_div_mul_left _ _ (by positivity))) (fun hv => ?_)
      (fun t τ ht h0 h1 => ?_) p hW hr
    · have := abs_half_arctan_sub_le (q := |x| / (1 - x ^ 2 - y ^ 2)) (by positivity)
      rw [hval]
      simpa using this
    · have m := fun {v : AzBigExpFloat} {s : ℝ} (hv : v.toVal = some (s : EReal)) => toVal_exactMul_coe ht hv
      have hN := h.absA.append ((ListV.scale ht h.dd).neg.append (ListV.cons (m h.aa) (ListV.cons (m h.bb) ListV.nil)))
      refine ⟨_, _, hN, hSR, ?_⟩
      field_simp
      ring
  | atanIm =>
    have hy0 : 0 < |y| := abs_pos.mpr hk.1
    have hS : ListV (exactMul a a :: exactMul b b :: mulL ds ds) (D ^ 2 * (1 + x ^ 2 + y ^ 2)) :=
      (ListV.cons h.aa (ListV.cons h.bb h.dd)).congr (by ring)
    have hs0 : 0 < 1 + x ^ 2 + y ^ 2 := by positivity
    have hSR := hS.rcv (by positivity)
    have hp := atanIm_pos hk.2
    refine tinyAlt_spec false true (v := |y| / (1 + x ^ 2 + y ^ 2))
      (((h.absB.rcv (by positivity)).div hSR).congr (mul_div_mul_left _ _ (by positivity))) (fun hv => ?_)
      (fun t τ ht h0 h1 => ?_) p hW hr
    · have := abs_quarter_log_sub_le (q := |y| / (1 + x ^ 2 + y ^ 2)) (by positivity) hv
      have e : (1 + 2 * (|y| / (1 + x ^ 2 + y ^ 2))) / (1 - 2 * (|y| / (1 + x ^ 2 + y ^ 2)))
          = (1 + x ^ 2 + y ^ 2 + 2 * |y|) / (1 + x ^ 2 + y ^ 2 - 2 * |y|) := by
        rw [show 1 + 2 * (|y| / (1 + x ^ 2 + y ^ 2)) = (1 + x ^ 2 + y ^ 2 + 2 * |y|) / (1 + x ^ 2 + y ^ 2) by field_simp,
          show 1 - 2 * (|y| / (1 + x ^ 2 + y ^ 2)) = (1 + x ^ 2 + y ^ 2 - 2 * |y|) / (1 + x ^ 2 + y ^ 2) by field_simp,
          div_div_div_cancel_right₀ hs0.ne']
      rw [e] at this
      show |atanIm x |y| - _ - _| ≤ _
      rw [atanIm_eq_abs]
      simpa using this
    · have m := fun {v : AzBigExpFloat} {s : ℝ} (hv : v.toVal = some (s : EReal)) => toVal_neg_of_coe (toVal_exactMul_coe ht hv)
      have hN := h.absB.append ((ListV.scale ht h.dd).neg.append (ListV.cons (m h.aa) (ListV.cons (m h.bb) ListV.nil)))
      refine ⟨_, _, hN, hSR, ?_⟩
      field_simp
      ring

/-! ### The rounded parts -/

theorem irrational_invVal (k : InvKind) {q r : ℚ} (hk : InvOk k q r) : Irrational (invVal k q r) := by
  have habs : ∀ s : ℚ, |(s : ℝ)| = ((|s| : ℚ) : ℝ) := fun s => by push_cast; rfl
  cases k with
  | asinRe =>
    have h := irrational_arcsin_invBeta (a := q) (by have := hk.1; exact_mod_cast this) r
    unfold invVal
    dsimp only
    rcases abs_choice (invBeta (q : ℝ) r) with e | e <;> rw [e]
    · exact h
    · rw [Real.arcsin_neg]; exact h.neg
  | acosRe => exact irrational_arccos_invBeta q (by have := hk.2; exact_mod_cast this)
  | asinIm => exact irrational_arsinh_invDelta q (by have : (r : ℝ) ≠ 0 := hk; exact_mod_cast this)
  | atanRe =>
    unfold invVal
    dsimp only
    rw [habs]
    exact irrational_atanRe (abs_ne_zero.mpr (by have : (q : ℝ) ≠ 0 := hk; exact_mod_cast this)) r
  | atanIm =>
    unfold invVal
    dsimp only
    rw [habs]
    refine irrational_atanIm (abs_ne_zero.mpr (by have := hk.1; exact_mod_cast this)) ?_
    rw [sq_abs]
    exact hk.2.imp (fun h => by exact_mod_cast h) (fun h => by exact_mod_cast h)

theorem ListV.exists_rat {l : List AzBigExpFloat} {v : ℝ} (hl : ListV l v) : ∃ q : ℚ, v = q := by
  induction l generalizing v with
  | nil => exact ⟨0, by rw [← hl.2, realSum_nil, Rat.cast_zero]⟩
  | cons x l ih =>
    obtain ⟨q, hq⟩ := ih ⟨fun y hy => hl.1 y (List.mem_cons_of_mem _ hy), rfl⟩
    obtain ⟨u, hu⟩ := exists_rat_fval (hl.1 x List.mem_cons_self)
    exact ⟨u + q, by rw [← hl.2, realSum_cons, hq, hu, Rat.cast_add]⟩

theorem InvArgs.irrational (h : InvArgs a b ds x y D) (k : InvKind) (hk : InvOk k x y) : Irrational (invVal k x y) := by
  obtain ⟨u, hu⟩ := exists_rat_fval (isFinite_of_toVal_coe h.ha)
  obtain ⟨v, hv⟩ := exists_rat_fval (isFinite_of_toVal_coe h.hb)
  obtain ⟨s, hs⟩ := h.hd.exists_rat
  rw [fval_of_toVal_coe h.ha] at hu
  rw [fval_of_toVal_coe h.hb] at hv
  have hD := h.h0
  have ex : x = ((u / s : ℚ) : ℝ) := by push_cast; rw [← hu, ← hs]; field_simp
  have ey : y = ((v / s : ℚ) : ℝ) := by push_cast; rw [← hv, ← hs]; field_simp
  rw [ex, ey] at hk ⊢
  exact irrational_invVal k hk

theorem invLoop_exists (k : InvKind) (a b : AzBigExpFloat) (ds : List AzBigExpFloat) (h : ∃ x y D : ℝ, InvArgs a b ds x y D ∧ InvOk k x y) (p : ℕ)
    [NeZero p] (mode : RoundingMode) : ∃ f : ℕ,
      (roundingPossible (altApprox (invEncl k a b ds) (invAlt k a b ds p) p mode ((p + zivGuardBits) * 2 ^ f)).1
        (altApprox (invEncl k a b ds) (invAlt k a b ds p) p mode ((p + zivGuardBits) * 2 ^ f)).2 p mode).isSome = true := by
  obtain ⟨x, y, D, h, hk⟩ := h
  exact altLoop_exists (invEncl_eCv h k hk) (h.irrational k hk) _ p mode

/-- **`invVal k` at `a/d + (b/d) i`** for the sum `d` of `ds`, rounded to precision `p` with `mode`, and the comparison with the exact value. -/
def invPartRound (k : InvKind) (a b : AzBigExpFloat) (ds : List AzBigExpFloat) (h : ∃ x y D : ℝ, InvArgs a b ds x y D ∧ InvOk k x y) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  altLoop (invEncl k a b ds) (invAlt k a b ds p) p mode (invLoop_exists k a b ds h p mode)

/-- **The parts are correctly rounded.** -/
theorem invPartRound_eq (k : InvKind) (h : InvArgs a b ds x y D) (hk : InvOk k x y) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    invPartRound k a b ds ⟨x, y, D, h, hk⟩ p mode = roundVal p mode (some ((invVal k x y : ℝ) : EReal)) :=
  altLoop_eq (invEncl_eCv h k hk) (h.irrational k hk) (fun _ hW _ hq => invAlt_spec h k hk p hW hq) p mode

end AzBigExpFloat

end Azurite
