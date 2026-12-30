/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.AgmEncl
public import Azurite.AzComplexBigExpFloat.TrigRatParts
public import Azurite.AzComplexBigExpFloat.Equiv.InvTrig
public import Azurite.Theory.Transcendental.GudermannianComplex

@[expose] public section

/-!
# The parts of the complex Gudermannian function

`gdArgRound` and `gdLogRound` round `gdArg x y = arg (cos y + i sinh x)` for `x > 0` and `gdLog x y = artanh (sin y/cosh x)` for `y ≠ 0` correctly
(`gdArgRound_eq`, `gdLogRound_eq`), from enclosures of the hyperbolic and trigonometric functions at rational `x` and `y`.  Both values are
irrational (`Theory/Transcendental/GudermannianComplex.lean`), so the loops end without fuel.  At each precision several brackets are tried:

* `gdArgE`: `arctan (sinh x/cos y)` or `π − arctan (sinh x/|cos y|)`, and `gdLogE`: `ln ((cosh x + sin y)/(cosh x − sin y))/2`.  Their
  absolute errors are small, so these brackets decide in the end.
* `atanSmall`, `atanhSmall`: `v − v³ < arctan v < v` and `v < artanh v < v + v³` for a small quotient `v > 0`, with small relative errors.
* `gdArgTiny`, `gdLogTiny`: if `x` and `y` are both small, the values are extremely close to the short numbers `x` and `y`.  The differences are
  `arctan` and `artanh` of quotients (`gdArg_sub`, `gdLog_sub`) with the numerators `(sinh x − x) − (sin x − x) − sinh x (1 − cos x) +
  sin x (1 − cos y)` and `(sin y − y) − (sinh y − y) + sin y (cosh y − 1) − sinh y (cosh x − 1)`.  They are about `x (3y² − x²)/6` and
  `y (y² − 3x²)/6`, and never cancel for short numbers of extreme exponents, since `√3` is irrational.
* `gdArgFar`: for `x ≥ W` the value is `π/2` up to `2^(−W)`, and no exponential is computed.
-/

namespace Azurite.AzBigExpFloat

open Filter Topology AzComplexBigExpFloat

/-! ### The arctangent -/

/-- `atanOfEncl` for one enclosure. -/
theorem atanOfEncl_width {q : Encl} {x lo hi : ℝ} (hlo : q.1.toVal = some (lo : EReal)) (hhi : q.2.toVal = some (hi : EReal)) (p : 0 < lo)
    (a : lo ≤ x) (b : x ≤ hi) {w : ℕ} (hw : 64 ≤ w) : IsEnclW (atanOfEncl (fun _ => q) w) (Real.arctan x)
      (((1 / 2 : ℝ) ^ w + 2 * (hi - lo)) + 2 * (2 + 1 + 2 * (hi - lo)) * (1 / 2 : ℝ) ^ w) := by
  have hx : 0 < x := by linarith
  have : NeZero w := ⟨by omega⟩
  have hu1 := half_pow_le hw
  have hu0 : (0 : ℝ) < (1 / 2) ^ w := by positivity
  have hε0 : 0 ≤ hi - lo := by linarith
  unfold atanOfEncl
  dsimp only
  by_cases hc : le q.2 (powerOf2 (AzInt.ofInt (-w))) = true
  · rw [ite_eq_left hc]
    have h1 := (le_eq_true_iff hhi (toVal_powerOf2 _)).mp hc
    rw [AzInt.toInt_ofInt, zpow_neg, zpow_natCast, ← inv_pow, ← one_div] at h1
    have h2 := Real.arctan_le_self hx.le
    have h3 : 0 ≤ 2 * (2 + 1 + 2 * (hi - lo)) * (1 / 2 : ℝ) ^ w := by positivity
    exact ⟨0, hi, by rw [toVal_zero, EReal.coe_zero], hhi, (Real.arctan_pos.mpr hx).le, by linarith, by linarith⟩
  rw [ite_eq_right hc]
  have hf : fval q.1 = lo := fval_of_toVal_coe hlo
  have hn : q.1.isNormal = true := (isNormal_iff_isFinite_ne_zero _).mpr ⟨isFinite_of_toVal_coe hlo, fun h0 => by
    rw [h0] at hf; exact p.ne hf⟩
  have hb := abs_fval_bounds hn
  rw [hf] at hb
  obtain ⟨l, u, hl, hu, t1, t2, t3⟩ := atanBracket_spec hlo p.ne' hb.1 hb.2 w
  rw [abs_of_pos p] at t1 t2
  obtain ⟨d, hd, d1, d2⟩ := subCeiling_abs hhi hlo w
  rw [abs_of_nonneg (by linarith)] at d2
  obtain ⟨r, hr, r1, r2⟩ := addCeiling_abs hu hd w
  have e1 := Real.arctan_mono a
  have e2 := arctan_sub_arctan_le a
  have e3 := Real.arctan_lt_pi_div_two lo
  have e4 := Real.arctan_pos.mpr p
  have e5 := Real.pi_lt_d2
  have hd' : d ≤ 2 * (hi - lo) := by nlinarith
  have hs : |u + d| ≤ 2 + 1 + 2 * (hi - lo) := by
    rw [abs_le]; constructor <;> linarith
  have hs' := mul_le_mul_of_nonneg_right hs hu0.le
  exact ⟨l, r, hl, hr, t1.trans e1, by linarith, by linarith⟩

theorem atanOfEncl_isEncl {q : Encl} {x : ℝ} (h : IsEnclPos q x) {w : ℕ} (hw : 64 ≤ w) :
    IsEncl (atanOfEncl (fun _ => q) w) (Real.arctan x) := by
  obtain ⟨lo, hi, hlo, hhi, p, a, b⟩ := h
  exact isEncl_of_isEnclW (atanOfEncl_width hlo hhi p a b hw)

theorem Ev.atan {A : ℕ → Encl} {x : ℝ} (hA : Ev A x) (hx : 0 < x) : Ev (fun w => atanOfEncl (fun _ => A w) w) (Real.arctan x) := by
  refine Ev.of_eventually fun δ hδ => ?_
  have hη : 0 < min (x / 2) (min 1 (δ / 4)) := by positivity
  have t : Tendsto (fun w : ℕ => 11 * (1 / 2 : ℝ) ^ w) atTop (𝓝 0) := by simpa using tendsto_half_pow.const_mul 11
  filter_upwards [hA.eventually hη, eventually_ge_atTop 64, t.eventually (gt_mem_nhds (half_pos hδ))] with w ⟨lo, hi, h1, h2, h3, h4, h5⟩ hw h6
  have m1 := min_le_left (x / 2) (min 1 (δ / 4))
  have m2 := (min_le_right (x / 2) (min 1 (δ / 4))).trans (min_le_left _ _)
  have m3 := (min_le_right (x / 2) (min 1 (δ / 4))).trans (min_le_right _ _)
  obtain ⟨l, u, k1, k2, k3, k4, k5⟩ := atanOfEncl_width h1 h2 (by linarith) h3 h4 hw
  refine ⟨l, u, k1, k2, k3, k4, k5.trans ?_⟩
  have hu0 : (0 : ℝ) < (1 / 2) ^ w := by positivity
  nlinarith

/-! ### The main brackets -/

/-- `gdArg x y`, from enclosures of `sinh x > 0` and `cos y`. -/
def gdArgE (s c : Encl) (W : ℕ) : Option Encl :=
  if lt zero c.1 then
    let q := divE W s c
    if lt zero q.1 then some (atanOfEncl (fun _ => q) W) else none
  else if lt c.2 zero then
    let q := divE W s (negE c)
    if lt zero q.1 then some (subE W (piBracket W) (atanOfEncl (fun _ => q) W)) else none
  else none

/-- `gdLog x y`, from enclosures of `cosh x` and `sin y`. -/
def gdLogE (c s : Encl) (W : ℕ) : Option Encl :=
  let d := subE W c s
  if lt zero d.1 then
    let q := divE W (addE W c s) d
    if lt zero q.1 then some (Encl.half (lnOfEncl q W)) else none
  else none

theorem divE_isEncl {W : ℕ} (hW : 64 ≤ W) {p q : Encl} {x y : ℝ} (hp : IsEncl p x) (hq : IsEnclPos q y) : IsEncl (divE W p q) (x / y) :=
  divEncl_isEncl (A := fun _ => p) (B := fun _ => q) hW hp hq

theorem negE_isEncl {q : Encl} {x : ℝ} (h : IsEncl q x) : IsEncl (negE q) (-x) := isEncl_neg h

theorem isEncl_lt_zero {q : Encl} {x : ℝ} (h : IsEncl q x) (h0 : lt q.2 zero = true) : x < 0 := by
  obtain ⟨l, u, -, hu, -, h2⟩ := h
  linarith [(lt_eq_true_iff hu toVal_zero_real).mp h0]

theorem IsEnclPos.pos {q : Encl} {x : ℝ} (h : IsEnclPos q x) : 0 < x := by
  obtain ⟨l, u, -, -, h0, h1, -⟩ := h; linarith

theorem gdArgE_spec {s c : Encl} {x y : ℝ} (hx : 0 < x) (hs : IsEncl s (Real.sinh x)) (hc : IsEncl c (Real.cos y)) {W : ℕ} (hW : 64 ≤ W)
    {E : Encl} (h : gdArgE s c W = some E) : IsEncl E (gdArg x y) := by
  unfold gdArgE at h
  dsimp only at h
  split_ifs at h with h1 h2 h3 h4
  · obtain rfl := Option.some.inj h
    have hc' := isEnclPos_of_lt' hc h1
    rw [gdArg_of_cos_pos hc'.pos]
    exact atanOfEncl_isEncl (isEnclPos_of_lt' (divE_isEncl hW hs hc') h2) hW
  · obtain rfl := Option.some.inj h
    have hn := isEncl_lt_zero hc h3
    rw [gdArg_of_cos_neg hx hn]
    have hc' : IsEnclPos (negE c) (-Real.cos y) := by
      obtain ⟨l, u, hl, hu, k1, k2⟩ := hc
      exact ⟨-u, -l, toVal_neg_of_coe hu, toVal_neg_of_coe hl, by linarith [(lt_eq_true_iff hu toVal_zero_real).mp h3], by linarith, by linarith⟩
    exact subE_isEncl hW (isEncl_of_eCv piBracket_eCv hW) (atanOfEncl_isEncl (isEnclPos_of_lt' (divE_isEncl hW hs hc') h4) hW)

theorem gdLogE_spec {s c : Encl} {x y : ℝ} (hc : IsEncl c (Real.cosh x)) (hs : IsEncl s (Real.sin y)) {W : ℕ} (hW : 64 ≤ W)
    {E : Encl} (h : gdLogE c s W = some E) : IsEncl E (gdLog x y) := by
  unfold gdLogE at h
  dsimp only at h
  split_ifs at h with h1 h2
  obtain rfl := Option.some.inj h
  have hd := isEnclPos_of_lt' (subE_isEncl hW hc hs) h1
  exact half_isEncl (lnOfEncl_pos (isEnclPos_of_lt' (divE_isEncl hW (addE_isEncl hW hc hs) hd) h2) hW)

theorem gdArgE_ev {S C : ℕ → Encl} {x y : ℝ} (hx : 0 < x) (hS : Ev S (Real.sinh x)) (hC : Ev C (Real.cos y)) (hy : Real.cos y ≠ 0) :
    ∃ M : ℕ → Encl, Ev M (gdArg x y) ∧ ∀ᶠ W in atTop, gdArgE (S W) (C W) W = some (M W) := by
  have hs := Real.sinh_pos_iff.mpr hx
  rcases lt_or_gt_of_ne hy with h | h
  · have hq := hS.divE hC.negE (neg_pos.mpr h)
    have hq0 := div_pos hs (neg_pos.mpr h)
    rw [gdArg_of_cos_neg hx h]
    refine ⟨_, piBracket_eCv.ev.subE (hq.atan hq0), ?_⟩
    · filter_upwards [hC.zero_lt h, hq.lt_zero hq0, eventually_ge_atTop 64, hC.eventually (half_pos (neg_pos.mpr h))]
        with W h1 h2 hW ⟨l, u, k1, k2, k3, k4, k5⟩
      unfold gdArgE
      dsimp only
      rw [ite_eq_right (fun h' => by have := (lt_eq_true_iff toVal_zero_real k1).mp h'; linarith), ite_eq_left h1, ite_eq_left h2]
  · have hq := hS.divE hC h
    have hq0 := div_pos hs h
    rw [gdArg_of_cos_pos h]
    refine ⟨_, hq.atan hq0, ?_⟩
    · filter_upwards [hC.lt_zero h, hq.lt_zero hq0] with W h1 h2
      unfold gdArgE
      dsimp only
      rw [ite_eq_left h1, ite_eq_left h2]

theorem gdLogE_ev {S C : ℕ → Encl} {x y : ℝ} (hC : Ev C (Real.cosh x)) (hS : Ev S (Real.sin y)) (h : x ≠ 0 ∨ Real.cos y ≠ 0) :
    ∃ M : ℕ → Encl, Ev M (gdLog x y) ∧ ∀ᶠ W in atTop, gdLogE (C W) (S W) W = some (M W) := by
  obtain ⟨p1, p2⟩ := gd_pos h
  have hd := hC.subE hS
  have hq := (hC.addE hS).divE hd p2
  refine ⟨_, (hq.ln (div_pos p1 p2)).half, ?_⟩
  filter_upwards [hd.lt_zero p2, hq.lt_zero (div_pos p1 p2)] with W h1 h2
  unfold gdLogE
  dsimp only
  rw [ite_eq_left h1, ite_eq_left h2]

/-! ### Small quotients -/

/-- `x³`. -/
def cube (x : AzBigExpFloat) : AzBigExpFloat := exactMul x (exactMul x x)

theorem toVal_cube {x : AzBigExpFloat} {v : ℝ} (h : x.toVal = some (v : EReal)) : (cube x).toVal = some ((v ^ 3 : ℝ) : EReal) := by
  have := toVal_exactMul_coe h (toVal_exactMul_coe h h)
  rwa [show v * (v * v) = v ^ 3 by ring] at this

/-- `arctan` of a small number. -/
def atanSmall (q : Encl) (W : ℕ) : Encl :=
  (if lt zero q.1 then (subPrecRound q.1 (cube q.1) W .Floor).1 else q.1,
    if lt q.2 zero then (subPrecRound q.2 (cube q.2) W .Ceiling).1 else q.2)

theorem atanSmall_isEncl {q : Encl} {v : ℝ} (h : IsEncl q v) {W : ℕ} (hW : 64 ≤ W) : IsEncl (atanSmall q W) (Real.arctan v) := by
  have : NeZero W := ⟨by omega⟩
  obtain ⟨l, u, hl, hu, h1, h2⟩ := h
  have a1 := Real.arctan_mono h1
  have a2 := Real.arctan_mono h2
  have key : ∀ t : ℝ, 0 ≤ t → t - t ^ 3 ≤ Real.arctan t := fun t ht => by
    have := sub_cube_div_three_le_arctan ht
    have h3 : 0 ≤ t ^ 3 := by positivity
    linarith
  have low : ∃ l' : ℝ, (atanSmall q W).1.toVal = some (l' : EReal) ∧ l' ≤ Real.arctan v := by
    unfold atanSmall
    dsimp only
    split_ifs with hc
    · have h0 := (lt_eq_true_iff toVal_zero_real hl).mp hc
      obtain ⟨r, hr, r1, -⟩ := subFloor_abs hl (toVal_cube hl) W
      exact ⟨r, hr, by linarith [key l h0.le]⟩
    · have h0 : l ≤ 0 := not_lt.mp fun h => hc ((lt_eq_true_iff toVal_zero_real hl).mpr h)
      refine ⟨l, hl, ?_⟩
      have := Real.arctan_le_self (neg_nonneg.mpr h0)
      rw [Real.arctan_neg] at this
      linarith
  have high : ∃ u' : ℝ, (atanSmall q W).2.toVal = some (u' : EReal) ∧ Real.arctan v ≤ u' := by
    unfold atanSmall
    dsimp only
    split_ifs with hc
    · have h0 := (lt_eq_true_iff hu toVal_zero_real).mp hc
      obtain ⟨r, hr, r1, -⟩ := subCeiling_abs hu (toVal_cube hu) W
      have := key (-u) (by linarith)
      rw [Real.arctan_neg] at this
      exact ⟨r, hr, by nlinarith⟩
    · have h0 : 0 ≤ u := not_lt.mp fun h => hc ((lt_eq_true_iff hu toVal_zero_real).mpr h)
      exact ⟨u, hu, a2.trans (Real.arctan_le_self h0)⟩
  obtain ⟨l', k1, k2⟩ := low
  obtain ⟨u', k3, k4⟩ := high
  exact ⟨l', u', k1, k3, k2, k4⟩

/-- `1/16`. -/
def sixteenth : AzBigExpFloat := powerOf2 (AzInt.ofInt (-4))

theorem toVal_sixteenth : sixteenth.toVal = some ((1 / 16 : ℝ) : EReal) := by
  unfold sixteenth
  rw [toVal_powerOf2, AzInt.toInt_ofInt]; norm_num

/-- `artanh` of a number between `±1/16`. -/
def atanhSmall (q : Encl) (W : ℕ) : Option Encl :=
  if le (-sixteenth) q.1 && le q.2 sixteenth then
    some (if lt q.1 zero then (addPrecRound q.1 (cube q.1) W .Floor).1 else q.1,
      if lt zero q.2 then (addPrecRound q.2 (cube q.2) W .Ceiling).1 else q.2)
  else none

theorem log_quot_bounds {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 8) :
    v ≤ Real.log ((1 + v) / (1 - v)) / 2 ∧ Real.log ((1 + v) / (1 - v)) / 2 ≤ v + v ^ 3 := by
  have h := abs_quarter_log_sub_le (q := v / 2) (by linarith) (by linarith)
  rw [mul_div_cancel₀ _ two_ne_zero] at h
  obtain ⟨a, b⟩ := abs_le.mp h
  have h3 : 0 ≤ v ^ 3 := by positivity
  have h5 : v ^ 5 ≤ v ^ 3 / 64 := by
    have : v ^ 5 = v ^ 3 * v ^ 2 := by ring
    rw [this]
    have : v ^ 2 ≤ 1 / 64 := by nlinarith
    nlinarith
  have e3 : (v / 2) ^ 3 = v ^ 3 / 8 := by ring
  have e5 : (v / 2) ^ 5 = v ^ 5 / 32 := by ring
  rw [e3, e5] at a b
  constructor <;> linarith

theorem log_quot_neg (v : ℝ) : Real.log ((1 + -v) / (1 - -v)) / 2 = -(Real.log ((1 + v) / (1 - v)) / 2) := by
  rw [sub_neg_eq_add, ← sub_eq_add_neg, show (1 - v) / (1 + v) = ((1 + v) / (1 - v))⁻¹ from (inv_div _ _).symm, Real.log_inv, neg_div]

theorem atanhSmall_isEncl {q E : Encl} {v : ℝ} (h : IsEncl q v) {W : ℕ} (hW : 64 ≤ W) (hE : atanhSmall q W = some E) :
    IsEncl E (Real.log ((1 + v) / (1 - v)) / 2) := by
  have : NeZero W := ⟨by omega⟩
  obtain ⟨l, u, hl, hu, h1, h2⟩ := h
  unfold atanhSmall at hE
  by_cases hc : (le (-sixteenth) q.1 && le q.2 sixteenth) = true
  swap
  · rw [ite_eq_right hc] at hE; exact absurd hE (by simp)
  rw [ite_eq_left hc] at hE
  obtain rfl := Option.some.inj hE
  rw [Bool.and_eq_true, le_eq_true_iff (toVal_neg_of_coe toVal_sixteenth) hl, le_eq_true_iff hu toVal_sixteenth] at hc
  obtain ⟨c1, c2⟩ := hc
  set L := Real.log ((1 + v) / (1 - v)) / 2 with hL
  have pos := fun (h0 : 0 ≤ v) => log_quot_bounds h0 (by linarith)
  have neg := fun (h0 : v ≤ 0) => by
    have := log_quot_bounds (v := -v) (by linarith) (by linarith)
    rw [log_quot_neg] at this; exact this
  have low : ∃ l' : ℝ, (if lt q.1 zero then (addPrecRound q.1 (cube q.1) W .Floor).1 else q.1).toVal = some (l' : EReal) ∧ l' ≤ L := by
    split_ifs with hc
    · have h0 := (lt_eq_true_iff hl toVal_zero_real).mp hc
      obtain ⟨r, hr, r1, -⟩ := addFloor_abs hl (toVal_cube hl) W
      refine ⟨r, hr, r1.trans ?_⟩
      rcases le_total 0 v with h3 | h3
      · have : l ^ 3 ≤ 0 := by nlinarith [sq_nonneg l]
        linarith [(pos h3).1]
      · have : l ^ 3 ≤ v ^ 3 := (Odd.strictMono_pow (by decide)).monotone h1
        have := (neg h3).2
        nlinarith
    · have h0 : 0 ≤ l := not_lt.mp fun h => hc ((lt_eq_true_iff hl toVal_zero_real).mpr h)
      exact ⟨l, hl, h1.trans (pos (h0.trans h1)).1⟩
  have high : ∃ u' : ℝ, (if lt zero q.2 then (addPrecRound q.2 (cube q.2) W .Ceiling).1 else q.2).toVal = some (u' : EReal) ∧ L ≤ u' := by
    split_ifs with hc
    · have h0 := (lt_eq_true_iff toVal_zero_real hu).mp hc
      obtain ⟨r, hr, r1, -⟩ := addCeiling_abs hu (toVal_cube hu) W
      refine ⟨r, hr, le_trans ?_ r1⟩
      rcases le_total 0 v with h3 | h3
      · have : v ^ 3 ≤ u ^ 3 := (Odd.strictMono_pow (by decide)).monotone h2
        linarith [(pos h3).2]
      · have : 0 ≤ u ^ 3 := by positivity
        linarith [(neg h3).1]
    · have h0 : u ≤ 0 := not_lt.mp fun h => hc ((lt_eq_true_iff toVal_zero_real hu).mpr h)
      exact ⟨u, hu, by linarith [(neg (h2.trans h0)).1]⟩
  obtain ⟨l', k1, k2⟩ := low
  obtain ⟨u', k3, k4⟩ := high
  exact ⟨l', u', k1, k3, k2, k4⟩

/-- `gdArg x y` with a small relative error, if it is small. -/
def gdArgSmallE (s c : Encl) (W : ℕ) : Option Encl :=
  if lt zero c.1 then
    let q := divE W s c
    if le q.2 sixteenth then some (atanSmall q W) else none
  else none

/-- `gdLog x y` with a small relative error, if it is small. -/
def gdLogSmallE (c s : Encl) (W : ℕ) : Option Encl := if lt zero c.1 then atanhSmall (divE W s c) W else none

theorem gdArgSmallE_spec {s c : Encl} {x y : ℝ} (hs : IsEncl s (Real.sinh x)) (hc : IsEncl c (Real.cos y)) {W : ℕ} (hW : 64 ≤ W)
    {E : Encl} (h : gdArgSmallE s c W = some E) : IsEncl E (gdArg x y) := by
  unfold gdArgSmallE at h
  dsimp only at h
  split_ifs at h with h1 h2
  obtain rfl := Option.some.inj h
  have hc' := isEnclPos_of_lt' hc h1
  rw [gdArg_of_cos_pos hc'.pos]
  exact atanSmall_isEncl (divE_isEncl hW hs hc') hW

theorem gdLogSmallE_spec {s c : Encl} {x y : ℝ} (hc : IsEncl c (Real.cosh x)) (hs : IsEncl s (Real.sin y)) {W : ℕ} (hW : 64 ≤ W)
    {E : Encl} (h : gdLogSmallE c s W = some E) : IsEncl E (gdLog x y) := by
  unfold gdLogSmallE at h
  split_ifs at h with h1
  rw [gdLog_eq]
  exact atanhSmall_isEncl (divE_isEncl hW hs (isEnclPos_of_lt' hc h1)) hW h

/-! ### Small numbers -/

/-- `1 − cos x = 2 sin² (x/2)`, accurate for a tiny `x`. -/
def oneSubCosE (x : AzBigExpFloat) (W : ℕ) : Encl :=
  if x.isZero then ptEncl zero
  else
    let s := sinEncl (x <<< AzInt.ofInt (-1)) W
    let t := enclMulAny W s s
    addE W t t

theorem oneSubCosE_isEncl {x : AzBigExpFloat} (hx : x.isFinite = true) {W : ℕ} (hW : 64 ≤ W) :
    IsEncl (oneSubCosE x W) (1 - Real.cos (fval x)) := by
  unfold oneSubCosE
  split_ifs with h0
  · rw [fval_isZero h0, show fval .zero = 0 from rfl, Real.cos_zero, sub_self]
    exact ptEncl_spec toVal_zero_real
  · have hh := toVal_shiftLeft_of_toVal (toVal_of_isFinite hx) (AzInt.ofInt (-1))
    rw [AzInt.toInt_ofInt, zpow_neg, zpow_one, ← div_eq_mul_inv] at hh
    have hx0 : fval x ≠ 0 := fval_normal_ne_zero (isNormal_of_finite hx (by simpa using h0))
    have hn : (x <<< AzInt.ofInt (-1)).isNormal = true := (isNormal_iff_isFinite_ne_zero _).mpr ⟨isFinite_of_toVal_coe hh, fun h => by
      rw [h, toVal_zero_real, Option.some.injEq, EReal.coe_eq_coe_iff] at hh
      exact hx0 (by linarith)⟩
    have hs := isEncl_of_eCv (sinEncl_eCv hn) hW
    rw [fval_of_toVal_coe hh] at hs
    have ht := enclMulAny_spec hs hs (W := W) (by omega)
    have := addE_isEncl hW ht ht
    dsimp only
    refine (congrArg (IsEncl _) ?_).mp this
    have e : fval x = 2 * (fval x / 2) := by ring
    conv_rhs => rw [e, Real.cos_two_mul]
    have := Real.sin_sq_add_cos_sq (fval x / 2)
    linear_combination 2 * this

/-- `gdArg x y − x` for a small `x > 0` and a small `y`. -/
def gdArgTinyE (x y : AzBigExpFloat) (W : ℕ) : Option Encl :=
  if le x sixteenth && le y.abs sixteenth then
    let sh := hypEncl true x W
    let sn := sinEncl x W
    let u := oneSubCosE x W
    let v := oneSubCosE y W
    let n := addE W (subE W (subE W (sinhSubEncl x W) (sinSubEncl x W)) (enclMulAny W sh u)) (enclMulAny W sn v)
    let o := ptEncl one
    let d := addE W (enclMulAny W (subE W o u) (subE W o v)) (enclMulAny W sh sn)
    if lt zero d.1 then some (atanSmall (divE W n d) W) else none
  else none

theorem gdArgTinyE_spec {x y : AzBigExpFloat} (hx : x.isNormal = true) (hx0 : 0 < fval x) (hy : y.isFinite = true) {W : ℕ} (hW : 64 ≤ W)
    {E : Encl} (h : gdArgTinyE x y W = some E) : IsEncl E (gdArg (fval x) (fval y) - fval x) := by
  have hxf := ((isNormal_iff_isFinite_ne_zero x).mp hx).1
  have h0 : W ≠ 0 := by omega
  unfold gdArgTinyE at h
  dsimp only at h
  split_ifs at h with h1 h2
  obtain rfl := Option.some.inj h
  rw [Bool.and_eq_true, le_eq_true_iff (toVal_of_isFinite hxf) toVal_sixteenth, le_eq_true_iff (toVal_abs_of_isFinite hy) toVal_sixteenth] at h1
  obtain ⟨c1, c2⟩ := h1
  have hsh := isEncl_of_eCv (hypEncl_eCv true hxf) hW
  simp only [↓reduceIte] at hsh
  have hsn := isEncl_of_eCv (sinEncl_eCv hx) hW
  have hu := oneSubCosE_isEncl hxf hW
  have hv := oneSubCosE_isEncl hy hW
  have ho := ptEncl_spec toVal_one'
  have hn := addE_isEncl hW (subE_isEncl hW (subE_isEncl hW (isEncl_of_eCv (sinhSubEncl_eCv hxf) hW) (isEncl_of_eCv (sinSubEncl_eCv hx) hW))
    (enclMulAny_spec hsh hu h0)) (enclMulAny_spec hsn hv h0)
  have hd := isEnclPos_of_lt' (addE_isEncl hW (enclMulAny_spec (subE_isEncl hW ho hu) (subE_isEncl hW ho hv) h0) (enclMulAny_spec hsh hsn h0)) h2
  have hpi := Real.pi_gt_three
  obtain ⟨c3, c4⟩ := abs_le.mp c2
  rw [gdArg_sub hx0 (by linarith) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)]
  refine (congrArg (IsEncl _) (congrArg Real.arctan (congrArg₂ (· / ·) ?_ ?_))).mp (atanSmall_isEncl (divE_isEncl hW hn hd) hW) <;> ring

/-- `gdLog x y − y` for a small `x` and a small `y`. -/
def gdLogTinyE (x y : AzBigExpFloat) (W : ℕ) : Option Encl :=
  if le x.abs sixteenth && le y.abs sixteenth then
    let sh := hypEncl true y W
    let sn := sinEncl y W
    let u := coshM1Encl y W
    let v := coshM1Encl x W
    let n := subE W (addE W (subE W (sinSubEncl y W) (sinhSubEncl y W)) (enclMulAny W sn u)) (enclMulAny W sh v)
    let o := ptEncl one
    let d := subE W (enclMulAny W (addE W o v) (addE W o u)) (enclMulAny W sn sh)
    if lt zero d.1 then atanhSmall (divE W n d) W else none
  else none

theorem gdLogTinyE_spec {x y : AzBigExpFloat} (hx : x.isFinite = true) (hy : y.isNormal = true) (hc : fval x ≠ 0 ∨ Real.cos (fval y) ≠ 0)
    {W : ℕ} (hW : 64 ≤ W) {E : Encl} (h : gdLogTinyE x y W = some E) : IsEncl E (gdLog (fval x) (fval y) - fval y) := by
  have hyf := ((isNormal_iff_isFinite_ne_zero y).mp hy).1
  have h0 : W ≠ 0 := by omega
  unfold gdLogTinyE at h
  dsimp only at h
  split_ifs at h with h1 h2
  have hsh := isEncl_of_eCv (hypEncl_eCv true hyf) hW
  simp only [↓reduceIte] at hsh
  have hsn := isEncl_of_eCv (sinEncl_eCv hy) hW
  have hu := isEncl_of_eCv (coshM1Encl_eCv hyf) hW
  have hv := isEncl_of_eCv (coshM1Encl_eCv hx) hW
  have ho := ptEncl_spec toVal_one'
  have hn := subE_isEncl hW (addE_isEncl hW (subE_isEncl hW (isEncl_of_eCv (sinSubEncl_eCv hy) hW) (isEncl_of_eCv (sinhSubEncl_eCv hyf) hW))
    (enclMulAny_spec hsn hu h0)) (enclMulAny_spec hsh hv h0)
  have hd := isEnclPos_of_lt' (subE_isEncl hW (enclMulAny_spec (addE_isEncl hW ho hv) (addE_isEncl hW ho hu) h0) (enclMulAny_spec hsn hsh h0)) h2
  have ed : (1 + (Real.cosh (fval x) - 1)) * (1 + (Real.cosh (fval y) - 1)) - Real.sin (fval y) * Real.sinh (fval y)
      = Real.cosh (fval x) * Real.cosh (fval y) - Real.sin (fval y) * Real.sinh (fval y) := by ring
  have hd0 := hd.pos
  rw [ed] at hd0 hd
  rw [(gdLog_sub hc hd0).2]
  have := divE_isEncl hW hn hd
  rw [show Real.sin (fval y) - fval y - (Real.sinh (fval y) - fval y) + Real.sin (fval y) * (Real.cosh (fval y) - 1)
    - Real.sinh (fval y) * (Real.cosh (fval x) - 1) = Real.sin (fval y) * Real.cosh (fval y) - Real.sinh (fval y) * Real.cosh (fval x) by ring] at this
  exact atanhSmall_isEncl this hW h

/-! ### Large numbers -/

/-- `π/2 ± 2^(−W)`. -/
def gdArgFar (W : ℕ) : Encl :=
  let u := powerOf2 (AzInt.ofInt (-W))
  addE W (Encl.half (piBracket W)) (-u, u)

theorem gdArgFar_isEncl {x : ℝ} {W : ℕ} (hW : 64 ≤ W) (h : (W : ℝ) ≤ x) (y : ℝ) : IsEncl (gdArgFar W) (gdArg x y) := by
  have hW' : (64 : ℝ) ≤ W := by exact_mod_cast hW
  have hx : 0 < x := by linarith
  have hu := toVal_powerOf2 (AzInt.ofInt (-W))
  rw [AzInt.toInt_ofInt] at hu
  have hs : (2 : ℝ) ^ W ≤ Real.sinh x := by
    have h1 : Real.exp (W : ℝ) ≤ Real.exp x := Real.exp_le_exp.mpr h
    have h2 : Real.exp (W : ℝ) = Real.exp 1 ^ W := by rw [← Real.exp_natCast_mul, mul_one]
    have h3 : (2 : ℝ) ^ (W - 4) ≤ Real.exp 1 ^ (W - 4) := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
    have h4 : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
    have h5 : Real.exp 1 ^ W = Real.exp 1 ^ 4 * Real.exp 1 ^ (W - 4) := by rw [← pow_add]; congr 1; omega
    have h6 : (2 : ℝ) ^ W = 16 * 2 ^ (W - 4) := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega
    have h7 : (1 : ℝ) ≤ 2 ^ (W - 4) := one_le_pow₀ (by norm_num)
    have h8 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h9 := mul_le_mul h4 h3 (by positivity) (by positivity)
    rw [Real.sinh_eq, h6]
    rw [h2, h5] at h1
    have h10 := mul_le_mul_of_nonneg_right (show (53 : ℝ) ≤ 2.7 ^ 4 by norm_num) (show (0 : ℝ) ≤ 2 ^ (W - 4) by linarith)
    linarith
  have hb := (abs_gdArg_sub_le hx y).trans (one_div_le_one_div_of_le (by positivity) hs)
  have e : (2 : ℝ) ^ (-(W : ℤ)) = 1 / 2 ^ W := by rw [zpow_neg, zpow_natCast, one_div]
  rw [e] at hu
  obtain ⟨b1, b2⟩ := abs_le.mp hb
  have := addE_isEncl hW (half_isEncl (isEncl_of_eCv piBracket_eCv hW))
    (⟨_, _, toVal_neg_of_coe hu, hu, b1, b2⟩ : IsEncl (-powerOf2 (AzInt.ofInt (-W)), powerOf2 (AzInt.ofInt (-W))) (gdArg x y - Real.pi / 2))
  rwa [add_sub_cancel] at this

/-! ### The loops -/

/-- The brackets of `gdArg x y`; `xl` is a float up to `x`, and `t` is `x` itself, if it is a float, with `y`. -/
def gdArgApprox (S C : ℕ → Encl) (xl : AzBigExpFloat) (t : Option (AzBigExpFloat × AzBigExpFloat)) (p : ℕ) (mode : RoundingMode) (W : ℕ) :
    Roundable × Roundable :=
  if le (.ofAzNat (AzNat.ofNat W)) xl then listApprox [] (fun _ => gdArgFar W) W
  else
    let s := S W
    let c := C W
    firstBracket p mode [fun _ => (gdArgE s c W).map fun E => listApprox [] (fun _ => E) W,
      fun _ => (gdArgSmallE s c W).map fun E => listApprox [] (fun _ => E) W,
      fun _ => t.bind fun t => (gdArgTinyE t.1 t.2 W).map fun E => listApprox [t.1] (fun _ => E) W]

/-- The brackets of `gdLog x y`; `t` consists of `x` and `y`, if these are floats. -/
def gdLogApprox (C S : ℕ → Encl) (t : Option (AzBigExpFloat × AzBigExpFloat)) (p : ℕ) (mode : RoundingMode) (W : ℕ) : Roundable × Roundable :=
  let c := C W
  let s := S W
  firstBracket p mode [fun _ => (gdLogE c s W).map fun E => listApprox [] (fun _ => E) W,
    fun _ => (gdLogSmallE c s W).map fun E => listApprox [] (fun _ => E) W,
    fun _ => t.bind fun t => (gdLogTinyE t.1 t.2 W).map fun E => listApprox [t.2] (fun _ => E) W]

/-- What is known about the enclosures for `gdArg x y`. -/
structure GdArgData (S C : ℕ → Encl) (xl : AzBigExpFloat) (t : Option (AzBigExpFloat × AzBigExpFloat)) (x y : ℚ) : Prop where
  hx : 0 < x
  hS : ECv S (Real.sinh x)
  hC : ECv C (Real.cos y)
  hl : ∃ l : ℝ, xl.toVal = some (l : EReal) ∧ l ≤ x
  ht : ∀ s, t = some s → s.1.isNormal = true ∧ s.2.isFinite = true ∧ fval s.1 = x ∧ fval s.2 = y

/-- What is known about the enclosures for `gdLog x y`. -/
structure GdLogData (C S : ℕ → Encl) (t : Option (AzBigExpFloat × AzBigExpFloat)) (x y : ℚ) : Prop where
  hy : y ≠ 0
  hC : ECv C (Real.cosh x)
  hS : ECv S (Real.sin y)
  ht : ∀ s, t = some s → s.1.isFinite = true ∧ s.2.isNormal = true ∧ fval s.1 = x ∧ fval s.2 = y

variable {S C : ℕ → Encl} {xl : AzBigExpFloat} {t : Option (AzBigExpFloat × AzBigExpFloat)} {x y : ℚ} (p : ℕ) [NeZero p] (mode : RoundingMode)

theorem isBracket_encl {W : ℕ} (hW : 64 ≤ W) {o : Option Encl} {v : ℝ} (h : ∀ E, o = some E → IsEncl E v) {q : Roundable × Roundable}
    (hq : (o.map fun E => listApprox [] (fun _ => E) W) = some q) : IsBracket q v := by
  obtain ⟨E, hE, rfl⟩ := Option.map_eq_some_iff.mp hq
  exact isBracket_listApprox_nil hW (h E hE)

omit [NeZero p] in
theorem gdArgApprox_spec (h : GdArgData S C xl t x y) {W : ℕ} (hW : 64 ≤ W)
    (hs : (roundingPossible (gdArgApprox S C xl t p mode W).1 (gdArgApprox S C xl t p mode W).2 p mode).isSome = true) :
    IsBracket (gdArgApprox S C xl t p mode W) (gdArg x y) := by
  obtain ⟨l, hl, hlx⟩ := h.hl
  have hx : (0 : ℝ) < x := by exact_mod_cast h.hx
  have hS := isEncl_of_eCv h.hS hW
  have hC := isEncl_of_eCv h.hC hW
  unfold gdArgApprox at hs ⊢
  dsimp only at hs ⊢
  split_ifs at hs ⊢ with hc
  · have h1 := (le_eq_true_iff (toVal_ofAzNat _) hl).mp hc
    rw [AzNat.toNat_ofNat] at h1
    exact isBracket_listApprox_nil hW (gdArgFar_isEncl hW (h1.trans hlx) y)
  · refine firstBracket_spec (fun f hf q hq => ?_) hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact isBracket_encl hW (fun E hE => gdArgE_spec hx hS hC hW hE) hq
    · exact isBracket_encl hW (fun E hE => gdArgSmallE_spec hS hC hW hE) hq
    · obtain ⟨s, hs', hq⟩ := Option.bind_eq_some_iff.mp hq
      obtain ⟨E, hE, rfl⟩ := Option.map_eq_some_iff.mp hq
      obtain ⟨t1, t2, t3, t4⟩ := h.ht s hs'
      rw [← t3] at hx ⊢
      rw [← t4]
      exact isBracket_listApprox_encl ((isNormal_iff_isFinite_ne_zero _).mp t1).1 (gdArgTinyE_spec t1 hx t2 hW hE) hW

omit [NeZero p] in
theorem gdLogApprox_spec (h : GdLogData C S t x y) {W : ℕ} (hW : 64 ≤ W)
    (hs : (roundingPossible (gdLogApprox C S t p mode W).1 (gdLogApprox C S t p mode W).2 p mode).isSome = true) :
    IsBracket (gdLogApprox C S t p mode W) (gdLog x y) := by
  have hS := isEncl_of_eCv h.hS hW
  have hC := isEncl_of_eCv h.hC hW
  unfold gdLogApprox at hs ⊢
  dsimp only at hs ⊢
  refine firstBracket_spec (fun f hf q hq => ?_) hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact isBracket_encl hW (fun E hE => gdLogE_spec hC hS hW hE) hq
  · exact isBracket_encl hW (fun E hE => gdLogSmallE_spec hC hS hW hE) hq
  · obtain ⟨s, hs', hq⟩ := Option.bind_eq_some_iff.mp hq
    obtain ⟨E, hE, rfl⟩ := Option.map_eq_some_iff.mp hq
    obtain ⟨t1, t2, t3, t4⟩ := h.ht s hs'
    have hc := cos_ratCast_ne_zero y
    rw [← t4] at hc ⊢
    rw [← t3]
    exact isBracket_listApprox_encl ((isNormal_iff_isFinite_ne_zero _).mp t2).1 (gdLogTinyE_spec t1 t2 (Or.inr hc) hW hE) hW

theorem gdArgApprox_exists (h : ∃ x y : ℚ, GdArgData S C xl t x y) : ∃ f : ℕ,
    (roundingPossible (gdArgApprox S C xl t p mode ((p + zivGuardBits) * 2 ^ f)).1 (gdArgApprox S C xl t p mode ((p + zivGuardBits) * 2 ^ f)).2 p
      mode).isSome = true := by
  obtain ⟨x, y, h⟩ := h
  have hx : (0 : ℝ) < x := by exact_mod_cast h.hx
  obtain ⟨M, hM, he⟩ := gdArgE_ev hx h.hS.ev h.hC.ev (cos_ratCast_ne_zero y)
  obtain ⟨l, hl, hlx⟩ := h.hl
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  obtain ⟨N', hN'⟩ := exists_nat_gt l
  obtain ⟨f, hf, hs⟩ := hM.isSome_exists (irrational_gdArg h.hx.ne' y) p mode (p + zivGuardBits) (by unfold zivGuardBits; omega) (max N N')
  refine ⟨f, ?_⟩
  set W := (p + zivGuardBits) * 2 ^ f
  unfold gdArgApprox
  dsimp only
  rw [ite_eq_right (fun hc => by
    have h1 := (le_eq_true_iff (toVal_ofAzNat _) hl).mp hc
    rw [AzNat.toNat_ofNat] at h1
    have h2 : (N' : ℝ) ≤ W := by exact_mod_cast (le_max_right N N').trans hf
    linarith)]
  exact firstBracket_isSome (f := fun _ => (gdArgE (S W) (C W) W).map fun E => listApprox [] (fun _ => E) W) List.mem_cons_self
    (q := listApprox [] M W) (by rw [hN W ((le_max_left N N').trans hf)]; rfl) hs

theorem gdLogApprox_exists (h : ∃ x y : ℚ, GdLogData C S t x y) : ∃ f : ℕ,
    (roundingPossible (gdLogApprox C S t p mode ((p + zivGuardBits) * 2 ^ f)).1 (gdLogApprox C S t p mode ((p + zivGuardBits) * 2 ^ f)).2 p
      mode).isSome = true := by
  obtain ⟨x, y, h⟩ := h
  obtain ⟨M, hM, he⟩ := gdLogE_ev h.hC.ev h.hS.ev (Or.inr (cos_ratCast_ne_zero y))
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  obtain ⟨f, hf, hs⟩ := hM.isSome_exists (irrational_gdLog x h.hy) p mode (p + zivGuardBits) (by unfold zivGuardBits; omega) N
  refine ⟨f, ?_⟩
  set W := (p + zivGuardBits) * 2 ^ f
  unfold gdLogApprox
  dsimp only
  exact firstBracket_isSome (f := fun _ => (gdLogE (C W) (S W) W).map fun E => listApprox [] (fun _ => E) W) List.mem_cons_self
    (q := listApprox [] M W) (by rw [hN W hf]; rfl) hs

/-- **`gdArg x y`** for rational `x > 0` and `y`, rounded to precision `p` with `mode`, and the comparison with the exact value. -/
def gdArgRound (S C : ℕ → Encl) (xl : AzBigExpFloat) (t : Option (AzBigExpFloat × AzBigExpFloat)) (h : ∃ x y : ℚ, GdArgData S C xl t x y)
    (p : ℕ) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  zivLoopCertified (gdArgApprox S C xl t p mode) p mode (p + zivGuardBits) (gdArgApprox_exists p mode h)

/-- **`gdLog x y`** for rational `x` and `y ≠ 0`, rounded to precision `p` with `mode`, and the comparison with the exact value. -/
def gdLogRound (C S : ℕ → Encl) (t : Option (AzBigExpFloat × AzBigExpFloat)) (h : ∃ x y : ℚ, GdLogData C S t x y) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  zivLoopCertified (gdLogApprox C S t p mode) p mode (p + zivGuardBits) (gdLogApprox_exists p mode h)

theorem gdArgRound_eq (h : GdArgData S C xl t x y) : gdArgRound S C xl t ⟨x, y, h⟩ p mode = roundVal p mode (some ((gdArg x y : ℝ) : EReal)) :=
  zivLoopCertified_eq_of_isSome p mode _ (irrational_gdArg h.hx.ne' y) _
    (fun _ hW hs => gdArgApprox_spec p mode h (by unfold zivGuardBits at hW; omega) hs) _

theorem gdLogRound_eq (h : GdLogData C S t x y) : gdLogRound C S t ⟨x, y, h⟩ p mode = roundVal p mode (some ((gdLog x y : ℝ) : EReal)) :=
  zivLoopCertified_eq_of_isSome p mode _ (irrational_gdLog x h.hy) _
    (fun _ hW hs => gdLogApprox_spec p mode h (by unfold zivGuardBits at hW; omega) hs) _

end Azurite.AzBigExpFloat
