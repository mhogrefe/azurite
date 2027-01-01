/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.EvEncl
public import Azurite.Theory.ComplexAGM

@[expose] public section

/-!
# Enclosures of complex numbers by two intervals

`CEncl` is a pair of enclosures, for the real and the imaginary part, and `IsC`, `EvC` say that they contain the parts, and that they
converge from some precision on.  The operations keep the relative accuracy of each part as long as nothing cancels, so that an imaginary part
that is extremely small stays accurate.

* `addC`, `subC`, `mulC`, `halfC`, `divC`;
* `rootEncl`: the "right choice" of the square root of `ab` for the AGM, selected by the side of `a` on which it is.
-/

namespace Azurite.AzBigExpFloat

open Filter Topology

variable {A B : ℕ → Encl} {x y : ℝ}

/-! ### Real operations -/

theorem Ev.mulAny (hA : Ev A x) (hB : Ev B y) : Ev (fun w => enclMulAny w (A w) (B w)) (x * y) := by
  refine Ev.of_eventually fun δ hδ => ?_
  set M := |x| + |y| + 2 with hM
  have hM0 : 0 < M := by positivity
  set η := min 1 (δ / (16 * M)) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηM : η * M ≤ δ / 16 := by
    calc η * M ≤ δ / (16 * M) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM0.le
      _ = δ / 16 := by field_simp
  have t1 : Tendsto (fun w : ℕ => 2 * M ^ 2 * (1 / 2 : ℝ) ^ w) atTop (𝓝 0) := by simpa using tendsto_half_pow.const_mul (2 * M ^ 2)
  filter_upwards [hA.eventually hη0, hB.eventually hη0, eventually_ge_atTop 64, t1.eventually (gt_mem_nhds (show 0 < δ / 8 by linarith))]
    with W a1 a2 hW a3
  have : NeZero W := ⟨by omega⟩
  obtain ⟨l1, u1, ha1, ha2, hx1, hx2, hx3⟩ := a1
  obtain ⟨l2, u2, hb1, hb2, hy1, hy2, hy3⟩ := a2
  -- a product of ends is close to `x y`
  have key : ∀ {s t : ℝ}, |s - x| ≤ η → |t - y| ≤ η → |s * t - x * y| ≤ δ / 16 ∧ |s * t| ≤ M ^ 2 := fun {s t} hs ht => by
    have e : s * t - x * y = (s - x) * t + x * (t - y) := by ring
    have ht' : |t| ≤ |y| + 1 := by
      have := abs_sub_abs_le_abs_sub t y; linarith
    have hs' : |s| ≤ |x| + 1 := by
      have := abs_sub_abs_le_abs_sub s x; linarith
    constructor
    · rw [e]
      calc |(s - x) * t + x * (t - y)| ≤ |s - x| * |t| + |x| * |t - y| := by
            refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
        _ ≤ η * (|y| + 1) + |x| * η := by gcongr
        _ ≤ η * M := by rw [hM]; nlinarith
        _ ≤ δ / 16 := hηM
    · rw [abs_mul, _root_.sq]
      have h1 : |x| + 1 ≤ M := by rw [hM]; linarith [abs_nonneg y]
      have h2 : |y| + 1 ≤ M := by rw [hM]; linarith [abs_nonneg x]
      exact mul_le_mul (hs'.trans h1) (ht'.trans h2) (abs_nonneg _) hM0.le
  have e1 : |l1 - x| ≤ η := by rw [abs_le]; constructor <;> linarith
  have e2 : |u1 - x| ≤ η := by rw [abs_le]; constructor <;> linarith
  have e3 : |l2 - y| ≤ η := by rw [abs_le]; constructor <;> linarith
  have e4 : |u2 - y| ≤ η := by rw [abs_le]; constructor <;> linarith
  have fl : ∀ {u v : AzBigExpFloat} {s t : ℝ}, u.toVal = some (s : EReal) → v.toVal = some (t : EReal) → |s - x| ≤ η → |t - y| ≤ η →
      (∃ r : ℝ, (mulPrecRound u v W .Floor).1.toVal = some (r : EReal) ∧ x * y - δ / 4 ≤ r) ∧
        ∃ r : ℝ, (mulPrecRound u v W .Ceiling).1.toVal = some (r : EReal) ∧ r ≤ x * y + δ / 4 := fun {u v s t} hu hv hs ht => by
    obtain ⟨k1, k2⟩ := key hs ht
    obtain ⟨r, hr, -, r2⟩ := mulFloor_abs hu hv W
    obtain ⟨r', hr', -, r2'⟩ := mulCeiling_abs hu hv W
    have hp : 2 * |s * t| * (1 / 2 : ℝ) ^ W ≤ 2 * M ^ 2 * (1 / 2 : ℝ) ^ W := by gcongr
    obtain ⟨k3, k4⟩ := abs_le.mp k1
    exact ⟨⟨r, hr, by linarith⟩, r', hr', by linarith⟩
  obtain ⟨⟨f1, g1, g1'⟩, c1, k1, k1'⟩ := fl ha1 hb1 e1 e3
  obtain ⟨⟨f2, g2, g2'⟩, c2, k2, k2'⟩ := fl ha1 hb2 e1 e4
  obtain ⟨⟨f3, g3, g3'⟩, c3, k3, k3'⟩ := fl ha2 hb1 e2 e3
  obtain ⟨⟨f4, g4, g4'⟩, c4, k4, k4'⟩ := fl ha2 hb2 e2 e4
  obtain ⟨lo, hi, hlo, hhi, m1, m2⟩ := enclMulAny_spec ⟨l1, u1, ha1, ha2, hx1, hx2⟩ ⟨l2, u2, hb1, hb2, hy1, hy2⟩ (W := W) (by omega)
  refine ⟨lo, hi, hlo, hhi, m1, m2, ?_⟩
  have q1 : (enclMulAny W (A W) (B W)).1.toVal = some ((min (min f1 f2) (min f3 f4) : ℝ) : EReal) :=
    toVal_minOf (toVal_minOf g1 g2) (toVal_minOf g3 g4)
  have q2 : (enclMulAny W (A W) (B W)).2.toVal = some ((max (max c1 c2) (max c3 c4) : ℝ) : EReal) :=
    toVal_maxOf (toVal_maxOf k1 k2) (toVal_maxOf k3 k4)
  rw [hlo, Option.some.injEq, EReal.coe_eq_coe_iff] at q1
  rw [hhi, Option.some.injEq, EReal.coe_eq_coe_iff] at q2
  have q3 : x * y - δ / 4 ≤ lo := by rw [q1]; exact le_min (le_min g1' g2') (le_min g3' g4')
  have q4 : hi ≤ x * y + δ / 4 := by rw [q2]; exact max_le (max_le k1' k2') (max_le k3' k4')
  linarith

theorem Ev.half (hA : Ev A x) : Ev (fun w => Encl.half (A w)) (x / 2) := by
  refine Ev.of_eventually fun δ hδ => ?_
  filter_upwards [hA.eventually hδ] with W h
  obtain ⟨l, u, h1, h2, h3, h4, h5⟩ := AEncl.half h
  exact ⟨l, u, h1, h2, h3, h4, by linarith⟩

theorem half_isEncl {q : Encl} (h : IsEncl q x) : IsEncl (Encl.half q) (x / 2) := by
  obtain ⟨δ, h'⟩ := isEnclW_of_isEncl h
  exact isEncl_of_isEnclW (AEncl.half h')

/-- `−q`. -/
def negE (q : Encl) : Encl := (-q.2, -q.1)

theorem Ev.negE (hA : Ev A x) : Ev (fun w => negE (A w)) (-x) := by
  refine Ev.of_eventually fun δ hδ => ?_
  filter_upwards [hA.eventually hδ] with W h
  obtain ⟨l, u, h1, h2, h3, h4, h5⟩ := h
  exact ⟨-u, -l, toVal_neg_of_coe h2, toVal_neg_of_coe h1, by linarith, by linarith, by linarith⟩

theorem Ev.sqrt (hA : Ev A x) (hx : 0 < x) : Ev (fun w => Encl.sqrt w (A w)) (√x) := by
  obtain ⟨A', ⟨ε, hε, h1⟩, a2, a3⟩ := hA.exists_pos hx
  refine Ev.of_eventually fun δ hδ => ?_
  have hs : 0 < √x := Real.sqrt_pos.mpr hx
  have t2 := ((hε.div_const (x / 2)).div_const 2).add (tendsto_half_pow.const_mul 6)
  simp only [zero_div, mul_zero, add_zero] at t2
  have t3 : Tendsto (fun w => √x * (Real.exp ((ε w) / (x / 2) / 2 + 6 * (1 / 2 : ℝ) ^ w) - 1)) atTop (𝓝 0) := by
    have := ((Real.continuous_exp.tendsto 0).comp t2).sub_const 1 |>.const_mul (√x)
    simpa using this
  filter_upwards [a2, eventually_ge_atTop 64, t3.eventually (gt_mem_nhds hδ)] with w e hw d1
  have : NeZero w := ⟨by omega⟩
  obtain ⟨lo, hi, k1, k2, k3, k4, k5⟩ := h1 w hw
  obtain ⟨l, hl, hl2⟩ := a3 w hw
  rw [k1, Option.some.injEq, EReal.coe_eq_coe_iff] at hl
  subst hl
  have h0 : 0 ≤ ε w := by linarith
  have hlo : 0 < lo := by linarith
  have hL : LEncl ((A' w).1, (A' w).2) x (ε w / (x / 2)) := by
    refine ⟨lo, hi, k1, k2, hlo, k3, k4, ?_⟩
    have := Real.add_one_le_exp (ε w / (x / 2))
    have h2 : ε w / (x / 2) * lo ≥ ε w := by
      rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      exact mul_le_mul_of_nonneg_left hl2 h0
    nlinarith
  obtain ⟨lo', hi', m1, m2, m3, m4, m5, m6⟩ := lencl_sqrt (half_pow_le hw) hL
  rw [e]
  refine ⟨lo', hi', m1, m2, m4, m5, ?_⟩
  have h3 : hi' - lo' ≤ lo' * (Real.exp ((ε w) / (x / 2) / 2 + 6 * (1 / 2 : ℝ) ^ w) - 1) := by linarith
  have h4 : 0 ≤ Real.exp ((ε w) / (x / 2) / 2 + 6 * (1 / 2 : ℝ) ^ w) - 1 := by
    linarith [Real.add_one_le_exp ((ε w) / (x / 2) / 2 + 6 * (1 / 2 : ℝ) ^ w), show 0 ≤ (ε w) / (x / 2) / 2 + 6 * (1 / 2 : ℝ) ^ w by positivity]
  exact (h3.trans (mul_le_mul_of_nonneg_right m4 h4)).trans d1.le

/-- `s x + t y` for `s, t = ±1`. -/
def linE (w : ℕ) (s t : AzBigExpFloat) (p q : Encl) : Encl := linEncl s t one (fun _ => p) (fun _ => q) w

theorem linE_isEncl {s t : AzBigExpFloat} {σ τ : ℝ} (hs : s.toVal = some (σ : EReal)) (ht : t.toVal = some (τ : EReal)) {W : ℕ} (hW : 64 ≤ W)
    {p q : Encl} (hp : IsEncl p x) (hq : IsEncl q y) : IsEncl (linE W s t p q) (σ * x + τ * y) := by
  have := linEncl_isEncl (A := fun _ => p) (B := fun _ => q) hs ht toVal_one' one_pos hW hp hq
  rwa [div_one] at this

theorem Ev.linE {s t : AzBigExpFloat} {σ τ : ℝ} (hs : s.toVal = some (σ : EReal)) (ht : t.toVal = some (τ : EReal)) (hA : Ev A x) (hB : Ev B y) :
    Ev (fun w => linE w s t (A w) (B w)) (σ * x + τ * y) := by
  have := Ev.lin hs ht toVal_one' one_pos hA hB
  rwa [div_one] at this

def addE (w : ℕ) (p q : Encl) : Encl := linE w one one p q
def subE (w : ℕ) (p q : Encl) : Encl := linE w one (-one) p q

section

variable {W : ℕ} {p q : Encl}

theorem addE_isEncl (hW : 64 ≤ W) (hp : IsEncl p x) (hq : IsEncl q y) : IsEncl (addE W p q) (x + y) := by
  have := linE_isEncl toVal_one' toVal_one' hW hp hq
  rwa [one_mul, one_mul] at this

theorem subE_isEncl (hW : 64 ≤ W) (hp : IsEncl p x) (hq : IsEncl q y) : IsEncl (subE W p q) (x - y) := by
  have := linE_isEncl toVal_one' (toVal_neg_of_coe toVal_one') hW hp hq
  rwa [one_mul, neg_one_mul, ← sub_eq_add_neg] at this

end

theorem Ev.addE (hA : Ev A x) (hB : Ev B y) : Ev (fun w => addE w (A w) (B w)) (x + y) := by
  have := Ev.linE toVal_one' toVal_one' hA hB
  rwa [one_mul, one_mul] at this

theorem Ev.subE (hA : Ev A x) (hB : Ev B y) : Ev (fun w => subE w (A w) (B w)) (x - y) := by
  have := Ev.linE toVal_one' (toVal_neg_of_coe toVal_one') hA hB
  rwa [one_mul, neg_one_mul, ← sub_eq_add_neg] at this

/-- `x/y` for `y > 0`. -/
def divE (w : ℕ) (p q : Encl) : Encl := divEncl (fun _ => p) (fun _ => q) w

theorem Ev.divE (hA : Ev A x) (hB : Ev B y) (hy : 0 < y) : Ev (fun w => divE w (A w) (B w)) (x / y) := hA.div hB hy

theorem toVal_zero_real : zero.toVal = some ((0 : ℝ) : EReal) := by rw [toVal_zero, EReal.coe_zero]

/-- Eventually the lower end is positive. -/
theorem Ev.lt_zero (hA : Ev A x) (hx : 0 < x) : ∀ᶠ w in atTop, lt zero (A w).1 = true := by
  filter_upwards [hA.eventually (half_pos hx)] with w ⟨l, u, h1, _, h3, h4, h5⟩
  exact (lt_eq_true_iff toVal_zero_real h1).mpr (by linarith)

theorem Ev.zero_lt (hA : Ev A x) (hx : x < 0) : ∀ᶠ w in atTop, lt (A w).2 zero = true := by
  filter_upwards [hA.eventually (half_pos (neg_pos.mpr hx))] with w ⟨l, u, _, h2, h3, h4, h5⟩
  exact (lt_eq_true_iff h2 toVal_zero_real).mpr (by linarith)

/-! ### Complex operations -/

/-- Enclosures of the real and of the imaginary part. -/
abbrev CEncl : Type := Encl × Encl

def IsC (q : CEncl) (z : ℂ) : Prop := IsEncl q.1 z.re ∧ IsEncl q.2 z.im

def EvC (A : ℕ → CEncl) (z : ℂ) : Prop := Ev (fun w => (A w).1) z.re ∧ Ev (fun w => (A w).2) z.im

def addC (w : ℕ) (p q : CEncl) : CEncl := (addE w p.1 q.1, addE w p.2 q.2)
def subC (w : ℕ) (p q : CEncl) : CEncl := (subE w p.1 q.1, subE w p.2 q.2)
def halfC (p : CEncl) : CEncl := (Encl.half p.1, Encl.half p.2)
def negC (p : CEncl) : CEncl := (negE p.1, negE p.2)
def mulC (w : ℕ) (p q : CEncl) : CEncl :=
  (subE w (enclMulAny w p.1 q.1) (enclMulAny w p.2 q.2), addE w (enclMulAny w p.1 q.2) (enclMulAny w p.2 q.1))

/-- `|z|²`. -/
def normE (w : ℕ) (p : CEncl) : Encl := addE w (enclMulAny w p.1 p.1) (enclMulAny w p.2 p.2)

/-- `z/z'`, valid if the lower end of `|z'|²` is positive. -/
def divC (w : ℕ) (p q : CEncl) : CEncl :=
  let n := normE w q
  (divE w (addE w (enclMulAny w p.1 q.1) (enclMulAny w p.2 q.2)) n, divE w (subE w (enclMulAny w p.2 q.1) (enclMulAny w p.1 q.2)) n)

section

variable {W : ℕ} {p q : CEncl} {z z' : ℂ}

theorem addC_isC (hW : 64 ≤ W) (hp : IsC p z) (hq : IsC q z') : IsC (addC W p q) (z + z') :=
  ⟨addE_isEncl hW hp.1 hq.1, addE_isEncl hW hp.2 hq.2⟩

theorem subC_isC (hW : 64 ≤ W) (hp : IsC p z) (hq : IsC q z') : IsC (subC W p q) (z - z') :=
  ⟨subE_isEncl hW hp.1 hq.1, subE_isEncl hW hp.2 hq.2⟩

theorem half_re_im (z : ℂ) : (z / 2).re = z.re / 2 ∧ (z / 2).im = z.im / 2 := by
  rw [show z / 2 = z * (((1 / 2 : ℝ)) : ℂ) by push_cast; ring, Complex.re_mul_ofReal, Complex.im_mul_ofReal]
  constructor <;> ring

theorem halfC_isC (hp : IsC p z) : IsC (halfC p) (z / 2) := by
  unfold IsC; rw [(half_re_im z).1, (half_re_im z).2]; exact ⟨half_isEncl hp.1, half_isEncl hp.2⟩

theorem negC_isC (hp : IsC p z) : IsC (negC p) (-z) := ⟨isEncl_neg hp.1, isEncl_neg hp.2⟩

theorem mulC_isC (hW : 64 ≤ W) (hp : IsC p z) (hq : IsC q z') : IsC (mulC W p q) (z * z') := by
  have h0 : W ≠ 0 := by omega
  unfold IsC
  rw [Complex.mul_re, Complex.mul_im]
  exact ⟨subE_isEncl hW (enclMulAny_spec hp.1 hq.1 h0) (enclMulAny_spec hp.2 hq.2 h0),
    addE_isEncl hW (enclMulAny_spec hp.1 hq.2 h0) (enclMulAny_spec hp.2 hq.1 h0)⟩

theorem normE_isEncl (hW : 64 ≤ W) (hp : IsC p z) : IsEncl (normE W p) (Complex.normSq z) := by
  have h0 : W ≠ 0 := by omega
  rw [Complex.normSq_apply]
  exact addE_isEncl hW (enclMulAny_spec hp.1 hp.1 h0) (enclMulAny_spec hp.2 hp.2 h0)

theorem div_re_im (z z' : ℂ) : (z / z').re = (z.re * z'.re + z.im * z'.im) / Complex.normSq z' ∧
    (z / z').im = (z.im * z'.re - z.re * z'.im) / Complex.normSq z' := by
  rw [Complex.div_re, Complex.div_im]; constructor <;> ring

theorem isEnclPos_of_lt' {q : Encl} {v : ℝ} (h : IsEncl q v) (h0 : lt zero q.1 = true) : IsEnclPos q v := by
  obtain ⟨l, u, hl, hu, h1, h2⟩ := h
  exact ⟨l, u, hl, hu, (lt_eq_true_iff toVal_zero_real hl).mp h0, h1, h2⟩

theorem divC_isC (hW : 64 ≤ W) (hp : IsC p z) (hq : IsC q z') (h : lt zero (normE W q).1 = true) : IsC (divC W p q) (z / z') := by
  have h0 : W ≠ 0 := by omega
  have hn := isEnclPos_of_lt' (normE_isEncl hW hq) h
  unfold IsC
  rw [(div_re_im z z').1, (div_re_im z z').2]
  exact ⟨divEncl_isEncl hW (addE_isEncl hW (enclMulAny_spec hp.1 hq.1 h0) (enclMulAny_spec hp.2 hq.2 h0)) hn,
    divEncl_isEncl hW (subE_isEncl hW (enclMulAny_spec hp.2 hq.1 h0) (enclMulAny_spec hp.1 hq.2 h0)) hn⟩

end

section

variable {P Q : ℕ → CEncl} {z z' : ℂ}

theorem EvC.addC (hP : EvC P z) (hQ : EvC Q z') : EvC (fun w => addC w (P w) (Q w)) (z + z') := ⟨hP.1.addE hQ.1, hP.2.addE hQ.2⟩
theorem EvC.subC (hP : EvC P z) (hQ : EvC Q z') : EvC (fun w => subC w (P w) (Q w)) (z - z') := ⟨hP.1.subE hQ.1, hP.2.subE hQ.2⟩
theorem EvC.negC (hP : EvC P z) : EvC (fun w => negC (P w)) (-z) := ⟨hP.1.negE, hP.2.negE⟩

theorem EvC.halfC (hP : EvC P z) : EvC (fun w => halfC (P w)) (z / 2) := by
  unfold EvC; rw [(half_re_im z).1, (half_re_im z).2]; exact ⟨hP.1.half, hP.2.half⟩

theorem EvC.mulC (hP : EvC P z) (hQ : EvC Q z') : EvC (fun w => mulC w (P w) (Q w)) (z * z') := by
  unfold EvC
  rw [Complex.mul_re, Complex.mul_im]
  exact ⟨(hP.1.mulAny hQ.1).subE (hP.2.mulAny hQ.2), (hP.1.mulAny hQ.2).addE (hP.2.mulAny hQ.1)⟩

theorem EvC.normE (hP : EvC P z) : Ev (fun w => normE w (P w)) (Complex.normSq z) := by
  rw [Complex.normSq_apply]
  exact (hP.1.mulAny hP.1).addE (hP.2.mulAny hP.2)

theorem EvC.divC (hP : EvC P z) (hQ : EvC Q z') (h : z' ≠ 0) : EvC (fun w => divC w (P w) (Q w)) (z / z') := by
  have hn := Complex.normSq_pos.mpr h
  unfold EvC
  rw [(div_re_im z z').1, (div_re_im z z').2]
  exact ⟨((hP.1.mulAny hQ.1).addE (hP.2.mulAny hQ.2)).divE hQ.normE hn, ((hP.2.mulAny hQ.1).subE (hP.1.mulAny hQ.2)).divE hQ.normE hn⟩

end

/-! ### The square root -/

/-- `√((|z| ± Re z)/2)`, the larger one of the parts of `√z` in absolute value. -/
def rootBig (w : ℕ) (neg : Bool) (p : CEncl) : Encl × Bool :=
  let n := normE w p
  let r := Encl.sqrt w n
  let m := Encl.half (if neg then subE w r p.1 else addE w r p.1)
  (Encl.sqrt w m, lt zero n.1 && lt zero m.1)

/-- One of the square roots of `z`; the flag tells whether it is valid. -/
def rootAny (w : ℕ) (p : CEncl) : CEncl × Bool :=
  let neg := p.1.1.isNegative
  let r := rootBig w neg p
  let s := divE w p.2 (addE w r.1 r.1)
  (if neg then (s, r.1) else (r.1, s), r.2 && lt zero (addE w r.1 r.1).1)

/-- The larger part, for `neg` the imaginary one. -/
noncomputable def bigPart (neg : Bool) (z : ℂ) : ℝ := √((√(Complex.normSq z) + (if neg then -z.re else z.re)) / 2)

/-- The square root with the positive part `bigPart`. -/
noncomputable def anyRoot (neg : Bool) (z : ℂ) : ℂ :=
  let r := bigPart neg z
  if neg then ⟨z.im / (r + r), r⟩ else ⟨r, z.im / (r + r)⟩

theorem anyRoot_sq {neg : Bool} {z : ℂ} (h : 0 < bigPart neg z) : anyRoot neg z ^ 2 = z := by
  have hN : √(Complex.normSq z) ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Real.sq_sqrt (Complex.normSq_nonneg z), Complex.normSq_apply]; ring
  have h2 : bigPart neg z ^ 2 = (√(Complex.normSq z) + (if neg then -z.re else z.re)) / 2 := by
    unfold bigPart at h ⊢
    exact Real.sq_sqrt (Real.sqrt_pos.mp h).le
  set r := bigPart neg z with hr
  set N := √(Complex.normSq z)
  have h4 : 4 * r ^ 2 * (r ^ 2 - if neg then -z.re else z.re) = z.im ^ 2 := by
    rw [h2]; cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> nlinarith
  have h5 : (z.im / (r + r)) ^ 2 = r ^ 2 - if neg then -z.re else z.re := by
    rw [div_pow, div_eq_iff (by positivity)]
    linear_combination -h4
  have h6 : z.im / (r + r) * r = z.im / 2 := by field_simp; ring
  unfold anyRoot
  simp only [← hr]
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte] at h5 ⊢
    apply Complex.ext <;> simp only [_root_.sq, Complex.mul_re, Complex.mul_im]
    · linear_combination -h5
    · linear_combination 2 * h6
  · simp only [↓reduceIte] at h5 ⊢
    apply Complex.ext <;> simp only [_root_.sq, Complex.mul_re, Complex.mul_im]
    · linear_combination h5
    · linear_combination 2 * h6

theorem rootAny_spec {W : ℕ} (hW : 64 ≤ W) {p : CEncl} {z : ℂ} (hp : IsC p z) (h : (rootAny W p).2 = true) :
    0 < bigPart p.1.1.isNegative z ∧ IsC (rootAny W p).1 (anyRoot p.1.1.isNegative z) := by
  have : NeZero W := ⟨by omega⟩
  unfold rootAny rootBig at h ⊢
  dsimp only at h ⊢
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hr := (isEnclPos_of_lt' (normE_isEncl hW hp) h1).sqrt (by omega : 2 ≤ W)
  have hm : IsEncl (Encl.half (if p.1.1.isNegative then subE W (Encl.sqrt W (normE W p)) p.1 else addE W (Encl.sqrt W (normE W p)) p.1))
      ((√(Complex.normSq z) + (if p.1.1.isNegative then -z.re else z.re)) / 2) := by
    refine half_isEncl ?_
    split_ifs
    · rw [← sub_eq_add_neg]; exact subE_isEncl hW hr.encloses0.encloses hp.1
    · exact addE_isEncl hW hr.encloses0.encloses hp.1
  have hR := (isEnclPos_of_lt' hm h2).sqrt (by omega : 2 ≤ W)
  have hpos : 0 < bigPart p.1.1.isNegative z := by
    obtain ⟨l, u, -, -, l0, l1, -⟩ := hR
    exact lt_of_lt_of_le l0 l1
  refine ⟨hpos, ?_⟩
  have hd := isEnclPos_of_lt' (addE_isEncl hW hR.encloses0.encloses hR.encloses0.encloses) h3
  have hs := divEncl_isEncl (A := fun _ => p.2) (B := fun _ => addE W _ _) hW hp.2 hd
  unfold anyRoot
  dsimp only
  cases hneg : p.1.1.isNegative
  · rw [hneg] at hR hs
    simp only [Bool.false_eq_true, ↓reduceIte] at hR hs ⊢
    exact ⟨hR.encloses0.encloses, hs⟩
  · rw [hneg] at hR hs
    simp only [↓reduceIte] at hR hs ⊢
    exact ⟨hs, hR.encloses0.encloses⟩

end Azurite.AzBigExpFloat
