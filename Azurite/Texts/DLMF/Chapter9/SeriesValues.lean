/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section2Values

@[expose] public section

/-!
# Certified values of `Ai` and `Bi` at rational points

A small verified rational interval arithmetic (`QI.Mem`, `qadd`, `qsub`, `qmul`, `qdiv`,
`qround`) and enclosures of `Ai(m/q)` and `Bi(m/q)` (`aiQ`, `biQ`): the Maclaurin series of `f` and
`g` summed exactly (`fPartialNum`/`fPartialDen`), the tail bounded by twice the first omitted term
(`abs_f_sub_sum_le`), and `c₁ = Ai(0)`, `c₂ = −Ai′(0)` from their kernel-checked 96-bit enclosures
(`airyC₁_data`, `airyC₂_data`). Interval results are compared with printed decimals by
`decide +kernel` (`qin`, `qin_spec`).
-/

open Finset

namespace Azurite.DLMF

/-! ### Rational interval arithmetic -/

/-- `x` lies in the closed interval `[I.1, I.2]`. -/
def QI.Mem (I : ℚ × ℚ) (x : ℝ) : Prop := (I.1 : ℝ) ≤ x ∧ x ≤ (I.2 : ℝ)

def qadd (I J : ℚ × ℚ) : ℚ × ℚ := (I.1 + J.1, I.2 + J.2)

def qsub (I J : ℚ × ℚ) : ℚ × ℚ := (I.1 - J.2, I.2 - J.1)

def qmul (I J : ℚ × ℚ) : ℚ × ℚ :=
  (min (min (I.1 * J.1) (I.1 * J.2)) (min (I.2 * J.1) (I.2 * J.2)),
    max (max (I.1 * J.1) (I.1 * J.2)) (max (I.2 * J.1) (I.2 * J.2)))

/-- `1/J` (meaningful when `J` does not contain `0`, see `qok`). -/
def qinv (J : ℚ × ℚ) : ℚ × ℚ := (1 / J.2, 1 / J.1)

def qdiv (I J : ℚ × ℚ) : ℚ × ℚ := qmul I (qinv J)

/-- `J` lies strictly on one side of `0`. -/
def qok (J : ℚ × ℚ) : Bool := decide (0 < J.1) || decide (J.2 < 0)

/-- Outward rounding to multiples of `2^(−k)`. -/
def qround (I : ℚ × ℚ) (k : ℕ) : ℚ × ℚ :=
  ((⌊I.1 * 2 ^ k⌋ : ℚ) / 2 ^ k, (⌈I.2 * 2 ^ k⌉ : ℚ) / 2 ^ k)

/-- `a < I.1` and `I.2 < b`. -/
def qin (I : ℚ × ℚ) (a b : ℚ) : Bool := decide (a < I.1) && decide (I.2 < b)

namespace QI

theorem add {I J : ℚ × ℚ} {x y : ℝ} (hx : Mem I x) (hy : Mem J y) : Mem (qadd I J) (x + y) := by
  unfold Mem qadd at *; push_cast; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem sub {I J : ℚ × ℚ} {x y : ℝ} (hx : Mem I x) (hy : Mem J y) : Mem (qsub I J) (x - y) := by
  unfold Mem qsub at *; push_cast; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem mul_bound {k a b t : ℝ} (h : a ≤ t ∧ t ≤ b) :
    min (k * a) (k * b) ≤ k * t ∧ k * t ≤ max (k * a) (k * b) := by
  rcases le_total 0 k with hk | hk
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h.1 hk),
      (mul_le_mul_of_nonneg_left h.2 hk).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h.2 hk),
      (mul_le_mul_of_nonpos_left h.1 hk).trans (le_max_left _ _)⟩

theorem mul {I J : ℚ × ℚ} {x y : ℝ} (hx : Mem I x) (hy : Mem J y) : Mem (qmul I J) (x * y) := by
  unfold Mem qmul at *
  push_cast
  obtain ⟨a1, a2⟩ := mul_bound (k := (I.1 : ℝ)) hy
  obtain ⟨b1, b2⟩ := mul_bound (k := (I.2 : ℝ)) hy
  obtain ⟨c1, c2⟩ := mul_bound (k := y) hx
  rw [mul_comm y, mul_comm y, mul_comm y] at c1 c2
  constructor
  · rcases min_choice ((I.1 : ℝ) * y) ((I.2 : ℝ) * y) with h | h <;> rw [h] at c1
    · exact (min_le_left _ _).trans (a1.trans c1)
    · exact (min_le_right _ _).trans (b1.trans c1)
  · rcases max_choice ((I.1 : ℝ) * y) ((I.2 : ℝ) * y) with h | h <;> rw [h] at c2
    · exact (c2.trans a2).trans (le_max_left _ _)
    · exact (c2.trans b2).trans (le_max_right _ _)

theorem inv {J : ℚ × ℚ} {y : ℝ} (hy : Mem J y) (hJ : qok J = true) : Mem (qinv J) (1 / y) := by
  unfold Mem qinv qok at *
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hJ
  push_cast
  rcases hJ with h | h
  · have h' : (0 : ℝ) < J.1 := by exact_mod_cast h
    exact ⟨one_div_le_one_div_of_le (h'.trans_le hy.1) hy.2,
      one_div_le_one_div_of_le h' hy.1⟩
  · have h' : (J.2 : ℝ) < 0 := by exact_mod_cast h
    have hy0 : y < 0 := hy.2.trans_lt h'
    exact ⟨one_div_le_one_div_of_neg_of_le h' hy.2, one_div_le_one_div_of_neg_of_le hy0 hy.1⟩

theorem div {I J : ℚ × ℚ} {x y : ℝ} (hx : Mem I x) (hy : Mem J y) (hJ : qok J = true) :
    Mem (qdiv I J) (x / y) := by
  rw [div_eq_mul_one_div]; exact mul hx (inv hy hJ)

theorem round {I : ℚ × ℚ} {x : ℝ} (hx : Mem I x) (k : ℕ) : Mem (qround I k) x := by
  unfold Mem qround at *
  have hk : (0 : ℚ) < 2 ^ k := by positivity
  constructor
  · have : ((⌊I.1 * 2 ^ k⌋ : ℚ) / 2 ^ k) ≤ I.1 := by
      rw [div_le_iff₀ hk]; exact Int.floor_le _
    exact le_trans (by exact_mod_cast this) hx.1
  · have : I.2 ≤ ((⌈I.2 * 2 ^ k⌉ : ℚ) / 2 ^ k) := by
      rw [le_div_iff₀ hk]; exact Int.le_ceil _
    exact hx.2.trans (by exact_mod_cast this)

theorem exact (r : ℚ) : Mem (r, r) (r : ℝ) := ⟨le_rfl, le_rfl⟩

theorem of_qin {I : ℚ × ℚ} {x : ℝ} (hx : Mem I x) {a b : ℚ} (h : qin I a b = true) :
    (a : ℝ) < x ∧ x < (b : ℝ) := by
  unfold qin at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨lt_of_lt_of_le (by exact_mod_cast h.1) hx.1, lt_of_le_of_lt hx.2 (by exact_mod_cast h.2)⟩

end QI

/-! ### The constants -/

/-- `c₁ = Ai(0)` (from `airyC₁_data`). -/
def c1Q : ℚ × ℚ :=
  (56256440701093962036464809477 / 158456325028528675187087900672,
    28128220350546981018232404743 / 79228162514264337593543950336)

/-- `c₂ = −Ai′(0)` (from `airyC₂_data`). -/
def c2Q : ℚ × ℚ :=
  (20505785785541500706610989647 / 79228162514264337593543950336,
    41011571571083001413221979299 / 158456325028528675187087900672)

/-- `√3`. -/
def s3Q : ℚ × ℚ := (17320508075688772935 / 10 ^ 19, 17320508075688772936 / 10 ^ 19)

theorem mem_c1Q : QI.Mem c1Q Airy.c₁ := by
  obtain ⟨d1, d2⟩ := Prod.mk.inj airyC₁_data
  obtain ⟨l, u⟩ := isEnclPos_airyC₁.encloses0.encloses.bounds d1 d2
  simp only [AzBigExpFloat.signedVal, ite_true] at l u
  refine ⟨?_, ?_⟩ <;> simp only [c1Q] <;> push_cast <;> assumption

theorem mem_c2Q : QI.Mem c2Q Airy.c₂ := by
  obtain ⟨d1, d2⟩ := Prod.mk.inj airyC₂_data
  obtain ⟨l, u⟩ := isEnclPos_airyC₂.encloses0.encloses.bounds d1 d2
  simp only [AzBigExpFloat.signedVal, ite_true] at l u
  refine ⟨?_, ?_⟩ <;> simp only [c2Q] <;> push_cast <;> assumption

theorem mem_s3Q : QI.Mem s3Q (Real.sqrt 3) := by
  unfold QI.Mem s3Q
  push_cast
  constructor
  · exact Real.le_sqrt_of_sq_le (by norm_num)
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

/-! ### The series -/

/-- The halving condition `2|m|³ ≤ q³ (3K+2)(3K+3)` of `abs_f_sub_sum_le` (it implies that of
`abs_g_sub_sum_le`). -/
def tailOK (m : ℤ) (q K : ℕ) : Bool :=
  decide (2 * m.natAbs ^ 3 ≤ q ^ 3 * ((3 * K + 2) * (3 * K + 3)))

/-- `f(m/q)` from `K` terms and the tail bound. -/
def fQ (m : ℤ) (q K : ℕ) : ℚ × ℚ :=
  let s : ℚ := (Airy.fPartialNum m q K : ℚ) / (Airy.fPartialDen q K : ℚ)
  let t : ℚ := 2 * ((m.natAbs : ℚ) ^ (3 * K) / ((q : ℚ) ^ (3 * K) * (Airy.fDen K : ℚ)))
  (s - t, s + t)

/-- `g(m/q)` from `K` terms and the tail bound. -/
def gQ (m : ℤ) (q K : ℕ) : ℚ × ℚ :=
  let s : ℚ := (Airy.gPartialNum m q K : ℚ) / (Airy.gPartialDen q K : ℚ)
  let t : ℚ := 2 * ((m.natAbs : ℚ) ^ (3 * K + 1) / ((q : ℚ) ^ (3 * K + 1) * (Airy.gDen K : ℚ)))
  (s - t, s + t)

/-- `Ai(m/q) = c₁ f − c₂ g`. -/
def aiQ (m : ℤ) (q K : ℕ) : ℚ × ℚ := qsub (qmul c1Q (fQ m q K)) (qmul c2Q (gQ m q K))

/-- `Bi(m/q) = √3 (c₁ f + c₂ g)`. -/
def biQ (m : ℤ) (q K : ℕ) : ℚ × ℚ := qmul s3Q (qadd (qmul c1Q (fQ m q K)) (qmul c2Q (gQ m q K)))

theorem tailOK_spec {m : ℤ} {q K : ℕ} (hq : 0 < q) (h : tailOK m q K = true) :
    |(m : ℝ) / q| ^ 3 ≤ (3 * K + 2) * (3 * K + 3) / 2 ∧
      |(m : ℝ) / q| ^ 3 ≤ (3 * K + 3) * (3 * K + 4) / 2 := by
  unfold tailOK at h
  rw [decide_eq_true_eq] at h
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hr : |(m : ℝ) / q| ^ 3 = (m.natAbs : ℝ) ^ 3 / (q : ℝ) ^ 3 := by
    rw [abs_div, Nat.abs_cast, div_pow, Nat.cast_natAbs, Int.cast_abs]
  have hc : (2 : ℝ) * (m.natAbs : ℝ) ^ 3 ≤ (q : ℝ) ^ 3 * ((3 * K + 2) * (3 * K + 3)) := by
    exact_mod_cast h
  have h1 : |(m : ℝ) / q| ^ 3 ≤ (3 * K + 2) * (3 * K + 3) / 2 := by
    rw [hr, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨h1, h1.trans ?_⟩
  have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith

theorem mem_fQ {m : ℤ} {q K : ℕ} (hq : 0 < q) (h : tailOK m q K = true) :
    QI.Mem (fQ m q K) (Airy.f ((m : ℝ) / q)) := by
  have hb := Airy.abs_f_sub_sum_le (tailOK_spec hq h).1
  rw [Airy.sum_fTerm_div_eq hq] at hb
  have ht : |Airy.fTerm ((m : ℝ) / q) K| =
      (m.natAbs : ℝ) ^ (3 * K) / ((q : ℝ) ^ (3 * K) * (Airy.fDen K : ℝ)) := by
    rw [Airy.fTerm, abs_div, abs_pow, abs_div, Nat.abs_cast, Nat.abs_cast, div_pow, div_div,
      Nat.cast_natAbs, Int.cast_abs]
  rw [ht, abs_le] at hb
  unfold QI.Mem fQ
  push_cast
  constructor <;> linarith [hb.1, hb.2]

theorem mem_gQ {m : ℤ} {q K : ℕ} (hq : 0 < q) (h : tailOK m q K = true) :
    QI.Mem (gQ m q K) (Airy.g ((m : ℝ) / q)) := by
  have hb := Airy.abs_g_sub_sum_le (tailOK_spec hq h).2
  rw [Airy.sum_gTerm_div_eq hq] at hb
  have ht : |Airy.gTerm ((m : ℝ) / q) K| =
      (m.natAbs : ℝ) ^ (3 * K + 1) / ((q : ℝ) ^ (3 * K + 1) * (Airy.gDen K : ℝ)) := by
    rw [Airy.gTerm, abs_div, abs_pow, abs_div, Nat.abs_cast, Nat.abs_cast, div_pow, div_div,
      Nat.cast_natAbs, Int.cast_abs]
  rw [ht, abs_le] at hb
  unfold QI.Mem gQ
  push_cast
  constructor <;> linarith [hb.1, hb.2]

theorem mem_aiQ {m : ℤ} {q K : ℕ} (hq : 0 < q) (h : tailOK m q K = true) :
    QI.Mem (aiQ m q K) (Airy.Ai ((m : ℝ) / q)) := by
  rw [Airy.Ai]
  exact QI.sub (QI.mul mem_c1Q (mem_fQ hq h)) (QI.mul mem_c2Q (mem_gQ hq h))

theorem mem_biQ {m : ℤ} {q K : ℕ} (hq : 0 < q) (h : tailOK m q K = true) :
    QI.Mem (biQ m q K) (Airy.Bi ((m : ℝ) / q)) := by
  rw [Airy.Bi]
  exact QI.mul mem_s3Q (QI.add (QI.mul mem_c1Q (mem_fQ hq h)) (QI.mul mem_c2Q (mem_gQ hq h)))

end Azurite.DLMF

