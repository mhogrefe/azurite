/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.AgmLoop
public import Azurite.AzBigExpFloat.Equiv.DigammaWidth
public import Azurite.AzBigExpFloat.Equiv.QGammaWidth

@[expose] public section

/-!
# Complex enclosures with widths

The arithmetic of enclosures of the real and of the imaginary part (`CEncl`) on the operations of `AzBigExpFloat/Interval.lean`, with
the two things that a bracket whose intermediate values grow with the working precision needs:

* **absolute widths** (`CW q z ε`: both parts are enclosed with widths at most `ε`): `cAdd`, `cSub`, `cMul` (`CW.add`, `CW.sub`,
  `CW.mul`), from `AEncl.mulAny` for the product of two enclosures of any signs;
* **widths relative to the modulus** (`RC q z r = CW q z (r |z|)`): `RC.mul` and `RC.div`.  A product of two enclosures with relative
  widths `r` and `r'` has the relative width `2r + 2r' + 4rr' + 128 · 2^(−V)`: the factor `2` is the price of enclosing the two parts
  separately, and `n` products cost `n` bits.

`monoEncl`, `antiEncl`: the enclosure of a monotone function by the correctly rounded function at the ends, with its width for a
Lipschitz function (`monoEncl_w`).
-/

namespace Azurite.AzBigExpFloat

/-! ### The product of two enclosures -/

theorem corner_key {s s' t t' δ ε Bx By : ℝ} (h1 : |s - s'| ≤ δ) (h2 : |t| ≤ By) (h3 : |s'| ≤ Bx) (h4 : |t - t'| ≤ ε) :
    s * t - s' * t' ≤ δ * By + Bx * ε := by
  have e : s * t - s' * t' = (s - s') * t + s' * (t - t') := by ring
  have a1 : (s - s') * t ≤ δ * By := by
    calc (s - s') * t ≤ |(s - s') * t| := le_abs_self _
      _ = |s - s'| * |t| := abs_mul _ _
      _ ≤ δ * By := mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have a2 : s' * (t - t') ≤ Bx * ε := by
    calc s' * (t - t') ≤ |s' * (t - t')| := le_abs_self _
      _ = |s'| * |t - t'| := abs_mul _ _
      _ ≤ Bx * ε := mul_le_mul h3 h4 (abs_nonneg _) ((abs_nonneg _).trans h3)
  linarith

/-- The products of the ends of two intervals differ by at most `δ By + Bx ε`. -/
theorem four_corner_width {l1 u1 l2 u2 δ ε Bx By : ℝ} (h1 : l1 ≤ u1) (h2 : u1 - l1 ≤ δ) (h3 : l2 ≤ u2) (h4 : u2 - l2 ≤ ε)
    (b1 : |l1| ≤ Bx) (b1' : |u1| ≤ Bx) (b2 : |l2| ≤ By) (b2' : |u2| ≤ By) :
    max (max (l1 * l2) (l1 * u2)) (max (u1 * l2) (u1 * u2)) - min (min (l1 * l2) (l1 * u2)) (min (u1 * l2) (u1 * u2))
      ≤ δ * By + Bx * ε := by
  have key := @corner_key
  have hd1 : ∀ s s' : ℝ, (s = l1 ∨ s = u1) → (s' = l1 ∨ s' = u1) → |s - s'| ≤ δ := fun s s' hs hs' => by
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  have hd2 : ∀ t t' : ℝ, (t = l2 ∨ t = u2) → (t' = l2 ∨ t' = u2) → |t - t'| ≤ ε := fun t t' ht ht' => by
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  have hb1 : ∀ s : ℝ, (s = l1 ∨ s = u1) → |s| ≤ Bx := fun s hs => by rcases hs with rfl | rfl <;> assumption
  have hb2 : ∀ t : ℝ, (t = l2 ∨ t = u2) → |t| ≤ By := fun t ht => by rcases ht with rfl | rfl <;> assumption
  have hall : ∀ s s' t t' : ℝ, (s = l1 ∨ s = u1) → (s' = l1 ∨ s' = u1) → (t = l2 ∨ t = u2) → (t' = l2 ∨ t' = u2) →
      s * t - s' * t' ≤ δ * By + Bx * ε := fun s s' t t' hs hs' ht ht' =>
    key (hd1 s s' hs hs') (hb2 t ht) (hb1 s' hs') (hd2 t t' ht ht')
  have hmin : ∀ s t : ℝ, (s = l1 ∨ s = u1) → (t = l2 ∨ t = u2) →
      s * t - (δ * By + Bx * ε) ≤ min (min (l1 * l2) (l1 * u2)) (min (u1 * l2) (u1 * u2)) := fun s t hs ht =>
    le_min (le_min (by linarith [hall s l1 t l2 hs (Or.inl rfl) ht (Or.inl rfl)])
        (by linarith [hall s l1 t u2 hs (Or.inl rfl) ht (Or.inr rfl)]))
      (le_min (by linarith [hall s u1 t l2 hs (Or.inr rfl) ht (Or.inl rfl)])
        (by linarith [hall s u1 t u2 hs (Or.inr rfl) ht (Or.inr rfl)]))
  rw [sub_le_iff_le_add']
  exact max_le (max_le (by linarith [hmin l1 l2 (Or.inl rfl) (Or.inl rfl)]) (by linarith [hmin l1 u2 (Or.inl rfl) (Or.inr rfl)]))
    (max_le (by linarith [hmin u1 l2 (Or.inr rfl) (Or.inl rfl)]) (by linarith [hmin u1 u2 (Or.inr rfl) (Or.inr rfl)]))

/-- **The product of two enclosures of any signs**, with its width. -/
theorem AEncl.mulAny {W : ℕ} (hW : W ≠ 0) {a b : Encl} {x y δ ε Bx By : ℝ} (ha : AEncl a x δ) (hb : AEncl b y ε)
    (hBx : |x| + δ ≤ Bx) (hBy : |y| + ε ≤ By) :
    AEncl (enclMulAny W a b) (x * y) (δ * By + Bx * ε + 4 * Bx * By * (1 / 2 : ℝ) ^ W) := by
  have : NeZero W := ⟨hW⟩
  obtain ⟨l1, u1, hl1, hu1, a1, a2, a3⟩ := ha
  obtain ⟨l2, u2, hl2, hu2, c1, c2, c3⟩ := hb
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ W := by positivity
  have hx := abs_le.mp (le_refl |x|)
  have hy := abs_le.mp (le_refl |y|)
  have b1 : |l1| ≤ Bx := by rw [abs_le]; constructor <;> linarith
  have b1' : |u1| ≤ Bx := by rw [abs_le]; constructor <;> linarith
  have b2 : |l2| ≤ By := by rw [abs_le]; constructor <;> linarith
  have b2' : |u2| ≤ By := by rw [abs_le]; constructor <;> linarith
  have hBx0 : 0 ≤ Bx := (abs_nonneg _).trans b1
  have hBy0 : 0 ≤ By := (abs_nonneg _).trans b2
  have hprod : ∀ {s t : ℝ}, |s| ≤ Bx → |t| ≤ By → 2 * |s * t| * (1 / 2 : ℝ) ^ W ≤ 2 * Bx * By * (1 / 2 : ℝ) ^ W := fun hs ht => by
    rw [abs_mul]
    have := mul_le_mul hs ht (abs_nonneg _) hBx0
    nlinarith
  obtain ⟨f11, e11, p11, q11⟩ := mulFloor_abs hl1 hl2 W
  obtain ⟨f12, e12, p12, q12⟩ := mulFloor_abs hl1 hu2 W
  obtain ⟨f21, e21, p21, q21⟩ := mulFloor_abs hu1 hl2 W
  obtain ⟨f22, e22, p22, q22⟩ := mulFloor_abs hu1 hu2 W
  obtain ⟨g11, d11, r11, s11⟩ := mulCeiling_abs hl1 hl2 W
  obtain ⟨g12, d12, r12, s12⟩ := mulCeiling_abs hl1 hu2 W
  obtain ⟨g21, d21, r21, s21⟩ := mulCeiling_abs hu1 hl2 W
  obtain ⟨g22, d22, r22, s22⟩ := mulCeiling_abs hu1 hu2 W
  have k11 := hprod b1 b2
  have k12 := hprod b1 b2'
  have k21 := hprod b1' b2
  have k22 := hprod b1' b2'
  obtain ⟨m1, m2⟩ := mul_mem_corners a1 a2 c1 c2
  have hw := four_corner_width (by linarith : l1 ≤ u1) a3 (by linarith : l2 ≤ u2) c3 b1 b1' b2 b2'
  set mn := min (min (l1 * l2) (l1 * u2)) (min (u1 * l2) (u1 * u2)) with hmn
  set mx := max (max (l1 * l2) (l1 * u2)) (max (u1 * l2) (u1 * u2)) with hmx
  refine ⟨min (min f11 f12) (min f21 f22), max (max g11 g12) (max g21 g22), toVal_minOf (toVal_minOf e11 e12) (toVal_minOf e21 e22),
    toVal_maxOf (toVal_maxOf d11 d12) (toVal_maxOf d21 d22), ?_, ?_, ?_⟩
  · refine le_trans ?_ m1
    exact min_le_min (min_le_min p11 p12) (min_le_min p21 p22)
  · refine le_trans m2 ?_
    exact max_le_max (max_le_max r11 r12) (max_le_max r21 r22)
  · have hlo : mn - 2 * Bx * By * (1 / 2 : ℝ) ^ W ≤ min (min f11 f12) (min f21 f22) := by
      refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
      · linarith [min_le_left (min (l1 * l2) (l1 * u2)) (min (u1 * l2) (u1 * u2)), min_le_left (l1 * l2) (l1 * u2)]
      · linarith [min_le_left (min (l1 * l2) (l1 * u2)) (min (u1 * l2) (u1 * u2)), min_le_right (l1 * l2) (l1 * u2)]
      · linarith [min_le_right (min (l1 * l2) (l1 * u2)) (min (u1 * l2) (u1 * u2)), min_le_left (u1 * l2) (u1 * u2)]
      · linarith [min_le_right (min (l1 * l2) (l1 * u2)) (min (u1 * l2) (u1 * u2)), min_le_right (u1 * l2) (u1 * u2)]
    have hhi : max (max g11 g12) (max g21 g22) ≤ mx + 2 * Bx * By * (1 / 2 : ℝ) ^ W := by
      refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
      · linarith [le_max_left (max (l1 * l2) (l1 * u2)) (max (u1 * l2) (u1 * u2)), le_max_left (l1 * l2) (l1 * u2)]
      · linarith [le_max_left (max (l1 * l2) (l1 * u2)) (max (u1 * l2) (u1 * u2)), le_max_right (l1 * l2) (l1 * u2)]
      · linarith [le_max_right (max (l1 * l2) (l1 * u2)) (max (u1 * l2) (u1 * u2)), le_max_left (u1 * l2) (u1 * u2)]
      · linarith [le_max_right (max (l1 * l2) (l1 * u2)) (max (u1 * l2) (u1 * u2)), le_max_right (u1 * l2) (u1 * u2)]
    linarith

/-! ### Complex operations -/

/-- `z + z'`. -/
def cAdd (V : ℕ) (p q : CEncl) : CEncl := (Encl.add V p.1 q.1, Encl.add V p.2 q.2)

/-- `z − z'`. -/
def cSub (V : ℕ) (p q : CEncl) : CEncl := (Encl.sub V p.1 q.1, Encl.sub V p.2 q.2)

/-- `z z'`. -/
def cMul (V : ℕ) (p q : CEncl) : CEncl :=
  (Encl.sub V (enclMulAny V p.1 q.1) (enclMulAny V p.2 q.2), Encl.add V (enclMulAny V p.1 q.2) (enclMulAny V p.2 q.1))

/-- `|z|²`. -/
def cNorm (V : ℕ) (p : CEncl) : Encl := Encl.add V (enclMulAny V p.1 p.1) (enclMulAny V p.2 p.2)

/-- `1/z`, valid if the lower end of `|z|²` is positive. -/
def cInv (V : ℕ) (q : CEncl) : CEncl := (Encl.divPos V q.1 (cNorm V q), Encl.divPos V (negE q.2) (cNorm V q))

/-- `z/z'`, valid if the lower end of `|z'|²` is positive. -/
def cDiv (V : ℕ) (p q : CEncl) : CEncl := cMul V p (cInv V q)

/-- The conjugate. -/
def conjC (p : CEncl) : CEncl := (p.1, negE p.2)

section Sound

variable {V : ℕ} {p q : CEncl} {z z' : ℂ}

theorem cAdd_isC (hV : V ≠ 0) (hp : IsC p z) (hq : IsC q z') : IsC (cAdd V p q) (z + z') :=
  have : NeZero V := ⟨hV⟩
  ⟨hp.1.add hq.1, hp.2.add hq.2⟩

theorem cSub_isC (hV : V ≠ 0) (hp : IsC p z) (hq : IsC q z') : IsC (cSub V p q) (z - z') :=
  have : NeZero V := ⟨hV⟩
  ⟨hp.1.sub hq.1, hp.2.sub hq.2⟩

theorem cMul_isC (hV : V ≠ 0) (hp : IsC p z) (hq : IsC q z') : IsC (cMul V p q) (z * z') := by
  have : NeZero V := ⟨hV⟩
  unfold IsC
  rw [Complex.mul_re, Complex.mul_im]
  exact ⟨(enclMulAny_spec hp.1 hq.1 hV).sub (enclMulAny_spec hp.2 hq.2 hV),
    (enclMulAny_spec hp.1 hq.2 hV).add (enclMulAny_spec hp.2 hq.1 hV)⟩

theorem cNorm_isEncl (hV : V ≠ 0) (hp : IsC p z) : IsEncl (cNorm V p) (Complex.normSq z) := by
  have : NeZero V := ⟨hV⟩
  rw [Complex.normSq_apply]
  exact (enclMulAny_spec hp.1 hp.1 hV).add (enclMulAny_spec hp.2 hp.2 hV)

theorem conjC_isC (h : IsC p z) : IsC (conjC p) ((starRingEnd ℂ) z) :=
  ⟨by rw [Complex.conj_re]; exact h.1, by rw [Complex.conj_im]; exact isEncl_neg h.2⟩

theorem cInv_isC (hV : V ≠ 0) (hq : IsC q z) (h : lt zero (cNorm V q).1 = true) : IsC (cInv V q) z⁻¹ := by
  have : NeZero V := ⟨hV⟩
  have hn := isEnclPos_of_lt' (cNorm_isEncl hV hq) h
  unfold IsC
  rw [Complex.inv_re, Complex.inv_im]
  exact ⟨hq.1.divPos hn, (isEncl_neg hq.2).divPos hn⟩

theorem cDiv_isC (hV : V ≠ 0) (hp : IsC p z) (hq : IsC q z') (h : lt zero (cNorm V q).1 = true) : IsC (cDiv V p q) (z / z') := by
  rw [div_eq_mul_inv]
  exact cMul_isC hV hp (cInv_isC hV hq h)

end Sound

/-! ### Widths -/

/-- Both parts are enclosed with widths at most `ε`. -/
def CW (q : CEncl) (z : ℂ) (ε : ℝ) : Prop := AEncl q.1 z.re ε ∧ AEncl q.2 z.im ε

/-- Both parts are enclosed with widths at most `r |z|`. -/
def RC (q : CEncl) (z : ℂ) (r : ℝ) : Prop := CW q z (r * ‖z‖)

theorem CW.isC {q : CEncl} {z : ℂ} {ε : ℝ} (h : CW q z ε) : IsC q z := ⟨h.1.isEncl, h.2.isEncl⟩

theorem CW.mono {q : CEncl} {z : ℂ} {ε ε' : ℝ} (h : CW q z ε) (he : ε ≤ ε') : CW q z ε' := ⟨h.1.mono he, h.2.mono he⟩

theorem CW.nonneg {q : CEncl} {z : ℂ} {ε : ℝ} (h : CW q z ε) : 0 ≤ ε := h.1.width_nonneg

theorem RC.mono {q : CEncl} {z : ℂ} {r r' : ℝ} (h : RC q z r) (he : r ≤ r') : RC q z r' :=
  CW.mono h (mul_le_mul_of_nonneg_right he (norm_nonneg z))

theorem AEncl.negE {a : Encl} {x ε : ℝ} (h : AEncl a x ε) : AEncl (negE a) (-x) ε := by
  obtain ⟨l, u, hl, hu, h1, h2, h3⟩ := h
  exact ⟨-u, -l, toVal_neg_of_coe hu, toVal_neg_of_coe hl, by linarith, by linarith, by linarith⟩

theorem CW.conj {q : CEncl} {z : ℂ} {ε : ℝ} (h : CW q z ε) : CW (conjC q) ((starRingEnd ℂ) z) ε :=
  ⟨by rw [Complex.conj_re]; exact h.1, by rw [Complex.conj_im]; exact h.2.negE⟩

theorem RC.conj {q : CEncl} {z : ℂ} {r : ℝ} (h : RC q z r) : RC (conjC q) ((starRingEnd ℂ) z) r := by
  unfold RC
  rw [Complex.norm_conj]
  exact CW.conj h

section Width

variable {V : ℕ} {p q : CEncl} {z z' : ℂ} {ε ε' : ℝ}

theorem CW.add (hV : V ≠ 0) (hp : CW p z ε) (hq : CW q z' ε') {B : ℝ} (hB : ‖z + z'‖ + ε + ε' ≤ B) :
    CW (cAdd V p q) (z + z') (ε + ε' + 4 * B * (1 / 2 : ℝ) ^ V) := by
  have : NeZero V := ⟨hV⟩
  exact ⟨hp.1.add hq.1 (by rw [← Complex.add_re]; linarith [Complex.abs_re_le_norm (z + z')]),
    hp.2.add hq.2 (by rw [← Complex.add_im]; linarith [Complex.abs_im_le_norm (z + z')])⟩

theorem CW.sub (hV : V ≠ 0) (hp : CW p z ε) (hq : CW q z' ε') {B : ℝ} (hB : ‖z - z'‖ + ε + ε' ≤ B) :
    CW (cSub V p q) (z - z') (ε + ε' + 4 * B * (1 / 2 : ℝ) ^ V) := by
  have : NeZero V := ⟨hV⟩
  exact ⟨hp.1.sub hq.1 (by rw [← Complex.sub_re]; linarith [Complex.abs_re_le_norm (z - z')]),
    hp.2.sub hq.2 (by rw [← Complex.sub_im]; linarith [Complex.abs_im_le_norm (z - z')])⟩

/-- **The product**: the width is `2 (ε B' + B ε')` up to the rounding. -/
theorem CW.mul (hV : V ≠ 0) (hu : (1 / 2 : ℝ) ^ V ≤ 1 / 8) (hp : CW p z ε) (hq : CW q z' ε') {B B' : ℝ} (hB : ‖z‖ + ε ≤ B)
    (hB' : ‖z'‖ + ε' ≤ B') : CW (cMul V p q) (z * z') (2 * (ε * B' + B * ε') + 32 * B * B' * (1 / 2 : ℝ) ^ V) := by
  have : NeZero V := ⟨hV⟩
  have he := hp.nonneg
  have he' := hq.nonneg
  have hn := norm_nonneg z
  have hn' := norm_nonneg z'
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V := by positivity
  set u := (1 / 2 : ℝ) ^ V with hudef
  have x1 := Complex.abs_re_le_norm z
  have y1 := Complex.abs_im_le_norm z
  have x2 := Complex.abs_re_le_norm z'
  have y2 := Complex.abs_im_le_norm z'
  have m11 := AEncl.mulAny hV hp.1 hq.1 (Bx := B) (By := B') (by linarith) (by linarith)
  have m22 := AEncl.mulAny hV hp.2 hq.2 (Bx := B) (By := B') (by linarith) (by linarith)
  have m12 := AEncl.mulAny hV hp.1 hq.2 (Bx := B) (By := B') (by linarith) (by linarith)
  have m21 := AEncl.mulAny hV hp.2 hq.1 (Bx := B) (By := B') (by linarith) (by linarith)
  rw [← hudef] at m11 m22 m12 m21
  set m := ε * B' + B * ε' + 4 * B * B' * u with hm
  have hB0 : 0 ≤ B := by linarith
  have hB0' : 0 ≤ B' := by linarith
  have hBB : 0 ≤ B * B' := mul_nonneg hB0 hB0'
  have hm0 : 0 ≤ m := by positivity
  have hmle : m ≤ 5 / 2 * (B * B') := by
    have e1 : ε * B' ≤ B * B' := mul_le_mul_of_nonneg_right (by linarith) hB0'
    have e2 : B * ε' ≤ B * B' := mul_le_mul_of_nonneg_left (by linarith) hB0
    have e3 : 4 * B * B' * u ≤ 1 / 2 * (B * B') := by nlinarith
    linarith
  have hzz : ‖z * z'‖ ≤ B * B' := by
    rw [norm_mul]; exact mul_le_mul (by linarith) (by linarith) hn' hB0
  have hfin : m + m + 4 * (B * B' + 2 * m) * u ≤ 2 * (ε * B' + B * ε') + 32 * B * B' * u := by
    have : 8 * m * u ≤ 20 * (B * B') * u := by nlinarith
    rw [hm] at *
    nlinarith
  constructor
  · have := m11.sub (w := V) m22 (B := B * B' + 2 * m) (by
      rw [← Complex.mul_re]; linarith [Complex.abs_re_le_norm (z * z')])
    rw [← Complex.mul_re] at this
    exact this.mono (by rw [← hudef]; exact hfin)
  · have := m12.add (w := V) m21 (B := B * B' + 2 * m) (by
      rw [← Complex.mul_im]; linarith [Complex.abs_im_le_norm (z * z')])
    rw [← Complex.mul_im] at this
    exact this.mono (by rw [← hudef]; exact hfin)

/-- **The product, relative to the moduli.** -/
theorem RC.mul {r r' : ℝ} (hV : V ≠ 0) (hu : (1 / 2 : ℝ) ^ V ≤ 1 / 8) (hp : RC p z r) (hq : RC q z' r') (hr0 : 0 ≤ r) (hr : r ≤ 1)
    (_hr0' : 0 ≤ r') (hr' : r' ≤ 1) : RC (cMul V p q) (z * z') (2 * r + 2 * r' + 4 * r * r' + 128 * (1 / 2 : ℝ) ^ V) := by
  have hn := norm_nonneg z
  have hn' := norm_nonneg z'
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V := by positivity
  have h := CW.mul hV hu hp hq (B := (1 + r) * ‖z‖) (B' := (1 + r') * ‖z'‖) (by linarith) (by linarith)
  unfold RC
  refine h.mono ?_
  rw [norm_mul]
  set u := (1 / 2 : ℝ) ^ V
  have hnn : 0 ≤ ‖z‖ * ‖z'‖ := mul_nonneg hn hn'
  have e : 2 * (r * ‖z‖ * ((1 + r') * ‖z'‖) + (1 + r) * ‖z‖ * (r' * ‖z'‖)) + 32 * ((1 + r) * ‖z‖) * ((1 + r') * ‖z'‖) * u
      = (2 * r + 2 * r' + 4 * r * r' + 32 * (1 + r) * (1 + r') * u) * (‖z‖ * ‖z'‖) := by ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ hnn
  have : (1 + r) * (1 + r') ≤ 4 := by nlinarith
  nlinarith

end Width

/-- **The reciprocal, relative to the modulus.** -/
theorem RC.inv {V : ℕ} {q : CEncl} {z : ℂ} {r : ℝ} (hV : V ≠ 0) (hu : (1 / 2 : ℝ) ^ V ≤ 1 / 512) (hq : RC q z r) (hz : z ≠ 0)
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 64) :
    lt zero (cNorm V q).1 = true ∧ RC (cInv V q) z⁻¹ (38 * r + 138 * (1 / 2 : ℝ) ^ V) := by
  have : NeZero V := ⟨hV⟩
  set u := (1 / 2 : ℝ) ^ V with hudef
  have hu0 : (0 : ℝ) ≤ u := by positivity
  set n := ‖z‖ with hn
  have hn0 : 0 < n := norm_pos_iff.mpr hz
  have x1 := Complex.abs_re_le_norm z
  have y1 := Complex.abs_im_le_norm z
  rw [← hn] at x1 y1
  have hrn : 0 ≤ r * n := by positivity
  have hB : n + r * n ≤ (1 + r) * n := by linarith
  have mx := AEncl.mulAny hV hq.1 hq.1 (Bx := (1 + r) * n) (By := (1 + r) * n) (by linarith) (by linarith)
  have my := AEncl.mulAny hV hq.2 hq.2 (Bx := (1 + r) * n) (By := (1 + r) * n) (by linarith) (by linarith)
  rw [← hudef] at mx my
  set m := r * n * ((1 + r) * n) + (1 + r) * n * (r * n) + 4 * ((1 + r) * n) * ((1 + r) * n) * u with hm
  have hm0 : 0 ≤ m := by positivity
  have hmle : m ≤ n ^ 2 * (33 / 16 * r + 9 / 2 * u) := by
    have e : m = n ^ 2 * (2 * r * (1 + r) + 4 * (1 + r) ^ 2 * u) := by rw [hm]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : 2 * r * (1 + r) ≤ 33 / 16 * r := by nlinarith
    have h2 : 4 * (1 + r) ^ 2 ≤ 9 / 2 := by nlinarith
    nlinarith
  have hns : z.re * z.re + z.im * z.im = n ^ 2 := by
    rw [hn, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hmn : m ≤ n ^ 2 * (1 / 12) := by
    refine hmle.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith
  have hN := mx.add (w := V) my (B := n ^ 2 + 2 * m) (by rw [hns, abs_of_nonneg (by positivity)]; linarith)
  rw [hns, ← hudef] at hN
  set e := m + m + 4 * (n ^ 2 + 2 * m) * u with he
  have hele : e ≤ n ^ 2 * (33 / 8 * r + 14 * u) := by
    have : 4 * (n ^ 2 + 2 * m) * u ≤ n ^ 2 * (5 * u) := by nlinarith [sq_nonneg n]
    rw [he]; nlinarith
  have he5 : e ≤ n ^ 2 * (1 / 5) := by
    refine hele.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith
  have hn2 : 0 < n ^ 2 := by positivity
  have hpos : lt zero (cNorm V q).1 = true := by
    obtain ⟨l, h, hl, -, h1, h2, h3⟩ := hN
    exact (lt_eq_true_iff toVal_zero_real hl).mpr (by nlinarith)
  refine ⟨hpos, ?_⟩
  have hm2 : n ^ 2 / 2 ≤ n ^ 2 - e := by linarith
  have key : ∀ εa : ℝ, εa = r * n → εa / (n ^ 2 / 2) + 2 * n * e / (n ^ 2 / 2) ^ 2 + 4 * (2 * n / (n ^ 2 / 2)) * u
      ≤ (38 * r + 138 * u) * ‖z⁻¹‖ := fun εa hεa => by
    rw [norm_inv, ← hn, hεa]
    have e1 : r * n / (n ^ 2 / 2) + 2 * n * e / (n ^ 2 / 2) ^ 2 + 4 * (2 * n / (n ^ 2 / 2)) * u
        = (2 * r + 8 * (e / n ^ 2) + 16 * u) * n⁻¹ := by
      field_simp
      ring
    rw [e1]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hn0.le)
    have : e / n ^ 2 ≤ 33 / 8 * r + 14 * u := by rw [div_le_iff₀ hn2]; linarith
    linarith
  constructor
  · have := AEncl.divPos (W := V) hq.1 hN (m := n ^ 2 / 2) (Ba := 2 * n) (by positivity) hm2 (by nlinarith)
    have hval : z.re / n ^ 2 = (z⁻¹).re := by rw [Complex.inv_re, Complex.normSq_apply, hns]
    rw [← hudef, hval] at this
    exact this.mono (key _ rfl)
  · have := AEncl.divPos (W := V) hq.2.negE hN (m := n ^ 2 / 2) (Ba := 2 * n) (by positivity) hm2 (by rw [abs_neg]; nlinarith)
    have hval : -z.im / n ^ 2 = (z⁻¹).im := by rw [Complex.inv_im, Complex.normSq_apply, hns]
    rw [← hudef, hval] at this
    exact this.mono (key _ rfl)

/-- **The quotient, relative to the moduli.** -/
theorem RC.div {V : ℕ} {p q : CEncl} {z z' : ℂ} {r r' : ℝ} (hV : V ≠ 0) (hu : (1 / 2 : ℝ) ^ V ≤ 1 / 512) (hp : RC p z r)
    (hq : RC q z' r') (hz : z' ≠ 0) (hr0 : 0 ≤ r) (hr : r ≤ 1) (hr0' : 0 ≤ r') (hr' : r' ≤ 1 / 64) :
    lt zero (cNorm V q).1 = true ∧ RC (cDiv V p q) (z / z') (6 * r + 76 * r' + 404 * (1 / 2 : ℝ) ^ V) := by
  obtain ⟨h1, h2⟩ := RC.inv hV hu hq hz hr0' hr'
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V := by positivity
  refine ⟨h1, ?_⟩
  have := RC.mul hV (by linarith) hp h2 hr0 hr (by positivity) (by linarith)
  rw [← div_eq_mul_inv] at this
  refine this.mono ?_
  nlinarith

/-! ### Enclosures from correctly rounded functions -/

/-- A function of a float that rounds a real function. -/
abbrev RoundFn : Type := AzBigExpFloat → Nat → RoundingMode → AzBigExpFloat × Ordering

/-- `F` rounds `f` correctly at the floats whose values are in `S`. -/
def RoundsOn (F : RoundFn) (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ {y : AzBigExpFloat} {r : ℝ}, y.toVal = some (r : EReal) → r ∈ S → ∀ (p : ℕ) [NeZero p] (mode : RoundingMode),
    F y p mode = roundVal p mode (some ((f r : ℝ) : EReal))

theorem RoundsOn.mono {F : RoundFn} {f : ℝ → ℝ} {S S' : Set ℝ} (h : RoundsOn F f S) (hS : S' ⊆ S) : RoundsOn F f S' :=
  fun hy hr p _ mode => h hy (hS hr) p mode

/-- The enclosure of `f x` for an increasing `f`: the rounded values at the ends of the enclosure of `x`. -/
def monoEncl (F : RoundFn) (q : Encl) (w : ℕ) : Encl := ((F q.1 w .Floor).1, (F q.2 w .Ceiling).1)

/-- The enclosure of `f x` for a decreasing `f`. -/
def antiEncl (F : RoundFn) (q : Encl) (w : ℕ) : Encl := ((F q.2 w .Floor).1, (F q.1 w .Ceiling).1)

/-- The ends of the enclosure and the enclosed number are in `S`. -/
def EndsIn (q : Encl) (x : ℝ) (S : Set ℝ) : Prop :=
  ∀ {l h : ℝ}, q.1.toVal = some (l : EReal) → q.2.toVal = some (h : EReal) → l ∈ S ∧ h ∈ S ∧ x ∈ S

theorem endsIn_univ (q : Encl) (x : ℝ) : EndsIn q x Set.univ := fun _ _ => ⟨trivial, trivial, trivial⟩

/-- **The enclosure by an increasing function**, with its width for a Lipschitz constant `K`. -/
theorem monoEncl_w {F : RoundFn} {f : ℝ → ℝ} {S : Set ℝ} (hF : RoundsOn F f S) (hf : MonotoneOn f S) {q : Encl} {x ε : ℝ}
    (hq : AEncl q x ε) (hS : EndsIn q x S) {w : ℕ} (hw : w ≠ 0) {K Bf : ℝ}
    (hlip : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → f b - f a ≤ K * (b - a)) (hK : 0 ≤ K) (hB : ∀ a ∈ S, |f a| ≤ Bf) :
    AEncl (monoEncl F q w) (f x) (K * ε + 4 * Bf * (1 / 2 : ℝ) ^ w) := by
  have : NeZero w := ⟨hw⟩
  obtain ⟨l, h, hl, hh, h1, h2, h3⟩ := hq
  obtain ⟨sl, sh, sx⟩ := hS hl hh
  obtain ⟨u, hu, u1, u2⟩ := roundVal_floor_abs w (f l)
  obtain ⟨v, hv, v1, v2⟩ := roundVal_ceiling_abs w (f h)
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ w := by positivity
  have k1 := mul_le_mul_of_nonneg_right (hB l sl) hu0
  have k2 := mul_le_mul_of_nonneg_right (hB h sh) hu0
  have k3 := hlip l sl h sh (by linarith)
  have k4 : K * (h - l) ≤ K * ε := mul_le_mul_of_nonneg_left h3 hK
  refine ⟨u, v, ?_, ?_, u1.trans (hf sl sx h1), (hf sx sh h2).trans v1, by linarith⟩
  · show (F q.1 w .Floor).1.toVal = _
    rw [hF hl sl]; exact hu
  · show (F q.2 w .Ceiling).1.toVal = _
    rw [hF hh sh]; exact hv

/-- **The enclosure by a decreasing function**, with its width. -/
theorem antiEncl_w {F : RoundFn} {f : ℝ → ℝ} {S : Set ℝ} (hF : RoundsOn F f S) (hf : AntitoneOn f S) {q : Encl} {x ε : ℝ}
    (hq : AEncl q x ε) (hS : EndsIn q x S) {w : ℕ} (hw : w ≠ 0) {K Bf : ℝ}
    (hlip : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → f a - f b ≤ K * (b - a)) (hK : 0 ≤ K) (hB : ∀ a ∈ S, |f a| ≤ Bf) :
    AEncl (antiEncl F q w) (f x) (K * ε + 4 * Bf * (1 / 2 : ℝ) ^ w) := by
  have : NeZero w := ⟨hw⟩
  obtain ⟨l, h, hl, hh, h1, h2, h3⟩ := hq
  obtain ⟨sl, sh, sx⟩ := hS hl hh
  obtain ⟨u, hu, u1, u2⟩ := roundVal_floor_abs w (f h)
  obtain ⟨v, hv, v1, v2⟩ := roundVal_ceiling_abs w (f l)
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ w := by positivity
  have k1 := mul_le_mul_of_nonneg_right (hB l sl) hu0
  have k2 := mul_le_mul_of_nonneg_right (hB h sh) hu0
  have k3 := hlip l sl h sh (by linarith)
  have k4 : K * (h - l) ≤ K * ε := mul_le_mul_of_nonneg_left h3 hK
  refine ⟨u, v, ?_, ?_, u1.trans (hf sx sh h2), (hf sl sx h1).trans v1, by linarith⟩
  · show (F q.2 w .Floor).1.toVal = _
    rw [hF hh sh]; exact hu
  · show (F q.1 w .Ceiling).1.toVal = _
    rw [hF hl sl]; exact hv

theorem isEncl_to_aEncl {q : Encl} {x : ℝ} (h : IsEncl q x) : ∃ ε, AEncl q x ε := by
  obtain ⟨l, u, hl, hu, h1, h2⟩ := h
  exact ⟨u - l, l, u, hl, hu, h1, h2, le_rfl⟩

theorem monoEncl_spec {F : RoundFn} {f : ℝ → ℝ} {S : Set ℝ} (hF : RoundsOn F f S) (hf : MonotoneOn f S) {q : Encl} {x : ℝ}
    (hq : IsEncl q x) (hS : EndsIn q x S) {w : ℕ} (hw : w ≠ 0) : IsEncl (monoEncl F q w) (f x) := by
  have : NeZero w := ⟨hw⟩
  obtain ⟨l, h, hl, hh, h1, h2⟩ := hq
  obtain ⟨sl, sh, sx⟩ := hS hl hh
  obtain ⟨u, hu, u1, -⟩ := roundVal_floor_abs w (f l)
  obtain ⟨v, hv, v1, -⟩ := roundVal_ceiling_abs w (f h)
  refine ⟨u, v, ?_, ?_, u1.trans (hf sl sx h1), (hf sx sh h2).trans v1⟩
  · show (F q.1 w .Floor).1.toVal = _
    rw [hF hl sl]; exact hu
  · show (F q.2 w .Ceiling).1.toVal = _
    rw [hF hh sh]; exact hv

theorem antiEncl_spec {F : RoundFn} {f : ℝ → ℝ} {S : Set ℝ} (hF : RoundsOn F f S) (hf : AntitoneOn f S) {q : Encl} {x : ℝ}
    (hq : IsEncl q x) (hS : EndsIn q x S) {w : ℕ} (hw : w ≠ 0) : IsEncl (antiEncl F q w) (f x) := by
  have : NeZero w := ⟨hw⟩
  obtain ⟨l, h, hl, hh, h1, h2⟩ := hq
  obtain ⟨sl, sh, sx⟩ := hS hl hh
  obtain ⟨u, hu, u1, -⟩ := roundVal_floor_abs w (f h)
  obtain ⟨v, hv, v1, -⟩ := roundVal_ceiling_abs w (f l)
  refine ⟨u, v, ?_, ?_, u1.trans (hf sx sh h2), (hf sl sx h1).trans v1⟩
  · show (F q.2 w .Floor).1.toVal = _
    rw [hF hh sh]; exact hu
  · show (F q.1 w .Ceiling).1.toVal = _
    rw [hF hl sl]; exact hv

/-! ### Widening and upper bounds -/

/-- A product rounded up. -/
def mulUp (W : ℕ) (x y : AzBigExpFloat) : AzBigExpFloat := (mulPrecRound x y W .Ceiling).1

/-- An upper bound of a number, as a float. -/
def UpperOf (u : AzBigExpFloat) (x : ℝ) : Prop := ∃ v : ℝ, u.toVal = some (v : EReal) ∧ x ≤ v

/-- A float between `x` and `y`. -/
def Between (u : AzBigExpFloat) (x y : ℝ) : Prop := ∃ v : ℝ, u.toVal = some (v : EReal) ∧ x ≤ v ∧ v ≤ y

theorem Between.upperOf {u : AzBigExpFloat} {x y : ℝ} (h : Between u x y) : UpperOf u x := by
  obtain ⟨v, hv, h1, -⟩ := h
  exact ⟨v, hv, h1⟩

theorem Between.mul {W : ℕ} (hW : W ≠ 0) {u v : AzBigExpFloat} {x x' y y' : ℝ} (hu : Between u x x') (hv : Between v y y')
    (hx : 0 ≤ x) (hy : 0 ≤ y) : Between (mulUp W u v) (x * y) (x' * y' * (1 + 2 * (1 / 2 : ℝ) ^ W)) := by
  have : NeZero W := ⟨hW⟩
  obtain ⟨a, ha, a1, a2⟩ := hu
  obtain ⟨b, hb, b1, b2⟩ := hv
  obtain ⟨r, hr, h1, h2⟩ := mulCeiling_abs ha hb W
  have ha0 : 0 ≤ a := hx.trans a1
  have hb0 : 0 ≤ b := hy.trans b1
  have hab : a * b ≤ x' * y' := mul_le_mul a2 b2 hb0 (ha0.trans a2)
  rw [abs_of_nonneg (mul_nonneg ha0 hb0)] at h2
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ W := by positivity
  refine ⟨r, hr, (mul_le_mul a1 b1 hy ha0).trans h1, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right hab hu0]

theorem UpperOf.mul {W : ℕ} (hW : W ≠ 0) {u v : AzBigExpFloat} {x y : ℝ} (hu : UpperOf u x) (hv : UpperOf v y) (hx : 0 ≤ x)
    (hy : 0 ≤ y) : UpperOf (mulUp W u v) (x * y) := by
  have : NeZero W := ⟨hW⟩
  obtain ⟨a, ha, h1⟩ := hu
  obtain ⟨b, hb, h2⟩ := hv
  obtain ⟨r, hr, h3, -⟩ := mulCeiling_abs ha hb W
  exact ⟨r, hr, (mul_le_mul h1 h2 hy (hx.trans h1)).trans h3⟩

theorem mulUp_spec {W : ℕ} (hW : W ≠ 0) {x y : AzBigExpFloat} {xv yv a b : ℝ} (hx : x.toVal = some (xv : EReal))
    (hy : y.toVal = some (yv : EReal)) (ha : 0 ≤ a) (hax : a ≤ xv) (hb : 0 ≤ b) (hby : b ≤ yv) :
    ∃ r : ℝ, (mulUp W x y).toVal = some (r : EReal) ∧ a * b ≤ r :=
  UpperOf.mul hW ⟨xv, hx, hax⟩ ⟨yv, hy, hby⟩ ha hb

theorem IsEncl.upperOf {q : Encl} {x : ℝ} (h : IsEncl q x) : UpperOf q.2 x := by
  obtain ⟨l, u, -, hu, -, h2⟩ := h
  exact ⟨u, hu, h2⟩

/-- **The widening of an enclosure**, with its width. -/
theorem AEncl.widen {W : ℕ} (hW : W ≠ 0) {a : Encl} {x ε : ℝ} (ha : AEncl a x ε) {ρ : AzBigExpFloat} {ρv : ℝ}
    (hρ : ρ.toVal = some (ρv : EReal)) {z : ℝ} (hz : |z - x| ≤ ρv) {B : ℝ} (hB : |x| + ε + ρv ≤ B) :
    AEncl (Encl.widen W a (Encl.exact ρ)) z (ε + 2 * ρv + 4 * B * (1 / 2 : ℝ) ^ W) := by
  have : NeZero W := ⟨hW⟩
  obtain ⟨l, h, hl, hh, h1, h2, h3⟩ := ha
  obtain ⟨r, hr, r1, r2⟩ := subFloor_abs hl hρ W
  obtain ⟨s, hs, s1, s2⟩ := addCeiling_abs hh hρ W
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ W := by positivity
  have hx := abs_le.mp (le_refl |x|)
  have hz' := abs_le.mp hz
  have hρ0 : 0 ≤ ρv := (abs_nonneg _).trans hz
  have b1 : |l - ρv| ≤ B := by rw [abs_le]; constructor <;> linarith
  have b2 : |h + ρv| ≤ B := by rw [abs_le]; constructor <;> linarith
  refine ⟨r, s, hr, hs, by linarith, by linarith, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right b1 hu0, mul_le_mul_of_nonneg_right b2 hu0]

/-! ### Families -/

open Filter Topology

section Families

variable {a b : ℕ → Encl} {x y : ℕ → ℝ} {V : ℕ → ℕ}

theorem AW.mulAny (hV : ∀ w, w + 64 ≤ V w) (ha : AW a x) (hb : AW b y) :
    AW (fun w => enclMulAny (V w) (a w) (b w)) fun w => x w * y w := by
  obtain ⟨hx, ε₁, g1, e1⟩ := ha
  obtain ⟨hy, ε₂, g2, e2⟩ := hb
  refine ⟨hx.mul hy, fun w => ε₁ w * (|y w| + 1) + (|x w| + 1) * ε₂ w
    + 4 * (|x w| + 1) * (|y w| + 1) * (1 / 2 : ℝ) ^ V w, ?_, ?_⟩
  · exact ((g1.mul_pb (hy.abs.add (PB.const 1))).add
      (GS.pb_mul (hx.abs.add (PB.const 1)) g2)).add
      (GS.pb_mul (((hx.abs.add (PB.const 1)).const_mul 4).mul (hy.abs.add (PB.const 1)))
        (GS.half_pow hV))
  · filter_upwards [e1, e2, g1.eventually_le one_pos, g2.eventually_le one_pos] with w h1 h2 h3 h4
    exact AEncl.mulAny (by have := hV w; omega) h1 h2
      (by linarith [le_abs_self (ε₁ w)]) (by linarith [le_abs_self (ε₂ w)])

theorem AW.divPos (hV : ∀ w, w + 64 ≤ V w) (ha : AW a x) (hb : AW b y) (h1 : ∀ᶠ w in atTop, 1 ≤ y w) :
    AW (fun w => Encl.divPos (V w) (a w) (b w)) fun w => x w / y w := by
  obtain ⟨hx, ε₁, g1, e1⟩ := ha
  obtain ⟨hy, ε₂, g2, e2⟩ := hb
  refine ⟨?_, fun w => ε₁ w / (1 / 2) + (|x w| + 1) * ε₂ w / (1 / 2) ^ 2 + 4 * ((|x w| + 1) / (1 / 2)) * (1 / 2 : ℝ) ^ V w, ?_, ?_⟩
  · obtain ⟨C, k, hC⟩ := hx
    obtain ⟨W, hW⟩ := eventually_atTop.mp h1
    refine ⟨C + ∑ i ∈ Finset.range W, |x i / y i|, k, fun w => ?_⟩
    have hb1 : (1 : ℝ) ≤ ((w : ℝ) + 1) ^ k := one_le_pow₀ (by linarith [(Nat.cast_nonneg w : (0 : ℝ) ≤ w)])
    have hs0 : 0 ≤ ∑ i ∈ Finset.range W, |x i / y i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hC0 : 0 ≤ C := by
      have := (abs_nonneg _).trans (hC 0)
      simpa using this
    rcases lt_or_ge w W with hlt | hge
    · have : |x w / y w| ≤ ∑ i ∈ Finset.range W, |x i / y i| :=
        Finset.single_le_sum (f := fun i => |x i / y i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hlt)
      nlinarith
    · have hy1 := hW w hge
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < y w)]
      have : |x w| / y w ≤ |x w| := div_le_self (abs_nonneg _) hy1
      nlinarith [hC w]
  · have := ((g1.const_mul 2).add ((GS.pb_mul (hx.abs.add (PB.const 1)) g2).const_mul 4)).add
      (GS.pb_mul ((hx.abs.add (PB.const 1)).const_mul 8) (GS.half_pow hV))
    refine this.of_le (Eventually.of_forall fun w => le_of_eq ?_)
    congr 1
    ring
  · filter_upwards [e1, e2, g1.eventually_le one_pos, g2.eventually_le (by norm_num : (0 : ℝ) < 1 / 2), h1] with w k1 k2 k3 k4 k5
    have : NeZero (V w) := ⟨by have := hV w; omega⟩
    exact AEncl.divPos k1 k2 (by norm_num) (by linarith [le_abs_self (ε₂ w)]) (by linarith [le_abs_self (ε₁ w)])

theorem AW.negE (ha : AW a x) : AW (fun w => negE (a w)) fun w => -x w := by
  obtain ⟨hx, ε, g, e⟩ := ha
  exact ⟨hx.neg, ε, g, by filter_upwards [e] with w h using h.negE⟩

/-- A globally monotone Lipschitz function, by the rounded function at the ends. -/
theorem AW.mono (hV : ∀ w, w + 64 ≤ V w) (ha : AW a x) {F : RoundFn} {f : ℝ → ℝ} (hF : RoundsOn F f Set.univ) (hf : Monotone f)
    {K Bf : ℝ} (hlip : ∀ s t : ℝ, s ≤ t → f t - f s ≤ K * (t - s)) (hK : 0 ≤ K) (hB : ∀ s, |f s| ≤ Bf) :
    AW (fun w => monoEncl F (a w) (V w)) fun w => f (x w) := by
  obtain ⟨hx, ε, g, e⟩ := ha
  refine ⟨(PB.const Bf).of_abs_le fun w => (hB _).trans (le_abs_self _), fun w => K * ε w + 4 * Bf * (1 / 2 : ℝ) ^ V w,
    (g.const_mul K).add ((GS.half_pow hV).const_mul (4 * Bf)), ?_⟩
  filter_upwards [e] with w h
  exact monoEncl_w hF (hf.monotoneOn _) h (endsIn_univ _ _) (by have := hV w; omega) (fun s _ t _ hst => hlip s t hst) hK
    fun s _ => hB s

end Families

end Azurite.AzBigExpFloat
