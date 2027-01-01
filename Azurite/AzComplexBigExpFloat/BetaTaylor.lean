/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.BetaExact
public import Azurite.AzComplexBigExpFloat.DigammaNear
public import Azurite.AzComplexBigExpFloat.GammaTaylor

@[expose] public section

/-!
# The complex beta function next to the integers, by Taylor polynomials

`B(a, b) = Γ(a)Γ(b)/Γ(a + b)` with an argument next to an integer is close to a rational function of the arguments, whose parts can be
floats.  As in `GammaTaylor.lean`, that function is split off and evaluated in interval arithmetic with as many bits as the distances
need, and the remaining factor is a Taylor polynomial:

* **both arguments next to integers**, `a = k + x`, `b = l + y` (`bothBox`): the factor is
  `Γ(1 + x)Γ(1 + y)/Γ(1 + x + y) = 1 − (π²/6) x y + ζ(3) x y (x + y)` up to `2^11 |x||y| max(|x|, |y|)²` (`CGamma.triple_expansion`);
  the cubic term decides where `x` and `y` are both imaginary;
* **one of them**, `a = k + x` (`oneBox`), with `c = b + k`: the factor is `Γ(1 + x)Γ(c)/Γ(c + x) = 1 + (ψ(1) − ψ(c)) x + …`, to the
  first order for a complex `c` and to the second for a real one (`quotBox`, `CGamma.quot_expansion_one`,
  `CGamma.quot_expansion_real`), and `Γ(b)/Γ(c)` is a product of `|k|` factors.  The remainder needs the distance `2^(−d)` of `c` to the
  poles of `ψ` (`poleExp?`).

`bothTry` and `oneTry` are the paths from the enclosures of the distances, and `betaTay?` combines them for floats (`betaTay?_eq`).  The
exponents must be moderate; `BetaGap.lean` covers the others.
-/

namespace Azurite.AzBigExpFloat

open Finset

/-! ### Shifts of `Γ` -/

/-- `b (b + 1) ⋯ (b + m − 1)`. -/
def riseBox (V : ℕ) (X : CEncl) : ℕ → CEncl
  | 0 => natC 1
  | m + 1 => cMul V (riseBox V X m) (cAdd V X (natC m))

theorem riseBox_isC {V : ℕ} (hV : V ≠ 0) {X : CEncl} {x : ℂ} (hx : IsC X x) (m : ℕ) : IsC (riseBox V X m) (∏ j ∈ range m, (x + j)) := by
  induction m with
  | zero => exact oneC_isC
  | succ m ih => rw [prod_range_succ]; exact cMul_isC hV ih (cAdd_isC hV hx (natC_isC m))

theorem Gamma_rise {b : ℂ} (hb : ∀ j : ℕ, b + j ≠ 0) (m : ℕ) : Complex.Gamma (b + m) = (∏ j ∈ range m, (b + j)) * Complex.Gamma b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, show b + ((m + 1 : ℕ) : ℂ) = b + m + 1 by push_cast; ring, Complex.Gamma_add_one _ (hb m), ih]; ring

/-- The numerator of `Γ(b)/Γ(c)`, `c = b + k`. -/
noncomputable def shN (k : ℤ) (c : ℂ) : ℂ := if 0 ≤ k then 1 else ∏ j ∈ range (-k).toNat, (c + j)
/-- Its denominator. -/
noncomputable def shD (k : ℤ) (b : ℂ) : ℂ := if 0 ≤ k then ∏ j ∈ range k.toNat, (b + j) else 1

theorem shift_eq {b c : ℂ} {k : ℤ} (hc : c = b + k) (hb0 : ∀ j : ℕ, b + j ≠ 0) (hc0 : ∀ j : ℕ, c + j ≠ 0) :
    Complex.Gamma b * shD k b = Complex.Gamma c * shN k c := by
  unfold shN shD
  split_ifs with h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [hc, Int.toNat_natCast, Int.cast_natCast, Gamma_rise hb0]; ring
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨(-k).toNat, by omega⟩
    have e : b = c + m := by rw [hc, hm]; push_cast; ring
    rw [e, show (-k).toNat = m by omega, Gamma_rise hc0]; ring

/-- The enclosure of `shN`. -/
def shNBox (V : ℕ) (k : ℤ) (C : CEncl) : CEncl := if 0 ≤ k then natC 1 else riseBox V C (-k).toNat
/-- The enclosure of `shD`. -/
def shDBox (V : ℕ) (k : ℤ) (B : CEncl) : CEncl := if 0 ≤ k then riseBox V B k.toNat else natC 1

theorem shNBox_isC {V : ℕ} (hV : V ≠ 0) (k : ℤ) {X : CEncl} {x : ℂ} (hx : IsC X x) : IsC (shNBox V k X) (shN k x) := by
  unfold shNBox shN; split_ifs
  · exact oneC_isC
  · exact riseBox_isC hV hx _

theorem shDBox_isC {V : ℕ} (hV : V ≠ 0) (k : ℤ) {X : CEncl} {x : ℂ} (hx : IsC X x) : IsC (shDBox V k X) (shD k x) := by
  unfold shDBox shD; split_ifs
  · exact riseBox_isC hV hx _
  · exact oneC_isC

theorem gamma_one_add_ne {x : ℂ} (hx : ‖x‖ ≤ 1 / 8) : Complex.Gamma (1 + x) ≠ 0 :=
  Complex.Gamma_ne_zero (DLMF.not_mem_gammaPoles.mp (CGamma.not_pole_of_dist (by norm_num : (0 : ℝ) < 7 / 8) (CGamma.one_add_dist hx)))

/-- `Γ(k + x) D(x) = N(x) Γ(1 + x)`. -/
theorem gamma_split {k : ℤ} {x : ℂ} (hx : ‖x‖ ≤ 1 / 8) (hD : denC k x ≠ 0) :
    Complex.Gamma (k + x) = numC k x * Complex.Gamma (1 + x) / denC k x := by
  have hs := recip_gamma_split k x
  have hG1 := gamma_one_add_ne hx
  have hR0 : (Complex.Gamma (k + x))⁻¹ ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hs
    exact mul_ne_zero hD (inv_ne_zero hG1) hs.symm
  have hG0 : Complex.Gamma (k + x) ≠ 0 := fun h0 => hR0 (by rw [h0, inv_zero])
  rw [eq_div_iff hD]
  field_simp at hs; linear_combination -hs

theorem ne_zero_of_normPos {V : ℕ} (hV : V ≠ 0) {q : CEncl} {z : ℂ} (h : IsC q z) (hp : lt zero (cNorm V q).1 = true) : z ≠ 0 :=
  Complex.normSq_pos.mp (pos_of_isEnclPos (isEnclPos_of_lt' (cNorm_isEncl hV h) hp))

/-! ### Both arguments next to integers -/

/-- The enclosure of `ζ(3) = −ψ″(1)/2`. -/
def zeta3E (W : ℕ) : Option Encl := (polygammaEncl 2 one true W).map fun G => enclMulAny W (ptEncl halfF) (negE G)

theorem zeta3E_spec {W : ℕ} (hW : 64 ≤ W) {Z : Encl} (h : zeta3E W = some Z) : IsEncl Z CGamma.zeta3C := by
  obtain ⟨G, hG, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 := polygammaEncl_spec (by norm_num) toVal_one' (fun _ => one_pos) (fun h => by cases h) hW hG
  rw [show CGamma.zeta3C = 1 / 2 * (-polygammaR 2 1) by unfold CGamma.zeta3C; ring]
  exact enclMulAny_spec (ptEncl_spec toVal_halfF) (isEncl_neg h1) (by omega)

/-- `−(π²/6) x y + ζ(3) x y (x + y)` with its error, from the enclosures of `ζ(3)`, `x`, `y` and `x + y`. -/
def tripleGen (V W ex ey : ℕ) (Z₃ : Encl) (X Y T : CEncl) : CEncl :=
  let Z := divE W (enclMulAny W (Encl.pi W) (Encl.pi W)) (Encl.exact (ofAzNat (AzNat.ofNat 6)))
  let M := cAdd V (cMul V (negE Z, ptEncl zero) (cMul V X Y)) (cMul V (Z₃, ptEncl zero) (cMul V (cMul V X Y) T))
  let ε := ptEncl (remF (ex + ey + 2 * min ex ey - 11))
  (Encl.widen V M.1 ε, Encl.widen V M.2 ε)

/-- A number within the widened box of another. -/
theorem widen_isC {V : ℕ} (hV : V ≠ 0) {M : CEncl} {m z : ℂ} (hM : IsC M m) {E : ℤ} (h : ‖z - m‖ ≤ (2 : ℝ) ^ (-E)) :
    IsC (Encl.widen V M.1 (ptEncl (remF E)), Encl.widen V M.2 (ptEncl (remF E))) z := by
  have : NeZero V := ⟨hV⟩
  exact ⟨hM.1.widen (remF_isEncl0 E) (by rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans h),
    hM.2.widen (remF_isEncl0 E) (by rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans h)⟩

theorem zeta2E_spec {W : ℕ} (hW : 64 ≤ W) :
    IsEncl (divE W (enclMulAny W (Encl.pi W) (Encl.pi W)) (Encl.exact (ofAzNat (AzNat.ofNat 6)))) (Real.pi ^ 2 / 6) := by
  have hw0 : W ≠ 0 := by omega
  have hπ := (enclosesPos_pi hW).encloses0.encloses
  have h := divEncl_isEncl (A := fun _ => enclMulAny W (Encl.pi W) (Encl.pi W)) (B := fun _ => Encl.exact (ofAzNat (AzNat.ofNat 6))) hW
    (enclMulAny_spec hπ hπ hw0) (isEnclPos_exact (toVal_ofAzNat_ofNat 6) (by norm_num))
  have e : Real.pi ^ 2 / 6 = Real.pi * Real.pi / ((6 : ℕ) : ℝ) := by push_cast; ring
  rw [e]; exact h

theorem half_pow_eq (e : ℕ) : (1 / 2 : ℝ) ^ e = (2 : ℝ) ^ (-(e : ℤ)) := by rw [zpow_neg, zpow_natCast, one_div, inv_pow]

theorem half_pow_le_of {e m : ℕ} (h : m ≤ e) {t : ℝ} (ht : t ≤ (1 / 2 : ℝ) ^ e) : t ≤ (1 / 2 : ℝ) ^ m :=
  ht.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)

theorem tripleGen_isC {V W ex ey : ℕ} (hV : V ≠ 0) (hW : 64 ≤ W) {Z₃ : Encl} (hZ₃ : IsEncl Z₃ CGamma.zeta3C) {X Y T : CEncl} {x y : ℂ} (hX : IsC X x)
    (hY : IsC Y y) (hT' : IsC T (x + y)) (hex : 5 ≤ ex) (hey : 5 ≤ ey)
    (hx : ‖x‖ ≤ (1 / 2 : ℝ) ^ ex) (hy : ‖y‖ ≤ (1 / 2 : ℝ) ^ ey) :
    IsC (tripleGen V W ex ey Z₃ X Y T) (Complex.Gamma (1 + x) * Complex.Gamma (1 + y) / Complex.Gamma (1 + x + y) - 1) := by
  have hZ : IsC (negE (divE W (enclMulAny W (Encl.pi W) (Encl.pi W)) (Encl.exact (ofAzNat (AzNat.ofNat 6)))), ptEncl zero) (-((Real.pi ^ 2 / 6 : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_neg]
    exact ⟨by rw [Complex.ofReal_re]; exact isEncl_neg (zeta2E_spec hW), by rw [Complex.ofReal_im]; exact ptEncl_spec toVal_zero_real⟩
  have hZ3 : IsC (Z₃, ptEncl zero) (CGamma.zeta3C : ℂ) :=
    ⟨by rw [Complex.ofReal_re]; exact hZ₃, by rw [Complex.ofReal_im]; exact ptEncl_spec toVal_zero_real⟩
  have h32 : (1 / 2 : ℝ) ^ 5 = 1 / 32 := by norm_num
  have hT := CGamma.triple_expansion (x := x) (y := y) (by rw [← h32]; exact half_pow_le_of hex hx) (by rw [← h32]; exact half_pow_le_of hey hy)
  refine widen_isC hV (cAdd_isC hV (cMul_isC hV hZ (cMul_isC hV hX hY)) (cMul_isC hV hZ3 (cMul_isC hV (cMul_isC hV hX hY) hT'))) ?_
  rw [show ∀ G a b : ℂ, G - 1 - (-a * (x * y) + b) = G - (1 - a * (x * y) + b) by intros; ring]
  refine hT.trans ?_
  have hs : ‖x‖ + ‖y‖ ≤ 2 * (1 / 2 : ℝ) ^ min ex ey := by linarith [half_pow_le_of (min_le_left ex ey) hx, half_pow_le_of (min_le_right ex ey) hy]
  have hxy : ‖x‖ * ‖y‖ ≤ (1 / 2 : ℝ) ^ ex * (1 / 2 : ℝ) ^ ey := mul_le_mul hx hy (norm_nonneg _) (by positivity)
  have e : (2 : ℝ) ^ (-((ex : ℤ) + ey + 2 * ((min ex ey : ℕ) : ℤ) - 11)) = 2048 * ((1 / 2 : ℝ) ^ ex * (1 / 2 : ℝ) ^ ey * ((1 / 2 : ℝ) ^ min ex ey) ^ 2) := by
    rw [half_pow_eq, half_pow_eq, half_pow_eq, sq, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num),
      show (2048 : ℝ) = 2 ^ (11 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    congr 1; push_cast; ring
  rw [e]
  calc 310 * (‖x‖ * ‖y‖) * (‖x‖ + ‖y‖) ^ 2 ≤ 310 * ((1 / 2 : ℝ) ^ ex * (1 / 2 : ℝ) ^ ey) * (2 * (1 / 2 : ℝ) ^ min ex ey) ^ 2 :=
        mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hs 2) (by positivity) (by positivity)
    _ ≤ _ := by nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ ex * (1 / 2 : ℝ) ^ ey * ((1 / 2 : ℝ) ^ min ex ey) ^ 2 by positivity]

/-- The imaginary part of `tripleGen` for a real `y`: a multiple of `Im x`, up to an error that is one as well. -/
def tripleIm (V W ex ey : ℕ) (Z₃ : Encl) (X Y : CEncl) : Encl :=
  let Z := divE W (enclMulAny W (Encl.pi W) (Encl.pi W)) (Encl.exact (ofAzNat (AzNat.ofNat 6)))
  enclMulAny V X.2 (enclMulAny V Y.1 (Encl.widen V (Encl.add V (negE Z) (enclMulAny V Z₃ (Encl.add V (Encl.add V X.1 X.1) Y.1)))
    (ptEncl (remF (2 * min ex ey - 15)))))

theorem tripleIm_isEncl {V W ex ey : ℕ} (hV : V ≠ 0) (hW : 64 ≤ W) {Z₃ : Encl} (hZ₃ : IsEncl Z₃ CGamma.zeta3C) {X Y : CEncl} {x y : ℂ} (hX : IsC X x)
    (hY : IsC Y y) (hyi : y.im = 0) (hex : 7 ≤ ex) (hey : 7 ≤ ey) (hx : ‖x‖ ≤ (1 / 2 : ℝ) ^ ex) (hy : ‖y‖ ≤ (1 / 2 : ℝ) ^ ey) :
    IsEncl (tripleIm V W ex ey Z₃ X Y) (Complex.Gamma (1 + x) * Complex.Gamma (1 + y) / Complex.Gamma (1 + x + y) - 1).im := by
  have : NeZero V := ⟨hV⟩
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, y = t := ⟨y.re, by apply Complex.ext <;> simp [hyi]⟩
  have h7 : (1 / 2 : ℝ) ^ 7 = 1 / 128 := by norm_num
  have hyn : ‖(t : ℂ)‖ = |t| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hx' : ‖x‖ ≤ 1 / 128 := by rw [← h7]; exact half_pow_le_of hex hx
  have hy' : |t| ≤ 1 / 128 := by rw [← h7, ← hyn]; exact half_pow_le_of hey hy
  have hB := CGamma.triple_expansion_im hx' hy'
  generalize Complex.Gamma (1 + x) * Complex.Gamma (1 + t) / Complex.Gamma (1 + x + t) = G at hB ⊢
  have hs : ‖x‖ + |t| ≤ 2 * (1 / 2 : ℝ) ^ min ex ey := by
    rw [← hyn]; linarith [half_pow_le_of (min_le_left ex ey) hx, half_pow_le_of (min_le_right ex ey) hy]
  have e1 : (2 : ℝ) ^ (-(2 * ((min ex ey : ℕ) : ℤ) - 15)) = 32768 * ((1 / 2 : ℝ) ^ min ex ey) ^ 2 := by
    rw [half_pow_eq, ← zpow_natCast, ← zpow_mul, show (32768 : ℝ) = 2 ^ (15 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have hs2 : 5580 * (‖x‖ + |t|) ^ 2 ≤ (2 : ℝ) ^ (-(2 * ((min ex ey : ℕ) : ℤ) - 15)) := by
    rw [e1]
    have := pow_le_pow_left₀ (by positivity) hs 2
    nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ min ex ey)]
  have hpoly : (1 - ((Real.pi ^ 2 / 6 : ℝ) : ℂ) * (x * t) + (CGamma.zeta3C : ℂ) * (x * t * (x + t))).im =
      x.im * (t * (-(Real.pi ^ 2 / 6) + CGamma.zeta3C * (x.re + x.re + t))) := by
    simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re]
    ring
  rw [Complex.sub_im, hpoly] at hB
  rw [Complex.sub_im, Complex.one_im, sub_zero]
  have hin := (isEncl_neg (zeta2E_spec hW)).add (w := V) (enclMulAny_spec hZ₃ ((hX.1.add (w := V) hX.1).add (w := V) hY.1) hV)
  rw [Complex.ofReal_re] at hin
  have hY1 := hY.1
  rw [Complex.ofReal_re] at hY1
  have fin : ∀ z : ℝ, |z - (-(Real.pi ^ 2 / 6) + CGamma.zeta3C * (x.re + x.re + t))| ≤ (2 : ℝ) ^ (-(2 * ((min ex ey : ℕ) : ℤ) - 15)) → G.im = x.im * (t * z) →
      IsEncl (tripleIm V W ex ey Z₃ X Y) G.im := fun z hz e => by
    rw [e]
    have := enclMulAny_spec hX.2 (enclMulAny_spec hY1 (hin.widen (w := V) (remF_isEncl0 _) hz) hV) hV
    unfold tripleIm; push_cast at this ⊢; exact this
  by_cases h0 : x.im * t = 0
  · refine fin _ (by rw [sub_self, abs_zero]; positivity) ?_
    have h1 : |x.im| * (5580 * |t| * (‖x‖ + |t|) ^ 2) = 0 := by
      rw [show |x.im| * (5580 * |t| * (‖x‖ + |t|) ^ 2) = |x.im * t| * (5580 * (‖x‖ + |t|) ^ 2) by rw [abs_mul]; ring, h0]; simp
    rw [h1] at hB
    have := abs_eq_zero.mp (le_antisymm hB (abs_nonneg _))
    linarith
  · obtain ⟨hv, ht⟩ := mul_ne_zero_iff.mp h0
    refine fin (G.im / (x.im * t)) ?_ (by field_simp)
    have hp : 0 < |x.im * t| := abs_pos.mpr h0
    rw [← mul_le_mul_iff_of_pos_left hp, ← abs_mul]
    have e2 : x.im * t * (G.im / (x.im * t) - (-(Real.pi ^ 2 / 6) + CGamma.zeta3C * (x.re + x.re + t))) =
        G.im - x.im * (t * (-(Real.pi ^ 2 / 6) + CGamma.zeta3C * (x.re + x.re + t))) := by field_simp
    rw [e2]
    refine hB.trans ?_
    rw [show |x.im| * (5580 * |t| * (‖x‖ + |t|) ^ 2) = |x.im * t| * (5580 * (‖x‖ + |t|) ^ 2) by rw [abs_mul]; ring]
    exact mul_le_mul_of_nonneg_left hs2 (abs_nonneg _)

/-- Is the enclosure the number `0`? -/
def isZeroE (E : Encl) : Bool := E.1.isZero && E.2.isZero

theorem eq_zero_of_isZeroE {E : Encl} {x : ℝ} (h : isZeroE E = true) (hE : IsEncl E x) : x = 0 := by
  obtain ⟨l, u, hl, hu, h1, h2⟩ := hE
  unfold isZeroE at h
  rw [Bool.and_eq_true, isZero_iff_toVal, isZero_iff_toVal, hl, hu] at h
  have a1 : l = 0 := by exact_mod_cast Option.some.inj h.1
  have a2 : u = 0 := by exact_mod_cast Option.some.inj h.2
  linarith

/-- The enclosure of `Γ(1 + x)Γ(1 + y)/Γ(1 + x + y) − 1`: `tripleGen`, with the imaginary part from `tripleIm` if `x` or `y` is real. -/
def tripleBox0 (V W ex ey : ℕ) (Z₃ : Encl) (X Y T : CEncl) : CEncl :=
  ((tripleGen V W ex ey Z₃ X Y T).1,
    if 7 ≤ min ex ey ∧ isZeroE Y.2 then tripleIm V W ex ey Z₃ X Y
    else if 7 ≤ min ex ey ∧ isZeroE X.2 then tripleIm V W ey ex Z₃ Y X else (tripleGen V W ex ey Z₃ X Y T).2)

theorem tripleBox0_isC {V W ex ey : ℕ} (hV : V ≠ 0) (hW : 64 ≤ W) {Z₃ : Encl} (hZ₃ : IsEncl Z₃ CGamma.zeta3C) {X Y T : CEncl} {x y : ℂ} (hX : IsC X x)
    (hY : IsC Y y) (hT' : IsC T (x + y)) (hex : 5 ≤ ex) (hey : 5 ≤ ey)
    (hx : ‖x‖ ≤ (1 / 2 : ℝ) ^ ex) (hy : ‖y‖ ≤ (1 / 2 : ℝ) ^ ey) :
    IsC (tripleBox0 V W ex ey Z₃ X Y T) (Complex.Gamma (1 + x) * Complex.Gamma (1 + y) / Complex.Gamma (1 + x + y) - 1) := by
  have hG := tripleGen_isC hV hW hZ₃ hX hY hT' hex hey hx hy
  refine ⟨hG.1, ?_⟩
  unfold tripleBox0
  dsimp only
  split_ifs with h1 h2
  · exact tripleIm_isEncl hV hW hZ₃ hX hY (eq_zero_of_isZeroE h1.2 hY.2) (by omega) (by omega) hx hy
  · have := tripleIm_isEncl hV hW hZ₃ hY hX (eq_zero_of_isZeroE h2.2 hX.2) (by omega) (by omega) hy hx
    rwa [mul_comm (Complex.Gamma (1 + y)), show 1 + y + x = 1 + x + y by ring] at this
  · exact hG.2

/-- The enclosure of `Γ(1 + x)Γ(1 + y)/Γ(1 + x + y)`. -/
def tripleBox (V W ex ey : ℕ) (Z₃ : Encl) (X Y T : CEncl) : CEncl :=
  (Encl.add V (ptEncl one) (tripleBox0 V W ex ey Z₃ X Y T).1, (tripleBox0 V W ex ey Z₃ X Y T).2)

theorem tripleBox_isC {V W ex ey : ℕ} (hV : V ≠ 0) (hW : 64 ≤ W) {Z₃ : Encl} (hZ₃ : IsEncl Z₃ CGamma.zeta3C) {X Y T : CEncl} {x y : ℂ} (hX : IsC X x)
    (hY : IsC Y y) (hT' : IsC T (x + y)) (hex : 5 ≤ ex) (hey : 5 ≤ ey)
    (hx : ‖x‖ ≤ (1 / 2 : ℝ) ^ ex) (hy : ‖y‖ ≤ (1 / 2 : ℝ) ^ ey) :
    IsC (tripleBox V W ex ey Z₃ X Y T) (Complex.Gamma (1 + x) * Complex.Gamma (1 + y) / Complex.Gamma (1 + x + y)) :=
  addOne_isC hV (tripleBox0_isC hV hW hZ₃ hX hY hT' hex hey hx hy)

/-- **`Γ(k + x)Γ(l + y)/Γ(k + l + x + y)`** as a rational function times `Γ(1 + x)Γ(1 + y)/Γ(1 + x + y)`. -/
theorem both_split {k l : ℤ} {x y : ℂ} (h0 : denC k x * denC l y * numC (k + l) (x + y) ≠ 0) (hx : ‖x‖ ≤ (1 / 2 : ℝ) ^ 5) (hy : ‖y‖ ≤ (1 / 2 : ℝ) ^ 5) :
    Complex.Gamma (k + x) * Complex.Gamma (l + y) / Complex.Gamma ((k + x) + (l + y)) =
      numC k x * numC l y * denC (k + l) (x + y) * (Complex.Gamma (1 + x) * Complex.Gamma (1 + y) / Complex.Gamma (1 + x + y)) /
        (denC k x * denC l y * numC (k + l) (x + y)) := by
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h0
  obtain ⟨h3, h4⟩ := mul_ne_zero_iff.mp h1
  norm_num at hx hy
  have hxy : ‖x + y‖ ≤ 1 / 8 := (norm_add_le _ _).trans (by linarith)
  have hs := recip_gamma_split (k + l) (x + y)
  have hsum : ((k : ℂ) + x) + (l + y) = ((k + l : ℤ) : ℂ) + (x + y) := by push_cast; ring
  have hR : (Complex.Gamma (((k + l : ℤ) : ℂ) + (x + y)))⁻¹ = denC (k + l) (x + y) * (Complex.Gamma (1 + x + y))⁻¹ / numC (k + l) (x + y) := by
    rw [eq_div_iff h2, mul_comm, hs, add_assoc 1 x y]
  rw [hsum, div_eq_mul_inv, hR, gamma_split (by linarith) h3, gamma_split (by linarith) h4]
  have := gamma_one_add_ne hxy
  rw [← add_assoc] at this
  field_simp

/-- The enclosure of `B(k + x, l + y)` for `|x| ≤ 2^(−ex)`, `|y| ≤ 2^(−ey)`, from those of `x`, `y` and `x + y`. -/
def bothBox (k l : ℤ) (X Y T : CEncl) (ex ey V W : ℕ) : Option CEncl :=
  let D := cMul V (cMul V (denBox V k X) (denBox V l Y)) (numBox V (k + l) T)
  if lt zero (cNorm V D).1 then
    (zeta3E W).map fun Z₃ =>
      cDiv V (cMul V (cMul V (cMul V (numBox V k X) (numBox V l Y)) (denBox V (k + l) T)) (tripleBox V W ex ey Z₃ X Y T)) D
  else none

theorem bothBox_isC {k l : ℤ} {X Y T : CEncl} {x y : ℂ} (hX : IsC X x) (hY : IsC Y y) (hT : IsC T (x + y)) {ex ey V W : ℕ} (hV : V ≠ 0)
    (hW : 64 ≤ W) (hex : 5 ≤ ex) (hey : 5 ≤ ey) (hx : ‖x‖ ≤ (1 / 2 : ℝ) ^ ex) (hy : ‖y‖ ≤ (1 / 2 : ℝ) ^ ey) {q : CEncl}
    (h : bothBox k l X Y T ex ey V W = some q) :
    IsC q (Complex.Gamma (k + x) * Complex.Gamma (l + y) / Complex.Gamma ((k + x) + (l + y))) := by
  unfold bothBox at h
  dsimp only at h
  split_ifs at h with hp
  obtain ⟨Z₃, hZ₃, rfl⟩ := Option.map_eq_some_iff.mp h
  have hD := cMul_isC hV (cMul_isC hV (denBox_isC hV k hX) (denBox_isC hV l hY)) (numBox_isC hV (k + l) hT)
  have h0 := ne_zero_of_normPos hV hD hp
  have key := cDiv_isC hV (cMul_isC hV (cMul_isC hV (cMul_isC hV (numBox_isC hV k hX) (numBox_isC hV l hY)) (denBox_isC hV (k + l) hT))
    (tripleBox_isC hV hW (zeta3E_spec hW hZ₃) hX hY hT hex hey hx hy)) hD hp
  rw [both_split h0 (half_pow_le_of hex hx) (half_pow_le_of hey hy)]; exact key

/-! ### The distance to the poles -/

/-- `d` with `2^(−d) ≤ L` for a positive float. -/
def lowExp (L : AzBigExpFloat) : ℕ := (1 - (expOf L).toInt).toNat

theorem lowExp_spec {L : AzBigExpFloat} {v : ℝ} (hL : L.toVal = some (v : EReal)) (h : lt zero L = true) : (1 / 2 : ℝ) ^ lowExp L ≤ v := by
  have h0 := (lt_eq_true_iff toVal_zero_real hL).mp h
  have hb := (abs_bounds_expOf hL h0.ne').1
  rw [abs_of_pos h0] at hb
  rw [half_pow_eq]
  refine le_trans (zpow_le_zpow_right₀ (by norm_num) ?_) hb
  unfold lowExp; omega

/-- Lower bounds for the distance of `c` to the nonpositive integers: a positive real part, the imaginary part, and the distance of the
real part to the integer next to it (the enclosure `F`). -/
def poleCands (C : CEncl) (F : Option Encl) : List AzBigExpFloat :=
  [C.1.1, C.2.1, -C.2.2] ++ match F with
    | some f => if le f.2 halfF && le (-halfF) f.1 then [f.1, -f.2] else []
    | none => []

/-- The least `d` from `poleCands`. -/
def poleExp? (C : CEncl) (F : Option Encl) : Option ℕ := (((poleCands C F).filter fun L => lt zero L).map lowExp).min?

theorem poleExp?_spec {C : CEncl} {c : ℂ} (hC : IsC C c) {F : Option Encl} (hF : ∀ f, F = some f → ∃ (m : ℤ) (t : ℝ), c.re = m + t ∧ IsEncl f t) {d : ℕ}
    (h : poleExp? C F = some d) : ∀ k : ℕ, (1 / 2 : ℝ) ^ d ≤ ‖c + k‖ := by
  intro k
  obtain ⟨L, hL, rfl⟩ := List.mem_map.mp (List.min?_mem h)
  obtain ⟨hL, hpos⟩ := List.mem_filter.mp hL
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hre : |c.re + k| ≤ ‖c + k‖ := by simpa using Complex.abs_re_le_norm (c + k)
  have him : |c.im| ≤ ‖c + k‖ := by simpa using Complex.abs_im_le_norm (c + k)
  obtain ⟨⟨l, u, hl, hu, h1, h2⟩, ⟨l', u', hl', hu', h1', h2'⟩⟩ := hC
  unfold poleCands at hL
  rw [List.mem_append] at hL
  rcases hL with hL | hL
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl
    · have := lowExp_spec hl hpos
      exact this.trans ((by linarith : l ≤ c.re + k).trans ((le_abs_self _).trans hre))
    · exact (lowExp_spec hl' hpos).trans (h1'.trans ((le_abs_self _).trans him))
    · exact (lowExp_spec (toVal_neg_of_coe hu') hpos).trans ((by linarith : -u' ≤ -c.im).trans ((neg_le_abs _).trans him))
  · cases F with
    | none => simp at hL
    | some f =>
      obtain ⟨m, t, hm, ⟨fl, fu, hfl, hfu, g1, g2⟩⟩ := hF f rfl
      dsimp only at hL
      split_ifs at hL with hh
      swap
      · simp at hL
      rw [Bool.and_eq_true] at hh
      have b1 := (le_eq_true_iff hfu toVal_halfF).mp hh.1
      have b2 := (le_eq_true_iff (toVal_neg_of_coe toVal_halfF) hfl).mp hh.2
      have ht : |t| ≤ |c.re + k| := by
        rw [hm, show (m : ℝ) + t + k = ((m + k : ℤ) : ℝ) + t by push_cast; ring]
        by_cases hz : m + (k : ℤ) = 0
        · rw [hz, Int.cast_zero, zero_add]
        · have h3 : (1 : ℝ) ≤ |((m + k : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hz
          have h4 : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
          have h5 := abs_sub_abs_le_abs_sub ((m + k : ℤ) : ℝ) (-t)
          rw [abs_neg, sub_neg_eq_add] at h5; linarith
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · exact (lowExp_spec hfl hpos).trans (g1.trans ((le_abs_self _).trans (ht.trans hre)))
      · exact (lowExp_spec (toVal_neg_of_coe hfu) hpos).trans ((by linarith : -fu ≤ -t).trans ((neg_le_abs _).trans (ht.trans hre)))

/-! ### One argument next to an integer -/

/-- What `P` must be: the enclosures of `ψ(c)`, and for a real `c` also of `ψ′(c)`. -/
def PsiSpec (P : ℕ → Option (CEncl × Option Encl)) (c : ℂ) : Prop :=
  (∀ j : ℕ, c + j ≠ 0) → ∀ W, 64 ≤ W → ∀ G g, P W = some (G, g) →
    IsC G (Complex.digamma c) ∧ ∀ G₁, g = some G₁ → c.im = 0 ∧ IsEncl G₁ (polygammaR 1 c.re)

/-- The radius `2^(−s)` of `quotBox`. -/
theorem quotRadius_of {c : ℂ} {Δ : CEncl} (hΔ : IsC Δ (Complex.digamma 1 - Complex.digamma c)) {d s : ℕ} (hd : ∀ k : ℕ, (1 / 2 : ℝ) ^ d ≤ ‖c + k‖)
    (hsd : max (max (cMag Δ).toNat (d + 1)) 4 + 2 = s) : CGamma.QuotRadius c ((1 / 2 : ℝ) ^ d) ((1 / 2 : ℝ) ^ s) := by
  have hm := norm_le_cMag hΔ
  have hδ : (0 : ℝ) < (1 / 2 : ℝ) ^ d := by positivity
  obtain ⟨n, hn⟩ : ∃ n, n = max (max (cMag Δ).toNat (d + 1)) 4 := ⟨_, rfl⟩
  have hs : s = n + 2 := by rw [hn, hsd]
  have n1 : d + 1 ≤ n := by omega
  have n2 : 4 ≤ n := by omega
  have n3 : cMag Δ ≤ n := by omega
  have hm' : ‖Complex.digamma 1 - Complex.digamma c‖ ≤ 2 ^ n := by
    refine hm.trans ?_
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) n3
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hr : (1 / 2 : ℝ) ^ s = 1 / 4 * (1 / 2 ^ n) := by rw [hs, pow_add, one_div_pow]; ring
  have hdd : 2 / (1 / 2 : ℝ) ^ d ≤ 2 ^ n := by
    rw [one_div_pow, div_div_eq_mul_div, div_one, ← pow_succ']; exact pow_le_pow_right₀ (by norm_num) n1
  have h16 : (9 : ℝ) ≤ 2 ^ n := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) n2)
  refine ⟨hδ, hd, by positivity, ?_, ?_, ?_⟩
  · have := half_pow_le_of (m := d + 1) (e := s) (by omega) le_rfl
    rw [pow_succ] at this; linarith
  · have := half_pow_le_of (m := 3) (e := s) (by omega) le_rfl
    norm_num at this ⊢; linarith
  · rw [hr]
    calc 1 / 4 * (1 / 2 ^ n) * (‖Complex.digamma 1 - Complex.digamma c‖ + 2 / (1 / 2 : ℝ) ^ d + 9) ≤ 1 / 4 * (1 / 2 ^ n) * (2 ^ n + 2 ^ n + 2 ^ n) := by gcongr
      _ = 3 / 4 := by field_simp; norm_num
      _ ≤ 1 := by norm_num

/-- The enclosure of `Γ(1 + x)Γ(c)/Γ(c + x) − 1` for `|x| ≤ 2^(−e)`, with `c` at the distance `2^(−d)` from the poles. -/
def quotBox0 (P : ℕ → Option (CEncl × Option Encl)) (X : CEncl) (e d V W : ℕ) : Option CEncl :=
  match P W with
  | none => none
  | some (G, g) =>
    let Δ := cSub V (negE (gammaE W), ptEncl zero) G
    let s := max (max (cMag Δ).toNat (d + 1)) 4 + 2
    if s + 2 ≤ e then
      match g with
      | some G₁ =>
        let Z := divE W (enclMulAny W (Encl.pi W) (Encl.pi W)) (Encl.exact (ofAzNat (AzNat.ofNat 6)))
        some (tayBox0 V Δ.1 (enclMulAny V (ptEncl halfF) (Encl.add V (enclMulAny V Δ.1 Δ.1) (Encl.sub V Z G₁)))
          (3 * ((e : ℤ) - s) - 3) (2 * e - 3 * s - 5) X)
      | none =>
        let M := cMul V Δ X
        let ε := ptEncl (remF (2 * ((e : ℤ) - s) - 2))
        some (Encl.widen V M.1 ε, Encl.widen V M.2 ε)
    else none

theorem quotBox0_isC {P : ℕ → Option (CEncl × Option Encl)} {c : ℂ} (hP : PsiSpec P c) {X : CEncl} {x : ℂ} (hX : IsC X x) {e d V W : ℕ} (hV : V ≠ 0)
    (hW : 64 ≤ W) (hx : ‖x‖ ≤ (1 / 2 : ℝ) ^ e) (hd : ∀ k : ℕ, (1 / 2 : ℝ) ^ d ≤ ‖c + k‖) {q : CEncl} (h : quotBox0 P X e d V W = some q) :
    IsC q (Complex.Gamma (1 + x) * Complex.Gamma c / Complex.Gamma (c + x) - 1) := by
  have : NeZero V := ⟨hV⟩
  have hδ : (0 : ℝ) < (1 / 2 : ℝ) ^ d := by positivity
  have hc0 : ∀ j : ℕ, c + j ≠ 0 := fun j h0 => by have := hd j; rw [h0, norm_zero] at this; linarith
  unfold quotBox0 at h
  split at h
  · cases h
  next G g hPW =>
  obtain ⟨hG, hg⟩ := hP hc0 W hW G g hPW
  have hγ : IsC (negE (gammaE W), ptEncl zero) (Complex.digamma 1) := by
    rw [CGamma.digamma_one, ← Complex.ofReal_neg]
    exact ⟨by rw [Complex.ofReal_re]; exact isEncl_neg (gammaE_spec hW), by rw [Complex.ofReal_im]; exact ptEncl_spec toVal_zero_real⟩
  have hΔ := cSub_isC hV hγ hG
  dsimp only at h
  generalize hΔd : cSub V (negE (gammaE W), ptEncl zero) G = Δ at h hΔ
  generalize hsd : max (max (cMag Δ).toNat (d + 1)) 4 + 2 = s at h
  split at h
  swap
  · cases h
  next hse =>
  have hR := quotRadius_of hΔ hd hsd
  have hxs : ‖x‖ ≤ (1 / 2 : ℝ) ^ s / 4 := by
    have := half_pow_le_of (m := s + 2) hse hx
    rw [pow_add] at this; norm_num at this ⊢; linarith
  have hq : ‖x‖ / (1 / 2 : ℝ) ^ s ≤ (2 : ℝ) ^ ((s : ℤ) - e) := by
    rw [div_le_iff₀ (by positivity), half_pow_eq, ← zpow_add₀ (by norm_num), show (s : ℤ) - e + -s = -e by ring, ← half_pow_eq]; exact hx
  have hq0 : 0 ≤ ‖x‖ / (1 / 2 : ℝ) ^ s := by positivity
  cases g with
  | none =>
    dsimp only at h
    rw [Option.some.injEq] at h
    subst h
    refine widen_isC hV (cMul_isC hV hΔ hX) ?_
    rw [sub_sub]
    refine (CGamma.quot_expansion_one hR hxs).trans ?_
    have e1 : (2 : ℝ) ^ (-(2 * ((e : ℤ) - s) - 2)) = 4 * ((2 : ℝ) ^ ((s : ℤ) - e)) ^ 2 := by
      rw [← zpow_natCast, ← zpow_mul, show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
    rw [e1]
    have := pow_le_pow_left₀ hq0 hq 2
    nlinarith [sq_nonneg (‖x‖ / (1 / 2 : ℝ) ^ s)]
  | some G₁ =>
    dsimp only at h
    rw [Option.some.injEq] at h
    subst h
    obtain ⟨hci, hG₁⟩ := hg G₁ rfl
    have hcr : c = ((c.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hci]
    rw [hcr] at hR
    obtain ⟨t1, t2⟩ := CGamma.quot_expansion_real hR hxs
    have hΔ1 : IsEncl Δ.1 (-Real.eulerMascheroniConstant - DLMF.psiR c.re) := by
      have h1 := hΔ.1
      rw [Complex.sub_re, CGamma.digamma_one] at h1
      have e1 : (Complex.digamma c).re = DLMF.psiR c.re := by unfold DLMF.psiR; rw [← hcr]
      rw [e1] at h1
      simpa using h1
    have hA2 := enclMulAny_spec (ptEncl_spec toVal_halfF) ((enclMulAny_spec hΔ1 hΔ1 hV).add (w := V) ((zeta2E_spec hW).sub (w := V) hG₁)) hV
    rw [show 1 / 2 * ((-Real.eulerMascheroniConstant - DLMF.psiR c.re) * (-Real.eulerMascheroniConstant - DLMF.psiR c.re) + (Real.pi ^ 2 / 6 - polygammaR 1 c.re)) =
      ((-Real.eulerMascheroniConstant - DLMF.psiR c.re) ^ 2 + (Real.pi ^ 2 / 6 - polygammaR 1 c.re)) / 2 by ring] at hA2
    rw [hcr]
    refine tayBox0_isC hV hΔ1 hA2 hX (t1.trans ?_) (t2.trans ?_)
    · have e1 : (2 : ℝ) ^ (-(3 * ((e : ℤ) - s) - 3)) = 8 * ((2 : ℝ) ^ ((s : ℤ) - e)) ^ 3 := by
        rw [← zpow_natCast, ← zpow_mul, show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
      rw [e1]
      have := pow_le_pow_left₀ hq0 hq 3
      nlinarith [pow_nonneg hq0 3]
    · have e1 : (2 : ℝ) ^ (-(2 * (e : ℤ) - 3 * s - 5)) = 32 * (((1 / 2 : ℝ) ^ e) ^ 2 / ((1 / 2 : ℝ) ^ s) ^ 3) := by
        rw [half_pow_eq, half_pow_eq, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_sub₀ (by norm_num), show (32 : ℝ) = 2 ^ (5 : ℤ) by norm_num,
          ← zpow_add₀ (by norm_num)]
        congr 1; push_cast; ring
      have hx2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
      rw [e1, show 18 * |x.im| * ‖x‖ ^ 2 / ((1 / 2 : ℝ) ^ s) ^ 3 = |x.im| * (18 * (‖x‖ ^ 2 / ((1 / 2 : ℝ) ^ s) ^ 3)) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h3 : ‖x‖ ^ 2 / ((1 / 2 : ℝ) ^ s) ^ 3 ≤ ((1 / 2 : ℝ) ^ e) ^ 2 / ((1 / 2 : ℝ) ^ s) ^ 3 := by gcongr
      have h4 : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ e) ^ 2 / ((1 / 2 : ℝ) ^ s) ^ 3 := by positivity
      linarith

/-- The enclosure of `Γ(1 + x)Γ(c)/Γ(c + x)`. -/
def quotBox (P : ℕ → Option (CEncl × Option Encl)) (X : CEncl) (e d V W : ℕ) : Option CEncl :=
  (quotBox0 P X e d V W).map fun q => (Encl.add V (ptEncl one) q.1, q.2)

theorem quotBox_isC {P : ℕ → Option (CEncl × Option Encl)} {c : ℂ} (hP : PsiSpec P c) {X : CEncl} {x : ℂ} (hX : IsC X x) {e d V W : ℕ} (hV : V ≠ 0)
    (hW : 64 ≤ W) (hx : ‖x‖ ≤ (1 / 2 : ℝ) ^ e) (hd : ∀ k : ℕ, (1 / 2 : ℝ) ^ d ≤ ‖c + k‖) {q : CEncl} (h : quotBox P X e d V W = some q) :
    IsC q (Complex.Gamma (1 + x) * Complex.Gamma c / Complex.Gamma (c + x)) := by
  obtain ⟨q', hq, rfl⟩ := Option.map_eq_some_iff.mp h
  exact addOne_isC hV (quotBox0_isC hP hX hV hW hx hd hq)

/-- **`Γ(k + x)Γ(b)/Γ(k + x + b)`** as a rational function times `Γ(1 + x)Γ(c)/Γ(c + x)`, `c = b + k`. -/
theorem one_split {b c : ℂ} {k : ℤ} (hcb : c = b + k) (hb0 : ∀ j : ℕ, b + j ≠ 0) (hc0 : ∀ j : ℕ, c + j ≠ 0) {x : ℂ} (h0 : denC k x * shD k b ≠ 0)
    (hx8 : ‖x‖ ≤ 1 / 8) :
    Complex.Gamma (k + x) * Complex.Gamma b / Complex.Gamma ((k + x) + b) =
      numC k x * (Complex.Gamma (1 + x) * Complex.Gamma c / Complex.Gamma (c + x)) * shN k c / (denC k x * shD k b) := by
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h0
  have hGc : Complex.Gamma c ≠ 0 := Complex.Gamma_ne_zero fun m hm => hc0 m (by rw [hm]; ring)
  have hGb : Complex.Gamma b = Complex.Gamma c * shN k c / shD k b := by rw [eq_div_iff h2]; exact shift_eq hcb hb0 hc0
  rw [gamma_split hx8 h1, hGb, show (k : ℂ) + x + b = c + x by rw [hcb]; ring]
  field_simp

/-- The enclosure of `B(k + x, b)` for `|x| ≤ 2^(−e)`, from those of `x`, `b` and `c = b + k`. -/
def oneBox (P : ℕ → Option (CEncl × Option Encl)) (k : ℤ) (X B C : CEncl) (e d V W : ℕ) : Option CEncl :=
  let D := cMul V (denBox V k X) (shDBox V k B)
  if lt zero (cNorm V D).1 then
    (quotBox P X e d V W).map fun Q => cDiv V (cMul V (cMul V (numBox V k X) Q) (shNBox V k C)) D
  else none

theorem oneBox_isC {P : ℕ → Option (CEncl × Option Encl)} {b c : ℂ} {k : ℤ} (hP : PsiSpec P c) (hcb : c = b + k) (hb0 : ∀ j : ℕ, b + j ≠ 0)
    {X B C : CEncl} {x : ℂ} (hX : IsC X x) (hB : IsC B b) (hC : IsC C c) {e d V W : ℕ} (hV : V ≠ 0) (hW : 64 ≤ W) (he : 3 ≤ e)
    (hx : ‖x‖ ≤ (1 / 2 : ℝ) ^ e) (hd : ∀ k : ℕ, (1 / 2 : ℝ) ^ d ≤ ‖c + k‖) {q : CEncl} (h : oneBox P k X B C e d V W = some q) :
    IsC q (Complex.Gamma (k + x) * Complex.Gamma b / Complex.Gamma ((k + x) + b)) := by
  unfold oneBox at h
  dsimp only at h
  split_ifs at h with hp
  obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.mp h
  have hδ : (0 : ℝ) < (1 / 2 : ℝ) ^ d := by positivity
  have hc0 : ∀ j : ℕ, c + j ≠ 0 := fun j h0 => by have := hd j; rw [h0, norm_zero] at this; linarith
  have hD := cMul_isC hV (denBox_isC hV k hX) (shDBox_isC hV k hB)
  have key := cDiv_isC hV (cMul_isC hV (cMul_isC hV (numBox_isC hV k hX) (quotBox_isC hP hX hV hW hx hd hQ)) (shNBox_isC hV k hC)) hD hp
  rw [one_split hcb hb0 hc0 (ne_zero_of_normPos hV hD hp) ((half_pow_le_of he hx).trans (by norm_num))]; exact key

/-! ### The path -/

/-- The data of an argument `a = k + x`: `k`, the enclosures of `x`, and the exponent `e` with `|x| ≤ 2^(−e)`. -/
structure NearArg where
  /-- The integer. -/
  k : ℤ
  /-- The enclosures of the distance. -/
  X : ℕ → CEncl

/-- `e`. -/
def NearArg.e (A : NearArg) : ℕ := nearExpC (A.X 64)

/-- `A` describes `a`. -/
def NearArg.Of (A : NearArg) (a : ℂ) : Prop := ∃ x : ℂ, a = A.k + x ∧ ∀ V, 64 ≤ V → IsC (A.X V) x

/-- **Both arguments next to integers.** -/
def bothTry (im : Bool) (A B : NearArg) (T : ℕ → CEncl) (p : ℕ) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  if A.k.natAbs ≤ 4096 ∧ B.k.natAbs ≤ 4096 ∧ 5 ≤ A.e ∧ 5 ≤ B.e ∧ A.e ≤ 131072 ∧ B.e ≤ 131072 ∧ p + 32 ≤ A.e + B.e + 2 * min A.e B.e then
    let tr := fun V W => (bothBox A.k B.k (A.X V) (B.X V) (T V) A.e B.e V W).bind fun q => roundBox? im q V p mode
    orTry (tr (p + 64) (p + 64)) fun _ => orTry (tr (p + 4 * max A.e B.e + 64) (p + 64)) fun _ =>
      tr (p + 4 * max A.e B.e + 64) (p + 2 * min A.e B.e + 96)
  else none

theorem bothTry_eq {im : Bool} {A B : NearArg} {a b : ℂ} {x y : ℂ} (ha : a = A.k + x) (hX : ∀ V, 64 ≤ V → IsC (A.X V) x) (hb : b = B.k + y)
    (hY : ∀ V, 64 ≤ V → IsC (B.X V) y) {T : ℕ → CEncl} (hT : ∀ V, 64 ≤ V → IsC (T V) (x + y)) {p : ℕ} [NeZero p] {mode : RoundingMode}
    {r : AzBigExpFloat × Ordering} (h : bothTry im A B T p mode = some r) :
    r = roundVal p mode (some ((partC im (Complex.Gamma a * Complex.Gamma b / Complex.Gamma (a + b)) : ℝ) : EReal)) := by
  unfold bothTry at h
  dsimp only at h
  split_ifs at h with hc
  have hx := norm_le_nearExpC (hX 64 le_rfl) (show 0 < A.e by omega)
  have hy := norm_le_nearExpC (hY 64 le_rfl) (show 0 < B.e by omega)
  have key : ∀ V W, 64 ≤ V → 64 ≤ W → ∀ r, ((bothBox A.k B.k (A.X V) (B.X V) (T V) A.e B.e V W).bind fun q => roundBox? im q V p mode) = some r →
      r = roundVal p mode (some ((partC im (Complex.Gamma a * Complex.Gamma b / Complex.Gamma (a + b)) : ℝ) : EReal)) := fun V W hV hW r hr => by
    obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.mp hr
    rw [ha, hb]
    exact roundBox?_eq (bothBox_isC (hX V hV) (hY V hV) (hT V hV) (by omega) hW hc.2.2.1 hc.2.2.2.1 hx hy hq) hV p mode hr
  exact orTry_eq (key _ _ (by omega) (by omega))
    (fun r => orTry_eq (key _ _ (by omega) (by omega)) (fun r => key _ _ (by omega) (by omega) r)) h

/-- **The first argument next to an integer.**  `C` encloses `c = b + k`, `F` the distance of `Re c` to an integer next to it, and `P`
gives `ψ(c)`. -/
def oneTry (im : Bool) (A : NearArg) (B C : ℕ → CEncl) (F : Option Encl) (P : ℕ → Option (CEncl × Option Encl)) (p : ℕ) (mode : RoundingMode) :
    Option (AzBigExpFloat × Ordering) :=
  match poleExp? (C 64) F with
  | none => none
  | some d =>
    if A.k.natAbs ≤ 4096 ∧ 16 ≤ A.e ∧ A.e ≤ 131072 ∧ p + 2 * d + 24 ≤ 3 * A.e then
      let tr := fun V W => (oneBox P A.k (A.X V) (B V) (C V) A.e d V W).bind fun q => roundBox? im q V p mode
      orTry (tr (p + 64) (p + 64)) fun _ => orTry (tr (p + 4 * A.e + 64) (p + 64)) fun _ => tr (p + 4 * A.e + 64) (p + A.e + 96)
    else none

theorem oneTry_eq {im : Bool} {A : NearArg} {a b c x : ℂ} (ha : a = A.k + x) (hX : ∀ V, 64 ≤ V → IsC (A.X V) x) (hcb : c = b + A.k)
    (hb0 : ∀ j : ℕ, b + j ≠ 0) {B C : ℕ → CEncl} (hB : ∀ V, 64 ≤ V → IsC (B V) b) (hC : ∀ V, 64 ≤ V → IsC (C V) c) {F : Option Encl}
    (hF : ∀ f, F = some f → ∃ (m : ℤ) (t : ℝ), c.re = m + t ∧ IsEncl f t) {P : ℕ → Option (CEncl × Option Encl)} (hP : PsiSpec P c)
    {p : ℕ} [NeZero p] {mode : RoundingMode} {r : AzBigExpFloat × Ordering} (h : oneTry im A B C F P p mode = some r) :
    r = roundVal p mode (some ((partC im (Complex.Gamma a * Complex.Gamma b / Complex.Gamma (a + b)) : ℝ) : EReal)) := by
  unfold oneTry at h
  split at h
  · cases h
  next d hd =>
  dsimp only at h
  split_ifs at h with hc
  have hx := norm_le_nearExpC (hX 64 le_rfl) (show 0 < A.e by omega)
  have hdd := poleExp?_spec (hC 64 le_rfl) hF hd
  have key : ∀ V W, 64 ≤ V → 64 ≤ W → ∀ r, ((oneBox P A.k (A.X V) (B V) (C V) A.e d V W).bind fun q => roundBox? im q V p mode) = some r →
      r = roundVal p mode (some ((partC im (Complex.Gamma a * Complex.Gamma b / Complex.Gamma (a + b)) : ℝ) : EReal)) := fun V W hV hW r hr => by
    obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.mp hr
    rw [ha]
    exact roundBox?_eq (oneBox_isC hP hcb hb0 (hX V hV) (hB V hV) (hC V hV) (by omega) hW (le_trans (by norm_num) hc.2.1) hx hdd hq) hV p mode hr
  exact orTry_eq (key _ _ (by omega) (by omega))
    (fun r => orTry_eq (key _ _ (by omega) (by omega)) (fun r => key _ _ (by omega) (by omega) r)) h

/-! ### Floats -/

/-- The data of `a = k + x + iy`, from `splitF` of its real part. -/
def nearArgF (s : AzInt × AzBigExpFloat) (y : AzBigExpFloat) : NearArg := ⟨s.1.toInt, fun _ => (ptEncl s.2, ptEncl y)⟩

/-- `ψ(c)` for the float `c = x + iy`, and `ψ′(c)` for a real one. -/
def psiF (x y : AzBigExpFloat) (W : ℕ) : Option (CEncl × Option Encl) :=
  if y.isZero then
    match digammaEncl x (expOf x) (lt zero x) W, polygammaEncl 1 x (lt zero x) W with
    | some G, some G₁ => some ((G, ptEncl zero), some G₁)
    | _, _ => none
  else if lt zero y then (cpsiBox x y W).map fun q => (q, none)
  else (cpsiBox x (-y) W).map fun q => (conjC q, none)

theorem real_nonpole {x : ℝ} (h : ∀ j : ℕ, (⟨x, 0⟩ : ℂ) + j ≠ 0) : x ≤ 0 → x < 0 ∧ ∀ n : ℤ, x ≠ n := by
  intro h0
  have key : ∀ n : ℤ, x ≠ n := fun n hn => by
    have hn0 : n ≤ 0 := by exact_mod_cast hn ▸ h0
    obtain ⟨m, hm⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
    exact h m (by apply Complex.ext <;> simp [hn, hm])
  exact ⟨lt_of_le_of_ne h0 (by simpa using key 0), key⟩

/-- A number that is not a pole of `Γ`, in the form of the case distinctions of `Beta.lean`. -/
theorem add_nat_ne_of_cases {x y : ℝ} (h : y = 0 → 0 < x ∨ (x < 0 ∧ ∀ k : ℤ, x ≠ k)) (j : ℕ) : (⟨x, y⟩ : ℂ) + j ≠ 0 := by
  intro h0
  have h1 : x + j = 0 := by simpa using congrArg Complex.re h0
  have h2 : y = 0 := by simpa using congrArg Complex.im h0
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  rcases h h2 with h3 | ⟨-, h3⟩
  · linarith
  · exact h3 (-(j : ℤ)) (by push_cast; linarith)

theorem digamma_conj_mk (x y : ℝ) : Complex.digamma ⟨x, y⟩ = (starRingEnd ℂ) (Complex.digamma ⟨x, -y⟩) := by
  rw [← DLMF.digamma_conj]; congr 1; apply Complex.ext <;> simp

theorem psiF_spec {x y : AzBigExpFloat} {xv yv : ℝ} (hx : x.toVal = some (xv : EReal)) (hy : y.toVal = some (yv : EReal)) :
    PsiSpec (psiF x y) ⟨xv, yv⟩ := by
  intro h0 W hW G g h
  unfold psiF at h
  split_ifs at h with hz hp
  · have hy0 : yv = 0 := by
      have := (isZero_iff_toVal y).mp hz
      rw [hy] at this
      exact_mod_cast Option.some.inj this
    subst hy0
    have hpos : lt zero x = true → 0 < xv := (lt_eq_true_iff toVal_zero_real hx).mp
    have hneg : lt zero x = false → xv < 0 ∧ ∀ n : ℤ, xv ≠ n := fun hc => real_nonpole h0 (not_lt.mp fun hcon => by
      rw [(lt_eq_true_iff toVal_zero_real hx).mpr hcon] at hc; exact Bool.noConfusion hc)
    split at h
    · next G' G₁ hG hG₁ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have e : Complex.digamma ⟨xv, 0⟩ = ((DLMF.psiR xv : ℝ) : ℂ) := DLMF.digamma_ofReal xv
      refine ⟨⟨?_, ?_⟩, fun G₂ h2 => ⟨rfl, ?_⟩⟩
      · rw [e, Complex.ofReal_re]; exact digammaEncl_spec hx hpos hneg _ hW hG
      · rw [e, Complex.ofReal_im]; exact ptEncl_spec toVal_zero_real
      · rw [Option.some.injEq] at h2; subst h2
        exact polygammaEncl_spec le_rfl hx hpos (fun hc => (hneg hc).2) hW hG₁
    · cases h
  · obtain ⟨q, hq, h⟩ := Option.map_eq_some_iff.mp h
    rw [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨cpsiBox_spec hx hy hq, fun _ h => by cases h⟩
  · obtain ⟨q, hq, h⟩ := Option.map_eq_some_iff.mp h
    rw [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, fun _ h => by cases h⟩
    rw [digamma_conj_mk]
    exact conjC_isC (cpsiBox_spec hx (toVal_neg_of_coe hy) hq)

/-- `oneTry` for floats `a = k + x + iy` (`s = (k, x)`) and `b = u + iv`. -/
def oneTryF (im : Bool) (s : AzInt × AzBigExpFloat) (y u v : AzBigExpFloat) (p : ℕ) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  oneTry im (nearArgF s y) (fun _ => (ptEncl u, ptEncl v)) (fun _ => (ptEncl (exactAdd u (ofAzInt s.1)), ptEncl v))
    ((splitF u).map fun t => ptEncl t.2) (psiF (exactAdd u (ofAzInt s.1)) v) p mode

theorem oneTryF_eq {im : Bool} {x y u v : AzBigExpFloat} {xv yv uv vv : ℝ} (hx : x.toVal = some (xv : EReal)) (hy : y.toVal = some (yv : EReal))
    (hu : u.toVal = some (uv : EReal)) (hv : v.toVal = some (vv : EReal)) (hb0 : ∀ j : ℕ, (⟨uv, vv⟩ : ℂ) + j ≠ 0) {s : AzInt × AzBigExpFloat}
    (hs : splitF x = some s) {p : ℕ} [NeZero p] {mode : RoundingMode} {r : AzBigExpFloat × Ordering} (h : oneTryF im s y u v p mode = some r) :
    r = roundVal p mode (some ((partC im (Complex.Gamma ⟨xv, yv⟩ * Complex.Gamma ⟨uv, vv⟩ / Complex.Gamma (⟨xv, yv⟩ + ⟨uv, vv⟩)) : ℝ) : EReal)) := by
  obtain ⟨dv, hd, e⟩ := splitF_spec hx (k := s.1) (d := s.2) hs
  have hc := toVal_exactAdd_real' hu (toVal_ofAzInt s.1)
  refine oneTry_eq (A := nearArgF s y) (x := ⟨dv, yv⟩) (c := ⟨uv + (s.1.toInt : ℤ), vv⟩) ?_ (fun V _ => ⟨ptEncl_spec hd, ptEncl_spec hy⟩) ?_ hb0
    (fun V _ => ⟨ptEncl_spec hu, ptEncl_spec hv⟩) (fun V _ => ⟨ptEncl_spec hc, ptEncl_spec hv⟩) ?_ (psiF_spec hc hv) h
  · apply Complex.ext <;> simp [nearArgF, e]
  · apply Complex.ext <;> simp [nearArgF]
  · intro f hf
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hf
    obtain ⟨tv, htv, e'⟩ := splitF_spec hu (k := t.1) (d := t.2) ht
    exact ⟨t.1.toInt + s.1.toInt, tv, by rw [e']; push_cast; ring, ptEncl_spec htv⟩

/-- The result of an attempt, or that of the other method. -/
def tryOr (o : Option (AzBigExpFloat × Ordering)) (f : Unit → AzBigExpFloat × Ordering) : AzBigExpFloat × Ordering :=
  match o with
  | some r => r
  | none => f ()

theorem tryOr_some (r : AzBigExpFloat × Ordering) (f : Unit → AzBigExpFloat × Ordering) : tryOr (some r) f = r := rfl
theorem tryOr_none (f : Unit → AzBigExpFloat × Ordering) : tryOr none f = f () := rfl

/-- **A part of `B(x + iy, u + iv)` with an argument next to an integer**: with both of them so, else with the first or the second.  The exponents must
be small (`smallExp`). -/
def betaTay? (im : Bool) (x y u v : AzBigExpFloat) (p : ℕ) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  if smallExp x && smallExp y && smallExp u && smallExp v then
    orTry (match splitF x, splitF u with
      | some s, some t => bothTry im (nearArgF s y) (nearArgF t v) (fun _ => (ptEncl (exactAdd s.2 t.2), ptEncl (exactAdd y v))) p mode
      | _, _ => none)
    fun _ => orTry ((splitF x).bind fun s => oneTryF im s y u v p mode) fun _ => (splitF u).bind fun t => oneTryF im t v x y p mode
  else none

theorem betaTay?_eq {im : Bool} {x y u v : AzBigExpFloat} {xv yv uv vv : ℝ} (hx : x.toVal = some (xv : EReal)) (hy : y.toVal = some (yv : EReal))
    (hu : u.toVal = some (uv : EReal)) (hv : v.toVal = some (vv : EReal)) (ha0 : ∀ j : ℕ, (⟨xv, yv⟩ : ℂ) + j ≠ 0)
    (hb0 : ∀ j : ℕ, (⟨uv, vv⟩ : ℂ) + j ≠ 0) {p : ℕ} [NeZero p] {mode : RoundingMode} {r : AzBigExpFloat × Ordering}
    (h : betaTay? im x y u v p mode = some r) :
    r = roundVal p mode (some ((partC im (Complex.Gamma ⟨xv, yv⟩ * Complex.Gamma ⟨uv, vv⟩ / Complex.Gamma (⟨xv, yv⟩ + ⟨uv, vv⟩)) : ℝ) : EReal)) := by
  unfold betaTay? at h
  split_ifs at h
  refine orTry_eq (fun r h => ?_) (fun r h => orTry_eq (fun r h => ?_) (fun r h => ?_) h) h
  · split at h
    · next s t hs ht =>
      obtain ⟨dv, hd, e⟩ := splitF_spec hx (k := s.1) (d := s.2) hs
      obtain ⟨dv', hd', e'⟩ := splitF_spec hu (k := t.1) (d := t.2) ht
      refine bothTry_eq (A := nearArgF s y) (B := nearArgF t v) (x := ⟨dv, yv⟩) (y := ⟨dv', vv⟩) ?_ (fun V _ => ⟨ptEncl_spec hd, ptEncl_spec hy⟩) ?_
        (fun V _ => ⟨ptEncl_spec hd', ptEncl_spec hv⟩) (fun V _ => ⟨ptEncl_spec (toVal_exactAdd_real' hd hd'), ptEncl_spec (toVal_exactAdd_real' hy hv)⟩) h
      · apply Complex.ext <;> simp [nearArgF, e]
      · apply Complex.ext <;> simp [nearArgF, e']
    · cases h
  · obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
    exact oneTryF_eq hx hy hu hv hb0 hs h
  · obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    have := oneTryF_eq hu hv hx hy ha0 ht h
    rwa [mul_comm (Complex.Gamma ⟨uv, vv⟩), add_comm (⟨uv, vv⟩ : ℂ)] at this

end Azurite.AzBigExpFloat
