/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.BetaTaylor
public import Azurite.AzComplexBigExpFloat.SumGamma
public import Azurite.AzComplexBigExpFloat.ProductParts

@[expose] public section

/-!
# The complex beta function with exponents far apart

`BetaTaylor.lean` and `cbetaBox` compute with as many bits as the exponents of the arguments are apart, which is beyond the memory for an
argument like `2^(−10^30) + i`.  The paths here (`betaGap?`) have no such dependence:

* **an integer argument** (`gapInt?`): `B(n, b) = (n − 1)!/(b (b + 1) ⋯ (b + n − 1))`, exactly;
* **an argument next to an integer** (`gapOne?`, `gapBoth?`): `B = (N/D)(1 + M g)` as in `BetaTaylor.lean`, with a rational function `N/D`, a
  short factor `M` (`x` or `x y`, which cancels that in `D`) and an enclosure of `g` (`quotG`, `tripleG`).  The parts of `N`, `D` are lists of floats whose sums are exact but not formed (`CList`), and a part of the value is a
  quotient of two such sums plus the enclosure of a part of `(N M/D) g`;
* **other arguments** (`gapBox?`): the product of `Γ(a)`, `Γ(b)` and `1/Γ(a + b)`, the last from `crgamSum`.
-/

namespace Azurite.AzBigExpFloat

open Finset

/-! ### Quotients of exact sums -/

/-- The bracket of `u/v + g` from exact lists for `u` and `v > 0` and an enclosure of `g`, as quotients of exact sums. -/
def quotPlus (num den : List AzBigExpFloat) (G : Encl) (w : ℕ) : Roundable × Roundable :=
  (fun P M => sumQuotPrecRound (num ++ scaleL (strictLow G w) den) den P M, fun P M => sumQuotPrecRound (num ++ scaleL G.2 den) den P M)

theorem quotPlus_spec {num den : List AzBigExpFloat} {u v g : ℝ} (hu : ListV num u) (hv : ListV den v) (hv0 : 0 < v) {G : Encl} (hG : IsEncl G g)
    {w : ℕ} (hw : 64 ≤ w) : IsBracket (quotPlus num den G w) (u / v + g) := by
  obtain ⟨l, h, hl, hh, h1, h2⟩ := hG
  obtain ⟨δ, hδ⟩ := isEnclW_of_isEncl (show IsEncl G g from ⟨l, h, hl, hh, h1, h2⟩)
  obtain ⟨y, hy, hyl, -⟩ := strictLow_spec hδ hw
  refine ⟨_, _, rounds_sumQuot (hu.append (hv.scale hy)) hv hv0, rounds_sumQuot (hu.append (hv.scale hh)) hv hv0, ?_, ?_⟩
  · rw [add_div, mul_div_assoc, div_self hv0.ne', mul_one]; linarith
  · rw [add_div, mul_div_assoc, div_self hv0.ne', mul_one]; linarith

/-- The rounding from `quotPlus`. -/
def quotRound? (num den : List AzBigExpFloat) (G : Encl) (w p : ℕ) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  roundingPossible (quotPlus num den G w).1 (quotPlus num den G w).2 p mode

theorem quotRound?_eq {num den : List AzBigExpFloat} {u v g z : ℝ} (hu : ListV num u) (hv : ListV den v) (hv0 : 0 < v) {G : Encl} (hz : IsEncl G g)
    (e : z = u / v + g) {w : ℕ} (hw : 64 ≤ w) (p : ℕ) [NeZero p] (mode : RoundingMode) {r : AzBigExpFloat × Ordering}
    (hr : quotRound? num den G w p mode = some r) : r = roundVal p mode (some ((z : ℝ) : EReal)) := by
  rw [e]
  obtain ⟨lv, h', h1, h2, h3, h4⟩ := quotPlus_spec hu hv hv0 hz hw
  exact roundingPossible_eq' p mode h1 h2 h3.le h4 (Or.inl fun h5 => absurd h5 h3.ne) hr

/-- The parts of a complex number as sums of floats that are not formed. -/
abbrev CList : Type := List AzBigExpFloat × List AzBigExpFloat

/-- `l` is the complex number `z`. -/
def CList.Of (l : CList) (z : ℂ) : Prop := ListV l.1 z.re ∧ ListV l.2 z.im

theorem listV_normTerms {l : List AzBigExpFloat} {v : ℝ} (h : ListV l v) : ListV (normTerms l) v :=
  ⟨(normTerms_spec h.1).1, (normTerms_spec h.1).2.trans h.2⟩

/-- The product. -/
def CList.mul (l m : CList) : CList :=
  (normTerms (mulL l.1 m.1 ++ negL (mulL l.2 m.2)), normTerms (mulL l.1 m.2 ++ mulL l.2 m.1))

theorem CList.Of.mul {l m : CList} {z w : ℂ} (hl : l.Of z) (hm : m.Of w) : (l.mul m).Of (z * w) :=
  ⟨listV_normTerms (((hl.1.mul hm.1).append (hl.2.mul hm.2).neg).congr (by rw [Complex.mul_re]; ring)),
    listV_normTerms (((hl.1.mul hm.2).append (hl.2.mul hm.1)).congr (by rw [Complex.mul_im]))⟩

/-- The conjugate. -/
def CList.conj (l : CList) : CList := (l.1, negL l.2)

theorem CList.Of.conj {l : CList} {z : ℂ} (hl : l.Of z) : l.conj.Of ((starRingEnd ℂ) z) :=
  ⟨hl.1.congr (Complex.conj_re z).symm, hl.2.neg.congr (Complex.conj_im z).symm⟩

/-- The sum with an integer. -/
def CList.addInt (l : CList) (k : ℤ) : CList := (l.1 ++ [ofAzInt (AzInt.ofInt k)], l.2)

theorem CList.Of.addInt {l : CList} {z : ℂ} (hl : l.Of z) (k : ℤ) : (l.addInt k).Of (z + k) := by
  have hk := toVal_ofAzInt (AzInt.ofInt k)
  rw [AzInt.toInt_ofInt] at hk
  exact ⟨(hl.1.append (ListV.single hk)).congr (by simp), hl.2.congr (by simp)⟩

/-- `1`. -/
def CList.one : CList := ([AzBigExpFloat.one], [])

theorem CList.one_of : CList.one.Of 1 :=
  ⟨(ListV.single toVal_one').congr Complex.one_re.symm, ListV.nil.congr Complex.one_im.symm⟩

/-- The enclosure of the parts. -/
def CList.box (l : CList) (W : ℕ) : CEncl := (sumEncl l.1 W, sumEncl l.2 W)

theorem CList.Of.box {l : CList} {z : ℂ} (hl : l.Of z) {W : ℕ} (hW : W ≠ 0) : IsC (l.box W) z := ⟨hl.1.isEncl hW, hl.2.isEncl hW⟩

/-- `(l + c) (l + c + σ) ⋯` with `m` factors. -/
def CList.prod (l : CList) (c σ : ℤ) : ℕ → CList
  | 0 => .one
  | m + 1 => (l.prod c σ m).mul (l.addInt (c + σ * m))

theorem CList.Of.prod {l : CList} {z : ℂ} (hl : l.Of z) (c σ : ℤ) (m : ℕ) : (l.prod c σ m).Of (∏ j ∈ range m, (z + ((c + σ * j : ℤ) : ℂ))) := by
  induction m with
  | zero => exact CList.one_of
  | succ m ih => rw [prod_range_succ]; exact ih.mul (hl.addInt _)

/-- A part of `(N/D)(1 + M g)` from exact `N`, `D`, `M` and the enclosure of `g`; `N/D` itself, rounded once, without `g`. -/
def gapRound? (im : Bool) (N D M : CList) (q : Option CEncl) (W p : ℕ) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  let P := N.mul D.conj
  let n := normTerms (mulL D.1 D.1 ++ mulL D.2 D.2)
  if isPosSum n then
    match q with
    | none => some (sumQuotPrecRound (if im then P.2 else P.1) n p mode)
    | some q =>
      let E := sumEncl n W
      let Q := (N.mul M).mul D.conj
      if lt zero E.1 then
        quotRound? (if im then P.2 else P.1) n (CEncl.part im (cMul W (Encl.divPos W (Q.box W).1 E, Encl.divPos W (Q.box W).2 E) q)) W p mode
      else none
  else none

theorem quot_parts (N D : ℂ) : (N / D).re = (N * (starRingEnd ℂ) D).re / (D.re * D.re + D.im * D.im) ∧
    (N / D).im = (N * (starRingEnd ℂ) D).im / (D.re * D.re + D.im * D.im) := by
  have e : N / D = N * (starRingEnd ℂ) D * ((D.re * D.re + D.im * D.im : ℝ) : ℂ)⁻¹ := by
    rw [div_eq_mul_inv, Complex.inv_def, Complex.normSq_apply, mul_assoc, Complex.ofReal_inv]
  rw [e, ← Complex.ofReal_inv]
  constructor
  · rw [Complex.re_mul_ofReal, div_eq_mul_inv]
  · rw [Complex.im_mul_ofReal, div_eq_mul_inv]

theorem gapRound?_eq {im : Bool} {Nl Dl Ml : CList} {N D M : ℂ} (hN : Nl.Of N) (hD : Dl.Of D) (hM' : Ml.Of M) {q : Option CEncl} {t z : ℂ} {W p : ℕ} [NeZero p]
    (hq : match q with | none => t = 0 | some q => IsC q t) (hz : D ≠ 0 → z = N / D * (1 + M * t)) (hW : 64 ≤ W) {mode : RoundingMode}
    {r : AzBigExpFloat × Ordering} (h : gapRound? im Nl Dl Ml q W p mode = some r) : r = roundVal p mode (some ((partC im z : ℝ) : EReal)) := by
  have hW0 : W ≠ 0 := by omega
  have : NeZero W := ⟨hW0⟩
  have hP := hN.mul hD.conj
  have hn := listV_normTerms ((hD.1.mul hD.1).append (hD.2.mul hD.2))
  obtain ⟨d1, d2⟩ := quot_parts N D
  unfold gapRound? at h
  dsimp only at h
  split at h
  swap
  · cases h
  next hpos =>
  have hn0 := (isPosSum_iff hn).mp hpos
  have hD0 : D ≠ 0 := by rintro rfl; simp at hn0
  have hz := hz hD0
  cases q with
  | none =>
    dsimp only at hq h
    subst hq
    rw [mul_zero, add_zero, mul_one] at hz
    rw [Option.some.injEq] at h
    rw [← h, hz]
    cases im
    · have := rounds_sumQuot hP.1 hn hn0 p mode
      rw [← d1] at this; exact this
    · have := rounds_sumQuot hP.2 hn hn0 p mode
      rw [← d2] at this; exact this
  | some q =>
    dsimp only at hq h
    split at h
    swap
    · cases h
    next hE =>
    have hEp := isEnclPos_of_lt' (hn.isEncl hW0) hE
    have hB := ((hN.mul hM').mul hD.conj).box hW0
    obtain ⟨e1, e2⟩ := quot_parts (N * M) D
    have hR : IsC (Encl.divPos W (((Nl.mul Ml).mul Dl.conj).box W).1 (sumEncl (normTerms (mulL Dl.1 Dl.1 ++ mulL Dl.2 Dl.2)) W),
        Encl.divPos W (((Nl.mul Ml).mul Dl.conj).box W).2 (sumEncl (normTerms (mulL Dl.1 Dl.1 ++ mulL Dl.2 Dl.2)) W)) (N * M / D) :=
      ⟨by rw [e1]; exact hB.1.divPos hEp, by rw [e2]; exact hB.2.divPos hEp⟩
    have hM := cMul_isC hW0 hR hq
    have hz' : z = N / D + N * M / D * t := by rw [hz]; ring
    cases im
    · exact quotRound?_eq hP.1 hn hn0 hM.1 (by simp only [partC, Bool.false_eq_true, ↓reduceIte]; rw [hz', Complex.add_re, ← d1]) hW p mode h
    · exact quotRound?_eq hP.2 hn hn0 hM.2 (by simp only [partC, ↓reduceIte]; rw [hz', Complex.add_im, ← d2]) hW p mode h

/-! ### An integer argument -/

/-- The float `x + iy` as a pair of lists. -/
def cl (x y : AzBigExpFloat) : CList := ([x], [y])

theorem cl_of {x y : AzBigExpFloat} {xv yv : ℝ} (hx : x.toVal = some (xv : EReal)) (hy : y.toVal = some (yv : EReal)) : (cl x y).Of ⟨xv, yv⟩ :=
  ⟨ListV.single hx, ListV.single hy⟩

/-- The largest integer argument: the products have about `n²/2` terms if neither `u` nor `v` is zero. -/
def intCap (u v : AzBigExpFloat) : ℕ := if u.isZero || v.isZero then 64 else 16

/-- **A part of `B(x, u + iv)` for a positive integer `x`**, at most `16`, or `64` if `u` or `v` is zero. -/
def gapInt? (im : Bool) (x y u v : AzBigExpFloat) (p : ℕ) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  if y.isZero && isInteger x && lt zero x && decide (posExpNat (expOf x) ≤ 7) then
    let n := (truncToAzInt x).toInt.toNat
    if 1 ≤ n ∧ isZeroSum [x, -(ofAzInt (AzInt.ofInt n))] ∧ n ≤ intCap u v then
      gapRound? im ([ofAzNat (AzNat.ofNat (n - 1).factorial)], []) ((cl u v).prod 0 1 n) .one none 64 p mode
    else none
  else none

theorem gapInt?_eq {im : Bool} {x y u v : AzBigExpFloat} {xv yv uv vv : ℝ} (hx : x.toVal = some (xv : EReal)) (hy : y.toVal = some (yv : EReal))
    (hu : u.toVal = some (uv : EReal)) (hv : v.toVal = some (vv : EReal)) (hb0 : ∀ j : ℕ, (⟨uv, vv⟩ : ℂ) + j ≠ 0) {p : ℕ} [NeZero p]
    {mode : RoundingMode} {r : AzBigExpFloat × Ordering} (h : gapInt? im x y u v p mode = some r) :
    r = roundVal p mode (some ((partC im (Complex.Gamma ⟨xv, yv⟩ * Complex.Gamma ⟨uv, vv⟩ / Complex.Gamma (⟨xv, yv⟩ + ⟨uv, vv⟩)) : ℝ) : EReal)) := by
  unfold gapInt? at h
  dsimp only at h
  generalize (truncToAzInt x).toInt.toNat = n at h
  split at h
  swap
  · cases h
  next hc =>
  split at h
  swap
  · cases h
  next hc2 =>
  obtain ⟨hn, hz, -⟩ := hc2
  simp only [Bool.and_eq_true] at hc
  have hy0 : yv = 0 := by
    have := (isZero_iff_toVal y).mp hc.1.1.1
    rw [hy] at this; exact_mod_cast Option.some.inj this
  have hk := toVal_ofAzInt (AzInt.ofInt n)
  rw [AzInt.toInt_ofInt] at hk
  have hxn : xv = n := by
    have := (isZeroSum_iff (ListV.cons hx (ListV.single (toVal_neg_of_coe hk)))).mp hz
    push_cast at this; linarith
  have ha : (⟨xv, yv⟩ : ℂ) = ((n - 1 : ℕ) : ℂ) + 1 := by
    apply Complex.ext
    · simp [hxn, Nat.cast_sub hn]
    · simp [hy0]
  have hF : CList.Of ([ofAzNat (AzNat.ofNat (n - 1).factorial)], []) (((n - 1).factorial : ℕ) : ℂ) :=
    ⟨(ListV.single (toVal_ofAzNat_ofNat _)).congr (by simp), ListV.nil.congr (by simp)⟩
  refine gapRound?_eq (t := 0) hF ((cl_of hu hv).prod 0 1 n) CList.one_of rfl (fun hD => ?_) le_rfl h
  have e : ∏ j ∈ range n, ((⟨uv, vv⟩ : ℂ) + ((0 + 1 * (j : ℤ) : ℤ) : ℂ)) = ∏ j ∈ range n, ((⟨uv, vv⟩ : ℂ) + j) := by
    refine prod_congr rfl fun j _ => ?_
    push_cast; ring
  rw [e] at hD ⊢
  have hGb : Complex.Gamma ⟨uv, vv⟩ ≠ 0 := Complex.Gamma_ne_zero fun m hm => hb0 m (by rw [hm]; ring)
  have h1 : (((n - 1 : ℕ) : ℂ) + 1) = n := by rw [Nat.cast_sub hn]; push_cast; ring
  rw [ha, Complex.Gamma_nat_eq_factorial, h1, add_comm (n : ℂ), Gamma_rise hb0 n]
  field_simp; ring

/-! ### Arguments next to integers -/

/-- The list of `N`. -/
def numL (k : ℤ) (X : CList) : CList := if 1 ≤ k then X.prod 1 1 (k - 1).toNat else .one
/-- The list of `D`. -/
def denL (k : ℤ) (X : CList) : CList := if 1 ≤ k then .one else X.prod 0 (-1) ((-k).toNat + 1)
/-- The list of `shN`. -/
def shNL (k : ℤ) (C : CList) : CList := if 0 ≤ k then .one else C.prod 0 1 (-k).toNat
/-- The list of `shD`. -/
def shDL (k : ℤ) (B : CList) : CList := if 0 ≤ k then B.prod 0 1 k.toNat else .one

theorem CList.Of.of_eq {l : CList} {z w : ℂ} (h : l.Of z) (e : z = w) : l.Of w := e ▸ h

theorem numL_of (k : ℤ) {X : CList} {x : ℂ} (hX : X.Of x) : (numL k X).Of (numC k x) := by
  unfold numL numC; split_ifs
  · exact (hX.prod 1 1 _).of_eq (prod_congr rfl fun j _ => by push_cast; ring)
  · exact CList.one_of

theorem denL_of (k : ℤ) {X : CList} {x : ℂ} (hX : X.Of x) : (denL k X).Of (denC k x) := by
  unfold denL denC; split_ifs
  · exact CList.one_of
  · exact (hX.prod 0 (-1) _).of_eq (prod_congr rfl fun j _ => by push_cast; ring)

theorem shNL_of (k : ℤ) {X : CList} {x : ℂ} (hX : X.Of x) : (shNL k X).Of (shN k x) := by
  unfold shNL shN; split_ifs
  · exact CList.one_of
  · exact (hX.prod 0 1 _).of_eq (prod_congr rfl fun j _ => by push_cast; ring)

theorem shDL_of (k : ℤ) {X : CList} {x : ℂ} (hX : X.Of x) : (shDL k X).Of (shD k x) := by
  unfold shDL shD; split_ifs
  · exact (hX.prod 0 1 _).of_eq (prod_congr rfl fun j _ => by push_cast; ring)
  · exact CList.one_of

/-- A box with a positive `nearExpC` is not that of `0`. -/
theorem ne_zero_of_nearExpC {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal)) (hb : b.toVal = some (bv : EReal))
    (h : 0 < nearExpC (ptEncl a, ptEncl b)) : (⟨av, bv⟩ : ℂ) ≠ 0 := by
  intro h0
  have h1 : av = 0 := by simpa using congrArg Complex.re h0
  have h2 : bv = 0 := by simpa using congrArg Complex.im h0
  have z1 : a.isZero = true := by rw [isZero_iff_toVal, ha, h1, EReal.coe_zero]
  have z2 : b.isZero = true := by rw [isZero_iff_toVal, hb, h2, EReal.coe_zero]
  have e : nearExpC (ptEncl a, ptEncl b) = 0 := by
    unfold nearExpC cMag endsC ptEncl
    simp [z1, z2]
  omega

/-- The enclosure of `(Γ(1 + x)Γ(1 + y)/Γ(1 + x + y) − 1)/(xy)`. -/
def tripleG (W ex ey : ℕ) (Z₃ : Encl) (X Y T : CEncl) : CEncl :=
  let Z := divE W (enclMulAny W (Encl.pi W) (Encl.pi W)) (Encl.exact (ofAzNat (AzNat.ofNat 6)))
  let M := cAdd W (negE Z, ptEncl zero) (cMul W (Z₃, ptEncl zero) T)
  let ε := ptEncl (remF (2 * min ex ey - 11))
  let Z' := Encl.widen W Z₃ (ptEncl (remF (min ex ey - 13)))
  (Encl.widen W M.1 ε, if 7 ≤ min ex ey ∧ isZeroE Y.2 then enclMulAny W X.2 Z' else if 7 ≤ min ex ey ∧ isZeroE X.2 then enclMulAny W Y.2 Z'
    else Encl.widen W M.2 ε)

theorem scaled_isEncl {W : ℕ} (hW : W ≠ 0) {A V : Encl} {a v w : ℝ} {E : ℤ} (hA : IsEncl A a) (hV : IsEncl V v) (h : |w - v * a| ≤ |v| * (2 : ℝ) ^ (-E)) :
    IsEncl (enclMulAny W V (Encl.widen W A (ptEncl (remF E)))) w := by
  have : NeZero W := ⟨hW⟩
  by_cases h0 : v = 0
  · rw [h0, abs_zero, zero_mul, zero_mul, sub_zero] at h
    rw [abs_eq_zero.mp (le_antisymm h (abs_nonneg _))]
    have := enclMulAny_spec hV (hA.widen (w := W) (remF_isEncl0 E) (by rw [sub_self, abs_zero]; positivity)) hW
    rwa [h0, zero_mul] at this
  · rw [show w = v * (w / v) by field_simp]
    refine enclMulAny_spec hV (hA.widen (w := W) (remF_isEncl0 E) ?_) hW
    rw [← mul_le_mul_iff_of_pos_left (abs_pos.mpr h0), ← abs_mul, mul_sub, mul_div_cancel₀ _ h0]
    exact h

theorem tripleG_isC {W ex ey : ℕ} (hW : 64 ≤ W) {Z₃ : Encl} (hZ₃ : IsEncl Z₃ CGamma.zeta3C) {X Y T : CEncl} {x y : ℂ} (hX : IsC X x) (hY : IsC Y y)
    (hT : IsC T (x + y)) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hex : 5 ≤ ex) (hey : 5 ≤ ey) (hx : ‖x‖ ≤ (1 / 2 : ℝ) ^ ex) (hy : ‖y‖ ≤ (1 / 2 : ℝ) ^ ey) :
    IsC (tripleG W ex ey Z₃ X Y T) ((Complex.Gamma (1 + x) * Complex.Gamma (1 + y) / Complex.Gamma (1 + x + y) - 1) / (x * y)) := by
  have hW0 : W ≠ 0 := by omega
  have hZ : IsC (negE (divE W (enclMulAny W (Encl.pi W) (Encl.pi W)) (Encl.exact (ofAzNat (AzNat.ofNat 6)))), ptEncl zero) (-((Real.pi ^ 2 / 6 : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_neg]
    exact ⟨by rw [Complex.ofReal_re]; exact isEncl_neg (zeta2E_spec hW), by rw [Complex.ofReal_im]; exact ptEncl_spec toVal_zero_real⟩
  have hZ3 : IsC (Z₃, ptEncl zero) (CGamma.zeta3C : ℂ) :=
    ⟨by rw [Complex.ofReal_re]; exact hZ₃, by rw [Complex.ofReal_im]; exact ptEncl_spec toVal_zero_real⟩
  have hM := cAdd_isC hW0 hZ (cMul_isC hW0 hZ3 hT)
  have mx := half_pow_le_of (min_le_left ex ey) hx
  have my := half_pow_le_of (min_le_right ex ey) hy
  have hs : ‖x‖ + ‖y‖ ≤ 2 * (1 / 2 : ℝ) ^ min ex ey := by linarith
  have h32 : (1 / 2 : ℝ) ^ 5 = 1 / 32 := by norm_num
  have h7 : (1 / 2 : ℝ) ^ 7 = 1 / 128 := by norm_num
  have hB := (CGamma.triple_div hx0 hy0 (by rw [← h32]; exact half_pow_le_of hex hx) (by rw [← h32]; exact half_pow_le_of hey hy)).trans
    (show _ ≤ (2 : ℝ) ^ (-(2 * ((min ex ey : ℕ) : ℤ) - 11)) by
      have e1 : (2 : ℝ) ^ (-(2 * ((min ex ey : ℕ) : ℤ) - 11)) = 2048 * ((1 / 2 : ℝ) ^ min ex ey) ^ 2 := by
        rw [half_pow_eq, ← zpow_natCast, ← zpow_mul, show (2048 : ℝ) = 2 ^ (11 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
      rw [e1]
      have := pow_le_pow_left₀ (by positivity) hs 2
      nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ min ex ey)])
  have hw := widen_isC hW0 hM hB
  have him : ∀ {a b : ℂ} {A : CEncl}, IsC A a → b.im = 0 → a ≠ 0 → b ≠ 0 → ‖a‖ ≤ 1 / 128 → ‖b‖ ≤ 1 / 128 → ‖a‖ + ‖b‖ ≤ 2 * (1 / 2 : ℝ) ^ min ex ey →
      IsEncl (enclMulAny W A.2 (Encl.widen W Z₃ (ptEncl (remF (((min ex ey : ℕ) : ℤ) - 13)))))
        ((Complex.Gamma (1 + a) * Complex.Gamma (1 + b) / Complex.Gamma (1 + a + b) - 1) / (a * b)).im := by
    intro a b A hA hbi ha0 hb0 ha hb hab
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, b = t := ⟨b.re, by apply Complex.ext <;> simp [hbi]⟩
    have hbn : ‖(t : ℂ)‖ = |t| := by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hbn] at hb hab
    have h := CGamma.triple_div_im (x := a) (y := t) ha0 (by exact_mod_cast hb0) ha hb
    refine scaled_isEncl hW0 hZ₃ hA.2 ?_
    have e1 : (2 : ℝ) ^ (-(((min ex ey : ℕ) : ℤ) - 13)) = 8192 * (1 / 2 : ℝ) ^ min ex ey := by
      rw [half_pow_eq, show (8192 : ℝ) = 2 ^ (13 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; congr 1; ring
    rw [Complex.sub_im] at h
    have e2 : (-((Real.pi ^ 2 / 6 : ℝ) : ℂ) + (CGamma.zeta3C : ℂ) * (a + t)).im = a.im * CGamma.zeta3C := by
      simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re]; ring
    rw [e2] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    rw [e1]
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ min ex ey := by positivity
    linarith
  refine ⟨hw.1, ?_⟩
  unfold tripleG
  dsimp only
  split_ifs with c1 c2
  · exact him hX (eq_zero_of_isZeroE c1.2 hY.2) hx0 hy0 (by rw [← h7]; exact half_pow_le_of (by omega) hx) (by rw [← h7]; exact half_pow_le_of (by omega) hy) hs
  · have := him hY (eq_zero_of_isZeroE c2.2 hX.2) hy0 hx0 (by rw [← h7]; exact half_pow_le_of (by omega) hy) (by rw [← h7]; exact half_pow_le_of (by omega) hx)
      (by linarith)
    rwa [mul_comm (Complex.Gamma (1 + y)), show 1 + y + x = 1 + x + y by ring, mul_comm y x] at this
  · exact hw.2

/-- The enclosure of `(Γ(1 + x)Γ(c)/Γ(c + x) − 1)/x`, as `quotBox`. -/
def quotG (P : ℕ → Option (CEncl × Option Encl)) (X : CEncl) (e d W : ℕ) : Option CEncl :=
  match P W with
  | none => none
  | some (G, g) =>
    let Δ := cSub W (negE (gammaE W), ptEncl zero) G
    let s := max (max (cMag Δ).toNat (d + 1)) 4 + 2
    if s + 2 ≤ e then
      let ε := ptEncl (remF (e - 2 * s - 2))
      match g with
      | some G₁ =>
        let Z := divE W (enclMulAny W (Encl.pi W) (Encl.pi W)) (Encl.exact (ofAzNat (AzNat.ofNat 6)))
        let A₂ := enclMulAny W (ptEncl halfF) (Encl.add W (enclMulAny W Δ.1 Δ.1) (Encl.sub W Z G₁))
        some (Encl.widen W Δ.1 ε, enclMulAny W X.2 (Encl.widen W A₂ (ptEncl (remF (e - 3 * s - 5)))))
      | none => some (Encl.widen W Δ.1 ε, Encl.widen W Δ.2 ε)
    else none

theorem quotG_isC {P : ℕ → Option (CEncl × Option Encl)} {c : ℂ} (hP : PsiSpec P c) {X : CEncl} {x : ℂ} (hX : IsC X x) (hx0 : x ≠ 0) {e d W : ℕ}
    (hW : 64 ≤ W) (hx : ‖x‖ ≤ (1 / 2 : ℝ) ^ e) (hd : ∀ k : ℕ, (1 / 2 : ℝ) ^ d ≤ ‖c + k‖) {q : CEncl} (h : quotG P X e d W = some q) :
    IsC q ((Complex.Gamma (1 + x) * Complex.Gamma c / Complex.Gamma (c + x) - 1) / x) := by
  have hV : W ≠ 0 := by omega
  have : NeZero W := ⟨hV⟩
  have hδ : (0 : ℝ) < (1 / 2 : ℝ) ^ d := by positivity
  have hc0 : ∀ j : ℕ, c + j ≠ 0 := fun j h0 => by have := hd j; rw [h0, norm_zero] at this; linarith
  unfold quotG at h
  split at h
  · cases h
  next G g hPW =>
  obtain ⟨hG, hg⟩ := hP hc0 W hW G g hPW
  have hγ : IsC (negE (gammaE W), ptEncl zero) (Complex.digamma 1) := by
    rw [CGamma.digamma_one, ← Complex.ofReal_neg]
    exact ⟨by rw [Complex.ofReal_re]; exact isEncl_neg (gammaE_spec hW), by rw [Complex.ofReal_im]; exact ptEncl_spec toVal_zero_real⟩
  have hΔ := cSub_isC hV hγ hG
  dsimp only at h
  generalize cSub W (negE (gammaE W), ptEncl zero) G = Δ at h hΔ
  generalize hsd : max (max (cMag Δ).toNat (d + 1)) 4 + 2 = s at h
  split at h
  swap
  · cases h
  next hse =>
  have hR := quotRadius_of hΔ hd hsd
  have hxs : ‖x‖ ≤ (1 / 2 : ℝ) ^ s / 4 := by
    have := half_pow_le_of (m := s + 2) hse hx
    rw [pow_add] at this; norm_num at this ⊢; linarith
  have hB := (CGamma.quot_div hR hx0 hxs).trans (show _ ≤ (2 : ℝ) ^ (-((e : ℤ) - 2 * s - 2)) by
    have e1 : (2 : ℝ) ^ (-((e : ℤ) - 2 * s - 2)) = 4 * ((1 / 2 : ℝ) ^ e / ((1 / 2 : ℝ) ^ s) ^ 2) := by
      rw [half_pow_eq, half_pow_eq, ← zpow_natCast, ← zpow_mul, ← zpow_sub₀ (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      congr 1; push_cast; ring
    rw [e1, mul_div_assoc]
    have h3 : ‖x‖ / ((1 / 2 : ℝ) ^ s) ^ 2 ≤ (1 / 2 : ℝ) ^ e / ((1 / 2 : ℝ) ^ s) ^ 2 := by gcongr
    have h4 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ e / ((1 / 2 : ℝ) ^ s) ^ 2 := by positivity
    linarith)
  have hw := widen_isC hV hΔ hB
  split at h
  · next G₁ =>
    rw [Option.some.injEq] at h
    subst h
    obtain ⟨hci, hG₁⟩ := hg G₁ rfl
    refine ⟨hw.1, ?_⟩
    have hcr : c = ((c.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hci]
    rw [hcr] at hR
    have hI := CGamma.quot_div_im hR hx0 hxs
    rw [← hcr] at hI
    have hΔ1 : IsEncl Δ.1 (-Real.eulerMascheroniConstant - DLMF.psiR c.re) := by
      have h1 := hΔ.1
      rw [Complex.sub_re, CGamma.digamma_one] at h1
      have e1 : (Complex.digamma c).re = DLMF.psiR c.re := by unfold DLMF.psiR; rw [← hcr]
      rw [e1] at h1
      simpa using h1
    have hA2 := enclMulAny_spec (ptEncl_spec toVal_halfF) ((enclMulAny_spec hΔ1 hΔ1 hV).add (w := W) ((zeta2E_spec hW).sub (w := W) hG₁)) hV
    rw [show 1 / 2 * ((-Real.eulerMascheroniConstant - DLMF.psiR c.re) * (-Real.eulerMascheroniConstant - DLMF.psiR c.re) + (Real.pi ^ 2 / 6 - polygammaR 1 c.re)) =
      ((-Real.eulerMascheroniConstant - DLMF.psiR c.re) ^ 2 + (Real.pi ^ 2 / 6 - polygammaR 1 c.re)) / 2 by ring] at hA2
    refine scaled_isEncl hV hA2 hX.2 (hI.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)))
    have e1 : (2 : ℝ) ^ (-((e : ℤ) - 3 * s - 5)) = 32 * ((1 / 2 : ℝ) ^ e / ((1 / 2 : ℝ) ^ s) ^ 3) := by
      rw [half_pow_eq, half_pow_eq, ← zpow_natCast, ← zpow_mul, ← zpow_sub₀ (by norm_num), show (32 : ℝ) = 2 ^ (5 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      congr 1; push_cast; ring
    rw [e1, mul_div_assoc]
    have h3 : ‖x‖ / ((1 / 2 : ℝ) ^ s) ^ 3 ≤ (1 / 2 : ℝ) ^ e / ((1 / 2 : ℝ) ^ s) ^ 3 := by gcongr
    have h4 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ e / ((1 / 2 : ℝ) ^ s) ^ 3 := by positivity
    linarith
  · rw [Option.some.injEq] at h
    subst h
    exact hw

/-- **A part of `B(k + x + iy, l + u + iv)`** for two arguments next to integers, `s = (k, x)` and `t = (l, u)`. -/
def gapBoth? (im : Bool) (s : AzInt × AzBigExpFloat) (y : AzBigExpFloat) (t : AzInt × AzBigExpFloat) (v : AzBigExpFloat) (p : ℕ) (mode : RoundingMode) :
    Option (AzBigExpFloat × Ordering) :=
  let X := (ptEncl s.2, ptEncl y)
  let Y := (ptEncl t.2, ptEncl v)
  let ex := nearExpC X
  let ey := nearExpC Y
  let k := s.1.toInt
  let l := t.1.toInt
  if k.natAbs ≤ 16 ∧ l.natAbs ≤ 16 ∧ 5 ≤ ex ∧ 5 ≤ ey then
    let T : CList := ([s.2, t.2], [y, v])
    let N := ((numL k (cl s.2 y)).mul (numL l (cl t.2 v))).mul (denL (k + l) T)
    let D := ((denL k (cl s.2 y)).mul (denL l (cl t.2 v))).mul (numL (k + l) T)
    let W := p + 64
    (zeta3E W).bind fun Z₃ => gapRound? im N D ((cl s.2 y).mul (cl t.2 v)) (some (tripleG W ex ey Z₃ X Y (T.box W))) W p mode
  else none

theorem gapBoth?_eq {im : Bool} {x y u v : AzBigExpFloat} {xv yv uv vv : ℝ} (hx : x.toVal = some (xv : EReal)) (hy : y.toVal = some (yv : EReal))
    (hu : u.toVal = some (uv : EReal)) (hv : v.toVal = some (vv : EReal)) {s t : AzInt × AzBigExpFloat} (hs : splitF x = some s) (ht : splitF u = some t)
    {p : ℕ} [NeZero p] {mode : RoundingMode} {r : AzBigExpFloat × Ordering} (h : gapBoth? im s y t v p mode = some r) :
    r = roundVal p mode (some ((partC im (Complex.Gamma ⟨xv, yv⟩ * Complex.Gamma ⟨uv, vv⟩ / Complex.Gamma (⟨xv, yv⟩ + ⟨uv, vv⟩)) : ℝ) : EReal)) := by
  obtain ⟨dv, hd, e⟩ := splitF_spec hx (k := s.1) (d := s.2) hs
  obtain ⟨dv', hd', e'⟩ := splitF_spec hu (k := t.1) (d := t.2) ht
  unfold gapBoth? at h
  dsimp only at h
  split at h
  swap
  · cases h
  next hc =>
  obtain ⟨-, -, hex, hey⟩ := hc
  obtain ⟨Z₃, hZ₃, h⟩ := Option.bind_eq_some_iff.mp h
  have hW : 64 ≤ p + 64 := by omega
  have hW0 : p + 64 ≠ 0 := by omega
  have hX := cl_of hd hy
  have hY := cl_of hd' hv
  have hT : CList.Of ([s.2, t.2], [y, v]) ((⟨dv, yv⟩ : ℂ) + ⟨dv', vv⟩) := ⟨listV_pair hd hd', listV_pair hy hv⟩
  have hXb : IsC (ptEncl s.2, ptEncl y) ⟨dv, yv⟩ := ⟨ptEncl_spec hd, ptEncl_spec hy⟩
  have hYb : IsC (ptEncl t.2, ptEncl v) ⟨dv', vv⟩ := ⟨ptEncl_spec hd', ptEncl_spec hv⟩
  have hxe := norm_le_nearExpC hXb (by omega)
  have hye := norm_le_nearExpC hYb (by omega)
  have hx0 := ne_zero_of_nearExpC hd hy (by omega)
  have hy0 := ne_zero_of_nearExpC hd' hv (by omega)
  have hq := tripleG_isC hW (zeta3E_spec hW hZ₃) hXb hYb (hT.box hW0) hx0 hy0 hex hey hxe hye
  have ea : (⟨xv, yv⟩ : ℂ) = ((s.1.toInt : ℤ) : ℂ) + ⟨dv, yv⟩ := by apply Complex.ext <;> simp [e]
  have eb : (⟨uv, vv⟩ : ℂ) = ((t.1.toInt : ℤ) : ℂ) + ⟨dv', vv⟩ := by apply Complex.ext <;> simp [e']
  refine gapRound?_eq (((numL_of _ hX).mul (numL_of _ hY)).mul (denL_of _ hT)) (((denL_of _ hX).mul (denL_of _ hY)).mul (numL_of _ hT)) (hX.mul hY) hq (fun hD => ?_) hW h
  rw [ea, eb]
  generalize (⟨dv, yv⟩ : ℂ) = a at hD hxe hx0 ⊢
  generalize (⟨dv', vv⟩ : ℂ) = b at hD hye hy0 ⊢
  rw [both_split hD (half_pow_le_of hex hxe) (half_pow_le_of hey hye), mul_div_cancel₀ _ (mul_ne_zero hx0 hy0)]
  ring

/-- **A part of `B(k + x + iy, u + iv)`**, `s = (k, x)`. -/
def gapOne? (im : Bool) (s : AzInt × AzBigExpFloat) (y u v : AzBigExpFloat) (p : ℕ) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  let k := s.1.toInt
  if k.natAbs ≤ 16 ∧ (k = 0 ∨ smallExp u) ∧ posExpNat (expOf u) ≤ 4096 ∧ posExpNat (expOf v) ≤ 4096 ∧ 16 ≤ nearExpC (ptEncl s.2, ptEncl y) then
    let c := if k = 0 then u else exactAdd u (ofAzInt s.1)
    match poleExp? (ptEncl c, ptEncl v) ((splitF u).map fun t => ptEncl t.2) with
    | none => none
    | some d =>
      if d ≤ 16384 then
        let W := p + 4 * d + 64
        let X := cl s.2 y
        (quotG (psiF c v) (ptEncl s.2, ptEncl y) (nearExpC (ptEncl s.2, ptEncl y)) d W).bind fun q =>
          gapRound? im ((numL k X).mul (shNL k (cl c v))) ((denL k X).mul (shDL k (cl u v))) X (some q) W p mode
      else none
  else none

theorem gapOne?_eq {im : Bool} {x y u v : AzBigExpFloat} {xv yv uv vv : ℝ} (hx : x.toVal = some (xv : EReal)) (hy : y.toVal = some (yv : EReal))
    (hu : u.toVal = some (uv : EReal)) (hv : v.toVal = some (vv : EReal)) (hb0 : ∀ j : ℕ, (⟨uv, vv⟩ : ℂ) + j ≠ 0) {s : AzInt × AzBigExpFloat}
    (hs : splitF x = some s) {p : ℕ} [NeZero p] {mode : RoundingMode} {r : AzBigExpFloat × Ordering} (h : gapOne? im s y u v p mode = some r) :
    r = roundVal p mode (some ((partC im (Complex.Gamma ⟨xv, yv⟩ * Complex.Gamma ⟨uv, vv⟩ / Complex.Gamma (⟨xv, yv⟩ + ⟨uv, vv⟩)) : ℝ) : EReal)) := by
  obtain ⟨dv, hd, e⟩ := splitF_spec hx (k := s.1) (d := s.2) hs
  unfold gapOne? at h
  dsimp only at h
  split at h
  swap
  · cases h
  next hc1 =>
  have hc : (if s.1.toInt = 0 then u else exactAdd u (ofAzInt s.1)).toVal = some ((uv + (s.1.toInt : ℤ) : ℝ) : EReal) := by
    split_ifs with h0
    · rw [hu, h0]; simp
    · exact toVal_exactAdd_real' hu (toVal_ofAzInt s.1)
  generalize (if s.1.toInt = 0 then u else exactAdd u (ofAzInt s.1)) = c at h hc
  split at h
  · cases h
  next d hdp =>
  split at h
  swap
  · cases h
  have hW : 64 ≤ p + 4 * d + 64 := by omega
  have hW0 : p + 4 * d + 64 ≠ 0 := by omega
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  have hdd := poleExp?_spec (c := ⟨uv + (s.1.toInt : ℤ), vv⟩) ⟨ptEncl_spec hc, ptEncl_spec hv⟩ (F := (splitF u).map fun t => ptEncl t.2) (fun f hf => by
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hf
    obtain ⟨tv, htv, e'⟩ := splitF_spec hu (k := t.1) (d := t.2) ht
    exact ⟨t.1.toInt + s.1.toInt, tv, by rw [e']; push_cast; ring, ptEncl_spec htv⟩) hdp
  have hX := cl_of hd hy
  have hXb : IsC (ptEncl s.2, ptEncl y) ⟨dv, yv⟩ := ⟨ptEncl_spec hd, ptEncl_spec hy⟩
  have hxe := norm_le_nearExpC hXb (by omega)
  have hx0 := ne_zero_of_nearExpC hd hy (by omega)
  have hqC := quotG_isC (psiF_spec hc hv) hXb hx0 hW hxe hdd hq
  have ea : (⟨xv, yv⟩ : ℂ) = ((s.1.toInt : ℤ) : ℂ) + ⟨dv, yv⟩ := by apply Complex.ext <;> simp [e]
  have ec : (⟨uv + (s.1.toInt : ℤ), vv⟩ : ℂ) = ⟨uv, vv⟩ + ((s.1.toInt : ℤ) : ℂ) := by apply Complex.ext <;> simp
  have hc0 : ∀ j : ℕ, (⟨uv + (s.1.toInt : ℤ), vv⟩ : ℂ) + j ≠ 0 := fun j h0 => by
    have h1 := hdd j
    rw [h0, norm_zero] at h1
    exact absurd h1 (not_le.mpr (by positivity))
  refine gapRound?_eq ((numL_of _ hX).mul (shNL_of _ (cl_of hc hv))) ((denL_of _ hX).mul (shDL_of _ (cl_of hu hv))) hX hqC (fun hD => ?_) hW h
  rw [ea]
  generalize (⟨uv + (s.1.toInt : ℤ), vv⟩ : ℂ) = c' at ec hc0 ⊢
  generalize (⟨dv, yv⟩ : ℂ) = a at hD hxe hx0 ⊢
  rw [one_split ec hb0 hc0 hD ((half_pow_le_of (show 3 ≤ _ by omega) hxe).trans (by norm_num)), mul_div_cancel₀ _ hx0]
  ring

/-! ### Other arguments -/

/-- `cbetaBox` without forming `a + b`. -/
def cbetaSum (ar ai br bi : AzBigExpFloat) (w : ℕ) : Option CEncl :=
  cbetaMul (w + 64) (cgamAny false ar ai w) (cgamAny false br bi w) (crgamSum [ar, br] [ai, bi] w)

theorem cbetaSum_spec {ar ai br bi : AzBigExpFloat} {a b c d : ℝ} (har : ar.toVal = some (a : EReal)) (hai : ai.toVal = some (b : EReal))
    (hbr : br.toVal = some (c : EReal)) (hbi : bi.toVal = some (d : EReal)) (h1 : b = 0 → a ≠ 0) (h2 : d = 0 → c ≠ 0) {w : ℕ} (hw : 64 ≤ w) {q : CEncl}
    (h : cbetaSum ar ai br bi w = some q) : IsC q (Complex.Gamma ⟨a, b⟩ * Complex.Gamma ⟨c, d⟩ / Complex.Gamma (⟨a, b⟩ + ⟨c, d⟩)) := by
  rw [← gC_mul_eq]
  refine cbetaMul_spec (by omega) (fun _ hp => cgamAny_spec har hai h1 hw hp) (fun _ hp => cgamAny_spec hbr hbi h2 hw hp) (fun _ hp => ?_) h
  have := crgamSum_isC (listV_pair har hbr) (listV_pair hai hbi) hw hp
  simp only [gC, ↓reduceIte]
  exact this

/-- The first answer for the numbers of a list. -/
def firstTry (l : List ℕ) (f : ℕ → Option (AzBigExpFloat × Ordering)) : Option (AzBigExpFloat × Ordering) :=
  match l with
  | [] => none
  | w :: l => orTry (f w) fun _ => firstTry l f

theorem firstTry_mem {l : List ℕ} {f : ℕ → Option (AzBigExpFloat × Ordering)} {r : AzBigExpFloat × Ordering} (h : firstTry l f = some r) :
    ∃ w ∈ l, f w = some r := by
  induction l with
  | nil => cases h
  | cons w l ih =>
    unfold firstTry orTry at h
    split at h
    · next hw => exact ⟨w, List.mem_cons_self, hw.trans h⟩
    · obtain ⟨w', hw', h⟩ := ih h
      exact ⟨w', List.mem_cons_of_mem _ hw', h⟩

/-- A few rounds of Ziv's loop on a family of boxes, as an attempt. -/
def boxAttempt (im : Bool) (box : ℕ → Option CEncl) (p : ℕ) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  firstTry [p + 64, 2 * p + 128, 4 * p + 256] fun w => (box w).bind fun q => roundBox? im q w p mode

theorem boxAttempt_eq {im : Bool} {box : ℕ → Option CEncl} {z : ℂ} (hbox : ∀ w q, 64 ≤ w → box w = some q → IsC q z) {p : ℕ} [NeZero p]
    {mode : RoundingMode} {r : AzBigExpFloat × Ordering} (h : boxAttempt im box p mode = some r) :
    r = roundVal p mode (some ((partC im z : ℝ) : EReal)) := by
  obtain ⟨w, hw, h⟩ := firstTry_mem h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  have h64 : 64 ≤ w := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    omega
  exact roundBox?_eq (hbox w q h64 hq) h64 p mode h

/-- Are all exponents moderate above, and not all of them moderate below? -/
def isGap (x y u v : AzBigExpFloat) : Bool :=
  !(smallExp x && smallExp y && smallExp u && smallExp v) &&
    [x, y, u, v].all fun t => decide (posExpNat (expOf t) ≤ 4096)

/-- **A part of `B(x + iy, u + iv)` for exponents far apart.** -/
def betaGap? (im : Bool) (x y u v : AzBigExpFloat) (p : ℕ) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  if isGap x y u v then
    orTry (gapInt? im x y u v p mode) fun _ => orTry (gapInt? im u v x y p mode) fun _ =>
      orTry ((splitF x).bind fun s => (splitF u).bind fun t => gapBoth? im s y t v p mode) fun _ =>
      orTry ((splitF x).bind fun s => gapOne? im s y u v p mode) fun _ =>
      orTry ((splitF u).bind fun t => gapOne? im t v x y p mode) fun _ => boxAttempt im (cbetaSum x y u v) p mode
  else none

theorem betaGap?_eq {im : Bool} {x y u v : AzBigExpFloat} {xv yv uv vv : ℝ} (hx : x.toVal = some (xv : EReal)) (hy : y.toVal = some (yv : EReal))
    (hu : u.toVal = some (uv : EReal)) (hv : v.toVal = some (vv : EReal)) (ha0 : ∀ j : ℕ, (⟨xv, yv⟩ : ℂ) + j ≠ 0)
    (hb0 : ∀ j : ℕ, (⟨uv, vv⟩ : ℂ) + j ≠ 0) {p : ℕ} [NeZero p] {mode : RoundingMode} {r : AzBigExpFloat × Ordering}
    (h : betaGap? im x y u v p mode = some r) :
    r = roundVal p mode (some ((partC im (Complex.Gamma ⟨xv, yv⟩ * Complex.Gamma ⟨uv, vv⟩ / Complex.Gamma (⟨xv, yv⟩ + ⟨uv, vv⟩)) : ℝ) : EReal)) := by
  have sw : Complex.Gamma ⟨xv, yv⟩ * Complex.Gamma ⟨uv, vv⟩ / Complex.Gamma (⟨xv, yv⟩ + ⟨uv, vv⟩) =
      Complex.Gamma ⟨uv, vv⟩ * Complex.Gamma ⟨xv, yv⟩ / Complex.Gamma (⟨uv, vv⟩ + ⟨xv, yv⟩) := by rw [mul_comm, add_comm]
  have n0 : ∀ {a b : ℝ}, (∀ j : ℕ, (⟨a, b⟩ : ℂ) + j ≠ 0) → b = 0 → a ≠ 0 := fun h h1 h2 => h 0 (by rw [h1, h2]; simp; rfl)
  unfold betaGap? at h
  split at h
  swap
  · cases h
  refine orTry_eq (fun r h => gapInt?_eq hx hy hu hv hb0 h) (fun r h => orTry_eq (fun r h => by rw [sw]; exact gapInt?_eq hu hv hx hy ha0 h)
    (fun r h => orTry_eq (fun r h => ?_) (fun r h => orTry_eq (fun r h => ?_) (fun r h => orTry_eq (fun r h => ?_) (fun r h => ?_) h) h) h) h) h
  · obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    exact gapBoth?_eq hx hy hu hv hs ht h
  · obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
    exact gapOne?_eq hx hy hu hv hb0 hs h
  · obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    rw [sw]; exact gapOne?_eq hu hv hx hy ha0 ht h
  · exact boxAttempt_eq (fun w q hw hq => cbetaSum_spec hx hy hu hv (n0 ha0) (n0 hb0) hw hq) h

end Azurite.AzBigExpFloat
