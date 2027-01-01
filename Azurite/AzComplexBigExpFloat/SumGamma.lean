/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.LnBetaBracket
public import Azurite.AzBigExpFloat.Equiv.FloorGe

@[expose] public section

/-!
# The gamma function at a sum of floats that is not formed

`a + b` has as many bits as the exponents of `a` and `b` are apart, which is beyond the memory for `2^(−10^30) + 1`.  The functions here
take a number as the list of the terms of its sum instead.

* `crgamSum` and `clgamSum` enclose `1/Γ` and `ln Γ` at a complex number given by two lists: `crgamBoxE`, `clgamBoxE` and, on the real
  axis, the steps of `gammaCore` need enclosures of the argument, of its distance to an integer and the like, which `sumEncl` gives at
  a cost that does not depend on the gaps.
* `isZeroSum`, `isIntSum`, `isPoleSum` and `axisKSum` decide exactly whether a sum of two floats is zero, an integer or a pole of `Γ`, and
  give the multiple of `π` of `ln Γ` there.
-/

namespace Azurite.AzBigExpFloat

/-! ### Tests -/

/-- Is the sum of the list positive? -/
def isPosSum (l : List AzBigExpFloat) : Bool := sumIsNeg (negL l)

theorem isPosSum_iff {l : List AzBigExpFloat} {v : ℝ} (hl : ListV l v) : isPosSum l = true ↔ 0 < v := by
  unfold isPosSum; rw [hl.neg.isNeg]; constructor <;> intro h <;> linarith

/-- Is the sum of the list zero? -/
def isZeroSum (l : List AzBigExpFloat) : Bool := !sumIsNeg l && !isPosSum l

theorem isZeroSum_iff {l : List AzBigExpFloat} {v : ℝ} (hl : ListV l v) : isZeroSum l = true ↔ v = 0 := by
  unfold isZeroSum
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', Bool.eq_false_iff, Bool.eq_false_iff, ne_eq, ne_eq, hl.isNeg, isPosSum_iff hl]
  constructor
  · rintro ⟨h1, h2⟩; linarith [not_lt.mp h1, not_lt.mp h2]
  · rintro rfl; exact ⟨lt_irrefl _, lt_irrefl _⟩

theorem listV_pair {x y : AzBigExpFloat} {xv yv : ℝ} (hx : x.toVal = some (xv : EReal)) (hy : y.toVal = some (yv : EReal)) : ListV [x, y] (xv + yv) :=
  ListV.cons hx (ListV.single hy)

/-- A precision at which every integer of the size of `x + y` is a float. -/
def intPrec (x y : AzBigExpFloat) : ℕ := posExpNat (max (expOf x) (expOf y)) + 1

theorem abs_add_lt_intPrec {x y : AzBigExpFloat} {xv yv : ℝ} (hx : x.toVal = some (xv : EReal)) (hy : y.toVal = some (yv : EReal)) :
    |xv + yv| < 2 ^ intPrec x y := by
  have key : ∀ {t : AzBigExpFloat} {tv : ℝ}, t.toVal = some (tv : EReal) → expOf t ≤ max (expOf x) (expOf y) →
      |tv| < 2 ^ posExpNat (max (expOf x) (expOf y)) := fun {t tv} ht hle => by
    refine (abs_lt_two_zpow_expOf ht).trans_le ?_
    rw [← zpow_natCast]
    refine zpow_le_zpow_right₀ (by norm_num) ?_
    have h1 := (AzInt.le_iff_toInt_le _ _).mp hle
    have h2 : (max (expOf x) (expOf y)).toInt ≤ posExpNat (max (expOf x) (expOf y)) := by
      unfold posExpNat
      rw [toInt_eq_of_sign]
      split_ifs <;> omega
    omega
  have h1 := key hx (le_max_left _ _)
  have h2 := key hy (le_max_right _ _)
  unfold intPrec
  rw [pow_succ]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- The greatest float below `x + y` with the bits of its integer part. -/
def sumFloor (x y : AzBigExpFloat) : AzBigExpFloat := (sumPrecRound [x, y] (intPrec x y) .Floor).1

theorem sumFloor_spec {x y : AzBigExpFloat} {xv yv : ℝ} (hx : x.toVal = some (xv : EReal)) (hy : y.toVal = some (yv : EReal)) :
    ∃ r : ℝ, (sumFloor x y).toVal = some (r : EReal) ∧ r ≤ xv + yv ∧ ∀ n : ℤ, (n : ℝ) ≤ xv + yv → |(n : ℝ)| ≤ 2 ^ intPrec x y → (n : ℝ) ≤ r := by
  have : NeZero (intPrec x y) := ⟨by unfold intPrec; omega⟩
  have hl := listV_pair hx hy
  have e : sumFloor x y = (roundVal (intPrec x y) .Floor (some ((xv + yv : ℝ) : EReal))).1 := by
    unfold sumFloor; rw [sumPrecRound_eq, spec_sum_of_finite hl.1, hl.2]
  obtain ⟨r, hr, h1, -⟩ := roundVal_floor_spec (intPrec x y) (xv + yv)
  refine ⟨r, by rw [e, hr], h1, fun n hn hP => ?_⟩
  have hm := mem_floatSet_mul_zpow (intPrec x y) n 0 (by exact_mod_cast hP)
  rw [zpow_zero, mul_one] at hm
  obtain ⟨v, hv, -, h2⟩ := roundVal_floor_ge (intPrec x y) hm hn
  rw [hr, Option.some.injEq, EReal.coe_eq_coe_iff] at hv
  rwa [hv]

/-- Is `x + y` an integer? -/
def isIntSum (x y : AzBigExpFloat) : Bool := isInteger (sumFloor x y) && isZeroSum [x, y, -(sumFloor x y)]

theorem isIntSum_iff {x y : AzBigExpFloat} {xv yv : ℝ} (hx : x.toVal = some (xv : EReal)) (hy : y.toVal = some (yv : EReal)) :
    isIntSum x y = true ↔ ∃ k : ℤ, xv + yv = k := by
  obtain ⟨r, hr, h1, h2⟩ := sumFloor_spec hx hy
  have hl : ListV [x, y, -(sumFloor x y)] (xv + yv - r) :=
    (ListV.cons hx (ListV.cons hy (ListV.single (toVal_neg_of_coe hr)))).congr (by ring)
  unfold isIntSum
  rw [Bool.and_eq_true, isInteger_iff_of_toVal hr, isZeroSum_iff hl]
  constructor
  · rintro ⟨⟨n, hn⟩, h⟩; exact ⟨n, by linarith⟩
  · rintro ⟨n, hn⟩
    have h3 := h2 n hn.ge (by rw [← hn]; exact (abs_add_lt_intPrec hx hy).le)
    exact ⟨⟨n, by linarith⟩, by linarith⟩

/-- Is `x + y` a pole of `Γ`? -/
def isPoleSum (x y : AzBigExpFloat) : Bool := !isPosSum [x, y] && isIntSum x y

theorem isPoleSum_iff {x y : AzBigExpFloat} {xv yv : ℝ} (hx : x.toVal = some (xv : EReal)) (hy : y.toVal = some (yv : EReal)) :
    isPoleSum x y = true ↔ xv + yv ≤ 0 ∧ ∃ k : ℤ, xv + yv = k := by
  unfold isPoleSum
  rw [Bool.and_eq_true, isIntSum_iff hx hy, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, isPosSum_iff (listV_pair hx hy), not_lt]

/-- The multiple of `π` that is the imaginary part of `ln Γ(x + y)` for a real `x + y` that is no pole. -/
def axisKSum (x y : AzBigExpFloat) : AzInt :=
  if isPosSum [x, y] then 0 else if isInteger (sumFloor x y) then truncToAzInt (sumFloor x y) else truncToAzInt (sumFloor x y) - 1

theorem axisKSum_spec {x y : AzBigExpFloat} {xv yv : ℝ} (hx : x.toVal = some (xv : EReal)) (hy : y.toVal = some (yv : EReal))
    (h : 0 < xv + yv ∨ (xv + yv < 0 ∧ ∀ k : ℤ, xv + yv ≠ k)) : (axisKSum x y).toInt = if 0 < xv + yv then 0 else ⌊xv + yv⌋ := by
  unfold axisKSum
  have hp := isPosSum_iff (listV_pair hx hy)
  rcases h with h | ⟨hn, hk⟩
  · rw [ite_eq_left (hp.mpr h), ite_eq_left h]; rfl
  · rw [ite_eq_right (fun hc => absurd (hp.mp hc) (by linarith)), ite_eq_right (show ¬0 < xv + yv by linarith)]
    obtain ⟨r, hr, h1, h2⟩ := sumFloor_spec hx hy
    have hP := abs_lt.mp (abs_add_lt_intPrec hx hy)
    have hfl : ((⌊xv + yv⌋ : ℤ) : ℝ) ≤ r := by
      refine h2 _ (Int.floor_le _) ?_
      have h3 : (-(2 ^ intPrec x y : ℤ)) ≤ ⌊xv + yv⌋ := Int.le_floor.mpr (by push_cast; exact hP.1.le)
      have h4 : ((⌊xv + yv⌋ : ℤ) : ℝ) ≤ 0 := (Int.floor_le _).trans hn.le
      rw [abs_of_nonpos h4]
      have h5 : ((-(2 ^ intPrec x y : ℤ) : ℤ) : ℝ) ≤ ((⌊xv + yv⌋ : ℤ) : ℝ) := by exact_mod_cast h3
      push_cast at h5; linarith
    have hlt := Int.lt_floor_add_one (xv + yv)
    have hfr : ⌊xv + yv⌋ = ⌊r⌋ := (Int.floor_eq_iff.mpr ⟨hfl, by linarith⟩).symm
    rw [hfr]
    split_ifs with hi
    · obtain ⟨n, hn'⟩ := (isInteger_iff_of_toVal hr).mp hi
      have h6 := (truncToAzInt_spec hr).1
      rw [hn'] at h6 ⊢
      rw [Int.floor_intCast]
      have h7 : |(truncToAzInt (sumFloor x y)).toInt - n| < 1 := by exact_mod_cast h6
      have := Int.abs_lt_one_iff.mp h7
      omega
    · exact (AzComplexBigExpFloat.floor_eq_trunc_sub_one hr (by linarith) fun hc => hi ((isInteger_iff_of_toVal hr).mpr hc)).symm

/-! ### The upper half plane -/

/-- The sum rounded to `64` bits, for choices that the proofs do not depend on. -/
def sumApprox (l : List AzBigExpFloat) : AzBigExpFloat := (sumPrecRound l 64 .Nearest).1

/-- An integer next to the sum. -/
def nearSum (R : List AzBigExpFloat) : AzInt :=
  let k := cgamNearInt (sumApprox R)
  if sumIsNeg (halfF :: negL (R ++ [-(ofAzInt k)])) then k + 1 else if sumIsNeg (halfF :: (R ++ [-(ofAzInt k)])) then k - 1 else k

/-- The terms of the distance of the sum to `k`. -/
def distSum (R : List AzBigExpFloat) (k : AzInt) : List AzBigExpFloat :=
  if sumIsNeg (R ++ [-(ofAzInt k)]) then negL (R ++ [-(ofAzInt k)]) else R ++ [-(ofAzInt k)]

theorem dist_spec {R : List AzBigExpFloat} {rv : ℝ} (hR : ListV R rv) (k : AzInt) :
    ListV (distSum R k) |rv - k.toInt| ∧ (if sumIsNeg (R ++ [-(ofAzInt k)]) then rv - k.toInt ≤ 0 else 0 ≤ rv - k.toInt) := by
  have hD : ListV (R ++ [-(ofAzInt k)]) (rv - k.toInt) := (hR.append (ListV.single (toVal_neg_of_coe (toVal_ofAzInt k)))).congr (by ring)
  unfold distSum
  by_cases hs : sumIsNeg (R ++ [-(ofAzInt k)]) = true
  · have h0 := hD.isNeg.mp hs
    rw [ite_eq_left hs, ite_eq_left hs]
    exact ⟨hD.neg.congr (abs_of_neg h0).symm, h0.le⟩
  · have h0 : 0 ≤ rv - k.toInt := not_lt.mp fun hc => hs (hD.isNeg.mpr hc)
    rw [ite_eq_right hs, ite_eq_right hs]
    exact ⟨hD.congr (abs_of_nonneg h0).symm, h0⟩

/-- The arguments of `crgamBoxE` and `clgamBoxE` without the working precision. -/
abbrev BoxE : Type := ℕ → Bool → Encl → Encl → Bool → AzInt → Encl → Encl → Option CEncl

/-- `E` encloses `f`, with the reflection and without it. -/
def BoxE.For (E : BoxE) (f : ℂ → ℂ) : Prop :=
  (∀ V X B neg k A A', 64 ≤ V → ∀ av bv : ℝ, IsEncl X av → IsEncl B bv → ∀ q, E V false X B neg k A A' = some q → IsC q (f ⟨av, bv⟩)) ∧
  ∀ V X B neg (k : AzInt) A A', 64 ≤ V → ∀ av bv d : ℝ, IsEncl X (1 - av) → IsEncl B bv → av = k.toInt + d → |d| ≤ 1 / 2 →
    (if neg then d ≤ 0 else 0 ≤ d) → IsEncl A |d| → IsEncl A' (1 / 2 - |d|) → ∀ q, E V true X B neg k A A' = some q → IsC q (f ⟨av, bv⟩)

/-- The value of `E` at the sums `R + iI`, `I > 0`. -/
def sumBox (E : BoxE) (R I : List AzBigExpFloat) (w : ℕ) : Option CEncl :=
  let V := cgamPrecOf (posExpNat (max (expOf (sumApprox R)) (expOf (sumApprox I)))) w
  if !sumIsNeg (R ++ [-halfF]) then E V false (sumEncl R V) (sumEncl I V) false 0 (ptEncl zero) (ptEncl zero)
  else
    let k := nearSum R
    if sumIsNeg (halfF :: negL (distSum R k)) then none
    else E V true (sumEncl (one :: negL R) V) (sumEncl I V) (sumIsNeg (R ++ [-(ofAzInt k)])) k (sumEncl (distSum R k) V)
      (sumEncl (halfF :: negL (distSum R k)) V)

theorem sumBox_isC {E : BoxE} {f : ℂ → ℂ} (hE : E.For f) {R I : List AzBigExpFloat} {rv iv : ℝ} (hR : ListV R rv) (hI : ListV I iv) {w : ℕ} {q : CEncl}
    (h : sumBox E R I w = some q) : IsC q (f ⟨rv, iv⟩) := by
  unfold sumBox at h
  dsimp only at h
  generalize hV' : cgamPrecOf (posExpNat (max (expOf (sumApprox R)) (expOf (sumApprox I)))) w = V at h
  have hV : 64 ≤ V := by rw [← hV']; unfold cgamPrecOf; omega
  have hV0 : V ≠ 0 := by omega
  split at h
  · exact hE.1 _ _ _ _ _ _ _ hV _ _ (hR.isEncl hV0) (hI.isEncl hV0) _ h
  · generalize nearSum R = k at h
    obtain ⟨hD, hs⟩ := dist_spec hR k
    have hA' : ListV (halfF :: negL (distSum R k)) (1 / 2 - |rv - k.toInt|) := (ListV.cons toVal_halfF hD.neg).congr (by ring)
    split_ifs at h with h1
    have hle : |rv - k.toInt| ≤ 1 / 2 := by
      have := not_lt.mp fun hc => h1 (hA'.isNeg.mpr hc)
      linarith
    exact hE.2 _ _ _ _ _ _ _ hV rv iv (rv - k.toInt) (((ListV.cons toVal_one' hR.neg).congr (by ring)).isEncl hV0) (hI.isEncl hV0) (by ring) hle hs
      (hD.isEncl hV0) (hA'.isEncl hV0) _ h

/-! ### The real axis -/

/-- `(neg, b)`: the sign of `Γ` (`recip = false`) or `1/Γ` at the sum and a positive enclosure of its absolute value. -/
def gammaCoreSum (recip : Bool) (R : List AzBigExpFloat) (w : ℕ) : Option (Bool × Encl) :=
  let e := expOf (sumApprox R)
  if isPosSum R then
    let wL := w + gammaLnBits e
    let X := sumEncl R (wL + 32)
    if lt zero X.1 then (gammaExpEncl recip (lnGammaBracketEncl X e wL) w).map fun b => (false, b) else none
  else
    let e' := (if e.sign then e else 0) + 1
    let wL := w + gammaLnBits e'
    let X := sumEncl (one :: negL R) (wL + 32)
    let k := nearSum R
    let A := sumEncl (distSum R k) (w + 16)
    if lt zero X.1 && lt zero A.1 then
      gammaReflect recip (gammaExpEncl false (lnGammaBracketEncl X e' wL) w) (gammaSinOfFrac (sumIsNeg (R ++ [-(ofAzInt k)])) k A (w + 16) w) w
    else none

theorem gammaCoreSum_spec {recip : Bool} {R : List AzBigExpFloat} {rv : ℝ} (hR : ListV R rv) {w : ℕ} (hw : 64 ≤ w) {neg : Bool} {b : Encl}
    (h : gammaCoreSum recip R w = some (neg, b)) : IsEnclPos b ((if neg then -1 else 1) * gammaVal recip rv) := by
  unfold gammaCoreSum at h
  dsimp only at h
  generalize expOf (sumApprox R) = e at h
  split at h
  · next hp =>
    have h0 := (isPosSum_iff hR).mp hp
    split at h
    swap
    · cases h
    next hX =>
    obtain ⟨b', hb', hbeq⟩ := Option.map_eq_some_iff.mp h
    rw [Prod.mk.injEq] at hbeq
    obtain ⟨rfl, rfl⟩ := hbeq
    have hL := lnGammaBracketEncl_spec (isEnclPos_of_lt' (hR.isEncl (by omega)) hX) e (w := w + gammaLnBits e) (by omega)
    simpa using gammaExpEncl_lnGamma h0 hL hw hb'
  · next hp =>
    have h0 : rv ≤ 0 := not_lt.mp fun hc => hp ((isPosSum_iff hR).mpr hc)
    generalize (if e.sign then e else 0) + 1 = e' at h
    generalize nearSum R = k at h
    split at h
    swap
    · cases h
    next hX =>
    rw [Bool.and_eq_true] at hX
    obtain ⟨hD, hs⟩ := dist_spec hR k
    have hX₁ := isEnclPos_of_lt' (((ListV.cons toVal_one' hR.neg).congr (show (1 : ℝ) + -rv = -rv + 1 by ring)).isEncl (w := w + gammaLnBits e' + 32) (by omega)) hX.1
    have hA := isEnclPos_of_lt' (hD.isEncl (w := w + 16) (by omega)) hX.2
    have hL := lnGammaBracketEncl_spec hX₁ e' (w := w + gammaLnBits e') (by omega)
    refine gammaReflect_spec (by linarith) hw (fun G' hG => ?_) (fun neg' S' hS => gammaSinOfFrac_spec ?_ (by omega) hw hS) h
    · have := gammaExpEncl_lnGamma (recip := false) (by linarith : (0 : ℝ) < -rv + 1) hL hw hG
      simpa [gammaVal] using this
    · cases hc : sumIsNeg (R ++ [-(ofAzInt k)])
      · rw [hc] at hs
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hs ⊢
        rwa [abs_of_nonneg hs] at hA
      · rw [hc] at hs
        simp only [↓reduceIte, neg_one_mul] at hs ⊢
        rwa [abs_of_nonpos hs] at hA

/-! ### `1/Γ` and `ln Γ` -/

/-- **The enclosure of `1/Γ` at the sums `R + iI`.** -/
def crgamSum (R I : List AzBigExpFloat) (w : ℕ) : Option CEncl :=
  let E : BoxE := fun V refl X B neg k A A' => crgamBoxE V w refl X B neg k.isOdd A A'
  if isPosSum I then sumBox E R I w
  else if sumIsNeg I then (sumBox E R (negL I) w).map conjC
  else realC (gammaCoreSum true R w)

theorem crgamBoxE_for (w : ℕ) : BoxE.For (fun V refl X B neg k A A' => crgamBoxE V w refl X B neg k.isOdd A A') fun z => (Complex.Gamma z)⁻¹ :=
  ⟨fun _ _ _ _ _ _ _ hV _ _ hX hB _ h => crgamBoxE_spec_direct hV hX hB h,
    fun _ _ _ _ k _ _ hV _ _ _ hX hB hav _ hneg hA hA' _ h => crgamBoxE_spec_refl hV hX hB hav hneg (AzInt.isOdd_iff k) hA hA' h⟩

theorem crgamSum_isC {R I : List AzBigExpFloat} {rv iv : ℝ} (hR : ListV R rv) (hI : ListV I iv) {w : ℕ} (hw : 64 ≤ w) {q : CEncl}
    (h : crgamSum R I w = some q) : IsC q (Complex.Gamma ⟨rv, iv⟩)⁻¹ := by
  unfold crgamSum at h
  dsimp only at h
  split at h
  · exact sumBox_isC (crgamBoxE_for w) hR hI h
  next h1 =>
  split at h
  · obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp h
    have h2 := conjC_isC (sumBox_isC (crgamBoxE_for w) hR hI.neg hq')
    have e : (starRingEnd ℂ) (Complex.Gamma ⟨rv, -iv⟩)⁻¹ = (Complex.Gamma ⟨rv, iv⟩)⁻¹ := by
      rw [map_inv₀, ← Complex.Gamma_conj]; congr 2; apply Complex.ext <;> simp
    rwa [e] at h2
  next h2 =>
  have h0 : iv = 0 := by
    have a1 := not_lt.mp fun hc => h1 ((isPosSum_iff hI).mpr hc)
    have a2 := not_lt.mp fun hc => h2 (hI.isNeg.mpr hc)
    linarith
  have := realC_spec (v := gammaVal true rv) (fun neg b hnb => (gammaCoreSum_spec hR hw hnb).encloses0.encloses) h
  rw [h0]
  have e := gC_ofReal true rv
  simp only [gC, ↓reduceIte] at e
  rwa [e]

/-- **The enclosure of `ln Γ` at the sums `R + iI`**; `K` is the multiple of `π` on the real axis. -/
def clgamSum (R I : List AzBigExpFloat) (K : AzInt) (w : ℕ) : Option CEncl :=
  let E : BoxE := fun V refl X B neg k A A' => clgamBoxE V w refl X B neg k A A'
  if isPosSum I then sumBox E R I w
  else if sumIsNeg I then (sumBox E R (negL I) w).map conjC
  else realLn (gammaCoreSum false R w) (piInt w K) w

theorem clgamBoxE_for (w : ℕ) : BoxE.For (fun V refl X B neg k A A' => clgamBoxE V w refl X B neg k A A') CGamma.logGamma :=
  ⟨fun _ _ _ _ _ _ _ hV _ _ hX hB _ h => clgamBoxE_spec_direct hV hX hB h,
    fun _ _ _ _ _ _ _ hV _ _ _ hX hB hav hd hneg hA hA' _ h => clgamBoxE_spec_refl hV hX hB hav hd hneg hA hA' h⟩

theorem clgamSum_isC {R I : List AzBigExpFloat} {rv iv : ℝ} (hR : ListV R rv) (hI : ListV I iv) {K : AzInt}
    (hK : iv = 0 → (0 < rv ∨ (rv < 0 ∧ ∀ k : ℤ, rv ≠ k)) ∧ K.toInt = if 0 < rv then 0 else ⌊rv⌋) {w : ℕ} (hw : 64 ≤ w) {q : CEncl}
    (h : clgamSum R I K w = some q) : IsC q (CGamma.logGamma ⟨rv, iv⟩) := by
  unfold clgamSum at h
  dsimp only at h
  split at h
  · exact sumBox_isC (clgamBoxE_for w) hR hI h
  next h1 =>
  split at h
  · next h2 =>
    obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp h
    have hi := hI.isNeg.mp h2
    have h3 := conjC_isC (sumBox_isC (clgamBoxE_for w) hR hI.neg hq')
    rwa [← CGamma.logGamma_conj (Complex.mem_slitPlane_iff.mpr (Or.inr (by show -iv ≠ 0; linarith))), conj_mk_neg] at h3
  next h2 =>
  have h0 : iv = 0 := by
    have a1 := not_lt.mp fun hc => h1 ((isPosSum_iff hI).mpr hc)
    have a2 := not_lt.mp fun hc => h2 (hI.isNeg.mpr hc)
    linarith
  obtain ⟨hc, hKv⟩ := hK h0
  rw [h0, logGamma_real hc]
  have eK : (if 0 < rv then (0 : ℝ) else Real.pi * ⌊rv⌋) = (K.toInt : ℝ) * Real.pi := by
    rw [hKv]; split_ifs
    · simp
    · ring
  rw [eK]
  refine realLn_spec (v := Real.Gamma rv) (fun neg b hnb => ?_)
    (enclMulAny_spec (ptEncl_spec (toVal_ofAzInt K)) (enclosesPos_pi hw).encloses0.encloses (by omega)) hw h
  have := gammaCoreSum_spec hR hw hnb
  simp only [gammaVal, Bool.false_eq_true, ↓reduceIte] at this
  have hp := pos_of_isEnclPos this
  have e : (if neg then (-1 : ℝ) else 1) * Real.Gamma rv = |Real.Gamma rv| := by
    rw [← abs_of_pos hp, abs_mul]; cases neg <;> simp
  rwa [e] at this

end Azurite.AzBigExpFloat
