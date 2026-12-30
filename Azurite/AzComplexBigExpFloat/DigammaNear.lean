/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.DigammaBracket
public import Azurite.AzComplexBigExpFloat.LnGammaNear
public import Azurite.AzBigExpFloat.Equiv.PolygammaBracket
public import Azurite.AzBigExpFloat.Equiv.DigammaBracket

@[expose] public section

/-!
# The brackets of the complex digamma function

`cpsiApprox im a b p mode w` is the bracket of a part of `ψ(a + ib)`, `b > 0`, for Ziv's loop: the first that decides the
rounding among

* **the bracket next to the real axis** (`cpsiNear?`), for `b ≤ D 2^(−w/2−4)` with `D` the distance from `a` to the poles
  `0, −1, −2, …` (`a` itself for `a ≥ 1/2`, else its distance to the nearest integer): the imaginary part is
  `b ψ′(a) · [1 − b²/D², 1]` and the real part `ψ(a) ± b² ψ′(a)/D` (`CGamma.digamma_near_axis`), from the enclosures of the real
  functions `ψ` and `ψ′`.  The enclosure of `DigammaBracket.lean` is accurate to an absolute error, and would need as many bits as
  `b` is small for the imaginary part, which is about `b ψ′(a)` there;
* **the bracket next to the pole at `0`** (`cpsiTinyRe`, `cpsiTinyIm`), for `|a|, |b| < 2^(−17)`: `ψ(z) = −1/z + ψ(z + 1)` with
  `Re ψ(z + 1) = −γ` up to `4 (|a| + b)` and `Im ψ(z + 1)` between `b` and `2b` (`CGamma.digamma_tiny`); the ends are the
  quotients `(−a + |z|² g)/|z|²` and `(b + |z|² k)/|z|²` of exact sums, as for `Γ` (`GammaNear.lean`).  The parts of `−1/z` can be
  floats, and the other brackets would then need as many bits as `z` is small;
* **the enclosure** `cpsiBox`.

Next to the other poles `−n` there is no such bracket: the loop needs about twice as many bits as `z + n` is small where a part of
`−1/(z + n)` is a float.
-/

namespace Azurite.AzBigExpFloat

/-- The enclosure of a lower bound `D` for the distances from `a` to the poles of `ψ`: `a` for `a ≥ 1/2`, else the distance from `a`
to the nearest integer. -/
def cpsiNearD (a : AzBigExpFloat) (W : ℕ) : Encl := if le halfF a then ptEncl a else sumEncl (cgamAbsD a) W

/-- The enclosure of a part of `ψ(a + ib)` next to the real axis, from those of `ψ′(a)` and `ψ(a)`; `none` if one of them fails. -/
def cpsiNearE (im : Bool) (a b : AzBigExpFloat) (W : ℕ) : Option Encl :=
  match polygammaEncl 1 a (lt zero a) W with
  | none => none
  | some P =>
    if im then
      some ((enclMulAny W (enclMulAny W (ptEncl b) P) (Encl.sub W (ptEncl one)
          (enclMulAny W (Encl.divPos W (ptEncl b) (cpsiNearD a W)) (Encl.divPos W (ptEncl b) (cpsiNearD a W))))).1,
        (enclMulAny W (ptEncl b) P).2)
    else
      match digammaEncl a (expOf a) (lt zero a) W with
      | none => none
      | some G =>
        some ((Encl.sub W G (enclMulAny W (enclMulAny W (ptEncl b) (Encl.divPos W (ptEncl b) (cpsiNearD a W))) P)).1,
          (Encl.add W G (enclMulAny W (enclMulAny W (ptEncl b) (Encl.divPos W (ptEncl b) (cpsiNearD a W))) P)).2)

/-- **The bracket of a part of `ψ(a + ib)` next to the real axis**, used for `b 2^(w/2+4) ≤ D`. -/
def cpsiNear? (im : Bool) (a b : AzBigExpFloat) (w : ℕ) : Option (Roundable × Roundable) :=
  if lt zero (cpsiNearD a (w + 64)).1 && le (b <<< (AzNat.ofNat (w / 2 + 4)).toAzInt) (cpsiNearD a (w + 64)).1 then
    (cpsiNearE im a b (w + 64)).map fun E => listApprox [] (fun _ => E) w
  else none

/-- `D` is a positive lower bound of the distances to the poles, and `a` is no integer unless it is positive. -/
theorem cpsiNearD_spec {a : AzBigExpFloat} {av : ℝ} (ha : a.toVal = some (av : EReal)) {W : ℕ} (hW : W ≠ 0)
    (hpos : lt zero (cpsiNearD a W).1 = true) :
    ∃ D : ℝ, 0 < D ∧ IsEnclPos (cpsiNearD a W) D ∧ (∀ k : ℕ, D ≤ |(k : ℝ) + av|) ∧ (av ≤ 0 → ∀ n : ℤ, av ≠ n) := by
  unfold cpsiNearD at hpos ⊢
  by_cases hh : le halfF a = true
  · rw [ite_eq_left hh] at hpos ⊢
    have hav : (1 / 2 : ℝ) ≤ av := (le_eq_true_iff toVal_halfF ha).mp hh
    refine ⟨av, by linarith, isEnclPos_of_lt' (ptEncl_spec ha) hpos, fun k => ?_, fun h0 => by linarith⟩
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [abs_of_nonneg (by linarith)]
    linarith
  · rw [ite_eq_right hh] at hpos ⊢
    obtain ⟨hD, -⟩ := cgamAbsD_spec ha
    have hE := isEnclPos_of_lt' (hD.isEncl hW) hpos
    have hd0 := pos_of_isEnclPos hE
    have hd2 := cgamNearInt_spec ha
    set n0 := (cgamNearInt a).toInt with hn0
    have key : ∀ m : ℤ, |av - n0| ≤ |av - m| := fun m => by
      by_cases hm : m = n0
      · rw [hm]
      · have h1 : (1 : ℝ) ≤ |((n0 - m : ℤ) : ℝ)| := by
          have : (1 : ℤ) ≤ |n0 - m| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hm))
          exact_mod_cast this
        have h2 : |((n0 - m : ℤ) : ℝ)| ≤ |av - m| + |av - n0| := by
          have e : ((n0 - m : ℤ) : ℝ) = (av - m) - (av - n0) := by push_cast; ring
          rw [e]
          exact abs_sub _ _
        linarith
    refine ⟨|av - n0|, hd0, hE, fun k => ?_, fun _ n hn => ?_⟩
    · have := key (-(k : ℤ))
      rwa [show av - ((-(k : ℤ) : ℤ) : ℝ) = (k : ℝ) + av by push_cast; ring] at this
    · have := key n
      have e : av - (n : ℝ) = 0 := by rw [hn]; ring
      rw [e, abs_zero] at this
      linarith

/-- **The enclosure next to the real axis holds the part of `ψ(a + ib)`.** -/
theorem cpsiNearE_spec {im : Bool} {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) (hb0 : 0 < bv) {W : ℕ} (hW : 64 ≤ W) (hpos : lt zero (cpsiNearD a W).1 = true) {E : Encl}
    (h : cpsiNearE im a b W = some E) : IsEncl E (partC im (Complex.digamma ⟨av, bv⟩)) := by
  have : NeZero W := ⟨by omega⟩
  have hW0 : W ≠ 0 := by omega
  obtain ⟨D, hD0, hDE, hDa, hni⟩ := cpsiNearD_spec ha hW0 hpos
  obtain ⟨k1, k2, k3⟩ := CGamma.digamma_near_axis hb0 hD0 hDa
  have hposa : lt zero a = true → 0 < av := fun hc => (lt_eq_true_iff toVal_zero_real ha).mp hc
  have hnega : lt zero a = false → av ≤ 0 := fun hc => by
    by_contra hcon
    have := (lt_eq_true_iff toVal_zero_real ha).mpr (lt_of_not_ge hcon)
    rw [hc] at this
    exact Bool.noConfusion this
  have hB := ptEncl_spec hb
  have hT : IsEncl (Encl.divPos W (ptEncl b) (cpsiNearD a W)) (bv / D) := hB.divPos hDE
  unfold cpsiNearE at h
  split at h
  · exact absurd h (by simp)
  · next P hP =>
    have hPs : IsEncl P (polygammaR 1 av) :=
      polygammaEncl_spec le_rfl ha hposa (fun hc => hni (hnega hc)) hW hP
    by_cases him : im = true
    · subst him
      rw [ite_eq_left rfl] at h
      obtain rfl := Option.some.inj h
      have hbP := enclMulAny_spec hB hPs hW0
      have hF : IsEncl (Encl.sub W (ptEncl one) (enclMulAny W (Encl.divPos W (ptEncl b) (cpsiNearD a W))
          (Encl.divPos W (ptEncl b) (cpsiNearD a W)))) (1 - bv / D * (bv / D)) :=
        (ptEncl_spec toVal_one').sub (enclMulAny_spec hT hT hW0)
      refine isEncl_hull (enclMulAny_spec hbP hF hW0) hbP ?_ k2
      simp only [partC, ↓reduceIte]
      rw [show bv / D * (bv / D) = bv ^ 2 / D ^ 2 by ring]
      exact k1
    · have him' : im = false := by simpa using him
      subst him'
      rw [ite_eq_right (by simp)] at h
      split at h
      · exact absurd h (by simp)
      · next G hG =>
        obtain rfl := Option.some.inj h
        have hGs : IsEncl G (DLMF.psiR av) :=
          digammaEncl_spec ha hposa (fun hc => ⟨lt_of_le_of_ne (hnega hc) (by
            have := hni (hnega hc) 0
            simpa using this), hni (hnega hc)⟩) (expOf a) hW hG
        have hR := enclMulAny_spec (enclMulAny_spec hB hT hW0) hPs hW0
        have e : bv * (bv / D) * polygammaR 1 av = bv ^ 2 * polygammaR 1 av / D := by ring
        rw [e] at hR
        have k3' := abs_le.mp k3
        refine isEncl_hull (hGs.sub hR) (hGs.add hR) ?_ ?_
        · simp only [partC, Bool.false_eq_true, ↓reduceIte]
          linarith only [k3'.1]
        · simp only [partC, Bool.false_eq_true, ↓reduceIte]
          linarith only [k3'.2]

theorem cpsiNear?_spec {im : Bool} {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) (hb0 : 0 < bv) {w : ℕ} (hw : 64 ≤ w) {q : Roundable × Roundable}
    (h : cpsiNear? im a b w = some q) : IsBracket q (partC im (Complex.digamma ⟨av, bv⟩)) := by
  unfold cpsiNear? at h
  by_cases hc : (lt zero (cpsiNearD a (w + 64)).1 && le (b <<< (AzNat.ofNat (w / 2 + 4)).toAzInt) (cpsiNearD a (w + 64)).1) = true
  swap
  · rw [ite_eq_right hc] at h
    exact absurd h (by simp)
  rw [ite_eq_left hc] at h
  rw [Bool.and_eq_true] at hc
  obtain ⟨E, hE, rfl⟩ := Option.map_eq_some_iff.mp h
  exact isBracket_listApprox_nil (A := fun _ => E) hw (cpsiNearE_spec ha hb hb0 (by omega) hc.1 hE)

/-! ### Next to the pole at `0` -/

/-- **The bracket of `Re ψ(a + ib)` next to the pole at `0`**: `(−a + |z|² g)/|z|²` at the ends `g` of an enclosure of
`−γ ± 5 (|a| + |b|)`. -/
def cpsiTinyRe (a b : AzBigExpFloat) (w : ℕ) : Roundable × Roundable :=
  let t := mulUp 64 (ofAzNat (AzNat.ofNat 5)) (addPrecRound a.abs b.abs 64 .Ceiling).1
  let glo := (subPrecRound (-(eulerGammaBracket w).2) t w .Floor).1
  let ghi := (addPrecRound (-(eulerGammaBracket w).1) t w .Ceiling).1
  (fun P M => sumQuotPrecRound [-a, exactMul (exactMul a a) glo, exactMul (exactMul b b) glo] [exactMul a a, exactMul b b] P M,
    fun P M => sumQuotPrecRound [-a, exactMul (exactMul a a) ghi, exactMul (exactMul b b) ghi] [exactMul a a, exactMul b b] P M)

theorem cpsiTinyRe_spec {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal)) (hb : b.toVal = some (bv : EReal))
    (hb0 : 0 < bv) (hta : isTiny17 a = true) (htb : isTiny17 b = true) {w : ℕ} (hw : 64 ≤ w) :
    IsBracket (cpsiTinyRe a b w) (Complex.digamma ⟨av, bv⟩).re := by
  have h64 : NeZero 64 := ⟨by norm_num⟩
  have hza := isTiny17_spec ha hta
  have hzb := isTiny17_spec hb htb
  obtain ⟨-, -, -, -, hNpos⟩ := tiny_facts av hb0
  have hzb' : bv ≤ 1 / 16 := by
    have := (abs_lt.mp hzb).2
    linarith
  obtain ⟨hG, -, -⟩ := CGamma.digamma_tiny hb0 (by linarith : |av| ≤ 1 / 16) hzb'
  have ha' := toVal_abs_of_isFinite (isFinite_of_toVal_coe ha)
  have hb' := toVal_abs_of_isFinite (isFinite_of_toVal_coe hb)
  rw [fval_of_toVal_coe ha] at ha'
  rw [fval_of_toVal_coe hb] at hb'
  obtain ⟨sv, hs, hs1⟩ := addCeiling_ge ha' hb' 64
  obtain ⟨tv, ht, ht1⟩ := mulUp_spec (W := 64) (by norm_num) (toVal_ofAzNat_ofNat 5) hs (a := 5) (b := |av| + |bv|)
    (by norm_num) (by norm_num) (by positivity) hs1
  obtain ⟨g1, g2, hg1, hg2, k1, k2⟩ := gamma_ends ht hw
  have hbabs : |bv| = bv := abs_of_pos hb0
  have hpos : 0 < |av| + bv := by positivity
  refine ⟨_, _, rounds_tinyEnd ha hb (toVal_neg_of_coe ha) hg1 hNpos, rounds_tinyEnd ha hb (toVal_neg_of_coe ha) hg2 hNpos, ?_, ?_⟩
  · have := (abs_le.mp hG).1
    rw [hbabs] at ht1
    rw [neg_div]
    linarith
  · have := (abs_le.mp hG).2
    rw [hbabs] at ht1
    rw [neg_div]
    linarith

/-- **The bracket of `Im ψ(a + ib)` next to the pole at `0`**: `(b + |z|² k)/|z|²` for `k = b/2` and `k = 2b`. -/
def cpsiTinyIm (a b : AzBigExpFloat) : Roundable × Roundable :=
  (fun P M => sumQuotPrecRound [b, exactMul (exactMul a a) (b <<< AzInt.ofInt (-1)), exactMul (exactMul b b) (b <<< AzInt.ofInt (-1))]
      [exactMul a a, exactMul b b] P M,
    fun P M => sumQuotPrecRound [b, exactMul (exactMul a a) (exactMul (ofAzNat (AzNat.ofNat 2)) b),
      exactMul (exactMul b b) (exactMul (ofAzNat (AzNat.ofNat 2)) b)] [exactMul a a, exactMul b b] P M)

theorem cpsiTinyIm_spec {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal)) (hb : b.toVal = some (bv : EReal))
    (hb0 : 0 < bv) (hta : isTiny17 a = true) (htb : isTiny17 b = true) :
    IsBracket (cpsiTinyIm a b) (Complex.digamma ⟨av, bv⟩).im := by
  have hza := isTiny17_spec ha hta
  have hzb := isTiny17_spec hb htb
  obtain ⟨-, -, -, -, hNpos⟩ := tiny_facts av hb0
  have hzb' : bv ≤ 1 / 16 := by
    have := (abs_lt.mp hzb).2
    linarith
  obtain ⟨-, h1, h2⟩ := CGamma.digamma_tiny hb0 (by linarith : |av| ≤ 1 / 16) hzb'
  have hlo := toVal_shift_neg hb 1
  have hhi := toVal_exactMul_coe (toVal_ofAzNat_ofNat 2) hb
  refine ⟨_, _, rounds_tinyEnd ha hb hb hlo hNpos, rounds_tinyEnd ha hb hb hhi hNpos, ?_, ?_⟩
  · have : bv / 2 ^ 1 < bv := by rw [pow_one]; linarith
    linarith
  · push_cast
    linarith

/-- The bracket next to the pole at `0`, for `|a|, |b| < 2^(−17)`. -/
def cpsiTiny? (im : Bool) (a b : AzBigExpFloat) (w : ℕ) : Option (Roundable × Roundable) :=
  if isTiny17 a && isTiny17 b then some (if im then cpsiTinyIm a b else cpsiTinyRe a b w) else none

theorem cpsiTiny?_spec {im : Bool} {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) (hb0 : 0 < bv) {w : ℕ} (hw : 64 ≤ w) {q : Roundable × Roundable}
    (h : cpsiTiny? im a b w = some q) : IsBracket q (partC im (Complex.digamma ⟨av, bv⟩)) := by
  unfold cpsiTiny? at h
  by_cases hc : (isTiny17 a && isTiny17 b) = true
  swap
  · rw [ite_eq_right hc] at h
    exact absurd h (by simp)
  rw [ite_eq_left hc] at h
  rw [Bool.and_eq_true] at hc
  obtain rfl := Option.some.inj h
  cases im
  · simpa [partC] using cpsiTinyRe_spec ha hb hb0 hc.1 hc.2 hw
  · simpa [partC] using cpsiTinyIm_spec ha hb hb0 hc.1 hc.2

/-- **The bracket of a part of `ψ(a + ib)`**, `b > 0`, at the working precision `w`: a special one if it decides the rounding, else
that of the enclosure `cpsiBox`. -/
def cpsiApprox (im : Bool) (a b : AzBigExpFloat) (p : ℕ) (mode : RoundingMode) (w : ℕ) : Roundable × Roundable :=
  firstBracket p mode [fun _ => cpsiTiny? im a b w, fun _ => cpsiNear? im a b w,
    fun _ => (cpsiBox a b w).map fun q => listApprox [] (fun _ => CEncl.part im q) w]

theorem cpsiApprox_spec {im : Bool} {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) (hb0 : 0 < bv) {p : ℕ} {mode : RoundingMode} {w : ℕ} (hw : 64 ≤ w)
    (h : (roundingPossible (cpsiApprox im a b p mode w).1 (cpsiApprox im a b p mode w).2 p mode).isSome = true) :
    IsBracket (cpsiApprox im a b p mode w) (partC im (Complex.digamma ⟨av, bv⟩)) := by
  refine firstBracket_spec (fun f hf q hq => ?_) h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact cpsiTiny?_spec ha hb hb0 hw hq
  · exact cpsiNear?_spec ha hb hb0 hw hq
  · obtain ⟨box, hbox, rfl⟩ := Option.map_eq_some_iff.mp hq
    have hC := cpsiBox_spec ha hb hbox
    refine isBracket_listApprox_nil (A := fun _ => CEncl.part im box) hw ?_
    cases im
    · exact hC.1
    · exact hC.2

end Azurite.AzBigExpFloat
