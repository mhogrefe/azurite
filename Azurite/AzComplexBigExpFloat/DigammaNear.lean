/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.DigammaBracket
public import Azurite.AzComplexBigExpFloat.LnGammaNear
public import Azurite.AzComplexBigExpFloat.GammaConv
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
* **the bracket next to a pole `−n`** (`cpsiPole?`), for `t = z + n = u + ib` with `|u|, b < 2^(−17)`: `Re ψ(z) = −u/|t|² + ψ(n + 1)`
  up to `7 (|u| + b)` and `Im ψ(z) = b/|t|²` plus between `b` and `5b` (`CGamma.digamma_pole`), with the real `ψ(n + 1)` from
  `digammaEncl`;
* **the bracket of the imaginary part for a large real part** (`cpsiLargeIm?`), for `a ≥ 4` and `5b² ≤ a`: between
  `b/a + b/(8a²)` and `b/a + b/(2a²) + b/(5a³)` (`CGamma.digamma_im_large`), as quotients of exact sums.  `b/a` can be a float, and
  the other brackets would need more bits than the exponent of `a`;
* **the enclosure** `cpsiBox`.
-/

namespace Azurite.AzBigExpFloat

/-- The enclosure of a lower bound `D` for the distances from `a` to the poles of `ψ`: `a` for `a ≥ 1/2`, else the distance from `a`
to the nearest integer (`0` for an integer, without forming it). -/
def cpsiNearD (a : AzBigExpFloat) (W : ℕ) : Encl :=
  if le halfF a then ptEncl a else if isInteger a then ptEncl zero else sumEncl (cgamAbsD a) W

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
    by_cases hi : isInteger a = true
    · rw [ite_eq_left hi] at hpos
      exact absurd ((lt_eq_true_iff toVal_zero_real toVal_zero_real).mp hpos) (lt_irrefl 0)
    rw [ite_eq_right hi] at hpos ⊢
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

/-! ### Next to a pole `−n` -/

/-- An integer within `1/2` of `a`, as a float; `a` itself if it is an integer, so that no long integer is formed for a large `a`. -/
def nearIntF (a : AzBigExpFloat) : AzBigExpFloat := if isInteger a then a else ofAzInt (cgamNearInt a)

theorem nearIntF_spec {a : AzBigExpFloat} {av : ℝ} (ha : a.toVal = some (av : EReal)) :
    ∃ k : ℤ, (nearIntF a).toVal = some (((k : ℝ) : ℝ) : EReal) ∧ |av - k| ≤ 1 / 2 := by
  unfold nearIntF
  by_cases hi : isInteger a = true
  · obtain ⟨k, hk⟩ := (isInteger_iff_of_toVal ha).mp hi
    refine ⟨k, ?_, ?_⟩
    · rw [ite_eq_left hi, ha, hk]
    · rw [hk, sub_self, abs_zero]
      norm_num
  · rw [ite_eq_right hi]
    exact ⟨(cgamNearInt a).toInt, toVal_ofAzInt _, cgamNearInt_spec ha⟩

theorem toVal_exactAdd_real {x y : AzBigExpFloat} {xv yv : ℝ} (hx : x.toVal = some (xv : EReal)) (hy : y.toVal = some (yv : EReal)) :
    (exactAdd x y).toVal = some ((xv + yv : ℝ) : EReal) := by
  rw [toVal_exactAdd (isFinite_of_toVal_coe hx) (isFinite_of_toVal_coe hy), fval_of_toVal_coe hx, fval_of_toVal_coe hy]

/-- `u = a − k` for the integer `k` next to `a`, exactly. -/
def cpsiPoleU (a : AzBigExpFloat) : AzBigExpFloat := exactAdd a (-(nearIntF a))

/-- The enclosure of `ψ(1 − k)` for the integer `k ≤ 0` next to `a`. -/
def cpsiPoleC (a : AzBigExpFloat) (W : ℕ) : Option Encl :=
  digammaEncl (exactAdd one (-(nearIntF a))) (expOf (exactAdd one (-(nearIntF a)))) true W

/-- **The bracket of `Re ψ(z)` next to the pole `−n`**, `z + n = u + ib`: `(−u + |t|² g)/|t|²` at the ends `g` of an enclosure of
`ψ(n + 1) ± 8 (|u| + b)`, from an enclosure `G` of `ψ(n + 1)`. -/
def cpsiPoleRe (u b : AzBigExpFloat) (G : Encl) (w : ℕ) : Roundable × Roundable :=
  let t := mulUp 64 (ofAzNat (AzNat.ofNat 8)) (addPrecRound u.abs b.abs 64 .Ceiling).1
  let glo := (subPrecRound G.1 t w .Floor).1
  let ghi := (addPrecRound G.2 t w .Ceiling).1
  (fun P M => sumQuotPrecRound [-u, exactMul (exactMul u u) glo, exactMul (exactMul b b) glo] [exactMul u u, exactMul b b] P M,
    fun P M => sumQuotPrecRound [-u, exactMul (exactMul u u) ghi, exactMul (exactMul b b) ghi] [exactMul u u, exactMul b b] P M)

/-- **The bracket of `Im ψ(z)` next to the pole `−n`**: `(b + |t|² k)/|t|²` for `k = b/2` and `k = 5b`. -/
def cpsiPoleIm (u b : AzBigExpFloat) : Roundable × Roundable :=
  (fun P M => sumQuotPrecRound [b, exactMul (exactMul u u) (b <<< AzInt.ofInt (-1)), exactMul (exactMul b b) (b <<< AzInt.ofInt (-1))]
      [exactMul u u, exactMul b b] P M,
    fun P M => sumQuotPrecRound [b, exactMul (exactMul u u) (exactMul (ofAzNat (AzNat.ofNat 5)) b),
      exactMul (exactMul b b) (exactMul (ofAzNat (AzNat.ofNat 5)) b)] [exactMul u u, exactMul b b] P M)

/-- The bracket next to a pole `−n`, for `a < 1/2` with `|a + n|, |b| < 2^(−17)`. -/
def cpsiPole? (im : Bool) (a b : AzBigExpFloat) (w : ℕ) : Option (Roundable × Roundable) :=
  if lt a halfF && isTiny17 (cpsiPoleU a) && isTiny17 b then
    if im then some (cpsiPoleIm (cpsiPoleU a) b) else (cpsiPoleC a (w + 64)).map fun G => cpsiPoleRe (cpsiPoleU a) b G w
  else none

theorem cpsiPole?_spec {im : Bool} {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) (hb0 : 0 < bv) {w : ℕ} (hw : 64 ≤ w) {q : Roundable × Roundable}
    (h : cpsiPole? im a b w = some q) : IsBracket q (partC im (Complex.digamma ⟨av, bv⟩)) := by
  have h64 : NeZero 64 := ⟨by norm_num⟩
  have hwz : NeZero w := ⟨by omega⟩
  unfold cpsiPole? at h
  by_cases hc : (lt a halfF && isTiny17 (cpsiPoleU a) && isTiny17 b) = true
  swap
  · rw [ite_eq_right hc] at h
    exact absurd h (by simp)
  rw [ite_eq_left hc] at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at hc
  obtain ⟨⟨hlt, htu⟩, htb⟩ := hc
  obtain ⟨k, hk, hkd⟩ := nearIntF_spec ha
  have hu : (cpsiPoleU a).toVal = some ((av - k : ℝ) : EReal) := by
    have := toVal_exactAdd_real ha (toVal_neg_of_coe hk)
    rwa [← sub_eq_add_neg] at this
  have hzu := isTiny17_spec hu htu
  have hzb := isTiny17_spec hb htb
  have hav : av < 1 / 2 := (lt_eq_true_iff ha toVal_halfF).mp hlt
  have hk0 : k ≤ 0 := by
    have h1 := (abs_lt.mp hzu).1
    have : (k : ℝ) < 1 := by linarith
    have : k < 1 := by exact_mod_cast this
    omega
  set n : ℕ := (-k).toNat with hn
  have hnk : (n : ℝ) = -(k : ℝ) := by
    have : ((n : ℕ) : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  set u : ℝ := av - k with hud
  have hz : (⟨av, bv⟩ : ℂ) = ⟨u - n, bv⟩ := by rw [hud, hnk]; congr 1; ring
  obtain ⟨-, -, -, -, hNpos⟩ := tiny_facts u hb0
  have hzb' : bv ≤ 1 / 16 := by
    have := (abs_lt.mp hzb).2
    linarith
  obtain ⟨hG, h1, h2⟩ := CGamma.digamma_pole n hb0 (by linarith : |u| ≤ 1 / 16) hzb'
  rw [hz]
  cases im
  · rw [ite_eq_right (by simp)] at h
    obtain ⟨G, hGe, rfl⟩ := Option.map_eq_some_iff.mp h
    have hone : (exactAdd one (-(nearIntF a))).toVal = some (((n : ℝ) + 1 : ℝ) : EReal) := by
      have := toVal_exactAdd_real toVal_one' (toVal_neg_of_coe hk)
      rw [this, hnk]
      congr 2
      ring
    have hGs : IsEncl G (DLMF.psiR ((n : ℝ) + 1)) :=
      digammaEncl_spec hone (fun _ => by positivity) (fun hf => absurd hf (by simp)) _ (by omega : 64 ≤ w + 64) hGe
    obtain ⟨gl, gh, hgl, hgh, kl, kh⟩ := hGs
    have hu' := toVal_abs_of_isFinite (isFinite_of_toVal_coe hu)
    have hb' := toVal_abs_of_isFinite (isFinite_of_toVal_coe hb)
    rw [fval_of_toVal_coe hu] at hu'
    rw [fval_of_toVal_coe hb] at hb'
    obtain ⟨sv, hs, hs1⟩ := addCeiling_ge hu' hb' 64
    obtain ⟨tv, ht, ht1⟩ := mulUp_spec (W := 64) (by norm_num) (toVal_ofAzNat_ofNat 8) hs (a := 8) (b := |u| + |bv|)
      (by norm_num) (by norm_num) (by positivity) hs1
    obtain ⟨g1, hg1, k1, -⟩ := subFloor_le hgl ht w
    obtain ⟨g2, hg2, k2⟩ := addCeiling_ge hgh ht w
    have hbabs : |bv| = bv := abs_of_pos hb0
    have hpos : 0 < |u| + bv := by positivity
    rw [hbabs] at ht1
    have hG' := abs_le.mp hG
    refine ⟨_, _, rounds_tinyEnd hu hb (toVal_neg_of_coe hu) hg1 hNpos, rounds_tinyEnd hu hb (toVal_neg_of_coe hu) hg2 hNpos, ?_, ?_⟩
    · simp only [partC, Bool.false_eq_true, ↓reduceIte]
      rw [neg_div]
      linarith
    · simp only [partC, Bool.false_eq_true, ↓reduceIte]
      rw [neg_div]
      linarith
  · rw [ite_eq_left rfl] at h
    obtain rfl := Option.some.inj h
    have hlo := toVal_shift_neg hb 1
    have hhi := toVal_exactMul_coe (toVal_ofAzNat_ofNat 5) hb
    refine ⟨_, _, rounds_tinyEnd hu hb hb hlo hNpos, rounds_tinyEnd hu hb hb hhi hNpos, ?_, ?_⟩
    · simp only [partC, ↓reduceIte]
      have : bv / 2 ^ 1 < bv := by rw [pow_one]; linarith
      linarith
    · simp only [partC, ↓reduceIte]
      push_cast
      linarith

/-! ### A large real part -/

/-- **The bracket of `Im ψ(a + ib)` for `a ≥ 4` and `5b² ≤ a`**: between `b/a + b/(8a²)` and `b/a + b/(2a²) + b/(5a³)`, as quotients
of exact sums.  The imaginary part is next to `b/a`, which can be a float, and the working precision of the other brackets would have
to exceed the exponent of `a`. -/
def cpsiLargeIm? (im : Bool) (a b : AzBigExpFloat) : Option (Roundable × Roundable) :=
  if im && le (ofAzNat (AzNat.ofNat 4)) a && le (exactMul (ofAzNat (AzNat.ofNat 5)) (exactMul b b)) a then
    some (fun P M => sumQuotPrecRound [exactMul (ofAzNat (AzNat.ofNat 8)) (exactMul a b), b]
        [exactMul (ofAzNat (AzNat.ofNat 8)) (exactMul a a)] P M,
      fun P M => sumQuotPrecRound [exactMul (ofAzNat (AzNat.ofNat 10)) (exactMul (exactMul a a) b),
        exactMul (ofAzNat (AzNat.ofNat 5)) (exactMul a b), exactMul (ofAzNat (AzNat.ofNat 2)) b]
        [exactMul (ofAzNat (AzNat.ofNat 10)) (exactMul (exactMul a a) a)] P M)
  else none

theorem cpsiLargeIm?_spec {im : Bool} {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) (hb0 : 0 < bv) {q : Roundable × Roundable} (h : cpsiLargeIm? im a b = some q) :
    IsBracket q (partC im (Complex.digamma ⟨av, bv⟩)) := by
  unfold cpsiLargeIm? at h
  by_cases hc : (im && le (ofAzNat (AzNat.ofNat 4)) a && le (exactMul (ofAzNat (AzNat.ofNat 5)) (exactMul b b)) a) = true
  swap
  · rw [ite_eq_right hc] at h
    exact absurd h (by simp)
  rw [ite_eq_left hc] at h
  obtain rfl := Option.some.inj h
  rw [Bool.and_eq_true, Bool.and_eq_true] at hc
  obtain ⟨⟨him, h4⟩, h5⟩ := hc
  subst him
  have hab := toVal_exactMul_coe ha hb
  have haa := toVal_exactMul_coe ha ha
  have hbb := toVal_exactMul_coe hb hb
  have ha4 : (4 : ℝ) ≤ av := by
    have := (le_eq_true_iff (toVal_ofAzNat_ofNat 4) ha).mp h4
    exact_mod_cast this
  have h5b : 5 * bv ^ 2 ≤ av := by
    have := (le_eq_true_iff (toVal_exactMul_coe (toVal_ofAzNat_ofNat 5) hbb) ha).mp h5
    push_cast at this
    rw [sq]
    exact this
  have ha0 : 0 < av := by linarith
  obtain ⟨k1, k2⟩ := CGamma.digamma_im_large ha4 hb0 h5b
  have r1 := rounds_sumQuot (ListV.cons (toVal_exactMul_coe (toVal_ofAzNat_ofNat 8) hab) (ListV.single hb))
    (ListV.single (toVal_exactMul_coe (toVal_ofAzNat_ofNat 8) haa)) (by push_cast; positivity)
  have r2 := rounds_sumQuot (ListV.cons (toVal_exactMul_coe (toVal_ofAzNat_ofNat 10) (toVal_exactMul_coe haa hb))
      (ListV.cons (toVal_exactMul_coe (toVal_ofAzNat_ofNat 5) hab) (ListV.single (toVal_exactMul_coe (toVal_ofAzNat_ofNat 2) hb))))
    (ListV.single (toVal_exactMul_coe (toVal_ofAzNat_ofNat 10) (toVal_exactMul_coe haa ha))) (by push_cast; positivity)
  refine ⟨_, _, r1, r2, ?_, ?_⟩
  · simp only [partC, ↓reduceIte]
    have e : ((8 : ℕ) * (av * bv) + bv) / ((8 : ℕ) * (av * av)) = bv / av + bv / (8 * av ^ 2) := by
      push_cast
      field_simp
    have : bv / (8 * av ^ 2) < bv / (4 * av ^ 2) := by
      apply div_lt_div_of_pos_left hb0 (by positivity)
      nlinarith [sq_pos_of_pos ha0]
    rw [e]
    linarith
  · simp only [partC, ↓reduceIte]
    have e : ((10 : ℕ) * (av * av * bv) + ((5 : ℕ) * (av * bv) + (2 : ℕ) * bv)) / ((10 : ℕ) * (av * av * av))
        = bv / av + bv / (2 * av ^ 2) + bv / (5 * av ^ 3) := by
      push_cast
      field_simp
      ring
    rw [e]
    exact k2

/-- **The bracket of a part of `ψ(a + ib)`**, `b > 0`, at the working precision `w`: a special one if it decides the rounding, else
that of the enclosure `cpsiBox`. -/
def cpsiApprox (im : Bool) (a b : AzBigExpFloat) (p : ℕ) (mode : RoundingMode) (w : ℕ) : Roundable × Roundable :=
  firstBracket p mode [fun _ => cpsiTiny? im a b w, fun _ => cpsiPole? im a b w, fun _ => cpsiLargeIm? im a b,
    fun _ => cpsiNear? im a b w,
    fun _ => (cpsiBox a b w).map fun q => listApprox [] (fun _ => CEncl.part im q) w]

theorem cpsiApprox_spec {im : Bool} {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) (hb0 : 0 < bv) {p : ℕ} {mode : RoundingMode} {w : ℕ} (hw : 64 ≤ w)
    (h : (roundingPossible (cpsiApprox im a b p mode w).1 (cpsiApprox im a b p mode w).2 p mode).isSome = true) :
    IsBracket (cpsiApprox im a b p mode w) (partC im (Complex.digamma ⟨av, bv⟩)) := by
  refine firstBracket_spec (fun f hf q hq => ?_) h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact cpsiTiny?_spec ha hb hb0 hw hq
  · exact cpsiPole?_spec ha hb hb0 hw hq
  · exact cpsiLargeIm?_spec ha hb hb0 hq
  · exact cpsiNear?_spec ha hb hb0 hw hq
  · obtain ⟨box, hbox, rfl⟩ := Option.map_eq_some_iff.mp hq
    have hC := cpsiBox_spec ha hb hbox
    refine isBracket_listApprox_nil (A := fun _ => CEncl.part im box) hw ?_
    cases im
    · exact hC.1
    · exact hC.2

end Azurite.AzBigExpFloat
