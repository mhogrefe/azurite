/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.GammaConv
public import Azurite.Theory.Transcendental.LogGammaComplex

@[expose] public section

/-!
# The enclosure of the logarithm of the complex gamma function

`clgamBox a b w` encloses the two parts of the principal branch `CGamma.logGamma (a + ib)` of `ln Γ` for finite floats `a` and
`b > 0`, at the working precision `w` (`clgamBox_spec`); `none` if a test fails.  It is `clgamBoxE` at exact enclosures.  The pieces are
those of the enclosure of `Γ` (`GammaBracket.lean`), put together as logarithms:

* **Without the reflection**, `Re u > 0`: `ln Γ(u) = stirlingLog (u + δ) − ∑_{j<δ} Log (u + j)`.  Stirling's logarithm is the sum of
  the main term and of the series of `cgamCore`, before the exponential.  The sum of the logarithms is taken from the rising product
  `P`: its real part is `½ ln |P|²`, and its imaginary part is on the branch that a count `m` of quarter turns fixes
  (`clgamRising`): `P (−i)^m` is kept in the right half plane, so the sum of the arguments is `m π/2 + arctan (Im/Re)` of it
  (`CGamma.ArgTrack`).  A factor turns the product by less than a quarter turn, and the count goes up by one when the imaginary part
  of `P (−i)^m` has passed its real part.
* **The reflection formula**, `a < 1/2`, `a = k + d`: with `s = sin (π (|d| + ib))` in the closed first quadrant,
  `Re = ln π − ½ ln |s|² − Re ln Γ(1 − a + ib)` and `Im = πk − arg (sin (π (d + ib))) + Im ln Γ(1 − a + ib)`
  (`CGamma.logGamma_reflect_parts`), the argument being `arg s` or `π − arg s`.

The imaginary part keeps its relative accuracy for a tiny `b` to the right of `0`, where it is about `b ψ(a)`: every term of it is
then a multiple of `b` with a small relative error, and no `π` is added (`m = 0`, `k = 0`).

The real part at `1 + ib` and `2 + ib` for a tiny `b` is about `b²`, and this enclosure would need twice as many bits as `b` is small;
it has its own enclosure in `LnGammaNear.lean`.
-/

namespace Azurite.AzBigExpFloat

open Finset
open Complex (I)

/-! ### The count of quarter turns -/

/-- The enclosure of `z (−i)^m`. -/
def rotC (m : ℕ) (p : CEncl) : CEncl :=
  match m % 4 with
  | 0 => p
  | 1 => (p.2, negE p.1)
  | 2 => (negE p.1, negE p.2)
  | _ => (negE p.2, p.1)

theorem neg_I_pow_four : (-I : ℂ) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_sq, Complex.I_sq]; norm_num

theorem rotC_isC {p : CEncl} {z : ℂ} (h : IsC p z) (m : ℕ) : IsC (rotC m p) (z * (-I) ^ m) := by
  have e : (-I : ℂ) ^ m = (-I) ^ (m % 4) := by
    conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, neg_I_pow_four, one_pow, one_mul]
  have hlt : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [e]
  unfold rotC
  generalize m % 4 = r at hlt
  interval_cases r
  · simpa using h
  · refine ⟨?_, ?_⟩
    · simpa using h.2
    · have := isEncl_neg h.1
      simpa [negE] using this
  · have e2 : (-I : ℂ) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
    rw [e2]
    refine ⟨?_, ?_⟩
    · have := isEncl_neg h.1
      simpa [negE] using this
    · have := isEncl_neg h.2
      simpa [negE] using this
  · have e3 : (-I : ℂ) ^ 3 = I := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, neg_sq, Complex.I_sq]; ring
    rw [e3]
    refine ⟨?_, ?_⟩
    · have := isEncl_neg h.2
      simpa [negE] using this
    · simpa using h.1

/-- **The rising product `∏_{j<δ} (x + j + ib)` with the count of its quarter turns**: `none` if a sign is not decided. -/
def clgamRising (V : ℕ) (X B : Encl) : ℕ → Option (CEncl × ℕ)
  | 0 => some ((ptEncl one, ptEncl zero), 0)
  | j + 1 =>
    match clgamRising V X B j with
    | none => none
    | some (P, m) =>
      if lt (rotC m (cMul V P (Encl.add V X (Encl.nat j), B))).1.2 (rotC m (cMul V P (Encl.add V X (Encl.nat j), B))).2.1 then
        if lt zero (rotC m (cMul V P (Encl.add V X (Encl.nat j), B))).2.1 then
          some (cMul V P (Encl.add V X (Encl.nat j), B), m + 1)
        else none
      else if lt zero (rotC m (cMul V P (Encl.add V X (Encl.nat j), B))).1.1 then
        some (cMul V P (Encl.add V X (Encl.nat j), B), m)
      else none

/-- The product of `clgamRising` is that of `cgamRising`. -/
theorem clgamRising_fst {V : ℕ} {X B : Encl} : ∀ (δ : ℕ) {P : CEncl} {m : ℕ}, clgamRising V X B δ = some (P, m) →
    P = cgamRising V X B δ
  | 0, P, m, h => by
    rw [clgamRising] at h
    exact (congrArg Prod.fst (Option.some.inj h)).symm
  | δ + 1, P, m, h => by
    rw [clgamRising] at h
    split at h
    · exact absurd h (by simp)
    · next P' m' hP' =>
      have ih := clgamRising_fst δ hP'
      rw [cgamRising, ← ih]
      split_ifs at h
      · exact (congrArg Prod.fst (Option.some.inj h)).symm
      · exact (congrArg Prod.fst (Option.some.inj h)).symm

theorem clgamRising_spec {V : ℕ} (hV : 64 ≤ V) {X B : Encl} {x bv : ℝ} (hX : IsEncl X x) (hB : IsEncl B bv) (hx : 0 < x)
    (hb : 0 ≤ bv) : ∀ (δ : ℕ) {P : CEncl} {m : ℕ}, clgamRising V X B δ = some (P, m) →
      CGamma.ArgTrack m (∑ j ∈ range δ, Complex.arg ((⟨x, bv⟩ : ℂ) + j)) (∏ j ∈ range δ, ((⟨x, bv⟩ : ℂ) + j))
  | 0, P, m, h => by
    rw [clgamRising] at h
    obtain rfl := (congrArg Prod.snd (Option.some.inj h)).symm
    rw [sum_range_zero, prod_range_zero]
    exact CGamma.argTrack_one
  | δ + 1, P, m, h => by
    have : NeZero V := ⟨by omega⟩
    rw [clgamRising] at h
    split at h
    · exact absurd h (by simp)
    · next P' m' hP' =>
      have ih := clgamRising_spec hV hX hB hx hb δ hP'
      have hPe := clgamRising_fst δ hP'
      have hPC : IsC P' (∏ j ∈ range δ, ((⟨x, bv⟩ : ℂ) + j)) := hPe ▸ cgamRising_spec hV hX hB δ
      have hw : IsC (Encl.add V X (Encl.nat δ), B) ((⟨x, bv⟩ : ℂ) + δ) :=
        ⟨by simpa using hX.add (w := V) (isEncl0_nat δ).encloses, by simpa using hB⟩
      have hQ := rotC_isC (cMul_isC (by omega : V ≠ 0) hPC hw) m'
      have hw1 : 0 < ((⟨x, bv⟩ : ℂ) + δ).re := by
        simp only [Complex.add_re, Complex.natCast_re]; linarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)]
      have hw2 : 0 ≤ ((⟨x, bv⟩ : ℂ) + δ).im := by simpa using hb
      rw [sum_range_succ, prod_range_succ]
      split_ifs at h with c1 c2 c3
      · obtain rfl := (congrArg Prod.snd (Option.some.inj h)).symm
        refine ih.step_turn hw1 hw2 ?_
        have := pos_of_isEnclPos (isEnclPos_of_lt' hQ.2 c2)
        rw [pow_succ, ← mul_assoc]
        simpa using this
      · obtain rfl := (congrArg Prod.snd (Option.some.inj h)).symm
        exact ih.step_same hw1 hw2 (pos_of_isEnclPos (isEnclPos_of_lt' hQ.1 c3))

/-! ### Without the reflection -/

/-- **`(T, P, m)`**: `T` encloses Stirling's logarithm at `y = x + δ + ib`, `P` the rising product, with the count `m` of its quarter
turns. -/
def clgamCore (V w : ℕ) (X B : Encl) : Option (CEncl × CEncl × ℕ) :=
  if lt zero X.1 && lt zero (cgamY V X B (cgamShift V X.1 B.1 (lnGammaShiftExp w))).1.1
      && lt zero (cNorm V (cgamY V X B (cgamShift V X.1 B.1 (lnGammaShiftExp w)))).1 then
    match cgamMain V (cgamY V X B (cgamShift V X.1 B.1 (lnGammaShiftExp w))),
      clgamRising V X B (cgamShift V X.1 B.1 (lnGammaShiftExp w)) with
    | some S, some (P, m) =>
      some (cAdd V S (cgamMu V w (cgamTermCount w X B) (cgamY V X B (cgamShift V X.1 B.1 (lnGammaShiftExp w)))), P, m)
    | _, _ => none
  else none

theorem clgamCore_spec {V w : ℕ} (hV : 64 ≤ V) {X B : Encl} {x bv : ℝ} (hX : IsEncl X x) (hB : IsEncl B bv) (hb0 : 0 < bv)
    {T P : CEncl} {m : ℕ} (h : clgamCore V w X B = some (T, P, m)) :
    0 < x ∧ ∃ δ : ℕ, IsC T (CGamma.stirlingLog ((⟨x, bv⟩ : ℂ) + δ)) ∧ IsC P (∏ j ∈ range δ, ((⟨x, bv⟩ : ℂ) + j)) ∧
      CGamma.ArgTrack m (∑ j ∈ range δ, Complex.arg ((⟨x, bv⟩ : ℂ) + j)) (∏ j ∈ range δ, ((⟨x, bv⟩ : ℂ) + j)) := by
  have : NeZero V := ⟨by omega⟩
  have hV0 : V ≠ 0 := by omega
  unfold clgamCore at h
  split_ifs at h with hc
  rw [Bool.and_eq_true, Bool.and_eq_true] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  set δ := cgamShift V X.1 B.1 (lnGammaShiftExp w) with hδ
  set y : CEncl := cgamY V X B δ with hyd
  set yv : ℂ := (⟨x, bv⟩ : ℂ) + δ with hyv
  have hx : 0 < x := pos_of_isEnclPos (isEnclPos_of_lt' hX h1)
  have hy : IsC y yv := ⟨by simpa [hyv, hyd, cgamY] using hX.add (w := V) (isEncl0_nat δ).encloses, by simpa [hyv, hyd, cgamY] using hB⟩
  have hyre := isEnclPos_of_lt' hy.1 h2
  have hμ := cgamMu_spec (w := w) (M := cgamTermCount w X B) hV (by unfold cgamTermCount; omega) hy hyre h3 (by simp [hyv, hb0.le])
  split at h
  · next S P' m' hS hR =>
    obtain ⟨-, hS'⟩ := cgamMain_spec hV hy hS
    have hT := Option.some.inj h
    obtain ⟨rfl, hPm⟩ := Prod.mk.inj hT
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPm
    refine ⟨hx, δ, cAdd_isC hV0 hS' hμ, ?_, clgamRising_spec hV hX hB hx hb0.le δ hR⟩
    rw [clgamRising_fst δ hR]
    exact cgamRising_spec hV hX hB δ
  · exact absurd h (by simp)

/-- `m π/2`. -/
def quarterTurns (V m : ℕ) : Encl := Encl.half (Encl.mul V (Encl.nat m) (Encl.pi V))

theorem quarterTurns_spec {V : ℕ} (hV : 64 ≤ V) {m : ℕ} (hm : 0 < m) : IsEncl (quarterTurns V m) (m * (Real.pi / 2)) := by
  have : NeZero V := ⟨by omega⟩
  have := half_isEncl ((isEnclPos_nat hm).mul (w := V) (by omega) (enclosesPos_pi hV)).encloses0.encloses
  rwa [show (m : ℝ) * Real.pi / 2 = m * (Real.pi / 2) by ring] at this

/-- The argument on the branch of the count `m`, from the enclosure `Q` of `P (−i)^m`. -/
def turnsArg (V m : ℕ) (Q : CEncl) : Encl :=
  if m = 0 then monoEncl atanPrecRound (Encl.divPos V Q.2 Q.1) V
  else Encl.add V (quarterTurns V m) (monoEncl atanPrecRound (Encl.divPos V Q.2 Q.1) V)

theorem turnsArg_spec {V : ℕ} (hV : 64 ≤ V) {m : ℕ} {Q : CEncl} {q : ℂ} (hQ : IsC Q q) (h : lt zero Q.1.1 = true) :
    IsEncl (turnsArg V m Q) (m * (Real.pi / 2) + Real.arctan (q.im / q.re)) := by
  have : NeZero V := ⟨by omega⟩
  have hat := monoEncl_spec roundsOn_atan (Real.arctan_strictMono.monotone.monotoneOn _)
    (hQ.2.divPos (W := V) (isEnclPos_of_lt' hQ.1 h)) (endsIn_univ _ _) (by omega : V ≠ 0)
  unfold turnsArg
  by_cases hm : m = 0
  · rw [ite_eq_left hm, hm]
    simpa using hat
  · rw [ite_eq_right hm]
    exact (quarterTurns_spec hV (Nat.pos_of_ne_zero hm)).add hat

/-- **The enclosure of `logGamma (x + ib)` without the reflection**, for enclosures of `x > 0` and of `b > 0`. -/
def clgamDirect (V w : ℕ) (X B : Encl) : Option CEncl :=
  match clgamCore V w X B with
  | some (T, P, m) =>
    if lt zero (cNorm V P).1 && lt zero (rotC m P).1.1 then
      some (Encl.sub V T.1 (Encl.half (lnOfEncl (cNorm V P) V)), Encl.sub V T.2 (turnsArg V m (rotC m P)))
    else none
  | none => none

theorem clgamDirect_spec {V w : ℕ} (hV : 64 ≤ V) {X B : Encl} {x bv : ℝ} (hX : IsEncl X x) (hB : IsEncl B bv) (hb0 : 0 < bv)
    {q : CEncl} (h : clgamDirect V w X B = some q) : IsC q (CGamma.logGamma ⟨x, bv⟩) := by
  have : NeZero V := ⟨by omega⟩
  have hV0 : V ≠ 0 := by omega
  unfold clgamDirect at h
  split at h
  · next T P m hc =>
    split_ifs at h with ht
    rw [Bool.and_eq_true] at ht
    obtain rfl := Option.some.inj h
    obtain ⟨hx, δ, hT, hP, htr⟩ := clgamCore_spec hV hX hB hb0 hc
    obtain ⟨e1, e2⟩ := CGamma.logGamma_direct (u := ⟨x, bv⟩) hx δ htr
    constructor
    · rw [e1]
      exact hT.1.sub (half_isEncl (lnOfEncl_pos (isEnclPos_of_lt' (cNorm_isEncl hV0 hP) ht.1) hV))
    · rw [e2]
      exact hT.2.sub (turnsArg_spec hV (rotC_isC hP m) ht.2)
  · exact absurd h (by simp)

/-! ### The reflection formula -/

/-- The argument of `R + iI` in the closed first quadrant, by the arctangent of the smaller quotient. -/
def argQ1 (V : ℕ) (R I' : Encl) : Option Encl :=
  if le I'.2 R.2 then
    if lt zero R.1 then some (monoEncl atanPrecRound (Encl.divPos V I' R) V) else none
  else if lt zero I'.1 then
    some (Encl.sub V (Encl.half (Encl.pi V)) (monoEncl atanPrecRound (Encl.divPos V R I') V))
  else none

theorem argQ1_spec {V : ℕ} (hV : 64 ≤ V) {R I' : Encl} {r i : ℝ} (hR : IsEncl R r) (hI : IsEncl I' i) (hr : 0 ≤ r)
    {θ : Encl} (h : argQ1 V R I' = some θ) : IsEncl θ (Complex.arg ⟨r, i⟩) := by
  have : NeZero V := ⟨by omega⟩
  unfold argQ1 at h
  split_ifs at h with c1 c2 c3
  · obtain rfl := Option.some.inj h
    have hRp := isEnclPos_of_lt' hR c2
    rw [CGamma.arg_eq_arctan (z := ⟨r, i⟩) (pos_of_isEnclPos hRp)]
    exact monoEncl_spec roundsOn_atan (Real.arctan_strictMono.monotone.monotoneOn _) (hI.divPos (W := V) hRp) (endsIn_univ _ _)
      (by omega : V ≠ 0)
  · obtain rfl := Option.some.inj h
    have hIp := isEnclPos_of_lt' hI c3
    rw [CGamma.arg_mk_of_im_pos hr (pos_of_isEnclPos hIp)]
    exact (half_isEncl (enclosesPos_pi hV).encloses0.encloses).sub
      (monoEncl_spec roundsOn_atan (Real.arctan_strictMono.monotone.monotoneOn _) (hR.divPos (W := V) hIp) (endsIn_univ _ _)
        (by omega : V ≠ 0))

/-- `π k` for an integer `k`. -/
def piInt (V : ℕ) (k : AzInt) : Encl := enclMulAny V (ptEncl (ofAzInt k)) (Encl.pi V)

theorem piInt_spec {V : ℕ} (hV : 64 ≤ V) (k : AzInt) : IsEncl (piInt V k) (Real.pi * k.toInt) := by
  have := enclMulAny_spec (ptEncl_spec (toVal_ofAzInt k)) (enclosesPos_pi hV).encloses0.encloses (by omega : V ≠ 0)
  rwa [mul_comm] at this

/-- **The enclosure of `logGamma (a + ib)`** from enclosures: `B` of `b > 0`; without the reflection (`refl = false`) `X` of `a > 0`;
with it, `X` of `1 − a`, the integer `k` and the sign of `d = a − k` (`neg`: `d ≤ 0`), `A` of `|d| ≤ 1/2` and `A'` of `1/2 − |d|`. -/
def clgamBoxE (V w : ℕ) (refl : Bool) (X B : Encl) (neg : Bool) (k : AzInt) (A A' : Encl) : Option CEncl :=
  if lt zero B.1 then
    if refl then
      match clgamDirect V w X B, cgamSinPi V false false A A' B with
      | some L, some s =>
        if lt zero (cNorm V s).1 then
          match argQ1 V s.1 s.2 with
          | some θ =>
            some (Encl.sub V (Encl.sub V (lnOfEncl (Encl.pi V) V) (Encl.half (lnOfEncl (cNorm V s) V))) L.1,
              Encl.add V (Encl.sub V (piInt V k) (if neg then Encl.sub V (Encl.pi V) θ else θ)) L.2)
          | none => none
        else none
      | _, _ => none
    else clgamDirect V w X B
  else none

/-- `clgamBoxE` without the reflection encloses `logGamma`. -/
theorem clgamBoxE_spec_direct {V w : ℕ} (hV : 64 ≤ V) {X B : Encl} {neg : Bool} {k : AzInt} {A A' : Encl} {av bv : ℝ}
    (hX : IsEncl X av) (hB : IsEncl B bv) {q : CEncl} (h : clgamBoxE V w false X B neg k A A' = some q) :
    IsC q (CGamma.logGamma ⟨av, bv⟩) := by
  unfold clgamBoxE at h
  by_cases hb : lt zero B.1 = true
  swap
  · rw [ite_eq_right hb] at h
    exact absurd h (by simp)
  rw [ite_eq_left hb, ite_eq_right (by simp)] at h
  exact clgamDirect_spec hV hX hB (pos_of_isEnclPos (isEnclPos_of_lt' hB hb)) h

/-- `clgamBoxE` with the reflection encloses `logGamma`. -/
theorem clgamBoxE_spec_refl {V w : ℕ} (hV : 64 ≤ V) {X B : Encl} {neg : Bool} {k : AzInt} {A A' : Encl} {av bv d : ℝ}
    (hX : IsEncl X (1 - av)) (hB : IsEncl B bv) (hav : av = k.toInt + d) (hd : |d| ≤ 1 / 2) (hneg : if neg then d ≤ 0 else 0 ≤ d)
    (hA : IsEncl A |d|) (hA' : IsEncl A' (1 / 2 - |d|)) {q : CEncl} (h : clgamBoxE V w true X B neg k A A' = some q) :
    IsC q (CGamma.logGamma ⟨av, bv⟩) := by
  have : NeZero V := ⟨by omega⟩
  have hV0 : V ≠ 0 := by omega
  unfold clgamBoxE at h
  by_cases hb : lt zero B.1 = true
  swap
  · rw [ite_eq_right hb] at h
    exact absurd h (by simp)
  rw [ite_eq_left hb, ite_eq_left rfl] at h
  have hBp := isEnclPos_of_lt' hB hb
  have hb0 : 0 < bv := pos_of_isEnclPos hBp
  split at h
  · next L s hL hs =>
    by_cases hpos : lt zero (cNorm V s).1 = true
    swap
    · rw [ite_eq_right hpos] at h
      exact absurd h (by simp)
    rw [ite_eq_left hpos] at h
    split at h
    · next θ hθ =>
      obtain rfl := Option.some.inj h
      have hLC := clgamDirect_spec hV hX hB hb0 hL
      have hS := cgamSinPi_spec (k := 0) (d := |d|) (av := |d|) hV (by simp) (by simp) (by simp)
        (by simpa using hA) (by simpa using hA') hBp hs
      have hmk : (⟨|d|, bv⟩ : ℂ) = ((|d| : ℝ) : ℂ) + bv * I := by apply Complex.ext <;> simp
      rw [hmk, CGamma.sin_pi_eq_parts] at hS
      obtain ⟨e1, e2⟩ := CGamma.logGamma_reflect_parts (a := av) (k := k.toInt) hb0 (by exact_mod_cast hav) hd hneg
      have hdl := abs_le.mp hd
      have hr : 0 ≤ (CGamma.sinPiParts |d| bv).re :=
        mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos, abs_nonneg d]))
          (Real.cosh_pos _).le
      have hθ' : IsEncl θ (Complex.arg (CGamma.sinPiParts |d| bv)) := argQ1_spec hV hS.1 hS.2 hr hθ
      constructor
      · rw [e1]
        exact ((lnOfEncl_pos (enclosesPos_pi hV) hV).sub
          (half_isEncl (lnOfEncl_pos (isEnclPos_of_lt' (cNorm_isEncl hV0 hS) hpos) hV))).sub hLC.1
      · rw [e2]
        refine ((piInt_spec hV k).sub ?_).add hLC.2
        cases neg
        · simpa using hθ'
        · simpa using (enclosesPos_pi hV).encloses0.encloses.sub (w := V) hθ'
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-! ### Floats -/

/-- **The enclosure of `logGamma (a + ib)`** for finite floats `a` and `b > 0` at the working precision `w`; `none` if a test fails. -/
def clgamBox (a b : AzBigExpFloat) (w : ℕ) : Option CEncl :=
  if le halfF a then
    clgamBoxE (cgamPrec a b w) w false (ptEncl a) (ptEncl b) false 0 (ptEncl zero) (ptEncl zero)
  else
    clgamBoxE (cgamPrec a b w) w true (sumEncl [one, -a] (cgamPrec a b w)) (ptEncl b) (sumIsNeg [a, -(ofAzInt (cgamNearInt a))])
      (cgamNearInt a) (sumEncl (cgamAbsD a) (cgamPrec a b w)) (sumEncl (halfF :: negL (cgamAbsD a)) (cgamPrec a b w))

/-- **`clgamBox` encloses the principal branch of `ln Γ(a + ib)`.** -/
theorem clgamBox_spec {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal)) (hb : b.toVal = some (bv : EReal))
    {w : ℕ} {q : CEncl} (h : clgamBox a b w = some q) : IsC q (CGamma.logGamma ⟨av, bv⟩) := by
  have hV : 64 ≤ cgamPrec a b w := by have := le_cgamPrec a b w; omega
  have hV0 : cgamPrec a b w ≠ 0 := by omega
  unfold clgamBox at h
  by_cases hhalf : le halfF a = true
  · rw [ite_eq_left hhalf] at h
    exact clgamBoxE_spec_direct hV (ptEncl_spec ha) (ptEncl_spec hb) h
  · rw [ite_eq_right hhalf] at h
    obtain ⟨hD, hneg⟩ := cgamAbsD_spec ha
    have hX : ListV [one, -a] (1 - av) := (ListV.cons toVal_one' (ListV.single (toVal_neg_of_coe ha))).congr (by ring)
    have hA' : ListV (halfF :: negL (cgamAbsD a)) (1 / 2 - |av - (cgamNearInt a).toInt|) :=
      (ListV.cons toVal_halfF hD.neg).congr (by ring)
    exact clgamBoxE_spec_refl hV (hX.isEncl hV0) (ptEncl_spec hb) (k := cgamNearInt a)
      (d := av - (cgamNearInt a).toInt) (by ring) (cgamNearInt_spec ha) hneg (hD.isEncl hV0) (hA'.isEncl hV0) h

end Azurite.AzBigExpFloat
