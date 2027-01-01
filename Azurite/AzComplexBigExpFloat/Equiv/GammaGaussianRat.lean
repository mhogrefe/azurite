/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.GammaGaussianRat
public import Azurite.AzComplexBigExpFloat.Equiv.Gamma
public import Azurite.AzBigExpFloat.Equiv.GammaRat
public import Azurite.AzGaussianRat.Equiv.Parts
public import Azurite.AzRat.Equiv.Order

@[expose] public section

/-!
# The complex gamma function of a Gaussian rational: specification

* `cgamBoxRat_spec`, `cgamBoxRat_conv`: the enclosure contains `Γ(n/d + ib)`, and for a fixed argument it is found from some working
  precision on with widths that tend to `0`.
* `gammaGaussianRatPart_eq_or`: a part of `Γ(w)` is the correctly rounded part of `CSpec.gamma` at the two parts of `w`, or `NaN` if
  the fuel runs out.
* `gammaGaussianRatPart_complete`: enough fuel gives the correctly rounded part, unless the exact part is a rounding boundary.
* `gammaGaussianRatPrecRoundFuel_eq_or`, `gammaGaussianRatPrecRoundFuel_complete`: the same for the two parts together.
-/

namespace Azurite.AzBigExpFloat

open Filter Topology

/-! ### Rational enclosures -/

/-- The enclosure of a rational number, with its width. -/
theorem ratEncl_aencl (q : AzRat) {V : ℕ} (hV : V ≠ 0) :
    AEncl (ratEncl q V) ((AzRat.toRat q : ℚ) : ℝ) (4 * |((AzRat.toRat q : ℚ) : ℝ)| * (1 / 2 : ℝ) ^ V) ∧
      (0 ≤ ((AzRat.toRat q : ℚ) : ℝ) → AEncl0 (ratEncl q V) ((AzRat.toRat q : ℚ) : ℝ) (4 * |((AzRat.toRat q : ℚ) : ℝ)| * (1 / 2 : ℝ) ^ V)) := by
  have : NeZero V := ⟨hV⟩
  obtain ⟨lo, hlo, l1, l2⟩ := roundVal_floor_abs V ((AzRat.toRat q : ℚ) : ℝ)
  obtain ⟨hi, hhi, h1, h2⟩ := roundVal_ceiling_abs V ((AzRat.toRat q : ℚ) : ℝ)
  obtain ⟨lo', hlo', -, l0⟩ := roundVal_floor_spec V ((AzRat.toRat q : ℚ) : ℝ)
  rw [hlo, Option.some.injEq, EReal.coe_eq_coe_iff] at hlo'
  subst hlo'
  have e1 : (ratEncl q V).1.toVal = some (lo : EReal) := by unfold ratEncl; dsimp only; rw [ofAzRatRound_eq_roundVal]; exact hlo
  have e2 : (ratEncl q V).2.toVal = some (hi : EReal) := by unfold ratEncl; dsimp only; rw [ofAzRatRound_eq_roundVal]; exact hhi
  exact ⟨⟨lo, hi, e1, e2, l1, h1, by linarith⟩, fun h0 => ⟨lo, hi, e1, e2, l0 h0, l1, h1, by linarith⟩⟩

theorem toRat_halfQ : AzRat.toRat halfQ = 1 / 2 := by
  rw [halfQ, AzRat.toRat_ofAzInts, AzInt.toInt_ofInt, AzInt.toInt_ofInt]
  norm_num

theorem ratCast_half : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num

theorem ratLe_iff (a b : AzRat) : a ≤ b ↔ AzRat.toRat a ≤ AzRat.toRat b := AzRat.orderIsoRat.le_iff_le.symm

theorem ratLt_iff (a b : AzRat) : a < b ↔ AzRat.toRat a < AzRat.toRat b := AzRat.orderIsoRat.lt_iff_lt.symm

theorem le_cgamRatPrec (a b : AzRat) (w : ℕ) : w + 64 ≤ cgamRatPrec a b w := by unfold cgamRatPrec cgamPrecOf; omega

/-! ### The reduction of the real part -/

/-- The quotient of the division is the floor of the real part. -/
theorem ediv_floor (n : AzInt) (d : AzNat) :
    0 ≤ ((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ) - (n.ediv d.toAzInt).toInt ∧
      ((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ) - (n.ediv d.toAzInt).toInt < 1 := by
  have e1 : AzRat.toRat (AzRat.ofAzInts n d.toAzInt) = (n.toInt : ℚ) / (d.toNat : ℚ) := by
    rw [AzRat.toRat_ofAzInts, toInt_toAzInt, Int.cast_natCast]
  have e2 : (n.ediv d.toAzInt).toInt = ⌊(n.toInt : ℚ) / (d.toNat : ℚ)⌋ := by
    rw [AzInt.toInt_ediv, toInt_toAzInt, Rat.floor_intCast_div_natCast]
  rw [e1, e2]
  have h1 := Int.floor_le ((n.toInt : ℚ) / (d.toNat : ℚ))
  have h2 := Int.lt_floor_add_one ((n.toInt : ℚ) / (d.toNat : ℚ))
  have h1' : ((⌊(n.toInt : ℚ) / (d.toNat : ℚ)⌋ : ℤ) : ℝ) ≤ (((n.toInt : ℚ) / (d.toNat : ℚ) : ℚ) : ℝ) := by exact_mod_cast h1
  have h2' : (((n.toInt : ℚ) / (d.toNat : ℚ) : ℚ) : ℝ) < ((⌊(n.toInt : ℚ) / (d.toNat : ℚ)⌋ : ℤ) : ℝ) + 1 := by exact_mod_cast h2
  constructor <;> linarith

/-- **The reduction**: with the fractional part `f` of `a`, `a = k + d` for `k = ⌊a⌋ + 1` if `f > 1/2` and `k = ⌊a⌋` else, with
`|d| ≤ 1/2`, the sign of `d`, the parity of `k`, and the exact `|d|`. -/
theorem ratReduce_facts (a f : AzRat) (t : AzInt) (hf : AzRat.toRat f = AzRat.toRat a - t.toInt)
    (h0 : 0 ≤ ((AzRat.toRat a : ℚ) : ℝ) - t.toInt) (h1 : ((AzRat.toRat a : ℚ) : ℝ) - t.toInt < 1) :
    ∃ (k : ℤ) (dd : ℝ), ((AzRat.toRat a : ℚ) : ℝ) = k + dd ∧ |dd| ≤ 1 / 2 ∧
      (if decide (halfQ < f) = true then dd ≤ 0 else 0 ≤ dd) ∧
      ((if decide (halfQ < f) = true then (t + 1).isOdd else t.isOdd) = true ↔ Odd k) ∧
      ((AzRat.toRat (if decide (halfQ < f) = true then 1 - f else f) : ℚ) : ℝ) = |dd| := by
  have hfr : ((AzRat.toRat f : ℚ) : ℝ) = ((AzRat.toRat a : ℚ) : ℝ) - t.toInt := by rw [hf]; push_cast; ring
  by_cases hup : halfQ < f
  · have hlt : (1 / 2 : ℝ) < ((AzRat.toRat f : ℚ) : ℝ) := by
      have := (ratLt_iff _ _).mp hup
      rw [toRat_halfQ] at this
      have h' := (Rat.cast_lt (K := ℝ)).mpr this
      rwa [ratCast_half] at h'
    refine ⟨t.toInt + 1, ((AzRat.toRat f : ℚ) : ℝ) - 1, by rw [hfr]; push_cast; ring, ?_, ?_, ?_, ?_⟩
    · rw [abs_le]; constructor <;> linarith
    · rw [decide_eq_true hup, ite_eq_left rfl]; linarith
    · rw [decide_eq_true hup, ite_eq_left rfl, AzInt.isOdd_iff, AzInt.toInt_add, AzInt.toInt_one]
    · rw [decide_eq_true hup, ite_eq_left rfl, AzRat.toRat_sub, AzRat.toRat_one, abs_of_nonpos (by linarith)]
      push_cast
      ring
  · have hle : ((AzRat.toRat f : ℚ) : ℝ) ≤ 1 / 2 := by
      have := not_lt.mp fun h => hup ((ratLt_iff _ _).mpr h)
      rw [toRat_halfQ] at this
      have h' := (Rat.cast_le (K := ℝ)).mpr this
      rwa [ratCast_half] at h'
    refine ⟨t.toInt, ((AzRat.toRat f : ℚ) : ℝ), by rw [hfr]; ring, ?_, ?_, ?_, ?_⟩
    · rw [abs_le]; constructor <;> linarith
    · rw [decide_eq_false hup, ite_eq_right (by simp)]; linarith
    · rw [decide_eq_false hup, ite_eq_right (by simp), AzInt.isOdd_iff]
    · rw [decide_eq_false hup, ite_eq_right (by simp), abs_of_nonneg (by linarith)]

/-! ### The enclosure -/

/-- **`cgamBoxRat` encloses `Γ(n/d + ib)`.** -/
theorem cgamBoxRat_spec {n : AzInt} {d : AzNat} {b : AzRat} {w : ℕ} {q : CEncl}
    (h : cgamBoxRat n d b w = some q) :
    IsC q (Complex.Gamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩) := by
  set a := AzRat.ofAzInts n d.toAzInt with ha
  have hV : 64 ≤ cgamRatPrec a b w := by have := le_cgamRatPrec a b w; omega
  have hV0 : cgamRatPrec a b w ≠ 0 := by omega
  have hB := (ratEncl_aencl b hV0).1.isEncl
  unfold cgamBoxRat at h
  dsimp only at h
  rw [← ha] at h
  by_cases hh : halfQ ≤ a
  · rw [ite_eq_left hh] at h
    exact cgamBoxE_spec_direct hV (ratEncl_aencl a hV0).1.isEncl hB h
  · rw [ite_eq_right hh] at h
    obtain ⟨f0, f1⟩ := ediv_floor n d
    rw [← ha] at f0 f1
    obtain ⟨k, dd, hav, -, hneg, hodd, hD⟩ := ratReduce_facts a (a - (n.ediv d.toAzInt).toAzRat) (n.ediv d.toAzInt)
      (by rw [AzRat.toRat_sub, AzRat.toRat_toAzRat_int]) f0 f1
    have hX : IsEncl (ratEncl (1 - a) (cgamRatPrec a b w)) (1 - ((AzRat.toRat a : ℚ) : ℝ)) := by
      have := (ratEncl_aencl (1 - a) hV0).1.isEncl
      rwa [AzRat.toRat_sub, AzRat.toRat_one, Rat.cast_sub, Rat.cast_one] at this
    have hA := (ratEncl_aencl (if decide (halfQ < a - (n.ediv d.toAzInt).toAzRat) = true then 1 - (a - (n.ediv d.toAzInt).toAzRat)
      else a - (n.ediv d.toAzInt).toAzRat) hV0).1.isEncl
    rw [hD] at hA
    have hA' := (ratEncl_aencl (halfQ - (if decide (halfQ < a - (n.ediv d.toAzInt).toAzRat) = true then
      1 - (a - (n.ediv d.toAzInt).toAzRat) else a - (n.ediv d.toAzInt).toAzRat)) hV0).1.isEncl
    rw [AzRat.toRat_sub, toRat_halfQ, Rat.cast_sub, hD] at hA'
    exact cgamBoxE_spec_refl hV hX hB hav hneg hodd hA (by simpa using hA') h

/-- **The enclosure of `Γ(n/d + ib)` converges.** -/
theorem cgamBoxRat_conv (n : AzInt) (d : AzNat) {b : AzRat} (hb0 : 0 < ((AzRat.toRat b : ℚ) : ℝ)) :
    ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop, cgamBoxRat n d b w = some (Q w) ∧
      CW (Q w) (Complex.Gamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩) (ε w) := by
  set a := AzRat.ofAzInts n d.toAzInt with ha
  have hV := le_cgamRatPrec a b
  have hV0 : ∀ w, cgamRatPrec a b w ≠ 0 := fun w => by have := hV w; omega
  have hVpb : PB fun w => (cgamRatPrec a b w : ℝ) := pb_cgamPrecOf _
  have gu := GS.half_pow hV
  have hBf : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w in atTop, AEncl (ratEncl b (cgamRatPrec a b w)) ((AzRat.toRat b : ℚ) : ℝ)
      (C * (1 / 2 : ℝ) ^ cgamRatPrec a b w) :=
    ⟨4 * |((AzRat.toRat b : ℚ) : ℝ)|, by positivity, Eventually.of_forall fun w => (ratEncl_aencl b (hV0 w)).1⟩
  by_cases hh : halfQ ≤ a
  · have hx : (1 / 2 : ℝ) ≤ ((AzRat.toRat a : ℚ) : ℝ) := by
      have := (ratLe_iff _ _).mp hh
      rw [toRat_halfQ] at this
      have h' := (Rat.cast_le (K := ℝ)).mpr this
      rwa [ratCast_half] at h'
    have F : CoreFam (cgamRatPrec a b) (fun w => ratEncl a (cgamRatPrec a b w)) (fun w => ratEncl b (cgamRatPrec a b w))
        ((AzRat.toRat a : ℚ) : ℝ) ((AzRat.toRat b : ℚ) : ℝ) :=
      { hV := hV, hVpb := hVpb, hx := by linarith, hb := hb0
        hX := ⟨4 * |((AzRat.toRat a : ℚ) : ℝ)|, by positivity, Eventually.of_forall fun w => (ratEncl_aencl a (hV0 w)).1⟩, hB := hBf }
    obtain ⟨Q, ε, tε, h⟩ := F.box_direct
    refine ⟨Q, ε, tε, ?_⟩
    filter_upwards [h] with w hw
    unfold cgamBoxRat
    dsimp only
    rw [← ha, ite_eq_left hh]
    exact hw _ _ _ _
  · have hx : ((AzRat.toRat a : ℚ) : ℝ) < 1 / 2 := by
      have := not_le.mp fun h => hh ((ratLe_iff _ _).mpr h)
      rw [toRat_halfQ] at this
      have h' := (Rat.cast_lt (K := ℝ)).mpr this
      rwa [ratCast_half] at h'
    obtain ⟨f0, f1⟩ := ediv_floor n d
    rw [← ha] at f0 f1
    obtain ⟨k, dd, hav, hdd, hneg, hodd, hD⟩ := ratReduce_facts a (a - (n.ediv d.toAzInt).toAzRat) (n.ediv d.toAzInt)
      (by rw [AzRat.toRat_sub, AzRat.toRat_toAzRat_int]) f0 f1
    have hX1 : ((AzRat.toRat (1 - a) : ℚ) : ℝ) = 1 - ((AzRat.toRat a : ℚ) : ℝ) := by
      rw [AzRat.toRat_sub, AzRat.toRat_one, Rat.cast_sub, Rat.cast_one]
    have F : CoreFam (cgamRatPrec a b) (fun w => ratEncl (1 - a) (cgamRatPrec a b w)) (fun w => ratEncl b (cgamRatPrec a b w))
        (1 - ((AzRat.toRat a : ℚ) : ℝ)) ((AzRat.toRat b : ℚ) : ℝ) :=
      { hV := hV, hVpb := hVpb, hx := by linarith, hb := hb0
        hX := ⟨4 * |1 - ((AzRat.toRat a : ℚ) : ℝ)|, by positivity, Eventually.of_forall fun w => by
          have := (ratEncl_aencl (1 - a) (hV0 w)).1
          rwa [hX1] at this⟩
        hB := hBf }
    have hA'v : ((AzRat.toRat (halfQ - (if decide (halfQ < a - (n.ediv d.toAzInt).toAzRat) = true then
        1 - (a - (n.ediv d.toAzInt).toAzRat) else a - (n.ediv d.toAzInt).toAzRat)) : ℚ) : ℝ) = 1 / 2 - |dd| := by
      rw [AzRat.toRat_sub, toRat_halfQ, Rat.cast_sub, hD]
      norm_num
    obtain ⟨Q, ε, tε, h⟩ := F.box_refl hav hdd hneg hodd
      (A := fun w => ratEncl (if decide (halfQ < a - (n.ediv d.toAzInt).toAzRat) = true then 1 - (a - (n.ediv d.toAzInt).toAzRat)
        else a - (n.ediv d.toAzInt).toAzRat) (cgamRatPrec a b w))
      (A' := fun w => ratEncl (halfQ - (if decide (halfQ < a - (n.ediv d.toAzInt).toAzRat) = true then
        1 - (a - (n.ediv d.toAzInt).toAzRat) else a - (n.ediv d.toAzInt).toAzRat)) (cgamRatPrec a b w))
      ⟨_, gu.const_mul _, Eventually.of_forall fun w => by
        have := (ratEncl_aencl (if decide (halfQ < a - (n.ediv d.toAzInt).toAzRat) = true then 1 - (a - (n.ediv d.toAzInt).toAzRat)
          else a - (n.ediv d.toAzInt).toAzRat) (hV0 w)).2
        rw [hD] at this
        exact this (abs_nonneg _)⟩
      ⟨_, gu.const_mul _, Eventually.of_forall fun w => by
        have := (ratEncl_aencl (halfQ - (if decide (halfQ < a - (n.ediv d.toAzInt).toAzRat) = true then
          1 - (a - (n.ediv d.toAzInt).toAzRat) else a - (n.ediv d.toAzInt).toAzRat)) (hV0 w)).2
        rw [hA'v] at this
        exact this (by linarith)⟩
    refine ⟨Q, ε, tε, ?_⟩
    filter_upwards [h] with w hw
    unfold cgamBoxRat
    dsimp only
    rw [← ha, ite_eq_right hh]
    exact hw

/-- The bracket of the loop is valid. -/
theorem cgamRatApprox_spec {im : Bool} {n : AzInt} {d : AzNat} {b : AzRat}
    {p : ℕ} {mode : RoundingMode} {w : ℕ} (hw : 64 ≤ w)
    (h : (roundingPossible (cgamRatApprox im n d b p mode w).1 (cgamRatApprox im n d b p mode w).2 p mode).isSome = true) :
    IsBracket (cgamRatApprox im n d b p mode w)
      (partC im (Complex.Gamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩)) := by
  refine firstBracket_spec (fun f hf q hq => ?_) h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  subst hf
  obtain ⟨box, hbox, rfl⟩ := Option.map_eq_some_iff.mp hq
  have hC := cgamBoxRat_spec hbox
  refine isBracket_listApprox_nil (A := fun _ => CEncl.part im box) hw ?_
  cases im
  · exact hC.1
  · exact hC.2

end Azurite.AzBigExpFloat

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-! ### The loop -/

theorem gamTayRat?_eq {recip im : Bool} {n : AzInt} {d : AzNat} {b : AzRat} {p : ℕ} [NeZero p] {mode : RoundingMode}
    {r : AzBigExpFloat × Ordering} (h : gamTayRat? recip im n d b p mode = some r) :
    r = roundVal p mode (some ((partC im (if recip then (Complex.Gamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩)⁻¹
      else Complex.Gamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩) : ℝ) : EReal)) := by
  unfold gamTayRat? at h
  dsimp only at h
  split_ifs at h
  set a := AzRat.ofAzInts n d.toAzInt
  set k := (a.round .Nearest).1
  have := gamTayOf_eq (x := ⟨((AzRat.toRat (a - k.toAzRat) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩)
    (fun V hV => ⟨(ratEncl_aencl _ (by omega)).1.isEncl, (ratEncl_aencl _ (by omega)).1.isEncl⟩) h
  have e2 : ((k.toInt : ℤ) : ℂ) + ⟨((AzRat.toRat (a - k.toAzRat) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩
      = ⟨((AzRat.toRat a : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩ := by
    apply Complex.ext <;> simp [AzRat.toRat_sub, AzRat.toRat_toAzRat_int]
  rwa [e2] at this

/-- **A part of `Γ(n/d + ib)`, `b > 0`, is correctly rounded, or `NaN` if the fuel runs out.** -/
theorem gammaRatUpperLoop_eq_or (im : Bool) (fuel : ℕ) (n : AzInt) (d : AzNat) (b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    gammaRatUpperLoop im fuel n d b p mode = roundVal p mode
        (some ((partC im (Complex.Gamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩) : ℝ) : EReal)) ∨
      gammaRatUpperLoop im fuel n d b p mode = (AzBigExpFloat.nan, Ordering.eq) :=
  zivLoop_sound p mode (w₀ := 64) (fun _ hw hs => cgamRatApprox_spec hw hs) fuel (p + zivGuardBits) (by unfold zivGuardBits; omega)

/-- **Enough fuel gives the correctly rounded part of `Γ(n/d + ib)`**, `b > 0`, unless the exact part is a rounding boundary. -/
theorem gammaRatUpperLoop_complete (im : Bool) (n : AzInt) (d : AzNat) {b : AzRat} (hb0 : 0 < ((AzRat.toRat b : ℚ) : ℝ)) (p : ℕ) [NeZero p]
    (mode : RoundingMode)
    (hvB : ((partC im (Complex.Gamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩) : ℝ) : EReal)
      ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel → gammaRatUpperLoop im fuel n d b p mode = roundVal p mode
      (some ((partC im (Complex.Gamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩) : ℝ) : EReal)) := by
  obtain ⟨Q, ε, tε, hQ⟩ := cgamBoxRat_conv n d hb0
  have hA : ∀ᶠ w in Filter.atTop, AEncl (CEncl.part im (Q w))
      (partC im (Complex.Gamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩)) (ε w) := by
    filter_upwards [hQ] with w hw
    cases im
    · exact hw.2.1
    · exact hw.2.2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hQ
  obtain ⟨f, hNf, hs⟩ := enclFam_isSome_exists tε hA p mode hvB (p + zivGuardBits) (by unfold zivGuardBits; omega) N
  have hsome : (roundingPossible (cgamRatApprox im n d b p mode ((p + zivGuardBits) * 2 ^ f)).1
      (cgamRatApprox im n d b p mode ((p + zivGuardBits) * 2 ^ f)).2 p mode).isSome = true := by
    unfold cgamRatApprox
    exact firstBracket_isSome (f := fun _ => (cgamBoxRat n d b ((p + zivGuardBits) * 2 ^ f)).map fun q =>
        listApprox [] (fun _ => CEncl.part im q) ((p + zivGuardBits) * 2 ^ f)) (by simp)
      (q := listApprox [] (fun w => CEncl.part im (Q w)) ((p + zivGuardBits) * 2 ^ f)) (by rw [(hN _ hNf).1]; rfl) hs
  exact ⟨f, fun fuel hfuel => zivLoop_complete p mode (w₀ := 64) (fun _ hw hs => cgamRatApprox_spec hw hs) f (p + zivGuardBits)
    (by unfold zivGuardBits; omega) hsome fuel hfuel⟩

/-- **The same with the path next to the integers in front.** -/
theorem gammaRatUpper_eq_or (im : Bool) (fuel : ℕ) (n : AzInt) (d : AzNat) (b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    gammaRatUpper im fuel n d b p mode = roundVal p mode
        (some ((partC im (Complex.Gamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩) : ℝ) : EReal)) ∨
      gammaRatUpper im fuel n d b p mode = (AzBigExpFloat.nan, Ordering.eq) := by
  unfold gammaRatUpper
  split
  · next r hr => exact Or.inl (by simpa only [Bool.false_eq_true, ↓reduceIte] using gamTayRat?_eq hr)
  · exact gammaRatUpperLoop_eq_or im fuel n d b p mode

/-- **Enough fuel gives the correctly rounded part**, unless the exact part is a rounding boundary. -/
theorem gammaRatUpper_complete (im : Bool) (n : AzInt) (d : AzNat) {b : AzRat} (hb0 : 0 < ((AzRat.toRat b : ℚ) : ℝ)) (p : ℕ) [NeZero p]
    (mode : RoundingMode)
    (hvB : ((partC im (Complex.Gamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩) : ℝ) : EReal)
      ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel → gammaRatUpper im fuel n d b p mode = roundVal p mode
      (some ((partC im (Complex.Gamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩) : ℝ) : EReal)) := by
  obtain ⟨F, hF⟩ := gammaRatUpperLoop_complete im n d hb0 p mode hvB
  refine ⟨F, fun fuel hf => ?_⟩
  unfold gammaRatUpper
  split
  · next r hr => simpa only [Bool.false_eq_true, ↓reduceIte] using gamTayRat?_eq hr
  · exact hF fuel hf

/-! ### The parts -/

/-- The two parts of a Gaussian rational, as the argument of the specification. -/
noncomputable def ratCVal (w : AzGaussianRat) : CVal :=
  (some ((((AzRat.toRat w.re : ℚ) : ℝ) : ℝ) : EReal), some ((((AzRat.toRat w.im : ℚ) : ℝ) : ℝ) : EReal))

theorem gamma_ratCVal_axis {w : AzGaussianRat} (h0 : w.im.num = 0) :
    CSpec.gamma (ratCVal w) = (Spec.gamma ((((AzRat.toRat w.re : ℚ) : ℝ) : ℝ) : EReal),
      (Spec.gamma ((((AzRat.toRat w.re : ℚ) : ℝ) : ℝ) : EReal)).map fun _ => 0) := by
  have hb : ((AzRat.toRat w.im : ℚ) : ℝ) = 0 := (AzRat.toRat_eq_zero_iff w.im).mpr h0
  unfold ratCVal
  rw [hb, EReal.coe_zero]
  exact CSpec.gamma_axis _

theorem gamma_ratCVal_off (im : Bool) {w : AzGaussianRat} (h0 : w.im.num ≠ 0) :
    partV im (CSpec.gamma (ratCVal w))
      = some ((partC im (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩) : ℝ) : EReal) := by
  have hb : ((AzRat.toRat w.im : ℚ) : ℝ) ≠ 0 := fun h => h0 ((AzRat.toRat_eq_zero_iff w.im).mp (by exact_mod_cast h))
  unfold ratCVal
  rw [CSpec.gamma_coe hb]
  cases im <;> rfl

/-- The imaginary part on the real axis involves no fuel. -/
theorem gammaGaussianRatPart_im_axis (fuel : ℕ) {w : AzGaussianRat} (h0 : w.im.num = 0) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    gammaGaussianRatPart true fuel w p mode = roundVal p mode (partV true (CSpec.gamma (ratCVal w))) := by
  unfold gammaGaussianRatPart
  rw [ite_eq_left h0, gamma_ratCVal_axis h0]
  simp only [↓reduceIte, partV]
  by_cases hz : w.re.num = 0
  · rw [ite_eq_left (Or.inl hz)]
    have : ((AzRat.toRat w.re : ℚ) : ℝ) = 0 := (AzRat.toRat_eq_zero_iff w.re).mpr hz
    rw [this, EReal.coe_zero, Spec.gamma_zero, Option.map_none, roundVal_none]
  · have hx0 : ((AzRat.toRat w.re : ℚ) : ℝ) ≠ 0 := fun h => hz ((AzRat.toRat_eq_zero_iff w.re).mp (by exact_mod_cast h))
    by_cases hp : w.re.den = 1 ∧ w.re.sign = false
    · rw [ite_eq_left (Or.inr hp)]
      obtain ⟨h1, h2⟩ := gammaRat_pole hz hp
      rw [Spec.gamma_coe_of_pole h1 h2, Option.map_none, roundVal_none]
    · rw [ite_eq_right (not_or.mpr ⟨hz, hp⟩), Spec.gamma_coe hx0 (gammaRat_not_pole hz hp), Option.map_some, roundVal_zero]

/-- The real part on the real axis is the real function. -/
theorem gammaGaussianRatPart_re_axis (fuel : ℕ) {w : AzGaussianRat} (h0 : w.im.num = 0) (p : ℕ) (mode : RoundingMode) :
    gammaGaussianRatPart false fuel w p mode = AzBigExpFloat.gammaRatPrecRoundFuel fuel w.re p mode := by
  unfold gammaGaussianRatPart
  rw [ite_eq_left h0]
  rfl

/-- A part off the real axis. -/
theorem gammaGaussianRatPart_off (im : Bool) (fuel : ℕ) {w : AzGaussianRat} (h0 : w.im.num ≠ 0) (p : ℕ) (mode : RoundingMode) :
    gammaGaussianRatPart im fuel w p mode = if w.im.sign = true then gammaRatUpper im fuel w.num.re w.den w.im p mode
      else if im = true then negRounded (gammaRatUpper true fuel w.num.re w.den (-w.im) p (-mode))
      else gammaRatUpper false fuel w.num.re w.den (-w.im) p mode := by
  unfold gammaGaussianRatPart
  rw [ite_eq_right h0]

/-- **A part of `Γ(w)` is the correctly rounded part of `CSpec.gamma`, or `NaN` if the fuel runs out.** -/
theorem gammaGaussianRatPart_eq_or (im : Bool) (fuel : ℕ) (w : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    gammaGaussianRatPart im fuel w p mode = roundVal p mode (partV im (CSpec.gamma (ratCVal w))) ∨
      gammaGaussianRatPart im fuel w p mode = (AzBigExpFloat.nan, Ordering.eq) := by
  by_cases h0 : w.im.num = 0
  · cases im
    · rw [gammaGaussianRatPart_re_axis fuel h0, gamma_ratCVal_axis h0]
      exact (AzBigExpFloat.gammaRatPrecRoundFuel_eq_or fuel w.re p mode).imp id And.left
    · exact Or.inl (gammaGaussianRatPart_im_axis fuel h0 p mode)
  · rw [gammaGaussianRatPart_off im fuel h0, gamma_ratCVal_off im h0]
    by_cases hs : w.im.sign = true
    · rw [ite_eq_left hs]
      exact gammaRatUpper_eq_or im fuel w.num.re w.den w.im p mode
    · rw [ite_eq_right hs]
      have hneg : AzRat.toRat (-w.im) = -AzRat.toRat w.im := AzRat.toRat_neg _
      have hconj : Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩
          = (starRingEnd ℂ) (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩) := by
        rw [← Complex.Gamma_conj, hneg, Rat.cast_neg]; rfl
      cases im
      · rw [ite_eq_right (by simp)]
        rcases gammaRatUpper_eq_or false fuel w.num.re w.den (-w.im) p mode with h | h
        · left
          rw [h]
          show roundVal p mode (some ((partC false (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩) : ℝ) : EReal)) = _
          rw [hconj]
          simp [partC]
        · exact Or.inr h
      · rw [ite_eq_left rfl]
        rcases gammaRatUpper_eq_or true fuel w.num.re w.den (-w.im) p (-mode) with h | h
        · left
          rw [h]
          show negRounded (roundVal p (-mode)
            (some ((partC true (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩) : ℝ) : EReal))) = _
          rw [hconj]
          have e : partC true ((starRingEnd ℂ) (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩))
              = -partC true (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩) := by simp [partC]
          rw [e]
          have hn := roundVal_neg p mode (-partC true (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩))
          rw [neg_neg] at hn
          rw [hn]
          rfl
        · right
          rw [h]
          rfl

/-- **Enough fuel gives the correctly rounded part of `Γ(w)`**, unless the exact part is a rounding boundary. -/
theorem gammaGaussianRatPart_complete (im : Bool) (w : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hB : ∀ v : ℝ, partV im (CSpec.gamma (ratCVal w)) = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel → gammaGaussianRatPart im fuel w p mode = roundVal p mode (partV im (CSpec.gamma (ratCVal w))) := by
  by_cases h0 : w.im.num = 0
  · cases im
    · obtain ⟨F, hF⟩ := AzBigExpFloat.gammaRatPrecRoundFuel_zivSpec.complete w.re p mode (by
        have := gamma_ratCVal_axis h0
        intro v hv
        exact hB v (by rw [this]; exact hv))
      exact ⟨F, fun fuel hfuel => by rw [gammaGaussianRatPart_re_axis fuel h0, hF fuel hfuel, gamma_ratCVal_axis h0]; rfl⟩
    · exact ⟨0, fun fuel _ => gammaGaussianRatPart_im_axis fuel h0 p mode⟩
  · have hv := gamma_ratCVal_off im h0
    have hB' := hB _ hv
    rw [hv]
    by_cases hs : w.im.sign = true
    · have hb0 : 0 < ((AzRat.toRat w.im : ℚ) : ℝ) := (toRat_sign_iff w.im h0).mp hs
      obtain ⟨F, hF⟩ := gammaRatUpper_complete im w.num.re w.den hb0 p mode hB'
      exact ⟨F, fun fuel hfuel => by rw [gammaGaussianRatPart_off im fuel h0, ite_eq_left hs]; exact hF fuel hfuel⟩
    · have hbn : ((AzRat.toRat w.im : ℚ) : ℝ) < 0 := toRat_neg_of_sign_false w.im h0 (by simpa using hs)
      have hneg : AzRat.toRat (-w.im) = -AzRat.toRat w.im := AzRat.toRat_neg _
      have hb0 : 0 < ((AzRat.toRat (-w.im) : ℚ) : ℝ) := by rw [hneg, Rat.cast_neg]; linarith
      have hconj : Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩
          = (starRingEnd ℂ) (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩) := by
        rw [← Complex.Gamma_conj, hneg, Rat.cast_neg]; rfl
      cases im
      · have e : partC false (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩)
            = partC false (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩) := by rw [hconj]; simp [partC]
        obtain ⟨F, hF⟩ := gammaRatUpper_complete false w.num.re w.den hb0 p mode (by
          show ((partC false (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩) : ℝ) : EReal) ∉ _
          rw [e]; exact hB')
        refine ⟨F, fun fuel hfuel => ?_⟩
        rw [gammaGaussianRatPart_off false fuel h0, ite_eq_right hs, ite_eq_right (by simp), hF fuel hfuel]
        show roundVal p mode (some ((partC false (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩) : ℝ) : EReal)) = _
        rw [e]
      · have e : partC true (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩)
            = -partC true (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩) := by rw [hconj]; simp [partC]
        obtain ⟨F, hF⟩ := gammaRatUpper_complete true w.num.re w.den hb0 p (-mode) (by
          show ((partC true (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩) : ℝ) : EReal) ∉ _
          intro h
          have := floatSet_neg_mem (p + 1) h
          rw [e, EReal.coe_neg, neg_neg] at this
          exact hB' this)
        refine ⟨F, fun fuel hfuel => ?_⟩
        rw [gammaGaussianRatPart_off true fuel h0, ite_eq_right hs, ite_eq_left rfl, hF fuel hfuel]
        show negRounded (roundVal p (-mode)
          (some ((partC true (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩) : ℝ) : EReal))) = _
        rw [e]
        have hn := roundVal_neg p mode (-partC true (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩))
        rw [neg_neg] at hn
        rw [hn]
        rfl

/-! ### The two parts -/

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem gammaGaussianRatPrecRoundFuel_eq (fuel : ℕ × ℕ) (w : AzGaussianRat) : gammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm
    = pair (gammaGaussianRatPart false fuel.1 w pRe mRe) (gammaGaussianRatPart true fuel.2 w pIm mIm) := by
  unfold gammaGaussianRatPrecRoundFuel
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]

/-- **`Γ(w)` with explicit fuel**: each part is the correctly rounded part of `CSpec.gamma`, or `NaN` if its fuel runs out. -/
theorem gammaGaussianRatPrecRoundFuel_eq_or (fuel : ℕ × ℕ) (w : AzGaussianRat) :
    (((gammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).1.re, (gammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).2.1)
        = roundVal pRe mRe (CSpec.gamma (ratCVal w)).1 ∨
      ((gammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).1.re, (gammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).2.1)
        = (AzBigExpFloat.nan, Ordering.eq)) ∧
    (((gammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).1.im, (gammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).2.2)
        = roundVal pIm mIm (CSpec.gamma (ratCVal w)).2 ∨
      ((gammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).1.im, (gammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).2.2)
        = (AzBigExpFloat.nan, Ordering.eq)) := by
  rw [gammaGaussianRatPrecRoundFuel_eq]
  exact ⟨gammaGaussianRatPart_eq_or false fuel.1 w pRe mRe, gammaGaussianRatPart_eq_or true fuel.2 w pIm mIm⟩

/-- **Enough fuel gives the correctly rounded `Γ(w)`**, unless a part of the exact value is a rounding boundary. -/
theorem gammaGaussianRatPrecRoundFuel_complete (w : AzGaussianRat)
    (h1 : ∀ v : ℝ, (CSpec.gamma (ratCVal w)).1 = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (pRe + 1))
    (h2 : ∀ v : ℝ, (CSpec.gamma (ratCVal w)).2 = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (pIm + 1)) :
    ∃ F : ℕ × ℕ, ∀ fuel : ℕ × ℕ, F.1 ≤ fuel.1 → F.2 ≤ fuel.2 →
      gammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm
        = pair (roundVal pRe mRe (CSpec.gamma (ratCVal w)).1) (roundVal pIm mIm (CSpec.gamma (ratCVal w)).2) := by
  obtain ⟨F1, hF1⟩ := gammaGaussianRatPart_complete false w pRe mRe h1
  obtain ⟨F2, hF2⟩ := gammaGaussianRatPart_complete true w pIm mIm h2
  refine ⟨(F1, F2), fun fuel f1 f2 => ?_⟩
  rw [gammaGaussianRatPrecRoundFuel_eq, hF1 fuel.1 f1, hF2 fuel.2 f2]
  rfl

end

end Azurite.AzComplexBigExpFloat

