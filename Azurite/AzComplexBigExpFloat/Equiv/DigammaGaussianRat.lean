/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.DigammaGaussianRat
public import Azurite.AzComplexBigExpFloat.Equiv.Digamma
public import Azurite.AzComplexBigExpFloat.Equiv.LnGammaGaussianRat
public import Azurite.AzBigExpFloat.Equiv.DigammaRat
public import Azurite.AzBigExpFloat.Equiv.PolygammaRatCertificate
public import Azurite.AzBigExpFloat.Equiv.BetaFloatRat

@[expose] public section

/-!
# The complex digamma function of a Gaussian rational: correctness

* `cpsiBoxRat_spec`, `cpsiBoxRat_conv`: the enclosure at rational parts is sound, and it converges.
* `digammaGaussianRatPart_eq_or`: a part of the result is the correctly rounded part of `CSpec.digamma` at the values of the parts of
  `w` (`ratCVal`), or `NaN` if the fuel of its loop runs out.
* `digammaGaussianRatPart_complete`: enough fuel gives the correctly rounded part, unless it is a rounding boundary.
* `digammaGaussianRatPrecRoundFuel_eq_or`, `digammaGaussianRatPrecRoundFuel_complete`: the function.
-/

namespace Azurite.AzBigExpFloat

open Finset Filter Topology

/-! ### The enclosure -/

/-- **`cpsiBoxRat` encloses `ψ(n/d + ib)`.** -/
theorem cpsiBoxRat_spec {n : AzInt} {d : AzNat} {b : AzRat} {w : ℕ} {q : CEncl}
    (h : cpsiBoxRat n d b w = some q) :
    IsC q (Complex.digamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩) := by
  set a := AzRat.ofAzInts n d.toAzInt with ha
  have hV : 64 ≤ cgamRatPrec a b w := by have := le_cgamRatPrec a b w; omega
  have hV0 : cgamRatPrec a b w ≠ 0 := by omega
  have hB := (ratEncl_aencl b hV0).1.isEncl
  unfold cpsiBoxRat at h
  dsimp only at h
  rw [← ha] at h
  by_cases hh : halfQ ≤ a
  · rw [ite_eq_left hh] at h
    exact cpsiBoxE_spec_direct hV (ratEncl_aencl a hV0).1.isEncl hB h
  · rw [ite_eq_right hh] at h
    obtain ⟨f0, f1⟩ := ediv_floor n d
    rw [← ha] at f0 f1
    obtain ⟨dd, hav, -, hneg, hD⟩ := ratReduce_int a (a - (n.ediv d.toAzInt).toAzRat) (n.ediv d.toAzInt)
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
    exact cpsiBoxE_spec_refl hV hX hB hav hneg hA (by simpa using hA') h

/-- **The enclosure of `ψ(n/d + ib)` converges.** -/
theorem cpsiBoxRat_conv (n : AzInt) (d : AzNat) {b : AzRat} (hb0 : 0 < ((AzRat.toRat b : ℚ) : ℝ)) :
    ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop, cpsiBoxRat n d b w = some (Q w) ∧
      CW (Q w) (Complex.digamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩) (ε w) := by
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
    obtain ⟨Q, ε, tε, h⟩ := F.psiDirect
    refine ⟨Q, ε, tε, ?_⟩
    filter_upwards [h, F.lt_zero_B] with w hw hB
    unfold cpsiBoxRat
    dsimp only
    rw [← ha, ite_eq_left hh]
    unfold cpsiBoxE
    rw [ite_eq_left hB, ite_eq_right (by simp)]
    exact hw
  · have hx : ((AzRat.toRat a : ℚ) : ℝ) < 1 / 2 := by
      have := not_le.mp fun h => hh ((ratLe_iff _ _).mpr h)
      rw [toRat_halfQ] at this
      have h' := (Rat.cast_lt (K := ℝ)).mpr this
      rwa [ratCast_half] at h'
    obtain ⟨f0, f1⟩ := ediv_floor n d
    rw [← ha] at f0 f1
    obtain ⟨dd, hav, hdd, hneg, hD⟩ := ratReduce_int a (a - (n.ediv d.toAzInt).toAzRat) (n.ediv d.toAzInt)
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
    obtain ⟨Q, ε, tε, h⟩ := F.psiBox_refl hav hneg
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
    unfold cpsiBoxRat
    dsimp only
    rw [← ha, ite_eq_right hh]
    exact hw

/-! ### Next to the real axis -/

/-- A number at distances at least `D` from an integer `t` below it and from `t + 1` is at distance at least `D` from every integer. -/
theorem nearInt_le {x D : ℝ} {t : ℤ} (h1 : D ≤ x - t) (h2 : D ≤ 1 - (x - t)) (m : ℤ) : D ≤ |x - m| := by
  rcases lt_trichotomy t m with h | h | h
  · have h' : (t : ℝ) + 1 ≤ m := by exact_mod_cast h
    have := neg_le_abs (x - m)
    linarith
  · subst h
    have := le_abs_self (x - t)
    linarith
  · have h' : (m : ℝ) + 1 ≤ t := by exact_mod_cast h
    have := le_abs_self (x - m)
    linarith

/-- `D` is a lower bound of the distances to the poles, and `n/d` is no integer unless it is positive. -/
theorem cpsiNearRatD_spec (n : AzInt) (d : AzNat) (hpos : 0 < ((AzRat.toRat (cpsiNearRatD n d) : ℚ) : ℝ)) :
    (∀ k : ℕ, ((AzRat.toRat (cpsiNearRatD n d) : ℚ) : ℝ) ≤ |(k : ℝ) + ((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ)|) ∧
      (((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ) ≤ 0 →
        ∀ m : ℤ, ((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ) ≠ m) := by
  set a := AzRat.ofAzInts n d.toAzInt with ha
  set av : ℝ := ((AzRat.toRat a : ℚ) : ℝ) with hav
  unfold cpsiNearRatD at hpos ⊢
  dsimp only at hpos ⊢
  rw [← ha] at hpos ⊢
  by_cases hh : halfQ ≤ a
  · rw [ite_eq_left hh] at hpos ⊢
    have h2 : (1 / 2 : ℝ) ≤ av := by
      have := (ratLe_iff _ _).mp hh
      rw [toRat_halfQ] at this
      have : ((1 / 2 : ℚ) : ℝ) ≤ av := by rw [hav]; exact_mod_cast this
      rwa [ratCast_half] at this
    refine ⟨fun k => ?_, fun h0 => by linarith⟩
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [abs_of_nonneg (by linarith)]
    linarith
  · rw [ite_eq_right hh] at hpos ⊢
    obtain ⟨f0, f1⟩ := ediv_floor n d
    rw [← ha, ← hav] at f0 f1
    set t := (n.ediv d.toAzInt).toInt with ht
    have hf : ((AzRat.toRat (a - (n.ediv d.toAzInt).toAzRat) : ℚ) : ℝ) = av - t := by
      rw [AzRat.toRat_sub, AzRat.toRat_toAzRat_int]
      push_cast
      rfl
    have key : ((AzRat.toRat (if halfQ < a - (n.ediv d.toAzInt).toAzRat then 1 - (a - (n.ediv d.toAzInt).toAzRat)
          else a - (n.ediv d.toAzInt).toAzRat) : ℚ) : ℝ) ≤ av - t ∧
        ((AzRat.toRat (if halfQ < a - (n.ediv d.toAzInt).toAzRat then 1 - (a - (n.ediv d.toAzInt).toAzRat)
          else a - (n.ediv d.toAzInt).toAzRat) : ℚ) : ℝ) ≤ 1 - (av - t) := by
      by_cases hc : halfQ < a - (n.ediv d.toAzInt).toAzRat
      · rw [ite_eq_left hc]
        have h3 : (1 / 2 : ℝ) < av - t := by
          have := (ratLt_iff _ _).mp hc
          rw [toRat_halfQ] at this
          have : ((1 / 2 : ℚ) : ℝ) < ((AzRat.toRat (a - (n.ediv d.toAzInt).toAzRat) : ℚ) : ℝ) := by exact_mod_cast this
          rwa [ratCast_half, hf] at this
        have e : ((AzRat.toRat (1 - (a - (n.ediv d.toAzInt).toAzRat)) : ℚ) : ℝ) = 1 - (av - t) := by
          rw [AzRat.toRat_sub, AzRat.toRat_one]
          push_cast
          rw [hf]
        rw [e]
        exact ⟨by linarith, le_rfl⟩
      · rw [ite_eq_right hc]
        have h3 : av - t ≤ 1 / 2 := by
          by_contra hcon
          refine hc ((ratLt_iff _ _).mpr ?_)
          rw [toRat_halfQ]
          have : ((1 / 2 : ℚ) : ℝ) < ((AzRat.toRat (a - (n.ediv d.toAzInt).toAzRat) : ℚ) : ℝ) := by
            rw [ratCast_half, hf]
            exact lt_of_not_ge hcon
          exact_mod_cast this
        rw [hf]
        exact ⟨le_rfl, by linarith⟩
    refine ⟨fun k => ?_, fun _ m hm => ?_⟩
    · have := nearInt_le key.1 key.2 (-(k : ℤ))
      rwa [show av - ((-(k : ℤ) : ℤ) : ℝ) = (k : ℝ) + av by push_cast; ring] at this
    · have := nearInt_le key.1 key.2 m
      have e : av - (m : ℝ) = 0 := by rw [hm]; ring
      rw [e, abs_zero] at this
      linarith

/-- **The enclosure next to the real axis holds the part of `ψ(a + ib)`.** -/
theorem cpsiNearRatE_spec {im : Bool} {a b D : AzRat} (hb0 : 0 < ((AzRat.toRat b : ℚ) : ℝ)) (hD0 : 0 < ((AzRat.toRat D : ℚ) : ℝ))
    (hDa : ∀ k : ℕ, ((AzRat.toRat D : ℚ) : ℝ) ≤ |(k : ℝ) + ((AzRat.toRat a : ℚ) : ℝ)|)
    (hni : ((AzRat.toRat a : ℚ) : ℝ) ≤ 0 → ∀ m : ℤ, ((AzRat.toRat a : ℚ) : ℝ) ≠ m) {W : ℕ} (hW : 64 ≤ W)
    (hpos : lt zero (lnGammaRatEncl D W).1 = true) {E : Encl} (h : cpsiNearRatE im a b D W = some E) :
    IsEncl E (partC im (Complex.digamma ⟨((AzRat.toRat a : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩)) := by
  have : NeZero W := ⟨by omega⟩
  have hW0 : W ≠ 0 := by omega
  set av : ℝ := ((AzRat.toRat a : ℚ) : ℝ) with hav
  set bv : ℝ := ((AzRat.toRat b : ℚ) : ℝ) with hbv
  set Dv : ℝ := ((AzRat.toRat D : ℚ) : ℝ) with hDv
  obtain ⟨k1, k2, k3⟩ := CGamma.digamma_near_axis hb0 hD0 hDa
  have hposa : decide (0 < a) = true → 0 < av := fun hc => by
    have := (ratLt_iff _ _).mp (of_decide_eq_true hc)
    rw [AzRat.toRat_zero] at this
    rw [hav]
    exact_mod_cast this
  have hnega : decide (0 < a) = false → av < 0 ∧ ∀ m : ℤ, av ≠ m := fun hc => by
    have hle : av ≤ 0 := by
      by_contra hcon
      have h0 : (0 : AzRat) < a := (ratLt_iff _ _).mpr (by
        rw [AzRat.toRat_zero]
        have : (0 : ℝ) < ((AzRat.toRat a : ℚ) : ℝ) := lt_of_not_ge hcon
        exact_mod_cast this)
      rw [decide_eq_true h0] at hc
      exact Bool.noConfusion hc
    exact ⟨lt_of_le_of_ne hle (by simpa using hni hle 0), hni hle⟩
  have hB : IsEncl (lnGammaRatEncl b W) bv := lnGammaRatEncl_isEncl b W
  have hDE : IsEnclPos (lnGammaRatEncl D W) Dv := isEnclPos_of_lt' (lnGammaRatEncl_isEncl D W) hpos
  have hT : IsEncl (Encl.divPos W (lnGammaRatEncl b W) (lnGammaRatEncl D W)) (bv / Dv) := hB.divPos hDE
  unfold cpsiNearRatE at h
  split at h
  · exact absurd h (by simp)
  · next P hP =>
    have hPs : IsEncl P (polygammaR 1 av) := polygammaRatEncl_spec le_rfl a hposa hnega hW hP
    by_cases him : im = true
    · subst him
      rw [ite_eq_left rfl] at h
      obtain rfl := Option.some.inj h
      have hbP := enclMulAny_spec hB hPs hW0
      have hF : IsEncl (Encl.sub W (ptEncl one) (enclMulAny W (Encl.divPos W (lnGammaRatEncl b W) (lnGammaRatEncl D W))
          (Encl.divPos W (lnGammaRatEncl b W) (lnGammaRatEncl D W)))) (1 - bv / Dv * (bv / Dv)) :=
        (ptEncl_spec toVal_one').sub (enclMulAny_spec hT hT hW0)
      refine isEncl_hull (enclMulAny_spec hbP hF hW0) hbP ?_ k2
      simp only [partC, ↓reduceIte]
      rw [show bv / Dv * (bv / Dv) = bv ^ 2 / Dv ^ 2 by ring]
      exact k1
    · have him' : im = false := by simpa using him
      subst him'
      rw [ite_eq_right (by simp)] at h
      split at h
      · exact absurd h (by simp)
      · next G hG =>
        obtain rfl := Option.some.inj h
        have hGs : IsEncl G (DLMF.psiR av) := digammaRatEncl_spec a hposa hnega (gammaRatExp a) hW hG
        have hR := enclMulAny_spec (enclMulAny_spec hB hT hW0) hPs hW0
        have e : bv * (bv / Dv) * polygammaR 1 av = bv ^ 2 * polygammaR 1 av / Dv := by ring
        rw [e] at hR
        have k3' := abs_le.mp k3
        refine isEncl_hull (hGs.sub hR) (hGs.add hR) ?_ ?_
        · simp only [partC, Bool.false_eq_true, ↓reduceIte]
          linarith only [k3'.1]
        · simp only [partC, Bool.false_eq_true, ↓reduceIte]
          linarith only [k3'.2]

theorem cpsiNearRat?_spec {im : Bool} {n : AzInt} {d : AzNat} {b : AzRat} (hb0 : 0 < ((AzRat.toRat b : ℚ) : ℝ)) {w : ℕ}
    (hw : 64 ≤ w) {q : Roundable × Roundable} (h : cpsiNearRat? im n d b w = some q) :
    IsBracket q (partC im (Complex.digamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩)) := by
  unfold cpsiNearRat? at h
  dsimp only at h
  split_ifs at h with hc
  rw [Bool.and_eq_true, Bool.and_eq_true] at hc
  obtain ⟨E, hE, rfl⟩ := Option.map_eq_some_iff.mp h
  have hD0 : 0 < ((AzRat.toRat (cpsiNearRatD n d) : ℚ) : ℝ) := by
    have := (ratLt_iff _ _).mp (of_decide_eq_true hc.1.1)
    rw [AzRat.toRat_zero] at this
    exact_mod_cast this
  obtain ⟨hDa, hni⟩ := cpsiNearRatD_spec n d hD0
  exact isBracket_listApprox_nil (A := fun _ => E) hw (cpsiNearRatE_spec hb0 hD0 hDa hni (by omega) hc.2 hE)

/-! ### Next to the pole at `0` -/

theorem toRat_tinyQ : AzRat.toRat tinyQ = 1 / 131072 := by
  rw [tinyQ, AzRat.toRat_ofAzInts, AzInt.toInt_ofInt, AzInt.toInt_ofInt]
  norm_num

theorem cpsiTinyRat?_spec {im : Bool} {a b : AzRat} (hb0 : 0 < ((AzRat.toRat b : ℚ) : ℝ)) {w : ℕ} (hw : 64 ≤ w)
    {q : Roundable × Roundable} (h : cpsiTinyRat? im a b w = some q) :
    IsBracket q (partC im (Complex.digamma ⟨((AzRat.toRat a : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩)) := by
  set av : ℝ := ((AzRat.toRat a : ℚ) : ℝ) with hav
  set bv : ℝ := ((AzRat.toRat b : ℚ) : ℝ) with hbv
  unfold cpsiTinyRat? at h
  dsimp only at h
  by_cases hc : a.abs < tinyQ ∧ b < tinyQ
  swap
  · rw [ite_eq_right hc] at h
    exact absurd h (by simp)
  rw [ite_eq_left hc] at h
  have ha1 : |av| < 1 / 131072 := by
    have := (ratLt_iff _ _).mp hc.1
    rw [AzRat.toRat_abs, toRat_tinyQ] at this
    have : ((|AzRat.toRat a| : ℚ) : ℝ) < ((1 / 131072 : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at this
    exact this
  have hb1 : bv < 1 / 131072 := by
    have := (ratLt_iff _ _).mp hc.2
    rw [toRat_tinyQ] at this
    have : ((AzRat.toRat b : ℚ) : ℝ) < ((1 / 131072 : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at this
    exact this
  obtain ⟨hG, h1, h2⟩ := CGamma.digamma_tiny hb0 (by linarith : |av| ≤ 1 / 16) (by linarith : bv ≤ 1 / 16)
  have hpos : 0 < |av| + bv := by positivity
  cases im
  · rw [ite_eq_right (by simp)] at h
    obtain ⟨lo, hi, hlo, hhi, g1, g2⟩ := eulerGammaBracket_spec hw
    split at h
    · next l u hl hu =>
      obtain rfl := Option.some.inj h
      have el := toRat_of_toAzRat? hl hlo
      have eu := toRat_of_toAzRat? hu hhi
      have hG' := abs_le.mp hG
      refine ⟨_, _, fun p _ mode => ofAzRatRound_eq_roundVal _ p mode, fun p _ mode => ofAzRatRound_eq_roundVal _ p mode, ?_, ?_⟩
      · simp only [partC, Bool.false_eq_true, ↓reduceIte, AzRat.toRat_sub, AzRat.toRat_add, AzRat.toRat_div, AzRat.toRat_neg,
          AzRat.toRat_mul, AzRat.toRat_abs, AzRat.toRat_natCast]
        push_cast
        rw [eu, ← hav, ← hbv, neg_div]
        linarith only [hG'.1, g2, hpos]
      · simp only [partC, Bool.false_eq_true, ↓reduceIte, AzRat.toRat_sub, AzRat.toRat_add, AzRat.toRat_div, AzRat.toRat_neg,
          AzRat.toRat_mul, AzRat.toRat_abs, AzRat.toRat_natCast]
        push_cast
        rw [el, ← hav, ← hbv, neg_div]
        linarith only [hG'.2, g1, hpos]
    · exact absurd h (by simp)
  · rw [ite_eq_left rfl] at h
    obtain rfl := Option.some.inj h
    refine ⟨_, _, fun p _ mode => ofAzRatRound_eq_roundVal _ p mode, fun p _ mode => ofAzRatRound_eq_roundVal _ p mode, ?_, ?_⟩
    · simp only [partC, ↓reduceIte, AzRat.toRat_add, AzRat.toRat_div, AzRat.toRat_mul, toRat_halfQ]
      push_cast
      rw [← hav, ← hbv]
      linarith only [h1, hb0]
    · simp only [partC, ↓reduceIte, AzRat.toRat_add, AzRat.toRat_div, AzRat.toRat_mul]
      push_cast
      rw [← hav, ← hbv]
      linarith only [h2]

/-! ### Next to a pole `−n`, and a large real part -/

theorem cpsiPoleRat?_spec {im : Bool} {n : AzInt} {d : AzNat} {b : AzRat} (hb0 : 0 < ((AzRat.toRat b : ℚ) : ℝ)) {w : ℕ}
    (hw : 64 ≤ w) {q : Roundable × Roundable} (h : cpsiPoleRat? im n d b w = some q) :
    IsBracket q (partC im (Complex.digamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩)) := by
  set a := AzRat.ofAzInts n d.toAzInt with ha
  set av : ℝ := ((AzRat.toRat a : ℚ) : ℝ) with hav
  set bv : ℝ := ((AzRat.toRat b : ℚ) : ℝ) with hbv
  unfold cpsiPoleRat? at h
  dsimp only at h
  rw [← ha] at h
  set k : AzInt := if halfQ < a - (n.ediv d.toAzInt).toAzRat then n.ediv d.toAzInt + 1 else n.ediv d.toAzInt with hk
  set u : AzRat := a - k.toAzRat with hu
  by_cases hc : a < halfQ ∧ u.abs < tinyQ ∧ b < tinyQ
  swap
  · rw [ite_eq_right hc] at h
    exact absurd h (by simp)
  rw [ite_eq_left hc] at h
  obtain ⟨hc1, hc2, hc3⟩ := hc
  have huv : ((AzRat.toRat u : ℚ) : ℝ) = av - (k.toInt : ℝ) := by
    rw [hu, AzRat.toRat_sub, AzRat.toRat_toAzRat_int]
    push_cast
    rfl
  set uv : ℝ := ((AzRat.toRat u : ℚ) : ℝ) with huvd
  have hav2 : av < 1 / 2 := by
    have := (ratLt_iff _ _).mp hc1
    rw [toRat_halfQ] at this
    have : ((AzRat.toRat a : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast this
    rwa [ratCast_half] at this
  have hu1 : |uv| < 1 / 131072 := by
    have := (ratLt_iff _ _).mp hc2
    rw [AzRat.toRat_abs, toRat_tinyQ] at this
    have : ((|AzRat.toRat u| : ℚ) : ℝ) < ((1 / 131072 : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at this
    exact this
  have hb1 : bv < 1 / 131072 := by
    have := (ratLt_iff _ _).mp hc3
    rw [toRat_tinyQ] at this
    have : ((AzRat.toRat b : ℚ) : ℝ) < ((1 / 131072 : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at this
    exact this
  have hk0 : k.toInt ≤ 0 := by
    have h1 := (abs_lt.mp hu1).1
    have : (k.toInt : ℝ) < 1 := by linarith
    have : k.toInt < 1 := by exact_mod_cast this
    omega
  set m : ℕ := (-k.toInt).toNat with hm
  have hmk : (m : ℝ) = -(k.toInt : ℝ) := by
    have : ((m : ℕ) : ℤ) = -k.toInt := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hz : (⟨av, bv⟩ : ℂ) = ⟨uv - m, bv⟩ := by rw [huv, hmk]; congr 1; ring
  obtain ⟨hG, h1, h2⟩ := CGamma.digamma_pole m hb0 (by linarith : |uv| ≤ 1 / 16) (by linarith : bv ≤ 1 / 16)
  have hpos : 0 < |uv| + bv := by positivity
  rw [hz]
  cases im
  · rw [ite_eq_right (by simp)] at h
    split at h
    · next G hGe =>
      have hone : ((AzRat.toRat (1 - k.toAzRat) : ℚ) : ℝ) = (m : ℝ) + 1 := by
        rw [AzRat.toRat_sub, AzRat.toRat_one, AzRat.toRat_toAzRat_int]
        push_cast
        rw [hmk]
        ring
      have hGs := digammaRatEncl_spec (1 - k.toAzRat) (pos := true) (fun _ => by rw [hone]; positivity)
        (fun hf => absurd hf (by simp)) (gammaRatExp (1 - k.toAzRat)) (by omega : 64 ≤ w + 64) hGe
      rw [hone] at hGs
      obtain ⟨gl, gh, hgl, hgh, kl, kh⟩ := hGs
      split at h
      · next l u' hl hu' =>
        obtain rfl := Option.some.inj h
        have el := toRat_of_toAzRat? hl hgl
        have eu := toRat_of_toAzRat? hu' hgh
        have hG' := abs_le.mp hG
        refine ⟨_, _, fun p _ mode => ofAzRatRound_eq_roundVal _ p mode, fun p _ mode => ofAzRatRound_eq_roundVal _ p mode, ?_, ?_⟩
        · simp only [partC, Bool.false_eq_true, ↓reduceIte, AzRat.toRat_sub, AzRat.toRat_add, AzRat.toRat_div, AzRat.toRat_neg,
            AzRat.toRat_mul, AzRat.toRat_abs, AzRat.toRat_natCast]
          push_cast
          rw [el, ← huvd, ← hbv, neg_div]
          linarith only [hG'.1, kl, hpos]
        · simp only [partC, Bool.false_eq_true, ↓reduceIte, AzRat.toRat_add, AzRat.toRat_div, AzRat.toRat_neg,
            AzRat.toRat_mul, AzRat.toRat_abs, AzRat.toRat_natCast]
          push_cast
          rw [eu, ← huvd, ← hbv, neg_div]
          linarith only [hG'.2, kh, hpos]
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · rw [ite_eq_left rfl] at h
    obtain rfl := Option.some.inj h
    refine ⟨_, _, fun p _ mode => ofAzRatRound_eq_roundVal _ p mode, fun p _ mode => ofAzRatRound_eq_roundVal _ p mode, ?_, ?_⟩
    · simp only [partC, ↓reduceIte, AzRat.toRat_add, AzRat.toRat_div, AzRat.toRat_mul, toRat_halfQ]
      push_cast
      rw [← huvd, ← hbv]
      linarith only [h1, hb0]
    · simp only [partC, ↓reduceIte, AzRat.toRat_add, AzRat.toRat_div, AzRat.toRat_mul, AzRat.toRat_natCast]
      push_cast
      rw [← huvd, ← hbv]
      linarith only [h2]

theorem cpsiLargeImRat?_spec {im : Bool} {a b : AzRat} (hb0 : 0 < ((AzRat.toRat b : ℚ) : ℝ)) {q : Roundable × Roundable}
    (h : cpsiLargeImRat? im a b = some q) :
    IsBracket q (partC im (Complex.digamma ⟨((AzRat.toRat a : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩)) := by
  set av : ℝ := ((AzRat.toRat a : ℚ) : ℝ) with hav
  set bv : ℝ := ((AzRat.toRat b : ℚ) : ℝ) with hbv
  unfold cpsiLargeImRat? at h
  by_cases hc : im = true ∧ ((4 : ℕ) : AzRat) ≤ a ∧ ((5 : ℕ) : AzRat) * (b * b) ≤ a
  swap
  · rw [ite_eq_right hc] at h
    exact absurd h (by simp)
  rw [ite_eq_left hc] at h
  obtain rfl := Option.some.inj h
  obtain ⟨him, h4, h5⟩ := hc
  subst him
  have ha4 : (4 : ℝ) ≤ av := by
    have := (ratLe_iff _ _).mp h4
    rw [AzRat.toRat_natCast] at this
    have : (((4 : ℕ) : ℚ) : ℝ) ≤ ((AzRat.toRat a : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at this
    exact this
  have h5b : 5 * bv ^ 2 ≤ av := by
    have := (ratLe_iff _ _).mp h5
    rw [AzRat.toRat_mul, AzRat.toRat_mul, AzRat.toRat_natCast] at this
    have : ((((5 : ℕ) : ℚ) * (AzRat.toRat b * AzRat.toRat b) : ℚ) : ℝ) ≤ ((AzRat.toRat a : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at this
    rw [sq]
    exact this
  have ha0 : 0 < av := by linarith
  obtain ⟨k1, k2⟩ := CGamma.digamma_im_large ha4 hb0 h5b
  refine ⟨_, _, fun p _ mode => ofAzRatRound_eq_roundVal _ p mode, fun p _ mode => ofAzRatRound_eq_roundVal _ p mode, ?_, ?_⟩
  · simp only [partC, ↓reduceIte, AzRat.toRat_add, AzRat.toRat_div, AzRat.toRat_mul, AzRat.toRat_natCast]
    push_cast
    rw [← hav, ← hbv]
    have : bv / (8 * (av * av)) < bv / (4 * av ^ 2) := by
      apply div_lt_div_of_pos_left hb0 (by positivity)
      nlinarith [sq_pos_of_pos ha0]
    linarith only [k1, this]
  · simp only [partC, ↓reduceIte, AzRat.toRat_add, AzRat.toRat_div, AzRat.toRat_mul, AzRat.toRat_natCast]
    push_cast
    rw [← hav, ← hbv]
    have e : bv / av + bv / (2 * (av * av)) + bv / (5 * (av * av * av)) = bv / av + bv / (2 * av ^ 2) + bv / (5 * av ^ 3) := by
      ring
    rw [e]
    exact k2

/-- The bracket of the loop is valid. -/
theorem cpsiRatApprox_spec {im : Bool} {n : AzInt} {d : AzNat} {b : AzRat} (hb0 : 0 < ((AzRat.toRat b : ℚ) : ℝ))
    {p : ℕ} {mode : RoundingMode} {w : ℕ} (hw : 64 ≤ w)
    (h : (roundingPossible (cpsiRatApprox im n d b p mode w).1 (cpsiRatApprox im n d b p mode w).2 p mode).isSome = true) :
    IsBracket (cpsiRatApprox im n d b p mode w)
      (partC im (Complex.digamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩)) := by
  refine firstBracket_spec (fun f hf q hq => ?_) h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact cpsiTinyRat?_spec hb0 hw hq
  · exact cpsiPoleRat?_spec hb0 hw hq
  · exact cpsiLargeImRat?_spec hb0 hq
  · exact cpsiNearRat?_spec hb0 hw hq
  obtain ⟨box, hbox, rfl⟩ := Option.map_eq_some_iff.mp hq
  have hC := cpsiBoxRat_spec hbox
  refine isBracket_listApprox_nil (A := fun _ => CEncl.part im box) hw ?_
  cases im
  · exact hC.1
  · exact hC.2

end Azurite.AzBigExpFloat

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-! ### The loop -/

/-- **A part of `ψ(n/d + ib)`, `b > 0`, is correctly rounded, or `NaN` if the fuel runs out.** -/
theorem digammaRatUpper_eq_or (im : Bool) (fuel : ℕ) (n : AzInt) (d : AzNat) {b : AzRat} (hb0 : 0 < ((AzRat.toRat b : ℚ) : ℝ)) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    digammaRatUpper im fuel n d b p mode = roundVal p mode
        (some ((partC im (Complex.digamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩) : ℝ) : EReal)) ∨
      digammaRatUpper im fuel n d b p mode = (AzBigExpFloat.nan, Ordering.eq) :=
  zivLoop_sound p mode (w₀ := 64) (fun _ hw hs => cpsiRatApprox_spec hb0 hw hs) fuel (p + zivGuardBits) (by unfold zivGuardBits; omega)

/-- **Enough fuel gives the correctly rounded part of `ψ(n/d + ib)`**, `b > 0`, unless the exact part is a rounding boundary. -/
theorem digammaRatUpper_complete (im : Bool) (n : AzInt) (d : AzNat) {b : AzRat} (hb0 : 0 < ((AzRat.toRat b : ℚ) : ℝ)) (p : ℕ) [NeZero p]
    (mode : RoundingMode)
    (hvB : ((partC im (Complex.digamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩) : ℝ) : EReal)
      ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel → digammaRatUpper im fuel n d b p mode = roundVal p mode
      (some ((partC im (Complex.digamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩) : ℝ) : EReal)) := by
  obtain ⟨Q, ε, tε, hQ⟩ := cpsiBoxRat_conv n d hb0
  have hA : ∀ᶠ w in Filter.atTop, AEncl (CEncl.part im (Q w))
      (partC im (Complex.digamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩)) (ε w) := by
    filter_upwards [hQ] with w hw
    cases im
    · exact hw.2.1
    · exact hw.2.2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hQ
  obtain ⟨f, hNf, hs⟩ := enclFam_isSome_exists tε hA p mode hvB (p + zivGuardBits) (by unfold zivGuardBits; omega) N
  have hsome : (roundingPossible (cpsiRatApprox im n d b p mode ((p + zivGuardBits) * 2 ^ f)).1
      (cpsiRatApprox im n d b p mode ((p + zivGuardBits) * 2 ^ f)).2 p mode).isSome = true := by
    unfold cpsiRatApprox
    exact firstBracket_isSome (f := fun _ => (cpsiBoxRat n d b ((p + zivGuardBits) * 2 ^ f)).map fun q =>
        listApprox [] (fun _ => CEncl.part im q) ((p + zivGuardBits) * 2 ^ f)) (by simp)
      (q := listApprox [] (fun w => CEncl.part im (Q w)) ((p + zivGuardBits) * 2 ^ f)) (by rw [(hN _ hNf).1]; rfl) hs
  exact ⟨f, fun fuel hfuel => zivLoop_complete p mode (w₀ := 64) (fun _ hw hs => cpsiRatApprox_spec hb0 hw hs) f (p + zivGuardBits)
    (by unfold zivGuardBits; omega) hsome fuel hfuel⟩

/-! ### The parts -/

theorem digamma_ratCVal_axis {w : AzGaussianRat} (h0 : w.im.num = 0) :
    CSpec.digamma (ratCVal w) = CSpec.digammaAxis ((((AzRat.toRat w.re : ℚ) : ℝ) : ℝ) : EReal) := by
  have hb : ((AzRat.toRat w.im : ℚ) : ℝ) = 0 := (AzRat.toRat_eq_zero_iff w.im).mpr h0
  unfold ratCVal
  rw [hb, EReal.coe_zero]
  exact CSpec.digamma_axis _

theorem digamma_ratCVal_off (im : Bool) {w : AzGaussianRat} (h0 : w.im.num ≠ 0) :
    partV im (CSpec.digamma (ratCVal w))
      = some ((partC im (Complex.digamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩) : ℝ) : EReal) := by
  have hb : ((AzRat.toRat w.im : ℚ) : ℝ) ≠ 0 := fun h => h0 ((AzRat.toRat_eq_zero_iff w.im).mp (by exact_mod_cast h))
  unfold ratCVal
  rw [CSpec.digamma_coe hb]
  cases im <;> rfl

/-- At a pole on the real axis `ψ` has no value. -/
theorem digammaAxis_ratPole {q : AzRat} (h : q.num = 0 ∨ (q.den = 1 ∧ q.sign = false)) :
    CSpec.digammaAxis ((((AzRat.toRat q : ℚ) : ℝ) : ℝ) : EReal) = (none, none) := by
  unfold CSpec.digammaAxis
  by_cases h0 : q.num = 0
  · have hz : ((AzRat.toRat q : ℚ) : ℝ) = 0 := (AzRat.toRat_eq_zero_iff q).mpr h0
    rw [hz, EReal.coe_zero, ite_eq_left rfl]
  · obtain ⟨hneg, hk⟩ := gammaRat_pole h0 (h.resolve_left h0)
    rw [ite_eq_right (by exact_mod_cast hneg.ne), Spec.digamma_coe_of_pole hneg hk]

/-- Off the poles on the real axis `ψ` is the real function, with the imaginary part `0`. -/
theorem digammaAxis_ratReg {q : AzRat} (h : ¬(q.num = 0 ∨ (q.den = 1 ∧ q.sign = false))) :
    (q.num == 0) = false ∧
      Spec.digamma ((((AzRat.toRat q : ℚ) : ℝ) : ℝ) : EReal) = some ((DLMF.psiR ((AzRat.toRat q : ℚ) : ℝ) : ℝ) : EReal) ∧
      CSpec.digammaAxis ((((AzRat.toRat q : ℚ) : ℝ) : ℝ) : EReal)
        = (some ((DLMF.psiR ((AzRat.toRat q : ℚ) : ℝ) : ℝ) : EReal), some 0) := by
  rw [not_or] at h
  obtain ⟨h0, hp⟩ := h
  have hx0 : ((AzRat.toRat q : ℚ) : ℝ) ≠ 0 := fun h' => h0 ((AzRat.toRat_eq_zero_iff q).mp (by exact_mod_cast h'))
  have hv := Spec.digamma_coe hx0 (gammaRat_not_pole h0 hp)
  refine ⟨by simpa using h0, hv, ?_⟩
  unfold CSpec.digammaAxis
  rw [ite_eq_right (by exact_mod_cast hx0), hv]

/-- A part on the real axis. -/
theorem digammaGaussianRatPart_axis (im : Bool) (fuel : ℕ) {w : AzGaussianRat} (h0 : w.im.num = 0) (p : ℕ) (mode : RoundingMode) :
    digammaGaussianRatPart im fuel w p mode = if w.re.num = 0 ∨ (w.re.den = 1 ∧ w.re.sign = false) then (AzBigExpFloat.nan, Ordering.eq)
      else if im = true then (AzBigExpFloat.zero, Ordering.eq) else AzBigExpFloat.digammaRatPrecRoundFuel fuel w.re p mode := by
  unfold digammaGaussianRatPart
  rw [ite_eq_left h0]

/-- A part off the real axis. -/
theorem digammaGaussianRatPart_off (im : Bool) (fuel : ℕ) {w : AzGaussianRat} (h0 : w.im.num ≠ 0) (p : ℕ) (mode : RoundingMode) :
    digammaGaussianRatPart im fuel w p mode = if w.im.sign = true then digammaRatUpper im fuel w.num.re w.den w.im p mode
      else if im = true then negRounded (digammaRatUpper true fuel w.num.re w.den (-w.im) p (-mode))
      else digammaRatUpper false fuel w.num.re w.den (-w.im) p mode := by
  unfold digammaGaussianRatPart
  rw [ite_eq_right h0]

theorem digamma_conj_rat (w : AzGaussianRat) :
    Complex.digamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩
      = (starRingEnd ℂ) (Complex.digamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩) := by
  have hneg : AzRat.toRat (-w.im) = -AzRat.toRat w.im := AzRat.toRat_neg _
  rw [hneg, Rat.cast_neg, ← DLMF.digamma_conj]
  rfl

/-- **A part of `ψ(w)` is the correctly rounded part of `CSpec.digamma`, or `NaN` if the fuel runs out.** -/
theorem digammaGaussianRatPart_eq_or (im : Bool) (fuel : ℕ) (w : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    digammaGaussianRatPart im fuel w p mode = roundVal p mode (partV im (CSpec.digamma (ratCVal w))) ∨
      digammaGaussianRatPart im fuel w p mode = (AzBigExpFloat.nan, Ordering.eq) := by
  by_cases h0 : w.im.num = 0
  · rw [digammaGaussianRatPart_axis im fuel h0, digamma_ratCVal_axis h0]
    by_cases hp : w.re.num = 0 ∨ (w.re.den = 1 ∧ w.re.sign = false)
    · exact Or.inr (by rw [ite_eq_left hp])
    · rw [ite_eq_right hp]
      obtain ⟨hnz, hv, hax⟩ := digammaAxis_ratReg hp
      rw [hax]
      cases im
      · rw [ite_eq_right (by simp)]
        rcases AzBigExpFloat.digammaRatPrecRoundFuel_zivSpec.sound fuel w.re p mode with h | h
        · left
          rw [h, Spec.nanIf, ite_eq_right (by simp [hnz]), hv]
          rfl
        · exact Or.inr h
      · left
        rw [ite_eq_left rfl]
        simp only [↓reduceIte, partV]
        rw [roundVal_zero]
  · rw [digammaGaussianRatPart_off im fuel h0, digamma_ratCVal_off im h0]
    by_cases hs : w.im.sign = true
    · rw [ite_eq_left hs]
      exact digammaRatUpper_eq_or im fuel w.num.re w.den ((toRat_sign_iff w.im h0).mp hs) p mode
    · rw [ite_eq_right hs]
      have hbn : ((AzRat.toRat w.im : ℚ) : ℝ) < 0 := toRat_neg_of_sign_false w.im h0 (by simpa using hs)
      have hb0 : 0 < ((AzRat.toRat (-w.im) : ℚ) : ℝ) := by rw [AzRat.toRat_neg, Rat.cast_neg]; linarith
      have hconj := digamma_conj_rat w
      cases im
      · rw [ite_eq_right (by simp)]
        rcases digammaRatUpper_eq_or false fuel w.num.re w.den hb0 p mode with h | h
        · left
          rw [h]
          show roundVal p mode (some ((partC false (Complex.digamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩) : ℝ) : EReal)) = _
          rw [hconj]
          simp [partC]
        · exact Or.inr h
      · rw [ite_eq_left rfl]
        rcases digammaRatUpper_eq_or true fuel w.num.re w.den hb0 p (-mode) with h | h
        · left
          rw [h]
          show negRounded (roundVal p (-mode)
            (some ((partC true (Complex.digamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩) : ℝ) : EReal))) = _
          rw [hconj]
          have e : partC true ((starRingEnd ℂ) (Complex.digamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩))
              = -partC true (Complex.digamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩) := by simp [partC]
          rw [e]
          have hn := roundVal_neg p mode (-partC true (Complex.digamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩))
          rw [neg_neg] at hn
          rw [hn]
          rfl
        · right
          rw [h]
          rfl

/-- **Enough fuel gives the correctly rounded part of `ψ(w)`**, unless the exact part is a rounding boundary. -/
theorem digammaGaussianRatPart_complete (im : Bool) (w : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hB : ∀ v : ℝ, partV im (CSpec.digamma (ratCVal w)) = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel → digammaGaussianRatPart im fuel w p mode = roundVal p mode (partV im (CSpec.digamma (ratCVal w))) := by
  by_cases h0 : w.im.num = 0
  · rw [digamma_ratCVal_axis h0] at hB ⊢
    by_cases hp : w.re.num = 0 ∨ (w.re.den = 1 ∧ w.re.sign = false)
    · refine ⟨0, fun fuel _ => ?_⟩
      rw [digammaGaussianRatPart_axis im fuel h0, ite_eq_left hp, digammaAxis_ratPole hp]
      cases im <;> simp [partV]
    · obtain ⟨hnz, hv, hax⟩ := digammaAxis_ratReg hp
      rw [hax] at hB ⊢
      cases im
      · obtain ⟨F, hF⟩ := AzBigExpFloat.digammaRatPrecRoundFuel_zivSpec.complete w.re p mode (by
          rw [Spec.nanIf, ite_eq_right (by simp [hnz]), hv]
          exact hB)
        refine ⟨F, fun fuel hfuel => ?_⟩
        rw [digammaGaussianRatPart_axis false fuel h0, ite_eq_right hp, ite_eq_right (by simp), hF fuel hfuel, Spec.nanIf,
          ite_eq_right (by simp [hnz]), hv]
        rfl
      · refine ⟨0, fun fuel _ => ?_⟩
        rw [digammaGaussianRatPart_axis true fuel h0, ite_eq_right hp, ite_eq_left rfl]
        simp only [↓reduceIte, partV]
        rw [roundVal_zero]
  · have hv := digamma_ratCVal_off im h0
    have hB' := hB _ hv
    rw [hv]
    by_cases hs : w.im.sign = true
    · have hb0 : 0 < ((AzRat.toRat w.im : ℚ) : ℝ) := (toRat_sign_iff w.im h0).mp hs
      obtain ⟨F, hF⟩ := digammaRatUpper_complete im w.num.re w.den hb0 p mode hB'
      exact ⟨F, fun fuel hfuel => by rw [digammaGaussianRatPart_off im fuel h0, ite_eq_left hs]; exact hF fuel hfuel⟩
    · have hbn : ((AzRat.toRat w.im : ℚ) : ℝ) < 0 := toRat_neg_of_sign_false w.im h0 (by simpa using hs)
      have hneg : AzRat.toRat (-w.im) = -AzRat.toRat w.im := AzRat.toRat_neg _
      have hb0 : 0 < ((AzRat.toRat (-w.im) : ℚ) : ℝ) := by rw [hneg, Rat.cast_neg]; linarith
      have hconj := digamma_conj_rat w
      cases im
      · have e : partC false (Complex.digamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩)
            = partC false (Complex.digamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩) := by rw [hconj]; simp [partC]
        obtain ⟨F, hF⟩ := digammaRatUpper_complete false w.num.re w.den hb0 p mode (by
          show ((partC false (Complex.digamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩) : ℝ) : EReal) ∉ _
          rw [e]; exact hB')
        refine ⟨F, fun fuel hfuel => ?_⟩
        rw [digammaGaussianRatPart_off false fuel h0, ite_eq_right hs, ite_eq_right (by simp), hF fuel hfuel]
        show roundVal p mode (some ((partC false (Complex.digamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩) : ℝ) : EReal)) = _
        rw [e]
      · have e : partC true (Complex.digamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩)
            = -partC true (Complex.digamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩) := by rw [hconj]; simp [partC]
        obtain ⟨F, hF⟩ := digammaRatUpper_complete true w.num.re w.den hb0 p (-mode) (by
          show ((partC true (Complex.digamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩) : ℝ) : EReal) ∉ _
          intro h
          have := floatSet_neg_mem (p + 1) h
          rw [e, EReal.coe_neg, neg_neg] at this
          exact hB' this)
        refine ⟨F, fun fuel hfuel => ?_⟩
        rw [digammaGaussianRatPart_off true fuel h0, ite_eq_right hs, ite_eq_left rfl, hF fuel hfuel]
        show negRounded (roundVal p (-mode)
          (some ((partC true (Complex.digamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩) : ℝ) : EReal))) = _
        rw [e]
        have hn := roundVal_neg p mode (-partC true (Complex.digamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩))
        rw [neg_neg] at hn
        rw [hn]
        rfl

/-! ### The two parts -/

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem digammaGaussianRatPrecRoundFuel_eq (fuel : ℕ × ℕ) (w : AzGaussianRat) : digammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm
    = pair (digammaGaussianRatPart false fuel.1 w pRe mRe) (digammaGaussianRatPart true fuel.2 w pIm mIm) := by
  unfold digammaGaussianRatPrecRoundFuel
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]

/-- **`ψ(w)` with explicit fuel**: each part is the correctly rounded part of `CSpec.digamma`, or `NaN` if its fuel runs out. -/
theorem digammaGaussianRatPrecRoundFuel_eq_or (fuel : ℕ × ℕ) (w : AzGaussianRat) :
    (((digammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).1.re, (digammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).2.1)
        = roundVal pRe mRe (CSpec.digamma (ratCVal w)).1 ∨
      ((digammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).1.re, (digammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).2.1)
        = (AzBigExpFloat.nan, Ordering.eq)) ∧
    (((digammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).1.im, (digammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).2.2)
        = roundVal pIm mIm (CSpec.digamma (ratCVal w)).2 ∨
      ((digammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).1.im, (digammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).2.2)
        = (AzBigExpFloat.nan, Ordering.eq)) := by
  rw [digammaGaussianRatPrecRoundFuel_eq]
  exact ⟨digammaGaussianRatPart_eq_or false fuel.1 w pRe mRe, digammaGaussianRatPart_eq_or true fuel.2 w pIm mIm⟩

/-- **Enough fuel gives the correctly rounded `ψ(w)`**, unless a part of the exact value is a rounding boundary. -/
theorem digammaGaussianRatPrecRoundFuel_complete (w : AzGaussianRat)
    (h1 : ∀ v : ℝ, (CSpec.digamma (ratCVal w)).1 = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (pRe + 1))
    (h2 : ∀ v : ℝ, (CSpec.digamma (ratCVal w)).2 = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (pIm + 1)) :
    ∃ F : ℕ × ℕ, ∀ fuel : ℕ × ℕ, F.1 ≤ fuel.1 → F.2 ≤ fuel.2 →
      digammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm
        = pair (roundVal pRe mRe (CSpec.digamma (ratCVal w)).1) (roundVal pIm mIm (CSpec.digamma (ratCVal w)).2) := by
  obtain ⟨F1, hF1⟩ := digammaGaussianRatPart_complete false w pRe mRe h1
  obtain ⟨F2, hF2⟩ := digammaGaussianRatPart_complete true w pIm mIm h2
  refine ⟨(F1, F2), fun fuel f1 f2 => ?_⟩
  rw [digammaGaussianRatPrecRoundFuel_eq, hF1 fuel.1 f1, hF2 fuel.2 f2]
  rfl

end

end Azurite.AzComplexBigExpFloat
