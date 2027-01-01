/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Beta
public import Azurite.AzComplexBigExpFloat.Equiv.Digamma
public import Azurite.AzBigExpFloat.Equiv.Beta

@[expose] public section

/-!
# The complex Beta function on `AzComplexBigExpFloat`: correctness

`CSpec.beta` is the specification on the values of two complex floats: `Γ(a) Γ(b) / Γ(a + b)` at finite arguments that are no poles of
`Γ` (`0` where `a + b` is one), undefined otherwise.

* `boxLoop_eq_or`, `boxLoop_complete`: Ziv's loop on a part of a family of complex enclosures that hold a number gives its correctly
  rounded part or `NaN`, and the former with enough fuel if the enclosures converge and the part is no rounding boundary;
* `betaPart_cases`: a part of the result is exact, or that of the real function, or that of the loop on `cbetaBox`;
* `betaPart_eq_of_int`, `betaPrecRound_eq_of_int`: no fuel is involved where an argument is a positive integer, or both are real;
* `betaPart_eq_or`, `betaPart_complete`, and `betaPrecRoundFuel_eq_or`, `betaPrecRound_eq_or`, `betaPrecRoundFuel_complete` for the
  functions.
-/

namespace Azurite

namespace AzBigExpFloat

open Filter Topology

/-- The bracket of a part from an enclosure of a complex number is one of the part. -/
theorem boxApprox_spec {im : Bool} {box : ℕ → Option CEncl} {z : ℂ} (hbox : ∀ w q, 64 ≤ w → box w = some q → IsC q z) {p : ℕ}
    {mode : RoundingMode} {w : ℕ} (hw : 64 ≤ w)
    (h : (roundingPossible (boxApprox im box p mode w).1 (boxApprox im box p mode w).2 p mode).isSome = true) :
    IsBracket (boxApprox im box p mode w) (partC im z) := by
  refine firstBracket_spec (fun f hf q hq => ?_) h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  subst hf
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hq
  have hC := hbox w b hw hb
  refine isBracket_listApprox_nil (A := fun _ => CEncl.part im b) hw ?_
  cases im
  · exact hC.1
  · exact hC.2

/-- **The loop on enclosures of `z` gives the correctly rounded part of `z`, or `NaN` if the fuel runs out.** -/
theorem boxLoop_eq_or (im : Bool) (fuel : ℕ) {box : ℕ → Option CEncl} {z : ℂ} (hbox : ∀ w q, 64 ≤ w → box w = some q → IsC q z)
    (p : ℕ) [NeZero p] (mode : RoundingMode) :
    boxLoop im box fuel p mode = roundVal p mode (some ((partC im z : ℝ) : EReal)) ∨ boxLoop im box fuel p mode = (nan, .eq) :=
  zivLoop_sound p mode (w₀ := 64) (fun _ hw hs => boxApprox_spec hbox hw hs) fuel (p + zivGuardBits) (by unfold zivGuardBits; omega)

/-- **Enough fuel gives the correctly rounded part**, when the enclosures converge and the part is no rounding boundary. -/
theorem boxLoop_complete (im : Bool) {box : ℕ → Option CEncl} {z : ℂ} (hbox : ∀ w q, 64 ≤ w → box w = some q → IsC q z)
    (hconv : ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop, box w = some (Q w) ∧ CW (Q w) z (ε w))
    (p : ℕ) [NeZero p] (mode : RoundingMode) (hvB : ((partC im z : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel → boxLoop im box fuel p mode = roundVal p mode (some ((partC im z : ℝ) : EReal)) := by
  obtain ⟨Q, ε, tε, hQ⟩ := hconv
  have hA : ∀ᶠ w in Filter.atTop, AEncl (CEncl.part im (Q w)) (partC im z) (ε w) := by
    filter_upwards [hQ] with w hw
    cases im
    · exact hw.2.1
    · exact hw.2.2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hQ
  obtain ⟨f, hNf, hs⟩ := enclFam_isSome_exists tε hA p mode hvB (p + zivGuardBits) (by unfold zivGuardBits; omega) N
  have hsome : (roundingPossible (boxApprox im box p mode ((p + zivGuardBits) * 2 ^ f)).1
      (boxApprox im box p mode ((p + zivGuardBits) * 2 ^ f)).2 p mode).isSome = true := by
    unfold boxApprox
    exact firstBracket_isSome (f := fun _ => (box ((p + zivGuardBits) * 2 ^ f)).map fun q =>
        listApprox [] (fun _ => CEncl.part im q) ((p + zivGuardBits) * 2 ^ f)) (by simp)
      (q := listApprox [] (fun w => CEncl.part im (Q w)) ((p + zivGuardBits) * 2 ^ f)) (by rw [(hN _ hNf).1]; rfl) hs
  exact ⟨f, fun fuel hfuel => zivLoop_complete p mode (w₀ := 64) (fun _ hw hs => boxApprox_spec hbox hw hs) f (p + zivGuardBits)
    (by unfold zivGuardBits; omega) hsome fuel hfuel⟩

theorem isPoleF_iff {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal)) :
    isPoleF x = true ↔ xv ≤ 0 ∧ ∃ k : ℤ, xv = k := by
  unfold isPoleF
  rw [Bool.and_eq_true, Bool.not_eq_true', isInteger_iff_of_toVal hx]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨not_lt.mp fun hc => ?_, h2⟩
    rw [(lt_eq_true_iff toVal_zero_real hx).mpr hc] at h1
    exact Bool.noConfusion h1
  · rintro ⟨h1, h2⟩
    exact ⟨Bool.eq_false_iff.mpr fun hc => absurd ((lt_eq_true_iff toVal_zero_real hx).mp hc) (not_lt.mpr h1), h2⟩

theorem isZero_iff_coe {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal)) : x.isZero = true ↔ xv = 0 := by
  rw [isZero_iff_toVal, hx]
  exact ⟨fun h => by exact_mod_cast Option.some.inj h, fun h => by rw [h]; rfl⟩

/-- A real number that is no pole of `Γ` is positive, or negative and no integer. -/
theorem nonpole_cases {x : ℝ} (h : ¬(x ≤ 0 ∧ ∃ k : ℤ, x = k)) : 0 < x ∨ (x < 0 ∧ ∀ k : ℤ, x ≠ k) := by
  rcases lt_or_ge 0 x with hx | hx
  · exact Or.inl hx
  · have hk : ∀ k : ℤ, x ≠ k := fun k hk => h ⟨hx, k, hk⟩
    exact Or.inr ⟨lt_of_le_of_ne hx (by simpa using hk 0), hk⟩

end AzBigExpFloat

namespace AzComplexBigExpFloat

open AzBigExpFloat Filter Topology

namespace CSpec

/-- A pole of `Γ`: `0, −1, −2, …`. -/
def IsPole (z : ℂ) : Prop := z.im = 0 ∧ z.re ≤ 0 ∧ ∃ k : ℤ, z.re = k

open Classical in
/-- `B` at finite arguments: undefined where `a` or `b` is a pole of `Γ`. -/
noncomputable def betaFin (z w : ℂ) : CVal :=
  if IsPole z ∨ IsPole w then (none, none) else CVal.ofComplex (Complex.Gamma z * Complex.Gamma w / Complex.Gamma (z + w))

open Classical in
/-- A function of two complex numbers on the values of complex floats: undefined unless the four parts are real numbers. -/
noncomputable def fin2 (f : ℂ → ℂ → CVal) (u v : CVal) : CVal :=
  match u.1, u.2, v.1, v.2 with
  | some a, some b, some c, some d =>
    if a ≠ ⊤ ∧ a ≠ ⊥ ∧ b ≠ ⊤ ∧ b ≠ ⊥ ∧ c ≠ ⊤ ∧ c ≠ ⊥ ∧ d ≠ ⊤ ∧ d ≠ ⊥ then f ⟨a.toReal, b.toReal⟩ ⟨c.toReal, d.toReal⟩
    else (none, none)
  | _, _, _, _ => (none, none)

theorem fin2_coe (f : ℂ → ℂ → CVal) (a b c d : ℝ) :
    fin2 f (some (a : EReal), some (b : EReal)) (some (c : EReal), some (d : EReal)) = f ⟨a, b⟩ ⟨c, d⟩ := by
  simp [fin2]

/-- There is no value unless the four parts are real numbers. -/
theorem fin2_none_of {f : ℂ → ℂ → CVal} {u v : CVal}
    (h : ∀ a b c d : ℝ, ¬(u = (some (a : EReal), some (b : EReal)) ∧ v = (some (c : EReal), some (d : EReal)))) :
    fin2 f u v = (none, none) := by
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> try rfl
  rename_i a b c d
  unfold fin2
  simp only []
  by_cases hf : a ≠ ⊤ ∧ a ≠ ⊥ ∧ b ≠ ⊤ ∧ b ≠ ⊥ ∧ c ≠ ⊤ ∧ c ≠ ⊥ ∧ d ≠ ⊤ ∧ d ≠ ⊥
  · exfalso
    obtain ⟨a1, a2, b1, b2, c1, c2, d1, d2⟩ := hf
    refine h a.toReal b.toReal c.toReal d.toReal ?_
    rw [EReal.coe_toReal a1 a2, EReal.coe_toReal b1 b2, EReal.coe_toReal c1 c2, EReal.coe_toReal d1 d2]
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hf]

/-- **`B` on the values of complex floats**: `betaFin` at finite arguments, undefined otherwise. -/
noncomputable def beta (u v : CVal) : CVal := fin2 betaFin u v

theorem beta_coe (a b c d : ℝ) :
    beta (some (a : EReal), some (b : EReal)) (some (c : EReal), some (d : EReal)) = betaFin ⟨a, b⟩ ⟨c, d⟩ :=
  fin2_coe _ a b c d

/-- `B` has no value unless the four parts are real numbers. -/
theorem beta_none_of {u v : CVal}
    (h : ∀ a b c d : ℝ, ¬(u = (some (a : EReal), some (b : EReal)) ∧ v = (some (c : EReal), some (d : EReal)))) :
    beta u v = (none, none) :=
  fin2_none_of h

end CSpec

/-- There is no value at arguments that are not finite. -/
theorem fin2_of_not_finite (f : ℂ → ℂ → CVal) {a b : AzComplexBigExpFloat} (h : (a.isFinite && b.isFinite) = false) :
    CSpec.fin2 f (toCVal a) (toCVal b) = (none, none) := by
  refine CSpec.fin2_none_of fun x y u v hc => ?_
  obtain ⟨h1, h2⟩ := hc
  unfold toCVal at h1 h2
  rw [Prod.mk.injEq] at h1 h2
  have fa : a.isFinite = true := (isFinite_iff a).mpr ⟨isFinite_of_toVal_coe h1.1, isFinite_of_toVal_coe h1.2⟩
  have fb : b.isFinite = true := (isFinite_iff b).mpr ⟨isFinite_of_toVal_coe h2.1, isFinite_of_toVal_coe h2.2⟩
  rw [fa, fb] at h
  exact Bool.noConfusion h

/-- `B` has no value at arguments that are not finite. -/
theorem beta_of_not_finite {a b : AzComplexBigExpFloat} (h : (a.isFinite && b.isFinite) = false) :
    CSpec.beta (toCVal a) (toCVal b) = (none, none) :=
  fin2_of_not_finite _ h

/-! ### The parts -/

/-- **A part of `B(a, b)`** is exact, or that of the real function, or that of the loop on enclosures that hold the value and converge
to it. -/
theorem betaPart_cases (im : Bool) (a b : AzComplexBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    (∀ fuel, betaPart im fuel a b p mode = roundVal p mode (partV im (CSpec.beta (toCVal a) (toCVal b)))) ∨
    (partV im (CSpec.beta (toCVal a) (toCVal b)) = Spec.nanIf ((a.re.isZero || b.re.isZero) = true)
          (a.re.toVal.bind fun x => b.re.toVal.bind fun y => Spec.beta x y) ∧
        ∀ fuel, betaPart im fuel a b p mode = AzBigExpFloat.betaPrecRoundFuel fuel a.re b.re p mode) ∨
    (∃ z : ℂ, partV im (CSpec.beta (toCVal a) (toCVal b)) = some ((partC im z : ℝ) : EReal) ∧
        (∀ fuel, betaPart im fuel a b p mode = boxLoop im (cbetaBox a.re a.im b.re b.im) fuel p mode) ∧
        (∀ w q, 64 ≤ w → cbetaBox a.re a.im b.re b.im w = some q → IsC q z) ∧
        ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
          ∀ᶠ w in atTop, cbetaBox a.re a.im b.re b.im w = some (Q w) ∧ CW (Q w) z (ε w)) ∧
      betaIntArg a.re a.im b.re b.im = false ∧ (a.im.isZero && b.im.isZero) = false := by
  by_cases hfin : (a.isFinite && b.isFinite) = true
  swap
  · left
    intro fuel
    have hf' : (a.isFinite && b.isFinite) = false := Bool.eq_false_iff.mpr hfin
    have e : betaPart im fuel a b p mode = (AzBigExpFloat.nan, Ordering.eq) := by
      unfold betaPart
      rw [ite_eq_left (by rw [hf']; rfl)]
    rw [e, beta_of_not_finite hf']
    cases im <;> rfl
  have hfin0 : (!(a.isFinite && b.isFinite)) = false := by rw [hfin]; rfl
  rw [Bool.and_eq_true] at hfin
  obtain ⟨f1, f2⟩ := (isFinite_iff a).mp hfin.1
  obtain ⟨f3, f4⟩ := (isFinite_iff b).mp hfin.2
  have hx := toVal_of_isFinite f1
  have hy := toVal_of_isFinite f2
  have hu := toVal_of_isFinite f3
  have hv := toVal_of_isFinite f4
  set x := fval a.re with hxd
  set y := fval a.im with hyd
  set u := fval b.re with hud
  set v := fval b.im with hvd
  have hcva : toCVal a = (some (x : EReal), some (y : EReal)) := by unfold toCVal; rw [hx, hy]
  have hcvb : toCVal b = (some (u : EReal), some (v : EReal)) := by unfold toCVal; rw [hu, hv]
  rw [hcva, hcvb, CSpec.beta_coe]
  have hpa : (a.im.isZero && isPoleF a.re) = true ↔ CSpec.IsPole ⟨x, y⟩ := by
    rw [Bool.and_eq_true, isZero_iff_coe hy, isPoleF_iff hx]
    rfl
  have hpb : (b.im.isZero && isPoleF b.re) = true ↔ CSpec.IsPole ⟨u, v⟩ := by
    rw [Bool.and_eq_true, isZero_iff_coe hv, isPoleF_iff hu]
    rfl
  by_cases hpole : ((a.im.isZero && isPoleF a.re) || (b.im.isZero && isPoleF b.re)) = true
  · left
    intro fuel
    have e : betaPart im fuel a b p mode = (AzBigExpFloat.nan, Ordering.eq) := by
      unfold betaPart
      rw [hfin0, ite_eq_right (by simp), ite_eq_left hpole]
    have e2 : CSpec.betaFin ⟨x, y⟩ ⟨u, v⟩ = (none, none) := by
      unfold CSpec.betaFin
      rw [Bool.or_eq_true, hpa, hpb] at hpole
      rw [ite_eq_left hpole]
    rw [e, e2]
    cases im <;> rfl
  have hnp : ¬(CSpec.IsPole ⟨x, y⟩ ∨ CSpec.IsPole ⟨u, v⟩) := fun hc => hpole (by rw [Bool.or_eq_true, hpa, hpb]; exact hc)
  set β : ℂ := Complex.Gamma ⟨x, y⟩ * Complex.Gamma ⟨u, v⟩ / Complex.Gamma (⟨x, y⟩ + ⟨u, v⟩) with hβ
  have hval : CSpec.betaFin ⟨x, y⟩ ⟨u, v⟩ = CVal.ofComplex β := by
    unfold CSpec.betaFin
    rw [ite_eq_right hnp]
  rw [hval]
  have hpart : partV im (CVal.ofComplex β) = some ((partC im β : ℝ) : EReal) := by cases im <;> rfl
  rw [not_or] at hnp
  have c1 : y = 0 → 0 < x ∨ (x < 0 ∧ ∀ k : ℤ, x ≠ k) := fun h0 => nonpole_cases fun hc => hnp.1 ⟨h0, hc⟩
  have c2 : v = 0 → 0 < u ∨ (u < 0 ∧ ∀ k : ℤ, u ≠ k) := fun h0 => nonpole_cases fun hc => hnp.2 ⟨h0, hc⟩
  have ne_of : ∀ {t : ℝ}, (0 < t ∨ (t < 0 ∧ ∀ k : ℤ, t ≠ k)) → t ≠ 0 := fun h => by
    rcases h with h | h
    · exact h.ne'
    · exact h.1.ne
  by_cases haxis : (a.im.isZero && b.im.isZero) = true
  · have haxis' := haxis
    rw [Bool.and_eq_true, isZero_iff_coe hy, isZero_iff_coe hv] at haxis'
    obtain ⟨hy0, hv0⟩ := haxis'
    have hβr : β = ((Real.Gamma x * Real.Gamma u / Real.Gamma (x + u) : ℝ) : ℂ) := by
      have e1 : (⟨x, y⟩ : ℂ) = (x : ℂ) := by rw [hy0]; rfl
      have e2 : (⟨u, v⟩ : ℂ) = (u : ℂ) := by rw [hv0]; rfl
      rw [hβ, e1, e2, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
      push_cast
      rfl
    cases im
    · right
      left
      refine ⟨?_, fun fuel => ?_⟩
      · have hx0 : x ≠ 0 := ne_of (c1 hy0)
        have hu0 : u ≠ 0 := ne_of (c2 hv0)
        have z1 : a.re.isZero = false := Bool.eq_false_iff.mpr fun hc => hx0 ((isZero_iff_coe hx).mp hc)
        have z2 : b.re.isZero = false := Bool.eq_false_iff.mpr fun hc => hu0 ((isZero_iff_coe hu).mp hc)
        have hnp' : ¬((x < 0 ∧ ∃ k : ℤ, x = k) ∨ (u < 0 ∧ ∃ k : ℤ, u = k)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact hnp.1 ⟨hy0, h1.le, h2⟩
          · exact hnp.2 ⟨hv0, h1.le, h2⟩
        rw [hpart, Spec.nanIf, ite_eq_right (by simp [z1, z2]), hx, hu, Option.bind_some, Option.bind_some,
          Spec.beta_coe hnp' (by simp [hx0, hu0]), hβr]
        rfl
      · unfold betaPart
        rw [hfin0, ite_eq_right (by simp), ite_eq_right hpole, ite_eq_left haxis, ite_eq_right (by simp)]
    · left
      intro fuel
      have e : betaPart true fuel a b p mode = (AzBigExpFloat.zero, Ordering.eq) := by
        unfold betaPart
        rw [hfin0, ite_eq_right (by simp), ite_eq_right hpole, ite_eq_left haxis, ite_eq_left rfl]
      have e2 : partC true β = 0 := by rw [hβr]; simp [partC]
      rw [e, hpart, e2, EReal.coe_zero, roundVal_zero]
  have hnr : ¬(y = 0 ∧ v = 0) := fun hc => haxis (by
    rw [Bool.and_eq_true, isZero_iff_coe hy, isZero_iff_coe hv]
    exact hc)
  cases hTn : betaGap? im a.re a.im b.re b.im p mode with
  | some r =>
    left
    intro fuel
    have e : betaPart im fuel a b p mode = r := by
      unfold betaPart
      rw [hfin0, ite_eq_right (by simp), ite_eq_right hpole, ite_eq_right haxis, hTn, tryOr_some]
    rw [e, hpart]
    exact betaGap?_eq hx hy hu hv (add_nat_ne_of_cases c1) (add_nat_ne_of_cases c2) hTn
  | none =>
  by_cases hsum : (isZeroSum [a.im, b.im] && isPoleSum a.re b.re) = true
  · left
    intro fuel
    have e : betaPart im fuel a b p mode = (AzBigExpFloat.zero, Ordering.eq) := by
      unfold betaPart
      rw [hfin0, ite_eq_right (by simp), ite_eq_right hpole, ite_eq_right haxis, hTn, tryOr_none, ite_eq_left hsum]
    rw [Bool.and_eq_true, isZeroSum_iff (listV_pair hy hv), isPoleSum_iff hx hu] at hsum
    obtain ⟨hs0, hs1, k, hk⟩ := hsum
    have hG : Complex.Gamma (⟨x, y⟩ + ⟨u, v⟩) = 0 := by
      have e3 : (⟨x, y⟩ + ⟨u, v⟩ : ℂ) = -(((-k).toNat : ℕ) : ℂ) := by
        have hk0 : k ≤ 0 := by
          have : (k : ℝ) ≤ 0 := by rw [← hk]; exact hs1
          exact_mod_cast this
        have e4 : (((-k).toNat : ℕ) : ℝ) = -(k : ℝ) := by
          have : (((-k).toNat : ℕ) : ℤ) = -k := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        apply Complex.ext
        · simp only [Complex.add_re, Complex.neg_re, Complex.natCast_re]
          rw [e4, hk]
          ring
        · simp only [Complex.add_im, Complex.neg_im, Complex.natCast_im]
          rw [hs0]
          ring
      rw [e3, Complex.Gamma_neg_nat_eq_zero]
    have e2 : partC im β = 0 := by
      rw [hβ, hG, div_zero]
      cases im <;> simp [partC]
    rw [e, hpart, e2, EReal.coe_zero, roundVal_zero]
  have c3 : y + v = 0 → 0 < x + u ∨ (x + u < 0 ∧ ∀ k : ℤ, x + u ≠ k) := fun h0 => nonpole_cases fun hc => hsum (by
    rw [Bool.and_eq_true, isZeroSum_iff (listV_pair hy hv), isPoleSum_iff hx hu]
    exact ⟨h0, hc⟩)
  by_cases hZ : betaZeroPart im a.re a.im b.re b.im = true
  · left
    intro fuel
    have e : betaPart im fuel a b p mode = (AzBigExpFloat.zero, Ordering.eq) := by
      unfold betaPart
      rw [hfin0, ite_eq_right (by simp), ite_eq_right hpole, ite_eq_right haxis, hTn, tryOr_none, ite_eq_right hsum, ite_eq_left hZ]
    rw [e, hpart, betaZeroPart_spec hx hy hu hv hnr hZ, EReal.coe_zero, roundVal_zero]
  cases hE : betaExact? im a.re a.im b.re b.im p mode with
  | some r =>
    left
    intro fuel
    have e : betaPart im fuel a b p mode = r := by
      unfold betaPart
      rw [hfin0, ite_eq_right (by simp), ite_eq_right hpole, ite_eq_right haxis, hTn, tryOr_none, ite_eq_right hsum, ite_eq_right hZ, hE]
    rw [e, hpart]
    exact betaExact?_spec hx hy hu hv hnr hE
  | none =>
  cases hT : betaTay? im a.re a.im b.re b.im p mode with
  | some r =>
    left
    intro fuel
    have e : betaPart im fuel a b p mode = r := by
      unfold betaPart
      rw [hfin0, ite_eq_right (by simp), ite_eq_right hpole, ite_eq_right haxis, hTn, tryOr_none, ite_eq_right hsum, ite_eq_right hZ, hE]
      dsimp only
      rw [hT]
    rw [e, hpart]
    exact betaTay?_eq hx hy hu hv (add_nat_ne_of_cases c1) (add_nat_ne_of_cases c2) hT
  | none =>
    have hB : ∀ w q, 64 ≤ w → cbetaBox a.re a.im b.re b.im w = some q → IsC q β := fun w q hw hq =>
      cbetaBox_spec hx hy hu hv (fun h => ne_of (c1 h)) (fun h => ne_of (c2 h)) (fun h => ne_of (c3 h)) hw hq
    by_cases hI : betaIntArg a.re a.im b.re b.im = true
    · left
      intro fuel
      unfold betaPart
      rw [hfin0, ite_eq_right (by simp), ite_eq_right hpole, ite_eq_right haxis, hTn, tryOr_none, ite_eq_right hsum, ite_eq_right hZ, hE, hpart]
      dsimp only
      rw [hT]
      dsimp only
      rw [ite_eq_left hI]
      exact nanOrElse_eq (boxLoop_eq_or im _ hB p mode) (betaIntRound_eq hx hy hu hv hnr hI p mode)
    right
    right
    refine ⟨⟨β, hpart, fun fuel => ?_, hB, cbetaBox_conv hx hy hu hv c1 c2 c3⟩, Bool.eq_false_iff.mpr hI, Bool.eq_false_iff.mpr haxis⟩
    unfold betaPart
    rw [hfin0, ite_eq_right (by simp), ite_eq_right hpole, ite_eq_right haxis, hTn, tryOr_none, ite_eq_right hsum, ite_eq_right hZ, hE]
    dsimp only
    rw [hT]
    dsimp only
    rw [ite_eq_right hI]

/-- **A part of `B(a, b)` is correctly rounded at every fuel** where an argument is a positive integer, or both are real. -/
theorem betaPart_eq_of_int (im : Bool) (fuel : ℕ) (a b : AzComplexBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (h : betaIntArg a.re a.im b.re b.im = true ∨ (a.im.isZero && b.im.isZero) = true) :
    betaPart im fuel a b p mode = roundVal p mode (partV im (CSpec.beta (toCVal a) (toCVal b))) := by
  rcases betaPart_cases im a b p mode with h' | ⟨hV, h'⟩ | ⟨-, h1, h2⟩
  · exact h' fuel
  · rw [hV, h' fuel]
    exact AzBigExpFloat.betaPrecRoundFuel_eq fuel a.re b.re p mode
  · rw [h1, h2] at h
    simp at h

/-- **A part of `B(a, b)` is the correctly rounded part of `CSpec.beta`, or `NaN` if the fuel runs out.** -/
theorem betaPart_eq_or (im : Bool) (fuel : ℕ) (a b : AzComplexBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    betaPart im fuel a b p mode = roundVal p mode (partV im (CSpec.beta (toCVal a) (toCVal b))) ∨
      betaPart im fuel a b p mode = (AzBigExpFloat.nan, Ordering.eq) := by
  rcases betaPart_cases im a b p mode with h | ⟨hV, h⟩ | ⟨⟨z, hV, h, hbox, -⟩, -⟩
  · exact Or.inl (h fuel)
  · rw [hV, h fuel]
    exact AzBigExpFloat.betaPrecRoundFuel_zivSpec.sound fuel (a.re, b.re) p mode
  · rw [hV, h fuel]
    exact boxLoop_eq_or im fuel hbox p mode

/-- **Enough fuel gives the correctly rounded part of `B(a, b)`**, unless the exact part is a rounding boundary. -/
theorem betaPart_complete (im : Bool) (a b : AzComplexBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hB : ∀ t : ℝ, partV im (CSpec.beta (toCVal a) (toCVal b)) = some (t : EReal) → ((t : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel →
      betaPart im fuel a b p mode = roundVal p mode (partV im (CSpec.beta (toCVal a) (toCVal b))) := by
  rcases betaPart_cases im a b p mode with h | ⟨hV, h⟩ | ⟨⟨z, hV, h, hbox, hconv⟩, -⟩
  · exact ⟨0, fun fuel _ => h fuel⟩
  · rw [hV] at hB ⊢
    obtain ⟨F, hF⟩ := AzBigExpFloat.betaPrecRoundFuel_zivSpec.complete (a.re, b.re) p mode hB
    exact ⟨F, fun fuel hfuel => by rw [h fuel]; exact hF fuel hfuel⟩
  · obtain ⟨F, hF⟩ := boxLoop_complete im hbox hconv p mode (hB _ hV)
    exact ⟨F, fun fuel hfuel => by rw [h fuel, hV]; exact hF fuel hfuel⟩

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem betaPrecRoundFuel_eq (fuel : ℕ × ℕ) (a b : AzComplexBigExpFloat) :
    betaPrecRoundFuel fuel a b pRe pIm mRe mIm = pair (betaPart false fuel.1 a b pRe mRe) (betaPart true fuel.2 a b pIm mIm) := by
  unfold betaPrecRoundFuel
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]

/-- **`B(a, b)` with explicit fuel**: each part is the correctly rounded part of `CSpec.beta`, or `NaN` if its fuel runs out. -/
theorem betaPrecRoundFuel_eq_or (fuel : ℕ × ℕ) (a b : AzComplexBigExpFloat) :
    (((betaPrecRoundFuel fuel a b pRe pIm mRe mIm).1.re, (betaPrecRoundFuel fuel a b pRe pIm mRe mIm).2.1)
        = roundVal pRe mRe (CSpec.beta (toCVal a) (toCVal b)).1 ∨
      ((betaPrecRoundFuel fuel a b pRe pIm mRe mIm).1.re, (betaPrecRoundFuel fuel a b pRe pIm mRe mIm).2.1)
        = (AzBigExpFloat.nan, Ordering.eq)) ∧
    (((betaPrecRoundFuel fuel a b pRe pIm mRe mIm).1.im, (betaPrecRoundFuel fuel a b pRe pIm mRe mIm).2.2)
        = roundVal pIm mIm (CSpec.beta (toCVal a) (toCVal b)).2 ∨
      ((betaPrecRoundFuel fuel a b pRe pIm mRe mIm).1.im, (betaPrecRoundFuel fuel a b pRe pIm mRe mIm).2.2)
        = (AzBigExpFloat.nan, Ordering.eq)) := by
  rw [betaPrecRoundFuel_eq]
  exact ⟨betaPart_eq_or false fuel.1 a b pRe mRe, betaPart_eq_or true fuel.2 a b pIm mIm⟩

/-- **`B(a, b)`**: each part is the correctly rounded part of `CSpec.beta`, or `NaN` if its fuel runs out. -/
theorem betaPrecRound_eq_or (a b : AzComplexBigExpFloat) :
    (((betaPrecRound a b pRe pIm mRe mIm).1.re, (betaPrecRound a b pRe pIm mRe mIm).2.1)
        = roundVal pRe mRe (CSpec.beta (toCVal a) (toCVal b)).1 ∨
      ((betaPrecRound a b pRe pIm mRe mIm).1.re, (betaPrecRound a b pRe pIm mRe mIm).2.1)
        = (AzBigExpFloat.nan, Ordering.eq)) ∧
    (((betaPrecRound a b pRe pIm mRe mIm).1.im, (betaPrecRound a b pRe pIm mRe mIm).2.2)
        = roundVal pIm mIm (CSpec.beta (toCVal a) (toCVal b)).2 ∨
      ((betaPrecRound a b pRe pIm mRe mIm).1.im, (betaPrecRound a b pRe pIm mRe mIm).2.2)
        = (AzBigExpFloat.nan, Ordering.eq)) :=
  betaPrecRoundFuel_eq_or pRe pIm mRe mIm _ a b

/-- **`B(a, b)` is correctly rounded at every fuel** where an argument is a positive integer, or both are real. -/
theorem betaPrecRoundFuel_eq_of_int (fuel : ℕ × ℕ) (a b : AzComplexBigExpFloat)
    (h : betaIntArg a.re a.im b.re b.im = true ∨ (a.im.isZero && b.im.isZero) = true) :
    betaPrecRoundFuel fuel a b pRe pIm mRe mIm = liftC₂ CSpec.beta a b pRe pIm mRe mIm := by
  rw [betaPrecRoundFuel_eq, betaPart_eq_of_int false fuel.1 a b pRe mRe h, betaPart_eq_of_int true fuel.2 a b pIm mIm h]
  rfl

/-- **`B(a, b)` is correctly rounded** where an argument is a positive integer, or both are real: no fuel is involved there. -/
theorem betaPrecRound_eq_of_int (a b : AzComplexBigExpFloat)
    (h : betaIntArg a.re a.im b.re b.im = true ∨ (a.im.isZero && b.im.isZero) = true) :
    betaPrecRound a b pRe pIm mRe mIm = liftC₂ CSpec.beta a b pRe pIm mRe mIm :=
  betaPrecRoundFuel_eq_of_int pRe pIm mRe mIm _ a b h

/-- **Enough fuel gives the correctly rounded `B(a, b)`**, unless a part of the exact value is a rounding boundary. -/
theorem betaPrecRoundFuel_complete (a b : AzComplexBigExpFloat)
    (h1 : ∀ t : ℝ, (CSpec.beta (toCVal a) (toCVal b)).1 = some (t : EReal) → ((t : ℝ) : EReal) ∉ floatSet (pRe + 1))
    (h2 : ∀ t : ℝ, (CSpec.beta (toCVal a) (toCVal b)).2 = some (t : EReal) → ((t : ℝ) : EReal) ∉ floatSet (pIm + 1)) :
    ∃ F : ℕ × ℕ, ∀ fuel : ℕ × ℕ, F.1 ≤ fuel.1 → F.2 ≤ fuel.2 →
      betaPrecRoundFuel fuel a b pRe pIm mRe mIm = liftC₂ CSpec.beta a b pRe pIm mRe mIm := by
  obtain ⟨F1, hF1⟩ := betaPart_complete false a b pRe mRe h1
  obtain ⟨F2, hF2⟩ := betaPart_complete true a b pIm mIm h2
  refine ⟨(F1, F2), fun fuel f1 f2 => ?_⟩
  rw [betaPrecRoundFuel_eq, hF1 fuel.1 f1, hF2 fuel.2 f2]
  rfl

end

end AzComplexBigExpFloat

end Azurite
