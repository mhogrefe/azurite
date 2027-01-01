/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.LnBeta
public import Azurite.AzComplexBigExpFloat.Equiv.Beta
public import Azurite.AzBigExpFloat.Equiv.LnBeta

@[expose] public section

/-!
# The logarithm of the complex Beta function on `AzComplexBigExpFloat`: correctness

`CSpec.lnBeta` is the specification on the values of two complex floats: `lnBetaC`, the combination
`ln Γ(a) + ln Γ(b) − ln Γ(a + b)` of the principal branches of `ln Γ`, at finite arguments such that none of `a`, `b`, `a + b` is a
pole of `Γ`; `−∞ + NaN i` where only `a + b` is one; undefined otherwise.

* `lnBetaC_axis`, `lnBetaC_conj_im`, `lnBetaC_re`, `lnBetaC_unit`: the exact parts;
* `lnBetaPart_cases`: a part of the result is exact, or that of the real function, or that of the loop on `clbetaBox`;
* `lnBetaPart_eq_or`, `lnBetaPart_complete`, and `lnBetaPrecRoundFuel_eq_or`, `lnBetaPrecRound_eq_or`,
  `lnBetaPrecRoundFuel_complete`, `lnAbsBetaPrecRoundFuel_eq_or`, `lnAbsBetaPrecRoundFuel_complete` for the functions.
-/

namespace Azurite

namespace AzBigExpFloat

open Filter Topology Finset

/-- The multiple of `π` in the imaginary part of `ln Γ` on the real axis: `0` for `t > 0`, else `⌊t⌋`. -/
noncomputable def axisKv (t : ℝ) : ℤ := if 0 < t then 0 else ⌊t⌋

theorem logGamma_axis {x : ℝ} (h : 0 < x ∨ (x < 0 ∧ ∀ k : ℤ, x ≠ k)) :
    CGamma.logGamma ⟨x, 0⟩ = ⟨Real.log |Real.Gamma x|, Real.pi * axisKv x⟩ := by
  rw [logGamma_real h]
  unfold axisKv
  split_ifs <;> simp

theorem gamma_ne_zero_of_nonpole {x : ℝ} (h : 0 < x ∨ (x < 0 ∧ ∀ k : ℤ, x ≠ k)) : Real.Gamma x ≠ 0 := by
  rcases h with hp | hn
  · exact (Real.Gamma_pos_of_pos hp).ne'
  · exact Real.Gamma_ne_zero fun m hm => hn.2 (-(m : ℤ)) (by rw [hm]; push_cast; ring)

/-- **`ln B` at two real arguments**: `ln |B|` and a multiple of `π`. -/
theorem lnBetaC_axis {x u : ℝ} (hx : 0 < x ∨ (x < 0 ∧ ∀ k : ℤ, x ≠ k)) (hu : 0 < u ∨ (u < 0 ∧ ∀ k : ℤ, u ≠ k))
    (hs : 0 < x + u ∨ (x + u < 0 ∧ ∀ k : ℤ, x + u ≠ k)) :
    lnBetaC ⟨x, 0⟩ ⟨u, 0⟩ = ⟨Real.log |Real.Gamma x * Real.Gamma u / Real.Gamma (x + u)|,
      Real.pi * ((axisKv x + axisKv u - axisKv (x + u) : ℤ) : ℝ)⟩ := by
  have e : (⟨x, 0⟩ + ⟨u, 0⟩ : ℂ) = ⟨x + u, 0⟩ := by apply Complex.ext <;> simp
  have g1 := abs_ne_zero.mpr (gamma_ne_zero_of_nonpole hx)
  have g2 := abs_ne_zero.mpr (gamma_ne_zero_of_nonpole hu)
  have g3 := abs_ne_zero.mpr (gamma_ne_zero_of_nonpole hs)
  unfold lnBetaC
  rw [e, logGamma_axis hx, logGamma_axis hu, logGamma_axis hs]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re]
    rw [abs_div, abs_mul, Real.log_div (mul_ne_zero g1 g2) g3, Real.log_mul g1 g2]
  · simp only [Complex.add_im, Complex.sub_im]
    push_cast
    ring

/-- **The imaginary part of `ln B(z, conj z)`** is that of `−ln Γ(2 Re z)`. -/
theorem lnBetaC_conj_im {x y : ℝ} (hy : y ≠ 0) (hs : 0 < x + x ∨ (x + x < 0 ∧ ∀ k : ℤ, x + x ≠ k)) :
    (lnBetaC ⟨x, y⟩ ⟨x, -y⟩).im = Real.pi * ((-axisKv (x + x) : ℤ) : ℝ) := by
  have e : (⟨x, y⟩ + ⟨x, -y⟩ : ℂ) = ⟨x + x, 0⟩ := by apply Complex.ext <;> simp
  have e2 : (⟨x, -y⟩ : ℂ) = (starRingEnd ℂ) ⟨x, y⟩ := by apply Complex.ext <;> simp
  unfold lnBetaC
  rw [e, e2, CGamma.logGamma_conj (Complex.mem_slitPlane_iff.mpr (Or.inr hy)), logGamma_axis hs]
  simp only [Complex.add_im, Complex.sub_im, Complex.conj_im]
  push_cast
  ring

/-- **The real part of `ln B` is `ln |B|`.** -/
theorem lnBetaC_re {z w : ℂ} (hz : ∀ m : ℕ, z ≠ -m) (hw : ∀ m : ℕ, w ≠ -m) (hs : ∀ m : ℕ, z + w ≠ -m) :
    (lnBetaC z w).re = Real.log ‖Complex.Gamma z * Complex.Gamma w / Complex.Gamma (z + w)‖ := by
  have g1 := norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero hz)
  have g2 := norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero hw)
  have g3 := norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero hs)
  unfold lnBetaC
  simp only [Complex.add_re, Complex.sub_re]
  rw [CGamma.re_logGamma hz, CGamma.re_logGamma hw, CGamma.re_logGamma hs, norm_div, norm_mul, Real.log_div (mul_ne_zero g1 g2) g3,
    Real.log_mul g1 g2]

theorem lnBetaC_comm (z w : ℂ) : lnBetaC z w = lnBetaC w z := by
  unfold lnBetaC
  rw [add_comm z w]
  ring

/-- **The real part of `ln B(n, z)` is `0`** where `|B(n, z)| = 1`. -/
theorem lnBetaC_unit {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z.im ≠ 0)
    (h : Complex.normSq (∏ j ∈ range n, (z + j)) = ((n - 1).factorial : ℝ) ^ 2) : (lnBetaC (n : ℂ) z).re = 0 := by
  have h1 : ∀ m : ℕ, (n : ℂ) ≠ -m := fun m hc => by
    have := congrArg Complex.re hc
    simp only [Complex.natCast_re, Complex.neg_re] at this
    have h0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have h2 : ∀ m : ℕ, z ≠ -m := fun m hc => hz (by rw [hc]; simp)
  have h3 : ∀ m : ℕ, (n : ℂ) + z ≠ -m := fun m hc => hz (by
    have := congrArg Complex.im hc
    simpa using this)
  have hf : (0 : ℝ) < ((n - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hP : ‖∏ j ∈ range n, (z + j)‖ = ((n - 1).factorial : ℝ) := by
    rw [← Complex.sq_norm] at h
    exact (pow_left_inj₀ (norm_nonneg _) hf.le two_ne_zero).mp h
  rw [lnBetaC_re h1 h2 h3, CGamma.beta_nat_left hz hn, norm_div, Complex.norm_natCast, hP, div_self hf.ne', Real.log_one]

theorem unitQ_spec {n : ℕ} {u v : AzRat} (h : unitQ n u v = true) :
    Complex.normSq (∏ j ∈ range n, ((⟨((AzRat.toRat u : ℚ) : ℝ), ((AzRat.toRat v : ℚ) : ℝ)⟩ : ℂ) + j))
      = ((n - 1).factorial : ℝ) ^ 2 := by
  rw [← risingQ_spec, Complex.normSq_mk]
  have := congrArg (fun q => ((AzRat.toRat q : ℚ) : ℝ)) (of_decide_eq_true h)
  simp only [AzRat.toRat_mul, AzRat.toRat_add, AzRat.toRat_natCast] at this
  push_cast at this
  rw [sq]
  exact this.symm

theorem lnBetaUnitQ_spec {x y u v : AzRat} (hnr : ¬(((AzRat.toRat y : ℚ) : ℝ) = 0 ∧ ((AzRat.toRat v : ℚ) : ℝ) = 0))
    (h : lnBetaUnitQ x y u v = true) :
    (lnBetaC ⟨((AzRat.toRat x : ℚ) : ℝ), ((AzRat.toRat y : ℚ) : ℝ)⟩ ⟨((AzRat.toRat u : ℚ) : ℝ), ((AzRat.toRat v : ℚ) : ℝ)⟩).re
      = 0 := by
  unfold lnBetaUnitQ at h
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq] at h
  rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
  · have hy0 : ((AzRat.toRat y : ℚ) : ℝ) = 0 := (AzRat.toRat_eq_zero_iff y).mpr h1
    obtain ⟨hn, hx⟩ := isPosIntQ_spec h2
    have hv0 : ((AzRat.toRat v : ℚ) : ℝ) ≠ 0 := fun hc => hnr ⟨hy0, hc⟩
    have e : (⟨((AzRat.toRat x : ℚ) : ℝ), ((AzRat.toRat y : ℚ) : ℝ)⟩ : ℂ) = (x.num.toNat : ℂ) := by
      rw [hy0, hx]
      rfl
    rw [e]
    exact lnBetaC_unit hn (by simpa using hv0) (unitQ_spec h3)
  · have hv0 : ((AzRat.toRat v : ℚ) : ℝ) = 0 := (AzRat.toRat_eq_zero_iff v).mpr h1
    obtain ⟨hn, hu⟩ := isPosIntQ_spec h2
    have hy0 : ((AzRat.toRat y : ℚ) : ℝ) ≠ 0 := fun hc => hnr ⟨hc, hv0⟩
    have e : (⟨((AzRat.toRat u : ℚ) : ℝ), ((AzRat.toRat v : ℚ) : ℝ)⟩ : ℂ) = (u.num.toNat : ℂ) := by
      rw [hv0, hu]
      rfl
    rw [e, lnBetaC_comm]
    exact lnBetaC_unit hn (by simpa using hy0) (unitQ_spec h3)

theorem lnBetaUnit_spec {ar ai br bi : AzBigExpFloat} {a b c d : ℝ} (har : ar.toVal = some (a : EReal))
    (hai : ai.toVal = some (b : EReal)) (hbr : br.toVal = some (c : EReal)) (hbi : bi.toVal = some (d : EReal))
    (hnr : ¬(b = 0 ∧ d = 0)) (h : lnBetaUnit ar ai br bi = true) : (lnBetaC ⟨a, b⟩ ⟨c, d⟩).re = 0 := by
  unfold lnBetaUnit at h
  rw [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · next x y u v hx hy hu hv =>
    have ex := toRat_of_toAzRat? hx har
    have ey := toRat_of_toAzRat? hy hai
    have eu := toRat_of_toAzRat? hu hbr
    have ev := toRat_of_toAzRat? hv hbi
    have := lnBetaUnitQ_spec (x := x) (y := y) (u := u) (v := v) (by rw [ey, ev]; exact hnr) h
    rwa [ex, ey, eu, ev] at this
  · exact absurd h (by simp)

theorem axisK_spec {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal))
    (h : 0 < xv ∨ (xv < 0 ∧ ∀ k : ℤ, xv ≠ k)) : (axisK x).toInt = axisKv xv := by
  unfold axisK axisKv
  rcases h with hp | ⟨hn, hk⟩
  · rw [ite_eq_left ((lt_eq_true_iff toVal_zero_real hx).mpr hp), ite_eq_left hp]
    rfl
  · have hnl : ¬ lt zero x = true := fun hc => absurd ((lt_eq_true_iff toVal_zero_real hx).mp hc) (by linarith)
    rw [ite_eq_right hnl, ite_eq_right (by linarith), AzComplexBigExpFloat.floor_eq_trunc_sub_one hx hn (fun ⟨k, hk'⟩ => hk k hk')]

/-- A real number off the poles of `Γ` is no pole in the sense of the real function. -/
theorem not_pole_of_cases {x : ℝ} (h : 0 < x ∨ (x < 0 ∧ ∀ k : ℤ, x ≠ k)) : x ≠ 0 ∧ ¬(x < 0 ∧ ∃ k : ℤ, x = k) ∧ ¬(x ≤ 0 ∧ ∃ k : ℤ, x = k) := by
  rcases h with hp | ⟨hn, hk⟩
  · exact ⟨hp.ne', fun hc => by linarith [hc.1], fun hc => by linarith [hc.1]⟩
  · exact ⟨hn.ne, fun ⟨_, k, hk'⟩ => hk k hk', fun ⟨_, k, hk'⟩ => hk k hk'⟩

/-- The value of the real `ln |B|` off the poles. -/
theorem spec_lnAbsBeta_coe {x u : ℝ} (hx : 0 < x ∨ (x < 0 ∧ ∀ k : ℤ, x ≠ k)) (hu : 0 < u ∨ (u < 0 ∧ ∀ k : ℤ, u ≠ k))
    (hs : 0 < x + u ∨ (x + u < 0 ∧ ∀ k : ℤ, x + u ≠ k)) :
    Spec.lnAbsBeta (x : EReal) (u : EReal)
      = some ((Real.log |Real.Gamma x * Real.Gamma u / Real.Gamma (x + u)| : ℝ) : EReal) := by
  obtain ⟨a0, a1, -⟩ := not_pole_of_cases hx
  obtain ⟨b0, b1, -⟩ := not_pole_of_cases hu
  obtain ⟨-, -, s2⟩ := not_pole_of_cases hs
  unfold Spec.lnAbsBeta
  rw [Spec.beta_coe (fun h => h.elim a1 b1) (fun h => h.elim a0 b0), Option.map_some,
    Spec.lnAbsE_coe (beta_ne_zero a0 b0 a1 b1 s2)]

end AzBigExpFloat

namespace AzComplexBigExpFloat

open AzBigExpFloat Filter Topology

namespace CSpec

open Classical in
/-- `ln B` at finite arguments: undefined where `a` or `b` is a pole of `Γ`, `−∞` with no imaginary part where `a + b` is one. -/
noncomputable def lnBetaFin (z w : ℂ) : CVal :=
  if IsPole z ∨ IsPole w then (none, none)
  else if IsPole (z + w) then (some ⊥, none)
  else CVal.ofComplex (lnBetaC z w)

/-- **`ln B` on the values of complex floats**: `lnBetaFin` at finite arguments, undefined otherwise. -/
noncomputable def lnBeta (u v : CVal) : CVal := fin2 lnBetaFin u v

end CSpec

/-! ### The parts -/

/-- **A part of `ln B(a, b)`** is exact, or that of the real function, or that of the loop on enclosures that hold the value and
converge to it. -/
theorem lnBetaPart_cases (im : Bool) (a b : AzComplexBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    (∀ fuel, lnBetaPart im fuel a b p mode = roundVal p mode (partV im (CSpec.lnBeta (toCVal a) (toCVal b)))) ∨
    (partV im (CSpec.lnBeta (toCVal a) (toCVal b))
          = (a.re.toVal.bind fun x => b.re.toVal.bind fun y => Spec.lnAbsBeta x y) ∧
        ∀ fuel, lnBetaPart im fuel a b p mode = (AzBigExpFloat.lnAbsBetaPrecRoundFuel fuel a.re b.re p mode).1) ∨
    (∃ z : ℂ, partV im (CSpec.lnBeta (toCVal a) (toCVal b)) = some ((partC im z : ℝ) : EReal) ∧
        (∀ fuel, lnBetaPart im fuel a b p mode = boxLoop im (clbetaBox a.re a.im b.re b.im) fuel p mode) ∧
        (∀ w q, 64 ≤ w → clbetaBox a.re a.im b.re b.im w = some q → IsC q z) ∧
        ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
          ∀ᶠ w in atTop, clbetaBox a.re a.im b.re b.im w = some (Q w) ∧ CW (Q w) z (ε w)) := by
  unfold CSpec.lnBeta
  by_cases hfin : (a.isFinite && b.isFinite) = true
  swap
  · left
    intro fuel
    have hf' : (a.isFinite && b.isFinite) = false := Bool.eq_false_iff.mpr hfin
    have e : lnBetaPart im fuel a b p mode = (AzBigExpFloat.nan, Ordering.eq) := by
      unfold lnBetaPart
      rw [ite_eq_left (by rw [hf']; rfl)]
    rw [e, fin2_of_not_finite _ hf']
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
  rw [hcva, hcvb, CSpec.fin2_coe]
  have hpa : (a.im.isZero && isPoleF a.re) = true ↔ CSpec.IsPole ⟨x, y⟩ := by
    rw [Bool.and_eq_true, isZero_iff_coe hy, isPoleF_iff hx]
    rfl
  have hpb : (b.im.isZero && isPoleF b.re) = true ↔ CSpec.IsPole ⟨u, v⟩ := by
    rw [Bool.and_eq_true, isZero_iff_coe hv, isPoleF_iff hu]
    rfl
  have hps : (isZeroSum [a.im, b.im] && isPoleSum a.re b.re) = true ↔ CSpec.IsPole (⟨x, y⟩ + ⟨u, v⟩) := by
    rw [Bool.and_eq_true, isZeroSum_iff (listV_pair hy hv), isPoleSum_iff hx hu]
    rfl
  by_cases hpole : ((a.im.isZero && isPoleF a.re) || (b.im.isZero && isPoleF b.re)) = true
  · left
    intro fuel
    have e : lnBetaPart im fuel a b p mode = (AzBigExpFloat.nan, Ordering.eq) := by
      unfold lnBetaPart
      rw [hfin0, ite_eq_right (by simp), ite_eq_left hpole]
    have e2 : CSpec.lnBetaFin ⟨x, y⟩ ⟨u, v⟩ = (none, none) := by
      unfold CSpec.lnBetaFin
      rw [Bool.or_eq_true, hpa, hpb] at hpole
      rw [ite_eq_left hpole]
    rw [e, e2]
    cases im <;> rfl
  have hnp : ¬(CSpec.IsPole ⟨x, y⟩ ∨ CSpec.IsPole ⟨u, v⟩) := fun hc => hpole (by rw [Bool.or_eq_true, hpa, hpb]; exact hc)
  by_cases hsum : (isZeroSum [a.im, b.im] && isPoleSum a.re b.re) = true
  · left
    intro fuel
    have e : lnBetaPart im fuel a b p mode = if im = true then (AzBigExpFloat.nan, Ordering.eq) else (.infinity false, .eq) := by
      unfold lnBetaPart
      rw [hfin0, ite_eq_right (by simp), ite_eq_right hpole, ite_eq_left hsum]
    have e2 : CSpec.lnBetaFin ⟨x, y⟩ ⟨u, v⟩ = (some ⊥, none) := by
      unfold CSpec.lnBetaFin
      rw [ite_eq_right hnp, ite_eq_left (hps.mp hsum)]
    rw [e, e2]
    cases im
    · simp [partV]
    · simp [partV]
  set L : ℂ := lnBetaC ⟨x, y⟩ ⟨u, v⟩ with hL
  have hval : CSpec.lnBetaFin ⟨x, y⟩ ⟨u, v⟩ = CVal.ofComplex L := by
    unfold CSpec.lnBetaFin
    rw [ite_eq_right hnp, ite_eq_right (fun hc => hsum (hps.mpr hc))]
  rw [hval]
  have hpart : partV im (CVal.ofComplex L) = some ((partC im L : ℝ) : EReal) := by cases im <;> rfl
  rw [not_or] at hnp
  have c1 : y = 0 → 0 < x ∨ (x < 0 ∧ ∀ k : ℤ, x ≠ k) := fun h0 => nonpole_cases fun hc => hnp.1 ⟨h0, hc⟩
  have c2 : v = 0 → 0 < u ∨ (u < 0 ∧ ∀ k : ℤ, u ≠ k) := fun h0 => nonpole_cases fun hc => hnp.2 ⟨h0, hc⟩
  have c3 : y + v = 0 → 0 < x + u ∨ (x + u < 0 ∧ ∀ k : ℤ, x + u ≠ k) := fun h0 => nonpole_cases fun hc => hsum (by
    rw [Bool.and_eq_true, isZeroSum_iff (listV_pair hy hv), isPoleSum_iff hx hu]
    exact ⟨h0, hc⟩)
  by_cases haxis : (a.im.isZero && b.im.isZero) = true
  · have haxis' := haxis
    rw [Bool.and_eq_true, isZero_iff_coe hy, isZero_iff_coe hv] at haxis'
    obtain ⟨hy0, hv0⟩ := haxis'
    have k1 := c1 hy0
    have k2 := c2 hv0
    have k3 := c3 (by rw [hy0, hv0, add_zero])
    have hLr : L = ⟨Real.log |Real.Gamma x * Real.Gamma u / Real.Gamma (x + u)|,
        Real.pi * ((axisKv x + axisKv u - axisKv (x + u) : ℤ) : ℝ)⟩ := by
      rw [hL, hy0, hv0]
      exact lnBetaC_axis k1 k2 k3
    cases im
    · right
      left
      refine ⟨?_, fun fuel => ?_⟩
      · rw [hpart, hx, hu, Option.bind_some, Option.bind_some, spec_lnAbsBeta_coe k1 k2 k3, hLr]
        rfl
      · unfold lnBetaPart
        rw [hfin0, ite_eq_right (by simp), ite_eq_right hpole, ite_eq_right hsum, ite_eq_left haxis, ite_eq_right (by simp)]
    · left
      intro fuel
      have e : lnBetaPart true fuel a b p mode
          = piIntPrecRound (axisK a.re + axisK b.re - axisKSum a.re b.re) p mode := by
        unfold lnBetaPart
        rw [hfin0, ite_eq_right (by simp), ite_eq_right hpole, ite_eq_right hsum, ite_eq_left haxis, ite_eq_left rfl]
      rw [e, hpart, piIntPrecRound_eq, AzInt.toInt_sub, AzInt.toInt_add, axisK_spec hx k1, axisK_spec hu k2, (show _ = axisKv (x + u) from axisKSum_spec hx hu k3), hLr]
      rfl
  have hnr : ¬(y = 0 ∧ v = 0) := fun hc => haxis (by
    rw [Bool.and_eq_true, isZero_iff_coe hy, isZero_iff_coe hv]
    exact hc)
  by_cases hconj : (im && isZeroSum [a.im, b.im] && !lt a.re b.re && !lt b.re a.re) = true
  · left
    intro fuel
    have e : lnBetaPart im fuel a b p mode = piIntPrecRound (-axisKSum a.re b.re) p mode := by
      unfold lnBetaPart
      rw [hfin0, ite_eq_right (by simp), ite_eq_right hpole, ite_eq_right hsum, ite_eq_right haxis, ite_eq_left hconj]
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, isZeroSum_iff (listV_pair hy hv), Bool.not_eq_true', Bool.not_eq_true'] at hconj
    obtain ⟨⟨⟨him, hs0⟩, hl1⟩, hl2⟩ := hconj
    subst him
    have hxu : u = x := by
      have a1 : ¬ x < u := fun hc => by
        rw [(lt_eq_true_iff hx hu).mpr hc] at hl1
        exact Bool.noConfusion hl1
      have a2 : ¬ u < x := fun hc => by
        rw [(lt_eq_true_iff hu hx).mpr hc] at hl2
        exact Bool.noConfusion hl2
      linarith [not_lt.mp a1, not_lt.mp a2]
    have hvy : v = -y := by linarith
    have hy0 : y ≠ 0 := fun hc => hnr ⟨hc, by rw [hvy, hc, neg_zero]⟩
    have k3 := c3 hs0
    have hLi : partC true L = Real.pi * ((-axisKv (x + u) : ℤ) : ℝ) := by
      rw [hL, hvy, hxu]
      rw [hxu] at k3
      simpa [partC] using lnBetaC_conj_im hy0 k3
    rw [e, hpart, piIntPrecRound_eq, AzInt.toInt_neg, (show _ = axisKv (x + u) from axisKSum_spec hx hu k3), hLi]
  by_cases hunit : (!im && lnBetaUnit a.re a.im b.re b.im) = true
  · left
    intro fuel
    have e : lnBetaPart im fuel a b p mode = (AzBigExpFloat.zero, Ordering.eq) := by
      unfold lnBetaPart
      rw [hfin0, ite_eq_right (by simp), ite_eq_right hpole, ite_eq_right hsum, ite_eq_right haxis, ite_eq_right hconj,
        ite_eq_left hunit]
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hunit
    obtain ⟨him, hun⟩ := hunit
    subst him
    have e2 : partC false L = 0 := by
      simpa [partC] using lnBetaUnit_spec hx hy hu hv hnr hun
    rw [e, hpart, e2, EReal.coe_zero, roundVal_zero]
  cases hG : lnBetaGap? im a.re a.im b.re b.im p mode with
  | some r =>
    left
    intro fuel
    have e : lnBetaPart im fuel a b p mode = r := by
      unfold lnBetaPart
      rw [hfin0, ite_eq_right (by simp), ite_eq_right hpole, ite_eq_right hsum, ite_eq_right haxis, ite_eq_right hconj,
        ite_eq_right hunit, hG, tryOr_some]
    rw [e, hpart]
    unfold lnBetaGap? at hG
    split at hG
    · exact boxAttempt_eq (fun w q hw hq => clbetaSum_spec hx hy hu hv c1 c2 c3 hw hq) hG
    · cases hG
  | none =>
  right
  right
  refine ⟨L, hpart, fun fuel => ?_, fun w q hw hq => clbetaBox_spec hx hy hu hv c1 c2 c3 hw hq, clbetaBox_conv hx hy hu hv c1 c2 c3⟩
  unfold lnBetaPart
  rw [hfin0, ite_eq_right (by simp), ite_eq_right hpole, ite_eq_right hsum, ite_eq_right haxis, ite_eq_right hconj,
    ite_eq_right hunit, hG, tryOr_none]

/-- **A part of `ln B(a, b)` is the correctly rounded part of `CSpec.lnBeta`, or `NaN` if the fuel runs out.** -/
theorem lnBetaPart_eq_or (im : Bool) (fuel : ℕ) (a b : AzComplexBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnBetaPart im fuel a b p mode = roundVal p mode (partV im (CSpec.lnBeta (toCVal a) (toCVal b))) ∨
      lnBetaPart im fuel a b p mode = (AzBigExpFloat.nan, Ordering.eq) := by
  rcases lnBetaPart_cases im a b p mode with h | ⟨hV, h⟩ | ⟨z, hV, h, hbox, -⟩
  · exact Or.inl (h fuel)
  · rw [hV, h fuel]
    exact AzBigExpFloat.lnAbsBetaPrecRoundFuel_zivSpec.sound fuel (a.re, b.re) p mode
  · rw [hV, h fuel]
    exact boxLoop_eq_or im fuel hbox p mode

/-- **Enough fuel gives the correctly rounded part of `ln B(a, b)`**, unless the exact part is a rounding boundary. -/
theorem lnBetaPart_complete (im : Bool) (a b : AzComplexBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hB : ∀ t : ℝ, partV im (CSpec.lnBeta (toCVal a) (toCVal b)) = some (t : EReal) → ((t : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel →
      lnBetaPart im fuel a b p mode = roundVal p mode (partV im (CSpec.lnBeta (toCVal a) (toCVal b))) := by
  rcases lnBetaPart_cases im a b p mode with h | ⟨hV, h⟩ | ⟨z, hV, h, hbox, hconv⟩
  · exact ⟨0, fun fuel _ => h fuel⟩
  · rw [hV] at hB ⊢
    obtain ⟨F, hF⟩ := AzBigExpFloat.lnAbsBetaPrecRoundFuel_zivSpec.complete (a.re, b.re) p mode hB
    exact ⟨F, fun fuel hfuel => by rw [h fuel]; exact hF fuel hfuel⟩
  · obtain ⟨F, hF⟩ := boxLoop_complete im hbox hconv p mode (hB _ hV)
    exact ⟨F, fun fuel hfuel => by rw [h fuel, hV]; exact hF fuel hfuel⟩

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem lnBetaPrecRoundFuel_eq (fuel : ℕ × ℕ) (a b : AzComplexBigExpFloat) :
    lnBetaPrecRoundFuel fuel a b pRe pIm mRe mIm
      = pair (lnBetaPart false fuel.1 a b pRe mRe) (lnBetaPart true fuel.2 a b pIm mIm) := by
  unfold lnBetaPrecRoundFuel
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]

/-- **`ln B(a, b)` with explicit fuel**: each part is the correctly rounded part of `CSpec.lnBeta`, or `NaN` if its fuel runs out. -/
theorem lnBetaPrecRoundFuel_eq_or (fuel : ℕ × ℕ) (a b : AzComplexBigExpFloat) :
    (((lnBetaPrecRoundFuel fuel a b pRe pIm mRe mIm).1.re, (lnBetaPrecRoundFuel fuel a b pRe pIm mRe mIm).2.1)
        = roundVal pRe mRe (CSpec.lnBeta (toCVal a) (toCVal b)).1 ∨
      ((lnBetaPrecRoundFuel fuel a b pRe pIm mRe mIm).1.re, (lnBetaPrecRoundFuel fuel a b pRe pIm mRe mIm).2.1)
        = (AzBigExpFloat.nan, Ordering.eq)) ∧
    (((lnBetaPrecRoundFuel fuel a b pRe pIm mRe mIm).1.im, (lnBetaPrecRoundFuel fuel a b pRe pIm mRe mIm).2.2)
        = roundVal pIm mIm (CSpec.lnBeta (toCVal a) (toCVal b)).2 ∨
      ((lnBetaPrecRoundFuel fuel a b pRe pIm mRe mIm).1.im, (lnBetaPrecRoundFuel fuel a b pRe pIm mRe mIm).2.2)
        = (AzBigExpFloat.nan, Ordering.eq)) := by
  rw [lnBetaPrecRoundFuel_eq]
  exact ⟨lnBetaPart_eq_or false fuel.1 a b pRe mRe, lnBetaPart_eq_or true fuel.2 a b pIm mIm⟩

/-- **`ln B(a, b)`**: each part is the correctly rounded part of `CSpec.lnBeta`, or `NaN` if its fuel runs out. -/
theorem lnBetaPrecRound_eq_or (a b : AzComplexBigExpFloat) :
    (((lnBetaPrecRound a b pRe pIm mRe mIm).1.re, (lnBetaPrecRound a b pRe pIm mRe mIm).2.1)
        = roundVal pRe mRe (CSpec.lnBeta (toCVal a) (toCVal b)).1 ∨
      ((lnBetaPrecRound a b pRe pIm mRe mIm).1.re, (lnBetaPrecRound a b pRe pIm mRe mIm).2.1)
        = (AzBigExpFloat.nan, Ordering.eq)) ∧
    (((lnBetaPrecRound a b pRe pIm mRe mIm).1.im, (lnBetaPrecRound a b pRe pIm mRe mIm).2.2)
        = roundVal pIm mIm (CSpec.lnBeta (toCVal a) (toCVal b)).2 ∨
      ((lnBetaPrecRound a b pRe pIm mRe mIm).1.im, (lnBetaPrecRound a b pRe pIm mRe mIm).2.2)
        = (AzBigExpFloat.nan, Ordering.eq)) :=
  lnBetaPrecRoundFuel_eq_or pRe pIm mRe mIm _ a b

/-- **Enough fuel gives the correctly rounded `ln B(a, b)`**, unless a part of the exact value is a rounding boundary. -/
theorem lnBetaPrecRoundFuel_complete (a b : AzComplexBigExpFloat)
    (h1 : ∀ t : ℝ, (CSpec.lnBeta (toCVal a) (toCVal b)).1 = some (t : EReal) → ((t : ℝ) : EReal) ∉ floatSet (pRe + 1))
    (h2 : ∀ t : ℝ, (CSpec.lnBeta (toCVal a) (toCVal b)).2 = some (t : EReal) → ((t : ℝ) : EReal) ∉ floatSet (pIm + 1)) :
    ∃ F : ℕ × ℕ, ∀ fuel : ℕ × ℕ, F.1 ≤ fuel.1 → F.2 ≤ fuel.2 →
      lnBetaPrecRoundFuel fuel a b pRe pIm mRe mIm = liftC₂ CSpec.lnBeta a b pRe pIm mRe mIm := by
  obtain ⟨F1, hF1⟩ := lnBetaPart_complete false a b pRe mRe h1
  obtain ⟨F2, hF2⟩ := lnBetaPart_complete true a b pIm mIm h2
  refine ⟨(F1, F2), fun fuel f1 f2 => ?_⟩
  rw [lnBetaPrecRoundFuel_eq, hF1 fuel.1 f1, hF2 fuel.2 f2]
  rfl

end

/-- **`ln |B(a, b)|` with explicit fuel** is the correctly rounded real part of `CSpec.lnBeta`, or `NaN` if the fuel runs out. -/
theorem lnAbsBetaPrecRoundFuel_eq_or (fuel : ℕ) (a b : AzComplexBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnAbsBetaPrecRoundFuel fuel a b p mode = roundVal p mode (CSpec.lnBeta (toCVal a) (toCVal b)).1 ∨
      lnAbsBetaPrecRoundFuel fuel a b p mode = (AzBigExpFloat.nan, Ordering.eq) := by
  unfold lnAbsBetaPrecRoundFuel
  rw [ite_eq_right (NeZero.ne p)]
  exact lnBetaPart_eq_or false fuel a b p mode

/-- **Enough fuel gives the correctly rounded `ln |B(a, b)|`**, unless it is a rounding boundary. -/
theorem lnAbsBetaPrecRoundFuel_complete (a b : AzComplexBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (h : ∀ t : ℝ, (CSpec.lnBeta (toCVal a) (toCVal b)).1 = some (t : EReal) → ((t : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel → lnAbsBetaPrecRoundFuel fuel a b p mode = roundVal p mode (CSpec.lnBeta (toCVal a) (toCVal b)).1 := by
  obtain ⟨F, hF⟩ := lnBetaPart_complete false a b p mode h
  refine ⟨F, fun fuel hfuel => ?_⟩
  unfold lnAbsBetaPrecRoundFuel
  rw [ite_eq_right (NeZero.ne p)]
  exact hF fuel hfuel

end AzComplexBigExpFloat

end Azurite
