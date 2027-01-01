/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.PowReal
public import Azurite.AzComplexBigExpFloat.Equiv.Polar

@[expose] public section

/-!
# `z ^ w` for finite floats `z ≠ 0` and `w` with a nonzero imaginary part

`cpowNonrealPart sn a b u v` is the real part (the imaginary part for `sn`) of `(a + bi) ^ (u + vi)` for finite
floats with `a + bi ≠ 0` and `v ≠ 0`, correctly rounded (`cpowNonrealPart_eq`).

* `1 ^ w = 1`.
* For `z = −1`, `i`, `−i`, which are the only other floats with `|z| = 1` (`dyadic_unit`), the angle of `z ^ w` is
  `uθ = 2π k u / 4` with `k = 2`, `1`, `−1`, and the part is exactly `0` if the cosine or sine of it is.
* Every other part is irrational, by Schanuel's conjecture, and the certified loop of `PowLoop.lean` ends.
-/

namespace Azurite.AzBigExpFloat

/-! ### Dyadic numbers on the unit circle -/

theorem int_unit (k : ℕ) : ∀ x y : ℤ, x * x + y * y = 4 ^ k →
    ((x = 2 ^ k ∨ x = -2 ^ k) ∧ y = 0) ∨ (x = 0 ∧ (y = 2 ^ k ∨ y = -2 ^ k)) := by
  induction k with
  | zero =>
    intro x y h
    rw [pow_zero] at h ⊢
    have hx : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg y]
    have hy : -1 ≤ y ∧ y ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg x]
    obtain ⟨x1, x2⟩ := hx
    obtain ⟨y1, y2⟩ := hy
    interval_cases x <;> interval_cases y <;> simp_all
  | succ k ih =>
    intro x y h
    -- both numbers are even, since a sum of two squares that is divisible by `4` has even terms
    have h4 : (x * x + y * y) % 4 = 0 := by rw [h, pow_succ]; omega
    have hsq : ∀ t : ℤ, (t % 2 = 0 ∧ t * t % 4 = 0) ∨ (t % 2 = 1 ∧ t * t % 4 = 1) := fun t => by
      rcases Int.emod_two_eq_zero_or_one t with ht | ht
      · obtain ⟨s, rfl⟩ : ∃ s, t = 2 * s := ⟨t / 2, by omega⟩
        exact Or.inl ⟨ht, by rw [show 2 * s * (2 * s) = 4 * (s * s) by ring]; omega⟩
      · obtain ⟨s, rfl⟩ : ∃ s, t = 2 * s + 1 := ⟨t / 2, by omega⟩
        exact Or.inr ⟨ht, by rw [show (2 * s + 1) * (2 * s + 1) = 4 * (s * s + s) + 1 by ring]; omega⟩
    have hx := hsq x
    have hy := hsq y
    obtain ⟨r, rfl⟩ : ∃ r, x = 2 * r := ⟨x / 2, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ s, y = 2 * s := ⟨y / 2, by omega⟩
    have := ih r s (by rw [pow_succ] at h; nlinarith)
    simp only [pow_succ]
    omega

theorem exists_int_div_two_pow {x : AzBigExpFloat} (hx : x.isFinite = true) :
    ∃ j : ℕ, ∀ i, j ≤ i → ∃ n : ℤ, fval x = (n : ℝ) / 2 ^ i := by
  cases x with
  | nan => simp [isFinite] at hx
  | infinity s => simp [isFinite] at hx
  | zero => exact ⟨0, fun i _ => ⟨0, by rw [show fval .zero = 0 from rfl]; simp⟩⟩
  | finite s e q m hv =>
    refine ⟨(-(e.toInt - m.size)).toNat, fun i hi =>
      ⟨(if s then 1 else -1) * m.toNat * 2 ^ (e.toInt - m.size + i).toNat, ?_⟩⟩
    have h2 : (2 : ℝ) ^ (e.toInt - m.size + i).toNat = (2 : ℝ) ^ (e.toInt - m.size) * 2 ^ i := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
      congr 1
      omega
    show finiteVal s e m = _
    unfold finiteVal
    push_cast
    rw [h2, eq_div_iff (by positivity)]
    ring

/-- A dyadic number of absolute value `1` is `1`, `−1`, `i` or `−i`. -/
theorem dyadic_unit {a b : AzBigExpFloat} (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h : fval a * fval a + fval b * fval b = 1) :
    ((fval a = 1 ∨ fval a = -1) ∧ fval b = 0) ∨ (fval a = 0 ∧ (fval b = 1 ∨ fval b = -1)) := by
  obtain ⟨j1, h1⟩ := exists_int_div_two_pow ha
  obtain ⟨j2, h2⟩ := exists_int_div_two_pow hb
  obtain ⟨x, hx⟩ := h1 (max j1 j2) (le_max_left _ _)
  obtain ⟨y, hy⟩ := h2 (max j1 j2) (le_max_right _ _)
  set k := max j1 j2
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have hi : x * x + y * y = 4 ^ k := by
    have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
    have : (x : ℝ) * x + y * y = 4 ^ k := by
      rw [hx, hy] at h
      field_simp at h
      rw [h4]; nlinarith
    exact_mod_cast this
  rw [hx, hy]
  rcases int_unit k x y hi with ⟨h | h, h'⟩ | ⟨h, h' | h'⟩ <;> rw [h, h'] <;> push_cast <;>
    simp [hp.ne']

/-! ### The parts -/

theorem isZero_iff_fval {x : AzBigExpFloat} (hx : x.isFinite = true) : x.isZero = true ↔ fval x = 0 := by
  constructor
  · intro h; cases x <;> simp_all [isZero]; rfl
  · intro h
    have := eq_zero_of_toVal_eq_zero (x := x) (by rw [toVal_of_isFinite hx, h])
    rw [this]; rfl

/-- `k u` for a unit `z = e^(2π i k / 4)` other than `1`: the angle of `z ^ u` in quarter turns. -/
def unitAngle (a b u : AzBigExpFloat) : AzBigExpFloat :=
  if b.isZero then u <<< AzInt.ofInt 1 else if a.isZero then (if b.isPositive then u else -u) else .nan

/-- Is `a + bi` one of `−1`, `i`, `−i`? -/
def isUnitNotOne (a b : AzBigExpFloat) : Bool :=
  (eqIEEE a (-one) && b.isZero) || (a.isZero && (eqIEEE b one || eqIEEE b (-one)))

/-- Is the cosine of `x` quarter turns, or the sine for `sn`, exactly `0`? -/
def quarterTurnIsZero (sn : Bool) (x : AzBigExpFloat) : Bool :=
  (AzComplexBigExpFloat.fromPolarPart (some 4) sn one x 2 .Nearest).1.isZero

theorem quarterTurnIsZero_iff (sn : Bool) {x : AzBigExpFloat} (hx : x.isFinite = true) :
    quarterTurnIsZero sn x = true ↔ cosSin sn (Real.pi / 2 * fval x) = 0 := by
  have hang : AzComplexBigExpFloat.CSpec.angle (some 4) x.toVal = some (Real.pi / 2 * fval x) := by
    rw [toVal_of_isFinite hx]
    unfold AzComplexBigExpFloat.CSpec.angle AzComplexBigExpFloat.CSpec.toRadians
    rw [Option.bind_some, ite_eq_right (by simp), EReal.toReal_coe]
    congr 1
    show 2 * Real.pi * fval x / ((4 : ℕ) : ℝ) = _
    push_cast; ring
  unfold quarterTurnIsZero
  rw [AzComplexBigExpFloat.fromPolarPart_eq, hang, AzComplexBigExpFloat.polarPartSpec_some,
    AzComplexBigExpFloat.mulTrig_one]
  change _ ↔ (if sn then _ else _) = _
  generalize (if sn then Real.sin (Real.pi / 2 * fval x) else Real.cos (Real.pi / 2 * fval x)) = c
  obtain ⟨w, hw, h1⟩ := roundVal_nearest_abs 2 c
  rw [isZero_iff_fval (isFinite_of_toVal_coe hw), fval_of_toVal_coe hw]
  constructor
  · intro h
    rw [h, zero_sub, abs_neg] at h1
    exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg c))
  · intro h
    rw [h, abs_zero, sub_zero, mul_zero, zero_mul] at h1
    exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg w))

section

variable {a b u v : AzBigExpFloat}

theorem isUnitNotOne_iff (ha : a.isFinite = true) (hb : b.isFinite = true) : isUnitNotOne a b = true
    ↔ (fval a = -1 ∧ fval b = 0) ∨ (fval a = 0 ∧ (fval b = 1 ∨ fval b = -1)) := by
  have h : ∀ {x y : AzBigExpFloat} {r : ℝ}, x.isFinite = true → y.toVal = some (r : EReal) →
      (eqIEEE x y = true ↔ fval x = r) := fun {x y r} hx hy => by
    rw [eqIEEE_iff]
    constructor
    · rintro ⟨w, h1, h2⟩
      rw [toVal_of_isFinite hx] at h1
      rw [hy] at h2
      exact_mod_cast (Option.some.inj h1).trans (Option.some.inj h2).symm
    · intro h; exact ⟨_, toVal_of_isFinite hx, by rw [hy, h]⟩
  unfold isUnitNotOne
  simp only [Bool.or_eq_true, Bool.and_eq_true, h ha (toVal_neg_of_coe toVal_one'), h hb toVal_one',
    h hb (toVal_neg_of_coe toVal_one'), isZero_iff_fval ha, isZero_iff_fval hb]

/-- The value of a part at a unit other than `1`. -/
theorem partOf_unit (sn : Bool) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hu : u.isFinite = true) (hU : isUnitNotOne a b = true) (v : ℝ) :
    (unitAngle a b u).isFinite = true ∧ ∃ θ : ℝ,
      partOf sn ((⟨fval a, fval b⟩ : ℂ) ^ (⟨fval u, v⟩ : ℂ))
        = Real.exp θ * cosSin sn (Real.pi / 2 * fval (unitAngle a b u)) := by
  have hu2 := toVal_shiftLeft_of_toVal (toVal_of_isFinite hu) (AzInt.ofInt 1)
  rw [AzInt.toInt_ofInt, zpow_one] at hu2
  have hun := toVal_neg_of_coe (toVal_of_isFinite hu)
  have hpb := toVal_sign_of_isPositive (toVal_of_isFinite hb)
  have key : ∀ (z : ℂ) (k : ℝ), z ≠ 0 → ‖z‖ = 1 → Complex.arg z = Real.pi / 2 * k →
      partOf sn (z ^ (⟨fval u, v⟩ : ℂ))
        = Real.exp (-(Complex.arg z * v)) * cosSin sn (Real.pi / 2 * (fval u * k)) := fun z k h0 h1 h2 => by
    rw [Complex.cpow_def_of_ne_zero h0]
    unfold partOf cosSin
    rw [Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im, Complex.log_re, Complex.log_im, h1,
      Real.log_one, zero_mul, zero_mul, zero_sub, zero_add, h2,
      show Real.pi / 2 * k * fval u = Real.pi / 2 * (fval u * k) by ring]
    cases sn <;> rfl
  unfold unitAngle
  rcases (isUnitNotOne_iff ha hb).mp hU with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
  · have e : (⟨fval a, fval b⟩ : ℂ) = -1 := by apply Complex.ext <;> simp [h1, h2]
    rw [ite_eq_left ((isZero_iff_fval hb).mpr h2), e, fval_of_toVal_coe hu2]
    exact ⟨isFinite_of_toVal_coe hu2, _, key _ 2 (by simp) (by simp) (by rw [Complex.arg_neg_one]; ring)⟩
  · have e : (⟨fval a, fval b⟩ : ℂ) = Complex.I := by apply Complex.ext <;> simp [h1, h2]
    have hb0 : ¬ b.isZero = true := fun h => by rw [(isZero_iff_fval hb).mp h] at h2; norm_num at h2
    have hbp : b.isPositive = true := by
      by_contra h; have := hpb.2 (by simpa using h); rw [h2] at this; norm_num at this
    rw [ite_eq_right hb0, ite_eq_left ((isZero_iff_fval ha).mpr h1), ite_eq_left hbp, e]
    refine ⟨hu, -(Complex.arg Complex.I * v), ?_⟩
    have := key Complex.I 1 Complex.I_ne_zero Complex.norm_I (by rw [Complex.arg_I, mul_one])
    rwa [mul_one] at this
  · have e : (⟨fval a, fval b⟩ : ℂ) = -Complex.I := by apply Complex.ext <;> simp [h1, h2]
    have hb0 : ¬ b.isZero = true := fun h => by rw [(isZero_iff_fval hb).mp h] at h2; norm_num at h2
    have hbp : ¬ b.isPositive = true := fun h => by have := hpb.1 h; rw [h2] at this; norm_num at this
    rw [ite_eq_right hb0, ite_eq_left ((isZero_iff_fval ha).mpr h1), ite_eq_right hbp, e,
      fval_of_toVal_coe hun]
    refine ⟨isFinite_of_toVal_coe hun, -(Complex.arg (-Complex.I) * v), ?_⟩
    have := key (-Complex.I) (-1) (by simp) (by simp) (by rw [Complex.arg_neg_I]; ring)
    rwa [mul_neg_one] at this

/-- A part of `z ^ w` is irrational for floats `z ≠ 0, 1` and `w` that is not real, unless `z` is a unit and the
cosine or sine is `0`. -/
theorem irrational_cpow_float (sn : Bool) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hu : u.isFinite = true) (hv : v.isNormal = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0)
    (h1 : ¬ (fval a = 1 ∧ fval b = 0))
    (hz : (isUnitNotOne a b && quarterTurnIsZero sn (unitAngle a b u)) = false) :
    Irrational (partOf sn ((⟨fval a, fval b⟩ : ℂ) ^ (⟨fval u, fval v⟩ : ℂ))) := by
  have hv0 := fval_normal_ne_zero hv
  by_cases hU : isUnitNotOne a b = true
  · obtain ⟨hf, θ, hθ⟩ := partOf_unit sn ha hb hu hU (fval v)
    rw [hU, Bool.true_and] at hz
    have hne : partOf sn ((⟨fval a, fval b⟩ : ℂ) ^ (⟨fval u, fval v⟩ : ℂ)) ≠ 0 := by
      rw [hθ]
      refine mul_ne_zero (Real.exp_pos θ).ne' fun h => ?_
      rw [(quarterTurnIsZero_iff sn hf).mpr h] at hz
      exact absurd hz (by simp)
    have hU' := (isUnitNotOne_iff ha hb).mp hU
    obtain ⟨qa, ea⟩ := exists_rat_fval ha
    obtain ⟨qb, eb⟩ := exists_rat_fval hb
    obtain ⟨qu, eu⟩ := exists_rat_fval hu
    obtain ⟨qv, ev⟩ := exists_rat_fval ((isNormal_iff_isFinite_ne_zero v).mp hv).1
    have hn : fval a * fval a + fval b * fval b = 1 := by
      rcases hU' with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ <;> rw [h1, h2] <;> norm_num
    have ha1 : fval a ≠ 1 := by rcases hU' with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> norm_num
    rw [ea, eb, eu, ev] at hne ⊢
    rw [ea, eb] at hn
    rw [ea] at ha1
    rw [ev] at hv0
    exact irrational_cpow_part_unit sn (by exact_mod_cast hn) (by exact_mod_cast ha1)
      (by exact_mod_cast hv0) hne
  · have hn : fval a * fval a + fval b * fval b ≠ 1 := fun h => by
      rcases dyadic_unit ha hb h with ⟨h2 | h2, h3⟩ | h2
      · exact h1 ⟨h2, h3⟩
      · exact hU ((isUnitNotOne_iff ha hb).mpr (Or.inl ⟨h2, h3⟩))
      · exact hU ((isUnitNotOne_iff ha hb).mpr (Or.inr h2))
    have hz0 : (⟨fval a, fval b⟩ : ℂ) ≠ 0 := fun hz => by
      rcases h0 with h | h
      · exact h (congrArg Complex.re hz)
      · exact h (congrArg Complex.im hz)
    obtain ⟨qa, ea⟩ := exists_rat_fval ha
    obtain ⟨qb, eb⟩ := exists_rat_fval hb
    obtain ⟨qu, eu⟩ := exists_rat_fval hu
    obtain ⟨qv, ev⟩ := exists_rat_fval ((isNormal_iff_isFinite_ne_zero v).mp hv).1
    rw [ea, eb] at hz0 hn
    rw [ev] at hv0
    rw [ea, eb, eu, ev]
    exact irrational_cpow_part sn hz0 (by exact_mod_cast hn) (by exact_mod_cast hv0)

/-- A part of `(a + bi) ^ (u + vi)` for finite floats with `a + bi ≠ 0` and `v ≠ 0`, rounded to precision `p` with
`mode`, and the comparison with the exact value. -/
def cpowNonrealPart (sn : Bool) (a b u v : AzBigExpFloat) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hu : u.isFinite = true) (hv : v.isNormal = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if h1 : (eqIEEE a one && b.isZero) = true then (if sn then (zero, .eq) else setPrecRound one p mode)
  else if hz : (isUnitNotOne a b && quarterTurnIsZero sn (unitAngle a b u)) = true then (zero, .eq)
  else cpowPartPrecRound sn a b u v
    (altFirst p mode (axisGenAlt sn p a b u v)
      (if hu0 : u.isNormal = true then realAlt sn a b u v ha hb hu0 h0 p else fun _ => none)) ha hb h0 hu ((isNormal_iff_isFinite_ne_zero v).mp hv).1
    (irrational_cpow_float sn ha hb hu hv h0 (fun h => h1 (by
      rw [Bool.and_eq_true]
      exact ⟨(eqIEEE_iff _ _).mpr ⟨_, by rw [toVal_of_isFinite ha, h.1], toVal_one'⟩,
        (isZero_iff_fval hb).mpr h.2⟩)) (by simpa using hz)) p mode

/-- **A part of `z ^ w` is correctly rounded** for finite floats `z ≠ 0` and `w` that is not real. -/
theorem cpowNonrealPart_eq (sn : Bool) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hu : u.isFinite = true) (hv : v.isNormal = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : cpowNonrealPart sn a b u v ha hb hu hv h0 p mode
      = roundVal p mode (some ((partOf sn
        ((⟨fval a, fval b⟩ : ℂ) ^ (⟨fval u, fval v⟩ : ℂ)) : ℝ) : EReal)) := by
  unfold cpowNonrealPart
  split_ifs with h1 hsn hz hu0
  · rw [Bool.and_eq_true] at h1
    have e : (⟨fval a, fval b⟩ : ℂ) = 1 := by
      obtain ⟨w, h2, h3⟩ := (eqIEEE_iff _ _).mp h1.1
      rw [toVal_of_isFinite ha] at h2
      rw [toVal_one'] at h3
      have : fval a = 1 := by exact_mod_cast (Option.some.inj h2).trans (Option.some.inj h3).symm
      apply Complex.ext <;> simp [this, (isZero_iff_fval hb).mp h1.2]
    rw [e, Complex.one_cpow, partOf, ite_eq_left hsn, Complex.one_im, EReal.coe_zero, roundVal_zero]
  · rw [Bool.and_eq_true] at h1
    have e : (⟨fval a, fval b⟩ : ℂ) = 1 := by
      obtain ⟨w, h2, h3⟩ := (eqIEEE_iff _ _).mp h1.1
      rw [toVal_of_isFinite ha] at h2
      rw [toVal_one'] at h3
      have : fval a = 1 := by exact_mod_cast (Option.some.inj h2).trans (Option.some.inj h3).symm
      apply Complex.ext <;> simp [this, (isZero_iff_fval hb).mp h1.2]
    rw [e, Complex.one_cpow, partOf, ite_eq_right hsn, Complex.one_re, setPrecRound_eq_roundVal toVal_one']
  · rw [Bool.and_eq_true] at hz
    obtain ⟨hf, θ, hθ⟩ := partOf_unit sn ha hb hu hz.1 (fval v)
    rw [hθ, (quarterTurnIsZero_iff sn hf).mp hz.2, mul_zero, EReal.coe_zero, roundVal_zero]
  · exact cpowPartPrecRound_eq sn ha hb h0 hu _ _ p mode fun w hw q hq =>
      altFirst_spec (fun q h => by
        rw [cpowVal_eq_cval]
        exact axisGenAlt_spec sn p ha hb hu ((isNormal_iff_isFinite_ne_zero v).mp hv).1 hw h)
        (fun q h => realAlt_spec sn ha hb _ ((isNormal_iff_isFinite_ne_zero v).mp hv).1 h0 p hw h) hq
  · exact cpowPartPrecRound_eq sn ha hb h0 hu _ _ p mode fun w hw q hq =>
      altFirst_spec (fun q h => by
        rw [cpowVal_eq_cval]
        exact axisGenAlt_spec sn p ha hb hu ((isNormal_iff_isFinite_ne_zero v).mp hv).1 hw h)
        (fun q h => absurd h (by simp)) hq

end

end Azurite.AzBigExpFloat
