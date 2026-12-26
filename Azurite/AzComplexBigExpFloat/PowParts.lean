/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.ExpPolar
public import Azurite.AzComplexBigExpFloat.LnParts
public import Azurite.Theory.Transcendental.CpowGaussian

@[expose] public section

/-!
# Enclosures of the parts of `z ^ w`

For a finite `z = a + bi ≠ 0` with `L = ln |z|` and `θ = arg z`, and `w = (u + vi) / d` with floats `u`, `v` and
`d > 0`,

  `z ^ w = e^((uL − vθ)/d) (cos ((vL + uθ)/d) + i sin ((vL + uθ)/d))`.

* `argEncl`: `θ` in `(−π, π]`, also on the axes.
* `cpowEncl`: a part of `z ^ w` (`cpowEncl_eCv`).
* `cpowPartPrecRound`: a part that is irrational, correctly rounded by a certified loop.
-/

namespace Azurite.AzBigExpFloat

open Filter Topology

/-- The enclosures of `ln |a + bi|`. -/
def lnAbsEncl (a b : AzBigExpFloat) (w : ℕ) : Encl :=
  Encl.half (lnOfEncl ((sumPrecRound [exactMul a a, exactMul b b] w .Floor).1,
    (sumPrecRound [exactMul a a, exactMul b b] w .Ceiling).1) w)

/-- The enclosures of the argument of `a + bi ≠ 0`, in `(−π, π]`. -/
def argEncl (a b : AzBigExpFloat) (w : ℕ) : Encl :=
  if b.isZero then (if a.isPositive then (zero, zero) else piBracket w)
  else
    let t := if a.isZero then Encl.half (piBracket w)
      else atan2Bracket b a (expOf b) (expOf a) a.isPositive w
    if b.isNegative then (-t.2, -t.1) else t

variable {a b : AzBigExpFloat}

theorem lnAbsEncl_eCv (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h0 : fval a ≠ 0 ∨ fval b ≠ 0) :
    ECv (lnAbsEncl a b) (Real.log ‖(⟨fval a, fval b⟩ : ℂ)‖) := by
  obtain ⟨h1, h2⟩ := lnTerms_spec false ha hb
  have hv : lnS false (fval a) (fval b) = fval a * fval a + fval b * fval b := by
    unfold lnS
    simp only [Bool.false_eq_true, ↓reduceIte]
    ring
  have hpos : 0 < fval a * fval a + fval b * fval b := by
    rcases h0 with h | h
    · have := mul_self_pos.mpr h; nlinarith [mul_self_nonneg (fval b)]
    · have := mul_self_pos.mpr h; nlinarith [mul_self_nonneg (fval a)]
  have h := lnSum_eCv h1 (by rw [h2, hv]; exact hpos)
  rw [h2, hv] at h
  have e : Real.log ‖(⟨fval a, fval b⟩ : ℂ)‖ = Real.log (fval a * fval a + fval b * fval b) / 2 := by
    rw [Complex.norm_def, Complex.normSq_apply, Real.log_sqrt hpos.le]
  rw [e]
  exact h

theorem piBracket_eCv : ECv piBracket Real.pi :=
  ⟨fun w => 8 * (1 / 2 : ℝ) ^ w, by simpa using tendsto_half_pow.const_mul 8, fun w hw => by
    obtain ⟨l, h, hl, hh, -, h1, h2, h3⟩ := piBracket_spec_width hw
    exact ⟨l, h, hl, hh, h1.le, h2, h3⟩⟩

theorem ECv.half {A : ℕ → Encl} {x : ℝ} (hA : ECv A x) : ECv (fun w => Encl.half (A w)) (x / 2) := by
  obtain ⟨ε, hε, h⟩ := hA
  refine ⟨fun w => ε w / 2, by simpa using hε.div_const 2, fun w hw => ?_⟩
  obtain ⟨lo, hi, hlo, hhi, h1, h2, h3⟩ := h w hw
  have hs : ∀ {y : AzBigExpFloat} {r : ℝ}, y.toVal = some (r : EReal) →
      (y <<< AzInt.ofInt (-1)).toVal = some ((r / 2 : ℝ) : EReal) := fun {y r} hy => by
    rw [toVal_shiftLeft_of_toVal hy, AzInt.toInt_ofInt, zpow_neg_one, ← div_eq_mul_inv]
  exact ⟨lo / 2, hi / 2, hs hlo, hs hhi, by linarith, by linarith, by linarith⟩

theorem ECv.neg {A : ℕ → Encl} {x : ℝ} (hA : ECv A x) : ECv (fun w => (-(A w).2, -(A w).1)) (-x) := by
  obtain ⟨ε, hε, h⟩ := hA
  refine ⟨ε, hε, fun w hw => ?_⟩
  obtain ⟨lo, hi, hlo, hhi, h1, h2, h3⟩ := h w hw
  exact ⟨-hi, -lo, toVal_neg_of_coe hhi, toVal_neg_of_coe hlo, by linarith, by linarith, by linarith⟩

theorem argEncl_eCv (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h0 : fval a ≠ 0 ∨ fval b ≠ 0) : ECv (argEncl a b) (Complex.arg ⟨fval a, fval b⟩) := by
  have hz : ∀ {x : AzBigExpFloat}, x.isFinite = true → (x.isZero = true ↔ fval x = 0) := fun {x} hx => by
    constructor
    · intro h; cases x <;> simp_all [isZero]; rfl
    · intro h
      have := eq_zero_of_toVal_eq_zero (x := x) (by rw [toVal_of_isFinite hx, h])
      rw [this]; rfl
  have hpa := toVal_sign_of_isPositive (toVal_of_isFinite ha)
  have hnb := toVal_sign_of_isNegative (toVal_of_isFinite hb)
  by_cases hb0 : fval b = 0
  · have ha0 : fval a ≠ 0 := h0.resolve_right (not_not.mpr hb0)
    have e : (⟨fval a, fval b⟩ : ℂ) = (fval a : ℂ) := by apply Complex.ext <;> simp [hb0]
    have hE : argEncl a b = fun w => if a.isPositive then (zero, zero) else piBracket w := by
      funext w; unfold argEncl; rw [ite_eq_left ((hz hb).mpr hb0)]
    rw [hE, e]
    by_cases hp : a.isPositive = true
    · simp only [hp, ↓reduceIte]
      rw [Complex.arg_ofReal_of_nonneg (hpa.1 hp).le]
      exact ECv.exact (by rw [toVal_zero, EReal.coe_zero])
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rw [Complex.arg_ofReal_of_neg (lt_of_le_of_ne (hpa.2 (by simpa using hp)) ha0)]
      exact piBracket_eCv
  have hbz : ¬ b.isZero = true := fun h => hb0 ((hz hb).mp h)
  -- the absolute value of the argument
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Encl, T = fun w => if a.isZero then Encl.half (piBracket w)
      else atan2Bracket b a (expOf b) (expOf a) a.isPositive w := ⟨_, rfl⟩
  have hTv : ECv T |Complex.arg ⟨fval a, fval b⟩| := by
    rw [hT]
    by_cases ha0 : fval a = 0
    · simp only [(hz ha).mpr ha0, ↓reduceIte]
      have e : |Complex.arg ⟨fval a, fval b⟩| = Real.pi / 2 := by
        rcases lt_or_gt_of_ne hb0 with h | h
        · rw [Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨ha0, h⟩, abs_neg, abs_of_pos (by positivity)]
        · rw [Complex.arg_eq_pi_div_two_iff.mpr ⟨ha0, h⟩, abs_of_pos (by positivity)]
      rw [e]
      exact piBracket_eCv.half
    · have haz : ¬ a.isZero = true := fun h => ha0 ((hz ha).mp h)
      simp only [haz, Bool.false_eq_true, ↓reduceIte]
      have hn : ∀ {x : AzBigExpFloat}, x.isFinite = true → fval x ≠ 0 → x.isNormal = true := fun {x} hx h =>
        (isNormal_iff_isFinite_ne_zero x).mpr ⟨hx, fun h' => h (by rw [h']; rfl)⟩
      have hap : a.isPositive = true ↔ 0 < fval a := ⟨hpa.1, fun h => by
        by_contra hc
        exact absurd (hpa.2 (by simpa using hc)) (not_le.mpr h)⟩
      have e : |Complex.arg ⟨fval a, fval b⟩| = atan2Abs |fval b| |fval a| a.isPositive := by
        have h := arg_eq_atan2Abs ha0 hb0 (neg := decide (fval b < 0)) (by simp) hap
        rcases lt_or_gt_of_ne hb0 with h' | h'
        · rw [abs_of_neg (Complex.arg_neg_iff.mpr h'), h]
          simp [h']
        · rw [abs_of_nonneg (Complex.arg_nonneg_iff.mpr h'.le), h]
          simp [h'.not_gt]
      rw [e]
      exact ⟨_, tendsto_half_pow, fun w _ => atan2Bracket_spec (toVal_of_isFinite hb) (toVal_of_isFinite ha)
        hb0 ha0 (abs_fval_bounds (hn hb hb0)).2 (abs_fval_bounds (hn ha ha0)).1 a.isPositive w⟩
  have hE : argEncl a b = fun w => if b.isNegative then (-(T w).2, -(T w).1) else T w := by
    funext w; unfold argEncl; rw [ite_eq_right hbz, hT]
  rw [hE]
  by_cases hs : b.isNegative = true
  · simp only [hs, ↓reduceIte]
    have := hTv.neg
    rwa [abs_of_neg (Complex.arg_neg_iff.mpr (hnb.1 hs)), neg_neg] at this
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    rwa [abs_of_nonneg (Complex.arg_nonneg_iff.mpr (hnb.2 (by simpa using hs)))] at hTv

/-! ### The parts of the power -/

/-- The enclosures of the real part of `z ^ w`, or the imaginary part for `sn`, for `z = a + bi` and
`w = (u + vi) / d`. -/
def cpowEncl (sn : Bool) (a b u v d : AzBigExpFloat) : ℕ → Encl :=
  expTrigEncl sn (linEncl u (-v) d (lnAbsEncl a b) (argEncl a b)) (linEncl v u d (lnAbsEncl a b) (argEncl a b))

variable {u v d : AzBigExpFloat} (sn : Bool)

theorem cpowEncl_eCv (ha : a.isFinite = true) (hb : b.isFinite = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0)
    (hu : u.isFinite = true) (hv : v.isFinite = true) (hd : d.isFinite = true) (hd0 : 0 < fval d) :
    ECv (cpowEncl sn a b u v d)
      (partOf sn ((⟨fval a, fval b⟩ : ℂ) ^ (⟨fval u / fval d, fval v / fval d⟩ : ℂ))) := by
  have hL := lnAbsEncl_eCv ha hb h0
  have hθ := argEncl_eCv ha hb h0
  have huv := toVal_of_isFinite hu
  have hvv := toVal_of_isFinite hv
  have hdv := toVal_of_isFinite hd
  have h := expTrigEncl_eCv sn (ECv.lin huv (toVal_neg_of_coe hvv) hdv hd0 hL hθ)
    (ECv.lin hvv huv hdv hd0 hL hθ)
  have hz : (⟨fval a, fval b⟩ : ℂ) ≠ 0 := fun hz => by
    rcases h0 with h | h
    · exact h (congrArg Complex.re hz)
    · exact h (congrArg Complex.im hz)
  unfold cpowEncl
  convert h using 1
  rw [Complex.cpow_def_of_ne_zero hz]
  unfold partOf cosSin
  rw [Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im, Complex.log_re, Complex.log_im]
  have e1 : ∀ L θ : ℝ, L * (fval u / fval d) - θ * (fval v / fval d)
      = (fval u * L + -fval v * θ) / fval d := fun L θ => by ring
  have e2 : ∀ L θ : ℝ, L * (fval v / fval d) + θ * (fval u / fval d)
      = (fval v * L + fval u * θ) / fval d := fun L θ => by ring
  rw [e1, e2]
  cases sn <;> rfl

/-- A part of `z ^ w` that is irrational, rounded to precision `p` with `mode`, and the comparison with the
exact value. -/
def cpowPartPrecRound (a b u v d : AzBigExpFloat) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h0 : fval a ≠ 0 ∨ fval b ≠ 0) (hu : u.isFinite = true) (hv : v.isFinite = true)
    (hd : d.isFinite = true) (hd0 : 0 < fval d)
    (hirr : Irrational (partOf sn ((⟨fval a, fval b⟩ : ℂ) ^ (⟨fval u / fval d, fval v / fval d⟩ : ℂ))))
    (p : ℕ) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  zivLoopCertified (shiftApprox zero (cpowEncl sn a b u v d)) p mode (p + zivGuardBits)
    (shiftApprox_isSome_exists (cv := 0) (by rw [toVal_zero, EReal.coe_zero])
      (cpowEncl_eCv sn ha hb h0 hu hv hd hd0) (by rwa [zero_add]) p mode _
      (by unfold zivGuardBits; omega))

/-- **An irrational part of `z ^ w` is correctly rounded.** -/
theorem cpowPartPrecRound_eq (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h0 : fval a ≠ 0 ∨ fval b ≠ 0) (hu : u.isFinite = true) (hv : v.isFinite = true)
    (hd : d.isFinite = true) (hd0 : 0 < fval d)
    (hirr : Irrational (partOf sn ((⟨fval a, fval b⟩ : ℂ) ^ (⟨fval u / fval d, fval v / fval d⟩ : ℂ))))
    (p : ℕ) [NeZero p] (mode : RoundingMode) :
    cpowPartPrecRound sn a b u v d ha hb h0 hu hv hd hd0 hirr p mode
      = roundVal p mode (some ((partOf sn
        ((⟨fval a, fval b⟩ : ℂ) ^ (⟨fval u / fval d, fval v / fval d⟩ : ℂ)) : ℝ) : EReal)) := by
  rw [cpowPartPrecRound, shiftApprox_loop_eq (cv := 0) (by rw [toVal_zero, EReal.coe_zero])
    (cpowEncl_eCv sn ha hb h0 hu hv hd hd0) (by rwa [zero_add]) p mode (by unfold zivGuardBits; omega),
    zero_add]

end Azurite.AzBigExpFloat
