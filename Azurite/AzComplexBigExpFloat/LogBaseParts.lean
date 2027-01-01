/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Equiv.Agm
public import Azurite.AzComplexBigExpFloat.LnParts
public import Azurite.AzComplexBigExpFloat.LogBaseKind
public import Azurite.Theory.Transcendental.ComplexLogBase

@[expose] public section

/-!
# The parts of the complex logarithm in a base `β`

**The imaginary part** (`logArgRound`) is `θ/ln β` for an argument `θ` that is given by a correctly rounding function.  It is `0` for `θ = 0`, and
irrational otherwise (`irrational_arg_div_log`), so the loop on the quotient of the enclosures `rndEncl` of `θ` and `ln β` ends without fuel.

**The real part** (`logAbsRound`) is `log_β S/2` for an exact sum `S = |z|²` of floats, so it is the real function at the float `S`, which also finds
the rational values.  Only if the exponents of the terms are very far apart (`isWide`) is `S` too long.  Then brackets are tried first:

* `logAbsSandwich`: the values at two floats around `S`;
* `logAbsNear`: `(ρ + ln (S/T)/ln β)/2` for a short float `T` next to `S` with an exact logarithm `ρ = log_β T`.  Here the value is extremely close
  to the short number `ρ/2`, as for `z = 10 + 2^(−10^22) i` and `β = 10`.  The difference `S − T` is an exact sum, so `ln (S/T)` has a small
  relative error.

If none of them decides within the usual number of steps, `S` is computed after all, so there is no fuel in the result.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat Filter Topology

/-! ### Correctly rounding functions -/

/-- The enclosure from a function that rounds correctly. -/
def rndEncl (A : Roundable) (w : ℕ) : Encl := ((A w .Floor).1, (A w .Ceiling).1)

theorem rndEncl_eCv {A : Roundable} {v : ℝ} (h : Rounds A v) : ECv (rndEncl A) v := by
  refine ⟨fun w => 4 * |v| * (1 / 2 : ℝ) ^ w, by simpa using tendsto_half_pow.const_mul (4 * |v|), fun w hw => ?_⟩
  have : NeZero w := ⟨by omega⟩
  obtain ⟨a, ha, ha1, ha2⟩ := roundVal_floor_abs w v
  obtain ⟨b, hb, hb1, hb2⟩ := roundVal_ceiling_abs w v
  unfold rndEncl
  rw [h, h]
  exact ⟨a, b, ha, hb, ha1, hb1, by linarith⟩

/-- Two bits show whether a number is `0`. -/
theorem isZero_two (v : ℝ) : (roundVal 2 .Nearest (some (v : EReal))).1.isZero = true ↔ v = 0 := by
  obtain ⟨r, hr, h⟩ := roundVal_nearest_abs 2 v
  rw [isZero_iff_toVal, hr, Option.some.injEq, EReal.coe_eq_zero]
  have e : 2 * |v| * (1 / 2 : ℝ) ^ 2 = |v| / 2 := by ring
  rw [e] at h
  constructor
  · rintro rfl
    rw [zero_sub, abs_neg] at h
    exact abs_eq_zero.mp (by linarith [abs_nonneg v])
  · rintro rfl
    simpa using h

theorem roundVal_tag (p : ℕ) [NeZero p] (mode : RoundingMode) (v : ℝ) {r : ℝ} (hr : (roundVal p mode (some (v : EReal))).1.toVal = some (r : EReal)) :
    (roundVal p mode (some (v : EReal))).2 = compare r v := by
  obtain ⟨h1, h2⟩ := roundVal_coe p mode v
  rw [h1, Option.some.injEq] at hr
  rw [h2, hr, compare_coe_coe]

/-! ### The imaginary part -/

/-- The quotient of enclosures of `θ` and `L ≠ 0`. -/
def quotE (q l : Encl) (W : ℕ) : Option Encl :=
  if lt .zero l.1 then some (divE W q l) else if lt l.2 .zero then some (divE W (negE q) (negE l)) else none

theorem quotE_spec {q l E : Encl} {θ L : ℝ} (hq : IsEncl q θ) (hl : IsEncl l L) {W : ℕ} (hW : 64 ≤ W) (h : quotE q l W = some E) :
    IsEncl E (θ / L) := by
  unfold quotE at h
  split_ifs at h with h1 h2
  · obtain rfl := Option.some.inj h
    exact divE_isEncl hW hq (isEnclPos_of_lt' hl h1)
  · obtain rfl := Option.some.inj h
    have hl' : IsEnclPos (negE l) (-L) := by
      obtain ⟨a, b, ha, hb, k1, k2⟩ := hl
      exact ⟨-b, -a, toVal_neg_of_coe hb, toVal_neg_of_coe ha, by linarith [(lt_eq_true_iff hb toVal_zero_real).mp h2], by linarith, by linarith⟩
    have := divE_isEncl hW (negE_isEncl hq) hl'
    rwa [neg_div_neg_eq] at this

theorem quotE_ev {Q L' : ℕ → Encl} {θ L : ℝ} (hQ : Ev Q θ) (hL : Ev L' L) (h0 : L ≠ 0) :
    ∃ M : ℕ → Encl, Ev M (θ / L) ∧ ∀ᶠ W in atTop, quotE (Q W) (L' W) W = some (M W) := by
  rcases lt_or_gt_of_ne h0 with h | h
  · refine ⟨_, (neg_div_neg_eq θ L) ▸ hQ.negE.divE hL.negE (neg_pos.mpr h), ?_⟩
    filter_upwards [hL.zero_lt h, hL.eventually (half_pos (neg_pos.mpr h))] with W h1 ⟨l, u, k1, k2, k3, k4, k5⟩
    unfold quotE
    rw [ite_eq_right (fun h' => by have := (lt_eq_true_iff toVal_zero_real k1).mp h'; linarith), ite_eq_left h1]
  · refine ⟨_, hQ.divE hL h, ?_⟩
    filter_upwards [hL.lt_zero h] with W h1
    unfold quotE
    rw [ite_eq_left h1]

/-- `A` rounds an angle `θ` with an algebraic `e^(iθ)`, or gives `NaN`. -/
def ArgData (A : Roundable) : Prop :=
  (∃ θ : ℝ, Rounds A θ ∧ IsAlgebraic ℚ (Complex.exp (θ * Complex.I))) ∨ ∀ (p : ℕ) [NeZero p] (mode : RoundingMode), A p mode = (.nan, .eq)

/-- The bracket of `θ/ln β`. -/
def logArgApprox (B : LogBaseKind) (A : Roundable) (W : ℕ) : Roundable × Roundable :=
  match quotE (rndEncl A W) (rndEncl B.ln W) W with
  | some E => listApprox [] (fun _ => E) W
  | none => noBracket

variable {B : LogBaseKind} {A : Roundable} (p : ℕ) [NeZero p] (mode : RoundingMode)

theorem ArgData.angle (hA : ArgData A) (h : (A 2 .Nearest).1.isNaN = false) :
    ∃ θ : ℝ, Rounds A θ ∧ IsAlgebraic ℚ (Complex.exp (θ * Complex.I)) := by
  rcases hA with h' | h'
  · exact h'
  · rw [h'] at h; exact absurd h (by simp [AzBigExpFloat.isNaN])

theorem logArg_irrational (hB : B.ok = true) {θ : ℝ} (ha : IsAlgebraic ℚ (Complex.exp (θ * Complex.I))) (h0 : θ ≠ 0) :
    Irrational (θ / Real.log B.val) := by
  obtain ⟨q, h1, h2, h3⟩ := LogBaseKind.val_spec hB
  rw [h1]; exact irrational_arg_div_log h0 ha h2 h3

theorem logArgApprox_exists (hB : B.ok = true) (hA : ArgData A) (h1 : (A 2 .Nearest).1.isNaN = false) (h2 : (A 2 .Nearest).1.isZero = false) :
    ∃ f : ℕ, (roundingPossible (logArgApprox B A ((p + zivGuardBits) * 2 ^ f)).1 (logArgApprox B A ((p + zivGuardBits) * 2 ^ f)).2 p
      mode).isSome = true := by
  obtain ⟨θ, hθ, ha⟩ := hA.angle h1
  have h0 : θ ≠ 0 := fun h => by
    rw [hθ, (isZero_two θ).mpr h] at h2; exact absurd h2 (by simp)
  obtain ⟨M, hM, he⟩ := quotE_ev (rndEncl_eCv hθ).ev (rndEncl_eCv (A := B.ln) (fun p _ mode => B.ln_eq p mode hB)).ev (LogBaseKind.log_val_ne_zero hB)
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  obtain ⟨f, hf, hs⟩ := hM.isSome_exists (logArg_irrational hB ha h0) p mode (p + zivGuardBits) (by unfold zivGuardBits; omega) N
  refine ⟨f, ?_⟩
  unfold logArgApprox
  rw [hN _ hf]
  exact hs

/-- **`θ/ln β`** for the angle `θ` that `A` rounds. -/
def logArgRound (B : LogBaseKind) (hB : B.ok = true) (A : Roundable) (hA : ArgData A) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if h1 : (A 2 .Nearest).1.isNaN = true then (.nan, .eq)
  else if h2 : (A 2 .Nearest).1.isZero = true then (.zero, .eq)
  else zivLoopCertified (logArgApprox B A) p mode (p + zivGuardBits)
    (logArgApprox_exists p mode hB hA (by simpa using h1) (by simpa using h2))

theorem logArgRound_eq (hB : B.ok = true) (hA : ArgData A) {θ : ℝ} (hθ : Rounds A θ) (ha : IsAlgebraic ℚ (Complex.exp (θ * Complex.I))) :
    logArgRound B hB A hA p mode = roundVal p mode (some ((θ / Real.log B.val : ℝ) : EReal)) := by
  unfold logArgRound
  split_ifs with h1 h2
  · rw [hθ] at h1
    obtain ⟨r, hr, -⟩ := roundVal_nearest_abs 2 θ
    rw [isNaN_iff, hr] at h1
    exact absurd h1 (by simp)
  · rw [hθ, isZero_two] at h2
    rw [h2, zero_div, EReal.coe_zero, roundVal_zero]
  · rw [hθ, isZero_two] at h2
    refine zivLoopCertified_eq_of_isSome p mode _ (logArg_irrational hB ha h2) _ (fun W hW hs => ?_) _
    have hW' : 64 ≤ W := by unfold zivGuardBits at hW; omega
    unfold logArgApprox at hs ⊢
    split at hs
    · next E hE =>
      exact isBracket_listApprox_nil hW' (quotE_spec (isEncl_of_eCv (rndEncl_eCv hθ) hW')
        (isEncl_of_eCv (rndEncl_eCv (A := B.ln) (fun p _ mode => B.ln_eq p mode hB)) hW') hW' hE)
    · rw [roundingPossible_noBracket] at hs; exact absurd hs (by simp)

theorem logArgRound_nan (hB : B.ok = true) (hA : ArgData A) (h : ∀ (p : ℕ) [NeZero p] (mode : RoundingMode), A p mode = (.nan, .eq)) :
    logArgRound B hB A hA p mode = (.nan, .eq) := by
  unfold logArgRound
  rw [dite_eq_left (by rw [h]; rfl)]

/-! ### The real part -/

/-- Half a rounded number. -/
def halfR (r : AzBigExpFloat × Ordering) : AzBigExpFloat × Ordering := (r.1 <<< AzInt.ofInt (-1), r.2)

theorem halfR_eq {r : AzBigExpFloat × Ordering} {v : ℝ} (h : r = roundVal p mode (some (v : EReal))) :
    halfR r = roundVal p mode (some ((v / 2 : ℝ) : EReal)) := by
  have := roundVal_mul_two_zpow p mode v (AzInt.ofInt (-1))
  rw [AzInt.toInt_ofInt, zpow_neg_one, ← div_eq_mul_inv] at this
  rw [this, h]; rfl

/-- The bracket between the values at two floats around the sum. -/
def logAbsSandwich (B : LogBaseKind) (l : List AzBigExpFloat) (W : ℕ) : Option (Roundable × Roundable) :=
  let a := sumPrecRound l W .Floor
  let b := sumPrecRound l W .Ceiling
  if a.2 = .lt ∧ b.2 = .gt ∧ lt .zero a.1 = true then
    let f : AzBigExpFloat → Roundable := fun x p mode => halfR (B.ofFloat x p mode)
    some (if B.below then (f b.1, f a.1) else (f a.1, f b.1))
  else none

/-- `1/4`. -/
def quarter : AzBigExpFloat := powerOf2 (AzInt.ofInt (-2))

theorem toVal_quarter : quarter.toVal = some ((1 / 4 : ℝ) : EReal) := by
  unfold quarter
  rw [toVal_powerOf2, AzInt.toInt_ofInt]; norm_num

/-- The bracket next to half of an exact logarithm. -/
def logAbsNear (B : LogBaseKind) (l : List AzBigExpFloat) (p W : ℕ) : Option (Roundable × Roundable) :=
  let T := (sumPrecRound l (l.foldl (fun n x => n + x.precision?.getD 0) 128) .Nearest).1
  if lt .zero T then
    let r := B.ofFloat T (p + 2) .Nearest
    let e := divE W (sumEncl (-T :: l) W) (ptEncl T)
    if r.2 = .eq ∧ le (-quarter) e.1 = true ∧ le e.2 quarter = true then
      (quotE ((AzBigExpFloat.subPrecRound e.1 (exactMul two (exactMul e.1 e.1)) W .Floor).1, e.2) (rndEncl B.ln W) W).map fun E => sumDivBracket [r.1] two E W
    else none
  else none

/-- The brackets of `log_β S/2`. -/
def logAbsApprox (B : LogBaseKind) (l : List AzBigExpFloat) (p : ℕ) (mode : RoundingMode) (W : ℕ) : Roundable × Roundable :=
  firstBracket p mode [fun _ => logAbsSandwich B l W, fun _ => logAbsNear B l p W]

/-- Are the exponents of the terms very far apart? -/
def isWide (l : List AzBigExpFloat) (p : ℕ) : Bool :=
  match (l.filter fun x => !x.isZero).map expOf with
  | [] => false
  | e :: es => decide (AzInt.ofInt (16384 + 16 * p) < es.foldl max e - es.foldl min e)

/-- **`log_β S/2`** for the sum `S ≥ 0` of `l`; an infinity for `S = 0`. -/
def logAbsRound (B : LogBaseKind) (l : List AzBigExpFloat) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if (sumPrecRound l 2 .Nearest).1.isZero then (.infinity B.below, .eq)
  else
    let exact := fun _ : Unit => halfR (B.ofFloat (exactSum l) p mode)
    if isWide l p then
      match zivLoopOpt (logAbsApprox B l p mode) p mode (zivDefaultFuel p) (p + zivGuardBits) with
      | some r => r
      | none => exact ()
    else exact ()

variable {l : List AzBigExpFloat}

theorem logAbsSandwich_spec (hB : B.ok = true) (hl : AllFinite l) {W : ℕ} (hW : 64 ≤ W) {q : Roundable × Roundable}
    (hq : logAbsSandwich B l W = some q) : IsBracket q (Real.log (realSum l) / Real.log B.val / 2) := by
  have : NeZero W := ⟨by omega⟩
  unfold logAbsSandwich at hq
  dsimp only at hq
  split_ifs at hq with hc hb
  all_goals
    obtain ⟨h1, h2, h3⟩ := hc
    rw [sumPrecRound_eq, spec_sum_of_finite hl] at h1 h2 h3
    obtain ⟨a, ha, a1, -⟩ := roundVal_floor_abs W (realSum l)
    obtain ⟨b, hb', b1, -⟩ := roundVal_ceiling_abs W (realSum l)
    rw [roundVal_tag W .Floor _ ha, compare_lt_iff_lt] at h1
    rw [roundVal_tag W .Ceiling _ hb', compare_gt_iff_gt] at h2
    have h3' := (lt_eq_true_iff toVal_zero_real ha).mp h3
    have hS : 0 < realSum l := by linarith
    have l1 := Real.log_lt_log h3' h1
    have l2 := Real.log_lt_log hS h2
    have ra : Rounds (fun p mode => halfR (B.ofFloat (sumPrecRound l W .Floor).1 p mode)) (Real.log a / Real.log B.val / 2) := fun p _ mode =>
      halfR_eq p mode (B.ofFloat_eq p mode hB (by rw [sumPrecRound_eq, spec_sum_of_finite hl]; exact ha) h3')
    have rb : Rounds (fun p mode => halfR (B.ofFloat (sumPrecRound l W .Ceiling).1 p mode)) (Real.log b / Real.log B.val / 2) := fun p _ mode =>
      halfR_eq p mode (B.ofFloat_eq p mode hB (by rw [sumPrecRound_eq, spec_sum_of_finite hl]; exact hb') (by linarith))
    obtain ⟨v0, v1⟩ := LogBaseKind.val_pos hB
    have hbel := B.below_iff hB
    obtain rfl := Option.some.inj hq
  · have hL := Real.log_neg v0 (hbel.mp hb)
    exact ⟨_, _, rb, ra, by have := (div_lt_div_right_of_neg hL).mpr l2; linarith, by have := (div_lt_div_right_of_neg hL).mpr l1; linarith⟩
  · have hL : 0 < Real.log B.val := Real.log_pos (lt_of_le_of_ne (not_lt.mp fun h => hb (hbel.mpr h)) (Ne.symm v1))
    exact ⟨_, _, ra, rb, by have := div_lt_div_of_pos_right l1 hL; linarith, by have := div_lt_div_of_pos_right l2 hL; linarith⟩

theorem log_one_add_bounds {ε : ℝ} (h1 : -(1 / 4) ≤ ε) : ε - 2 * ε ^ 2 ≤ Real.log (1 + ε) ∧ Real.log (1 + ε) ≤ ε := by
  have h0 : 0 < 1 + ε := by linarith
  refine ⟨?_, by have := Real.log_le_sub_one_of_pos h0; linarith⟩
  have h := Real.one_sub_inv_le_log_of_pos h0
  refine le_trans ?_ h
  have e : 1 - (1 + ε)⁻¹ = ε / (1 + ε) := by field_simp; ring
  rw [e, le_div_iff₀ h0]
  nlinarith [mul_nonneg (sq_nonneg ε) (show 0 ≤ 1 + 2 * ε by linarith)]

omit [NeZero p] in
theorem logAbsNear_spec (hB : B.ok = true) (hl : AllFinite l) {W : ℕ} (hW : 64 ≤ W) {q : Roundable × Roundable}
    (hq : logAbsNear B l p W = some q) : IsBracket q (Real.log (realSum l) / Real.log B.val / 2) := by
  have : NeZero W := ⟨by omega⟩
  unfold logAbsNear at hq
  dsimp only at hq
  set P := l.foldl (fun n x => n + x.precision?.getD 0) 128
  set T := (sumPrecRound l P .Nearest).1
  split_ifs at hq with hT hc
  -- the value of `T`
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, T.toVal = some (τ : EReal) := by
    have hP : ∀ (l : List AzBigExpFloat) (n : ℕ), n ≤ l.foldl (fun n x => n + x.precision?.getD 0) n := fun l => by
      induction l with
      | nil => intro n; exact le_rfl
      | cons x l ih => intro n; exact (Nat.le_add_right _ _).trans (ih _)
    have : NeZero P := ⟨by have := hP l 128; omega⟩
    obtain ⟨τ, hτ, -⟩ := roundVal_nearest_abs P (realSum l)
    exact ⟨τ, by rw [show T = (sumPrecRound l P .Nearest).1 from rfl, sumPrecRound_eq, spec_sum_of_finite hl]; exact hτ⟩
  have hτ0 := (lt_eq_true_iff toVal_zero_real hτ).mp hT
  obtain ⟨h1, h2, h3⟩ := hc
  -- its exact logarithm
  have hr := B.ofFloat_eq (p + 2) .Nearest hB hτ hτ0
  set ρ := Real.log τ / Real.log B.val
  have hρ : (B.ofFloat T (p + 2) .Nearest).1.toVal = some (ρ : EReal) := by
    rw [hr] at h1 ⊢
    obtain ⟨v, hv, -⟩ := roundVal_nearest_abs (p + 2) ρ
    rw [roundVal_tag (p + 2) .Nearest _ hv, compare_eq_iff_eq] at h1
    rw [hv, h1]
  obtain ⟨E, hE, rfl⟩ := Option.map_eq_some_iff.mp hq
  -- the quotient `(S − T)/T`
  have hL : ListV (-T :: l) (-τ + realSum l) := ListV.cons (toVal_neg_of_coe hτ) ⟨hl, rfl⟩
  have he : IsEncl _ ((-τ + realSum l) / τ) := divE_isEncl hW (by have := isEncl_of_eCv (sumEncl_eCv hL.1) hW; rwa [hL.2] at this)
    (⟨τ, τ, hτ, hτ, hτ0, le_rfl, le_rfl⟩ : IsEnclPos (ptEncl T) τ)
  set ε := (-τ + realSum l) / τ with hε
  obtain ⟨a, b, ha, hb, e1, e2⟩ := he
  have h2' := (le_eq_true_iff (toVal_neg_of_coe toVal_quarter) ha).mp h2
  have h3' := (le_eq_true_iff hb toVal_quarter).mp h3
  obtain ⟨g1, g2⟩ := log_one_add_bounds (ε := ε) (by linarith)
  obtain ⟨c, hc, c1, -⟩ := subFloor_abs ha (toVal_exactMul_coe toVal_two' (toVal_exactMul_coe ha ha)) W
  have hcl : c ≤ Real.log (1 + ε) := by
    have := mul_nonneg (sub_nonneg.mpr e1) (show 0 ≤ 1 - 2 * (ε + a) by linarith)
    nlinarith
  have hlam := quotE_spec (θ := Real.log (1 + ε)) (⟨c, b, hc, hb, hcl, by linarith⟩ : IsEncl (_, _) _)
    (isEncl_of_eCv (rndEncl_eCv (A := B.ln) (fun p _ mode => B.ln_eq p mode hB)) hW) hW hE
  obtain ⟨δ, hδ⟩ := isEnclW_of_isEncl hlam
  obtain ⟨lv, hv, k1, k2, k3, k4, -⟩ := sumDivBracket_spec (l := [(B.ofFloat T (p + 2) .Nearest).1]) (ListV.single hρ).1 toVal_two' two_pos hW hδ
  have e3 : realSum l = τ * (1 + ε) := by rw [hε]; field_simp; ring
  have e4 : (ρ + Real.log (1 + ε) / Real.log B.val) / 2 = Real.log (realSum l) / Real.log B.val / 2 := by
    have : 0 < 1 + ε := by linarith
    rw [e3, Real.log_mul hτ0.ne' this.ne']
    show (Real.log τ / Real.log B.val + _) / 2 = _
    ring
  rw [(ListV.single hρ).2, e4] at k3 k4
  exact ⟨lv, hv, k1, k2, k3, k4⟩

/-- A result of the loop is right if the brackets that decide are valid. -/
theorem zivLoopOpt_sound {approx : ℕ → Roundable × Roundable} {x : ℝ}
    (h : ∀ w, 64 ≤ w → (roundingPossible (approx w).1 (approx w).2 p mode).isSome = true → IsBracket (approx w) x) : ∀ (fuel w : ℕ), 64 ≤ w →
      ∀ r, zivLoopOpt approx p mode fuel w = some r → r = roundVal p mode (some (x : EReal)) := by
  have key : ∀ w, 64 ≤ w → ∀ r, roundingPossible (approx w).1 (approx w).2 p mode = some r → r = roundVal p mode (some (x : EReal)) :=
    fun w hw r hr => by
      obtain ⟨lv, hv, h1, h2, h3, h4⟩ := h w hw (by rw [hr]; rfl)
      exact roundingPossible_eq' p mode h1 h2 h3.le h4 (Or.inl fun e => absurd e h3.ne) hr
  intro fuel
  induction fuel with
  | zero =>
    intro w hw r hr
    unfold zivLoopOpt at hr
    split at hr
    · next q hq => exact Option.some.inj hr ▸ key w hw q hq
    · simp at hr
  | succ fuel ih =>
    intro w hw r hr
    unfold zivLoopOpt at hr
    split at hr
    · next q hq => exact Option.some.inj hr ▸ key w hw q hq
    · exact ih (2 * w) (by omega) r hr

/-- **`logAbsRound` is `log_β S/2`.** -/
theorem logAbsRound_eq (hB : B.ok = true) (hl : AllFinite l) (hS : 0 ≤ realSum l) : logAbsRound B l p mode = roundVal p mode
    (some (if realSum l = 0 then (if B.below then ⊤ else ⊥) else ((Real.log (realSum l) / Real.log B.val / 2 : ℝ) : EReal))) := by
  unfold logAbsRound
  rw [sumPrecRound_eq, spec_sum_of_finite hl]
  by_cases h0 : realSum l = 0
  · rw [ite_eq_left ((isZero_two _).mpr h0), ite_eq_left h0]
    exact (roundVal_inf p mode B.below).symm
  · rw [ite_eq_right (fun h => h0 ((isZero_two _).mp h)), ite_eq_right h0]
    have hS' : 0 < realSum l := lt_of_le_of_ne hS (Ne.symm h0)
    obtain ⟨s1, s2⟩ := exactSum_spec l hl
    have hex : halfR (B.ofFloat (exactSum l) p mode) = roundVal p mode (some ((Real.log (realSum l) / Real.log B.val / 2 : ℝ) : EReal)) :=
      halfR_eq p mode (B.ofFloat_eq p mode hB (by rw [toVal_of_isFinite s1, s2]) hS')
    dsimp only
    split_ifs
    · split
      · next r hr =>
        refine zivLoopOpt_sound p mode (fun W hW hs => ?_) _ _ (by unfold zivGuardBits; omega) r hr
        refine firstBracket_spec (fun f hf q hq => ?_) hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact logAbsSandwich_spec hB hl hW hq
        · exact logAbsNear_spec p hB hl hW hq
      · exact hex
    · exact hex

end Azurite.AzComplexBigExpFloat
