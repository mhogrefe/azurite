/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.PowAxisSeries
public import Azurite.AzBigExpFloat.RoundToInteger

@[expose] public section

/-!
# The certified loop for an irrational part of `z ^ w`

`cpowPartPrecRound` is a part of `(a + bi) ^ (u + vi)`, `a + bi ≠ 0`, that is known to be irrational.  At each working
precision it tries the bracket of `PowNear.lean`, whose convergence makes the loop end, with the integer part
`n` of the exponent split off if `u` is a small integer.  If that does not decide the rounding it tries other brackets,
which only have to be valid: that of `PowAxis.lean` if `a + bi` is close to an axis, the binomial series of `PowSeries.lean` if
it is close enough to `1`, and those that the caller provides (`alt`).
-/

namespace Azurite.AzBigExpFloat

open Filter Topology AzComplexBigExpFloat

/-- `(n, u')` with `u = n + u'`: `n = u` if `u` is an integer from `0` to `p + 64`, otherwise `n = 0`. -/
def splitExponent (p : ℕ) (u : AzBigExpFloat) : ℕ × AzBigExpFloat :=
  let small := decide (expOf u ≤ AzInt.ofInt (Nat.log2 (p + 64) + 1))
  let n := if small && !u.isNegative && u.isInteger then (floorScaled u 0).toNat else 0
  if eqIEEE u (ofAzNat (AzNat.ofNat n)) then (n, zero) else (0, u)

theorem splitExponent_spec (p : ℕ) {u : AzBigExpFloat} (hu : u.isFinite = true) :
    (splitExponent p u).2.isFinite = true
      ∧ fval u = (splitExponent p u).1 + fval (splitExponent p u).2 := by
  unfold splitExponent
  dsimp only
  generalize (if (decide (expOf u ≤ AzInt.ofInt (Nat.log2 (p + 64) + 1)) && !u.isNegative && u.isInteger) = true
    then (floorScaled u 0).toNat else 0) = n
  by_cases h : eqIEEE u (ofAzNat (AzNat.ofNat n)) = true
  swap
  · rw [ite_eq_right h]; exact ⟨hu, by simp⟩
  · rw [ite_eq_left h]
    obtain ⟨x, h1, h2⟩ := (eqIEEE_iff _ _).mp h
    rw [toVal_of_isFinite hu] at h1
    rw [toVal_ofAzNat, AzNat.toNat_ofNat] at h2
    refine ⟨rfl, ?_⟩
    have : fval u = n := by exact_mod_cast (Option.some.inj h1).trans (Option.some.inj h2).symm
    rw [this, show fval zero = 0 from rfl, add_zero]

/-- The number of terms of the series for the working precision `w`, if the series is used. -/
def seriesTerms? (a b u v : AzBigExpFloat) (w : ℕ) : Option ℕ :=
  if a.isPositive && nearOne a then
    let r := exactSub a one
    let k := tinyExtra (expOf (seriesBounds u v r b).1)
    let N := w / k + 7
    if seriesOk u v r b && decide (8 ≤ k) && decide (N ≤ 40) then some N else none
  else none

/-- `r`, unless it does not decide the rounding and one of the others does. -/
def firstDeciding (p : ℕ) (mode : RoundingMode) (r : Roundable × Roundable) :
    List (Unit → Option (Roundable × Roundable)) → Roundable × Roundable
  | [] => r
  | f :: t =>
    match f () with
    | some q => if (roundingPossible q.1 q.2 p mode).isSome then q else firstDeciding p mode r t
    | none => firstDeciding p mode r t

theorem firstDeciding_spec {p : ℕ} {mode : RoundingMode} {r : Roundable × Roundable} {x : ℝ} (hr : IsBracket r x)
    {l : List (Unit → Option (Roundable × Roundable))} (hl : ∀ f ∈ l, ∀ q, f () = some q → IsBracket q x) :
    IsBracket (firstDeciding p mode r l) x := by
  induction l with
  | nil => exact hr
  | cons f t ih =>
    have ih' := ih fun g hg => hl g (List.mem_cons_of_mem _ hg)
    unfold firstDeciding
    split
    · next q hq =>
      split_ifs
      · exact hl f List.mem_cons_self q hq
      · exact ih'
    · exact ih'

/-- The bracket at the working precision `w`. -/
def cpowApprox (sn : Bool) (p : ℕ) (mode : RoundingMode) [NeZero p] (a b u v : AzBigExpFloat)
    (alt : ℕ → Option (Roundable × Roundable)) (w : ℕ) : Roundable × Roundable :=
  let s := splitExponent p u
  let d := powNearData sn p a b s.1 s.2 v one
  let r := listApprox d.1 d.2 w
  if (roundingPossible r.1 r.2 p mode).isSome then r
  else firstDeciding p mode r
    [fun _ => (axisData? sn p a b u v).map fun d => listApprox d.1 d.2 w,
      fun _ => (seriesTerms? a b u v w).map fun N => powSeriesApprox sn u v (exactSub a one) b N,
      fun _ => alt w]

variable {a b u v : AzBigExpFloat} (sn : Bool)

theorem cpow_split (p : ℕ) (hu : u.isFinite = true) : (⟨(splitExponent p u).1
      + fval (splitExponent p u).2 / fval one, fval v / fval one⟩ : ℂ) = ⟨fval u, fval v⟩ := by
  rw [show fval one = 1 from fval_of_toVal_coe toVal_one', div_one, div_one, ← (splitExponent_spec p hu).2]

/-- The value of a part. -/
noncomputable def cpowVal (sn : Bool) (a b u v : AzBigExpFloat) : ℝ :=
  partOf sn ((⟨fval a, fval b⟩ : ℂ) ^ (⟨fval u, fval v⟩ : ℂ))

theorem cpowApprox_spec (p : ℕ) [NeZero p] (mode : RoundingMode) (ha : a.isFinite = true)
    (hb : b.isFinite = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0) (hu : u.isFinite = true) (hv : v.isFinite = true)
    {alt : ℕ → Option (Roundable × Roundable)} {w : ℕ} (hw : 64 ≤ w)
    (halt : ∀ q, alt w = some q → IsBracket q (cpowVal sn a b u v)) :
    IsBracket (cpowApprox sn p mode a b u v alt w) (cpowVal sn a b u v) := by
  have h1 : fval one = 1 := fval_of_toVal_coe toVal_one'
  have ec : ∀ x y : AzBigExpFloat, cval x y = ⟨fval x, fval y⟩ := fun x y => by
    unfold cval; apply Complex.ext <;> simp
  have lst : ∀ {l : List AzBigExpFloat} {A : ℕ → Encl} {x : ℝ}, AllFinite l → ECv A x →
      realSum l + x = cpowVal sn a b u v → IsBracket (listApprox l A w) (cpowVal sn a b u v) :=
    fun {l A x} hl hA hx => by
      obtain ⟨ε, -, hA⟩ := hA
      obtain ⟨lv, hv, r1, r2, b1, b2, -⟩ := listApprox_spec hl (hA w hw) hw
      rw [hx] at b1 b2
      exact ⟨lv, hv, r1, r2, b1, b2⟩
  obtain ⟨x, hl, hA, hx⟩ := powNearData_spec sn p (splitExponent p u).1 ha hb h0
    (splitExponent_spec p hu).1 hv (isFinite_of_toVal_coe toVal_one') (by rw [h1]; exact one_pos)
  rw [cpow_split p hu] at hx
  have near := lst hl hA hx
  unfold cpowApprox
  dsimp only
  split_ifs with hs
  · exact near
  refine firstDeciding_spec near fun f hf q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hq
    obtain ⟨x, h2, h3, h4⟩ := axisData?_spec sn p ha hb hu hv hd
    exact lst h2 h3 (by rw [h4, ec, ec]; rfl)
  · obtain ⟨N, hN, rfl⟩ := Option.map_eq_some_iff.mp hq
    unfold seriesTerms? at hN
    dsimp only at hN
    split_ifs at hN with c1 c2
    simp only [Bool.and_eq_true] at c2
    have hr := toVal_exactSub ha (isFinite_of_toVal_coe toVal_one')
    have e1 : 1 + cval (exactSub a one) b = ⟨fval a, fval b⟩ := by
      unfold cval
      rw [fval_of_toVal_coe hr, h1]
      apply Complex.ext <;> simp
    have := powSeriesApprox_spec sn hu hv (isFinite_of_toVal_coe hr) hb c2.1.1 N
    rw [e1, ec] at this
    exact this
  · exact halt q hq

theorem cpowApprox_isSome_exists (p : ℕ) [NeZero p] (mode : RoundingMode) (ha : a.isFinite = true)
    (hb : b.isFinite = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0) (hu : u.isFinite = true) (hv : v.isFinite = true)
    (alt : ℕ → Option (Roundable × Roundable))
    (hirr : Irrational (cpowVal sn a b u v)) (w₀ : ℕ) (hw₀ : 0 < w₀) :
    ∃ f : ℕ, (roundingPossible (cpowApprox sn p mode a b u v alt (w₀ * 2 ^ f)).1
      (cpowApprox sn p mode a b u v alt (w₀ * 2 ^ f)).2 p mode).isSome = true := by
  have h1 : fval one = 1 := fval_of_toVal_coe toVal_one'
  obtain ⟨x, hl, ⟨ε, hε, hA⟩, hx⟩ := powNearData_spec sn p (splitExponent p u).1 ha hb h0
    (splitExponent_spec p hu).1 hv (isFinite_of_toVal_coe toVal_one') (by rw [h1]; exact one_pos)
  rw [cpow_split p hu] at hx
  have hη : Tendsto (fun w => ε w + (5 * (2 * (|x| + ε w) + 1)) * (1 / 2 : ℝ) ^ w) atTop (𝓝 0) := by
    have := hε.add (((((hε.const_add |x|).const_mul 2).add_const 1).const_mul 5).mul tendsto_half_pow)
    simpa using this
  obtain ⟨f, hf⟩ := exists_isSome_of_irrational_threshold p mode _ hirr _ hη 64
    (fun w hw => by
      obtain ⟨lv, hv, h1, h2, h3, h4, h5⟩ := listApprox_spec hl (hA w hw) hw
      rw [hx] at h3 h4
      exact ⟨lv, hv, h1, h2, h3.le, h4, h5⟩) w₀ hw₀
  refine ⟨f, ?_⟩
  unfold cpowApprox
  dsimp only
  rw [ite_eq_left hf]
  exact hf

/-- A part of `z ^ w` that is irrational, rounded to precision `p` with `mode`, and the comparison with the
exact value. -/
def cpowPartPrecRound (a b u v : AzBigExpFloat) (alt : ℕ → Option (Roundable × Roundable))
    (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h0 : fval a ≠ 0 ∨ fval b ≠ 0) (hu : u.isFinite = true) (hv : v.isFinite = true)
    (hirr : Irrational (cpowVal sn a b u v)) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  zivLoopCertified (cpowApprox sn p mode a b u v alt) p mode (p + zivGuardBits)
    (cpowApprox_isSome_exists sn p mode ha hb h0 hu hv alt hirr _ (by unfold zivGuardBits; omega))

/-- **An irrational part of `z ^ w` is correctly rounded.** -/
theorem cpowPartPrecRound_eq {alt : ℕ → Option (Roundable × Roundable)} (ha : a.isFinite = true)
    (hb : b.isFinite = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0) (hu : u.isFinite = true) (hv : v.isFinite = true)
    (hirr : Irrational (cpowVal sn a b u v)) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (halt : ∀ w, 64 ≤ w → ∀ q, alt w = some q → IsBracket q (cpowVal sn a b u v)) :
    cpowPartPrecRound sn a b u v alt ha hb h0 hu hv hirr p mode
      = roundVal p mode (some ((cpowVal sn a b u v : ℝ) : EReal)) :=
  zivLoopCertified_eq_threshold' p mode _ _ (not_mem_floatSet_of_irrational p hirr) _
    (by unfold zivGuardBits; omega)
    (fun w hw => by
      have hw' : 64 ≤ w := by unfold zivGuardBits at hw; omega
      obtain ⟨lv, hv', h1, h2, h3, h4⟩ := cpowApprox_spec sn p mode ha hb h0 hu hv hw' (halt w hw')
      exact ⟨lv, hv', h1, h2, h3.le, h4⟩) _

end Azurite.AzBigExpFloat
