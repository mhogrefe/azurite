/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Equiv.ExpSeries

@[expose] public section

/-!
# The series of `sin z` and `cos z` at a tiny complex argument

For `z = a + ib` the parts of `sin z` and `cos z` are the products `f(a) h(b)` with `f` the sine (`sn`) or the cosine and `h`
the hyperbolic sine (`sh`) or cosine.  With `ζ₁ = b + ia` and `ζ₂ = −b + ia`,

  `f(a) h(b) = (P(e^ζ₁) ± P(e^ζ₂)) / 2`,  `P` = the imaginary part for the sine, the real part for the cosine,

with the sign `−` for the hyperbolic sine.  So the terms of the two exponential series (`expSeriesTerms`) are exact
floats over the common divisor `2 M!`, and `trigSeriesEncl sn sh a b g t w` encloses

  `f(a) h(b) − c − t`,  `c = 1` for `cos a cosh b` and `0` otherwise,

with an error of about `2^(−w)` relative to this difference, whatever cancels: `cos a cosh a − 1` is about `−a⁴/6`,
`sin a cosh b − a` about `a (3b² − a²)/6`, and `sin a sinh a − a²` about `−a⁶/90`; for the last one the series has four
degrees more than `expSeriesCount` gives.
-/

namespace Azurite.AzBigExpFloat

open Finset Nat

/-- The enclosure of `f(a) h(b) − c − t` for `|a + ib| ≤ 2^g`, `g ≤ −1`, at working precision `w`. -/
def trigSeriesEncl (sn sh : Bool) (a b : AzBigExpFloat) (g : AzInt) (t : AzBigExpFloat) (w : Nat) :
    AzBigExpFloat × AzBigExpFloat :=
  let M := expSeriesCount g (w + 4 * negExpNat g)
  let F := ofAzNat (AzNat.factorial M * AzNat.ofNat 2)
  let L2 := expSeriesTerms sn 1 M (-b) a
  let L := -exactMul F t :: (expSeriesTerms sn 1 M b a ++ if sh then L2.map (fun x => -x) else L2)
  let T := powerOf2 (expSeriesTail sn a g (1 + M))
  ((subPrecRound (divPrecRound (sumPrecRound L w .Floor).1 F w .Floor).1 T w .Floor).1,
    (addPrecRound (divPrecRound (sumPrecRound L w .Ceiling).1 F w .Ceiling).1 T w .Ceiling).1)

variable {a b : AzBigExpFloat}

/-- The value that the series stands for. -/
noncomputable def trigRest (sn sh : Bool) (x y : ℝ) : ℝ :=
  (expRest sn 1 ((y : ℂ) + x * Complex.I) + (if sh then -1 else 1) * expRest sn 1 ((-y : ℝ) + x * Complex.I)) / 2

theorem expRest_one (im : Bool) (z : ℂ) : expRest im 1 z = cPart im (Complex.exp z) - if im then 0 else 1 := by
  unfold expRest
  rw [sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  cases im <;> simp [cPart]

/-- **The value**: `f(x) h(y) − c`. -/
theorem trigRest_eq (sn sh : Bool) (x y : ℝ) : trigRest sn sh x y
    = (if sn then Real.sin x else Real.cos x) * (if sh then Real.sinh y else Real.cosh y)
      - if sn || sh then 0 else 1 := by
  have e : ∀ u : ℝ, cPart sn (Complex.exp ((u : ℂ) + x * Complex.I))
      = Real.exp u * if sn then Real.sin x else Real.cos x := fun u => by
    have h : (u : ℂ) + x * Complex.I = ⟨u, x⟩ := by apply Complex.ext <;> simp
    rw [h]
    cases sn
    · simp [cPart, Complex.exp_re]
    · simp [cPart, Complex.exp_im]
  unfold trigRest
  rw [expRest_one, expRest_one, e, e, Real.sinh_eq, Real.cosh_eq]
  cases sn <;> cases sh <;> simp <;> ring

theorem realSum_map_neg {l : List AzBigExpFloat} (h : ∀ x ∈ l, x.isFinite = true) :
    realSum (l.map fun x => -x) = -realSum l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, realSum_cons, realSum_cons, fval_neg (h x List.mem_cons_self),
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    ring

theorem isFinite_map_neg {l : List AzBigExpFloat} (h : ∀ x ∈ l, x.isFinite = true) :
    ∀ x ∈ l.map (fun x => -x), x.isFinite = true := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact isFinite_of_toVal_coe (toVal_neg_of_coe (toVal_of_isFinite (h y hy)))

/-- **The enclosure of the series.** -/
theorem trigSeriesEncl_spec (sn sh : Bool) (han : a.isNormal = true) (hb : b.isFinite = true)
    {g : AzInt} (hg : g.toInt ≤ -1) (hag : (expOf a).toInt ≤ g.toInt)
    (hz : ‖(fval b : ℂ) + fval a * Complex.I‖ ≤ (2 : ℝ) ^ g.toInt) {t : AzBigExpFloat}
    (htf : t.isFinite = true) {w : ℕ} (hw : 1 ≤ w) :
    AEncl (trigSeriesEncl sn sh a b g t w) (trigRest sn sh (fval a) (fval b) - fval t)
      ((60 * |trigRest sn sh (fval a) (fval b) - fval t| + 64) * (1 / 2 : ℝ) ^ w) := by
  have : NeZero w := ⟨by omega⟩
  have ha := ((isNormal_iff_isFinite_ne_zero a).mp han).1
  have hnb : (-b).isFinite = true := isFinite_of_toVal_coe (toVal_neg_of_coe (toVal_of_isFinite hb))
  have hfb : fval (-b) = -fval b := fval_neg hb
  have hz2 : ‖((-fval b : ℝ) : ℂ) + fval a * Complex.I‖ ≤ (2 : ℝ) ^ g.toInt := by
    have e : ((-fval b : ℝ) : ℂ) + fval a * Complex.I = -(starRingEnd ℂ) ((fval b : ℂ) + fval a * Complex.I) := by
      apply Complex.ext <;> simp
    rw [e, norm_neg, Complex.norm_conj]
    exact hz
  obtain ⟨htl1, hTu'⟩ := expSeriesTail_spec sn (start := 1) han hg hag hz (w + 4 * negExpNat g)
  obtain ⟨htl2, -⟩ := expSeriesTail_spec sn (start := 1) han hg hag hz2 (w + 4 * negExpNat g)
  have hTu := hTu'.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right w _))
  set z1 := (fval b : ℂ) + fval a * Complex.I with hz1
  set z2 := ((-fval b : ℝ) : ℂ) + fval a * Complex.I with hz2d
  set σ : ℝ := if sh then -1 else 1 with hσ
  have hσ1 : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  set v := trigRest sn sh (fval a) (fval b) - fval t with hv
  set M := expSeriesCount g (w + 4 * negExpNat g) with hM
  set u := (1 / 2 : ℝ) ^ w with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 2 := by
    calc u ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hw
      _ = 1 / 2 := pow_one _
  set F : ℝ := ((M ! : ℝ)) * 2 with hF
  have hF0 : 0 < F := by positivity
  set S1 := ∑ i ∈ range M, cPart sn (z1 ^ (1 + i)) / (1 + i)! with hS1
  set S2 := ∑ i ∈ range M, cPart sn (z2 ^ (1 + i)) / (1 + i)! with hS2
  set s := (S1 + σ * S2) / 2 - fval t with hs
  set T := (2 : ℝ) ^ (expSeriesTail sn a g (1 + M)).toInt with hT
  have hT0 : 0 < T := by positivity
  have htail : |v - s| ≤ T := by
    have e : v - s = ((expRest sn 1 z1 - S1) + σ * (expRest sn 1 z2 - S2)) / 2 := by
      rw [hv, hs]; unfold trigRest; rw [← hz1, ← hz2d, ← hσ]; ring
    rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num)]
    calc |expRest sn 1 z1 - S1 + σ * (expRest sn 1 z2 - S2)|
        ≤ |expRest sn 1 z1 - S1| + |σ * (expRest sn 1 z2 - S2)| := abs_add_le _ _
      _ = |expRest sn 1 z1 - S1| + |expRest sn 1 z2 - S2| := by rw [abs_mul, hσ1, one_mul]
      _ ≤ T + T := add_le_add htl1 htl2
      _ = T * 2 := by ring
  obtain ⟨ht1', ht2'⟩ := abs_le.mp htail
  -- the values of the ingredients
  have hFv : (ofAzNat (AzNat.factorial M * AzNat.ofNat 2)).toVal = some (F : EReal) := by
    rw [toVal_ofAzNat, AzNat.toNat_mul, AzNat.toNat_factorial, AzNat.toNat_ofNat, hF]
    push_cast; rfl
  have hFt := toVal_neg_of_coe (toVal_exactMul_coe hFv (toVal_of_isFinite htf))
  have hf1 := isFinite_expSeriesTerms sn 1 M hb ha
  have hf2 := isFinite_expSeriesTerms sn 1 M hnb ha
  have hr1 := realSum_expSeriesTerms sn 1 M hb ha
  have hr2 := realSum_expSeriesTerms sn 1 M hnb ha
  rw [hfb] at hr2
  rw [show 1 + M - 1 = M by omega, ← hz1, ← hS1] at hr1
  rw [show 1 + M - 1 = M by omega, ← hz2d, ← hS2] at hr2
  unfold trigSeriesEncl
  dsimp only
  rw [← hM]
  generalize hLdef : -exactMul (ofAzNat (AzNat.factorial M * AzNat.ofNat 2)) t ::
    (expSeriesTerms sn 1 M b a ++ if sh = true then (expSeriesTerms sn 1 M (-b) a).map (fun x => -x)
      else expSeriesTerms sn 1 M (-b) a) = L
  have hL : ∀ mode, sumPrecRound L w mode = roundVal w mode (some ((F * s : ℝ) : EReal)) :=
    fun mode => by
    have hfin : ∀ x ∈ L, x.isFinite = true := fun x hx => by
      rw [← hLdef] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact isFinite_of_toVal_coe hFt
      · rcases List.mem_append.mp hx with hx | hx
        · exact hf1 x hx
        · split_ifs at hx
          · exact isFinite_map_neg hf2 x hx
          · exact hf2 x hx
    have hsum : realSum L = F * s := by
      rw [← hLdef, realSum_cons, fval_of_toVal_coe hFt, realSum_append, hr1, hs, hF, hσ]
      split_ifs
      · rw [realSum_map_neg hf2, hr2]; ring
      · rw [hr2]; ring
    rw [sumPrecRound_eq, Spec.sum_of_isFinite hfin, hsum]
  generalize ofAzNat (AzNat.factorial M * AzNat.ofNat 2) = Ff at hFv
  have hTv : (powerOf2 (expSeriesTail sn a g (1 + M))).toVal = some (T : EReal) := by
    rw [toVal_powerOf2]
  obtain ⟨s₁, hs₁, h1a, h1b⟩ := roundVal_floor_abs w (F * s)
  obtain ⟨s₂, hs₂, h2a, h2b⟩ := roundVal_ceiling_abs w (F * s)
  rw [← hL] at hs₁ hs₂
  obtain ⟨q₁, hq₁, h3a, h3b⟩ := divFloor_abs hs₁ hFv hF0.ne' w
  obtain ⟨q₂, hq₂, h4a, h4b⟩ := divCeiling_abs hs₂ hFv hF0.ne' w
  obtain ⟨r₁, hr₁, h5a, h5b⟩ := subFloor_abs hq₁ hTv w
  obtain ⟨r₂, hr₂, h6a, h6b⟩ := addCeiling_abs hq₂ hTv w
  rw [← hu] at h1b h2b h3b h4b h5b h6b
  have hFs : |F * s| = F * |s| := by rw [abs_mul, abs_of_pos hF0]
  rw [hFs] at h1b h2b
  obtain ⟨c1, c2, c3⟩ := expSeries_arith hF0 hu0 hu1 hT0 hTu ht1' ht2' h1a h1b h2a h2b h3a h3b h4a
    h4b h5a h5b h6a h6b
  exact ⟨r₁, r₂, hr₁, hr₂, c1, c2, c3⟩

end Azurite.AzBigExpFloat
