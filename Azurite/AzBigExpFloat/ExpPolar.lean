/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.MulTrig

@[expose] public section

/-!
# Enclosures of `e^x cos y` and `e^x sin y` from enclosures of `x` and `y`

Combinators on convergent enclosures (`ECv`), sequences of enclosures of a real number whose widths tend to `0`.

* `linEncl`: a linear combination `(x a + y b) / d` with float coefficients and `d > 0`.
* `expEnclOf`: the exponential.
* `trigEnclOf`: the cosine or the sine.
* `expTrigEncl`: `e^x cos y` or `e^x sin y`.

They serve the powers `z ^ w = e^(uL − vθ) (cos (uθ + vL) + i sin (uθ + vL))` of complex numbers, where
`L = ln |z|`, `θ = arg z` and `w = u + vi`.
-/

namespace Azurite.AzBigExpFloat

open Filter Topology

/-- Only the widths for large `w` matter. -/
theorem ECv.of_eventually {A : ℕ → Encl} {x : ℝ} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (h1 : ∀ w, 64 ≤ w → ∃ δ, IsEnclW (A w) x δ) (h2 : ∀ᶠ w in atTop, IsEnclW (A w) x (ε w)) : ECv A x := by
  classical
  refine ⟨fun w => if h : 64 ≤ w ∧ ¬ IsEnclW (A w) x (ε w) then (h1 w h.1).choose else ε w,
    hε.congr' ?_, fun w hw => ?_⟩
  · filter_upwards [h2] with w hw
    rw [dite_eq_right (fun h => h.2 hw)]
  · beta_reduce
    split_ifs with h
    · exact (h1 w hw).choose_spec
    · exact not_not.mp fun hc => h ⟨hw, hc⟩

theorem tendsto_half_pow : Tendsto (fun w : ℕ => (1 / 2 : ℝ) ^ w) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- The enclosure of an exact float. -/
theorem ECv.exact {x : AzBigExpFloat} {v : ℝ} (hx : x.toVal = some (v : EReal)) :
    ECv (fun _ => (x, x)) v :=
  ⟨fun _ => 0, tendsto_const_nhds, fun _ _ => ⟨v, v, hx, hx, le_rfl, le_rfl, by simp⟩⟩

/-! ### Linear combinations -/

/-- The ends of `x A`, exactly. -/
def scaleEnds (x : AzBigExpFloat) (A : Encl) : Encl :=
  if x.isNegative then (exactMul x A.2, exactMul x A.1) else (exactMul x A.1, exactMul x A.2)

theorem scaleEnds_spec {x : AzBigExpFloat} {v a δ : ℝ} (hx : x.toVal = some (v : EReal)) {A : Encl}
    (hA : IsEnclW A a δ) : IsEnclW (scaleEnds x A) (v * a) (|v| * δ) := by
  obtain ⟨lo, hi, hlo, hhi, h1, h2, h3⟩ := hA
  have hm : ∀ {y : AzBigExpFloat} {r : ℝ}, y.toVal = some (r : EReal) →
      (exactMul x y).toVal = some ((v * r : ℝ) : EReal) := fun {y r} hy => by
    rw [toVal_exactMul, hx, hy, Option.bind_some, Option.bind_some, Spec.mul_coe_coe]
  have hs := toVal_sign_of_isNegative hx
  unfold scaleEnds
  split_ifs with h
  · have hv := hs.1 h
    exact ⟨_, _, hm hhi, hm hlo, by nlinarith, by nlinarith, by rw [abs_of_neg hv]; nlinarith⟩
  · have hv := hs.2 (by simpa using h)
    exact ⟨_, _, hm hlo, hm hhi, by nlinarith, by nlinarith, by rw [abs_of_nonneg hv]; nlinarith⟩

/-- `(x a + y b) / d` for `d > 0`, rounded outwards to `w` bits. -/
def linEncl (x y d : AzBigExpFloat) (A B : ℕ → Encl) (w : ℕ) : Encl :=
  let s := scaleEnds x (A w)
  let t := scaleEnds y (B w)
  ((sumDivPrecRound [s.1, t.1] d w .Floor).1, (sumDivPrecRound [s.2, t.2] d w .Ceiling).1)

theorem ECv.lin {x y d : AzBigExpFloat} {xv yv dv a b : ℝ} (hx : x.toVal = some (xv : EReal))
    (hy : y.toVal = some (yv : EReal)) (hd : d.toVal = some (dv : EReal)) (hd0 : 0 < dv)
    {A B : ℕ → Encl} (hA : ECv A a) (hB : ECv B b) : ECv (linEncl x y d A B) ((xv * a + yv * b) / dv) := by
  obtain ⟨δ, hδ, h1⟩ := hA
  obtain ⟨ε, hε, h2⟩ := hB
  set c := (xv * a + yv * b) / dv with hc
  set η : ℕ → ℝ := fun w => (|xv| * δ w + |yv| * ε w) / dv with hη
  have hη0 : Tendsto η atTop (𝓝 0) := by
    have := ((hδ.const_mul |xv|).add (hε.const_mul |yv|)).div_const dv
    simpa using this
  refine ⟨fun w => η w + 4 * (|c| + η w) * (1 / 2 : ℝ) ^ w, ?_, fun w hw => ?_⟩
  · have := hη0.add (((hη0.const_add |c|).const_mul 4).mul tendsto_half_pow)
    simpa using this
  have : NeZero w := ⟨by omega⟩
  obtain ⟨s1, s2, hs1, hs2, hs3, hs4, hs5⟩ := scaleEnds_spec hx (h1 w hw)
  obtain ⟨t1, t2, ht1, ht2, ht3, ht4, ht5⟩ := scaleEnds_spec hy (h2 w hw)
  have hsum : ∀ {p q : AzBigExpFloat} {pv qv : ℝ}, p.toVal = some (pv : EReal) →
      q.toVal = some (qv : EReal) → ∀ mode, sumDivPrecRound [p, q] d w mode
        = roundVal w mode (some (((pv + qv) / dv : ℝ) : EReal)) := fun {p q pv qv} hp hq mode => by
    have hdv := fval_of_toVal_coe hd
    rw [sumDivPrecRound_eq _ (isFinite_of_toVal_coe hd) (by rw [hdv]; exact hd0), hdv]
    have hs : Spec.sum [p, q] = some ((pv + qv : ℝ) : EReal) := by
      simp only [Spec.sum, List.foldr_cons, List.foldr_nil, hp, hq, Option.bind_some]
      rw [← EReal.coe_zero, Spec.add_coe_coe, Option.bind_some, Spec.add_coe_coe, add_zero]
    rw [hs, Option.bind_some, Spec.div_coe_coe _ _ hd0.ne']
  obtain ⟨l, hl, hl1, hl2⟩ := roundVal_floor_abs w ((s1 + t1) / dv)
  obtain ⟨u, hu, hu1, hu2⟩ := roundVal_ceiling_abs w ((s2 + t2) / dv)
  have e1 : (s1 + t1) / dv ≤ c := div_le_div_of_nonneg_right (by linarith) hd0.le
  have e2 : c ≤ (s2 + t2) / dv := div_le_div_of_nonneg_right (by linarith) hd0.le
  have e3 : (s2 + t2) / dv - (s1 + t1) / dv ≤ η w := by
    rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hd0.le
  have hu0 : (0 : ℝ) < (1 / 2) ^ w := by positivity
  have a1 : |(s1 + t1) / dv| ≤ |c| + η w := by
    rw [abs_le]; constructor <;> linarith [neg_abs_le c, le_abs_self c]
  have a2 : |(s2 + t2) / dv| ≤ |c| + η w := by
    rw [abs_le]; constructor <;> linarith [neg_abs_le c, le_abs_self c]
  have a1' := mul_le_mul_of_nonneg_right a1 hu0.le
  have a2' := mul_le_mul_of_nonneg_right a2 hu0.le
  refine ⟨l, u, ?_, ?_, by linarith, by linarith, by linarith⟩
  · show (sumDivPrecRound _ d w .Floor).1.toVal = _; rw [hsum hs1 ht1]; exact hl
  · show (sumDivPrecRound _ d w .Ceiling).1.toVal = _; rw [hsum hs2 ht2]; exact hu

/-! ### The exponential -/

/-- `e^x` for an enclosure of `x`: one exponential if its width is at most `1`. -/
def expEnclOf (A : ℕ → Encl) (w : ℕ) : Encl :=
  if le (subPrecRound (A w).2 (A w).1 64 .Ceiling).1 one then expOfBracket (A w) w
  else ((expBracketAt (A w).1 w).1, (expBracketAt (A w).2 w).2)

theorem ECv.exp {A : ℕ → Encl} {x : ℝ} (hA : ECv A x) : ECv (expEnclOf A) (Real.exp x) := by
  obtain ⟨δ, hδ, h1⟩ := hA
  have hdiff : ∀ {w : ℕ} {lo hi : ℝ}, (A w).1.toVal = some (lo : EReal) → (A w).2.toVal = some (hi : EReal) →
      lo ≤ hi → (le (subPrecRound (A w).2 (A w).1 64 .Ceiling).1 one = true → hi - lo ≤ 1) ∧
        (hi - lo ≤ 1 / 2 → le (subPrecRound (A w).2 (A w).1 64 .Ceiling).1 one = true) :=
      fun {w lo hi} hlo hhi hle => by
    obtain ⟨r, hr, hr1, hr2⟩ := subCeiling_abs hhi hlo 64
    rw [le_eq_true_iff hr toVal_one']
    rw [abs_of_nonneg (by linarith)] at hr2
    have h5 : (2 : ℝ) * (1 / 2) ^ 64 ≤ 1 := by norm_num
    exact ⟨fun h => hr1.trans h, fun h => by nlinarith⟩
  refine ECv.of_eventually (ε := fun w => expOfBracketEps x (δ w) w) ?_ (fun w hw => ?_) ?_
  · unfold expOfBracketEps
    have := (tendsto_expEps x).add (((hδ.const_mul 24).add (tendsto_half_pow.div_const 4)).const_mul (Real.exp x))
    simpa using this
  · obtain ⟨lo, hi, hlo, hhi, h2, h3, h4⟩ := h1 w hw
    unfold expEnclOf
    split_ifs with h
    · obtain ⟨a, b, ha, hb, h5, h6, h7⟩ := expOfBracketBy_spec_width ln2Supplier_ln2Bracket hlo hhi h2 h3
        ((hdiff hlo hhi (h2.trans h3)).1 h) hw
      exact ⟨_, a, b, ha, hb, h5, h6, h7⟩
    · obtain ⟨a, -, ha, -, h5, -, -⟩ := expBracketAt_spec hlo hw
      obtain ⟨-, b, -, hb, -, h6, -⟩ := expBracketAt_spec hhi hw
      exact ⟨b - a, a, b, ha, hb, h5.trans (Real.exp_le_exp.mpr h2), (Real.exp_le_exp.mpr h3).trans h6, le_rfl⟩
  · filter_upwards [eventually_ge_atTop 64, hδ.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with w hw hw1
    obtain ⟨lo, hi, hlo, hhi, h2, h3, h4⟩ := h1 w hw
    have hle : hi - lo ≤ 1 := by linarith
    unfold expEnclOf
    rw [ite_eq_left ((hdiff hlo hhi (h2.trans h3)).2 (by linarith))]
    obtain ⟨a, b, ha, hb, h5, h6, h7⟩ := expOfBracketBy_spec_width ln2Supplier_ln2Bracket hlo hhi h2 h3 hle hw
    refine ⟨a, b, ha, hb, h5, h6, h7.trans ?_⟩
    unfold expOfBracketEps
    have := Real.exp_pos x
    gcongr

/-! ### The cosine and the sine -/

/-- The cosine, or the sine for `sn`. -/
noncomputable def cosSin (sn : Bool) (x : ℝ) : ℝ := if sn then Real.sin x else Real.cos x

theorem abs_cosSin_sub_le (sn : Bool) (x y : ℝ) : |cosSin sn x - cosSin sn y| ≤ |x - y| := by
  cases sn
  · exact Real.abs_cos_sub_cos_le x y
  · exact Real.abs_sin_sub_sin_le x y

theorem abs_cosSin_le_one (sn : Bool) (x : ℝ) : |cosSin sn x| ≤ 1 := by
  cases sn
  · exact Real.abs_cos_le_one x
  · exact Real.abs_sin_le_one x

/-- An enclosure of the cosine or sine of a float `|x| < 2^e`. -/
def cosSinAt (sn : Bool) (x : AzBigExpFloat) (e : AzInt) (w : ℕ) : Encl :=
  if sn then
    if x.isNegative then (-(sinBracket x e w).2, -(sinBracket x e w).1) else sinBracket x e w
  else cosBracket x e w

/-- The width of `cosSinAt`. -/
noncomputable def cosSinEps (sn : Bool) (e : AzInt) (w : ℕ) : ℝ := if sn then sinEps e w else cosEps e w

theorem cosSinAt_spec (sn : Bool) {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal))
    {e : AzInt} (he : |xv| < (2 : ℝ) ^ e.toInt) {w : ℕ} (hw : 64 ≤ w) :
    IsEnclW (cosSinAt sn x e w) (cosSin sn xv) (cosSinEps sn e w) := by
  have hs := toVal_sign_of_isNegative hx
  cases sn with
  | false => exact cosBracket_spec hx he hw
  | true =>
    obtain ⟨lo, hi, hlo, hhi, h1, h2, h3⟩ := sinBracket_spec hx he hw
    unfold cosSinAt cosSin cosSinEps
    simp only [↓reduceIte]
    split_ifs with h
    · rw [abs_of_neg (hs.1 h), Real.sin_neg] at h1 h2
      exact ⟨-hi, -lo, toVal_neg_of_coe hhi, toVal_neg_of_coe hlo, by linarith, by linarith, by linarith⟩
    · rw [abs_of_nonneg (hs.2 (by simpa using h))] at h1 h2
      exact ⟨lo, hi, hlo, hhi, h1, h2, h3⟩

/-- A bound `2^e` for the numbers enclosed by `A`, twice as large as the ends of `A 64`. -/
def enclExp (A : ℕ → Encl) : AzInt := max (expOf (A 64).1) (expOf (A 64).2) + 1

/-- The cosine or the sine of `x`, for an enclosure of `x`: that of the lower end, widened. -/
def trigEnclOf (sn : Bool) (A : ℕ → Encl) (w : ℕ) : Encl :=
  if lt (A w).1.abs (powerOf2 (enclExp A)) then
    Encl.widen w (cosSinAt sn (A w).1 (enclExp A) w)
      (Encl.exact (subPrecRound (A w).2 (A w).1 64 .Ceiling).1)
  else (-one, one)

theorem abs_fval_lt_expOf {x : AzBigExpFloat} (hx : x.isFinite = true) :
    |fval x| < (2 : ℝ) ^ (expOf x).toInt := by
  by_cases h : x.isNormal = true
  · exact (abs_fval_bounds h).2
  · cases x <;> simp_all [isNormal, isFinite]
    rw [show fval .zero = 0 from rfl, abs_zero]; positivity

theorem ECv.trig (sn : Bool) {A : ℕ → Encl} {x : ℝ} (hA : ECv A x) :
    ECv (trigEnclOf sn A) (cosSin sn x) := by
  obtain ⟨δ, hδ, h1⟩ := hA
  set e := enclExp A with he
  have heps1 : ∀ {w : ℕ}, 64 ≤ w → cosSinEps sn e w ≤ 1 := fun {w} hw => by
    unfold cosSinEps; split_ifs; exacts [sinEps_le_one e hw, cosEps_le_one e hw]
  have hepst : Tendsto (cosSinEps sn e) atTop (𝓝 0) := by
    unfold cosSinEps; split_ifs; exacts [tendsto_sinEps e, tendsto_cosEps e]
  have hcond : ∀ {w : ℕ} {lo : ℝ}, (A w).1.toVal = some (lo : EReal) →
      (lt (A w).1.abs (powerOf2 e) = true ↔ |lo| < (2 : ℝ) ^ e.toInt) := fun {w lo} hlo => by
    have h := toVal_abs_of_isFinite (isFinite_of_toVal_coe hlo)
    rw [fval_of_toVal_coe hlo] at h
    exact lt_eq_true_iff h (toVal_powerOf2 e)
  -- the bound is valid for `x`, with a margin
  have hxe : |x| < (2 : ℝ) ^ e.toInt := by
    obtain ⟨lo, hi, hlo, hhi, h2, h3, -⟩ := h1 64 le_rfl
    have b1 := abs_fval_lt_expOf (isFinite_of_toVal_coe hlo)
    have b2 := abs_fval_lt_expOf (isFinite_of_toVal_coe hhi)
    rw [fval_of_toVal_coe hlo] at b1
    rw [fval_of_toVal_coe hhi] at b2
    have hm : ∀ {k : AzInt}, k ≤ max (expOf (A 64).1) (expOf (A 64).2) →
        (2 : ℝ) ^ k.toInt ≤ (2 : ℝ) ^ e.toInt := fun {k} hk => by
      refine zpow_le_zpow_right₀ (by norm_num) ?_
      have := azInt_toInt_mono hk
      rw [he, enclExp, AzInt.toInt_add, AzInt.toInt_one]; omega
    have c1 := b1.trans_le (hm (le_max_left _ _))
    have c2 := b2.trans_le (hm (le_max_right _ _))
    rw [abs_lt] at c1 c2 ⊢
    exact ⟨by linarith [c1.1], by linarith [c2.2]⟩
  have main : ∀ w, 64 ≤ w → lt (A w).1.abs (powerOf2 e) = true →
      IsEnclW (Encl.widen w (cosSinAt sn (A w).1 e w) (Encl.exact (subPrecRound (A w).2 (A w).1 64 .Ceiling).1))
        (cosSin sn x) (cosSinEps sn e w + 4 * δ w + 8 * (2 + 2 * δ w) * (1 / 2 : ℝ) ^ w) := fun w hw hc => by
    obtain ⟨lo, hi, hlo, hhi, h2, h3, h4⟩ := h1 w hw
    have hat := cosSinAt_spec sn hlo ((hcond hlo).mp hc) hw
    obtain ⟨r, hr, hr1, hr2⟩ := subCeiling_abs hhi hlo 64
    have h0 : 0 ≤ hi - lo := by linarith
    rw [abs_of_nonneg h0] at hr2
    have hr3 : r ≤ 2 * δ w := by
      have : (2 : ℝ) * (hi - lo) * (1 / 2) ^ 64 ≤ hi - lo := by
        have h5 : (2 : ℝ) * (1 / 2) ^ 64 ≤ 1 := by norm_num
        nlinarith
      linarith
    have hr0 : 0 ≤ r := h0.trans hr1
    have hz : |cosSin sn x - cosSin sn lo| ≤ r := by
      refine (abs_cosSin_sub_le sn x lo).trans ?_
      rw [abs_of_nonneg (by linarith)]; linarith
    obtain ⟨l, u, hl, hu, h5, h6, h7⟩ := hat.widen0 (isEncl0W_exact hr hr0) hz (M := 1 + r)
      ((abs_cosSin_le_one sn lo).trans (by linarith)) (by linarith) (heps1 hw) (by norm_num) hw
    refine ⟨l, u, hl, hu, h5, h6, h7.trans ?_⟩
    have hu0 : (0 : ℝ) < (1 / 2) ^ w := by positivity
    have := mul_le_mul_of_nonneg_right (show 8 * (1 + r + 1) ≤ 8 * (2 + 2 * δ w) by linarith) hu0.le
    linarith
  refine ECv.of_eventually (ε := fun w => cosSinEps sn e w + 4 * δ w + 8 * (2 + 2 * δ w) * (1 / 2 : ℝ) ^ w)
    ?_ (fun w hw => ?_) ?_
  · have := (hepst.add (hδ.const_mul 4)).add
      ((((hδ.const_mul 2).const_add 2).const_mul 8).mul tendsto_half_pow)
    simpa using this
  · unfold trigEnclOf
    split_ifs with hc
    · exact ⟨_, main w hw hc⟩
    · obtain ⟨h2, h3⟩ := abs_le.mp (abs_cosSin_le_one sn x)
      exact ⟨2, -1, 1, toVal_neg_of_coe toVal_one', toVal_one', h2, h3, by norm_num⟩
  · have hm : 0 < (2 : ℝ) ^ e.toInt - |x| := by linarith
    filter_upwards [eventually_ge_atTop 64, hδ.eventually (gt_mem_nhds hm)] with w hw hw1
    obtain ⟨lo, hi, hlo, hhi, h2, h3, h4⟩ := h1 w hw
    have hc : lt (A w).1.abs (powerOf2 e) = true := by
      refine (hcond hlo).mpr ?_
      have := abs_sub_abs_le_abs_sub lo x
      rw [abs_of_nonpos (show lo - x ≤ 0 by linarith)] at this
      linarith
    unfold trigEnclOf
    rw [ite_eq_left hc]
    exact main w hw hc

/-! ### The product -/

/-- `e^x cos y`, or `e^x sin y` for `sn`, for enclosures of `x` and `y`. -/
def expTrigEncl (sn : Bool) (A B : ℕ → Encl) : ℕ → Encl := prodEncl (expEnclOf A) (trigEnclOf sn B)

theorem expTrigEncl_eCv (sn : Bool) {A B : ℕ → Encl} {x y : ℝ} (hA : ECv A x) (hB : ECv B y) :
    ECv (expTrigEncl sn A B) (Real.exp x * cosSin sn y) :=
  hA.exp.prod (Real.exp_pos x).le (hB.trig sn)

end Azurite.AzBigExpFloat
