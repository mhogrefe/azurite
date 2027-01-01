/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.TanhParts
public import Azurite.Theory.Transcendental.RecipTrig

@[expose] public section

/-!
# The parts of `sec z`, `csc z` and `cot z`

For `z = a + ib` with finite `a ≠ 0` and `b ≠ 0`,

  `sec z = (cos a cosh b + i sin a sinh b) / (cos² a + sinh² b)`,
  `csc z = (sin a cosh b − i cos a sinh b) / (sin² a + sinh² b)`,
  `cot z = (sin a cos a − i sinh b cosh b) / (sin² a + sinh² b)`.

`recipPartRound cs im a b` is a part of `sec`, or of `csc` for `cs`, and `cotPartRound im a b` a part of `cot`, correctly rounded; the
minus signs are left out.  The parts are irrational, so the certified loops end.  They use the quotients of enclosures
(`recipEncl`, `cotEncl`), whose divisor is a sum of squares and at least `b²`.  Next to short numbers there is a second bracket:

* for small `a` and `b`, the parts of `sec z` are next to `1` and `ab`, and those of `csc z` and `cot z` next to those of `1/z`,
  `a/(a² + b²)` and `b/(a² + b²)`, which can be short, as `1/(2ε)` for `a = b = ε`.  The difference is an exact quotient, formed from
  the series of `TrigSeries.lean`, and enclosed with a small relative error (`secSmallEncl`, `cscSmallEncl`, `cotSmallEncl`).
  The first terms are
  `sec z = 1 + z²/2 + 5z⁴/24 + 61z⁶/720 + …`, `csc z = 1/z + z/6 + …`, `cot z = 1/z − z/3 − …`; for `|a| = |b|` the real part of `z²`
  and the imaginary part of `z⁴` are `0`, so that later terms decide: `sec (ε + εi) = 1 − 5ε⁴/6 + (ε² − 61ε⁶/90) i`, up to smaller terms.
  The sum `a² + b²` is never formed, since the exponents of `a` and `b` can be very different (`quotApprox`);
* for large `|b|` the imaginary part of `cot z` is next to `±1` (`cotLargeEncl`, `cotFar?`), as the real part of `tanh`:
  `cotPart_eq_tanhPart`.
-/

namespace Azurite.AzBigExpFloat

open Filter Topology

variable {a b : AzBigExpFloat}

/-! ### The general enclosures -/

/-- The enclosures of `D = f(a)² + sinh² b`, `f` the sine for `cs` and the cosine otherwise, with lower ends at least `b²`. -/
def recipDenEncl (cs : Bool) (a b : AzBigExpFloat) : ℕ → Encl := fun w =>
  let d := linEncl one one one (sqEncl (sinCosEncl cs a)) (sqEncl (hypEncl true b)) w
  (maxOf d.1 (exactMul b b), d.2)

theorem recipDenEncl_eCv (cs : Bool) (ha : a.isNormal = true) (hb : b.isNormal = true) :
    ECv (recipDenEncl cs a b) ((if cs then Real.sin (fval a) else Real.cos (fval a)) ^ 2 + Real.sinh (fval b) ^ 2) ∧
      ∀ w, 64 ≤ w → ∃ l : ℝ, (recipDenEncl cs a b w).1.toVal = some (l : EReal) ∧ fval b ^ 2 ≤ l := by
  have hbf := ((isNormal_iff_isFinite_ne_zero b).mp hb).1
  have hS := (hypEncl_eCv true hbf).sq
  simp only [↓reduceIte] at hS
  have h := ECv.lin toVal_one' toVal_one' toVal_one' one_pos (sinCosEncl_eCv cs ha).sq hS
  rw [div_one, one_mul, one_mul] at h
  have hbb := toVal_exactMul_coe (toVal_of_isFinite hbf) (toVal_of_isFinite hbf)
  rw [← pow_two] at hbb
  have h1 : fval b ^ 2 ≤ Real.sinh (fval b) ^ 2 := by
    rw [← sq_abs (fval b), ← sq_abs (Real.sinh _), Real.abs_sinh]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.self_le_sinh_iff.mpr (abs_nonneg _)) 2
  refine ⟨h.maxLow hbb (by nlinarith [sq_nonneg (if cs then Real.sin (fval a) else Real.cos (fval a))]), fun w hw => ?_⟩
  obtain ⟨ε, -, h'⟩ := h
  obtain ⟨lo, hi, hlo, -, -⟩ := h' w hw
  exact ⟨_, toVal_maxOf hlo hbb, le_max_right _ _⟩

theorem fval_sq_pos (hb : b.isNormal = true) : 0 < fval b ^ 2 := by
  have := fval_normal_ne_zero hb
  positivity

/-- The enclosures of `recipPart cs im a b`. -/
def recipEncl (cs im : Bool) (a b : AzBigExpFloat) : ℕ → Encl :=
  divEncl (trigHypEncl (cs != im) im a b) (recipDenEncl cs a b)

theorem recipEncl_eCv (cs im : Bool) (ha : a.isNormal = true) (hb : b.isNormal = true) :
    ECv (recipEncl cs im a b) (recipPart cs im (fval a) (fval b)) := by
  obtain ⟨h1, h2⟩ := recipDenEncl_eCv cs ha hb
  exact (trigHypEncl_eCv (cs != im) im ha hb).div h1 (fval_sq_pos hb) h2

/-- The enclosures of `cotPart im a b`. -/
def cotEncl (im : Bool) (a b : AzBigExpFloat) : ℕ → Encl :=
  divEncl (linEncl one zero two (if im then hypEncl true (dbl b) else sinEncl (dbl a)) (fun _ => (zero, zero)))
    (recipDenEncl true a b)

theorem cotEncl_eCv (im : Bool) (ha : a.isNormal = true) (hb : b.isNormal = true) :
    ECv (cotEncl im a b) (cotPart im (fval a) (fval b)) := by
  obtain ⟨h1, h2⟩ := recipDenEncl_eCv true ha hb
  obtain ⟨a1, a2⟩ := dbl_spec ha
  obtain ⟨b1, b2⟩ := dbl_spec hb
  have hz : zero.toVal = some ((0 : ℝ) : EReal) := by rw [toVal_zero, EReal.coe_zero]
  have hN : ECv (if im then hypEncl true (dbl b) else sinEncl (dbl a))
      (if im then Real.sinh (2 * fval b) else Real.sin (2 * fval a)) := by
    cases im
    · simpa only [Bool.false_eq_true, ↓reduceIte, a2] using sinEncl_eCv a1
    · simpa only [↓reduceIte, b2] using hypEncl_eCv true ((isNormal_iff_isFinite_ne_zero _).mp b1).1
  have h := (ECv.lin toVal_one' hz toVal_two' two_pos hN (ECv.exact hz)).div h1 (fval_sq_pos hb) h2
  unfold cotEncl
  convert h using 1
  unfold cotPart
  simp only [↓reduceIte]
  congr 1
  cases im <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [Real.sin_two_mul]; ring
  · rw [Real.sinh_two_mul]; ring

/-! ### Enclosures at one precision -/

/-- An exact number. -/
def ptEncl (x : AzBigExpFloat) : Encl := (x, x)

theorem ptEncl_spec {x : AzBigExpFloat} {v : ℝ} (h : x.toVal = some (v : EReal)) : IsEncl (ptEncl x) v :=
  ⟨v, v, h, h, le_rfl, le_rfl⟩

/-- `x − y`. -/
def enclSubAny (W : ℕ) (x y : Encl) : Encl := enclAddAny W x (-y.2, -y.1)

theorem enclSubAny_spec {x y : Encl} {u v : ℝ} (hx : IsEncl x u) (hy : IsEncl y v) {W : ℕ} (hW : W ≠ 0) :
    IsEncl (enclSubAny W x y) (u - v) := by
  rw [sub_eq_add_neg]; exact enclAddAny_spec hx (isEncl_neg hy) hW

/-- `x / d` for an enclosure of `d` that shows `d > 0`. -/
def enclDivPos? (W : ℕ) (x d : Encl) : Option Encl :=
  if lt zero d.1 then some (enclMulAny W x ((divPrecRound one d.2 W .Floor).1, (divPrecRound one d.1 W .Ceiling).1)) else none

theorem enclDivPos?_spec {x d : Encl} {u v : ℝ} (hx : IsEncl x u) (hd : IsEncl d v) {W : ℕ} (hW : W ≠ 0) {q : Encl}
    (hq : enclDivPos? W x d = some q) : IsEncl q (u / v) := by
  have : NeZero W := ⟨hW⟩
  obtain ⟨l, h, hl, hh, h1, h2⟩ := hd
  have hz : zero.toVal = some ((0 : ℝ) : EReal) := by rw [toVal_zero, EReal.coe_zero]
  unfold enclDivPos? at hq
  by_cases hc : lt zero d.1 = true
  swap
  · rw [ite_eq_right hc] at hq; exact absurd hq (by simp)
  rw [ite_eq_left hc, Option.some.injEq] at hq
  have hl0 := (lt_eq_true_iff hz hl).mp hc
  have hv0 : 0 < v := by linarith
  obtain ⟨f, e1, e2, -⟩ := divFloor_abs toVal_one' hh (by linarith : h ≠ 0) W
  obtain ⟨c, e3, e4, -⟩ := divCeiling_abs toVal_one' hl hl0.ne' W
  rw [← hq, div_eq_mul_one_div]
  exact enclMulAny_spec hx ⟨f, c, e1, e3, e2.trans (one_div_le_one_div_of_le hv0 h2),
    (one_div_le_one_div_of_le hl0 h1).trans e4⟩ hW

theorem isEnclW_of_isEncl {q : Encl} {x : ℝ} (h : IsEncl q x) : ∃ δ, IsEnclW q x δ := by
  obtain ⟨lo, hi, h1, h2, h3, h4⟩ := h
  exact ⟨hi - lo, lo, hi, h1, h2, h3, h4, le_rfl⟩

theorem isEncl_of_isEnclW {q : Encl} {x δ : ℝ} (h : IsEnclW q x δ) : IsEncl q x := by
  obtain ⟨lo, hi, h1, h2, h3, h4, -⟩ := h
  exact ⟨lo, hi, h1, h2, h3, h4⟩

/-- The bracket `c + q`. -/
theorem isBracket_listApprox_encl {c : AzBigExpFloat} (hc : c.isFinite = true) {q : Encl} {x : ℝ}
    (h : IsEncl q (x - fval c)) {W : ℕ} (hW : 64 ≤ W) : IsBracket (listApprox [c] (fun _ => q) W) x := by
  obtain ⟨δ, h'⟩ := isEnclW_of_isEncl h
  obtain ⟨lv, hv, h1, h2, h3, h4, -⟩ := listApprox_spec (l := [c]) (A := fun _ => q)
    (fun x hx => by rw [List.mem_singleton] at hx; rw [hx]; exact hc) h' hW
  rw [realSum_cons, realSum_nil, add_zero, add_sub_cancel] at h3 h4
  exact ⟨lv, hv, h1, h2, h3, h4⟩

/-- The bracket `c / (a² + b²) + q`; the sum of the squares is not formed. -/
def quotApprox (c a b : AzBigExpFloat) (q : Encl) (W : ℕ) : Roundable × Roundable :=
  let u := exactMul a a
  let v := exactMul b b
  let r := fun t => fun p mode => sumQuotPrecRound [c, exactMul u t, exactMul v t] [u, v] p mode
  (r (strictLow q W), r q.2)

theorem quotApprox_spec {c : AzBigExpFloat} (hc : c.isFinite = true) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h0 : 0 < fval a ^ 2 + fval b ^ 2) {q : Encl} {x : ℝ} (h : IsEncl q (x - fval c / (fval a ^ 2 + fval b ^ 2))) {W : ℕ}
    (hW : 64 ≤ W) : IsBracket (quotApprox c a b q W) x := by
  obtain ⟨δ, h'⟩ := isEnclW_of_isEncl h
  obtain ⟨l, e1, e2, r, e3, e4, -⟩ := strictLow_spec h' hW
  have hu := toVal_exactMul_coe (toVal_of_isFinite ha) (toVal_of_isFinite ha)
  have hv := toVal_exactMul_coe (toVal_of_isFinite hb) (toVal_of_isFinite hb)
  have key : ∀ {t : AzBigExpFloat} {v' : ℝ}, t.toVal = some (v' : EReal) →
      Rounds (fun p mode => sumQuotPrecRound [c, exactMul (exactMul a a) t, exactMul (exactMul b b) t]
        [exactMul a a, exactMul b b] p mode) (fval c / (fval a ^ 2 + fval b ^ 2) + v') := fun {t v'} ht p _ mode => by
    have h1 := toVal_exactMul_coe hu ht
    have h2 := toVal_exactMul_coe hv ht
    have hy : realSum [exactMul a a, exactMul b b] = fval a ^ 2 + fval b ^ 2 := by
      rw [realSum_cons, realSum_cons, realSum_nil, fval_of_toVal_coe hu, fval_of_toVal_coe hv]; ring
    have hx : realSum [c, exactMul (exactMul a a) t, exactMul (exactMul b b) t]
        = fval c + (fval a ^ 2 + fval b ^ 2) * v' := by
      rw [realSum_cons, realSum_cons, realSum_cons, realSum_nil, fval_of_toVal_coe h1, fval_of_toVal_coe h2]; ring
    beta_reduce
    rw [sumQuotPrecRound_eq (fun x hx => ?_) (fun x hx => ?_) (by rw [hy]; exact h0), hx, hy]
    · congr 4
      field_simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      exacts [hc, isFinite_of_toVal_coe h1, isFinite_of_toVal_coe h2]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      exacts [isFinite_of_toVal_coe hu, isFinite_of_toVal_coe hv]
  exact ⟨_, _, key e1, key e3, by linarith, by linarith⟩

/-! ### Small arguments -/

theorem trigSeriesEncl_isEncl (sn sh : Bool) (ha : a.isNormal = true) (hb : b.isNormal = true)
    (hg : normExp b a ≤ AzInt.ofInt (-8)) {t : AzBigExpFloat} (ht : t.isFinite = true) {W : ℕ} (hW : 64 ≤ W) :
    IsEncl (trigSeriesEncl sn sh a b (normExp b a) t W)
      ((if sn then Real.sin (fval a) else Real.cos (fval a)) * (if sh then Real.sinh (fval b) else Real.cosh (fval b))
        - (if sn || sh then 0 else 1) - fval t) := by
  have hbf := ((isNormal_iff_isFinite_ne_zero b).mp hb).1
  have hg' : (normExp b a).toInt ≤ -1 := by
    have h1 := azInt_toInt_mono hg
    rw [AzInt.toInt_ofInt] at h1
    omega
  have := isEncl_of_isEnclW (trigSeriesEncl_spec sn sh ha hbf hg' (expOf_le_normExp b a) (norm_le_normExp hbf ha) ht
    (w := W) (by omega))
  rwa [trigRest_eq] at this

/-- The difference between a part of `sec (a + bi)` and `1` or `ab`, for small `a` and `b`.  With `cos a cosh b = 1 + n` and
`sin a sinh b = ab + m = M` it is `−(n + n² + M²) / D` or `(m − ab δ) / D`, where `D = 1 + δ` and `δ = 2n + n² + M²`. -/
def secSmallEncl (im : Bool) (a b : AzBigExpFloat) (W : ℕ) : Option Encl :=
  let g := normExp b a
  let ab := exactMul a b
  let n := trigSeriesEncl false false a b g zero W
  let m := trigSeriesEncl true true a b g ab W
  let M := enclAddAny W m (ptEncl ab)
  let s := enclAddAny W (enclMulAny W n n) (enclMulAny W M M)
  let δ := enclAddAny W (enclAddAny W n n) s
  let x := if im then enclSubAny W m (enclMulAny W (ptEncl ab) δ) else enclSubAny W (ptEncl zero) (enclAddAny W n s)
  enclDivPos? W x (enclAddAny W (ptEncl one) δ)

theorem secSmallEncl_spec (im : Bool) (ha : a.isNormal = true) (hb : b.isNormal = true)
    (hg : normExp b a ≤ AzInt.ofInt (-8)) {W : ℕ} (hW : 64 ≤ W) {q : Encl} (hq : secSmallEncl im a b W = some q) :
    IsEncl q (recipPart false im (fval a) (fval b) - fval (if im then exactMul a b else one)) := by
  have hW0 : W ≠ 0 := by omega
  have haf := ((isNormal_iff_isFinite_ne_zero a).mp ha).1
  have hbf := ((isNormal_iff_isFinite_ne_zero b).mp hb).1
  have hab := toVal_exactMul_coe (toVal_of_isFinite haf) (toVal_of_isFinite hbf)
  have hz : zero.toVal = some ((0 : ℝ) : EReal) := by rw [toVal_zero, EReal.coe_zero]
  have hn := trigSeriesEncl_isEncl false false ha hb hg (t := zero) rfl hW
  have hm := trigSeriesEncl_isEncl true true ha hb hg (isFinite_of_toVal_coe hab) hW
  rw [fval_of_toVal_coe hz] at hn
  rw [fval_of_toVal_coe hab] at hm
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_self, sub_zero] at hn hm
  have hM := enclAddAny_spec hm (ptEncl_spec hab) hW0
  have hs := enclAddAny_spec (enclMulAny_spec hn hn hW0) (enclMulAny_spec hM hM hW0) hW0
  have hδ := enclAddAny_spec (enclAddAny_spec hn hn hW0) hs hW0
  have hD := enclAddAny_spec (ptEncl_spec toVal_one') hδ hW0
  have hdp := recip_den_pos (Real.cos (fval a)) (fval_normal_ne_zero hb)
  have c1 := Real.sin_sq_add_cos_sq (fval a)
  have c2 := Real.cosh_sq (fval b)
  have e : 1 + (Real.cos (fval a) * Real.cosh (fval b) - 1 + (Real.cos (fval a) * Real.cosh (fval b) - 1)
      + ((Real.cos (fval a) * Real.cosh (fval b) - 1) * (Real.cos (fval a) * Real.cosh (fval b) - 1)
        + (Real.sin (fval a) * Real.sinh (fval b) - fval a * fval b + fval a * fval b)
          * (Real.sin (fval a) * Real.sinh (fval b) - fval a * fval b + fval a * fval b)))
      = Real.cos (fval a) ^ 2 + Real.sinh (fval b) ^ 2 := by
    linear_combination Real.cos (fval a) ^ 2 * c2 + Real.sinh (fval b) ^ 2 * c1
  rw [e] at hD
  unfold recipPart
  cases im
  · have h := enclDivPos?_spec (enclSubAny_spec (ptEncl_spec hz) (enclAddAny_spec hn hs hW0) hW0) hD hW0 hq
    simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, fval_of_toVal_coe toVal_one']
    rw [div_sub_one hdp.ne']
    convert h using 1
    congr 1
    linear_combination Real.cos (fval a) ^ 2 * c2 + Real.sinh (fval b) ^ 2 * c1
  · have h := enclDivPos?_spec (enclSubAny_spec hm (enclMulAny_spec (ptEncl_spec hab) hδ hW0) hW0) hD hW0 hq
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.bne_true, Bool.not_false, fval_of_toVal_coe hab]
    rw [div_sub' hdp.ne']
    convert h using 1
    congr 1
    linear_combination (fval a * fval b) * (Real.cos (fval a) ^ 2 * c2 + Real.sinh (fval b) ^ 2 * c1)

/-- With `sin a cosh b = a + n`, `cos a sinh b = b + m` and `R = a² + b²`: enclosures of `n`, `m`, `R`, and
`δ = sin² a + sinh² b − R = 2an + 2bm + n² + m²`. -/
def cscData (a b : AzBigExpFloat) (W : ℕ) : Encl × Encl × Encl × Encl :=
  let g := normExp b a
  let n := trigSeriesEncl true false a b g a W
  let m := trigSeriesEncl false true a b g b W
  (n, m, enclAddAny W (ptEncl (exactMul a a)) (ptEncl (exactMul b b)),
    enclAddAny W (enclAddAny W (enclMulAny W (ptEncl (dbl a)) n) (enclMulAny W (ptEncl (dbl b)) m))
      (enclAddAny W (enclMulAny W n n) (enclMulAny W m m)))

theorem cscData_spec (ha : a.isNormal = true) (hb : b.isNormal = true) (hg : normExp b a ≤ AzInt.ofInt (-8)) {W : ℕ}
    (hW : 64 ≤ W) : IsEncl (cscData a b W).1 (Real.sin (fval a) * Real.cosh (fval b) - fval a) ∧
      IsEncl (cscData a b W).2.1 (Real.cos (fval a) * Real.sinh (fval b) - fval b) ∧
      IsEncl (cscData a b W).2.2.1 (fval a ^ 2 + fval b ^ 2) ∧
      IsEncl (cscData a b W).2.2.2 (Real.sin (fval a) ^ 2 + Real.sinh (fval b) ^ 2 - (fval a ^ 2 + fval b ^ 2)) := by
  have hW0 : W ≠ 0 := by omega
  have haf := ((isNormal_iff_isFinite_ne_zero a).mp ha).1
  have hbf := ((isNormal_iff_isFinite_ne_zero b).mp hb).1
  have hn := trigSeriesEncl_isEncl true false ha hb hg haf hW
  have hm := trigSeriesEncl_isEncl false true ha hb hg hbf hW
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.or_true, sub_zero] at hn hm
  obtain ⟨a1, a2⟩ := dbl_spec ha
  obtain ⟨b1, b2⟩ := dbl_spec hb
  have da := toVal_of_isFinite ((isNormal_iff_isFinite_ne_zero _).mp a1).1
  have db := toVal_of_isFinite ((isNormal_iff_isFinite_ne_zero _).mp b1).1
  rw [a2] at da
  rw [b2] at db
  have hR := enclAddAny_spec (ptEncl_spec (toVal_exactMul_coe (toVal_of_isFinite haf) (toVal_of_isFinite haf)))
    (ptEncl_spec (toVal_exactMul_coe (toVal_of_isFinite hbf) (toVal_of_isFinite hbf))) hW0
  rw [← pow_two, ← pow_two] at hR
  refine ⟨hn, hm, hR, ?_⟩
  have h := enclAddAny_spec (enclAddAny_spec (enclMulAny_spec (ptEncl_spec da) hn hW0)
    (enclMulAny_spec (ptEncl_spec db) hm hW0) hW0) (enclAddAny_spec (enclMulAny_spec hn hn hW0)
      (enclMulAny_spec hm hm hW0) hW0) hW0
  have c1 := Real.sin_sq_add_cos_sq (fval a)
  have c2 := Real.cosh_sq (fval b)
  have e : ∀ u v : ℝ, u = v → IsEncl (enclAddAny W (enclAddAny W
      (enclMulAny W (ptEncl (dbl a)) (trigSeriesEncl true false a b (normExp b a) a W))
      (enclMulAny W (ptEncl (dbl b)) (trigSeriesEncl false true a b (normExp b a) b W)))
      (enclAddAny W (enclMulAny W (trigSeriesEncl true false a b (normExp b a) a W) (trigSeriesEncl true false a b (normExp b a) a W))
        (enclMulAny W (trigSeriesEncl false true a b (normExp b a) b W) (trigSeriesEncl false true a b (normExp b a) b W)))) v →
      IsEncl (cscData a b W).2.2.2 u := fun u v h h' => by rw [h]; exact h'
  refine e _ _ ?_ h
  linear_combination -(Real.sin (fval a) ^ 2) * c2 - Real.sinh (fval b) ^ 2 * c1

/-- The difference between `recipPart true im a b` and `a/R` or `b/R`, for small `a` and `b`. -/
def cscSmallEncl (im : Bool) (a b : AzBigExpFloat) (W : ℕ) : Option Encl :=
  let d := cscData a b W
  let x := enclSubAny W (enclMulAny W d.2.2.1 (if im then d.2.1 else d.1)) (enclMulAny W (ptEncl (if im then b else a)) d.2.2.2)
  enclDivPos? W x (enclMulAny W (enclAddAny W d.2.2.1 d.2.2.2) d.2.2.1)

theorem cscSmallEncl_spec (im : Bool) (ha : a.isNormal = true) (hb : b.isNormal = true)
    (hg : normExp b a ≤ AzInt.ofInt (-8)) {W : ℕ} (hW : 64 ≤ W) {q : Encl} (hq : cscSmallEncl im a b W = some q) :
    IsEncl q (recipPart true im (fval a) (fval b) - fval (if im then b else a) / (fval a ^ 2 + fval b ^ 2)) := by
  have hW0 : W ≠ 0 := by omega
  obtain ⟨h1, h2, h3, h4⟩ := cscData_spec ha hb hg hW
  have hl : (if im then b else a).toVal = some ((fval (if im then b else a) : ℝ) : EReal) := by
    cases im
    · exact toVal_of_isFinite ((isNormal_iff_isFinite_ne_zero a).mp ha).1
    · exact toVal_of_isFinite ((isNormal_iff_isFinite_ne_zero b).mp hb).1
  have hc : IsEncl (if im then (cscData a b W).2.1 else (cscData a b W).1)
      (if im then Real.cos (fval a) * Real.sinh (fval b) - fval b else Real.sin (fval a) * Real.cosh (fval b) - fval a) := by
    cases im
    · exact h1
    · exact h2
  have h := enclDivPos?_spec (enclSubAny_spec (enclMulAny_spec h3 hc hW0) (enclMulAny_spec (ptEncl_spec hl) h4 hW0) hW0)
    (enclMulAny_spec (enclAddAny_spec h3 h4 hW0) h3 hW0) hW0 hq
  convert h using 1
  have hdp := recip_den_pos (Real.sin (fval a)) (fval_normal_ne_zero hb)
  have hR : 0 < fval a ^ 2 + fval b ^ 2 := by have := fval_sq_pos hb; positivity
  rw [add_sub_cancel]
  unfold recipPart
  simp only [↓reduceIte]
  rw [div_sub_div _ _ hdp.ne' hR.ne']
  congr 1
  cases im <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_bne, Bool.not_false, Bool.not_true] <;> ring

/-- The difference between `cotPart im a b` and `a/R` or `b/R`, for small `a` and `b`. -/
def cotSmallEncl (im : Bool) (a b : AzBigExpFloat) (W : ℕ) : Option Encl :=
  let d := cscData a b W
  let s := if im then sinhSubEncl (dbl b) W else sinSubEncl (dbl a) W
  let x := enclSubAny W (enclMulAny W d.2.2.1 s) (enclMulAny W (ptEncl (if im then dbl b else dbl a)) d.2.2.2)
  enclDivPos? W x (enclMulAny W (ptEncl two) (enclMulAny W (enclAddAny W d.2.2.1 d.2.2.2) d.2.2.1))

theorem cotSmallEncl_spec (im : Bool) (ha : a.isNormal = true) (hb : b.isNormal = true)
    (hg : normExp b a ≤ AzInt.ofInt (-8)) {W : ℕ} (hW : 64 ≤ W) {q : Encl} (hq : cotSmallEncl im a b W = some q) :
    IsEncl q (cotPart im (fval a) (fval b) - fval (if im then b else a) / (fval a ^ 2 + fval b ^ 2)) := by
  have hW0 : W ≠ 0 := by omega
  obtain ⟨-, -, h3, h4⟩ := cscData_spec ha hb hg hW
  obtain ⟨a1, a2⟩ := dbl_spec ha
  obtain ⟨b1, b2⟩ := dbl_spec hb
  have da := toVal_of_isFinite ((isNormal_iff_isFinite_ne_zero _).mp a1).1
  have db := toVal_of_isFinite ((isNormal_iff_isFinite_ne_zero _).mp b1).1
  rw [a2] at da
  rw [b2] at db
  have hs : IsEncl (if im then sinhSubEncl (dbl b) W else sinSubEncl (dbl a) W)
      (if im then Real.sinh (2 * fval b) - 2 * fval b else Real.sin (2 * fval a) - 2 * fval a) := by
    cases im
    · have := isEncl_of_eCv (sinSubEncl_eCv a1) hW
      simpa only [Bool.false_eq_true, ↓reduceIte, a2] using this
    · have := isEncl_of_eCv (sinhSubEncl_eCv ((isNormal_iff_isFinite_ne_zero _).mp b1).1) hW
      simpa only [↓reduceIte, b2] using this
  have hl : (if im then dbl b else dbl a).toVal = some ((if im then 2 * fval b else 2 * fval a : ℝ) : EReal) := by
    cases im
    · exact da
    · exact db
  have h := enclDivPos?_spec (enclSubAny_spec (enclMulAny_spec h3 hs hW0) (enclMulAny_spec (ptEncl_spec hl) h4 hW0) hW0)
    (enclMulAny_spec (ptEncl_spec toVal_two') (enclMulAny_spec (enclAddAny_spec h3 h4 hW0) h3 hW0) hW0) hW0 hq
  convert h using 1
  have hdp := recip_den_pos (Real.sin (fval a)) (fval_normal_ne_zero hb)
  have hR : 0 < fval a ^ 2 + fval b ^ 2 := by have := fval_sq_pos hb; positivity
  rw [add_sub_cancel]
  unfold cotPart
  rw [div_sub_div _ _ hdp.ne' hR.ne', ← mul_div_mul_left _ _ (two_ne_zero (α := ℝ))]
  congr 1
  cases im <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [Real.sin_two_mul]; ring
  · rw [Real.sinh_two_mul]; ring

/-! ### Large `|b|`: the imaginary part of the cotangent is next to `±1` -/

theorem cotPart_eq_tanhPart (x y : ℝ) : cotPart true x y = tanhPart false y (x + Real.pi / 2) ∧
    cotPart false x y = -tanhPart true y (x + Real.pi / 2) := by
  unfold cotPart tanhPart
  rw [Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, neg_sq, add_comm (Real.sinh y ^ 2)]
  constructor
  · simp
  · simp only [Bool.false_eq_true, ↓reduceIte]; ring

/-- The enclosures of the difference between `cotPart true a b` and the sign of `b`: `∓(e^(∓2b) − cos 2a) / 2D`. -/
def cotLargeEncl (a b : AzBigExpFloat) : ℕ → Encl :=
  let s := if b.isNegative then one else -one
  divEncl (linEncl s (-s) two (expBracketAt (if b.isNegative then dbl b else -dbl b)) (sinCosEncl false (dbl a)))
    (recipDenEncl true a b)

theorem cotLargeEncl_eCv (ha : a.isNormal = true) (hb : b.isNormal = true) :
    ECv (cotLargeEncl a b) (cotPart true (fval a) (fval b) - fval (if b.isNegative then -one else one)) := by
  obtain ⟨a1, a2⟩ := dbl_spec ha
  obtain ⟨b1, b2⟩ := dbl_spec hb
  obtain ⟨d1, d2⟩ := recipDenEncl_eCv true ha hb
  have hbv := toVal_of_isFinite ((isNormal_iff_isFinite_ne_zero _).mp b1).1
  have hc := sinCosEncl_eCv false a1
  simp only [Bool.false_eq_true, ↓reduceIte, a2] at hc
  have key : ∀ (e s : AzBigExpFloat) (σ : ℝ), (σ = 1 ∨ σ = -1) → s.toVal = some ((-σ : ℝ) : EReal) →
      e.toVal = some ((-σ * (2 * fval b) : ℝ) : EReal) →
      ECv (divEncl (linEncl s (-s) two (expBracketAt e) (sinCosEncl false (dbl a))) (recipDenEncl true a b))
        (cotPart true (fval a) (fval b) - σ) := fun e s σ hσ hs he => by
    have hE := expEncl_eCv (isFinite_of_toVal_coe he)
    rw [fval_of_toVal_coe he] at hE
    have h := (ECv.lin hs (toVal_neg_of_coe hs) toVal_two' two_pos hE hc).div d1 (fval_sq_pos hb) d2
    rw [(cotPart_eq_tanhPart _ _).1, ← tanhPart_sub_sign (fval_normal_ne_zero hb) _ _ hσ]
    convert h using 1
    rw [show 2 * (fval a + Real.pi / 2) = 2 * fval a + Real.pi by ring, Real.cos_add_pi, Real.cos_add_pi_div_two, neg_sq,
      div_div]
    simp only [↓reduceIte]
    congr 1 <;> ring
  rw [b2] at hbv
  unfold cotLargeEncl
  cases b.isNegative
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [fval_of_toVal_coe toVal_one']
    exact key _ _ 1 (Or.inl rfl) (toVal_neg_of_coe toVal_one') (by rw [toVal_neg_of_coe hbv]; congr 2; ring)
  · simp only [↓reduceIte]
    rw [fval_of_toVal_coe (toVal_neg_of_coe toVal_one')]
    exact key _ _ (-1) (Or.inr rfl) (by rw [toVal_one', neg_neg]) (by rw [hbv]; congr 2; ring)

/-- `cotPart true a b` for a huge `|b|`: `±1`, nudged by the sign of `e^(−2|b|) − cos 2a`. -/
def cotFar? (a b : AzBigExpFloat) (p : ℕ) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  tanhFarAt? b.isNegative (tanhFloatN b (expOf b)) (fun _ =>
    let c := cosBracket (dbl a) (expOf (dbl a)) (64 + a.precision?.getD 0)
    (-c.2, -c.1)) p mode

theorem cotFar?_eq (ha : a.isNormal = true) (hb : b.isNormal = true) {p : ℕ} [NeZero p] {mode : RoundingMode}
    {r : AzBigExpFloat × Ordering} (h : cotFar? a b p mode = some r) :
    r = roundVal p mode (some ((cotPart true (fval a) (fval b) : ℝ) : EReal)) := by
  obtain ⟨a1, a2⟩ := dbl_spec ha
  obtain ⟨lo, hi, hlo, hhi, c1, c2, -⟩ := cosBracket_spec
    (toVal_of_isFinite ((isNormal_iff_isFinite_ne_zero _).mp a1).1) (abs_fval_bounds a1).2
    (w := 64 + a.precision?.getD 0) (by omega)
  rw [a2] at c1 c2
  rw [(cotPart_eq_tanhPart _ _).1]
  refine tanhFarAt?_eq ?_ (tanhFloatN_le (toVal_of_isFinite ((isNormal_iff_isFinite_ne_zero _).mp hb).1)
    (abs_fval_bounds hb).1) ?_ h
  · split_ifs with hn
    · exact (fval_neg_iff_isNegative hb).mp hn
    · exact not_lt.mp fun h => hn ((fval_neg_iff_isNegative hb).mpr h)
  · rw [show 2 * (fval a + Real.pi / 2) = 2 * fval a + Real.pi by ring, Real.cos_add_pi]
    exact isEncl_neg ⟨lo, hi, hlo, hhi, c1, c2⟩

/-! ### The rounded parts -/

/-- The second bracket for `sec` and `csc`, for small `a` and `b`. -/
def recipAlt (cs im : Bool) (a b : AzBigExpFloat) (W : ℕ) : Option (Roundable × Roundable) :=
  if decide (normExp b a ≤ AzInt.ofInt (-8)) then
    if cs then (cscSmallEncl im a b W).map fun q => quotApprox (if im then b else a) a b q W
    else (secSmallEncl im a b W).map fun q => listApprox [if im then exactMul a b else one] (fun _ => q) W
  else none

theorem recipAlt_spec (cs im : Bool) (ha : a.isNormal = true) (hb : b.isNormal = true) {W : ℕ} (hW : 64 ≤ W)
    {q : Roundable × Roundable} (hq : recipAlt cs im a b W = some q) : IsBracket q (recipPart cs im (fval a) (fval b)) := by
  have haf := ((isNormal_iff_isFinite_ne_zero a).mp ha).1
  have hbf := ((isNormal_iff_isFinite_ne_zero b).mp hb).1
  have hR : 0 < fval a ^ 2 + fval b ^ 2 := by have := fval_sq_pos hb; positivity
  unfold recipAlt at hq
  by_cases hg : decide (normExp b a ≤ AzInt.ofInt (-8)) = true
  swap
  · rw [ite_eq_right hg] at hq; exact absurd hq (by simp)
  rw [ite_eq_left hg] at hq
  have hg' := of_decide_eq_true hg
  cases cs
  · rw [ite_eq_right Bool.false_ne_true] at hq
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hq
    refine isBracket_listApprox_encl ?_ (secSmallEncl_spec im ha hb hg' hW he) hW
    cases im
    · exact isFinite_of_toVal_coe toVal_one'
    · exact isFinite_of_toVal_coe (toVal_exactMul_coe (toVal_of_isFinite haf) (toVal_of_isFinite hbf))
  · rw [ite_eq_left rfl] at hq
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hq
    exact quotApprox_spec (by cases im <;> simpa) haf hbf hR (cscSmallEncl_spec im ha hb hg' hW he) hW

/-- The second bracket for `cot`: for small `a` and `b`, and for `|b| ≥ 1`. -/
def cotAlt (im : Bool) (a b : AzBigExpFloat) (W : ℕ) : Option (Roundable × Roundable) :=
  if decide (normExp b a ≤ AzInt.ofInt (-8)) then
    (cotSmallEncl im a b W).map fun q => quotApprox (if im then b else a) a b q W
  else if im && le one b.abs then some (listApprox [if b.isNegative then -one else one] (cotLargeEncl a b) W)
  else none

theorem cotAlt_spec (im : Bool) (ha : a.isNormal = true) (hb : b.isNormal = true) {W : ℕ} (hW : 64 ≤ W)
    {q : Roundable × Roundable} (hq : cotAlt im a b W = some q) : IsBracket q (cotPart im (fval a) (fval b)) := by
  have haf := ((isNormal_iff_isFinite_ne_zero a).mp ha).1
  have hbf := ((isNormal_iff_isFinite_ne_zero b).mp hb).1
  have hR : 0 < fval a ^ 2 + fval b ^ 2 := by have := fval_sq_pos hb; positivity
  unfold cotAlt at hq
  by_cases hg : decide (normExp b a ≤ AzInt.ofInt (-8)) = true
  · rw [ite_eq_left hg] at hq
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hq
    exact quotApprox_spec (by cases im <;> simpa) haf hbf hR (cotSmallEncl_spec im ha hb (of_decide_eq_true hg) hW he) hW
  · rw [ite_eq_right hg] at hq
    by_cases h2 : (im && le one b.abs) = true
    · rw [ite_eq_left h2, Option.some.injEq] at hq
      subst hq
      have him : im = true := by cases im <;> simp_all
      subst him
      refine isBracket_listApprox_one ?_ (cotLargeEncl_eCv ha hb) hW
      cases b.isNegative
      · exact isFinite_of_toVal_coe toVal_one'
      · exact isFinite_of_toVal_coe (toVal_neg_of_coe toVal_one')
    · rw [ite_eq_right h2] at hq
      exact absurd hq (by simp)

theorem irrational_recipPart_fval (cs im : Bool) (ha : a.isNormal = true) (hb : b.isNormal = true) :
    Irrational (recipPart cs im (fval a) (fval b)) ∧ Irrational (cotPart im (fval a) (fval b)) := by
  obtain ⟨x, hx⟩ := exists_rat_fval ((isNormal_iff_isFinite_ne_zero a).mp ha).1
  obtain ⟨y, hy⟩ := exists_rat_fval ((isNormal_iff_isFinite_ne_zero b).mp hb).1
  have hx0 : x ≠ 0 := by rintro rfl; exact fval_normal_ne_zero ha (by rw [hx, Rat.cast_zero])
  have hy0 : y ≠ 0 := by rintro rfl; exact fval_normal_ne_zero hb (by rw [hy, Rat.cast_zero])
  rw [hx, hy]
  exact ⟨irrational_recipPart cs im hx0 hy0, irrational_cotPart im hx0 hy0⟩

/-- The certified loop for an enclosed irrational number with a second bracket. -/
def altLoop (A : ℕ → Encl) (alt : ℕ → Option (Roundable × Roundable)) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (h : ∃ f : ℕ, (roundingPossible (altApprox A alt p mode ((p + zivGuardBits) * 2 ^ f)).1
      (altApprox A alt p mode ((p + zivGuardBits) * 2 ^ f)).2 p mode).isSome = true) : AzBigExpFloat × Ordering :=
  zivLoopCertified (altApprox A alt p mode) p mode (p + zivGuardBits) h

theorem altLoop_exists {A : ℕ → Encl} {x : ℝ} (hA : ECv A x) (hirr : Irrational x)
    (alt : ℕ → Option (Roundable × Roundable)) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    ∃ f : ℕ, (roundingPossible (altApprox A alt p mode ((p + zivGuardBits) * 2 ^ f)).1
      (altApprox A alt p mode ((p + zivGuardBits) * 2 ^ f)).2 p mode).isSome = true :=
  altApprox_isSome_exists hA _ p mode hirr _ (by unfold zivGuardBits; omega)

theorem altLoop_eq {A : ℕ → Encl} {alt : ℕ → Option (Roundable × Roundable)} {x : ℝ} (hA : ECv A x) (hirr : Irrational x)
    (halt : ∀ W, 64 ≤ W → ∀ q, alt W = some q → IsBracket q x) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    altLoop A alt p mode (altLoop_exists hA hirr alt p mode) = roundVal p mode (some ((x : ℝ) : EReal)) :=
  zivLoopCertified_eq_threshold' p mode _ _ (not_mem_floatSet_of_irrational p hirr) _ (by unfold zivGuardBits; omega)
    (fun W hW => by
      have hW' : 64 ≤ W := by unfold zivGuardBits at hW; omega
      obtain ⟨lv, hv', h1, h2, h3, h4⟩ := altApprox_spec hA p mode (w := W) hW' (halt W hW')
      exact ⟨lv, hv', h1, h2, h3.le, h4⟩) _

/-- `recipPart cs im a b` for finite nonzero `a` and `b`, rounded to precision `p` with `mode`, and the comparison with the
exact value. -/
def recipPartRound (cs im : Bool) (a b : AzBigExpFloat) (ha : a.isNormal = true) (hb : b.isNormal = true) (p : ℕ)
    [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  altLoop (recipEncl cs im a b) (recipAlt cs im a b) p mode
    (altLoop_exists (recipEncl_eCv cs im ha hb) (irrational_recipPart_fval cs im ha hb).1 _ p mode)

/-- **The parts of `sec` and `csc` are correctly rounded.** -/
theorem recipPartRound_eq (cs im : Bool) (ha : a.isNormal = true) (hb : b.isNormal = true) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : recipPartRound cs im a b ha hb p mode
      = roundVal p mode (some ((recipPart cs im (fval a) (fval b) : ℝ) : EReal)) :=
  altLoop_eq (recipEncl_eCv cs im ha hb) (irrational_recipPart_fval cs im ha hb).1 (fun _ hW _ hq => recipAlt_spec cs im ha hb hW hq) p mode

/-- `cotPart im a b` for finite nonzero `a` and `b`, rounded to precision `p` with `mode`, and the comparison with the exact
value. -/
def cotPartRound (im : Bool) (a b : AzBigExpFloat) (ha : a.isNormal = true) (hb : b.isNormal = true) (p : ℕ)
    [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  match if im then cotFar? a b p mode else none with
  | some r => r
  | none => altLoop (cotEncl im a b) (cotAlt im a b) p mode
    (altLoop_exists (cotEncl_eCv im ha hb) (irrational_recipPart_fval true im ha hb).2 _ p mode)

/-- **The parts of `cot` are correctly rounded.** -/
theorem cotPartRound_eq (im : Bool) (ha : a.isNormal = true) (hb : b.isNormal = true) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : cotPartRound im a b ha hb p mode
      = roundVal p mode (some ((cotPart im (fval a) (fval b) : ℝ) : EReal)) := by
  unfold cotPartRound
  split
  · next r hr =>
    cases im
    · exact absurd hr (by simp)
    · exact cotFar?_eq ha hb hr
  · exact altLoop_eq (cotEncl_eCv im ha hb) (irrational_recipPart_fval true im ha hb).2 (fun _ hW _ hq => cotAlt_spec im ha hb hW hq) p mode

end Azurite.AzBigExpFloat
