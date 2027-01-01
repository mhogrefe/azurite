/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.PowParts
public import Azurite.AzComplexBigExpFloat.Equiv.PowInt

@[expose] public section

/-!
# Brackets of the parts of `z ^ w` that are accurate next to an integer power

When a part of `z` or `w` is extremely small, a part of `z ^ w` can be extremely close to a number with few bits,
such as a part of `z ^ n` for an integer `n`.  For `w = n + (u + vi)/d`,

  `z ^ w = z ^ n + z ^ n (e^E − 1)`,  `E = (u + vi) ln z / d`.

The parts of `z ^ n` are sums of exact floats (`powTerms`), and for a small `E` those of `e^E − 1` are enclosed with a small
error relative to their size (`SmallEncl.lean`).  So the bracket is a list of exact terms and an enclosure of
a small number, and is never formed, only rounded.  For an `E` that is not small, `z ^ n e^E` is enclosed.

The logarithm of `|z|` is taken from its series when `|z|` is close to `1` (`lnAbsRel`).
-/

namespace Azurite.AzBigExpFloat

open Filter Topology AzComplexBigExpFloat

/-! ### Enclosures of sums -/

/-- The enclosures of the sum of a list. -/
def sumEncl (l : List AzBigExpFloat) (w : ℕ) : Encl :=
  ((sumPrecRound l w .Floor).1, (sumPrecRound l w .Ceiling).1)

/-- Is the sum of the list negative? -/
def sumIsNeg (l : List AzBigExpFloat) : Bool := (sumPrecRound l 2 .Floor).1.isNegative

theorem sumEncl_eCv {l : List AzBigExpFloat} (hl : AllFinite l) : ECv (sumEncl l) (realSum l) := by
  refine ⟨fun w => 4 * |realSum l| * (1 / 2 : ℝ) ^ w, by simpa using tendsto_half_pow.const_mul (4 * |realSum l|),
    fun w hw => ?_⟩
  have : NeZero w := ⟨by omega⟩
  obtain ⟨a, ha, ha1, ha2⟩ := roundVal_floor_abs w (realSum l)
  obtain ⟨b, hb, hb1, hb2⟩ := roundVal_ceiling_abs w (realSum l)
  unfold sumEncl
  rw [sumPrecRound_eq, sumPrecRound_eq, spec_sum_of_finite hl]
  exact ⟨a, b, ha, hb, ha1, hb1, by linarith⟩

theorem sumIsNeg_spec {l : List AzBigExpFloat} (hl : AllFinite l) :
    if sumIsNeg l then realSum l ≤ 0 else 0 ≤ realSum l := by
  obtain ⟨a, ha, ha1, -⟩ := roundVal_floor_abs 2 (realSum l)
  have hs := toVal_sign_of_isNegative ha
  unfold sumIsNeg
  rw [sumPrecRound_eq, spec_sum_of_finite hl]
  split_ifs with h
  · by_contra hc
    obtain ⟨r, hr, hr1, -⟩ := roundVal_floor_pos 2 (not_le.mp hc)
    rw [ha] at hr
    have : a = r := by exact_mod_cast Option.some.inj hr
    linarith [hs.1 h]
  · exact (hs.2 (by simpa using h)).trans ha1

/-! ### The logarithm of the absolute value -/

/-- Is `a + bi` one of `1`, `−1`, `i`, `−i`?  These are the floats with the absolute value `1`. -/
def isUnitFloat (a b : AzBigExpFloat) : Bool :=
  (eqIEEE a.abs one && b.isZero) || (a.isZero && eqIEEE b.abs one)

/-- The enclosures of `ln |a + bi|`: an exact `0` for `|a + bi| = 1`, and the series if the logarithm is small for the
precision `p`. -/
def lnAbsRel (p : ℕ) (a b : AzBigExpFloat) : ℕ → Encl :=
  if isUnitFloat a b then fun _ => (zero, zero)
  else
    match (lnOffsets false a b).find? (offsetIsSmall p) with
    | some o => lnSeriesEnclC o.1 o.2 (offsetExp o.1 o.2) zero
    | none => lnAbsEncl a b

variable {a b : AzBigExpFloat}

theorem lnAbsRel_eCv (p : ℕ) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h0 : fval a ≠ 0 ∨ fval b ≠ 0) :
    ECv (lnAbsRel p a b) (Real.log ‖(⟨fval a, fval b⟩ : ℂ)‖) := by
  unfold lnAbsRel
  by_cases hU : isUnitFloat a b = true
  · rw [ite_eq_left hU]
    have habs : ∀ {x : AzBigExpFloat}, x.isFinite = true → eqIEEE x.abs one = true → |fval x| = 1 := fun {x} hx h => by
      obtain ⟨w, h1, h2⟩ := (eqIEEE_iff _ _).mp h
      rw [toVal_abs_of_isFinite hx] at h1
      rw [toVal_one'] at h2
      exact_mod_cast (Option.some.inj h1).trans (Option.some.inj h2).symm
    have hz : ∀ {x : AzBigExpFloat}, x.isZero = true → fval x = 0 := fun {x} h => by
      cases x <;> simp [isZero] at h; rfl
    have hn : ‖(⟨fval a, fval b⟩ : ℂ)‖ = 1 := by
      unfold isUnitFloat at hU
      rw [Complex.norm_def, Complex.normSq_apply]
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hU
      rcases hU with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hz h2, mul_zero, add_zero, ← abs_mul_abs_self, habs ha h1]; simp
      · rw [hz h1, mul_zero, zero_add, ← abs_mul_abs_self, habs hb h2]; simp
    rw [hn, Real.log_one]
    exact ECv.exact (by rw [toVal_zero, EReal.coe_zero])
  rw [ite_eq_right hU]
  split
  · next o ho =>
    obtain ⟨hx, hy, hS⟩ := lnOffsets_spec false ha hb (List.mem_of_find?_eq_some ho)
    have h := lnSeries_eCv hx hy (List.find?_some ho) (t := zero) rfl
    rw [log_norm_offset, hS, show fval zero = 0 from rfl, sub_zero] at h
    convert h using 1
    rw [Complex.norm_def, Complex.normSq_apply, Real.log_sqrt (by
      nlinarith [mul_self_nonneg (fval a), mul_self_nonneg (fval b)])]
    unfold lnS
    simp only [Bool.false_eq_true, ↓reduceIte]
    congr 2
    ring
  · exact lnAbsEncl_eCv ha hb h0

/-! ### The bracket -/

/-- `A`, with its value `x` at `w` computed once. -/
def memoAt (w : ℕ) (x : Encl) (A : ℕ → Encl) : ℕ → Encl := fun k => if k = w then x else A k

theorem memoAt_eq (w : ℕ) (A : ℕ → Encl) : memoAt w (A w) A = A := by
  funext k
  unfold memoAt
  split_ifs with h
  · rw [h]
  · rfl

/-- The enclosures of the real and the imaginary part of `E = (u + vi) ln (a + bi) / d`. -/
def powExpo (p : ℕ) (a b u v d : AzBigExpFloat) : (ℕ → Encl) × (ℕ → Encl) :=
  (linEncl u (-v) d (lnAbsRel p a b) (argEncl a b), linEncl v u d (lnAbsRel p a b) (argEncl a b))

/-- Are the two parts below `1/2`, by their enclosures at `w = 64`? -/
def powExpoSmall (E : (ℕ → Encl) × (ℕ → Encl)) : Bool :=
  let f := fun A : Encl => isZeroEncl A || decide (0 < tinyExtra (endExp A))
  f (E.1 64) && f (E.2 64)

/-- `Re (e^E) − 1 = e^x (cos y − 1) + (e^x − 1)`. -/
def expReM1Encl (E : (ℕ → Encl) × (ℕ → Encl)) : ℕ → Encl :=
  linEncl one one one (prodEncl (expEnclOf E.1) (cosM1EnclOf E.2)) (expM1EnclOf E.1)

/-- `Im (e^E) = e^x sin y`. -/
def expImEncl (E : (ℕ → Encl) × (ℕ → Encl)) : ℕ → Encl := prodEncl (expEnclOf E.1) (sinEnclOf E.2)

/-- The bracket of a part of `G e^E`: the exact terms `l` of this part of `G` (`m`: those of the other part) if `E` is
small, and the enclosure of the rest.  `F w` is `E` with the values at `w` computed once. -/
def nearData (sn : Bool) (l m : List AzBigExpFloat) (E : (ℕ → Encl) × (ℕ → Encl))
    (F : ℕ → (ℕ → Encl) × (ℕ → Encl)) : List AzBigExpFloat × (ℕ → Encl) :=
  let small := powExpoSmall E
  (if small then l else [], fun w =>
    let E := F w
    linEncl one (if sn then one else -one) one
      (mulEncl (sumIsNeg l) (sumEncl l) (if small then expReM1Encl E else expTrigEncl false E.1 E.2))
      (mulEncl (sumIsNeg m) (sumEncl m) (expImEncl E)) w)

theorem nearData_spec (sn : Bool) {l m : List AzBigExpFloat} (hl : AllFinite l) (hm : AllFinite m)
    {E : (ℕ → Encl) × (ℕ → Encl)} {F : ℕ → (ℕ → Encl) × (ℕ → Encl)} (hF : ∀ w, F w = E) {X Y : ℝ}
    (hX : ECv E.1 X) (hY : ECv E.2 Y) {Z : ℂ} (hlv : realSum l = partOf sn Z)
    (hmv : realSum m = partOf (!sn) Z) :
    ∃ x : ℝ, AllFinite (nearData sn l m E F).1 ∧ ECv (nearData sn l m E F).2 x ∧
      realSum (nearData sn l m E F).1 + x = partOf sn (Z * Complex.exp ⟨X, Y⟩) := by
  have hS : ECv (expImEncl E) (Real.exp X * Real.sin Y) := hX.exp.prod (Real.exp_pos X).le hY.sin
  have hC : ECv (expReM1Encl E) (Real.exp X * Real.cos Y - 1) := by
    have h := ECv.lin toVal_one' toVal_one' toVal_one' one_pos (hX.exp.prod (Real.exp_pos X).le hY.cosM1) hX.expM1
    unfold expReM1Encl
    convert h using 1
    ring
  have hG : ECv (expTrigEncl false E.1 E.2) (Real.exp X * Real.cos Y) := expTrigEncl_eCv false hX hY
  have hσ : (if sn then one else -one : AzBigExpFloat).toVal
      = some (((if sn then 1 else -1 : ℝ)) : EReal) := by
    cases sn
    · exact toVal_neg_of_coe toVal_one'
    · exact toVal_one'
  have hZ : partOf sn (Z * Complex.exp ⟨X, Y⟩)
      = realSum l * (Real.exp X * Real.cos Y) + (if sn then 1 else -1) * (realSum m * (Real.exp X * Real.sin Y)) := by
    rw [hlv, hmv]
    unfold partOf
    cases sn
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Complex.mul_re, Complex.exp_re, Complex.exp_im]
      ring
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Complex.mul_im, Complex.exp_re, Complex.exp_im]
      ring
  unfold nearData
  dsimp only
  simp only [hF]
  by_cases hs : powExpoSmall E = true
  · simp only [hs, ↓reduceIte]
    refine ⟨_, hl, ECv.lin toVal_one' hσ toVal_one' one_pos ((sumEncl_eCv hl).mul hC _ (sumIsNeg_spec hl))
      ((sumEncl_eCv hm).mul hS _ (sumIsNeg_spec hm)), ?_⟩
    rw [hZ]; ring
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, fun x hx => by simp at hx, ECv.lin toVal_one' hσ toVal_one' one_pos
      ((sumEncl_eCv hl).mul hG _ (sumIsNeg_spec hl)) ((sumEncl_eCv hm).mul hS _ (sumIsNeg_spec hm)), ?_⟩
    rw [hZ, realSum_nil]; ring

/-- `powExpo` with the values at `w` computed once. -/
def powExpoAt (p : ℕ) (a b u v d : AzBigExpFloat) (w : ℕ) : (ℕ → Encl) × (ℕ → Encl) :=
  let l := lnAbsRel p a b w
  let t := argEncl a b w
  let L := memoAt w l (lnAbsRel p a b)
  let T := memoAt w t (argEncl a b)
  let x := linEncl u (-v) d L T w
  let y := linEncl v u d L T w
  (memoAt w x (linEncl u (-v) d (lnAbsRel p a b) (argEncl a b)),
    memoAt w y (linEncl v u d (lnAbsRel p a b) (argEncl a b)))

theorem powExpoAt_eq (p : ℕ) (a b u v d : AzBigExpFloat) (w : ℕ) :
    powExpoAt p a b u v d w = powExpo p a b u v d := by
  unfold powExpoAt
  dsimp only
  rw [memoAt_eq, memoAt_eq, memoAt_eq, memoAt_eq]
  rfl

/-- The bracket of a part of `z ^ (n + (u + vi)/d)`: exact terms, and the enclosure of the rest. -/
def powNearData (sn : Bool) (p : ℕ) (a b : AzBigExpFloat) (n : ℕ) (u v d : AzBigExpFloat) :
    List AzBigExpFloat × (ℕ → Encl) :=
  nearData sn (powTerms sn a b n) (powTerms (!sn) a b n) (powExpo p a b u v d) (powExpoAt p a b u v d)

/-- `x` minus a positive number that is small relative to the enclosure. -/
def strictLow (q : Encl) (w : ℕ) : AzBigExpFloat :=
  (subPrecRound q.1 (powerOf2 (endExp q - AzInt.ofInt w)) w .Floor).1

theorem two_zpow_endExp_le {A : Encl} {x δ : ℝ} (h : IsEnclW A x δ) :
    (2 : ℝ) ^ (endExp A).toInt ≤ 2 * (|x| + δ) + 1 := by
  obtain ⟨lo, hi, hlo, hhi, h1, h2, h3⟩ := h
  have key : ∀ {y : AzBigExpFloat} {r : ℝ}, y.toVal = some (r : EReal) → |r| ≤ |x| + δ →
      (2 : ℝ) ^ (expOf y).toInt ≤ 2 * (|x| + δ) + 1 := fun {y r} hy hr => by
    have h0 : 0 ≤ |x| + δ := (abs_nonneg r).trans hr
    by_cases hn : y.isNormal = true
    · have := (abs_fval_bounds hn).1
      rw [fval_of_toVal_coe hy, zpow_sub_one₀ two_ne_zero] at this
      linarith
    · have hz : y = zero := by
        have := isFinite_of_toVal_coe hy
        cases y <;> simp_all [isNormal, isFinite]
      rw [hz, show expOf zero = 0 from rfl, AzInt.toInt_zero, zpow_zero]
      linarith
  have b1 : |lo| ≤ |x| + δ := by
    rw [abs_le]; constructor <;> linarith [neg_abs_le x, le_abs_self x]
  have b2 : |hi| ≤ |x| + δ := by
    rw [abs_le]; constructor <;> linarith [neg_abs_le x, le_abs_self x]
  unfold endExp
  split_ifs
  · exact key hhi b2
  · exact key hlo b1
  · rcases max_choice (expOf A.1) (expOf A.2) with h | h <;> rw [h]
    exacts [key hlo b1, key hhi b2]

theorem strictLow_spec {q : Encl} {x δ : ℝ} (h : IsEnclW q x δ) {w : ℕ} (hw : 64 ≤ w) :
    ∃ l : ℝ, (strictLow q w).toVal = some (l : EReal) ∧ l < x ∧
      ∃ h : ℝ, q.2.toVal = some (h : EReal) ∧ x ≤ h ∧
        h - l ≤ δ + (5 * (2 * (|x| + δ) + 1)) * (1 / 2 : ℝ) ^ w := by
  have : NeZero w := ⟨by omega⟩
  have h2 := two_zpow_endExp_le h
  have hx := abs_lt_endExp h
  obtain ⟨lo, hi, hlo, hhi, h3, h4, h5⟩ := h
  have b1 : |lo| ≤ |x| + δ := by
    rw [abs_le]; constructor <;> linarith [neg_abs_le x, le_abs_self x]
  set E := (2 : ℝ) ^ (endExp q).toInt with hE
  have hE0 : 0 < E := by positivity
  set u := (1 / 2 : ℝ) ^ w with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hP : (powerOf2 (endExp q - AzInt.ofInt w)).toVal = some ((E * u : ℝ) : EReal) := by
    rw [toVal_powerOf2, AzInt.toInt_sub, AzInt.toInt_ofInt, zpow_sub₀ two_ne_zero, zpow_natCast, div_eq_mul_inv,
      hu, one_div, inv_pow]
  obtain ⟨l, hl, hl1, hl2⟩ := subFloor_abs hlo hP w
  have hp : 0 < E * u := by positivity
  refine ⟨l, hl, by linarith, hi, hhi, h4, ?_⟩
  have h6 : |lo - E * u| ≤ |x| + δ + E := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos hp]
    nlinarith
  have h7 := mul_le_mul_of_nonneg_right h6 hu0.le
  have h8 := mul_le_mul_of_nonneg_right h2 hu0.le
  have h9 : 0 ≤ (|x| + δ) * u := mul_nonneg ((abs_nonneg _).trans b1) hu0.le
  nlinarith

/-- The rounding procedures of the bracket `l + A`, with a lower end that is strictly lower. -/
def listApprox (l : List AzBigExpFloat) (A : ℕ → Encl) (w : ℕ) : Roundable × Roundable :=
  let q := A w
  let y := strictLow q w
  (fun p mode => sumPrecRound (l ++ [y]) p mode, fun p mode => sumPrecRound (l ++ [q.2]) p mode)

theorem listApprox_spec {l : List AzBigExpFloat} (hl : AllFinite l) {A : ℕ → Encl} {w : ℕ} {x δ : ℝ}
    (h : IsEnclW (A w) x δ) (hw : 64 ≤ w) :
    ∃ lv hv : ℝ, Rounds (listApprox l A w).1 lv ∧ Rounds (listApprox l A w).2 hv ∧
      lv < realSum l + x ∧ realSum l + x ≤ hv ∧
        hv - lv ≤ δ + (5 * (2 * (|x| + δ) + 1)) * (1 / 2 : ℝ) ^ w := by
  obtain ⟨lo, hlo, h1, hi, hhi, h2, h3⟩ := strictLow_spec h hw
  have key : ∀ {y : AzBigExpFloat} {r : ℝ}, y.toVal = some (r : EReal) →
      Rounds (fun p mode => sumPrecRound (l ++ [y]) p mode) (realSum l + r) := fun {y r} hy p _ mode => by
    have hf : AllFinite (l ++ [y]) := fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · exact hl x h
      · rw [List.mem_singleton.mp h]; exact isFinite_of_toVal_coe hy
    beta_reduce
    rw [sumPrecRound_eq, spec_sum_of_finite hf]
    have : realSum (l ++ [y]) = realSum l + r := by
      unfold realSum
      rw [List.map_append, List.sum_append]
      simp [fval_of_toVal_coe hy]
    rw [this]
  exact ⟨_, _, key hlo, key hhi, by linarith, by linarith, by linarith⟩

variable {u v d : AzBigExpFloat} (sn : Bool)

theorem powNearData_spec (p n : ℕ) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h0 : fval a ≠ 0 ∨ fval b ≠ 0) (hu : u.isFinite = true) (hv : v.isFinite = true)
    (hd : d.isFinite = true) (hd0 : 0 < fval d) :
    ∃ x : ℝ, AllFinite (powNearData sn p a b n u v d).1 ∧ ECv (powNearData sn p a b n u v d).2 x ∧
      realSum (powNearData sn p a b n u v d).1 + x
        = partOf sn ((⟨fval a, fval b⟩ : ℂ) ^ (⟨n + fval u / fval d, fval v / fval d⟩ : ℂ)) := by
  have hL := lnAbsRel_eCv p ha hb h0
  have hθ := argEncl_eCv ha hb h0
  have huv := toVal_of_isFinite hu
  have hvv := toVal_of_isFinite hv
  have hdv := toVal_of_isFinite hd
  have hX := ECv.lin huv (toVal_neg_of_coe hvv) hdv hd0 hL hθ
  have hY := ECv.lin hvv huv hdv hd0 hL hθ
  set L := Real.log ‖(⟨fval a, fval b⟩ : ℂ)‖ with hLd
  set θ := Complex.arg ⟨fval a, fval b⟩ with hθd
  set X := (fval u * L + -fval v * θ) / fval d with hXd
  set Y := (fval v * L + fval u * θ) / fval d with hYd
  have hz : (⟨fval a, fval b⟩ : ℂ) ≠ 0 := fun hz => by
    rcases h0 with h | h
    · exact h (congrArg Complex.re hz)
    · exact h (congrArg Complex.im hz)
  have hab : (⟨fval a, fval b⟩ : ℂ) = (fval a : ℂ) + fval b * Complex.I := by apply Complex.ext <;> simp
  -- the value
  have hval : (⟨fval a, fval b⟩ : ℂ) ^ (⟨n + fval u / fval d, fval v / fval d⟩ : ℂ)
      = ((fval a : ℂ) + fval b * Complex.I) ^ n * Complex.exp ⟨X, Y⟩ := by
    have e1 : (⟨n + fval u / fval d, fval v / fval d⟩ : ℂ)
        = (n : ℂ) + ⟨fval u / fval d, fval v / fval d⟩ := by apply Complex.ext <;> simp
    rw [e1, Complex.cpow_add _ _ hz, Complex.cpow_natCast, Complex.cpow_def_of_ne_zero hz, ← hab]
    congr 2
    apply Complex.ext
    · rw [Complex.mul_re, Complex.log_re, Complex.log_im, hXd]; ring
    · rw [Complex.mul_im, Complex.log_re, Complex.log_im, hYd]; ring
  obtain ⟨hl, hlv⟩ := powTerms_spec ha hb n sn
  obtain ⟨hm, hmv⟩ := powTerms_spec ha hb n (!sn)
  rw [hval]
  exact nearData_spec sn hl hm (powExpoAt_eq p a b u v d) hX hY hlv hmv

end Azurite.AzBigExpFloat
