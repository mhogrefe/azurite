/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.EvEncl
public import Azurite.Theory.Transcendental.LambertWComplex

@[expose] public section

/-!
# The parts of a value of the Lambert `W` function in the upper half-plane

For `x + yi = (a + bi)/d ≠ 0` and an argument `β > 0` of it, let `w` be the number in the upper half-plane with
`w + ln w = ln |x + yi| + βi` (`LamPt`).  Its imaginary part `v` is the zero of an increasing function `H`
(`Theory/Transcendental/LambertWComplex.lean`), so a float `m` is compared with `v` by the sign of `H(m)` (`lamSide`).  This needs
only a sine, a cosine and a logarithm, and `β` only to tell the intervals on which `S` is positive apart, for which an error below `1`
is enough.

* A bracket `[lo, hi]` of `v` is accepted if `lamSide` says `lo < v < hi` (`lamCertify`).  Where it comes from is irrelevant for the
  correctness: `lamPartRound` takes any function `cand` that proposes brackets.
* Bisection (`lamBisect`) gives brackets that are certain to converge, since `H` has no rational zeros.  It guarantees that the
  loop ends, and it is used only if the proposed brackets failed up to `64` times the precision.
* The real part is `v C(v)/S(v)`, computed from the bracket of `v`.
* `alt` may provide other brackets, for values that are extremely close to a short number.
-/

namespace Azurite.AzBigExpFloat

open Filter Topology AzComplexBigExpFloat

/-! ### The functions `S`, `C` and `H` -/

/-- `dS(m) = b cos m − a sin m`, for enclosures `C` and `S` of the cosine and the sine. -/
def lamSF (a b : AzBigExpFloat) (C S : ℕ → Encl) : ℕ → Encl := linEncl b (-a) one C S

/-- `dC(m) = a cos m + b sin m`. -/
def lamCF (a b : AzBigExpFloat) (C S : ℕ → Encl) : ℕ → Encl := linEncl a b one C S

/-- `m C(m)/S(m)`, for enclosures `q` of `m ≥ 0`. -/
def lamUF (a b : AzBigExpFloat) (q C S : ℕ → Encl) : ℕ → Encl := divEncl (prodEncl q (lamCF a b C S)) (lamSF a b C S)

/-- `ln (m/S(m))`, for `e = md`. -/
def lamLF (a b e : AzBigExpFloat) (C S : ℕ → Encl) (w : ℕ) : Encl :=
  lnOfEncl (divEncl (fun _ => (e, e)) (lamSF a b C S) w) w

/-- `H(m)`. -/
def lamHF (a b d m : AzBigExpFloat) (C S : ℕ → Encl) : ℕ → Encl :=
  linEncl one one one (lamUF a b (fun _ => (m, m)) C S) (lamLF a b (exactMul m d) C S)

/-- `H(m)` depends on the enclosures at one precision only. -/
theorem lamHF_const (a b d m : AzBigExpFloat) (C S : ℕ → Encl) (W : ℕ) :
    lamHF a b d m C S W = lamHF a b d m (fun _ => C W) (fun _ => S W) W := by
  have h1 : lamSF a b C S W = lamSF a b (fun _ => C W) (fun _ => S W) W := by unfold lamSF linEncl; rfl
  have h2 : lamCF a b C S W = lamCF a b (fun _ => C W) (fun _ => S W) W := by unfold lamCF linEncl; rfl
  have h3 : lamUF a b (fun _ => (m, m)) C S W = lamUF a b (fun _ => (m, m)) (fun _ => C W) (fun _ => S W) W := by
    unfold lamUF divEncl prodEncl; rw [h1, h2]
  have h4 : lamLF a b (exactMul m d) C S W = lamLF a b (exactMul m d) (fun _ => C W) (fun _ => S W) W := by
    unfold lamLF divEncl; rw [h1]
  unfold lamHF linEncl
  rw [h3, h4]

/-- `a`, `b` and `d > 0` have the values `dx`, `dy` and `d`. -/
structure LamArgs (a b d : AzBigExpFloat) (x y D : ℝ) : Prop where
  h0 : 0 < D
  ha : a.toVal = some ((D * x : ℝ) : EReal)
  hb : b.toVal = some ((D * y : ℝ) : EReal)
  hd : d.toVal = some (D : EReal)

variable {a b d : AzBigExpFloat} {x y D : ℝ} {C S : ℕ → Encl} {t : ℝ}

section Functions

theorem lamS_lin (D x y t : ℝ) : (D * y * Real.cos t + -(D * x) * Real.sin t) / 1 = D * lamS x y t := by
  unfold lamS; ring

theorem lamC_lin (D x y t : ℝ) : (D * x * Real.cos t + D * y * Real.sin t) / 1 = D * lamC x y t := by
  unfold lamC; ring

theorem lamSF_ev (h : LamArgs a b d x y D) (hC : Ev C (Real.cos t)) (hS : Ev S (Real.sin t)) :
    Ev (lamSF a b C S) (D * lamS x y t) := by
  rw [← lamS_lin]
  exact Ev.lin h.hb (toVal_neg_of_coe h.ha) toVal_one' one_pos hC hS

theorem lamSF_isEncl (h : LamArgs a b d x y D) {W : ℕ} (hW : 64 ≤ W) (hC : IsEncl (C W) (Real.cos t))
    (hS : IsEncl (S W) (Real.sin t)) : IsEncl (lamSF a b C S W) (D * lamS x y t) := by
  rw [← lamS_lin]
  exact linEncl_isEncl h.hb (toVal_neg_of_coe h.ha) toVal_one' one_pos hW hC hS

theorem lamUF_ev (h : LamArgs a b d x y D) {q : ℕ → Encl} (hq : Ev q t) (ht : 0 ≤ t) (hC : Ev C (Real.cos t))
    (hS : Ev S (Real.sin t)) (hS0 : 0 < lamS x y t) : Ev (lamUF a b q C S) (t * lamC x y t / lamS x y t) := by
  have h1 : Ev (lamCF a b C S) (D * lamC x y t) := by
    rw [← lamC_lin]; exact Ev.lin h.ha h.hb toVal_one' one_pos hC hS
  have := (hq.prod ht h1).div (lamSF_ev h hC hS) (mul_pos h.h0 hS0)
  rwa [mul_left_comm, mul_div_mul_left _ _ h.h0.ne'] at this

theorem isEnclPos_of_lt {q : Encl} {v : ℝ} (h : IsEncl q v) (h0 : lt zero q.1 = true) : IsEnclPos q v := by
  obtain ⟨l, u, hl, hu, h1, h2⟩ := h
  have hz : zero.toVal = some ((0 : ℝ) : EReal) := by rw [toVal_zero, EReal.coe_zero]
  exact ⟨l, u, hl, hu, (lt_eq_true_iff hz hl).mp h0, h1, h2⟩

theorem lamUF_isEncl (h : LamArgs a b d x y D) {W : ℕ} (hW : 64 ≤ W) {q : ℕ → Encl} (hq : IsEncl (q W) t) (ht : 0 ≤ t)
    (hC : IsEncl (C W) (Real.cos t)) (hS : IsEncl (S W) (Real.sin t)) (hS0 : lt zero (lamSF a b C S W).1 = true) :
    IsEncl (lamUF a b q C S W) (t * lamC x y t / lamS x y t) := by
  have h1 : IsEncl (lamCF a b C S W) (D * lamC x y t) := by
    rw [← lamC_lin]; exact linEncl_isEncl h.ha h.hb toVal_one' one_pos hW hC hS
  have := divEncl_isEncl hW (prodEncl_isEncl hW hq ht h1) (isEnclPos_of_lt (lamSF_isEncl h hW hC hS) hS0)
  rwa [mul_left_comm, mul_div_mul_left _ _ h.h0.ne'] at this

variable {m : AzBigExpFloat} {μ : ℝ}

theorem lamHF_ev (h : LamArgs a b d x y D) (hm : m.toVal = some (μ : EReal)) (hμ : 0 < μ) (hC : Ev C (Real.cos μ))
    (hS : Ev S (Real.sin μ)) (hS0 : 0 < lamS x y μ) : Ev (lamHF a b d m C S) (lamH x y μ) := by
  have h1 := lamUF_ev h (ECv.exact hm).ev hμ.le hC hS hS0
  have h2 := (((ECv.exact (toVal_exactMul_coe hm h.hd)).ev.div (lamSF_ev h hC hS) (mul_pos h.h0 hS0)).ln
    (div_pos (mul_pos hμ h.h0) (mul_pos h.h0 hS0)))
  have := Ev.lin toVal_one' toVal_one' toVal_one' one_pos h1 h2
  rw [one_mul, one_mul, div_one, mul_comm μ D, mul_div_mul_left _ _ h.h0.ne'] at this
  exact this

theorem lamHF_isEncl (h : LamArgs a b d x y D) {W : ℕ} (hW : 64 ≤ W) (hm : m.toVal = some (μ : EReal)) (hμ : 0 < μ)
    (hC : IsEncl (C W) (Real.cos μ)) (hS : IsEncl (S W) (Real.sin μ)) (hS0 : lt zero (lamSF a b C S W).1 = true) :
    IsEncl (lamHF a b d m C S W) (lamH x y μ) := by
  have h1 := lamUF_isEncl h hW (q := fun _ => (m, m)) (ptEncl_spec hm) hμ.le hC hS hS0
  have hp := isEnclPos_of_lt (lamSF_isEncl h hW hC hS) hS0
  have hp0 : 0 < D * lamS x y μ := by obtain ⟨l, u, -, -, l0, l1, -⟩ := hp; linarith
  have hem := toVal_exactMul_coe hm h.hd
  have h2 : IsEncl (divEncl (fun _ => (exactMul m d, exactMul m d)) (lamSF a b C S) W) (μ * D / (D * lamS x y μ)) :=
    divEncl_isEncl hW (ptEncl_spec hem) hp
  -- the lower end of the quotient is positive
  have h3 : IsEnclPos (divEncl (fun _ => (exactMul m d, exactMul m d)) (lamSF a b C S) W) (μ * D / (D * lamS x y μ)) := by
    have : NeZero W := ⟨by omega⟩
    obtain ⟨l, u, hl, hu, l0, l1, l2⟩ := hp
    obtain ⟨l', u', hl', hu', l1', l2'⟩ := h2
    refine ⟨l', u', hl', hu', ?_, l1', l2'⟩
    have hs := toVal_sign_of_isNegative hem
    have hpos : 0 < μ * D := mul_pos hμ h.h0
    have hn : (exactMul m d).isNegative = false := by
      by_contra hc
      have := hs.1 (by simpa using hc)
      linarith
    unfold divEncl at hl'
    dsimp only at hl'
    rw [hn] at hl'
    simp only [Bool.false_eq_true, ↓reduceIte] at hl'
    have hu0 : 0 < u := by linarith
    obtain ⟨r, hr, r1, r2⟩ := divFloor_abs hem hu hu0.ne' W
    rw [hl', Option.some.injEq, EReal.coe_eq_coe_iff] at hr
    have hq : 0 < μ * D / u := div_pos hpos hu0
    rw [abs_of_pos hq, ← hr] at r2
    have := half_pow_le hW
    nlinarith
  have h4 := lnOfEncl_pos h3 hW
  have := linEncl_isEncl (A := lamUF a b (fun _ => (m, m)) C S) (B := lamLF a b (exactMul m d) C S)
    toVal_one' toVal_one' toVal_one' one_pos hW h1 h4
  rw [one_mul, one_mul, div_one, mul_comm μ D, mul_div_mul_left _ _ h.h0.ne'] at this
  exact this

end Functions

/-! ### The side of a float -/

/-- `n`, as a float. -/
def lamNat (n : ℕ) : AzBigExpFloat := ofAzNat (AzNat.ofNat n)

/-- Is `m < v`?  `none` if the enclosures at the precision `w` do not show it.  `B` encloses `β`. -/
def lamSide (a b d : AzBigExpFloat) (B : Encl) (m : AzBigExpFloat) (w : ℕ) : Option Bool :=
  let lo := (subPrecRound B.1 m w .Floor).1
  let hi := (subPrecRound B.2 m w .Ceiling).1
  if le (lamNat 4) lo then some true
  else if le hi zero then some false
  else if lt lo (-lamNat 3) || lt (lamNat 6) hi then none
  else
    let c := cosBracket m (expOf m) w
    let s := sinEncl m w
    let S := lamSF a b (fun _ => c) (fun _ => s) w
    if lt zero S.1 then
      let H := lamHF a b d m (fun _ => c) (fun _ => s) w
      if lt H.2 zero then some true else if lt zero H.1 then some false else none
    else if lt S.2 zero then
      if lt zero lo then some true else if lt hi (lamNat 3) then some false else none
    else none

variable {β : ℝ} {w : ℂ} {m : AzBigExpFloat} {μ : ℝ}

theorem toVal_lamNat (n : ℕ) : (lamNat n).toVal = some ((n : ℝ) : EReal) := toVal_ofAzNat_ofNat n

theorem toVal_zero_coe : zero.toVal = some ((0 : ℝ) : EReal) := by rw [toVal_zero, EReal.coe_zero]

theorem lamTrig_ev (hm : m.toVal = some (μ : EReal)) (hμ : 0 < μ) :
    ECv (fun w => cosBracket m (expOf m) w) (Real.cos μ) ∧ ECv (sinEncl m) (Real.sin μ) := by
  have hn : m.isNormal = true := (isNormal_iff_isFinite_ne_zero m).mpr ⟨isFinite_of_toVal_coe hm, fun h => by
    rw [h, toVal_zero_coe, Option.some.injEq, EReal.coe_eq_coe_iff] at hm; linarith⟩
  have h1 := cosEncl_eCv hn
  have h2 := sinEncl_eCv hn
  rw [fval_of_toVal_coe hm] at h1 h2
  exact ⟨h1, h2⟩

/-- **The answers are right.** -/
theorem lamSide_spec (h : LamArgs a b d x y D) (hw : LamPt x y β w) {B : Encl} (hB : IsEncl B β) (hm : m.toVal = some (μ : EReal))
    (hμ : 0 < μ) {W : ℕ} (hW : 64 ≤ W) {r : Bool} (hr : lamSide a b d B m W = some r) : if r then μ < w.im else w.im < μ := by
  have : NeZero W := ⟨by omega⟩
  obtain ⟨bl, bu, hbl, hbu, b1, b2⟩ := hB
  obtain ⟨lo, hlo, l1, -⟩ := subFloor_abs hbl hm W
  obtain ⟨hi, hhi, l2, -⟩ := subCeiling_abs hbu hm W
  obtain ⟨m1, m2⟩ := hw.im_mem
  have hp3 := Real.pi_gt_three
  have hp4 := Real.pi_lt_four
  obtain ⟨tc, ts⟩ := lamTrig_ev hm hμ
  have hC := isEncl_of_eCv tc hW
  have hS := isEncl_of_eCv ts hW
  have hz := toVal_zero_coe
  unfold lamSide at hr
  dsimp only at hr
  split_ifs at hr with c1 c2 c3 c4 c5 c6 c7 c8 c9
  · obtain rfl := Option.some.inj hr
    have := (le_eq_true_iff (toVal_lamNat 4) hlo).mp c1
    norm_num at this
    simp only [↓reduceIte]; linarith
  · obtain rfl := Option.some.inj hr
    have := (le_eq_true_iff hhi hz).mp c2
    simp only [Bool.false_eq_true, ↓reduceIte]; linarith
  all_goals
    rw [Bool.or_eq_true, not_or, lt_eq_true_iff hlo (toVal_neg_of_coe (toVal_lamNat 3)),
      lt_eq_true_iff (toVal_lamNat 6) hhi] at c3
    obtain ⟨c31, c32⟩ := c3
    push Not at c31 c32
    norm_num at c31 c32
    obtain rfl := Option.some.inj hr
  · -- `S > 0`
    have hSp := isEnclPos_of_lt (lamSF_isEncl h hW (C := fun _ => cosBracket m (expOf m) W) (S := fun _ => sinEncl m W) hC hS) c4
    have hs : 0 < lamS x y μ := by
      obtain ⟨l, u, -, -, l0, l1, -⟩ := hSp; exact pos_of_mul_pos_right (l0.trans_le l1) h.h0.le
    have hsin : 0 < Real.sin (β - μ) := by rw [hw.lamS_eq] at hs; exact pos_of_mul_pos_right hs hw.hz.le
    obtain ⟨l, u, hl, hu, k1, k2⟩ := lamHF_isEncl h hW (C := fun _ => cosBracket m (expOf m) W) (S := fun _ => sinEncl m W) hm hμ hC hS c4
    have hneg := (lt_eq_true_iff hu hz).mp c5
    simp only [↓reduceIte]
    refine hw.lt_of_neg hμ ?_ ?_ (by linarith)
    · by_contra hc
      exact absurd hsin (not_lt.mpr (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp hc) (by linarith)))
    · by_contra hc
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := β - μ - Real.pi) (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at this
      linarith
  · have hSp := isEnclPos_of_lt (lamSF_isEncl h hW (C := fun _ => cosBracket m (expOf m) W) (S := fun _ => sinEncl m W) hC hS) c4
    have hs : 0 < lamS x y μ := by
      obtain ⟨l, u, -, -, l0, l1, -⟩ := hSp; exact pos_of_mul_pos_right (l0.trans_le l1) h.h0.le
    have hsin : 0 < Real.sin (β - μ) := by rw [hw.lamS_eq] at hs; exact pos_of_mul_pos_right hs hw.hz.le
    obtain ⟨l, u, hl, hu, k1, k2⟩ := lamHF_isEncl h hW (C := fun _ => cosBracket m (expOf m) W) (S := fun _ => sinEncl m W) hm hμ hC hS c4
    have hpos := (lt_eq_true_iff hz hl).mp c6
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine hw.gt_of_pos hμ ?_ ?_ (by linarith)
    · by_contra hc
      exact absurd hsin (not_lt.mpr (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp hc) (by linarith)))
    · by_contra hc
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := β - μ - Real.pi) (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at this
      linarith
  · -- `S < 0`, above the interval
    obtain ⟨l, u, hl, hu, k1, k2⟩ := lamSF_isEncl h hW (C := fun _ => cosBracket m (expOf m) W) (S := fun _ => sinEncl m W) hC hS
    have hneg := (lt_eq_true_iff hu hz).mp c7
    have hlo0 := (lt_eq_true_iff hz hlo).mp c8
    simp only [↓reduceIte]
    by_contra hc
    have : 0 ≤ lamS x y μ := by
      rw [hw.lamS_eq]
      exact mul_nonneg hw.hz.le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    have := mul_nonneg h.h0.le this
    linarith
  · obtain ⟨l, u, hl, hu, k1, k2⟩ := lamSF_isEncl h hW (C := fun _ => cosBracket m (expOf m) W) (S := fun _ => sinEncl m W) hC hS
    have hneg := (lt_eq_true_iff hu hz).mp c7
    have hhi3 := (lt_eq_true_iff hhi (toVal_lamNat 3)).mp c9
    norm_num at hhi3
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_contra hc
    have : 0 ≤ lamS x y μ := by
      rw [hw.lamS_eq]
      exact mul_nonneg hw.hz.le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    have := mul_nonneg h.h0.le this
    linarith

/-- The enclosures of `β − μ` converge. -/
theorem lamDiff_ends {B : ℕ → Encl} (hB : ECv B β) (hm : m.toVal = some (μ : EReal)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ W in atTop, ∃ lo hi : ℝ, (subPrecRound (B W).1 m W .Floor).1.toVal = some (lo : EReal) ∧
      (subPrecRound (B W).2 m W .Ceiling).1.toVal = some (hi : EReal) ∧ lo ≤ β - μ ∧ β - μ ≤ hi ∧ β - μ - δ < lo ∧
      hi < β - μ + δ := by
  have t1 : Tendsto (fun W : ℕ => 2 * (|β - μ| + δ) * (1 / 2 : ℝ) ^ W) atTop (𝓝 0) := by
    simpa using tendsto_half_pow.const_mul (2 * (|β - μ| + δ))
  filter_upwards [hB.ev.eventually (half_pos hδ), eventually_ge_atTop 64, t1.eventually (gt_mem_nhds (half_pos hδ))]
    with W a1 a2 a3
  have : NeZero W := ⟨by omega⟩
  obtain ⟨bl, bu, hbl, hbu, b1, b2, b3⟩ := a1
  obtain ⟨lo, hlo, l1, l1'⟩ := subFloor_abs hbl hm W
  obtain ⟨hi, hhi, l2, l2'⟩ := subCeiling_abs hbu hm W
  have hu : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ W := by positivity
  have e1 : |bl - μ| ≤ |β - μ| + δ := by
    have := abs_sub_abs_le_abs_sub (bl - μ) (β - μ)
    have h2 : |bl - μ - (β - μ)| ≤ δ := by rw [abs_le]; constructor <;> linarith
    linarith
  have e2 : |bu - μ| ≤ |β - μ| + δ := by
    have := abs_sub_abs_le_abs_sub (bu - μ) (β - μ)
    have h2 : |bu - μ - (β - μ)| ≤ δ := by rw [abs_le]; constructor <;> linarith
    linarith
  have f1 := mul_le_mul_of_nonneg_right e1 hu
  have f2 := mul_le_mul_of_nonneg_right e2 hu
  exact ⟨lo, hi, hlo, hhi, by linarith, by linarith, by linarith, by linarith⟩

theorem lamGuard {lo hi : AzBigExpFloat} {l u t : ℝ} (hlo : lo.toVal = some (l : EReal)) (hhi : hi.toVal = some (u : EReal))
    (h0 : 0 < t) (h4 : t ≤ 4) (h1 : t - 1 < l) (h2 : u < t + 1) : ¬(lt lo (-lamNat 3) || lt (lamNat 6) hi) = true := by
  rw [Bool.or_eq_true, not_or, lt_eq_true_iff hlo (toVal_neg_of_coe (toVal_lamNat 3)), lt_eq_true_iff (toVal_lamNat 6) hhi]
  constructor <;> norm_num <;> linarith

/-- **Every float other than `v` is decided from some precision on**, if `S` is not `0` there. -/
theorem lamSide_isSome (h : LamArgs a b d x y D) (hw : LamPt x y β w) {B : ℕ → Encl} (hB : ECv B β) (hm : m.toVal = some (μ : EReal))
    (hμ : 0 < μ) (hne : μ ≠ w.im) (hS0 : lamS x y μ ≠ 0) : ∀ᶠ W in atTop, (lamSide a b d (B W) m W).isSome = true := by
  obtain ⟨tc, ts⟩ := lamTrig_ev hm hμ
  have hz := toVal_zero_coe
  have hp3 := Real.pi_gt_three
  have hp4 := Real.pi_lt_four
  -- `S` has a sign
  have hSev := lamSF_ev h tc.ev ts.ev
  have hs : lamS x y μ = ‖(⟨x, y⟩ : ℂ)‖ * Real.sin (β - μ) := hw.lamS_eq μ
  have hd0 : β - μ ≠ 0 := fun h0 => hS0 (by rw [hs, h0, Real.sin_zero, mul_zero])
  have hdp : β - μ ≠ Real.pi := fun h0 => hS0 (by rw [hs, h0, Real.sin_pi, mul_zero])
  -- the four cases
  rcases lt_or_gt_of_ne hd0 with g1 | g1
  · filter_upwards [lamDiff_ends hB hm (δ := -(β - μ)) (by linarith)] with W hW
    obtain ⟨lo, hi, hlo, hhi, l1, l2, l3, l4⟩ := hW
    unfold lamSide
    dsimp only
    have k := (le_eq_true_iff hhi hz).mpr (by linarith)
    by_cases c1 : le (lamNat 4) (subPrecRound (B W).1 m W .Floor).1 = true
    · rw [ite_eq_left c1, Option.isSome_some]
    · rw [ite_eq_right c1, ite_eq_left k, Option.isSome_some]
  by_cases g3 : 4 < β - μ
  · filter_upwards [lamDiff_ends hB hm (δ := β - μ - 4) (by linarith)] with W hW
    obtain ⟨lo, hi, hlo, hhi, l1, l2, l3, l4⟩ := hW
    unfold lamSide
    dsimp only
    rw [ite_eq_left ((le_eq_true_iff (toVal_lamNat 4) hlo).mpr (by norm_num; linarith)), Option.isSome_some]
  rcases lt_or_gt_of_ne hdp with g2 | g2
  · -- inside the interval
    have hsp : 0 < lamS x y μ := by rw [hs]; exact mul_pos hw.hz (Real.sin_pos_of_pos_of_lt_pi g1 g2)
    have hHev := lamHF_ev h hm hμ tc.ev ts.ev hsp
    have hH0 := hw.lamH_ne_zero hμ g1 g2 hne
    filter_upwards [lamDiff_ends hB hm one_pos, hSev.eventually (half_pos (mul_pos h.h0 hsp)), hHev.eventually (half_pos (abs_pos.mpr hH0))]
      with W hW a1 a2
    obtain ⟨lo, hi, hlo, hhi, l1, l2, l3, l4⟩ := hW
    obtain ⟨sl, su, hsl, hsu, s1, s2, s3⟩ := a1
    obtain ⟨tl, tu, htl, htu, t1, t2, t3⟩ := a2
    rw [lamHF_const] at htl htu
    have k1 : lt zero (lamSF a b (fun _ => cosBracket m (expOf m) W) (fun _ => sinEncl m W) W).1 = true :=
      (lt_eq_true_iff hz hsl).mpr (by have := mul_pos h.h0 hsp; linarith)
    have k2 : lt (lamHF a b d m (fun _ => cosBracket m (expOf m) W) (fun _ => sinEncl m W) W).2 zero = true ∨
        lt zero (lamHF a b d m (fun _ => cosBracket m (expOf m) W) (fun _ => sinEncl m W) W).1 = true := by
      rcases lt_or_gt_of_ne hH0 with g | g
      · rw [abs_of_neg g] at t3
        exact Or.inl ((lt_eq_true_iff htu hz).mpr (by linarith))
      · rw [abs_of_pos g] at t3
        exact Or.inr ((lt_eq_true_iff hz htl).mpr (by linarith))
    unfold lamSide
    dsimp only
    rw [ite_eq_right (lamGuard hlo hhi g1 (not_lt.mp g3) l3 l4), ite_eq_left k1]
    split_ifs with c1 c2 c5 c6
    · rw [Option.isSome_some]
    · rw [Option.isSome_some]
    · rw [Option.isSome_some]
    · rw [Option.isSome_some]
    · exact absurd k2 (not_or.mpr ⟨c5, c6⟩)
  · -- just below the interval
    have hsn : lamS x y μ < 0 := by
      rw [hs]
      refine mul_neg_of_pos_of_neg hw.hz ?_
      have := Real.sin_pos_of_pos_of_lt_pi (x := β - μ - Real.pi) (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at this
      linarith
    have hsn' := mul_neg_of_pos_of_neg h.h0 hsn
    filter_upwards [lamDiff_ends hB hm one_pos, hSev.eventually (half_pos (neg_pos.mpr hsn'))] with W hW a1
    obtain ⟨lo, hi, hlo, hhi, l1, l2, l3, l4⟩ := hW
    obtain ⟨sl, su, hsl, hsu, s1, s2, s3⟩ := a1
    have k1 : ¬lt zero (lamSF a b (fun _ => cosBracket m (expOf m) W) (fun _ => sinEncl m W) W).1 = true := fun hc => by
      have := (lt_eq_true_iff hz hsl).mp hc; linarith
    have k2 : lt (lamSF a b (fun _ => cosBracket m (expOf m) W) (fun _ => sinEncl m W) W).2 zero = true :=
      (lt_eq_true_iff hsu hz).mpr (by linarith)
    have k3 : lt zero (subPrecRound (B W).1 m W .Floor).1 = true := (lt_eq_true_iff hz hlo).mpr (by linarith)
    unfold lamSide
    dsimp only
    rw [ite_eq_right (lamGuard hlo hhi g1 (not_lt.mp g3) l3 l4), ite_eq_right k1, ite_eq_left k2, ite_eq_left k3]
    split_ifs <;> rw [Option.isSome_some]

end Azurite.AzBigExpFloat
