/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.SqrtParts
public import Azurite.AzBigExpFloat.Equiv.SumQuot
public import Azurite.AzBigExpFloat.Equiv.EnclConv
public import Azurite.AzBigExpFloat.Equiv.AgmWidth

@[expose] public section

/-!
# Correctness of `roundByCompare` and of the parts of a complex square root

* `floatSet_gap`: two positive numbers of `P` bits differ by a factor of at least `1 + 2^(−P)`.
* `roundByCompare_eq`: the result is the correct rounding.
* `sqrtPartPrecRound_eq`: `sqrtPartPrecRound plus a b d p mode` is the correct rounding of
  `√((√(a² + b²) ± |a|)/2) / d`.
-/

namespace Azurite.AzBigExpFloat

/-- Two positive numbers of `P` bits differ by a factor of at least `1 + 2^(−P)`. -/
theorem floatSet_gap {P : ℕ} {s t : ℝ} (hs : ((s : ℝ) : EReal) ∈ floatSet P)
    (ht : ((t : ℝ) : EReal) ∈ floatSet P) (h0 : 0 < s) (hst : s < t) :
    s * (1 + (1 / 2 : ℝ) ^ P) < t := by
  have key : ∀ {x : ℝ}, ((x : ℝ) : EReal) ∈ floatSet P → 0 < x →
      ∃ e k : ℤ, x = (k : ℝ) * 2 ^ (e - P) ∧ (2 : ℝ) ^ (e - 1) ≤ x ∧ x < 2 ^ e := by
    intro x hx hx0
    obtain ⟨y, hp, hy⟩ := hx
    cases y with
    | nan => simp at hy
    | infinity s => cases s <;> simp at hy
    | zero =>
      rw [toVal_zero, Option.some.injEq, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at hy
      exact absurd hy hx0.ne
    | finite s e q m hv =>
      rw [toVal_finite, Option.some.injEq, EReal.coe_eq_coe_iff] at hy
      obtain rfl : q = P := by simpa [precision?] using hp
      obtain ⟨k, h, -⟩ := finiteVal_eq_int_mul_prec s e hv
      have hb := abs_finiteVal_bounds s e hv
      rw [hy, abs_of_pos hx0] at hb
      exact ⟨e.toInt, k, hy ▸ h, hb.1, hb.2⟩
  obtain ⟨e, k, hk, l1, l2⟩ := key hs h0
  obtain ⟨e', k', hk', m1, m2⟩ := key ht (h0.trans hst)
  have hee : e ≤ e' := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (l1.trans_lt (hst.trans m2))
    omega
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hee)
  have hg : (0 : ℝ) < 2 ^ (e - P) := zpow_pos (by norm_num) _
  have ht2 : t = ((k' * 2 ^ n : ℤ) : ℝ) * 2 ^ (e - P) := by
    rw [hk', show e' - (P : ℤ) = (n : ℤ) + (e - P) by omega, zpow_add₀ (by norm_num), zpow_natCast]
    push_cast; ring
  have hlt : k < k' * 2 ^ n := by
    rw [hk, ht2] at hst
    exact_mod_cast lt_of_mul_lt_mul_right hst hg.le
  have h1 : s + 2 ^ (e - P) ≤ t := by
    have : ((k + 1 : ℤ) : ℝ) ≤ ((k' * 2 ^ n : ℤ) : ℝ) := by exact_mod_cast hlt
    have := mul_le_mul_of_nonneg_right this hg.le
    rw [← ht2] at this
    push_cast at this
    rw [hk]; linarith
  have h2 : s * (1 / 2 : ℝ) ^ P < 2 ^ (e - P) := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast, one_div, inv_pow, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right l2 (by positivity)
  linarith

/-- **`roundByCompare` is the correct rounding.** -/
theorem roundByCompare_eq {b : Encl} {x lam : ℝ} (hb : LEncl b x lam) (p : ℕ) [NeZero p]
    (hlam : Real.exp lam ≤ 1 + (1 / 2 : ℝ) ^ (p + 1)) {cmp : AzBigExpFloat → Option Ordering}
    (hcmp : ∀ (t : AzBigExpFloat) (tv : ℝ), t.toVal = some (tv : EReal) → 0 < tv →
      cmp t = some (compare x tv)) (mode : RoundingMode) :
    roundByCompare b cmp p mode = roundVal p mode (some (x : EReal)) := by
  have : NeZero (p + 1) := ⟨Nat.succ_ne_zero p⟩
  obtain ⟨l, u, hl, hu, hl0, hlx, hxu, hw⟩ := hb
  unfold roundByCompare
  dsimp only
  rw [setPrecRound_eq_roundVal hu (p + 1) .Floor, setPrecRound_eq_roundVal hl (p + 1) .Ceiling]
  obtain ⟨t, ht, htu, htmax⟩ := roundVal_floor_isGreatest (p + 1) u
  obtain ⟨s, hs, hls, hsm, hsmin⟩ := roundVal_ceiling_isLeast (p + 1) l
  obtain ⟨t', ht', ht0, -⟩ := roundVal_floor_pos (p + 1) (lt_of_lt_of_le hl0 (hlx.trans hxu))
  rw [ht, Option.some.injEq, EReal.coe_eq_coe_iff] at ht'
  subst ht'
  have htm : ((t : ℝ) : EReal) ∈ floatSet (p + 1) := by
    have h := (ofEReal_spec (p + 1) .Floor u)
    rw [← roundVal_coe (p + 1) .Floor u |>.1.symm.trans ht |> Option.some.inj]
    exact (RoundingTarget.round (floatSet (p + 1)) .Floor u).property
  set T := (roundVal (p + 1) .Floor (some (u : EReal))).1 with hT
  rw [partialCompare_eq, ht, hs]
  dsimp only
  rcases lt_trichotomy t s with hts | hts | hts
  · rw [show compare (t : EReal) (s : EReal) = .lt from compare_lt_iff_lt.mpr (by exact_mod_cast hts)]
    dsimp only
    rw [setPrecRound_eq_roundVal hl]
    refine roundVal_congr_of_no_boundary p mode _ _ hlx ?_
    rintro c hc ⟨h1, h2⟩
    linarith [hsmin c hc h1, htmax c hc (h2.trans hxu)]
  · subst hts
    rw [show compare (t : EReal) (t : EReal) = .eq from compare_eq_iff_eq.mpr rfl]
    dsimp only
    have hTf := isFinite_of_toVal_coe ht
    rw [hcmp T t ht ht0]
    rcases lt_trichotomy x t with hqt | hqt | hqt
    · rw [compare_lt_iff_lt.mpr hqt]
      dsimp only
      have hm : (exactAdd b.1 T >>> (1 : ℕ)).toVal = some (((l + t) / 2 : ℝ) : EReal) := by
        have hf := isFinite_of_toVal_coe hl
        rw [toVal_shiftRight_one (isFinite_exactAdd hf hTf), fval_exactAdd hf hTf,
          fval_of_toVal_coe hl, fval_of_toVal_coe ht]
      rw [setPrecRound_eq_roundVal hm]
      have key : ∀ c : ℝ, ((c : ℝ) : EReal) ∈ floatSet (p + 1) → l ≤ c → c < t → False :=
        fun c hc h3 h4 => by linarith [hsmin c hc h3]
      rcases le_total ((l + t) / 2) x with h | h
      · exact roundVal_congr_of_no_boundary p mode _ _ h
          fun c hc h3 => key c hc (by linarith [h3.1]) (by linarith [h3.2])
      · exact (roundVal_congr_of_no_boundary p mode _ _ h
          fun c hc h3 => key c hc (by linarith [h3.1]) (by linarith [h3.2])).symm
    · rw [compare_eq_iff_eq.mpr hqt]
      dsimp only
      rw [setPrecRound_eq_roundVal ht, hqt]
    · rw [compare_gt_iff_gt.mpr hqt]
      dsimp only
      have hm : (exactAdd T b.2 >>> (1 : ℕ)).toVal = some (((t + u) / 2 : ℝ) : EReal) := by
        have hf := isFinite_of_toVal_coe hu
        rw [toVal_shiftRight_one (isFinite_exactAdd hTf hf), fval_exactAdd hTf hf,
          fval_of_toVal_coe hu, fval_of_toVal_coe ht]
      rw [setPrecRound_eq_roundVal hm]
      have key : ∀ c : ℝ, ((c : ℝ) : EReal) ∈ floatSet (p + 1) → t < c → c ≤ u → False :=
        fun c hc h3 h4 => by linarith [htmax c hc h4]
      rcases le_total ((t + u) / 2) x with h | h
      · exact roundVal_congr_of_no_boundary p mode _ _ h
          fun c hc h3 => key c hc (by linarith [h3.1]) (by linarith [h3.2])
      · exact (roundVal_congr_of_no_boundary p mode _ _ h
          fun c hc h3 => key c hc (by linarith [h3.1]) (by linarith [h3.2])).symm
  · exfalso
    have hs0 : 0 < s := lt_of_lt_of_le hl0 hls
    have h1 := floatSet_gap hsm htm hs0 hts
    have hP : (0 : ℝ) < (1 / 2 : ℝ) ^ (p + 1) := by positivity
    have h2 : u ≤ s * (1 + (1 / 2 : ℝ) ^ (p + 1)) := by
      calc u ≤ l * Real.exp lam := hw
        _ ≤ s * (1 + (1 / 2 : ℝ) ^ (p + 1)) := mul_le_mul hls hlam (Real.exp_pos _).le hs0.le
    linarith

/-! ### The parts of a square root -/

/-- `√((√(a² + b²) ± |a|)/2)`: the absolute values of the parts of `√(a + ib)`. -/
noncomputable def sqrtPart (plus : Bool) (x y : ℝ) : ℝ :=
  √((√(x ^ 2 + y ^ 2) + (if plus then |x| else -|x|)) / 2)

theorem abs_lt_sqrt_add {x y : ℝ} (hy : y ≠ 0) : |x| < √(x ^ 2 + y ^ 2) := by
  rw [Real.lt_sqrt (abs_nonneg x), sq_abs]
  have := pow_pos (abs_pos.mpr hy) 2
  rw [sq_abs] at this
  linarith

theorem sqrtPart_pos (plus : Bool) {x y : ℝ} (hy : y ≠ 0) : 0 < sqrtPart plus x y := by
  have h := abs_lt_sqrt_add (x := x) hy
  have h0 := abs_nonneg x
  unfold sqrtPart
  apply Real.sqrt_pos.mpr
  split_ifs <;> linarith

theorem sqrtPart_sq (plus : Bool) {x y : ℝ} (hy : y ≠ 0) :
    sqrtPart plus x y ^ 2 = (√(x ^ 2 + y ^ 2) + (if plus then |x| else -|x|)) / 2 := by
  have h := abs_lt_sqrt_add (x := x) hy
  have h0 := abs_nonneg x
  unfold sqrtPart
  apply Real.sq_sqrt
  split_ifs <;> linarith

/-- The product of the parts is `|b|/2`. -/
theorem sqrtPart_mul {x y : ℝ} (hy : y ≠ 0) : sqrtPart true x y * sqrtPart false x y = |y| / 2 := by
  have h1 := sqrtPart_sq true (x := x) hy
  have h2 := sqrtPart_sq false (x := x) hy
  have p1 := sqrtPart_pos true (x := x) hy
  have p2 := sqrtPart_pos false (x := x) hy
  have hr : √(x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
  refine (pow_left_inj₀ (mul_pos p1 p2).le (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, h1, h2, div_pow, sq_abs]
  have := sq_abs x
  nlinarith

theorem LEncl_sum {l : List AzBigExpFloat} (hl : AllFinite l) (h0 : 0 < realSum l) (w : ℕ) [NeZero w]
    (hu : (1 / 2 : ℝ) ^ w ≤ 1 / 8) :
    LEncl ((sumPrecRound l w .Floor).1, (sumPrecRound l w .Ceiling).1) (realSum l)
      (6 * (1 / 2 : ℝ) ^ w) := by
  rw [sumPrecRound_eq, sumPrecRound_eq, spec_sum_of_finite hl]
  obtain ⟨lo, hlo, l1, l2⟩ := roundVal_floor_abs w (realSum l)
  obtain ⟨hi, hhi, h1, h2⟩ := roundVal_ceiling_abs w (realSum l)
  rw [abs_of_pos h0] at l2 h2
  obtain ⟨p1, p2⟩ := round_pos_combine (lam := 0) h0 (by rw [Real.exp_zero, mul_one])
    (by positivity) hu l2 h2
  rw [zero_add] at p2
  exact ⟨lo, hi, hlo, hhi, p1, l1, h1, p2⟩

variable {a b d : AzBigExpFloat}

theorem fval_abs_spec {x : AzBigExpFloat} (hx : x.isFinite = true) :
    x.abs.toVal = some ((|fval x| : ℝ) : EReal) := by
  rw [toVal_abs, toVal_of_isFinite hx, Option.map_some, ← EReal.coe_neg]
  rfl

theorem sqrtLargeEncl_spec (ha : a.isFinite = true) (hb : b.isFinite = true) (hb0 : fval b ≠ 0) (w : ℕ)
    [NeZero w] (hu : (1 / 2 : ℝ) ^ w ≤ 1 / 8) :
    LEncl (sqrtLargeEncl a b w) (sqrtPart true (fval a) (fval b)) (14 * (1 / 2 : ℝ) ^ w) := by
  have haa := toVal_exactMul a a
  have hbb := toVal_exactMul b b
  rw [toVal_of_isFinite ha, Option.bind_some, Option.bind_some, Spec.mul_coe_coe] at haa
  rw [toVal_of_isFinite hb, Option.bind_some, Option.bind_some, Spec.mul_coe_coe] at hbb
  have hl : AllFinite [exactMul a a, exactMul b b] := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact isFinite_of_toVal_coe haa
    · rw [List.mem_singleton.mp hx]; exact isFinite_of_toVal_coe hbb
  have hs : realSum [exactMul a a, exactMul b b] = fval a ^ 2 + fval b ^ 2 := by
    rw [realSum_cons, realSum_cons, realSum_nil, fval_of_toVal_coe haa, fval_of_toVal_coe hbb]; ring
  have h0 : 0 < fval a ^ 2 + fval b ^ 2 := by positivity
  have hu0 : 0 ≤ (1 / 2 : ℝ) ^ w := by positivity
  have e1 := LEncl_sum hl (by rw [hs]; exact h0) w hu
  rw [hs] at e1
  have e2 := lencl_sqrt hu e1
  have e3 := LEncl.add_exact hu e2 (by positivity) (b := Encl.exact a.abs) (fval_abs_spec ha)
    (fval_abs_spec ha) (abs_nonneg _)
  have e4 := lencl_sqrt hu e3.half
  unfold sqrtLargeEncl sqrtPart
  simp only [↓reduceIte]
  exact e4.mono (by linarith)

theorem sqrtPartEncl_spec (plus : Bool) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hb0 : fval b ≠ 0) (hd : d.isFinite = true) (hd0 : 0 < fval d) (w : ℕ) [NeZero w]
    (hu : (1 / 2 : ℝ) ^ w ≤ 1 / 8) :
    LEncl (sqrtPartEncl plus a b d w) (sqrtPart plus (fval a) (fval b) / fval d)
      (26 * (1 / 2 : ℝ) ^ w) := by
  have hu0 : 0 ≤ (1 / 2 : ℝ) ^ w := by positivity
  have e := sqrtLargeEncl_spec ha hb hb0 w hu
  have hdE := LEncl.exact (toVal_of_isFinite hd) hd0
  unfold sqrtPartEncl
  dsimp only
  cases plus with
  | true =>
    simp only [↓reduceIte]
    exact (LEncl.div hu e hdE).mono (by linarith)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have e2 := (LEncl.div hu (LEncl.exact (fval_abs_spec hb) (abs_pos.mpr hb0)) e).half
    have hv : |fval b| / sqrtPart true (fval a) (fval b) / 2 = sqrtPart false (fval a) (fval b) := by
      have h1 := sqrtPart_mul (x := fval a) hb0
      have h2 := sqrtPart_pos true (x := fval a) hb0
      rw [div_div, div_eq_iff (by positivity)]
      linarith
    rw [hv] at e2
    exact (LEncl.div hu e2 hdE).mono (by linarith)

theorem sqrtPartCompare_eq (plus : Bool) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hb0 : fval b ≠ 0) (hd : d.isFinite = true) (hd0 : 0 < fval d) {t : AzBigExpFloat} {tv : ℝ}
    (ht : t.toVal = some (tv : EReal)) (ht0 : 0 < tv) :
    sqrtPartCompare plus a b d t = some (compare (sqrtPart plus (fval a) (fval b) / fval d) tv) := by
  have hmul : ∀ {x y : AzBigExpFloat} {u v : ℝ}, x.toVal = some (u : EReal) → y.toVal = some (v : EReal) →
      (exactMul x y).toVal = some ((u * v : ℝ) : EReal) := fun hx hy => by
    rw [toVal_exactMul, hx, hy, Option.bind_some, Option.bind_some, Spec.mul_coe_coe]
  have hneg : ∀ {x : AzBigExpFloat} {u : ℝ}, x.toVal = some (u : EReal) →
      (-x).toVal = some ((-u : ℝ) : EReal) := fun hx => by
    rw [toVal_neg, hx, Option.map_some, EReal.coe_neg]
  have hsh : ∀ {x : AzBigExpFloat} {u : ℝ}, x.toVal = some (u : EReal) →
      (x <<< (2 : ℕ)).toVal = some ((4 * u : ℝ) : EReal) := fun hx => by
    rw [toVal_shiftLeft_nat (isFinite_of_toVal_coe hx), fval_of_toVal_coe hx]
    congr 2
    norm_num
    ring
  have hT := hmul ht (toVal_of_isFinite hd)
  set T := tv * fval d with hTd
  have hT0 : 0 < T := mul_pos ht0 hd0
  have hT2 := hmul hT hT
  have hbb := hmul (toVal_of_isFinite hb) (toVal_of_isFinite hb)
  have hm := hsh (hmul (fval_abs_spec ha) hT2)
  have h4 := hneg (hsh (hmul hT2 hT2))
  have hms : (if plus then exactMul a.abs (exactMul (exactMul t d) (exactMul t d)) <<< (2 : ℕ)
      else -(exactMul a.abs (exactMul (exactMul t d) (exactMul t d)) <<< (2 : ℕ))).toVal
      = some (((if plus then 1 else -1) * (4 * (|fval a| * (T * T))) : ℝ) : EReal) := by
    cases plus
    · simpa using hneg hm
    · simpa using hm
  unfold sqrtPartCompare
  dsimp only
  have hl : AllFinite [exactMul b b,
      if plus then exactMul a.abs (exactMul (exactMul t d) (exactMul t d)) <<< (2 : ℕ)
      else -(exactMul a.abs (exactMul (exactMul t d) (exactMul t d)) <<< (2 : ℕ)),
      -(exactMul (exactMul (exactMul t d) (exactMul t d)) (exactMul (exactMul t d) (exactMul t d))
        <<< (2 : ℕ))] := fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact isFinite_of_toVal_coe hbb
    · exact isFinite_of_toVal_coe hms
    · exact isFinite_of_toVal_coe h4
  rw [sumPrecRound_eq, spec_sum_of_finite hl, partialCompare_roundVal_floor_zero, realSum_cons,
    realSum_cons, realSum_cons, realSum_nil, fval_of_toVal_coe hbb, fval_of_toVal_coe hms,
    fval_of_toVal_coe h4]
  congr 1
  -- the factorization
  set X := sqrtPart plus (fval a) (fval b) with hX
  have hX0 : 0 < X := sqrtPart_pos plus hb0
  have hXs := sqrtPart_sq plus (x := fval a) hb0
  rw [← hX] at hXs
  have hr : √(fval a ^ 2 + fval b ^ 2) ^ 2 = fval a ^ 2 + fval b ^ 2 := Real.sq_sqrt (by positivity)
  have hrgt := abs_lt_sqrt_add (x := fval a) hb0
  set r := √(fval a ^ 2 + fval b ^ 2) with hrd
  have ha2 := sq_abs (fval a)
  have ha0 := abs_nonneg (fval a)
  obtain ⟨G, hG0, hG⟩ : ∃ G : ℝ, 0 < G ∧
      fval b * fval b + ((if plus then 1 else -1) * (4 * (|fval a| * (T * T)))
        + (-(4 * (T * T * (T * T))) + 0)) = (X - T) * G := by
    refine ⟨4 * (X + T) * (X ^ 2 + T ^ 2 - (if plus then |fval a| else -|fval a|)), ?_, ?_⟩
    · have : 0 < X ^ 2 + T ^ 2 - (if plus then |fval a| else -|fval a|) := by
        rw [hXs]
        have := pow_pos hT0 2
        split_ifs <;> linarith
      positivity
    · have hb2 : fval b * fval b = 4 * X ^ 2 * (X ^ 2 - (if plus then |fval a| else -|fval a|)) := by
        rw [hXs]
        split_ifs <;> nlinarith
      rw [hb2]
      split_ifs <;> ring
  rw [hG]
  have hiff : X / fval d - tv = (X - T) / fval d := by rw [hTd]; field_simp
  rcases lt_trichotomy X T with h | h | h
  · rw [compare_lt_iff_lt.mpr (mul_neg_of_neg_of_pos (by linarith) hG0)]
    exact (compare_lt_iff_lt.mpr (by rw [div_lt_iff₀ hd0]; exact h)).symm
  · rw [compare_eq_iff_eq.mpr (by rw [h, sub_self, zero_mul])]
    exact (compare_eq_iff_eq.mpr (by rw [div_eq_iff hd0.ne']; exact h)).symm
  · rw [compare_gt_iff_gt.mpr (mul_pos (by linarith) hG0)]
    exact (compare_gt_iff_gt.mpr ((lt_div_iff₀ hd0).mpr h)).symm

/-- **The parts of a square root are correctly rounded.** -/
theorem sqrtPartPrecRound_eq (plus : Bool) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hb0 : fval b ≠ 0) (hd : d.isFinite = true) (hd0 : 0 < fval d) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : sqrtPartPrecRound plus a b d p mode
      = roundVal p mode (some ((sqrtPart plus (fval a) (fval b) / fval d : ℝ) : EReal)) := by
  have : NeZero (p + 72) := ⟨by omega⟩
  have hsplit : (1 / 2 : ℝ) ^ (p + 72) = (1 / 2 : ℝ) ^ (p + 1) * (1 / 2 : ℝ) ^ 71 := by
    rw [← pow_add]
  have hp0 : (0 : ℝ) < (1 / 2 : ℝ) ^ (p + 1) := by positivity
  have hp1 : (1 / 2 : ℝ) ^ (p + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h71 : (1 / 2 : ℝ) ^ 71 ≤ 1 / 1024 := by norm_num
  have hsmall : (1 / 2 : ℝ) ^ (p + 72) ≤ (1 / 2 : ℝ) ^ (p + 1) / 1024 := by
    rw [hsplit]; nlinarith
  refine roundByCompare_eq (sqrtPartEncl_spec plus ha hb hb0 hd hd0 (p + 72) (by linarith)) p ?_
    (fun t tv ht ht0 => sqrtPartCompare_eq plus ha hb hb0 hd hd0 ht ht0) mode
  have h1 : 26 * (1 / 2 : ℝ) ^ (p + 72) ≤ (1 / 2 : ℝ) ^ (p + 1) / 2 := by linarith
  have h2 := Real.abs_exp_sub_one_le (x := 26 * (1 / 2 : ℝ) ^ (p + 72))
    (by rw [abs_of_nonneg (by positivity)]; linarith)
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 26 * (1 / 2 : ℝ) ^ (p + 72))] at h2
  linarith [(abs_le.mp h2).2]

end Azurite.AzBigExpFloat
