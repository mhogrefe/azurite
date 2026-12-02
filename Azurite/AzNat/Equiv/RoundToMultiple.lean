/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.RoundToMultiple
public import Azurite.AzNat.Equiv.DivRound
public import Azurite.AzNat.Equiv.ShiftRightRound
public import Azurite.AzNat.Equiv.Sub
public import Azurite.AzNat.Equiv.Mul.Dispatch
public import Azurite.AzNat.Equiv.Add
public import Azurite.AzNat.Equiv.Compare
public import Azurite.AzNat.Equiv.Size
public import Azurite.AzNat.Equiv.TestBit
public import Azurite.AzNat.Equiv.IsMultipleOfPow2
public import Azurite.AzNat.Equiv.Parity
public import Azurite.AzNat.Equiv.Pow2
public import Azurite.AzNat.Equiv.ModPow2

@[expose] public section

/-!
# Correctness of `roundToMultiple` and `roundToMultipleOfPowerOf2`

`roundToMultiple_eq`: for `y ≠ 0`, `roundToMultiple x y mode` is `y` times `x.divRound y mode`
(whose value is the rounding of `x / y` in `mode`, `toNat_divRound`), with the same `Ordering`;
`snd_roundToMultiple`: the `Ordering` is the result against `x`, also for `y = 0`, where the
result is `0` (`roundToMultiple_zero_right`).  `roundToMultipleOfPowerOf2` is `2^k` times
`x.shiftRightRound mode k`, with its `Ordering` against `x`.
-/

namespace Azurite.AzNat

/-- **`roundToMultiple` is `y` times the rounded quotient**: for `y ≠ 0` it is
`(y * (x.divRound y mode).1, (x.divRound y mode).2)`. -/
theorem roundToMultiple_eq (x y : AzNat) (mode : RoundingMode) (hy : y.limbs.size ≠ 0) :
    roundToMultiple x y mode = (y * (x.divRound y mode).1, (x.divRound y mode).2) := by
  have hdm := (divMod_toNat x y).1
  unfold roundToMultiple
  simp only [hy, ↓reduceIte]
  rw [divRound_fst, divRound_snd]
  generalize hq : (x.divMod y).1 = q at hdm ⊢
  generalize hr : (x.divMod y).2 = r at hdm ⊢
  have hq1 : (q.addUInt64 1).toNat = q.toNat + 1 := by rw [toNat_addUInt64]; rfl
  have hdown : (x - r).toNat = y.toNat * q.toNat := by
    rw [toNat_sub]; rw [← hdm]; ring_nf; omega
  have hup : (x - r + y).toNat = y.toNat * (q.addUInt64 1).toNat := by
    rw [toNat_add, hdown, hq1]; ring
  by_cases hr0 : r.limbs.size = 0
  · have : r.toNat = 0 := (toNat_eq_zero_iff r).mpr hr0
    simp only [hr0, ↓reduceIte]
    exact Prod.ext (toNat_injective (by rw [toNat_mul]; rw [this] at hdm; rw [← hdm]; ring)) rfl
  · simp only [hr0, ↓reduceIte]
    have hD : ∀ o : Ordering, (x - r, o) = (y * q, o) := fun o =>
      Prod.ext (toNat_injective (by rw [hdown, toNat_mul])) rfl
    have hU : ∀ o : Ordering, (x - r + y, o) = (y * q.addUInt64 1, o) := fun o =>
      Prod.ext (toNat_injective (by rw [hup, toNat_mul])) rfl
    cases mode
    · exact hD _
    · exact hU _
    · exact hD _
    · exact hU _
    · simp only []
      cases cmpDouble y r
      · exact hU _
      · simp only []; split_ifs
        · exact hU _
        · exact hD _
      · exact hD _

/-- The `Ordering` of `roundToMultiple`: the result against `x`. -/
theorem snd_roundToMultiple (x y : AzNat) (mode : RoundingMode) :
    (roundToMultiple x y mode).2 = Ord.compare (roundToMultiple x y mode).1.toNat x.toNat := by
  by_cases hy : y.limbs.size = 0
  · unfold roundToMultiple
    simp only [hy, ↓reduceIte, toNat_zero]
    by_cases hx : x.limbs.size = 0
    · simp only [hx, ↓reduceIte, (toNat_eq_zero_iff x).mpr hx]; rfl
    · simp only [hx, ↓reduceIte]
      have : x.toNat ≠ 0 := fun h => hx ((toNat_eq_zero_iff x).mp h)
      exact (compare_lt_iff_lt.mpr (Nat.pos_of_ne_zero this)).symm
  · have hyp : 0 < y.toNat := Nat.pos_of_ne_zero fun h => hy ((toNat_eq_zero_iff y).mp h)
    rw [roundToMultiple_eq x y mode hy]
    simp only [toNat_mul]
    rw [snd_divRound x y mode hyp, Nat.mul_comm,
      compare_nat_mul_div_eq_compare_real_div _ _ _ hyp]

/-- The value of `roundToMultiple` for `y ≠ 0`: `y` times `x / y` rounded in `mode`. -/
theorem toNat_roundToMultiple (x y : AzNat) (mode : RoundingMode) (hy : y.limbs.size ≠ 0) :
    (roundToMultiple x y mode).1.toNat = y.toNat * (x.divRound y mode).1.toNat := by
  rw [roundToMultiple_eq x y mode hy, toNat_mul]

/-- `roundToMultiple x 0 mode = (0, ·)`: the only multiple of `0`. -/
theorem roundToMultiple_zero_right (x : AzNat) (mode : RoundingMode) :
    (roundToMultiple x 0 mode).1 = 0 := by
  unfold roundToMultiple; simp; rfl

/-- Limb `j` after `zeroLowLimbs.go q a i`: zero for `i ≤ j < q`, else unchanged. -/
theorem zeroLowLimbs.go_getElem (q : Nat) (a : Array UInt64) (i j : Nat)
    (hj : j < (zeroLowLimbs.go q a i).size) :
    (zeroLowLimbs.go q a i)[j] = if i ≤ j ∧ j < q then 0 else a[j]'(by
      rw [zeroLowLimbs.go_size] at hj; exact hj) := by
  induction h : q - i generalizing a i with
  | zero =>
    have hiq : ¬ i < q := by omega
    have e : zeroLowLimbs.go q a i = a := by rw [zeroLowLimbs.go]; simp [hiq]
    simp only [e]
    split_ifs with hc
    · omega
    · rfl
  | succ m ih =>
    have hiq : i < q := by omega
    have e : zeroLowLimbs.go q a i = zeroLowLimbs.go q (a.setIfInBounds i 0) (i + 1) := by
      rw [zeroLowLimbs.go]; simp [hiq]
    simp only [e]
    rw [ih (a.setIfInBounds i 0) (i + 1) (by rw [← e]; exact hj) (by omega)]
    rw [Array.getElem_setIfInBounds]
    split_ifs <;> first | rfl | omega

/-- `zeroLowLimbs a q` is `q` zeros (at most `a.size`) followed by `a` from index `q`. -/
theorem zeroLowLimbs_toList (a : Array UInt64) (q : Nat) :
    (zeroLowLimbs a q).toList = List.replicate (min q a.size) 0 ++ a.toList.drop q := by
  apply List.ext_getElem
  · simp [zeroLowLimbs, zeroLowLimbs.go_size]; omega
  · intro j h1 h2
    have hs : (zeroLowLimbs a q).toList.length = a.size := by
      simp [zeroLowLimbs, zeroLowLimbs.go_size]
    rw [hs] at h1
    simp only [Array.getElem_toList, zeroLowLimbs]
    rw [zeroLowLimbs.go_getElem, List.getElem_append]
    simp only [List.length_replicate]
    split_ifs with hc hd hd
    · simp
    · omega
    · omega
    · simp only [List.getElem_drop, Array.getElem_toList]
      congr 1; omega

/-- The cleared limbs: `q` zeros, the masked limb `q`, then the limbs above. -/
theorem clearedLimbs_toList (x : Array UInt64) (k : Nat) (h : k / 64 < x.size) :
    (clearedLimbs x k h).toList = List.replicate (k / 64) 0 ++
      ((x[k / 64] >>> (k % 64).toUInt64) <<< (k % 64).toUInt64) :: x.toList.drop (k / 64 + 1) := by
  unfold clearedLimbs
  split_ifs
  · rw [Array.toList_append, Array.toList_push, Array.toList_replicate, Array.toList_extract,
      List.extract_eq_take_drop, List.take_of_length_le (by simp)]
    simp
  · rw [Array.toList_setIfInBounds, zeroLowLimbs_toList, Nat.min_eq_left h.le,
      List.drop_eq_getElem_cons (by simpa using h), List.set_append_right _ _ (by simp)]
    simp

/-- Shifting a limb down and up by `r < 64` clears its low `r` bits. -/
theorem shr_shl_toNat (u : UInt64) (r : Nat) (hr : r < 64) :
    ((u >>> r.toUInt64) <<< r.toUInt64).toNat = u.toNat / 2 ^ r * 2 ^ r := by
  have hr' : (r.toUInt64).toNat % 64 = r := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : r < 2 ^ 64),
      Nat.mod_eq_of_lt hr]
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, hr', Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  apply Nat.mod_eq_of_lt
  exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) u.toNat_lt

/-- The cleared limbs hold `x` rounded down to a multiple of `2^k`. -/
theorem toNatLimbsList_clearedLimbs (x : Array UInt64) (k : Nat) (h : k / 64 < x.size) :
    toNatLimbsList (clearedLimbs x k h).toList
      = toNatLimbsList x.toList / 2 ^ k * 2 ^ k := by
  rw [clearedLimbs_toList, toNatLimbsList_append, toNatLimbsList_cons,
    shr_shl_toNat _ _ (Nat.mod_lt _ (by norm_num))]
  have hz : toNatLimbsList (List.replicate (k / 64) (0 : UInt64)) = 0 := by
    induction k / 64 with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, toNatLimbsList_cons, ih]; rfl
  rw [hz, List.length_replicate]
  set q := k / 64
  set r := k % 64
  set D := toNatLimbsList (x.toList.drop (q + 1))
  set u := (x[q]).toNat
  have hX : toNatLimbsList x.toList
      = toNatLimbsList (x.toList.take q) + (u + D * 2 ^ 64) * 2 ^ (64 * q) := by
    rw [toNatLimbsList_take_drop x.toList q (by simp; omega),
      List.drop_eq_getElem_cons (by simpa using h),
      toNatLimbsList_cons]
    simp [u, D]; ring
  have hT : toNatLimbsList (x.toList.take q) < 2 ^ (64 * q) := by
    have := toNatLimbsList_lt_pow (x.toList.take q)
    rwa [List.length_take, Nat.min_eq_left (by simp; omega)] at this
  have hk : 2 ^ k = 2 ^ (64 * q) * 2 ^ r := by rw [← Nat.pow_add]; congr 1; omega
  have hdiv : toNatLimbsList x.toList / 2 ^ k = u / 2 ^ r + D * 2 ^ (64 - r) := by
    rw [hk, ← Nat.div_div_eq_div_mul, hX, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hT, Nat.zero_add]
    have h64 : (2 : Nat) ^ 64 = 2 ^ (64 - r) * 2 ^ r := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [h64, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
  rw [hdiv, hk]
  have h64 : (2 : Nat) ^ 64 = 2 ^ (64 - r) * 2 ^ r := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [h64]; ring

/-- `addLimbAt a q b` adds `b · 2^(64q)`. -/
theorem toNatLimbsList_addLimbAt (a : Array UInt64) (q : Nat) (b : UInt64) (h : q < a.size) :
    toNatLimbsList (addLimbAt a q b h).toList
      = toNatLimbsList a.toList + b.toNat * 2 ^ (64 * q) := by
  unfold addLimbAt
  set r := addLimb a q a.size b h.le (Nat.le_refl _) with hr
  have hsz : r.1.size = a.size := addLimb_size a q a.size b _ _
  have hmain : toNatLimbsList ((r.1.toList.drop q).take (a.size - q))
      + r.2.toNat * 2 ^ (64 * (a.size - q))
      = toNatLimbsList ((a.toList.drop q).take (a.size - q)) + b.toNat :=
    addLimb_toNat a q a.size b h.le (Nat.le_refl _) h
  show toNatLimbsList (if r.2 = true then r.1.push 1 else r.1).toList = _
  have htake := addLimb_toList_take a q a.size b h.le (Nat.le_refl _)
  rw [← hr] at htake
  have hdA : (a.toList.drop q).take (a.size - q) = a.toList.drop q :=
    List.take_of_length_le (by simp)
  have hdR : (r.1.toList.drop q).take (a.size - q) = r.1.toList.drop q :=
    List.take_of_length_le (by simp [hsz])
  rw [hdA, hdR] at hmain
  have hA := toNatLimbsList_take_drop a.toList q (by simp; omega)
  have hR := toNatLimbsList_take_drop r.1.toList q (by simp [hsz]; omega)
  rw [htake] at hR
  have hp : (2 : Nat) ^ (64 * a.size) = 2 ^ (64 * (a.size - q)) * 2 ^ (64 * q) := by
    rw [← Nat.pow_add]; congr 1; omega
  rcases hc : r.2 with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hc] at hmain
    simp only [Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at hmain
    rw [hR, hA, hmain]; ring
  · simp only [↓reduceIte]
    rw [Array.toList_push, toNatLimbsList_append_singleton, Array.length_toList, hsz]
    rw [hc] at hmain
    simp only [Bool.toNat_true, Nat.one_mul] at hmain
    have : toNatLimbsList (r.1.toList.drop q) * 2 ^ (64 * q) + 2 ^ (64 * a.size)
        = (toNatLimbsList (a.toList.drop q) + b.toNat) * 2 ^ (64 * q) := by
      rw [hp, ← hmain]; ring
    rw [hR, hA]
    simp only [UInt64.toNat_one, Nat.one_mul]
    nlinarith [this]

/-- **`roundToMultipleOfPowerOf2` is the rounded shift, shifted back**, value and
`Ordering`. -/
theorem roundToMultipleOfPowerOf2_eq (x : AzNat) (k : Nat) (mode : RoundingMode) :
    roundToMultipleOfPowerOf2 x k mode
      = ((x.shiftRightRound mode k).1 <<< k, (x.shiftRightRound mode k).2) := by
  set N := x.toNat with hN
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  have hshr : (x.shiftRight k).toNat = N / 2 ^ k := toNat_shiftRight x k
  have hshr1 : ((x.shiftRight k).addUInt64 1).toNat = N / 2 ^ k + 1 := by
    rw [toNat_addUInt64, hshr]; rfl
  -- the two candidate results
  have hdown : ∀ h : k / 64 < x.limbs.size, (ofLimbs (clearedLimbs x.limbs k h)).toNat
      = N / 2 ^ k * 2 ^ k := fun h => by rw [toNat_ofLimbs, toNatLimbsList_clearedLimbs]; rfl
  have hup : ∀ (h : k / 64 < x.limbs.size) (h' : k / 64 < (clearedLimbs x.limbs k h).size),
      (ofLimbs (addLimbAt (clearedLimbs x.limbs k h) (k / 64)
        ((1 : UInt64) <<< (k % 64).toUInt64) h')).toNat = (N / 2 ^ k + 1) * 2 ^ k := by
    intro h h'
    rw [toNat_ofLimbs, toNatLimbsList_addLimbAt, toNatLimbsList_clearedLimbs]
    have hr : k % 64 < 64 := Nat.mod_lt _ (by norm_num)
    have h1 : ((1 : UInt64) <<< (k % 64).toUInt64).toNat = 2 ^ (k % 64) := by
      rw [UInt64.toNat_shiftLeft, Nat.toUInt64_eq, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega : k % 64 < 2 ^ 64), Nat.mod_eq_of_lt hr, UInt64.toNat_one,
        Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hr)
    rw [h1, Nat.add_mul, Nat.one_mul, ← Nat.pow_add]
    congr 2; omega
  have hsmall : ¬ k / 64 < x.limbs.size → N / 2 ^ k = 0 := by
    intro h
    apply Nat.div_eq_of_lt
    exact lt_of_lt_of_le (toNat_lt_pow x) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hmk : x.isMultipleOfPow2 k = decide (2 ^ k ∣ N) := isMultipleOfPow2_eq x k
  -- the right-hand side, by cases
  have hR : ((x.shiftRightRound mode k).1.toNat, (x.shiftRightRound mode k).2)
      = if 2 ^ k ∣ N then (N / 2 ^ k, Ordering.eq)
        else if roundsUpPow2 x k mode then (N / 2 ^ k + 1, .gt) else (N / 2 ^ k, .lt) := by
    rw [shiftRightRound_fst, shiftRightRound_snd]
    by_cases hd : 2 ^ k ∣ N
    · have hk1 : k ≠ 0 → x.testBit (k - 1) = false := by
        intro hk0
        rw [testBit_eq_toNat_testBit, Nat.testBit_eq_decide_div_mod_eq]
        obtain ⟨c, hc⟩ := hd
        have : (2 : Nat) ^ k = 2 ^ (k - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
        rw [← hN, hc, this, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
        simp
      cases mode <;> simp [hmk, hd, hshr]
      by_cases hk0 : k = 0
      · subst hk0; simp; exact hN.symm
      · simp [hk0, hk1 hk0, hshr]
    · have hk0 : k ≠ 0 := by rintro rfl; exact hd (by simp)
      have hodd : (x.shiftRight k).isOdd = x.testBit k := by
        rw [Bool.eq_iff_iff, isOdd_iff, hshr, testBit_eq_toNat_testBit,
          Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, Nat.odd_iff]
      cases mode <;> simp [hmk, hd, hshr, hshr1, roundsUpPow2, hk0, hodd]
      split_ifs <;> simp_all
  have hR1 := congrArg Prod.fst hR
  have hR2 := congrArg Prod.snd hR
  simp only at hR1 hR2
  have hl : ((x.shiftRightRound mode k).1 <<< k).toNat
      = (x.shiftRightRound mode k).1.toNat * 2 ^ k := by
    rw [toNat_hShiftLeft, Nat.shiftLeft_eq]
  unfold roundToMultipleOfPowerOf2
  by_cases hd : 2 ^ k ∣ N
  · simp only [hd, ↓reduceIte] at hR1 hR2
    simp only [hmk, hd, decide_true, ↓reduceIte]
    refine Prod.ext (toNat_injective ?_) hR2.symm
    rw [hl, hR1, Nat.div_mul_cancel hd]
  · simp only [hd, ↓reduceIte] at hR1 hR2
    simp only [hmk, hd, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hu : roundsUpPow2 x k mode
    · simp only [hu, ↓reduceIte] at hR1 hR2
      by_cases h : k / 64 < x.limbs.size
      · simp only [h, ↓reduceDIte, hu, ↓reduceIte]
        refine Prod.ext (toNat_injective ?_) hR2.symm
        rw [hl, hR1, hup]
      · simp only [h, ↓reduceDIte, hu, ↓reduceIte]
        refine Prod.ext (toNat_injective ?_) hR2.symm
        rw [hl, hR1, toNat_pow2, hsmall h]; ring
    · simp only [hu, ↓reduceIte, Bool.false_eq_true] at hR1 hR2
      by_cases h : k / 64 < x.limbs.size
      · simp only [h, ↓reduceDIte, hu, Bool.false_eq_true, ↓reduceIte]
        refine Prod.ext (toNat_injective ?_) hR2.symm
        rw [hl, hR1, hdown]
      · simp only [h, ↓reduceDIte, hu, Bool.false_eq_true, ↓reduceIte]
        refine Prod.ext (toNat_injective ?_) hR2.symm
        rw [hl, hR1, toNat_zero, hsmall h]; ring

/-- `roundToMultipleOfPowerOf2 x k mode` is `2^k` times `x / 2^k` rounded in `mode`. -/
theorem toNat_roundToMultipleOfPowerOf2 (x : AzNat) (k : Nat) (mode : RoundingMode) :
    (roundToMultipleOfPowerOf2 x k mode).1.toNat =
      (x.shiftRightRound mode k).1.toNat * 2 ^ k := by
  rw [roundToMultipleOfPowerOf2_eq, toNat_hShiftLeft, Nat.shiftLeft_eq]

/-- The `Ordering` of `roundToMultipleOfPowerOf2`: the result against `x`. -/
theorem snd_roundToMultipleOfPowerOf2 (x : AzNat) (k : Nat) (mode : RoundingMode) :
    (roundToMultipleOfPowerOf2 x k mode).2 =
      Ord.compare (roundToMultipleOfPowerOf2 x k mode).1.toNat x.toNat := by
  rw [toNat_roundToMultipleOfPowerOf2,
    compare_nat_mul_div_eq_compare_real_div _ _ _ (Nat.two_pow_pos k)]
  rw [roundToMultipleOfPowerOf2_eq]
  rw [AzNat.snd_shiftRightRound]
  push_cast; rfl

end Azurite.AzNat
