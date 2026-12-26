/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.ShiftRoundWithOrdering
public import Azurite.AzNat.Equiv.ShiftRightRound
public import Azurite.AzNat.Equiv.ShiftLeft
public import Azurite.AzNat.Equiv.Sub

/-!
# Correctness of the rounded shifts of inexact values and the signed-count shifts

* `AzNat.shiftRightRound_qr`: `shiftRightRound` in quotient-and-remainder form
  (`natRoundQR`), a reusable characterization.
* `AzNat.shiftRightRoundWithOrdering_eq`: away from the impossible case (`n = 0`, `o = .gt`),
  `shiftRightRoundWithOrdering n sh mode o` is the rounded shift of `4n - o` by `sh + 2`
  (Malachite's naive form), so `toNat_shiftRightRoundWithOrdering` and
  `snd_shiftRightRoundWithOrdering` read it as the rounding of the exact value
  `shrOrdArg n o / 4` (which `compare_shrOrdArg` places on the `o` side of `n`).
* `shiftLeftRound`, `shiftRightRoundInt`, `shiftLeftInt`, `shiftRightInt`: real-valued specs.
-/

@[expose] public section

namespace Azurite
open RoundingTarget

/-- Rounding `(D q + s) / D` (with `s < D`) in `mode`, from the quotient `q` and the remainder
`s`: the value and how it compares with the exact quotient. -/
def natRoundQR (q s D : ℕ) : RoundingMode → ℕ × Ordering
  | .Floor | .Down => (q, if s = 0 then .eq else .lt)
  | .Ceiling | .Up => if s = 0 then (q, .eq) else (q + 1, .gt)
  | .Nearest =>
    if s = 0 then (q, .eq)
    else if 2 * s < D then (q, .lt)
    else if D < 2 * s then (q + 1, .gt)
    else if q % 2 = 1 then (q + 1, .gt) else (q, .lt)

/-- The scaled exact value standing behind `n` with ordering `o`: `4n + 1` if the exact value
is above `n` (`o = .lt`), `4n - 1` if below (`o = .gt`), `4n` if equal. -/
def shrOrdArg (n : ℕ) : Ordering → ℕ
  | .lt => 4 * n + 1
  | .eq => 4 * n
  | .gt => 4 * n - 1

/-- `n` compares with the exact value `shrOrdArg n o / 4` as `o` says. -/
theorem compare_shrOrdArg (n : ℕ) (o : Ordering) (h : ¬(n = 0 ∧ o = .gt)) :
    compare (n : ℝ) ((shrOrdArg n o : ℝ) / 4) = o := by
  cases o
  · simp only [shrOrdArg]
    exact compare_lt_iff_lt.mpr (by push_cast; linarith)
  · simp only [shrOrdArg]
    exact compare_eq_iff_eq.mpr (by push_cast; ring)
  · have hn : 1 ≤ n := by simp at h; omega
    simp only [shrOrdArg]
    exact compare_gt_iff_gt.mpr (by rw [Nat.cast_sub (by omega)]; push_cast; linarith)

private theorem AzNat.isMultipleOfPow2_eq_decide (n : AzNat) (k : ℕ) :
    n.isMultipleOfPow2 k = decide (n.toNat % 2 ^ k = 0) := by
  rw [isMultipleOfPow2_eq]
  simp only [Nat.dvd_iff_mod_eq_zero]

/-- The `Nearest` tie test of `shiftRightRound`: bit `sh - 1` set and the bits below clear
means the remainder is exactly half of `2^sh`. -/
theorem AzNat.half_cond_iff (n : AzNat) (sh : ℕ) :
    (sh ≠ 0 ∧ n.testBit (sh - 1) = true ∧ n.isMultipleOfPow2 (sh - 1) = true) ↔
      2 * (n.toNat % 2 ^ sh) = 2 ^ sh := by
  rcases Nat.eq_zero_or_pos sh with h0 | hsh
  · subst h0; simp
  have hP : 2 ^ sh = 2 * 2 ^ (sh - 1) := by
    rw [← pow_succ']; congr 1; omega
  set r := n.toNat % 2 ^ sh with hr
  have hrlt : r < 2 ^ sh := Nat.mod_lt _ (by positivity)
  have hbit : n.testBit (sh - 1) = true ↔ 2 ^ (sh - 1) ≤ r := by
    rw [testBit_eq_toNat_testBit, ← testBit_top_true_iff_half_le r sh hsh hrlt, hr,
      Nat.testBit_mod_two_pow]
    simp [show sh - 1 < sh by omega]
  have hmod : n.toNat % 2 ^ (sh - 1) = r % 2 ^ (sh - 1) := by
    rw [hr, Nat.mod_mod_of_dvd]
    exact pow_dvd_pow 2 (by omega)
  rw [isMultipleOfPow2_eq_decide, decide_eq_true_eq, hmod, hbit]
  constructor
  · rintro ⟨-, hle, hz⟩
    obtain ⟨t, ht⟩ : ∃ t, r = 2 ^ (sh - 1) + t := ⟨r - 2 ^ (sh - 1), by omega⟩
    rw [ht, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hz
    omega
  · intro h
    refine ⟨by omega, by omega, ?_⟩
    rw [show r = 2 ^ (sh - 1) by omega, Nat.mod_self]

/-- **`shiftRightRound` in quotient-and-remainder form.** -/
theorem AzNat.shiftRightRound_qr (n : AzNat) (mode : RoundingMode) (sh : ℕ) :
    ((n.shiftRightRound mode sh).1.toNat, (n.shiftRightRound mode sh).2) =
      natRoundQR (n.toNat / 2 ^ sh) (n.toNat % 2 ^ sh) (2 ^ sh) mode := by
  have hq : (n.shiftRight sh).toNat = n.toNat / 2 ^ sh := toNat_shiftRight _ _
  have h1 : ((1 : UInt64).toNat : ℕ) = 1 := rfl
  rw [shiftRightRound_fst, shiftRightRound_snd]
  cases mode with
  | Floor | Down =>
    simp only [natRoundQR, hq, isMultipleOfPow2_eq_decide]
    split_ifs <;> simp_all
  | Ceiling | Up =>
    simp only [natRoundQR, isMultipleOfPow2_eq_decide]
    split_ifs <;> simp_all [toNat_addUInt64]
  | Nearest =>
    simp only [natRoundQR]
    rcases Nat.eq_zero_or_pos sh with h0 | hsh
    · subst h0; simp [Nat.mod_one]
    have hsh0 : sh ≠ 0 := by omega
    have hhalf := half_cond_iff n sh
    have hrlt : n.toNat % 2 ^ sh < 2 ^ sh := Nat.mod_lt _ (by positivity)
    have hP : 2 ^ sh = 2 * 2 ^ (sh - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hbit : n.testBit (sh - 1) = true ↔ 2 ^ sh ≤ 2 * (n.toNat % 2 ^ sh) := by
      have : n.testBit (sh - 1) = (n.toNat % 2 ^ sh).testBit (sh - 1) := by
        rw [testBit_eq_toNat_testBit, Nat.testBit_mod_two_pow]
        simp [show sh - 1 < sh by omega]
      rw [this, testBit_top_true_iff_half_le _ sh hsh hrlt]
      omega
    have hodd : (n.shiftRight sh).isOdd = true ↔ n.toNat / 2 ^ sh % 2 = 1 := by
      rw [isOdd_iff, hq, Nat.odd_iff]
    simp only [isMultipleOfPow2_eq_decide, decide_eq_true_eq, hsh0, ite_false]
    by_cases hb : n.testBit (sh - 1) = true
    · have hge := hbit.mp hb
      have hr0 : n.toNat % 2 ^ sh ≠ 0 := by omega
      simp only [hb, ite_true, hr0, ite_false]
      by_cases hm : n.isMultipleOfPow2 (sh - 1) = true
      · have heq := hhalf.mp ⟨hsh0, hb, hm⟩
        rw [isMultipleOfPow2_eq_decide, decide_eq_true_eq] at hm
        simp only [hm, ite_true, show ¬ 2 * (n.toNat % 2 ^ sh) < 2 ^ sh by omega,
          show ¬ 2 ^ sh < 2 * (n.toNat % 2 ^ sh) by omega, ite_false]
        by_cases ho : (n.shiftRight sh).isOdd = true
        · simp [ho, hodd.mp ho, toNat_addUInt64, h1, hq]
        · have : ¬ n.toNat / 2 ^ sh % 2 = 1 := fun h => ho (hodd.mpr h)
          simp [ho, this, hq]
      · have hne : 2 * (n.toNat % 2 ^ sh) ≠ 2 ^ sh := fun h =>
          hm ((hhalf.mpr h).2.2)
        rw [isMultipleOfPow2_eq_decide, decide_eq_true_eq] at hm
        simp only [hm, ite_false, show ¬ 2 * (n.toNat % 2 ^ sh) < 2 ^ sh by omega,
          show 2 ^ sh < 2 * (n.toNat % 2 ^ sh) by omega, ite_true]
        simp [toNat_addUInt64, h1, hq]
    · have hlt : 2 * (n.toNat % 2 ^ sh) < 2 ^ sh := by
        by_contra hc; exact hb (hbit.mpr (by omega))
      simp only [hb, Bool.false_eq_true, ite_false]
      by_cases hr0 : n.toNat % 2 ^ sh = 0
      · simp [hr0, hq]
      · simp [hr0, hlt, hq]

/-- Quotient and remainder by `D` of `D q + s` with `s < D`. -/
private theorem div_mod_of_eq {N D q s : ℕ} (hD : 0 < D) (h : N = D * q + s) (hs : s < D) :
    N / D = q ∧ N % D = s :=
  (Nat.div_mod_unique hD).mpr ⟨by rw [h]; ring, hs⟩

/-- `shiftRightRoundWithOrdering` in quotient-and-remainder form: the rounding of
`shrOrdArg n o / 2^(sh + 2)`. -/
theorem AzNat.shiftRightRoundWithOrdering_qr (n : AzNat) (sh : ℕ) (mode : RoundingMode)
    (o : Ordering) (h : ¬(n.toNat = 0 ∧ o = .gt)) :
    ((n.shiftRightRoundWithOrdering sh mode o).1.toNat,
        (n.shiftRightRoundWithOrdering sh mode o).2) =
      natRoundQR (shrOrdArg n.toNat o / 2 ^ (sh + 2)) (shrOrdArg n.toNat o % 2 ^ (sh + 2))
        (2 ^ (sh + 2)) mode := by
  have hP0 : 0 < 2 ^ sh := by positivity
  have h4 : 2 ^ (sh + 2) = 4 * 2 ^ sh := by rw [pow_add]; ring
  have hn := (Nat.div_add_mod n.toNat (2 ^ sh)).symm
  have hrlt : n.toNat % 2 ^ sh < 2 ^ sh := Nat.mod_lt _ hP0
  have hq : (n.shiftRight sh).toNat = n.toNat / 2 ^ sh := toNat_shiftRight _ _
  have h1 : ((1 : UInt64).toNat : ℕ) = 1 := rfl
  have hhalf := half_cond_iff n sh
  have hbase := shiftRightRound_qr n mode sh
  have hmsh := isMultipleOfPow2_eq_decide n sh
  rw [h4]
  unfold shiftRightRoundWithOrdering
  generalize n.toNat / 2 ^ sh = q at hn hq hbase
  generalize n.toNat % 2 ^ sh = r at hn hrlt hhalf hbase hmsh
  generalize 2 ^ sh = P at hP0 hn hrlt hhalf hbase hmsh ⊢
  rw [hmsh]
  cases o with
  | eq =>
    obtain ⟨hd, hm⟩ := div_mod_of_eq (N := shrOrdArg n.toNat .eq) (D := 4 * P) (q := q)
      (s := 4 * r) (by omega) (by simp only [shrOrdArg]; rw [hn]; ring) (by omega)
    simp only [hd, hm]
    rw [hbase]
    cases mode <;> simp only [natRoundQR] <;> split_ifs <;> first | rfl | omega
  | lt =>
    obtain ⟨hd, hm⟩ := div_mod_of_eq (N := shrOrdArg n.toNat .lt) (D := 4 * P) (q := q)
      (s := 4 * r + 1) (by omega) (by simp only [shrOrdArg]; rw [hn]; ring) (by omega)
    simp only [hd, hm]
    by_cases hr0 : r = 0
    · simp only [hr0, decide_true, ite_true]
      cases mode <;> simp [natRoundQR, hq, toNat_addUInt64, h1]; omega
    · simp only [hr0, decide_false, Bool.false_eq_true, ite_false]
      by_cases hh : mode = .Nearest ∧ sh ≠ 0 ∧ n.testBit (sh - 1) = true ∧
          n.isMultipleOfPow2 (sh - 1) = true
      · have h2 := hhalf.mp hh.2
        rw [ite_eq_left hh, hh.1]
        simp only [natRoundQR, reduceCtorEq, ite_false, hq, toNat_addUInt64, h1]
        split_ifs <;> first | rfl | omega
      · rw [ite_eq_right hh, hbase]
        have hnh : mode = .Nearest → 2 * r ≠ P := fun hm h2 => hh ⟨hm, hhalf.mpr h2⟩
        cases mode <;> simp only [natRoundQR] <;> split_ifs <;>
          first | rfl | omega | (exfalso; exact hnh rfl (by omega)) | simp_all
  | gt =>
    have hn0 : n.toNat ≠ 0 := fun h0 => h ⟨h0, rfl⟩
    by_cases hr0 : r = 0
    · have hq1 : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with hq0 | hq0
        · exfalso; apply hn0; rw [hn, hq0, hr0]; ring
        · exact hq0
      obtain ⟨hd, hm⟩ := div_mod_of_eq (N := shrOrdArg n.toNat .gt) (D := 4 * P) (q := q - 1)
        (s := 4 * P - 1) (by omega)
        (by
          simp only [shrOrdArg]; rw [hn, hr0]
          obtain ⟨t, ht⟩ : ∃ t, q = t + 1 := ⟨q - 1, by omega⟩
          rw [ht, Nat.add_sub_cancel]
          have h5 : 1 ≤ 4 * P := by omega
          have h6 : 1 ≤ 4 * (P * (t + 1) + 0) := by nlinarith
          zify [h5, h6]; ring)
        (by omega)
      have hsz : ¬ (n.shiftRight sh).limbs.size = 0 := by
        rw [← toNat_eq_zero_iff, hq]; omega
      simp only [hd, hm, hr0, decide_true, ite_true]
      have e1 : 4 * P - 1 ≠ 0 := by omega
      have e2 : ¬ 2 * (4 * P - 1) < 4 * P := by omega
      have e3 : 4 * P < 2 * (4 * P - 1) := by omega
      cases mode <;>
        simp [natRoundQR, hq, hsz, toNat_sub, show (1 : AzNat).toNat = 1 from toNat_one, e1, e2,
          e3, Nat.sub_add_cancel hq1]
    · obtain ⟨hd, hm⟩ := div_mod_of_eq (N := shrOrdArg n.toNat .gt) (D := 4 * P) (q := q)
        (s := 4 * r - 1) (by omega)
        (by
          simp only [shrOrdArg]; rw [hn]
          have : 4 * (P * q + r) = 4 * P * q + 4 * r := by ring
          omega)
        (by omega)
      simp only [hd, hm, hr0, decide_false, Bool.false_eq_true, ite_false]
      by_cases hh : mode = .Nearest ∧ sh ≠ 0 ∧ n.testBit (sh - 1) = true ∧
          n.isMultipleOfPow2 (sh - 1) = true
      · have h2 := hhalf.mp hh.2
        rw [ite_eq_left hh, hh.1]
        simp only [natRoundQR, ite_true, hq]
        split_ifs <;> first | rfl | omega
      · rw [ite_eq_right hh, hbase]
        have hnh : mode = .Nearest → 2 * r ≠ P := fun hm h2 => hh ⟨hm, hhalf.mpr h2⟩
        cases mode <;> simp only [natRoundQR] <;> split_ifs <;>
          first | rfl | omega | (exfalso; exact hnh rfl (by omega))

/-- **Malachite's naive form.** Away from the impossible case, `shiftRightRoundWithOrdering`
is the rounded shift of `4n - o` by `sh + 2`. -/
theorem AzNat.shiftRightRoundWithOrdering_eq (n : AzNat) (sh : ℕ) (mode : RoundingMode)
    (o : Ordering) (h : ¬(n.toNat = 0 ∧ o = .gt)) :
    n.shiftRightRoundWithOrdering sh mode o =
      (AzNat.ofNat (shrOrdArg n.toNat o)).shiftRightRound mode (sh + 2) := by
  have h1 := shiftRightRoundWithOrdering_qr n sh mode o h
  have h2 := shiftRightRound_qr (AzNat.ofNat (shrOrdArg n.toNat o)) mode (sh + 2)
  rw [toNat_ofNat, ← h1] at h2
  obtain ⟨ha, hb⟩ := Prod.mk.inj h2
  exact Prod.ext (toNat_injective ha.symm) hb.symm

/-- **Correctness of `shiftRightRoundWithOrdering` (value).** The result is the rounding of
`x / 2^sh`, where `x = shrOrdArg n o / 4` is the exact value behind `n` (see
`compare_shrOrdArg`). -/
theorem AzNat.toNat_shiftRightRoundWithOrdering (n : AzNat) (sh : ℕ) (mode : RoundingMode)
    (o : Ordering) (h : ¬(n.toNat = 0 ∧ o = .gt)) :
    (((n.shiftRightRoundWithOrdering sh mode o).1.toNat : ℕ) : EReal) =
      (round natBotSet mode ((shrOrdArg n.toNat o : ℝ) / 4 / 2 ^ sh)).val := by
  rw [shiftRightRoundWithOrdering_eq n sh mode o h]
  have := toNat_shiftRightRound (AzNat.ofNat (shrOrdArg n.toNat o)) mode (sh + 2)
  rw [toNat_ofNat] at this
  rw [div_div, show (4 : ℝ) * 2 ^ sh = 2 ^ (sh + 2) by rw [pow_add]; ring]
  exact_mod_cast this

/-- **Correctness of `shiftRightRoundWithOrdering` (ordering).** The returned ordering compares
the result with the exact `x / 2^sh`. -/
theorem AzNat.snd_shiftRightRoundWithOrdering (n : AzNat) (sh : ℕ) (mode : RoundingMode)
    (o : Ordering) (h : ¬(n.toNat = 0 ∧ o = .gt)) :
    (n.shiftRightRoundWithOrdering sh mode o).2 =
      Ord.compare ((n.shiftRightRoundWithOrdering sh mode o).1.toNat : ℝ)
        ((shrOrdArg n.toNat o : ℝ) / 4 / 2 ^ sh) := by
  rw [shiftRightRoundWithOrdering_eq n sh mode o h, snd_shiftRightRound, toNat_ofNat, div_div,
    show (4 : ℝ) * 2 ^ sh = 2 ^ (sh + 2) by rw [pow_add]; ring]

/-- The impossible case: an exact value just below `0` rounds to `(0, .gt)` in every mode
(the true rounding for `Ceiling`, `Up` and `Nearest`; Malachite panics for `Floor`/`Down`). -/
theorem AzNat.shiftRightRoundWithOrdering_zero_gt (n : AzNat) (sh : ℕ) (mode : RoundingMode)
    (h : n.toNat = 0) :
    (n.shiftRightRoundWithOrdering sh mode .gt).1.toNat = 0 ∧
      (n.shiftRightRoundWithOrdering sh mode .gt).2 = .gt := by
  have hq : (n.shiftRight sh).toNat = 0 := by rw [toNat_shiftRight, h]; simp
  have hm : n.isMultipleOfPow2 sh = true := by
    rw [isMultipleOfPow2_eq_decide, h]; simp
  have hsz : (n.shiftRight sh).limbs.size = 0 := (toNat_eq_zero_iff _).mp hq
  unfold shiftRightRoundWithOrdering
  simp only [hm, ite_true]
  cases mode <;> simp [hsz, hq]

/-- **The `Exact` form.** -/
theorem AzNat.shiftRightExactWithOrdering?_eq_some (n : AzNat) (sh : ℕ) (o : Ordering)
    (m : AzNat) :
    n.shiftRightExactWithOrdering? sh o = some m ↔ o = .eq ∧ m.toNat * 2 ^ sh = n.toNat := by
  unfold shiftRightExactWithOrdering?
  rw [isMultipleOfPow2_eq]
  by_cases ho : o = .eq
  · by_cases hd : 2 ^ sh ∣ n.toNat
    · rw [ite_eq_left ⟨ho, by simpa using hd⟩, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨ho, by rw [toNat_shiftRight]; exact Nat.div_mul_cancel hd⟩
      · rintro ⟨-, hm⟩
        apply toNat_injective
        rw [toNat_shiftRight, ← hm, Nat.mul_div_cancel _ (by positivity)]
    · rw [ite_eq_right (fun hc => hd (by simpa using hc.2))]
      simp only [reduceCtorEq, false_iff, not_and]
      exact fun _ hm => hd ⟨m.toNat, by rw [← hm, mul_comm]⟩
  · rw [ite_eq_right (by tauto)]
    simp [ho]

/-! ### Shifts by signed counts -/

/-- The rounded shift by `0`: the value itself, exactly. -/
theorem AzNat.shiftRightRound_zero (n : AzNat) (mode : RoundingMode) :
    ((n.shiftRightRound mode 0).1.toNat, (n.shiftRightRound mode 0).2) = (n.toNat, .eq) := by
  rw [shiftRightRound_qr]
  cases mode <;> simp [natRoundQR, Nat.mod_one]

/-- **Correctness of `shiftLeftRound` (value)**: the rounding of `n · 2^i`. -/
theorem AzNat.toNat_shiftLeftRound (n : AzNat) (i : ℤ) (mode : RoundingMode) :
    (((n.shiftLeftRound i mode).1.toNat : ℕ) : EReal) =
      (round natBotSet mode ((n.toNat : ℝ) * 2 ^ i)).val := by
  unfold shiftLeftRound
  by_cases hi : 0 ≤ i
  · rw [ite_eq_left hi]
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    have h := toNat_shiftRightRound (n.shiftLeft k) mode 0
    have h0 := congrArg Prod.fst (shiftRightRound_zero (n.shiftLeft k) mode)
    simp only at h0
    rw [h0, pow_zero, div_one, toNat_shiftLeft] at h
    simp only [Int.toNat_natCast, zpow_natCast]
    rw [toNat_shiftLeft]
    exact_mod_cast h
  · rw [ite_eq_right hi]
    obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat (le_of_lt (not_le.mp hi))
    subst hk
    simp only [neg_neg, Int.toNat_natCast, zpow_neg, zpow_natCast]
    rw [← div_eq_mul_inv]
    exact toNat_shiftRightRound n mode k

/-- **Correctness of `shiftLeftRound` (ordering)**. -/
theorem AzNat.snd_shiftLeftRound (n : AzNat) (i : ℤ) (mode : RoundingMode) :
    (n.shiftLeftRound i mode).2 =
      Ord.compare ((n.shiftLeftRound i mode).1.toNat : ℝ) ((n.toNat : ℝ) * 2 ^ i) := by
  unfold shiftLeftRound
  by_cases hi : 0 ≤ i
  · rw [ite_eq_left hi]
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    simp only [Int.toNat_natCast, zpow_natCast, toNat_shiftLeft]
    symm; apply compare_eq_iff_eq.mpr; push_cast; ring
  · rw [ite_eq_right hi]
    obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat (le_of_lt (not_le.mp hi))
    subst hk
    simp only [neg_neg, Int.toNat_natCast, zpow_neg, zpow_natCast]
    rw [snd_shiftRightRound, ← div_eq_mul_inv]

/-- **Correctness of `shiftRightRoundInt` (value)**: the rounding of `n / 2^i`. -/
theorem AzNat.toNat_shiftRightRoundInt (n : AzNat) (i : ℤ) (mode : RoundingMode) :
    (((n.shiftRightRoundInt i mode).1.toNat : ℕ) : EReal) =
      (round natBotSet mode ((n.toNat : ℝ) / 2 ^ i)).val := by
  rw [shiftRightRoundInt, toNat_shiftLeftRound, zpow_neg, div_eq_mul_inv]

/-- **Correctness of `shiftRightRoundInt` (ordering)**. -/
theorem AzNat.snd_shiftRightRoundInt (n : AzNat) (i : ℤ) (mode : RoundingMode) :
    (n.shiftRightRoundInt i mode).2 =
      Ord.compare ((n.shiftRightRoundInt i mode).1.toNat : ℝ) ((n.toNat : ℝ) / 2 ^ i) := by
  rw [shiftRightRoundInt, snd_shiftLeftRound, zpow_neg, div_eq_mul_inv]

/-- **Correctness of `shiftLeftInt`**: `⌊n · 2^i⌋`. -/
theorem AzNat.toNat_shiftLeftInt (n : AzNat) (i : ℤ) :
    (n.shiftLeftInt i).toNat = ⌊(n.toNat : ℝ) * 2 ^ i⌋₊ := by
  unfold shiftLeftInt
  by_cases hi : 0 ≤ i
  · rw [ite_eq_left hi]
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    simp only [Int.toNat_natCast, zpow_natCast, toNat_shiftLeft]
    rw [show (n.toNat : ℝ) * 2 ^ k = ((n.toNat * 2 ^ k : ℕ) : ℝ) by push_cast; ring,
      Nat.floor_natCast]
  · rw [ite_eq_right hi]
    obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat (le_of_lt (not_le.mp hi))
    subst hk
    simp only [neg_neg, Int.toNat_natCast, zpow_neg, zpow_natCast, toNat_shiftRight]
    rw [← div_eq_mul_inv, show ((2 : ℝ) ^ k) = ((2 ^ k : ℕ) : ℝ) by push_cast; rfl,
      Nat.floor_div_eq_div]

/-- **Correctness of `shiftRightInt`**: `⌊n / 2^i⌋`. -/
theorem AzNat.toNat_shiftRightInt (n : AzNat) (i : ℤ) :
    (n.shiftRightInt i).toNat = ⌊(n.toNat : ℝ) / 2 ^ i⌋₊ := by
  rw [shiftRightInt, toNat_shiftLeftInt, zpow_neg, div_eq_mul_inv]

end Azurite
