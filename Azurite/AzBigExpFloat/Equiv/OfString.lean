/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.OfString
public import Azurite.AzBigExpFloat.Equiv.ToString
public import Azurite.AzBigExpFloat.Equiv.OfSci
public import Azurite.AzRat.Equiv.FromSci
public import Azurite.AzBigExpFloat.Equiv.Pow
public import Azurite.AzBigExpFloat.Equiv.InfiniteToNaN
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
# Correctness of decimal input

* `toVal_ofDecimalStringRound`: the float read from a parsable decimal is the rounding of the
  decimal's exact value, with the comparison tag.
* `ofDecimalStringRound_eq`: a decimal `± n · 10^e` (as `parseSciBig` reads it, with an exponent
  of any size) is read as its correct rounding, with the comparison tag.
  `toVal_ofDecimalStringRound` states it for the value `AzRat.fromSci` gives, within the bounds of
  that parser (`parseSciBig_of_fromSci`: the two parsers agree there).
* `ofDecimalString_toDecimalString`: reading `toDecimalString x` back at the precision of `x`
  gives `x` (under the run-time-checked round-trip predicate), for an exponent of any size.
  The writer's `.0` convention (`ensurePoint`) is undone by the parser itself: the branch
  analysis of `AzRat.fromSci_toString` is redone for the three shapes without a point, where
  `.0` is appended or inserted before the exponent.  It is done once, for any reader of the
  shapes (`ReadsShapes`, `reads_ensurePoint_toString`), and applied to `parseSciBig` without
  bounds (`parseSciBig_ensurePoint_toString`) and to `fromSci` within its bounds
  (`fromSci_ensurePoint_toString`).
-/

namespace Azurite

open AzRat
open AzNat (charToDigit digitToChar)

namespace AzBigExpFloat

/-! ### `ensurePoint` -/

theorem ensurePoint_of_mem (cs : List Char) (h : '.' ∈ cs) : ensurePoint cs = cs := by
  unfold ensurePoint
  rw [ite_eq_left (by simpa using h)]

theorem ensurePoint_no_e (cs : List Char) (h1 : '.' ∉ cs) (h2 : ∀ c ∈ cs, (c == 'e') = false) :
    ensurePoint cs = cs ++ ['.', '0'] := by
  unfold ensurePoint
  rw [ite_eq_right (by simpa using h1), splitFirst_eq_none _ _ h2]

theorem ensurePoint_e (L M : List Char) (h1 : '.' ∉ L ++ 'e' :: M)
    (hL : ∀ c ∈ L, (c == 'e') = false) :
    ensurePoint (L ++ 'e' :: M) = L ++ '.' :: '0' :: 'e' :: M := by
  unfold ensurePoint
  rw [ite_eq_right (by simpa using h1), splitFirst_append _ L 'e' M hL rfl]

/-- Appending a zero digit and lowering the exponent by one keeps the value. -/
theorem sciVal_append_zero (b : UInt64) (hb : 0 < b.toNat) (neg : Bool) (cs : List Char)
    (E : ℤ) : sciVal b neg (cs ++ ['0']) (E - 1) = sciVal b neg cs E := by
  have hbq : (b.toNat : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  unfold sciVal
  rw [List.map_append, List.map_singleton, digitVal_zero, List.reverse_append,
    List.reverse_singleton, List.singleton_append, Nat.ofDigits_cons, zpow_sub_one₀ hbq]
  push_cast
  field_simp
  ring

/-- A decimal digit character (base at most 14) is neither `'e'` nor `'.'`. -/
theorem digit_char_facts (b : UInt64) (hb' : b.toNat ≤ 14) (c : Char)
    (hc : ∃ d, charToDigit c = some d ∧ d.toNat < b.toNat) : (c == 'e') = false ∧ c ≠ '.' := by
  obtain ⟨d, hd, hdb⟩ := hc
  have h1 := isExpChar_eq_false_of_charToDigit c d hd (by omega)
  have h2 := beq_point_eq_false_of_charToDigit c d hd
  refine ⟨?_, by simpa using h2⟩
  simp only [isExpChar, Bool.or_eq_false_iff] at h1
  exact h1.1

/-- The exponent suffix with a lowercase `e`: `'e'` then sign and digits, no point. -/
theorem exponentChars_lower (fmt : SciFormat) (hlow : fmt.eLowercase = true) (b : UInt64)
    (e : ℤ) : ∃ tail, SciNumber.exponentChars fmt b e = 'e' :: tail ∧ '.' ∉ tail := by
  unfold SciNumber.exponentChars
  rw [hlow]
  refine ⟨_, rfl, ?_⟩
  intro h
  rw [List.mem_append] at h
  rcases h with h | h
  · split at h <;> simp at h
  · rw [toList_toString_int] at h
    rw [List.mem_append] at h
    rcases h with h | h
    · split at h <;> simp at h
    · have := isDigit_of_mem_toDigits10 h
      simp at this

/-! ### Readers of the rendered shapes -/

/-- `R` reads every shape that `toChars` produces in base `b` (see `AzRat.fromSci_shape`): a sign,
digit characters with at most one point, and an optional exponent suffix, as their value; the
parser's exponent bounds may be assumed when `B` holds. -/
def ReadsShapes (b : UInt64) (R : List Char → ℚ → Prop) (B : Prop) : Prop :=
  ∀ (neg : Bool) (pre post : List Char) (point : Bool), (point = false → post = []) →
    (∀ c ∈ pre, ∃ d, charToDigit c = some d ∧ d.toNat < b.toNat) →
    (∀ c ∈ post, ∃ d, charToDigit c = some d ∧ d.toNat < b.toNat) → pre ≠ [] →
    ∀ (fmt : SciFormat) (e : ℤ) (suffix : List Char),
      ((suffix = [] ∧ e = 0) ∨ suffix = SciNumber.exponentChars fmt b e) →
      (B → e.natAbs < 2 ^ 63 ∧ (e - post.length).natAbs < 2 ^ 63) →
      R (signChars neg ++ pre ++ (if point then ['.'] else []) ++ post ++ suffix)
        ((if neg then -1 else 1)
          * ((Nat.ofDigits b.toNat ((pre ++ post).map digitVal).reverse : ℕ) : ℚ)
          * (b.toNat : ℚ) ^ (e - post.length))

/-- Zero: `"0"`, optionally with a point and trailing zeros. -/
theorem reads_zero_shape {b : UInt64} {R : List Char → ℚ → Prop} {B : Prop}
    (hR : ReadsShapes b R B) (hb : 2 ≤ b.toNat) (neg : Bool) (scale : ℤ)
    (hs : B → scale.natAbs < 2 ^ 63) (itz : Bool) :
    R (signChars neg ++ '0' ::
      (if itz && 0 < scale then '.' :: List.replicate scale.toNat '0' else [])) 0 := by
  have h0 := charToDigit_zero_below b hb
  split
  · have := hR neg ['0'] (List.replicate scale.toNat '0') true (by simp)
      (fun c hc => by rw [List.mem_singleton] at hc; subst hc; exact h0)
      (fun c hc => by rw [List.mem_replicate] at hc; rw [hc.2]; exact h0)
      (by simp) {} 0 [] (Or.inl ⟨rfl, rfl⟩)
      (fun h => by have := hs h; rw [List.length_replicate]; omega)
    simp only [↓reduceIte, List.append_nil, List.append_assoc, List.cons_append, List.nil_append,
      List.map_cons, List.map_replicate, digitVal_zero] at this
    convert this using 2
    symm
    rw [← List.replicate_succ, List.reverse_replicate, Nat.ofDigits_replicate_zero]
    simp
  · have := hR neg ['0'] [] false (fun _ => rfl)
      (fun c hc => by rw [List.mem_singleton] at hc; subst hc; exact h0)
      (fun c hc => by simp at hc) (by simp) {} 0 [] (Or.inl ⟨rfl, rfl⟩) (fun _ => by simp)
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.map_cons, List.map_nil,
      digitVal_zero] at this
    convert this using 2
    symm
    simp [Nat.ofDigits_singleton]

/-- Exponent form with several digits: `d.ddd` then the exponent suffix. -/
theorem reads_exp_point_shape {b : UInt64} {R : List Char → ℚ → Prop} {B : Prop}
    (hR : ReadsShapes b R B) (neg : Bool) (d : Char) (rest : List Char)
    (hcs : ∀ c ∈ d :: rest, ∃ k, charToDigit c = some k ∧ k.toNat < b.toNat)
    (fmt : SciFormat) (e : ℤ)
    (hfit : B → e.natAbs < 2 ^ 63 ∧ (e - rest.length).natAbs < 2 ^ 63) :
    R (signChars neg ++ d :: '.' :: rest ++ SciNumber.exponentChars fmt b e)
      (sciVal b neg (d :: rest) (e - rest.length)) := by
  have := hR neg [d] rest true (by simp)
    (fun c hc => by rw [List.mem_singleton] at hc; rw [hc]; exact hcs d List.mem_cons_self)
    (fun c hc => hcs c (List.mem_cons_of_mem _ hc)) (by simp) fmt e
    (SciNumber.exponentChars fmt b e) (Or.inr rfl) hfit
  simp only [↓reduceIte, List.cons_append, List.nil_append] at this
  simpa [sciVal] using this

/-- Plain form below one: `0.000ddd`. -/
theorem reads_small_shape {b : UInt64} {R : List Char → ℚ → Prop} {B : Prop}
    (hR : ReadsShapes b R B) (hb : 2 ≤ b.toNat) (neg : Bool) (z : ℕ) (cs' : List Char)
    (hcs : ∀ c ∈ cs', ∃ d, charToDigit c = some d ∧ d.toNat < b.toNat)
    (hfit : B → ((z + cs'.length : ℕ) : ℤ).natAbs < 2 ^ 63) :
    R (signChars neg ++ '0' :: '.' :: (List.replicate z '0' ++ cs'))
      (sciVal b neg cs' (-((z + cs'.length : ℕ) : ℤ))) := by
  have h0 := charToDigit_zero_below b hb
  have := hR neg ['0'] (List.replicate z '0' ++ cs') true (by simp)
    (fun c hc => by rw [List.mem_singleton] at hc; subst hc; exact h0)
    (fun c hc => by
      rcases List.mem_append.mp hc with hc | hc
      · rw [List.mem_replicate] at hc; rw [hc.2]; exact h0
      · exact hcs c hc)
    (by simp) {} 0 [] (Or.inl ⟨rfl, rfl⟩)
    (fun h => ⟨by simp, by
      have := hfit h; simp only [List.length_append, List.length_replicate]; omega⟩)
  simp only [↓reduceIte, List.append_nil, List.append_assoc, List.cons_append, List.nil_append,
    List.length_append, List.length_replicate, zero_sub, List.map_cons, List.map_append,
    List.map_replicate, digitVal_zero] at this
  convert this using 2
  symm
  simp only [sciVal]
  rw [show (0 :: (List.replicate z 0 ++ cs'.map digitVal)).reverse
      = (cs'.map digitVal).reverse ++ List.replicate (z + 1) 0 by
      simp [List.replicate_succ']]
  rw [Nat.ofDigits_append_replicate_zero]

/-- Plain form with digits on both sides of the point. -/
theorem reads_split_shape {b : UInt64} {R : List Char → ℚ → Prop} {B : Prop}
    (hR : ReadsShapes b R B) (neg : Bool) (cs' : List Char) (before : ℕ) (hbefore : 0 < before)
    (hlt : before < cs'.length)
    (hcs : ∀ c ∈ cs', ∃ d, charToDigit c = some d ∧ d.toNat < b.toNat)
    (hfit : B → ((cs'.length - before : ℕ) : ℤ).natAbs < 2 ^ 63) :
    R (signChars neg ++ (cs'.take before ++ '.' :: cs'.drop before))
      (sciVal b neg cs' (-((cs'.length - before : ℕ) : ℤ))) := by
  have := hR neg (cs'.take before) (cs'.drop before) true (by simp)
    (fun c hc => hcs c (List.mem_of_mem_take hc)) (fun c hc => hcs c (List.mem_of_mem_drop hc))
    (by rw [Ne, List.take_eq_nil_iff]; push Not; exact ⟨by omega, by rintro rfl; simp at hlt⟩)
    {} 0 [] (Or.inl ⟨rfl, rfl⟩)
    (fun h => ⟨by simp, by rw [List.length_drop]; simpa using hfit h⟩)
  simp only [↓reduceIte, List.append_nil, List.append_assoc, List.singleton_append,
    List.take_append_drop, List.length_drop, zero_sub] at this
  exact this

/-- A reader `R` of every `.0`-decorated rendering of a well-formed `SciNumber` in a base at
most 14 with a lowercase `e` recovers its value, given the shapes (`ReadsShapes`); the exponent
bounds are available when `B` holds. -/
theorem reads_ensurePoint_toString (R : List Char → ℚ → Prop) (B : Prop) (x : SciNumber)
    (hR : ReadsShapes x.base R B) (fmt : SciFormat) (hb : 2 ≤ x.base.toNat)
    (hb' : x.base.toNat ≤ 14) (hlow : fmt.eLowercase = true)
    (hd : ∀ d ∈ x.digits, d.toNat < x.base.toNat)
    (hlead : ∀ h : 0 < x.digits.size, x.digits[0]'h ≠ 0)
    (hB : B → x.scale.natAbs < 2 ^ 62 ∧ x.exponent.natAbs < 2 ^ 62) :
    R (ensurePoint (x.toString fmt).toList) x.value := by
  obtain ⟨neg, b, digits, scale⟩ := x
  simp only [SciNumber.exponent] at hR hb hb' hd hlead hB ⊢
  have hb0 : 0 < b.toNat := by omega
  set u := !fmt.lowercase with hu
  have hcs_map : (digits.map fun d => digitToChar d u).toList
      = digits.toList.map fun d => digitToChar d u := Array.toList_map
  set cs := digits.toList.map fun d => digitToChar d u with hcs
  have hcs_dig : ∀ c ∈ cs, ∃ d, charToDigit c = some d ∧ d.toNat < b.toNat := by
    intro c hc
    rw [hcs, List.mem_map] at hc
    obtain ⟨d, hd', rfl⟩ := hc
    have hdb := hd d (Array.mem_toList_iff.mp hd')
    exact ⟨d, charToDigit_digitToChar' d (by omega) u, hdb⟩
  have hcs_val : cs.map digitVal = digits.toList.map UInt64.toNat := by
    rw [hcs, List.map_map]
    refine List.map_congr_left fun d hd' => ?_
    exact digitVal_digitToChar d (by have := hd d (Array.mem_toList_iff.mp hd'); omega) u
  have hcs_len : cs.length = digits.size := by rw [hcs, List.length_map, Array.length_toList]
  have hval : SciNumber.value ⟨neg, b, digits, scale⟩ = sciVal b neg cs (-scale) := by
    simp only [SciNumber.value, sciVal, mantissa_eq_ofDigits, hcs_val]
  have key : ∀ (cs' : List Char) (k : ℕ) (E : ℤ), cs = cs' ++ List.replicate k '0' →
      E = k - scale → sciVal b neg cs' E = SciNumber.value ⟨neg, b, digits, scale⟩ := by
    intro cs' k E hcs' hE
    rw [hval, hcs', sciVal, sciVal, List.map_append, List.map_replicate, digitVal_zero,
      sciValue_eq b.toNat hb0 neg _ k scale E hE]
  -- sign characters are neither `'e'` nor `'.'`
  have hsign_e : ∀ c ∈ signChars neg, (c == 'e') = false := by
    intro c hc; unfold signChars at hc; split at hc <;> simp at hc; subst hc; decide
  have hsign_p : '.' ∉ signChars neg := by
    intro hc; unfold signChars at hc; split at hc <;> simp at hc
  have hdig_e : ∀ (L : List Char), (∀ c ∈ L, ∃ d, charToDigit c = some d ∧ d.toNat < b.toNat) →
      ∀ c ∈ L, (c == 'e') = false := fun L hL c hc => (digit_char_facts b hb' c (hL c hc)).1
  have hdig_p : ∀ (L : List Char), (∀ c ∈ L, ∃ d, charToDigit c = some d ∧ d.toNat < b.toNat) →
      '.' ∉ L := fun L hL hc => (digit_char_facts b hb' '.' (hL '.' hc)).2 rfl
  have hno_e_sign_digits : ∀ (L : List Char),
      (∀ c ∈ L, ∃ d, charToDigit c = some d ∧ d.toNat < b.toNat) →
      ∀ c ∈ signChars neg ++ L, (c == 'e') = false := by
    intro L hL c hc
    rw [List.mem_append] at hc
    rcases hc with hc | hc
    · exact hsign_e c hc
    · exact hdig_e L hL c hc
  have hno_p_sign_digits : ∀ (L : List Char),
      (∀ c ∈ L, ∃ d, charToDigit c = some d ∧ d.toNat < b.toNat) →
      '.' ∉ signChars neg ++ L := by
    intro L hL hc
    rw [List.mem_append] at hc
    rcases hc with hc | hc
    · exact hsign_p hc
    · exact hdig_p L hL hc
  -- the two no-point shapes: `sign digits` and `sign d e…`
  have plain_case : ∀ (cs' : List Char), cs' ≠ [] →
      (∀ c ∈ cs', ∃ d, charToDigit c = some d ∧ d.toNat < b.toNat) →
      R (ensurePoint (signChars neg ++ cs')) (sciVal b neg cs' 0) := by
    intro cs' hne hdig
    rw [ensurePoint_no_e _ (hno_p_sign_digits cs' hdig) (hno_e_sign_digits cs' hdig)]
    have hdig0 : ∀ c ∈ cs' ++ ['0'], ∃ d, charToDigit c = some d ∧ d.toNat < b.toNat := by
      intro c hc
      rw [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact hdig c hc
      · exact charToDigit_zero_below b hb
    have hpos : 0 < cs'.length := List.length_pos_of_ne_nil hne
    have B := reads_split_shape hR neg (cs' ++ ['0']) cs'.length hpos
      (by simp) hdig0 (fun _ => by simp)
    rw [List.take_left, List.drop_left] at B
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel_left,
      Nat.cast_one] at B
    rw [show (-1 : ℤ) = 0 - 1 by ring, sciVal_append_zero b hb0] at B
    rw [List.append_assoc]
    exact B
  simp only [SciNumber.toString, SciNumber.toChars, SciNumber.exponent, String.toList_ofList]
  rw [hcs_map]
  by_cases h0 : digits.isEmpty
  · rw [ite_eq_left h0]
    have hdig0 : digits = #[] := Array.isEmpty_iff.mp h0
    have hcs0 : cs = [] := by rw [hcs, hdig0]; rfl
    have hv0 : SciNumber.value ⟨neg, b, digits, scale⟩ = 0 := by
      rw [hval, hcs0]; simp [sciVal]
    rw [hv0]
    by_cases hitz : (fmt.includeTrailingZeros && decide (0 < scale)) = true
    · -- `0.000…` has a point
      rw [ite_eq_left hitz, ensurePoint_of_mem _ (by simp)]
      have B := reads_zero_shape hR hb neg scale
        (fun h => by have := hB h; omega) fmt.includeTrailingZeros
      simp only [signChars] at B
      rw [ite_eq_left hitz] at B
      exact B
    · -- `0` alone: `0.0`
      rw [ite_eq_right hitz]
      have B := plain_case ['0'] (by simp) (fun c hc => by
        rw [List.mem_singleton] at hc; subst hc; exact charToDigit_zero_below b hb)
      simp only [signChars] at B
      rwa [show sciVal b neg ['0'] 0 = 0 by cases neg <;> simp [sciVal, digitVal_zero]] at B
  · have hsz : 0 < digits.size := by
      rcases Nat.eq_zero_or_pos digits.size with h | h
      · exact absurd (Array.isEmpty_iff.mpr (Array.eq_empty_of_size_eq_zero h)) h0
      · exact h
    rw [ite_eq_right h0]
    have hhead : ∃ c, cs.head? = some c ∧ c ≠ '0' := by
      obtain ⟨d0, ds, hds⟩ := List.exists_cons_of_ne_nil (show digits.toList ≠ [] by
        intro h
        have := congrArg List.length h
        simp only [Array.length_toList, List.length_nil] at this
        omega)
      refine ⟨digitToChar d0 u, by rw [hcs, hds]; rfl, ?_⟩
      have hd0 : digits[0]'hsz = d0 := by
        rw [← Array.getElem_toList (by simpa using hsz)]
        simp [hds]
      refine digitToChar_ne_zero d0
        (by have := hd d0 (Array.mem_toList_iff.mp (hds ▸ List.mem_cons_self)); omega) ?_ u
      rw [← hd0]
      exact hlead hsz
    obtain ⟨c0, hc0, hc0ne⟩ := hhead
    have hcs_ne : cs ≠ [] := by
      intro h
      rw [h] at hc0
      simp at hc0
    have htrim : ∀ (cs' : List Char) (k : ℕ), cs = cs' ++ List.replicate k '0' →
        cs' ≠ [] ∧ (∀ c ∈ cs', ∃ d, charToDigit c = some d ∧ d.toNat < b.toNat) ∧
          cs.length = cs'.length + k := by
      intro cs' k hk
      refine ⟨ne_nil_of_eq_append_replicate cs cs' k c0 hk hc0 hc0ne,
        fun c hc => hcs_dig c (hk ▸ List.mem_append_left _ hc), ?_⟩
      rw [hk, List.length_append, List.length_replicate]
    split
    · -- exponent form
      rename_i hcond
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
      generalize hcs' : (if fmt.includeTrailingZeros then cs else SciNumber.dropTrailingZeros cs)
        = cs'
      obtain ⟨k, hk⟩ : ∃ k, cs = cs' ++ List.replicate k '0' := by
        rw [← hcs']
        split
        · exact ⟨0, by simp⟩
        · exact dropTrailingZeros_spec cs
      obtain ⟨hne', hdig', hlen'⟩ := htrim cs' k hk
      obtain ⟨d, rest, rfl⟩ := List.exists_cons_of_ne_nil hne'
      simp only [List.length_cons] at hlen'
      obtain ⟨tail, htail, htail_p⟩ := exponentChars_lower fmt hlow b (↑digits.size - 1 - scale)
      cases rest with
      | nil =>
        simp only [List.length_nil] at hlen'
        -- `sign d e…` becomes `sign d.0e…`
        have hd_dig : ∃ k, charToDigit d = some k ∧ k.toNat < b.toNat := hdig' d List.mem_cons_self
        rw [htail]
        show R (ensurePoint ((signChars neg ++ [d]) ++ 'e' :: tail)) _
        rw [ensurePoint_e _ _ (by
            intro h
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with (h | h) | h | h
            · exact hsign_p h
            · exact (digit_char_facts b hb' d hd_dig).2 h.symm
            · exact absurd h (by decide)
            · exact htail_p h)
          (hno_e_sign_digits [d] (fun c hc => by
            rw [List.mem_singleton] at hc; subst hc; exact hd_dig))]
        have hdig0 : ∀ c ∈ d :: ['0'], ∃ k, charToDigit c = some k ∧ k.toNat < b.toNat := by
          intro c hc
          rw [List.mem_cons, List.mem_singleton] at hc
          rcases hc with rfl | rfl
          · exact hd_dig
          · exact charToDigit_zero_below b hb
        have B := reads_exp_point_shape hR neg d ['0'] hdig0 fmt (↑digits.size - 1 - scale)
          (fun h => by have := hB h; simp only [List.length_singleton]; omega)
        rw [htail] at B
        simp only [List.append_assoc, List.cons_append, List.nil_append] at B ⊢
        rw [List.length_singleton, Nat.cast_one, show [d, '0'] = [d] ++ ['0'] from rfl,
          sciVal_append_zero b hb0, key [d] k (↑digits.size - 1 - scale) hk (by omega)] at B
        exact B
      | cons c rest =>
        simp only [List.length_cons] at hlen'
        rw [ensurePoint_of_mem _ (by simp)]
        have B := reads_exp_point_shape hR neg d (c :: rest) hdig' fmt
          (↑digits.size - 1 - scale)
          (fun h => by have := hB h; simp only [List.length_cons]; omega)
        simp only [signChars] at B
        rw [key (d :: c :: rest) k (↑digits.size - 1 - scale - ↑(c :: rest).length) hk
          (by simp only [List.length_cons]; omega)] at B
        exact B
    · rename_i hcond
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hcond
      split
      · -- integer: `sign digits` becomes `sign digits.0`
        rename_i hscale
        have B := plain_case cs hcs_ne hcs_dig
        simp only [signChars] at B
        rw [key cs 0 0 (by simp) (by omega)] at B
        exact B
      · rename_i hscale
        generalize hcs' : (if fmt.includeTrailingZeros then cs
          else SciNumber.dropTrailingZerosWithin scale.toNat cs) = cs'
        obtain ⟨k, hk, hkle⟩ :
            ∃ k, cs = cs' ++ List.replicate k '0' ∧ k ≤ scale.toNat := by
          rw [← hcs']
          split
          · exact ⟨0, by simp, by omega⟩
          · obtain ⟨k, hk, hle⟩ := dropTrailingZerosWithin_spec scale.toNat cs
            refine ⟨k, hk, ?_⟩
            have := congrArg List.length hk
            rw [List.length_append, List.length_replicate] at this
            omega
        obtain ⟨hne', hdig', hlen'⟩ := htrim cs' k hk
        have hpos : 0 < cs'.length := List.length_pos_of_ne_nil hne'
        split
        · -- below one: has a point
          rw [ensurePoint_of_mem _ (by simp)]
          have B := reads_small_shape hR hb neg (-(↑digits.size - 1 - scale) - 1).toNat cs'
            hdig' (fun h => by have := hB h; omega)
          simp only [signChars] at B
          rw [key cs' k
            (-(((-(↑digits.size - 1 - scale) - 1).toNat + cs'.length : ℕ) : ℤ)) hk (by omega)] at B
          exact B
        · by_cases hlt : (↑digits.size - 1 - scale).toNat + 1 < cs'.length
          · -- point inside the digits
            rw [ite_eq_left hlt, ensurePoint_of_mem _ (by simp)]
            have B := reads_split_shape hR neg cs' ((↑digits.size - 1 - scale).toNat + 1)
              (by omega) hlt hdig' (fun h => by have := hB h; omega)
            simp only [signChars] at B
            rw [key cs' k
              (-((cs'.length - ((↑digits.size - 1 - scale).toNat + 1) : ℕ) : ℤ)) hk
              (by omega)] at B
            exact B
          · -- no point: `sign digits` becomes `sign digits.0`
            rw [ite_eq_right hlt]
            have B := plain_case cs' hne' hdig'
            simp only [signChars] at B
            rw [key cs' k 0 hk (by omega)] at B
            exact B

/-- `fromSci` reads the shapes in a base from `2` to `14`, within the exponent bounds. -/
theorem readsShapes_fromSci (b : UInt64) (hb : 2 ≤ b.toNat) (hb' : b.toNat ≤ 14) (B : Prop) :
    ReadsShapes b (fun cs v => B → fromSci (String.ofList cs) b = some (ofRat v)) B := by
  intro neg pre post point hpoint hpre hpost hne fmt e suffix hsuffix hfit hB
  obtain ⟨he, hf⟩ := hfit hB
  exact fromSci_shape b hb (by omega) neg pre post point hpoint hpre hpost hne fmt e suffix
    (hsuffix.imp id fun h => ⟨h, he, fun h15 => absurd h15 (by omega)⟩) hf

/-- Parsing the `.0`-decorated rendering of a well-formed `SciNumber` in a base at most 14 with a
lowercase `e` recovers its value (the counterpart of `AzRat.fromSci_toString`). -/
theorem fromSci_ensurePoint_toString (x : SciNumber) (fmt : SciFormat) (hb : 2 ≤ x.base.toNat)
    (hb' : x.base.toNat ≤ 14) (hlow : fmt.eLowercase = true)
    (hd : ∀ d ∈ x.digits, d.toNat < x.base.toNat)
    (hlead : ∀ h : 0 < x.digits.size, x.digits[0]'h ≠ 0)
    (hs : x.scale.natAbs < 2 ^ 62) (he : x.exponent.natAbs < 2 ^ 62) :
    fromSci (String.ofList (ensurePoint (x.toString fmt).toList)) x.base
      = some (ofRat x.value) :=
  reads_ensurePoint_toString _ True x (readsShapes_fromSci x.base hb hb' True) fmt hb hb' hlow hd
    hlead (fun _ => ⟨hs, he⟩) trivial

/-! ### Exponents of any size -/

theorem parseExponentBig_toDigits (n : ℕ) :
    parseExponentBig (Nat.toDigits 10 n) = some (n : ℤ) := by
  obtain ⟨c, rest, h⟩ := List.exists_cons_of_ne_nil (Nat.toDigits_ne_nil (n := n) (b := 10))
  have hc : c.isDigit = true := isDigit_of_mem_toDigits10 (h ▸ List.mem_cons_self)
  have hs := isSignChar_eq_false_of_isDigit c hc
  simp only [isSignChar, Bool.or_eq_false_iff] at hs
  have hp := parseDecimalDigits_toDigits n
  rw [h] at hp ⊢
  simp only [parseExponentBig, hs.1, hs.2, Bool.false_eq_true, ↓reduceIte, hp, Option.map_some,
    Int.ofNat_eq_natCast]

/-- The exponent suffix: an exponent indicator, then a tail that `parseExponentBig` reads back
as `e`, with no exponent indicator. -/
theorem exponentChars_spec_big (fmt : SciFormat) (b : UInt64) (e : ℤ) :
    ∃ eCh tl, SciNumber.exponentChars fmt b e = eCh :: tl ∧ isExpChar eCh = true ∧
      (∀ c ∈ tl, isExpChar c = false) ∧ parseExponentBig tl = some e := by
  unfold SciNumber.exponentChars
  refine ⟨_, _, rfl, isExpChar_ite _, ?_, ?_⟩
  · intro c hc
    rw [toList_toString_int] at hc
    simp only [List.mem_append, List.mem_ite_nil_right] at hc
    rcases hc with ⟨-, hc⟩ | ⟨-, hc⟩ | hc
    · rw [List.mem_singleton] at hc; subst hc; decide
    · rw [List.mem_singleton] at hc; subst hc; decide
    · exact isExpChar_eq_false_of_isDigit c (isDigit_of_mem_toDigits10 hc)
  · rw [toList_toString_int]
    by_cases he0 : e < 0
    · rw [ite_eq_left he0, show (0 < e && (fmt.forceExponentPlusSign || 15 ≤ b)) = false by
        simp; omega]
      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.singleton_append,
        parseExponentBig, show ('-' == '+') = false from by decide, BEq.rfl,
        parseDecimalDigits_toDigits, Option.map_some]
      rw [Int.natCast_natAbs, abs_of_neg he0, neg_neg]
    · rw [ite_eq_right he0, List.nil_append]
      split
      · simp only [List.singleton_append, parseExponentBig, BEq.rfl, ↓reduceIte,
          parseDecimalDigits_toDigits, Option.map_some, Int.ofNat_eq_natCast]
        rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]
      · rw [List.nil_append, parseExponentBig_toDigits, Int.natCast_natAbs,
          abs_of_nonneg (by omega)]

/-- `parseSciBig` on a string of the shape `toChars` produces in base `10` (see `fromSci_shape`),
with no bound on the exponent. -/
theorem parseSciBig_shape (neg : Bool) (pre post : List Char) (point : Bool)
    (hpoint : point = false → post = [])
    (hpre : ∀ c ∈ pre, ∃ d, charToDigit c = some d ∧ d.toNat < (10 : UInt64).toNat)
    (hpost : ∀ c ∈ post, ∃ d, charToDigit c = some d ∧ d.toNat < (10 : UInt64).toNat)
    (hne : pre ≠ []) (fmt : SciFormat) (e : ℤ) (suffix : List Char)
    (hsuffix : (suffix = [] ∧ e = 0) ∨ suffix = SciNumber.exponentChars fmt 10 e) :
    ∃ n : AzNat, parseSciBig
        (String.ofList (signChars neg ++ pre ++ (if point then ['.'] else []) ++ post ++ suffix))
      = some (!neg, n, e - post.length) ∧
      n.toNat = Nat.ofDigits 10 ((pre ++ post).map digitVal).reverse := by
  have hb : 2 ≤ (10 : UInt64).toNat := by decide
  set body := pre ++ (if point then ['.'] else []) ++ post with hbody
  have hmem_body : ∀ c ∈ body,
      c = '.' ∨ ∃ d, charToDigit c = some d ∧ d.toNat < (10 : UInt64).toNat := by
    intro c hc
    simp only [hbody, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact Or.inr (hpre c hc)
    · cases point
      · simp at hc
      · exact Or.inl (by simpa using hc)
    · exact Or.inr (hpost c hc)
  have hnoexp : ∀ c ∈ signChars neg ++ body, isExpChar c = false := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · cases neg <;> simp [signChars] at hc; subst hc; decide
    · rcases hmem_body c hc with rfl | ⟨d, hd, hlt⟩
      · decide
      · exact isExpChar_eq_false_of_charToDigit c d hd (by simpa using hlt.trans (by decide))
  have hmant : signChars neg ++ body ≠ [] := by simp [hbody, hne]
  obtain ⟨c0, m, hm⟩ := List.exists_cons_of_ne_nil hmant
  have hsign : ∀ c ∈ signChars neg, (c == '.') = false := by
    cases neg <;> simp [signChars]
  have hdig_pre' : ∀ c ∈ signChars neg ++ pre, (c == '.') = false := fun c hc => by
    rcases List.mem_append.mp hc with h | h
    · exact hsign c h
    · obtain ⟨d, hd, -⟩ := hpre c h
      exact beq_point_eq_false_of_charToDigit c d hd
  have hany : post.head?.any isSignChar = false := by
    cases post with
    | nil => rfl
    | cons c rest =>
      obtain ⟨d, hd, -⟩ := hpost c List.mem_cons_self
      exact isSignChar_eq_false_of_charToDigit c d hd
  have hsplitP : splitFirst (· == '.') (signChars neg ++ body)
      = if point then some (signChars neg ++ pre, post) else none := by
    cases point
    · have hpost_nil := hpoint rfl
      subst hpost_nil
      simp only [hbody, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      exact splitFirst_eq_none _ _ hdig_pre'
    · rw [show signChars neg ++ body = (signChars neg ++ pre) ++ '.' :: post by simp [hbody],
        splitFirst_append _ _ _ _ hdig_pre' (by decide)]
      rfl
  obtain ⟨n, hparse, hval⟩ := parseSignedDigits_eq 10 hb neg (pre ++ post) (by simp [hne])
    (fun c hc => by
      rcases List.mem_append.mp hc with h | h
      · exact hpre c h
      · exact hpost c h)
  refine ⟨n, ?_, hval⟩
  have hpp : signChars neg ++ (pre ++ post) = (signChars neg ++ pre) ++ post := by simp
  unfold parseSciBig
  rw [String.toList_ofList, show signChars neg ++ pre ++ (if point then ['.'] else []) ++ post
      ++ suffix = signChars neg ++ body ++ suffix by simp [hbody]]
  dsimp only
  rcases hsuffix with ⟨rfl, rfl⟩ | rfl
  · rw [List.append_nil, splitLast_eq_none _ _ hnoexp]
    dsimp only [Bind.bind, Option.bind]
    cases point
    · have hpost_nil := hpoint rfl
      subst hpost_nil
      have hbp : body = pre := by simp [hbody]
      simp only [Bool.false_eq_true, ↓reduceIte] at hsplitP
      rw [hsplitP, hbp]
      simp only [List.append_nil] at hparse
      simp [hparse]
    · simp only [↓reduceIte] at hsplitP
      rw [hsplitP]
      simp only [hany, Bool.false_eq_true, ↓reduceIte, ← hpp, hparse]
      simp
  · obtain ⟨eCh, tl, heq, hE, htl, hparse'⟩ := exponentChars_spec_big fmt 10 e
    rw [heq, splitLast_append _ _ _ _ hE htl, hm]
    simp only [hparse', Option.map_some]
    rw [← hm]
    dsimp only [Bind.bind, Option.bind]
    cases point
    · have hpost_nil := hpoint rfl
      subst hpost_nil
      have hbp : body = pre := by simp [hbody]
      simp only [Bool.false_eq_true, ↓reduceIte] at hsplitP
      rw [hsplitP, hbp]
      simp only [List.append_nil] at hparse
      simp [hparse]
    · simp only [↓reduceIte] at hsplitP
      rw [hsplitP]
      simp only [hany, Bool.false_eq_true, ↓reduceIte, ← hpp, hparse]
      simp

theorem parseExponent_eq_filter (cs : List Char) :
    parseExponent cs = (parseExponentBig cs).filter fitsInt64 := by
  unfold parseExponent parseExponentBig
  rfl

/-- Where `fromSci` succeeds in base `10`, `parseSciBig` reads the same sign, digits and
exponent: `fromSci` only adds the exponent bounds. -/
theorem parseSciBig_of_fromSci (s : String) (q : AzRat) (h : fromSci s = some q) :
    ∃ nb n e, parseSciBig s = some (nb, n, e) ∧ q = ofSciParts 10 nb n e := by
  unfold fromSci splitExponent splitPoint at h
  unfold parseSciBig
  simp only [show ((10 : UInt64) < 2 || 36 < (10 : UInt64)) = false by decide,
    show (10 : UInt64) < 15 by decide, Bool.false_eq_true, ↓reduceIte,
    parseExponent_eq_filter] at h
  dsimp only [Bind.bind, Option.bind] at h ⊢
  rcases hL : splitLast isExpChar s.toList with _ | ⟨mant, c, ex⟩
  · simp only [hL] at h ⊢
    rcases hF : splitFirst (· == '.') s.toList with _ | ⟨ip, fr⟩
    · simp only [hF] at h ⊢
      rcases hp : parseSignedDigits 10 s.toList with _ | ⟨a, b⟩
      · simp [hp] at h
      · simp only [hp, Pure.pure, Option.some.injEq] at h
        exact ⟨a, b, 0, by simp, h.symm⟩
    · simp only [hF] at h ⊢
      split_ifs at h with h1 h2
      · rcases hp : parseSignedDigits 10 (ip ++ fr) with _ | ⟨a, b⟩
        · simp [hp] at h
        · exact ⟨a, b, 0 - fr.length, by simp [h1], by simpa [hp, Pure.pure] using h.symm⟩
  · rcases mant with _ | ⟨m0, ms⟩
    · simp [hL] at h
    simp only [hL] at h ⊢
    rcases hE : parseExponentBig ex with _ | E
    · simp [hE] at h
    simp only [hE, Option.map_some] at h ⊢
    by_cases hfit : fitsInt64 E = true
    · rw [Option.filter_some_pos hfit, Option.map_some] at h
      dsimp only at h ⊢
      rcases hF : splitFirst (· == '.') (m0 :: ms) with _ | ⟨ip, fr⟩
      · simp only [hF] at h ⊢
        rcases hp : parseSignedDigits 10 (m0 :: ms) with _ | ⟨a, b⟩
        · simp [hp] at h
        · exact ⟨a, b, E, by simp, by simpa [hp, Pure.pure] using h.symm⟩
      · simp only [hF] at h ⊢
        split_ifs at h with h1 h2
        · rcases hp : parseSignedDigits 10 (ip ++ fr) with _ | ⟨a, b⟩
          · simp [hp] at h
          · exact ⟨a, b, E - fr.length, by simp [h1], by simpa [hp, Pure.pure] using h.symm⟩
    · rw [Option.filter_some_neg (by simpa using hfit)] at h
      simp at h

/-- `parseSciBig` reads `cs` as `v`. -/
def ReadsBig (cs : List Char) (v : ℚ) : Prop :=
  ∃ nb n e, parseSciBig (String.ofList cs) = some (nb, n, e) ∧
    (if nb then 1 else -1) * (n.toNat : ℚ) * 10 ^ e = v

/-- `parseSciBig` reads the shapes in base `10`, with no exponent bound. -/
theorem readsShapes_parseSciBig : ReadsShapes 10 ReadsBig False := by
  intro neg pre post point hpoint hpre hpost hne fmt e suffix hsuffix _
  obtain ⟨n, h, hn⟩ := parseSciBig_shape neg pre post point hpoint hpre hpost hne fmt e suffix
    hsuffix
  refine ⟨!neg, n, _, h, ?_⟩
  rw [hn, show (10 : UInt64).toNat = 10 from rfl]
  cases neg <;> simp

/-- `parseSciBig` reads the `.0`-decorated decimal rendering of a well-formed `SciNumber` with a
lowercase `e` as its value, for an exponent of any size. -/
theorem parseSciBig_ensurePoint_toString (x : SciNumber) (fmt : SciFormat) (hb10 : x.base = 10)
    (hlow : fmt.eLowercase = true) (hd : ∀ d ∈ x.digits, d.toNat < x.base.toNat)
    (hlead : ∀ h : 0 < x.digits.size, x.digits[0]'h ≠ 0) :
    ReadsBig (ensurePoint (x.toString fmt).toList) x.value :=
  reads_ensurePoint_toString ReadsBig False x (hb10 ▸ readsShapes_parseSciBig) fmt
    (by rw [hb10]; decide) (by rw [hb10]; decide) hlow hd hlead False.elim

/-! ### The reader -/

/-- The rendering always has a point. -/
theorem mem_ensurePoint (cs : List Char) : '.' ∈ ensurePoint cs := by
  unfold ensurePoint
  split
  · rename_i h; simpa using h
  · split
    · simp
    · simp

/-- The three special spellings have no point, so a rendering is never one of them. -/
theorem ensurePoint_ne_special (cs : List Char) :
    String.ofList (ensurePoint cs) ≠ "NaN" ∧ String.ofList (ensurePoint cs) ≠ "Infinity" ∧
      String.ofList (ensurePoint cs) ≠ "-Infinity" := by
  have hmem := mem_ensurePoint cs
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have h' := congrArg String.toList h <;>
    rw [String.toList_ofList] at h' <;> rw [h'] at hmem <;> revert hmem <;> decide

theorem ofDecimalStringRound_of_parseSciBig (s : String)
    (hne : s ≠ "NaN" ∧ s ≠ "Infinity" ∧ s ≠ "-Infinity") (nonneg : Bool) (n : AzNat) (e : Int)
    (hs : parseSciBig s = some (nonneg, n, e)) (p : ℕ) (mode : RoundingMode) :
    ofDecimalStringRound s p mode = some (ofSciRound nonneg n e p mode) := by
  unfold ofDecimalStringRound
  rw [ite_eq_right hne.1, ite_eq_right hne.2.1, ite_eq_right hne.2.2, hs, Option.map_some]

/-- **A decimal `± n · 10^e` is read as its correct rounding**, with the comparison tag, for an
exponent of any size. -/
theorem ofDecimalStringRound_eq (s : String)
    (hne : s ≠ "NaN" ∧ s ≠ "Infinity" ∧ s ≠ "-Infinity") (nonneg : Bool) (n : AzNat) (e : Int)
    (hs : parseSciBig s = some (nonneg, n, e)) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    ofDecimalStringRound s p mode
      = some (roundVal p mode
          (some ((((if nonneg then 1 else -1) * n.toNat * (10 : ℝ) ^ e : ℝ)) : EReal))) := by
  rw [ofDecimalStringRound_of_parseSciBig s hne nonneg n e hs, ofSciRound_eq]

theorem ofDecimalStringRound_of_fromSci (s : String) (q : AzRat) (hq : fromSci s = some q)
    (hne : s ≠ "NaN" ∧ s ≠ "Infinity" ∧ s ≠ "-Infinity") (p : ℕ) (mode : RoundingMode) :
    ofDecimalStringRound s p mode = some (ofAzRatRound q p mode) := by
  obtain ⟨nb, n, e, hs, rfl⟩ := parseSciBig_of_fromSci s q hq
  rw [ofDecimalStringRound_of_parseSciBig s hne nb n e hs, ofSciRound_eq_ofAzRatRound]

/-- The float read from a parsable decimal is the rounding of its exact value, and the tag
compares that rounding with the exact value. -/
theorem toVal_ofDecimalStringRound (s : String) (q : AzRat) (hq : fromSci s = some q)
    (hne : s ≠ "NaN" ∧ s ≠ "Infinity" ∧ s ≠ "-Infinity") (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    ∃ r, ofDecimalStringRound s p mode = some r ∧
      r.1.toVal = some (RoundingTarget.round (floatSet p) mode (toRat q : ℝ)).val ∧
      ∃ v : ℝ, r.1.toVal = some (v : EReal) ∧ r.2 = compare v (toRat q : ℝ) := by
  refine ⟨ofAzRatRound q p mode, ofDecimalStringRound_of_fromSci s q hq hne p mode, ?_,
    snd_ofAzRatRound q p (Nat.pos_of_ne_zero (NeZero.ne p)) mode⟩
  rw [toVal_ofAzRatRound, val_round_floatSet]

@[simp] theorem ofDecimalStringRound_nan (p : ℕ) (mode : RoundingMode) :
    ofDecimalStringRound "NaN" p mode = some (nan, .eq) := by
  unfold ofDecimalStringRound
  rw [ite_eq_left rfl]

@[simp] theorem ofDecimalStringRound_infinity (p : ℕ) (mode : RoundingMode) :
    ofDecimalStringRound "Infinity" p mode = some (infinity true, .eq) := by
  unfold ofDecimalStringRound
  rw [ite_eq_right (by decide), ite_eq_left rfl]

@[simp] theorem ofDecimalStringRound_neg_infinity (p : ℕ) (mode : RoundingMode) :
    ofDecimalStringRound "-Infinity" p mode = some (infinity false, .eq) := by
  unfold ofDecimalStringRound
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

/-- **Reading the shortest decimal rendering back at the precision of the float gives the
float**, under the round-trip predicate the writer checks at run time, for an exponent of any
size. -/
theorem ofDecimalString_toDecimalString (x : AzBigExpFloat) (q : AzRat) (hq : x.toAzRat? = some q)
    (P : ℕ) (hP : x.precision? = some P)
    (hrt : decimalRoundTrips x q P (shortestDecimalPrecision x) = true) :
    ofDecimalString (toDecimalString x) P = some x := by
  obtain ⟨sn, hsn, hstr, hback⟩ := toDecimalString_spec x q hq P hP
  obtain ⟨hbase, hd, hlead⟩ := toSciNumber_wellFormed q _ sn hsn
  have hbase10 : (decimalOptions (shortestDecimalPrecision x)).base = 10 := rfl
  rw [hbase10] at hbase hd
  have hb : 2 ≤ sn.base.toNat := by rw [hbase]; decide
  have hd' : ∀ d ∈ sn.digits, d.toNat < sn.base.toNat := by rw [hbase]; exact hd
  obtain ⟨nb, n, e, hparse, hval⟩ := parseSciBig_ensurePoint_toString sn {} hbase rfl hd' hlead
  have hv : AzRat.toRat sn.toAzRat = (if nb then 1 else -1) * (n.toNat : ℚ) * 10 ^ e := by
    rw [SciNumber.toRat_toAzRat sn hb hd', hval]
  have : NeZero P := ⟨(pos_of_precision?_eq_some x P hP).ne'⟩
  have hr : (((if nb then 1 else -1) * (n.toNat : ℚ) * 10 ^ e : ℚ) : ℝ)
      = (if nb then 1 else -1) * (n.toNat : ℝ) * (10 : ℝ) ^ e := by
    cases nb <;> simp
  unfold ofDecimalString
  rw [hstr, ofDecimalStringRound_eq _ (ensurePoint_ne_special _) nb n e hparse, Option.map_some,
    fst_roundVal, ofVal_some, ← hback hrt, ofAzRat, ofAzRatRound_eq_ofEReal, hv, hr]

end AzBigExpFloat

end Azurite
