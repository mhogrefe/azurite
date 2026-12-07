/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianInt.Parse
public import Azurite.AzInt.Equiv.Parse
public import Azurite.AzNat.Equiv.ToStringBase

@[expose] public section

/-!
# Round trip: `AzGaussianInt → String → AzGaussianInt`

`parse_toString : parse (toString z) = some z`. The characters of `AzInt.toString` are decimal
digits after an optional leading `-` (`toList_toString`), so the printed form ends in `i` exactly
when the imaginary part is nonzero, and its last sign that is not the first character is the one
between the two parts (`splitSign_append`, `splitSign_eq_none`). Each part then round-trips by
`AzInt.parse_toString`.
-/

namespace Azurite.AzGaussianInt

/-- A decimal digit is not a sign and not `i`. -/
theorem digit_ne {c : Char} (h : '0'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat) :
    isSign c = false ∧ c ≠ 'i' := by
  have h1 : c ≠ '+' := by rintro rfl; revert h; decide
  have h2 : c ≠ '-' := by rintro rfl; revert h; decide
  have h3 : c ≠ 'i' := by rintro rfl; revert h; decide
  refine ⟨?_, h3⟩
  unfold isSign
  simp [h1, h2]

/-- The digits of `AzNat.toString` are not signs. -/
theorem digits_noSign (n : AzNat) : ∀ c ∈ (AzNat.toString n).toList, isSign c = false :=
  fun c hc => (digit_ne (AzNat.toString_char_digit n c hc)).1

/-- The characters of `AzInt.toString b`: an optional `-` and the digits of `|b|`. -/
theorem toList_toString (b : AzInt) :
    (AzInt.toString b).toList
      = (if b.sign then [] else ['-']) ++ (AzNat.toString b.abs).toList := by
  unfold AzInt.toString
  by_cases h : b.sign
  · rw [ite_eq_left h, ite_eq_left h, List.nil_append]
  · rw [ite_eq_right h, ite_eq_right h, String.toList_append]
    rfl

/-- No character of `AzInt.toString b` is `i`. -/
theorem toString_ne_i (b : AzInt) : ∀ c ∈ (AzInt.toString b).toList, c ≠ 'i' := by
  intro c hc
  rw [toList_toString] at hc
  rcases List.mem_append.mp hc with h | h
  · split_ifs at h
    · simp at h
    · rw [List.mem_singleton.mp h]; decide
  · exact (digit_ne (AzNat.toString_char_digit _ c h)).2

theorem toString_ne_nil (b : AzInt) : (AzInt.toString b).toList ≠ [] := by
  rw [toList_toString]
  exact fun h => AzNat.toString_ne_empty b.abs (List.append_eq_nil_iff.mp h).2

/-- `splitSign` finds nothing in a sign-free list. -/
theorem splitSign_eq_none_of_noSign :
    ∀ a : List Char, (∀ c ∈ a, isSign c = false) → splitSign a = none
  | [], _ => rfl
  | c :: a, h => by
    rw [splitSign]
    simp only [h c (List.mem_cons_self ..), Bool.false_and, Bool.false_eq_true, ite_false]
    rw [splitSign_eq_none_of_noSign a fun x hx => h x (List.mem_cons_of_mem _ hx),
      Option.map_none]

/-- `splitSign` finds nothing when the only sign is the last character. -/
theorem splitSign_eq_none :
    ∀ (a : List Char) (d : Char), (∀ c ∈ a, isSign c = false) → splitSign (a ++ [d]) = none
  | [], d, _ => by simp [splitSign]
  | c :: a, d, h => by
    rw [List.cons_append, splitSign]
    simp only [h c (List.mem_cons_self ..), Bool.false_and, Bool.false_eq_true, ite_false]
    rw [splitSign_eq_none a d fun x hx => h x (List.mem_cons_of_mem _ hx), Option.map_none]

/-- `splitSign` splits at the first sign followed by a nonempty list. -/
theorem splitSign_append :
    ∀ (a : List Char) (s : Char) (r : List Char), (∀ c ∈ a, isSign c = false) →
      isSign s = true → r ≠ [] → splitSign (a ++ s :: r) = some (a, s, r)
  | [], s, r, _, hs, hr => by
    rw [List.nil_append, splitSign, hs, List.isEmpty_eq_false_iff.mpr hr]
    rfl
  | c :: a, s, r, h, hs, hr => by
    rw [List.cons_append, splitSign]
    simp only [h c (List.mem_cons_self ..), Bool.false_and, Bool.false_eq_true, ite_false]
    rw [splitSign_append a s r (fun x hx => h x (List.mem_cons_of_mem _ hx)) hs hr,
      Option.map_some]

theorem parse_ofList (b : AzInt) :
    AzInt.parse (String.ofList (AzInt.toString b).toList) = some b := by
  rw [String.ofList_toList, AzInt.parse_toString]

theorem one_sign : (1 : AzInt).sign = true := rfl

/-- A purely real Gaussian integer: the printed form does not end in `i`. -/
theorem parseChars_real (b : AzInt) :
    parseChars (AzInt.toString b).toList = some (ofAzInt b) := by
  unfold parseChars
  obtain ⟨c, rb, hrev⟩ : ∃ c rb, (AzInt.toString b).toList.reverse = c :: rb := by
    rcases h : (AzInt.toString b).toList.reverse with _ | ⟨c, rb⟩
    · exact absurd (List.reverse_eq_nil_iff.mp h) (toString_ne_nil b)
    · exact ⟨c, rb, rfl⟩
  have hc : c ≠ 'i' := toString_ne_i b c (by
    rw [← List.mem_reverse, hrev]; exact List.mem_cons_self ..)
  rw [hrev]
  split
  · rename_i heq
    exact absurd (List.cons.inj heq).1 hc
  · rw [parse_ofList, Option.map_some]

/-- **Round trip**: parsing the printed form of a Gaussian integer recovers it. -/
theorem parse_toString (z : AzGaussianInt) : parse (toString z) = some z := by
  unfold parse toString
  rw [String.toList_ofList]
  obtain ⟨x, y⟩ := z
  have hR := toString_ne_nil x
  have hN := AzNat.toString_ne_empty y.abs
  have hD := digits_noSign y.abs
  unfold toChars
  dsimp only
  by_cases hy0 : y = 0
  · rw [ite_eq_left hy0, parseChars_real, hy0]
    rfl
  rw [ite_eq_right hy0]
  by_cases hx0 : x = 0
  · rw [ite_eq_left hx0, hx0]
    unfold imChars
    by_cases h1 : y = 1
    · rw [ite_eq_left h1, h1]; rfl
    rw [ite_eq_right h1]
    by_cases hm : y = -1
    · rw [ite_eq_left hm, hm]; rfl
    rw [ite_eq_right hm]
    unfold parseChars
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    simp only
    have hsplit : splitSign (AzInt.toString y).toList.reverse = none := by
      rw [toList_toString]
      by_cases hs : y.sign
      · rw [ite_eq_left hs, List.nil_append]
        exact splitSign_eq_none_of_noSign _ fun c hc => hD c (List.mem_reverse.mp hc)
      · rw [ite_eq_right hs, List.reverse_append]
        exact splitSign_eq_none _ _ fun c hc => hD c (List.mem_reverse.mp hc)
    rw [hsplit]
    simp only [List.reverse_reverse]
    unfold parseImag
    have hne : (AzInt.toString y).toList ≠ ['-'] := by
      rw [toList_toString]
      intro h
      split_ifs at h
      · rw [List.nil_append] at h
        have := hD '-' (by rw [h]; exact List.mem_singleton_self _)
        revert this; decide
      · exact hN (by simpa using h)
    rw [ite_eq_right (toString_ne_nil y), ite_eq_right hne, parse_ofList, Option.map_some]
  rw [ite_eq_right hx0]
  unfold parseChars imChars
  have hRrev : (AzInt.toString x).toList.reverse ≠ [] := by
    rw [Ne, List.reverse_eq_nil_iff]; exact hR
  by_cases h1 : y = 1
  · rw [h1, one_sign, ite_eq_left rfl, ite_eq_left rfl]
    rw [List.reverse_append, List.reverse_append, List.reverse_singleton, List.reverse_singleton,
      List.singleton_append, List.singleton_append]
    simp only
    rw [show '+' :: (AzInt.toString x).toList.reverse
        = [] ++ '+' :: (AzInt.toString x).toList.reverse from rfl,
      splitSign_append [] '+' _ (by simp) rfl hRrev]
    simp only [List.reverse_reverse, List.reverse_nil, parse_ofList]
    rfl
  rw [ite_eq_right h1]
  by_cases hm : y = -1
  · have hs : y.sign = false := by rw [hm]; rfl
    rw [hs, ite_eq_left hm]
    simp only [Bool.false_eq_true, ite_false, List.append_nil]
    rw [List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    rw [show '-' :: (AzInt.toString x).toList.reverse
        = [] ++ '-' :: (AzInt.toString x).toList.reverse from rfl,
      splitSign_append [] '-' _ (by simp) rfl hRrev]
    simp only [List.reverse_reverse, List.reverse_nil, parse_ofList]
    rw [hm]
    rfl
  rw [ite_eq_right hm]
  have hy := parse_ofList y
  rw [toList_toString] at hy
  by_cases hs : y.sign
  · rw [ite_eq_left hs]
    rw [ite_eq_left hs, List.nil_append] at hy
    rw [List.reverse_append, List.reverse_append, List.reverse_append, List.reverse_singleton,
      List.reverse_singleton, toList_toString, ite_eq_left hs]
    simp only [List.cons_append, List.nil_append]
    rw [splitSign_append _ '+' _ (fun c hc => hD c (List.mem_reverse.mp hc)) rfl hRrev]
    simp only [List.reverse_reverse, parse_ofList]
    unfold parseCoeff
    rw [ite_eq_right hN]
    simp only [show ('+' = '-') = False from by decide, ite_false, hy]
  · rw [ite_eq_right hs]
    rw [ite_eq_right hs] at hy
    rw [List.append_nil, List.reverse_append, List.reverse_append, List.reverse_singleton,
      toList_toString, ite_eq_right hs, List.reverse_append]
    simp only [List.cons_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.append_assoc]
    rw [splitSign_append _ '-' _ (fun c hc => hD c (List.mem_reverse.mp hc)) rfl hRrev]
    simp only [List.reverse_reverse, parse_ofList]
    unfold parseCoeff
    rw [ite_eq_right hN]
    simp only [ite_true]
    rw [show '-' :: (AzNat.toString y.abs).toList = ['-'] ++ (AzNat.toString y.abs).toList
      from rfl, hy]

end Azurite.AzGaussianInt
