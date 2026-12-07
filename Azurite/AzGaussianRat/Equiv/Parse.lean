/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianRat.Parse
public import Azurite.AzGaussianRat.Equiv.Parts
public import Azurite.AzGaussianInt.Equiv.Parse
public import Azurite.AzRat.Equiv.Parse

@[expose] public section

/-!
# Round trip: `AzGaussianRat → String → AzGaussianRat`

`parse_toString : parse (toString z) = some z`. A rational prints as an optional `-`, the digits
of the numerator, and `/` with the digits of the denominator (`toChars_eq`); none of these is `i`
or a sign after the first character (`plain`). So the printed form contains an `i` exactly when
the imaginary part is nonzero, its last sign that is not the first character separates the two
parts, and the imaginary part, with `1` put back for a missing coefficient, is the printed form
of the imaginary coefficient (`parseImagCoeff_imChars`). Both parts then round-trip by
`AzRat.parse_toString`, and `ofParts_re_im` reassembles `z`.
-/

namespace Azurite.AzGaussianRat

open AzGaussianInt (isSign splitSign)

/-- The sign of a rational as printed. -/
def signChars (q : AzRat) : List Char := if q.sign then [] else ['-']

/-- The digits of the numerator of a rational. -/
def numChars (q : AzRat) : List Char := (AzNat.toString q.num).toList

/-- The denominator of a rational as printed: nothing for `1`, otherwise `/` and its digits. -/
def denChars (q : AzRat) : List Char :=
  if q.den = 1 then [] else '/' :: (AzNat.toString q.den).toList

theorem toChars_eq (q : AzRat) : q.toChars = signChars q ++ numChars q ++ denChars q := by
  unfold AzRat.toChars signChars numChars denChars
  have h : (AzInt.toString q.numInt).toList = (if q.sign then [] else ['-']) ++
      (AzNat.toString q.num).toList := AzGaussianInt.toList_toString q.numInt
  split_ifs <;> simp_all

/-- The imaginary part of the printed form, after its sign. -/
def imBody (y : AzRat) : List Char := (if y.num = 1 then [] else numChars y) ++ 'i' :: denChars y

theorem imChars_eq (y : AzRat) : imChars y = signChars y ++ imBody y := by
  unfold imChars signChars imBody numChars denChars
  simp only [List.append_assoc]

/-- A character that is neither `i` nor a sign. -/
def plain (c : Char) : Prop := c ≠ 'i' ∧ isSign c = false

theorem plain_of_digit {c : Char} (h : '0'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat) : plain c :=
  ⟨(AzGaussianInt.digit_ne h).2, (AzGaussianInt.digit_ne h).1⟩

theorem numChars_plain (q : AzRat) : ∀ c ∈ numChars q, plain c :=
  fun c hc => plain_of_digit (AzNat.toString_char_digit _ c hc)

theorem denChars_plain (q : AzRat) : ∀ c ∈ denChars q, plain c := by
  intro c hc
  unfold denChars at hc
  split_ifs at hc
  · simp at hc
  · rcases List.mem_cons.mp hc with rfl | h
    · exact ⟨by decide, by decide⟩
    · exact plain_of_digit (AzNat.toString_char_digit _ c h)

theorem numChars_ne_nil (q : AzRat) : numChars q ≠ [] := AzNat.toString_ne_empty _

theorem toChars_ne_i (q : AzRat) : ∀ c ∈ q.toChars, c ≠ 'i' := by
  intro c hc
  rw [toChars_eq] at hc
  rcases List.mem_append.mp hc with h | h
  · rcases List.mem_append.mp h with h | h
    · unfold signChars at h
      split_ifs at h
      · simp at h
      · rw [List.mem_singleton.mp h]; decide
    · exact (numChars_plain q c h).1
  · exact (denChars_plain q c h).1

theorem toChars_ne_nil (q : AzRat) : q.toChars ≠ [] := by
  rw [toChars_eq]
  intro h
  exact numChars_ne_nil q (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1).2

/-- `splitAtI` splits at the first `i`. -/
theorem splitAtI_append (a b : List Char) (h : ∀ c ∈ a, c ≠ 'i') :
    splitAtI (a ++ 'i' :: b) = (a, some b) := by
  induction a with
  | nil => simp [splitAtI]
  | cons c a ih =>
    rw [List.cons_append, splitAtI, ite_eq_right (h c (List.mem_cons_self ..)),
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem parse_toChars (q : AzRat) : AzRat.parse (String.ofList q.toChars) = some q :=
  AzRat.parse_toString q

theorem imBody_plain_sign (y : AzRat) : ∀ c ∈ imBody y, isSign c = false := by
  intro c hc
  unfold imBody at hc
  rcases List.mem_append.mp hc with h | h
  · split_ifs at h
    · simp at h
    · exact (numChars_plain y c h).2
  · rcases List.mem_cons.mp h with rfl | h
    · decide
    · exact (denChars_plain y c h).2

/-- **The imaginary part reads back**, given the right sign. -/
theorem parseImagCoeff_imBody (y : AzRat) : parseImagCoeff (!y.sign) (imBody y) = some y := by
  unfold parseImagCoeff imBody
  have hA : ∀ c ∈ (if y.num = 1 then [] else numChars y), c ≠ 'i' := by
    intro c hc
    split_ifs at hc
    · simp at hc
    · exact (numChars_plain y c hc).1
  rw [splitAtI_append _ _ hA]
  simp only
  have hnum : (if (if y.num = 1 then [] else numChars y) = [] then (AzNat.toString 1).toList
      else (if y.num = 1 then [] else numChars y)) = numChars y := by
    by_cases h1 : y.num = 1
    · rw [ite_eq_left h1, ite_eq_left rfl, numChars, h1]
    · rw [ite_eq_right h1, ite_eq_right (numChars_ne_nil y)]
  rw [hnum]
  have hs : (if (!y.sign) = true then ['-'] else []) = signChars y := by
    unfold signChars; cases y.sign <;> rfl
  rw [hs, ← toChars_eq, parse_toChars]

/-- **Round trip**: parsing the printed form of a Gaussian rational recovers it. -/
theorem parse_toString (z : AzGaussianRat) : parse (toString z) = some z := by
  unfold parse toString
  rw [String.toList_ofList]
  suffices h : parseChars (toChars z) = some (ofParts z.re z.im) by rw [h, ofParts_re_im]
  have hB := imBody_plain_sign z.im
  have hiB : 'i' ∈ imBody z.im := by unfold imBody; simp
  unfold toChars
  simp only
  by_cases hy : z.im = 0
  · rw [ite_eq_left hy, hy]
    unfold parseChars
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => toChars_ne_i z.re 'i' h rfl), parse_toChars]
    rfl
  rw [ite_eq_right hy]
  by_cases hx : z.re = 0
  · rw [ite_eq_left hx, hx]
    unfold parseChars
    have hmem : 'i' ∈ imChars z.im := by rw [imChars_eq]; exact List.mem_append_right _ hiB
    rw [ite_eq_left_of_eq_true _ _ (eq_true hmem), imChars_eq]
    cases hs : z.im.sign
    · have hsc : signChars z.im = ['-'] := by unfold signChars; rw [hs]; rfl
      rw [hsc, List.reverse_append, List.reverse_singleton,
        AzGaussianInt.splitSign_eq_none _ _ fun c hc => hB c (List.mem_reverse.mp hc)]
      simp only [List.singleton_append, List.head?_cons, ite_true, List.tail_cons]
      have := parseImagCoeff_imBody z.im
      rw [hs, Bool.not_false] at this
      rw [this]
      rfl
    · have hsc : signChars z.im = [] := by unfold signChars; rw [hs]; rfl
      rw [hsc, List.nil_append,
        AzGaussianInt.splitSign_eq_none_of_noSign _ fun c hc => hB c (List.mem_reverse.mp hc)]
      have hhead : (imBody z.im).head? ≠ some '-' := by
        intro h
        have := hB '-' (List.mem_of_mem_head? h)
        revert this; decide
      simp only
      rw [ite_eq_right_of_eq_false _ _ (eq_false hhead)]
      have := parseImagCoeff_imBody z.im
      rw [hs, Bool.not_true] at this
      rw [this]
      rfl
  rw [ite_eq_right hx]
  unfold parseChars
  have hX := toChars_ne_nil z.re
  have hXr : z.re.toChars.reverse ≠ [] := by rw [Ne, List.reverse_eq_nil_iff]; exact hX
  have hmem : 'i' ∈ z.re.toChars ++ (if z.im.sign then ['+'] else []) ++ imChars z.im := by
    rw [imChars_eq]; simp [hiB]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hmem), imChars_eq]
  cases hs : z.im.sign
  · have hsc : signChars z.im = ['-'] := by unfold signChars; rw [hs]; rfl
    rw [hsc]
    simp only [Bool.false_eq_true, ite_false, List.append_nil, List.singleton_append]
    rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append,
      AzGaussianInt.splitSign_append _ '-' _ (fun c hc => hB c (List.mem_reverse.mp hc)) rfl hXr]
    simp only [List.reverse_reverse, parse_toChars]
    have := parseImagCoeff_imBody z.im
    rw [hs] at this
    rw [show ('-' == '-') = (!false) from rfl, this]
  · have hsc : signChars z.im = [] := by unfold signChars; rw [hs]; rfl
    rw [hsc]
    simp only [ite_true, List.nil_append, List.append_assoc, List.singleton_append]
    rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append,
      AzGaussianInt.splitSign_append _ '+' _ (fun c hc => hB c (List.mem_reverse.mp hc)) rfl hXr]
    simp only [List.reverse_reverse, parse_toChars]
    have := parseImagCoeff_imBody z.im
    rw [hs] at this
    rw [show ('+' == '-') = (!true) from rfl, this]

end Azurite.AzGaussianRat
