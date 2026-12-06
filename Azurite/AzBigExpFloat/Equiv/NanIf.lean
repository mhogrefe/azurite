/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Equiv.ZivSpec
public import Azurite.AzBigExpFloat.Equiv.Pow

@[expose] public section

/-!
# `NaN` on a decided condition, for the specifications

A function that answers `NaN` where a decided condition `c` holds and is `f` elsewhere (as the
public functions of Malachite's `BigExponentFloat` do at a pole whose one-sided limits differ,
over their `…LimPrecRound` versions) inherits the specification of `f`, with the value
`Spec.nanIf`: `eq_or_nanIf` for "correctly rounded or `NaN`", `ZivSpec.nanIf` for a `ZivSpec`.
-/

namespace Azurite.AzBigExpFloat

/-- "Correctly rounded or `NaN`" survives `NaN` on a condition. -/
theorem eq_or_nanIf (c : Bool) {r : AzBigExpFloat × Ordering} {p : ℕ} [NeZero p]
    {mode : RoundingMode} {v : Option EReal} (h : r = roundVal p mode v ∨ r = (nan, .eq)) :
    (if c = true then ((nan, .eq) : AzBigExpFloat × Ordering) else r)
        = roundVal p mode (Spec.nanIf (c = true) v) ∨
      (if c = true then ((nan, .eq) : AzBigExpFloat × Ordering) else r) = (nan, .eq) := by
  by_cases hc : c = true
  · right
    rw [ite_eq_left hc]
  · rw [ite_eq_right hc, Spec.nanIf, ite_eq_right hc]
    exact h

/-- **A `ZivSpec` survives `NaN` on a decided condition `c`**: the value is `NaN` there, the
result is correct there at every fuel, and `D'`, `N'` are any sets whose points are those of
`D` and `N`, or (for `D'`) points where `c` holds. -/
theorem ZivSpec.nanIf {α : Type*} {val : α → Option EReal}
    {f : ℕ → α → ℕ → RoundingMode → AzBigExpFloat × Ordering} {D N : Set α}
    (h : ZivSpec val f D N) (c : α → Bool) {D' N' : Set α}
    (hD : ∀ x ∈ D', x ∈ D ∨ c x = true) (hN : ∀ x ∈ N', x ∈ N ∧ c x = false) :
    ZivSpec (fun x => Spec.nanIf (c x = true) (val x))
      (fun fuel x p mode => if c x = true then (nan, .eq) else f fuel x p mode) D' N' where
  sound fuel x p _ mode := eq_or_nanIf (c x) (h.sound fuel x p mode)
  complete x p _ mode hB := by
    by_cases hc : c x = true
    · refine ⟨0, fun _ _ => ?_⟩
      simp only [ite_eq_left hc, Spec.nanIf, roundVal_none]
    · have hval : Spec.nanIf (c x = true) (val x) = val x := by
        rw [Spec.nanIf, ite_eq_right hc]
      obtain ⟨F, hF⟩ := h.complete x p mode (fun v hv => hB v (by rw [hval]; exact hv))
      exact ⟨F, fun fuel hf => by simp only [ite_eq_right hc, hval]; exact hF fuel hf⟩
  dyadic x hx v hv := by
    by_cases hc : c x = true
    · simp [Spec.nanIf, hc] at hv
    · have hval : Spec.nanIf (c x = true) (val x) = val x := by
        rw [Spec.nanIf, ite_eq_right hc]
      rcases hD x hx with hx' | hx'
      · exact h.dyadic x hx' v (by rw [← hval]; exact hv)
      · exact absurd hx' hc
  nondyadic x hx := by
    obtain ⟨hx', hc⟩ := hN x hx
    have hval : Spec.nanIf (c x = true) (val x) = val x := by
      rw [Spec.nanIf, ite_eq_right (by simp [hc])]
    rw [hval]
    exact h.nondyadic x hx'
  correct x hx fuel p _ mode := by
    by_cases hc : c x = true
    · simp only [ite_eq_left hc, Spec.nanIf, roundVal_none]
    · have hval : Spec.nanIf (c x = true) (val x) = val x := by
        rw [Spec.nanIf, ite_eq_right hc]
      simp only [ite_eq_right hc, hval]
      rcases hx with hx | hx
      · rcases hD x hx with hx' | hx'
        · exact h.correct x (Or.inl hx') fuel p mode
        · exact absurd hx' hc
      · exact h.correct x (Or.inr (hN x hx).1) fuel p mode

end Azurite.AzBigExpFloat
