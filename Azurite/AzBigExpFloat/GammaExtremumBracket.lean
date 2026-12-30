/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.PsiZero

@[expose] public section

/-!
## A search with a certificate, and points near the zeros of `ψ`

`searchCertified c w₀ h` returns the first answer among `c (w₀)`, `c (2 w₀)`, `c (4 w₀)`, …;
the certificate `h` says that there is one, so the search needs no fuel.

`psiZeroPointAt n V w` is a float `c` near the `n`-th zero `xₙ` of `ψ` found at Ziv level `w`,
accepted when the enclosure of `ψ(c)` shows that `|ψ(c)|` and `|c − xₙ|` are both at most
`2^(−V)`.  The search over the levels (`psiZeroPoint`, `AzBigExpFloat/GammaExtremum.lean`) is
certified by `psiZeroPointAt_exists` (`Equiv/GammaExtremumCertificate.lean`).
-/

namespace Azurite.AzBigExpFloat

/-- The first answer among `c (w₀ 2^f)`, `f = 0, 1, 2, …`, given that there is one. -/
def searchCertified {α : Type} (c : Nat → Option α) (w₀ : Nat)
    (h : ∃ f : Nat, (c (w₀ * 2 ^ f)).isSome = true) : α :=
  go h 0 (fun _ hg => absurd hg (Nat.not_lt_zero _))
where
  go (h : ∃ f : Nat, (c (w₀ * 2 ^ f)).isSome = true) (f : Nat)
      (hf : ∀ g < f, (c (w₀ * 2 ^ g)).isSome = false) : α :=
    match hr : c (w₀ * 2 ^ f) with
    | some r => r
    | none => go h (f + 1) (fun g hg => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hg with hg' | rfl
        · exact hf g hg'
        · rw [hr]; rfl)
  termination_by Nat.find h - f
  decreasing_by
    have hlt : f < Nat.find h := by
      by_contra hcon
      push Not at hcon
      have hspec := Nat.find_spec h
      rcases Nat.lt_or_eq_of_le hcon with hlt' | heq
      · rw [hf _ hlt'] at hspec; exact Bool.false_ne_true hspec
      · rw [heq, hr] at hspec; exact Bool.false_ne_true hspec
    omega

/-- Does the enclosure `D` of `ψ(c)` show that `|ψ(c)|` and `|c − xₙ|` are at most `2^(−V)`?
The distance is at most `max |D|` (`4 max |D|` for `n = 0`), as in `psiZeroAround`. -/
def psiZeroSmall (n V : Nat) (D : Encl) : Bool :=
  le (maxOf D.2 (-D.1))
    (powerOf2 (AzInt.ofInt (-(((if n = 0 then V + 2 else V) : Nat) : Int))))

/-- A float within `2^(−V)` of the `n`-th zero of `ψ`, where `|ψ|` is at most `2^(−V)`, from Ziv
level `w`: the unverified candidate if the enclosure of `ψ` there confirms it, else the last
middle of the bisection if that is confirmed. -/
def psiZeroPointAt (n V w : Nat) : Option AzBigExpFloat :=
  match (psiZeroFastPoint n w).filter (fun r => psiZeroSmall n V r.2) with
  | some r => some r.1
  | none => ((psiZeroBisectPoint n w).filter (fun r => psiZeroSmall n V r.2)).map (·.1)

end Azurite.AzBigExpFloat
