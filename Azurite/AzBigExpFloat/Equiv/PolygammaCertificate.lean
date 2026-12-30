/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Equiv.PolygammaWidth
public import Azurite.AzBigExpFloat.Equiv.RoundToInteger
public import Azurite.AzBigExpFloat.Equiv.BetaCertificate
public import Azurite.Theory.Transcendental.OddZeta

@[expose] public section

/-!
# The Ziv certificate of the polygamma functions at arguments with irrational values

`polygammaSpecial n x`: `n ≥ 1` and `x` a positive integer or a half-integer, or `n` even and
`x` an odd multiple of `1/4`.  There
`ψ⁽ⁿ⁾(x)` is irrational (`irrational_polygamma_of_special`) and Ziv's loop terminates
(`polygammaApprox_cert`).
-/

namespace Azurite.AzBigExpFloat

/-- What `polygammaSpecial` says. -/
theorem polygammaSpecial_spec {n : ℕ} {x : AzBigExpFloat} {xv : ℝ}
    (hx : x.toVal = some (xv : EReal)) (hc : polygammaSpecial n x = true) :
    1 ≤ n ∧ (0 < xv ∨ ¬ isInteger x = true) ∧
      ((∃ N : ℤ, xv = (N : ℝ) / 2 ∧ (N % 2 = 1 ∨ 0 < N)) ∨
        (n % 2 = 0 ∧ ∃ q : ℚ, xv = (q : ℝ) ∧ q.den = 4)) := by
  unfold polygammaSpecial at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne,
    ne_eq] at hc
  obtain ⟨⟨hn0, -⟩, hcase⟩ := hc
  have hx2 := toVal_shiftLeft_of_toVal hx (AzInt.ofInt 1)
  rw [AzInt.toInt_ofInt] at hx2
  have h21 : (2 : ℝ) ^ (1 : ℤ) = 2 := by norm_num
  rw [h21] at hx2
  refine ⟨by omega, ?_⟩
  rcases hcase with ⟨h2, hsign⟩ | ⟨⟨hev, h4⟩, hnot⟩
  · obtain ⟨N, hN⟩ := (isInteger_iff_of_toVal hx2).mp h2
    have hxv : xv = (N : ℝ) / 2 := by linarith
    have hsign' : 0 < xv ∨ ¬ isInteger x = true := by
      rcases hsign with h | h
      · exact Or.inl ((lt_eq_true_iff toVal_zero' hx).mp h)
      · exact Or.inr (by simp [h])
    refine ⟨hsign', Or.inl ⟨N, hxv, ?_⟩⟩
    rcases hsign' with h | h
    · right
      have : (0 : ℝ) < N := by rw [hxv] at h; linarith
      exact_mod_cast this
    · left
      by_contra hodd
      apply h
      obtain ⟨k, hk⟩ : ∃ k : ℤ, N = 2 * k := ⟨N / 2, by omega⟩
      refine (isInteger_iff_of_toVal hx).mpr ⟨k, ?_⟩
      rw [hxv, hk]
      push_cast
      ring
  · have hx4 := toVal_shiftLeft_of_toVal hx (AzInt.ofInt 2)
    rw [AzInt.toInt_ofInt] at hx4
    have h22 : (2 : ℝ) ^ (2 : ℤ) = 4 := by norm_num
    rw [h22] at hx4
    obtain ⟨M, hM⟩ := (isInteger_iff_of_toVal hx4).mp h4
    have hnot2 : ¬ ∃ k : ℤ, xv * 2 = k := fun hk => by
      have := (isInteger_iff_of_toVal hx2).mpr hk
      rw [hnot] at this
      exact Bool.noConfusion this
    have hodd : M % 2 = 1 := by
      by_contra hodd
      obtain ⟨k, hk⟩ : ∃ k : ℤ, M = 2 * k := ⟨M / 2, by omega⟩
      refine hnot2 ⟨k, ?_⟩
      have : xv * 4 = 2 * (k : ℝ) := by rw [hM, hk]; push_cast; ring
      linarith
    refine ⟨Or.inr fun hint => ?_, Or.inr ⟨hev, (M : ℚ) / 4, ?_, ?_⟩⟩
    · obtain ⟨k, hk⟩ := (isInteger_iff_of_toVal hx).mp hint
      exact hnot2 ⟨2 * k, by rw [hk]; push_cast; ring⟩
    · push_cast
      linarith
    · have hcop : Nat.Coprime M.natAbs (4 : ℤ).natAbs := by
        have h2 : Nat.Coprime M.natAbs 2 := by
          rw [Nat.coprime_two_right, Int.natAbs_odd, Int.odd_iff]
          exact hodd
        have h4 : (4 : ℤ).natAbs = 2 ^ 2 := by norm_num
        rw [h4]
        exact Nat.Coprime.pow_right 2 h2
      have := Rat.den_div_eq_of_coprime (a := M) (b := 4) (by norm_num) hcop
      exact_mod_cast this

theorem exists_toVal_of_polygammaSpecial {n : ℕ} {x : AzBigExpFloat}
    (hc : polygammaSpecial n x = true) : ∃ xv : ℝ, x.toVal = some (xv : EReal) := by
  unfold polygammaSpecial at hc
  simp only [Bool.and_eq_true] at hc
  exact exists_toVal_of_isFinite hc.1.2

/-- **`ψ⁽ⁿ⁾(x)` is irrational at the arguments recognized by `polygammaSpecial`.** -/
theorem irrational_polygamma_of_special {n : ℕ} {x : AzBigExpFloat} {xv : ℝ}
    (hx : x.toVal = some (xv : EReal)) (hc : polygammaSpecial n x = true) :
    Irrational (polygammaR n xv) := by
  obtain ⟨hn, -, ⟨N, hxv, hN⟩ | ⟨hev, q, hxv, hq⟩⟩ := polygammaSpecial_spec hx hc
  · rw [hxv]
    exact irrational_polygammaR_div_two_all hn hN
  · rw [hxv]
    exact irrational_polygammaR_rat (Nat.even_iff.mpr hev) hn (Or.inr (Or.inl hq))

/-- **The Ziv certificate of `ψ⁽ⁿ⁾(x)` at the arguments recognized by `polygammaSpecial`**:
some level `w₀ 2^f` is accepted. -/
theorem polygammaApprox_cert {n : ℕ} {s : Bool} {e : AzInt} {q : ℕ} {m : AzNat}
    (hv : FiniteValid q m) (hc : polygammaSpecial n (finite s e q m hv) = true) (p : ℕ)
    [NeZero p] (mode : RoundingMode) (w₀ : ℕ) (hw₀ : 0 < w₀) :
    ∃ f : ℕ, (roundingPossible
      (lnAbsGammaApproxOf (polygammaEnclFor n (finite s e q m hv) s p (w₀ * 2 ^ f))
        (w₀ * 2 ^ f)).1
      (lnAbsGammaApproxOf (polygammaEnclFor n (finite s e q m hv) s p (w₀ * 2 ^ f))
        (w₀ * 2 ^ f)).2 p mode).isSome = true := by
  have hx := toVal_finite s e q m hv
  obtain ⟨hn, hsign, -⟩ := polygammaSpecial_spec hx hc
  have hirr := irrational_polygamma_of_special hx hc
  have hconv := polygammaApprox_bracketConv (n := n) (by omega) hx (pos := s)
    (fun hs => by subst hs; exact finiteVal_true_pos e hv)
    (fun hs => by
      subst hs
      have hneg := finiteVal_false_neg e hv
      refine ⟨hneg, fun k hk => ?_⟩
      rcases hsign with h | h
      · linarith
      · exact h ((isInteger_finite false e hv).mpr ⟨k, hk⟩)) p
  exact hconv.exists_isSome hirr.ne_zero p (not_mem_floatSet_of_irrational p hirr) mode w₀ hw₀

end Azurite.AzBigExpFloat
