/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.GammaExtremumBracket
public import Azurite.AzBigExpFloat.Equiv.PsiZero

@[expose] public section

/-!
# The certificate of the points near the zeros of `ψ`

* `searchCertified_eq`: the certified search returns one of the answers.
* `psiZeroNarrow_of_width`: an enclosure that is narrow enough passes the test `psiZeroNarrow`
  (used by the complex roots, `AzComplexBigExpFloat/PowRatRoot.lean`).
* `psiZeroPointAt_spec`: every point of `psiZeroPointAt n V w` lies in the interval of `xₙ`,
  with `|ψ(c)| ≤ 2^(−V)` and `|xₙ − c| ≤ 2^(−V)`.
* `psiZeroPointAt_exists`: for every `V`, some level `w₀ 2^f` gives such a point — because the
  verified bisection converges (`psiZeroFallback_conv`).
-/

namespace Azurite.AzBigExpFloat

open Filter Topology

/-- The certified search returns the answer at one of its levels. -/
theorem searchCertified_go_eq {α : Type} (c : ℕ → Option α) (w₀ : ℕ)
    (h : ∃ f : ℕ, (c (w₀ * 2 ^ f)).isSome = true) :
    ∀ (m f : ℕ) (hf : ∀ g < f, (c (w₀ * 2 ^ g)).isSome = false), Nat.find h - f = m →
      ∃ f' : ℕ, c (w₀ * 2 ^ f') = some (searchCertified.go c w₀ h f hf)
  | m, f, hf, hm => by
    rw [searchCertified.go.eq_def]
    split
    · rename_i r hr
      exact ⟨f, hr⟩
    · rename_i hr
      have hlt : f < Nat.find h := by
        by_contra hcon
        push Not at hcon
        have hspec := Nat.find_spec h
        rcases Nat.lt_or_eq_of_le hcon with hlt' | heq
        · rw [hf _ hlt'] at hspec; exact Bool.false_ne_true hspec
        · rw [heq, hr] at hspec; exact Bool.false_ne_true hspec
      cases m with
      | zero => omega
      | succ m => exact searchCertified_go_eq c w₀ h m (f + 1) _ (by omega)

theorem searchCertified_eq {α : Type} (c : ℕ → Option α) (w₀ : ℕ)
    (h : ∃ f : ℕ, (c (w₀ * 2 ^ f)).isSome = true) :
    ∃ f : ℕ, c (w₀ * 2 ^ f) = some (searchCertified c w₀ h) :=
  searchCertified_go_eq c w₀ h _ 0 _ rfl

/-- An enclosure of width at most `2^(−V−1)` passes the test for `2^(−V)`. -/
theorem psiZeroNarrow_of_width {b : Encl} {x : ℝ} {V : ℕ}
    (hb : AEncl b x ((1 / 2 : ℝ) ^ (V + 1))) : psiZeroNarrow b (2 * V) = true := by
  obtain ⟨l, u, hl, hu, h1, h2, h3⟩ := hb
  obtain ⟨r, hr, -, hr2⟩ := subCeiling_abs hu hl 64
  have h0 : 0 ≤ u - l := by linarith
  rw [abs_of_nonneg h0] at hr2
  have hp : (1 / 2 : ℝ) ^ 64 ≤ 1 / 2 := by norm_num
  have hV : (1 / 2 : ℝ) ^ (V + 1) = (1 / 2 : ℝ) ^ V / 2 := by
    rw [pow_succ]
    ring
  unfold psiZeroNarrow
  rw [le_eq_true_iff hr (toVal_powerOf2 _), AzInt.toInt_ofInt, two_zpow_neg_nat,
    Nat.mul_div_cancel_left V two_pos]
  nlinarith

/-- What `psiZeroSmall` says about a point. -/
theorem psiZeroSmall_spec {n V : ℕ} {c : AzBigExpFloat} {D : Encl} (hP : PsiZeroPoint n c D)
    (h : psiZeroSmall n V D = true) :
    ∃ cv : ℝ, c.toVal = some (cv : EReal) ∧ (n = 0 → 0 < cv ∧ cv ≤ 2) ∧
      (n ≠ 0 → cv ∈ Set.Ioo (-(n : ℝ)) (-(n : ℝ) + 1)) ∧
      |DLMF.psiR cv| ≤ (1 / 2 : ℝ) ^ V ∧ |psiZeroAt n - cv| ≤ (1 / 2 : ℝ) ^ V := by
  obtain ⟨cv, hc, hin, d₁, d₂, hd₁, hd₂, h1, h2⟩ := hP
  have hnD : (-D.1).toVal = some ((-d₁ : ℝ) : EReal) := by
    rw [toVal_neg, hd₁, Option.map_some, EReal.coe_neg]
  unfold psiZeroSmall at h
  rw [le_eq_true_iff (toVal_maxOf hd₂ hnD) (toVal_powerOf2 _), AzInt.toInt_ofInt,
    two_zpow_neg_nat] at h
  have hψ : |DLMF.psiR cv| ≤ (1 / 2 : ℝ) ^ (if n = 0 then V + 2 else V) := by
    rw [abs_le]
    constructor
    · linarith [le_max_right d₂ (-d₁)]
    · linarith [le_max_left d₂ (-d₁)]
  have hV : (0 : ℝ) < (1 / 2 : ℝ) ^ V := by positivity
  by_cases hn : n = 0
  · subst hn
    rw [ite_eq_left rfl, pow_add] at hψ
    obtain ⟨c0, c2⟩ := psiZeroInside_zero hc hin
    have hd := abs_psiZeroAt_zero_sub_le c0 c2 hψ
    refine ⟨cv, hc, fun _ => ⟨c0, c2⟩, fun h => absurd rfl h, ?_, ?_⟩
    · norm_num at hψ ⊢
      linarith
    · norm_num at hd ⊢
      linarith
  · rw [ite_eq_right hn] at hψ
    have hmem := psiZeroInside_pos (by omega) hc hin
    exact ⟨cv, hc, fun h => absurd h hn, fun _ => hmem, hψ,
      abs_psiZeroAt_sub_le (by omega) hmem hψ⟩

/-- **Every answer of `psiZeroPointAt` is near the zero, with a small value of `ψ`**
(`w ≥ 40`). -/
theorem psiZeroPointAt_spec {n V w : ℕ} (hw : 40 ≤ w) {c : AzBigExpFloat}
    (h : psiZeroPointAt n V w = some c) :
    ∃ cv : ℝ, c.toVal = some (cv : EReal) ∧ (n = 0 → 0 < cv ∧ cv ≤ 2) ∧
      (n ≠ 0 → cv ∈ Set.Ioo (-(n : ℝ)) (-(n : ℝ) + 1)) ∧
      |DLMF.psiR cv| ≤ (1 / 2 : ℝ) ^ V ∧ |psiZeroAt n - cv| ≤ (1 / 2 : ℝ) ^ V := by
  unfold psiZeroPointAt at h
  split at h
  · rename_i r hr
    obtain ⟨hf, hs⟩ := Option.filter_eq_some_iff.mp hr
    obtain rfl := Option.some.inj h
    exact psiZeroSmall_spec (psiZeroFastPoint_spec n hw hf) hs
  · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hf, hs⟩ := Option.filter_eq_some_iff.mp hr
    exact psiZeroSmall_spec (psiZeroBisectPoint_spec n hw hf) hs

/-- A narrow enclosure around a point comes from a small enclosure of `ψ`. -/
theorem psiZeroSmall_of_around {n V P : ℕ} [NeZero P] {c : AzBigExpFloat} {D : Encl}
    (hP : PsiZeroPoint n c D)
    (hA : AEncl (psiZeroAround n c D P) (psiZeroAt n) ((1 / 2 : ℝ) ^ (V + 2))) :
    psiZeroSmall n V D = true := by
  obtain ⟨cv, hc, -, d₁, d₂, hd₁, hd₂, h1, h2⟩ := hP
  have hnD : (-D.1).toVal = some ((-d₁ : ℝ) : EReal) := by
    rw [toVal_neg, hd₁, Option.map_some, EReal.coe_neg]
  have hδ := toVal_maxOf hd₂ hnD
  obtain ⟨δ, hδe⟩ : ∃ δ : ℝ, δ = max d₂ (-d₁) := ⟨_, rfl⟩
  rw [← hδe] at hδ
  have hδ0 : 0 ≤ δ := by
    rw [hδe]
    linarith [le_max_left d₂ (-d₁), le_max_right d₂ (-d₁)]
  obtain ⟨rv, hrv, hle⟩ : ∃ rv : ℝ, (if n = 0 then maxOf D.2 (-D.1) <<< AzInt.ofInt 2
      else maxOf D.2 (-D.1)).toVal = some (rv : EReal) ∧ δ ≤ rv := by
    by_cases hn : n = 0
    · rw [ite_eq_left hn]
      refine ⟨_, toVal_shiftLeft_of_toVal hδ _, ?_⟩
      rw [AzInt.toInt_ofInt]
      norm_num
      linarith
    · rw [ite_eq_right hn]
      exact ⟨_, hδ, le_rfl⟩
  obtain ⟨l, u, hl, hu, -, -, hw⟩ := hA
  obtain ⟨lo, hlo, hlo1, -⟩ := subFloor_abs hc hrv P
  obtain ⟨hi, hhi, hhi1, -⟩ := addCeiling_abs hc hrv P
  unfold psiZeroAround at hl hu
  dsimp only at hl hu
  rw [hlo, Option.some.injEq, EReal.coe_eq_coe_iff] at hl
  rw [hhi, Option.some.injEq, EReal.coe_eq_coe_iff] at hu
  unfold psiZeroSmall
  rw [le_eq_true_iff (hδ) (toVal_powerOf2 _), AzInt.toInt_ofInt, two_zpow_neg_nat]
  have hm : (1 / 2 : ℝ) ^ (V + 2) ≤ (1 / 2 : ℝ) ^ (if n = 0 then V + 2 else V) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by split_ifs <;> omega)
  linarith

/-- **Some level gives a point within `2^(−V)` of the zero.** -/
theorem psiZeroPointAt_exists (n V w₀ : ℕ) (hw₀ : 0 < w₀) :
    ∃ f : ℕ, (psiZeroPointAt n V (w₀ * 2 ^ f)).isSome = true := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((psiZeroFallback_conv n (ε := (1 / 2 : ℝ) ^ (V + 2)) (by positivity)).and
      (eventually_ge_atTop 40))
  have hle : N ≤ w₀ * 2 ^ N :=
    (Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_left _ hw₀)
  obtain ⟨⟨b, hb, hA⟩, h40⟩ := hN _ hle
  refine ⟨N, ?_⟩
  unfold psiZeroPointAt
  split
  · rfl
  · unfold psiZeroFallback at hb
    obtain ⟨⟨c, D⟩, hB, rfl⟩ := Option.map_eq_some_iff.mp hb
    have : NeZero (n.log2 + w₀ * 2 ^ N + 64) := ⟨by omega⟩
    have hs := psiZeroSmall_of_around (psiZeroBisectPoint_spec n h40 hB) hA
    simp only [hB, Option.filter_some, hs, ↓reduceIte, Option.map_some, Option.isSome_some]

end Azurite.AzBigExpFloat
