/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section13Double

@[expose] public section

/-!
# DLMF Table 8.13.1: certificates for the double zeros

* `doubleZeroX n = x_n^*`, `doubleZeroA n = a_n^*` and **`doubleZero_cert`**: if on
  `I = (−2n, 1 − 2n)`, `L < c < U`, `gG(L, X₁) > 0 > gG(c, X₁)`, `gG(U, X₁) > 0` and
  `gG(·, X₂) > 0` on `[L, U]`, then `L < a_n^* < U` and `X₁ < x_n^* < X₂`. (`Φ = ln(Γ(a, X₁)/Γ(a))`
  is concave, so `{Φ > 0}` is an interval; it contains `c` and `a_n^*` but not `L`, `U`.)
* The series: `abs_tsum_sub_sum_le_exp` (the tail of `∑ fₖ` with `|fₖ| ≤ w Xᵏ/k!` is at most
  `2w X^K/K!` for `2X ≤ K + 1`); `gG_expand` (`gG(a) = gG(c) + (c − a)gD(c) + (c − a)² gE(a, c)`);
  `gG_ge_of_near` (a lower bound for `gG` on `[c − r, c + r]`).
* `serQ`: the partial sums over `ℚ`, to be evaluated by the kernel; `serQ_spec`.
-/

open Complex Finset Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The double zero -/

/-- `x_n^*`. -/
noncomputable def doubleZeroX (n : ℕ) : ℝ := sSup (zeroXSet n)

/-- `a_n^*`. -/
noncomputable def doubleZeroA (n : ℕ) : ℝ :=
  if h : 1 ≤ n then Classical.choose (exists_doubleZero h) else 0

theorem doubleZeroA_spec {n : ℕ} (hn : 1 ≤ n) :
    -2 * (n : ℝ) < doubleZeroA n ∧ doubleZeroA n < 1 - 2 * (n : ℝ) ∧ 0 < doubleZeroX n ∧
      gStar (doubleZeroA n) (doubleZeroX n) = 0 := by
  have h := Classical.choose_spec (exists_doubleZero hn)
  simp only [doubleZeroA, hn, ↓reduceDIte, doubleZeroX]
  exact h

/-- **§8.13(iii)(b) for the named double zero** `(doubleZeroA n, doubleZeroX n)`. -/
theorem doubleZero_props {n : ℕ} (hn : 1 ≤ n) :
    (∀ x, 0 < x → x < doubleZeroX n → ∃ a₁ a₂ : ℝ, -2 * (n : ℝ) < a₁ ∧ a₁ < a₂ ∧
        a₂ < 1 - 2 * (n : ℝ) ∧
        ∀ a, -2 * (n : ℝ) < a → a < 1 - 2 * (n : ℝ) → (gStar a x = 0 ↔ a = a₁ ∨ a = a₂)) ∧
      (∀ a, -2 * (n : ℝ) < a → a < 1 - 2 * (n : ℝ) →
        (gStar a (doubleZeroX n) = 0 ↔ a = doubleZeroA n)) ∧
      (∀ a, -2 * (n : ℝ) < a → a < 1 - 2 * (n : ℝ) → 0 ≤ gStar a (doubleZeroX n)) ∧
      (∀ x, doubleZeroX n < x → ∀ a, -2 * (n : ℝ) < a → a < 1 - 2 * (n : ℝ) →
        gStar a x ≠ 0) := by
  obtain ⟨h1, h2, hxs, hzs⟩ := doubleZeroA_spec hn
  exact dlmf_8_13_iii_b_of hn h1 h2 hxs hzs

/-- `γ*(a, x) < 0 ↔ x < x₊(a)` for `a ∈ I`, `x > 0`. -/
theorem exists_xPlus_strict {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (h1 : -2 * (n : ℝ) < a)
    (h2 : a < 1 - 2 * (n : ℝ)) :
    ∃ xp : ℝ, 0 < xp ∧ gStar a xp = 0 ∧ (∀ x, 0 < x → (gStar a x ≤ 0 ↔ x ≤ xp)) ∧
      ∀ x, 0 < x → (gStar a x < 0 ↔ x < xp) := by
  obtain ⟨xp, hxp, hz, hle⟩ := exists_xPlus hn h1 h2
  have hmono := phiPos_strictMonoOn (rG_pos_of_mem hn h1 h2)
  have hf : xp ^ a * gStar a xp = 0 := by rw [hz, mul_zero]
  refine ⟨xp, hxp, hz, hle, fun x hx => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rcases ((hle x hx).mp h.le).lt_or_eq with h' | h'
    · exact h'
    · rw [h', hz] at h; exact absurd h (lt_irrefl 0)
  · have := hmono (show x ∈ Set.Ioi 0 from hx) (show xp ∈ Set.Ioi 0 from hxp) h
    simp only [hf] at this
    exact neg_of_mul_neg_right this (Real.rpow_pos_of_pos hx a).le

theorem xPlus_doubleZeroA {n : ℕ} (hn : 1 ≤ n) {X : ℝ} (hX : 0 < X) :
    gStar (doubleZeroA n) X < 0 ↔ X < doubleZeroX n := by
  obtain ⟨h1, h2, hxs, hzs⟩ := doubleZeroA_spec hn
  obtain ⟨xp, hxp, hzp, hle, hlt⟩ := exists_xPlus_strict hn h1 h2
  have heq : xp = doubleZeroX n := by
    have h3 := (hle _ hxs).mp hzs.le
    have hmem : xp ∈ zeroXSet n := ⟨hxp, _, h1, h2, hzp.le⟩
    have := le_csSup (zeroXSet_bddAbove hn) hmem
    rw [doubleZeroX] at h3 ⊢
    linarith
  rw [← heq]
  exact hlt X hX

theorem gStar_sign_of_gG {n : ℕ} (hn : 1 ≤ n) {a x : ℝ} (h1 : -2 * (n : ℝ) < a)
    (h2 : a < 1 - 2 * (n : ℝ)) : gStar a x = rG a * gG a x :=
  gStar_eq_rG_mul_gG (ne_neg_nat_of_mem_I hn h1 h2) x

/-- **The certificate.** -/
theorem doubleZero_cert {n : ℕ} (hn : 1 ≤ n) {L c U X₁ X₂ : ℝ} (hL : -2 * (n : ℝ) < L)
    (hLc : L < c) (hcU : c < U) (hU : U < 1 - 2 * (n : ℝ)) (hX₁ : 0 < X₁) (h1 : 0 < gG L X₁)
    (h2 : gG c X₁ < 0) (h3 : 0 < gG U X₁) (hX₂ : 0 < X₂)
    (h4 : ∀ a ∈ Icc L U, 0 < gG a X₂) :
    L < doubleZeroA n ∧ doubleZeroA n < U ∧ X₁ < doubleZeroX n ∧ doubleZeroX n < X₂ := by
  obtain ⟨ha1, ha2, hxs, hzs⟩ := doubleZeroA_spec hn
  set as := doubleZeroA n
  set I := Ioo (-2 * (n : ℝ)) (1 - 2 * (n : ℝ))
  have hconc := (strictConcaveOn_phiD hn hX₁).concaveOn
  have hrg : ∀ a ∈ I, 0 < rG a := fun a ha => rG_pos_of_mem hn ha.1 ha.2
  -- signs of `Φ`
  have hpos : ∀ a ∈ I, 0 < gG a X₁ → phiD X₁ a < 0 := by
    intro a ha hg
    have hs : 0 < gStar a X₁ := by rw [gStar_sign_of_gG hn ha.1 ha.2]; exact mul_pos (hrg a ha) hg
    by_contra hc
    push Not at hc
    rcases hc.lt_or_eq with hlt | heq
    · linarith [(gStar_neg_iff hn hX₁ ha.1 ha.2).mpr hlt]
    · linarith [(gStar_eq_zero_iff hn hX₁ ha.1 ha.2).mpr heq.symm]
  have hcI : c ∈ I := ⟨by linarith, by linarith⟩
  have hLI : L ∈ I := ⟨hL, by linarith⟩
  have hUI : U ∈ I := ⟨by linarith, hU⟩
  have hsI : as ∈ I := ⟨ha1, ha2⟩
  have hΦL := hpos L hLI h1
  have hΦU := hpos U hUI h3
  have hgc : gStar c X₁ < 0 := by
    rw [gStar_sign_of_gG hn hcI.1 hcI.2]; exact mul_neg_of_pos_of_neg (hrg c hcI) h2
  have hΦc := (gStar_neg_iff hn hX₁ hcI.1 hcI.2).mp hgc
  -- `X₁ < x_n^*`
  have hX₁lt : X₁ < doubleZeroX n := by
    obtain ⟨xp, hxp, hzp, hle, hlt⟩ := exists_xPlus_strict hn hcI.1 hcI.2
    have := (hlt X₁ hX₁).mp hgc
    have hmem : xp ∈ zeroXSet n := ⟨hxp, c, hcI.1, hcI.2, hzp.le⟩
    have := le_csSup (zeroXSet_bddAbove hn) hmem
    rw [doubleZeroX]; linarith
  have hgs := (xPlus_doubleZeroA hn hX₁).mpr hX₁lt
  have hΦs := (gStar_neg_iff hn hX₁ hsI.1 hsI.2).mp hgs
  -- `a_n^*` is between `L` and `U`
  have hLs : L < as := by
    by_contra hle
    push Not at hle
    have := hconc.min_le_of_mem_Icc hsI hcI ⟨hle, hLc.le⟩
    have : 0 < min (phiD X₁ as) (phiD X₁ c) := lt_min hΦs hΦc
    linarith
  have hsU : as < U := by
    by_contra hle
    push Not at hle
    have := hconc.min_le_of_mem_Icc hcI hsI ⟨hcU.le, hle⟩
    have : 0 < min (phiD X₁ c) (phiD X₁ as) := lt_min hΦc hΦs
    linarith
  refine ⟨hLs, hsU, hX₁lt, ?_⟩
  by_contra hle
  push Not at hle
  have hle' : gStar as X₂ ≤ 0 := by
    rcases hle.lt_or_eq with h | h
    · exact ((xPlus_doubleZeroA hn hX₂).mpr h).le
    · rw [h]; exact hzs.le
  have := h4 as ⟨hLs.le, hsU.le⟩
  rw [gStar_sign_of_gG hn ha1 ha2] at hle'
  linarith [mul_pos (hrg as hsI) this]

/-! ### Tails -/

/-- The tail of a series dominated by `w Xᵏ/k!`. -/
theorem abs_tsum_sub_sum_le_exp {f : ℕ → ℝ} (hf : Summable f) {X w : ℝ} {K : ℕ} (hX : 0 ≤ X)
    (hw : 0 ≤ w) (h2X : 2 * X ≤ K + 1) (hb : ∀ k, K ≤ k → |f k| ≤ X ^ k / k ! * w) :
    |∑' k, f k - ∑ k ∈ range K, f k| ≤ 2 * (X ^ K / K !) * w := by
  rw [← hf.sum_add_tsum_nat_add K, add_sub_cancel_left]
  have hgeo : ∀ k : ℕ, |f (k + K)| ≤ X ^ K / K ! * w * (1 / 2) ^ k := by
    intro k
    refine (hb (k + K) (by omega)).trans ?_
    have hfac : (K ! : ℝ) * (K + 1) ^ k ≤ ((k + K) ! : ℝ) := by
      have := Nat.factorial_mul_pow_le_factorial (m := K) (n := k)
      rw [add_comm K k] at this
      exact_mod_cast this
    have hK1 : (0 : ℝ) < K + 1 := by positivity
    have hr : X / (K + 1) ≤ 1 / 2 := by rw [div_le_iff₀ hK1]; linarith
    calc X ^ (k + K) / ((k + K) ! : ℝ) * w
        ≤ X ^ (k + K) / ((K ! : ℝ) * (K + 1) ^ k) * w := by gcongr
      _ = X ^ K / K ! * w * (X / (K + 1)) ^ k := by rw [div_pow, pow_add]; field_simp
      _ ≤ X ^ K / K ! * w * (1 / 2) ^ k := by gcongr
  have hs : Summable fun k : ℕ => X ^ K / K ! * w * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_two).mul_left _
  have habs : Summable fun k : ℕ => |f (k + K)| :=
    Summable.of_nonneg_of_le (fun k => abs_nonneg _) hgeo hs
  calc |∑' k, f (k + K)| ≤ ∑' k, |f (k + K)| := by
        rw [← Real.norm_eq_abs]
        exact (norm_tsum_le_tsum_norm (by simpa [Real.norm_eq_abs] using habs)).trans
          (le_of_eq (by simp [Real.norm_eq_abs]))
    _ ≤ ∑' k : ℕ, X ^ K / K ! * w * (1 / 2 : ℝ) ^ k := habs.tsum_le_tsum hgeo hs
    _ = 2 * (X ^ K / K !) * w := by rw [tsum_mul_left, tsum_geometric_two]; ring

/-- Distances to the poles for `a` in `[c − r, c + r] ⊂ I`. -/
theorem abs_add_nat_ge {n : ℕ} {c r : ℝ} (hr : 0 ≤ r) (hL : -2 * (n : ℝ) < c - r)
    (hU : c + r < 1 - 2 * (n : ℝ)) (k : ℕ) : r < |c + k| := by
  rcases le_or_gt (2 * n) k with hk | hk
  · have : (2 * n : ℝ) ≤ k := by exact_mod_cast hk
    rw [abs_of_pos (by linarith)]; linarith
  · have : (k : ℝ) ≤ 2 * n - 1 := by
      have : k + 1 ≤ 2 * n := hk
      have : ((k + 1 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    rw [abs_of_neg (by linarith)]; linarith

/-! ### Summability and the expansion -/

theorem summable_of_dist {g : ℕ → ℝ} {X d : ℝ} (hd : 0 < d) (hg : ∀ k, d ≤ |g k|) :
    Summable fun k : ℕ => (-X) ^ k / (k ! * g k) := by
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial |X|).mul_right d⁻¹)
    fun k => ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, Nat.abs_cast, div_mul_eq_div_div,
    div_eq_mul_inv (|X| ^ k / k !)]
  gcongr
  exact hg k

/-- `gD(c) = ∑ (−X)ᵏ/(k!(c + k)²)`. -/
noncomputable def gD (c X : ℝ) : ℝ := ∑' k : ℕ, (-X) ^ k / (k ! * (c + k) ^ 2)

/-- `gE(a, c) = ∑ (−X)ᵏ/(k!(a + k)(c + k)²)`. -/
noncomputable def gE (a c X : ℝ) : ℝ := ∑' k : ℕ, (-X) ^ k / (k ! * ((a + k) * (c + k) ^ 2))

/-- `gG(a) = gG(c) + (c − a) gD(c) + (c − a)² gE(a, c)`. -/
theorem gG_expand {a c X d : ℝ} (hd : 0 < d) (ha : ∀ k : ℕ, d ≤ |a + k|)
    (hc : ∀ k : ℕ, d ≤ |c + k|) :
    gG a X = gG c X + (c - a) * gD c X + (c - a) ^ 2 * gE a c X := by
  have hd2 : 0 < d ^ 2 := by positivity
  have hd3 : 0 < d * d ^ 2 := by positivity
  have hs1 := summable_of_dist (X := X) hd hc
  have hs2 := summable_of_dist (X := X) hd2 (g := fun k => (c + k) ^ 2) fun k => by
    rw [abs_pow]; exact pow_le_pow_left₀ hd.le (hc k) 2
  have hs3 := summable_of_dist (X := X) hd3 (g := fun k => (a + k) * (c + k) ^ 2) fun k => by
    rw [abs_mul, abs_pow]
    exact mul_le_mul (ha k) (pow_le_pow_left₀ hd.le (hc k) 2) hd2.le (abs_nonneg _)
  rw [gG, gD, gE, gG, ← tsum_mul_left, ← tsum_mul_left, ← hs1.tsum_add (hs2.mul_left _),
    ← (hs1.add (hs2.mul_left _)).tsum_add (hs3.mul_left _)]
  refine tsum_congr fun k => ?_
  have hak : a + k ≠ 0 := fun h => by have := ha k; rw [h, abs_zero] at this; linarith
  have hck : c + k ≠ 0 := fun h => by have := hc k; rw [h, abs_zero] at this; linarith
  have hk : (k ! : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- **The lower bound on `[c − r, c + r]`**:
`gG(a) ≥ gG(c) − r |gD(c)| − r² ∑ Xᵏ/(k! (|c + k| − r)(c + k)²)`. -/
theorem gG_ge_of_near {n : ℕ} {a c r X : ℝ} (hX : 0 ≤ X) (hr : 0 ≤ r)
    (hL : -2 * (n : ℝ) < c - r) (hU : c + r < 1 - 2 * (n : ℝ)) (hac : |a - c| ≤ r) :
    gG c X - r * |gD c X| -
        r ^ 2 * ∑' k : ℕ, X ^ k / (k ! * ((|c + k| - r) * (c + k) ^ 2)) ≤ gG a X := by
  have hdist := abs_add_nat_ge hr hL hU
  -- a uniform positive distance
  set d := min (c - r + 2 * n) (1 - 2 * n - (c + r)) with hd
  have hd0 : 0 < d := lt_min (by linarith) (by linarith)
  have hdk : ∀ k : ℕ, d + r ≤ |c + k| := by
    intro k
    rcases le_or_gt (2 * n) k with hk | hk
    · have : (2 * n : ℝ) ≤ k := by exact_mod_cast hk
      rw [abs_of_pos (by linarith)]; linarith [min_le_left (c - r + 2 * n) (1 - 2 * n - (c + r))]
    · have : (k : ℝ) ≤ 2 * n - 1 := by
        have : k + 1 ≤ 2 * n := hk
        have : ((k + 1 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at this; linarith
      rw [abs_of_neg (by linarith)]
      linarith [min_le_right (c - r + 2 * n) (1 - 2 * n - (c + r))]
  have hak : ∀ k : ℕ, |c + k| - r ≤ |a + k| := by
    intro k
    have := abs_sub_abs_le_abs_sub (c + k) (a + k)
    rw [show c + k - (a + k) = -(a - c) by ring, abs_neg] at this
    linarith
  have hda : ∀ k : ℕ, d ≤ |a + k| := fun k => by linarith [hdk k, hak k]
  have hdc : ∀ k : ℕ, d ≤ |c + k| := fun k => by linarith [hdk k]
  rw [gG_expand hd0 hda hdc]
  -- `|gE(a, c)| ≤ B`
  have hB : |gE a c X| ≤ ∑' k : ℕ, X ^ k / (k ! * ((|c + k| - r) * (c + k) ^ 2)) := by
    have hpos : ∀ k : ℕ, 0 < (|c + k| - r) * (c + k) ^ 2 := by
      intro k
      have := hdist k
      have hck : c + k ≠ 0 := fun h => by rw [h, abs_zero] at this; linarith
      positivity
    have hsB : Summable fun k : ℕ => X ^ k / (k ! * ((|c + k| - r) * (c + k) ^ 2)) := by
      have := summable_of_dist (X := -X) (mul_pos hd0 (pow_pos hd0 2))
        (g := fun k => (|c + k| - r) * (c + k) ^ 2) fun k => by
          rw [abs_of_pos (hpos k)]
          have h1 : d ≤ |c + k| - r := by linarith [hdk k]
          have h2 : d ^ 2 ≤ (c + k) ^ 2 := by
            rw [← sq_abs (c + k)]; exact pow_le_pow_left₀ hd0.le (hdc k) 2
          exact mul_le_mul h1 h2 (by positivity) (by linarith)
      simpa using this
    have hterm : ∀ k : ℕ, |(-X) ^ k / (k ! * ((a + k) * (c + k) ^ 2))| ≤
        X ^ k / (k ! * ((|c + k| - r) * (c + k) ^ 2)) := by
      intro k
      rw [abs_div, abs_pow, abs_neg, abs_of_nonneg hX, abs_mul, Nat.abs_cast, abs_mul, abs_pow,
        sq_abs]
      refine div_le_div_of_nonneg_left (by positivity) (mul_pos (by positivity) (hpos k)) ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hak k) (sq_nonneg _))
        (by positivity)
    have hsa := Summable.of_nonneg_of_le (fun k => abs_nonneg _) hterm hsB
    rw [gE]
    calc |∑' k : ℕ, (-X) ^ k / (k ! * ((a + k) * (c + k) ^ 2))|
        ≤ ∑' k : ℕ, |(-X) ^ k / (k ! * ((a + k) * (c + k) ^ 2))| := by
          have := norm_tsum_le_tsum_norm
            (f := fun k : ℕ => (-X) ^ k / (k ! * ((a + k) * (c + k) ^ 2)))
            (by simpa only [Real.norm_eq_abs] using hsa)
          simpa only [Real.norm_eq_abs] using this
      _ ≤ _ := hsa.tsum_le_tsum hterm hsB
  have hca : |c - a| ≤ r := by rw [abs_sub_comm]; exact hac
  have h1 : -(r * |gD c X|) ≤ (c - a) * gD c X := by
    have := neg_abs_le ((c - a) * gD c X)
    rw [abs_mul] at this
    nlinarith [abs_nonneg (gD c X)]
  have h2 : -(r ^ 2 * ∑' k : ℕ, X ^ k / (k ! * ((|c + k| - r) * (c + k) ^ 2))) ≤
      (c - a) ^ 2 * gE a c X := by
    have h3 := neg_abs_le ((c - a) ^ 2 * gE a c X)
    rw [abs_mul, abs_pow] at h3
    have h4 : |c - a| ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hca 2
    have h5 := abs_nonneg (gE a c X)
    have h6 : |c - a| ^ 2 * |gE a c X| ≤
        r ^ 2 * ∑' k : ℕ, X ^ k / (k ! * ((|c + k| - r) * (c + k) ^ 2)) :=
      mul_le_mul h4 hB h5 (by positivity)
    linarith
  linarith

/-! ### Partial sums over `ℚ` -/

/-- `(∑_{k<K} Yᵏ/(k! · den k), Y^K/K!)`. -/
def serQ (Y : ℚ) (den : ℕ → ℚ) : ℕ → ℚ × ℚ
  | 0 => (0, 1)
  | k + 1 => let p := serQ Y den k; (p.1 + p.2 / den k, p.2 * Y / (k + 1))

theorem serQ_spec (Y : ℚ) (den : ℕ → ℚ) :
    ∀ K : ℕ, ((serQ Y den K).1 : ℝ) = ∑ k ∈ range K, (Y : ℝ) ^ k / (k ! * (den k : ℝ)) ∧
      ((serQ Y den K).2 : ℝ) = (Y : ℝ) ^ K / K !
  | 0 => by simp [serQ]
  | K + 1 => by
    obtain ⟨h1, h2⟩ := serQ_spec Y den K
    simp only [serQ]
    push_cast
    rw [h1, h2, sum_range_succ, Nat.factorial_succ]
    push_cast
    constructor
    · rw [div_div]
    · rw [pow_succ]; field_simp

end Azurite.DLMF
