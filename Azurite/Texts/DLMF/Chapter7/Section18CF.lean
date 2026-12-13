/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section18

@[expose] public section

/-!
# §7.18(iv): the continued fraction 7.18.13

**Method.**
* `1/(z + (1/2)/(z + 1/(z + (3/2)/(z + ⋯))))` is the J-fraction of 7.9.3 at `ζ = iz`, so it
  converges to `√π e^{z²} erfc z` for `ℜz > 0` (`hsCF_tendsto`).
* For fractions `a₁/(z + a₂/(z + ⋯))` with `aₖ ≥ 0` and `ℜz > 0`, every tail of a convergent stays
  in the closed right half-plane. The outer `m` levels are invertible Möbius maps, so convergence
  of the whole fraction forces convergence of its tails to the exact tail values
  (`cfZ_tendsto_inner`).
* The exact tails of the erfc fraction are `m iᵐerfc(z)/iᵐ⁻¹erfc(z)`, by 7.18.7.
* A lower bound on tail convergents gives `iᵐerfc(z) ≠ 0` for `ℜz > 0` by induction
  (`ierfc_ne_zero`). The fraction of 7.18.13 is a rescaled tail.
-/

open Complex Filter Topology
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Fractions with constant partial denominators -/

/-- The partial denominators `b₀ = 0`, `bₖ = z`. -/
def cfZ (z : ℂ) (k : ℕ) : ℂ := if k = 0 then 0 else z

/-- The tail sequence `(0, a_{m+1}, a_{m+2}, …)`. -/
def cfTail {K : Type*} [Zero K] (a : ℕ → K) (m k : ℕ) : K := if k = 0 then 0 else a (m + k)

theorem cfTail_cfZ (z : ℂ) (m : ℕ) : cfTail (cfZ z) m = cfZ z := by
  funext k; by_cases hk : k = 0 <;> simp [cfTail, cfZ, hk]

/-- Splitting `C_{m+K}(w)` into the outer `m` levels and a tail. -/
theorem cfw_add {K : Type*} [Field K] (a b : ℕ → K) (m : ℕ) : ∀ N w,
    cfw a b (m + N) w = cfw a b m (cfw (cfTail a m) (cfTail b m) N w) := by
  intro N
  induction N with
  | zero => intro w; simp [cfw, cfTail]
  | succ N ih =>
    intro w
    rw [show m + (N + 1) = (m + N) + 1 by ring]
    change cfw a b (m + N) (a (m + N + 1) / (b (m + N + 1) + w)) = _
    rw [ih]
    rfl

theorem re_div_nonneg_of_real {a w : ℂ} (ha : a.im = 0 ∧ 0 ≤ a.re) (hw : 0 < w.re) :
    0 ≤ (a / w).re := by
  rw [Complex.div_re, ha.1, zero_mul, zero_div, add_zero]
  have : 0 < normSq w := normSq_pos.2 fun h => by rw [h, zero_re] at hw; exact lt_irrefl _ hw
  exact div_nonneg (mul_nonneg ha.2 hw.le) this.le

/-- No zero denominators, values in the closed right half-plane, and the outer form
`a₁/(z + u)` with `ℜu ≥ 0`. -/
theorem cfZ_props {a : ℕ → ℂ} {z : ℂ} (hz : 0 < z.re) (ha : ∀ k, (a k).im = 0 ∧ 0 ≤ (a k).re) :
    ∀ N w, 0 ≤ w.re → CfNonzero a (cfZ z) N w ∧ 0 ≤ (cfw a (cfZ z) N w).re ∧
      (1 ≤ N → ∃ u, 0 ≤ u.re ∧ cfw a (cfZ z) N w = a 1 / (z + u)) := by
  intro N
  induction N with
  | zero => intro w hw; exact ⟨trivial, by simpa [cfw, cfZ] using hw, fun h => absurd h (by omega)⟩
  | succ N ih =>
    intro w hw
    have hb : cfZ z (N + 1) = z := by simp [cfZ]
    have hzw : 0 < (z + w).re := by rw [add_re]; linarith
    have hw' : 0 ≤ (a (N + 1) / (z + w)).re := re_div_nonneg_of_real (ha _) hzw
    obtain ⟨h1, h2, h3⟩ := ih _ hw'
    have hne : z + w ≠ 0 := fun h => by rw [h, zero_re] at hzw; exact lt_irrefl _ hzw
    have hcfw : cfw a (cfZ z) (N + 1) w = cfw a (cfZ z) N (a (N + 1) / (z + w)) := by
      change cfw a (cfZ z) N (a (N + 1) / (cfZ z (N + 1) + w)) = _; rw [hb]
    refine ⟨⟨by rw [hb]; exact hne, by rw [hb]; exact h1⟩, by rw [hcfw]; exact h2, fun _ => ?_⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact ⟨w, hw, by rw [hcfw]; simp [cfw, cfZ]⟩
    · rw [hcfw]; exact h3 hN

theorem norm_div_add_le {a z u : ℂ} (hz : 0 < z.re) (hu : 0 ≤ u.re) :
    ‖a / (z + u)‖ ≤ ‖a‖ / z.re := by
  rw [norm_div]
  have h : z.re ≤ ‖z + u‖ := by
    calc z.re ≤ (z + u).re := by rw [add_re]; linarith
      _ ≤ ‖z + u‖ := Complex.re_le_norm _
  exact div_le_div_of_nonneg_left (norm_nonneg _) hz h

/-- A lower bound for the convergents: `|Cₙ| ≥ |a₁|/(|z| + |a₂|/ℜz)`, `n ≥ 1`. -/
theorem cfZ_conv_lower {a : ℕ → ℂ} {z : ℂ} (hz : 0 < z.re)
    (ha : ∀ k, (a k).im = 0 ∧ 0 ≤ (a k).re) {N : ℕ} (hN : 1 ≤ N) :
    ‖a 1‖ / (‖z‖ + ‖a 2‖ / z.re) ≤ ‖cfw a (cfZ z) N 0‖ := by
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le hz (Complex.re_le_norm z)
  have hq : 0 ≤ ‖a 2‖ / z.re := div_nonneg (norm_nonneg _) hz.le
  obtain ⟨K, rfl⟩ : ∃ K, N = 1 + K := ⟨N - 1, by omega⟩
  rw [cfw_add, cfTail_cfZ]
  set v := cfw (cfTail a 1) (cfZ z) K 0 with hv
  have hval : cfw a (cfZ z) 1 v = a 1 / (z + v) := by simp [cfw, cfZ]
  have hav : ∀ k, (cfTail a 1 k).im = 0 ∧ 0 ≤ (cfTail a 1 k).re := by
    intro k; by_cases hk : k = 0
    · simp [cfTail, hk]
    · simp only [cfTail, hk, ↓reduceIte]; exact ha _
  have hvb : ‖v‖ ≤ ‖a 2‖ / z.re := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp [hv, cfw, cfZ, hq]
    · obtain ⟨u, hu, he⟩ := (cfZ_props hz hav K 0 le_rfl).2.2 hK
      rw [hv, he]
      simpa [cfTail] using norm_div_add_le (a := a 2) hz hu
  rw [hval, norm_div]
  refine div_le_div_of_nonneg_left (norm_nonneg _) (by
    rcases eq_or_ne (z + v) 0 with h | h
    · exfalso
      have hre := (cfZ_props hz hav K 0 le_rfl).2.1
      have : (z + v).re = 0 := by rw [h, zero_re]
      rw [add_re] at this; linarith
    · exact norm_pos_iff.2 h) ?_
  calc ‖z + v‖ ≤ ‖z‖ + ‖v‖ := norm_add_le _ _
    _ ≤ ‖z‖ + ‖a 2‖ / z.re := by gcongr

/-- Convergence of the whole fraction forces convergence of the tails: if the outer `m` levels
applied to `g K` (in the closed right half-plane) tend to their value at `f`, then `g K → f`. -/
theorem cfZ_tendsto_inner {a : ℕ → ℂ} {z : ℂ} (hz : 0 < z.re)
    (ha : ∀ k, (a k).im = 0 ∧ 0 ≤ (a k).re) (ha0 : ∀ k ≥ 1, a k ≠ 0) :
    ∀ m (g : ℕ → ℂ) (f : ℂ), (∀ K, 0 ≤ (g K).re) → CfNonzero a (cfZ z) m f →
      Tendsto (fun K => cfw a (cfZ z) m (g K)) atTop (𝓝 (cfw a (cfZ z) m f)) →
        Tendsto g atTop (𝓝 f) := by
  intro m
  induction m with
  | zero => intro g f _ _ h; simpa [cfw, cfZ] using h
  | succ m ih =>
    intro g f hg hf h
    have hb : cfZ z (m + 1) = z := by simp [cfZ]
    obtain ⟨hf1, hf2⟩ := hf
    rw [hb] at hf1 hf2
    have hφ : Tendsto (fun K => a (m + 1) / (z + g K)) atTop (𝓝 (a (m + 1) / (z + f))) := by
      refine ih _ _ (fun K => re_div_nonneg_of_real (ha _) ?_) hf2 ?_
      · rw [add_re]; linarith [hg K]
      · simpa [cfw, hb] using h
    have ham := ha0 (m + 1) (by omega)
    have hφ0 : a (m + 1) / (z + f) ≠ 0 := div_ne_zero ham hf1
    have hlim := (tendsto_const_nhds (x := a (m + 1))).div hφ hφ0 |>.sub_const z
    have hval : a (m + 1) / (a (m + 1) / (z + f)) - z = f := by field_simp; ring
    rw [hval] at hlim
    refine hlim.congr fun K => ?_
    have hzg : z + g K ≠ 0 := fun h0 => by
      have := congrArg re h0; rw [add_re, zero_re] at this; linarith [hg K]
    simp only [Pi.div_apply]
    field_simp
    ring

/-- Rescaling the first partial numerator rescales every convergent. -/
theorem cfw_scale_first {a a' b : ℕ → ℂ} (c : ℂ) (h1 : a' 1 = c * a 1)
    (h2 : ∀ k ≥ 2, a' k = a k) (hb : b 0 = 0) :
    ∀ N, 1 ≤ N → ∀ w, cfw a' b N w = c * cfw a b N w := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => intro w; simp [cfw, hb, h1]; ring
  | succ N hN ih =>
    intro w
    change cfw a' b N (a' (N + 1) / (b (N + 1) + w)) = c * cfw a b N (a (N + 1) / (b (N + 1) + w))
    rw [h2 (N + 1) (by omega)]
    exact ih _

/-! ### The fraction `1/(z + (1/2)/(z + 1/(z + ⋯)))` -/

/-- Its partial numerators: `a₁ = 1`, `aₖ = (k − 1)/2`. -/
noncomputable def hsA (k : ℕ) : ℂ := if k = 0 then 0 else if k = 1 then 1 else ((k : ℂ) - 1) / 2

theorem hsA_real (k : ℕ) : (hsA k).im = 0 ∧ 0 ≤ (hsA k).re := by
  unfold hsA
  split_ifs with h0 h1
  · simp
  · simp
  · refine ⟨by simp, ?_⟩
    have : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    simp; linarith

theorem hsA_ne_zero {k : ℕ} (hk : 1 ≤ k) : hsA k ≠ 0 := by
  unfold hsA
  split_ifs with h0 h1
  · omega
  · norm_num
  · refine div_ne_zero ?_ two_ne_zero
    rw [sub_ne_zero]; exact_mod_cast (by omega : k ≠ 1)

/-- The J-fraction of 7.9.3 at `iz` is `−i` times this fraction. -/
theorem wCF_eq_hsCF (z : ℂ) : ∀ N, 1 ≤ N → ∀ w,
    cfw wCFa (wCFb (I * z)) N (I * w) = -I * cfw hsA (cfZ z) N w := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    intro w
    simp only [cfw, wCFa, wCFb, hsA, cfZ]
    simp only [one_ne_zero, ↓reduceIte, Complex.ofReal_one, zero_add]
    rw [← mul_add]
    rcases eq_or_ne (z + w) 0 with h | h
    · simp [h]
    · field_simp; rw [I_sq]; ring
  | succ N hN ih =>
    intro w
    change cfw wCFa (wCFb (I * z)) N (wCFa (N + 1) / (wCFb (I * z) (N + 1) + I * w)) =
      -I * cfw hsA (cfZ z) N (hsA (N + 1) / (cfZ z (N + 1) + w))
    have hA : wCFa (N + 1) / (wCFb (I * z) (N + 1) + I * w) =
        I * (hsA (N + 1) / (cfZ z (N + 1) + w)) := by
      simp only [wCFa, wCFb, hsA, cfZ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        show N + 1 ≠ 1 by omega]
      rw [← mul_add]
      push_cast
      rcases eq_or_ne (z + w) 0 with h | h
      · simp [h]
      · field_simp; rw [I_sq]; ring
    rw [hA, ih]

/-- The value `√π e^{z²} erfc z` of `1/(z + (1/2)/(z + 1/(z + ⋯)))`, `ℜz > 0`. -/
theorem hsCF_tendsto {z : ℂ} (hz : 0 < z.re) :
    Tendsto (cfConv hsA (cfZ z)) atTop (𝓝 (√π * cexp (z ^ 2) * erfc z)) := by
  have hiz : 0 < (I * z).im := by simpa using hz
  have h := (dlmf_7_9_3 hiz).2
  unfold CfConverges at h
  have h' := h.const_mul I
  have hval : I * (√π / I * faddeeva (I * z)) = √π * cexp (z ^ 2) * erfc z := by
    rw [faddeeva_I_mul]; field_simp
  rw [hval] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have := wCF_eq_hsCF z N hN 0
  simp only [mul_zero] at this
  rw [cfConv, cfConv, this, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]

theorem cfTail_real {a : ℕ → ℂ} (ha : ∀ k, (a k).im = 0 ∧ 0 ≤ (a k).re) (m : ℕ) :
    ∀ k, (cfTail a m k).im = 0 ∧ 0 ≤ (cfTail a m k).re := by
  intro k; by_cases hk : k = 0
  · simp [cfTail, hk]
  · simp only [cfTail, hk, ↓reduceIte]; exact ha _

/-! ### Exact tails and nonvanishing -/

/-- `iᵐerfc(z)/iᵐ⁻¹erfc(z)`. -/
noncomputable def ierfcRatio (m : ℕ) (z : ℂ) : ℂ := ierfc m z / ierfc ((m : ℤ) - 1) z

theorem ierfc_neg_one_ne_zero (z : ℂ) : ierfc (-1) z ≠ 0 := by
  rw [dlmf_7_18_1_neg]
  exact mul_ne_zero (div_ne_zero two_ne_zero sqrt_pi_ne_zero) (Complex.exp_ne_zero _)

/-- The exact tails of `1/(z + (1/2)/(z + 1/(z + ⋯)))`: `C_m(m iᵐerfc/iᵐ⁻¹erfc) = √π e^{z²} erfc z`
as long as `i⁰erfc, …, iᵐ⁻¹erfc` do not vanish. -/
theorem hsCF_exact (z : ℂ) : ∀ m : ℕ, 1 ≤ m → (∀ j : ℕ, j < m → ierfc j z ≠ 0) →
    CfNonzero hsA (cfZ z) m (m * ierfcRatio m z) ∧
      cfw hsA (cfZ z) m (m * ierfcRatio m z) = √π * cexp (z ^ 2) * erfc z := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro hne
    have h0 : ierfc 0 z ≠ 0 := by simpa using hne 0 (by omega)
    have hm1 := ierfc_neg_one_ne_zero z
    have hr := ierfc_rec (n := 1) le_rfl z
    norm_num at hr
    have hw : z + 1 * ierfcRatio 1 z = 1 / 2 * ierfc (-1) z / ierfc 0 z := by
      rw [ierfcRatio, show ((1 : ℕ) : ℤ) - 1 = 0 by norm_num]
      simp only [Nat.cast_one, one_mul]
      field_simp
      linear_combination 2 * hr
    have hw0 : z + 1 * ierfcRatio 1 z ≠ 0 := by
      rw [hw]
      exact div_ne_zero (mul_ne_zero (by norm_num) hm1) h0
    have hb : cfZ z 1 = z := by simp [cfZ]
    refine ⟨⟨by rw [hb]; push_cast; exact hw0, trivial⟩, ?_⟩
    change cfZ z 0 + hsA 1 / (cfZ z 1 + _) = _
    rw [hb, show cfZ z 0 = 0 by simp [cfZ], show hsA 1 = 1 by simp [hsA], zero_add]
    push_cast
    rw [hw, dlmf_7_18_1_neg, ← dlmf_7_18_1_zero z]
    have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
    rw [Complex.exp_neg]
    field_simp
  | succ m hm ih =>
    intro hne
    obtain ⟨h1, h2⟩ := ih fun j hj => hne j (by omega)
    have him := hne m (by omega)
    have him1 : ierfc ((m : ℤ) - 1) z ≠ 0 := by
      rw [show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by omega]; exact hne (m - 1) (by omega)
    have hr := ierfc_rec (n := (m : ℤ) + 1) (by omega) z
    rw [show (m : ℤ) + 1 - 1 = m by ring, show (m : ℤ) + 1 - 2 = (m : ℤ) - 1 by ring] at hr
    have hw : z + ((m + 1 : ℕ) : ℂ) * ierfcRatio (m + 1) z = 1 / 2 * ierfc ((m : ℤ) - 1) z /
        ierfc m z := by
      rw [ierfcRatio, show ((m + 1 : ℕ) : ℤ) - 1 = m by push_cast; ring,
        show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring]
      push_cast at hr ⊢
      field_simp
      linear_combination 2 * hr
    have hw0 : z + ((m + 1 : ℕ) : ℂ) * ierfcRatio (m + 1) z ≠ 0 := by
      rw [hw]; exact div_ne_zero (mul_ne_zero (by norm_num) him1) him
    have hb : cfZ z (m + 1) = z := by simp [cfZ]
    have hA : hsA (m + 1) = (m : ℂ) / 2 := by
      simp only [hsA, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        show m + 1 ≠ 1 by omega]
      push_cast; ring
    have hstep : hsA (m + 1) / (cfZ z (m + 1) + ((m + 1 : ℕ) : ℂ) * ierfcRatio (m + 1) z) =
        m * ierfcRatio m z := by
      rw [hb, hw, hA, ierfcRatio]
      field_simp
    refine ⟨⟨by rw [hb]; exact hw0, by rw [hstep]; exact h1⟩, ?_⟩
    change cfw hsA (cfZ z) m (hsA (m + 1) / (cfZ z (m + 1) + _)) = _
    rw [hstep, h2]

/-- The tails of `1/(z + (1/2)/(z + 1/(z + ⋯)))` converge to the exact tails. -/
theorem hsCF_tail_tendsto {z : ℂ} (hz : 0 < z.re) {L : ℕ} (hL : 1 ≤ L)
    (hne : ∀ j : ℕ, j < L → ierfc j z ≠ 0) :
    Tendsto (fun K => cfw (cfTail hsA L) (cfZ z) K 0) atTop (𝓝 (L * ierfcRatio L z)) := by
  obtain ⟨hnz, hval⟩ := hsCF_exact z L hL hne
  have h2 := (tendsto_add_atTop_iff_nat L).2 (hsCF_tendsto hz)
  refine cfZ_tendsto_inner hz hsA_real (fun k hk => hsA_ne_zero hk) L _ _
    (fun K => (cfZ_props hz (cfTail_real hsA_real L) K 0 le_rfl).2.1) hnz ?_
  rw [hval]
  refine h2.congr fun K => ?_
  rw [cfConv, add_comm, cfw_add, cfTail_cfZ]

/-- `iⁿerfc(z) ≠ 0` for `ℜz > 0`, `n ≥ −1`. -/
theorem ierfc_ne_zero {z : ℂ} (hz : 0 < z.re) {n : ℤ} (hn : -1 ≤ n) : ierfc n z ≠ 0 := by
  suffices h : ∀ m : ℕ, ∀ j : ℕ, j ≤ m → ierfc j z ≠ 0 by
    rcases (by omega : n = -1 ∨ 0 ≤ n) with rfl | h0
    · exact ierfc_neg_one_ne_zero z
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      exact h m m le_rfl
  intro m
  induction m with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    rw [show ((0 : ℕ) : ℤ) = 0 by rfl, dlmf_7_18_1_zero]
    exact erfc_ne_zero (Or.inl hz.le)
  | succ m ih =>
    intro j hj
    rcases (by omega : j ≤ m ∨ j = m + 1) with hj | rfl
    · exact ih j hj
    · intro h0
      set L := m + 1 with hLdef
      have hlim := hsCF_tail_tendsto hz (L := L) (by omega) fun j hj => ih j (by omega)
      have hpos : 0 < ‖cfTail hsA L 1‖ / (‖z‖ + ‖cfTail hsA L 2‖ / z.re) := by
        have h1 : cfTail hsA L 1 ≠ 0 := by
          simp only [cfTail, one_ne_zero, ↓reduceIte]; exact hsA_ne_zero (by omega)
        have hz0 : 0 < ‖z‖ := lt_of_lt_of_le hz (Complex.re_le_norm z)
        have : 0 ≤ ‖cfTail hsA L 2‖ / z.re := div_nonneg (norm_nonneg _) hz.le
        exact div_pos (norm_pos_iff.2 h1) (by linarith)
      have hge := ge_of_tendsto hlim.norm (by
        filter_upwards [eventually_ge_atTop 1] with K hK
        exact cfZ_conv_lower hz (cfTail_real hsA_real L) hK)
      rw [ierfcRatio, h0, zero_div, mul_zero, norm_zero] at hge
      linarith

/-! ### 7.18.13 -/

/-- The partial numerators of 7.18.13: `a₁ = 1/2`, `aₖ = (n + k − 1)/2` for `k ≥ 2`. -/
noncomputable def ierfcCFa (n k : ℕ) : ℂ :=
  if k = 0 then 0 else if k = 1 then 1 / 2 else ((n : ℂ) + k - 1) / 2

theorem ierfcCFa_real (n k : ℕ) : (ierfcCFa n k).im = 0 ∧ 0 ≤ (ierfcCFa n k).re := by
  unfold ierfcCFa
  split_ifs with h0 h1
  · simp
  · norm_num
  · refine ⟨by simp, ?_⟩
    have : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp; linarith

/-- **DLMF 7.18.13**: for `ℜz > 0`,
`iⁿerfc(z)/iⁿ⁻¹erfc(z) = (1/2)/(z + ((n+1)/2)/(z + ((n+2)/2)/(z + ⋯)))`, `n = 0, 1, 2, …`: no
zero denominator occurs and the continued fraction converges to the ratio. -/
theorem dlmf_7_18_13 (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    (∀ N, CfNonzero (ierfcCFa n) (cfZ z) N 0) ∧
      CfConverges (ierfcCFa n) (cfZ z) (ierfc n z / ierfc ((n : ℤ) - 1) z) := by
  refine ⟨fun N => (cfZ_props hz (ierfcCFa_real n) N 0 le_rfl).1, ?_⟩
  unfold CfConverges
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsc := cfw_scale_first (a' := ierfcCFa 0) (a := hsA) (b := cfZ z) (1 / 2)
      (by simp [ierfcCFa, hsA]) (fun k hk => by
        simp only [ierfcCFa, hsA, show k ≠ 0 by omega, show k ≠ 1 by omega, ↓reduceIte]
        push_cast; ring) (by simp [cfZ])
    have hval : 1 / 2 * (√π * cexp (z ^ 2) * erfc z) = ierfc ((0 : ℕ) : ℤ) z /
        ierfc (((0 : ℕ) : ℤ) - 1) z := by
      rw [show ((0 : ℕ) : ℤ) - 1 = -1 by norm_num, dlmf_7_18_1_neg, show ((0 : ℕ) : ℤ) = 0 by rfl,
        dlmf_7_18_1_zero]
      have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
      have he : cexp (z ^ 2) * cexp (-z ^ 2) = 1 := by rw [← Complex.exp_add]; simp
      field_simp
      linear_combination erfc z * he
    rw [← hval]
    refine ((hsCF_tendsto hz).const_mul (1 / 2)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [cfConv, cfConv, hsc N hN]
  · have hsc := cfw_scale_first (a' := ierfcCFa n) (a := cfTail hsA n) (b := cfZ z) (1 / n)
      (by
        simp only [ierfcCFa, cfTail, hsA, one_ne_zero, ↓reduceIte, Nat.add_eq_zero_iff,
          and_false, show n + 1 ≠ 1 by omega]
        have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
        push_cast; field_simp; ring)
      (fun k hk => by
        simp only [ierfcCFa, cfTail, hsA, show k ≠ 0 by omega, show k ≠ 1 by omega, ↓reduceIte,
          show n + k ≠ 0 by omega, show n + k ≠ 1 by omega]
        push_cast; ring) (by simp [cfZ])
    have hlim := hsCF_tail_tendsto hz (L := n) hn fun j _ => ierfc_ne_zero hz (by omega)
    have hval : 1 / (n : ℂ) * (n * ierfcRatio n z) = ierfc n z / ierfc ((n : ℤ) - 1) z := by
      have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [ierfcRatio]; field_simp
    rw [← hval]
    refine (hlim.const_mul (1 / (n : ℂ))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [cfConv, hsc N hN]

end Azurite.DLMF
