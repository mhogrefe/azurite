/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Zeros of a function close to a given one (for DLMF §12.11(iii))

`zeros_near`: if `h` has exactly the simple zeros `z₁ > … > z_s` in `[M, 0]`, and `G = κf`, `κ > 0`, with `f` uniformly close to `h` and a Rolle property for `G` with a function `D` close to `h₁`,
`h₁(zᵢ) ≠ 0`, then `G` has exactly `s` zeros in `[M, 0]`, one near each `zᵢ`.
`IsNthZeroDesc f s u`: `u` is the `s`th zero of `f` in descending order.
-/

open Filter Topology Set

namespace Azurite.DLMF

theorem exists_lower_bound {K : Set ℝ} (hK : IsCompact K) {f : ℝ → ℝ} (hf : ContinuousOn f K) (h0 : ∀ y ∈ K, f y ≠ 0) : ∃ η : ℝ, 0 < η ∧ ∀ y ∈ K, η ≤ |f y| := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun y hy => absurd hy (notMem_empty y)⟩
  · obtain ⟨y, hy, hm⟩ := hK.exists_isMinOn hne hf.abs
    exact ⟨|f y|, abs_pos.2 (h0 y hy), fun x hx => hm hx⟩

theorem sign_change_near {h : ℝ → ℝ} {c z d : ℝ} (hc : c ≠ 0) (hd : HasDerivAt h c z) (h0 : h z = 0) (hd0 : 0 < d) : ∃ p q, z - d < p ∧ p < z ∧ z < q ∧ q < z + d ∧ h p * h q < 0 := by
  have h1 := hasDerivAt_iff_tendsto_slope.1 hd
  have h2 : ∀ᶠ y in 𝓝[≠] z, 0 < slope h z y * c := (h1.mul_const c).eventually (lt_mem_nhds (mul_self_pos.2 hc))
  have h3 : ∀ᶠ y in 𝓝[≠] z, |y - z| < d := nhdsWithin_le_nhds ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hd0))
  have h4 := h2.and h3
  obtain ⟨p, ⟨p1, p2⟩, p3⟩ := ((h4.filter_mono (nhdsWithin_mono z (s := Iio z) (t := {z}ᶜ) fun x hx => ne_of_lt hx)).and (self_mem_nhdsWithin (s := Iio z))).exists
  obtain ⟨q, ⟨q1, q2⟩, q3⟩ := ((h4.filter_mono (nhdsWithin_mono z (s := Ioi z) (t := {z}ᶜ) fun x hx => ne_of_gt hx)).and (self_mem_nhdsWithin (s := Ioi z))).exists
  have p3' : p < z := p3
  have q3' : z < q := q3
  refine ⟨p, q, by linarith [(abs_lt.1 p2).1], p3', q3', by linarith [(abs_lt.1 q2).2], ?_⟩
  rw [slope_def_field, h0, sub_zero] at p1 q1
  have e1 : h p * c < 0 := by
    have : h p / (p - z) * c * (p - z) < 0 := mul_neg_of_pos_of_neg p1 (by linarith)
    have e : h p / (p - z) * c * (p - z) = h p * c := by have : p - z ≠ 0 := by linarith
                                                         field_simp
    rwa [e] at this
  have e2 : 0 < h q * c := by
    have : 0 < h q / (q - z) * c * (q - z) := mul_pos q1 (by linarith)
    have e : h q / (q - z) * c * (q - z) = h q * c := by have : q - z ≠ 0 := by linarith
                                                         field_simp
    rwa [e] at this
  have e3 : h p * h q * c ^ 2 < 0 := by nlinarith [mul_neg_of_neg_of_pos e1 e2]
  by_contra h5
  nlinarith [mul_nonneg (not_lt.1 h5) (sq_nonneg c)]

theorem zeros_near {h h₁ : ℝ → ℝ} {M : ℝ} {s : ℕ} {z : ℕ → ℝ} (hc : ContinuousOn h (Icc M 0)) (hc₁ : ContinuousOn h₁ (Icc M 0))
    (hz : ∀ y ∈ Icc M 0, h y = 0 → ∃ i ∈ Finset.Icc 1 s, y = z i) (hzI : ∀ i ∈ Finset.Icc 1 s, z i ∈ Ioo M 0 ∧ h (z i) = 0) (hanti : ∀ i ∈ Finset.Icc 1 s, ∀ j ∈ Finset.Icc 1 s, i < j → z j < z i)
    (hd : ∀ i ∈ Finset.Icc 1 s, ∃ c, c ≠ 0 ∧ HasDerivAt h c (z i)) (hne : ∀ i ∈ Finset.Icc 1 s, h₁ (z i) ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ G f D : ℝ → ℝ, ContinuousOn G (Icc M 0) → (∀ y ∈ Icc M 0, ∃ κ, 0 < κ ∧ G y = κ * f y) → (∀ y ∈ Icc M 0, |f y - h y| < η ∧ |D y - h₁ y| < η) →
      (∀ y ∈ Icc M 0, ∀ y' ∈ Icc M 0, y < y' → G y = 0 → G y' = 0 → ∃ y'' ∈ Ioo y y', D y'' = 0) →
      ∃ w : ℕ → ℝ, (∀ i ∈ Finset.Icc 1 s, w i ∈ Ioo M 0 ∧ |w i - z i| < δ ∧ G (w i) = 0) ∧ (∀ i ∈ Finset.Icc 1 s, ∀ j ∈ Finset.Icc 1 s, i < j → w j < w i) ∧
        ∀ y ∈ Icc M 0, G y = 0 → ∃ i ∈ Finset.Icc 1 s, y = w i := by
  -- the radius `d`
  have hev : ∀ᶠ d in 𝓝[>] (0 : ℝ), d < δ ∧ (∀ i ∈ Finset.Icc 1 s, M < z i - d ∧ z i + d < 0 ∧ ∀ y, |y - z i| ≤ d → h₁ y ≠ 0) ∧ ∀ i ∈ Finset.Icc 1 s, ∀ j ∈ Finset.Icc 1 s, i < j → z j + d < z i - d := by
    have small {a : ℝ} (ha : 0 < a) : ∀ᶠ d in 𝓝[>] (0 : ℝ), d < a := nhdsWithin_le_nhds (gt_mem_nhds ha)
    refine (small hδ).and (((Finset.eventually_all _).2 fun i hi => ?_).and ((Finset.eventually_all _).2 fun i hi => (Finset.eventually_all _).2 fun j hj => ?_))
    · obtain ⟨⟨h1, h2⟩, -⟩ := hzI i hi
      have h3 : ContinuousAt h₁ (z i) := hc₁.continuousAt (Icc_mem_nhds h1 h2)
      obtain ⟨r, hr, h4⟩ := Metric.eventually_nhds_iff.1 (h3.eventually_ne (hne i hi))
      filter_upwards [small (sub_pos.2 h1), small (neg_pos.2 h2), small hr] with d d1 d2 d3
      exact ⟨by linarith, by linarith, fun y hy => h4 (by rw [Real.dist_eq]; linarith)⟩
    · by_cases hij : i < j
      · filter_upwards [small (half_pos (sub_pos.2 (hanti i hi j hj hij)))] with d hd _; linarith
      · exact Eventually.of_forall fun d h => absurd h hij
  obtain ⟨d, ⟨d1, d2, d3⟩, d0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hd0 : 0 < d := d0
  -- sign changes
  have hsc (i : ℕ) : ∃ p q, i ∈ Finset.Icc 1 s → z i - d < p ∧ p < z i ∧ z i < q ∧ q < z i + d ∧ h p * h q < 0 := by
    by_cases hi : i ∈ Finset.Icc 1 s
    · obtain ⟨c, hc0, hcd⟩ := hd i hi
      obtain ⟨p, q, hpq⟩ := sign_change_near hc0 hcd (hzI i hi).2 hd0
      exact ⟨p, q, fun _ => hpq⟩
    · exact ⟨0, 0, fun h => absurd h hi⟩
  choose p q hpq using hsc
  -- lower bounds
  set K := Icc M 0 \ ⋃ i ∈ Finset.Icc 1 s, Ioo (z i - d) (z i + d) with hK
  have hKc : IsCompact K := isCompact_Icc.diff (isOpen_biUnion fun i _ => isOpen_Ioo)
  obtain ⟨η₁, h1, h1'⟩ := exists_lower_bound hKc (hc.mono sdiff_subset) fun y hy h0 => by
    obtain ⟨i, hi, rfl⟩ := hz y hy.1 h0
    exact hy.2 (mem_iUnion₂.2 ⟨i, hi, by constructor <;> linarith⟩)
  set K' := ⋃ i ∈ Finset.Icc 1 s, Icc (z i - d) (z i + d) with hK'
  have hK'c : IsCompact K' := (Finset.Icc 1 s).isCompact_biUnion fun i _ => isCompact_Icc
  have hK's : K' ⊆ Icc M 0 := iUnion₂_subset fun i hi => Icc_subset_Icc (d2 i hi).1.le (d2 i hi).2.1.le
  obtain ⟨η₂, h2, h2'⟩ := exists_lower_bound hK'c (hc₁.mono hK's) fun y hy => by
    obtain ⟨i, hi, hy⟩ := mem_iUnion₂.1 hy
    exact (d2 i hi).2.2 y (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  set K'' := (Finset.Icc 1 s).image p ∪ (Finset.Icc 1 s).image q with hK''
  have hmemI (i : ℕ) (hi : i ∈ Finset.Icc 1 s) : p i ∈ Icc M 0 ∧ q i ∈ Icc M 0 := by
    obtain ⟨a1, a2, a3, a4, -⟩ := hpq i hi
    obtain ⟨b1, b2, -⟩ := d2 i hi
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨η₃, h3, h3'⟩ := exists_lower_bound (K := (K'' : Set ℝ)) K''.finite_toSet.isCompact (f := h) (K''.finite_toSet.continuousOn h) fun y hy h0 => by
    rw [Finset.mem_coe, hK'', Finset.mem_union, Finset.mem_image, Finset.mem_image] at hy
    rcases hy with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · have := (hpq i hi).2.2.2.2; rw [h0, zero_mul] at this; exact lt_irrefl _ this
    · have := (hpq i hi).2.2.2.2; rw [h0, mul_zero] at this; exact lt_irrefl _ this
  refine ⟨min η₁ (min η₂ η₃), lt_min h1 (lt_min h2 h3), fun G f D hG hκ hfD hR => ?_⟩
  have e1 {y : ℝ} (hy : y ∈ Icc M 0) : |f y - h y| < η₁ ∧ |f y - h y| < η₃ ∧ |D y - h₁ y| < η₂ :=
    ⟨(hfD y hy).1.trans_le (min_le_left _ _), (hfD y hy).1.trans_le ((min_le_right _ _).trans (min_le_right _ _)), (hfD y hy).2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have ne_of {u v η : ℝ} (h1 : |u - v| < η) (h2 : η ≤ |v|) : 0 < u * v := by
    rcases abs_cases v with ⟨hv, hv'⟩ | ⟨hv, hv'⟩ <;> rw [hv] at h2 <;> obtain ⟨a1, a2⟩ := abs_lt.1 h1
    · have hη : 0 < η := (abs_nonneg _).trans_lt h1
      exact mul_pos (by linarith) (by linarith)
    · have hη : 0 < η := (abs_nonneg _).trans_lt h1
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hw (i : ℕ) : ∃ w, i ∈ Finset.Icc 1 s → w ∈ Ioo (z i - d) (z i + d) ∧ G w = 0 := by
    by_cases hi : i ∈ Finset.Icc 1 s
    · obtain ⟨a1, a2, a3, a4, a5⟩ := hpq i hi
      obtain ⟨m1, m2⟩ := hmemI i hi
      have s1 := ne_of (e1 m1).2.1 (h3' (p i) (by simp only [hK'', Finset.coe_union, Finset.coe_image]; exact Or.inl ⟨i, hi, rfl⟩))
      have s2 := ne_of (e1 m2).2.1 (h3' (q i) (by simp only [hK'', Finset.coe_union, Finset.coe_image]; exact Or.inr ⟨i, hi, rfl⟩))
      obtain ⟨κ₁, k1, g1⟩ := hκ _ m1
      obtain ⟨κ₂, k2, g2⟩ := hκ _ m2
      have hsub : Icc (p i) (q i) ⊆ Icc M 0 := Icc_subset_Icc m1.1 m2.2
      have hsign : G (p i) * G (q i) < 0 := by
        have h5 : 0 < (f (p i) * h (p i)) * (f (q i) * h (q i)) := mul_pos s1 s2
        have h6 : f (p i) * f (q i) < 0 := by
          by_contra h7
          have := mul_nonpos_of_nonneg_of_nonpos (not_lt.1 h7) a5.le
          nlinarith
        rw [g1, g2, show κ₁ * f (p i) * (κ₂ * f (q i)) = κ₁ * κ₂ * (f (p i) * f (q i)) by ring]
        exact mul_neg_of_pos_of_neg (mul_pos k1 k2) h6
      have hle : p i ≤ q i := by linarith
      obtain ⟨w, hw, hw0⟩ : ∃ w ∈ Icc (p i) (q i), G w = 0 := by
        rcases mul_neg_iff.1 hsign with ⟨g3, g4⟩ | ⟨g3, g4⟩
        · exact intermediate_value_Icc' hle (hG.mono hsub) ⟨g4.le, g3.le⟩
        · exact intermediate_value_Icc hle (hG.mono hsub) ⟨g3.le, g4.le⟩
      exact ⟨w, fun _ => ⟨⟨by linarith [hw.1], by linarith [hw.2]⟩, hw0⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose w hw using hw
  refine ⟨w, fun i hi => ?_, fun i hi j hj hij => ?_, fun y hy h0 => ?_⟩
  · obtain ⟨⟨a1, a2⟩, a3⟩ := hw i hi
    obtain ⟨b1, b2, -⟩ := d2 i hi
    exact ⟨⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩, a3⟩
  · linarith [(hw i hi).1.1, (hw j hj).1.2, d3 i hi j hj hij]
  · obtain ⟨κ, k1, k2⟩ := hκ y hy
    have hf0 : f y = 0 := by rw [k2] at h0; exact (mul_eq_zero.1 h0).resolve_left k1.ne'
    by_cases hyK : y ∈ K
    · have := ne_of (e1 hy).1 (h1' y hyK); rw [hf0, zero_mul] at this; exact absurd this (lt_irrefl _)
    · have h5 : y ∈ ⋃ i ∈ Finset.Icc 1 s, Ioo (z i - d) (z i + d) := by by_contra h6; exact hyK ⟨hy, h6⟩
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 h5
      obtain ⟨hwi, hwi0⟩ := hw i hi
      have hwI : w i ∈ Icc M 0 := ⟨by linarith [hwi.1, (d2 i hi).1], by linarith [hwi.2, (d2 i hi).2.1]⟩
      refine ⟨i, hi, ?_⟩
      have noR (u v : ℝ) (hu : u ∈ Ioo (z i - d) (z i + d)) (hv : v ∈ Ioo (z i - d) (z i + d)) (huI : u ∈ Icc M 0) (hvI : v ∈ Icc M 0) (huv : u < v) (gu : G u = 0) (gv : G v = 0) : False := by
        obtain ⟨x, hx, hx0⟩ := hR u huI v hvI huv gu gv
        have hxI : x ∈ Icc M 0 := ⟨by linarith [hx.1, huI.1], by linarith [hx.2, hvI.2]⟩
        have hxK : x ∈ K' := mem_iUnion₂.2 ⟨i, hi, by linarith [hx.1, hu.1], by linarith [hx.2, hv.2]⟩
        have := ne_of (e1 hxI).2.2 (h2' x hxK); rw [hx0, zero_mul] at this; exact lt_irrefl _ this
      rcases lt_trichotomy y (w i) with h7 | h7 | h7
      · exact (noR _ _ hyi hwi hy hwI h7 h0 hwi0).elim
      · exact h7
      · exact (noR _ _ hwi hyi hwI hy h7 hwi0 h0).elim

/-- `u` is the `s`th zero of `f`, counted in descending order. -/
def IsNthZeroDesc (f : ℝ → ℝ) (s : ℕ) (u : ℝ) : Prop := 1 ≤ s ∧ f u = 0 ∧ {x | u < x ∧ f x = 0}.Finite ∧ {x | u < x ∧ f x = 0}.ncard = s - 1

/-- If the zeros of `f` in `[x₀, ∞)` are exactly `v₁ > … > v_s`, `s ≥ 1`, then `v_s` is the `s`th zero in descending order, and the only one. -/
theorem isNthZeroDesc_iff {f : ℝ → ℝ} {s : ℕ} (hs : 1 ≤ s) {v : ℕ → ℝ} {x₀ : ℝ} (hv : ∀ i ∈ Finset.Icc 1 s, x₀ ≤ v i ∧ f (v i) = 0) (hanti : ∀ i ∈ Finset.Icc 1 s, ∀ j ∈ Finset.Icc 1 s, i < j → v j < v i)
    (hall : ∀ x, x₀ ≤ x → f x = 0 → ∃ i ∈ Finset.Icc 1 s, x = v i) (u : ℝ) : IsNthZeroDesc f s u ↔ u = v s := by
  have hinj : InjOn v (Finset.Icc 1 s) := fun i hi j hj hij => by
    rcases lt_trichotomy i j with h | h | h
    · have := hanti i hi j hj h; linarith
    · exact h
    · have := hanti j hj i hi h; linarith
  have habove (j : ℕ) (hj : j ∈ Finset.Icc 1 s) : {x | v j < x ∧ f x = 0} = ((Finset.Icc 1 (j - 1)).image v : Finset ℝ) := by
    have hj' := Finset.mem_Icc.1 hj
    ext x
    rw [Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨i, hi, rfl⟩ := hall x ((hv j hj).1.trans h1.le) h2
      have hi' := Finset.mem_Icc.1 hi
      refine ⟨i, Finset.mem_Icc.2 ⟨hi'.1, ?_⟩, rfl⟩
      by_contra h3
      rcases (show j ≤ i by omega).eq_or_lt with rfl | h4
      · exact lt_irrefl _ h1
      · have := hanti j hj i hi h4; linarith
    · rintro ⟨i, hi, rfl⟩
      have hi' := Finset.mem_Icc.1 hi
      have hi2 : i ∈ Finset.Icc 1 s := Finset.mem_Icc.2 ⟨hi'.1, by omega⟩
      exact ⟨hanti i hi2 j hj (by omega), (hv i hi2).2⟩
  have hcard (j : ℕ) (hj : j ∈ Finset.Icc 1 s) : {x | v j < x ∧ f x = 0}.ncard = j - 1 := by
    rw [habove j hj, ncard_coe_finset, Finset.card_image_of_injOn, Nat.card_Icc]
    · omega
    · exact hinj.mono fun i hi => by
        have := Finset.mem_Icc.1 (Finset.mem_coe.1 hi); have := Finset.mem_Icc.1 hj
        exact Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have hsm : s ∈ Finset.Icc 1 s := Finset.mem_Icc.2 ⟨hs, le_rfl⟩
  constructor
  · rintro ⟨-, h1, h2, h3⟩
    rcases le_or_gt x₀ u with h | h
    · obtain ⟨j, hj, rfl⟩ := hall u h h1
      have hj' := Finset.mem_Icc.1 hj
      rw [hcard j hj] at h3
      rw [show j = s by omega]
    · have h4 : (((Finset.Icc 1 s).image v : Finset ℝ) : Set ℝ) ⊆ {x | u < x ∧ f x = 0} := fun x hx => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
        exact ⟨h.trans_le (hv i hi).1, (hv i hi).2⟩
      have h5 := ncard_le_ncard h4 h2
      rw [h3, ncard_coe_finset, Finset.card_image_of_injOn hinj, Nat.card_Icc] at h5
      omega
  · rintro rfl
    exact ⟨hs, (hv s hsm).2, by rw [habove s hsm]; exact Finset.finite_toSet _, hcard s hsm⟩

end Azurite.DLMF
