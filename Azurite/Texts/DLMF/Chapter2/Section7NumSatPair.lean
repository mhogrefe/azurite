/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# DLMF §2.7(iv): numerically satisfactory pairs, with derivatives

DLMF calls a pair of solutions numerically satisfactory near a singularity when the general solution can be computed from it without severe
cancellation: if there is a recessive solution, it belongs to the pair. The test used here for the tables of Chapter 10: `u`, `v` are the
vectors `(w, w′)` of the two solutions, suitably scaled, and for every fixed `(A, B) ≠ (0, 0)` the sum `Au + Bv` keeps a fixed proportion of
`‖Au‖ + ‖Bv‖` (`NumSat`). With the derivatives included, the zeros of `Aw₁ + Bw₂` do not count as cancellation.
-/

open Filter Topology

namespace Azurite.DLMF

variable {α : Type*} {l l' : Filter α} {u v : α → ℂ × ℂ}

/-- No severe cancellation in `Au + Bv` along `l`, for each `(A, B) ≠ (0, 0)`. -/
def NumSat (l : Filter α) (u v : α → ℂ × ℂ) : Prop :=
  ∀ A B : ℂ, A ≠ 0 ∨ B ≠ 0 → ∃ c > 0, ∀ᶠ x in l, c * (‖A • u x‖ + ‖B • v x‖) ≤ ‖A • u x + B • v x‖

theorem NumSat.symm (h : NumSat l u v) : NumSat l v u := fun A B hAB => by
  obtain ⟨c, hc, he⟩ := h B A hAB.symm
  exact ⟨c, hc, he.mono fun x hx => by rwa [add_comm ‖_‖, add_comm (A • v x)]⟩

theorem NumSat.mono (h : NumSat l u v) (hl : l' ≤ l) : NumSat l' u v := fun A B hAB => by
  obtain ⟨c, hc, he⟩ := h A B hAB
  exact ⟨c, hc, he.filter_mono hl⟩

theorem NumSat.comp {β : Type*} {m : Filter β} {f : β → α} (h : NumSat l u v) (hf : Tendsto f m l) :
    NumSat m (u ∘ f) (v ∘ f) := fun A B hAB => by
  obtain ⟨c, hc, he⟩ := h A B hAB
  exact ⟨c, hc, hf.eventually he⟩

theorem NumSat.congr' {u' v' : α → ℂ × ℂ} (h : NumSat l u v) (hu : ∀ᶠ x in l, u x = u' x) (hv : ∀ᶠ x in l, v x = v' x) :
    NumSat l u' v' := fun A B hAB => by
  obtain ⟨c, hc, he⟩ := h A B hAB
  refine ⟨c, hc, ?_⟩
  filter_upwards [he, hu, hv] with x h1 h2 h3
  rwa [← h2, ← h3]

theorem NumSat.sup (h : NumSat l u v) (h' : NumSat l' u v) : NumSat (l ⊔ l') u v := fun A B hAB => by
  obtain ⟨c, hc, he⟩ := h A B hAB
  obtain ⟨c', hc', he'⟩ := h' A B hAB
  refine ⟨min c c', lt_min hc hc', eventually_sup.2 ⟨he.mono fun x hx => le_trans ?_ hx, he'.mono fun x hx => le_trans ?_ hx⟩⟩
  · gcongr; exact min_le_left _ _
  · gcongr; exact min_le_right _ _

/-- The pair is numerically satisfactory when one solution is bounded and the determinant (the Wronskian) is a constant `≠ 0`; also
`u = O(v)`. -/
theorem numSat_of_det {d : ℂ} (hd : d ≠ 0) {C : ℝ} (hu : ∀ᶠ x in l, ‖u x‖ ≤ C) (hdet : ∀ᶠ x in l, (u x).1 * (v x).2 - (u x).2 * (v x).1 = d) :
    NumSat l u v ∧ ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ x in l, ‖u x‖ ≤ C' * ‖v x‖ := by
  set C₁ := max C 1
  have hC₁ : 0 < C₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hdn : 0 < ‖d‖ := norm_pos_iff.2 hd
  have det_le (p q : ℂ × ℂ) : ‖p.1 * q.2 - p.2 * q.1‖ ≤ 2 * ‖p‖ * ‖q‖ := by
    calc _ ≤ ‖p.1‖ * ‖q.2‖ + ‖p.2‖ * ‖q.1‖ := by rw [← norm_mul, ← norm_mul]; exact norm_sub_le _ _
      _ ≤ ‖p‖ * ‖q‖ + ‖p‖ * ‖q‖ := add_le_add
          (mul_le_mul (norm_fst_le _) (norm_snd_le _) (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul (norm_snd_le _) (norm_fst_le _) (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  refine ⟨fun A B hAB => ?_, 2 * C₁ ^ 2 / ‖d‖, by positivity, ?_⟩
  · by_cases hB : B = 0
    · refine ⟨1, one_pos, Eventually.of_forall fun x => ?_⟩
      simp [hB]
    have hBn : 0 < ‖B‖ := norm_pos_iff.2 hB
    -- `‖v‖ ≥ M` and `‖v‖ ≤ M`
    set a := ‖A‖ * C₁ with ha
    have ha0 : 0 ≤ a := by positivity
    set e := ‖B‖ * ‖d‖ / (2 * C₁) with he
    have he0 : 0 < e := by positivity
    refine ⟨min (1 / 4) (e / (4 * a + e)), by positivity, ?_⟩
    filter_upwards [hu, hdet] with x hx hd'
    have hx1 : ‖u x‖ ≤ C₁ := hx.trans (le_max_left _ _)
    have h1 : ‖A • u x‖ ≤ a := by rw [norm_smul]; exact mul_le_mul_of_nonneg_left hx1 (norm_nonneg _)
    have h2 : e ≤ ‖A • u x + B • v x‖ := by
      have := det_le (u x) (A • u x + B • v x)
      have e1 : (u x).1 * (A • u x + B • v x).2 - (u x).2 * (A • u x + B • v x).1 = B * d := by
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; linear_combination B * hd'
      rw [e1, norm_mul] at this
      rw [he, div_le_iff₀ (by positivity)]
      calc ‖B‖ * ‖d‖ ≤ 2 * ‖u x‖ * ‖A • u x + B • v x‖ := this
        _ ≤ 2 * C₁ * ‖A • u x + B • v x‖ := by gcongr
        _ = _ := by ring
    have h3 : ‖B • v x‖ - ‖A • u x‖ ≤ ‖A • u x + B • v x‖ := by
      have := norm_sub_norm_le (B • v x) (-(A • u x)); rw [norm_neg, sub_neg_eq_add, add_comm (B • v x)] at this; exact this
    rcases le_total (3 * a) ‖B • v x‖ with h | h
    · calc _ ≤ 1 / 4 * (‖A • u x‖ + ‖B • v x‖) := by gcongr; exact min_le_left _ _
        _ ≤ _ := by linarith [norm_nonneg (B • v x)]
    · have hs : ‖A • u x‖ + ‖B • v x‖ ≤ 4 * a + e := by linarith
      calc _ ≤ e / (4 * a + e) * (4 * a + e) := mul_le_mul (min_le_right _ _) hs (by positivity) (by positivity)
        _ = e := by field_simp
        _ ≤ _ := h2
  · filter_upwards [hu, hdet] with x hx hd'
    have hx1 : ‖u x‖ ≤ C₁ := hx.trans (le_max_left _ _)
    have := det_le (u x) (v x)
    rw [hd'] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ hdn]
    calc ‖u x‖ * ‖d‖ ≤ C₁ * (2 * C₁ * ‖v x‖) := by gcongr; exact this.trans (by gcongr)
      _ = _ := by ring

/-- Directions `(1, −1)` and `(1, 1)` in the limit, any sizes. -/
theorem numSat_of_directions {p q : α → ℂ × ℂ} (hp : Tendsto p l (𝓝 (1, -1))) (hq : Tendsto q l (𝓝 (1, 1))) (h k : α → ℂ) :
    NumSat l (fun x => h x • p x) (fun x => k x • q x) := fun A B _ => by
  refine ⟨1 / 5, by norm_num, ?_⟩
  filter_upwards [(Metric.tendsto_nhds.1 hp) (1 / 4) (by norm_num), (Metric.tendsto_nhds.1 hq) (1 / 4) (by norm_num)] with x h1 h2
  rw [dist_eq_norm] at h1 h2
  simp only [smul_smul]
  set a := A * h x
  set b := B * k x
  have n1 : ‖((1, -1) : ℂ × ℂ)‖ = 1 := by simp [Prod.norm_def]
  have n2 : ‖((1, 1) : ℂ × ℂ)‖ = 1 := by simp [Prod.norm_def]
  have hp1 : ‖p x‖ ≤ 5 / 4 := by
    have := norm_le_norm_add_norm_sub' (p x) (1, -1); rw [n1] at this; linarith
  have hq1 : ‖q x‖ ≤ 5 / 4 := by
    have := norm_le_norm_add_norm_sub' (q x) (1, 1); rw [n2] at this; linarith
  have h0 : (‖a‖ + ‖b‖) / 2 ≤ ‖a • ((1, -1) : ℂ × ℂ) + b • ((1, 1) : ℂ × ℂ)‖ := by
    have k1 : ‖a + b‖ ≤ ‖a • ((1, -1) : ℂ × ℂ) + b • ((1, 1) : ℂ × ℂ)‖ := by
      simp
    have k2 : ‖b - a‖ ≤ ‖a • ((1, -1) : ℂ × ℂ) + b • ((1, 1) : ℂ × ℂ)‖ := by
      have := norm_snd_le (a • ((1, -1) : ℂ × ℂ) + b • ((1, 1) : ℂ × ℂ))
      rwa [show (a • ((1, -1) : ℂ × ℂ) + b • ((1, 1) : ℂ × ℂ)).2 = b - a by simp; ring] at this
    have k3 : 2 * ‖a‖ ≤ ‖a + b‖ + ‖b - a‖ := by
      have := norm_sub_le (a + b) (b - a); rw [show a + b - (b - a) = 2 * a by ring, norm_mul, Complex.norm_two] at this; exact this
    have k4 : 2 * ‖b‖ ≤ ‖a + b‖ + ‖b - a‖ := by
      have := norm_add_le (a + b) (b - a); rw [show a + b + (b - a) = 2 * b by ring, norm_mul, Complex.norm_two] at this; exact this
    linarith
  have h3 : ‖a • ((1, -1) : ℂ × ℂ) + b • ((1, 1) : ℂ × ℂ)‖ ≤ ‖a • p x + b • q x‖ + (‖a‖ * (1 / 4) + ‖b‖ * (1 / 4)) := by
    have e : a • ((1, -1) : ℂ × ℂ) + b • ((1, 1) : ℂ × ℂ) = (a • p x + b • q x) - (a • (p x - (1, -1)) + b • (q x - (1, 1))) := by
      simp only [smul_sub]; abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]; gcongr
  have h4 : ‖a • p x‖ ≤ ‖a‖ * (5 / 4) := by rw [norm_smul]; gcongr
  have h5 : ‖b • q x‖ ≤ ‖b‖ * (5 / 4) := by rw [norm_smul]; gcongr
  linarith

/-- If `u = O(v)`, `v` can be replaced by `βu + γv`, `γ ≠ 0`, and `u` by `κu`, `κ ≠ 0`. -/
theorem NumSat.transform (h : NumSat l u v) {C : ℝ} (hC : ∀ᶠ x in l, ‖u x‖ ≤ C * ‖v x‖) {κ γ : ℂ} (hκ : κ ≠ 0) (hγ : γ ≠ 0) (β : ℂ) :
    NumSat l (fun x => κ • u x) (fun x => β • u x + γ • v x) := fun A B hAB => by
  have hAB' : A * κ + B * β ≠ 0 ∨ B * γ ≠ 0 := by
    by_cases hB : B = 0
    · left; rw [hB, zero_mul, add_zero]; exact mul_ne_zero (hAB.resolve_right (not_not.2 hB)) hκ
    · exact Or.inr (mul_ne_zero hB hγ)
  obtain ⟨c, hc, he⟩ := h _ _ hAB'
  -- `‖Aκu‖ + ‖B(βu + γv)‖ ≤ K(‖(Aκ + Bβ)u‖ + ‖Bγv‖)`
  obtain ⟨K, hK, hb⟩ : ∃ K > 0, ∀ᶠ x in l, ‖A • κ • u x‖ + ‖B • (β • u x + γ • v x)‖ ≤ K * (‖(A * κ + B * β) • u x‖ + ‖(B * γ) • v x‖) := by
    set m := ‖A * κ‖ + ‖B * β‖
    have hm : 0 ≤ m := by positivity
    have hle (x : α) : ‖A • κ • u x‖ + ‖B • (β • u x + γ • v x)‖ ≤ m * ‖u x‖ + ‖(B * γ) • v x‖ := by
      rw [smul_add, smul_smul, smul_smul, smul_smul]
      refine (add_le_add_right (norm_add_le _ _) _).trans ?_
      rw [norm_smul, norm_smul (B * β)]; simp only [m]; linarith
    by_cases hs : A * κ + B * β = 0
    · have hBγ : 0 < ‖B * γ‖ := norm_pos_iff.2 (hAB'.resolve_left (not_not.2 hs))
      refine ⟨m * |C| / ‖B * γ‖ + 1, by positivity, hC.mono fun x hx => (hle x).trans ?_⟩
      rw [hs, zero_smul, norm_zero, zero_add, norm_smul]
      have hx' : ‖u x‖ ≤ |C| * ‖v x‖ := hx.trans (by gcongr; exact le_abs_self C)
      calc _ ≤ m * (|C| * ‖v x‖) + ‖B * γ‖ * ‖v x‖ := by gcongr
        _ = _ := by field_simp
    · have hs' : 0 < ‖A * κ + B * β‖ := norm_pos_iff.2 hs
      refine ⟨m / ‖A * κ + B * β‖ + 1, by positivity, Eventually.of_forall fun x => (hle x).trans ?_⟩
      rw [norm_smul (A * κ + B * β)]
      have : m * ‖u x‖ = m / ‖A * κ + B * β‖ * (‖A * κ + B * β‖ * ‖u x‖) := by field_simp
      rw [this]
      have h1 : 0 ≤ ‖A * κ + B * β‖ * ‖u x‖ := by positivity
      have h2 : 0 ≤ m / ‖A * κ + B * β‖ * ‖(B * γ) • v x‖ := by positivity
      linarith
  refine ⟨c / K, by positivity, ?_⟩
  filter_upwards [he, hb] with x h1 h2
  have e : A • κ • u x + B • (β • u x + γ • v x) = (A * κ + B * β) • u x + (B * γ) • v x := by
    simp only [smul_add, smul_smul, add_smul]; abel
  rw [e]
  calc _ ≤ c / K * (K * (‖(A * κ + B * β) • u x‖ + ‖(B * γ) • v x‖)) := by gcongr
    _ = c * (‖(A * κ + B * β) • u x‖ + ‖(B * γ) • v x‖) := by field_simp
    _ ≤ _ := h1

end Azurite.DLMF
