/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12WAnchor

@[expose] public section

/-!
# DLMF §8.12: routes to the anchors in the zone `|z| ≤ 2|a|`

For `θ = ph a ∈ [0, π − δ₁]` and a point `(u, ψ)` (`e^u = |z|/|a| ≤ 2`, `ψ = ph z ∈ [−π, π]`)
there is a chain of at most three horizontal or vertical segments, on each of which
`Fr = ℜ(aφ)/|a|` stays above its initial value, to the start of a final ray. With
`P = e^u cos ψ`, `Q = e^u sin ψ`, `c = cos θ`, `s = sin θ`:

* at `e^u = 2`, `ψ ≤ 5π/6`: up to `ψ = 0` or down to `π/6`, then the ray to the right
  (`route_r2`); a point with `cos ψ ≥ 0`, `P ≥ c` first moves right to `e^u = 2` (`route_to_r2`);
* `c ≥ 0`, `P ≤ c`: left to `e^u = κ`, then the upward ray (`route_left_up`; for `c ≥ ½` the ray
  to the left is used directly);
* `c < 0`, `ψ ≥ π/2`, `Q ≥ s`: down to `π/2`, then as in the first case (`route_down`);
* `c < 0`, `ψ ≥ π/2`, `Q ≤ s`: up to `ψ = 2π`, right to `e^u = 2`, and the ray with `ph z = 2π`,
  where `R_K → −e^{2πia}`; here `Fr ≤ (1 + π/2) s`, so `|e^{2πia}| = e^{−2π|a|s}` is negligible
  (`route_two_pi`).
-/

open Complex Filter Topology Set Metric
open scoped Real Nat

namespace Azurite.DLMF

variable {a : ℂ} {K : ℕ} {δ₁ b : ℝ} {N : ℕ}

/-! ### Constants -/

/-- `σ = ½ sin δ₁`: a lower bound for `sin θ` when `cos θ < ½`. -/
noncomputable def sig (δ₁ : ℝ) : ℝ := Real.sin δ₁ / 2

/-- `κ = σ/4`: the radius below which the upward ray starts. -/
noncomputable def kap (δ₁ : ℝ) : ℝ := sig δ₁ / 4

/-- The largest length of a horizontal move: `ln(2/κ)`. -/
noncomputable def lenH (δ₁ : ℝ) : ℝ := Real.log (2 / kap δ₁)

theorem sig_pos (hδ0 : 0 < δ₁) (hδ : δ₁ ≤ π / 2) : 0 < sig δ₁ := by
  unfold sig
  have := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  positivity

theorem sig_le_half (δ₁ : ℝ) : sig δ₁ ≤ 1 / 2 := by
  unfold sig; linarith [Real.sin_le_one δ₁]

theorem kap_pos (hδ0 : 0 < δ₁) (hδ : δ₁ ≤ π / 2) : 0 < kap δ₁ := by
  unfold kap; linarith [sig_pos hδ0 hδ]

theorem kap_le (δ₁ : ℝ) : kap δ₁ ≤ 1 / 8 := by
  unfold kap; linarith [sig_le_half δ₁]

theorem exp_neg_two_ge : (1 : ℝ) / 8 ≤ Real.exp (-2) := by
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 2)]
  have h := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [h2]
  have : Real.exp 1 ^ 2 ≤ 2.7182818286 ^ 2 := by gcongr
  norm_num at this ⊢
  linarith

theorem le_neg_two_of_exp_le_kap {u : ℝ} (hx : Real.exp u ≤ kap δ₁) : u ≤ -2 := by
  by_contra h
  push Not at h
  have := Real.exp_lt_exp.mpr h
  linarith [kap_le δ₁, exp_neg_two_ge]

theorem exp_log_kap (hδ0 : 0 < δ₁) (hδ : δ₁ ≤ π / 2) :
    Real.exp (Real.log (kap δ₁)) = kap δ₁ := Real.exp_log (kap_pos hδ0 hδ)

theorem lenH_eq (hδ0 : 0 < δ₁) (hδ : δ₁ ≤ π / 2) :
    lenH δ₁ = Real.log 2 - Real.log (kap δ₁) := by
  rw [lenH, Real.log_div (by norm_num) (kap_pos hδ0 hδ).ne']

theorem lenH_nonneg (hδ0 : 0 < δ₁) (hδ : δ₁ ≤ π / 2) : 0 ≤ lenH δ₁ := by
  rw [lenH]
  refine Real.log_nonneg ?_
  rw [le_div_iff₀ (kap_pos hδ0 hδ)]
  linarith [kap_le δ₁]

theorem log_two_sub_le (hδ0 : 0 < δ₁) (hδ : δ₁ ≤ π / 2) {u : ℝ} (hx : kap δ₁ ≤ Real.exp u) :
    Real.log 2 - u ≤ lenH δ₁ := by
  rw [lenH_eq hδ0 hδ]
  have := Real.log_le_log (kap_pos hδ0 hδ) hx
  rw [Real.log_exp] at this
  linarith

theorem sub_log_kap_le (hδ0 : 0 < δ₁) (hδ : δ₁ ≤ π / 2) {u : ℝ} (hx : Real.exp u ≤ 2) :
    u - Real.log (kap δ₁) ≤ lenH δ₁ := by
  rw [lenH_eq hδ0 hδ]
  have := Real.log_le_log (Real.exp_pos u) hx
  rw [Real.log_exp] at this
  linarith

theorem sig_le_sin (hδ0 : 0 < δ₁) (hδ : δ₁ ≤ π / 2) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ ≤ π - δ₁) (hc : Real.cos θ < 1 / 2) : sig δ₁ ≤ Real.sin θ := by
  have hsδ : 0 < Real.sin δ₁ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  rcases le_total θ (π / 2) with h | h
  · have hc0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h⟩
    have hs0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
    have := Real.sin_sq_add_cos_sq θ
    have h1 : 1 / 2 ≤ Real.sin θ := by nlinarith
    linarith [sig_le_half δ₁]
  · have h1 : Real.sin δ₁ ≤ Real.sin (π - θ) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [Real.sin_pi_sub] at h1
    unfold sig; linarith

theorem half_le_sin {r : ℝ} (h1 : π / 6 ≤ r) (h2 : r ≤ 5 * π / 6) : 1 / 2 ≤ Real.sin r := by
  rcases le_total r (π / 2) with h | h
  · have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h h1
    rwa [Real.sin_pi_div_six] at this
  · have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π / 6) (y := π - r)
      (by linarith [Real.pi_pos]) (by linarith) (by linarith)
    rwa [Real.sin_pi_div_six, Real.sin_pi_sub] at this

theorem three_quarters_le_cos_pi_div_six : (3 : ℝ) / 4 ≤ Real.cos (π / 6) := by
  rw [Real.cos_pi_div_six]
  have : (3 : ℝ) / 2 ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt' (by norm_num)]; norm_num
  linarith

theorem pi_div_six_lt_of_cos_lt {ψ : ℝ} (h0 : 0 ≤ ψ) (hc : Real.cos ψ < 3 / 4) : π / 6 < ψ := by
  by_contra h
  push Not at h
  have := Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h
  linarith [three_quarters_le_cos_pi_div_six]

/-! ### Segments, with a constant added to the remainder -/

theorem seg_diff (h : RemCtx a K δ₁ b N) {w d : ℂ} (hd : ‖d‖ = 1) {T : ℝ} (hT : 0 ≤ T)
    (hstrip : ∀ t ∈ Icc 0 T, |(w + t * d).im| ≤ 2 * π - δ₁)
    (hx : ∀ t ∈ Icc 0 T, Real.exp (w + t * d).re ≤ 2)
    (hΦ : ∀ t ∈ Icc 0 T, (a * phiW w).re ≤ (a * phiW (w + t * d)).re) :
    ‖etaRW a K (w + T * d) - etaRW a K w‖ ≤
      remC a * b * Real.exp (-(a * phiW w).re) * (Real.sqrt 3 * T) := by
  have hγ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => w + (t : ℂ) * d) d t := fun t => by
    have := ((hasDerivAt_id' t).ofReal_comp.mul_const d).const_add w
    simpa using this
  have h0 : (fun t : ℝ => w + (t : ℂ) * d) 0 = w := by simp
  have key := path_core h (γ := fun t : ℝ => w + (t : ℂ) * d) (γ' := fun _ => d)
    (β := fun _ => Real.sqrt 3) (m := fun t => Real.sqrt 3 * t) (T := T)
    (fun t _ => hγ t) (fun t ht => mem_etaOm_of_strip h (hstrip t ht))
    (fun t _ => by simpa using (hasDerivAt_id' t).const_mul (Real.sqrt 3)) ?_ T ⟨hT, le_rfl⟩
  · simpa using key
  · intro t ht
    simp only [h0, hd, mul_one]
    have hB := h.hB1 _ (hstrip t ht)
    have hs : Real.sqrt (1 + Real.exp (w + t * d).re) ≤ Real.sqrt 3 :=
      Real.sqrt_le_sqrt (by linarith [hx t ht])
    have he : Real.exp (-((a * phiW (w + t * d)).re - (a * phiW w).re)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [hΦ t ht])
    calc ‖remB a K (w + t * d)‖ * Real.exp (-((a * phiW (w + t * d)).re - (a * phiW w).re))
        ≤ b * Real.sqrt 3 * 1 := by
          refine mul_le_mul (hB.trans (mul_le_mul_of_nonneg_left hs h.hb)) he
            (Real.exp_pos _).le (by positivity [h.hb])
      _ = b * Real.sqrt 3 := by ring

/-- `|R_K + q| ≤ D |e^{−aφ}|` at the point with coordinates `u`, `ψ`. -/
def Bdq (a : ℂ) (K : ℕ) (q : ℂ) (D u ψ : ℝ) : Prop :=
  ‖etaRW a K (wOf (arg a) u ψ) + q‖ ≤ D * Real.exp (-(‖a‖ * Fr (arg a) u ψ))

theorem exists_dir {x x' L : ℝ} (hlen : |x' - x| ≤ L) :
    ∃ (d : ℝ) (T : ℝ), |d| = 1 ∧ 0 ≤ T ∧ T ≤ L ∧ x' = x + T * d ∧
      ∀ t ∈ Icc 0 T, x + t * d ∈ uIcc x x' := by
  rcases le_total x x' with huu | huu
  · refine ⟨1, x' - x, by simp, by linarith, by rwa [abs_of_nonneg (by linarith)] at hlen,
      by ring, fun t ht => ?_⟩
    rw [uIcc_of_le huu]; constructor <;> linarith [ht.1, ht.2]
  · refine ⟨-1, x - x', by simp, by linarith, by rwa [abs_of_nonpos (by linarith), neg_sub] at hlen,
      by ring, fun t ht => ?_⟩
    rw [uIcc_of_ge huu]; constructor <;> linarith [ht.1, ht.2]

/-- A vertical move, for `R_K + q`. -/
theorem bdq_V (h : RemCtx a K δ₁ b N) (q : ℂ) {u ψ ψ' D L : ℝ}
    (hstrip : ∀ r ∈ uIcc ψ ψ', |r - arg a| ≤ 2 * π - δ₁)
    (hx : Real.exp u ≤ 2) (hlen : |ψ' - ψ| ≤ L)
    (hmono : ∀ r ∈ uIcc ψ ψ', Fr (arg a) u ψ ≤ Fr (arg a) u r) (hD : Bdq a K q D u ψ')
    (hD0 : 0 ≤ D) : Bdq a K q (D + remC a * b * (Real.sqrt 3 * L)) u ψ := by
  set θ := arg a
  have hA0 : 0 ≤ ‖a‖ := norm_nonneg a
  obtain ⟨d, T, hd, hT, hTL, hψ', hbetween⟩ := exists_dir hlen
  have hw : ∀ t : ℝ, wOf θ u ψ + (t : ℂ) * ((d : ℂ) * I) = wOf θ u (ψ + t * d) := fun t => by
    rw [wOf_add_im]; push_cast; ring
  have key := seg_diff h (w := wOf θ u ψ) (d := (d : ℂ) * I)
    (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hd, Complex.norm_I, mul_one]) hT
    (fun t ht => by rw [hw t, wOf_im]; exact hstrip _ (hbetween t ht))
    (fun t _ => by rw [hw t, wOf_re]; exact hx)
    (fun t ht => by
      rw [hw t, re_mul_phiW_wOf h.ha, re_mul_phiW_wOf h.ha]
      exact mul_le_mul_of_nonneg_left (hmono _ (hbetween t ht)) hA0)
  rw [hw T, ← hψ', re_mul_phiW_wOf h.ha] at key
  unfold Bdq at hD ⊢
  have hF : Fr θ u ψ ≤ Fr θ u ψ' := hmono ψ' right_mem_uIcc
  have he : Real.exp (-(‖a‖ * Fr θ u ψ')) ≤ Real.exp (-(‖a‖ * Fr θ u ψ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hcb : 0 ≤ remC a * b * Real.exp (-(‖a‖ * Fr θ u ψ)) :=
    mul_nonneg (mul_nonneg (remC_nonneg a) h.hb) (Real.exp_pos _).le
  have hs3 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have htri : ‖etaRW a K (wOf θ u ψ) + q‖ ≤ ‖etaRW a K (wOf θ u ψ') + q‖ +
      ‖etaRW a K (wOf θ u ψ') - etaRW a K (wOf θ u ψ)‖ := by
    have := norm_sub_le (etaRW a K (wOf θ u ψ') + q)
      (etaRW a K (wOf θ u ψ') - etaRW a K (wOf θ u ψ))
    rwa [show etaRW a K (wOf θ u ψ') + q - (etaRW a K (wOf θ u ψ') - etaRW a K (wOf θ u ψ)) =
      etaRW a K (wOf θ u ψ) + q by ring] at this
  calc ‖etaRW a K (wOf θ u ψ) + q‖
      ≤ ‖etaRW a K (wOf θ u ψ') + q‖ +
        ‖etaRW a K (wOf θ u ψ') - etaRW a K (wOf θ u ψ)‖ := htri
    _ ≤ D * Real.exp (-(‖a‖ * Fr θ u ψ)) +
        remC a * b * Real.exp (-(‖a‖ * Fr θ u ψ)) * (Real.sqrt 3 * L) := by
        refine add_le_add (hD.trans (mul_le_mul_of_nonneg_left he hD0)) (key.trans ?_)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTL hs3) hcb
    _ = _ := by ring

/-- A horizontal move, for `R_K + q`. -/
theorem bdq_H (h : RemCtx a K δ₁ b N) (q : ℂ) {u u' ψ D L : ℝ}
    (hψ : |ψ - arg a| ≤ 2 * π - δ₁)
    (hx : Real.exp u ≤ 2) (hx' : Real.exp u' ≤ 2) (hlen : |u' - u| ≤ L)
    (hmono : ∀ r ∈ uIcc u u', Fr (arg a) u ψ ≤ Fr (arg a) r ψ) (hD : Bdq a K q D u' ψ)
    (hD0 : 0 ≤ D) : Bdq a K q (D + remC a * b * (Real.sqrt 3 * L)) u ψ := by
  set θ := arg a
  have hA0 : 0 ≤ ‖a‖ := norm_nonneg a
  obtain ⟨d, T, hd, hT, hTL, hu', hbetween⟩ := exists_dir hlen
  have hw : ∀ t : ℝ, wOf θ u ψ + (t : ℂ) * (d : ℂ) = wOf θ (u + t * d) ψ := fun t => by
    rw [wOf_add_re]; push_cast; ring
  have key := seg_diff h (w := wOf θ u ψ) (d := (d : ℂ))
    (by rw [Complex.norm_real, Real.norm_eq_abs, hd]) hT
    (fun t _ => by rw [hw t]; simpa using hψ)
    (fun t ht => by
      rw [hw t, wOf_re]
      have hm := hbetween t ht
      have h1 : u + t * d ≤ max u u' := (mem_uIcc.mp hm).elim (fun h => h.2.trans (le_max_right _ _))
        (fun h => h.2.trans (le_max_left _ _))
      rcases max_cases u u' with ⟨hmx, _⟩ | ⟨hmx, _⟩
      · exact (Real.exp_le_exp.mpr (by rw [hmx] at h1; exact h1)).trans hx
      · exact (Real.exp_le_exp.mpr (by rw [hmx] at h1; exact h1)).trans hx')
    (fun t ht => by
      rw [hw t, re_mul_phiW_wOf h.ha, re_mul_phiW_wOf h.ha]
      exact mul_le_mul_of_nonneg_left (hmono _ (hbetween t ht)) hA0)
  rw [hw T, ← hu', re_mul_phiW_wOf h.ha] at key
  unfold Bdq at hD ⊢
  have hF : Fr θ u ψ ≤ Fr θ u' ψ := hmono u' right_mem_uIcc
  have he : Real.exp (-(‖a‖ * Fr θ u' ψ)) ≤ Real.exp (-(‖a‖ * Fr θ u ψ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hcb : 0 ≤ remC a * b * Real.exp (-(‖a‖ * Fr θ u ψ)) :=
    mul_nonneg (mul_nonneg (remC_nonneg a) h.hb) (Real.exp_pos _).le
  have hs3 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have htri : ‖etaRW a K (wOf θ u ψ) + q‖ ≤ ‖etaRW a K (wOf θ u' ψ) + q‖ +
      ‖etaRW a K (wOf θ u' ψ) - etaRW a K (wOf θ u ψ)‖ := by
    have := norm_sub_le (etaRW a K (wOf θ u' ψ) + q)
      (etaRW a K (wOf θ u' ψ) - etaRW a K (wOf θ u ψ))
    rwa [show etaRW a K (wOf θ u' ψ) + q - (etaRW a K (wOf θ u' ψ) - etaRW a K (wOf θ u ψ)) =
      etaRW a K (wOf θ u ψ) + q by ring] at this
  calc ‖etaRW a K (wOf θ u ψ) + q‖
      ≤ ‖etaRW a K (wOf θ u' ψ) + q‖ +
        ‖etaRW a K (wOf θ u' ψ) - etaRW a K (wOf θ u ψ)‖ := htri
    _ ≤ D * Real.exp (-(‖a‖ * Fr θ u ψ)) +
        remC a * b * Real.exp (-(‖a‖ * Fr θ u ψ)) * (Real.sqrt 3 * L) := by
        refine add_le_add (hD.trans (mul_le_mul_of_nonneg_left he hD0)) (key.trans ?_)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTL hs3) hcb
    _ = _ := by ring

theorem bdq_zero_iff {D u ψ : ℝ} : Bdq a K 0 D u ψ ↔ Bd a K D u ψ := by
  unfold Bdq Bd; rw [add_zero]

end Azurite.DLMF
