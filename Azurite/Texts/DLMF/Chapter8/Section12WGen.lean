/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12WT

@[expose] public section

/-!
# DLMF §8.12: the path estimates for a general remainder

The estimates of `Section12WPath.lean` and `Section12WHp.lean` only use that the remainder `R`
has derivative `κ e^{−aφ} B` on `Ω`, `|κ| = |a/2|^{1/2} π^{−1/2}`, with
`|B| ≤ b (1 + e^{ℜw})^{1/2}` on the closed strip (`RemSys`). They are restated here in that
generality, for use with the remainder of 8.12.8 (`e^{aφ}`, i.e. the parameter `−a`):

* `gpath_core`, `gseg_diff`, `BdG`, `gbd_H`, `gbd_V`: bounded segments in the zone `e^u ≤ 2`;
* `gbd_H_gain`: a move to the right of any length along which `Fr` grows at least linearly;
* `gray_right`: the final ray to the right;
* `ghp_step`: the horizontal move in the `p`-plane, for a phase `ψ = ψ₀ + 2πk` on any sheet
  (`add_arg_mem`: the phase moves monotonically towards `2πk`).
-/

open Complex Filter Topology Set Metric
open scoped Real Nat

namespace Azurite.DLMF

/-- A remainder `R` with `R′ = κ e^{−aφ} B` on `Ω`, `|κ| = remC a`, and `B` bounded by
`b (1 + e^{ℜw})^{1/2}` on the strip `|ℑw| ≤ 2π − δ₁`. -/
structure RemSys (a : ℂ) (R B : ℂ → ℂ) (δ₁ b : ℝ) : Prop where
  ha : a ≠ 0
  hA : 1 ≤ ‖a‖
  hb : 0 ≤ b
  hδ₁ : 0 < δ₁
  hd : ∃ κ : ℂ, ‖κ‖ = remC a ∧ ∀ w ∈ etaOm, HasDerivAt R (κ * (gaussEW a w * B w)) w
  hB1 : ∀ w : ℂ, |w.im| ≤ 2 * π - δ₁ → ‖B w‖ ≤ b * Real.sqrt (1 + Real.exp w.re)

variable {a : ℂ} {R B : ℂ → ℂ} {δ₁ b : ℝ}

theorem RemSys.mem_etaOm (h : RemSys a R B δ₁ b) {w : ℂ} (hw : |w.im| ≤ 2 * π - δ₁) :
    w ∈ etaOm := Or.inl (by linarith [h.hδ₁])

/-- The comparison along a path, for a general remainder. -/
theorem gpath_core (h : RemSys a R B δ₁ b) {γ γ' : ℝ → ℂ} {β m : ℝ → ℝ} {T : ℝ}
    (hγ : ∀ t ∈ Icc 0 T, HasDerivAt γ (γ' t) t) (hΩ : ∀ t ∈ Icc 0 T, γ t ∈ etaOm)
    (hm : ∀ t ∈ Icc 0 T, HasDerivAt m (β t) t)
    (hβ : ∀ t ∈ Icc 0 T, ‖B (γ t)‖ * ‖γ' t‖ *
      Real.exp (-((a * phiW (γ t)).re - (a * phiW (γ 0)).re)) ≤ b * β t) :
    ∀ t ∈ Icc 0 T, ‖R (γ t) - R (γ 0)‖ ≤
      remC a * b * Real.exp (-(a * phiW (γ 0)).re) * (m t - m 0) := by
  obtain ⟨κ, hκ, hder⟩ := h.hd
  set C₀ := remC a * Real.exp (-(a * phiW (γ 0)).re) with hC₀
  have hC₀0 : 0 ≤ C₀ := mul_nonneg (remC_nonneg a) (Real.exp_pos _).le
  set f : ℝ → ℂ := fun t => R (γ t) - R (γ 0) with hf
  set f' : ℝ → ℂ := fun t => γ' t • (κ * (gaussEW a (γ t) * B (γ t))) with hf'
  have hfd : ∀ t ∈ Icc 0 T, HasDerivAt f (f' t) t := fun t ht =>
    ((hder _ (hΩ t ht)).scomp t (hγ t ht)).sub_const _
  set Bf : ℝ → ℝ := fun t => C₀ * b * (m t - m 0) with hBf
  have hBd : ∀ t ∈ Icc 0 T, HasDerivAt Bf (C₀ * b * β t) t := fun t ht =>
    ((hm t ht).sub_const (m 0)).const_mul (C₀ * b)
  have hbound : ∀ t ∈ Ico 0 T, ‖f' t‖ ≤ C₀ * b * β t := by
    intro t ht
    have ht' : t ∈ Icc 0 T := Ico_subset_Icc_self ht
    have h1 := hβ t ht'
    have hn : ‖f' t‖ = remC a * Real.exp (-(a * phiW (γ t)).re) * (‖B (γ t)‖ * ‖γ' t‖) := by
      rw [hf']
      simp only [smul_eq_mul]
      rw [norm_mul, norm_mul, norm_mul, norm_gaussEW, hκ]
      ring
    rw [hn]
    have he : Real.exp (-(a * phiW (γ t)).re) = Real.exp (-(a * phiW (γ 0)).re) *
        Real.exp (-((a * phiW (γ t)).re - (a * phiW (γ 0)).re)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he, hC₀]
    calc remC a * (Real.exp (-(a * phiW (γ 0)).re) *
          Real.exp (-((a * phiW (γ t)).re - (a * phiW (γ 0)).re))) * (‖B (γ t)‖ * ‖γ' t‖)
        = remC a * Real.exp (-(a * phiW (γ 0)).re) * (‖B (γ t)‖ * ‖γ' t‖ *
            Real.exp (-((a * phiW (γ t)).re - (a * phiW (γ 0)).re))) := by ring
      _ ≤ remC a * Real.exp (-(a * phiW (γ 0)).re) * (b * β t) :=
          mul_le_mul_of_nonneg_left h1 hC₀0
      _ = _ := by ring
  intro t ht
  have hmain := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := f) (f' := f')
    (a := 0) (b := T) (B := Bf) (B' := fun t => C₀ * b * β t)
    (fun x hx => (hfd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hfd x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (by simp [hf, hBf])
    (fun x hx => (hBd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hBd x (Ico_subset_Icc_self hx)).hasDerivWithinAt) hbound ht
  simp only [hf, hBf, hC₀] at hmain
  linarith [hmain]

/-- `|R| ≤ D |e^{−aφ}|` at the point with coordinates `u`, `ψ`. -/
def BdG (a : ℂ) (R : ℂ → ℂ) (D u ψ : ℝ) : Prop :=
  ‖R (wOf (arg a) u ψ)‖ ≤ D * Real.exp (-(‖a‖ * Fr (arg a) u ψ))

theorem BdG.mono {D D' u ψ : ℝ} (h : BdG a R D u ψ) (hD : D ≤ D') : BdG a R D' u ψ :=
  h.trans (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le)

/-- A path from `(u, ψ)` to `(u', ψ')` with majorant growth at most `J`, ending at a point
where the bound holds and `Fr` is not smaller. -/
theorem gpath_bd (h : RemSys a R B δ₁ b) {γ γ' : ℝ → ℂ} {β m : ℝ → ℝ} {T J D u ψ u' ψ' : ℝ}
    (hT : 0 ≤ T) (h0 : γ 0 = wOf (arg a) u ψ) (h1 : γ T = wOf (arg a) u' ψ')
    (hγ : ∀ t ∈ Icc 0 T, HasDerivAt γ (γ' t) t) (hΩ : ∀ t ∈ Icc 0 T, γ t ∈ etaOm)
    (hm : ∀ t ∈ Icc 0 T, HasDerivAt m (β t) t)
    (hβ : ∀ t ∈ Icc 0 T, ‖B (γ t)‖ * ‖γ' t‖ *
      Real.exp (-((a * phiW (γ t)).re - (a * phiW (γ 0)).re)) ≤ b * β t)
    (hJ : m T - m 0 ≤ J) (hF : Fr (arg a) u ψ ≤ Fr (arg a) u' ψ') (hD0 : 0 ≤ D)
    (hD : BdG a R D u' ψ') : BdG a R (D + remC a * b * J) u ψ := by
  have key := gpath_core h hγ hΩ hm hβ T ⟨hT, le_rfl⟩
  rw [h0, h1, re_mul_phiW_wOf h.ha] at key
  unfold BdG at hD ⊢
  have he : Real.exp (-(‖a‖ * Fr (arg a) u' ψ')) ≤ Real.exp (-(‖a‖ * Fr (arg a) u ψ)) :=
    Real.exp_le_exp.mpr (by nlinarith [norm_nonneg a])
  have hcb : 0 ≤ remC a * b * Real.exp (-(‖a‖ * Fr (arg a) u ψ)) :=
    mul_nonneg (mul_nonneg (remC_nonneg a) h.hb) (Real.exp_pos _).le
  have htri : ‖R (wOf (arg a) u ψ)‖ ≤ ‖R (wOf (arg a) u' ψ')‖ +
      ‖R (wOf (arg a) u' ψ') - R (wOf (arg a) u ψ)‖ := by
    have := norm_sub_le (R (wOf (arg a) u' ψ')) (R (wOf (arg a) u' ψ') - R (wOf (arg a) u ψ))
    simpa using this
  calc ‖R (wOf (arg a) u ψ)‖
      ≤ ‖R (wOf (arg a) u' ψ')‖ + ‖R (wOf (arg a) u' ψ') - R (wOf (arg a) u ψ)‖ := htri
    _ ≤ D * Real.exp (-(‖a‖ * Fr (arg a) u ψ)) +
        remC a * b * Real.exp (-(‖a‖ * Fr (arg a) u ψ)) * J :=
        add_le_add (hD.trans (mul_le_mul_of_nonneg_left he hD0))
          (key.trans (mul_le_mul_of_nonneg_left hJ hcb))
    _ = _ := by ring

/-- A straight segment `w + t d` (`|d| = 1`, `0 ≤ t ≤ T`) with a linear gain `κ ≥ 0` of `Fr`, in
the zone `e^u ≤ 2` of the strip. The majorant is `√3 e^{−κt}`. -/
theorem gseg_bd (h : RemSys a R B δ₁ b) {d : ℂ} (hd : ‖d‖ = 1) {T κ J D u ψ u' ψ' : ℝ}
    (hT : 0 ≤ T) (hκ : 0 ≤ κ) (h1 : wOf (arg a) u ψ + (T : ℂ) * d = wOf (arg a) u' ψ')
    (hstrip : ∀ t ∈ Icc 0 T, |(wOf (arg a) u ψ + (t : ℂ) * d).im| ≤ 2 * π - δ₁)
    (hx : ∀ t ∈ Icc 0 T, Real.exp (wOf (arg a) u ψ + (t : ℂ) * d).re ≤ 2)
    (hΦ : ∀ t ∈ Icc 0 T, ‖a‖ * Fr (arg a) u ψ + κ * t ≤
      (a * phiW (wOf (arg a) u ψ + (t : ℂ) * d)).re)
    (hJ : (if κ = 0 then Real.sqrt 3 * T else Real.sqrt 3 / κ) ≤ J)
    (hD0 : 0 ≤ D) (hD : BdG a R D u' ψ') : BdG a R (D + remC a * b * J) u ψ := by
  set w := wOf (arg a) u ψ with hw
  have hγ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => w + (t : ℂ) * d) d t := fun t => by
    have := ((hasDerivAt_id' t).ofReal_comp.mul_const d).const_add w
    simpa using this
  have h0 : (fun t : ℝ => w + (t : ℂ) * d) 0 = w := by simp
  have hs3 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hend : Fr (arg a) u ψ ≤ Fr (arg a) u' ψ' := by
    have := hΦ T ⟨hT, le_rfl⟩
    rw [h1, re_mul_phiW_wOf h.ha] at this
    have hA0 : 0 < ‖a‖ := norm_pos_iff.mpr h.ha
    have : ‖a‖ * Fr (arg a) u ψ ≤ ‖a‖ * Fr (arg a) u' ψ' := by nlinarith
    exact le_of_mul_le_mul_left this hA0
  have hβ : ∀ t ∈ Icc 0 T, ‖B (w + (t : ℂ) * d)‖ * ‖d‖ *
      Real.exp (-((a * phiW (w + (t : ℂ) * d)).re - (a * phiW (w + ((0 : ℝ) : ℂ) * d)).re)) ≤
        b * (Real.sqrt 3 * Real.exp (-(κ * t))) := by
    intro t ht
    have hB := h.hB1 _ (hstrip t ht)
    have hs : Real.sqrt (1 + Real.exp (w + t * d).re) ≤ Real.sqrt 3 :=
      Real.sqrt_le_sqrt (by linarith [hx t ht])
    have he : Real.exp (-((a * phiW (w + (t : ℂ) * d)).re -
        (a * phiW (w + ((0 : ℝ) : ℂ) * d)).re)) ≤ Real.exp (-(κ * t)) := by
      refine Real.exp_le_exp.mpr ?_
      have := hΦ t ht
      rw [show w + ((0 : ℝ) : ℂ) * d = w by simp, hw, re_mul_phiW_wOf h.ha]
      linarith
    rw [hd, mul_one]
    calc ‖B (w + (t : ℂ) * d)‖ * Real.exp (-((a * phiW (w + (t : ℂ) * d)).re -
          (a * phiW (w + ((0 : ℝ) : ℂ) * d)).re))
        ≤ b * Real.sqrt 3 * Real.exp (-(κ * t)) :=
          mul_le_mul (hB.trans (mul_le_mul_of_nonneg_left hs h.hb)) he (Real.exp_pos _).le
            (mul_nonneg h.hb hs3)
      _ = _ := by ring
  by_cases hκ0 : κ = 0
  · simp only [hκ0, ↓reduceIte] at hJ
    refine gpath_bd h (γ := fun t : ℝ => w + (t : ℂ) * d) (γ' := fun _ => d)
      (β := fun t => Real.sqrt 3 * Real.exp (-(κ * t))) (m := fun t => Real.sqrt 3 * t) hT
      (by simp [hw]) (by simpa using h1) (fun t _ => hγ t)
      (fun t ht => h.mem_etaOm (hstrip t ht))
      (fun t _ => by
        have := (hasDerivAt_id' t).const_mul (Real.sqrt 3)
        simpa [hκ0] using this) hβ (by simpa using hJ) hend hD0 hD
  · simp only [hκ0, ↓reduceIte] at hJ
    have hκp : 0 < κ := lt_of_le_of_ne hκ (Ne.symm hκ0)
    refine gpath_bd h (γ := fun t : ℝ => w + (t : ℂ) * d) (γ' := fun _ => d)
      (β := fun t => Real.sqrt 3 * Real.exp (-(κ * t)))
      (m := fun t => -(Real.sqrt 3 / κ) * Real.exp (-(κ * t))) hT
      (by simp [hw]) (by simpa using h1) (fun t _ => hγ t)
      (fun t ht => h.mem_etaOm (hstrip t ht))
      (fun t _ => by
        have h1 : HasDerivAt (fun t : ℝ => -(κ * t)) (-κ) t := by
          have := ((hasDerivAt_id' t).const_mul κ).neg
          exact this.congr_deriv (by ring)
        have h2 := (h1.exp).const_mul (-(Real.sqrt 3 / κ))
        refine h2.congr_deriv ?_
        field_simp) hβ ?_ hend hD0 hD
    have hpos := Real.exp_pos (-(κ * T))
    have hq : 0 ≤ Real.sqrt 3 / κ := by positivity
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
    nlinarith

/-- A vertical move from `(u, ψ)` to `(u, ψ')`. -/
theorem gbd_V (h : RemSys a R B δ₁ b) {u ψ ψ' D L : ℝ}
    (hstrip : ∀ r ∈ uIcc ψ ψ', |r - arg a| ≤ 2 * π - δ₁)
    (hx : Real.exp u ≤ 2) (hlen : |ψ' - ψ| ≤ L)
    (hmono : ∀ r ∈ uIcc ψ ψ', Fr (arg a) u ψ ≤ Fr (arg a) u r) (hD : BdG a R D u ψ')
    (hD0 : 0 ≤ D) : BdG a R (D + remC a * b * (Real.sqrt 3 * L)) u ψ := by
  obtain ⟨d, T, hd, hT, hTL, hψ', hbetween⟩ := exists_dir hlen
  have hw : ∀ t : ℝ, wOf (arg a) u ψ + (t : ℂ) * ((d : ℂ) * I) = wOf (arg a) u (ψ + t * d) :=
    fun t => by rw [wOf_add_im]; push_cast; ring
  refine gseg_bd h (d := (d : ℂ) * I) (κ := 0)
    (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hd, Complex.norm_I, mul_one]) hT le_rfl
    (by rw [hw T, ← hψ'])
    (fun t ht => by rw [hw t, wOf_im]; exact hstrip _ (hbetween t ht))
    (fun t _ => by rw [hw t, wOf_re]; exact hx)
    (fun t ht => by
      rw [hw t, re_mul_phiW_wOf h.ha, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left (hmono _ (hbetween t ht)) (norm_nonneg a))
    (by simp only [↓reduceIte]; exact mul_le_mul_of_nonneg_left hTL (Real.sqrt_nonneg 3)) hD0 hD

/-- A horizontal move from `(u, ψ)` to `(u', ψ)` in the zone `e^u ≤ 2`. -/
theorem gbd_H (h : RemSys a R B δ₁ b) {u u' ψ D L : ℝ} (hψ : |ψ - arg a| ≤ 2 * π - δ₁)
    (hx : Real.exp u ≤ 2) (hx' : Real.exp u' ≤ 2) (hlen : |u' - u| ≤ L)
    (hmono : ∀ r ∈ uIcc u u', Fr (arg a) u ψ ≤ Fr (arg a) r ψ) (hD : BdG a R D u' ψ)
    (hD0 : 0 ≤ D) : BdG a R (D + remC a * b * (Real.sqrt 3 * L)) u ψ := by
  obtain ⟨d, T, hd, hT, hTL, hu', hbetween⟩ := exists_dir hlen
  have hw : ∀ t : ℝ, wOf (arg a) u ψ + (t : ℂ) * (d : ℂ) = wOf (arg a) (u + t * d) ψ :=
    fun t => by rw [wOf_add_re]; push_cast; ring
  refine gseg_bd h (d := (d : ℂ)) (κ := 0)
    (by rw [Complex.norm_real, Real.norm_eq_abs, hd]) hT le_rfl (by rw [hw T, ← hu'])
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
      rw [hw t, re_mul_phiW_wOf h.ha, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left (hmono _ (hbetween t ht)) (norm_nonneg a))
    (by simp only [↓reduceIte]; exact mul_le_mul_of_nonneg_left hTL (Real.sqrt_nonneg 3)) hD0 hD

/-- A move to the right of any length, along which `Fr` gains at least `κ t`. -/
theorem gbd_H_gain (h : RemSys a R B δ₁ b) {u T ψ D κ : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ)
    (hψ : |ψ - arg a| ≤ 2 * π - δ₁) (hx' : Real.exp (u + T) ≤ 2)
    (hgain : ∀ t ∈ Icc 0 T, κ * t ≤ Fr (arg a) (u + t) ψ - Fr (arg a) u ψ)
    (hD : BdG a R D (u + T) ψ) (hD0 : 0 ≤ D) :
    BdG a R (D + remC a * b * (Real.sqrt 3 / κ)) u ψ := by
  have hw : ∀ t : ℝ, wOf (arg a) u ψ + (t : ℂ) * ((1 : ℝ) : ℂ) = wOf (arg a) (u + t) ψ :=
    fun t => by rw [wOf_add_re]; push_cast; ring
  refine gseg_bd h (d := ((1 : ℝ) : ℂ)) (κ := κ) (by simp) hT hκ.le (hw T)
    (fun t _ => by rw [hw t]; simpa using hψ)
    (fun t ht => by
      rw [hw t, wOf_re]
      exact (Real.exp_le_exp.mpr (by linarith [ht.2])).trans hx')
    (fun t ht => by
      rw [hw t, re_mul_phiW_wOf h.ha]
      have hg := hgain t ht
      have hg0 : 0 ≤ κ * t := mul_nonneg hκ.le ht.1
      have := h.hA
      nlinarith)
    (by simp only [hκ.ne', ↓reduceIte]; exact le_rfl) hD0 hD

/-- The final ray to the right from a point with `e^u ≥ 2`, `cos ψ ≥ ¾`, for a general
remainder with limit `L` along the ray. -/
theorem gray_right (h : RemSys a R B δ₁ b) {u ψ : ℝ} {L : ℂ} (hψ : |ψ - arg a| ≤ 2 * π - δ₁)
    (hx : 2 ≤ Real.exp u) (hcos : 3 / 4 ≤ Real.cos ψ)
    (hlim : Tendsto (fun t : ℝ => R (wOf (arg a) (u + t) ψ)) atTop (𝓝 L)) :
    ‖L - R (wOf (arg a) u ψ)‖ ≤ remC a * b * Real.exp (-(‖a‖ * Fr (arg a) u ψ)) * 4 := by
  set θ := arg a
  set x := Real.exp u with hxdef
  have hl : Tendsto (fun t : ℝ => ‖R (wOf θ (u + t) ψ) - R (wOf θ u ψ)‖) atTop
      (𝓝 ‖L - R (wOf θ u ψ)‖) := (hlim.sub_const _).norm
  refine le_of_tendsto hl ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  have key := gpath_core h (γ := fun t : ℝ => wOf θ (u + t) ψ) (γ' := fun _ => 1)
    (β := fun t => x * Real.exp t * Real.exp (-(x * (Real.exp t - 1) / 4)))
    (m := fun t => -4 * Real.exp (-(x * (Real.exp t - 1) / 4))) (T := T)
    (fun t _ => by
      have : (fun t : ℝ => wOf θ (u + t) ψ) = fun t : ℝ => wOf θ u ψ + (t : ℂ) := by
        funext t; exact wOf_add_re θ u ψ t
      rw [this]
      simpa using ((hasDerivAt_id' t).ofReal_comp).const_add (wOf θ u ψ))
    (fun t _ => h.mem_etaOm (by simpa using hψ))
    (fun t _ => by
      have h1 : HasDerivAt (fun t : ℝ => -(x * (Real.exp t - 1) / 4)) (-(x * Real.exp t / 4)) t := by
        have := ((((Real.hasDerivAt_exp t).sub_const 1).const_mul x).div_const 4).neg
        exact this
      have h2 := (h1.exp).const_mul (-4)
      refine h2.congr_deriv ?_
      ring)
    ?_ T ⟨hT, le_rfl⟩
  · simp only [add_zero] at key
    rw [re_mul_phiW_wOf h.ha] at key
    refine key.trans (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (mul_nonneg (remC_nonneg a) h.hb) (Real.exp_pos _).le))
    have := Real.exp_pos (-(x * (Real.exp T - 1) / 4))
    simp only [Real.exp_zero, sub_self, mul_zero, zero_div, neg_zero]
    linarith
  · intro t ht
    simp only [add_zero, norm_one, mul_one]
    rw [re_mul_phiW_wOf h.ha, re_mul_phiW_wOf h.ha]
    have hB := h.hB1 (wOf θ (u + t) ψ) (by simpa using hψ)
    rw [wOf_re, Real.exp_add, ← hxdef] at hB
    have het : 1 ≤ Real.exp t := Real.one_le_exp ht.1
    have hy : 2 ≤ x * Real.exp t := by nlinarith
    have hsq : Real.sqrt (1 + x * Real.exp t) ≤ x * Real.exp t := by
      rw [Real.sqrt_le_iff]; constructor
      · linarith
      · nlinarith
    have hgain := fr_right_gain (θ := θ) hx hcos ht.1
    have hg0 : 0 ≤ x * (Real.exp t - 1) / 4 := by
      have : 0 ≤ Real.exp t - 1 := by linarith
      positivity
    have hexp : Real.exp (-(‖a‖ * Fr θ (u + t) ψ - ‖a‖ * Fr θ u ψ)) ≤
        Real.exp (-(x * (Real.exp t - 1) / 4)) := by
      refine Real.exp_le_exp.mpr ?_
      have := h.hA
      nlinarith
    calc ‖B (wOf θ (u + t) ψ)‖ * Real.exp (-(‖a‖ * Fr θ (u + t) ψ - ‖a‖ * Fr θ u ψ))
        ≤ b * (x * Real.exp t) * Real.exp (-(x * (Real.exp t - 1) / 4)) :=
          mul_le_mul (hB.trans (mul_le_mul_of_nonneg_left hsq h.hb)) hexp (Real.exp_pos _).le
            (mul_nonneg h.hb (by linarith))
      _ = _ := by ring

/-! ### The horizontal move in the `p`-plane on any sheet -/

theorem pOf_add_two_pi (u ψ : ℝ) (k : ℤ) : pOf u (ψ + 2 * π * k) = pOf u ψ := by
  rw [pOf, pOf]
  congr 1
  rw [show ((ψ + 2 * π * k : ℝ) : ℂ) * I = (ψ : ℂ) * I + (k : ℂ) * (2 * π * I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Along `p + t` the phase moves from `ψ` towards `0` without passing it (`|ψ| ≤ π`). -/
theorem add_arg_mem {u ψ t : ℝ} (hψ : |ψ| ≤ π) (ht : 0 ≤ t)
    (hslit : 1 + (t : ℂ) / pOf u ψ ∈ slitPlane) :
    ψ + arg (1 + (t : ℂ) / pOf u ψ) ∈ uIcc ψ 0 := by
  set z := 1 + (t : ℂ) / pOf u ψ with hz
  set α := arg z with hα
  have hE := Real.exp_pos u
  have hp0 := pOf_ne_zero u ψ
  have hz0 : z ≠ 0 := slitPlane_ne_zero hslit
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  -- `ℑ(p z) = e^u |z| sin(ψ + α) = ℑp = e^u sin ψ`
  have hprod : pOf u ψ * z = pOf u ψ + t := by rw [hz]; field_simp
  have him : Real.exp u * ‖z‖ * Real.sin (ψ + α) = Real.exp u * Real.sin ψ := by
    have h1 : pOf u ψ * z = ((Real.exp u * ‖z‖ : ℝ) : ℂ) * cexp (((ψ + α : ℝ) : ℂ) * I) := by
      nth_rewrite 1 [← Complex.norm_mul_exp_arg_mul_I z]
      rw [pOf, ← hα]
      push_cast
      rw [add_mul, Complex.exp_add]
      ring
    have h2 := congrArg Complex.im h1
    rw [hprod, im_ofReal_mul, Complex.exp_ofReal_mul_I_im, add_im, ofReal_im, add_zero, pOf_im]
      at h2
    exact h2.symm
  have hargπ : α ≠ π := (mem_slitPlane_iff_arg.mp hslit).1
  have h1 := neg_pi_lt_arg z
  have h2 := arg_le_pi z
  have hzim : z.im = -(t * (Real.exp u * Real.sin ψ)) / normSq (pOf u ψ) := by
    rw [hz, add_im, one_im, zero_add, div_eq_mul_inv, im_ofReal_mul, inv_im, pOf_im]
    ring
  have hns : 0 < normSq (pOf u ψ) := normSq_pos.mpr hp0
  rcases le_or_gt 0 ψ with hpos | hneg
  · have hsin : 0 ≤ Real.sin ψ := Real.sin_nonneg_of_nonneg_of_le_pi hpos (abs_le.mp hψ).2
    have hzim' : z.im ≤ 0 := by
      rw [hzim]
      exact div_nonpos_of_nonpos_of_nonneg
        (by nlinarith [mul_nonneg ht (mul_nonneg hE.le hsin)]) hns.le
    have hargle : α ≤ 0 := by
      rcases hzim'.eq_or_lt with h0 | hlt
      · have hre : 0 < z.re := by
          rcases mem_slitPlane_iff.mp hslit with h | h
          · exact h
          · exact absurd h0 h
        exact (Complex.arg_eq_zero_iff.mpr ⟨hre.le, h0⟩).le
      · exact (Complex.arg_neg_iff.mpr hlt).le
    rw [uIcc_of_ge hpos]
    refine ⟨?_, by linarith⟩
    by_contra hlt
    push Not at hlt
    have hs : Real.sin (ψ + α) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt hlt (by linarith [(abs_le.mp hψ).1, h1])
    have : Real.exp u * ‖z‖ * Real.sin (ψ + α) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hE hzn) hs
    nlinarith [mul_nonneg hE.le hsin]
  · have hsin : Real.sin ψ ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le hneg.le (abs_le.mp hψ).1
    have hzim' : 0 ≤ z.im := by
      rw [hzim]
      exact div_nonneg (by nlinarith [mul_nonneg ht (mul_nonneg hE.le (neg_nonneg.mpr hsin))])
        hns.le
    have hargge : 0 ≤ α := Complex.arg_nonneg_iff.mpr hzim'
    rw [uIcc_of_le hneg.le]
    refine ⟨by linarith, ?_⟩
    by_contra hgt
    push Not at hgt
    have hs : 0 < Real.sin (ψ + α) :=
      Real.sin_pos_of_pos_of_lt_pi hgt (by linarith [(abs_le.mp hψ).2, h2])
    have : 0 < Real.exp u * ‖z‖ * Real.sin (ψ + α) := mul_pos (mul_pos hE hzn) hs
    nlinarith [mul_nonneg hE.le (neg_nonneg.mpr hsin)]

/-- **The horizontal move in the `p`-plane** for a general remainder and a phase
`ψ = ψ₀ + 2πk`, `|ψ₀| ≤ π`, with the strip condition on the phases `ψ₀ + ph(1 + t/p)` of the
points `p + t` of the path. The new phase is `ψ₀ + ph(1 + T/p)`. -/
theorem ghp_step' (h : RemSys a R B δ₁ b) {u ψ₀ T : ℝ} (k : ℤ) (hψ₀ : |ψ₀| ≤ π)
    (hstr' : ∀ t ∈ Icc 0 T,
      |ψ₀ + arg (1 + (t : ℂ) / pOf u ψ₀) + 2 * π * k - arg a| ≤ 2 * π - δ₁)
    (hT : 0 ≤ T) (hp2 : ∀ t ∈ Icc 0 T, 2 ≤ ‖pOf u ψ₀ + (t : ℂ)‖)
    (hslit : ∀ t ∈ Icc 0 T, 1 + (t : ℂ) / pOf u ψ₀ ∈ slitPlane) :
    ∃ u' : ℝ, pOf u' (ψ₀ + arg (1 + (T : ℂ) / pOf u ψ₀)) = pOf u ψ₀ + (T : ℂ) ∧
      ∀ D : ℝ, 0 ≤ D → BdG a R D u' (ψ₀ + arg (1 + (T : ℂ) / pOf u ψ₀) + 2 * π * k) →
        BdG a R (D + remC a * b * 2) u (ψ₀ + 2 * π * k) := by
  set θ := arg a with hθdef
  set ψ := ψ₀ + 2 * π * k with hψdef
  set w := wOf θ u ψ with hw
  set p := pOf u ψ₀ with hp
  have hp0 : p ≠ 0 := pOf_ne_zero u ψ₀
  have hpw : cexp w * cexp (θ * I) = p := by
    rw [hw, cexp_wOf_mul, hψdef, pOf_add_two_pi]
  have ha' : a = ‖a‖ * cexp (θ * I) := (Complex.norm_mul_exp_arg_mul_I a).symm
  have hA0 : 0 < ‖a‖ := norm_pos_iff.mpr h.ha
  have hcθ : ‖cexp (θ * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  set γ : ℝ → ℂ := fun t => w + Complex.log (1 + (t : ℂ) / p) with hγ
  have hγ0 : γ 0 = w := by simp [hγ]
  have hz0 : ∀ t ∈ Icc 0 T, 1 + (t : ℂ) / p ≠ 0 := fun t ht => slitPlane_ne_zero (hslit t ht)
  have hpt : ∀ t : ℝ, 1 + (t : ℂ) / p = (p + t) / p := fun t => by field_simp
  have hexp : ∀ t ∈ Icc 0 T, cexp (γ t) * cexp (θ * I) = p + t := by
    intro t ht
    rw [hγ]
    simp only
    rw [Complex.exp_add, Complex.exp_log (hz0 t ht), mul_right_comm, hpw, hpt t]
    field_simp
  have hγd : ∀ t ∈ Icc 0 T, HasDerivAt γ ((p + t)⁻¹) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => 1 + (t : ℂ) / p) (1 / p) t := by
      have := (((hasDerivAt_id' t).ofReal_comp).div_const p).const_add 1
      simpa using this
    have h2 := (h1.clog_real (hslit t ht)).const_add w
    refine h2.congr_deriv ?_
    rw [hpt t]
    have hpt0 : p + (t : ℂ) ≠ 0 := by
      have := hz0 t ht
      rw [hpt t] at this
      exact fun h => this (by rw [h, zero_div])
    field_simp
  have hnorm : ∀ t ∈ Icc 0 T, Real.exp (γ t).re = ‖p + (t : ℂ)‖ := by
    intro t ht
    have := congrArg norm (hexp t ht)
    rwa [norm_mul, hcθ, mul_one, Complex.norm_exp] at this
  have him : ∀ t ∈ Icc 0 T, θ + (γ t).im = ψ₀ + arg (1 + (t : ℂ) / p) + 2 * π * k := by
    intro t _
    rw [hγ]
    simp only [add_im, log_im, hw, wOf_im, hψdef]
    ring
  have hphase : ∀ t ∈ Icc 0 T, ψ₀ + arg (1 + (t : ℂ) / p) ∈ uIcc ψ₀ 0 := fun t ht =>
    add_arg_mem hψ₀ ht.1 (hslit t ht)
  have hstrip : ∀ t ∈ Icc 0 T, |(γ t).im| ≤ 2 * π - δ₁ := by
    intro t ht
    have h2 := hstr' t ht
    rwa [← him t ht, add_sub_cancel_left] at h2
  have hΦ : ∀ t ∈ Icc 0 T, (a * phiW (γ t)).re - (a * phiW w).re =
      ‖a‖ * t - (a * Complex.log (1 + (t : ℂ) / p)).re := by
    intro t ht
    have e1 : a * cexp (γ t) = ‖a‖ * (p + t) := by
      rw [← hexp t ht]
      nth_rewrite 1 [ha']
      ring
    have e2 : a * cexp w = ‖a‖ * p := by
      rw [← hpw]
      nth_rewrite 1 [ha']
      ring
    have e3 : a * phiW (γ t) - a * phiW w =
        ((‖a‖ * t : ℝ) : ℂ) - a * Complex.log (1 + (t : ℂ) / p) := by
      simp only [phiW]
      have : γ t - w = Complex.log (1 + (t : ℂ) / p) := by simp [hγ]
      push_cast
      linear_combination e1 - e2 - a * this
    have := congrArg Complex.re e3
    rwa [sub_re, sub_re, ofReal_re] at this
  have hgain : ∀ t ∈ Icc 0 T, ‖a‖ * t / 2 ≤ (a * phiW (γ t)).re - (a * phiW w).re := by
    set g : ℝ → ℝ := fun t => ‖a‖ * t / 2 - (a * Complex.log (1 + (t : ℂ) / p)).re with hg
    have hgd : ∀ t ∈ Icc 0 T, HasDerivAt g (‖a‖ / 2 - (a * (p + t)⁻¹).re) t := by
      intro t ht
      have h1 : HasDerivAt (fun t : ℝ => a * Complex.log (1 + (t : ℂ) / p)) (a * (p + t)⁻¹) t := by
        have := ((hγd t ht).sub_const w).const_mul a
        refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        simp [hγ]
      have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
      have h3 : HasDerivAt (fun t : ℝ => ‖a‖ * t / 2) (‖a‖ / 2) t := by
        have := ((hasDerivAt_id' t).const_mul ‖a‖).div_const 2
        simpa using this
      exact h3.sub h2
    have hmono : MonotoneOn g (Icc 0 T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t ht => (hgd t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hgd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have ht' : t ∈ Icc 0 T := interior_subset ht
      rw [(hgd t ht').deriv]
      have h1 : (a * (p + t)⁻¹).re ≤ ‖a * (p + (t : ℂ))⁻¹‖ := Complex.re_le_norm _
      have h2 : ‖a * (p + (t : ℂ))⁻¹‖ ≤ ‖a‖ / 2 := by
        rw [norm_mul, norm_inv, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left hA0.le (by norm_num) (hp2 t ht')
      linarith
    intro t ht
    have := hmono (left_mem_Icc.mpr hT) ht ht.1
    simp only [hg, Complex.ofReal_zero, zero_div, add_zero, Complex.log_one, mul_zero, zero_re,
      sub_zero] at this
    rw [hΦ t ht]
    linarith
  have hT' : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hend : wOf θ (γ T).re (ψ₀ + arg (1 + (T : ℂ) / p) + 2 * π * k) = γ T := by
    apply Complex.ext
    · simp [wOf]
    · rw [wOf_im, ← him T hT']; ring
  refine ⟨(γ T).re, ?_, fun D hD0 hD => ?_⟩
  · have h1 : pOf (γ T).re (θ + (γ T).im) = p + T := by rw [pOf_re_im, hexp T hT']
    rw [him T hT', pOf_add_two_pi] at h1
    exact h1
  · refine gpath_bd h (γ := γ) (γ' := fun t => (p + (t : ℂ))⁻¹)
      (β := fun t => Real.exp (-(t / 2))) (m := fun t => -2 * Real.exp (-(t / 2))) (J := 2)
      hT hγ0 hend.symm hγd (fun t ht => h.mem_etaOm (hstrip t ht))
      (fun t _ => by
        have h1 : HasDerivAt (fun t : ℝ => -(t / 2)) (-(1 / 2)) t := by
          have := ((hasDerivAt_id' t).div_const 2).neg
          exact this
        have h2 := (h1.exp).const_mul (-2)
        refine h2.congr_deriv ?_
        ring) ?_ (by
        have := Real.exp_pos (-(T / 2))
        simp only [zero_div, neg_zero, Real.exp_zero]
        linarith) ?_ hD0 hD
    · intro t ht
      rw [hγ0]
      have hB := h.hB1 (γ t) (hstrip t ht)
      rw [hnorm t ht] at hB
      have hr := hp2 t ht
      set r := ‖p + (t : ℂ)‖ with hr_def
      have hsq : Real.sqrt (1 + r) ≤ r := by
        rw [Real.sqrt_le_iff]; constructor
        · linarith
        · nlinarith
      have hexp' : Real.exp (-((a * phiW (γ t)).re - (a * phiW w).re)) ≤ Real.exp (-(t / 2)) := by
        refine Real.exp_le_exp.mpr ?_
        have := hgain t ht
        have hA := h.hA
        nlinarith [ht.1]
      have hr0 : 0 < r := by linarith
      have h1 : ‖B (γ t)‖ * ‖(p + (t : ℂ))⁻¹‖ ≤ b := by
        rw [norm_inv, ← div_eq_mul_inv, div_le_iff₀ hr0]
        exact hB.trans (mul_le_mul_of_nonneg_left hsq h.hb)
      exact mul_le_mul h1 hexp' (Real.exp_pos _).le h.hb
    · have hge := hgain T hT'
      rw [← hend, re_mul_phiW_wOf h.ha, hw, re_mul_phiW_wOf h.ha] at hge
      have : ‖a‖ * Fr θ u ψ ≤ ‖a‖ * Fr θ (γ T).re (ψ₀ + arg (1 + (T : ℂ) / p) + 2 * π * k) := by
        nlinarith
      exact le_of_mul_le_mul_left this hA0

/-- **The horizontal move in the `p`-plane** for a general remainder and a phase
`ψ = ψ₀ + 2πk`, `|ψ₀| ≤ π`: the new phase lies between `ψ` and `2πk`. -/
theorem ghp_step (h : RemSys a R B δ₁ b) {u ψ₀ T : ℝ} (k : ℤ) (hψ₀ : |ψ₀| ≤ π)
    (hstr : ∀ r ∈ uIcc (ψ₀ + 2 * π * k) (2 * π * k), |r - arg a| ≤ 2 * π - δ₁)
    (hT : 0 ≤ T) (hp2 : ∀ t ∈ Icc 0 T, 2 ≤ ‖pOf u ψ₀ + (t : ℂ)‖)
    (hslit : ∀ t ∈ Icc 0 T, 1 + (t : ℂ) / pOf u ψ₀ ∈ slitPlane) :
    ∃ u' ψ₀' : ℝ, ψ₀' ∈ uIcc ψ₀ 0 ∧ pOf u' ψ₀' = pOf u ψ₀ + (T : ℂ) ∧
      ∀ D : ℝ, 0 ≤ D → BdG a R D u' (ψ₀' + 2 * π * k) →
        BdG a R (D + remC a * b * 2) u (ψ₀ + 2 * π * k) := by
  obtain ⟨u', hp', htr⟩ := ghp_step' h k hψ₀ (fun t ht => hstr _ (by
    rcases mem_uIcc.mp (add_arg_mem hψ₀ ht.1 (hslit t ht)) with h | h
    · rw [mem_uIcc]; left; constructor <;> linarith [h.1, h.2]
    · rw [mem_uIcc]; right; constructor <;> linarith [h.1, h.2])) hT hp2 hslit
  exact ⟨u', _, add_arg_mem hψ₀ hT (hslit T ⟨hT, le_rfl⟩), hp', htr⟩

end Azurite.DLMF
