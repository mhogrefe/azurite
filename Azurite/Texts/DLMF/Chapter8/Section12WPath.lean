/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12WRem

@[expose] public section

/-!
# DLMF §8.12: the remainder along paths in the `w`-plane

`∂_w R_K = −(a/2)^{1/2} π^{−1/2} e^{−aφ} B`, `B = ρ_K + (e^w − 1) c_K a^{−K}` (`remB`). Along a
path `γ` on which `ℜ(aφ)` does not fall below its initial value, the change of `R_K` is at most
`|a/2|^{1/2} π^{−1/2} e^{−ℜ(aφ(γ(0)))} ∫ |B| |γ′| e^{−Δℜ(aφ)}` (`path_core`, in the form of a
comparison with a majorant `m`, `m′ = β`, so that no integral appears).

Coordinates: `θ = ph a`, `w = u + i(ψ − θ)` (`wOf`; `ψ = ph z`, `e^u = |z|/|a|`), and
`ℜ(aφ(w)) = |a| Fr θ u ψ`, `Fr = e^u cos ψ − cos θ (1 + u) + sin θ (ψ − θ)` (`re_mul_phiW_wOf`).

Moves: bounded horizontal and vertical segments in the zone `e^u ≤ 2` (`bd_H`, `bd_V`), the
horizontal line in the plane of `p = z/|a|` for `|p| ≥ 2` (`hp_step`), and the final rays to the
right (`ray_right`), to the left (`ray_left`) and upwards (`ray_up`).
-/

open Complex Filter Topology Set Metric
open scoped Real Nat

namespace Azurite.DLMF

/-- `B = ρ_K + (e^w − 1) c_K a^{−K}`, the bracket in `∂_w R_K`. -/
noncomputable def remB (a : ℂ) (K : ℕ) (w : ℂ) : ℂ :=
  cRho a K + (cexp w - 1) * etaCW K w * a⁻¹ ^ K

/-- The standing hypotheses on `a` and on the size of `B`. -/
structure RemCtx (a : ℂ) (K : ℕ) (δ₁ b : ℝ) (N : ℕ) : Prop where
  ha : a ≠ 0
  hG : Gamma a ≠ 0
  hA : 1 ≤ ‖a‖
  hb : 0 ≤ b
  hδ₁ : 0 < δ₁
  hB1 : ∀ w : ℂ, |w.im| ≤ 2 * π - δ₁ → ‖remB a K w‖ ≤ b * Real.sqrt (1 + Real.exp w.re)
  hB2 : ∀ w : ℂ, w.re ≤ -2 → ‖remB a K w‖ ≤ b * (1 + |w.im|) ^ N

variable {a : ℂ} {K : ℕ} {δ₁ b : ℝ} {N : ℕ}

/-- The constant `|a/2|^{1/2} π^{−1/2}`. -/
noncomputable def remC (a : ℂ) : ℝ := ‖halfSqrt a‖ / Real.sqrt π

theorem remC_nonneg (a : ℂ) : 0 ≤ remC a := by unfold remC; positivity

theorem mem_etaOm_of_strip (h : RemCtx a K δ₁ b N) {w : ℂ} (hw : |w.im| ≤ 2 * π - δ₁) :
    w ∈ etaOm := Or.inl (by linarith [h.hδ₁])

/-! ### The comparison along a path -/

/-- **The change of the remainder along a path**, by comparison with a majorant. -/
theorem path_core (h : RemCtx a K δ₁ b N) {γ γ' : ℝ → ℂ} {β m : ℝ → ℝ} {T : ℝ}
    (hγ : ∀ t ∈ Icc 0 T, HasDerivAt γ (γ' t) t) (hΩ : ∀ t ∈ Icc 0 T, γ t ∈ etaOm)
    (hm : ∀ t ∈ Icc 0 T, HasDerivAt m (β t) t)
    (hβ : ∀ t ∈ Icc 0 T, ‖remB a K (γ t)‖ * ‖γ' t‖ *
      Real.exp (-((a * phiW (γ t)).re - (a * phiW (γ 0)).re)) ≤ b * β t) :
    ∀ t ∈ Icc 0 T, ‖etaRW a K (γ t) - etaRW a K (γ 0)‖ ≤
      remC a * b * Real.exp (-(a * phiW (γ 0)).re) * (m t - m 0) := by
  set C₀ := remC a * Real.exp (-(a * phiW (γ 0)).re) with hC₀
  have hC₀0 : 0 ≤ C₀ := mul_nonneg (remC_nonneg a) (Real.exp_pos _).le
  set f : ℝ → ℂ := fun t => etaRW a K (γ t) - etaRW a K (γ 0) with hf
  set f' : ℝ → ℂ := fun t => γ' t • (-(halfSqrt a / (Real.sqrt π : ℂ) * gaussEW a (γ t)) *
    remB a K (γ t)) with hf'
  have hfd : ∀ t ∈ Icc 0 T, HasDerivAt f (f' t) t := fun t ht =>
    ((hasDerivAt_etaRW h.ha h.hG K (hΩ t ht)).scomp t (hγ t ht)).sub_const _
  set Bf : ℝ → ℝ := fun t => C₀ * b * (m t - m 0) with hBf
  have hBd : ∀ t ∈ Icc 0 T, HasDerivAt Bf (C₀ * b * β t) t := fun t ht =>
    ((hm t ht).sub_const (m 0)).const_mul (C₀ * b)
  have hpi : (0 : ℝ) < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hbound : ∀ t ∈ Ico 0 T, ‖f' t‖ ≤ C₀ * b * β t := by
    intro t ht
    have ht' : t ∈ Icc 0 T := Ico_subset_Icc_self ht
    have h1 := hβ t ht'
    have hn : ‖f' t‖ = remC a * Real.exp (-(a * phiW (γ t)).re) * (‖remB a K (γ t)‖ * ‖γ' t‖) := by
      rw [hf']
      simp only [smul_eq_mul]
      rw [norm_mul, norm_mul, norm_neg, norm_mul, norm_div, norm_gaussEW, Complex.norm_real,
        Real.norm_of_nonneg hpi.le, remC]
      ring
    rw [hn]
    have he : Real.exp (-(a * phiW (γ t)).re) = Real.exp (-(a * phiW (γ 0)).re) *
        Real.exp (-((a * phiW (γ t)).re - (a * phiW (γ 0)).re)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he, hC₀]
    calc remC a * (Real.exp (-(a * phiW (γ 0)).re) *
          Real.exp (-((a * phiW (γ t)).re - (a * phiW (γ 0)).re))) * (‖remB a K (γ t)‖ * ‖γ' t‖)
        = remC a * Real.exp (-(a * phiW (γ 0)).re) * (‖remB a K (γ t)‖ * ‖γ' t‖ *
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

/-- A finite path whose majorant grows by at most `J`. -/
theorem path_step (h : RemCtx a K δ₁ b N) {γ γ' : ℝ → ℂ} {β m : ℝ → ℝ} {T J : ℝ} (hT : 0 ≤ T)
    (hγ : ∀ t ∈ Icc 0 T, HasDerivAt γ (γ' t) t) (hΩ : ∀ t ∈ Icc 0 T, γ t ∈ etaOm)
    (hm : ∀ t ∈ Icc 0 T, HasDerivAt m (β t) t)
    (hβ : ∀ t ∈ Icc 0 T, ‖remB a K (γ t)‖ * ‖γ' t‖ *
      Real.exp (-((a * phiW (γ t)).re - (a * phiW (γ 0)).re)) ≤ b * β t)
    (hJ : m T - m 0 ≤ J) :
    ‖etaRW a K (γ 0)‖ ≤ ‖etaRW a K (γ T)‖ +
      remC a * b * Real.exp (-(a * phiW (γ 0)).re) * J := by
  have h1 := path_core h hγ hΩ hm hβ T ⟨hT, le_rfl⟩
  have h2 : ‖etaRW a K (γ 0)‖ ≤ ‖etaRW a K (γ T)‖ + ‖etaRW a K (γ T) - etaRW a K (γ 0)‖ := by
    have := norm_sub_le (etaRW a K (γ T)) (etaRW a K (γ T) - etaRW a K (γ 0))
    simpa using this
  have h3 : remC a * b * Real.exp (-(a * phiW (γ 0)).re) * (m T - m 0) ≤
      remC a * b * Real.exp (-(a * phiW (γ 0)).re) * J :=
    mul_le_mul_of_nonneg_left hJ
      (mul_nonneg (mul_nonneg (remC_nonneg a) h.hb) (Real.exp_pos _).le)
  linarith

/-- An infinite path along which `R_K` has a limit `L`. -/
theorem path_ray (h : RemCtx a K δ₁ b N) {γ γ' : ℝ → ℂ} {β m : ℝ → ℝ} {J : ℝ} {L : ℂ}
    (hγ : ∀ t : ℝ, 0 ≤ t → HasDerivAt γ (γ' t) t) (hΩ : ∀ t : ℝ, 0 ≤ t → γ t ∈ etaOm)
    (hm : ∀ t : ℝ, 0 ≤ t → HasDerivAt m (β t) t)
    (hβ : ∀ t : ℝ, 0 ≤ t → ‖remB a K (γ t)‖ * ‖γ' t‖ *
      Real.exp (-((a * phiW (γ t)).re - (a * phiW (γ 0)).re)) ≤ b * β t)
    (hJ : ∀ t : ℝ, 0 ≤ t → m t - m 0 ≤ J)
    (hlim : Tendsto (fun t => etaRW a K (γ t)) atTop (𝓝 L)) :
    ‖L - etaRW a K (γ 0)‖ ≤ remC a * b * Real.exp (-(a * phiW (γ 0)).re) * J := by
  have hl : Tendsto (fun t => ‖etaRW a K (γ t) - etaRW a K (γ 0)‖) atTop
      (𝓝 ‖L - etaRW a K (γ 0)‖) := (hlim.sub_const _).norm
  refine le_of_tendsto hl ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  have h1 := path_core h (T := T) (fun t ht => hγ t ht.1) (fun t ht => hΩ t ht.1)
    (fun t ht => hm t ht.1) (fun t ht => hβ t ht.1) T ⟨hT, le_rfl⟩
  exact h1.trans (mul_le_mul_of_nonneg_left (hJ T hT)
    (mul_nonneg (mul_nonneg (remC_nonneg a) h.hb) (Real.exp_pos _).le))

/-! ### Coordinates -/

/-- `w = u + i(ψ − θ)`: `e^u = |z|/|a|`, `ψ = ph z`, `θ = ph a`. -/
noncomputable def wOf (θ u ψ : ℝ) : ℂ := ⟨u, ψ - θ⟩

/-- `ℜ(aφ(w))/|a|` in the coordinates `u`, `ψ`. -/
noncomputable def Fr (θ u ψ : ℝ) : ℝ :=
  Real.exp u * Real.cos ψ - Real.cos θ * (1 + u) + Real.sin θ * (ψ - θ)

@[simp] theorem wOf_re (θ u ψ : ℝ) : (wOf θ u ψ).re = u := rfl

@[simp] theorem wOf_im (θ u ψ : ℝ) : (wOf θ u ψ).im = ψ - θ := rfl

theorem wOf_add_re (θ u ψ t : ℝ) : wOf θ (u + t) ψ = wOf θ u ψ + (t : ℂ) := by
  apply Complex.ext <;> simp [wOf]

theorem wOf_add_im (θ u ψ τ : ℝ) : wOf θ u (ψ + τ) = wOf θ u ψ + (τ : ℂ) * I := by
  apply Complex.ext <;> simp [wOf]; ring

theorem re_eq_norm_mul_cos {a : ℂ} (ha : a ≠ 0) : a.re = ‖a‖ * Real.cos (arg a) := by
  rw [Complex.cos_arg ha]; field_simp

theorem im_eq_norm_mul_sin (a : ℂ) : a.im = ‖a‖ * Real.sin (arg a) := by
  by_cases ha : a = 0
  · simp [ha]
  rw [Complex.sin_arg]; field_simp

theorem re_mul_phiW_wOf {a : ℂ} (ha : a ≠ 0) (u ψ : ℝ) :
    (a * phiW (wOf (arg a) u ψ)).re = ‖a‖ * Fr (arg a) u ψ := by
  rw [mul_re, phiW_re, phiW_im, wOf_re, wOf_im, re_eq_norm_mul_cos ha, im_eq_norm_mul_sin a, Fr]
  have hc : Real.cos ψ = Real.cos (arg a) * Real.cos (ψ - arg a) -
      Real.sin (arg a) * Real.sin (ψ - arg a) := by
    rw [← Real.cos_add]; congr 1; ring
  rw [hc]; ring

theorem norm_gaussEW_wOf {a : ℂ} (ha : a ≠ 0) (u ψ : ℝ) :
    ‖gaussEW a (wOf (arg a) u ψ)‖ = Real.exp (-(‖a‖ * Fr (arg a) u ψ)) := by
  rw [norm_gaussEW, re_mul_phiW_wOf ha]

/-! ### Monotonicity of `Fr` along the moves -/

theorem fr_right {θ u ψ t : ℝ} (hcos : 0 ≤ Real.cos ψ) (hR : Real.cos θ ≤ Real.exp u * Real.cos ψ)
    (ht : 0 ≤ t) : Fr θ u ψ ≤ Fr θ (u + t) ψ := by
  unfold Fr
  rw [Real.exp_add]
  have h1 : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
  have hP : 0 ≤ Real.exp u * Real.cos ψ := mul_nonneg (Real.exp_pos _).le hcos
  nlinarith [mul_le_mul_of_nonneg_left h1 hP, mul_le_mul_of_nonneg_right hR ht]

/-- The gain along a move to the left: at least `cos θ (t − 1 + e^{−t})`. -/
theorem fr_left_gain {θ u ψ t : ℝ}
    (hL : Real.exp u * Real.cos ψ ≤ Real.cos θ) (ht : 0 ≤ t) :
    Fr θ u ψ + Real.cos θ * (t - 1 + Real.exp (-t)) ≤ Fr θ (u - t) ψ := by
  unfold Fr
  rw [sub_eq_add_neg u t, Real.exp_add]
  have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hL (by linarith : 0 ≤ 1 - Real.exp (-t))]

theorem fr_left {θ u ψ t : ℝ} (hc : 0 ≤ Real.cos θ)
    (hL : Real.exp u * Real.cos ψ ≤ Real.cos θ) (ht : 0 ≤ t) : Fr θ u ψ ≤ Fr θ (u - t) ψ := by
  have h1 := fr_left_gain hL ht
  have h2 : 0 ≤ t - 1 + Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  nlinarith

theorem hasDerivAt_fr_psi (θ u ψ : ℝ) :
    HasDerivAt (fun r => Fr θ u r) (Real.sin θ - Real.exp u * Real.sin ψ) ψ := by
  unfold Fr
  have h := (((Real.hasDerivAt_cos ψ).const_mul (Real.exp u)).sub_const
    (Real.cos θ * (1 + u))).add (((hasDerivAt_id' ψ).sub_const θ).const_mul (Real.sin θ))
  refine h.congr_deriv ?_
  ring

/-- Upward moves: `Fr` increases while `e^u sin ψ ≤ sin θ`. -/
theorem fr_mono_up {θ u ψ₁ ψ₂ : ℝ} (h12 : ψ₁ ≤ ψ₂)
    (hc : ∀ r ∈ Icc ψ₁ ψ₂, Real.exp u * Real.sin r ≤ Real.sin θ) : Fr θ u ψ₁ ≤ Fr θ u ψ₂ := by
  have hmono : MonotoneOn (fun r => Fr θ u r) (Icc ψ₁ ψ₂) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun r _ => (hasDerivAt_fr_psi θ u r).continuousAt.continuousWithinAt)
      (fun r _ => (hasDerivAt_fr_psi θ u r).differentiableAt.differentiableWithinAt) ?_
    intro r hr
    rw [interior_Icc] at hr
    rw [(hasDerivAt_fr_psi θ u r).deriv]
    linarith [hc r (Ioo_subset_Icc_self hr)]
  exact hmono (left_mem_Icc.mpr h12) (right_mem_Icc.mpr h12) h12

/-- Downward moves: `Fr` increases while `e^u sin ψ ≥ sin θ`. -/
theorem fr_mono_down {θ u ψ₁ ψ₂ : ℝ} (h12 : ψ₁ ≤ ψ₂)
    (hc : ∀ r ∈ Icc ψ₁ ψ₂, Real.sin θ ≤ Real.exp u * Real.sin r) : Fr θ u ψ₂ ≤ Fr θ u ψ₁ := by
  have hanti : AntitoneOn (fun r => Fr θ u r) (Icc ψ₁ ψ₂) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun r _ => (hasDerivAt_fr_psi θ u r).continuousAt.continuousWithinAt)
      (fun r _ => (hasDerivAt_fr_psi θ u r).differentiableAt.differentiableWithinAt) ?_
    intro r hr
    rw [interior_Icc] at hr
    rw [(hasDerivAt_fr_psi θ u r).deriv]
    linarith [hc r (Ioo_subset_Icc_self hr)]
  exact hanti (left_mem_Icc.mpr h12) (right_mem_Icc.mpr h12) h12

/-! ### Bounded segments in the zone `e^u ≤ 2` -/

/-- `|R_K| ≤ D |e^{−aφ}|` at the point with coordinates `u`, `ψ`. -/
def Bd (a : ℂ) (K : ℕ) (D u ψ : ℝ) : Prop :=
  ‖etaRW a K (wOf (arg a) u ψ)‖ ≤ D * Real.exp (-(‖a‖ * Fr (arg a) u ψ))

theorem Bd.mono {D D' u ψ : ℝ} (h : Bd a K D u ψ) (hD : D ≤ D') : Bd a K D' u ψ :=
  h.trans (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le)

/-- A straight segment `w + t d`, `|d| = 1`, `0 ≤ t ≤ T`, in the zone `e^u ≤ 2` of the strip, on
which `ℜ(aφ)` stays above its initial value. -/
theorem seg_step (h : RemCtx a K δ₁ b N) {w d : ℂ} (hd : ‖d‖ = 1) {T : ℝ} (hT : 0 ≤ T)
    (hstrip : ∀ t ∈ Icc 0 T, |(w + t * d).im| ≤ 2 * π - δ₁)
    (hx : ∀ t ∈ Icc 0 T, Real.exp (w + t * d).re ≤ 2)
    (hΦ : ∀ t ∈ Icc 0 T, (a * phiW w).re ≤ (a * phiW (w + t * d)).re) :
    ‖etaRW a K w‖ ≤ ‖etaRW a K (w + T * d)‖ +
      remC a * b * Real.exp (-(a * phiW w).re) * (Real.sqrt 3 * T) := by
  have hγ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => w + (t : ℂ) * d) d t := fun t => by
    have := ((hasDerivAt_id' t).ofReal_comp.mul_const d).const_add w
    simpa using this
  have h0 : (fun t : ℝ => w + (t : ℂ) * d) 0 = w := by simp
  have key := path_step h (γ := fun t : ℝ => w + (t : ℂ) * d) (γ' := fun _ => d)
    (β := fun _ => Real.sqrt 3) (m := fun t => Real.sqrt 3 * t) (T := T) (J := Real.sqrt 3 * T) hT
    (fun t _ => hγ t) (fun t ht => mem_etaOm_of_strip h (hstrip t ht))
    (fun t _ => by simpa using (hasDerivAt_id' t).const_mul (Real.sqrt 3)) ?_ (by simp)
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

/-- A horizontal move from `(u, ψ)` to `(u', ψ)`. -/
theorem bd_H (h : RemCtx a K δ₁ b N) {u u' ψ D L : ℝ} (hψ : |ψ - arg a| ≤ 2 * π - δ₁)
    (hx : Real.exp u ≤ 2) (hx' : Real.exp u' ≤ 2) (hlen : |u' - u| ≤ L)
    (hmono : ∀ r ∈ uIcc u u', Fr (arg a) u ψ ≤ Fr (arg a) r ψ) (hD : Bd a K D u' ψ)
    (hD0 : 0 ≤ D) : Bd a K (D + remC a * b * (Real.sqrt 3 * L)) u ψ := by
  set θ := arg a
  have hA0 : 0 ≤ ‖a‖ := norm_nonneg a
  -- direction and length
  obtain ⟨d, T, hd, hT, hTL, hu', hbetween⟩ : ∃ (d : ℝ) (T : ℝ), |d| = 1 ∧ 0 ≤ T ∧ T ≤ L ∧
      u' = u + T * d ∧ ∀ t ∈ Icc 0 T, u + t * d ∈ uIcc u u' := by
    rcases le_total u u' with huu | huu
    · refine ⟨1, u' - u, by simp, by linarith, by rwa [abs_of_nonneg (by linarith)] at hlen,
        by ring, fun t ht => ?_⟩
      rw [uIcc_of_le huu]; constructor <;> linarith [ht.1, ht.2]
    · refine ⟨-1, u - u', by simp, by linarith, by rwa [abs_of_nonpos (by linarith), neg_sub] at hlen,
        by ring, fun t ht => ?_⟩
      rw [uIcc_of_ge huu]; constructor <;> linarith [ht.1, ht.2]
  have hw : ∀ t : ℝ, wOf θ u ψ + (t : ℂ) * (d : ℂ) = wOf θ (u + t * d) ψ := fun t => by
    rw [wOf_add_re]; push_cast; ring
  have key := seg_step h (w := wOf θ u ψ) (d := (d : ℂ))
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
  unfold Bd at hD ⊢
  have hF : Fr θ u ψ ≤ Fr θ u' ψ := hmono u' right_mem_uIcc
  have he : Real.exp (-(‖a‖ * Fr θ u' ψ)) ≤ Real.exp (-(‖a‖ * Fr θ u ψ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hcb : 0 ≤ remC a * b * Real.exp (-(‖a‖ * Fr θ u ψ)) :=
    mul_nonneg (mul_nonneg (remC_nonneg a) h.hb) (Real.exp_pos _).le
  have hs3 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  calc ‖etaRW a K (wOf θ u ψ)‖
      ≤ ‖etaRW a K (wOf θ u' ψ)‖ +
        remC a * b * Real.exp (-(‖a‖ * Fr θ u ψ)) * (Real.sqrt 3 * T) := key
    _ ≤ D * Real.exp (-(‖a‖ * Fr θ u ψ)) +
        remC a * b * Real.exp (-(‖a‖ * Fr θ u ψ)) * (Real.sqrt 3 * L) := by
        refine add_le_add (hD.trans (mul_le_mul_of_nonneg_left he hD0)) ?_
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTL hs3) hcb
    _ = _ := by ring

/-- A vertical move from `(u, ψ)` to `(u, ψ')`. -/
theorem bd_V (h : RemCtx a K δ₁ b N) {u ψ ψ' D L : ℝ}
    (hstrip : ∀ r ∈ uIcc ψ ψ', |r - arg a| ≤ 2 * π - δ₁)
    (hx : Real.exp u ≤ 2) (hlen : |ψ' - ψ| ≤ L)
    (hmono : ∀ r ∈ uIcc ψ ψ', Fr (arg a) u ψ ≤ Fr (arg a) u r) (hD : Bd a K D u ψ')
    (hD0 : 0 ≤ D) : Bd a K (D + remC a * b * (Real.sqrt 3 * L)) u ψ := by
  set θ := arg a
  have hA0 : 0 ≤ ‖a‖ := norm_nonneg a
  obtain ⟨d, T, hd, hT, hTL, hψ', hbetween⟩ : ∃ (d : ℝ) (T : ℝ), |d| = 1 ∧ 0 ≤ T ∧ T ≤ L ∧
      ψ' = ψ + T * d ∧ ∀ t ∈ Icc 0 T, ψ + t * d ∈ uIcc ψ ψ' := by
    rcases le_total ψ ψ' with huu | huu
    · refine ⟨1, ψ' - ψ, by simp, by linarith, by rwa [abs_of_nonneg (by linarith)] at hlen,
        by ring, fun t ht => ?_⟩
      rw [uIcc_of_le huu]; constructor <;> linarith [ht.1, ht.2]
    · refine ⟨-1, ψ - ψ', by simp, by linarith, by rwa [abs_of_nonpos (by linarith), neg_sub] at hlen,
        by ring, fun t ht => ?_⟩
      rw [uIcc_of_ge huu]; constructor <;> linarith [ht.1, ht.2]
  have hw : ∀ t : ℝ, wOf θ u ψ + (t : ℂ) * ((d : ℂ) * I) = wOf θ u (ψ + t * d) := fun t => by
    rw [wOf_add_im]; push_cast; ring
  have key := seg_step h (w := wOf θ u ψ) (d := (d : ℂ) * I)
    (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hd, Complex.norm_I, mul_one]) hT
    (fun t ht => by rw [hw t, wOf_im]; exact hstrip _ (hbetween t ht))
    (fun t _ => by rw [hw t, wOf_re]; exact hx)
    (fun t ht => by
      rw [hw t, re_mul_phiW_wOf h.ha, re_mul_phiW_wOf h.ha]
      exact mul_le_mul_of_nonneg_left (hmono _ (hbetween t ht)) hA0)
  rw [hw T, ← hψ', re_mul_phiW_wOf h.ha] at key
  unfold Bd at hD ⊢
  have hF : Fr θ u ψ ≤ Fr θ u ψ' := hmono ψ' right_mem_uIcc
  have he : Real.exp (-(‖a‖ * Fr θ u ψ')) ≤ Real.exp (-(‖a‖ * Fr θ u ψ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hcb : 0 ≤ remC a * b * Real.exp (-(‖a‖ * Fr θ u ψ)) :=
    mul_nonneg (mul_nonneg (remC_nonneg a) h.hb) (Real.exp_pos _).le
  have hs3 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  calc ‖etaRW a K (wOf θ u ψ)‖
      ≤ ‖etaRW a K (wOf θ u ψ')‖ +
        remC a * b * Real.exp (-(‖a‖ * Fr θ u ψ)) * (Real.sqrt 3 * T) := key
    _ ≤ D * Real.exp (-(‖a‖ * Fr θ u ψ)) +
        remC a * b * Real.exp (-(‖a‖ * Fr θ u ψ)) * (Real.sqrt 3 * L) := by
        refine add_le_add (hD.trans (mul_le_mul_of_nonneg_left he hD0)) ?_
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTL hs3) hcb
    _ = _ := by ring

/-! ### The final rays -/

/-- **The ray to the right** from a point with `e^u ≥ 2`, `cos ψ ≥ ¾`. -/
theorem ray_right (h : RemCtx a K δ₁ b N) {u ψ : ℝ} {L : ℂ} (hψ : |ψ - arg a| ≤ 2 * π - δ₁)
    (hx : 2 ≤ Real.exp u) (hcos : 3 / 4 ≤ Real.cos ψ)
    (hlim : Tendsto (fun t : ℝ => etaRW a K (wOf (arg a) (u + t) ψ)) atTop (𝓝 L)) :
    ‖L - etaRW a K (wOf (arg a) u ψ)‖ ≤
      remC a * b * Real.exp (-(‖a‖ * Fr (arg a) u ψ)) * 4 := by
  set θ := arg a
  set x := Real.exp u with hxdef
  have hγ0 : (fun t : ℝ => wOf θ (u + t) ψ) 0 = wOf θ u ψ := by simp
  have key := path_ray h (γ := fun t : ℝ => wOf θ (u + t) ψ) (γ' := fun _ => 1)
    (β := fun t => x * Real.exp t * Real.exp (-(x * (Real.exp t - 1) / 4)))
    (m := fun t => -4 * Real.exp (-(x * (Real.exp t - 1) / 4))) (J := 4) (L := L)
    (fun t _ => by
      have : (fun t : ℝ => wOf θ (u + t) ψ) = fun t : ℝ => wOf θ u ψ + (t : ℂ) := by
        funext t; exact wOf_add_re θ u ψ t
      rw [this]
      simpa using ((hasDerivAt_id' t).ofReal_comp).const_add (wOf θ u ψ))
    (fun t _ => mem_etaOm_of_strip h (by simpa using hψ))
    (fun t _ => by
      have h1 : HasDerivAt (fun t : ℝ => -(x * (Real.exp t - 1) / 4)) (-(x * Real.exp t / 4)) t := by
        have := ((((Real.hasDerivAt_exp t).sub_const 1).const_mul x).div_const 4).neg
        exact this
      have h2 := (h1.exp).const_mul (-4)
      refine h2.congr_deriv ?_
      ring)
    ?_ (fun t _ => by
      have := Real.exp_pos (-(x * (Real.exp t - 1) / 4))
      simp only [Real.exp_zero, sub_self, mul_zero, zero_div, neg_zero]
      linarith) hlim
  · simp only [add_zero] at key
    rw [re_mul_phiW_wOf h.ha] at key
    exact key
  · intro t ht
    simp only [hγ0, norm_one, mul_one]
    rw [re_mul_phiW_wOf h.ha, re_mul_phiW_wOf h.ha]
    have hB := h.hB1 (wOf θ (u + t) ψ) (by simpa using hψ)
    rw [wOf_re, Real.exp_add, ← hxdef] at hB
    have het : 1 ≤ Real.exp t := Real.one_le_exp ht
    have hy : 2 ≤ x * Real.exp t := by nlinarith
    have hsq : Real.sqrt (1 + x * Real.exp t) ≤ x * Real.exp t := by
      rw [Real.sqrt_le_iff]; constructor
      · linarith
      · nlinarith
    -- the gain
    have ht1 : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
    have hgain : x * (Real.exp t - 1) / 4 ≤ Fr θ (u + t) ψ - Fr θ u ψ := by
      unfold Fr
      rw [Real.exp_add, ← hxdef]
      have hc1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
      have h3 : 0 ≤ Real.exp t - 1 := by linarith
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x - 2) h3,
        mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ x) h3) (by linarith : (0 : ℝ) ≤ Real.cos ψ - 3 / 4),
        mul_nonneg ht (by linarith : (0 : ℝ) ≤ 1 - Real.cos θ)]
    have hg0 : 0 ≤ x * (Real.exp t - 1) / 4 := by
      have : 0 ≤ Real.exp t - 1 := by linarith
      positivity
    have hexp : Real.exp (-(‖a‖ * Fr θ (u + t) ψ - ‖a‖ * Fr θ u ψ)) ≤
        Real.exp (-(x * (Real.exp t - 1) / 4)) := by
      refine Real.exp_le_exp.mpr ?_
      have := h.hA
      nlinarith
    calc ‖remB a K (wOf θ (u + t) ψ)‖ *
          Real.exp (-(‖a‖ * Fr θ (u + t) ψ - ‖a‖ * Fr θ u ψ))
        ≤ b * (x * Real.exp t) * Real.exp (-(x * (Real.exp t - 1) / 4)) :=
          mul_le_mul (hB.trans (mul_le_mul_of_nonneg_left hsq h.hb)) hexp (Real.exp_pos _).le
            (mul_nonneg h.hb (by linarith))
      _ = _ := by ring

/-- **The ray to the left** (`cos θ ≥ ½`) from a point with `e^u cos ψ ≤ cos θ`, `e^u ≤ 2`. -/
theorem ray_left (h : RemCtx a K δ₁ b N) {u ψ : ℝ} {L : ℂ} (hψ : |ψ - arg a| ≤ 2 * π - δ₁)
    (hc : 1 / 2 ≤ Real.cos (arg a)) (hx : Real.exp u ≤ 2)
    (hL : Real.exp u * Real.cos ψ ≤ Real.cos (arg a))
    (hlim : Tendsto (fun t : ℝ => etaRW a K (wOf (arg a) (u - t) ψ)) atTop (𝓝 L)) :
    ‖L - etaRW a K (wOf (arg a) u ψ)‖ ≤
      remC a * b * Real.exp (-(‖a‖ * Fr (arg a) u ψ)) * (2 * Real.sqrt 3 * Real.exp (1 / 2)) := by
  set θ := arg a
  have hγ0 : (fun t : ℝ => wOf θ (u - t) ψ) 0 = wOf θ u ψ := by simp
  have hs3 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have key := path_ray h (γ := fun t : ℝ => wOf θ (u - t) ψ) (γ' := fun _ => -1)
    (β := fun t => Real.sqrt 3 * Real.exp (-(t - 1) / 2))
    (m := fun t => -(2 * Real.sqrt 3) * Real.exp (-(t - 1) / 2))
    (J := 2 * Real.sqrt 3 * Real.exp (1 / 2)) (L := L)
    (fun t _ => by
      have : (fun t : ℝ => wOf θ (u - t) ψ) = fun t : ℝ => wOf θ u ψ + ((-t : ℝ) : ℂ) := by
        funext t; rw [sub_eq_add_neg]; exact wOf_add_re θ u ψ (-t)
      rw [this]
      simpa using (((hasDerivAt_id' t).neg).ofReal_comp).const_add (wOf θ u ψ))
    (fun t _ => mem_etaOm_of_strip h (by simpa using hψ))
    (fun t _ => by
      have h1 : HasDerivAt (fun t : ℝ => -(t - 1) / 2) (-1 / 2) t := by
        have := (((hasDerivAt_id' t).sub_const 1).neg).div_const 2
        exact this
      have h2 := (h1.exp).const_mul (-(2 * Real.sqrt 3))
      refine h2.congr_deriv ?_
      ring)
    ?_ (fun t _ => by
      have := Real.exp_pos (-(t - 1) / 2)
      have e0 : Real.exp (-((0 : ℝ) - 1) / 2) = Real.exp (1 / 2) := by congr 1; ring
      simp only [e0]
      nlinarith) hlim
  · simp only [sub_zero] at key
    rw [re_mul_phiW_wOf h.ha] at key
    exact key
  · intro t ht
    simp only [hγ0, norm_neg, norm_one, mul_one]
    rw [re_mul_phiW_wOf h.ha, re_mul_phiW_wOf h.ha]
    have hB := h.hB1 (wOf θ (u - t) ψ) (by simpa using hψ)
    rw [wOf_re] at hB
    have hxt : Real.exp (u - t) ≤ 2 := (Real.exp_le_exp.mpr (by linarith)).trans hx
    have hsq : Real.sqrt (1 + Real.exp (u - t)) ≤ Real.sqrt 3 :=
      Real.sqrt_le_sqrt (by linarith)
    have hc0 : 0 ≤ Real.cos θ := by linarith
    have hgain := fr_left_gain (θ := θ) hL ht
    have hF0 := fr_left hc0 hL ht
    have hlow : (t - 1) / 2 ≤ Fr θ (u - t) ψ - Fr θ u ψ := by
      have he : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
      rcases le_total t 1 with ht1 | ht1
      · linarith
      · nlinarith
    have hexp : Real.exp (-(‖a‖ * Fr θ (u - t) ψ - ‖a‖ * Fr θ u ψ)) ≤
        Real.exp (-(t - 1) / 2) := by
      refine Real.exp_le_exp.mpr ?_
      have := h.hA
      nlinarith
    calc ‖remB a K (wOf θ (u - t) ψ)‖ *
          Real.exp (-(‖a‖ * Fr θ (u - t) ψ - ‖a‖ * Fr θ u ψ))
        ≤ b * Real.sqrt 3 * Real.exp (-(t - 1) / 2) :=
          mul_le_mul (hB.trans (mul_le_mul_of_nonneg_left hsq h.hb)) hexp (Real.exp_pos _).le
            (mul_nonneg h.hb hs3)
      _ = _ := by ring

/-- The constant of the upward ray. -/
noncomputable def upJ (σ : ℝ) (N : ℕ) : ℝ := 4 * (N ! * (4 / σ) ^ N * Real.exp (2 * σ)) / σ

theorem pow_le_upJ {σ : ℝ} (hσ : 0 < σ) (N : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (8 + τ) ^ N ≤ N ! * (4 / σ) ^ N * Real.exp (2 * σ) * Real.exp (σ * τ / 4) := by
  have hy : 0 ≤ σ * (8 + τ) / 4 := by positivity
  have h1 := Real.pow_div_factorial_le_exp (σ * (8 + τ) / 4) hy N
  rw [div_le_iff₀ (by positivity)] at h1
  have he : Real.exp (σ * (8 + τ) / 4) = Real.exp (2 * σ) * Real.exp (σ * τ / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : (8 + τ) ^ N = (4 / σ) ^ N * (σ * (8 + τ) / 4) ^ N := by
    rw [← mul_pow]; congr 1; field_simp
  rw [he] at h1
  rw [h2]
  calc (4 / σ) ^ N * (σ * (8 + τ) / 4) ^ N
      ≤ (4 / σ) ^ N * (Real.exp (2 * σ) * Real.exp (σ * τ / 4) * N !) := by gcongr
    _ = _ := by ring

/-- **The upward ray** (`sin θ ≥ σ > 0`) from a point with `u ≤ −2`, `e^u ≤ σ/2`. -/
theorem ray_up (h : RemCtx a K δ₁ b N) {u ψ σ : ℝ} {L : ℂ} (hψ : |ψ - arg a| ≤ 2 * π)
    (hσ : 0 < σ) (hs : σ ≤ Real.sin (arg a)) (hu : u ≤ -2) (hx : Real.exp u ≤ σ / 2)
    (hlim : Tendsto (fun τ : ℝ => etaRW a K (wOf (arg a) u (ψ + τ))) atTop (𝓝 L)) :
    ‖L - etaRW a K (wOf (arg a) u ψ)‖ ≤
      remC a * b * Real.exp (-(‖a‖ * Fr (arg a) u ψ)) * upJ σ N := by
  set θ := arg a
  set C := (N ! : ℝ) * (4 / σ) ^ N * Real.exp (2 * σ) with hC
  have hC0 : 0 ≤ C := by positivity
  have hγ0 : (fun τ : ℝ => wOf θ u (ψ + τ)) 0 = wOf θ u ψ := by simp
  have key := path_ray h (γ := fun τ : ℝ => wOf θ u (ψ + τ)) (γ' := fun _ => I)
    (β := fun τ => C * Real.exp (-(σ * τ / 4)))
    (m := fun τ => -(4 * C / σ) * Real.exp (-(σ * τ / 4))) (J := upJ σ N) (L := L)
    (fun τ _ => by
      have : (fun τ : ℝ => wOf θ u (ψ + τ)) = fun τ : ℝ => wOf θ u ψ + (τ : ℂ) * I := by
        funext τ; exact wOf_add_im θ u ψ τ
      rw [this]
      simpa using (((hasDerivAt_id' τ).ofReal_comp).mul_const I).const_add (wOf θ u ψ))
    (fun τ _ => Or.inr (by rw [wOf_re]; linarith))
    (fun τ _ => by
      have h1 : HasDerivAt (fun τ : ℝ => -(σ * τ / 4)) (-(σ / 4)) τ := by
        have := ((((hasDerivAt_id' τ).const_mul σ).div_const 4).neg)
        exact this.congr_deriv (by ring)
      have h2 := (h1.exp).const_mul (-(4 * C / σ))
      refine h2.congr_deriv ?_
      field_simp)
    ?_ (fun τ _ => by
      have := Real.exp_pos (-(σ * τ / 4))
      have hpos : 0 ≤ 4 * C / σ := by positivity
      simp only [mul_zero, zero_div, neg_zero, Real.exp_zero]
      rw [upJ, ← hC]
      nlinarith) hlim
  · simp only [add_zero] at key
    rw [re_mul_phiW_wOf h.ha] at key
    exact key
  · intro τ hτ
    simp only [hγ0, Complex.norm_I, mul_one]
    rw [re_mul_phiW_wOf h.ha, re_mul_phiW_wOf h.ha]
    have hB := h.hB2 (wOf θ u (ψ + τ)) (by rw [wOf_re]; exact hu)
    rw [wOf_im] at hB
    have habs : 1 + |ψ + τ - θ| ≤ 8 + τ := by
      have h1 : |ψ + τ - θ| ≤ |ψ - θ| + |τ| := by
        have := abs_add_le (ψ - θ) τ
        rwa [show ψ - θ + τ = ψ + τ - θ by ring] at this
      rw [abs_of_nonneg hτ] at h1
      have := Real.pi_lt_d2
      linarith
    have hpow : (1 + |ψ + τ - θ|) ^ N ≤ C * Real.exp (σ * τ / 4) :=
      (pow_le_pow_left₀ (by positivity) habs N).trans (pow_le_upJ hσ N hτ)
    -- the gain `(σ/2) τ`
    have hgain : σ / 2 * τ ≤ Fr θ u (ψ + τ) - Fr θ u ψ := by
      have hmono : MonotoneOn (fun r => Fr θ u r - σ / 2 * r) (Icc ψ (ψ + τ)) := by
        have hd : ∀ r, HasDerivAt (fun r => Fr θ u r - σ / 2 * r)
            (Real.sin θ - Real.exp u * Real.sin r - σ / 2) r := fun r => by
          have := (hasDerivAt_fr_psi θ u r).sub ((hasDerivAt_id' r).const_mul (σ / 2))
          exact this.congr_deriv (by ring)
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun r _ => (hd r).continuousAt.continuousWithinAt)
          (fun r _ => (hd r).differentiableAt.differentiableWithinAt) ?_
        intro r _
        rw [(hd r).deriv]
        have h1 : Real.exp u * Real.sin r ≤ Real.exp u := by
          have := Real.sin_le_one r
          nlinarith [Real.exp_pos u]
        linarith
      have := hmono (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
        (by linarith : ψ ≤ ψ + τ)
      simp only at this
      linarith
    have hexp : Real.exp (-(‖a‖ * Fr θ u (ψ + τ) - ‖a‖ * Fr θ u ψ)) ≤
        Real.exp (-(σ * τ / 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have := h.hA
      have h0 : 0 ≤ σ / 2 * τ := by positivity
      nlinarith
    have he2 : Real.exp (σ * τ / 4) * Real.exp (-(σ * τ / 2)) = Real.exp (-(σ * τ / 4)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ‖remB a K (wOf θ u (ψ + τ))‖ *
          Real.exp (-(‖a‖ * Fr θ u (ψ + τ) - ‖a‖ * Fr θ u ψ))
        ≤ b * (C * Real.exp (σ * τ / 4)) * Real.exp (-(σ * τ / 2)) :=
          mul_le_mul (hB.trans (mul_le_mul_of_nonneg_left hpow h.hb)) hexp (Real.exp_pos _).le
            (mul_nonneg h.hb (by positivity))
      _ = b * (C * Real.exp (-(σ * τ / 4))) := by rw [← he2]; ring

end Azurite.DLMF
