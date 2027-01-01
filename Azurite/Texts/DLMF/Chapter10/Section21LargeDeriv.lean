/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21LargeZero
public import Azurite.Texts.DLMF.Chapter10.Section19TransDerivMain

@[expose] public section

/-!
# `𝒞′_ν(ρ_ν(t))` for large `ν` (DLMF 10.21.23, 10.21.34, 10.21.35)

The derivative expansion 10.19.12 (uniform form `transJYD_unif`) gives
`𝒞′_ν(ν + aw) = 2^{1/3}ε Ψ_N(a) + O(ε^{N+2})`, `Ψ_N = B′_t ∑_{k ≤ N} R_k εᵏ + ε B_t ∑_{k<N} S_k εᵏ`
(`cylD_expansion`). At the zero `a*` of `besselRho_large`, `Ψ_N(a*) = Ψ_N(α + δ_N) + O(ε^{N+1})`
(`Ψ` is Lipschitz, `zChain_lipschitz`), and `Ψ_N(α + δ_N) = B′_t(α) ∑ β_k εᵏ + O(ε^{N+1})`
(`zero_residual`); with `B′_t(α) = 2^{1/3}/(πM)` this is 10.21.23.
-/

open Filter Topology Set Complex
open scoped Real

namespace Azurite.DLMF

/-! ### The derivative expansion on the real axis -/

theorem transJYD_real {A : ℝ} (hA : 0 ≤ A) (n : ℕ) :
    ∃ C R : ℝ, 0 < R ∧ ∀ a : ℝ, |a| ≤ A → ∀ ν : ℝ, R ≤ ν →
      ‖deriv (besselJ ν) ((ν + a * ν ^ (1 / 3 : ℝ) : ℝ) : ℂ) -
          (-((cbrt2 : ℂ) ^ 2 * (((ν ^ (1 / 3 : ℝ) : ℝ) : ℂ))⁻¹ ^ 2 * airyAiD (-(cbrt2 * (a : ℂ))) *
              ∑ k ∈ Finset.range n, tlEval (transRq k) a * ((((ν ^ (1 / 3 : ℝ) : ℝ) : ℂ))⁻¹ ^ 2) ^ k) +
            (cbrt2 : ℂ) * ((((ν ^ (1 / 3 : ℝ) : ℝ) : ℂ))⁻¹ ^ 2) ^ 2 * airyAi (-(cbrt2 * (a : ℂ))) *
              ∑ k ∈ Finset.range n, tlEval (transSq k) a * ((((ν ^ (1 / 3 : ℝ) : ℝ) : ℂ))⁻¹ ^ 2) ^ k)‖ ≤
        C * (ν ^ (1 / 3 : ℝ))⁻¹ ^ (2 * n + 2) ∧
      ‖deriv (besselY ν) ((ν + a * ν ^ (1 / 3 : ℝ) : ℝ) : ℂ) -
          ((cbrt2 : ℂ) ^ 2 * (((ν ^ (1 / 3 : ℝ) : ℝ) : ℂ))⁻¹ ^ 2 * airyBiD (-(cbrt2 * (a : ℂ))) *
              ∑ k ∈ Finset.range n, tlEval (transRq k) a * ((((ν ^ (1 / 3 : ℝ) : ℝ) : ℂ))⁻¹ ^ 2) ^ k -
            (cbrt2 : ℂ) * ((((ν ^ (1 / 3 : ℝ) : ℝ) : ℂ))⁻¹ ^ 2) ^ 2 * airyBi (-(cbrt2 * (a : ℂ))) *
              ∑ k ∈ Finset.range n, tlEval (transSq k) a * ((((ν ^ (1 / 3 : ℝ) : ℝ) : ℂ))⁻¹ ^ 2) ^ k)‖ ≤
        C * (ν ^ (1 / 3 : ℝ))⁻¹ ^ (2 * n + 2) := by
  obtain ⟨C, R, h⟩ := transJYD_unif (δ := π / 2) (by positivity) le_rfl hA n
  refine ⟨C, max R 1, by positivity, fun a ha ν hν => ?_⟩
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hν)
  have := h a (by rwa [Complex.norm_real, Real.norm_eq_abs]) ν
    (by rw [arg_ofReal_of_nonneg hν0.le]; simp)
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]; exact (le_max_left _ _).trans hν)
  rwa [cpow_third_ofReal hν0.le, transX_ofReal hν0.le, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (rpow_third_pos hν0)] at this

/-- **`𝒞′_ν(ν + aν^{1/3}) = 2^{1/3}ε Ψ_N(a) + O(ε^{N+2})`**, uniformly in `|a| ≤ A`. -/
theorem cylD_expansion (t : ℝ) (N : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C R : ℝ, 0 < R ∧ ∀ a : ℝ, |a| ≤ A → ∀ ν : ℝ, R ≤ ν → 0 < ν + a * ν ^ (1 / 3 : ℝ) →
      ‖deriv (cylinderCt ν t) ((ν + a * ν ^ (1 / 3 : ℝ) : ℝ) : ℂ) -
          (cbrt2 : ℂ) * (((ν ^ (1 / 3 : ℝ))⁻¹ ^ 2 : ℝ) : ℂ) *
            zChain (zB t) (zBD t) zInD N ((ν ^ (1 / 3 : ℝ))⁻¹ ^ 2) 0 a‖ ≤
        C * (ν ^ (1 / 3 : ℝ))⁻¹ ^ (2 * N + 4) := by
  obtain ⟨C, R, hR, h⟩ := transJYD_real hA (N + 1)
  obtain ⟨L, hL⟩ := zB_bound A
  refine ⟨2 * |C| + cbrt2 * |L| * tlAbs (transSq N) A, R, hR, fun a ha ν hν hx => ?_⟩
  have hν0 : 0 < ν := hR.trans_le hν
  obtain ⟨hJ, hY⟩ := h a ha ν hν
  set w := ν ^ (1 / 3 : ℝ) with hwdef
  have hw : 0 < w := rpow_third_pos hν0
  set W : ℂ := ((w : ℝ) : ℂ)⁻¹ with hW
  rw [(hasDerivAt_cylinderCt_ofReal ν t hx).deriv, zChain_zInD]
  set Ai := airyAi (-(cbrt2 * (a : ℂ)))
  set Bi := airyBi (-(cbrt2 * (a : ℂ)))
  set AiD := airyAiD (-(cbrt2 * (a : ℂ)))
  set BiD := airyBiD (-(cbrt2 * (a : ℂ)))
  set SR := ∑ k ∈ Finset.range (N + 1), tlEval (transRq k) a * (W ^ 2) ^ k
  set SS := ∑ k ∈ Finset.range N, tlEval (transSq k) a * (W ^ 2) ^ k
  set co : ℂ := ((Real.cos (π * t) : ℝ) : ℂ)
  set si : ℂ := ((Real.sin (π * t) : ℝ) : ℂ)
  have hSS : ∑ k ∈ Finset.range (N + 1), tlEval (transSq k) a * (W ^ 2) ^ k =
      SS + tlEval (transSq N) a * (W ^ 2) ^ N := Finset.sum_range_succ _ _
  rw [hSS] at hJ hY
  set J' := deriv (besselJ ν) ((ν + a * w : ℝ) : ℂ)
  set Y' := deriv (besselY ν) ((ν + a * w : ℝ) : ℂ)
  have hε : ((((w⁻¹ ^ 2 : ℝ)) : ℂ)) = W ^ 2 := by rw [hW]; push_cast; ring
  simp only [hε]
  have key : J' * co + Y' * si - (cbrt2 : ℂ) * W ^ 2 *
        (zBD t a * ∑ k ∈ Finset.range (N + 1), tlEval (transRq k) a * (W ^ 2) ^ k +
          W ^ 2 * zB t a * ∑ k ∈ Finset.range N, tlEval (transSq k) a * (W ^ 2) ^ k) =
      (J' - (-((cbrt2 : ℂ) ^ 2 * W ^ 2 * AiD * SR) + (cbrt2 : ℂ) * (W ^ 2) ^ 2 * Ai *
          (SS + tlEval (transSq N) a * (W ^ 2) ^ N))) * co +
        (Y' - ((cbrt2 : ℂ) ^ 2 * W ^ 2 * BiD * SR - (cbrt2 : ℂ) * (W ^ 2) ^ 2 * Bi *
          (SS + tlEval (transSq N) a * (W ^ 2) ^ N))) * si +
        (cbrt2 : ℂ) * (W ^ 2) ^ 2 * zB t a * (tlEval (transSq N) a * (W ^ 2) ^ N) := by
    simp only [zB, zBD]
    ring
  rw [key]
  have hco : ‖co‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  have hsi : ‖si‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _
  have hWn : ‖W‖ = w⁻¹ := by rw [hW, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw]
  have hS : ‖tlEval (transSq N) (a : ℂ)‖ ≤ tlAbs (transSq N) A :=
    norm_tlEval_le _ (by rwa [Complex.norm_real, Real.norm_eq_abs])
  have hBn : ‖zB t a‖ ≤ |L| := (hL t a ha).1.trans (le_abs_self _)
  have h3 : ‖(cbrt2 : ℂ) * (W ^ 2) ^ 2 * zB t a * (tlEval (transSq N) a * (W ^ 2) ^ N)‖ ≤
      cbrt2 * |L| * tlAbs (transSq N) A * w⁻¹ ^ (2 * N + 4) := by
    simp only [norm_mul, norm_pow, hWn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos cbrt2_pos]
    have e : w⁻¹ ^ (2 * N + 4) = (w⁻¹ ^ 2) ^ 2 * (w⁻¹ ^ 2) ^ N := by
      rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
    rw [e]
    have hX : 0 ≤ (w⁻¹ ^ 2) ^ N := by positivity
    have hm := mul_le_mul hBn (mul_le_mul_of_nonneg_right hS hX) (mul_nonneg (norm_nonneg _) hX)
      (abs_nonneg _)
    have hc3 : 0 ≤ cbrt2 * (w⁻¹ ^ 2) ^ 2 := mul_nonneg cbrt2_pos.le (by positivity)
    calc cbrt2 * (w⁻¹ ^ 2) ^ 2 * ‖zB t a‖ * (‖tlEval (transSq N) (a : ℂ)‖ * (w⁻¹ ^ 2) ^ N)
        = cbrt2 * (w⁻¹ ^ 2) ^ 2 * (‖zB t a‖ * (‖tlEval (transSq N) (a : ℂ)‖ * (w⁻¹ ^ 2) ^ N)) := by ring
      _ ≤ cbrt2 * (w⁻¹ ^ 2) ^ 2 * (|L| * (tlAbs (transSq N) A * (w⁻¹ ^ 2) ^ N)) :=
        mul_le_mul_of_nonneg_left hm hc3
      _ = _ := by ring
  have hC : C * w⁻¹ ^ (2 * (N + 1) + 2) ≤ |C| * w⁻¹ ^ (2 * N + 4) := by
    rw [show 2 * (N + 1) + 2 = 2 * N + 4 by ring]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have h1 : ‖(J' - (-((cbrt2 : ℂ) ^ 2 * W ^ 2 * AiD * SR) + (cbrt2 : ℂ) * (W ^ 2) ^ 2 * Ai *
      (SS + tlEval (transSq N) a * (W ^ 2) ^ N))) * co‖ ≤ |C| * w⁻¹ ^ (2 * N + 4) := by
    rw [norm_mul]
    exact (mul_le_mul hJ hco (norm_nonneg _) ((norm_nonneg _).trans hJ)).trans
      (by rw [mul_one]; exact hC)
  have h2 : ‖(Y' - ((cbrt2 : ℂ) ^ 2 * W ^ 2 * BiD * SR - (cbrt2 : ℂ) * (W ^ 2) ^ 2 * Bi *
      (SS + tlEval (transSq N) a * (W ^ 2) ^ N))) * si‖ ≤ |C| * w⁻¹ ^ (2 * N + 4) := by
    rw [norm_mul]
    exact (mul_le_mul hY hsi (norm_nonneg _) ((norm_nonneg _).trans hY)).trans
      (by rw [mul_one]; exact hC)
  calc _ ≤ |C| * w⁻¹ ^ (2 * N + 4) + |C| * w⁻¹ ^ (2 * N + 4) +
        cbrt2 * |L| * tlAbs (transSq N) A * w⁻¹ ^ (2 * N + 4) :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
    _ = _ := by ring

/-! ### Lipschitz bound for the chain -/

theorem norm_zChain_le {B B' : ℝ → ℂ} {L A : ℝ} (inp : ℕ → QPoly × QPoly) (N m : ℕ) {x ε : ℝ}
    (hx : |x| ≤ A) (hε : |ε| ≤ 1) (hB : ‖B x‖ ≤ L) (hB' : ‖B' x‖ ≤ L) :
    ‖zChain B B' inp N ε m x‖ ≤ L * ∑ j ∈ Finset.range (N + 1),
      (tlAbs (zpDPow m (inp j)).1 A + tlAbs (zpDPow m (inp j)).2 A) := by
  rw [zChain, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hp := norm_pairEval_le (zpDPow m (inp j)) hx hB hB'
  calc |ε| ^ j * ‖pairEval B B' (zpDPow m (inp j)) x‖ ≤ 1 * (L * (tlAbs (zpDPow m (inp j)).1 A +
        tlAbs (zpDPow m (inp j)).2 A)) :=
        mul_le_mul (pow_le_one₀ (abs_nonneg _) hε) hp (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem zChain_lipschitz {B B' : ℝ → ℂ} {L A : ℝ} (hB : ∀ x, HasDerivAt B (B' x) x)
    (hB' : ∀ x, HasDerivAt B' (-2 * x * B x) x) (hL : ∀ x : ℝ, |x| ≤ A → ‖B x‖ ≤ L ∧ ‖B' x‖ ≤ L)
    (inp : ℕ → QPoly × QPoly) (N : ℕ) {ε x y : ℝ} (hε : |ε| ≤ 1) (hx : |x| ≤ A) (hy : |y| ≤ A) :
    ‖zChain B B' inp N ε 0 y - zChain B B' inp N ε 0 x‖ ≤
      L * (∑ j ∈ Finset.range (N + 1),
        (tlAbs (zpDPow 1 (inp j)).1 A + tlAbs (zpDPow 1 (inp j)).2 A)) * |y - x| := by
  have := (convex_Icc (-A) A).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := zChain B B' inp N ε 0) (f' := zChain B B' inp N ε 1)
    (fun z _ => (hasDerivAt_zChain hB hB' inp N ε 0 z).hasDerivWithinAt)
    (fun z hz => norm_zChain_le inp N 1 (abs_le.2 hz) hε (hL z (abs_le.2 hz)).1
      (hL z (abs_le.2 hz)).2) (abs_le.1 hx) (abs_le.1 hy)
  simpa [Real.norm_eq_abs] using this

/-! ### `𝒞′_ν` at the zero -/

set_option maxHeartbeats 1000000 in
/-- **`𝒞′_ν(ρ_ν(t)) = 2^{1/3}ε B′_t(α) ∑_{k ≤ N} β_k εᵏ + O(ε^{N+2})`**, `ε = ν^{−2/3}`. -/
theorem besselRhoD_large {t : ℝ} (ht : 0 < t) (N : ℕ) :
    ∃ C R : ℝ, 0 < R ∧ ∀ ν : ℝ, R ≤ ν →
      ‖deriv (cylinderCt ν t) (besselRho ν t) -
          (cbrt2 : ℂ) * (((ν ^ (1 / 3 : ℝ))⁻¹ ^ 2 : ℝ) : ℂ) *
            ((cbrt2 / (π * airyM (-(cbrt2 * besselZeroAlpha t))) : ℝ) : ℂ) *
            ∑ k ∈ Finset.range (N + 1), tlEval (besselZeroB k) (besselZeroAlpha t) *
              ((((ν ^ (1 / 3 : ℝ))⁻¹ ^ 2 : ℝ)) : ℂ) ^ k‖ ≤
        C * ((ν ^ (1 / 3 : ℝ))⁻¹ ^ 2) ^ (N + 2) := by
  set α := besselZeroAlpha t
  set A2 := |α| + 2 with hA2
  have hA2p : 0 < A2 := by positivity
  set b := cbrt2 / (π * airyM (-(cbrt2 * α)))
  have hbα : zBD t α = (b : ℂ) := zBD_besselZeroAlpha ht
  obtain ⟨L0, hL0⟩ := zB_bound (A2 + 1)
  set L := |L0|
  have hL : 0 ≤ L := abs_nonneg _
  have hLb : ∀ x : ℝ, |x| ≤ A2 + 1 → ‖zB t x‖ ≤ L ∧ ‖zBD t x‖ ≤ L := fun x hx =>
    ⟨(hL0 t x hx).1.trans (le_abs_self _), (hL0 t x hx).2.trans (le_abs_self _)⟩
  obtain ⟨M, R0, hR0, hloc⟩ := besselRho_large ht N
  obtain ⟨Kr, εr, hεr, hres⟩ := zero_residual N (abs_nonneg α)
  obtain ⟨Cd, Rd, hRd, hcyl⟩ := cylD_expansion t N hA2p.le
  set K' := ∑ j ∈ Finset.range (N + 1),
    (tlAbs (zpDPow 1 (zInD j)).1 A2 + tlAbs (zpDPow 1 (zInD j)).2 A2)
  have hK' : 0 ≤ K' := Finset.sum_nonneg fun j _ =>
    add_nonneg (tlAbs_nonneg _ hA2p.le) (tlAbs_nonneg _ hA2p.le)
  set ε1 := min (min εr 1) (1 / (|M| + 1))
  have hε1 : 0 < ε1 := lt_min (lt_min hεr one_pos) (by positivity)
  set T := max 1 (1 / ε1)
  have hT1 : 1 ≤ T := le_max_left _ _
  refine ⟨|Cd| + cbrt2 * L * (K' * |M| + |Kr|), max (max R0 Rd) (T ^ 3),
    lt_of_lt_of_le hR0 ((le_max_left _ _).trans (le_max_left _ _)), fun ν hν => ?_⟩
  have hν0' : R0 ≤ ν := (le_max_left _ _).trans ((le_max_left _ _).trans hν)
  have hνd : Rd ≤ ν := (le_max_right _ _).trans ((le_max_left _ _).trans hν)
  have hν0 : 0 < ν := hR0.trans_le hν0'
  set w := ν ^ (1 / 3 : ℝ) with hwdef
  have hw : 0 < w := rpow_third_pos hν0
  have hwT : T ≤ w := le_rpow_third (by linarith only [hT1]) ((le_max_right _ _).trans hν)
  have hwi : 0 < w⁻¹ := inv_pos.2 hw
  have hwi1 : w⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hT1.trans hwT)
  have hwε1 : w⁻¹ ≤ ε1 := by
    rw [inv_le_comm₀ hw hε1]
    exact (by rw [one_div] : ε1⁻¹ = 1 / ε1) ▸ ((le_max_right 1 (1 / ε1)).trans hwT)
  set ε := w⁻¹ ^ 2 with hεdef
  have hε0 : 0 < ε := by positivity
  have hεε1 : ε ≤ ε1 := (pow_le_of_le_one hwi.le hwi1 (by norm_num)).trans hwε1
  have hε1' : ε ≤ 1 := hεε1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεr' : |ε| ≤ εr := by
    rw [abs_of_pos hε0]; exact hεε1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεM : ε * (|M| + 1) ≤ 1 := (le_div_iff₀ (by positivity)).1 (hεε1.trans (min_le_right _ _))
  obtain ⟨a, ha, hρ⟩ := hloc ν hν0'
  set δ := zDeltaR N α ε
  set x0 := α + δ with hx0
  obtain ⟨hδ1, -, hβ⟩ := hres (zB t) (zBD t) L (hasDerivAt_zB t) (hasDerivAt_zBD t)
    (fun x hx => hLb x (by rw [hA2]; linarith only [hx])) α ε le_rfl (zB_besselZeroAlpha ht) hεr'
  rw [← zChain_zInD, hbα, abs_of_pos hε0] at hβ
  set E := ε ^ (N + 1)
  have hE0 : 0 < E := by positivity
  have hEε : E ≤ ε := pow_le_of_le_one hε0.le hε1' (by omega)
  have haM : |a - x0| ≤ |M| * E := ha.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hE0.le)
  have haM1 : |a - x0| ≤ 1 := by
    have : |M| * E ≤ |M| * ε := mul_le_mul_of_nonneg_left hEε (abs_nonneg _)
    linarith only [haM, this, hεM, hε0]
  have hx0A : |x0| ≤ A2 := by
    have := abs_add_le α δ; rw [hA2]; linarith only [this, hδ1]
  have haA : |a| ≤ A2 := by
    have h1 := abs_sub_abs_le_abs_sub a x0
    have h2 := abs_add_le α δ
    rw [hA2]; linarith only [h1, h2, hδ1, haM1]
  have hxpos : 0 < ν + a * w := hρ ▸ besselRho_pos hν0.le ht
  have hC := hcyl a haA ν hνd hxpos
  rw [← hρ] at hC
  have hlip := zChain_lipschitz (hasDerivAt_zB t) (hasDerivAt_zBD t)
    (fun x hx => hLb x (by linarith only [hx])) zInD N (by rw [abs_of_pos hε0]; exact hε1')
    hx0A haA
  set Ψ := zChain (zB t) (zBD t) zInD N ε 0
  set S := ∑ k ∈ Finset.range (N + 1), tlEval (besselZeroB k) α * (ε : ℂ) ^ k
  have hwE : w⁻¹ ^ (2 * N + 4) = ε * E := by
    show w⁻¹ ^ (2 * N + 4) = w⁻¹ ^ 2 * (w⁻¹ ^ 2) ^ (N + 1)
    rw [← pow_mul, ← pow_add]; ring_nf
  rw [hwE] at hC
  have e : deriv (cylinderCt ν t) (besselRho ν t) - (cbrt2 : ℂ) * (ε : ℂ) * (b : ℂ) * S =
      (deriv (cylinderCt ν t) (besselRho ν t) - (cbrt2 : ℂ) * (ε : ℂ) * Ψ a) +
        (cbrt2 : ℂ) * (ε : ℂ) * (Ψ a - Ψ x0) + (cbrt2 : ℂ) * (ε : ℂ) * (Ψ x0 - (b : ℂ) * S) := by
    ring
  have hcε : ‖(cbrt2 : ℂ) * (ε : ℂ)‖ = cbrt2 * ε := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos cbrt2_pos, abs_of_pos hε0]
  rw [e]
  have h2 : ‖(cbrt2 : ℂ) * (ε : ℂ) * (Ψ a - Ψ x0)‖ ≤ cbrt2 * ε * (L * K' * (|M| * E)) := by
    rw [norm_mul, hcε]
    exact mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left haM
      (mul_nonneg hL hK'))) (mul_nonneg cbrt2_pos.le hε0.le)
  have h3 : ‖(cbrt2 : ℂ) * (ε : ℂ) * (Ψ x0 - (b : ℂ) * S)‖ ≤ cbrt2 * ε * (L * |Kr| * E) := by
    rw [norm_mul, hcε]
    refine mul_le_mul_of_nonneg_left (hβ.trans ?_) (mul_nonneg cbrt2_pos.le hε0.le)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) hL) hE0.le
  have h1 : ‖deriv (cylinderCt ν t) (besselRho ν t) - (cbrt2 : ℂ) * (ε : ℂ) * Ψ a‖ ≤
      |Cd| * (ε * E) := hC.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hfin : ε ^ (N + 2) = ε * E := by ring
  rw [hfin]
  calc _ ≤ |Cd| * (ε * E) + cbrt2 * ε * (L * K' * (|M| * E)) + cbrt2 * ε * (L * |Kr| * E) :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
    _ = _ := by ring

/-! ### The DLMF forms -/

/-- `β_k` evaluated at `α`. -/
noncomputable def zeroCoeffB (k : ℕ) (α : ℝ) : ℝ := (tlEval (besselZeroB k) α).re

theorem tlEval_ofReal_eq (p : QPoly) (x : ℝ) : tlEval p x = (((tlEval p x).re : ℝ) : ℂ) :=
  Complex.ext (by simp) (by simp [tlEval_ofReal_im])

theorem two_div_rpow_two_thirds {ν : ℝ} (hν : 0 < ν) :
    (2 / ν) ^ (2 / 3 : ℝ) = cbrt2 ^ 2 * (ν ^ (1 / 3 : ℝ))⁻¹ ^ 2 := by
  rw [Real.div_rpow (by norm_num) hν.le, cbrt2]
  have h1 : (2 : ℝ) ^ (2 / 3 : ℝ) = ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h2 : ν ^ (2 / 3 : ℝ) = (ν ^ (1 / 3 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hν.le]; norm_num
  rw [h1, h2, inv_pow, div_eq_mul_inv]

theorem inv_rpow_two_k_third {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    1 / ν ^ (2 * k / 3 : ℝ) = ((ν ^ (1 / 3 : ℝ))⁻¹ ^ 2) ^ k := by
  have := div_rpow_two_k_third hν k
  rw [div_eq_mul_one_div] at this
  exact mul_left_cancel₀ hν.ne' this

/-- **DLMF 10.21.23**: `𝒞′_ν(ρ_ν(t)) ∼ (2/ν)^{2/3}/(πM(−2^{1/3}α)) ∑_k β_k ν^{−2k/3}`
(`β_k = besselZeroB k`, printed values 10.21.26). -/
theorem dlmf_10_21_23 {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ∃ C R : ℝ, ∀ ν : ℝ, R ≤ ν →
      ‖deriv (cylinderCt ν t) (besselRho ν t) -
          (((2 / ν) ^ (2 / 3 : ℝ) / (π * airyM (-(cbrt2 * besselZeroAlpha t))) *
            ∑ k ∈ Finset.range n, zeroCoeffB k (besselZeroAlpha t) / ν ^ (2 * k / 3 : ℝ) : ℝ) : ℂ)‖ ≤
        C * ((2 / ν) ^ (2 / 3 : ℝ) / ν ^ (2 * n / 3 : ℝ)) := by
  set α := besselZeroAlpha t
  set Mα := airyM (-(cbrt2 * α))
  have hMα : 0 < Mα := airyM_pos _
  obtain ⟨C, R, hR, h⟩ := besselRhoD_large ht n
  have hc2 : 0 < cbrt2 ^ 2 := by have := cbrt2_pos; positivity
  refine ⟨|C| / cbrt2 ^ 2 + |zeroCoeffB n α| / (π * Mα), max R 1, fun ν hν => ?_⟩
  have hν0 : 0 < ν := hR.trans_le ((le_max_left _ _).trans hν)
  have hm := h ν ((le_max_left _ _).trans hν)
  set ε := (ν ^ (1 / 3 : ℝ))⁻¹ ^ 2 with hεdef
  have hε0 : 0 < ε := by have := rpow_third_pos hν0; positivity
  have hε1 : ε ≤ 1 := by
    have hw1 : 1 ≤ ν ^ (1 / 3 : ℝ) := Real.one_le_rpow ((le_max_right _ _).trans hν) (by norm_num)
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hw1)
  set P := cbrt2 ^ 2 * ε / (π * Mα)
  have hP : (2 / ν) ^ (2 / 3 : ℝ) / (π * Mα) = P := by rw [two_div_rpow_two_thirds hν0]
  have hsum : ∀ m : ℕ, ∑ k ∈ Finset.range m, zeroCoeffB k α / ν ^ (2 * k / 3 : ℝ) =
      ∑ k ∈ Finset.range m, zeroCoeffB k α * ε ^ k := fun m =>
    Finset.sum_congr rfl fun k _ => by rw [div_eq_mul_one_div, inv_rpow_two_k_third hν0]
  have hmain : (cbrt2 : ℂ) * ((ε : ℝ) : ℂ) * ((cbrt2 / (π * Mα) : ℝ) : ℂ) *
      ∑ k ∈ Finset.range (n + 1), tlEval (besselZeroB k) α * ((ε : ℝ) : ℂ) ^ k =
      ((P * ∑ k ∈ Finset.range n, zeroCoeffB k α * ε ^ k : ℝ) : ℂ) +
        ((P * (zeroCoeffB n α * ε ^ n) : ℝ) : ℂ) := by
    have e1 : ∑ k ∈ Finset.range (n + 1), tlEval (besselZeroB k) α * ((ε : ℝ) : ℂ) ^ k =
        ((∑ k ∈ Finset.range (n + 1), zeroCoeffB k α * ε ^ k : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [tlEval_ofReal_eq]; rfl
    rw [e1, Finset.sum_range_succ]
    simp only [P]
    push_cast
    field_simp
  change ‖deriv (cylinderCt ν t) (besselRho ν t) - (cbrt2 : ℂ) * ((ε : ℝ) : ℂ) *
    ((cbrt2 / (π * Mα) : ℝ) : ℂ) * ∑ k ∈ Finset.range (n + 1), tlEval (besselZeroB k) α *
      ((ε : ℝ) : ℂ) ^ k‖ ≤ C * ε ^ (n + 2) at hm
  rw [hmain] at hm
  rw [hP, hsum]
  have hdiff : deriv (cylinderCt ν t) (besselRho ν t) -
      ((P * ∑ k ∈ Finset.range n, zeroCoeffB k α * ε ^ k : ℝ) : ℂ) =
      (deriv (cylinderCt ν t) (besselRho ν t) -
        (((P * ∑ k ∈ Finset.range n, zeroCoeffB k α * ε ^ k : ℝ) : ℂ) +
          ((P * (zeroCoeffB n α * ε ^ n) : ℝ) : ℂ))) + ((P * (zeroCoeffB n α * ε ^ n) : ℝ) : ℂ) := by
    ring
  rw [hdiff]
  have hP0 : 0 ≤ P := by have := Real.pi_pos; positivity
  have ht2 : ‖(((P * (zeroCoeffB n α * ε ^ n)) : ℝ) : ℂ)‖ ≤ P * (|zeroCoeffB n α| * ε ^ n) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hP0, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ε ^ n)]
  have herr : (2 / ν) ^ (2 / 3 : ℝ) / ν ^ (2 * n / 3 : ℝ) = cbrt2 ^ 2 * ε * ε ^ n := by
    rw [div_eq_mul_one_div, inv_rpow_two_k_third hν0, two_div_rpow_two_thirds hν0]
  rw [herr]
  have hCε : C * ε ^ (n + 2) ≤ |C| * ε ^ (n + 1) := by
    calc C * ε ^ (n + 2) ≤ |C| * ε ^ (n + 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |C| * ε ^ (n + 1) := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hε0.le hε1 (by omega)) (abs_nonneg _)
  have hπM : 0 < π * Mα := mul_pos Real.pi_pos hMα
  have e2 : (|C| / cbrt2 ^ 2 + |zeroCoeffB n α| / (π * Mα)) * (cbrt2 ^ 2 * ε * ε ^ n) =
      |C| * ε ^ (n + 1) + P * (|zeroCoeffB n α| * ε ^ n) := by
    have hc0 : cbrt2 ≠ 0 := cbrt2_pos.ne'
    simp only [P]; field_simp; ring
  rw [e2]
  exact (norm_add_le _ _).trans (add_le_add (hm.trans hCε) ht2)

theorem cylinderCt_nat (ν : ℝ) (m : ℕ) :
    cylinderCt ν m = fun z => (-1 : ℂ) ^ m * besselJ ν z := by
  funext z
  rw [dlmf_10_21_4, mul_comm π, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
  push_cast; ring

theorem cylinderCt_half_nat (ν : ℝ) (k : ℕ) :
    cylinderCt ν (((k + 1 : ℕ) : ℝ) - 1 / 2) = fun z => (-1 : ℂ) ^ k * besselY ν z := by
  funext z
  rw [dlmf_10_21_4, show π * (((k + 1 : ℕ) : ℝ) - 1 / 2) = k * π + π / 2 by push_cast; ring,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  push_cast; ring

/-- From `𝒞′ = s·f′` with `s = ±1` to the expansion of `f′`. -/
theorem norm_sign_sub {D T : ℂ} (k : ℕ) :
    ‖D - (-1 : ℂ) ^ k * T‖ = ‖(-1 : ℂ) ^ k * D - T‖ := by
  have e : D - (-1 : ℂ) ^ k * T = (-1 : ℂ) ^ k * ((-1 : ℂ) ^ k * D - T) := by
    rw [mul_sub, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
  rw [e, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- **DLMF 10.21.34**: `J′_ν(j_{ν,m}) ∼ (−1)^m (2/ν)^{2/3}/(πM(a_m)) ∑_k β_k ν^{−2k/3}`,
`β_k` at `α = −2^{−1/3}a_m`. -/
theorem dlmf_10_21_34 {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∃ C R : ℝ, ∀ ν : ℝ, R ≤ ν →
      ‖deriv (besselJ ν) (besselJZero ν m) -
          (((-1) ^ m * (2 / ν) ^ (2 / 3 : ℝ) / (π * airyM (airyZeroA m)) *
            ∑ k ∈ Finset.range n, zeroCoeffB k (-airyZeroA m / cbrt2) / ν ^ (2 * k / 3 : ℝ) : ℝ) : ℂ)‖ ≤
        C * ((2 / ν) ^ (2 / 3 : ℝ) / ν ^ (2 * n / 3 : ℝ)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨C, R, h⟩ := dlmf_10_21_23 hm' n
  refine ⟨C, max R 0, fun ν hν => ?_⟩
  have hν0 : 0 ≤ ν := (le_max_right _ _).trans hν
  have hx := besselRho_pos hν0 hm'
  have hC : deriv (cylinderCt ν m) (besselRho ν m) =
      (-1 : ℂ) ^ m * deriv (besselJ ν) (besselRho ν m) := by
    rw [cylinderCt_nat]; exact deriv_const_mul _ (hasDerivAt_besselJ_ofReal ν hx).differentiableAt
  have := h ν ((le_max_left _ _).trans hν)
  rw [hC, besselZeroAlpha_nat hm,
    show -(cbrt2 * (-airyZeroA m / cbrt2)) = airyZeroA m by field_simp [cbrt2_pos.ne']] at this
  rw [besselJZero, show ((((-1) ^ m * (2 / ν) ^ (2 / 3 : ℝ) / (π * airyM (airyZeroA m)) *
      ∑ k ∈ Finset.range n, zeroCoeffB k (-airyZeroA m / cbrt2) / ν ^ (2 * k / 3 : ℝ) : ℝ)) : ℂ) =
      (-1 : ℂ) ^ m * (((2 / ν) ^ (2 / 3 : ℝ) / (π * airyM (airyZeroA m)) *
      ∑ k ∈ Finset.range n, zeroCoeffB k (-airyZeroA m / cbrt2) / ν ^ (2 * k / 3 : ℝ) : ℝ) : ℂ) by
        push_cast; ring, norm_sign_sub]
  exact this

/-- **DLMF 10.21.35**: `Y′_ν(y_{ν,m}) ∼ (−1)^{m−1} (2/ν)^{2/3}/(πM(b_m)) ∑_k β_k ν^{−2k/3}`,
`β_k` at `α = −2^{−1/3}b_m`. -/
theorem dlmf_10_21_35 {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∃ C R : ℝ, ∀ ν : ℝ, R ≤ ν →
      ‖deriv (besselY ν) (besselYZero ν m) -
          (((-1) ^ (m - 1) * (2 / ν) ^ (2 / 3 : ℝ) / (π * airyM (airyZeroB m)) *
            ∑ k ∈ Finset.range n, zeroCoeffB k (-airyZeroB m / cbrt2) / ν ^ (2 * k / 3 : ℝ) : ℝ) : ℂ)‖ ≤
        C * ((2 / ν) ^ (2 / 3 : ℝ) / ν ^ (2 * n / 3 : ℝ)) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hm' : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) - 1 / 2 := by push_cast; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  obtain ⟨C, R, h⟩ := dlmf_10_21_23 hm' n
  refine ⟨C, max R 0, fun ν hν => ?_⟩
  have hν0 : 0 ≤ ν := (le_max_right _ _).trans hν
  have hx := besselRho_pos hν0 hm'
  have hC : deriv (cylinderCt ν (((j + 1 : ℕ) : ℝ) - 1 / 2)) (besselRho ν (((j + 1 : ℕ) : ℝ) - 1 / 2)) =
      (-1 : ℂ) ^ j * deriv (besselY ν) (besselRho ν (((j + 1 : ℕ) : ℝ) - 1 / 2)) := by
    rw [cylinderCt_half_nat]; exact deriv_const_mul _ (hasDerivAt_besselY_ofReal ν hx).differentiableAt
  have := h ν ((le_max_left _ _).trans hν)
  rw [hC, besselZeroAlpha_half hm,
    show -(cbrt2 * (-airyZeroB (j + 1) / cbrt2)) = airyZeroB (j + 1) by field_simp [cbrt2_pos.ne']]
    at this
  simp only [Nat.add_sub_cancel]
  rw [besselYZero, show ((((-1) ^ j * (2 / ν) ^ (2 / 3 : ℝ) / (π * airyM (airyZeroB (j + 1))) *
      ∑ k ∈ Finset.range n, zeroCoeffB k (-airyZeroB (j + 1) / cbrt2) / ν ^ (2 * k / 3 : ℝ) : ℝ)) : ℂ) =
      (-1 : ℂ) ^ j * (((2 / ν) ^ (2 / 3 : ℝ) / (π * airyM (airyZeroB (j + 1))) *
      ∑ k ∈ Finset.range n, zeroCoeffB k (-airyZeroB (j + 1) / cbrt2) / ν ^ (2 * k / 3 : ℝ) : ℝ) : ℂ) by
        push_cast; ring, norm_sign_sub]
  exact this

end Azurite.DLMF
