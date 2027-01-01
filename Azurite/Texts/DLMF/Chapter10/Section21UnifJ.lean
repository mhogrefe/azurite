/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21UnifJWin
public import Azurite.Texts.DLMF.Chapter10.Section21Sigma

@[expose] public section

/-!
# The zeros `j_{ν,m}` uniformly in `m` (DLMF 10.21.41)

With `W` from `besselWJ_eq` (`n = 3`): the zeros of `J_ν` on `(0, ∞)` are exactly `νz(ζ*_k)`,
`ζ*_k` the zero in the `k`-th window (`J_ν > 0` on `(0, ν]`, none off the windows), the windows move
left as `k` grows and `z` decreases, so the `k`-th of them is `j_{ν,k}` (two increasing
enumerations of one set agree, `strictMono_eq_of_range_eq`). The location of `ζ*_k`
(`UnifJData.locate`) and Taylor's theorem for `z(ζ)` give **10.21.41**.
-/

open Set Filter Topology
open scoped Real

namespace Azurite.DLMF

/-- Two strictly increasing sequences with the same range agree. -/
theorem strictMono_eq_of_range_eq {f g : ℕ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (h : range f = range g) : f = g := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨m, hm⟩ : f n ∈ range g := h ▸ mem_range_self n
    rcases lt_trichotomy m n with hmn | rfl | hmn
    · exact absurd (hf.injective (hm.symm.trans (ih m hmn).symm)) (ne_of_gt hmn)
    · exact hm.symm
    · obtain ⟨p, hp⟩ : g n ∈ range f := h.symm ▸ mem_range_self n
      have h1 : g n < g m := hg hmn
      rw [← hp, hm] at h1
      have hpn : p < n := hf.lt_iff_lt.1 h1
      have := ih p hpn
      rw [this] at hp
      exact absurd (hg.injective hp) (ne_of_lt hpn)

theorem besselWJ_eq_mul (ν ζ : ℝ) :
    besselWJ ν ζ = unifQ ζ ^ (-(1 / 2 : ℝ)) * besselJr ν (ν * unifZOf ζ) := rfl

theorem strictAnti_unifZOf : StrictAnti unifZOf :=
  strictAnti_of_deriv_neg (fun ζ => by
    rw [(hasDerivAt_unifZOf ζ).deriv]
    have := mul_pos (unifZOf_pos ζ) (unifQ_pos ζ)
    linarith)

theorem winR_succ_lt_winL {k : ℕ} (hk : 1 ≤ k) : winR (k + 1) < winL k := by
  have h1 := (winR_spec (Nat.le_succ_of_le hk)).2
  have h2 := (winL_spec hk).2
  have hϑ : 2 * windowTheta < π := by linarith [windowTheta_le_pi_six, Real.pi_pos]
  by_contra hc
  push Not at hc
  have := airyTheta_strictAnti.antitone hc
  push_cast at h1
  linarith

theorem unifZOf_le_one_of_nonneg {ζ : ℝ} (hζ : 0 ≤ ζ) : unifZOf ζ ≤ 1 := by
  rcases eq_or_lt_of_le hζ with rfl | h
  · rw [unifZOf_zero]
  · exact (unifZOf_lt_one h).le

set_option maxHeartbeats 2000000 in
/-- **`j_{ν,m}` is the zero in the `m`-th window**, located as in `UnifJData.locate`; with the
data of 10.20.4 used. -/
theorem unif_J_zeros_data : ∃ C ν₃ K : ℝ, 0 ≤ C ∧ 1 ≤ ν₃ ∧ 0 ≤ K ∧ ∀ ν ≥ ν₃,
    ∃ W W' : ℝ → ℝ, ∃ δ : ℝ, |δ| ≤ C / ν ^ (2 * 3 - 1) ∧
      (∀ x, besselWJ ν x = √2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δ) * W x) ∧ UnifJData ν C W W' ∧
      ∀ m : ℕ, 1 ≤ m → ∃ ζ : ℝ, besselJZero ν m = ν * unifZOf ζ ∧
        (ν ^ (1 / 3 : ℝ)) ^ 2 * ζ ∈ Icc (winL m) (winR m) ∧ W ζ = 0 ∧
        |(ν ^ (1 / 3 : ℝ)) ^ 2 * ζ - (airyZeroA m -
            unifBc 0 (airyZeroA m / (ν ^ (1 / 3 : ℝ)) ^ 2) / (ν ^ (1 / 3 : ℝ)) ^ 4)| *
          ((ν ^ (1 / 3 : ℝ)) ^ 10 * √(1 - airyZeroA m / (ν ^ (1 / 3 : ℝ)) ^ 2)) ≤ K := by
  obtain ⟨C, ν₀, hC0, hν₀, hWJ⟩ := besselWJ_eq (n := 3) (by norm_num)
  obtain ⟨ν₁, hν₁, hzer⟩ := UnifJData.zeros C
  obtain ⟨ν₂, K, hν₂, hK, hloc⟩ := UnifJData.locate C
  refine ⟨C, max (max ν₀ ν₁) (max ν₂ (2 * C + 2)), K, hC0,
    le_max_of_le_left (le_max_of_le_left hν₀), hK, fun ν hν => ?_⟩
  have hν0' : ν₀ ≤ ν := (le_max_left _ _).trans ((le_max_left _ _).trans hν)
  have hν1' : ν₁ ≤ ν := (le_max_right _ _).trans ((le_max_left _ _).trans hν)
  have hν2' : ν₂ ≤ ν := (le_max_left _ _).trans ((le_max_right _ _).trans hν)
  have hνC : 2 * C + 2 ≤ ν := (le_max_right _ _).trans ((le_max_right _ _).trans hν)
  have hν1 : 1 ≤ ν := hν₀.trans hν0'
  have hν0 : 0 < ν := by linarith
  obtain ⟨W, W', δ, hδ, hrel, hap, hder, hapD⟩ := hWJ ν hν0'
  have hD : UnifJData ν C W W' := ⟨hap, hder, hapD⟩
  refine ⟨W, W', δ, hδ, hrel, hD, fun m hm => ?_⟩
  obtain ⟨hoff, hwin⟩ := hzer ν hν1' W W' hD
  set w := ν ^ (1 / 3 : ℝ) with hwdef
  have hw : 1 ≤ w := one_le_rpow_third hν1
  have hw2pos : 0 < w ^ 2 := by positivity
  -- `W` vanishes exactly where `J_ν(νz)` does
  have hδ1 : 1 + δ ≠ 0 := by
    have h1 : C / ν ^ (2 * 3 - 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : ν ≤ ν ^ (2 * 3 - 1) := by
        calc ν = ν ^ 1 := (pow_one ν).symm
          _ ≤ ν ^ (2 * 3 - 1) := pow_le_pow_right₀ hν1 (by norm_num)
      norm_num at this ⊢
      linarith only [this, hνC, hC0]
    have := (abs_le.1 (hδ.trans h1)).1
    intro h; linarith
  have hfac : √2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by positivity) (Real.rpow_pos_of_pos hν0 _).ne') hδ1
  have hJW : ∀ ζ, besselJ ν ((ν * unifZOf ζ : ℝ) : ℂ) = 0 ↔ W ζ = 0 := by
    intro ζ
    have hpos : 0 < ν * unifZOf ζ := mul_pos hν0 (unifZOf_pos ζ)
    rw [besselJ_ofReal_eq_zero_iff hpos]
    have hq : 0 < unifQ ζ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (unifQ_pos ζ) _
    have := hrel ζ
    rw [besselWJ_eq_mul] at this
    constructor
    · intro h0
      rw [h0, mul_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hfac
    · intro h0
      rw [h0, mul_zero] at this
      exact (mul_eq_zero.1 this).resolve_left hq.ne'
  -- the windowed zeros, indexed from `0`
  have hex : ∀ n : ℕ, ∃ ζ, w ^ 2 * ζ ∈ Icc (winL (n + 1)) (winR (n + 1)) ∧ W ζ = 0 :=
    fun n => (hwin (n + 1) (by omega)).exists
  choose ζs hζs using hex
  set Z : ℕ → ℝ := fun n => ν * unifZOf (ζs n)
  have hZmono : StrictMono Z := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    have h1 : w ^ 2 * ζs (n + 1) < w ^ 2 * ζs n :=
      lt_of_le_of_lt (hζs (n + 1)).1.2
        (lt_of_lt_of_le (winR_succ_lt_winL (by omega : 1 ≤ n + 1)) (hζs n).1.1)
    have h2 : ζs (n + 1) < ζs n := lt_of_mul_lt_mul_left h1 hw2pos.le
    exact mul_lt_mul_of_pos_left (strictAnti_unifZOf h2) hν0
  obtain ⟨hJpos, hJmono, hJall⟩ := dlmf_10_21_i_J hν0.le
  set f : ℕ → ℝ := fun n => besselJZero ν (n + 1)
  have hj1 : ν < besselJZero ν 1 := (besselJrD_pos hν0).1
  have hrange : range f = range Z := by
    ext y; constructor
    · rintro ⟨n, rfl⟩
      obtain ⟨hjp, hj0⟩ := hJpos (n + 1) (by omega)
      have hjν : ν < f n := lt_of_lt_of_le hj1 (besselJZero_one_le hν0.le (by omega))
      set ζ := unifZeta (f n / ν)
      have hzζ : unifZOf ζ = f n / ν := unifZOf_unifZeta (div_pos hjp hν0)
      have hjz : f n = ν * unifZOf ζ := by rw [hzζ]; field_simp
      have hζ0 : ζ < 0 := by
        by_contra hc; push Not at hc
        have := unifZOf_le_one_of_nonneg hc
        rw [hzζ, div_le_one hν0] at this; linarith
      have hW0 : W ζ = 0 := (hJW ζ).1 (by rw [← hjz]; exact hj0)
      have hwin' : ∃ k : ℕ, 1 ≤ k ∧ |airyTheta (w ^ 2 * ζ) - k * π| ≤ windowTheta := by
        by_contra hc
        push Not at hc
        exact hoff ζ hζ0.le hc hW0
      obtain ⟨k, hk, hkθ⟩ := hwin'
      have hmem := (mem_win_iff hk _).2 hkθ
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have huniq := (hwin (k' + 1) hk).unique ⟨hmem, hW0⟩ (hζs k')
      exact ⟨k', by simp only [Z]; rw [← huniq, ← hjz]⟩
    · rintro ⟨n, rfl⟩
      have hZ0 : besselJ ν ((Z n : ℝ) : ℂ) = 0 := (hJW (ζs n)).2 (hζs n).2
      obtain ⟨m', hm', hm'e⟩ := hJall (Z n) (mul_pos hν0 (unifZOf_pos _)) hZ0
      obtain ⟨p, rfl⟩ : ∃ p, m' = p + 1 := ⟨m' - 1, by omega⟩
      exact ⟨p, hm'e.symm⟩
  have hfZ := strictMono_eq_of_range_eq hJmono hZmono hrange
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  exact ⟨ζs p, congrFun hfZ p, (hζs p).1, (hζs p).2,
    hloc ν hν2' W W' hD (p + 1) hm (ζs p) (hζs p).1 (hζs p).2⟩

/-- **`j_{ν,m}` is the zero in the `m`-th window**, located as in `UnifJData.locate`. -/
theorem unif_J_zeros : ∃ ν₃ K : ℝ, 1 ≤ ν₃ ∧ 0 ≤ K ∧ ∀ ν ≥ ν₃, ∀ m : ℕ, 1 ≤ m →
    ∃ ζ : ℝ, besselJZero ν m = ν * unifZOf ζ ∧
      |(ν ^ (1 / 3 : ℝ)) ^ 2 * ζ - (airyZeroA m -
          unifBc 0 (airyZeroA m / (ν ^ (1 / 3 : ℝ)) ^ 2) / (ν ^ (1 / 3 : ℝ)) ^ 4)| *
        ((ν ^ (1 / 3 : ℝ)) ^ 10 * √(1 - airyZeroA m / (ν ^ (1 / 3 : ℝ)) ^ 2)) ≤ K := by
  obtain ⟨C, ν₃, K, _hC, hν₃, hK, h⟩ := unif_J_zeros_data
  refine ⟨ν₃, K, hν₃, hK, fun ν hν m hm => ?_⟩
  obtain ⟨W, W', δ, _, _, _, hz⟩ := h ν hν
  obtain ⟨ζ, h1, -, -, h2⟩ := hz m hm
  exact ⟨ζ, h1, h2⟩

/-! ### DLMF 10.21.41 and 10.21.45 -/

/-- **DLMF 10.21.45**: `h(ζ) = (4ζ/(1 − z²))^{1/4}`. -/
noncomputable def unifH (ζ : ℝ) : ℝ := (4 * ζ / (1 - unifZOf ζ ^ 2)) ^ (1 / 4 : ℝ)

/-- `h(ζ)² = 2q(ζ)` (`ζ ≠ 0`). -/
theorem unifH_sq {ζ : ℝ} (hζ : ζ ≠ 0) : unifH ζ ^ 2 = 2 * unifQ ζ := by
  have hz1 : 1 - unifZOf ζ ^ 2 ≠ 0 := by
    intro h
    have := unifQ_sq_mul ζ
    rw [h, mul_zero] at this
    exact hζ this.symm
  have hq2 : unifQ ζ ^ 2 = ζ / (1 - unifZOf ζ ^ 2) := by
    rw [eq_div_iff hz1]; exact unifQ_sq_mul ζ
  have e : 4 * ζ / (1 - unifZOf ζ ^ 2) = (2 * unifQ ζ) ^ 2 := by
    rw [show (2 * unifQ ζ) ^ 2 = 4 * unifQ ζ ^ 2 by ring, hq2]; ring
  have hq := unifQ_pos ζ
  rw [unifH, e, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  norm_num

theorem rpow_neg_two_thirds_eq {ν : ℝ} (hν : 0 < ν) :
    ν ^ (-(2 / 3) : ℝ) = 1 / (ν ^ (1 / 3 : ℝ)) ^ 2 := by
  rw [Real.rpow_neg hν.le, ← rpow_two_thirds_eq hν.le, one_div]

/-- **DLMF 10.21.41**: `j_{ν,m} = νz(ζ) + z(ζ)h(ζ)²B₀(ζ)/(2ν) + O(ν⁻³)`, `ζ = ν^{−2/3}a_m`,
uniformly for `m = 1, 2, …`. -/
theorem dlmf_10_21_41 : ∃ C ν₀ : ℝ, ∀ ν ≥ ν₀, ∀ m : ℕ, 1 ≤ m →
    |besselJZero ν m - (ν * unifZOf (ν ^ (-(2 / 3) : ℝ) * airyZeroA m) +
        unifZOf (ν ^ (-(2 / 3) : ℝ) * airyZeroA m) * unifH (ν ^ (-(2 / 3) : ℝ) * airyZeroA m) ^ 2 *
          unifBc 0 (ν ^ (-(2 / 3) : ℝ) * airyZeroA m) / (2 * ν))| ≤ C / ν ^ 3 := by
  obtain ⟨ν₃, K, hν₃, hK, hz⟩ := unif_J_zeros
  obtain ⟨Cz, hCz, hzt⟩ := unifZOf_taylor
  obtain ⟨Czq, hCzq, hzq⟩ := zq_bound
  obtain ⟨cB0, hB0⟩ := unifBc_bounded 0
  set b := |cB0|
  refine ⟨Cz * (b + K) ^ 2 + Czq * K, ν₃, fun ν hν m hm => ?_⟩
  have hν1 : 1 ≤ ν := hν₃.trans hν
  have hν0 : 0 < ν := by linarith
  obtain ⟨ζs, hj, hb⟩ := hz ν hν m hm
  set w := ν ^ (1 / 3 : ℝ) with hwdef
  have hw : 1 ≤ w := one_le_rpow_third hν1
  have hw3 : w ^ 3 = ν := rpow_third_pow_three hν0.le
  set a := airyZeroA m
  have ha : a < -1 := (win_sub hm (airyZeroA_mem_win hm)).1
  set ζm := a / w ^ 2 with hζm
  have hζme : ν ^ (-(2 / 3) : ℝ) * a = ζm := by
    rw [rpow_neg_two_thirds_eq hν0]; simp only [ζm]; ring
  rw [hζme]
  have hζm0 : ζm < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  set sk := √(1 - ζm)
  have hsk : 1 ≤ sk := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 - ζm by linarith); rwa [Real.sqrt_one] at this
  -- `ζ*` is negative: `j_{ν,m} > ν`
  have hj1 : ν < besselJZero ν m :=
    lt_of_lt_of_le (besselJrD_pos hν0).1 (besselJZero_one_le hν0.le hm)
  have hζs0 : ζs < 0 := by
    by_contra hc; push Not at hc
    have := unifZOf_le_one_of_nonneg hc
    rw [hj] at hj1; nlinarith
  -- `Δ = ζ* − ζ_m = −B₀(ζ_m)/ν² + ε`
  set B := unifBc 0 ζm
  set Δ := ζs - ζm
  have hw6 : w ^ 6 = ν ^ 2 := by rw [← hw3]; ring
  have hε : |Δ + B / w ^ 6| * (w ^ 12 * sk) ≤ K := by
    have e : |w ^ 2 * ζs - (a - B / w ^ 4)| * (w ^ 10 * sk) = |Δ + B / w ^ 6| * (w ^ 12 * sk) := by
      have hw0 : 0 < w := by linarith
      have e1 : w ^ 2 * ζs - (a - B / w ^ 4) = w ^ 2 * (Δ + B / w ^ 6) := by
        simp only [Δ, ζm]; field_simp; ring
      rw [e1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < w ^ 2)]; ring
    rw [← e]; exact hb
  have hεb : |Δ + B / w ^ 6| ≤ K / (w ^ 12 * sk) := by
    rw [le_div_iff₀ (by positivity)]; exact hε
  have hBb : |B| ≤ b := (hB0 ζm).trans (le_abs_self _)
  have hΔ : |Δ| ≤ (b + K) / w ^ 6 := by
    have h1 : K / (w ^ 12 * sk) ≤ K / w ^ 6 := by
      apply div_le_div_of_nonneg_left hK (by positivity)
      calc w ^ 6 ≤ w ^ 12 := pow_le_pow_right₀ hw (by norm_num)
        _ ≤ w ^ 12 * sk := le_mul_of_one_le_right (by positivity) hsk
    have h2 : |B / w ^ 6| ≤ b / w ^ 6 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < w ^ 6)]
      exact div_le_div_of_nonneg_right hBb (by positivity)
    have h3 := abs_sub_abs_le_abs_sub (Δ + B / w ^ 6) (B / w ^ 6)
    rw [add_sub_cancel_right] at h3
    have : |Δ| ≤ K / w ^ 6 + b / w ^ 6 := by
      have := abs_add_le (Δ + B / w ^ 6) (-(B / w ^ 6))
      rw [add_neg_cancel_right, abs_neg] at this
      linarith
    calc |Δ| ≤ K / w ^ 6 + b / w ^ 6 := this
      _ = (b + K) / w ^ 6 := by ring
  -- Taylor for `z`
  have hT := hzt ζm ζs hζm0.le hζs0.le
  have hzqm := hzq ζm hζm0.le
  rw [hj, unifH_sq hζm0.ne]
  set z := unifZOf ζm
  set q := unifQ ζm
  have e : ν * unifZOf ζs - (ν * z + z * (2 * q) * B / (2 * ν)) =
      ν * (unifZOf ζs - z + z * q * (ζs - ζm)) - ν * (z * q) * (Δ + B / w ^ 6) := by
    simp only [Δ]; rw [hw6]; field_simp; ring
  rw [e]
  have h1 : |ν * (unifZOf ζs - z + z * q * (ζs - ζm))| ≤ Cz * (b + K) ^ 2 / ν ^ 3 := by
    rw [abs_mul, abs_of_pos hν0]
    have hΔ2 : (ζs - ζm) ^ 2 ≤ ((b + K) / w ^ 6) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hΔ 2
    calc ν * |unifZOf ζs - z + z * q * (ζs - ζm)| ≤ ν * (Cz * ((b + K) / w ^ 6) ^ 2) :=
          mul_le_mul_of_nonneg_left (hT.trans (mul_le_mul_of_nonneg_left hΔ2 hCz)) hν0.le
      _ = Cz * (b + K) ^ 2 / ν ^ 3 := by rw [hw6]; field_simp
  have h2 : |ν * (z * q) * (Δ + B / w ^ 6)| ≤ Czq * K / ν ^ 3 := by
    have hzq0 : 0 ≤ z * q := (mul_pos (unifZOf_pos _) (unifQ_pos _)).le
    rw [abs_mul, abs_mul, abs_of_pos hν0, abs_of_nonneg hzq0]
    calc ν * (z * q) * |Δ + B / w ^ 6| ≤ ν * (Czq * sk) * (K / (w ^ 12 * sk)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hzqm hν0.le) hεb (abs_nonneg _) (by positivity)
      _ = Czq * K / ν ^ 3 := by
          have : w ^ 12 = ν ^ 4 := by rw [← hw3]; ring
          rw [this]; field_simp
  calc _ ≤ _ := abs_sub _ _
    _ ≤ Cz * (b + K) ^ 2 / ν ^ 3 + Czq * K / ν ^ 3 := add_le_add h1 h2
    _ = _ := by ring

end Azurite.DLMF
