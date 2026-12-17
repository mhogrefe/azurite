/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section7StieltjesRow3
public import Azurite.Texts.DLMF.Chapter2.Section11Resurgence
public import Azurite.Texts.DLMF.Chapter8.Section22
public import Azurite.Texts.DLMF.Chapter8.Section6Stieltjes

@[expose] public section

/-!
# §9.7(v): exponentially-improved expansions (9.7.20–9.7.23)

With `G_p(z) = (e^z/2π) Γ(p) Γ(1 − p, z)` (9.7.22) the re-expansions 9.7.20, 9.7.21 define the
remainders `R_{m,n}`, `S_{m,n}`; 9.7.23 says they are `O(e^{−2|ζ|} ζ^{−m})` when `n = ⌊2|ζ|⌋`.

Proof (resurgence through the Stieltjes representation of `Section7Stieltjes`): the density is
`g(y) = (1/π) y^{−1} e^{−2y²} P(y²)` with `P` the normalized `Ai` itself, so expanding `P` to `m`
terms produces exactly the terms `G_{n−k}(2ζ)` (by 8.6.4,
`∫₀^∞ y^{2p−1} e^{−2y²}/(ζ + y²) dy = π ζ^{p−1} G_p(2ζ)`), and the remainder `P_m` is again a
Stieltjes transform. A partial fraction in `y` and Fubini reduce `R_{m,n}` to one more terminant
`G_{n−m+1}(2ζ)` and an elementary `Γ(n − m)/2^{n−m}` term. Both are `O(e^{−2|ζ|})`: the first by
Olver's uniform terminant bound (`terminant_uniform`, §2.11, valid up to the Stokes lines), the
second since `Γ(x) x^{−x} ≤ e^{1−x}`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### The rescaled terminant `G_p` (9.7.22) -/

/-- `G_p(z) = (e^z/2π) Γ(p) Γ(1 − p, z)`. -/
noncomputable def airyGp (p z : ℂ) : ℂ := cexp z / (2 * π) * Gamma p * incGammaUpper (1 - p) z

/-- **DLMF 9.7.22**. -/
theorem dlmf_9_7_22 (p z : ℂ) :
    airyGp p z = cexp z / (2 * π) * Gamma p * incGammaUpper (1 - p) z := rfl

theorem airyGp_eq_terminant (p : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    airyGp p z = cexp z * terminant p (log z) := by
  rw [airyGp, ← terminantF_eq_terminant p hz, (dlmf_8_22_1 p (slitPlane_ne_zero hz)).2]
  ring

theorem log_eq_polarW {z : ℂ} : log z = polarW ‖z‖ (arg z) := by
  apply Complex.ext <;> simp [polarW, log_re, log_im]

/-- **Uniform terminant bound** (Olver): `|G_q(w)| ≤ C e^{−|w|}` for `w` off `(−∞, 0]`,
`|w| ≥ R`, `|q − |w|| ≤ A`, uniformly up to the Stokes lines `ph w = ±π`. -/
theorem airyGp_bound (A : ℝ) : ∃ C R : ℝ, 0 ≤ C ∧ ∀ w : ℂ, w ∈ slitPlane → R ≤ ‖w‖ →
    ∀ q : ℝ, |q - ‖w‖| ≤ A → ‖airyGp q w‖ ≤ C * Real.exp (-‖w‖) := by
  obtain ⟨C, ρ₀, hC, _, h⟩ := terminant_uniform A
  refine ⟨C, ρ₀, hC, fun w hw hR q hq => ?_⟩
  have hw0 := slitPlane_ne_zero hw
  have hα : ‖(((q - ‖w‖ : ℝ)) : ℂ)‖ ≤ A := by rw [norm_real, Real.norm_eq_abs]; exact hq
  have hb := h ‖w‖ hR (arg w) (abs_arg_le_pi w) _ hα
  rw [show ((‖w‖ : ℝ) : ℂ) + (((q - ‖w‖ : ℝ)) : ℂ) = (q : ℂ) by push_cast; ring,
    ← log_eq_polarW, exp_log hw0] at hb
  rw [airyGp_eq_terminant _ hw, norm_mul, Complex.norm_exp]
  rw [Complex.norm_exp, neg_re] at hb
  calc Real.exp w.re * ‖terminant (q : ℂ) (log w)‖
      ≤ Real.exp w.re * (C * Real.exp (-‖w‖) * Real.exp (-w.re)) := by gcongr
    _ = C * Real.exp (-‖w‖) * (Real.exp w.re * Real.exp (-w.re)) := by ring
    _ = C * Real.exp (-‖w‖) := by rw [← Real.exp_add]; simp

/-! ### `∫₀^∞ y^{2p−1} e^{−2y²}/(ζ + y²) dy = π ζ^{p−1} G_p(2ζ)` -/

theorem two_mul_mem_slitPlane {ζ : ℂ} (hζ : ζ ∈ slitPlane) : 2 * ζ ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hζ ⊢
  rcases hζ with h | h
  · left; simp; linarith
  · right; simp; exact h

theorem integral_gauss_div_eq_airyGp {ζ : ℂ} (hζ : ζ ∈ slitPlane) {p : ℕ} (hp : 1 ≤ p) :
    ∫ y in Ioi (0 : ℝ), ((y ^ (2 * p - 1) * Real.exp (-2 * y ^ 2) : ℝ) : ℂ) / (ζ + (y : ℂ) ^ 2) =
      π * ζ ^ (p - 1) * airyGp p (2 * ζ) := by
  have h2ζ := two_mul_mem_slitPlane hζ
  set I₁ := ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (p - 1) * cexp (-(t : ℂ)) / (2 * ζ + t) with hI₁
  -- 8.6.4
  have h864 := dlmf_8_6_4 (a := 1 - (p : ℂ)) (by simp; exact_mod_cast hp) h2ζ
  have hI : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-(1 - (p : ℂ))) * cexp (-(t : ℂ)) / (2 * ζ + t) = I₁ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [show -(1 - (p : ℂ)) = ((p - 1 : ℕ) : ℂ) by push_cast [Nat.cast_sub hp]; ring, cpow_natCast]
  rw [hI, sub_sub_cancel] at h864
  have hG : Gamma (p : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; exact_mod_cast hp)
  have hcp : (2 * ζ) ^ (1 - (p : ℂ)) = ((2 * ζ) ^ (p - 1))⁻¹ := by
    rw [show 1 - (p : ℂ) = -((p - 1 : ℕ) : ℂ) by push_cast [Nat.cast_sub hp]; ring, cpow_neg,
      cpow_natCast]
  have hζ0 := slitPlane_ne_zero hζ
  have hRHS : π * ζ ^ (p - 1) * airyGp p (2 * ζ) = I₁ / 2 ^ p := by
    rw [airyGp, h864, hcp, mul_pow]
    have hE : cexp (2 * ζ) * cexp (-(2 * ζ)) = 1 := by rw [← Complex.exp_add]; simp
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    field_simp
    linear_combination (2 * I₁ * 2 ^ k) * hE
  rw [hRHS]
  -- the substitutions `t = y²`, `s = 2t`
  have hsub := integral_comp_rpow_Ioi
    (fun t : ℝ => (t : ℂ) ^ (p - 1) * cexp (-(2 * (t : ℂ))) / (ζ + t)) (p := 2) two_ne_zero
  have hL : ∫ y in Ioi (0 : ℝ), ((y ^ (2 * p - 1) * Real.exp (-2 * y ^ 2) : ℝ) : ℂ) /
      (ζ + (y : ℂ) ^ 2) = 1 / 2 * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (p - 1) * cexp (-(2 * (t : ℂ))) /
        (ζ + t) := by
    rw [← hsub, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : (0 : ℝ) < y := hy
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel, real_smul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      abs_two, show y ^ (2 : ℝ) = y ^ 2 by norm_cast]
    push_cast
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, pow_succ, ← pow_mul]
    ring_nf
  have hsc := integral_comp_mul_left_Ioi
    (fun s : ℝ => (s : ℂ) ^ (p - 1) * cexp (-(s : ℂ)) / (2 * ζ + s)) 0 two_pos
  rw [mul_zero, real_smul] at hsc
  have hM : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (p - 1) * cexp (-(2 * (t : ℂ))) / (ζ + t) =
      I₁ / 2 ^ (p - 1) := by
    have e : ∫ x in Ioi (0 : ℝ), (((2 * x : ℝ)) : ℂ) ^ (p - 1) * cexp (-(((2 * x : ℝ)) : ℂ)) /
        (2 * ζ + ((2 * x : ℝ) : ℂ)) = 2 ^ (p - 1) / 2 *
          ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (p - 1) * cexp (-(2 * (t : ℂ))) / (ζ + t) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      have h2 : (2 : ℂ) * ζ + ((2 * t : ℝ) : ℂ) = 2 * (ζ + t) := by push_cast; ring
      rw [h2]; push_cast; rw [mul_pow]; field_simp
    rw [e] at hsc
    have h2p : (2 : ℂ) ^ (p - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [hI₁]
    field_simp
    push_cast at hsc
    linear_combination 2 * hsc
  rw [hL, hM]
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]
  field_simp

/-! ### The core estimate -/

theorem rpow_two_mul_nat_sub_one {y : ℝ} (_hy : 0 < y) {N : ℕ} (hN : 1 ≤ N) :
    y ^ (2 * (N : ℝ) - 1) = y ^ (2 * N - 1) := by
  rw [show 2 * (N : ℝ) - 1 = ((2 * N - 1 : ℕ) : ℝ) by push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * N)]; ring,
    Real.rpow_natCast]

theorem integrableOn_gauss_nat {N : ℕ} (hN : 1 ≤ N) :
    IntegrableOn (fun y : ℝ => y ^ (2 * N - 1) * Real.exp (-2 * y ^ 2)) (Ioi 0) :=
  (integrableOn_term_gauss (p := N) (by exact_mod_cast hN) two_pos).congr_fun
    (fun y hy => by dsimp only; rw [rpow_two_mul_nat_sub_one hy hN]) measurableSet_Ioi

theorem integral_gauss_nat {N : ℕ} (hN : 1 ≤ N) :
    ∫ y in Ioi (0 : ℝ), y ^ (2 * N - 1) * Real.exp (-2 * y ^ 2) =
      Real.Gamma N / (2 * 2 ^ N) := by
  rw [← setIntegral_congr_fun measurableSet_Ioi
    (fun y hy => by dsimp only; rw [rpow_two_mul_nat_sub_one hy hN] :
      EqOn (fun y : ℝ => y ^ (2 * (N : ℝ) - 1) * Real.exp (-2 * y ^ 2))
        (fun y : ℝ => y ^ (2 * N - 1) * Real.exp (-2 * y ^ 2)) (Ioi 0)),
    integral_term_gauss (by exact_mod_cast hN) two_pos, Real.rpow_natCast]

/-- `A_N(w) = ∫₀^∞ y^{2N+1} e^{−2y²}/(w + y²) dy`. -/
noncomputable def reexpA (N : ℕ) (w : ℂ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), ((y ^ (2 * N + 1) * Real.exp (-2 * y ^ 2) : ℝ) : ℂ) / (w + (y : ℂ) ^ 2)

theorem reexpA_eq {N : ℕ} {ζ : ℂ} (hζ : ζ ∈ slitPlane) :
    reexpA N ζ = π * ζ ^ N * airyGp ((N : ℂ) + 1) (2 * ζ) := by
  have h := integral_gauss_div_eq_airyGp hζ (p := N + 1) (by omega)
  rw [show 2 * (N + 1) - 1 = 2 * N + 1 by omega, Nat.add_sub_cancel] at h
  rw [reexpA, h]; push_cast; ring

theorem integrableOn_gauss_div {N : ℕ} {w : ℂ} (hw : w ∈ slitPlane) :
    IntegrableOn (fun y : ℝ => ((y ^ (2 * N + 1) * Real.exp (-2 * y ^ 2) : ℝ) : ℂ) /
      (w + (y : ℂ) ^ 2)) (Ioi 0) := by
  obtain ⟨c₀, hc₀, hlow⟩ := exists_norm_add_sq_ge hw
  have hi : IntegrableOn (fun y : ℝ => y ^ (2 * (N + 1) - 1) * Real.exp (-2 * y ^ 2)) (Ioi 0) :=
    integrableOn_gauss_nat (by omega)
  refine (hi.integrable.div_const c₀).mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall fun y hy => ?_))
  · refine ContinuousOn.aestronglyMeasurable (fun y _ => ?_) measurableSet_Ioi
    exact ((continuous_ofReal.comp (by fun_prop : Continuous fun y : ℝ =>
      y ^ (2 * N + 1) * Real.exp (-2 * y ^ 2))).continuousAt.div
      ((continuous_const.add (continuous_ofReal.pow 2)).continuousAt)
      (add_sq_ne_zero_of_slit hw y)).continuousWithinAt
  · have hy0 : (0 : ℝ) < y := hy
    rw [norm_div, norm_real, Real.norm_of_nonneg (by positivity),
      show 2 * (N + 1) - 1 = 2 * N + 1 by omega]
    exact div_le_div_of_nonneg_left (by positivity) hc₀ (hlow y)

theorem norm_reexpA_real_le {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : 0 < s) :
    ‖reexpA N ((s : ℂ) ^ 2)‖ ≤ Real.Gamma N / (2 * 2 ^ N) := by
  rw [reexpA, ← integral_gauss_nat hN]
  refine norm_integral_le_of_norm_le (integrableOn_gauss_nat hN)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_))
  have hy0 : (0 : ℝ) < y := hy
  have h1 : ((s : ℂ) ^ 2 + (y : ℂ) ^ 2) = ((s ^ 2 + y ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, norm_div, norm_real, norm_real, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  rw [show 2 * (k + 1) + 1 = 2 * (k + 1) - 1 + 2 by omega, pow_add]
  have hpos : 0 ≤ y ^ (2 * (k + 1) - 1) * Real.exp (-2 * y ^ 2) * s ^ 2 := by positivity
  nlinarith

/-- **The core estimate.** For a density `κ ≥ 0` of mass `M` on `(0, ∞)`, `Φ(t) = ∫ κ(s)/(t + s²) ds`,
`N ≥ 1` and `ζ` off `(−∞, 0]`:
`|∫₀^∞ y^{2N+1} e^{−2y²} Φ(y²)/(ζ + y²) dy| ≤ (M/|ζ|)(Γ(N)/2^{N+1} + |A_N(ζ)|)`. -/
theorem norm_reexp_core_le {κ : ℝ → ℝ} (hκ0 : ∀ s, 0 < s → 0 ≤ κ s)
    (hκi : IntegrableOn κ (Ioi 0)) (hκc : ContinuousOn κ (Ioi 0)) {ζ : ℂ} (hζ : ζ ∈ slitPlane)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖∫ y in Ioi (0 : ℝ), ((y ^ (2 * N + 1) * Real.exp (-2 * y ^ 2) : ℝ) : ℂ) *
        (∫ s in Ioi (0 : ℝ), (κ s : ℂ) / ((y : ℂ) ^ 2 + (s : ℂ) ^ 2)) / (ζ + (y : ℂ) ^ 2)‖ ≤
      (∫ s in Ioi (0 : ℝ), κ s) / ‖ζ‖ * (Real.Gamma N / (2 * 2 ^ N) + ‖reexpA N ζ‖) := by
  have hζ0 := slitPlane_ne_zero hζ
  have hn := norm_pos_iff.2 hζ0
  have hM : 0 ≤ ∫ s in Ioi (0 : ℝ), κ s := setIntegral_nonneg measurableSet_Ioi hκ0
  have hG : 0 ≤ Real.Gamma N / (2 * 2 ^ N) := by
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < N by exact_mod_cast hN); positivity
  -- `|Φ(y²)| ≤ M/y²`
  have hΦ : ∀ y : ℝ, 0 < y → ‖∫ s in Ioi (0 : ℝ), (κ s : ℂ) / ((y : ℂ) ^ 2 + (s : ℂ) ^ 2)‖ ≤
      (∫ s in Ioi (0 : ℝ), κ s) / y ^ 2 := fun y hy => by
    rw [← integral_div]
    refine norm_integral_le_of_norm_le (hκi.integrable.div_const _)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_))
    have hs0 : (0 : ℝ) < s := hs
    rw [show (y : ℂ) ^ 2 + (s : ℂ) ^ 2 = ((y ^ 2 + s ^ 2 : ℝ) : ℂ) by push_cast; ring, norm_div,
      norm_real, norm_real, Real.norm_of_nonneg (hκ0 s hs0), Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (hκ0 s hs0) (by positivity) (by nlinarith [sq_nonneg s])
  rcases le_or_gt 0 ζ.re with hre | hre
  · -- `ℜζ ≥ 0`: `|ζ + y²| ≥ |ζ|`
    have hb : ∀ y ∈ Ioi (0 : ℝ), ‖((y ^ (2 * N + 1) * Real.exp (-2 * y ^ 2) : ℝ) : ℂ) *
        (∫ s in Ioi (0 : ℝ), (κ s : ℂ) / ((y : ℂ) ^ 2 + (s : ℂ) ^ 2)) / (ζ + (y : ℂ) ^ 2)‖ ≤
        (∫ s in Ioi (0 : ℝ), κ s) / ‖ζ‖ * (y ^ (2 * N - 1) * Real.exp (-2 * y ^ 2)) := by
      intro y hy
      have hy0 : (0 : ℝ) < y := hy
      have hl := norm_add_ofReal_sq_ge hre y
      rw [norm_div, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
      have hy2 : y ^ (2 * N + 1) = y ^ (2 * N - 1) * y ^ 2 := by
        rw [← pow_add]; congr 1; omega
      rw [div_le_iff₀ (hn.trans_le hl)]
      calc y ^ (2 * N + 1) * Real.exp (-2 * y ^ 2) *
            ‖∫ s in Ioi (0 : ℝ), (κ s : ℂ) / ((y : ℂ) ^ 2 + (s : ℂ) ^ 2)‖
          ≤ y ^ (2 * N + 1) * Real.exp (-2 * y ^ 2) * ((∫ s in Ioi (0 : ℝ), κ s) / y ^ 2) := by
            gcongr; exact hΦ y hy0
        _ = (∫ s in Ioi (0 : ℝ), κ s) / ‖ζ‖ * (y ^ (2 * N - 1) * Real.exp (-2 * y ^ 2)) * ‖ζ‖ := by
            rw [hy2]; field_simp
        _ ≤ _ := by gcongr
    refine (norm_integral_le_of_norm_le ((integrableOn_gauss_nat hN).const_mul _)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hb))).trans ?_
    rw [MeasureTheory.integral_const_mul, integral_gauss_nat hN]
    gcongr
    linarith [norm_nonneg (reexpA N ζ)]
  · -- `ℜζ < 0`: partial fractions and Fubini
    obtain ⟨c₀, hc₀, hlow⟩ := exists_norm_add_sq_ge hζ
    set f : ℝ → ℂ := fun y => ((y ^ (2 * N + 1) * Real.exp (-2 * y ^ 2) : ℝ) : ℂ) with hf
    set F : ℝ → ℝ → ℂ := fun y s => f y * (κ s : ℂ) / (((y : ℂ) ^ 2 + (s : ℂ) ^ 2) * (ζ + (y : ℂ) ^ 2))
      with hF
    have h1 : ∫ y in Ioi (0 : ℝ), f y *
        (∫ s in Ioi (0 : ℝ), (κ s : ℂ) / ((y : ℂ) ^ 2 + (s : ℂ) ^ 2)) / (ζ + (y : ℂ) ^ 2) =
        ∫ y in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), F y s := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
      rw [← MeasureTheory.integral_const_mul, ← integral_div]
      congr 1; ext s; simp only [hF]; rw [mul_div_assoc', div_div]
    have hint : Integrable (Function.uncurry F)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hB := ((integrableOn_gauss_nat hN).integrable.div_const c₀).mul_prod hκi.integrable
      rw [Measure.prod_restrict] at hB ⊢
      refine hB.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
        intro q hq
        obtain ⟨hq1, hq2⟩ := hq
        have hq1' : (0 : ℝ) < q.1 := hq1
        have hq2' : (0 : ℝ) < q.2 := hq2
        have cκ : ContinuousWithinAt (fun q : ℝ × ℝ => κ q.2) (Ioi 0 ×ˢ Ioi 0) q :=
          (hκc.comp continuous_snd.continuousOn
            fun (w : ℝ × ℝ) (hw : w ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) => hw.2) q ⟨hq1, hq2⟩
        have hd1 : (q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2 ≠ 0 := by
          rw [show (q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2 = ((q.1 ^ 2 + q.2 ^ 2 : ℝ) : ℂ) by push_cast; ring]
          exact ofReal_ne_zero.2 (by positivity)
        have hd := mul_ne_zero hd1 (add_sq_ne_zero_of_slit hζ q.1)
        have cf : Continuous fun q : ℝ × ℝ => f q.1 := by simp only [hf]; fun_prop
        have cD : Continuous fun q : ℝ × ℝ =>
            ((q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2) * (ζ + (q.1 : ℂ) ^ 2) := by fun_prop
        simp only [Function.uncurry_def, hF]
        exact (cf.continuousWithinAt.mul
          ((continuous_ofReal.continuousAt).comp_continuousWithinAt cκ)).div
          cD.continuousWithinAt hd
      · rw [ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)]
        refine Eventually.of_forall fun q hq => ?_
        obtain ⟨hq1, hq2⟩ := hq
        have hy : (0 : ℝ) < q.1 := hq1
        have hs : (0 : ℝ) < q.2 := hq2
        have hk := hκ0 q.2 hs
        simp only [Function.uncurry_def, hF, hf]
        rw [show (q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2 = ((q.1 ^ 2 + q.2 ^ 2 : ℝ) : ℂ) by push_cast; ring,
          norm_div, norm_mul, norm_mul, norm_real, norm_real, norm_real,
          Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hk,
          Real.norm_of_nonneg (by positivity)]
        have hl := hlow q.1
        have hy2 : q.1 ^ (2 * N + 1) = q.1 ^ (2 * N - 1) * q.1 ^ 2 := by
          rw [← pow_add]; congr 1; omega
        rw [div_le_iff₀ (mul_pos (by positivity) (hc₀.trans_le (hlow q.1))), hy2]
        have hE := Real.exp_pos (-2 * q.1 ^ 2)
        have h3 : q.1 ^ 2 * c₀ ≤ (q.1 ^ 2 + q.2 ^ 2) * ‖ζ + (q.1 : ℂ) ^ 2‖ := by
          nlinarith [sq_nonneg q.2, norm_nonneg (ζ + (q.1 : ℂ) ^ 2)]
        calc q.1 ^ (2 * N - 1) * q.1 ^ 2 * Real.exp (-2 * q.1 ^ 2) * κ q.2
            = q.1 ^ (2 * N - 1) * Real.exp (-2 * q.1 ^ 2) / c₀ * κ q.2 * (q.1 ^ 2 * c₀) := by
              field_simp
          _ ≤ _ := by gcongr
    rw [h1, integral_integral_swap hint]
    have hsq : ∀ s : ℝ, 0 < s → ‖ζ‖ ≤ ‖ζ - (s : ℂ) ^ 2‖ := fun s hs => by
      have h1 : ‖ζ‖ ^ 2 ≤ ‖ζ - (s : ℂ) ^ 2‖ ^ 2 := by
        rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
        simp only [sub_re, sub_im, ← ofReal_pow, ofReal_re, ofReal_im, sub_zero]
        nlinarith [sq_nonneg s]
      exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h1
    have hin : ∀ s : ℝ, 0 < s → ∫ y in Ioi (0 : ℝ), F y s =
        (κ s : ℂ) / (ζ - (s : ℂ) ^ 2) * (reexpA N ((s : ℂ) ^ 2) - reexpA N ζ) := fun s hs => by
      have hs2 : (s : ℂ) ^ 2 ∈ slitPlane := by
        rw [← ofReal_pow]; exact ofReal_mem_slitPlane.2 (by positivity)
      have hne : ζ - (s : ℂ) ^ 2 ≠ 0 := fun h => by
        have := hsq s hs; rw [h, norm_zero] at this; linarith
      rw [reexpA, reexpA, ← integral_sub (integrableOn_gauss_div hs2) (integrableOn_gauss_div hζ),
        ← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
      have hd1 : (s : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := add_sq_ne_zero_of_slit hs2 y
      have hd2 := add_sq_ne_zero_of_slit hζ y
      simp only [hF, hf]
      rw [show (y : ℂ) ^ 2 + (s : ℂ) ^ 2 = (s : ℂ) ^ 2 + (y : ℂ) ^ 2 by ring]
      field_simp
      ring
    have hbd : ∀ s ∈ Ioi (0 : ℝ), ‖∫ y in Ioi (0 : ℝ), F y s‖ ≤
        κ s * ((Real.Gamma N / (2 * 2 ^ N) + ‖reexpA N ζ‖) / ‖ζ‖) := fun s hs => by
      have hs0 : (0 : ℝ) < s := hs
      rw [hin s hs0, norm_mul, norm_div, norm_real, Real.norm_of_nonneg (hκ0 s hs0)]
      have hA := norm_reexpA_real_le hN hs0
      have hq := hsq s hs0
      have hnum : ‖reexpA N ((s : ℂ) ^ 2) - reexpA N ζ‖ ≤
          Real.Gamma N / (2 * 2 ^ N) + ‖reexpA N ζ‖ := (norm_sub_le _ _).trans (by linarith)
      calc κ s / ‖ζ - (s : ℂ) ^ 2‖ * ‖reexpA N ((s : ℂ) ^ 2) - reexpA N ζ‖
          ≤ κ s / ‖ζ‖ * (Real.Gamma N / (2 * 2 ^ N) + ‖reexpA N ζ‖) :=
            mul_le_mul (div_le_div_of_nonneg_left (hκ0 s hs0) hn hq) hnum (norm_nonneg _)
              (div_nonneg (hκ0 s hs0) hn.le)
        _ = _ := by ring
    refine (norm_integral_le_of_norm_le (hκi.integrable.mul_const _)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hbd))).trans (le_of_eq ?_)
    rw [MeasureTheory.integral_mul_const]
    ring

/-! ### Splitting off the terminants -/

theorem cpow_two_mul_sub_div {y : ℂ} (hy : y ≠ 0) {n k : ℕ} (hk : k < n) :
    y ^ (2 * n - 1) / (y ^ 2) ^ k = y ^ (2 * (n - k) - 1) := by
  rw [div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hy)), ← pow_mul, ← pow_add]
  congr 1; omega

/-- **The split.** If `y^{2n−1}(Ψ(y) − ∑_{k<m} c_k/y^{2k}) = ε y^{2(n−m)+1} Φ(y²)` with
`Φ(t) = ∫ κ(s)/(t + s²) ds`, then `(1/π)∫ y^{2n−1}e^{−2y²}Ψ(y)/(ζ + y²) dy` equals
`∑_{k<m} c_k ζ^{n−k−1} G_{n−k}(2ζ)` plus `(ε/π)` times the core integral. -/
theorem reexp_split {n m : ℕ} (hmn : m + 1 ≤ n) {ζ : ℂ} (hζ : ζ ∈ slitPlane) (c : ℕ → ℝ) (ε : ℂ)
    (κ : ℝ → ℝ) {Ψ : ℝ → ℂ}
    (hΨ : ∀ y : ℝ, 0 < y → (y : ℂ) ^ (2 * n - 1) *
      (Ψ y - ∑ k ∈ Finset.range m, (c k : ℂ) / ((y : ℂ) ^ 2) ^ k) =
        ε * (y : ℂ) ^ (2 * (n - m) + 1) * ∫ s in Ioi (0 : ℝ), (κ s : ℂ) / ((y : ℂ) ^ 2 + (s : ℂ) ^ 2))
    (hint : IntegrableOn (fun y : ℝ => ((y ^ (2 * n - 1) * Real.exp (-2 * y ^ 2) / π : ℝ) : ℂ) *
      Ψ y / (ζ + (y : ℂ) ^ 2)) (Ioi 0)) :
    ∫ y in Ioi (0 : ℝ), ((y ^ (2 * n - 1) * Real.exp (-2 * y ^ 2) / π : ℝ) : ℂ) * Ψ y /
        (ζ + (y : ℂ) ^ 2) =
      ∑ k ∈ Finset.range m, (c k : ℂ) * ζ ^ (n - k - 1) * airyGp ((n - k : ℕ) : ℂ) (2 * ζ) +
        ε / π * ∫ y in Ioi (0 : ℝ), ((y ^ (2 * (n - m) + 1) * Real.exp (-2 * y ^ 2) : ℝ) : ℂ) *
          (∫ s in Ioi (0 : ℝ), (κ s : ℂ) / ((y : ℂ) ^ 2 + (s : ℂ) ^ 2)) / (ζ + (y : ℂ) ^ 2) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  set g : ℕ → ℝ → ℂ := fun k y => (c k : ℂ) / π *
    (((y ^ (2 * (n - k) - 1) * Real.exp (-2 * y ^ 2) : ℝ) : ℂ) / (ζ + (y : ℂ) ^ 2)) with hg
  have hgi : ∀ k ∈ Finset.range m, IntegrableOn (g k) (Ioi 0) := fun k hk => by
    have hk' := Finset.mem_range.1 hk
    have h := integrableOn_gauss_div (N := n - k - 1) hζ
    rw [show 2 * (n - k - 1) + 1 = 2 * (n - k) - 1 by omega] at h
    exact h.const_mul _
  have hgv : ∀ k ∈ Finset.range m, ∫ y in Ioi (0 : ℝ), g k y =
      (c k : ℂ) * ζ ^ (n - k - 1) * airyGp ((n - k : ℕ) : ℂ) (2 * ζ) := fun k hk => by
    have hk' := Finset.mem_range.1 hk
    simp only [hg]
    rw [MeasureTheory.integral_const_mul, integral_gauss_div_eq_airyGp hζ (p := n - k) (by omega),
      show n - k - 1 = n - k - 1 from rfl]
    field_simp
  have hpt : ∀ y ∈ Ioi (0 : ℝ), ((y ^ (2 * n - 1) * Real.exp (-2 * y ^ 2) / π : ℝ) : ℂ) * Ψ y /
      (ζ + (y : ℂ) ^ 2) - ∑ k ∈ Finset.range m, g k y = ε / π *
        (((y ^ (2 * (n - m) + 1) * Real.exp (-2 * y ^ 2) : ℝ) : ℂ) *
          (∫ s in Ioi (0 : ℝ), (κ s : ℂ) / ((y : ℂ) ^ 2 + (s : ℂ) ^ 2)) / (ζ + (y : ℂ) ^ 2)) := by
    intro y hy
    have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hy)
    have hd := add_sq_ne_zero_of_slit hζ y
    have key := hΨ y hy
    set E : ℂ := ((Real.exp (-2 * y ^ 2) : ℝ) : ℂ) with hE
    set Φ := ∫ s in Ioi (0 : ℝ), (κ s : ℂ) / ((y : ℂ) ^ 2 + (s : ℂ) ^ 2) with hΦ
    have hsum : ∑ k ∈ Finset.range m, g k y = E / π / (ζ + (y : ℂ) ^ 2) *
        ((y : ℂ) ^ (2 * n - 1) * ∑ k ∈ Finset.range m, (c k : ℂ) / ((y : ℂ) ^ 2) ^ k) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      have hp := cpow_two_mul_sub_div hy0 (n := n) (k := k) (by omega)
      simp only [hg, ofReal_mul, ofReal_pow]
      rw [← hp]
      ring
    rw [hsum]
    simp only [ofReal_mul, ofReal_div, ofReal_pow]
    calc (y : ℂ) ^ (2 * n - 1) * E / π * Ψ y / (ζ + (y : ℂ) ^ 2) -
          E / π / (ζ + (y : ℂ) ^ 2) *
            ((y : ℂ) ^ (2 * n - 1) * ∑ k ∈ Finset.range m, (c k : ℂ) / ((y : ℂ) ^ 2) ^ k)
        = E / π / (ζ + (y : ℂ) ^ 2) * ((y : ℂ) ^ (2 * n - 1) *
            (Ψ y - ∑ k ∈ Finset.range m, (c k : ℂ) / ((y : ℂ) ^ 2) ^ k)) := by ring
      _ = E / π / (ζ + (y : ℂ) ^ 2) * (ε * (y : ℂ) ^ (2 * (n - m) + 1) * Φ) := by rw [key]
      _ = _ := by ring
  have hsplit := setIntegral_congr_fun (μ := volume) measurableSet_Ioi hpt
  rw [integral_sub hint (integrable_finsetSum _ hgi), integral_finsetSum _ hgi,
    MeasureTheory.integral_const_mul, Finset.sum_congr rfl hgv] at hsplit
  linear_combination hsplit

/-! ### The densities in terms of the normalized functions -/

theorem airyXi_airySR {y : ℝ} (hy : 0 < y) : airyXi (airySR y) = y ^ 2 := by
  have hr : 0 < airySR y := by unfold airySR; have := airySB_pos; positivity
  rw [airyXi, ← bessZeta_eq hr, bessZeta_airySR hy]

theorem airyZeta_airySR {y : ℝ} (hy : 0 < y) : airyZeta (airySR y) = (y : ℂ) ^ 2 := by
  have hr : 0 < airySR y := by unfold airySR; have := airySB_pos; positivity
  rw [airyZeta_ofReal hr, airyXi_airySR hy]; push_cast; ring

theorem airySR_rpow_quarter {y : ℝ} (hy : 0 < y) :
    airySR y ^ (1 / 4 : ℝ) = airySA * y ^ (1 / 3 : ℝ) := by
  rw [airySR, airySB, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul hy.le, airySA]
  norm_num

theorem airyAiRem_zero_airySR {y : ℝ} (hy : 0 < y) : airyAiRem 0 (airySR y) =
    ((2 * Real.sqrt π * (airySA * y ^ (1 / 3 : ℝ)) * Real.exp (y ^ 2) * Airy.Ai (airySR y) : ℝ) : ℂ) := by
  have hr : 0 < airySR y := by unfold airySR; have := airySB_pos; positivity
  rw [airyAiRem, airyZeta_airySR hy, airyAi_ofReal, Finset.range_zero, Finset.sum_empty, sub_zero,
    show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hr.le,
    airySR_rpow_quarter hy]
  push_cast; ring

theorem airyAiDRem_zero_airySR {y : ℝ} (hy : 0 < y) : airyAiDRem 0 (airySR y) =
    ((-(2 * Real.sqrt π * Real.exp (y ^ 2) / (airySA * y ^ (1 / 3 : ℝ))) * Airy.AiD (airySR y) : ℝ) :
      ℂ) := by
  have hr : 0 < airySR y := by unfold airySR; have := airySB_pos; positivity
  rw [airyAiDRem, airyZeta_airySR hy, airyAiD_ofReal, Finset.range_zero, Finset.sum_empty, sub_zero,
    show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hr.le,
    airySR_rpow_quarter hy]
  push_cast; ring

/-- `g(y) = (e^{−2y²}/(πy)) P(y²)`, `P = 2√π r^{1/4} e^{ξ} Ai(r)` the normalized `Ai`. -/
theorem airySG_eq_rem {y : ℝ} (hy : 0 < y) :
    (airySG y : ℂ) = ((Real.exp (-2 * y ^ 2) / (π * y) : ℝ) : ℂ) * airyAiRem 0 (airySR y) := by
  rw [airyAiRem_zero_airySR hy, ← ofReal_mul]
  congr 1
  rw [airySG, airySOmega]
  have h43 : y ^ (4 / 3 : ℝ) = y ^ (1 / 3 : ℝ) * y := by
    rw [← Real.rpow_add_one hy.ne']; norm_num
  have hE : Real.exp (-y ^ 2) = Real.exp (-2 * y ^ 2) * Real.exp (y ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  have hsπ := Real.sqrt_pos.2 Real.pi_pos
  have hss : π = Real.sqrt π * Real.sqrt π := (Real.mul_self_sqrt Real.pi_pos.le).symm
  rw [h43, hE]
  set sp := Real.sqrt π
  rw [hss]
  field_simp

/-- `w̃(y) = (y e^{−2y²}/π) Q(y²)`, `Q = −2√π r^{−1/4} e^{ξ} Ai′(r)` the normalized `Ai′`. -/
theorem airySWD_eq_rem {y : ℝ} (hy : 0 < y) :
    (airySWD y : ℂ) = ((y * Real.exp (-2 * y ^ 2) / π : ℝ) : ℂ) * airyAiDRem 0 (airySR y) := by
  rw [airyAiDRem_zero_airySR hy, ← ofReal_mul]
  congr 1
  rw [airySWD]
  have h23 : y = y ^ (2 / 3 : ℝ) * y ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hy]; norm_num
  have hE : Real.exp (-y ^ 2) = Real.exp (-2 * y ^ 2) * Real.exp (y ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  have hsπ := Real.sqrt_pos.2 Real.pi_pos
  have hss : π = Real.sqrt π * Real.sqrt π := (Real.mul_self_sqrt Real.pi_pos.le).symm
  have hA := airySA_pos
  have hy3 : 0 < y ^ (1 / 3 : ℝ) := by positivity
  rw [hE, show y ^ (2 / 3 : ℝ) = y / y ^ (1 / 3 : ℝ) by
    rw [eq_div_iff hy3.ne', ← h23]]
  set sp := Real.sqrt π
  rw [hss]
  field_simp

/-! ### 9.7.20 and the remainder `R_{m,n}` -/

/-- `R_{m,n}(z)`, defined by 9.7.20. -/
noncomputable def airyAiRemRe (m n : ℕ) (z : ℂ) : ℂ :=
  airyAiRem n z - (-1) ^ n * ∑ k ∈ Finset.range m,
    (-1) ^ k * (airyU k : ℂ) * airyGp ((n - k : ℕ) : ℂ) (2 * airyZeta z) / airyZeta z ^ k

/-- **DLMF 9.7.20** (with 9.7.18 for `R_n`). -/
theorem dlmf_9_7_20 (m n : ℕ) (z : ℂ) :
    airyAiRem n z = (-1) ^ n * ∑ k ∈ Finset.range m,
      (-1) ^ k * (airyU k : ℂ) * airyGp ((n - k : ℕ) : ℂ) (2 * airyZeta z) / airyZeta z ^ k +
        airyAiRemRe m n z := by
  rw [airyAiRemRe]; ring

theorem pow_two_mul_sub_one_mul_div {y : ℂ} (hy : y ≠ 0) {n m : ℕ} (hmn : m + 1 ≤ n) :
    y ^ (2 * n - 1) * (y ^ 2 / (y ^ 2) ^ m) = y ^ (2 * (n - m) + 1) := by
  rw [mul_div_assoc', div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hy)), ← pow_mul, ← pow_add, ← pow_add]
  congr 1; omega

theorem airySR_pos {y : ℝ} (hy : 0 < y) : 0 < airySR y := by
  unfold airySR; have := airySB_pos; positivity

theorem abs_arg_airySR {y : ℝ} (hy : 0 < y) : |arg ((airySR y : ℝ) : ℂ)| < 2 * π / 3 := by
  rw [arg_ofReal_of_nonneg (airySR_pos hy).le, abs_zero]; positivity

theorem airyAiRem_airySR_sub {y : ℝ} (hy : 0 < y) (m : ℕ) :
    airyAiRem 0 (airySR y) - ∑ k ∈ Finset.range m, (((-1) ^ k * airyU k : ℝ) : ℂ) / ((y : ℂ) ^ 2) ^ k =
      airyAiRem m (airySR y) := by
  rw [airyAiRem, airyAiRem, airyZeta_airySR hy]; push_cast; simp

/-- **The integral form of `R_{m,n}`** (`m < n`, `|ph z| < 2π/3`). -/
theorem airyAiRemRe_eq {z : ℂ} (hz : z ≠ 0) (h : |arg z| < 2 * π / 3) {m n : ℕ} (hmn : m + 1 ≤ n) :
    airyAiRemRe m n z = (-1) ^ n * (airyZeta z / airyZeta z ^ n) * ((-1) ^ m / π *
      ∫ y in Ioi (0 : ℝ), ((y ^ (2 * (n - m) + 1) * Real.exp (-2 * y ^ 2) : ℝ) : ℂ) *
        (∫ s in Ioi (0 : ℝ), ((s ^ (2 * m) * airySG s : ℝ) : ℂ) / ((y : ℂ) ^ 2 + (s : ℂ) ^ 2)) /
          (airyZeta z + (y : ℂ) ^ 2)) := by
  have hζ := airyZeta_mem_slitPlane hz h
  have hζ0 := airyZeta_ne_zero hz
  set ζ := airyZeta z with hζdef
  have hJ : airySJ n ζ = ∫ y in Ioi (0 : ℝ), ((y ^ (2 * n - 1) * Real.exp (-2 * y ^ 2) / π : ℝ) : ℂ) *
      airyAiRem 0 (airySR y) / (ζ + (y : ℂ) ^ 2) := by
    rw [airySJ]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : (0 : ℝ) < y := hy
    rw [airySG_eq_rem hy0]
    have hyc : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy0.ne'
    have hp : (y : ℂ) ^ (2 * n) = (y : ℂ) ^ (2 * n - 1) * y := by
      rw [← pow_succ]; congr 1; omega
    push_cast
    rw [hp]
    field_simp
  have hint : IntegrableOn (fun y : ℝ => ((y ^ (2 * n - 1) * Real.exp (-2 * y ^ 2) / π : ℝ) : ℂ) *
      airyAiRem 0 (airySR y) / (ζ + (y : ℂ) ^ 2)) (Ioi 0) := by
    refine (integrableOn_airySJ hζ n).congr_fun (fun y hy => ?_) measurableSet_Ioi
    have hy0 : (0 : ℝ) < y := hy
    dsimp only
    rw [airySG_eq_rem hy0]
    have hp : (y : ℂ) ^ (2 * n) = (y : ℂ) ^ (2 * n - 1) * y := by
      rw [← pow_succ]; congr 1; omega
    have hyc : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy0.ne'
    push_cast
    rw [hp]
    field_simp
  have hsplit := reexp_split hmn hζ (fun k => (-1) ^ k * airyU k) ((-1) ^ m)
    (fun s => s ^ (2 * m) * airySG s) (Ψ := fun y => airyAiRem 0 (airySR y)) (fun y hy => by
      have hyc : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
      rw [airyAiRem_airySR_sub hy, airyAiRem_eq_airySJ (ofReal_ne_zero.2 (airySR_pos hy).ne')
        (abs_arg_airySR hy) m, airyZeta_airySR hy, airySJ]
      have hc : ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (2 * m) * (airySG s : ℂ) / ((y : ℂ) ^ 2 + (s : ℂ) ^ 2) =
          ∫ s in Ioi (0 : ℝ), ((s ^ (2 * m) * airySG s : ℝ) : ℂ) / ((y : ℂ) ^ 2 + (s : ℂ) ^ 2) := by
        congr 1; ext s; push_cast; ring
      rw [hc, ← pow_two_mul_sub_one_mul_div hyc hmn]
      ring) hint
  rw [airyAiRemRe, airyAiRem_eq_airySJ hz h n, ← hζdef, hJ, hsplit]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range m, (ζ / ζ ^ n) * ((((-1) ^ k * airyU k : ℝ) : ℂ) *
      ζ ^ (n - k - 1) * airyGp ((n - k : ℕ) : ℂ) (2 * ζ)) =
      (-1) ^ k * (airyU k : ℂ) * airyGp ((n - k : ℕ) : ℂ) (2 * ζ) / ζ ^ k := fun k hk => by
    have hk' := Finset.mem_range.1 hk
    have e : ζ ^ n = ζ ^ k * ζ ^ (n - k - 1) * ζ := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    rw [e]; push_cast; field_simp
  have hs : ∑ k ∈ Finset.range m, (-1) ^ n * ((ζ / ζ ^ n) * ((((-1) ^ k * airyU k : ℝ) : ℂ) *
      ζ ^ (n - k - 1) * airyGp ((n - k : ℕ) : ℂ) (2 * ζ))) =
      ∑ k ∈ Finset.range m, (-1) ^ n * ((-1) ^ k * (airyU k : ℂ) *
        airyGp ((n - k : ℕ) : ℂ) (2 * ζ) / ζ ^ k) :=
    Finset.sum_congr rfl fun k hk => by rw [hterm k hk]
  rw [← Finset.mul_sum] at hs ⊢
  simp only [mul_assoc] at hs ⊢
  rw [Finset.mul_sum (Finset.range m) _ (ζ / ζ ^ n)]
  linear_combination hs

/-- `|R_{m,n}(z)| ≤ u_m Γ(n−m)/(2π 2^{n−m}|ζ|ⁿ) + (u_m/|ζ|^m) |G_{n−m+1}(2ζ)|`. -/
theorem norm_airyAiRemRe_le {z : ℂ} (hz : z ≠ 0) (h : |arg z| < 2 * π / 3) {m n : ℕ}
    (hmn : m + 1 ≤ n) :
    ‖airyAiRemRe m n z‖ ≤ airyU m * Real.Gamma (n - m : ℕ) / (π * (2 * 2 ^ (n - m)) *
        ‖airyZeta z‖ ^ n) + airyU m / ‖airyZeta z‖ ^ m *
          ‖airyGp (((n - m : ℕ) : ℂ) + 1) (2 * airyZeta z)‖ := by
  have hζ := airyZeta_mem_slitPlane hz h
  have hρ : 0 < ‖airyZeta z‖ := norm_pos_iff.2 (airyZeta_ne_zero hz)
  have hcore := norm_reexp_core_le (κ := fun s => s ^ (2 * m) * airySG s)
    (fun s hs => mul_nonneg (pow_nonneg hs.le _) (airySG_nonneg hs.le))
    (integrableOn_pow_mul_airySG m)
    ((continuousOn_pow _).mul continuousOn_airySG) hζ (N := n - m) (by omega)
  rw [← airySMom, airySMom_eq, reexpA_eq hζ, norm_mul, norm_mul, norm_pow, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le] at hcore
  rw [airyAiRemRe_eq hz h hmn]
  simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  set ρ := ‖airyZeta z‖
  set G := ‖airyGp (((n - m : ℕ) : ℂ) + 1) (2 * airyZeta z)‖
  set Γn := Real.Gamma (n - m : ℕ)
  set I := ‖∫ y in Ioi (0 : ℝ), ((y ^ (2 * (n - m) + 1) * Real.exp (-2 * y ^ 2) : ℝ) : ℂ) *
        (∫ s in Ioi (0 : ℝ), ((s ^ (2 * m) * airySG s : ℝ) : ℂ) / ((y : ℂ) ^ 2 + (s : ℂ) ^ 2)) /
          (airyZeta z + (y : ℂ) ^ 2)‖
  have hu := airyU_pos m
  have hpn : ρ ^ n = ρ ^ (n - m) * ρ ^ m := by rw [← pow_add]; congr 1; omega
  calc ρ / ρ ^ n * (1 / π * I) ≤ ρ / ρ ^ n * (1 / π *
        (airyU m / ρ * (Γn / (2 * 2 ^ (n - m)) + π * ρ ^ (n - m) * G))) := by gcongr
    _ = _ := by rw [hpn]; field_simp

theorem gamma_div_pow_le_exp {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : (N : ℝ) ≤ x) :
    Real.Gamma N / x ^ N ≤ Real.exp (1 - N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := gMom_zero_le_exp (ρ := N) (by exact_mod_cast hN)
  rw [gMom_zero_eq_Gamma hN0, Real.rpow_neg hN0.le, Real.rpow_natCast] at h1
  calc Real.Gamma N / x ^ N ≤ Real.Gamma N / (N : ℝ) ^ N := by
        have := Real.Gamma_pos_of_pos hN0
        gcongr
    _ = Real.Gamma N * ((N : ℝ) ^ N)⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ _ := h1

theorem floor_two_mul_ge {m : ℕ} {ρ : ℝ} (hρ : (m : ℝ) + 2 ≤ ρ) : m + 1 ≤ ⌊2 * ρ⌋₊ := by
  have hn2 : 2 * ρ < ⌊2 * ρ⌋₊ + 1 := Nat.lt_floor_add_one _
  exact_mod_cast (show (m : ℝ) + 1 ≤ ⌊2 * ρ⌋₊ by linarith)

/-- The asymptotic step: with `n = ⌊2|ζ|⌋` and `N = n − m`,
`M Γ(N)/(2π 2^N |ζ|ⁿ) + (M/|ζ|^m)|G_{N+1}(2ζ)| ≤ M C e^{−2|ζ|}/|ζ|^m`. -/
theorem reexp_asymp (m : ℕ) : ∃ C R : ℝ, 0 ≤ C ∧ (m : ℝ) + 2 ≤ R ∧ ∀ ζ : ℂ, ζ ∈ slitPlane →
    R ≤ ‖ζ‖ → ∀ M : ℝ, 0 ≤ M →
      M * Real.Gamma (⌊2 * ‖ζ‖⌋₊ - m : ℕ) / (π * (2 * 2 ^ (⌊2 * ‖ζ‖⌋₊ - m)) *
          ‖ζ‖ ^ ⌊2 * ‖ζ‖⌋₊) + M / ‖ζ‖ ^ m *
            ‖airyGp (((⌊2 * ‖ζ‖⌋₊ - m : ℕ) : ℂ) + 1) (2 * ζ)‖ ≤
        M * C * Real.exp (-(2 * ‖ζ‖)) / ‖ζ‖ ^ m := by
  obtain ⟨C₁, R₁, hC₁, hG⟩ := airyGp_bound ((m : ℝ) + 2)
  refine ⟨Real.exp ((m : ℝ) + 2) / (2 * π) + C₁, max (R₁ / 2) ((m : ℝ) + 2),
    by positivity, le_max_right _ _, fun ζ hζ hR M hM => ?_⟩
  set ρ := ‖ζ‖ with hρdef
  have hR1 : R₁ / 2 ≤ ρ := (le_max_left _ _).trans hR
  have hR2 : (m : ℝ) + 2 ≤ ρ := (le_max_right _ _).trans hR
  have hρ : 0 < ρ := by linarith [show (0 : ℝ) ≤ m from m.cast_nonneg]
  set n := ⌊2 * ρ⌋₊ with hn
  have hn1 : (n : ℝ) ≤ 2 * ρ := Nat.floor_le (by positivity)
  have hn2 : 2 * ρ < n + 1 := Nat.lt_floor_add_one _
  have hmn : m + 1 ≤ n := floor_two_mul_ge hR2
  have hw : 2 * ζ ∈ slitPlane := two_mul_mem_slitPlane hζ
  have hnw : ‖2 * ζ‖ = 2 * ρ := by rw [norm_mul, Complex.norm_ofNat]
  have hq : |((n - m : ℕ) + 1 : ℝ) - ‖2 * ζ‖| ≤ (m : ℝ) + 2 := by
    rw [hnw, Nat.cast_sub (by omega), abs_le]; constructor <;> linarith
  have hGb := hG _ hw (by rw [hnw]; linarith) _ hq
  rw [hnw] at hGb
  push_cast at hGb
  have hT1 : Real.Gamma (n - m : ℕ) / (2 * ρ) ^ (n - m) ≤
      Real.exp ((m : ℝ) + 2) * Real.exp (-(2 * ρ)) := by
    refine (gamma_div_pow_le_exp (by omega) (by rw [Nat.cast_sub (by omega)]; linarith)).trans ?_
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    rw [Nat.cast_sub (by omega)]; linarith
  have hpn : ρ ^ n = ρ ^ (n - m) * ρ ^ m := by rw [← pow_add]; congr 1; omega
  have hρm := pow_pos hρ m
  have hρnm := pow_pos hρ (n - m)
  have h2 : (2 : ℝ) ^ (n - m) * ρ ^ (n - m) = (2 * ρ) ^ (n - m) := by rw [mul_pow]
  have hE := Real.exp_pos (-(2 * ρ))
  calc M * Real.Gamma (n - m : ℕ) / (π * (2 * 2 ^ (n - m)) * ρ ^ n) +
        M / ρ ^ m * ‖airyGp (((n - m : ℕ) : ℂ) + 1) (2 * ζ)‖
      = M / (2 * π) * (Real.Gamma (n - m : ℕ) / (2 * ρ) ^ (n - m)) / ρ ^ m +
        M / ρ ^ m * ‖airyGp (((n - m : ℕ) : ℂ) + 1) (2 * ζ)‖ := by
          rw [hpn, ← h2]; field_simp
    _ ≤ M / (2 * π) * (Real.exp ((m : ℝ) + 2) * Real.exp (-(2 * ρ))) / ρ ^ m +
        M / ρ ^ m * (C₁ * Real.exp (-(2 * ρ))) := by gcongr
    _ = _ := by field_simp

/-- **DLMF 9.7.23 for `R_{m,n}`**: with `n = ⌊2|ζ|⌋`, `R_{m,n}(z) = O(e^{−2|ζ|} ζ^{−m})` as
`z → ∞`, uniformly for `|ph z| < 2π/3`. -/
theorem dlmf_9_7_23_Ai (m : ℕ) : ∃ C R : ℝ, ∀ z : ℂ, z ≠ 0 → |arg z| < 2 * π / 3 →
    R ≤ ‖airyZeta z‖ → ‖airyAiRemRe m ⌊2 * ‖airyZeta z‖⌋₊ z‖ ≤
      C * Real.exp (-(2 * ‖airyZeta z‖)) / ‖airyZeta z‖ ^ m := by
  obtain ⟨C, R, _, hR, hA⟩ := reexp_asymp m
  refine ⟨airyU m * C, R, fun z hz h hRz => ?_⟩
  have hb := norm_airyAiRemRe_le hz h (floor_two_mul_ge (hR.trans hRz))
  exact hb.trans (hA _ (airyZeta_mem_slitPlane hz h) hRz _ (airyU_pos m).le)

/-! ### 9.7.21 and the remainder `S_{m,n}` -/

/-- `S_{m,n}(z)`, defined by 9.7.21 (`(−1)^{n−1}` written `(−1)^{n+1}`). -/
noncomputable def airyAiDRemRe (m n : ℕ) (z : ℂ) : ℂ :=
  airyAiDRem n z - (-1) ^ (n + 1) * ∑ k ∈ Finset.range m,
    (-1) ^ k * (airyV k : ℂ) * airyGp ((n - k : ℕ) : ℂ) (2 * airyZeta z) / airyZeta z ^ k

/-- **DLMF 9.7.21** (with 9.7.19 for `S_n`). -/
theorem dlmf_9_7_21 (m n : ℕ) (z : ℂ) :
    airyAiDRem n z = (-1) ^ (n + 1) * ∑ k ∈ Finset.range m,
      (-1) ^ k * (airyV k : ℂ) * airyGp ((n - k : ℕ) : ℂ) (2 * airyZeta z) / airyZeta z ^ k +
        airyAiDRemRe m n z := by
  rw [airyAiDRemRe]; ring

theorem airyAiDRem_airySR_sub {y : ℝ} (hy : 0 < y) (m : ℕ) :
    airyAiDRem 0 (airySR y) - ∑ k ∈ Finset.range m, (((-1) ^ k * airyV k : ℝ) : ℂ) / ((y : ℂ) ^ 2) ^ k =
      airyAiDRem m (airySR y) := by
  rw [airyAiDRem, airyAiDRem, airyZeta_airySR hy]; push_cast; simp

theorem pow_two_mul_sub_one_div {y : ℂ} (hy : y ≠ 0) {n m : ℕ} (hm : 1 ≤ m) (hmn : m + 1 ≤ n) :
    y ^ (2 * n - 1) / (y ^ 2) ^ (m - 1) = y ^ (2 * (n - m) + 1) := by
  rw [div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hy)), ← pow_mul, ← pow_add]
  congr 1; omega

/-- **The integral form of `S_{m,n}`** (`1 ≤ m < n`, `|ph z| < 2π/3`). -/
theorem airyAiDRemRe_eq {z : ℂ} (hz : z ≠ 0) (h : |arg z| < 2 * π / 3) {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m + 1 ≤ n) :
    airyAiDRemRe m n z = (-1) ^ (n + 1) / airyZeta z ^ (n - 1) * ((-1) ^ (m - 1) / π *
      ∫ y in Ioi (0 : ℝ), ((y ^ (2 * (n - m) + 1) * Real.exp (-2 * y ^ 2) : ℝ) : ℂ) *
        (∫ s in Ioi (0 : ℝ), ((s ^ (2 * (m - 1)) * airySWD s : ℝ) : ℂ) /
          ((y : ℂ) ^ 2 + (s : ℂ) ^ 2)) / (airyZeta z + (y : ℂ) ^ 2)) := by
  have hζ := airyZeta_mem_slitPlane hz h
  have hζ0 := airyZeta_ne_zero hz
  set ζ := airyZeta z with hζdef
  have hJ : airySJD (n - 1) ζ = ∫ y in Ioi (0 : ℝ),
      ((y ^ (2 * n - 1) * Real.exp (-2 * y ^ 2) / π : ℝ) : ℂ) * airyAiDRem 0 (airySR y) /
        (ζ + (y : ℂ) ^ 2) := by
    rw [airySJD]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : (0 : ℝ) < y := hy
    rw [airySWD_eq_rem hy0]
    have hp : (y : ℂ) ^ (2 * n - 1) = (y : ℂ) ^ (2 * (n - 1)) * y := by
      rw [← pow_succ]; congr 1; omega
    push_cast
    rw [hp]
    ring
  have hint : IntegrableOn (fun y : ℝ => ((y ^ (2 * n - 1) * Real.exp (-2 * y ^ 2) / π : ℝ) : ℂ) *
      airyAiDRem 0 (airySR y) / (ζ + (y : ℂ) ^ 2)) (Ioi 0) := by
    refine (integrableOn_airySJD hζ (n - 1)).congr_fun (fun y hy => ?_) measurableSet_Ioi
    have hy0 : (0 : ℝ) < y := hy
    dsimp only
    rw [airySWD_eq_rem hy0]
    have hp : (y : ℂ) ^ (2 * n - 1) = (y : ℂ) ^ (2 * (n - 1)) * y := by
      rw [← pow_succ]; congr 1; omega
    push_cast
    rw [hp]
    ring
  have hsplit := reexp_split hmn hζ (fun k => (-1) ^ k * airyV k) ((-1) ^ (m - 1))
    (fun s => s ^ (2 * (m - 1)) * airySWD s) (Ψ := fun y => airyAiDRem 0 (airySR y))
    (fun y hy => by
      have hyc : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
      obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
      rw [airyAiDRem_airySR_sub hy, airyAiDRem_eq_airySJD (ofReal_ne_zero.2 (airySR_pos hy).ne')
        (abs_arg_airySR hy) M, airyZeta_airySR hy, airySJD]
      have hc : ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (2 * M) * (airySWD s : ℂ) /
          ((y : ℂ) ^ 2 + (s : ℂ) ^ 2) = ∫ s in Ioi (0 : ℝ),
            ((s ^ (2 * (M + 1 - 1)) * airySWD s : ℝ) : ℂ) / ((y : ℂ) ^ 2 + (s : ℂ) ^ 2) := by
        congr 1; ext s; push_cast; simp
      rw [hc, ← pow_two_mul_sub_one_div hyc hm hmn]
      simp only [Nat.add_sub_cancel]
      ring) hint
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [airyAiDRemRe, airyAiDRem_eq_airySJD hz h n', ← hζdef, Nat.add_sub_cancel] at *
  rw [hJ, hsplit, mul_add, Finset.mul_sum, Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range m, (-1) ^ n' / ζ ^ n' * ((((-1) ^ k * airyV k : ℝ) : ℂ) *
      ζ ^ (n' + 1 - k - 1) * airyGp ((n' + 1 - k : ℕ) : ℂ) (2 * ζ)) =
      (-1) ^ (n' + 1 + 1) * ((-1) ^ k * (airyV k : ℂ) * airyGp ((n' + 1 - k : ℕ) : ℂ) (2 * ζ) /
        ζ ^ k) := fun k hk => by
    have hk' := Finset.mem_range.1 hk
    have e : ζ ^ n' = ζ ^ k * ζ ^ (n' + 1 - k - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [e, pow_succ, pow_succ]; push_cast; field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  rw [show ((-1 : ℂ) ^ (n' + 1 + 1)) = (-1) ^ n' by rw [pow_succ, pow_succ]; ring]
  ring

/-- `|S_{m,n}(z)| ≤ |v_m| Γ(n−m)/(2π 2^{n−m}|ζ|ⁿ) + (|v_m|/|ζ|^m) |G_{n−m+1}(2ζ)|`, `1 ≤ m < n`. -/
theorem norm_airyAiDRemRe_le {z : ℂ} (hz : z ≠ 0) (h : |arg z| < 2 * π / 3) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m + 1 ≤ n) :
    ‖airyAiDRemRe m n z‖ ≤ -airyV m * Real.Gamma (n - m : ℕ) / (π * (2 * 2 ^ (n - m)) *
        ‖airyZeta z‖ ^ n) + -airyV m / ‖airyZeta z‖ ^ m *
          ‖airyGp (((n - m : ℕ) : ℂ) + 1) (2 * airyZeta z)‖ := by
  have hζ := airyZeta_mem_slitPlane hz h
  have hρ : 0 < ‖airyZeta z‖ := norm_pos_iff.2 (airyZeta_ne_zero hz)
  have hcore := norm_reexp_core_le (κ := fun s => s ^ (2 * (m - 1)) * airySWD s)
    (fun s hs => mul_nonneg (pow_nonneg hs.le _) (airySWD_nonneg hs.le))
    (integrableOn_pow_mul_airySWD (m - 1))
    ((continuousOn_pow _).mul continuous_airySWD.continuousOn) hζ (N := n - m) (by omega)
  have hmom : ∫ s in Ioi (0 : ℝ), s ^ (2 * (m - 1)) * airySWD s = -airyV m := by
    rw [← airySMomD, airySMomD_eq, Nat.sub_add_cancel hm]
  rw [hmom, reexpA_eq hζ, norm_mul, norm_mul, norm_pow, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le] at hcore
  rw [airyAiDRemRe_eq hz h hm hmn]
  simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  set ρ := ‖airyZeta z‖
  set G := ‖airyGp (((n - m : ℕ) : ℂ) + 1) (2 * airyZeta z)‖
  set Γn := Real.Gamma (n - m : ℕ)
  set I := ‖∫ y in Ioi (0 : ℝ), ((y ^ (2 * (n - m) + 1) * Real.exp (-2 * y ^ 2) : ℝ) : ℂ) *
        (∫ s in Ioi (0 : ℝ), ((s ^ (2 * (m - 1)) * airySWD s : ℝ) : ℂ) /
          ((y : ℂ) ^ 2 + (s : ℂ) ^ 2)) / (airyZeta z + (y : ℂ) ^ 2)‖
  have hv : 0 ≤ -airyV m := by
    have := airySMomD_eq (m - 1); have := airySMomD_nonneg (m - 1)
    rw [Nat.sub_add_cancel hm] at *; linarith
  have hpn : ρ ^ n = ρ ^ (n - m) * ρ ^ m := by rw [← pow_add]; congr 1; omega
  have hpn1 : ρ ^ n = ρ ^ (n - 1) * ρ := by rw [← pow_succ]; congr 1; omega
  calc 1 / ρ ^ (n - 1) * (1 / π * I) ≤ 1 / ρ ^ (n - 1) * (1 / π *
        (-airyV m / ρ * (Γn / (2 * 2 ^ (n - m)) + π * ρ ^ (n - m) * G))) := by gcongr
    _ = _ := by
      have e : ρ ^ (n - m) * ρ ^ m = ρ ^ (n - 1) * ρ := by rw [← hpn, hpn1]
      have hb := pow_pos hρ (n - m)
      have hc : ρ ^ m = ρ ^ (n - 1) * ρ / ρ ^ (n - m) := by rw [← e]; field_simp
      rw [hpn1, hc]
      field_simp
      ring

/-- **DLMF 9.7.23 for `S_{m,n}`**: with `n = ⌊2|ζ|⌋`, `S_{m,n}(z) = O(e^{−2|ζ|} ζ^{−m})` as
`z → ∞`, uniformly for `|ph z| < 2π/3`. -/
theorem dlmf_9_7_23_AiD (m : ℕ) : ∃ C R : ℝ, ∀ z : ℂ, z ≠ 0 → |arg z| < 2 * π / 3 →
    R ≤ ‖airyZeta z‖ → ‖airyAiDRemRe m ⌊2 * ‖airyZeta z‖⌋₊ z‖ ≤
      C * Real.exp (-(2 * ‖airyZeta z‖)) / ‖airyZeta z‖ ^ m := by
  have hpos : ∀ k, 1 ≤ k → 0 ≤ -airyV k := fun k hk => by
    have := airySMomD_eq (k - 1); have := airySMomD_nonneg (k - 1)
    rw [Nat.sub_add_cancel hk] at *; linarith
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- `m = 0` from `m = 1` and one more terminant
    obtain ⟨C, R, hC, hR, hA⟩ := reexp_asymp 1
    obtain ⟨C₂, R₂, hC₂, hG⟩ := airyGp_bound 1
    refine ⟨-airyV 1 * C + C₂, max R (R₂ / 2), fun z hz h hRz => ?_⟩
    set ρ := ‖airyZeta z‖ with hρdef
    have hR1 : R ≤ ρ := (le_max_left _ _).trans hRz
    have hR2 : R₂ / 2 ≤ ρ := (le_max_right _ _).trans hRz
    have hR' : (3 : ℝ) ≤ R := by norm_num at hR; linarith
    have hρ1 : 1 ≤ ρ := by linarith
    have hρ : 0 < ρ := by linarith
    have hmn : 1 + 1 ≤ ⌊2 * ρ⌋₊ := floor_two_mul_ge (m := 1) (by norm_num; linarith)
    set n := ⌊2 * ρ⌋₊ with hn
    have hn1 : (n : ℝ) ≤ 2 * ρ := Nat.floor_le (by positivity)
    have hn2 : 2 * ρ < n + 1 := Nat.lt_floor_add_one _
    have h01 : airyAiDRemRe 0 n z = airyAiDRemRe 1 n z +
        (-1) ^ (n + 1) * (airyV 0 : ℂ) * airyGp (n : ℂ) (2 * airyZeta z) := by
      simp [airyAiDRemRe]; ring
    have hb1 := (norm_airyAiDRemRe_le hz h le_rfl hmn).trans
      (hA _ (airyZeta_mem_slitPlane hz h) hR1 _ (hpos 1 le_rfl))
    have hw : 2 * airyZeta z ∈ slitPlane := two_mul_mem_slitPlane (airyZeta_mem_slitPlane hz h)
    have hnw : ‖2 * airyZeta z‖ = 2 * ρ := by rw [norm_mul, Complex.norm_ofNat]
    have hq : |(n : ℝ) - ‖2 * airyZeta z‖| ≤ 1 := by
      rw [hnw, abs_le]; constructor <;> linarith
    have hGb := hG _ hw (by rw [hnw]; linarith) _ hq
    rw [hnw] at hGb
    rw [h01, pow_zero, div_one]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, airyV_zero,
      ofReal_one, norm_one, one_mul]
    have hE := Real.exp_pos (-(2 * ρ))
    have h1 : -airyV 1 * C * Real.exp (-(2 * ρ)) / ρ ^ 1 ≤ -airyV 1 * C * Real.exp (-(2 * ρ)) := by
      rw [pow_one]; exact div_le_self (by have := hpos 1 le_rfl; positivity) hρ1
    calc _ ≤ -airyV 1 * C * Real.exp (-(2 * ρ)) / ρ ^ 1 + C₂ * Real.exp (-(2 * ρ)) :=
          add_le_add hb1 hGb
      _ ≤ -airyV 1 * C * Real.exp (-(2 * ρ)) + C₂ * Real.exp (-(2 * ρ)) := by linarith
      _ = _ := by ring
  · obtain ⟨C, R, _, hR, hA⟩ := reexp_asymp m
    refine ⟨-airyV m * C, R, fun z hz h hRz => ?_⟩
    have hb := norm_airyAiDRemRe_le hz h hm (floor_two_mul_ge (hR.trans hRz))
    exact hb.trans (hA _ (airyZeta_mem_slitPlane hz h) hRz _ (hpos m hm))

end Azurite.DLMF
