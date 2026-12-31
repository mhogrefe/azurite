/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19DebyeY
public import Azurite.Texts.DLMF.Chapter11.Section11LargeMain

@[expose] public section

/-!
# DLMF 11.11.11–11.11.13, 11.11.15: `𝐀_{−ν}(λν)` for large `ν`, `0 < λ < 1`

For real `ν → +∞`, `𝐀_{−ν} = −Y_ν − 𝐄_ν − cos(πν)𝐀_ν` (11.10.16), where `𝐄_ν` and `𝐀_ν(λν)` are bounded and `−Y_ν(λν)` has the exponentially large expansion 10.19.3; this
gives 11.11.11 with the coefficients 11.11.13_5. In `|ph ν| < ½π`, `|e^{νμ}𝐀_{−ν}(λν)|` is bounded on each ray, because `λ sinh t − t ≥ μ` for `t ≥ 0`, and the
expansion extends to `|ph ν| ≤ ½π − δ` by interpolation (`IsLogExp.extend`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate Nat

namespace Azurite.DLMF

/-- **DLMF 11.11.13_5** as a definition: `(½)_k b_k(λ) = (−1)^k(1 − λ²)^{−1/4}U_k((1 − λ²)^{−1/2})`, `U_k` as in §10.41(ii). -/
noncomputable def angBk (k : ℕ) (lam : ℝ) : ℝ := (-1) ^ k * debyeU k (√(1 - lam ^ 2))⁻¹ / (√(√(1 - lam ^ 2)) * (ascPochhammer ℝ k).eval (1 / 2))

theorem ascPochhammer_half_pos (k : ℕ) : 0 < (ascPochhammer ℝ k).eval (1 / 2) := ascPochhammer_pos k _ (by norm_num)

/-- **DLMF 11.11.13_5**. -/
theorem dlmf_11_11_13_5 (k : ℕ) (lam : ℝ) :
    (ascPochhammer ℝ k).eval (1 / 2) * angBk k lam = (-1) ^ k / √(√(1 - lam ^ 2)) * debyeU k (√(1 - lam ^ 2))⁻¹ := by
  have h := (ascPochhammer_half_pos k).ne'
  rw [angBk]
  generalize (ascPochhammer ℝ k).eval (1 / 2) = P at h ⊢
  rw [← div_div, mul_div_cancel₀ _ h]; ring

/-- **DLMF 11.11.13**, `0 < λ < 1`; `(1 − λ²)^{1/4} = √√(1 − λ²)`. -/
theorem dlmf_11_11_13 {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) : angBk 0 lam = 1 / (1 - lam ^ 2) ^ (1 / 4 : ℝ) ∧
    angBk 1 lam = (2 + 3 * lam ^ 2) / (12 * (1 - lam ^ 2) ^ (7 / 4 : ℝ)) ∧ angBk 2 lam = (4 + 300 * lam ^ 2 + 81 * lam ^ 4) / (864 * (1 - lam ^ 2) ^ (13 / 4 : ℝ)) := by
  have hp : 0 < 1 - lam ^ 2 := by nlinarith
  set S := √(1 - lam ^ 2) with hS
  have hS0 : 0 < S := Real.sqrt_pos.2 hp
  have hS2 : S ^ 2 = 1 - lam ^ 2 := Real.sq_sqrt hp.le
  have hq : √S = (1 - lam ^ 2) ^ (1 / 4 : ℝ) := by rw [hS, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]; norm_num
  have h74 : (1 - lam ^ 2) ^ (7 / 4 : ℝ) = √S * S ^ 3 := by
    have e : S ^ 3 = (1 - lam ^ 2) ^ (3 / 2 : ℝ) := by rw [hS, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp.le]; norm_num
    rw [hq, e, ← Real.rpow_add hp]; norm_num
  have h134 : (1 - lam ^ 2) ^ (13 / 4 : ℝ) = √S * S ^ 6 := by
    have e : S ^ 6 = (1 - lam ^ 2) ^ (3 : ℝ) := by rw [show S ^ 6 = (S ^ 2) ^ 3 by ring, hS2]; norm_cast
    rw [hq, e, ← Real.rpow_add hp]; norm_num
  have hr0 : √S ≠ 0 := (Real.sqrt_pos.2 hS0).ne'
  have hl : lam ^ 2 = 1 - S ^ 2 := by linarith
  have hl4 : lam ^ 4 = (1 - S ^ 2) ^ 2 := by rw [← hl]; ring
  obtain ⟨u0, u1, u2, -⟩ := dlmf_10_41_10 S⁻¹
  refine ⟨?_, ?_, ?_⟩
  · rw [angBk, ← hS, u0, ← hq]; simp
  · rw [angBk, ← hS, u1, h74, hl]
    simp only [ascPochhammer_one, Polynomial.eval_X]
    field_simp; ring
  · have e2 : (ascPochhammer ℝ 2).eval (1 / 2) = 3 / 4 := by rw [ascPochhammer_succ_eval, ascPochhammer_one]; simp; norm_num
    rw [angBk, ← hS, u2, h134, hl4, hl, e2]
    field_simp; ring

/-- `e^{νμ}(½πν)^{1/2}𝐀_{−ν}(λν)`, `ν = e^L`. -/
noncomputable def angLap (lam : ℝ) (L : ℂ) : ℂ := (√(π / 2) : ℝ) * (cexp (L / 2) * cexp (cexp L * angMu lam) * angH (-1) lam L)

/-- `(½)_k b_k(λ)`. -/
noncomputable def angLapC (lam : ℝ) (k : ℕ) : ℂ := (((ascPochhammer ℝ k).eval (1 / 2) * angBk k lam : ℝ) : ℂ)

/-- `λ = 1/cosh α`, `√(1 − λ²) = tanh α`, `μ = tanh α − α < 0`. -/
theorem exists_alpha {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) : ∃ a : ℝ, 0 < a ∧ lam * Real.cosh a = 1 ∧ Real.tanh a = √(1 - lam ^ 2) ∧ angMu lam = Real.tanh a - a ∧ angMu lam < 0 := by
  set S := √(1 - lam ^ 2) with hS
  have hS0 : 0 < S := Real.sqrt_pos.2 (by nlinarith)
  have hS2 : S ^ 2 = 1 - lam ^ 2 := Real.sq_sqrt (by nlinarith)
  set a := Real.log ((1 + S) / lam) with ha
  have hE : Real.exp a = (1 + S) / lam := Real.exp_log (by positivity)
  have hE' : Real.exp (-a) = (1 - S) / lam := by
    rw [Real.exp_neg, hE, inv_div, div_eq_div_iff (by positivity) h0.ne']; linear_combination hS2
  have ha0 : 0 < a := Real.log_pos (by rw [lt_div_iff₀ h0]; linarith)
  have hch : lam * Real.cosh a = 1 := by rw [Real.cosh_eq, hE, hE']; field_simp; norm_num
  have hsh : lam * Real.sinh a = S := by rw [Real.sinh_eq, hE, hE']; field_simp; ring
  have ht : Real.tanh a = S := by
    rw [Real.tanh_eq_sinh_div_cosh, div_eq_iff (Real.cosh_pos a).ne', ← hsh]; linear_combination (-(Real.sinh a)) * hch
  refine ⟨a, ha0, hch, ht, by rw [ht, angMu], ?_⟩
  -- `x cosh x ≥ sinh x`
  have hd : ∀ x : ℝ, HasDerivAt (fun x => x * Real.cosh x - Real.sinh x) (x * Real.sinh x) x := fun x =>
    (((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)).congr_deriv (by simp)
  have h2 := le_of_deriv_nonneg_Icc hd (X := a / 2) (fun x hx _ => mul_nonneg hx (Real.sinh_nonneg_iff.2 hx)) (by linarith) le_rfl
  simp only [zero_mul, Real.sinh_zero, sub_zero] at h2
  have h3 := sub_mul_sinh_le_neg_mu h0 h1 (x := a / 2) (by linarith)
  have h4 : Real.cosh (a / 2) < Real.cosh a := Real.cosh_lt_cosh.2 (by rw [abs_of_pos (by linarith), abs_of_pos ha0]; linarith)
  have h5 : lam * Real.sinh (a / 2) ≤ lam * (a / 2 * Real.cosh (a / 2)) := by gcongr; linarith
  have h6 : lam * Real.cosh (a / 2) < 1 := by nlinarith
  nlinarith

theorem differentiable_angLap (lam : ℝ) : Differentiable ℂ (angLap lam) := by
  have := differentiable_angH (-1) lam
  unfold angLap
  fun_prop

theorem angLap_conj (lam : ℝ) (L : ℂ) : angLap lam (conj L) = conj (angLap lam L) := by
  rw [angLap, angLap, angH_conj]
  simp only [map_mul, conj_ofReal, ← Complex.exp_conj, map_div₀, map_ofNat]

theorem norm_angLap (lam : ℝ) (L : ℂ) : ‖angLap lam L‖ = √(π / 2) * (Real.exp (L.re / 2) * Real.exp (Real.exp L.re * (angMu lam * Real.cos L.im)) * ‖angH (-1) lam L‖) := by
  rw [angLap, norm_mul, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp, Complex.norm_exp, re_cexp_mul]
  congr 4
  · rw [show L / 2 = ((1 / 2 : ℝ) : ℂ) * L by push_cast; ring, re_ofReal_mul]; ring
  · rw [ofReal_re, ofReal_im]; ring_nf

theorem exists_angLap_growth {lam : ℝ} (hlam : 0 < lam) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ L : ℂ, 0 ≤ L.re → |L.im| ≤ π →
    ‖angLap lam L‖ ≤ A * Real.exp (B * Real.exp L.re) := by
  obtain ⟨A, B, hA, hB, h⟩ := exists_angH_growth (s := -1) (by simp) hlam
  refine ⟨√(π / 2) * A, 1 + |angMu lam| + B, by positivity, by positivity, fun L h0 h1 => ?_⟩
  rw [norm_angLap]
  have hE : L.re ≤ Real.exp L.re := by linarith [Real.add_one_le_exp L.re]
  have e1 : Real.exp (L.re / 2) ≤ Real.exp (1 * Real.exp L.re) := Real.exp_le_exp.2 (by linarith)
  have e2 : Real.exp (Real.exp L.re * (angMu lam * Real.cos L.im)) ≤ Real.exp (|angMu lam| * Real.exp L.re) := by
    rw [Real.exp_le_exp, mul_comm]
    gcongr
    calc _ ≤ |angMu lam * Real.cos L.im| := le_abs_self _
      _ = |angMu lam| * |Real.cos L.im| := abs_mul _ _
      _ ≤ |angMu lam| * 1 := by gcongr; exact Real.abs_cos_le_one _
      _ = _ := mul_one _
  calc _ ≤ √(π / 2) * (Real.exp (1 * Real.exp L.re) * Real.exp (|angMu lam| * Real.exp L.re) * (A * Real.exp (B * Real.exp L.re))) := by gcongr; exact h L h0 h1
    _ = _ := by rw [add_mul, add_mul, Real.exp_add, Real.exp_add]; ring

/-- `|e^{νμ}𝐀_{−ν}(λν)|` is bounded on `ph ν = −θ`, `0 ≤ θ < ½π`. -/
theorem angLap_ray {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < π / 2) : ∃ K : ℝ, ∀ L : ℂ, 0 ≤ L.re → L.im = -θ →
    ‖angLap lam L‖ ≤ K * Real.exp (1 / 2 * L.re) := by
  have hπ := Real.pi_pos
  have hcos : 0 < Real.cos θ := cos_pos_of_abs (by rwa [abs_of_nonneg hθ0])
  set c := Real.cos θ
  have hi : IntegrableOn (fun x : ℝ => Real.exp (c * angMu lam) * Real.exp (c * x - c * lam * Real.sinh x)) (Ioi 0) := (integrableOn_exp_mul_sub_sinh c (by positivity)).const_mul _
  refine ⟨√(π / 2) * ∫ x in Ioi (0 : ℝ), Real.exp (c * angMu lam) * Real.exp (c * x - c * lam * Real.sinh x), fun L hL him => ?_⟩
  set r := Real.exp L.re with hr
  have hr1 : 1 ≤ r := Real.one_le_exp hL
  have hH : Real.exp (r * (angMu lam * c)) * ‖angH (-1) lam L‖ ≤ ∫ x in Ioi (0 : ℝ), Real.exp (c * angMu lam) * Real.exp (c * x - c * lam * Real.sinh x) := by
    obtain ⟨G, hG⟩ := exists_angerPrim (((-1 : ℝ) : ℂ) * cexp L) (cexp (L + (Real.log lam : ℝ)))
    have h2 := angerAL_eq_path hG (p := 0) le_rfl (by rw [add_im, ofReal_im, add_zero, him, zero_im, add_zero, abs_neg, abs_of_nonneg hθ0]; exact hθ1)
    rw [sub_self, zero_add] at h2
    have h3 : ‖angH (-1) lam L‖ ≤ ‖∫ x in Ioi (0 : ℝ), angerInt (((-1 : ℝ) : ℂ) * cexp L) (cexp (L + (Real.log lam : ℝ))) (0 + x)‖ := norm_le_of_pi_mul (by rw [angH, h2])
    refine (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans ?_
    rw [← Real.norm_of_nonneg (Real.exp_pos (r * (angMu lam * c))).le, ← norm_smul, ← integral_smul]
    refine norm_integral_le_of_norm_le hi ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_))
    have h4 := norm_angerInt_eq (-1) (-lam) L x 0
    rw [show ((-lam : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) * cexp L = cexp (L + (Real.log lam : ℝ)) by rw [cexp_add_log h0]; push_cast; ring] at h4
    simp only [ofReal_zero, zero_mul, add_zero, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero, him, Real.cos_neg] at h4
    rw [norm_smul, zero_add, h4, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h5 := sub_mul_sinh_le_neg_mu h0 h1 (le_of_lt hx)
    have h6 : 0 ≤ (lam * Real.sinh x - x - angMu lam) * c := mul_nonneg (by linarith) hcos.le
    nlinarith
  rw [norm_angLap, him, Real.cos_neg]
  calc _ = √(π / 2) * (Real.exp (r * (angMu lam * c)) * ‖angH (-1) lam L‖) * Real.exp (1 / 2 * L.re) := by rw [show L.re / 2 = 1 / 2 * L.re by ring]; ring
    _ ≤ _ := by gcongr

/-- The expansion for real `ν`. -/
theorem angLap_real {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) : IsLogExp (angLap lam) (angLapC lam) 1 0 0 := by
  have hπ := Real.pi_pos
  obtain ⟨a, ha0, hch, hth, hmu, hmu0⟩ := exists_alpha h0 h1
  set S := √(1 - lam ^ 2) with hS
  have hS0 : 0 < S := Real.sqrt_pos.2 (by nlinarith)
  have hrS : 0 < √S := Real.sqrt_pos.2 hS0
  obtain ⟨C₀, hC₀, b₀⟩ := dlmf_11_11_8 h0 (Θ := 0) hπ (Or.inr (Or.inl (by positivity))) 0
  obtain ⟨A, B, hA, hB, hg⟩ := exists_angLap_growth h0
  have hterm : ∀ (n : ℕ) (L : ℂ), 0 ≤ L.re → ‖∑ k ∈ Finset.range n, angLapC lam k * cexp (-((k * 1 : ℝ) : ℂ) * L)‖ ≤ ∑ k ∈ Finset.range n, ‖angLapC lam k‖ := fun n L hL => by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_logExp_term]
    refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
    have : 0 ≤ (k * 1 : ℝ) * L.re := by positivity
    linarith
  have key : ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℂ, 0 ≤ L.re → 0 ≤ L.im → L.im ≤ 0 →
      ‖angLap lam L - ∑ k ∈ Finset.range n, angLapC lam k * cexp (-((k * 1 : ℝ) : ℂ) * L)‖ ≤ C * Real.exp (-(n * 1) * L.re) := fun n hn => by
    obtain ⟨K, hK⟩ := dlmf_10_19_3_Y ha0 hn
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 hK
    set R := max R₀ 1 with hR
    have hR1 : 1 ≤ R := le_max_right _ _
    set σ := ∑ k ∈ Finset.range n, ‖angLapC lam k‖ with hσ
    have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    set c := -angMu lam with hc
    have hc0 : 0 < c := by linarith
    set K₂ := √(π / 2) * ((n + 1)! / c ^ (n + 1)) * (1 + C₀) with hK₂
    refine ⟨(A * Real.exp (B * R) + σ) * R ^ n + (|K| / √S + K₂), by positivity, fun L hL i1 i2 => ?_⟩
    have hLr : L = (L.re : ℂ) := Complex.ext (by simp) (by simpa using le_antisymm i2 i1)
    set ν := Real.exp L.re with hν
    have hν0 : 0 < ν := Real.exp_pos _
    have hν1 : 1 ≤ ν := Real.one_le_exp hL
    have eL : cexp L = ν := by rw [hν, ofReal_exp, ← hLr]
    have hEn : Real.exp (-(n * 1) * L.re) = 1 / ν ^ n := by rw [hν, ← Real.exp_natCast_mul, one_div, ← Real.exp_neg]; congr 1; ring
    rw [hEn, mul_one_div]
    rcases le_total ν R with hνR | hνR
    · -- bounded `ν`
      have h3 : ‖angLap lam L‖ ≤ A * Real.exp (B * R) := (hg L hL (by rw [le_antisymm i2 i1, abs_zero]; exact hπ.le)).trans (by gcongr)
      refine (norm_sub_le _ _).trans ((add_le_add h3 (hterm n L hL)).trans ?_)
      rw [le_div_iff₀ (by positivity)]
      have : 0 ≤ |K| / √S + K₂ := by positivity
      calc _ ≤ (A * Real.exp (B * R) + σ) * R ^ n := by gcongr
        _ ≤ _ := by linarith
    · -- large `ν`
      have h3 := hR₀ ν ((le_max_left _ _).trans hνR)
      have hx : ν / Real.cosh a = lam * ν := by rw [div_eq_iff (Real.cosh_pos a).ne']; linear_combination (-ν) * hch
      rw [hx, hth] at h3
      have hz : 0 < ((lam * ν : ℝ) : ℂ).re := by rw [ofReal_re]; positivity
      have hYr : besselY ν ((lam * ν : ℝ) : ℂ) = (((besselY ν ((lam * ν : ℝ) : ℂ)).re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using besselY_ofReal_im ν (by positivity : 0 < lam * ν))
      set y := (besselY ν ((lam * ν : ℝ) : ℂ)).re with hy
      have hAc : angH (-1) lam L = -(y : ℂ) - weberEc ν ((lam * ν : ℝ) : ℂ) - cos (π * ν) * angerAc ν (lam * ν) := by
        have h4 := dlmf_11_10_16 (ν : ℂ) hz
        rw [angerA_eq_angerAc _ hz, angerA_eq_angerAc _ hz, hYr] at h4
        have h5 : L = log ((ν : ℝ) : ℂ) := by rw [← ofReal_log hν0.le, hν, Real.log_exp]; exact hLr
        have h6 := angH_log (s := -1) h0 (ν := ν) (ofReal_ne_zero.2 hν0.ne') (by rw [arg_ofReal_of_nonneg hν0.le, abs_zero]; exact hπ)
        rw [← h5, show ((-1 : ℝ) : ℂ) * ν = -ν by push_cast; ring] at h6
        rw [h6]
        push_cast at h4 ⊢
        linear_combination h4
      have hhalf : cexp (L / 2) = ((√ν : ℝ) : ℂ) := by
        
        have e : L / 2 = ((L.re * (1 / 2) : ℝ) : ℂ) := by conv_lhs => rw [hLr]
                                                          push_cast; ring
        rw [e, Real.sqrt_eq_rpow, hν, ← Real.exp_mul, ofReal_exp]
      have hexp : cexp (cexp L * angMu lam) = ((Real.exp (ν * angMu lam) : ℝ) : ℂ) := by rw [eL]; push_cast; rfl
      set q := √(π / 2) * (√ν * Real.exp (ν * angMu lam)) with hq
      have hq0 : 0 ≤ q := by positivity
      have hLap : angLap lam L = ((q * -y : ℝ) : ℂ) - q * (weberEc ν ((lam * ν : ℝ) : ℂ) + cos (π * ν) * angerAc ν (lam * ν)) := by
        rw [angLap, hAc, hhalf, hexp, hq]; push_cast; ring
      have hT : ∑ k ∈ Finset.range n, angLapC lam k * cexp (-((k * 1 : ℝ) : ℂ) * L) = ((debyeTm n ν S⁻¹ / √S : ℝ) : ℂ) := by
        rw [debyeTm, Finset.sum_div]; push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        have e1 : cexp (-((k : ℂ) * 1) * L) = ((ν : ℂ) ^ k)⁻¹ := by rw [← eL, ← Complex.exp_natCast_mul, ← Complex.exp_neg]; congr 1; ring
        rw [e1, angLapC, dlmf_11_11_13_5, ← hS]; push_cast; ring
      -- the main part
      have hmain : |q * -y - debyeTm n ν S⁻¹ / √S| ≤ |K| / √S / ν ^ n := by
        have e2 : √(π * ν * S / 2) = √(π / 2) * √ν * √S := by rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]; congr 1; ring
        have e3 : Real.exp (-(ν * (a - S))) = Real.exp (ν * angMu lam) := by congr 1; rw [hmu, hth]; ring
        rw [e2, e3] at h3
        have e4 : q * -y - debyeTm n ν S⁻¹ / √S = (-y * (√(π / 2) * √ν * √S) * Real.exp (ν * angMu lam) - debyeTm n ν S⁻¹) / √S := by rw [hq]; field_simp
        rw [e4, abs_div, abs_of_pos hrS, div_div, mul_comm (√S), ← div_div]
        gcongr
        exact h3.trans (by gcongr; exact le_abs_self K)
      -- the bounded part
      have hrest : ‖(q : ℂ) * (weberEc ν ((lam * ν : ℝ) : ℂ) + cos (π * ν) * angerAc ν (lam * ν))‖ ≤ K₂ / ν ^ n := by
        have b1 : ‖weberEc ν ((lam * ν : ℝ) : ℂ)‖ ≤ 1 := by rw [weberEc_ofReal, norm_real]; exact abs_weberE_le _ _
        have b2 : ‖angerAc ν (lam * ν)‖ ≤ C₀ := by
          have h7 := b₀ ν (by rw [arg_ofReal_of_nonneg hν0.le, abs_zero]) (by rw [norm_real, Real.norm_of_nonneg hν0.le]; exact hν1)
          rw [Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero, norm_real, Real.norm_of_nonneg hν0.le] at h7
          refine h7.trans (div_le_self hC₀ ?_)
          simpa using hν1
        have b3 : ‖cos ((π : ℂ) * ν)‖ ≤ 1 := by rw [← ofReal_mul, ← ofReal_cos, norm_real]; exact Real.abs_cos_le_one _
        have b4 : q ≤ √(π / 2) * ((n + 1)! / c ^ (n + 1)) / ν ^ n := by
          have h8 := Real.pow_div_factorial_le_exp (c * ν) (by positivity) (n + 1)
          have h9 : Real.exp (ν * angMu lam) * Real.exp (c * ν) = 1 := by rw [← Real.exp_add, hc]; ring_nf; simp
          have h10 : √ν ≤ ν := by rw [Real.sqrt_le_left hν0.le]; nlinarith
          have h11 : ν * Real.exp (ν * angMu lam) ≤ (n + 1)! / c ^ (n + 1) / ν ^ n := by
            rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
            rw [div_le_iff₀ (by positivity), mul_pow] at h8
            calc ν * Real.exp (ν * angMu lam) * ν ^ n * c ^ (n + 1) = Real.exp (ν * angMu lam) * (c ^ (n + 1) * ν ^ (n + 1)) := by ring
              _ ≤ Real.exp (ν * angMu lam) * (Real.exp (c * ν) * (n + 1)!) := by gcongr
              _ = _ := by rw [← mul_assoc, h9, one_mul]
          rw [hq, mul_div_assoc]
          gcongr
          exact (mul_le_mul_of_nonneg_right h10 (Real.exp_pos _).le).trans h11
        rw [norm_mul, norm_real, Real.norm_of_nonneg hq0]
        calc _ ≤ √(π / 2) * ((n + 1)! / c ^ (n + 1)) / ν ^ n * (1 + 1 * C₀) := by
              refine mul_le_mul b4 ((norm_add_le _ _).trans (add_le_add b1 ?_)) (norm_nonneg _) (by positivity)
              rw [norm_mul]; exact mul_le_mul b3 b2 (norm_nonneg _) zero_le_one
          _ = _ := by rw [hK₂]; ring
      have e5 : angLap lam L - ∑ k ∈ Finset.range n, angLapC lam k * cexp (-((k * 1 : ℝ) : ℂ) * L) =
          ((q * -y - debyeTm n ν S⁻¹ / √S : ℝ) : ℂ) - q * (weberEc ν ((lam * ν : ℝ) : ℂ) + cos (π * ν) * angerAc ν (lam * ν)) := by rw [hT, hLap]; push_cast; ring
      rw [e5]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_real]
      refine (add_le_add hmain hrest).trans ?_
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : 0 ≤ (A * Real.exp (B * R) + σ) * R ^ n := by positivity
      linarith
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨C, hC, h⟩ := key 1 le_rfl
    refine ⟨C + ‖angLapC lam 0‖, by positivity, fun L hL i1 i2 => ?_⟩
    have h2 := h L hL i1 i2
    have h3 : Real.exp (-((1 : ℕ) * 1) * L.re) ≤ 1 := Real.exp_le_one_iff.2 (by push_cast; linarith)
    rw [Finset.sum_range_one] at h2
    simp only [Nat.cast_zero, zero_mul, ofReal_zero, neg_zero, Complex.exp_zero, mul_one, Real.exp_zero, Finset.range_zero, Finset.sum_empty, sub_zero] at h2 ⊢
    calc ‖angLap lam L‖ = ‖(angLap lam L - angLapC lam 0) + angLapC lam 0‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by gcongr; exact h2.trans (mul_le_of_le_one_right hC (by simpa using h3)))
  · exact key n hn

/-- **DLMF 11.11.11**: for fixed `0 < λ < 1`, `𝐀_{−ν}(λν) = (2/(πν))^{1/2}e^{−νμ}(∑_{k<m} (½)_k b_k(λ)/ν^k + O(ν^{−m}))`, `|ph ν| ≤ ½π − δ`, `|ν| ≥ 1`. -/
theorem dlmf_11_11_11 {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → 1 ≤ ‖ν‖ →
    ∃ ρ : ℂ, ‖ρ‖ ≤ C / ‖ν‖ ^ m ∧ angerAc (-ν) (lam * ν) = (2 / (π * ν)) ^ (1 / 2 : ℂ) * cexp (-(ν * angMu lam)) *
      (∑ k ∈ Finset.range m, (((ascPochhammer ℝ k).eval (1 / 2) * angBk k lam : ℝ) : ℂ) / ν ^ k + ρ) := by
  have hπ := Real.pi_pos
  by_cases hδ2 : π / 2 < δ
  · exact ⟨0, le_rfl, fun ν hν => absurd (abs_nonneg (arg ν)) (by linarith)⟩
  push Not at hδ2
  obtain ⟨A, B, hA, hB, hg⟩ := exists_angLap_growth h0
  obtain ⟨K, hK⟩ := angLap_ray h0 h1 (θ := π / 2 - δ / 2) (by linarith) (by linarith)
  have s0 : IsLogExp (angLap lam) (angLapC lam) 1 (-0) 0 := by rw [neg_zero]; exact angLap_real h0 h1
  have H := (s0.extend_neg one_pos (differentiable_angLap lam) hA hB hg le_rfl (b := π / 2 - δ / 2) (by linarith) (by linarith) (M := 1 / 2) (by norm_num) hK
    (a' := π / 2 - δ) (by linarith)).conj_symm (angLap_conj lam) (fun k => by rw [angLapC, conj_ofReal])
  obtain ⟨C, hC, h⟩ := H m
  refine ⟨C, hC, fun ν hν hν1 => ?_⟩
  have hn0 : 0 < ‖ν‖ := by linarith
  have hν0 : ν ≠ 0 := norm_pos_iff.1 hn0
  obtain ⟨a1, a2⟩ := abs_le.1 hν
  have h2 := h (log ν) (by rw [log_re]; exact Real.log_nonneg hν1) (by rwa [log_im]) (by rwa [log_im])
  refine ⟨_, h2.trans (le_of_eq ?_), ?_⟩
  · rw [log_re, div_eq_mul_inv, ← Real.exp_log (pow_pos hn0 m), ← Real.exp_neg, Real.log_pow]; congr 2; ring
  · have e1 : ∑ k ∈ Finset.range m, (((ascPochhammer ℝ k).eval (1 / 2) * angBk k lam : ℝ) : ℂ) / ν ^ k = ∑ k ∈ Finset.range m, angLapC lam k * cexp (-((k * 1 : ℝ) : ℂ) * log ν) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [angLapC, div_eq_mul_inv]; congr 1
      nth_rw 1 [← Complex.exp_log hν0]
      rw [← Complex.exp_natCast_mul, ← Complex.exp_neg]; congr 1; push_cast; ring
    have hargπ : arg ν ≠ π := fun e => by rw [e] at a2; linarith
    have e2 : (2 / (π * ν)) ^ (1 / 2 : ℂ) = ((√(2 / π) : ℝ) : ℂ) * (cexp (log ν / 2))⁻¹ := by
      rw [show (2 / (π * ν) : ℂ) = ((2 / π : ℝ) : ℂ) * ν⁻¹ by push_cast; field_simp, ofReal_pos_mul_cpow (by positivity), inv_cpow _ _ hargπ, cpow_def_of_ne_zero hν0,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
      congr 3; push_cast; ring
    have e3 : ((√(2 / π) : ℝ) : ℂ) * ((√(π / 2) : ℝ) : ℂ) = 1 := by
      rw [← ofReal_mul, ← Real.sqrt_mul (by positivity), show 2 / π * (π / 2) = 1 by field_simp, Real.sqrt_one, ofReal_one]
    have e4 : cexp (-(ν * angMu lam)) * cexp (ν * angMu lam) = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have h3 : angerAc (-ν) (lam * ν) = angH (-1) lam (log ν) := by
      rw [angH_log h0 hν0 (hν.trans_lt (by linarith))]; congr 1; push_cast; ring
    rw [h3, e1, add_sub_cancel, angLap, Complex.exp_log hν0, e2]
    have h4 := Complex.exp_ne_zero (log ν / 2)
    generalize cexp (log ν / 2) = E at *
    generalize cexp (-(ν * angMu lam)) = F1 at *
    generalize cexp (ν * angMu lam) = F2 at *
    generalize ((√(2 / π) : ℝ) : ℂ) = R1 at *
    generalize ((√(π / 2) : ℝ) : ℂ) = R2 at *
    field_simp
    linear_combination (-(angH (-1) lam (log ν)) * F1 * F2) * e3 - (angH (-1) lam (log ν)) * e4

/-- **DLMF 11.11.15**: `𝐀_{−ν}(λν) ∼ (2/(πν))^{1/2}((1 + √(1−λ²))/λ)^ν e^{−ν√(1−λ²)}/(1 − λ²)^{1/4}`, `0 < λ < 1`, `|ph ν| ≤ ½π − δ`; relative error `O(1/ν)`. -/
theorem dlmf_11_11_15 {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → 1 ≤ ‖ν‖ →
    ∃ ρ : ℂ, ‖ρ‖ ≤ C / ‖ν‖ ∧ angerAc (-ν) (lam * ν) = (2 / (π * ν)) ^ (1 / 2 : ℂ) * (((1 + √(1 - lam ^ 2)) / lam : ℝ) : ℂ) ^ ν *
      (cexp (-(ν * √(1 - lam ^ 2))) / ((1 - lam ^ 2) ^ (1 / 4 : ℝ) : ℝ)) * (1 + ρ) := by
  have hp : 0 < 1 - lam ^ 2 := by nlinarith
  set S := √(1 - lam ^ 2) with hS
  have hS0 : 0 < S := Real.sqrt_pos.2 hp
  obtain ⟨C, hC, h⟩ := dlmf_11_11_11 h0 h1 hδ 1
  set Q := (1 - lam ^ 2) ^ (1 / 4 : ℝ) with hQ
  have hQ0 : 0 < Q := by positivity
  have hQc : (Q : ℂ) ≠ 0 := ofReal_ne_zero.2 hQ0.ne'
  refine ⟨C * Q, by positivity, fun ν hν hν1 => ?_⟩
  obtain ⟨ρ, hρ, e⟩ := h ν hν hν1
  refine ⟨ρ * Q, ?_, ?_⟩
  · rw [norm_mul, norm_real, Real.norm_of_nonneg hQ0.le, mul_div_right_comm]
    rw [pow_one] at hρ; gcongr
  · have hb : 0 < (1 + S) / lam := by positivity
    have e1 : (((1 + S) / lam : ℝ) : ℂ) ^ ν * cexp (-(ν * S)) = cexp (-(ν * angMu lam)) := by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 hb.ne'), ← ofReal_log hb.le, ← Complex.exp_add, angMu, ← hS]; congr 1; push_cast; ring
    rw [e, Finset.sum_range_one, (dlmf_11_11_13 h0 h1).1, ← hQ, ← e1]
    simp only [ascPochhammer_zero, Polynomial.eval_one, one_mul, pow_zero, div_one]
    push_cast
    field_simp

end Azurite.DLMF
