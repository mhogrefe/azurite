/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section7StieltjesNegD
public import Azurite.Texts.DLMF.Chapter10.Section20CxHConst
public import Azurite.Texts.DLMF.Chapter10.Section20CxHFinal
public import Azurite.Texts.DLMF.Chapter10.Section41AiryC

@[expose] public section

/-!
# DLMF §10.41(v): the Airy-type expansions of §10.20 as `z → ∞` (10.41.14, 10.41.15)

For fixed `ν > 0` and `ℓ ≥ 0`, as `z → ∞` in `|ph z| ≤ π − δ`, `J_ν(νz)` and `Y_ν(νz)` are given by the truncated series 10.20.4,
10.20.5 with errors `O(ζ^{−3ℓ−3})` in the coefficient of `Ai`, `Bi` and `O(ζ^{−3ℓ−1})` (in fact `O(ζ^{−3ℓ−2})`) in that of `Ai′`,
`Bi′`; the same two error terms serve for `J`, `Y`, `H^{(1)}`, `H^{(2)}` (`dlmf_10_41_v`).

Both Hankel functions are treated at once, `σ = 1` for `H^{(1)}` and `σ = −1` for `H^{(2)}`:
* 10.41.13 at `ze^{−σπi/2}` gives `H(νz)` as a factor `E` times `∑U_m(p)ν^{−m} + O(z^{−L})` (`hankel_side`);
* 9.7.5, 9.7.6 give `Ai(e^{2σπi/3}ν^{2/3}ζ)` and its derivative as the same `E` times the Airy series (`airy_side`);
* the matching identity `match_trunc` then gives `H = Λr^{−1}(Ai·∑A_kν^{−2k} + Ai′·∑B_kν^{−2k−4/3} + E·O(z^{−2ℓ−2}))`.
The two equations are solved for the two error terms by the Wronskian 9.2.9. DLMF's outline ("re-expansion with the aid of
10.20.10, 10.20.11, and §10.41(ii)") is the same.
-/

open Complex Set Filter Topology
open scoped Real

namespace Azurite.DLMF

/-! ### Notation -/

/-- `ln(e^{2σπi/3}ν^{2/3}ζ)`. -/
noncomputable def airLx (σ ν : ℝ) (w : ℂ) : ℂ := 2 / 3 * Real.log ν + 2 * airL w - σ * (π / 3 * I)

/-- `w₀ = ζ^{½} = σic`. -/
noncomputable def airW0 (σ : ℝ) (w : ℂ) : ℂ := σ * I * airc w

/-- `X = (2/3)(e^{2σπi/3}ν^{2/3}ζ)^{3/2} = −σiνΞ`. -/
noncomputable def airX (σ ν : ℝ) (w : ℂ) : ℂ := -(σ * I * ν * (cexp w * airG (cexp (-w))))

/-- The common factor `e^{−X}/(2π^{½}x^{¼})`. -/
noncomputable def airE (σ ν : ℝ) (w : ℂ) : ℂ := cexp (-airX σ ν w) / (2 * (√π : ℝ) * cexp (airLx σ ν w / 4))

/-- `Λ = 2e^{−σπi/3}2^{½}ν^{−1/3}`. -/
noncomputable def airLam (σ ν : ℝ) : ℂ := 2 * cexp (-(σ * (π / 3 * I))) * ((√2 * ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)

/-- `e^{2σπi/3}`. -/
noncomputable def airOm (σ : ℝ) : ℂ := cexp (σ * (2 * π / 3 * I))

section Sigma

variable {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
include hσ

theorem sigma_facts : (σ : ℂ) ^ 2 = 1 ∧ ‖(σ : ℂ)‖ = 1 ∧ cexp (σ * (π / 2 * I)) = σ * I ∧ cexp (-(σ * (π / 2 * I))) = -(σ * I) ∧
    airOm σ = -cexp (-(σ * (π / 3 * I))) := by
  have h1 : cexp (π / 2 * I) = I := exp_pi_div_two_mul_I
  have h2 : cexp (-(π / 2 * I)) = -I := by rw [Complex.exp_neg, h1, inv_I]
  have h3 : cexp (2 * π / 3 * I) = -cexp (-(π / 3 * I)) := by
    rw [show (2 * π / 3 * I : ℂ) = π * I + -(π / 3 * I) by ring, Complex.exp_add, exp_pi_mul_I]; ring
  have h4 : cexp (-(2 * π / 3 * I)) = -cexp (π / 3 * I) := by
    rw [show (-(2 * π / 3 * I) : ℂ) = -(π * I) + π / 3 * I by ring, Complex.exp_add, Complex.exp_neg, exp_pi_mul_I]; norm_num
  rcases hσ with rfl | rfl
  · refine ⟨by norm_num, by simp, by simp, by simpa using h2, ?_⟩
    rw [airOm]; push_cast; simpa only [one_mul] using h3
  · refine ⟨by norm_num, by simp, ?_, ?_, ?_⟩
    · push_cast; simpa only [neg_mul, one_mul] using h2
    · push_cast; simpa only [neg_mul, one_mul, neg_neg] using h1
    · rw [airOm]; push_cast; simpa only [neg_mul, one_mul, neg_neg] using h4

theorem airW0_facts {w : ℂ} (hw : w ∈ airS) : airW0 σ w ≠ 0 ∧ airW0 σ w ^ 2 = zetaCut (cexp w) ∧
    airW0 σ w ^ 3 = -(σ * I * airc w ^ 3) ∧ ‖airW0 σ w‖ = ‖airc w‖ ∧
    qCut (cexp w) / airW0 σ w = -(σ * I * airPt (cexp (-w))) := by
  obtain ⟨s2, sn, _⟩ := sigma_facts hσ
  have hc : airc w ≠ 0 := Complex.exp_ne_zero _
  have hs : (σ : ℂ) ≠ 0 := fun h => by rw [h] at s2; norm_num at s2
  have h0 : airW0 σ w ≠ 0 := mul_ne_zero (mul_ne_zero hs I_ne_zero) hc
  obtain ⟨f1, f2, _⟩ := airc_facts hw
  refine ⟨h0, ?_, ?_, ?_, ?_⟩
  · rw [f1, airW0, mul_pow, mul_pow, s2, I_sq]; ring
  · rw [airW0]; linear_combination (σ * I ^ 3 * airc w ^ 3) * s2 + (σ * I * airc w ^ 3) * I_sq
  · rw [airW0, norm_mul, norm_mul, sn, norm_I, one_mul, one_mul]
  · rw [div_eq_iff h0, f2, airW0]
    linear_combination (airc w * airPt (cexp (-w)) * I ^ 2) * s2 + (airc w * airPt (cexp (-w))) * I_sq

theorem airX_eq {ν : ℝ} {w : ℂ} (hw : w ∈ airS) : airX σ ν w = ν * (2 / 3 * airW0 σ w ^ 3) := by
  rw [(airW0_facts hσ hw).2.2.1, airc_cube hw, airX]; ring

theorem airArg_eq {ν : ℝ} (hν : 0 < ν) {w : ℂ} (hw : w ∈ airS) :
    cN ν * zetaCut (cexp w) * airOm σ = cexp (airLx σ ν w) := by
  obtain ⟨_, _, _, _, h5⟩ := sigma_facts hσ
  have hc : cN ν = cexp (2 / 3 * Real.log ν) := by
    rw [cN, Real.rpow_def_of_pos hν]; push_cast; congr 1; ring
  rw [(airc_facts hw).1, h5, hc, airLx, sub_eq_add_neg, Complex.exp_add, Complex.exp_add, airc, ← Complex.exp_natCast_mul]
  push_cast; ring

end Sigma

/-- `ph` control: for `|ph z| ≤ π − δ` and `|z|` large, `|ℑ ln(e^{2σπi/3}ν^{2/3}ζ)| ≤ π − δ/3`. -/
theorem exists_airLx_im {δ : ℝ} (hδ : 0 < δ) : ∃ R : ℝ, airR + 1 ≤ R ∧ ∀ (σ ν : ℝ) (w : ℂ), (σ = 1 ∨ σ = -1) →
    R ≤ w.re → |w.im| ≤ π - δ → w ∈ airS ∧ |(airLx σ ν w).im| ≤ π - δ / 3 := by
  have hπ := Real.pi_pos
  have hc : ∀ᶠ t in 𝓝 (0 : ℂ), ‖log (airG t)‖ < δ / 2 := by
    have h1 : ContinuousAt (fun t => log (airG t)) 0 := analyticAt_airG.continuousAt.clog (by simp [airG_zero])
    exact h1.norm.eventually (gt_mem_nhds (by simp [airG_zero]; positivity))
  obtain ⟨R, hR, h⟩ := tendsto_exp_neg_zero (R := airR + 1) hc
  refine ⟨R, hR, fun σ ν w hσ hwR hw => ⟨⟨by linarith, by linarith⟩, ?_⟩⟩
  have h1 := (abs_im_le_norm _).trans (h w hwR).le
  have e : (airLx σ ν w).im = 2 / 3 * (w.im + (log (airG (cexp (-w)))).im) - σ * (π / 3) := by
    have e1 : (airL w).im = (w.im + (log (airG (cexp (-w)))).im) / 3 := by
      rw [airL, show ((Real.log (3 / 2) : ℂ) + w + log (airG (cexp (-w)))) / 3 =
        ((1 / 3 : ℝ) : ℂ) * ((Real.log (3 / 2) : ℂ) + w + log (airG (cexp (-w)))) by push_cast; ring, im_ofReal_mul,
        add_im, add_im, ofReal_im]; ring
    rw [airLx, show (2 / 3 * (Real.log ν : ℂ) + 2 * airL w - σ * (π / 3 * I)) =
      ((2 / 3 * Real.log ν : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * airL w - ((σ * (π / 3) : ℝ) : ℂ) * I by push_cast; ring,
      sub_im, add_im, ofReal_im, im_ofReal_mul, im_ofReal_mul, I_im, e1]; ring
  obtain ⟨l1, u1⟩ := abs_le.1 h1
  obtain ⟨l2, u2⟩ := abs_le.1 hw
  rw [e, abs_le]
  rcases hσ with rfl | rfl <;> constructor <;> linarith

/-! ### The Airy side -/

theorem airy_side {ν : ℝ} (hν : 0 < ν) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) (N : ℕ) : ∃ C R : ℝ, 0 ≤ C ∧ airR + 1 ≤ R ∧
    ∀ (σ : ℝ) (w : ℂ), (σ = 1 ∨ σ = -1) → R ≤ w.re → |w.im| ≤ π - δ → w ∈ airS ∧ ∃ ra rb : ℂ,
      ‖ra‖ ≤ C / ‖cexp w‖ ^ (N + 1) ∧ ‖rb‖ ≤ C / ‖cexp w‖ ^ (N + 1) ∧
      airyAi (cN ν * zetaCut (cexp w) * airOm σ) =
        airE σ ν w * (∑ s ∈ Finset.range (N + 1), serA (airW0 σ w) s / (ν : ℂ) ^ s + ra) ∧
      airOm σ * airyAiD (cN ν * zetaCut (cexp w) * airOm σ) =
        airE σ ν w * (-(((ν ^ (1 / 3 : ℝ) : ℝ) : ℂ) * airW0 σ w)) *
          (∑ s ∈ Finset.range (N + 1), serB (airW0 σ w) s / (ν : ℂ) ^ s + rb) := by
  have hπ := Real.pi_pos
  obtain ⟨R, hR, h⟩ := exists_airLx_im hδ
  set S₁ := Real.sin (δ / 3 / 2) ^ (3 * (N + 1)) * √(Real.sin (δ / 3 / 2)) with hS₁
  have hsin : 0 < Real.sin (δ / 3 / 2) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hS0 : 0 < S₁ := by positivity
  set a := |airyU (N + 1)| with ha
  set b := |airyU (N + 1) + (6 * N + 1) / 6 * airyU N| with hb
  refine ⟨(a + b) * (2 / ν) ^ (N + 1) / S₁, R, by positivity, hR, fun σ w hσ hwR hw => ?_⟩
  obtain ⟨hwS, hi⟩ := h σ ν w hσ hwR hw
  refine ⟨hwS, ?_⟩
  have hδ3 : 0 < δ / 3 := by positivity
  set x := cN ν * zetaCut (cexp w) * airOm σ with hx
  have hxe : x = cexp (airLx σ ν w) := airArg_eq hσ hν hwS
  have hx0 : x ≠ 0 := by rw [hxe]; exact Complex.exp_ne_zero _
  have hlog : log x = airLx σ ν w := by
    obtain ⟨l, u⟩ := abs_le.1 hi
    rw [hxe, Complex.log_exp (by linarith) (by linarith)]
  have hpow : ∀ s : ℂ, x ^ s = cexp (airLx σ ν w * s) := fun s => by rw [cpow_def_of_ne_zero hx0, hlog]
  obtain ⟨w0, _, w3, _, _⟩ := airW0_facts hσ hwS
  obtain ⟨s2, sn, _, e4, _⟩ := sigma_facts hσ
  have hsec : x ∈ closedSectorDLMF 0 (π - δ / 3) := by
    refine ⟨hx0, ?_⟩
    rw [ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one, ← log_im, hlog]; exact hi
  -- `(2/3)x^{3/2} = X`
  have hX : airyZeta x = airX σ ν w := by
    rw [airyZeta, hpow, airLx, show (2 / 3 * (Real.log ν : ℂ) + 2 * airL w - σ * (π / 3 * I)) * (3 / 2) =
      Real.log ν + ((3 : ℕ) : ℂ) * airL w + -(σ * (π / 2 * I)) by push_cast; ring, Complex.exp_add, Complex.exp_add,
      Complex.exp_natCast_mul, e4, ← ofReal_exp, Real.exp_log hν, ← airc, airX_eq hσ hwS, w3]; ring
  have hXn : ν * ‖cexp w‖ / 2 ≤ ‖airX σ ν w‖ := by
    rw [airX, norm_neg, norm_mul, norm_mul, norm_mul, sn, norm_I, norm_real, Real.norm_of_nonneg hν.le, norm_mul, one_mul, one_mul]
    have := (airG_mem (airS_good hwS)).2.1
    have h0 : 0 ≤ ν * ‖cexp w‖ := by positivity
    nlinarith
  have hz0 : 0 < ‖cexp w‖ := norm_pos_iff.2 (Complex.exp_ne_zero w)
  have hXp : 0 < ‖airX σ ν w‖ := lt_of_lt_of_le (by positivity) hXn
  have hinv : 1 / (‖airX σ ν w‖ ^ (N + 1) * S₁) ≤ (2 / ν) ^ (N + 1) / S₁ / ‖cexp w‖ ^ (N + 1) := by
    calc _ ≤ 1 / ((ν * ‖cexp w‖ / 2) ^ (N + 1) * S₁) := by gcongr
      _ = _ := by rw [div_pow, div_pow, mul_pow]; field_simp
  have hX0 : airX σ ν w ≠ 0 := norm_pos_iff.1 hXp
  have hνc : (ν : ℂ) ≠ 0 := ofReal_ne_zero.2 hν.ne'
  have hterm : ∀ (u : ℝ) (k : ℕ), (-1) ^ k * (u : ℂ) / airX σ ν w ^ k =
      (((-1) ^ k * u * (3 / 2) ^ k : ℝ) : ℂ) * (airW0 σ w)⁻¹ ^ (3 * k) / (ν : ℂ) ^ k := fun u k => by
    rw [airX_eq hσ hwS, mul_pow, mul_pow, ← pow_mul, inv_pow, show (2 / 3 : ℂ) ^ k = ((3 / 2 : ℂ) ^ k)⁻¹ by
      rw [← inv_pow]; norm_num]
    push_cast; field_simp
  have h5 := dlmf_9_7_5 hδ3 (by linarith) (N + 1) hsec
  have h6 := dlmf_9_7_6 hδ3 (by linarith) N hsec
  rw [hX] at h5 h6
  simp only [hterm] at h5 h6
  rw [mul_assoc (‖airX σ ν w‖ ^ (N + 1)), ← hS₁] at h5 h6
  have hE4 := Complex.exp_ne_zero (airLx σ ν w / 4)
  have hEX := Complex.exp_ne_zero (airX σ ν w)
  have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hπ).ne'
  have hx4 : x ^ (1 / 4 : ℂ) = cexp (airLx σ ν w / 4) := by rw [hpow]; congr 1; ring
  rw [hx4] at h5 h6
  have bd : ∀ {y : ℂ} {u : ℝ}, ‖y‖ ≤ u / (‖airX σ ν w‖ ^ (N + 1) * S₁) → |u| ≤ a + b →
      ‖y‖ ≤ (a + b) * (2 / ν) ^ (N + 1) / S₁ / ‖cexp w‖ ^ (N + 1) := fun {y u} hy hu => by
    calc ‖y‖ ≤ |u| * (1 / (‖airX σ ν w‖ ^ (N + 1) * S₁)) := by
          refine hy.trans ?_
          rw [mul_one_div]; gcongr; exact le_abs_self u
      _ ≤ (a + b) * ((2 / ν) ^ (N + 1) / S₁ / ‖cexp w‖ ^ (N + 1)) := mul_le_mul hu hinv (by positivity) (by positivity)
      _ = _ := by ring
  refine ⟨_, _, bd h5 (by rw [← ha]; linarith [abs_nonneg (airyU (N + 1) + (6 * N + 1) / 6 * airyU N)]),
    bd h6 (by rw [← hb]; linarith [abs_nonneg (airyU (N + 1))]), ?_, ?_⟩
  · have e : ∑ s ∈ Finset.range (N + 1), serA (airW0 σ w) s / (ν : ℂ) ^ s =
        ∑ k ∈ Finset.range (N + 1), (((-1) ^ k * airyU k * (3 / 2) ^ k : ℝ) : ℂ) * (airW0 σ w)⁻¹ ^ (3 * k) / (ν : ℂ) ^ k := rfl
    rw [e, add_sub_cancel, airE, Complex.exp_neg]; field_simp
  · have e : ∑ s ∈ Finset.range (N + 1), serB (airW0 σ w) s / (ν : ℂ) ^ s =
        ∑ k ∈ Finset.range (N + 1), (((-1) ^ k * airyV k * (3 / 2) ^ k : ℝ) : ℂ) * (airW0 σ w)⁻¹ ^ (3 * k) / (ν : ℂ) ^ k := rfl
    -- `e^{2σπi/3}x^{½} = ν^{1/3}w₀`
    have hh : airOm σ * (cexp (airLx σ ν w / 4) * cexp (airLx σ ν w / 4)) = ((ν ^ (1 / 3 : ℝ) : ℝ) : ℂ) * airW0 σ w := by
      have h3 : ((ν ^ (1 / 3 : ℝ) : ℝ) : ℂ) = cexp (1 / 3 * Real.log ν) := by
        rw [Real.rpow_def_of_pos hν]; push_cast; congr 1; ring
      have h7 := (sigma_facts hσ).2.2.1
      rw [← Complex.exp_add, airOm, ← Complex.exp_add, h3, airW0, ← h7, airc, ← Complex.exp_add, ← Complex.exp_add, airLx]
      congr 1; ring
    rw [e, add_sub_cancel, airE, ← hh, Complex.exp_neg]; field_simp

/-! ### The Hankel side -/

theorem hankel_side {ν : ℝ} (hν : 0 < ν) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) {L : ℕ} (hL : 1 ≤ L) : ∃ C R : ℝ,
    airR + 1 ≤ R ∧ ∀ (σ : ℝ) (w : ℂ), (σ = 1 ∨ σ = -1) → R ≤ w.re → |w.im| ≤ π - δ → w ∈ airS ∧ ∃ ρ : ℂ,
      ‖ρ‖ ≤ C / ‖cexp w‖ ^ L ∧
      σ * (2 / (π * I)) * cexp (-(σ * (ν * π * I / 2))) * besselKL ν (w - σ * (π / 2 * I) + Real.log ν) =
        airLam σ ν * (rC (cexp w))⁻¹ * (airE σ ν w *
          (∑ m ∈ Finset.range L, debyeUC m (qCut (cexp w) / airW0 σ w) / (ν : ℂ) ^ m + ρ)) := by
  have hπ := Real.pi_pos
  obtain ⟨C, R, h⟩ := dlmf_10_41_13 hν hδ hδ' hL
  refine ⟨C, max R (airR + 1), le_max_right _ _, fun σ w hσ hwR hw => ?_⟩
  have hwS : w ∈ airS := ⟨by linarith [(le_max_right _ _).trans hwR], by linarith⟩
  refine ⟨hwS, ?_⟩
  obtain ⟨s2, sn, e3, e4, _⟩ := sigma_facts hσ
  obtain ⟨w0, _, _, _, hP⟩ := airW0_facts hσ hwS
  set w' := w - σ * (π / 2 * I) with hw'
  have hre : w'.re = w.re := by
    rw [hw', show (σ : ℂ) * (π / 2 * I) = ((σ * (π / 2) : ℝ) : ℂ) * I by push_cast; ring]; simp
  have him : w'.im = w.im - σ * (π / 2) := by
    rw [hw', show (σ : ℂ) * (π / 2 * I) = ((σ * (π / 2) : ℝ) : ℂ) * I by push_cast; ring]; simp
  obtain ⟨l, u⟩ := abs_le.1 hw
  obtain ⟨ρ, h1, h2⟩ := h w' (by rw [him, abs_le]; rcases hσ with rfl | rfl <;> constructor <;> linarith)
    (by rw [hre]; exact (le_max_left _ _).trans hwR)
  have hz0 : 0 < ‖cexp w‖ := norm_pos_iff.2 (Complex.exp_ne_zero w)
  have hn : Real.exp (-(L * w.re)) = 1 / ‖cexp w‖ ^ L := by
    rw [norm_exp, ← Real.exp_natCast_mul, Real.exp_neg, one_div]
  rw [hre, hn, mul_one_div] at h1
  refine ⟨ρ, h1, ?_⟩
  set t := cexp (-w) with ht
  have hg := airS_good hwS
  obtain ⟨m, _⟩ := one_sub_sq_mem hg.2.2.1
  have hm0 := slitPlane_ne_zero m
  have et : cexp (-w') = σ * I * t := by
    rw [hw', show -(w - σ * (π / 2 * I)) = σ * (π / 2 * I) + -w by ring, Complex.exp_add, e3]
  have ew : cexp w' = -(σ * I) * cexp w := by
    rw [hw', show w - σ * (π / 2 * I) = -(σ * (π / 2 * I)) + w by ring, Complex.exp_add, e4]
  have esq : 1 + (σ * I * t) ^ 2 = 1 - t ^ 2 := by linear_combination (I ^ 2 * t ^ 2) * s2 + t ^ 2 * I_sq
  have hwt : cexp w * t = 1 := by rw [ht, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  -- `p`
  have hSP : debyeSP w' = -(qCut (cexp w) / airW0 σ w) := by rw [hP, neg_neg, debyeSP, et, debyePt, esq, airPt]; ring
  have hU : ∑ k ∈ Finset.range L, (-1) ^ k * debyeUC k (debyeSP w') / (ν : ℂ) ^ k =
      ∑ m ∈ Finset.range L, debyeUC m (qCut (cexp w) / airW0 σ w) / (ν : ℂ) ^ m :=
    Finset.sum_congr rfl fun k _ => by
      rw [hSP, (debyeUC_neg _ _).1, ← mul_assoc, ← mul_pow]; norm_num
  -- `η`
  have hη : debyeSEta w' + σ * (π / 2 * I) = -(σ * I * (cexp w * airG t)) := by
    obtain ⟨hR2, _, _⟩ := debyeRt_facts (t := I * t) (by rw [norm_mul, norm_I, one_mul]; linarith [hg.2.2.1])
    have hinv : -(I * t) + debyeRt (I * t) = (I * t + debyeRt (I * t))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by linear_combination hR2)
    have hl : log (-(I * t) + debyeRt (I * t)) = -log (I * t + debyeRt (I * t)) := by
      rw [hinv, Complex.log_inv _ (slitPlane_arg_ne_pi hg.2.2.2)]
    rw [debyeSEta, et, ew, airG]
    rcases hσ with rfl | rfl
    · rw [show ((1 : ℝ) : ℂ) * I * t = I * t by push_cast; ring]
      push_cast
      linear_combination -(I ^ 2 * log (I * t + debyeRt (I * t)) + I * π / 2) * hwt -
        log (I * t + debyeRt (I * t)) * I_sq
    · rw [show ((-1 : ℝ) : ℂ) * I * t = -(I * t) by push_cast; ring, debyeRt_neg, hl]
      push_cast
      linear_combination (I ^ 2 * log (I * t + debyeRt (I * t)) + I * π / 2) * hwt +
        log (I * t + debyeRt (I * t)) * I_sq
  have hX : -(ν * debyeSEta w') = -airX σ ν w + σ * (ν * π * I / 2) := by
    rw [airX, ← ht]; linear_combination (-(ν : ℂ)) * hη
  -- `(1 + z²)^{¼}`
  have hM : debyeSM w' = cexp (w / 2 - σ * (π / 4 * I) + log (1 - t ^ 2) / 4) := by
    rw [debyeSM, et, esq, cpow_def_of_ne_zero hm0, ← Complex.exp_add, hw']; congr 1; ring
  have hc1 : (σ : ℂ) * (2 / (π * I)) = 2 / π * cexp (-(σ * (π / 2 * I))) := by
    have := I_ne_zero
    have hπc : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
    rw [e4]; field_simp; linear_combination (σ : ℂ) * I_sq
  have h16 : cexp (airLx σ ν w / 4) = ((ν ^ (1 / 6 : ℝ) : ℝ) : ℂ) * cexp (airL w / 2 - σ * (π / 12 * I)) := by
    rw [Real.rpow_def_of_pos hν, ofReal_exp, ← Complex.exp_add, airLx]; congr 1; push_cast; ring
  have hcr : ((√(π / (2 * ν)) : ℝ) : ℂ) * (2 / π) * (2 * ((√π : ℝ) : ℂ) * ((ν ^ (1 / 6 : ℝ) : ℝ) : ℂ)) =
      2 * ((√2 * ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) := by
    have h3 : ν ^ (1 / 6 : ℝ) = ν ^ (-(1 / 3 : ℝ)) * √ν := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hν]; norm_num
    have : √(π / (2 * ν)) * (2 / π) * (2 * √π * ν ^ (1 / 6 : ℝ)) = 2 * (√2 * ν ^ (-(1 / 3 : ℝ))) := by
      have a1 : 0 < √2 := by positivity
      have a2 : 0 < √ν := Real.sqrt_pos.2 hν
      have a3 : √π ^ 2 = π := Real.sq_sqrt hπ.le
      have a4 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [h3, Real.sqrt_div hπ.le, Real.sqrt_mul (by norm_num)]
      field_simp
      rw [a3, a4]; ring
    exact_mod_cast this
  have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hπ).ne'
  have hν6 : ((ν ^ (1 / 6 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.rpow_pos_of_pos hν _).ne'
  rw [h2, hU, hc1, hX, hM, airE, h16, airLam, (airc_facts hwS).2.2, ← ht]
  set Y := ∑ m ∈ Finset.range L, debyeUC m (qCut (cexp w) / airW0 σ w) / (ν : ℂ) ^ m + ρ
  -- collect the exponentials
  have hexp : cexp (-(σ * (π / 2 * I))) * cexp (-(σ * (ν * π * I / 2))) * cexp (-airX σ ν w + σ * (ν * π * I / 2)) *
      cexp (-(w / 2 - σ * (π / 4 * I) + log (1 - t ^ 2) / 4)) =
      cexp (-(σ * (π / 3 * I))) * cexp (airL w / 2 - w / 2 - log (1 - t ^ 2) / 4) * cexp (-airX σ ν w) *
        cexp (-(airL w / 2 - σ * (π / 12 * I))) := by
    simp only [← Complex.exp_add]; congr 1; ring
  rw [div_eq_mul_inv _ (cexp (w / 2 - σ * (π / 4 * I) + log (1 - t ^ 2) / 4)), ← Complex.exp_neg]
  have hd : cexp (-airX σ ν w) / (2 * ((√π : ℝ) : ℂ) * (((ν ^ (1 / 6 : ℝ) : ℝ) : ℂ) * cexp (airL w / 2 - σ * (π / 12 * I)))) =
      cexp (-airX σ ν w) * cexp (-(airL w / 2 - σ * (π / 12 * I))) / (2 * ((√π : ℝ) : ℂ) * ((ν ^ (1 / 6 : ℝ) : ℝ) : ℂ)) := by
    rw [Complex.exp_neg (airL w / 2 - σ * (π / 12 * I))]
    have := Complex.exp_ne_zero (airL w / 2 - σ * (π / 12 * I))
    field_simp
  have hcr' : ((√(π / (2 * ν)) : ℝ) : ℂ) * (2 / π) =
      2 * ((√2 * ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) / (2 * ((√π : ℝ) : ℂ) * ((ν ^ (1 / 6 : ℝ) : ℝ) : ℂ)) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hsπ) hν6)]; exact hcr
  rw [hd]
  linear_combination (((√(π / (2 * ν)) : ℝ) : ℂ) * (2 / π) * Y) * hexp +
    (cexp (-(σ * (π / 3 * I))) * cexp (airL w / 2 - w / 2 - log (1 - t ^ 2) / 4) * cexp (-airX σ ν w) *
        cexp (-(airL w / 2 - σ * (π / 12 * I))) * Y) * hcr'

/-- `H^{(1)}_ν(νz)`, `H^{(2)}_ν(νz)` by `K_ν` on the surface. -/
theorem hankel_eq_KL {ν : ℝ} (hν : 0 < ν) {w : ℂ} (hw : |w.im| < π) :
    hankelH1 ν (ν * cexp w) = ((1 : ℝ) : ℂ) * (2 / (π * I)) * cexp (-(((1 : ℝ) : ℂ) * (ν * π * I / 2))) *
      besselKL ν (w - ((1 : ℝ) : ℂ) * (π / 2 * I) + Real.log ν) ∧
    hankelH2 ν (ν * cexp w) = ((-1 : ℝ) : ℂ) * (2 / (π * I)) * cexp (-(((-1 : ℝ) : ℂ) * (ν * π * I / 2))) *
      besselKL ν (w - ((-1 : ℝ) : ℂ) * (π / 2 * I) + Real.log ν) := by
  have hπ := Real.pi_pos
  obtain ⟨l, u⟩ := abs_lt.1 hw
  have hz0 : (ν : ℂ) * cexp w ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hν.ne') (Complex.exp_ne_zero w)
  have hi : (w + Real.log ν : ℂ).im = w.im := by simp
  have hl : log ((ν : ℂ) * cexp w) = w + Real.log ν := by
    rw [← exp_add_log hν, Complex.log_exp (by rw [hi]; exact l) (by rw [hi]; exact u.le)]
  have hI := I_ne_zero
  have hπc : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  constructor
  · have h := (dlmf_10_27_8_L (ν : ℂ) (w - ((1 : ℝ) : ℂ) * (π / 2 * I) + Real.log ν)).1
    rw [show w - ((1 : ℝ) : ℂ) * (π / 2 * I) + Real.log ν + π / 2 * I = log ((ν : ℂ) * cexp w) by rw [hl]; push_cast; ring,
      hankelH1L_log _ hz0] at h
    have e : cexp (-(((1 : ℝ) : ℂ) * (ν * π * I / 2))) * cexp (ν * π * I / 2) = 1 := by
      rw [← Complex.exp_add, show -(((1 : ℝ) : ℂ) * (ν * π * I / 2)) + ν * π * I / 2 = 0 by push_cast; ring, Complex.exp_zero]
    rw [h]
    rw [show ((1 : ℝ) : ℂ) * (2 / (π * I)) * cexp (-(((1 : ℝ) : ℂ) * (ν * π * I / 2))) *
      (π * I / 2 * cexp (ν * π * I / 2) * hankelH1 ν (ν * cexp w)) =
      (2 / (π * I) * (π * I / 2)) * (cexp (-(((1 : ℝ) : ℂ) * (ν * π * I / 2))) * cexp (ν * π * I / 2)) *
        hankelH1 ν (ν * cexp w) by push_cast; ring, e]
    field_simp
  · have h := (dlmf_10_27_8_L (ν : ℂ) (w - ((-1 : ℝ) : ℂ) * (π / 2 * I) + Real.log ν)).2
    rw [show w - ((-1 : ℝ) : ℂ) * (π / 2 * I) + Real.log ν - π / 2 * I = log ((ν : ℂ) * cexp w) by rw [hl]; push_cast; ring,
      hankelH2L_log _ hz0] at h
    have e : cexp (-(((-1 : ℝ) : ℂ) * (ν * π * I / 2))) * cexp (-(ν * π * I / 2)) = 1 := by
      rw [← Complex.exp_add, show -(((-1 : ℝ) : ℂ) * (ν * π * I / 2)) + -(ν * π * I / 2) = 0 by push_cast; ring,
        Complex.exp_zero]
    rw [h]
    rw [show ((-1 : ℝ) : ℂ) * (2 / (π * I)) * cexp (-(((-1 : ℝ) : ℂ) * (ν * π * I / 2))) *
      -(π * I / 2 * cexp (-(ν * π * I / 2)) * hankelH2 ν (ν * cexp w)) =
      (2 / (π * I) * (π * I / 2)) * (cexp (-(((-1 : ℝ) : ℂ) * (ν * π * I / 2))) * cexp (-(ν * π * I / 2))) *
        hankelH2 ν (ν * cexp w) by push_cast; ring, e]
    field_simp

/-! ### Comparison -/

/-- `H = Λr^{−1}(Ai·∑_{k≤ℓ}A_kν^{−2k} + Ai′·∑_{k≤ℓ}B_kν^{−2k−4/3} + e)`, `|e| ≤ C|E||z|^{−2ℓ−2}`, with sizes of the Airy factors. -/
theorem hankel_airy {ν : ℝ} (hν : 0 < ν) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (ℓ : ℕ) : ∃ C R : ℝ, 0 ≤ C ∧ airR + 1 ≤ R ∧
    ∀ (σ : ℝ) (w : ℂ), (σ = 1 ∨ σ = -1) → R ≤ w.re → |w.im| ≤ π - δ → w ∈ airS ∧ ∃ e : ℂ,
      ‖e‖ ≤ C * ‖airE σ ν w‖ / ‖cexp w‖ ^ (2 * (ℓ + 1)) ∧
      ‖airyAi (cN ν * zetaCut (cexp w) * airOm σ)‖ ≤ C * ‖airE σ ν w‖ ∧
      ‖airOm σ * airyAiD (cN ν * zetaCut (cexp w) * airOm σ)‖ ≤ C * ‖airE σ ν w‖ * (ν ^ (1 / 3 : ℝ) * ‖airc w‖) ∧
      ‖airc w‖ * ‖ucB ℓ (cexp w)‖ ≤ C / ‖cexp w‖ ^ (2 * ℓ + 1) ∧
      σ * (2 / (π * I)) * cexp (-(σ * (ν * π * I / 2))) * besselKL ν (w - σ * (π / 2 * I) + Real.log ν) =
        airLam σ ν * (rC (cexp w))⁻¹ *
          (airyAi (cN ν * zetaCut (cexp w) * airOm σ) * ∑ k ∈ Finset.range (ℓ + 1), ucA k (cexp w) / (ν : ℂ) ^ (2 * k) +
            airOm σ * airyAiD (cN ν * zetaCut (cexp w) * airOm σ) *
              (((ν ^ (4 / 3 : ℝ) : ℝ) : ℂ)⁻¹ * ∑ k ∈ Finset.range (ℓ + 1), ucB k (cexp w) / (ν : ℂ) ^ (2 * k)) + e) := by
  have hπ := Real.pi_pos
  obtain ⟨C₁, R₁, hC₁, hR₁, h1⟩ := airy_side hν hδ (by linarith) (2 * ℓ + 1)
  obtain ⟨C₂, R₂, hR₂, h2⟩ := hankel_side hν hδ hδ' (L := 2 * (ℓ + 1)) (by omega)
  obtain ⟨K, hK0, h3⟩ := match_trunc hν ℓ
  refine ⟨|C₂| + K + C₁ * K + C₁ * K + (K + C₁), max R₁ R₂, by positivity, hR₁.trans (le_max_left _ _), fun σ w hσ hwR hw => ?_⟩
  obtain ⟨hwS, ra, rb, a1, a2, a3, a4⟩ := h1 σ w hσ ((le_max_left _ _).trans hwR) hw
  obtain ⟨_, ρ, b1, b2⟩ := h2 σ w hσ ((le_max_right _ _).trans hwR) hw
  refine ⟨hwS, ?_⟩
  obtain ⟨w0, w2, _, wn, hP⟩ := airW0_facts hσ hwS
  obtain ⟨c1, _, c3⟩ := airc_size hwS
  obtain ⟨s2, sn, _⟩ := sigma_facts hσ
  set z := cexp w with hz
  have hz1 : 1 ≤ ‖z‖ := by
    rw [hz, norm_exp]; exact Real.one_le_exp (by linarith [airR_spec.1, hwS.1])
  have hz0 : 0 < ‖z‖ := by linarith
  have hcp : 0 < ‖airc w‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have q1 : ‖(airW0 σ w)⁻¹‖ ^ 3 ≤ 2 / ‖z‖ := by
    rw [norm_inv, wn, inv_pow, inv_le_comm₀ (by positivity) (by positivity), inv_div]; linarith
  have q2 : ‖qCut z / airW0 σ w‖ ≤ 2 / ‖z‖ := by rw [hP, norm_neg, norm_mul, norm_mul, sn, norm_I, one_mul, one_mul]; exact c3
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := h3 ‖z‖ (airW0 σ w) (qCut z) w0 hz1 q1 q2
  have hζ : zetaCut z ≠ 0 := by rw [← w2]; exact pow_ne_zero 2 w0
  have hA : ∀ k, evW (airW0 σ w) (qCut z) w0 (ufAk k) = ucA k z := fun k => (evW_Ak w0 hζ w2 k).1
  have hB : ∀ k, evW (airW0 σ w) (qCut z) w0 (ufBk k) = ucB k z := fun k => (evW_Ak w0 hζ w2 k).2
  simp only [hA] at m1 m4
  simp only [hB] at m1 m5 m6
  rw [show 2 * ℓ + 1 + 1 = 2 * (ℓ + 1) by ring] at a1 a2 a3 a4
  set L := 2 * (ℓ + 1) with hL
  set Sa := ∑ s ∈ Finset.range L, serA (airW0 σ w) s / (ν : ℂ) ^ s
  set Sb := ∑ s ∈ Finset.range L, serB (airW0 σ w) s / (ν : ℂ) ^ s
  set SA := ∑ k ∈ Finset.range (ℓ + 1), ucA k z / (ν : ℂ) ^ (2 * k)
  set SB := ∑ k ∈ Finset.range (ℓ + 1), ucB k z / (ν : ℂ) ^ (2 * k)
  set SU := ∑ m ∈ Finset.range L, debyeUC m (qCut z / airW0 σ w) / (ν : ℂ) ^ m
  set E := airE σ ν w
  have hzL : 1 ≤ ‖z‖ ^ L := one_le_pow₀ hz1
  have ra1 : ‖ra‖ ≤ C₁ := a1.trans (div_le_self hC₁ hzL)
  have rb1 : ‖rb‖ ≤ C₁ := a2.trans (div_le_self hC₁ hzL)
  have hν3 : 0 < ν ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hν _
  have hν4 : ((ν ^ (1 / 3 : ℝ) : ℝ) : ℂ) * ((ν ^ (4 / 3 : ℝ) : ℝ) : ℂ)⁻¹ = (ν : ℂ)⁻¹ := by
    rw [← ofReal_inv, ← ofReal_mul, ← ofReal_inv]; congr 1
    rw [← Real.rpow_neg hν.le, ← Real.rpow_add hν, ← Real.rpow_neg_one]; norm_num
  have hbig : K + C₁ ≤ |C₂| + K + C₁ * K + C₁ * K + (K + C₁) := by
    have := abs_nonneg C₂
    have : 0 ≤ C₁ * K := by positivity
    linarith
  refine ⟨E * ((SU + ρ) - ((Sa + ra) * SA - (Sb + rb) * (airW0 σ w / ν * SB))), ?_, ?_, ?_, ?_, ?_⟩
  · have hdec : (SU + ρ) - ((Sa + ra) * SA - (Sb + rb) * (airW0 σ w / ν * SB)) =
        ρ - (Sa * SA - Sb * (airW0 σ w / ν * SB) - SU) - ra * SA + rb * (airW0 σ w / ν * SB) := by ring
    have hb : ‖(SU + ρ) - ((Sa + ra) * SA - (Sb + rb) * (airW0 σ w / ν * SB))‖ ≤
        (|C₂| + K + C₁ * K + C₁ * K) / ‖z‖ ^ L := by
      rw [hdec]
      calc _ ≤ |C₂| / ‖z‖ ^ L + K / ‖z‖ ^ L + C₁ / ‖z‖ ^ L * K + C₁ / ‖z‖ ^ L * K := by
            refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
              (add_le_add (b1.trans (by gcongr; exact le_abs_self _)) m1)) ?_)) ?_)
            · rw [norm_mul]; gcongr
            · rw [norm_mul]; gcongr
        _ = _ := by ring
    rw [norm_mul, mul_comm, ← div_mul_eq_mul_div]
    refine mul_le_mul_of_nonneg_right (hb.trans ?_) (norm_nonneg _)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith
  · rw [a3, norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact ((norm_add_le _ _).trans (add_le_add m2 ra1)).trans hbig
  · rw [a4, norm_mul, norm_mul, norm_neg, norm_mul, wn, norm_real, Real.norm_of_nonneg hν3.le]
    have := ((norm_add_le Sb rb).trans (add_le_add m3 rb1)).trans hbig
    calc _ ≤ ‖E‖ * (ν ^ (1 / 3 : ℝ) * ‖airc w‖) * (|C₂| + K + C₁ * K + C₁ * K + (K + C₁)) := by gcongr
      _ = _ := by ring
  · rw [← wn, ← norm_mul]
    refine m6.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    linarith
  · rw [b2, a3, a4]
    have : E * (-(((ν ^ (1 / 3 : ℝ) : ℝ) : ℂ) * airW0 σ w)) * (Sb + rb) * (((ν ^ (4 / 3 : ℝ) : ℝ) : ℂ)⁻¹ * SB) =
        -(E * (Sb + rb) * (airW0 σ w / ν * SB)) := by
      rw [show airW0 σ w / (ν : ℂ) = airW0 σ w * (ν : ℂ)⁻¹ from div_eq_mul_inv _ _, ← hν4]; ring
    rw [this]; ring

/-- `|E₊E₋| = 1/(4πν^{1/3}|c|)`. -/
theorem norm_airE_mul {ν : ℝ} (hν : 0 < ν) (w : ℂ) :
    ‖airE 1 ν w‖ * ‖airE (-1) ν w‖ * (4 * π * (ν ^ (1 / 3 : ℝ) * ‖airc w‖)) = 1 := by
  have hπ := Real.pi_pos
  have h : airE 1 ν w * airE (-1) ν w * (4 * π * (((ν ^ (1 / 3 : ℝ) : ℝ) : ℂ) * airc w)) = 1 := by
    have h1 : cexp (-airX 1 ν w) * cexp (-airX (-1) ν w) = 1 := by
      rw [← Complex.exp_add, airX, airX, ← Complex.exp_zero]; congr 1; push_cast; ring
    have h2 : cexp (airLx 1 ν w / 4) * cexp (airLx (-1) ν w / 4) = ((ν ^ (1 / 3 : ℝ) : ℝ) : ℂ) * airc w := by
      rw [Real.rpow_def_of_pos hν, ofReal_exp, airc, ← Complex.exp_add, ← Complex.exp_add, airLx, airLx]
      congr 1; push_cast; ring
    have h3 : ((√π : ℝ) : ℂ) * ((√π : ℝ) : ℂ) = π := by rw [← ofReal_mul, Real.mul_self_sqrt hπ.le]
    have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hπ).ne'
    rw [airE, airE, ← h2, ← h3, div_mul_div_comm, h1]
    have := Complex.exp_ne_zero (airLx 1 ν w / 4)
    have := Complex.exp_ne_zero (airLx (-1) ν w / 4)
    field_simp; norm_num
  have h4 := congrArg norm h
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_real, norm_real, norm_one, RCLike.norm_ofNat,
    Real.norm_of_nonneg hπ.le, Real.norm_of_nonneg (Real.rpow_pos_of_pos hν _).le] at h4
  exact h4

/-- **§10.41(v)**: the Airy-type expansions of `H^{(1)}`, `H^{(2)}`, `J`, `Y` as `z → ∞`, `|ph z| ≤ π − δ`, `ν > 0`, `ℓ ≥ 0` fixed,
with common error terms `ρ_A = O(ζ^{−3ℓ−3})`, `ρ_B = O(ζ^{−3ℓ−2})`. The prefactor `2^{½}r(z)^{−1}` is `(4ζ/(1 − z²))^{¼}`
(`prefC_pow_four`), `ζ = zetaCut z`, `A_k = ucAh k`, `B_k = ucBh k` (§10.20(ii)). -/
theorem dlmf_10_41_v {ν : ℝ} (hν : 0 < ν) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (ℓ : ℕ) : ∃ C R : ℝ, 0 ≤ C ∧ ∀ z : ℂ,
    |arg z| ≤ π - δ → R ≤ ‖z‖ → 1 ≤ ‖zetaCut z‖ ∧ ∃ ρA ρB : ℂ, ‖ρA‖ ≤ C / ‖zetaCut z‖ ^ (3 * ℓ + 3) ∧
      ‖ρB‖ ≤ C / ‖zetaCut z‖ ^ (3 * ℓ + 2) ∧
      let u := cN ν * zetaCut z
      let SA := ∑ k ∈ Finset.range (ℓ + 1), ucAh k z / (ν : ℂ) ^ (2 * k) + ρA
      let SB := ((ν ^ (4 / 3 : ℝ) : ℝ) : ℂ)⁻¹ * (∑ k ∈ Finset.range ℓ, ucBh k z / (ν : ℂ) ^ (2 * k) + ρB)
      hankelH1 ν (ν * z) = airLam 1 ν * (rC z)⁻¹ * (airyAi (u * airOm 1) * SA + airOm 1 * airyAiD (u * airOm 1) * SB) ∧
      hankelH2 ν (ν * z) = airLam (-1) ν * (rC z)⁻¹ * (airyAi (u * airOm (-1)) * SA + airOm (-1) * airyAiD (u * airOm (-1)) * SB) ∧
      besselJ ν (ν * z) = ((√2 : ℝ) : ℂ) * (rC z)⁻¹ * ((ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * (airyAi u * SA + airyAiD u * SB) ∧
      besselY ν (ν * z) = -(((√2 : ℝ) : ℂ) * (rC z)⁻¹ * ((ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * (airyBi u * SA + airyBiD u * SB)) := by
  have hπ := Real.pi_pos
  obtain ⟨C, R, hC, hR, h⟩ := hankel_airy hν hδ hδ' ℓ
  set n34 : ℝ := ν ^ (4 / 3 : ℝ) with hn34
  have hn340 : 0 < n34 := Real.rpow_pos_of_pos hν _
  have hν3 : 0 < ν ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hν _
  set Q : ℝ := (9 / 4) ^ (2 * (ℓ + 1)) with hQ
  have hQ0 : 0 < Q := by positivity
  set C' := C * C * Q + (n34 * (C * C / ν ^ (1 / 3 : ℝ)) + C / ν ^ (2 * ℓ)) * Q with hC'
  refine ⟨C', max (Real.exp R) 2, by positivity, fun z hz hzR => ?_⟩
  obtain ⟨hz0, hRe⟩ := log_re_ge ((le_max_left _ _).trans hzR)
  have hz2 : 2 ≤ ‖z‖ := (le_max_right _ _).trans hzR
  have hw : |(log z).im| ≤ π - δ := by rwa [Complex.log_im]
  obtain ⟨hwS, e₁, a1, a2, a3, a4, a5⟩ := h 1 (log z) (Or.inl rfl) hRe hw
  obtain ⟨_, e₂, b1, b2, b3, _, b5⟩ := h (-1) (log z) (Or.inr rfl) hRe hw
  obtain ⟨hH1, hH2⟩ := hankel_eq_KL hν (w := log z) (by linarith)
  rw [← hH1] at a5
  rw [← hH2] at b5
  obtain ⟨c1, c2, _⟩ := airc_size hwS
  have hζc := (airc_facts hwS).1
  have hEE := norm_airE_mul hν (log z)
  rw [Complex.exp_log hz0] at a1 a2 a3 a4 a5 b1 b2 b3 b5 c1 c2 hζc
  set c := airc (log z) with hc
  set ζ := zetaCut z with hζ
  set u := cN ν * ζ with hu
  set Ea := ‖airE 1 ν (log z)‖
  set Eb := ‖airE (-1) ν (log z)‖
  have hcp : 0 < ‖c‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have hζn : ‖ζ‖ = ‖c‖ ^ 2 := by rw [hζc, norm_neg, norm_pow]
  have hz1 : 1 < ‖z‖ := by linarith
  have hc1 : 1 ≤ ‖c‖ := by
    by_contra hlt
    push Not at hlt
    have : ‖c‖ ^ 3 < 1 := pow_lt_one₀ (norm_nonneg _) hlt (by norm_num)
    linarith
  refine ⟨by rw [hζn]; exact one_le_pow₀ hc1, ?_⟩
  -- the Wronskian
  set A₁ := airyAi (u * airOm 1)
  set D₁ := airOm 1 * airyAiD (u * airOm 1)
  set A₂ := airyAi (u * airOm (-1))
  set D₂ := airOm (-1) * airyAiD (u * airOm (-1))
  have o1 : airOm 1 = cexp (2 * π * I / 3) := by rw [airOm]; congr 1; push_cast; ring
  have o2 : airOm (-1) = cexp (-(2 * π * I / 3)) := by rw [airOm]; congr 1; push_cast; ring
  have hW : A₁ * D₂ - D₁ * A₂ = -(1 / (2 * π * I)) := by
    have := dlmf_9_2_9 u
    rw [← o1, ← o2] at this
    linear_combination -this
  have hI := I_ne_zero
  have hπc : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  have hW' : (A₁ * D₂ - D₁ * A₂) * -(2 * π * I) = 1 := by rw [hW]; field_simp
  set ηA := (e₁ * D₂ - D₁ * e₂) * -(2 * π * I) with hηA
  set ηB := (A₁ * e₂ - A₂ * e₁) * -(2 * π * I) with hηB
  have s1 : A₁ * ηA + D₁ * ηB = e₁ := by rw [hηA, hηB]; linear_combination e₁ * hW'
  have s2 : A₂ * ηA + D₂ * ηB = e₂ := by rw [hηA, hηB]; linear_combination e₂ * hW'
  have hnW : ‖-(2 * π * I : ℂ)‖ = 2 * π := by
    rw [norm_neg, norm_mul, norm_I, mul_one, norm_mul, RCLike.norm_ofNat, norm_real, Real.norm_of_nonneg hπ.le]
  set ZL := ‖z‖ ^ (2 * (ℓ + 1)) with hZL
  have hZL0 : 0 < ZL := by positivity
  set g := ν ^ (1 / 3 : ℝ) * ‖c‖ with hg
  have hg0 : 0 < g := by positivity
  have hEab : Ea * Eb * g = 1 / (4 * π) := by rw [eq_div_iff (by positivity)]; linear_combination hEE
  have hηAn : ‖ηA‖ ≤ C * C / ZL := by
    rw [hηA, norm_mul, hnW]
    have h1 : ‖e₁ * D₂ - D₁ * e₂‖ ≤ 2 * (C * C * (Ea * Eb * g)) / ZL := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul e₁ D₂, norm_mul D₁ e₂]
      calc _ ≤ C * Ea / ZL * (C * Eb * g) + C * Ea * g * (C * Eb / ZL) := by gcongr
        _ = _ := by ring
    calc _ ≤ 2 * (C * C * (Ea * Eb * g)) / ZL * (2 * π) := by gcongr
      _ = _ := by rw [hEab]; field_simp; ring
  have hηBn : ‖ηB‖ ≤ C * C / ν ^ (1 / 3 : ℝ) / (‖c‖ * ZL) := by
    rw [hηB, norm_mul, hnW]
    have h1 : ‖A₁ * e₂ - A₂ * e₁‖ ≤ 2 * (C * C * (Ea * Eb)) / ZL := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul A₁ e₂, norm_mul A₂ e₁]
      calc _ ≤ C * Ea * (C * Eb / ZL) + C * Eb * (C * Ea / ZL) := by gcongr
        _ = _ := by ring
    have h2 : Ea * Eb = 1 / (4 * π) / g := by rw [eq_div_iff hg0.ne']; exact hEab
    calc _ ≤ 2 * (C * C * (Ea * Eb)) / ZL * (2 * π) := by gcongr
      _ = _ := by rw [h2, hg]; field_simp; ring
  -- powers of `|z|` against powers of `|ζ|`
  have hzc : ‖c‖ ^ 3 / (9 / 4) ≤ ‖z‖ := by rw [div_le_iff₀ (by norm_num)]; linarith
  have pw : ∀ j : ℕ, j ≤ 2 * (ℓ + 1) → 1 / ‖z‖ ^ j ≤ Q / ‖c‖ ^ (3 * j) := fun j hj => by
    calc _ ≤ 1 / (‖c‖ ^ 3 / (9 / 4)) ^ j := by gcongr
      _ = (9 / 4) ^ j / ‖c‖ ^ (3 * j) := by rw [div_pow, ← pow_mul]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
  have hB1 : ‖ucB ℓ z‖ ≤ C / (‖c‖ * ‖z‖ ^ (2 * ℓ + 1)) := by
    rw [mul_comm, ← div_div, le_div_iff₀ hcp, mul_comm]; exact a4
  have hzS : z ∈ slitPlane := by
    have := (exp_mem_slit (w := log z) (by linarith)).1; rwa [Complex.exp_log hz0] at this
  have hzne : z ≠ 1 := fun e => by rw [e, norm_one] at hz1; exact lt_irrefl _ hz1
  have hAh : ∀ k, ucAh k z = ucA k z := fun k => ucAh_eq hzS hzne
  have hBh : ∀ k, ucBh k z = ucB k z := fun k => ucBh_eq hzS hzne
  have hνn : ∀ k : ℕ, ‖(ν : ℂ) ^ k‖ = ν ^ k := fun k => by rw [norm_pow, norm_real, Real.norm_of_nonneg hν.le]
  have hn34c : ((n34 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hn340.ne'
  refine ⟨ηA, n34 * ηB + ucB ℓ z / (ν : ℂ) ^ (2 * ℓ), ?_, ?_, ?_⟩
  · refine hηAn.trans ?_
    rw [hζn, ← pow_mul, show 2 * (3 * ℓ + 3) = 3 * (2 * (ℓ + 1)) by ring, div_eq_mul_one_div]
    calc _ ≤ C * C * (Q / ‖c‖ ^ (3 * (2 * (ℓ + 1)))) := mul_le_mul_of_nonneg_left (pw _ le_rfl) (by positivity)
      _ = C * C * Q / ‖c‖ ^ (3 * (2 * (ℓ + 1))) := by ring
      _ ≤ _ := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [hC']; exact le_add_of_nonneg_right (by positivity)
  · have k1 : 1 / (‖c‖ * ‖z‖ ^ (2 * ℓ + 1)) ≤ Q / ‖ζ‖ ^ (3 * ℓ + 2) := by
      calc _ = 1 / ‖c‖ * (1 / ‖z‖ ^ (2 * ℓ + 1)) := by rw [one_div_mul_one_div]
        _ ≤ 1 / ‖c‖ * (Q / ‖c‖ ^ (3 * (2 * ℓ + 1))) := mul_le_mul_of_nonneg_left (pw _ (by omega)) (by positivity)
        _ = _ := by rw [hζn, ← pow_mul, show 2 * (3 * ℓ + 2) = 3 * (2 * ℓ + 1) + 1 by ring, pow_succ]; field_simp
    have k2 : 1 / (‖c‖ * ZL) ≤ 1 / (‖c‖ * ‖z‖ ^ (2 * ℓ + 1)) := by
      refine one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left ?_ hcp.le)
      exact pow_le_pow_right₀ hz1.le (by omega)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_div, hνn, norm_real, Real.norm_of_nonneg hn340.le]
    calc _ ≤ n34 * (C * C / ν ^ (1 / 3 : ℝ) * (Q / ‖ζ‖ ^ (3 * ℓ + 2))) + C * (Q / ‖ζ‖ ^ (3 * ℓ + 2)) / ν ^ (2 * ℓ) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (hηBn.trans ?_) hn340.le)
            (div_le_div_of_nonneg_right (hB1.trans ?_) (by positivity))
          · rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (k2.trans k1) (by positivity)
          · rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left k1 hC
      _ = (n34 * (C * C / ν ^ (1 / 3 : ℝ)) + C / ν ^ (2 * ℓ)) * Q / ‖ζ‖ ^ (3 * ℓ + 2) := by ring
      _ ≤ _ := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [hC']; exact le_add_of_nonneg_left (by positivity)
  · simp only [hAh, hBh]
    set SA := ∑ k ∈ Finset.range (ℓ + 1), ucA k z / (ν : ℂ) ^ (2 * k) with hSA
    have hSB : ((n34 : ℝ) : ℂ)⁻¹ * (∑ k ∈ Finset.range ℓ, ucB k z / (ν : ℂ) ^ (2 * k) + (n34 * ηB + ucB ℓ z / (ν : ℂ) ^ (2 * ℓ))) =
        ((n34 : ℝ) : ℂ)⁻¹ * ∑ k ∈ Finset.range (ℓ + 1), ucB k z / (ν : ℂ) ^ (2 * k) + ηB := by
      rw [Finset.sum_range_succ]; field_simp; ring
    rw [hSB]
    set SB := ((n34 : ℝ) : ℂ)⁻¹ * ∑ k ∈ Finset.range (ℓ + 1), ucB k z / (ν : ℂ) ^ (2 * k) with hSB'
    have H1 : hankelH1 ν (ν * z) = airLam 1 ν * (rC z)⁻¹ * (A₁ * (SA + ηA) + D₁ * (SB + ηB)) := by
      rw [a5, ← s1]; ring
    have H2 : hankelH2 ν (ν * z) = airLam (-1) ν * (rC z)⁻¹ * (A₂ * (SA + ηA) + D₂ * (SB + ηB)) := by
      rw [b5, ← s2]; ring
    refine ⟨H1, H2, ?_, ?_⟩
    all_goals
      have hs := sigma_facts (σ := 1) (Or.inl rfl)
      have hs' := sigma_facts (σ := -1) (Or.inr rfl)
      have L1 : airLam 1 ν = -2 * airOm 1 * ((√2 * ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) := by rw [hs.2.2.2.2, airLam]; ring
      have L2 : airLam (-1) ν = -2 * airOm (-1) * ((√2 * ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) := by rw [hs'.2.2.2.2, airLam]; ring
    · have c1 : airyAi u = -(airOm (-1) * A₂) - airOm 1 * A₁ := by
        have := dlmf_9_2_12 u; rw [← o1, ← o2] at this; linear_combination this
      have c2 : airyAiD u = -(airOm (-1) * D₂) - airOm 1 * D₁ := by
        have := dlmf_9_2_12_deriv u; rw [← o1, ← o2] at this; linear_combination this
      rw [dlmf_10_4_4_J, H1, H2, L1, L2, c1, c2]; push_cast; ring
    · have r1 : cexp (π * I / 6) = -I * airOm 1 := by
        rw [o1, ← show cexp (-(π / 2 * I)) = -I by rw [Complex.exp_neg, exp_pi_div_two_mul_I, inv_I], ← Complex.exp_add]
        congr 1; ring
      have r2 : cexp (-(π * I / 6)) = I * airOm (-1) := by
        rw [o2]; nth_rewrite 2 [← exp_pi_div_two_mul_I]; rw [← Complex.exp_add]; congr 1; ring
      have c1 : airyBi u = I * airOm (-1) * A₂ - I * airOm 1 * A₁ := by
        have := dlmf_9_2_10 u; rw [← o1, ← o2, r1, r2] at this; linear_combination this
      have c2 : airyBiD u = I * airOm (-1) * D₂ - I * airOm 1 * D₁ := by
        have := dlmf_9_2_10_deriv u; rw [← o1, ← o2, r1, r2] at this; linear_combination this
      have hY : besselY ν (ν * z) = (hankelH1 ν (ν * z) - hankelH2 ν (ν * z)) / (2 * I) := by
        rw [hankelH1, hankelH2]; field_simp; ring
      rw [hY, H1, H2, L1, L2, c1, c2, div_eq_iff (mul_ne_zero two_ne_zero hI)]
      push_cast
      linear_combination (2 * ((√2 : ℝ) : ℂ) * ((ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * (rC z)⁻¹ *
        (airOm (-1) * (A₂ * (SA + ηA) + D₂ * (SB + ηB)) - airOm 1 * (A₁ * (SA + ηA) + D₁ * (SB + ηB)))) * I_sq

/-! ### 10.41.14, 10.41.15 -/

/-- **DLMF 10.41.14**: as `z → ∞` in `|ph z| ≤ π − δ`, `ν > 0`, `ℓ ≥ 0` fixed,
`J_ν(νz) = (4ζ/(1−z²))^{¼} (Ai(ν^{2/3}ζ)/ν^{1/3} (∑_{k≤ℓ}A_k(ζ)/ν^{2k} + O(ζ^{−3ℓ−3})) +
Ai′(ν^{2/3}ζ)/ν^{5/3} (∑_{k<ℓ}B_k(ζ)/ν^{2k} + O(ζ^{−3ℓ−1})))`. -/
theorem dlmf_10_41_14 {ν : ℝ} (hν : 0 < ν) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (ℓ : ℕ) : ∃ C R : ℝ, ∀ z : ℂ,
    |arg z| ≤ π - δ → R ≤ ‖z‖ → ∃ ρA ρB : ℂ, ‖ρA‖ ≤ C / ‖zetaCut z‖ ^ (3 * ℓ + 3) ∧ ‖ρB‖ ≤ C / ‖zetaCut z‖ ^ (3 * ℓ + 1) ∧
      besselJ ν (ν * z) = ((√2 : ℝ) : ℂ) * (rC z)⁻¹ *
        (airyAi (cN ν * zetaCut z) / ((ν ^ (1 / 3 : ℝ) : ℝ) : ℂ) *
            (∑ k ∈ Finset.range (ℓ + 1), ucAh k z / (ν : ℂ) ^ (2 * k) + ρA) +
          airyAiD (cN ν * zetaCut z) / ((ν ^ (5 / 3 : ℝ) : ℝ) : ℂ) *
            (∑ k ∈ Finset.range ℓ, ucBh k z / (ν : ℂ) ^ (2 * k) + ρB)) := by
  obtain ⟨C, R, hC, h⟩ := dlmf_10_41_v hν hδ hδ' ℓ
  refine ⟨C, R, fun z hz hzR => ?_⟩
  obtain ⟨h1, ρA, ρB, a, b, _, _, hJ, _⟩ := h z hz hzR
  refine ⟨ρA, ρB, a, b.trans ?_, ?_⟩
  · exact div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_right₀ h1 (by omega))
  · have e1 : ((ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) = ((ν ^ (1 / 3 : ℝ) : ℝ) : ℂ)⁻¹ := by rw [Real.rpow_neg hν.le, ofReal_inv]
    have e2 : ((ν ^ (5 / 3 : ℝ) : ℝ) : ℂ)⁻¹ = ((ν ^ (1 / 3 : ℝ) : ℝ) : ℂ)⁻¹ * ((ν ^ (4 / 3 : ℝ) : ℝ) : ℂ)⁻¹ := by
      rw [← mul_inv, ← ofReal_mul, ← Real.rpow_add hν]; norm_num
    have e3 : ∀ a : ℂ, a / ((ν ^ (5 / 3 : ℝ) : ℝ) : ℂ) =
        a * (((ν ^ (1 / 3 : ℝ) : ℝ) : ℂ)⁻¹ * ((ν ^ (4 / 3 : ℝ) : ℝ) : ℂ)⁻¹) := fun a => by rw [div_eq_mul_inv a, e2]
    rw [hJ, e1, e3]; ring

/-- **DLMF 10.41.15**: as 10.41.14, `Y_ν(νz) = −(4ζ/(1−z²))^{¼} (Bi(ν^{2/3}ζ)/ν^{1/3} (∑_{k≤ℓ}A_k(ζ)/ν^{2k} + O(ζ^{−3ℓ−3})) +
Bi′(ν^{2/3}ζ)/ν^{5/3} (∑_{k<ℓ}B_k(ζ)/ν^{2k} + O(ζ^{−3ℓ−1})))`. -/
theorem dlmf_10_41_15 {ν : ℝ} (hν : 0 < ν) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (ℓ : ℕ) : ∃ C R : ℝ, ∀ z : ℂ,
    |arg z| ≤ π - δ → R ≤ ‖z‖ → ∃ ρA ρB : ℂ, ‖ρA‖ ≤ C / ‖zetaCut z‖ ^ (3 * ℓ + 3) ∧ ‖ρB‖ ≤ C / ‖zetaCut z‖ ^ (3 * ℓ + 1) ∧
      besselY ν (ν * z) = -(((√2 : ℝ) : ℂ) * (rC z)⁻¹ *
        (airyBi (cN ν * zetaCut z) / ((ν ^ (1 / 3 : ℝ) : ℝ) : ℂ) *
            (∑ k ∈ Finset.range (ℓ + 1), ucAh k z / (ν : ℂ) ^ (2 * k) + ρA) +
          airyBiD (cN ν * zetaCut z) / ((ν ^ (5 / 3 : ℝ) : ℝ) : ℂ) *
            (∑ k ∈ Finset.range ℓ, ucBh k z / (ν : ℂ) ^ (2 * k) + ρB))) := by
  obtain ⟨C, R, hC, h⟩ := dlmf_10_41_v hν hδ hδ' ℓ
  refine ⟨C, R, fun z hz hzR => ?_⟩
  obtain ⟨h1, ρA, ρB, a, b, _, _, _, hY⟩ := h z hz hzR
  refine ⟨ρA, ρB, a, b.trans ?_, ?_⟩
  · exact div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_right₀ h1 (by omega))
  · have e1 : ((ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) = ((ν ^ (1 / 3 : ℝ) : ℝ) : ℂ)⁻¹ := by rw [Real.rpow_neg hν.le, ofReal_inv]
    have e2 : ((ν ^ (5 / 3 : ℝ) : ℝ) : ℂ)⁻¹ = ((ν ^ (1 / 3 : ℝ) : ℝ) : ℂ)⁻¹ * ((ν ^ (4 / 3 : ℝ) : ℝ) : ℂ)⁻¹ := by
      rw [← mul_inv, ← ofReal_mul, ← Real.rpow_add hν]; norm_num
    have e3 : ∀ a : ℂ, a / ((ν ^ (5 / 3 : ℝ) : ℝ) : ℂ) =
        a * (((ν ^ (1 / 3 : ℝ) : ℝ) : ℂ)⁻¹ * ((ν ^ (4 / 3 : ℝ) : ℝ) : ℂ)⁻¹) := fun a => by rw [div_eq_mul_inv a, e2]
    rw [hY, e1, e3]; ring

end Azurite.DLMF
