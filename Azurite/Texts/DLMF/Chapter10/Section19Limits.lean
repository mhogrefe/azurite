/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19Identify

@[expose] public section

/-!
# The normalizing limits of `Φ = √q · w · e^{−νξ}` as `s → −∞`

With `w(s) = ℜ(c J_ν(a eˢ))` and `c(a/2)^ν = (ν/2)^ν`, `w(s) = (ν/2)^ν e^{νs} ℜE_ν(a eˢ)`
(`debyeBesselW_eq`), so `Φ(s) = √q (ν/2)^ν ℜE_ν(a eˢ) e^{−ν(q − ln(1 + q))}`
`→ (ν/2)^ν e^{−ν(1 − ln 2)}/Γ(ν + 1) = ν^ν e^{−ν}/Γ(ν + 1)` (`tendsto_debyePhi_atBot`).
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

theorem continuous_besselE (ν : ℂ) : Continuous (besselE ν) :=
  continuous_iff_continuousAt.2 fun z => ((besselC_entire ν).hasDerivAt_qser z).continuousAt

theorem besselE_zero (ν : ℂ) : besselE ν 0 = (Gamma (ν + 1))⁻¹ := by
  rw [besselE, tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]
  simp [besselC]

/-- `Φ(s) = √q · w(s) · e^{−νξ(s)}`. -/
noncomputable def debyePhi (σ ν : ℝ) (a c : ℂ) (s : ℝ) : ℝ :=
  √(debyeQ σ s) * (debyeBesselW ν a c s).re * Real.exp (-(ν * debyeXi σ s))

theorem debyeBesselW_eq {ν : ℝ} {a c : ℂ} (ha : a ≠ 0)
    (hK : c * (a / 2) ^ (ν : ℂ) = (((ν / 2) ^ ν : ℝ) : ℂ)) (s : ℝ) :
    debyeBesselW ν a c s =
      (((ν / 2) ^ ν * Real.exp (ν * s) : ℝ) : ℂ) * besselE ν (a * (Real.exp s : ℂ)) := by
  have h1 : 1 / 2 * (a * (Real.exp s : ℂ)) = ((Real.exp s : ℝ) : ℂ) * (a / 2) := by ring
  have h2 : ((Real.exp s : ℝ) : ℂ) ^ (ν : ℂ) = ((Real.exp (ν * s) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cpow (Real.exp_pos s).le, ← Real.exp_mul, mul_comm]
  rw [debyeBesselW, besselJ_eq_mul_besselE, h1,
    ofReal_mul_cpow_of_pos (Real.exp_pos s) (div_ne_zero ha two_ne_zero), h2]
  have : c * ((((Real.exp (ν * s)) : ℝ) : ℂ) * (a / 2) ^ (ν : ℂ) * besselE ν (a * (Real.exp s : ℂ)))
      = (c * (a / 2) ^ (ν : ℂ)) * (Real.exp (ν * s) : ℂ) * besselE ν (a * (Real.exp s : ℂ)) := by
    ring
  rw [this, hK]
  push_cast
  ring

/-- `L₀ = ν^ν e^{−ν}/Γ(ν+1)`. -/
noncomputable def debyeL0 (ν : ℝ) : ℝ := ν ^ ν * Real.exp (-ν) / Real.Gamma (ν + 1)

theorem tendsto_debyePhi_atBot {σ ν : ℝ} (hν : 0 < ν) {a c : ℂ} (ha : a ≠ 0)
    (hK : c * (a / 2) ^ (ν : ℂ) = (((ν / 2) ^ ν : ℝ) : ℂ)) :
    Tendsto (debyePhi σ ν a c) atBot (𝓝 (debyeL0 ν)) := by
  have hq := tendsto_debyeQ_atBot σ
  -- `ℜE_ν(a eˢ) → 1/Γ(ν+1)`
  have hz : Tendsto (fun s : ℝ => a * (Real.exp s : ℂ)) atBot (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp Real.tendsto_exp_atBot
    simpa using this.const_mul a
  have hE := ((Complex.continuous_re.comp (continuous_besselE ν)).tendsto 0).comp hz
  rw [Function.comp_apply, besselE_zero,
    show ((ν : ℂ) + 1) = ((ν + 1 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
    ← Complex.ofReal_inv, Complex.ofReal_re] at hE
  -- the elementary factors
  have hf : Tendsto (fun s => √(debyeQ σ s) * Real.exp (-(ν * (debyeQ σ s - Real.log (1 + debyeQ σ s)))))
      atBot (𝓝 (√1 * Real.exp (-(ν * (1 - Real.log (1 + 1)))))) := by
    refine ((Real.continuous_sqrt.tendsto 1).comp hq).mul ?_
    refine (Real.continuous_exp.tendsto _).comp ?_
    refine (((hq.sub ((Real.continuousAt_log (by norm_num)).tendsto.comp
      (tendsto_const_nhds.add hq))).const_mul ν).neg)
  have := (hf.mul hE).const_mul ((ν / 2) ^ ν)
  convert this using 1
  · funext s
    simp only [debyePhi, Function.comp_apply, debyeBesselW_eq ha hK s, Complex.re_ofReal_mul,
      debyeXi]
    rw [show -(ν * (debyeQ σ s + s - Real.log (1 + debyeQ σ s))) =
      -(ν * (debyeQ σ s - Real.log (1 + debyeQ σ s))) + -(ν * s) by ring, Real.exp_add]
    have := Real.exp_pos (ν * s)
    rw [show Real.exp (-(ν * s)) = (Real.exp (ν * s))⁻¹ by rw [Real.exp_neg]]
    field_simp
  · rw [debyeL0, Real.sqrt_one, one_mul, show (1 : ℝ) + 1 = 2 by norm_num]
    rw [show -(ν * (1 - Real.log 2)) = -ν + ν * Real.log 2 by ring, Real.exp_add,
      show Real.exp (ν * Real.log 2) = 2 ^ ν by
        rw [Real.rpow_def_of_pos two_pos, mul_comm]]
    rw [Real.div_rpow hν.le zero_le_two]
    have h2 : (0 : ℝ) < 2 ^ ν := Real.rpow_pos_of_pos two_pos ν
    field_simp

/-! ### `I_ν(x) ∼ eˣ/(2πx)^{1/2}` (from Hankel's expansions on `ph z = π/2`) -/

theorem log_I_mul_ofReal {x : ℝ} (hx : 0 < x) :
    Complex.log (I * x) = (Real.log x : ℂ) + ((π / 2 : ℝ) : ℂ) * I := by
  rw [mul_comm, log_ofReal_mul hx I_ne_zero, Complex.log_I]; push_cast; ring

/-- The exponential bookkeeping on `ph z = π/2`. -/
theorem cexp_debye_phase (ν x : ℝ) (hx : 0 < x) (s : ℂ) :
    cexp (-(ν * π / 2 * I)) * cexp (-(((Real.log x : ℂ) + ((π / 2 : ℝ) : ℂ) * I) / 2)) *
      cexp (s * I * hankelOmega ν (I * x)) * (Real.exp (-x) : ℂ) =
      (Real.exp (-(Real.log x / 2)) : ℂ) *
        cexp ((-s - 1) * x + (-(ν * π / 2) - π / 4 - s * (ν * π / 2 + π / 4)) * I) := by
  push_cast
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [hankelOmega]
  ring_nf
  rw [I_sq]
  ring

theorem norm_cexp_phase (a b : ℝ) : ‖cexp ((a : ℂ) + (b : ℂ) * I)‖ = Real.exp a := by
  rw [Complex.norm_exp]; simp

/-- **`e^{−iνπ/2} J_ν(ix) (2πx)^{1/2} e^{−x} → 1`** as `x → +∞`. -/
theorem tendsto_besselJ_imag (ν : ℝ) :
    Tendsto (fun x : ℝ => cexp (-(ν * π / 2 * I)) * besselJ ν (I * x) *
      ((√(2 * π * x) * Real.exp (-x) : ℝ) : ℂ)) atTop (𝓝 1) := by
  have hδ : (0 : ℝ) < π / 2 := by positivity
  obtain ⟨C1, R1, h1⟩ := dlmf_10_17_5 (ν : ℂ) hδ le_rfl 1
  obtain ⟨C2, R2, h2⟩ := dlmf_10_17_6 (ν : ℂ) hδ le_rfl 1
  set X := max 1 (max (Real.exp R1) (Real.exp R2))
  have hbound : ∀ x : ℝ, X ≤ x → ‖cexp (-(ν * π / 2 * I)) * besselJ ν (I * x) *
      ((√(2 * π * x) * Real.exp (-x) : ℝ) : ℂ) - 1‖ ≤
        |C2| / x + Real.exp (-(2 * x)) * (1 + |C1| / x) := by
    intro x hx
    have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
    have hx0 : 0 < x := by linarith
    have hlog1 : R1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le hx0]
      exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
    have hlog2 : R2 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le hx0]
      exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
    set w : ℂ := (Real.log x : ℂ) + ((π / 2 : ℝ) : ℂ) * I
    have hwre : w.re = Real.log x := by simp [w]
    have hwim : w.im = π / 2 := by simp [w]
    have hlogw : Complex.log (I * x) = w := log_I_mul_ofReal hx0
    have hIx : I * (x : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hx0.ne')
    have hexpw : cexp w = I * x := by rw [← hlogw, Complex.exp_log hIx]
    obtain ⟨ρ1, hρ1, e1⟩ := h1 w (by rw [hwim]; linarith [Real.pi_pos])
      (by rw [hwim]; linarith [Real.pi_pos]) (by rw [hwre]; exact hlog1)
    obtain ⟨ρ2, hρ2, e2⟩ := h2 w (by rw [hwim]; linarith [Real.pi_pos])
      (by rw [hwim]; linarith [Real.pi_pos]) (by rw [hwre]; exact hlog2)
    rw [← hlogw, hankelH1L_log _ hIx] at e1
    rw [← hlogw, hankelH2L_log _ hIx] at e2
    rw [hlogw, hexpw] at e1 e2
    simp only [Finset.sum_range_one, pow_zero, hankelA_zero, Nat.cast_zero, neg_zero, zero_mul,
      Complex.exp_zero, mul_one, one_mul] at e1 e2
    have hJ : besselJ (ν : ℂ) (I * x) = (hankelH1 ν (I * x) + hankelH2 ν (I * x)) / 2 := by
      simp only [hankelH1, hankelH2]; ring
    have hρ1' : ‖ρ1‖ ≤ |C1| / x := by
      refine hρ1.trans ?_
      rw [hwre, Nat.cast_one, one_mul, Real.exp_neg, Real.exp_log hx0, ← div_eq_mul_inv]
      gcongr; exact le_abs_self _
    have hρ2' : ‖ρ2‖ ≤ |C2| / x := by
      refine hρ2.trans ?_
      rw [hwre, Nat.cast_one, one_mul, Real.exp_neg, Real.exp_log hx0, ← div_eq_mul_inv]
      gcongr; exact le_abs_self _
    -- the two phases
    have hsqx : Real.exp (Real.log x / 2) = √x := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0]; ring_nf
    have hsx : √(2 * π * x) * Real.exp (-(Real.log x / 2)) = √(2 * π) := by
      rw [Real.sqrt_mul (by positivity), Real.exp_neg, hsqx]
      have := Real.sqrt_pos.2 hx0
      field_simp
    have hc : √(2 / π) * √(2 * π) = 2 := by
      rw [← Real.sqrt_mul (by positivity), show 2 / π * (2 * π) = (2 : ℝ) ^ 2 by field_simp]
      exact Real.sqrt_sq (by norm_num)
    have hK : √(2 / π) * (√(2 * π * x) * Real.exp (-(Real.log x / 2))) = 2 := by rw [hsx, hc]
    set c := cexp (-(ν * π / 2 * I))
    set ew := cexp (-(((Real.log x : ℂ) + ((π / 2 : ℝ) : ℂ) * I) / 2))
    have P2 := cexp_debye_phase ν x hx0 (-1)
    have P1 := cexp_debye_phase ν x hx0 1
    rw [show (-1 : ℂ) * I * hankelOmega ν (I * x) = -(I * hankelOmega ν (I * x)) by ring,
      show ((-(-1 : ℂ) - 1) * x + (-(ν * π / 2) - π / 4 - (-1) * (ν * π / 2 + π / 4)) * I) = 0 by
        ring, Complex.exp_zero, mul_one] at P2
    rw [one_mul] at P1
    have E2 : c * hankelH2 ν (I * x) * ((√(2 * π * x) * Real.exp (-x) : ℝ) : ℂ) = 2 * (1 + ρ2) := by
      rw [e2]
      have : c * (((√(2 / π) : ℝ) : ℂ) * ew * cexp (-(I * hankelOmega ν (I * x))) * (1 + ρ2)) *
          ((√(2 * π * x) * Real.exp (-x) : ℝ) : ℂ) = ((√(2 / π) * √(2 * π * x) : ℝ) : ℂ) * (1 + ρ2) *
          (c * ew * cexp (-(I * hankelOmega ν (I * x))) * (Real.exp (-x) : ℂ)) := by
        push_cast; ring
      rw [this, P2, show ((√(2 / π) * √(2 * π * x) : ℝ) : ℂ) * (1 + ρ2) *
          ((Real.exp (-(Real.log x / 2)) : ℝ) : ℂ) =
          ((√(2 / π) * (√(2 * π * x) * Real.exp (-(Real.log x / 2))) : ℝ) : ℂ) * (1 + ρ2) by
        push_cast; ring, hK]
      push_cast; ring
    have E1 : ‖c * hankelH1 ν (I * x) * ((√(2 * π * x) * Real.exp (-x) : ℝ) : ℂ)‖ ≤
        2 * (Real.exp (-(2 * x)) * (1 + |C1| / x)) := by
      rw [e1]
      have : c * (((√(2 / π) : ℝ) : ℂ) * ew * cexp (I * hankelOmega ν (I * x)) * (1 + ρ1)) *
          ((√(2 * π * x) * Real.exp (-x) : ℝ) : ℂ) = ((√(2 / π) * √(2 * π * x) : ℝ) : ℂ) * (1 + ρ1) *
          (c * ew * cexp (I * hankelOmega ν (I * x)) * (Real.exp (-x) : ℂ)) := by
        push_cast; ring
      rw [this, P1, show ((-1 - 1 : ℂ) * x + (-(ν * π / 2) - π / 4 - 1 * (ν * π / 2 + π / 4)) * I) =
        ((-(2 * x) : ℝ) : ℂ) + ((-(ν * π) - π / 2 : ℝ) : ℂ) * I by push_cast; ring]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_cexp_phase,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      have h1 : ‖1 + ρ1‖ ≤ 1 + |C1| / x := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
      calc √(2 / π) * √(2 * π * x) * ‖1 + ρ1‖ * (Real.exp (-(Real.log x / 2)) * Real.exp (-(2 * x)))
          = (√(2 / π) * (√(2 * π * x) * Real.exp (-(Real.log x / 2)))) * ‖1 + ρ1‖ *
              Real.exp (-(2 * x)) := by ring
        _ ≤ 2 * (1 + |C1| / x) * Real.exp (-(2 * x)) := by rw [hK]; gcongr
        _ = _ := by ring
    rw [hJ, show c * ((hankelH1 ν (I * x) + hankelH2 ν (I * x)) / 2) *
        ((√(2 * π * x) * Real.exp (-x) : ℝ) : ℂ) - 1 =
        (c * hankelH1 ν (I * x) * ((√(2 * π * x) * Real.exp (-x) : ℝ) : ℂ)) / 2 +
          ((c * hankelH2 ν (I * x) * ((√(2 * π * x) * Real.exp (-x) : ℝ) : ℂ)) / 2 - 1) by ring, E2]
    calc _ ≤ ‖c * hankelH1 ν (I * x) * ((√(2 * π * x) * Real.exp (-x) : ℝ) : ℂ)‖ / 2 +
          ‖ρ2‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_div, Complex.norm_ofNat, show 2 * (1 + ρ2) / 2 - 1 = ρ2 by ring]
      _ ≤ _ := by linarith
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
    norm_nonneg _) ((eventually_ge_atTop X).mono hbound) ?_)
  have h1 : Tendsto (fun x : ℝ => |C2| / x) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := |C2|)).div_atTop tendsto_id
  have h2 : Tendsto (fun x : ℝ => Real.exp (-(2 * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop two_pos))
  have h3 : Tendsto (fun x : ℝ => 1 + |C1| / x) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add ((tendsto_const_nhds (x := |C1|)).div_atTop tendsto_id)
  simpa using h1.add (h2.mul h3)

/-! ### The two choices of `(a, c)` -/

theorem debyeK_J {ν : ℝ} (hν : 0 ≤ ν) :
    (1 : ℂ) * ((ν : ℂ) / 2) ^ (ν : ℂ) = (((ν / 2) ^ ν : ℝ) : ℂ) := by
  rw [one_mul, show (ν : ℂ) / 2 = ((ν / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (by positivity)]

theorem debyeK_I {ν : ℝ} (hν : 0 < ν) :
    cexp (-(ν * π / 2 * I)) * (I * ν / 2) ^ (ν : ℂ) = (((ν / 2) ^ ν : ℝ) : ℂ) := by
  rw [show I * (ν : ℂ) / 2 = ((ν / 2 : ℝ) : ℂ) * I by push_cast; ring,
    ofReal_mul_cpow_of_pos (by positivity) I_ne_zero, ← Complex.ofReal_cpow (by positivity),
    Complex.cpow_def_of_ne_zero I_ne_zero, Complex.log_I]
  rw [mul_left_comm, ← Complex.exp_add]
  rw [show -(↑ν * ↑π / 2 * I) + π / 2 * I * ↑ν = 0 by ring, Complex.exp_zero, mul_one]

/-- `L∞ = (2πν)^{−1/2}`. -/
noncomputable def debyeLinf (ν : ℝ) : ℝ := 1 / √(2 * π * ν)

theorem debyeLinf_div_L0 {ν : ℝ} (hν : 0 < ν) : debyeLinf ν / debyeL0 ν = gammaStarR ν := by
  rw [← Gamma_add_one_mul_eq_gammaStarR hν, debyeLinf, debyeL0,
    Real.div_rpow (Real.exp_pos 1).le hν.le, Real.exp_one_rpow, Real.exp_neg]
  have h1 := Real.Gamma_pos_of_pos (show 0 < ν + 1 by linarith)
  have h2 : 0 < ν ^ ν := Real.rpow_pos_of_pos hν ν
  have h3 : 0 < √(2 * π * ν) := Real.sqrt_pos.2 (by positivity)
  have h4 := Real.exp_pos ν
  field_simp

/-- **`Φ_I(s) → (2πν)^{−1/2}`** as `s → +∞`. -/
theorem tendsto_debyePhi_I_atTop {ν : ℝ} (hν : 0 < ν) :
    Tendsto (debyePhi 1 ν (I * ν) (cexp (-(ν * π / 2 * I)))) atTop (𝓝 (debyeLinf ν)) := by
  set F := fun x : ℝ => cexp (-(ν * π / 2 * I)) * besselJ ν (I * x) *
    ((√(2 * π * x) * Real.exp (-x) : ℝ) : ℂ)
  have hF := tendsto_besselJ_imag ν
  have hx : Tendsto (fun s : ℝ => ν * Real.exp s) atTop atTop :=
    Real.tendsto_exp_atTop.const_mul_atTop hν
  have hFs := (Complex.continuous_re.tendsto _).comp (hF.comp hx)
  simp only [Function.comp_def, one_re] at hFs
  -- the elementary factor `√(q e^{−s}) e^{ν(eˢ − q) + ν(ln(1+q) − s)}`
  set g := fun s : ℝ => Real.exp (-s)
  have hg : Tendsto g atTop (𝓝 0) := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hq1 : ∀ s, debyeQ 1 s * Real.exp (-s) = √(g s ^ 2 + 1) := fun s => by
    have he : Real.exp (-s) = √(Real.exp (-s) ^ 2) := (Real.sqrt_sq (Real.exp_pos _).le).symm
    have h1 : Real.exp (2 * s) * Real.exp (-s) ^ 2 = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero
    simp only [debyeQ, g]
    rw [he, ← Real.sqrt_mul (by positivity), Real.sq_sqrt (by positivity)]
    congr 1
    linear_combination h1
  have hA : Tendsto (fun s => √(g s ^ 2 + 1)) atTop (𝓝 1) := by
    simpa using ((hg.pow 2).add_const 1).sqrt
  have hB : Tendsto (fun s => Real.exp s - debyeQ 1 s) atTop (𝓝 0) := by
    have hpos : ∀ s, 0 < Real.exp s + debyeQ 1 s := fun s =>
      add_pos (Real.exp_pos s) (debyeQ_one_pos s)
    have e : ∀ s, Real.exp s - debyeQ 1 s = -(Real.exp s + debyeQ 1 s)⁻¹ := fun s => by
      have h := debyeQ_sq (debyeQ_one_pos s |> fun _ => (debyeQ_one_pos s).le |> fun _ =>
        (show (0 : ℝ) ≤ 1 + 1 * Real.exp (2 * s) by positivity))
      have he : Real.exp (2 * s) = Real.exp s ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
      field_simp [(hpos s).ne']
      nlinarith [h, he]
    simp_rw [e]
    have := (tendsto_atTop_mono (fun s => le_add_of_nonneg_right (debyeQ_nonneg 1 s))
      Real.tendsto_exp_atTop).inv_tendsto_atTop.neg
    simpa using this
  have hC : Tendsto (fun s => Real.log (1 + debyeQ 1 s) - s) atTop (𝓝 0) := by
    have e : ∀ s, Real.log (1 + debyeQ 1 s) - s = Real.log (g s + √(g s ^ 2 + 1)) := fun s => by
      rw [← hq1, show Real.log (1 + debyeQ 1 s) - s = Real.log (1 + debyeQ 1 s) -
        Real.log (Real.exp s) by rw [Real.log_exp]]
      rw [← Real.log_div (by linarith [debyeQ_one_pos s]) (Real.exp_pos s).ne']
      congr 1
      simp only [g]
      rw [Real.exp_neg]
      field_simp
    simp_rw [e]
    have h0 : Tendsto (fun s => g s + √(g s ^ 2 + 1)) atTop (𝓝 1) := by
      simpa using hg.add hA
    simpa using h0.log one_ne_zero
  have hBC : Tendsto (fun s => ν * (Real.exp s - debyeQ 1 s) + ν * (Real.log (1 + debyeQ 1 s) - s))
      atTop (𝓝 0) := by simpa using (hB.const_mul ν).add (hC.const_mul ν)
  have hmain := hFs.mul (((hA.sqrt).mul ((Real.continuous_exp.tendsto 0).comp hBC)).div_const
    (√(2 * π * ν)))
  simp only [mul_zero, add_zero, Real.exp_zero, Real.sqrt_one, mul_one] at hmain
  rw [debyeLinf, show (1 : ℝ) * (1 / √(2 * π * ν)) = 1 / √(2 * π * ν) by ring] at *
  refine hmain.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  have hxs : 0 < ν * Real.exp s := mul_pos hν (Real.exp_pos s)
  simp only [Function.comp_apply, debyePhi, debyeBesselW, debyeXi]
  rw [show I * (ν : ℂ) * ((Real.exp s : ℝ) : ℂ) = I * ((ν * Real.exp s : ℝ) : ℂ) by push_cast; ring]
  set Jc := cexp (-(ν * π / 2 * I)) * besselJ ν (I * ((ν * Real.exp s : ℝ) : ℂ))
  rw [show (Jc * ((√(2 * π * (ν * Real.exp s)) * Real.exp (-(ν * Real.exp s)) : ℝ) : ℂ)).re =
    Jc.re * (√(2 * π * (ν * Real.exp s)) * Real.exp (-(ν * Real.exp s))) by
      rw [Complex.re_mul_ofReal]]
  have hq := debyeQ_one_pos s
  have hsq2 : √(2 * π * (ν * Real.exp s)) = √(2 * π * ν) * √(Real.exp s) := by
    rw [← Real.sqrt_mul (by positivity)]; ring_nf
  have hsqq : √(debyeQ 1 s * Real.exp (-s)) * √(Real.exp s) = √(debyeQ 1 s) := by
    rw [← Real.sqrt_mul (by positivity), mul_assoc, ← Real.exp_add]; simp
  rw [← hq1 s] at *
  rw [hsq2]
  have h2 : 0 < √(2 * π * ν) := Real.sqrt_pos.2 (by positivity)
  have h3 : 0 < √(Real.exp s) := Real.sqrt_pos.2 (Real.exp_pos s)
  rw [← hsqq, show Real.exp (-(ν * (debyeQ 1 s + s - Real.log (1 + debyeQ 1 s)))) =
    Real.exp (-(ν * Real.exp s)) * Real.exp (ν * (Real.exp s - debyeQ 1 s) +
      ν * (Real.log (1 + debyeQ 1 s) - s)) by rw [← Real.exp_add]; ring_nf]
  field_simp

end Azurite.DLMF
