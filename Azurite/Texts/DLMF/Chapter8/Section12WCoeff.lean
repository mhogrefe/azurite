/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12WBranch

@[expose] public section

/-!
# DLMF §8.12: the coefficients `c_k` as functions of `w = ln λ`

The monomial representation of `q_k` (`qRep`, `Section12Bounds.lean`) is evaluated at
`λ = e^w`, `η = etaW w` (`evalMonW`, `evalEW`). This defines `q_k` and `c_k` on
`Ω = {|ℑw| < 2π} ∪ {ℜw < 0}` (`etaQW`, `etaCW`; at `w = 0` the value of the removable
singularity), holomorphic there (`differentiableOn_etaCW`) and equal to `c_k(e^w)` near `w = 0`
(`etaCW_eq_nhds`).

`teleW` is the telescoping identity of `Section12Main.lean` in the variable `w`, on all of `Ω`
(by the identity theorem):

`∑_{k<K} c_k′ a^{−k} − a(e^w − 1) ∑_{k<K} c_k a^{−k}
  = (e^w − 1) c_K a^{1−K} + a η′ − a ∑_{k≤K} ε_k a^{−k}`.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace Azurite.DLMF

/-! ### Basic facts on `Ω` -/

theorem cexp_sub_one_ne_zero_of_mem {w : ℂ} (hw : w ∈ etaOm) (h0 : w ≠ 0) : cexp w - 1 ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h)
  have hre : w.re = 0 := by rw [hn]; simp
  have him : w.im = n * (2 * π) := by rw [hn]; simp
  rcases hw with hw | hw
  · rw [him, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hw
    have hn1 : |(n : ℝ)| < 1 := by
      by_contra hge
      push Not at hge
      nlinarith [Real.pi_pos]
    have hn0 : n = 0 := by
      have : |n| < 1 := by exact_mod_cast hn1
      exact Int.abs_lt_one_iff.mp this
    rw [hn0] at hn
    exact h0 (by simpa using hn)
  · linarith

/-- `η η′ = e^w − 1` on `Ω`. -/
theorem etaW_mul_deriv {w : ℂ} (hw : w ∈ etaOm) : etaW w * deriv etaW w = cexp w - 1 := by
  have hd := (differentiableAt_etaW hw).hasDerivAt
  have hsq : (etaW ^ 2) =ᶠ[𝓝 w] fun z => 2 * phiW z := by
    filter_upwards [isOpen_etaOm.mem_nhds hw] with z hz
    simpa using etaW_sq hz
  have h1 : deriv (etaW ^ 2) w = 2 * etaW w * deriv etaW w := by
    simpa using (hd.pow 2).deriv
  have h2 := ((hasDerivAt_phiW w).const_mul 2).deriv
  rw [hsq.deriv_eq, h2] at h1
  linear_combination (-1 / 2 : ℂ) * h1

/-! ### Monomials in the variable `w` -/

/-- The value of a monomial `λ^a η^b μ^{−c}` at `λ = e^w`. -/
noncomputable def evalMonW (m : EMon) (w : ℂ) : ℂ :=
  cexp w ^ m.1 * etaW w ^ m.2.1 * (cexp w - 1) ^ (-(m.2.2 : ℤ))

/-- The value of a linear combination of monomials at `λ = e^w`. -/
noncomputable def evalEW (p : List (ℂ × EMon)) (w : ℂ) : ℂ :=
  (p.map fun x => x.1 * evalMonW x.2 w).sum

theorem evalEW_nil (w : ℂ) : evalEW [] w = 0 := rfl

theorem evalEW_cons (x : ℂ × EMon) (p : List (ℂ × EMon)) (w : ℂ) :
    evalEW (x :: p) w = x.1 * evalMonW x.2 w + evalEW p w := by
  simp [evalEW]

theorem evalEW_eq_evalE (p : List (ℂ × EMon)) {w : ℂ} (h : etaW w = etaFun (cexp w)) :
    evalEW p w = evalE p (cexp w) := by
  simp only [evalEW, evalE, evalMonW, evalMon, h]

theorem differentiableAt_evalMonW (m : EMon) {w : ℂ} (hw : w ∈ etaOm) (h0 : w ≠ 0) :
    DifferentiableAt ℂ (evalMonW m) w := by
  unfold evalMonW
  have h1 : DifferentiableAt ℂ (fun w => cexp w ^ m.1) w := by fun_prop
  have h2 : DifferentiableAt ℂ (fun w => etaW w ^ m.2.1) w :=
    (differentiableAt_etaW hw).zpow (Or.inl (etaW_ne_zero h0))
  have h3 : DifferentiableAt ℂ (fun w => (cexp w - 1) ^ (-(m.2.2 : ℤ))) w :=
    DifferentiableAt.zpow (by fun_prop) (Or.inl (cexp_sub_one_ne_zero_of_mem hw h0))
  exact (h1.mul h2).mul h3

theorem differentiableAt_evalEW (p : List (ℂ × EMon)) {w : ℂ} (hw : w ∈ etaOm) (h0 : w ≠ 0) :
    DifferentiableAt ℂ (evalEW p) w := by
  induction p with
  | nil => exact (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq (by rfl)
  | cons x p ih =>
    have : evalEW (x :: p) = fun w => x.1 * evalMonW x.2 w + evalEW p w := by
      funext w; exact evalEW_cons x p w
    rw [this]
    exact ((differentiableAt_evalMonW x.2 hw h0).const_mul _).add ih

/-! ### `q_k` and `c_k` on `Ω` -/

/-- `q_k` as a function of `w = ln λ`. -/
noncomputable def etaQW (k : ℕ) (w : ℂ) : ℂ := if w = 0 then etaQ k 1 else evalEW (qRep k) w

/-- **DLMF 8.12.9–8.12.10 on the Riemann surface**: `c_k` as a function of `w = ln λ`. -/
noncomputable def etaCW (k : ℕ) (w : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1), etaEps (k - j) * etaQW j w

theorem etaQW_of_ne (k : ℕ) {w : ℂ} (h0 : w ≠ 0) : etaQW k w = evalEW (qRep k) w := by
  simp [etaQW, h0]

/-- The neighbourhood of `0` on which the `w`-functions are the `λ`-functions at `e^w`. -/
theorem nhds_zero_good : ∀ᶠ w in 𝓝 (0 : ℂ),
    cexp w ∈ etaDom' ∧ |w.im| < π ∧ etaW w = etaFun (cexp w) := by
  have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), cexp w ∈ etaDom' :=
    (Complex.continuous_exp.tendsto 0).eventually
      (by rw [Complex.exp_zero]; exact isOpen_etaDom'.mem_nhds one_mem_etaDom')
  filter_upwards [h1, exp_mem_etaDom_nhds, etaW_eq_etaFun_exp_nhds] with w h1 h2 h3
  exact ⟨h1, h2.2, h3⟩

theorem exp_ne_one_of_im_lt {w : ℂ} (h0 : w ≠ 0) (him : |w.im| < π) : cexp w ≠ 1 := fun h =>
  cexp_sub_one_ne_zero_of_mem (Or.inl (by linarith [Real.pi_pos])) h0 (sub_eq_zero.mpr h)

theorem etaQW_eq_nhds (k : ℕ) : ∀ᶠ w in 𝓝 (0 : ℂ), etaQW k w = etaQ k (cexp w) := by
  filter_upwards [nhds_zero_good] with w ⟨h1, h2, h3⟩
  by_cases h0 : w = 0
  · simp [h0, etaQW]
  · rw [etaQW_of_ne k h0, evalEW_eq_evalE _ h3,
      etaQ_eq_evalE k ⟨h1, exp_ne_one_of_im_lt h0 h2⟩]

theorem etaCW_eq_nhds (k : ℕ) : ∀ᶠ w in 𝓝 (0 : ℂ), etaCW k w = etaC k (cexp w) := by
  have h : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ j ∈ Finset.range (k + 1), etaQW j w = etaQ j (cexp w) :=
    (Finset.eventually_all _).mpr fun j _ => etaQW_eq_nhds j
  filter_upwards [h] with w hw
  unfold etaCW etaC
  exact Finset.sum_congr rfl fun j hj => by rw [hw j hj]

theorem differentiableAt_etaQW (k : ℕ) {w : ℂ} (hw : w ∈ etaOm) :
    DifferentiableAt ℂ (etaQW k) w := by
  by_cases h0 : w = 0
  · subst h0
    have h1 : DifferentiableAt ℂ (fun w => etaQ k (cexp w)) 0 := by
      have : DifferentiableAt ℂ (etaQ k) (cexp 0) := by
        rw [Complex.exp_zero]
        exact (differentiableOn_etaQ k).differentiableAt (isOpen_etaDom'.mem_nhds one_mem_etaDom')
      exact this.comp (0 : ℂ) Complex.differentiableAt_exp
    exact h1.congr_of_eventuallyEq (etaQW_eq_nhds k)
  · refine (differentiableAt_evalEW (qRep k) hw h0).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds h0] with z hz
    exact etaQW_of_ne k hz

theorem differentiableAt_etaCW (k : ℕ) {w : ℂ} (hw : w ∈ etaOm) :
    DifferentiableAt ℂ (etaCW k) w := by
  unfold etaCW
  exact DifferentiableAt.fun_sum fun j _ => (differentiableAt_etaQW j hw).const_mul _

theorem differentiableOn_etaCW (k : ℕ) : DifferentiableOn ℂ (etaCW k) etaOm := fun _ hw =>
  (differentiableAt_etaCW k hw).differentiableWithinAt

/-- Off `w = 0`, `c_k` is a combination of the monomials of `qRep`. -/
theorem etaCW_of_ne (k : ℕ) {w : ℂ} (h0 : w ≠ 0) :
    etaCW k w = ∑ j ∈ Finset.range (k + 1), etaEps (k - j) * evalEW (qRep j) w := by
  unfold etaCW
  exact Finset.sum_congr rfl fun j _ => by rw [etaQW_of_ne j h0]

/-- **DLMF 8.12.9** in the variable `w`: `c₀ = 1/(e^w − 1) − 1/η`. -/
theorem etaCW_zero_eq {w : ℂ} (h0 : w ≠ 0) :
    etaCW 0 w = 1 / (cexp w - 1) - 1 / etaW w := by
  rw [etaCW_of_ne 0 h0]
  simp [qRep, evalEW, evalMonW, zpow_neg, etaEps_zero]
  ring

/-! ### The telescoping identity on `Ω` -/

/-- **The telescoping identity in the variable `w`**, on all of `Ω`. -/
theorem teleW {a : ℂ} (ha : a ≠ 0) (K : ℕ) {w : ℂ} (hw : w ∈ etaOm) :
    (∑ k ∈ Finset.range K, deriv (etaCW k) w * a⁻¹ ^ k) -
        a * (cexp w - 1) * ∑ k ∈ Finset.range K, etaCW k w * a⁻¹ ^ k =
      (cexp w - 1) * etaCW K w * a * a⁻¹ ^ K + a * deriv etaW w -
        a * ∑ k ∈ Finset.range (K + 1), etaEps k * a⁻¹ ^ k := by
  set f : ℂ → ℂ := fun w => (∑ k ∈ Finset.range K, deriv (etaCW k) w * a⁻¹ ^ k) -
    a * (cexp w - 1) * ∑ k ∈ Finset.range K, etaCW k w * a⁻¹ ^ k with hf
  set g : ℂ → ℂ := fun w => (cexp w - 1) * etaCW K w * a * a⁻¹ ^ K + a * deriv etaW w -
    a * ∑ k ∈ Finset.range (K + 1), etaEps k * a⁻¹ ^ k with hg
  have hdC : ∀ k, DifferentiableOn ℂ (deriv (etaCW k)) etaOm := fun k =>
    (differentiableOn_etaCW k).deriv isOpen_etaOm
  have hfd : DifferentiableOn ℂ f etaOm := by
    refine DifferentiableOn.sub (DifferentiableOn.fun_sum fun k _ => (hdC k).mul_const _) ?_
    refine DifferentiableOn.mul (by fun_prop) (DifferentiableOn.fun_sum fun k _ =>
      (differentiableOn_etaCW k).mul_const _)
  have hgd : DifferentiableOn ℂ g etaOm := by
    refine DifferentiableOn.sub (DifferentiableOn.add ?_ ?_) (differentiableOn_const _)
    · exact (((by fun_prop : DifferentiableOn ℂ (fun w : ℂ => cexp w - 1) etaOm).mul
        (differentiableOn_etaCW K)).mul_const a).mul_const _
    · exact (differentiableOn_etaW.deriv isOpen_etaOm).const_mul a
  refine (hfd.analyticOnNhd isOpen_etaOm).eqOn_of_preconnected_of_frequently_eq
    (hgd.analyticOnNhd isOpen_etaOm) isConnected_etaOm.isPreconnected zero_mem_etaOm ?_ hw
  refine Eventually.frequently ?_
  have hgood := nhds_zero_good.eventually_nhds
  have hCn : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ k ∈ Finset.range (K + 1),
      ∀ᶠ z in 𝓝 w, etaCW k z = etaC k (cexp z) :=
    (Finset.eventually_all _).mpr fun k _ => (etaCW_eq_nhds k).eventually_nhds
  filter_upwards [hgood.filter_mono nhdsWithin_le_nhds, hCn.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with w hgw hCw hw0
  have hw0' : w ≠ 0 := hw0
  obtain ⟨hl, him, hη⟩ := hgw.self_of_nhds
  set l := cexp w with hl_def
  have hl1 : l ≠ 1 := exp_ne_one_of_im_lt hw0' him
  have hΩ : w ∈ etaOm := Or.inl (by linarith [Real.pi_pos])
  -- derivatives
  have hE : deriv etaW w = deriv etaFun l * l := by
    have hev : etaW =ᶠ[𝓝 w] fun z => etaFun (cexp z) := by
      filter_upwards [hgw] with z hz using hz.2.2
    rw [hev.deriv_eq]
    exact ((hasDerivAt_etaFun hl.1).comp w (Complex.hasDerivAt_exp w)).deriv
  have hCd : ∀ k ∈ Finset.range (K + 1), deriv (etaCW k) w = deriv (etaC k) l * l := by
    intro k hk
    have hev : etaCW k =ᶠ[𝓝 w] fun z => etaC k (cexp z) := hCw k hk
    rw [hev.deriv_eq]
    exact (((differentiableOn_etaC k).differentiableAt
      (isOpen_etaDom'.mem_nhds hl)).hasDerivAt.comp w (Complex.hasDerivAt_exp w)).deriv
  have hCv : ∀ k ∈ Finset.range (K + 1), etaCW k w = etaC k l := fun k hk => by
    have h : ∀ᶠ z in 𝓝 w, etaCW k z = etaC k (cexp z) := hCw k hk
    exact h.self_of_nhds
  have hmul := etaW_mul_deriv hΩ
  rw [hη, hE] at hmul
  have hd0 : deriv etaFun l ≠ 0 := hl.2
  have hl0 : l ≠ 0 := Complex.exp_ne_zero w
  have hs : l - 1 ≠ 0 := sub_ne_zero.mpr hl1
  have hH : etaH0 l * (deriv etaFun l * l) = 1 := by
    have h1 := etaFun_eq l
    have hmul' : etaFun l * (deriv etaFun l * l) = l - 1 := hmul
    have : (l - 1) * (etaH0 l * (deriv etaFun l * l)) = l - 1 := by
      linear_combination hmul' - (deriv etaFun l * l) * h1
    exact mul_left_cancel₀ hs (by rw [this, mul_one])
  have htel := teleL_eq_teleR ha K hl
  rw [teleL, teleR, Finset.sum_sub_distrib] at htel
  have e1 : ∑ k ∈ Finset.range K, deriv (etaCW k) w * a⁻¹ ^ k =
      (deriv etaFun l * l) * ∑ k ∈ Finset.range K, etaD (etaC k) l * a⁻¹ ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hCd k (Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)), etaD]
    have hX : deriv etaFun l * (deriv (etaC k) l / deriv etaFun l) = deriv (etaC k) l :=
      mul_div_cancel₀ _ hd0
    linear_combination (-(l * a⁻¹ ^ k)) * hX
  have e2 : ∑ k ∈ Finset.range K, etaCW k w * a⁻¹ ^ k =
      ∑ k ∈ Finset.range K, etaC k l * a⁻¹ ^ k :=
    Finset.sum_congr rfl fun k hk => by
      rw [hCv k (Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))]
  have e3 : ∑ k ∈ Finset.range K, etaFun l * etaC k l * a * a⁻¹ ^ k =
      etaFun l * a * ∑ k ∈ Finset.range K, etaC k l * a⁻¹ ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [e3] at htel
  simp only [hf, hg]
  rw [e1, e2, hCv K (Finset.self_mem_range_succ K), hE]
  generalize ∑ k ∈ Finset.range K, etaD (etaC k) l * a⁻¹ ^ k = S1 at *
  generalize ∑ k ∈ Finset.range K, etaC k l * a⁻¹ ^ k = S2 at *
  generalize ∑ k ∈ Finset.range (K + 1), etaEps k * a⁻¹ ^ k = S3 at *
  generalize deriv etaFun l * l = D at *
  linear_combination D * htel + (a * S2 + etaC K l * a * a⁻¹ ^ K) * hmul - a * S3 * hH

end Azurite.DLMF
