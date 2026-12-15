/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12Expansion

@[expose] public section

/-!
# DLMF §8.12: `λ` as a function of `η`

The local inverse `λ(η)` of `η(λ)` near `η = 0` (`lamFun`, holomorphic on the open set `lamDom ∋ 0`),
with `μ = λ − 1` satisfying `μ dμ/dη = (1 + μ)η` (`mu_mul_deriv_mu`).
-/

open Complex Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

theorem contDiffAt_etaFun {l : ℂ} (hl : l ∈ etaDom) (n : WithTop ℕ∞) : ContDiffAt ℂ n etaFun l :=
  (differentiableOn_etaFun.contDiffOn isOpen_etaDom).contDiffAt (isOpen_etaDom.mem_nhds hl)

theorem hasStrictDerivAt_etaFun_one : HasStrictDerivAt etaFun 1 1 := by
  have hd := hasDerivAt_etaFun one_mem_etaDom
  rw [deriv_etaFun_one] at hd
  exact (contDiffAt_etaFun one_mem_etaDom 1).hasStrictDerivAt hd one_ne_zero

/-- `η` as a local homeomorphism near `λ = 1`. -/
noncomputable def etaHom : OpenPartialHomeomorph ℂ ℂ :=
  (hasStrictDerivAt_etaFun_one.hasStrictFDerivAt_equiv one_ne_zero).toOpenPartialHomeomorph etaFun

theorem etaHom_coe : (etaHom : ℂ → ℂ) = etaFun :=
  HasStrictFDerivAt.toOpenPartialHomeomorph_coe _

theorem one_mem_etaHom_source : (1 : ℂ) ∈ etaHom.source :=
  HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _

theorem zero_mem_etaHom_target : (0 : ℂ) ∈ etaHom.target := by
  have h := HasStrictFDerivAt.image_mem_toOpenPartialHomeomorph_target
    (hasStrictDerivAt_etaFun_one.hasStrictFDerivAt_equiv one_ne_zero)
  rwa [etaFun_one] at h

/-- **`λ(η)`**, the inverse of `η(λ)` near `η = 0`. -/
noncomputable def lamFun : ℂ → ℂ := etaHom.symm

/-- The open set where `λ(η)` is holomorphic and lands in `etaDom'`. -/
noncomputable def lamDom : Set ℂ := etaHom.target ∩ lamFun ⁻¹' etaDom'

theorem isOpen_lamDom : IsOpen lamDom :=
  etaHom.continuousOn_symm.isOpen_inter_preimage etaHom.open_target isOpen_etaDom'

theorem lamFun_zero : lamFun 0 = 1 := by
  have h := etaHom.left_inv one_mem_etaHom_source
  rw [etaHom_coe, etaFun_one] at h
  exact h

theorem zero_mem_lamDom : (0 : ℂ) ∈ lamDom :=
  ⟨zero_mem_etaHom_target, by rw [mem_preimage, lamFun_zero]; exact one_mem_etaDom'⟩

theorem lamDom_mem_nhds_zero : lamDom ∈ 𝓝 (0 : ℂ) := isOpen_lamDom.mem_nhds zero_mem_lamDom

theorem etaFun_lamFun {y : ℂ} (hy : y ∈ lamDom) : etaFun (lamFun y) = y := by
  have h := etaHom.right_inv hy.1
  rwa [etaHom_coe] at h

theorem lamFun_mem {y : ℂ} (hy : y ∈ lamDom) : lamFun y ∈ etaDom' := hy.2

theorem hasDerivAt_lamFun {y : ℂ} (hy : y ∈ lamDom) :
    HasDerivAt lamFun (deriv etaFun (lamFun y))⁻¹ y := by
  have hd : HasDerivAt etaHom (deriv etaFun (lamFun y)) (etaHom.symm y) := by
    rw [etaHom_coe]; exact hasDerivAt_etaFun (lamFun_mem hy).1
  exact etaHom.hasDerivAt_symm hy.1 (lamFun_mem hy).2 hd

theorem differentiableOn_lamFun : DifferentiableOn ℂ lamFun lamDom := fun _ hy =>
  (hasDerivAt_lamFun hy).differentiableAt.differentiableWithinAt

theorem lamFun_ne_one {y : ℂ} (hy : y ∈ lamDom) (h0 : y ≠ 0) : lamFun y ≠ 1 := by
  intro h
  have := etaFun_lamFun hy
  rw [h, etaFun_one] at this
  exact h0 this.symm

/-- **The ODE**: `μ dμ/dη = (1 + μ) η` for `μ = λ(η) − 1`. -/
theorem mu_mul_deriv_mu {y : ℂ} (hy : y ∈ lamDom) :
    (lamFun y - 1) * deriv lamFun y = lamFun y * y := by
  rw [(hasDerivAt_lamFun hy).deriv]
  by_cases h0 : y = 0
  · subst h0; rw [lamFun_zero]; ring
  · have h1 := lamFun_ne_one hy h0
    have hl := lamFun_mem hy
    rw [deriv_etaFun_of_ne hl.1 h1, etaFun_lamFun hy]
    have hs : lamFun y - 1 ≠ 0 := sub_ne_zero.mpr h1
    have hl0 : lamFun y ≠ 0 := slitPlane_ne_zero hl.1.1
    field_simp

/-! ### The Taylor coefficients of `λ(η)` -/

theorem contDiffAt_lamFun {y : ℂ} (hy : y ∈ lamDom) (n : WithTop ℕ∞) :
    ContDiffAt ℂ n lamFun y :=
  (differentiableOn_lamFun.contDiffOn isOpen_lamDom).contDiffAt (isOpen_lamDom.mem_nhds hy)

theorem contDiffAt_deriv_lamFun {y : ℂ} (hy : y ∈ lamDom) (n : WithTop ℕ∞) :
    ContDiffAt ℂ n (deriv lamFun) y :=
  ((differentiableOn_lamFun.deriv isOpen_lamDom).contDiffOn isOpen_lamDom).contDiffAt
    (isOpen_lamDom.mem_nhds hy)

/-- The Taylor coefficients `β_n` of `λ(η)` at `0` (`β₀ = 1`, `β_n = α_n` for `n ≥ 1`). -/
noncomputable def lamCoeff (n : ℕ) : ℂ := iteratedDeriv n lamFun 0 / n !

/-- The Leibniz form of the ODE: `∑_{i ≤ m} C(m+1, i+1) λ^{(i+1)} λ^{(m−i+1)} = (m+1) λ^{(m)}`
at `η = 0`. -/
theorem lamFun_leibniz (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), ((m + 1).choose (i + 1) : ℂ) * iteratedDeriv (i + 1) lamFun 0 *
      iteratedDeriv (m - i + 1) lamFun 0 = (m + 1) * iteratedDeriv m lamFun 0 := by
  have hev : (lamFun * deriv lamFun) =ᶠ[𝓝 0] ((lamFun * fun y => y) + deriv lamFun) := by
    filter_upwards [lamDom_mem_nhds_zero] with y hy
    have := mu_mul_deriv_mu hy
    simp only [Pi.mul_apply, Pi.add_apply]
    linear_combination this
  have h := hev.iteratedDeriv_eq (m + 1)
  have hl : ContDiffAt ℂ ((m + 1 : ℕ) : WithTop ℕ∞) lamFun 0 :=
    contDiffAt_lamFun zero_mem_lamDom _
  have hd : ContDiffAt ℂ ((m + 1 : ℕ) : WithTop ℕ∞) (deriv lamFun) 0 :=
    contDiffAt_deriv_lamFun zero_mem_lamDom _
  have hid : ContDiffAt ℂ ((m + 1 : ℕ) : WithTop ℕ∞) (fun y : ℂ => y) 0 := contDiffAt_id
  rw [iteratedDeriv_mul hl hd, iteratedDeriv_add (f := lamFun * fun y => y) (g := deriv lamFun) (hl.mul hid) hd, iteratedDeriv_mul hl hid,
    ← iteratedDeriv_succ', Finset.sum_range_succ'] at h
  simp only [iteratedDeriv_fun_id_zero] at h
  have hR : ∑ x ∈ Finset.range (m + 1 + 1), ((m + 1).choose x : ℂ) * iteratedDeriv x lamFun 0 *
      (if m + 1 - x = 1 then (1 : ℂ) else 0) = (m + 1) * iteratedDeriv m lamFun 0 := by
    rw [Finset.sum_eq_single m]
    · rw [ite_eq_left (by omega), Nat.choose_succ_self_right]; push_cast; ring
    · intro i _ hi; rw [ite_eq_right (by omega), mul_zero]
    · intro hm; simp at hm
  have h2 : ∀ i ∈ Finset.range (m + 1), ((m + 1).choose (i + 1) : ℂ) *
      iteratedDeriv (i + 1) lamFun 0 * iteratedDeriv (m + 1 - (i + 1)) (deriv lamFun) 0 =
      ((m + 1).choose (i + 1) : ℂ) * iteratedDeriv (i + 1) lamFun 0 *
        iteratedDeriv (m - i + 1) lamFun 0 := by
    intro i hi
    rw [← iteratedDeriv_succ', show m + 1 - (i + 1) + 1 = m - i + 1 by omega]
  rw [hR, Finset.sum_congr rfl h2, Nat.choose_zero_right, iteratedDeriv_zero, lamFun_zero,
    Nat.sub_zero, ← iteratedDeriv_succ'] at h
  push_cast at h
  linear_combination h

theorem iteratedDeriv_lamFun_eq (n : ℕ) : iteratedDeriv n lamFun 0 = n ! * lamCoeff n := by
  have : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [lamCoeff, ← mul_div_assoc, mul_div_cancel_left₀ _ this]

theorem choose_factorial_identity (m i : ℕ) (hi : i ≤ m) :
    (m + 1).choose (i + 1) * (i + 1)! * (m - i + 1)! = (m + 1)! * (m - i + 1) := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := m + 1) (k := i + 1) (by omega)
  rw [show m + 1 - (i + 1) = m - i by omega] at h
  rw [Nat.factorial_succ (m - i), ← h]
  ring

/-- **The coefficient recursion**: `∑_{i ≤ m} β_{i+1} (m − i + 1) β_{m−i+1} = β_m`. -/
theorem lamCoeff_rec (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), lamCoeff (i + 1) * ((m - i + 1 : ℕ) : ℂ) * lamCoeff (m - i + 1) =
      lamCoeff m := by
  have h := lamFun_leibniz m
  simp only [iteratedDeriv_lamFun_eq] at h
  have hf : ((m + 1)! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  apply mul_left_cancel₀ hf
  rw [Finset.mul_sum]
  have hterm : ∀ i ∈ Finset.range (m + 1),
      ((m + 1)! : ℂ) * (lamCoeff (i + 1) * ((m - i + 1 : ℕ) : ℂ) * lamCoeff (m - i + 1)) =
      ((m + 1).choose (i + 1) : ℂ) * ((i + 1)! * lamCoeff (i + 1)) *
        ((m - i + 1)! * lamCoeff (m - i + 1)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have := choose_factorial_identity m i (by omega)
    have hc : ((m + 1).choose (i + 1) : ℂ) * (i + 1)! * (m - i + 1)! =
        ((m + 1)! : ℂ) * ((m - i + 1 : ℕ) : ℂ) := by exact_mod_cast this
    linear_combination (lamCoeff (i + 1) * lamCoeff (m - i + 1)) * hc.symm
  rw [Finset.sum_congr rfl hterm, h, Nat.factorial_succ]
  push_cast
  ring

/-! ### The exact coefficients `α_n` -/

/-- The next coefficient from `[β₀, …, β_m]`: `β_{m+1} = (β_m − ∑_{j<m−1} β_{j+2}(m−j)β_{m−j})/(m+2)`
(`β₀ = β₁ = 1`). -/
def alphaNext (l : List ℚ) : ℚ :=
  match l.length with
  | 0 => 1
  | 1 => 1
  | m + 1 => (l.getD m 0 - ((List.range (m - 1)).map fun j =>
      l.getD (j + 2) 0 * ((m - j : ℕ) : ℚ) * l.getD (m - j) 0).sum) / (m + 2)

/-- `[β₀, …, β_k]`. -/
def betaList : ℕ → List ℚ
  | 0 => [1]
  | k + 1 => betaList k ++ [alphaNext (betaList k)]

/-- **`α_n`** (DLMF 8.12.13–8.12.14) for `n ≥ 1`; `betaQ 0 = 1` is the constant term of `λ`. -/
def betaQ (n : ℕ) : ℚ := (betaList n).getD n 0

theorem length_betaList (k : ℕ) : (betaList k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [betaList, ih]

theorem getD_betaList (k : ℕ) : ∀ i ≤ k, (betaList k).getD i 0 = betaQ i := by
  induction k with
  | zero => intro i hi; obtain rfl : i = 0 := by omega
            rfl
  | succ k ih =>
    intro i hi
    rcases Nat.lt_or_ge i (k + 1) with h | h
    · rw [betaList, List.getD_append _ _ _ _ (by rw [length_betaList]; exact h), ih i (by omega)]
    · obtain rfl : i = k + 1 := by omega
      rfl

theorem betaQ_succ (m : ℕ) : betaQ (m + 1) = alphaNext (betaList m) := by
  rw [betaQ, betaList, List.getD_append_right _ _ _ _ (by rw [length_betaList])]
  simp [length_betaList]

/-- **DLMF 8.12.13–8.12.14**: `α₁ = 1`, `α₂ = 1/3`, `α₃ = 1/36`, `α₄ = −1/270`, `α₅ = 1/4320`,
`α₆ = 1/17010`, `α₇ = −139/5443200`, `α₈ = 1/204120`. -/
theorem dlmf_8_12_14 :
    betaQ 1 = 1 ∧ betaQ 2 = 1 / 3 ∧ betaQ 3 = 1 / 36 ∧ betaQ 4 = -1 / 270 ∧
      betaQ 5 = 1 / 4320 ∧ betaQ 6 = 1 / 17010 ∧ betaQ 7 = -139 / 5443200 ∧
      betaQ 8 = 1 / 204120 := by
  decide +kernel

theorem betaQ_succ_succ (m : ℕ) :
    betaQ (m + 2) = (betaQ (m + 1) - ∑ j ∈ Finset.range m,
      betaQ (j + 2) * ((m + 1 - j : ℕ) : ℚ) * betaQ (m + 1 - j)) / (m + 3) := by
  rw [betaQ_succ, alphaNext, length_betaList]
  simp only [Nat.add_sub_cancel]
  rw [getD_betaList (m + 1) (m + 1) le_rfl, ← List.sum_toFinset _ (List.nodup_range),
    List.toFinset_range]
  · congr 1
    · congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [getD_betaList (m + 1) (j + 2) (by omega), getD_betaList (m + 1) (m + 1 - j) (by omega)]
    · push_cast; ring

theorem lamCoeff_zero : lamCoeff 0 = 1 := by simp [lamCoeff, lamFun_zero]

theorem lamCoeff_one : lamCoeff 1 = 1 := by
  rw [lamCoeff, iteratedDeriv_one, (hasDerivAt_lamFun zero_mem_lamDom).deriv, lamFun_zero,
    deriv_etaFun_one]
  simp

/-- **The Taylor coefficients of `λ(η)` are the `α_n`.** -/
theorem lamCoeff_eq_betaQ : ∀ n : ℕ, lamCoeff n = betaQ n
  | 0 => by rw [lamCoeff_zero]; simp [betaQ, betaList]
  | 1 => by rw [lamCoeff_one]; simp [betaQ, betaList, alphaNext]
  | m + 2 => by
    have h := lamCoeff_rec (m + 1)
    rw [Finset.sum_range_succ, Finset.sum_range_succ'] at h
    have ih : ∀ k ≤ m + 1, lamCoeff k = betaQ k := fun k hk => lamCoeff_eq_betaQ k
    rw [betaQ_succ_succ]
    have hmid : ∑ j ∈ Finset.range m, lamCoeff (j + 1 + 1) * ((m + 1 - (j + 1) + 1 : ℕ) : ℂ) *
        lamCoeff (m + 1 - (j + 1) + 1) = ∑ j ∈ Finset.range m,
        ((betaQ (j + 2) * ((m + 1 - j : ℕ) : ℚ) * betaQ (m + 1 - j) : ℚ) : ℂ) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [show m + 1 - (j + 1) + 1 = m + 1 - j by omega, ih (j + 1 + 1) (by omega),
        ih (m + 1 - j) (by omega)]
      push_cast; ring
    rw [hmid, lamCoeff_one, ih (m + 1) le_rfl,
      show m + 1 - (m + 1) + 1 = 1 by omega, show m + 1 - 0 + 1 = m + 2 by omega,
      lamCoeff_one] at h
    push_cast at h ⊢
    have h3 : ((m : ℂ) + 3) ≠ 0 := by exact_mod_cast (show (m : ℝ) + 3 ≠ 0 by positivity)
    field_simp
    linear_combination h
termination_by n => n

/-! ### DLMF 8.12.13 -/

theorem exists_ball_lamDom : ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : ℂ) r ⊆ lamDom :=
  Metric.isOpen_iff.mp isOpen_lamDom 0 zero_mem_lamDom

theorem hasSum_taylor_of_ball {f : ℂ → ℂ} {r : ℝ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    {y : ℂ} (hy : y ∈ Metric.ball (0 : ℂ) r) :
    HasSum (fun n : ℕ => iteratedDeriv n f 0 / n ! * y ^ n) (f y) := by
  have h := Complex.hasSum_taylorSeries_on_ball hf hy
  refine h.congr_fun fun n => ?_
  simp only [sub_zero, smul_eq_mul]
  ring

/-- **DLMF 8.12.13**: `λ − 1 = η + η²/3 + ∑_{n≥3} α_n η^n` near `η = 0`, the `α_n` of
8.12.14 (`betaQ`). DLMF gives the radius `|η| < 2√π`; proved here on some disc. -/
theorem dlmf_8_12_13 : ∃ r : ℝ, 0 < r ∧ ∀ y : ℂ, ‖y‖ < r →
    HasSum (fun n : ℕ => (betaQ (n + 1) : ℂ) * y ^ (n + 1)) (lamFun y - 1) := by
  obtain ⟨r, hr, hsub⟩ := exists_ball_lamDom
  refine ⟨r, hr, fun y hy => ?_⟩
  have hball : y ∈ Metric.ball (0 : ℂ) r := by rwa [mem_ball_zero_iff]
  have h := hasSum_taylor_of_ball (differentiableOn_lamFun.mono hsub) hball
  have h' : HasSum (fun n : ℕ => (betaQ n : ℂ) * y ^ n) (lamFun y) := by
    refine h.congr_fun fun n => ?_
    rw [← lamCoeff_eq_betaQ, lamCoeff]
  have := (hasSum_nat_add_iff' 1).mpr h'
  simpa [Finset.sum_range_one, show betaQ 0 = 1 from rfl] using this

end Azurite.DLMF
