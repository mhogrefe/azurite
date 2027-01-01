/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section15Half
public import Azurite.Texts.DLMF.Chapter10.Section16
public import Azurite.Texts.DLMF.Chapter10.Section27
public import Azurite.Texts.DLMF.Chapter10.Section31
public import Azurite.Texts.DLMF.Chapter10.Section32K
public import Azurite.Texts.DLMF.Chapter6.Section5

@[expose] public section

/-!
# DLMF §10.38: Derivatives of `I_ν`, `K_ν` with respect to order

* 10.38.1 by termwise differentiation (`hasDerivAt_besselI_nu`, §10.31); 10.38.2 by
  differentiating `sin(νπ)K_ν = ½π(I_{−ν} − I_ν)`, which holds for all `ν`.
* 10.38.3–10.38.5 from 10.15.3, 10.15.4 at `σz`, `σ = ±i`: `I_μ(z) = e^{−½σμπ}J_μ(σz)`,
  `K_μ(z) = ½σπ e^{½σμπ}(J_μ(σz) + σY_μ(σz))` for all `μ` (10.27.6, 10.27.8), with `σ = i` for `ph z ≤ ½π` and `σ = −i`
  otherwise (`ModRot`, `exists_modRot`).
* 10.38.6 from 10.15.6, 10.15.7 by analytic continuation: these say that an entire function (`ordGe`, `ordG7e`) vanishes on
  `y > 0`; so it vanishes at `y = ix`. 10.38.7 is 10.38.2 at `ν = ±½`.
-/

open Complex Set Filter Topology
open scoped Real Nat

namespace Azurite.DLMF

local notation "γ" => ((Real.eulerMascheroniConstant : ℝ) : ℂ)

/-! ### 10.38.1, 10.38.2 -/

/-- `∂I_ν(z)/∂ν`, `∂K_ν(z)/∂ν`. -/
noncomputable def besselID (ν z : ℂ) : ℂ := deriv (fun μ => besselI μ z) ν
noncomputable def besselKD (ν z : ℂ) : ℂ := deriv (fun μ => besselK μ z) ν

/-- `∂I_ν(z)/∂ν = I_ν(z) ln(½z) + (½z)^ν ∑ c_k′(ν)(−¼z²)^k`, `z ≠ 0`. -/
theorem hasDerivAt_besselI_nu_qser (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun μ => besselI μ z)
      (log (1 / 2 * z) * besselI ν z + (1 / 2 * z) ^ ν * qser (besselCD ν) (I * z)) ν :=
  (hasDerivAt_besselI_nu ν hz).congr_deriv (by
    rw [qser, show 1 / 4 * (I * z) ^ 2 = -(1 / 4 * z ^ 2) by rw [mul_pow, I_sq]; ring])

theorem hasDerivAt_besselI_order {z : ℂ} (hz : z ≠ 0) (ν : ℂ) :
    HasDerivAt (fun μ => besselI μ z) (besselID ν z) ν := (hasDerivAt_besselI_nu_qser ν hz).differentiableAt.hasDerivAt

theorem hasDerivAt_besselK_order {z : ℂ} (hz : z ≠ 0) (ν : ℂ) :
    HasDerivAt (fun μ => besselK μ z) (besselKD ν z) ν := (besselK_entire_nu hz ν).hasDerivAt

theorem hasDerivAt_besselI_neg_order {z : ℂ} (hz : z ≠ 0) (ν : ℂ) :
    HasDerivAt (fun μ => besselI (-μ) z) (-besselID (-ν) z) ν :=
  ((hasDerivAt_besselI_order hz (-ν)).comp ν (hasDerivAt_neg ν)).congr_deriv (by ring)

theorem besselID_eq_series {ν z : ℂ} (hz : z ≠ 0) (hν : ∀ m : ℕ, ν ≠ -((m : ℂ) + 1)) :
    besselID ν z = besselI ν z * log (1 / 2 * z) -
      (1 / 2 * z) ^ ν * ∑' k : ℕ, digamma (k + 1 + ν) / Gamma (k + 1 + ν) * (1 / 4 * z ^ 2) ^ k / k ! := by
  have e : qser (besselCD ν) (I * z) =
      -∑' k : ℕ, digamma (k + 1 + ν) / Gamma (k + 1 + ν) * (1 / 4 * z ^ 2) ^ k / k ! := by
    rw [qser, pseries, ← tsum_neg]
    refine tsum_congr fun k => ?_
    rw [besselCD_eq k (fun m h => hν (m + k) (by push_cast; linear_combination h)),
      show 1 / 4 * (I * z) ^ 2 = (-1) * (1 / 4 * z ^ 2) by rw [mul_pow, I_sq]; ring, mul_pow (-1 : ℂ),
      show ν + k + 1 = k + 1 + ν by ring]
    have h1 : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-(digamma (k + 1 + ν) / Gamma (k + 1 + ν) * (1 / 4 * z ^ 2) ^ k / k !)) * h1
  rw [besselID, (hasDerivAt_besselI_nu_qser ν hz).deriv, e]; ring

/-- **DLMF 10.38.1** (upper signs): `∂I_ν/∂ν = I_ν(z) ln(½z) − (½z)^ν ∑ ψ(k+1+ν)/Γ(k+1+ν) (¼z²)^k/k!`, `z ≠ 0`,
`ν ≠ −1, −2, …`. -/
theorem dlmf_10_38_1 {ν z : ℂ} (hz : z ≠ 0) (hν : ∀ m : ℕ, ν ≠ -((m : ℂ) + 1)) :
    deriv (fun ν => besselI ν z) ν = besselI ν z * log (1 / 2 * z) -
      (1 / 2 * z) ^ ν * ∑' k : ℕ, digamma (k + 1 + ν) / Gamma (k + 1 + ν) * (1 / 4 * z ^ 2) ^ k / k ! :=
  besselID_eq_series hz hν

/-- **DLMF 10.38.1** (lower signs): `∂I_{−ν}/∂ν = −I_{−ν}(z) ln(½z) + (½z)^{−ν} ∑ ψ(k+1−ν)/Γ(k+1−ν) (¼z²)^k/k!`, `z ≠ 0`,
`ν ≠ 1, 2, …`. -/
theorem dlmf_10_38_1_neg {ν z : ℂ} (hz : z ≠ 0) (hν : ∀ m : ℕ, ν ≠ (m : ℂ) + 1) :
    deriv (fun ν => besselI (-ν) z) ν = -(besselI (-ν) z * log (1 / 2 * z)) +
      (1 / 2 * z) ^ (-ν) * ∑' k : ℕ, digamma (k + 1 - ν) / Gamma (k + 1 - ν) * (1 / 4 * z ^ 2) ^ k / k ! := by
  rw [(hasDerivAt_besselI_neg_order hz ν).deriv, besselID_eq_series hz fun m h => hν m (neg_injective h)]
  simp only [← sub_eq_add_neg]
  ring

/-- `sin(νπ)∂K_ν/∂ν + π cos(νπ)K_ν = ½π(∂I_{−ν}/∂ν − ∂I_ν/∂ν)`, all `ν`. -/
theorem sin_mul_besselKD {z : ℂ} (hz : z ≠ 0) (ν : ℂ) :
    sin (ν * π) * besselKD ν z + π * cos (ν * π) * besselK ν z = π / 2 * (-besselID (-ν) z - besselID ν z) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hs : HasDerivAt (fun μ : ℂ => sin (μ * π)) (cos (ν * π) * π) ν :=
    (((hasDerivAt_id' ν).mul_const (π : ℂ)).csin).congr_deriv (by ring)
  have h1 := hs.mul (hasDerivAt_besselK_order hz ν)
  have h2 := ((hasDerivAt_besselI_neg_order hz ν).sub (hasDerivAt_besselI_order hz ν)).const_mul (π / 2 : ℂ)
  have e : (fun μ => sin (μ * π) * besselK μ z) = fun μ => π / 2 * (besselI (-μ) z - besselI μ z) := funext fun μ => by
    rw [dlmf_10_27_2 μ hz]; field_simp; ring
  have h3 : HasDerivAt (fun μ => sin (μ * π) * besselK μ z) _ ν := h1
  rw [e] at h3
  linear_combination h3.unique h2

/-- **DLMF 10.38.2**: `∂K_ν/∂ν = ½π csc(νπ)(∂I_{−ν}/∂ν − ∂I_ν/∂ν) − π cot(νπ)K_ν`, `ν ∉ ℤ` (`z ≠ 0`). -/
theorem dlmf_10_38_2 {ν z : ℂ} (hz : z ≠ 0) (hν : ∀ n : ℤ, ν ≠ n) :
    deriv (fun ν => besselK ν z) ν = 1 / 2 * π * (1 / sin (ν * π)) *
      (deriv (fun ν => besselI (-ν) z) ν - deriv (fun ν => besselI ν z) ν) - π * Complex.cot (ν * π) * besselK ν z := by
  have hs : sin (ν * π) ≠ 0 := (sin_mul_pi_ne_zero_iff ν).2 hν
  have h := sin_mul_besselKD hz ν
  rw [(hasDerivAt_besselI_neg_order hz ν).deriv, Complex.cot_eq_cos_div_sin]
  change besselKD ν z = _ * (_ - besselID ν z) - _
  have h' : besselKD ν z = (π / 2 * (-besselID (-ν) z - besselID ν z) - π * cos (ν * π) * besselK ν z) / sin (ν * π) := by
    rw [eq_div_iff hs]; linear_combination h
  rw [h']; ring

/-! ### Integer order -/

/-- `σ = ±i` with `I_μ(z) = e^{−½σμπ}J_μ(σz)`, `K_μ(z) = ½σπ e^{½σμπ}(J_μ(σz) + σY_μ(σz))` for all `μ`. -/
structure ModRot (σ z : ℂ) : Prop where
  sq : σ ^ 2 = -1
  exp : cexp (σ * π / 2) = σ
  hI : ∀ μ, besselI μ z = cexp (-(σ * μ * π / 2)) * besselJ μ (σ * z)
  hK : ∀ μ, besselK μ z = σ * π / 2 * cexp (σ * μ * π / 2) * (besselJ μ (σ * z) + σ * besselY μ (σ * z))

theorem exists_modRot {z : ℂ} (hz : z ≠ 0) : ∃ σ, ModRot σ z := by
  rcases le_or_gt (arg z) (π / 2) with h | h
  · refine ⟨I, I_sq, ?_, fun μ => ?_, fun μ => ?_⟩
    · rw [show I * π / 2 = π / 2 * I by ring, exp_pi_div_two_mul_I]
    · rw [(dlmf_10_27_6 μ hz).1 h, show I * μ * π / 2 = μ * π * I / 2 by ring]
    · rw [(dlmf_10_27_8 μ hz).1 h, show I * μ * π / 2 = μ * π * I / 2 by ring, hankelH1]; ring
  · have h' : -(π / 2) < arg z := by linarith [Real.pi_pos]
    refine ⟨-I, by rw [neg_sq, I_sq], ?_, fun μ => ?_, fun μ => ?_⟩
    · rw [show -I * π / 2 = -(π / 2 * I) by ring, Complex.exp_neg, exp_pi_div_two_mul_I, inv_I]
    · rw [(dlmf_10_27_6 μ hz).2 h', show -(-I * μ * π / 2) = μ * π * I / 2 by ring]
    · rw [(dlmf_10_27_8 μ hz).2 h', show -I * μ * π / 2 = -(μ * π * I / 2) by ring, hankelH2]; ring

theorem hasDerivAt_exp_order (c ν : ℂ) :
    HasDerivAt (fun μ : ℂ => cexp (c * μ * π / 2)) (cexp (c * ν * π / 2) * (c * π / 2)) ν :=
  ((((hasDerivAt_id' ν).const_mul c).mul_const (π : ℂ)).div_const 2).cexp.congr_deriv (by ring)

namespace ModRot

variable {σ z : ℂ} (h : ModRot σ z)
include h

theorem ne : σ ≠ 0 := fun e => by have := h.sq; rw [e] at this; norm_num at this

theorem exp_nat (n : ℕ) : cexp (σ * n * π / 2) = σ ^ n := by
  rw [show σ * n * π / 2 = n * (σ * π / 2) by ring, Complex.exp_natCast_mul, h.exp]

theorem exp_neg_nat (n : ℕ) : cexp (-(σ * n * π / 2)) = (-1) ^ n * σ ^ n := by
  rw [Complex.exp_neg, h.exp_nat, ← mul_pow, ← inv_pow]
  congr 1
  exact (eq_inv_of_mul_eq_one_left (by linear_combination -h.sq)).symm

theorem J_nat (k : ℕ) : besselJ k (σ * z) = σ ^ k * besselI k z := by
  rw [h.hI, ← mul_assoc, ← h.exp_nat, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- The finite sums at `σz`. -/
theorem sum_J (n : ℕ) : σ ^ n * (n ! / (2 * (1 / 2 * (σ * z)) ^ n) * ∑ k ∈ Finset.range n,
      (1 / 2 * (σ * z)) ^ k * besselJ k (σ * z) / (k ! * ((n : ℂ) - k))) =
    n ! / (2 * (1 / 2 * z) ^ n) * ∑ k ∈ Finset.range n,
      (-1) ^ k * ((1 / 2 * z) ^ k * besselI k z / (k ! * ((n : ℂ) - k))) := by
  have hs := pow_ne_zero n h.ne
  rw [show 1 / 2 * (σ * z) = σ * (1 / 2 * z) by ring, mul_pow σ (1 / 2 * z) n, ← mul_assoc]
  congr 1
  · rw [show 2 * (σ ^ n * (1 / 2 * z) ^ n) = σ ^ n * (2 * (1 / 2 * z) ^ n) by ring, ← mul_div_assoc,
      mul_div_mul_left _ _ hs]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [h.J_nat, mul_pow, ← h.sq, ← pow_mul, mul_comm 2 k, pow_mul]; ring

theorem sum_K (n : ℕ) : σ * π / 2 * σ ^ n * (n ! / (2 * (1 / 2 * (σ * z)) ^ n) * ∑ k ∈ Finset.range n,
      (1 / 2 * (σ * z)) ^ k * besselJ k (σ * z) / (k ! * ((n : ℂ) - k)) +
      σ * (n ! / (2 * (1 / 2 * (σ * z)) ^ n) * ∑ k ∈ Finset.range n,
      (1 / 2 * (σ * z)) ^ k * besselY k (σ * z) / (k ! * ((n : ℂ) - k)))) =
    n ! / (2 * (1 / 2 * z) ^ n) * ∑ k ∈ Finset.range n, (1 / 2 * z) ^ k * besselK k z / (k ! * ((n : ℂ) - k)) := by
  have hs := pow_ne_zero n h.ne
  have e : (n ! / (2 * (1 / 2 * (σ * z)) ^ n) : ℂ) * σ ^ n = n ! / (2 * (1 / 2 * z) ^ n) := by
    rw [show 1 / 2 * (σ * z) = σ * (1 / 2 * z) by ring, mul_pow,
      show 2 * (σ ^ n * (1 / 2 * z) ^ n) = 2 * (1 / 2 * z) ^ n * σ ^ n by ring, div_mul_eq_mul_div,
      mul_div_mul_right _ _ hs]
  rw [← e, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h.hK, h.exp_nat, mul_pow (1 / 2) (σ * z) k, mul_pow σ z k, mul_pow (1 / 2) z k]
  ring

end ModRot

/-- **DLMF 10.38.3**: `(−1)ⁿ ∂I_ν/∂ν|_{ν=n} = −K_n(z) + n!/(2(½z)ⁿ) ∑_{k<n} (−1)^k (½z)^k I_k(z)/(k!(n−k))`, `n = 0, 1, …`. -/
theorem dlmf_10_38_3 {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    (-1) ^ n * deriv (fun ν => besselI ν z) n = -besselK n z +
      n ! / (2 * (1 / 2 * z) ^ n) * ∑ k ∈ Finset.range n,
        (-1) ^ k * ((1 / 2 * z) ^ k * besselI k z / (k ! * ((n : ℂ) - k))) := by
  obtain ⟨σ, h⟩ := exists_modRot hz
  have hσz : σ * z ≠ 0 := mul_ne_zero h.ne hz
  have e : (fun ν => besselI ν z) = fun ν => cexp (-σ * ν * π / 2) * besselJ ν (σ * z) := funext fun ν => by
    rw [h.hI, show -(σ * ν * π / 2) = -σ * ν * π / 2 by ring]
  have hd := (hasDerivAt_exp_order (-σ) n).mul (hasDerivAt_besselJ_order hσz n)
  have hd' : HasDerivAt (fun ν => cexp (-σ * ν * π / 2) * besselJ ν (σ * z)) _ (n : ℂ) := hd
  have h3 : besselJD n (σ * z) = _ := dlmf_10_15_3 hσz n
  have hn : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  rw [e, hd'.deriv, h3, ← h.sum_J, h.hK, h.exp_nat, show -σ * n * π / 2 = -(σ * n * π / 2) by ring, h.exp_neg_nat]
  generalize (n ! / (2 * (1 / 2 * (σ * z)) ^ n) : ℂ) * _ = X
  linear_combination (σ ^ n * (-(σ * π / 2) * besselJ n (σ * z) + π / 2 * besselY n (σ * z) + X)) * hn +
    (π / 2 * σ ^ n * besselY n (σ * z)) * h.sq

/-- **DLMF 10.38.4**: `∂K_ν/∂ν|_{ν=n} = n!/(2(½z)ⁿ) ∑_{k<n} (½z)^k K_k(z)/(k!(n−k))`, `n = 0, 1, …`. -/
theorem dlmf_10_38_4 {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    deriv (fun ν => besselK ν z) n = n ! / (2 * (1 / 2 * z) ^ n) * ∑ k ∈ Finset.range n,
      (1 / 2 * z) ^ k * besselK k z / (k ! * ((n : ℂ) - k)) := by
  obtain ⟨σ, h⟩ := exists_modRot hz
  have hσz : σ * z ≠ 0 := mul_ne_zero h.ne hz
  have e : (fun ν => besselK ν z) = fun ν => σ * π / 2 * (cexp (σ * ν * π / 2) *
      (besselJ ν (σ * z) + σ * besselY ν (σ * z))) := funext fun ν => by rw [h.hK]; ring
  have hd := ((hasDerivAt_exp_order σ n).mul ((hasDerivAt_besselJ_order hσz n).add
    ((hasDerivAt_besselY_order hσz n).const_mul σ))).const_mul (σ * π / 2)
  have hd' : HasDerivAt (fun ν => σ * π / 2 * (cexp (σ * ν * π / 2) *
      (besselJ ν (σ * z) + σ * besselY ν (σ * z)))) _ (n : ℂ) := hd
  have h3 : besselJD n (σ * z) = _ := dlmf_10_15_3 hσz n
  have h4 : besselYD n (σ * z) = _ := dlmf_10_15_4 hσz n
  rw [e, hd'.deriv, h3, h4, ← h.sum_K, h.exp_nat]
  simp only [Pi.add_apply]
  generalize (n ! / (2 * (1 / 2 * (σ * z)) ^ n) : ℂ) = X
  linear_combination (σ * π / 2 * σ ^ n * (π / 2) * besselY n (σ * z)) * h.sq

/-- **DLMF 10.38.5**: `∂I_ν/∂ν|_{ν=0} = −K_0(z)`, `∂K_ν/∂ν|_{ν=0} = 0`. -/
theorem dlmf_10_38_5 {z : ℂ} (hz : z ≠ 0) :
    deriv (fun ν => besselI ν z) 0 = -besselK 0 z ∧ deriv (fun ν => besselK ν z) 0 = 0 :=
  ⟨by simpa using dlmf_10_38_3 hz 0, by simpa using dlmf_10_38_4 hz 0⟩

/-! ### 10.38.6, 10.38.7: half-integer order -/

/-- `ordG`, `ordG7` as entire functions. -/
noncomputable def ordGe (y : ℂ) : ℂ :=
  Complex.sin y * (-2 * (Real.log 2 : ℂ) - γ + Cin (2 * y)) +
    ((√π / 2 : ℝ) : ℂ) * y * qser (besselCD (1 / 2)) y + Si (2 * y) * Complex.cos y

noncomputable def ordG7e (y : ℂ) : ℂ :=
  Complex.cos y * (-2 * (Real.log 2 : ℂ) - γ + Cin (2 * y)) +
    ((√π : ℝ) : ℂ) * qser (besselCD (-1 / 2)) y - Si (2 * y) * Complex.sin y

theorem eq_zero_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h : ∀ x : ℝ, 0 < x → f x = 0) (z : ℂ) : f z = 0 :=
  AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (g := fun _ => 0) (U := univ)
    (hf.differentiableOn.analyticOnNhd isOpen_univ) analyticOnNhd_const isPreconnected_univ (mem_univ 1)
    (frequently_real_near_one h) (mem_univ z)

theorem differentiable_Si : Differentiable ℂ Si := by
  rw [funext Si_eq]; exact fun w => (hasDerivAt_SiF w).differentiableAt

theorem differentiable_qserCD (ν : ℂ) : Differentiable ℂ (qser (besselCD ν)) := fun z =>
  ((besselCD_entire ν).hasDerivAt_qser z).differentiableAt

theorem ordGe_eq_zero (z : ℂ) : ordGe z = 0 := by
  have hC := dlmf_6_2_12_entire
  have hS := differentiable_Si
  have hq := differentiable_qserCD (1 / 2)
  refine eq_zero_of_entire (by unfold ordGe; fun_prop) (fun x hx => ?_) z
  change ordG x = 0
  have e := sqrt_mul_inv_eq hx
  have h : besselJD (1 / 2) x = _ := dlmf_10_15_6 hx
  rw [← ordH_sub_ordT hx, ordH, ordT, h]
  linear_combination (Ci (2 * (x : ℂ)) * Complex.sin x - Si (2 * (x : ℂ)) * Complex.cos x) * e

theorem ordG7e_eq_zero (z : ℂ) : ordG7e z = 0 := by
  have hC := dlmf_6_2_12_entire
  have hS := differentiable_Si
  have hq := differentiable_qserCD (-1 / 2)
  refine eq_zero_of_entire (by unfold ordG7e; fun_prop) (fun x hx => ?_) z
  change ordG7 x = 0
  have e := sqrt_mul_inv_eq hx
  have h : besselJD (-1 / 2) x = _ := dlmf_10_15_7 hx
  rw [← ordH_sub_ordT7 hx, ordH, ordT7, h]
  linear_combination (Ci (2 * (x : ℂ)) * Complex.cos x + Si (2 * (x : ℂ)) * Complex.sin x) * e

/-- `Cin(2ix)`, `Si(2ix)` in terms of `E₁(2x)`, `Ei(2x)`. -/
theorem Cin_Si_two_I {x : ℝ} (hx : 0 < x) :
    Cin (2 * (I * x)) = (expIntE₁ (2 * x) - Ei (2 * x)) / 2 + Real.log (2 * x) + γ ∧
    Si (2 * (I * x)) = I * (expIntE₁ (2 * x) + Ei (2 * x)) / 2 := by
  have h2 : 0 < 2 * x := by linarith
  have hE := dlmf_6_2_4 (Complex.ofReal_mem_slitPlane.2 h2)
  have hi := Ei_eq_ein h2
  rw [← ofReal_log h2.le] at hE
  push_cast at hE hi
  have e1 : I * (2 * (I * x)) = -(2 * (x : ℂ)) := by linear_combination (2 * (x : ℂ)) * I_sq
  have e2 : -I * (2 * (I * x)) = 2 * (x : ℂ) := by linear_combination (-(2 * (x : ℂ))) * I_sq
  rw [Cin_eq, Si_eq, CinF, SiF, e1, e2, hE, hi]
  constructor
  · ring
  · have := I_ne_zero
    field_simp
    linear_combination (-(ein (2 * (x : ℂ)) - ein (-(2 * (x : ℂ))))) * I_sq

theorem sin_cos_I_mul (x : ℂ) : Complex.sin (I * x) = Complex.sinh x * I ∧ Complex.cos (I * x) = Complex.cosh x := by
  rw [mul_comm]; exact ⟨Complex.sin_mul_I x, Complex.cos_mul_I x⟩

theorem sqrt_two_div_eq {x : ℝ} (hx : 0 < x) : √(2 / (π * x)) = 2 * (1 / √(2 * π * x)) := by
  have hπ := Real.pi_pos
  rw [show 2 / (π * x) = (2 * (1 / √(2 * π * x))) ^ 2 by
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]; field_simp, Real.sqrt_sq (by positivity)]

theorem log_half_add {x : ℝ} (hx : 0 < x) :
    log (1 / 2 * (x : ℂ)) = Real.log (2 * x) - 2 * (Real.log 2 : ℂ) := by
  have h := log_half_sub_log_two hx
  rw [show (1 / 2 : ℂ) * x = ((x / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_log (by positivity)]
  have : Real.log (x / 2) = Real.log (2 * x) - 2 * Real.log 2 := by linarith
  rw [this]; push_cast; ring

/-- **DLMF 10.38.6** (upper sign): `∂I_ν(x)/∂ν|_{ν=½} = −(2πx)^{−½}(E₁(2x)eˣ + Ei(2x)e^{−x})`, `x > 0`. -/
theorem dlmf_10_38_6 {x : ℝ} (hx : 0 < x) :
    deriv (fun ν => besselI ν (x : ℂ)) (1 / 2) =
      -(((1 / √(2 * π * x) : ℝ) : ℂ) * (expIntE₁ (2 * x) * cexp x + Ei (2 * x) * cexp (-x))) := by
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hIx : I * (x : ℂ) ≠ 0 := mul_ne_zero I_ne_zero hxc
  have hπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hG := ordGe_eq_zero (I * x)
  obtain ⟨c1, c2⟩ := Cin_Si_two_I hx
  obtain ⟨t1, t2⟩ := sin_cos_I_mul (x : ℂ)
  rw [ordGe, c1, c2, t1, t2] at hG
  push_cast at hG
  have hp : (1 / 2 * (x : ℂ)) ^ (1 / 2 : ℂ) = ((√(x / 2) : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) * x = ((x / 2 : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
  have hs : ((√(x / 2) : ℝ) : ℂ) * (2 / (((√π : ℝ) : ℂ) * x)) = 2 * ((1 / √(2 * π * x) : ℝ) : ℂ) := by
    have h := sqrt_half_mul_eq hx
    rw [sqrt_two_div_eq hx] at h
    exact_mod_cast h
  rw [(hasDerivAt_besselI_nu_qser _ hxc).deriv, besselI_eq_mul_besselE, besselE_half_eq hIx, hp, t1, log_half_add hx]
  have hQ : ((√π : ℝ) : ℂ) * x * qser (besselCD (1 / 2)) (I * x) = 2 * (Complex.sinh x *
      (2 * (Real.log 2 : ℂ) - ((expIntE₁ (2 * x) - Ei (2 * x)) / 2 + Real.log (2 * x))) -
      (expIntE₁ (2 * x) + Ei (2 * x)) / 2 * Complex.cosh x) := by
    refine mul_left_cancel₀ I_ne_zero ?_
    linear_combination 2 * hG
  have hQ' : qser (besselCD (1 / 2)) (I * x) = 2 / (((√π : ℝ) : ℂ) * x) * (Complex.sinh x *
      (2 * (Real.log 2 : ℂ) - ((expIntE₁ (2 * x) - Ei (2 * x)) / 2 + Real.log (2 * x))) -
      (expIntE₁ (2 * x) + Ei (2 * x)) / 2 * Complex.cosh x) := by
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hπ hxc)]; linear_combination hQ
  have hE : 2 / ((√π : ℝ) : ℂ) * (Complex.sinh x * I) / (I * x) = 2 / (((√π : ℝ) : ℂ) * x) * Complex.sinh x := by
    have := I_ne_zero; field_simp
  have hc : Complex.cosh x + Complex.sinh x = cexp x := Complex.cosh_add_sinh _
  have hd : Complex.cosh x - Complex.sinh x = cexp (-x) := Complex.cosh_sub_sinh _
  rw [hQ', hE, ← hc, ← hd]
  linear_combination (-((expIntE₁ (2 * x) - Ei (2 * x)) / 2 * Complex.sinh x +
    (expIntE₁ (2 * x) + Ei (2 * x)) / 2 * Complex.cosh x)) * hs

/-- **DLMF 10.38.6** (lower sign): `∂I_ν(x)/∂ν|_{ν=−½} = −(2πx)^{−½}(E₁(2x)eˣ − Ei(2x)e^{−x})`, `x > 0`. -/
theorem dlmf_10_38_6_neg {x : ℝ} (hx : 0 < x) :
    deriv (fun ν => besselI ν (x : ℂ)) (-1 / 2) =
      -(((1 / √(2 * π * x) : ℝ) : ℂ) * (expIntE₁ (2 * x) * cexp x - Ei (2 * x) * cexp (-x))) := by
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hG := ordG7e_eq_zero (I * x)
  obtain ⟨c1, c2⟩ := Cin_Si_two_I hx
  obtain ⟨t1, t2⟩ := sin_cos_I_mul (x : ℂ)
  rw [ordG7e, c1, c2, t1, t2] at hG
  have hp : (1 / 2 * (x : ℂ)) ^ (-1 / 2 : ℂ) = (((√(x / 2))⁻¹ : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) * x = ((x / 2 : ℝ) : ℂ) by push_cast; ring,
      show (-1 / 2 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow (by positivity),
      Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  have hs : (((√(x / 2))⁻¹ : ℝ) : ℂ) * (1 / ((√π : ℝ) : ℂ)) = 2 * ((1 / √(2 * π * x) : ℝ) : ℂ) := by
    have h : (√(x / 2))⁻¹ * (1 / √π) = 2 * (1 / √(2 * π * x)) := by
      rw [← sqrt_two_div_eq hx, ← sqrt_half_mul_eq hx]
      have h1 : 0 < √(x / 2) := Real.sqrt_pos.2 (by positivity)
      have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ x / 2 by positivity)
      have h3 := Real.sqrt_pos.2 Real.pi_pos
      field_simp
      linarith
    exact_mod_cast h
  rw [(hasDerivAt_besselI_nu_qser _ hxc).deriv, besselI_eq_mul_besselE, besselE_neg_half_eq, hp, t2, log_half_add hx]
  have hQ' : qser (besselCD (-1 / 2)) (I * x) = 1 / ((√π : ℝ) : ℂ) * (Complex.cosh x *
      (2 * (Real.log 2 : ℂ) - ((expIntE₁ (2 * x) - Ei (2 * x)) / 2 + Real.log (2 * x))) -
      (expIntE₁ (2 * x) + Ei (2 * x)) / 2 * Complex.sinh x) := by
    rw [div_mul_eq_mul_div, one_mul, eq_div_iff hπ]
    linear_combination hG + ((expIntE₁ (2 * x) + Ei (2 * x)) / 2 * Complex.sinh x) * I_sq
  have hc : Complex.cosh x + Complex.sinh x = cexp x := Complex.cosh_add_sinh _
  have hd : Complex.cosh x - Complex.sinh x = cexp (-x) := Complex.cosh_sub_sinh _
  rw [hQ', ← hc, ← hd]
  linear_combination (-((expIntE₁ (2 * x) - Ei (2 * x)) / 2 * Complex.cosh x +
    (expIntE₁ (2 * x) + Ei (2 * x)) / 2 * Complex.sinh x)) * hs

/-- **DLMF 10.38.7**: `∂K_ν(x)/∂ν|_{ν=±½} = ±(π/(2x))^{½} E₁(2x)eˣ`, `x > 0`. -/
theorem dlmf_10_38_7 {x : ℝ} (hx : 0 < x) :
    deriv (fun ν => besselK ν (x : ℂ)) (1 / 2) = ((√(π / (2 * x)) : ℝ) : ℂ) * expIntE₁ (2 * x) * cexp x ∧
    deriv (fun ν => besselK ν (x : ℂ)) (-1 / 2) = -(((√(π / (2 * x)) : ℝ) : ℂ) * expIntE₁ (2 * x) * cexp x) := by
  have hπ := Real.pi_pos
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have h1 : besselID (1 / 2) x = _ := dlmf_10_38_6 hx
  have h2 : besselID (-1 / 2) x = _ := dlmf_10_38_6_neg hx
  have hs : (π : ℂ) * ((1 / √(2 * π * x) : ℝ) : ℂ) = ((√(π / (2 * x)) : ℝ) : ℂ) := by
    have h : π * (1 / √(2 * π * x)) = √(π / (2 * x)) := by
      rw [show π / (2 * x) = (π * (1 / √(2 * π * x))) ^ 2 by
        rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]; field_simp, Real.sqrt_sq (by positivity)]
    exact_mod_cast h
  have e1 : (1 / 2 : ℂ) * π = π / 2 := by ring
  have e2 : (-1 / 2 : ℂ) * π = -(π / 2) := by ring
  constructor
  · have h := sin_mul_besselKD hxc (1 / 2)
    rw [e1, Complex.sin_pi_div_two, Complex.cos_pi_div_two, show -(1 / 2 : ℂ) = -1 / 2 by ring, h1, h2] at h
    change besselKD (1 / 2) x = _
    linear_combination h + expIntE₁ (2 * x) * cexp x * hs
  · have h := sin_mul_besselKD hxc (-1 / 2)
    rw [e2, Complex.sin_neg, Complex.cos_neg, Complex.sin_pi_div_two, Complex.cos_pi_div_two,
      show -(-1 / 2 : ℂ) = 1 / 2 by ring, h1, h2] at h
    change besselKD (-1 / 2) x = _
    linear_combination -h - expIntE₁ (2 * x) * cexp x * hs

end Azurite.DLMF
