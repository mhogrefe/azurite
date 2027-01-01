/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section6Ray
public import Azurite.Texts.DLMF.Chapter8.Section6
public import Azurite.Texts.DLMF.Chapter7.Section7

@[expose] public section

/-!
# DLMF 8.12.18–8.12.20: the coefficients of Paris's expansion

Paris's uniform expansion (R. B. Paris, *A uniform asymptotic expansion for the incomplete gamma
function*, J. Comput. Appl. Math. 148 (2002); corrected in arXiv:1611.00548) comes from

`Γ(a, z) = z^a e^{−z} ∫₀^∞ e^{−(z−a)τ − zτ²/2} e^{−z h(τ)} dτ`,  `h(τ) = e^τ − 1 − τ − τ²/2`,

by expanding `e^{−zh(τ)}` in powers of `τ`. This file has the algebra.

* `parisH`, `parisE`, `hPowCoeff j k` (the coefficient of `tᵏ` in `h(t)ʲ`),
  `hasSum_parisH_pow`, and the Taylor remainder bound `parisH_pow_sub_le`:
  `|h(t)ʲ − ∑_{k<N} [tᵏ]hʲ tᵏ| ≤ |t|^N e^{j(1+|t|)}`.
* `assocStirling3 k j = k!/j! · [tᵏ] h(t)ʲ`: the 3-associated Stirling numbers of the second kind
  `S₃(k, j)`, by their generating function `exp(u(t³/3! + t⁴/4! + ⋯)) = ∑ S₃(k, j) uʲ tᵏ/k!`.
* `parisP k`, `parisQ k`: the polynomials with `d_k = p_k d₀ − q_k`, by the recurrence
  `d_{k+1} = (d_{k−1} − χ d_k)/(k + 1)`; parities `parisP_neg`, `parisQ_neg`.
* **8.12.19**: `parisChi a z = (z − a)/z^{1/2}`, `parisD χ = (π/2)^{1/2} e^{χ²/2} erfc(χ/2^{1/2})`.
* `parisA k`, `parisB k`: `∑_{j≤k} (−1)ʲ S₃(k + 2j, j) p_{k+2j}`, and the same with `q`.
* **8.12.20**: `dlmf_8_12_20` (`A₀ = 1`, `A₁ = χ/2 + χ³/6`, `B₁ = 1/3 + χ²/6`); also `B₀ = 0`,
  `A₂`, `B₂` from Paris's table.
-/

open Complex Finset Filter Topology
open scoped Real Nat

namespace Azurite.DLMF

/-! ### `h(t) = e^t − 1 − t − t²/2` and the powers of its series -/

/-- `h(t) = e^t − 1 − t − t²/2`. -/
noncomputable def parisH (t : ℝ) : ℝ := Real.exp t - 1 - t - t ^ 2 / 2

/-- The Taylor coefficients of `h`: `1/k!` for `k ≥ 3`. -/
def parisE (k : ℕ) : ℚ := if k < 3 then 0 else 1 / (k ! : ℚ)

/-- The coefficient of `tᵏ` in `h(t)ʲ`. -/
def hPowCoeff : ℕ → ℕ → ℚ
  | 0, k => if k = 0 then 1 else 0
  | j + 1, k => ∑ i ∈ range (k + 1), hPowCoeff j i * parisE (k - i)

/-- **The 3-associated Stirling numbers of the second kind** `S₃(k, j)`, by their generating
function: `h(t)ʲ/j! = ∑ₖ S₃(k, j) tᵏ/k!`. -/
def assocStirling3 (k j : ℕ) : ℚ := (k ! : ℚ) * hPowCoeff j k / (j ! : ℚ)

theorem parisE_nonneg (k : ℕ) : 0 ≤ parisE k := by
  unfold parisE; split_ifs <;> positivity

theorem hPowCoeff_nonneg : ∀ j k : ℕ, 0 ≤ hPowCoeff j k
  | 0, k => by unfold hPowCoeff; split_ifs <;> norm_num
  | j + 1, k => by
    unfold hPowCoeff
    exact sum_nonneg fun i _ => mul_nonneg (hPowCoeff_nonneg j i) (parisE_nonneg _)

/-- `[tᵏ] h(t)ʲ = 0` for `k < 3j`. -/
theorem hPowCoeff_eq_zero : ∀ {j k : ℕ}, k < 3 * j → hPowCoeff j k = 0
  | 0, k, h => by omega
  | j + 1, k, h => by
    unfold hPowCoeff
    refine sum_eq_zero fun i hi => ?_
    have hi' := mem_range.mp hi
    by_cases h3 : k - i < 3
    · simp [parisE, h3]
    · rw [hPowCoeff_eq_zero (j := j) (k := i) (by omega), zero_mul]

theorem hasSum_parisH (t : ℝ) : HasSum (fun k : ℕ => (parisE k : ℝ) * t ^ k) (parisH t) := by
  have h1 : HasSum (fun k : ℕ => t ^ k / (k ! : ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp t
  refine (hasSum_nat_add_iff' 3).mp ?_
  have h0 : ∑ i ∈ range 3, (parisE i : ℝ) * t ^ i = 0 :=
    sum_eq_zero fun i hi => by simp [parisE, mem_range.mp hi]
  rw [h0, sub_zero]
  have h2 := (hasSum_nat_add_iff' 3).mpr h1
  have e : Real.exp t - ∑ i ∈ range 3, t ^ i / (i ! : ℝ) = parisH t := by
    simp [sum_range_succ, parisH, Nat.factorial]; ring
  rw [e] at h2
  refine h2.congr_fun fun k => ?_
  have : ¬ k + 3 < 3 := by omega
  simp only [parisE, this, ↓reduceIte]
  push_cast
  ring

theorem parisH_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ parisH t :=
  (hasSum_parisH t).nonneg fun k => mul_nonneg (by exact_mod_cast parisE_nonneg k) (pow_nonneg ht k)

theorem parisH_le_exp {t : ℝ} (ht : 0 ≤ t) : parisH t ≤ Real.exp t := by
  unfold parisH; nlinarith [sq_nonneg t]

/-- **`h(t)ʲ = ∑ₖ [tᵏ]hʲ tᵏ`**, absolutely convergent. -/
theorem hasSum_parisH_pow : ∀ (j : ℕ) (t : ℝ),
    HasSum (fun k : ℕ => (hPowCoeff j k : ℝ) * t ^ k) (parisH t ^ j)
  | 0, t => by
    rw [pow_zero]
    have := hasSum_single (f := fun k : ℕ => (hPowCoeff 0 k : ℝ) * t ^ k) 0
      (fun k hk => by simp [hPowCoeff, hk])
    simpa [hPowCoeff] using this
  | j + 1, t => by
    have nsum : ∀ (c : ℕ → ℚ), (∀ k, 0 ≤ c k) → ∀ {S : ℝ},
        HasSum (fun k : ℕ => (c k : ℝ) * |t| ^ k) S →
        Summable fun k : ℕ => ‖(c k : ℝ) * t ^ k‖ := by
      intro c hc S hS
      refine hS.summable.congr fun k => ?_
      rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (show (0 : ℝ) ≤ (c k : ℝ) by exact_mod_cast hc k)]
    have hf := nsum (hPowCoeff j) (hPowCoeff_nonneg j) (hasSum_parisH_pow j |t|)
    have hg := nsum parisE parisE_nonneg (hasSum_parisH |t|)
    have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf hg
    rw [(hasSum_parisH_pow j t).tsum_eq, (hasSum_parisH t).tsum_eq, ← pow_succ] at hprod
    have hsum := (summable_norm_sum_mul_range_of_summable_norm hf hg).of_norm
    have hterm : ∀ n : ℕ, ∑ k ∈ range (n + 1), (hPowCoeff j k : ℝ) * t ^ k *
        ((parisE (n - k) : ℝ) * t ^ (n - k)) = (hPowCoeff (j + 1) n : ℝ) * t ^ n := by
      intro n
      rw [hPowCoeff]
      push_cast
      rw [sum_mul]
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.mp hk
      have : t ^ n = t ^ k * t ^ (n - k) := by rw [← pow_add]; congr 1; omega
      rw [this]; ring
    rw [hprod]
    exact (hsum.hasSum).congr_fun fun n => (hterm n).symm

/-- **The Taylor remainder of `h(t)ʲ`**: `|h(t)ʲ − ∑_{k<N} [tᵏ]hʲ tᵏ| ≤ |t|^N e^{j(1+|t|)}`. -/
theorem parisH_pow_sub_le (j N : ℕ) (t : ℝ) :
    |parisH t ^ j - ∑ k ∈ range N, (hPowCoeff j k : ℝ) * t ^ k| ≤
      |t| ^ N * Real.exp (j * (1 + |t|)) := by
  have hc : ∀ k, (0 : ℝ) ≤ (hPowCoeff j k : ℝ) := fun k => by exact_mod_cast hPowCoeff_nonneg j k
  have hS := hasSum_parisH_pow j t
  have habs := hasSum_parisH_pow j |t|
  have hbig := hasSum_parisH_pow j (1 + |t|)
  have htail := (hasSum_nat_add_iff' N).mpr hS
  have h1 : 0 ≤ 1 + |t| := by positivity
  -- the shifted series at `|t|` and at `1 + |t|`
  have hsh1 : Summable fun k : ℕ => (hPowCoeff j (k + N) : ℝ) * |t| ^ (k + N) :=
    ((hasSum_nat_add_iff' N).mpr habs).summable
  have hsh2 : Summable fun k : ℕ => (hPowCoeff j (k + N) : ℝ) * (1 + |t|) ^ (k + N) :=
    ((hasSum_nat_add_iff' N).mpr hbig).summable
  have hle : ∀ k : ℕ, (hPowCoeff j (k + N) : ℝ) * |t| ^ (k + N) ≤
      |t| ^ N * ((hPowCoeff j (k + N) : ℝ) * (1 + |t|) ^ (k + N)) := by
    intro k
    have e1 : |t| ^ k ≤ (1 + |t|) ^ (k + N) :=
      (pow_le_pow_left₀ (abs_nonneg t) (by linarith) k).trans
        (pow_le_pow_right₀ (by linarith [abs_nonneg t]) (by omega))
    calc (hPowCoeff j (k + N) : ℝ) * |t| ^ (k + N)
        = |t| ^ N * ((hPowCoeff j (k + N) : ℝ) * |t| ^ k) := by rw [pow_add]; ring
      _ ≤ _ := by gcongr; exact hc _
  have hnorm : Summable fun k : ℕ => ‖(hPowCoeff j (k + N) : ℝ) * t ^ (k + N)‖ :=
    hsh1.congr fun k => by
      rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hc _)]
  rw [← htail.tsum_eq, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hnorm).trans ?_
  have e2 : ∀ k : ℕ, ‖(hPowCoeff j (k + N) : ℝ) * t ^ (k + N)‖ =
      (hPowCoeff j (k + N) : ℝ) * |t| ^ (k + N) := fun k => by
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hc _)]
  simp_rw [e2]
  refine (hsh1.tsum_le_tsum hle (hsh2.mul_left _)).trans ?_
  rw [tsum_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- the shifted sum is at most the whole sum `h(1 + |t|)ʲ ≤ e^{j(1+|t|)}`
  have hfull : ∑' k : ℕ, (hPowCoeff j (k + N) : ℝ) * (1 + |t|) ^ (k + N) ≤ parisH (1 + |t|) ^ j := by
    rw [← hbig.tsum_eq, ← hbig.summable.sum_add_tsum_nat_add N]
    exact le_add_of_nonneg_left (sum_nonneg fun k _ => mul_nonneg (hc k) (pow_nonneg h1 k))
  refine hfull.trans ?_
  rw [Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (parisH_nonneg h1) (parisH_le_exp h1) j

/-! ### The polynomials `p_k`, `q_k` -/

/-- `p_k`: `p₀ = 1`, `p₁ = −χ`, `p_{k+2} = (p_k − χ p_{k+1})/(k + 2)`. -/
noncomputable def parisP : ℕ → ℂ → ℂ
  | 0, _ => 1
  | 1, χ => -χ
  | k + 2, χ => (parisP k χ - χ * parisP (k + 1) χ) / ((k : ℂ) + 2)

/-- `q_k`: `q₀ = 0`, `q₁ = −1`, `q_{k+2} = (q_k − χ q_{k+1})/(k + 2)`. -/
noncomputable def parisQ : ℕ → ℂ → ℂ
  | 0, _ => 0
  | 1, _ => -1
  | k + 2, χ => (parisQ k χ - χ * parisQ (k + 1) χ) / ((k : ℂ) + 2)

/-- `p_k(−χ) = (−1)ᵏ p_k(χ)`. -/
theorem parisP_neg : ∀ (k : ℕ) (χ : ℂ), parisP k (-χ) = (-1) ^ k * parisP k χ
  | 0, χ => by simp [parisP]
  | 1, χ => by simp [parisP]
  | k + 2, χ => by
    rw [parisP, parisP, parisP_neg k, parisP_neg (k + 1)]
    ring

/-- `q_k(−χ) = (−1)^{k+1} q_k(χ)`. -/
theorem parisQ_neg : ∀ (k : ℕ) (χ : ℂ), parisQ k (-χ) = (-1) ^ (k + 1) * parisQ k χ
  | 0, χ => by simp [parisQ]
  | 1, χ => by simp [parisQ]
  | k + 2, χ => by
    rw [parisQ, parisQ, parisQ_neg k, parisQ_neg (k + 1)]
    ring

/-! ### 8.12.19 -/

/-- **DLMF 8.12.19**: `χ = (z − a)/z^{1/2}`. -/
noncomputable def parisChi (a z : ℂ) : ℂ := (z - a) / z ^ (1 / 2 : ℂ)

/-- **DLMF 8.12.19**: `d(χ) = (π/2)^{1/2} e^{χ²/2} erfc(χ/2^{1/2})`. -/
noncomputable def parisD (χ : ℂ) : ℂ :=
  ((Real.sqrt (π / 2) : ℝ) : ℂ) * cexp (χ ^ 2 / 2) * erfc (χ / ((Real.sqrt 2 : ℝ) : ℂ))

/-- **DLMF 8.12.19.** -/
theorem dlmf_8_12_19 (a z χ : ℂ) :
    parisChi a z = (z - a) / z ^ (1 / 2 : ℂ) ∧
      parisD χ = ((Real.sqrt (π / 2) : ℝ) : ℂ) * cexp (χ ^ 2 / 2) *
        erfc (χ / ((Real.sqrt 2 : ℝ) : ℂ)) ∧
      parisD (-χ) = ((Real.sqrt (π / 2) : ℝ) : ℂ) * cexp (χ ^ 2 / 2) *
        erfc (-χ / ((Real.sqrt 2 : ℝ) : ℂ)) :=
  ⟨rfl, rfl, by rw [parisD, neg_sq]⟩

/-! ### The coefficients `A_k`, `B_k` -/

/-- `A_k(χ) = ∑_{j≤k} (−1)ʲ S₃(k + 2j, j) p_{k+2j}(χ)`. -/
noncomputable def parisA (k : ℕ) (χ : ℂ) : ℂ :=
  ∑ j ∈ range (k + 1), (-1) ^ j * (assocStirling3 (k + 2 * j) j : ℂ) * parisP (k + 2 * j) χ

/-- `B_k(χ) = ∑_{j≤k} (−1)ʲ S₃(k + 2j, j) q_{k+2j}(χ)`. -/
noncomputable def parisB (k : ℕ) (χ : ℂ) : ℂ :=
  ∑ j ∈ range (k + 1), (-1) ^ j * (assocStirling3 (k + 2 * j) j : ℂ) * parisQ (k + 2 * j) χ

/-- Values of `S₃` (Paris's Table 1, and `S₃(k, 0) = δ_{k0}`). -/
theorem assocStirling3_values :
    assocStirling3 0 0 = 1 ∧ assocStirling3 1 0 = 0 ∧ assocStirling3 2 0 = 0 ∧
    assocStirling3 3 1 = 1 ∧ assocStirling3 4 1 = 1 ∧ assocStirling3 5 1 = 1 ∧
    assocStirling3 6 2 = 10 ∧ assocStirling3 7 2 = 35 ∧ assocStirling3 8 2 = 91 ∧
    assocStirling3 9 3 = 280 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem parisP_values (χ : ℂ) :
    parisP 2 χ = 1 / 2 + χ ^ 2 / 2 ∧ parisP 3 χ = -(χ / 2) - χ ^ 3 / 6 ∧
      parisP 4 χ = 1 / 8 + χ ^ 2 / 4 + χ ^ 4 / 24 ∧
      parisP 6 χ = 1 / 48 + χ ^ 2 / 16 + χ ^ 4 / 48 + χ ^ 6 / 720 := by
  have h2 : parisP 2 χ = 1 / 2 + χ ^ 2 / 2 := by
    change parisP (0 + 2) χ = _
    rw [parisP, parisP, parisP]; push_cast; ring
  have h3 : parisP 3 χ = -(χ / 2) - χ ^ 3 / 6 := by
    change parisP (1 + 2) χ = _
    rw [parisP, h2, parisP]; push_cast; ring
  have h4 : parisP 4 χ = 1 / 8 + χ ^ 2 / 4 + χ ^ 4 / 24 := by
    change parisP (2 + 2) χ = _
    rw [parisP, h2, h3]; push_cast; ring
  have h5 : parisP 5 χ = -(χ / 8) - χ ^ 3 / 12 - χ ^ 5 / 120 := by
    change parisP (3 + 2) χ = _
    rw [parisP, h3, h4]; push_cast; ring
  refine ⟨h2, h3, h4, ?_⟩
  change parisP (4 + 2) χ = _
  rw [parisP, h4, h5]; push_cast; ring

theorem parisQ_values (χ : ℂ) :
    parisQ 2 χ = χ / 2 ∧ parisQ 3 χ = -(1 / 3) - χ ^ 2 / 6 ∧
      parisQ 4 χ = 5 * χ / 24 + χ ^ 3 / 24 ∧
      parisQ 6 χ = 11 * χ / 240 + 7 * χ ^ 3 / 360 + χ ^ 5 / 720 := by
  have h2 : parisQ 2 χ = χ / 2 := by
    change parisQ (0 + 2) χ = _
    rw [parisQ, parisQ, parisQ]; push_cast; ring
  have h3 : parisQ 3 χ = -(1 / 3) - χ ^ 2 / 6 := by
    change parisQ (1 + 2) χ = _
    rw [parisQ, h2, parisQ]; push_cast; ring
  have h4 : parisQ 4 χ = 5 * χ / 24 + χ ^ 3 / 24 := by
    change parisQ (2 + 2) χ = _
    rw [parisQ, h2, h3]; push_cast; ring
  have h5 : parisQ 5 χ = -(1 / 15) - 3 * χ ^ 2 / 40 - χ ^ 4 / 120 := by
    change parisQ (3 + 2) χ = _
    rw [parisQ, h3, h4]; push_cast; ring
  refine ⟨h2, h3, h4, ?_⟩
  change parisQ (4 + 2) χ = _
  rw [parisQ, h4, h5]; push_cast; ring

/-- **DLMF 8.12.20**: `A₀(χ) = 1`, `A₁(χ) = χ/2 + χ³/6`, `B₁(χ) = 1/3 + χ²/6`. -/
theorem dlmf_8_12_20 (χ : ℂ) :
    parisA 0 χ = 1 ∧ parisA 1 χ = χ / 2 + χ ^ 3 / 6 ∧ parisB 1 χ = 1 / 3 + χ ^ 2 / 6 := by
  obtain ⟨s00, s10, -, s31, -⟩ := assocStirling3_values
  obtain ⟨-, p3, -⟩ := parisP_values χ
  obtain ⟨-, q3, -⟩ := parisQ_values χ
  refine ⟨?_, ?_, ?_⟩
  · simp [parisA, s00, parisP]
  · simp only [parisA, sum_range_succ, sum_range_zero, zero_add, mul_zero, add_zero, mul_one,
      show 1 + 2 = 3 from rfl, s10, s31, p3]
    push_cast; ring
  · simp only [parisB, sum_range_succ, sum_range_zero, zero_add, mul_zero, add_zero, mul_one,
      show 1 + 2 = 3 from rfl, s10, s31, q3]
    push_cast; ring

/-- `B₀ = 0`, and the next coefficients of Paris's table:
`A₂ = 1/12 + 3χ²/8 + χ⁴/6 + χ⁶/72`, `B₂ = χ/4 + 11χ³/72 + χ⁵/72`. -/
theorem parisAB_two (χ : ℂ) :
    parisB 0 χ = 0 ∧ parisA 2 χ = 1 / 12 + 3 * χ ^ 2 / 8 + χ ^ 4 / 6 + χ ^ 6 / 72 ∧
      parisB 2 χ = χ / 4 + 11 * χ ^ 3 / 72 + χ ^ 5 / 72 := by
  obtain ⟨-, -, s20, -, s41, -, s62, -⟩ := assocStirling3_values
  obtain ⟨p2, -, p4, p6⟩ := parisP_values χ
  obtain ⟨q2, -, q4, q6⟩ := parisQ_values χ
  refine ⟨?_, ?_, ?_⟩
  · simp [parisB, parisQ]
  · simp only [parisA, sum_range_succ, sum_range_zero, zero_add, mul_zero, add_zero, mul_one,
      show 2 + 2 = 4 from rfl, show 2 + 2 * 2 = 6 from rfl, s20, s41, s62, p2, p4, p6]
    push_cast; ring
  · simp only [parisB, sum_range_succ, sum_range_zero, zero_add, mul_zero, add_zero, mul_one,
      show 2 + 2 = 4 from rfl, show 2 + 2 * 2 = 6 from rfl, s20, s41, s62, q2, q4, q6]
    push_cast; ring

end Azurite.DLMF
