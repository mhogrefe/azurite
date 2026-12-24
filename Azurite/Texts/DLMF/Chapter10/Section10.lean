/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section9Gegenbauer
public import Azurite.Texts.DLMF.Chapter8.Section9Gauss

@[expose] public section

/-!
# DLMF §10.10: Continued fractions

Both fractions for `J_ν(z)/J_{ν−1}(z)` are proved with their **exact tails**, the ratios
`R_k = J_{ν+k}(z)/J_{ν+k−1}(z)`, which satisfy `R_k = 1/(2(ν+k)/z − R_{k+1})` by the recurrence
10.6.1 (`besselJ_rec`):
* 10.10.1 has tails `−R_k`; 10.10.2 (normalized, `bₙ = 1`) has tails `−z R_k/(2(ν+k−1))`.
* `R_k → 0` (`tendsto_besselJ_ratio`), since `Γ(μ + 1)(½z)^{−μ} J_μ(z) → 1` as `μ = ν + k → ∞`.
* Far out the tail maps contract a disk (`tailw_contract`, `tailw_contract_big`), and the
  finite head is continuous at the true tail (`continuousAt_cfw`): `cfConverges_of_tails`.

As in 8.9.1 (`dlmf_8_9_1`), the statements assume that no `J_{ν+k}(z)`, `k ≥ −1`, vanishes, so
that every tail is defined; DLMF assumes `J_{ν−1}(z) ≠ 0`.
-/

open Complex Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Generic: convergence from exact tails -/

/-- If the tails `τ` are exact from level `L` on (`τₙ = aₙ₊₁/(bₙ₊₁ + τₙ₊₁)`), small, and the tail
maps contract the disk `|u| ≤ ½`, then the continued fraction converges to its head value. -/
theorem cfConverges_of_tails {a b : ℕ → ℂ} {τ : ℕ → ℂ} {L : ℕ} {V : ℂ}
    (hcontr : ∀ (k : ℕ) (u v : ℂ), ‖u‖ ≤ 1 / 2 → ‖v‖ ≤ 1 / 2 →
      ‖tailw a b L k u - tailw a b L k v‖ ≤ (1 / 2) ^ k * ‖u - v‖)
    (hsmall : ∀ n, L ≤ n → ‖τ n‖ ≤ 1 / 2)
    (hrec : ∀ n, L ≤ n → τ n = a (n + 1) / (b (n + 1) + τ (n + 1)))
    (hhead : cfw a b L (τ L) = V) (hnz : CfNonzero a b L (τ L)) :
    CfConverges a b V := by
  have hrep : ∀ k, τ L = tailw a b L k (τ (L + k)) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show τ L = tailw a b L k (a (L + k + 1) / (b (L + k + 1) + τ (L + (k + 1))))
      rw [show L + (k + 1) = L + k + 1 by ring, ← hrec (L + k) (by omega)]
      exact ih
  have htail : Tendsto (fun k => tailw a b L k 0) atTop (𝓝 (τ L)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).mul_const (1 / 2 : ℝ))
    have hτ := hsmall (L + k) (by omega)
    have hc := hcontr k (τ (L + k)) 0 hτ (by simp)
    rw [sub_zero] at hc
    calc ‖tailw a b L k 0 - τ L‖ = ‖tailw a b L k (τ (L + k)) - tailw a b L k 0‖ := by
          rw [norm_sub_rev, ← hrep]
      _ ≤ (1 / 2) ^ k * ‖τ (L + k)‖ := hc
      _ ≤ (1 / 2) ^ k * (1 / 2) := by gcongr
      _ = (2 ^ k)⁻¹ * 2⁻¹ := by rw [one_div, inv_pow]
  have hlim := (continuousAt_cfw a b L (τ L) hnz).tendsto.comp htail
  rw [hhead] at hlim
  have hconv : ∀ k, cfConv a b (k + L) = (cfw a b L ∘ fun k => tailw a b L k 0) k := fun k => by
    rw [cfConv, add_comm, cfw_add_tailw]; rfl
  exact (tendsto_add_atTop_iff_nat L).mp (hlim.congr fun k => (hconv k).symm)

/-- **Contraction for large denominators**: if `|aₙ| ≤ 1` and `|bₙ| ≥ 4` beyond `N`, the tail maps
keep `|u| ≤ ½` and contract it by `½` per level. -/
theorem tailw_contract_big {a b : ℕ → ℂ} {N : ℕ} (ha : ∀ n, N < n → ‖a n‖ ≤ 1)
    (hb : ∀ n, N < n → 4 ≤ ‖b n‖) : ∀ (k : ℕ) (u v : ℂ), ‖u‖ ≤ 1 / 2 → ‖v‖ ≤ 1 / 2 →
      ‖tailw a b N k u‖ ≤ 1 / 2 ∧ ‖tailw a b N k u - tailw a b N k v‖ ≤ (1 / 2) ^ k * ‖u - v‖ := by
  intro k
  induction k with
  | zero => intro u v hu _; exact ⟨by simpa [tailw] using hu, by simp [tailw]⟩
  | succ k ih =>
    intro u v hu hv
    have hn : N < N + k + 1 := by omega
    set c := a (N + k + 1)
    set d := b (N + k + 1)
    have hc : ‖c‖ ≤ 1 := ha _ hn
    have hd : 4 ≤ ‖d‖ := hb _ hn
    have h1u : 3 ≤ ‖d + u‖ := by
      have := norm_sub_norm_le d (-u); rw [sub_neg_eq_add, norm_neg] at this; linarith
    have h1v : 3 ≤ ‖d + v‖ := by
      have := norm_sub_norm_le d (-v); rw [sub_neg_eq_add, norm_neg] at this; linarith
    have hu0 : d + u ≠ 0 := fun h => by rw [h, norm_zero] at h1u; linarith
    have hv0 : d + v ≠ 0 := fun h => by rw [h, norm_zero] at h1v; linarith
    have hσ : ∀ w : ℂ, 3 ≤ ‖d + w‖ → ‖c / (d + w)‖ ≤ 1 / 2 := by
      intro w hw
      rw [norm_div, div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg c]
    have hdiff : c / (d + u) - c / (d + v) = c * (v - u) / ((d + u) * (d + v)) := by
      field_simp; ring
    have hσd : ‖c / (d + u) - c / (d + v)‖ ≤ 1 / 2 * ‖u - v‖ := by
      rw [hdiff, norm_div, norm_mul, norm_mul, norm_sub_rev v u, div_le_iff₀ (by positivity)]
      have : 9 ≤ ‖d + u‖ * ‖d + v‖ := by nlinarith
      nlinarith [norm_nonneg (u - v), norm_nonneg c]
    show ‖tailw a b N k (c / (d + u))‖ ≤ 1 / 2 ∧
      ‖tailw a b N k (c / (d + u)) - tailw a b N k (c / (d + v))‖ ≤ (1 / 2) ^ (k + 1) * ‖u - v‖
    obtain ⟨h1, h2⟩ := ih (c / (d + u)) (c / (d + v)) (hσ u h1u) (hσ v h1v)
    refine ⟨h1, h2.trans ?_⟩
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left hσd (by positivity)


/-! ### `J_{ν+n+1}(z)/J_{ν+n}(z) → 0` -/

theorem norm_inv_nat_add_le (ν : ℂ) {n : ℕ} (hn : 2 * ‖ν‖ ≤ n) :
    ‖(ν + n + 1)⁻¹‖ ≤ 2 / ((n : ℝ) + 1) := by
  have h := norm_sub_norm_le ((n : ℂ) + 1) (-ν)
  rw [sub_neg_eq_add, norm_neg, show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
    Complex.norm_natCast] at h
  push_cast at h
  have hpos : (n + 1 : ℝ) / 2 ≤ ‖ν + n + 1‖ := by
    rw [show ν + n + 1 = (n : ℂ) + 1 + ν by ring]; linarith
  rw [norm_inv, inv_le_comm₀ (by linarith [norm_nonneg ν]) (by positivity)]
  rw [inv_div]; linarith

theorem tendsto_inv_nat_add (ν : ℂ) : Tendsto (fun n : ℕ => (ν + n + 1)⁻¹) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun n : ℕ => 2 / ((n : ℝ) + 1)) ?_ ?_
  · obtain ⟨N, hN⟩ := exists_nat_ge (2 * ‖ν‖)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact norm_inv_nat_add_le ν (hN.trans (by exact_mod_cast hn))
  · have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (2 : ℝ)
    simpa [div_eq_mul_inv] using this

/-- `Γ(μ + 1) ∑ c_k(μ) uᵏ → 1` along `μ = ν + n`. -/
theorem tendsto_Gamma_mul_pseries (ν u : ℂ) :
    Tendsto (fun n : ℕ => Gamma (ν + n + 1) * pseries (besselC (ν + n)) u) atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * ‖ν‖ + 1)
  have hre : ∀ n : ℕ, N ≤ n → ∀ i : ℕ, (i : ℝ) + 1 ≤ ‖ν + n + 1 + i‖ := fun n hn i => by
    refine le_trans ?_ (re_le_norm _)
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    have := neg_abs_le ν.re
    have := abs_re_le_norm ν
    simp; linarith
  -- the ratio `Γ(μ+1)/Γ(μ+1+j) = 1/∏(μ+1+i)`
  have hratio : ∀ n : ℕ, N ≤ n → ∀ j : ℕ, Gamma (ν + n + 1) * besselC (ν + n) j =
      (-1) ^ j / (j ! * ∏ i ∈ Finset.range j, (ν + n + 1 + i)) := fun n hn j => by
    have hne : ∀ i < j, ν + n + 1 + i ≠ 0 := fun i _ h => by
      have := hre n hn i; rw [h, norm_zero] at this; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    have hG := Gamma_add_nat_eq_prod_mul (ν + n + 1) j hne
    have hG0 : Gamma (ν + n + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
      have := hre n hn 0; simp at this
      have h2 : (N : ℝ) ≤ n := by exact_mod_cast hn
      simp; linarith [neg_abs_le ν.re, abs_re_le_norm ν])
    have hP : ∏ i ∈ Finset.range j, (ν + n + 1 + i) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i hi => hne i (Finset.mem_range.1 hi)
    rw [besselC, show ν + n + j + 1 = ν + n + 1 + j by ring, hG]
    have hf : (j ! : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    field_simp
  have hprod1 : ∀ c : ℂ, (∀ i : ℕ, 1 ≤ ‖c + i‖) → ∀ j : ℕ, 1 ≤ ‖∏ i ∈ Finset.range j, (c + i)‖ := by
    intro c hc j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.prod_range_succ, norm_mul]
      exact one_le_mul_of_one_le_of_one_le ih (hc j)
  have hprod2 : ∀ c : ℂ, (∀ i : ℕ, 1 ≤ ‖c + i‖) → ∀ j : ℕ,
      ‖c‖ ≤ ‖∏ i ∈ Finset.range (j + 1), (c + i)‖ := by
    intro c hc j
    rw [Finset.prod_range_succ', norm_mul, Nat.cast_zero, add_zero]
    have h := hprod1 (c + 1) (fun i => by
      have := hc (i + 1); push_cast at this
      rw [add_assoc, add_comm (1 : ℂ)]; exact this) j
    have e : ∏ i ∈ Finset.range j, (c + ((i + 1 : ℕ) : ℂ)) = ∏ i ∈ Finset.range j, (c + 1 + i) :=
      Finset.prod_congr rfl fun i _ => by push_cast; ring
    rw [e]
    nlinarith [norm_nonneg c]
  have hc : ∀ n : ℕ, N ≤ n → ∀ i : ℕ, 1 ≤ ‖ν + n + 1 + i‖ := fun n hn i =>
    le_trans (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]) (hre n hn i)
  have hlim : Tendsto (fun n : ℕ => ∑' j : ℕ, Gamma (ν + n + 1) * besselC (ν + n) j * u ^ j) atTop
      (𝓝 (∑' j : ℕ, if j = 0 then (1 : ℂ) else 0)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun j => ‖u‖ ^ j / j !)
      (Real.summable_pow_div_factorial ‖u‖) (fun j => ?_) ?_
    · rcases j with _ | j
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        rw [hratio n hn 0]; simp
      · simp only [show j + 1 ≠ 0 by omega, ↓reduceIte]
        refine squeeze_zero_norm' (a := fun n : ℕ => ‖u‖ ^ (j + 1) / (j + 1)! * ‖(ν + n + 1)⁻¹‖) ?_ ?_
        · filter_upwards [eventually_ge_atTop N] with n hn
          rw [hratio n hn]
          have h2 := hprod2 _ (hc n hn) j
          have hp : 0 < ‖ν + n + 1‖ := lt_of_lt_of_le one_pos (by simpa using hc n hn 0)
          have hf : (0 : ℝ) < (j + 1)! := by exact_mod_cast Nat.factorial_pos _
          have hden : ((j + 1)! : ℝ) * ‖ν + n + 1‖ ≤
              (j + 1)! * ‖∏ i ∈ Finset.range (j + 1), (ν + n + 1 + i)‖ :=
            mul_le_mul_of_nonneg_left h2 hf.le
          calc ‖(-1) ^ (j + 1) / (((j + 1)! : ℂ) * ∏ i ∈ Finset.range (j + 1), (ν + n + 1 + i)) *
                u ^ (j + 1)‖
              = ‖u‖ ^ (j + 1) / ((j + 1)! * ‖∏ i ∈ Finset.range (j + 1), (ν + n + 1 + i)‖) := by
                rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
                  Complex.norm_natCast, norm_pow]; ring
            _ ≤ ‖u‖ ^ (j + 1) / ((j + 1)! * ‖ν + n + 1‖) :=
                div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg u) _) (by positivity) hden
            _ = ‖u‖ ^ (j + 1) / (j + 1)! * ‖(ν + n + 1)⁻¹‖ := by
                rw [norm_inv]; field_simp
        · have := ((tendsto_inv_nat_add ν).norm).const_mul (‖u‖ ^ (j + 1) / (j + 1)!)
          simpa using this
    · filter_upwards [eventually_ge_atTop N] with n hn j
      rw [hratio n hn, norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
        Complex.norm_natCast, norm_pow]
      have h1 := hprod1 _ (hc n hn) j
      have hf : (0 : ℝ) < j ! := by exact_mod_cast Nat.factorial_pos _
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hf]
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg (pow_nonneg (norm_nonneg u) j) hf.le)]
  rw [tsum_ite_eq] at hlim
  refine hlim.congr fun n => ?_
  rw [pseries, ← tsum_mul_left]
  exact tsum_congr fun j => by ring


/-- `J_{ν+n+1}(z)/J_{ν+n}(z) → 0` as `n → ∞` (`z ≠ 0`). -/
theorem tendsto_besselJ_ratio (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun n : ℕ => besselJ (ν + n + 1) z / besselJ (ν + n) z) atTop (𝓝 0) := by
  set u : ℂ := 1 / 4 * z ^ 2
  set G : ℕ → ℂ := fun n => Gamma (ν + n + 1) * pseries (besselC (ν + n)) u
  have hG := tendsto_Gamma_mul_pseries ν u
  have hG1 : Tendsto (fun n : ℕ => G (n + 1)) atTop (𝓝 1) := hG.comp (tendsto_add_atTop_nat 1)
  have hz2 : 1 / 2 * z ≠ 0 := mul_ne_zero (by norm_num) hz
  obtain ⟨N, hN⟩ := exists_nat_ge (‖ν‖ + 1)
  have hev : ∀ᶠ n : ℕ in atTop, G n ≠ 0 := hG.eventually_ne one_ne_zero
  have hlim : Tendsto (fun n : ℕ => (1 / 2 * z) * (G (n + 1) / G n) * (ν + n + 1)⁻¹) atTop
      (𝓝 ((1 / 2 * z) * (1 / 1) * 0)) :=
    ((tendsto_const_nhds.mul (hG1.div hG one_ne_zero))).mul (tendsto_inv_nat_add ν)
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hev, eventually_ge_atTop N] with n hn hnN
  have hre : 0 < (ν + n + 1).re := by
    have : (N : ℝ) ≤ n := by exact_mod_cast hnN
    simp; linarith [neg_abs_le ν.re, abs_re_le_norm ν]
  have hΓ : Gamma (ν + n + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre
  have hne : ν + n + 1 ≠ 0 := fun h => by rw [h, zero_re] at hre; exact lt_irrefl 0 hre
  have hΓ2 : Gamma (ν + n + 1 + 1) = (ν + n + 1) * Gamma (ν + n + 1) := Complex.Gamma_add_one _ hne
  have hP : pseries (besselC (ν + n)) u ≠ 0 := fun h => hn (by simp only [G]; rw [h, mul_zero])
  simp only [G]
  rw [besselJ_eq_G, besselJ_eq_G (ν + n), show ν + n + 1 = (ν + n) + 1 by ring,
    cpow_add _ _ hz2, cpow_one, show (ν + ((n + 1 : ℕ) : ℂ) + 1) = ν + n + 1 + 1 by push_cast; ring,
    show (ν + ((n + 1 : ℕ) : ℂ)) = ν + n + 1 by push_cast; ring, hΓ2]
  have hc : (1 / 2 * z) ^ (ν + n) ≠ 0 := by rw [cpow_def_of_ne_zero hz2]; exact Complex.exp_ne_zero _
  generalize (1 / 2 * z) ^ (ν + n) = A at hc ⊢
  generalize pseries (besselC (ν + n)) u = P0 at hP ⊢
  generalize pseries (besselC (ν + n + 1)) u = P1
  generalize Gamma (ν + n + 1) = Γ0 at hΓ ⊢
  field_simp

/-! ### The exact tails -/

section Tails

variable {ν z : ℂ} (hz : z ≠ 0) (hJ : ∀ k : ℕ, besselJ (ν - 1 + k) z ≠ 0)
include hz hJ

/-- `R_k = J_{ν+k}(z)/J_{ν+k−1}(z)`. -/
noncomputable abbrev ratioJ (ν z : ℂ) (k : ℕ) : ℂ := besselJ (ν + k) z / besselJ (ν + k - 1) z

omit hz in
theorem besselJ_shift_ne (k : ℕ) : besselJ (ν + k) z ≠ 0 ∧ besselJ (ν + k - 1) z ≠ 0 := by
  constructor
  · have := hJ (k + 1); push_cast at this; rwa [show ν - 1 + (k + 1) = ν + k by ring] at this
  · have := hJ k; rwa [show ν - 1 + k = ν + k - 1 by ring] at this

/-- `2(ν + k)/z − R_{k+1} = J_{ν+k−1}/J_{ν+k}` (10.6.1). -/
theorem two_div_sub_ratioJ (k : ℕ) :
    2 * (ν + k) / z - ratioJ ν z (k + 1) = besselJ (ν + k - 1) z / besselJ (ν + k) z := by
  have h := besselJ_rec (ν + k) hz
  have h0 := (besselJ_shift_ne hJ k).1
  simp only [ratioJ]
  rw [show ν + ((k + 1 : ℕ) : ℂ) = ν + k + 1 by push_cast; ring,
    show ν + k + 1 - 1 = ν + k by ring]
  rw [eq_div_iff h0, sub_mul, div_mul_cancel₀ _ h0]
  linear_combination -h

end Tails


/-! ### Heads from exact tails (generic) -/

theorem cfw_of_tails {a b τ : ℕ → ℂ} {V : ℂ} (hbase : b 0 + a 1 / (b 1 + τ 1) = V)
    (hrec : ∀ n, 1 ≤ n → τ n = a (n + 1) / (b (n + 1) + τ (n + 1))) :
    ∀ n, cfw a b (n + 1) (τ (n + 1)) = V
  | 0 => hbase
  | n + 1 => by
    show cfw a b (n + 1) (a (n + 2) / (b (n + 2) + τ (n + 2))) = V
    rw [← hrec (n + 1) (by omega)]
    exact cfw_of_tails hbase hrec n

theorem cfNonzero_of_tails {a b τ : ℕ → ℂ} (hnz : ∀ n, 1 ≤ n → b n + τ n ≠ 0)
    (hrec : ∀ n, 1 ≤ n → τ n = a (n + 1) / (b (n + 1) + τ (n + 1))) :
    ∀ n, CfNonzero a b (n + 1) (τ (n + 1))
  | 0 => ⟨hnz 1 le_rfl, trivial⟩
  | n + 1 => by
    refine ⟨hnz (n + 2) (by omega), ?_⟩
    show CfNonzero a b (n + 1) (a (n + 2) / (b (n + 2) + τ (n + 2)))
    rw [← hrec (n + 1) (by omega)]
    exact cfNonzero_of_tails hnz hrec n

/-! ### 10.10.1 -/

/-- Partial numerators of 10.10.1: `a₁ = 1`, `aₙ = −1` (`n ≥ 2`). -/
def besselKA (n : ℕ) : ℂ := if n = 0 then 0 else if n = 1 then 1 else -1

/-- Partial denominators of 10.10.1: `b₀ = 0`, `bₙ = 2(ν + n − 1) z⁻¹`. -/
noncomputable def besselKB (ν z : ℂ) (n : ℕ) : ℂ := if n = 0 then 0 else 2 * (ν + n - 1) / z

theorem ratioJ_tendsto (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (ratioJ ν z) atTop (𝓝 0) := by
  have h := tendsto_besselJ_ratio (ν - 1) hz
  refine h.congr fun n => ?_
  simp only [ratioJ]
  rw [show ν - 1 + n + 1 = ν + n by ring, show ν - 1 + n = ν + n - 1 by ring]

/-- **DLMF 10.10.1**: `J_ν(z)/J_{ν−1}(z) = 1/(2νz⁻¹ − 1/(2(ν+1)z⁻¹ − 1/(2(ν+2)z⁻¹ − ⋯)))`, `z ≠ 0`
(with `J_{ν+k}(z) ≠ 0` for `k ≥ −1`). -/
theorem dlmf_10_10_1 {ν z : ℂ} (hz : z ≠ 0) (hJ : ∀ k : ℕ, besselJ (ν - 1 + k) z ≠ 0) :
    CfConverges besselKA (besselKB ν z) (besselJ ν z / besselJ (ν - 1) z) := by
  set σ : ℕ → ℂ := fun n => -ratioJ ν z n
  have hsum : ∀ n : ℕ, besselKB ν z (n + 1) + σ (n + 1) = besselJ (ν + n - 1) z / besselJ (ν + n) z :=
    fun n => by
      simp only [besselKB, σ, show n + 1 ≠ 0 by omega, ↓reduceIte]
      rw [← two_div_sub_ratioJ hz hJ n]; push_cast; ring
  have hrec : ∀ n, 1 ≤ n → σ n = besselKA (n + 1) / (besselKB ν z (n + 1) + σ (n + 1)) := fun n hn => by
    rw [hsum n]
    obtain ⟨h0, h1⟩ := besselJ_shift_ne hJ n
    simp only [besselKA, σ, ratioJ, show n + 1 ≠ 0 by omega, show n + 1 ≠ 1 by omega, ↓reduceIte]
    field_simp
  have hnz : ∀ n, 1 ≤ n → besselKB ν z n + σ n ≠ 0 := fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hsum m]
    obtain ⟨h0, h1⟩ := besselJ_shift_ne hJ m
    exact div_ne_zero h1 h0
  have hbase : besselKB ν z 0 + besselKA 1 / (besselKB ν z 1 + σ 1) = besselJ ν z / besselJ (ν - 1) z := by
    have := hsum 0
    simp only [Nat.cast_zero, add_zero, zero_add] at this
    rw [this]
    obtain ⟨h0, h1⟩ := besselJ_shift_ne hJ 0
    simp only [Nat.cast_zero, add_zero] at h0 h1
    simp only [besselKA, besselKB, one_ne_zero, ↓reduceIte, zero_add]
    field_simp
  -- choose the level
  have hR := (ratioJ_tendsto ν hz).norm
  rw [norm_zero] at hR
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hR.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨N2, hN2⟩ := exists_nat_ge (2 * ‖z‖ + ‖ν‖ + 1)
  set M := N1 + N2
  have hcontr := tailw_contract_big (a := besselKA) (b := besselKB ν z) (N := M + 1)
    (fun n hn => by simp [besselKA, show n ≠ 0 by omega, show n ≠ 1 by omega])
    (fun n hn => by
      simp only [besselKB, show n ≠ 0 by omega, ↓reduceIte]
      rw [norm_div, norm_mul, RCLike.norm_ofNat, le_div_iff₀ (norm_pos_iff.2 hz)]
      have h := norm_sub_norm_le ((n : ℂ) - 1) (-ν)
      rw [sub_neg_eq_add, norm_neg, show (n : ℂ) - 1 = ((n - 1 : ℕ) : ℂ) by
        push_cast [Nat.cast_sub (show 1 ≤ n by omega)]; ring, Complex.norm_natCast] at h
      have hn1 : ((n - 1 : ℕ) : ℝ) ≥ N2 := by
        have : N2 ≤ n - 1 := by omega
        exact_mod_cast this
      rw [show ν + (n : ℂ) - 1 = ((n - 1 : ℕ) : ℂ) + ν by
        push_cast [Nat.cast_sub (show 1 ≤ n by omega)]; ring]
      nlinarith [norm_nonneg z])
  refine cfConverges_of_tails (τ := σ) (L := M + 1) (fun k u v hu hv => (hcontr k u v hu hv).2)
    (fun n hn => by simp only [σ, norm_neg]; exact hN1 n (by omega))
    (fun n hn => hrec n (by omega)) (cfw_of_tails hbase hrec M) (cfNonzero_of_tails hnz hrec M)

/-! ### 10.10.2 -/

/-- Partial numerators of 10.10.2: `a₁ = ½z/ν`, `aₙ = −¼z²/((ν + n − 2)(ν + n − 1))` (`n ≥ 2`). -/
noncomputable def besselSA (ν z : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else if n = 1 then 1 / 2 * z / ν else -(1 / 4 * z ^ 2 / ((ν + n - 2) * (ν + n - 1)))

/-- Partial denominators of 10.10.2: `b₀ = 0`, `bₙ = 1`. -/
def besselSB (n : ℕ) : ℂ := if n = 0 then 0 else 1

/-- **DLMF 10.10.2**: `J_ν(z)/J_{ν−1}(z) = (½z/ν)/(1 − (¼z²/(ν(ν+1)))/(1 − (¼z²/((ν+1)(ν+2)))/(1 − ⋯)))`,
`ν ≠ 0, −1, −2, …` (with `z ≠ 0` and `J_{ν+k}(z) ≠ 0` for `k ≥ −1`). -/
theorem dlmf_10_10_2 {ν z : ℂ} (hν : ∀ m : ℕ, ν ≠ -m) (hz : z ≠ 0)
    (hJ : ∀ k : ℕ, besselJ (ν - 1 + k) z ≠ 0) :
    CfConverges (besselSA ν z) besselSB (besselJ ν z / besselJ (ν - 1) z) := by
  have hνk : ∀ k : ℕ, ν + k ≠ 0 := fun k h => hν k (by linear_combination h)
  set τ : ℕ → ℂ := fun n => -(z / (2 * (ν + n - 1)) * ratioJ ν z n)
  have hsum : ∀ n : ℕ, besselSB (n + 1) + τ (n + 1) =
      z / (2 * (ν + n)) * (besselJ (ν + n - 1) z / besselJ (ν + n) z) := fun n => by
    rw [← two_div_sub_ratioJ hz hJ n]
    simp only [besselSB, τ, show n + 1 ≠ 0 by omega, ↓reduceIte]
    have := hνk n
    push_cast
    rw [show ν + (n + 1 : ℂ) - 1 = ν + n by ring]
    field_simp
    ring
  have hrec : ∀ n, 1 ≤ n → τ n = besselSA ν z (n + 1) / (besselSB (n + 1) + τ (n + 1)) := fun n hn => by
    rw [hsum n]
    obtain ⟨h0, h1⟩ := besselJ_shift_ne hJ n
    have hn0 := hνk n
    have hn1 : ν + n - 1 ≠ 0 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      push_cast; rw [show ν + (m + 1 : ℂ) - 1 = ν + m by ring]; exact hνk m
    simp only [besselSA, τ, ratioJ, show n + 1 ≠ 0 by omega, show n + 1 ≠ 1 by omega, ↓reduceIte]
    push_cast
    rw [show ν + (n + 1 : ℂ) - 2 = ν + n - 1 by ring, show ν + (n + 1 : ℂ) - 1 = ν + n by ring]
    field_simp
    ring
  have hnz : ∀ n, 1 ≤ n → besselSB n + τ n ≠ 0 := fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hsum m]
    obtain ⟨h0, h1⟩ := besselJ_shift_ne hJ m
    exact mul_ne_zero (div_ne_zero hz (mul_ne_zero two_ne_zero (hνk m))) (div_ne_zero h1 h0)
  have hbase : besselSB 0 + besselSA ν z 1 / (besselSB 1 + τ 1) = besselJ ν z / besselJ (ν - 1) z := by
    have := hsum 0
    simp only [Nat.cast_zero, add_zero, zero_add] at this
    rw [this]
    obtain ⟨h0, h1⟩ := besselJ_shift_ne hJ 0
    simp only [Nat.cast_zero, add_zero] at h0 h1
    have := hνk 0; simp only [Nat.cast_zero, add_zero] at this
    simp only [besselSA, besselSB, one_ne_zero, ↓reduceIte, zero_add]
    field_simp
  -- smallness
  have hcoef : Tendsto (fun n : ℕ => z / (2 * (ν + n - 1))) atTop (𝓝 0) := by
    have h := (tendsto_inv_nat_add (ν - 2)).const_mul (z / 2)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [show ν - 2 + n + 1 = ν + n - 1 by ring, mul_comm (2 : ℂ), ← div_div]; ring
  have hτ : Tendsto τ atTop (𝓝 0) := by
    have := (hcoef.mul (ratioJ_tendsto ν hz)).neg
    simpa [τ] using this
  have hA : Tendsto (fun n : ℕ => besselSA ν z (n + 2)) atTop (𝓝 0) := by
    have h := ((tendsto_inv_nat_add (ν - 1)).mul (tendsto_inv_nat_add ν)).const_mul
      (-(1 / 4 * z ^ 2))
    rw [mul_zero, mul_zero] at h
    refine h.congr fun n => ?_
    simp only [besselSA, show n + 2 ≠ 0 by omega, show n + 2 ≠ 1 by omega, ↓reduceIte]
    push_cast
    rw [show ν + (n + 2 : ℂ) - 2 = ν - 1 + n + 1 by ring, show ν + (n + 2 : ℂ) - 1 = ν + n + 1 by ring]
    field_simp
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 ((hτ.norm.eventually (ge_mem_nhds
    (by rw [norm_zero]; norm_num : ‖(0 : ℂ)‖ < 1 / 2))))
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 ((hA.norm.eventually (ge_mem_nhds
    (by rw [norm_zero]; norm_num : ‖(0 : ℂ)‖ < 1 / 8))))
  set M := N1 + N2
  have hcontr := tailw_contract (a := besselSA ν z) (b := besselSB) (N := M + 1)
    (fun n hn => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      exact hN2 m (by omega))
    (fun n hn => by simp [besselSB, show n ≠ 0 by omega])
  exact cfConverges_of_tails (τ := τ) (L := M + 1) (fun k u v hu hv => (hcontr k u v hu hv).2)
    (fun n hn => hN1 n (by omega)) (fun n hn => hrec n (by omega)) (cfw_of_tails hbase hrec M)
    (cfNonzero_of_tails hnz hrec M)

end Azurite.DLMF
