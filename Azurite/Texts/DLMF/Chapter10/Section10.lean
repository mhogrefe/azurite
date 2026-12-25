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

Both fractions for `J_ν(z)/J_{ν−1}(z)` come from the recurrence 10.6.1, of which `J_{ν+k}(z)` is the minimal
solution, by a general theorem (`cfConverges_of_minimal`, one half of Pincherle's theorem): if
`f_k = b_{k+1}f_{k+1} + a_{k+2}f_{k+2}`, `f₀ ≠ 0`, `f_k ≠ 0` for large `k`, `a_{k+1}f_{k+1}/f_k → 0`, and the far tail maps
contract the disk `|u| ≤ ½`, then `b₀ + a₁/(b₁ + a₂/(b₂ + ⋯)) = b₀ + a₁f₁/f₀`. Some of the `f_k` may vanish: the finite
tails at a far level `L` converge to the exact tail `τ_L` without ever being equal to it, and only finitely many values of
the tail make a denominator vanish in the head, so all but finitely many approximants are given by
`(A_L + A_{L−1}u)/(B_L + B_{L−1}u)` (1.12.21), which is continuous at `τ_L` since `B_L + B_{L−1}τ_L = f₀/f_L`.

`f_k ≠ 0` for large `k` and `f_{k+1}/f_k → 0` follow from `Γ(μ + 1)(½z)^{−μ}J_μ(z) → 1`, `μ = ν + k → ∞`
(`tendsto_scaled_ratio`). The recurrence with either sign is treated at once (`cfConverges_rec_one`,
`cfConverges_rec_two`), for use in §10.33.
-/

open Complex Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Generic: convergence from a minimal solution -/

/-- Only finitely many tails `w` make a denominator vanish in `C_n(w)`. -/
theorem finite_not_cfNonzero {a b : ℕ → ℂ} (ha : ∀ n, a (n + 1) ≠ 0) : ∀ n, {w | ¬ CfNonzero a b n w}.Finite
  | 0 => by simp [CfNonzero]
  | n + 1 => by
    have h1 : {w | b (n + 1) + w ≠ 0 ∧ ¬ CfNonzero a b n (a (n + 1) / (b (n + 1) + w))}.Finite := by
      refine Finite.of_injOn (f := fun w => a (n + 1) / (b (n + 1) + w)) (fun w hw => hw.2) (fun u hu v hv h => ?_)
        (finite_not_cfNonzero ha n)
      have h2 : a (n + 1) * (b (n + 1) + v) = a (n + 1) * (b (n + 1) + u) := (div_eq_div_iff hu.1 hv.1).1 h
      exact (add_left_cancel (mul_left_cancel₀ (ha n) h2)).symm
    refine ((finite_singleton (-b (n + 1))).union h1).subset fun w hw => ?_
    by_cases h : b (n + 1) + w = 0
    · left; exact mem_singleton_iff.2 (by linear_combination h)
    · right; exact ⟨h, fun h' => hw ⟨h, h'⟩⟩

/-- **Convergence from a minimal solution** (Pincherle): let `f_k = b_{k+1}f_{k+1} + a_{k+2}f_{k+2}`, `aₙ ≠ 0`, `f₀ ≠ 0`,
`f_k ≠ 0` for large `k`, `a_{k+1}f_{k+1}/f_k → 0`, and let the far tail maps contract `|u| ≤ ½` (into itself). Then the
continued fraction converges to `b₀ + a₁f₁/f₀`. -/
theorem cfConverges_of_minimal {a b f : ℕ → ℂ} (ha : ∀ n, a (n + 1) ≠ 0)
    (hf : ∀ k, f k = b (k + 1) * f (k + 1) + a (k + 2) * f (k + 2)) (h0 : f 0 ≠ 0) (hne : ∀ᶠ n in atTop, f n ≠ 0)
    (hτ : Tendsto (fun n => a (n + 1) * f (n + 1) / f n) atTop (𝓝 0))
    (hcontr : ∀ᶠ N in atTop, ∀ (k : ℕ) (u v : ℂ), ‖u‖ ≤ 1 / 2 → ‖v‖ ≤ 1 / 2 →
      ‖tailw a b N k u‖ ≤ 1 / 2 ∧ ‖tailw a b N k u - tailw a b N k v‖ ≤ (1 / 2) ^ k * ‖u - v‖)
    (hden : ∀ᶠ n in atTop, ∀ u : ℂ, ‖u‖ ≤ 1 / 2 → b n + u ≠ 0) :
    CfConverges a b (b 0 + a 1 * f 1 / f 0) := by
  set τ : ℕ → ℂ := fun n => a (n + 1) * f (n + 1) / f n with hτdef
  have hsm : ∀ᶠ n in atTop, ‖τ n‖ ≤ 1 / 2 := by
    have := hτ.norm; rw [norm_zero] at this
    exact this.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨L, hL⟩ := eventually_atTop.1 (hne.and (hsm.and (hcontr.and hden)))
  have hfne : ∀ n, L ≤ n → f n ≠ 0 := fun n hn => (hL n hn).1
  have hsmall : ∀ n, L ≤ n → ‖τ n‖ ≤ 1 / 2 := fun n hn => (hL n hn).2.1
  have hτne : ∀ n, L ≤ n → τ n ≠ 0 := fun n hn =>
    div_ne_zero (mul_ne_zero (ha n) (hfne (n + 1) (by omega))) (hfne n hn)
  -- the exact tails
  have hrec : ∀ n, L ≤ n → τ n = a (n + 1) / (b (n + 1) + τ (n + 1)) := fun n hn => by
    have h1 := hfne n hn
    have h2 := hfne (n + 1) (by omega)
    have h3 : b (n + 1) + τ (n + 1) = f n / f (n + 1) := by
      simp only [hτdef]; rw [hf n]; field_simp
    rw [h3]; simp only [hτdef]; field_simp
  have hrep : ∀ k, τ L = tailw a b L k (τ (L + k)) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show τ L = tailw a b L k (a (L + k + 1) / (b (L + k + 1) + τ (L + (k + 1))))
      rw [show L + (k + 1) = L + k + 1 by ring, ← hrec (L + k) (by omega)]
      exact ih
  -- the tail maps are injective on the disk
  have hinj : ∀ (k : ℕ) (u v : ℂ), ‖u‖ ≤ 1 / 2 → ‖v‖ ≤ 1 / 2 → tailw a b L k u = tailw a b L k v → u = v := by
    intro k
    induction k with
    | zero => exact fun u v _ _ h => h
    | succ k ih =>
      intro u v hu hv h
      have hd := (hL (L + k + 1) (by omega)).2.2.2
      have hm := fun w hw => ((hL (L + k) (by omega)).2.2.1 1 w w hw hw).1
      have h1 : a (L + k + 1) / (b (L + k + 1) + u) = a (L + k + 1) / (b (L + k + 1) + v) := ih _ _ (hm u hu) (hm v hv) h
      have h2 := (div_eq_div_iff (hd u hu) (hd v hv)).1 h1
      exact (add_left_cancel (mul_left_cancel₀ (ha (L + k)) h2)).symm
  have hne' : ∀ k, tailw a b L k 0 ≠ τ L := fun k h => by
    rw [hrep k] at h
    exact hτne (L + k) (by omega) (hinj k 0 _ (by simp) (hsmall _ (by omega)) h).symm
  have htail : Tendsto (fun k => tailw a b L k 0) atTop (𝓝 (τ L)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).mul_const (1 / 2 : ℝ))
    have ht := hsmall (L + k) (by omega)
    have hc := ((hL L le_rfl).2.2.1 k (τ (L + k)) 0 ht (by simp)).2
    rw [sub_zero] at hc
    calc ‖tailw a b L k 0 - τ L‖ = ‖tailw a b L k (τ (L + k)) - tailw a b L k 0‖ := by rw [norm_sub_rev, ← hrep]
      _ ≤ (1 / 2) ^ k * ‖τ (L + k)‖ := hc
      _ ≤ (1 / 2) ^ k * (1 / 2) := by gcongr
      _ = (2 ^ k)⁻¹ * 2⁻¹ := by rw [one_div, inv_pow]
  -- so they avoid the finitely many bad values
  have hgood : ∀ᶠ k in atTop, CfNonzero a b L (tailw a b L k 0) := by
    have hB := ((finite_not_cfNonzero (b := b) ha L).subset (sdiff_subset (t := {τ L}))).isClosed
    filter_upwards [htail.eventually (hB.isOpen_compl.mem_nhds fun h => h.2 rfl)] with k hk
    by_contra h
    exact hk ⟨h, hne' k⟩
  -- the head in terms of `f`
  have hPQ : ∀ k, b 0 * f 0 + a 1 * f 1 = cfA a b k * f k + cfP a b k * (a (k + 1) * f (k + 1)) ∧
      f 0 = cfB a b k * f k + cfQ a b k * (a (k + 1) * f (k + 1)) := by
    intro k
    induction k with
    | zero => simp [cfA, cfB, cfP, cfQ]
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      have h3 := hf k
      constructor
      · rw [h1]; simp only [cfA, cfP] at *; linear_combination (cfP a b (k + 1)) * h3
      · rw [h2]; simp only [cfB, cfQ] at *; linear_combination (cfQ a b (k + 1)) * h3
  have hfL := hfne L le_rfl
  obtain ⟨hP, hQ⟩ := hPQ L
  have hP' : cfA a b L + cfP a b L * τ L = (b 0 * f 0 + a 1 * f 1) / f L := by
    rw [hP]; simp only [hτdef]; field_simp
  have hQ' : cfB a b L + cfQ a b L * τ L = f 0 / f L := by
    nth_rewrite 1 [hQ]; simp only [hτdef]; field_simp
  have hlim : Tendsto (fun k => (cfA a b L + cfP a b L * tailw a b L k 0) / (cfB a b L + cfQ a b L * tailw a b L k 0))
      atTop (𝓝 (b 0 + a 1 * f 1 / f 0)) := by
    have h := ((tendsto_const_nhds (x := cfA a b L)).add (htail.const_mul (cfP a b L))).div
      ((tendsto_const_nhds (x := cfB a b L)).add (htail.const_mul (cfQ a b L)))
      (by rw [hQ']; exact div_ne_zero h0 hfL)
    rw [hP', hQ'] at h
    have e : (b 0 * f 0 + a 1 * f 1) / f L / (f 0 / f L) = b 0 + a 1 * f 1 / f 0 := by field_simp
    rwa [e] at h
  refine (tendsto_add_atTop_iff_nat L).mp (hlim.congr' ?_)
  filter_upwards [hgood] with k hk
  rw [← dlmf_1_12_21 a b L _ hk, cfConv, add_comm, cfw_add_tailw]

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


/-- For `w_n = (½z)^{ν+n}∑ c_k(ν+n)uᵏ`: `w_n ≠ 0` for large `n`, and `w_{n+1}/w_n → 0` (`z ≠ 0`). -/
theorem tendsto_scaled_ratio (ν u : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (∀ᶠ n : ℕ in atTop, (1 / 2 * z) ^ (ν + n) * pseries (besselC (ν + n)) u ≠ 0) ∧
    Tendsto (fun n : ℕ => (1 / 2 * z) ^ (ν + n + 1) * pseries (besselC (ν + n + 1)) u /
      ((1 / 2 * z) ^ (ν + n) * pseries (besselC (ν + n)) u)) atTop (𝓝 0) := by
  set G : ℕ → ℂ := fun n => Gamma (ν + n + 1) * pseries (besselC (ν + n)) u
  have hG := tendsto_Gamma_mul_pseries ν u
  have hG1 : Tendsto (fun n : ℕ => G (n + 1)) atTop (𝓝 1) := hG.comp (tendsto_add_atTop_nat 1)
  have hz2 : 1 / 2 * z ≠ 0 := mul_ne_zero (by norm_num) hz
  obtain ⟨N, hN⟩ := exists_nat_ge (‖ν‖ + 1)
  have hev : ∀ᶠ n : ℕ in atTop, G n ≠ 0 := hG.eventually_ne one_ne_zero
  have hpow : ∀ μ : ℂ, (1 / 2 * z) ^ μ ≠ 0 := fun μ => by
    rw [cpow_def_of_ne_zero hz2]; exact Complex.exp_ne_zero _
  have hP : ∀ n, G n ≠ 0 → pseries (besselC (ν + n)) u ≠ 0 := fun n hn h => hn (by simp only [G]; rw [h, mul_zero])
  refine ⟨hev.mono fun n hn => mul_ne_zero (hpow _) (hP n hn), ?_⟩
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
  have hP0 := hP n hn
  have hc := hpow (ν + n)
  simp only [G]
  rw [show ν + n + 1 = (ν + n) + 1 by ring, cpow_add _ _ hz2, cpow_one,
    show (ν + ((n + 1 : ℕ) : ℂ) + 1) = ν + n + 1 + 1 by push_cast; ring,
    show (ν + ((n + 1 : ℕ) : ℂ)) = ν + n + 1 by push_cast; ring, hΓ2]
  generalize (1 / 2 * z) ^ (ν + n) = A at hc ⊢
  generalize pseries (besselC (ν + n)) u = P0 at hP0 ⊢
  generalize pseries (besselC (ν + n + 1)) u = P1
  generalize Gamma (ν + n + 1) = Γ0 at hΓ ⊢
  field_simp

/-- `J_{ν+n}(z) ≠ 0` for large `n`, and `J_{ν+n+1}(z)/J_{ν+n}(z) → 0` as `n → ∞` (`z ≠ 0`). -/
theorem tendsto_besselJ_ratio (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (∀ᶠ n : ℕ in atTop, besselJ (ν + n) z ≠ 0) ∧
    Tendsto (fun n : ℕ => besselJ (ν + n + 1) z / besselJ (ν + n) z) atTop (𝓝 0) := by
  simp only [besselJ_eq_G]
  exact tendsto_scaled_ratio ν _ hz

/-! ### The two fractions of a recurrence `g(μ − 1) = (2μ/z)g(μ) + σg(μ + 1)` -/

section Rec

variable {g : ℂ → ℂ} {σ ν z : ℂ} (hσ : ‖σ‖ = 1) (hz : z ≠ 0)
  (hg : ∀ μ, g (μ - 1) = 2 * μ / z * g μ + σ * g (μ + 1)) (h0 : g (ν - 1) ≠ 0)
  (hne : ∀ᶠ n : ℕ in atTop, g (ν - 1 + n) ≠ 0)
  (hr : Tendsto (fun n : ℕ => g (ν - 1 + n + 1) / g (ν - 1 + n)) atTop (𝓝 0))

include hσ hz hg h0 hne hr

/-- `g(ν)/g(ν − 1) = 1/(2νz⁻¹ + σ/(2(ν+1)z⁻¹ + σ/(2(ν+2)z⁻¹ + ⋯)))`. -/
theorem cfConverges_rec_one {a b : ℕ → ℂ} (ha1 : a 1 = 1) (ha : ∀ n, a (n + 2) = σ) (hb0 : b 0 = 0)
    (hb : ∀ n : ℕ, b (n + 1) = 2 * (ν + n) / z) : CfConverges a b (g ν / g (ν - 1)) := by
  have hσ0 : σ ≠ 0 := norm_pos_iff.1 (by rw [hσ]; exact one_pos)
  have hane : ∀ n, a (n + 1) ≠ 0 := fun n => by
    rcases n with _ | n
    · rw [ha1]; exact one_ne_zero
    · rw [ha]; exact hσ0
  have han : ∀ n, ‖a (n + 1)‖ ≤ 1 := fun n => by
    rcases n with _ | n
    · rw [ha1, norm_one]
    · rw [ha, hσ]
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * ‖z‖ + ‖ν‖ + 1)
  have hbn : ∀ n, N < n → 4 ≤ ‖b n‖ := fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hb, norm_div, norm_mul, RCLike.norm_ofNat, le_div_iff₀ (norm_pos_iff.2 hz)]
    have h := norm_sub_norm_le (m : ℂ) (-ν)
    rw [sub_neg_eq_add, norm_neg, Complex.norm_natCast] at h
    have hm : (N : ℝ) ≤ m := by exact_mod_cast (by omega : N ≤ m)
    rw [add_comm ν]
    nlinarith [norm_nonneg z]
  have h := cfConverges_of_minimal (a := a) (b := b) (f := fun k => g (ν - 1 + k)) hane (fun k => ?_)
    (by simpa using h0) hne ?_ ?_ ?_
  · have e : b 0 + a 1 * g (ν - 1 + (1 : ℕ)) / g (ν - 1 + (0 : ℕ)) = g ν / g (ν - 1) := by
      rw [hb0, ha1, zero_add, one_mul, Nat.cast_one, Nat.cast_zero, add_zero, sub_add_cancel]
    rwa [e] at h
  · rw [hb, ha]
    have h1 := hg (ν + k)
    rw [show ν - 1 + (k : ℂ) = ν + k - 1 by ring, h1, show ν - 1 + ((k + 1 : ℕ) : ℂ) = ν + k by push_cast; ring,
      show ν - 1 + ((k + 2 : ℕ) : ℂ) = ν + k + 1 by push_cast; ring]
  · have hl : Tendsto (fun n : ℕ => ‖g (ν - 1 + n + 1) / g (ν - 1 + n)‖) atTop (𝓝 0) := by simpa using hr.norm
    refine squeeze_zero_norm (fun n => ?_) hl
    rw [mul_div_assoc, norm_mul, show ν - 1 + ((n + 1 : ℕ) : ℂ) = ν - 1 + n + 1 by push_cast; ring]
    exact mul_le_of_le_one_left (norm_nonneg _) (han n)
  · filter_upwards [eventually_ge_atTop N] with M hM
    exact tailw_contract_big (fun n hn => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact han m) fun n hn => hbn n (by omega)
  · filter_upwards [eventually_gt_atTop N] with n hn u hu h
    have h1 := hbn n hn
    rw [eq_neg_of_add_eq_zero_left h, norm_neg] at h1
    linarith

/-- `g(ν)/g(ν − 1) = (½z/ν)/(1 + σ(¼z²/(ν(ν+1)))/(1 + σ(¼z²/((ν+1)(ν+2)))/(1 + ⋯)))`, `ν ≠ 0, −1, −2, …`. -/
theorem cfConverges_rec_two (hν : ∀ m : ℕ, ν ≠ -m) {a b : ℕ → ℂ} (ha1 : a 1 = 1 / 2 * z / ν)
    (ha : ∀ n : ℕ, a (n + 2) = σ * (1 / 4 * z ^ 2 / ((ν + n) * (ν + n + 1)))) (hb0 : b 0 = 0)
    (hb : ∀ n, b (n + 1) = 1) : CfConverges a b (g ν / g (ν - 1)) := by
  have hσ0 : σ ≠ 0 := norm_pos_iff.1 (by rw [hσ]; exact one_pos)
  have hνk : ∀ k : ℕ, ν + k ≠ 0 := fun k h => hν k (by linear_combination h)
  have hνk1 : ∀ k : ℕ, ν + k + 1 ≠ 0 := fun k h => hνk (k + 1) (by push_cast; linear_combination h)
  have hane : ∀ n, a (n + 1) ≠ 0 := fun n => by
    rcases n with _ | n
    · have := hνk 0; rw [Nat.cast_zero, add_zero] at this
      rw [ha1]; exact div_ne_zero (mul_ne_zero (by norm_num) hz) this
    · rw [ha]
      exact mul_ne_zero hσ0 (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hz)) (mul_ne_zero (hνk n) (hνk1 n)))
  have hA0 : Tendsto (fun n : ℕ => a (n + 2)) atTop (𝓝 0) := by
    have h := ((tendsto_inv_nat_add (ν - 1)).mul (tendsto_inv_nat_add ν)).const_mul (σ * (1 / 4 * z ^ 2))
    rw [mul_zero, mul_zero] at h
    refine h.congr fun n => ?_
    rw [ha, show ν - 1 + (n : ℂ) + 1 = ν + n by ring]
    field_simp
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hA0.norm.eventually (ge_mem_nhds
    (by rw [norm_zero]; norm_num : ‖(0 : ℂ)‖ < 1 / 8)))
  -- `f_k = g(ν−1+k)∏_{i<k} 2(ν+i)/z`
  set Q : ℕ → ℂ := fun k => ∏ i ∈ Finset.range k, (2 * (ν + i) / z) with hQ
  have hQs : ∀ k, Q (k + 1) = Q k * (2 * (ν + k) / z) := fun k => Finset.prod_range_succ _ _
  have hQne : ∀ k, Q k ≠ 0 := fun k =>
    Finset.prod_ne_zero_iff.2 fun i _ => div_ne_zero (mul_ne_zero two_ne_zero (hνk i)) hz
  have h := cfConverges_of_minimal (a := a) (b := b) (f := fun k => Q k * g (ν - 1 + k)) hane (fun k => ?_)
    (by simpa [hQ] using h0) (hne.mono fun n hn => mul_ne_zero (hQne n) hn) ?_ ?_ ?_
  · have h1 : ν ≠ 0 := by have := hνk 0; rwa [Nat.cast_zero, add_zero] at this
    have e : b 0 + a 1 * (Q 1 * g (ν - 1 + (1 : ℕ))) / (Q 0 * g (ν - 1 + (0 : ℕ))) = g ν / g (ν - 1) := by
      rw [hQs 0, hb0, ha1, zero_add, Nat.cast_one, Nat.cast_zero, add_zero, sub_add_cancel, add_zero]
      have := hQne 0
      field_simp
    rwa [e] at h
  · have h1 := hg (ν + k)
    have h2 := hνk k
    have h3 := hνk1 k
    rw [hb, ha, show ν - 1 + (k : ℂ) = ν + k - 1 by ring, h1, show ν - 1 + ((k + 1 : ℕ) : ℂ) = ν + k by push_cast; ring,
      show ν - 1 + ((k + 2 : ℕ) : ℂ) = ν + k + 1 by push_cast; ring, hQs (k + 1), hQs k]
    push_cast
    rw [show ν + ((k : ℂ) + 1) = ν + k + 1 by ring]
    field_simp
    ring
  · -- `a_{n+1}f_{n+1}/f_n = σ(z/(2(ν+n−1)))·g(ν+n)/g(ν+n−1)`
    rw [← tendsto_add_atTop_iff_nat 1]
    have h1 := ((tendsto_inv_nat_add (ν - 1)).const_mul (σ * (z / 2))).mul (hr.comp (tendsto_add_atTop_nat 1))
    rw [mul_zero] at h1
    refine h1.congr fun n => ?_
    have h2 := hνk n
    have h3 := hνk1 n
    have h4 := hQne (n + 1)
    simp only [Function.comp]
    rw [ha, hQs (n + 1), show ν - 1 + (n : ℂ) + 1 = ν + n by ring,
      show ν - 1 + ((n + 1 + 1 : ℕ) : ℂ) = ν - 1 + ((n + 1 : ℕ) : ℂ) + 1 by push_cast; ring]
    push_cast
    rw [show ν + ((n : ℂ) + 1) = ν + n + 1 by ring]
    field_simp
    ring
  · filter_upwards [eventually_ge_atTop (N + 1)] with M hM
    exact tailw_contract (fun n hn => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      exact hN m (by omega)) fun n hn => by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        exact hb m
  · filter_upwards [eventually_ge_atTop 1] with n hn u hu h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hb] at h
    rw [show u = -1 by linear_combination h, norm_neg, norm_one] at hu
    norm_num at hu

end Rec

/-- A continued fraction with `b₀ = 0` and all `aₙ = 0` converges to `0`. -/
theorem cfConverges_zero {a b : ℕ → ℂ} (hb0 : b 0 = 0) (ha : ∀ n, a (n + 1) = 0) : CfConverges a b 0 := by
  have h : ∀ n, cfw a b n 0 = 0 := fun n => by
    induction n with
    | zero => rw [cfw, hb0, add_zero]
    | succ n ih => rw [cfw, ha, zero_div, ih]
  exact tendsto_const_nhds.congr fun n => (h n).symm

/-! ### 10.10.1 -/

/-- Partial numerators of 10.10.1: `a₁ = 1`, `aₙ = −1` (`n ≥ 2`). -/
def besselKA (n : ℕ) : ℂ := if n = 0 then 0 else if n = 1 then 1 else -1

/-- Partial denominators of 10.10.1: `b₀ = 0`, `bₙ = 2(ν + n − 1) z⁻¹`. -/
noncomputable def besselKB (ν z : ℂ) (n : ℕ) : ℂ := if n = 0 then 0 else 2 * (ν + n - 1) / z

theorem besselKB_succ (ν z : ℂ) (n : ℕ) : besselKB ν z (n + 1) = 2 * (ν + n) / z := by
  rw [besselKB, ite_eq_right n.succ_ne_zero]; push_cast; ring

/-- **DLMF 10.10.1**: `J_ν(z)/J_{ν−1}(z) = 1/(2νz⁻¹ − 1/(2(ν+1)z⁻¹ − 1/(2(ν+2)z⁻¹ − ⋯)))`, `z ≠ 0`, `J_{ν−1}(z) ≠ 0`. -/
theorem dlmf_10_10_1 {ν z : ℂ} (hz : z ≠ 0) (hJ : besselJ (ν - 1) z ≠ 0) :
    CfConverges besselKA (besselKB ν z) (besselJ ν z / besselJ (ν - 1) z) := by
  obtain ⟨h1, h2⟩ := tendsto_besselJ_ratio (ν - 1) hz
  exact cfConverges_rec_one (g := fun μ => besselJ μ z) (σ := -1) (by simp) hz
    (fun μ => by linear_combination besselJ_rec μ hz) hJ h1 h2 (by simp [besselKA])
    (fun n => by simp [besselKA]) (by simp [besselKB]) (besselKB_succ ν z)

/-! ### 10.10.2 -/

/-- Partial numerators of 10.10.2: `a₁ = ½z/ν`, `aₙ = −¼z²/((ν + n − 2)(ν + n − 1))` (`n ≥ 2`). -/
noncomputable def besselSA (ν z : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else if n = 1 then 1 / 2 * z / ν else -(1 / 4 * z ^ 2 / ((ν + n - 2) * (ν + n - 1)))

/-- Partial denominators of 10.10.2: `b₀ = 0`, `bₙ = 1`. -/
def besselSB (n : ℕ) : ℂ := if n = 0 then 0 else 1

theorem besselSA_add_two (ν z : ℂ) (n : ℕ) :
    besselSA ν z (n + 2) = -1 * (1 / 4 * z ^ 2 / ((ν + n) * (ν + n + 1))) := by
  rw [besselSA, ite_eq_right (by omega), ite_eq_right (by omega), neg_one_mul]; push_cast
  rw [show ν + ((n : ℂ) + 2) - 2 = ν + n by ring, show ν + ((n : ℂ) + 2) - 1 = ν + n + 1 by ring]

/-- **DLMF 10.10.2**: `J_ν(z)/J_{ν−1}(z) = (½z/ν)/(1 − (¼z²/(ν(ν+1)))/(1 − (¼z²/((ν+1)(ν+2)))/(1 − ⋯)))`,
`ν ≠ 0, −1, −2, …`, `J_{ν−1}(z) ≠ 0`. -/
theorem dlmf_10_10_2 {ν z : ℂ} (hν : ∀ m : ℕ, ν ≠ -m) (hJ : besselJ (ν - 1) z ≠ 0) :
    CfConverges (besselSA ν z) besselSB (besselJ ν z / besselJ (ν - 1) z) := by
  by_cases hz : z = 0
  · subst hz
    have h0 : ν ≠ 0 := by simpa using hν 0
    rw [besselJ_eq_mul_besselE ν, mul_zero, zero_cpow h0, zero_mul, zero_div]
    refine cfConverges_zero (by simp [besselSB]) fun n => ?_
    rcases n with _ | n
    · simp [besselSA]
    · rw [besselSA_add_two]; simp
  obtain ⟨h1, h2⟩ := tendsto_besselJ_ratio (ν - 1) hz
  exact cfConverges_rec_two (g := fun μ => besselJ μ z) (σ := -1) (by simp) hz
    (fun μ => by linear_combination besselJ_rec μ hz) hJ h1 h2 hν (by simp [besselSA])
    (besselSA_add_two ν z) (by simp [besselSB]) (fun n => by simp [besselSB])

end Azurite.DLMF
