/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CD
public import Azurite.Texts.DLMF.Chapter10.Section20Env
public import Azurite.Texts.DLMF.Chapter10.Section20YConst

@[expose] public section

/-!
# The derivatives `J_ν′(νz)`, `Y_ν′(νz)`: DLMF 10.20.7–10.20.8

`ν u′(z) = −(W′ + χW)/(z q^{1/2})` for `u = J_ν(ν·)` (`liouville_deriv`). With the §2.8 solutions
of order `n + 1`, `χW + W′ = 𝒜(x)(∑_{k<n} C_kν^{−2k} + E_nν^{−2n}) + ν^{2/3}𝒜′(x)∑_{k≤n} D_kν^{−2k}`
up to the error terms (`sum_identity_C`, `sum_identity_D`). The results are stated with the
derivative envelopes of §2.8 (2.8.22): the remainder is `O(ν^{−2n})` relative to `ν^{−2/3}env Ai′`.
-/

open Filter Topology Set Finset
open scoped Real

namespace Azurite.DLMF

/-- `∑_{k<n} C_k ν^{−2k}`. -/
noncomputable def sumC (ν : ℝ) (n : ℕ) (ζ : ℝ) : ℝ := ∑ k ∈ range n, unifCc k ζ / ν ^ (2 * k)

/-- `∑_{k<n} D_k ν^{−2k}`. -/
noncomputable def sumD (ν : ℝ) (n : ℕ) (ζ : ℝ) : ℝ := ∑ k ∈ range n, unifDc k ζ / ν ^ (2 * k)

theorem nu_four_thirds {ν : ℝ} (hν : 0 < ν) : ν ^ (4 / 3 : ℝ) * ν ^ (2 / 3 : ℝ) = ν ^ 2 := by
  rw [← Real.rpow_add hν, ← Real.rpow_natCast]; norm_num

/-- The `Ai` coefficient: `χ𝒜 + 𝒜′ + ν^{4/3}ζ𝓑 = ∑_{k<n} C_kν^{−2k} + E_nν^{−2n}`. -/
theorem sum_identity_C {ν : ℝ} (hν : 0 < ν) (n : ℕ) (ζ : ℝ) :
    unifChi ζ * sumA unifAc ν (n + 1) ζ + sumA (fun s => deriv (unifAc s)) ν (n + 1) ζ +
      ν ^ (4 / 3 : ℝ) * ζ * sumB unifBc ν (n + 1) ζ =
      sumC ν n ζ + unifEc n ζ / ν ^ (2 * n) := by
  have h43 : 0 < ν ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hν _
  induction n with
  | zero => simp [sumA, sumB, sumC, unifEc]; ring
  | succ n ih =>
    have eA : ∀ (A : ℕ → ℝ → ℝ), sumA A ν (n + 1 + 1) ζ =
        sumA A ν (n + 1) ζ + A (n + 1) ζ / ν ^ (2 * (n + 1)) := fun A => by
      simp only [sumA, sum_range_succ]
    have eB : sumB unifBc ν (n + 1 + 1) ζ =
        sumB unifBc ν (n + 1) ζ + unifBc n ζ / (ν ^ (2 * n) * ν ^ (4 / 3 : ℝ)) := by
      simp only [sumB, show n + 1 + 1 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega,
        sum_range_succ]
    rw [eA, eA, eB, sumC, sum_range_succ, ← sumC]
    have hp : 0 < ν ^ (2 * n) := pow_pos hν _
    have hp1 : 0 < ν ^ (2 * (n + 1)) := pow_pos hν _
    have key : unifChi ζ * sumA unifAc ν (n + 1) ζ + sumA (fun s => deriv (unifAc s)) ν (n + 1) ζ +
        ν ^ (4 / 3 : ℝ) * ζ * sumB unifBc ν (n + 1) ζ = sumC ν n ζ + unifEc n ζ / ν ^ (2 * n) := ih
    simp only [unifCc, unifEc] at key ⊢
    field_simp
    field_simp at key
    linear_combination ν ^ (2 * (n + 1)) * key

/-- The `Ai′` coefficient: `χ𝓑 + ν^{2/3}𝒜 + 𝓑′ = ν^{2/3}∑_{k≤n} D_kν^{−2k}`. -/
theorem sum_identity_D {ν : ℝ} (hν : 0 < ν) (n : ℕ) (ζ : ℝ) :
    unifChi ζ * sumB unifBc ν (n + 1) ζ + ν ^ (2 / 3 : ℝ) * sumA unifAc ν (n + 1) ζ +
      sumB (fun s => deriv (unifBc s)) ν (n + 1) ζ = ν ^ (2 / 3 : ℝ) * sumD ν (n + 1) ζ := by
  have h23 : 0 < ν ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hν _
  have h43 : 0 < ν ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hν _
  have hk := nu_four_thirds hν
  induction n with
  | zero => simp [sumA, sumB, sumD, unifDc]
  | succ n ih =>
    have eA : sumA unifAc ν (n + 1 + 1) ζ =
        sumA unifAc ν (n + 1) ζ + unifAc (n + 1) ζ / ν ^ (2 * (n + 1)) := by
      simp only [sumA, sum_range_succ]
    have eB : ∀ B : ℕ → ℝ → ℝ, sumB B ν (n + 1 + 1) ζ =
        sumB B ν (n + 1) ζ + B n ζ / (ν ^ (2 * n) * ν ^ (4 / 3 : ℝ)) := fun B => by
      simp only [sumB, show n + 1 + 1 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega,
        sum_range_succ]
    rw [eA, eB, eB, sumD, sum_range_succ, ← sumD]
    simp only [unifDc]
    have hp : 0 < ν ^ (2 * n) := pow_pos hν _
    have hden : 1 / (ν ^ (2 * n) * ν ^ (4 / 3 : ℝ)) = ν ^ (2 / 3 : ℝ) / ν ^ (2 * (n + 1)) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add, ← hk]
      field_simp
    linear_combination ih + (unifChi ζ * unifBc n ζ + deriv (unifBc n) ζ) * hden

/-! ### The Liouville transformation for derivatives -/

/-- `W′ + χW = −z q^{1/2} u′(z)`. -/
theorem liouville_deriv (u u' : ℝ → ℝ) (ζ : ℝ) :
    liouvilleWd u u' ζ + unifChi ζ * liouvilleW u ζ =
      -(unifZOf ζ * unifQ ζ ^ (1 / 2 : ℝ) * u' (unifZOf ζ)) := by
  have hq := unifQ_pos ζ
  have e1 : unifQ ζ ^ (-(1 / 2 : ℝ) - 1) = unifQ ζ ^ (-(1 / 2 : ℝ)) / unifQ ζ := by
    rw [Real.rpow_sub hq, Real.rpow_one]
  have e2 : unifQ ζ ^ (-(1 / 2 : ℝ)) * unifQ ζ = unifQ ζ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add_one hq.ne']; norm_num
  simp only [liouvilleWd, liouvilleW, unifChi, e1]
  field_simp
  linear_combination (-(unifZOf ζ * u' (unifZOf ζ)) * 2 * unifQ ζ) * e2

/-! ### The common estimate -/

/-- From the §2.8 expansions of `W`, `W′` of order `n + 1` (Airy pair `F`, `F′` at
`x = ν^{2/3}ζ`, envelopes `e_F`, `e_D`), `(1 + δ)(W′ + χW)` is
`F(x)∑_{k<n}C_kν^{−2k} + ν^{2/3}F′(x)∑_{k<n}D_kν^{−2k}` up to `K ν^{2/3}ν^{−2n}e_D(x)`. -/
theorem deriv_core {n : ℕ} {ν ζ Fx Fdx eF eD V V' δ C₀ KA Ke Kχ KE KDn SC SD : ℝ}
    (hν : 1 ≤ ν) (hC₀ : 0 ≤ C₀) (hKA : 0 ≤ KA) (hKχ : 0 ≤ Kχ) (hKE : 0 ≤ KE) (hSC : 0 ≤ SC)
    (hFx : |Fx| * (1 + √|ν ^ (2 / 3 : ℝ) * ζ|) ≤ KA * eD) (hFd : |Fdx| ≤ eD)
    (heF : 0 ≤ eF) (he : eF ≤ Ke * eD)
    (hb : |V - (Fx * sumA unifAc ν (n + 1) ζ + Fdx * sumB unifBc ν (n + 1) ζ)| ≤
      C₀ / ν ^ (2 * (n + 1) - 1) * eF)
    (hd : |V' - (Fx * (sumA (fun s => deriv (unifAc s)) ν (n + 1) ζ +
        ν ^ (4 / 3 : ℝ) * ζ * sumB unifBc ν (n + 1) ζ) +
        Fdx * (ν ^ (2 / 3 : ℝ) * sumA unifAc ν (n + 1) ζ +
          sumB (fun s => deriv (unifBc s)) ν (n + 1) ζ))| ≤
      C₀ * ν ^ (2 / 3 : ℝ) / ν ^ (2 * (n + 1) - 1) * eD)
    (hδ : |δ| ≤ C₀ / ν ^ (2 * (n + 1) - 1)) (hδ1 : |δ| ≤ 1)
    (hC : |sumC ν n ζ| ≤ SC * (1 + √|ζ|)) (hD : |sumD ν n ζ| ≤ SD) (hE : |unifEc n ζ| ≤ KE)
    (hDn : |unifDc n ζ| ≤ KDn) (hχ : |unifChi ζ| ≤ Kχ) :
    |(1 + δ) * (V' + unifChi ζ * V) - (Fx * sumC ν n ζ + ν ^ (2 / 3 : ℝ) * Fdx * sumD ν n ζ)| ≤
      (2 * (KA * KE + KDn + C₀ + Kχ * C₀ * Ke) + C₀ * SC * KA + C₀ * SD) *
        (ν ^ (2 / 3 : ℝ) / ν ^ (2 * n)) * eD := by
  have hν0 : 0 < ν := by linarith
  have h23 : 1 ≤ ν ^ (2 / 3 : ℝ) := Real.one_le_rpow hν (by norm_num)
  have hp : 0 < ν ^ (2 * n) := pow_pos hν0 _
  have hN : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  rw [hN] at hb hd hδ
  have hpow : ν ^ (2 * n + 1) = ν ^ (2 * n) * ν := pow_succ _ _
  set t := ν ^ (2 / 3 : ℝ) / ν ^ (2 * n)
  have ht0 : 0 ≤ t := by positivity
  have h1t : 1 / ν ^ (2 * n + 1) ≤ t := by
    rw [hpow, div_le_div_iff₀ (by positivity) hp]
    have a : ν ^ (2 * n) ≤ ν ^ (2 * n) * ν := le_mul_of_one_le_right hp.le hν
    have b : ν ^ (2 * n) * ν ≤ ν ^ (2 / 3 : ℝ) * (ν ^ (2 * n) * ν) :=
      le_mul_of_one_le_left (by positivity) h23
    linarith
  have h1t' : 1 / ν ^ (2 * n) ≤ t := div_le_div_of_nonneg_right h23 hp.le
  have hD0 : 0 ≤ eD := (abs_nonneg _).trans hFd
  have hFx' : |Fx| ≤ KA * eD :=
    le_trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith [Real.sqrt_nonneg |ν ^ (2 / 3 : ℝ) * ζ|])) hFx
  -- the exact expansion
  set e1 := V - (Fx * sumA unifAc ν (n + 1) ζ + Fdx * sumB unifBc ν (n + 1) ζ)
  set e2 := V' - (Fx * (sumA (fun s => deriv (unifAc s)) ν (n + 1) ζ +
        ν ^ (4 / 3 : ℝ) * ζ * sumB unifBc ν (n + 1) ζ) +
        Fdx * (ν ^ (2 / 3 : ℝ) * sumA unifAc ν (n + 1) ζ +
          sumB (fun s => deriv (unifBc s)) ν (n + 1) ζ))
  have iC := sum_identity_C hν0 n ζ
  have iD := sum_identity_D hν0 n ζ
  have hDs : sumD ν (n + 1) ζ = sumD ν n ζ + unifDc n ζ / ν ^ (2 * n) := by
    simp only [sumD, sum_range_succ]
  set R0 := Fx * (unifEc n ζ / ν ^ (2 * n)) + ν ^ (2 / 3 : ℝ) * Fdx * (unifDc n ζ / ν ^ (2 * n))
  set err := e2 + unifChi ζ * e1
  have hid : (1 + δ) * (V' + unifChi ζ * V) - (Fx * sumC ν n ζ + ν ^ (2 / 3 : ℝ) * Fdx * sumD ν n ζ) =
      (1 + δ) * (R0 + err) + δ * (Fx * sumC ν n ζ + ν ^ (2 / 3 : ℝ) * Fdx * sumD ν n ζ) := by
    simp only [R0, err, e1, e2]
    rw [hDs] at iD
    linear_combination (1 + δ) * (Fx * iC + Fdx * iD)
  rw [hid]
  -- the pieces
  have bR0 : |R0| ≤ (KA * KE + KDn) * t * eD := by
    have a1 : |Fx * (unifEc n ζ / ν ^ (2 * n))| ≤ KA * KE * t * eD := by
      rw [abs_mul, abs_div, abs_of_pos hp]
      calc |Fx| * (|unifEc n ζ| / ν ^ (2 * n)) ≤ (KA * eD) * (KE * (1 / ν ^ (2 * n))) := by
            gcongr; rw [mul_one_div]; exact div_le_div_of_nonneg_right hE hp.le
        _ ≤ (KA * eD) * (KE * t) := by gcongr
        _ = _ := by ring
    have a2 : |ν ^ (2 / 3 : ℝ) * Fdx * (unifDc n ζ / ν ^ (2 * n))| ≤ KDn * t * eD := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos hp, abs_of_pos (by positivity)]
      calc ν ^ (2 / 3 : ℝ) * |Fdx| * (|unifDc n ζ| / ν ^ (2 * n))
          ≤ ν ^ (2 / 3 : ℝ) * eD * (KDn / ν ^ (2 * n)) := by gcongr
        _ = _ := by simp only [t]; ring
    calc |R0| ≤ _ := abs_add_le _ _
      _ ≤ KA * KE * t * eD + KDn * t * eD := add_le_add a1 a2
      _ = _ := by ring
  have berr : |err| ≤ (C₀ + Kχ * C₀ * Ke) * t * eD := by
    have a1 : |e2| ≤ C₀ * t * eD := by
      refine hd.trans ?_
      have : C₀ * ν ^ (2 / 3 : ℝ) / ν ^ (2 * n + 1) ≤ C₀ * t := by
        rw [hpow]; simp only [t]
        rw [div_le_iff₀ (by positivity)]
        field_simp
        nlinarith [mul_nonneg hC₀ (Real.rpow_nonneg hν0.le (2 / 3 : ℝ))]
      exact mul_le_mul_of_nonneg_right this hD0
    have a2 : |unifChi ζ * e1| ≤ Kχ * C₀ * Ke * t * eD := by
      rw [abs_mul]
      calc |unifChi ζ| * |e1| ≤ Kχ * (C₀ / ν ^ (2 * n + 1) * eF) :=
            mul_le_mul hχ hb (abs_nonneg _) hKχ
        _ ≤ Kχ * (C₀ * t * (Ke * eD)) := by
            gcongr
            rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h1t hC₀
        _ = _ := by ring
    calc |err| ≤ _ := abs_add_le _ _
      _ ≤ C₀ * t * eD + Kχ * C₀ * Ke * t * eD := add_le_add a1 a2
      _ = _ := by ring
  have bδ : |δ * (Fx * sumC ν n ζ + ν ^ (2 / 3 : ℝ) * Fdx * sumD ν n ζ)| ≤
      (C₀ * SC * KA + C₀ * SD) * t * eD := by
    have hζx : 1 + √|ζ| ≤ 1 + √|ν ^ (2 / 3 : ℝ) * ζ| := by
      have : |ζ| ≤ |ν ^ (2 / 3 : ℝ) * ζ| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ν ^ (2 / 3 : ℝ))]
        exact le_mul_of_one_le_left (abs_nonneg _) h23
      linarith [Real.sqrt_le_sqrt this]
    have hδt : |δ| ≤ C₀ * (1 / ν ^ (2 * n)) := by
      refine hδ.trans ?_
      rw [hpow, mul_one_div]
      exact div_le_div_of_nonneg_left hC₀ hp (le_mul_of_one_le_right hp.le hν)
    have a1 : |Fx * sumC ν n ζ| ≤ SC * KA * eD := by
      rw [abs_mul]
      calc |Fx| * |sumC ν n ζ| ≤ |Fx| * (SC * (1 + √|ν ^ (2 / 3 : ℝ) * ζ|)) :=
            mul_le_mul_of_nonneg_left (hC.trans (mul_le_mul_of_nonneg_left hζx hSC)) (abs_nonneg _)
        _ = SC * (|Fx| * (1 + √|ν ^ (2 / 3 : ℝ) * ζ|)) := by ring
        _ ≤ SC * (KA * eD) := mul_le_mul_of_nonneg_left hFx hSC
        _ = _ := by ring
    have a2 : |ν ^ (2 / 3 : ℝ) * Fdx * sumD ν n ζ| ≤ ν ^ (2 / 3 : ℝ) * SD * eD := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity)]
      calc ν ^ (2 / 3 : ℝ) * |Fdx| * |sumD ν n ζ| ≤ ν ^ (2 / 3 : ℝ) * eD * SD := by gcongr
        _ = _ := by ring
    rw [abs_mul]
    calc |δ| * |Fx * sumC ν n ζ + ν ^ (2 / 3 : ℝ) * Fdx * sumD ν n ζ|
        ≤ (C₀ * (1 / ν ^ (2 * n))) * (SC * KA * eD + ν ^ (2 / 3 : ℝ) * SD * eD) :=
          mul_le_mul hδt ((abs_add_le _ _).trans (add_le_add a1 a2)) (abs_nonneg _) (by positivity)
      _ ≤ (C₀ * t) * (SC * KA * eD) + (C₀ * t) * (SD * eD) := by
          have e3 : C₀ * (1 / ν ^ (2 * n)) * (ν ^ (2 / 3 : ℝ) * SD * eD) = C₀ * t * (SD * eD) := by
            simp only [t]; ring
          rw [mul_add, e3]
          gcongr
      _ = _ := by ring
  have h1δ : |1 + δ| ≤ 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  calc |(1 + δ) * (R0 + err) + δ * (Fx * sumC ν n ζ + ν ^ (2 / 3 : ℝ) * Fdx * sumD ν n ζ)|
      ≤ |1 + δ| * (|R0| + |err|) + |δ * (Fx * sumC ν n ζ + ν ^ (2 / 3 : ℝ) * Fdx * sumD ν n ζ)| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        gcongr
        exact abs_add_le _ _
    _ ≤ 2 * ((KA * KE + KDn) * t * eD + (C₀ + Kχ * C₀ * Ke) * t * eD) +
          (C₀ * SC * KA + C₀ * SD) * t * eD := by
        gcongr
    _ = _ := by ring

theorem abs_sumC_le {KC : ℕ → ℝ} (hKC : ∀ k ζ, |unifCc k ζ| ≤ KC k * (1 + √|ζ|)) {ν : ℝ}
    (hν : 1 ≤ ν) (n : ℕ) (ζ : ℝ) : |sumC ν n ζ| ≤ (∑ k ∈ range n, KC k) * (1 + √|ζ|) := by
  have hν0 : 0 < ν := by linarith
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_div, abs_of_pos (pow_pos hν0 _)]
  exact (div_le_self (abs_nonneg _) (one_le_pow₀ hν)).trans (hKC k ζ)

theorem abs_sumD_le {KD : ℕ → ℝ} (hKD : ∀ k ζ, |unifDc k ζ| ≤ KD k) {ν : ℝ}
    (hν : 1 ≤ ν) (n : ℕ) (ζ : ℝ) : |sumD ν n ζ| ≤ ∑ k ∈ range n, KD k := by
  have hν0 : 0 < ν := by linarith
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_div, abs_of_pos (pow_pos hν0 _)]
  exact (div_le_self (abs_nonneg _) (one_le_pow₀ hν)).trans (hKD k ζ)

theorem nonneg_of_abs_le {f : ℝ → ℝ} {K : ℝ} (h : ∀ ζ, |f ζ| ≤ K) : 0 ≤ K :=
  (abs_nonneg _).trans (h 0)

/-- **DLMF 10.20.7** (all `z > 0`, prefactor `(2/z)((1 − z²)/(4ζ))^{1/4} = (√2/z)q^{−1/2}`):
`J_ν′(νz) = −(√2/z)q^{−1/2}(Ai(ν^{2/3}ζ)ν^{−4/3}∑_{k<n}C_kν^{−2k} + Ai′(ν^{2/3}ζ)ν^{−2/3}∑_{k<n}D_kν^{−2k})
+ O(ν^{−2n})·(√2/z)q^{−1/2}ν^{−2/3}env Ai′(ν^{2/3}ζ)`, uniformly for `z > 0`. -/
theorem dlmf_10_20_7_q (n : ℕ) : ∃ C ν₀ : ℝ, 1 ≤ ν₀ ∧ ∀ ν ≥ ν₀, ∀ z : ℝ, 0 < z →
    |besselJrD ν (ν * z) + √2 / z * unifQ (unifZeta z) ^ (-(1 / 2 : ℝ)) *
      (Airy.Ai (ν ^ (2 / 3 : ℝ) * unifZeta z) * ν ^ (-(4 / 3 : ℝ)) * sumC ν n (unifZeta z) +
        Airy.AiD (ν ^ (2 / 3 : ℝ) * unifZeta z) * ν ^ (-(2 / 3 : ℝ)) * sumD ν n (unifZeta z))| ≤
      C / ν ^ (2 * n) * (√2 / z * unifQ (unifZeta z) ^ (-(1 / 2 : ℝ)) * ν ^ (-(2 / 3 : ℝ)) *
        envAiD (ν ^ (2 / 3 : ℝ) * unifZeta z)) := by
  obtain ⟨C₀, ν₀, hC₀, hν₀, hJ⟩ := besselWJ_eq (n := n + 1) (by omega)
  obtain ⟨Kχ, hKχ⟩ := unifChi_bound
  obtain ⟨Ke, hKe⟩ := eAi_envD
  obtain ⟨KA, hKA⟩ := airyAi_envD
  obtain ⟨KE, hKE⟩ := unifEc_bound n
  obtain ⟨KDn, hKDn⟩ := unifDc_bound n
  choose KC hKC using unifCc_bound
  choose KD hKD using unifDc_bound
  have hKA0 : 0 ≤ KA := by
    have h := hKA 0
    have h0 : 0 ≤ |Airy.Ai 0| * (1 + √|(0 : ℝ)|) := by positivity
    by_contra hk; push Not at hk
    have := mul_neg_of_neg_of_pos hk (envAiD_pos 0); linarith
  have hSC : 0 ≤ ∑ k ∈ range n, KC k := sum_nonneg fun k _ => by
    have := hKC k 0
    rw [abs_zero, Real.sqrt_zero, add_zero, mul_one] at this
    linarith [abs_nonneg (unifCc k 0)]
  set K := 2 * (KA * KE + KDn + C₀ + Kχ * C₀ * Ke) + C₀ * (∑ k ∈ range n, KC k) * KA +
    C₀ * (∑ k ∈ range n, KD k)
  refine ⟨K, max ν₀ (C₀ + 1), le_max_of_le_left hν₀, fun ν hν z hz => ?_⟩
  have hν1 : 1 ≤ ν := hν₀.trans ((le_max_left _ _).trans hν)
  have hν0 : 0 < ν := by linarith
  obtain ⟨W, W', δ, hδ, hWJ, hWb, hWd, hWdb⟩ := hJ ν ((le_max_left _ _).trans hν)
  set ζ := unifZeta z
  have hδ1 : |δ| ≤ 1 := by
    refine hδ.trans ?_
    rw [div_le_one (pow_pos hν0 _)]
    have : C₀ + 1 ≤ ν := (le_max_right _ _).trans hν
    calc C₀ ≤ ν := by linarith
      _ ≤ ν ^ (2 * (n + 1) - 1) := le_self_pow₀ hν1 (by omega)
  have core := deriv_core (n := n) (ζ := ζ) (V := W ζ) (V' := W' ζ) hν1 hC₀ hKA0
    (nonneg_of_abs_le hKχ) (nonneg_of_abs_le hKE) hSC (hKA _)
    (abs_AiD_le_envAiD _) (eAi_pos _).le (hKe _) (hWb ζ) (hWdb ζ) hδ hδ1
    (abs_sumC_le hKC hν1 n ζ) (abs_sumD_le hKD hν1 n ζ) (hKE ζ) (hKDn ζ) (hKχ ζ)
  -- `J′` from `W_J`
  have hzz : unifZOf ζ = z := unifZOf_unifZeta hz
  have hq := unifQ_pos ζ
  have hderiv : besselWJd ν ζ = √2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δ) * W' ζ := by
    have h1 := (besselWJ_ode hν0 ζ).1
    have hf : besselWJ ν = fun x => √2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δ) * W x := funext hWJ
    rw [hf] at h1
    exact h1.unique ((hWd ζ).const_mul _)
  have hL := liouville_deriv (besselJs ν) (besselJsd ν) ζ
  rw [← besselWJ, ← besselWJd, hderiv, hWJ, hzz, besselJsd_eq hν0 hz] at hL
  have hq2 : unifQ ζ ^ (-(1 / 2 : ℝ)) * unifQ ζ ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hq]; norm_num
  have hν3 : ν ^ (-(1 / 3 : ℝ)) = ν ^ (-(4 / 3 : ℝ)) * ν := by
    rw [← Real.rpow_add_one hν0.ne']; norm_num
  have hν23 : ν ^ (-(2 / 3 : ℝ)) = ν ^ (-(4 / 3 : ℝ)) * ν ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hν0]; norm_num
  have h43 : 0 < ν ^ (-(4 / 3 : ℝ)) := Real.rpow_pos_of_pos hν0 _
  have hJ' : besselJrD ν (ν * z) = -(√2 / z * unifQ ζ ^ (-(1 / 2 : ℝ)) * ν ^ (-(4 / 3 : ℝ)) *
      ((1 + δ) * (W' ζ + unifChi ζ * W ζ))) := by
    have hzν : z * ν ≠ 0 := by positivity
    have hq12 : 0 < unifQ ζ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hq _
    field_simp
    rw [hν3] at hL
    have e1 : ν * ν⁻¹ = 1 := mul_inv_cancel₀ hν0.ne'
    set X := W' ζ + unifChi ζ * W ζ
    have hL' : √2 * (ν ^ (-(4 / 3 : ℝ)) * ν) * (1 + δ) * X =
        -(z * unifQ ζ ^ (1 / 2 : ℝ) * (ν * besselJrD ν (ν * z))) := by
      rw [← hL]; simp only [X]; ring
    linear_combination (ν⁻¹ * unifQ ζ ^ (-(1 / 2 : ℝ))) * hL' -
      (√2 * unifQ ζ ^ (-(1 / 2 : ℝ)) * ν ^ (-(4 / 3 : ℝ)) * (1 + δ) * X +
        z * besselJrD ν (ν * z) * (unifQ ζ ^ (-(1 / 2 : ℝ)) * unifQ ζ ^ (1 / 2 : ℝ))) * e1 -
      z * besselJrD ν (ν * z) * hq2
  rw [hJ', hν23]
  set P := √2 / z * unifQ ζ ^ (-(1 / 2 : ℝ)) * ν ^ (-(4 / 3 : ℝ))
  have hP : 0 < P := by positivity
  have e : -(P * ((1 + δ) * (W' ζ + unifChi ζ * W ζ))) +
      √2 / z * unifQ ζ ^ (-(1 / 2 : ℝ)) * (Airy.Ai (ν ^ (2 / 3 : ℝ) * ζ) * ν ^ (-(4 / 3 : ℝ)) *
        sumC ν n ζ + Airy.AiD (ν ^ (2 / 3 : ℝ) * ζ) * (ν ^ (-(4 / 3 : ℝ)) * ν ^ (2 / 3 : ℝ)) *
          sumD ν n ζ) =
      -(P * ((1 + δ) * (W' ζ + unifChi ζ * W ζ) - (Airy.Ai (ν ^ (2 / 3 : ℝ) * ζ) * sumC ν n ζ +
        ν ^ (2 / 3 : ℝ) * Airy.AiD (ν ^ (2 / 3 : ℝ) * ζ) * sumD ν n ζ))) := by
    simp only [P]; ring
  rw [e, abs_neg, abs_mul, abs_of_pos hP]
  calc P * |(1 + δ) * (W' ζ + unifChi ζ * W ζ) - (Airy.Ai (ν ^ (2 / 3 : ℝ) * ζ) * sumC ν n ζ +
        ν ^ (2 / 3 : ℝ) * Airy.AiD (ν ^ (2 / 3 : ℝ) * ζ) * sumD ν n ζ)|
      ≤ P * (K * (ν ^ (2 / 3 : ℝ) / ν ^ (2 * n)) * envAiD (ν ^ (2 / 3 : ℝ) * ζ)) :=
        mul_le_mul_of_nonneg_left core hP.le
    _ = _ := by simp only [P, K]; field_simp

/-- **DLMF 10.20.8** (all `z > 0`): `Y_ν′(νz) = (√2/z)q^{−1/2}(Bi(ν^{2/3}ζ)ν^{−4/3}∑_{k<n}C_kν^{−2k} +
Bi′(ν^{2/3}ζ)ν^{−2/3}∑_{k<n}D_kν^{−2k}) + O(ν^{−2n})·(√2/z)q^{−1/2}ν^{−2/3}env Bi′(ν^{2/3}ζ)`. -/
theorem dlmf_10_20_8_q (n : ℕ) : ∃ C : ℝ, ∀ ν ≥ 1, ∀ z : ℝ, 0 < z →
    |besselYrD ν (ν * z) - √2 / z * unifQ (unifZeta z) ^ (-(1 / 2 : ℝ)) *
      (Airy.Bi (ν ^ (2 / 3 : ℝ) * unifZeta z) * ν ^ (-(4 / 3 : ℝ)) * sumC ν n (unifZeta z) +
        Airy.BiD (ν ^ (2 / 3 : ℝ) * unifZeta z) * ν ^ (-(2 / 3 : ℝ)) * sumD ν n (unifZeta z))| ≤
      C / ν ^ (2 * n) * (√2 / z * unifQ (unifZeta z) ^ (-(1 / 2 : ℝ)) * ν ^ (-(2 / 3 : ℝ)) *
        envBiD (ν ^ (2 / 3 : ℝ) * unifZeta z)) := by
  obtain ⟨C₀', hY⟩ := besselWY_eq (n := n + 1) (by omega)
  set C₀ := |C₀'|
  have hC₀ : 0 ≤ C₀ := abs_nonneg _
  obtain ⟨Kχ, hKχ⟩ := unifChi_bound
  obtain ⟨Ke, hKe⟩ := eBi_envD
  obtain ⟨KA, hKA⟩ := airyBi_envD
  obtain ⟨KE, hKE⟩ := unifEc_bound n
  obtain ⟨KDn, hKDn⟩ := unifDc_bound n
  choose KC hKC using unifCc_bound
  choose KD hKD using unifDc_bound
  have hKA0 : 0 ≤ KA := by
    have h := hKA 0
    have h0 : 0 ≤ |Airy.Bi 0| * (1 + √|(0 : ℝ)|) := by positivity
    by_contra hk; push Not at hk
    have := mul_neg_of_neg_of_pos hk (envBiD_pos 0); linarith
  have hSC : 0 ≤ ∑ k ∈ range n, KC k := sum_nonneg fun k _ => by
    have := hKC k 0
    rw [abs_zero, Real.sqrt_zero, add_zero, mul_one] at this
    linarith [abs_nonneg (unifCc k 0)]
  set K := 2 * (KA * KE + KDn + C₀ + Kχ * C₀ * Ke) + C₀ * (∑ k ∈ range n, KC k) * KA +
    C₀ * (∑ k ∈ range n, KD k)
  refine ⟨K, fun ν hν z hz => ?_⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨W, W', hWY, hWb, hWd, hWdb⟩ := hY ν hν
  set ζ := unifZeta z
  have hp : 0 < ν ^ (2 * (n + 1) - 1) := pow_pos hν0 _
  have hb' : ∀ x, |W x - (Airy.Bi (ν ^ (2 / 3 : ℝ) * x) * sumA unifAc ν (n + 1) x +
      Airy.BiD (ν ^ (2 / 3 : ℝ) * x) * sumB unifBc ν (n + 1) x)| ≤
      C₀ / ν ^ (2 * (n + 1) - 1) * eBi (ν ^ (2 / 3 : ℝ) * x) := fun x =>
    (hWb x).trans (by have := eBi_pos (ν ^ (2 / 3 : ℝ) * x); gcongr; exact le_abs_self _)
  have hd' : ∀ x, |W' x - (Airy.Bi (ν ^ (2 / 3 : ℝ) * x) *
      (sumA (fun s => deriv (unifAc s)) ν (n + 1) x + ν ^ (4 / 3 : ℝ) * x * sumB unifBc ν (n + 1) x) +
      Airy.BiD (ν ^ (2 / 3 : ℝ) * x) *
        (ν ^ (2 / 3 : ℝ) * sumA unifAc ν (n + 1) x + sumB (fun s => deriv (unifBc s)) ν (n + 1) x))| ≤
      C₀ * ν ^ (2 / 3 : ℝ) / ν ^ (2 * (n + 1) - 1) * envBiD (ν ^ (2 / 3 : ℝ) * x) := fun x =>
    (hWdb x).trans (by
      have := envBiD_nonneg (ν ^ (2 / 3 : ℝ) * x)
      have : 0 ≤ ν ^ (2 / 3 : ℝ) := by positivity
      gcongr; exact le_abs_self _)
  have core := deriv_core (n := n) (ζ := ζ) (V := W ζ) (V' := W' ζ) (δ := 0) hν hC₀ hKA0
    (nonneg_of_abs_le hKχ) (nonneg_of_abs_le hKE) hSC (hKA _)
    (abs_BiD_le_envBiD _) (eBi_pos _).le (hKe _) (hb' ζ) (hd' ζ) (by simp; positivity)
    (by simp) (abs_sumC_le hKC hν n ζ) (abs_sumD_le hKD hν n ζ) (hKE ζ) (hKDn ζ) (hKχ ζ)
  rw [add_zero, one_mul] at core
  have hzz : unifZOf ζ = z := unifZOf_unifZeta hz
  have hq := unifQ_pos ζ
  have hderiv : besselWYd ν ζ = -(√2 * ν ^ (-(1 / 3 : ℝ))) * W' ζ := by
    have h1 := (besselWY_ode hν0 ζ).1
    have hf : besselWY ν = fun x => -(√2 * ν ^ (-(1 / 3 : ℝ))) * W x := funext hWY
    rw [hf] at h1
    exact h1.unique ((hWd ζ).const_mul _)
  have hL := liouville_deriv (besselYs ν) (besselYsd ν) ζ
  rw [← besselWY, ← besselWYd, hderiv, hWY, hzz, besselYsd] at hL
  have hq2 : unifQ ζ ^ (-(1 / 2 : ℝ)) * unifQ ζ ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hq]; norm_num
  have hν3 : ν ^ (-(1 / 3 : ℝ)) = ν ^ (-(4 / 3 : ℝ)) * ν := by
    rw [← Real.rpow_add_one hν0.ne']; norm_num
  have hν23 : ν ^ (-(2 / 3 : ℝ)) = ν ^ (-(4 / 3 : ℝ)) * ν ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hν0]; norm_num
  have h43 : 0 < ν ^ (-(4 / 3 : ℝ)) := Real.rpow_pos_of_pos hν0 _
  have hY' : besselYrD ν (ν * z) = √2 / z * unifQ ζ ^ (-(1 / 2 : ℝ)) * ν ^ (-(4 / 3 : ℝ)) *
      (W' ζ + unifChi ζ * W ζ) := by
    have hzν : z * ν ≠ 0 := by positivity
    have hq12 : 0 < unifQ ζ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hq _
    field_simp
    rw [hν3] at hL
    have e1 : ν * ν⁻¹ = 1 := mul_inv_cancel₀ hν0.ne'
    set X := W' ζ + unifChi ζ * W ζ
    have hL' : -(√2 * (ν ^ (-(4 / 3 : ℝ)) * ν)) * X =
        -(z * unifQ ζ ^ (1 / 2 : ℝ) * (ν * besselYrD ν (ν * z))) := by
      rw [← hL]; simp only [X]; ring
    linear_combination (ν⁻¹ * unifQ ζ ^ (-(1 / 2 : ℝ))) * hL' +
      (√2 * unifQ ζ ^ (-(1 / 2 : ℝ)) * ν ^ (-(4 / 3 : ℝ)) * X -
        z * besselYrD ν (ν * z) * (unifQ ζ ^ (-(1 / 2 : ℝ)) * unifQ ζ ^ (1 / 2 : ℝ))) * e1 -
      z * besselYrD ν (ν * z) * hq2
  rw [hY', hν23]
  set P := √2 / z * unifQ ζ ^ (-(1 / 2 : ℝ)) * ν ^ (-(4 / 3 : ℝ))
  have hP : 0 < P := by positivity
  have e : P * (W' ζ + unifChi ζ * W ζ) -
      √2 / z * unifQ ζ ^ (-(1 / 2 : ℝ)) * (Airy.Bi (ν ^ (2 / 3 : ℝ) * ζ) * ν ^ (-(4 / 3 : ℝ)) *
        sumC ν n ζ + Airy.BiD (ν ^ (2 / 3 : ℝ) * ζ) * (ν ^ (-(4 / 3 : ℝ)) * ν ^ (2 / 3 : ℝ)) *
          sumD ν n ζ) =
      P * ((W' ζ + unifChi ζ * W ζ) - (Airy.Bi (ν ^ (2 / 3 : ℝ) * ζ) * sumC ν n ζ +
        ν ^ (2 / 3 : ℝ) * Airy.BiD (ν ^ (2 / 3 : ℝ) * ζ) * sumD ν n ζ)) := by
    simp only [P]; ring
  rw [e, abs_mul, abs_of_pos hP]
  calc P * |(W' ζ + unifChi ζ * W ζ) - (Airy.Bi (ν ^ (2 / 3 : ℝ) * ζ) * sumC ν n ζ +
        ν ^ (2 / 3 : ℝ) * Airy.BiD (ν ^ (2 / 3 : ℝ) * ζ) * sumD ν n ζ)|
      ≤ P * (K * (ν ^ (2 / 3 : ℝ) / ν ^ (2 * n)) * envBiD (ν ^ (2 / 3 : ℝ) * ζ)) :=
        mul_le_mul_of_nonneg_left core hP.le
    _ = _ := by simp only [P, K]; field_simp

end Azurite.DLMF
