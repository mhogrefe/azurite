/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20ValuesU
public import Azurite.Texts.DLMF.Chapter10.Section20Liouville

@[expose] public section

/-!
# DLMF 10.20.14: `A_k(0)`, `B_k(0)`

For `0 < z < 1` put `r = (1 − z²)^{1/2}`. By 10.20.2, `ζ = (3/2)^{2/3}r²G(r²)^{2/3}` with
`G(s) = ∑ sⁿ/(2n + 3)`, and the factors `(3/2)ʲ` of 10.20.10–10.20.11 cancel:
`A_k(ζ) = K(r)/(r^{6k}G(r²)^{2k})`, `K(r) = ∑_j v_jG(r²)^{2k−j}r^{3(2k−j)}U_{2k−j}(1/r)`, a power series
in `r` with rational coefficients. Truncating `G` at order `3k` changes `K` by `O(r^{6k+2})`; the
truncated `K` is a polynomial whose coefficients below `r^{6k}` vanish and whose `r^{6k}`
coefficient is `9^{−k}A_k(0)` (`vzKA_vals`, checked by the kernel). As `r → 0`, `ζ → 0` and the
`C^∞` function `A_k` tends to `A_k(0)`. The same for `B_k` with the extra factor
`ζ^{−1/2} = (3/2)^{−1/3}r^{−1}G^{−1/3}`.
-/

open Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-- `|xᵉ − yᵉ| ≤ e2ᵉ|x − y|` on `[0, 2]`. -/
theorem abs_pow_sub_pow_le' {x y : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2) (hy0 : 0 ≤ y) (hy : y ≤ 2)
    (e : ℕ) : |x ^ e - y ^ e| ≤ e * 2 ^ e * |x - y| := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hxe : |x ^ e| ≤ 2 ^ e := by
      rw [abs_of_nonneg (by positivity)]; exact pow_le_pow_left₀ hx0 hx e
    have h : x ^ (e + 1) - y ^ (e + 1) = x ^ e * (x - y) + y * (x ^ e - y ^ e) := by ring
    rw [h]
    have hy' : |y| ≤ 2 := by rw [abs_of_nonneg hy0]; exact hy
    calc |x ^ e * (x - y) + y * (x ^ e - y ^ e)| ≤ |x ^ e| * |x - y| + |y| * |x ^ e - y ^ e| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_); rw [abs_mul, abs_mul]
      _ ≤ 2 ^ e * |x - y| + 2 * (e * 2 ^ e * |x - y|) := by gcongr
      _ ≤ _ := by push_cast; rw [pow_succ]; nlinarith [abs_nonneg (x - y), pow_pos (two_pos (α := ℝ)) e]

theorem unifG_le_two {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) : unifG s ≤ 2 := by
  have habs : |s| < 1 := by rw [abs_of_nonneg hs0]; linarith
  have hgeo := hasSum_geometric_of_lt_one hs0 (by linarith : s < 1)
  have hle : ∀ n, unifGC n * s ^ n ≤ s ^ n := fun n => by
    have : unifGC n ≤ 1 := by
      have := unifGC_le n; rwa [Real.norm_eq_abs, abs_of_pos (by unfold unifGC; positivity)] at this
    exact mul_le_of_le_one_left (by positivity) this
  refine (hasSum_le hle (unifG_hasSum habs) hgeo).trans ?_
  rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

/-- The truncated `G` approximates `G` within `2s^{N+1}`, both in `[0, 2]`. -/
theorem vzG_approx {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (N : ℕ) :
    0 ≤ vzEval (vzG N) r ∧ vzEval (vzG N) r ≤ 2 ∧ 0 ≤ unifG (r ^ 2) ∧ unifG (r ^ 2) ≤ 2 ∧
      |unifG (r ^ 2) - vzEval (vzG N) r| ≤ 2 * r ^ (2 * N + 2) := by
  have hs0 : 0 ≤ r ^ 2 := by positivity
  have hs : r ^ 2 ≤ 1 / 2 := by nlinarith
  obtain ⟨t0, t1⟩ := unifG_tail hs0 hs N
  rw [← vzEval_gL] at t0 t1
  have hN0 : 0 ≤ vzEval (vzG N) r := by
    rw [vzEval_gL]; exact Finset.sum_nonneg fun n _ => by unfold unifGC; positivity
  have hG2 := unifG_le_two hs0 hs
  refine ⟨hN0, by linarith, by linarith, hG2, ?_⟩
  rw [abs_of_nonneg t0, show 2 * N + 2 = 2 * (N + 1) by ring, pow_mul]
  exact t1

/-! ### The parametrisation `r ↦ ζ` -/

/-- `ζ(r) = (3/2)^{2/3}r²G(r²)^{2/3}`. -/
noncomputable def zetaR (r : ℝ) : ℝ := (3 / 2 : ℝ) ^ (2 / 3 : ℝ) * r ^ 2 * unifG (r ^ 2) ^ (2 / 3 : ℝ)

theorem unifG_sq_pos {r : ℝ} (hr : |r| < 1) : 0 < unifG (r ^ 2) := by
  refine unifG_pos ?_
  rw [abs_of_nonneg (sq_nonneg r)]
  have := sq_abs r
  nlinarith [abs_nonneg r]

theorem zetaR_eq {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) :
    unifZeta (√(1 - r ^ 2)) = zetaR r ∧ unifZOf (zetaR r) = √(1 - r ^ 2) ∧ 0 < zetaR r := by
  have h1 : 0 < 1 - r ^ 2 := by nlinarith
  have hz0 : 0 < √(1 - r ^ 2) := Real.sqrt_pos.2 h1
  have hz2 : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt h1.le
  have he : unifZeta (√(1 - r ^ 2)) = zetaR r := by
    rw [unifZeta_eq_G hz0 (by rw [hz2]; nlinarith), hz2, show 1 - (1 - r ^ 2) = r ^ 2 by ring,
      zetaR]
  have hG := unifG_sq_pos (show |r| < 1 by rw [abs_of_pos hr0]; linarith)
  refine ⟨he, by rw [← he, unifZOf_unifZeta hz0], ?_⟩
  unfold zetaR; positivity

theorem tendsto_zetaR : Tendsto zetaR (𝓝[>] 0) (𝓝 0) := by
  have hG : ContinuousAt (fun r : ℝ => unifG (r ^ 2)) 0 :=
    (unifG_analyticAt (s := 0) (by simp)).continuousAt.comp_of_eq
      (continuous_pow 2).continuousAt (by simp)
  have hG0 : unifG ((0 : ℝ) ^ 2) ≠ 0 := by simp [unifG_zero]
  have h : ContinuousAt zetaR 0 := by
    unfold zetaR
    exact (continuousAt_const.mul (continuous_pow 2).continuousAt).mul
      (hG.rpow_const (p := 2 / 3) (Or.inl hG0))
  have h0 : zetaR 0 = 0 := by simp [zetaR]
  have := h.tendsto
  rw [h0] at this
  exact this.mono_left nhdsWithin_le_nhds

theorem tendsto_unifG_sq : Tendsto (fun r : ℝ => unifG (r ^ 2)) (𝓝[>] 0) (𝓝 (1 / 3)) := by
  have hG : ContinuousAt (fun r : ℝ => unifG (r ^ 2)) 0 :=
    (unifG_analyticAt (s := 0) (by simp)).continuousAt.comp_of_eq
      (continuous_pow 2).continuousAt (by simp)
  have := hG.tendsto
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, unifG_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- `r^{3m}U_m(1/r) = r̃U_m(r)` (`uRev`). -/
theorem debyeU_inv_eq {m : ℕ} (hm : (qTrim (uL m)).length = 3 * m + 1) {r : ℝ} (hr : r ≠ 0) :
    debyeU m r⁻¹ = vzEval (uRev m) r / r ^ (3 * m) := by
  rw [debyeU_eq_qEval, ← vzEval_qTrim]
  obtain ⟨a, p, hap⟩ : ∃ a p, qTrim (uL m) = a :: p := by
    cases h : qTrim (uL m) with
    | nil => rw [h] at hm; simp at hm
    | cons a p => exact ⟨a, p, rfl⟩
  rw [hap] at hm ⊢
  have hp : p.length = 3 * m := by simpa using hm
  rw [uRev, hap, ← vzEval_reverse a p hr, hp]
  field_simp

theorem zetaR_rpow {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) (x : ℝ) :
    zetaR r ^ x = (3 / 2 : ℝ) ^ (2 / 3 * x) * r ^ (2 * x) * unifG (r ^ 2) ^ (2 / 3 * x) := by
  have hG := unifG_sq_pos (show |r| < 1 by rw [abs_of_pos hr0]; linarith)
  rw [zetaR, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
    (by positivity), ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hG.le,
    show r ^ 2 = r ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hr0.le]

theorem rpow_neg_nat_eq {a : ℝ} (ha : 0 < a) (n : ℕ) : a ^ (-(n : ℝ)) = (a ^ n)⁻¹ := by
  rw [Real.rpow_neg ha.le, Real.rpow_natCast]

theorem inv_sqrt_one_sub {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) :
    (1 - √(1 - r ^ 2) ^ 2) ^ (-(1 / 2 : ℝ)) = r⁻¹ := by
  rw [Real.sq_sqrt (by nlinarith), show 1 - (1 - r ^ 2) = r ^ 2 by ring, Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq hr0.le]

/-- `A_k(ζ(r)) = G^{−2k}K(r)/r^{6k}`. -/
theorem unifAc_zetaR (k : ℕ) (hlen : ∀ m ≤ 2 * k, (qTrim (uL m)).length = 3 * m + 1) {r : ℝ}
    (hr0 : 0 < r) (hr : r < 1 / 2) :
    unifAc k (zetaR r) = (unifG (r ^ 2))⁻¹ ^ (2 * k) *
      ((∑ j ∈ Finset.range (2 * k + 1), (avQ j : ℝ) * unifG (r ^ 2) ^ (2 * k - j) *
        vzEval (uRev (2 * k - j)) r) / r ^ (6 * k)) := by
  obtain ⟨-, hzo, hpos⟩ := zetaR_eq hr0 hr
  have hG := unifG_sq_pos (show |r| < 1 by rw [abs_of_pos hr0]; linarith)
  rw [unifAc_eq hpos.ne', unifA_eq_pos k hpos, hzo, inv_sqrt_one_sub hr0 hr, Finset.sum_div,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ 2 * k := by have := Finset.mem_range.1 hj; omega
  set m := 2 * k - j
  have hjm : j + m = 2 * k := by omega
  rw [debyeU_inv_eq (hlen m (by omega)) hr0.ne', zetaR_rpow hr0 hr,
    show 2 / 3 * (-(3 * (j : ℝ)) / 2) = -(j : ℝ) by ring,
    show 2 * (-(3 * (j : ℝ)) / 2) = -((3 * j : ℕ) : ℝ) by push_cast; ring,
    rpow_neg_nat_eq (by norm_num) j, rpow_neg_nat_eq hr0 (3 * j), rpow_neg_nat_eq hG j,
    airyV_eq_avQ]
  have e1 : unifG (r ^ 2) ^ (2 * k) = unifG (r ^ 2) ^ j * unifG (r ^ 2) ^ m := by
    rw [← pow_add, hjm]
  have e2 : r ^ (6 * k) = r ^ (3 * j) * r ^ (3 * m) := by
    rw [← pow_add]; congr 1; omega
  rw [inv_pow, e1, e2]
  have := pow_pos hG j; have := pow_pos hG m; have := pow_pos hr0 (3 * j)
  have := pow_pos hr0 (3 * m)
  field_simp

/-- **`A_k(0) = 9ᵏκ`** from the kernel-checked list facts. -/
theorem unifAc_zero_of_lists {k : ℕ} {κ : ℚ}
    (hlen : ∀ m ≤ 2 * k, (qTrim (uL m)).length = 3 * m + 1)
    (h1 : (vzKA k (3 * k)).take (6 * k) = List.replicate (6 * k) (0 : ℚ))
    (h2 : (vzKA k (3 * k))[6 * k]? = some κ) : unifAc k 0 = 9 ^ k * κ := by
  set N := 3 * k
  have hL : Tendsto (fun r => unifAc k (zetaR r)) (𝓝[>] 0) (𝓝 (unifAc k 0)) :=
    ((contDiff_unifAc k).continuous.tendsto 0).comp tendsto_zetaR
  -- the error terms
  have T2 : Tendsto (fun r => ∑ j ∈ Finset.range (2 * k + 1), (avQ j : ℝ) *
      (unifG (r ^ 2) ^ (2 * k - j) - vzEval (vzG N) r ^ (2 * k - j)) *
        vzEval (uRev (2 * k - j)) r / r ^ (6 * k)) (𝓝[>] 0) (𝓝 0) := by
    have key : ∀ j ∈ Finset.range (2 * k + 1), Tendsto (fun r => (avQ j : ℝ) *
        (unifG (r ^ 2) ^ (2 * k - j) - vzEval (vzG N) r ^ (2 * k - j)) *
          vzEval (uRev (2 * k - j)) r / r ^ (6 * k)) (𝓝[>] 0) (𝓝 0) := by
      intro j _
      set e := 2 * k - j
      set Cj := |(avQ j : ℝ)| * (e * 2 ^ e) * 2
      have hb : Tendsto (fun r => Cj * r ^ 2 * |vzEval (uRev e) r|) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous fun r => Cj * r ^ 2 * |vzEval (uRev e) r| :=
          (continuous_const.mul (continuous_pow 2)).mul (continuous_qEval _).abs
        have h : Tendsto (fun r => Cj * r ^ 2 * |vzEval (uRev e) r|) (𝓝[>] 0)
            (𝓝 (Cj * 0 ^ 2 * |vzEval (uRev e) 0|)) := (this.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa using h
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with r hr
      obtain ⟨hr0, hr1⟩ := hr
      obtain ⟨a1, a2, a3, a4, a5⟩ := vzG_approx hr0.le hr1.le N
      have hp := abs_pow_sub_pow_le' a3 a4 a1 a2 e
      have hrp : 0 < r ^ (6 * k) := pow_pos hr0 _
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos hrp, div_le_iff₀ hrp]
      have hN : r ^ (2 * N + 2) = r ^ 2 * r ^ (6 * k) := by rw [← pow_add]; congr 1; omega
      calc |(avQ j : ℝ)| * |unifG (r ^ 2) ^ e - vzEval (vzG N) r ^ e| * |vzEval (uRev e) r|
          ≤ |(avQ j : ℝ)| * (e * 2 ^ e * (2 * r ^ (2 * N + 2))) * |vzEval (uRev e) r| := by
            gcongr; exact hp.trans (by gcongr)
        _ = Cj * r ^ 2 * |vzEval (uRev e) r| * r ^ (6 * k) := by rw [hN]; simp only [Cj]; ring
    simpa using tendsto_finsetSum _ key
  have T1 := tendsto_qEval_div h1 h2
  have T3 : Tendsto (fun r : ℝ => (unifG (r ^ 2))⁻¹ ^ (2 * k)) (𝓝[>] 0) (𝓝 ((1 / 3 : ℝ)⁻¹ ^ (2 * k))) :=
    (tendsto_unifG_sq.inv₀ (by norm_num)).pow _
  have hR := T3.mul (T1.add T2)
  rw [add_zero] at hR
  have hval : (1 / 3 : ℝ)⁻¹ ^ (2 * k) * κ = 9 ^ k * κ := by
    rw [pow_mul]; norm_num
  rw [hval] at hR
  refine tendsto_nhds_unique hL (hR.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with r hr
  obtain ⟨hr0, hr1⟩ := hr
  rw [unifAc_zetaR k hlen hr0 hr1]
  congr 1
  have hK : vzEval (vzKA k N) r = ∑ j ∈ Finset.range (2 * k + 1), (avQ j : ℝ) *
      vzEval (vzG N) r ^ (2 * k - j) * vzEval (uRev (2 * k - j)) r := by
    rw [vzKA, vzEval_qSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [vzEval_tlScale, vzEval_tlMul, vzEval_qPow, mul_assoc]
  rw [hK, ← Finset.sum_div, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `B_k(ζ(r)) = −(3/2)^{−1/3}G^{−1/3}G^{−(2k+1)}K_B(r)/r^{6k+4}`. -/
theorem unifBc_zetaR (k : ℕ) (hlen : ∀ m ≤ 2 * k + 1, (qTrim (uL m)).length = 3 * m + 1) {r : ℝ}
    (hr0 : 0 < r) (hr : r < 1 / 2) :
    unifBc k (zetaR r) = -((3 / 2 : ℝ) ^ (-(1 / 3 : ℝ)) * unifG (r ^ 2) ^ (-(1 / 3 : ℝ))) *
      ((unifG (r ^ 2))⁻¹ ^ (2 * k + 1) *
      ((∑ j ∈ Finset.range (2 * k + 2), (auQ j : ℝ) * unifG (r ^ 2) ^ (2 * k + 1 - j) *
        vzEval (uRev (2 * k + 1 - j)) r) / r ^ (6 * k + 4))) := by
  obtain ⟨-, hzo, hpos⟩ := zetaR_eq hr0 hr
  have hG := unifG_sq_pos (show |r| < 1 by rw [abs_of_pos hr0]; linarith)
  rw [unifBc_eq hpos.ne', unifB_eq_pos k hpos, hzo, inv_sqrt_one_sub hr0 hr, zetaR_rpow hr0 hr,
    show 2 / 3 * (-(1 / 2 : ℝ)) = -(1 / 3) by norm_num, show 2 * (-(1 / 2 : ℝ)) = -1 by norm_num,
    Real.rpow_neg_one, neg_mul]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ 2 * k + 1 := by have := Finset.mem_range.1 hj; omega
  set m := 2 * k + 1 - j
  have hjm : j + m = 2 * k + 1 := by omega
  rw [debyeU_inv_eq (hlen m (by omega)) hr0.ne', zetaR_rpow hr0 hr,
    show 2 / 3 * (-(3 * (j : ℝ)) / 2) = -(j : ℝ) by ring,
    show 2 * (-(3 * (j : ℝ)) / 2) = -((3 * j : ℕ) : ℝ) by push_cast; ring,
    rpow_neg_nat_eq (by norm_num) j, rpow_neg_nat_eq hr0 (3 * j), rpow_neg_nat_eq hG j,
    airyU_eq_auQ]
  have e1 : unifG (r ^ 2) ^ (2 * k + 1) = unifG (r ^ 2) ^ j * unifG (r ^ 2) ^ m := by
    rw [← pow_add, hjm]
  have e2 : r ^ (6 * k + 4) = r * (r ^ (3 * j) * r ^ (3 * m)) := by
    rw [← pow_add, ← pow_succ']; congr 1; omega
  rw [inv_pow, e1, e2]
  have := pow_pos hG j; have := pow_pos hG m; have := pow_pos hr0 (3 * j)
  have := pow_pos hr0 (3 * m)
  field_simp

theorem two_rpow_third : (3 / 2 : ℝ) ^ (-(1 / 3 : ℝ)) * (1 / 3 : ℝ) ^ (-(1 / 3 : ℝ)) =
    (2 : ℝ) ^ (1 / 3 : ℝ) := by
  rw [← Real.mul_rpow (by norm_num) (by norm_num), show (3 / 2 : ℝ) * (1 / 3) = 2⁻¹ by norm_num,
    Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]

/-- **`B_k(0) = −2^{1/3}3^{2k+1}κ`** from the kernel-checked list facts. -/
theorem unifBc_zero_of_lists {k : ℕ} {κ : ℚ}
    (hlen : ∀ m ≤ 2 * k + 1, (qTrim (uL m)).length = 3 * m + 1)
    (h1 : (vzKB k (3 * k + 2)).take (6 * k + 4) = List.replicate (6 * k + 4) (0 : ℚ))
    (h2 : (vzKB k (3 * k + 2))[6 * k + 4]? = some κ) :
    unifBc k 0 = -((2 : ℝ) ^ (1 / 3 : ℝ) * 3 ^ (2 * k + 1) * κ) := by
  set N := 3 * k + 2
  have hL : Tendsto (fun r => unifBc k (zetaR r)) (𝓝[>] 0) (𝓝 (unifBc k 0)) :=
    ((contDiff_unifBc k).continuous.tendsto 0).comp tendsto_zetaR
  have T2 : Tendsto (fun r => ∑ j ∈ Finset.range (2 * k + 2), (auQ j : ℝ) *
      (unifG (r ^ 2) ^ (2 * k + 1 - j) - vzEval (vzG N) r ^ (2 * k + 1 - j)) *
        vzEval (uRev (2 * k + 1 - j)) r / r ^ (6 * k + 4)) (𝓝[>] 0) (𝓝 0) := by
    have key : ∀ j ∈ Finset.range (2 * k + 2), Tendsto (fun r => (auQ j : ℝ) *
        (unifG (r ^ 2) ^ (2 * k + 1 - j) - vzEval (vzG N) r ^ (2 * k + 1 - j)) *
          vzEval (uRev (2 * k + 1 - j)) r / r ^ (6 * k + 4)) (𝓝[>] 0) (𝓝 0) := by
      intro j _
      set e := 2 * k + 1 - j
      set Cj := |(auQ j : ℝ)| * (e * 2 ^ e) * 2
      have hb : Tendsto (fun r => Cj * r ^ 2 * |vzEval (uRev e) r|) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous fun r => Cj * r ^ 2 * |vzEval (uRev e) r| :=
          (continuous_const.mul (continuous_pow 2)).mul (continuous_qEval _).abs
        have h : Tendsto (fun r => Cj * r ^ 2 * |vzEval (uRev e) r|) (𝓝[>] 0)
            (𝓝 (Cj * 0 ^ 2 * |vzEval (uRev e) 0|)) := (this.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa using h
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with r hr
      obtain ⟨hr0, hr1⟩ := hr
      obtain ⟨a1, a2, a3, a4, a5⟩ := vzG_approx hr0.le hr1.le N
      have hp := abs_pow_sub_pow_le' a3 a4 a1 a2 e
      have hrp : 0 < r ^ (6 * k + 4) := pow_pos hr0 _
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos hrp, div_le_iff₀ hrp]
      have hN : r ^ (2 * N + 2) = r ^ 2 * r ^ (6 * k + 4) := by rw [← pow_add]; congr 1; omega
      calc |(auQ j : ℝ)| * |unifG (r ^ 2) ^ e - vzEval (vzG N) r ^ e| * |vzEval (uRev e) r|
          ≤ |(auQ j : ℝ)| * (e * 2 ^ e * (2 * r ^ (2 * N + 2))) * |vzEval (uRev e) r| := by
            gcongr; exact hp.trans (by gcongr)
        _ = Cj * r ^ 2 * |vzEval (uRev e) r| * r ^ (6 * k + 4) := by rw [hN]; simp only [Cj]; ring
    simpa using tendsto_finsetSum _ key
  have T1 := tendsto_qEval_div h1 h2
  have T3 : Tendsto (fun r : ℝ => (unifG (r ^ 2))⁻¹ ^ (2 * k + 1)) (𝓝[>] 0)
      (𝓝 ((1 / 3 : ℝ)⁻¹ ^ (2 * k + 1))) := (tendsto_unifG_sq.inv₀ (by norm_num)).pow _
  have T4 : Tendsto (fun r : ℝ => -((3 / 2 : ℝ) ^ (-(1 / 3 : ℝ)) * unifG (r ^ 2) ^ (-(1 / 3 : ℝ))))
      (𝓝[>] 0) (𝓝 (-((3 / 2 : ℝ) ^ (-(1 / 3 : ℝ)) * (1 / 3 : ℝ) ^ (-(1 / 3 : ℝ))))) :=
    (tendsto_const_nhds.mul (tendsto_unifG_sq.rpow_const (Or.inl (by norm_num)))).neg
  have hR := T4.mul (T3.mul (T1.add T2))
  rw [add_zero, two_rpow_third] at hR
  have hval : -(2 : ℝ) ^ (1 / 3 : ℝ) * ((1 / 3 : ℝ)⁻¹ ^ (2 * k + 1) * κ) =
      -((2 : ℝ) ^ (1 / 3 : ℝ) * 3 ^ (2 * k + 1) * κ) := by norm_num; ring
  rw [hval] at hR
  refine tendsto_nhds_unique hL (hR.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with r hr
  obtain ⟨hr0, hr1⟩ := hr
  rw [unifBc_zetaR k hlen hr0 hr1]
  congr 2
  have hK : vzEval (vzKB k N) r = ∑ j ∈ Finset.range (2 * k + 2), (auQ j : ℝ) *
      vzEval (vzG N) r ^ (2 * k + 1 - j) * vzEval (uRev (2 * k + 1 - j)) r := by
    rw [vzKB, vzEval_qSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [vzEval_tlScale, vzEval_tlMul, vzEval_qPow, mul_assoc]
  rw [hK, ← Finset.sum_div, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem uL_len_le {m : ℕ} (hm : m ≤ 7) : (qTrim (uL m)).length = 3 * m + 1 :=
  uL_lengths m (List.mem_range.2 (by omega))

/-- **DLMF 10.20.14**:
`A₀(0) = 1`, `A₁(0) = −1/225`, `A₂(0) = 151439/218295000`, `A₃(0) = −887278009/2504935125000`,
`B₀(0) = 2^{1/3}/70`, `B₁(0) = −1213·2^{1/3}/1023750`, `B₂(0) = 16542537833·2^{1/3}/37743205500000`,
`B₃(0) = −9597171184603·2^{1/3}/25476663712500000` (the last as corrected in DLMF 1.0.5). -/
theorem dlmf_10_20_14 :
    unifAc 0 0 = 1 ∧ unifAc 1 0 = -1 / 225 ∧ unifAc 2 0 = 151439 / 218295000 ∧
    unifAc 3 0 = -887278009 / 2504935125000 ∧
    unifBc 0 0 = 1 / 70 * (2 : ℝ) ^ (1 / 3 : ℝ) ∧
    unifBc 1 0 = -1213 / 1023750 * (2 : ℝ) ^ (1 / 3 : ℝ) ∧
    unifBc 2 0 = 16542537833 / 37743205500000 * (2 : ℝ) ^ (1 / 3 : ℝ) ∧
    unifBc 3 0 = -9597171184603 / 25476663712500000 * (2 : ℝ) ^ (1 / 3 : ℝ) := by
  obtain ⟨a01, a02, a11, a12, a21, a22, a31, a32⟩ := vzKA_vals
  obtain ⟨b01, b02, b11, b12, b21, b22, b31, b32⟩ := vzKB_vals
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [unifAc_zero_of_lists (k := 0) (fun m hm => uL_len_le (by omega)) a01 a02]; norm_num
  · rw [unifAc_zero_of_lists (k := 1) (fun m hm => uL_len_le (by omega)) a11 a12]; norm_num
  · rw [unifAc_zero_of_lists (k := 2) (fun m hm => uL_len_le (by omega)) a21 a22]; norm_num
  · rw [unifAc_zero_of_lists (k := 3) (fun m hm => uL_len_le (by omega)) a31 a32]; norm_num
  · rw [unifBc_zero_of_lists (k := 0) (fun m hm => uL_len_le (by omega)) b01 b02]; push_cast; ring
  · rw [unifBc_zero_of_lists (k := 1) (fun m hm => uL_len_le (by omega)) b11 b12]; push_cast; ring
  · rw [unifBc_zero_of_lists (k := 2) (fun m hm => uL_len_le (by omega)) b21 b22]; push_cast; ring
  · rw [unifBc_zero_of_lists (k := 3) (fun m hm => uL_len_le (by omega)) b31 b32]; push_cast; ring

end Azurite.DLMF
