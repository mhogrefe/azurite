/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19Debye

@[expose] public section

/-!
# Debye's expansion 10.19.3 for `Y_ν(ν sech α)`

* **The alternating identity** (`debye_alt_product`): on the modified Bessel side, the recessive
  and dominant Liouville–Green solutions `W₁ = e^{νξ}(T + η₁)`, `W₂ = e^{−νξ}(T⁻ + η₂)`
  (2.8.11, 2.8.12) have a constant Wronskian `−2ν(T + η₁)(T⁻ + η₂) + O(1)`; as `ξ → +∞`
  (`p → 0`) it is `−2ν(1 + O(ν^{−n}))`, as `ξ → −∞` (`p → 1`) it is `−2ν(S·S⁻ + O(ν^{−n}))`,
  where `S = ∑ U_k(1)ν^{−k}`, `S⁻ = ∑ (−1)ᵏU_k(1)ν^{−k}`. Hence `S·S⁻ = 1 + O(ν^{−n})`.
-/

open Real Filter Topology Set

namespace Azurite.DLMF

/-- `T⁻(p) = ∑_{k<n} (−1)ᵏ U_k(p)/uᵏ`. -/
noncomputable def debyeTm (n : ℕ) (u p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1) ^ k * debyeU k p / u ^ k

theorem continuous_debyeTm (n : ℕ) (u : ℝ) : Continuous (debyeTm n u) :=
  continuous_finsetSum _ fun k _ => (continuous_const.mul (contDiff_debyeU k).continuous).div_const _

theorem debyeTm_zero {n : ℕ} (hn : 1 ≤ n) (u : ℝ) : debyeTm n u 0 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [debyeTm, Finset.sum_range_succ']
  simp [debyeU_zero_at, debyeU_zero]

theorem debyeTm_bound (n : ℕ) (hn : 1 ≤ n) (M : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ Icc 0 M, ∀ u : ℝ, 1 ≤ u → |debyeTm n u p - 1| ≤ B / u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hb : ∀ k : ℕ, ∃ b : ℝ, ∀ p ∈ Icc 0 M, |debyeU (k + 1) p| ≤ b := fun k => by
    obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (contDiff_debyeU (k + 1)).continuous.continuousOn (s := Icc 0 M)
    exact ⟨b, fun p hp => by simpa [Real.norm_eq_abs] using hb p hp⟩
  choose b hb using hb
  refine ⟨∑ k ∈ Finset.range m, |b k|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun p hp u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  simp only [debyeTm, Finset.sum_range_succ', pow_zero, div_one, debyeU_zero, one_mul,
    add_sub_cancel_right]
  rw [Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (pow_pos hu0 _)]
  have h1 : u ≤ u ^ (k + 1) := by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ (k + 1) := pow_le_pow_right₀ hu (by omega)
  calc |debyeU (k + 1) p| / u ^ (k + 1) ≤ |b k| / u ^ (k + 1) :=
        div_le_div_of_nonneg_right ((hb k p hp).trans (le_abs_self _)) (by positivity)
    _ ≤ |b k| / u := by gcongr

/-! ### The Wronskian of the recessive and dominant solutions -/

section wronskian

variable {I : Set ℝ} {Q S : ℝ → ℝ} {n : ℕ}

/-- `T₁′ = ∑ A_k′/νᵏ`, `T₂′ = ∑ (−1)ᵏ A_k′/νᵏ`. -/
noncomputable def debyeT' (Q S : ℝ → ℝ) (n : ℕ) (ν ξ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, debyeA' Q S k ξ / ν ^ k

noncomputable def debyeTm' (Q S : ℝ → ℝ) (n : ℕ) (ν ξ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1) ^ k * debyeA' Q S k ξ / ν ^ k

theorem hasDerivAt_debyeT_comp
    (D : CaseIData I (fun ξ => debyePsi (Q (S ξ))) (debyeA Q S) (debyeA' Q S) (debyeA'' Q S) n)
    (ν : ℝ) {ξ : ℝ} (hξ : ξ ∈ I) :
    HasDerivAt (fun x => debyeT n ν (Q (S x))⁻¹) (debyeT' Q S n ν ξ) ξ ∧
      HasDerivAt (fun x => debyeTm n ν (Q (S x))⁻¹) (debyeTm' Q S n ν ξ) ξ := by
  constructor
  · have := HasDerivAt.fun_sum (u := Finset.range n) (x := ξ)
      (A := fun k x => debyeA Q S k x / ν ^ k)
      (fun k hk => (D.A_deriv k (by simp at hk; omega) ξ hξ).div_const _)
    simpa [debyeT, debyeT', debyeA] using this
  · have := HasDerivAt.fun_sum (u := Finset.range n) (x := ξ)
      (A := fun k x => (-1) ^ k * debyeA Q S k x / ν ^ k)
      (fun k hk => ((D.A_deriv k (by simp at hk; omega) ξ hξ).const_mul _).div_const _)
    simpa [debyeTm, debyeTm', debyeA] using this

/-- **The Wronskian estimate.** -/
theorem debye_wronskian (hn : 1 ≤ n)
    (D : CaseIData I (fun ξ => debyePsi (Q (S ξ))) (debyeA Q S) (debyeA' Q S) (debyeA'' Q S) n)
    {M : ℝ} (hP : ∀ ξ ∈ I, (Q (S ξ))⁻¹ ∈ Icc 0 M) :
    ∃ K ν₀ : ℝ, 0 ≤ K ∧ 1 ≤ ν₀ ∧ ∀ ν : ℝ, ν₀ ≤ ν → ∃ ω : ℝ, ∀ ξ ∈ I,
      |ω - debyeT n ν (Q (S ξ))⁻¹ * debyeTm n ν (Q (S ξ))⁻¹| ≤
        K / ν ^ n + 3 / (4 * ν) * (|debyeT' Q S n ν ξ| + |debyeTm' Q S n ν ξ|) := by
  obtain ⟨C1, hC1⟩ := D.dlmf_2_8_11 hn
  obtain ⟨C2, hC2⟩ := D.dlmf_2_8_12 hn
  obtain ⟨B1, hB10, hB1⟩ := debyeT_bound n hn M
  obtain ⟨B2, hB20, hB2⟩ := debyeTm_bound n hn M
  set C := max |C1| |C2|
  refine ⟨6 * C, max 1 (max (4 * max B1 B2) (4 * C)), by positivity, le_max_left _ _,
    fun ν hν => ?_⟩
  have hν1 : 1 ≤ ν := le_trans (le_max_left _ _) hν
  have hν0 : 0 < ν := by linarith
  have hνB : 4 * max B1 B2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνC : 4 * C ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hpow : ν ≤ ν ^ n := by
    calc ν = ν ^ 1 := (pow_one ν).symm
      _ ≤ ν ^ n := pow_le_pow_right₀ hν1 hn
  have hpow1 : ν ^ n = ν * ν ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  obtain ⟨η1, hW1, hη1⟩ := hC1 ν hν1
  obtain ⟨η2, hW2, hη2⟩ := hC2 ν hν1
  set T1 := fun x => debyeT n ν (Q (S x))⁻¹
  set T2 := fun x => debyeTm n ν (Q (S x))⁻¹
  set W1 := fun x => Real.exp (ν * x) * (T1 x + η1 x)
  set W2 := fun x => Real.exp (-(ν * x)) * (T2 x + η2 x)
  have eT1 : ∀ x, T1 x = ∑ s ∈ Finset.range n, debyeA Q S s x / ν ^ s := fun x => rfl
  have eT2 : ∀ x, T2 x = ∑ s ∈ Finset.range n, (-1) ^ s * debyeA Q S s x / ν ^ s := fun x => rfl
  have hW1' : IsLGSolution I (fun _ => ν ^ 2) (fun ξ => debyePsi (Q (S ξ))) W1 := hW1
  have hW2' : IsLGSolution I (fun _ => ν ^ 2) (fun ξ => debyePsi (Q (S ξ))) W2 := hW2
  obtain ⟨ξ₁, hξ₁⟩ := D.nonempty
  refine ⟨(W1 ξ₁ * deriv W2 ξ₁ - deriv W1 ξ₁ * W2 ξ₁) / (-(2 * ν)), fun ξ hξ => ?_⟩
  rw [lg_wronskian_const D.isOpen D.ordConnected hW1' hW2' hξ₁ hξ]
  -- derivatives
  obtain ⟨hT1, hT2⟩ := hasDerivAt_debyeT_comp D ν hξ
  have hd1 := (hW1'.hasDerivAt_deriv D.isOpen hξ).1
  have hd2 := (hW2'.hasDerivAt_deriv D.isOpen hξ).1
  have hη1d : HasDerivAt η1 (deriv η1 ξ) ξ := by
    have e : η1 = fun x => Real.exp (-(ν * x)) * W1 x - T1 x := by
      funext x; simp only [W1]; rw [← mul_assoc, ← Real.exp_add]; simp
    rw [e]
    exact ((((hasDerivAt_id ξ).const_mul ν).neg.exp.mul hd1).sub hT1).differentiableAt.hasDerivAt
  have hη2d : HasDerivAt η2 (deriv η2 ξ) ξ := by
    have e : η2 = fun x => Real.exp (ν * x) * W2 x - T2 x := by
      funext x; simp only [W2]; rw [← mul_assoc, ← Real.exp_add]; simp
    rw [e]
    exact ((((hasDerivAt_id ξ).const_mul ν).exp.mul hd2).sub hT2).differentiableAt.hasDerivAt
  have dW1 : deriv W1 ξ = Real.exp (ν * ξ) * (ν * (T1 ξ + η1 ξ) + debyeT' Q S n ν ξ + deriv η1 ξ) := by
    have hexp : HasDerivAt (fun x => Real.exp (ν * x)) (Real.exp (ν * ξ) * ν) ξ := by
      simpa using ((hasDerivAt_id ξ).const_mul ν).exp
    have h1 : HasDerivAt W1 _ ξ := hexp.mul (hT1.add hη1d)
    rw [h1.deriv]; ring
  have dW2 : deriv W2 ξ =
      Real.exp (-(ν * ξ)) * (-ν * (T2 ξ + η2 ξ) + debyeTm' Q S n ν ξ + deriv η2 ξ) := by
    have hexp : HasDerivAt (fun x => Real.exp (-(ν * x))) (Real.exp (-(ν * ξ)) * -ν) ξ := by
      simpa using ((hasDerivAt_id ξ).const_mul ν).neg.exp
    have h1 : HasDerivAt W2 _ ξ := hexp.mul (hT2.add hη2d)
    rw [h1.deriv]; ring
  have hWr : (W1 ξ * deriv W2 ξ - deriv W1 ξ * W2 ξ) / (-(2 * ν)) =
      (T1 ξ + η1 ξ) * (T2 ξ + η2 ξ) -
        ((T1 ξ + η1 ξ) * (debyeTm' Q S n ν ξ + deriv η2 ξ) -
          (debyeT' Q S n ν ξ + deriv η1 ξ) * (T2 ξ + η2 ξ)) / (2 * ν) := by
    have he : Real.exp (ν * ξ) * Real.exp (-(ν * ξ)) = 1 := by rw [← Real.exp_add]; simp
    have hWr0 : W1 ξ * deriv W2 ξ - deriv W1 ξ * W2 ξ =
        -(2 * ν) * ((T1 ξ + η1 ξ) * (T2 ξ + η2 ξ)) + ((T1 ξ + η1 ξ) *
          (debyeTm' Q S n ν ξ + deriv η2 ξ) - (debyeT' Q S n ν ξ + deriv η1 ξ) * (T2 ξ + η2 ξ)) := by
      rw [dW1, dW2]
      simp only [W1, W2]
      linear_combination (-(2 * ν * (T1 ξ + η1 ξ) * (T2 ξ + η2 ξ)) + ((T1 ξ + η1 ξ) *
        (debyeTm' Q S n ν ξ + deriv η2 ξ) - (debyeT' Q S n ν ξ + deriv η1 ξ) * (T2 ξ + η2 ξ))) * he
    rw [hWr0]
    field_simp
    ring
  rw [hWr]
  -- the bounds
  have hC1' : |C1| ≤ C := le_max_left _ _
  have hC2' : |C2| ≤ C := le_max_right _ _
  have hε : C / ν ^ n ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have e1 : |η1 ξ| ≤ C / ν ^ n := (hη1 ξ hξ).1.trans
    (div_le_div_of_nonneg_right ((le_abs_self _).trans hC1') (by positivity))
  have e2 : |η2 ξ| ≤ C / ν ^ n := (hη2 ξ hξ).1.trans
    (div_le_div_of_nonneg_right ((le_abs_self _).trans hC2') (by positivity))
  have hd' : C / ν ^ (n - 1) = ν * (C / ν ^ n) := by rw [hpow1]; field_simp
  have d1 : |deriv η1 ξ| ≤ ν * (C / ν ^ n) := by
    rw [← hd']; exact (hη1 ξ hξ).2.trans
      (div_le_div_of_nonneg_right ((le_abs_self _).trans hC1') (by positivity))
  have d2 : |deriv η2 ξ| ≤ ν * (C / ν ^ n) := by
    rw [← hd']; exact (hη2 ξ hξ).2.trans
      (div_le_div_of_nonneg_right ((le_abs_self _).trans hC2') (by positivity))
  have t1 : |T1 ξ| ≤ 5 / 4 := by
    have := hB1 _ (hP ξ hξ) ν hν1
    have : B1 / ν ≤ 1 / 4 := by
      rw [div_le_iff₀ hν0]; linarith [le_max_left B1 B2]
    rw [abs_le] at *; constructor <;> linarith
  have t2 : |T2 ξ| ≤ 5 / 4 := by
    have := hB2 _ (hP ξ hξ) ν hν1
    have : B2 / ν ≤ 1 / 4 := by
      rw [div_le_iff₀ hν0]; linarith [le_max_right B1 B2]
    rw [abs_le] at *; constructor <;> linarith
  set ε := C / ν ^ n
  have hε0 : 0 ≤ ε := by positivity
  have a1 : |T1 ξ + η1 ξ| ≤ 3 / 2 := (abs_add_le _ _).trans (by linarith)
  have a2 : |T2 ξ + η2 ξ| ≤ 3 / 2 := (abs_add_le _ _).trans (by linarith)
  have hX : (T1 ξ + η1 ξ) * (T2 ξ + η2 ξ) - ((T1 ξ + η1 ξ) * (debyeTm' Q S n ν ξ + deriv η2 ξ) -
      (debyeT' Q S n ν ξ + deriv η1 ξ) * (T2 ξ + η2 ξ)) / (2 * ν) - T1 ξ * T2 ξ =
      (T1 ξ * η2 ξ + η1 ξ * T2 ξ + η1 ξ * η2 ξ) -
        ((T1 ξ + η1 ξ) * debyeTm' Q S n ν ξ - debyeT' Q S n ν ξ * (T2 ξ + η2 ξ)) / (2 * ν) -
        ((T1 ξ + η1 ξ) * deriv η2 ξ - deriv η1 ξ * (T2 ξ + η2 ξ)) / (2 * ν) := by ring
  rw [hX]
  have b1 : |T1 ξ * η2 ξ + η1 ξ * T2 ξ + η1 ξ * η2 ξ| ≤ 11 / 4 * ε := by
    calc _ ≤ |T1 ξ * η2 ξ| + |η1 ξ * T2 ξ| + |η1 ξ * η2 ξ| := abs_add_three _ _ _
      _ = |T1 ξ| * |η2 ξ| + |η1 ξ| * |T2 ξ| + |η1 ξ| * |η2 ξ| := by simp only [abs_mul]
      _ ≤ 5 / 4 * ε + ε * (5 / 4) + ε * (1 / 4) := by
          gcongr; exact e2.trans hε
      _ = 11 / 4 * ε := by ring
  have b2 : |((T1 ξ + η1 ξ) * debyeTm' Q S n ν ξ - debyeT' Q S n ν ξ * (T2 ξ + η2 ξ)) / (2 * ν)| ≤
      3 / (4 * ν) * (|debyeT' Q S n ν ξ| + |debyeTm' Q S n ν ξ|) := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 * ν by linarith),
      div_le_iff₀ (show (0 : ℝ) < 2 * ν by linarith)]
    calc _ ≤ |(T1 ξ + η1 ξ) * debyeTm' Q S n ν ξ| + |debyeT' Q S n ν ξ * (T2 ξ + η2 ξ)| :=
          abs_sub _ _
      _ = |T1 ξ + η1 ξ| * |debyeTm' Q S n ν ξ| + |debyeT' Q S n ν ξ| * |T2 ξ + η2 ξ| := by
          simp only [abs_mul]
      _ ≤ 3 / 2 * |debyeTm' Q S n ν ξ| + |debyeT' Q S n ν ξ| * (3 / 2) := by gcongr
      _ = 3 / (4 * ν) * (|debyeT' Q S n ν ξ| + |debyeTm' Q S n ν ξ|) * (2 * ν) := by
          field_simp; ring
  have b3 : |((T1 ξ + η1 ξ) * deriv η2 ξ - deriv η1 ξ * (T2 ξ + η2 ξ)) / (2 * ν)| ≤ 3 / 2 * ε := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 * ν by linarith),
      div_le_iff₀ (show (0 : ℝ) < 2 * ν by linarith)]
    calc _ ≤ |(T1 ξ + η1 ξ) * deriv η2 ξ| + |deriv η1 ξ * (T2 ξ + η2 ξ)| := abs_sub _ _
      _ = |T1 ξ + η1 ξ| * |deriv η2 ξ| + |deriv η1 ξ| * |T2 ξ + η2 ξ| := by simp only [abs_mul]
      _ ≤ 3 / 2 * (ν * ε) + ν * ε * (3 / 2) := by gcongr
      _ = 3 / 2 * ε * (2 * ν) := by ring
  calc _ ≤ |T1 ξ * η2 ξ + η1 ξ * T2 ξ + η1 ξ * η2 ξ| +
        |((T1 ξ + η1 ξ) * debyeTm' Q S n ν ξ - debyeT' Q S n ν ξ * (T2 ξ + η2 ξ)) / (2 * ν)| +
        |((T1 ξ + η1 ξ) * deriv η2 ξ - deriv η1 ξ * (T2 ξ + η2 ξ)) / (2 * ν)| := by
        refine (abs_sub _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ 11 / 4 * ε + 3 / (4 * ν) * (|debyeT' Q S n ν ξ| + |debyeTm' Q S n ν ξ|) + 3 / 2 * ε := by
        gcongr
    _ ≤ 6 * C / ν ^ n + 3 / (4 * ν) * (|debyeT' Q S n ν ξ| + |debyeTm' Q S n ν ξ|) := by
        simp only [ε]; rw [show 6 * C / ν ^ n = 6 * (C / ν ^ n) by ring]; linarith

end wronskian

theorem tendsto_debyeT'_of {Q S : ℝ → ℝ} {l : Filter ℝ} {p₀ : ℝ} (hp₀ : debyeH p₀ = 0)
    (hP : Tendsto (fun ξ => (Q (S ξ))⁻¹) l (𝓝 p₀)) (n : ℕ) (ν : ℝ) :
    Tendsto (debyeT' Q S n ν) l (𝓝 0) ∧ Tendsto (debyeTm' Q S n ν) l (𝓝 0) := by
  have hA : ∀ k, Tendsto (debyeA' Q S k) l (𝓝 0) := fun k => by
    have := (((contDiff_deriv_debyeU k).continuous.mul contDiff_debyeH.continuous).tendsto
      p₀).comp hP
    rw [Pi.mul_apply, hp₀, mul_zero] at this
    exact this
  constructor
  · have := tendsto_finsetSum (Finset.range n) fun k _ => (hA k).div_const (ν ^ k)
    simp only [zero_div, Finset.sum_const_zero] at this
    exact this
  · have := tendsto_finsetSum (Finset.range n) fun k _ => ((hA k).const_mul ((-1) ^ k)).div_const (ν ^ k)
    simp only [mul_zero, zero_div, Finset.sum_const_zero] at this
    exact this

theorem debyeH_zero : debyeH 0 = 0 := by simp [debyeH]
theorem debyeH_one : debyeH 1 = 0 := by simp [debyeH]

/-- **`S · S⁻ = 1 + O(ν^{−n})`**, `S = ∑ U_k(1)ν^{−k}`, `S⁻ = ∑ (−1)ᵏU_k(1)ν^{−k}`. -/
theorem debye_alt_product {n : ℕ} (hn : 1 ≤ n) :
    ∃ K ν₀ : ℝ, 0 ≤ K ∧ 1 ≤ ν₀ ∧ ∀ ν : ℝ, ν₀ ≤ ν →
      |debyeT n ν 1 * debyeTm n ν 1 - 1| ≤ K / ν ^ n := by
  obtain ⟨K, ν₀, hK, hν₀, h⟩ := debye_wronskian hn (debyeCaseIData_I n) (M := 1)
    (fun ξ _ => ⟨(inv_pos.2 (debyeQ_one_pos _)).le, inv_le_one_of_one_le₀ (one_le_debyeQ_one _)⟩)
  refine ⟨2 * K, ν₀, by positivity, hν₀, fun ν hν => ?_⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨ω, hω⟩ := h ν hν
  have bound : ∀ (l : Filter ℝ) [l.NeBot] (p₀ : ℝ), debyeH p₀ = 0 →
      Tendsto (fun ξ => (debyeQ 1 (debyeSI ξ))⁻¹) l (𝓝 p₀) →
      |ω - debyeT n ν p₀ * debyeTm n ν p₀| ≤ K / ν ^ n := by
    intro l _ p₀ hp₀ hP
    obtain ⟨h1, h2⟩ := tendsto_debyeT'_of hp₀ hP n ν
    have hT := (((continuous_debyeT n ν).tendsto p₀).comp hP).mul
      (((continuous_debyeTm n ν).tendsto p₀).comp hP)
    have hR : Tendsto (fun ξ => K / ν ^ n + 3 / (4 * ν) *
        (|debyeT' (debyeQ 1) debyeSI n ν ξ| + |debyeTm' (debyeQ 1) debyeSI n ν ξ|)) l
        (𝓝 (K / ν ^ n + 3 / (4 * ν) * (|0| + |0|))) :=
      tendsto_const_nhds.add ((h1.abs.add h2.abs).const_mul _)
    simp only [abs_zero, add_zero, mul_zero] at hR
    exact le_of_tendsto_of_tendsto ((continuous_abs.tendsto _).comp
      (tendsto_const_nhds.sub hT)) hR (Eventually.of_forall fun ξ => hω ξ (mem_univ _))
  have hbot := bound atBot 1 debyeH_one tendsto_debyeP_I_atBot
  have htop := bound atTop 0 debyeH_zero tendsto_debyeP_I_atTop
  rw [debyeT_zero hn, debyeTm_zero hn, mul_one] at htop
  calc |debyeT n ν 1 * debyeTm n ν 1 - 1|
      = |(ω - 1) - (ω - debyeT n ν 1 * debyeTm n ν 1)| := by ring_nf
    _ ≤ |ω - 1| + |ω - debyeT n ν 1 * debyeTm n ν 1| := abs_sub _ _
    _ ≤ K / ν ^ n + K / ν ^ n := add_le_add htop hbot
    _ = 2 * K / ν ^ n := by ring

/-! ### `Y` on the Bessel side: the limit at `ξ → −∞` -/

/-- `Φ_Y(s) = √q · Y_ν(νeˢ) · e^{νξ(s)}` (`σ = −1`). -/
noncomputable def debyePhiY (ν : ℝ) (s : ℝ) : ℝ :=
  √(debyeQ (-1) s) * (besselY ν ((ν * Real.exp s : ℝ) : ℂ)).re * Real.exp (ν * debyeXi (-1) s)

/-- `L₀^Y = −Γ(ν)e^ν/(πν^ν)`. -/
noncomputable def debyeL0Y (ν : ℝ) : ℝ := -(Real.Gamma ν * Real.exp ν / (π * ν ^ ν))

theorem tendsto_debyePhiY_atBot {ν : ℝ} (hν : 0 < ν) :
    Tendsto (debyePhiY ν) atBot (𝓝 (debyeL0Y ν)) := by
  have hequiv := dlmf_10_7_4 (ν := (ν : ℂ)) (by simpa using hν)
  have hv : ∀ᶠ z in 𝓝[≠] (0 : ℂ), -(1 / π) * Complex.Gamma (ν : ℂ) * (1 / 2 * z) ^ (-(ν : ℂ)) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hΓ : Complex.Gamma (ν : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hν)
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    refine mul_ne_zero (mul_ne_zero (by simp [hπ]) hΓ) ?_
    rw [Ne, Complex.cpow_eq_zero_iff]
    intro h
    have h1 := h.1
    simp only [mul_eq_zero, one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or] at h1
    exact hz h1
  have hR := (Asymptotics.isEquivalent_iff_tendsto_one hv).1 hequiv
  have hz : Tendsto (fun s : ℝ => (((ν * Real.exp s : ℝ)) : ℂ)) atBot (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun s => ?_⟩
    · have h0 : Tendsto (fun s => ν * Real.exp s) atBot (𝓝 0) := by
        simpa using Real.tendsto_exp_atBot.const_mul ν
      have := (Complex.continuous_ofReal.tendsto 0).comp h0
      rw [Complex.ofReal_zero] at this
      exact this
    · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero]
      exact (mul_pos hν (Real.exp_pos s)).ne'
  have hRs := (Complex.continuous_re.tendsto _).comp (hR.comp hz)
  simp only [Function.comp_def, Complex.one_re] at hRs
  have hq := tendsto_debyeQ_atBot (-1)
  have hf : Tendsto (fun s => √(debyeQ (-1) s) * Real.exp (ν * (debyeQ (-1) s -
      Real.log (1 + debyeQ (-1) s)))) atBot (𝓝 (√1 * Real.exp (ν * (1 - Real.log (1 + 1))))) := by
    refine ((Real.continuous_sqrt.tendsto 1).comp hq).mul ?_
    exact (Real.continuous_exp.tendsto _).comp ((hq.sub ((Real.continuousAt_log (by norm_num)).tendsto.comp
      (tendsto_const_nhds.add hq))).const_mul ν)
  have hmain := (hRs.mul hf).const_mul (-(Real.Gamma ν / π) * (ν / 2) ^ (-ν))
  convert hmain using 1
  · funext s
    have hs := Real.exp_pos s
    have hΓ : Complex.Gamma (ν : ℂ) = (Real.Gamma ν : ℂ) := by rw [← Complex.Gamma_ofReal]
    have hc : (1 / 2 * (((ν * Real.exp s : ℝ)) : ℂ)) ^ (-(ν : ℂ)) =
        (((ν / 2) ^ (-ν) * Real.exp (-(ν * s)) : ℝ) : ℂ) := by
      rw [show 1 / 2 * (((ν * Real.exp s : ℝ)) : ℂ) = (((ν / 2) * Real.exp s : ℝ) : ℂ) by
        push_cast; ring, show (-(ν : ℂ)) = ((-ν : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (by positivity), Real.mul_rpow (by positivity) (Real.exp_pos s).le,
        ← Real.exp_mul]
      push_cast; ring_nf
    have hne : -(1 / (π : ℂ)) * Complex.Gamma (ν : ℂ) * (1 / 2 * (((ν * Real.exp s : ℝ)) : ℂ)) ^ (-(ν : ℂ)) ≠ 0 := by
      rw [hc, hΓ]
      have := Real.Gamma_pos_of_pos hν
      have : (0 : ℝ) < (ν / 2) ^ (-ν) := Real.rpow_pos_of_pos (by positivity) _
      have := Real.pi_pos
      push_cast
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> simp <;> positivity
    simp only [debyePhiY, Pi.div_apply, debyeXi]
    set Yv := besselY ν (((ν * Real.exp s : ℝ)) : ℂ)
    set den := -(1 / (π : ℂ)) * Complex.Gamma (ν : ℂ) * (1 / 2 * (((ν * Real.exp s : ℝ)) : ℂ)) ^
      (-(ν : ℂ))
    have hden : den = (((-(Real.Gamma ν / π) * ((ν / 2) ^ (-ν) * Real.exp (-(ν * s)))) : ℝ) : ℂ) := by
      simp only [den]; rw [hc, hΓ]; push_cast; ring
    set R := Yv / den
    have hY : Yv = R * (((-(Real.Gamma ν / π) * ((ν / 2) ^ (-ν) * Real.exp (-(ν * s)))) : ℝ) : ℂ) := by
      rw [← hden]; simp only [R]; field_simp
    rw [hY, Complex.re_mul_ofReal]
    rw [show ν * (debyeQ (-1) s + s - Real.log (1 + debyeQ (-1) s)) =
      ν * (debyeQ (-1) s - Real.log (1 + debyeQ (-1) s)) + ν * s by ring, Real.exp_add]
    have : Real.exp (-(ν * s)) * Real.exp (ν * s) = 1 := by rw [← Real.exp_add]; simp
    linear_combination (√(debyeQ (-1) s) * R.re * (-(Real.Gamma ν / π) *
        (ν / 2) ^ (-ν)) * Real.exp (ν * (debyeQ (-1) s - Real.log (1 + debyeQ (-1) s)))) * this
  · rw [debyeL0Y, Real.sqrt_one, one_mul, one_mul, show (1 : ℝ) + 1 = 2 by norm_num]
    congr 1
    rw [show ν * (1 - Real.log 2) = ν + -(ν * Real.log 2) by ring, Real.exp_add, Real.exp_neg,
      show Real.exp (ν * Real.log 2) = 2 ^ ν by rw [Real.rpow_def_of_pos two_pos, mul_comm],
      Real.rpow_neg (by positivity), Real.div_rpow hν.le zero_le_two]
    have h1 := Real.rpow_pos_of_pos hν ν
    have h2 : (0 : ℝ) < 2 ^ ν := Real.rpow_pos_of_pos two_pos ν
    have := Real.pi_pos
    field_simp

/-! ### A crude bound for `Y_ν(ν sech α)` from Schläfli's integral 10.9.7 -/

/-- `sinh t ≥ sinh α + cosh α (t − α)` for `t ≥ 0`, `α ≥ 0`. -/
theorem sinh_tangent_le {α t : ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t) :
    Real.sinh α + Real.cosh α * (t - α) ≤ Real.sinh t := by
  set h := fun t => Real.sinh t - Real.sinh α - Real.cosh α * (t - α)
  have hd : ∀ t, HasDerivAt h (Real.cosh t - Real.cosh α) t := fun t => by
    have := ((Real.hasDerivAt_sinh t).sub_const (Real.sinh α)).sub
      (((hasDerivAt_id t).sub_const α).const_mul (Real.cosh α))
    convert this using 1
    · rfl
    · ring
  have hc : Continuous h := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hα0 : h α = 0 := by simp [h]
  suffices 0 ≤ h t by simp only [h] at this; linarith
  rcases le_total α t with hat | hta
  · have hmono : MonotoneOn h (Ici α) :=
      monotoneOn_of_deriv_nonneg (convex_Ici α) hc.continuousOn
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => by
          rw [interior_Ici] at hx
          rw [(hd x).deriv, sub_nonneg, Real.cosh_le_cosh, abs_of_nonneg hα,
            abs_of_nonneg (by linarith [hx.out])]
          exact hx.out.le
    have := hmono (show α ∈ Ici α from le_refl α) hat hat
    linarith
  · have hanti : AntitoneOn h (Icc 0 α) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 α) hc.continuousOn
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => by
          rw [interior_Icc] at hx
          rw [(hd x).deriv, sub_nonpos, Real.cosh_le_cosh, abs_of_nonneg hα,
            abs_of_nonneg hx.1.le]
          exact hx.2.le
    have := hanti ⟨ht, hta⟩ ⟨hα, le_rfl⟩ hta
    linarith

/-- `t − sech α sinh t ≤ α − tanh α` for `t ≥ 0`. -/
theorem sub_sech_sinh_le {α t : ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t) :
    t - Real.sinh t / Real.cosh α ≤ α - Real.tanh α := by
  have h := sinh_tangent_le hα ht
  have hc := Real.cosh_pos α
  have h2 : (Real.sinh α + Real.cosh α * (t - α)) / Real.cosh α ≤ Real.sinh t / Real.cosh α :=
    div_le_div_of_nonneg_right h hc.le
  have h3 : (Real.sinh α + Real.cosh α * (t - α)) / Real.cosh α =
      Real.sinh α / Real.cosh α + (t - α) := by field_simp
  rw [Real.tanh_eq_sinh_div_cosh]
  linarith

/-- **`|Y_ν(ν sech α)| ≤ K e^{ν(α − tanh α)}`** for `ν ≥ 1`. -/
theorem abs_besselY_sech_le {α : ℝ} (hα : 0 < α) :
    ∃ K : ℝ, ∀ ν : ℝ, 1 ≤ ν →
      ‖besselY ν ((ν / Real.cosh α : ℝ) : ℂ)‖ ≤ K * Real.exp (ν * (α - Real.tanh α)) := by
  set g := α - Real.tanh α
  have hg : 0 ≤ g := by
    have := sub_sech_sinh_le hα.le le_rfl (t := 0)
    simp at this
    simp only [g]; linarith
  set ε := (Real.cosh α)⁻¹
  have hε : 0 < ε := inv_pos.2 (Real.cosh_pos α)
  have hint := integrableOn_exp_mul_sub_sinh 1 hε
  set K0 := ∫ t in Ioi (0 : ℝ), Real.exp (1 * t - ε * Real.sinh t)
  have hK0 : 0 ≤ K0 := MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le
  refine ⟨1 + 2 / π * (Real.exp (-g) * K0), fun ν hν => ?_⟩
  have hπ := Real.pi_pos
  have hν0 : 0 < ν := by linarith
  set x := ν / Real.cosh α
  have hx : 0 < x := div_pos hν0 (Real.cosh_pos α)
  have hxε : x = ν * ε := by simp only [x, ε, div_eq_mul_inv]
  rw [dlmf_10_9_7 (ν : ℂ) (z := (x : ℂ)) (by simpa using hx)]
  -- the first integral
  have h1 : ‖∫ θ in (0 : ℝ)..π, Complex.sin ((x : ℂ) * (Real.sin θ : ℂ) - (ν : ℂ) * (θ : ℂ))‖ ≤ π := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π) (C := 1)
      (f := fun θ : ℝ => Complex.sin ((x : ℂ) * (Real.sin θ : ℂ) - (ν : ℂ) * (θ : ℂ)))
      fun θ _ => by
        rw [show (x : ℂ) * (Real.sin θ : ℂ) - (ν : ℂ) * (θ : ℂ) = ((x * Real.sin θ - ν * θ : ℝ) : ℂ)
          by push_cast; ring, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
        exact Real.abs_sin_le_one _
    simpa [abs_of_pos hπ] using this
  -- the second integral
  have hbound : ∀ t ∈ Ioi (0 : ℝ),
      ‖(Complex.exp ((ν : ℂ) * t) + Complex.exp (-((ν : ℂ) * t)) * Complex.cos ((ν : ℂ) * π)) *
        Complex.exp (-((x : ℂ) * Real.sinh t))‖ ≤
      2 * Real.exp (ν * g) * Real.exp (-g) * Real.exp (1 * t - ε * Real.sinh t) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have hcos : ‖Complex.cos ((ν : ℂ) * π)‖ ≤ 1 := by
      rw [show (ν : ℂ) * π = ((ν * π : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos,
        Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
    have e1 : ‖Complex.exp ((ν : ℂ) * t)‖ = Real.exp (ν * t) := by
      rw [show (ν : ℂ) * t = ((ν * t : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal]
    have e2 : ‖Complex.exp (-((ν : ℂ) * t))‖ = Real.exp (-(ν * t)) := by
      rw [show -((ν : ℂ) * t) = ((-(ν * t) : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal]
    have e3 : ‖Complex.exp (-((x : ℂ) * Real.sinh t))‖ = Real.exp (-(x * Real.sinh t)) := by
      rw [show -((x : ℂ) * Real.sinh t) = ((-(x * Real.sinh t)) : ℝ) by push_cast; ring,
        Complex.norm_exp_ofReal]
    have hle : Real.exp (-(ν * t)) ≤ Real.exp (ν * t) := Real.exp_le_exp.2 (by nlinarith)
    have htan := sub_sech_sinh_le hα.le ht0.le
    have hkey : Real.exp (ν * t) * Real.exp (-(x * Real.sinh t)) ≤
        Real.exp (ν * g) * Real.exp (-g) * Real.exp (1 * t - ε * Real.sinh t) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      rw [hxε]
      have : t - ε * Real.sinh t ≤ g := by
        simp only [ε, g]; rw [← div_eq_inv_mul]; exact htan
      nlinarith
    calc _ ≤ (‖Complex.exp ((ν : ℂ) * t)‖ + ‖Complex.exp (-((ν : ℂ) * t))‖ * ‖Complex.cos ((ν : ℂ) * π)‖) *
          ‖Complex.exp (-((x : ℂ) * Real.sinh t))‖ := by
          rw [norm_mul]; gcongr
          exact (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ (Real.exp (ν * t) + Real.exp (ν * t) * 1) * Real.exp (-(x * Real.sinh t)) := by
          rw [e1, e2, e3]; gcongr
      _ = 2 * (Real.exp (ν * t) * Real.exp (-(x * Real.sinh t))) := by ring
      _ ≤ 2 * (Real.exp (ν * g) * Real.exp (-g) * Real.exp (1 * t - ε * Real.sinh t)) :=
          mul_le_mul_of_nonneg_left hkey (by norm_num)
      _ = _ := by ring
  have h2 : ‖∫ t in Ioi (0 : ℝ), (Complex.exp ((ν : ℂ) * t) + Complex.exp (-((ν : ℂ) * t)) *
      Complex.cos ((ν : ℂ) * π)) * Complex.exp (-((x : ℂ) * Real.sinh t))‖ ≤
      2 * Real.exp (ν * g) * Real.exp (-g) * K0 := by
    refine (MeasureTheory.norm_integral_le_of_norm_le (hint.const_mul _)
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hbound))).trans
      (le_of_eq ?_)
    rw [MeasureTheory.integral_const_mul]
  have he : 1 ≤ Real.exp (ν * g) := Real.one_le_exp (by positivity)
  calc _ ≤ ‖1 / (π : ℂ) * ∫ θ in (0 : ℝ)..π, Complex.sin ((x : ℂ) * (Real.sin θ : ℂ) -
        (ν : ℂ) * (θ : ℂ))‖ + ‖1 / (π : ℂ) * ∫ t in Ioi (0 : ℝ), (Complex.exp ((ν : ℂ) * t) +
        Complex.exp (-((ν : ℂ) * t)) * Complex.cos ((ν : ℂ) * π)) * Complex.exp (-((x : ℂ) * Real.sinh t))‖ :=
        norm_sub_le _ _
    _ ≤ 1 / π * π + 1 / π * (2 * Real.exp (ν * g) * Real.exp (-g) * K0) := by
        rw [norm_mul, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hπ.le]
        gcongr
    _ ≤ 1 * Real.exp (ν * g) + 2 / π * (Real.exp (-g) * K0) * Real.exp (ν * g) := by
        rw [one_div_mul_cancel hπ.ne']
        have : 1 / π * (2 * Real.exp (ν * g) * Real.exp (-g) * K0) =
          2 / π * (Real.exp (-g) * K0) * Real.exp (ν * g) := by ring
        linarith
    _ = _ := by ring
/-! ### The two-solution side -/

/-- The error term of an LG solution `e^{cx}(T + η)` is differentiable where `T` is. -/
theorem hasDerivAt_eta_of_LG {I : Set ℝ} (hI : IsOpen I) {ψ : ℝ → ℝ} {ν c : ℝ}
    {T η : ℝ → ℝ} {T' ξ : ℝ} (hξ : ξ ∈ I)
    (hW : IsLGSolution I (fun _ => ν ^ 2) ψ (fun x => Real.exp (c * x) * (T x + η x)))
    (hT : HasDerivAt T T' ξ) : HasDerivAt η (deriv η ξ) ξ := by
  have hd := (hW.hasDerivAt_deriv hI hξ).1
  have e : η = fun x => Real.exp (-(c * x)) * (Real.exp (c * x) * (T x + η x)) - T x := by
    funext x
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]; ring
  rw [e]
  exact (((((hasDerivAt_id ξ).const_mul c).neg.exp).mul hd).sub hT).differentiableAt.hasDerivAt

theorem debye_side2 {I : Set ℝ} {Q S : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (D : CaseIData I (fun ξ => debyePsi (Q (S ξ))) (debyeA Q S) (debyeA' Q S) (debyeA'' Q S) n)
    {M : ℝ} (hP : ∀ ξ ∈ I, (Q (S ξ))⁻¹ ∈ Icc 0 M) (hunb : ∀ b, ∃ ξ ∈ I, ξ < b) :
    ∃ C ν₀ : ℝ, 0 ≤ C ∧ 1 ≤ ν₀ ∧ ∀ ν : ℝ, ν₀ ≤ ν → ∀ Φ : ℝ → ℝ,
      IsLGSolution I (fun _ => ν ^ 2) (fun ξ => debyePsi (Q (S ξ))) (fun ξ => Real.exp (-(ν * ξ)) * Φ ξ) →
      ∃ a b : ℝ, ∃ η1 η2 : ℝ → ℝ, (∀ ξ ∈ I,
        Φ ξ = a * (debyeTm n ν (Q (S ξ))⁻¹ + η2 ξ) +
          b * (Real.exp (2 * ν * ξ) * (debyeT n ν (Q (S ξ))⁻¹ + η1 ξ)) ∧
        |η1 ξ| ≤ C / ν ^ n ∧ |η2 ξ| ≤ C / ν ^ n ∧
        1 / 2 ≤ debyeT n ν (Q (S ξ))⁻¹ + η1 ξ ∧ debyeT n ν (Q (S ξ))⁻¹ + η1 ξ ≤ 3 / 2 ∧
        1 / 2 ≤ debyeTm n ν (Q (S ξ))⁻¹ + η2 ξ ∧ debyeTm n ν (Q (S ξ))⁻¹ + η2 ξ ≤ 3 / 2) ∧
        ∀ ξ ∈ I, HasDerivAt η1 (deriv η1 ξ) ξ ∧ |deriv η1 ξ| ≤ C / ν ^ (n - 1) ∧
          HasDerivAt η2 (deriv η2 ξ) ξ ∧ |deriv η2 ξ| ≤ C / ν ^ (n - 1) := by
  obtain ⟨C1, hC1⟩ := D.dlmf_2_8_11 hn
  obtain ⟨C2, hC2⟩ := D.dlmf_2_8_12 hn
  obtain ⟨B1, hB10, hB1⟩ := debyeT_bound n hn M
  obtain ⟨B2, hB20, hB2⟩ := debyeTm_bound n hn M
  set C := max |C1| |C2|
  refine ⟨C, max 1 (max (4 * max B1 B2) (4 * C)), by positivity, le_max_left _ _,
    fun ν hν Φ hΦ => ?_⟩
  have hν1 : 1 ≤ ν := le_trans (le_max_left _ _) hν
  have hν0 : 0 < ν := by linarith
  have hνB : 4 * max B1 B2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνC : 4 * C ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hpow : ν ≤ ν ^ n := by
    calc ν = ν ^ 1 := (pow_one ν).symm
      _ ≤ ν ^ n := pow_le_pow_right₀ hν1 hn
  obtain ⟨η1, hW1, hη1⟩ := hC1 ν hν1
  obtain ⟨η2, hW2, hη2⟩ := hC2 ν hν1
  have hε : C / ν ^ n ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have e1 : ∀ ξ ∈ I, |η1 ξ| ≤ C / ν ^ n := fun ξ hξ => (hη1 ξ hξ).1.trans
    (div_le_div_of_nonneg_right ((le_abs_self _).trans (le_max_left _ _)) (by positivity))
  have e2 : ∀ ξ ∈ I, |η2 ξ| ≤ C / ν ^ n := fun ξ hξ => (hη2 ξ hξ).1.trans
    (div_le_div_of_nonneg_right ((le_abs_self _).trans (le_max_right _ _)) (by positivity))
  have r1 : ∀ ξ ∈ I, 1 / 2 ≤ debyeT n ν (Q (S ξ))⁻¹ + η1 ξ ∧
      debyeT n ν (Q (S ξ))⁻¹ + η1 ξ ≤ 3 / 2 := fun ξ hξ => by
    have h1 := hB1 _ (hP ξ hξ) ν hν1
    have h3 : B1 / ν ≤ 1 / 4 := by rw [div_le_iff₀ hν0]; linarith [le_max_left B1 B2]
    have h2 := e1 ξ hξ
    rw [abs_le] at h1 h2
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have r2 : ∀ ξ ∈ I, 1 / 2 ≤ debyeTm n ν (Q (S ξ))⁻¹ + η2 ξ ∧
      debyeTm n ν (Q (S ξ))⁻¹ + η2 ξ ≤ 3 / 2 := fun ξ hξ => by
    have h1 := hB2 _ (hP ξ hξ) ν hν1
    have h3 : B2 / ν ≤ 1 / 4 := by rw [div_le_iff₀ hν0]; linarith [le_max_right B1 B2]
    have h2 := e2 ξ hξ
    rw [abs_le] at h1 h2
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hW1' : IsLGSolution I (fun _ => ν ^ 2) (fun ξ => debyePsi (Q (S ξ)))
      (fun ξ => Real.exp (ν * ξ) * (debyeT n ν (Q (S ξ))⁻¹ + η1 ξ)) := hW1
  have hW2' : IsLGSolution I (fun _ => ν ^ 2) (fun ξ => debyePsi (Q (S ξ)))
      (fun ξ => Real.exp (-(ν * ξ)) * (debyeTm n ν (Q (S ξ))⁻¹ + η2 ξ)) := hW2
  obtain ⟨a, b, hab⟩ := lg_decompose D.isOpen D.ordConnected D.nonempty hν0 D.ψ_cont hW1' hW2' hΦ
    (fun ξ hξ => by have := (r1 ξ hξ).1; have := Real.exp_pos (ν * ξ); nlinarith)
    (fun ξ hξ => by have := (r1 ξ hξ).2; have := Real.exp_pos (ν * ξ); nlinarith)
    (fun ξ hξ => by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      exact (r2 ξ hξ).1) hunb
  refine ⟨a, b, η1, η2, fun ξ hξ => ⟨?_, e1 ξ hξ, e2 ξ hξ, (r1 ξ hξ).1, (r1 ξ hξ).2,
    (r2 ξ hξ).1, (r2 ξ hξ).2⟩, fun ξ hξ => ⟨?_, ?_, ?_, ?_⟩⟩
  rotate_left
  · exact hasDerivAt_eta_of_LG D.isOpen hξ hW1' (hasDerivAt_debyeT_comp D ν hξ).1
  · exact (hη1 ξ hξ).2.trans
      (div_le_div_of_nonneg_right ((le_abs_self _).trans (le_max_left _ _)) (by positivity))
  · exact hasDerivAt_eta_of_LG (c := -ν) D.isOpen hξ (by simpa only [neg_mul] using hW2')
      (hasDerivAt_debyeT_comp D ν hξ).2
  · exact (hη2 ξ hξ).2.trans
      (div_le_div_of_nonneg_right ((le_abs_self _).trans (le_max_right _ _)) (by positivity))
  have h := hab ξ hξ
  have he : Real.exp (ν * ξ) * Real.exp (-(ν * ξ)) = 1 := by rw [← Real.exp_add]; simp
  have he2 : Real.exp (2 * ν * ξ) = Real.exp (ν * ξ) * Real.exp (ν * ξ) := by
    rw [← Real.exp_add]; ring_nf
  have := congrArg (fun y => Real.exp (ν * ξ) * y) h
  rw [← mul_assoc, he, one_mul] at this
  rw [this, he2]
  linear_combination (a * (debyeTm n ν (Q (S ξ))⁻¹ + η2 ξ)) * he

/-! ### The constant for `Y` -/

theorem debyeL0Y_eq {ν : ℝ} (hν : 0 < ν) :
    debyeL0Y ν = -(2 * debyeLinf ν * (debyeLinf ν / debyeL0 ν)) := by
  have h1 := Real.Gamma_pos_of_pos hν
  have h2 : 0 < ν ^ ν := Real.rpow_pos_of_pos hν ν
  have hπ := Real.pi_pos
  have h3 : 0 < √(2 * π * ν) := Real.sqrt_pos.2 (by positivity)
  have h4 : √(2 * π * ν) ^ 2 = 2 * π * ν := Real.sq_sqrt (by positivity)
  rw [debyeL0Y, debyeLinf, debyeL0, Real.Gamma_add_one hν.ne', Real.exp_neg]
  have := Real.exp_pos ν
  field_simp
  rw [show π * 2 * ν = 2 * π * ν by ring, h4]

/-- From the three relations, `a/(−2L∞) = 1 + O(ε)`. -/
theorem debye_Y_const_algebra {L0 Linf L0Y S Sm cI a ε : ℝ} (hL0 : 0 < L0) (hLinf : 0 < Linf)
    (hr1 : 1 / 2 ≤ Linf / L0) (hr2 : Linf / L0 ≤ 2) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 64)
    (hY : L0Y = -(2 * Linf * (Linf / L0)))
    (h1 : |L0 - cI * S| ≤ |cI| * ε) (h2 : |Linf - cI * 1| ≤ |cI| * ε)
    (h3 : |S * Sm - 1| ≤ ε) (h4 : |L0Y - a * Sm| ≤ |a| * ε) :
    |a / (-(2 * Linf)) - 1| ≤ 120 * ε := by
  set r := Linf / L0
  rw [mul_one] at h2
  have hcI : 0 < cI := by
    by_contra h; push Not at h
    rw [abs_of_nonpos h, abs_of_pos (by linarith)] at h2
    nlinarith
  rw [abs_of_pos hcI] at h1 h2
  have hb : |Linf / cI - 1| ≤ ε := by
    rw [abs_le] at h2 ⊢
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hcI]; nlinarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hcI]; nlinarith
  have hc : |L0 / cI - S| ≤ ε := by
    rw [abs_le] at h1 ⊢
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hcI]; nlinarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hcI]; nlinarith
  have hr0 : 0 < r := div_pos hLinf hL0
  have hA : |S - 1 / r| ≤ 3 * ε := by
    have e : L0 / cI = (1 / r) * (Linf / cI) := by simp only [r]; field_simp
    have : |S - 1 / r| ≤ |S - L0 / cI| + |L0 / cI - 1 / r| := abs_sub_le _ _ _
    have h5 : |L0 / cI - 1 / r| ≤ 2 * ε := by
      rw [e, show 1 / r * (Linf / cI) - 1 / r = (1 / r) * (Linf / cI - 1) by ring, abs_mul,
        abs_of_pos (by positivity)]
      have : 1 / r ≤ 2 := by rw [div_le_iff₀ hr0]; linarith
      nlinarith [abs_nonneg (Linf / cI - 1)]
    rw [abs_sub_comm] at hc
    linarith
  have hS : 45 / 100 ≤ S := by
    have : 1 / 2 ≤ 1 / r := by rw [le_div_iff₀ hr0]; linarith
    rw [abs_le] at hA; linarith
  have hB : |Sm - 1 / S| ≤ ε / S := by
    rw [show Sm - 1 / S = (S * Sm - 1) / S by field_simp, abs_div,
      abs_of_pos (show (0 : ℝ) < S by linarith)]
    exact div_le_div_of_nonneg_right h3 (by linarith)
  have hC : |1 / S - r| ≤ 14 * ε := by
    rw [show 1 / S - r = (1 / r - S) * (r / S) by field_simp, abs_mul,
      abs_of_pos (div_pos hr0 (by linarith)), abs_sub_comm]
    have : r / S ≤ 2 / (45 / 100) := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    calc |S - 1 / r| * (r / S) ≤ 3 * ε * (2 / (45 / 100)) := by
          gcongr
      _ ≤ 14 * ε := by nlinarith
  have hSm : |Sm - r| ≤ 17 * ε := by
    have : ε / S ≤ 3 * ε := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    calc |Sm - r| ≤ |Sm - 1 / S| + |1 / S - r| := abs_sub_le _ _ _
      _ ≤ 3 * ε + 14 * ε := by linarith
      _ = 17 * ε := by ring
  -- `t = a/(−2L∞)`
  set t := a / (-(2 * Linf))
  have hat : a = -(2 * Linf) * t := by simp only [t]; field_simp
  have h4' : |t * Sm - r| ≤ |t| * ε := by
    have e1 : |L0Y - a * Sm| = 2 * Linf * |t * Sm - r| := by
      rw [hY, hat, show -(2 * Linf * r) - -(2 * Linf) * t * Sm = (2 * Linf) * (t * Sm - r) by ring,
        abs_mul, abs_of_pos (show (0 : ℝ) < 2 * Linf by positivity)]
    have e2 : |a| = 2 * Linf * |t| := by
      rw [hat, abs_mul, abs_neg, abs_of_pos (show (0 : ℝ) < 2 * Linf by positivity)]
    rw [e1, e2] at h4
    have h5 : (2 * Linf) * |t * Sm - r| ≤ (2 * Linf) * (|t| * ε) := by linarith
    exact le_of_mul_le_mul_left h5 (by positivity)
  have hSm0 : 23 / 100 ≤ Sm := by
    rw [abs_le] at hSm; linarith
  have ht : 0 < t := by
    by_contra h; push Not at h
    rw [abs_of_nonpos h] at h4'
    rw [abs_le] at h4'
    nlinarith
  rw [abs_of_pos ht] at h4'
  have ht10 : t ≤ 10 := by
    rw [abs_le] at h4'
    nlinarith
  rw [show t - 1 = ((t * Sm - r) + (r - Sm)) / Sm by field_simp; ring, abs_div,
    abs_of_pos (show (0 : ℝ) < Sm by linarith), div_le_iff₀ (show (0 : ℝ) < Sm by linarith)]
  calc |t * Sm - r + (r - Sm)| ≤ |t * Sm - r| + |r - Sm| := abs_add_le _ _
    _ ≤ t * ε + 17 * ε := by rw [abs_sub_comm r]; linarith
    _ ≤ 120 * ε * Sm := by nlinarith

/-- Exponentially small is `O(ν^{−n})`: `e^{−2δν}√(πν/2) ≤ 1/νⁿ` eventually. -/
theorem eventually_exp_small {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∀ᶠ ν : ℝ in atTop, Real.exp (-(2 * δ * ν)) * √(π * ν / 2) ≤ 1 / ν ^ n := by
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + 1)).comp
    (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * δ))
  have h1 : Tendsto (fun ν : ℝ => ν ^ (n + 1) * Real.exp (-(2 * δ * ν))) atTop (𝓝 0) := by
    have := h0.div_const ((2 * δ) ^ (n + 1))
    rw [zero_div] at this
    refine this.congr fun ν => ?_
    simp only [Function.comp_apply, id]
    rw [mul_pow]; field_simp
  filter_upwards [h1.eventually (ge_mem_nhds one_pos), eventually_ge_atTop 2] with ν h hν
  have hν0 : 0 < ν := by linarith
  have hs : √(π * ν / 2) ≤ ν := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [Real.pi_lt_four]
  rw [le_div_iff₀ (by positivity)]
  calc Real.exp (-(2 * δ * ν)) * √(π * ν / 2) * ν ^ n ≤ Real.exp (-(2 * δ * ν)) * ν * ν ^ n := by
        gcongr
    _ = ν ^ (n + 1) * Real.exp (-(2 * δ * ν)) := by ring
    _ ≤ 1 := h

/-! ### DLMF 10.19.3 for `Y` -/

theorem debye_abs_mul_exp_le {b E Z : ℝ} (hE : 0 < E) (h1 : 1 / 2 ≤ Z) (h2 : Z ≤ 3 / 2) :
    |b * (E * Z)| ≤ |b| * (3 / 2) * E := by
  rw [abs_mul, abs_mul, abs_of_pos hE, abs_of_pos (show (0 : ℝ) < Z by linarith)]
  calc |b| * (E * Z) ≤ |b| * (E * (3 / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hE.le) (abs_nonneg b)
    _ = |b| * (3 / 2) * E := by ring

theorem debye_b_bound {Φ a b E X Z P : ℝ} (hE : 0 < E) (hX1 : 1 / 2 ≤ X) (hX2 : X ≤ 3 / 2)
    (hZ1 : 1 / 2 ≤ Z) (_hZ2 : Z ≤ 3 / 2) (ha : |a| ≤ 6) (hΦ : |Φ| ≤ P)
    (he : Φ = a * X + b * (E * Z)) : |b| * E ≤ 2 * (P + 9) := by
  have h1 : |a * X| ≤ 9 := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < X by linarith)]
    nlinarith [abs_nonneg a]
  have h2 : |b * (E * Z)| ≤ P + 9 := by
    rw [show b * (E * Z) = Φ - a * X by linarith]
    exact (abs_sub _ _).trans (add_le_add hΦ h1)
  rw [abs_mul, abs_mul, abs_of_pos hE, abs_of_pos (show (0 : ℝ) < Z by linarith)] at h2
  have h3 : |b| * E * (1 / 2) ≤ |b| * (E * Z) := by
    have := mul_nonneg (abs_nonneg b) hE.le
    nlinarith
  linarith

theorem debye_Y_final {t T η2 bt L ε X : ℝ} (hL : 0 < L) (ht : |t - 1| ≤ 120 * ε)
    (hX : X = t * (T + η2) + bt / (-(2 * L))) (hη : |η2| ≤ ε) (h1 : 1 / 2 ≤ T + η2)
    (h2 : T + η2 ≤ 3 / 2) {B : ℝ} (hbt : |bt| / (2 * L) ≤ B) :
    |X - T| ≤ 181 * ε + B := by
  rw [hX, show t * (T + η2) + bt / (-(2 * L)) - T =
    (t - 1) * (T + η2) + η2 - bt / (2 * L) by field_simp; ring]
  have hA : |(t - 1) * (T + η2)| ≤ 120 * ε * (3 / 2) := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < T + η2 by linarith)]
    nlinarith [abs_nonneg (t - 1)]
  have hB : |bt / (2 * L)| ≤ B := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 * L by linarith)]; exact hbt
  calc |(t - 1) * (T + η2) + η2 - bt / (2 * L)|
      ≤ |(t - 1) * (T + η2)| + |η2| + |bt / (2 * L)| := by
        refine (abs_sub _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ 120 * ε * (3 / 2) + ε + B := by gcongr
    _ = 181 * ε + B := by ring

theorem debyeSJ_debyeXi {s₂ : ℝ} (hs₂ : s₂ < 0) {s : ℝ} (hs : s ≤ s₂ / 2) :
    debyeSJ hs₂ (debyeXi (-1) s) = s := by
  have h := (debyeIsoJ (show s₂ / 2 < 0 by linarith)).symm_apply_apply s
  rw [show (debyeIsoJ (show s₂ / 2 < 0 by linarith)) s = debyeXiGlue (s₂ / 2) s from rfl,
    debyeXiGlue_of_le hs] at h
  exact h

/-- **DLMF 10.19.3** (second line): for fixed `α > 0`, as `ν → ∞` through positive reals,
`Y_ν(ν sech α) = −e^{ν(α − tanh α)}/(½πν tanh α)^{1/2} (∑_{k<n} (−1)ᵏU_k(coth α)/νᵏ + O(ν^{−n}))`
(`Y_ν` real on `(0, ∞)`). -/
theorem dlmf_10_19_3_Y {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    ∃ K : ℝ, ∀ᶠ ν : ℝ in atTop,
      |-(besselY ν ((ν / Real.cosh α : ℝ) : ℂ)).re * √(π * ν * Real.tanh α / 2) *
          Real.exp (-(ν * (α - Real.tanh α))) - debyeTm n ν (Real.tanh α)⁻¹| ≤ K / ν ^ n := by
  -- the points
  set s := -Real.log (Real.cosh α)
  set s' := -Real.log (Real.cosh (α / 2))
  have hcosh : Real.cosh (α / 2) < Real.cosh α := by
    rw [Real.cosh_lt_cosh, abs_of_pos (by linarith), abs_of_pos hα]; linarith
  have hc1 : 1 < Real.cosh (α / 2) := Real.one_lt_cosh.2 (by linarith)
  have hss' : s < s' := by
    simp only [s, s']
    linarith [Real.log_lt_log (by linarith) hcosh]
  have hs'0 : s' < 0 := by simp only [s']; linarith [Real.log_pos hc1]
  set s₂ := s' / 2
  have hs₂ : s₂ < 0 := by simp only [s₂]; linarith
  have hs's₂ : s' < s₂ := by simp only [s₂]; linarith
  -- the data on `(−∞, ξ(s₂))`
  have hq2 : 0 < debyeQ (-1) s₂ := debyeQ_pos (debye_one_sub_exp_pos hs₂)
  have hle : ∀ ξ ∈ Iio (debyeXi (-1) s₂), debyeSJ hs₂ ξ ≤ s₂ := fun ξ hξ =>
    debyeSJ_le hs₂ (le_of_lt hξ)
  have hneg : ∀ ξ ∈ Iio (debyeXi (-1) s₂), debyeSJ hs₂ ξ < 0 := fun ξ hξ =>
    lt_of_le_of_lt (hle ξ hξ) hs₂
  obtain ⟨C2, ν2, hC2, hν2, hside⟩ := debye_side2 hn (debyeCaseIData_J hs₂ n)
    (M := (debyeQ (-1) s₂)⁻¹)
    (fun ξ hξ => ⟨(inv_pos.2 (debyeQ_pos (debye_one_sub_exp_pos (hneg ξ hξ)))).le,
      inv_anti₀ hq2 (debyeQ_neg_anti (hle ξ hξ))⟩)
    (fun b => ⟨min b (debyeXi (-1) s₂) - 1, by
      simp only [mem_Iio]; linarith [min_le_right b (debyeXi (-1) s₂)], by
      linarith [min_le_left b (debyeXi (-1) s₂)]⟩)
  obtain ⟨CI, νI, hCI, hνI, hI⟩ := debye_I_relations hn
  obtain ⟨KA, νA, hKA, hνA, hA⟩ := debye_alt_product hn
  obtain ⟨KY, hKY⟩ := abs_besselY_sech_le (half_pos hα)
  set C := max CI (max C2 KA)
  set q' := Real.tanh (α / 2)
  set Bb := 2 * (√q' * |KY| + 9)
  set δ := debyeXi (-1) s' - debyeXi (-1) s
  have hδ : 0 < δ := by
    simp only [δ]
    linarith [strictMonoOn_debyeXi_neg (show s ∈ Iio (0 : ℝ) by simp only [mem_Iio]; linarith)
      (show s' ∈ Iio (0 : ℝ) from hs'0) hss']
  refine ⟨181 * C + 2 * Bb, ?_⟩
  have hΓ1 : ∀ᶠ ν : ℝ in atTop, gammaStarR ν ≤ 2 :=
    tendsto_gammaStarR.eventually (ge_mem_nhds (by norm_num))
  have hΓ2 : ∀ᶠ ν : ℝ in atTop, 1 / 2 ≤ gammaStarR ν :=
    tendsto_gammaStarR.eventually (le_mem_nhds (by norm_num))
  have hε : ∀ᶠ ν : ℝ in atTop, C / ν ^ n ≤ 1 / 64 :=
    ((tendsto_const_nhds (x := C)).div_atTop (tendsto_pow_atTop (by omega))).eventually
      (ge_mem_nhds (by norm_num))
  filter_upwards [hΓ1, hΓ2, hε, eventually_exp_small hδ n,
    eventually_ge_atTop (max (max νI ν2) (max νA 2))] with ν hΓν1 hΓν2 hεν hexp hν
  have hν1 : 1 ≤ ν := le_trans hνI (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hν))
  have hν0 : 0 < ν := by linarith
  have hνI' : νI ≤ ν := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hν)
  have hν2' : ν2 ≤ ν := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hν)
  have hνA' : νA ≤ ν := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hν)
  set ε := C / ν ^ n
  have hε0 : 0 ≤ ε := by positivity
  have hCI' : CI / ν ^ n ≤ ε := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  have hC2' : C2 / ν ^ n ≤ ε :=
    div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
  have hKA' : KA / ν ^ n ≤ ε :=
    div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
  obtain ⟨cI, hI1, hI2⟩ := hI ν hνI'
  -- the Bessel side
  set Φ := fun ξ => debyePhiY ν (debyeSJ hs₂ ξ)
  have hLG : IsLGSolution (Iio (debyeXi (-1) s₂)) (fun _ => ν ^ 2)
      (fun ξ => debyePsi (debyeQ (-1) (debyeSJ hs₂ ξ))) (fun ξ => Real.exp (-(ν * ξ)) * Φ ξ) := by
    have h := isLGSolution_debyeODE (σ := -1) (ν := ν) (F := besselY ν)
      (isODESolution_besselY (ν : ℂ)) (a := (ν : ℂ)) (c := 1) (by push_cast; ring) isOpen_Iio
      (fun ξ hξ => hasDerivAt_debyeSJ hs₂ (le_of_lt hξ))
      (fun ξ hξ => debye_one_sub_exp_pos (hneg ξ hξ))
      (fun ξ _ => by
        rw [show (ν : ℂ) * ((Real.exp (debyeSJ hs₂ ξ) : ℝ) : ℂ) =
          ((ν * Real.exp (debyeSJ hs₂ ξ) : ℝ) : ℂ) by push_cast; ring]
        exact ofReal_mem_slitPlane_pos (mul_pos hν0 (Real.exp_pos _)))
    refine h.congr_eqOn isOpen_Iio fun ξ hξ => ?_
    simp only [Φ, debyePhiY, debyeODEW, one_mul, debyeXi_debyeSJ hs₂ (le_of_lt hξ)]
    rw [show (ν : ℂ) * ((Real.exp (debyeSJ hs₂ ξ) : ℝ) : ℂ) =
      ((ν * Real.exp (debyeSJ hs₂ ξ) : ℝ) : ℂ) by push_cast; ring]
    have := Real.exp_pos (ν * ξ)
    rw [mul_comm (Real.exp (-(ν * ξ))), mul_assoc, mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, mul_one]
  obtain ⟨a, b, η1, η2, hrep, -⟩ := hside ν hν2' Φ hLG
  -- the limit at `−∞`
  have hrel : |debyeL0Y ν - a * debyeTm n ν 1| ≤ |a| * ε := by
    have hΦ : Tendsto Φ atBot (𝓝 (debyeL0Y ν)) :=
      (tendsto_debyePhiY_atBot hν0).comp (tendsto_debyeSJ_atBot hs₂)
    set bt := fun ξ => b * (Real.exp (2 * ν * ξ) * (debyeT n ν (debyeQ (-1) (debyeSJ hs₂ ξ))⁻¹ + η1 ξ))
    have hbt : Tendsto bt atBot (𝓝 0) := by
      have he : Tendsto (fun ξ => |b| * (3 / 2) * Real.exp (2 * ν * ξ)) atBot (𝓝 0) := by
        have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot
          (by positivity : 0 < 2 * ν))).const_mul (|b| * (3 / 2))
        simpa [Function.comp_def] using this
      refine squeeze_zero_norm' ?_ he
      filter_upwards [eventually_lt_atBot (debyeXi (-1) s₂)] with ξ hξ
      obtain ⟨-, -, -, h1, h2, -, -⟩ := hrep ξ hξ
      rw [Real.norm_eq_abs]
      exact debye_abs_mul_exp_le (Real.exp_pos _) h1 h2
    have hT := ((continuous_debyeTm n ν).tendsto 1).comp (tendsto_debyeP_J_atBot hs₂)
    have hΦbt : Tendsto (fun ξ => Φ ξ - bt ξ) atBot (𝓝 (debyeL0Y ν)) := by
      simpa using hΦ.sub hbt
    refine abs_sub_le_of_tendsto hΦbt hT ?_
    filter_upwards [eventually_lt_atBot (debyeXi (-1) s₂)] with ξ hξ
    obtain ⟨e, -, h2, -⟩ := hrep ξ hξ
    simp only [Function.comp_apply]
    rw [e, show a * (debyeTm n ν (debyeQ (-1) (debyeSJ hs₂ ξ))⁻¹ + η2 ξ) + bt ξ - bt ξ -
      a * debyeTm n ν (debyeQ (-1) (debyeSJ hs₂ ξ))⁻¹ = a * η2 ξ by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (h2.trans hC2') (abs_nonneg _)
  -- the constant `a`
  have hL0 : 0 < debyeL0 ν := by
    unfold debyeL0
    have := Real.Gamma_pos_of_pos (show 0 < ν + 1 by linarith)
    have := Real.rpow_pos_of_pos hν0 ν
    positivity
  have hLinf : 0 < debyeLinf ν := by unfold debyeLinf; have := Real.pi_pos; positivity
  have hr := debyeLinf_div_L0 hν0
  have ht := debye_Y_const_algebra hL0 hLinf (by rw [hr]; exact hΓν2) (by rw [hr]; exact hΓν1)
    hε0 hεν (debyeL0Y_eq hν0) (hI1.trans (by gcongr)) (hI2.trans (by gcongr))
    ((hA ν hνA').trans hKA') hrel
  set t := a / (-(2 * debyeLinf ν))
  have hLinf1 : debyeLinf ν ≤ 1 := by
    unfold debyeLinf
    rw [div_le_one (Real.sqrt_pos.2 (by positivity))]
    exact Real.one_le_sqrt.2 (by nlinarith [Real.pi_gt_three])
  have hat : a = -(2 * debyeLinf ν) * t := by simp only [t]; field_simp
  have ht3 : |t| ≤ 3 := by
    have h := ht.trans (show 120 * ε ≤ 120 * (1 / 64) by linarith)
    rw [abs_le] at h ⊢; constructor <;> linarith
  have ha6 : |a| ≤ 6 := by
    rw [hat, abs_mul, abs_neg, abs_of_pos (show (0 : ℝ) < 2 * debyeLinf ν by positivity)]
    nlinarith [abs_nonneg t]
  -- the bound on `b` at `ξ' = ξ(s')`
  have hξ'I : debyeXi (-1) s' ∈ Iio (debyeXi (-1) s₂) :=
    strictMonoOn_debyeXi_neg (show s' ∈ Iio (0 : ℝ) from hs'0)
      (show s₂ ∈ Iio (0 : ℝ) from hs₂) hs's₂
  have hS' : debyeSJ hs₂ (debyeXi (-1) s') = s' := debyeSJ_debyeXi hs₂ (by simp only [s₂]; linarith)
  have hΦ' : |Φ (debyeXi (-1) s')| ≤ √q' * |KY| := by
    simp only [Φ, hS', debyePhiY]
    rw [debyeQ_neg_sech (half_pos hα), debyeXi_neg_sech (half_pos hα)]
    have hY := hKY ν hν1
    rw [show Real.exp s' = (Real.cosh (α / 2))⁻¹ by
      simp only [s']; rw [Real.exp_neg, Real.exp_log (Real.cosh_pos _)]]
    rw [show ν * (Real.cosh (α / 2))⁻¹ = ν / Real.cosh (α / 2) by ring]
    have h1 : |(besselY ν ((ν / Real.cosh (α / 2) : ℝ) : ℂ)).re| ≤
        |KY| * Real.exp (ν * (α / 2 - Real.tanh (α / 2))) :=
      (Complex.abs_re_le_norm _).trans (hY.trans (by gcongr; exact le_abs_self _))
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (Real.exp_pos (ν * (Real.tanh (α / 2) - α / 2)))]
    calc √q' * |(besselY ν ((ν / Real.cosh (α / 2) : ℝ) : ℂ)).re| *
          Real.exp (ν * (Real.tanh (α / 2) - α / 2))
        ≤ √q' * (|KY| * Real.exp (ν * (α / 2 - Real.tanh (α / 2)))) *
          Real.exp (ν * (Real.tanh (α / 2) - α / 2)) := by gcongr
      _ = √q' * |KY| := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add]; ring_nf; simp
  obtain ⟨e', -, -, h1', h2', h3', h4'⟩ := hrep _ hξ'I
  have hb : |b| * Real.exp (2 * ν * debyeXi (-1) s') ≤ Bb :=
    debye_b_bound (Real.exp_pos _) h3' h4' h1' h2' ha6 hΦ' e'
  -- the point `ξ = tanh α − α`
  have hξI : debyeXi (-1) s ∈ Iio (debyeXi (-1) s₂) :=
    strictMonoOn_debyeXi_neg (show s ∈ Iio (0 : ℝ) by simp only [mem_Iio]; linarith)
      (show s₂ ∈ Iio (0 : ℝ) from hs₂) (by linarith)
  have hS : debyeSJ hs₂ (debyeXi (-1) s) = s := debyeSJ_debyeXi hs₂ (by simp only [s₂]; linarith)
  obtain ⟨e, -, hη2, h1, h2, h3, h4⟩ := hrep _ hξI
  have hqs : debyeQ (-1) s = Real.tanh α := debyeQ_neg_sech hα
  have hxs : debyeXi (-1) s = Real.tanh α - α := debyeXi_neg_sech hα
  simp only [hS, hqs] at e h1 h2 h3 h4
  have hΦs : Φ (debyeXi (-1) s) = √(Real.tanh α) *
      (besselY ν ((ν / Real.cosh α : ℝ) : ℂ)).re * Real.exp (ν * (Real.tanh α - α)) := by
    show debyePhiY ν (debyeSJ hs₂ (debyeXi (-1) s)) = _
    rw [hS]
    simp only [debyePhiY, hqs, hxs]
    rw [show Real.exp s = (Real.cosh α)⁻¹ by
      simp only [s]; rw [Real.exp_neg, Real.exp_log (Real.cosh_pos _)]]
    rw [show ν * (Real.cosh α)⁻¹ = ν / Real.cosh α by ring]
  rw [hΦs] at e
  set T := debyeTm n ν (Real.tanh α)⁻¹
  set bt := b * (Real.exp (2 * ν * debyeXi (-1) s) * (debyeT n ν (Real.tanh α)⁻¹ +
    η1 (debyeXi (-1) s)))
  have hsq : √(π * ν * Real.tanh α / 2) = √(π * ν / 2) * √(Real.tanh α) := by
    rw [← Real.sqrt_mul (by positivity)]; ring_nf
  have hL : √(π * ν / 2) * (2 * debyeLinf ν) = 1 := by
    have h2 : √(2 * π * ν) = 2 * √(π * ν / 2) := by
      rw [show 2 * π * ν = 2 ^ 2 * (π * ν / 2) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    have h0 : 0 < √(π * ν / 2) := Real.sqrt_pos.2 (by positivity)
    rw [debyeLinf, h2]
    field_simp
  have hkey : -(besselY ν ((ν / Real.cosh α : ℝ) : ℂ)).re * √(π * ν * Real.tanh α / 2) *
      Real.exp (-(ν * (α - Real.tanh α))) = t * (T + η2 (debyeXi (-1) s)) + bt / (-(2 * debyeLinf ν)) := by
    have h0 : 2 * debyeLinf ν ≠ 0 := by positivity
    have hsL : √(π * ν / 2) = 1 / (2 * debyeLinf ν) := by rw [eq_div_iff h0]; exact hL
    rw [hsq, hsL, show -(ν * (α - Real.tanh α)) = ν * (Real.tanh α - α) by ring]
    have e2 : √(Real.tanh α) * (besselY ν ((ν / Real.cosh α : ℝ) : ℂ)).re *
        Real.exp (ν * (Real.tanh α - α)) = a * (T + η2 (debyeXi (-1) s)) + bt := e
    rw [hat] at e2
    field_simp
    linear_combination (-1 : ℝ) * e2
  have hbtB : |bt| / (2 * debyeLinf ν) ≤ 2 * Bb / ν ^ n := by
    have hbt1 : |bt| ≤ (3 / 2) * Bb * Real.exp (-(2 * δ * ν)) := by
      have hsplit : Real.exp (2 * ν * debyeXi (-1) s) =
          Real.exp (2 * ν * debyeXi (-1) s') * Real.exp (-(2 * δ * ν)) := by
        rw [← Real.exp_add]; congr 1; simp only [δ]; ring
      calc |bt| ≤ |b| * (3 / 2) * Real.exp (2 * ν * debyeXi (-1) s) :=
            debye_abs_mul_exp_le (Real.exp_pos _) h1 h2
        _ = (3 / 2) * (|b| * Real.exp (2 * ν * debyeXi (-1) s')) * Real.exp (-(2 * δ * ν)) := by
            rw [hsplit]; ring
        _ ≤ (3 / 2) * Bb * Real.exp (-(2 * δ * ν)) := by gcongr
    have hBb : 0 ≤ Bb := by simp only [Bb]; positivity
    have hsL : 1 / (2 * debyeLinf ν) = √(π * ν / 2) := by
      rw [div_eq_iff (by positivity)]; linarith [hL]
    calc |bt| / (2 * debyeLinf ν) = |bt| * √(π * ν / 2) := by rw [← hsL]; ring
      _ ≤ (3 / 2) * Bb * Real.exp (-(2 * δ * ν)) * √(π * ν / 2) := by gcongr
      _ = (3 / 2) * Bb * (Real.exp (-(2 * δ * ν)) * √(π * ν / 2)) := by ring
      _ ≤ (3 / 2) * Bb * (1 / ν ^ n) := by gcongr
      _ ≤ 2 * Bb / ν ^ n := by
          rw [mul_one_div]; gcongr; linarith
  have := debye_Y_final hLinf ht hkey (hη2.trans hC2') h3 h4 hbtB
  calc _ ≤ 181 * ε + 2 * Bb / ν ^ n := this
    _ = (181 * C + 2 * Bb) / ν ^ n := by simp only [ε]; ring
end Azurite.DLMF
