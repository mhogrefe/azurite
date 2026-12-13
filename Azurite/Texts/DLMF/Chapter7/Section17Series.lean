/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section17Taylor

@[expose] public section

/-!
# §7.17(ii): the Maclaurin series of `inverf` (DLMF 7.17.2, 7.17.2_5)

Write `T = √π/2` and `y(t) = inverf(t/T)`. Then `y′ = e^{y²}`, so
`y^{(k+1)} = Pₖ(y) e^{(k+1)y²}`, where `P₀ = 1` and `Pₖ₊₁ = Pₖ′ + 2(k+1)X Pₖ` (`inverfPoly`). The
`Pₖ` have nonnegative coefficients, so `y` is absolutely monotone on `[0, T)`, and by
`hasSum_absTaylor` its Taylor series converges to `y` on `(−T, T)`, i.e. on DLMF's `|x| < 1`.

The same holds for `y′ = e^{y²}` and for `I = ∫₀ᵗ y = (1 − e^{−y²})/2`. Then
`y′ · (1 − 2I) = 1`. Comparing coefficients (Cauchy product, `eq_zero_of_hasSum_zero`) gives the
recursion 7.17.2_5 for the odd Taylor coefficients `aₘ`, which are `inverfCoeff m`.
-/

open Filter Topology Set Finset Polynomial
open scoped Real

namespace Azurite.DLMF

/-- `T = √π/2`. -/
noncomputable def inverfT : ℝ := √π / 2

theorem inverfT_pos : 0 < inverfT := by
  unfold inverfT; have := Real.sqrt_pos.2 Real.pi_pos; positivity

/-- `y(t) = inverf(t/T)`. -/
noncomputable def inverfY (t : ℝ) : ℝ := inverf (t / inverfT)

theorem div_inverfT_mem {t : ℝ} (ht : t ∈ Ioo (-inverfT) inverfT) :
    t / inverfT ∈ Ioo (-1 : ℝ) 1 := by
  have h := inverfT_pos
  constructor
  · rw [lt_div_iff₀ h]; linarith [ht.1]
  · rw [div_lt_one h]; exact ht.2

theorem hasDerivAt_inverfY {t : ℝ} (ht : t ∈ Ioo (-inverfT) inverfT) :
    HasDerivAt inverfY (Real.exp (inverfY t ^ 2)) t := by
  have h := (hasDerivAt_inverf (div_inverfT_mem ht)).comp t ((hasDerivAt_id t).div_const inverfT)
  have hT := inverfT_pos
  have e : √π / 2 * Real.exp (inverf (t / inverfT) ^ 2) * (1 / inverfT) =
      Real.exp (inverfY t ^ 2) := by
    simp only [inverfY]
    have : √π / 2 = inverfT := rfl
    rw [this]; field_simp
  rw [e] at h
  exact h

theorem inverfY_neg (t : ℝ) : inverfY (-t) = -inverfY t := by
  simp only [inverfY, neg_div, inverf_neg]

theorem inverfY_zero : inverfY 0 = 0 := by simp [inverfY, inverf_zero]

theorem inverfY_nonneg {t : ℝ} (ht : t ∈ Ico 0 inverfT) : 0 ≤ inverfY t := by
  have h := inverfT_pos
  exact inverf_nonneg ⟨div_nonneg ht.1 h.le, (div_lt_one h).2 ht.2⟩

/-- `P₀ = 1`, `Pₖ₊₁ = Pₖ′ + 2(k+1) X Pₖ`. -/
noncomputable def inverfPoly : ℕ → ℝ[X]
  | 0 => 1
  | k + 1 => derivative (inverfPoly k) + C (2 * ((k : ℝ) + 1)) * X * inverfPoly k

theorem inverfPoly_coeff_nonneg : ∀ k n, 0 ≤ (inverfPoly k).coeff n
  | 0, n => by
    simp only [inverfPoly, coeff_one]
    split_ifs <;> norm_num
  | k + 1, n => by
    simp only [inverfPoly, coeff_add, coeff_derivative, mul_assoc, coeff_C_mul]
    have h1 := inverfPoly_coeff_nonneg k (n + 1)
    have h2 : 0 ≤ (X * inverfPoly k).coeff n := by
      rcases n with _ | n
      · simp
      · rw [coeff_X_mul]; exact inverfPoly_coeff_nonneg k n
    have : (0 : ℝ) ≤ 2 * (k + 1) := by positivity
    positivity

theorem eval_nonneg_of_coeff {p : ℝ[X]} (hp : ∀ n, 0 ≤ p.coeff n) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ p.eval x := by
  rw [eval_eq_sum_range]
  exact sum_nonneg fun i _ => mul_nonneg (hp i) (pow_nonneg hx i)

/-- The derivatives of `y`: `f 0 = y`, `f (k+1) = Pₖ(y) e^{(k+1)y²}`. -/
noncomputable def inverfFam : ℕ → ℝ → ℝ
  | 0 => inverfY
  | k + 1 => fun t => (inverfPoly k).eval (inverfY t) * Real.exp ((k + 1) * inverfY t ^ 2)

theorem hasDerivAt_inverfFam (k : ℕ) {t : ℝ} (ht : t ∈ Ioo (-inverfT) inverfT) :
    HasDerivAt (inverfFam k) (inverfFam (k + 1) t) t := by
  have hy := hasDerivAt_inverfY ht
  rcases k with _ | k
  · simp only [inverfFam, inverfPoly, eval_one, one_mul, Nat.cast_zero, zero_add]
    exact hy
  · have hQ := (Polynomial.hasDerivAt (inverfPoly k) (inverfY t)).comp t hy
    have hE := ((hy.pow 2).const_mul ((k : ℝ) + 1)).exp
    have := hQ.mul hE
    refine this.congr_deriv ?_
    show _ = (inverfPoly (k + 1)).eval (inverfY t) *
      Real.exp ((((k + 1 : ℕ) : ℝ) + 1) * inverfY t ^ 2)
    simp only [inverfPoly, eval_add, eval_mul, eval_C, eval_X, Pi.pow_apply, Function.comp_apply]
    push_cast
    have e : Real.exp (((k : ℝ) + 1 + 1) * inverfY t ^ 2) =
        Real.exp (inverfY t ^ 2) * Real.exp (((k : ℝ) + 1) * inverfY t ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]
    ring

theorem inverfFam_absMono : AbsMono inverfFam inverfT := by
  refine ⟨fun k t ht => hasDerivAt_inverfFam k ht, fun k t ht => ?_⟩
  rcases k with _ | k
  · exact inverfY_nonneg ht
  · exact mul_nonneg (eval_nonneg_of_coeff (inverfPoly_coeff_nonneg k) (inverfY_nonneg ht))
      (Real.exp_pos _).le

theorem inverfFam_one (t : ℝ) : inverfFam 1 t = Real.exp (inverfY t ^ 2) := by
  simp [inverfFam, inverfPoly]

/-- `I(t) = ∫₀ᵗ y = (1 − e^{−y²})/2`, followed by `y, y′, …`. -/
noncomputable def inverfIFam : ℕ → ℝ → ℝ
  | 0 => fun t => (1 - Real.exp (-inverfY t ^ 2)) / 2
  | k + 1 => inverfFam k

theorem inverfIFam_absMono : AbsMono inverfIFam inverfT := by
  refine ⟨fun k t ht => ?_, fun k t ht => ?_⟩
  · rcases k with _ | k
    · have hy := hasDerivAt_inverfY ht
      have := (((hy.pow 2).neg).exp.const_sub 1).div_const 2
      simp only [inverfIFam, inverfFam]
      convert this using 1
      have : Real.exp (-inverfY t ^ 2) * Real.exp (inverfY t ^ 2) = 1 := by
        rw [← Real.exp_add]; simp
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      linear_combination (-inverfY t) * this
    · exact inverfFam_absMono.1 k t ht
  · rcases k with _ | k
    · simp only [inverfIFam]
      have : Real.exp (-inverfY t ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      linarith
    · exact inverfFam_absMono.2 k t ht

/-- The Taylor series of `y`, `y′`, `I` on `(−T, T)`. -/
theorem inverf_three_series {t : ℝ} (ht : t ∈ Ioo (-inverfT) inverfT) :
    HasSum (fun k => inverfFam k 0 * t ^ k / k.factorial) (inverfY t) ∧
      HasSum (fun k => inverfFam (k + 1) 0 * t ^ k / k.factorial) (Real.exp (inverfY t ^ 2)) ∧
      HasSum (fun k => inverfIFam k 0 * t ^ k / k.factorial)
        ((1 - Real.exp (-inverfY t ^ 2)) / 2) := by
  have hpar : ∀ s ∈ Ioo (-inverfT) inverfT, inverfFam 0 (-s) = -1 * inverfFam 0 s :=
    fun s _ => by simp [inverfFam, inverfY_neg]
  refine ⟨hasSum_absTaylor inverfFam_absMono (by norm_num) hpar ht, ?_, ?_⟩
  · have h := hasSum_absTaylor inverfFam_absMono.shift (ε := 1) (by norm_num) (fun s hs => by
      have := inverfFam_absMono.parity hpar 1 s hs
      simpa using this) ht
    simpa [inverfFam_one] using h
  · exact hasSum_absTaylor inverfIFam_absMono (ε := 1) (by norm_num)
      (fun s _ => by simp [inverfIFam, inverfY_neg]) ht

/-! ### Comparing coefficients -/

/-- The coefficients of `y′`. -/
noncomputable def inverfα (k : ℕ) : ℝ := inverfFam (k + 1) 0 / k.factorial

/-- The coefficients of `1 − 2I`. -/
noncomputable def inverfγ (k : ℕ) : ℝ :=
  if k = 0 then 1 else -2 * (inverfIFam k 0 / k.factorial)

/-- The coefficients of `y′ (1 − 2I)`. -/
noncomputable def inverfD (n : ℕ) : ℝ := ∑ k ∈ range (n + 1), inverfα k * inverfγ (n - k)

theorem inverfIFam_zero_zero : inverfIFam 0 0 = 0 := by simp [inverfIFam, inverfY_zero]

theorem inverfα_series {t : ℝ} (ht : t ∈ Ico 0 inverfT) :
    HasSum (fun k => inverfα k * t ^ k) (Real.exp (inverfY t ^ 2)) ∧
      Summable fun k => ‖inverfα k * t ^ k‖ := by
  have hT := inverfT_pos
  have htI : t ∈ Ioo (-inverfT) inverfT := ⟨by linarith [ht.1], ht.2⟩
  have hα : HasSum (fun k => inverfα k * t ^ k) (Real.exp (inverfY t ^ 2)) :=
    (inverf_three_series htI).2.1.congr_fun fun k => by simp only [inverfα]; ring
  have hαn : ∀ k, 0 ≤ inverfα k * t ^ k := fun k =>
    mul_nonneg (div_nonneg (inverfFam_absMono.2 (k + 1) 0 ⟨le_rfl, hT⟩) (by positivity))
      (pow_nonneg ht.1 k)
  exact ⟨hα, hα.summable.congr fun k => (Real.norm_of_nonneg (hαn k)).symm⟩

theorem inverfγ_series {t : ℝ} (ht : t ∈ Ico 0 inverfT) :
    HasSum (fun k => inverfγ k * t ^ k) (Real.exp (-inverfY t ^ 2)) ∧
      Summable fun k => ‖inverfγ k * t ^ k‖ := by
  have hT := inverfT_pos
  have htI : t ∈ Ioo (-inverfT) inverfT := ⟨by linarith [ht.1], ht.2⟩
  have S3 := (inverf_three_series htI).2.2
  have hGn : ∀ k, 0 ≤ inverfIFam k 0 * t ^ k / k.factorial := fun k =>
    div_nonneg (mul_nonneg (inverfIFam_absMono.2 k 0 ⟨le_rfl, hT⟩) (pow_nonneg ht.1 k))
      (by positivity)
  have hγ : HasSum (fun k => inverfγ k * t ^ k) (Real.exp (-inverfY t ^ 2)) := by
    have := (hasSum_ite_eq 0 (1 : ℝ)).sub (S3.mul_left 2)
    rw [show 1 - 2 * ((1 - Real.exp (-inverfY t ^ 2)) / 2) = Real.exp (-inverfY t ^ 2) by ring]
      at this
    refine this.congr_fun fun k => ?_
    rcases k with _ | k
    · simp [inverfγ, inverfIFam_zero_zero]
    · simp only [inverfγ, Nat.add_one_ne_zero, ↓reduceIte]; ring
  refine ⟨hγ, ?_⟩
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
    ((summable_of_ne_finset_zero (s := {0}) (f := fun k : ℕ => if k = 0 then (1 : ℝ) else 0)
      (fun k hk => by simp at hk; simp [hk])).add (S3.summable.mul_left 2))
  rcases k with _ | k
  · simp [inverfγ, inverfIFam_zero_zero]
  · have h1 := hGn (k + 1)
    have e : inverfγ (k + 1) * t ^ (k + 1) =
        -(2 * (inverfIFam (k + 1) 0 * t ^ (k + 1) / ↑(k + 1).factorial)) := by
      simp only [inverfγ, Nat.add_one_ne_zero, ↓reduceIte]; ring
    rw [e, norm_neg, Real.norm_of_nonneg (by positivity)]
    simp

theorem inverf_cauchy {t : ℝ} (ht : t ∈ Ico 0 inverfT) :
    HasSum (fun n => inverfD n * t ^ n) 1 ∧
      Summable fun n =>
        ‖∑ k ∈ range (n + 1), inverfα k * t ^ k * (inverfγ (n - k) * t ^ (n - k))‖ := by
  obtain ⟨hα, hαs⟩ := inverfα_series ht
  obtain ⟨hγ, hγs⟩ := inverfγ_series ht
  constructor
  swap
  · exact summable_norm_sum_mul_range_of_summable_norm (f := fun k => inverfα k * t ^ k)
      (g := fun k => inverfγ k * t ^ k) hαs hγs
  have h := hasSum_sum_range_mul_of_summable_norm (f := fun k => inverfα k * t ^ k)
    (g := fun k => inverfγ k * t ^ k) hαs hγs
  have e : (∑' n, inverfα n * t ^ n) * ∑' n, inverfγ n * t ^ n = 1 := by
    rw [hα.tsum_eq, hγ.tsum_eq, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [e] at h
  refine h.congr_fun fun n => ?_
  simp only [inverfD, sum_mul]
  refine sum_congr rfl fun k hk => ?_
  have hk : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
  rw [show t ^ n = t ^ k * t ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' hk]]
  ring

/-- `D₀ = 1`, `Dₙ₊₁ = 0`. -/
theorem inverfD_eq : inverfD 0 = 1 ∧ ∀ n, inverfD (n + 1) = 0 := by
  have hT := inverfT_pos
  set ρ := inverfT / 2
  have hρ : 0 < ρ := by positivity
  have hρT : ρ < inverfT := by simp only [ρ]; linarith
  set e : ℕ → ℝ := fun n => inverfD n - if n = 0 then 1 else 0
  have hsum : ∀ t ∈ Ioo 0 ρ, HasSum (fun n => e n * t ^ n) 0 := by
    intro t ht
    have := (inverf_cauchy ⟨ht.1.le, ht.2.trans hρT⟩).1.sub (hasSum_ite_eq 0 (1 : ℝ))
    simp only [sub_self] at this
    refine this.congr_fun fun n => ?_
    rcases n with _ | n <;> simp [e]
  have hs : Summable fun n => |e n| * ρ ^ n := by
    have h2 := (inverf_cauchy ⟨hρ.le, hρT⟩).2
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (h2.add (summable_of_ne_finset_zero (s := {0})
        (f := fun n : ℕ => if n = 0 then (1 : ℝ) else 0)
        (fun k hk => by simp at hk; simp [hk])))
    have e1 : ∑ k ∈ range (n + 1), inverfα k * ρ ^ k * (inverfγ (n - k) * ρ ^ (n - k)) =
        inverfD n * ρ ^ n := by
      simp only [inverfD, sum_mul]
      refine sum_congr rfl fun k hk => ?_
      have hk : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
      rw [show ρ ^ n = ρ ^ k * ρ ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' hk]]
      ring
    rw [e1, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hρ n)]
    rcases n with _ | n
    · simp only [e, ↓reduceIte, pow_zero, mul_one]
      have := abs_sub (inverfD 0) 1
      simp at this ⊢; linarith
    · simp [e]
  have h0 := eq_zero_of_hasSum_zero hρ hs hsum
  refine ⟨?_, fun n => ?_⟩
  · have := h0 0; simp only [e, ↓reduceIte] at this; linarith
  · have := h0 (n + 1); simpa [e] using this

/-- The Taylor coefficients `c k = y^{(k)}(0)/k!`. -/
noncomputable def inverfC (k : ℕ) : ℝ := inverfFam k 0 / k.factorial

theorem inverfFam_even_zero (n : ℕ) : inverfFam (2 * n) 0 = 0 := by
  have hpar : ∀ s ∈ Ioo (-inverfT) inverfT, inverfFam 0 (-s) = -1 * inverfFam 0 s :=
    fun s _ => by simp [inverfFam, inverfY_neg]
  have := inverfFam_absMono.parity hpar (2 * n) 0 ⟨by linarith [inverfT_pos], inverfT_pos⟩
  rw [neg_zero, pow_mul] at this
  norm_num at this
  linarith

theorem inverfC_even (n : ℕ) : inverfC (2 * n) = 0 := by
  simp [inverfC, inverfFam_even_zero]

theorem inverfC_one : inverfC 1 = 1 := by
  simp [inverfC, inverfFam_one, inverfY_zero]

theorem inverfα_eq (k : ℕ) : inverfα k = (k + 1) * inverfC (k + 1) := by
  simp only [inverfα, inverfC, Nat.factorial_succ]; push_cast
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem inverfγ_succ (j : ℕ) : inverfγ (j + 1) = -2 * inverfC j / (j + 1) := by
  simp only [inverfγ, Nat.add_one_ne_zero, ↓reduceIte, inverfIFam, inverfC, Nat.factorial_succ]
  push_cast
  have : (j.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem sum_range_two_mul' (f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ range (2 * N), f k = ∑ n ∈ range N, (f (2 * n) + f (2 * n + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

/-- The recursion for the odd Taylor coefficients. -/
theorem inverfC_rec (m : ℕ) :
    inverfC (2 * (m + 1) + 1) = (∑ n ∈ range (m + 1),
      (2 * n + 1 : ℝ) / ((m : ℝ) - n + 1) * inverfC (2 * n + 1) * inverfC (2 * (m - n) + 1)) /
        (2 * m + 3) := by
  have h := inverfD_eq.2 (2 * m + 1)
  simp only [inverfD, show 2 * m + 1 + 1 = 2 * (m + 1) by ring] at h
  rw [sum_range_succ, Nat.sub_self, show inverfγ 0 = 1 by simp [inverfγ], mul_one] at h
  rw [show 2 * (m + 1) = 2 * (m + 1) by rfl, sum_range_two_mul'] at h
  have hterm : ∀ n ∈ range (m + 1), inverfα (2 * n) * inverfγ (2 * (m + 1) - 2 * n) +
      inverfα (2 * n + 1) * inverfγ (2 * (m + 1) - (2 * n + 1)) =
      -((2 * n + 1 : ℝ) / ((m : ℝ) - n + 1) * inverfC (2 * n + 1) *
        inverfC (2 * (m - n) + 1)) := by
    intro n hn
    have hn : n ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hn)
    rw [show 2 * (m + 1) - 2 * n = 2 * (m - n) + 1 + 1 by omega,
      show 2 * (m + 1) - (2 * n + 1) = 2 * (m - n) + 1 by omega]
    have e0 : inverfα (2 * n + 1) = 0 := by
      rw [inverfα_eq, show 2 * n + 1 + 1 = 2 * (n + 1) by ring, inverfC_even, mul_zero]
    have hc : ((m - n : ℕ) : ℝ) = (m : ℝ) - n := Nat.cast_sub hn
    have hγ : inverfγ (2 * (m - n) + 1 + 1) =
        -inverfC (2 * (m - n) + 1) / ((m : ℝ) - n + 1) := by
      rw [inverfγ_succ]; push_cast; rw [hc]
      have hnm : (n : ℝ) ≤ m := by exact_mod_cast hn
      have h1 : (m : ℝ) - n + 1 ≠ 0 := by linarith
      have h2 : 2 * ((m : ℝ) - n) + 1 + 1 ≠ 0 := by linarith
      rw [div_eq_div_iff h2 h1]; ring
    rw [e0, zero_mul, add_zero, hγ, inverfα_eq]
    push_cast
    ring
  rw [sum_congr rfl hterm, sum_neg_distrib, inverfα_eq] at h
  have h3 : (2 * m + 3 : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff h3]
  push_cast at h ⊢
  linarith

/-- **DLMF 7.17.2_5**: `a₀ = 1`, `a_{m+1} = (1/(2m+3)) ∑ₙ (2n+1)/(m−n+1) aₙ a_{m−n}`. -/
noncomputable def inverfCoeff : ℕ → ℝ
  | 0 => 1
  | m + 1 => (∑ n ∈ (range (m + 1)).attach,
      (2 * (n : ℕ) + 1 : ℝ) / ((m : ℝ) - (n : ℕ) + 1) * inverfCoeff n * inverfCoeff (m - n)) /
        (2 * m + 3)
  decreasing_by
    all_goals (have := mem_range.1 n.2; omega)

/-- **DLMF 7.17.2_5** (the recursion). -/
theorem dlmf_7_17_2_5 (m : ℕ) :
    inverfCoeff (m + 1) = 1 / (2 * m + 3) * ∑ n ∈ range (m + 1),
      (2 * n + 1 : ℝ) / ((m : ℝ) - n + 1) * inverfCoeff n * inverfCoeff (m - n) := by
  rw [inverfCoeff, sum_attach (range (m + 1)) (fun n => (2 * (n : ℝ) + 1) / ((m : ℝ) - n + 1) *
    inverfCoeff n * inverfCoeff (m - n))]
  ring

theorem inverfCoeff_zero : inverfCoeff 0 = 1 := by rw [inverfCoeff]

theorem inverfCoeff_eq : ∀ m, inverfCoeff m = inverfC (2 * m + 1)
  | 0 => by rw [inverfCoeff_zero, inverfC_one]
  | m + 1 => by
    rw [dlmf_7_17_2_5, inverfC_rec, one_div_mul_eq_div]
    congr 1
    refine sum_congr rfl fun n hn => ?_
    have hn : n ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hn)
    rw [inverfCoeff_eq n, inverfCoeff_eq (m - n)]

/-- **DLMF 7.17.2**: `inverf x = ∑ₘ aₘ t^{2m+1}`, `t = (√π/2) x`, `|x| < 1`. -/
theorem dlmf_7_17_2 {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasSum (fun m => inverfCoeff m * (√π / 2 * x) ^ (2 * m + 1)) (inverf x) := by
  have hT := inverfT_pos
  set t := inverfT * x
  have ht : t ∈ Ioo (-inverfT) inverfT := by
    constructor <;> simp only [t] <;> nlinarith [hx.1, hx.2]
  have h := (inverf_three_series ht).1
  have hy : inverfY t = inverf x := by simp only [inverfY, t]; field_simp
  rw [hy] at h
  have hodd : Function.Injective fun m : ℕ => 2 * m + 1 := fun a b h => by simp at h; omega
  rw [← hodd.hasSum_iff (fun k hk => ?_)] at h
  · refine h.congr_fun fun m => ?_
    simp only [Function.comp_apply, inverfCoeff_eq, inverfC, t, inverfT]
    ring
  · obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n := by
      rcases Nat.even_or_odd k with ⟨n, hn⟩ | ⟨n, hn⟩
      · exact ⟨n, by omega⟩
      · exact absurd ⟨n, hn.symm⟩ hk
    simp [inverfFam_even_zero]

/-- The first coefficients of 7.17.2: `1, 1/3, 7/30, 127/630`. -/
theorem inverfCoeff_values : inverfCoeff 1 = 1 / 3 ∧ inverfCoeff 2 = 7 / 30 ∧
    inverfCoeff 3 = 127 / 630 := by
  have h1 : inverfCoeff 1 = 1 / 3 := by
    rw [dlmf_7_17_2_5]; norm_num [inverfCoeff_zero]
  have h2 : inverfCoeff 2 = 7 / 30 := by
    rw [dlmf_7_17_2_5]; norm_num [sum_range_succ, inverfCoeff_zero, h1]
  have h3 : inverfCoeff 3 = 127 / 630 := by
    rw [dlmf_7_17_2_5]; norm_num [sum_range_succ, inverfCoeff_zero, h1, h2]
  exact ⟨h1, h2, h3⟩

end Azurite.DLMF
