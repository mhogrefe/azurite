/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21LargeRes

@[expose] public section

/-!
# Coefficients of the large-order expansions of `σ_ν(t)` (DLMF 10.21.30, 10.21.31)

Near a zero `α′ ≠ 0` of `B′` (`B″ = −2aB`), the zero of
`Ψ(a, ε) = B′ ∑ R_k εᵏ + ε B ∑ S_k εᵏ` is `a = α′ + ∑_{k ≥ 1} α′_{k+1} εᵏ`: at `B′(α′) = 0` the
`Δ`-Taylor coefficients of `Ψ(α′ + Δ)` are `B(α′)` times the first components of the pair chain
(`zpDPow`), and the coefficient of `Δ` is `B(α′)(−2α′ + O(ε))`. Normalizing by `−2α′`
(`zcS`), the formal solution is the `zFP` recursion of `Section21LargeCoeff` over `ℝ`
(`sDelta`, `sDelta_dvd`); `α′_k = besselZeroAD α′ k`. The value of `Φ = B ∑ P_k εᵏ − ε B′ ∑ Q_k εᵏ`
there is `B(α′) ∑ β′_k εᵏ` (`besselZeroBD`, `zFPI_sDelta_sub_dvd`).

The coefficients are Laurent polynomials in `α′`; the printed ones (10.21.30–10.21.31) follow from
uniqueness of the formal solution (`zFP_unique`) and one kernel check of the numerators with the
powers of `α′` cleared (`sigmaPrint_check`).
-/

open Polynomial

namespace Azurite.DLMF

/-! ### Uniqueness of the formal solution -/

section Unique

variable {R : Type*} [CommRing R] (w : ℕ → R) (z : ℕ → ℕ → R)

/-- `F_N(d) − F_N(d′) = (d − d′) U`. -/
theorem zFP_sub_eq (N : ℕ) (d d' : R[X]) :
    zFP w z N d - zFP w z N d' = (d - d') * ∑ m ∈ Finset.range (N + 1),
      C (w m) * (zColP z N m * ∑ i ∈ Finset.range m, d ^ i * d' ^ (m - 1 - i)) := by
  rw [zFP, zFP, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h := (Commute.all d d').geom_sum₂_mul m
  rw [← mul_sub, ← mul_sub, ← h]
  ring

theorem zFP_U_coeff_zero (hw : w 1 = 1) (hz : z 1 0 = 1) (N : ℕ) {d d' : R[X]} (hd : X ∣ d)
    (hd' : X ∣ d') :
    X ∣ (∑ m ∈ Finset.range (N + 1 + 1),
      C (w m) * (zColP z (N + 1) m * ∑ i ∈ Finset.range m, d ^ i * d' ^ (m - 1 - i))) - 1 := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, zero_add,
    Finset.sum_range_one, pow_zero, mul_one, Nat.sub_self, hw, map_one, one_mul]
  have hcol : X ∣ zColP z (N + 1) 1 - 1 := by
    rw [X_dvd_iff, coeff_sub, zColP, finsetSum_coeff]
    simp [hz]
  have hrest : X ∣ ∑ m ∈ Finset.range N, C (w (m + 1 + 1)) * (zColP z (N + 1) (m + 1 + 1) *
      ∑ i ∈ Finset.range (m + 1 + 1), d ^ i * d' ^ (m + 1 + 1 - 1 - i)) := by
    refine Finset.dvd_sum fun m _ => Dvd.dvd.mul_left (Dvd.dvd.mul_left
      (Finset.dvd_sum fun i hi => ?_) _) _
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [pow_zero, one_mul]
      exact dvd_pow hd' (by omega)
    · exact Dvd.dvd.mul_right (dvd_pow hd (by omega)) _
  have e : (∑ m ∈ Finset.range N, C (w (m + 1 + 1)) * (zColP z (N + 1) (m + 1 + 1) *
      ∑ i ∈ Finset.range (m + 1 + 1), d ^ i * d' ^ (m + 1 + 1 - 1 - i))) + zColP z (N + 1) 1 - 1 =
      (∑ m ∈ Finset.range N, C (w (m + 1 + 1)) * (zColP z (N + 1) (m + 1 + 1) *
      ∑ i ∈ Finset.range (m + 1 + 1), d ^ i * d' ^ (m + 1 + 1 - 1 - i))) +
        (zColP z (N + 1) 1 - 1) := by ring
  rw [e]
  exact dvd_add hrest hcol

/-- **Uniqueness of the formal solution**: two `O(ε)` solutions of `F_N = O(ε^{N+1})` agree to
`O(ε^{N+1})` (the coefficient of `Δ` is `1 + O(ε)`). -/
theorem zFP_unique [IsDomain R] (hw : w 1 = 1) (hz : z 1 0 = 1) {N : ℕ} {d d' : R[X]}
    (hd : X ∣ d) (hd' : X ∣ d') (h : X ^ (N + 1) ∣ zFP w z N d - zFP w z N d') :
    X ^ (N + 1) ∣ d - d' := by
  rcases N with _ | N
  · simpa using dvd_sub hd hd'
  rw [zFP_sub_eq] at h
  set U := ∑ m ∈ Finset.range (N + 1 + 1),
    C (w m) * (zColP z (N + 1) m * ∑ i ∈ Finset.range m, d ^ i * d' ^ (m - 1 - i))
  have hU : U.coeff 0 = 1 := by
    have h0 := X_dvd_iff.1 (zFP_U_coeff_zero w z hw hz N hd hd')
    rw [coeff_sub, sub_eq_zero] at h0
    rw [h0]; simp
  have key : ∀ n ≤ N + 1 + 1, X ^ n ∣ d - d' := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      obtain ⟨e1, he1⟩ := ih (by omega)
      have h2 : X ^ (n + 1) ∣ X ^ n * (e1 * U) := by
        rw [← mul_assoc, ← he1]; exact (pow_dvd_pow X hn).trans h
      rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero n X_ne_zero), X_dvd_iff, mul_coeff_zero,
        hU, mul_one] at h2
      rw [he1, pow_succ]
      exact mul_dvd_mul_left _ (X_dvd_iff.2 h2)
  exact key (N + 1 + 1) le_rfl

end Unique

/-! ### The formal zero of `Ψ` at a fixed `α′ ≠ 0` -/

/-- `1/m!`. -/
noncomputable def zw (m : ℕ) : ℝ := 1 / m.factorial

theorem zw_one : zw 1 = 1 := by simp [zw]

/-- The `Ψ` chain at `α` (first components), normalized by the coefficient `−2α` of `Δ`. -/
noncomputable def zcS (α : ℝ) (m j : ℕ) : ℝ := (tlEval (zpDPow m (zInD j)).1 α).re / (-2 * α)

/-- The `Φ` chain at `α` (first components). -/
noncomputable def zcI (α : ℝ) (m j : ℕ) : ℝ := (tlEval (zpDPow m (zIn j)).1 α).re

theorem zcS_zero (α : ℝ) : zcS α 0 0 = 0 := by simp [zcS, zpDPow, zInD]

theorem zcS_one {α : ℝ} (hα : α ≠ 0) : zcS α 1 0 = 1 := by
  simp [zcS, zpDPow, zpD, zInD, transRq_vals.1, tlDeriv, tlMul, tlAdd, tlScale]
  field_simp

/-- `Δ_N = ∑_{k ≤ N} α′_{k+1} εᵏ` by the `zFP` recursion. -/
noncomputable def sDelta (α : ℝ) : ℕ → ℝ[X]
  | 0 => 0
  | N + 1 => sDelta α N + C (-(zFP zw (zcS α) (N + 1) (sDelta α N)).coeff (N + 1)) * X ^ (N + 1)

/-- **Formal solvability** for `σ`. -/
theorem sDelta_dvd {α : ℝ} (hα : α ≠ 0) (N : ℕ) :
    X ∣ sDelta α N ∧ X ^ (N + 1) ∣ zFP zw (zcS α) N (sDelta α N) := by
  induction N with
  | zero => exact ⟨by simp [sDelta], by simp [sDelta, zFP, zColP, zcS_zero]⟩
  | succ N ih =>
    refine ⟨dvd_add ih.1 (Dvd.dvd.mul_left (dvd_pow_self X (Nat.succ_ne_zero N)) _), ?_⟩
    exact zFP_step zw (zcS α) zw_one (zcS_one hα) ih.1 ih.2

/-- **`α′_k`** (10.21.27) at `α′`: `α′_0 = 1`, `α′_1 = α′`, then the formal solution. -/
noncomputable def besselZeroAD (α : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => α
  | k + 2 => (sDelta α (k + 1)).coeff (k + 1)

theorem sDelta_eq_sum (α : ℝ) (N : ℕ) :
    sDelta α N = ∑ k ∈ Finset.range N, C (besselZeroAD α (k + 2)) * X ^ (k + 1) := by
  induction N with
  | zero => simp [sDelta]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hc : besselZeroAD α (N + 2) = -(zFP zw (zcS α) (N + 1) (sDelta α N)).coeff (N + 1) := by
      show (sDelta α (N + 1)).coeff (N + 1) = _
      rw [sDelta, coeff_add, coeff_C_mul_X_pow, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      have h0 : (sDelta α N).coeff (N + 1) = 0 := by
        rw [ih, finsetSum_coeff]
        exact Finset.sum_eq_zero fun k hk => by
          rw [coeff_C_mul_X_pow, ite_eq_right_iff.2 (fun h => absurd h (by simp at hk; omega))]
      rw [h0, zero_add]
    rw [hc]; rfl

theorem sDelta_succ_sub (α : ℝ) (N : ℕ) : X ^ (N + 1) ∣ sDelta α (N + 1) - sDelta α N := by
  rw [sDelta, add_sub_cancel_left]; exact dvd_mul_left _ _

/-- **`β′_k`** (10.21.28) at `α′`. -/
noncomputable def besselZeroBD (α : ℝ) (k : ℕ) : ℝ := (zFP zw (zcI α) k (sDelta α k)).coeff k

theorem zFPI_coeff_stable {α : ℝ} (hα : α ≠ 0) (N : ℕ) : ∀ k ≤ N,
    (zFP zw (zcI α) N (sDelta α N)).coeff k = besselZeroBD α k := by
  induction N with
  | zero => intro k hk; obtain rfl : k = 0 := by omega
            rfl
  | succ N ih =>
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hk) with hk' | rfl
    · have h := zFP_cong zw (zcI α) (sDelta_dvd hα N).1 (sDelta_succ_sub α N)
      rw [X_pow_dvd_iff] at h
      have := h k hk'
      rw [coeff_sub, sub_eq_zero] at this
      rw [this, ih k (by omega)]
    · rfl

/-- **The `β′`-series**: `G_N(Δ_N) = ∑_{k ≤ N} β′_k εᵏ + O(ε^{N+1})`. -/
theorem zFPI_sDelta_sub_dvd {α : ℝ} (hα : α ≠ 0) (N : ℕ) :
    X ^ (N + 1) ∣ zFP zw (zcI α) N (sDelta α N) -
      ∑ k ∈ Finset.range (N + 1), C (besselZeroBD α k) * X ^ k := by
  rw [X_pow_dvd_iff]
  intro k hk
  rw [coeff_sub, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, hk, ↓reduceIte]
  rw [zFPI_coeff_stable hα N k (by omega), sub_self]

/-! ### The printed values: a computable check -/

/-- `αᵉ` as a list. -/
def tlMono (e : ℕ) : QPoly := List.replicate e 0 ++ [1]

/-- `∑_{j ≤ N} (Dᵐ inp_j)₁ εʲ`. -/
def zCol1 (inp : ℕ → QPoly × QPoly) (N m : ℕ) : BPoly :=
  (List.range (N + 1)).map fun j => (zpDPow m (inp j)).1

/-- `α^{EN} F_N(α^{−E} d)` for the first components: `∑_{m ≤ N} (1/m!) α^{E(N−m)} col_m dᵐ`. -/
def zF1w (inp : ℕ → QPoly × QPoly) (N E : ℕ) (d : BPoly) : BPoly :=
  ((List.range (N + 1)).map fun m =>
    tlBScale (1 / (m.factorial : ℚ)) (tlBMulq (tlMono (E * (N - m)))
      (tlBMul (zCol1 inp N m) (tlBPow d m)))).foldr tlBAdd []

/-- `α⁵ ∑_{k ≤ 3} α′_{k+1} εᵏ` with DLMF's printed `α′_2, α′_3, α′_4`. -/
def sigmaDHat : BPoly :=
  [[], [0, 0, 0, 0, -1/10, 0, 0, 3/10], [0, 0, -1/200, 0, 0, -1/25, 0, 0, -1/350],
    [-1/2000, 0, 0, 1/1500, 0, 0, 509/31500, 0, 0, -479/63000]]

/-- `α¹⁵ ∑_{k ≤ 3} β′_k εᵏ` with DLMF's printed `β′_0, …, β′_3`. -/
def sigmaBHat : BPoly :=
  [tlMono 15, tlScale (-1/5) (tlMono 16), tlAdd (tlScale (9/350) (tlMono 17)) (tlScale (1/100) (tlMono 14)),
    tlAdd (tlAdd (tlScale (89/15750) (tlMono 18)) (tlScale (-47/4500) (tlMono 15)))
      (tlScale (1/3000) (tlMono 12))]

/-- **The check**: the printed `α′_k` solve `Ψ = O(ε⁴)` and give the printed `β′_k`. -/
theorem sigmaPrint_check :
    (∀ j < 4, tlNorm ((zF1w zInD 3 5 sigmaDHat).getD j []) = []) ∧
      (∀ j < 4, tlNorm ((tlBAdd (zF1w zIn 3 5 sigmaDHat) (tlBScale (-1) sigmaBHat)).getD j []) = []) := by
  decide +kernel

/-! ### From the check to the printed values -/

theorem tlP_mono (e : ℕ) : tlP (tlMono e) = X ^ e := by
  induction e with
  | zero => simp [tlMono]
  | succ e ih =>
    simp only [tlMono, List.replicate_succ, List.cons_append, tlP_cons, map_zero, zero_add] at *
    rw [ih, pow_succ, mul_comm]

theorem tlPP_zF1w (inp : ℕ → QPoly × QPoly) (N E : ℕ) (d : BPoly) :
    tlPP (zF1w inp N E d) = ∑ m ∈ Finset.range (N + 1), C (C (1 / (m.factorial : ℚ))) *
      (C (X ^ (E * (N - m))) * (zColP (fun m j => tlP (zpDPow m (inp j)).1) N m * tlPP d ^ m)) := by
  rw [zF1w, tlPP_foldr_add, List.map_map, list_sum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Function.comp_apply, tlPP_scale, tlPP_mulq, tlPP_mul, tlPP_pow, tlP_mono, zCol1,
    tlPP_range]
  rfl

/-- Evaluation `ℚ[α] → ℝ` at `α`. -/
noncomputable def evR (α : ℝ) : ℚ[X] →+* ℝ := (aeval α : ℚ[X] →ₐ[ℚ] ℝ).toRingHom

@[simp] theorem evR_X (α : ℝ) : evR α X = α := by simp [evR]

@[simp] theorem evR_C (α : ℝ) (q : ℚ) : evR α (C q) = q := by simp [evR]

theorem evR_tlP (α : ℝ) (p : QPoly) : evR α (tlP p) = (tlEval p α).re := by
  induction p with
  | nil => simp
  | cons c p ih => rw [tlP_cons, map_add, map_mul, ih]; simp

theorem map_tlPP_zF1w {α : ℝ} (inp : ℕ → QPoly × QPoly) (N E : ℕ) (d : BPoly) (Δ : ℝ[X])
    (hd : (tlPP d).map (evR α) = C (α ^ E) * Δ) :
    (tlPP (zF1w inp N E d)).map (evR α) =
      C (α ^ (E * N)) * zFP zw (fun m j => (tlEval (zpDPow m (inp j)).1 α).re) N Δ := by
  rw [tlPP_zF1w, Polynomial.map_sum, zFP, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmN : m ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  simp only [Polynomial.map_mul, Polynomial.map_pow, map_C, hd, zColP, Polynomial.map_sum,
    map_X, evR_tlP]
  have hw : evR α (C (1 / (m.factorial : ℚ))) = zw m := by simp [evR, zw]
  have hx : evR α (X ^ (E * (N - m))) = α ^ (E * (N - m)) := by simp [evR]
  rw [hw, hx, mul_pow, ← C_pow]
  have hpow : α ^ (E * (N - m)) * (α ^ E) ^ m = α ^ (E * N) := by
    rw [← pow_mul, ← pow_add, ← mul_add, Nat.sub_add_cancel hmN]
  have e : C (α ^ (E * (N - m))) * C ((α ^ E) ^ m) = C (α ^ (E * N)) := by rw [← C_mul, hpow]
  linear_combination (C (zw m) * ((∑ j ∈ Finset.range (N + 1),
    C (tlEval (zpDPow m (inp j)).1 (α : ℂ)).re * X ^ j) * Δ ^ m)) * e

theorem zFP_C_mul {R : Type*} [CommRing R] (w : ℕ → R) (z : ℕ → ℕ → R) (c : R) (N : ℕ)
    (d : R[X]) : zFP w (fun m j => c * z m j) N d = C c * zFP w z N d := by
  simp only [zFP, zColP, Finset.mul_sum, C_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  have : ∑ j ∈ Finset.range (N + 1), C c * C (z m j) * X ^ j =
      C c * ∑ j ∈ Finset.range (N + 1), C (z m j) * X ^ j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]; ring

theorem X_pow_dvd_tlPP {n : ℕ} {e : BPoly} (h : ∀ j < n, tlNorm (e.getD j []) = []) :
    X ^ n ∣ tlPP e := by
  rw [X_pow_dvd_iff]
  intro j hj
  rw [tlPP_coeff, ← tlP_norm, h j hj, tlP_nil]

theorem X_pow_dvd_map {n : ℕ} {α : ℝ} {H : ℚ[X][X]} (h : X ^ n ∣ H) :
    (X : ℝ[X]) ^ n ∣ H.map (evR α) := by
  simpa using Polynomial.map_dvd (evR α) h

/-- `Δ_print = α⁻⁵ (α⁵ ∑ α′_{k+1} εᵏ)`. -/
noncomputable def sigmaDp (α : ℝ) : ℝ[X] := C (α⁻¹ ^ 5) * (tlPP sigmaDHat).map (evR α)

theorem sigmaDp_map {α : ℝ} (hα : α ≠ 0) : (tlPP sigmaDHat).map (evR α) = C (α ^ 5) * sigmaDp α := by
  rw [sigmaDp, ← mul_assoc, ← C_mul, ← mul_pow, mul_inv_cancel₀ hα, one_pow, C_1, one_mul]

theorem sigmaDp_dvd (α : ℝ) : X ∣ sigmaDp α := by
  rw [sigmaDp]
  refine Dvd.dvd.mul_left ?_ _
  rw [X_dvd_iff, coeff_map, tlPP_coeff]
  simp [sigmaDHat]

theorem sigmaDp_sub {α : ℝ} (hα : α ≠ 0) : X ^ 4 ∣ sDelta α 3 - sigmaDp α := by
  have h1 := X_pow_dvd_map (α := α) (X_pow_dvd_tlPP sigmaPrint_check.1)
  rw [map_tlPP_zF1w zInD 3 5 sigmaDHat _ (sigmaDp_map hα)] at h1
  have hz : (fun m j => (tlEval (zpDPow m (zInD j)).1 (α : ℂ)).re) =
      fun m j => (-2 * α) * zcS α m j := by
    funext m j; rw [zcS]; field_simp
  rw [hz, zFP_C_mul, ← mul_assoc, ← C_mul] at h1
  have hu : IsUnit (C (α ^ (5 * 3) * (-2 * α)) : ℝ[X]) :=
    isUnit_C.2 (Ne.isUnit (mul_ne_zero (pow_ne_zero _ hα) (by simpa using hα)))
  rw [hu.dvd_mul_left] at h1
  exact zFP_unique zw (zcS α) zw_one (zcS_one hα) (sDelta_dvd hα 3).1 (sigmaDp_dvd α)
    (dvd_sub (sDelta_dvd hα 3).2 h1)

theorem besselZeroAD_eq_sigmaDp {α : ℝ} (hα : α ≠ 0) {k : ℕ} (hk : k < 3) :
    besselZeroAD α (k + 2) = (sigmaDp α).coeff (k + 1) := by
  have h := (X_pow_dvd_iff.1 (sigmaDp_sub hα)) (k + 1) (by omega)
  rw [coeff_sub, sub_eq_zero, sDelta_eq_sum, finsetSum_coeff] at h
  rw [← h]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb; rw [coeff_C_mul_X_pow, ite_eq_right_iff.2 (fun h => absurd h (by omega))]
  · intro hk'; simp at hk'; omega

/-- **DLMF 10.21.30**: `α′_0 = 1`, `α′_1 = α′`, `α′_2 = (3/10)α′² − (1/10)α′⁻¹`,
`α′_3 = −(1/350)α′³ − 1/25 − (1/200)α′⁻³`,
`α′_4 = −(479/63000)α′⁴ + (509/31500)α′ + (1/1500)α′⁻² − (1/2000)α′⁻⁵`. -/
theorem dlmf_10_21_30 {α : ℝ} (hα : α ≠ 0) :
    besselZeroAD α 0 = 1 ∧ besselZeroAD α 1 = α ∧
      besselZeroAD α 2 = 3 / 10 * α ^ 2 - 1 / 10 * α⁻¹ ∧
      besselZeroAD α 3 = -(1 / 350) * α ^ 3 - 1 / 25 - 1 / 200 * α⁻¹ ^ 3 ∧
      besselZeroAD α 4 = -(479 / 63000) * α ^ 4 + 509 / 31500 * α + 1 / 1500 * α⁻¹ ^ 2 -
        1 / 2000 * α⁻¹ ^ 5 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · rw [besselZeroAD_eq_sigmaDp hα (k := 0) (by norm_num)]
    simp [sigmaDp, sigmaDHat]
    field_simp; ring
  · rw [besselZeroAD_eq_sigmaDp hα (k := 1) (by norm_num)]
    simp [sigmaDp, sigmaDHat]
    field_simp; ring
  · rw [besselZeroAD_eq_sigmaDp hα (k := 2) (by norm_num)]
    simp [sigmaDp, sigmaDHat]
    field_simp; ring

theorem sigmaB_dvd {α : ℝ} (hα : α ≠ 0) :
    X ^ 4 ∣ C (α ^ 15) * ∑ k ∈ Finset.range 4, C (besselZeroBD α k) * X ^ k -
      (tlPP sigmaBHat).map (evR α) := by
  have h2 := X_pow_dvd_map (α := α) (X_pow_dvd_tlPP sigmaPrint_check.2)
  rw [tlPP_add, tlPP_scale, Polynomial.map_add, Polynomial.map_mul, map_C,
    map_tlPP_zF1w zIn 3 5 sigmaDHat _ (sigmaDp_map hα)] at h2
  simp only [map_neg, map_one, neg_mul, one_mul, ← sub_eq_add_neg] at h2
  change X ^ 4 ∣ C (α ^ (5 * 3)) * zFP zw (zcI α) 3 (sigmaDp α) - _ at h2
  have h3 : X ^ 4 ∣ zFP zw (zcI α) 3 (sDelta α 3) - zFP zw (zcI α) 3 (sigmaDp α) := by
    rw [zFP_sub_eq]; exact Dvd.dvd.mul_right (sigmaDp_sub hα) _
  have h4 := zFPI_sDelta_sub_dvd hα 3
  have e : C (α ^ 15) * ∑ k ∈ Finset.range 4, C (besselZeroBD α k) * X ^ k -
      (tlPP sigmaBHat).map (evR α) =
      -(C (α ^ 15) * (zFP zw (zcI α) 3 (sDelta α 3) -
        ∑ k ∈ Finset.range (3 + 1), C (besselZeroBD α k) * X ^ k)) +
      C (α ^ 15) * (zFP zw (zcI α) 3 (sDelta α 3) - zFP zw (zcI α) 3 (sigmaDp α)) +
      (C (α ^ (5 * 3)) * zFP zw (zcI α) 3 (sigmaDp α) -
        (tlPP sigmaBHat).map (evR α)) := by
    ring
  rw [e]
  exact dvd_add (dvd_add (dvd_neg.2 (Dvd.dvd.mul_left h4 _)) (Dvd.dvd.mul_left h3 _)) h2

theorem besselZeroBD_eq {α : ℝ} (hα : α ≠ 0) {k : ℕ} (hk : k < 4) :
    besselZeroBD α k = α⁻¹ ^ 15 * (tlEval (sigmaBHat.getD k []) α).re := by
  have h := (X_pow_dvd_iff.1 (sigmaB_dvd hα)) k hk
  rw [coeff_sub, coeff_C_mul, finsetSum_coeff, coeff_map, tlPP_coeff, evR_tlP, sub_eq_zero] at h
  rw [Finset.sum_eq_single k] at h
  · rw [coeff_C_mul_X_pow, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h
    rw [← h]; field_simp
  · intro b _ hb; rw [coeff_C_mul_X_pow, ite_eq_right_iff.2 (fun h => absurd h.symm hb)]
  · intro hk'; simp at hk'; omega

/-- **DLMF 10.21.31**: `β′_0 = 1`, `β′_1 = −(1/5)α′`, `β′_2 = (9/350)α′² + (1/100)α′⁻¹`,
`β′_3 = (89/15750)α′³ − 47/4500 + (1/3000)α′⁻³`. -/
theorem dlmf_10_21_31 {α : ℝ} (hα : α ≠ 0) :
    besselZeroBD α 0 = 1 ∧ besselZeroBD α 1 = -(1 / 5) * α ∧
      besselZeroBD α 2 = 9 / 350 * α ^ 2 + 1 / 100 * α⁻¹ ∧
      besselZeroBD α 3 = 89 / 15750 * α ^ 3 - 47 / 4500 + 1 / 3000 * α⁻¹ ^ 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [besselZeroBD_eq hα (by norm_num)] <;>
    simp [sigmaBHat, tlMono, tlScale, tlAdd] <;> field_simp <;> ring

end Azurite.DLMF
