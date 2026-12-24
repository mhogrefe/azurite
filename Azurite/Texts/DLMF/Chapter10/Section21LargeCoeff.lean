/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19TransCoeff
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.List.TakeWhile
public import Mathlib.Data.List.GetD
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Coefficients of the large-order expansions of the zeros (DLMF 10.21.25, 10.21.26)

Near a zero `α` of `B(a) = Ai(−2^{1/3}a) cos πt − Bi(−2^{1/3}a) sin πt` (`B″ = −2aB`), the
transition expansion 10.19.8 gives `𝒞_ν(ν + aν^{1/3}) ≈ 2^{1/3}ν^{−1/3} Φ(a, ε)`, `ε = ν^{−2/3}`,
with `Φ = B ∑ P_k εᵏ − ε B′ ∑ Q_k εᵏ`. Functions `B u + B′ v` are closed under `d/da`:
`(B u + B′ v)′ = B (u′ − 2a v) + B′ (u + v′)` (`zpD`), so at `B(α) = 0` the Taylor coefficients of
`Φ(α + Δ, ε)` in `Δ` are `B′(α)` times polynomials in `α` (`zpDPow`). Solving
`∑_m Φ^{(m)}(α) Δᵐ/m! = O(ε^{N+1})` order by order (the coefficient of `Δ` is `1 + O(ε)`) gives
`Δ = ∑_{k ≥ 1} α_{k+1} εᵏ` (`zGam`), i.e. `ρ_ν(t) ∼ ν ∑ α_k ν^{−2k/3}` (10.21.22) with
`α_0 = 1`, `α_1 = α`. The same Taylor series for `Ψ = B′ ∑ R_k εᵏ + ε B ∑ S_k εᵏ` at `α + Δ`
gives `β_k` (10.21.26).

All coefficients are computable lists (`QPoly`, `BPoly`), so DLMF's printed values are checked
by the kernel (`besselZeroA_vals`, `besselZeroB_vals`). The formal solvability (the residual is
divisible by `ε^{N+1}`, `zF_zDelta_dvd`; the `β`-series is stable, `zFD_zDelta_sub_dvd`) is proved
in `(ℚ[α])[ε]` through the evaluation `tlPP`.
-/

namespace Azurite.DLMF

/-! ### The pair derivative -/

/-- `D(u, v) = (u′ − 2a v, u + v′)`: `(B u + B′ v)′ = B u₁ + B′ v₁` when `B″ = −2aB`. -/
def zpD (uv : QPoly × QPoly) : QPoly × QPoly :=
  (tlAdd (tlDeriv uv.1) (tlMul [0, -2] uv.2), tlAdd uv.1 (tlDeriv uv.2))

/-- `Dᵐ`. -/
def zpDPow : ℕ → QPoly × QPoly → QPoly × QPoly
  | 0, uv => uv
  | m + 1, uv => zpD (zpDPow m uv)

/-- The `εʲ` coefficient pair of `Φ = B ∑ P_k εᵏ + B′ (−ε ∑ Q_k εᵏ)`. -/
def zIn (j : ℕ) : QPoly × QPoly :=
  (transPq j, match j with
    | 0 => []
    | j + 1 => tlScale (-1) (transQq j))

/-- The `εʲ` coefficient pair of `Ψ = B (ε ∑ S_k εᵏ) + B′ ∑ R_k εᵏ`. -/
def zInD (j : ℕ) : QPoly × QPoly :=
  (match j with
    | 0 => []
    | j + 1 => transSq j, transRq j)

/-- `∑_{j ≤ N} (Dᵐ inp_j)₂ εʲ`: the `m`-th `Δ`-Taylor coefficient at a zero, over `B′(α)`. -/
def zCol (inp : ℕ → QPoly × QPoly) (N m : ℕ) : BPoly :=
  (List.range (N + 1)).map fun j => (zpDPow m (inp j)).2

/-- `Δᵐ`. -/
def tlBPow (d : BPoly) : ℕ → BPoly
  | 0 => [[1]]
  | m + 1 => tlBMul (tlBPow d m) d

/-- The truncated Taylor sum `∑_{m ≤ N} (1/m!) col_m Δᵐ`. -/
def zF (inp : ℕ → QPoly × QPoly) (N : ℕ) (d : BPoly) : BPoly :=
  ((List.range (N + 1)).map fun m =>
    tlBScale (1 / (m.factorial : ℚ)) (tlBMul (zCol inp N m) (tlBPow d m))).foldr tlBAdd []

/-- `[γ₁, …, γ_N]`, `γ_{N+1} = −[ε^{N+1}] F_{N+1}(∑_{k ≤ N} γ_k εᵏ)`. -/
def zGam : ℕ → List QPoly
  | 0 => []
  | N + 1 =>
    let g := zGam N
    g ++ [tlNorm (tlScale (-1) ((zF zIn (N + 1) ([] :: g)).getD (N + 1) []))]

/-- `Δ_N = ∑_{1 ≤ k ≤ N} γ_k εᵏ`. -/
def zDelta (N : ℕ) : BPoly := [] :: zGam N

/-- **`α_k`** of 10.21.22 as a polynomial in `α` (lowest degree first). -/
def besselZeroA : ℕ → QPoly
  | 0 => [1]
  | 1 => [0, 1]
  | k + 2 => (zGam (k + 1)).getD k []

/-- **`β_k`** of 10.21.23. -/
def besselZeroB (k : ℕ) : QPoly := tlNorm ((zF zInD k (zDelta k)).getD k [])

/-- **DLMF 10.21.25** (`α_0, …, α_5`). -/
theorem besselZeroA_vals :
    besselZeroA 0 = [1] ∧ besselZeroA 1 = [0, 1] ∧ besselZeroA 2 = [0, 0, 3/10] ∧
      besselZeroA 3 = [1/70, 0, 0, -1/350] ∧ besselZeroA 4 = [0, -1/3150, 0, 0, -479/63000] ∧
      besselZeroA 5 = [0, 0, -551/161700, 0, 0, 20231/8085000] := by
  decide +kernel

/-- **DLMF 10.21.26** (`β_0, …, β_4`). -/
theorem besselZeroB_vals :
    besselZeroB 0 = [1] ∧ besselZeroB 1 = [0, -4/5] ∧ besselZeroB 2 = [0, 0, 18/35] ∧
      besselZeroB 3 = [-11/1575, 0, 0, -88/315] ∧
      besselZeroB 4 = [0, 9824/606375, 0, 0, 79586/606375] := by
  decide +kernel

/-! ### Polynomial semantics -/

open Polynomial

/-- The polynomial of a coefficient list. -/
noncomputable def tlP (p : QPoly) : ℚ[X] := p.foldr (fun c acc => C c + X * acc) 0

@[simp] theorem tlP_nil : tlP [] = 0 := rfl

@[simp] theorem tlP_cons (c : ℚ) (p : QPoly) : tlP (c :: p) = C c + X * tlP p := rfl

theorem tlP_add (p q : QPoly) : tlP (tlAdd p q) = tlP p + tlP q := by
  induction p generalizing q with
  | nil => cases q <;> simp [tlAdd]
  | cons a p ih =>
    cases q with
    | nil => simp [tlAdd]
    | cons b q => simp only [tlAdd, tlP_cons, ih, C_add]; ring

theorem tlP_scale (c : ℚ) (p : QPoly) : tlP (tlScale c p) = C c * tlP p := by
  induction p with
  | nil => simp [tlScale]
  | cons a p ih =>
    simp only [tlScale, List.map_cons, tlP_cons, C_mul] at *
    rw [ih]; ring

theorem tlP_mul (p q : QPoly) : tlP (tlMul p q) = tlP p * tlP q := by
  induction p with
  | nil => simp [tlMul]
  | cons a p ih => simp only [tlMul, tlP_add, tlP_scale, tlP_cons, ih, C_0]; ring

theorem tlP_derivAux (n : ℕ) (p : QPoly) :
    tlP (tlDerivAux n p) = C (n : ℚ) * tlP p + X * derivative (tlP p) := by
  induction p generalizing n with
  | nil => simp [tlDerivAux]
  | cons a p ih =>
    simp only [tlDerivAux, tlP_cons, ih, derivative_add, derivative_C, derivative_mul,
      derivative_X, C_mul, Nat.cast_add, Nat.cast_one, C_add, C_1]
    ring

theorem tlP_deriv (p : QPoly) : tlP (tlDeriv p) = derivative (tlP p) := by
  cases p with
  | nil => simp [tlDeriv]
  | cons a p =>
    simp only [tlDeriv, tlP_derivAux, tlP_cons, derivative_add, derivative_C, derivative_mul,
      derivative_X, Nat.cast_one, C_1]
    ring

theorem tlP_append_zeros (q zs : QPoly) (hz : ∀ x ∈ zs, x = 0) : tlP (q ++ zs) = tlP q := by
  induction q with
  | nil =>
    simp only [List.nil_append, tlP_nil]
    induction zs with
    | nil => rfl
    | cons x zs ih =>
      rw [tlP_cons, hz x List.mem_cons_self, ih fun y hy => hz y (List.mem_cons_of_mem _ hy)]
      simp
  | cons a q ih => simp [ih]

theorem tlP_norm (p : QPoly) : tlP (tlNorm p) = tlP p := by
  have h := List.takeWhile_append_dropWhile (p := fun x : ℚ => x == 0) (l := p.reverse)
  have hp : p = (p.reverse.dropWhile (· == 0)).reverse ++ (p.reverse.takeWhile (· == 0)).reverse := by
    rw [← List.reverse_append, h, List.reverse_reverse]
  conv_rhs => rw [hp]
  rw [tlP_append_zeros]
  · rfl
  · intro x hx
    rw [List.mem_reverse] at hx
    simpa using List.mem_takeWhile_imp hx

/-- The bivariate polynomial of a `BPoly` (outer variable `ε`). -/
noncomputable def tlPP (e : BPoly) : (ℚ[X])[X] := e.foldr (fun c acc => C (tlP c) + X * acc) 0

@[simp] theorem tlPP_nil : tlPP [] = 0 := rfl

@[simp] theorem tlPP_cons (c : QPoly) (e : BPoly) : tlPP (c :: e) = C (tlP c) + X * tlPP e := rfl

theorem tlPP_add (e f : BPoly) : tlPP (tlBAdd e f) = tlPP e + tlPP f := by
  induction e generalizing f with
  | nil => cases f <;> simp [tlBAdd]
  | cons a e ih =>
    cases f with
    | nil => simp [tlBAdd]
    | cons b f => simp only [tlBAdd, tlPP_cons, ih, tlP_add, C_add]; ring

theorem tlPP_scale (c : ℚ) (e : BPoly) : tlPP (tlBScale c e) = C (C c) * tlPP e := by
  induction e with
  | nil => simp [tlBScale]
  | cons a e ih =>
    simp only [tlBScale, List.map_cons, tlPP_cons, tlP_scale, C_mul] at *
    rw [ih]; ring

theorem tlPP_mulq (c : QPoly) (e : BPoly) : tlPP (tlBMulq c e) = C (tlP c) * tlPP e := by
  induction e with
  | nil => simp [tlBMulq]
  | cons a e ih =>
    simp only [tlBMulq, List.map_cons, tlPP_cons, tlP_mul, C_mul] at *
    rw [ih]; ring

theorem tlPP_mul (e f : BPoly) : tlPP (tlBMul e f) = tlPP e * tlPP f := by
  induction e with
  | nil => simp [tlBMul]
  | cons a e ih => simp only [tlBMul, tlPP_add, tlPP_mulq, tlPP_cons, ih, tlP_nil, C_0]; ring

theorem tlPP_pow (d : BPoly) (m : ℕ) : tlPP (tlBPow d m) = tlPP d ^ m := by
  induction m with
  | zero => simp [tlBPow]
  | succ m ih => rw [tlBPow, tlPP_mul, ih, pow_succ]

theorem tlPP_append (e f : BPoly) : tlPP (e ++ f) = tlPP e + X ^ e.length * tlPP f := by
  induction e with
  | nil => simp
  | cons a e ih => simp only [List.cons_append, tlPP_cons, ih, List.length_cons]; ring

theorem tlPP_foldr_add (l : List BPoly) : tlPP (l.foldr tlBAdd []) = (l.map tlPP).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [tlPP_add, ih]

theorem tlPP_coeff (e : BPoly) (j : ℕ) : (tlPP e).coeff j = tlP (e.getD j []) := by
  induction e generalizing j with
  | nil => simp
  | cons a e ih =>
    cases j with
    | zero => simp
    | succ j => simp [ih, coeff_X_mul]

theorem tlPP_range (n : ℕ) (f : ℕ → QPoly) :
    tlPP ((List.range n).map f) = ∑ j ∈ Finset.range n, C (tlP (f j)) * X ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, tlPP_append, ih, Finset.sum_range_succ]
    simp

/-! ### The formal solution in `R[ε]` -/

/-- `∑_{j ≤ N} z_{m,j} εʲ`. -/
noncomputable def zColP {R : Type*} [CommRing R] (z : ℕ → ℕ → R) (N m : ℕ) : R[X] :=
  ∑ j ∈ Finset.range (N + 1), C (z m j) * X ^ j

/-- `∑_{m ≤ N} w_m (∑_{j ≤ N} z_{m,j} εʲ) dᵐ`. -/
noncomputable def zFP {R : Type*} [CommRing R] (w : ℕ → R) (z : ℕ → ℕ → R) (N : ℕ) (d : R[X]) :
    R[X] :=
  ∑ m ∈ Finset.range (N + 1), C (w m) * (zColP z N m * d ^ m)

theorem list_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem tlPP_zCol (inp : ℕ → QPoly × QPoly) (N m : ℕ) :
    tlPP (zCol inp N m) = zColP (fun m j => tlP (zpDPow m (inp j)).2) N m :=
  tlPP_range _ _

theorem tlPP_zF (inp : ℕ → QPoly × QPoly) (N : ℕ) (d : BPoly) :
    tlPP (zF inp N d) = zFP (fun m => C (1 / (m.factorial : ℚ)))
      (fun m j => tlP (zpDPow m (inp j)).2) N (tlPP d) := by
  rw [zF, tlPP_foldr_add, List.map_map, zFP, list_sum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Function.comp_apply, tlPP_scale, tlPP_mul, tlPP_zCol, tlPP_pow]

section Formal

variable {R : Type*} [CommRing R] (w : ℕ → R) (z : ℕ → ℕ → R)

theorem zColP_succ (N m : ℕ) : zColP z (N + 1) m = zColP z N m + C (z m (N + 1)) * X ^ (N + 1) :=
  Finset.sum_range_succ _ _

/-- Raising the order `N → N + 1` and moving `d` by `O(ε^{N+1})` changes `F` by `O(ε^{N+1})`. -/
theorem zFP_cong {N : ℕ} {d d' : R[X]} (hd : X ∣ d) (hdd : X ^ (N + 1) ∣ d' - d) :
    X ^ (N + 1) ∣ zFP w z (N + 1) d' - zFP w z N d := by
  have hd' : X ∣ d' := by
    have h1 : X ∣ d' - d := (dvd_pow_self X (Nat.succ_ne_zero N)).trans hdd
    have e : d' = (d' - d) + d := by ring
    rw [e]; exact dvd_add h1 hd
  have e : zFP w z (N + 1) d' - zFP w z N d =
      (∑ m ∈ Finset.range (N + 1), C (w m) * (zColP z (N + 1) m * (d' ^ m - d ^ m) +
        C (z m (N + 1)) * X ^ (N + 1) * d ^ m)) +
      C (w (N + 1)) * (zColP z (N + 1) (N + 1) * d' ^ (N + 1)) := by
    rw [zFP, zFP, Finset.sum_range_succ (n := N + 1)]
    have : ∀ m ∈ Finset.range (N + 1), C (w m) * (zColP z (N + 1) m * (d' ^ m - d ^ m) +
        C (z m (N + 1)) * X ^ (N + 1) * d ^ m) =
        C (w m) * (zColP z (N + 1) m * d' ^ m) - C (w m) * (zColP z N m * d ^ m) := by
      intro m _; rw [zColP_succ]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib]; ring
  rw [e]
  refine dvd_add (Finset.dvd_sum fun m _ => ?_) ?_
  · refine Dvd.dvd.mul_left (dvd_add (Dvd.dvd.mul_left (hdd.trans (sub_dvd_pow_sub_pow _ _ _)) _) ?_) _
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left dvd_rfl _) _
  · exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hd' _) _) _

/-- **One step of the formal solution**: correcting `d` by `γ ε^{N+1}`,
`γ = −[ε^{N+1}] F_{N+1}(d)`, kills the `ε^{N+1}` term (the coefficient of `Δ` is `1 + O(ε)`). -/
theorem zFP_step (hw : w 1 = 1) (hz : z 1 0 = 1) {N : ℕ} {d : R[X]} (hd : X ∣ d)
    (hF : X ^ (N + 1) ∣ zFP w z N d) :
    X ^ (N + 2) ∣ zFP w z (N + 1) (d + C (-(zFP w z (N + 1) d).coeff (N + 1)) * X ^ (N + 1)) := by
  have h1 : X ^ (N + 1) ∣ zFP w z (N + 1) d := by
    have h := zFP_cong w z hd (N := N) (d' := d) (by simp)
    have e : zFP w z (N + 1) d = (zFP w z (N + 1) d - zFP w z N d) + zFP w z N d := by ring
    rw [e]; exact dvd_add h hF
  set c := -(zFP w z (N + 1) d).coeff (N + 1) with hc
  obtain ⟨a, rfl⟩ := hd
  have hcol : X ∣ zColP z (N + 1) 1 - 1 := by
    rw [X_dvd_iff, coeff_sub, zColP, finsetSum_coeff]
    simp [hz]
  have h2 : X ^ (N + 2) ∣ zFP w z (N + 1) (X * a + C c * X ^ (N + 1)) - zFP w z (N + 1) (X * a) -
      C c * X ^ (N + 1) := by
    have e : zFP w z (N + 1) (X * a + C c * X ^ (N + 1)) - zFP w z (N + 1) (X * a) -
        C c * X ^ (N + 1) =
        (∑ m ∈ Finset.range N, C (w (m + 1 + 1)) * (zColP z (N + 1) (m + 1 + 1) *
          (X ^ (m + 1 + 1) * ((a + C c * X ^ N) ^ (m + 1 + 1) - a ^ (m + 1 + 1))))) +
        (zColP z (N + 1) 1 - 1) * (C c * X ^ (N + 1)) := by
      rw [zFP, zFP, ← Finset.sum_sub_distrib, Finset.sum_range_succ', Finset.sum_range_succ']
      have : ∀ m ∈ Finset.range N,
          C (w (m + 1 + 1)) * (zColP z (N + 1) (m + 1 + 1) * (X * a + C c * X ^ (N + 1)) ^ (m + 1 + 1)) -
          C (w (m + 1 + 1)) * (zColP z (N + 1) (m + 1 + 1) * (X * a) ^ (m + 1 + 1)) =
          C (w (m + 1 + 1)) * (zColP z (N + 1) (m + 1 + 1) *
            (X ^ (m + 1 + 1) * ((a + C c * X ^ N) ^ (m + 1 + 1) - a ^ (m + 1 + 1)))) := by
        intro m _
        have : X * a + C c * X ^ (N + 1) = X * (a + C c * X ^ N) := by ring
        rw [this, mul_pow, mul_pow X a]; ring
      rw [Finset.sum_congr rfl this, hw]
      simp only [zero_add, pow_zero, pow_one, mul_one, sub_self, map_one, one_mul]
      ring
    rw [e]
    refine dvd_add (Finset.dvd_sum fun m _ => ?_) ?_
    · have hs : C c * X ^ N ∣ (a + C c * X ^ N) ^ (m + 1 + 1) - a ^ (m + 1 + 1) := by
        have := sub_dvd_pow_sub_pow (a + C c * X ^ N) a (m + 1 + 1)
        rwa [add_sub_cancel_left] at this
      have : X ^ (N + 2) ∣ X ^ (m + 1 + 1) * ((a + C c * X ^ N) ^ (m + 1 + 1) - a ^ (m + 1 + 1)) := by
        have h3 : X ^ (m + 1 + 1) * X ^ N ∣ X ^ (m + 1 + 1) * ((a + C c * X ^ N) ^ (m + 1 + 1) - a ^ (m + 1 + 1)) :=
          mul_dvd_mul_left _ ((dvd_mul_left _ _).trans hs)
        rw [← pow_add] at h3
        exact (pow_dvd_pow X (by omega)).trans h3
      exact Dvd.dvd.mul_left (Dvd.dvd.mul_left this _) _
    · have : (X : R[X]) ^ (N + 2) = X * X ^ (N + 1) := by ring
      rw [this]
      exact mul_dvd_mul hcol (dvd_mul_left _ _)
  rw [X_pow_dvd_iff] at h2 ⊢
  intro k hk
  have hk2 := h2 k hk
  rw [coeff_sub, coeff_sub, coeff_C_mul_X_pow] at hk2
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
  · rw [X_pow_dvd_iff] at h1
    rw [h1 k hk', ite_eq_right_iff.2 (fun h => absurd h (by omega))] at hk2
    linear_combination hk2
  · simp only [↓reduceIte] at hk2
    rw [hc] at hk2
    linear_combination hk2

end Formal

/-! ### The formal solution for the zeros -/

theorem zGam_length (N : ℕ) : (zGam N).length = N := by
  induction N with
  | zero => rfl
  | succ N ih => simp [zGam, ih]

theorem tlPP_zDelta_zero : tlPP (zDelta 0) = 0 := by simp [zDelta, zGam]

/-- `γ_{N+1} = −[ε^{N+1}] F_{N+1}(Δ_N)`. -/
theorem tlP_zGam_last (N : ℕ) :
    tlP ((zGam (N + 1)).getD N []) = -(tlPP (zF zIn (N + 1) (zDelta N))).coeff (N + 1) := by
  have : (zGam (N + 1)).getD N [] =
      tlNorm (tlScale (-1) ((zF zIn (N + 1) (zDelta N)).getD (N + 1) [])) := by
    simp only [zGam, zDelta]
    rw [List.getD_eq_getElem _ _ (by simp [zGam_length])]
    simp [zGam_length]
  rw [this, tlP_norm, tlP_scale, tlPP_coeff]
  simp

theorem tlPP_zDelta_succ (N : ℕ) :
    tlPP (zDelta (N + 1)) =
      tlPP (zDelta N) + C (-(tlPP (zF zIn (N + 1) (zDelta N))).coeff (N + 1)) * X ^ (N + 1) := by
  rw [← tlP_zGam_last]
  have e : zGam (N + 1) = zGam N ++ [(zGam (N + 1)).getD N []] := by
    conv_lhs => rw [zGam]
    congr 2
    simp [zGam, zGam_length]
  conv_lhs => rw [zDelta, e, tlPP_cons, tlPP_append, zGam_length]
  rw [zDelta, tlPP_cons]
  simp only [tlP_nil, C_0, zero_add, tlPP_cons, tlPP_nil, mul_zero, add_zero]
  ring

theorem zIn_hz : tlP (zpDPow 1 (zIn 0)).2 = 1 := by
  simp [zpDPow, zpD, zIn, tlDeriv, transPq_vals.1, tlP_add]

/-- **Formal solvability**: `Δ_N` is `O(ε)` and `F_N(Δ_N) = O(ε^{N+1})`. -/
theorem zF_zDelta_dvd (N : ℕ) :
    X ∣ tlPP (zDelta N) ∧ X ^ (N + 1) ∣ tlPP (zF zIn N (zDelta N)) := by
  induction N with
  | zero =>
    refine ⟨by simp [tlPP_zDelta_zero], ?_⟩
    rw [tlPP_zF, tlPP_zDelta_zero]
    simp [zFP, zColP, zpDPow, zIn]
  | succ N ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [tlPP_zF] at h2
    refine ⟨?_, ?_⟩
    · rw [tlPP_zDelta_succ]
      exact dvd_add h1 (Dvd.dvd.mul_left (dvd_pow_self X (Nat.succ_ne_zero N)) _)
    · rw [tlPP_zF, tlPP_zDelta_succ, tlPP_zF]
      exact zFP_step _ _ (by simp) zIn_hz h1 h2

theorem zDelta_succ_sub (N : ℕ) : X ^ (N + 1) ∣ tlPP (zDelta (N + 1)) - tlPP (zDelta N) := by
  rw [tlPP_zDelta_succ, add_sub_cancel_left]
  exact dvd_mul_left _ _

/-- The coefficients of `G_N(Δ_N)` stabilize. -/
theorem zFD_coeff_stable (N : ℕ) : ∀ k ≤ N,
    (tlPP (zF zInD N (zDelta N))).coeff k = (tlPP (zF zInD k (zDelta k))).coeff k := by
  induction N with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    rfl
  | succ N ih =>
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hk) with hk' | rfl
    · have h := zFP_cong (fun m => C (1 / (m.factorial : ℚ)))
        (fun m j => tlP (zpDPow m (zInD j)).2) (zF_zDelta_dvd N).1 (zDelta_succ_sub N)
      rw [← tlPP_zF, ← tlPP_zF, X_pow_dvd_iff] at h
      have := h k hk'
      rw [coeff_sub, sub_eq_zero] at this
      rw [this, ih k (by omega)]
    · rfl

/-- **The `β`-series**: `G_N(Δ_N) = ∑_{k ≤ N} β_k εᵏ + O(ε^{N+1})`. -/
theorem zFD_zDelta_sub_dvd (N : ℕ) :
    X ^ (N + 1) ∣ tlPP (zF zInD N (zDelta N)) -
      ∑ k ∈ Finset.range (N + 1), C (tlP (besselZeroB k)) * X ^ k := by
  rw [X_pow_dvd_iff]
  intro k hk
  rw [coeff_sub, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, hk, ↓reduceIte]
  rw [besselZeroB, tlP_norm, ← tlPP_coeff, zFD_coeff_stable N k (by omega), sub_self]

/-- `Δ_N = ∑_{1 ≤ k ≤ N} α_{k+1} εᵏ`. -/
theorem tlPP_zDelta (N : ℕ) :
    tlPP (zDelta N) = ∑ k ∈ Finset.range N, C (tlP (besselZeroA (k + 2))) * X ^ (k + 1) := by
  induction N with
  | zero => simp [tlPP_zDelta_zero]
  | succ N ih =>
    rw [tlPP_zDelta_succ, ih, Finset.sum_range_succ, ← tlP_zGam_last]
    rfl

end Azurite.DLMF
