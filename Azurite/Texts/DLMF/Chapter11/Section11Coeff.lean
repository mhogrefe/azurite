/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter1.Section13
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-!
# The coefficients `a_k(λ)` of 11.11.8 and 11.11.10

With `w = t + ℓ sinh t` the expansions of `𝐀_ν(λν)`, `𝐀_{−ν}(λν)` come from `dt/dw = ∑ a_k(ℓ)w^{2k}`. In the variables `u = 1/w′ = 1/(1 + ℓ cosh t)`, `X = ℓ sinh t/w′`
the derivation `d/dw` acts on polynomials: `X ↦ u(1 − u) − uX²`, `u ↦ −Xu²` (`angDelta`). So `f_j = (d/dw)^j(dt/dw)` is a polynomial in `X, u` (`angf`), and
`(2k)!a_k(ℓ) = f_{2k}` at `t = 0`, i.e. `X = 0`, `u = 1/(1 + ℓ)` (`angAk`).

* 11.11.9: `dlmf_11_11_9`.
* 11.11.9_5: the operator `ℓ∂/∂ℓ` at fixed `w` is another derivation (`angTheta`), it commutes with `angDelta`, and
  `(ℓ∂/∂ℓ)²(dt/dw) = (1 − ℓ²)(d/dw)²(dt/dw)`; apply `(d/dw)^{2k}` and put `t = 0` (`dlmf_11_11_9_5`).
-/

open Complex Filter Topology Set MvPolynomial
open scoped Nat

namespace Azurite.DLMF

/-- `d/dw`: `X ↦ u(1 − u) − uX²`, `u ↦ −Xu²` (`X = X₀`, `u = X₁`). -/
noncomputable def angDelta : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
  mkDerivation ℂ ![X 1 * (1 - X 1) - X 1 * X 0 ^ 2, -(X 0 * X 1 ^ 2)]

/-- `ℓ∂/∂ℓ` at fixed `w`: `X ↦ X(2u − 1 + X²)`, `u ↦ −u(1 − u) + X²u`. -/
noncomputable def angTheta : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
  mkDerivation ℂ ![X 0 * (2 * X 1 - 1 + X 0 ^ 2), -(X 1 * (1 - X 1)) + X 0 ^ 2 * X 1]

theorem angDelta_X0 : angDelta (X 0) = X 1 * (1 - X 1) - X 1 * X 0 ^ 2 := by simp [angDelta, mkDerivation_X]
theorem angDelta_X1 : angDelta (X 1) = -(X 0 * X 1 ^ 2) := by simp [angDelta, mkDerivation_X]
theorem angTheta_X0 : angTheta (X 0) = X 0 * (2 * X 1 - 1 + X 0 ^ 2) := by simp [angTheta, mkDerivation_X]
theorem angTheta_X1 : angTheta (X 1) = -(X 1 * (1 - X 1)) + X 0 ^ 2 * X 1 := by simp [angTheta, mkDerivation_X]

/-- `f_j = (d/dw)^j(dt/dw)`. -/
noncomputable def angf : ℕ → MvPolynomial (Fin 2) ℂ
  | 0 => X 1
  | j + 1 => angDelta (angf j)

/-- `f_j = u·g_j`. -/
noncomputable def angg : ℕ → MvPolynomial (Fin 2) ℂ
  | 0 => 1
  | j + 1 => angDelta (angg j) - X 0 * X 1 * angg j

theorem angf_eq (j : ℕ) : angf j = X 1 * angg j := by
  induction j with
  | zero => simp [angf, angg]
  | succ j ih => rw [angf, ih, Derivation.leibniz, angDelta_X1, angg]; simp only [smul_eq_mul]; ring

theorem angDelta_angTheta_comm (p : MvPolynomial (Fin 2) ℂ) : angDelta (angTheta p) = angTheta (angDelta p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [show (C a : MvPolynomial (Fin 2) ℂ) = algebraMap ℂ _ a from rfl, Derivation.map_algebraMap, Derivation.map_algebraMap, map_zero, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hi : angDelta (angTheta (X i)) = angTheta (angDelta (X i)) := by
      have h2 : ∀ D : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ), D 2 = 0 := fun D => by
        have := D.map_natCast 2; simpa using this
      fin_cases i
      · simp only [Fin.zero_eta, angTheta_X0, angDelta_X0, Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, Derivation.map_one_eq_zero, angTheta_X1, angDelta_X1,
          smul_eq_mul, h2, nsmul_eq_mul]
        push_cast; ring
      · simp only [Fin.mk_one, angTheta_X1, angDelta_X1, Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, angTheta_X0, angDelta_X0,
          smul_eq_mul, nsmul_eq_mul]
        push_cast; ring
    simp only [Derivation.leibniz, map_add, smul_eq_mul, hp, hi]; ring

theorem angTheta_sq_angf_succ (j : ℕ) : angTheta (angTheta (angf (j + 1))) = angDelta (angTheta (angTheta (angf j))) := by
  rw [angf, ← angDelta_angTheta_comm, ← angDelta_angTheta_comm]

/-! ### Evaluation on `t` -/

/-- `w′(t) = 1 + ℓ cosh t`. -/
noncomputable def angWp (l t : ℂ) : ℂ := 1 + l * cosh t

/-- `(X, u)` at `t`. -/
noncomputable def angPt (l t : ℂ) : Fin 2 → ℂ := ![l * sinh t / angWp l t, (angWp l t)⁻¹]

theorem hasDerivAt_angWp (l t : ℂ) : HasDerivAt (angWp l) (l * sinh t) t := ((Complex.hasDerivAt_cosh t).const_mul l).const_add 1

/-- `d/dt p(X, u) = w′·(δp)(X, u)`. -/
theorem hasDerivAt_eval_angPt {l t : ℂ} (h : angWp l t ≠ 0) (p : MvPolynomial (Fin 2) ℂ) :
    HasDerivAt (fun t => eval (angPt l t) p) (angWp l t * eval (angPt l t) (angDelta p)) t := by
  have h0 : HasDerivAt (fun t => l * sinh t / angWp l t) (angWp l t * eval (angPt l t) (angDelta (X 0))) t := by
    refine (((Complex.hasDerivAt_sinh t).const_mul l).div (hasDerivAt_angWp l t) h).congr_deriv ?_
    rw [angDelta_X0]
    have e : l * cosh t = angWp l t - 1 := by rw [angWp]; ring
    simp only [map_sub, map_mul, map_pow, eval_X, map_one, angPt, Matrix.cons_val_zero, Matrix.cons_val_one, e]
    field_simp
  have h1 : HasDerivAt (fun t => (angWp l t)⁻¹) (angWp l t * eval (angPt l t) (angDelta (X 1))) t := by
    refine ((hasDerivAt_angWp l t).inv h).congr_deriv ?_
    rw [angDelta_X1]
    simp only [map_neg, map_mul, map_pow, eval_X, angPt, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show (C a : MvPolynomial (Fin 2) ℂ) = algebraMap ℂ _ a from rfl, Derivation.map_algebraMap, map_zero, mul_zero]
    simp only [algebraMap_eq, eval_C]; exact hasDerivAt_const t a
  | add p q hp hq => simp only [map_add]; exact (hp.add hq).congr_deriv (by ring)
  | mul_X p i hp =>
    have hi : HasDerivAt (fun t => eval (angPt l t) (X i)) (angWp l t * eval (angPt l t) (angDelta (X i))) t := by
      fin_cases i
      · exact h0.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [angPt])
      · exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [angPt])
    simp only [map_mul, Derivation.leibniz, map_add, smul_eq_mul]
    exact (hp.mul hi).congr_deriv (by ring)

theorem eventually_angWp_ne {l t : ℂ} (h : angWp l t ≠ 0) : ∀ᶠ s in 𝓝 t, angWp l s ≠ 0 := (hasDerivAt_angWp l t).continuousAt.eventually_ne h

/-- `(ℓ∂/∂ℓ)²f_j = (1 − ℓ²)f_{j+2}`. -/
theorem eval_angTheta_sq (l : ℂ) (j : ℕ) : ∀ t, angWp l t ≠ 0 → eval (angPt l t) (angTheta (angTheta (angf j))) = (1 - l ^ 2) * eval (angPt l t) (angf (j + 2)) := by
  induction j with
  | zero =>
    intro t h
    have h2 : ∀ D : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ), D 1 = 0 := fun D => D.map_one_eq_zero
    have hc := Complex.cosh_sq_sub_sinh_sq t
    have hrel : l ^ 2 * (angWp l t)⁻¹ ^ 2 = (1 - (angWp l t)⁻¹) ^ 2 - (l * sinh t / angWp l t) ^ 2 := by
      have e : l * cosh t = angWp l t - 1 := by rw [angWp]; ring
      have e2 : (l * cosh t) ^ 2 - (l * sinh t) ^ 2 = l ^ 2 := by linear_combination l ^ 2 * hc
      rw [e] at e2
      field_simp; linear_combination -e2
    have hu : (angWp l t)⁻¹ ≠ 0 := inv_ne_zero h
    refine mul_left_cancel₀ (pow_ne_zero 2 hu) ?_
    simp only [angf, angDelta_X1, angTheta_X1, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow, map_sub, h2, angTheta_X0, angDelta_X0, smul_eq_mul, nsmul_eq_mul,
      map_mul, map_pow, eval_X, map_one, map_zero, map_ofNat, angPt, Matrix.cons_val_zero, Matrix.cons_val_one, map_natCast]
    generalize l * sinh t / angWp l t = x at *
    generalize (angWp l t)⁻¹ = u at *
    push_cast
    linear_combination (3 * x ^ 2 * u ^ 3 + u ^ 4 - u ^ 3) * hrel
  | succ j ih =>
    intro t h
    have d1 := hasDerivAt_eval_angPt h (angTheta (angTheta (angf j)))
    have d2 := (hasDerivAt_eval_angPt h (angf (j + 2))).const_mul (1 - l ^ 2)
    have h3 := d1.unique (d2.congr_of_eventuallyEq ((eventually_angWp_ne h).mono fun s hs => ih s hs))
    rw [angTheta_sq_angf_succ]
    refine mul_left_cancel₀ h ?_
    rw [h3, show j + 1 + 2 = j + 2 + 1 by ring, show angf (j + 2 + 1) = angDelta (angf (j + 2)) from rfl]; ring

/-- `f_j(−t) = (−1)^jf_j(t)`. -/
theorem eval_angf_neg (l : ℂ) (j : ℕ) : ∀ t, angWp l t ≠ 0 → eval (angPt l (-t)) (angf j) = (-1) ^ j * eval (angPt l t) (angf j) := by
  have hev : ∀ t, angWp l (-t) = angWp l t := fun t => by rw [angWp, angWp, Complex.cosh_neg]
  induction j with
  | zero => intro t _; simp [angf, angPt, hev]
  | succ j ih =>
    intro t h
    have d1 := (hasDerivAt_eval_angPt (t := -t) (by rwa [hev]) (angf j)).comp t (hasDerivAt_neg t)
    have d2 := (hasDerivAt_eval_angPt h (angf j)).const_mul ((-1) ^ j)
    have h3 := d1.unique (d2.congr_of_eventuallyEq ((eventually_angWp_ne h).mono fun s hs => ih s hs))
    rw [hev] at h3
    refine mul_left_cancel₀ h ?_
    rw [angf, pow_succ]; linear_combination -h3

/-! ### The coefficients -/

/-- The point `t = 0`: `X = 0`, `u = 1/(1 + ℓ)`. -/
theorem angPt_zero (l : ℂ) : angPt l 0 = ![0, (1 + l)⁻¹] := by simp [angPt, angWp]

/-- `a_k(λ)`, `(2k)!a_k(λ) = (d/dw)^{2k}(dt/dw)` at `w = 0`, `w = t + λ sinh t`. -/
noncomputable def angAk (k : ℕ) (l : ℂ) : ℂ := eval ![0, (1 + l)⁻¹] (angf (2 * k)) / ((2 * k)! : ℂ)

theorem eval_angf_odd {l : ℂ} (hl : 1 + l ≠ 0) (k : ℕ) : eval ![0, (1 + l)⁻¹] (angf (2 * k + 1)) = 0 := by
  have h := eval_angf_neg l (2 * k + 1) 0 (by simpa [angWp] using hl)
  rw [neg_zero, angPt_zero, pow_succ, pow_mul] at h
  norm_num at h
  linear_combination (1 / 2) * h

/-- `ℓ·d/dℓ` of `p(0, 1/(1 + ℓ))`. -/
theorem hasDerivAt_eval_angTheta {l : ℂ} (hl : 1 + l ≠ 0) (p : MvPolynomial (Fin 2) ℂ) :
    ∃ d : ℂ, HasDerivAt (fun l : ℂ => eval ![0, (1 + l)⁻¹] p) d l ∧ l * d = eval ![0, (1 + l)⁻¹] (angTheta p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, by simp only [eval_C]; exact hasDerivAt_const l a, ?_⟩
    rw [show (C a : MvPolynomial (Fin 2) ℂ) = algebraMap ℂ _ a from rfl, Derivation.map_algebraMap, map_zero, mul_zero]
  | add p q hp hq =>
    obtain ⟨d1, a1, b1⟩ := hp
    obtain ⟨d2, a2, b2⟩ := hq
    exact ⟨d1 + d2, by simp only [map_add]; exact a1.add a2, by rw [map_add, map_add, ← b1, ← b2]; ring⟩
  | mul_X p i hp =>
    obtain ⟨d1, a1, b1⟩ := hp
    have hi : ∃ d : ℂ, HasDerivAt (fun l : ℂ => eval ![0, (1 + l)⁻¹] (X i)) d l ∧ l * d = eval ![0, (1 + l)⁻¹] (angTheta (X i)) := by
      fin_cases i
      · refine ⟨0, by simpa using hasDerivAt_const l (0 : ℂ), ?_⟩
        rw [Fin.zero_eta, angTheta_X0]; simp
      · refine ⟨-1 / (1 + l) ^ 2, ?_, ?_⟩
        · exact ((((hasDerivAt_id l).const_add 1).inv hl).congr_of_eventuallyEq (Eventually.of_forall fun m => by simp))
        · rw [Fin.mk_one, angTheta_X1]
          simp only [map_add, map_neg, map_mul, map_sub, map_one, map_pow, eval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
          field_simp; ring
    obtain ⟨d2, a2, b2⟩ := hi
    refine ⟨d1 * eval ![0, (1 + l)⁻¹] (X i) + eval ![0, (1 + l)⁻¹] p * d2, by simp only [map_mul]; exact a1.mul a2, ?_⟩
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, ← b1, ← b2]; ring

/-- **DLMF 11.11.9**, `λ ≠ −1`. -/
theorem dlmf_11_11_9 {l : ℂ} (hl : 1 + l ≠ 0) : angAk 0 l = 1 / (1 + l) ∧ angAk 1 l = -(l / (2 * (1 + l) ^ 4)) ∧
    angAk 2 l = (9 * l ^ 2 - l) / (24 * (1 + l) ^ 7) ∧ angAk 3 l = -((225 * l ^ 3 - 54 * l ^ 2 + l) / (720 * (1 + l) ^ 10)) := by
  have hD : ∀ n : ℕ, angDelta (n : MvPolynomial (Fin 2) ℂ) = 0 := fun n => angDelta.map_natCast n
  have hO : ∀ n : ℕ, [n.AtLeastTwo] → angDelta (OfNat.ofNat n : MvPolynomial (Fin 2) ℂ) = 0 := fun n _ => hD n
  have f1 : angf 1 = X 1 * (-(X 0 * X 1)) := by simp only [angf, angDelta_X1]; ring
  have step : ∀ {j : ℕ} {p q : MvPolynomial (Fin 2) ℂ}, angf j = p → angDelta p = q → angf (j + 1) = q := fun h1 h2 => by rw [angf, h1, h2]
  have f2 : angf 2 = X 1 * (3 * X 0 ^ 2 * X 1 ^ 2 + X 1 ^ 3 - X 1 ^ 2) := step f1 (by
    simp only [Derivation.leibniz, map_neg, angDelta_X0, angDelta_X1, smul_eq_mul]; ring)
  have f3 : angf 3 = X 1 * (-(15 * X 0 ^ 3 * X 1 ^ 3) - 10 * X 0 * X 1 ^ 4 + 9 * X 0 * X 1 ^ 3) := step f2 (by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, angDelta_X0, angDelta_X1, hO, smul_eq_mul, nsmul_eq_mul]; push_cast; ring)
  have f4 : angf 4 = X 1 * (105 * X 0 ^ 4 * X 1 ^ 4 + 105 * X 0 ^ 2 * X 1 ^ 5 - 90 * X 0 ^ 2 * X 1 ^ 4 + 10 * X 1 ^ 6 - 19 * X 1 ^ 5 + 9 * X 1 ^ 4) := step f3 (by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_neg, map_add, map_sub, angDelta_X0, angDelta_X1, hO, smul_eq_mul, nsmul_eq_mul]; push_cast; ring)
  have f5 : angf 5 = X 1 * (-(945 * X 0 ^ 5 * X 1 ^ 5) - 1260 * X 0 ^ 3 * X 1 ^ 6 + 1050 * X 0 ^ 3 * X 1 ^ 5 - 280 * X 0 * X 1 ^ 7 + 504 * X 0 * X 1 ^ 6 - 225 * X 0 * X 1 ^ 5) :=
    step f4 (by simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, angDelta_X0, angDelta_X1, hO, smul_eq_mul, nsmul_eq_mul]; push_cast; ring)
  have f6 : angf 6 = X 1 * (10395 * X 0 ^ 6 * X 1 ^ 6 + 17325 * X 0 ^ 4 * X 1 ^ 7 - 14175 * X 0 ^ 4 * X 1 ^ 6 + 6300 * X 0 ^ 2 * X 1 ^ 8 - 10962 * X 0 ^ 2 * X 1 ^ 7 +
      4725 * X 0 ^ 2 * X 1 ^ 6 + 280 * X 1 ^ 9 - 784 * X 1 ^ 8 + 729 * X 1 ^ 7 - 225 * X 1 ^ 6) :=
    step f5 (by simp only [Derivation.leibniz, Derivation.leibniz_pow, map_neg, map_add, map_sub, angDelta_X0, angDelta_X1, hO, smul_eq_mul, nsmul_eq_mul]; push_cast; ring)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [angAk, angf]
  · rw [angAk, show 2 * 1 = 2 by norm_num, f2]
    simp only [map_mul, map_add, map_sub, map_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, map_ofNat, Nat.factorial]
    push_cast; field_simp; ring
  · rw [angAk, show 2 * 2 = 4 by norm_num, f4]
    simp only [map_mul, map_add, map_sub, map_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, map_ofNat, Nat.factorial]
    push_cast; field_simp; ring
  · rw [angAk, show 2 * 3 = 6 by norm_num, f6]
    simp only [map_mul, map_add, map_sub, map_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, map_ofNat, Nat.factorial]
    push_cast; field_simp; ring

/-- **DLMF 11.11.9_5**: `a_{k+1}(λ) = λ/(1 − λ²)·(λa_k″(λ) + a_k′(λ))/((2k+1)(2k+2))`, `λ ≠ ±1`. -/
theorem dlmf_11_11_9_5 {l : ℂ} (h1 : 1 + l ≠ 0) (h2 : 1 - l ≠ 0) (k : ℕ) :
    angAk (k + 1) l = l / (1 - l ^ 2) * ((l * deriv (deriv (angAk k)) l + deriv (angAk k) l) / ((2 * k + 1) * (2 * k + 2))) := by
  set F : ℂ → ℂ := fun l => eval ![0, (1 + l)⁻¹] (angf (2 * k)) with hF
  set G : ℂ → ℂ := fun l => eval ![0, (1 + l)⁻¹] (angTheta (angf (2 * k))) with hG
  have hf : ((2 * k)! : ℂ) ≠ 0 := by exact_mod_cast (2 * k).factorial_ne_zero
  have hU : ∀ᶠ m in 𝓝 l, 1 + m ≠ 0 := (by fun_prop : ContinuousAt (fun m : ℂ => 1 + m) l).eventually_ne h1
  have dF : ∀ m, 1 + m ≠ 0 → HasDerivAt F (deriv F m) m ∧ m * deriv F m = G m := fun m hm => by
    obtain ⟨d, a, b⟩ := hasDerivAt_eval_angTheta hm (angf (2 * k))
    have : deriv F m = d := a.deriv
    rw [this]; exact ⟨a, b⟩
  obtain ⟨d, a, b⟩ := hasDerivAt_eval_angTheta h1 (angTheta (angf (2 * k)))
  -- `F″` exists since `F` is holomorphic near `l`
  have hFa : AnalyticAt ℂ F l := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    exact hU.mono fun m hm => (dF m hm).1.differentiableAt
  have dF2 : HasDerivAt (deriv F) (deriv (deriv F) l) l := hFa.deriv.differentiableAt.hasDerivAt
  have h3 : HasDerivAt (fun m => m * deriv F m) (deriv F l + l * deriv (deriv F) l) l := by
    exact (((hasDerivAt_id l).mul dF2).congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have h4 := h3.unique (a.congr_of_eventuallyEq (hU.mono fun m hm => (dF m hm).2))
  have h5 := eval_angTheta_sq l (2 * k) 0 (by simpa [angWp] using h1)
  rw [angPt_zero, ← b, ← h4] at h5
  have hA : angAk k = fun m => F m / ((2 * k)! : ℂ) := rfl
  have e1 : deriv (angAk k) = fun m => deriv F m / ((2 * k)! : ℂ) := by rw [hA]; funext m; exact deriv_div_const _
  have e2 : deriv (deriv (angAk k)) l = deriv (deriv F) l / ((2 * k)! : ℂ) := by rw [e1]; exact deriv_div_const _
  have hl2 : 1 - l ^ 2 ≠ 0 := by rw [show 1 - l ^ 2 = (1 + l) * (1 - l) by ring]; exact mul_ne_zero h1 h2
  have h6 : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
  have h7 : (2 * (k : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 2 ≠ 0)
  have h8 : ((2 * (k + 1))! : ℂ) = (2 * k + 2) * ((2 * k + 1) * ((2 * k)! : ℂ)) := by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [e2, e1, angAk, h8, show 2 * (k + 1) = 2 * k + 2 by ring]
  generalize eval ![0, (1 + l)⁻¹] (angf (2 * k + 2)) = V at h5 ⊢
  field_simp
  linear_combination -h5

end Azurite.DLMF
