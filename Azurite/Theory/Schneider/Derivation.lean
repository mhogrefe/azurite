/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Chudnovsky.Start
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

@[expose] public section

/-!
# Derivatives of polynomials in `℘`, `℘′` and `e^{2πiu}`

Integer polynomials in four variables `P, P′, E, I` stand for the functions
`Q(℘(u)/a², ℘′(u)/a³, e^{2πiu}, i)` (`spt`).  When `g₂ = 2a⁴B` and `2π = a·c` with integers
`B`, `c`, the derivation `sD B c` — `P ↦ P′`, `P′ ↦ 6P² − B`, `E ↦ c·I·E`, `I ↦ 0` — is
`a⁻¹ d/du` (`hasDerivAt_aeval_spt`, `iteratedDeriv_aeval_spt`).

At a point where `℘ = a²A` (`A` an integer), `℘′ = 0` and `e^{2πiu} = −1` the values are
Gaussian integers: `aeval (gpt A)` in `ℤ[i]` (`spt_eq_gpt`, `toComplex_aeval`), of absolute value
`≥ 1` unless zero (`one_le_norm_toComplex`), and for the monomials `P^i E^j`

  `‖(sD B c)^s (P^i E^j) (gpt A)‖ ≤ (K(i + j + s))^s · max(|A|, 1)^(i + j + s)`,
  `K = 6 + |B| + |c|`   (`norm_gval_mono_le`).
-/

namespace Azurite.Schneider

open MvPolynomial Azurite.Chudnovsky

/-- The derivatives of the variables `P, P′, E, I`. -/
noncomputable def sGen (B c : ℤ) : Fin 4 → MvPolynomial (Fin 4) ℤ :=
  ![X 1, monomial (Finsupp.single 0 2) 6 + C (-B), C c * X 2 * X 3, 0]

/-- The derivation `P ↦ P′`, `P′ ↦ 6P² − B`, `E ↦ c·I·E`, `I ↦ 0`. -/
noncomputable def sD (B c : ℤ) :
    Derivation ℤ (MvPolynomial (Fin 4) ℤ) (MvPolynomial (Fin 4) ℤ) := mkDerivation ℤ (sGen B c)

/-- The size constant of the derivation. -/
noncomputable def sK (B c : ℤ) : ℝ := 6 + |(B : ℝ)| + |(c : ℝ)|

theorem sK_pos (B c : ℤ) : 0 < sK B c := by unfold sK; positivity

theorem totalDegree_sGen_le (B c : ℤ) (i : Fin 4) : (sGen B c i).totalDegree ≤ 2 := by
  fin_cases i
  · show (X 1 : MvPolynomial (Fin 4) ℤ).totalDegree ≤ 2
    rw [totalDegree_X]; omega
  · show (monomial (Finsupp.single 0 2) 6 + C (-B) : MvPolynomial (Fin 4) ℤ).totalDegree ≤ 2
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_monomial_le _ _).trans
        (by rw [Finsupp.sum_single_index rfl]; exact le_refl 2)
    · rw [totalDegree_C]; omega
  · show (C c * X 2 * X 3 : MvPolynomial (Fin 4) ℤ).totalDegree ≤ 2
    refine (totalDegree_mul _ _).trans ?_
    have h1 := totalDegree_mul (C c : MvPolynomial (Fin 4) ℤ) (X 2)
    rw [totalDegree_C, totalDegree_X] at h1
    rw [totalDegree_X]
    omega
  · show (0 : MvPolynomial (Fin 4) ℤ).totalDegree ≤ 2
    simp

theorem ml1_sGen_le (B c : ℤ) (i : Fin 4) : ml1 (sGen B c i) ≤ sK B c := by
  have hB := abs_nonneg (B : ℝ)
  have hc := abs_nonneg (c : ℝ)
  unfold sK
  fin_cases i
  · have := ml1_X_le (σ := Fin 4) 1
    show ml1 (X 1 : MvPolynomial (Fin 4) ℤ) ≤ _
    linarith
  · show ml1 (monomial (Finsupp.single 0 2) 6 + C (-B) : MvPolynomial (Fin 4) ℤ) ≤ _
    refine (ml1_add_le _ _).trans ?_
    have h1 := ml1_monomial_le (Finsupp.single (0 : Fin 4) 2) 6
    have h2 := ml1_C_le (σ := Fin 4) (-B)
    push_cast at h1 h2
    rw [abs_neg] at h2
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 6)] at h1
    linarith
  · show ml1 (C c * X 2 * X 3 : MvPolynomial (Fin 4) ℤ) ≤ _
    refine (ml1_mul_le _ _).trans ?_
    have h1 := ml1_C_mul_X_le c (2 : Fin 4)
    have h2 := ml1_X_le (σ := Fin 4) 3
    have h3 := ml1_nonneg (C c * X 2 : MvPolynomial (Fin 4) ℤ)
    nlinarith [ml1_nonneg (X 3 : MvPolynomial (Fin 4) ℤ)]
  · show ml1 (0 : MvPolynomial (Fin 4) ℤ) ≤ _
    rw [ml1_zero]
    linarith

theorem totalDegree_sD_iterate_le (B c : ℤ) (p : MvPolynomial (Fin 4) ℤ) (n : ℕ) :
    ((sD B c)^[n] p).totalDegree ≤ p.totalDegree + n :=
  totalDegree_iterate_le (totalDegree_sGen_le B c) p n

theorem ml1_sD_iterate_le (B c : ℤ) (p : MvPolynomial (Fin 4) ℤ) (n : ℕ) :
    ml1 ((sD B c)^[n] p) ≤ (sK B c * (p.totalDegree + n : ℕ)) ^ n * ml1 p :=
  ml1_iterate_le (sK_pos B c).le (ml1_sGen_le B c) (totalDegree_sGen_le B c) p n

/-! ### The functions -/

/-- The point `(℘(u)/a², ℘′(u)/a³, e^{2πiu}, i)`. -/
noncomputable def spt (L : PeriodPair) (a u : ℂ) : Fin 4 → ℂ :=
  ![L.weierstrassP u / a ^ 2, L.derivWeierstrassP u / a ^ 3,
    Complex.exp (2 * Real.pi * Complex.I * u), Complex.I]

variable {L : PeriodPair} {a : ℂ} {B c : ℤ}

theorem hasDerivAt_spt (ha : a ≠ 0) (hg : L.g₂ = 2 * a ^ 4 * B) (hc : 2 * (Real.pi : ℂ) = a * c)
    {u : ℂ} (hu : u ∉ L.lattice) (i : Fin 4) :
    HasDerivAt (fun w => spt L a w i) (a * aeval (spt L a u) (sGen B c i)) u := by
  have hU := (isOpen_compl_lattice L).mem_nhds hu
  fin_cases i
  · show HasDerivAt (fun w => L.weierstrassP w / a ^ 2) (a * aeval (spt L a u) (X 1)) u
    have h := (L.differentiableOn_weierstrassP.differentiableAt hU).hasDerivAt
    rw [L.deriv_weierstrassP] at h
    convert h.div_const (a ^ 2) using 1
    simp only [aeval_X, spt, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
  · show HasDerivAt (fun w => L.derivWeierstrassP w / a ^ 3)
      (a * aeval (spt L a u) (monomial (Finsupp.single 0 2) 6 + C (-B))) u
    have h := (L.differentiableOn_derivWeierstrassP.differentiableAt hU).hasDerivAt
    rw [deriv_derivWeierstrassP L hu, hg] at h
    convert h.div_const (a ^ 3) using 1
    simp [spt, aeval_monomial]
    field_simp
    ring
  · show HasDerivAt (fun w => Complex.exp (2 * Real.pi * Complex.I * w))
      (a * aeval (spt L a u) (C c * X 2 * X 3)) u
    have h1 : HasDerivAt (fun w : ℂ => 2 * Real.pi * Complex.I * w)
        (2 * Real.pi * Complex.I) u := by
      simpa using (hasDerivAt_id u).const_mul (2 * Real.pi * Complex.I)
    convert h1.cexp using 1
    simp [spt]
    rw [hc]
    ring
  · show HasDerivAt (fun _ => Complex.I) (a * aeval (spt L a u) (0 : MvPolynomial (Fin 4) ℤ)) u
    simpa using hasDerivAt_const u Complex.I

/-- **`sD B c` is `a⁻¹ d/du`.** -/
theorem hasDerivAt_aeval_spt (ha : a ≠ 0) (hg : L.g₂ = 2 * a ^ 4 * B)
    (hc : 2 * (Real.pi : ℂ) = a * c) {u : ℂ} (hu : u ∉ L.lattice) (Q : MvPolynomial (Fin 4) ℤ) :
    HasDerivAt (fun w => aeval (spt L a w) Q) (a * aeval (spt L a u) (sD B c Q)) u := by
  induction Q using MvPolynomial.induction_on with
  | C k =>
    have h0 : sD B c (C k) = 0 := by
      rw [← MvPolynomial.algebraMap_eq]
      exact (sD B c).map_algebraMap k
    rw [h0, map_zero, mul_zero]
    simpa using hasDerivAt_const u ((k : ℂ))
  | add p q hp hq =>
    simp only [map_add, mul_add]
    exact hp.add hq
  | mul_X p i hp =>
    have h := hp.mul (hasDerivAt_spt ha hg hc hu i)
    have hD : sD B c (X i) = sGen B c i := mkDerivation_X _ _ _
    simp only [map_mul, aeval_X, Derivation.leibniz, map_add, smul_eq_mul, hD]
    convert h using 1
    ring

theorem iteratedDeriv_aeval_spt (ha : a ≠ 0) (hg : L.g₂ = 2 * a ^ 4 * B)
    (hc : 2 * (Real.pi : ℂ) = a * c) (Q : MvPolynomial (Fin 4) ℤ) (n : ℕ) {u : ℂ}
    (hu : u ∉ L.lattice) :
    iteratedDeriv n (fun w => aeval (spt L a w) Q) u
      = a ^ n * aeval (spt L a u) ((sD B c)^[n] Q) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hev : iteratedDeriv n (fun w => aeval (spt L a w) Q)
        =ᶠ[nhds u] fun w => a ^ n * aeval (spt L a w) ((sD B c)^[n] Q) := by
      filter_upwards [(isOpen_compl_lattice L).mem_nhds hu] with w hw
      exact ih hw
    rw [hev.deriv_eq, ((hasDerivAt_aeval_spt ha hg hc hu _).const_mul (a ^ n)).deriv]
    ring

/-! ### Gaussian integer values -/

/-- The point `(A, 0, −1, i)` in `ℤ[i]`. -/
def gpt (A : ℤ) : Fin 4 → GaussianInt := ![(A : GaussianInt), 0, -1, ⟨0, 1⟩]

theorem toComplex_aeval (g : Fin 4 → GaussianInt) (R : MvPolynomial (Fin 4) ℤ) :
    GaussianInt.toComplex (aeval g R) = aeval (fun i => GaussianInt.toComplex (g i)) R := by
  rw [map_aeval, aeval_eq_eval₂Hom]
  have : (GaussianInt.toComplex.comp (algebraMap ℤ GaussianInt)) = algebraMap ℤ ℂ :=
    RingHom.ext_int _ _
  rw [this]

theorem toComplex_gpt (A : ℤ) :
    (fun i => GaussianInt.toComplex (gpt A i)) = ![(A : ℂ), 0, -1, Complex.I] := by
  funext i
  fin_cases i
  · simp [gpt]
  · simp [gpt]
  · simp [gpt]
  · show GaussianInt.toComplex ⟨0, 1⟩ = Complex.I
    rw [GaussianInt.toComplex_def']
    simp

/-- The functions at a point with `℘ = a²A`, `℘′ = 0`, `e^{2πiu} = −1`. -/
theorem spt_eq_gpt {A : ℤ} (ha : a ≠ 0) {u : ℂ} (hP : L.weierstrassP u = a ^ 2 * A)
    (hP' : L.derivWeierstrassP u = 0)
    (hE : Complex.exp (2 * Real.pi * Complex.I * u) = -1) :
    spt L a u = fun i => GaussianInt.toComplex (gpt A i) := by
  rw [toComplex_gpt, spt, hP, hP', hE, zero_div, mul_div_cancel_left₀ _ (pow_ne_zero 2 ha)]

/-- **A nonzero Gaussian integer has absolute value `≥ 1`.** -/
theorem one_le_norm_toComplex {z : GaussianInt} (hz : z ≠ 0) :
    1 ≤ ‖GaussianInt.toComplex z‖ := by
  have h1 : (1 : ℤ) ≤ z.norm := GaussianInt.norm_pos.mpr hz
  have h2 : (1 : ℝ) ≤ Complex.normSq (GaussianInt.toComplex z) := by
    rw [← GaussianInt.intCast_real_norm]
    exact_mod_cast h1
  rw [← Complex.sq_norm] at h2
  nlinarith [norm_nonneg (GaussianInt.toComplex z)]

theorem norm_gval_le (A : ℤ) (R : MvPolynomial (Fin 4) ℤ) {d : ℕ} (hd : R.totalDegree ≤ d) :
    ‖GaussianInt.toComplex (aeval (gpt A) R)‖ ≤ ml1 R * (max |(A : ℝ)| 1) ^ d := by
  rw [toComplex_aeval, toComplex_gpt]
  refine norm_aeval_le_ml1 (le_max_right _ _) (fun i => ?_) R hd
  fin_cases i
  · show ‖(A : ℂ)‖ ≤ _
    rw [Complex.norm_intCast]
    exact le_max_left _ _
  · show ‖(0 : ℂ)‖ ≤ _
    rw [norm_zero]
    exact le_trans zero_le_one (le_max_right _ _)
  · show ‖(-1 : ℂ)‖ ≤ _
    rw [norm_neg, norm_one]
    exact le_max_right _ _
  · show ‖Complex.I‖ ≤ _
    rw [Complex.norm_I]
    exact le_max_right _ _

/-- The monomial `P^i E^j`. -/
noncomputable def mono (i j : ℕ) : MvPolynomial (Fin 4) ℤ := X 0 ^ i * X 2 ^ j

theorem totalDegree_mono_le (i j : ℕ) : (mono i j).totalDegree ≤ i + j := by
  unfold mono
  refine (totalDegree_mul _ _).trans ?_
  have h1 := totalDegree_X_pow (R := ℤ) (0 : Fin 4) i
  have h2 := totalDegree_X_pow (R := ℤ) (2 : Fin 4) j
  omega

theorem ml1_mono_le (i j : ℕ) : ml1 (mono i j) ≤ 1 :=
  ml1_mul_le_one (ml1_X_pow_le _ _) (ml1_X_pow_le _ _)

/-- **The size of the Gaussian integer values of the derivatives of a monomial.** -/
theorem norm_gval_mono_le (A B c : ℤ) (i j s : ℕ) :
    ‖GaussianInt.toComplex (aeval (gpt A) ((sD B c)^[s] (mono i j)))‖
      ≤ (sK B c * (i + j + s : ℕ)) ^ s * (max |(A : ℝ)| 1) ^ (i + j + s) := by
  have hdeg : ((sD B c)^[s] (mono i j)).totalDegree ≤ i + j + s :=
    (totalDegree_sD_iterate_le B c _ s).trans (by have := totalDegree_mono_le i j; omega)
  refine (norm_gval_le A _ hdeg).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (ml1_sD_iterate_le B c _ s).trans ?_
  have hK := (sK_pos B c).le
  calc (sK B c * ((mono i j).totalDegree + s : ℕ)) ^ s * ml1 (mono i j)
      ≤ (sK B c * (i + j + s : ℕ)) ^ s * 1 := by
        refine mul_le_mul ?_ (ml1_mono_le i j) (ml1_nonneg _) (by positivity)
        refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ hK) _
        exact_mod_cast (by have := totalDegree_mono_le i j; omega :
          (mono i j).totalDegree + s ≤ i + j + s)
    _ = _ := mul_one _

end Azurite.Schneider
