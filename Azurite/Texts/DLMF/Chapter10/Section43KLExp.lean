/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section43KLBound
public import Azurite.Texts.DLMF.Chapter5.Section11Modulus

@[expose] public section

/-!
# DLMF §10.43(v): the Kontorovich–Lebedev transform — `K_p(ξ)/Γ(p)` for large `|ℑp|`

`2K_p(ξ)/Γ(p) = Z^{−p}n_{−p}(Z²) − c_pZ^pn_p(Z²)`, `Z = ½ξ` (`klK_expansion`), with
`n_q(u) = ∑ u^k/(k!(1+q)_k) = 1 + O(1/|ℑq|)` (`klN`) and `c_p = Γ(1−p)/Γ(1+p) = O(|ℑp|^{−2ℜp})` (`klc`).
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- `∑ u^k/(k!(1+q)_k)`. -/
noncomputable def klN (q : ℂ) (u : ℝ) : ℂ :=
  ∑' k : ℕ, (u : ℂ) ^ k / ((Nat.factorial k : ℂ) * riseProd (q + 1) k)

/-- `Γ(1−p)/Γ(1+p)`. -/
noncomputable def klc (p : ℂ) : ℂ := Gamma (1 - p) * (Gamma (1 + p))⁻¹

theorem one_le_norm_riseProd {q : ℂ} (hq : 1 ≤ |q.im|) (k : ℕ) :
    1 ≤ ‖riseProd (q + 1) k‖ ∧ (1 ≤ k → |q.im| ≤ ‖riseProd (q + 1) k‖) := by
  have h : ∀ k : ℕ, |q.im| ≤ ‖q + 1 + k‖ := fun k => by
    have := abs_im_le_norm (q + 1 + k); simpa using this
  induction k with
  | zero => simp [riseProd]
  | succ k ih =>
    rw [riseProd_succ, norm_mul]
    have h1 := h k
    have h2 : |q.im| ≤ ‖riseProd (q + 1) k‖ * ‖q + 1 + k‖ := by nlinarith [ih.1, norm_nonneg (q + 1 + k)]
    exact ⟨hq.trans h2, fun _ => h2⟩

theorem norm_klN_term_le {q : ℂ} (hq : 1 ≤ |q.im|) (u : ℝ) (k : ℕ) :
    ‖(u : ℂ) ^ k / ((Nat.factorial k : ℂ) * riseProd (q + 1) k)‖ ≤ |u| ^ k / Nat.factorial k := by
  have hf : (0 : ℝ) < Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
  have h := (one_le_norm_riseProd hq k).1
  rw [norm_div, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  gcongr
  nlinarith

theorem summable_klN {q : ℂ} (hq : 1 ≤ |q.im|) (u : ℝ) :
    Summable fun k : ℕ => (u : ℂ) ^ k / ((Nat.factorial k : ℂ) * riseProd (q + 1) k) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial |u|) (norm_klN_term_le hq u)

theorem klN_zero (q : ℂ) : klN q 0 = 1 := by
  rw [klN, tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]
  simp [riseProd]

/-- `|n_q(u) − n_q(w)| ≤ |u − w|e^M/|ℑq|` on `[0, M]`. -/
theorem norm_klN_sub_le {q : ℂ} (hq : 1 ≤ |q.im|) {M u w : ℝ} (hu : |u| ≤ M) (hw : |w| ≤ M) :
    ‖klN q u - klN q w‖ ≤ |u - w| * Real.exp M / |q.im| := by
  have hM : 0 ≤ M := (abs_nonneg u).trans hu
  have hq0 : 0 < |q.im| := by linarith
  have hs : HasSum (fun k : ℕ => (k : ℝ) * M ^ (k - 1) / Nat.factorial k) (Real.exp M) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_div, sub_zero]
    refine (hasSum_exp_real M).congr_fun fun k => ?_
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hf : ((Nat.factorial k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    rw [Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; field_simp
  rw [klN, klN, ← (summable_klN hq u).tsum_sub (summable_klN hq w)]
  have hs2 := hs.mul_left (|u - w| / |q.im|)
  rw [show |u - w| * Real.exp M / |q.im| = |u - w| / |q.im| * Real.exp M by ring]
  refine tsum_of_norm_bounded hs2 fun k => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hf : (0 : ℝ) < Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
  have h1 := (one_le_norm_riseProd hq k).2 hk
  have h2 : |u ^ k - w ^ k| ≤ |u - w| * k * M ^ (k - 1) :=
    (abs_pow_sub_pow_le u w k).trans (by gcongr; exact max_le hu hw)
  rw [← sub_div, norm_div, norm_mul, ← ofReal_pow, ← ofReal_pow, ← ofReal_sub, norm_real, Real.norm_eq_abs,
    Complex.norm_natCast]
  calc _ ≤ |u - w| * k * M ^ (k - 1) / (Nat.factorial k * |q.im|) := by gcongr
    _ = _ := by field_simp

theorem inv_Gamma_mul_klN (q : ℂ) (hq : 1 ≤ |q.im|) (u : ℝ) :
    ∑' k : ℕ, (u : ℂ) ^ k / ((Nat.factorial k : ℂ) * Gamma (q + k + 1)) = (Gamma (1 + q))⁻¹ * klN q u := by
  rw [klN, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have h0 : riseProd (q + 1) k ≠ 0 := by
    intro e; have := (one_le_norm_riseProd hq k).1; rw [e, norm_zero] at this; norm_num at this
  rw [add_comm 1 q, inv_Gamma_eq_riseProd (q + 1) k, show q + (k : ℂ) + 1 = q + 1 + k by ring]
  simp only [div_eq_mul_inv, mul_inv]
  field_simp

theorem klc_mul {p : ℂ} (h0 : p ≠ 0) (h1 : 1 - p ≠ 0) (hs : ∀ n : ℤ, p ≠ n) :
    klc p * klc (1 - p) = (p * (1 - p))⁻¹ := by
  have e1 := Gamma_add_one p h0
  have e2 := Gamma_add_one (1 - p) h1
  have hr := Complex.Gamma_mul_Gamma_one_sub p
  have hsn : Complex.sin (π * p) ≠ 0 := by rw [mul_comm]; exact (sin_mul_pi_ne_zero_iff p).2 hs
  have hn : Gamma p * Gamma (1 - p) ≠ 0 := by
    rw [hr]; exact div_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) hsn
  have g1 := left_ne_zero_of_mul hn
  have g2 := right_ne_zero_of_mul hn
  rw [klc, klc, sub_sub_cancel, add_comm 1 p, e1, add_comm 1 (1 - p), e2]
  field_simp

/-- `2K_p(ξ)/Γ(p) = Z^{−p}n_{−p}(Z²) − c_pZ^pn_p(Z²)`, `Z = ½ξ`. -/
theorem klK_expansion {p : ℂ} (hp : 1 ≤ |p.im|) (Z : ℝ) :
    klK p (2 * Z) = 1 / 2 * ((Z : ℂ) ^ (-p) * klN (-p) (Z ^ 2) - klc p * ((Z : ℂ) ^ p * klN p (Z ^ 2))) := by
  have hni : ∀ n : ℤ, p ≠ n := fun n e => by
    rw [e, intCast_im, abs_zero] at hp; norm_num at hp
  have hs := (sin_mul_pi_ne_zero_iff p).2 hni
  have hr := Complex.Gamma_mul_Gamma_one_sub p
  have hg : Gamma p ≠ 0 := by
    intro e; rw [e, zero_mul, mul_comm] at hr
    exact div_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) hs hr.symm
  have hr1 : Gamma (1 - p) = π / Complex.sin (p * π) * (Gamma p)⁻¹ := by
    rw [mul_comm (π : ℂ) p] at hr
    rw [← hr]; field_simp
  have hI : ∀ q : ℂ, 1 ≤ |q.im| → besselI q ((2 * Z : ℝ) : ℂ) =
      (Gamma (1 + q))⁻¹ * ((Z : ℂ) ^ q * klN q (Z ^ 2)) := fun q hq => by
    rw [besselI, show 1 / 2 * ((2 * Z : ℝ) : ℂ) = Z by push_cast; ring,
      show 1 / 4 * ((2 * Z : ℝ) : ℂ) ^ 2 = ((Z ^ 2 : ℝ) : ℂ) by push_cast; ring, inv_Gamma_mul_klN q hq]
    ring
  have hg2 : Gamma (1 - p) ≠ 0 := by
    rw [hr1]; exact mul_ne_zero (div_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) hs) (inv_ne_zero hg)
  rw [klK, dlmf_10_27_4 hni, hI p hp, hI (-p) (by rwa [neg_im, abs_neg]), klc,
    show 1 + -p = 1 - p by ring]
  have e : (π / 2 * ((Gamma (1 - p))⁻¹ * ((Z : ℂ) ^ (-p) * klN (-p) (Z ^ 2)) -
      (Gamma (1 + p))⁻¹ * ((Z : ℂ) ^ p * klN p (Z ^ 2))) / Complex.sin (p * π)) * (Gamma p)⁻¹ =
      1 / 2 * (π / Complex.sin (p * π) * (Gamma p)⁻¹) * ((Gamma (1 - p))⁻¹ * ((Z : ℂ) ^ (-p) * klN (-p) (Z ^ 2)) -
      (Gamma (1 + p))⁻¹ * ((Z : ℂ) ^ p * klN p (Z ^ 2))) := by ring
  rw [e, ← hr1]
  field_simp

/-- `|Γ(1−p)/Γ(1+p)| ≤ C|ℑp|^{−2ℜp}` for `0 ≤ ℜp ≤ 1`, `|ℑp| ≥ 4`. -/
theorem exists_norm_klc_le : ∃ C : ℝ, 0 < C ∧ ∀ p : ℂ, 0 ≤ p.re → p.re ≤ 1 → 4 ≤ |p.im| →
    ‖klc p‖ ≤ C * |p.im| ^ (-(2 * p.re)) := by
  set K := (2 : ℝ) ^ 2 + (2 + 1 / 2) * (3 / 2 * 2) + 1 / 8 / Real.sin (π / 8) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hQ : ∀ a y : ℝ, |a| ≤ 2 → 4 ≤ |y| → |(modulusQ a y).re| ≤ K := fun a y ha hy => by
    have hy0 : y ≠ 0 := by rintro rfl; norm_num at hy
    refine (abs_re_le_norm _).trans ((norm_modulusQ_le hy0 (by linarith)).trans ?_)
    have h1 : a ^ 2 ≤ 2 ^ 2 := by rw [← sq_abs]; gcongr
    rw [div_le_iff₀ (by linarith)]
    calc _ ≤ K := by rw [hK]; gcongr
      _ ≤ _ := by nlinarith
  refine ⟨Real.exp (2 * K), Real.exp_pos _, fun p h0 h1 hi => ?_⟩
  have hy0 : p.im ≠ 0 := by intro e; rw [e] at hi; norm_num at hi
  have hy0' : 0 < |p.im| := by linarith
  have e1 : 1 - p = ((1 - p.re : ℝ) : ℂ) + ((-p.im : ℝ) : ℂ) * I := by apply Complex.ext <;> simp
  have e2 : 1 + p = ((1 + p.re : ℝ) : ℂ) + ((p.im : ℝ) : ℂ) * I := by apply Complex.ext <;> simp
  have a1 : |1 - p.re| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have a2 : |1 + p.re| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have g1 := norm_Gamma_eq_mul_exp (x := 1 - p.re) (y := -p.im) (neg_ne_zero.2 hy0) (by rw [abs_neg]; linarith)
  have g2 := norm_Gamma_eq_mul_exp (x := 1 + p.re) (y := p.im) hy0 (by linarith)
  have q1 := abs_le.1 (hQ (1 - p.re) (-p.im) a1 (by rwa [abs_neg]))
  have q2 := abs_le.1 (hQ (1 + p.re) p.im a2 hi)
  rw [klc, norm_mul, norm_inv, e1, e2, g1, g2, abs_neg]
  have hs : 0 < √(2 * π) := by positivity
  have hP2 := Real.rpow_pos_of_pos hy0' (1 + p.re - 1 / 2)
  have hE := Real.exp_pos (-(π * |p.im|) / 2)
  have hE2 := Real.exp_pos (modulusQ (1 + p.re) p.im).re
  have e3 : |p.im| ^ (1 - p.re - 1 / 2) = |p.im| ^ (-(2 * p.re)) * |p.im| ^ (1 + p.re - 1 / 2) := by
    rw [← Real.rpow_add hy0']; congr 1; ring
  have e4 : Real.exp (modulusQ (1 - p.re) (-p.im)).re ≤ Real.exp (2 * K) * Real.exp (modulusQ (1 + p.re) p.im).re := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [q1.2, q2.1])
  rw [mul_inv_le_iff₀ (by positivity), e3]
  have hP3 := Real.rpow_pos_of_pos hy0' (-(2 * p.re))
  calc _ ≤ √(2 * π) * (|p.im| ^ (-(2 * p.re)) * |p.im| ^ (1 + p.re - 1 / 2)) * Real.exp (-(π * |p.im|) / 2) *
        (Real.exp (2 * K) * Real.exp (modulusQ (1 + p.re) p.im).re) := by gcongr
    _ = _ := by ring

end Azurite.DLMF
