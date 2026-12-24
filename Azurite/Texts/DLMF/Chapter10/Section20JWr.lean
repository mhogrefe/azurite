/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20Decay
public import Azurite.Texts.DLMF.Chapter10.Section14Hansen
public import Azurite.Texts.DLMF.Chapter2.Section8CaseIIError

@[expose] public section

/-!
# `J_ν(νz)` in the variable `ζ` is recessive as `ζ → +∞`

`u(x) = J_ν(νx)` solves `x²u″ + xu′ + ν²(x² − 1)u = 0` (`besselJ_scaled_ode`), so
`W_J = q^{−1/2} J_ν(νz(ζ))` solves `W″ = (ν²ζ + ψ)W`. As `ζ → +∞` (`z → 0`), `|J_ν(νz)| ≤ (νz/2)^ν/Γ(ν + 1)`
and `z ≤ 2e^{−(2/3)ζ^{3/2}}` make `W_J`, `W_J′` super-exponentially small (`besselW_decay`), while
elements of `ℝ[ζ, ζ⁻¹, q]` (hence `A_k`, `B_k` and their derivatives) grow at most polynomially
(`ueFun_poly_bound`).
-/

open Filter Topology Set MeasureTheory MvPolynomial
open scoped ContDiff Real

namespace Azurite.DLMF

/-! ### Bessel's equation for `J_ν(νx)` -/

/-- `u(x) = J_ν(νx)`. -/
noncomputable def besselJs (ν : ℝ) (x : ℝ) : ℝ := besselJR ν (ν * x)

/-- `u′(x) = J_ν(νx)·ν/x − νJ_{ν+1}(νx)`. -/
noncomputable def besselJsd (ν : ℝ) (x : ℝ) : ℝ :=
  besselJR ν (ν * x) * (ν / x) - ν * besselJR (ν + 1) (ν * x)

theorem besselJs_hasDerivAt {ν : ℝ} (hν : 0 < ν) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselJs ν) (besselJsd ν x) x := by
  have hz : 0 < ν * x := mul_pos hν hx
  have h := (hasDerivAt_besselJR ν hz).comp x ((hasDerivAt_id x).const_mul ν)
  refine h.congr_deriv ?_
  simp only [besselJsd, mul_one]
  field_simp

theorem besselJsd_hasDerivAt {ν : ℝ} (hν : 0 < ν) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselJsd ν)
      (-(x * besselJsd ν x + ν ^ 2 * (x ^ 2 - 1) * besselJs ν x) / x ^ 2) x := by
  have hz : 0 < ν * x := mul_pos hν hx
  have hl : HasDerivAt (fun x : ℝ => ν * x) ν x := by
    simpa using (hasDerivAt_id x).const_mul ν
  have h1 := (hasDerivAt_besselJR ν hz).comp x hl
  have h2 := (hasDerivAt_besselJR_succ ν hz).comp x hl
  have h3 : HasDerivAt (fun x : ℝ => ν / x) (-ν / x ^ 2) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hx.ne').const_mul ν
  refine ((h1.mul h3).sub (h2.const_mul ν)).congr_deriv ?_
  simp only [besselJsd, besselJs, Function.comp_apply]
  field_simp
  ring

/-- `W_J = q^{−1/2}J_ν(νz(ζ))`. -/
noncomputable def besselWJ (ν : ℝ) : ℝ → ℝ := liouvilleW (besselJs ν)

/-- `W_J′`. -/
noncomputable def besselWJd (ν : ℝ) : ℝ → ℝ := liouvilleWd (besselJs ν) (besselJsd ν)

theorem besselWJ_ode {ν : ℝ} (hν : 0 < ν) (ζ : ℝ) :
    HasDerivAt (besselWJ ν) (besselWJd ν ζ) ζ ∧
      HasDerivAt (besselWJd ν) ((ν ^ 2 * ζ + unifPsiL ζ) * besselWJ ν ζ) ζ :=
  liouville_bessel (fun _ hx => besselJs_hasDerivAt hν hx) (fun _ hx => besselJsd_hasDerivAt hν hx) ζ

/-- `J_ν(νz) = q(ζ)^{1/2} W_J(ζ)` at `ζ = ζ(z)`. -/
theorem besselJs_eq {ν : ℝ} {z : ℝ} (hz : 0 < z) :
    besselJs ν z = unifQ (unifZeta z) ^ (1 / 2 : ℝ) * besselWJ ν (unifZeta z) := by
  rw [besselWJ, liouvilleW, unifZOf_unifZeta hz, ← mul_assoc, ← Real.rpow_add (unifQ_pos _)]
  norm_num

/-! ### Decay of `W_J` as `ζ → +∞` -/

theorem le_unifQ_sq (ζ : ℝ) : ζ ≤ unifQ ζ ^ 2 := by
  have h := unifQ_sq_mul ζ
  have hq := sq_nonneg (unifQ ζ)
  have hz := sq_nonneg (unifZOf ζ)
  nlinarith

theorem unifQ_sq_le {ζ : ℝ} (hζ : 4 ≤ ζ) : unifQ ζ ^ 2 ≤ 4 * ζ := by
  obtain ⟨-, hp2, -⟩ := ptPos_two_bounds hζ
  have hpos := one_sub_sq_unifZOf_pos (show 0 < ζ by linarith)
  have hs := Real.sqrt_pos.2 hpos
  have h1 : 1 / 4 ≤ 1 - unifZOf ζ ^ 2 := by
    have : (√(1 - unifZOf ζ ^ 2))⁻¹ ≤ 2 := hp2
    rw [inv_le_comm₀ hs (by norm_num)] at this
    have := mul_self_le_mul_self (by norm_num) this
    rw [Real.mul_self_sqrt hpos.le] at this; linarith
  have h := unifQ_sq_mul ζ
  nlinarith [sq_nonneg (unifQ ζ)]

/-- **`W_J`, `W_J′` are super-exponentially small as `ζ → +∞`.** -/
theorem besselW_decay {ν : ℝ} (hν : 1 ≤ ν) : ∃ K : ℝ, ∀ ζ ≥ 4,
    |besselWJ ν ζ| ≤ K * ζ * Real.exp (-(2 / 3 * ν * ζ ^ (3 / 2 : ℝ))) ∧
      |besselWJd ν ζ| ≤ K * ζ * Real.exp (-(2 / 3 * ν * ζ ^ (3 / 2 : ℝ))) := by
  have hν0 : 0 < ν := by linarith
  set A := (ν / 2) ^ ν / Real.Gamma (ν + 1)
  set B := (ν / 2) ^ (ν + 1) / Real.Gamma (ν + 1 + 1)
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  set K := (22 * A + 2 * ν * (A + B)) * 2 ^ ν
  refine ⟨K, fun ζ hζ => ?_⟩
  have hζ0 : 0 < ζ := by linarith
  set z := unifZOf ζ
  set q := unifQ ζ
  have hz0 : 0 < z := unifZOf_pos ζ
  have hz1 : z < 1 := unifZOf_lt_one hζ0
  have hzE := unifZOf_le_exp hζ0
  have hq2 := unifQ_sq_le hζ
  have hqζ := le_unifQ_sq ζ
  have hq0 : 0 < q := unifQ_pos ζ
  have hq1 : 1 ≤ q := by nlinarith
  have hqle : q ≤ 2 * ζ := by nlinarith [Real.sqrt_nonneg ζ]
  -- `z^ν ≤ 2^ν e^{−(2/3)νζ^{3/2}}`
  have hzν : z ^ ν ≤ 2 ^ ν * Real.exp (-(2 / 3 * ν * ζ ^ (3 / 2 : ℝ))) := by
    calc z ^ ν ≤ (2 * Real.exp (-(2 / 3 * ζ ^ (3 / 2 : ℝ)))) ^ ν :=
          Real.rpow_le_rpow hz0.le hzE hν0.le
      _ = _ := by
          rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
          congr 2; ring
  -- the Bessel factors
  have hJ : |besselJs ν z| ≤ A * z ^ ν := by
    have := abs_besselJR_le hν0.le (mul_pos hν0 hz0)
    rw [besselJs]; refine this.trans (le_of_eq ?_)
    rw [show ν * z / 2 = ν / 2 * z by ring, Real.mul_rpow (by positivity) hz0.le]; ring
  have hJ1 : |besselJR (ν + 1) (ν * z)| ≤ B * z ^ ν := by
    have := abs_besselJR_le (show 0 ≤ ν + 1 by linarith) (mul_pos hν0 hz0)
    refine this.trans ?_
    rw [show ν * z / 2 = ν / 2 * z by ring, Real.mul_rpow (by positivity) hz0.le,
      Real.rpow_add hz0, Real.rpow_one]
    have : z ^ ν * z ≤ z ^ ν := mul_le_of_le_one_right (by positivity) hz1.le
    calc (ν / 2) ^ (ν + 1) * (z ^ ν * z) / Real.Gamma (ν + 1 + 1)
        ≤ (ν / 2) ^ (ν + 1) * z ^ ν / Real.Gamma (ν + 1 + 1) := by gcongr
      _ = B * z ^ ν := by ring
  have hzp : 0 ≤ z ^ ν := by positivity
  -- `q′`
  have hqd : |deriv unifQ ζ| ≤ 22 * ζ := by
    rw [deriv_unifQ_eq hζ0.ne']
    have h1 : q / (2 * ζ) ≤ ζ := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have h2 : q ^ 4 / ζ ≤ 16 * ζ := by rw [div_le_iff₀ hζ0]; nlinarith
    have h3 : 0 ≤ q / (2 * ζ) := by positivity
    have h4 : 0 ≤ q ^ 4 / ζ := by positivity
    rw [abs_le]; constructor <;> nlinarith
  have hr1 : q ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq1 (by norm_num)
  have hr3 : q ^ (-(1 / 2 : ℝ) - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq1 (by norm_num)
  have hr1' : 0 ≤ q ^ (-(1 / 2 : ℝ)) := by positivity
  have hr3' : 0 ≤ q ^ (-(1 / 2 : ℝ) - 1) := by positivity
  have hE := Real.exp_pos (-(2 / 3 * ν * ζ ^ (3 / 2 : ℝ)))
  have hK : 0 ≤ (22 * A + 2 * ν * (A + B)) := by positivity
  -- `zu′(z) = ν J_ν(νz) − νz J_{ν+1}(νz)`
  have hzu : besselJsd ν z * z = ν * besselJs ν z - ν * z * besselJR (ν + 1) (ν * z) := by
    simp only [besselJsd, besselJs]; field_simp
  constructor
  · simp only [besselWJ, liouvilleW]
    rw [abs_mul, abs_of_nonneg hr1']
    calc q ^ (-(1 / 2 : ℝ)) * |besselJs ν z| ≤ 1 * (A * z ^ ν) := by gcongr
      _ ≤ (22 * A + 2 * ν * (A + B)) * ζ * z ^ ν := by
          have : A ≤ (22 * A + 2 * ν * (A + B)) * ζ := by
            have h2 : 0 ≤ 2 * ν * (A + B) * ζ := by positivity
            nlinarith
          rw [one_mul]; exact mul_le_mul_of_nonneg_right this hzp
      _ ≤ (22 * A + 2 * ν * (A + B)) * ζ * (2 ^ ν * Real.exp (-(2 / 3 * ν * ζ ^ (3 / 2 : ℝ)))) := by
          gcongr
      _ = K * ζ * Real.exp (-(2 / 3 * ν * ζ ^ (3 / 2 : ℝ))) := by ring
  · simp only [besselWJd, liouvilleWd]
    have e : besselJsd ν z * -(z * q) = -(q * (ν * besselJs ν z - ν * z * besselJR (ν + 1) (ν * z))) := by
      rw [← hzu]; ring
    rw [e]
    have hm : |ν * besselJs ν z - ν * z * besselJR (ν + 1) (ν * z)| ≤ ν * (A + B) * z ^ ν := by
      calc |ν * besselJs ν z - ν * z * besselJR (ν + 1) (ν * z)|
          ≤ ν * |besselJs ν z| + ν * z * |besselJR (ν + 1) (ν * z)| := by
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos hν0, abs_of_pos hz0]
        _ ≤ ν * (A * z ^ ν) + ν * 1 * (B * z ^ ν) := by gcongr
        _ = ν * (A + B) * z ^ ν := by ring
    calc |deriv unifQ ζ * -(1 / 2) * q ^ (-(1 / 2 : ℝ) - 1) * besselJs ν z +
          q ^ (-(1 / 2 : ℝ)) * -(q * (ν * besselJs ν z - ν * z * besselJR (ν + 1) (ν * z)))|
        ≤ |deriv unifQ ζ| * (1 / 2) * q ^ (-(1 / 2 : ℝ) - 1) * |besselJs ν z| +
          q ^ (-(1 / 2 : ℝ)) * (q * |ν * besselJs ν z - ν * z * besselJR (ν + 1) (ν * z)|) := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          simp only [abs_mul, abs_neg, abs_of_nonneg hr3', abs_of_nonneg hr1', abs_of_pos hq0,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ (22 * ζ) * (1 / 2) * 1 * (A * z ^ ν) + 1 * (2 * ζ * (ν * (A + B) * z ^ ν)) := by
          gcongr
      _ = (11 * A + 2 * ν * (A + B)) * ζ * z ^ ν := by ring
      _ ≤ (22 * A + 2 * ν * (A + B)) * ζ * (2 ^ ν * Real.exp (-(2 / 3 * ν * ζ ^ (3 / 2 : ℝ)))) := by
          have h11 : (11 * A + 2 * ν * (A + B)) * ζ ≤ (22 * A + 2 * ν * (A + B)) * ζ := by
            nlinarith
          exact mul_le_mul h11 hzν hzp (by positivity)
      _ = K * ζ * Real.exp (-(2 / 3 * ν * ζ ^ (3 / 2 : ℝ))) := by ring

/-! ### Polynomial growth as `ζ → +∞` -/

/-- `|f(ζ)| ≤ Cζᴺ` for `ζ ≥ 4`. -/
def PolyGrowth (f : ℝ → ℝ) : Prop := ∃ C : ℝ, ∃ N : ℕ, ∀ ζ ≥ 4, |f ζ| ≤ C * ζ ^ N

namespace PolyGrowth

theorem of_le {f g : ℝ → ℝ} (hg : PolyGrowth g) (h : ∀ ζ ≥ 4, |f ζ| ≤ |g ζ|) : PolyGrowth f := by
  obtain ⟨C, N, hC⟩ := hg
  exact ⟨C, N, fun ζ hζ => (h ζ hζ).trans (hC ζ hζ)⟩

theorem const (c : ℝ) : PolyGrowth fun _ => c := ⟨|c|, 0, fun ζ _ => by simp⟩

theorem add {f g : ℝ → ℝ} (hf : PolyGrowth f) (hg : PolyGrowth g) : PolyGrowth (f + g) := by
  obtain ⟨C₁, N₁, h₁⟩ := hf
  obtain ⟨C₂, N₂, h₂⟩ := hg
  refine ⟨|C₁| + |C₂|, N₁ + N₂, fun ζ hζ => ?_⟩
  have hζ1 : 1 ≤ ζ := by linarith
  have e1 : ζ ^ N₁ ≤ ζ ^ (N₁ + N₂) := pow_le_pow_right₀ hζ1 (by omega)
  have e2 : ζ ^ N₂ ≤ ζ ^ (N₁ + N₂) := pow_le_pow_right₀ hζ1 (by omega)
  have p1 : 0 ≤ ζ ^ N₁ := by positivity
  have p2 : 0 ≤ ζ ^ N₂ := by positivity
  calc |(f + g) ζ| ≤ |f ζ| + |g ζ| := abs_add_le _ _
    _ ≤ C₁ * ζ ^ N₁ + C₂ * ζ ^ N₂ := add_le_add (h₁ ζ hζ) (h₂ ζ hζ)
    _ ≤ |C₁| * ζ ^ (N₁ + N₂) + |C₂| * ζ ^ (N₁ + N₂) := add_le_add
        ((mul_le_mul_of_nonneg_right (le_abs_self _) p1).trans
          (mul_le_mul_of_nonneg_left e1 (abs_nonneg _)))
        ((mul_le_mul_of_nonneg_right (le_abs_self _) p2).trans
          (mul_le_mul_of_nonneg_left e2 (abs_nonneg _)))
    _ = _ := by ring

theorem mul {f g : ℝ → ℝ} (hf : PolyGrowth f) (hg : PolyGrowth g) : PolyGrowth (f * g) := by
  obtain ⟨C₁, N₁, h₁⟩ := hf
  obtain ⟨C₂, N₂, h₂⟩ := hg
  refine ⟨C₁ * C₂, N₁ + N₂, fun ζ hζ => ?_⟩
  rw [Pi.mul_apply, abs_mul, pow_add]
  have a := h₁ ζ hζ
  have b := h₂ ζ hζ
  calc |f ζ| * |g ζ| ≤ (C₁ * ζ ^ N₁) * (C₂ * ζ ^ N₂) :=
        mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)
    _ = _ := by ring

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i ∈ s, PolyGrowth (F i)) :
    PolyGrowth fun ζ => ∑ i ∈ s, F i ζ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const 0).of_le fun ζ _ => by simp
  | insert a s ha ih =>
    have := (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact this.of_le fun ζ _ => by simp [Finset.sum_insert ha]

theorem id' : PolyGrowth id := ⟨1, 1, fun ζ hζ => by simp [abs_of_pos (by linarith : (0 : ℝ) < ζ)]⟩

end PolyGrowth

/-- Elements of `ℝ[ζ, ζ⁻¹, q]` grow at most polynomially as `ζ → +∞`. -/
theorem ueFun_polyGrowth (F : UfQ) : PolyGrowth (ueFun F) := by
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (ueι F)
  refine ⟨∑ d ∈ g.support, |g.coeff d| * 2 ^ d 2, g.totalDegree, fun ζ hζ => ?_⟩
  have hζ0 : 0 < ζ := by linarith
  obtain ⟨hp1, hp2, -⟩ := ptPos_two_bounds hζ
  rw [ueFun_eq hζ0.ne', ← ufEvPos_ueι hζ0, ← hg, ufEvPos_mk, MvPolynomial.eval_eq',
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  have hs1 : 1 ≤ √ζ := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hsζ : √ζ ≤ ζ := by
    calc √ζ ≤ √(ζ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = ζ := Real.sqrt_sq (by linarith)
  have hs0 : 0 < √ζ := by linarith
  have hpt0 : ptPos ζ 0 = √ζ := rfl
  have hpt1 : ptPos ζ 1 = (√ζ)⁻¹ := rfl
  rw [Fin.prod_univ_three, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, hpt0, hpt1,
    abs_of_pos hs0, abs_of_pos (inv_pos.2 hs0), abs_of_nonneg (by linarith : (0 : ℝ) ≤ ptPos ζ 2)]
  have hd0 : d 0 ≤ g.totalDegree := by
    have := MvPolynomial.le_totalDegree hd
    refine le_trans ?_ this
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]; omega
  have e1 : √ζ ^ d 0 ≤ ζ ^ g.totalDegree :=
    (pow_le_pow_left₀ hs0.le hsζ _).trans (pow_le_pow_right₀ (by linarith) hd0)
  have e2 : (√ζ)⁻¹ ^ d 1 ≤ 1 := pow_le_one₀ (inv_nonneg.2 hs0.le) (inv_le_one_of_one_le₀ hs1)
  have e3 : ptPos ζ 2 ^ d 2 ≤ 2 ^ d 2 := pow_le_pow_left₀ (by linarith) hp2 _
  calc |g.coeff d| * (√ζ ^ d 0 * (√ζ)⁻¹ ^ d 1 * ptPos ζ 2 ^ d 2)
      ≤ |g.coeff d| * (ζ ^ g.totalDegree * 1 * 2 ^ d 2) := by
        gcongr
    _ = |g.coeff d| * 2 ^ d 2 * ζ ^ g.totalDegree := by ring

theorem unifAc_polyGrowth (k : ℕ) : PolyGrowth (unifAc k) :=
  (ueFun_polyGrowth (ueA k)).of_le fun ζ hζ => by rw [unifAc_eq (by linarith)]; rfl

theorem unifBc_polyGrowth (k : ℕ) : PolyGrowth (unifBc k) :=
  (ueFun_polyGrowth (ueB k)).of_le fun ζ hζ => by rw [unifBc_eq (by linarith)]; rfl

theorem deriv_unifAc_polyGrowth (k : ℕ) : PolyGrowth (deriv (unifAc k)) :=
  (ueFun_polyGrowth (ueD (ueA k))).of_le fun ζ hζ => by
    rw [deriv_eq_ueFun (fun t ht => (unifAc_eq ht).symm) (by linarith)]

theorem deriv_unifBc_polyGrowth (k : ℕ) : PolyGrowth (deriv (unifBc k)) :=
  (ueFun_polyGrowth (ueD (ueB k))).of_le fun ζ hζ => by
    rw [deriv_eq_ueFun (fun t ht => (unifBc_eq ht).symm) (by linarith)]

/-! ### Airy factors at `x = kζ ≥ 4` -/

theorem abs_airyAi_le_one {x : ℝ} (hx : 1 ≤ x) : |Airy.Ai x| ≤ 1 := by
  obtain ⟨h0, h1⟩ := dlmf_9_7_15_Ai (show 0 < x by linarith)
  rw [abs_of_nonneg h0]
  refine h1.trans ?_
  unfold airyAiPref
  have hx4 : 1 ≤ x ^ (1 / 4 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hs : 1 ≤ Real.sqrt π := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have he : Real.exp (-airyXi x) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := airyXi_pos (show 0 < x by linarith); linarith)
  rw [div_le_one (by positivity)]
  nlinarith [Real.exp_pos (-airyXi x)]

theorem abs_airyAiD_le {x : ℝ} (hx : 1 ≤ x) : |Airy.AiD x| ≤ 2 * x := by
  have h := dlmf_9_7_15_AiD (show 0 < x by linarith)
  refine h.trans ?_
  unfold airyAiDPref
  have hξ : 2 / 3 ≤ airyXi x := by
    unfold airyXi
    have : (1 : ℝ) ≤ x ^ (3 / 2 : ℝ) := Real.one_le_rpow hx (by norm_num)
    linarith
  have hf : 1 + 7 / (72 * airyXi x) ≤ 2 := by
    have : 7 / (72 * airyXi x) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hx4 : x ^ (1 / 4 : ℝ) ≤ x := by
    calc x ^ (1 / 4 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = x := Real.rpow_one x
  have hs : 1 ≤ Real.sqrt π := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have he : Real.exp (-airyXi x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hp : 0 ≤ x ^ (1 / 4 : ℝ) * Real.exp (-airyXi x) / (2 * Real.sqrt π) := by positivity
  calc x ^ (1 / 4 : ℝ) * Real.exp (-airyXi x) / (2 * Real.sqrt π) * (1 + 7 / (72 * airyXi x))
      ≤ x ^ (1 / 4 : ℝ) * Real.exp (-airyXi x) / (2 * Real.sqrt π) * 2 :=
        mul_le_mul_of_nonneg_left hf hp
    _ ≤ x * 1 / (2 * 1) * 2 := by gcongr
    _ ≤ 2 * x := by nlinarith

theorem airyBi_mono {x : ℝ} (hx : 0 ≤ x) : Airy.Bi 0 ≤ Airy.Bi x := by
  have : MonotoneOn Airy.Bi (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    continuous_airyBi.continuousOn
    (fun y _ => (Airy.hasDerivAt_Bi y).differentiableAt.differentiableWithinAt)
    (fun y hy => by
      rw [interior_Ici] at hy
      rw [(Airy.hasDerivAt_Bi y).deriv]; exact (airyBiD_pos_of_nonneg (le_of_lt hy)).le)
  exact this (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx

theorem envAiD_le {x : ℝ} (hx : 1 ≤ x) : envAiD x ≤ 4 * x + 1 / (π * Airy.Bi 0) := by
  have hc : airyC < x := by linarith [airyC_lt]
  have hB := airyBi_pos_of_nonneg (show (0 : ℝ) ≤ x by linarith)
  have hB0 := airyBi_pos_of_nonneg (le_refl (0 : ℝ))
  have hBD := airyBiD_pos_of_nonneg (show (0 : ℝ) ≤ x by linarith)
  have hA := airyAi_pos_of_ge_c hc.le
  have hw := Airy.wronskian_Ai_Bi x
  unfold envAiD
  rw [eAi_of_gt hc, eBi_of_gt hc, abs_of_pos hBD,
    show Real.sqrt 2 * Airy.Ai x / (Real.sqrt 2 * Airy.Bi x) = Airy.Ai x / Airy.Bi x by
      field_simp]
  -- `Bi′Ai/Bi = Ai′ + 1/(πBi)`
  have e : Airy.BiD x * (Airy.Ai x / Airy.Bi x) = Airy.AiD x + 1 / (π * Airy.Bi x) := by
    have hπ : π ≠ 0 := Real.pi_ne_zero
    rw [show 1 / (π * Airy.Bi x) = 1 / π / Airy.Bi x by rw [div_div], ← hw]
    field_simp
    ring
  rw [e]
  have h1 := abs_airyAiD_le hx
  have h2 : 1 / (π * Airy.Bi x) ≤ 1 / (π * Airy.Bi 0) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
      (airyBi_mono (by linarith)) Real.pi_pos.le)
  have h3 := neg_abs_le (Airy.AiD x)
  have h4 := le_abs_self (Airy.AiD x)
  linarith

/-! ### The Airy-type solution for Bessel's data -/

/-- **DLMF 2.8.22 for Bessel's equation in `ζ`** (Ai-type solution `W₁`). -/
theorem bessel_W1 {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u → ∃ W W' : ℝ → ℝ, ∀ x, HasDerivAt W (W' x) x ∧
      HasDerivAt W' ((u ^ 2 * x + unifPsiL x) * W x) x ∧
      |W x - (Airy.Ai (u ^ (2 / 3 : ℝ) * x) * sumA unifAc u n x +
          Airy.AiD (u ^ (2 / 3 : ℝ) * x) * sumB unifBc u n x)| ≤
        C / u ^ (2 * n - 1) * eAi (u ^ (2 / 3 : ℝ) * x) ∧
      |W' x - (Airy.Ai (u ^ (2 / 3 : ℝ) * x) *
            (sumA (fun s => deriv (unifAc s)) u n x + u ^ (4 / 3 : ℝ) * x * sumB unifBc u n x) +
          Airy.AiD (u ^ (2 / 3 : ℝ) * x) *
            (u ^ (2 / 3 : ℝ) * sumA unifAc u n x + sumB (fun s => deriv (unifBc s)) u n x))| ≤
        C * u ^ (2 / 3 : ℝ) / u ^ (2 * n - 1) * envAiD (u ^ (2 / 3 : ℝ) * x) := by
  obtain ⟨C, hC⟩ := (caseIIData_unif n).dlmf_2_8_22 hn isOpen_univ ordConnected_univ
    univ_nonempty contDiff_unifPsiL.continuous.continuousOn
    ((contDiff_unifAc (n - 1)).iterate_deriv 2).continuous.continuousOn integrable_unifPsiL
    (integrable_unifG (n - 1))
  refine ⟨C, fun u hu => ?_⟩
  obtain ⟨W, W', h⟩ := hC u hu
  exact ⟨W, W', fun x => h x (mem_univ x)⟩

/-! ### Polynomial growth of `W₁`, `W₁′` for fixed `u` -/

theorem PolyGrowth.mul_const {f : ℝ → ℝ} (hf : PolyGrowth f) (c : ℝ) :
    PolyGrowth fun ζ => f ζ * c := hf.mul (PolyGrowth.const c)

theorem sumA_polyGrowth {A : ℕ → ℝ → ℝ} (hA : ∀ s, PolyGrowth (A s)) (u : ℝ) (n : ℕ) :
    PolyGrowth (sumA A u n) := by
  have := PolyGrowth.sum (Finset.range n) (F := fun s ζ => A s ζ * (u ^ (2 * s))⁻¹)
    fun s _ => (hA s).mul_const _
  exact this.of_le fun ζ _ => by simp [sumA, div_eq_mul_inv]

theorem sumB_polyGrowth {B : ℕ → ℝ → ℝ} (hB : ∀ s, PolyGrowth (B s)) (u : ℝ) (n : ℕ) :
    PolyGrowth (sumB B u n) := by
  have := PolyGrowth.sum (Finset.range (n - 1))
    (F := fun s ζ => B s ζ * (u ^ (2 * s) * u ^ (4 / 3 : ℝ))⁻¹) fun s _ => (hB s).mul_const _
  exact this.of_le fun ζ _ => by simp [sumB, div_eq_mul_inv]

theorem airyAi_scaled_polyGrowth {u : ℝ} (hu : 1 ≤ u) :
    PolyGrowth fun ζ => Airy.Ai (u ^ (2 / 3 : ℝ) * ζ) :=
  (PolyGrowth.const 1).of_le fun ζ hζ => by
    have : 1 ≤ u ^ (2 / 3 : ℝ) * ζ := by
      have := Real.one_le_rpow hu (show (0 : ℝ) ≤ 2 / 3 by norm_num); nlinarith
    simpa using abs_airyAi_le_one this

theorem airyAiD_scaled_polyGrowth {u : ℝ} (hu : 1 ≤ u) :
    PolyGrowth fun ζ => Airy.AiD (u ^ (2 / 3 : ℝ) * ζ) :=
  ((PolyGrowth.id'.mul_const (2 * u ^ (2 / 3 : ℝ)))).of_le fun ζ hζ => by
    have h1 := Real.one_le_rpow hu (show (0 : ℝ) ≤ 2 / 3 by norm_num)
    have : 1 ≤ u ^ (2 / 3 : ℝ) * ζ := by nlinarith
    refine (abs_airyAiD_le this).trans (le_of_eq ?_)
    simp only [id]
    rw [abs_of_nonneg (by positivity)]; ring

theorem PolyGrowth.abs {f : ℝ → ℝ} (hf : PolyGrowth f) : PolyGrowth fun ζ => |f ζ| :=
  hf.of_le fun ζ _ => by rw [abs_abs]

/-- A function within `g` of a polynomially growing `e`, `g` polynomially growing. -/
theorem PolyGrowth.of_near {f e g : ℝ → ℝ} (he : PolyGrowth e) (hg : PolyGrowth g)
    (h : ∀ ζ ≥ 4, |f ζ - e ζ| ≤ |g ζ|) : PolyGrowth f :=
  (he.abs.add hg.abs).of_le fun ζ hζ => by
    have h1 := h ζ hζ
    show |f ζ| ≤ |(|e ζ| + |g ζ|)|
    rw [abs_of_nonneg (add_nonneg (abs_nonneg (e ζ)) (abs_nonneg (g ζ)))]
    calc |f ζ| = |e ζ + (f ζ - e ζ)| := by ring_nf
      _ ≤ |e ζ| + |f ζ - e ζ| := abs_add_le _ _
      _ ≤ |e ζ| + |g ζ| := by linarith

/-! ### Vanishing Wronskian -/

theorem wronskian_const_real {P w₁ w₁' w₂ w₂' : ℝ → ℝ} (h₁ : ∀ x, HasDerivAt w₁ (w₁' x) x)
    (h₁' : ∀ x, HasDerivAt w₁' (P x * w₁ x) x) (h₂ : ∀ x, HasDerivAt w₂ (w₂' x) x)
    (h₂' : ∀ x, HasDerivAt w₂' (P x * w₂ x) x) (x y : ℝ) :
    w₁ x * w₂' x - w₁' x * w₂ x = w₁ y * w₂' y - w₁' y * w₂ y := by
  have hd : ∀ t, HasDerivAt (fun t => w₁ t * w₂' t - w₁' t * w₂ t) 0 t := fun t =>
    (((h₁ t).mul (h₂' t)).sub ((h₁' t).mul (h₂ t))).congr_deriv (by ring)
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) x y

theorem tendsto_poly_mul_exp_rpow {a : ℝ} (ha : 0 < a) (N : ℕ) :
    Tendsto (fun ζ : ℝ => ζ ^ N * Real.exp (-(a * ζ ^ (3 / 2 : ℝ)))) atTop (𝓝 0) := by
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp
    (tendsto_id.const_mul_atTop ha)
  have h1 := h0.const_mul (a ^ N)⁻¹
  rw [mul_zero] at h1
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_ge_atTop 0] with ζ hζ
    positivity
  · filter_upwards [eventually_ge_atTop 1] with ζ hζ
    simp only [Function.comp_apply, id]
    have hζ0 : 0 ≤ ζ := by linarith
    have h32 : ζ ≤ ζ ^ (3 / 2 : ℝ) := by
      calc ζ = ζ ^ (1 : ℝ) := (Real.rpow_one ζ).symm
        _ ≤ ζ ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hζ (by norm_num)
    have he : Real.exp (-(a * ζ ^ (3 / 2 : ℝ))) ≤ Real.exp (-(a * ζ)) :=
      Real.exp_le_exp.2 (by nlinarith)
    rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_pos ha N).ne', one_mul]
    exact mul_le_mul_of_nonneg_left he (by positivity)

/-- Two solutions of `w″ = Pw`, one decaying like `ζe^{−aζ^{3/2}}` and one growing at most
polynomially (with derivatives), have zero Wronskian. -/
theorem wronskian_eq_zero {P w₁ w₁' w₂ w₂' : ℝ → ℝ} (h₁ : ∀ x, HasDerivAt w₁ (w₁' x) x)
    (h₁' : ∀ x, HasDerivAt w₁' (P x * w₁ x) x) (h₂ : ∀ x, HasDerivAt w₂ (w₂' x) x)
    (h₂' : ∀ x, HasDerivAt w₂' (P x * w₂ x) x) {K a : ℝ} (ha : 0 < a)
    (hd : ∀ ζ ≥ 4, |w₁ ζ| ≤ K * ζ * Real.exp (-(a * ζ ^ (3 / 2 : ℝ))) ∧
      |w₁' ζ| ≤ K * ζ * Real.exp (-(a * ζ ^ (3 / 2 : ℝ))))
    (hg : PolyGrowth w₂) (hg' : PolyGrowth w₂') (x : ℝ) :
    w₁ x * w₂' x - w₁' x * w₂ x = 0 := by
  obtain ⟨C, N, hC⟩ := hg
  obtain ⟨C', N', hC'⟩ := hg'
  set c := w₁ x * w₂' x - w₁' x * w₂ x
  have hT : Tendsto (fun ζ : ℝ => K * C' * (ζ ^ (N' + 1) * Real.exp (-(a * ζ ^ (3 / 2 : ℝ)))) +
      K * C * (ζ ^ (N + 1) * Real.exp (-(a * ζ ^ (3 / 2 : ℝ))))) atTop (𝓝 0) := by
    have := ((tendsto_poly_mul_exp_rpow ha (N' + 1)).const_mul (K * C')).add
      ((tendsto_poly_mul_exp_rpow ha (N + 1)).const_mul (K * C))
    simpa using this
  have hle : ∀ᶠ ζ in atTop, |c| ≤ K * C' * (ζ ^ (N' + 1) * Real.exp (-(a * ζ ^ (3 / 2 : ℝ)))) +
      K * C * (ζ ^ (N + 1) * Real.exp (-(a * ζ ^ (3 / 2 : ℝ)))) := by
    filter_upwards [eventually_ge_atTop 4] with ζ hζ
    rw [show c = w₁ ζ * w₂' ζ - w₁' ζ * w₂ ζ from wronskian_const_real h₁ h₁' h₂ h₂' x ζ]
    obtain ⟨d1, d2⟩ := hd ζ hζ
    have g1 := hC ζ hζ
    have g2 := hC' ζ hζ
    have e1 : |w₁ ζ * w₂' ζ| ≤ K * ζ * Real.exp (-(a * ζ ^ (3 / 2 : ℝ))) * (C' * ζ ^ N') := by
      rw [abs_mul]; exact mul_le_mul d1 g2 (abs_nonneg _) ((abs_nonneg _).trans d1)
    have e2 : |w₁' ζ * w₂ ζ| ≤ K * ζ * Real.exp (-(a * ζ ^ (3 / 2 : ℝ))) * (C * ζ ^ N) := by
      rw [abs_mul]; exact mul_le_mul d2 g1 (abs_nonneg _) ((abs_nonneg _).trans d2)
    calc |w₁ ζ * w₂' ζ - w₁' ζ * w₂ ζ| ≤ |w₁ ζ * w₂' ζ| + |w₁' ζ * w₂ ζ| := abs_sub _ _
      _ ≤ _ := add_le_add e1 e2
      _ = _ := by ring
  have : |c| ≤ 0 := ge_of_tendsto hT hle
  exact abs_nonpos_iff.1 this

/-! ### `W_J` and `W₁` have zero Wronskian -/

theorem eAi_scaled_le {u ζ : ℝ} (hu : 1 ≤ u) (hζ : 4 ≤ ζ) : eAi (u ^ (2 / 3 : ℝ) * ζ) ≤ Real.sqrt 2 := by
  have h1 := Real.one_le_rpow hu (show (0 : ℝ) ≤ 2 / 3 by norm_num)
  have hy : 1 ≤ u ^ (2 / 3 : ℝ) * ζ := by nlinarith
  rw [eAi_of_gt (by linarith [airyC_lt])]
  have := abs_airyAi_le_one hy
  have hs := Real.sqrt_nonneg 2
  nlinarith [le_abs_self (Airy.Ai (u ^ (2 / 3 : ℝ) * ζ))]

theorem envAiD_scaled_polyGrowth {u : ℝ} (hu : 1 ≤ u) :
    PolyGrowth fun ζ => envAiD (u ^ (2 / 3 : ℝ) * ζ) :=
  ((PolyGrowth.id'.mul_const (4 * u ^ (2 / 3 : ℝ))).add
    (PolyGrowth.const (1 / (π * Airy.Bi 0)))).of_le fun ζ hζ => by
    have h1 := Real.one_le_rpow hu (show (0 : ℝ) ≤ 2 / 3 by norm_num)
    have hy : 1 ≤ u ^ (2 / 3 : ℝ) * ζ := by nlinarith
    have hB0 := airyBi_pos_of_nonneg (le_refl (0 : ℝ))
    have h0 : 0 ≤ envAiD (u ^ (2 / 3 : ℝ) * ζ) := by
      unfold envAiD
      have := eAi_pos (u ^ (2 / 3 : ℝ) * ζ)
      have := eBi_pos (u ^ (2 / 3 : ℝ) * ζ)
      positivity
    have hc : 0 ≤ 1 / (π * Airy.Bi 0) := by positivity
    have hu0 : 0 ≤ u ^ (2 / 3 : ℝ) := by positivity
    show |envAiD (u ^ (2 / 3 : ℝ) * ζ)| ≤ |ζ * (4 * u ^ (2 / 3 : ℝ)) + 1 / (π * Airy.Bi 0)|
    rw [abs_of_nonneg h0, abs_of_nonneg (by nlinarith)]
    refine (envAiD_le hy).trans (le_of_eq ?_)
    ring

theorem W1_polyGrowth {n : ℕ} {C u : ℝ} (hu : 1 ≤ u) {W W' : ℝ → ℝ}
    (h1 : ∀ x, |W x - (Airy.Ai (u ^ (2 / 3 : ℝ) * x) * sumA unifAc u n x +
          Airy.AiD (u ^ (2 / 3 : ℝ) * x) * sumB unifBc u n x)| ≤
        C / u ^ (2 * n - 1) * eAi (u ^ (2 / 3 : ℝ) * x))
    (h2 : ∀ x, |W' x - (Airy.Ai (u ^ (2 / 3 : ℝ) * x) *
            (sumA (fun s => deriv (unifAc s)) u n x + u ^ (4 / 3 : ℝ) * x * sumB unifBc u n x) +
          Airy.AiD (u ^ (2 / 3 : ℝ) * x) *
            (u ^ (2 / 3 : ℝ) * sumA unifAc u n x + sumB (fun s => deriv (unifBc s)) u n x))| ≤
        C * u ^ (2 / 3 : ℝ) / u ^ (2 * n - 1) * envAiD (u ^ (2 / 3 : ℝ) * x)) :
    PolyGrowth W ∧ PolyGrowth W' := by
  have gA := airyAi_scaled_polyGrowth hu
  have gD := airyAiD_scaled_polyGrowth hu
  have sA := sumA_polyGrowth unifAc_polyGrowth u n
  have sB := sumB_polyGrowth unifBc_polyGrowth u n
  have sA' := sumA_polyGrowth deriv_unifAc_polyGrowth u n
  have sB' := sumB_polyGrowth deriv_unifBc_polyGrowth u n
  constructor
  · refine PolyGrowth.of_near ((gA.mul sA).add (gD.mul sB))
      (PolyGrowth.const (|C / u ^ (2 * n - 1)| * Real.sqrt 2)) fun ζ hζ => (h1 ζ).trans ?_
    rw [abs_of_nonneg (by positivity)]
    calc C / u ^ (2 * n - 1) * eAi (u ^ (2 / 3 : ℝ) * ζ)
        ≤ |C / u ^ (2 * n - 1)| * eAi (u ^ (2 / 3 : ℝ) * ζ) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (eAi_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (eAi_scaled_le hu hζ) (abs_nonneg _)
  · have gx : PolyGrowth fun x => u ^ (4 / 3 : ℝ) * x * sumB unifBc u n x :=
      ((PolyGrowth.const (u ^ (4 / 3 : ℝ))).mul PolyGrowth.id').mul sB |>.of_le fun _ _ => le_rfl
    have gy : PolyGrowth fun x => u ^ (2 / 3 : ℝ) * sumA unifAc u n x :=
      (PolyGrowth.const (u ^ (2 / 3 : ℝ))).mul sA |>.of_le fun _ _ => le_rfl
    refine PolyGrowth.of_near ((gA.mul (sA'.add gx)).add (gD.mul (gy.add sB')))
      ((PolyGrowth.const (C * u ^ (2 / 3 : ℝ) / u ^ (2 * n - 1))).mul
        (envAiD_scaled_polyGrowth hu)) fun ζ hζ => (h2 ζ).trans (le_abs_self _)

/-- **`W_J` is a multiple of `W₁`, at the level of the Wronskian.** -/
theorem bessel_J_W1 {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, ∀ ν : ℝ, 1 ≤ ν → ∃ W W' : ℝ → ℝ, (∀ x, HasDerivAt W (W' x) x ∧
      HasDerivAt W' ((ν ^ 2 * x + unifPsiL x) * W x) x ∧
      |W x - (Airy.Ai (ν ^ (2 / 3 : ℝ) * x) * sumA unifAc ν n x +
          Airy.AiD (ν ^ (2 / 3 : ℝ) * x) * sumB unifBc ν n x)| ≤
        C / ν ^ (2 * n - 1) * eAi (ν ^ (2 / 3 : ℝ) * x) ∧
      |W' x - (Airy.Ai (ν ^ (2 / 3 : ℝ) * x) *
            (sumA (fun s => deriv (unifAc s)) ν n x + ν ^ (4 / 3 : ℝ) * x * sumB unifBc ν n x) +
          Airy.AiD (ν ^ (2 / 3 : ℝ) * x) *
            (ν ^ (2 / 3 : ℝ) * sumA unifAc ν n x + sumB (fun s => deriv (unifBc s)) ν n x))| ≤
        C * ν ^ (2 / 3 : ℝ) / ν ^ (2 * n - 1) * envAiD (ν ^ (2 / 3 : ℝ) * x)) ∧
      ∀ x, besselWJ ν x * W' x - besselWJd ν x * W x = 0 := by
  obtain ⟨C, hC⟩ := bessel_W1 hn
  refine ⟨C, fun ν hν => ?_⟩
  obtain ⟨W, W', h⟩ := hC ν hν
  refine ⟨W, W', h, ?_⟩
  obtain ⟨g, g'⟩ := W1_polyGrowth hν (fun x => (h x).2.2.1) (fun x => (h x).2.2.2)
  obtain ⟨K, hK⟩ := besselW_decay hν
  exact wronskian_eq_zero (fun x => (besselWJ_ode (by linarith) x).1)
    (fun x => (besselWJ_ode (by linarith) x).2) (fun x => (h x).1) (fun x => (h x).2.1)
    (show 0 < 2 / 3 * ν by linarith) hK g g'

end Azurite.DLMF
