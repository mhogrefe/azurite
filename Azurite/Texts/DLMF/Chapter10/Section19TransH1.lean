/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19TransFar
public import Azurite.Texts.DLMF.Chapter10.Section19TransLocal
public import Azurite.Texts.DLMF.Chapter9.Section8NemesQD

@[expose] public section

/-!
# The expansion of `H⁽¹⁾_ν(ν + aν^{1/3})` (assembly)

With `w = ν^{1/3}` (principal), `w = |ν|^{1/3} e^{i ph ν/3}` (`cbrt_polar`), and `t = s/w` the
integrand becomes `e^{s³/6 + as} e^{G(w⁻²)}` (`transInt_div_cbrt`). The two local integrals of
`transH1_far` become `w⁻¹(J(π/3) − J(π + ph ν/3))`, `J(θ) = ∫_0^{ρ|w|} e^{iθ} F(re^{iθ}) dr`
(`transLoc_eq`). On each ray the local expansion `transF_expansion_bound` with `ε = w⁻²`,
`λ = sin δ/36`, `ρ = λ/2` gives `∑_{k<N} ε^k ∫_0^{ρ|w|} (ray of e_k) + O(|ε|^N)` (`transJ_sub_sum`);
completing the rays costs `O(e^{−κ(ρ|w|)³/12})` (`trRayFB_tail`, `transJ_expand`); the left ray
rotates to `ph s = π` (`trRayIB_rotate_pi`). Assembly: `transH1_raw`; reduction to `Ai`, `Bi`
(`trRayIB_sum_eq`, `trRayI_H1`, `trRayI_H1_one`): `transH1_airy`; with 9.2.11:
`dlmf_10_19_9_H1_sector`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### The principal cube root -/

theorem cbrt_polar {ν : ℂ} (hν : ν ≠ 0) :
    ν ^ (1 / 3 : ℂ) = ((‖ν‖ ^ (1 / 3 : ℝ) : ℝ) : ℂ) * cexp ((arg ν / 3 : ℝ) * I) := by
  rw [cpow_def_of_ne_zero hν]
  have hl : Complex.log ν = ((Real.log ‖ν‖ : ℝ) : ℂ) + (arg ν : ℝ) * I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
  rw [hl, show (((Real.log ‖ν‖ : ℝ) : ℂ) + (arg ν : ℝ) * I) * (1 / 3) =
    ((Real.log ‖ν‖ / 3 : ℝ) : ℂ) + ((arg ν / 3 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_add, ← ofReal_exp]
  congr 2
  rw [Real.rpow_def_of_pos (norm_pos_iff.2 hν)]
  ring_nf

theorem cbrt_cube (ν : ℂ) : (ν ^ (1 / 3 : ℂ)) ^ 3 = ν := by
  rw [show (1 / 3 : ℂ) = ((3 : ℕ) : ℂ)⁻¹ by norm_num]
  exact cpow_nat_inv_pow ν (by norm_num)

theorem cbrt_ne_zero {ν : ℂ} (hν : ν ≠ 0) : ν ^ (1 / 3 : ℂ) ≠ 0 := by
  intro h
  have := cbrt_cube ν
  rw [h] at this
  simp at this
  exact hν this.symm

theorem norm_cbrt_pos {ν : ℂ} (hν : ν ≠ 0) : 0 < ‖ν ^ (1 / 3 : ℂ)‖ :=
  norm_pos_iff.2 (cbrt_ne_zero hν)

/-! ### The integrand at `t = s/w` -/

/-- `e^{x sinh(s/w) − ν(s/w)} = e^{s³/6 + as} e^{G(w⁻²)}`, `w = ν^{1/3}`. -/
theorem transInt_div_cbrt {ν : ℂ} (hν : ν ≠ 0) (a s : ℂ) :
    transInt ν a (s / ν ^ (1 / 3 : ℂ)) =
      cubE a s * transF a s ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) := by
  set w := ν ^ (1 / 3 : ℂ)
  have hw : w ≠ 0 := cbrt_ne_zero hν
  have hν3 : ν = w ^ 3 := (cbrt_cube ν).symm
  have he := transG_exponent a s hw
  rw [transInt, transX, cubE, transF, ← Complex.exp_add]
  congr 1
  rw [show s ^ 3 / 6 + a * s + transG a s (w⁻¹ ^ 2) =
    w ^ 3 * (Complex.sinh (s / w) - s / w) + a * w * Complex.sinh (s / w) from he.symm]
  linear_combination (Complex.sinh (s / w) - s / w) * hν3

/-! ### The change of variables -/

/-- `J_F(θ, R) = ∫_0^R e^{iθ} F(re^{iθ}/w) dr` for any integrand `F`. -/
noncomputable def transJg (ν : ℂ) (F : ℂ → ℂ) (θ R : ℝ) : ℂ :=
  ∫ r in (0 : ℝ)..R, trDir θ * F ((r : ℂ) * trDir θ / ν ^ (1 / 3 : ℂ))

/-- `J(θ, R) = ∫_0^R e^{iθ} e^{x sinh t − νt}|_{t = re^{iθ}/w} dr`. -/
noncomputable def transJ (ν a : ℂ) (θ R : ℝ) : ℂ :=
  ∫ r in (0 : ℝ)..R, trDir θ * transInt ν a ((r : ℂ) * trDir θ / ν ^ (1 / 3 : ℂ))

theorem trDir_add (θ φ : ℝ) : trDir (θ + φ) = trDir θ * trDir φ := by
  simp only [trDir]; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- `w = |w| e^{i ph ν/3}`. -/
theorem cbrt_eq_norm_mul_trDir {ν : ℂ} (hν : ν ≠ 0) :
    ν ^ (1 / 3 : ℂ) = (‖ν ^ (1 / 3 : ℂ)‖ : ℂ) * trDir (arg ν / 3) := by
  have h := cbrt_polar hν
  have hn : ‖ν ^ (1 / 3 : ℂ)‖ = ‖ν‖ ^ (1 / 3 : ℝ) := norm_cbrt ν
  rw [hn, trDir]
  exact h

/-- **The local integrals in `s`**, any integrand `F`: `∫_{−ρ}^0 + ∫_0^{ρe^{iψ}} = w⁻¹(J(π/3) − J(π + ph ν/3))`. -/
theorem transLoc_eq_gen {ν : ℂ} (hν : ν ≠ 0) (F : ℂ → ℂ) (ρ : ℝ) :
    (∫ u in (0 : ℝ)..ρ, F (-(u : ℂ))) +
      (∫ u in (0 : ℝ)..ρ, F (u * cexp (transPsi ν * I)) * cexp (transPsi ν * I)) = (ν ^ (1 / 3 : ℂ))⁻¹ *
      (transJg ν F (π / 3) (ρ * ‖ν ^ (1 / 3 : ℂ)‖) -
        transJg ν F (π + arg ν / 3) (ρ * ‖ν ^ (1 / 3 : ℂ)‖)) := by
  set w := ν ^ (1 / 3 : ℂ)
  set m := ‖w‖
  have hm : 0 < m := norm_cbrt_pos hν
  have hw : w ≠ 0 := cbrt_ne_zero hν
  have hpol : w = (m : ℂ) * trDir (arg ν / 3) := cbrt_eq_norm_mul_trDir hν
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hd : trDir (arg ν / 3) ≠ 0 := Complex.exp_ne_zero _
  -- the right ray: `e^{iψ} = e^{iπ/3} |w|/w`
  have hψ : cexp ((transPsi ν : ℝ) * I) = trDir (π / 3) * m / w := by
    rw [hpol, show cexp ((transPsi ν : ℝ) * I) = trDir (π / 3 + -(arg ν / 3)) by
      simp only [transPsi, trDir]; congr 1, trDir_add]
    have : trDir (-(arg ν / 3)) * trDir (arg ν / 3) = 1 := by
      rw [← trDir_add]; simp [trDir]
    field_simp
    linear_combination trDir (π / 3) * this
  have hR : (∫ u in (0 : ℝ)..ρ, F (u * cexp (transPsi ν * I)) * cexp (transPsi ν * I)) = w⁻¹ * transJg ν F (π / 3) (ρ * m) := by
    set g : ℝ → ℂ := fun r => trDir (π / 3) * F ((r : ℂ) * trDir (π / 3) / w)
    have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := ρ) g hm.ne'
    simp only [mul_zero] at hsub
    have h1 : (∫ u in (0 : ℝ)..ρ, F (u * cexp (transPsi ν * I)) * cexp (transPsi ν * I)) = ((m : ℂ) / w) * ∫ u in (0 : ℝ)..ρ, g (m * u) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [g]
      rw [hψ]
      push_cast
      rw [show (u : ℂ) * (trDir (π / 3) * m / w) = ((m : ℂ) * u) * trDir (π / 3) / w by ring]
      ring
    rw [h1, hsub, Complex.real_smul, transJg, mul_comm ρ m]
    show (m : ℂ) / w * (((m⁻¹ : ℝ) : ℂ) * ∫ x in (0 : ℝ)..m * ρ, g x) = w⁻¹ * ∫ x in (0 : ℝ)..m * ρ, g x
    generalize ∫ x in (0 : ℝ)..m * ρ, g x = X
    push_cast
    field_simp
  -- the left ray: `−u = |w|u e^{iθ_L}/w`, `θ_L = π + ph ν/3`
  have hθL : trDir (π + arg ν / 3) = -(w / m) := by
    rw [trDir_add, hpol]
    simp only [trDir]
    rw [Complex.exp_pi_mul_I]
    field_simp
  have hL : (∫ u in (0 : ℝ)..ρ, F (-(u : ℂ))) = -(w⁻¹ * transJg ν F (π + arg ν / 3) (ρ * m)) := by
    set g : ℝ → ℂ := fun r => trDir (π + arg ν / 3) *
      F ((r : ℂ) * trDir (π + arg ν / 3) / w)
    have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := ρ) g hm.ne'
    simp only [mul_zero] at hsub
    have h1 : (∫ u in (0 : ℝ)..ρ, F (-(u : ℂ))) = (-(m : ℂ) / w) * ∫ u in (0 : ℝ)..ρ, g (m * u) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [g]
      rw [hθL]
      push_cast
      rw [show (m : ℂ) * u * -(w / m) / w = -(u : ℂ) by field_simp]
      field_simp
    rw [h1, hsub, Complex.real_smul, transJg, mul_comm ρ m]
    show -(m : ℂ) / w * (((m⁻¹ : ℝ) : ℂ) * ∫ x in (0 : ℝ)..m * ρ, g x) =
      -(w⁻¹ * ∫ x in (0 : ℝ)..m * ρ, g x)
    generalize ∫ x in (0 : ℝ)..m * ρ, g x = X
    push_cast
    field_simp
  rw [hL, hR]
  ring

theorem transLoc_eq {ν : ℂ} (hν : ν ≠ 0) (a : ℂ) (ρ : ℝ) :
    transLocL ν a ρ + transLocR ν a ρ = (ν ^ (1 / 3 : ℂ))⁻¹ *
      (transJ ν a (π / 3) (ρ * ‖ν ^ (1 / 3 : ℂ)‖) -
        transJ ν a (π + arg ν / 3) (ρ * ‖ν ^ (1 / 3 : ℂ)‖)) :=
  transLoc_eq_gen hν (transInt ν a) ρ

/-! ### Polynomial weights against `e^{−κr³ + Br}` -/

theorem integrableOn_pow_cubic {κ : ℝ} (hκ : 0 < κ) (B : ℝ) (j : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ j * Real.exp (-(κ * r ^ 3) + B * r)) (Ioi 0) := by
  have hB : 0 ≤ |B| := abs_nonneg B
  set K := (|B| + 1) * (6 * (|B| + 1) / (6 * κ) + 1)
  have hb : ∀ r : ℝ, 0 < r → ‖r ^ j * Real.exp (-(κ * r ^ 3) + B * r)‖ ≤
      Real.exp K * (r ^ j * Real.exp (-r)) := fun r hr => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h := cubic_exponent_le' hB (by positivity : 0 < 6 * κ) hr.le
    have : B * r ≤ |B| * r := mul_le_mul_of_nonneg_right (le_abs_self B) hr.le
    have he : Real.exp (-(κ * r ^ 3) + B * r) ≤ Real.exp K * Real.exp (-r) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_; simp only [K]; nlinarith
    calc r ^ j * Real.exp (-(κ * r ^ 3) + B * r) ≤ r ^ j * (Real.exp K * Real.exp (-r)) := by
          gcongr
      _ = _ := by ring
  refine ((integrableOn_pow_exp_neg j).const_mul (Real.exp K)).mono' ?_ ?_
  · exact (by fun_prop : Continuous fun r : ℝ => r ^ j * Real.exp (-(κ * r ^ 3) + B * r))
      |>.aestronglyMeasurable
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hb)

/-- `‖trRayF θ j a r‖ ≤ r^j exp(−κr³/6 + |a|r)` when `cos 3θ ≤ −κ`. -/
theorem norm_trRayF_le {θ κ : ℝ} (hθ : Real.cos (3 * θ) ≤ -κ) (j : ℕ) (a : ℂ) {r : ℝ}
    (hr : 0 ≤ r) : ‖trRayF θ j a r‖ ≤ r ^ j * Real.exp (-(κ / 6 * r ^ 3) + ‖a‖ * r) := by
  rw [trRayF, norm_mul, norm_mul, norm_trDir, norm_pow, norm_mul, norm_trDir, Complex.norm_real,
    Real.norm_of_nonneg hr, one_mul, mul_one]
  gcongr
  refine (norm_cubE_ray_le hθ a hr).trans (le_of_eq ?_)
  ring_nf

/-- `∑_j e_j(a) trRayF θ (m + j) a r`: the integrand of `trRayIB`. -/
noncomputable def trRayFB (θ : ℝ) : ℕ → BPoly → ℂ → ℝ → ℂ
  | _, [], _, _ => 0
  | m, c :: e, a, r => tlEval c a * trRayF θ m a r + trRayFB θ (m + 1) e a r

theorem trRayFB_eq (θ : ℝ) (e : BPoly) (m : ℕ) (a : ℂ) (r : ℝ) :
    trRayFB θ m e a r = trDir θ * ((r : ℂ) * trDir θ) ^ m * cubE a ((r : ℂ) * trDir θ) *
      bEval e a ((r : ℂ) * trDir θ) := by
  induction e generalizing m with
  | nil => simp [trRayFB]
  | cons c e ih =>
    simp only [trRayFB, ih (m + 1), bEval_cons, trRayF]
    ring

theorem trRayFB_integrable {θ : ℝ} (hθ : Real.cos (3 * θ) < 0) (e : BPoly) (m : ℕ) (a : ℂ) :
    IntegrableOn (trRayFB θ m e a) (Ioi 0) ∧ ∫ r in Ioi (0 : ℝ), trRayFB θ m e a r = trRayIB θ m e a := by
  induction e generalizing m with
  | nil => simp [trRayFB, trRayIB]
  | cons c e ih =>
    obtain ⟨h1, h2⟩ := ih (m + 1)
    have h0 := (integrableOn_trRayF hθ m a).const_mul (tlEval c a)
    refine ⟨h0.add h1, ?_⟩
    simp only [trRayFB, trRayIB]
    rw [integral_add h0 h1, integral_const_mul, h2, trRayI]

theorem continuous_trRayFB (θ : ℝ) (e : BPoly) (m : ℕ) (a : ℂ) : Continuous (trRayFB θ m e a) := by
  induction e generalizing m with
  | nil => exact continuous_const
  | cons c e ih => exact (continuous_const.mul (continuous_trRayF θ m a)).add (ih (m + 1))

/-! ### The tail of a ray beyond `R` -/

/-- A majorant for `|trRayFB|` (with the exponent `κ/12` left after removing `e^{−κR³/12}`). -/
noncomputable def trB (κ : ℝ) : ℕ → BPoly → ℂ → ℝ → ℝ
  | _, [], _, _ => 0
  | m, c :: e, a, r =>
    ‖tlEval c a‖ * (r ^ m * Real.exp (-(κ / 12 * r ^ 3) + ‖a‖ * r)) + trB κ (m + 1) e a r

theorem trB_integrable {κ : ℝ} (hκ : 0 < κ) (e : BPoly) (m : ℕ) (a : ℂ) :
    IntegrableOn (trB κ m e a) (Ioi 0) := by
  induction e generalizing m with
  | nil => exact integrableOn_zero
  | cons c e ih =>
    refine IntegrableOn.congr_fun (f := fun r => ‖tlEval c a‖ *
      (r ^ m * Real.exp (-(κ / 12 * r ^ 3) + ‖a‖ * r)) + trB κ (m + 1) e a r) ?_
      (fun r _ => by simp only [trB]) measurableSet_Ioi
    exact ((integrableOn_pow_cubic (by positivity : 0 < κ / 12) ‖a‖ m).const_mul
      ‖tlEval c a‖).add (ih (m + 1))

theorem trB_nonneg (κ : ℝ) (e : BPoly) (m : ℕ) (a : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ trB κ m e a r := by
  induction e generalizing m with
  | nil => simp [trB]
  | cons c e ih => simp only [trB]; have := ih (m + 1); positivity

/-- The coefficient majorant `∑ |c_i| A^i` of a `QPoly`. -/
noncomputable def tlAbs (p : QPoly) (A : ℝ) : ℝ := p.foldr (fun c acc => |(c : ℝ)| + A * acc) 0

theorem tlAbs_nonneg (p : QPoly) {A : ℝ} (hA : 0 ≤ A) : 0 ≤ tlAbs p A := by
  induction p with
  | nil => simp [tlAbs]
  | cons c p ih =>
    have e : tlAbs (c :: p) A = |(c : ℝ)| + A * tlAbs p A := rfl
    rw [e]; positivity

theorem norm_tlEval_le (p : QPoly) {a : ℂ} {A : ℝ} (ha : ‖a‖ ≤ A) : ‖tlEval p a‖ ≤ tlAbs p A := by
  have hA : 0 ≤ A := (norm_nonneg a).trans ha
  induction p with
  | nil => simp [tlAbs]
  | cons c p ih =>
    rw [tlEval_cons, show tlAbs (c :: p) A = |(c : ℝ)| + A * tlAbs p A from rfl]
    calc ‖(c : ℂ) + a * tlEval p a‖ ≤ ‖(c : ℂ)‖ + ‖a‖ * ‖tlEval p a‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ |(c : ℝ)| + A * tlAbs p A := by
          have e : ‖(c : ℂ)‖ = |(c : ℝ)| := by
            rw [show ((c : ℚ) : ℂ) = ((c : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
              Real.norm_eq_abs]
          rw [e]; gcongr

/-- An `a`-free majorant of `trB` for `‖a‖ ≤ A`. -/
noncomputable def trBU (κ A : ℝ) : ℕ → BPoly → ℝ → ℝ
  | _, [], _ => 0
  | m, c :: e, r => tlAbs c A * (r ^ m * Real.exp (-(κ / 12 * r ^ 3) + A * r)) + trBU κ A (m + 1) e r

theorem trB_le_trBU (κ : ℝ) (e : BPoly) (m : ℕ) {a : ℂ} {A : ℝ} (ha : ‖a‖ ≤ A) {r : ℝ}
    (hr : 0 ≤ r) : trB κ m e a r ≤ trBU κ A m e r := by
  induction e generalizing m with
  | nil => simp [trB, trBU]
  | cons c e ih =>
    simp only [trB, trBU]
    have h1 := norm_tlEval_le c ha
    have h2 : Real.exp (-(κ / 12 * r ^ 3) + ‖a‖ * r) ≤ Real.exp (-(κ / 12 * r ^ 3) + A * r) :=
      Real.exp_le_exp.2 (by nlinarith)
    have := ih (m + 1)
    have := tlAbs_nonneg c ((norm_nonneg a).trans ha)
    gcongr

theorem trBU_nonneg (κ : ℝ) {A : ℝ} (hA : 0 ≤ A) (e : BPoly) (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ trBU κ A m e r := by
  induction e generalizing m with
  | nil => simp [trBU]
  | cons c e ih => simp only [trBU]; have := ih (m + 1); have := tlAbs_nonneg c hA; positivity

theorem trBU_integrable {κ : ℝ} (hκ : 0 < κ) (A : ℝ) (e : BPoly) (m : ℕ) :
    IntegrableOn (trBU κ A m e) (Ioi 0) := by
  induction e generalizing m with
  | nil => exact integrableOn_zero
  | cons c e ih =>
    refine IntegrableOn.congr_fun (f := fun r => tlAbs c A *
      (r ^ m * Real.exp (-(κ / 12 * r ^ 3) + A * r)) + trBU κ A (m + 1) e r) ?_
      (fun r _ => by simp only [trBU]) measurableSet_Ioi
    exact ((integrableOn_pow_cubic (by positivity : 0 < κ / 12) A m).const_mul
      (tlAbs c A)).add (ih (m + 1))

theorem norm_trRayFB_le {θ κ : ℝ} (hκ : 0 ≤ κ) (hθ : Real.cos (3 * θ) ≤ -κ) (e : BPoly) (m : ℕ)
    (a : ℂ) {R r : ℝ} (hR : 0 ≤ R) (hr : R ≤ r) :
    ‖trRayFB θ m e a r‖ ≤ Real.exp (-(κ / 12 * R ^ 3)) * trB κ m e a r := by
  have hr0 : 0 ≤ r := hR.trans hr
  induction e generalizing m with
  | nil => simp [trRayFB, trB]
  | cons c e ih =>
    simp only [trRayFB, trB]
    have h1 := norm_trRayF_le hθ m a hr0
    have h3 : R ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ hR hr 3
    have h2 : r ^ m * Real.exp (-(κ / 6 * r ^ 3) + ‖a‖ * r) ≤ Real.exp (-(κ / 12 * R ^ 3)) *
        (r ^ m * Real.exp (-(κ / 12 * r ^ 3) + ‖a‖ * r)) := by
      rw [mul_left_comm, ← Real.exp_add]
      gcongr r ^ m * Real.exp ?_
      nlinarith [mul_le_mul_of_nonneg_left h3 hκ]
    calc ‖tlEval c a * trRayF θ m a r + trRayFB θ (m + 1) e a r‖
        ≤ ‖tlEval c a‖ * ‖trRayF θ m a r‖ + ‖trRayFB θ (m + 1) e a r‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ ‖tlEval c a‖ * (Real.exp (-(κ / 12 * R ^ 3)) *
            (r ^ m * Real.exp (-(κ / 12 * r ^ 3) + ‖a‖ * r))) +
          Real.exp (-(κ / 12 * R ^ 3)) * trB κ (m + 1) e a r := by
          gcongr; exact h1.trans h2; exact ih (m + 1)
      _ = _ := by ring

theorem trRayFB_tail {θ κ : ℝ} (hκ : 0 < κ) (hθ : Real.cos (3 * θ) ≤ -κ) (e : BPoly) (a : ℂ)
    {R : ℝ} (hR : 0 ≤ R) :
    ‖trRayIB θ 0 e a - ∫ r in (0 : ℝ)..R, trRayFB θ 0 e a r‖ ≤
      Real.exp (-(κ / 12 * R ^ 3)) * ∫ r in Ioi (0 : ℝ), trB κ 0 e a r := by
  obtain ⟨hi, hI⟩ := trRayFB_integrable (by linarith) e 0 a
  rw [← hI, ← intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi hR)),
    add_sub_cancel_left]
  have hB := trB_integrable hκ e 0 a
  calc ‖∫ r in Ioi R, trRayFB θ 0 e a r‖
      ≤ ∫ r in Ioi R, Real.exp (-(κ / 12 * R ^ 3)) * trB κ 0 e a r :=
        norm_integral_le_of_norm_le ((hB.mono_set (Ioi_subset_Ioi hR)).const_mul _)
          ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr =>
            norm_trRayFB_le hκ.le hθ e 0 a hR (le_of_lt hr)))
    _ = Real.exp (-(κ / 12 * R ^ 3)) * ∫ r in Ioi R, trB κ 0 e a r := integral_const_mul _ _
    _ ≤ _ := by
      gcongr
      exact (ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun r hr => trB_nonneg κ e 0 a (le_of_lt hr))

/-! ### The truncated local expansion along a ray -/

theorem one_add_sq_pow_le {r : ℝ} (hr : 0 ≤ r) (N : ℕ) :
    (1 + r ^ 2) ^ N ≤ 2 ^ N * (1 + r ^ (2 * N)) := by
  have h2 : (0 : ℝ) ≤ 2 ^ N := by positivity
  have hp : 0 ≤ r ^ (2 * N) := by positivity
  rcases le_total r 1 with h | h
  · calc (1 + r ^ 2) ^ N ≤ 2 ^ N := by gcongr; nlinarith
      _ ≤ _ := by nlinarith
  · calc (1 + r ^ 2) ^ N ≤ (2 * r ^ 2) ^ N := by gcongr; nlinarith
      _ = 2 ^ N * r ^ (2 * N) := by rw [mul_pow, pow_mul]
      _ ≤ _ := by nlinarith

theorem integrableOn_weight {κ : ℝ} (hκ : 0 < κ) (B : ℝ) (N : ℕ) :
    IntegrableOn (fun r : ℝ => (1 + r ^ 2) ^ N * Real.exp (-(κ * r ^ 3) + B * r)) (Ioi 0) := by
  refine (((integrableOn_pow_cubic hκ B 0).add (integrableOn_pow_cubic hκ B (2 * N))).const_mul
    (2 ^ N)).mono' (by fun_prop : Continuous fun r : ℝ =>
      (1 + r ^ 2) ^ N * Real.exp (-(κ * r ^ 3) + B * r)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have := one_add_sq_pow_le (le_of_lt hr) N
  have he := Real.exp_pos (-(κ * r ^ 3) + B * r)
  simp only [Pi.add_apply, pow_zero, one_mul]
  nlinarith

/-- **The truncated expansion on `[0, R]`**: with `ε = w⁻²` and `2|ε|(1 + R²) ≤ λ ≤ κ/36`,
`|J(θ, R) − ∑_{k<N} ε^k ∫_0^R e_k-ray| ≤ |ε|^N · 2λ^{−N} ∫_0^∞ (1+r²)^N e^{−κr³/12 + 2|a|r}`. -/
theorem transJ_sub_sum {θ κ lam : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hθ : Real.cos (3 * θ) ≤ -κ)
    (hl0 : 0 < lam) (hl : lam ≤ κ / 36) (a : ℂ) (N : ℕ) {ν : ℂ} (hν : ν ≠ 0) {R : ℝ}
    (hR : 0 ≤ R) (hε : 2 * ‖(ν ^ (1 / 3 : ℂ))⁻¹ ^ 2‖ * (1 + R ^ 2) ≤ lam) :
    ‖transJ ν a θ R - ∑ k ∈ Finset.range N, ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k *
        ∫ r in (0 : ℝ)..R, trRayFB θ 0 (transE k) a r‖ ≤
      ‖(ν ^ (1 / 3 : ℂ))⁻¹ ^ 2‖ ^ N * (2 / lam ^ N * ∫ r in Ioi (0 : ℝ),
        (1 + r ^ 2) ^ N * Real.exp (-(κ / 12 * r ^ 3) + 2 * ‖a‖ * r)) := by
  set ε := (ν ^ (1 / 3 : ℂ))⁻¹ ^ 2
  have hl1 : lam ≤ 1 := by linarith
  have hc1 : Continuous fun r : ℝ => trDir θ * transInt ν a ((r : ℂ) * trDir θ / ν ^ (1 / 3 : ℂ)) :=
    continuous_const.mul ((continuous_transInt ν a).comp (by fun_prop))
  have hc2 : ∀ k, Continuous fun r : ℝ => ε ^ k * trRayFB θ 0 (transE k) a r := fun k =>
    continuous_const.mul (continuous_trRayFB θ _ 0 a)
  have hsum : ∑ k ∈ Finset.range N, ε ^ k * ∫ r in (0 : ℝ)..R, trRayFB θ 0 (transE k) a r =
      ∫ r in (0 : ℝ)..R, ∑ k ∈ Finset.range N, ε ^ k * trRayFB θ 0 (transE k) a r := by
    rw [intervalIntegral.integral_finsetSum fun k _ => (hc2 k).intervalIntegrable _ _]
    exact Finset.sum_congr rfl fun k _ => (intervalIntegral.integral_const_mul _ _).symm
  have hpt : ∀ r : ℝ, trDir θ * transInt ν a ((r : ℂ) * trDir θ / ν ^ (1 / 3 : ℂ)) -
      ∑ k ∈ Finset.range N, ε ^ k * trRayFB θ 0 (transE k) a r =
      trDir θ * cubE a (r * trDir θ) * (transF a (r * trDir θ) ε -
        ∑ k ∈ Finset.range N, bEval (transE k) a (r * trDir θ) * ε ^ k) := fun r => by
    rw [transInt_div_cbrt hν, mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [trRayFB_eq]
      ring
  have hW := integrableOn_weight (by positivity : 0 < κ / 12) (2 * ‖a‖) N
  rw [hsum, transJ, ← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
    ((continuous_finsetSum _ fun k _ => hc2 k).intervalIntegrable _ _)]
  set g : ℝ → ℝ := fun r => ‖ε‖ ^ N * (2 / lam ^ N *
    ((1 + r ^ 2) ^ N * Real.exp (-(κ / 12 * r ^ 3) + 2 * ‖a‖ * r)))
  have hg : IntegrableOn g (Ioi 0) := (hW.const_mul _).const_mul _
  have hgn : ∀ r, 0 ≤ r → 0 ≤ g r := fun r _ => by simp only [g]; positivity
  have hbd : ∀ r ∈ Ioc (0 : ℝ) R, ‖trDir θ * transInt ν a ((r : ℂ) * trDir θ / ν ^ (1 / 3 : ℂ)) -
      ∑ k ∈ Finset.range N, ε ^ k * trRayFB θ 0 (transE k) a r‖ ≤ g r := fun r hr => by
    have hr0 : 0 ≤ r := le_of_lt hr.1
    have hs : ‖(r : ℂ) * trDir θ‖ = r := by
      rw [norm_mul, norm_trDir, Complex.norm_real, Real.norm_of_nonneg hr0, mul_one]
    have hr2 : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr0 hr.2 2
    have hF := transF_expansion_bound a ((r : ℂ) * trDir θ) ε hl0 hl1 (by
      rw [hs]; refine le_trans ?_ hε; gcongr) N
    rw [hs] at hF
    have hE := norm_cubE_ray_le hθ a hr0
    have hexp : Real.exp (-(κ * r ^ 3 / 6) + ‖a‖ * r) * Real.exp (3 * lam * (r ^ 3 + ‖a‖ * r)) ≤
        Real.exp (-(κ / 12 * r ^ 3) + 2 * ‖a‖ * r) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_nonneg (by linarith : 0 ≤ κ / 12 - 3 * lam) (pow_nonneg hr0 3),
        mul_nonneg (by linarith : 0 ≤ 1 - 3 * lam) (mul_nonneg (norm_nonneg a) hr0)]
    rw [hpt, norm_mul, norm_mul, norm_trDir, one_mul]
    have hq : 0 ≤ (‖ε‖ * (1 + r ^ 2) / lam) ^ N := by positivity
    calc ‖cubE a (r * trDir θ)‖ * ‖transF a (r * trDir θ) ε -
          ∑ k ∈ Finset.range N, bEval (transE k) a (r * trDir θ) * ε ^ k‖
        ≤ Real.exp (-(κ * r ^ 3 / 6) + ‖a‖ * r) *
          (2 * Real.exp (3 * lam * (r ^ 3 + ‖a‖ * r)) * (‖ε‖ * (1 + r ^ 2) / lam) ^ N) := by
          gcongr
      _ = 2 * (Real.exp (-(κ * r ^ 3 / 6) + ‖a‖ * r) * Real.exp (3 * lam * (r ^ 3 + ‖a‖ * r))) *
          (‖ε‖ * (1 + r ^ 2) / lam) ^ N := by ring
      _ ≤ 2 * Real.exp (-(κ / 12 * r ^ 3) + 2 * ‖a‖ * r) * (‖ε‖ * (1 + r ^ 2) / lam) ^ N := by
          gcongr
      _ = g r := by simp only [g]; rw [div_pow, mul_pow]; field_simp
  calc _ ≤ ∫ r in (0 : ℝ)..R, g r :=
        intervalIntegral.norm_integral_le_of_norm_le hR (Eventually.of_forall fun r hr => hbd r hr)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).2 (hg.mono_set Ioc_subset_Ioi_self))
    _ ≤ ∫ r in Ioi (0 : ℝ), g r := by
        rw [intervalIntegral.integral_of_le hR]
        exact setIntegral_mono_set hg ((ae_restrict_iff' measurableSet_Ioi).2
          (Eventually.of_forall fun r hr => hgn r (le_of_lt hr))) (ae_of_all _ Ioc_subset_Ioi_self)
    _ = _ := by simp only [g]; rw [integral_const_mul, integral_const_mul]

/-- **One ray, truncated and completed**: `|J(θ, R) − ∑_{k<N} ε^k I_θ[e_k]| ≤ C₁|ε|^N + C₂e^{−κR³/12}`,
uniformly in `θ` with `cos 3θ ≤ −κ` and in `‖a‖ ≤ A`. -/
theorem transJ_expand_unif {κ lam : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hl0 : 0 < lam)
    (hl : lam ≤ κ / 36) {A : ℝ} (hA : 0 ≤ A) (N : ℕ) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ a : ℂ, ‖a‖ ≤ A → ∀ θ : ℝ, Real.cos (3 * θ) ≤ -κ →
      ∀ ν : ℂ, ν ≠ 0 → ∀ R : ℝ, 0 ≤ R → 2 * ‖(ν ^ (1 / 3 : ℂ))⁻¹ ^ 2‖ * (1 + R ^ 2) ≤ lam →
      ‖transJ ν a θ R - ∑ k ∈ Finset.range N, ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k *
          trRayIB θ 0 (transE k) a‖ ≤
        C₁ * ‖(ν ^ (1 / 3 : ℂ))⁻¹ ^ 2‖ ^ N + C₂ * Real.exp (-(κ / 12 * R ^ 3)) := by
  have hW := integrableOn_weight (by positivity : 0 < κ / 12) (2 * A) N
  refine ⟨2 / lam ^ N * ∫ r in Ioi (0 : ℝ), (1 + r ^ 2) ^ N *
      Real.exp (-(κ / 12 * r ^ 3) + 2 * A * r),
    ∑ k ∈ Finset.range N, ∫ r in Ioi (0 : ℝ), trBU κ A 0 (transE k) r,
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun r _ => by positivity),
    Finset.sum_nonneg fun k _ => setIntegral_nonneg measurableSet_Ioi fun r hr =>
      trBU_nonneg κ hA _ 0 (le_of_lt hr),
    fun a ha θ hθ ν hν R hR hε => ?_⟩
  set ε := (ν ^ (1 / 3 : ℂ))⁻¹ ^ 2
  have hε1 : ‖ε‖ ≤ 1 := by nlinarith [norm_nonneg ε, sq_nonneg R]
  have h1 := transJ_sub_sum hκ hκ1 hθ hl0 hl a N hν hR hε
  have hWa := integrableOn_weight (by positivity : 0 < κ / 12) (2 * ‖a‖) N
  have hmono : ∫ r in Ioi (0 : ℝ), (1 + r ^ 2) ^ N * Real.exp (-(κ / 12 * r ^ 3) + 2 * ‖a‖ * r) ≤
      ∫ r in Ioi (0 : ℝ), (1 + r ^ 2) ^ N * Real.exp (-(κ / 12 * r ^ 3) + 2 * A * r) := by
    refine setIntegral_mono_on hWa hW measurableSet_Ioi fun r hr => ?_
    have hr0 : 0 ≤ r := le_of_lt hr
    gcongr
  have h1' : ‖transJ ν a θ R - ∑ k ∈ Finset.range N, ε ^ k *
      ∫ r in (0 : ℝ)..R, trRayFB θ 0 (transE k) a r‖ ≤
      ‖ε‖ ^ N * (2 / lam ^ N * ∫ r in Ioi (0 : ℝ),
        (1 + r ^ 2) ^ N * Real.exp (-(κ / 12 * r ^ 3) + 2 * A * r)) :=
    h1.trans (by gcongr)
  have h2 : ‖(∑ k ∈ Finset.range N, ε ^ k * ∫ r in (0 : ℝ)..R, trRayFB θ 0 (transE k) a r) -
      ∑ k ∈ Finset.range N, ε ^ k * trRayIB θ 0 (transE k) a‖ ≤
      Real.exp (-(κ / 12 * R ^ 3)) * ∑ k ∈ Finset.range N,
        ∫ r in Ioi (0 : ℝ), trBU κ A 0 (transE k) r := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [← mul_sub, norm_mul, norm_pow, norm_sub_rev]
    have hBU : ∫ r in Ioi (0 : ℝ), trB κ 0 (transE k) a r ≤
        ∫ r in Ioi (0 : ℝ), trBU κ A 0 (transE k) r :=
      setIntegral_mono_on (trB_integrable hκ _ 0 a) (trBU_integrable hκ A _ 0) measurableSet_Ioi
        fun r hr => trB_le_trBU κ _ 0 ha (le_of_lt hr)
    calc ‖ε‖ ^ k * ‖trRayIB θ 0 (transE k) a - ∫ r in (0 : ℝ)..R, trRayFB θ 0 (transE k) a r‖
        ≤ 1 * (Real.exp (-(κ / 12 * R ^ 3)) * ∫ r in Ioi (0 : ℝ), trBU κ A 0 (transE k) r) := by
          gcongr
          · exact pow_le_one₀ (norm_nonneg _) hε1
          · exact (trRayFB_tail hκ hθ _ a hR).trans (by gcongr)
      _ = _ := one_mul _
  calc _ = ‖(transJ ν a θ R - ∑ k ∈ Finset.range N, ε ^ k *
          ∫ r in (0 : ℝ)..R, trRayFB θ 0 (transE k) a r) +
        ((∑ k ∈ Finset.range N, ε ^ k * ∫ r in (0 : ℝ)..R, trRayFB θ 0 (transE k) a r) -
          ∑ k ∈ Finset.range N, ε ^ k * trRayIB θ 0 (transE k) a)‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1' h2)
    _ = _ := by ring

theorem transJ_expand {κ lam : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hl0 : 0 < lam) (hl : lam ≤ κ / 36)
    (a : ℂ) (N : ℕ) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ θ : ℝ, Real.cos (3 * θ) ≤ -κ → ∀ ν : ℂ, ν ≠ 0 → ∀ R : ℝ,
      0 ≤ R → 2 * ‖(ν ^ (1 / 3 : ℂ))⁻¹ ^ 2‖ * (1 + R ^ 2) ≤ lam →
      ‖transJ ν a θ R - ∑ k ∈ Finset.range N, ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k *
          trRayIB θ 0 (transE k) a‖ ≤
        C₁ * ‖(ν ^ (1 / 3 : ℂ))⁻¹ ^ 2‖ ^ N + C₂ * Real.exp (-(κ / 12 * R ^ 3)) := by
  obtain ⟨C₁, C₂, h1, h2, h⟩ := transJ_expand_unif hκ hκ1 hl0 hl (norm_nonneg a) N
  exact ⟨C₁, C₂, h1, h2, h a le_rfl⟩

/-! ### Rotating the left ray to `ph s = π` -/

theorem cos_three_neg_of_mem {θ : ℝ} (h : θ ∈ Ioo (5 * π / 6) (7 * π / 6)) :
    Real.cos (3 * θ) < 0 := by
  rw [show 3 * θ = (3 * θ - 2 * π) + 2 * π by ring, Real.cos_add_two_pi]
  exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [h.1]) (by linarith [h.2])

theorem trRayIB_congr {θ₁ θ₂ : ℝ} (h : ∀ m a, trRayI θ₁ m a = trRayI θ₂ m a) (e : BPoly) (m : ℕ)
    (a : ℂ) : trRayIB θ₁ m e a = trRayIB θ₂ m e a := by
  induction e generalizing m with
  | nil => rfl
  | cons c e ih => simp only [trRayIB, h, ih]

theorem trRayIB_rotate_pi {φ : ℝ} (h1 : -(π / 2) < φ) (h2 : φ < π / 2) (e : BPoly) (a : ℂ) :
    trRayIB (π + φ / 3) 0 e a = trRayIB π 0 e a :=
  trRayIB_congr (fun m a => trRayI_rotate (fun θ hθ => cos_three_neg_of_mem hθ)
    ⟨by linarith, by linarith⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ m a) e 0 a

/-! ### Exponentially small against powers -/

theorem trans_exp_neg_le_pow {c x : ℝ} (hc : 0 < c) (hx : 0 < x) (M : ℕ) :
    Real.exp (-(c * x)) ≤ M.factorial / c ^ M * (x ^ M)⁻¹ := by
  have h := Real.pow_div_factorial_le_exp (c * x) (by positivity) M
  have hp : 0 < (c * x) ^ M / M.factorial := by positivity
  rw [Real.exp_neg]
  calc (Real.exp (c * x))⁻¹ ≤ ((c * x) ^ M / M.factorial)⁻¹ := inv_anti₀ hp h
    _ = _ := by rw [mul_pow]; field_simp

/-! ### Assembly -/

/-- **The raw `H⁽¹⁾` expansion**: with `w = ν^{1/3}`, `ε = w⁻²`, for `|ph ν| ≤ ½π − δ`,
`πi H⁽¹⁾_ν(ν + aν^{1/3}) = w⁻¹ ∑_{k<N} ε^k (I_{π/3} − I_π)[e_k] + O(|w|^{−(2N+1)})`. -/
theorem transH1_raw_unif {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) {A : ℝ} (hA : 0 ≤ A) (N : ℕ) :
    ∃ C R : ℝ, ∀ a : ℂ, ‖a‖ ≤ A → ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ →
      ‖π * I * hankelH1 ν (transX ν a) - (ν ^ (1 / 3 : ℂ))⁻¹ *
          ∑ k ∈ Finset.range N, ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k *
            (trRayIB (π / 3) 0 (transE k) a - trRayIB π 0 (transE k) a)‖ ≤
        C * ‖ν ^ (1 / 3 : ℂ)‖⁻¹ ^ (2 * N + 1) := by
  set κ := Real.sin δ
  have hκ : 0 < κ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  have hκ1 : κ ≤ 1 := Real.sin_le_one δ
  set lam := κ / 36
  have hl0 : 0 < lam := by positivity
  set ρ := lam / 2
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by simp only [ρ, lam]; linarith
  obtain ⟨Cf, cf, Rf, hcf, hfar⟩ := transH1_far_unif hδ0 hδ (A := A) hρ0 hρ1
  obtain ⟨C₁, C₂, hC₁, hC₂, hJ⟩ := transJ_expand_unif hκ hκ1 hl0 le_rfl hA N
  set M := 2 * N + 1
  set m0 := max 1 (4 / lam)
  set c₂ := κ / 12 * ρ ^ 3
  have hc₂ : 0 < c₂ := by positivity
  set Af := (M.factorial : ℝ) / cf ^ M
  set B := (M.factorial : ℝ) / c₂ ^ M
  have hAf : 0 ≤ Af := by positivity
  have hB : 0 ≤ B := by positivity
  refine ⟨|Cf| * Af + 2 * (C₁ + C₂ * B), max Rf (m0 ^ 3), fun a ha ν hφ hR => ?_⟩
  have hR2 : m0 ^ 3 ≤ ‖ν‖ := (le_max_right _ _).trans hR
  have hn0 : 0 < ‖ν‖ := lt_of_lt_of_le (by positivity) hR2
  have hν : ν ≠ 0 := norm_pos_iff.1 hn0
  set w := ν ^ (1 / 3 : ℂ)
  set m := ‖w‖
  have hm3 : m ^ 3 = ‖ν‖ := by simp only [m, w]; rw [← norm_pow, cbrt_cube]
  have hm0 : 0 < m := norm_cbrt_pos hν
  have hmm0 : m0 ≤ m := by
    by_contra h
    push Not at h
    have := pow_lt_pow_left₀ h hm0.le (by norm_num : (3 : ℕ) ≠ 0)
    linarith
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hmm0
  have hml : 4 / lam ≤ m := (le_max_right _ _).trans hmm0
  have hmi : m⁻¹ ≤ lam / 4 := by
    rw [inv_le_comm₀ hm0 (by positivity), inv_div]; exact hml
  have hmi0 : 0 ≤ m⁻¹ := inv_nonneg.2 hm0.le
  have hmi1 : m⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
  set ε := w⁻¹ ^ 2
  have hεn : ‖ε‖ = m⁻¹ ^ 2 := by simp only [ε, norm_pow, norm_inv, m]
  have hε : 2 * ‖ε‖ * (1 + (ρ * m) ^ 2) ≤ lam := by
    rw [hεn]
    have h2 : m⁻¹ ^ 2 ≤ m⁻¹ := pow_le_of_le_one hmi0 hmi1 two_ne_zero
    calc 2 * m⁻¹ ^ 2 * (1 + (ρ * m) ^ 2) = 2 * m⁻¹ ^ 2 + 2 * ρ ^ 2 := by field_simp
      _ ≤ 2 * (lam / 4) + 2 * ρ ^ 2 := by linarith
      _ ≤ lam := by
          have : lam ≤ 1 := by simp only [lam]; linarith
          simp only [ρ]; nlinarith
  have hφ1 : -(π / 2 - δ) ≤ arg ν := by linarith [neg_abs_le (arg ν)]
  have hφ2 : arg ν ≤ π / 2 - δ := (le_abs_self _).trans hφ
  have hθR : Real.cos (3 * (π / 3)) ≤ -κ := by
    rw [show 3 * (π / 3) = π by ring, Real.cos_pi]; linarith
  have hθL : Real.cos (3 * (π + arg ν / 3)) ≤ -κ := by
    rw [show 3 * (π + arg ν / 3) = arg ν + π + 2 * π by ring, Real.cos_add_two_pi,
      Real.cos_add_pi]
    linarith [cos_ge_sin_delta hδ0.le hδ hφ1 hφ2]
  have hρm : 0 ≤ ρ * m := by positivity
  have hJR := hJ a ha _ hθR ν hν (ρ * m) hρm hε
  have hJL := hJ a ha _ hθL ν hν (ρ * m) hρm hε
  have hfar' := hfar a ha ν hφ ((le_max_left _ _).trans hR)
  -- exponentials against powers
  set X := m⁻¹ ^ M
  have hX0 : 0 ≤ X := by positivity
  have hexp : ∀ c : ℝ, 0 < c → Real.exp (-(c * ‖ν‖)) ≤ (M.factorial : ℝ) / c ^ M * X :=
    fun c hc => (trans_exp_neg_le_pow hc hn0 M).trans (by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp only [X]
      rw [inv_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hm0.le
        (hm3 ▸ le_self_pow₀ hm1 (by norm_num)) M))
  have hE2 : Real.exp (-(κ / 12 * (ρ * m) ^ 3)) ≤ B * X := by
    rw [show κ / 12 * (ρ * m) ^ 3 = c₂ * ‖ν‖ by rw [← hm3]; ring]
    exact hexp c₂ hc₂
  have hY : m⁻¹ * m⁻¹ ^ (2 * N) = X := by simp only [X, M]; rw [pow_succ']
  have hεN : ‖ε‖ ^ N = m⁻¹ ^ (2 * N) := by rw [hεn, ← pow_mul]
  -- the decomposition
  have hS : ∑ k ∈ Finset.range N, ε ^ k *
      (trRayIB (π / 3) 0 (transE k) a - trRayIB π 0 (transE k) a) =
      (∑ k ∈ Finset.range N, ε ^ k * trRayIB (π / 3) 0 (transE k) a) -
        ∑ k ∈ Finset.range N, ε ^ k * trRayIB (π + arg ν / 3) 0 (transE k) a := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [trRayIB_rotate_pi (by linarith) (by linarith)]
    ring
  rw [hS]
  set J₁ := transJ ν a (π / 3) (ρ * m)
  set J₂ := transJ ν a (π + arg ν / 3) (ρ * m)
  set S₁ := ∑ k ∈ Finset.range N, ε ^ k * trRayIB (π / 3) 0 (transE k) a
  set S₂ := ∑ k ∈ Finset.range N, ε ^ k * trRayIB (π + arg ν / 3) 0 (transE k) a
  have hdec : π * I * hankelH1 ν (transX ν a) - w⁻¹ * (S₁ - S₂) =
      (π * I * hankelH1 ν (transX ν a) - (transLocL ν a ρ + transLocR ν a ρ)) +
        w⁻¹ * ((J₁ - S₁) - (J₂ - S₂)) := by
    rw [transLoc_eq hν a ρ]; ring
  have he1 : ‖J₁ - S₁‖ ≤ C₁ * m⁻¹ ^ (2 * N) + C₂ * (B * X) := by
    rw [← hεN]; exact hJR.trans (by gcongr)
  have he2 : ‖J₂ - S₂‖ ≤ C₁ * m⁻¹ ^ (2 * N) + C₂ * (B * X) := by
    rw [← hεN]; exact hJL.trans (by gcongr)
  have he0 : ‖π * I * hankelH1 ν (transX ν a) - (transLocL ν a ρ + transLocR ν a ρ)‖ ≤
      |Cf| * (Af * X) :=
    hfar'.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (hexp cf hcf) (abs_nonneg _)))
  have h12 : m⁻¹ * (‖J₁ - S₁‖ + ‖J₂ - S₂‖) ≤ 2 * (C₁ * X + C₂ * B * X) := by
    have hBX : 0 ≤ C₂ * B * X := by positivity
    calc m⁻¹ * (‖J₁ - S₁‖ + ‖J₂ - S₂‖)
        ≤ m⁻¹ * (2 * (C₁ * m⁻¹ ^ (2 * N) + C₂ * (B * X))) :=
          mul_le_mul_of_nonneg_left (by linarith) hmi0
      _ = 2 * (C₁ * (m⁻¹ * m⁻¹ ^ (2 * N)) + m⁻¹ * (C₂ * B * X)) := by ring
      _ ≤ 2 * (C₁ * X + C₂ * B * X) := by
          rw [hY]
          have := mul_le_of_le_one_left hBX hmi1
          linarith
  rw [hdec]
  calc _ ≤ ‖π * I * hankelH1 ν (transX ν a) - (transLocL ν a ρ + transLocR ν a ρ)‖ +
        m⁻¹ * (‖J₁ - S₁‖ + ‖J₂ - S₂‖) := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul, norm_inv]
        exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hmi0
    _ ≤ |Cf| * (Af * X) + 2 * (C₁ * X + C₂ * B * X) := add_le_add he0 h12
    _ = _ := by ring

theorem transH1_raw {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (a : ℂ) (N : ℕ) :
    ∃ C R : ℝ, ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ →
      ‖π * I * hankelH1 ν (transX ν a) - (ν ^ (1 / 3 : ℂ))⁻¹ *
          ∑ k ∈ Finset.range N, ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k *
            (trRayIB (π / 3) 0 (transE k) a - trRayIB π 0 (transE k) a)‖ ≤
        C * ‖ν ^ (1 / 3 : ℂ)‖⁻¹ ^ (2 * N + 1) := by
  obtain ⟨C, R, h⟩ := transH1_raw_unif hδ0 hδ (norm_nonneg a) N
  exact ⟨C, R, h a le_rfl⟩

/-! ### The Airy form -/

theorem cos_three_pi_div_three_neg : Real.cos (3 * (π / 3)) < 0 := by
  rw [show 3 * (π / 3) = π by ring, Real.cos_pi]; norm_num

theorem cos_three_pi_neg : Real.cos (3 * π) < 0 := by
  rw [show 3 * π = π + 2 * π by ring, Real.cos_add_two_pi, Real.cos_pi]; norm_num

/-- **The `m = 1` combination** (the `a`-derivative of `trRayI_H1`). -/
theorem trRayI_H1_one (a : ℂ) :
    trRayI (π / 3) 1 a - trRayI π 1 a =
      -(cbrt2 ^ 2 * (π * I * (airyAiD (-(cbrt2 * a)) - I * airyBiD (-(cbrt2 * a))))) := by
  have hd := (hasDerivAt_trRayI cos_three_pi_div_three_neg 0 a).sub
    (hasDerivAt_trRayI cos_three_pi_neg 0 a)
  have hz : HasDerivAt (fun a : ℂ => -((cbrt2 : ℂ) * a)) (-(cbrt2 : ℂ)) a := by
    convert hasDerivAt_mul_const (x := a) (-(cbrt2 : ℂ)) using 1
    funext y; ring
  have he := ((((hasDerivAt_airyAi _).comp a hz).sub
    (((hasDerivAt_airyBi _).comp a hz).const_mul I)).const_mul ((π : ℂ) * I)).const_mul
      (cbrt2 : ℂ)
  have := hd.unique (he.congr_of_eventuallyEq (Eventually.of_forall fun y => trRayI_H1 y))
  rw [this]
  ring

theorem transReduce_transE_zero_snd (a : ℂ) : tlEval (transReduce (transE 0)).2 a = 0 := by
  rw [← tlEval_norm, show tlNorm (transReduce (transE 0)).2 = [] by decide +kernel]
  rfl

/-- The reduced ray sum: `∑_{k ≤ n} ε^k (I_{π/3} − I_π)[e_k] = D₀ ∑_{k ≤ n} P_k ε^k − εD₁ ∑_{k<n} Q_k ε^k`. -/
theorem trRayIB_sum_eq (a ε : ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ε ^ k *
        (trRayIB (π / 3) 0 (transE k) a - trRayIB π 0 (transE k) a) =
      (trRayI (π / 3) 0 a - trRayI π 0 a) *
          ∑ k ∈ Finset.range (n + 1), tlEval (transPq k) a * ε ^ k -
        ε * (trRayI (π / 3) 1 a - trRayI π 1 a) *
          ∑ k ∈ Finset.range n, tlEval (transQq k) a * ε ^ k := by
  simp_rw [trRayIB_sub_eq_reduce cos_three_pi_div_three_neg cos_three_pi_neg]
  have hP : ∀ k, tlEval (transReduce (transE k)).1 a = tlEval (transPq k) a := fun k => by
    rw [transPq, tlEval_norm]
  have hQ : ∀ k, tlEval (transReduce (transE (k + 1))).2 a = -tlEval (transQq k) a := fun k => by
    rw [transQq, tlEval_norm, tlEval_scale]; push_cast; ring
  rw [show ∑ k ∈ Finset.range (n + 1), ε ^ k *
      (tlEval (transReduce (transE k)).1 a * (trRayI (π / 3) 0 a - trRayI π 0 a) +
        tlEval (transReduce (transE k)).2 a * (trRayI (π / 3) 1 a - trRayI π 1 a)) =
      (∑ k ∈ Finset.range (n + 1), ε ^ k * (tlEval (transReduce (transE k)).1 a *
        (trRayI (π / 3) 0 a - trRayI π 0 a))) +
      ∑ k ∈ Finset.range (n + 1), ε ^ k * (tlEval (transReduce (transE k)).2 a *
        (trRayI (π / 3) 1 a - trRayI π 1 a)) by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring]
  rw [Finset.sum_range_succ' (fun k => ε ^ k * (tlEval (transReduce (transE k)).2 a *
    (trRayI (π / 3) 1 a - trRayI π 1 a))), transReduce_transE_zero_snd]
  simp_rw [hP, hQ]
  set D₀ := trRayI (π / 3) 0 a - trRayI π 0 a
  set D₁ := trRayI (π / 3) 1 a - trRayI π 1 a
  simp only [zero_mul, mul_zero, add_zero]
  rw [Finset.mul_sum, Finset.mul_sum]
  have e1 : ∑ k ∈ Finset.range (n + 1), ε ^ k * (tlEval (transPq k) a * D₀) =
      ∑ k ∈ Finset.range (n + 1), D₀ * (tlEval (transPq k) a * ε ^ k) :=
    Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∑ k ∈ Finset.range n, ε ^ (k + 1) * (-tlEval (transQq k) a * D₁) =
      -∑ k ∈ Finset.range n, ε * D₁ * (tlEval (transQq k) a * ε ^ k) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e1, e2]
  ring

/-- **`H⁽¹⁾` in the transition region, Airy form**: for `|ph ν| ≤ ½π − δ`, with `w = ν^{1/3}`,
`z = −2^{1/3}a`,
`H⁽¹⁾_ν(ν + aν^{1/3}) = 2^{1/3}w⁻¹(Ai − iBi)(z) ∑_{k<n} P_k(a)w^{−2k}
  + 2^{2/3}ν⁻¹(Ai′ − iBi′)(z) ∑_{k<n} Q_k(a)w^{−2k} + O(|ν|^{−(2n+1)/3})`. -/
theorem transH1_airy_unif {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) {A : ℝ} (hA : 0 ≤ A) (n : ℕ) :
    ∃ C R : ℝ, ∀ a : ℂ, ‖a‖ ≤ A → ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ →
      ‖hankelH1 ν (transX ν a) -
          ((cbrt2 : ℂ) * (ν ^ (1 / 3 : ℂ))⁻¹ * (airyAi (-(cbrt2 * a)) - I * airyBi (-(cbrt2 * a))) *
              ∑ k ∈ Finset.range n, tlEval (transPq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k +
            (cbrt2 : ℂ) ^ 2 * ν⁻¹ * (airyAiD (-(cbrt2 * a)) - I * airyBiD (-(cbrt2 * a))) *
              ∑ k ∈ Finset.range n, tlEval (transQq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k)‖ ≤
        C * ‖ν ^ (1 / 3 : ℂ)‖⁻¹ ^ (2 * n + 1) := by
  obtain ⟨C₀, R₀, h⟩ := transH1_raw_unif hδ0 hδ hA (n + 1)
  have hAi : Continuous airyAi := continuous_iff_continuousAt.2 fun z => (hasDerivAt_airyAi z).continuousAt
  have hBi : Continuous airyBi := continuous_iff_continuousAt.2 fun z => (hasDerivAt_airyBi z).continuousAt
  have hP : Continuous (tlEval (transPq n)) :=
    continuous_iff_continuousAt.2 fun z => (tlEval_deriv_aux _ z).1.continuousAt
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) A).exists_bound_of_continuousOn
    (f := fun a : ℂ => cbrt2 * (π * I * (airyAi (-(cbrt2 * a)) - I * airyBi (-(cbrt2 * a)))) *
      tlEval (transPq n) a) (by fun_prop)
  refine ⟨(|C₀| + K) / π, max 1 R₀, fun a ha ν hφ hR => ?_⟩
  set D₀ := trRayI (π / 3) 0 a - trRayI π 0 a
  set D₁ := trRayI (π / 3) 1 a - trRayI π 1 a
  set Pn := tlEval (transPq n) a
  have hn1 : 1 ≤ ‖ν‖ := (le_max_left _ _).trans hR
  have hν : ν ≠ 0 := by intro h; rw [h, norm_zero] at hn1; linarith
  have h' := h a ha ν hφ ((le_max_right _ _).trans hR)
  set w := ν ^ (1 / 3 : ℂ)
  set m := ‖w‖
  have hw : w ≠ 0 := cbrt_ne_zero hν
  have hm0 : 0 < m := norm_cbrt_pos hν
  have hm3 : m ^ 3 = ‖ν‖ := by simp only [m, w]; rw [← norm_pow, cbrt_cube]
  have hm1 : 1 ≤ m := by
    by_contra hc; push Not at hc
    have := pow_lt_one₀ hm0.le hc (by norm_num : (3 : ℕ) ≠ 0); linarith
  have hmi0 : 0 ≤ m⁻¹ := inv_nonneg.2 hm0.le
  have hmi1 : m⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
  have hν3 : ν = w ^ 3 := (cbrt_cube ν).symm
  set ε := w⁻¹ ^ 2
  rw [trRayIB_sum_eq] at h'
  rw [Finset.sum_range_succ] at h'
  set SP := ∑ k ∈ Finset.range n, tlEval (transPq k) a * ε ^ k
  set SQ := ∑ k ∈ Finset.range n, tlEval (transQq k) a * ε ^ k
  have hD₀ : D₀ = cbrt2 * (π * I * (airyAi (-(cbrt2 * a)) - I * airyBi (-(cbrt2 * a)))) :=
    trRayI_H1 a
  have hD₁ : D₁ = -(cbrt2 ^ 2 * (π * I * (airyAiD (-(cbrt2 * a)) - I * airyBiD (-(cbrt2 * a))))) :=
    trRayI_H1_one a
  have hπI : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  have hkey : (π * I : ℂ) * (hankelH1 ν (transX ν a) -
      ((cbrt2 : ℂ) * w⁻¹ * (airyAi (-(cbrt2 * a)) - I * airyBi (-(cbrt2 * a))) * SP +
        (cbrt2 : ℂ) ^ 2 * ν⁻¹ * (airyAiD (-(cbrt2 * a)) - I * airyBiD (-(cbrt2 * a))) * SQ)) =
      (π * I * hankelH1 ν (transX ν a) - w⁻¹ * (D₀ * (SP + Pn * ε ^ n) - ε * D₁ * SQ)) +
        w⁻¹ * (D₀ * Pn) * ε ^ n := by
    rw [hD₀, hD₁, hν3]
    simp only [ε]
    field_simp
    ring
  have hnorm : ‖(π * I : ℂ)‖ = π := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hεn : ‖ε‖ = m⁻¹ ^ 2 := by simp only [ε, norm_pow, norm_inv, m]
  have hb : π * ‖hankelH1 ν (transX ν a) -
      ((cbrt2 : ℂ) * w⁻¹ * (airyAi (-(cbrt2 * a)) - I * airyBi (-(cbrt2 * a))) * SP +
        (cbrt2 : ℂ) ^ 2 * ν⁻¹ * (airyAiD (-(cbrt2 * a)) - I * airyBiD (-(cbrt2 * a))) * SQ)‖ ≤
      (|C₀| + ‖D₀ * Pn‖) * m⁻¹ ^ (2 * n + 1) := by
    rw [← hnorm, ← norm_mul, hkey]
    refine (norm_add_le _ _).trans ?_
    have h1 : C₀ * m⁻¹ ^ (2 * (n + 1) + 1) ≤ |C₀| * m⁻¹ ^ (2 * n + 1) :=
      mul_le_mul (le_abs_self _) (pow_le_pow_of_le_one hmi0 hmi1 (by omega)) (by positivity)
        (abs_nonneg _)
    have h2 : ‖w⁻¹ * (D₀ * Pn) * ε ^ n‖ = ‖D₀ * Pn‖ * m⁻¹ ^ (2 * n + 1) := by
      rw [norm_mul, norm_mul, norm_inv, norm_pow, hεn, ← pow_mul, pow_succ]; ring
    rw [h2]
    linarith [h'.trans h1]
  have hDK : ‖D₀ * Pn‖ ≤ K := by rw [hD₀]; exact hK a (mem_closedBall_zero_iff.2 ha)
  have := mul_le_mul_of_nonneg_right (add_le_add_left hDK |C₀|) (pow_nonneg hmi0 (2 * n + 1))
  rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
  linarith

theorem transH1_airy {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (a : ℂ) (n : ℕ) :
    ∃ C R : ℝ, ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ →
      ‖hankelH1 ν (transX ν a) -
          ((cbrt2 : ℂ) * (ν ^ (1 / 3 : ℂ))⁻¹ * (airyAi (-(cbrt2 * a)) - I * airyBi (-(cbrt2 * a))) *
              ∑ k ∈ Finset.range n, tlEval (transPq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k +
            (cbrt2 : ℂ) ^ 2 * ν⁻¹ * (airyAiD (-(cbrt2 * a)) - I * airyBiD (-(cbrt2 * a))) *
              ∑ k ∈ Finset.range n, tlEval (transQq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k)‖ ≤
        C * ‖ν ^ (1 / 3 : ℂ)‖⁻¹ ^ (2 * n + 1) := by
  obtain ⟨C, R, h⟩ := transH1_airy_unif hδ0 hδ (norm_nonneg a) n
  exact ⟨C, R, h a le_rfl⟩

/-! ### 10.19.9 for `H⁽¹⁾` in `|ph ν| ≤ ½π − δ` -/

theorem cpow_two_mul_div_three (ν : ℂ) (k : ℕ) :
    ν ^ (2 * k / 3 : ℂ) = (ν ^ (1 / 3 : ℂ)) ^ (2 * k) := by
  rw [show (2 * k / 3 : ℂ) = ((2 * k : ℕ) : ℂ) * (1 / 3) by push_cast; ring, cpow_nat_mul]

theorem two_rpow_four_thirds : (2 : ℝ) ^ (4 / 3 : ℝ) = 2 * cbrt2 := by
  rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one, cbrt2]

theorem two_rpow_five_thirds : (2 : ℝ) ^ (5 / 3 : ℝ) = 2 * cbrt2 ^ 2 := by
  rw [show (5 / 3 : ℝ) = 1 + (1 / 3) * (2 : ℕ) by norm_num, Real.rpow_add (by norm_num),
    Real.rpow_one, Real.rpow_mul (by norm_num), Real.rpow_natCast, cbrt2]

/-- `(Ai − iBi)(−2^{1/3}a) = 2e^{−πi/3} Ai(e^{−πi/3}2^{1/3}a)` (9.2.11). -/
theorem airy_H1_comb (a : ℂ) :
    airyAi (-(cbrt2 * a)) - I * airyBi (-(cbrt2 * a)) =
      2 * cexp (-(π * I / 3)) * airyAi (cexp (-(π * I / 3)) * (cbrt2 * a)) := by
  have h := dlmf_9_2_11_lower (-(cbrt2 * a))
  have hc : -(cbrt2 * a : ℂ) * cexp (2 * π * I / 3) = cexp (-(π * I / 3)) * (cbrt2 * a) := by
    rw [show -(π * I / 3) = 2 * π * I / 3 - π * I by ring, Complex.exp_sub, Complex.exp_pi_mul_I]
    field_simp
  have he : cexp (-(π * I / 3)) * cexp (π * I / 3) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [hc] at h
  linear_combination (-(cexp (-(π * I / 3)))) * h - (airyAi (-(cbrt2 * a)) -
    I * airyBi (-(cbrt2 * a))) * he

/-- `(Ai′ − iBi′)(−2^{1/3}a) = 2e^{πi/3} Ai′(e^{−πi/3}2^{1/3}a)` (9.2.11 differentiated). -/
theorem airy_H1_comb_deriv (a : ℂ) :
    airyAiD (-(cbrt2 * a)) - I * airyBiD (-(cbrt2 * a)) =
      2 * cexp (π * I / 3) * airyAiD (cexp (-(π * I / 3)) * (cbrt2 * a)) := by
  have h := dlmf_9_2_11_lower_deriv (-(cbrt2 * a))
  have hc : -(cbrt2 * a : ℂ) * cexp (2 * π * I / 3) = cexp (-(π * I / 3)) * (cbrt2 * a) := by
    rw [show -(π * I / 3) = 2 * π * I / 3 - π * I by ring, Complex.exp_sub, Complex.exp_pi_mul_I]
    field_simp
  have he : cexp (-(π * I / 3)) * cexp (π * I / 3) = 1 := by
    rw [← Complex.exp_add]; simp
  have he2 : cexp (-(π * I / 3)) * cexp (2 * π * I / 3) = cexp (π * I / 3) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hc] at h
  linear_combination (-(cexp (-(π * I / 3)))) * h - (airyAiD (-(cbrt2 * a)) -
    I * airyBiD (-(cbrt2 * a))) * he + 2 * airyAiD (cexp (-(π * I / 3)) * (cbrt2 * a)) * he2

/-- **DLMF 10.19.9 (`H⁽¹⁾`, `|ph ν| ≤ ½π − δ`)**:
`H⁽¹⁾_ν(ν + aν^{1/3}) = (2^{4/3}e^{−πi/3}/ν^{1/3}) Ai(e^{−πi/3}2^{1/3}a) ∑_{k<n} P_k(a)/ν^{2k/3}
  + (2^{5/3}e^{πi/3}/ν) Ai′(e^{−πi/3}2^{1/3}a) ∑_{k<n} Q_k(a)/ν^{2k/3} + O(|ν|^{−(2n+1)/3})`,
uniformly in the sector; `P_k = transPq k`, `Q_k = transQq k` (printed values: `transPq_vals`,
`transQq_vals`). -/
theorem dlmf_10_19_9_H1_sector {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (a : ℂ) (n : ℕ) :
    ∃ C R : ℝ, ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ →
      ‖hankelH1 ν (ν + a * ν ^ (1 / 3 : ℂ)) -
          (((2 : ℝ) ^ (4 / 3 : ℝ) : ℝ) * cexp (-(π * I / 3)) / ν ^ (1 / 3 : ℂ) *
              airyAi (cexp (-(π * I / 3)) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a) *
              ∑ k ∈ Finset.range n, tlEval (transPq k) a / ν ^ (2 * k / 3 : ℂ) +
            ((2 : ℝ) ^ (5 / 3 : ℝ) : ℝ) * cexp (π * I / 3) / ν *
              airyAiD (cexp (-(π * I / 3)) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a) *
              ∑ k ∈ Finset.range n, tlEval (transQq k) a / ν ^ (2 * k / 3 : ℂ))‖ ≤
        C * ‖ν‖ ^ (-(2 * n + 1 : ℝ) / 3) := by
  obtain ⟨C, R, h⟩ := transH1_airy hδ0 hδ a n
  refine ⟨C, R, fun ν hφ hR => ?_⟩
  have e := h ν hφ hR
  have hsum : ∀ q : ℕ → QPoly, ∑ k ∈ Finset.range n, tlEval (q k) a / ν ^ (2 * k / 3 : ℂ) =
      ∑ k ∈ Finset.range n, tlEval (q k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k := fun q =>
    Finset.sum_congr rfl fun k _ => by
      rw [cpow_two_mul_div_three, div_eq_mul_inv, ← pow_mul, inv_pow]
  have herr : ‖ν ^ (1 / 3 : ℂ)‖⁻¹ ^ (2 * n + 1) = ‖ν‖ ^ (-(2 * n + 1 : ℝ) / 3) := by
    rw [norm_cbrt, show (-(2 * n + 1 : ℝ) / 3) = (1 / 3) * (-((2 * n + 1 : ℕ) : ℝ)) by
      push_cast; ring, Real.rpow_mul (norm_nonneg _), Real.rpow_neg (by positivity),
      Real.rpow_natCast, inv_pow]
  rw [hsum, hsum, ← herr, two_rpow_four_thirds, two_rpow_five_thirds, ← cbrt2]
  rw [airy_H1_comb, airy_H1_comb_deriv, transX] at e
  convert e using 3
  push_cast
  ring

end Azurite.DLMF
