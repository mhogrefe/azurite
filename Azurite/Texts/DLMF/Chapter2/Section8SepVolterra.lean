/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter2.Section7LGVolterra
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# Volterra equations with a separable kernel

For the error terms of DLMF §2.8(iii) (Olver 1997b, Ch. 11): on an open interval `I = (a₁, a₂)`
let `K(x, v) = f₁(x)g₁(v) − f₂(x)g₂(v)` (`sepK`) with `|K(x, v)| ≤ P(x)Q(v)` for `v ≤ x`. The
Volterra equation

`ε(x) = ∫_{a₁}^{x} K(x, v) (q(v)ε(v) + r(v)) dv`

has a solution (`SepVolterra.exists_solution`) with
`|ε(x)| ≤ P(x) F(x) e^{Λ(x)}`, `F(x) = ∫_{a₁}^{x} Q|r|`, `Λ(x) = ∫_{a₁}^{x} PQ|q|`. When `f₁`, `f₂`
solve `f″ = p f`, `K(x, x) = 0` and `∂ₓK(x, x) = 1`, it solves `ε″ = (p + q)ε + r`, and
`ε′(x) = ∫_{a₁}^{x} ∂ₓK(x, v)(qε + r)(v) dv` obeys the same bound with `P′` for `P` when
`|∂ₓK(x, v)| ≤ P′(x)Q(v)`. `exists_solution_upper` is the mirror image, integrating from `a₂`.
-/

open Filter Topology Set MeasureTheory

namespace Azurite.DLMF

variable {I : Set ℝ}

/-- `K(x, v) = f₁(x)g₁(v) − f₂(x)g₂(v)`. -/
noncomputable def sepK (f₁ f₂ g₁ g₂ : ℝ → ℝ) (x v : ℝ) : ℝ := f₁ x * g₁ v - f₂ x * g₂ v

/-- `(T h)(x) = ∫_{a₁}^{x} K(x, v) h(v) dv`. -/
noncomputable def sepT (I : Set ℝ) (f₁ f₂ g₁ g₂ h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ v in I ∩ Iic x, sepK f₁ f₂ g₁ g₂ x v * h v

/-- Hypotheses for the separable Volterra equation. -/
structure SepVolterra (I : Set ℝ) (f₁ f₂ g₁ g₂ P Q q : ℝ → ℝ) : Prop where
  isOpen : IsOpen I
  ordConnected : I.OrdConnected
  nonempty : I.Nonempty
  f₁_cont : ContinuousOn f₁ I
  f₂_cont : ContinuousOn f₂ I
  g₁_cont : ContinuousOn g₁ I
  g₂_cont : ContinuousOn g₂ I
  P_cont : ContinuousOn P I
  Q_cont : ContinuousOn Q I
  q_cont : ContinuousOn q I
  P_nonneg : ∀ x ∈ I, 0 ≤ P x
  Q_nonneg : ∀ x ∈ I, 0 ≤ Q x
  kernel_le : ∀ x ∈ I, ∀ v ∈ I, v ≤ x → |sepK f₁ f₂ g₁ g₂ x v| ≤ P x * Q v
  g_le : ∀ x ∈ I, ∃ C, ∀ v ∈ I ∩ Iic x, |g₁ v| ≤ C * Q v ∧ |g₂ v| ≤ C * Q v
  w_int : ∀ x ∈ I, IntegrableOn (fun v => P v * Q v * |q v|) (I ∩ Iic x)

/-- The Picard iterates `ε₀ = T r`, `ε_{n+1} = T(q εₙ)`. -/
noncomputable def sepIter (I : Set ℝ) (f₁ f₂ g₁ g₂ q r : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => sepT I f₁ f₂ g₁ g₂ r
  | n + 1 => sepT I f₁ f₂ g₁ g₂ (fun v => q v * sepIter I f₁ f₂ g₁ g₂ q r n v)

namespace SepVolterra

variable {f₁ f₂ g₁ g₂ P Q q : ℝ → ℝ} (H : SepVolterra I f₁ f₂ g₁ g₂ P Q q)
include H

theorem measR (x : ℝ) : MeasurableSet (I ∩ Iic x) :=
  H.isOpen.measurableSet.inter measurableSet_Iic

theorem aesm {h : ℝ → ℝ} (hh : ContinuousOn h I) (x : ℝ) :
    AEStronglyMeasurable h (volume.restrict (I ∩ Iic x)) :=
  (hh.mono inter_subset_left).aestronglyMeasurable (H.measR x)

theorem w_cont : ContinuousOn (fun v => P v * Q v * |q v|) I :=
  (H.P_cont.mul H.Q_cont).mul H.q_cont.abs

/-- The weight `w = PQ|q|` as a `VolterraLG` datum (for `Λ = ∫ |w|`). -/
theorem wLG : VolterraLG I (fun v => P v * Q v * |q v|) (fun _ => 0) (fun _ => 0) where
  isOpen := H.isOpen
  ordConnected := H.ordConnected
  nonempty := H.nonempty
  q_cont := H.w_cont
  q_int := H.w_int
  ξ_deriv := fun _ _ => hasDerivAt_const _ _
  s_nonneg := fun _ _ => le_rfl

theorem abs_w {v : ℝ} (hv : v ∈ I) : |(P v * Q v * |q v|)| = P v * Q v * |q v| :=
  abs_of_nonneg (mul_nonneg (mul_nonneg (H.P_nonneg v hv) (H.Q_nonneg v hv)) (abs_nonneg _))

/-! ### The operator `T` -/

theorem gh_int {h : ℝ → ℝ} (hh : ContinuousOn h I) {x : ℝ} (hx : x ∈ I)
    (hint : IntegrableOn (fun v => Q v * |h v|) (I ∩ Iic x)) :
    IntegrableOn (fun v => g₁ v * h v) (I ∩ Iic x) ∧
      IntegrableOn (fun v => g₂ v * h v) (I ∩ Iic x) := by
  obtain ⟨C, hC⟩ := H.g_le x hx
  constructor
  · refine Integrable.mono' (hint.const_mul C) ((H.aesm H.g₁_cont x).mul (H.aesm hh x)) ?_
    refine (ae_restrict_iff' (H.measR x)).mpr (Eventually.of_forall fun v hv => ?_)
    rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC v hv).1 (abs_nonneg _)
  · refine Integrable.mono' (hint.const_mul C) ((H.aesm H.g₂_cont x).mul (H.aesm hh x)) ?_
    refine (ae_restrict_iff' (H.measR x)).mpr (Eventually.of_forall fun v hv => ?_)
    rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC v hv).2 (abs_nonneg _)

/-- `T h = a₁ ∫ g₁h − a₂ ∫ g₂h` (for any `a₁`, `a₂` in place of `f₁`, `f₂`). -/
theorem T_split (a₁ a₂ : ℝ → ℝ) {h : ℝ → ℝ} (hh : ContinuousOn h I) {x : ℝ} (hx : x ∈ I)
    (hint : IntegrableOn (fun v => Q v * |h v|) (I ∩ Iic x)) :
    sepT I a₁ a₂ g₁ g₂ h x =
      a₁ x * (∫ v in I ∩ Iic x, g₁ v * h v) - a₂ x * ∫ v in I ∩ Iic x, g₂ v * h v := by
  obtain ⟨i1, i2⟩ := H.gh_int hh hx hint
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (i1.const_mul _)
    (i2.const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [sepK]
  ring

theorem K_int (a₁ a₂ : ℝ → ℝ) {h : ℝ → ℝ} (hh : ContinuousOn h I) {x : ℝ} (hx : x ∈ I)
    (hint : IntegrableOn (fun v => Q v * |h v|) (I ∩ Iic x)) :
    IntegrableOn (fun v => sepK a₁ a₂ g₁ g₂ x v * h v) (I ∩ Iic x) := by
  obtain ⟨i1, i2⟩ := H.gh_int hh hx hint
  refine ((i1.const_mul (a₁ x)).sub (i2.const_mul (a₂ x))).congr ?_
  refine Eventually.of_forall fun v => ?_
  simp only [sepK, Pi.sub_apply]
  ring

/-- `|T h(x)| ≤ R ∫ Q|h|` when `|K(x, v)| ≤ R Q(v)`. -/
theorem T_le (a₁ a₂ : ℝ → ℝ) {h : ℝ → ℝ} (_hh : ContinuousOn h I) {x : ℝ} (_hx : x ∈ I)
    (hint : IntegrableOn (fun v => Q v * |h v|) (I ∩ Iic x)) {R : ℝ}
    (hK : ∀ v ∈ I ∩ Iic x, |sepK a₁ a₂ g₁ g₂ x v| ≤ R * Q v) :
    |sepT I a₁ a₂ g₁ g₂ h x| ≤ R * ∫ v in I ∩ Iic x, Q v * |h v| := by
  rw [sepT, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hint.const_mul R) ?_
  refine (ae_restrict_iff' (H.measR x)).mpr (Eventually.of_forall fun v hv => ?_)
  rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hK v hv) (abs_nonneg _)

theorem G_hasDerivAt {g h : ℝ → ℝ} (hg : ContinuousOn g I) (hh : ContinuousOn h I)
    (hint : ∀ y ∈ I, IntegrableOn (fun v => g v * h v) (I ∩ Iic y)) {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (fun y => ∫ v in I ∩ Iic y, g v * h v) (g x * h x) x :=
  hasDerivAt_setIntegral_Iic H.isOpen H.ordConnected (hg.mul hh) hint hx

theorem T_hasDerivAt {a₁ a₂ : ℝ → ℝ} {d₁ d₂ : ℝ} {h : ℝ → ℝ} (hh : ContinuousOn h I)
    (hint : ∀ y ∈ I, IntegrableOn (fun v => Q v * |h v|) (I ∩ Iic y)) {x : ℝ} (hx : x ∈ I)
    (ha₁ : HasDerivAt a₁ d₁ x) (ha₂ : HasDerivAt a₂ d₂ x) :
    HasDerivAt (sepT I a₁ a₂ g₁ g₂ h)
      (d₁ * (∫ v in I ∩ Iic x, g₁ v * h v) - d₂ * (∫ v in I ∩ Iic x, g₂ v * h v) +
        sepK a₁ a₂ g₁ g₂ x x * h x) x := by
  have h1 := H.G_hasDerivAt H.g₁_cont hh (fun y hy => (H.gh_int hh hy (hint y hy)).1) hx
  have h2 := H.G_hasDerivAt H.g₂_cont hh (fun y hy => (H.gh_int hh hy (hint y hy)).2) hx
  refine ((ha₁.mul h1).sub (ha₂.mul h2)).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · filter_upwards [H.isOpen.mem_nhds hx] with y hy using H.T_split a₁ a₂ hh hy (hint y hy)
  · simp only [sepK]
    ring

theorem T_cont {h : ℝ → ℝ} (hh : ContinuousOn h I)
    (hint : ∀ y ∈ I, IntegrableOn (fun v => Q v * |h v|) (I ∩ Iic y)) :
    ContinuousOn (sepT I f₁ f₂ g₁ g₂ h) I := by
  have c1 : ContinuousOn (fun y => ∫ v in I ∩ Iic y, g₁ v * h v) I := fun x hx =>
    (H.G_hasDerivAt H.g₁_cont hh (fun y hy => (H.gh_int hh hy (hint y hy)).1)
      hx).continuousAt.continuousWithinAt
  have c2 : ContinuousOn (fun y => ∫ v in I ∩ Iic y, g₂ v * h v) I := fun x hx =>
    (H.G_hasDerivAt H.g₂_cont hh (fun y hy => (H.gh_int hh hy (hint y hy)).2)
      hx).continuousAt.continuousWithinAt
  exact ((H.f₁_cont.mul c1).sub (H.f₂_cont.mul c2)).congr fun y hy =>
    H.T_split f₁ f₂ hh hy (hint y hy)

/-- Integrability of `Q|qe|` when `|e| ≤ cP`. -/
theorem qe_int {e : ℝ → ℝ} (he : ContinuousOn e I) {x : ℝ} (hx : x ∈ I) {c : ℝ}
    (hc : ∀ v ∈ I ∩ Iic x, |e v| ≤ P v * c) :
    IntegrableOn (fun v => Q v * |q v * e v|) (I ∩ Iic x) := by
  refine Integrable.mono' ((H.w_int x hx).mul_const c)
    ((H.aesm H.Q_cont x).mul ((H.aesm H.q_cont x).mul (H.aesm he x)).norm) ?_
  refine (ae_restrict_iff' (H.measR x)).mpr (Eventually.of_forall fun v hv => ?_)
  have hQ := H.Q_nonneg v hv.1
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hQ, abs_mul]
  calc Q v * (|q v| * |e v|) ≤ Q v * (|q v| * (P v * c)) := by gcongr; exact hc v hv
    _ = P v * Q v * |q v| * c := by ring

/-! ### Picard iteration -/

variable {r : ℝ → ℝ} (hr : ContinuousOn r I)
  (hri : ∀ x ∈ I, IntegrableOn (fun v => Q v * |r v|) (I ∩ Iic x))
include hr hri

omit hr in
theorem F_mono {v x : ℝ} (hx : x ∈ I) (hvx : v ≤ x) :
    ∫ t in I ∩ Iic v, Q t * |r t| ≤ ∫ t in I ∩ Iic x, Q t * |r t| :=
  setIntegral_mono_set (hri x hx)
    ((ae_restrict_iff' (H.measR x)).mpr (Eventually.of_forall fun t ht =>
      mul_nonneg (H.Q_nonneg t ht.1) (abs_nonneg _)))
    (show I ∩ Iic v ⊆ I ∩ Iic x from inter_subset_inter_right _ (Iic_subset_Iic.mpr hvx)).eventuallySubset

omit hr hri in
theorem F_nonneg (x : ℝ) : 0 ≤ ∫ t in I ∩ Iic x, Q t * |r t| :=
  setIntegral_nonneg (H.measR x) fun t ht => mul_nonneg (H.Q_nonneg t ht.1) (abs_nonneg _)

omit hr in
theorem FΛ_le {x : ℝ} (hx : x ∈ I) {v : ℝ} (hv : v ∈ I ∩ Iic x) (n : ℕ) :
    (∫ t in I ∩ Iic v, Q t * |r t|) *
        (volterraV I (fun v => P v * Q v * |q v|) v ^ n / n.factorial) ≤
      (∫ t in I ∩ Iic x, Q t * |r t|) *
        (volterraV I (fun v => P v * Q v * |q v|) x ^ n / n.factorial) :=
  mul_le_mul (H.F_mono hri hx hv.2)
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (H.wLG.V_nonneg v) (H.wLG.V_mono hx hv.2) n)
      (Nat.cast_nonneg _))
    (div_nonneg (pow_nonneg (H.wLG.V_nonneg v) _) (Nat.cast_nonneg _)) (H.F_nonneg _)

theorem iter_bound (n : ℕ) :
    ContinuousOn (sepIter I f₁ f₂ g₁ g₂ q r n) I ∧ ∀ x ∈ I,
      |sepIter I f₁ f₂ g₁ g₂ q r n x| ≤
        P x * ((∫ t in I ∩ Iic x, Q t * |r t|) *
          (volterraV I (fun v => P v * Q v * |q v|) x ^ n / n.factorial)) := by
  set F := fun x => ∫ t in I ∩ Iic x, Q t * |r t| with hF
  set Λ := volterraV I (fun v => P v * Q v * |q v|) with hΛ
  have W := H.wLG
  induction n with
  | zero =>
    refine ⟨H.T_cont hr hri, fun x hx => ?_⟩
    have := H.T_le f₁ f₂ hr hx (hri x hx) fun v hv => H.kernel_le x hx v hv.1 hv.2
    simpa [sepIter] using this
  | succ n ih =>
    obtain ⟨hc, hb⟩ := ih
    have hbx : ∀ x ∈ I, ∀ v ∈ I ∩ Iic x,
        |sepIter I f₁ f₂ g₁ g₂ q r n v| ≤ P v * (F x * (Λ x ^ n / n.factorial)) :=
      fun x hx v hv => (hb v hv.1).trans
        (mul_le_mul_of_nonneg_left (H.FΛ_le hri hx hv n) (H.P_nonneg v hv.1))
    have hint : ∀ x ∈ I, IntegrableOn
        (fun v => Q v * |q v * sepIter I f₁ f₂ g₁ g₂ q r n v|) (I ∩ Iic x) :=
      fun x hx => H.qe_int hc hx (hbx x hx)
    refine ⟨H.T_cont (H.q_cont.mul hc) hint, fun x hx => ?_⟩
    have h1 := H.T_le f₁ f₂ (H.q_cont.mul hc) hx (hint x hx)
      fun v hv => H.kernel_le x hx v hv.1 hv.2
    -- `∫ |w| Λ^n/n! = Λ^{n+1}/(n+1)!`
    have hΦ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => F x * (t ^ (n + 1) / ((n + 1).factorial : ℝ)))
        (F x * (t ^ n / (n.factorial : ℝ))) t := by
      intro t
      refine (((hasDerivAt_pow (n + 1) t).div_const _).const_mul _).congr_deriv ?_
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    obtain ⟨hi, heq⟩ := W.integral_abs_mul_comp_V hΦ (by fun_prop)
    have key := heq x hx
    simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, zero_div, mul_zero, sub_zero] at key
    have h2 : ∫ v in I ∩ Iic x, Q v * |q v * sepIter I f₁ f₂ g₁ g₂ q r n v| ≤
        ∫ v in I ∩ Iic x, |(P v * Q v * |q v|)| * (F x * (Λ v ^ n / n.factorial)) := by
      refine setIntegral_mono_on (hint x hx) (hi x hx) (H.measR x) fun v hv => ?_
      rw [H.abs_w hv.1, abs_mul]
      have hQ := H.Q_nonneg v hv.1
      have := hb v hv.1
      calc Q v * (|q v| * |sepIter I f₁ f₂ g₁ g₂ q r n v|)
          ≤ Q v * (|q v| * (P v * (F v * (Λ v ^ n / n.factorial)))) := by gcongr
        _ ≤ Q v * (|q v| * (P v * (F x * (Λ v ^ n / n.factorial)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (H.F_mono hri hx hv.2)
              (div_nonneg (pow_nonneg (W.V_nonneg v) _) (Nat.cast_nonneg _)))
            (H.P_nonneg v hv.1)) (abs_nonneg _)) hQ
        _ = P v * Q v * |q v| * (F x * (Λ v ^ n / n.factorial)) := by ring
    rw [key] at h2
    show |sepT I f₁ f₂ g₁ g₂ (fun v => q v * sepIter I f₁ f₂ g₁ g₂ q r n v) x| ≤ _
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (H.P_nonneg x hx))

theorem iter_summable {x : ℝ} (hx : x ∈ I) :
    Summable fun n => |sepIter I f₁ f₂ g₁ g₂ q r n x| :=
  ((Real.summable_pow_div_factorial (volterraV I (fun v => P v * Q v * |q v|) x)).mul_left
    _ |>.mul_left (P x)).of_nonneg_of_le (fun _ => abs_nonneg _)
    fun n => (H.iter_bound hr hri n).2 x hx

omit hr hri in
/-- The solution `ε = ∑ εₙ`. -/
noncomputable def sol (_ : SepVolterra I f₁ f₂ g₁ g₂ P Q q) (r : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' n, sepIter I f₁ f₂ g₁ g₂ q r n x

theorem abs_sol_le {x : ℝ} (hx : x ∈ I) :
    |H.sol r x| ≤ P x * ((∫ t in I ∩ Iic x, Q t * |r t|) *
      Real.exp (volterraV I (fun v => P v * Q v * |q v|) x)) := by
  have hs := H.iter_summable hr hri hx
  have hsum := Real.summable_pow_div_factorial (volterraV I (fun v => P v * Q v * |q v|) x)
  have h2 := norm_tsum_le_tsum_norm (f := fun n => sepIter I f₁ f₂ g₁ g₂ q r n x)
    (by simpa only [Real.norm_eq_abs] using hs)
  rw [Real.norm_eq_abs] at h2
  refine h2.trans ?_
  rw [← tsum_pow_div_factorial, ← tsum_mul_left, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun n => by rw [Real.norm_eq_abs]; exact (H.iter_bound hr hri n).2 x hx)
    (by simpa only [Real.norm_eq_abs] using hs) ((hsum.mul_left _).mul_left _)

theorem sol_le_of_le {x : ℝ} (hx : x ∈ I) {v : ℝ} (hv : v ∈ I ∩ Iic x) :
    |H.sol r v| ≤ P v * ((∫ t in I ∩ Iic x, Q t * |r t|) *
      Real.exp (volterraV I (fun v => P v * Q v * |q v|) x)) :=
  (H.abs_sol_le hr hri hv.1).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (H.F_mono hri hx hv.2) (Real.exp_le_exp.mpr (H.wLG.V_mono hx hv.2))
      (Real.exp_pos _).le (H.F_nonneg _)) (H.P_nonneg v hv.1))

theorem sol_cont : ContinuousOn (H.sol r) I := by
  intro x hx
  obtain ⟨a, ha, hax⟩ := exists_lt_mem H.isOpen hx
  obtain ⟨b, hb, hxb⟩ := exists_gt_mem H.isOpen hx
  have hab : Icc a b ⊆ I := H.ordConnected.out ha hb
  obtain ⟨Pm, hPm⟩ := isCompact_Icc.exists_bound_of_continuousOn (H.P_cont.mono hab)
  have hc : ContinuousOn (H.sol r) (Ioo a b) :=
    continuousOn_tsum (fun n => (H.iter_bound hr hri n).1.mono (Ioo_subset_Icc_self.trans hab))
      (((Real.summable_pow_div_factorial (volterraV I (fun v => P v * Q v * |q v|) b)).mul_left
        (∫ t in I ∩ Iic b, Q t * |r t|)).mul_left Pm) fun n y hy => by
        have hyI := hab (Ioo_subset_Icc_self hy)
        rw [Real.norm_eq_abs]
        refine ((H.iter_bound hr hri n).2 y hyI).trans ?_
        have hP := hPm y (Ioo_subset_Icc_self hy)
        rw [Real.norm_eq_abs, abs_of_nonneg (H.P_nonneg y hyI)] at hP
        exact mul_le_mul hP (H.FΛ_le hri hb ⟨hyI, hy.2.le⟩ n)
          (mul_nonneg (H.F_nonneg _) (div_nonneg (pow_nonneg (H.wLG.V_nonneg _) _)
            (Nat.cast_nonneg _))) ((H.P_nonneg y hyI).trans hP)
  exact (hc.continuousAt (Ioo_mem_nhds hax hxb)).continuousWithinAt

theorem qsol_int {x : ℝ} (hx : x ∈ I) :
    IntegrableOn (fun v => Q v * |q v * H.sol r v|) (I ∩ Iic x) :=
  H.qe_int (H.sol_cont hr hri) hx fun _ hv => H.sol_le_of_le hr hri hx hv

/-- `h = qε + r`. -/
theorem h_int {x : ℝ} (hx : x ∈ I) :
    IntegrableOn (fun v => Q v * |q v * H.sol r v + r v|) (I ∩ Iic x) := by
  refine Integrable.mono' ((H.qsol_int hr hri hx).add (hri x hx))
    ((H.aesm H.Q_cont x).mul ((H.aesm H.q_cont x).mul (H.aesm (H.sol_cont hr hri) x) |>.add
      (H.aesm hr x)).norm) ?_
  refine (ae_restrict_iff' (H.measR x)).mpr (Eventually.of_forall fun v hv => ?_)
  have hQ := H.Q_nonneg v hv.1
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hQ]
  show Q v * |_| ≤ Q v * |q v * H.sol r v| + Q v * |r v|
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hQ

/-- **The Volterra equation** `ε = T(qε + r)`. -/
theorem sol_eq {x : ℝ} (hx : x ∈ I) :
    H.sol r x = sepT I f₁ f₂ g₁ g₂ (fun v => q v * H.sol r v + r v) x := by
  set Λ := volterraV I (fun v => P v * Q v * |q v|) with hΛ
  set Fx := ∫ t in I ∩ Iic x, Q t * |r t| with hFx
  have hs := (H.iter_summable hr hri hx).of_abs
  have hF : ∀ n, IntegrableOn
      (fun v => sepK f₁ f₂ g₁ g₂ x v * (q v * sepIter I f₁ f₂ g₁ g₂ q r n v)) (I ∩ Iic x) :=
    fun n => H.K_int f₁ f₂ (H.q_cont.mul (H.iter_bound hr hri n).1) hx
      (H.qe_int (H.iter_bound hr hri n).1 hx (c := Fx * (Λ x ^ n / n.factorial))
        fun v hv => (H.iter_bound hr hri n).2 v hv.1 |>.trans
          (mul_le_mul_of_nonneg_left (H.FΛ_le hri hx hv n) (H.P_nonneg v hv.1)))
  have hFs : Summable fun n => ∫ v in I ∩ Iic x,
      ‖sepK f₁ f₂ g₁ g₂ x v * (q v * sepIter I f₁ f₂ g₁ g₂ q r n v)‖ := by
    refine (((Real.summable_pow_div_factorial (Λ x)).mul_left Fx).mul_left (P x * Λ x)).of_nonneg_of_le
      (fun n => integral_nonneg fun _ => norm_nonneg _) fun n => ?_
    calc ∫ v in I ∩ Iic x, ‖sepK f₁ f₂ g₁ g₂ x v * (q v * sepIter I f₁ f₂ g₁ g₂ q r n v)‖
        ≤ ∫ v in I ∩ Iic x, P x * (|(P v * Q v * |q v|)| * (Fx * (Λ x ^ n / n.factorial))) := by
          refine setIntegral_mono_on (hF n).norm
            (((H.w_int x hx).abs.mul_const _).const_mul _) (H.measR x) fun v hv => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, H.abs_w hv.1]
          have hb := (H.iter_bound hr hri n).2 v hv.1
          have hK := H.kernel_le x hx v hv.1 hv.2
          have hQ := H.Q_nonneg v hv.1
          have hP := H.P_nonneg v hv.1
          calc |sepK f₁ f₂ g₁ g₂ x v| * (|q v| * |sepIter I f₁ f₂ g₁ g₂ q r n v|)
              ≤ (P x * Q v) * (|q v| * (P v * (Fx * (Λ x ^ n / n.factorial)))) :=
                mul_le_mul hK (mul_le_mul_of_nonneg_left
                  (hb.trans (mul_le_mul_of_nonneg_left (H.FΛ_le hri hx hv n) hP)) (abs_nonneg _))
                  (by positivity) (mul_nonneg (H.P_nonneg x hx) hQ)
            _ = P x * (P v * Q v * |q v| * (Fx * (Λ x ^ n / n.factorial))) := by ring
      _ = P x * Λ x * (Fx * (Λ x ^ n / n.factorial)) := by
          rw [integral_const_mul, integral_mul_const, hΛ, volterraV]; ring
  simp only [sol]
  rw [hs.tsum_eq_zero_add]
  simp only [sepIter, sepT]
  rw [integral_tsum_of_summable_integral_norm hF hFs]
  have e : ∀ v, ∑' n, sepK f₁ f₂ g₁ g₂ x v * (q v * sepIter I f₁ f₂ g₁ g₂ q r n v) =
      sepK f₁ f₂ g₁ g₂ x v * (q v * ∑' n, sepIter I f₁ f₂ g₁ g₂ q r n v) := fun v => by
    rw [tsum_mul_left, tsum_mul_left]
  simp only [e]
  have h2 : IntegrableOn (fun v => sepK f₁ f₂ g₁ g₂ x v * (q v * ∑' n, sepIter I f₁ f₂ g₁ g₂ q r n v))
      (I ∩ Iic x) := H.K_int f₁ f₂ (h := fun v => q v * H.sol r v)
    (H.q_cont.mul (H.sol_cont hr hri)) hx (H.qsol_int hr hri hx)
  rw [← integral_add (H.K_int f₁ f₂ hr hx (hri x hx)) h2]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  ring

theorem integral_Qh_le {x : ℝ} (hx : x ∈ I) :
    ∫ v in I ∩ Iic x, Q v * |q v * H.sol r v + r v| ≤
      (∫ t in I ∩ Iic x, Q t * |r t|) * Real.exp (volterraV I (fun v => P v * Q v * |q v|) x) := by
  set Λ := volterraV I (fun v => P v * Q v * |q v|) with hΛ
  set Fx := ∫ t in I ∩ Iic x, Q t * |r t| with hFx
  have hΦ : ∀ t : ℝ, HasDerivAt (fun t => Fx * Real.exp t) (Fx * Real.exp t) t :=
    fun t => (Real.hasDerivAt_exp t).const_mul Fx
  obtain ⟨hi, heq⟩ := H.wLG.integral_abs_mul_comp_V hΦ (by fun_prop)
  have key := heq x hx
  rw [Real.exp_zero, mul_one] at key
  calc ∫ v in I ∩ Iic x, Q v * |q v * H.sol r v + r v|
      ≤ ∫ v in I ∩ Iic x, (|(P v * Q v * |q v|)| * (Fx * Real.exp (Λ v)) + Q v * |r v|) := by
        refine setIntegral_mono_on (H.h_int hr hri hx) ((hi x hx).add (hri x hx)) (H.measR x)
          fun v hv => ?_
        have hQ := H.Q_nonneg v hv.1
        rw [H.abs_w hv.1]
        have hb := H.abs_sol_le hr hri hv.1
        calc Q v * |q v * H.sol r v + r v| ≤ Q v * (|q v| * |H.sol r v| + |r v|) := by
              rw [← abs_mul]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hQ
          _ ≤ Q v * (|q v| * (P v * (Fx * Real.exp (Λ v))) + |r v|) := by
              gcongr
              refine hb.trans (mul_le_mul_of_nonneg_left ?_ (H.P_nonneg v hv.1))
              exact mul_le_mul_of_nonneg_right (H.F_mono hri hx hv.2) (Real.exp_pos _).le
          _ = P v * Q v * |q v| * (Fx * Real.exp (Λ v)) + Q v * |r v| := by ring
    _ = Fx * Real.exp (Λ x) := by
        rw [integral_add (hi x hx) (hri x hx), key]; ring

/-- **Solution of the separable Volterra equation** with its ODE and bounds. -/
theorem exists_solution {f₁' f₂' p P' : ℝ → ℝ}
    (hf₁ : ∀ x ∈ I, HasDerivAt f₁ (f₁' x) x) (hf₂ : ∀ x ∈ I, HasDerivAt f₂ (f₂' x) x)
    (hf₁' : ∀ x ∈ I, HasDerivAt f₁' (p x * f₁ x) x)
    (hf₂' : ∀ x ∈ I, HasDerivAt f₂' (p x * f₂ x) x)
    (hdiag : ∀ x ∈ I, sepK f₁ f₂ g₁ g₂ x x = 0) (hW : ∀ x ∈ I, sepK f₁' f₂' g₁ g₂ x x = 1)
    (hK' : ∀ x ∈ I, ∀ v ∈ I, v ≤ x → |sepK f₁' f₂' g₁ g₂ x v| ≤ P' x * Q v)
    (hP' : ∀ x ∈ I, 0 ≤ P' x) :
    ∃ ε ε' : ℝ → ℝ, ∀ x ∈ I, HasDerivAt ε (ε' x) x ∧
      HasDerivAt ε' ((p x + q x) * ε x + r x) x ∧
      |ε x| ≤ P x * ((∫ v in I ∩ Iic x, Q v * |r v|) *
        Real.exp (∫ v in I ∩ Iic x, P v * Q v * |q v|)) ∧
      |ε' x| ≤ P' x * ((∫ v in I ∩ Iic x, Q v * |r v|) *
        Real.exp (∫ v in I ∩ Iic x, P v * Q v * |q v|)) := by
  set h := fun v => q v * H.sol r v + r v with hh_def
  have hh : ContinuousOn h I := (H.q_cont.mul (H.sol_cont hr hri)).add hr
  have hint : ∀ y ∈ I, IntegrableOn (fun v => Q v * |h v|) (I ∩ Iic y) :=
    fun y hy => H.h_int hr hri hy
  have hΛ : ∀ x ∈ I, volterraV I (fun v => P v * Q v * |q v|) x =
      ∫ v in I ∩ Iic x, P v * Q v * |q v| := fun x _ =>
    setIntegral_congr_fun (H.measR x) fun v hv => H.abs_w hv.1
  refine ⟨H.sol r, sepT I f₁' f₂' g₁ g₂ h, fun x hx => ⟨?_, ?_, ?_, ?_⟩⟩
  · have hd := H.T_hasDerivAt hh hint hx (hf₁ x hx) (hf₂ x hx)
    rw [hdiag x hx, zero_mul, add_zero, ← H.T_split f₁' f₂' hh hx (hint x hx)] at hd
    exact hd.congr_of_eventuallyEq (by
      filter_upwards [H.isOpen.mem_nhds hx] with y hy using H.sol_eq hr hri hy)
  · have hd := H.T_hasDerivAt hh hint hx (hf₁' x hx) (hf₂' x hx)
    rw [hW x hx, one_mul] at hd
    have e := H.sol_eq hr hri hx
    rw [H.T_split f₁ f₂ hh hx (hint x hx)] at e
    have hx' : h x = q x * H.sol r x + r x := rfl
    refine hd.congr_deriv ?_
    linear_combination (-(p x)) * e + hx'
  · rw [← hΛ x hx]; exact H.abs_sol_le hr hri hx
  · rw [← hΛ x hx]
    refine (H.T_le f₁' f₂' hh hx (hint x hx) fun v hv => hK' x hx v hv.1 hv.2).trans ?_
    exact mul_le_mul_of_nonneg_left (H.integral_Qh_le hr hri hx) (hP' x hx)

end SepVolterra

/-! ### The mirror image: integrating from the upper end -/

theorem neg_preimage_inter_Iic (I : Set ℝ) (x : ℝ) :
    (Neg.neg ⁻¹' I) ∩ Iic (-x) = Neg.neg ⁻¹' (I ∩ Ici x) := by
  ext t; simp

theorem setIntegral_neg_Iic (I : Set ℝ) (F : ℝ → ℝ) (x : ℝ) :
    ∫ t in (Neg.neg ⁻¹' I) ∩ Iic (-x), F (-t) = ∫ v in I ∩ Ici x, F v := by
  rw [neg_preimage_inter_Iic]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    measurableEmbedding_neg F _

theorem integrableOn_neg_Iic {I : Set ℝ} {F : ℝ → ℝ} {x : ℝ} (h : IntegrableOn F (I ∩ Ici x)) :
    IntegrableOn (fun t => F (-t)) ((Neg.neg ⁻¹' I) ∩ Iic (-x)) := by
  rw [neg_preimage_inter_Iic]
  exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    measurableEmbedding_neg).2 h

theorem hasDerivAt_comp_neg' {f : ℝ → ℝ} {a x : ℝ} (h : HasDerivAt f a (-x)) :
    HasDerivAt (fun t => f (-t)) (-a) x := by
  have := h.comp x (hasDerivAt_neg x)
  simp only [mul_neg, mul_one] at this
  exact this

theorem sepK_neg (f₁ f₂ g₁ g₂ : ℝ → ℝ) (t s : ℝ) :
    sepK (fun t => f₁ (-t)) (fun t => f₂ (-t)) (fun t => g₁ (-t)) (fun t => g₂ (-t)) t s =
      sepK f₁ f₂ g₁ g₂ (-t) (-s) := rfl

/-- **The separable Volterra equation from the upper end**:
`ε(x) = ∫_{x}^{a₂} K(x, v)(qε + r)(v) dv`; here `∂ₓK(x, x) = −1`. -/
theorem sepVolterra_upper {I : Set ℝ} {f₁ f₂ g₁ g₂ P Q q r f₁' f₂' p P' : ℝ → ℝ}
    (hI : IsOpen I) (hIc : I.OrdConnected) (hne : I.Nonempty)
    (hf₁c : ContinuousOn f₁ I) (hf₂c : ContinuousOn f₂ I) (hg₁c : ContinuousOn g₁ I)
    (hg₂c : ContinuousOn g₂ I) (hPc : ContinuousOn P I) (hQc : ContinuousOn Q I)
    (hqc : ContinuousOn q I) (hrc : ContinuousOn r I)
    (hP : ∀ x ∈ I, 0 ≤ P x) (hQ : ∀ x ∈ I, 0 ≤ Q x)
    (hK : ∀ x ∈ I, ∀ v ∈ I, x ≤ v → |sepK f₁ f₂ g₁ g₂ x v| ≤ P x * Q v)
    (hg : ∀ x ∈ I, ∃ C, ∀ v ∈ I ∩ Ici x, |g₁ v| ≤ C * Q v ∧ |g₂ v| ≤ C * Q v)
    (hw : ∀ x ∈ I, IntegrableOn (fun v => P v * Q v * |q v|) (I ∩ Ici x))
    (hri : ∀ x ∈ I, IntegrableOn (fun v => Q v * |r v|) (I ∩ Ici x))
    (hf₁ : ∀ x ∈ I, HasDerivAt f₁ (f₁' x) x) (hf₂ : ∀ x ∈ I, HasDerivAt f₂ (f₂' x) x)
    (hf₁' : ∀ x ∈ I, HasDerivAt f₁' (p x * f₁ x) x)
    (hf₂' : ∀ x ∈ I, HasDerivAt f₂' (p x * f₂ x) x)
    (hdiag : ∀ x ∈ I, sepK f₁ f₂ g₁ g₂ x x = 0) (hW : ∀ x ∈ I, sepK f₁' f₂' g₁ g₂ x x = -1)
    (hK' : ∀ x ∈ I, ∀ v ∈ I, x ≤ v → |sepK f₁' f₂' g₁ g₂ x v| ≤ P' x * Q v)
    (hP' : ∀ x ∈ I, 0 ≤ P' x) :
    ∃ ε ε' : ℝ → ℝ, ∀ x ∈ I, HasDerivAt ε (ε' x) x ∧
      HasDerivAt ε' ((p x + q x) * ε x + r x) x ∧
      |ε x| ≤ P x * ((∫ v in I ∩ Ici x, Q v * |r v|) *
        Real.exp (∫ v in I ∩ Ici x, P v * Q v * |q v|)) ∧
      |ε' x| ≤ P' x * ((∫ v in I ∩ Ici x, Q v * |r v|) *
        Real.exp (∫ v in I ∩ Ici x, P v * Q v * |q v|)) := by
  set J := Neg.neg ⁻¹' I with hJ
  have mJ : ∀ {t : ℝ}, t ∈ J ↔ -t ∈ I := Iff.rfl
  have hmaps : MapsTo (fun t : ℝ => -t) J I := fun t ht => ht
  have cn : ∀ {F : ℝ → ℝ}, ContinuousOn F I → ContinuousOn (fun t => F (-t)) J :=
    fun hF => hF.comp continuous_neg.continuousOn hmaps
  have H : SepVolterra J (fun t => f₁ (-t)) (fun t => f₂ (-t)) (fun t => g₁ (-t))
      (fun t => g₂ (-t)) (fun t => P (-t)) (fun t => Q (-t)) (fun t => q (-t)) := {
    isOpen := hI.preimage continuous_neg,
    ordConnected := ⟨fun a ha b hb t ht => hIc.out hb ha ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩⟩,
    nonempty := by obtain ⟨x, hx⟩ := hne; exact ⟨-x, by simpa [mJ] using hx⟩,
    f₁_cont := cn hf₁c,
    f₂_cont := cn hf₂c,
    g₁_cont := cn hg₁c,
    g₂_cont := cn hg₂c,
    P_cont := cn hPc,
    Q_cont := cn hQc,
    q_cont := cn hqc,
    P_nonneg := fun t ht => hP _ ht,
    Q_nonneg := fun t ht => hQ _ ht,
    kernel_le := fun t ht s hs hst => hK _ ht _ hs (neg_le_neg hst),
    g_le := fun t ht => by
      obtain ⟨C, hC⟩ := hg _ ht
      exact ⟨C, fun s hs => hC _ ⟨hs.1, neg_le_neg hs.2⟩⟩,
    w_int := fun t ht => by
      have := integrableOn_neg_Iic (hw _ ht)
      rwa [neg_neg] at this }
  have hri' : ∀ t ∈ J, IntegrableOn (fun s => Q (-s) * |r (-s)|) (J ∩ Iic t) := fun t ht => by
    have := integrableOn_neg_Iic (hri _ ht)
    rwa [neg_neg] at this
  obtain ⟨e, e', he⟩ := H.exists_solution (cn hrc) hri' (f₁' := fun t => -f₁' (-t))
    (f₂' := fun t => -f₂' (-t)) (p := fun t => p (-t)) (P' := fun t => P' (-t))
    (fun t ht => hasDerivAt_comp_neg' (hf₁ _ ht)) (fun t ht => hasDerivAt_comp_neg' (hf₂ _ ht))
    (fun t ht => (hasDerivAt_comp_neg' (hf₁' _ ht)).neg.congr_deriv (by ring))
    (fun t ht => (hasDerivAt_comp_neg' (hf₂' _ ht)).neg.congr_deriv (by ring))
    (fun t ht => hdiag _ ht)
    (fun t ht => by
      have := hW _ ht
      simp only [sepK] at this ⊢
      linarith)
    (fun t ht s hs hst => by
      have := hK' _ ht _ hs (neg_le_neg hst)
      simp only [sepK] at this ⊢
      rw [show -f₁' (-t) * g₁ (-s) - -f₂' (-t) * g₂ (-s) =
        -(f₁' (-t) * g₁ (-s) - f₂' (-t) * g₂ (-s)) by ring, abs_neg]
      exact this)
    (fun t ht => hP' _ ht)
  refine ⟨fun x => e (-x), fun x => -e' (-x), fun x hx => ?_⟩
  have hxJ : -x ∈ J := by simpa [mJ] using hx
  obtain ⟨h1, h2, h3, h4⟩ := he (-x) hxJ
  simp only [neg_neg] at h2 h3 h4
  rw [setIntegral_neg_Iic I (fun v => Q v * |r v|) x,
    setIntegral_neg_Iic I (fun v => P v * Q v * |q v|) x] at h3 h4
  refine ⟨?_, ?_, h3, ?_⟩
  · have := hasDerivAt_comp_neg' (x := x) (by simpa only [neg_neg] using h1)
    simpa only [neg_neg] using this
  · have := (hasDerivAt_comp_neg' (x := x) (by simpa only [neg_neg] using h2)).fun_neg
    simpa only [neg_neg] using this
  · rwa [abs_neg]

end Azurite.DLMF
