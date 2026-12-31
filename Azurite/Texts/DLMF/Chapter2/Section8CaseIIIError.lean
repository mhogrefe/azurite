/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter2.Section8BesselEnv
public import Azurite.Texts.DLMF.Chapter2.Section8CaseIIError
public import Azurite.Texts.DLMF.Chapter2.Section8EnvVolterra
public import Azurite.Texts.DLMF.Chapter10.Section28

@[expose] public section

/-!
# DLMF §2.8(iv): Case III, simple pole: the solutions and their error terms (2.8.25–2.8.30, 2.8.35–2.8.36)

`W″ = (u²/(4ξ) + (ν² − 1)/(4ξ²) + ψ(ξ)/ξ)W` (2.8.24), `ν ≥ 0`, `ψ ∈ C^∞` on `I = (α₁, α₂) ∋ 0`, `A_s`, `B_s` as in 2.8.27, 2.8.28,
2.8.31 (`caseIIIA`, `caseIIIB`, any constants of integration), `𝒱(|ξ|^{1/2}B₀)`, `𝒱(|ξ|^{1/2}B_{n−1}) < ∞` on the side considered.
For `n ≥ 1` there is `C` such that for every `u ≥ 1` there are `C^∞` solutions with the stated expansions, uniformly in `ξ`:

* `ξ > 0`: `W_{n,1}` with `I_ν` (`dlmf_2_8_25`), `W_{n,2}` with `K_ν` (`dlmf_2_8_26`);
* `ξ < 0`: `W_{n,3}` with `J_ν` (`dlmf_2_8_29_35`), `W_{n,4}` with `Y_ν` (`dlmf_2_8_30_36`), both in the form with the `O`-terms in the
  coefficients and in the form with the envelopes 2.8.33, 2.8.34.

The expansions are differentiable: the error of the differentiated expansion is `O(u^{1−2n})` times `caseIIIEnvD`, the corresponding
envelope of the derivatives.

Proof (Olver 1997b, Ch. 12): the formal expansion leaves one residual term (`CaseIIIData.dlmf_2_8_25_formal`); the error solves a
Volterra equation (`Section8EnvVolterra`), from `0` for `W_{n,1}`, `W_{n,3}`, from the other end for `W_{n,2}`, `W_{n,4}`. The bounds needed
are `tI_ν(t)K_ν(t) ≤ 1` (from the Wronskian and `K_ν ≤ K_{ν+1}`) and `t env J_ν(t) env Y_ν(t) ≤ L`.
-/

open Filter Topology Set MeasureTheory
open scoped ContDiff

namespace Azurite.DLMF

variable {S I : Set ℝ}

/-! ### Case III pairs -/

/-- `a′` for a Case III pair. -/
noncomputable def pairD (ν u : ℝ) (a b : ℝ → ℝ) (x : ℝ) : ℝ := (ν + 1) / (2 * x) * a x + u / (2 * x) * b x

/-- The first member of a Case III pair solves 2.8.24 with `ψ = 0`. -/
theorem IsCaseIIIPair.hasDerivAt_pairD {ν u : ℝ} {a b : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0) (h : IsCaseIIIPair ν u a b x) :
    HasDerivAt a (pairD ν u a b x) x ∧
    HasDerivAt (pairD ν u a b) ((u ^ 2 / (4 * x) + (ν ^ 2 - 1) / (4 * x ^ 2)) * a x) x := by
  refine ⟨h.1, ?_⟩
  have hinv : ∀ k : ℝ, HasDerivAt (fun y : ℝ => k / (2 * y)) (-(k / (2 * x ^ 2))) x := fun k => by
    have := ((hasDerivAt_id x).const_mul (2 : ℝ)).inv (mul_ne_zero two_ne_zero hx) |>.const_mul k
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    · simp only [id]; field_simp
    · simp [div_eq_mul_inv]
  refine (((hinv (ν + 1)).mul h.1).add ((hinv u).mul h.2)).congr_deriv ?_
  field_simp
  ring

/-- `|ξ|^{1/2}B` has the derivative `±(½B + ξB′)/|ξ|^{1/2}`. -/
theorem integrableOn_of_variation' (hS : IsOpen S) {Bf Bf' g : ℝ → ℝ} (hB : ∀ v ∈ S, HasDerivAt Bf (Bf' v) v)
    (hode : ∀ v ∈ S, v * Bf' v + Bf v / 2 = g v) (h : IntegrableOn (deriv fun v => Real.sqrt |v| * Bf v) S) :
    IntegrableOn (fun v => |g v| / Real.sqrt |v|) S := by
  have := integrableOn_of_variation hS (g := fun v => 2 * g v) hB (fun v hv => by rw [← hode v hv]; ring) h
  refine (this.div_const 2).congr (Eventually.of_forall fun v => ?_)
  simp only [abs_mul, abs_two]; ring

/-- `env` for the derivatives: `|a′| + |ã′|e/ẽ`. -/
noncomputable def caseIIIEnvD (f g ef eg : ℝ → ℝ) (x : ℝ) : ℝ := |deriv f x| + |deriv g x| * (ef x / eg x)

/-- `a∑A_s/u^{2s} + b∑B_s/u^{2s+1}`. -/
noncomputable def caseIIIForm (a b : ℝ → ℝ) (A B : ℕ → ℝ → ℝ) (u : ℝ) (n : ℕ) (x : ℝ) : ℝ := a x * sumA A u n x + b x * sumB3 B u n x

/-- Existence of a solution of 2.8.24 with an error bound, for a pair `(a, b)` with companion `(ã, b̃)` and envelopes `e`, `ẽ`, on an
interval `S ∌ 0`. -/
theorem CaseIIIData.exists_solution {ψ : ℝ → ℝ} {ν : ℝ} {A A' A'' B B' B'' : ℕ → ℝ → ℝ} {n : ℕ}
    (D : CaseIIIData S ψ ν A A' A'' B B' B'' n) (hn : 1 ≤ n) (hS : IsOpen S) (hSc : S.OrdConnected) (hne : S.Nonempty) (h0 : (0 : ℝ) ∉ S)
    (hψ : ContinuousOn ψ S) (hA'' : ContinuousOn (A'' (n - 1)) S)
    (hV0 : IntegrableOn (fun v => |ψ v| / Real.sqrt |v|) S)
    (hVn : IntegrableOn (fun v => |ψ v * A (n - 1) v - (ν + 1) * A' (n - 1) v - v * A'' (n - 1) v| / Real.sqrt |v|) S)
    {w L : ℝ} (hw0 : w ≠ 0) (hL : 0 ≤ L) :
    ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u → ∀ a b a₂ b₂ e e₂ : ℝ → ℝ, (∀ x ∈ S, IsCaseIIIPair ν u a b x) → (∀ x ∈ S, IsCaseIIIPair ν u a₂ b₂ x) →
      (∀ x ∈ S, u / (2 * x) * (b x * a₂ x - b₂ x * a x) = w) → (∀ x ∈ S, |a x| ≤ e x) → (∀ x ∈ S, |a₂ x| ≤ e₂ x) →
      (∀ x ∈ S, 0 < e x) → (∀ x ∈ S, 0 < e₂ x) → ContinuousOn e S → ContinuousOn e₂ S →
      (∀ x ∈ S, e x * e₂ x ≤ L * Real.sqrt |x| / u) →
      ((∀ v ∈ S, ∀ x ∈ S, v ≤ x → e v * e₂ x ≤ e₂ v * e x) ∨ ∀ v ∈ S, ∀ x ∈ S, x ≤ v → e v * e₂ x ≤ e₂ v * e x) →
      ∃ W W' : ℝ → ℝ, ∀ x ∈ S, HasDerivAt W (W' x) x ∧
        HasDerivAt W' ((u ^ 2 / (4 * x) + (ν ^ 2 - 1) / (4 * x ^ 2) + ψ x / x) * W x) x ∧
        |W x - caseIIIForm a b A B u n x| ≤ C / u ^ (2 * n - 1) * e x ∧
        |W' x - deriv (caseIIIForm a b A B u n) x| ≤ C / u ^ (2 * n - 1) * caseIIIEnvD a a₂ e e₂ x := by
  set Rt := fun v => ψ v * A (n - 1) v - (ν + 1) * A' (n - 1) v - v * A'' (n - 1) v with hRt
  set V₀ := ∫ v in S, |ψ v| / Real.sqrt |v|
  set Vn := ∫ v in S, |Rt v| / Real.sqrt |v|
  have hV₀ : 0 ≤ V₀ := integral_nonneg fun v => div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hVn' : 0 ≤ Vn := integral_nonneg fun v => div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hAc : ContinuousOn (A (n - 1)) S := fun x hx => (D.A_deriv (n - 1) (by omega) x hx).continuousAt.continuousWithinAt
  have hAc' : ContinuousOn (A' (n - 1)) S := fun x hx => (D.A'_deriv (n - 1) (by omega) x hx).continuousAt.continuousWithinAt
  have hx0 : ∀ x ∈ S, x ≠ 0 := fun x hx h => h0 (h ▸ hx)
  have hRc : ContinuousOn Rt S := ((hψ.mul hAc).sub (continuousOn_const.mul hAc')).sub (continuousOn_id.mul hA'')
  have hw' : 0 < |w| := abs_pos.2 hw0
  refine ⟨2 / |w| * (L * Vn * Real.exp (2 / |w| * (L * V₀))), fun u hu a b a₂ b₂ e e₂ hab hab₂ hW hea hea₂ he he₂ hec hec₂ hprod hr => ?_⟩
  have hu0 : 0 < u := by linarith
  have hc : 0 < u ^ (2 * (n - 1)) := pow_pos hu0 _
  have hcu : u ^ (2 * (n - 1)) * u = u ^ (2 * n - 1) := by rw [← pow_succ]; congr 1; omega
  have hp : 0 < u ^ (2 * n - 1) := pow_pos hu0 _
  -- the two weights
  have hwt (h : ℝ → ℝ) (x : ℝ) (hx : x ∈ S) : e x * e₂ x * |h x / x| ≤ L / u * (|h x| / Real.sqrt |x|) := by
    have h1 : 0 < |x| := abs_pos.2 (hx0 x hx)
    have h2 : 0 < Real.sqrt |x| := Real.sqrt_pos.2 h1
    have h3 : Real.sqrt |x| * Real.sqrt |x| = |x| := Real.mul_self_sqrt h1.le
    calc e x * e₂ x * |h x / x| ≤ L * Real.sqrt |x| / u * |h x / x| := by gcongr; exact hprod x hx
      _ = L / u * (|h x| / Real.sqrt |x|) := by
        rw [abs_div]
        nth_rw 2 [← h3]
        field_simp
  have hf := fun x hx => (hab x hx).hasDerivAt_pairD (hx0 x hx)
  have hg := fun x hx => (hab₂ x hx).hasDerivAt_pairD (hx0 x hx)
  have hwr : ∀ x ∈ S, pairD ν u a b x * a₂ x - pairD ν u a₂ b₂ x * a x = w := fun x hx => by
    rw [← hW x hx]; simp only [pairD]; ring
  have hq : ContinuousOn (fun x => ψ x / x) S := hψ.div continuousOn_id hx0
  have hs : ContinuousOn (fun x => Rt x / u ^ (2 * (n - 1)) / x) S := (hRc.div_const _).div continuousOn_id hx0
  have hsol : ∃ ε ε' : ℝ → ℝ, ∀ x ∈ S, HasDerivAt ε (ε' x) x ∧
      HasDerivAt ε' ((u ^ 2 / (4 * x) + (ν ^ 2 - 1) / (4 * x ^ 2) + ψ x / x) * ε x + a x * (Rt x / u ^ (2 * (n - 1)) / x)) x ∧
      |ε x| ≤ 2 / |w| * e x * (L * Vn / u ^ (2 * n - 1) * Real.exp (2 / |w| * (L * V₀))) ∧
      |ε' x| ≤ 1 / |w| * (|pairD ν u a b x| + |pairD ν u a₂ b₂ x| * (e x / e₂ x)) *
        (L * Vn / u ^ (2 * n - 1) * Real.exp (2 / |w| * (L * V₀))) := by
    have hm₀ : IntegrableOn (fun v => L / u * (|ψ v| / Real.sqrt |v|)) S := hV0.const_mul _
    have hm₁ : IntegrableOn (fun v => L / u ^ (2 * n - 1) * (|Rt v| / Real.sqrt |v|)) S := hVn.const_mul _
    have hΛ₀ : ∫ v in S, L / u * (|ψ v| / Real.sqrt |v|) ≤ L * V₀ := by
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_right (div_le_self hL hu) hV₀
    have hΛ₁ : ∫ v in S, L / u ^ (2 * n - 1) * (|Rt v| / Real.sqrt |v|) ≤ L * Vn / u ^ (2 * n - 1) := by
      rw [integral_const_mul]; exact le_of_eq (by simp only [Vn]; ring)
    have hm₁' : ∀ x ∈ S, e x * e₂ x * |Rt x / u ^ (2 * (n - 1)) / x| ≤ L / u ^ (2 * n - 1) * (|Rt x| / Real.sqrt |x|) := fun x hx => by
      refine (hwt (fun x => Rt x / u ^ (2 * (n - 1))) x hx).trans (le_of_eq ?_)
      rw [abs_div, abs_of_pos hc, ← hcu]; field_simp
    rcases hr with hr | hr
    · exact env_volterra_lower hS hSc hne (fun x hx => (hf x hx).1) (fun x hx => (hf x hx).2) (fun x hx => (hg x hx).1)
        (fun x hx => (hg x hx).2) hw0 hwr hea hea₂ he he₂ hec hec₂ hq hs hm₀ (hwt ψ) hΛ₀ hm₁ hm₁' hΛ₁ hr
    · exact env_volterra_upper hS hSc hne (fun x hx => (hf x hx).1) (fun x hx => (hf x hx).2) (fun x hx => (hg x hx).1)
        (fun x hx => (hg x hx).2) hw0 hwr hea hea₂ he he₂ hec hec₂ hq hs hm₀ (hwt ψ) hΛ₀ hm₁ hm₁' hΛ₁ hr
  obtain ⟨ε, ε', hε⟩ := hsol
  refine ⟨fun x => caseIIIForm a b A B u n x + ε x, fun x => (a x * (sumA A' u n x + (ν + 1) / (2 * x) * sumA A u n x +
      u / 2 * sumB3 B u n x) + b x * (sumB3 B' u n x + u / (2 * x) * sumA A u n x + (1 - ν) / (2 * x) * sumB3 B u n x)) + ε' x,
    fun x hx => ?_⟩
  obtain ⟨f1, f2⟩ := D.dlmf_2_8_25_formal hn hu0 hx (hx0 x hx) (hab x hx)
  obtain ⟨h1, h2, h3, h4⟩ := hε x hx
  have hxx := hx0 x hx
  refine ⟨f1.add h1, (f2.add h2).congr_deriv ?_, ?_, ?_⟩
  · simp only [caseIIIForm, Rt]; field_simp; ring
  · rw [add_sub_cancel_left]; exact h3.trans_eq (by ring)
  · rw [show deriv (caseIIIForm a b A B u n) x = _ from f1.deriv, add_sub_cancel_left, caseIIIEnvD, (hf x hx).1.deriv, (hg x hx).1.deriv]
    refine h4.trans ?_
    have hE : 0 ≤ |pairD ν u a b x| + |pairD ν u a₂ b₂ x| * (e x / e₂ x) := by
      have := he x hx
      have := he₂ x hx
      positivity
    calc _ ≤ 2 / |w| * (|pairD ν u a b x| + |pairD ν u a₂ b₂ x| * (e x / e₂ x)) *
          (L * Vn / u ^ (2 * n - 1) * Real.exp (2 / |w| * (L * V₀))) := by gcongr; norm_num
      _ = _ := by ring

/-! ### The coefficients on one side of the pole -/

/-- `caseIIIA`, `caseIIIB` satisfy `CaseIIIData` on `S ⊆ I`, with the integrability required in `exists_solution`. -/
theorem CaseIIIData.of_caseIII (hI : IsOpen I) (hIc : I.OrdConnected) (h0 : (0 : ℝ) ∈ I) {ψ : ℝ → ℝ} (ν : ℝ) {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    (hψ : ContDiffOn ℝ ∞ ψ I) (c : ℕ → ℝ) (n : ℕ) (hS : IsOpen S) (hSI : S ⊆ I)
    (hV0 : IntegrableOn (deriv fun v => Real.sqrt |v| * caseIIIB ψ ν x₀ c 0 v) S)
    (hVn : IntegrableOn (deriv fun v => Real.sqrt |v| * caseIIIB ψ ν x₀ c (n - 1) v) S) :
    CaseIIIData S ψ ν (caseIIIA ψ ν x₀ c) (fun s => deriv (caseIIIA ψ ν x₀ c s)) (fun s => deriv (deriv (caseIIIA ψ ν x₀ c s)))
      (caseIIIB ψ ν x₀ c) (fun s => deriv (caseIIIB ψ ν x₀ c s)) (fun s => deriv (deriv (caseIIIB ψ ν x₀ c s))) n ∧
    ContinuousOn (deriv (deriv (caseIIIA ψ ν x₀ c (n - 1)))) S ∧
    IntegrableOn (fun v => |ψ v| / Real.sqrt |v|) S ∧
    IntegrableOn (fun v => |ψ v * caseIIIA ψ ν x₀ c (n - 1) v - (ν + 1) * deriv (caseIIIA ψ ν x₀ c (n - 1)) v -
      v * deriv (deriv (caseIIIA ψ ν x₀ c (n - 1))) v| / Real.sqrt |v|) S := by
  have H := fun s => dlmf_2_8_28 hI hIc h0 ν hx₀ hψ c s
  have dA := fun s => (H s).1.deriv_of_isOpen hI (m := ∞) (by simp)
  have dB := fun s => (H s).2.1.deriv_of_isOpen hI (m := ∞) (by simp)
  refine ⟨⟨fun _ => rfl, fun s _ x hx => hasDerivAt_of_contDiffOn hI (H s).1 (hSI hx),
    fun s _ x hx => hasDerivAt_of_contDiffOn hI (dA s) (hSI hx), fun s _ x hx => hasDerivAt_of_contDiffOn hI (H s).2.1 (hSI hx),
    fun s _ x hx => hasDerivAt_of_contDiffOn hI (dB s) (hSI hx), fun s _ x hx => (H s).2.2.1 x (hSI hx),
    fun s _ x hx => (H s).2.2.2 x (hSI hx)⟩, ((dA (n - 1)).deriv_of_isOpen hI (m := ∞) (by simp)).continuousOn.mono hSI, ?_, ?_⟩
  · refine integrableOn_of_variation' hS (fun v hv => hasDerivAt_of_contDiffOn hI (H 0).2.1 (hSI hv)) (fun v hv => ?_) hV0
    rw [(H 0).2.2.1 v (hSI hv)]
    simp [caseIIIA]
  · exact integrableOn_of_variation' hS (fun v hv => hasDerivAt_of_contDiffOn hI (H (n - 1)).2.1 (hSI hv))
      (fun v hv => (H (n - 1)).2.2.1 v (hSI hv)) hVn

/-! ### `ξ > 0` -/

theorem hasDerivAt_besselKr_pair (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (besselKr ν) (-besselKr (ν + 1) t + ν / t * besselKr ν t) t ∧
    HasDerivAt (fun t => -besselKr (ν + 1) t) (besselKr ν t - (ν + 1) / t * -besselKr (ν + 1) t) t := by
  have hre (μ : ℝ) : HasDerivAt (besselKr μ) (deriv (besselK μ) t).re t :=
    hasDerivAt_re_comp (hasDerivAt_besselK (μ : ℂ) (z := (t : ℂ)) (by simpa using ht)).differentiableAt.hasDerivAt
  have hs : (t : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.2 ht
  have e1 : (deriv (besselK ν) t).re = -besselKr (ν + 1) t + ν / t * besselKr ν t := by
    rw [besselK_deriv_add _ hs, show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; rfl, ← besselKr_eq _ ht, ← besselKr_eq _ ht]
    norm_cast
  have h1 := (hre ν).congr_deriv e1
  refine ⟨h1, ?_⟩
  -- `K_{ν+1}′ = −K_ν − ((ν+1)/t)K_{ν+1}`, from `K_ν′ = −½(K_{ν−1} + K_{ν+1})` at `ν + 1`
  have a := (hasDerivAt_besselKr ν ht).unique h1
  have b := hasDerivAt_besselKr (ν + 1) ht
  have c := (hasDerivAt_besselKr (ν + 1) ht).unique ((hre (ν + 1)).congr_deriv (show (deriv (besselK ((ν + 1 : ℝ) : ℂ)) t).re =
    -besselKr (ν + 1 + 1) t + (ν + 1) / t * besselKr (ν + 1) t by
      rw [besselK_deriv_add _ hs, show ((ν + 1 : ℝ) : ℂ) + 1 = ((ν + 1 + 1 : ℝ) : ℂ) by push_cast; rfl, ← besselKr_eq _ ht,
        ← besselKr_eq _ ht]
      norm_cast))
  rw [add_sub_cancel_right] at b c
  exact b.neg.congr_deriv (by linarith)

theorem besselIr_mul_besselKr (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    besselIr ν t * besselKr (ν + 1) t + besselIr (ν + 1) t * besselKr ν t = 1 / t := by
  have h := dlmf_10_28_2_cross (ν : ℂ) (z := (t : ℂ)) (Complex.ofReal_ne_zero.2 ht.ne')
  rw [show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; rfl, ← besselKr_eq _ ht, ← besselKr_eq _ ht, ← besselIr_eq _ ht,
    ← besselIr_eq _ ht] at h
  exact_mod_cast h

/-- `I_ν(t)K_ν(t) ≤ 1/t`. -/
theorem besselIr_mul_besselKr_le {ν : ℝ} (hν : 0 ≤ ν) {t : ℝ} (ht : 0 < t) : besselIr ν t * besselKr ν t ≤ 1 / t := by
  have h1 := besselIr_pos (ν := ν) (by linarith) ht
  have h2 := besselIr_pos (ν := ν + 1) (by linarith) ht
  have h3 := besselKr_pos ν ht
  have h4 := (besselKr_lt_order hν (lt_add_one ν) ht).le
  rw [← besselIr_mul_besselKr ν ht]
  nlinarith [mul_pos h2 h3, mul_le_mul_of_nonneg_left h4 h1.le]

/-- `ξ^{1/2}F(uξ^{1/2})`. -/
noncomputable def posA (u : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ := Real.sqrt x * F (u * Real.sqrt x)

/-- `ξF(uξ^{1/2})`. -/
noncomputable def posB (u : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ := x * F (u * Real.sqrt x)

/-- What is needed of `I_ν`, `K_ν`. -/
theorem posPair_facts {ν : ℝ} (hν : 0 ≤ ν) {u : ℝ} (hu : 0 < u) {x : ℝ} (hx : 0 < x) :
    IsCaseIIIPair ν u (posA u (besselIr ν)) (posB u (besselIr (ν + 1))) x ∧
    IsCaseIIIPair ν u (posA u (besselKr ν)) (posB u fun t => -besselKr (ν + 1) t) x ∧
    u / (2 * x) * (posB u (besselIr (ν + 1)) x * posA u (besselKr ν) x -
      posB u (fun t => -besselKr (ν + 1) t) x * posA u (besselIr ν) x) = 1 / 2 ∧
    0 < posA u (besselIr ν) x ∧ 0 < posA u (besselKr ν) x ∧
    posA u (besselIr ν) x * posA u (besselKr ν) x ≤ 1 * Real.sqrt |x| / u := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have ht : 0 < u * Real.sqrt x := mul_pos hu hs
  have hI := besselIr_pos (ν := ν) (by linarith) ht
  have hK := besselKr_pos ν ht
  refine ⟨besselPair_pos hu (fun t ht => (hasDerivAt_besselIr ν ht).1) (fun t ht => (hasDerivAt_besselIr ν ht).2) hx,
    besselPair_pos hu (fun t ht => (hasDerivAt_besselKr_pair ν ht).1) (fun t ht => (hasDerivAt_besselKr_pair ν ht).2) hx, ?_,
    mul_pos hs hI, mul_pos hs hK, ?_⟩
  · have h := besselIr_mul_besselKr ν ht
    simp only [posA, posB]
    rw [eq_div_iff ht.ne'] at h
    have hx' := hx.ne'
    field_simp
    linear_combination h
  · have h := besselIr_mul_besselKr_le hν ht
    rw [le_div_iff₀ ht] at h
    simp only [posA]
    rw [abs_of_pos hx, le_div_iff₀ hu]
    nlinarith [mul_le_mul_of_nonneg_left h hs.le]

theorem posPair_mono {ν : ℝ} (hν : 0 ≤ ν) {u : ℝ} (hu : 0 < u) {v x : ℝ} (hv : 0 < v) (hvx : v ≤ x) :
    posA u (besselIr ν) v * posA u (besselKr ν) x ≤ posA u (besselKr ν) v * posA u (besselIr ν) x := by
  have hx := hv.trans_le hvx
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have htv := mul_pos hu hsv
  have htx := mul_pos hu hsx
  have hle : u * Real.sqrt v ≤ u * Real.sqrt x := by gcongr
  have h1 := (besselIr_strictMonoOn hν).monotoneOn (mem_Ioi.2 htv) (mem_Ioi.2 htx) hle
  have h2 := (besselKr_strictAntiOn ν).antitoneOn (mem_Ioi.2 htv) (mem_Ioi.2 htx) hle
  have h3 := besselKr_pos ν htx
  have h4 := besselIr_pos (ν := ν) (by linarith) htx
  simp only [posA]
  calc _ = Real.sqrt v * Real.sqrt x * (besselIr ν (u * Real.sqrt v) * besselKr ν (u * Real.sqrt x)) := by ring
    _ ≤ Real.sqrt v * Real.sqrt x * (besselIr ν (u * Real.sqrt x) * besselKr ν (u * Real.sqrt v)) := by gcongr
    _ = _ := by ring

theorem contDiffOn_caseIII_coeff {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ ∞ ψ S) (h0 : (0 : ℝ) ∉ S) (u ν : ℝ) :
    ContDiffOn ℝ ∞ (fun x => u ^ 2 / (4 * x) + (ν ^ 2 - 1) / (4 * x ^ 2) + ψ x / x) S := by
  have hx0 : ∀ x ∈ S, x ≠ 0 := fun x hx h => h0 (h ▸ hx)
  refine ((contDiffOn_const.div (contDiffOn_const.mul contDiffOn_id) fun x hx => mul_ne_zero four_ne_zero (hx0 x hx)).add
    (contDiffOn_const.div (contDiffOn_const.mul (contDiffOn_id.pow 2)) fun x hx =>
      mul_ne_zero four_ne_zero (pow_ne_zero 2 (hx0 x hx)))).add (hψ.div contDiffOn_id hx0)

/-- From `W, W′` to a `C^∞` function. -/
theorem smooth_of_solution (hS : IsOpen S) {W W' g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g S)
    (h : ∀ x ∈ S, HasDerivAt W (W' x) x ∧ HasDerivAt W' (g x * W x) x) :
    ContDiffOn ℝ ∞ W S ∧ ∀ x ∈ S, deriv W x = W' x ∧ deriv (deriv W) x = g x * W x := by
  refine ⟨contDiffOn_of_ode hS hg (fun x hx => (h x hx).1) fun x hx => (h x hx).2, fun x hx => ⟨(h x hx).1.deriv, ?_⟩⟩
  have hev : deriv W =ᶠ[𝓝 x] W' := by filter_upwards [hS.mem_nhds hx] with y hy using (h y hy).1.deriv
  exact hev.deriv_eq.trans (h x hx).2.deriv

theorem side_pos (hI : IsOpen I) (hIc : I.OrdConnected) (h0 : (0 : ℝ) ∈ I) :
    IsOpen (I ∩ Ioi 0) ∧ (I ∩ Ioi 0).OrdConnected ∧ (I ∩ Ioi 0).Nonempty ∧ (0 : ℝ) ∉ I ∩ Ioi 0 := by
  refine ⟨hI.inter isOpen_Ioi, hIc.inter ordConnected_Ioi, ?_, fun h => lt_irrefl _ h.2⟩
  have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ I := nhdsWithin_le_nhds (hI.mem_nhds h0)
  have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨x, hx⟩ := (h1.and h2).exists
  exact ⟨x, hx⟩

theorem side_neg (hI : IsOpen I) (hIc : I.OrdConnected) (h0 : (0 : ℝ) ∈ I) :
    IsOpen (I ∩ Iio 0) ∧ (I ∩ Iio 0).OrdConnected ∧ (I ∩ Iio 0).Nonempty ∧ (0 : ℝ) ∉ I ∩ Iio 0 := by
  refine ⟨hI.inter isOpen_Iio, hIc.inter ordConnected_Iio, ?_, fun h => lt_irrefl _ h.2⟩
  have h1 : ∀ᶠ x in 𝓝[<] (0 : ℝ), x ∈ I := nhdsWithin_le_nhds (hI.mem_nhds h0)
  have h2 : ∀ᶠ x in 𝓝[<] (0 : ℝ), x ∈ Iio (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨x, hx⟩ := (h1.and h2).exists
  exact ⟨x, hx⟩

section

variable (hI : IsOpen I) (hIc : I.OrdConnected) (h0 : (0 : ℝ) ∈ I) {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ ∞ ψ I) {ν : ℝ} (hν : 0 ≤ ν)
  {x₀ : ℝ} (hx₀ : x₀ ∈ I) (c : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
include hI hIc h0 hψ hν hx₀ hn

/-- **DLMF 2.8.25**: `W_{n,1} = ξ^{1/2}I_ν(uξ^{1/2})∑_{s<n}A_s/u^{2s} + ξI_{ν+1}(uξ^{1/2})∑_{s<n−1}B_s/u^{2s+1} + ξ^{1/2}I_ν(uξ^{1/2})O(u^{1−2n})`,
uniformly on `(0, α₂)`, and differentiated. -/
theorem dlmf_2_8_25 (hV0 : IntegrableOn (deriv fun v => √|v| * caseIIIB ψ ν x₀ c 0 v) (I ∩ Ioi 0))
    (hVn : IntegrableOn (deriv fun v => √|v| * caseIIIB ψ ν x₀ c (n - 1) v) (I ∩ Ioi 0)) :
    ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u → ∃ W : ℝ → ℝ, ContDiffOn ℝ ∞ W (I ∩ Ioi 0) ∧ ∀ x ∈ I ∩ Ioi 0,
      deriv (deriv W) x = (u ^ 2 / (4 * x) + (ν ^ 2 - 1) / (4 * x ^ 2) + ψ x / x) * W x ∧
      |W x - (√x * besselIr ν (u * √x) * sumA (caseIIIA ψ ν x₀ c) u n x + x * besselIr (ν + 1) (u * √x) * sumB3 (caseIIIB ψ ν x₀ c) u n x)| ≤
        C / u ^ (2 * n - 1) * (√x * besselIr ν (u * √x)) ∧
      |deriv W x - deriv (fun x => √x * besselIr ν (u * √x) * sumA (caseIIIA ψ ν x₀ c) u n x + x * besselIr (ν + 1) (u * √x) * sumB3 (caseIIIB ψ ν x₀ c) u n x) x| ≤
        C / u ^ (2 * n - 1) * caseIIIEnvD (posA u (besselIr ν)) (posA u (besselKr ν)) (posA u (besselIr ν)) (posA u (besselKr ν)) x := by
  obtain ⟨o, oc, on, o0⟩ := side_pos hI hIc h0
  obtain ⟨D, k1, k2, k3⟩ := CaseIIIData.of_caseIII hI hIc h0 ν hx₀ hψ c n o inter_subset_left hV0 hVn
  have hψS := hψ.mono (inter_subset_left (t := Ioi (0 : ℝ)))
  obtain ⟨C, hC⟩ := D.exists_solution hn o oc on o0 hψS.continuousOn k1 k2 k3 (w := 1 / 2) (L := 1) (by norm_num) zero_le_one
  refine ⟨C, fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  have hF := fun x (hx : x ∈ I ∩ Ioi 0) => posPair_facts hν hu0 (mem_Ioi.1 hx.2)
  have hca : ContinuousOn (posA u (besselIr ν)) (I ∩ Ioi 0) := fun x hx => (hF x hx).1.1.continuousAt.continuousWithinAt
  have hca₂ : ContinuousOn (posA u (besselKr ν)) (I ∩ Ioi 0) := fun x hx => (hF x hx).2.1.1.continuousAt.continuousWithinAt
  obtain ⟨W, W', hW⟩ := hC u hu _ _ _ _ (posA u (besselIr ν)) (posA u (besselKr ν)) (fun x hx => (hF x hx).1) (fun x hx => (hF x hx).2.1)
    (fun x hx => (hF x hx).2.2.1) (fun x hx => (abs_of_pos (hF x hx).2.2.2.1).le) (fun x hx => (abs_of_pos (hF x hx).2.2.2.2.1).le)
    (fun x hx => (hF x hx).2.2.2.1) (fun x hx => (hF x hx).2.2.2.2.1) hca hca₂ (fun x hx => (hF x hx).2.2.2.2.2)
    (.inl fun v hv x _ h => posPair_mono hν hu0 hv.2 h)
  obtain ⟨s1, s2⟩ := smooth_of_solution o (contDiffOn_caseIII_coeff hψS o0 u ν) fun x hx => ⟨(hW x hx).1, (hW x hx).2.1⟩
  have hform : caseIIIForm (posA u (besselIr ν)) (posB u (besselIr (ν + 1))) (caseIIIA ψ ν x₀ c) (caseIIIB ψ ν x₀ c) u n =
      fun x => √x * besselIr ν (u * √x) * sumA (caseIIIA ψ ν x₀ c) u n x + x * besselIr (ν + 1) (u * √x) * sumB3 (caseIIIB ψ ν x₀ c) u n x := funext fun x => by
    simp only [caseIIIForm, posA, posB]
  refine ⟨W, s1, fun x hx => ⟨(s2 x hx).2, ?_, ?_⟩⟩
  · have := (hW x hx).2.2.1
    rwa [hform] at this
  · have := (hW x hx).2.2.2
    rwa [hform, ← (s2 x hx).1] at this

/-- **DLMF 2.8.26**: `W_{n,2} = ξ^{1/2}K_ν(uξ^{1/2})∑_{s<n}A_s/u^{2s} − ξK_{ν+1}(uξ^{1/2})∑_{s<n−1}B_s/u^{2s+1} + ξ^{1/2}K_ν(uξ^{1/2})O(u^{1−2n})`,
uniformly on `(0, α₂)`, and differentiated. -/
theorem dlmf_2_8_26 (hV0 : IntegrableOn (deriv fun v => √|v| * caseIIIB ψ ν x₀ c 0 v) (I ∩ Ioi 0))
    (hVn : IntegrableOn (deriv fun v => √|v| * caseIIIB ψ ν x₀ c (n - 1) v) (I ∩ Ioi 0)) :
    ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u → ∃ W : ℝ → ℝ, ContDiffOn ℝ ∞ W (I ∩ Ioi 0) ∧ ∀ x ∈ I ∩ Ioi 0,
      deriv (deriv W) x = (u ^ 2 / (4 * x) + (ν ^ 2 - 1) / (4 * x ^ 2) + ψ x / x) * W x ∧
      |W x - (√x * besselKr ν (u * √x) * sumA (caseIIIA ψ ν x₀ c) u n x - x * besselKr (ν + 1) (u * √x) * sumB3 (caseIIIB ψ ν x₀ c) u n x)| ≤
        C / u ^ (2 * n - 1) * (√x * besselKr ν (u * √x)) ∧
      |deriv W x - deriv (fun x => √x * besselKr ν (u * √x) * sumA (caseIIIA ψ ν x₀ c) u n x - x * besselKr (ν + 1) (u * √x) * sumB3 (caseIIIB ψ ν x₀ c) u n x) x| ≤
        C / u ^ (2 * n - 1) * caseIIIEnvD (posA u (besselKr ν)) (posA u (besselIr ν)) (posA u (besselKr ν)) (posA u (besselIr ν)) x := by
  obtain ⟨o, oc, on, o0⟩ := side_pos hI hIc h0
  obtain ⟨D, k1, k2, k3⟩ := CaseIIIData.of_caseIII hI hIc h0 ν hx₀ hψ c n o inter_subset_left hV0 hVn
  have hψS := hψ.mono (inter_subset_left (t := Ioi (0 : ℝ)))
  obtain ⟨C, hC⟩ := D.exists_solution hn o oc on o0 hψS.continuousOn k1 k2 k3 (w := -(1 / 2)) (L := 1) (by norm_num) zero_le_one
  refine ⟨C, fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  have hF := fun x (hx : x ∈ I ∩ Ioi 0) => posPair_facts hν hu0 (mem_Ioi.1 hx.2)
  have hca : ContinuousOn (posA u (besselKr ν)) (I ∩ Ioi 0) := fun x hx => (hF x hx).2.1.1.continuousAt.continuousWithinAt
  have hca₂ : ContinuousOn (posA u (besselIr ν)) (I ∩ Ioi 0) := fun x hx => (hF x hx).1.1.continuousAt.continuousWithinAt
  obtain ⟨W, W', hW⟩ := hC u hu _ _ _ _ (posA u (besselKr ν)) (posA u (besselIr ν)) (fun x hx => (hF x hx).2.1) (fun x hx => (hF x hx).1)
    (fun x hx => by rw [← (hF x hx).2.2.1]; ring) (fun x hx => (abs_of_pos (hF x hx).2.2.2.2.1).le)
    (fun x hx => (abs_of_pos (hF x hx).2.2.2.1).le) (fun x hx => (hF x hx).2.2.2.2.1) (fun x hx => (hF x hx).2.2.2.1) hca hca₂
    (fun x hx => by rw [mul_comm]; exact (hF x hx).2.2.2.2.2)
    (.inr fun v _ x hx h => by have := posPair_mono hν hu0 hx.2 h; linarith)
  obtain ⟨s1, s2⟩ := smooth_of_solution o (contDiffOn_caseIII_coeff hψS o0 u ν) fun x hx => ⟨(hW x hx).1, (hW x hx).2.1⟩
  have hform : caseIIIForm (posA u (besselKr ν)) (posB u (fun t => -besselKr (ν + 1) t)) (caseIIIA ψ ν x₀ c) (caseIIIB ψ ν x₀ c) u n =
      fun x => √x * besselKr ν (u * √x) * sumA (caseIIIA ψ ν x₀ c) u n x - x * besselKr (ν + 1) (u * √x) * sumB3 (caseIIIB ψ ν x₀ c) u n x := funext fun x => by
    simp only [caseIIIForm, posA, posB]; ring
  refine ⟨W, s1, fun x hx => ⟨(s2 x hx).2, ?_, ?_⟩⟩
  · have := (hW x hx).2.2.1
    rwa [hform] at this
  · have := (hW x hx).2.2.2
    rwa [hform, ← (s2 x hx).1] at this

end

/-! ### `ξ < 0` -/

/-- `|ξ|^{1/2}F(u|ξ|^{1/2})`, `ξ < 0`. -/
noncomputable def negA (u : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ := Real.sqrt (-x) * F (u * Real.sqrt (-x))

/-- `ξF(u|ξ|^{1/2}) = −|ξ|F(u|ξ|^{1/2})`, `ξ < 0`. -/
noncomputable def negB (u : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ := x * F (u * Real.sqrt (-x))

/-- What is needed of `J_ν`, `Y_ν`. -/
theorem negPair_facts {ν : ℝ} (hν : 0 ≤ ν) {u : ℝ} (hu : 0 < u) {x : ℝ} (hx : x < 0) :
    IsCaseIIIPair ν u (negA u (besselJr ν)) (negB u (besselJr (ν + 1))) x ∧
    IsCaseIIIPair ν u (negA u (besselYr ν)) (negB u (besselYr (ν + 1))) x ∧
    u / (2 * x) * (negB u (besselJr (ν + 1)) x * negA u (besselYr ν) x - negB u (besselYr (ν + 1)) x * negA u (besselJr ν) x) =
      1 / Real.pi ∧
    |negA u (besselJr ν) x| ≤ negA u (eJ ν) x ∧ |negA u (besselYr ν) x| ≤ negA u (eY ν) x ∧
    0 < negA u (eJ ν) x ∧ 0 < negA u (eY ν) x := by
  have hx' : 0 < -x := by linarith
  have hs : 0 < Real.sqrt (-x) := Real.sqrt_pos.2 hx'
  have ht : 0 < u * Real.sqrt (-x) := mul_pos hu hs
  have h1 (t : ℝ) (ht : 0 < t) := hasDerivAt_cylR ν 0 ht
  have h2 (t : ℝ) (ht : 0 < t) := hasDerivAt_cylR_succ ν 0 ht
  have h3 (t : ℝ) (ht : 0 < t) := hasDerivAt_cylR ν (1 / 2) ht
  have h4 (t : ℝ) (ht : 0 < t) := hasDerivAt_cylR_succ ν (1 / 2) ht
  simp only [show ∀ μ, cylR μ 0 = besselJr μ from fun μ => funext (cylR_zero μ)] at h1 h2
  simp only [show ∀ μ, cylR μ (1 / 2) = besselYr μ from fun μ => funext (cylR_half μ)] at h3 h4
  obtain ⟨e1, e2⟩ := abs_le_eJ_eY hν ht
  obtain ⟨p1, p2⟩ := eJ_eY_pos hν ht
  refine ⟨besselPair_neg hu (fun t ht => (h1 t ht).congr_deriv (by ring)) h2 hx,
    besselPair_neg hu (fun t ht => (h3 t ht).congr_deriv (by ring)) h4 hx, ?_, ?_, ?_, mul_pos hs p1, mul_pos hs p2⟩
  · have hw := besselJr_wronskian ν ht
    rw [(besselJrD_eq ν ht).1, (besselJrD_eq ν ht).2] at hw
    have hp := Real.pi_pos
    simp only [negA, negB]
    generalize besselJr ν (u * Real.sqrt (-x)) = J at *
    generalize besselYr ν (u * Real.sqrt (-x)) = Y at *
    generalize besselJr (ν + 1) (u * Real.sqrt (-x)) = J1 at *
    generalize besselYr (ν + 1) (u * Real.sqrt (-x)) = Y1 at *
    have hw' : (J1 * Y - J * Y1) * (Real.pi * (u * Real.sqrt (-x))) = 2 := by
      rw [eq_div_iff (by positivity)] at hw
      linear_combination hw
    have hx0 := hx.ne
    field_simp
    linear_combination hw'
  · rw [negA, abs_mul, abs_of_pos hs]; exact mul_le_mul_of_nonneg_left e1 hs.le
  · rw [negA, abs_mul, abs_of_pos hs]; exact mul_le_mul_of_nonneg_left e2 hs.le

theorem negPair_mono {ν : ℝ} (hν : 0 ≤ ν) {u : ℝ} (hu : 0 < u) {v x : ℝ} (hv : v < 0) (hxv : x ≤ v) :
    negA u (eJ ν) v * negA u (eY ν) x ≤ negA u (eY ν) v * negA u (eJ ν) x := by
  have hsv : 0 < Real.sqrt (-v) := Real.sqrt_pos.2 (by linarith)
  have hsx : 0 ≤ Real.sqrt (-x) := Real.sqrt_nonneg _
  have h := eJ_mul_eY_le hν (mul_pos hu hsv) (show u * Real.sqrt (-v) ≤ u * Real.sqrt (-x) by gcongr)
  simp only [negA]
  calc _ = Real.sqrt (-v) * Real.sqrt (-x) * (eJ ν (u * Real.sqrt (-v)) * eY ν (u * Real.sqrt (-x))) := by ring
    _ ≤ Real.sqrt (-v) * Real.sqrt (-x) * (eY ν (u * Real.sqrt (-v)) * eJ ν (u * Real.sqrt (-x))) := by gcongr
    _ = _ := by ring

theorem continuousOn_negA {u : ℝ} (hu : 0 < u) {F : ℝ → ℝ} (hF : ContinuousOn F (Ioi 0)) : ContinuousOn (negA u F) (Iio 0) := by
  have h1 : Continuous fun x : ℝ => Real.sqrt (-x) := by fun_prop
  exact h1.continuousOn.mul (hF.comp (continuous_const.mul h1).continuousOn fun x hx =>
    mul_pos hu (Real.sqrt_pos.2 (neg_pos.2 hx)))

section

variable (hI : IsOpen I) (hIc : I.OrdConnected) (h0 : (0 : ℝ) ∈ I) {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ ∞ ψ I) {ν : ℝ} (hν : 0 ≤ ν)
  {x₀ : ℝ} (hx₀ : x₀ ∈ I) (c : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
include hI hIc h0 hψ hν hx₀ hn

/-- **DLMF 2.8.29** and **2.8.35**: `W_{n,3} = |ξ|^{1/2}J_ν(u|ξ|^{1/2})(∑_{s<n}A_s/u^{2s} + O(u^{1−2n})) −
|ξ|J_{ν+1}(u|ξ|^{1/2})(∑_{s<n−1}B_s/u^{2s+1} + O(u^{2−2n}))`, and with the error `|ξ|^{1/2}env J_ν(u|ξ|^{1/2})O(u^{1−2n})`, uniformly on
`(α₁, 0)`, and differentiated. -/
theorem dlmf_2_8_29_35 (hV0 : IntegrableOn (deriv fun v => √|v| * caseIIIB ψ ν x₀ c 0 v) (I ∩ Iio 0))
    (hVn : IntegrableOn (deriv fun v => √|v| * caseIIIB ψ ν x₀ c (n - 1) v) (I ∩ Iio 0)) :
    ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u → ∃ W : ℝ → ℝ, ContDiffOn ℝ ∞ W (I ∩ Iio 0) ∧ ∀ x ∈ I ∩ Iio 0,
      deriv (deriv W) x = (u ^ 2 / (4 * x) + (ν ^ 2 - 1) / (4 * x ^ 2) + ψ x / x) * W x ∧
      (∃ η₁ η₂ : ℝ, W x = √|x| * besselJr ν (u * √|x|) * (sumA (caseIIIA ψ ν x₀ c) u n x + η₁) -
          |x| * besselJr (ν + 1) (u * √|x|) * (sumB3 (caseIIIB ψ ν x₀ c) u n x + η₂) ∧
        |η₁| ≤ C / u ^ (2 * n - 1) ∧ |η₂| ≤ C / u ^ (2 * n - 2)) ∧
      |W x - (√|x| * besselJr ν (u * √|x|) * sumA (caseIIIA ψ ν x₀ c) u n x - |x| * besselJr (ν + 1) (u * √|x|) * sumB3 (caseIIIB ψ ν x₀ c) u n x)| ≤
        C / u ^ (2 * n - 1) * (√|x| * eJ ν (u * √|x|)) ∧
      |deriv W x - deriv (fun x => √|x| * besselJr ν (u * √|x|) * sumA (caseIIIA ψ ν x₀ c) u n x - |x| * besselJr (ν + 1) (u * √|x|) * sumB3 (caseIIIB ψ ν x₀ c) u n x) x| ≤
        C / u ^ (2 * n - 1) * caseIIIEnvD (negA u (besselJr ν)) (negA u (besselYr ν)) (negA u (eJ ν)) (negA u (eY ν)) x := by
  obtain ⟨o, oc, on, o0⟩ := side_neg hI hIc h0
  obtain ⟨D, k1, k2, k3⟩ := CaseIIIData.of_caseIII hI hIc h0 ν hx₀ hψ c n o inter_subset_left hV0 hVn
  have hψS := hψ.mono (inter_subset_left (t := Iio (0 : ℝ)))
  obtain ⟨L, hL, hLe⟩ := exists_eJ_mul_eY_le hν
  obtain ⟨d, hd, hdec⟩ := exists_decomp_J_Y hν
  obtain ⟨C, hC⟩ := D.exists_solution hn o oc on o0 hψS.continuousOn k1 k2 k3 (w := 1 / Real.pi) (L := L)
    (by have := Real.pi_ne_zero; positivity) hL.le
  refine ⟨max C (d * C), fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  have hF := fun x (hx : x ∈ I ∩ Iio 0) => negPair_facts hν hu0 (mem_Iio.1 hx.2)
  obtain ⟨cJ, cY⟩ := continuousOn_eJ_eY hν
  have hcJ := (continuousOn_negA hu0 cJ).mono (inter_subset_right (s := I))
  have hcY := (continuousOn_negA hu0 cY).mono (inter_subset_right (s := I))
  have hpr : ∀ x ∈ I ∩ Iio 0, negA u (eJ ν) x * negA u (eY ν) x ≤ L * √|x| / u := fun x hx => by
    have hx' : 0 < -x := neg_pos.2 hx.2
    have hs : 0 < √(-x) := Real.sqrt_pos.2 hx'
    have h := hLe _ (mul_pos hu0 hs)
    rw [abs_of_neg (show x < 0 from hx.2)]
    simp only [negA]
    calc _ = √(-x) * √(-x) * (eJ ν (u * √(-x)) * eY ν (u * √(-x))) := by ring
      _ ≤ √(-x) * √(-x) * (L / (u * √(-x))) := by gcongr
      _ = _ := by field_simp
  obtain ⟨W, W', hW⟩ := hC u hu _ _ _ _ (negA u (eJ ν)) (negA u (eY ν)) (fun x hx => (hF x hx).1) (fun x hx => (hF x hx).2.1)
    (fun x hx => (hF x hx).2.2.1) (fun x hx => (hF x hx).2.2.2.1) (fun x hx => (hF x hx).2.2.2.2.1)
    (fun x hx => (hF x hx).2.2.2.2.2.1) (fun x hx => (hF x hx).2.2.2.2.2.2) hcJ hcY hpr
    (.inr fun v hv x _ h => negPair_mono hν hu0 hv.2 h)
  obtain ⟨s1, s2⟩ := smooth_of_solution o (contDiffOn_caseIII_coeff hψS o0 u ν) fun x hx => ⟨(hW x hx).1, (hW x hx).2.1⟩
  have hform : ∀ x ∈ I ∩ Iio 0, caseIIIForm (negA u (besselJr ν)) (negB u (besselJr (ν + 1))) (caseIIIA ψ ν x₀ c) (caseIIIB ψ ν x₀ c) u n x =
      √|x| * besselJr ν (u * √|x|) * sumA (caseIIIA ψ ν x₀ c) u n x - |x| * besselJr (ν + 1) (u * √|x|) * sumB3 (caseIIIB ψ ν x₀ c) u n x := fun x hx => by
    simp only [caseIIIForm, negA, negB, abs_of_neg (show x < 0 from hx.2)]; ring
  have hp : 0 < u ^ (2 * n - 1) := pow_pos hu0 _
  have hle : C / u ^ (2 * n - 1) ≤ max C (d * C) / u ^ (2 * n - 1) := div_le_div_of_nonneg_right (le_max_left _ _) hp.le
  refine ⟨W, s1, fun x hx => ?_⟩
  obtain ⟨-, -, h3, h4⟩ := hW x hx
  have hx' : x < 0 := hx.2
  have hs : 0 < √|x| := Real.sqrt_pos.2 (abs_pos.2 hx'.ne)
  have hss : √|x| * √|x| = |x| := Real.mul_self_sqrt (abs_nonneg x)
  have hea : negA u (eJ ν) x = √|x| * eJ ν (u * √|x|) := by rw [negA, abs_of_neg hx']
  have hepos : 0 ≤ negA u (eJ ν) x := (hF x hx).2.2.2.2.2.1.le
  have hepos₂ : 0 < negA u (eY ν) x := (hF x hx).2.2.2.2.2.2
  rw [hform x hx] at h3
  refine ⟨(s2 x hx).2, ?_, ?_, ?_⟩
  · -- `W − form = |ξ|^{1/2}e`, `|e| ≤ K env`
    set δ := W x - (√|x| * besselJr ν (u * √|x|) * sumA (caseIIIA ψ ν x₀ c) u n x - |x| * besselJr (ν + 1) (u * √|x|) * sumB3 (caseIIIB ψ ν x₀ c) u n x)
    have h5 : |δ / √(|x|)| ≤ C / u ^ (2 * n - 1) * eJ ν (u * √|x|) := by
      rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
      rw [hea] at h3
      exact h3.trans_eq (by ring)
    obtain ⟨η₁, η₂, e0, e1, e2⟩ := (hdec (u * √|x|) _ _ (mul_pos hu0 hs)).1 h5
    refine ⟨η₁, u * η₂, ?_, ?_, ?_⟩
    · have h6 : δ = √|x| * (δ / √|x|) := by field_simp
      rw [e0] at h6
      have h7 : W x = δ + (√|x| * besselJr ν (u * √|x|) * sumA (caseIIIA ψ ν x₀ c) u n x - |x| * besselJr (ν + 1) (u * √|x|) * sumB3 (caseIIIB ψ ν x₀ c) u n x) := by
        simp only [δ]; ring
      rw [h7, h6]
      linear_combination -(u * besselJr (ν + 1) (u * √|x|) * η₂) * hss
    · refine e1.trans ?_
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (le_max_right _ _) hp.le
    · have hu2 : u ^ (2 * n - 1) = u ^ (2 * n - 2) * u := by rw [← pow_succ]; congr 1; omega
      have hp2 : 0 < u ^ (2 * n - 2) := pow_pos hu0 _
      rw [abs_mul, abs_of_pos hu0]
      calc u * |η₂| ≤ u * (d * (C / u ^ (2 * n - 1))) := by gcongr
        _ = d * C / u ^ (2 * n - 2) := by rw [hu2]; field_simp
        _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) hp2.le
  · rw [← hea]; exact h3.trans (mul_le_mul_of_nonneg_right hle hepos)
  · have hev : caseIIIForm (negA u (besselJr ν)) (negB u (besselJr (ν + 1))) (caseIIIA ψ ν x₀ c) (caseIIIB ψ ν x₀ c) u n =ᶠ[𝓝 x]
        fun x => √|x| * besselJr ν (u * √|x|) * sumA (caseIIIA ψ ν x₀ c) u n x - |x| * besselJr (ν + 1) (u * √|x|) * sumB3 (caseIIIB ψ ν x₀ c) u n x := by
      filter_upwards [o.mem_nhds hx] with y hy using hform y hy
    rw [hev.deriv_eq, ← (s2 x hx).1] at h4
    refine h4.trans (mul_le_mul_of_nonneg_right hle ?_)
    rw [caseIIIEnvD]; positivity

/-- **DLMF 2.8.30** and **2.8.36**: `W_{n,4} = |ξ|^{1/2}Y_ν(u|ξ|^{1/2})(∑_{s<n}A_s/u^{2s} + O(u^{1−2n})) −
|ξ|Y_{ν+1}(u|ξ|^{1/2})(∑_{s<n−1}B_s/u^{2s+1} + O(u^{2−2n}))`, and with the error `|ξ|^{1/2}env Y_ν(u|ξ|^{1/2})O(u^{1−2n})`, uniformly on
`(α₁, 0)`, and differentiated. -/
theorem dlmf_2_8_30_36 (hV0 : IntegrableOn (deriv fun v => √|v| * caseIIIB ψ ν x₀ c 0 v) (I ∩ Iio 0))
    (hVn : IntegrableOn (deriv fun v => √|v| * caseIIIB ψ ν x₀ c (n - 1) v) (I ∩ Iio 0)) :
    ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u → ∃ W : ℝ → ℝ, ContDiffOn ℝ ∞ W (I ∩ Iio 0) ∧ ∀ x ∈ I ∩ Iio 0,
      deriv (deriv W) x = (u ^ 2 / (4 * x) + (ν ^ 2 - 1) / (4 * x ^ 2) + ψ x / x) * W x ∧
      (∃ η₁ η₂ : ℝ, W x = √|x| * besselYr ν (u * √|x|) * (sumA (caseIIIA ψ ν x₀ c) u n x + η₁) -
          |x| * besselYr (ν + 1) (u * √|x|) * (sumB3 (caseIIIB ψ ν x₀ c) u n x + η₂) ∧
        |η₁| ≤ C / u ^ (2 * n - 1) ∧ |η₂| ≤ C / u ^ (2 * n - 2)) ∧
      |W x - (√|x| * besselYr ν (u * √|x|) * sumA (caseIIIA ψ ν x₀ c) u n x - |x| * besselYr (ν + 1) (u * √|x|) * sumB3 (caseIIIB ψ ν x₀ c) u n x)| ≤
        C / u ^ (2 * n - 1) * (√|x| * eY ν (u * √|x|)) ∧
      |deriv W x - deriv (fun x => √|x| * besselYr ν (u * √|x|) * sumA (caseIIIA ψ ν x₀ c) u n x - |x| * besselYr (ν + 1) (u * √|x|) * sumB3 (caseIIIB ψ ν x₀ c) u n x) x| ≤
        C / u ^ (2 * n - 1) * caseIIIEnvD (negA u (besselYr ν)) (negA u (besselJr ν)) (negA u (eY ν)) (negA u (eJ ν)) x := by
  obtain ⟨o, oc, on, o0⟩ := side_neg hI hIc h0
  obtain ⟨D, k1, k2, k3⟩ := CaseIIIData.of_caseIII hI hIc h0 ν hx₀ hψ c n o inter_subset_left hV0 hVn
  have hψS := hψ.mono (inter_subset_left (t := Iio (0 : ℝ)))
  obtain ⟨L, hL, hLe⟩ := exists_eJ_mul_eY_le hν
  obtain ⟨d, hd, hdec⟩ := exists_decomp_J_Y hν
  obtain ⟨C, hC⟩ := D.exists_solution hn o oc on o0 hψS.continuousOn k1 k2 k3 (w := -(1 / Real.pi)) (L := L)
    (by have := Real.pi_ne_zero; exact neg_ne_zero.2 (by positivity)) hL.le
  refine ⟨max C (d * C), fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  have hF := fun x (hx : x ∈ I ∩ Iio 0) => negPair_facts hν hu0 (mem_Iio.1 hx.2)
  obtain ⟨cJ, cY⟩ := continuousOn_eJ_eY hν
  have hcJ := (continuousOn_negA hu0 cJ).mono (inter_subset_right (s := I))
  have hcY := (continuousOn_negA hu0 cY).mono (inter_subset_right (s := I))
  have hpr : ∀ x ∈ I ∩ Iio 0, negA u (eJ ν) x * negA u (eY ν) x ≤ L * √|x| / u := fun x hx => by
    have hx' : 0 < -x := neg_pos.2 hx.2
    have hs : 0 < √(-x) := Real.sqrt_pos.2 hx'
    have h := hLe _ (mul_pos hu0 hs)
    rw [abs_of_neg (show x < 0 from hx.2)]
    simp only [negA]
    calc _ = √(-x) * √(-x) * (eJ ν (u * √(-x)) * eY ν (u * √(-x))) := by ring
      _ ≤ √(-x) * √(-x) * (L / (u * √(-x))) := by gcongr
      _ = _ := by field_simp
  obtain ⟨W, W', hW⟩ := hC u hu _ _ _ _ (negA u (eY ν)) (negA u (eJ ν)) (fun x hx => (hF x hx).2.1) (fun x hx => (hF x hx).1)
    (fun x hx => by rw [← (hF x hx).2.2.1]; ring) (fun x hx => (hF x hx).2.2.2.2.1) (fun x hx => (hF x hx).2.2.2.1)
    (fun x hx => (hF x hx).2.2.2.2.2.2) (fun x hx => (hF x hx).2.2.2.2.2.1) hcY hcJ
    (fun x hx => by rw [mul_comm]; exact hpr x hx)
    (.inl fun v _ x hx h => by have := negPair_mono hν hu0 hx.2 h; linarith)
  obtain ⟨s1, s2⟩ := smooth_of_solution o (contDiffOn_caseIII_coeff hψS o0 u ν) fun x hx => ⟨(hW x hx).1, (hW x hx).2.1⟩
  have hform : ∀ x ∈ I ∩ Iio 0, caseIIIForm (negA u (besselYr ν)) (negB u (besselYr (ν + 1))) (caseIIIA ψ ν x₀ c) (caseIIIB ψ ν x₀ c) u n x =
      √|x| * besselYr ν (u * √|x|) * sumA (caseIIIA ψ ν x₀ c) u n x - |x| * besselYr (ν + 1) (u * √|x|) * sumB3 (caseIIIB ψ ν x₀ c) u n x := fun x hx => by
    simp only [caseIIIForm, negA, negB, abs_of_neg (show x < 0 from hx.2)]; ring
  have hp : 0 < u ^ (2 * n - 1) := pow_pos hu0 _
  have hle : C / u ^ (2 * n - 1) ≤ max C (d * C) / u ^ (2 * n - 1) := div_le_div_of_nonneg_right (le_max_left _ _) hp.le
  refine ⟨W, s1, fun x hx => ?_⟩
  obtain ⟨-, -, h3, h4⟩ := hW x hx
  have hx' : x < 0 := hx.2
  have hs : 0 < √|x| := Real.sqrt_pos.2 (abs_pos.2 hx'.ne)
  have hss : √|x| * √|x| = |x| := Real.mul_self_sqrt (abs_nonneg x)
  have hea : negA u (eY ν) x = √|x| * eY ν (u * √|x|) := by rw [negA, abs_of_neg hx']
  have hepos : 0 ≤ negA u (eY ν) x := (hF x hx).2.2.2.2.2.2.le
  have hepos₂ : 0 < negA u (eJ ν) x := (hF x hx).2.2.2.2.2.1
  rw [hform x hx] at h3
  refine ⟨(s2 x hx).2, ?_, ?_, ?_⟩
  · -- `W − form = |ξ|^{1/2}e`, `|e| ≤ K env`
    set δ := W x - (√|x| * besselYr ν (u * √|x|) * sumA (caseIIIA ψ ν x₀ c) u n x - |x| * besselYr (ν + 1) (u * √|x|) * sumB3 (caseIIIB ψ ν x₀ c) u n x)
    have h5 : |δ / √(|x|)| ≤ C / u ^ (2 * n - 1) * eY ν (u * √|x|) := by
      rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
      rw [hea] at h3
      exact h3.trans_eq (by ring)
    obtain ⟨η₁, η₂, e0, e1, e2⟩ := (hdec (u * √|x|) _ _ (mul_pos hu0 hs)).2 h5
    refine ⟨η₁, u * η₂, ?_, ?_, ?_⟩
    · have h6 : δ = √|x| * (δ / √|x|) := by field_simp
      rw [e0] at h6
      have h7 : W x = δ + (√|x| * besselYr ν (u * √|x|) * sumA (caseIIIA ψ ν x₀ c) u n x - |x| * besselYr (ν + 1) (u * √|x|) * sumB3 (caseIIIB ψ ν x₀ c) u n x) := by
        simp only [δ]; ring
      rw [h7, h6]
      linear_combination -(u * besselYr (ν + 1) (u * √|x|) * η₂) * hss
    · refine e1.trans ?_
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (le_max_right _ _) hp.le
    · have hu2 : u ^ (2 * n - 1) = u ^ (2 * n - 2) * u := by rw [← pow_succ]; congr 1; omega
      have hp2 : 0 < u ^ (2 * n - 2) := pow_pos hu0 _
      rw [abs_mul, abs_of_pos hu0]
      calc u * |η₂| ≤ u * (d * (C / u ^ (2 * n - 1))) := by gcongr
        _ = d * C / u ^ (2 * n - 2) := by rw [hu2]; field_simp
        _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) hp2.le
  · rw [← hea]; exact h3.trans (mul_le_mul_of_nonneg_right hle hepos)
  · have hev : caseIIIForm (negA u (besselYr ν)) (negB u (besselYr (ν + 1))) (caseIIIA ψ ν x₀ c) (caseIIIB ψ ν x₀ c) u n =ᶠ[𝓝 x]
        fun x => √|x| * besselYr ν (u * √|x|) * sumA (caseIIIA ψ ν x₀ c) u n x - |x| * besselYr (ν + 1) (u * √|x|) * sumB3 (caseIIIB ψ ν x₀ c) u n x := by
      filter_upwards [o.mem_nhds hx] with y hy using hform y hy
    rw [hev.deriv_eq, ← (s2 x hx).1] at h4
    refine h4.trans (mul_le_mul_of_nonneg_right hle ?_)
    rw [caseIIIEnvD]; positivity

end

end Azurite.DLMF
