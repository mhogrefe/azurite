/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19Limits

@[expose] public section

/-!
# Debye's expansion 10.19.3 for `J_ν(ν sech α)`

For each side (`σ = ±1`), 2.8.11 gives `W₁ = e^{νξ}(T + η)` with `T = ∑_{k<n} U_k(p)/νᵏ`,
`|η| ≤ C/νⁿ`; the Bessel solution `e^{νξ}Φ` is recessive at `ξ → −∞`, so `Φ = c(T + η)`
(`debye_side`). Comparing the limits of `Φ` at the ends:

* modified Bessel side: `L₀ = c_I(S + η(−∞))`, `L∞ = c_I(1 + η(+∞))`, `S = ∑ U_k(1)/νᵏ`;
* Bessel side: `L₀ = c_J(S + η_J(−∞))`;

so `c_J/L∞ = 1 + O(ν^{−n})` (the constant is pinned without using Stirling's series: this
*proves* `∑ U_k(1)ν^{−k} ∼ 1/Γ*(ν)`).
-/

open Real Filter Topology Set

namespace Azurite.DLMF

/-- `T(p) = ∑_{k<n} U_k(p)/uᵏ`. -/
noncomputable def debyeT (n : ℕ) (u p : ℝ) : ℝ := ∑ k ∈ Finset.range n, debyeU k p / u ^ k

theorem continuous_debyeT (n : ℕ) (u : ℝ) : Continuous (debyeT n u) :=
  continuous_finsetSum _ fun k _ => (contDiff_debyeU k).continuous.div_const _

theorem debyeT_zero {n : ℕ} (hn : 1 ≤ n) (u : ℝ) : debyeT n u 0 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [debyeT, Finset.sum_range_succ']
  simp [debyeU_zero_at, debyeU_zero]

theorem debyeT_bound (n : ℕ) (hn : 1 ≤ n) (M : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ Icc 0 M, ∀ u : ℝ, 1 ≤ u → |debyeT n u p - 1| ≤ B / u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hb : ∀ k : ℕ, ∃ b : ℝ, ∀ p ∈ Icc 0 M, |debyeU (k + 1) p| ≤ b := fun k => by
    obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (contDiff_debyeU (k + 1)).continuous.continuousOn (s := Icc 0 M)
    exact ⟨b, fun p hp => by simpa [Real.norm_eq_abs] using hb p hp⟩
  choose b hb using hb
  refine ⟨∑ k ∈ Finset.range m, |b k|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun p hp u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  simp only [debyeT, Finset.sum_range_succ', pow_zero, div_one, debyeU_zero, add_sub_cancel_right]
  rw [Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_div, abs_of_pos (pow_pos hu0 _)]
  have h1 : u ≤ u ^ (k + 1) := by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ (k + 1) := pow_le_pow_right₀ hu (by omega)
  calc |debyeU (k + 1) p| / u ^ (k + 1) ≤ |b k| / u ^ (k + 1) :=
        div_le_div_of_nonneg_right ((hb k p hp).trans (le_abs_self _)) (by positivity)
    _ ≤ |b k| / u := by gcongr

/-- **One side.** For `ν ≥ ν₀`, every solution `e^{νξ}Φ(ξ)` of `W″ = (ν² + ψ)W` on `I` that is
`O(e^{νξ})` at `−∞` is `c e^{νξ}(T + η)` with `|η| ≤ C/νⁿ`, `½ ≤ T + η ≤ 3/2`. -/
theorem debye_side {I : Set ℝ} {Q S : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (D : CaseIData I (fun ξ => debyePsi (Q (S ξ))) (debyeA Q S) (debyeA' Q S) (debyeA'' Q S) n)
    {M : ℝ} (hP : ∀ ξ ∈ I, (Q (S ξ))⁻¹ ∈ Icc 0 M) (hunb : ∀ b, ∃ ξ ∈ I, ξ < b) :
    ∃ C ν₀ : ℝ, 0 ≤ C ∧ 1 ≤ ν₀ ∧ ∀ ν : ℝ, ν₀ ≤ ν → ∀ Φ : ℝ → ℝ,
      IsLGSolution I (fun _ => ν ^ 2) (fun ξ => debyePsi (Q (S ξ))) (fun ξ => exp (ν * ξ) * Φ ξ) →
      (∃ B ξ₀ : ℝ, ∀ ξ ∈ I, ξ ≤ ξ₀ → |Φ ξ| ≤ B) →
      ∃ c : ℝ, ∃ η : ℝ → ℝ, (∀ ξ ∈ I, Φ ξ = c * (debyeT n ν (Q (S ξ))⁻¹ + η ξ) ∧
        |η ξ| ≤ C / ν ^ n ∧ 1 / 2 ≤ debyeT n ν (Q (S ξ))⁻¹ + η ξ ∧
          debyeT n ν (Q (S ξ))⁻¹ + η ξ ≤ 3 / 2) ∧
        ∀ ξ ∈ I, HasDerivAt η (deriv η ξ) ξ ∧ |deriv η ξ| ≤ C / ν ^ (n - 1) := by
  obtain ⟨C, hC⟩ := D.dlmf_2_8_11 hn
  obtain ⟨B, hB0, hB⟩ := debyeT_bound n hn M
  refine ⟨|C|, max 1 (max (4 * B) (4 * |C|)), abs_nonneg _, le_max_left _ _,
    fun ν hν Φ hΦ hbd => ?_⟩
  have hν1 : 1 ≤ ν := le_trans (le_max_left _ _) hν
  have hν0 : 0 < ν := by linarith
  have hνB : 4 * B ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνC : 4 * |C| ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  obtain ⟨η, hW₁, hη⟩ := hC ν hν1
  have hpow : ν ≤ ν ^ n := by
    calc ν = ν ^ 1 := (pow_one ν).symm
      _ ≤ ν ^ n := pow_le_pow_right₀ hν1 hn
  have hηb : ∀ ξ ∈ I, |η ξ| ≤ |C| / ν ^ n := fun ξ hξ =>
    (hη ξ hξ).1.trans (by gcongr; exact le_abs_self _)
  have hT : ∀ ξ ∈ I, debyeT n ν (Q (S ξ))⁻¹ = ∑ s ∈ Finset.range n, debyeA Q S s ξ / ν ^ s :=
    fun ξ _ => rfl
  have hrange : ∀ ξ ∈ I, 1 / 2 ≤ debyeT n ν (Q (S ξ))⁻¹ + η ξ ∧
      debyeT n ν (Q (S ξ))⁻¹ + η ξ ≤ 3 / 2 := by
    intro ξ hξ
    have h1 := hB _ (hP ξ hξ) ν hν1
    have h2 := hηb ξ hξ
    have h3 : B / ν ≤ 1 / 4 := by rw [div_le_iff₀ hν0]; linarith
    have h4 : |C| / ν ^ n ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    rw [abs_le] at h1 h2
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  -- `W₁` in the form needed by `lg_proportional`
  have hW₁' : IsLGSolution I (fun _ => ν ^ 2) (fun ξ => debyePsi (Q (S ξ)))
      (fun ξ => exp (ν * ξ) * (debyeT n ν (Q (S ξ))⁻¹ + η ξ)) := hW₁
  obtain ⟨Bb, ξ₀, hbd⟩ := hbd
  obtain ⟨c, hc⟩ := lg_proportional D.isOpen D.ordConnected D.nonempty hν0 hΦ hW₁'
    (fun ξ hξ => by
      have := (hrange ξ hξ).1; have := exp_pos (ν * ξ)
      nlinarith)
    (fun ξ hξ => by
      have := (hrange ξ hξ).2; have := exp_pos (ν * ξ)
      nlinarith) hunb (B := Bb) (ξ₀ := ξ₀) (fun ξ hξ hξ₀ => by
        rw [abs_mul, abs_of_pos (exp_pos _)]
        have := hbd ξ hξ hξ₀
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right this (exp_pos _).le)
  refine ⟨c, η, fun ξ hξ => ⟨?_, hηb ξ hξ, hrange ξ hξ⟩, fun ξ hξ => ⟨?_, ?_⟩⟩
  rotate_left
  · have hT : HasDerivAt (fun x => ∑ s ∈ Finset.range n, debyeA Q S s x / ν ^ s)
        (∑ s ∈ Finset.range n, debyeA' Q S s ξ / ν ^ s) ξ :=
      HasDerivAt.fun_sum (fun s hs => (D.A_deriv s (by simp at hs; omega) ξ hξ).div_const _)
    have hW := (hW₁'.hasDerivAt_deriv D.isOpen hξ).1
    have e : η = fun x => exp (-(ν * x)) * (exp (ν * x) * (debyeT n ν (Q (S x))⁻¹ + η x)) -
        ∑ s ∈ Finset.range n, debyeA Q S s x / ν ^ s := by
      funext x
      rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
      simp [debyeT, debyeA]
    rw [e]
    exact (((((hasDerivAt_id ξ).const_mul ν).neg.exp).mul hW).sub hT).differentiableAt.hasDerivAt
  · exact (hη ξ hξ).2.trans (by gcongr; exact le_abs_self _)
  have := hc ξ hξ
  have he := exp_pos (ν * ξ)
  apply mul_left_cancel₀ he.ne'
  rw [this]; ring

/-- Passing `|Φ − cT| ≤ |c|ε` to the limit. -/
theorem abs_sub_le_of_tendsto {l : Filter ℝ} [l.NeBot] {Φ T : ℝ → ℝ} {L t c ε : ℝ}
    (hΦ : Tendsto Φ l (𝓝 L)) (hT : Tendsto T l (𝓝 t)) (h : ∀ᶠ ξ in l, |Φ ξ - c * T ξ| ≤ ε) :
    |L - c * t| ≤ ε :=
  le_of_tendsto ((continuous_abs.tendsto _).comp (hΦ.sub (hT.const_mul c))) h

/-! ### The modified Bessel side -/

theorem tendsto_debyeP_I_atBot :
    Tendsto (fun ξ => (debyeQ 1 (debyeSI ξ))⁻¹) atBot (𝓝 1) := by
  have := ((tendsto_debyeQ_atBot 1).comp tendsto_debyeSI_atBot).inv₀ one_ne_zero
  simpa using this

theorem tendsto_debyeP_I_atTop : Tendsto (fun ξ => (debyeQ 1 (debyeSI ξ))⁻¹) atTop (𝓝 0) :=
  (tendsto_debyeQ_one_atTop.comp tendsto_debyeSI_atTop).inv_tendsto_atTop

/-- **The normalization on the modified Bessel side.** -/
theorem debye_I_relations {n : ℕ} (hn : 1 ≤ n) :
    ∃ C ν₀ : ℝ, 0 ≤ C ∧ 1 ≤ ν₀ ∧ ∀ ν : ℝ, ν₀ ≤ ν → ∃ c : ℝ,
      |debyeL0 ν - c * debyeT n ν 1| ≤ |c| * (C / ν ^ n) ∧
        |debyeLinf ν - c * 1| ≤ |c| * (C / ν ^ n) := by
  obtain ⟨C, ν₀, hC, hν₀, h⟩ := debye_side hn (debyeCaseIData_I n) (M := 1)
    (fun ξ _ => ⟨(inv_pos.2 (debyeQ_one_pos _)).le, inv_le_one_of_one_le₀ (one_le_debyeQ_one _)⟩)
    (fun b => ⟨b - 1, mem_univ _, by linarith⟩)
  refine ⟨C, ν₀, hC, hν₀, fun ν hν => ?_⟩
  have hν0 : 0 < ν := by linarith
  set c₀ := Complex.exp (-(ν * π / 2 * Complex.I))
  set Φ := fun ξ => debyePhi 1 ν (Complex.I * ν) c₀ (debyeSI ξ)
  have ha : Complex.I * ν ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hν0.ne')
  have hK : c₀ * (Complex.I * ν / 2) ^ (ν : ℂ) = (((ν / 2) ^ ν : ℝ) : ℂ) := debyeK_I hν0
  have hbot : Tendsto Φ atBot (𝓝 (debyeL0 ν)) :=
    (tendsto_debyePhi_atBot hν0 ha hK).comp tendsto_debyeSI_atBot
  have htop : Tendsto Φ atTop (𝓝 (debyeLinf ν)) :=
    (tendsto_debyePhi_I_atTop hν0).comp tendsto_debyeSI_atTop
  have hLG : IsLGSolution univ (fun _ => ν ^ 2) (fun ξ => debyePsi (debyeQ 1 (debyeSI ξ)))
      (fun ξ => Real.exp (ν * ξ) * Φ ξ) := by
    have h := isLGSolution_debyeBessel (σ := 1) (ν := ν) (a := Complex.I * ν) (c := c₀)
      (by push_cast; ring_nf; rw [Complex.I_sq]; ring) isOpen_univ
      (fun ξ _ => hasDerivAt_debyeSI ξ) (fun ξ _ => debye_one_add_exp_pos _)
      (fun ξ _ => by
        rw [Complex.mem_slitPlane_iff]; right
        simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im]
        have := Real.exp_pos (debyeSI ξ)
        ring_nf; positivity)
    convert h using 1
    funext ξ
    simp only [Φ, debyePhi, debyeXi_debyeSI]
    rw [mul_comm, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hbd : ∃ B ξ₀ : ℝ, ∀ ξ ∈ univ, ξ ≤ ξ₀ → |Φ ξ| ≤ B := by
    obtain ⟨ξ₀, hξ₀⟩ := eventually_atBot.1 (hbot.abs.eventually (ge_mem_nhds
      (lt_add_one |debyeL0 ν|)))
    exact ⟨_, ξ₀, fun ξ _ hξ => hξ₀ ξ hξ⟩
  obtain ⟨c, η, hc, -⟩ := h ν hν Φ hLG hbd
  have hev : ∀ ξ, |Φ ξ - c * debyeT n ν (debyeQ 1 (debyeSI ξ))⁻¹| ≤ |c| * (C / ν ^ n) := by
    intro ξ
    obtain ⟨e, he, -, -⟩ := hc ξ (mem_univ _)
    rw [e, show c * (debyeT n ν (debyeQ 1 (debyeSI ξ))⁻¹ + η ξ) -
      c * debyeT n ν (debyeQ 1 (debyeSI ξ))⁻¹ = c * η ξ by ring, abs_mul]
    gcongr
  refine ⟨c, ?_, ?_⟩
  · refine abs_sub_le_of_tendsto hbot ?_ (Eventually.of_forall hev)
    exact ((continuous_debyeT n ν).tendsto 1).comp tendsto_debyeP_I_atBot
  · refine abs_sub_le_of_tendsto htop ?_ (Eventually.of_forall hev)
    have := ((continuous_debyeT n ν).tendsto 0).comp tendsto_debyeP_I_atTop
    rwa [debyeT_zero hn] at this

/-! ### The Bessel side -/

theorem IsLGSolution.congr_eqOn {I : Set ℝ} (hI : IsOpen I) {f g w w' : ℝ → ℝ}
    (hw : IsLGSolution I f g w) (h : EqOn w w' I) : IsLGSolution I f g w' := by
  refine ⟨hw.1.congr fun x hx => (h hx).symm, fun x hx => ?_⟩
  have h1 : w =ᶠ[𝓝 x] w' := Filter.eventually_of_mem (hI.mem_nhds hx) h
  have h2 : deriv w =ᶠ[𝓝 x] deriv w' := h1.deriv
  rw [← h2.deriv_eq, hw.2 x hx, h hx]

theorem tendsto_debyeSJ_atBot {s₂ : ℝ} (hs₂ : s₂ < 0) : Tendsto (debyeSJ hs₂) atBot atBot :=
  (debyeIsoJ _).symm.monotone.tendsto_atBot_atBot fun b =>
    ⟨debyeXiGlue (s₂ / 2) b, ((debyeIsoJ _).symm_apply_apply b).le⟩

theorem tendsto_debyeP_J_atBot {s₂ : ℝ} (hs₂ : s₂ < 0) :
    Tendsto (fun ξ => (debyeQ (-1) (debyeSJ hs₂ ξ))⁻¹) atBot (𝓝 1) := by
  have := ((tendsto_debyeQ_atBot (-1)).comp (tendsto_debyeSJ_atBot hs₂)).inv₀ one_ne_zero
  simpa using this

/-- **The representation on the Bessel side**, `ξ < ξ(s₂)`. -/
theorem debye_J_repr {s₂ : ℝ} (hs₂ : s₂ < 0) {n : ℕ} (hn : 1 ≤ n) :
    ∃ C ν₀ : ℝ, 0 ≤ C ∧ 1 ≤ ν₀ ∧ ∀ ν : ℝ, ν₀ ≤ ν → ∃ c : ℝ, ∃ η : ℝ → ℝ,
      (∀ ξ ∈ Iio (debyeXi (-1) s₂),
        debyePhi (-1) ν ν 1 (debyeSJ hs₂ ξ) =
          c * (debyeT n ν (debyeQ (-1) (debyeSJ hs₂ ξ))⁻¹ + η ξ) ∧
        |η ξ| ≤ C / ν ^ n ∧ 1 / 2 ≤ debyeT n ν (debyeQ (-1) (debyeSJ hs₂ ξ))⁻¹ + η ξ ∧
          debyeT n ν (debyeQ (-1) (debyeSJ hs₂ ξ))⁻¹ + η ξ ≤ 3 / 2) ∧
      (∀ ξ ∈ Iio (debyeXi (-1) s₂), HasDerivAt η (deriv η ξ) ξ ∧ |deriv η ξ| ≤ C / ν ^ (n - 1)) ∧
      |debyeL0 ν - c * debyeT n ν 1| ≤ |c| * (C / ν ^ n) := by
  have hq2 : 0 < debyeQ (-1) s₂ := debyeQ_pos (debye_one_sub_exp_pos hs₂)
  have hle : ∀ ξ ∈ Iio (debyeXi (-1) s₂), debyeSJ hs₂ ξ ≤ s₂ := fun ξ hξ =>
    debyeSJ_le hs₂ (le_of_lt hξ)
  have hneg : ∀ ξ ∈ Iio (debyeXi (-1) s₂), debyeSJ hs₂ ξ < 0 := fun ξ hξ =>
    lt_of_le_of_lt (hle ξ hξ) hs₂
  obtain ⟨C, ν₀, hC, hν₀, h⟩ := debye_side hn (debyeCaseIData_J hs₂ n) (M := (debyeQ (-1) s₂)⁻¹)
    (fun ξ hξ => ⟨(inv_pos.2 (debyeQ_pos (debye_one_sub_exp_pos (hneg ξ hξ)))).le,
      inv_anti₀ hq2 (debyeQ_neg_anti (hle ξ hξ))⟩)
    (fun b => ⟨min b (debyeXi (-1) s₂) - 1, by
      simp only [mem_Iio]; linarith [min_le_right b (debyeXi (-1) s₂)], by
      linarith [min_le_left b (debyeXi (-1) s₂)]⟩)
  refine ⟨C, ν₀, hC, hν₀, fun ν hν => ?_⟩
  have hν0 : 0 < ν := by linarith
  set Φ := fun ξ => debyePhi (-1) ν ν 1 (debyeSJ hs₂ ξ)
  have ha : (ν : ℂ) ≠ 0 := by exact_mod_cast hν0.ne'
  have hbot : Tendsto Φ atBot (𝓝 (debyeL0 ν)) :=
    (tendsto_debyePhi_atBot hν0 ha (debyeK_J hν0.le)).comp (tendsto_debyeSJ_atBot hs₂)
  have hLG : IsLGSolution (Iio (debyeXi (-1) s₂)) (fun _ => ν ^ 2)
      (fun ξ => debyePsi (debyeQ (-1) (debyeSJ hs₂ ξ))) (fun ξ => Real.exp (ν * ξ) * Φ ξ) := by
    have h := isLGSolution_debyeBessel (σ := -1) (ν := ν) (a := (ν : ℂ)) (c := 1)
      (by push_cast; ring) isOpen_Iio (fun ξ hξ => hasDerivAt_debyeSJ hs₂ (le_of_lt hξ))
      (fun ξ hξ => debye_one_sub_exp_pos (hneg ξ hξ))
      (fun ξ _ => by
        rw [show (ν : ℂ) * ((Real.exp (debyeSJ hs₂ ξ) : ℝ) : ℂ) =
          ((ν * Real.exp (debyeSJ hs₂ ξ) : ℝ) : ℂ) by push_cast; ring]
        exact ofReal_mem_slitPlane_pos (mul_pos hν0 (Real.exp_pos _)))
    refine h.congr_eqOn isOpen_Iio fun ξ hξ => ?_
    simp only [Φ, debyePhi, debyeXi_debyeSJ hs₂ (le_of_lt hξ)]
    have := Real.exp_pos (ν * ξ)
    rw [Real.exp_neg]
    field_simp
  have hbd : ∃ B ξ₀ : ℝ, ∀ ξ ∈ Iio (debyeXi (-1) s₂), ξ ≤ ξ₀ → |Φ ξ| ≤ B := by
    obtain ⟨ξ₀, hξ₀⟩ := eventually_atBot.1 (hbot.abs.eventually (ge_mem_nhds
      (lt_add_one |debyeL0 ν|)))
    exact ⟨_, ξ₀, fun ξ _ hξ => hξ₀ ξ hξ⟩
  obtain ⟨c, η, hc, hd⟩ := h ν hν Φ hLG hbd
  refine ⟨c, η, hc, hd, ?_⟩
  refine abs_sub_le_of_tendsto hbot (((continuous_debyeT n ν).tendsto 1).comp
    (tendsto_debyeP_J_atBot hs₂)) ?_
  filter_upwards [eventually_lt_atBot (debyeXi (-1) s₂)] with ξ hξ
  obtain ⟨e, he, -, -⟩ := hc ξ hξ
  simp only [Function.comp_apply]
  rw [e,
    show c * (debyeT n ν (debyeQ (-1) (debyeSJ hs₂ ξ))⁻¹ + η ξ) -
      c * debyeT n ν (debyeQ (-1) (debyeSJ hs₂ ξ))⁻¹ = c * η ξ by ring, abs_mul]
  gcongr

/-! ### The constant -/

/-- From the relations on both sides: `|c_J/L∞ − 1| ≤ 8ε`. -/
theorem debye_const_algebra {L0 Linf S cI cJ ε : ℝ} (hL0 : 0 < L0) (hLinf : 0 < Linf)
    (hΓ : Linf / L0 ≤ 2) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 16)
    (h1 : |L0 - cI * S| ≤ |cI| * ε) (h2 : |Linf - cI * 1| ≤ |cI| * ε)
    (h3 : |L0 - cJ * S| ≤ |cJ| * ε) : |cJ / Linf - 1| ≤ 8 * ε := by
  rw [mul_one] at h2
  -- `c_I > 0`
  have hcI : 0 < cI := by
    by_contra h; push Not at h
    rw [abs_of_nonpos h, abs_of_pos (by linarith)] at h2
    nlinarith
  rw [abs_of_pos hcI] at h1 h2
  have hb : |Linf / cI - 1| ≤ ε := by
    rw [abs_le] at h2 ⊢
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hcI]; nlinarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hcI]; nlinarith
  have hc : |L0 / cI - S| ≤ ε := by
    rw [abs_le] at h1 ⊢
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hcI]; nlinarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hcI]; nlinarith
  have hL0c : L0 / cI ≥ 7 / 16 := by
    have : L0 / cI = (Linf / cI) / (Linf / L0) := by field_simp
    rw [this, ge_iff_le, le_div_iff₀ (by positivity)]
    rw [abs_le] at hb
    nlinarith [div_pos hLinf hL0]
  have hS : 3 / 8 ≤ S := by rw [abs_le] at hc; linarith
  -- `c_J > 0`
  have hcJ : 0 < cJ := by
    by_contra h; push Not at h
    rw [abs_of_nonpos h] at h3
    rw [abs_le] at h3
    nlinarith
  rw [abs_of_pos hcJ] at h3
  have hd : |L0 / cJ - S| ≤ ε := by
    rw [abs_le] at h3 ⊢
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hcJ]; nlinarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hcJ]; nlinarith
  have he : |Linf / cJ - 1| ≤ 5 * ε := by
    have e1 : Linf / cJ - 1 = (Linf / L0) * (L0 / cJ - L0 / cI) + (Linf / cI - 1) := by
      field_simp; ring
    rw [e1]
    have : |L0 / cJ - L0 / cI| ≤ 2 * ε := by
      calc |L0 / cJ - L0 / cI| = |(L0 / cJ - S) - (L0 / cI - S)| := by ring_nf
        _ ≤ |L0 / cJ - S| + |L0 / cI - S| := abs_sub _ _
        _ ≤ 2 * ε := by linarith
    calc |Linf / L0 * (L0 / cJ - L0 / cI) + (Linf / cI - 1)|
        ≤ |Linf / L0 * (L0 / cJ - L0 / cI)| + |Linf / cI - 1| := abs_add_le _ _
      _ = Linf / L0 * |L0 / cJ - L0 / cI| + |Linf / cI - 1| := by
          rw [abs_mul, abs_of_pos (div_pos hLinf hL0)]
      _ ≤ 2 * (2 * ε) + ε := by gcongr
      _ = 5 * ε := by ring
  have hx : 11 / 16 ≤ Linf / cJ := by rw [abs_le] at he; linarith
  have : cJ / Linf - 1 = -(Linf / cJ - 1) / (Linf / cJ) := by field_simp; ring
  rw [this, abs_div, abs_neg, abs_of_pos (show 0 < Linf / cJ by linarith),
    div_le_iff₀ (show 0 < Linf / cJ by linarith)]
  nlinarith [abs_nonneg (Linf / cJ - 1)]

/-! ### DLMF 10.19.3 for `J` -/

theorem debyeQ_neg_sech {α : ℝ} (hα : 0 < α) :
    debyeQ (-1) (-Real.log (Real.cosh α)) = Real.tanh α := by
  have hc := Real.cosh_pos α
  have ht : 0 < Real.tanh α := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.2 hα) hc
  rw [debyeQ, show 2 * -Real.log (Real.cosh α) = -(2 * Real.log (Real.cosh α)) by ring,
    Real.exp_neg, show 2 * Real.log (Real.cosh α) = Real.log (Real.cosh α ^ 2) by
      rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
  rw [← Real.sqrt_sq ht.le]
  congr 1
  rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  have := Real.cosh_sq_sub_sinh_sq α
  field_simp
  linarith

theorem debyeXi_neg_sech {α : ℝ} (hα : 0 < α) :
    debyeXi (-1) (-Real.log (Real.cosh α)) = Real.tanh α - α := by
  rw [debyeXi, debyeQ_neg_sech hα]
  have hc := Real.cosh_pos α
  have h1 : 1 + Real.tanh α = Real.exp α / Real.cosh α := by
    rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_add_sinh]; field_simp
  rw [h1, Real.log_div (Real.exp_pos α).ne' hc.ne', Real.log_exp]
  ring

/-- **DLMF 10.19.3** (first line): for fixed `α > 0`, as `ν → ∞` through positive reals,
`J_ν(ν sech α) = e^{ν(tanh α − α)}/(2πν tanh α)^{1/2} (∑_{k<n} U_k(coth α)/νᵏ + O(ν^{−n}))`
(`J_ν` real on `(0, ∞)`, `besselJ_ofReal_im`). -/
theorem dlmf_10_19_3_J {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    ∃ K : ℝ, ∀ᶠ ν : ℝ in atTop,
      |(besselJ ν ((ν / Real.cosh α : ℝ) : ℂ)).re * √(2 * π * ν * Real.tanh α) *
          Real.exp (-(ν * (Real.tanh α - α))) - debyeT n ν (Real.tanh α)⁻¹| ≤ K / ν ^ n := by
  set s := -Real.log (Real.cosh α)
  have hcosh : 1 < Real.cosh α := Real.one_lt_cosh.2 hα.ne'
  have hs : s < 0 := by simp only [s]; linarith [Real.log_pos hcosh]
  have hs₂ : s / 2 < 0 := by linarith
  obtain ⟨CI, νI, hCI, hνI, hI⟩ := debye_I_relations hn
  obtain ⟨CJ, νJ, hCJ, hνJ, hJ⟩ := debye_J_repr hs₂ hn
  set C := max CI CJ
  refine ⟨13 * C, ?_⟩
  have hΓ : ∀ᶠ ν : ℝ in atTop, gammaStarR ν ≤ 2 :=
    tendsto_gammaStarR.eventually (ge_mem_nhds (by norm_num))
  have hε : ∀ᶠ ν : ℝ in atTop, C / ν ^ n ≤ 1 / 16 :=
    ((tendsto_const_nhds (x := C)).div_atTop (tendsto_pow_atTop (by omega))).eventually
      (ge_mem_nhds (by norm_num))
  filter_upwards [hΓ, hε, eventually_ge_atTop (max νI νJ)] with ν hΓν hεν hν
  have hν1 : 1 ≤ ν := le_trans hνI (le_trans (le_max_left _ _) hν)
  have hν0 : 0 < ν := by linarith
  obtain ⟨cI, hI1, hI2⟩ := hI ν (le_trans (le_max_left _ _) hν)
  obtain ⟨cJ, η, hrep, -, hJ1⟩ := hJ ν (le_trans (le_max_right _ _) hν)
  have hεI : ∀ x, |x| * (CI / ν ^ n) ≤ |x| * (C / ν ^ n) := fun x => by
    gcongr; exact le_max_left _ _
  have hεJ : ∀ x, |x| * (CJ / ν ^ n) ≤ |x| * (C / ν ^ n) := fun x => by
    gcongr; exact le_max_right _ _
  have hL0 : 0 < debyeL0 ν := by
    unfold debyeL0
    have := Real.Gamma_pos_of_pos (show 0 < ν + 1 by linarith)
    have := Real.rpow_pos_of_pos hν0 ν
    positivity
  have hLinf : 0 < debyeLinf ν := by unfold debyeLinf; have := Real.pi_pos; positivity
  have hconst := debye_const_algebra hL0 hLinf (by rw [debyeLinf_div_L0 hν0]; exact hΓν)
    (by positivity) hεν ((hI1).trans (hεI _)) ((hI2).trans (hεI _)) ((hJ1).trans (hεJ _))
  -- the point `ξ = tanh α − α`
  have hξ : debyeXi (-1) s < debyeXi (-1) (s / 2) :=
    strictMonoOn_debyeXi_neg hs hs₂ (by linarith)
  have hSξ : debyeSJ hs₂ (debyeXi (-1) s) = s := by
    have h := (debyeIsoJ (show s / 2 / 2 < 0 by linarith)).symm_apply_apply s
    rw [show (debyeIsoJ (show s / 2 / 2 < 0 by linarith)) s = debyeXiGlue (s / 2 / 2) s from rfl,
      debyeXiGlue_of_le (by linarith)] at h
    exact h
  obtain ⟨e, hη, hlo, hhi⟩ := hrep _ hξ
  have hqs : debyeQ (-1) s = Real.tanh α := debyeQ_neg_sech hα
  simp only [hSξ, hqs] at e hlo hhi
  -- unfold `Φ`
  have hΦ : debyePhi (-1) ν ν 1 s = √(Real.tanh α) *
      (besselJ ν ((ν / Real.cosh α : ℝ) : ℂ)).re * Real.exp (-(ν * (Real.tanh α - α))) := by
    rw [debyePhi, debyeQ_neg_sech hα, debyeXi_neg_sech hα, debyeBesselW, one_mul]
    congr 3
    rw [show Real.exp s = (Real.cosh α)⁻¹ by
      simp only [s]; rw [Real.exp_neg, Real.exp_log (Real.cosh_pos α)]]
    push_cast; ring
  rw [hΦ] at e
  have hsq : √(2 * π * ν * Real.tanh α) = √(2 * π * ν) * √(Real.tanh α) := by
    rw [← Real.sqrt_mul (by positivity)]
  have hLinv : √(2 * π * ν) = (debyeLinf ν)⁻¹ := by
    rw [debyeLinf, one_div, inv_inv]
  set T := debyeT n ν (Real.tanh α)⁻¹
  have key : (besselJ ν ((ν / Real.cosh α : ℝ) : ℂ)).re * √(2 * π * ν * Real.tanh α) *
      Real.exp (-(ν * (Real.tanh α - α))) = cJ / debyeLinf ν * (T + η (debyeXi (-1) s)) := by
    rw [hsq, hLinv, show (besselJ ν ((ν / Real.cosh α : ℝ) : ℂ)).re *
        ((debyeLinf ν)⁻¹ * √(Real.tanh α)) * Real.exp (-(ν * (Real.tanh α - α))) =
        (debyeLinf ν)⁻¹ * (√(Real.tanh α) * (besselJ ν ((ν / Real.cosh α : ℝ) : ℂ)).re *
          Real.exp (-(ν * (Real.tanh α - α)))) by ring, e]
    field_simp
  rw [key]
  calc |cJ / debyeLinf ν * (T + η (debyeXi (-1) s)) - T|
      = |(cJ / debyeLinf ν - 1) * (T + η (debyeXi (-1) s)) + η (debyeXi (-1) s)| := by ring_nf
    _ ≤ |cJ / debyeLinf ν - 1| * |T + η (debyeXi (-1) s)| + |η (debyeXi (-1) s)| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ 8 * (C / ν ^ n) * (3 / 2) + C / ν ^ n := by
        gcongr
        · rw [abs_of_pos (by linarith)]; exact hhi
        · exact hη.trans (by gcongr; exact le_max_right _ _)
    _ = 13 * C / ν ^ n := by ring

end Azurite.DLMF
