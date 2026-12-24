/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxCoef
public import Azurite.Texts.DLMF.Chapter10.Section20Liouville

@[expose] public section

/-!
# `A_k`, `B_k` are holomorphic through `z = 1`

An evaluation `ucFun F` of `F ∈ ℝ[ζ, ζ⁻¹, q]` is `ζ^{−N}` times a function analytic at `z = 1`
(`exists_zeta_pow_mul_analytic`). If it stays bounded along the real axis near `1` (as DLMF's
`A_k`, `B_k` do, being `C^∞` there), the analytic numerator vanishes to order `N` at `1`
(`eventually_eq_pow_mul_of_real_bound`), and `ζ = (z − 1)s(z)` with `s(1) = ζ′(1) ≠ 0`; so
`ucFun F` agrees off `1` with a function holomorphic on the whole cut plane
(`exists_holomorphic_ext`). This gives the holomorphic `A_k`, `B_k` (`ucAh`, `ucBh`).
-/

open Filter Topology Set Complex MvPolynomial
open scoped Real

namespace Azurite.DLMF

theorem one_mem_slitPlane' : (1 : ℂ) ∈ slitPlane := Or.inl (by simp)

theorem analyticAt_zetaCut_one : AnalyticAt ℂ zetaCut 1 :=
  differentiableOn_zetaCut.analyticAt (isOpen_slitPlane.mem_nhds one_mem_slitPlane')

theorem analyticAt_qCut_one : AnalyticAt ℂ qCut 1 :=
  differentiableOn_qCut.analyticAt (isOpen_slitPlane.mem_nhds one_mem_slitPlane')

theorem eventually_zetaCut_ne_zero : ∀ᶠ z in 𝓝[≠] (1 : ℂ), zetaCut z ≠ 0 := by
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact fun h => hz (zetaCut_eq_zero_iff.1 h)

/-- `ζ^N · aeval (ζ, ζ⁻¹, q) f` is analytic at `1` for some `N`. -/
theorem exists_zeta_pow_mul_analytic (f : UfPoly) : ∃ (N : ℕ) (g : ℂ → ℂ), AnalyticAt ℂ g 1 ∧
    ∀ᶠ z in 𝓝[≠] (1 : ℂ), zetaCut z ^ N * aeval (R := ℝ) (ucPt z) f = g z := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun _ => (a : ℂ), analyticAt_const, Eventually.of_forall fun z => by simp⟩
  | add p q hp hq =>
    obtain ⟨N₁, g₁, hg₁, h₁⟩ := hp
    obtain ⟨N₂, g₂, hg₂, h₂⟩ := hq
    refine ⟨N₁ + N₂, fun z => zetaCut z ^ N₂ * g₁ z + zetaCut z ^ N₁ * g₂ z,
      ((analyticAt_zetaCut_one.pow _).mul hg₁).add ((analyticAt_zetaCut_one.pow _).mul hg₂), ?_⟩
    filter_upwards [h₁, h₂] with z e₁ e₂
    rw [map_add, ← e₁, ← e₂]; ring
  | mul_X p i hp =>
    obtain ⟨N, g, hg, h⟩ := hp
    fin_cases i
    · refine ⟨N, fun z => g z * zetaCut z, hg.mul analyticAt_zetaCut_one, ?_⟩
      filter_upwards [h] with z e
      have h0 : ucPt z 0 = zetaCut z := rfl
      rw [map_mul, aeval_X, Fin.zero_eta, h0, ← e]; ring
    · refine ⟨N + 1, g, hg, ?_⟩
      filter_upwards [h, eventually_zetaCut_ne_zero] with z e hz
      have h1 : ucPt z 1 = (zetaCut z)⁻¹ := rfl
      rw [map_mul, aeval_X, Fin.mk_one, h1, ← e]; field_simp; ring
    · refine ⟨N, fun z => g z * qCut z, hg.mul analyticAt_qCut_one, ?_⟩
      filter_upwards [h] with z e
      have h2 : ucPt z ⟨2, by norm_num⟩ = qCut z := rfl
      rw [map_mul, aeval_X, h2, ← e]; ring

/-- An analytic function bounded by `C|x − 1|^N` on the real axis near `1` vanishes to order `N`. -/
theorem eventually_eq_pow_mul_of_real_bound {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 1) {N : ℕ} {C : ℝ}
    (hb : ∀ᶠ x : ℝ in 𝓝[≠] 1, ‖h x‖ ≤ C * |x - 1| ^ N) :
    ∃ g, AnalyticAt ℂ g 1 ∧ ∀ᶠ z in 𝓝 (1 : ℂ), h z = (z - 1) ^ N * g z := by
  have := (natCast_le_analyticOrderAt hh (n := N)).1
  suffices hN : (N : ℕ∞) ≤ analyticOrderAt h 1 by
    obtain ⟨g, hg, he⟩ := this hN
    exact ⟨g, hg, by simpa using he⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hlt.ne_top
  rw [← hm, Nat.cast_lt] at hlt
  obtain ⟨g, hg, hg1, he⟩ := (hh.analyticOrderAt_eq_natCast (n := m)).1 hm.symm
  set c := ‖g 1‖
  have hc : 0 < c := norm_pos_iff.2 hg1
  -- near `1`: `‖g x‖ ≥ c/2` and `C|x − 1|^{N − m} < c/2`
  have hgc : ∀ᶠ x : ℝ in 𝓝 1, c / 2 < ‖g x‖ := by
    have := (hg.continuousAt.comp_of_eq (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ)))
      (by simp)).norm
    exact this.eventually (lt_mem_nhds (by
      show c / 2 < ‖g ((1 : ℝ) : ℂ)‖; rw [ofReal_one]; linarith))
  have hsmall : ∀ᶠ x : ℝ in 𝓝 1, C * |x - 1| ^ (N - m) < c / 2 := by
    have ht : Tendsto (fun x : ℝ => C * |x - 1| ^ (N - m)) (𝓝 1) (𝓝 (C * |1 - 1| ^ (N - m))) :=
      (continuous_const.mul ((continuous_id.sub continuous_const).abs.pow _)).continuousAt
    rw [sub_self, abs_zero, zero_pow (by omega), mul_zero] at ht
    exact ht.eventually (gt_mem_nhds (by linarith))
  have hhe : ∀ᶠ x : ℝ in 𝓝 1, h x = ((x : ℂ) - 1) ^ m * g x := by
    have := (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto
    rw [ofReal_one] at this
    filter_upwards [this.eventually he] with x hx
    simpa using hx
  obtain ⟨x, ⟨⟨hgx, hsx⟩, hex⟩, hbx, hx1⟩ := ((((hgc.and hsmall).and hhe).filter_mono
    nhdsWithin_le_nhds).and (hb.and self_mem_nhdsWithin)).exists
  have hx0 : 0 < |x - 1| := abs_pos.2 (sub_ne_zero.2 hx1)
  rw [hex, norm_mul, norm_pow, show ((x : ℂ) - 1) = ((x - 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs] at hbx
  have hpow : |x - 1| ^ N = |x - 1| ^ m * |x - 1| ^ (N - m) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow] at hbx
  have hm0 : 0 < |x - 1| ^ m := pow_pos hx0 m
  have : ‖g x‖ ≤ C * |x - 1| ^ (N - m) := by
    have := (mul_le_mul_iff_right₀ hm0).1 (by linarith [hbx] : |x - 1| ^ m * ‖g x‖ ≤
      |x - 1| ^ m * (C * |x - 1| ^ (N - m)))
    exact this
  linarith

/-- `ζ = (z − 1)s(z)` near `1` with `s` analytic, `s(1) ≠ 0`. -/
theorem zetaCut_factor : ∃ s : ℂ → ℂ, AnalyticAt ℂ s 1 ∧ s 1 ≠ 0 ∧
    ∀ᶠ z in 𝓝 (1 : ℂ), zetaCut z = (z - 1) * s z := by
  have h1 := analyticAt_zetaCut_one.analyticOrderAt_sub_eq_one_of_deriv_ne_zero
    (deriv_zetaCut_ne_zero one_mem_slitPlane')
  have hz1 : zetaCut 1 = 0 := zetaCut_eq_zero_iff.2 rfl
  simp only [hz1, sub_zero] at h1
  obtain ⟨s, hs, hs1, he⟩ :=
    (analyticAt_zetaCut_one.analyticOrderAt_eq_natCast (n := 1)).1 (by simpa using h1)
  exact ⟨s, hs, hs1, by simpa using he⟩

theorem tendsto_ofReal_punctured :
    Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 1) (𝓝[≠] (1 : ℂ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have := (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto
    rw [ofReal_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    intro h
    have : (x : ℂ) = 1 := h
    exact hx (show x = 1 by exact_mod_cast this)

/-- **Removable singularity**: if `ucFun F` is bounded along the real axis near `1`, it agrees off
`z = 1` with a function holomorphic on the cut plane. -/
theorem exists_holomorphic_ext (F : UfQ) (hb : ∃ M, ∀ᶠ x : ℝ in 𝓝[≠] 1, ‖ucFun F x‖ ≤ M) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G slitPlane ∧ ∀ z ∈ slitPlane, z ≠ 1 → G z = ucFun F z := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨N, g, hg, hge⟩ := exists_zeta_pow_mul_analytic (Ideal.Quotient.mk_surjective F).choose
  have hgF : ∀ᶠ z in 𝓝[≠] (1 : ℂ), zetaCut z ^ N * ucFun F z = g z := hge
  obtain ⟨s, hs, hs1, hse⟩ := zetaCut_factor
  -- `|s| ≤ K` near `1`
  set K := ‖s 1‖ + 1
  have hsK : ∀ᶠ z in 𝓝 (1 : ℂ), ‖s z‖ ≤ K :=
    hs.continuousAt.norm.eventually (ge_mem_nhds (by simp [K]))
  -- the real bound on `g`
  have hgb : ∀ᶠ x : ℝ in 𝓝[≠] 1, ‖g x‖ ≤ (K ^ N * |M|) * |x - 1| ^ N := by
    have hc := tendsto_ofReal_punctured
    filter_upwards [hM, hc.eventually hgF, hc.eventually (hse.filter_mono nhdsWithin_le_nhds),
      hc.eventually (hsK.filter_mono nhdsWithin_le_nhds)] with x h1 h2 h3 h4
    rw [← h2, norm_mul, norm_pow, h3, norm_mul,
      show ((x : ℂ) - 1) = ((x - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, mul_pow]
    have := pow_le_pow_left₀ (norm_nonneg _) h4 N
    have hM' : ‖ucFun F ↑x‖ ≤ |M| := h1.trans (le_abs_self M)
    calc |x - 1| ^ N * ‖s ↑x‖ ^ N * ‖ucFun F ↑x‖ ≤ |x - 1| ^ N * K ^ N * |M| := by gcongr
      _ = _ := by ring
  obtain ⟨g₂, hg₂, hgg₂⟩ := eventually_eq_pow_mul_of_real_bound hg hgb
  set G₀ : ℂ → ℂ := fun z => g₂ z / s z ^ N
  have hG₀ : AnalyticAt ℂ G₀ 1 := hg₂.div (hs.pow N) (pow_ne_zero _ hs1)
  have hF : ∀ᶠ z in 𝓝[≠] (1 : ℂ), ucFun F z = G₀ z := by
    filter_upwards [hgF, hgg₂.filter_mono nhdsWithin_le_nhds, hse.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z e1 e2 e3 hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.2 hz
    have hsz : s z ≠ 0 := fun h => by
      have : zetaCut z = 0 := by rw [e3, h, mul_zero]
      exact hz (zetaCut_eq_zero_iff.1 this)
    simp only [G₀]
    rw [e3, mul_pow, e2] at e1
    field_simp
    have hpow : (z - 1) ^ N ≠ 0 := pow_ne_zero _ hz1
    exact mul_left_cancel₀ hpow (by linear_combination e1)
  set G : ℂ → ℂ := fun z => if z = 1 then G₀ 1 else ucFun F z
  refine ⟨G, fun z hz => ?_, fun z _ hz1 => by simp [G, hz1]⟩
  rcases eq_or_ne z 1 with rfl | hz1
  · have hev : G =ᶠ[𝓝 1] G₀ := by
      have := eventually_nhdsWithin_iff.1 hF
      filter_upwards [this] with w hw
      by_cases h : w = 1
      · simp [G, h]
      · simp only [G, h, ite_false]; exact hw h
    exact (hev.differentiableAt_iff.2 hG₀.differentiableAt).differentiableWithinAt
  · have hζ : zetaCut z ≠ 0 := fun h => hz1 (zetaCut_eq_zero_iff.1 h)
    have hev : G =ᶠ[𝓝 z] ucFun F := by
      filter_upwards [isOpen_ne.mem_nhds hz1] with w hw
      simp [G, hw]
    exact (hev.differentiableAt_iff.2 (hasDerivAt_ucFun F hz hζ).differentiableAt).differentiableWithinAt

/-! ### Real values and the holomorphic `A_k`, `B_k` -/

theorem unifZeta_ne_zero_of_ne_one {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) : unifZeta x ≠ 0 := by
  intro h
  have : zetaCut x = 0 := by rw [zetaCut_ofReal hx, h, ofReal_zero]
  exact hx1 (by exact_mod_cast zetaCut_eq_zero_iff.1 this)

/-- On `(0, ∞) \ {1}` the complex evaluation is the real one. -/
theorem ucFun_ofReal (F : UfQ) {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    ucFun F x = (ueFun F (unifZeta x) : ℂ) := by
  have hζr := unifZeta_ne_zero_of_ne_one hx hx1
  have hζ : zetaCut x ≠ 0 := by rw [zetaCut_ofReal hx]; exact_mod_cast hζr
  rw [ucFun_eq hζ, ueFun_eq hζr]
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective F
  rw [ueEvC_mk, ueEv_mk]
  have hpt : ucPt x = algebraMap ℝ ℂ ∘ ![unifZeta x, (unifZeta x)⁻¹, unifQ (unifZeta x)] := by
    funext i
    fin_cases i <;> simp [ucPt, zetaCut_ofReal hx, qCut_ofReal hx]
  rw [hpt, aeval_algebraMap_apply]
  rfl

theorem continuousAt_unifZeta_one : ContinuousAt unifZeta 1 :=
  ((contDiffOn_unifZeta (n := 0)).continuousOn.continuousAt (Ioi_mem_nhds one_pos))

/-- An element whose real function extends continuously through `ζ = 0` is bounded near `z = 1`. -/
theorem ucFun_bdd_of_real {F : UfQ} {Fc : ℝ → ℝ} (hc : Continuous Fc)
    (hF : ∀ ζ : ℝ, ζ ≠ 0 → ueFun F ζ = Fc ζ) :
    ∃ M, ∀ᶠ x : ℝ in 𝓝[≠] 1, ‖ucFun F x‖ ≤ M := by
  have ht := (hc.continuousAt (x := unifZeta 1)).comp continuousAt_unifZeta_one
  refine ⟨|Fc (unifZeta 1)| + 1, ?_⟩
  have h1 : ∀ᶠ x : ℝ in 𝓝 1, |Fc (unifZeta x)| < |Fc (unifZeta 1)| + 1 :=
    (continuous_abs.continuousAt.comp ht).eventually (gt_mem_nhds (by
      show |Fc (unifZeta 1)| < |Fc (unifZeta 1)| + 1; linarith))
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, (eventually_gt_nhds one_pos).filter_mono
    nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hx0 hx1
  rw [ucFun_ofReal F hx0 hx1, Complex.norm_real, Real.norm_eq_abs,
    hF _ (unifZeta_ne_zero_of_ne_one hx0 hx1)]
  exact hx.le

theorem exists_ucAh (k : ℕ) : ∃ G : ℂ → ℂ, DifferentiableOn ℂ G slitPlane ∧
    ∀ z ∈ slitPlane, z ≠ 1 → G z = ucA k z :=
  exists_holomorphic_ext _ (ucFun_bdd_of_real (contDiff_unifAc k).continuous
    fun _ hζ => (unifAc_eq hζ).symm)

theorem exists_ucBh (k : ℕ) : ∃ G : ℂ → ℂ, DifferentiableOn ℂ G slitPlane ∧
    ∀ z ∈ slitPlane, z ≠ 1 → G z = ucB k z :=
  exists_holomorphic_ext _ (ucFun_bdd_of_real (contDiff_unifBc k).continuous
    fun _ hζ => (unifBc_eq hζ).symm)

/-- **`A_k(ζ(z))`** (10.20.10), holomorphic on the cut plane. -/
noncomputable def ucAh (k : ℕ) : ℂ → ℂ := Classical.choose (exists_ucAh k)

/-- **`B_k(ζ(z))`** (10.20.11), holomorphic on the cut plane. -/
noncomputable def ucBh (k : ℕ) : ℂ → ℂ := Classical.choose (exists_ucBh k)

theorem differentiableOn_ucAh (k : ℕ) : DifferentiableOn ℂ (ucAh k) slitPlane :=
  (Classical.choose_spec (exists_ucAh k)).1

theorem differentiableOn_ucBh (k : ℕ) : DifferentiableOn ℂ (ucBh k) slitPlane :=
  (Classical.choose_spec (exists_ucBh k)).1

theorem ucAh_eq {k : ℕ} {z : ℂ} (hz : z ∈ slitPlane) (hz1 : z ≠ 1) : ucAh k z = ucA k z :=
  (Classical.choose_spec (exists_ucAh k)).2 z hz hz1

theorem ucBh_eq {k : ℕ} {z : ℂ} (hz : z ∈ slitPlane) (hz1 : z ≠ 1) : ucBh k z = ucB k z :=
  (Classical.choose_spec (exists_ucBh k)).2 z hz hz1

/-- On `(0, ∞)` the holomorphic `A_k` is the real `C^∞` one. -/
theorem ucAh_ofReal (k : ℕ) {x : ℝ} (hx : 0 < x) : ucAh k x = (unifAc k (unifZeta x) : ℂ) := by
  have hd := (differentiableOn_ucAh k).continuousOn
  -- both sides are continuous on `(0, ∞)` and agree off `1`
  have hcont1 : ContinuousOn (fun y : ℝ => ucAh k y) (Ioi 0) :=
    hd.comp Complex.continuous_ofReal.continuousOn fun y hy => Or.inl (by simpa using hy)
  have hcont2 : ContinuousOn (fun y : ℝ => (unifAc k (unifZeta y) : ℂ)) (Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((contDiff_unifAc k).continuous.comp_continuousOn (contDiffOn_unifZeta (n := 0)).continuousOn)
  have heq : ∀ y : ℝ, 0 < y → y ≠ 1 → ucAh k y = (unifAc k (unifZeta y) : ℂ) := fun y hy hy1 => by
    rw [ucAh_eq (Or.inl (by simpa using hy)) (by exact_mod_cast hy1), ucA, ucFun_ofReal _ hy hy1,
      unifAc_eq (unifZeta_ne_zero_of_ne_one hy hy1), unifA]
  rcases eq_or_ne x 1 with rfl | hx1
  · have h1 := (hcont1.continuousAt (Ioi_mem_nhds one_pos)).tendsto
    have h2 := (hcont2.continuousAt (Ioi_mem_nhds one_pos)).tendsto
    refine tendsto_nhds_unique (h1.mono_left (nhdsWithin_le_nhds (s := {(1 : ℝ)}ᶜ)))
      ((h2.mono_left (nhdsWithin_le_nhds (s := {(1 : ℝ)}ᶜ))).congr' ?_)
    filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds one_pos).filter_mono nhdsWithin_le_nhds]
      with y hy1 hy0
    exact (heq y hy0 hy1).symm
  · exact heq x hx hx1

/-- **`q^{−1/2}` on `(0, ∞)`** is the positive real `q(ζ)^{−1/2}`. -/
theorem rC_ofReal {x : ℝ} (hx : 0 < x) : rC x = ((unifQ (unifZeta x) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  set f : ℝ → ℂ := fun y => rC y / ((unifQ (unifZeta y) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  have hne : ∀ y, ((unifQ (unifZeta y) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) ≠ 0 := fun y =>
    ofReal_ne_zero.2 (Real.rpow_pos_of_pos (unifQ_pos _) _).ne'
  have hcont : ContinuousOn f (Ioi 0) := by
    refine ContinuousOn.div ?_ ?_ fun y _ => hne y
    · exact differentiableOn_rC.continuousOn.comp Complex.continuous_ofReal.continuousOn
        fun y hy => Or.inl (by simpa using hy)
    · refine Complex.continuous_ofReal.comp_continuousOn ?_
      refine ContinuousOn.rpow_const ?_ fun y _ => Or.inl (unifQ_pos _).ne'
      exact contDiff_unifQ.continuous.comp_continuousOn (contDiffOn_unifZeta (n := 0)).continuousOn
  have hsq : ∀ y ∈ Ioi (0 : ℝ), f y ^ 2 = 1 := fun y hy => by
    have hy : (0 : ℝ) < y := hy
    have h := rC_sq (z := y) (Or.inl (by simpa using hy))
    rw [qCut_ofReal hy] at h
    have hQ := unifQ_pos (unifZeta y)
    have hr : ((unifQ (unifZeta y) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) ^ 2 * unifQ (unifZeta y) = 1 := by
      have : (unifQ (unifZeta y) ^ (-(1 / 2 : ℝ))) ^ 2 * unifQ (unifZeta y) = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hQ.le]; norm_num
        rw [Real.rpow_neg_one]; field_simp
      exact_mod_cast this
    simp only [f, div_pow]
    rw [div_eq_one_iff_eq (pow_ne_zero 2 (hne y))]
    have hQ' : (unifQ (unifZeta y) : ℂ) ≠ 0 := ofReal_ne_zero.2 hQ.ne'
    exact mul_right_cancel₀ hQ' (h.trans hr.symm)
  have hmaps : MapsTo f (Ioi 0) ({1, -1} : Set ℂ) := fun y hy => by
    have h := hsq y hy
    have : (f y - 1) * (f y + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have h1 : f 1 = 1 := by
    simp only [f]
    rw [show ((1 : ℝ) : ℂ) = 1 from ofReal_one, rC_one, div_self (hne 1)]
  have := isPreconnected_Ioi.constant_of_mapsTo (Set.toFinite _).isDiscrete hcont hmaps
    (show x ∈ Ioi (0 : ℝ) from hx) (show (1 : ℝ) ∈ Ioi (0 : ℝ) from one_pos)
  rw [h1] at this
  simp only [f] at this
  rw [div_eq_one_iff_eq (hne x)] at this
  exact this

end Azurite.DLMF
