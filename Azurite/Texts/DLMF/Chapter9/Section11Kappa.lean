/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section11Square
public import Azurite.Texts.DLMF.Chapter9.Section9Real
public import Azurite.Texts.DLMF.Chapter5.Section12

@[expose] public section

/-!
# `Ai²(x) = (2/(π√3))∫₀^∞ −Ai′(κx)/κ du`, `κ = (4cosh²u)^{1/3}`

This is 9.11.3 after the `t`-integration (see `Section11J0`). Let `G(x)` be the integral, `x > 0`. With
`p = −Ai′(κx)/κ`, `p‴ − 4xp′ − 2p = ∂_u[−6 sinh u cosh u Ai′(κx)/κ]` (`airyKapQ_hasDerivAt`), so `G‴ = 4xG′ + 2G`
(`airyKapI_ode`). Then `2GG″ − G′² − 4xG²` is constant, and it is `0` since `G, G″ → 0`, `xG → 0` at `∞`: so `h = √G`
satisfies `h″ = xh`; `h, h′ → 0` makes the Wronskian with `Ai` vanish, and `G/Ai²` is constant on `(0, ∞)`. The
constant is `G(0)/Ai²(0) = ½π√3`, from the beta integral 5.12.7 (`airyAi_sq_eq_airyKap`).
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### `κ` -/

/-- `κ(u) = (4 cosh² u)^{1/3}`. -/
noncomputable def airyKap (u : ℝ) : ℝ := (4 * Real.cosh u ^ 2) ^ (1 / 3 : ℝ)

theorem airyKap_pos (u : ℝ) : 0 < airyKap u := by
  have := Real.cosh_pos u; unfold airyKap; positivity

theorem airyKap_cube (u : ℝ) : airyKap u ^ 3 = 4 * Real.cosh u ^ 2 := by
  have := Real.cosh_pos u
  rw [airyKap, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

theorem continuous_airyKap : Continuous airyKap := by
  have := Real.continuous_cosh
  exact (by fun_prop : Continuous fun u : ℝ => 4 * Real.cosh u ^ 2).rpow_const fun u =>
    Or.inl (by have := Real.cosh_pos u; positivity)

theorem hasDerivAt_airyKap (u : ℝ) :
    HasDerivAt airyKap (8 * Real.cosh u * Real.sinh u / (3 * airyKap u ^ 2)) u := by
  have hc := Real.cosh_pos u
  have hp : 0 < 4 * Real.cosh u ^ 2 := by positivity
  have h := (((Real.hasDerivAt_cosh u).pow 2).const_mul 4).rpow_const (p := 1 / 3) (Or.inl hp.ne')
  refine h.congr_deriv ?_
  have e : (4 * Real.cosh u ^ 2) ^ (1 / 3 - 1 : ℝ) = (airyKap u ^ 2)⁻¹ := by
    rw [airyKap]
    generalize 4 * Real.cosh u ^ 2 = P at hp ⊢
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, ← Real.rpow_neg hp.le]; norm_num
  simp only [Pi.pow_apply]
  rw [e]; have := airyKap_pos u; field_simp; norm_num; ring

theorem airyKap_ge (u : ℝ) (hu : 0 ≤ u) : 1 + 2 / 3 * u ≤ airyKap u := by
  have h1 : Real.exp (2 / 3 * u) ≤ airyKap u := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (airyKap_pos u).le ?_
    rw [airyKap_cube, ← Real.exp_nat_mul]
    have h2 : Real.exp u ≤ 2 * Real.cosh u := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-u)]
    calc Real.exp (((3 : ℕ) : ℝ) * (2 / 3 * u)) = Real.exp u ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ (2 * Real.cosh u) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le h2 2
      _ = _ := by ring
  linarith [Real.add_one_le_exp (2 / 3 * u)]

theorem one_le_airyKap {u : ℝ} (hu : 0 ≤ u) : 1 ≤ airyKap u := by linarith [airyKap_ge u hu]

theorem exists_zpow_mul_exp_le (n : ℤ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C, 0 ≤ C ∧ ∀ k : ℝ, 1 ≤ k → k ^ n * Real.exp (-(δ * k)) ≤ C * Real.exp (-(δ / 2 * k)) := by
  set N := n.toNat
  refine ⟨(N.factorial : ℝ) / (δ / 2) ^ N, by positivity, fun k hk => ?_⟩
  have hk0 : 0 < k := by linarith
  have h1 : k ^ n ≤ k ^ N := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ hk (Int.self_le_toNat n)
  have h2 := Real.pow_div_factorial_le_exp (δ / 2 * k) (by positivity) N
  have h3 : k ^ N ≤ (N.factorial : ℝ) / (δ / 2) ^ N * Real.exp (δ / 2 * k) := by
    rw [div_le_iff₀ (by positivity), mul_pow] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  calc k ^ n * Real.exp (-(δ * k)) ≤ (N.factorial : ℝ) / (δ / 2) ^ N * Real.exp (δ / 2 * k) *
        Real.exp (-(δ * k)) := mul_le_mul_of_nonneg_right (h1.trans h3) (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

theorem continuous_airyKap_zpow (n : ℤ) : Continuous fun u => airyKap u ^ n :=
  continuous_airyKap.zpow₀ n fun u => Or.inl (airyKap_pos u).ne'

theorem integrableOn_airyKap_exp (n : ℤ) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun u => airyKap u ^ n * Real.exp (-(δ * airyKap u))) (Ioi 0) := by
  obtain ⟨C, hC, h⟩ := exists_zpow_mul_exp_le n hδ
  refine ((exp_neg_integrableOn_Ioi 0 (by positivity : 0 < δ / 3)).const_mul C).mono' ?_ ?_
  · have := continuous_airyKap
    exact ((continuous_airyKap_zpow n).mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : (0 : ℝ) ≤ u := le_of_lt hu
    have hk := airyKap_pos u
    rw [Real.norm_of_nonneg (by positivity)]
    refine (h _ (one_le_airyKap hu0)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
    nlinarith [airyKap_ge u hu0]

/-! ### `∫₀^∞ κⁿφ(κx) du` -/

/-- `∫₀^∞ κ(u)ⁿ φ(κ(u)x) du`. -/
noncomputable def airyKapI (n : ℤ) (φ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), airyKap u ^ n * φ (airyKap u * x)

section airyKapI

variable {φ φ' : ℝ → ℝ}

theorem continuous_airyKapF (n : ℤ) (h : Continuous φ) (x : ℝ) : Continuous fun u => airyKap u ^ n * φ (airyKap u * x) :=
  (continuous_airyKap_zpow n).mul (h.comp (continuous_airyKap.mul continuous_const))

theorem norm_airyKapF_le (n : ℤ) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ v : ℝ, 0 ≤ v → |φ v| ≤ M * Real.exp (-v / 2)) {x y u : ℝ}
    (hx : 0 < x) (hy : x / 2 < y) :
    ‖airyKap u ^ n * φ (airyKap u * y)‖ ≤ M * (airyKap u ^ n * Real.exp (-(x / 4 * airyKap u))) := by
  have hk := airyKap_pos u
  have hy0 : 0 < y := by linarith
  have h1 := hM (airyKap u * y) (by positivity)
  have h2 : Real.exp (-(airyKap u * y) / 2) ≤ Real.exp (-(x / 4 * airyKap u)) := Real.exp_le_exp.2 (by nlinarith)
  rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  calc _ ≤ airyKap u ^ n * (M * Real.exp (-(x / 4 * airyKap u))) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hM0)) (by positivity)
    _ = _ := by ring

theorem integrableOn_airyKapF (n : ℤ) (h : ExpDecay φ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u => airyKap u ^ n * φ (airyKap u * x)) (Ioi 0) := by
  obtain ⟨M, hM0, hM⟩ := h.bound 0
  rw [neg_zero] at hM
  exact ((integrableOn_airyKap_exp n (by positivity : 0 < x / 4)).const_mul M).mono'
    (continuous_airyKapF n h.1 x).aestronglyMeasurable
    (Eventually.of_forall fun u => norm_airyKapF_le n hM0 hM hx (by linarith))

theorem hasDerivAt_airyKapI (n : ℤ) (h : ExpDecay φ) (h' : ExpDecay φ') (hd : ∀ v, HasDerivAt φ (φ' v) v) {x : ℝ}
    (hx : 0 < x) : HasDerivAt (airyKapI n φ) (airyKapI (n + 1) φ' x) x := by
  obtain ⟨M, hM0, hM⟩ := h'.bound 0
  rw [neg_zero] at hM
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun x u => airyKap u ^ n * φ (airyKap u * x)) (F' := fun x u => airyKap u ^ (n + 1) * φ' (airyKap u * x))
    (s := Ioi (x / 2)) (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall fun y => (continuous_airyKapF n h.1 y).aestronglyMeasurable) (integrableOn_airyKapF n h hx)
    (continuous_airyKapF (n + 1) h'.1 x).aestronglyMeasurable
    (Eventually.of_forall fun u y hy => norm_airyKapF_le (n + 1) hM0 hM hx hy)
    ((integrableOn_airyKap_exp (n + 1) (by positivity : 0 < x / 4)).const_mul M)
    (Eventually.of_forall fun u y _ => ?_)).2
  have h1 : HasDerivAt (fun y => airyKap u * y) (airyKap u) y := by simpa using (hasDerivAt_id y).const_mul (airyKap u)
  refine (((hd (airyKap u * y)).comp y h1).const_mul (airyKap u ^ n)).congr_deriv ?_
  rw [zpow_add_one₀ (airyKap_pos u).ne']; ring

theorem tendsto_airyKapI (n : ℤ) (h : ExpDecay φ) :
    Tendsto (airyKapI n φ) atTop (𝓝 0) ∧ Tendsto (fun x => x * airyKapI n φ x) atTop (𝓝 0) := by
  obtain ⟨M, hM0, hM⟩ := h.bound 0
  rw [neg_zero] at hM
  set J := ∫ u in Ioi (0 : ℝ), airyKap u ^ n * Real.exp (-(1 / 4 * airyKap u))
  have hb : ∀ x : ℝ, 1 ≤ x → |airyKapI n φ x| ≤ M * J * Real.exp (-(1 / 4 * x)) := fun x hx => by
    have hi := integrableOn_airyKap_exp n (by norm_num : (0 : ℝ) < 1 / 4)
    have hle := norm_integral_le_of_norm_le (hi.const_mul (M * Real.exp (-(1 / 4 * x))))
      (f := fun u => airyKap u ^ n * φ (airyKap u * x)) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hk := airyKap_pos u
        have hk1 := one_le_airyKap (le_of_lt hu)
        have h1 := hM (airyKap u * x) (by positivity)
        have h2 : Real.exp (-(airyKap u * x) / 2) ≤ Real.exp (-(1 / 4 * x)) * Real.exp (-(1 / 4 * airyKap u)) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
          nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hk1)]
        rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
        calc _ ≤ airyKap u ^ n * (M * (Real.exp (-(1 / 4 * x)) * Real.exp (-(1 / 4 * airyKap u)))) :=
              mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hM0)) (by positivity)
          _ = _ := by ring)
    rw [integral_const_mul, Real.norm_eq_abs] at hle
    refine hle.trans (le_of_eq ?_); ring
  have e1 : Tendsto (fun x : ℝ => 1 / 4 * x) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  have e2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp e1
  have e3 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp e1
  constructor
  · have hl : Tendsto (fun x => M * J * Real.exp (-(1 / 4 * x))) atTop (𝓝 0) := by
      have := e2.const_mul (M * J); rwa [mul_zero] at this
    refine squeeze_zero_norm' ?_ hl
    filter_upwards [eventually_ge_atTop 1] with x hx using hb x hx
  · refine squeeze_zero_norm' (a := fun x => 4 * (M * J) * ((1 / 4 * x) ^ 1 * Real.exp (-(1 / 4 * x)))) ?_
      (by simpa using e3.const_mul (4 * (M * J)))
    filter_upwards [eventually_ge_atTop 1] with x hx
    have hx0 : 0 < x := by linarith
    rw [norm_mul, Real.norm_of_nonneg hx0.le, Real.norm_eq_abs]
    calc _ ≤ x * (M * J * Real.exp (-(1 / 4 * x))) := mul_le_mul_of_nonneg_left (hb x hx) hx0.le
      _ = _ := by ring

end airyKapI

/-! ### The functions `φ₀ = −Ai′`, `φ₁, φ₂, φ₃` its derivatives -/

noncomputable def airyKapP0 (v : ℝ) : ℝ := -Airy.AiD v
noncomputable def airyKapP1 (v : ℝ) : ℝ := -(v * Airy.Ai v)
noncomputable def airyKapP2 (v : ℝ) : ℝ := -(Airy.Ai v + v * Airy.AiD v)
noncomputable def airyKapP3 (v : ℝ) : ℝ := -(2 * Airy.AiD v + v ^ 2 * Airy.Ai v)

theorem ExpDecay.neg' {φ : ℝ → ℝ} (h : ExpDecay φ) : ExpDecay fun u => -φ u := by
  obtain ⟨hc, U, C, hC⟩ := h
  exact ⟨hc.neg, U, C, fun u hu => by rw [abs_neg]; exact hC u hu⟩

theorem expDecay_sq_mul_airyAi : ExpDecay fun u => u ^ 2 * Airy.Ai u := by
  refine ⟨(continuous_pow 2).mul continuous_airyAiReal, 1, 144, fun u hu => ?_⟩
  have h := one_add_sq_mul_exp_le (show (0 : ℝ) ≤ u by linarith)
  rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
  have h1 := mul_le_mul_of_nonneg_left (abs_airyAi_le_exp hu) (sq_nonneg u)
  have : u ^ 2 * Real.exp (-(2 / 3) * u) ≤ (1 + u) ^ 2 * Real.exp (-(2 / 3) * u) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  linarith

theorem expDecay_airyKapP : ExpDecay airyKapP0 ∧ ExpDecay airyKapP1 ∧ ExpDecay airyKapP2 ∧ ExpDecay airyKapP3 := by
  refine ⟨expDecay_airyAiD.neg', expDecay_mul_airyAi.neg', (expDecay_airyAi.add expDecay_mul_airyAiD).neg', ?_⟩
  have h := ((expDecay_airyAiD.add expDecay_airyAiD).add expDecay_sq_mul_airyAi).neg'
  have e : airyKapP3 = fun u => -(Airy.AiD u + Airy.AiD u + u ^ 2 * Airy.Ai u) := by
    funext u; rw [airyKapP3]; ring
  rw [e]; exact h

theorem hasDerivAt_airyKapP (v : ℝ) : HasDerivAt airyKapP0 (airyKapP1 v) v ∧ HasDerivAt airyKapP1 (airyKapP2 v) v ∧
    HasDerivAt airyKapP2 (airyKapP3 v) v := by
  refine ⟨(Airy.hasDerivAt_AiD v).neg, ?_, ?_⟩
  · refine (((hasDerivAt_id' v).mul (Airy.hasDerivAt_Ai v)).neg).congr_deriv ?_
    rw [airyKapP2]; ring
  · refine (((Airy.hasDerivAt_Ai v).add ((hasDerivAt_id' v).mul (Airy.hasDerivAt_AiD v))).neg).congr_deriv ?_
    rw [airyKapP3]; ring

/-! ### The differential equation -/

/-- `∂_u[−6 sinh u cosh u Ai′(κx)/κ] = κ²φ₃(κx) − 4xφ₁(κx) − 2κ⁻¹φ₀(κx)`. -/
theorem airyKapQ_hasDerivAt (x u : ℝ) :
    HasDerivAt (fun u => 6 * Real.sinh u * Real.cosh u * (airyKap u)⁻¹ * airyKapP0 (airyKap u * x))
      (airyKap u ^ (2 : ℤ) * airyKapP3 (airyKap u * x) - 4 * x * (airyKap u ^ (0 : ℤ) * airyKapP1 (airyKap u * x)) -
        2 * (airyKap u ^ (-1 : ℤ) * airyKapP0 (airyKap u * x))) u := by
  have hk := (airyKap_pos u).ne'
  have hc := (Real.cosh_pos u).ne'
  have h1 : HasDerivAt (fun u => airyKap u * x) (8 * Real.cosh u * Real.sinh u / (3 * airyKap u ^ 2) * x) u :=
    (hasDerivAt_airyKap u).mul_const x
  have h2 := ((((Real.hasDerivAt_sinh u).const_mul 6).mul (Real.hasDerivAt_cosh u)).mul
    ((hasDerivAt_airyKap u).inv hk)).mul ((hasDerivAt_airyKapP (airyKap u * x)).1.comp u h1)
  refine h2.congr_deriv ?_
  have h3 := airyKap_cube u
  have h4 := Real.cosh_sq u
  simp only [Pi.mul_apply, Pi.inv_apply, Function.comp, airyKapP0, airyKapP1, airyKapP3, zpow_zero, zpow_neg, zpow_one,
    zpow_ofNat]
  generalize Airy.Ai (airyKap u * x) = A
  generalize Airy.AiD (airyKap u * x) = B
  generalize airyKap u = k at *
  generalize Real.sinh u = s at *
  generalize Real.cosh u = c at *
  field_simp
  have e6 : k ^ 6 = 16 * c ^ 4 := by linear_combination (k ^ 3 + 4 * c ^ 2) * h3
  have hs : s ^ 2 = c ^ 2 - 1 := by linarith
  grind

theorem tendsto_airyKap_atTop : Tendsto airyKap atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_left _ 1
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2 / 3)))
  filter_upwards [eventually_ge_atTop 0] with u hu using airyKap_ge u hu

theorem tendsto_airyKapQ {x : ℝ} (hx : 0 < x) :
    Tendsto (fun u => 6 * Real.sinh u * Real.cosh u * (airyKap u)⁻¹ * airyKapP0 (airyKap u * x)) atTop (𝓝 0) := by
  obtain ⟨M, hM0, hM⟩ := expDecay_airyKapP.1.bound 0
  rw [neg_zero] at hM
  obtain ⟨C, hC, h⟩ := exists_zpow_mul_exp_le 2 (by positivity : 0 < x / 2)
  have hl : Tendsto (fun u => 3 / 2 * M * (C * Real.exp (-(x / 2 / 2 * airyKap u)))) atTop (𝓝 0) := by
    have := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_airyKap_atTop.const_mul_atTop
      (by positivity : 0 < x / 2 / 2))).const_mul C).const_mul (3 / 2 * M)
    simpa using this
  refine squeeze_zero_norm' ?_ hl
  filter_upwards [eventually_ge_atTop 0] with u hu
  have hk := airyKap_pos u
  have hs : 0 ≤ Real.sinh u := Real.sinh_nonneg_iff.2 hu
  have hc := Real.cosh_pos u
  have hsc : Real.sinh u ≤ Real.cosh u := (Real.sinh_lt_cosh u).le
  have h1 := hM (airyKap u * x) (by positivity)
  have h2 := h (airyKap u) (one_le_airyKap hu)
  have h3 : 6 * Real.sinh u * Real.cosh u * (airyKap u)⁻¹ ≤ 3 / 2 * airyKap u ^ (2 : ℤ) := by
    rw [← div_eq_mul_inv, div_le_iff₀ hk, zpow_ofNat]
    have := airyKap_cube u
    nlinarith
  have h0 : 0 ≤ 6 * Real.sinh u * Real.cosh u * (airyKap u)⁻¹ := by positivity
  rw [norm_mul, Real.norm_of_nonneg h0, Real.norm_eq_abs]
  calc _ ≤ 3 / 2 * airyKap u ^ (2 : ℤ) * (M * Real.exp (-(airyKap u * x) / 2)) :=
        mul_le_mul h3 h1 (abs_nonneg _) (by positivity)
    _ = 3 / 2 * M * (airyKap u ^ (2 : ℤ) * Real.exp (-(x / 2 * airyKap u))) := by
        rw [show -(airyKap u * x) / 2 = -(x / 2 * airyKap u) by ring]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- `G‴ = 4xG′ + 2G` for `G = ∫₀^∞ κ⁻¹φ₀(κx) du`. -/
theorem airyKapI_ode {x : ℝ} (hx : 0 < x) :
    airyKapI 2 airyKapP3 x = 4 * x * airyKapI 0 airyKapP1 x + 2 * airyKapI (-1) airyKapP0 x := by
  obtain ⟨d0, d1, d2, d3⟩ := expDecay_airyKapP
  have i3 := integrableOn_airyKapF 2 d3 hx
  have i1 := integrableOn_airyKapF 0 d1 hx
  have i0 := integrableOn_airyKapF (-1) d0 hx
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun u _ => airyKapQ_hasDerivAt x u)
    ((i3.sub (i1.const_mul (4 * x))).sub (i0.const_mul 2)) (tendsto_airyKapQ hx)
  have e1 := integral_sub (i3.sub (i1.const_mul (4 * x))) (i0.const_mul 2)
  have e2 := integral_sub i3 (i1.const_mul (4 * x))
  simp only [Pi.sub_apply] at e1
  rw [e1, e2, integral_const_mul, integral_const_mul, Real.sinh_zero] at h
  simp only [airyKapI]
  linarith

/-! ### Identification with `Ai²` -/

theorem eq_zero_of_deriv_zero_atTop {g : ℝ → ℝ} (hd : ∀ y : ℝ, 0 < y → HasDerivAt g 0 y)
    (hl : Tendsto g atTop (𝓝 0)) {y : ℝ} (hy : 0 < y) : g y = 0 := by
  have hc : ∀ u : ℝ, 0 < u → g u = g y := fun u hu =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun v hv => (hd v hv).differentiableAt.differentiableWithinAt) (fun v hv => (hd v hv).deriv)
      (mem_Ioi.2 hu) (mem_Ioi.2 hy)
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hl
  filter_upwards [eventually_gt_atTop 0] with u hu using (hc u hu).symm

/-- `G(x) = ∫₀^∞ −Ai′(κx)/κ du`. -/
noncomputable def airyKapG (x : ℝ) : ℝ := airyKapI (-1) airyKapP0 x

theorem airyKapG_pos {x : ℝ} (hx : 0 < x) : 0 < airyKapG x := by
  have hp : ∀ u ∈ Ioi (0 : ℝ), 0 < airyKap u ^ (-1 : ℤ) * airyKapP0 (airyKap u * x) := fun u _ => by
    have hk := airyKap_pos u
    have := airyAiD_neg_of_nonneg (x := airyKap u * x) (by positivity)
    exact mul_pos (by positivity) (by rw [airyKapP0]; linarith)
  rw [airyKapG, airyKapI, setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => (hp t ht).le) (integrableOn_airyKapF _ expDecay_airyKapP.1 hx)]
  refine lt_of_lt_of_le ?_ (measure_mono (show Ioi (0 : ℝ) ⊆ _ from fun t ht => ⟨(hp t ht).ne', ht⟩))
  simp

/-- `∫₀^∞ du/κ = Γ(⅓)²/(4Γ(⅔))`. -/
theorem integral_airyKap_inv :
    ∫ u in Ioi (0 : ℝ), airyKap u ^ (-1 : ℤ) = Real.Gamma (1 / 3) ^ 2 / (4 * Real.Gamma (2 / 3)) := by
  have h := dlmf_5_12_7 (a := ((1 / 3 : ℝ) : ℂ)) (b := 0) (by simp)
  simp only [mul_zero, zero_mul, Complex.cosh_zero, add_zero, sub_zero] at h
  have e1 : ∫ t in Ioi (0 : ℝ), 1 / (Real.cosh t : ℂ) ^ (2 * ((1 / 3 : ℝ) : ℂ)) =
      ((4 ^ (1 / 3 : ℝ) * ∫ u in Ioi (0 : ℝ), airyKap u ^ (-1 : ℤ) : ℝ) : ℂ) := by
    rw [← integral_const_mul, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have hc := Real.cosh_pos t
    have e2 : (Real.cosh t : ℂ) ^ (2 * ((1 / 3 : ℝ) : ℂ)) = ((Real.cosh t ^ (2 / 3 : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hc.le]; push_cast; norm_num
    have e3 : airyKap t = 4 ^ (1 / 3 : ℝ) * Real.cosh t ^ (2 / 3 : ℝ) := by
      rw [airyKap, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
      norm_num
    rw [e2, zpow_neg_one, e3]
    have := Real.rpow_pos_of_pos hc (2 / 3)
    have h4 : (0 : ℝ) < 4 ^ (1 / 3 : ℝ) := by positivity
    rw [show 4 ^ (1 / 3 : ℝ) * (4 ^ (1 / 3 : ℝ) * Real.cosh t ^ (2 / 3 : ℝ))⁻¹ =
      1 / Real.cosh t ^ (2 / 3 : ℝ) by field_simp]
    push_cast; rfl
  have e4 : (4 : ℂ) ^ (((1 / 3 : ℝ) : ℂ) - 1) = ((4 ^ (-(2 / 3) : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by norm_num)]; push_cast; norm_num
  rw [e1, e4, dlmfBeta, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal] at h
  have h' : (4 : ℝ) ^ (1 / 3 : ℝ) * ∫ u in Ioi (0 : ℝ), airyKap u ^ (-1 : ℤ) = 4 ^ (-(2 / 3) : ℝ) *
      (Real.Gamma (1 / 3) * Real.Gamma (1 / 3) / Real.Gamma (1 / 3 + 1 / 3)) := by exact_mod_cast h
  have h4 : (0 : ℝ) < 4 ^ (1 / 3 : ℝ) := by positivity
  have h5 : (4 : ℝ) ^ (-(2 / 3) : ℝ) = 4 ^ (1 / 3 : ℝ) / 4 := by
    rw [show (-(2 / 3) : ℝ) = 1 / 3 - 1 by norm_num, Real.rpow_sub_one (by norm_num)]
  rw [h5, show (1 / 3 + 1 / 3 : ℝ) = 2 / 3 by norm_num] at h'
  refine mul_left_cancel₀ h4.ne' ?_
  rw [h']; ring

theorem integrableOn_airyKap_inv : IntegrableOn (fun u => airyKap u ^ (-1 : ℤ)) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_airyKap_inv]
  have h1 := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 3 by norm_num)
  have h2 := Real.Gamma_pos_of_pos (show (0 : ℝ) < 2 / 3 by norm_num)
  positivity

theorem airyKapG_zero : airyKapG 0 = π * √3 / 2 * Airy.Ai 0 ^ 2 := by
  have hG : airyKapG 0 = -Airy.AiD 0 * (Real.Gamma (1 / 3) ^ 2 / (4 * Real.Gamma (2 / 3))) := by
    rw [← integral_airyKap_inv, ← integral_const_mul, airyKapG, airyKapI]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [mul_zero, airyKapP0]; ring
  have a0 : Airy.Ai 0 = Airy.c₁ := by simp [Airy.Ai]
  have a1 : Airy.AiD 0 = -Airy.c₂ := by simp [Airy.AiD]
  have h1 := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 3 by norm_num)
  have h2 := Real.Gamma_pos_of_pos (show (0 : ℝ) < 2 / 3 by norm_num)
  have hr := Real.Gamma_mul_Gamma_one_sub (1 / 3)
  rw [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num, show π * (1 / 3) = π / 3 by ring, Real.sin_pi_div_three] at hr
  have e : (3 : ℝ) ^ (-(1 / 3) : ℝ) = 3 * ((3 : ℝ) ^ (-(2 / 3) : ℝ)) ^ 2 := by
    have e' : ((3 : ℝ) ^ (-(2 / 3) : ℝ)) ^ 2 = 3 ^ (-(4 / 3) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [e', mul_comm, ← Real.rpow_add_one (by norm_num)]; norm_num
  have s3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s0 : 0 < √3 := by positivity
  rw [hG, a0, a1, Airy.c₁, Airy.c₂, e]
  generalize (3 : ℝ) ^ (-(2 / 3) : ℝ) = b at *
  generalize Real.Gamma (1 / 3) = g₁ at *
  generalize Real.Gamma (2 / 3) = g₂ at *
  field_simp at hr ⊢
  linear_combination (2 * b ^ 2 * √3) * hr - (2 * b ^ 2 * g₁ * g₂) * s3

theorem tendsto_airyKapG_zero : Tendsto airyKapG (𝓝[>] 0) (𝓝 (airyKapG 0)) := by
  obtain ⟨M, hM0, hM⟩ := expDecay_airyKapP.1.bound 0
  rw [neg_zero] at hM
  refine tendsto_integral_filter_of_dominated_convergence (fun u => M * airyKap u ^ (-1 : ℤ))
    (Eventually.of_forall fun x => (continuous_airyKapF _ expDecay_airyKapP.1.1 x).aestronglyMeasurable) ?_
    (integrableOn_airyKap_inv.const_mul M) (Eventually.of_forall fun u => ?_)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : (0 : ℝ) < x := hx
    refine Eventually.of_forall fun u => ?_
    have hk := airyKap_pos u
    have h1 := hM (airyKap u * x) (by positivity)
    have h2 : Real.exp (-(airyKap u * x) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_pos hk hx0; linarith)
    rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (h1.trans (mul_le_of_le_one_right hM0 h2)) (by positivity)
  · have hc : Continuous fun x => airyKap u ^ (-1 : ℤ) * airyKapP0 (airyKap u * x) :=
      continuous_const.mul (expDecay_airyKapP.1.1.comp (continuous_const.mul continuous_id))
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- **`∫₀^∞ −Ai′(κx)/κ du = ½π√3·Ai²(x)`**, `x ≥ 0`. -/
theorem airyKapG_eq {x : ℝ} (hx : 0 ≤ x) : airyKapG x = π * √3 / 2 * Airy.Ai x ^ 2 := by
  rcases hx.eq_or_lt with rfl | hx
  · exact airyKapG_zero
  obtain ⟨d0, d1, d2, d3⟩ := expDecay_airyKapP
  set G1 := airyKapI 0 airyKapP1
  set G2 := airyKapI 1 airyKapP2
  have g0 : ∀ y : ℝ, 0 < y → HasDerivAt airyKapG (G1 y) y := fun y hy =>
    hasDerivAt_airyKapI (-1) d0 d1 (fun v => (hasDerivAt_airyKapP v).1) hy
  have g1 : ∀ y : ℝ, 0 < y → HasDerivAt G1 (G2 y) y := fun y hy =>
    hasDerivAt_airyKapI 0 d1 d2 (fun v => (hasDerivAt_airyKapP v).2.1) hy
  have g2 : ∀ y : ℝ, 0 < y → HasDerivAt G2 (4 * y * G1 y + 2 * airyKapG y) y := fun y hy => by
    rw [airyKapG, ← airyKapI_ode hy]
    exact hasDerivAt_airyKapI 1 d2 d3 (fun v => (hasDerivAt_airyKapP v).2.2) hy
  obtain ⟨l0, l0x⟩ := tendsto_airyKapI (-1) d0
  obtain ⟨l1, -⟩ := tendsto_airyKapI 0 d1
  obtain ⟨l2, -⟩ := tendsto_airyKapI 1 d2
  -- `2GG″ − G′² − 4xG² = 0`
  have hJ : ∀ y : ℝ, 0 < y → 2 * airyKapG y * G2 y - G1 y ^ 2 - 4 * (y * airyKapG y) * airyKapG y = 0 := fun y hy => by
    refine eq_zero_of_deriv_zero_atTop
      (g := fun y => 2 * airyKapG y * G2 y - G1 y ^ 2 - 4 * (y * airyKapG y) * airyKapG y) (fun v hv => ?_) ?_ hy
    · refine (((((g0 v hv).const_mul 2).mul (g2 v hv)).sub ((g1 v hv).pow 2)).sub
        ((((hasDerivAt_id' v).mul (g0 v hv)).const_mul 4).mul (g0 v hv))).congr_deriv ?_
      simp only [Pi.mul_apply]; norm_num; ring
    · have := (((l0.const_mul 2).mul l2).sub (l1.pow 2)).sub ((l0x.const_mul 4).mul l0)
      rw [show (2 * 0 * 0 - 0 ^ 2 - 4 * 0 * 0 : ℝ) = 0 by norm_num] at this
      exact this
  -- `h = √G` and the Wronskian with `Ai`
  have hsq : ∀ y : ℝ, 0 < y → 0 < √(airyKapG y) ∧ √(airyKapG y) ^ 2 = airyKapG y := fun y hy =>
    ⟨Real.sqrt_pos.2 (airyKapG_pos hy), Real.sq_sqrt (airyKapG_pos hy).le⟩
  have hh : ∀ y : ℝ, 0 < y → HasDerivAt (fun y => √(airyKapG y)) (G1 y / (2 * √(airyKapG y))) y := fun y hy =>
    (g0 y hy).sqrt (airyKapG_pos hy).ne'
  have hh1 : ∀ y : ℝ, 0 < y → HasDerivAt (fun y => G1 y / (2 * √(airyKapG y))) (y * √(airyKapG y)) y := fun y hy => by
    obtain ⟨s0, s1⟩ := hsq y hy
    refine ((g1 y hy).div ((hh y hy).const_mul 2) (by positivity)).congr_deriv ?_
    have := hJ y hy
    rw [← s1] at this
    generalize √(airyKapG y) = s at *
    field_simp
    linear_combination this
  have hV : ∀ y : ℝ, 0 < y →
      G1 y / (2 * √(airyKapG y)) * Airy.Ai y - √(airyKapG y) * Airy.AiD y = 0 := fun y hy => by
    refine eq_zero_of_deriv_zero_atTop
      (g := fun y => G1 y / (2 * √(airyKapG y)) * Airy.Ai y - √(airyKapG y) * Airy.AiD y) (fun v hv => ?_) ?_ hy
    · refine (((hh1 v hv).mul (Airy.hasDerivAt_Ai v)).sub ((hh v hv).mul (Airy.hasDerivAt_AiD v))).congr_deriv ?_
      ring
    · have t1 : Tendsto (fun y => √(airyKapG y)) atTop (𝓝 0) := by
        have := (Real.continuous_sqrt.tendsto 0).comp l0
        rwa [Real.sqrt_zero] at this
      have t2 : Tendsto (fun y => G1 y / (2 * √(airyKapG y))) atTop (𝓝 0) := by
        have t3 : Tendsto (fun y => (G1 y / (2 * √(airyKapG y))) ^ 2) atTop (𝓝 0) := by
          have h4 := (l2.div_const 2).sub l0x
          rw [zero_div, sub_zero] at h4
          refine h4.congr' ?_
          filter_upwards [eventually_gt_atTop 0] with y hy
          have h5 := hJ y hy
          have h6 := airyKapG_pos hy
          rw [div_pow, mul_pow, (hsq y hy).2]
          change G2 y / 2 - y * airyKapG y = _
          field_simp
          linear_combination h5
        have := (Real.continuous_sqrt.tendsto 0).comp t3
        rw [Real.sqrt_zero] at this
        refine squeeze_zero_norm (fun y => ?_) this
        rw [Function.comp, Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
      have := (t2.mul tendsto_airyAi_atTop).sub (t1.mul tendsto_airyAiD_atTop)
      simpa using this
  -- `G/Ai²` is constant
  have hq : ∀ y : ℝ, 0 < y → HasDerivAt (fun y => airyKapG y / Airy.Ai y ^ 2) 0 y := fun y hy => by
    have hA := airyAi_pos_of_nonneg hy.le
    obtain ⟨s0, s1⟩ := hsq y hy
    refine ((g0 y hy).div ((Airy.hasDerivAt_Ai y).pow 2) (pow_ne_zero 2 hA.ne')).congr_deriv ?_
    have h1 := hV y hy
    simp only [Pi.pow_apply]
    rw [← s1]
    generalize √(airyKapG y) = s at *
    field_simp at h1 ⊢
    norm_num
    linear_combination Airy.Ai y * h1
  have hA0 := airyAi_pos_of_nonneg le_rfl
  have hlim : Tendsto (fun y => airyKapG y / Airy.Ai y ^ 2) (𝓝[>] 0) (𝓝 (airyKapG 0 / Airy.Ai 0 ^ 2)) :=
    tendsto_airyKapG_zero.div (((continuous_airyAiReal.tendsto 0).mono_left nhdsWithin_le_nhds).pow 2)
      (by positivity)
  have hc : ∀ u : ℝ, 0 < u → airyKapG u / Airy.Ai u ^ 2 = airyKapG x / Airy.Ai x ^ 2 := fun u hu =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun v hv => (hq v hv).differentiableAt.differentiableWithinAt) (fun v hv => (hq v hv).deriv)
      (mem_Ioi.2 hu) (mem_Ioi.2 hx)
  have h := tendsto_nhds_unique (tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with u hu using (hc u hu).symm)) hlim
  have hA := airyAi_pos_of_nonneg hx.le
  rw [airyKapG_zero, mul_div_assoc, div_self (by positivity), mul_one, div_eq_iff (by positivity)] at h
  exact h

end Azurite.DLMF
