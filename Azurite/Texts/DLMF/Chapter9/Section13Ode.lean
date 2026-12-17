/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section13Conn

@[expose] public section

/-!
# DLMF 9.13.31–9.13.32: the differential and difference equations

With `g(t) = t^{1−p}e^{zt−t³/3}`,
`g′(t) = −(t^{3−p} − z t^{1−p} + (p − 1)t^{−p}) e^{zt−t³/3}`,
so `f(p − 3) − z f(p − 1) + (p − 1)f(p) = −∫ g′` (9.13.32). Along a ray `∫ g′ = −g(vertex)`
(`g` decays at `∞`); the two rays of `𝓛_k` share their vertex, so the boundary terms cancel; for the rays
`𝓘_k` from `0`, `g(0) = 0` (`p ≤ 0`); around `𝓛₀`, `∮ g′ = 0`. Differentiating under the integral,
`∂_z f(z, p) = f(z, p − 1)`, and 9.13.31 is 9.13.32.
-/

open Complex Filter Topology Set MeasureTheory Metric
open scoped Real

namespace Azurite.DLMF

/-- The rays of `𝓛₁, 𝓛₂, 𝓛₃` lie in the cut plane and outside the unit disk. -/
theorem six_geom {a ω : ℂ} (h : (a = -1 ∧ (ω = omegaP ∨ ω = omegaM)) ∨
    (a = -omegaP ∧ (ω = omegaM ∨ ω = 1)) ∨ (a = -omegaM ∧ (ω = 1 ∨ ω = omegaP))) (r : ℝ)
    (hr : 0 ≤ r) : -(a + r * ω) ∈ slitPlane ∧ 1 ≤ ‖a + r * ω‖ := by
  have eP := omegaP_eq_exp_real
  have eM := omegaM_eq_exp_real
  have pm := omegaP_mul_omegaM
  have psq := omegaP_sq
  have msq := omegaM_sq
  rcases h with ⟨rfl, hω⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact ⟨(L1_geom hω hr).1, (L1_geom hω hr).2.2⟩
  · have h := L23_geom (Or.inl rfl) (Or.inl rfl) hr
    rw [← eP] at h
    rw [show -omegaP + r * omegaM = omegaP * (-1 + r * omegaP) by
      linear_combination (-(r : ℂ)) * psq]
    exact h
  · have h := L23_geom (Or.inr rfl) (Or.inl rfl) hr
    rw [← eP] at h
    rw [show -omegaP + r * 1 = omegaP * (-1 + r * omegaM) by linear_combination (-(r : ℂ)) * pm]
    exact h
  · have h := L23_geom (Or.inl rfl) (Or.inr rfl) hr
    rw [← eM] at h
    rw [show -omegaM + r * 1 = omegaM * (-1 + r * omegaP) by linear_combination (-(r : ℂ)) * pm]
    exact h
  · have h := L23_geom (Or.inr rfl) (Or.inr rfl) hr
    rw [← eM] at h
    rw [show -omegaM + r * omegaP = omegaM * (-1 + r * omegaM) by
      linear_combination (-(r : ℂ)) * msq]
    exact h

theorem six_dir {a ω : ℂ} (h : (a = -1 ∧ (ω = omegaP ∨ ω = omegaM)) ∨
    (a = -omegaP ∧ (ω = omegaM ∨ ω = 1)) ∨ (a = -omegaM ∧ (ω = 1 ∨ ω = omegaP))) :
    ω ^ 3 = 1 ∧ ‖ω‖ = 1 := by
  rcases h with ⟨-, rfl | rfl⟩ | ⟨-, rfl | rfl⟩ | ⟨-, rfl | rfl⟩ <;>
    first
    | exact ⟨omegaP_cube, norm_omegaP⟩
    | exact ⟨omegaM_cube, norm_omegaM⟩
    | exact ⟨one_pow 3, norm_one⟩

/-- `t² t^{1−p} = t^{3−p}`. -/
theorem sq_mul_cutPow {t : ℂ} (ht : t ≠ 0) (p : ℂ) : t ^ 2 * cutPow (p - 1) t = cutPow (p - 3) t := by
  rw [sq, mul_assoc, mul_cutPow ht, mul_cutPow ht]; ring_nf

/-- The integrand of 9.13.32: `t^{3−p} − z t^{1−p} + (p − 1)t^{−p}` times `e^{zt−t³/3}`. -/
noncomputable def reidRec (z p : ℂ) (t : ℂ) : ℂ :=
  reidF z (p - 3) t - z * reidF z (p - 1) t + (p - 1) * reidF z p t

theorem hasDerivAt_reidF_rec {t : ℂ} (h : -t ∈ slitPlane) (z p : ℂ) :
    HasDerivAt (reidF z (p - 1)) (-reidRec z p t) t := by
  have ht : t ≠ 0 := fun h0 => by rw [h0, neg_zero] at h; exact slitPlane_ne_zero h rfl
  refine (hasDerivAt_reidF h z (p - 1)).congr_deriv ?_
  have e : t ^ 2 * reidF z (p - 1) t = reidF z (p - 3) t := by
    rw [reidF, ← mul_assoc, sq_mul_cutPow ht, reidF]
  rw [sub_add_cancel, reidRec, e]; ring

/-- **One ray**: `∫_{ray a} (f(p − 3) − z f(p − 1) + (p − 1)f(p)) = a^{1−p}e^{za−a³/3}`. -/
theorem vray_reidRec {z p a ω : ℂ} (hω3 : ω ^ 3 = 1) (hω1 : ‖ω‖ = 1)
    (hgeom : ∀ r : ℝ, 0 ≤ r → -(a + r * ω) ∈ slitPlane ∧ 1 ≤ ‖a + r * ω‖) :
    vray (reidF z (p - 3)) a ω - z * vray (reidF z (p - 1)) a ω + (p - 1) * vray (reidF z p) a ω =
      reidF z (p - 1) a := by
  have cont : ∀ q : ℂ, ContinuousOn (fun r : ℝ => reidF z q (a + r * ω)) (Ici 0) := fun q =>
    (continuousOn_reidF z q).comp (by fun_prop) fun r hr => (hgeom r hr).1
  have hint : ∀ q : ℂ, IntegrableOn (fun r : ℝ => ω * reidF z q (a + r * ω)) (Ioi 0) := fun q =>
    integrableOn_reidRay hω3 hω1 ((cont q).mono Ioi_subset_Ici_self) fun r hr =>
      Or.inl (hgeom r hr.le).2
  have hlin : vray (reidRec z p) a ω = vray (reidF z (p - 3)) a ω - z * vray (reidF z (p - 1)) a ω +
      (p - 1) * vray (reidF z p) a ω := by
    unfold vray
    calc ∫ r in Ioi (0 : ℝ), ω * reidRec z p (a + r * ω)
        = ∫ r in Ioi (0 : ℝ), ((ω * reidF z (p - 3) (a + r * ω) -
            z * (ω * reidF z (p - 1) (a + r * ω))) + (p - 1) * (ω * reidF z p (a + r * ω))) :=
          setIntegral_congr_fun measurableSet_Ioi fun r _ => by simp only [reidRec]; ring
      _ = _ := by
          have i1 : IntegrableOn (fun r : ℝ => ω * reidF z (p - 3) (a + r * ω) -
              z * (ω * reidF z (p - 1) (a + r * ω))) (Ioi 0) := (hint _).sub ((hint _).const_mul z)
          have i2 : IntegrableOn (fun r : ℝ => (p - 1) * (ω * reidF z p (a + r * ω))) (Ioi 0) :=
            (hint _).const_mul _
          have i3 : IntegrableOn (fun r : ℝ => z * (ω * reidF z (p - 1) (a + r * ω))) (Ioi 0) :=
            (hint _).const_mul _
          rw [integral_add i1 i2, integral_sub (hint _) i3,
            integral_const_mul z (fun r : ℝ => ω * reidF z (p - 1) (a + r * ω)),
            integral_const_mul (p - 1) (fun r : ℝ => ω * reidF z p (a + r * ω))]
  have hcg : ContinuousOn (fun r : ℝ => -reidRec z p (a + r * ω)) (Ici 0) := by
    unfold reidRec
    exact (((cont _).sub (continuousOn_const.mul (cont _))).add
      (continuousOn_const.mul (cont _))).neg
  have hig : IntegrableOn (fun r : ℝ => ω * -reidRec z p (a + r * ω)) (Ioi 0) := by
    have := (((hint (p - 3)).sub ((hint (p - 1)).const_mul z)).add ((hint p).const_mul (p - 1))).neg
    refine this.congr_fun (fun r _ => ?_) measurableSet_Ioi
    simp only [reidRec, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
  have tv := tendsto_vray (F := reidF z (p - 1)) (f := fun t => -reidRec z p t)
    (fun r hr => hasDerivAt_reidF_rec (hgeom r hr).1 z p) hcg hig
  obtain ⟨C, hC⟩ := reidF_bound (p - 1) ⌈|(p - 1).re|⌉₊ (Nat.le_ceil _) (norm_nonneg z)
    (norm_nonneg a)
  have hdec : Tendsto (fun R : ℝ => reidF z (p - 1) (a + R * ω)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C)
    filter_upwards [eventually_ge_atTop 0] with R hR
    exact hC z a ω R le_rfl le_rfl hω3 hω1 hR (Or.inl (hgeom R hR).2)
  have hu := tendsto_nhds_unique tv hdec
  have hneg : vray (fun t => -reidRec z p t) a ω = -vray (reidRec z p) a ω := by
    unfold vray; rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    ring
  rw [hneg] at hu
  rw [← hlin]
  linear_combination -hu

/-- **DLMF 9.13.32** for `A₁, A₂, A₃` (all `p ∈ ℂ`): `f(p − 3) − z f(p − 1) + (p − 1)f(p) = 0`. -/
theorem dlmf_9_13_32_A (z p : ℂ) :
    reidA1 z (p - 3) - z * reidA1 z (p - 1) + (p - 1) * reidA1 z p = 0 ∧
    reidA2 z (p - 3) - z * reidA2 z (p - 1) + (p - 1) * reidA2 z p = 0 ∧
    reidA3 z (p - 3) - z * reidA3 z (p - 1) + (p - 1) * reidA3 z p = 0 := by
  have R := fun {a ω : ℂ} (h : (a = -1 ∧ (ω = omegaP ∨ ω = omegaM)) ∨
      (a = -omegaP ∧ (ω = omegaM ∨ ω = 1)) ∨ (a = -omegaM ∧ (ω = 1 ∨ ω = omegaP))) =>
    vray_reidRec (z := z) (p := p) (six_dir h).1 (six_dir h).2 (six_geom h)
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have r1 := R (Or.inl ⟨rfl, Or.inl rfl⟩)
  have r2 := R (Or.inl ⟨rfl, Or.inr rfl⟩)
  have r3 := R (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
  have r4 := R (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
  have r5 := R (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))
  have r6 := R (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))
  refine ⟨?_, ?_, ?_⟩
  · rw [reidA1, reidA1, reidA1]; field_simp; linear_combination r1 - r2
  · rw [reidA2, reidA2, reidA2]; field_simp; linear_combination r3 - r4
  · rw [reidA3, reidA3, reidA3]; field_simp; linear_combination r5 - r6

/-! ### Integer `p`: `B₀`, `B₁`, `B₂`, `B₃` -/

/-- `g(t) = t^{1−p}e^{zt−t³/3}` (integer power) and its derivative. -/
noncomputable def reidPrimD (z : ℂ) (p : ℤ) (t : ℂ) : ℂ :=
  ((1 - p : ℤ) : ℂ) * t ^ (-p) * cexp (z * t - t ^ 3 / 3) +
    t ^ (1 - p) * (cexp (z * t - t ^ 3 / 3) * (z - t ^ 2))

theorem hasDerivAt_reidPrim (z : ℂ) (p : ℤ) {t : ℂ} (h : t ≠ 0 ∨ p ≤ 0) :
    HasDerivAt (fun t => t ^ (1 - p) * cexp (z * t - t ^ 3 / 3)) (reidPrimD z p t) t := by
  have h1 := hasDerivAt_zpow (1 - p) t (by rcases h with h | h; exacts [Or.inl h, Or.inr (by omega)])
  have he : HasDerivAt (fun u => cexp (z * u - u ^ 3 / 3)) (cexp (z * t - t ^ 3 / 3) * (z - t ^ 2)) t := by
    have := (((hasDerivAt_id t).const_mul z).sub ((hasDerivAt_pow 3 t).div_const 3)).cexp
    exact this.congr_deriv (by simp only [Pi.sub_apply, id]; push_cast; ring_nf)
  refine (h1.mul he).congr_deriv ?_
  rw [reidPrimD, show 1 - p - 1 = -p by ring]

/-- Off `0`, `g′ = −(f(p − 3) − z f(p − 1) + (p − 1)f(p))`. -/
theorem reidPrimD_eq {t : ℂ} (ht : t ≠ 0) (z : ℂ) (p : ℤ) :
    reidPrimD z p t = -reidRec z p t := by
  have c3 : (p : ℂ) - 3 = ((p - 3 : ℤ) : ℂ) := by push_cast; ring
  have c1 : (p : ℂ) - 1 = ((p - 1 : ℤ) : ℂ) := by push_cast; ring
  rw [reidRec, c3, c1, reidF_eq_reidEnt ht, reidF_eq_reidEnt ht, reidF_eq_reidEnt ht, reidEnt,
    reidEnt, reidEnt, reidPrimD, show -(p - 3) = (1 - p) + 2 by ring, zpow_add₀ ht,
    show -(p - 1) = 1 - p by ring]
  push_cast
  rw [zpow_ofNat]
  ring

theorem vray0_reidRec (z : ℂ) {p : ℤ} (hp : p ≤ 0) {ω : ℂ} (hω : ω = 1 ∨ ω = omegaP ∨ ω = omegaM) :
    vray (reidF z ((p : ℂ) - 3)) 0 ω - z * vray (reidF z ((p : ℂ) - 1)) 0 ω +
      ((p : ℂ) - 1) * vray (reidF z p) 0 ω = 0 := by
  have h1 : ‖ω‖ = 1 := by
    rcases hω with rfl | rfl | rfl; exacts [norm_one, norm_omegaP, norm_omegaM]
  have h3 : ω ^ 3 = 1 := by
    rcases hω with rfl | rfl | rfl; exacts [one_pow 3, omegaP_cube, omegaM_cube]
  have c3 : (p : ℂ) - 3 = ((p - 3 : ℤ) : ℂ) := by push_cast; ring
  have c1 : (p : ℂ) - 1 = ((p - 1 : ℤ) : ℂ) := by push_cast; ring
  have hint : ∀ q : ℤ, q ≤ 0 → IntegrableOn (fun r : ℝ => ω * reidF z q (0 + r * ω)) (Ioi 0) :=
    fun q hq => dlmf_9_13_27 z hq hω
  have i3 := hint (p - 3) (by omega)
  have i1 := hint (p - 1) (by omega)
  have i0 := hint p hp
  rw [← c3] at i3
  rw [← c1] at i1
  have hne : ∀ r : ℝ, 0 < r → (0 : ℂ) + r * ω ≠ 0 := fun r hr => ray0_ne_zero h1 r hr
  have hlin : vray (reidRec z p) 0 ω = vray (reidF z ((p : ℂ) - 3)) 0 ω -
      z * vray (reidF z ((p : ℂ) - 1)) 0 ω + ((p : ℂ) - 1) * vray (reidF z p) 0 ω := by
    unfold vray
    have j1 : IntegrableOn (fun r : ℝ => ω * reidF z ((p : ℂ) - 3) (0 + r * ω) -
        z * (ω * reidF z ((p : ℂ) - 1) (0 + r * ω))) (Ioi 0) := i3.sub (i1.const_mul z)
    have j2 : IntegrableOn (fun r : ℝ => ((p : ℂ) - 1) * (ω * reidF z p (0 + r * ω))) (Ioi 0) :=
      i0.const_mul _
    have j3 : IntegrableOn (fun r : ℝ => z * (ω * reidF z ((p : ℂ) - 1) (0 + r * ω))) (Ioi 0) :=
      i1.const_mul _
    calc ∫ r in Ioi (0 : ℝ), ω * reidRec z p (0 + r * ω)
        = ∫ r in Ioi (0 : ℝ), ((ω * reidF z ((p : ℂ) - 3) (0 + r * ω) -
            z * (ω * reidF z ((p : ℂ) - 1) (0 + r * ω))) +
              ((p : ℂ) - 1) * (ω * reidF z p (0 + r * ω))) :=
          setIntegral_congr_fun measurableSet_Ioi fun r _ => by simp only [reidRec]; ring
      _ = _ := by
          rw [integral_add j1 j2, integral_sub i3 j3,
            integral_const_mul z (fun r : ℝ => ω * reidF z ((p : ℂ) - 1) (0 + r * ω)),
            integral_const_mul ((p : ℂ) - 1) (fun r : ℝ => ω * reidF z p (0 + r * ω))]
  have hD : vray (reidPrimD z p) 0 ω = -vray (reidRec z p) 0 ω := by
    unfold vray; rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [reidPrimD_eq (hne r hr)]; ring
  have hDc : Continuous (reidPrimD z p) := continuous_iff_continuousAt.2 fun t => by
    have a1 : ContinuousAt (fun t : ℂ => t ^ (-p)) t :=
      ((differentiableAt_zpow (m := -p)).2 (Or.inr (by omega))).continuousAt
    have a2 : ContinuousAt (fun t : ℂ => t ^ (1 - p)) t :=
      ((differentiableAt_zpow (m := 1 - p)).2 (Or.inr (by omega))).continuousAt
    unfold reidPrimD
    exact ((continuousAt_const.mul a1).mul (by fun_prop)).add (a2.mul (by fun_prop))
  have hiD : IntegrableOn (fun r : ℝ => ω * reidPrimD z p (0 + r * ω)) (Ioi 0) := by
    have := ((i3.sub (i1.const_mul z)).add (i0.const_mul ((p : ℂ) - 1))).neg
    refine this.congr_fun (fun r hr => ?_) measurableSet_Ioi
    simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply]
    rw [reidPrimD_eq (hne r hr), reidRec]; ring
  have tv := tendsto_vray (F := fun t => t ^ (1 - p) * cexp (z * t - t ^ 3 / 3))
    (f := reidPrimD z p) (a := 0) (ω := ω) (fun r _ => hasDerivAt_reidPrim z p (Or.inr hp))
    (hDc.comp (by fun_prop)).continuousOn hiD
  obtain ⟨C, hC⟩ := reidEnt_bound z (p := p - 1) (by omega) (K := 0) le_rfl
  have hdec : Tendsto (fun R : ℝ => (0 + R * ω) ^ (1 - p) * cexp (z * (0 + R * ω) - (0 + R * ω) ^ 3 / 3))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C)
    filter_upwards [eventually_ge_atTop 0] with R hR
    have := hC 0 ω R (by simp) h3 h1 hR
    rwa [reidEnt, show -(p - 1) = 1 - p by ring] at this
  have hu := tendsto_nhds_unique tv hdec
  rw [zero_zpow _ (by omega), zero_mul, zero_add] at hu
  rw [← hlin, ← neg_eq_zero, ← hD, hu]

/-- **DLMF 9.13.32** for `B₁, B₂, B₃` (`p = 0, −1, −2, …`). -/
theorem dlmf_9_13_32_B (z : ℂ) {p : ℤ} (hp : p ≤ 0) :
    reidB1 z (p - 3) - z * reidB1 z (p - 1) + (p - 1) * reidB1 z p = 0 ∧
    reidB2 z (p - 3) - z * reidB2 z (p - 1) + (p - 1) * reidB2 z p = 0 ∧
    reidB3 z (p - 3) - z * reidB3 z (p - 1) + (p - 1) * reidB3 z p = 0 := by
  have c3 : ((p - 3 : ℤ) : ℂ) = (p : ℂ) - 3 := by push_cast; ring
  have c1 : ((p - 1 : ℤ) : ℂ) = (p : ℂ) - 1 := by push_cast; ring
  simp only [reidB1, reidB2, reidB3, c3, c1]
  exact ⟨vray0_reidRec z hp (Or.inl rfl), vray0_reidRec z hp (Or.inr (Or.inl rfl)),
    vray0_reidRec z hp (Or.inr (Or.inr rfl))⟩

/-- **DLMF 9.13.32** for `B₀` (`p ∈ ℤ`). -/
theorem dlmf_9_13_32_B0 (z : ℂ) (p : ℤ) :
    reidB0 z (p - 3) - z * reidB0 z (p - 1) + (p - 1) * reidB0 z p = 0 := by
  have c3 : ((p - 3 : ℤ) : ℂ) = (p : ℂ) - 3 := by push_cast; ring
  have c1 : ((p - 1 : ℤ) : ℂ) = (p : ℂ) - 1 := by push_cast; ring
  have i3 := dlmf_9_13_26 z (p - 3)
  have i1 := dlmf_9_13_26 z (p - 1)
  have i0 := dlmf_9_13_26 z p
  rw [c3] at i3
  rw [c1] at i1
  have hzero : (∮ t in C(0, 1), (-1 : ℂ) * reidRec z p t) = 0 := by
    refine circleIntegral.integral_eq_zero_of_hasDerivWithinAt
      (f := fun t => t ^ (1 - p) * cexp (z * t - t ^ 3 / 3)) zero_le_one fun t ht => ?_
    have ht0 : t ≠ 0 := by rintro rfl; simp at ht
    exact ((hasDerivAt_reidPrim z p (Or.inl ht0)).congr_deriv
      (by rw [reidPrimD_eq ht0]; ring)).hasDerivWithinAt
  rw [circleIntegral.integral_const_mul, neg_one_mul, neg_eq_zero] at hzero
  have j1 : CircleIntegrable (fun t => z * reidF z ((p : ℂ) - 1) t) 0 1 := i1.const_mul z
  have j2 : CircleIntegrable (fun t => reidF z ((p : ℂ) - 3) t - z * reidF z ((p : ℂ) - 1) t) 0 1 :=
    IntervalIntegrable.sub i3 j1
  have j3 : CircleIntegrable (fun t => ((p : ℂ) - 1) * reidF z p t) 0 1 := i0.const_mul _
  have hlin : (∮ t in C(0, 1), reidRec z p t) = (∮ t in C(0, 1), reidF z ((p : ℂ) - 3) t) -
      z * (∮ t in C(0, 1), reidF z ((p : ℂ) - 1) t) + ((p : ℂ) - 1) * ∮ t in C(0, 1), reidF z p t := by
    rw [← circleIntegral.integral_const_mul, ← circleIntegral.integral_const_mul,
      ← circleIntegral.integral_sub i3 j1, ← circleIntegral.integral_add j2 j3]
    rfl
  rw [hzero] at hlin
  rw [reidB0, reidB0, reidB0, c3, c1]
  linear_combination (-(2 * π * I)⁻¹) * hlin

/-! ### Differentiation in `z` and 9.13.31 -/

theorem hasDerivAt_reidF_z {t : ℂ} (ht : t ≠ 0) (p z : ℂ) :
    HasDerivAt (fun z => reidF z p t) (reidF z (p - 1) t) z := by
  have he : HasDerivAt (fun z => cexp (z * t - t ^ 3 / 3)) (cexp (z * t - t ^ 3 / 3) * t) z := by
    have := (((hasDerivAt_id z).mul_const t).sub_const (t ^ 3 / 3)).cexp
    simpa using this
  refine (he.const_mul (cutPow p t)).congr_deriv ?_
  rw [reidF, ← mul_cutPow ht]; ring

/-- `∂_z ∫_{ray} t^{−p}e^{zt−t³/3} dt = ∫_{ray} t^{1−p}e^{zt−t³/3} dt`. -/
theorem hasDerivAt_vray_reidF {p a ω : ℂ} (hω3 : ω ^ 3 = 1) (hω1 : ‖ω‖ = 1)
    (hgood : ∀ r : ℝ, 0 < r → a + r * ω ≠ 0 ∧ (1 ≤ ‖a + r * ω‖ ∨ p.re ≤ 0))
    (hcont : ∀ z q : ℂ, (q = p ∨ q = p - 1) →
      ContinuousOn (fun r : ℝ => reidF z q (a + r * ω)) (Ioi 0)) (z₀ : ℂ) :
    HasDerivAt (fun z => vray (reidF z p) a ω) (vray (reidF z₀ (p - 1)) a ω) z₀ := by
  obtain ⟨C, hC⟩ := reidF_bound (p - 1) ⌈|(p - 1).re|⌉₊ (Nat.le_ceil _)
    (by positivity : (0 : ℝ) ≤ ‖z₀‖ + 1) (norm_nonneg a)
  have hbi : Integrable (fun r : ℝ => C * Real.exp (-r)) (volume.restrict (Ioi 0)) := by
    simpa using (exp_neg_integrableOn_Ioi 0 one_pos).const_mul C
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (x₀ := z₀) (F := fun z (r : ℝ) => ω * reidF z p (a + r * ω))
    (F' := fun z (r : ℝ) => ω * reidF z (p - 1) (a + r * ω)) (bound := fun r => C * Real.exp (-r))
    (ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z =>
      (continuousOn_const.mul (hcont z p (Or.inl rfl))).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_reidRay hω3 hω1 (hcont z₀ p (Or.inl rfl)) fun r hr => (hgood r hr).2)
    ((continuousOn_const.mul (hcont z₀ (p - 1) (Or.inr rfl))).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r (hr : 0 < r) z hz => by
      rw [norm_mul, hω1, one_mul]
      have hz' : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have := mem_ball.1 hz
        rw [dist_eq_norm] at this
        linarith [norm_sub_norm_le z z₀]
      exact hC z a ω r hz' le_rfl hω3 hω1 hr.le ((hgood r hr).2.imp_right fun h => by
        simp only [sub_re, one_re]; linarith)))
    hbi
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r (hr : 0 < r) z _ =>
      (hasDerivAt_reidF_z (hgood r hr).1 p z).const_mul ω))
  exact key.2

theorem hasDerivAt_reidA (p z : ℂ) :
    HasDerivAt (fun z => reidA1 z p) (reidA1 z (p - 1)) z ∧
      HasDerivAt (fun z => reidA2 z p) (reidA2 z (p - 1)) z ∧
      HasDerivAt (fun z => reidA3 z p) (reidA3 z (p - 1)) z := by
  have D := fun {a ω : ℂ} (h : (a = -1 ∧ (ω = omegaP ∨ ω = omegaM)) ∨
      (a = -omegaP ∧ (ω = omegaM ∨ ω = 1)) ∨ (a = -omegaM ∧ (ω = 1 ∨ ω = omegaP))) =>
    hasDerivAt_vray_reidF (p := p) (six_dir h).1 (six_dir h).2
      (fun r hr => ⟨fun h0 => by
          have := (six_geom h r hr.le).2; rw [h0, norm_zero] at this; linarith,
        Or.inl (six_geom h r hr.le).2⟩)
      (fun z q _ => (continuousOn_reidF z q).comp (by fun_prop) fun r hr =>
        (six_geom h r (le_of_lt hr)).1) z
  refine ⟨?_, ?_, ?_⟩
  · exact ((D (Or.inl ⟨rfl, Or.inl rfl⟩)).sub (D (Or.inl ⟨rfl, Or.inr rfl⟩))).div_const _
  · exact ((D (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))).sub
      (D (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))).div_const _
  · exact ((D (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))).sub
      (D (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)))).div_const _

theorem hasDerivAt_reidB (z : ℂ) {p : ℤ} (hp : p ≤ 0) :
    HasDerivAt (fun z => reidB1 z p) (reidB1 z (p - 1)) z ∧
      HasDerivAt (fun z => reidB2 z p) (reidB2 z (p - 1)) z ∧
      HasDerivAt (fun z => reidB3 z p) (reidB3 z (p - 1)) z := by
  have c1 : ((p - 1 : ℤ) : ℂ) = (p : ℂ) - 1 := by push_cast; ring
  have D := fun {ω : ℂ} (hω : ω = 1 ∨ ω = omegaP ∨ ω = omegaM) => by
    have h1 : ‖ω‖ = 1 := by
      rcases hω with rfl | rfl | rfl; exacts [norm_one, norm_omegaP, norm_omegaM]
    have h3 : ω ^ 3 = 1 := by
      rcases hω with rfl | rfl | rfl; exacts [one_pow 3, omegaP_cube, omegaM_cube]
    have hω0 : ω ≠ 0 := norm_ne_zero_iff.1 (by rw [h1]; norm_num)
    exact hasDerivAt_vray_reidF (p := (p : ℂ)) (a := 0) h3 h1
      (fun r hr => ⟨ray0_ne_zero h1 r hr, Or.inr (by simp; exact_mod_cast hp)⟩)
      (fun z q hq => by
        rcases hq with rfl | rfl
        · exact continuousOn_B z p ω hω0
        · rw [← c1]; exact continuousOn_B z (p - 1) ω hω0) z
  simp only [reidB1, reidB2, reidB3, c1]
  exact ⟨D (Or.inl rfl), D (Or.inr (Or.inl rfl)), D (Or.inr (Or.inr rfl))⟩

theorem hasDerivAt_reidB0 (z : ℂ) (p : ℤ) :
    HasDerivAt (fun z => reidB0 z p) (reidB0 z (p - 1)) z := by
  have c1 : ((p - 1 : ℤ) : ℂ) = (p : ℂ) - 1 := by push_cast; ring
  set n := ⌈|((p : ℂ) - 1).re|⌉₊
  set K := Real.exp (2 * π * |((p : ℂ) - 1).im|) * 2 ^ n * Real.exp (‖z‖ + 1 + 1 / 3)
  have hne : ∀ θ : ℝ, circleMap 0 1 θ ≠ 0 := fun θ => by simp [circleMap, Complex.exp_ne_zero]
  have hcm : ∀ θ : ℝ, ‖circleMap 0 1 θ‖ = 1 := fun θ => by simp [circleMap]
  have hdc : ∀ θ : ℝ, ‖deriv (circleMap 0 1) θ‖ = 1 := fun θ => by
    rw [deriv_circleMap]; simp [circleMap]
  have hcont : ∀ (w : ℂ) (k : ℤ), Continuous fun θ : ℝ =>
      deriv (circleMap 0 1) θ • reidF w k (circleMap 0 1 θ) := fun w k => by
    simp only [deriv_circleMap, smul_eq_mul]
    refine Continuous.mul (by fun_prop) (continuous_iff_continuousAt.2 fun θ => ?_)
    exact ContinuousAt.comp (g := reidF w k)
      (differentiableAt_reidF_intCast (hne θ) w k).continuousAt (continuous_circleMap 0 1).continuousAt
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc (0 : ℝ) (2 * π))) (x₀ := z)
    (F := fun w (θ : ℝ) => deriv (circleMap 0 1) θ • reidF w p (circleMap 0 1 θ))
    (F' := fun w (θ : ℝ) => deriv (circleMap 0 1) θ • reidF w (p - 1) (circleMap 0 1 θ))
    (bound := fun _ => K) (ball_mem_nhds z one_pos)
    (Eventually.of_forall fun w => (hcont w p).aestronglyMeasurable)
    ((hcont z p).integrableOn_Ioc)
    (by have := (hcont z (p - 1)).aestronglyMeasurable (μ := volume.restrict (Ioc (0 : ℝ) (2 * π)))
        rwa [c1] at this)
    (Eventually.of_forall fun θ w hw => by
      rw [norm_smul, hdc, one_mul, reidF, norm_mul]
      have hw' : ‖w‖ ≤ ‖z‖ + 1 := by
        have := mem_ball.1 hw
        rw [dist_eq_norm] at this
        linarith [norm_sub_norm_le w z]
      have h1 := norm_cutPow_le ((p : ℂ) - 1) (circleMap 0 1 θ) n (Nat.le_ceil _) (Or.inl (hcm θ).ge)
      rw [hcm] at h1
      have h2 := norm_cexp_reid_le w (circleMap 0 1 θ)
      rw [hcm, mul_one] at h2
      have h3 : -((circleMap 0 1 θ) ^ 3).re / 3 ≤ 1 / 3 := by
        have := abs_re_le_norm ((circleMap 0 1 θ) ^ 3)
        rw [norm_pow, hcm, one_pow] at this
        linarith [neg_abs_le ((circleMap 0 1 θ) ^ 3).re]
      have h4 : Real.exp (‖w‖ - ((circleMap 0 1 θ) ^ 3).re / 3) ≤ Real.exp (‖z‖ + 1 + 1 / 3) :=
        Real.exp_le_exp.2 (by linarith)
      have h5 : (1 + 1 : ℝ) ^ n = 2 ^ n := by norm_num
      rw [h5] at h1
      calc ‖cutPow ((p : ℂ) - 1) (circleMap 0 1 θ)‖ *
            ‖cexp (w * circleMap 0 1 θ - circleMap 0 1 θ ^ 3 / 3)‖
          ≤ (Real.exp (2 * π * |((p : ℂ) - 1).im|) * 2 ^ n) * Real.exp (‖z‖ + 1 + 1 / 3) :=
            mul_le_mul h1 (h2.trans h4) (norm_nonneg _) (by positivity)
        _ = K := rfl)
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    (Eventually.of_forall fun θ w _ => by
      have := (hasDerivAt_reidF_z (hne θ) (p : ℂ) w).const_smul (deriv (circleMap 0 1) θ)
      exact this)
  have e : ∀ (w : ℂ) (k : ℂ), (∮ t in C(0, 1), reidF w k t) =
      ∫ θ in Ioc (0 : ℝ) (2 * π), deriv (circleMap 0 1) θ • reidF w k (circleMap 0 1 θ) :=
    fun w k => by
      rw [circleIntegral, intervalIntegral.integral_of_le (by positivity)]
  have h2 := key.2.const_mul (2 * π * I)⁻¹
  simp only [reidB0]
  rw [c1, e]
  convert h2 using 2
  rw [e]

/-- From `∂_z f(z, q) = f(z, q − 1)` and 9.13.32 to the ODE 9.13.31. -/
theorem ode_of_deriv {f : ℂ → ℂ → ℂ} (hd : ∀ q z, HasDerivAt (fun z => f z q) (f z (q - 1)) z)
    (p z : ℂ) (hrec : f z (p - 3) - z * f z (p - 1) + (p - 1) * f z p = 0) :
    deriv (deriv (deriv fun z => f z p)) z - z * deriv (fun z => f z p) z + (p - 1) * f z p = 0 := by
  have d : ∀ q, deriv (fun z => f z q) = fun z => f z (q - 1) := fun q => funext fun z => (hd q z).deriv
  rw [d, d, d, show p - 1 - 1 - 1 = p - 3 by ring]
  exact hrec

/-- **DLMF 9.13.31** for `A₁, A₂, A₃`: `w‴ − zw′ + (p − 1)w = 0`. -/
theorem dlmf_9_13_31_A (p z : ℂ) :
    deriv (deriv (deriv fun z => reidA1 z p)) z - z * deriv (fun z => reidA1 z p) z +
        (p - 1) * reidA1 z p = 0 ∧
    deriv (deriv (deriv fun z => reidA2 z p)) z - z * deriv (fun z => reidA2 z p) z +
        (p - 1) * reidA2 z p = 0 ∧
    deriv (deriv (deriv fun z => reidA3 z p)) z - z * deriv (fun z => reidA3 z p) z +
        (p - 1) * reidA3 z p = 0 :=
  ⟨ode_of_deriv (fun q z => (hasDerivAt_reidA q z).1) p z (dlmf_9_13_32_A z p).1,
    ode_of_deriv (fun q z => (hasDerivAt_reidA q z).2.1) p z (dlmf_9_13_32_A z p).2.1,
    ode_of_deriv (fun q z => (hasDerivAt_reidA q z).2.2) p z (dlmf_9_13_32_A z p).2.2⟩

/-- The ODE from the derivative relation for integer-indexed families. -/
theorem ode_of_deriv_int {f : ℂ → ℤ → ℂ} {p : ℤ}
    (hd : ∀ q : ℤ, q ≤ p → ∀ z, HasDerivAt (fun z => f z q) (f z (q - 1)) z)
    (z : ℂ) (hrec : f z (p - 3) - z * f z (p - 1) + (p - 1) * f z p = 0) :
    deriv (deriv (deriv fun z => f z p)) z - z * deriv (fun z => f z p) z + (p - 1) * f z p = 0 := by
  have d : ∀ q, q ≤ p → deriv (fun z => f z q) = fun z => f z (q - 1) :=
    fun q hq => funext fun z => (hd q hq z).deriv
  rw [d p le_rfl, d (p - 1) (by omega), d (p - 1 - 1) (by omega),
    show p - 1 - 1 - 1 = p - 3 by ring]
  exact hrec

/-- **DLMF 9.13.31** for `B₁, B₂, B₃` (`p = 0, −1, −2, …`) and for `B₀` (`p ∈ ℤ`). -/
theorem dlmf_9_13_31_B (z : ℂ) (p : ℤ) :
    deriv (deriv (deriv fun z => reidB0 z p)) z - z * deriv (fun z => reidB0 z p) z +
        (p - 1) * reidB0 z p = 0 ∧
    (p ≤ 0 →
      (deriv (deriv (deriv fun z => reidB1 z p)) z - z * deriv (fun z => reidB1 z p) z +
          (p - 1) * reidB1 z p = 0 ∧
      deriv (deriv (deriv fun z => reidB2 z p)) z - z * deriv (fun z => reidB2 z p) z +
          (p - 1) * reidB2 z p = 0 ∧
      deriv (deriv (deriv fun z => reidB3 z p)) z - z * deriv (fun z => reidB3 z p) z +
          (p - 1) * reidB3 z p = 0)) := by
  refine ⟨ode_of_deriv_int (fun q _ z => hasDerivAt_reidB0 z q) z (dlmf_9_13_32_B0 z p),
    fun hp => ⟨?_, ?_, ?_⟩⟩
  · exact ode_of_deriv_int (fun q hq z => (hasDerivAt_reidB z (hq.trans hp)).1) z
      (dlmf_9_13_32_B z hp).1
  · exact ode_of_deriv_int (fun q hq z => (hasDerivAt_reidB z (hq.trans hp)).2.1) z
      (dlmf_9_13_32_B z hp).2.1
  · exact ode_of_deriv_int (fun q hq z => (hasDerivAt_reidB z (hq.trans hp)).2.2) z
      (dlmf_9_13_32_B z hp).2.2

end Azurite.DLMF
