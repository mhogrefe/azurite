/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section18ThetaAsymp
public import Azurite.Texts.DLMF.Chapter10.Section18Theta
public import Azurite.Texts.DLMF.Chapter10.Section6
public import Azurite.Texts.DLMF.Chapter10.Section5

@[expose] public section

/-!
# DLMF §10.21(i)–(ii): real zeros through the phase function

For `ν ≥ 0` and `x > 0`, `J_ν(x) + iY_ν(x) = M_ν(x)e^{iθ_ν(x)}` (10.18.1) with `θ_ν` continuous,
strictly increasing from `−π/2` (at `0+`, 10.18.3) to `∞` (10.18.18). Hence the cylinder function
`𝒞_ν(x) = J_ν(x)cos πt + Y_ν(x)sin πt = M_ν(x)cos(θ_ν(x) − πt)` (10.21.4) vanishes exactly where
`θ_ν(x) ∈ πt + π/2 + πℤ`, and **`besselRho ν t`** `= ρ_ν(t) := θ_ν⁻¹(πt − π/2)` (`t > 0`),
`ρ_ν(0) = 0`, enumerates all of them: the positive zeros of `𝒞_ν` are `ρ_ν(t + k)`, `k ∈ ℤ`,
`t + k > 0` (`cylinderCt_eq_zero_iff`). So `j_{ν,m} = ρ_ν(m)`, `y_{ν,m} = ρ_ν(m − ½)` (10.21.8)
are the `m`-th positive zeros of `J_ν`, `Y_ν` (`dlmf_10_21_i_J`, `dlmf_10_21_i_Y`), with
`θ_ν(j_{ν,m}) = (m − ½)π`, `θ_ν(y_{ν,m}) = (m − 1)π` (10.21.12). The derivative
`𝒞′_ν(ρ_ν(t)) = 2/(πρM_ν(ρ)) = (½ρ dρ/dt)^{−1/2}` (10.21.10) comes from the Wronskian 10.5.2.

Also: 10.21.5–10.21.6 at any zero in the cut plane, and the simplicity of the zeros of every
nontrivial cylinder function and of its derivative (except `z = ±ν`) (`dlmf_10_21_i_simple`).
-/

open Filter Topology Set Complex
open scoped Real

namespace Azurite.DLMF

/-! ### The range of `θ_ν` -/

section theta

variable {ν : ℝ}

theorem neg_pi_div_two_lt_besselTheta (hν : 0 ≤ ν) {x : ℝ} (hx : 0 < x) :
    -(π / 2) < besselTheta ν x := by
  have hx2 : 0 < x / 2 := by linarith
  have hlt := strictMonoOn_besselTheta hν (mem_Ioi.2 hx2) (mem_Ioi.2 hx) (by linarith)
  have hle : -(π / 2) ≤ besselTheta ν (x / 2) := by
    refine le_of_tendsto (dlmf_10_18_3 hν).1 ?_
    filter_upwards [Ioo_mem_nhdsGT hx2] with y hy
    exact (strictMonoOn_besselTheta hν (mem_Ioi.2 hy.1) (mem_Ioi.2 hx2) hy.2).le
  linarith

theorem tendsto_besselTheta_atTop (hν : 0 ≤ ν) : Tendsto (besselTheta ν) atTop atTop :=
  ((tendsto_besselTheta_sub hν).add_atTop tendsto_id).congr fun _x => sub_add_cancel _ _

theorem exists_besselTheta_eq (hν : 0 ≤ ν) {c : ℝ} (hc : -(π / 2) < c) :
    ∃ x, 0 < x ∧ besselTheta ν x = c := by
  obtain ⟨a, ha0, hac⟩ : ∃ a : ℝ, 0 < a ∧ besselTheta ν a < c :=
    (eventually_pos_nhdsGT.and ((dlmf_10_18_3 hν).1.eventually (eventually_lt_nhds hc))).exists
  obtain ⟨b, hab, hcb⟩ : ∃ b, a ≤ b ∧ c < besselTheta ν b :=
    ((eventually_ge_atTop a).and
      ((tendsto_besselTheta_atTop hν).eventually (eventually_gt_atTop c))).exists
  have hcont : ContinuousOn (besselTheta ν) (Icc a b) :=
    (continuousOn_besselTheta ν hν).mono fun y hy => mem_Ioi.2 (lt_of_lt_of_le ha0 hy.1)
  obtain ⟨x, hx, hxc⟩ := intermediate_value_Icc hab hcont ⟨hac.le, hcb.le⟩
  exact ⟨x, ha0.trans_le hx.1, hxc⟩

end theta

/-! ### `ρ_ν(t)` -/

theorem neg_pi_div_two_lt_of_pos {t : ℝ} (ht : 0 < t) : -(π / 2) < π * t - π / 2 := by
  have := mul_pos Real.pi_pos ht; linarith

/-- `ρ_ν(t) = θ_ν⁻¹(πt − π/2)` for `t > 0` (`ν ≥ 0`), `ρ_ν(t) = 0` for `t ≤ 0` (10.21.7). -/
noncomputable def besselRho (ν t : ℝ) : ℝ :=
  if h : 0 ≤ ν ∧ 0 < t then Classical.choose (exists_besselTheta_eq h.1 (neg_pi_div_two_lt_of_pos h.2))
  else 0

section rho

variable {ν : ℝ}

theorem besselRho_spec (hν : 0 ≤ ν) {t : ℝ} (ht : 0 < t) :
    0 < besselRho ν t ∧ besselTheta ν (besselRho ν t) = π * t - π / 2 := by
  rw [besselRho, dite_eq_left ⟨hν, ht⟩]
  exact Classical.choose_spec (exists_besselTheta_eq hν (neg_pi_div_two_lt_of_pos ht))

theorem besselRho_pos (hν : 0 ≤ ν) {t : ℝ} (ht : 0 < t) : 0 < besselRho ν t :=
  (besselRho_spec hν ht).1

theorem besselRho_eq_iff (hν : 0 ≤ ν) {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    besselRho ν t = x ↔ besselTheta ν x = π * t - π / 2 := by
  obtain ⟨h0, h1⟩ := besselRho_spec hν ht
  constructor
  · rintro rfl; exact h1
  · intro h; exact (strictMonoOn_besselTheta hν).injOn (mem_Ioi.2 h0) (mem_Ioi.2 hx) (h1.trans h.symm)

theorem besselRho_of_nonpos {t : ℝ} (ht : t ≤ 0) : besselRho ν t = 0 := by
  rw [besselRho, dite_eq_right]; rintro ⟨-, h⟩; linarith

/-- Every `x > 0` is `ρ_ν(t)` for `t = (θ_ν(x) + π/2)/π > 0`. -/
theorem exists_besselRho_eq (hν : 0 ≤ ν) {x : ℝ} (hx : 0 < x) :
    ∃ t, 0 < t ∧ besselRho ν t = x := by
  have hθ := neg_pi_div_two_lt_besselTheta hν hx
  have ht : 0 < (besselTheta ν x + π / 2) / π := div_pos (by linarith) Real.pi_pos
  refine ⟨_, ht, (besselRho_eq_iff hν ht hx).2 ?_⟩
  field_simp; ring

theorem strictMonoOn_besselRho (hν : 0 ≤ ν) : StrictMonoOn (besselRho ν) (Ici 0) := by
  intro s hs t ht hst
  have hs' : 0 ≤ s := hs
  have ht0 : 0 < t := lt_of_le_of_lt hs' hst
  obtain ⟨ht1, ht2⟩ := besselRho_spec hν ht0
  rcases hs'.lt_or_eq with hs0 | hs0
  · obtain ⟨hs1, hs2⟩ := besselRho_spec hν hs0
    refine ((strictMonoOn_besselTheta hν).lt_iff_lt (mem_Ioi.2 hs1) (mem_Ioi.2 ht1)).1 ?_
    rw [hs2, ht2]; have := mul_lt_mul_of_pos_left hst Real.pi_pos; linarith
  · rw [← hs0, besselRho_of_nonpos le_rfl]; exact ht1

/-- `ρ_ν` is continuous on `[0, ∞)` (DLMF: "regarded as continuous functions of `t`"). -/
theorem continuousOn_besselRho (hν : 0 ≤ ν) : ContinuousOn (besselRho ν) (Ici 0) := by
  intro t₀ ht₀
  have hmono := (strictMonoOn_besselRho hν).monotoneOn
  rcases (show (0 : ℝ) ≤ t₀ from ht₀).lt_or_eq with h | h
  · have hρ := besselRho_pos hν h
    refine (continuousAt_of_monotoneOn_of_exists_between (s := Ioi 0)
      (hmono.mono Ioi_subset_Ici_self) (Ioi_mem_nhds h) (fun b hb => ?_) (fun b hb => ?_)).continuousWithinAt
    · have hm : max b 0 < besselRho ν t₀ := max_lt hb hρ
      obtain ⟨c, hc, hcx⟩ := exists_besselRho_eq hν
        (show 0 < (max b 0 + besselRho ν t₀) / 2 by linarith [le_max_right b 0])
      refine ⟨c, hc, ?_⟩
      rw [hcx]; constructor <;> linarith [le_max_left b 0]
    · obtain ⟨c, hc, hcx⟩ := exists_besselRho_eq hν
        (show 0 < (besselRho ν t₀ + b) / 2 by linarith)
      refine ⟨c, hc, ?_⟩
      rw [hcx]; constructor <;> linarith
  · subst h
    refine continuousWithinAt_right_of_monotoneOn_of_exists_between hmono self_mem_nhdsWithin
      fun b hb => ?_
    rw [besselRho_of_nonpos le_rfl] at hb ⊢
    obtain ⟨c, hc, hcx⟩ := exists_besselRho_eq hν (show 0 < b / 2 by linarith)
    exact ⟨c, mem_Ici.2 hc.le, by rw [hcx]; constructor <;> linarith⟩

end rho

/-! ### The cylinder function `𝒞_ν(z) = J_ν(z)cos πt + Y_ν(z)sin πt` -/

/-- DLMF 10.21.4. -/
noncomputable def cylinderCt (ν t : ℝ) (z : ℂ) : ℂ :=
  cylinderC (Real.cos (π * t) : ℂ) (Real.sin (π * t) : ℂ) ν z

/-- **DLMF 10.21.4**. -/
theorem dlmf_10_21_4 (ν t : ℝ) (z : ℂ) :
    cylinderCt ν t z = besselJ ν z * Real.cos (π * t) + besselY ν z * Real.sin (π * t) := by
  simp only [cylinderCt, cylinderC]; ring

theorem cylinderCt_zero (ν : ℝ) (z : ℂ) : cylinderCt ν 0 z = besselJ ν z := by
  simp [dlmf_10_21_4]

theorem cylinderCt_half (ν : ℝ) (z : ℂ) : cylinderCt ν (1 / 2) z = besselY ν z := by
  rw [dlmf_10_21_4, show π * (1 / 2 : ℝ) = π / 2 by ring, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- `𝒞_ν(x) = M_ν(x)cos(θ_ν(x) − πt)` for `x > 0`. -/
theorem cylinderCt_ofReal {ν : ℝ} (hν : 0 ≤ ν) (t : ℝ) {x : ℝ} (hx : 0 < x) :
    cylinderCt ν t x = ((besselM ν x * Real.cos (besselTheta ν x - π * t) : ℝ) : ℂ) := by
  rw [dlmf_10_21_4, (dlmf_10_18_4 hν hx).1, (dlmf_10_18_4 hν hx).2, Real.cos_sub]
  push_cast; ring

/-- **The positive zeros of `𝒞_ν` are the `ρ_ν(t + k)`, `k ∈ ℤ`, `t + k > 0`.** -/
theorem cylinderCt_eq_zero_iff {ν : ℝ} (hν : 0 ≤ ν) (t : ℝ) {x : ℝ} (hx : 0 < x) :
    cylinderCt ν t x = 0 ↔ ∃ k : ℤ, 0 < t + k ∧ x = besselRho ν (t + k) := by
  have hM := besselM_pos ν hx
  rw [cylinderCt_ofReal hν t hx, ofReal_eq_zero, mul_eq_zero, or_iff_right hM.ne',
    Real.cos_eq_zero_iff]
  have hθ := neg_pi_div_two_lt_besselTheta hν hx
  constructor
  · rintro ⟨k, hk⟩
    have htk : 0 < t + (k + 1 : ℤ) := by
      push_cast
      have : 0 < π * (t + (k + 1)) := by nlinarith [Real.pi_pos]
      exact pos_of_mul_pos_right this Real.pi_pos.le
    refine ⟨k + 1, htk, ((besselRho_eq_iff hν htk hx).2 ?_).symm⟩
    push_cast; linarith
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k - 1, ?_⟩
    rw [(besselRho_spec hν hk).2]; push_cast; ring

/-! ### `j_{ν,m}`, `y_{ν,m}` -/

/-- `j_{ν,m}`, the `m`-th positive zero of `J_ν` (`m ≥ 1`, `ν ≥ 0`): `ρ_ν(m)` (10.21.8). -/
noncomputable def besselJZero (ν : ℝ) (m : ℕ) : ℝ := besselRho ν m

/-- `y_{ν,m}`, the `m`-th positive zero of `Y_ν` (`m ≥ 1`, `ν ≥ 0`): `ρ_ν(m − ½)` (10.21.8). -/
noncomputable def besselYZero (ν : ℝ) (m : ℕ) : ℝ := besselRho ν (m - 1 / 2)

/-- **`j_{ν,m}` is the `m`-th positive zero of `J_ν`**: the `j_{ν,m}`, `m ≥ 1`, are zeros, strictly
increasing, and every positive zero is one of them. -/
theorem dlmf_10_21_i_J {ν : ℝ} (hν : 0 ≤ ν) :
    (∀ m : ℕ, 1 ≤ m → 0 < besselJZero ν m ∧ besselJ ν (besselJZero ν m) = 0) ∧
      StrictMono (fun m : ℕ => besselJZero ν (m + 1)) ∧
      ∀ x : ℝ, 0 < x → besselJ ν x = 0 → ∃ m : ℕ, 1 ≤ m ∧ x = besselJZero ν m := by
  refine ⟨fun m hm => ?_, fun a b hab => ?_, fun x hx h => ?_⟩
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    refine ⟨besselRho_pos hν hm', ?_⟩
    rw [← cylinderCt_zero, show besselJZero ν m = besselRho ν m from rfl,
      cylinderCt_eq_zero_iff hν 0 (besselRho_pos hν hm')]
    exact ⟨m, by simpa using hm', by simp⟩
  · refine strictMonoOn_besselRho hν (mem_Ici.2 (by positivity)) (mem_Ici.2 (by positivity)) ?_
    push_cast; exact_mod_cast Nat.succ_lt_succ hab
  · rw [← cylinderCt_zero, cylinderCt_eq_zero_iff hν 0 hx] at h
    obtain ⟨k, hk, rfl⟩ := h
    rw [zero_add] at hk ⊢
    have hk' : 0 < k := by exact_mod_cast hk
    refine ⟨k.toNat, by omega, ?_⟩
    rw [besselJZero]; congr 1; exact_mod_cast (Int.toNat_of_nonneg hk'.le).symm

/-- **`y_{ν,m}` is the `m`-th positive zero of `Y_ν`.** -/
theorem dlmf_10_21_i_Y {ν : ℝ} (hν : 0 ≤ ν) :
    (∀ m : ℕ, 1 ≤ m → 0 < besselYZero ν m ∧ besselY ν (besselYZero ν m) = 0) ∧
      StrictMono (fun m : ℕ => besselYZero ν (m + 1)) ∧
      ∀ x : ℝ, 0 < x → besselY ν x = 0 → ∃ m : ℕ, 1 ≤ m ∧ x = besselYZero ν m := by
  refine ⟨fun m hm => ?_, fun a b hab => ?_, fun x hx h => ?_⟩
  · have hm' : (0 : ℝ) < m - 1 / 2 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    refine ⟨besselRho_pos hν hm', ?_⟩
    rw [← cylinderCt_half, show besselYZero ν m = besselRho ν (m - 1 / 2) from rfl,
      cylinderCt_eq_zero_iff hν _ (besselRho_pos hν hm')]
    refine ⟨m - 1, by push_cast; linarith, ?_⟩
    congr 1; push_cast; ring
  · have ha : (0 : ℝ) ≤ (a + 1 : ℕ) - 1 / 2 := by push_cast; linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
    have hb : (0 : ℝ) ≤ (b + 1 : ℕ) - 1 / 2 := by push_cast; linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
    refine strictMonoOn_besselRho hν (mem_Ici.2 ha) (mem_Ici.2 hb) ?_
    have : (a : ℝ) < b := by exact_mod_cast hab
    push_cast; linarith
  · rw [← cylinderCt_half, cylinderCt_eq_zero_iff hν _ hx] at h
    obtain ⟨k, hk, rfl⟩ := h
    have hk' : 0 ≤ k := by
      by_contra hneg
      have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      linarith
    refine ⟨(k + 1).toNat, by omega, ?_⟩
    simp only [besselYZero]; congr 1
    rw [show ((k + 1).toNat : ℝ) = ((k + 1 : ℤ) : ℝ) by exact_mod_cast Int.toNat_of_nonneg (by omega)]
    push_cast; ring

/-- **DLMF 10.21.7** (first part) and **10.21.8**. -/
theorem dlmf_10_21_8 (ν : ℝ) (m : ℕ) :
    besselRho ν 0 = 0 ∧ besselJZero ν m = besselRho ν m ∧
      besselYZero ν m = besselRho ν (m - 1 / 2) :=
  ⟨besselRho_of_nonpos le_rfl, rfl, rfl⟩

/-- **DLMF 10.21.12**: `θ_ν(j_{ν,m}) = (m − ½)π`, `θ_ν(y_{ν,m}) = (m − 1)π`. -/
theorem dlmf_10_21_12 {ν : ℝ} (hν : 0 ≤ ν) {m : ℕ} (hm : 1 ≤ m) :
    besselTheta ν (besselJZero ν m) = (m - 1 / 2) * π ∧
      besselTheta ν (besselYZero ν m) = (m - 1) * π := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [besselJZero, besselYZero, (besselRho_spec hν (by linarith)).2,
    (besselRho_spec hν (by linarith)).2]
  constructor <;> ring

/-! ### 10.21.5, 10.21.6 -/

theorem cylinderCt_sub_one (ν t : ℝ) (z : ℂ) :
    cylinderCt (ν - 1) t z = cylinderC (Real.cos (π * t) : ℂ) (Real.sin (π * t) : ℂ) ((ν : ℂ) - 1) z := by
  rw [cylinderCt]; push_cast; rfl

theorem cylinderCt_add_one (ν t : ℝ) (z : ℂ) :
    cylinderCt (ν + 1) t z = cylinderC (Real.cos (π * t) : ℂ) (Real.sin (π * t) : ℂ) ((ν : ℂ) + 1) z := by
  rw [cylinderCt]; push_cast; rfl

/-- **DLMF 10.21.5**: at a zero `ρ` of `𝒞_ν`, `𝒞′_ν(ρ) = 𝒞_{ν−1}(ρ) = −𝒞_{ν+1}(ρ)`. -/
theorem dlmf_10_21_5 (ν t : ℝ) {ρ : ℂ} (hρ : ρ ∈ slitPlane) (h0 : cylinderCt ν t ρ = 0) :
    deriv (cylinderCt ν t) ρ = cylinderCt (ν - 1) t ρ ∧
      deriv (cylinderCt ν t) ρ = -cylinderCt (ν + 1) t ρ := by
  have h := dlmf_10_6_2 (Real.cos (π * t) : ℂ) (Real.sin (π * t) : ℂ) ν hρ
  have h0' : cylinderC (Real.cos (π * t) : ℂ) (Real.sin (π * t) : ℂ) ν ρ = 0 := h0
  rw [cylinderCt_sub_one, cylinderCt_add_one]
  change deriv (cylinderC _ _ _) ρ = _ ∧ deriv (cylinderC _ _ _) ρ = _
  rw [h0', mul_zero] at h
  exact ⟨by rw [h.1, sub_zero], by rw [h.2, add_zero]⟩

/-- **DLMF 10.21.6**: at a zero `σ` of `𝒞′_ν` (`ν ≠ 0`),
`𝒞_ν(σ) = (σ/ν)𝒞_{ν−1}(σ) = (σ/ν)𝒞_{ν+1}(σ)`. -/
theorem dlmf_10_21_6 {ν : ℝ} (hν : ν ≠ 0) (t : ℝ) {σ : ℂ} (hσ : σ ∈ slitPlane)
    (h0 : deriv (cylinderCt ν t) σ = 0) :
    cylinderCt ν t σ = σ / ν * cylinderCt (ν - 1) t σ ∧
      cylinderCt ν t σ = σ / ν * cylinderCt (ν + 1) t σ := by
  have h := dlmf_10_6_2 (Real.cos (π * t) : ℂ) (Real.sin (π * t) : ℂ) ν hσ
  have h0' : deriv (cylinderC (Real.cos (π * t) : ℂ) (Real.sin (π * t) : ℂ) ν) σ = 0 := h0
  rw [h0'] at h
  have hσ0 : σ ≠ 0 := slitPlane_ne_zero hσ
  have hν0 : (ν : ℂ) ≠ 0 := ofReal_ne_zero.2 hν
  rw [cylinderCt_sub_one, cylinderCt_add_one]
  change cylinderC _ _ _ σ = _ ∧ cylinderC _ _ _ σ = _
  have e1 : cylinderC (Real.cos (π * t) : ℂ) (Real.sin (π * t) : ℂ) ((ν : ℂ) - 1) σ =
      ν / σ * cylinderC (Real.cos (π * t) : ℂ) (Real.sin (π * t) : ℂ) ν σ := by
    linear_combination -h.1
  have e2 : cylinderC (Real.cos (π * t) : ℂ) (Real.sin (π * t) : ℂ) ((ν : ℂ) + 1) σ =
      ν / σ * cylinderC (Real.cos (π * t) : ℂ) (Real.sin (π * t) : ℂ) ν σ := by
    linear_combination h.2
  rw [e1, e2]
  constructor <;> field_simp

/-! ### Simplicity -/

/-- Zeros of a nontrivial cylinder function are simple (in the cut plane). -/
theorem cylinderC_deriv_ne_zero {A B : ℂ} (hAB : A ≠ 0 ∨ B ≠ 0) (ν : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) (h0 : cylinderC A B ν z = 0) : deriv (cylinderC A B ν) z ≠ 0 := by
  intro hd
  rw [deriv_cylinderC_add A B ν hz, h0, mul_zero, zero_sub, neg_eq_zero] at hd
  have hW := dlmf_10_5_2_cross ν (slitPlane_ne_zero hz)
  have hW0 : (2 : ℂ) / (π * z) ≠ 0 :=
    div_ne_zero two_ne_zero (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) (slitPlane_ne_zero hz))
  simp only [cylinderC] at h0 hd
  rcases hAB with hA | hB
  · apply hA
    have : A * (2 / (π * z)) = 0 := by
      linear_combination (-A) * hW + besselY ν z * hd - besselY (ν + 1) z * h0
    exact (mul_eq_zero.1 this).resolve_right hW0
  · apply hB
    have : B * (2 / (π * z)) = 0 := by
      linear_combination besselJ (ν + 1) z * h0 - besselJ ν z * hd - B * hW
    exact (mul_eq_zero.1 this).resolve_right hW0

/-- Zeros of the derivative of a nontrivial cylinder function are simple, except at `z = ±ν`. -/
theorem cylinderC_deriv2_ne_zero {A B : ℂ} (hAB : A ≠ 0 ∨ B ≠ 0) (ν : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) (hzν : z ^ 2 ≠ ν ^ 2) (h0 : deriv (cylinderC A B ν) z = 0) :
    deriv (deriv (cylinderC A B ν)) z ≠ 0 := by
  intro hd
  have hode := (isODESolution_cylinderC A B ν).2 z hz
  rw [h0, hd, mul_zero, zero_add, zero_add] at hode
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hq : (1 - ν ^ 2 / z ^ 2) ≠ 0 := by
    intro h; apply hzν; field_simp at h; linear_combination h
  exact cylinderC_deriv_ne_zero hAB ν hz ((mul_eq_zero.1 hode).resolve_left hq) h0

/-- **Simplicity (§10.21(i))**: the zeros of any nontrivial cylinder function in the cut plane are
simple, and so are those of its derivative except possibly `z = ±ν`. -/
theorem dlmf_10_21_i_simple {A B : ℂ} (hAB : A ≠ 0 ∨ B ≠ 0) (ν : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    (cylinderC A B ν z = 0 → deriv (cylinderC A B ν) z ≠ 0) ∧
      (z ^ 2 ≠ ν ^ 2 → deriv (cylinderC A B ν) z = 0 → deriv (deriv (cylinderC A B ν)) z ≠ 0) :=
  ⟨cylinderC_deriv_ne_zero hAB ν hz, cylinderC_deriv2_ne_zero hAB ν hz⟩

/-! ### 10.21.10 for `ρ_ν` -/

/-- `𝒞′_ν(ρ_ν(t)) = 2/(πρM_ν(ρ))`. -/
theorem deriv_cylinderCt_besselRho {ν : ℝ} (hν : 0 ≤ ν) {t : ℝ} (ht : 0 < t) :
    deriv (cylinderCt ν t) (besselRho ν t) =
      ((2 / (π * besselRho ν t * besselM ν (besselRho ν t)) : ℝ) : ℂ) := by
  obtain ⟨hρ, hθ⟩ := besselRho_spec hν ht
  set ρ := besselRho ν t
  have hs : (ρ : ℂ) ∈ slitPlane := ofReal_mem_slitPlane_pos hρ
  have hM := besselM_pos ν hρ
  have hJ := (dlmf_10_18_4 hν hρ).1
  have hY := (dlmf_10_18_4 hν hρ).2
  rw [hθ, show π * t - π / 2 = -(π / 2 - π * t) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
    at hJ
  rw [hθ, show π * t - π / 2 = -(π / 2 - π * t) by ring, Real.sin_neg, Real.sin_pi_div_two_sub]
    at hY
  have hW := dlmf_10_5_2_cross (ν : ℂ) (slitPlane_ne_zero hs)
  change deriv (cylinderC _ _ _) _ = _
  rw [deriv_cylinderC_add _ _ _ hs]
  have h0 : cylinderC (Real.cos (π * t) : ℂ) (Real.sin (π * t) : ℂ) ν ρ = 0 := by
    simp only [cylinderC, hJ, hY]; push_cast; ring
  rw [h0, mul_zero, zero_sub]
  simp only [cylinderC]
  rw [hJ, hY] at hW
  have hMc : (besselM ν ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hM.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hρc : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  push_cast at hW ⊢
  field_simp
  field_simp at hW
  linear_combination hW

/-- `dρ_ν/dt = π²ρM_ν(ρ)²/2`. -/
theorem hasDerivAt_besselRho {ν : ℝ} (hν : 0 ≤ ν) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (besselRho ν)
      (π ^ 2 * besselRho ν t * besselM ν (besselRho ν t) ^ 2 / 2) t := by
  obtain ⟨hρ, hθ⟩ := besselRho_spec hν ht
  have hM := besselM_pos ν hρ
  have hf : HasDerivAt (fun x => (besselTheta ν x + π / 2) / π)
      (2 / (π * besselRho ν t * besselM ν (besselRho ν t) ^ 2) / π) (besselRho ν t) :=
    ((hasDerivAt_besselTheta hν hρ).add_const _).div_const _
  have hg : ContinuousAt (besselRho ν) t :=
    (continuousOn_besselRho hν).continuousAt (Ici_mem_nhds ht)
  have hfg : ∀ᶠ s in 𝓝 t, (besselTheta ν (besselRho ν s) + π / 2) / π = s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [(besselRho_spec hν hs).2]; field_simp; ring
  have hne : 2 / (π * besselRho ν t * besselM ν (besselRho ν t) ^ 2) / π ≠ 0 := by
    have := Real.pi_pos; positivity
  convert HasDerivAt.of_local_left_inverse hg hf hne hfg using 1
  field_simp

/-- **DLMF 10.21.10** (for `ρ_ν`): `𝒞′_ν(ρ_ν) = (½ρ_ν dρ_ν/dt)^{−1/2}`. -/
theorem dlmf_10_21_10_rho {ν : ℝ} (hν : 0 ≤ ν) {t : ℝ} (ht : 0 < t) :
    deriv (cylinderCt ν t) (besselRho ν t) =
      (((besselRho ν t / 2 * deriv (besselRho ν) t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  rw [deriv_cylinderCt_besselRho hν ht, (hasDerivAt_besselRho hν ht).deriv]
  obtain ⟨hρ, -⟩ := besselRho_spec hν ht
  set ρ := besselRho ν t
  have hM := besselM_pos ν hρ
  congr 1
  have hsq : ρ / 2 * (π ^ 2 * ρ * besselM ν ρ ^ 2 / 2) = (π * ρ * besselM ν ρ / 2) ^ 2 := by ring
  have hp : 0 < π * ρ * besselM ν ρ / 2 := by have := Real.pi_pos; positivity
  rw [hsq, Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq hp.le]
  field_simp

end Azurite.DLMF
