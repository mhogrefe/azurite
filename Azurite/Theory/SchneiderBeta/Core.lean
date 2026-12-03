/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.SchneiderBeta.Sizes
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# The transcendence core: Schneider's Satz II, abstractly

`docs/schneider_beta_plan.md`, part T.  **`SatzData.contradiction`**: there are no data as in
`Data.lean` — `p + 1` algebraically independent meromorphic functions of finite order on `ℂ^p`,
coming from an algebraic differential system over a number field `K`, cannot be quasi-periodic
for `p` independent vectors with all quasi-periods in `K`.

The proof is that of the Schneider–Lang theorem for Cartesian products.  Siegel's lemma gives a
polynomial `L` in the functions vanishing to order `r` at the `m^p` grid points
(`exists_coeffs`).  Let `s ≥ r` be the least order of a nonvanishing derivative of `L` at a grid
point: it is a nonzero integer of `K`, so not small (`one_le_norm_mul_pow`), while the
extrapolation on a polydisc of radius `≈ s^(1/κ)` makes it small (`extrapolate`); the number `m`
of grid points per direction is a constant chosen so that the second estimate wins
(`final_lt`).
-/

namespace Azurite.SchneiderBeta

open scoped ContDiff Topology
open Filter MvPolynomial NumberField

namespace SatzData

variable {K : Type} [Field K] [NumberField K] {p N : ℕ} (D : SatzData K p N)

theorem φ_injective : Function.Injective D.φ :=
  D.φ₀.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K)

/-- The derivatives of order less than `r` vanish at the grid points, for all words. -/
theorem α_eq_zero_of_lt {n m r : ℕ} {c : (Fin (p + 1) → Fin (n + 1)) → 𝓞 K}
    (h0 : ∀ g : Fin p → ℕ, (∀ l, g l < m) → ∀ τ : Fin p → ℕ, (∀ k, τ k < r) →
      D.α c g (canon τ) = 0) {g : Fin p → ℕ} (hg : ∀ l, g l < m) {u : List (Fin p)}
    (hu : u.length < r) : D.α c g u = 0 := by
  apply D.φ_injective
  rw [map_zero, ← (D.ddw_L c g u).2,
    ddw_perm ((perm_canon u).map stdB) (D.ddw_L c g u).1, (D.ddw_L c g _).2,
    h0 g hg _ fun k => (List.count_le_length).trans_lt hu, map_zero]

/-- Some derivative of the auxiliary function at `0` does not vanish. -/
theorem exists_α_ne_zero {n : ℕ} {c : (Fin (p + 1) → Fin (n + 1)) → 𝓞 K} (hc : c ≠ 0) :
    ∃ u : List (Fin p), D.α c 0 u ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h0 : gridPt D.per (0 : Fin p → ℕ) = 0 := by simp [gridPt]
  have hA := (D.ddw_L c 0 []).1
  rw [h0] at hA
  have hall : ∀ vs : List (Fin p → ℂ), ddw vs (D.L c) 0 = 0 := fun vs =>
    ddw_eq_zero_of_basis stdB vs.length hA (fun u _ => by
      have := (D.ddw_L c 0 u).2
      rw [h0] at this
      rw [this, hcon u, map_zero]) vs rfl fun v _ => ⟨v, eq_sum_stdB v⟩
  exact D.hindep _ (PC_ne_zero hc) (eventually_zero_of_ddw hA hall)

/-- **Schneider's Satz II, abstractly**: the data do not exist. -/
theorem contradiction (D : SatzData K p N) [NeZero p] : False := by
  classical
  have hp : 1 ≤ p := NeZero.one_le
  -- the constants
  obtain ⟨d, hd⟩ : ∃ d, d = Module.finrank ℚ K := ⟨_, rfl⟩
  obtain ⟨ϱ₁, hϱ₁⟩ : ∃ ϱ₁, ϱ₁ = D.ϱ + 1 := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = ϱ₁ * (p + 1) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = p * (d * (4 * p + 9) + 2 * p + 11) := ⟨_, rfl⟩
  obtain ⟨a_, ha_⟩ : ∃ a_, a_ = κ * (b + 1) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * a_ := ⟨_, rfl⟩
  have hϱ1 : 1 ≤ ϱ₁ := by omega
  have hκ1 : 1 ≤ κ := by rw [hκ]; exact Nat.mul_pos hϱ1 (Nat.succ_pos p)
  have ha1 : 1 ≤ a_ := by rw [ha_]; exact Nat.mul_pos hκ1 (Nat.succ_pos b)
  have hm2 : 2 ≤ m := by omega
  have hm0 : 0 < m := lt_of_lt_of_le (by norm_num) hm2
  obtain ⟨V, hV1, hV⟩ := exists_nat_bound fun l => ‖D.per l‖
  obtain ⟨cmax, _, hcmax⟩ := exists_nat_bound fun kl : Fin p × Fin p => ‖D.cf kl.1 kl.2‖
  obtain ⟨T₀, hT1, hT₀⟩ := exists_nat_bound fun g : Fin p → Fin m =>
    ‖D.Θ (gridPt D.per fun l => (g l : ℕ))‖⁻¹
  obtain ⟨Kg, hKg1, hKg⟩ := exists_nat_bound fun y : (K →+* ℂ) × Fin p × Fin N =>
    pl1 (intEmb y.1) (D.gen y.2.1 y.2.2)
  obtain ⟨e, _, he'⟩ := exists_nat_bound fun y : Fin p × Fin N =>
    ((D.gen y.1 y.2).totalDegree : ℝ)
  have he : ∀ k i, (D.gen k i).totalDegree ≤ e + 1 := fun k i => by
    have := he' (k, i)
    exact (by exact_mod_cast this : (D.gen k i).totalDegree ≤ e).trans (Nat.le_succ e)
  obtain ⟨Xa, hXa1, hXa⟩ := exists_nat_bound fun y : (K →+* ℂ) × Fin N =>
    ‖intEmb y.1 (D.a y.2)‖
  obtain ⟨Bβ, hB1, hBβ⟩ := exists_nat_bound
    fun y : (K →+* ℂ) × (Fin p → Fin m) × Fin (p + 1) =>
      1 + ‖intEmb y.1 (D.β (fun l => (y.2.1 l : ℕ)) y.2.2)‖
  have hBβ' : ∀ (τ : K →+* ℂ) (g : Fin p → ℕ), (∀ l, g l < m) →
      ∀ j, 1 + ‖intEmb τ (D.β g j)‖ ≤ Bβ := fun τ g hg j =>
    hBβ (τ, (fun l => ⟨g l, hg l⟩), j)
  obtain ⟨cS₀, _, hS⟩ := exists_siegel K
  obtain ⟨cS, _, hcS⟩ := exists_nat_bound fun _ : Unit => cS₀
  obtain ⟨c₃, hc₃⟩ : ∃ c₃, c₃ = 2 * (p + 1) * m ^ p := ⟨_, rfl⟩
  obtain ⟨c₄, hc₄⟩ : ∃ c₄, c₄ = c₃ + e * p + 1 := ⟨_, rfl⟩
  obtain ⟨c₅, hc₅⟩ : ∃ c₅, c₅ = 1 + ((p * m + 2) * V) ^ ϱ₁ := ⟨_, rfl⟩
  obtain ⟨c₆, hc₆⟩ : ∃ c₆, c₆ = c₃ * D.cg * c₅ := ⟨_, rfl⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ = p * cmax + 2 + (2 * m ^ p) ^ (p + 1) + p + Kg * c₄
      + Bβ ^ c₃ + Xa ^ c₄ + cS + 3 ^ c₆ + T₀ ^ (c₃ * p) + (6 * m) ^ (2 * κ) + (3 * m) ^ κ :=
    ⟨_, rfl⟩
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12⟩ := sum12_bounds hs₀
  obtain ⟨x, hx⟩ : ∃ x, x = s₀ + 1 := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := by rw [hx]; exact Nat.succ_pos _
  obtain ⟨r, hr⟩ : ∃ r, r = x ^ (p + 1) := ⟨_, rfl⟩
  have hxr : x ≤ r := by rw [hr]; exact Nat.le_self_pow (Nat.succ_ne_zero p) x
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = 2 * m ^ p * x ^ p :=
    ⟨2 * m ^ p * x ^ p - 1, Nat.sub_add_cancel
      (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.pow_pos hm0)) (Nat.pow_pos hx1))⟩
  -- Siegel's lemma
  obtain ⟨c, hc0, hcvan, hcsize⟩ := D.exists_coeffs (m := m) (x := x) (n := n) (r := r)
    hm0 hx1 hr hn hKg1 (fun τ k i => hKg (τ, k, i)) he hXa1 (fun τ i => hXa (τ, i))
    hBβ' (hcS ()) hS
  -- the least order of a nonvanishing derivative
  have hex : ∃ s : ℕ, ∃ g : Fin p → ℕ, (∀ l, g l < m) ∧ ∃ u : List (Fin p),
      u.length = s ∧ D.α c g u ≠ 0 := by
    obtain ⟨u, hu⟩ := D.exists_α_ne_zero hc0
    exact ⟨u.length, 0, fun _ => hm0, u, rfl, hu⟩
  obtain ⟨g, hg, u, hus, hαne⟩ := Nat.find_spec hex
  obtain ⟨s, hs⟩ : ∃ s, s = Nat.find hex := ⟨_, rfl⟩
  rw [← hs] at hus
  have hmin : ∀ g' : Fin p → ℕ, (∀ l, g' l < m) → ∀ u' : List (Fin p), u'.length < s →
      D.α c g' u' = 0 := by
    intro g' hg' u' hu'
    by_contra hne
    exact Nat.find_min hex (hs ▸ hu') ⟨g', hg', u', rfl, hne⟩
  have hrs : r ≤ s := by
    by_contra hlt
    push Not at hlt
    exact hαne (D.α_eq_zero_of_lt hcvan hg (hus ▸ hlt))
  have hs0s : s₀ < s :=
    (by rw [hx]; exact Nat.lt_succ_self _ : s₀ < x).trans_le (hxr.trans hrs)
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.zero_le _) hs0s
  -- the entire function vanishes to order `s` at the grid points
  have hLvan : ∀ g' : Fin p → ℕ, (∀ l, g' l < m) → ∀ vs : List (Fin p → ℂ), vs.length < s →
      ddw vs (D.L c) (gridPt D.per g') = 0 := fun g' hg' vs hvs =>
    ddw_eq_zero_of_basis stdB vs.length (D.ddw_L c g' []).1 (fun u' hu' => by
      rw [(D.ddw_L c g' u').2, hmin g' hg' u' (hu'.trans_lt hvs), map_zero]) vs rfl
      fun v _ => ⟨v, eq_sum_stdB v⟩
  have hFL : ∀ g' : Fin p → ℕ, D.F n c =ᶠ[𝓝 (gridPt D.per g')]
      fun z => D.L c z * D.Θ z ^ ((p + 1) * n) := fun g' => by
    filter_upwards [(D.hΘ _).continuousAt.eventually_ne (D.hΘ0 g')] with z hz
    exact D.F_eq n c hz
  have hFvan : ∀ g' : Fin p → ℕ, (∀ l, g' l < m) → ∀ u' : List (Fin p), u'.length < s →
      ddw (u'.map D.per) (D.F n c) (gridPt D.per g') = 0 := fun g' hg' u' hu' => by
    rw [ddw_congr_at _ (hFL g')]
    exact (ddw_mul_of_vanish _ (D.ddw_L c g' []).1 ((D.hΘ _).pow _) (hLvan g' hg')).1
      (by simpa using hu')
  have hFval : ddw (u.map stdB) (D.F n c) (gridPt D.per g)
      = D.φ (D.α c g u) * D.Θ (gridPt D.per g) ^ ((p + 1) * n) := by
    rw [ddw_congr_at _ (hFL g),
      (ddw_mul_of_vanish _ (D.ddw_L c g []).1 ((D.hΘ _).pow _) (hLvan g hg)).2
        (by simp [hus]), (D.ddw_L c g u).2]
  -- the radius
  obtain ⟨R, hRκ, hsR'⟩ := exists_root hκ1 s
  have hR3 : 3 * m ≤ R := by
    by_contra hlt
    push Not at hlt
    have : (R + 1) ^ κ ≤ (3 * m) ^ κ := Nat.pow_le_pow_left (Nat.succ_le_of_lt hlt) κ
    exact absurd (this.trans (k12.trans hs0s.le)) (not_le.mpr hsR')
  have hR1 : 1 ≤ R := (Nat.mul_pos (by norm_num) hm0).trans_le hR3
  have hsR : s < (2 * R) ^ κ := hsR'.trans_le (Nat.pow_le_pow_left
    (by rw [two_mul]; exact Nat.add_le_add_left hR1 R) κ)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (p * m + R + 1) * V := ⟨_, rfl⟩
  obtain ⟨Dg, hDg⟩ : ∃ Dg, Dg = (p + 1) * n := ⟨_, rfl⟩
  -- the sizes
  obtain ⟨HC, hHC⟩ : ∃ HC, HC = cS * (n + 1) ^ (p + 1) * Eb Kg Bβ Xa e Dg (p * r) := ⟨_, rfl⟩
  obtain ⟨HA, hHA⟩ : ∃ HA, HA = (n + 1) ^ (p + 1) * HC * Eb Kg Bβ Xa e Dg s := ⟨_, rfl⟩
  obtain ⟨MM, hMM⟩ : ∃ MM, MM = (n + 1) ^ (p + 1) * HC * 3 ^ (Dg * D.cg * (1 + ρ ^ ϱ₁)) :=
    ⟨_, rfl⟩
  have hcsize' : ∀ (τ : K →+* ℂ) ν, ‖intEmb τ (c ν)‖ ≤ (HC : ℝ) := by
    intro τ ν
    rw [hHC, hDg]
    exact hcsize τ ν
  obtain ⟨hDgs, hHAle, hMMle⟩ := sizes_le (cS := cS) hp hκ hx1 hr hn hDg hrs hRκ hR1 hρ hc₃ hc₄
    hc₅ hc₆ hB1 hXa1 (k2.trans hs0s.le) (k3.trans hs0s.le) (k4.trans hs0s.le)
    (k5.trans hs0s.le) (k6.trans hs0s.le) (k7.trans hs0s.le) (k8.trans hs0s.le)
    (k9.trans hs0s.le)
  rw [← hHC, ← hHA] at hHAle
  rw [← hHC, ← hMM] at hMMle
  have hfinal := final_lt (cmax := cmax) (T₀ := T₀) hκ1 hb ha_ hm hsR hDgs hT1 hHAle hMMle
    (k1.trans hs0s.le) (k2.trans hs0s.le) (k10.trans hs0s.le) (k11.trans hs0s.le)
  -- the size of the entire function
  have hV1' : (1 : ℝ) ≤ V := by exact_mod_cast hV1
  have hMbound : ∀ z : Fin p → ℂ, ‖z‖ ≤ ((p : ℝ) * m + R + 1) * V → ‖D.F n c z‖ ≤ MM := by
    intro z hz
    have hzρ : ‖z‖ ≤ (ρ : ℝ) := by rw [hρ]; push_cast; exact hz
    have hρ1 : (1 : ℝ) ≤ ρ := by
      have : 1 ≤ ρ := by rw [hρ]; exact Nat.mul_pos (Nat.succ_pos _) hV1
      exact_mod_cast this
    have h1 := D.norm_F_le n c (H := HC) (hcsize' D.φ₀) z
    have h2 : (((p + 1) * n : ℕ) : ℝ) * (D.cg * (1 + ‖z‖ ^ D.ϱ))
        ≤ ((Dg * D.cg * (1 + ρ ^ ϱ₁) : ℕ) : ℝ) := by
      have h3 : ‖z‖ ^ D.ϱ ≤ (ρ : ℝ) ^ ϱ₁ :=
        (pow_le_pow_left₀ (norm_nonneg _) hzρ _).trans
          (pow_le_pow_right₀ hρ1 (hϱ₁ ▸ Nat.le_succ _))
      rw [hDg]
      push_cast
      have h4 : (0 : ℝ) ≤ ((p : ℝ) + 1) * n * D.cg := by positivity
      nlinarith
    have h5 : Real.exp ((((p + 1) * n : ℕ) : ℝ) * (D.cg * (1 + ‖z‖ ^ D.ϱ)))
        ≤ (3 : ℝ) ^ (Dg * D.cg * (1 + ρ ^ ϱ₁)) := by
      refine (Real.exp_le_exp.mpr h2).trans ?_
      rw [← Real.exp_one_pow]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) _
    refine h1.trans ?_
    rw [hMM]
    push_cast at h5 ⊢
    exact mul_le_mul_of_nonneg_left h5 (by positivity)
  -- the extrapolation
  have hR3' : 3 * (m : ℝ) ≤ R := by exact_mod_cast hR3
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR1
  obtain ⟨Xp, hXp⟩ : ∃ Xp : ℝ, Xp = ((2 * (s : ℝ)) ^ s * MM) ^ p * (3 * m / R) ^ (m * s) :=
    ⟨_, rfl⟩
  have hXp0 : 0 ≤ Xp := by rw [hXp]; positivity
  have hpne : p ≠ 0 := Nat.pos_iff_ne_zero.mp hp
  have hext : ∀ w : List (Fin p), w.length = s →
      ‖ddw (w.map D.per) (D.F n c) (gridPt D.per g)‖ ≤ Xp ^ ((p : ℝ)⁻¹) := by
    intro w hw
    have h1 := extrapolate D.per (D.contDiffAt_F n c) hm0 hs0 hFvan (V := V) (R := R)
      (M := MM) hV hR3' hMbound hg hw
    rw [← hXp] at h1
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (norm_nonneg _) hpne] at h2
  have hupper := norm_ddw_le_of_basis D.per (c := cmax) (ε := Xp ^ ((p : ℝ)⁻¹))
    (Nat.cast_nonneg _) s (D.contDiffAt_F n c _) hext (u.map stdB) (by simp [hus])
    (fun v hv => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv
      exact ⟨D.cf k, D.hcf k, fun l => hcmax (k, l)⟩)
  rw [hFval, Fintype.card_fin, norm_mul, norm_pow] at hupper
  -- the lower bound
  have hlower := one_le_norm_mul_pow D.φ₀ hαne (H := HA)
    (by
      have : 1 ≤ HA := by
        by_contra h0
        push Not at h0
        have h1 : HA = 0 := Nat.lt_one_iff.mp h0
        have := D.norm_conj_α_le D.φ₀ hKg1 (fun k i => hKg (D.φ₀, k, i)) he hXa1
          (fun i => hXa (D.φ₀, i)) (hBβ' D.φ₀ g hg) (hcsize' D.φ₀) (u := u) (Lb := s) hus.le
        rw [← hDg, ← hHA, h1, Nat.cast_zero] at this
        exact hαne (D.φ_injective ((norm_le_zero_iff.mp this).trans (map_zero _).symm))
      exact_mod_cast this)
    (fun τ => by
      have := D.norm_conj_α_le τ hKg1 (fun k i => hKg (τ, k, i)) he hXa1
        (fun i => hXa (τ, i)) (hBβ' τ g hg) (hcsize' τ) (u := u) (Lb := s) hus.le
      rw [← hDg, ← hHA] at this
      exact this)
  rw [← hd] at hlower
  -- the denominator
  have hΘpos : 0 < ‖D.Θ (gridPt D.per g)‖ := norm_pos_iff.mpr (D.hΘ0 g)
  have hT : 1 ≤ (T₀ : ℝ) * ‖D.Θ (gridPt D.per g)‖ := by
    have := hT₀ fun l => ⟨g l, hg l⟩
    have h2 : ‖D.Θ (gridPt D.per g)‖⁻¹ ≤ T₀ := this
    rwa [inv_le_iff_one_le_mul₀ hΘpos] at h2
  -- the contradiction
  obtain ⟨na, hna⟩ : ∃ na : ℝ, na = ‖D.φ (D.α c g u)‖ := ⟨_, rfl⟩
  obtain ⟨nθ, hnθ⟩ : ∃ nθ : ℝ, nθ = ‖D.Θ (gridPt D.per g)‖ := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = Xp ^ ((p : ℝ)⁻¹) := ⟨_, rfl⟩
  have hεp : ε ^ p = Xp := by rw [hε]; exact Real.rpow_inv_natCast_pow hXp0 hpne
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  rw [← hna, ← hnθ, ← hε, ← hDg] at hupper
  have hlower' : 1 ≤ na * (HA : ℝ) ^ d := by rw [hna]; exact hlower
  rw [← hnθ] at hT hΘpos
  have hna0 : 0 ≤ na := by rw [hna]; exact norm_nonneg _
  have hchain : (1 : ℝ) ≤ ((p : ℝ) * cmax) ^ s * ε * (HA : ℝ) ^ d * (T₀ : ℝ) ^ Dg :=
    calc (1 : ℝ) ≤ na * (HA : ℝ) ^ d * ((T₀ : ℝ) * nθ) ^ Dg :=
          one_le_mul_of_one_le_of_one_le hlower' (one_le_pow₀ hT)
      _ = na * nθ ^ Dg * (HA : ℝ) ^ d * (T₀ : ℝ) ^ Dg := by ring
      _ ≤ ((p : ℝ) * cmax) ^ s * ε * (HA : ℝ) ^ d * (T₀ : ℝ) ^ Dg := by gcongr
  have hpow : (1 : ℝ) ≤ (((p : ℝ) * cmax) ^ s * (HA : ℝ) ^ d * (T₀ : ℝ) ^ Dg) ^ p * Xp := by
    have := one_le_pow₀ (n := p) hchain
    rw [← hεp]
    calc (1 : ℝ) ≤ (((p : ℝ) * cmax) ^ s * ε * (HA : ℝ) ^ d * (T₀ : ℝ) ^ Dg) ^ p := this
      _ = (((p : ℝ) * cmax) ^ s * (HA : ℝ) ^ d * (T₀ : ℝ) ^ Dg) ^ p * ε ^ p := by ring
  have hreal : (R : ℝ) ^ (m * s)
      ≤ (((p : ℝ) * cmax) ^ s * (HA : ℝ) ^ d * (T₀ : ℝ) ^ Dg * (2 * (s : ℝ)) ^ s * MM) ^ p
        * (3 * (m : ℝ)) ^ (m * s) := by
    rw [hXp, div_pow] at hpow
    have hRp : (0 : ℝ) < (R : ℝ) ^ (m * s) := pow_pos hRpos _
    calc (R : ℝ) ^ (m * s) ≤ (R : ℝ) ^ (m * s)
          * ((((p : ℝ) * cmax) ^ s * (HA : ℝ) ^ d * (T₀ : ℝ) ^ Dg) ^ p
            * (((2 * (s : ℝ)) ^ s * MM) ^ p * ((3 * (m : ℝ)) ^ (m * s) / (R : ℝ) ^ (m * s)))) :=
          le_mul_of_one_le_right hRp.le hpow
      _ = _ := by
          field_simp
          ring
  have hnat : R ^ (m * s) ≤ ((p * cmax) ^ s * HA ^ d * T₀ ^ Dg * (2 * s) ^ s * MM) ^ p
      * (3 * m) ^ (m * s) := by exact_mod_cast hreal
  exact absurd hfinal (not_lt.mpr hnat)

end SatzData

end Azurite.SchneiderBeta
