/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.Regular
public import Azurite.Theory.Fermat.RectCont

@[expose] public section

/-!
# Stability of a simple zero

`docs/schneider_beta_plan.md`, plan Y′ (Y′4).

* **`Margin.stable_square`**: if `s₀` is a simple zero of `θ(U g · − e₃)` and the only zero in
  a closed rectangle `Q ⊂ oS`, then for all `e` near `e₃` there is exactly one zero in `Q`; it is
  simple and lies in the interior.  (The count `(2πi)⁻¹∮_{∂Q} m'/m` is continuous in `e` and a
  natural number.)
-/

namespace Azurite.Fermat

open Complex Set Filter Metric MeasureTheory Azurite.DLMF
open scoped Real Topology ContDiff

variable {N : ℕ} [NeZero N]

namespace FermatTheta

variable {T : FermatTheta N} {W : Set (Idx N → ℂ)} {ε₀ Y₀ c : ℝ}

/-- **Stability of a simple zero under a change of the parameter.** -/
theorem Margin.stable_square (M : Margin T W ε₀ Y₀ c) (hW : IsOpen W) {g : Grp N}
    {e₃ : Idx N → ℂ} (he₃ : e₃ ∈ W) {s₀ p q : ℂ} (hx : p.re < q.re) (hy : p.im < q.im)
    (hQ : cRect p q ⊆ oS) (hs₀ : s₀ ∈ oRect p q) (h0 : T.mθ e₃ g s₀ = 0)
    (hz : ∀ z ∈ cRect p q, T.mθ e₃ g z = 0 → z = s₀)
    (hord : (analyticOrderAt (T.mθ e₃ g) s₀).toNat = 1) :
    ∃ r > 0, ball e₃ r ⊆ W ∧ ∀ e ∈ ball e₃ r, ∃ s ∈ oRect p q, T.mθ e g s = 0 ∧
      (analyticOrderAt (T.mθ e g) s).toNat = 1 ∧
      ∀ z ∈ cRect p q, T.mθ e g z = 0 → z = s := by
  classical
  have hbS : bRect p q ⊆ oS := fun z hz => hQ hz.1
  have hbc : bRect p q ⊆ cS := fun z hz => oS_subset_cS (hbS hz)
  -- nonvanishing on the boundary for nearby parameters
  have hUc : ContinuousOn (U g) (bRect p q) := (continuousOn_U g).mono hbc
  have hK₀ : IsCompact ((fun z => U g z - e₃) '' bRect p q) :=
    (isCompact_bRect p q).image_of_continuousOn (hUc.sub continuousOn_const)
  obtain ⟨ρ, hρ, c', hc', hmarg⟩ := exists_margin_of_compact hK₀ T.continuous (by
    rintro k ⟨z, hzb, rfl⟩ hk0
    have := hz z hzb.1 hk0
    exact hzb.2 (this ▸ hs₀))
  obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.mp hW e₃ he₃
  obtain ⟨r, hr, hrρ, hrr₁⟩ : ∃ r : ℝ, 0 < r ∧ r < ρ ∧ r < r₁ :=
    ⟨min ρ r₁ / 2, by positivity, lt_of_lt_of_le (half_lt_self (lt_min hρ hr₁)) (min_le_left _ _),
      lt_of_lt_of_le (half_lt_self (lt_min hρ hr₁)) (min_le_right _ _)⟩
  have hKW : closedBall e₃ r ⊆ W := fun e he =>
    hball (lt_of_le_of_lt (mem_closedBall.mp he) hrr₁)
  have hne : ∀ e ∈ closedBall e₃ r, ∀ z ∈ bRect p q, T.θ (U g z - e) ≠ 0 := by
    intro e he z hzb h0'
    have := hmarg (U g z - e) ⟨U g z - e₃, ⟨z, hzb, rfl⟩, by
      rw [dist_sub_left]
      exact lt_of_le_of_lt (mem_closedBall.mp he) hrρ⟩
    rw [h0', norm_zero] at this
    linarith
  -- the count is continuous
  have hcont : ContinuousOn (fun e : Idx N → ℂ =>
      rectBoundary (fun z => T.ld (U g z - e) (dU g z)) p q) (closedBall e₃ r) := by
    refine continuousOn_rectBoundary (isCompact_closedBall e₃ r) hx.le hy.le ?_
    have hsnd : ContinuousOn (fun x : (Idx N → ℂ) × ℂ => x.2) (closedBall e₃ r ×ˢ bRect p q) :=
      continuous_snd.continuousOn
    exact T.continuousOn_ld
      ((hUc.comp hsnd fun x hx' => hx'.2).sub continuous_fst.continuousOn)
      (((differentiableOn_dU g).continuousOn.mono hbS).comp hsnd fun x hx' => hx'.2)
      fun x hx' => hne x.1 hx'.1 x.2 hx'.2
  -- the count is a sum of orders
  have hcount : ∀ e ∈ closedBall e₃ r, ∃ Zk : Finset ℂ,
      (∀ z, z ∈ Zk ↔ z ∈ oRect p q ∧ T.mθ e g z = 0) ∧
      rectBoundary (fun z => T.ld (U g z - e) (dU g z)) p q
        = 2 * π * I * ((∑ z ∈ Zk, (analyticOrderAt (T.mθ e g) z).toNat : ℕ) : ℂ) := by
    intro e he
    have hgood := M.good e (hKW he)
    have hfin : {z | z ∈ oRect p q ∧ T.mθ e g z = 0}.Finite :=
      (hgood.finite_zeros g).1.subset fun z hz' => ⟨hQ (oRect_subset_cRect p q hz'.1), hz'.2⟩
    refine ⟨hfin.toFinset, fun z => Set.Finite.mem_toFinset _, ?_⟩
    have h1 : rectBoundary (fun z => T.ld (U g z - e) (dU g z)) p q
        = rectBoundary (fun z => (fun _ => (1 : ℂ)) z * (deriv (T.mθ e g) z / T.mθ e g z)) p q := by
      refine rectBoundary_congr hx.le hy.le fun z hzb => ?_
      have := T.Aint_dU e g (mem_Sdom_of_mem_oS (hbS hzb))
      simpa [Aint] using this
    rw [h1, rectBoundary_mul_logDeriv hx hy isOpen_oS hQ (T.differentiableOn_mθ e g)
      (differentiableOn_const 1) (Z := hfin.toFinset) (fun z => Set.Finite.mem_toFinset _)
      (fun z hzc hz0 => by
        by_contra hno
        exact hne e he z ⟨hzc, hno⟩ hz0)
      (fun z hzZ => (hgood.finite_zeros g).2 z
        (hQ (oRect_subset_cRect p q ((Set.Finite.mem_toFinset _).mp hzZ).1)))]
    push_cast
    simp
  -- the count at `e₃`
  have h2π : (2 * π * I : ℂ) ≠ 0 := by
    have := Real.pi_ne_zero
    simp [this, I_ne_zero]
  have he₃K : e₃ ∈ closedBall e₃ r := mem_closedBall_self hr.le
  obtain ⟨Z₃, hZ₃, hN₃⟩ := hcount e₃ he₃K
  have hZ₃eq : Z₃ = {s₀} := by
    ext z
    rw [hZ₃, Finset.mem_singleton]
    exact ⟨fun h => hz z (oRect_subset_cRect p q h.1) h.2, fun h => h ▸ ⟨hs₀, h0⟩⟩
  rw [hZ₃eq, Finset.sum_singleton, hord] at hN₃
  refine ⟨r, hr, (ball_subset_closedBall).trans hKW, fun e he => ?_⟩
  have heK : e ∈ closedBall e₃ r := ball_subset_closedBall he
  obtain ⟨Zk, hZk, hNk⟩ := hcount e heK
  have hconst := eq_of_continuousOn_natCast (f := fun e : Idx N → ℂ =>
      rectBoundary (fun z => T.ld (U g z - e) (dU g z)) p q / (2 * π * I))
    (convex_closedBall e₃ r).isPreconnected (hcont.div_const _)
    (fun e' he' => by
      obtain ⟨Z', -, hN'⟩ := hcount e' he'
      exact ⟨_, by rw [hN']; field_simp⟩)
    heK he₃K
  simp only [hNk, hN₃] at hconst
  have hsum : ∑ z ∈ Zk, (analyticOrderAt (T.mθ e g) z).toNat = 1 := by
    have : ((∑ z ∈ Zk, (analyticOrderAt (T.mθ e g) z).toNat : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
      field_simp at hconst
      exact hconst
    exact_mod_cast this
  have hgood := M.good e (hKW heK)
  have hpos : ∀ z ∈ Zk, 1 ≤ (analyticOrderAt (T.mθ e g) z).toNat := by
    intro z hzZ
    have hzo := hQ (oRect_subset_cRect p q ((hZk z).mp hzZ).1)
    have han : AnalyticAt ℂ (T.mθ e g) z :=
      (T.differentiableOn_mθ e g).analyticOnNhd isOpen_oS z hzo
    have hne0 : analyticOrderAt (T.mθ e g) z ≠ 0 :=
      han.analyticOrderAt_ne_zero.mpr ((hZk z).mp hzZ).2
    have h3 : (analyticOrderAt (T.mθ e g) z).toNat ≠ 0 := fun h =>
      (ENat.toNat_eq_zero.mp h).elim hne0 ((hgood.finite_zeros g).2 z hzo)
    omega
  have hcard : Zk.card = 1 := by
    have h1 : Zk.card ≤ 1 := by
      calc Zk.card = ∑ _z ∈ Zk, 1 := Finset.card_eq_sum_ones Zk
        _ ≤ ∑ z ∈ Zk, (analyticOrderAt (T.mθ e g) z).toNat := Finset.sum_le_sum hpos
        _ = 1 := hsum
    have h2 : Zk.card ≠ 0 := by
      intro h
      rw [Finset.card_eq_zero.mp h, Finset.sum_empty] at hsum
      exact zero_ne_one hsum
    omega
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hcard
  have hsZ : s ∈ Zk := by rw [hs]; exact Finset.mem_singleton_self s
  refine ⟨s, ((hZk s).mp hsZ).1, ((hZk s).mp hsZ).2, ?_, fun z hzc hz0 => ?_⟩
  · rw [hs, Finset.sum_singleton] at hsum
    exact hsum
  · have hzo : z ∈ oRect p q := by
      by_contra hno
      exact hne e heK z ⟨hzc, hno⟩ hz0
    have : z ∈ Zk := (hZk z).mpr ⟨hzo, hz0⟩
    rw [hs] at this
    exact Finset.mem_singleton.mp this

end FermatTheta

end Azurite.Fermat
