/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19Bessel

@[expose] public section

/-!
# Recessive solutions are proportional

If `W`, `W₁` solve the same equation `W″ = (u² + ψ)W` on an open interval `I` unbounded below,
`e^{uξ}/2 ≤ W₁ ≤ 2e^{uξ}`, and `|W| ≤ Be^{uξ}` near `−∞`, then `W = cW₁` (`lg_proportional`):
the Wronskian `𝒲 = WW₁′ − W′W₁` is constant, `(W/W₁)′ = −𝒲/W₁²`, and `𝒲 ≠ 0` would make
`W/W₁` grow like `e^{−2uξ}`.
-/

open Real Filter Topology Set

namespace Azurite.DLMF

section prop

variable {I : Set ℝ} {u : ℝ} {ψ W W₁ : ℝ → ℝ}

theorem IsLGSolution.hasDerivAt_deriv (hIo : IsOpen I) {f g w : ℝ → ℝ} (h : IsLGSolution I f g w)
    {x : ℝ} (hx : x ∈ I) : HasDerivAt w (deriv w x) x ∧ HasDerivAt (deriv w) ((f x + g x) * w x) x := by
  have h2 := h.1
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hIo] at h2
  obtain ⟨hd, -, hd1⟩ := h2
  have hd1' := hd1.differentiableOn (by simp)
  refine ⟨(hd.differentiableAt (hIo.mem_nhds hx)).hasDerivAt, ?_⟩
  rw [← h.2 x hx]
  exact (hd1'.differentiableAt (hIo.mem_nhds hx)).hasDerivAt

/-- The Wronskian of two solutions is constant. -/
theorem lg_wronskian_const (hIo : IsOpen I) (hIc : I.OrdConnected)
    (hW : IsLGSolution I (fun _ => u ^ 2) ψ W) (hW₁ : IsLGSolution I (fun _ => u ^ 2) ψ W₁)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    W a * deriv W₁ a - deriv W a * W₁ a = W b * deriv W₁ b - deriv W b * W₁ b := by
  set F := fun x => W x * deriv W₁ x - deriv W x * W₁ x
  have hF : ∀ x ∈ I, HasDerivAt F 0 x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hW.hasDerivAt_deriv hIo hx
    obtain ⟨k1, k2⟩ := hW₁.hasDerivAt_deriv hIo hx
    have := (h1.mul k2).sub (h2.mul k1)
    convert this using 1
    ring
  have key : ∀ x ∈ I, ∀ y ∈ I, x ≤ y → F x = F y := by
    intro x hx y hy hxy
    have hsub : Icc x y ⊆ I := hIc.out hx hy
    have := constant_of_has_deriv_right_zero (f := F) (a := x) (b := y)
      (fun z hz => (hF z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz => (hF z (hsub (Ico_subset_Icc_self hz))).hasDerivWithinAt) y ⟨hxy, le_rfl⟩
    exact this.symm
  rcases le_total a b with hab | hab
  · exact key a ha b hb hab
  · exact (key b hb a ha hab).symm

/-- One sign of the Wronskian is impossible. -/
theorem lg_wronskian_nonpos (hIo : IsOpen I) (hIc : I.OrdConnected) (hu : 0 < u)
    (hW : IsLGSolution I (fun _ => u ^ 2) ψ W) (hW₁ : IsLGSolution I (fun _ => u ^ 2) ψ W₁)
    (hpos : ∀ ξ ∈ I, exp (u * ξ) / 2 ≤ W₁ ξ) (hle : ∀ ξ ∈ I, W₁ ξ ≤ 2 * exp (u * ξ))
    (hunb : ∀ b, ∃ ξ ∈ I, ξ < b) {B ξ₀ : ℝ} (hbd : ∀ ξ ∈ I, ξ ≤ ξ₀ → |W ξ| ≤ B * exp (u * ξ))
    {a : ℝ} (ha : a ∈ I) : W a * deriv W₁ a - deriv W a * W₁ a ≤ 0 := by
  set ω := W a * deriv W₁ a - deriv W a * W₁ a
  by_contra hω
  push Not at hω
  have hW₁pos : ∀ ξ ∈ I, 0 < W₁ ξ := fun ξ hξ => lt_of_lt_of_le (by positivity) (hpos ξ hξ)
  set R := fun ξ => W ξ / W₁ ξ
  set G := fun ξ => R ξ - ω / (8 * u) * exp (-(2 * u * ξ))
  have hG : ∀ ξ ∈ I, HasDerivAt G (-ω / W₁ ξ ^ 2 + ω / 4 * exp (-(2 * u * ξ))) ξ := by
    intro ξ hξ
    obtain ⟨h1, -⟩ := hW.hasDerivAt_deriv hIo hξ
    obtain ⟨k1, -⟩ := hW₁.hasDerivAt_deriv hIo hξ
    have hR := h1.div k1 (hW₁pos ξ hξ).ne'
    have he := ((hasDerivAt_id ξ).const_mul (-(2 * u))).exp.const_mul (ω / (8 * u))
    have := hR.sub he
    convert this using 1
    · funext x; simp only [G, R, Pi.sub_apply, Pi.div_apply, id]; ring_nf
    · have hω' : ω = W ξ * deriv W₁ ξ - deriv W ξ * W₁ ξ := lg_wronskian_const hIo hIc hW hW₁ ha hξ
      have hw : (W₁ ξ) ≠ 0 := (hW₁pos ξ hξ).ne'
      have hu0 : u ≠ 0 := hu.ne'
      simp only [id]
      rw [hω', show -(2 * u) * ξ = -(2 * u * ξ) by ring]
      field_simp
      ring
  have hGanti : AntitoneOn G I := by
    refine antitoneOn_of_deriv_nonpos (hIc.convex) (fun ξ hξ => (hG ξ hξ).continuousAt.continuousWithinAt)
      (fun ξ hξ => (hG ξ (interior_subset hξ)).differentiableAt.differentiableWithinAt) fun ξ hξ => ?_
    have hξ' := interior_subset hξ
    rw [(hG ξ hξ').deriv]
    have h1 := hle ξ hξ'
    have h2 := hW₁pos ξ hξ'
    have hsq : W₁ ξ ^ 2 ≤ 4 * exp (2 * u * ξ) := by
      have : exp (2 * u * ξ) = exp (u * ξ) ^ 2 := by rw [← exp_nat_mul]; ring_nf
      rw [this]; nlinarith
    have hexp : exp (-(2 * u * ξ)) * exp (2 * u * ξ) = 1 := by rw [← exp_add]; simp
    have : ω / 4 * exp (-(2 * u * ξ)) ≤ ω / W₁ ξ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have he := exp_pos (-(2 * u * ξ))
      have hc : 0 ≤ ω / 4 * exp (-(2 * u * ξ)) := by positivity
      have := mul_le_mul_of_nonneg_left hsq hc
      nlinarith
    rw [neg_div]
    linarith
  -- `R` is bounded near `−∞`
  have hRbd : ∀ ξ ∈ I, ξ ≤ ξ₀ → R ξ ≤ 2 * B := by
    intro ξ hξ hξ₀
    have h1 := hbd ξ hξ hξ₀
    have h2 := hpos ξ hξ
    have h3 := hW₁pos ξ hξ
    simp only [R]
    rw [div_le_iff₀ h3]
    have := le_abs_self (W ξ)
    have hB : 0 ≤ B := by
      have := abs_nonneg (W ξ); nlinarith [exp_pos (u * ξ)]
    nlinarith [exp_pos (u * ξ)]
  -- choose `ξ` far to the left
  have htend : Tendsto (fun ξ => ω / (8 * u) * exp (-(2 * u * ξ))) atBot atTop :=
    (tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.comp
      (tendsto_id.const_mul_atBot (by positivity : 0 < 2 * u)) |>.congr fun x => by
        simp [Function.comp_def])).const_mul_atTop (by positivity)
  obtain ⟨b, hb⟩ := (htend.eventually (eventually_gt_atTop (2 * B - G a))).exists_forall_of_atBot
  obtain ⟨ξ, hξI, hξb⟩ := hunb (min (min b ξ₀) a)
  have h1 := hGanti hξI ha (by linarith [min_le_right (min b ξ₀) a])
  have h2 := hRbd ξ hξI (by linarith [min_le_left (min b ξ₀) a, min_le_right b ξ₀])
  have h3 := hb ξ (by linarith [min_le_left (min b ξ₀) a, min_le_left b ξ₀])
  simp only [G] at h1
  linarith

/-- **Recessive solutions are proportional.** -/
theorem lg_proportional (hIo : IsOpen I) (hIc : I.OrdConnected) (hIn : I.Nonempty) (hu : 0 < u)
    (hW : IsLGSolution I (fun _ => u ^ 2) ψ W) (hW₁ : IsLGSolution I (fun _ => u ^ 2) ψ W₁)
    (hpos : ∀ ξ ∈ I, exp (u * ξ) / 2 ≤ W₁ ξ) (hle : ∀ ξ ∈ I, W₁ ξ ≤ 2 * exp (u * ξ))
    (hunb : ∀ b, ∃ ξ ∈ I, ξ < b) {B ξ₀ : ℝ} (hbd : ∀ ξ ∈ I, ξ ≤ ξ₀ → |W ξ| ≤ B * exp (u * ξ)) :
    ∃ c : ℝ, ∀ ξ ∈ I, W ξ = c * W₁ ξ := by
  have hW₁pos : ∀ ξ ∈ I, 0 < W₁ ξ := fun ξ hξ => lt_of_lt_of_le (by positivity) (hpos ξ hξ)
  -- the Wronskian vanishes
  have hz : ∀ a ∈ I, W a * deriv W₁ a - deriv W a * W₁ a = 0 := by
    intro a ha
    have h1 := lg_wronskian_nonpos hIo hIc hu hW hW₁ hpos hle hunb hbd ha
    have hneg : IsLGSolution I (fun _ => u ^ 2) ψ (fun x => -W x) := by
      refine ⟨hW.1.neg, fun x hx => ?_⟩
      have e1 : deriv (fun x => -W x) = fun x => -deriv W x := funext fun x => deriv.neg
      have e2 : deriv (fun x => -deriv W x) x = -(((fun _ => u ^ 2) x + ψ x) * W x) :=
        HasDerivAt.deriv (f := fun x => -deriv W x) (hW.hasDerivAt_deriv hIo hx).2.neg
      rw [e1, e2]; ring
    have h2 := lg_wronskian_nonpos hIo hIc hu hneg hW₁ hpos hle hunb (B := B) (ξ₀ := ξ₀)
      (fun ξ hξ hξ₀ => by rw [abs_neg]; exact hbd ξ hξ hξ₀) ha
    have e : deriv (fun x => -W x) a = -deriv W a := deriv.neg
    rw [e] at h2
    linarith
  obtain ⟨ξ₁, hξ₁⟩ := hIn
  refine ⟨W ξ₁ / W₁ ξ₁, fun ξ hξ => ?_⟩
  have hR : ∀ x ∈ I, HasDerivAt (fun x => W x / W₁ x) 0 x := by
    intro x hx
    obtain ⟨h1, -⟩ := hW.hasDerivAt_deriv hIo hx
    obtain ⟨k1, -⟩ := hW₁.hasDerivAt_deriv hIo hx
    have := h1.div k1 (hW₁pos x hx).ne'
    convert this using 1
    have := hz x hx
    rw [eq_comm, div_eq_zero_iff]; left; linarith
  have key : ∀ x ∈ I, ∀ y ∈ I, x ≤ y → W x / W₁ x = W y / W₁ y := by
    intro x hx y hy hxy
    have hsub : Icc x y ⊆ I := hIc.out hx hy
    exact (constant_of_has_deriv_right_zero (f := fun x => W x / W₁ x)
      (fun z hz => (hR z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz => (hR z (hsub (Ico_subset_Icc_self hz))).hasDerivWithinAt) y ⟨hxy, le_rfl⟩).symm
  have : W ξ / W₁ ξ = W ξ₁ / W₁ ξ₁ := by
    rcases le_total ξ ξ₁ with h | h
    · exact key ξ hξ ξ₁ hξ₁ h
    · exact (key ξ₁ hξ₁ ξ hξ h).symm
  rw [← this]
  field_simp [(hW₁pos ξ hξ).ne']


/-- Linear combinations of solutions. -/
theorem IsLGSolution.sub_smul (hIo : IsOpen I) {f g W V : ℝ → ℝ}
    (hfg : ContinuousOn (fun x => f x + g x) I) (hW : IsLGSolution I f g W)
    (hV : IsLGSolution I f g V) (a : ℝ) : IsLGSolution I f g (fun x => W x - a * V x) := by
  refine IsLGSolution.of_hasDerivAt hIo (w' := fun x => deriv W x - a * deriv V x) hfg
    (fun x hx => ?_) (fun x hx => ?_)
  · exact (hW.hasDerivAt_deriv hIo hx).1.sub ((hV.hasDerivAt_deriv hIo hx).1.const_mul a)
  · have := (hW.hasDerivAt_deriv hIo hx).2.sub ((hV.hasDerivAt_deriv hIo hx).2.const_mul a)
    convert this using 1; ring

/-- A solution with vanishing Wronskian against a positive solution is proportional to it. -/
theorem lg_proportional_of_wronskian (hIo : IsOpen I) (hIc : I.OrdConnected)
    (hW₁ : IsLGSolution I (fun _ => u ^ 2) ψ W₁) (hZ : IsLGSolution I (fun _ => u ^ 2) ψ W)
    (hpos : ∀ ξ ∈ I, 0 < W₁ ξ) {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ I)
    (h0 : W₁ ξ₁ * deriv W ξ₁ - deriv W₁ ξ₁ * W ξ₁ = 0) :
    ∃ b : ℝ, ∀ ξ ∈ I, W ξ = b * W₁ ξ := by
  have hz : ∀ x ∈ I, W₁ x * deriv W x - deriv W₁ x * W x = 0 := fun x hx => by
    rw [← lg_wronskian_const hIo hIc hW₁ hZ hξ₁ hx]; exact h0
  refine ⟨W ξ₁ / W₁ ξ₁, fun ξ hξ => ?_⟩
  have hR : ∀ x ∈ I, HasDerivAt (fun x => W x / W₁ x) 0 x := by
    intro x hx
    have := (hZ.hasDerivAt_deriv hIo hx).1.div (hW₁.hasDerivAt_deriv hIo hx).1 (hpos x hx).ne'
    convert this using 1
    have := hz x hx
    rw [eq_comm, div_eq_zero_iff]; left; linarith
  have key : ∀ x ∈ I, ∀ y ∈ I, x ≤ y → W x / W₁ x = W y / W₁ y := by
    intro x hx y hy hxy
    have hsub : Icc x y ⊆ I := hIc.out hx hy
    exact (constant_of_has_deriv_right_zero (f := fun x => W x / W₁ x)
      (fun z hz => (hR z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz => (hR z (hsub (Ico_subset_Icc_self hz))).hasDerivWithinAt) y ⟨hxy, le_rfl⟩).symm
  have : W ξ / W₁ ξ = W ξ₁ / W₁ ξ₁ := by
    rcases le_total ξ ξ₁ with h | h
    · exact key ξ hξ ξ₁ hξ₁ h
    · exact (key ξ₁ hξ₁ ξ hξ h).symm
  rw [← this]
  field_simp [(hpos ξ hξ).ne']

/-- **Decomposition on the recessive/dominant basis**: if `W₁ ≍ e^{uξ}` and `e^{uξ}W₂ ≥ ½`
on an interval unbounded below, every solution is `aW₂ + bW₁`. -/
theorem lg_decompose (hIo : IsOpen I) (hIc : I.OrdConnected) (hIn : I.Nonempty) (hu : 0 < u)
    (hψ : ContinuousOn ψ I) {W₂ : ℝ → ℝ}
    (hW₁ : IsLGSolution I (fun _ => u ^ 2) ψ W₁) (hW₂ : IsLGSolution I (fun _ => u ^ 2) ψ W₂)
    (hW : IsLGSolution I (fun _ => u ^ 2) ψ W)
    (hpos : ∀ ξ ∈ I, exp (u * ξ) / 2 ≤ W₁ ξ) (hle : ∀ ξ ∈ I, W₁ ξ ≤ 2 * exp (u * ξ))
    (h2 : ∀ ξ ∈ I, 1 / 2 ≤ exp (u * ξ) * W₂ ξ) (hunb : ∀ b, ∃ ξ ∈ I, ξ < b) :
    ∃ a b : ℝ, ∀ ξ ∈ I, W ξ = a * W₂ ξ + b * W₁ ξ := by
  have hW₁pos : ∀ ξ ∈ I, 0 < W₁ ξ := fun ξ hξ => lt_of_lt_of_le (by positivity) (hpos ξ hξ)
  have hfg : ContinuousOn (fun x => (fun _ => u ^ 2) x + ψ x) I := continuousOn_const.add hψ
  obtain ⟨ξ₁, hξ₁⟩ := hIn
  set ω := W₁ ξ₁ * deriv W₂ ξ₁ - deriv W₁ ξ₁ * W₂ ξ₁
  -- `ω ≠ 0`
  have hω : ω ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := lg_proportional_of_wronskian hIo hIc hW₁ hW₂ hW₁pos hξ₁ h0
    -- `e^{uξ}W₂ = c e^{uξ}W₁ ≤ 2|c|e^{2uξ} → 0`
    have htend : Tendsto (fun ξ => 2 * |c| * exp (2 * u * ξ)) atBot (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot
        (by positivity : 0 < 2 * u))).const_mul (2 * |c|)
      simpa [Function.comp_def] using this
    obtain ⟨b, hb⟩ := eventually_atBot.1 (htend.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2
      by norm_num)))
    obtain ⟨ξ, hξI, hξb⟩ := hunb b
    have e1 := h2 ξ hξI
    have e2 := hb ξ hξb.le
    rw [hc ξ hξI] at e1
    have e3 : exp (u * ξ) * (c * W₁ ξ) ≤ 2 * |c| * exp (2 * u * ξ) := by
      have h1 := hle ξ hξI
      have h0 := hW₁pos ξ hξI
      have hex : exp (2 * u * ξ) = exp (u * ξ) * exp (u * ξ) := by rw [← exp_add]; ring_nf
      rw [hex]
      calc exp (u * ξ) * (c * W₁ ξ) ≤ exp (u * ξ) * (|c| * W₁ ξ) := by
            gcongr; exact le_abs_self c
        _ ≤ exp (u * ξ) * (|c| * (2 * exp (u * ξ))) := by gcongr
        _ = _ := by ring
    linarith
  set a := (W₁ ξ₁ * deriv W ξ₁ - deriv W₁ ξ₁ * W ξ₁) / ω
  have hZ := IsLGSolution.sub_smul hIo hfg hW hW₂ a
  have hZ0 : W₁ ξ₁ * deriv (fun x => W x - a * W₂ x) ξ₁ -
      deriv W₁ ξ₁ * (fun x => W x - a * W₂ x) ξ₁ = 0 := by
    have hd : deriv (fun x => W x - a * W₂ x) ξ₁ = deriv W ξ₁ - a * deriv W₂ ξ₁ :=
      ((hW.hasDerivAt_deriv hIo hξ₁).1.sub ((hW₂.hasDerivAt_deriv hIo hξ₁).1.const_mul a)).deriv
    rw [hd]
    simp only [a, ω] at hω ⊢
    field_simp
    ring
  obtain ⟨b, hb⟩ := lg_proportional_of_wronskian hIo hIc hW₁ hZ hW₁pos hξ₁ hZ0
  refine ⟨a, b, fun ξ hξ => ?_⟩
  have := hb ξ hξ
  linarith

end prop

end Azurite.DLMF
