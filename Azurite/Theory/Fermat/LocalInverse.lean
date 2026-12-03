/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.Stable
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

/-!
# The local inverse of the Abel map (Jacobi inversion, locally)

`docs/schneider_beta_plan.md`, plan Y′ (Y′5).

* `contDiffAt_patMap`: the Abel map `patMap p` is analytic on configurations in the open strip.
* `Margin.patMap_eq`: if `(γ k, z k)` enumerates the zeros of a parameter `e`, all simple, then
  `Σ_k U (γ k) (z k) = e + κ`.
* **`Margin.exists_local`**: there are a parameter `e₀`, sheets `γ k`, a constant `κ` and an
  analytic map `Zf` on a ball around `e₀` such that for every `e` in the ball the zeros of
  `θ(U − e)` on the curve are exactly the `g` points `(γ k, Zf e k)`, and
  `Σ_k U (γ k) (Zf e k) = e + κ`; moreover `Zf` maps onto a neighbourhood of `Zf e₀`.
-/

namespace Azurite.Fermat

open Complex Set Filter Metric MeasureTheory
open scoped Real Topology ContDiff

variable {N : ℕ} [NeZero N]

theorem exists_pos_lt_fintype {α : Type*} [Fintype α] (b : α → ℝ) (hb : ∀ a, 0 < b a) :
    ∃ ρ > 0, ∀ a, ρ < b a := by
  classical
  have h : ∀ s : Finset α, ∃ ρ > 0, ∀ a ∈ s, ρ < b a := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert a s _ ih =>
      obtain ⟨ρ, hρ, hs⟩ := ih
      refine ⟨min ρ (b a / 2), lt_min hρ (half_pos (hb a)), fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (min_le_right _ _).trans_lt (half_lt_self (hb x))
      · exact (min_le_left _ _).trans_lt (hs x hx)
  obtain ⟨ρ, hρ, hall⟩ := h Finset.univ
  exact ⟨ρ, hρ, fun a => hall a (Finset.mem_univ a)⟩

theorem contDiffAt_U (g : Grp N) {φ : ℂ} (hφ : φ ∈ oS) : ContDiffAt ℂ ω (U g) φ := by
  have hd : DifferentiableOn ℂ (U g) oS := fun z hz =>
    (hasDerivAt_U g (mem_Sdom_of_mem_oS hz)).differentiableAt.differentiableWithinAt
  exact (hd.analyticAt (isOpen_oS.mem_nhds hφ)).contDiffAt

theorem contDiffAt_patMap (p : Idx N → Grp N × ℕ) {w : Idx N → ℂ} (hw : ∀ k, w k ∈ oS) :
    ContDiffAt ℂ ω (patMap p) w := by
  have hfun : patMap p = fun w : Idx N → ℂ => ∑ k : Idx N, ((p k).2 : ℂ) • U (p k).1 (w k) := by
    funext w
    rfl
  rw [hfun]
  refine ContDiffAt.sum fun k _ => ?_
  have h1 : ContDiffAt ℂ ω (fun w : Idx N → ℂ => w k) w :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Idx N => ℂ) k).contDiff.contDiffAt
  exact ((contDiffAt_U (p k).1 (hw k)).comp w h1).const_smul ((p k).2 : ℂ)

namespace FermatTheta

variable {T : FermatTheta N} {W : Set (Idx N → ℂ)} {ε₀ Y₀ c : ℝ}

/-- The Abel sum of an enumeration of simple zeros. -/
theorem Margin.patMap_eq (M : Margin T W ε₀ Y₀ c) {κ : Idx N → ℂ}
    (hκ : ∀ e ∈ W, ∀ Z : Grp N → Finset ℂ,
      (∀ g z, z ∈ Z g ↔ z ∈ oS ∧ T.mθ e g z = 0) → ∀ j,
      (∑ g : Grp N, ∑ s ∈ Z g, ((analyticOrderAt (T.mθ e g) s).toNat : ℂ) * U g s j)
        = e j + κ j)
    {e : Idx N → ℂ} (he : e ∈ W) {γ : Idx N → Grp N} {z : Idx N → ℂ}
    (h1 : ∀ k, z k ∈ oS ∧ T.mθ e (γ k) (z k) = 0)
    (h2 : ∀ g, ∀ s ∈ oS, T.mθ e g s = 0 → ∃ k, γ k = g ∧ z k = s)
    (h3 : Function.Injective fun k => (γ k, z k))
    (h4 : ∀ k, (analyticOrderAt (T.mθ e (γ k)) (z k)).toNat = 1) :
    patMap (fun k => (γ k, 1)) z = e + κ := by
  classical
  obtain ⟨Z, hZ⟩ : ∃ Z : Grp N → Finset ℂ, ∀ g s, s ∈ Z g ↔ s ∈ oS ∧ T.mθ e g s = 0 :=
    ⟨fun g => ((M.good e he).finite_zeros g).1.toFinset, fun g s => Set.Finite.mem_toFinset _⟩
  funext j
  have hD : (Finset.univ : Finset (Grp N)).sigma Z
      = Finset.univ.image fun k : Idx N => (⟨γ k, z k⟩ : Σ _ : Grp N, ℂ) := by
    ext d
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hd
      obtain ⟨k, hk1, hk2⟩ := h2 d.1 d.2 ((hZ _ _).mp hd).1 ((hZ _ _).mp hd).2
      exact ⟨k, Sigma.ext hk1 (heq_of_eq hk2)⟩
    · rintro ⟨k, rfl⟩
      exact (hZ _ _).mpr (h1 k)
  have hinj : Function.Injective fun k : Idx N => (⟨γ k, z k⟩ : Σ _ : Grp N, ℂ) := by
    intro k k' h
    have h' : γ k = γ k' ∧ z k = z k' := by
      have := Sigma.mk.inj_iff.mp h
      exact ⟨this.1, eq_of_heq this.2⟩
    exact h3 (Prod.ext h'.1 h'.2)
  have hsum := hκ e he Z hZ j
  rw [← Finset.sum_sigma Finset.univ Z
    (fun d => ((analyticOrderAt (T.mθ e d.1) d.2).toNat : ℂ) * U d.1 d.2 j), hD,
    Finset.sum_image fun a _ b _ h => hinj h] at hsum
  simp only [h4, Nat.cast_one, one_mul] at hsum
  rw [← show (e + κ) j = e j + κ j from rfl] at hsum
  rw [← hsum]
  simp [patMap, Finset.sum_apply]

end FermatTheta

theorem mem_cRect_sq {s z : ℂ} {ρ : ℝ} :
    z ∈ cRect (s - ρ * (1 + I)) (s + ρ * (1 + I)) ↔ |z.re - s.re| ≤ ρ ∧ |z.im - s.im| ≤ ρ := by
  simp only [cRect, mem_ofPred_eq, mem_Icc, sub_re, add_re, sub_im, add_im, mul_re, mul_im,
    ofReal_re, ofReal_im, one_re, one_im, I_re, I_im, abs_le]
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨a, b⟩, c, d⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem mem_oRect_sq {s z : ℂ} {ρ : ℝ} :
    z ∈ oRect (s - ρ * (1 + I)) (s + ρ * (1 + I)) ↔ |z.re - s.re| < ρ ∧ |z.im - s.im| < ρ := by
  simp only [oRect, mem_ofPred_eq, sub_re, add_re, sub_im, add_im, mul_re, mul_im,
    ofReal_re, ofReal_im, one_re, one_im, I_re, I_im, abs_lt]
  constructor
  · rintro ⟨a, b, c, d⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨a, b⟩, c, d⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

namespace FermatTheta

variable {T : FermatTheta N} {W : Set (Idx N → ℂ)} {ε₀ Y₀ c : ℝ}

/-- **Local Jacobi inversion on the Fermat curve.** -/
theorem Margin.exists_local (M : Margin T W ε₀ Y₀ c) (hW : IsOpen W) (hWc : Convex ℝ W)
    (hne : W.Nonempty) :
    ∃ e₀ ∈ W, ∃ (γ : Idx N → Grp N) (κ : Idx N → ℂ) (Zf : (Idx N → ℂ) → Idx N → ℂ) (r₀ : ℝ),
      0 < r₀ ∧ ball e₀ r₀ ⊆ W ∧ (∀ e ∈ ball e₀ r₀,
        ContDiffAt ℂ ω Zf e ∧ (∀ k, Zf e k ∈ oS ∧ T.mθ e (γ k) (Zf e k) = 0) ∧
        (∀ g, ∀ s ∈ oS, T.mθ e g s = 0 → ∃ k, γ k = g ∧ Zf e k = s) ∧
        Function.Injective (fun k => (γ k, Zf e k)) ∧
        (∀ k, (analyticOrderAt (T.mθ e (γ k)) (Zf e k)).toNat = 1) ∧
        patMap (fun k => (γ k, 1)) (Zf e) = e + κ) ∧
      ∃ V ∈ 𝓝 (Zf e₀), ∀ w' ∈ V, patMap (fun k => (γ k, 1)) w' - κ ∈ ball e₀ r₀ ∧
        Zf (patMap (fun k => (γ k, 1)) w' - κ) = w' := by
  classical
  have hπ := Real.pi_pos
  obtain ⟨κ, hκ⟩ := M.exists_kappa hW hWc hne
  obtain ⟨e₃, he₃, γ, w, h1, h2, h3, h4, h5⟩ := M.exists_regular hW hWc hne
  obtain ⟨p, hp⟩ : ∃ p : Idx N → Grp N × ℕ, p = fun k => (γ k, 1) := ⟨_, rfl⟩
  rw [← hp] at h5
  have hw : ∀ k, w k ∈ oS := fun k => (h1 k).1
  have hSw : patMap p w = e₃ + κ := by
    rw [hp]
    exact M.patMap_eq hκ he₃ h1 h2 h3 fun k => h4 _ _ (h1 k).1 (h1 k).2
  -- the local inverse of the Abel map
  let A : (Idx N → ℂ) ≃L[ℂ] (Idx N → ℂ) :=
    (LinearEquiv.ofInjectiveEndo (patD p w : (Idx N → ℂ) →ₗ[ℂ] (Idx N → ℂ))
      h5).toContinuousLinearEquiv
  have hA : (A : (Idx N → ℂ) →L[ℂ] (Idx N → ℂ)) = patD p w := by
    ext x
    rfl
  have hd' : HasFDerivAt (patMap p) (A : (Idx N → ℂ) →L[ℂ] (Idx N → ℂ)) w := by
    rw [hA]
    exact hasFDerivAt_patMap p hw
  have hc := contDiffAt_patMap p hw
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : OpenPartialHomeomorph (Idx N → ℂ) (Idx N → ℂ),
      Φ = hc.toOpenPartialHomeomorph (patMap p) hd' hω := ⟨_, rfl⟩
  have hΦcoe : ∀ z, Φ z = patMap p z := fun z => by rw [hΦ]; rfl
  have hws : w ∈ Φ.source := by
    rw [hΦ]
    exact hc.mem_toOpenPartialHomeomorph_source hd' hω
  have hsymm : ContDiffAt ℂ ω Φ.symm (patMap p w) := by
    rw [hΦ]
    exact hc.to_localInverse hd' hω
  obtain ⟨O, hOsub, hOo, hOmem⟩ := _root_.eventually_nhds_iff.mp (hsymm.eventually (by simp))
  rw [hSw] at hOmem
  obtain ⟨rO, hrO, hrOsub⟩ := Metric.isOpen_iff.mp hOo _ hOmem
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp Φ.open_source w hws
  -- the squares
  have hsep : ∀ k k', γ k = γ k' → k ≠ k' →
      0 < max |(w k).re - (w k').re| |(w k).im - (w k').im| := by
    intro k k' hg hkk
    by_contra hle
    push Not at hle
    have h6 : |(w k).re - (w k').re| ≤ 0 := (le_max_left _ _).trans hle
    have h7 : |(w k).im - (w k').im| ≤ 0 := (le_max_right _ _).trans hle
    have h8 : w k = w k' := Complex.ext (by linarith [abs_nonpos_iff.mp h6])
      (by linarith [abs_nonpos_iff.mp h7])
    exact hkk (h3 (Prod.ext hg h8))
  obtain ⟨ρ', hρ', hρb⟩ := exists_pos_lt_fintype
    (fun kk : Idx N × Idx N => min (w kk.1).re (min (π / 2 - (w kk.1).re)
      (if γ kk.1 = γ kk.2 ∧ kk.1 ≠ kk.2 then
        max |(w kk.1).re - (w kk.2).re| |(w kk.1).im - (w kk.2).im| / 2 else 1)))
    (fun kk => by
      refine lt_min (hw kk.1).1 (lt_min (by linarith [(hw kk.1).2]) ?_)
      split_ifs with hcond
      · exact half_pos (hsep _ _ hcond.1 hcond.2)
      · exact one_pos)
  obtain ⟨ρ, hρ, hρle, hρ3⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ' ∧ ρ < δ / 2 :=
    ⟨min ρ' (δ / 4), lt_min hρ' (by positivity), min_le_left _ _,
      lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
  have hρ1 : ∀ k, ρ < (w k).re := fun k =>
    hρle.trans_lt ((hρb (k, k)).trans_le (min_le_left _ _))
  have hρ2 : ∀ k, ρ < π / 2 - (w k).re := fun k =>
    hρle.trans_lt ((hρb (k, k)).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ4 : ∀ k k', γ k = γ k' → k ≠ k' →
      2 * ρ < max |(w k).re - (w k').re| |(w k).im - (w k').im| := by
    intro k k' hg hkk
    have := (hρb (k, k')).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    simp only [hg, hkk, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at this
    linarith
  have hQ : ∀ k, cRect (w k - ρ * (1 + I)) (w k + ρ * (1 + I)) ⊆ oS := by
    intro k z hz
    obtain ⟨h6, -⟩ := mem_cRect_sq.mp hz
    have := abs_le.mp h6
    exact ⟨by linarith [hρ1 k], by linarith [hρ2 k]⟩
  have hcenter : ∀ k, w k ∈ oRect (w k - ρ * (1 + I)) (w k + ρ * (1 + I)) := fun k =>
    mem_oRect_sq.mpr ⟨by simpa using hρ, by simpa using hρ⟩
  have hdisj : ∀ k k' (z z' : ℂ), γ k = γ k' → z = z' →
      z ∈ cRect (w k - ρ * (1 + I)) (w k + ρ * (1 + I)) →
      z' ∈ cRect (w k' - ρ * (1 + I)) (w k' + ρ * (1 + I)) → k = k' := by
    intro k k' z z' hg hzz hz hz'
    subst hzz
    by_contra hkk
    have h6 := mem_cRect_sq.mp hz
    have h7 := mem_cRect_sq.mp hz'
    have h8 := hρ4 k k' hg hkk
    have h9 : |(w k).re - (w k').re| ≤ 2 * ρ := by
      have := abs_sub_le (w k).re z.re (w k').re
      rw [abs_sub_comm (w k).re z.re] at this
      linarith [h6.1, h7.1]
    have h10 : |(w k).im - (w k').im| ≤ 2 * ρ := by
      have := abs_sub_le (w k).im z.im (w k').im
      rw [abs_sub_comm (w k).im z.im] at this
      linarith [h6.2, h7.2]
    exact absurd h8 (not_lt.mpr (max_le h9 h10))
  have hzero₃ : ∀ k, ∀ z ∈ cRect (w k - ρ * (1 + I)) (w k + ρ * (1 + I)),
      T.mθ e₃ (γ k) z = 0 → z = w k := by
    intro k z hz hz0
    obtain ⟨k', hk1, hk2⟩ := h2 (γ k) z (hQ k hz) hz0
    have := hdisj k' k (w k') z hk1 hk2 (oRect_subset_cRect _ _ (hcenter k')) hz
    rw [← hk2, this]
  have hxy : ∀ k, (w k - ρ * (1 + I)).re < (w k + ρ * (1 + I)).re ∧
      (w k - ρ * (1 + I)).im < (w k + ρ * (1 + I)).im := fun k => by
    constructor <;> simp <;> linarith
  have hstab := fun k => M.stable_square hW he₃ (hxy k).1 (hxy k).2 (hQ k) (hcenter k) (h1 k).2
    (hzero₃ k) (h4 _ _ (h1 k).1 (h1 k).2)
  choose rk hrk hrkW hstabk using hstab
  obtain ⟨r', hr', hr'lt⟩ := exists_pos_lt_fintype rk hrk
  have hballW : ball e₃ (min r' rO) ⊆ W := by
    intro e he
    obtain ⟨r₁, hr₁, hsub⟩ := Metric.isOpen_iff.mp hW e₃ he₃
    rcases isEmpty_or_nonempty (Idx N) with hE | ⟨⟨k⟩⟩
    · have : e = e₃ := Subsingleton.elim _ _
      rw [this]
      exact he₃
    · exact hrkW k (lt_of_lt_of_le (mem_ball.mp he)
        ((min_le_left _ _).trans (hr'lt k).le))
  have hopen : ∃ V ∈ 𝓝 (Φ.symm (e₃ + κ)), ∀ w' ∈ V,
      patMap (fun k => (γ k, 1)) w' - κ ∈ ball e₃ (min r' rO) ∧
        Φ.symm (patMap (fun k => (γ k, 1)) w' - κ + κ) = w' := by
    have hsw : Φ.symm (e₃ + κ) = w := by rw [← hSw, ← hΦcoe, Φ.left_inv hws]
    rw [hsw, ← hp]
    have hcw : ContinuousAt (patMap p) w := hc.continuousAt
    have hpre : patMap p ⁻¹' ball (e₃ + κ) (min r' rO) ∈ 𝓝 w :=
      hcw.preimage_mem_nhds (by
        rw [hSw]
        exact ball_mem_nhds _ (lt_min hr' hrO))
    refine ⟨Φ.source ∩ patMap p ⁻¹' ball (e₃ + κ) (min r' rO),
      inter_mem (Φ.open_source.mem_nhds hws) hpre, fun w' hw' => ⟨?_, ?_⟩⟩
    · have h6 : dist (patMap p w') (e₃ + κ) < min r' rO := mem_ball.mp hw'.2
      rw [dist_eq_norm] at h6
      rw [mem_ball, dist_eq_norm,
        show patMap p w' - κ - e₃ = patMap p w' - (e₃ + κ) by abel]
      exact h6
    · rw [sub_add_cancel, ← hΦcoe, Φ.left_inv hw'.1]
  refine ⟨e₃, he₃, γ, κ, fun e => Φ.symm (e + κ), min r' rO, lt_min hr' hrO, hballW,
    fun e he => ?_, hopen⟩
  have heW := hballW he
  have hde : dist e e₃ < min r' rO := mem_ball.mp he
  have hstab_e := fun k => hstabk k e
    (mem_ball.mpr (lt_of_lt_of_le hde ((min_le_left _ _).trans (hr'lt k).le)))
  choose z hzo hz0 hzord hzuniq using hstab_e
  -- the points `z k` are all the zeros
  obtain ⟨Z, hZ⟩ : ∃ Z : Grp N → Finset ℂ, ∀ g s, s ∈ Z g ↔ s ∈ oS ∧ T.mθ e g s = 0 :=
    ⟨fun g => ((M.good e heW).finite_zeros g).1.toFinset, fun g s => Set.Finite.mem_toFinset _⟩
  obtain ⟨hordpos, hcount⟩ := M.count_eq heW hZ
  have hzS : ∀ k, z k ∈ oS := fun k => hQ k (oRect_subset_cRect _ _ (hzo k))
  have hinj : Function.Injective fun k : Idx N => (⟨γ k, z k⟩ : Σ _ : Grp N, ℂ) := by
    intro k k' h
    have h' := Sigma.mk.inj_iff.mp h
    exact hdisj k k' (z k) (z k') h'.1 (eq_of_heq h'.2) (oRect_subset_cRect _ _ (hzo k))
      (oRect_subset_cRect _ _ (hzo k'))
  have himg : Finset.univ.image (fun k : Idx N => (⟨γ k, z k⟩ : Σ _ : Grp N, ℂ))
      = (Finset.univ : Finset (Grp N)).sigma Z := by
    refine Finset.eq_of_subset_of_card_le (fun d hd => ?_) ?_
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hd
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and]
      exact (hZ _ _).mpr ⟨hzS k, hz0 k⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ← hcount,
        ← Finset.sum_sigma Finset.univ Z (fun d => (analyticOrderAt (T.mθ e d.1) d.2).toNat),
        Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun d hd => ?_
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and] at hd
      exact hordpos d.1 d.2 hd
  have hexh : ∀ g, ∀ s ∈ oS, T.mθ e g s = 0 → ∃ k, γ k = g ∧ z k = s := by
    intro g s hs hs0
    have hmem : (⟨g, s⟩ : Σ _ : Grp N, ℂ) ∈ (Finset.univ : Finset (Grp N)).sigma Z := by
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and]
      exact (hZ g s).mpr ⟨hs, hs0⟩
    rw [← himg] at hmem
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hmem
    have h' := Sigma.mk.inj_iff.mp hk
    exact ⟨k, h'.1, eq_of_heq h'.2⟩
  have hinj' : Function.Injective fun k => (γ k, z k) := by
    intro k k' h
    exact hinj (by
      have h6 := (Prod.ext_iff.mp h)
      exact Sigma.ext h6.1 (heq_of_eq h6.2))
  have hSz : patMap p z = e + κ := by
    rw [hp]
    exact M.patMap_eq hκ heW (fun k => ⟨hzS k, hz0 k⟩) hexh hinj' hzord
  -- `z` is the value of the local inverse
  have hzsrc : z ∈ Φ.source := by
    refine hδsub (mem_ball.mpr ((dist_pi_lt_iff hδ).mpr fun k => ?_))
    have h6 := mem_oRect_sq.mp (hzo k)
    rw [dist_eq_norm]
    calc ‖z k - w k‖ ≤ |(z k - w k).re| + |(z k - w k).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ < δ := by
          simp only [sub_re, sub_im]
          linarith [h6.1, h6.2]
  have hZf : Φ.symm (e + κ) = z := by rw [← hSz, ← hΦcoe, Φ.left_inv hzsrc]
  have heO : e + κ ∈ O := hrOsub (by
    rw [mem_ball, dist_add_right]
    exact lt_of_lt_of_le hde (min_le_right _ _))
  refine ⟨(hOsub _ heO).comp e (contDiffAt_id.add contDiffAt_const), ?_⟩
  simp only [hZf]
  exact ⟨fun k => ⟨hzS k, hz0 k⟩, hexh, hinj', hzord, hp ▸ hSz⟩

end FermatTheta

end Azurite.Fermat
