/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.Pole
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.RingTheory.Algebraic.Integral

@[expose] public section

/-!
# The base point and the poles

`docs/schneider_beta_plan.md`, F7.4.

* `exists_injective_choice`: an injective choice from finitely many infinite sets.
* `infinite_algebraic`: in every nonempty open subset of the strip there are infinitely many
  points `φ` with `sin²φ` algebraic (open mapping theorem).
* **`Margin.exists_base`**: a base parameter `e_b` as in `Margin.exists_local` whose zeros
  `Zf e_b i` are pairwise distinct points of the strip with `sin²` algebraic.
* **`exists_poles`**: for distinct points `w_i` of the strip, points `φ_m` (not among them) with
  `sin²φ_m` algebraic such that the matrix `1/(sin²w_i − sin²φ_m)²` is invertible (strictly
  diagonally dominant columns).
-/

namespace Azurite.Fermat

open Complex Set Filter Metric MeasureTheory
open scoped Real Topology ContDiff

variable {N : ℕ} [NeZero N]

theorem exists_injective_choice {ι α : Type*} [Finite ι] (S : ι → Set α)
    (hS : ∀ i, (S i).Infinite) : ∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ S i := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨a₀, -⟩ : ∃ a : ι → α, True := ⟨fun i => (hS i).nonempty.some, trivial⟩
  have h : ∀ s : Finset ι, ∃ f : ι → α, Set.InjOn f s ∧ ∀ i ∈ s, f i ∈ S i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨a₀, by simp, by simp⟩
    | insert a s ha ih =>
      obtain ⟨f, hf, hfS⟩ := ih
      obtain ⟨x, hxS, hx⟩ := ((hS a).sdiff (s.image f).finite_toSet).nonempty
      refine ⟨Function.update f a x, ?_, ?_⟩
      · intro i hi j hj hij
        have hupd : ∀ k ∈ s, Function.update f a x k = f k := fun k hk =>
          Function.update_of_ne (fun h : k = a => ha (h ▸ hk)) _ _
        have hxn : ∀ k ∈ s, x ≠ f k := fun k hk h =>
          hx (Finset.mem_coe.mpr (h ▸ Finset.mem_image_of_mem f hk))
        rcases Finset.mem_insert.mp hi with hia | hi' <;>
          rcases Finset.mem_insert.mp hj with hja | hj'
        · rw [hia, hja]
        · exfalso
          rw [hia, Function.update_self, hupd j hj'] at hij
          exact hxn j hj' hij
        · exfalso
          rw [hja, Function.update_self, hupd i hi'] at hij
          exact hxn i hi' hij.symm
        · rw [hupd i hi', hupd j hj'] at hij
          exact hf hi' hj' hij
      · intro i hi
        have hupd' : ∀ k ∈ s, Function.update f a x k = f k := fun k hk =>
          Function.update_of_ne (fun h : k = a => ha (h ▸ hk)) _ _
        rcases Finset.mem_insert.mp hi with hia | hi'
        · rw [hia, Function.update_self]
          exact hxS
        · rw [hupd' i hi']
          exact hfS i hi'
  obtain ⟨f, hf, hfS⟩ := h Finset.univ
  exact ⟨f, fun i j hij => hf (Finset.mem_coe.mpr (Finset.mem_univ i))
    (Finset.mem_coe.mpr (Finset.mem_univ j)) hij, fun i => hfS i (Finset.mem_univ i)⟩

theorem isAlgebraic_ratCast_add_mul_I (a b : ℚ) : IsAlgebraic ℚ ((a : ℂ) + b * I) := by
  have hI : IsAlgebraic ℚ I := by
    refine IsAlgebraic.of_pow (n := 2) two_pos ?_
    have h1 : (-1 : ℂ) = algebraMap ℚ ℂ (-1) := by simp
    rw [I_sq, h1]
    exact isAlgebraic_algebraMap _
  have ha : IsAlgebraic ℚ (a : ℂ) := isAlgebraic_algebraMap (R := ℚ) (A := ℂ) a
  have hb : IsAlgebraic ℚ (b : ℂ) := isAlgebraic_algebraMap (R := ℚ) (A := ℂ) b
  exact ha.add (hb.mul hI)

/-- Near every point of the strip there is a point with `sin²` algebraic. -/
theorem exists_algebraic_sin_sq {z₁ : ℂ} (hz₁ : z₁ ∈ oS) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ φ ∈ ball z₁ ρ, IsAlgebraic ℚ (Complex.sin φ ^ 2) := by
  have han : AnalyticAt ℂ (fun z => Complex.sin z ^ 2) z₁ := by fun_prop
  have hnc : ¬ ∀ᶠ z in 𝓝 z₁, Complex.sin z ^ 2 = Complex.sin z₁ ^ 2 := by
    intro hev
    have h1 : deriv (fun z => Complex.sin z ^ 2) z₁ = 0 := by
      have h2 : (fun z => Complex.sin z ^ 2) =ᶠ[𝓝 z₁] fun _ => Complex.sin z₁ ^ 2 := hev
      rw [h2.deriv_eq]
      simp
    have h3 := (hasDerivAt_sin_sq_sub z₁ z₁).deriv
    have h4 : deriv (fun z => Complex.sin z ^ 2 - Complex.sin z₁ ^ 2) z₁
        = deriv (fun z => Complex.sin z ^ 2) z₁ := by
      have : DifferentiableAt ℂ (fun z => Complex.sin z ^ 2) z₁ := by fun_prop
      rw [deriv_sub_const]
    rw [h4, h1] at h3
    exact mul_ne_zero (mul_ne_zero two_ne_zero (sin_ne_zero_of_mem_oS hz₁))
      (cos_ne_zero_of_mem_oS hz₁) h3.symm
  have hle := han.eventually_constant_or_nhds_le_map_nhds.resolve_left hnc
  have himg : (fun z => Complex.sin z ^ 2) '' ball z₁ ρ ∈ 𝓝 (Complex.sin z₁ ^ 2) :=
    hle (image_mem_map (ball_mem_nhds z₁ hρ))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp himg
  obtain ⟨a, ha⟩ := exists_rat_near (Complex.sin z₁ ^ 2).re (half_pos hδ)
  obtain ⟨b, hb⟩ := exists_rat_near (Complex.sin z₁ ^ 2).im (half_pos hδ)
  have hq : ((a : ℂ) + b * I) ∈ ball (Complex.sin z₁ ^ 2) δ := by
    rw [mem_ball, dist_comm, dist_eq_norm]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    simp only [sub_re, sub_im, add_re, add_im, ratCast_re, ratCast_im, mul_re, mul_im, I_re,
      I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    linarith
  obtain ⟨φ, hφ, hφq⟩ := hsub hq
  refine ⟨φ, hφ, ?_⟩
  have : Complex.sin φ ^ 2 = (a : ℂ) + b * I := hφq
  rw [this]
  exact isAlgebraic_ratCast_add_mul_I a b

theorem infinite_algebraic {O : Set ℂ} (hO : IsOpen O) (hne : O.Nonempty) (hsub : O ⊆ oS) :
    {φ | φ ∈ O ∧ IsAlgebraic ℚ (Complex.sin φ ^ 2)}.Infinite := by
  intro hfin
  obtain ⟨z₀, hz₀⟩ := hne
  have hOinf : O.Infinite := infinite_of_mem_nhds z₀ (hO.mem_nhds hz₀)
  obtain ⟨z₂, hz₂O, hz₂⟩ := (hOinf.sdiff hfin).nonempty
  have hopen : IsOpen (O \ {φ | φ ∈ O ∧ IsAlgebraic ℚ (Complex.sin φ ^ 2)}) :=
    hO.sdiff hfin.isClosed
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen z₂ ⟨hz₂O, hz₂⟩
  obtain ⟨φ, hφ, halg⟩ := exists_algebraic_sin_sq (hsub hz₂O) hρ
  exact (hball hφ).2 ⟨(hball hφ).1, halg⟩

namespace FermatTheta

variable {T : FermatTheta N} {W : Set (Idx N → ℂ)} {ε₀ Y₀ c : ℝ}

/-- **The base point.** -/
theorem Margin.exists_base (M : Margin T W ε₀ Y₀ c) (hW : IsOpen W) (hWc : Convex ℝ W)
    (hne : W.Nonempty) :
    ∃ e₀ ∈ W, ∃ (γ : Idx N → Grp N) (κ : Idx N → ℂ) (Zf : (Idx N → ℂ) → Idx N → ℂ) (r₀ : ℝ),
      0 < r₀ ∧ ball e₀ r₀ ⊆ W ∧ (∀ e ∈ ball e₀ r₀,
        ContDiffAt ℂ ω Zf e ∧ (∀ k, Zf e k ∈ oS ∧ T.mθ e (γ k) (Zf e k) = 0) ∧
        (∀ g, ∀ s ∈ oS, T.mθ e g s = 0 → ∃ k, γ k = g ∧ Zf e k = s) ∧
        Function.Injective (fun k => (γ k, Zf e k)) ∧
        (∀ k, (analyticOrderAt (T.mθ e (γ k)) (Zf e k)).toNat = 1) ∧
        patMap (fun k => (γ k, 1)) (Zf e) = e + κ) ∧
      (∀ i, IsAlgebraic ℚ (Complex.sin (Zf e₀ i) ^ 2)) ∧ Function.Injective (Zf e₀) := by
  obtain ⟨e₀, he₀, γ, κ, Zf, r₀, hr₀, hsub, hall, V, hV, hVall⟩ := M.exists_local hW hWc hne
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.mp hV
  have hζ : ∀ i, Zf e₀ i ∈ oS := fun i => ((hall e₀ (mem_ball_self hr₀)).2.1 i).1
  obtain ⟨w, hwinj, hw⟩ := exists_injective_choice
    (fun i : Idx N => {φ | φ ∈ ball (Zf e₀ i) ρ ∩ oS ∧ IsAlgebraic ℚ (Complex.sin φ ^ 2)})
    (fun i => infinite_algebraic (isOpen_ball.inter isOpen_oS)
      ⟨Zf e₀ i, mem_ball_self hρ, hζ i⟩ inter_subset_right)
  have hwV : w ∈ V := hρV (mem_ball.mpr ((dist_pi_lt_iff hρ).mpr fun i =>
    mem_ball.mp (hw i).1.1))
  obtain ⟨hmem, hZw⟩ := hVall w hwV
  obtain ⟨e₁, he₁def⟩ : ∃ e₁, e₁ = patMap (fun k => (γ k, 1)) w - κ := ⟨_, rfl⟩
  rw [← he₁def] at hmem hZw
  have hd : dist e₁ e₀ < r₀ := mem_ball.mp hmem
  have hsub' : ball e₁ (r₀ - dist e₁ e₀) ⊆ ball e₀ r₀ := fun e he => by
    rw [mem_ball] at he ⊢
    linarith [dist_triangle e e₁ e₀]
  refine ⟨e₁, hsub hmem, γ, κ, Zf, r₀ - dist e₁ e₀, by linarith, hsub'.trans hsub,
    fun e he => hall e (hsub' he), fun i => ?_, ?_⟩
  · rw [hZw]
    exact (hw i).2
  · rw [hZw]
    exact hwinj

end FermatTheta

/-- **The poles.** -/
theorem exists_poles {w : Idx N → ℂ} (hw : ∀ i, w i ∈ oS) (hinj : Function.Injective w) :
    ∃ φ : Idx N → ℂ, (∀ m, φ m ∈ oS) ∧ (∀ m, IsAlgebraic ℚ (Complex.sin (φ m) ^ 2)) ∧
      (∀ m i, φ m ≠ w i) ∧
      (Matrix.of fun i m : Idx N => hP (φ m) (w i) ^ 2).det ≠ 0 := by
  classical
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = Fintype.card (Idx N) := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := hp ▸ Nat.cast_nonneg _
  have hkey : ∀ m : Idx N, ∃ φ : ℂ, φ ∈ oS ∧ IsAlgebraic ℚ (Complex.sin φ ^ 2) ∧
      (∀ i, φ ≠ w i) ∧
      ∑ i ∈ Finset.univ.erase m, ‖hP φ (w i) ^ 2‖ < ‖hP φ (w m) ^ 2‖ := by
    intro m
    obtain ⟨d, hd, hdlt⟩ := exists_pos_lt_fintype
      (fun i : Idx N => if i = m then 1 else ‖Complex.sin (w i) ^ 2 - Complex.sin (w m) ^ 2‖)
      (fun i => by
        split_ifs with h
        · exact one_pos
        · exact norm_pos_iff.mpr (sin_sq_sub_ne_zero (oS_subset_cS (hw i)) (hw m)
            fun h' => h (hinj h')))
    have hdi : ∀ i, i ≠ m → d < ‖Complex.sin (w i) ^ 2 - Complex.sin (w m) ^ 2‖ := fun i hi => by
      have := hdlt i
      simpa [hi] using this
    obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = d / (2 * (p + 1)) := ⟨_, rfl⟩
    have hε : 0 < ε := by
      rw [hεdef]
      positivity
    have hεd : ε ≤ d / 2 := by
      rw [hεdef, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    have hcont : ContinuousAt (fun z => Complex.sin z ^ 2) (w m) := by fun_prop
    obtain ⟨δ₁, hδ₁, hδ₁b⟩ := Metric.continuousAt_iff.mp hcont ε hε
    obtain ⟨δ₂, hδ₂, hδ₂b⟩ := Metric.isOpen_iff.mp isOpen_oS (w m) (hw m)
    -- an algebraic point of the punctured ball
    have hopen : IsOpen (ball (w m) (min δ₁ δ₂) \ {w m}) :=
      isOpen_ball.sdiff isClosed_singleton
    have hne : (ball (w m) (min δ₁ δ₂) \ {w m}).Nonempty := by
      have hinf : (ball (w m) (min δ₁ δ₂)).Infinite :=
        infinite_of_mem_nhds (w m) (ball_mem_nhds _ (lt_min hδ₁ hδ₂))
      exact (hinf.sdiff (finite_singleton (w m))).nonempty
    obtain ⟨φ, ⟨hφO, hφalg⟩⟩ := (infinite_algebraic hopen hne fun z hz =>
      hδ₂b (ball_subset_ball (min_le_right _ _) hz.1)).nonempty
    have hφS : φ ∈ oS := hδ₂b (ball_subset_ball (min_le_right _ _) hφO.1)
    have hφm : φ ≠ w m := fun h => hφO.2 (by simp [h])
    have hξ : ‖Complex.sin φ ^ 2 - Complex.sin (w m) ^ 2‖ < ε := by
      have := hδ₁b (mem_ball.mp (ball_subset_ball (min_le_left _ _) hφO.1))
      rwa [dist_eq_norm] at this
    have hξ0 : 0 < ‖Complex.sin (w m) ^ 2 - Complex.sin φ ^ 2‖ :=
      norm_pos_iff.mpr (sin_sq_sub_ne_zero (oS_subset_cS (hw m)) hφS (Ne.symm hφm))
    have hfar : ∀ i, i ≠ m → d / 2 ≤ ‖Complex.sin (w i) ^ 2 - Complex.sin φ ^ 2‖ := fun i hi => by
      have h1 := hdi i hi
      have h2 := norm_sub_le_norm_sub_add_norm_sub (Complex.sin (w i) ^ 2) (Complex.sin φ ^ 2)
        (Complex.sin (w m) ^ 2)
      linarith
    refine ⟨φ, hφS, hφalg, fun i hi => ?_, ?_⟩
    · by_cases him : i = m
      · exact hφm (hi.trans (by rw [him]))
      · have := hfar i him
        rw [hi, sub_self, norm_zero] at this
        linarith
    · have hsmall : ∀ i ∈ Finset.univ.erase m, ‖hP φ (w i) ^ 2‖ ≤ 4 / d ^ 2 := fun i hi => by
        have h1 := hfar i (Finset.ne_of_mem_erase hi)
        have hpos : 0 < ‖Complex.sin (w i) ^ 2 - Complex.sin φ ^ 2‖ :=
          lt_of_lt_of_le (by positivity) h1
        rw [hP, norm_pow, norm_inv, inv_pow, inv_eq_one_div,
          div_le_div_iff₀ (pow_pos hpos 2) (by positivity)]
        nlinarith [mul_le_mul h1 h1 (by positivity) hpos.le]
      have hcard : ((Finset.univ.erase m).card : ℝ) ≤ p := by
        rw [hp]
        exact_mod_cast Finset.card_le_univ _
      have hsum : ∑ i ∈ Finset.univ.erase m, ‖hP φ (w i) ^ 2‖ ≤ p * (4 / d ^ 2) := by
        refine (Finset.sum_le_sum hsmall).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      have hbig : 1 / ε ^ 2 < ‖hP φ (w m) ^ 2‖ := by
        have h3 : ‖Complex.sin (w m) ^ 2 - Complex.sin φ ^ 2‖ < ε := by
          rwa [norm_sub_rev]
        rw [hP, norm_pow, norm_inv, inv_pow, inv_eq_one_div,
          div_lt_div_iff₀ (by positivity) (pow_pos hξ0 2)]
        nlinarith [mul_lt_mul'' h3 h3 (norm_nonneg _) (norm_nonneg _)]
      have hcmp : p * (4 / d ^ 2) ≤ 1 / ε ^ 2 := by
        rw [hεdef, div_pow, one_div_div, mul_pow]
        rw [show p * (4 / d ^ 2) = 4 * p / d ^ 2 by ring]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith
      linarith
  choose φ h1 h2 h3 h4 using hkey
  exact ⟨φ, h1, h2, h3, det_ne_zero_of_sum_col_lt_diag fun m => h4 m⟩

end Azurite.Fermat
