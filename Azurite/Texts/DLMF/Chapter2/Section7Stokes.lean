/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter2.Section7Solutions

@[expose] public section

/-!
# DLMF 2.7.14–2.7.17: solutions at a rank-one singularity, connection formulas

Expansions in sectors of the logarithmic variable (`HasExpansionOn`, `phSector`), and the
connection argument of Olver (1997b, Ch. 7, Theorem 2.2): a solution `V` with an expansion in the
closed sector `|ph u| ≤ π` satisfies `V(ζ) = e^{2πiμ} V(ζ − 2πi) + C X(ζ)` for a solution `X`
recessive in `π/2 < ph u < 3π/2` (`connection`), and therefore keeps its expansion up to
`ph u = 3π/2 − δ`.
-/

open Complex Filter Topology Set Metric Finset
open scoped Real

namespace Azurite.DLMF

/-- The sector `lo ≤ ℑζ + ω ≤ hi` of the logarithmic variable (`ℑζ + ω = ph((λ₂ − λ₁)z)`). -/
def phSector (ω lo hi : ℝ) : Set ℂ := {ζ : ℂ | lo ≤ ζ.im + ω ∧ ζ.im + ω ≤ hi}

/-- `V(ζ) = e^{λz}(cz)^μ (∑_{s<K} Aₛ z^{−s} + O(z^{−K}))` for every `K`, as `ℜζ → ∞` in `S`
(`z = e^ζ`, `(cz)^μ = e^{μ(c + ζ)}`). -/
def HasExpansionOn (V : ℂ → ℂ) (lam mu c : ℂ) (A : ℕ → ℂ) (S : Set ℂ) : Prop :=
  ∀ K : ℕ, ∃ C R₀ : ℝ, ∀ ζ ∈ S, R₀ ≤ ζ.re →
    ‖V ζ - rkE lam mu c ζ * ∑ s ∈ range K, A s * (cexp ζ)⁻¹ ^ s‖ ≤
      C * ‖rkE lam mu c ζ‖ * ‖cexp ζ‖ ^ (-(K : ℝ))

/-- `X = O(e^{λz}(cz)^μ z^{−K})` for every `K` in `S`: `X` is recessive there. -/
def IsRecessiveOn (X : ℂ → ℂ) (lam mu c : ℂ) (S : Set ℂ) : Prop :=
  ∀ K : ℕ, ∃ C R₀ : ℝ, ∀ ζ ∈ S, R₀ ≤ ζ.re → ‖X ζ‖ ≤ C * ‖rkE lam mu c ζ‖ * ‖cexp ζ‖ ^ (-(K : ℝ))

theorem norm_cexp_rpow (ζ : ℂ) (K : ℝ) : ‖cexp ζ‖ ^ (-K) = Real.exp (-K * ζ.re) := by
  rw [Complex.norm_exp, ← Real.exp_mul]; ring_nf

theorem HasExpansionOn.mono {V : ℂ → ℂ} {lam mu c : ℂ} {A : ℕ → ℂ} {S T : Set ℂ}
    (h : HasExpansionOn V lam mu c A S) (hTS : T ⊆ S) : HasExpansionOn V lam mu c A T :=
  fun K => by obtain ⟨C, R₀, hC⟩ := h K; exact ⟨C, R₀, fun ζ hζ => hC ζ (hTS hζ)⟩

theorem HasExpansionOn.union {V : ℂ → ℂ} {lam mu c : ℂ} {A : ℕ → ℂ} {S T : Set ℂ}
    (h : HasExpansionOn V lam mu c A S) (h' : HasExpansionOn V lam mu c A T) :
    HasExpansionOn V lam mu c A (S ∪ T) := fun K => by
  obtain ⟨C, R₀, hC⟩ := h K
  obtain ⟨C', R₀', hC'⟩ := h' K
  refine ⟨max C C', max R₀ R₀', fun ζ hζ hr => ?_⟩
  have hpos : 0 ≤ ‖rkE lam mu c ζ‖ * ‖cexp ζ‖ ^ (-(K : ℝ)) := by positivity
  rcases hζ with hζ | hζ
  · refine (hC ζ hζ (le_trans (le_max_left _ _) hr)).trans ?_
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
  · refine (hC' ζ hζ (le_trans (le_max_right _ _) hr)).trans ?_
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hpos

theorem rkE_add {lam mu c τ : ℂ} (hτ : cexp τ = 1) (ζ : ℂ) :
    rkE lam mu c (ζ + τ) = rkE lam mu (c + τ) ζ := by
  simp only [rkE, Complex.exp_add, hτ, mul_one]
  congr 2; ring

theorem rkE_shift_const (lam mu c d ζ : ℂ) :
    cexp (mu * d) * rkE lam mu c ζ = rkE lam mu (c + d) ζ := by
  simp only [rkE, ← Complex.exp_add]
  congr 1; ring

/-- Expansions of `V(· + τ)` for an imaginary period `τ` (`e^τ = 1`). -/
theorem HasExpansionOn.shift {V : ℂ → ℂ} {lam mu c : ℂ} {A : ℕ → ℂ} {S : Set ℂ}
    (h : HasExpansionOn V lam mu c A S) {τ : ℂ} (hτ : cexp τ = 1) (hτr : τ.re = 0) :
    HasExpansionOn (fun ζ => V (ζ + τ)) lam mu (c + τ) A {ζ | ζ + τ ∈ S} := fun K => by
  obtain ⟨C, R₀, hC⟩ := h K
  refine ⟨C, R₀, fun ζ hζ hr => ?_⟩
  have := hC (ζ + τ) hζ (by simp [hτr, hr])
  rwa [rkE_add hτ, Complex.exp_add, hτ, mul_one] at this

/-- Expansions of `e^{μd} V` with the constant `c + d`. -/
theorem HasExpansionOn.const_mul {V : ℂ → ℂ} {lam mu c : ℂ} {A : ℕ → ℂ} {S : Set ℂ}
    (h : HasExpansionOn V lam mu c A S) (d : ℂ) :
    HasExpansionOn (fun ζ => cexp (mu * d) * V ζ) lam mu (c + d) A S := fun K => by
  obtain ⟨C, R₀, hC⟩ := h K
  refine ⟨C, R₀, fun ζ hζ hr => ?_⟩
  have := hC ζ hζ hr
  rw [← rkE_shift_const lam mu c d ζ]
  have hn : ‖cexp (mu * d)‖ ≥ 0 := norm_nonneg _
  calc ‖cexp (mu * d) * V ζ - cexp (mu * d) * rkE lam mu c ζ *
        ∑ s ∈ range K, A s * (cexp ζ)⁻¹ ^ s‖
      = ‖cexp (mu * d)‖ * ‖V ζ - rkE lam mu c ζ * ∑ s ∈ range K, A s * (cexp ζ)⁻¹ ^ s‖ := by
        rw [← norm_mul]; congr 1; ring
    _ ≤ ‖cexp (mu * d)‖ * (C * ‖rkE lam mu c ζ‖ * ‖cexp ζ‖ ^ (-(K : ℝ))) :=
        mul_le_mul_of_nonneg_left this hn
    _ = C * ‖cexp (mu * d) * rkE lam mu c ζ‖ * ‖cexp ζ‖ ^ (-(K : ℝ)) := by
        rw [norm_mul]; ring

/-- Adding a recessive term does not change an expansion. -/
theorem HasExpansionOn.add_recessive {V X : ℂ → ℂ} {lam mu c : ℂ} {A : ℕ → ℂ} {S : Set ℂ}
    (h : HasExpansionOn V lam mu c A S) (hX : IsRecessiveOn X lam mu c S) (B : ℂ) :
    HasExpansionOn (fun ζ => V ζ + B * X ζ) lam mu c A S := fun K => by
  obtain ⟨C, R₀, hC⟩ := h K
  obtain ⟨C', R₀', hC'⟩ := hX K
  refine ⟨C + ‖B‖ * C', max R₀ R₀', fun ζ hζ hr => ?_⟩
  have h1 := hC ζ hζ (le_trans (le_max_left _ _) hr)
  have h2 := hC' ζ hζ (le_trans (le_max_right _ _) hr)
  calc ‖V ζ + B * X ζ - rkE lam mu c ζ * ∑ s ∈ range K, A s * (cexp ζ)⁻¹ ^ s‖
      ≤ ‖V ζ - rkE lam mu c ζ * ∑ s ∈ range K, A s * (cexp ζ)⁻¹ ^ s‖ + ‖B‖ * ‖X ζ‖ := by
        rw [← norm_mul]
        refine le_trans (le_of_eq ?_) (norm_add_le _ _)
        congr 1; ring
    _ ≤ C * ‖rkE lam mu c ζ‖ * ‖cexp ζ‖ ^ (-(K : ℝ)) +
          ‖B‖ * (C' * ‖rkE lam mu c ζ‖ * ‖cexp ζ‖ ^ (-(K : ℝ))) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    _ = _ := by ring

theorem IsRecessiveOn.mono' {X : ℂ → ℂ} {lam mu c : ℂ} {S T : Set ℂ}
    (h : IsRecessiveOn X lam mu c S) (hTS : T ⊆ S) : IsRecessiveOn X lam mu c T :=
  fun K => by obtain ⟨C, R₀, hC⟩ := h K; exact ⟨C, R₀, fun ζ hζ => hC ζ (hTS hζ)⟩

/-- Along a ray `t + iτ₀` in `S`, `V / (e^{λz}(cz)^μ) → A₀`. -/
theorem HasExpansionOn.tendsto_div {V : ℂ → ℂ} {lam mu c : ℂ} {A : ℕ → ℂ} {S : Set ℂ}
    (h : HasExpansionOn V lam mu c A S) {τ₀ : ℝ} (hray : ∀ᶠ t : ℝ in atTop, (t + τ₀ * I) ∈ S) :
    Tendsto (fun t : ℝ => V (t + τ₀ * I) / rkE lam mu c (t + τ₀ * I)) atTop (𝓝 (A 0)) := by
  obtain ⟨C, R₀, hC⟩ := h 1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun t : ℝ => C * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul C
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hray, eventually_ge_atTop R₀] with t ht htR
  have hb := hC _ ht (by simpa using htR)
  have hE : rkE lam mu c (t + τ₀ * I) ≠ 0 := Complex.exp_ne_zero _
  simp only [range_one, sum_singleton, pow_zero, mul_one, Nat.cast_one] at hb
  rw [norm_cexp_rpow] at hb
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, sub_zero, mul_one,
    add_zero, neg_mul, one_mul] at hb
  rw [norm_norm, div_sub' hE, norm_div]
  rw [div_le_iff₀ (norm_pos_iff.mpr hE)]
  calc ‖V (↑t + ↑τ₀ * I) - rkE lam mu c (↑t + ↑τ₀ * I) * A 0‖
      ≤ C * ‖rkE lam mu c (↑t + ↑τ₀ * I)‖ * Real.exp (-t) := hb
    _ = C * Real.exp (-t) * ‖rkE lam mu c (↑t + ↑τ₀ * I)‖ := by ring

/-- Along a ray in `S`, a recessive `X` satisfies `X / (e^{λz}(cz)^μ) → 0`. -/
theorem IsRecessiveOn.tendsto_div {X : ℂ → ℂ} {lam mu c : ℂ} {S : Set ℂ}
    (h : IsRecessiveOn X lam mu c S) {τ₀ : ℝ} (hray : ∀ᶠ t : ℝ in atTop, (t + τ₀ * I) ∈ S) :
    Tendsto (fun t : ℝ => X (t + τ₀ * I) / rkE lam mu c (t + τ₀ * I)) atTop (𝓝 0) := by
  obtain ⟨C, R₀, hC⟩ := h 1
  have hlim : Tendsto (fun t : ℝ => C * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul C
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hray, eventually_ge_atTop R₀] with t ht htR
  have hb := hC _ ht (by simpa using htR)
  have hE : rkE lam mu c (t + τ₀ * I) ≠ 0 := Complex.exp_ne_zero _
  rw [norm_cexp_rpow] at hb
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, sub_zero, mul_one,
    add_zero, Nat.cast_one, neg_mul, one_mul] at hb
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hE)]
  linarith


theorem HasExpansionOn.congr_re {V W : ℂ → ℂ} {lam mu c : ℂ} {A : ℕ → ℂ} {S : Set ℂ}
    (h : HasExpansionOn V lam mu c A S) {R : ℝ} (he : ∀ ζ ∈ S, R ≤ ζ.re → V ζ = W ζ) :
    HasExpansionOn W lam mu c A S := fun K => by
  obtain ⟨C, R₀, hC⟩ := h K
  refine ⟨C, max R₀ R, fun ζ hζ hr => ?_⟩
  rw [← he ζ hζ (le_trans (le_max_right _ _) hr)]
  exact hC ζ hζ (le_trans (le_max_left _ _) hr)

/-! ### The connection argument -/

/-- **Connection formula** (Olver 1997b, Ch. 7, proof of Theorem 2.2; DLMF 2.7.17): let `V` have
an expansion in `S₀`, `V′` (a solution, in applications `V(· ∓ 2πi)`) the same expansion with the
constant `c′` in `S₁`, and `X ≠ 0` a solution recessive in `T`, where a ray lies in `S₀ ∩ S₁ ∩ T`.
Then `V = e^{μ(c − c′)} V′ + B X`, and `V` has its expansion also in `S₁ ∩ T`. -/
theorem connection {F G : ℂ → ℂ} {H : Set ℂ} (hH : IsSCDomain H) (hF : DifferentiableOn ℂ F H)
    (hG : DifferentiableOn ℂ G H) {V V' X : ℂ → ℂ} (hV : IsODESolution H F G V)
    (hV' : IsODESolution H F G V') (hX : IsODESolution H F G X) {lam mu c c' : ℂ} {A : ℕ → ℂ}
    (hA : A 0 = 1) {S₀ S₁ T : Set ℂ} (h₀ : HasExpansionOn V lam mu c A S₀)
    (h₁ : HasExpansionOn V' lam mu c' A S₁) (hrec : IsRecessiveOn X lam mu c T) {τ₀ : ℝ}
    (hray : ∀ᶠ t : ℝ in atTop, (t + τ₀ * I) ∈ S₀ ∩ S₁ ∩ T) {R : ℝ}
    (hHR : ∀ ζ : ℂ, R ≤ ζ.re → ζ ∈ H) (hX0 : ∃ ζ ∈ H, X ζ ≠ 0) :
    ∃ B : ℂ, (∀ ζ ∈ H, V ζ = cexp (mu * (c - c')) * V' ζ + B * X ζ) ∧
      HasExpansionOn V lam mu c A (S₁ ∩ T) := by
  set E := rkE lam mu c
  have hE' : ∀ ζ, rkE lam mu c' ζ = cexp (mu * (c' - c)) * E ζ := fun ζ => by
    rw [rkE_shift_const]; congr 1; ring
  -- limits along the ray
  have l0 : Tendsto (fun t : ℝ => V (t + τ₀ * I) / E (t + τ₀ * I)) atTop (𝓝 1) := by
    rw [← hA]; exact h₀.tendsto_div (hray.mono fun t ht => ht.1.1)
  have l1 : Tendsto (fun t : ℝ => V' (t + τ₀ * I) / E (t + τ₀ * I)) atTop
      (𝓝 (cexp (mu * (c' - c)))) := by
    have := (h₁.tendsto_div (hray.mono fun t ht => ht.1.2)).const_mul (cexp (mu * (c' - c)))
    rw [hA, mul_one] at this
    refine this.congr fun t => ?_
    rw [hE']
    have : E (t + τ₀ * I) ≠ 0 := Complex.exp_ne_zero _
    field_simp
  have lX : Tendsto (fun t : ℝ => X (t + τ₀ * I) / E (t + τ₀ * I)) atTop (𝓝 0) :=
    hrec.tendsto_div (hray.mono fun t ht => ht.2)
  have hrayH : ∀ᶠ t : ℝ in atTop, (t + τ₀ * I) ∈ H := by
    filter_upwards [eventually_ge_atTop R] with t ht using hHR _ (by simpa using ht)
  have hexp0 : cexp (mu * (c' - c)) ≠ 0 := Complex.exp_ne_zero _
  -- independence of `V′` and `X`
  have hindep : ∀ α β : ℂ, (∀ ζ ∈ H, α * V' ζ + β * X ζ = 0) → α = 0 ∧ β = 0 := by
    intro α β hαβ
    have hlim := (l1.const_mul α).add (lX.const_mul β)
    rw [mul_zero, add_zero] at hlim
    have h0 : Tendsto (fun t : ℝ => α * (V' (t + τ₀ * I) / E (t + τ₀ * I)) +
        β * (X (t + τ₀ * I) / E (t + τ₀ * I))) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hrayH] with t ht
      rw [mul_div_assoc', mul_div_assoc', ← add_div, hαβ _ ht, zero_div]
    have hα : α * cexp (mu * (c' - c)) = 0 := tendsto_nhds_unique hlim h0
    have hα0 : α = 0 := (mul_eq_zero.mp hα).resolve_right hexp0
    refine ⟨hα0, ?_⟩
    obtain ⟨ζ₁, hζ₁, hX1⟩ := hX0
    have := hαβ ζ₁ hζ₁
    rw [hα0, zero_mul, zero_add] at this
    exact (mul_eq_zero.mp this).resolve_right hX1
  have hfund : IsFundamentalPair H F G V' X :=
    ((dlmf_1_13_6 hH hF hG hV' hX).out 1 3).mpr hindep
  obtain ⟨A', B, hAB⟩ := dlmf_1_13_2 hfund hV
  -- `A′ = e^{μ(c − c′)}`
  have hA' : A' = cexp (mu * (c - c')) := by
    have hlim := (l1.const_mul A').add (lX.const_mul B)
    rw [mul_zero, add_zero] at hlim
    have h1 : Tendsto (fun t : ℝ => A' * (V' (t + τ₀ * I) / E (t + τ₀ * I)) +
        B * (X (t + τ₀ * I) / E (t + τ₀ * I))) atTop (𝓝 1) := by
      refine l0.congr' ?_
      filter_upwards [hrayH] with t ht
      rw [hAB _ ht, mul_div_assoc', mul_div_assoc', ← add_div]
    have := tendsto_nhds_unique hlim h1
    have he : cexp (mu * (c - c')) * cexp (mu * (c' - c)) = 1 := by
      rw [← Complex.exp_add]; ring_nf; simp
    calc A' = A' * cexp (mu * (c' - c)) * cexp (mu * (c - c')) := by
          rw [mul_assoc, mul_comm (cexp _) (cexp _), he, mul_one]
      _ = cexp (mu * (c - c')) := by rw [this, one_mul]
  refine ⟨B, fun ζ hζ => by rw [hAB ζ hζ, hA'], ?_⟩
  have hc : c' + (c - c') = c := by ring
  have h1' := (h₁.mono (inter_subset_left (t := T))).const_mul (c - c')
  rw [hc] at h1'
  have hexp := h1'.add_recessive (hrec.mono' inter_subset_right) B
  exact hexp.congr_re (R := R) fun ζ _ hr => by rw [hAB ζ (hHR ζ hr), hA']


/-! ### Exponential smallness and recessive solutions -/

theorem norm_rkE (lam mu c ζ : ℂ) :
    ‖rkE lam mu c ζ‖ = Real.exp ((lam * cexp ζ).re + (mu * (c + ζ)).re) := by
  rw [rkE, Complex.norm_exp, add_re]

/-- Where `cos(ph((λ′ − λ)z)) ≤ −s < 0`, `e^{λ′z}(c′z)^{μ′} = O(e^{λz}(cz)^μ z^{−K})` for every `K`. -/
theorem norm_rkE_le_of_cos {lam lam' mu mu' c c' : ℂ} {r ω : ℝ} (hr : 0 < r)
    (hω : cexp (ω * I) * r = lam' - lam) {s M : ℝ} (hs : 0 < s) (K : ℕ) :
    ∃ C : ℝ, ∀ ζ : ℂ, 0 ≤ ζ.re → |ζ.im| ≤ M → Real.cos (ζ.im + ω) ≤ -s →
      ‖rkE lam' mu' c' ζ‖ ≤ C * ‖rkE lam mu c ζ‖ * ‖cexp ζ‖ ^ (-(K : ℝ)) := by
  set b := ‖mu'‖ + ‖mu‖ + K with hb
  set Q₀ := ‖mu'‖ * (‖c'‖ + M) + ‖mu‖ * (‖c‖ + M) with hQ₀
  refine ⟨Real.exp (Q₀ + b ^ 2 / (2 * (r * s))), fun ζ hx hy hcos => ?_⟩
  set x := ζ.re
  have hζn : ‖ζ‖ ≤ x + M := by
    have := Complex.norm_le_abs_re_add_abs_im ζ
    rw [abs_of_nonneg hx] at this; linarith
  have hre : ((lam' - lam) * cexp ζ).re = r * Real.exp x * Real.cos (ζ.im + ω) := by
    have e : cexp (ω * I) * r * cexp ζ = r * cexp (ζ + ω * I) := by
      rw [Complex.exp_add]; ring
    rw [← hω, e, re_ofReal_mul, Complex.exp_re]
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    simp only [x]
    ring_nf
  have hmu : ∀ (m d : ℂ), |(m * (d + ζ)).re| ≤ ‖m‖ * (‖d‖ + x + M) := fun m d => by
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _)
  have hq := Real.quadratic_le_exp_of_nonneg hx
  have hexp : (lam' * cexp ζ).re + (mu' * (c' + ζ)).re ≤
      (lam * cexp ζ).re + (mu * (c + ζ)).re + (Q₀ + b ^ 2 / (2 * (r * s))) - K * x := by
    have e1 : (lam' * cexp ζ).re = (lam * cexp ζ).re + ((lam' - lam) * cexp ζ).re := by
      rw [sub_mul, sub_re]; ring
    rw [e1, hre]
    have h1 := hmu mu' c'
    have h2 := hmu mu c
    have hrs : 0 < r * s := mul_pos hr hs
    have hcosb : r * Real.exp x * Real.cos (ζ.im + ω) ≤ -(r * s) * Real.exp x := by
      have := mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ r * Real.exp x)
      linarith
    have hquad : -(r * s) * Real.exp x + b * x ≤ b ^ 2 / (2 * (r * s)) := by
      have : -(r * s) * Real.exp x ≤ -(r * s) * (x ^ 2 / 2) := by nlinarith
      have h3 : -(r * s) * (x ^ 2 / 2) + b * x ≤ b ^ 2 / (2 * (r * s)) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (r * s * x - b)]
      linarith
    have hb' : b * x = ‖mu'‖ * x + ‖mu‖ * x + K * x := by rw [hb]; ring
    nlinarith [abs_le.mp h1, abs_le.mp h2]
  rw [norm_rkE, norm_rkE, norm_cexp_rpow, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  linarith

/-- `cos φ ≤ −sin δ` for `φ ∈ [π/2 + δ, 3π/2 − δ]`. -/
theorem cos_le_neg_sin {δ φ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (h1 : π / 2 + δ ≤ φ)
    (h2 : φ ≤ 3 * π / 2 - δ) : Real.cos φ ≤ -Real.sin δ := by
  have e : Real.cos φ = -Real.sin (φ - π / 2) := by rw [Real.sin_sub_pi_div_two]; ring
  rw [e, neg_le_neg_iff]
  by_cases h : φ - π / 2 ≤ π / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h (by linarith)
  · rw [← Real.sin_pi_sub (φ - π / 2)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- A solution bounded by its own exponential factor in a sector where that factor is
exponentially small relative to `e^{λz}(cz)^μ` is recessive there. -/
theorem IsRecessiveOn.of_bound {X : ℂ → ℂ} {lam lam' mu mu' c c' : ℂ} {T : Set ℂ} {C₀ R₁ : ℝ}
    (hX : ∀ ζ ∈ T, R₁ ≤ ζ.re → ‖X ζ‖ ≤ C₀ * ‖rkE lam' mu' c' ζ‖) {r ω : ℝ} (hr : 0 < r)
    (hω : cexp (ω * I) * r = lam' - lam) {s M : ℝ} (hs : 0 < s)
    (hT : ∀ ζ ∈ T, |ζ.im| ≤ M ∧ Real.cos (ζ.im + ω) ≤ -s) : IsRecessiveOn X lam mu c T :=
  fun K => by
    obtain ⟨C, hC⟩ := norm_rkE_le_of_cos (mu := mu) (mu' := mu') (c := c) (c' := c') hr hω hs K
      (M := M)
    refine ⟨max C₀ 0 * C, max R₁ 0, fun ζ hζ hr' => ?_⟩
    have hx : 0 ≤ ζ.re := le_trans (le_max_right _ _) hr'
    refine (hX ζ hζ (le_trans (le_max_left _ _) hr')).trans ?_
    calc C₀ * ‖rkE lam' mu' c' ζ‖ ≤ max C₀ 0 * ‖rkE lam' mu' c' ζ‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ max C₀ 0 * (C * ‖rkE lam mu c ζ‖ * ‖cexp ζ‖ ^ (-(K : ℝ))) :=
          mul_le_mul_of_nonneg_left (hC ζ hx (hT ζ hζ).1 (hT ζ hζ).2) (le_max_right _ _)
      _ = _ := by ring

/-- The `K = 0` case of an expansion: `|V| ≤ C |e^{λz}(cz)^μ|`. -/
theorem HasExpansionOn.bound {V : ℂ → ℂ} {lam mu c : ℂ} {A : ℕ → ℂ} {S : Set ℂ}
    (h : HasExpansionOn V lam mu c A S) :
    ∃ C R₀ : ℝ, ∀ ζ ∈ S, R₀ ≤ ζ.re → ‖V ζ‖ ≤ C * ‖rkE lam mu c ζ‖ := by
  obtain ⟨C, R₀, hC⟩ := h 0
  exact ⟨C, R₀, fun ζ hζ hr => by simpa using hC ζ hζ hr⟩

/-- A solution with an expansion (`A₀ = 1`) does not vanish far out along a ray in its sector. -/
theorem HasExpansionOn.exists_ne_zero {V : ℂ → ℂ} {lam mu c : ℂ} {A : ℕ → ℂ} {S : Set ℂ}
    (h : HasExpansionOn V lam mu c A S) (hA : A 0 = 1) {τ₀ : ℝ}
    (hray : ∀ᶠ t : ℝ in atTop, (t + τ₀ * I) ∈ S) :
    ∀ᶠ t : ℝ in atTop, V (t + τ₀ * I) ≠ 0 := by
  have := (h.tendsto_div hray).eventually_ne (by rw [hA]; exact one_ne_zero)
  filter_upwards [this] with t ht h0
  rw [h0, zero_div] at ht; exact ht rfl

/-- **Uniqueness** (DLMF 2.7.14: "unique"): if `Y` and `V` have the same expansion and are
recessive relative to a solution `Z` along a ray where `Z / (e^{λ′z}(c′z)^{μ′}) → 1`, then
`V = Y`. -/
theorem eqOn_of_expansion {F G : ℂ → ℂ} {H : Set ℂ} (hH : IsSCDomain H)
    (hF : DifferentiableOn ℂ F H) (hG : DifferentiableOn ℂ G H) {V Y Z : ℂ → ℂ}
    (hV : IsODESolution H F G V) (hY : IsODESolution H F G Y) (hZ : IsODESolution H F G Z)
    {lam mu c lam' mu' c' : ℂ} {A A' : ℕ → ℂ} (hA : A 0 = 1) (hA' : A' 0 = 1)
    {SV SY SZ T : Set ℂ} (hVe : HasExpansionOn V lam mu c A SV)
    (hYe : HasExpansionOn Y lam mu c A SY) (hZe : HasExpansionOn Z lam' mu' c' A' SZ)
    (hVr : IsRecessiveOn V lam' mu' c' T) (hYr : IsRecessiveOn Y lam' mu' c' T) {τ₀ : ℝ}
    (hray : ∀ᶠ t : ℝ in atTop, (t + τ₀ * I) ∈ SV ∩ SY ∩ SZ ∩ T) {R : ℝ}
    (hHR : ∀ ζ : ℂ, R ≤ ζ.re → ζ ∈ H) : ∀ ζ ∈ H, V ζ = Y ζ := by
  have hrayH : ∀ᶠ t : ℝ in atTop, (t + τ₀ * I) ∈ H := by
    filter_upwards [eventually_ge_atTop R] with t ht using hHR _ (by simpa using ht)
  have lZ := hZe.tendsto_div (hray.mono fun t ht => ht.1.2)
  rw [hA'] at lZ
  have lYZ := hYr.tendsto_div (hray.mono fun t ht => ht.2)
  have lVZ := hVr.tendsto_div (hray.mono fun t ht => ht.2)
  have lY := hYe.tendsto_div (hray.mono fun t ht => ht.1.1.2)
  have lV := hVe.tendsto_div (hray.mono fun t ht => ht.1.1.1)
  rw [hA] at lY lV
  -- `Y`, `Z` are independent
  have hindep : ∀ α β : ℂ, (∀ ζ ∈ H, α * Y ζ + β * Z ζ = 0) → α = 0 ∧ β = 0 := by
    intro α β hαβ
    have hβ : β = 0 := by
      have hlim := (lYZ.const_mul α).add (lZ.const_mul β)
      rw [mul_zero, zero_add, mul_one] at hlim
      refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
      filter_upwards [hrayH] with t ht
      rw [mul_div_assoc', mul_div_assoc', ← add_div, hαβ _ ht, zero_div]
    refine ⟨?_, hβ⟩
    have hlim := lY.const_mul α
    rw [mul_one] at hlim
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [hrayH] with t ht
    have := hαβ _ ht
    rw [hβ, zero_mul, add_zero] at this
    rw [mul_div_assoc', this, zero_div]
  have hfund : IsFundamentalPair H F G Y Z := ((dlmf_1_13_6 hH hF hG hY hZ).out 1 3).mpr hindep
  obtain ⟨α, β, hαβ⟩ := dlmf_1_13_2 hfund hV
  have hβ : β = 0 := by
    have hlim := (lYZ.const_mul α).add (lZ.const_mul β)
    rw [mul_zero, zero_add, mul_one] at hlim
    refine tendsto_nhds_unique hlim (lVZ.congr' ?_)
    filter_upwards [hrayH] with t ht
    rw [hαβ _ ht, mul_div_assoc', mul_div_assoc', ← add_div]
  have hα : α = 1 := by
    have hlim := lY.const_mul α
    rw [mul_one] at hlim
    refine tendsto_nhds_unique hlim (lV.congr' ?_)
    filter_upwards [hrayH] with t ht
    rw [hαβ _ ht, hβ, zero_mul, add_zero, mul_div_assoc']
  intro ζ hζ
  rw [hαβ ζ hζ, hα, hβ]; ring


/-! ### The pair of solutions -/

theorem ray_mem_phSector {ω lo hi φ₀ : ℝ} (h1 : lo ≤ φ₀) (h2 : φ₀ ≤ hi) (t : ℝ) :
    ((t : ℂ) + ((φ₀ - ω : ℝ) : ℂ) * I) ∈ phSector ω lo hi := by
  simp only [phSector, mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one,
    I_re, mul_zero, add_zero, zero_add, sub_add_cancel]
  exact ⟨h1, h2⟩

theorem mem_logHalf_of_re {a : ℝ} {ζ : ℂ} (h : Real.log a + 1 ≤ ζ.re) : ζ ∈ logHalf a := by
  show Real.log a < ζ.re; linarith

theorem IsODESolution.const_mul' {D : Set ℂ} {F G w : ℂ → ℂ} (hDo : IsOpen D)
    (hw : IsODESolution D F G w) (k : ℂ) : IsODESolution D F G (fun z => k * w z) := by
  have := hw.linearCombo hDo hw k 0
  simpa using this

/-- Solutions of the logarithmic equation can be shifted by periods `τ` (`e^τ = 1`, `ℜτ = 0`):
`W(ζ + τ)` is the solution `w(ze^{τ})` on another sheet. -/
theorem IsODESolution.shift_log {a : ℝ} {f g W : ℂ → ℂ}
    (hW : IsODESolution (logHalf a) (logF f) (logG g) W) {τ : ℂ} (hτ : cexp τ = 1)
    (hτr : τ.re = 0) : IsODESolution (logHalf a) (logF f) (logG g) (fun ζ => W (ζ + τ)) := by
  have hmem : ∀ ζ ∈ logHalf a, ζ + τ ∈ logHalf a := fun ζ hζ => by
    show Real.log a < (ζ + τ).re; rw [add_re, hτr, add_zero]; exact hζ
  have hper : ∀ ζ, cexp (ζ + τ) = cexp ζ := fun ζ => by rw [Complex.exp_add, hτ, mul_one]
  refine isODESolution_of_hasDerivAt (isOpen_logHalf a) (w' := fun ζ => deriv W (ζ + τ))
    fun ζ hζ => ?_
  obtain ⟨h1, h2⟩ := hW.hasDerivAt (isOpen_logHalf a) (hmem ζ hζ)
  refine ⟨h1.comp_add_const ζ τ, (h2.comp_add_const ζ τ).congr_deriv ?_⟩
  simp only [logF, logG, hper]

theorem cos_le_neg_sin_neg {δ φ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (h1 : -(3 * π / 2) + δ ≤ φ)
    (h2 : φ ≤ -(π / 2) - δ) : Real.cos φ ≤ -Real.sin δ := by
  rw [← Real.cos_add_two_pi]
  exact cos_le_neg_sin hδ hδ' (by linarith) (by linarith)

/-- Independence along a ray: `Y` recessive relative to `Z`, both with leading term `1`. -/
theorem isFundamentalPair_of_ray {F G : ℂ → ℂ} {H : Set ℂ} (hH : IsSCDomain H)
    (hF : DifferentiableOn ℂ F H) (hG : DifferentiableOn ℂ G H) {Y Z : ℂ → ℂ}
    (hY : IsODESolution H F G Y) (hZ : IsODESolution H F G Z) {lam mu c lam' mu' c' : ℂ}
    {A A' : ℕ → ℂ} (hA : A 0 = 1) (hA' : A' 0 = 1) {SY SZ T : Set ℂ}
    (hYe : HasExpansionOn Y lam mu c A SY) (hZe : HasExpansionOn Z lam' mu' c' A' SZ)
    (hYr : IsRecessiveOn Y lam' mu' c' T) {τ₀ : ℝ}
    (hray : ∀ᶠ t : ℝ in atTop, (t + τ₀ * I) ∈ SY ∩ SZ ∩ T) {R : ℝ}
    (hHR : ∀ ζ : ℂ, R ≤ ζ.re → ζ ∈ H) : IsFundamentalPair H F G Y Z := by
  have hrayH : ∀ᶠ t : ℝ in atTop, (t + τ₀ * I) ∈ H := by
    filter_upwards [eventually_ge_atTop R] with t ht using hHR _ (by simpa using ht)
  have lZ := hZe.tendsto_div (hray.mono fun t ht => ht.1.2)
  rw [hA'] at lZ
  have lYZ := hYr.tendsto_div (hray.mono fun t ht => ht.2)
  have lY := hYe.tendsto_div (hray.mono fun t ht => ht.1.1)
  rw [hA] at lY
  refine ((dlmf_1_13_6 hH hF hG hY hZ).out 1 3).mpr fun α β hαβ => ?_
  have hβ : β = 0 := by
    have hlim := (lYZ.const_mul α).add (lZ.const_mul β)
    rw [mul_zero, zero_add, mul_one] at hlim
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [hrayH] with t ht
    rw [mul_div_assoc', mul_div_assoc', ← add_div, hαβ _ ht, zero_div]
  refine ⟨?_, hβ⟩
  have hlim := lY.const_mul α
  rw [mul_one] at hlim
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [hrayH] with t ht
  have := hαβ _ ht
  rw [hβ, zero_mul, add_zero] at this
  rw [mul_div_assoc', this, zero_div]

theorem phSector_mono {ω lo hi lo' hi' : ℝ} (h1 : lo' ≤ lo) (h2 : hi ≤ hi') :
    phSector ω lo hi ⊆ phSector ω lo' hi' := fun _ hζ => ⟨le_trans h1 hζ.1, le_trans hζ.2 h2⟩

theorem phSector_subset_union {ω lo m₁ m₂ hi : ℝ} :
    phSector ω lo hi ⊆ phSector ω lo m₁ ∪ phSector ω m₁ m₂ ∪ phSector ω m₂ hi := by
  intro ζ hζ
  by_cases h1 : ζ.im + ω ≤ m₁
  · exact Or.inl (Or.inl ⟨hζ.1, h1⟩)
  · by_cases h2 : ζ.im + ω ≤ m₂
    · exact Or.inl (Or.inr ⟨le_of_lt (not_le.mp h1), h2⟩)
    · exact Or.inr ⟨le_of_lt (not_le.mp h2), hζ.2⟩

theorem phSector_shift {ω lo hi : ℝ} {τ : ℝ} :
    {ζ : ℂ | ζ + τ * I ∈ phSector ω lo hi} = phSector ω (lo - τ) (hi - τ) := by
  ext ζ
  have e : (τ * I : ℂ).im = τ := by simp
  simp only [phSector, mem_ofPred_eq, add_im, e]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem abs_im_le_of_mem_phSector {ω lo hi : ℝ} {ζ : ℂ} (h : ζ ∈ phSector ω lo hi) :
    |ζ.im| ≤ |ω| + |lo| + |hi| := by
  obtain ⟨h1, h2⟩ := h
  rw [abs_le]
  constructor <;> linarith [neg_abs_le ω, le_abs_self ω, neg_abs_le lo, le_abs_self lo,
    neg_abs_le hi, le_abs_self hi]

/-- **Back to 2.7.1**: a solution `W` of the logarithmic form gives, on any open `D` of the cut
annulus `|z| > a`, `z ∉ (−∞, 0]`, the solution `w(z) = W(ln z)` of `w″ + f w′ + g w = 0`. -/
theorem IsODESolution.comp_log {a : ℝ} {f g W : ℂ → ℂ}
    (hW : IsODESolution (logHalf a) (logF f) (logG g) W) {D : Set ℂ} (hDo : IsOpen D)
    (hD : ∀ z ∈ D, z ∈ slitPlane ∧ a < ‖z‖) (ha : 0 < a) :
    IsODESolution D f g (fun z => W (Complex.log z)) := by
  have hmem : ∀ z ∈ D, Complex.log z ∈ logHalf a := fun z hz => by
    show Real.log a < (Complex.log z).re
    rw [Complex.log_re]; exact Real.log_lt_log ha (hD z hz).2
  refine isODESolution_of_hasDerivAt hDo (w' := fun z => deriv W (Complex.log z) / z)
    fun z hz => ?_
  have hz0 : z ≠ 0 := slitPlane_ne_zero (hD z hz).1
  have hl : HasDerivAt Complex.log z⁻¹ z := Complex.hasDerivAt_log (hD z hz).1
  obtain ⟨h1, h2⟩ := hW.hasDerivAt (isOpen_logHalf a) (hmem z hz)
  have he : cexp (Complex.log z) = z := Complex.exp_log hz0
  refine ⟨(h1.comp z hl).congr_deriv (by field_simp), ?_⟩
  have := ((h2.comp z hl).div (hasDerivAt_id z) hz0)
  refine this.congr_deriv ?_
  simp only [logF, logG, he, id, Function.comp_apply]
  field_simp
  ring

section DLMF

variable {f g : ℂ → ℂ} {a : ℝ} {fc gc : ℕ → ℂ} (D : RankOneData f g a fc gc) {l₁ l₂ : ℂ}
  (hroots : ∀ x, rankOneChar fc gc x = (x - l₁) * (x - l₂)) (hne : l₁ ≠ l₂)
include D hroots hne

/-- The solutions of Theorem 2.1 of Olver (1997b, Ch. 7) for both characteristic values, with the
normalization `((λ₂ − λ₁)z)^{μⱼ}` of DLMF 2.7.14: `w₁` has its expansion for
`|ph((λ₂ − λ₁)z)| ≤ π`, `w₂` for `0 ≤ ph((λ₂ − λ₁)z) ≤ 2π`. -/
theorem RankOneData.exists_base_pair :
    ∃ w₁ w₂ : ℂ → ℂ, IsODESolution (logHalf a) (logF f) (logG g) w₁ ∧
      IsODESolution (logHalf a) (logF f) (logG g) w₂ ∧
      HasExpansionOn w₁ l₁ (rankOneMu fc gc l₁) (Real.log ‖l₂ - l₁‖ + (l₂ - l₁).arg * I)
        (rankOneCoeff fc gc l₁ (rankOneMu fc gc l₁)) (phSector (l₂ - l₁).arg (-π) π) ∧
      HasExpansionOn w₂ l₂ (rankOneMu fc gc l₂) (Real.log ‖l₂ - l₁‖ + (l₂ - l₁).arg * I)
        (rankOneCoeff fc gc l₂ (rankOneMu fc gc l₂)) (phSector (l₂ - l₁).arg 0 (2 * π)) := by
  set ω := (l₂ - l₁).arg with hωdef
  have hω : cexp (ω * I) * ‖l₂ - l₁‖ = l₂ - l₁ := by
    rw [mul_comm]; exact norm_mul_exp_arg_mul_I _
  obtain ⟨e1, e2⟩ := fc0_add_two_mul_eq hroots
  have hchar₁ : rankOneChar fc gc l₁ = 0 := by rw [hroots]; ring
  have hchar₂ : rankOneChar fc gc l₂ = 0 := by rw [hroots]; ring
  have hne₁ : fc 0 + 2 * l₁ ≠ 0 := by rw [e1]; exact sub_ne_zero.mpr hne
  have hne₂ : fc 0 + 2 * l₂ ≠ 0 := by rw [e2]; exact sub_ne_zero.mpr hne.symm
  have hn₁ : ‖fc 0 + 2 * l₁‖ = ‖l₂ - l₁‖ := by rw [e1, norm_sub_rev]
  have hn₂ : ‖fc 0 + 2 * l₂‖ = ‖l₂ - l₁‖ := by rw [e2]
  have hθ₁ : cexp (ω * I) * ‖fc 0 + 2 * l₁‖ = -(fc 0 + 2 * l₁) := by
    rw [hn₁, hω, e1]; ring
  have hθ₂ : cexp (((ω - π : ℝ) : ℂ) * I) * ‖fc 0 + 2 * l₂‖ = -(fc 0 + 2 * l₂) := by
    rw [hn₂, e2]
    have : cexp (((ω - π : ℝ) : ℂ) * I) = -cexp (ω * I) := by
      push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
    rw [this, neg_mul, hω]
  obtain ⟨W₁, hW₁, hb₁⟩ := D.exists_log_solution l₁ hchar₁ hne₁ hθ₁
  obtain ⟨W₂, hW₂, hb₂⟩ := D.exists_log_solution l₂ hchar₂ hne₂ hθ₂
  refine ⟨W₁, fun ζ => cexp (rankOneMu fc gc l₂ * (π * I)) * W₂ ζ, hW₁,
    hW₂.const_mul' (isOpen_logHalf a) _, ?_, ?_⟩
  · intro K
    obtain ⟨C, R₀, h⟩ := hb₁ K
    refine ⟨C, R₀, fun ζ hζ hr => ?_⟩
    have := (h ζ (abs_le.mpr hζ) hr).1
    rwa [hn₁] at this
  · have hW₂e : HasExpansionOn W₂ l₂ (rankOneMu fc gc l₂)
        (Real.log ‖l₂ - l₁‖ + ((ω - π : ℝ) : ℂ) * I)
        (rankOneCoeff fc gc l₂ (rankOneMu fc gc l₂)) (phSector (ω - π) (-π) π) := by
      intro K
      obtain ⟨C, R₀, h⟩ := hb₂ K
      refine ⟨C, R₀, fun ζ hζ hr => ?_⟩
      have := (h ζ (abs_le.mpr hζ) hr).1
      rwa [hn₂] at this
    have h2 := hW₂e.const_mul (π * I)
    have hc : (Real.log ‖l₂ - l₁‖ : ℂ) + ((ω - π : ℝ) : ℂ) * I + π * I =
        Real.log ‖l₂ - l₁‖ + ω * I := by push_cast; ring
    rw [hc] at h2
    refine h2.mono fun ζ hζ => ?_
    simp only [phSector, mem_ofPred_eq] at hζ ⊢
    constructor <;> linarith [hζ.1, hζ.2]


omit D hroots hne in
theorem cexp_two_pi_int_mul_I (n : ℤ) : cexp (((2 * π * n : ℝ) : ℂ) * I) = 1 := by
  rw [Complex.exp_eq_one_iff]; exact ⟨n, by push_cast; ring⟩

/-- **DLMF 2.7.14–2.7.17** (Olver 1997b, Ch. 7, Theorems 2.1–2.2), in the logarithmic variable
`z = e^ζ` (`ℜζ > ln a`), with `ph((λ₂ − λ₁)z) = ℑζ + ω`, `ω = ph(λ₂ − λ₁)`,
`((λ₂ − λ₁)z)^{μⱼ} = e^{μⱼ(c + ζ)}`, `c = ln|λ₂ − λ₁| + iω`:
* (2.7.14–2.7.16) there are solutions `w₁`, `w₂` with
  `wⱼ ∼ e^{λⱼz}((λ₂ − λ₁)z)^{μⱼ} ∑ a_{s,j} z^{−s}` in `|ph((λ₂ − λ₁)z)| ≤ 3π/2 − δ`, resp.
  `−π/2 + δ ≤ ph((λ₂ − λ₁)z) ≤ 5π/2 − δ`, for every `δ > 0`;
* they are unique (any solution with the same expansion for every `δ` coincides with `wⱼ`),
* linearly independent (a fundamental pair), and
* (2.7.17) `w₁(z) = e^{2πiμ₁} w₁(ze^{−2πi}) + C₁ w₂(z)`,
  `w₂(z) = e^{−2πiμ₂} w₂(ze^{2πi}) + C₂ w₁(z)`. -/
theorem RankOneData.dlmf_2_7_14_17 :
    ∃ w₁ w₂ : ℂ → ℂ, IsODESolution (logHalf a) (logF f) (logG g) w₁ ∧
      IsODESolution (logHalf a) (logF f) (logG g) w₂ ∧
      (∀ δ : ℝ, 0 < δ → HasExpansionOn w₁ l₁ (rankOneMu fc gc l₁)
        (Real.log ‖l₂ - l₁‖ + (l₂ - l₁).arg * I) (rankOneCoeff fc gc l₁ (rankOneMu fc gc l₁))
        (phSector (l₂ - l₁).arg (-(3 * π / 2) + δ) (3 * π / 2 - δ))) ∧
      (∀ δ : ℝ, 0 < δ → HasExpansionOn w₂ l₂ (rankOneMu fc gc l₂)
        (Real.log ‖l₂ - l₁‖ + (l₂ - l₁).arg * I) (rankOneCoeff fc gc l₂ (rankOneMu fc gc l₂))
        (phSector (l₂ - l₁).arg (-(π / 2) + δ) (5 * π / 2 - δ))) ∧
      (∀ V : ℂ → ℂ, IsODESolution (logHalf a) (logF f) (logG g) V →
        (∀ δ : ℝ, 0 < δ → HasExpansionOn V l₁ (rankOneMu fc gc l₁)
          (Real.log ‖l₂ - l₁‖ + (l₂ - l₁).arg * I) (rankOneCoeff fc gc l₁ (rankOneMu fc gc l₁))
          (phSector (l₂ - l₁).arg (-(3 * π / 2) + δ) (3 * π / 2 - δ))) →
        ∀ ζ ∈ logHalf a, V ζ = w₁ ζ) ∧
      (∀ V : ℂ → ℂ, IsODESolution (logHalf a) (logF f) (logG g) V →
        (∀ δ : ℝ, 0 < δ → HasExpansionOn V l₂ (rankOneMu fc gc l₂)
          (Real.log ‖l₂ - l₁‖ + (l₂ - l₁).arg * I) (rankOneCoeff fc gc l₂ (rankOneMu fc gc l₂))
          (phSector (l₂ - l₁).arg (-(π / 2) + δ) (5 * π / 2 - δ))) →
        ∀ ζ ∈ logHalf a, V ζ = w₂ ζ) ∧
      IsFundamentalPair (logHalf a) (logF f) (logG g) w₁ w₂ ∧
      ∃ C₁ C₂ : ℂ, ∀ ζ ∈ logHalf a,
        w₁ ζ = cexp (2 * π * I * rankOneMu fc gc l₁) * w₁ (ζ - 2 * π * I) + C₁ * w₂ ζ ∧
        w₂ ζ = cexp (-2 * π * I * rankOneMu fc gc l₂) * w₂ (ζ + 2 * π * I) + C₂ * w₁ ζ := by
  obtain ⟨w₁, w₂, hw₁, hw₂, he₁, he₂⟩ := D.exists_base_pair hroots hne
  set ω := (l₂ - l₁).arg with hωdef
  set c : ℂ := Real.log ‖l₂ - l₁‖ + ω * I with hc
  set μ₁ := rankOneMu fc gc l₁
  set μ₂ := rankOneMu fc gc l₂
  set A₁ := rankOneCoeff fc gc l₁ μ₁
  set A₂ := rankOneCoeff fc gc l₂ μ₂
  have hA₁ : A₁ 0 = 1 := rankOneCoeff_zero _ _ _ _
  have hA₂ : A₂ 0 = 1 := rankOneCoeff_zero _ _ _ _
  set rr := ‖l₂ - l₁‖ with hrr
  have hrr0 : 0 < rr := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hω₁ : cexp (ω * I) * rr = l₂ - l₁ := by rw [mul_comm]; exact norm_mul_exp_arg_mul_I _
  have hω₂ : cexp (((ω - π : ℝ) : ℂ) * I) * rr = l₁ - l₂ := by
    have : cexp (((ω - π : ℝ) : ℂ) * I) = -cexp (ω * I) := by
      push_cast; rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
    rw [this, neg_mul, hω₁]; ring
  set H := logHalf a
  have hH := isSCDomain_logHalf a
  have hF := D.differentiableOn_logF
  have hG := D.differentiableOn_logG
  have hHR : ∀ ζ : ℂ, Real.log a + 1 ≤ ζ.re → ζ ∈ H := fun ζ h => mem_logHalf_of_re h
  -- shifts by `∓2πi`
  set τm : ℂ := ((2 * π * (-1 : ℤ) : ℝ) : ℂ) * I with hτm
  set τp : ℂ := ((2 * π * (1 : ℤ) : ℝ) : ℂ) * I with hτp
  have hτm1 : cexp τm = 1 := cexp_two_pi_int_mul_I (-1)
  have hτp1 : cexp τp = 1 := cexp_two_pi_int_mul_I 1
  have hτmr : τm.re = 0 := by simp [hτm]
  have hτpr : τp.re = 0 := by simp [hτp]
  have hτm' : τm = -(2 * π * I) := by simp [hτm]
  have hτp' : τp = 2 * π * I := by simp [hτp]
  -- shifted expansions
  have he₁m : HasExpansionOn (fun ζ => w₁ (ζ + τm)) l₁ μ₁ (c + τm) A₁ (phSector ω π (3 * π)) := by
    have := he₁.shift hτm1 hτmr
    rw [hτm, phSector_shift] at this
    rw [hτm]
    refine this.mono (phSector_mono (by push_cast; linarith) (by push_cast; linarith))
  have he₁p : HasExpansionOn (fun ζ => w₁ (ζ + τp)) l₁ μ₁ (c + τp) A₁
      (phSector ω (-(3 * π)) (-π)) := by
    have := he₁.shift hτp1 hτpr
    rw [hτp, phSector_shift] at this
    rw [hτp]
    refine this.mono (phSector_mono (by push_cast; linarith) (by push_cast; linarith))
  have he₂m : HasExpansionOn (fun ζ => w₂ (ζ + τm)) l₂ μ₂ (c + τm) A₂
      (phSector ω (2 * π) (4 * π)) := by
    have := he₂.shift hτm1 hτmr
    rw [hτm, phSector_shift] at this
    rw [hτm]
    refine this.mono (phSector_mono (by push_cast; linarith) (by push_cast; linarith))
  have he₂p : HasExpansionOn (fun ζ => w₂ (ζ + τp)) l₂ μ₂ (c + τp) A₂
      (phSector ω (-(2 * π)) 0) := by
    have := he₂.shift hτp1 hτpr
    rw [hτp, phSector_shift] at this
    rw [hτp]
    refine this.mono (phSector_mono (by push_cast; linarith) (by push_cast; linarith))
  have hw₁m := hw₁.shift_log hτm1 hτmr
  have hw₁p := hw₁.shift_log hτp1 hτpr
  have hw₂m := hw₂.shift_log hτm1 hτmr
  have hw₂p := hw₂.shift_log hτp1 hτpr
  have hpi := Real.pi_pos
  -- rays and nonvanishing
  have hray : ∀ {lo hi φ₀ : ℝ}, lo ≤ φ₀ → φ₀ ≤ hi →
      ∀ᶠ t : ℝ in atTop, ((t : ℂ) + ((φ₀ - ω : ℝ) : ℂ) * I) ∈ phSector ω lo hi :=
    fun h1 h2 => Eventually.of_forall fun t => ray_mem_phSector h1 h2 t
  have hne0 : ∀ {X : ℂ → ℂ} {lam mu c' : ℂ} {A : ℕ → ℂ} {lo hi φ₀ : ℝ},
      HasExpansionOn X lam mu c' A (phSector ω lo hi) → A 0 = 1 → lo ≤ φ₀ → φ₀ ≤ hi →
      ∃ ζ ∈ H, X ζ ≠ 0 := by
    intro X lam mu c' A lo hi φ₀ hX hA h1 h2
    obtain ⟨t, ht⟩ := ((hX.exists_ne_zero hA (hray h1 h2)).and
      (eventually_ge_atTop (Real.log a + 1))).exists
    exact ⟨_, hHR _ (by simpa using ht.2), ht.1⟩
  -- recessive solutions
  have hrec : ∀ {X : ℂ → ℂ} {lam lam' mu mu' c' : ℂ} {A : ℕ → ℂ} {lo hi lo' hi' ω' : ℝ},
      HasExpansionOn X lam' mu' c' A (phSector ω lo' hi') → lo' ≤ lo → hi ≤ hi' →
      cexp (ω' * I) * rr = lam' - lam → ∀ {s : ℝ}, 0 < s →
      (∀ φ : ℝ, lo ≤ φ → φ ≤ hi → Real.cos (φ - ω + ω') ≤ -s) →
      IsRecessiveOn X lam mu c (phSector ω lo hi) := by
    intro X lam lam' mu mu' c' A lo hi lo' hi' ω' hX h1 h2 hω' s hs hcos
    obtain ⟨C₀, R₁, hb⟩ := hX.bound
    refine IsRecessiveOn.of_bound (fun ζ hζ hr => hb ζ (phSector_mono h1 h2 hζ) hr) hrr0 hω' hs
      (M := |ω| + |lo| + |hi|) fun ζ hζ => ⟨abs_im_le_of_mem_phSector hζ, ?_⟩
    have := hcos _ hζ.1 hζ.2
    rwa [show ζ.im + ω - ω + ω' = ζ.im + ω' by ring] at this
  have hrec₁u : ∀ δ, 0 < δ → δ ≤ π / 4 →
      IsRecessiveOn w₂ l₁ μ₁ c (phSector ω (π / 2 + δ) (3 * π / 2 - δ)) := fun δ hδ hδ' =>
    hrec (ω' := ω) he₂ (by linarith) (by linarith) hω₁ (Real.sin_pos_of_pos_of_lt_pi hδ
      (by linarith)) fun φ h1 h2 => by
        rw [sub_add_cancel]; exact cos_le_neg_sin hδ (by linarith) h1 h2
  have hrec₁d : ∀ δ, 0 < δ → δ ≤ π / 4 → IsRecessiveOn (fun ζ => w₂ (ζ + τp)) l₁ μ₁ c
      (phSector ω (-(3 * π / 2) + δ) (-(π / 2) - δ)) := fun δ hδ hδ' =>
    hrec (ω' := ω) he₂p (by linarith) (by linarith) hω₁ (Real.sin_pos_of_pos_of_lt_pi hδ
      (by linarith)) fun φ h1 h2 => by
        rw [sub_add_cancel]; exact cos_le_neg_sin_neg hδ (by linarith) h1 h2
  have hrec₂u : ∀ δ, 0 < δ → δ ≤ π / 4 → IsRecessiveOn (fun ζ => w₁ (ζ + τm)) l₂ μ₂ c
      (phSector ω (3 * π / 2 + δ) (5 * π / 2 - δ)) := fun δ hδ hδ' =>
    hrec (ω' := ω - π) he₁m (by linarith) (by linarith) hω₂ (Real.sin_pos_of_pos_of_lt_pi hδ
      (by linarith)) fun φ h1 h2 => by
        rw [show φ - ω + (ω - π) = φ - π by ring]
        exact cos_le_neg_sin hδ (by linarith) (by linarith) (by linarith)
  have hrec₂d : ∀ δ, 0 < δ → δ ≤ π / 4 →
      IsRecessiveOn w₁ l₂ μ₂ c (phSector ω (-(π / 2) + δ) (π / 2 - δ)) := fun δ hδ hδ' =>
    hrec (ω' := ω - π) he₁ (by linarith) (by linarith) hω₂ (Real.sin_pos_of_pos_of_lt_pi hδ
      (by linarith)) fun φ h1 h2 => by
        rw [show φ - ω + (ω - π) = φ - π by ring]
        exact cos_le_neg_sin_neg hδ (by linarith) (by linarith) (by linarith)
  -- the four connections
  have conn₁u : ∀ δ, 0 < δ → δ ≤ π / 4 → ∃ B : ℂ,
      (∀ ζ ∈ H, w₁ ζ = cexp (μ₁ * (c - (c + τm))) * w₁ (ζ + τm) + B * w₂ ζ) ∧
      HasExpansionOn w₁ l₁ μ₁ c A₁
        (phSector ω π (3 * π) ∩ phSector ω (π / 2 + δ) (3 * π / 2 - δ)) := fun δ hδ hδ' =>
    connection hH hF hG hw₁ hw₁m hw₂ hA₁ he₁ he₁m (hrec₁u δ hδ hδ') (τ₀ := π - ω)
      ((((hray (by linarith) le_rfl).and (hray le_rfl (by linarith))).and
        (hray (by linarith) (by linarith))).mono fun t ht => ⟨⟨ht.1.1, ht.1.2⟩, ht.2⟩)
      hHR (hne0 he₂ hA₂ (φ₀ := π) (by linarith) (by linarith))
  have conn₁d : ∀ δ, 0 < δ → δ ≤ π / 4 → ∃ B : ℂ,
      (∀ ζ ∈ H, w₁ ζ = cexp (μ₁ * (c - (c + τp))) * w₁ (ζ + τp) + B * w₂ (ζ + τp)) ∧
      HasExpansionOn w₁ l₁ μ₁ c A₁ (phSector ω (-(3 * π)) (-π) ∩
        phSector ω (-(3 * π / 2) + δ) (-(π / 2) - δ)) := fun δ hδ hδ' =>
    connection hH hF hG hw₁ hw₁p hw₂p hA₁ he₁ he₁p (hrec₁d δ hδ hδ') (τ₀ := -π - ω)
      ((((hray le_rfl (by linarith)).and (hray (by linarith) le_rfl)).and
        (hray (by linarith) (by linarith))).mono fun t ht => ⟨⟨ht.1.1, ht.1.2⟩, ht.2⟩)
      hHR (hne0 he₂p hA₂ (φ₀ := -π) (by linarith) (by linarith))
  have conn₂u : ∀ δ, 0 < δ → δ ≤ π / 4 → ∃ B : ℂ,
      (∀ ζ ∈ H, w₂ ζ = cexp (μ₂ * (c - (c + τm))) * w₂ (ζ + τm) + B * w₁ (ζ + τm)) ∧
      HasExpansionOn w₂ l₂ μ₂ c A₂ (phSector ω (2 * π) (4 * π) ∩
        phSector ω (3 * π / 2 + δ) (5 * π / 2 - δ)) := fun δ hδ hδ' =>
    connection hH hF hG hw₂ hw₂m hw₁m hA₂ he₂ he₂m (hrec₂u δ hδ hδ') (τ₀ := 2 * π - ω)
      ((((hray (by linarith) le_rfl).and (hray le_rfl (by linarith))).and
        (hray (by linarith) (by linarith))).mono fun t ht => ⟨⟨ht.1.1, ht.1.2⟩, ht.2⟩)
      hHR (hne0 he₁m hA₁ (φ₀ := 2 * π) (by linarith) (by linarith))
  have conn₂d : ∀ δ, 0 < δ → δ ≤ π / 4 → ∃ B : ℂ,
      (∀ ζ ∈ H, w₂ ζ = cexp (μ₂ * (c - (c + τp))) * w₂ (ζ + τp) + B * w₁ ζ) ∧
      HasExpansionOn w₂ l₂ μ₂ c A₂ (phSector ω (-(2 * π)) 0 ∩
        phSector ω (-(π / 2) + δ) (π / 2 - δ)) := fun δ hδ hδ' =>
    connection hH hF hG hw₂ hw₂p hw₁ hA₂ he₂ he₂p (hrec₂d δ hδ hδ') (τ₀ := 0 - ω)
      ((((hray (by linarith) (by linarith)).and (hray (by linarith) le_rfl)).and
        (hray (by linarith) (by linarith))).mono fun t ht => ⟨⟨ht.1.1, ht.1.2⟩, ht.2⟩)
      hHR (hne0 he₁ hA₁ (φ₀ := 0) (by linarith) (by linarith))
  -- extended expansions
  have hext₁ : ∀ δ : ℝ, 0 < δ → HasExpansionOn w₁ l₁ μ₁ c A₁
      (phSector ω (-(3 * π / 2) + δ) (3 * π / 2 - δ)) := by
    intro δ hδ
    set δ' := min δ (π / 4)
    have hδ'0 : 0 < δ' := lt_min hδ (by linarith)
    have hδ'1 : δ' ≤ π / 4 := min_le_right _ _
    have hδ'2 : δ' ≤ δ := min_le_left _ _
    obtain ⟨-, -, hu⟩ := conn₁u δ' hδ'0 hδ'1
    obtain ⟨-, -, hd⟩ := conn₁d δ' hδ'0 hδ'1
    refine (((hd.union he₁).union hu).mono ?_)
    refine (phSector_mono (lo' := -(3 * π / 2) + δ') (hi' := 3 * π / 2 - δ')
      (by linarith) (by linarith)).trans ?_
    refine phSector_subset_union.trans (union_subset_union (union_subset_union ?_ subset_rfl) ?_)
    · exact fun ζ hζ => ⟨⟨by linarith [hζ.1], hζ.2⟩, ⟨hζ.1, by linarith [hζ.2]⟩⟩
    · exact fun ζ hζ => ⟨⟨hζ.1, by linarith [hζ.2]⟩, ⟨by linarith [hζ.1], hζ.2⟩⟩
  have hext₂ : ∀ δ : ℝ, 0 < δ → HasExpansionOn w₂ l₂ μ₂ c A₂
      (phSector ω (-(π / 2) + δ) (5 * π / 2 - δ)) := by
    intro δ hδ
    set δ' := min δ (π / 4)
    have hδ'0 : 0 < δ' := lt_min hδ (by linarith)
    have hδ'1 : δ' ≤ π / 4 := min_le_right _ _
    have hδ'2 : δ' ≤ δ := min_le_left _ _
    obtain ⟨-, -, hu⟩ := conn₂u δ' hδ'0 hδ'1
    obtain ⟨-, -, hd⟩ := conn₂d δ' hδ'0 hδ'1
    refine (((hd.union he₂).union hu).mono ?_)
    refine (phSector_mono (lo' := -(π / 2) + δ') (hi' := 5 * π / 2 - δ')
      (by linarith) (by linarith)).trans ?_
    refine phSector_subset_union.trans (union_subset_union (union_subset_union ?_ subset_rfl) ?_)
    · exact fun ζ hζ => ⟨⟨by linarith [hζ.1], hζ.2⟩, ⟨hζ.1, by linarith [hζ.2]⟩⟩
    · exact fun ζ hζ => ⟨⟨hζ.1, by linarith [hζ.2]⟩, ⟨by linarith [hζ.1], hζ.2⟩⟩
  -- recessiveness on the rays `ph = 0` (relative to `w₂`) and `ph = π` (relative to `w₁`)
  have hrec0 : ∀ {X : ℂ → ℂ} {lo hi : ℝ}, HasExpansionOn X l₁ μ₁ c A₁ (phSector ω lo hi) →
      lo ≤ 0 → 0 ≤ hi → IsRecessiveOn X l₂ μ₂ c (phSector ω 0 0) :=
    fun hX h1 h2 => hrec (ω' := ω - π) hX h1 h2 hω₂ one_pos fun φ h1 h2 => by
      have : φ = 0 := le_antisymm h2 h1
      rw [this, show (0 : ℝ) - ω + (ω - π) = -π by ring, Real.cos_neg, Real.cos_pi]
  have hrecπ : ∀ {X : ℂ → ℂ} {lo hi : ℝ}, HasExpansionOn X l₂ μ₂ c A₂ (phSector ω lo hi) →
      lo ≤ π → π ≤ hi → IsRecessiveOn X l₁ μ₁ c (phSector ω π π) :=
    fun hX h1 h2 => hrec (ω' := ω) hX h1 h2 hω₁ one_pos fun φ h1 h2 => by
      have : φ = π := le_antisymm h2 h1
      rw [this, sub_add_cancel, Real.cos_pi]
  refine ⟨w₁, w₂, hw₁, hw₂, hext₁, hext₂, ?_, ?_, ?_, ?_⟩
  · intro V hV hVe
    have hδ : (0 : ℝ) < π / 4 := by linarith
    exact eqOn_of_expansion hH hF hG hV hw₁ hw₂ hA₁ hA₂ (hVe _ hδ) he₁ he₂
      (hrec0 (hVe _ hδ) (by linarith) (by linarith)) (hrec0 he₁ (by linarith) (by linarith))
      (τ₀ := 0 - ω) ((((hray (by linarith) (by linarith)).and (hray (by linarith) (by linarith))).and
        (hray le_rfl (by linarith))).and (hray le_rfl le_rfl) |>.mono
          fun t ht => ⟨⟨⟨ht.1.1.1, ht.1.1.2⟩, ht.1.2⟩, ht.2⟩) hHR
  · intro V hV hVe
    have hδ : (0 : ℝ) < π / 4 := by linarith
    exact eqOn_of_expansion hH hF hG hV hw₂ hw₁ hA₂ hA₁ (hVe _ hδ) he₂ he₁
      (hrecπ (hVe _ hδ) (by linarith) (by linarith)) (hrecπ he₂ (by linarith) (by linarith))
      (τ₀ := π - ω) ((((hray (by linarith) (by linarith)).and (hray (by linarith) (by linarith))).and
        (hray (by linarith) le_rfl)).and (hray le_rfl le_rfl) |>.mono
          fun t ht => ⟨⟨⟨ht.1.1.1, ht.1.1.2⟩, ht.1.2⟩, ht.2⟩) hHR
  · exact isFundamentalPair_of_ray hH hF hG hw₁ hw₂ hA₁ hA₂ he₁ he₂
      (hrec0 he₁ (by linarith) (by linarith)) (τ₀ := 0 - ω)
      (((hray (by linarith) (by linarith)).and (hray le_rfl (by linarith))).and
        (hray le_rfl le_rfl) |>.mono fun t ht => ⟨⟨ht.1.1, ht.1.2⟩, ht.2⟩) hHR
  · have hδ : (0 : ℝ) < π / 4 := by linarith
    obtain ⟨C₁, h₁, -⟩ := conn₁u _ hδ le_rfl
    obtain ⟨C₂, h₂, -⟩ := conn₂d _ hδ le_rfl
    refine ⟨C₁, C₂, fun ζ hζ => ⟨?_, ?_⟩⟩
    · rw [h₁ ζ hζ, hτm', show c - (c + -(2 * π * I)) = 2 * π * I by ring,
        show ζ + -(2 * π * I) = ζ - 2 * π * I by ring, mul_comm μ₁]
    · rw [h₂ ζ hζ, hτp', show μ₂ * (c - (c + 2 * π * I)) = -2 * π * I * μ₂ by ring]

end DLMF

end Azurite.DLMF
