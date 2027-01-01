/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19TransPL

@[expose] public section

/-!
# Asymptotic expansions in a sector from one ray (for DLMF §11.11(iii))

`IsLogExp h c ξ s t`: `h(L) ∼ ∑ c_k e^{−kξL}` as `ℜL → ∞`, uniformly for `s ≤ ℑL ≤ t`; with `ν = e^L` this is an expansion in powers of `ν^{−ξ}` in a sector.

`IsLogExp.extend`: if `h` has the expansion on the line `ℑL = a` and is only `O(e^{Kℜ L})` on `ℑL = b`, `0 < |b − a| < ½π`, then it has the expansion between `a` and
any `b′` strictly between `a` and `b`. Proof: by Phragmén–Lindelöf in the half-strip the remainder after `N` terms is `O(e^{(−Nξ(1−τ) + Kτ)ℜL})`,
`τ = (ℑL − a)/(b − a)` (multiply by `e^{Φ(L)}`, `Φ` quadratic, `ℜΦ = ℜL·(Nξ(1 − τ) − Kτ)`); take `N` large.
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-- `h(L) ∼ ∑ c_k e^{−kξL}`, `ℜL → ∞`, uniformly for `s ≤ ℑL ≤ t`. -/
def IsLogExp (h : ℂ → ℂ) (c : ℕ → ℂ) (ξ s t : ℝ) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℂ, 0 ≤ L.re → s ≤ L.im → L.im ≤ t →
    ‖h L - ∑ k ∈ Finset.range n, c k * cexp (-((k * ξ : ℝ) : ℂ) * L)‖ ≤ C * Real.exp (-(n * ξ) * L.re)

theorem IsLogExp.mono {h : ℂ → ℂ} {c : ℕ → ℂ} {ξ s t s' t' : ℝ} (H : IsLogExp h c ξ s t) (h1 : s ≤ s') (h2 : t' ≤ t) : IsLogExp h c ξ s' t' := fun n => by
  obtain ⟨C, hC, b⟩ := H n
  exact ⟨C, hC, fun L h0 h3 h4 => b L h0 (h1.trans h3) (h4.trans h2)⟩

theorem IsLogExp.union {h : ℂ → ℂ} {c : ℕ → ℂ} {ξ s m t : ℝ} (H₁ : IsLogExp h c ξ s m) (H₂ : IsLogExp h c ξ m t) : IsLogExp h c ξ s t := fun n => by
  obtain ⟨C₁, h1, b1⟩ := H₁ n
  obtain ⟨C₂, h2, b2⟩ := H₂ n
  refine ⟨max C₁ C₂, le_max_of_le_left h1, fun L h0 h3 h4 => ?_⟩
  rcases le_total L.im m with h | h
  · exact (b1 L h0 h3 h).trans (by gcongr; exact le_max_left _ _)
  · exact (b2 L h0 h h4).trans (by gcongr; exact le_max_right _ _)

theorem norm_logExp_term (c : ℂ) (r : ℝ) (L : ℂ) : ‖c * cexp (-(r : ℂ) * L)‖ = ‖c‖ * Real.exp (-r * L.re) := by
  rw [norm_mul, Complex.norm_exp]; congr 2; simp

theorem IsLogExp.extend {h : ℂ → ℂ} {c : ℕ → ℂ} {ξ a b b' : ℝ} (hξ : 0 < ξ) (hab : a ≠ b) (hw : |b - a| < π / 2) {U : Set ℂ}
    (hd : DifferentiableOn ℂ h U) (hsub : ∀ L : ℂ, 0 ≤ L.re → min a b ≤ L.im → L.im ≤ max a b → L ∈ U)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hg : ∀ L : ℂ, 0 ≤ L.re → min a b ≤ L.im → L.im ≤ max a b → ‖h L‖ ≤ A * Real.exp (B * Real.exp L.re))
    (ha : IsLogExp h c ξ a a) {K M : ℝ} (hM : 0 ≤ M) (hb : ∀ L : ℂ, 0 ≤ L.re → L.im = b → ‖h L‖ ≤ K * Real.exp (M * L.re))
    (hb' : ∃ τ : ℝ, 0 ≤ τ ∧ τ < 1 ∧ b' = a + τ * (b - a)) : IsLogExp h c ξ (min a b') (max a b') := by
  obtain ⟨τ, hτ0, hτ1, rfl⟩ := hb'
  intro n
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  -- the number of terms
  obtain ⟨N, hN⟩ := exists_nat_ge (max (n : ℝ) ((n * ξ + M) / (ξ * (1 - τ))))
  have hNn : (n : ℝ) ≤ N := (le_max_left _ _).trans hN
  have hNn' : n ≤ N := by exact_mod_cast hNn
  have hNτ : n * ξ + M ≤ N * ξ * (1 - τ) := by
    have h1 := (le_max_right _ _).trans hN
    have h2 : 0 < ξ * (1 - τ) := mul_pos hξ (by linarith)
    rw [div_le_iff₀ h2] at h1; linarith
  obtain ⟨C₁, hC₁, b1⟩ := ha N
  set S : ℂ → ℂ := fun L => ∑ k ∈ Finset.range N, c k * cexp (-((k * ξ : ℝ) : ℂ) * L) with hS
  set σ := ∑ k ∈ Finset.range N, ‖c k‖ with hσ
  have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hSb : ∀ L : ℂ, 0 ≤ L.re → ‖S L‖ ≤ σ := fun L hL => by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_logExp_term]
    refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
    have : 0 ≤ k * ξ * L.re := by positivity
    linarith
  set Φ : ℂ → ℂ := fun L => ((1 / (b - a) : ℝ) : ℂ) * (((N * ξ : ℝ) : ℂ) * (b * L + I * L ^ 2 / 2) + (M : ℂ) * (a * L + I * L ^ 2 / 2)) with hΦ
  have hΦre : ∀ L : ℂ, (Φ L).re = 1 / (b - a) * (N * ξ * (L.re * (b - L.im)) + M * (L.re * (a - L.im))) := fun L => by
    have e : ∀ s : ℝ, ((s : ℂ) * L + I * L ^ 2 / 2).re = L.re * (s - L.im) := fun s => by
      rw [show I * L ^ 2 / 2 = ((1 / 2 : ℝ) : ℂ) * (I * (L * L)) by push_cast; ring, add_re, re_ofReal_mul, re_ofReal_mul]; simp; ring
    simp only [hΦ]
    rw [re_ofReal_mul, add_re, re_ofReal_mul, re_ofReal_mul, e, e]
  set f : ℂ → ℂ := fun L => (h L - S L) * cexp (Φ L) with hf
  have hfn : ∀ L, ‖f L‖ = ‖h L - S L‖ * Real.exp ((Φ L).re) := fun L => by simp only [hf]; rw [norm_mul, Complex.norm_exp]
  set C := max C₁ (max (K + σ) (A * Real.exp B + σ)) with hC
  have hC0 : 0 ≤ C := le_max_of_le_left hC₁
  have hlt : min a b < max a b := min_lt_max.2 hab
  have hwid : max a b - min a b < π / 2 := by rwa [max_sub_min_eq_abs]
  have hPL : ∀ L : ℂ, 0 ≤ L.re → min a b ≤ L.im → L.im ≤ max a b → ‖f L‖ ≤ C := fun L h1 h2 h3 => by
    refine halfStrip_phragmenLindelof (ℓ := 0) (A := A + σ) (B := B + (N * ξ + M)) hlt hwid ?_ (fun z hz1 hz2 hz3 => ?_) (fun z hz1 hz2 hz3 hbd => ?_) h1 h2 h3
    · refine DifferentiableOn.diffContOnCl ?_
      have hcl : closure (Ioi (0 : ℝ) ×ℂ Ioo (min a b) (max a b)) ⊆ U := by
        have hc : IsClosed {L : ℂ | 0 ≤ L.re ∧ min a b ≤ L.im ∧ L.im ≤ max a b} :=
          (isClosed_le continuous_const continuous_re).inter ((isClosed_le continuous_const continuous_im).inter (isClosed_le continuous_im continuous_const))
        refine (closure_minimal (fun L hL => ?_) hc).trans fun L hL => hsub L hL.1 hL.2.1 hL.2.2
        rw [mem_reProdIm] at hL
        exact ⟨le_of_lt hL.1, hL.2.1.le, hL.2.2.le⟩
      refine DifferentiableOn.mono ?_ hcl
      refine (hd.sub (Differentiable.differentiableOn ?_)).mul (Differentiable.differentiableOn ?_)
      · simp only [hS]; fun_prop
      · simp only [hΦ]; fun_prop
    · -- interior growth
      have hx0 : 0 ≤ z.re := le_of_lt hz1
      have hE1 : 1 ≤ Real.exp z.re := Real.one_le_exp hx0
      have hxE : z.re ≤ Real.exp z.re := by linarith [Real.add_one_le_exp z.re]
      have hΦle : (Φ z).re ≤ (N * ξ + M) * Real.exp z.re := by
        rw [hΦre]
        have q1 : 0 ≤ (b - z.im) / (b - a) ∧ (b - z.im) / (b - a) ≤ 1 := by
          rcases lt_or_gt_of_ne hab with h | h
          · rw [min_eq_left h.le, max_eq_right h.le] at *
            exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
          · rw [min_eq_right h.le, max_eq_left h.le] at *
            rw [← neg_sub z.im b, ← neg_sub a b, neg_div_neg_eq]
            exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
        have e : 1 / (b - a) * (N * ξ * (z.re * (b - z.im)) + M * (z.re * (a - z.im))) =
            z.re * (N * ξ * ((b - z.im) / (b - a)) - M * (1 - (b - z.im) / (b - a))) := by field_simp; ring
        rw [e]
        have h5 : N * ξ * ((b - z.im) / (b - a)) - M * (1 - (b - z.im) / (b - a)) ≤ N * ξ + M := by
          have h6 : N * ξ * ((b - z.im) / (b - a)) ≤ N * ξ * 1 := mul_le_mul_of_nonneg_left q1.2 (by positivity)
          have h7 : 0 ≤ M * (1 - (b - z.im) / (b - a)) := mul_nonneg hM (by linarith [q1.2])
          linarith
        calc _ ≤ z.re * (N * ξ + M) := mul_le_mul_of_nonneg_left h5 hx0
          _ ≤ _ := by rw [mul_comm]; gcongr
      rw [hfn, add_mul B, Real.exp_add, ← mul_assoc]
      have h8 : 1 ≤ Real.exp (B * Real.exp z.re) := Real.one_le_exp (by positivity)
      refine mul_le_mul ((norm_sub_le _ _).trans ?_) (Real.exp_le_exp.2 hΦle) (Real.exp_pos _).le (by positivity)
      calc _ ≤ A * Real.exp (B * Real.exp z.re) + σ := add_le_add (hg z hx0 hz2.le hz3.le) (hSb z hx0)
        _ ≤ _ := by nlinarith
    · rw [hfn, hΦre]
      rcases hbd with h5 | h5 | h5
      · rw [h5]
        simp only [zero_mul, mul_zero, add_zero, Real.exp_zero, mul_one]
        have h6 := hg z hz1 hz2 hz3
        rw [h5, Real.exp_zero, mul_one] at h6
        exact ((norm_sub_le _ _).trans (add_le_add h6 (hSb z hz1))).trans ((le_max_right _ _).trans (le_max_right _ _))
      all_goals
        have h7 : z.im = a ∨ z.im = b := by
          rcases lt_or_gt_of_ne hab with h | h
          · simp only [min_eq_left h.le, max_eq_right h.le] at h5; tauto
          · simp only [min_eq_right h.le, max_eq_left h.le] at h5; tauto
        rcases h7 with h7 | h7
        · have e : 1 / (b - a) * (N * ξ * (z.re * (b - z.im)) + M * (z.re * (a - z.im))) = N * ξ * z.re := by rw [h7]; field_simp; ring
          rw [e]
          calc _ ≤ C₁ * Real.exp (-(N * ξ) * z.re) * Real.exp (N * ξ * z.re) := by gcongr; exact b1 z hz1 h7.ge h7.le
            _ = C₁ := by rw [mul_assoc, ← Real.exp_add, show -(N * ξ) * z.re + N * ξ * z.re = 0 by ring, Real.exp_zero, mul_one]
            _ ≤ _ := le_max_left _ _
        · have e : 1 / (b - a) * (N * ξ * (z.re * (b - z.im)) + M * (z.re * (a - z.im))) = -(M * z.re) := by rw [h7]; field_simp; ring
          rw [e]
          have h8 : 1 ≤ Real.exp (M * z.re) := Real.one_le_exp (by positivity)
          calc _ ≤ (K + σ) * Real.exp (M * z.re) * Real.exp (-(M * z.re)) := by
                gcongr
                refine (norm_sub_le _ _).trans ((add_le_add (hb z hz1 h7) (hSb z hz1)).trans ?_)
                nlinarith
            _ = K + σ := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
            _ ≤ _ := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨C + σ, by positivity, fun L h0 h1 h2 => ?_⟩
  -- the position between `a` and `b`
  obtain ⟨θ, hθ0, hθτ, hθ⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ τ ∧ L.im = a + θ * (b - a) := by
    refine ⟨(L.im - a) / (b - a), ?_, ?_, by field_simp; ring⟩
    all_goals rcases lt_or_gt_of_ne hab with h | h
    · have h3 : a ≤ a + τ * (b - a) := by nlinarith
      rw [min_eq_left h3] at h1
      exact div_nonneg (by linarith) (by linarith)
    · have h3 : a + τ * (b - a) ≤ a := by nlinarith
      rw [max_eq_left h3] at h2
      exact div_nonneg_of_nonpos (by linarith) (by linarith)
    · have h3 : a ≤ a + τ * (b - a) := by nlinarith
      rw [max_eq_right h3] at h2
      rw [div_le_iff₀ (by linarith)]; linarith
    · have h3 : a + τ * (b - a) ≤ a := by nlinarith
      rw [min_eq_right h3] at h1
      rw [div_le_iff_of_neg (by linarith)]; linarith
  have hθ1 : θ ≤ 1 := by linarith
  have hin : min a b ≤ L.im ∧ L.im ≤ max a b := by
    rw [hθ]
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]; constructor <;> nlinarith
    · rw [min_eq_right h, max_eq_left h]; constructor <;> nlinarith
  have h9 := hPL L h0 hin.1 hin.2
  have eΦ : (Φ L).re = L.re * (N * ξ * (1 - θ) - M * θ) := by rw [hΦre, hθ]; field_simp; ring
  have h10 : n * ξ ≤ N * ξ * (1 - θ) - M * θ := by
    have h11 : N * ξ * (1 - τ) ≤ N * ξ * (1 - θ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h12 : M * θ ≤ M * 1 := mul_le_mul_of_nonneg_left hθ1 hM
    linarith
  have h13 : ‖h L - S L‖ ≤ C * Real.exp (-(n * ξ) * L.re) := by
    rw [hfn, eΦ] at h9
    calc ‖h L - S L‖ = ‖h L - S L‖ * Real.exp (L.re * (N * ξ * (1 - θ) - M * θ)) * Real.exp (-(L.re * (N * ξ * (1 - θ) - M * θ))) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ C * Real.exp (-(L.re * (N * ξ * (1 - θ) - M * θ))) := by gcongr
      _ ≤ _ := by gcongr; nlinarith
  have hsplit : h L - ∑ k ∈ Finset.range n, c k * cexp (-((k * ξ : ℝ) : ℂ) * L) = (h L - S L) + ∑ k ∈ Finset.Ico n N, c k * cexp (-((k * ξ : ℝ) : ℂ) * L) := by
    simp only [hS]; rw [← Finset.sum_range_add_sum_Ico _ hNn']; ring
  rw [hsplit, add_mul]
  refine (norm_add_le _ _).trans (add_le_add h13 ((norm_sum_le _ _).trans ?_))
  rw [hσ, Finset.sum_mul]
  refine (Finset.sum_le_sum fun k hk => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => Finset.mem_range.2 (Finset.mem_Ico.1 hk).2) fun _ _ _ => by positivity)
  rw [norm_logExp_term]
  have hk' : (n : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.1 hk).1
  gcongr

end Azurite.DLMF
