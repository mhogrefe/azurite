/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section13Rect

@[expose] public section

/-!
# Phases along paths

`HasPhase z φ` says `z = |z| e^{iφ}`. It is closed under products, inverses, negation,
conjugation and shifts by `2πk`. Two phases of the same nonzero number that are closer than `2π`
agree (`HasPhase.eq`); this glues phases computed on different pieces of a path.
`rect_phase_principle_glue` is the phase principle on a rectangle, with the phase given edge by
edge.
-/

open Complex Filter Topology Set
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-- `φ` is a phase of `z`: `z = |z| e^{iφ}`. -/
def HasPhase (z : ℂ) (φ : ℝ) : Prop := z = ‖z‖ * cexp (φ * I)

theorem hasPhase_arg (z : ℂ) : HasPhase z (arg z) := (norm_mul_exp_arg_mul_I z).symm

theorem HasPhase.mul {z w : ℂ} {α β : ℝ} (h1 : HasPhase z α) (h2 : HasPhase w β) :
    HasPhase (z * w) (α + β) := by
  unfold HasPhase at *
  rw [norm_mul]
  conv_lhs => rw [h1, h2]
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

theorem HasPhase.inv {z : ℂ} {α : ℝ} (h : HasPhase z α) : HasPhase z⁻¹ (-α) := by
  unfold HasPhase at *
  rw [norm_inv]
  conv_lhs => rw [h]
  push_cast
  rw [mul_inv, neg_mul, Complex.exp_neg]

theorem HasPhase.neg {z : ℂ} {α : ℝ} (h : HasPhase z α) : HasPhase (-z) (α + π) := by
  unfold HasPhase at *
  rw [norm_neg]
  conv_lhs => rw [h]
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

theorem HasPhase.add_int {z : ℂ} {α : ℝ} (h : HasPhase z α) (k : ℤ) :
    HasPhase z (α + 2 * π * k) := by
  unfold HasPhase at *
  conv_lhs => rw [h]
  push_cast
  rw [add_mul, Complex.exp_add, show 2 * (π : ℂ) * k * I = k * (2 * π * I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem HasPhase.congr {z : ℂ} {α β : ℝ} (h : HasPhase z α) (e : α = β) : HasPhase z β := e ▸ h

theorem hasPhase_exp (w : ℂ) : HasPhase (cexp w) w.im := by
  unfold HasPhase
  rw [Complex.norm_exp, ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp

theorem hasPhase_ofReal_pos {r : ℝ} (hr : 0 < r) : HasPhase (r : ℂ) 0 := by
  unfold HasPhase
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  simp

theorem HasPhase.conj {z : ℂ} {α : ℝ} (h : HasPhase z α) : HasPhase (conj z) (-α) := by
  unfold HasPhase at *
  rw [Complex.norm_conj]
  conv_lhs => rw [h]
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  push_cast
  ring_nf

theorem HasPhase.mul_ofReal_pos {z : ℂ} {α r : ℝ} (h : HasPhase z α) (hr : 0 < r) :
    HasPhase (r * z) α := by
  have := (hasPhase_ofReal_pos hr).mul h
  rwa [zero_add] at this

/-- Two phases of the same nonzero number closer than `2π` agree. -/
theorem HasPhase.eq {z : ℂ} {α β : ℝ} (h1 : HasPhase z α) (h2 : HasPhase z β) (hz : z ≠ 0)
    (hlt : |α - β| < 2 * π) : α = β := by
  unfold HasPhase at h1 h2
  have hn : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  have he : cexp (((α - β : ℝ) : ℂ) * I) = 1 := by
    have : (‖z‖ : ℂ) * cexp (α * I) = ‖z‖ * cexp (β * I) := h1.symm.trans h2
    have h3 := mul_left_cancel₀ hn this
    push_cast
    rw [sub_mul, Complex.exp_sub, h3, div_self (Complex.exp_ne_zero _)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 he
  have h4 : α - β = 2 * π * n := by
    have := congrArg Complex.im hn
    simp at this
    linarith
  have h5 : |(n : ℝ)| < 1 := by
    rw [h4, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hlt
    exact (mul_lt_iff_lt_one_right (by positivity)).1 hlt
  have h6 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h5
    rw [abs_lt] at this
    omega
  rw [h6] at h4
  simpa [sub_eq_zero] using h4

/-- The principal argument is a continuous phase on maps into the slit plane. -/
theorem ContinuousOn.arg_comp {f : ℝ → ℂ} {s : Set ℝ} (hf : ContinuousOn f s)
    (hs : ∀ t ∈ s, f t ∈ slitPlane) : ContinuousOn (fun t => arg (f t)) s := fun t ht =>
  (continuousAt_arg (hs t ht)).comp_continuousWithinAt (hf t ht)

/-- **The phase principle on a rectangle, with the phase given edge by edge**: the four edge
phases `θₖ` (continuous on `[k, k + 1]`) must agree at the corners. -/
theorem rect_phase_principle_glue (R : Rect) {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hF0 : ∀ t ∈ Icc (0 : ℝ) 4, F (toComplexPath R.path t) ≠ 0) (θ₀ θ₁ θ₂ θ₃ : ℝ → ℝ)
    (c₀ : ContinuousOn θ₀ (Icc 0 1)) (c₁ : ContinuousOn θ₁ (Icc 1 2))
    (c₂ : ContinuousOn θ₂ (Icc 2 3)) (c₃ : ContinuousOn θ₃ (Icc 3 4))
    (p₀ : ∀ t ∈ Icc (0 : ℝ) 1, HasPhase (F (toComplexPath R.path t)) (θ₀ t))
    (p₁ : ∀ t ∈ Icc (1 : ℝ) 2, HasPhase (F (toComplexPath R.path t)) (θ₁ t))
    (p₂ : ∀ t ∈ Icc (2 : ℝ) 3, HasPhase (F (toComplexPath R.path t)) (θ₂ t))
    (p₃ : ∀ t ∈ Icc (3 : ℝ) 4, HasPhase (F (toComplexPath R.path t)) (θ₃ t))
    (m₁ : θ₀ 1 = θ₁ 1) (m₂ : θ₁ 2 = θ₂ 2) (m₃ : θ₂ 3 = θ₃ 3) :
    ∃ Z : Finset ℂ, (∀ z, z ∈ Z ↔ (z.re ∈ Ioo R.u₀ R.u₁ ∧ z.im ∈ Ioo R.v₀ R.v₁) ∧ F z = 0) ∧
      (∀ z ∈ Z, analyticOrderAt F z ≠ ⊤) ∧
      ((∑ z ∈ Z, (analyticOrderAt F z).toNat : ℕ) : ℝ) = (θ₃ 4 - θ₀ 0) / (2 * π) := by
  set θ : ℝ → ℝ := fun t =>
    if t ≤ 1 then θ₀ t else if t ≤ 2 then θ₁ t else if t ≤ 3 then θ₂ t else θ₃ t with hθ
  have e₀ : EqOn θ θ₀ (Icc 0 1) := fun t ht => by simp [hθ, ht.2]
  have e₁ : EqOn θ θ₁ (Icc 1 2) := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; simp [hθ, m₁]
    · simp [hθ, not_le.2 h, ht.2]
  have e₂ : EqOn θ θ₂ (Icc 2 3) := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; simp [hθ, m₂]
    · simp [hθ, not_le.2 h, not_le.2 (by linarith : (1 : ℝ) < t), ht.2]
  have e₃ : EqOn θ θ₃ (Icc 3 4) := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; simp [hθ, m₃]; norm_num
    · simp [hθ, not_le.2 h, not_le.2 (by linarith : (1 : ℝ) < t),
        not_le.2 (by linarith : (2 : ℝ) < t)]
  have hcont : ContinuousOn θ (Icc 0 4) := by
    have u1 : Icc (0 : ℝ) 4 = ((Icc 0 1 ∪ Icc 1 2) ∪ Icc 2 3) ∪ Icc 3 4 := by
      ext t; simp only [mem_union, mem_Icc]; constructor
      · intro h
        by_cases h1 : t ≤ 1; · exact Or.inl (Or.inl (Or.inl ⟨h.1, h1⟩))
        by_cases h2 : t ≤ 2; · exact Or.inl (Or.inl (Or.inr ⟨by linarith, h2⟩))
        by_cases h3 : t ≤ 3; · exact Or.inl (Or.inr ⟨by linarith, h3⟩)
        exact Or.inr ⟨by linarith, h.2⟩
      · rintro (((h | h) | h) | h) <;> constructor <;> linarith [h.1, h.2]
    rw [u1]
    refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed
      (ContinuousOn.union_of_isClosed (c₀.congr e₀) (c₁.congr e₁) isClosed_Icc isClosed_Icc)
      (c₂.congr e₂) (isClosed_Icc.union isClosed_Icc) isClosed_Icc) (c₃.congr e₃)
      ((isClosed_Icc.union isClosed_Icc).union isClosed_Icc) isClosed_Icc
  have hph : ∀ t ∈ Icc (0 : ℝ) 4,
      F (toComplexPath R.path t) = ‖F (toComplexPath R.path t)‖ * cexp (θ t * I) := by
    intro t ht
    by_cases h1 : t ≤ 1
    · rw [e₀ ⟨ht.1, h1⟩]; exact p₀ t ⟨ht.1, h1⟩
    by_cases h2 : t ≤ 2
    · rw [e₁ ⟨by linarith, h2⟩]; exact p₁ t ⟨by linarith, h2⟩
    by_cases h3 : t ≤ 3
    · rw [e₂ ⟨by linarith, h3⟩]; exact p₂ t ⟨by linarith, h3⟩
    · rw [e₃ ⟨by linarith, ht.2⟩]; exact p₃ t ⟨by linarith, ht.2⟩
  obtain ⟨Z, hZ, hZt, hsum⟩ := rect_phase_principle R hF hF0 hcont hph
  refine ⟨Z, hZ, hZt, ?_⟩
  rw [hsum, e₃ ⟨by norm_num, le_rfl⟩, e₀ ⟨le_rfl, by norm_num⟩]

end Azurite.DLMF
