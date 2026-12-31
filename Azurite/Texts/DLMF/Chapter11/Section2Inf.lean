/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter11.Section6

@[expose] public section

/-!
# DLMF §11.2(iii) as `z → ∞`: numerically satisfactory solutions

The claims of <https://dlmf.nist.gov/11.2#iii> for `z` bounded away from `0`, deferred from §11.2 because they need 11.6.1. Notation on the Riemann surface
of `ln z`, `z = e^w`, `sectorInf a b`: `z → ∞`, `a ≤ ph z ≤ b`. "Numerically satisfactory" (`NumSatInhomJ`): for all constants `A`, `B`, the size of
`w₀ + Aw₁ + Bw₂` with its first **two** derivatives is a fixed proportion of the sizes of the three terms. The second derivative is needed when `ℜν = ½`: then
`𝐊_ν` is as large as the Bessel functions, and the pair (value, first derivative) of a general solution can cancel.

As `z → ∞` the triples (value, `d/dz`, `d²/dz²`) are proportional to `(1, 0, 0)` for `𝐊_ν` (`|ph z| ≤ ½π`; 11.6.1) and `(1, ∓1, 1)` for `K_ν(z)`,
`K_ν(ze^{±πi})`: linearly independent (`BaseIndep`). Outside `|ph z| ≤ ½π`, `𝐊_ν(z) = −e^{νπi}𝐊_ν(ze^{−πi}) + (4/π)cos(νπ)e^{½νπi}K_ν(ze^{−½πi})`
(`struveKL_connection`); similarly for `𝐌_ν` (`struveML_connection`).

* 11.2.12, `x → ∞`: `dlmf_11_2_iii_inf_real`.
* 11.2.15 and 11.2.17, `ℜν ≥ 0`: in `|ph z| ≤ π − δ` and `|ph z| ≤ ½π − δ` (`dlmf_11_2_iii_inf`); in the closed sectors `|ph z| ≤ π`, `|ph z| ≤ ½π` of the page
  if `ℜν ≥ ½` (`dlmf_11_2_iii_inf_closed`).
* **Erratum** (`dlmf_11_2_iii_inf_fails`): in the closed sectors they are not numerically satisfactory for `0 ≤ ℜν < ½`. On `ph z = π`
  the solution `−e^{νπi}𝐊_ν(ze^{−πi})` is `𝐊_ν + AH⁽¹⁾_ν` with `A ≠ 0`, but it is `O(z^{ν−1})`, much smaller than `H⁽¹⁾_ν`; on `ph z = ½π` similarly.
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-! ### Triples -/

/-- `d/dz` on the surface, `z = e^w`. -/
noncomputable def surfD (f : ℂ → ℂ) (w : ℂ) : ℂ := cexp (-w) * deriv f w

/-- `(f, df/dz, d²f/dz²)`. -/
noncomputable def jet3 (f : ℂ → ℂ) (w : ℂ) : ℂ × ℂ × ℂ := (f w, surfD f w, surfD (surfD f) w)

theorem surfD_const_mul_shift (f : ℂ → ℂ) (c s : ℂ) : surfD (fun w => c * f (w + s)) = fun w => c * cexp s * surfD f (w + s) := funext fun w => by
  simp only [surfD]
  rw [deriv_const_mul_field, deriv_comp_add_const, neg_add, Complex.exp_add]
  have h : cexp s * cexp (-s) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  linear_combination (-(c * cexp (-w) * deriv f (w + s))) * h

theorem jet3_shift (f : ℂ → ℂ) (s w : ℂ) :
    jet3 (fun w => f (w + s)) w = (f (w + s), cexp s * surfD f (w + s), cexp s ^ 2 * surfD (surfD f) (w + s)) := by
  have h1 : surfD (fun w => f (w + s)) = fun w => cexp s * surfD f (w + s) := by simpa using surfD_const_mul_shift f 1 s
  simp only [jet3]
  rw [h1, surfD_const_mul_shift]
  ext <;> simp [sq]

theorem jet3_comb {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (α β : ℂ) :
    jet3 (fun w => α * f w + β * g w) = fun w => α • jet3 f w + β • jet3 g w := by
  have hz : ∀ {f g : ℂ → ℂ}, Differentiable ℂ f → Differentiable ℂ g → surfD (fun w => α * f w + β * g w) = fun w => α * surfD f w + β * surfD g w := fun hf hg =>
    funext fun w => by
      simp only [surfD]
      have h := (((hf w).hasDerivAt.const_mul α).add ((hg w).hasDerivAt.const_mul β)).deriv
      change deriv (fun w => α * _ + β * _) w = _ at h
      rw [h]; ring
  have hd : ∀ {f : ℂ → ℂ}, Differentiable ℂ f → Differentiable ℂ (surfD f) := fun hf => by
    have h1 : Differentiable ℂ (deriv _) := hf.deriv
    unfold surfD; exact (by fun_prop : Differentiable ℂ fun w : ℂ => cexp (-w)).mul h1
  funext w
  simp only [jet3]
  rw [hz hf hg, hz (hd hf) (hd hg)]
  ext <;> simp

/-! ### The notion -/

/-- No severe cancellation in `p + Au + Bv` along `l`, for each `A`, `B`. -/
def NumSatInhomJ {α : Type*} (l : Filter α) (p u v : α → ℂ × ℂ × ℂ) : Prop :=
  ∀ A B : ℂ, ∃ c > 0, ∀ᶠ x in l, c * (‖p x‖ + ‖A • u x‖ + ‖B • v x‖) ≤ ‖p x + A • u x + B • v x‖

/-- `P`, `U`, `V` stay independent, uniformly in the coefficients. -/
def BaseIndep {α : Type*} (l : Filter α) (P U V : α → ℂ × ℂ × ℂ) : Prop :=
  ∃ c > 0, ∀ᶠ x in l, ∀ a b d : ℂ, c * (‖a • P x‖ + ‖b • U x‖ + ‖d • V x‖) ≤ ‖a • P x + b • U x + d • V x‖

variable {α : Type*} {l l' : Filter α} {p u v P U V : α → ℂ × ℂ × ℂ}

theorem NumSatInhomJ.symm (h : NumSatInhomJ l p u v) : NumSatInhomJ l p v u := fun A B => by
  obtain ⟨c, hc, he⟩ := h B A
  refine ⟨c, hc, he.mono fun x hx => ?_⟩
  rw [add_right_comm ‖p x‖, add_right_comm (p x)]; exact hx

theorem NumSatInhomJ.mono (h : NumSatInhomJ l p u v) (hl : l' ≤ l) : NumSatInhomJ l' p u v := fun A B => by
  obtain ⟨c, hc, he⟩ := h A B
  exact ⟨c, hc, he.filter_mono hl⟩

theorem NumSatInhomJ.sup (h : NumSatInhomJ l p u v) (h' : NumSatInhomJ l' p u v) : NumSatInhomJ (l ⊔ l') p u v := fun A B => by
  obtain ⟨c, hc, he⟩ := h A B
  obtain ⟨c', hc', he'⟩ := h' A B
  refine ⟨min c c', lt_min hc hc', eventually_sup.2 ⟨he.mono fun x hx => le_trans ?_ hx, he'.mono fun x hx => le_trans ?_ hx⟩⟩
  · gcongr; exact min_le_left _ _
  · gcongr; exact min_le_right _ _

/-- The basis itself. -/
theorem BaseIndep.numSat (h : BaseIndep l P U V) {α₁ β₂ : ℂ} (hu : ∀ x, u x = α₁ • U x) (hv : ∀ x, v x = β₂ • V x) : NumSatInhomJ l P u v := fun A B => by
  obtain ⟨c, hc, he⟩ := h
  refine ⟨c, hc, he.mono fun x hx => ?_⟩
  have h1 := hx 1 (A * α₁) (B * β₂)
  rwa [one_smul, mul_smul, mul_smul, ← hu, ← hv] at h1

/-- `p = κ₀P + κ₁U`, `u = α₁U`, `v = β₁U + β₂V`, when `U = O(P)`. -/
theorem BaseIndep.numSat_of_le (h : BaseIndep l P U V) {κ₀ κ₁ α₁ β₁ β₂ : ℂ} (hκ : κ₀ ≠ 0) (hp : ∀ x, p x = κ₀ • P x + κ₁ • U x)
    (hu : ∀ x, u x = α₁ • U x) (hv : ∀ x, v x = β₁ • U x + β₂ • V x) {C : ℝ} (hC : 0 ≤ C) (hle : ∀ᶠ x in l, ‖U x‖ ≤ C * ‖P x‖) : NumSatInhomJ l p u v := by
  intro A B
  obtain ⟨c, hc, he⟩ := h
  have hκ' : 0 < ‖κ₀‖ := norm_pos_iff.2 hκ
  set K := 1 + (‖κ₁‖ + ‖A‖ * ‖α₁‖ + ‖B‖ * ‖β₁‖) * C / ‖κ₀‖
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨c / K, by positivity, ?_⟩
  filter_upwards [he, hle] with x h1 h2
  have h3 := h1 κ₀ (κ₁ + A * α₁ + B * β₁) (B * β₂)
  have e : p x + A • u x + B • v x = κ₀ • P x + (κ₁ + A * α₁ + B * β₁) • U x + (B * β₂) • V x := by
    rw [hp, hu, hv]; module
  rw [e]
  refine le_trans ?_ h3
  have n1 : ‖p x‖ ≤ ‖κ₀ • P x‖ + ‖κ₁‖ * ‖U x‖ := by rw [hp, ← norm_smul κ₁]; exact norm_add_le _ _
  have n2 : ‖A • u x‖ = ‖A‖ * ‖α₁‖ * ‖U x‖ := by rw [hu, norm_smul, norm_smul]; ring
  have n3 : ‖B • v x‖ ≤ ‖B‖ * ‖β₁‖ * ‖U x‖ + ‖(B * β₂) • V x‖ := by
    rw [hv, smul_add, smul_smul, smul_smul, ← norm_mul, ← norm_smul]; exact norm_add_le _ _
  have n4 : ‖p x‖ + ‖A • u x‖ + ‖B • v x‖ ≤ K * (‖κ₀ • P x‖ + ‖(B * β₂) • V x‖) := by
    have h4 : (‖κ₁‖ + ‖A‖ * ‖α₁‖ + ‖B‖ * ‖β₁‖) * ‖U x‖ ≤ (‖κ₁‖ + ‖A‖ * ‖α₁‖ + ‖B‖ * ‖β₁‖) * C / ‖κ₀‖ * ‖κ₀ • P x‖ := by
      rw [norm_smul]
      calc _ ≤ (‖κ₁‖ + ‖A‖ * ‖α₁‖ + ‖B‖ * ‖β₁‖) * (C * ‖P x‖) := by gcongr
        _ = _ := by field_simp
    have h5 : 0 ≤ (‖κ₁‖ + ‖A‖ * ‖α₁‖ + ‖B‖ * ‖β₁‖) * C / ‖κ₀‖ * ‖(B * β₂) • V x‖ := by positivity
    calc _ ≤ ‖κ₀ • P x‖ + ‖(B * β₂) • V x‖ + (‖κ₁‖ + ‖A‖ * ‖α₁‖ + ‖B‖ * ‖β₁‖) * ‖U x‖ := by rw [n2]; linarith
      _ ≤ _ := by simp only [K]; linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc _ ≤ c * (K * (‖κ₀ • P x‖ + ‖(B * β₂) • V x‖)) := by gcongr
    _ ≤ c * (K * (‖κ₀ • P x‖ + ‖(κ₁ + A * α₁ + B * β₁) • U x‖ + ‖(B * β₂) • V x‖)) := by
        gcongr; linarith [norm_nonneg ((κ₁ + A * α₁ + B * β₁) • U x)]
    _ = _ := by ring

/-- With `P` much smaller than `U`, the combination `κ₀P = p − (κ₁/α₁)u` cancels severely. -/
theorem not_numSat_of_small [l.NeBot] {κ₀ κ₁ α₁ : ℂ} (hκ : κ₁ ≠ 0) (hα : α₁ ≠ 0) (hp : ∀ x, p x = κ₀ • P x + κ₁ • U x) (hu : ∀ x, u x = α₁ • U x)
    (hsmall : ∀ ε > 0, ∀ᶠ x in l, ‖P x‖ ≤ ε * ‖U x‖) (hU : ∀ᶠ x in l, U x ≠ 0) : ¬NumSatInhomJ l p u v := fun h => by
  obtain ⟨c, hc, he⟩ := h (-(κ₁ / α₁)) 0
  have hκ' : 0 < ‖κ₁‖ := norm_pos_iff.2 hκ
  obtain ⟨x, h1, h2, h3⟩ := (he.and ((hsmall (c * ‖κ₁‖ / (2 * (‖κ₀‖ + 1))) (by positivity)).and hU)).exists
  have hUx : 0 < ‖U x‖ := norm_pos_iff.2 h3
  have e1 : -(κ₁ / α₁) • u x = -κ₁ • U x := by rw [hu, smul_smul]; congr 1; field_simp
  have e2 : p x + -(κ₁ / α₁) • u x + (0 : ℂ) • v x = κ₀ • P x := by rw [e1, hp, zero_smul]; module
  rw [e2, e1, zero_smul, norm_zero, add_zero, norm_smul, norm_smul, norm_neg] at h1
  have h4 : c * (‖κ₁‖ * ‖U x‖) ≤ ‖κ₀‖ * ‖P x‖ := le_trans (by gcongr; exact le_add_of_nonneg_left (norm_nonneg _)) h1
  have h5 : ‖κ₀‖ * ‖P x‖ ≤ c * ‖κ₁‖ / 2 * ‖U x‖ := by
    calc _ ≤ (‖κ₀‖ + 1) * (c * ‖κ₁‖ / (2 * (‖κ₀‖ + 1)) * ‖U x‖) := by gcongr; linarith
      _ = _ := by field_simp
  nlinarith [mul_pos (mul_pos hc hκ') hUx]

/-! ### Independence in the limit -/

theorem norm_triple_le (a b c : ℂ) : ‖a‖ ≤ ‖((a, b, c) : ℂ × ℂ × ℂ)‖ ∧ ‖b‖ ≤ ‖((a, b, c) : ℂ × ℂ × ℂ)‖ ∧ ‖c‖ ≤ ‖((a, b, c) : ℂ × ℂ × ℂ)‖ := by
  refine ⟨le_max_left _ _, ?_, ?_⟩
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- Multiples of vectors tending to `(1, 0, 0)`, `(1, x, y)`, `(1, −x, y)`. -/
theorem baseIndep_of_tendsto {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) {p₀ u₀ v₀ : α → ℂ × ℂ × ℂ} (hp : Tendsto p₀ l (𝓝 (1, 0, 0)))
    (hu : Tendsto u₀ l (𝓝 (1, x, y))) (hv : Tendsto v₀ l (𝓝 (1, -x, y))) {gp gu gv : α → ℂ} (eP : ∀ t, P t = gp t • p₀ t) (eU : ∀ t, U t = gu t • u₀ t)
    (eV : ∀ t, V t = gv t • v₀ t) : BaseIndep l P U V := by
  have hx' := norm_pos_iff.2 hx
  have hy' := norm_pos_iff.2 hy
  set K := 1 + 2 * ‖y‖⁻¹ + ‖x‖⁻¹ with hK
  have hK0 : 0 < K := by positivity
  set M := 1 + ‖x‖ + ‖y‖ + 1 with hM
  have hM0 : 0 < M := by positivity
  -- the limit vectors
  have hlim : ∀ a b d : ℂ, ‖a‖ + ‖b‖ + ‖d‖ ≤ K * ‖a • ((1, 0, 0) : ℂ × ℂ × ℂ) + b • ((1, x, y) : ℂ × ℂ × ℂ) + d • ((1, -x, y) : ℂ × ℂ × ℂ)‖ := fun a b d => by
    have e : a • ((1, 0, 0) : ℂ × ℂ × ℂ) + b • ((1, x, y) : ℂ × ℂ × ℂ) + d • ((1, -x, y) : ℂ × ℂ × ℂ) = (a + b + d, x * (b - d), y * (b + d)) := by
      ext <;> simp <;> ring
    rw [e]
    obtain ⟨n1, n2, n3⟩ := norm_triple_le (a + b + d) (x * (b - d)) (y * (b + d))
    set N := ‖((a + b + d, x * (b - d), y * (b + d)) : ℂ × ℂ × ℂ)‖
    rw [norm_mul] at n2 n3
    have m2 : ‖b - d‖ ≤ ‖x‖⁻¹ * N := by rw [← div_eq_inv_mul, le_div_iff₀ hx']; linarith
    have m3 : ‖b + d‖ ≤ ‖y‖⁻¹ * N := by rw [← div_eq_inv_mul, le_div_iff₀ hy']; linarith
    have ha : ‖a‖ ≤ N + ‖b + d‖ := by
      calc ‖a‖ = ‖(a + b + d) - (b + d)‖ := by congr 1; ring
        _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
    have hb : ‖b‖ ≤ (‖b + d‖ + ‖b - d‖) / 2 := by
      calc ‖b‖ = ‖((b + d) + (b - d)) / 2‖ := by congr 1; ring
        _ ≤ _ := by rw [norm_div, Complex.norm_ofNat]; gcongr; exact norm_add_le _ _
    have hd : ‖d‖ ≤ (‖b + d‖ + ‖b - d‖) / 2 := by
      calc ‖d‖ = ‖((b + d) - (b - d)) / 2‖ := by congr 1; ring
        _ ≤ _ := by rw [norm_div, Complex.norm_ofNat]; gcongr; exact norm_sub_le _ _
    rw [hK]; linarith
  have hε : (0 : ℝ) < min (1 / (2 * K)) 1 := by positivity
  refine ⟨1 / (2 * K * M), by positivity, ?_⟩
  filter_upwards [(Metric.tendsto_nhds.1 hp) _ hε, (Metric.tendsto_nhds.1 hu) _ hε, (Metric.tendsto_nhds.1 hv) _ hε] with t h1 h2 h3 a b d
  rw [dist_eq_norm] at h1 h2 h3
  rw [eP, eU, eV, smul_smul, smul_smul, smul_smul]
  set a' := a * gp t
  set b' := b * gu t
  set d' := d * gv t
  have e1 := h1.le.trans (min_le_left _ _)
  have e2 := h2.le.trans (min_le_left _ _)
  have e3 := h3.le.trans (min_le_left _ _)
  have f1 := h1.le.trans (min_le_right _ _)
  have f2 := h2.le.trans (min_le_right _ _)
  have f3 := h3.le.trans (min_le_right _ _)
  have nle : ∀ (q q₀ : ℂ × ℂ × ℂ) (r : ℝ), ‖q - q₀‖ ≤ 1 → ‖q₀‖ ≤ r → ‖q‖ ≤ r + 1 := fun q q₀ r h h' => by
    calc ‖q‖ = ‖(q - q₀) + q₀‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have q1 : ‖((1, 0, 0) : ℂ × ℂ × ℂ)‖ ≤ 1 + ‖x‖ + ‖y‖ := by
    refine max_le ?_ (max_le ?_ ?_) <;> simp <;> linarith
  have q2 : ‖((1, x, y) : ℂ × ℂ × ℂ)‖ ≤ 1 + ‖x‖ + ‖y‖ := by
    refine max_le ?_ (max_le ?_ ?_) <;> simp <;> linarith
  have q3 : ‖((1, -x, y) : ℂ × ℂ × ℂ)‖ ≤ 1 + ‖x‖ + ‖y‖ := by
    refine max_le ?_ (max_le ?_ ?_) <;> simp <;> linarith
  have g1 := nle _ _ _ f1 q1
  have g2 := nle _ _ _ f2 q2
  have g3 := nle _ _ _ f3 q3
  set X := a' • p₀ t + b' • u₀ t + d' • v₀ t
  set s := ‖a'‖ + ‖b'‖ + ‖d'‖
  have hdiff : ‖a' • ((1, 0, 0) : ℂ × ℂ × ℂ) + b' • ((1, x, y) : ℂ × ℂ × ℂ) + d' • ((1, -x, y) : ℂ × ℂ × ℂ)‖ ≤ ‖X‖ + 1 / (2 * K) * s := by
    have e : a' • ((1, 0, 0) : ℂ × ℂ × ℂ) + b' • ((1, x, y) : ℂ × ℂ × ℂ) + d' • ((1, -x, y) : ℂ × ℂ × ℂ) =
        X - (a' • (p₀ t - (1, 0, 0)) + b' • (u₀ t - (1, x, y)) + d' • (v₀ t - (1, -x, y))) := by simp only [X]; module
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    refine (norm_add₃_le).trans ?_
    rw [norm_smul, norm_smul, norm_smul]
    calc _ ≤ ‖a'‖ * (1 / (2 * K)) + ‖b'‖ * (1 / (2 * K)) + ‖d'‖ * (1 / (2 * K)) := by gcongr
      _ = _ := by ring
  have h4 : s ≤ 2 * K * ‖X‖ := by
    have h5 := (hlim a' b' d').trans (mul_le_mul_of_nonneg_left hdiff hK0.le)
    have h6 : K * (‖X‖ + 1 / (2 * K) * s) = K * ‖X‖ + s / 2 := by field_simp
    rw [h6] at h5; linarith
  have h7 : ‖a' • p₀ t‖ + ‖b' • u₀ t‖ + ‖d' • v₀ t‖ ≤ M * s := by
    rw [norm_smul, norm_smul, norm_smul]
    calc _ ≤ ‖a'‖ * M + ‖b'‖ * M + ‖d'‖ * M := by gcongr
      _ = _ := by ring
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  calc _ ≤ M * s := h7
    _ ≤ M * (2 * K * ‖X‖) := by gcongr
    _ = _ := by ring

/-! ### The triples of `K_ν` and `𝐊_ν` -/

theorem tendsto_exp_neg_sectorInf (a b : ℝ) : Tendsto (fun w : ℂ => cexp (-w)) (sectorInf a b) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hre : Tendsto re (sectorInf a b) atTop := tendsto_comap.mono_left inf_le_left
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp hre).congr fun w => ?_
  simp [Complex.norm_exp]

theorem surfD_surfD_eq {f g : ℂ → ℂ} {w : ℂ} (hf : Differentiable ℂ f) (h : deriv (deriv f) w = g w) :
    surfD (surfD f) w = cexp (-w) ^ 2 * g w - cexp (-w) * surfD f w := by
  have h1 : HasDerivAt (surfD f) (-cexp (-w) * deriv f w + cexp (-w) * deriv (deriv f) w) w := by
    have h2 : HasDerivAt (fun w : ℂ => cexp (-w)) (-cexp (-w)) w := by
      refine ((hasDerivAt_neg w).cexp).congr_deriv ?_
      ring
    exact h2.mul (hf.deriv w).hasDerivAt
  rw [surfD, h1.deriv, h, surfD]; ring

theorem exp_neg_sq_mul (w : ℂ) : cexp (-w) ^ 2 * cexp w ^ 2 = 1 := by
  rw [← mul_pow, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_pow]

/-- The triple of `K_ν` is a multiple of a vector that tends to `(1, −1, 1)`. -/
theorem jet3_besselKL (ν : ℂ) : ∃ k : ℂ → ℂ × ℂ × ℂ, (∀ w, jet3 (besselKL ν) w = besselKPre w • k w) ∧ Tendsto k (sectorInf (-π) π) (𝓝 (1, -1, 1)) := by
  obtain ⟨t1, t2⟩ := tendsto_besselKN_sectorInf ν
  have te := tendsto_exp_neg_sectorInf (-π) π
  refine ⟨fun w => (besselKN ν w, -hankDNorm1L ν (w + π / 2 * I),
    besselKN ν w + ν ^ 2 * cexp (-w) ^ 2 * besselKN ν w + cexp (-w) * hankDNorm1L ν (w + π / 2 * I)), fun w => ?_, ?_⟩
  · have h1 := jetI_besselKL ν w
    have h2 : surfD (besselKL ν) w = besselKPre w * -hankDNorm1L ν (w + π / 2 * I) := congrArg Prod.snd h1
    have h3 := (isSurfaceBessel_all ν).2.2.2 w (mem_univ w)
    have h4 := surfD_surfD_eq (g := fun w => (cexp w ^ 2 + ν ^ 2) * besselKL ν w) (differentiable_besselKL ν) (w := w) (by linear_combination h3)
    have h5 := besselKL_eq_KN ν w
    have h6 := exp_neg_sq_mul w
    refine Prod.ext h5 (Prod.ext h2 ?_)
    change surfD (surfD (besselKL ν)) w = _
    rw [h4, h2, h5]
    simp only [Prod.smul_snd, smul_eq_mul]
    linear_combination (besselKPre w * besselKN ν w) * h6
  · refine t1.prodMk_nhds ((t2.neg).prodMk_nhds ?_)
    have h := (t1.add (((te.pow 2).const_mul (ν ^ 2)).mul t1)).add (te.mul t2)
    simpa using h

/-- `(½z)^{ν−1}/(√πΓ(ν+½))`, `z = e^w`: the leading term of `𝐊_ν(z)`. -/
noncomputable def struveLeadL (ν w : ℂ) : ℂ := cexp ((ν - 1) * (w - Real.log 2)) / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2))

theorem struveLeadL_ne_zero {ν : ℂ} (hG : Gamma (ν + 1 / 2) ≠ 0) (w : ℂ) : struveLeadL ν w ≠ 0 :=
  div_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.pi_pos)) hG)

theorem struveKL_principal (ν : ℂ) {w : ℂ} (h : |w.im| < π) : struveKL ν w = struveK ν (cexp w) := by
  rw [abs_lt] at h
  have h1 := (struveL_log ν (Complex.exp_ne_zero w)).2.2.1
  rwa [Complex.log_exp h.1 h.2.le] at h1

/-- `d𝐊_ν/dz = 𝐊_{ν−1} − (ν/z)𝐊_ν`. -/
theorem surfD_struveKL (ν : ℂ) {w : ℂ} (h : |w.im| < π) : surfD (struveKL ν) w = struveKL (ν - 1) w - ν * cexp (-w) * struveKL ν w := by
  have hz : cexp w ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨by
    have h' := abs_lt.1 h
    rw [← Complex.log_im, Complex.log_exp h'.1 h'.2.le]; exact h'.2.ne, Complex.exp_ne_zero w⟩
  have hY : HasDerivAt (besselY ν) (besselY (ν - 1) (cexp w) - ν / cexp w * besselY ν (cexp w)) (cexp w) := by
    have h1 := hasDerivAt_cylinderC_sub 0 1 ν hz
    have e : ∀ μ : ℂ, cylinderC 0 1 μ = besselY μ := fun μ => funext fun z => by rw [cylinderC, zero_mul, zero_add, one_mul]
    rwa [e, e] at h1
  have hK : HasDerivAt (fun w => struveK ν (cexp w)) _ w := HasDerivAt.comp w ((hasDerivAt_struveH_sub ν hz).sub hY) (Complex.hasDerivAt_exp w)
  have hev : struveKL ν =ᶠ[𝓝 w] fun w => struveK ν (cexp w) := by
    filter_upwards [(isOpen_lt (by fun_prop : Continuous fun w : ℂ => |w.im|) continuous_const).mem_nhds h] with v hv
    exact struveKL_principal ν hv
  rw [surfD, hev.deriv_eq, hK.deriv, struveKL_principal _ h, struveKL_principal _ h, Complex.exp_neg, struveK, struveK]
  field_simp
  ring

/-- The triple of `𝐊_ν` is a multiple of a vector that tends to `(1, 0, 0)` for `|ph z| ≤ ½π`. -/
theorem jet3_struveKL {ν : ℂ} (hG : Gamma (ν + 1 / 2) ≠ 0) : ∃ k : ℂ → ℂ × ℂ × ℂ, (∀ w, jet3 (struveKL ν) w = struveLeadL ν w • k w) ∧
    Tendsto k (sectorInf (-(π / 2)) (π / 2)) (𝓝 (1, 0, 0)) := by
  have hπ := Real.pi_pos
  set S := sectorInf (-(π / 2)) (π / 2)
  have hre : Tendsto re S atTop := tendsto_comap.mono_left inf_le_left
  have him' : ∀ᶠ w : ℂ in S, -(π / 2) ≤ w.im ∧ w.im ≤ π / 2 := mem_inf_of_right (mem_principal_self _)
  have him : ∀ᶠ w : ℂ in S, |w.im| ≤ π / 2 := him'.mono fun w h => abs_le.2 h
  have te := tendsto_exp_neg_sectorInf (-(π / 2)) (π / 2)
  have hg0 := struveLeadL_ne_zero hG
  have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hπ)
  have hππ : (√π : ℂ) * √π = π := by exact_mod_cast Real.mul_self_sqrt hπ.le
  have hG2 : Gamma (1 / 2 : ℂ) = √π := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal, Real.Gamma_one_half_eq]
  -- powers against the leading term
  have hpow : ∃ D : ℝ, 0 ≤ D ∧ ∀ w : ℂ, |w.im| ≤ π / 2 → ‖cexp w ^ (ν - 1)‖ = D * ‖struveLeadL ν w‖ := by
    refine ⟨‖(1 / 2 : ℂ) ^ (ν - 1)‖⁻¹ * ‖((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)‖, by positivity, fun w hw => ?_⟩
    have hw' := abs_le.1 hw
    have h1 := half_cpow_eq_exp (ν - 1) (Complex.exp_ne_zero w)
    rw [Complex.log_exp (by linarith) (by linarith), half_mul_cpow_split] at h1
    have h2 : (1 / 2 : ℂ) ^ (ν - 1) ≠ 0 := cpow_ne_zero_of_ne_zero (by norm_num) _
    rw [struveLeadL, ← h1, norm_div, norm_mul ((1 / 2 : ℂ) ^ (ν - 1))]
    have h3 := norm_pos_iff.2 h2
    have h4 := norm_pos_iff.2 (mul_ne_zero hsπ hG)
    generalize ‖((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)‖ = G' at *
    field_simp
  obtain ⟨D, hD, hDw⟩ := hpow
  have hzn : ∀ (w : ℂ) (n : ℕ), |w.im| ≤ π / 2 → ‖cexp w ^ (ν - 1 - n)‖ = D * ‖struveLeadL ν w‖ * ‖cexp (-w)‖ ^ n := fun w n hw => by
    rw [cpow_sub _ _ (Complex.exp_ne_zero w), cpow_natCast, norm_div, hDw w hw, norm_pow, Complex.exp_neg, norm_inv, inv_pow, div_eq_mul_inv]
  -- `𝐊_ν/T → 1`
  obtain ⟨C₁, R₁, hC₁, -, h₁⟩ := dlmf_11_6_1 ν (show 0 < π / 2 by positivity) 1
  obtain ⟨C₀, R₀, hC₀, -, h₀⟩ := dlmf_11_6_1 (ν - 1) (show 0 < π / 2 by positivity) 0
  have hlarge : ∀ R : ℝ, ∀ᶠ w : ℂ in S, R ≤ ‖cexp w‖ := fun R => by
    filter_upwards [hre.eventually_ge_atTop (Real.log (max R 1))] with w hw
    rw [Complex.norm_exp]
    calc R ≤ max R 1 := le_max_left _ _
      _ = Real.exp (Real.log (max R 1)) := (Real.exp_log (by positivity)).symm
      _ ≤ _ := Real.exp_le_exp.2 hw
  have harg : ∀ w : ℂ, |w.im| ≤ π / 2 → |arg (cexp w)| ≤ π - π / 2 := fun w hw => by
    have h := abs_le.1 hw
    rw [← Complex.log_im, Complex.log_exp (by linarith) (by linarith)]; linarith
  have hT0 : ∀ w : ℂ, |w.im| ≤ π / 2 → struveKTerm ν 0 (cexp w) = struveLeadL ν w := fun w hw => by
    have h := abs_le.1 hw
    rw [struveKTerm, struveLeadL]
    simp only [Nat.cast_zero, zero_add, mul_zero, sub_zero]
    rw [half_cpow_eq_exp _ (Complex.exp_ne_zero w), Complex.log_exp (by linarith) (by linarith), hG2, ← hππ]
    field_simp
  have ten := te.norm
  rw [norm_zero] at ten
  have k1 : Tendsto (fun w => struveKL ν w / struveLeadL ν w) S (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (by simpa using (ten.pow 2).const_mul (C₁ * D))
    filter_upwards [him, hlarge R₁] with w hw h2
    have h3 := h₁ (cexp w) (harg w hw) h2
    rw [Finset.sum_range_one, hT0 w hw, ← struveKL_principal ν (by linarith),
      show ν - 2 * ((1 : ℕ) : ℂ) - 1 = ν - 1 - ((2 : ℕ) : ℂ) by push_cast; ring, hzn w 2 hw] at h3
    rw [div_sub_one (hg0 w), norm_div, div_le_iff₀ (norm_pos_iff.2 (hg0 w))]
    calc _ ≤ _ := h3
      _ = _ := by ring
  have k2 : Tendsto (fun w => surfD (struveKL ν) w / struveLeadL ν w) S (𝓝 0) := by
    have k3 : Tendsto (fun w => struveKL (ν - 1) w / struveLeadL ν w) S (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using ten.const_mul (C₀ * D) : Tendsto (fun w : ℂ => C₀ * D * ‖cexp (-w)‖) S (𝓝 0))
      filter_upwards [him, hlarge R₀] with w hw h2
      have h3 := h₀ (cexp w) (harg w hw) h2
      rw [Finset.range_zero, Finset.sum_empty, sub_zero, ← struveKL_principal (ν - 1) (by linarith),
        show ν - 1 - 2 * ((0 : ℕ) : ℂ) - 1 = ν - 1 - ((1 : ℕ) : ℂ) by push_cast; ring, hzn w 1 hw, pow_one] at h3
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (hg0 w))]
      calc _ ≤ _ := h3
        _ = _ := by ring
    have k4 := k3.sub ((te.const_mul ν).mul k1)
    rw [mul_zero, zero_mul, sub_zero] at k4
    refine k4.congr' ?_
    filter_upwards [him] with w hw
    rw [surfD_struveKL ν (by linarith)]; ring
  refine ⟨fun w => (struveKL ν w / struveLeadL ν w, surfD (struveKL ν) w / struveLeadL ν w, surfD (surfD (struveKL ν)) w / struveLeadL ν w), fun w => ?_, ?_⟩
  · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [jet3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> rw [mul_div_cancel₀ _ (hg0 w)]
  · refine k1.prodMk_nhds (k2.prodMk_nhds ?_)
    have k5 := ((k1.const_sub 1).add (((te.pow 2).const_mul (ν ^ 2)).mul k1)).sub (te.mul k2)
    rw [sub_self, zero_pow two_ne_zero, mul_zero, zero_mul, mul_zero, add_zero, sub_zero] at k5
    refine k5.congr fun w => ?_
    have h3 := (isSurfaceStruve_all ν).1.2.2 w (mem_univ w)
    have h4 := surfD_surfD_eq (g := fun w => struveRhsL ν w - (cexp w ^ 2 - ν ^ 2) * struveKL ν w) (differentiable_struveL ν).2.2.1 (w := w) (by linear_combination h3)
    have h6 := exp_neg_sq_mul w
    have h7 : cexp (-w) ^ 2 * struveRhsL ν w = struveLeadL ν w := by
      have h8 : cexp ((ν + 1) * (w - Real.log 2)) = cexp ((ν - 1) * (w - Real.log 2)) * (cexp w ^ 2 / 4) := by
        have h9 : cexp ((Real.log 2 : ℝ) : ℂ) = 2 := by rw [← ofReal_exp, Real.exp_log two_pos]; norm_num
        rw [show (ν + 1) * (w - Real.log 2) = (ν - 1) * (w - Real.log 2) + (w - Real.log 2) + (w - Real.log 2) by ring, Complex.exp_add, Complex.exp_add,
          Complex.exp_sub, h9]; ring
      rw [struveRhsL, h8, struveLeadL]
      linear_combination (cexp ((ν - 1) * (w - Real.log 2)) / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2))) * h6
    rw [h4]
    field_simp [hg0 w]
    linear_combination (-1 : ℂ) * h7 + struveKL ν w * h6

theorem tendsto_shift_sectorInf {a b a' b' r : ℝ} (h1 : a' ≤ a + r) (h2 : b + r ≤ b') : Tendsto (fun w : ℂ => w + r * I) (sectorInf a b) (sectorInf a' b') := by
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
  · exact (tendsto_comap.mono_left inf_le_left : Tendsto re (sectorInf a b) atTop).congr fun w => by simp
  · have him : ∀ᶠ w : ℂ in sectorInf a b, a ≤ w.im ∧ w.im ≤ b := mem_inf_of_right (mem_principal_self _)
    filter_upwards [him] with w hw
    simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    constructor <;> linarith [hw.1, hw.2]

/-- The basis `𝐊_ν(ze^{iρ})`, `K_ν(ze^{ir})`, `K_ν(ze^{i(r+σπ)})` in a sector. -/
theorem baseIndep_KKK {ν : ℂ} (hG : Gamma (ν + 1 / 2) ≠ 0) {a b ρ r σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h1 : -(π / 2) ≤ a + ρ) (h2 : b + ρ ≤ π / 2)
    (h3 : -π ≤ a + r) (h4 : b + r ≤ π) (h5 : -π ≤ a + (r + σ * π)) (h6 : b + (r + σ * π) ≤ π) :
    BaseIndep (sectorInf a b) (jet3 fun w => struveKL ν (w + ρ * I)) (jet3 fun w => besselKL ν (w + r * I))
      (jet3 fun w => besselKL ν (w + ((r + σ * π : ℝ) : ℂ) * I)) := by
  obtain ⟨kP, eP, tP⟩ := jet3_struveKL hG
  obtain ⟨kU, eU, tU⟩ := jet3_besselKL ν
  have hx := Complex.exp_ne_zero (r * I)
  have hE : cexp (((r + σ * π : ℝ) : ℂ) * I) = -cexp (r * I) := by
    have h : cexp (((σ * π : ℝ) : ℂ) * I) = -1 := by
      rcases hσ with rfl | rfl
      · push_cast; rw [one_mul, Complex.exp_pi_mul_I]
      · push_cast; rw [neg_one_mul, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [show ((r + σ * π : ℝ) : ℂ) * I = r * I + ((σ * π : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_add, h]; ring
  have scale : ∀ s : ℂ, Tendsto (fun q : ℂ × ℂ × ℂ => ((q.1, s * q.2.1, s ^ 2 * q.2.2) : ℂ × ℂ × ℂ)) (𝓝 (1, 0, 0)) (𝓝 (1, 0, 0)) := fun s => by
    have h : Continuous fun q : ℂ × ℂ × ℂ => ((q.1, s * q.2.1, s ^ 2 * q.2.2) : ℂ × ℂ × ℂ) := by fun_prop
    simpa using h.tendsto (1, 0, 0)
  have scale' : ∀ s : ℂ, Tendsto (fun q : ℂ × ℂ × ℂ => ((q.1, s * q.2.1, s ^ 2 * q.2.2) : ℂ × ℂ × ℂ)) (𝓝 (1, -1, 1)) (𝓝 (1, -s, s ^ 2)) := fun s => by
    have h : Continuous fun q : ℂ × ℂ × ℂ => ((q.1, s * q.2.1, s ^ 2 * q.2.2) : ℂ × ℂ × ℂ) := by fun_prop
    simpa using h.tendsto (1, -1, 1)
  have sh : ∀ (f : ℂ → ℂ) (g : ℂ → ℂ) (k : ℂ → ℂ × ℂ × ℂ), (∀ w, jet3 f w = g w • k w) → ∀ s w : ℂ,
      jet3 (fun w => f (w + s)) w = g (w + s) • (((k (w + s)).1, cexp s * (k (w + s)).2.1, cexp s ^ 2 * (k (w + s)).2.2) : ℂ × ℂ × ℂ) := fun f g k h s w => by
    have h' := h (w + s)
    have q1 : f (w + s) = g (w + s) * (k (w + s)).1 := congrArg Prod.fst h'
    have q2 : surfD f (w + s) = g (w + s) * (k (w + s)).2.1 := congrArg (fun q => q.2.1) h'
    have q3 : surfD (surfD f) (w + s) = g (w + s) * (k (w + s)).2.2 := congrArg (fun q => q.2.2) h'
    rw [jet3_shift, q1, q2, q3]
    ext <;> simp <;> ring
  have tV := (scale' (cexp (((r + σ * π : ℝ) : ℂ) * I))).comp (tU.comp (tendsto_shift_sectorInf h5 h6))
  rw [hE, neg_neg, neg_sq] at tV
  refine baseIndep_of_tendsto (x := -cexp (r * I)) (y := cexp (r * I) ^ 2) (neg_ne_zero.2 hx) (pow_ne_zero _ hx)
    ((scale (cexp (ρ * I))).comp (tP.comp (tendsto_shift_sectorInf h1 h2))) ((scale' (cexp (r * I))).comp (tU.comp (tendsto_shift_sectorInf h3 h4)))
    (v₀ := fun w => ((kU (w + ((r + σ * π : ℝ) : ℂ) * I)).1, -cexp (r * I) * (kU (w + ((r + σ * π : ℝ) : ℂ) * I)).2.1,
      cexp (r * I) ^ 2 * (kU (w + ((r + σ * π : ℝ) : ℂ) * I)).2.2)) (by rw [neg_neg]; exact tV)
    (gp := fun w => struveLeadL ν (w + ρ * I)) (gu := fun w => besselKPre (w + r * I)) (gv := fun w => besselKPre (w + ((r + σ * π : ℝ) : ℂ) * I))
    (fun w => sh _ _ _ eP _ w) (fun w => sh _ _ _ eU _ w) fun w => ?_
  have h := sh _ _ _ eU (((r + σ * π : ℝ) : ℂ) * I) w
  rw [hE, neg_sq] at h; exact h

/-! ### Sizes -/

theorem norm_struveLeadL (ν w : ℂ) : ‖struveLeadL ν w‖ =
    Real.exp ((ν.re - 1) * (w.re - Real.log 2) - ν.im * w.im) / ‖((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)‖ := by
  rw [struveLeadL, norm_div, Complex.norm_exp]
  congr 2
  rw [mul_re]
  simp only [sub_re, sub_im, one_re, one_im, ofReal_re, ofReal_im, sub_zero]

theorem jet3_shift_norm {f g : ℂ → ℂ} {k : ℂ → ℂ × ℂ × ℂ} (h : ∀ w, jet3 f w = g w • k w) (r : ℝ) (w : ℂ) :
    ‖jet3 (fun w => f (w + r * I)) w‖ = ‖g (w + r * I)‖ * ‖k (w + r * I)‖ := by
  rw [← norm_smul, ← h, jet3_shift]
  have h1 := norm_exp_ofReal_mul_I r
  simp only [jet3, Prod.norm_def, norm_mul, norm_pow, h1, one_pow, one_mul]

/-- `K_ν(ze^{ir}) = O(𝐊_ν(ze^{iρ}))`: for `ℜν ≥ ½` when `|ph z + r| ≤ ½π`, for every `ν` when `|ph z + r| ≤ ½π − δ`. -/
theorem exists_jet3_K_le {ν : ℂ} (hG : Gamma (ν + 1 / 2) ≠ 0) {a b ρ r δ : ℝ} (h1 : -(π / 2) ≤ a + ρ) (h2 : b + ρ ≤ π / 2) (hδ : 0 ≤ δ)
    (h3 : -(π / 2) + δ ≤ a + r) (h4 : b + r ≤ π / 2 - δ) (hc : 1 / 2 ≤ ν.re ∨ 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ w in sectorInf a b, ‖jet3 (fun w => besselKL ν (w + r * I)) w‖ ≤ C * ‖jet3 (fun w => struveKL ν (w + ρ * I)) w‖ := by
  have hπ := Real.pi_pos
  obtain ⟨kP, eP, tP⟩ := jet3_struveKL hG
  obtain ⟨kU, eU, tU⟩ := jet3_besselKL ν
  have nU := (tU.comp (tendsto_shift_sectorInf (a := a) (b := b) (r := r) (by linarith) (by linarith))).norm
  have nP := (tP.comp (tendsto_shift_sectorInf (a := a) (b := b) (r := ρ) h1 h2)).norm
  have m1 : ‖((1, -1, 1) : ℂ × ℂ × ℂ)‖ = 1 := by simp [Prod.norm_def]
  have m2 : ‖((1, 0, 0) : ℂ × ℂ × ℂ)‖ = 1 := by simp [Prod.norm_def]
  rw [m1] at nU
  rw [m2] at nP
  have hre : Tendsto re (sectorInf a b) atTop := tendsto_comap.mono_left inf_le_left
  have him : ∀ᶠ w : ℂ in sectorInf a b, a ≤ w.im ∧ w.im ≤ b := mem_inf_of_right (mem_principal_self _)
  -- the exponential factor
  obtain ⟨C₁, hC₁, h₁⟩ : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ w : ℂ, 0 ≤ w.re → a ≤ w.im ∧ w.im ≤ b →
      Real.exp (-(cexp (w + r * I)).re) ≤ C₁ * Real.exp ((ν.re - 1 / 2) * w.re) := by
    have hexp : ∀ w : ℂ, (cexp (w + r * I)).re = Real.exp w.re * Real.cos (w.im + r) := fun w => by rw [Complex.exp_re]; simp
    rcases hc with hc | hc
    · refine ⟨1, zero_le_one, fun w hw hi => ?_⟩
      have h5 : 0 ≤ (cexp (w + r * I)).re := by
        rw [hexp]; exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hi.1], by linarith [hi.2]⟩)
      rw [one_mul]
      exact Real.exp_le_exp.2 ((neg_nonpos.2 h5).trans (mul_nonneg (by linarith) hw))
    · by_cases hδ2 : π / 2 < δ
      · exact ⟨0, le_rfl, fun w _ hi => absurd (hi.1.trans hi.2) (by linarith)⟩
      push Not at hδ2
      have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hc (by linarith)
      obtain ⟨C, hC, h⟩ := exists_exp_neg_le_rpow hs (ν.re - 1 / 2)
      refine ⟨C, hC, fun w hw hi => ?_⟩
      have h5 : Real.sin δ ≤ Real.cos (w.im + r) := by
        rw [← Real.cos_pi_div_two_sub, ← Real.cos_abs (w.im + r)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (abs_le.2 ⟨by linarith [hi.1], by linarith [hi.2]⟩)
      have h6 := h (Real.exp w.re) (Real.one_le_exp hw)
      rw [← Real.exp_mul, mul_comm w.re] at h6
      refine le_trans (Real.exp_le_exp.2 ?_) h6
      rw [hexp]
      have := mul_le_mul_of_nonneg_left h5 (Real.exp_pos w.re).le
      linarith
  set G := ‖((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)‖
  have hG0 : 0 < G := norm_pos_iff.2 (mul_ne_zero (ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hπ)) hG)
  set E := Real.exp ((ν.re - 1) * Real.log 2 + |ν.im| * (π / 2))
  refine ⟨4 * (√(π / 2) * C₁ * (E * G)), by positivity, ?_⟩
  filter_upwards [nU.eventually_le_const (show (1 : ℝ) < 2 by norm_num), nP.eventually_const_le (show (1 / 2 : ℝ) < 1 by norm_num), him,
    hre.eventually_ge_atTop 0] with w hU hP hi hw
  simp only [Function.comp] at hU hP
  rw [jet3_shift_norm eU, jet3_shift_norm eP, norm_besselKPre, norm_struveLeadL]
  have e1 : (w + r * I).re = w.re := by simp
  have e2 : (w + ρ * I).re = w.re := by simp
  have e3 : (w + ρ * I).im = w.im + ρ := by simp
  rw [e1, e2, e3]
  have h7 : ν.im * (w.im + ρ) ≤ |ν.im| * (π / 2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [hi.1], by linarith [hi.2]⟩) (abs_nonneg _)
  -- the leading term from below
  have h8 : Real.exp ((ν.re - 1) * w.re) ≤ E * Real.exp ((ν.re - 1) * (w.re - Real.log 2) - ν.im * (w.im + ρ)) := by
    simp only [E]; rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  set T := Real.exp ((ν.re - 1) * (w.re - Real.log 2) - ν.im * (w.im + ρ))
  have hT : 0 < T := Real.exp_pos _
  have h9 : Real.exp (-(w.re / 2)) * Real.exp ((ν.re - 1 / 2) * w.re) = Real.exp ((ν.re - 1) * w.re) := by rw [← Real.exp_add]; congr 1; ring
  calc _ ≤ √(π / 2) * Real.exp (-(w.re / 2)) * (C₁ * Real.exp ((ν.re - 1 / 2) * w.re)) * 2 := by gcongr; exact h₁ w hw hi
    _ = √(π / 2) * C₁ * Real.exp ((ν.re - 1) * w.re) * 2 := by rw [← h9]; ring
    _ ≤ √(π / 2) * C₁ * (E * T) * 2 := by gcongr
    _ = 4 * (√(π / 2) * C₁ * (E * G)) * (T / G * (1 / 2)) := by field_simp; ring
    _ ≤ _ := by gcongr

/-- On a ray `ph z + r = ±½π`: `𝐊_ν(ze^{iρ})` is much smaller than `K_ν(ze^{ir})` when `ℜν < ½`. -/
theorem jet3_P_small {ν : ℂ} (hG : Gamma (ν + 1 / 2) ≠ 0) (hν : ν.re < 1 / 2) {a ρ r : ℝ} (h1 : -(π / 2) ≤ a + ρ) (h2 : a + ρ ≤ π / 2) (hr : a + r = π / 2) :
    (∀ ε > 0, ∀ᶠ w in sectorInf a a, ‖jet3 (fun w => struveKL ν (w + ρ * I)) w‖ ≤ ε * ‖jet3 (fun w => besselKL ν (w + r * I)) w‖) ∧
      ∀ᶠ w in sectorInf a a, jet3 (fun w => besselKL ν (w + r * I)) w ≠ 0 := by
  have hπ := Real.pi_pos
  obtain ⟨kP, eP, tP⟩ := jet3_struveKL hG
  obtain ⟨kU, eU, tU⟩ := jet3_besselKL ν
  have nU := (tU.comp (tendsto_shift_sectorInf (a := a) (b := a) (r := r) (by linarith) (by linarith))).norm
  have nP := (tP.comp (tendsto_shift_sectorInf (a := a) (b := a) (r := ρ) h1 h2)).norm
  have m1 : ‖((1, -1, 1) : ℂ × ℂ × ℂ)‖ = 1 := by simp [Prod.norm_def]
  have m2 : ‖((1, 0, 0) : ℂ × ℂ × ℂ)‖ = 1 := by simp [Prod.norm_def]
  rw [m1] at nU
  rw [m2] at nP
  have hre : Tendsto re (sectorInf a a) atTop := tendsto_comap.mono_left inf_le_left
  have him : ∀ᶠ w : ℂ in sectorInf a a, a ≤ w.im ∧ w.im ≤ a := mem_inf_of_right (mem_principal_self _)
  set G := ‖((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)‖
  have hG0 : 0 < G := norm_pos_iff.2 (mul_ne_zero (ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hπ)) hG)
  have hpre : ∀ w : ℂ, w.im = a → ‖besselKPre (w + r * I)‖ = √(π / 2) * Real.exp (-(w.re / 2)) := fun w hw => by
    have e : (cexp (w + r * I)).re = 0 := by
      rw [Complex.exp_re, show (w + r * I).im = π / 2 by simp [hw, hr], Real.cos_pi_div_two, mul_zero]
    rw [norm_besselKPre, e, neg_zero, Real.exp_zero, mul_one]; simp
  constructor
  · intro ε hε
    have hlim : Tendsto (fun w : ℂ => 4 * (Real.exp (-((ν.re - 1) * Real.log 2) - ν.im * (a + ρ)) / (√(π / 2) * G)) * Real.exp ((ν.re - 1 / 2) * w.re))
        (sectorInf a a) (𝓝 0) := by
      have h3 : Tendsto (fun w : ℂ => (ν.re - 1 / 2) * w.re) (sectorInf a a) atBot := hre.const_mul_atTop_of_neg (by linarith)
      simpa using (Real.tendsto_exp_atBot.comp h3).const_mul (4 * (Real.exp (-((ν.re - 1) * Real.log 2) - ν.im * (a + ρ)) / (√(π / 2) * G)))
    filter_upwards [nU.eventually_const_le (show (1 / 2 : ℝ) < 1 by norm_num), nP.eventually_le_const (show (1 : ℝ) < 2 by norm_num), him,
      hlim.eventually_le_const hε] with w hU hP hi hw
    simp only [Function.comp] at hU hP
    have hia : w.im = a := le_antisymm hi.2 hi.1
    rw [jet3_shift_norm eU, jet3_shift_norm eP, hpre w hia, norm_struveLeadL]
    rw [show (w + ρ * I).re = w.re by simp, show (w + ρ * I).im = a + ρ by simp [hia]]
    have e1 : Real.exp ((ν.re - 1) * (w.re - Real.log 2) - ν.im * (a + ρ)) =
        Real.exp (-((ν.re - 1) * Real.log 2) - ν.im * (a + ρ)) * Real.exp ((ν.re - 1 / 2) * w.re) * Real.exp (-(w.re / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [e1]
    set c := Real.exp (-((ν.re - 1) * Real.log 2) - ν.im * (a + ρ))
    set q := Real.exp ((ν.re - 1 / 2) * w.re)
    set s := Real.exp (-(w.re / 2))
    calc _ ≤ c * q * s / G * 2 := by gcongr
      _ = 4 * (c / (√(π / 2) * G)) * q * (√(π / 2) * s * (1 / 2)) := by field_simp; norm_num
      _ ≤ ε * (√(π / 2) * s * ‖kU (w + r * I)‖) := by gcongr
  · filter_upwards [nU.eventually_const_le (show (1 / 2 : ℝ) < 1 by norm_num), him] with w hU hi h0
    simp only [Function.comp] at hU
    have h3 := jet3_shift_norm eU r w
    rw [h0, norm_zero, hpre w (le_antisymm hi.2 hi.1)] at h3
    have : 0 < √(π / 2) * Real.exp (-(w.re / 2)) * ‖kU (w + r * I)‖ := by positivity
    linarith

/-! ### Connection formulas -/

theorem hankelL_eq_K (ν w : ℂ) : hankelH1L ν w = (π * I / 2)⁻¹ * cexp (-(ν * π * I / 2)) * besselKL ν (w - π / 2 * I) ∧
    hankelH2L ν w = -((π * I / 2)⁻¹ * cexp (ν * π * I / 2)) * besselKL ν (w + π / 2 * I) := by
  have hc : (π * I / 2 : ℂ) ≠ 0 := div_ne_zero (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero) two_ne_zero
  obtain ⟨h1, h2⟩ := besselKL_half_shift ν w
  constructor
  · rw [mul_assoc, h1, inv_mul_cancel_left₀ hc]
  · rw [neg_mul, mul_assoc, h2]; field_simp

/-- `𝐊_ν(z) = −e^{νπi}𝐊_ν(ze^{−πi}) + (4/π)cos(νπ)e^{½νπi}K_ν(ze^{−½πi})`. -/
theorem struveKL_connection (ν w : ℂ) : struveKL ν w =
    -cexp (ν * π * I) * struveKL ν (w - π * I) + 4 / π * cos (ν * π) * cexp (ν * π * I / 2) * besselKL ν (w - π / 2 * I) := by
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hH := (dlmf_11_4_16 ν (w - π * I) 1).1
  rw [show w - π * I + ((1 : ℤ) : ℂ) * π * I = w by push_cast; ring, show ((1 : ℤ) : ℂ) * π * I * (ν + 1) = ν * π * I + π * I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I] at hH
  obtain ⟨a1, a2⟩ := hankelL_eq_K ν w
  obtain ⟨b1, b2⟩ := hankelL_eq_K ν (w - π * I)
  have k := besselKL_two_sides ν (w - π / 2 * I)
  rw [show w - π / 2 * I + π * I = w + π / 2 * I by ring, show w - π / 2 * I - π * I = w - π * I - π / 2 * I by ring] at k
  rw [show w - π * I + π / 2 * I = w - π / 2 * I by ring] at b2
  have hc : 2 * cos (ν * π) = cexp (ν * π * I / 2) ^ 2 + cexp (-(ν * π * I / 2)) ^ 2 := by
    rw [Complex.two_cos, sq, sq, ← Complex.exp_add, ← Complex.exp_add]; congr 2 <;> ring
  have he : cexp (ν * π * I) = cexp (ν * π * I / 2) ^ 2 := by rw [sq, ← Complex.exp_add]; congr 1; ring
  have h1 : cexp (ν * π * I / 2) * cexp (-(ν * π * I / 2)) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hcos : cos (ν * π) = (cexp (ν * π * I / 2) ^ 2 + cexp (-(ν * π * I / 2)) ^ 2) / 2 := by rw [← hc]; ring
  have hi : (π * I / 2 : ℂ)⁻¹ = -(2 / π) * I := by
    rw [inv_eq_of_mul_eq_one_right]; field_simp; linear_combination -I_sq
  -- `Y = (H⁽¹⁾ − H⁽²⁾)/(2i)`
  have y1 : ∀ w, besselYL ν w = -(I / 2) * (hankelH1L ν w - hankelH2L ν w) := fun w => by
    rw [hankelH1L, hankelH2L]; linear_combination (besselYL ν w) * I_sq
  rw [struveKL, struveKL, hH, y1 w, y1 (w - π * I), a1, a2, b1, b2, k, hc, hcos, hi, he]
  generalize besselKL ν (w - π / 2 * I) = K0
  generalize besselKL ν (w - π * I - π / 2 * I) = K1
  generalize struveHL ν (w - π * I) = H0
  generalize cexp (ν * π * I / 2) = e at *
  generalize cexp (-(ν * π * I / 2)) = e' at *
  have h2 : e ^ 2 * e' = e := by rw [sq, mul_assoc, h1, mul_one]
  have h3 : e * e' ^ 2 = e' := by rw [sq, ← mul_assoc, h1, one_mul]
  linear_combination (-(1 / π) * (e' * K0 + e ^ 3 * K0 + e * e' ^ 2 * K0 - e * K1 + e ^ 2 * (e' * K1 + e * K0))) * I_sq + 1 / π * K1 * h2 -
    1 / π * K0 * h3

/-- `𝐌_ν(z) = ie^{½νπi}𝐊_ν(ze^{−½πi}) − (2i/π)e^{νπi}K_ν(z)` and `𝐌_ν(z) = −ie^{−½νπi}𝐊_ν(ze^{½πi}) + (2i/π)e^{−νπi}K_ν(z)`. -/
theorem struveML_connection (ν w : ℂ) :
    struveML ν w = I * cexp (ν * π * I / 2) * struveKL ν (w - π / 2 * I) + -(2 * I / π * cexp (ν * π * I)) * besselKL ν w ∧
    struveML ν w = -I * cexp (-(ν * π * I / 2)) * struveKL ν (w + π / 2 * I) + 2 * I / π * cexp (-(ν * π * I)) * besselKL ν w := by
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 := besselI_neg_sub_struveL_surface ν w
  have h2 := struveKL_connection ν (w + π / 2 * I)
  rw [show w + π / 2 * I - π * I = w - π / 2 * I by ring, add_sub_cancel_right] at h2
  rw [dlmf_10_27_2_L] at h1
  have hee : cexp (ν * π * I / 2) * cexp (-(ν * π * I / 2)) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have he : cexp (ν * π * I) = cexp (ν * π * I / 2) ^ 2 := by rw [sq, ← Complex.exp_add]; congr 1; ring
  have he' : cexp (-(ν * π * I)) = cexp (-(ν * π * I / 2)) ^ 2 := by rw [sq, ← Complex.exp_add]; congr 1; ring
  have hcos : cos (ν * π) = (cexp (ν * π * I / 2) ^ 2 + cexp (-(ν * π * I / 2)) ^ 2) / 2 := by
    rw [Complex.cos, sq, sq, ← Complex.exp_add, ← Complex.exp_add]; congr 3 <;> ring
  have hsin : sin (ν * π) = (cexp (-(ν * π * I / 2)) ^ 2 - cexp (ν * π * I / 2) ^ 2) * I / 2 := by
    rw [Complex.sin, sq, sq, ← Complex.exp_add, ← Complex.exp_add]; congr 3 <;> congr 1 <;> ring
  rw [he, hcos] at h2
  rw [hsin] at h1
  rw [struveML, he, he']
  generalize cexp (ν * π * I / 2) = e at *
  generalize cexp (-(ν * π * I / 2)) = e' at *
  generalize struveKL ν (w - π / 2 * I) = A at *
  generalize struveKL ν (w + π / 2 * I) = B at *
  generalize struveLL ν w = L at *
  generalize besselIL ν w = J at *
  generalize besselKL ν w = K at *
  have g1 : L - J = I * e * A + -(2 * I / π * e ^ 2) * K := by
    linear_combination I / 2 * h1 - (J + 2 / π * ((e' ^ 2 - e ^ 2) * I / 2) * K - L) * I_sq - I / 2 * e' * h2 +
      (I / 2 * e * A - I / π * (e ^ 2 + e' ^ 2) * K) * hee
  exact ⟨g1, by linear_combination g1 + I * e' * h2 + (-(I * e * A) + 2 * I / π * (e ^ 2 + e' ^ 2) * K) * hee⟩

theorem struveKL_connection' (ν w : ℂ) : struveKL ν w =
    -cexp (-(ν * π * I)) * struveKL ν (w + π * I) + 4 / π * cos (ν * π) * cexp (-(ν * π * I / 2)) * besselKL ν (w + π / 2 * I) := by
  have h := struveKL_connection ν (w + π * I)
  rw [add_sub_cancel_right, show w + π * I - π / 2 * I = w + π / 2 * I by ring] at h
  have h1 : cexp (-(ν * π * I)) * cexp (ν * π * I) = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have h2 : cexp (-(ν * π * I / 2)) = cexp (-(ν * π * I)) * cexp (ν * π * I / 2) := by rw [← Complex.exp_add]; congr 1; ring
  rw [h2]
  linear_combination cexp (-(ν * π * I)) * h - struveKL ν w * h1

/-! ### The quadrants -/

theorem jet3_smul_shift {f F : ℂ → ℂ} {c s : ℂ} (hF : Differentiable ℂ F) (h : ∀ w, f w = c * F (w + s)) (w : ℂ) :
    jet3 f w = c • jet3 (fun w => F (w + s)) w := by
  have hd : Differentiable ℂ fun w => F (w + s) := hF.comp (by fun_prop : Differentiable ℂ fun w : ℂ => w + s)
  have h1 := congrFun (jet3_comb hd hd c 0) w
  rw [zero_smul, add_zero] at h1
  rw [← h1]; congr 1; funext w; rw [h, zero_mul, add_zero]

theorem jet3_two_shift {f F G : ℂ → ℂ} {c d s t : ℂ} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G) (h : ∀ w, f w = c * F (w + s) + d * G (w + t))
    (w : ℂ) : jet3 f w = c • jet3 (fun w => F (w + s)) w + d • jet3 (fun w => G (w + t)) w := by
  have hd : Differentiable ℂ fun w => F (w + s) := hF.comp (by fun_prop : Differentiable ℂ fun w : ℂ => w + s)
  have hd' : Differentiable ℂ fun w => G (w + t) := hG.comp (by fun_prop : Differentiable ℂ fun w : ℂ => w + t)
  rw [← congrFun (jet3_comb hd hd' c d) w]; congr 1; funext w; exact h w

theorem hankel_coeff_ne (ν : ℂ) : (π * I / 2 : ℂ)⁻¹ * cexp (-(ν * π * I / 2)) ≠ 0 ∧ -((π * I / 2 : ℂ)⁻¹ * cexp (ν * π * I / 2)) ≠ 0 := by
  have hc : (π * I / 2 : ℂ)⁻¹ ≠ 0 := inv_ne_zero (div_ne_zero (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero) two_ne_zero)
  exact ⟨mul_ne_zero hc (Complex.exp_ne_zero _), neg_ne_zero.2 (mul_ne_zero hc (Complex.exp_ne_zero _))⟩

/-- 11.2.15 for `|ph z| ≤ ½π`: there `𝐊_ν, H⁽¹⁾_ν, H⁽²⁾_ν` are the basis. -/
theorem base_right {ν : ℂ} (hG : Gamma (ν + 1 / 2) ≠ 0) : BaseIndep (sectorInf (-(π / 2)) (π / 2)) (jet3 (struveKL ν))
    (jet3 fun w => besselKL ν (w + ((-(π / 2) : ℝ) : ℂ) * I)) (jet3 fun w => besselKL ν (w + ((π / 2 : ℝ) : ℂ) * I)) := by
  have hπ := Real.pi_pos
  have h := baseIndep_KKK hG (a := -(π / 2)) (b := π / 2) (ρ := 0) (r := -(π / 2)) (σ := 1) (Or.inl rfl) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  rw [show (-(π / 2) + 1 * π : ℝ) = π / 2 by ring] at h
  simpa only [ofReal_zero, zero_mul, add_zero] using h

theorem jet3_hankel (ν : ℂ) (w : ℂ) :
    jet3 (hankelH1L ν) w = ((π * I / 2)⁻¹ * cexp (-(ν * π * I / 2))) • jet3 (fun w => besselKL ν (w + ((-(π / 2) : ℝ) : ℂ) * I)) w ∧
    jet3 (hankelH2L ν) w = (-((π * I / 2)⁻¹ * cexp (ν * π * I / 2))) • jet3 (fun w => besselKL ν (w + ((π / 2 : ℝ) : ℂ) * I)) w :=
  ⟨jet3_smul_shift (differentiable_besselKL ν) (fun w => by
    rw [(hankelL_eq_K ν w).1, show w - π / 2 * I = w + ((-(π / 2) : ℝ) : ℂ) * I by push_cast; ring]) w,
  jet3_smul_shift (differentiable_besselKL ν) (fun w => by
    rw [(hankelL_eq_K ν w).2, show w + π / 2 * I = w + ((π / 2 : ℝ) : ℂ) * I by push_cast; ring]) w⟩

theorem numSat_right {ν : ℂ} (hG : Gamma (ν + 1 / 2) ≠ 0) :
    NumSatInhomJ (sectorInf (-(π / 2)) (π / 2)) (jet3 (struveKL ν)) (jet3 (hankelH1L ν)) (jet3 (hankelH2L ν)) :=
  (base_right hG).numSat (fun w => (jet3_hankel ν w).1) fun w => (jet3_hankel ν w).2

/-- 11.2.15 for `½π ≤ |ph z| ≤ π − δ`, and `½π ≤ |ph z| ≤ π` if `ℜν ≥ ½`. -/
theorem numSat_left {ν : ℂ} (hG : Gamma (ν + 1 / 2) ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) (hδ2 : δ ≤ π / 2) (hc : 1 / 2 ≤ ν.re ∨ 0 < δ) :
    NumSatInhomJ (sectorInf (π / 2) (π - δ)) (jet3 (struveKL ν)) (jet3 (hankelH1L ν)) (jet3 (hankelH2L ν)) ∧
    NumSatInhomJ (sectorInf (-(π - δ)) (-(π / 2))) (jet3 (struveKL ν)) (jet3 (hankelH1L ν)) (jet3 (hankelH2L ν)) := by
  have hπ := Real.pi_pos
  have dK := differentiable_besselKL ν
  have dS := (differentiable_struveL ν).2.2.1
  constructor
  · have hB := baseIndep_KKK hG (a := π / 2) (b := π - δ) (ρ := -π) (r := -(π / 2)) (σ := -1) (Or.inr rfl) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    obtain ⟨C, hC, hle⟩ := exists_jet3_K_le hG (a := π / 2) (b := π - δ) (ρ := -π) (r := -(π / 2)) (δ := δ) (by linarith) (by linarith) hδ
      (by linarith [hδ]) (by linarith) hc
    refine hB.numSat_of_le (κ₁ := 4 / π * cos (ν * π) * cexp (ν * π * I / 2)) (neg_ne_zero.2 (Complex.exp_ne_zero (ν * π * I))) (jet3_two_shift dS dK fun w => ?_) (fun w => (jet3_hankel ν w).1)
      (jet3_two_shift (c := -((π * I / 2)⁻¹ * cexp (ν * π * I / 2)) * (2 * cos (ν * π))) (d := (π * I / 2)⁻¹ * cexp (ν * π * I / 2)) dK dK fun w => ?_) hC hle
    · rw [struveKL_connection ν w, show w - π * I = w + ((-π : ℝ) : ℂ) * I by push_cast; ring,
        show w - π / 2 * I = w + ((-(π / 2) : ℝ) : ℂ) * I by push_cast; ring]
    · have k := besselKL_two_sides ν (w - π / 2 * I)
      rw [show w - π / 2 * I + π * I = w + π / 2 * I by ring] at k
      rw [(hankelL_eq_K ν w).2, k, show w - π / 2 * I = w + ((-(π / 2) : ℝ) : ℂ) * I by push_cast; ring,
        show w + ((-(π / 2) : ℝ) : ℂ) * I - π * I = w + ((-(π / 2) + -1 * π : ℝ) : ℂ) * I by push_cast; ring]
      ring
  · have hB := baseIndep_KKK hG (a := -(π - δ)) (b := -(π / 2)) (ρ := π) (r := π / 2) (σ := 1) (Or.inl rfl) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    obtain ⟨C, hC, hle⟩ := exists_jet3_K_le hG (a := -(π - δ)) (b := -(π / 2)) (ρ := π) (r := π / 2) (δ := δ) (by linarith) (by linarith) hδ
      (by linarith) (by linarith [hδ]) hc
    refine (hB.numSat_of_le (κ₁ := 4 / π * cos (ν * π) * cexp (-(ν * π * I / 2))) (neg_ne_zero.2 (Complex.exp_ne_zero (-(ν * π * I)))) (jet3_two_shift dS dK fun w => ?_) (fun w => (jet3_hankel ν w).2)
      (jet3_two_shift (c := (π * I / 2)⁻¹ * cexp (-(ν * π * I / 2)) * (2 * cos (ν * π))) (d := -((π * I / 2)⁻¹ * cexp (-(ν * π * I / 2)))) dK dK
        fun w => ?_) hC hle).symm
    · rw [struveKL_connection' ν w, show w + π / 2 * I = w + ((π / 2 : ℝ) : ℂ) * I by push_cast; ring]
    · have k := besselKL_two_sides ν (w + π / 2 * I)
      rw [show w + π / 2 * I - π * I = w - π / 2 * I by ring] at k
      have k' : besselKL ν (w - π / 2 * I) = 2 * cos (ν * π) * besselKL ν (w + π / 2 * I) - besselKL ν (w + π / 2 * I + π * I) := by linear_combination k
      rw [(hankelL_eq_K ν w).1, k', show w + π / 2 * I + π * I = w + ((π / 2 + 1 * π : ℝ) : ℂ) * I by push_cast; ring,
        show w + π / 2 * I = w + ((π / 2 : ℝ) : ℂ) * I by push_cast; ring]
      ring

/-- 11.2.17 for `|ph z| ≤ ½π − δ`, and `|ph z| ≤ ½π` if `ℜν ≥ ½`. -/
theorem numSat_M {ν : ℂ} (hG : Gamma (ν + 1 / 2) ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) (hc : 1 / 2 ≤ ν.re ∨ 0 < δ) :
    NumSatInhomJ (sectorInf (-(π / 2 - δ)) (π / 2 - δ)) (jet3 (struveML ν)) (jet3 (besselKL ν)) (jet3 (besselIL ν)) := by
  have hπ := Real.pi_pos
  have hπI : (π * I : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hπ.ne') I_ne_zero
  have dK := differentiable_besselKL ν
  have dS := (differentiable_struveL ν).2.2.1
  refine NumSatInhomJ.mono ?_ (sectorInf_union (-(π / 2 - δ)) 0 (π / 2 - δ))
  have uK : ∀ w, jet3 (besselKL ν) w = (1 : ℂ) • jet3 (fun w => besselKL ν (w + ((0 : ℝ) : ℂ) * I)) w := fun w => by simp
  by_cases hδ2 : π / 2 < δ
  · -- empty sectors
    have hbot : ∀ a b : ℝ, b < a → sectorInf a b = ⊥ := fun a b h => by
      rw [sectorInf, show {w : ℂ | a ≤ w.im ∧ w.im ≤ b} = ∅ from eq_empty_of_forall_notMem fun w hw => by linarith [hw.1, hw.2], principal_empty, inf_bot_eq]
    refine NumSatInhomJ.sup ?_ ?_
    · by_cases h0 : (0 : ℝ) < -(π / 2 - δ)
      · rw [hbot _ _ h0]; exact fun A B => ⟨1, one_pos, eventually_bot⟩
      · exact absurd (by linarith : (0 : ℝ) < -(π / 2 - δ)) h0
    · rw [hbot _ _ (by linarith)]; exact fun A B => ⟨1, one_pos, eventually_bot⟩
  push Not at hδ2
  refine NumSatInhomJ.sup ?_ ?_
  · have hB := baseIndep_KKK hG (a := -(π / 2 - δ)) (b := 0) (ρ := π / 2) (r := 0) (σ := 1) (Or.inl rfl) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    obtain ⟨C, hC, hle⟩ := exists_jet3_K_le hG (a := -(π / 2 - δ)) (b := 0) (ρ := π / 2) (r := 0) (δ := δ) (by linarith) (by linarith) hδ
      (by linarith) (by linarith) hc
    refine hB.numSat_of_le (κ₀ := -I * cexp (-(ν * π * I / 2))) (κ₁ := 2 * I / π * cexp (-(ν * π * I)))
      (mul_ne_zero (neg_ne_zero.2 I_ne_zero) (Complex.exp_ne_zero _)) (jet3_two_shift dS dK fun w => ?_) uK
      (jet3_two_shift (c := (π * I)⁻¹ * cexp (-(ν * π * I))) (d := -(π * I : ℂ)⁻¹) dK dK fun w => ?_) hC hle
    · rw [(struveML_connection ν w).2, show w + π / 2 * I = w + ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, ofReal_zero, zero_mul, add_zero]
    · have h := (pi_I_mul_besselIL ν w).1
      rw [show w + ((0 + 1 * π : ℝ) : ℂ) * I = w + π * I by push_cast; ring, ofReal_zero, zero_mul, add_zero]
      refine mul_left_cancel₀ hπI ?_
      rw [h]; field_simp; ring
  · have hB := baseIndep_KKK hG (a := 0) (b := π / 2 - δ) (ρ := -(π / 2)) (r := 0) (σ := -1) (Or.inr rfl) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    obtain ⟨C, hC, hle⟩ := exists_jet3_K_le hG (a := 0) (b := π / 2 - δ) (ρ := -(π / 2)) (r := 0) (δ := δ) (by linarith) (by linarith) hδ
      (by linarith) (by linarith) hc
    refine hB.numSat_of_le (κ₀ := I * cexp (ν * π * I / 2)) (κ₁ := -(2 * I / π * cexp (ν * π * I)))
      (mul_ne_zero I_ne_zero (Complex.exp_ne_zero _)) (jet3_two_shift dS dK fun w => ?_) uK
      (jet3_two_shift (c := -((π * I : ℂ)⁻¹ * cexp (ν * π * I))) (d := (π * I : ℂ)⁻¹) dK dK fun w => ?_) hC hle
    · rw [(struveML_connection ν w).1, show w - π / 2 * I = w + ((-(π / 2) : ℝ) : ℂ) * I by push_cast; ring, ofReal_zero, zero_mul, add_zero]
    · have h := (pi_I_mul_besselIL ν w).2
      rw [show w + ((0 + -1 * π : ℝ) : ℂ) * I = w - π * I by push_cast; ring, ofReal_zero, zero_mul, add_zero]
      refine mul_left_cancel₀ hπI ?_
      rw [h]; field_simp; ring

/-! ### The claims -/

theorem Gamma_ne_of_re_nonneg {ν : ℂ} (hν : 0 ≤ ν.re) : Gamma (ν + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)

theorem numSat_H_aux {ν : ℂ} (hG : Gamma (ν + 1 / 2) ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) (hc : 1 / 2 ≤ ν.re ∨ 0 < δ) :
    NumSatInhomJ (sectorInf (-(π - δ)) (π - δ)) (jet3 (struveKL ν)) (jet3 (hankelH1L ν)) (jet3 (hankelH2L ν)) := by
  by_cases hδ2 : δ ≤ π / 2
  swap
  · exact (numSat_right hG).mono (inf_le_inf_left _ (principal_mono.2 fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩))
  obtain ⟨h1, h2⟩ := numSat_left hG hδ hδ2 hc
  exact ((h2.sup ((numSat_right hG).sup h1)).mono (sup_le_sup le_rfl (sectorInf_union _ _ _))).mono (sectorInf_union (-(π - δ)) (-(π / 2)) (π - δ))

/-- **DLMF 11.2.15, 11.2.17**, `ℜν ≥ 0`: `𝐊_ν + AH⁽¹⁾_ν + BH⁽²⁾_ν` is numerically satisfactory as `z → ∞` in `|ph z| ≤ π − δ`, and
`𝐌_ν + AK_ν + BI_ν` in `|ph z| ≤ ½π − δ`. -/
theorem dlmf_11_2_iii_inf {ν : ℂ} (hν : 0 ≤ ν.re) {δ : ℝ} (hδ : 0 < δ) :
    NumSatInhomJ (sectorInf (-(π - δ)) (π - δ)) (jet3 (struveKL ν)) (jet3 (hankelH1L ν)) (jet3 (hankelH2L ν)) ∧
    NumSatInhomJ (sectorInf (-(π / 2 - δ)) (π / 2 - δ)) (jet3 (struveML ν)) (jet3 (besselKL ν)) (jet3 (besselIL ν)) :=
  ⟨numSat_H_aux (Gamma_ne_of_re_nonneg hν) hδ.le (Or.inr hδ), numSat_M (Gamma_ne_of_re_nonneg hν) hδ.le (Or.inr hδ)⟩

/-- **DLMF 11.2.15, 11.2.17** in the closed sectors of the page, `|ph z| ≤ π` and `|ph z| ≤ ½π`, for `ℜν ≥ ½`. -/
theorem dlmf_11_2_iii_inf_closed {ν : ℂ} (hν : 1 / 2 ≤ ν.re) :
    NumSatInhomJ (sectorInf (-π) π) (jet3 (struveKL ν)) (jet3 (hankelH1L ν)) (jet3 (hankelH2L ν)) ∧
    NumSatInhomJ (sectorInf (-(π / 2)) (π / 2)) (jet3 (struveML ν)) (jet3 (besselKL ν)) (jet3 (besselIL ν)) := by
  have hG := Gamma_ne_of_re_nonneg (show 0 ≤ ν.re by linarith)
  have h1 := numSat_H_aux hG le_rfl (Or.inl hν)
  have h2 := numSat_M hG le_rfl (Or.inl hν)
  rw [sub_zero] at h1 h2
  exact ⟨h1, h2⟩

instance sectorInf_neBot (a : ℝ) : (sectorInf a a).NeBot := by
  have h : Tendsto (fun x : ℝ => (x : ℂ) + a * I) atTop (sectorInf a a) :=
    tendsto_inf.2 ⟨tendsto_comap_iff.2 (tendsto_id.congr fun x => by simp), tendsto_principal.2 (Eventually.of_forall fun x => by simp)⟩
  exact h.neBot

/-- **Erratum to DLMF §11.2(iii)**: for `0 ≤ ℜν < ½`, 11.2.15 and 11.2.17 are not numerically satisfactory in the closed sectors `|ph z| ≤ π` and
`|ph z| ≤ ½π`. -/
theorem dlmf_11_2_iii_inf_fails {ν : ℂ} (hν : 0 ≤ ν.re) (hν2 : ν.re < 1 / 2) :
    ¬NumSatInhomJ (sectorInf (-π) π) (jet3 (struveKL ν)) (jet3 (hankelH1L ν)) (jet3 (hankelH2L ν)) ∧
    ¬NumSatInhomJ (sectorInf (-(π / 2)) (π / 2)) (jet3 (struveML ν)) (jet3 (besselKL ν)) (jet3 (besselIL ν)) := by
  have hπ := Real.pi_pos
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  have hG := Gamma_ne_of_re_nonneg hν
  have dK := differentiable_besselKL ν
  have dS := (differentiable_struveL ν).2.2.1
  have hle : ∀ {a b c : ℝ}, a ≤ c → c ≤ b → sectorInf c c ≤ sectorInf a b := fun h1 h2 =>
    inf_le_inf_left _ (principal_mono.2 fun w hw => ⟨h1.trans hw.1, hw.2.trans h2⟩)
  have hcos : cos (ν * π) ≠ 0 := fun h => by
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 h
    have h1 : ν = ((2 * (k : ℝ) + 1) / 2 : ℝ) := by
      refine mul_right_cancel₀ hπ0 ?_
      rw [hk]; push_cast; ring
    rw [h1, ofReal_re] at hν hν2
    have h2 : -1 < k := by exact_mod_cast (by linarith : (-1 : ℝ) < k)
    have h3 : k < 0 := by exact_mod_cast (by linarith : (k : ℝ) < 0)
    omega
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := jet3_P_small hG hν2 (a := π) (ρ := -π) (r := -(π / 2)) (by linarith) (by linarith) (by ring)
    refine not_numSat_of_small (κ₀ := -cexp (ν * π * I)) (κ₁ := 4 / π * cos (ν * π) * cexp (ν * π * I / 2))
      (mul_ne_zero (mul_ne_zero (div_ne_zero (by norm_num) hπ0) hcos) (Complex.exp_ne_zero _)) (hankel_coeff_ne ν).1 (jet3_two_shift dS dK fun w => ?_)
      (fun w => (jet3_hankel ν w).1) h1 h2 (h.mono (hle (by linarith) le_rfl))
    rw [struveKL_connection ν w, show w - π * I = w + ((-π : ℝ) : ℂ) * I by push_cast; ring,
      show w - π / 2 * I = w + ((-(π / 2) : ℝ) : ℂ) * I by push_cast; ring]
  · intro h
    obtain ⟨h1, h2⟩ := jet3_P_small hG hν2 (a := π / 2) (ρ := -(π / 2)) (r := 0) (by linarith) (by linarith) (by ring)
    refine not_numSat_of_small (κ₀ := I * cexp (ν * π * I / 2)) (κ₁ := -(2 * I / π * cexp (ν * π * I))) (α₁ := 1)
      (neg_ne_zero.2 (mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hπ0) (Complex.exp_ne_zero _))) one_ne_zero
      (jet3_two_shift dS dK fun w => ?_) (fun w => by simp) h1 h2 (h.mono (hle (by linarith) le_rfl))
    rw [(struveML_connection ν w).1, show w - π / 2 * I = w + ((-(π / 2) : ℝ) : ℂ) * I by push_cast; ring, ofReal_zero, zero_mul, add_zero]

/-- **DLMF 11.2.12**, `ℜν ≥ 0`: `𝐊_ν(x) + AJ_ν(x) + BY_ν(x)` is numerically satisfactory as `x → +∞`. -/
theorem dlmf_11_2_iii_inf_real {ν : ℂ} (hν : 0 ≤ ν.re) :
    NumSatInhomJ (sectorInf 0 0) (jet3 (struveKL ν)) (jet3 (besselJL ν)) (jet3 (besselYL ν)) := by
  have hπ := Real.pi_pos
  have hG := Gamma_ne_of_re_nonneg hν
  obtain ⟨d1, d2⟩ := differentiable_hankelL ν
  have hle : sectorInf 0 0 ≤ sectorInf (-(π / 2)) (π / 2) := inf_le_inf_left _ (principal_mono.2 fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩)
  obtain ⟨c, hc, he⟩ := base_right hG
  -- `H⁽¹⁾` and `H⁽²⁾` have comparable sizes on the axis
  obtain ⟨kU, eU, tU⟩ := jet3_besselKL ν
  have m1 : ‖((1, -1, 1) : ℂ × ℂ × ℂ)‖ = 1 := by simp [Prod.norm_def]
  have n1 := (tU.comp (tendsto_shift_sectorInf (a := 0) (b := 0) (r := -(π / 2)) (by linarith) (by linarith))).norm
  have n2 := (tU.comp (tendsto_shift_sectorInf (a := 0) (b := 0) (r := π / 2) (by linarith) (by linarith))).norm
  rw [m1] at n1 n2
  have him : ∀ᶠ w : ℂ in sectorInf 0 0, (0 : ℝ) ≤ w.im ∧ w.im ≤ 0 := mem_inf_of_right (mem_principal_self _)
  set c₁ := (π * I / 2 : ℂ)⁻¹ * cexp (-(ν * π * I / 2))
  set c₂ := -((π * I / 2 : ℂ)⁻¹ * cexp (ν * π * I / 2))
  have hc₁ : 0 < ‖c₁‖ := norm_pos_iff.2 (hankel_coeff_ne ν).1
  have hc₂ : 0 < ‖c₂‖ := norm_pos_iff.2 (hankel_coeff_ne ν).2
  have hcmp : ∀ᶠ w in sectorInf 0 0, ‖jet3 (hankelH1L ν) w‖ ≤ 4 * (‖c₁‖ / ‖c₂‖) * ‖jet3 (hankelH2L ν) w‖ ∧
      ‖jet3 (hankelH2L ν) w‖ ≤ 4 * (‖c₂‖ / ‖c₁‖) * ‖jet3 (hankelH1L ν) w‖ := by
    filter_upwards [n1.eventually_le_const (show (1 : ℝ) < 2 by norm_num), n1.eventually_const_le (show (1 / 2 : ℝ) < 1 by norm_num),
      n2.eventually_le_const (show (1 : ℝ) < 2 by norm_num), n2.eventually_const_le (show (1 / 2 : ℝ) < 1 by norm_num), him] with w a1 a2 a3 a4 hi
    simp only [Function.comp] at a1 a2 a3 a4
    have hi0 : w.im = 0 := le_antisymm hi.2 hi.1
    have pre : ∀ r : ℝ, Real.cos r = 0 → ‖besselKPre (w + r * I)‖ = √(π / 2) * Real.exp (-(w.re / 2)) := fun r hr => by
      have e : (cexp (w + r * I)).re = 0 := by rw [Complex.exp_re, show (w + r * I).im = r by simp [hi0], hr, mul_zero]
      rw [norm_besselKPre, e, neg_zero, Real.exp_zero, mul_one]; simp
    obtain ⟨j1, j2⟩ := jet3_hankel ν w
    rw [j1, j2, norm_smul, norm_smul, jet3_shift_norm eU, jet3_shift_norm eU, pre _ (by rw [Real.cos_neg, Real.cos_pi_div_two]), pre _ Real.cos_pi_div_two]
    set s := √(π / 2) * Real.exp (-(w.re / 2))
    have hs : 0 < s := by positivity
    constructor
    · calc _ ≤ ‖c₁‖ * (s * 2) := by gcongr
        _ = 4 * (‖c₁‖ / ‖c₂‖) * (‖c₂‖ * (s * (1 / 2))) := by field_simp; norm_num
        _ ≤ _ := by gcongr
    · calc _ ≤ ‖c₂‖ * (s * 2) := by gcongr
        _ = 4 * (‖c₂‖ / ‖c₁‖) * (‖c₁‖ * (s * (1 / 2))) := by field_simp; norm_num
        _ ≤ _ := by gcongr
  -- `J = ½(H⁽¹⁾ + H⁽²⁾)`, `Y = −½i(H⁽¹⁾ − H⁽²⁾)`
  have jJ : jet3 (besselJL ν) = fun w => (1 / 2 : ℂ) • jet3 (hankelH1L ν) w + (1 / 2 : ℂ) • jet3 (hankelH2L ν) w := by
    rw [← jet3_comb d1 d2]; congr 1; funext w; rw [hankelH1L, hankelH2L]; ring
  have jY : jet3 (besselYL ν) = fun w => (-(I / 2) : ℂ) • jet3 (hankelH1L ν) w + (I / 2 : ℂ) • jet3 (hankelH2L ν) w := by
    rw [← jet3_comb d1 d2]; congr 1; funext w; rw [hankelH1L, hankelH2L]; linear_combination (besselYL ν w) * I_sq
  intro A B
  set M := 4 * (‖c₁‖ / ‖c₂‖) + 4 * (‖c₂‖ / ‖c₁‖) + 1
  have hM : 1 ≤ M := le_add_of_nonneg_left (by positivity)
  refine ⟨c / (4 * M), by positivity, ?_⟩
  filter_upwards [he.filter_mono hle, hcmp] with w h1 h2
  have j1 : jet3 (hankelH1L ν) w = c₁ • jet3 (fun w => besselKL ν (w + ((-(π / 2) : ℝ) : ℂ) * I)) w := (jet3_hankel ν w).1
  have j2 : jet3 (hankelH2L ν) w = c₂ • jet3 (fun w => besselKL ν (w + ((π / 2 : ℝ) : ℂ) * I)) w := (jet3_hankel ν w).2
  set a := A / 2 - B * I / 2
  set b := A / 2 + B * I / 2
  have h3 := h1 1 (a * c₁) (b * c₂)
  rw [mul_smul a c₁, mul_smul b c₂, ← j1, ← j2, one_smul] at h3
  have e : jet3 (struveKL ν) w + A • jet3 (besselJL ν) w + B • jet3 (besselYL ν) w =
      jet3 (struveKL ν) w + a • jet3 (hankelH1L ν) w + b • jet3 (hankelH2L ν) w := by
    rw [jJ, jY]; simp only [a, b]; module
  rw [e]
  refine le_trans ?_ h3
  set H₁ := jet3 (hankelH1L ν) w
  set H₂ := jet3 (hankelH2L ν) w
  have hA : ‖A‖ ≤ ‖a‖ + ‖b‖ := by
    calc ‖A‖ = ‖a + b‖ := by congr 1; simp only [a, b]; ring
      _ ≤ _ := norm_add_le _ _
  have hB : ‖B‖ ≤ ‖a‖ + ‖b‖ := by
    calc ‖B‖ = ‖I * (a - b)‖ := by congr 1; simp only [a, b]; linear_combination B * I_sq
      _ ≤ _ := by rw [norm_mul, norm_I, one_mul]; exact norm_sub_le _ _
  have x1 : ‖H₁‖ ≤ M * ‖H₂‖ := h2.1.trans (mul_le_mul_of_nonneg_right (by simp only [M]; linarith [(by positivity : 0 ≤ 4 * (‖c₂‖ / ‖c₁‖))]) (norm_nonneg _))
  have x2 : ‖H₂‖ ≤ M * ‖H₁‖ := h2.2.trans (mul_le_mul_of_nonneg_right (by simp only [M]; linarith [(by positivity : 0 ≤ 4 * (‖c₁‖ / ‖c₂‖))]) (norm_nonneg _))
  have y1 : ‖H₁‖ ≤ M * ‖H₁‖ := le_mul_of_one_le_left (norm_nonneg _) hM
  have y2 : ‖H₂‖ ≤ M * ‖H₂‖ := le_mul_of_one_le_left (norm_nonneg _) hM
  have hsum : ‖H₁‖ + ‖H₂‖ ≤ 2 * M * ‖H₁‖ ∧ ‖H₁‖ + ‖H₂‖ ≤ 2 * M * ‖H₂‖ := ⟨by linarith, by linarith⟩
  have hI2 : ‖(I / 2 : ℂ)‖ = 1 / 2 := by rw [norm_div, norm_I, Complex.norm_ofNat]
  have nJ : ‖jet3 (besselJL ν) w‖ ≤ (‖H₁‖ + ‖H₂‖) / 2 := by
    rw [jJ]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith
  have nY : ‖jet3 (besselYL ν) w‖ ≤ (‖H₁‖ + ‖H₂‖) / 2 := by
    rw [jY]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_neg, hI2]; linarith
  have nAB : ‖A • jet3 (besselJL ν) w‖ + ‖B • jet3 (besselYL ν) w‖ ≤ 2 * M * (‖a • H₁‖ + ‖b • H₂‖) := by
    rw [norm_smul, norm_smul, norm_smul, norm_smul]
    calc _ ≤ (‖a‖ + ‖b‖) * ((‖H₁‖ + ‖H₂‖) / 2) + (‖a‖ + ‖b‖) * ((‖H₁‖ + ‖H₂‖) / 2) := by gcongr
      _ = ‖a‖ * (‖H₁‖ + ‖H₂‖) + ‖b‖ * (‖H₁‖ + ‖H₂‖) := by ring
      _ ≤ ‖a‖ * (2 * M * ‖H₁‖) + ‖b‖ * (2 * M * ‖H₂‖) := by gcongr; exacts [hsum.1, hsum.2]
      _ = _ := by ring
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hp := norm_nonneg (jet3 (struveKL ν) w)
  have hq : 0 ≤ ‖a • H₁‖ + ‖b • H₂‖ := by positivity
  calc _ ≤ c * (‖jet3 (struveKL ν) w‖ + 2 * M * (‖a • H₁‖ + ‖b • H₂‖)) := mul_le_mul_of_nonneg_left (by linarith) hc.le
    _ ≤ c * ((‖jet3 (struveKL ν) w‖ + ‖a • H₁‖ + ‖b • H₂‖) * (4 * M)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hc.le
    _ = _ := by ring

end Azurite.DLMF
