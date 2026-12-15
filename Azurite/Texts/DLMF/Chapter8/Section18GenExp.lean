/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section18SymUnif
public import Azurite.Texts.DLMF.Chapter8.Section18Gen
public import Azurite.Texts.DLMF.Chapter8.Section12TaylorC

@[expose] public section

/-!
# DLMF 8.18.14: the uniform `Q` expansion of `I_x(a, b)`, for `b/a` bounded below

With `μ = b/a`, `λ = ζ/μ`, the variable `ζ` of 8.18.15 is tied to the `η` of 8.12.1 and the `η` of
8.18.10 by `η₈.₁₂(λ) = −√((1 + μ)/μ) η₈.₁₈(x)` (`genZeta_link`). Hence `Q(b, aζ) = Q(b, bλ)` has
the same erfc term (8.12.4) and the same exponential factor as `I_x(a, b)` in 8.18.9, and
`h₀ = c₀^{8.12}(λ) − √(μ/(1 + μ)) c₀^{8.18}(x)` (`genH0f_eq`; this reproduces 8.18.17).

* **`dlmf_8_18_14`**: for `b ≥ δa`, as `a → ∞`, uniformly in `x ∈ (0, 1)`,
  `I_x(a, b) = Q(b, aζ) − (2πb)^{−1/2}/Γ*(b) (x/x₀)^a((1 − x)/(1 − x₀))^b h₀ + O(E a^{−3/2})`,
  from 8.18.9 in its form uniform in `x₀` (`dlmf_8_18_9_uniform`) and 8.12.7.
-/

open Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-! ### The real `c₀` of 8.12.9 -/

/-- `c₀(η)` of 8.12.9 for real `λ > 0`. -/
noncomputable def genC0G (t : ℝ) : ℝ := (etaC 0 (t : ℂ)).re

theorem genC0G_of_ne {t : ℝ} (ht : 0 < t) (h1 : t ≠ 1) :
    genC0G t = 1 / (t - 1) - 1 / etaR t := by
  have h := etaC_zero_eq (ofReal_mem_etaDom' ht) (by exact_mod_cast h1 : (t : ℂ) ≠ 1)
  have e : (1 / ((t : ℂ) - 1) - 1 / (etaR t : ℂ)) = ((1 / (t - 1) - 1 / etaR t : ℝ) : ℂ) := by
    push_cast; ring
  rw [genC0G, h, etaFun_ofReal_eq ht, e, Complex.ofReal_re]

theorem genC0G_one : genC0G 1 = -1 / 3 := by
  have e : (-1 / 3 : ℂ) = ((-1 / 3 : ℝ) : ℂ) := by push_cast; ring
  rw [genC0G, Complex.ofReal_one, dlmf_8_12_17.1, e, Complex.ofReal_re]

theorem etaC_zero_ofReal {t : ℝ} (ht : 0 < t) : etaC 0 (t : ℂ) = ((genC0G t : ℝ) : ℂ) := by
  rcases eq_or_ne t 1 with rfl | h1
  · rw [genC0G_one, Complex.ofReal_one, dlmf_8_12_17.1]; push_cast; ring
  · rw [genC0G_of_ne ht h1, etaC_zero_eq (ofReal_mem_etaDom' ht) (by exact_mod_cast h1),
      etaFun_ofReal_eq ht]
    push_cast; ring

theorem genC0G_bounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 < t → |genC0G t| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := etaC_bounded 0
  exact ⟨M, hM0, fun t ht => (Complex.abs_re_le_norm _).trans (hM t ht)⟩

/-- 8.12.7 with one term, in real form. -/
theorem genS_bound : ∃ C A : ℝ, 1 ≤ A ∧ ∀ b : ℝ, A ≤ b → ∀ t : ℝ, 0 < t →
    |etaSR b t - gaussR b t / Real.sqrt (2 * π * b) * genC0G t| ≤
      C * gaussR b t / (b * Real.sqrt b) := by
  obtain ⟨L, A, hA, hL⟩ := etaRem_bound 2
  obtain ⟨M1, hM10, hM1⟩ := etaC_bounded 1
  refine ⟨|L| + M1, max A 1, le_max_right _ _, fun b hb t ht => ?_⟩
  have hb1 : 1 ≤ b := le_trans (le_max_right _ _) hb
  have hb0 : 0 < b := by linarith
  have h := hL b (le_trans (le_max_left _ _) hb) t ht
  have hG := gaussR_pos b t
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb0
  have hsb1 : 1 ≤ Real.sqrt b := Real.one_le_sqrt.2 hb1
  have hr : Real.sqrt b ≤ Real.sqrt (2 * π * b) :=
    Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
  set r := Real.sqrt (2 * π * b) with hrdef
  have hr0 : 0 < r := lt_of_lt_of_le hsb hr
  have key : ((etaSR b t - gaussR b t / r * genC0G t : ℝ) : ℂ) =
      etaRem b 2 t + ((gaussR b t / r : ℝ) : ℂ) * (etaC 1 t * (b : ℂ)⁻¹) := by
    rw [etaRem, Finset.sum_range_succ, Finset.sum_range_one, etaC_zero_ofReal ht, ← hrdef]
    push_cast; ring
  have hn : |etaSR b t - gaussR b t / r * genC0G t| ≤
      L * b⁻¹ ^ 2 * gaussR b t + gaussR b t / r * (M1 * b⁻¹) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, key]
    refine (norm_add_le _ _).trans (add_le_add h ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hG hr0), norm_mul,
      norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb0]
    gcongr
    exact hM1 t ht
  refine hn.trans ?_
  have hsbb : Real.sqrt b ≤ b := by nlinarith [Real.mul_self_sqrt hb0.le]
  have t1 : L * b⁻¹ ^ 2 * gaussR b t ≤ |L| * gaussR b t / (b * Real.sqrt b) := by
    have h2 : b⁻¹ ^ 2 ≤ 1 / (b * Real.sqrt b) := by
      rw [inv_pow, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    calc L * b⁻¹ ^ 2 * gaussR b t ≤ |L| * (1 / (b * Real.sqrt b)) * gaussR b t := by
          gcongr; exact le_abs_self L
      _ = _ := by ring
  have t2 : gaussR b t / r * (M1 * b⁻¹) ≤ M1 * gaussR b t / (b * Real.sqrt b) := by
    calc gaussR b t / r * (M1 * b⁻¹) ≤ gaussR b t / Real.sqrt b * (M1 * b⁻¹) := by gcongr
      _ = _ := by field_simp
  have : (|L| + M1) * gaussR b t / (b * Real.sqrt b) =
      |L| * gaussR b t / (b * Real.sqrt b) + M1 * gaussR b t / (b * Real.sqrt b) := by ring
  rw [this]; exact add_le_add t1 t2

/-! ### The link between `ζ`, `η₈.₁₂` and `η₈.₁₈` -/

theorem genR_sub_eq_symPsi {μ x : ℝ} (hμ : 0 < μ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    genR μ x - genPhi μ μ = (1 + μ) * symPsi (genX0 μ) x := by
  have h1 : (1 + μ) ≠ 0 := by linarith
  have a1 : x / (1 / (1 + μ)) = x * (1 + μ) := by field_simp
  have a2 : (1 - x) / (1 - 1 / (1 + μ)) = (1 - x) * (1 + μ) / μ := by
    have e : 1 - 1 / (1 + μ) = μ / (1 + μ) := by field_simp; ring
    rw [e, div_div_eq_mul_div]
  rw [genR_sub hμ hx, symPsi, genX0, a1, a2]
  field_simp
  ring

theorem genZeta_self {μ : ℝ} (hμ : 0 < μ) : genZeta μ (genX0 μ) = μ :=
  (dlmf_8_18_15 hμ (genX0_mem hμ)).unique (genZeta_spec hμ (genX0_mem hμ))
    ⟨hμ, (genR_x0 hμ).symm, fun h => absurd rfl h⟩

theorem genZeta_ne {μ x : ℝ} (hμ : 0 < μ) (hx : x ∈ Ioo (0 : ℝ) 1) (hxp : x ≠ genX0 μ) :
    genZeta μ x - μ ≠ 0 := by
  have := (genZeta_spec hμ hx).2.2 hxp
  intro h0; rw [h0, zero_div] at this; exact lt_irrefl _ this

/-- `λ = ζ/μ > 0`, `η₈.₁₂(λ)² = ((1 + μ)/μ) η₈.₁₈(x)²` and
`η₈.₁₂(λ) = −√((1 + μ)/μ) η₈.₁₈(x)`. -/
theorem genZeta_link {μ x : ℝ} (hμ : 0 < μ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < genZeta μ x / μ ∧
      etaR (genZeta μ x / μ) ^ 2 = (1 + μ) / μ * symEta (genX0 μ) x ^ 2 ∧
      etaR (genZeta μ x / μ) = -(Real.sqrt ((1 + μ) / μ) * symEta (genX0 μ) x) := by
  obtain ⟨hz0, hzc, hsg⟩ := genZeta_spec hμ hx
  have hl : 0 < genZeta μ x / μ := div_pos hz0 hμ
  have hpI := genX0_mem hμ
  have h1 : (0 : ℝ) < 1 + μ := by linarith
  have hsq : etaR (genZeta μ x / μ) ^ 2 = (1 + μ) / μ * symEta (genX0 μ) x ^ 2 := by
    rw [etaR_sq hl, symEta_sq hpI hx, Real.log_div hz0.ne' hμ.ne']
    have e1 := genR_sub_eq_symPsi hμ hx
    have e2 : genPhi μ (genZeta μ x) - genPhi μ μ =
        μ * Real.log (genZeta μ x) - genZeta μ x - μ * Real.log μ + μ := by
      unfold genPhi; ring
    rw [hzc, e1] at e2
    have hd : genZeta μ x / μ * μ = genZeta μ x := div_mul_cancel₀ _ hμ.ne'
    rw [div_mul_eq_mul_div, eq_div_iff hμ.ne']
    linear_combination 2 * e2 + 2 * hd
  have hc : 0 < Real.sqrt ((1 + μ) / μ) := Real.sqrt_pos.2 (div_pos h1 hμ)
  have hc2 : Real.sqrt ((1 + μ) / μ) ^ 2 = (1 + μ) / μ := Real.sq_sqrt (div_pos h1 hμ).le
  refine ⟨hl, hsq, ?_⟩
  rcases lt_trichotomy x (genX0 μ) with h | h | h
  · have hη := symEta_neg hpI hx h
    have hζ : 0 < genZeta μ x - μ := (div_pos_iff_of_pos_right (sub_pos.2 h)).1 (hsg h.ne)
    have hnn : 0 ≤ etaR (genZeta μ x / μ) :=
      etaR_nonneg hl (by rw [le_div_iff₀ hμ]; linarith)
    have hrn : 0 ≤ -(Real.sqrt ((1 + μ) / μ) * symEta (genX0 μ) x) :=
      neg_nonneg.2 (mul_neg_of_pos_of_neg hc hη).le
    exact (sq_eq_sq₀ hnn hrn).1 (by rw [hsq, neg_sq, mul_pow, hc2])
  · have hη : symEta (genX0 μ) x = 0 := by
      have := symEta_sq hpI hx
      rw [h, symPsi_self hpI, mul_zero] at this
      rw [h]; exact pow_eq_zero_iff two_ne_zero |>.1 this
    have h0 : etaR (genZeta μ x / μ) = 0 := by
      rw [hη] at hsq; simpa using hsq
    rw [h0, hη]; simp
  · have hη := symEta_pos hpI hx h
    have hζ : genZeta μ x - μ < 0 := by
      have := hsg h.ne'
      rw [div_pos_iff] at this
      rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
      · linarith
      · exact h1
    have hnp : etaR (genZeta μ x / μ) ≤ 0 :=
      etaR_nonpos hl (by rw [div_le_one hμ]; linarith)
    have hrn : 0 ≤ Real.sqrt ((1 + μ) / μ) * symEta (genX0 μ) x := (mul_pos hc hη).le
    have := (sq_eq_sq₀ (neg_nonneg.2 hnp) hrn).1 (by rw [neg_sq, hsq, mul_pow, hc2])
    linarith


/-! ### `h₀` through the two `c₀` -/

/-- `h₀` of 8.18.16 with its limiting value 8.18.17 at `x = x₀`. -/
noncomputable def genH0f (μ x : ℝ) : ℝ :=
  if x = genX0 μ then 1 / 3 * ((1 - μ) / Real.sqrt (1 + μ) - 1) else genH0 μ x

/-- `h₀(ζ, μ) = c₀^{8.12}(ζ/μ) − √(μ/(1 + μ)) c₀^{8.18}(x)`. -/
theorem genH0f_eq {μ x : ℝ} (hμ : 0 < μ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    genH0f μ x = genC0G (genZeta μ x / μ) -
      Real.sqrt (μ / (1 + μ)) * symC0f (genX0 μ) x := by
  have h1 : (0 : ℝ) < 1 + μ := by linarith
  have hpI := genX0_mem hμ
  obtain ⟨sm, hsm⟩ : ∃ sm, sm = Real.sqrt μ := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = Real.sqrt (1 + μ) := ⟨_, rfl⟩
  have hsm0 : 0 < sm := by rw [hsm]; exact Real.sqrt_pos.2 hμ
  have hs10 : 0 < s1 := by rw [hs1]; exact Real.sqrt_pos.2 h1
  have hsm2 : sm ^ 2 = μ := by rw [hsm]; exact Real.sq_sqrt hμ.le
  have hs12 : s1 ^ 2 = 1 + μ := by rw [hs1]; exact Real.sq_sqrt h1.le
  have hq1 : Real.sqrt (μ / (1 + μ)) = sm / s1 := by rw [Real.sqrt_div hμ.le, hsm, hs1]
  have hq2 : Real.sqrt ((1 + μ) / μ) = s1 / sm := by rw [Real.sqrt_div h1.le, hsm, hs1]
  have hq3 : Real.sqrt (genX0 μ * (1 - genX0 μ)) = sm / s1 ^ 2 := by
    have : genX0 μ * (1 - genX0 μ) = (sm / s1 ^ 2) ^ 2 := by
      rw [genX0, div_pow, hsm2, hs12]; field_simp; ring
    rw [this, Real.sqrt_sq (by positivity)]
  by_cases hxp : x = genX0 μ
  · have hl : genZeta μ x / μ = 1 := by rw [hxp, genZeta_self hμ, div_self hμ.ne']
    have hc : symC0f (genX0 μ) x =
        (1 - 2 * genX0 μ) / (3 * Real.sqrt (genX0 μ * (1 - genX0 μ))) := by
      simp [symC0f, hxp]
    rw [hl, genC0G_one, hc, hq1, hq3]
    simp only [genH0f, hxp, ↓reduceIte]
    rw [← hs1]
    have hp : genX0 μ = 1 / s1 ^ 2 := by rw [genX0, hs12]
    rw [hp]
    have hμ' : μ = s1 ^ 2 - 1 := by linarith
    rw [hμ']
    field_simp
    ring
  · obtain ⟨hl, -, hη⟩ := genZeta_link hμ hx
    have hζne := genZeta_ne hμ hx hxp
    have hlne : genZeta μ x / μ ≠ 1 := by
      intro h; apply hζne; rw [div_eq_one_iff_eq hμ.ne'] at h; linarith
    have hη0 := symEta_ne_zero hpI hx hxp
    have hpow : (1 + μ) ^ (-(3 / 2 : ℝ)) = 1 / s1 ^ 3 := by
      rw [Real.rpow_neg h1.le, show (3 / 2 : ℝ) = 1 / 2 * ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_mul_natCast h1.le, ← Real.sqrt_eq_rpow, one_div, hs1]
    have hv : x - genX0 μ ≠ 0 := sub_ne_zero.2 hxp
    have hv' : genX0 μ - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxp)
    simp only [genH0f, symC0f, hxp, ↓reduceIte]
    rw [genH0, genC0G_of_ne hl hlne, hη, symC0, hpow, hq1, hq2, hq3]
    have hl1 : genZeta μ x / μ - 1 = (genZeta μ x - μ) / μ := by field_simp
    rw [hl1]
    generalize genZeta μ x = ζ at hζne ⊢
    generalize symEta (genX0 μ) x = η at hη0 ⊢
    generalize genX0 μ = p at hv hv' ⊢
    rw [← hsm2] at hζne ⊢
    have hv'' : p - x = -(x - p) := by ring
    rw [hv'']
    field_simp
    ring

theorem symC0f_bound {p M : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hM : ∀ x ∈ Ioo (0 : ℝ) 1, x ≠ p → |symC0 p x| ≤ M) :
    ∀ x ∈ Ioo (0 : ℝ) 1, |symC0f p x| ≤ M := by
  intro x hx
  by_cases hxp : x = p
  · have hv : symC0f p x = (1 - 2 * p) / (3 * Real.sqrt (p * (1 - p))) := by simp [symC0f, hxp]
    rw [hv]
    refine le_of_tendsto (dlmf_8_18_12 hp).abs ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (isOpen_Ioo.mem_nhds hp),
      self_mem_nhdsWithin] with y hy hne
    exact hM y hy hne
  · simp only [symC0f, hxp, ↓reduceIte]; exact hM x hx hxp

/-! ### DLMF 8.18.14 -/

/-- The combination of the two expansions. -/
theorem gen_combine {I Q T E cb cg h0 rN rb κ gi e1 e2 H g : ℝ}
    (h1 : |I - (T + E / rN * cb)| ≤ e1) (h2 : |Q - T - E / rb * cg| ≤ e2)
    (hh : h0 = cg - κ * cb) (hκ : 1 / rN = κ / rb) (hg : |gi - 1| ≤ g) (hH : |h0| ≤ H)
    (hE : 0 ≤ E) (hrb : 0 < rb) :
    |I - (Q - 1 / rb * gi * E * h0)| ≤ e1 + e2 + E / rb * (H * g) := by
  have e : I - (Q - 1 / rb * gi * E * h0) =
      (I - (T + E / rN * cb)) - (Q - T - E / rb * cg) + E / rb * (h0 * (gi - 1)) := by
    rw [show E / rN = E * (1 / rN) by ring, hκ, hh]; ring
  rw [e]
  have h3 : |E / rb * (h0 * (gi - 1))| ≤ E / rb * (H * g) := by
    have hH0 : 0 ≤ H := (abs_nonneg h0).trans hH
    rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hE hrb.le)]
    gcongr
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3)

theorem gen_final {E a b m δ δ' C1 C2 K rb : ℝ} (hE : 0 ≤ E) (ha : 0 < a) (hδ : 0 < δ)
    (hδ' : 0 < δ') (hb : δ * a ≤ b) (hm : δ' * a ≤ m) (hrb : Real.sqrt b ≤ rb) (hK : 0 ≤ K) :
    C1 * E * m ^ (-(3 / 2 : ℝ)) + C2 * E / (b * Real.sqrt b) +
        E / rb * (K * Real.sqrt (b / a) / b) ≤
      (|C1| / (δ' * Real.sqrt δ') + |C2| / (δ * Real.sqrt δ) + K / δ) * E *
        a ^ (-(3 / 2 : ℝ)) := by
  have hm0 : 0 < m := lt_of_lt_of_le (mul_pos hδ' ha) hm
  have hb0 : 0 < b := lt_of_lt_of_le (mul_pos hδ ha) hb
  rw [rpow_neg_three_halves ha, rpow_neg_three_halves hm0]
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hsδ' : 0 < Real.sqrt δ' := Real.sqrt_pos.2 hδ'
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb0
  have hsb' : Real.sqrt δ * Real.sqrt a ≤ Real.sqrt b := by
    rw [← Real.sqrt_mul hδ.le]; exact Real.sqrt_le_sqrt hb
  have hsm' : Real.sqrt δ' * Real.sqrt a ≤ Real.sqrt m := by
    rw [← Real.sqrt_mul hδ'.le]; exact Real.sqrt_le_sqrt hm
  have hD : δ * Real.sqrt δ * (a * Real.sqrt a) ≤ b * Real.sqrt b := by
    calc δ * Real.sqrt δ * (a * Real.sqrt a) = (δ * a) * (Real.sqrt δ * Real.sqrt a) := by ring
      _ ≤ b * Real.sqrt b := mul_le_mul hb hsb' (by positivity) hb0.le
  have hDm : δ' * Real.sqrt δ' * (a * Real.sqrt a) ≤ m * Real.sqrt m := by
    calc δ' * Real.sqrt δ' * (a * Real.sqrt a) = (δ' * a) * (Real.sqrt δ' * Real.sqrt a) := by
          ring
      _ ≤ m * Real.sqrt m := mul_le_mul hm hsm' (by positivity) hm0.le
  have hinv : 1 / (b * Real.sqrt b) ≤ 1 / (δ * Real.sqrt δ * (a * Real.sqrt a)) :=
    one_div_le_one_div_of_le (by positivity) hD
  have hinvm : 1 / (m * Real.sqrt m) ≤ 1 / (δ' * Real.sqrt δ' * (a * Real.sqrt a)) :=
    one_div_le_one_div_of_le (by positivity) hDm
  have t1 : C1 * E * (1 / (m * Real.sqrt m)) ≤
      |C1| * E * (1 / (δ' * Real.sqrt δ' * (a * Real.sqrt a))) := by
    have h2 : C1 * E ≤ |C1| * E := mul_le_mul_of_nonneg_right (le_abs_self _) hE
    calc C1 * E * (1 / (m * Real.sqrt m)) ≤ |C1| * E * (1 / (m * Real.sqrt m)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hinvm (by positivity)
  have t2 : C2 * E / (b * Real.sqrt b) ≤
      |C2| * E * (1 / (δ * Real.sqrt δ * (a * Real.sqrt a))) := by
    have h2 : C2 * E ≤ |C2| * E := mul_le_mul_of_nonneg_right (le_abs_self _) hE
    calc C2 * E / (b * Real.sqrt b) = C2 * E * (1 / (b * Real.sqrt b)) := by ring
      _ ≤ |C2| * E * (1 / (b * Real.sqrt b)) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv (by positivity)
  have t3 : E / rb * (K * Real.sqrt (b / a) / b) ≤ K * E * (1 / (δ * (a * Real.sqrt a))) := by
    have hrb0 : 0 < rb := lt_of_lt_of_le hsb hrb
    have hinvb : 1 / b ≤ 1 / (δ * a) := one_div_le_one_div_of_le (by positivity) hb
    rw [Real.sqrt_div hb0.le]
    calc E / rb * (K * (Real.sqrt b / Real.sqrt a) / b)
        ≤ E / Real.sqrt b * (K * (Real.sqrt b / Real.sqrt a) / b) := by gcongr
      _ = K * E / Real.sqrt a * (1 / b) := by field_simp
      _ ≤ K * E / Real.sqrt a * (1 / (δ * a)) :=
          mul_le_mul_of_nonneg_left hinvb (by positivity)
      _ = _ := by field_simp
  have e : (|C1| / (δ' * Real.sqrt δ') + |C2| / (δ * Real.sqrt δ) + K / δ) * E *
      (1 / (a * Real.sqrt a)) =
      |C1| * E * (1 / (δ' * Real.sqrt δ' * (a * Real.sqrt a))) +
        |C2| * E * (1 / (δ * Real.sqrt δ * (a * Real.sqrt a))) +
        K * E * (1 / (δ * (a * Real.sqrt a))) := by
    field_simp
  rw [e]
  exact add_le_add (add_le_add t1 t2) t3

theorem genX0_eq_symX0 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : genX0 (b / a) = symX0 a b := by
  rw [genX0, symX0]; field_simp

/-- 8.12.7 for `Q(b, aζ)`, in the variables of 8.18.9. -/
theorem genQ_expand {a b x C2 : ℝ} (ha0 : 0 < a) (hb : 0 < b) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hS : ∀ t : ℝ, 0 < t → |etaSR b t - gaussR b t / Real.sqrt (2 * π * b) * genC0G t| ≤
      C2 * gaussR b t / (b * Real.sqrt b)) :
    |incGammaUpperR b (a * genZeta (b / a) x) / Real.Gamma b -
      BZ.erfc (-(symEta (symX0 a b) x * Real.sqrt ((a + b) / 2))) / 2 -
      symE (a + b) (symX0 a b) x / Real.sqrt (2 * π * b) *
        genC0G (genZeta (b / a) x / (b / a))| ≤
      C2 * symE (a + b) (symX0 a b) x / (b * Real.sqrt b) := by
  have hμ0 : 0 < b / a := div_pos hb ha0
  have hpe := genX0_eq_symX0 ha0 hb
  have hpI := symX0_mem ha0 hb
  obtain ⟨hl, hsq, hη⟩ := genZeta_link hμ0 hx
  rw [hpe] at hsq hη
  have hS' := hS _ hl
  have hG : gaussR b (genZeta (b / a) x / (b / a)) = symE (a + b) (symX0 a b) x := by
    rw [gaussR_eq hl, hsq, symEta_sq hpI hx, symE]
    congr 1
    field_simp
  have hQ : incGammaUpperR b (a * genZeta (b / a) x) / Real.Gamma b =
      etaSR b (genZeta (b / a) x / (b / a)) +
        BZ.erfc (etaR (genZeta (b / a) x / (b / a)) * Real.sqrt (b / 2)) / 2 := by
    rw [etaSR, show b * (genZeta (b / a) x / (b / a)) = a * genZeta (b / a) x by field_simp]
    ring
  have hArg : etaR (genZeta (b / a) x / (b / a)) * Real.sqrt (b / 2) =
      -(symEta (symX0 a b) x * Real.sqrt ((a + b) / 2)) := by
    rw [hη, show (a + b) / 2 = (1 + b / a) / (b / a) * (b / 2) by field_simp,
      Real.sqrt_mul (div_pos (by linarith) hμ0).le]
    ring
  rw [hQ, hArg, ← hG]
  rw [hG] at hS' ⊢
  convert hS' using 2
  ring

theorem gen_kappa {a b : ℝ} (ha0 : 0 < a) (hb : 0 < b) :
    1 / Real.sqrt (2 * π * (a + b)) =
      Real.sqrt (b / a / (1 + b / a)) / Real.sqrt (2 * π * b) := by
  have hrb0 : 0 < Real.sqrt (2 * π * b) := Real.sqrt_pos.2 (by positivity)
  have hrN0 : 0 < Real.sqrt (2 * π * (a + b)) := Real.sqrt_pos.2 (by positivity)
  rw [div_eq_div_iff hrN0.ne' hrb0.ne', one_mul, ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

theorem genH0f_bound {δ a b x M0 Mb : ℝ} (hδ : 0 < δ) (ha0 : 0 < a) (hb : 0 < b)
    (hμ : δ ≤ b / a) (hx : x ∈ Ioo (0 : ℝ) 1) (hM00 : 0 ≤ M0) (hMb0 : 0 ≤ Mb)
    (hM0 : ∀ t : ℝ, 0 < t → |genC0G t| ≤ M0)
    (hMb : ∀ y ∈ Ioo (0 : ℝ) 1, y ≠ symX0 a b →
      |symC0 (symX0 a b) y| ≤ Mb / Real.sqrt (symX0 a b * (1 - symX0 a b))) :
    |genH0f (b / a) x| ≤
      (M0 / Real.sqrt δ + Mb * Real.sqrt (1 / δ + 1)) * Real.sqrt (b / a) := by
  have hμ0 : 0 < b / a := div_pos hb ha0
  have hpe := genX0_eq_symX0 ha0 hb
  have hpI := symX0_mem ha0 hb
  obtain ⟨hl, -, -⟩ := genZeta_link hμ0 hx
  have hS0 : 0 < symX0 a b * (1 - symX0 a b) := mul_pos hpI.1 (by linarith [hpI.2])
  have hs0 : 0 < Real.sqrt (symX0 a b * (1 - symX0 a b)) := Real.sqrt_pos.2 hS0
  have hκs : Real.sqrt (b / a / (1 + b / a)) =
      Real.sqrt (symX0 a b * (1 - symX0 a b)) * Real.sqrt (1 + b / a) := by
    rw [← Real.sqrt_mul hS0.le]
    congr 1
    unfold symX0; field_simp; ring
  have hsμ : Real.sqrt δ ≤ Real.sqrt (b / a) := Real.sqrt_le_sqrt hμ
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  rw [genH0f_eq hμ0 hx, hpe]
  have hc := symC0f_bound hpI hMb x hx
  have h1 : |genC0G (genZeta (b / a) x / (b / a))| ≤ M0 / Real.sqrt δ * Real.sqrt (b / a) := by
    refine (hM0 _ hl).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hsδ]
    exact mul_le_mul_of_nonneg_left hsμ hM00
  have h2 : |Real.sqrt (b / a / (1 + b / a)) * symC0f (symX0 a b) x| ≤
      Mb * Real.sqrt (1 / δ + 1) * Real.sqrt (b / a) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), hκs]
    have h3 : Real.sqrt (1 + b / a) ≤ Real.sqrt (1 / δ + 1) * Real.sqrt (b / a) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have : 1 ≤ 1 / δ * (b / a) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]; linarith
      nlinarith
    calc Real.sqrt (symX0 a b * (1 - symX0 a b)) * Real.sqrt (1 + b / a) *
          |symC0f (symX0 a b) x|
        ≤ Real.sqrt (symX0 a b * (1 - symX0 a b)) * Real.sqrt (1 + b / a) *
          (Mb / Real.sqrt (symX0 a b * (1 - symX0 a b))) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = Mb * Real.sqrt (1 + b / a) := by field_simp
      _ ≤ Mb * (Real.sqrt (1 / δ + 1) * Real.sqrt (b / a)) :=
          mul_le_mul_of_nonneg_left h3 hMb0
      _ = _ := by ring
  refine (abs_sub _ _).trans ?_
  rw [add_mul]
  exact add_le_add h1 h2

theorem gen_gi {b Cg : ℝ} (hb : 0 < b)
    (h : ‖((gammaStarR b : ℂ))⁻¹ - ∑ j ∈ Finset.range 1, invStirlingC j * (b : ℂ)⁻¹ ^ j‖ ≤
      Cg * b⁻¹ ^ 1) : |(gammaStarR b)⁻¹ - 1| ≤ |Cg| / b := by
  rw [Finset.sum_range_one, invStirlingC_zero, pow_zero, mul_one, pow_one] at h
  have e : ((gammaStarR b : ℂ))⁻¹ - 1 = (((gammaStarR b)⁻¹ - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs] at h
  refine h.trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

/-- **DLMF 8.18.14** (`k = 0`, `μ = b/a ≥ δ`): as `a → ∞`, uniformly for `x ∈ (0, 1)` and
`b ≥ δa`,
`I_x(a, b) = Q(b, aζ) − (2πb)^{−1/2}/Γ*(b) (x/x₀)^a((1 − x)/(1 − x₀))^b h₀(ζ, μ)
  + O((x/x₀)^a((1 − x)/(1 − x₀))^b a^{−3/2})`,
with `ζ` from 8.18.15 and `h₀` from 8.18.16 (its limiting value 8.18.17 at `x = x₀`). -/
theorem dlmf_8_18_14 {δ : ℝ} (hδ : 0 < δ) :
    ∃ C A₀ : ℝ, 0 < A₀ ∧ ∀ a b : ℝ, A₀ ≤ a → δ ≤ b / a →
      ∀ x ∈ Ioo (0 : ℝ) 1,
      |regIncBeta a b x - (incGammaUpperR b (a * genZeta (b / a) x) / Real.Gamma b -
          1 / Real.sqrt (2 * π * b) * (gammaStarR b)⁻¹ *
            ((x / symX0 a b) ^ a * ((1 - x) / (1 - symX0 a b)) ^ b) * genH0f (b / a) x)| ≤
        C * ((x / symX0 a b) ^ a * ((1 - x) / (1 - symX0 a b)) ^ b) * a ^ (-(3 / 2 : ℝ)) := by
  have h1δ : (0 : ℝ) < 1 + δ := by linarith
  have hδ' : 0 < δ / (1 + δ) := by positivity
  obtain ⟨C1, N0, hN0, h9⟩ := dlmf_8_18_9_uniform
  obtain ⟨C2, A2, hA2, hS⟩ := genS_bound
  obtain ⟨Cg, Rg, hRg, hg⟩ := inv_gammaStarR_expansion 1
  obtain ⟨M0, hM00, hM0⟩ := genC0G_bounded
  obtain ⟨Mb, hMb0, hMb⟩ := symC0_bound_unif
  refine ⟨|C1| / (δ / (1 + δ) * Real.sqrt (δ / (1 + δ))) + |C2| / (δ * Real.sqrt δ) +
      (M0 / Real.sqrt δ + Mb * Real.sqrt (1 / δ + 1)) * |Cg| / δ,
    max (N0 / (δ / (1 + δ))) (max A2 Rg / δ), lt_max_of_lt_left (by positivity), ?_⟩
  intro a b ha hμ x hx
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) (le_trans (le_max_left _ _) ha)
  have hμ0 : 0 < b / a := lt_of_lt_of_le hδ hμ
  have hb : 0 < b := by
    have := mul_pos hμ0 ha0; rwa [div_mul_cancel₀ _ ha0.ne'] at this
  have hbδ : δ * a ≤ b := by
    have := mul_le_mul_of_nonneg_right hμ ha0.le
    rwa [div_mul_cancel₀ _ ha0.ne'] at this
  have hbA : max A2 Rg ≤ b := by
    have := (le_max_right (N0 / (δ / (1 + δ))) _).trans ha
    rw [div_le_iff₀ hδ] at this
    linarith [mul_comm a δ]
  have hpI := symX0_mem ha0 hb
  have hmδ : δ / (1 + δ) * a ≤ a * b / (a + b) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ h1δ (by positivity)]
    nlinarith [mul_nonneg ha0.le (sub_nonneg.2 hbδ)]
  have hmN : N0 ≤ a * b / (a + b) := by
    have := (le_max_left _ (max A2 Rg / δ)).trans ha
    rw [div_le_iff₀ hδ'] at this
    linarith [mul_comm a (δ / (1 + δ))]
  have h9' := h9 a b ha0 hb hmN x hx
  have hEr := symE_eq_rpow ha0 hb hx
  have h2 := genQ_expand ha0 hb hx (hS b ((le_max_left _ _).trans hbA))
  have hgi := gen_gi hb (hg b ((le_max_right _ _).trans hbA))
  have hH := genH0f_bound hδ ha0 hb hμ hx hM00 hMb0 hM0
    (fun y hy hyp => (hMb _ hpI y hy hyp).1)
  have hrb0 : 0 < Real.sqrt (2 * π * b) := Real.sqrt_pos.2 (by positivity)
  rw [← hEr] at h9' ⊢
  have hcomb := gen_combine h9' h2
    (by rw [genH0f_eq hμ0 hx, genX0_eq_symX0 ha0 hb]) (gen_kappa ha0 hb) hgi hH
    (symE_pos _ _ _).le hrb0
  refine hcomb.trans ?_
  have hfin := gen_final (C1 := C1) (C2 := C2) (m := a * b / (a + b))
    (symE_pos (a + b) (symX0 a b) x).le ha0 hδ hδ' hbδ hmδ
    (Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three] : b ≤ 2 * π * b))
    (K := (M0 / Real.sqrt δ + Mb * Real.sqrt (1 / δ + 1)) * |Cg|) (by positivity)
  refine le_trans (le_of_eq ?_) hfin
  ring

end Azurite.DLMF
