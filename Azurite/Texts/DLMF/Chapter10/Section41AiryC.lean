/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxEnv
public import Azurite.Texts.DLMF.Chapter10.Section20CxReg
public import Azurite.Texts.DLMF.Chapter10.Section40Prod
public import Azurite.Texts.DLMF.Chapter10.Section41Large

@[expose] public section

/-!
# Coordinates and the matching identity for DLMF §10.41(v)

For `z = eʷ`, `|ph z| < π`, `|z|` large, put `Ξ = (z² − 1)^{½} − arcsec z` (`= (2/3)(−ζ)^{3/2}`, 10.20.3) and `c = ((3/2)Ξ)^{1/3}`
(`airc`), continued from `z > 1`. Then `ζ = −c²`, `q = (ζ/(1 − z²))^{½} = c(z² − 1)^{−½}` and `r^{−1} = q^{½}` explicitly
(`airc_facts`, by the identity theorem on a half-strip), and `|c|³` is comparable with `|z|`.

`match_trunc`: DLMF's coefficients `A_k`, `B_k` (10.20.10, 10.20.11) are defined so that the Airy series times `∑A_kν^{−2k}`,
`∑B_kν^{−2k−1}` is `∑U_k(p)ν^{−k}` formally (`ufMatch`). Evaluated at `ζ^{½} = ±ic` and truncated, the remainder is
`O(z^{−2ℓ−2})`, because every term of formal order `ν^{−m}` is `O(z^{−m})`.
-/

open Complex Set Filter Topology
open scoped Real

namespace Azurite.DLMF

/-! ### The matching identity, evaluated -/

/-- Evaluation of `ℝ[w, w⁻¹, p]` at `w = w₀`, `p = q/w₀`. -/
noncomputable def evW (w₀ q : ℂ) (h : w₀ ≠ 0) : UfQ →+* ℂ :=
  Ideal.Quotient.lift _ (MvPolynomial.aeval (R := ℝ) ![w₀, w₀⁻¹, q / w₀]).toRingHom fun a ha => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, ufRel, map_sub, MvPolynomial.aeval_X,
      map_one, Matrix.cons_val_zero, Matrix.cons_val_one, mul_inv_cancel₀ h, sub_self, mul_zero]

section Ev

variable {w₀ q : ℂ} (h : w₀ ≠ 0)

theorem evW_algebraMap (r : ℝ) : evW w₀ q h (algebraMap ℝ UfQ r) = r := by
  rw [← uf_mk_C]; simp [evW]

theorem evW_W : evW w₀ q h ufW = w₀ := by simp [evW, ufW]

theorem evW_Y : evW w₀ q h ufY = w₀⁻¹ := by simp [evW, ufY]

theorem evW_P : evW w₀ q h ufP = q / w₀ := by simp [evW, ufP]

theorem evW_aeval (k : ℕ) : evW w₀ q h (Polynomial.aeval ufP (debyeUPoly k)) = debyeUC k (q / w₀) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, evW_P, debyeUC, Polynomial.eval_map]
  congr 1
  ext r; exact evW_algebraMap h r

theorem evW_ueι {z : ℂ} (hζ : zetaCut z ≠ 0) (hw : w₀ ^ 2 = zetaCut z) (F : UfQ) :
    evW w₀ (qCut z) h (ueι F) = ueEvC z hζ F := by
  suffices (evW w₀ (qCut z) h).comp ueι = ueEvC z hζ from congrArg (· F) this
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_)
  · simp only [RingHom.comp_apply]
    rw [uf_mk_C, ueι_algebraMap, ← uf_mk_C]; simp [evW, ueEvC]
  · simp only [RingHom.comp_apply]
    fin_cases i
    · show evW w₀ (qCut z) h (ueι ufW) = ueEvC z hζ ufW
      rw [ueι_W, map_pow, evW_W, hw]; simp [ueEvC, ufW, ucPt]
    · show evW w₀ (qCut z) h (ueι ufY) = ueEvC z hζ ufY
      rw [ueι_Y, map_pow, evW_Y, inv_pow, hw]; simp [ueEvC, ufY, ucPt]
    · show evW w₀ (qCut z) h (ueι ufP) = ueEvC z hζ ufP
      rw [ueι_P, map_mul, evW_W, evW_P]; simp [ueEvC, ufP, ucPt]; field_simp

theorem evW_Ak {z : ℂ} (hζ : zetaCut z ≠ 0) (hw : w₀ ^ 2 = zetaCut z) (k : ℕ) :
    evW w₀ (qCut z) h (ufAk k) = ucA k z ∧ evW w₀ (qCut z) h (ufBk k) = ucB k z := by
  rw [← ueι_ueA, ← ueι_ueB, evW_ueι h hζ hw, evW_ueι h hζ hw, ucA, ucB, ucFun_eq hζ, ucFun_eq hζ]
  exact ⟨rfl, rfl⟩

/-- `(−1)^su_sξ^{−s}`, `ξ = (2/3)w₀³`. -/
noncomputable def serA (w₀ : ℂ) (s : ℕ) : ℂ := (ufAc s : ℂ) * w₀⁻¹ ^ (3 * s)

/-- `(−1)^sv_sξ^{−s}`. -/
noncomputable def serB (w₀ : ℂ) (s : ℕ) : ℂ := (ufBc s : ℂ) * w₀⁻¹ ^ (3 * s)

/-- `∑A_kε^{2k}` as a sequence. -/
noncomputable def seqA (A : ℕ → ℂ) (n : ℕ) : ℂ := if Even n then A (n / 2) else 0

/-- `∑w₀B_kε^{2k+1}` as a sequence. -/
noncomputable def seqB (w₀ : ℂ) (B : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => w₀ * if Even n then B (n / 2) else 0

theorem match_coeff (m : ℕ) :
    convC (serA w₀) (seqA fun k => evW w₀ q h (ufAk k)) m - convC (serB w₀) (seqB w₀ fun k => evW w₀ q h (ufBk k)) m =
      debyeUC m (q / w₀) := by
  have e1 : PowerSeries.X * PowerSeries.C ufW * ufB * ufBB = ufB * (PowerSeries.X * (PowerSeries.C ufW * ufBB)) := by ring
  have hm0 := congrArg (PowerSeries.coeff m) ufMatch
  rw [e1, map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_mul] at hm0
  have hm := congrArg (evW w₀ q h) hm0
  simp only [map_sub, map_sum, map_mul] at hm
  have hU : evW w₀ q h (PowerSeries.coeff m ufU) = debyeUC m (q / w₀) := by
    rw [ufU, PowerSeries.coeff_mk, evW_aeval]
  rw [hU] at hm
  rw [← hm, convC, convC]
  have a1 : ∀ s, evW w₀ q h (PowerSeries.coeff s ufA) = serA w₀ s := fun s => by
    rw [ufA, PowerSeries.coeff_mk, map_mul, map_pow, evW_algebraMap, evW_Y, serA]
  have b1 : ∀ s, evW w₀ q h (PowerSeries.coeff s ufB) = serB w₀ s := fun s => by
    rw [ufB, PowerSeries.coeff_mk, map_mul, map_pow, evW_algebraMap, evW_Y, serB]
  have a2 : ∀ s, evW w₀ q h (PowerSeries.coeff s ufAA) = seqA (fun k => evW w₀ q h (ufAk k)) s := fun s => by
    rw [ufAA, PowerSeries.coeff_mk, seqA]; split_ifs <;> simp
  have b2 : ∀ s, evW w₀ q h (PowerSeries.coeff s (PowerSeries.X * (PowerSeries.C ufW * ufBB))) =
      seqB w₀ (fun k => evW w₀ q h (ufBk k)) s := fun s => by
    cases s with
    | zero => rw [PowerSeries.coeff_zero_X_mul, map_zero, seqB]
    | succ s =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, map_mul, evW_W, ufBB, PowerSeries.coeff_mk, seqB]
      split_ifs <;> simp
  simp only [a1, b1, a2, b2]

end Ev

/-! ### Sizes and truncation -/

/-- Truncated products of sequences with `|α_i|, |β_i| ≤ K/ρ^i`. -/
theorem trunc_conv {α β : ℕ → ℂ} {K ρ : ℝ} {L : ℕ} (hρ : 1 ≤ ρ) (hα : ∀ i < L, ‖α i‖ ≤ K / ρ ^ i)
    (hβ : ∀ i < L, ‖β i‖ ≤ K / ρ ^ i) :
    ‖(∑ i ∈ Finset.range L, α i) * (∑ i ∈ Finset.range L, β i) - ∑ m ∈ Finset.range L, convC α β m‖ ≤
      (L * L * (K * K)) / ρ ^ L := by
  have hρ0 : 0 < ρ := by linarith
  have hρc : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ0.ne'
  have hn : ‖(ρ : ℂ)‖ = ρ := by rw [norm_real, Real.norm_of_nonneg hρ0.le]
  have h := norm_cauchy_trunc_complex (fun i => α i * (ρ : ℂ) ^ i) (fun i => β i * (ρ : ℂ) ^ i) L (ζ := (ρ : ℂ)) (by rwa [hn])
  have e : ∀ (x : ℂ) (i : ℕ), x * (ρ : ℂ) ^ i / (ρ : ℂ) ^ i = x := fun x i => mul_div_cancel_right₀ _ (pow_ne_zero _ hρc)
  have ec : ∀ m, convC (fun i => α i * (ρ : ℂ) ^ i) (fun i => β i * (ρ : ℂ) ^ i) m = convC α β m * (ρ : ℂ) ^ m := fun m => by
    rw [convC, convC, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.mem_antidiagonal.1 hx, pow_add]; ring
  simp only [ec, e, hn] at h
  refine h.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have hb : ∀ {γ : ℕ → ℂ}, (∀ i < L, ‖γ i‖ ≤ K / ρ ^ i) → ∀ i ∈ Finset.range L, ‖γ i * (ρ : ℂ) ^ i‖ ≤ K := fun hγ i hi => by
    rw [norm_mul, norm_pow, hn]
    calc _ ≤ K / ρ ^ i * ρ ^ i := mul_le_mul_of_nonneg_right (hγ i (Finset.mem_range.1 hi)) (by positivity)
      _ = K := by field_simp
  calc _ ≤ ∑ _k ∈ Finset.range L, ∑ _s ∈ Finset.range L, K * K := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
        exact mul_le_mul (hb hα i hi) (hb hβ j hj) (norm_nonneg _) ((norm_nonneg _).trans (hb hα i hi))
    _ = _ := by simp; ring

/-- The four sequences at `|w₀^{−1}|³ ≤ 2/ρ`, `|q/w₀| ≤ 2/ρ`: the term of formal order `m` is `O(ρ^{−m})`. -/
theorem exists_seq_bounds (L : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (ρ : ℝ) (w₀ q : ℂ) (h : w₀ ≠ 0), 1 ≤ ρ → ‖w₀⁻¹‖ ^ 3 ≤ 2 / ρ →
    ‖q / w₀‖ ≤ 2 / ρ → ∀ i < L, ‖serA w₀ i‖ ≤ K / ρ ^ i ∧ ‖serB w₀ i‖ ≤ K / ρ ^ i ∧
      ‖seqA (fun k => evW w₀ q h (ufAk k)) i‖ ≤ K / ρ ^ i ∧ ‖seqB w₀ (fun k => evW w₀ q h (ufBk k)) i‖ ≤ K / ρ ^ i := by
  choose M hM0 hM using fun k => exists_debyeUC_pow_bound k 2
  -- products `y^{3j}U_n(p)`
  have key : ∀ (ρ : ℝ) (w₀ q : ℂ), 1 ≤ ρ → ‖w₀⁻¹‖ ^ 3 ≤ 2 / ρ → ‖q / w₀‖ ≤ 2 / ρ → ∀ (c : ℝ) (j n : ℕ),
      ‖(c : ℂ) * w₀⁻¹ ^ (3 * j) * debyeUC n (q / w₀)‖ ≤ |c| * M n * 2 ^ (j + n) / ρ ^ (j + n) := fun ρ w₀ q hρ h1 h2 c j n => by
    have hp2 : ‖q / w₀‖ ≤ 2 := h2.trans (div_le_self (by norm_num) hρ)
    rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, norm_pow, pow_mul]
    calc |c| * (‖w₀⁻¹‖ ^ 3) ^ j * ‖debyeUC n (q / w₀)‖ ≤ |c| * (2 / ρ) ^ j * (M n * (2 / ρ) ^ n) := by
          have := (hM n _ hp2).1
          have h3 : ‖debyeUC n (q / w₀)‖ ≤ M n * (2 / ρ) ^ n :=
            this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 n) (hM0 n))
          gcongr
      _ = _ := by rw [div_pow, div_pow, pow_add, pow_add]; field_simp
  have one : ∀ (i : ℕ), ∃ K : ℝ, 0 ≤ K ∧ ∀ (ρ : ℝ) (w₀ q : ℂ) (h : w₀ ≠ 0), 1 ≤ ρ → ‖w₀⁻¹‖ ^ 3 ≤ 2 / ρ →
      ‖q / w₀‖ ≤ 2 / ρ → ‖serA w₀ i‖ ≤ K / ρ ^ i ∧ ‖serB w₀ i‖ ≤ K / ρ ^ i ∧
      ‖seqA (fun k => evW w₀ q h (ufAk k)) i‖ ≤ K / ρ ^ i ∧ ‖seqB w₀ (fun k => evW w₀ q h (ufBk k)) i‖ ≤ K / ρ ^ i := by
    intro i
    set K₁ := |ufAc i| * 2 ^ i
    set K₂ := |ufBc i| * 2 ^ i
    set K₃ := ∑ j ∈ Finset.range (i + 1), |(3 / 2) ^ j * airyV j| * M (i - j) * 2 ^ i
    set K₄ := ∑ j ∈ Finset.range (i + 1), |(3 / 2) ^ j * airyU j| * M (i - j) * 2 ^ i
    have p1 : 0 ≤ K₁ := by positivity
    have p2 : 0 ≤ K₂ := by positivity
    have p3 : 0 ≤ K₃ := Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (abs_nonneg _) (hM0 _)) (by positivity)
    have p4 : 0 ≤ K₄ := Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (abs_nonneg _) (hM0 _)) (by positivity)
    refine ⟨K₁ + K₂ + K₃ + K₄, by positivity, fun ρ w₀ q h hρ h1 h2 => ?_⟩
    have hρ0 : 0 < ρ := by linarith
    have up : ∀ {x k : ℝ}, x ≤ k / ρ ^ i → k ≤ K₁ + K₂ + K₃ + K₄ → x ≤ (K₁ + K₂ + K₃ + K₄) / ρ ^ i := fun hx hk =>
      hx.trans (div_le_div_of_nonneg_right hk (by positivity))
    have ser : ∀ c : ℝ, ‖(c : ℂ) * w₀⁻¹ ^ (3 * i)‖ ≤ |c| * 2 ^ i / ρ ^ i := fun c => by
      rw [norm_mul, norm_real, Real.norm_eq_abs, norm_pow, pow_mul, mul_div_assoc, ← div_pow]
      gcongr
    refine ⟨up (ser _) (by linarith), up (ser _) (by linarith), ?_, ?_⟩
    · rw [seqA]
      split_ifs with he
      · obtain ⟨k, rfl⟩ := he.two_dvd
        rw [Nat.mul_div_cancel_left _ two_pos]
        refine up (k := K₃) ?_ (by linarith)
        rw [ufAk, map_sum, Finset.sum_div]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        rw [map_mul, map_mul, map_pow, evW_algebraMap, evW_Y, evW_aeval]
        have hj' : j + (2 * k - j) = 2 * k := by have := Finset.mem_range.1 hj; omega
        have := key ρ w₀ q hρ h1 h2 ((3 / 2) ^ j * airyV j) j (2 * k - j)
        rwa [hj'] at this
      · rw [norm_zero]; positivity
    · rcases i with _ | n
      · rw [seqB, norm_zero]; positivity
      · rw [seqB]
        split_ifs with he
        · obtain ⟨k, rfl⟩ := he.two_dvd
          rw [Nat.mul_div_cancel_left _ two_pos]
          refine up (k := K₄) ?_ (by linarith)
          rw [ufBk, map_neg, map_mul, evW_Y, mul_neg, mul_inv_cancel_left₀ h, norm_neg, map_sum, Finset.sum_div]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
          rw [map_mul, map_mul, map_pow, evW_algebraMap, evW_Y, evW_aeval]
          have hj' : j + (2 * k + 1 - j) = 2 * k + 1 := by have := Finset.mem_range.1 hj; omega
          have := key ρ w₀ q hρ h1 h2 ((3 / 2) ^ j * airyU j) j (2 * k + 1 - j)
          rwa [hj'] at this
        · rw [mul_zero, norm_zero]; positivity
  choose K hK0 hK using one
  refine ⟨∑ i ∈ Finset.range L, K i, Finset.sum_nonneg fun i _ => hK0 i, fun ρ w₀ q h hρ h1 h2 i hi => ?_⟩
  have hle : K i ≤ ∑ i ∈ Finset.range L, K i := Finset.single_le_sum (fun i _ => hK0 i) (Finset.mem_range.2 hi)
  have up : ∀ {x : ℝ}, x ≤ K i / ρ ^ i → x ≤ (∑ i ∈ Finset.range L, K i) / ρ ^ i := fun hx =>
    hx.trans (div_le_div_of_nonneg_right hle (by positivity))
  obtain ⟨a, b, c, d⟩ := hK i ρ w₀ q h hρ h1 h2
  exact ⟨up a, up b, up c, up d⟩

/-- `∑_{j<2(ℓ+1)}` of the two sequences. -/
theorem sum_seqs (w₀ : ℂ) (A B : ℕ → ℂ) {c : ℂ} (hc : c ≠ 0) (ℓ : ℕ) :
    ∑ j ∈ Finset.range (2 * (ℓ + 1)), seqA A j / c ^ j = ∑ k ∈ Finset.range (ℓ + 1), A k / c ^ (2 * k) ∧
    ∑ j ∈ Finset.range (2 * (ℓ + 1)), seqB w₀ B j / c ^ j = w₀ / c * ∑ k ∈ Finset.range (ℓ + 1), B k / c ^ (2 * k) := by
  constructor
  · rw [sum_range_two_mul_split]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [seqA, seqA, ite_eq_left (even_two_mul k), ite_eq_right (by simp), Nat.mul_div_cancel_left _ two_pos, zero_div, add_zero]
  · rw [sum_range_two_mul_split, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h0 : seqB w₀ B (2 * k) = 0 := by
      rcases k with _ | k
      · rfl
      · rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, seqB, ite_eq_right (by simp), mul_zero]
    rw [h0, seqB, ite_eq_left (even_two_mul k), Nat.mul_div_cancel_left _ two_pos, zero_div, zero_add, pow_succ]
    field_simp

/-- **The truncated matching identity**: `(∑_{s<L}a_sν^{−s})(∑_{k≤ℓ}A_kν^{−2k}) − (w₀/ν)(∑_{s<L}b_sν^{−s})(∑_{k≤ℓ}B_kν^{−2k})
= ∑_{m<L}U_m(p)ν^{−m} + O(ρ^{−L})`, `L = 2ℓ + 2`, for fixed `ν > 0`. -/
theorem match_trunc {ν : ℝ} (hν : 0 < ν) (ℓ : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (ρ : ℝ) (w₀ q : ℂ) (h : w₀ ≠ 0), 1 ≤ ρ →
    ‖w₀⁻¹‖ ^ 3 ≤ 2 / ρ → ‖q / w₀‖ ≤ 2 / ρ →
    ‖(∑ s ∈ Finset.range (2 * (ℓ + 1)), serA w₀ s / (ν : ℂ) ^ s) *
        (∑ k ∈ Finset.range (ℓ + 1), evW w₀ q h (ufAk k) / (ν : ℂ) ^ (2 * k)) -
      (∑ s ∈ Finset.range (2 * (ℓ + 1)), serB w₀ s / (ν : ℂ) ^ s) *
        (w₀ / ν * ∑ k ∈ Finset.range (ℓ + 1), evW w₀ q h (ufBk k) / (ν : ℂ) ^ (2 * k)) -
      ∑ m ∈ Finset.range (2 * (ℓ + 1)), debyeUC m (q / w₀) / (ν : ℂ) ^ m‖ ≤ K / ρ ^ (2 * (ℓ + 1)) ∧
    ‖∑ s ∈ Finset.range (2 * (ℓ + 1)), serA w₀ s / (ν : ℂ) ^ s‖ ≤ K ∧
    ‖∑ s ∈ Finset.range (2 * (ℓ + 1)), serB w₀ s / (ν : ℂ) ^ s‖ ≤ K ∧
    ‖∑ k ∈ Finset.range (ℓ + 1), evW w₀ q h (ufAk k) / (ν : ℂ) ^ (2 * k)‖ ≤ K ∧
    ‖w₀ / ν * ∑ k ∈ Finset.range (ℓ + 1), evW w₀ q h (ufBk k) / (ν : ℂ) ^ (2 * k)‖ ≤ K ∧
    ‖w₀ * evW w₀ q h (ufBk ℓ)‖ ≤ K / ρ ^ (2 * ℓ + 1) := by
  set L := 2 * (ℓ + 1) with hL
  obtain ⟨K, hK0, hK⟩ := exists_seq_bounds L
  have hνc : (ν : ℂ) ≠ 0 := ofReal_ne_zero.2 hν.ne'
  -- absorb the powers of `ν`
  set N : ℝ := (1 + 1 / ν) ^ L with hN
  have hN1 : 1 ≤ N := one_le_pow₀ (by have : 0 < 1 / ν := by positivity
                                      linarith)
  have hνp : ∀ i < L, 1 / ν ^ i ≤ N := fun i hi => by
    rw [← one_div_pow]
    calc (1 / ν) ^ i ≤ (1 + 1 / ν) ^ i := pow_le_pow_left₀ (by positivity) (by linarith) i
      _ ≤ N := pow_le_pow_right₀ (by have : 0 < 1 / ν := by positivity
                                     linarith) hi.le
  have hKN : 0 ≤ K * N := by positivity
  refine ⟨2 * (L * L * (K * N * (K * N))) + L * (K * N) + K, by positivity, fun ρ w₀ q h hρ h1 h2 => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have b := hK ρ w₀ q h hρ h1 h2
  have dv : ∀ {x : ℂ} {i : ℕ}, i < L → ‖x‖ ≤ K / ρ ^ i → ‖x / (ν : ℂ) ^ i‖ ≤ K * N / ρ ^ i := fun {x i} hi hx => by
    rw [norm_div, norm_pow, norm_real, Real.norm_of_nonneg hν.le, div_eq_mul_one_div]
    calc _ ≤ K / ρ ^ i * N := mul_le_mul hx (hνp i hi) (by positivity) (by positivity)
      _ = _ := by ring
  set A := fun k => evW w₀ q h (ufAk k)
  set B := fun k => evW w₀ q h (ufBk k)
  obtain ⟨s1, s2⟩ := sum_seqs w₀ A B hνc ℓ
  have t1 := trunc_conv (α := fun s => serA w₀ s / (ν : ℂ) ^ s) (β := fun s => seqA A s / (ν : ℂ) ^ s) hρ
    (fun i hi => dv hi (b i hi).1) (fun i hi => dv hi (b i hi).2.2.1)
  have t2 := trunc_conv (α := fun s => serB w₀ s / (ν : ℂ) ^ s) (β := fun s => seqB w₀ B s / (ν : ℂ) ^ s) hρ
    (fun i hi => dv hi (b i hi).2.1) (fun i hi => dv hi (b i hi).2.2.2)
  have cv : ∀ (α β : ℕ → ℂ) (m : ℕ), convC (fun s => α s / (ν : ℂ) ^ s) (fun s => β s / (ν : ℂ) ^ s) m =
      convC α β m / (ν : ℂ) ^ m := fun α β m => by
    rw [convC, convC, Finset.sum_div]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.mem_antidiagonal.1 hx, pow_add]; field_simp
  simp only [cv] at t1 t2
  rw [s1] at t1
  rw [s2] at t2
  have sb : ∀ {γ : ℕ → ℂ}, (∀ i < L, ‖γ i‖ ≤ K / ρ ^ i) → ‖∑ s ∈ Finset.range L, γ s / (ν : ℂ) ^ s‖ ≤ L * (K * N) := fun hγ => by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi => ?_).trans (le_of_eq (by simp : ∑ _i ∈ Finset.range L, K * N = L * (K * N))))
    exact (dv (Finset.mem_range.1 hi) (hγ i (Finset.mem_range.1 hi))).trans (div_le_self hKN (one_le_pow₀ hρ))
  have big : (L : ℝ) * (K * N) ≤ 2 * (L * L * (K * N * (K * N))) + L * (K * N) + K := by
    have : 0 ≤ 2 * ((L : ℝ) * L * (K * N * (K * N))) := by positivity
    linarith
  refine ⟨?_, (sb fun i hi => (b i hi).1).trans big, (sb fun i hi => (b i hi).2.1).trans big, ?_, ?_, ?_⟩
  · have hm : ∑ m ∈ Finset.range L, debyeUC m (q / w₀) / (ν : ℂ) ^ m =
        ∑ m ∈ Finset.range L, convC (serA w₀) (seqA A) m / (ν : ℂ) ^ m -
          ∑ m ∈ Finset.range L, convC (serB w₀) (seqB w₀ B) m / (ν : ℂ) ^ m := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => by rw [← match_coeff h m, sub_div]
    rw [hm]
    set X₁ := (∑ s ∈ Finset.range L, serA w₀ s / (ν : ℂ) ^ s) * ∑ k ∈ Finset.range (ℓ + 1), A k / (ν : ℂ) ^ (2 * k)
    set X₂ := (∑ s ∈ Finset.range L, serB w₀ s / (ν : ℂ) ^ s) * (w₀ / ν * ∑ k ∈ Finset.range (ℓ + 1), B k / (ν : ℂ) ^ (2 * k))
    calc _ = ‖(X₁ - ∑ m ∈ Finset.range L, convC (serA w₀) (seqA A) m / (ν : ℂ) ^ m) -
          (X₂ - ∑ m ∈ Finset.range L, convC (serB w₀) (seqB w₀ B) m / (ν : ℂ) ^ m)‖ := by congr 1; ring
      _ ≤ (L * L * (K * N * (K * N))) / ρ ^ L + (L * L * (K * N * (K * N))) / ρ ^ L := (norm_sub_le _ _).trans (add_le_add t1 t2)
      _ = 2 * (L * L * (K * N * (K * N))) / ρ ^ L := by ring
      _ ≤ _ := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have : 0 ≤ (L : ℝ) * (K * N) := by positivity
        linarith
  · rw [← s1]; exact (sb fun i hi => (b i hi).2.2.1).trans big
  · rw [← s2]; exact (sb fun i hi => (b i hi).2.2.2).trans big
  · have h3 := (b (2 * ℓ + 1) (by omega)).2.2.2
    rw [seqB, ite_eq_left (even_two_mul ℓ), Nat.mul_div_cancel_left _ two_pos] at h3
    refine h3.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have : 0 ≤ 2 * ((L : ℝ) * L * (K * N * (K * N))) + L * (K * N) := by positivity
    linarith

/-! ### The coordinate `c` -/

/-- `Ξ/z` as a function of `t = 1/z`. -/
noncomputable def airG (t : ℂ) : ℂ := debyeRt (I * t) - I * t * log (I * t + debyeRt (I * t)) - π / 2 * t

/-- What is needed of `t = 1/z`. -/
def AirGood (t : ℂ) : Prop := AnalyticAt ℂ airG t ∧ ‖airG t - 1‖ < 1 / 2 ∧ ‖t‖ < 1 / 2 ∧ I * t + debyeRt (I * t) ∈ slitPlane

theorem analyticAt_airG : AnalyticAt ℂ airG 0 := by
  have hI : AnalyticAt ℂ (fun t : ℂ => I * t) 0 := analyticAt_const.mul analyticAt_id
  have h1 : AnalyticAt ℂ (fun t : ℂ => debyeRt (I * t)) 0 :=
    (analyticAt_debyeRt _ : AnalyticAt ℂ debyeRt 0).comp_of_eq hI (mul_zero I)
  exact (h1.sub (hI.mul ((hI.add h1).clog (by simp [debyeRt_zero])))).sub (analyticAt_const.mul analyticAt_id)

theorem airG_zero : airG 0 = 1 := by simp [airG, debyeRt_zero]

theorem exists_airGood : ∃ R : ℝ, 1 ≤ R ∧ ∀ w : ℂ, R ≤ w.re → AirGood (cexp (-w)) := by
  have hc : ContinuousAt (fun t : ℂ => I * t + debyeRt (I * t)) 0 := by
    have : ContinuousAt debyeRt (I * 0) := by rw [mul_zero]; exact (analyticAt_debyeRt _).continuousAt
    exact (continuousAt_const.mul continuousAt_id).add (ContinuousAt.comp' this (continuousAt_const.mul continuousAt_id))
  have h2 : ∀ᶠ t in 𝓝 (0 : ℂ), ‖airG t - 1‖ < 1 / 2 := by
    have := (analyticAt_airG.continuousAt.sub (continuousAt_const (y := (1 : ℂ)))).norm
    refine this.eventually (gt_mem_nhds ?_)
    simp [airG_zero]
  exact tendsto_exp_neg_zero ((analyticAt_airG.eventually_analyticAt.and (h2.and ((show ∀ᶠ t in 𝓝 (0 : ℂ), ‖t‖ < 1 / 2 from
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by simp))).and
      (hc.eventually (isOpen_slitPlane.mem_nhds (by simp [debyeRt_zero])))))))

/-- Beyond `|z| = e^{airR}` the coordinates are regular. -/
noncomputable def airR : ℝ := Classical.choose exists_airGood

theorem airR_spec : 1 ≤ airR ∧ ∀ w : ℂ, airR ≤ w.re → AirGood (cexp (-w)) := Classical.choose_spec exists_airGood

/-- The half-strip. -/
def airS : Set ℂ := {w | airR < w.re ∧ |w.im| < π}

theorem isOpen_airS : IsOpen airS :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt (continuous_abs.comp continuous_im) continuous_const)

theorem convex_airS : Convex ℝ airS := by
  have e : airS = {w : ℂ | airR < w.re} ∩ ({w : ℂ | -π < w.im} ∩ {w : ℂ | w.im < π}) := by
    ext w; simp [airS, abs_lt]
  rw [e]
  exact (convex_halfSpace_re_gt _).inter ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))

theorem ofReal_mem_airS {x : ℝ} (hx : airR < x) : (x : ℂ) ∈ airS := ⟨by simpa using hx, by simp [Real.pi_pos]⟩

/-- Identity theorem on the half-strip, from the real axis. -/
theorem airS_identity {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f airS) (hg : DifferentiableOn ℂ g airS)
    (h : ∀ x : ℝ, airR < x → f x = g x) : EqOn f g airS := by
  have hx₀ : ((airR + 1 : ℝ) : ℂ) ∈ airS := ofReal_mem_airS (by linarith)
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (hf.analyticOnNhd isOpen_airS) (hg.analyticOnNhd isOpen_airS)
    convex_airS.isPreconnected hx₀ ?_
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (airR + 1)) (𝓝[≠] ((airR + 1 : ℝ) : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun x hx h => hx (Complex.ofReal_injective h)⟩
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (show airR < airR + 1 by linarith))] with x hx
  exact h x hx

/-- `ln c = (ln(3/2) + w + ln(Ξ/z))/3`. -/
noncomputable def airL (w : ℂ) : ℂ := (Real.log (3 / 2) + w + log (airG (cexp (-w)))) / 3

/-- `c = ((3/2)Ξ)^{1/3}`. -/
noncomputable def airc (w : ℂ) : ℂ := cexp (airL w)

/-- `(z² − 1)^{−½}` as a function of `t = 1/z`. -/
noncomputable def airPt (t : ℂ) : ℂ := t * (1 - t ^ 2) ^ (-1 / 2 : ℂ)

theorem airG_mem {t : ℂ} (h : AirGood t) : airG t ∈ slitPlane ∧ 1 / 2 ≤ ‖airG t‖ ∧ ‖airG t‖ ≤ 3 / 2 := by
  have h1 := h.2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_slitPlane_iff]; left
    have := (abs_lt.1 ((abs_re_le_norm (airG t - 1)).trans_lt h1)).1
    rw [sub_re, one_re] at this; linarith
  · have := norm_sub_norm_le (1 : ℂ) (1 - airG t)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at this; linarith
  · have := norm_add_le (airG t - 1) 1
    rw [sub_add_cancel, norm_one] at this; linarith

theorem one_sub_sq_mem {t : ℂ} (h : ‖t‖ < 1 / 2) : 1 - t ^ 2 ∈ slitPlane ∧ 3 / 4 ≤ ‖1 - t ^ 2‖ := by
  have h1 : ‖t ^ 2‖ < 1 / 4 := by rw [norm_pow]; nlinarith [norm_nonneg t]
  constructor
  · rw [mem_slitPlane_iff]; left
    have := (abs_lt.1 ((abs_re_le_norm (t ^ 2)).trans_lt h1)).2
    rw [sub_re, one_re]; linarith
  · have := norm_sub_norm_le (1 : ℂ) (t ^ 2)
    rw [norm_one] at this; linarith

theorem airS_good {w : ℂ} (hw : w ∈ airS) : AirGood (cexp (-w)) := airR_spec.2 w hw.1.le

theorem airc_cube {w : ℂ} (hw : w ∈ airS) : airc w ^ 3 = 3 / 2 * (cexp w * airG (cexp (-w))) := by
  have h0 := slitPlane_ne_zero (airG_mem (airS_good hw)).1
  rw [airc, ← Complex.exp_natCast_mul, airL, show ((3 : ℕ) : ℂ) * ((Real.log (3 / 2) + w + log (airG (cexp (-w)))) / 3) =
    Real.log (3 / 2) + w + log (airG (cexp (-w))) by push_cast; ring, Complex.exp_add, Complex.exp_add, Complex.exp_log h0,
    ← ofReal_exp, Real.exp_log (by norm_num)]
  push_cast; ring

theorem differentiableOn_airL : DifferentiableOn ℂ airL airS := fun w hw => by
  have hg := airS_good hw
  have h1 : DifferentiableAt ℂ (fun w : ℂ => airG (cexp (-w))) w :=
    DifferentiableAt.comp w (g := airG) hg.1.differentiableAt (by fun_prop)
  exact ((((differentiableAt_const _).add differentiableAt_id).add (h1.clog (airG_mem hg).1)).div_const 3).differentiableWithinAt

theorem exp_mem_slit {w : ℂ} (hw : |w.im| < π) : cexp w ∈ slitPlane ∧ log (cexp w) = w := by
  obtain ⟨l, u⟩ := abs_lt.1 hw
  have h := Complex.log_exp l u.le
  refine ⟨mem_slitPlane_iff_arg.2 ⟨fun e => ?_, Complex.exp_ne_zero w⟩, h⟩
  rw [← Complex.log_im, h] at e; linarith

/-- Values on the real axis: `z = eˣ > 1`. -/
theorem airL_ofReal {x : ℝ} (hx : airR < x) : 0 < unifPhiN (Real.exp x) ∧
    airL x = ((Real.log (3 / 2 * unifPhiN (Real.exp x)) / 3 : ℝ) : ℂ) := by
  have hπ := Real.pi_pos
  have hx0 : 0 < x := by linarith [airR_spec.1]
  have hg := airS_good (ofReal_mem_airS hx)
  set t : ℝ := Real.exp (-x) with ht
  have htc : cexp (-(x : ℂ)) = (t : ℂ) := by rw [ht]; push_cast; rfl
  have ht0 : 0 < t := Real.exp_pos _
  have ht1 : t < 1 := by rw [ht, Real.exp_lt_one_iff]; linarith
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  rw [htc] at hg
  have hR : debyeRt (I * t) = ((√(1 - t ^ 2) : ℝ) : ℂ) := by
    rw [debyeRt, show (1 : ℂ) + (I * t) ^ 2 = ((1 - t ^ 2 : ℝ) : ℂ) by rw [mul_pow, I_sq]; push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow h1t.le, Real.sqrt_eq_rpow]
  have hlog : log (I * t + debyeRt (I * t)) = Real.arcsin t * I := by
    have he : I * t + debyeRt (I * t) = cexp (Real.arcsin t * I) := by
      rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.sin_arcsin (by linarith) ht1.le, Real.cos_arcsin, hR]; ring
    have him : ((Real.arcsin t : ℂ) * I).im = Real.arcsin t := by simp
    rw [he, Complex.log_exp (by rw [him]; linarith [Real.neg_pi_div_two_le_arcsin t])
      (by rw [him]; linarith [Real.arcsin_le_pi_div_two t])]
  have hzt : Real.exp x * t = 1 := by rw [ht, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hΦ : unifPhiN (Real.exp x) = Real.exp x * (√(1 - t ^ 2) + t * Real.arcsin t - π / 2 * t) := by
    rw [unifPhiN, show 1 / Real.exp x = t by rw [ht, Real.exp_neg, one_div], Real.arccos,
      show Real.exp x ^ 2 - 1 = Real.exp x ^ 2 * (1 - t ^ 2) by
        rw [mul_sub, ← mul_pow, hzt]; ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]
    linear_combination (π / 2 - Real.arcsin t) * hzt
  have hG : airG t = ((unifPhiN (Real.exp x) * t : ℝ) : ℂ) := by
    rw [airG, hlog, hR, hΦ, show Real.exp x * (√(1 - t ^ 2) + t * Real.arcsin t - π / 2 * t) * t =
      (Real.exp x * t) * (√(1 - t ^ 2) + t * Real.arcsin t - π / 2 * t) by ring, hzt]
    push_cast
    linear_combination (-(t : ℂ) * Real.arcsin t) * I_sq
  have hre : 0 < unifPhiN (Real.exp x) * t := by
    have h2 := (abs_lt.1 ((abs_re_le_norm (airG t - 1)).trans_lt hg.2.1)).1
    rw [hG, sub_re, ofReal_re, one_re] at h2; linarith
  have hpos : 0 < unifPhiN (Real.exp x) := pos_of_mul_pos_left hre ht0.le
  refine ⟨hpos, ?_⟩
  rw [airL, htc, hG, ← ofReal_log hre.le, Real.log_mul (by norm_num) hpos.ne', Real.log_mul hpos.ne' ht0.ne',
    show Real.log t = -x by rw [ht, Real.log_exp]]
  push_cast; ring

/-- **The coordinates**: `ζ = −c²`, `q = c(z² − 1)^{−½}`, `r^{−1} = q^{½}`. -/
theorem airc_facts {w : ℂ} (hw : w ∈ airS) :
    zetaCut (cexp w) = -airc w ^ 2 ∧ qCut (cexp w) = airc w * airPt (cexp (-w)) ∧
    (rC (cexp w))⁻¹ = cexp (airL w / 2 - w / 2 - log (1 - cexp (-w) ^ 2) / 4) := by
  have hexp : MapsTo cexp airS slitPlane := fun w hw => (exp_mem_slit hw.2).1
  have hL := differentiableOn_airL
  have hc : DifferentiableOn ℂ airc airS := hL.cexp
  have h1t : DifferentiableOn ℂ (fun w : ℂ => 1 - cexp (-w) ^ 2) airS := by fun_prop
  have hmem : ∀ w ∈ airS, 1 - cexp (-w) ^ 2 ∈ slitPlane := fun w hw => (one_sub_sq_mem (airS_good hw).2.2.1).1
  have hPt : DifferentiableOn ℂ (fun w => airPt (cexp (-w))) airS :=
    (by fun_prop : DifferentiableOn ℂ (fun w : ℂ => cexp (-w)) airS).mul (h1t.cpow_const fun w hw => hmem w hw)
  -- the real axis
  have real : ∀ x : ℝ, airR < x → zetaCut (cexp x) = -airc x ^ 2 ∧ qCut (cexp x) = airc x * airPt (cexp (-(x : ℂ))) ∧
      (rC (cexp x))⁻¹ = cexp (airL x / 2 - x / 2 - log (1 - cexp (-(x : ℂ)) ^ 2) / 4) := fun x hx => by
    obtain ⟨hpos, hLx⟩ := airL_ofReal hx
    have hx0 : 0 < x := by linarith [airR_spec.1]
    have hz1 : 1 < Real.exp x := Real.one_lt_exp_iff.2 hx0
    have hzc : cexp (x : ℂ) = ((Real.exp x : ℝ) : ℂ) := by push_cast; rfl
    set t : ℝ := Real.exp (-x) with ht
    have htc : cexp (-(x : ℂ)) = (t : ℂ) := by rw [ht]; push_cast; rfl
    have ht0 : 0 < t := Real.exp_pos _
    have ht1 : t < 1 := by rw [ht, Real.exp_lt_one_iff]; linarith
    have h1t : 0 < 1 - t ^ 2 := by nlinarith
    set Φ := unifPhiN (Real.exp x)
    set cr : ℝ := Real.exp (Real.log (3 / 2 * Φ) / 3) with hcr
    have hcx : airc x = (cr : ℂ) := by rw [airc, hLx, ← ofReal_exp]
    have hcr0 : 0 < cr := Real.exp_pos _
    have hc2 : cr ^ 2 = (3 / 2 * Φ) ^ (2 / 3 : ℝ) := by
      rw [hcr, ← Real.exp_natCast_mul, Real.rpow_def_of_pos (by positivity)]; congr 1; push_cast; ring
    have hζ : unifZeta (Real.exp x) = -cr ^ 2 := by rw [unifZeta_of_gt hz1, hc2]
    have a1 : zetaCut (cexp x) = -airc x ^ 2 := by
      rw [hzc, zetaCut_ofReal (Real.exp_pos x), hζ, hcx]; push_cast; ring
    have hPr : airPt (t : ℂ) = ((t * (√(1 - t ^ 2))⁻¹ : ℝ) : ℂ) := by
      rw [airPt, show (1 : ℂ) - (t : ℂ) ^ 2 = ((1 - t ^ 2 : ℝ) : ℂ) by push_cast; ring,
        show (-1 / 2 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow h1t.le, Real.rpow_neg h1t.le,
        ← Real.sqrt_eq_rpow]
      push_cast; rfl
    have hs0 : 0 < √(1 - t ^ 2) := Real.sqrt_pos.2 h1t
    have hzt : Real.exp x * t = 1 := by rw [ht, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    set Q := unifQ (unifZeta (Real.exp x)) with hQ
    have hQ0 : 0 < Q := unifQ_pos _
    have hsl : (((Real.exp x : ℝ)) : ℂ) ∈ slitPlane := Complex.ofReal_mem_slitPlane.2 (Real.exp_pos x)
    have hQe : Q = cr * (t * (√(1 - t ^ 2))⁻¹) := by
      have hs := qCut_sq hsl
      rw [qCut_ofReal (Real.exp_pos x), ← hQ, zetaCut_ofReal (Real.exp_pos x), hζ] at hs
      have hs' : Q ^ 2 * (1 - Real.exp x ^ 2) = -cr ^ 2 := by exact_mod_cast hs
      have hsq : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t.le
      refine (sq_eq_sq₀ hQ0.le (by positivity)).1 ?_
      have h3 : (1 - Real.exp x ^ 2) * t ^ 2 = -(1 - t ^ 2) := by
        linear_combination (-(Real.exp x * t) - 1) * hzt
      rw [mul_pow, mul_pow, inv_pow, hsq]
      field_simp
      linear_combination (-(t ^ 2)) * hs' + Q ^ 2 * h3
    refine ⟨a1, ?_, ?_⟩
    · rw [hzc, qCut_ofReal (Real.exp_pos x), ← hQ, hQe, hcx, htc, hPr]; push_cast; ring
    · rw [hzc, rC_ofReal (Real.exp_pos x), ← hQ, htc, hLx, show (1 : ℂ) - (t : ℂ) ^ 2 = ((1 - t ^ 2 : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_log h1t.le, ← ofReal_inv]
      rw [show ((Real.log (3 / 2 * Φ) / 3 : ℝ) : ℂ) / 2 - (x : ℂ) / 2 - ((Real.log (1 - t ^ 2) : ℝ) : ℂ) / 4 =
        ((Real.log (3 / 2 * Φ) / 3 / 2 - x / 2 - Real.log (1 - t ^ 2) / 4 : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp]
      congr 1
      have hl : Real.log Q = Real.log (3 / 2 * Φ) / 3 - x - Real.log (1 - t ^ 2) / 2 := by
        rw [hQe, Real.log_mul hcr0.ne' (by positivity), Real.log_mul ht0.ne' (by positivity), Real.log_inv,
          Real.log_sqrt h1t.le, hcr, Real.log_exp, ht, Real.log_exp]; ring
      rw [Real.rpow_neg hQ0.le, inv_inv, Real.rpow_def_of_pos hQ0, hl]; congr 1; ring
  refine ⟨airS_identity (f := fun w => zetaCut (cexp w)) (g := fun w => -airc w ^ 2)
      (differentiableOn_zetaCut.comp (by fun_prop) hexp) (hc.pow 2).neg (fun x hx => (real x hx).1) hw,
    airS_identity (f := fun w => qCut (cexp w)) (g := fun w => airc w * airPt (cexp (-w)))
      (differentiableOn_qCut.comp (by fun_prop) hexp) (hc.mul hPt) (fun x hx => (real x hx).2.1) hw,
    airS_identity (f := fun w => (rC (cexp w))⁻¹) (g := fun w => cexp (airL w / 2 - w / 2 - log (1 - cexp (-w) ^ 2) / 4))
      ((differentiableOn_rC.comp (by fun_prop) hexp).inv fun w hw => rC_ne_zero (hexp hw))
      (((hL.div_const 2).sub (by fun_prop)).sub ((h1t.clog hmem).div_const 4)).cexp (fun x hx => (real x hx).2.2) hw⟩

/-- Sizes: `¾|z| ≤ |c|³ ≤ (9/4)|z|`, `|(z² − 1)^{−½}| ≤ 2/|z|`. -/
theorem airc_size {w : ℂ} (hw : w ∈ airS) : 3 / 4 * ‖cexp w‖ ≤ ‖airc w‖ ^ 3 ∧ ‖airc w‖ ^ 3 ≤ 9 / 4 * ‖cexp w‖ ∧
    ‖airPt (cexp (-w))‖ ≤ 2 / ‖cexp w‖ := by
  have hg := airS_good hw
  obtain ⟨_, g1, g2⟩ := airG_mem hg
  have hz : 0 < ‖cexp w‖ := norm_pos_iff.2 (Complex.exp_ne_zero w)
  have hc : ‖airc w‖ ^ 3 = 3 / 2 * (‖cexp w‖ * ‖airG (cexp (-w))‖) := by
    rw [← norm_pow, airc_cube hw, norm_mul, norm_mul]; norm_num
  refine ⟨by rw [hc]; nlinarith, by rw [hc]; nlinarith, ?_⟩
  obtain ⟨m, h34⟩ := one_sub_sq_mem hg.2.2.1
  have h0 := slitPlane_ne_zero m
  set s := (1 - cexp (-w) ^ 2) ^ (-1 / 2 : ℂ) with hs
  have hs2 : s ^ 2 * (1 - cexp (-w) ^ 2) = 1 := by
    rw [hs, sq, ← cpow_add _ _ h0, show (-1 / 2 : ℂ) + -1 / 2 = -1 by norm_num, cpow_neg_one, inv_mul_cancel₀ h0]
  have hsn : ‖s‖ ≤ 2 := by
    have h3 := congrArg norm hs2
    rw [norm_mul, norm_pow, norm_one] at h3
    by_contra hlt
    push Not at hlt
    nlinarith [norm_nonneg s]
  rw [airPt, norm_mul, ← hs, Complex.exp_neg, norm_inv, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hsn hz.le

end Azurite.DLMF
