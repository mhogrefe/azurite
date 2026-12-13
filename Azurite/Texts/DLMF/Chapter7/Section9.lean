/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter5.Section10
public import Azurite.Texts.DLMF.Chapter6.Section9
public import Azurite.Texts.DLMF.Chapter7.Section8

@[expose] public section

/-!
# DLMF §7.9 Continued Fractions

7.9.1–7.9.3, with no zero denominators and convergence on the stated regions.

**Method** (as for 6.9.1 in `Chapter6/Section9.lean`):
- By 7.7.2, `w(z) = (i/π) G(z)`, where `G(ζ) = ∫ e^{−x²}/(ζ − x) dx` is the Cauchy transform of
  the Gaussian weight (`gaussSW`).
- Its monic orthogonal polynomials (Hermite) have recurrence coefficients `λₙ = n/2`
  (`gaussSW_lam`). These are identified through the closed forms
  `T(n, n+2j) = L(Rₙ x^{n+2j}) = √π (n+2j)!/(2ⁿ 4ʲ j!)` (`gaussT_closed`).
- §5.10's `SymWeight` theory gives `Qₙ/Pₙ → G` off the real axis, since `∑ 1/√λₙ = ∞`.

The three fractions:
- **7.9.3** is the J-fraction itself.
- **7.9.1** is its contraction to an S-fraction in `z²`, at `ζ = iz` (`erfcCF_canonical`).
- **7.9.2** is the even part of 7.9.1. Its canonical numerators and denominators are the
  even-index `Q₂ₙ`, `P₂ₙ` (`erfcCF2_canonical`).

No zero denominators: invariant value regions. For 7.9.2 they come from the tail identity
`T′ₖ = 2(S₂ₖ₋₁ + k − 1)` with the tails of 7.9.1.
-/

open Complex Filter Topology Set MeasureTheory Polynomial
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The Gaussian weight -/

theorem integrable_pow_mul_exp_neg_sq (k : ℕ) :
    Integrable fun x : ℝ => x ^ k * Real.exp (-x ^ 2) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos
    (show (-1 : ℝ) < (k : ℝ) by have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; linarith)
  simp only [Real.rpow_natCast, neg_mul, one_mul] at h
  refine h.mono ((by fun_prop : Continuous fun x : ℝ => x ^ k * Real.exp (-x ^ 2))
    |>.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  exact le_rfl

/-- The Gaussian weight `e^{−x²}`. -/
noncomputable def gaussSW : SymWeight where
  w x := Real.exp (-x ^ 2)
  nonneg x := (Real.exp_pos _).le
  pos x _ := Real.exp_pos _
  even x := by simp
  integrable := integrable_pow_mul_exp_neg_sq

theorem gaussSW_w (x : ℝ) : gaussSW.w x = Real.exp (-x ^ 2) := rfl

/-- `Γ(j + ½) = √π (2j)!/(4ʲ j!)`. -/
theorem Gamma_nat_add_half' (j : ℕ) :
    Real.Gamma (j + 1 / 2) = √π * (2 * j)! / (4 ^ j * j !) := by
  induction j with
  | zero =>
    rw [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq]
    simp
  | succ j ih =>
    rw [show ((j + 1 : ℕ) : ℝ) + 1 / 2 = (j + 1 / 2) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity), ih, show 2 * (j + 1) = 2 * j + 1 + 1 by ring,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- `m_{2j} = ∫ x^{2j} e^{−x²} dx = √π (2j)!/(4ʲ j!)`. -/
theorem gaussSW_mom_even (j : ℕ) : gaussSW.mom (2 * j) = √π * (2 * j)! / (4 ^ j * j !) := by
  have h1 : gaussSW.mom (2 * j) = ∫ x : ℝ, |x| ^ (2 * j) * Real.exp (-|x| ^ 2) := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show x ^ (2 * j) * Real.exp (-x ^ 2) = |x| ^ (2 * j) * Real.exp (-|x| ^ 2)
    rw [pow_mul, pow_mul, sq_abs]
  rw [h1, integral_comp_abs (f := fun y => y ^ (2 * j) * Real.exp (-y ^ 2))]
  have h2 := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (2 * j : ℕ)) (b := 1)
    two_pos (by have : (0 : ℝ) ≤ ((2 * j : ℕ) : ℝ) := Nat.cast_nonneg _; linarith) one_pos
  have h3 : ∫ x in Ioi (0 : ℝ), x ^ (2 * j) * Real.exp (-x ^ 2) =
      ∫ x in Ioi (0 : ℝ), x ^ ((2 * j : ℕ) : ℝ) * Real.exp (-1 * x ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [Real.rpow_natCast, Real.rpow_two, neg_one_mul]
  rw [h3, h2, Real.one_rpow, one_mul]
  have : (((2 * j : ℕ) : ℝ) + 1) / 2 = (j : ℝ) + 1 / 2 := by push_cast; ring
  rw [this, Gamma_nat_add_half']
  ring

theorem gaussSW_mom_zero : gaussSW.mom 0 = √π := by
  have := gaussSW_mom_even 0
  simpa using this

/-- The candidate recurrence: `R_{n+2} = x R_{n+1} − ((n+1)/2) Rₙ` (monic Hermite). -/
noncomputable def hermR : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => X * hermR (n + 1) - Polynomial.C (((n : ℝ) + 1) / 2) * hermR n

/-- `T(n, k) = L(Rₙ xᵏ)`. -/
noncomputable def gaussT (n k : ℕ) : ℝ := gaussSW.L (hermR n * X ^ k)

theorem gaussT_succ_succ (n k : ℕ) :
    gaussT (n + 2) k = gaussT (n + 1) (k + 1) - ((n : ℝ) + 1) / 2 * gaussT n k := by
  simp only [gaussT, hermR]
  rw [show (X * hermR (n + 1) - Polynomial.C (((n : ℝ) + 1) / 2) * hermR n) * X ^ k =
      hermR (n + 1) * X ^ (k + 1) - Polynomial.C (((n : ℝ) + 1) / 2) * (hermR n * X ^ k) by
    ring, SymWeight.L_sub, SymWeight.L_C_mul]

/-- The closed form `T(n, n + 2j) = √π (n+2j)!/(2ⁿ 4ʲ j!)`. -/
theorem gaussT_closed : ∀ n : ℕ, (∀ j : ℕ, gaussT n (n + 2 * j) =
    √π * (n + 2 * j)! / (2 ^ n * 4 ^ j * j !)) ∧
    (∀ j : ℕ, gaussT (n + 1) (n + 1 + 2 * j) =
      √π * (n + 1 + 2 * j)! / (2 ^ (n + 1) * 4 ^ j * j !)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun j => ?_, fun j => ?_⟩
    · simp only [gaussT, hermR, one_mul, zero_add, SymWeight.L_X_pow, gaussSW_mom_even]
      simp
    · simp only [gaussT, hermR, zero_add]
      rw [← pow_succ', SymWeight.L_X_pow, show 1 + 2 * j + 1 = 2 * (j + 1) by ring,
        gaussSW_mom_even, show 2 * (j + 1) = (1 + 2 * j) + 1 by ring,
        Nat.factorial_succ (1 + 2 * j), Nat.factorial_succ j]
      push_cast
      field_simp
      ring
  | succ n ih =>
    refine ⟨ih.2, fun j => ?_⟩
    rw [show n + 1 + 1 = n + 2 by ring, gaussT_succ_succ,
      show n + 2 + 2 * j + 1 = n + 1 + 2 * (j + 1) by ring, ih.2 (j + 1),
      show n + 2 + 2 * j = n + 2 * (j + 1) by ring, ih.1 (j + 1)]
    rw [show n + 1 + 2 * (j + 1) = (n + 2 * (j + 1)) + 1 by ring, Nat.factorial_succ,
      Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem gaussT_diag (n : ℕ) : gaussT n n = √π * n ! / 2 ^ n := by
  have := (gaussT_closed n).1 0
  simpa using this

/-- **The recurrence coefficients of the Gaussian weight**: the monic orthogonal polynomials are
the `Rₙ` and `λ_{n+1} = (n+1)/2`. -/
theorem gaussSW_P_lam : ∀ n : ℕ, gaussSW.P n = hermR n ∧ gaussSW.P (n + 1) = hermR (n + 1) ∧
    gaussSW.lam (n + 1) = ((n : ℝ) + 1) / 2 := by
  have hT : ∀ m, gaussSW.P m = hermR m → gaussSW.h m = gaussT m m := fun m h => by
    rw [SymWeight.h, h]; rfl
  have hlam : ∀ n, gaussSW.P n = hermR n → gaussSW.P (n + 1) = hermR (n + 1) →
      gaussSW.lam (n + 1) = ((n : ℝ) + 1) / 2 := by
    intro n h0 h1
    rw [SymWeight.lam, Nat.add_sub_cancel, hT _ h1, hT _ h0, gaussT_diag, gaussT_diag,
      Nat.factorial_succ]
    have : (n ! : ℝ) ≠ 0 := by positivity
    have : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    push_cast
    field_simp
    ring
  intro n
  induction n with
  | zero =>
    have h0 : gaussSW.P 0 = hermR 0 := by rw [SymWeight.P_zero]; rfl
    have h1 : gaussSW.P 1 = hermR 1 := by rw [SymWeight.P_one]; rfl
    exact ⟨h0, h1, hlam 0 h0 h1⟩
  | succ n ih =>
    obtain ⟨h0, h1, hl⟩ := ih
    have h2 : gaussSW.P (n + 2) = hermR (n + 2) := by
      rw [SymWeight.P_succ_succ, h1, h0, hl]; rfl
    exact ⟨h1, h2, hlam (n + 1) h1 h2⟩

theorem gaussSW_lam (n : ℕ) : gaussSW.lam (n + 1) = ((n : ℝ) + 1) / 2 := (gaussSW_P_lam n).2.2

theorem not_summable_gaussSW_lam : ¬Summable fun n => 1 / √(gaussSW.lam (n + 1)) := by
  intro hs
  have h0 : ¬Summable (fun n : ℕ => 1 / ((n : ℝ) ^ ((1 : ℝ) / 2))) := by
    rw [Real.summable_one_div_nat_rpow]; norm_num
  apply h0
  rw [← summable_nat_add_iff 1]
  refine hs.of_nonneg_of_le (fun n => by positivity) fun n => ?_
  rw [gaussSW_lam, ← Real.sqrt_eq_rpow]
  refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt ?_)
  push_cast
  linarith

/-! ### The bridge `w(z) = (i/π) G(z)` -/

theorem integrable_gaussSW : Integrable gaussSW.w := by
  simpa using gaussSW.integrable 0

/-- `w(z) = (i/π) ∫ e^{−x²}/(z − x) dx` for `ℑz > 0` (7.7.2). -/
theorem faddeeva_eq_G {z : ℂ} (hz : 0 < z.im) : faddeeva z = I / π * gaussSW.G z := by
  rw [dlmf_7_7_2 hz, SymWeight.G]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hneg : ∫ t : ℝ, cexp (-(t : ℂ) ^ 2) / (t - z) = -∫ x : ℝ, (gaussSW.w x : ℂ) / (z - x) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [gaussSW_w, ofReal_exp, ofReal_neg, ofReal_pow]
    rw [show (x : ℂ) - z = -(z - x) by ring, div_neg]
  rw [hneg]
  field_simp
  rw [I_sq]
  ring

/-! ### 7.9.3 -/

/-- The partial numerators of the fraction in 7.9.3: `a₁ = 1`, `a_k = −(k−1)/2` for `k ≥ 2`. -/
noncomputable def wCFa (k : ℕ) : ℂ :=
  ((if k = 0 then 0 else if k = 1 then 1 else -(((k : ℝ) - 1) / 2) : ℝ) : ℂ)

/-- The partial denominators of 7.9.3: `b₀ = 0`, `b_k = z`. -/
def wCFb (z : ℂ) (k : ℕ) : ℂ := if k = 0 then 0 else z

theorem wCFa_succ_succ (n : ℕ) : wCFa (n + 2) = -(gaussSW.lam (n + 1) : ℂ) := by
  rw [wCFa, gaussSW_lam]
  simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
    show n + 2 ≠ 1 by omega]
  push_cast
  ring

/-- The canonical denominators and numerators of 7.9.3 are `Pₙ(z)` and `Qₙ(z)/√π`. -/
theorem wCF_canonical (z : ℂ) : ∀ n : ℕ,
    cfQ wCFa (wCFb z) (n + 1) = gaussSW.pz n z ∧ cfQ wCFa (wCFb z) (n + 2) = gaussSW.pz (n + 1) z ∧
      √π * cfP wCFa (wCFb z) (n + 1) = gaussSW.qz n z ∧
      √π * cfP wCFa (wCFb z) (n + 2) = gaussSW.qz (n + 1) z := by
  intro n
  induction n with
  | zero =>
    refine ⟨by simp [cfQ, SymWeight.pz_zero], ?_, by simp [cfP, wCFb, SymWeight.qz_zero], ?_⟩
    · simp [cfQ, wCFb, wCFa, SymWeight.pz_one]
    · simp [cfP, wCFb, wCFa, SymWeight.qz_one, gaussSW_mom_zero]
  | succ n ih =>
    obtain ⟨q1, q2, p1, p2⟩ := ih
    refine ⟨q2, ?_, p2, ?_⟩
    · rw [show n + 1 + 2 = (n + 1) + 2 by rfl, show cfQ wCFa (wCFb z) (n + 1 + 2) =
        wCFb z (n + 2) * cfQ wCFa (wCFb z) (n + 2) + wCFa (n + 2) * cfQ wCFa (wCFb z) (n + 1) from
        rfl, q2, q1, wCFa_succ_succ, SymWeight.pz_succ_succ]
      simp [wCFb]; ring
    · rw [show cfP wCFa (wCFb z) (n + 1 + 2) =
        wCFb z (n + 2) * cfP wCFa (wCFb z) (n + 2) + wCFa (n + 2) * cfP wCFa (wCFb z) (n + 1) from
        rfl, SymWeight.qz_succ_succ, ← p2, ← p1, wCFa_succ_succ]
      simp [wCFb]; ring

theorem wCF_nonzero {z : ℂ} (hz : 0 < z.im) : ∀ n w, 0 ≤ w.im → CfNonzero wCFa (wCFb z) n w := by
  intro n
  induction n with
  | zero => intro _ _; trivial
  | succ n ih =>
    intro w hw
    have hb : wCFb z (n + 1) = z := by simp [wCFb]
    have hv : 0 < (z + w).im := by rw [add_im]; linarith
    have hv0 : z + w ≠ 0 := fun h => by rw [h, zero_im] at hv; exact lt_irrefl _ hv
    refine ⟨by rw [hb]; exact hv0, ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · trivial
    · refine ih _ ?_
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [hb, wCFa_succ_succ, gaussSW_lam, show ((((m : ℝ) + 1) / 2 : ℝ) : ℂ) =
        ((((m : ℝ) + 1) / 2 : ℝ) : ℂ) from rfl, ← ofReal_neg, im_ofReal_div]
      have : 0 < normSq (z + w) := normSq_pos.mpr hv0
      have : 0 ≤ ((m : ℝ) + 1) / 2 * (z + w).im := by positivity
      rw [neg_mul, neg_neg]
      positivity

/-- **DLMF 7.9.3**: for `ℑz > 0`, `w(z) = (i/√π) · 1/(z − (1/2)/(z − 1/(z − (3/2)/(z − ⋯))))`:
the continued fraction has no zero denominators and converges to `(√π/i) w(z)`. -/
theorem dlmf_7_9_3 {z : ℂ} (hz : 0 < z.im) :
    (∀ n, CfNonzero wCFa (wCFb z) n 0) ∧ CfConverges wCFa (wCFb z) (√π / I * faddeeva z) := by
  refine ⟨fun n => wCF_nonzero hz n 0 (by simp), ?_⟩
  have hzim : z.im ≠ 0 := hz.ne'
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have hconv : ∀ n, cfConv wCFa (wCFb z) n = (gaussSW.qz n z / gaussSW.pz n z) / √π := by
    intro n
    rw [dlmf_1_12_4 _ _ (wCF_nonzero hz n 0 (by simp)), cfA, cfB, (wCF_canonical z n).1]
    have hp := gaussSW.pz_ne_zero hzim n
    rw [← (wCF_canonical z n).2.2.1]
    field_simp
  have hlim := (gaussSW.tendsto_qz_div_pz_of_not_summable not_summable_gaussSW_lam hzim).div_const
    (√π : ℂ)
  have hval : gaussSW.G z / (√π : ℂ) = √π / I * faddeeva z := by
    rw [faddeeva_eq_G hz]
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsp : ((√π : ℝ) : ℂ) ^ 2 = π := sqrt_pi_sq_complex
    field_simp
    linear_combination (-gaussSW.G z) * hsp
  rw [hval] at hlim
  exact hlim.congr fun n => (hconv n).symm

/-! ### 7.9.1 -/

/-- The partial numerators of 7.9.1: `a₁ = z`, `a_k = (k−1)/2` for `k ≥ 2`. -/
noncomputable def erfcCFa (z : ℂ) (k : ℕ) : ℂ :=
  if k = 0 then 0 else if k = 1 then z else ((((k : ℝ) - 1) / 2 : ℝ) : ℂ)

/-- The partial denominators of 7.9.1: `b₀ = 0`, `b_k = z²` for odd `k`, `1` for even `k ≥ 2`. -/
def erfcCFb (z : ℂ) (k : ℕ) : ℂ := if k = 0 then 0 else if k % 2 = 1 then z ^ 2 else 1

theorem erfcCFb_even (z : ℂ) (n : ℕ) : erfcCFb z (2 * n + 2) = 1 := by
  simp [erfcCFb, show (2 * n + 2) % 2 = 0 by omega]

theorem erfcCFb_odd (z : ℂ) (n : ℕ) : erfcCFb z (2 * n + 1) = z ^ 2 := by
  simp [erfcCFb, show (2 * n + 1) % 2 = 1 by omega]

theorem erfcCFa_succ_succ (z : ℂ) (n : ℕ) : erfcCFa z (n + 2) = (gaussSW.lam (n + 1) : ℂ) := by
  rw [erfcCFa, gaussSW_lam]
  simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
    show n + 2 ≠ 1 by omega]
  push_cast
  ring

/-- **The contraction**: the canonical denominators and numerators of 7.9.1 are, up to signs and
a factor `ζ`, `Pₙ(ζ)` and `(z/√π) Qₙ(ζ)` of the Gaussian weight, `ζ² = −z²`. -/
theorem erfcCF_canonical (z ζ : ℂ) (hζ2 : ζ ^ 2 = -z ^ 2) : ∀ n : ℕ,
    cfQ (erfcCFa z) (erfcCFb z) (2 * n + 1) = (-1) ^ n * gaussSW.pz (2 * n) ζ ∧
      cfQ (erfcCFa z) (erfcCFb z) (2 * n + 2) = (-1) ^ (n + 1) * ζ * gaussSW.pz (2 * n + 1) ζ ∧
      ζ * cfP (erfcCFa z) (erfcCFb z) (2 * n + 1) =
        (-1) ^ (n + 1) * (z / √π) * gaussSW.qz (2 * n) ζ ∧
      cfP (erfcCFa z) (erfcCFb z) (2 * n + 2) = (-1) ^ n * (z / √π) * gaussSW.qz (2 * n + 1) ζ := by
  have eQ : ∀ k, cfQ (erfcCFa z) (erfcCFb z) (k + 2) =
      erfcCFb z (k + 1) * cfQ (erfcCFa z) (erfcCFb z) (k + 1) +
        erfcCFa z (k + 1) * cfQ (erfcCFa z) (erfcCFb z) k := fun k => rfl
  have eP : ∀ k, cfP (erfcCFa z) (erfcCFb z) (k + 2) =
      erfcCFb z (k + 1) * cfP (erfcCFa z) (erfcCFb z) (k + 1) +
        erfcCFa z (k + 1) * cfP (erfcCFa z) (erfcCFb z) k := fun k => rfl
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [cfQ, SymWeight.pz_zero]
    · rw [eQ, SymWeight.pz_one]
      simp [cfQ, erfcCFb, erfcCFa]
      linear_combination hζ2
    · simp [cfP, erfcCFb, SymWeight.qz_zero]
    · rw [eP]
      simp [cfP, erfcCFb, erfcCFa, SymWeight.qz_one, gaussSW_mom_zero]
      field_simp
  | succ n ih =>
    obtain ⟨q1, q2, p1, p2⟩ := ih
    have hQ3 : cfQ (erfcCFa z) (erfcCFb z) (2 * (n + 1) + 1) =
        (-1) ^ (n + 1) * gaussSW.pz (2 * (n + 1)) ζ := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, eQ,
        show 2 * n + 1 + 1 = 2 * n + 2 by ring, erfcCFb_even,
        show 2 * n + 2 = (2 * n) + 2 by rfl, erfcCFa_succ_succ, q2, q1,
        show 2 * (n + 1) = 2 * n + 2 by ring, SymWeight.pz_succ_succ]
      ring
    have hP3 : ζ * cfP (erfcCFa z) (erfcCFb z) (2 * (n + 1) + 1) =
        (-1) ^ (n + 1 + 1) * (z / √π) * gaussSW.qz (2 * (n + 1)) ζ := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, eP,
        show 2 * n + 1 + 1 = 2 * n + 2 by ring, erfcCFb_even,
        show 2 * n + 2 = (2 * n) + 2 by rfl, erfcCFa_succ_succ, p2,
        show 2 * (n + 1) = 2 * n + 2 by ring, SymWeight.qz_succ_succ]
      linear_combination (gaussSW.lam (2 * n + 1) : ℂ) * p1
    refine ⟨hQ3, ?_, hP3, ?_⟩
    · rw [show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by ring, eQ,
        show 2 * n + 2 + 1 = 2 * (n + 1) + 1 by ring, erfcCFb_odd,
        show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, erfcCFa_succ_succ,
        show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by ring, hQ3, q2,
        show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, SymWeight.pz_succ_succ,
        show 2 * n + 1 + 1 = 2 * n + 2 by ring, show 2 * (n + 1) = 2 * n + 2 by ring]
      linear_combination ((-1) ^ (n + 1) * gaussSW.pz (2 * n + 2) ζ) * hζ2
    · rw [show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by ring, eP,
        show 2 * n + 2 + 1 = 2 * (n + 1) + 1 by ring, erfcCFb_odd,
        show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, erfcCFa_succ_succ, p2,
        SymWeight.qz_succ_succ, show 2 * n + 1 + 1 = 2 * n + 2 by ring]
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, show 2 * (n + 1) = 2 * n + 2 by ring] at hP3
      linear_combination (cfP (erfcCFa z) (erfcCFb z) (2 * n + 1 + 2)) * hζ2 + (-ζ) * hP3

/-- Good values for the tails: `0 < ℑu ℑY`, or `Y > 0`. -/
def GoodVal (u Y : ℂ) : Prop := 0 < u.im * Y.im ∨ (Y.im = 0 ∧ 0 < Y.re)

theorem GoodVal.ne_zero {u Y : ℂ} (h : GoodVal u Y) : Y ≠ 0 := by
  rintro rfl
  rcases h with h | ⟨-, h⟩ <;> simp at h

theorem GoodVal.add_ofReal {u Y : ℂ} (h : GoodVal u Y) {r : ℝ} (hr : 0 ≤ r) :
    GoodVal u (Y + r) := by
  rcases h with h | ⟨h1, h2⟩
  · left; simpa using h
  · right; simp [h1]; linarith

theorem goodVal_add_of_regA {u v : ℂ} (hu : u ∈ slitPlane) (hv : v ∈ e1RegA u) :
    GoodVal u (u + v) := by
  have huc : 0 < u.im * u.im ∨ (u.im = 0 ∧ 0 < u.re) := by
    rcases (mem_slitPlane_iff.mp hu) with h | h
    · rcases eq_or_ne u.im 0 with h' | h'
      · exact Or.inr ⟨h', h⟩
      · exact Or.inl (mul_self_pos.mpr h')
    · exact Or.inl (mul_self_pos.mpr h)
  rcases hv with h | ⟨h1, h2⟩ <;> rcases huc with hc | ⟨hc1, hc2⟩
  · left; rw [add_im]; nlinarith
  · rw [hc1] at h; simp at h
  · left; rw [add_im, h1, add_zero]; exact hc
  · right; exact ⟨by rw [add_im, hc1, h1, add_zero], by rw [add_re]; linarith⟩

/-- No zero denominators in S-fractions `a₁/(u + a₂/(1 + a₃/(u + ⋯)))` with `a_k > 0`
(`k ≥ 2`) and `u` in the slit plane (as `e1CF_nonzero_aux`). -/
theorem sCF_nonzero_aux {u : ℂ} (hu : u ∈ slitPlane) {A B : ℕ → ℂ}
    (hBo : ∀ m, B (2 * m + 1) = u) (hBe : ∀ m, B (2 * m + 2) = 1)
    (hA : ∀ k, 2 ≤ k → ∃ r : ℝ, 0 < r ∧ A k = r) : ∀ n : ℕ, ∀ w : ℂ,
      (if n % 2 = 1 then w ∈ e1RegA u else w ∈ e1RegB u) → CfNonzero A B n w := by
  intro n
  induction n with
  | zero => intro _ _; trivial
  | succ n ih =>
    intro w hw
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hb : B (m + m + 1) = u := by rw [← two_mul, hBo]
      have hwA : w ∈ e1RegA u := by simpa [show (m + m + 1) % 2 = 1 by omega] using hw
      have hsum := goodVal_add_of_regA hu hwA
      refine ⟨by rw [hb]; exact hsum.ne_zero, ?_⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · trivial
      · refine ih _ ?_
        have hpar : ¬((m + m) % 2 = 1) := by omega
        simp only [hpar, ↓reduceIte]
        obtain ⟨r, hr, ha⟩ := hA (m + m + 1) (by omega)
        rw [ha, hb]
        set v := u + w
        have hns : 0 < normSq v := normSq_pos.mpr hsum.ne_zero
        rcases hsum with h | ⟨h1, h2⟩
        · left
          rw [im_ofReal_div, mul_div_assoc', div_neg_iff]
          right
          exact ⟨by nlinarith, hns⟩
        · right
          refine ⟨by rw [im_ofReal_div, h1]; simp, ?_⟩
          rw [div_re]
          simp only [ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
          positivity
    · have hb : B (2 * m + 1 + 1) = 1 := hBe m
      have hwB : w ∈ e1RegB u := by simpa [show (2 * m + 1 + 1) % 2 = 0 by omega] using hw
      obtain ⟨r, hr, ha⟩ := hA (2 * m + 1 + 1) (by omega)
      have hsum : 1 + w ≠ 0 ∧ (u.im * (1 + w).im < 0 ∨ ((1 + w).im = 0 ∧ 0 < (1 + w).re)) := by
        rcases hwB with h | ⟨h1, h2⟩
        · have him : (1 + w).im = w.im := by simp
          have hw0 : w.im ≠ 0 := fun h0 => by rw [h0, mul_zero] at h; exact lt_irrefl _ h
          exact ⟨fun h0 => hw0 (by rw [← him, h0, zero_im]), Or.inl (by rw [him]; exact h)⟩
        · have hre : 0 < (1 + w).re := by simp; linarith
          exact ⟨fun h0 => by rw [h0] at hre; simp at hre, Or.inr ⟨by simp [h1], hre⟩⟩
      refine ⟨by rw [hb]; exact hsum.1, ih _ ?_⟩
      have hpar : (2 * m + 1) % 2 = 1 := by omega
      simp only [hpar, ↓reduceIte]
      rw [ha, hb]
      set v := 1 + w
      have hns : 0 < normSq v := normSq_pos.mpr hsum.1
      rcases hsum.2 with h | ⟨h1, h2⟩
      · left
        rw [im_ofReal_div, mul_div_assoc']
        exact div_pos (by nlinarith) hns
      · right
        refine ⟨by rw [im_ofReal_div, h1]; simp, ?_⟩
        rw [div_re]
        simp only [ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
        positivity

theorem erfcCF_nonzero {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    CfNonzero (erfcCFa z) (erfcCFb z) n 0 := by
  refine sCF_nonzero_aux (sq_mem_slitPlane hz) (erfcCFb_odd z) (erfcCFb_even z)
    (fun k hk => ⟨((k : ℝ) - 1) / 2, by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith, by simp [erfcCFa, show k ≠ 0 by omega, show k ≠ 1 by omega]⟩) n 0 ?_
  split_ifs
  · exact Or.inr ⟨by simp, by simp⟩
  · exact Or.inr ⟨by simp, by simp⟩

/-- `√π e^{z²} erfc z = (i/√π) G(iz)` for `ℜz > 0`. -/
theorem sqrt_pi_exp_erfc_eq_G {z : ℂ} (hz : 0 < z.re) :
    √π * cexp (z ^ 2) * erfc z = I / √π * gaussSW.G (I * z) := by
  have him : 0 < (I * z).im := by simpa using hz
  rw [mul_assoc, ← faddeeva_I_mul, faddeeva_eq_G him]
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [← sqrt_pi_sq_complex]
  field_simp

/-- **DLMF 7.9.1**: for `ℜz > 0`,
`√π e^{z²} erfc z = z/(z² + (1/2)/(1 + 1/(z² + (3/2)/(1 + 2/(z² + ⋯)))))`, with no zero
denominators. -/
theorem dlmf_7_9_1 {z : ℂ} (hz : 0 < z.re) :
    (∀ n, CfNonzero (erfcCFa z) (erfcCFb z) n 0) ∧
      CfConverges (erfcCFa z) (erfcCFb z) (√π * cexp (z ^ 2) * erfc z) := by
  refine ⟨erfcCF_nonzero hz, ?_⟩
  set ζ := I * z with hζdef
  have hζim : ζ.im ≠ 0 := by simp [hζdef]; exact hz.ne'
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  have hζ0 : ζ ≠ 0 := mul_ne_zero I_ne_zero hz0
  have hζ2 : ζ ^ 2 = -z ^ 2 := by rw [hζdef, mul_pow, I_sq]; ring
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have hconv : ∀ n, cfConv (erfcCFa z) (erfcCFb z) n =
      -(z / √π) * (gaussSW.qz n ζ / gaussSW.pz n ζ) / ζ := by
    intro n
    rw [dlmf_1_12_4 _ _ (erfcCF_nonzero hz n), cfA, cfB]
    have hpz := gaussSW.pz_ne_zero hζim n
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · obtain ⟨q1, -, p1, -⟩ := erfcCF_canonical z ζ hζ2 m
      rw [show m + m + 1 = 2 * m + 1 by ring, q1, show m + m = 2 * m by ring]
      have hP : cfP (erfcCFa z) (erfcCFb z) (2 * m + 1) =
          (-1) ^ (m + 1) * (z / √π) * gaussSW.qz (2 * m) ζ / ζ := by
        rw [← p1]; field_simp
      rw [hP]
      have hs' : ((-1 : ℂ)) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp
      ring
    · obtain ⟨-, q2, -, p2⟩ := erfcCF_canonical z ζ hζ2 m
      rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, q2, p2]
      have hs' : ((-1 : ℂ)) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp
      ring
  have hlim := ((gaussSW.tendsto_qz_div_pz_of_not_summable not_summable_gaussSW_lam
    hζim).const_mul (-(z / √π))).div_const ζ
  have hval : -(z / √π) * gaussSW.G ζ / ζ = √π * cexp (z ^ 2) * erfc z := by
    rw [sqrt_pi_exp_erfc_eq_G hz, ← hζdef, hζdef]
    field_simp
    rw [I_sq]
    ring
  rw [hval] at hlim
  exact hlim.congr fun n => (hconv n).symm

/-! ### 7.9.2 -/

/-- The partial numerators of 7.9.2: `a₁ = 2z`, `a_k = −(2k−3)(2k−2)` for `k ≥ 2`. -/
noncomputable def erfc2a (z : ℂ) (k : ℕ) : ℂ :=
  if k = 0 then 0 else if k = 1 then 2 * z
    else ((-((2 * (k : ℝ) - 3) * (2 * (k : ℝ) - 2)) : ℝ) : ℂ)

/-- The partial denominators of 7.9.2: `b₀ = 0`, `b_k = 2z² + 4k − 3`. -/
noncomputable def erfc2b (z : ℂ) (k : ℕ) : ℂ :=
  if k = 0 then 0 else 2 * z ^ 2 + (4 * (k : ℝ) - 3 : ℝ)

theorem erfc2a_succ_succ (z : ℂ) (n : ℕ) :
    erfc2a z (n + 2) = -((2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 2)) := by
  simp only [erfc2a, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
    show n + 2 ≠ 1 by omega]
  push_cast
  ring

theorem erfc2b_succ (z : ℂ) (n : ℕ) : erfc2b z (n + 1) = 2 * z ^ 2 + (4 * (n : ℂ) + 1) := by
  simp only [erfc2b, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  push_cast
  ring

theorem gaussSW_lam_c (n : ℕ) : (gaussSW.lam (n + 1) : ℂ) = ((n : ℂ) + 1) / 2 := by
  rw [gaussSW_lam]; push_cast; ring

/-- The even-index recurrence `P_{2n+4} = (ζ² − λ_{2n+2} − λ_{2n+3}) P_{2n+2}
− λ_{2n+2} λ_{2n+1} P_{2n}` (and the same for `Q`). -/
theorem gaussSW_pz_even (n : ℕ) (ζ : ℂ) :
    gaussSW.pz (2 * n + 4) ζ = (ζ ^ 2 - (2 * (n : ℂ) + 2) / 2 - (2 * (n : ℂ) + 3) / 2) *
      gaussSW.pz (2 * n + 2) ζ - (2 * (n : ℂ) + 2) / 2 * ((2 * (n : ℂ) + 1) / 2) *
        gaussSW.pz (2 * n) ζ ∧
    gaussSW.qz (2 * n + 4) ζ = (ζ ^ 2 - (2 * (n : ℂ) + 2) / 2 - (2 * (n : ℂ) + 3) / 2) *
      gaussSW.qz (2 * n + 2) ζ - (2 * (n : ℂ) + 2) / 2 * ((2 * (n : ℂ) + 1) / 2) *
        gaussSW.qz (2 * n) ζ := by
  have l1 : (gaussSW.lam (2 * n + 1) : ℂ) = (2 * (n : ℂ) + 1) / 2 := by
    rw [gaussSW_lam_c]; push_cast; ring
  have l2 : (gaussSW.lam (2 * n + 2) : ℂ) = (2 * (n : ℂ) + 2) / 2 := by
    rw [show 2 * n + 2 = (2 * n + 1) + 1 by ring, gaussSW_lam_c]; push_cast; ring
  have l3 : (gaussSW.lam (2 * n + 3) : ℂ) = (2 * (n : ℂ) + 3) / 2 := by
    rw [show 2 * n + 3 = (2 * n + 2) + 1 by ring, gaussSW_lam_c]; push_cast; ring
  constructor
  · have e1 := gaussSW.pz_succ_succ (2 * n + 2) ζ
    have e2 := gaussSW.pz_succ_succ (2 * n + 1) ζ
    have e3 := gaussSW.pz_succ_succ (2 * n) ζ
    rw [show 2 * n + 2 + 2 = 2 * n + 4 by ring, show 2 * n + 2 + 1 = 2 * n + 3 by ring, l3] at e1
    rw [show 2 * n + 1 + 2 = 2 * n + 3 by ring, show 2 * n + 1 + 1 = 2 * n + 2 by ring, l2] at e2
    rw [l1] at e3
    linear_combination e1 + ζ * e2 + (2 * (n : ℂ) + 2) / 2 * e3
  · have e1 := gaussSW.qz_succ_succ (2 * n + 2) ζ
    have e2 := gaussSW.qz_succ_succ (2 * n + 1) ζ
    have e3 := gaussSW.qz_succ_succ (2 * n) ζ
    rw [show 2 * n + 2 + 2 = 2 * n + 4 by ring, show 2 * n + 2 + 1 = 2 * n + 3 by ring, l3] at e1
    rw [show 2 * n + 1 + 2 = 2 * n + 3 by ring, show 2 * n + 1 + 1 = 2 * n + 2 by ring, l2] at e2
    rw [l1] at e3
    linear_combination e1 + ζ * e2 + (2 * (n : ℂ) + 2) / 2 * e3

/-- **The even part**: the canonical denominators and numerators of 7.9.2 are
`(−2)ⁿ P₂ₙ(ζ)` and `−(z/(√π ζ)) (−2)ⁿ Q₂ₙ(ζ)`, `ζ² = −z²`. -/
theorem erfcCF2_canonical (z ζ : ℂ) (hζ2 : ζ ^ 2 = -z ^ 2) : ∀ n : ℕ,
    cfQ (erfc2a z) (erfc2b z) (n + 1) = (-2) ^ n * gaussSW.pz (2 * n) ζ ∧
      cfQ (erfc2a z) (erfc2b z) (n + 2) = (-2) ^ (n + 1) * gaussSW.pz (2 * n + 2) ζ ∧
      ζ * cfP (erfc2a z) (erfc2b z) (n + 1) = -(z / √π) * (-2) ^ n * gaussSW.qz (2 * n) ζ ∧
      ζ * cfP (erfc2a z) (erfc2b z) (n + 2) =
        -(z / √π) * (-2) ^ (n + 1) * gaussSW.qz (2 * n + 2) ζ := by
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have hl0 : (gaussSW.lam 1 : ℂ) = 1 / 2 := by
    have := gaussSW_lam_c 0; simpa using this
  intro n
  induction n with
  | zero =>
    refine ⟨by simp [cfQ, SymWeight.pz_zero], ?_, by simp [cfP, erfc2b, SymWeight.qz_zero], ?_⟩
    · rw [show cfQ (erfc2a z) (erfc2b z) (0 + 2) = erfc2b z 1 * cfQ (erfc2a z) (erfc2b z) 1 +
        erfc2a z 1 * cfQ (erfc2a z) (erfc2b z) 0 from rfl]
      rw [show 2 * 0 + 2 = 0 + 2 by rfl, SymWeight.pz_succ_succ, SymWeight.pz_one,
        SymWeight.pz_zero, zero_add, hl0]
      simp [cfQ, erfc2b, erfc2a]
      linear_combination (2 : ℂ) * hζ2
    · rw [show cfP (erfc2a z) (erfc2b z) (0 + 2) = erfc2b z 1 * cfP (erfc2a z) (erfc2b z) 1 +
        erfc2a z 1 * cfP (erfc2a z) (erfc2b z) 0 from rfl]
      rw [show 2 * 0 + 2 = 0 + 2 by rfl, SymWeight.qz_succ_succ, SymWeight.qz_one,
        SymWeight.qz_zero, zero_add, gaussSW_mom_zero]
      simp [cfP, erfc2b, erfc2a]
      field_simp
  | succ n ih =>
    obtain ⟨q1, q2, p1, p2⟩ := ih
    obtain ⟨hp, hq⟩ := gaussSW_pz_even n ζ
    refine ⟨q2, ?_, p2, ?_⟩
    · rw [show n + 1 + 2 = (n + 1) + 2 by rfl, show cfQ (erfc2a z) (erfc2b z) (n + 1 + 2) =
        erfc2b z (n + 2) * cfQ (erfc2a z) (erfc2b z) (n + 2) +
          erfc2a z (n + 2) * cfQ (erfc2a z) (erfc2b z) (n + 1) from rfl, q2, q1,
        show n + 2 = (n + 1) + 1 by ring, erfc2b_succ, show (n + 1) + 1 = n + 2 by ring,
        erfc2a_succ_succ, show 2 * (n + 1) + 2 = 2 * n + 4 by ring, hp]
      push_cast
      linear_combination (-(-2 : ℂ) ^ (n + 2) * gaussSW.pz (2 * n + 2) ζ) * hζ2
    · have e : ζ * cfP (erfc2a z) (erfc2b z) (n + 1 + 2) =
          erfc2b z (n + 2) * (ζ * cfP (erfc2a z) (erfc2b z) (n + 2)) +
            erfc2a z (n + 2) * (ζ * cfP (erfc2a z) (erfc2b z) (n + 1)) := by
        rw [show cfP (erfc2a z) (erfc2b z) (n + 1 + 2) =
          erfc2b z (n + 2) * cfP (erfc2a z) (erfc2b z) (n + 2) +
            erfc2a z (n + 2) * cfP (erfc2a z) (erfc2b z) (n + 1) from rfl]
        ring
      rw [e, p2, p1, show n + 2 = (n + 1) + 1 by ring, erfc2b_succ,
        show (n + 1) + 1 = n + 2 by ring, erfc2a_succ_succ,
        show 2 * (n + 1) + 2 = 2 * n + 4 by ring, hq]
      push_cast
      linear_combination ((z / √π) * (-2 : ℂ) ^ (n + 2) * gaussSW.qz (2 * n + 2) ζ) * hζ2

/-- `c · Y/(Y + m)` stays in the value region (`c, m > 0`). -/
theorem regA_of_good {u Y : ℂ} (h : GoodVal u Y) {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    (c : ℂ) * (Y / (Y + m)) ∈ e1RegA u := by
  have hY : GoodVal u (Y + m) := h.add_ofReal hm.le
  have hns : 0 < normSq (Y + m) := normSq_pos.mpr hY.ne_zero
  have him : (Y / (Y + m)).im = m * Y.im / normSq (Y + m) := by
    rw [div_im]; simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero]; ring
  rcases h with h | ⟨h1, h2⟩
  · left
    rw [Complex.im_ofReal_mul, him]
    have : 0 < u.im * (m * Y.im / normSq (Y + m)) := by
      rw [show u.im * (m * Y.im / normSq (Y + m)) = m * (u.im * Y.im) / normSq (Y + m) by ring]
      positivity
    nlinarith
  · right
    refine ⟨by rw [Complex.im_ofReal_mul, him, h1]; simp, ?_⟩
    rw [Complex.re_ofReal_mul, div_re]
    simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero, h1, mul_zero, zero_div]
    have : 0 < normSq (Y + m) := hns
    positivity

theorem erfcCF2_nonzero_aux {z : ℂ} (hz : 0 < z.re) : ∀ n : ℕ, ∀ w : ℂ,
    (((2 * (n : ℝ) + 1) / 2 : ℝ) : ℂ) + w / 2 ∈ e1RegA (z ^ 2) →
      CfNonzero (erfc2a z) (erfc2b z) (n + 1) w := by
  have hu := sq_mem_slitPlane hz
  intro n
  induction n with
  | zero =>
    intro w hw
    have hY := goodVal_add_of_regA hu hw
    refine ⟨?_, trivial⟩
    rw [show erfc2b z (0 + 1) + w = 2 * (z ^ 2 + ((((2 * ((0 : ℕ) : ℝ) + 1) / 2 : ℝ) : ℂ) +
      w / 2)) by rw [erfc2b_succ]; push_cast; ring]
    exact mul_ne_zero two_ne_zero hY.ne_zero
  | succ m ih =>
    intro w hw
    set Y := z ^ 2 + ((((2 * ((m + 1 : ℕ) : ℝ) + 1) / 2 : ℝ) : ℂ) + w / 2) with hYdef
    have hY := goodVal_add_of_regA hu hw
    rw [← hYdef] at hY
    have hYn := hY.add_ofReal (r := ((m + 1 : ℕ) : ℝ)) (by positivity)
    have hbw : erfc2b z (m + 1 + 1) + w = 2 * (Y + ((m + 1 : ℕ) : ℝ)) := by
      rw [erfc2b_succ, hYdef]; push_cast; ring
    refine ⟨by rw [hbw]; exact mul_ne_zero two_ne_zero hYn.ne_zero, ih _ ?_⟩
    have hval : (((2 * (m : ℝ) + 1) / 2 : ℝ) : ℂ) +
        erfc2a z (m + 1 + 1) / (erfc2b z (m + 1 + 1) + w) / 2 =
        ((((2 * (m : ℝ) + 1) / 2 : ℝ) : ℂ)) * (Y / (Y + ((m + 1 : ℕ) : ℝ))) := by
      rw [hbw, show m + 1 + 1 = m + 2 by ring, erfc2a_succ_succ]
      have h0 := hYn.ne_zero
      push_cast at h0 ⊢
      field_simp
      ring
    rw [hval]
    exact regA_of_good hY (by positivity) (by positivity)

theorem erfcCF2_nonzero {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    CfNonzero (erfc2a z) (erfc2b z) n 0 := by
  rcases n with _ | k
  · trivial
  · refine erfcCF2_nonzero_aux hz k 0 (Or.inr ⟨by simp, by simp; positivity⟩)

/-- **DLMF 7.9.2**: for `ℜz > 0`,
`√π e^{z²} erfc z = 2z/(2z² + 1 − 1·2/(2z² + 5 − 3·4/(2z² + 9 − ⋯)))`, with no zero
denominators (the even part of 7.9.1). -/
theorem dlmf_7_9_2 {z : ℂ} (hz : 0 < z.re) :
    (∀ n, CfNonzero (erfc2a z) (erfc2b z) n 0) ∧
      CfConverges (erfc2a z) (erfc2b z) (√π * cexp (z ^ 2) * erfc z) := by
  refine ⟨erfcCF2_nonzero hz, ?_⟩
  set ζ := I * z with hζdef
  have hζim : ζ.im ≠ 0 := by simp [hζdef]; exact hz.ne'
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  have hζ0 : ζ ≠ 0 := mul_ne_zero I_ne_zero hz0
  have hζ2 : ζ ^ 2 = -z ^ 2 := by rw [hζdef, mul_pow, I_sq]; ring
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have hconv : ∀ n, cfConv (erfc2a z) (erfc2b z) n =
      -(z / √π) * (gaussSW.qz (2 * n) ζ / gaussSW.pz (2 * n) ζ) / ζ := by
    intro n
    rw [dlmf_1_12_4 _ _ (erfcCF2_nonzero hz n), cfA, cfB]
    obtain ⟨q1, -, p1, -⟩ := erfcCF2_canonical z ζ hζ2 n
    have hpz := gaussSW.pz_ne_zero hζim (2 * n)
    have hP : cfP (erfc2a z) (erfc2b z) (n + 1) =
        -(z / √π) * (-2) ^ n * gaussSW.qz (2 * n) ζ / ζ := by
      rw [← p1]; field_simp
    rw [hP, q1]
    have h2 : ((-2 : ℂ)) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
  have h2n : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => show id n ≤ 2 * n by simp only [id]; omega) tendsto_id
  have hlim := (((gaussSW.tendsto_qz_div_pz_of_not_summable not_summable_gaussSW_lam
    hζim).comp h2n).const_mul (-(z / √π))).div_const ζ
  have hval : -(z / √π) * gaussSW.G ζ / ζ = √π * cexp (z ^ 2) * erfc z := by
    rw [sqrt_pi_exp_erfc_eq_G hz, ← hζdef, hζdef]
    field_simp
    rw [I_sq]
    ring
  rw [hval] at hlim
  exact hlim.congr fun n => (hconv n).symm

end Azurite.DLMF
