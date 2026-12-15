/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section8
public import Azurite.Texts.DLMF.Chapter6.Section9

@[expose] public section

/-!
# §8.9: continued fractions

**8.9.2 for real `a < 1`** (`dlmf_8_9_2`), on the full region `|ph z| < π`, with no zero
denominators. The method is that of 6.9.1 (`Chapter6/Section9.lean`, the case `a = 0`):

* By 8.6.4, `z^{−a} e^z Γ(a, z) = M(a, z)/Γ(1 − a)`, `M(a, z) = ∫₀^∞ t^{−a} e^{−t}/(z + t) dt`.
  With `t = x²` this is `−G(ζ)/(ζ Γ(1 − a))` (`igWeight_G`), `G` the Cauchy transform of the
  even weight `|x|^{1−2a} e^{−x²}` (`igWeight`) and `ζ = i√z`.
* Its moments are `m_{2j} = Γ(j + 1 − a)`. Its recurrence coefficients are
  `λ = 1 − a, 1, 2 − a, 2, 3 − a, 3, …` (`igWeight_lam`), from the closed forms
  `T(2n, 2k) = n! Γ(k + s) C(k, n)`, `T(2n+1, 2k+1) = n! Γ(k + 1 + s) C(k, n)`, `s = 1 − a`
  (`igT_closed`).
* The J-fraction contracts to the S-fraction `1/(z + λ₁/(1 + λ₂/(z + ⋯)))`
  (`sfCF_canonical`, generic over every `SymWeight`). §5.10 gives convergence since
  `∑ 1/√λₙ = ∞`. Invariant value regions give the nonzero denominators (`sfCF_nonzero`, generic).
* DLMF's form `z^{−1}/(1 + (1 − a)z^{−1}/(1 + z^{−1}/(1 + ⋯)))` is an equivalence transformation
  of it (`cfw_equiv`: the levels with `b = z` divided by `z`).

**Deferred.**
* 8.9.2 for complex `a`, and for real `a ≥ 1`. The weight `t^{−a} e^{−t}` is then not positive
  (or not integrable), and DLMF's source is Jones and Thron (1985).
* 8.9.1 (`Γ(a + 1) e^z γ*(a, z)` as a continued fraction for all `z`). It needs the
  correspondence of its convergents with the power series `∑ zᵏ/(a + 1)ₖ` and a tail argument
  (its normalized coefficients are `O(1/n)`), also from Jones and Thron (1985).
-/

open Complex Filter Topology Set MeasureTheory Polynomial
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The weight `|x|^{1−2a} e^{−x²}` -/

theorem integrable_abs_rpow_mul_exp_neg_sq {s : ℝ} (hs : -1 < s) :
    Integrable fun x : ℝ => |x| ^ s * Real.exp (-x ^ 2) := by
  have hpos : IntegrableOn (fun x : ℝ => |x| ^ s * Real.exp (-x ^ 2)) (Ioi 0) := by
    refine (integrableOn_rpow_mul_exp_neg_mul_sq one_pos hs).congr_fun (fun x hx => ?_)
      measurableSet_Ioi
    simp [abs_of_pos (show (0 : ℝ) < x from hx)]
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hpos⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
  simpa only [Function.comp_def, neg_sq, neg_preimage, neg_Iio, neg_zero, abs_neg] using hpos

theorem measurable_abs_rpow_mul_exp (r : ℝ) :
    Measurable fun x : ℝ => |x| ^ r * Real.exp (-x ^ 2) :=
  (continuous_abs.measurable.pow_const r).mul
    (Real.measurable_exp.comp (measurable_id.pow_const 2).neg)

/-- The even weight `w(x) = |x|^{1−2a} e^{−x²}`, `a < 1`: under `t = x²` its Cauchy transform is
the Stieltjes transform of `t^{−a} e^{−t}` on `(0, ∞)`. -/
noncomputable def igWeight (a : ℝ) (ha : a < 1) : SymWeight where
  w x := |x| ^ (1 - 2 * a) * Real.exp (-x ^ 2)
  nonneg x := mul_nonneg (Real.rpow_nonneg (abs_nonneg x) _) (Real.exp_pos _).le
  pos x hx := mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hx) _) (Real.exp_pos _)
  even x := by simp [abs_neg]
  integrable k := by
    refine (integrable_abs_rpow_mul_exp_neg_sq (s := k + (1 - 2 * a))
      (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)).mono'
      ((measurable_id.pow_const k).mul (measurable_abs_rpow_mul_exp _)).aestronglyMeasurable ?_
    filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with x hx
    have hx0 : 0 < |x| := abs_pos.mpr hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Real.rpow_nonneg hx0.le _),
      abs_of_pos (Real.exp_pos _), Real.rpow_add hx0, Real.rpow_natCast]
    ring_nf
    exact le_rfl

variable {a : ℝ} {ha : a < 1}

theorem igWeight_w (a : ℝ) (ha : a < 1) (x : ℝ) :
    (igWeight a ha).w x = |x| ^ (1 - 2 * a) * Real.exp (-x ^ 2) := rfl

theorem igWeight_mom_odd (a : ℝ) (ha : a < 1) (j : ℕ) : (igWeight a ha).mom (2 * j + 1) = 0 := by
  rw [← SymWeight.L_X_pow]
  refine (igWeight a ha).L_odd ?_
  rw [X_pow_comp, (odd_two_mul_add_one j).neg_pow]

/-- `m_{2j} = ∫ x^{2j} |x|^{1−2a} e^{−x²} dx = Γ(j + 1 − a)`. -/
theorem igWeight_mom_even (a : ℝ) (ha : a < 1) (j : ℕ) :
    (igWeight a ha).mom (2 * j) = Real.Gamma (j + 1 - a) := by
  set q : ℝ := 2 * j + (1 - 2 * a) with hq
  have hq1 : -1 < q := by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; rw [hq]; linarith
  have h1 : (igWeight a ha).mom (2 * j) = ∫ x : ℝ, |x| ^ q * Real.exp (-|x| ^ 2) := by
    refine integral_congr_ae ?_
    filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with x hx
    have hx0 : 0 < |x| := abs_pos.mpr hx
    show x ^ (2 * j) * (|x| ^ (1 - 2 * a) * Real.exp (-x ^ 2)) = |x| ^ q * Real.exp (-|x| ^ 2)
    rw [hq, Real.rpow_add hx0, sq_abs, show x ^ (2 * j) = |x| ^ (2 * j) by
      rw [pow_mul, pow_mul, sq_abs], ← Real.rpow_natCast]
    push_cast
    ring
  rw [h1, integral_comp_abs (f := fun y => y ^ q * Real.exp (-y ^ 2))]
  have h2 := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := q) (b := 1) two_pos hq1
    one_pos
  have h3 : ∫ x in Ioi (0 : ℝ), x ^ q * Real.exp (-x ^ 2) =
      ∫ x in Ioi (0 : ℝ), x ^ q * Real.exp (-1 * x ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [Real.rpow_two, neg_one_mul]
  rw [h3, h2, Real.one_rpow, one_mul, show (q + 1) / 2 = (j : ℝ) + 1 - a by rw [hq]; ring]
  ring

/-! ### The recurrence coefficients `λ = s, 1, s + 1, 2, s + 2, 3, …`, `s = 1 − a` -/

/-- The candidate coefficients: `c_{2j+1} = j + s`, `c_{2j} = j`. -/
noncomputable def igLam (s : ℝ) (m : ℕ) : ℝ :=
  if m % 2 = 1 then ((m / 2 : ℕ) : ℝ) + s else (m / 2 : ℕ)

theorem igLam_odd (s : ℝ) (n : ℕ) : igLam s (2 * n + 1) = n + s := by
  simp [igLam, show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega]

theorem igLam_even (s : ℝ) (n : ℕ) : igLam s (2 * n + 2) = n + 1 := by
  simp [igLam, show (2 * n + 2) % 2 = 0 by omega, show (2 * n + 2) / 2 = n + 1 by omega]

/-- The polynomials of the recurrence `R_{m+2} = x R_{m+1} − c_{m+1} R_m`. -/
noncomputable def igR (s : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => X * igR s (n + 1) - Polynomial.C (igLam s (n + 1)) * igR s n

/-- `T(n, k) = L(Rₙ xᵏ)`. -/
noncomputable def igT (a : ℝ) (ha : a < 1) (n k : ℕ) : ℝ :=
  (igWeight a ha).L (igR (1 - a) n * X ^ k)

theorem igT_succ_succ (a : ℝ) (ha : a < 1) (n k : ℕ) :
    igT a ha (n + 2) k = igT a ha (n + 1) (k + 1) - igLam (1 - a) (n + 1) * igT a ha n k := by
  simp only [igT, igR]
  rw [show (X * igR (1 - a) (n + 1) - Polynomial.C (igLam (1 - a) (n + 1)) * igR (1 - a) n) *
      X ^ k = igR (1 - a) (n + 1) * X ^ (k + 1) -
        Polynomial.C (igLam (1 - a) (n + 1)) * (igR (1 - a) n * X ^ k) by ring,
    SymWeight.L_sub, SymWeight.L_C_mul]

theorem igT_zero (a : ℝ) (ha : a < 1) (k : ℕ) : igT a ha 0 k = (igWeight a ha).mom k := by
  simp [igT, igR, SymWeight.L_X_pow]

theorem igT_one (a : ℝ) (ha : a < 1) (k : ℕ) : igT a ha 1 k = (igWeight a ha).mom (k + 1) := by
  simp only [igT, igR]
  rw [← pow_succ', SymWeight.L_X_pow]

/-- The closed forms `T(2n, 2k) = n! Γ(k + s) C(k, n)`, `T(2n+1, 2k+1) = n! Γ(k + 1 + s) C(k, n)`
(`s = 1 − a`), and `0` for mixed parities. -/
theorem igT_closed (a : ℝ) (ha : a < 1) : ∀ n k : ℕ,
    igT a ha (2 * n) (2 * k) = n ! * Real.Gamma (k + (1 - a)) * (k.choose n : ℝ) ∧
      igT a ha (2 * n) (2 * k + 1) = 0 ∧
      igT a ha (2 * n + 1) (2 * k + 1) = n ! * Real.Gamma (k + 1 + (1 - a)) * (k.choose n : ℝ) ∧
      igT a ha (2 * n + 1) (2 * k) = 0 := by
  have hs : 0 < 1 - a := by linarith
  intro n
  induction n with
  | zero =>
    intro k
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [mul_zero, igT_zero, igWeight_mom_even]; simp; ring_nf
    · simp [igT_zero, igWeight_mom_odd]
    · rw [mul_zero, igT_one, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, igWeight_mom_even]
      push_cast; simp; ring_nf
    · rw [mul_zero, igT_one, igWeight_mom_odd]
  | succ n ih =>
    have hc1 : igLam (1 - a) (2 * n + 1) = n + (1 - a) := igLam_odd _ n
    have hc2 : igLam (1 - a) (2 * n + 2) = n + 1 := igLam_even _ n
    have hG : ∀ k : ℕ, Real.Gamma (k + 1 + (1 - a)) = (k + (1 - a)) * Real.Gamma (k + (1 - a)) :=
      fun k => by
        rw [show (k : ℝ) + 1 + (1 - a) = (k + (1 - a)) + 1 by ring, Real.Gamma_add_one]
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
    have heven : ∀ k, igT a ha (2 * (n + 1)) (2 * k) =
        (n + 1)! * Real.Gamma (k + (1 - a)) * (k.choose (n + 1) : ℝ) := by
      intro k
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, igT_succ_succ, hc1, (ih k).2.2.1, (ih k).1]
      have hch : (k.choose (n + 1) : ℝ) * (n + 1) = (k.choose n : ℝ) * (k - n) := by
        rcases lt_or_ge k n with hk | hk
        · rw [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (by omega)]
          simp
        · have := Nat.choose_succ_right_eq k n
          rw [← Nat.cast_sub hk]
          exact_mod_cast this
      rw [Nat.factorial_succ]
      push_cast
      linear_combination ((n ! : ℝ) * (k.choose n : ℝ)) * hG k -
        ((n ! : ℝ) * Real.Gamma (k + (1 - a))) * hch
    have hoddeven : ∀ k, igT a ha (2 * (n + 1)) (2 * k + 1) = 0 := by
      intro k
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, igT_succ_succ, hc1,
        show 2 * k + 1 + 1 = 2 * (k + 1) by ring, (ih (k + 1)).2.2.2, (ih k).2.1]
      ring
    intro k
    refine ⟨heven k, hoddeven k, ?_, ?_⟩
    · rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, igT_succ_succ,
        show 2 * n + 1 + 1 = 2 * n + 2 by ring, hc2,
        show 2 * n + 2 = 2 * (n + 1) by ring, show 2 * k + 1 + 1 = 2 * (k + 1) by ring,
        heven (k + 1), (ih k).2.2.1, Nat.choose_succ_succ]
      rw [Nat.factorial_succ]
      push_cast
      ring
    · rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, igT_succ_succ,
        show 2 * n + 1 + 1 = 2 * n + 2 by ring, hc2,
        show 2 * n + 2 = 2 * (n + 1) by ring, hoddeven k, (ih k).2.2.2]
      ring

theorem igT_diag (a : ℝ) (ha : a < 1) (n : ℕ) :
    igT a ha (2 * n) (2 * n) = n ! * Real.Gamma (n + (1 - a)) ∧
      igT a ha (2 * n + 1) (2 * n + 1) = n ! * Real.Gamma (n + 1 + (1 - a)) := by
  refine ⟨?_, ?_⟩
  · rw [(igT_closed a ha n n).1, Nat.choose_self]; simp
  · rw [(igT_closed a ha n n).2.2.1, Nat.choose_self]; simp

/-- **The recurrence coefficients of `|x|^{1−2a} e^{−x²}`**: the orthogonal polynomials are the
`Rₙ`, and `λ_{m+1} = c_{m+1}`. -/
theorem igWeight_P_lam (a : ℝ) (ha : a < 1) : ∀ n : ℕ,
    (igWeight a ha).P n = igR (1 - a) n ∧ (igWeight a ha).P (n + 1) = igR (1 - a) (n + 1) ∧
      (igWeight a ha).lam (n + 1) = igLam (1 - a) (n + 1) := by
  have hs : 0 < 1 - a := by linarith
  have hT : ∀ m, (igWeight a ha).P m = igR (1 - a) m → (igWeight a ha).h m = igT a ha m m :=
    fun m h => by rw [SymWeight.h, h]; rfl
  have hGpos : ∀ j : ℕ, 0 < Real.Gamma (j + (1 - a)) := fun j =>
    Real.Gamma_pos_of_pos (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith)
  have hlam : ∀ n, (igWeight a ha).P n = igR (1 - a) n →
      (igWeight a ha).P (n + 1) = igR (1 - a) (n + 1) →
      (igWeight a ha).lam (n + 1) = igLam (1 - a) (n + 1) := by
    intro n h0 h1
    rw [SymWeight.lam, Nat.add_sub_cancel, hT _ h1, hT _ h0]
    rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [show j + j = 2 * j by ring, (igT_diag a ha j).2, (igT_diag a ha j).1, igLam_odd,
        show (j : ℝ) + 1 + (1 - a) = (j + (1 - a)) + 1 by ring,
        Real.Gamma_add_one (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith)]
      have := hGpos j
      have : (j ! : ℝ) ≠ 0 := by positivity
      field_simp
    · rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, (igT_diag a ha (j + 1)).1, (igT_diag a ha j).2,
        show 2 * (j + 1) = 2 * j + 2 by ring, igLam_even, Nat.factorial_succ]
      have h1 : 0 < Real.Gamma (j + 1 + (1 - a)) := Real.Gamma_pos_of_pos (by
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith)
      have : (j ! : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
  intro n
  induction n with
  | zero =>
    have h0 : (igWeight a ha).P 0 = igR (1 - a) 0 := by rw [SymWeight.P_zero]; rfl
    have h1 : (igWeight a ha).P 1 = igR (1 - a) 1 := by rw [SymWeight.P_one]; rfl
    exact ⟨h0, h1, hlam 0 h0 h1⟩
  | succ n ih =>
    obtain ⟨h0, h1, hl⟩ := ih
    have h2 : (igWeight a ha).P (n + 2) = igR (1 - a) (n + 2) := by
      rw [SymWeight.P_succ_succ, h1, h0, hl]; rfl
    exact ⟨h1, h2, hlam (n + 1) h1 h2⟩

theorem igWeight_lam (a : ℝ) (ha : a < 1) (n : ℕ) :
    (igWeight a ha).lam (n + 1) = igLam (1 - a) (n + 1) :=
  (igWeight_P_lam a ha n).2.2

theorem not_summable_igWeight_lam (a : ℝ) (ha : a < 1) :
    ¬Summable fun n => 1 / √((igWeight a ha).lam (n + 1)) := by
  have hs : 0 < 1 - a := by linarith
  intro hsum
  have h0 : ¬Summable (fun n : ℕ => 1 / ((n : ℝ) ^ ((1 : ℝ) / 2))) := by
    rw [Real.summable_one_div_nat_rpow]; norm_num
  apply h0
  rw [← summable_nat_add_iff 1]
  have hc : 0 < √(2 - a) := Real.sqrt_pos.mpr (by linarith)
  refine (hsum.mul_left (√(2 - a))).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  rw [igWeight_lam, ← Real.sqrt_eq_rpow]
  have hl : 0 < igLam (1 - a) (n + 1) := by
    rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [show j + j + 1 = 2 * j + 1 by ring, igLam_odd]; positivity
    · rw [show 2 * j + 1 + 1 = 2 * j + 2 by ring, igLam_even]; positivity
  have hle : igLam (1 - a) (n + 1) ≤ (2 - a) * ((n + 1 : ℕ) : ℝ) := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [show j + j + 1 = 2 * j + 1 by ring, igLam_odd]
      push_cast
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith
    · rw [show 2 * j + 1 + 1 = 2 * j + 2 by ring, igLam_even]
      push_cast
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [div_eq_mul_inv, one_mul, ← one_div, mul_one_div, le_div_iff₀ (Real.sqrt_pos.mpr hl),
    div_mul_eq_mul_div, one_mul, div_le_iff₀ (Real.sqrt_pos.mpr hn1)]
  calc √(igLam (1 - a) (n + 1)) ≤ √((2 - a) * ((n + 1 : ℕ) : ℝ)) := Real.sqrt_le_sqrt hle
    _ = √(2 - a) * √((n + 1 : ℕ) : ℝ) := Real.sqrt_mul (by linarith) _

/-! ### The bridge `G(ζ) = −ζ M(a, z)`, `ζ = i √z` -/

theorem integrable_igWeight (a : ℝ) (ha : a < 1) : Integrable (igWeight a ha).w := by
  simpa using (igWeight a ha).integrable 0

/-- **The bridge**: the Cauchy transform of `|x|^{1−2a} e^{−x²}` at `ζ = i√z` is `−ζ M(a, z)`
(pair `x` with `−x`, then `t = x²`). -/
theorem igWeight_G (a : ℝ) (ha : a < 1) {z : ℂ} (hz : z ∈ slitPlane) :
    (igWeight a ha).G (e1Zeta z) = -(e1Zeta z * incGammaStieltjes a z) := by
  set W := igWeight a ha
  set ζ := e1Zeta z with hζdef
  have hz0 := slitPlane_ne_zero hz
  have hζim : ζ.im ≠ 0 := (e1Zeta_im_pos hz).ne'
  have hζ2 : ζ ^ 2 = -z := e1Zeta_sq hz0
  set f : ℝ → ℂ := fun x => (W.w x : ℂ) / (ζ - x) with hf
  have hfi : Integrable f := SymWeight.integrable_ofReal_div_sub (integrable_igWeight a ha) hζim
  have hsplit : ∫ x, f x = ∫ x in Ioi (0 : ℝ), (f x + f (-x)) := by
    rw [← intervalIntegral.integral_Iic_add_Ioi hfi.integrableOn hfi.integrableOn, add_comm,
      integral_add hfi.integrableOn (hfi.comp_neg.integrableOn)]
    congr 1
    rw [integral_comp_neg_Ioi, neg_zero]
  set g : ℝ → ℂ := fun t => ((t ^ (-a) : ℝ) : ℂ) * cexp (-(t : ℂ)) / (ζ ^ 2 - (t : ℂ)) with hg
  have hpt : ∀ x : ℝ, 0 < x → f x + f (-x) =
      ζ * ((|(2 : ℝ)| * x ^ ((2 : ℝ) - 1)) • g (x ^ (2 : ℝ))) := by
    intro x hx
    have h1 : ζ - x ≠ 0 := SymWeight.sub_ofReal_ne_zero hζim x
    have h2 : ζ + x ≠ 0 := by
      have := SymWeight.sub_ofReal_ne_zero hζim (-x)
      simpa [sub_neg_eq_add] using this
    have h3 : ζ ^ 2 - ((x ^ (2 : ℝ) : ℝ) : ℂ) ≠ 0 := by
      rw [Real.rpow_two, show ζ ^ 2 - ((x ^ 2 : ℝ) : ℂ) = (ζ - x) * (ζ + x) by push_cast; ring]
      exact mul_ne_zero h1 h2
    have hxw : (x ^ (2 : ℝ)) ^ (-a) = x ^ (-2 * a) := by
      rw [← Real.rpow_mul hx.le]; ring_nf
    have hw : x ^ (1 - 2 * a) = x * x ^ (-2 * a) := by
      rw [show 1 - 2 * a = 1 + -2 * a by ring, Real.rpow_add hx, Real.rpow_one]
    simp only [hf, hg, igWeight_w, W, abs_neg, neg_sq, abs_of_pos hx, real_smul, abs_two,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, hxw, hw]
    rw [Real.rpow_two] at h3 ⊢
    push_cast
    rw [sub_neg_eq_add]
    push_cast at h3
    field_simp
    ring
  have hsub := integral_comp_rpow_Ioi g (p := 2) two_ne_zero
  have hcongr : ∫ x in Ioi (0 : ℝ), (f x + f (-x)) =
      ζ * ∫ x in Ioi (0 : ℝ), (|(2 : ℝ)| * x ^ ((2 : ℝ) - 1)) • g (x ^ (2 : ℝ)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx => hpt x hx
  rw [SymWeight.G, hsplit, hcongr, hsub, incGammaStieltjes, ← integral_const_mul,
    ← integral_const_mul, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
  rw [hg]
  simp only
  rw [Complex.ofReal_cpow ht0, hζ2, show -z - (t : ℂ) = -(z + t) by ring, div_neg]
  push_cast
  ring

/-! ### The S-fraction of a symmetric weight (generic) -/

/-- The partial numerators `a₁ = 1`, `a_k = λ_{k−1}` (`k ≥ 2`) of the S-fraction
`1/(z + λ₁/(1 + λ₂/(z + ⋯)))` of a symmetric weight. -/
noncomputable def sfCFa (W : SymWeight) (k : ℕ) : ℂ :=
  if k = 0 then 0 else if k = 1 then 1 else (W.lam (k - 1) : ℂ)

theorem sfCFa_even (W : SymWeight) (n : ℕ) : sfCFa W (2 * n + 2) = W.lam (2 * n + 1) := by
  simp [sfCFa]

theorem sfCFa_odd (W : SymWeight) (n : ℕ) : sfCFa W (2 * n + 3) = W.lam (2 * n + 2) := by
  simp [sfCFa, show 2 * n + 3 ≠ 1 by omega]

/-- **The contraction**: the canonical denominators and numerators of the S-fraction are, up to
signs, a factor `ζ` and the factor `m₀`, `Pₙ(ζ)` and `Qₙ(ζ)`, `ζ² = −z`. -/
theorem sfCF_canonical (W : SymWeight) (z ζ : ℂ) (hζ2 : ζ ^ 2 = -z) : ∀ n : ℕ,
    cfQ (sfCFa W) (e1CFb z) (2 * n + 1) = (-1) ^ n * W.pz (2 * n) ζ ∧
      cfQ (sfCFa W) (e1CFb z) (2 * n + 2) = (-1) ^ (n + 1) * ζ * W.pz (2 * n + 1) ζ ∧
      (W.mom 0 : ℂ) * ζ * cfP (sfCFa W) (e1CFb z) (2 * n + 1) =
        (-1) ^ (n + 1) * W.qz (2 * n) ζ ∧
      (W.mom 0 : ℂ) * cfP (sfCFa W) (e1CFb z) (2 * n + 2) = (-1) ^ n * W.qz (2 * n + 1) ζ := by
  have eQ : ∀ k, cfQ (sfCFa W) (e1CFb z) (k + 2) =
      e1CFb z (k + 1) * cfQ (sfCFa W) (e1CFb z) (k + 1) +
        sfCFa W (k + 1) * cfQ (sfCFa W) (e1CFb z) k := fun k => rfl
  have eP : ∀ k, cfP (sfCFa W) (e1CFb z) (k + 2) =
      e1CFb z (k + 1) * cfP (sfCFa W) (e1CFb z) (k + 1) +
        sfCFa W (k + 1) * cfP (sfCFa W) (e1CFb z) k := fun k => rfl
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [cfQ, SymWeight.pz_zero]
    · rw [eQ, SymWeight.pz_one]
      simp [cfQ, e1CFb, sfCFa]
      linear_combination hζ2
    · simp [cfP, e1CFb, SymWeight.qz_zero]
    · rw [eP]
      simp [cfP, e1CFb, sfCFa, SymWeight.qz_one]
  | succ n ih =>
    obtain ⟨q1, q2, p1, p2⟩ := ih
    have hQ3 : cfQ (sfCFa W) (e1CFb z) (2 * (n + 1) + 1) =
        (-1) ^ (n + 1) * W.pz (2 * (n + 1)) ζ := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, eQ,
        show 2 * n + 1 + 1 = 2 * n + 2 by ring, e1CFb_even, sfCFa_even, q2, q1,
        show 2 * (n + 1) = 2 * n + 2 by ring, SymWeight.pz_succ_succ]
      ring
    have hP3 : (W.mom 0 : ℂ) * ζ * cfP (sfCFa W) (e1CFb z) (2 * (n + 1) + 1) =
        (-1) ^ (n + 1 + 1) * W.qz (2 * (n + 1)) ζ := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, eP,
        show 2 * n + 1 + 1 = 2 * n + 2 by ring, e1CFb_even, sfCFa_even,
        show 2 * (n + 1) = 2 * n + 2 by ring, SymWeight.qz_succ_succ]
      linear_combination ζ * p2 + (W.lam (2 * n + 1) : ℂ) * p1
    refine ⟨hQ3, ?_, hP3, ?_⟩
    · rw [show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by ring, eQ,
        show 2 * n + 2 + 1 = 2 * (n + 1) + 1 by ring, e1CFb_odd,
        show 2 * (n + 1) + 1 = 2 * n + 3 by ring, sfCFa_odd,
        show 2 * n + 3 = 2 * (n + 1) + 1 by ring, hQ3, q2,
        show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, SymWeight.pz_succ_succ,
        show 2 * n + 1 + 1 = 2 * n + 2 by ring, show 2 * (n + 1) = 2 * n + 2 by ring]
      linear_combination ((-1) ^ (n + 1) * W.pz (2 * n + 2) ζ) * hζ2
    · rw [show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by ring, eP,
        show 2 * n + 2 + 1 = 2 * (n + 1) + 1 by ring, e1CFb_odd,
        show 2 * (n + 1) + 1 = 2 * n + 3 by ring, sfCFa_odd,
        show 2 * n + 3 = (2 * n + 1) + 2 by ring, SymWeight.qz_succ_succ,
        show 2 * n + 1 + 1 = 2 * n + 2 by ring]
      rw [show 2 * (n + 1) + 1 = 2 * n + 3 by ring, show 2 * (n + 1) = 2 * n + 2 by ring,
        show 2 * n + 3 = (2 * n + 1) + 2 by ring] at hP3
      linear_combination ((W.mom 0 : ℂ) * cfP (sfCFa W) (e1CFb z) (2 * n + 1 + 2)) * hζ2 +
        (-ζ) * hP3 + (W.lam (2 * n + 2) : ℂ) * p2

/-- No zero denominators in the S-fraction off the cut (generic: the `λₖ` are positive). -/
theorem sfCF_nonzero_aux (W : SymWeight) {z : ℂ} (hz : z ∈ slitPlane) : ∀ n : ℕ, ∀ w : ℂ,
    (if n % 2 = 1 then w ∈ e1RegA z else w ∈ e1RegB z) →
      CfNonzero (sfCFa W) (e1CFb z) n w := by
  have hzc : 0 < z.im * z.im ∨ (z.im = 0 ∧ 0 < z.re) := by
    rcases (mem_slitPlane_iff.mp hz) with h | h
    · rcases eq_or_ne z.im 0 with h' | h'
      · exact Or.inr ⟨h', h⟩
      · exact Or.inl (mul_self_pos.mpr h')
    · exact Or.inl (mul_self_pos.mpr h)
  intro n
  induction n with
  | zero => intro _ _; trivial
  | succ n ih =>
    intro w hw
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hb : e1CFb z (m + m + 1) = z := by rw [← two_mul, e1CFb_odd]
      have hwA : w ∈ e1RegA z := by
        simpa [show (m + m + 1) % 2 = 1 by omega] using hw
      have hsum : z + w ≠ 0 ∧ (0 < z.im * (z + w).im ∨ ((z + w).im = 0 ∧ 0 < (z + w).re)) := by
        rcases hwA with h | ⟨h1, h2⟩ <;> rcases hzc with hc | ⟨hc1, hc2⟩
        · have : 0 < z.im * (z + w).im := by rw [add_im]; nlinarith
          exact ⟨fun h0 => by rw [h0] at this; simp at this, Or.inl this⟩
        · rw [hc1] at h; simp at h
        · have : 0 < z.im * (z + w).im := by rw [add_im, h1, add_zero]; exact hc
          exact ⟨fun h0 => by rw [h0] at this; simp at this, Or.inl this⟩
        · have hre : 0 < (z + w).re := by rw [add_re]; linarith
          exact ⟨fun h0 => by rw [h0] at hre; simp at hre,
            Or.inr ⟨by rw [add_im, hc1, h1, add_zero], hre⟩⟩
      refine ⟨by rw [hb]; exact hsum.1, ?_⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · trivial
      · refine ih _ ?_
        rw [ite_eq_right (by omega)]
        have ha : sfCFa W (m + m + 1) = ((W.lam (m + m) : ℝ) : ℂ) := by
          have h1 : m + m + 1 ≠ 1 := by omega
          have h0 : m + m + 1 ≠ 0 := by omega
          simp only [sfCFa, h0, h1, ↓reduceIte, Nat.add_sub_cancel]
        rw [ha, hb]
        set v := z + w
        have hns : 0 < normSq v := normSq_pos.mpr hsum.1
        have hm' : 0 < W.lam (m + m) := W.lam_pos _
        rcases hsum.2 with h | ⟨h1, h2⟩
        · left
          rw [im_ofReal_div, mul_div_assoc', div_neg_iff]
          right
          exact ⟨by nlinarith, hns⟩
        · right
          refine ⟨by rw [im_ofReal_div, h1]; simp, ?_⟩
          rw [div_re]
          simp only [ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
          positivity
    · have hb : e1CFb z (2 * m + 1 + 1) = 1 := e1CFb_even z m
      have hwB : w ∈ e1RegB z := by
        simpa [show (2 * m + 1 + 1) % 2 = 0 by omega] using hw
      have ha : sfCFa W (2 * m + 1 + 1) = ((W.lam (2 * m + 1) : ℝ) : ℂ) := sfCFa_even W m
      have hsum : 1 + w ≠ 0 ∧ (z.im * (1 + w).im < 0 ∨ ((1 + w).im = 0 ∧ 0 < (1 + w).re)) := by
        rcases hwB with h | ⟨h1, h2⟩
        · have him : (1 + w).im = w.im := by simp
          have hw0 : w.im ≠ 0 := fun h0 => by rw [h0, mul_zero] at h; exact lt_irrefl _ h
          exact ⟨fun h0 => hw0 (by rw [← him, h0, zero_im]), Or.inl (by rw [him]; exact h)⟩
        · have hre : 0 < (1 + w).re := by simp; linarith
          exact ⟨fun h0 => by rw [h0] at hre; simp at hre, Or.inr ⟨by simp [h1], hre⟩⟩
      refine ⟨by rw [hb]; exact hsum.1, ih _ ?_⟩
      rw [ite_eq_left (by omega), ha, hb]
      set v := 1 + w
      have hns : 0 < normSq v := normSq_pos.mpr hsum.1
      have hm' : 0 < W.lam (2 * m + 1) := W.lam_pos _
      rcases hsum.2 with h | ⟨h1, h2⟩
      · left
        rw [im_ofReal_div, mul_div_assoc']
        exact div_pos (by nlinarith) hns
      · right
        refine ⟨by rw [im_ofReal_div, h1]; simp, ?_⟩
        rw [div_re]
        simp only [ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
        positivity

theorem sfCF_nonzero (W : SymWeight) {z : ℂ} (hz : z ∈ slitPlane) (n : ℕ) :
    CfNonzero (sfCFa W) (e1CFb z) n 0 := by
  refine sfCF_nonzero_aux W hz n 0 ?_
  split_ifs
  · exact Or.inr ⟨by simp, by simp⟩
  · exact Or.inr ⟨by simp, by simp⟩

/-- **The S-fraction converges to `−G(ζ)/(m₀ ζ)`**, `ζ = i√z`, when `∑ 1/√λₙ = ∞`. -/
theorem sfCF_converges (W : SymWeight) (hdiv : ¬Summable fun n => 1 / √(W.lam (n + 1)))
    {z : ℂ} (hz : z ∈ slitPlane) :
    CfConverges (sfCFa W) (e1CFb z) (-W.G (e1Zeta z) / ((W.mom 0 : ℂ) * e1Zeta z)) := by
  set ζ := e1Zeta z with hζdef
  have hz0 := slitPlane_ne_zero hz
  have hζim : ζ.im ≠ 0 := (e1Zeta_im_pos hz).ne'
  have hζ0 : ζ ≠ 0 := fun h => hζim (by rw [h, zero_im])
  have hζ2 : ζ ^ 2 = -z := e1Zeta_sq hz0
  have hm0 : (W.mom 0 : ℂ) ≠ 0 := by
    have : 0 < W.mom 0 := by
      have h := W.h_pos 0
      rwa [SymWeight.h, SymWeight.P_zero, one_mul, SymWeight.L_X_pow] at h
    exact_mod_cast this.ne'
  have hconv : ∀ n, cfConv (sfCFa W) (e1CFb z) n =
      -(W.qz n ζ / W.pz n ζ) / ((W.mom 0 : ℂ) * ζ) := by
    intro n
    rw [dlmf_1_12_4 _ _ (sfCF_nonzero W hz n), cfA, cfB]
    have hpz := W.pz_ne_zero hζim n
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · obtain ⟨q1, -, p1, -⟩ := sfCF_canonical W z ζ hζ2 m
      rw [show m + m + 1 = 2 * m + 1 by ring, q1, show m + m = 2 * m by ring]
      have hP : cfP (sfCFa W) (e1CFb z) (2 * m + 1) =
          (-1) ^ (m + 1) * W.qz (2 * m) ζ / ((W.mom 0 : ℂ) * ζ) := by
        rw [← p1]; field_simp
      rw [hP]
      have hs : ((-1 : ℂ)) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp
      ring
    · obtain ⟨-, q2, -, p2⟩ := sfCF_canonical W z ζ hζ2 m
      rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, q2]
      have hP : cfP (sfCFa W) (e1CFb z) (2 * m + 2) =
          (-1) ^ m * W.qz (2 * m + 1) ζ / (W.mom 0 : ℂ) := by
        rw [← p2]; field_simp
      rw [hP]
      have hs : ((-1 : ℂ)) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp
      ring
  have hlim := ((W.tendsto_qz_div_pz_of_not_summable hdiv hζim).neg).div_const
    ((W.mom 0 : ℂ) * ζ)
  exact hlim.congr fun n => (hconv n).symm

/-! ### Equivalence transformations -/

/-- Dividing the levels of a continued fraction by `e`: with `b_{n+1} = e_{n+1} b′_{n+1}` and
`a′_{n+1} = a_{n+1}/(eₙ e_{n+1})`, `e₀ = 1`, the approximants agree and so do the zero
denominators. -/
theorem cfw_equiv {a b a' b' e : ℕ → ℂ} (he0 : e 0 = 1) (he : ∀ n, e n ≠ 0) (hb0 : b' 0 = b 0)
    (hb : ∀ n, b (n + 1) = e (n + 1) * b' (n + 1))
    (ha : ∀ n, a' (n + 1) = a (n + 1) / (e n * e (n + 1))) :
    ∀ n w, cfw a' b' n (w / e n) = cfw a b n w ∧
      (CfNonzero a' b' n (w / e n) ↔ CfNonzero a b n w) := by
  have key : ∀ n w, b' (n + 1) + w / e (n + 1) = (b (n + 1) + w) / e (n + 1) := fun n w => by
    rw [hb]; field_simp [he (n + 1)]
  have harg : ∀ n w, a' (n + 1) / (b' (n + 1) + w / e (n + 1)) =
      a (n + 1) / (b (n + 1) + w) / e n := fun n w => by
    rw [key, ha]
    by_cases h0 : b (n + 1) + w = 0
    · simp [h0]
    · have := he n; have := he (n + 1)
      field_simp
  intro n
  induction n with
  | zero => intro w; simp [cfw, he0, hb0, CfNonzero]
  | succ n ih =>
    intro w
    refine ⟨?_, ?_⟩
    · simp only [cfw]
      rw [harg, (ih _).1]
    · simp only [CfNonzero]
      rw [harg, (ih _).2, key, div_ne_zero_iff, and_iff_left (he (n + 1))]

/-! ### 8.9.2 -/

/-- The partial numerators of 8.9.2: `a₁ = z^{−1}`, `a_{2m} = (m − a) z^{−1}`,
`a_{2m+1} = m z^{−1}`; all partial denominators are `1` (`b₀ = 0`). -/
noncomputable def incGammaCFa (a : ℝ) (z : ℂ) (k : ℕ) : ℂ :=
  if k = 0 then 0 else if k = 1 then z⁻¹
  else if k % 2 = 0 then (((k / 2 : ℕ) : ℂ) - a) * z⁻¹ else ((k / 2 : ℕ) : ℂ) * z⁻¹

def incGammaCFb (k : ℕ) : ℂ := if k = 0 then 0 else 1

theorem incGammaCFa_eq (a : ℝ) (ha : a < 1) (z : ℂ) (k : ℕ) :
    incGammaCFa a z k = sfCFa (igWeight a ha) k / z := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k <;> simp [incGammaCFa, sfCFa, div_eq_mul_inv]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m + 2 = 2 * m + 2 by ring, sfCFa_even, show 2 * m + 1 = 2 * m + 1 from rfl,
        igWeight_lam a ha (2 * m), igLam_odd]
      simp only [incGammaCFa, show 2 * m + 2 ≠ 0 by omega, show 2 * m + 2 ≠ 1 by omega,
        show (2 * m + 2) % 2 = 0 by omega, show (2 * m + 2) / 2 = m + 1 by omega, ↓reduceIte,
        div_eq_mul_inv]
      push_cast
      ring
    · rw [show 2 * m + 1 + 2 = 2 * m + 3 by ring, sfCFa_odd,
        show 2 * m + 2 = (2 * m + 1) + 1 by ring, igWeight_lam a ha (2 * m + 1),
        show 2 * m + 1 + 1 = 2 * m + 2 by ring, igLam_even]
      simp [incGammaCFa, show (2 * m + 3) % 2 = 1 by omega, show (2 * m + 3) / 2 = m + 1 by omega,
        show 2 * m + 3 ≠ 1 by omega, div_eq_mul_inv]

/-- **DLMF 8.9.2**: `z^{−a} e^z Γ(a, z) = z^{−1}/(1 + (1 − a)z^{−1}/(1 + z^{−1}/(1 +
(2 − a)z^{−1}/(1 + 2z^{−1}/(1 + ⋯)))))`, for real `a < 1` and `|ph z| < π`: no zero denominators,
and convergence. -/
theorem dlmf_8_9_2 {a : ℝ} (ha : a < 1) {z : ℂ} (hz : z ∈ slitPlane) :
    (∀ n, CfNonzero (incGammaCFa a z) incGammaCFb n 0) ∧
      CfConverges (incGammaCFa a z) incGammaCFb (z ^ (-(a : ℂ)) * cexp z * incGammaUpper a z) := by
  set W := igWeight a ha
  have hz0 := slitPlane_ne_zero hz
  set e : ℕ → ℂ := fun k => if k % 2 = 1 then z else 1 with he
  have heq := cfw_equiv (a := sfCFa W) (b := e1CFb z) (a' := incGammaCFa a z)
    (b' := incGammaCFb) (e := e) (by simp [he])
    (fun k => by simp only [he]; split_ifs <;> simp [hz0])
    (by simp [incGammaCFb, e1CFb])
    (fun n => by
      simp only [he, e1CFb, incGammaCFb]
      split_ifs <;> simp_all)
    (fun n => by
      rw [incGammaCFa_eq a ha]
      simp only [he]
      split_ifs with h1 h2 h2 <;> (try simp only [mul_one, one_mul]) <;> first | rfl | omega)
  have hconv : ∀ n, cfConv (incGammaCFa a z) incGammaCFb n = cfConv (sfCFa W) (e1CFb z) n :=
    fun n => by simpa [cfConv] using (heq n 0).1
  refine ⟨fun n => by simpa using ((heq n 0).2).mpr (sfCF_nonzero W hz n), ?_⟩
  -- the value
  have hG := igWeight_G a ha hz
  have h864 := dlmf_8_6_4 (a := (a : ℂ)) (by simpa using ha) hz
  have hm0 : W.mom 0 = Real.Gamma (1 - a) := by
    have := igWeight_mom_even a ha 0
    simpa using this
  have hΓ : (Real.Gamma (1 - a) : ℂ) = Gamma (1 - (a : ℂ)) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.Gamma_ofReal]
  have hGne : Gamma (1 - (a : ℂ)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hζ0 : e1Zeta z ≠ 0 := fun h => (e1Zeta_im_pos hz).ne' (by rw [h, zero_im])
  have hza : z ^ (a : ℂ) ≠ 0 := cpow_ne_zero_of_ne hz0 _
  have hval : -W.G (e1Zeta z) / ((W.mom 0 : ℂ) * e1Zeta z) =
      z ^ (-(a : ℂ)) * cexp z * incGammaUpper a z := by
    rw [hG, hm0, hΓ, h864, ← incGammaStieltjes, cpow_neg]
    have hee : cexp z * cexp (-z) = 1 := by rw [← Complex.exp_add, add_neg_cancel, exp_zero]
    field_simp
    linear_combination (-incGammaStieltjes a z) * hee
  have h := sfCF_converges W (not_summable_igWeight_lam a ha) hz
  rw [hval] at h
  exact h.congr fun n => (hconv n).symm

end Azurite.DLMF
