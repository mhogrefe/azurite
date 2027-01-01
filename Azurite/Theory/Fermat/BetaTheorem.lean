/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.BetaValue
public import Azurite.Theory.Fermat.SecondAssembly

@[expose] public section

/-!
# Schneider's theorem on the Beta function

`docs/schneider_beta_plan.md`, F8.7.

**`transcendental_beta`** (Schneider 1941): for rational `a`, `b` such that none of `a`, `b`,
`a + b` is an integer, `B(a, b) = Γ(a)Γ(b)/Γ(a + b)` is transcendental.

* `transcendental_pi_div_beta_of_rat`: `π/B(a, b)` is transcendental for `a, b > 0`, `a + b < 1`
  (periods of the second kind of the Fermat curves).
* `dlmfBeta_one_sub`: the reflection formula
  `B(1 − a, 1 − b) = sin π(a + b)/((1 − a − b)·sin πa·sin πb) · π/B(a, b)`.
* `exists_gamma_shift`: `Γ(x + m) = q·Γ(x)` with `q` rational and nonzero, for `x` not an
  integer.
* `transcendental_betaIntegral`: the statement for Euler's integral.
* `irrational_beta_of_den_ne_one`: the form used by `AzBigExpFloat` (real Gamma function).
-/

namespace Azurite.Fermat

open Complex Azurite.DLMF
open scoped Real

theorem transcendental_mul_of_isAlgebraic {c x : ℂ} (hc : IsAlgebraic ℚ c) (hc0 : c ≠ 0)
    (hx : Transcendental ℚ x) : Transcendental ℚ (c * x) := by
  intro h
  apply hx
  have h1 : x = c⁻¹ * (c * x) := by field_simp
  rw [h1]
  exact hc.inv.mul h

/-! ### Sines of rational multiples of `π` -/

theorem isAlgebraic_cexp_pi_rat (q : ℚ) : IsAlgebraic ℚ (cexp (π * I * q)) := by
  have hden := q.den_pos
  refine IsAlgebraic.of_pow (n := 2 * q.den) (by omega) ?_
  rw [← Complex.exp_natCast_mul]
  have h : ((2 * q.den : ℕ) : ℂ) * (π * I * q) = (q.num : ℂ) * (2 * π * I) := by
    have hq : (q : ℂ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
    push_cast
    linear_combination (2 * π * I : ℂ) * hq
  rw [h, Complex.exp_int_mul_two_pi_mul_I]
  exact isAlgebraic_one

theorem isAlgebraic_csin_pi_rat (q : ℚ) : IsAlgebraic ℚ (Complex.sin (π * q)) := by
  have hmem : ∀ {x : ℂ}, x ∈ algebraicClosure ℚ ℂ ↔ IsAlgebraic ℚ x := mem_algebraicClosure_iff
  have hI : I ∈ algebraicClosure ℚ ℂ := by
    have := isAlgebraic_ratCast_add_mul_I 0 1
    simpa using hmem.mpr this
  have he := hmem.mpr (isAlgebraic_cexp_pi_rat q)
  have e1 : cexp (π * q * I) = cexp (π * I * q) := by
    congr 1
    ring
  have e2 : cexp (-(π * q) * I) = (cexp (π * I * q))⁻¹ := by
    rw [← Complex.exp_neg]
    congr 1
    ring
  rw [← hmem, Complex.sin, e1, e2]
  exact div_mem (mul_mem (sub_mem (inv_mem he) he) hI) (ofNat_mem _ 2)

theorem csin_pi_rat_ne_zero {q : ℚ} (hq : ∀ n : ℤ, q ≠ n) : Complex.sin (π * q) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : (q : ℂ) = k := by
    have h2 : (π : ℂ) * q = π * k := by rw [hk]; ring
    exact mul_left_cancel₀ hπ h2
  exact hq k (by exact_mod_cast h1)

theorem ne_intCast_of_pos_of_lt_one {q : ℚ} (h0 : 0 < q) (h1 : q < 1) (n : ℤ) : q ≠ n := by
  intro h
  rw [h] at h0 h1
  have h2 : (0 : ℤ) < n := by exact_mod_cast h0
  have h3 : n < (1 : ℤ) := by exact_mod_cast h1
  omega

/-! ### The Gamma function at shifted arguments -/

theorem ratCast_add_intCast_ne_zero {x : ℚ} (hx : ∀ n : ℤ, x ≠ n) (m : ℤ) :
    (x : ℂ) + (m : ℂ) ≠ 0 := by
  intro h
  have h1 : ((x + m : ℚ) : ℂ) = 0 := by
    push_cast
    exact h
  have h2 : x + m = 0 := by exact_mod_cast h1
  exact hx (-m) (by push_cast; linarith)

theorem exists_gamma_shift {x : ℚ} (hx : ∀ n : ℤ, x ≠ n) (m : ℤ) :
    ∃ q : ℚ, q ≠ 0 ∧ Gamma ((x : ℂ) + m) = q * Gamma (x : ℂ) := by
  refine Int.induction_on m ⟨1, one_ne_zero, by simp⟩ ?_ ?_
  · rintro i ⟨q, hq0, hq⟩
    have hne := ratCast_add_intCast_ne_zero hx i
    have hneq : x + (i : ℤ) ≠ 0 := fun h => hne (by exact_mod_cast congrArg (Rat.cast : ℚ → ℂ) h)
    refine ⟨(x + (i : ℤ)) * q, mul_ne_zero hneq hq0, ?_⟩
    have h1 : (x : ℂ) + ((i + 1 : ℤ) : ℂ) = (x : ℂ) + ((i : ℤ) : ℂ) + 1 := by
      push_cast
      ring
    rw [h1, Complex.Gamma_add_one _ hne, hq]
    push_cast
    ring
  · rintro i ⟨q, hq0, hq⟩
    have hne := ratCast_add_intCast_ne_zero hx (-i - 1)
    have hneq : x + ((-i - 1 : ℤ) : ℚ) ≠ 0 := fun h =>
      hne (by exact_mod_cast congrArg (Rat.cast : ℚ → ℂ) h)
    have h1 := Complex.Gamma_add_one _ hne
    have h2 : (x : ℂ) + ((-i - 1 : ℤ) : ℂ) + 1 = (x : ℂ) + ((-i : ℤ) : ℂ) := by
      push_cast
      ring
    rw [h2, hq] at h1
    refine ⟨q / (x + ((-i - 1 : ℤ) : ℚ)), div_ne_zero hq0 hneq, ?_⟩
    have h3 : ((q / (x + ((-i - 1 : ℤ) : ℚ)) : ℚ) : ℂ)
        = (q : ℂ) / ((x : ℂ) + ((-i - 1 : ℤ) : ℂ)) := by push_cast; rfl
    rw [h3, div_mul_eq_mul_div, h1, mul_div_cancel_left₀ _ hne]

/-! ### The reflection formula -/

theorem dlmfBeta_one_sub {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1) :
    dlmfBeta ((1 - a : ℚ) : ℂ) ((1 - b : ℚ) : ℂ)
      = Complex.sin (π * ((a + b : ℚ) : ℂ))
          / (((1 - a - b : ℚ) : ℂ) * (Complex.sin (π * a) * Complex.sin (π * b)))
        * (π / dlmfBeta a b) := by
  have ha1 : a < 1 := by linarith
  have hb1 : b < 1 := by linarith
  have hA := Complex.Gamma_mul_Gamma_one_sub (a : ℂ)
  have hB := Complex.Gamma_mul_Gamma_one_sub (b : ℂ)
  have hC := Complex.Gamma_mul_Gamma_one_sub ((a + b : ℚ) : ℂ)
  have hsa := csin_pi_rat_ne_zero (ne_intCast_of_pos_of_lt_one ha ha1)
  have hsb := csin_pi_rat_ne_zero (ne_intCast_of_pos_of_lt_one hb hb1)
  have hsab := csin_pi_rat_ne_zero (ne_intCast_of_pos_of_lt_one (add_pos ha hb) hab)
  have hΓa : Gamma (a : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using ha)
  have hΓb : Gamma (b : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using hb)
  have hΓab : Gamma ((a + b : ℚ) : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    rw [Complex.ratCast_re]
    exact_mod_cast add_pos ha hb)
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hc : ((1 - a - b : ℚ) : ℂ) ≠ 0 := by
    have : (1 - a - b : ℚ) ≠ 0 := by linarith
    exact_mod_cast this
  have h1 : Gamma (1 - (a : ℂ)) = π / (Complex.sin (π * a) * Gamma (a : ℂ)) := by
    rw [eq_div_iff (mul_ne_zero hsa hΓa)]
    have := hA
    rw [eq_div_iff hsa] at this
    linear_combination this
  have h2 : Gamma (1 - (b : ℂ)) = π / (Complex.sin (π * b) * Gamma (b : ℂ)) := by
    rw [eq_div_iff (mul_ne_zero hsb hΓb)]
    have := hB
    rw [eq_div_iff hsb] at this
    linear_combination this
  have h3 : Gamma (1 - ((a + b : ℚ) : ℂ))
      = π / (Complex.sin (π * ((a + b : ℚ) : ℂ)) * Gamma ((a + b : ℚ) : ℂ)) := by
    rw [eq_div_iff (mul_ne_zero hsab hΓab)]
    have := hC
    rw [eq_div_iff hsab] at this
    linear_combination this
  have h4 : Gamma (((1 - a : ℚ) : ℂ) + ((1 - b : ℚ) : ℂ))
      = ((1 - a - b : ℚ) : ℂ) * Gamma (1 - ((a + b : ℚ) : ℂ)) := by
    have e : ((1 - a : ℚ) : ℂ) + ((1 - b : ℚ) : ℂ) = (1 - ((a + b : ℚ) : ℂ)) + 1 := by
      push_cast
      ring
    have e' : ((1 - a - b : ℚ) : ℂ) = 1 - ((a + b : ℚ) : ℂ) := by
      push_cast
      ring
    rw [e, e', Complex.Gamma_add_one _ (by rw [← e']; exact hc)]
  have e1 : ((1 - a : ℚ) : ℂ) = 1 - (a : ℂ) := by push_cast; rfl
  have e2 : ((1 - b : ℚ) : ℂ) = 1 - (b : ℂ) := by push_cast; rfl
  have e3 : (a : ℂ) + (b : ℂ) = ((a + b : ℚ) : ℂ) := by push_cast; rfl
  unfold dlmfBeta
  rw [h4, e1, e2, h1, h2, h3, e3]
  field_simp

/-! ### Schneider's theorem -/

/-- **Schneider's theorem, periods of the second kind**: `π/B(a, b)` is transcendental for
rational `a, b > 0` with `a + b < 1`. -/
theorem transcendental_pi_div_beta_of_rat {a b : ℚ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b < 1) : Transcendental ℚ ((π : ℂ) / dlmfBeta (a : ℂ) (b : ℂ)) := by
  obtain ⟨n, hn, k, h1, h2⟩ := exists_idx_of_rat ha hb hab
  rw [← h1, ← h2, ← Bc_eq_dlmfBeta]
  exact transcendental_pi_div_Bc k

/-- **Schneider's theorem on the Beta function**: `B(a, b) = Γ(a)Γ(b)/Γ(a + b)` is
transcendental for rational `a`, `b` such that none of `a`, `b`, `a + b` is an integer. -/
theorem transcendental_beta {a b : ℚ} (ha : ∀ n : ℤ, a ≠ n) (hb : ∀ n : ℤ, b ≠ n)
    (hab : ∀ n : ℤ, a + b ≠ n) : Transcendental ℚ (dlmfBeta (a : ℂ) (b : ℂ)) := by
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℚ, a₀ = Int.fract a := ⟨_, rfl⟩
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℚ, b₀ = Int.fract b := ⟨_, rfl⟩
  have ha0 : 0 < a₀ := ha₀ ▸ Int.fract_pos.mpr (ha ⌊a⌋)
  have hb0 : 0 < b₀ := hb₀ ▸ Int.fract_pos.mpr (hb ⌊b⌋)
  have ha1 : a₀ < 1 := ha₀ ▸ Int.fract_lt_one a
  have hb1 : b₀ < 1 := hb₀ ▸ Int.fract_lt_one b
  have haq : a = a₀ + (⌊a⌋ : ℚ) := by rw [ha₀, Int.fract_add_floor]
  have hbq : b = b₀ + (⌊b⌋ : ℚ) := by rw [hb₀, Int.fract_add_floor]
  obtain ⟨fa, hfa⟩ : ∃ fa : ℤ, fa = ⌊a⌋ := ⟨_, rfl⟩
  obtain ⟨fb, hfb⟩ : ∃ fb : ℤ, fb = ⌊b⌋ := ⟨_, rfl⟩
  rw [← hfa] at haq
  rw [← hfb] at hbq
  have hab₀n : ∀ n : ℤ, a₀ + b₀ ≠ n := fun n h =>
    hab (n + fa + fb) (by
      push_cast
      linarith)
  obtain ⟨qa, hqa0, hqa⟩ := exists_gamma_shift (ne_intCast_of_pos_of_lt_one ha0 ha1) fa
  obtain ⟨qb, hqb0, hqb⟩ := exists_gamma_shift (ne_intCast_of_pos_of_lt_one hb0 hb1) fb
  obtain ⟨qab, hqab0, hqab⟩ := exists_gamma_shift hab₀n (fa + fb)
  have hΓ : Gamma ((a₀ + b₀ : ℚ) : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    rw [Complex.ratCast_re]
    exact_mod_cast add_pos ha0 hb0)
  have hqabc : (qab : ℂ) ≠ 0 := by exact_mod_cast hqab0
  have hbeta : dlmfBeta (a : ℂ) (b : ℂ)
      = ((qa * qb / qab : ℚ) : ℂ) * dlmfBeta (a₀ : ℂ) (b₀ : ℂ) := by
    have e1 : (a : ℂ) = (a₀ : ℂ) + ((fa : ℤ) : ℂ) := by
      conv_lhs => rw [haq]
      push_cast
      rfl
    have e2 : (b : ℂ) = (b₀ : ℂ) + ((fb : ℤ) : ℂ) := by
      conv_lhs => rw [hbq]
      push_cast
      rfl
    have e3 : (a : ℂ) + (b : ℂ) = ((a₀ + b₀ : ℚ) : ℂ) + ((fa + fb : ℤ) : ℂ) := by
      rw [e1, e2]
      push_cast
      ring
    have e4 : (a₀ : ℂ) + (b₀ : ℂ) = ((a₀ + b₀ : ℚ) : ℂ) := by push_cast; rfl
    unfold dlmfBeta
    rw [e3, hqab, e1, e2, hqa, hqb, e4]
    push_cast
    field_simp
  rw [hbeta]
  have hq0 : ((qa * qb / qab : ℚ) : ℂ) ≠ 0 := by
    have : qa * qb / qab ≠ 0 := div_ne_zero (mul_ne_zero hqa0 hqb0) hqab0
    exact_mod_cast this
  refine transcendental_mul_of_isAlgebraic (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) _) hq0 ?_
  rcases lt_or_gt_of_ne (fun h => hab₀n 1 (by rw [h]; norm_num) : a₀ + b₀ ≠ 1) with h | h
  · exact transcendental_beta_of_rat ha0 hb0 h
  · have ha' : 0 < 1 - a₀ := by linarith
    have hb' : 0 < 1 - b₀ := by linarith
    have hab' : (1 - a₀) + (1 - b₀) < 1 := by linarith
    have href := dlmfBeta_one_sub ha' hb' hab'
    have e1 : (1 - (1 - a₀) : ℚ) = a₀ := by ring
    have e2 : (1 - (1 - b₀) : ℚ) = b₀ := by ring
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℚ, c₀ = 1 - (1 - a₀) - (1 - b₀) := ⟨_, rfl⟩
    rw [← hc₀, e1, e2] at href
    rw [href]
    have hs1 := csin_pi_rat_ne_zero (ne_intCast_of_pos_of_lt_one ha' (by linarith))
    have hs2 := csin_pi_rat_ne_zero (ne_intCast_of_pos_of_lt_one hb' (by linarith))
    have hs3 := csin_pi_rat_ne_zero
      (ne_intCast_of_pos_of_lt_one (add_pos ha' hb') hab')
    have hc : (c₀ : ℂ) ≠ 0 := by
      have : c₀ ≠ 0 := by rw [hc₀]; linarith
      exact_mod_cast this
    refine transcendental_mul_of_isAlgebraic ?_ ?_
      (transcendental_pi_div_beta_of_rat ha' hb' hab')
    · have hmem : ∀ {x : ℂ}, x ∈ algebraicClosure ℚ ℂ ↔ IsAlgebraic ℚ x :=
        mem_algebraicClosure_iff
      rw [← hmem]
      exact div_mem (hmem.mpr (isAlgebraic_csin_pi_rat _))
        (mul_mem (hmem.mpr (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) c₀))
          (mul_mem (hmem.mpr (isAlgebraic_csin_pi_rat _)) (hmem.mpr (isAlgebraic_csin_pi_rat _))))
    · exact div_ne_zero hs3 (mul_ne_zero hc (mul_ne_zero hs1 hs2))

/-- Schneider's theorem for Euler's integral `∫₀¹ t^{a−1}(1 − t)^{b−1} dt`. -/
theorem transcendental_betaIntegral {a b : ℚ} (ha : 0 < a) (hb : 0 < b)
    (han : ∀ n : ℤ, a ≠ n) (hbn : ∀ n : ℤ, b ≠ n) (habn : ∀ n : ℤ, a + b ≠ n) :
    Transcendental ℚ (Complex.betaIntegral (a : ℂ) (b : ℂ)) := by
  have h := transcendental_beta han hbn habn
  rwa [(dlmf_5_12_1 (a := (a : ℂ)) (b := (b : ℂ)) (by simpa using ha) (by simpa using hb)).1]
    at h

/-! ### The real Beta function -/

theorem ne_intCast_of_den_ne_one {q : ℚ} (h : q.den ≠ 1) (n : ℤ) : q ≠ n := fun hq =>
  h (by rw [hq]; exact Rat.den_intCast n)

/-- **Schneider's theorem for the real Gamma function**: `Γ(a)Γ(b)/Γ(a + b)` is irrational
(indeed transcendental) for rational `a`, `b` such that none of `a`, `b`, `a + b` is an
integer. -/
theorem irrational_beta_of_den_ne_one {a b : ℚ} (ha : a.den ≠ 1) (hb : b.den ≠ 1)
    (hab : (a + b).den ≠ 1) :
    Irrational (Real.Gamma (a : ℝ) * Real.Gamma (b : ℝ) / Real.Gamma ((a : ℝ) + b)) := by
  have h := transcendental_beta (ne_intCast_of_den_ne_one ha) (ne_intCast_of_den_ne_one hb)
    (ne_intCast_of_den_ne_one hab)
  have e : dlmfBeta (a : ℂ) (b : ℂ)
      = ((Real.Gamma (a : ℝ) * Real.Gamma (b : ℝ) / Real.Gamma ((a : ℝ) + b) : ℝ) : ℂ) := by
    unfold dlmfBeta
    have e1 : (a : ℂ) = ((a : ℝ) : ℂ) := by push_cast; rfl
    have e2 : (b : ℂ) = ((b : ℝ) : ℂ) := by push_cast; rfl
    have e3 : (a : ℂ) + (b : ℂ) = (((a : ℝ) + b : ℝ) : ℂ) := by push_cast; rfl
    rw [e3, e1, e2, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    push_cast
    rfl
  rw [e] at h
  rintro ⟨q, hq⟩
  apply h
  rw [← hq]
  exact isAlgebraic_algebraMap (R := ℚ) (A := ℂ) q

end Azurite.Fermat
