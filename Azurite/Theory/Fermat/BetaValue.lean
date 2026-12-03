/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter5.Section12
public import Azurite.Theory.Fermat.Assembly

@[expose] public section

/-!
# Schneider's theorem: `B(a, b)` is transcendental for `a + b < 1`

`docs/schneider_beta_plan.md`, F7.7.

* `Bc_eq_dlmfBeta`: the constant `Bc k` of the Fermat curve is `B(r/N, s/N)` (DLMF 5.12.2).
* **`transcendental_beta_of_rat`**: for rational `a, b > 0` with `a + b < 1` the number
  `B(a, b) = Γ(a)Γ(b)/Γ(a + b)` is transcendental (Schneider 1941, periods of the first kind).
-/

namespace Azurite.Fermat

open Complex Set MeasureTheory Azurite.DLMF
open scoped Real

variable {N : ℕ} [NeZero N]

theorem Bc_eq_dlmfBeta (k : Idx N) : ((Bc k : ℝ) : ℂ) = dlmfBeta (ea k) (eb k) := by
  have hπ := Real.pi_pos
  have ha : 0 < ((ea k : ℝ) : ℂ).re := by simpa using ea_pos k
  have hb : 0 < ((eb k : ℝ) : ℂ).re := by simpa using eb_pos k
  have h512 := dlmf_5_12_2 ha hb
  have hBne : dlmfBeta (ea k) (eb k) ≠ 0 := by
    unfold dlmfBeta
    exact div_ne_zero (mul_ne_zero (Gamma_ne_zero_of_re_pos ha) (Gamma_ne_zero_of_re_pos hb))
      (Gamma_ne_zero_of_re_pos (by rw [add_re]; exact add_pos ha hb))
  have hint : IntervalIntegrable (fun θ : ℝ => (Real.sin θ : ℂ) ^ (2 * (ea k : ℂ) - 1)
      * (Real.cos θ : ℂ) ^ (2 * (eb k : ℂ) - 1)) volume 0 (π / 2) :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero (by
      rw [h512]
      exact mul_ne_zero (by norm_num) hBne)
  have hsF : (fun θ : ℝ => sF (eα k) (eβ k) θ) = fun θ : ℝ =>
      2 * ((Real.sin θ : ℂ) ^ (2 * (ea k : ℂ) - 1) * (Real.cos θ : ℂ) ^ (2 * (eb k : ℂ) - 1)) := by
    funext θ
    simp only [sF, eα, eβ]
    push_cast
    ring
  have hcont : ContinuousOn (fun t : ℝ => uF (eα k) (eβ k) t) (Icc 0 (π / 2)) :=
    (continuousOn_uF κN_nonneg κN_lt_one (neg_κN_le_eα k) (neg_κN_le_eβ k) (eα_le_one k)
      (eβ_le_one k)).comp Complex.continuous_ofReal.continuousOn fun t ht =>
        ⟨by simpa using ht.1, by simpa using ht.2⟩
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) (π / 2),
      HasDerivAt (fun t : ℝ => uF (eα k) (eβ k) t) (sF (eα k) (eβ k) t) t := fun t ht =>
    (hasDerivAt_uF (eα k) (eβ k)
      (mem_Sdom_of_mem_oS ⟨by simpa using ht.1, by simpa using ht.2⟩)).comp_ofReal
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by linarith : (0 : ℝ) ≤ π / 2) hcont hderiv (by
      rw [hsF]
      exact hint.const_mul 2)
  have h1 : uF (eα k) (eβ k) ((π / 2 : ℝ) : ℂ) = Bc k := by
    have := (consts_spec k).2.1
    rwa [show vl (π / 2) 0 = ((π / 2 : ℝ) : ℂ) by simp [vl]] at this
  rw [hsF, intervalIntegral.integral_const_mul, h512] at hftc
  simp only [h1, ofReal_zero, uF_zero, sub_zero] at hftc
  rw [← hftc]
  ring

/-- `B(r/N, s/N)` is transcendental, for an index of a differential of the first kind. -/
theorem transcendental_dlmfBeta_idx (k : Idx N) :
    Transcendental ℚ (dlmfBeta (ea k) (eb k)) := by
  rw [← Bc_eq_dlmfBeta]
  exact transcendental_Bc k

omit [NeZero N] in
/-- Positive rationals with sum less than `1` are the exponents of a differential of the first
kind on some Fermat curve. -/
theorem exists_idx_of_rat {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1) :
    ∃ (n : ℕ) (_ : NeZero n) (k : Idx n),
      ((ea k : ℝ) : ℂ) = (a : ℂ) ∧ ((eb k : ℝ) : ℂ) = (b : ℂ) := by
  obtain ⟨p, hp⟩ : ∃ p : ℕ, a.num = p :=
    ⟨a.num.toNat, (Int.toNat_of_nonneg (Rat.num_pos.mpr ha).le).symm⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, b.num = q :=
    ⟨b.num.toNat, (Int.toNat_of_nonneg (Rat.num_pos.mpr hb).le).symm⟩
  have hp0 : 0 < p := by
    have := Rat.num_pos.mpr ha
    rw [hp] at this
    exact_mod_cast this
  have hq0 : 0 < q := by
    have := Rat.num_pos.mpr hb
    rw [hq] at this
    exact_mod_cast this
  obtain ⟨da, hda⟩ : ∃ da : ℕ, a.den = da := ⟨_, rfl⟩
  obtain ⟨db, hdb⟩ : ∃ db : ℕ, b.den = db := ⟨_, rfl⟩
  have hda0 : 0 < da := hda ▸ a.den_pos
  have hdb0 : 0 < db := hdb ▸ b.den_pos
  have hdaq : (0 : ℚ) < da := by exact_mod_cast hda0
  have hdbq : (0 : ℚ) < db := by exact_mod_cast hdb0
  have hA : a = (p : ℚ) / da := by
    have := Rat.num_div_den a
    rw [hp, hda, Int.cast_natCast] at this
    exact this.symm
  have hB : b = (q : ℚ) / db := by
    have := Rat.num_div_den b
    rw [hq, hdb, Int.cast_natCast] at this
    exact this.symm
  have hA' : a = ((p * db : ℕ) : ℚ) / ((da * db : ℕ) : ℚ) := by
    rw [hA]
    push_cast
    field_simp
  have hB' : b = ((q * da : ℕ) : ℚ) / ((da * db : ℕ) : ℚ) := by
    rw [hB]
    push_cast
    field_simp
  have hlt : p * db + q * da < da * db := by
    have h1 : a + b = ((p * db + q * da : ℕ) : ℚ) / ((da * db : ℕ) : ℚ) := by
      rw [hA', hB']
      push_cast
      ring
    rw [h1, div_lt_one (by positivity)] at hab
    exact_mod_cast hab
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = p * db := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = q * da := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = da * db := ⟨_, rfl⟩
  rw [← hr, ← ht, ← hn] at hlt
  rw [← hr, ← hn] at hA'
  rw [← ht, ← hn] at hB'
  have hr0 : 0 < r := hr ▸ Nat.mul_pos hp0 hdb0
  have ht0 : 0 < t := ht ▸ Nat.mul_pos hq0 hda0
  have hne : NeZero n := ⟨by omega⟩
  have hr' : ((r : ZMod n)).val = r := ZMod.val_natCast_of_lt (by omega)
  have ht' : ((t : ZMod n)).val = t := ZMod.val_natCast_of_lt (by omega)
  obtain ⟨k, hk⟩ : ∃ k : Idx n, k.1 = ((r : ZMod n), (t : ZMod n)) :=
    ⟨⟨((r : ZMod n), (t : ZMod n)), by simp only [hr', ht']; exact ⟨hr0, ht0, hlt⟩⟩, rfl⟩
  refine ⟨n, hne, k, ?_, ?_⟩
  · rw [hA']
    simp only [ea, hk, hr']
    push_cast
    rfl
  · rw [hB']
    simp only [eb, hk, ht']
    push_cast
    rfl

/-- **Schneider's theorem, periods of the first kind**: `B(a, b)` is transcendental for
rational `a, b > 0` with `a + b < 1`. -/
theorem transcendental_beta_of_rat {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1) :
    Transcendental ℚ (dlmfBeta (a : ℂ) (b : ℂ)) := by
  obtain ⟨n, hn, k, h1, h2⟩ := exists_idx_of_rat ha hb hab
  rw [← h1, ← h2]
  exact transcendental_dlmfBeta_idx k

end Azurite.Fermat
