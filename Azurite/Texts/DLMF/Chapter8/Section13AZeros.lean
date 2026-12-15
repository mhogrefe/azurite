/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section13Zeros

@[expose] public section

/-!
# DLMF §8.13(iii): `a`-zeros of `γ*(a, x)`, `x ≤ 0`

For `x < 0`, `γ*(a, x) = gG(a, x)/Γ(a)` with `gG(a, x) = ∑ yᵏ/(k!(a + k))`, `y = −x > 0`, a sum
of simple poles with positive residues. On `(−m − 1, −m)` it is strictly decreasing, from `+∞`
(the pole at `−m − 1`) to `−∞` (the pole at `−m`).

* `gStar_param_zero_neg`: exactly one `a`-zero in each `(−m − 1, −m)`;
  `gStar_param_zero_neg_mem`: no others.
* **`dlmf_8_13_iii_a`**: two zeros in each `(−2n, 2 − 2n)` when `x < 0` (one in each half).
* **`dlmf_8_13_iii_c`**: for `x = 0` the zeros are `a = −1, −2, …`.
* `gStar_param_zero_pos_mem`: for `x > 0` the zeros lie in the intervals `(−2n, 1 − 2n)` of
  §8.13(iii)(b).
-/

open Complex Finset Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Continuity in `a` and the poles -/

/-- `gG(·, x)` is continuous on `[a₁, a₂] ⊂ (−m − 1, −m)`. -/
theorem continuousOn_gG_param {m : ℕ} {a₁ a₂ : ℝ} (h1 : -((m : ℝ) + 1) < a₁) (h2 : a₂ < -(m : ℝ))
    (x : ℝ) : ContinuousOn (fun a => gG a x) (Icc a₁ a₂) := by
  set d := min (a₁ + m + 1) (-m - a₂) with hd
  have hd0 : 0 < d := lt_min (by linarith) (by linarith)
  have hdist : ∀ a ∈ Icc a₁ a₂, ∀ k : ℕ, d ≤ |a + k| := by
    intro a ha k
    rcases le_or_gt k m with hk | hk
    · have : (k : ℝ) ≤ m := by exact_mod_cast hk
      rw [abs_of_neg (by linarith [ha.2])]
      exact (min_le_right _ _).trans (by linarith [ha.2])
    · have : (m : ℝ) + 1 ≤ k := by exact_mod_cast hk
      rw [abs_of_pos (by linarith [ha.1])]
      exact (min_le_left _ _).trans (by linarith [ha.1])
  refine continuousOn_tsum (u := fun k : ℕ => |x| ^ k / k ! * d⁻¹) (fun k => ?_)
    ((Real.summable_pow_div_factorial |x|).mul_right _) (fun k a ha => ?_)
  · refine ContinuousOn.div continuousOn_const (by fun_prop) fun a ha => ?_
    have := hdist a ha k
    have : a + k ≠ 0 := fun h => by rw [h, abs_zero] at this; linarith
    positivity
  · have hk := hdist a ha k
    have hak : 0 < |a + k| := lt_of_lt_of_le hd0 hk
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, Nat.abs_cast, div_mul_eq_div_div,
      div_eq_mul_inv (|x| ^ k / k !)]
    gcongr

/-- `gG = t_m + t_{m+1} + (the rest)`, with `|rest| ≤ e^{|x|}` on `(−m − 1, −m)`. -/
theorem gG_split {m : ℕ} {a : ℝ} (h1 : -((m : ℝ) + 1) < a) (h2 : a < -(m : ℝ)) (x : ℝ) :
    |gG a x - (-x) ^ m / ((m ! : ℝ) * (a + m)) -
      (-x) ^ (m + 1) / (((m + 1) ! : ℝ) * (a + ((m + 1 : ℕ) : ℝ)))| ≤ Real.exp |x| := by
  set t : ℕ → ℝ := fun k => (-x) ^ k / ((k ! : ℝ) * (a + k)) with ht
  set r : ℕ → ℝ := fun k => if k = m ∨ k = m + 1 then 0 else t k with hr
  have hfar : ∀ k : ℕ, ¬ (k = m ∨ k = m + 1) → 1 ≤ |a + k| := by
    intro k hk
    push Not at hk
    rcases lt_or_gt_of_ne hk.1 with hlt | hgt
    · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : (m : ℝ) + 2 ≤ k := by
        have : m + 2 ≤ k := by omega
        exact_mod_cast this
      rw [abs_of_pos (by linarith)]; linarith
  have hrb : ∀ k : ℕ, ‖r k‖ ≤ |x| ^ k / k ! := by
    intro k
    rw [hr]
    simp only
    split_ifs with hk
    · simp; positivity
    · rw [ht, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, Nat.abs_cast]
      have := hfar k hk
      rw [div_mul_eq_div_div]
      exact div_le_self (by positivity) this
  have hrs : Summable r := Summable.of_norm_bounded (Real.summable_pow_div_factorial |x|) hrb
  have hdec : ∀ k, t k = r k + (if k = m then t m else 0) + (if k = m + 1 then t (m + 1) else 0) := by
    intro k
    rw [hr]
    simp only
    by_cases h1 : k = m
    · subst h1; simp
    · by_cases h2 : k = m + 1
      · subst h2; simp
      · simp [h1, h2]
  have hsum : gG a x = ∑' k, r k + t m + t (m + 1) := by
    rw [gG]
    change ∑' k, t k = _
    rw [tsum_congr hdec, Summable.tsum_add (hrs.add (summable_of_ne_finset_zero (s := {m})
        (fun k hk => by simp at hk; simp [hk])))
        (summable_of_ne_finset_zero (s := {m + 1}) (fun k hk => by simp at hk; simp [hk])),
      Summable.tsum_add hrs (summable_of_ne_finset_zero (s := {m}) (fun k hk => by
        simp at hk; simp [hk])), tsum_ite_eq, tsum_ite_eq]
  rw [hsum]
  have hval : ∑' k, r k + t m + t (m + 1) - (-x) ^ m / ((m ! : ℝ) * (a + m)) -
      (-x) ^ (m + 1) / (((m + 1) ! : ℝ) * (a + ((m + 1 : ℕ) : ℝ))) = ∑' k, r k := by
    rw [ht]; ring
  rw [hval, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (hrs.norm)).trans ?_
  refine (hrs.norm.tsum_le_tsum hrb (Real.summable_pow_div_factorial |x|)).trans (le_of_eq ?_)
  have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) |x|
  rw [← Real.exp_eq_exp_ℝ] at this
  exact this.tsum_eq

/-! ### `x < 0` -/

/-- **One `a`-zero in each `(−m − 1, −m)`** for `x < 0`. -/
theorem gStar_param_zero_neg {x : ℝ} (hx : x < 0) (m : ℕ) :
    ∃! a, a ∈ Ioo (-((m : ℝ) + 1)) (-(m : ℝ)) ∧ gStar a x = 0 := by
  set y := -x with hy
  have hy0 : 0 < y := by linarith
  have hxy : |x| = y := by rw [hy, abs_of_neg hx]
  set E := Real.exp y with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hmf : (0 : ℝ) < m ! := by positivity
  have hmf1 : (0 : ℝ) < (m + 1) ! := by positivity
  have hym : 0 < y ^ m := by positivity
  have hym1 : 0 < y ^ (m + 1) := by positivity
  -- the point near `−m − 1`
  set ε₁ := min (1 / 3) (y ^ (m + 1) / ((m + 1) ! * (2 * y ^ m / m ! + E + 1))) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min (by norm_num) (by positivity)
  have hε₁3 : ε₁ ≤ 1 / 3 := min_le_left _ _
  set a₁ := -((m : ℝ) + 1) + ε₁ with ha₁
  -- the point near `−m`
  set ε₂ := min (1 / 3) (y ^ m / (m ! * (2 * y ^ (m + 1) / (m + 1) ! + E + 1))) with hε₂
  have hε₂0 : 0 < ε₂ := lt_min (by norm_num) (by positivity)
  have hε₂3 : ε₂ ≤ 1 / 3 := min_le_left _ _
  set a₂ := -(m : ℝ) - ε₂ with ha₂
  have hl₁ : -((m : ℝ) + 1) < a₁ := by linarith
  have hr₂ : a₂ < -(m : ℝ) := by linarith
  have h12 : a₁ ≤ a₂ := by linarith
  -- the signs
  have hpos : 0 < gG a₁ x := by
    have hs := gG_split hl₁ (by linarith : a₁ < -(m : ℝ)) x
    rw [hxy] at hs
    have e1 : a₁ + m = ε₁ - 1 := by rw [ha₁]; ring
    have e2 : a₁ + ((m + 1 : ℕ) : ℝ) = ε₁ := by rw [ha₁]; push_cast; ring
    rw [e1, e2, ← hy] at hs
    have hb1 : -(2 * y ^ m / m !) ≤ y ^ m / ((m ! : ℝ) * (ε₁ - 1)) := by
      rw [div_mul_eq_div_div, le_div_iff_of_neg (by linarith), mul_div_assoc]
      have hc : 0 ≤ y ^ m / m ! := by positivity
      nlinarith [mul_nonneg hc (by linarith : (0 : ℝ) ≤ 1 - 2 * ε₁)]
    have hb2 : 2 * y ^ m / m ! + E + 1 ≤ y ^ (m + 1) / ((m + 1) ! * ε₁) := by
      rw [le_div_iff₀ (by positivity)]
      have h3 : ε₁ ≤ y ^ (m + 1) / ((m + 1) ! * (2 * y ^ m / m ! + E + 1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h3
      linarith
    have := (abs_le.mp hs).1
    linarith
  have hneg : gG a₂ x < 0 := by
    have hs := gG_split (by linarith : -((m : ℝ) + 1) < a₂) hr₂ x
    rw [hxy] at hs
    have e1 : a₂ + m = -ε₂ := by rw [ha₂]; ring
    have e2 : a₂ + ((m + 1 : ℕ) : ℝ) = 1 - ε₂ := by rw [ha₂]; push_cast; ring
    rw [e1, e2, ← hy] at hs
    have hb1 : y ^ (m + 1) / ((m + 1 : ℕ) ! * (1 - ε₂)) ≤ 2 * y ^ (m + 1) / (m + 1) ! := by
      rw [div_le_div_iff₀ (mul_pos (by positivity) (by linarith)) (by positivity)]
      have : 0 ≤ y ^ (m + 1) * (m + 1 : ℕ) ! := by positivity
      nlinarith
    have hb2 : 2 * y ^ (m + 1) / (m + 1) ! + E + 1 ≤ y ^ m / (m ! * ε₂) := by
      rw [le_div_iff₀ (by positivity)]
      have h3 : ε₂ ≤ y ^ m / (m ! * (2 * y ^ (m + 1) / (m + 1) ! + E + 1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h3
      linarith
    have e3 : y ^ m / ((m ! : ℝ) * -ε₂) = -(y ^ m / (m ! * ε₂)) := by
      rw [mul_neg, div_neg]
    rw [e3] at hs
    have := (abs_le.mp hs).2
    linarith
  -- existence and uniqueness
  have hna : ∀ a ∈ Ioo (-((m : ℝ) + 1)) (-(m : ℝ)), ∀ n : ℕ, a ≠ -n := fun a ha =>
    ne_neg_nat_of_mem ha.1 ha.2
  have hiff : ∀ a ∈ Ioo (-((m : ℝ) + 1)) (-(m : ℝ)), gStar a x = 0 ↔ gG a x = 0 := by
    intro a ha
    rw [gStar_eq_rG_mul_gG (hna a ha)]
    exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (rG_ne_zero_of (hna a ha)),
      fun h => by rw [h, mul_zero]⟩
  obtain ⟨a, ha, ha0⟩ := intermediate_value_Icc' h12
    (continuousOn_gG_param hl₁ hr₂ x) ⟨hneg.le, hpos.le⟩
  have hmem : a ∈ Ioo (-((m : ℝ) + 1)) (-(m : ℝ)) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  refine ⟨a, ⟨hmem, (hiff a hmem).mpr ha0⟩, fun b ⟨hb, hb0⟩ => ?_⟩
  have hb0' := (hiff b hb).mp hb0
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := gG_strictAnti_param hx hb.1 hlt hmem.2
    linarith
  · have := gG_strictAnti_param hx hmem.1 hgt hb.2
    linarith

/-- For `x ≠ 0` the `a`-zeros are not integers and not positive. -/
theorem gStar_param_zero_mem {x a : ℝ} (hx : x ≠ 0) (hz : gStar a x = 0) :
    ∃ m : ℕ, a ∈ Ioo (-((m : ℝ) + 1)) (-(m : ℝ)) := by
  have ha0 : a < 0 := by
    by_contra h
    push Not at h
    exact (dlmf_8_13_i_nonneg h x).ne' hz
  set m := ⌊-a⌋₊ with hm
  have h1 : (m : ℝ) ≤ -a := Nat.floor_le (by linarith)
  have h2 : -a < m + 1 := Nat.lt_floor_add_one (-a)
  refine ⟨m, by linarith, ?_⟩
  rcases h1.eq_or_lt with h | h
  · exfalso
    have : a = -m := by linarith
    rw [this, gStar_neg_nat] at hz
    exact pow_ne_zero m hx hz
  · linarith

/-- **DLMF §8.13(iii)(a)**: for `x < 0`, `γ*(a, x)` has two zeros in each interval
`−2n < a < 2 − 2n` (`n ≥ 1`), one in each half. -/
theorem dlmf_8_13_iii_a {x : ℝ} (hx : x < 0) {n : ℕ} (hn : 1 ≤ n) :
    ∃ a₁ a₂ : ℝ, -2 * (n : ℝ) < a₁ ∧ a₁ < 1 - 2 * (n : ℝ) ∧ 1 - 2 * (n : ℝ) < a₂ ∧
      a₂ < 2 - 2 * (n : ℝ) ∧ gStar a₁ x = 0 ∧ gStar a₂ x = 0 ∧
      ∀ a, -2 * (n : ℝ) < a → a < 2 - 2 * (n : ℝ) → gStar a x = 0 → a = a₁ ∨ a = a₂ := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  obtain ⟨a₁, ⟨h1, hz1⟩, hu1⟩ := gStar_param_zero_neg hx (2 * j + 1)
  obtain ⟨a₂, ⟨h2, hz2⟩, hu2⟩ := gStar_param_zero_neg hx (2 * j)
  push_cast at h1 h2
  refine ⟨a₁, a₂, by push_cast; linarith [h1.1], by push_cast; linarith [h1.2],
    by push_cast; linarith [h2.1], by push_cast; linarith [h2.2], hz1, hz2,
    fun a ha1 ha2 hz => ?_⟩
  obtain ⟨m, hm⟩ := gStar_param_zero_mem hx.ne hz
  push_cast at ha1 ha2
  have hm1 : (m : ℝ) < 2 * j + 2 := by linarith [hm.1, hm.2]
  have hm2 : 2 * (j : ℝ) - 1 < m := by linarith [hm.1, hm.2]
  have hm1' : m < 2 * j + 2 := by exact_mod_cast hm1
  have hm2' : 2 * j < m + 1 := by
    have : (2 * j : ℝ) < m + 1 := by linarith
    exact_mod_cast this
  rcases (show m = 2 * j + 1 ∨ m = 2 * j by omega) with rfl | rfl
  · left
    exact hu1 a ⟨⟨by push_cast at hm ⊢; linarith [hm.1], by push_cast at hm ⊢; linarith [hm.2]⟩,
      hz⟩
  · right
    exact hu2 a ⟨⟨by push_cast at hm ⊢; linarith [hm.1], by push_cast at hm ⊢; linarith [hm.2]⟩,
      hz⟩

/-! ### `x = 0` and `x > 0` -/

/-- **DLMF §8.13(iii)(c)**: for `x = 0` the zeros of `γ*(a, 0) = 1/Γ(a + 1)` are
`a = −1, −2, …`. -/
theorem dlmf_8_13_iii_c (a : ℝ) : gStar a 0 = 0 ↔ ∃ n : ℕ, 1 ≤ n ∧ a = -n := by
  rw [gStar_zero_right, rG, inv_eq_zero, Real.Gamma_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m + 1, by omega, by push_cast; linarith⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n - 1, by rw [Nat.cast_sub hn]; push_cast; ring⟩

/-- For `x > 0` the `a`-zeros lie in the intervals `−2n < a < 1 − 2n` of §8.13(iii)(b). -/
theorem gStar_param_zero_pos_mem {x a : ℝ} (hx : 0 < x) (hz : gStar a x = 0) :
    ∃ n : ℕ, 1 ≤ n ∧ -2 * (n : ℝ) < a ∧ a < 1 - 2 * (n : ℝ) := by
  obtain ⟨m, hm⟩ := gStar_param_zero_mem hx.ne' hz
  rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · -- `a ∈ (1 − 2n, 2 − 2n)` with `n = j + 1`: no positive zeros
    exfalso
    obtain ⟨xm, hxm, hset⟩ := dlmf_8_13_i_a (n := j + 1) (by omega) (a := a)
      (by push_cast at hm ⊢; linarith [hm.1]) (by push_cast at hm ⊢; linarith [hm.2])
    have := (hset x).mp hz
    linarith
  · exact ⟨j + 1, by omega, by push_cast at hm ⊢; linarith [hm.1],
      by push_cast at hm ⊢; linarith [hm.2]⟩

end Azurite.DLMF
