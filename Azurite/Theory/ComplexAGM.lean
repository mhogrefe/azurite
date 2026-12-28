/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.BrentZimmermann.Chapter4.AGM
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# The complex arithmetic–geometric mean

`cagm a b` is the limit of the iteration `(a, b) ↦ ((a + b)/2, r)`, where `r = agmRoot a b` is the "right choice" of the square root of `ab`:
the one that is closer to the arithmetic mean.  If both are equally close, which happens if and only if `b/a` is a negative real number, it is
the one for which `r/((a + b)/2)` has a positive imaginary part.  So `agmRoot` is determined by `agmRoot_sq`, `agmRoot_right` and
`agmRoot_tie` (`agmRoot_unique`).  This is the principal value `a √(b/a)`, or its negative if `b/a < −1`.

* `norm_agmRoot_sub_le`: `|a₁ − b₁| ≤ |a − b|/2` for one step, since `|a₁ − b₁||a₁ + b₁| = |a − b|²/4`.  So the iteration converges, and
  **`norm_cagm_sub_le`**: `|AGM(a, b) − aₙ| ≤ |aₙ − bₙ|`.
* `cagm_step`, `cagm_comm`, `cagm_mul` (homogeneity), `cagm_conj` (off the cut), `cagm_self`, `cagm_ofReal` (the real AGM).
* `cagm_eq_zero`: `AGM(a, b) = 0` if `a = 0`, `b = 0` or `b = −a`.
* `cagm_im_of_conj`, `cagm_re_of_neg_conj`: `AGM(a, ā)` is real, and `AGM(a, −ā)` is imaginary.
-/

namespace Azurite

open Complex Filter Topology
open scoped ComplexConjugate

/-! ### The principal square root -/

/-- `√z`, the principal value. -/
noncomputable def rootC (z : ℂ) : ℂ := z ^ (1 / 2 : ℂ)

theorem rootC_zero : rootC 0 = 0 := by unfold rootC; rw [zero_cpow (by norm_num)]

theorem rootC_sq (z : ℂ) : rootC z ^ 2 = z := by
  unfold rootC
  rw [← cpow_nat_mul]; norm_num

theorem rootC_eq {z : ℂ} (hz : z ≠ 0) :
    (rootC z).re = Real.exp (Real.log ‖z‖ / 2) * Real.cos (arg z / 2) ∧ (rootC z).im = Real.exp (Real.log ‖z‖ / 2) * Real.sin (arg z / 2) := by
  have h : log z * (1 / 2) = ⟨Real.log ‖z‖ / 2, arg z / 2⟩ := by
    apply Complex.ext <;> simp [log_re, log_im] <;> ring
  unfold rootC
  rw [cpow_def_of_ne_zero hz, h, exp_re, exp_im]
  exact ⟨rfl, rfl⟩

theorem rootC_re_nonneg (z : ℂ) : 0 ≤ (rootC z).re := by
  by_cases hz : z = 0
  · rw [hz, rootC_zero, zero_re]
  · rw [(rootC_eq hz).1]
    have h1 := neg_pi_lt_arg z
    have h2 := arg_le_pi z
    exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)

/-- `√z` is on the imaginary axis for `z ≤ 0` only. -/
theorem rootC_re_eq_zero {z : ℂ} : (rootC z).re = 0 ↔ z.im = 0 ∧ z.re ≤ 0 := by
  have h := rootC_sq z
  have h1 := congrArg re h
  have h2 := congrArg im h
  simp only [_root_.sq, mul_re, mul_im] at h1 h2
  constructor
  · intro h0
    rw [h0] at h1 h2
    exact ⟨by linarith, by nlinarith [mul_self_nonneg (rootC z).im]⟩
  · rintro ⟨h3, h4⟩
    rw [h3] at h2
    have h5 : (rootC z).re * (rootC z).im = 0 := by linarith
    rcases mul_eq_zero.mp h5 with h6 | h6
    · exact h6
    · rw [h6] at h1
      exact mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg (rootC z).re])

theorem rootC_im_pos {z : ℂ} (hz : z ≠ 0) (h : 0 < z.im ∨ z.im = 0 ∧ z.re < 0) : 0 < (rootC z).im := by
  rw [(rootC_eq hz).2]
  refine mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
  · have : 0 < arg z := by
      rcases h with h | ⟨h1, h2⟩
      · exact lt_of_le_of_ne (arg_nonneg_iff.mpr h.le) fun h0 => by
          have := (arg_eq_zero_iff.mp h0.symm).2; linarith
      · rw [arg_eq_pi_iff.mpr ⟨h2, h1⟩]; exact Real.pi_pos
    linarith
  · linarith [arg_le_pi z, Real.pi_pos]

theorem rootC_im_neg {z : ℂ} (h : z.im < 0) : (rootC z).im < 0 := by
  have hz : z ≠ 0 := fun h0 => by rw [h0] at h; simp at h
  rw [(rootC_eq hz).2]
  refine mul_neg_of_pos_of_neg (Real.exp_pos _) (Real.sin_neg_of_neg_of_neg_pi_lt ?_ ?_)
  · linarith [arg_neg_iff.mpr h]
  · linarith [neg_pi_lt_arg z, Real.pi_pos]

/-! ### The right choice -/

/-- **The right choice** of the square root of `ab`. -/
noncomputable def agmRoot (a b : ℂ) : ℂ := open Classical in if (b / a).im = 0 ∧ (b / a).re < -1 then -(a * rootC (b / a)) else a * rootC (b / a)

theorem agmRoot_sq (a b : ℂ) : agmRoot a b ^ 2 = a * b := by
  have h : (a * rootC (b / a)) ^ 2 = a * b := by
    rw [mul_pow, rootC_sq]
    by_cases ha : a = 0
    · simp [ha]
    · field_simp
  unfold agmRoot
  split_ifs
  · rw [neg_sq, h]
  · exact h

theorem agmRoot_cases (a b : ℂ) : agmRoot a b = a * rootC (b / a) ∨ agmRoot a b = -(a * rootC (b / a)) ∧ (b / a).im = 0 ∧ (b / a).re < -1 := by
  unfold agmRoot
  split_ifs with h
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl rfl

/-- The scalar product of `a ρ` and `a (1 + ρ²)`. -/
theorem re_root_mul_conj (a ρ : ℂ) : ((a * ρ) * conj (a + a * ρ ^ 2)).re = normSq a * (ρ.re * (1 + normSq ρ)) := by
  simp only [normSq_apply, _root_.sq, mul_re, mul_im, conj_re, conj_im, add_re, add_im]
  ring

/-- `Re (r conj (a + b)) ≥ 0` for the right choice, with equality for `b/a ≤ 0` only. -/
theorem agmRoot_re {a b : ℂ} (ha : a ≠ 0) :
    0 ≤ (agmRoot a b * conj (a + b)).re ∧ ((agmRoot a b * conj (a + b)).re = 0 ↔ (b / a).im = 0 ∧ (b / a).re ≤ 0) := by
  have hb : a + b = a + a * rootC (b / a) ^ 2 := by rw [rootC_sq]; field_simp
  have hn : 0 < normSq a := normSq_pos.mpr ha
  have h1 : 0 < 1 + normSq (rootC (b / a)) := by linarith [normSq_nonneg (rootC (b / a))]
  have key : (a * rootC (b / a) * conj (a + b)).re = normSq a * ((rootC (b / a)).re * (1 + normSq (rootC (b / a)))) := by
    have := re_root_mul_conj a (rootC (b / a))
    rwa [← hb] at this
  rcases agmRoot_cases a b with h | ⟨h, h2, h3⟩
  · rw [h, key, ← rootC_re_eq_zero]
    refine ⟨mul_nonneg hn.le (mul_nonneg (rootC_re_nonneg _) h1.le), ?_⟩
    simp [hn.ne', h1.ne']
  · have h0 : (rootC (b / a)).re = 0 := rootC_re_eq_zero.mpr ⟨h2, by linarith⟩
    rw [h, neg_mul, neg_re, key, h0]
    simp only [zero_mul, mul_zero, neg_zero, le_refl, true_and, true_iff]
    exact ⟨h2, by linarith⟩

theorem conj_half (z : ℂ) : conj (z / 2) = conj z * ((1 / 2 : ℝ) : ℂ) := by
  rw [show z / 2 = z * ((1 / 2 : ℝ) : ℂ) by push_cast; ring, map_mul, conj_ofReal]

theorem norm_sub_le_norm_add_iff (z w : ℂ) : ‖z - w‖ ≤ ‖z + w‖ ↔ 0 ≤ (w * conj z).re := by
  rw [← abs_of_nonneg (norm_nonneg (z - w)), ← abs_of_nonneg (norm_nonneg (z + w)), ← sq_le_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  simp only [normSq_apply, sub_re, sub_im, add_re, add_im, mul_re, conj_re, conj_im]
  constructor <;> intro h <;> nlinarith

/-- **The right choice is at least as close to the arithmetic mean** as the other square root. -/
theorem agmRoot_right (a b : ℂ) : ‖(a + b) / 2 - agmRoot a b‖ ≤ ‖(a + b) / 2 + agmRoot a b‖ := by
  by_cases ha : a = 0
  · have : agmRoot a b = 0 := by unfold agmRoot; simp [ha]
    rw [this, sub_zero, add_zero]
  rw [norm_sub_le_norm_add_iff]
  rw [conj_half, ← mul_assoc, re_mul_ofReal]
  exact mul_nonneg (agmRoot_re ha).1 (by norm_num)

/-- `Im (ρ conj (1 + ρ²)) = Im ρ (1 − |ρ|²)`, with the factor `|a|²`. -/
theorem im_root_mul_conj (a ρ : ℂ) : ((a * ρ) * conj (a + a * ρ ^ 2)).im = normSq a * (ρ.im * (1 - normSq ρ)) := by
  simp only [normSq_apply, _root_.sq, mul_re, mul_im, conj_re, conj_im, add_re, add_im]
  ring

theorem normSq_rootC (z : ℂ) : normSq (rootC z) = ‖z‖ := by
  rw [normSq_eq_norm_sq, ← norm_pow, rootC_sq]

/-- The imaginary part on the cut. -/
theorem agmRoot_im {a b : ℂ} (ha : a ≠ 0) (h : (b / a).im = 0) (h0 : (b / a).re < 0) (h1 : (b / a).re ≠ -1) :
    0 < (agmRoot a b * conj (a + b)).im := by
  have hb : a + b = a + a * rootC (b / a) ^ 2 := by rw [rootC_sq]; field_simp
  have hn : 0 < normSq a := normSq_pos.mpr ha
  have key : (a * rootC (b / a) * conj (a + b)).im = normSq a * ((rootC (b / a)).im * (1 - normSq (rootC (b / a)))) := by
    have := im_root_mul_conj a (rootC (b / a))
    rwa [← hb] at this
  have ht : b / a ≠ 0 := fun h' => by rw [h'] at h0; simp at h0
  have hi := rootC_im_pos ht (Or.inr ⟨h, h0⟩)
  have hnt : ‖b / a‖ = -(b / a).re := by
    rw [show b / a = (((b / a).re : ℝ) : ℂ) from Complex.ext rfl (by simp [h]), norm_real, ofReal_re, Real.norm_eq_abs, abs_of_neg h0]
  rw [normSq_rootC, hnt] at key
  unfold agmRoot
  split_ifs with hc
  · rw [neg_mul, neg_im, key]
    have : (rootC (b / a)).im * (1 - -(b / a).re) < 0 := mul_neg_of_pos_of_neg hi (by linarith [hc.2])
    linarith [mul_neg_of_pos_of_neg hn this]
  · have h2 : -1 < (b / a).re := lt_of_le_of_ne (not_lt.mp fun h' => hc ⟨h, h'⟩) (Ne.symm h1)
    rw [key]
    exact mul_pos hn (mul_pos hi (by linarith))

/-- **The rule for a tie**: if both square roots are equally close to the mean `m`, then `Im (r/m) > 0`. -/
theorem agmRoot_tie {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0)
    (h : ‖(a + b) / 2 - agmRoot a b‖ = ‖(a + b) / 2 + agmRoot a b‖) : 0 < (agmRoot a b * conj (a + b)).im := by
  have h1 : (agmRoot a b * conj ((a + b) / 2)).re = 0 := by
    have h2 := (norm_sub_le_norm_add_iff ((a + b) / 2) (agmRoot a b)).mp h.le
    have h3 := (norm_sub_le_norm_add_iff ((a + b) / 2) (-agmRoot a b)).mp (by rw [sub_neg_eq_add, ← sub_eq_add_neg]; exact h.ge)
    rw [neg_mul, neg_re] at h3
    linarith
  have h4 : (agmRoot a b * conj (a + b)).re = 0 := by
    rw [conj_half, ← mul_assoc, re_mul_ofReal] at h1
    linarith
  obtain ⟨h5, h6⟩ := (agmRoot_re ha).2.mp h4
  refine agmRoot_im ha h5 (lt_of_le_of_ne h6 fun h7 => ?_) fun h7 => ?_
  · exact hb ((div_eq_zero_iff.mp (Complex.ext h7 h5 : b / a = 0)).resolve_right ha)
  · refine hab ?_
    have : b / a = -1 := Complex.ext (by simpa using h7) (by simpa using h5)
    rw [div_eq_iff ha] at this
    rw [this]; ring

/-- `r conj (a + b)` has a positive real part, or it is on the positive imaginary axis. -/
theorem agmRoot_sector {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    0 < (agmRoot a b * conj (a + b)).re ∨ (agmRoot a b * conj (a + b)).re = 0 ∧ 0 < (agmRoot a b * conj (a + b)).im := by
  obtain ⟨h1, h2⟩ := agmRoot_re (b := b) ha
  rcases h1.lt_or_eq with h | h
  · exact Or.inl h
  · obtain ⟨h5, h6⟩ := h2.mp h.symm
    refine Or.inr ⟨h.symm, agmRoot_im ha h5 (lt_of_le_of_ne h6 fun h7 => ?_) fun h7 => ?_⟩
    · exact hb ((div_eq_zero_iff.mp (Complex.ext h7 h5 : b / a = 0)).resolve_right ha)
    · refine hab ?_
      have : b / a = -1 := Complex.ext (by simpa using h7) (by simpa using h5)
      rw [div_eq_iff ha] at this
      rw [this]; ring

/-- **The right choice is determined** by the side of `a + b` on which it is. -/
theorem agmRoot_unique {a b r : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) (hr : r ^ 2 = a * b)
    (h : 0 < (r * conj (a + b)).re ∨ (r * conj (a + b)).re = 0 ∧ 0 < (r * conj (a + b)).im) : r = agmRoot a b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hr.trans (agmRoot_sq a b).symm) with h1 | h1
  · exact h1
  · exfalso
    rw [h1, neg_mul, neg_re, neg_im] at h
    rcases agmRoot_sector ha hb hab with h2 | ⟨h2, h3⟩ <;> rcases h with h4 | ⟨h4, h5⟩ <;> linarith

theorem agmRoot_zero_left (b : ℂ) : agmRoot 0 b = 0 := by unfold agmRoot; simp
theorem agmRoot_zero_right (a : ℂ) : agmRoot a 0 = 0 := by unfold agmRoot; simp [rootC_zero]

/-- One step halves the distance. -/
theorem norm_agmRoot_sub_le (a b : ℂ) : ‖(a + b) / 2 - agmRoot a b‖ ≤ ‖a - b‖ / 2 := by
  have h1 := agmRoot_right a b
  have h2 : ‖(a + b) / 2 - agmRoot a b‖ * ‖(a + b) / 2 + agmRoot a b‖ = (‖a - b‖ / 2) ^ 2 := by
    rw [← norm_mul, show ((a + b) / 2 - agmRoot a b) * ((a + b) / 2 + agmRoot a b) = ((a - b) / 2) ^ 2 by
      linear_combination -agmRoot_sq a b, norm_pow, norm_div]
    norm_num
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  calc _ = ‖(a + b) / 2 - agmRoot a b‖ * ‖(a + b) / 2 - agmRoot a b‖ := by ring
    _ ≤ ‖(a + b) / 2 - agmRoot a b‖ * ‖(a + b) / 2 + agmRoot a b‖ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = _ := h2

/-! ### The iteration -/

/-- The iterates `(aₙ, bₙ)`. -/
noncomputable def cagmSeq (a b : ℂ) : ℕ → ℂ × ℂ
  | 0 => (a, b)
  | n + 1 => (((cagmSeq a b n).1 + (cagmSeq a b n).2) / 2, agmRoot (cagmSeq a b n).1 (cagmSeq a b n).2)

theorem norm_cagmSeq_sub_le (a b : ℂ) (n : ℕ) : ‖(cagmSeq a b n).1 - (cagmSeq a b n).2‖ ≤ ‖a - b‖ / 2 ^ n := by
  induction n with
  | zero => simp [cagmSeq]
  | succ n ih =>
    refine (norm_agmRoot_sub_le _ _).trans ?_
    rw [pow_succ, ← div_div]
    linarith

theorem norm_cagmSeq_succ_sub (a b : ℂ) (n : ℕ) : ‖(cagmSeq a b (n + 1)).1 - (cagmSeq a b n).1‖ = ‖(cagmSeq a b n).1 - (cagmSeq a b n).2‖ / 2 := by
  show ‖((cagmSeq a b n).1 + (cagmSeq a b n).2) / 2 - (cagmSeq a b n).1‖ = _
  rw [show ((cagmSeq a b n).1 + (cagmSeq a b n).2) / 2 - (cagmSeq a b n).1 = -(((cagmSeq a b n).1 - (cagmSeq a b n).2) / 2) by ring,
    norm_neg, norm_div]
  norm_num

/-- **The complex AGM.** -/
noncomputable def cagm (a b : ℂ) : ℂ := limUnder atTop fun n => (cagmSeq a b n).1

theorem tendsto_cagmSeq (a b : ℂ) : Tendsto (fun n => (cagmSeq a b n).1) atTop (𝓝 (cagm a b)) := by
  refine CauchySeq.tendsto_limUnder (cauchySeq_of_le_geometric_two (C := ‖a - b‖) fun n => ?_)
  rw [dist_comm, dist_eq_norm, norm_cagmSeq_succ_sub]
  have := norm_cagmSeq_sub_le a b n
  rw [show ‖a - b‖ / 2 / 2 ^ n = ‖a - b‖ / 2 ^ n / 2 by ring]
  linarith

theorem cagm_eq_of_tendsto {a b l : ℂ} (h : Tendsto (fun n => (cagmSeq a b n).1) atTop (𝓝 l)) : cagm a b = l :=
  tendsto_nhds_unique (tendsto_cagmSeq a b) h

theorem cagmSeq_shift (a b : ℂ) (m n : ℕ) : cagmSeq (cagmSeq a b m).1 (cagmSeq a b m).2 n = cagmSeq a b (m + n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (((cagmSeq _ _ n).1 + (cagmSeq _ _ n).2) / 2, agmRoot (cagmSeq _ _ n).1 (cagmSeq _ _ n).2) = _
    rw [ih]; rfl

theorem cagm_seq (a b : ℂ) (m : ℕ) : cagm (cagmSeq a b m).1 (cagmSeq a b m).2 = cagm a b := by
  refine cagm_eq_of_tendsto ?_
  simp only [cagmSeq_shift]
  exact (tendsto_cagmSeq a b).comp (tendsto_atTop_mono (fun n => (by omega : n ≤ m + n)) tendsto_id)

theorem cagm_step (a b : ℂ) : cagm ((a + b) / 2) (agmRoot a b) = cagm a b := cagm_seq a b 1

/-- **The error bound**: `|AGM(a, b) − a| ≤ |a − b|`. -/
theorem norm_cagm_sub_le' (a b : ℂ) : ‖cagm a b - a‖ ≤ ‖a - b‖ := by
  have h := dist_le_of_le_geometric_two_of_tendsto₀ (C := ‖a - b‖) (f := fun n => (cagmSeq a b n).1) (fun n => by
    rw [dist_comm, dist_eq_norm, norm_cagmSeq_succ_sub]
    have := norm_cagmSeq_sub_le a b n
    rw [show ‖a - b‖ / 2 / 2 ^ n = ‖a - b‖ / 2 ^ n / 2 by ring]
    linarith) (tendsto_cagmSeq a b)
  rwa [dist_comm, dist_eq_norm] at h

/-- `|AGM(a, b) − aₙ| ≤ |aₙ − bₙ|`. -/
theorem norm_cagm_sub_le (a b : ℂ) (n : ℕ) : ‖cagm a b - (cagmSeq a b n).1‖ ≤ ‖(cagmSeq a b n).1 - (cagmSeq a b n).2‖ := by
  rw [← cagm_seq a b n]; exact norm_cagm_sub_le' _ _

/-! ### Properties -/

theorem agmRoot_comm {a b : ℂ} (hab : a + b ≠ 0) : agmRoot b a = agmRoot a b := by
  by_cases ha : a = 0
  · rw [ha, agmRoot_zero_left, agmRoot_zero_right]
  by_cases hb : b = 0
  · rw [hb, agmRoot_zero_left, agmRoot_zero_right]
  refine agmRoot_unique ha hb hab ((agmRoot_sq b a).trans (mul_comm b a)) ?_
  rw [add_comm a b]
  exact agmRoot_sector hb ha (by rwa [add_comm])

/-- `AGM(a, 0) = AGM(0, b) = AGM(a, −a) = 0`. -/
theorem cagm_eq_zero {a b : ℂ} (h : a = 0 ∨ b = 0 ∨ a + b = 0) : cagm a b = 0 := by
  -- from some step on one of the two numbers is `0`
  have key : ∀ a : ℂ, cagm a 0 = 0 := fun a => by
    have hs : ∀ n, cagmSeq a 0 n = (a / 2 ^ n, 0) := fun n => by
      induction n with
      | zero => simp [cagmSeq]
      | succ n ih =>
        show (((cagmSeq a 0 n).1 + (cagmSeq a 0 n).2) / 2, agmRoot (cagmSeq a 0 n).1 (cagmSeq a 0 n).2) = _
        rw [ih, agmRoot_zero_right, add_zero, pow_succ, ← div_div]
    refine cagm_eq_of_tendsto ?_
    simp only [hs]
    have : Tendsto (fun n : ℕ => a * (1 / 2 : ℂ) ^ n) atTop (𝓝 (a * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)).const_mul a
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [one_div, inv_pow, div_eq_mul_inv]
  have key2 : ∀ b : ℂ, cagm 0 b = 0 := fun b => by
    rw [← cagm_step, agmRoot_zero_left, key]
  rcases h with rfl | rfl | h
  · exact key2 b
  · exact key a
  · rw [← cagm_step, h, zero_div, key2]

theorem cagm_comm (a b : ℂ) : cagm b a = cagm a b := by
  by_cases hab : a + b = 0
  · rw [cagm_eq_zero (Or.inr (Or.inr hab)), cagm_eq_zero (Or.inr (Or.inr (by rwa [add_comm])))]
  · rw [← cagm_step, ← cagm_step a b, agmRoot_comm hab, add_comm]

theorem agmRoot_mul {c : ℂ} (hc : c ≠ 0) (a b : ℂ) : agmRoot (c * a) (c * b) = c * agmRoot a b := by
  unfold agmRoot
  rw [mul_div_mul_left _ _ hc]
  split_ifs <;> ring

/-- **The AGM is homogeneous.** -/
theorem cagm_mul (c a b : ℂ) : cagm (c * a) (c * b) = c * cagm a b := by
  by_cases hc : c = 0
  · rw [hc, zero_mul, zero_mul, zero_mul, cagm_eq_zero (Or.inl rfl)]
  have hs : ∀ n, cagmSeq (c * a) (c * b) n = (c * (cagmSeq a b n).1, c * (cagmSeq a b n).2) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      show (((cagmSeq _ _ n).1 + (cagmSeq _ _ n).2) / 2, agmRoot (cagmSeq _ _ n).1 (cagmSeq _ _ n).2) = _
      rw [ih, agmRoot_mul hc]
      exact Prod.ext (by show _ = c * (((cagmSeq a b n).1 + (cagmSeq a b n).2) / 2); ring) rfl
  refine cagm_eq_of_tendsto ?_
  simp only [hs]
  exact (tendsto_cagmSeq a b).const_mul c

theorem cagm_self (a : ℂ) : cagm a a = a := by
  have := norm_cagm_sub_le' a a
  rw [sub_self, norm_zero] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

/-! ### Conjugation, and values with a part `0` -/

/-- `(a, b)` is not `0` in any way that matters, and `Re (b/a) ≥ 0`.  All iterates but the first one are like that. -/
def AgmGood (a b : ℂ) : Prop := a ≠ 0 ∧ b ≠ 0 ∧ 0 ≤ (b * conj a).re

theorem AgmGood.add_ne {a b : ℂ} (h : AgmGood a b) : a + b ≠ 0 := fun h0 => by
  have hb : b = -a := by linear_combination h0
  have h1 := h.2.2
  rw [hb, neg_mul, neg_re, mul_conj, ofReal_re] at h1
  linarith [normSq_pos.mpr h.1]

theorem agmGood_step {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) : AgmGood ((a + b) / 2) (agmRoot a b) := by
  refine ⟨div_ne_zero hab two_ne_zero, fun h0 => mul_ne_zero ha hb (by rw [← agmRoot_sq, h0]; ring), ?_⟩
  rw [conj_half, ← mul_assoc, re_mul_ofReal]
  exact mul_nonneg (agmRoot_re ha).1 (by norm_num)

theorem agmGood_seq {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) (n : ℕ) :
    AgmGood (cagmSeq a b (n + 1)).1 (cagmSeq a b (n + 1)).2 := by
  induction n with
  | zero => exact agmGood_step ha hb hab
  | succ n ih => exact agmGood_step ih.1 ih.2.1 ih.add_ne

theorem div_im_re {a : ℂ} (ha : a ≠ 0) (b : ℂ) : (b * conj a).re = normSq a * (b / a).re ∧ (b * conj a).im = normSq a * (b / a).im := by
  have hn : normSq a ≠ 0 := normSq_eq_zero.not.mpr ha
  have h : b * conj a = ((normSq a : ℝ) : ℂ) * (b / a) := by
    rw [← mul_conj]; field_simp
  rw [h, re_ofReal_mul, im_ofReal_mul]
  exact ⟨rfl, rfl⟩

/-- `b/a` is not a negative real number. -/
def OffCut (a b : ℂ) : Prop := (b * conj a).im = 0 → 0 ≤ (b * conj a).re

theorem agmRoot_conj {a b : ℂ} (h : OffCut a b) : agmRoot (conj a) (conj b) = conj (agmRoot a b) := by
  by_cases ha : a = 0
  · simp [ha, agmRoot_zero_left]
  by_cases hb : b = 0
  · simp [hb, agmRoot_zero_right]
  have hn : 0 < normSq a := normSq_pos.mpr ha
  obtain ⟨d1, d2⟩ := div_im_re ha b
  have hoff : (b / a).im = 0 → 0 < (b / a).re := fun h0 => by
    have h1 := h (by rw [d2, h0, mul_zero])
    rw [d1] at h1
    refine lt_of_le_of_ne (nonneg_of_mul_nonneg_right h1 hn) fun h2 => ?_
    exact hb ((div_eq_zero_iff.mp (Complex.ext h2.symm h0 : b / a = 0)).resolve_right ha)
  have hab : a + b ≠ 0 := fun h0 => by
    have h1 : b / a = -1 := by rw [div_eq_iff ha]; linear_combination h0
    have := hoff (by rw [h1]; simp)
    rw [h1] at this
    simp at this; linarith
  have hre : 0 < (agmRoot a b * conj (a + b)).re := by
    rcases agmRoot_sector ha hb hab with h1 | ⟨h1, -⟩
    · exact h1
    · obtain ⟨h2, h3⟩ := (agmRoot_re ha).2.mp h1
      linarith [hoff h2]
  refine (agmRoot_unique (by simpa using ha) (by simpa using hb) (by rw [← map_add]; exact (map_ne_zero _).mpr hab) ?_
    (Or.inl ?_)).symm
  · rw [← map_pow, agmRoot_sq, map_mul]
  · rw [← map_add, ← map_mul, conj_re]; exact hre

theorem AgmGood.offCut {a b : ℂ} (h : AgmGood a b) : OffCut a b := fun _ => h.2.2

/-- **Conjugation**, off the cut. -/
theorem cagm_conj {a b : ℂ} (h : OffCut a b) : cagm (conj a) (conj b) = conj (cagm a b) := by
  by_cases h0 : a = 0 ∨ b = 0 ∨ a + b = 0
  · rw [cagm_eq_zero h0, map_zero]
    refine cagm_eq_zero ?_
    rcases h0 with h0 | h0 | h0
    · exact Or.inl (by rw [h0, map_zero])
    · exact Or.inr (Or.inl (by rw [h0, map_zero]))
    · exact Or.inr (Or.inr (by rw [← map_add, h0, map_zero]))
  push Not at h0
  have hs : ∀ n, cagmSeq (conj a) (conj b) (n + 1) = (conj (cagmSeq a b (n + 1)).1, conj (cagmSeq a b (n + 1)).2) := fun n => by
    have step : ∀ {x y : ℂ}, OffCut x y → (((conj x + conj y) / 2, agmRoot (conj x) (conj y)) : ℂ × ℂ)
        = (conj ((x + y) / 2), conj (agmRoot x y)) := fun {x y} hxy => by
      rw [agmRoot_conj hxy, map_div₀, map_add, conj_ofNat]
    induction n with
    | zero => exact step h
    | succ n ih =>
      show (((cagmSeq _ _ (n + 1)).1 + (cagmSeq _ _ (n + 1)).2) / 2, agmRoot (cagmSeq _ _ (n + 1)).1 (cagmSeq _ _ (n + 1)).2) = _
      rw [ih]
      exact step (agmGood_seq h0.1 h0.2.1 h0.2.2 n).offCut
  refine cagm_eq_of_tendsto ((tendsto_add_atTop_iff_nat 1).mp ?_)
  simp only [hs]
  exact (continuous_conj.tendsto _).comp ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_cagmSeq a b))

/-- `AGM(a, ā)` is real. -/
theorem cagm_im_of_conj (a : ℂ) : (cagm a (conj a)).im = 0 := by
  by_cases h : OffCut a (conj a)
  · have := cagm_conj h
    rw [conj_conj, cagm_comm] at this
    exact conj_eq_iff_im.mp this.symm
  · unfold OffCut at h
    push Not at h
    rw [cagm_eq_zero (Or.inr (Or.inr ?_)), zero_im]
    obtain ⟨h1, h2⟩ := h
    simp only [mul_re, mul_im, conj_re, conj_im] at h1 h2
    have h3 : a.re = 0 := by
      have h4 : a.re * a.im = 0 := by linarith
      rcases mul_eq_zero.mp h4 with h5 | h5
      · exact h5
      · rw [h5] at h2; nlinarith [mul_self_nonneg a.re]
    apply Complex.ext <;> simp [h3]

/-- `AGM(a, −ā)` is imaginary. -/
theorem cagm_re_of_neg_conj (a : ℂ) : (cagm a (-conj a)).re = 0 := by
  have h1 := cagm_im_of_conj (I * a)
  have h2 : cagm (I * a) (conj (I * a)) = I * cagm a (-conj a) := by
    rw [← cagm_mul]; congr 1; rw [map_mul, conj_I]; ring
  rw [h2] at h1
  simpa using h1

/-! ### The real AGM -/

theorem agmRoot_ofReal {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : agmRoot x y = ((√(x * y) : ℝ) : ℂ) := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hs : 0 < √(x * y) := Real.sqrt_pos.mpr (mul_pos hx hy)
  refine (agmRoot_unique hx' hy' (by exact_mod_cast (add_pos hx hy).ne') ?_ (Or.inl ?_)).symm
  · rw [← ofReal_pow, Real.sq_sqrt (mul_pos hx hy).le, ofReal_mul]
  · rw [← ofReal_add, conj_ofReal, ← ofReal_mul, ofReal_re]
    exact mul_pos hs (add_pos hx hy)

/-- **For positive numbers it is the real AGM.** -/
theorem cagm_ofReal {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : cagm x y = ((BZ.AGM x y : ℝ) : ℂ) := by
  have hs : ∀ n, cagmSeq x y n = (((BZ.agmA x y n : ℝ) : ℂ), ((BZ.agmB x y n : ℝ) : ℂ)) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨h1, h2⟩ := BZ.agm_pos hx hy n
      show (((cagmSeq x y n).1 + (cagmSeq x y n).2) / 2, agmRoot (cagmSeq x y n).1 (cagmSeq x y n).2) = _
      rw [ih, agmRoot_ofReal h1 h2]
      refine Prod.ext ?_ rfl
      show _ = (((BZ.agmA x y n + BZ.agmB x y n) / 2 : ℝ) : ℂ)
      push_cast; rfl
  refine cagm_eq_of_tendsto ?_
  simp only [hs]
  exact (continuous_ofReal.tendsto _).comp (BZ.tendsto_agmA hx hy)

/-! ### Tests for the right square root -/

/-- A square root `s` of `ab` is the right choice if `Re (s ā) > 0`. -/
theorem eq_agmRoot_of_re {a b s : ℂ} (hs : s ^ 2 = a * b) (h : 0 < (s * conj a).re) : s = agmRoot a b := by
  have ha : a ≠ 0 := fun h0 => by rw [h0, map_zero, mul_zero, zero_re] at h; exact lt_irrefl _ h
  have hn : 0 < normSq a := normSq_pos.mpr ha
  have h1 : ∀ ρ : ℂ, (a * ρ * conj a).re = normSq a * ρ.re := fun ρ => by
    simp only [normSq_apply, mul_re, mul_im, conj_re, conj_im]; ring
  have h2 := rootC_re_nonneg (b / a)
  have hsq : (a * rootC (b / a)) ^ 2 = a * b := by rw [mul_pow, rootC_sq]; field_simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans hsq.symm) with h3 | h3
  · rcases agmRoot_cases a b with h4 | ⟨h4, h5, h6⟩
    · rw [h3, h4]
    · rw [h3, h1, rootC_re_eq_zero.mpr ⟨h5, by linarith⟩, mul_zero] at h
      exact absurd h (lt_irrefl _)
  · rw [h3, neg_mul, neg_re, h1] at h
    linarith [mul_nonneg hn.le h2]

/-- The side of `a` on which the right square root is: `e > 0` if `Im (b ā) > 0`, and `e < 0` if it is negative; on the cut `e > 0` for
`|b| < |a|` and `e < 0` for `|b| > |a|`. -/
def AgmSide (a b : ℂ) (e : ℝ) : Prop :=
  (0 < e ∧ (0 < (b * conj a).im ∨ (b * conj a).im = 0 ∧ (b * conj a).re < 0 ∧ normSq b < normSq a)) ∨
    (e < 0 ∧ ((b * conj a).im < 0 ∨ (b * conj a).im = 0 ∧ (b * conj a).re < 0 ∧ normSq a < normSq b))

/-- The right square root is on the side `e` of `a`. -/
theorem agmSide_root {a b : ℂ} {e : ℝ} (ha : a ≠ 0) (h : AgmSide a b e) : 0 < e * (agmRoot a b * conj a).im := by
  have hn : 0 < normSq a := normSq_pos.mpr ha
  have h1 : ∀ ρ : ℂ, (a * ρ * conj a).im = normSq a * ρ.im := fun ρ => by
    simp only [normSq_apply, mul_re, mul_im, conj_re, conj_im]; ring
  obtain ⟨d1, d2⟩ := div_im_re ha b
  have hbn : normSq b = normSq a * normSq (b / a) := by rw [normSq_div]; field_simp
  have hz : (b / a).im = 0 → normSq (b / a) = (b / a).re ^ 2 := fun h0 => by rw [normSq_apply, h0]; ring
  rcases h with ⟨he, h | ⟨h2, h3, h4⟩⟩ | ⟨he, h | ⟨h2, h3, h4⟩⟩
  · have hi : 0 < (b / a).im := by rw [d2] at h; exact pos_of_mul_pos_right h hn.le
    have hr := rootC_im_pos (fun h0 => by rw [h0] at hi; simp at hi) (Or.inl hi)
    unfold agmRoot
    rw [ite_eq_right (fun h' => hi.ne' h'.1), h1]
    exact mul_pos he (mul_pos hn hr)
  · rw [d2] at h2
    have hi : (b / a).im = 0 := (mul_eq_zero.mp h2).resolve_left hn.ne'
    have hre : (b / a).re < 0 := by rw [d1] at h3; by_contra hc; linarith [mul_nonneg hn.le (not_lt.mp hc)]
    have hr := rootC_im_pos (fun h0 => by rw [h0] at hre; simp at hre) (Or.inr ⟨hi, hre⟩)
    have h5 : (b / a).re ^ 2 < 1 := by
      rw [hbn, hz hi] at h4; by_contra hc; nlinarith
    unfold agmRoot
    rw [ite_eq_right (fun h' => by nlinarith [h'.2]), h1]
    exact mul_pos he (mul_pos hn hr)
  · have hi : (b / a).im < 0 := by rw [d2] at h; by_contra hc; linarith [mul_nonneg hn.le (not_lt.mp hc)]
    have hr := rootC_im_neg hi
    unfold agmRoot
    rw [ite_eq_right (fun h' => hi.ne h'.1), h1]
    exact mul_pos_of_neg_of_neg he (mul_neg_of_pos_of_neg hn hr)
  · rw [d2] at h2
    have hi : (b / a).im = 0 := (mul_eq_zero.mp h2).resolve_left hn.ne'
    have hre : (b / a).re < 0 := by rw [d1] at h3; by_contra hc; linarith [mul_nonneg hn.le (not_lt.mp hc)]
    have hr := rootC_im_pos (fun h0 => by rw [h0] at hre; simp at hre) (Or.inr ⟨hi, hre⟩)
    have h5 : 1 < (b / a).re ^ 2 := by
      rw [hbn, hz hi] at h4; by_contra hc; nlinarith
    unfold agmRoot
    rw [ite_eq_left ⟨hi, by nlinarith⟩, neg_mul, neg_im, h1]
    exact mul_pos_of_neg_of_neg he (by linarith [mul_pos hn hr])

/-- A square root `s` of `ab` on the side `e` of `a` is the right choice. -/
theorem eq_agmRoot_of_im {a b s : ℂ} {e : ℝ} (hs : s ^ 2 = a * b) (ha : a ≠ 0) (h : AgmSide a b e) (h' : 0 < e * (s * conj a).im) :
    s = agmRoot a b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans (agmRoot_sq a b).symm) with h3 | h3
  · exact h3
  · rw [h3, neg_mul, neg_im] at h'
    linarith [agmSide_root ha h]

/-- `Re (r ā) > 0` for the right choice, off the cut. -/
theorem agmRoot_re_pos {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (h : OffCut a b) : 0 < (agmRoot a b * conj a).re := by
  have hn : 0 < normSq a := normSq_pos.mpr ha
  have h1 : ∀ ρ : ℂ, (a * ρ * conj a).re = normSq a * ρ.re := fun ρ => by
    simp only [normSq_apply, mul_re, mul_im, conj_re, conj_im]; ring
  obtain ⟨d1, d2⟩ := div_im_re ha b
  have hoff : ¬((b / a).im = 0 ∧ (b / a).re ≤ 0) := fun ⟨h2, h3⟩ => by
    have h4 := h (by rw [d2, h2, mul_zero])
    rw [d1] at h4
    have h5 : (b / a).re = 0 := le_antisymm h3 (nonneg_of_mul_nonneg_right h4 hn)
    exact hb ((div_eq_zero_iff.mp (Complex.ext h5 h2 : b / a = 0)).resolve_right ha)
  unfold agmRoot
  rw [ite_eq_right (fun h' => hoff ⟨h'.1, by linarith [h'.2]⟩), h1]
  exact mul_pos hn (lt_of_le_of_ne (rootC_re_nonneg _) fun h0 => hoff (rootC_re_eq_zero.mp h0.symm))

/-- `aₙ₊₁ − bₙ₊₁` from the difference before. -/
theorem agm_diff {a b : ℂ} (h : AgmGood ((a + b) / 2) (agmRoot a b)) :
    (a + b) / 2 - agmRoot a b = (a - b) ^ 2 / 4 / ((a + b) / 2 + agmRoot a b) := by
  rw [eq_div_iff h.add_ne]
  linear_combination -agmRoot_sq a b

end Azurite
