/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Equiv.EnclWidth
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-!
# The rising product on enclosures

`risingEncl V X i` encloses `x (x + 1) ⋯ (x + i − 1)` (`risingEncl_spec`), with the relative width
`i (λ₀ + 12 · 2^(−V))` of a product with one multiplication a factor (`risingEncl_width`).

* `prod_pairs_eq`: the factors in pairs, `z + j (i − 1 − j)` with `z = x (x + i − 1)`;
* `evalDown_risingCoeffs`: the coefficients of the product of a group of pairs as a polynomial in `z`;
* `powersDown_spec`, `evalPowers_lencl`, `risingGroup_lencl`, `risingGroups_lencl`: the powers of `z`, the
  value of the polynomial (all its terms are positive, so that the relative widths do not grow), the product of
  the groups.
-/

namespace Azurite.AzBigExpFloat

open Finset

/-! ### The identity -/

/-- `l₀ zⁿ⁻¹ + ⋯ + lₙ₋₁`. -/
noncomputable def evalDown (z : ℝ) : List AzNat → ℝ
  | [] => 0
  | a :: l => a.toNat * z ^ l.length + evalDown z l

theorem length_linMulCoeffs (c : AzNat) : ∀ (p : AzNat) (l : List AzNat), (linMulCoeffs c p l).length = l.length + 1
  | _, [] => rfl
  | _, a :: l => by rw [linMulCoeffs, List.length_cons, length_linMulCoeffs c a l, List.length_cons]

theorem evalDown_linMulCoeffs (z : ℝ) (c : AzNat) : ∀ (p : AzNat) (l : List AzNat),
    p.toNat * z ^ (l.length + 1) + evalDown z (linMulCoeffs c p l) = (z + c.toNat) * (p.toNat * z ^ l.length + evalDown z l)
  | p, [] => by simp [linMulCoeffs, evalDown, AzNat.toNat_mul]; ring
  | p, a :: l => by
    have ih := evalDown_linMulCoeffs z c a l
    rw [linMulCoeffs, evalDown, length_linMulCoeffs, evalDown, List.length_cons, AzNat.toNat_add, AzNat.toNat_mul]
    push_cast
    rw [show evalDown z (linMulCoeffs c a l) = (z + c.toNat) * (a.toNat * z ^ l.length + evalDown z l) - a.toNat * z ^ (l.length + 1) by
      rw [← ih]; ring]
    ring

theorem length_risingCoeffs (i : ℕ) : ∀ m j : ℕ, (risingCoeffs i m j).length = m
  | 0, _ => rfl
  | m + 1, j => by rw [risingCoeffs, length_linMulCoeffs, length_risingCoeffs i m]

theorem evalDown_risingCoeffs (z : ℝ) (i : ℕ) : ∀ m j : ℕ,
    z ^ m + evalDown z (risingCoeffs i m j) = ∏ k ∈ range m, (z + ((j + k) * (i - 1 - (j + k)) : ℕ))
  | 0, j => by simp [risingCoeffs, evalDown]
  | m + 1, j => by
    have h := evalDown_linMulCoeffs z (AzNat.ofNat (j * (i - 1 - j))) 1 (risingCoeffs i m (j + 1))
    rw [length_risingCoeffs, AzNat.toNat_one, Nat.cast_one, one_mul, one_mul, evalDown_risingCoeffs z i m (j + 1), AzNat.toNat_ofNat] at h
    rw [risingCoeffs, h, prod_range_succ', mul_comm]
    simp only [add_zero]
    congr 1
    refine prod_congr rfl fun k _ => ?_
    rw [show j + 1 + k = j + (k + 1) by ring]

/-- The factors in pairs: `(x + j) (x + i − 1 − j) = z + j (i − 1 − j)`, `z = x (x + i − 1)`. -/
theorem prod_pairs_eq (x : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    (∏ j ∈ range (i / 2), (x * (x + (i - 1 : ℕ)) + (j * (i - 1 - j) : ℕ))) * (if i % 2 = 1 then x + (i / 2 : ℕ) else 1)
      = ∏ j ∈ range i, (x + j) := by
  obtain ⟨h, hh⟩ : ∃ h, h = i / 2 := ⟨_, rfl⟩
  rw [← hh]
  have hpair : ∏ j ∈ range h, (x * (x + (i - 1 : ℕ)) + (j * (i - 1 - j) : ℕ))
      = (∏ j ∈ range h, (x + j)) * ∏ j ∈ range h, (x + (i - h : ℕ) + j) := by
    rw [← prod_range_reflect (fun j => x + (i - h : ℕ) + (j : ℝ)), ← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    have e : ((i - h : ℕ) : ℝ) + ((h - 1 - j : ℕ) : ℝ) = (i - 1 : ℕ) - j := by
      rw [← Nat.cast_add, show i - h + (h - 1 - j) = i - 1 - j by omega, Nat.cast_sub (by omega)]
    rw [add_assoc, e, Nat.cast_mul, Nat.cast_sub (by omega : j ≤ i - 1)]
    ring
  rw [hpair]
  split_ifs with ho
  · rw [show i = h + 1 + h by omega, prod_range_add, prod_range_succ, show h + 1 + h - h = h + 1 by omega]
    push_cast
    simp only [add_assoc]
    ring
  · rw [show i = h + h by omega, prod_range_add, show h + h - h = h by omega, mul_one]
    push_cast
    simp only [add_assoc]

/-! ### Soundness and width together -/

/-- A sum of two enclosures of the same relative width. -/
theorem LEncl.add' {A B : Encl} {x y lam : ℝ} {w : ℕ} [NeZero w]
    (hu : (1 / 2 : ℝ) ^ w ≤ 1 / 8) (ha : LEncl A x lam) (hb : LEncl B y lam) :
    LEncl (Encl.add w A B) (x + y) (lam + 6 * (1 / 2 : ℝ) ^ w) := by
  obtain ⟨l₁, h₁, hl₁, hh₁, p₁, a₁, b₁, c₁⟩ := ha
  obtain ⟨l₂, h₂, hl₂, hh₂, p₂, a₂, b₂, c₂⟩ := hb
  obtain ⟨r, hr, hfr⟩ := addFloor_err hl₁ hl₂ w (by linarith)
  obtain ⟨s, hs, hcs⟩ := addCeiling_err hh₁ hh₂ w (by linarith)
  obtain ⟨hr0, hrs⟩ := round_pos_combine (lam := lam) (by linarith : 0 < l₁ + l₂)
    (by rw [add_mul]; linarith : h₁ + h₂ ≤ (l₁ + l₂) * Real.exp lam) (by positivity) hu
    hfr.ge hcs.le
  exact ⟨r, s, hr, hs, hr0, by linarith [hfr.le], by linarith [hcs.ge], hrs⟩

variable {V : ℕ} {z lam : ℝ}

/-- `ps = [zⁿ, …, z]` with the relative widths `k (lam + 6u)`. -/
def IsPowers (V : ℕ) (z lam : ℝ) : List Encl → Prop
  | [] => True
  | p :: ps => LEncl p (z ^ (ps.length + 1)) ((ps.length + 1 : ℕ) * (lam + 6 * (1 / 2 : ℝ) ^ V)) ∧ IsPowers V z lam ps

theorem powersDown_spec [NeZero V] (hu : (1 / 2 : ℝ) ^ V ≤ 1 / 8) {Z : Encl} (hZ : LEncl Z z lam) :
    ∀ m : ℕ, (powersDown V Z m).length = m ∧ IsPowers V z lam (powersDown V Z m)
  | 0 => ⟨rfl, trivial⟩
  | m + 1 => by
    obtain ⟨h1, h2⟩ := powersDown_spec hu hZ m
    have hu0 : (0 : ℝ) < (1 / 2 : ℝ) ^ V := by positivity
    rw [powersDown]
    split
    · next h =>
      rw [h] at h1
      refine ⟨by simpa using h1.symm, ?_, trivial⟩
      simpa using hZ.mono (by linarith : lam ≤ lam + 6 * (1 / 2 : ℝ) ^ V)
    · next p l h =>
      rw [h] at h1 h2
      refine ⟨by simpa using h1, ?_, h2⟩
      have := h2.1.mul hu hZ
      rw [List.length_cons, pow_succ]
      refine this.mono (le_of_eq ?_)
      push_cast
      ring

theorem IsPowers.drop : ∀ {ps : List Encl} (_ : IsPowers V z lam ps) (n : ℕ), IsPowers V z lam (ps.drop n)
  | _, h, 0 => h
  | [], _, _ + 1 => trivial
  | _ :: _, h, n + 1 => h.2.drop n

theorem evalPowers_lencl [NeZero V] (hu : (1 / 2 : ℝ) ^ V ≤ 1 / 8) (hl0 : 0 ≤ lam) :
    ∀ (l : List AzNat) (ps : List Encl) (acc : Encl) (s ζ : ℝ), l.length = ps.length + 1 → IsPowers V z lam ps →
      LEncl acc s ζ → (ps.length : ℝ) * (lam + 6 * (1 / 2 : ℝ) ^ V) + 6 * (1 / 2 : ℝ) ^ V ≤ ζ →
      LEncl (evalPowers V l ps acc) (s + evalDown z l) (ζ + l.length * (6 * (1 / 2 : ℝ) ^ V))
  | [], ps, acc, s, ζ, hl, _, _, _ => by simp at hl
  | a :: l, [], acc, s, ζ, hl, _, hacc, hζ => by
    have hl' : l = [] := by simpa using hl
    subst hl'
    have hu0 : (0 : ℝ) < (1 / 2 : ℝ) ^ V := by positivity
    have h := hacc.add_exact (w := V) (b := Encl.exact (ofAzNat a)) hu (by rw [List.length_nil, Nat.cast_zero, zero_mul, zero_add] at hζ; linarith) (toVal_ofAzNat _) (toVal_ofAzNat _) (Nat.cast_nonneg _)
    simpa [evalPowers, evalDown] using h
  | a :: l, p :: ps, acc, s, ζ, hl, hps, hacc, hζ => by
    have hu0 : (0 : ℝ) < (1 / 2 : ℝ) ^ V := by positivity
    have hl' : l.length = ps.length + 1 := by simpa using hl
    rw [List.length_cons] at hζ
    have hacc' : LEncl (if a = 0 then acc else Encl.add V acc (Encl.mul V p (Encl.exact (ofAzNat a)))) (s + a.toNat * z ^ l.length)
        (ζ + 6 * (1 / 2 : ℝ) ^ V) := by
      split_ifs with ha
      · rw [ha, AzNat.toNat_zero, Nat.cast_zero, zero_mul, add_zero]
        exact hacc.mono (by linarith)
      · have ha0 : 0 < a.toNat := Nat.pos_of_ne_zero fun h => ha (AzNat.toNat_injective (by rw [h, AzNat.toNat_zero]))
        have h1 := (hps.1.mul hu (LEncl.exact (toVal_ofAzNat a) (by exact_mod_cast ha0))).mono (lam' := ζ) (by linarith)
        rw [hl', mul_comm (a.toNat : ℝ)]
        exact hacc.add' hu h1
    have := evalPowers_lencl hu hl0 l ps _ _ _ hl' hps.2 hacc' (by
      push_cast at hζ
      linarith)
    rw [evalPowers, evalDown, ← add_assoc]
    refine this.mono (le_of_eq ?_)
    rw [List.length_cons]; push_cast; ring

theorem risingGroup_lencl [NeZero V] (hu : (1 / 2 : ℝ) ^ V ≤ 1 / 8) (hl0 : 0 ≤ lam) {i m j : ℕ} {ps : List Encl} (hps : IsPowers V z lam ps)
    (hm : ps.length = m) {acc : Encl} {s ζ : ℝ} (hacc : LEncl acc s ζ) :
    LEncl (risingGroup V i m j ps acc) (s * ∏ k ∈ range m, (z + ((j + k) * (i - 1 - (j + k)) : ℕ))) (ζ + m * (lam + 24 * (1 / 2 : ℝ) ^ V)) := by
  have hu0 : (0 : ℝ) < (1 / 2 : ℝ) ^ V := by positivity
  cases ps with
  | nil =>
    have : m = 0 := by simpa using hm.symm
    subst this
    simpa [risingGroup] using hacc
  | cons p ps =>
    have hm' : m = ps.length + 1 := by simpa using hm.symm
    have h := evalPowers_lencl hu hl0 (risingCoeffs i m j) ps p _ ((m : ℕ) * (lam + 6 * (1 / 2 : ℝ) ^ V) + 6 * (1 / 2 : ℝ) ^ V)
      (by rw [length_risingCoeffs, hm']) hps.2 (by rw [hm']; exact hps.1.mono (by linarith)) (by
        rw [hm']; push_cast; linarith)
    rw [← hm', evalDown_risingCoeffs, length_risingCoeffs] at h
    rw [risingGroup]
    refine (hacc.mul hu h).mono ?_
    have hm1 : (1 : ℝ) ≤ m := by rw [hm']; exact_mod_cast Nat.le_add_left 1 _
    nlinarith

theorem risingGroups_lencl [NeZero V] (hu : (1 / 2 : ℝ) ^ V ≤ 1 / 8) (hl0 : 0 ≤ lam) {i m r : ℕ} (hr : r ≤ m) {ps : List Encl}
    (hps : IsPowers V z lam ps) (hm : ps.length = m) : ∀ (f j : ℕ) (acc : Encl) (s ζ : ℝ), LEncl acc s ζ →
      LEncl (risingGroups V i m r ps f j acc) (s * ∏ k ∈ range (f * m + r), (z + ((j + k) * (i - 1 - (j + k)) : ℕ)))
        (ζ + (f * m + r : ℕ) * (lam + 24 * (1 / 2 : ℝ) ^ V))
  | 0, j, acc, s, ζ, hacc => by
    rw [risingGroups, zero_mul, zero_add]
    exact risingGroup_lencl hu hl0 (hps.drop _) (by rw [List.length_drop, hm]; omega) hacc
  | f + 1, j, acc, s, ζ, hacc => by
    have h := risingGroups_lencl (i := i) hu hl0 hr hps hm f (j + m) _ _ _ (risingGroup_lencl (i := i) (j := j) hu hl0 hps hm hacc)
    rw [risingGroups, show (f + 1) * m + r = m + (f * m + r) by ring, prod_range_add, ← mul_assoc]
    simp only [← add_assoc] at h ⊢
    refine h.mono (le_of_eq ?_)
    push_cast
    ring

/-- The rising product, which is at precision `V + 1`. -/
theorem risingEncl_width' [NeZero V] (hu' : (1 / 2 : ℝ) ^ (V + 1) ≤ 1 / 8) {X : Encl} {xv lam₀ : ℝ}
    (hX : LEncl X xv lam₀) (h0 : 0 ≤ lam₀) (i : ℕ) :
    LEncl (risingEncl V X i) (∏ j ∈ range i, (xv + j)) (i * (lam₀ + 12 * (1 / 2 : ℝ) ^ V)) := by
  have hu0 : (0 : ℝ) < (1 / 2 : ℝ) ^ V := by positivity
  unfold risingEncl
  split_ifs with h1 h2
  · rw [h1]; simpa using LEncl.exact toVal_one' one_pos
  · rw [h2]; simpa using hX.mono (by linarith : lam₀ ≤ lam₀ + 12 * (1 / 2 : ℝ) ^ V)
  all_goals
    dsimp only
    have hVe : (1 / 2 : ℝ) ^ (V + 1) = (1 / 2 : ℝ) ^ V / 2 := by rw [pow_succ]; ring
    set m := risingGroupSize (V + 1) i with hmdef
    have hm0 : 0 < m := by rw [hmdef]; unfold risingGroupSize; split_ifs <;> positivity
    have hadd : ∀ n : ℕ, LEncl (Encl.add (V + 1) X (Encl.nat n)) (xv + n) (lam₀ + 6 * (1 / 2 : ℝ) ^ (V + 1)) := fun n =>
      hX.add_exact (w := V + 1) (b := Encl.nat n) hu' h0 (toVal_ofAzNat_ofNat n) (toVal_ofAzNat_ofNat n) (Nat.cast_nonneg n)
    have hZ := hX.mul hu' (hadd (i - 1))
    obtain ⟨hp1, hp2⟩ := powersDown_spec hu' hZ m
    have hG := risingGroups_lencl (i := i) hu' (by positivity) (Nat.mod_lt (i / 2) hm0).le hp2 hp1 (i / 2 / m) 0 _ _ _
      (LEncl.exact toVal_one' one_pos)
    rw [Nat.div_add_mod' (i / 2) m, one_mul] at hG
    simp only [zero_add] at hG
    have hid := prod_pairs_eq xv (i := i) (by omega)
    have hi2 : (2 : ℝ) * ((i / 2 : ℕ) : ℝ) + ((i % 2 : ℕ) : ℝ) = i := by exact_mod_cast Nat.div_add_mod i 2
  · next ho =>
    rw [ite_eq_left ho] at hid
    rw [← hid]
    refine (hG.mul hu' (hadd (i / 2))).mono ?_
    rw [ho] at hi2
    rw [hVe, ← hi2]
    have := Nat.cast_nonneg (α := ℝ) (i / 2)
    push_cast
    nlinarith [mul_nonneg this hu0.le]
  · next ho =>
    rw [ite_eq_right ho, mul_one] at hid
    rw [← hid]
    refine hG.mono ?_
    rw [show i % 2 = 0 by omega, Nat.cast_zero, add_zero] at hi2
    rw [hVe, ← hi2]
    have := Nat.cast_nonneg (α := ℝ) (i / 2)
    nlinarith [mul_nonneg this hu0.le]

theorem IsEnclPos.exists_lencl {a : Encl} {x : ℝ} (h : IsEnclPos a x) : ∃ lam, 0 ≤ lam ∧ LEncl a x lam := by
  obtain ⟨l, u, hl, hu, h0, h1, h2⟩ := h
  refine ⟨Real.log (u / l), Real.log_nonneg ((one_le_div h0).mpr (h1.trans h2)), l, u, hl, hu, h0, h1, h2, ?_⟩
  rw [Real.exp_log (div_pos (by linarith) h0), mul_div_cancel₀ _ h0.ne']

/-- **The rising product** on enclosures. -/
theorem risingEncl_spec {V : ℕ} [NeZero V] (hV : 2 ≤ V) {X : Encl} {xv : ℝ} (hX : IsEnclPos X xv) (i : ℕ) :
    IsEnclPos (risingEncl V X i) (∏ j ∈ range i, (xv + j)) := by
  obtain ⟨lam, h0, h⟩ := hX.exists_lencl
  exact (risingEncl_width' ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 3 ≤ V + 1)).trans (by norm_num)) h h0 i).isEnclPos

/-- **The width of the rising product.** -/
theorem risingEncl_width [NeZero V] (hu : (1 / 2 : ℝ) ^ V ≤ 1 / 8) {X : Encl} {xv lam₀ : ℝ}
    (hX : LEncl X xv lam₀) (h0 : 0 ≤ lam₀) (i : ℕ) :
    LEncl (risingEncl V X i) (∏ j ∈ range i, (xv + j)) (i * (lam₀ + 12 * (1 / 2 : ℝ) ^ V)) :=
  risingEncl_width' ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ V)).trans hu) hX h0 i

end Azurite.AzBigExpFloat
