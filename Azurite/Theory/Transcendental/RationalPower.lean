/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Transcendental.DyadicPower
public import Mathlib.NumberTheory.Niven

@[expose] public section

/-!
# Rational parts of rational powers of Gaussian rationals

Let `x ^ n` be a Gaussian rational, `n > 0`.

* `rational_normSq`: if a part of `x` is rational and not `0`, then `|x|²` is rational.
* `irrational_parts`: if `x ^ n = z ^ m`, `m ≠ 0`, for a Gaussian rational `z` that is not on an axis or a diagonal, then
  either `x` is a Gaussian rational or both parts of `x` are irrational.
* `cosSq_of_rational_part`: if a part `|x| cos φ` is rational and not `0`, and `φ` is a rational multiple of `π`, then
  `cos² φ` is `1/4`, `1/2`, `3/4` or `1`.

The first two rest on one observation.  Let `Re x = q ≠ 0` be rational and `x ∉ ℚ(i)`, and let `x'` be another root of the
minimal polynomial of `x` over `ℚ(i)`.  This polynomial divides `X^n − x^n` and `(2q − X)^n − conj(x)^n`, so
`|x'| = |x| = |2q − x'|`.  Hence `Re x' = q` and `x' = conj x`.
-/

namespace Azurite

open Polynomial Complex

theorem I_mem_gaussField : I ∈ gaussField := ⟨0, 1, by apply Complex.ext <;> simp⟩

theorem ratCast_mem_gaussField (q : ℚ) : (q : ℂ) ∈ gaussField := ⟨q, 0, by apply Complex.ext <;> simp⟩

theorem conj_mem_gaussField {x : ℂ} (hx : x ∈ gaussField) : (starRingEnd ℂ) x ∈ gaussField := by
  obtain ⟨a, b, rfl⟩ := hx
  exact ⟨a, -b, by apply Complex.ext <;> simp⟩

/-- A real number in `ℚ(i)` is rational. -/
theorem rational_of_mem_gaussField {r : ℝ} (h : (r : ℂ) ∈ gaussField) : ∃ q : ℚ, r = q := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨a, by simpa using congrArg re h⟩

/-- The other roots of the minimal polynomial. -/
theorem root_eq_conj {x x' : ℂ} {n : ℕ} (hn : n ≠ 0) (hx : x ^ n ∈ gaussField) {q : ℚ} (hq : x.re = q)
    (hq0 : q ≠ 0) (hr : aeval x' (minpoly gaussField x) = 0) (hne : x' ≠ x) :
    x' = (starRingEnd ℂ) x ∧ x' ^ n = x ^ n := by
  have hxy : x + (starRingEnd ℂ) x = ((2 * q : ℚ) : ℂ) := by
    rw [Complex.add_conj, hq]; push_cast; rfl
  have k : ∀ f : gaussField[X], aeval x f = 0 → aeval x' f = 0 := fun f hf => by
    obtain ⟨g, rfl⟩ := minpoly.dvd gaussField x hf
    rw [map_mul, hr, zero_mul]
  -- the two powers
  have p1 : x' ^ n = x ^ n := by
    have := k (X ^ n - C ⟨x ^ n, hx⟩) (by simp [Algebra.algebraMap_eq_smul_one, Subfield.smul_def])
    simpa [sub_eq_zero, Algebra.algebraMap_eq_smul_one, Subfield.smul_def] using this
  have hy : ((starRingEnd ℂ) x) ^ n ∈ gaussField := by rw [← map_pow]; exact conj_mem_gaussField hx
  have p2 : (((2 * q : ℚ) : ℂ) - x') ^ n = ((starRingEnd ℂ) x) ^ n := by
    have := k ((C ⟨((2 * q : ℚ) : ℂ), ratCast_mem_gaussField _⟩ - X) ^ n - C ⟨((starRingEnd ℂ) x) ^ n, hy⟩) (by
      simp only [map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, Subfield.smul_def, smul_eq_mul,
        mul_one]
      rw [← hxy]; ring)
    simpa only [map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, Subfield.smul_def, smul_eq_mul,
      mul_one, sub_eq_zero] using this
  -- the absolute values
  have a1 : ‖x'‖ = ‖x‖ := by
    have := congrArg norm p1
    rw [norm_pow, norm_pow] at this
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn).mp this
  have a2 : ‖((2 * q : ℚ) : ℂ) - x'‖ = ‖x‖ := by
    have := congrArg norm p2
    rw [norm_pow, norm_pow, Complex.norm_conj] at this
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn).mp this
  have b1 := congrArg (· ^ 2) a1
  have b2 := congrArg (· ^ 2) a2
  simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, ratCast_re, ratCast_im, zero_sub] at b1 b2
  rw [hq] at b1 b2
  push_cast at b2
  have hq0' : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
  have re' : x'.re = q := by
    have : (q : ℝ) * (x'.re - q) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hq0'
    · linarith
  have im' : (x'.im - x.im) * (x'.im + x.im) = 0 := by rw [re'] at b1; nlinarith
  refine ⟨?_, p1⟩
  rcases mul_eq_zero.mp im' with h | h
  · exact absurd (Complex.ext (by rw [re', hq]) (by linarith)) hne
  · exact Complex.ext (by rw [re', conj_re, hq]) (by rw [conj_im]; linarith)

/-- If `x ∉ ℚ(i)` has a rational real part `≠ 0`, then `x ^ n` is real and `|x|²` is rational. -/
theorem of_rational_re {x : ℂ} {n : ℕ} (hn : n ≠ 0) (hx : x ^ n ∈ gaussField) (hK : x ∉ gaussField) {q : ℚ}
    (hq : x.re = q) (hq0 : q ≠ 0) : (x ^ n).im = 0 ∧ ∃ N : ℚ, normSq x = N := by
  have hint : IsIntegral gaussField x :=
    (IsIntegral.of_pow (Nat.pos_of_ne_zero hn) (by
      have := isIntegral_algebraMap (R := gaussField) (A := ℂ) (x := ⟨x ^ n, hx⟩)
      exact this))
  set μ := minpoly gaussField x with hμ
  set M := μ.map (algebraMap gaussField ℂ) with hM
  have hmon : M.Monic := (minpoly.monic hint).map _
  have hsep : M.Separable := (minpoly.irreducible hint).separable.map
  have hroot : ∀ t, t ∈ M.roots ↔ aeval t μ = 0 := fun t => by
    rw [mem_roots hmon.ne_zero, IsRoot, hM, eval_map_algebraMap]
  have hx0 : x ∈ M.roots := (hroot x).mpr (minpoly.aeval gaussField x)
  have hnd : M.roots.Nodup := nodup_roots hsep
  have hcard : M.roots.card = M.natDegree := (IsAlgClosed.splits M).natDegree_eq_card_roots.symm
  have hdeg : 2 ≤ M.natDegree := by
    rw [hM, natDegree_map]
    refine (minpoly.two_le_natDegree_iff hint).mpr ?_
    rintro ⟨y, hy⟩
    exact hK (hy ▸ y.2)
  -- another root
  obtain ⟨t, ht, hne⟩ : ∃ t ∈ M.roots, t ≠ x := by
    by_contra hc
    push Not at hc
    have := Multiset.card_le_card (Multiset.le_iff_subset hnd |>.mpr
      (fun t ht => by rw [hc t ht]; exact Multiset.mem_singleton_self x : M.roots ⊆ {x}))
    rw [Multiset.card_singleton] at this
    omega
  obtain ⟨e1, e2⟩ := root_eq_conj hn hx hq hq0 ((hroot t).mp ht) hne
  constructor
  · rw [e1, ← map_pow] at e2
    exact Complex.conj_eq_iff_im.mp e2
  · have hR : M.roots = {x, (starRingEnd ℂ) x} := by
      refine (Multiset.Nodup.ext hnd (by simp [← e1, hne.symm])).mpr fun s => ?_
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
      constructor
      · intro hs
        by_cases h : s = x
        · exact Or.inl h
        · exact Or.inr (root_eq_conj hn hx hq hq0 ((hroot s).mp hs) h).1
      · rintro (rfl | rfl)
        · exact hx0
        · rw [← e1]; exact ht
    have hc := (IsAlgClosed.splits M).coeff_zero_eq_prod_roots_of_monic hmon
    have hd : M.natDegree = 2 := by rw [← hcard, hR]; rfl
    rw [hR, hd] at hc
    simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton] at hc
    rw [Complex.mul_conj, hM, coeff_map] at hc
    exact rational_of_mem_gaussField (r := normSq x) (by
      have : ((normSq x : ℝ) : ℂ) = algebraMap gaussField ℂ (μ.coeff 0) := by rw [hc]; ring
      rw [this]; exact (μ.coeff 0).2)

/-- `−i x` has the imaginary part of `x` as its real part. -/
theorem of_rational_im {x : ℂ} {n : ℕ} (hn : n ≠ 0) (hx : x ^ n ∈ gaussField) (hK : x ∉ gaussField) {q : ℚ}
    (hq : x.im = q) (hq0 : q ≠ 0) :
    ((x ^ n).im = 0 ∨ (x ^ n).re = 0) ∧ ∃ N : ℚ, normSq x = N := by
  have hI := neg_mem I_mem_gaussField
  have h1 : (-I * x) ^ n ∈ gaussField := by rw [mul_pow]; exact mul_mem (pow_mem hI n) hx
  have h2 : -I * x ∉ gaussField := fun h => hK (by
    have := mul_mem I_mem_gaussField h
    rwa [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul] at this)
  obtain ⟨h3, N, h4⟩ := of_rational_re hn h1 h2 (q := q) (by simp [hq]) hq0
  refine ⟨?_, N, by simpa using h4⟩
  have e : (-I) ^ n = 1 ∨ (-I) ^ n = -1 ∨ (-I) ^ n = I ∨ (-I) ^ n = -I := by
    induction n with
    | zero => exact absurd rfl hn
    | succ n ih =>
      have : ∀ m : ℕ, (-I) ^ m = 1 ∨ (-I) ^ m = -1 ∨ (-I) ^ m = I ∨ (-I) ^ m = -I := fun m => by
        induction m with
        | zero => simp
        | succ m ih => rcases ih with h | h | h | h <;> rw [pow_succ, h] <;> simp
      exact this _
  rw [mul_pow] at h3
  rcases e with h | h | h | h <;> rw [h] at h3 <;> simp at h3 <;> simp [h3]

/-- **If a part of `x` is rational and not `0`, then `|x|²` is rational.** -/
theorem rational_normSq (sn : Bool) {x : ℂ} {n : ℕ} (hn : n ≠ 0) (hx : x ^ n ∈ gaussField) {q : ℚ}
    (hq : partOf sn x = q) (hq0 : q ≠ 0) : ∃ N : ℚ, normSq x = N := by
  by_cases hK : x ∈ gaussField
  · obtain ⟨a, b, rfl⟩ := hK
    exact ⟨a * a + b * b, by rw [normSq_apply]; push_cast; rfl⟩
  · cases sn
    · exact (of_rational_re hn hx hK hq hq0).2
    · exact (of_rational_im hn hx hK hq hq0).2

/-! ### Off the axes and the diagonals -/

/-- Neither on an axis nor on a diagonal. -/
def OffAxes (z : ℂ) : Prop := z.re ≠ 0 ∧ z.im ≠ 0 ∧ z.re ^ 2 ≠ z.im ^ 2

theorem OffAxes.sq {z : ℂ} (hz : z ∈ gaussField) (h : OffAxes z) : OffAxes (z ^ 2) := by
  obtain ⟨a, b, rfl⟩ := hz
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : ((⟨a, b⟩ : ℂ) ^ 2).re = (a : ℝ) ^ 2 - b ^ 2 := by simp [pow_two]
  have e2 : ((⟨a, b⟩ : ℂ) ^ 2).im = 2 * a * b := by simp [pow_two]; ring
  dsimp only at h1 h2 h3
  refine ⟨by rw [e1]; exact sub_ne_zero.mpr h3, by rw [e2]; positivity, fun h => ?_⟩
  rw [e1, e2] at h
  -- `(a² + b²)² = 2 (2ab)²`
  have h' : ((a : ℚ) ^ 2 + b ^ 2) ^ 2 = 2 * (2 * a * b) ^ 2 := by
    have : ((a : ℝ) ^ 2 + b ^ 2) ^ 2 = 2 * (2 * a * b) ^ 2 := by linear_combination h
    exact_mod_cast this
  have ha : a ≠ 0 := by exact_mod_cast h1
  have hb : b ≠ 0 := by exact_mod_cast h2
  have h2ab : 2 * a * b ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero ha) hb
  have h4 : ((a ^ 2 + b ^ 2) / (2 * a * b)) ^ 2 = 2 := by
    rw [div_pow, h', mul_div_assoc, div_self (pow_ne_zero 2 h2ab), mul_one]
  have h5 : (((|(a ^ 2 + b ^ 2) / (2 * a * b)| : ℚ)) : ℝ) = √2 := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by exact_mod_cast abs_nonneg _), ← pow_two]
    have : |(a ^ 2 + b ^ 2) / (2 * a * b)| ^ 2 = 2 := by rw [sq_abs, h4]
    exact_mod_cast this.symm
  exact irrational_sqrt_two ⟨_, h5⟩

theorem OffAxes.two_pow {z : ℂ} (hz : z ∈ gaussField) (h : OffAxes z) (k : ℕ) : OffAxes (z ^ 2 ^ k) := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [pow_succ, pow_mul]; exact ih.sq (pow_mem hz _)

theorem I_pow_odd (j : ℕ) : I ^ (2 * j + 1) = I ∨ I ^ (2 * j + 1) = -I := by
  rw [pow_succ, pow_mul, I_sq]
  rcases neg_one_pow_eq_or ℂ j with h | h <;> rw [h] <;> simp

/-- No power `z ^ m`, `m ≠ 0`, is on an axis. -/
theorem OffAxes.pow {z : ℂ} (hz : z ∈ gaussField) (h : OffAxes z) {m : ℕ} (hm : m ≠ 0) :
    (z ^ m).re ≠ 0 ∧ (z ^ m).im ≠ 0 := by
  obtain ⟨k, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm
  have ho' : o % 2 = 1 := Nat.odd_iff.mp ho
  rw [pow_mul]
  have h1 := h.two_pow hz k
  obtain ⟨a, b, he⟩ := pow_mem hz (2 ^ k)
  rw [he] at h1 ⊢
  have ha : a ≠ 0 := fun hc => h1.1 (by simp [hc])
  have hb : b ≠ 0 := fun hc => h1.2.1 (by simp [hc])
  refine ⟨fun hc => ?_, im_pow_ne_zero_of_odd hb ho'⟩
  -- multiply by `i`
  have h2 := im_pow_ne_zero_of_odd (a := -b) ha ho'
  have e : (⟨((-b : ℚ) : ℝ), a⟩ : ℂ) = I * ⟨a, b⟩ := by apply Complex.ext <;> simp
  rw [e, mul_pow] at h2
  obtain ⟨j, rfl⟩ : ∃ j, o = 2 * j + 1 := ⟨o / 2, by omega⟩
  refine h2 ?_
  rcases I_pow_odd j with h | h <;> rw [h] <;> simp [hc]

/-- **Off the axes and the diagonals** the parts of an algebraic power are both irrational, unless it is in `ℚ(i)`. -/
theorem irrational_parts (sn : Bool) {x z : ℂ} {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (hz : z ∈ gaussField)
    (h : OffAxes z) (hx : x ^ n = z ^ m) (hK : x ∉ gaussField) : Irrational (partOf sn x) := by
  obtain ⟨h1, h2⟩ := h.pow hz hm
  rw [← hx] at h1 h2
  have hxn : x ^ n ∈ gaussField := by rw [hx]; exact pow_mem hz m
  rintro ⟨q, hq⟩
  by_cases hq0 : q = 0
  · -- a zero part: `x²` is real
    rw [hq0, Rat.cast_zero] at hq
    have hr : ∃ r : ℝ, x = r ∨ x = r * I := by
      cases sn
      · exact ⟨x.im, Or.inr (Complex.ext (by simpa [partOf] using hq.symm) (by simp))⟩
      · exact ⟨x.re, Or.inl (Complex.ext (by simp) (by simpa [partOf] using hq.symm))⟩
    obtain ⟨r, rfl | rfl⟩ := hr
    · exact h2 (by rw [← ofReal_pow, ofReal_im])
    · rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
      · exact h2 (by
          rw [mul_pow, pow_mul I, I_sq, ← ofReal_pow, show ((-1 : ℂ)) ^ j = (((-1 : ℝ) ^ j : ℝ) : ℂ) by push_cast; rfl,
            ← ofReal_mul, ofReal_im])
      · exact h1 (by
          rw [mul_pow, ← ofReal_pow]
          rcases I_pow_odd j with h | h <;> rw [h] <;> simp [-ofReal_pow])
  · cases sn
    · exact h2 (of_rational_re hn hxn hK hq.symm hq0).1
    · exact (of_rational_im hn hxn hK hq.symm hq0).1.elim h2 h1

/-! ### On an axis or a diagonal -/

/-- **The squares of the possible cosines.**  Let `x ^ n ∈ ℚ(i)` and let `|x| c` be a rational part of `x` that is not `0`, where
`2c² − 1` is the cosine of a rational multiple of `π`.  Then `|x|²` is rational and `c²` is `1/4`, `1/2`, `3/4` or `1`. -/
theorem cosSq_of_rational_part (sn : Bool) {x : ℂ} {n : ℕ} (hn : n ≠ 0) (hx : x ^ n ∈ gaussField) {c ψ : ℝ}
    (hc : partOf sn x = ‖x‖ * c) (hψ : ∃ r : ℚ, ψ = r * Real.pi) (hcψ : Real.cos ψ = 2 * c ^ 2 - 1) {q : ℚ}
    (hq : partOf sn x = q) (hq0 : q ≠ 0) :
    (∃ N : ℚ, ‖x‖ ^ 2 = N) ∧ (c ^ 2 = 1 / 4 ∨ c ^ 2 = 1 / 2 ∨ c ^ 2 = 3 / 4 ∨ c ^ 2 = 1) := by
  obtain ⟨N, hN⟩ := rational_normSq sn hn hx hq hq0
  rw [Complex.normSq_eq_norm_sq] at hN
  refine ⟨⟨N, hN⟩, ?_⟩
  have h1 : (q : ℝ) ^ 2 = N * c ^ 2 := by rw [← hq, hc, mul_pow, hN]
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
  have hN0 : (N : ℝ) ≠ 0 := fun h => by
    rw [h, zero_mul] at h1; exact hq' (pow_eq_zero_iff two_ne_zero |>.mp h1)
  have hc2 : c ^ 2 = q ^ 2 / N := by rw [h1, mul_div_cancel_left₀ _ hN0]
  have hc0 : c ^ 2 ≠ 0 := by rw [hc2]; positivity
  have h2 := niven hψ ⟨2 * (q ^ 2 / N) - 1, by rw [hcψ, hc2]; push_cast; rfl⟩
  rw [hcψ] at h2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
  rcases h2 with h | h | h | h | h
  · exact absurd (by linarith) hc0
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inr (Or.inr (Or.inr (by linarith)))

end Azurite
