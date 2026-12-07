/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.RandomPositiveNaturals

@[expose] public section

/-!
# Random naturals in a range to infinity

Malachite's `random_natural_range_to_infinity(a, m)` (`malachite-nz`): with `B` the bit length
of `a`, a bit length `b ≥ B` from the geometric distribution on `B, B + 1, …` with mean `m > B`;
then, if `b = B`, a natural chosen uniformly from `[a, 2^B)`, and otherwise a natural chosen
uniformly among those with `b` bits. This is `randomNaturalRangeToInfinity a m`.

Write `μ = m − B` (`excessBits`) and `ρ = μ/(1 + μ)`.

* **Probabilities**: `P(n) = 0` for `n < a` (`real_singleton_of_lt`),
  `P(n) = 1/((1 + μ)(2^B − a))` for `a ≤ n < 2^B` (`real_singleton_first`), and
  `P(n) = ρ^(k+1)/((1 + μ) 2^(B+k))` for `n` with `B + k + 1` bits (`real_singleton_of_bits`).
  The modes are exactly the naturals in `[a, 2^B)` (`isMode_iff`).
* **The tail** (`measureReal_ge_two_pow`): `P(X ≥ 2^(B+k)) = ρ^(k+1)`.
* **Which moments exist** (`integrable_pow_iff`): `E[X^p]` is finite exactly when `ρ 2^p < 1`.
  The mean exists exactly when `μ < 1`, that is, `m < B + 1` (`integrable_natVal_iff`).
* **The mean**, for `μ < 1` (`mean_eq`):
  `(a + 2^B − 1 − μ + 3 · 2^B μ/(1 − μ)) / (2 (1 + μ))`.
* **Medians**. For `μ ≤ 1` the median lies in the first block (`isMedian_iff_of_le_one`): the
  medians are the reals in `[a + ⌈c⌉ − 1, a + ⌊c⌋]` with `c = (1 + μ)(2^B − a)/2`. For `μ > 1`
  (`isMedian_iff_of_one_lt`), with `k = ⌈log 2 / log(1 + 1/μ)⌉ − 2` and
  `c = (ρ^(k+1) − 1/2)(1 + μ) 2^(B+k)/ρ^(k+1)`, they are the reals in
  `[2^(B+k) + ⌈c⌉ − 1, 2^(B+k) + ⌊c⌋]`.

The medians come from `isMedian_iff_of_linear`: the medians of a distribution on the naturals
whose distribution function is linear on a block containing the level `1/2`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Azurite.Probability

open GeometricZero

/-- **Medians from a linear piece of the distribution function.** If `P(X < L + i) = s + i q`
for `0 ≤ i ≤ N`, the level `1/2` is reached at `i = c` with `0 < c ≤ N`, and
`P(X < L + N + 1) > 1/2`, the medians are exactly the reals in `[L + ⌈c⌉ − 1, L + ⌊c⌋]`. -/
theorem isMedian_iff_of_linear {P : Measure ℕ} [IsProbabilityMeasure P] (L N : ℕ) (s q c : ℝ)
    (hq : 0 < q) (hc0 : 0 < c) (hcN : c ≤ N) (hcq : s + c * q = 1 / 2)
    (hbin : ∀ i : ℕ, i ≤ N → P.real {n | n < L + i} = s + i * q)
    (hG2 : 1 / 2 < P.real {n | n < L + N + 1}) (t : ℝ) :
    IsMedian natVal P t ↔ (L : ℝ) + ⌈c⌉ - 1 ≤ t ∧ t ≤ L + ⌊c⌋ := by
  set G : ℕ → ℝ := fun x => P.real {n | n < x} with hG
  have hmono : ∀ x y : ℕ, x ≤ y → G x ≤ G y := fun x y hxy =>
    measureReal_mono fun n (hn : n < x) => lt_of_lt_of_le hn hxy
  have hG0 : G L = s := by simpa using hbin 0 (Nat.zero_le _)
  have hGN : G (L + N) = s + N * q := hbin N le_rfl
  have hcNq : c * q ≤ N * q := mul_le_mul_of_nonneg_right hcN hq.le
  have hcq0 : 0 < c * q := mul_pos hc0 hq
  have hA : ∀ x : ℕ, 1 / 2 ≤ G x ↔ c ≤ (x : ℝ) - L := by
    intro x
    rcases Nat.lt_or_ge L x with hx | hx
    · rcases Nat.lt_or_ge (L + N) x with hx2 | hx2
      · have h := hmono _ _ hx2.le
        have hxr : ((L + N : ℕ) : ℝ) < x := by exact_mod_cast hx2
        push_cast at hxr
        constructor
        · intro _; linarith
        · intro _; rw [hGN] at h; linarith
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hx.le
        rw [show G (L + i) = s + i * q from hbin i (by omega)]
        push_cast
        rw [add_sub_cancel_left]
        constructor
        · intro h
          have : c * q ≤ i * q := by linarith
          exact le_of_mul_le_mul_right this hq
        · intro h
          have : c * q ≤ i * q := mul_le_mul_of_nonneg_right h hq.le
          linarith
    · have h := hmono _ _ hx
      have hxr : (x : ℝ) ≤ L := by exact_mod_cast hx
      rw [hG0] at h
      constructor
      · intro _; linarith
      · intro _; linarith
  have hB : ∀ x : ℕ, G x ≤ 1 / 2 ↔ (x : ℝ) - L ≤ c := by
    intro x
    rcases Nat.lt_or_ge L x with hx | hx
    · rcases Nat.lt_or_ge (L + N) x with hx2 | hx2
      · have h := hmono _ _ (show L + N + 1 ≤ x from hx2)
        have hxr : ((L + N + 1 : ℕ) : ℝ) ≤ x := by exact_mod_cast hx2
        push_cast at hxr
        constructor
        · intro _; linarith
        · intro _; linarith
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hx.le
        rw [show G (L + i) = s + i * q from hbin i (by omega)]
        push_cast
        rw [add_sub_cancel_left]
        constructor
        · intro h
          have : i * q ≤ c * q := by linarith
          exact le_of_mul_le_mul_right this hq
        · intro h
          have : i * q ≤ c * q := mul_le_mul_of_nonneg_right h hq.le
          linarith
    · have h := hmono _ _ hx
      have hxr : (x : ℝ) ≤ L := by exact_mod_cast hx
      rw [hG0] at h
      constructor
      · intro _; linarith
      · intro _; linarith
  have h2inv : ∀ S : Set ℕ, (2⁻¹ : ℝ≥0∞) ≤ P S ↔ 1 / 2 ≤ P.real S := by
    intro S
    rw [← ofReal_measureReal, show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp,
      ENNReal.ofReal_le_ofReal_iff measureReal_nonneg]
  unfold IsMedian
  rw [h2inv, h2inv]
  have hceil : (1 : ℤ) ≤ ⌈c⌉ := Int.one_le_ceil_iff.mpr hc0
  rcases lt_or_ge t 0 with ht | ht
  · have hempty : {n : ℕ | natVal n ≤ t} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, natVal]
      exact lt_of_lt_of_le ht (Nat.cast_nonneg n)
    rw [hempty, measureReal_empty]
    have h1' : (1 : ℝ) ≤ ⌈c⌉ := by exact_mod_cast hceil
    have h2' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    constructor
    · rintro ⟨h, -⟩; norm_num at h
    · rintro ⟨h, -⟩; linarith
  · have hle : {n : ℕ | natVal n ≤ t} = {n | n < ⌊t⌋₊ + 1} := by
      ext n
      simp only [Set.mem_ofPred_eq, natVal, Nat.lt_succ_iff]
      exact (Nat.le_floor_iff ht).symm
    have hge : {n : ℕ | t ≤ natVal n} = {n | n < ⌈t⌉₊}ᶜ := by
      ext n
      simp only [Set.mem_ofPred_eq, natVal, Set.mem_compl_iff, not_lt]
      exact Nat.ceil_le.symm
    rw [hle, hge, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
    have hfl : ((⌊t⌋₊ : ℕ) : ℝ) = ((⌊t⌋ : ℤ) : ℝ) := natCast_floor_eq_intCast_floor ht
    have hcl : ((⌈t⌉₊ : ℕ) : ℝ) = ((⌈t⌉ : ℤ) : ℝ) := natCast_ceil_eq_intCast_ceil ht
    have hAt := hA (⌊t⌋₊ + 1)
    have hBt := hB ⌈t⌉₊
    simp only [hG] at hAt hBt
    rw [hAt, show (1 : ℝ) / 2 ≤ 1 - P.real {n | n < ⌈t⌉₊} ↔ P.real {n | n < ⌈t⌉₊} ≤ 1 / 2 by
        constructor <;> intro h <;> linarith,
      hBt]
    push_cast
    rw [hfl, hcl]
    constructor
    · rintro ⟨ha, hb⟩
      constructor
      · have : (⌈c⌉ : ℤ) ≤ ⌊t⌋ + 1 - L := Int.ceil_le.mpr (by push_cast; linarith)
        have h3 : ((L + ⌈c⌉ - 1 : ℤ) : ℝ) ≤ t := Int.le_floor.mp (by omega)
        push_cast at h3
        linarith
      · have : (⌈t⌉ : ℤ) - L ≤ ⌊c⌋ := Int.le_floor.mpr (by push_cast; linarith)
        have h3 : t ≤ ((L + ⌊c⌋ : ℤ) : ℝ) := Int.ceil_le.mp (by omega)
        push_cast at h3
        linarith
    · rintro ⟨ha, hb⟩
      constructor
      · have h3 : (L + ⌈c⌉ - 1 : ℤ) ≤ ⌊t⌋ := Int.le_floor.mpr (by push_cast; linarith)
        have h4 : c ≤ ((⌊t⌋ + 1 - L : ℤ) : ℝ) := Int.ceil_le.mp (by omega)
        push_cast at h4
        linarith
      · have h3 : ⌈t⌉ ≤ (L + ⌊c⌋ : ℤ) := Int.ceil_le.mpr (by push_cast; linarith)
        have h4 : ((⌈t⌉ - L : ℤ) : ℝ) ≤ c := Int.le_floor.mp (by omega)
        push_cast at h4
        linarith

/-- The uniform distribution on a non-empty finite set gives mass `1` to a set containing it. -/
theorem uniformOfFinset_eq_one {S : Finset ℕ} (hS : S.Nonempty) {s : Set ℕ}
    (h : ∀ n ∈ S, n ∈ s) : Measure.uniformOfFinset S s = 1 := by
  have hc : (#S : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hS).ne'
  rw [← lintegral_indicator_one MeasurableSet.of_discrete,
    lintegral_uniformOfFinset,
    Finset.sum_congr rfl fun n hn => by rw [Set.indicator_of_mem (h n hn), Pi.one_apply],
    Finset.sum_const, nsmul_eq_mul, mul_one, ENNReal.div_self hc (by simp)]

/-- The uniform distribution on a finite set gives mass `0` to a set disjoint from it. -/
theorem uniformOfFinset_eq_zero {S : Finset ℕ} {s : Set ℕ}
    (h : ∀ n ∈ S, n ∉ s) : Measure.uniformOfFinset S s = 0 := by
  rw [← lintegral_indicator_one MeasurableSet.of_discrete,
    lintegral_uniformOfFinset,
    Finset.sum_eq_zero fun n hn => by rw [Set.indicator_of_notMem (h n hn)],
    ENNReal.zero_div]

/-- The naturals that can be generated once the bit length `b` has been chosen: `[a, 2^b)` when
`b` is the bit length of `a`, and all naturals with `b` bits otherwise. -/
def rangeBitsFinset (a b : ℕ) : Finset ℕ :=
  if b = Nat.size a then Finset.Ico a (2 ^ b) else bitLengthFinset b

/-- The mean bit length in excess of the bit length of `a`: `μ = m − B`. -/
noncomputable def excessBits (a : ℕ) (m : ℝ≥0) : ℝ≥0 := m - Nat.size a

/-- The geometric distribution on `B, B + 1, …` with mean `B + μ`. -/
noncomputable def geometricFrom (B : ℕ) (μ : ℝ≥0) : Measure ℕ := (geometricZero μ).map (· + B)

/-- Malachite's `random_natural_range_to_infinity(a, m)`, with mean bit length `m` above the
bit length `B` of `a`: the bit length is geometric on `B, B + 1, …` with mean `m`; a natural
of bit length `B` is uniform in `[a, 2^B)`, and one of a greater bit length is uniform among
the naturals of that bit length. -/
noncomputable def randomNaturalRangeToInfinity (a : ℕ) (m : ℝ≥0) : Measure ℕ :=
  (geometricFrom (Nat.size a) (excessBits a m)).bind fun b =>
    Measure.uniformOfFinset (rangeBitsFinset a b)

theorem coe_excessBits {a : ℕ} {m : ℝ≥0} (h : (Nat.size a : ℝ≥0) ≤ m) :
    (excessBits a m : ℝ) = m - Nat.size a := by
  rw [excessBits, NNReal.coe_sub h, NNReal.coe_natCast]

theorem rangeBitsFinset_zero_add (a : ℕ) :
    rangeBitsFinset a (0 + Nat.size a) = Finset.Ico a (2 ^ Nat.size a) := by
  rw [Nat.zero_add, rangeBitsFinset, ite_eq_left rfl]

theorem rangeBitsFinset_succ_add (a k : ℕ) :
    rangeBitsFinset a (k + 1 + Nat.size a)
      = Finset.Ico (2 ^ (k + Nat.size a)) (2 ^ (k + 1 + Nat.size a)) := by
  rw [rangeBitsFinset, ite_eq_right (by omega),
    show k + 1 + Nat.size a = (k + Nat.size a) + 1 by omega]
  rfl

theorem mem_rangeBitsFinset {a b n : ℕ} :
    n ∈ rangeBitsFinset a b ↔ Nat.size n = b ∧ (b = Nat.size a → a ≤ n) := by
  unfold rangeBitsFinset
  split_ifs with hb
  · subst hb
    rw [Finset.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨le_antisymm (Nat.size_le.mpr h2) (Nat.size_le_size h1), fun _ => h1⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h2 rfl, ?_⟩
      rw [← h1]
      exact Nat.lt_size_self n
  · rw [mem_bitLengthFinset]
    exact ⟨fun h => ⟨h, fun h' => absurd h' hb⟩, fun h => h.1⟩

theorem rangeBitsFinset_nonempty (a b : ℕ) : (rangeBitsFinset a b).Nonempty := by
  unfold rangeBitsFinset
  split_ifs with hb
  · subst hb
    exact ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_size_self a⟩⟩
  · exact bitLengthFinset_nonempty b

instance (a b : ℕ) : IsProbabilityMeasure (Measure.uniformOfFinset (rangeBitsFinset a b)) :=
  ⟨uniformOfFinset_eq_one (rangeBitsFinset_nonempty a b) fun _ _ => Set.mem_univ _⟩

instance (B : ℕ) (μ : ℝ≥0) : IsProbabilityMeasure (geometricFrom B μ) := by
  unfold geometricFrom; infer_instance

namespace RandomNaturalRangeToInfinity

variable {a : ℕ} {m : ℝ≥0}

instance : IsProbabilityMeasure (randomNaturalRangeToInfinity a m) := by
  constructor
  unfold randomNaturalRangeToInfinity
  rw [Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]
  simp

/-- Probabilities as an average over the excess bit length `k`. -/
theorem measure_apply (s : Set ℕ) :
    randomNaturalRangeToInfinity a m s
      = ∫⁻ k, Measure.uniformOfFinset (rangeBitsFinset a (k + Nat.size a)) s
          ∂(geometricZero (excessBits a m)) := by
  unfold randomNaturalRangeToInfinity geometricFrom
  rw [Measure.bind_apply MeasurableSet.of_discrete (measurable_of_countable _).aemeasurable,
    lintegral_map (measurable_of_countable _) (measurable_of_countable _)]

/-- Expectations of a non-negative function: the mean over the excess bit length `k` of the
average over the naturals that can be generated with that bit length. -/
theorem lintegral_eq (f : ℕ → ℝ≥0∞) :
    ∫⁻ n, f n ∂(randomNaturalRangeToInfinity a m)
      = ∑' k, (∑ n ∈ rangeBitsFinset a (k + Nat.size a), f n)
          / #(rangeBitsFinset a (k + Nat.size a))
          * ENNReal.ofReal (ratio (excessBits a m) ^ k / (1 + (excessBits a m : ℝ))) := by
  unfold randomNaturalRangeToInfinity geometricFrom
  rw [Measure.lintegral_bind (measurable_of_countable _).aemeasurable
      (measurable_of_countable f).aemeasurable,
    lintegral_map (measurable_of_countable _) (measurable_of_countable _), lintegral_countable']
  refine tsum_congr fun k => ?_
  rw [lintegral_uniformOfFinset, GeometricZero.measure_singleton]

theorem notMem_of_lt {n : ℕ} (hn : n < a) (k : ℕ) : n ∉ rangeBitsFinset a (k + Nat.size a) := by
  intro h
  obtain ⟨h1, h2⟩ := mem_rangeBitsFinset.mp h
  have := Nat.size_le_size hn.le
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact absurd (h2 (Nat.zero_add _)) (not_le.mpr hn)
  · omega

/-- **Nothing below `a` is generated.** -/
theorem measure_lt : randomNaturalRangeToInfinity a m {n | n < a} = 0 := by
  rw [measure_apply, lintegral_congr fun k =>
    uniformOfFinset_eq_zero fun n hn (h : n < a) => notMem_of_lt h k hn, lintegral_zero]

theorem real_singleton_of_lt {n : ℕ} (hn : n < a) :
    (randomNaturalRangeToInfinity a m).real {n} = 0 := by
  rw [measureReal_def, measure_mono_null (Set.singleton_subset_iff.mpr hn) measure_lt,
    ENNReal.toReal_zero]

/-- The probability of a natural that can be generated with excess bit length `k`. -/
theorem real_singleton_of_mem {n k : ℕ} (h : n ∈ rangeBitsFinset a (k + Nat.size a)) :
    (randomNaturalRangeToInfinity a m).real {n}
      = ratio (excessBits a m) ^ k / (1 + (excessBits a m : ℝ))
        / #(rangeBitsFinset a (k + Nat.size a)) := by
  have h0 := ratio_nonneg (excessBits a m)
  have h1 := one_add_pos (excessBits a m)
  rw [measureReal_def, measure_apply, lintegral_countable', tsum_eq_single k]
  · rw [Measure.uniformOfFinset_apply_singleton_of_mem h, GeometricZero.measure_singleton,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity)]
    ring
  · intro k' hk'
    rw [Measure.uniformOfFinset_apply_singleton_of_notMem (fun h' => hk' (by
      have := (mem_rangeBitsFinset.mp h).1
      have := (mem_rangeBitsFinset.mp h').1
      omega)), zero_mul]

/-- **The probability of `n` in `[a, 2^B)`**: `1/((1 + μ)(2^B − a))`. -/
theorem real_singleton_first {n : ℕ} (h1 : a ≤ n) (h2 : n < 2 ^ Nat.size a) :
    (randomNaturalRangeToInfinity a m).real {n}
      = 1 / ((1 + (excessBits a m : ℝ)) * (2 ^ Nat.size a - a)) := by
  have hmem : n ∈ rangeBitsFinset a (0 + Nat.size a) := by
    rw [rangeBitsFinset_zero_add]; exact Finset.mem_Ico.mpr ⟨h1, h2⟩
  rw [real_singleton_of_mem hmem, rangeBitsFinset_zero_add, Nat.card_Ico,
    Nat.cast_sub (Nat.lt_size_self a).le]
  push_cast
  rw [pow_zero, div_div]

/-- **The probability of `n` with `B + k + 1` bits**: `ρ^(k+1)/((1 + μ) 2^(B+k))`. -/
theorem real_singleton_of_bits {n : ℕ} (k : ℕ) (h1 : 2 ^ (k + Nat.size a) ≤ n)
    (h2 : n < 2 ^ (k + 1 + Nat.size a)) :
    (randomNaturalRangeToInfinity a m).real {n}
      = ratio (excessBits a m) ^ (k + 1)
        / ((1 + (excessBits a m : ℝ)) * 2 ^ (k + Nat.size a)) := by
  have hmem : n ∈ rangeBitsFinset a (k + 1 + Nat.size a) := by
    rw [rangeBitsFinset_succ_add]; exact Finset.mem_Ico.mpr ⟨h1, h2⟩
  rw [real_singleton_of_mem hmem, rangeBitsFinset_succ_add, Nat.card_Ico,
    show 2 ^ (k + 1 + Nat.size a) - 2 ^ (k + Nat.size a) = 2 ^ (k + Nat.size a) by
      rw [show k + 1 + Nat.size a = (k + Nat.size a) + 1 by omega, pow_succ]; omega]
  push_cast
  rw [div_div]

/-- **The tail**: `P(X ≥ 2^(B+k)) = ρ^(k+1)`. -/
theorem measureReal_ge_two_pow (k : ℕ) :
    (randomNaturalRangeToInfinity a m).real {n | 2 ^ (k + Nat.size a) ≤ n}
      = ratio (excessBits a m) ^ (k + 1) := by
  have hk : ∀ k' : ℕ, Measure.uniformOfFinset (rangeBitsFinset a (k' + Nat.size a))
      {n | 2 ^ (k + Nat.size a) ≤ n} = ({k' : ℕ | k + 1 ≤ k'}).indicator (1 : ℕ → ℝ≥0∞) k' := by
    intro k'
    by_cases hb : k + 1 ≤ k'
    · rw [Set.indicator_of_mem hb, Pi.one_apply]
      refine uniformOfFinset_eq_one (rangeBitsFinset_nonempty _ _) fun n hn => ?_
      rw [Set.mem_ofPred_eq, ← Nat.lt_size, (mem_rangeBitsFinset.mp hn).1]
      omega
    · rw [Set.indicator_of_notMem hb]
      refine uniformOfFinset_eq_zero fun n hn => ?_
      rw [Set.mem_ofPred_eq, ← Nat.lt_size, (mem_rangeBitsFinset.mp hn).1]
      omega
  rw [measureReal_def, measure_apply, lintegral_congr hk,
    lintegral_indicator_one MeasurableSet.of_discrete, ← measureReal_def,
    GeometricZero.measureReal_ge]

/-- **The distribution function on the first block** is linear: for `0 ≤ i ≤ 2^B − a`,
`P(X < a + i) = i/((1 + μ)(2^B − a))`. -/
theorem measureReal_lt_first : ∀ i : ℕ, i ≤ 2 ^ Nat.size a - a →
    (randomNaturalRangeToInfinity a m).real {n | n < a + i}
      = 0 + i * (1 / ((1 + (excessBits a m : ℝ)) * (2 ^ Nat.size a - a)))
  | 0, _ => by
    rw [Nat.add_zero, measureReal_def, measure_lt]; simp
  | i + 1, hi => by
    rw [show {n : ℕ | n < a + (i + 1)} = {n | n < a + i} ∪ {a + i} by
      ext n; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]; omega,
      measureReal_union (by simp) (measurableSet_singleton _),
      measureReal_lt_first i (by omega),
      real_singleton_first (by omega) (by have := Nat.lt_size_self a; omega)]
    push_cast
    ring

/-- **The distribution function inside a later binade** is linear: for `0 ≤ i ≤ 2^(B+k)`,
`P(X < 2^(B+k) + i) = 1 − ρ^(k+1) + i ρ^(k+1)/((1 + μ) 2^(B+k))`. -/
theorem measureReal_lt_of_bits (k : ℕ) : ∀ i : ℕ, i ≤ 2 ^ (k + Nat.size a) →
    (randomNaturalRangeToInfinity a m).real {n | n < 2 ^ (k + Nat.size a) + i}
      = 1 - ratio (excessBits a m) ^ (k + 1) + i * (ratio (excessBits a m) ^ (k + 1)
        / ((1 + (excessBits a m : ℝ)) * 2 ^ (k + Nat.size a)))
  | 0, _ => by
    rw [show {n : ℕ | n < 2 ^ (k + Nat.size a) + 0} = {n | 2 ^ (k + Nat.size a) ≤ n}ᶜ by
      ext n; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]; omega,
      probReal_compl_eq_one_sub MeasurableSet.of_discrete, measureReal_ge_two_pow]
    simp
  | i + 1, hi => by
    rw [show {n : ℕ | n < 2 ^ (k + Nat.size a) + (i + 1)}
        = {n | n < 2 ^ (k + Nat.size a) + i} ∪ {2 ^ (k + Nat.size a) + i} by
      ext n; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]; omega,
      measureReal_union (by simp) (measurableSet_singleton _),
      measureReal_lt_of_bits k i (by omega),
      real_singleton_of_bits k (by omega) (by
        rw [show k + 1 + Nat.size a = (k + Nat.size a) + 1 by omega, pow_succ]; omega)]
    push_cast
    ring

theorem two_pow_sub_pos (a : ℕ) : (0 : ℝ) < 2 ^ Nat.size a - a := by
  have : (a : ℝ) < 2 ^ Nat.size a := by exact_mod_cast Nat.lt_size_self a
  linarith

theorem exists_bits {n : ℕ} (h : 2 ^ Nat.size a ≤ n) :
    ∃ k, 2 ^ (k + Nat.size a) ≤ n ∧ n < 2 ^ (k + 1 + Nat.size a) := by
  have h1 : Nat.size a < Nat.size n := Nat.lt_size.mpr h
  refine ⟨Nat.size n - Nat.size a - 1, Nat.lt_size.mp (by omega), ?_⟩
  rw [show Nat.size n - Nat.size a - 1 + 1 + Nat.size a = Nat.size n by omega]
  exact Nat.lt_size_self n

/-- Naturals from `2^B` on are strictly less likely than those in `[a, 2^B)`. -/
theorem real_singleton_lt {n : ℕ} (h : 2 ^ Nat.size a ≤ n) :
    (randomNaturalRangeToInfinity a m).real {n}
      < 1 / ((1 + (excessBits a m : ℝ)) * (2 ^ Nat.size a - a)) := by
  have h0 := ratio_nonneg (excessBits a m)
  have h1 := ratio_lt_one (excessBits a m)
  have hp := one_add_pos (excessBits a m)
  have hD := two_pow_sub_pos a
  obtain ⟨k, hk1, hk2⟩ := exists_bits h
  have hx : ratio (excessBits a m) ^ (k + 1) < 1 := pow_lt_one₀ h0 h1 (by omega)
  have hDE : (2 : ℝ) ^ Nat.size a - a ≤ 2 ^ (k + Nat.size a) := by
    have : (2 : ℝ) ^ Nat.size a ≤ 2 ^ (k + Nat.size a) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    linarith
  rw [real_singleton_of_bits k hk1 hk2, div_lt_div_iff₀ (by positivity) (mul_pos hp hD)]
  have e1 := mul_lt_mul_of_pos_right hx (mul_pos hp hD)
  have e2 := mul_le_mul_of_nonneg_left hDE hp.le
  linarith

/-- **The modes** are exactly the naturals in `[a, 2^B)`. -/
theorem isMode_iff (n : ℕ) :
    IsMode (randomNaturalRangeToInfinity a m) n ↔ a ≤ n ∧ n < 2 ^ Nat.size a := by
  have hp := one_add_pos (excessBits a m)
  have hD := two_pow_sub_pos a
  have hpos : 0 < 1 / ((1 + (excessBits a m : ℝ)) * (2 ^ Nat.size a - a)) := by positivity
  have hreal : ∀ x y : ℕ,
      randomNaturalRangeToInfinity a m {x} ≤ randomNaturalRangeToInfinity a m {y}
      ↔ (randomNaturalRangeToInfinity a m).real {x} ≤ (randomNaturalRangeToInfinity a m).real {y} :=
    fun x y => (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).symm
  have ha := real_singleton_first (m := m) (le_refl a) (Nat.lt_size_self a)
  constructor
  · intro h
    have h' := (hreal _ _).mp (h a)
    rw [ha] at h'
    by_contra hn
    rcases Nat.lt_or_ge n a with h1 | h1
    · rw [real_singleton_of_lt h1] at h'; linarith
    · have := real_singleton_lt (a := a) (m := m) (n := n) (by
        have : ¬n < 2 ^ Nat.size a := fun h => hn ⟨h1, h⟩
        omega)
      linarith
  · rintro ⟨h1, h2⟩ y
    rw [hreal, real_singleton_first h1 h2]
    rcases Nat.lt_or_ge y a with hy | hy
    · rw [real_singleton_of_lt hy]; exact hpos.le
    · rcases Nat.lt_or_ge y (2 ^ Nat.size a) with hy2 | hy2
      · rw [real_singleton_first hy hy2]
      · exact (real_singleton_lt hy2).le

/-! ### Medians -/

/-- **The medians, when the mean bit length exceeds `B` by at most `1`**: the reals in
`[a + ⌈c⌉ − 1, a + ⌊c⌋]` with `c = (1 + μ)(2^B − a)/2`. -/
theorem isMedian_iff_of_le_one (hμ : excessBits a m ≤ 1) (t : ℝ) :
    IsMedian natVal (randomNaturalRangeToInfinity a m) t ↔
      (a : ℝ) + ⌈(1 + (excessBits a m : ℝ)) * (2 ^ Nat.size a - a) / 2⌉ - 1 ≤ t ∧
        t ≤ a + ⌊(1 + (excessBits a m : ℝ)) * (2 ^ Nat.size a - a) / 2⌋ := by
  have hp := one_add_pos (excessBits a m)
  have hD := two_pow_sub_pos a
  have h0 := ratio_nonneg (excessBits a m)
  have hμ' : (excessBits a m : ℝ) ≤ 1 := by exact_mod_cast hμ
  have hN : ((2 ^ Nat.size a - a : ℕ) : ℝ) = 2 ^ Nat.size a - a := by
    rw [Nat.cast_sub (Nat.lt_size_self a).le]; push_cast; rfl
  refine isMedian_iff_of_linear a (2 ^ Nat.size a - a) 0
    (1 / ((1 + (excessBits a m : ℝ)) * (2 ^ Nat.size a - a))) _ (by positivity) (by positivity)
    ?_ ?_ measureReal_lt_first ?_ t
  · rw [hN]
    have := mul_le_mul_of_nonneg_right (show 1 + (excessBits a m : ℝ) ≤ 2 by linarith) hD.le
    linarith
  · field_simp
    ring
  · have hρ : ratio (excessBits a m) ≤ 1 / 2 := by
      unfold ratio; rw [div_le_iff₀ hp]; linarith
    have h1 := measureReal_lt_of_bits (a := a) (m := m) 0 1 (Nat.one_le_two_pow)
    rw [show a + (2 ^ Nat.size a - a) + 1 = 2 ^ (0 + Nat.size a) + 1 by
      have := Nat.lt_size_self a; rw [Nat.zero_add]; omega, h1]
    have hT : 0 ≤ ratio (excessBits a m) ^ (0 + 1)
        / ((1 + (excessBits a m : ℝ)) * 2 ^ (0 + Nat.size a)) := by positivity
    rcases hρ.lt_or_eq with h | h
    · rw [pow_one] at hT ⊢; push_cast; linarith
    · have hT' : 0 < ratio (excessBits a m) ^ (0 + 1)
          / ((1 + (excessBits a m : ℝ)) * 2 ^ (0 + Nat.size a)) := by
        rw [h]; positivity
      rw [pow_one] at hT' ⊢; push_cast; linarith

/-- The offset of the median inside its binade, for `μ > 1`:
`c = (ρ^(k+1) − 1/2)(1 + μ) 2^(B+k)/ρ^(k+1)`. -/
noncomputable def rangeMedianOffset (a : ℕ) (m : ℝ≥0) (k : ℕ) : ℝ :=
  (ratio (excessBits a m) ^ (k + 1) - 1 / 2)
    * ((1 + (excessBits a m : ℝ)) * 2 ^ (k + Nat.size a)) / ratio (excessBits a m) ^ (k + 1)

/-- **The medians, when the mean bit length exceeds `B` by more than `1`**: with
`k = ⌈log 2 / log(1 + 1/μ)⌉ − 2` and `c` the `rangeMedianOffset`, the reals in
`[2^(B+k) + ⌈c⌉ − 1, 2^(B+k) + ⌊c⌋]`. -/
theorem isMedian_iff_of_one_lt (hμ : 1 < excessBits a m) (t : ℝ) :
    IsMedian natVal (randomNaturalRangeToInfinity a m) t ↔
      (2 : ℝ) ^ (RandomNaturals.medianBits (excessBits a m) + Nat.size a)
          + ⌈rangeMedianOffset a m (RandomNaturals.medianBits (excessBits a m))⌉ - 1 ≤ t ∧
        t ≤ 2 ^ (RandomNaturals.medianBits (excessBits a m) + Nat.size a)
          + ⌊rangeMedianOffset a m (RandomNaturals.medianBits (excessBits a m))⌋ := by
  obtain ⟨h1, h2⟩ := RandomNaturals.medianBits_spec hμ
  set k := RandomNaturals.medianBits (excessBits a m) with hk
  have hp := one_add_pos (excessBits a m)
  have hμ0 : (0 : ℝ) < excessBits a m := by
    have : (1 : ℝ) < excessBits a m := by exact_mod_cast hμ
    linarith
  have hρ : 0 < ratio (excessBits a m) := div_pos hμ0 hp
  have hr : ratio (excessBits a m) * (1 + (excessBits a m : ℝ)) = excessBits a m := by
    unfold ratio; field_simp
  set X := ratio (excessBits a m) ^ (k + 1) with hX
  have hX0 : 0 < X := by linarith
  have hE : (0 : ℝ) < 2 ^ (k + Nat.size a) := by positivity
  have hXμ : X * (excessBits a m : ℝ) ≤ 1 / 2 * (1 + (excessBits a m : ℝ)) := by
    have h3 : X * ratio (excessBits a m) ≤ 1 / 2 := by rw [hX, ← pow_succ]; exact h2
    have := mul_le_mul_of_nonneg_right h3 hp.le
    rwa [mul_assoc, hr] at this
  have h := isMedian_iff_of_linear (P := randomNaturalRangeToInfinity a m)
    (2 ^ (k + Nat.size a)) (2 ^ (k + Nat.size a)) (1 - X)
    (X / ((1 + (excessBits a m : ℝ)) * 2 ^ (k + Nat.size a))) (rangeMedianOffset a m k)
    (by positivity)
    (by
      unfold rangeMedianOffset
      rw [← hX]
      exact div_pos (mul_pos (by linarith) (by positivity)) hX0)
    (by
      unfold rangeMedianOffset
      rw [← hX, div_le_iff₀ hX0]
      push_cast
      have h4 : (X - 1 / 2) * (1 + (excessBits a m : ℝ)) ≤ X := by linarith
      have := mul_le_mul_of_nonneg_right h4 hE.le
      linarith)
    (by
      unfold rangeMedianOffset
      rw [← hX]
      field_simp
      ring)
    (measureReal_lt_of_bits k)
    (by
      have h5 := measureReal_lt_of_bits (a := a) (m := m) (k + 1) 1 (Nat.one_le_two_pow)
      rw [show 2 ^ (k + Nat.size a) + 2 ^ (k + Nat.size a) + 1
          = 2 ^ (k + 1 + Nat.size a) + 1 by
        rw [show k + 1 + Nat.size a = (k + Nat.size a) + 1 by omega, pow_succ]; omega, h5]
      have hT : 0 < ratio (excessBits a m) ^ (k + 1 + 1)
          / ((1 + (excessBits a m : ℝ)) * 2 ^ (k + 1 + Nat.size a)) := by positivity
      push_cast
      linarith) t
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

/-! ### Moments -/

/-- **The `p`-th moment is finite exactly when `ρ 2^p < 1`.** -/
theorem lintegral_pow_lt_top_iff (p : ℕ) :
    ∫⁻ n, (n : ℝ≥0∞) ^ p ∂(randomNaturalRangeToInfinity a m) < ⊤
      ↔ ratio (excessBits a m) * 2 ^ p < 1 := by
  have h0 := ratio_nonneg (excessBits a m)
  have hp := one_add_pos (excessBits a m)
  set w : ℕ → ℝ≥0∞ :=
    fun k => ENNReal.ofReal (ratio (excessBits a m) ^ k / (1 + (excessBits a m : ℝ))) with hw
  have hw1 : ∑' k, w k = 1 := by
    rw [← RandomNaturalsWithBits.tsum_singleton (ν := geometricZero (excessBits a m))]
    exact tsum_congr fun k => (GeometricZero.measure_singleton k).symm
  have hgeo : ∑' k, ((2 : ℝ≥0∞) ^ (k + Nat.size a)) ^ p * w k < ⊤
      ↔ ratio (excessBits a m) * 2 ^ p < 1 := by
    rw [← tsum_ofReal_geometric_lt_top_iff
      (c := ((2 : ℝ) ^ Nat.size a) ^ p / (1 + (excessBits a m : ℝ)))
      (by positivity) (by positivity)]
    refine Eq.to_iff (congrArg (· < ⊤) (tsum_congr fun k => ?_))
    rw [hw, RandomNaturals.two_pow_ennreal, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [← hgeo, lintegral_eq]
  constructor
  · intro hfin
    have hterm : ∀ k : ℕ, ((2 : ℝ≥0∞) ^ (k + Nat.size a)) ^ p * w k
        ≤ (2 : ℝ≥0∞) ^ p * ((∑ n ∈ rangeBitsFinset a (k + Nat.size a), (n : ℝ≥0∞) ^ p)
          / #(rangeBitsFinset a (k + Nat.size a)) * w k)
          + ((2 : ℝ≥0∞) ^ Nat.size a) ^ p * w k := by
      intro k
      rcases k with _ | k
      · rw [Nat.zero_add]; exact le_add_self
      · have hcard : (#(rangeBitsFinset a (k + 1 + Nat.size a)) : ℝ≥0∞) ≠ 0 := by
          exact_mod_cast (Finset.card_pos.mpr (rangeBitsFinset_nonempty _ _)).ne'
        have hA : ((2 : ℝ≥0∞) ^ (k + Nat.size a)) ^ p
            ≤ (∑ n ∈ rangeBitsFinset a (k + 1 + Nat.size a), (n : ℝ≥0∞) ^ p)
              / #(rangeBitsFinset a (k + 1 + Nat.size a)) := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl hcard) (Or.inl (by simp)), mul_comm,
            ← nsmul_eq_mul]
          refine Finset.card_nsmul_le_sum _ _ _ fun n hn => ?_
          have : 2 ^ (k + Nat.size a) ≤ n :=
            Nat.lt_size.mp (by rw [(mem_rangeBitsFinset.mp hn).1]; omega)
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast this) p
        refine le_trans ?_ le_self_add
        rw [← mul_assoc]
        refine mul_le_mul_left (le_trans (le_of_eq ?_) (mul_le_mul_right hA _)) _
        rw [show k + 1 + Nat.size a = (k + Nat.size a) + 1 by omega, pow_succ, mul_pow, mul_comm]
    refine lt_of_le_of_lt (tsum_le_tsum hterm) ?_
    rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hw1]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) hfin, by simp⟩
  · intro hfin
    refine lt_of_le_of_lt (tsum_le_tsum fun k => mul_le_mul_left ?_ _) hfin
    refine ENNReal.div_le_of_le_mul ?_
    rw [mul_comm, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun n hn => ?_
    have hn' : n < 2 ^ (k + Nat.size a) := by
      have := Nat.lt_size_self n
      rwa [(mem_rangeBitsFinset.mp hn).1] at this
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn'.le) p

/-- **Which moments exist**: `X^p` is integrable exactly when `ρ 2^p < 1`, that is, when
`μ (2^p − 1) < 1`. -/
theorem integrable_pow_iff (p : ℕ) :
    Integrable (fun n => natVal n ^ p) (randomNaturalRangeToInfinity a m)
      ↔ ratio (excessBits a m) * 2 ^ p < 1 := by
  rw [integrable_natVal_pow_iff, lintegral_pow_lt_top_iff]

/-- **The mean exists exactly when `μ < 1`**, that is, when `m < B + 1`. -/
theorem integrable_natVal_iff :
    Integrable natVal (randomNaturalRangeToInfinity a m) ↔ excessBits a m < 1 := by
  have h := integrable_pow_iff (a := a) (m := m) 1
  rw [RandomNaturals.ratio_mul_lt_one_iff,
    show (fun n => natVal n ^ 1) = natVal by funext n; exact pow_one _] at h
  rw [h]
  constructor
  · intro h'
    have : (excessBits a m : ℝ) < 1 := by linarith
    exact_mod_cast this
  · intro h'
    have : (excessBits a m : ℝ) < 1 := by exact_mod_cast h'
    linarith

/-- The mean of the naturals that can be generated with excess bit length `k`. -/
noncomputable def rangeBlockMean (a : ℕ) : ℕ → ℝ
  | 0 => ((a : ℝ) + 2 ^ Nat.size a - 1) / 2
  | k + 1 => (3 * 2 ^ (k + Nat.size a) - 1) / 2

theorem rangeBlockMean_nonneg (a k : ℕ) : 0 ≤ rangeBlockMean a k := by
  rcases k with _ | k
  · have : (1 : ℝ) ≤ 2 ^ Nat.size a := one_le_pow₀ (by norm_num)
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    simp only [rangeBlockMean]; linarith
  · have : (1 : ℝ) ≤ 2 ^ (k + Nat.size a) := one_le_pow₀ (by norm_num)
    simp only [rangeBlockMean]; linarith

theorem average_eq (a k : ℕ) :
    (∑ n ∈ rangeBitsFinset a (k + Nat.size a), ENNReal.ofReal (natVal n))
        / #(rangeBitsFinset a (k + Nat.size a))
      = ENNReal.ofReal (rangeBlockMean a k) := by
  have hD := two_pow_sub_pos a
  rcases k with _ | k
  · rw [rangeBitsFinset_zero_add, Nat.card_Ico,
      ← ENNReal.ofReal_sum_of_nonneg (f := natVal) fun n _ => Nat.cast_nonneg n,
      ← ENNReal.ofReal_natCast,
      Nat.cast_sub (Nat.lt_size_self a).le, ← ENNReal.ofReal_div_of_pos (by push_cast; exact hD)]
    congr 1
    simp only [natVal, rangeBlockMean]
    rw [Finset.sum_Ico_eq_sum_range]
    have h := RandomNaturals.sum_range_add_cast (a : ℝ) (2 ^ Nat.size a - a)
    rw [Nat.cast_sub (Nat.lt_size_self a).le] at h
    push_cast at h ⊢
    rw [h]
    field_simp
    ring
  · rw [rangeBitsFinset_succ_add, Nat.card_Ico,
      show 2 ^ (k + 1 + Nat.size a) - 2 ^ (k + Nat.size a) = 2 ^ (k + Nat.size a) by
        rw [show k + 1 + Nat.size a = (k + Nat.size a) + 1 by omega, pow_succ]; omega,
      ← ENNReal.ofReal_sum_of_nonneg (f := natVal) fun n _ => Nat.cast_nonneg n,
      ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    simp only [natVal, rangeBlockMean]
    have h := RandomNaturals.sum_bitLengthFinset_succ (k + Nat.size a)
    rw [show bitLengthFinset (k + Nat.size a + 1)
        = Finset.Ico (2 ^ (k + Nat.size a)) (2 ^ (k + 1 + Nat.size a)) by
      rw [show k + 1 + Nat.size a = (k + Nat.size a) + 1 by omega]; rfl] at h
    rw [h]
    push_cast
    field_simp

/-- **The mean**, for `μ < 1`:
`(a + 2^B − 1 − μ + 3 · 2^B μ/(1 − μ)) / (2 (1 + μ))`. -/
theorem mean_eq (hμ : excessBits a m < 1) :
    ∫ n, natVal n ∂(randomNaturalRangeToInfinity a m)
      = ((a : ℝ) + 2 ^ Nat.size a - 1 - excessBits a m
          + 3 * 2 ^ Nat.size a * excessBits a m / (1 - excessBits a m))
        / (2 * (1 + (excessBits a m : ℝ))) := by
  have hρ0 := ratio_nonneg (excessBits a m)
  have hρ1 := ratio_lt_one (excessBits a m)
  have hp := one_add_pos (excessBits a m)
  have hμ' : (excessBits a m : ℝ) < 1 := by exact_mod_cast hμ
  have h2ρ : 2 * ratio (excessBits a m) < 1 := by
    unfold ratio; rw [← mul_div_assoc, div_lt_one hp]; linarith
  set g : ℕ → ℝ := fun k =>
    rangeBlockMean a k * (ratio (excessBits a m) ^ k / (1 + (excessBits a m : ℝ))) with hg
  have hg0 : ∀ k, 0 ≤ g k := fun k => mul_nonneg (rangeBlockMean_nonneg a k) (by positivity)
  have hfun : (fun k => g (k + 1)) = fun k =>
      3 * 2 ^ Nat.size a * ratio (excessBits a m) / (2 * (1 + (excessBits a m : ℝ)))
          * (2 * ratio (excessBits a m)) ^ k
        - ratio (excessBits a m) / (2 * (1 + (excessBits a m : ℝ)))
          * ratio (excessBits a m) ^ k := by
    funext k
    simp only [hg, rangeBlockMean]
    rw [mul_pow, pow_add, pow_succ]
    field_simp
  have hsum := ((hasSum_geometric_of_lt_one (by positivity) h2ρ).mul_left
      (3 * 2 ^ Nat.size a * ratio (excessBits a m) / (2 * (1 + (excessBits a m : ℝ))))).sub
    ((hasSum_geometric_of_lt_one hρ0 hρ1).mul_left
      (ratio (excessBits a m) / (2 * (1 + (excessBits a m : ℝ)))))
  rw [← hfun] at hsum
  have hsum' := (hasSum_nat_add_iff 1).mp hsum
  rw [integral_eq_lintegral_of_nonneg_ae (f := natVal)
      (Filter.Eventually.of_forall fun n => Nat.cast_nonneg n)
      (measurable_of_countable _).aestronglyMeasurable,
    lintegral_eq, tsum_congr fun k => by
      rw [average_eq, ← ENNReal.ofReal_mul (rangeBlockMean_nonneg a k)],
    ← ENNReal.ofReal_tsum_of_nonneg hg0 hsum'.summable,
    ENNReal.toReal_ofReal (tsum_nonneg hg0), hsum'.tsum_eq, Finset.sum_range_one]
  have e1 : 1 - 2 * ratio (excessBits a m)
      = (1 - (excessBits a m : ℝ)) / (1 + (excessBits a m : ℝ)) := by
    unfold ratio; field_simp; ring
  have e2 : 1 - ratio (excessBits a m) = 1 / (1 + (excessBits a m : ℝ)) := by
    unfold ratio; field_simp; ring
  have hne : (1 : ℝ) - excessBits a m ≠ 0 := by linarith
  simp only [hg, rangeBlockMean]
  rw [e1, e2]
  unfold ratio
  field_simp
  ring

end RandomNaturalRangeToInfinity

end Azurite.Probability
