/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.RandomPositiveNaturals
public import Azurite.Probability.StripedNaturalWithBits
public import Azurite.Probability.StripedPositiveUnsigneds

@[expose] public section

/-!
# Striped random naturals

Malachite's `striped_random_naturals(s, m)` (`malachite-nz`), with mean stripe length `s > 1` and
mean bit length `m > 0`: a bit length `b` from the geometric distribution on `0, 1, 2, …` with
mean `m`, then a striped natural with exactly `b` bits (`stripedNaturalWithBits b s`). This is
`stripedRandomNaturals s m = stripedNaturalsWithBits (geometricZero m) s`.

The distribution differs from that of `random_naturals(m)` only inside each binade: the bit
length has the same distribution, and given the bit length the natural is striped, not uniform.
With `ρ = m/(1 + m)`:

* **The bit length** is geometric with mean `m` (`map_size`), so the tail is the same Pareto
  tail, `P(X ≥ 2^j) = ρ^(j+1)` (`measureReal_ge_two_pow`).
* **Probabilities**: `P(0) = 1/(1 + m)` (`real_singleton_zero`), and for `x < 2^j`,
  `P(2^j + x) = ρ^(j+1)/(1 + m) · P_striped(x)`, with `P_striped` the striped weight of the `j`
  low bits (`real_singleton_of_bits`).
* **Which moments exist** (`integrable_pow_iff`): `E[X^k]` is finite exactly when `ρ 2^k < 1`,
  as for `random_naturals`.
* **The mean**, for `m < 1`, is that of `random_naturals`: `m (m + 2) / (2 (1 − m²))`
  (`mean_eq`), because the striped naturals with a given bit length have the same mean as all
  the naturals with that bit length.
* **Medians**. For `m < 1` the only median is `0`, and for `m = 1` the medians are `[0, 1]`
  (`isMedian_iff_of_lt_one`, `isMedian_iff_of_eq_one`). For `m > 1` the median has the same bit
  length `j + 1` as that of `random_naturals`, `j = ⌈log 2 / log(1 + 1/m)⌉ − 2`; with
  `q = (ρ^(j+1) − 1/2)(1 + m)/ρ^(j+1)` the level to reach inside the binade and `a` the least
  `j`-bit number whose cumulative striped probability reaches `q` (`stripedLevel`), the only
  median is `2^j + a`, or the medians are `[2^j + a, 2^j + a + 1]` when that probability is
  exactly `q` (`isMedian_iff_of_one_lt`).

The results are proved for any distribution `ν` of the bit length
(`stripedNaturalsWithBits ν s`, `StripedNaturalsWithBits`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Azurite.Probability

open GeometricZero

/-- A natural whose bit length is drawn from `ν`, striped (with mean stripe length `s`) among
the naturals of that bit length. -/
noncomputable def stripedNaturalsWithBits (ν : Measure ℕ) (s : ℝ) : Measure ℕ :=
  ν.bind fun b => stripedNaturalWithBits b s

/-- Malachite's `striped_random_naturals(s, m)`: the bit length is geometric on `0, 1, 2, …`
with mean `m`, and the natural is striped with mean stripe length `s`. -/
noncomputable def stripedRandomNaturals (s : ℝ) (m : ℝ≥0) : Measure ℕ :=
  stripedNaturalsWithBits (geometricZero m) s

/-- The least `j`-bit number whose cumulative striped probability reaches `q`. -/
noncomputable def stripedLevel (s : ℝ) (j : ℕ) (q : ℝ) : ℕ :=
  sInf {a | q ≤ stripedCdf s j a}

namespace StripedNaturalWithBits

variable {s : ℝ}

/-- **The bit length is exact**: the striped naturals with `b` bits have bit length `b`. -/
theorem real_size (hs : 1 < s) :
    ∀ b, (stripedNaturalWithBits b s).real {x | Nat.size x = b} = 1
  | 0 => by
    unfold stripedNaturalWithBits
    rw [measureReal_def, Measure.dirac_apply_of_mem (by simp)]
    simp
  | n + 1 => by
    have := StripedBits.isProbabilityMeasure (n := n) hs
    rw [eq_shift hs, map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete]
    refine le_antisymm measureReal_le_one ?_
    have h1 : (stripedBits n s).real {y | y < 2 ^ n} = 1 := by
      rw [StripedPositiveUnsigneds.bits_measureReal_lt hs]
      have h := StripedBits.expect_const (m := s) 1 n
      unfold StripedBits.expect at h
      simpa using h
    rw [← h1]
    refine measureReal_mono fun y hy => ?_
    have hy' : y < 2 ^ n := hy
    have h2 : n < Nat.size (y + 2 ^ n) := Nat.lt_size.mpr (by omega)
    have h3 : Nat.size (y + 2 ^ n) ≤ n + 1 := Nat.size_le.mpr (by rw [pow_succ]; omega)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    omega

theorem measure_size (hs : 1 < s) (b : ℕ) :
    stripedNaturalWithBits b s {x | Nat.size x = b} = 1 := by
  have := isProbabilityMeasure hs b
  rw [← ofReal_measureReal, real_size hs, ENNReal.ofReal_one]

theorem ae_size (hs : 1 < s) (b : ℕ) : ∀ᵐ x ∂(stripedNaturalWithBits b s), Nat.size x = b := by
  have := isProbabilityMeasure hs b
  rw [ae_iff]
  exact (prob_compl_eq_zero_iff MeasurableSet.of_discrete).mpr (measure_size hs b)

/-- A set containing every natural with `b` bits has probability `1`. -/
theorem measure_eq_one (hs : 1 < s) {b : ℕ} {S : Set ℕ} (h : ∀ n, Nat.size n = b → n ∈ S) :
    stripedNaturalWithBits b s S = 1 := by
  have := isProbabilityMeasure hs b
  refine le_antisymm prob_le_one ?_
  rw [← measure_size hs b]
  exact measure_mono fun n hn => h n hn

/-- A set containing no natural with `b` bits has probability `0`. -/
theorem measure_eq_zero (hs : 1 < s) {b : ℕ} {S : Set ℕ} (h : ∀ n, Nat.size n = b → n ∉ S) :
    stripedNaturalWithBits b s S = 0 := by
  have := isProbabilityMeasure hs b
  refine measure_mono_null (t := {x | Nat.size x = b}ᶜ) (fun n hn hb => h n hb hn) ?_
  exact (prob_compl_eq_zero_iff MeasurableSet.of_discrete).mpr (measure_size hs b)

theorem lintegral_le (hs : 1 < s) (b : ℕ) {f : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ n, Nat.size n = b → f n ≤ c) : ∫⁻ n, f n ∂(stripedNaturalWithBits b s) ≤ c := by
  have := isProbabilityMeasure hs b
  refine (lintegral_mono_ae ((ae_size hs b).mono fun n hn => h n hn)).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

theorem le_lintegral (hs : 1 < s) (b : ℕ) {f : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ n, Nat.size n = b → c ≤ f n) : c ≤ ∫⁻ n, f n ∂(stripedNaturalWithBits b s) := by
  have := isProbabilityMeasure hs b
  refine le_trans ?_ (lintegral_mono_ae ((ae_size hs b).mono fun n hn => h n hn))
  rw [lintegral_const, measure_univ, mul_one]

/-- Every function is integrable: the distribution has finitely many values. -/
theorem integrable (hs : 1 < s) (g : ℕ → ℝ) :
    ∀ b, Integrable g (stripedNaturalWithBits b s)
  | 0 => by unfold stripedNaturalWithBits; exact integrable_dirac (by simp)
  | n + 1 => by
    rw [eq_shift hs, integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      (measurable_of_countable _).aemeasurable]
    unfold stripedBits
    exact integrable_finsetSum_measure.mpr fun x _ =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- **The mean of the striped naturals with `b` bits** is that of all the naturals with `b`
bits. -/
theorem lintegral_natVal (hs : 1 < s) (b : ℕ) :
    ∫⁻ n, ENNReal.ofReal (natVal n) ∂(stripedNaturalWithBits b s)
      = ENNReal.ofReal (bitsMean b) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable hs natVal b)
    (Filter.Eventually.of_forall fun n => Nat.cast_nonneg n)]
  congr 1
  rcases b with _ | n
  · unfold stripedNaturalWithBits
    rw [integral_dirac]
    simp [natVal, bitsMean]
  · rw [mean_eq hs]
    simp [bitsMean]

end StripedNaturalWithBits

namespace StripedNaturalsWithBits

variable {ν : Measure ℕ} {s : ℝ}

theorem measure_apply (S : Set ℕ) :
    stripedNaturalsWithBits ν s S = ∫⁻ b, stripedNaturalWithBits b s S ∂ν := by
  unfold stripedNaturalsWithBits
  rw [Measure.bind_apply MeasurableSet.of_discrete (measurable_of_countable _).aemeasurable]

/-- Expectations of a non-negative function: the mean over the bit length of the striped
expectations. -/
theorem lintegral_eq (f : ℕ → ℝ≥0∞) :
    ∫⁻ n, f n ∂(stripedNaturalsWithBits ν s)
      = ∑' b, (∫⁻ n, f n ∂(stripedNaturalWithBits b s)) * ν {b} := by
  unfold stripedNaturalsWithBits
  rw [Measure.lintegral_bind (measurable_of_countable _).aemeasurable
      (measurable_of_countable f).aemeasurable, lintegral_countable']

theorem isProbabilityMeasure (hs : 1 < s) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (stripedNaturalsWithBits ν s) := by
  constructor
  rw [measure_apply, lintegral_congr fun b =>
    StripedNaturalWithBits.measure_eq_one hs fun _ _ => Set.mem_univ _, lintegral_one,
    measure_univ]

/-- **The bit length** has the distribution `ν`. -/
theorem map_size (hs : 1 < s) : (stripedNaturalsWithBits ν s).map Nat.size = ν := by
  refine Measure.ext fun t ht => ?_
  have hk : ∀ b : ℕ, stripedNaturalWithBits b s (Nat.size ⁻¹' t) = t.indicator 1 b := by
    intro b
    by_cases hb : b ∈ t
    · rw [Set.indicator_of_mem hb, Pi.one_apply]
      exact StripedNaturalWithBits.measure_eq_one hs fun n hn => by
        rw [Set.mem_preimage, hn]; exact hb
    · rw [Set.indicator_of_notMem hb]
      exact StripedNaturalWithBits.measure_eq_zero hs fun n hn => by
        rw [Set.mem_preimage, hn]; exact hb
  rw [Measure.map_apply (measurable_of_countable _) ht, measure_apply, lintegral_congr hk,
    lintegral_indicator_one ht]

/-- **The tail**: `P(X ≥ 2^j)` is the probability of a bit length above `j`. -/
theorem measure_ge_two_pow (hs : 1 < s) (j : ℕ) :
    stripedNaturalsWithBits ν s {n | 2 ^ j ≤ n} = ν {b | j + 1 ≤ b} := by
  conv_rhs => rw [← map_size (ν := ν) hs]
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, ← Nat.lt_size]
  omega

theorem measureReal_ge_two_pow (hs : 1 < s) (j : ℕ) :
    (stripedNaturalsWithBits ν s).real {n | 2 ^ j ≤ n} = ν.real {b | j + 1 ≤ b} := by
  rw [measureReal_def, measure_ge_two_pow hs, measureReal_def]

/-- **The probability of `n`**: that of its bit length, times the striped probability of `n`
among the naturals of that bit length. -/
theorem measure_singleton (hs : 1 < s) (n : ℕ) :
    stripedNaturalsWithBits ν s {n}
      = stripedNaturalWithBits (Nat.size n) s {n} * ν {Nat.size n} := by
  rw [measure_apply, lintegral_countable', tsum_eq_single (Nat.size n)]
  intro b hb
  rw [StripedNaturalWithBits.measure_eq_zero hs fun x hx => by
    rw [Set.mem_singleton_iff]; rintro rfl; exact hb hx.symm, zero_mul]

theorem real_singleton_zero (hs : 1 < s) :
    (stripedNaturalsWithBits ν s).real {0} = ν.real {0} := by
  rw [measureReal_def, measure_singleton hs, Nat.size_zero,
    StripedNaturalWithBits.measure_eq_one hs (b := 0) fun n hn => by
      rw [Set.mem_singleton_iff]; exact Nat.size_eq_zero.mp hn,
    one_mul, measureReal_def]

/-- **The probability of `2^j + x`**, `x < 2^j`: that of the bit length `j + 1`, times the
striped weight of the low bits `x`. -/
theorem real_singleton_of_bits (hs : 1 < s) {j x : ℕ} (hx : x < 2 ^ j) :
    (stripedNaturalsWithBits ν s).real {x + 2 ^ j} = ν.real {j + 1} * stripedWeight s j x := by
  have hsz : Nat.size (x + 2 ^ j) = j + 1 := by
    have h2 : j < Nat.size (x + 2 ^ j) := Nat.lt_size.mpr (by omega)
    have h3 : Nat.size (x + 2 ^ j) ≤ j + 1 := Nat.size_le.mpr (by rw [pow_succ]; omega)
    omega
  rw [measureReal_def, measure_singleton hs, hsz,
    StripedNaturalWithBits.measure_singleton_add hs, ENNReal.toReal_mul, ← measureReal_def,
    ← measureReal_def, StripedBits.measureReal_singleton hs, mul_comm]

/-- **The distribution function inside a binade**: for `0 ≤ i ≤ 2^j`,
`P(X < 2^j + i) = 1 − P(b ≥ j + 1) + P(b = j + 1) ∑_{x < i} P_striped(x)`. -/
theorem measureReal_lt_of_bits (hs : 1 < s) [IsProbabilityMeasure ν] (j : ℕ) :
    ∀ i : ℕ, i ≤ 2 ^ j →
      (stripedNaturalsWithBits ν s).real {n | n < 2 ^ j + i}
        = 1 - ν.real {b | j + 1 ≤ b} + ν.real {j + 1} * ∑ x ∈ range i, stripedWeight s j x
  | 0, _ => by
    have := isProbabilityMeasure (ν := ν) hs
    rw [show {n : ℕ | n < 2 ^ j + 0} = {n | 2 ^ j ≤ n}ᶜ by
      ext n; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]; omega,
      probReal_compl_eq_one_sub MeasurableSet.of_discrete, measureReal_ge_two_pow hs]
    simp
  | i + 1, hi => by
    have := isProbabilityMeasure (ν := ν) hs
    rw [show {n : ℕ | n < 2 ^ j + (i + 1)} = {n | n < 2 ^ j + i} ∪ {i + 2 ^ j} by
      ext n; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]; omega,
      measureReal_union (by simp; omega) (measurableSet_singleton _),
      measureReal_lt_of_bits hs j i (by omega), real_singleton_of_bits hs (by omega),
      Finset.sum_range_succ]
    ring

/-! ### Moments -/

/-- **Which moments exist**: `E[X^k]` is finite exactly when `∑ 2^(kb) ν{b}` is. -/
theorem lintegral_pow_lt_top_iff (hs : 1 < s) [IsProbabilityMeasure ν] (k : ℕ) :
    ∫⁻ n, (n : ℝ≥0∞) ^ k ∂(stripedNaturalsWithBits ν s) < ⊤
      ↔ ∑' b, ((2 : ℝ≥0∞) ^ b) ^ k * ν {b} < ⊤ := by
  rw [lintegral_eq]
  constructor
  · intro hfin
    have hterm : ∀ b : ℕ, ((2 : ℝ≥0∞) ^ b) ^ k * ν {b}
        ≤ (2 : ℝ≥0∞) ^ k * ((∫⁻ n, (n : ℝ≥0∞) ^ k ∂(stripedNaturalWithBits b s)) * ν {b})
          + ν {b} := by
      intro b
      rcases b with _ | b
      · simp
      · have hA : ((2 : ℝ≥0∞) ^ b) ^ k
            ≤ ∫⁻ n, (n : ℝ≥0∞) ^ k ∂(stripedNaturalWithBits (b + 1) s) :=
          StripedNaturalWithBits.le_lintegral hs (b + 1) fun n hn => by
            have : 2 ^ b ≤ n := Nat.lt_size.mp (by omega)
            exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast this) k
        refine le_trans ?_ le_self_add
        rw [← mul_assoc]
        refine mul_le_mul_left (le_trans (le_of_eq ?_) (mul_le_mul_right hA _)) _
        rw [pow_succ, mul_pow, mul_comm]
    refine lt_of_le_of_lt (tsum_le_tsum hterm) ?_
    rw [tsum_add, ENNReal.tsum_mul_left, RandomNaturalsWithBits.tsum_singleton]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) hfin, ENNReal.one_lt_top⟩
  · intro hfin
    refine lt_of_le_of_lt (tsum_le_tsum fun b => mul_le_mul_left ?_ _) hfin
    exact StripedNaturalWithBits.lintegral_le hs b fun n hn => by
      have hn' : n < 2 ^ b := by
        have := Nat.lt_size_self n
        rwa [hn] at this
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn'.le) k

/-- The moments exist exactly when those of the uniform version do. -/
theorem lintegral_pow_lt_top_iff_uniform (hs : 1 < s) [IsProbabilityMeasure ν] (k : ℕ) :
    ∫⁻ n, (n : ℝ≥0∞) ^ k ∂(stripedNaturalsWithBits ν s) < ⊤
      ↔ ∫⁻ n, (n : ℝ≥0∞) ^ k ∂(randomNaturalsWithBits ν) < ⊤ := by
  rw [lintegral_pow_lt_top_iff hs, RandomNaturalsWithBits.lintegral_pow_lt_top_iff]

/-- **The mean is that of the uniform version**: the striped naturals with a given bit length
have the same mean as all the naturals with that bit length. -/
theorem mean_eq_uniform (hs : 1 < s) :
    ∫ n, natVal n ∂(stripedNaturalsWithBits ν s) = ∫ n, natVal n ∂(randomNaturalsWithBits ν) := by
  rw [integral_eq_lintegral_of_nonneg_ae (f := natVal)
      (Filter.Eventually.of_forall fun n => Nat.cast_nonneg n)
      (measurable_of_countable _).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (f := natVal)
      (Filter.Eventually.of_forall fun n => Nat.cast_nonneg n)
      (measurable_of_countable _).aestronglyMeasurable,
    lintegral_eq, RandomNaturalsWithBits.lintegral_natVal]
  congr 1
  exact tsum_congr fun b => by rw [StripedNaturalWithBits.lintegral_natVal hs]

/-! ### Medians -/

/-- **The medians**, when the median bit length is `j + 1`: with `q` the level to reach inside
the binade, `q = (P(b ≥ j + 1) − 1/2)/P(b = j + 1)`, and `a = stripedLevel s j q` the least
`j`-bit number whose cumulative striped probability reaches `q`, the only median is `2^j + a`,
unless that probability is exactly `q`, when the medians are the reals in
`[2^j + a, 2^j + a + 1]`. -/
theorem isMedian_iff (hs : 1 < s) [IsProbabilityMeasure ν] (j : ℕ)
    (h1 : 1 / 2 < ν.real {b | j + 1 ≤ b}) (h2 : ν.real {b | j + 2 ≤ b} ≤ 1 / 2)
    (h3 : 0 < ν.real {j + 2}) (t : ℝ) :
    IsMedian natVal (stripedNaturalsWithBits ν s) t ↔
      (2 : ℝ) ^ j + stripedLevel s j ((ν.real {b | j + 1 ≤ b} - 1 / 2) / ν.real {j + 1}) ≤ t ∧
        t ≤ 2 ^ j + stripedLevel s j ((ν.real {b | j + 1 ≤ b} - 1 / 2) / ν.real {j + 1})
          + (if stripedCdf s j
                (stripedLevel s j ((ν.real {b | j + 1 ≤ b} - 1 / 2) / ν.real {j + 1}))
              = (ν.real {b | j + 1 ≤ b} - 1 / 2) / ν.real {j + 1} then 1 else 0) := by
  have := isProbabilityMeasure (ν := ν) hs
  set T := ν.real {b | j + 1 ≤ b} with hT
  set T' := ν.real {b | j + 2 ≤ b} with hT'
  have hsplit : T = ν.real {j + 1} + T' := by
    rw [hT, hT', show {b : ℕ | j + 1 ≤ b} = {j + 1} ∪ {b | j + 2 ≤ b} by
      ext b; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]; omega,
      measureReal_union (by
        rw [Set.disjoint_singleton_left]; simp) MeasurableSet.of_discrete]
  set p := ν.real {j + 1} with hp
  have hp0 : 0 < p := by linarith
  set q := (T - 1 / 2) / p with hq
  have hpq : p * q = T - 1 / 2 := by rw [hq]; field_simp
  have hpow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hne : {a | q ≤ stripedCdf s j a}.Nonempty :=
    ⟨2 ^ j - 1, by
      simp only [Set.mem_ofPred_eq, StripedPositiveUnsigneds.cdf_max]
      rw [hq, div_le_one hp0]; linarith⟩
  set a := stripedLevel s j q with ha
  have hmem : q ≤ stripedCdf s j a := Nat.sInf_mem hne
  have hamax : a ≤ 2 ^ j - 1 := Nat.sInf_le (by
    simp only [Set.mem_ofPred_eq, StripedPositiveUnsigneds.cdf_max]
    rw [hq, div_le_one hp0]; linarith)
  have hC : ∑ x ∈ range a, stripedWeight s j x < q := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0, Finset.sum_range_zero, hq]
      exact div_pos (by linarith) hp0
    · have hlt : ¬q ≤ stripedCdf s j (a - 1) :=
        Nat.notMem_of_lt_sInf (show a - 1 < sInf {a | q ≤ stripedCdf s j a} by
          rw [← stripedLevel, ← ha]; omega)
      rw [stripedCdf, Nat.sub_add_cancel h0] at hlt
      exact not_le.mp hlt
  have hlow : (stripedNaturalsWithBits ν s).real {y | y < 2 ^ j + a} < 1 / 2 := by
    rw [measureReal_lt_of_bits hs j a (by omega)]
    have := mul_lt_mul_of_pos_left hC hp0
    linarith
  have hB : (stripedNaturalsWithBits ν s).real {y | y < 2 ^ j + a + 1}
      = 1 - T + p * stripedCdf s j a := by
    rw [show 2 ^ j + a + 1 = 2 ^ j + (a + 1) by omega, measureReal_lt_of_bits hs j (a + 1)
      (by omega), stripedCdf]
  by_cases heq : stripedCdf s j a = q
  · rw [ite_eq_left heq]
    have hlow' : (stripedNaturalsWithBits ν s).real {y | y < 2 ^ j + a + 1} = 1 / 2 := by
      rw [hB, heq, hpq]; ring
    have hp1 : 0 < (stripedNaturalsWithBits ν s).real {2 ^ j + a} := by
      rw [Nat.add_comm, real_singleton_of_bits hs (by omega)]
      exact mul_pos hp0 (StripedBits.weight_pos hs _ _ (by omega))
    have hp2 : 0 < (stripedNaturalsWithBits ν s).real {2 ^ j + a + 1} := by
      rcases Nat.lt_or_ge (a + 1) (2 ^ j) with hlt | hge
      · rw [show 2 ^ j + a + 1 = (a + 1) + 2 ^ j by omega, real_singleton_of_bits hs hlt]
        exact mul_pos hp0 (StripedBits.weight_pos hs _ _ hlt)
      · rw [show 2 ^ j + a + 1 = 0 + 2 ^ (j + 1) by rw [pow_succ]; omega,
          real_singleton_of_bits hs (Nat.two_pow_pos _)]
        exact mul_pos h3 (StripedBits.weight_pos hs _ _ (Nat.two_pow_pos _))
    rw [isMedian_iff_of_half_nat hlow' hp1 hp2 t]
    push_cast
    rfl
  · rw [ite_eq_right heq, add_zero]
    have hgt : q < stripedCdf s j a := lt_of_le_of_ne hmem (Ne.symm heq)
    have hhigh : (stripedNaturalsWithBits ν s).real {y | 2 ^ j + a < y} < 1 / 2 := by
      rw [show {y : ℕ | 2 ^ j + a < y} = {y | y < 2 ^ j + a + 1}ᶜ by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]; omega,
        probReal_compl_eq_one_sub MeasurableSet.of_discrete, hB]
      have := mul_lt_mul_of_pos_left hgt hp0
      linarith
    rw [isMedian_iff_eq_nat hlow hhigh t]
    push_cast
    constructor
    · rintro rfl; exact ⟨le_rfl, le_rfl⟩
    · rintro ⟨h4, h5⟩; exact le_antisymm h5 h4

end StripedNaturalsWithBits

namespace StripedRandomNaturals

variable {s : ℝ} {m : ℝ≥0}

theorem isProbabilityMeasure (hs : 1 < s) : IsProbabilityMeasure (stripedRandomNaturals s m) :=
  StripedNaturalsWithBits.isProbabilityMeasure hs

/-- **The bit length** is geometric with mean `m`. -/
theorem map_size (hs : 1 < s) : (stripedRandomNaturals s m).map Nat.size = geometricZero m :=
  StripedNaturalsWithBits.map_size hs

/-- **The tail**: `P(X ≥ 2^j) = ρ^(j+1)`, as for `random_naturals`. -/
theorem measureReal_ge_two_pow (hs : 1 < s) (j : ℕ) :
    (stripedRandomNaturals s m).real {n | 2 ^ j ≤ n} = ratio m ^ (j + 1) := by
  unfold stripedRandomNaturals
  rw [StripedNaturalsWithBits.measureReal_ge_two_pow hs, GeometricZero.measureReal_ge]

theorem bits_real_singleton (b : ℕ) : (geometricZero m).real {b} = ratio m ^ b / (1 + m) := by
  rw [measureReal_def, GeometricZero.measure_singleton, ENNReal.toReal_ofReal (by
    have := ratio_nonneg m; have := one_add_pos m; positivity)]

/-- **`P(0) = 1/(1 + m)`.** -/
theorem real_singleton_zero (hs : 1 < s) :
    (stripedRandomNaturals s m).real {0} = 1 / (1 + m) := by
  unfold stripedRandomNaturals
  rw [StripedNaturalsWithBits.real_singleton_zero hs, bits_real_singleton, pow_zero]

/-- **The probability of `2^j + x`**, `x < 2^j`: `ρ^(j+1)/(1 + m)` times the striped weight of
the low bits `x`. -/
theorem real_singleton_of_bits (hs : 1 < s) {j x : ℕ} (hx : x < 2 ^ j) :
    (stripedRandomNaturals s m).real {x + 2 ^ j}
      = ratio m ^ (j + 1) / (1 + m) * stripedWeight s j x := by
  unfold stripedRandomNaturals
  rw [StripedNaturalsWithBits.real_singleton_of_bits hs hx, bits_real_singleton]

/-- **Which moments exist**: `X^k` is integrable exactly when `ρ 2^k < 1`. -/
theorem integrable_pow_iff (hs : 1 < s) (k : ℕ) :
    Integrable (fun n => natVal n ^ k) (stripedRandomNaturals s m) ↔ ratio m * 2 ^ k < 1 := by
  unfold stripedRandomNaturals
  rw [integrable_natVal_pow_iff, StripedNaturalsWithBits.lintegral_pow_lt_top_iff_uniform hs,
    ← RandomNaturals.lintegral_pow_lt_top_iff]
  rfl

/-- **The mean**, for `m < 1`, is that of `random_naturals`: `m (m + 2) / (2 (1 − m²))`. -/
theorem mean_eq (hs : 1 < s) (hm : m < 1) :
    ∫ n, natVal n ∂(stripedRandomNaturals s m)
      = (m : ℝ) * (m + 2) / (2 * (1 - (m : ℝ) ^ 2)) := by
  unfold stripedRandomNaturals
  rw [StripedNaturalsWithBits.mean_eq_uniform hs, ← RandomNaturals.mean_eq hm]
  rfl

/-! ### Medians -/

/-- The level to reach inside the median binade, for `m > 1`:
`q = (ρ^(j+1) − 1/2)(1 + m)/ρ^(j+1)`. -/
noncomputable def _root_.Azurite.Probability.stripedMedianLevel (m : ℝ≥0) (j : ℕ) : ℝ :=
  (ratio m ^ (j + 1) - 1 / 2) / (ratio m ^ (j + 1) / (1 + m))

/-- **The medians, for `m > 1`**: with `j = ⌈log 2 / log(1 + 1/m)⌉ − 2`, `q` the
`stripedMedianLevel` and `a = stripedLevel s j q`, the only median is `2^j + a`, or the medians
are `[2^j + a, 2^j + a + 1]` when the cumulative striped probability of `a` is exactly `q`. -/
theorem isMedian_iff_of_one_lt (hs : 1 < s) (hm : 1 < m) (t : ℝ) :
    IsMedian natVal (stripedRandomNaturals s m) t ↔
      (2 : ℝ) ^ RandomNaturals.medianBits m
          + stripedLevel s (RandomNaturals.medianBits m)
            (stripedMedianLevel m (RandomNaturals.medianBits m)) ≤ t ∧
        t ≤ 2 ^ RandomNaturals.medianBits m
          + stripedLevel s (RandomNaturals.medianBits m)
            (stripedMedianLevel m (RandomNaturals.medianBits m))
          + (if stripedCdf s (RandomNaturals.medianBits m)
                (stripedLevel s (RandomNaturals.medianBits m)
                  (stripedMedianLevel m (RandomNaturals.medianBits m)))
              = stripedMedianLevel m (RandomNaturals.medianBits m) then 1 else 0) := by
  obtain ⟨h1, h2⟩ := RandomNaturals.medianBits_spec hm
  have hp := one_add_pos m
  have hρ : 0 < ratio m := by
    have : (0 : ℝ) < m := by
      have : (1 : ℝ) < m := by exact_mod_cast hm
      linarith
    exact div_pos this hp
  have h := StripedNaturalsWithBits.isMedian_iff (ν := geometricZero m) hs
    (RandomNaturals.medianBits m)
    (by rw [GeometricZero.measureReal_ge]; exact h1)
    (by rw [GeometricZero.measureReal_ge]; exact h2)
    (by rw [bits_real_singleton]; exact div_pos (pow_pos hρ _) hp) t
  rw [GeometricZero.measureReal_ge, bits_real_singleton] at h
  exact h

/-- **For `m < 1`** the only median is `0`. -/
theorem isMedian_iff_of_lt_one (hs : 1 < s) (hm : m < 1) (t : ℝ) :
    IsMedian natVal (stripedRandomNaturals s m) t ↔ t = 0 := by
  have := isProbabilityMeasure (m := m) hs
  have hp := one_add_pos m
  have hm' : (m : ℝ) < 1 := by exact_mod_cast hm
  have hρ : ratio m < 1 / 2 := by unfold ratio; rw [div_lt_iff₀ hp]; linarith
  have hlow : (stripedRandomNaturals s m).real {y | y < 0} < 1 / 2 := by
    rw [show {y : ℕ | y < 0} = ∅ by ext y; simp, measureReal_empty]; norm_num
  have hhigh : (stripedRandomNaturals s m).real {y | 0 < y} < 1 / 2 := by
    rw [show {y : ℕ | 0 < y} = {n | 2 ^ 0 ≤ n} by
      ext y; simp only [Set.mem_ofPred_eq, pow_zero]; omega,
      measureReal_ge_two_pow hs, zero_add, pow_one]
    exact hρ
  rw [isMedian_iff_eq_nat hlow hhigh t, Nat.cast_zero]

/-- **For `m = 1`** the medians are exactly the reals in `[0, 1]`. -/
theorem isMedian_iff_of_eq_one (hs : 1 < s) (t : ℝ) :
    IsMedian natVal (stripedRandomNaturals s 1) t ↔ 0 ≤ t ∧ t ≤ 1 := by
  have := isProbabilityMeasure (m := 1) hs
  have hρ : ratio 1 = 1 / 2 := by unfold ratio; norm_num
  have hlow : (stripedRandomNaturals s 1).real {y | y < 0 + 1} = 1 / 2 := by
    rw [show {y : ℕ | y < 0 + 1} = {n | 2 ^ 0 ≤ n}ᶜ by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, pow_zero]; omega,
      probReal_compl_eq_one_sub MeasurableSet.of_discrete, measureReal_ge_two_pow hs, zero_add,
      pow_one, hρ]
    norm_num
  have hp1 : 0 < (stripedRandomNaturals s 1).real {0} := by
    rw [real_singleton_zero hs]; norm_num
  have hp2 : 0 < (stripedRandomNaturals s 1).real {0 + 1} := by
    have h := real_singleton_of_bits (m := 1) hs (j := 0) (x := 0) (by norm_num)
    rw [show 0 + 2 ^ 0 = 0 + 1 by norm_num] at h
    rw [h, hρ]
    exact mul_pos (by norm_num) (StripedBits.weight_pos hs _ _ (by norm_num))
  rw [isMedian_iff_of_half_nat hlow hp1 hp2 t]
  simp

end StripedRandomNaturals

end Azurite.Probability
