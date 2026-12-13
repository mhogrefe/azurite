/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section17

@[expose] public section

/-!
# §7.17(ii) tools: absolutely monotone functions and their Taylor series

The hypothesis `AbsMono g R` says that `g : ℕ → ℝ → ℝ` is a family with `(g k)′ = g (k + 1)` on
`(−R, R)` and every `g k ≥ 0` on `[0, R)`. Under it:
* **Taylor bound** (`absTaylorSum_le`): the Taylor polynomials of `g 0` at `0` stay below `g 0` on
  `[0, R)`.
* **Bernstein's ratio** (`rem_mul_le`): `remₙ(t)/tⁿ` is nondecreasing on `(0, R)`, where `remₙ` is
  the Taylor remainder.
* **Convergence** (`hasSum_taylor`): the Taylor series converges to `g 0` on `[0, R)`, and on
  `(−R, R)` when `g 0` is even or odd.

The file also proves that power-series coefficients are unique (`eq_zero_of_hasSum_zero`).
-/

open Filter Topology Set Finset

namespace Azurite.DLMF

/-- `(g k)′ = g (k+1)` on `(−R, R)` and `g k ≥ 0` on `[0, R)`. -/
def AbsMono (g : ℕ → ℝ → ℝ) (R : ℝ) : Prop :=
  (∀ k, ∀ t ∈ Ioo (-R) R, HasDerivAt (g k) (g (k + 1) t) t) ∧ ∀ k, ∀ t ∈ Ico 0 R, 0 ≤ g k t

/-- The Taylor polynomial `∑_{k<N} g k 0 tᵏ/k!`. -/
noncomputable def absTaylorSum (g : ℕ → ℝ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ range N, g k 0 * t ^ k / k.factorial

/-- The Taylor remainder. -/
noncomputable def absTaylorRem (g : ℕ → ℝ → ℝ) (N : ℕ) (t : ℝ) : ℝ := g 0 t - absTaylorSum g N t

theorem AbsMono.shift {g : ℕ → ℝ → ℝ} {R : ℝ} (h : AbsMono g R) :
    AbsMono (fun k => g (k + 1)) R :=
  ⟨fun k => h.1 (k + 1), fun k => h.2 (k + 1)⟩

theorem absTaylorSum_succ_zero (g : ℕ → ℝ → ℝ) (N : ℕ) : absTaylorSum g (N + 1) 0 = g 0 0 := by
  rw [absTaylorSum, sum_range_succ']
  simp

theorem absTaylorRem_succ_zero (g : ℕ → ℝ → ℝ) (N : ℕ) : absTaylorRem g (N + 1) 0 = 0 := by
  rw [absTaylorRem, absTaylorSum_succ_zero, sub_self]

theorem hasDerivAt_taylorSum (g : ℕ → ℝ → ℝ) (N : ℕ) (t : ℝ) :
    HasDerivAt (absTaylorSum g (N + 1)) (absTaylorSum (fun k => g (k + 1)) N t) t := by
  have e : absTaylorSum g (N + 1) = fun t => g 0 0 +
      ∑ k ∈ range N, g (k + 1) 0 * t ^ (k + 1) / (k + 1).factorial := by
    funext t; rw [absTaylorSum, sum_range_succ']; simp; ring
  rw [e]
  have hs : HasDerivAt (fun t => ∑ k ∈ range N, g (k + 1) 0 * t ^ (k + 1) / (k + 1).factorial)
      (∑ k ∈ range N, g (k + 1) 0 * t ^ k / k.factorial) t := by
    apply HasDerivAt.fun_sum
    intro k _
    have := ((hasDerivAt_pow (k + 1) t).const_mul (g (k + 1) 0)).div_const
      ((k + 1).factorial : ℝ)
    convert this using 1
    rw [Nat.factorial_succ]; push_cast
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  exact hs.const_add _

theorem hasDerivAt_taylorRem {g : ℕ → ℝ → ℝ} {R : ℝ} (h : AbsMono g R) (N : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (-R) R) :
    HasDerivAt (absTaylorRem g (N + 1)) (absTaylorRem (fun k => g (k + 1)) N t) t :=
  (h.1 0 t ht).sub (hasDerivAt_taylorSum g N t)

/-- Monotonicity from a nonnegative derivative on `[a, b]`. -/
theorem le_of_hasDerivAt_nonneg {φ φ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ s ∈ Icc a b, HasDerivAt φ (φ' s) s) (hn : ∀ s ∈ Icc a b, 0 ≤ φ' s) : φ a ≤ φ b := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [(hd s (interior_subset hs)).deriv]; exact hn s (interior_subset hs))
  exact hm ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

theorem AbsMono.mono0 {g : ℕ → ℝ → ℝ} {R : ℝ} (h : AbsMono g R) (k : ℕ) {t s : ℝ} (ht : 0 ≤ t)
    (hts : t ≤ s) (hs : s < R) : g k t ≤ g k s :=
  le_of_hasDerivAt_nonneg hts (fun σ hσ => h.1 k σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
    (fun σ hσ => h.2 (k + 1) σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)

theorem absTaylorSum_nonneg {g : ℕ → ℝ → ℝ} {R : ℝ} (h : AbsMono g R) (hR : 0 < R) (N : ℕ) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ absTaylorSum g N t :=
  sum_nonneg fun k _ => div_nonneg (mul_nonneg (h.2 k 0 ⟨le_rfl, hR⟩) (pow_nonneg ht k))
    (by positivity)

/-- **Taylor bound**: `∑_{k<N} g k 0 tᵏ/k! ≤ g 0 t` on `[0, R)`. -/
theorem absTaylorSum_le : ∀ (N : ℕ) {g : ℕ → ℝ → ℝ} {R : ℝ}, AbsMono g R →
    ∀ t ∈ Ico 0 R, absTaylorSum g N t ≤ g 0 t
  | 0, g, R, h, t, ht => by simp [absTaylorSum]; exact h.2 0 t ht
  | N + 1, g, R, h, t, ht => by
    have hR : 0 < R := lt_of_le_of_lt ht.1 ht.2
    have key : absTaylorRem g (N + 1) 0 ≤ absTaylorRem g (N + 1) t := by
      refine le_of_hasDerivAt_nonneg ht.1 (fun s hs => hasDerivAt_taylorRem h N
        ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩) fun s hs => ?_
      have := absTaylorSum_le N h.shift s ⟨hs.1, by linarith [hs.2, ht.2]⟩
      simp only [absTaylorRem]; linarith
    rw [absTaylorRem_succ_zero] at key
    simp only [absTaylorRem] at key
    linarith

theorem absTaylorRem_nonneg {g : ℕ → ℝ → ℝ} {R : ℝ} (h : AbsMono g R) (N : ℕ) {t : ℝ}
    (ht : t ∈ Ico 0 R) : 0 ≤ absTaylorRem g N t := by
  have := absTaylorSum_le N h t ht; simp only [absTaylorRem]; linarith

/-- **Bernstein's ratio**: `remₙ(t) sⁿ ≤ remₙ(s) tⁿ` for `0 < t ≤ s < R`. -/
theorem rem_mul_le : ∀ (N : ℕ) {g : ℕ → ℝ → ℝ} {R : ℝ}, AbsMono g R →
    ∀ t s : ℝ, 0 < t → t ≤ s → s < R →
      absTaylorRem g N t * s ^ N ≤ absTaylorRem g N s * t ^ N
  | 0, g, R, h, t, s, ht, hts, hs => by
    simp only [absTaylorRem, absTaylorSum, range_zero, sum_empty, sub_zero, pow_zero, mul_one]
    exact h.mono0 0 ht.le hts hs
  | N + 1, g, R, h, t, s, ht, hts, hs => by
    set H := absTaylorRem g (N + 1)
    set H₁ := absTaylorRem (fun k => g (k + 1)) N
    have hIH := rem_mul_le N h.shift
    -- the comparison also holds at `σ = 0`
    have hext : ∀ σ τ : ℝ, 0 ≤ σ → σ ≤ τ → 0 < τ → τ < R → H₁ σ * τ ^ N ≤ H₁ τ * σ ^ N := by
      intro σ τ hσ hστ hτ hτR
      rcases eq_or_lt_of_le hσ with h0 | h0
      · subst h0
        rcases N with _ | n
        · simp only [H₁, absTaylorRem, absTaylorSum, range_zero, sum_empty, sub_zero, pow_zero,
            mul_one]
          exact h.shift.mono0 0 le_rfl hστ hτR
        · simp only [H₁, absTaylorRem_succ_zero, zero_mul]
          simp
      · exact hIH σ τ h0 hστ hτR
    have hd : ∀ σ ∈ Ioo (-R) R, HasDerivAt H (H₁ σ) σ := fun σ hσ => hasDerivAt_taylorRem h N hσ
    -- step A: `(N+1) H τ ≤ τ H₁ τ`
    have hA : ∀ τ : ℝ, 0 < τ → τ < R → (N + 1) * H τ ≤ τ * H₁ τ := by
      intro τ hτ hτR
      have hχ := le_of_hasDerivAt_nonneg (a := 0) (b := τ) hτ.le
        (φ := fun σ => H₁ τ * σ ^ (N + 1) - (N + 1) * τ ^ N * H σ)
        (φ' := fun σ => H₁ τ * ((N + 1) * σ ^ N) - (N + 1) * τ ^ N * H₁ σ)
        (fun σ hσ => by
          have := ((hasDerivAt_pow (N + 1) σ).const_mul (H₁ τ)).sub
            ((hd σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩).const_mul ((N + 1) * τ ^ N))
          convert this using 1; push_cast; ring)
        (fun σ hσ => by
          have := hext σ τ hσ.1 hσ.2 hτ hτR
          nlinarith)
      have h0 : H 0 = 0 := absTaylorRem_succ_zero g N
      simp only [h0, mul_zero, sub_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        not_false_eq_true, zero_pow] at hχ
      have hτN : 0 < τ ^ N := pow_pos hτ N
      have : (N + 1) * H τ * τ ^ N ≤ τ * H₁ τ * τ ^ N := by
        have e : H₁ τ * τ ^ (N + 1) = τ * H₁ τ * τ ^ N := by ring
        linarith
      exact le_of_mul_le_mul_right this hτN
    -- step B: `H σ / σ^{N+1}` is nondecreasing on `[t, s]`
    have hB := le_of_hasDerivAt_nonneg hts (φ := fun σ => H σ / σ ^ (N + 1))
      (φ' := fun σ => (H₁ σ * σ ^ (N + 1) - H σ * ((N + 1) * σ ^ N)) / (σ ^ (N + 1)) ^ 2)
      (fun σ hσ => by
        have hσ0 : 0 < σ := by linarith [hσ.1]
        have := (hd σ ⟨by linarith, by linarith [hσ.2]⟩).div (hasDerivAt_pow (N + 1) σ)
          (pow_pos hσ0 _).ne'
        convert this using 1; push_cast; ring)
      (fun σ hσ => by
        have hσ0 : 0 < σ := by linarith [hσ.1]
        have := hA σ hσ0 (by linarith [hσ.2])
        apply div_nonneg _ (by positivity)
        have e : H₁ σ * σ ^ (N + 1) - H σ * ((N + 1) * σ ^ N) =
            σ ^ N * (σ * H₁ σ - (N + 1) * H σ) := by ring
        rw [e]
        exact mul_nonneg (pow_nonneg hσ0.le N) (by linarith))
    rw [div_le_div_iff₀ (pow_pos ht _) (pow_pos (by linarith) _)] at hB
    exact hB

/-- **Taylor convergence on `[0, R)`.** -/
theorem hasSum_absTaylor_Ico {g : ℕ → ℝ → ℝ} {R : ℝ} (h : AbsMono g R) {t : ℝ}
    (ht : t ∈ Ico 0 R) : HasSum (fun k => g k 0 * t ^ k / k.factorial) (g 0 t) := by
  have hR : 0 < R := lt_of_le_of_lt ht.1 ht.2
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => div_nonneg (mul_nonneg (h.2 k 0 ⟨le_rfl, hR⟩)
    (pow_nonneg ht.1 k)) (by positivity))]
  have hrem : Tendsto (fun N => absTaylorRem g N t) atTop (𝓝 0) := by
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun N hN => ?_)
      obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
      exact (absTaylorRem_succ_zero g n).symm
    · set s := (t + R) / 2
      have hts : t < s := by simp only [s]; linarith [ht.2]
      have hsR : s < R := by simp only [s]; linarith [ht.2]
      have hs0 : 0 < s := by linarith
      have hq : Tendsto (fun N : ℕ => g 0 s * (t / s) ^ N) atTop (𝓝 0) := by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg h0.le hs0.le)
          ((div_lt_one hs0).2 hts)).const_mul (g 0 s)
        simpa using this
      refine squeeze_zero (fun N => absTaylorRem_nonneg h N ht) (fun N => ?_) hq
      have h1 := rem_mul_le N h t s h0 hts.le hsR
      have h2 : absTaylorRem g N s ≤ g 0 s := by
        have := absTaylorSum_nonneg h hR N hs0.le; simp only [absTaylorRem]; linarith
      have hsN : 0 < s ^ N := pow_pos hs0 N
      rw [div_pow, mul_div_assoc', le_div_iff₀ hsN]
      have := absTaylorRem_nonneg h N ⟨hs0.le, hsR⟩
      nlinarith [pow_nonneg h0.le N]
  have := (tendsto_const_nhds (x := g 0 t)).sub hrem
  simp only [sub_zero] at this
  refine this.congr fun N => ?_
  simp only [absTaylorRem, absTaylorSum]; ring

/-- Parity: if `g 0 (−t) = ε g 0 t` then `g k (−t) = ε (−1)ᵏ g k t`. -/
theorem AbsMono.parity {g : ℕ → ℝ → ℝ} {R : ℝ} (h : AbsMono g R) {ε : ℝ}
    (hε : ∀ t ∈ Ioo (-R) R, g 0 (-t) = ε * g 0 t) :
    ∀ k, ∀ t ∈ Ioo (-R) R, g k (-t) = ε * (-1) ^ k * g k t := by
  intro k
  induction k with
  | zero => intro t ht; simpa using hε t ht
  | succ k ih =>
    intro t ht
    have ht' : -t ∈ Ioo (-R) R := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hA : HasDerivAt (fun σ => g k (-σ)) (g (k + 1) (-t) * (-1)) t :=
      (h.1 k (-t) ht').comp t (hasDerivAt_neg t)
    have hB : HasDerivAt (fun σ => ε * (-1) ^ k * g k σ) (ε * (-1) ^ k * g (k + 1) t) t :=
      (h.1 k t ht).const_mul _
    have heq : (fun σ => g k (-σ)) =ᶠ[𝓝 t] fun σ => ε * (-1) ^ k * g k σ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun σ hσ => ih σ hσ
    have := hA.unique (hB.congr_of_eventuallyEq heq)
    rw [pow_succ]
    linarith

/-- **Taylor convergence on `(−R, R)`** for even or odd `g 0`. -/
theorem hasSum_absTaylor {g : ℕ → ℝ → ℝ} {R : ℝ} (h : AbsMono g R) {ε : ℝ} (hε2 : ε ^ 2 = 1)
    (hε : ∀ t ∈ Ioo (-R) R, g 0 (-t) = ε * g 0 t) {t : ℝ} (ht : t ∈ Ioo (-R) R) :
    HasSum (fun k => g k 0 * t ^ k / k.factorial) (g 0 t) := by
  rcases le_or_gt 0 t with h0 | h0
  · exact hasSum_absTaylor_Ico h ⟨h0, ht.2⟩
  · have hR : 0 < R := by linarith [ht.2, ht.1]
    have hm := hasSum_absTaylor_Ico h (t := -t) ⟨by linarith, by linarith [ht.1]⟩
    have hpar := h.parity hε
    have hk : ∀ k, (-1 : ℝ) ^ k * g k 0 = ε * g k 0 := fun k => by
      have := hpar k 0 ⟨by linarith, hR⟩
      rw [neg_zero] at this
      have e : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      calc (-1 : ℝ) ^ k * g k 0 = (-1) ^ k * (ε * (-1) ^ k * g k 0) := by rw [← this]
        _ = ε * ((-1) ^ k) ^ 2 * g k 0 := by ring
        _ = ε * g k 0 := by rw [e, mul_one]
    have := hm.mul_left ε
    have e1 : ε * g 0 (-t) = g 0 t := by
      have := hε t ht
      rw [this, ← mul_assoc, ← sq, hε2, one_mul]
    rw [e1] at this
    refine this.congr_fun fun k => ?_
    have e2 : t ^ k = (-1) ^ k * (-t) ^ k := by rw [← mul_pow]; simp
    rw [e2, mul_div_assoc', ← mul_assoc, ← mul_assoc, ← hk k]
    ring

/-- **Uniqueness of power-series coefficients**: if `∑ eₙ tⁿ = 0` on `(0, ρ)` and
`∑ |eₙ| ρⁿ < ∞`, then `e = 0`. -/
theorem eq_zero_of_hasSum_zero {e : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hs : Summable fun n => |e n| * ρ ^ n) (h : ∀ t ∈ Ioo 0 ρ, HasSum (fun n => e n * t ^ n) 0) :
    ∀ n, e n = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    -- the shifted series `∑ e_{n+m+1} ρⁿ`
    have hs' : Summable fun n => |e (n + m + 1)| * ρ ^ n := by
      have := (summable_nat_add_iff (m + 1)).2 hs
      have := this.mul_left (ρ ^ (m + 1))⁻¹
      refine this.congr fun n => ?_
      rw [show n + (m + 1) = n + m + 1 by ring, pow_add]
      field_simp
      ring
    set C := ∑' n, |e (n + m + 1)| * ρ ^ n
    have hC : 0 ≤ C := tsum_nonneg fun n => by positivity
    have hbound : ∀ t ∈ Ioo 0 ρ, |e m| ≤ t * C := by
      intro t ht
      have h1 := h t ht
      -- drop the first `m` terms (they vanish)
      have h2 : HasSum (fun n => e (n + m) * t ^ (n + m)) 0 := by
        rw [← hasSum_nat_add_iff' m] at h1
        have hz : ∑ i ∈ range m, e i * t ^ i = 0 :=
          Finset.sum_eq_zero fun k hk => by rw [ih k (Finset.mem_range.1 hk), zero_mul]
        rwa [hz, sub_zero] at h1
      have h3 : HasSum (fun n => e (n + m) * t ^ n) 0 := by
        have := h2.mul_left (t ^ m)⁻¹
        simp only [mul_zero] at this
        refine this.congr_fun fun n => ?_
        have : t ^ m ≠ 0 := pow_ne_zero _ ht.1.ne'
        rw [pow_add]; field_simp
      have h4 := (hasSum_nat_add_iff' 1).2 h3
      simp only [sum_range_one, zero_add, pow_zero, mul_one, zero_sub] at h4
      have h5 : -e m = ∑' n, e (n + 1 + m) * t ^ (n + 1) := h4.tsum_eq.symm
      have hsum : Summable fun n => |e (n + 1 + m)| * (t * ρ ^ n) := by
        refine (hs'.mul_left t).congr fun n => ?_
        rw [show n + 1 + m = n + m + 1 by ring]; ring
      have h6 : |∑' n, e (n + 1 + m) * t ^ (n + 1)| ≤ ∑' n, |e (n + 1 + m)| * (t * ρ ^ n) := by
        rw [← Real.norm_eq_abs]
        refine (norm_tsum_le_tsum_norm ?_).trans (Summable.tsum_le_tsum (fun n => ?_) ?_ hsum)
        · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsum
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos ht.1, pow_succ']
          gcongr <;> linarith [ht.1, ht.2]
        · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos ht.1, pow_succ']
          gcongr <;> linarith [ht.1, ht.2]
        · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsum
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos ht.1, pow_succ']
          gcongr <;> linarith [ht.1, ht.2]
      have h7 : ∑' n, |e (n + 1 + m)| * (t * ρ ^ n) = t * C := by
        rw [← tsum_mul_left]; congr 1; funext n
        rw [show n + 1 + m = n + m + 1 by ring]; ring
      rw [h7, ← h5, abs_neg] at h6
      exact h6
    by_contra hne
    have hpos : 0 < |e m| := abs_pos.2 hne
    set t := min (ρ / 2) (|e m| / (2 * (C + 1)))
    have ht0 : 0 < t := lt_min (by linarith) (by positivity)
    have htρ : t < ρ := (min_le_left _ _).trans_lt (by linarith)
    have := hbound t ⟨ht0, htρ⟩
    have h1 : t * C ≤ |e m| / (2 * (C + 1)) * C := by
      gcongr; exact min_le_right _ _
    have h2 : |e m| / (2 * (C + 1)) * C < |e m| := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith

end Azurite.DLMF
