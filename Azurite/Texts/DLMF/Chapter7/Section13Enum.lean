/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section13Sqrt

@[expose] public section

/-!
# §7.13(i)–(ii): the solutions of `erfc v = c`, enumerated

`Sol c` is the set of solutions of `erfc v = c` with `0 < ℜv < ℑv`.
- Each solution of large modulus has an index `k`, with `|v|² ≈ 2ℓ_k`, `ℓ_k = (k − ⅛)π`, and the
  asymptotics of 7.13.1 (`sol_data`).
- The counts give exactly `N − 1` solutions with `ℜ(e^{−iπ/4}v) < X_N`, hence exactly one per band
  `X_k ≤ ℜ(e^{−iπ/4}v) < X_{k+1}` for large `k`.
- Listing the finitely many small solutions by modulus, followed by the band solutions, enumerates
  `Sol c` in order of increasing modulus (`enum_of_count`).
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-- `ℓ_k = (k − ⅛)π`. -/
noncomputable def ellK (k : ℕ) : ℝ := (k - 1 / 8) * π
/-- `μ_k = ln(c√π) + ½ ln(2ℓ_k) = ln(cλ_k√(2π))`. -/
noncomputable def muK (c : ℝ) (k : ℕ) : ℝ := Real.log (c * √π) + Real.log (2 * ellK k) / 2

/-- The solutions of `erfc v = c` with `0 < ℜv < ℑv`. -/
def Sol (c : ℝ) : Set ℂ := {v | 0 < v.re ∧ v.re < v.im ∧ erfc v = c}

/-- `ℜ(e^{−iπ/4} v)`. -/
noncomputable def reU (v : ℂ) : ℝ := (v.re + v.im) * (√2 / 2)

theorem log_le_four_sqrt_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 4 * √√x := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (Real.sqrt_pos.2 hx))
  rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hx.le] at h1
  linarith

/-- For large `ℓ`: `μ ≤ ℓ/8`, `μ²/ℓ ≤ 1/16`, `3μ/ℓ ≤ 1/16`, where `μ = L + ½ ln(2ℓ)`. -/
theorem mu_small (L : ℝ) : ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ∀ ℓ ≥ ℓ₀,
    L + Real.log (2 * ℓ) / 2 ≤ ℓ / 8 ∧ (L + Real.log (2 * ℓ) / 2) ^ 2 / ℓ ≤ 1 / 16 ∧
      3 * (L + Real.log (2 * ℓ) / 2) / ℓ ≤ 1 / 16 := by
  set Q : ℝ := 17 + |L|
  refine ⟨Q ^ 4 / 2, by positivity, fun ℓ hℓ => ?_⟩
  have hQ : 17 ≤ Q := by simp only [Q]; linarith [abs_nonneg L]
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓ
  set q := √√(2 * ℓ) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq4 : q ^ 4 = 2 * ℓ := by
    rw [hq, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  have hqQ : Q ≤ q := by
    by_contra h
    push Not at h
    have : q ^ 4 < Q ^ 4 := pow_lt_pow_left₀ h hq0 (by norm_num)
    linarith
  have hlog := log_le_four_sqrt_sqrt (x := 2 * ℓ) (by positivity)
  rw [← hq] at hlog
  have hq17 : 17 ≤ q := hQ.trans hqQ
  have hLq : |L| ≤ q := by simp only [Q] at hqQ; linarith
  have h1 : 0 ≤ Real.log (2 * ℓ) :=
    Real.log_nonneg (by rw [← hq4]; exact one_le_pow₀ (by linarith))
  set μ := L + Real.log (2 * ℓ) / 2 with hμdef
  have hμ : μ ≤ 3 * q := by have := le_abs_self L; linarith
  have hμ0 : -(3 * q) ≤ μ := by have := neg_abs_le L; linarith
  have hℓq : ℓ = q ^ 4 / 2 := by linarith
  have hsq : μ ^ 2 ≤ 9 * q ^ 2 := by nlinarith
  have hq3 : 0 < q ^ 3 := pow_pos (by linarith) 3
  have hq2 : 0 < q ^ 2 := pow_pos (by linarith) 2
  rw [hℓq]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith

theorem reU_sq (v : ℂ) : reU v ^ 2 = (‖v ^ 2‖ + (v ^ 2).im) / 2 := by
  rw [reU, mul_pow, div_pow, Real.sq_sqrt (by norm_num), norm_pow, Complex.sq_norm, normSq_apply]
  simp [sq]
  ring

theorem norm_data {s : ℂ} {ℓ μ : ℝ} (hℓ : 24 ≤ ℓ) (hμ : 1 ≤ μ) (hμ2 : μ ^ 2 / ℓ ≤ 1 / 16)
    (he : ‖s - ((2 * ℓ : ℝ) : ℂ) * I + μ‖ ≤ 1 / 16) :
    |‖s‖ - 2 * ℓ| ≤ 1 / 4 ∧ |(‖s‖ + s.im) / 2 - 2 * ℓ| ≤ 1 / 4 := by
  have hℓ0 : 0 < ℓ := by linarith
  set e : ℂ := s - ((2 * ℓ : ℝ) : ℂ) * I + μ with he_def
  have hims : s.im = 2 * ℓ + e.im := by simp [he_def]
  have hres : s.re = -μ + e.re := by simp [he_def]
  have hie : |e.im| ≤ 1 / 16 := (abs_im_le_norm e).trans he
  have hre' : |e.re| ≤ 1 / 16 := (abs_re_le_norm e).trans he
  have hns : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
  have hs1 : s.im ≤ ‖s‖ := (le_abs_self _).trans (abs_im_le_norm s)
  have hsre2 : s.re ^ 2 ≤ 4 * μ ^ 2 := by rw [hres]; rw [abs_le] at hre'; nlinarith
  rw [abs_le] at hie
  have hsim : 2 * ℓ - 1 / 16 ≤ s.im := by rw [hims]; linarith
  have hgap : ‖s‖ - s.im ≤ 1 / 12 := by
    have h3 : 0 < ‖s‖ + s.im := by linarith
    have h4 : ‖s‖ - s.im = s.re ^ 2 / (‖s‖ + s.im) := by
      field_simp; nlinarith
    rw [h4, div_le_iff₀ h3]
    rw [div_le_iff₀ hℓ0] at hμ2
    nlinarith
  rw [hims] at hs1 hgap
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- **The data of a large solution**: its index `k`, `|v|² ≈ 2ℓ_k`, `ℜ(e^{−iπ/4}v)² ≈ 2ℓ_k`, and the
asymptotics of 7.13.1. -/
theorem sol_data {c : ℝ} (hc : 0 < c) : ∃ S₁ C : ℝ, ∀ v ∈ Sol c, S₁ ≤ ‖v‖ ^ 2 → ∃ k : ℕ, 1 ≤ k ∧
    |‖v‖ ^ 2 - 2 * ellK k| ≤ 1 / 4 ∧ |reU v ^ 2 - 2 * ellK k| ≤ 1 / 4 ∧
    |v.re - zeroX (√(ellK k)) (muK c k)| ≤ C * muK c k ^ 3 / √(ellK k) ^ 5 ∧
    |v.im - zeroY (√(ellK k)) (muK c k)| ≤ C * muK c k ^ 3 / √(ellK k) ^ 5 := by
  obtain ⟨S₀, B, hB, hloc⟩ := loc_estimate hc
  obtain ⟨ℓ₀, hℓ₀, hsmall⟩ := mu_small (Real.log (c * √π))
  refine ⟨max S₀ (8 / 3 * ℓ₀), 4 * (6 + B) + 4, fun v ⟨hre, hlt, hcv⟩ hS => ?_⟩
  obtain ⟨k, hk1, hμ1, hℓ24, hℓv, he1, he2⟩ := hloc v hre hlt hcv ((le_max_left _ _).trans hS)
  lift k to ℕ using (by omega)
  refine ⟨k, by exact_mod_cast hk1, ?_⟩
  have hellK : ellK k = ((k : ℤ) - 1 / 8 : ℝ) * π := by simp [ellK]
  have hmuK : muK c k = Real.log (c * √π) + Real.log (2 * (((k : ℤ) - 1 / 8 : ℝ) * π)) / 2 := by
    simp [muK, ellK]
  rw [hellK, hmuK]
  set ℓ : ℝ := ((k : ℤ) - 1 / 8 : ℝ) * π with hℓ
  set μ : ℝ := Real.log (c * √π) + Real.log (2 * ℓ) / 2 with hμ
  have hℓℓ₀ : ℓ₀ ≤ ℓ := by
    have := (le_max_right _ _).trans hS; linarith
  obtain ⟨hμℓ, hμ2, hμ3⟩ := hsmall ℓ hℓℓ₀
  have hℓ0 : 0 < ℓ := by linarith
  have hasy := sqrt_asymp hre hℓ24 hμ1 hμℓ (B := 6 + B) (by linarith) he2
  have hnd := norm_data (s := v ^ 2) hℓ24 hμ1 hμ2 (he1.trans hμ3)
  have hnv : ‖v‖ ^ 2 = ‖v ^ 2‖ := by rw [norm_pow]
  refine ⟨by rw [hnv]; exact hnd.1, by rw [reU_sq]; exact hnd.2,
    hasy.1.trans (le_of_eq (by ring)), hasy.2.trans (le_of_eq (by ring))⟩

/-! ### The counts in terms of `v` -/

theorem ω8_mul_re' (u : ℂ) : (ω8 * u).re = √2 / 2 * (u.re - u.im) := ω8_mul_re u

theorem ω8_mul_im (u : ℂ) : (ω8 * u).im = √2 / 2 * (u.re + u.im) := by
  rw [ω8_eq]; simp [mul_im]; ring

theorem reU_ω8_mul (u : ℂ) : reU (ω8 * u) = u.re := by
  rw [reU, ω8_mul_re', ω8_mul_im]
  have h : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination (u.re / 2) * h

theorem conj_ω8_mul_re (v : ℂ) : ((starRingEnd ℂ) ω8 * v).re = reU v := by
  rw [conj_ω8, reU]; simp [mul_re]; ring

theorem conj_ω8_mul_im (v : ℂ) : ((starRingEnd ℂ) ω8 * v).im = √2 / 2 * (v.im - v.re) := by
  rw [conj_ω8]; simp [mul_im]; ring

theorem ω8_conj_mul (v : ℂ) : ω8 * ((starRingEnd ℂ) ω8 * v) = v := by
  rw [← mul_assoc, ω8_mul_conj, one_mul]

/-- A count hypothesis: `#{v ∈ Sol c : ℜ(e^{−iπ/4}v) < X_N} = N − 1` for all large `N`. -/
def SolCount (c : ℝ) : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, {v | v ∈ Sol c ∧ reU v < sqX N}.Finite ∧
    ({v | v ∈ Sol c ∧ reU v < sqX N}.ncard : ℝ) = N - 1

theorem solCount_of_finset {c : ℝ} {N : ℕ} {Z : Finset ℂ}
    (hZ : ∀ v, v ∈ Z ↔ v ∈ Sol c ∧ reU v < sqX N)
    (hcard : (Z.card : ℝ) = N - 1) :
    {v | v ∈ Sol c ∧ reU v < sqX N}.Finite ∧
      ({v | v ∈ Sol c ∧ reU v < sqX N}.ncard : ℝ) = N - 1 := by
  have e : {v | v ∈ Sol c ∧ reU v < sqX N} = ↑Z := by ext v; simp [hZ]
  rw [e]
  exact ⟨Z.finite_toSet, by rw [Set.ncard_coe_finset]; exact hcard⟩

theorem solCount_two : SolCount 2 := by
  obtain ⟨N₀, hN₀⟩ := squareSide_eventually
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨Z, hZ, hcard⟩ := erfc_two_card (hN₀ N hN)
  refine solCount_of_finset (Z := Z.image (ω8 * ·)) (fun v => ?_)
    (by rw [Finset.card_image_of_injective _ (mul_right_injective₀ ω8_ne_zero)]; exact hcard)
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨⟨hre, him⟩, h2⟩ := (hZ u).1 hu
    refine ⟨⟨?_, ?_, h2⟩, by rw [reU_ω8_mul]; exact hre.2⟩
    · by_contra h
      push Not at h
      have h0 : erfc (-(ω8 * u)) = 0 := by rw [dlmf_7_4_2, h2]; ring
      have := (dlmf_7_13_ii_sector h0).1
      have : |arg (-(ω8 * u))| ≤ π / 2 := abs_arg_le_pi_div_two_iff.2 (by simpa using h)
      linarith
    · rw [ω8_mul_re', ω8_mul_im]
      nlinarith [him.1, (by positivity : (0 : ℝ) < √2 / 2)]
  · rintro ⟨⟨hre, hlt, h2⟩, hX⟩
    refine ⟨(starRingEnd ℂ) ω8 * v, (hZ _).2 ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩, ω8_conj_mul v⟩
    · rw [conj_ω8_mul_re, reU]
      exact mul_pos (by linarith) (by positivity)
    · rw [conj_ω8_mul_re]; exact hX
    · rw [conj_ω8_mul_im]; nlinarith [(by positivity : (0 : ℝ) < √2 / 2)]
    · rw [conj_ω8_mul_im]
      have : √2 / 2 * (v.im - v.re) < reU v := by
        rw [reU]; nlinarith [(by positivity : (0 : ℝ) < √2 / 2)]
      linarith
    · rw [ω8_conj_mul]; exact h2

theorem solCount_one : SolCount 1 := by
  obtain ⟨N₀, hN₀⟩ := squareSide_eventually
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨Z, hZ, hcard⟩ := erf_card (hN₀ N hN)
  refine solCount_of_finset (Z := Z.image (ω8 * ·)) (fun v => ?_)
    (by rw [Finset.card_image_of_injective _ (mul_right_injective₀ ω8_ne_zero)]; exact hcard)
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨⟨hre, him, hlt⟩, h0⟩ := (hZ u).1 hu
    refine ⟨⟨?_, ?_, ?_⟩, by rw [reU_ω8_mul]; exact hre.2⟩
    · rw [ω8_mul_re']; nlinarith [(by positivity : (0 : ℝ) < √2 / 2)]
    · rw [ω8_mul_re', ω8_mul_im]; nlinarith [him.1, (by positivity : (0 : ℝ) < √2 / 2)]
    · rw [dlmf_7_2_2, h0]; push_cast; ring
  · rintro ⟨⟨hre, hlt, h1⟩, hX⟩
    refine ⟨(starRingEnd ℂ) ω8 * v, (hZ _).2 ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ?_⟩, ω8_conj_mul v⟩
    · rw [conj_ω8_mul_re, reU]
      exact mul_pos (by linarith) (by positivity)
    · rw [conj_ω8_mul_re]; exact hX
    · rw [conj_ω8_mul_im]; nlinarith [(by positivity : (0 : ℝ) < √2 / 2)]
    · rw [conj_ω8_mul_im]
      have : √2 / 2 * (v.im - v.re) < reU v := by
        rw [reU]; nlinarith [(by positivity : (0 : ℝ) < √2 / 2)]
      linarith
    · rw [conj_ω8_mul_im, conj_ω8_mul_re, reU]; nlinarith [(by positivity : (0 : ℝ) < √2 / 2)]
    · rw [ω8_conj_mul]
      have := dlmf_7_2_2 v
      rw [h1] at this
      push_cast at this
      linear_combination this

/-! ### The enumeration -/

theorem sqX_sq {N : ℕ} (hN : 1 ≤ N) : sqX N ^ 2 = 2 * π * N - 5 * π / 4 := by
  refine Real.sq_sqrt ?_
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith [Real.pi_pos]

theorem sqX_mono : Monotone sqX := fun a b h => Real.sqrt_le_sqrt (by
  have : (a : ℝ) ≤ b := by exact_mod_cast h
  nlinarith [Real.pi_pos])

theorem two_ellK (k : ℕ) : 2 * ellK k = 2 * π * k - π / 4 := by unfold ellK; ring

theorem reU_pos {v : ℂ} {c : ℝ} (hv : v ∈ Sol c) : 0 < reU v := by
  obtain ⟨h1, h2, -⟩ := hv; unfold reU; exact mul_pos (by linarith) (by positivity)

theorem reU_sq_le (v : ℂ) : reU v ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [reU_sq, ← norm_pow]
  have := (le_abs_self _).trans (abs_im_le_norm (v ^ 2))
  linarith

/-- The index and the squares: for a large solution of index `k`, `ℜ(e^{−iπ/4}v) < X_N` iff
`k ≤ N − 1`. -/
theorem index_iff {v : ℂ} {c : ℝ} (hv : v ∈ Sol c) {k N : ℕ} (hN : 1 ≤ N)
    (hk : |reU v ^ 2 - 2 * ellK k| ≤ 1 / 4) : reU v < sqX N ↔ k + 1 ≤ N := by
  have hπ := Real.pi_gt_three
  have hr := reU_pos hv
  have hX := sqX_sq hN
  rw [two_ellK, abs_le] at hk
  have hX0 : 0 ≤ sqX N := Real.sqrt_nonneg _
  constructor
  · intro h
    have h2 : reU v ^ 2 < sqX N ^ 2 := pow_lt_pow_left₀ h hr.le (by norm_num)
    rw [hX] at h2
    have : (k : ℝ) < N - 1 / 2 + 1 / 8 := by nlinarith
    have : (k : ℝ) < N := by linarith
    have : k < N := by exact_mod_cast this
    omega
  · intro h
    have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast h
    have h2 : reU v ^ 2 < sqX N ^ 2 := by rw [hX]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hX0 h2

/-- **The enumeration**: a count hypothesis yields an enumeration of `Sol c` by increasing modulus,
with the asymptotics of 7.13.1 for the `(n + 1)`-th solution. -/
theorem enum_of_count {c : ℝ} (hc : 0 < c) (hcount : SolCount c) :
    ∃ z : ℕ → ℂ, (∀ n, z n ∈ Sol c) ∧ (∀ v ∈ Sol c, ∃! n, z n = v) ∧
      Monotone (fun n => ‖z n‖) ∧ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        |(z n).re - zeroX (√(ellK (n + 1))) (muK c (n + 1))| ≤
          C * muK c (n + 1) ^ 3 / √(ellK (n + 1)) ^ 5 ∧
        |(z n).im - zeroY (√(ellK (n + 1))) (muK c (n + 1))| ≤
          C * muK c (n + 1) ^ 3 / √(ellK (n + 1)) ^ 5 := by
  classical
  have hπ := Real.pi_gt_three
  have hπ4 := Real.pi_lt_four
  obtain ⟨N₀, hN₀⟩ := hcount
  obtain ⟨S₁, C, hdata⟩ := sol_data hc
  set Fs : ℕ → Set ℂ := fun N => {v | v ∈ Sol c ∧ reU v < sqX N} with hFs
  -- the threshold `K₀`
  obtain ⟨K₀, hK₀N, hK₀1, hK₀S⟩ : ∃ K₀ : ℕ, N₀ ≤ K₀ ∧ 1 ≤ K₀ ∧ S₁ ≤ 2 * π * K₀ - 5 * π / 4 := by
    refine ⟨N₀ + 1 + ⌈|S₁|⌉₊, by omega, by omega, ?_⟩
    have := Nat.le_ceil |S₁|
    have := le_abs_self S₁
    push_cast
    nlinarith [N₀.cast_nonneg (α := ℝ), (⌈|S₁|⌉₊).cast_nonneg (α := ℝ)]
  have hFsub : ∀ {a b : ℕ}, a ≤ b → Fs a ⊆ Fs b := fun h v hv =>
    ⟨hv.1, lt_of_lt_of_le hv.2 (sqX_mono h)⟩
  have hfin : ∀ N ≥ K₀, (Fs N).Finite := fun N hN => (hN₀ N (hK₀N.trans hN)).1
  have hcardF : ∀ N ≥ K₀, ((Fs N).ncard : ℝ) = N - 1 := fun N hN => (hN₀ N (hK₀N.trans hN)).2
  -- large solutions and their indices
  have hlarge : ∀ v ∈ Sol c, ∀ N ≥ K₀, sqX N ≤ reU v → S₁ ≤ ‖v‖ ^ 2 := by
    intro v hv N hN h
    have h1 : sqX N ^ 2 ≤ reU v ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [sqX_sq (hK₀1.trans hN)] at h1
    have : (K₀ : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith [reU_sq_le v]
  -- the bands
  set band : ℕ → Set ℂ := fun k => Fs (k + 1) \ Fs k with hband
  have hband1 : ∀ k ≥ K₀, (band k).ncard = 1 := by
    intro k hk
    have h := Set.ncard_sdiff_add_ncard_of_subset (hFsub (Nat.le_succ k)) (hfin (k + 1) (by omega))
    have h1 := hcardF (k + 1) (by omega)
    have h2 := hcardF k hk
    have : ((band k).ncard : ℝ) + (k - 1) = (k + 1 : ℕ) - 1 := by
      rw [← h1, ← h2]; exact_mod_cast h
    push_cast at this
    exact_mod_cast (by linarith : ((band k).ncard : ℝ) = 1)
  have hbandex : ∀ k ≥ K₀, ∃ a, band k = {a} := fun k hk => Set.ncard_eq_one.1 (hband1 k hk)
  set b : ℕ → ℂ := fun k => if hk : K₀ ≤ k then Classical.choose (hbandex k hk) else 0 with hb
  have hbspec : ∀ k ≥ K₀, band k = {b k} := fun k hk => by
    simp only [hb, hk, ↓reduceDIte]; exact Classical.choose_spec (hbandex k hk)
  have hbmem : ∀ k ≥ K₀, b k ∈ band k := fun k hk => by rw [hbspec k hk]; exact rfl
  have hbidx : ∀ k ≥ K₀, |‖b k‖ ^ 2 - 2 * ellK k| ≤ 1 / 4 ∧
      |(b k).re - zeroX (√(ellK k)) (muK c k)| ≤ C * muK c k ^ 3 / √(ellK k) ^ 5 ∧
      |(b k).im - zeroY (√(ellK k)) (muK c k)| ≤ C * muK c k ^ 3 / √(ellK k) ^ 5 := by
    intro k hk
    obtain ⟨⟨hv, hlt1⟩, hn⟩ := hbmem k hk
    have hge : sqX k ≤ reU (b k) := by
      by_contra h; push Not at h; exact hn ⟨hv, h⟩
    obtain ⟨k', -, hn', hr', hx, hy⟩ := hdata (b k) hv (hlarge _ hv k hk hge)
    have i1 := (index_iff hv (by omega) hr').1 hlt1
    have i2 : ¬ (k' + 1 ≤ k) := fun h => by
      have := (index_iff hv (by omega) hr').2 h; linarith
    have : k' = k := by omega
    subst this
    exact ⟨hn', hx, hy⟩
  -- the small solutions
  set T : Finset ℂ := (hfin K₀ le_rfl).toFinset with hT
  have hTmem : ∀ v, v ∈ T ↔ v ∈ Fs K₀ := fun v => Set.Finite.mem_toFinset _
  set L : List ℂ := T.toList.mergeSort (fun a b => decide (‖a‖ ≤ ‖b‖)) with hL
  have hLperm : L.Perm T.toList := List.mergeSort_perm _ _
  have hLmem : ∀ v, v ∈ L ↔ v ∈ Fs K₀ := fun v => by
    rw [hLperm.mem_iff, Finset.mem_toList, hTmem]
  have hLnodup : L.Nodup := hLperm.nodup_iff.2 (Finset.nodup_toList T)
  have hLsorted : L.Pairwise (fun a b => decide (‖a‖ ≤ ‖b‖)) :=
    List.pairwise_mergeSort (fun a b c h1 h2 => by simp at *; linarith)
      (fun a b => by simp; exact le_total _ _) _
  have hLlen : L.length + 1 = K₀ := by
    have h1 : L.length = T.card := by rw [hLperm.length_eq, Finset.length_toList]
    have h2 := hcardF K₀ le_rfl
    rw [Set.ncard_eq_toFinset_card _ (hfin K₀ le_rfl), ← hT] at h2
    have : (L.length : ℝ) = K₀ - 1 := by rw [h1]; exact h2
    have : ((L.length + 1 : ℕ) : ℝ) = K₀ := by push_cast; linarith
    exact_mod_cast this
  -- norms of small solutions
  have hTnorm : ∀ v ∈ Fs K₀, ‖v‖ ^ 2 < 2 * ellK K₀ - 1 / 4 := by
    intro v ⟨hv, hlt⟩
    rw [two_ellK]
    by_cases hS : S₁ ≤ ‖v‖ ^ 2
    · obtain ⟨k', -, hn', hr', -, -⟩ := hdata v hv hS
      have i1 := (index_iff hv hK₀1 hr').1 hlt
      have : (k' : ℝ) + 1 ≤ K₀ := by exact_mod_cast i1
      rw [two_ellK, abs_le] at hn'
      nlinarith
    · push Not at hS; nlinarith
  set z : ℕ → ℂ := fun n => if h : n < L.length then L.get ⟨n, h⟩ else b (n + 1) with hz
  have hzL : ∀ n (h : n < L.length), z n = L.get ⟨n, h⟩ := fun n h => by simp [hz, h]
  have hzb : ∀ n, L.length ≤ n → z n = b (n + 1) := fun n h => by simp [hz, not_lt.2 h]
  refine ⟨z, ?_, ?_, ?_, C, L.length, fun n hn => ?_⟩
  · intro n
    by_cases h : n < L.length
    · rw [hzL n h]; exact ((hLmem _).1 (List.get_mem _ _)).1
    · rw [hzb n (not_lt.1 h)]; exact (hbmem (n + 1) (by omega)).1.1
  · intro v hv
    by_cases hT' : v ∈ Fs K₀
    · obtain ⟨n, hn, hvn⟩ := List.getElem_of_mem ((hLmem v).2 hT')
      refine ⟨n, by show z n = v; rw [hzL n hn]; exact hvn, fun m hm => ?_⟩
      have hm : z m = v := hm
      by_cases h : m < L.length
      · rw [hzL m h] at hm
        exact (hLnodup.getElem_inj_iff).1 (hm.trans hvn.symm)
      · rw [hzb m (not_lt.1 h)] at hm
        have := (hbmem (m + 1) (by omega)).2
        rw [hm] at this
        exact absurd (hFsub (by omega) hT') this
    · -- `v` lies in some band
      have hex : ∃ N, reU v < sqX N := by
        obtain ⟨N, hN⟩ := exists_nat_gt ((reU v ^ 2 + 5 * π / 4) / (2 * π))
        refine ⟨N + 1, ?_⟩
        have hX := sqX_sq (N := N + 1) (by omega)
        have : reU v ^ 2 < sqX (N + 1) ^ 2 := by
          rw [hX]; rw [div_lt_iff₀ (by positivity)] at hN; push_cast; nlinarith
        exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) this
      set N := Nat.find hex
      have hN := Nat.find_spec hex
      have hNK : K₀ < N := by
        by_contra h; push Not at h
        exact hT' ⟨hv, lt_of_lt_of_le hN (sqX_mono h)⟩
      have hNmin : ¬ reU v < sqX (N - 1) := Nat.find_min hex (by omega)
      have hvb : v ∈ band (N - 1) := by
        refine ⟨⟨hv, by rw [show N - 1 + 1 = N by omega]; exact hN⟩, fun h => hNmin h.2⟩
      rw [hbspec (N - 1) (by omega)] at hvb
      have hvb' : v = b (N - 1) := hvb
      refine ⟨N - 2, ?_, fun m hm => ?_⟩
      · show z (N - 2) = v
        rw [hzb (N - 2) (by omega), show N - 2 + 1 = N - 1 by omega, hvb']
      · have hm : z m = v := hm
        by_cases h : m < L.length
        · rw [hzL m h] at hm
          have := (hLmem _).1 (List.get_mem L ⟨m, h⟩)
          rw [hm] at this; exact absurd this hT'
        · rw [hzb m (not_lt.1 h)] at hm
          have h1 := hbmem (m + 1) (by omega)
          rw [hm, hvb'] at h1
          have h2 := hbmem (N - 1) (by omega)
          -- the bands are disjoint
          by_contra hne
          rcases lt_or_gt_of_ne (show m + 1 ≠ N - 1 by omega) with hlt | hlt
          · exact h2.2 (hFsub (by omega) h1.1)
          · exact h1.2 (hFsub (by omega) h2.1)
  · refine monotone_nat_of_le_succ fun n => ?_
    by_cases h1 : n + 1 < L.length
    · rw [hzL n (by omega), hzL (n + 1) h1]
      have := List.pairwise_iff_getElem.1 hLsorted n (n + 1) (by omega) h1 (by omega)
      simpa using this
    by_cases h2 : n < L.length
    · rw [hzL n h2, hzb (n + 1) (by omega)]
      have hK : n + 1 + 1 = K₀ := by omega
      have hv := (hLmem _).1 (List.get_mem L ⟨n, h2⟩)
      have hb := (hbidx (n + 1 + 1) (by omega)).1
      have ht := hTnorm _ hv
      rw [hK] at hb
      rw [abs_le] at hb
      have : ‖L.get ⟨n, h2⟩‖ ^ 2 ≤ ‖b (n + 1 + 1)‖ ^ 2 := by rw [hK]; linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
    · rw [hzb n (by omega), hzb (n + 1) (by omega)]
      have ha := (hbidx (n + 1) (by omega)).1
      have hb := (hbidx (n + 1 + 1) (by omega)).1
      rw [two_ellK, abs_le] at ha hb
      have : ‖b (n + 1)‖ ^ 2 ≤ ‖b (n + 1 + 1)‖ ^ 2 := by push_cast at ha hb; nlinarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  · rw [hzb n hn]
    have := hbidx (n + 1) (by omega)
    exact ⟨this.2.1, this.2.2⟩

end Azurite.DLMF
