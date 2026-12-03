/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schneider.RectBounds
public import Azurite.Theory.Chudnovsky.AuxFunction

@[expose] public section

/-!
# The auxiliary function and the Schwarz and Cauchy steps

`PhiS L a q cf u = Σ_{i,j<q} cf i j (℘(u)/a²)^i e^{2πiju}` for a rectangular lattice `L`.

* `exists_psiS`: `poleE S^(2q) · PhiS` extends holomorphically across the lattice points of
  `S`;
* `schwarz_PhiS`: if `PhiS` vanishes to order `N` at the `2J + 1` points `1/2 + k`, `|k| ≤ J`,
  and the rectangle of size `K` has `2(J + 1) ≤ min(1, t)(K − J)`, then near `1/2` the function
  is at most `2^(−N(2J+1))` times a bound for `poleE^(2q) · PhiS` on the boundary of the
  rectangle and for `poleE^(−2q)` near `1/2`;
* `cauchy_PhiS`: the same for the derivatives at `1/2` (Cauchy's estimate on the circle of
  radius `min(1, t)/8`).
-/

namespace Azurite.Schneider

open Complex Set UpperHalfPlane Metric Filter Topology Azurite.Chudnovsky

/-- The auxiliary function `Σ cf i j (℘(u)/a²)^i e^{2πiju}`. -/
noncomputable def PhiS (L : PeriodPair) (a : ℂ) (q : ℕ) (cf : ℕ → ℕ → ℂ) (u : ℂ) : ℂ :=
  ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q,
    cf i j * (L.weierstrassP u / a ^ 2) ^ i * Complex.exp (2 * Real.pi * Complex.I * u) ^ j

theorem differentiableOn_PhiS (L : PeriodPair) (a : ℂ) (q : ℕ) (cf : ℕ → ℕ → ℂ) :
    DifferentiableOn ℂ (PhiS L a q cf) (L.lattice : Set ℂ)ᶜ := by
  have h1 := L.differentiableOn_weierstrassP
  unfold PhiS
  fun_prop

/-- `poleE^(2q) · PhiS` extends holomorphically across the points of `S`. -/
theorem exists_psiS (L : PeriodPair) (a : ℂ) (S : Finset ℂ) (hS : ∀ s ∈ S, s ∈ L.lattice)
    (q : ℕ) (cf : ℕ → ℕ → ℂ) :
    ∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ ((L.lattice : Set ℂ) \ S)ᶜ ∧
      ∀ z, z ∉ L.lattice → Ψ z = poleE S z ^ (2 * q) * PhiS L a q cf z := by
  obtain ⟨P, hP, hPeq⟩ := exists_pExt L S hS
  have hE : DifferentiableOn ℂ (poleE S) ((L.lattice : Set ℂ) \ S)ᶜ :=
    (differentiable_poleE S).differentiableOn
  refine ⟨fun z => ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q,
    cf i j * (P z / a ^ 2) ^ i * Complex.exp (2 * Real.pi * Complex.I * z) ^ j
      * poleE S z ^ (2 * q - 2 * i), ?_, ?_⟩
  · fun_prop
  · intro z hz
    simp only [PhiS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
    have hi' := Finset.mem_range.mp hi
    have e : poleE S z ^ (2 * q) = poleE S z ^ (2 * i) * poleE S z ^ (2 * q - 2 * i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hPeq z hz, e, pow_mul, mul_div_assoc, mul_pow]
    ring

theorem norm_PhiS_le (L : PeriodPair) (a : ℂ) (q : ℕ) (cf : ℕ → ℕ → ℂ) {H Y W : ℝ}
    (hH : ∀ i j, ‖cf i j‖ ≤ H) {u : ℂ} (hY1 : 1 ≤ Y) (hW1 : 1 ≤ W)
    (hY : ‖L.weierstrassP u / a ^ 2‖ ≤ Y)
    (hW : ‖Complex.exp (2 * Real.pi * Complex.I * u)‖ ≤ W) :
    ‖PhiS L a q cf u‖ ≤ q ^ 2 * (H * Y ^ q * W ^ q) := by
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH 0 0)
  unfold PhiS
  have hterm : ∀ i ∈ Finset.range q, ∀ j ∈ Finset.range q,
      ‖cf i j * (L.weierstrassP u / a ^ 2) ^ i * Complex.exp (2 * Real.pi * Complex.I * u) ^ j‖
        ≤ H * Y ^ q * W ^ q := by
    intro i hi j hj
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    have h1 : ‖L.weierstrassP u / a ^ 2‖ ^ i ≤ Y ^ q :=
      (pow_le_pow_left₀ (norm_nonneg _) hY i).trans
        (pow_le_pow_right₀ hY1 (Finset.mem_range.mp hi).le)
    have h2 : ‖Complex.exp (2 * Real.pi * Complex.I * u)‖ ^ j ≤ W ^ q :=
      (pow_le_pow_left₀ (norm_nonneg _) hW j).trans
        (pow_le_pow_right₀ hW1 (Finset.mem_range.mp hj).le)
    gcongr
    exact hH i j
  calc ‖∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q,
        cf i j * (L.weierstrassP u / a ^ 2) ^ i * Complex.exp (2 * Real.pi * Complex.I * u) ^ j‖
      ≤ ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q, H * Y ^ q * W ^ q := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => hterm i hi j hj)
    _ = q ^ 2 * (H * Y ^ q * W ^ q) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- Zeros of `PhiS` are zeros of its pole-free multiple. -/
theorem order_psiS (L : PeriodPair) {a : ℂ} {S : Finset ℂ} {q : ℕ} {cf : ℕ → ℕ → ℂ} {Ψ : ℂ → ℂ}
    (hΨ : ∀ z, z ∉ L.lattice → Ψ z = poleE S z ^ (2 * q) * PhiS L a q cf z) {b : ℂ}
    (hb : b ∉ L.lattice) {N : ℕ} (h : ∀ ν < N, iteratedDeriv ν (PhiS L a q cf) b = 0) :
    (N : ℕ∞) ≤ analyticOrderAt Ψ b := by
  have hU := L.isClosed_lattice.isOpen_compl.mem_nhds hb
  have hΦ : AnalyticAt ℂ (PhiS L a q cf) b := (differentiableOn_PhiS L a q cf).analyticAt hU
  have hE : AnalyticAt ℂ (fun z => poleE S z ^ (2 * q)) b :=
    ((differentiable_poleE S).pow _).analyticAt b
  have hev : Ψ =ᶠ[𝓝 b] (fun z => poleE S z ^ (2 * q)) * PhiS L a q cf := by
    filter_upwards [hU] with z hz
    exact hΨ z hz
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul hE hΦ]
  exact le_add_left ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hΦ).mpr h)

variable {t : ℝ} (ht : 0 < t)

theorem half_add_int_notMem (k : ℤ) : (1 / 2 : ℂ) + k ∉ (rect ht).lattice := by
  have := half_notMem ht (a := 1 + 2 * k) (b := 0) (by omega)
  have e : ((1 + 2 * k : ℤ) : ℂ) / 2 + ((0 : ℤ) : ℂ) / 2 * ((t : ℂ) * Complex.I)
      = (1 / 2 : ℂ) + k := by push_cast; ring
  rwa [e] at this

/-- The points near `1/2` are far from the lattice. -/
theorem farD_of_near_half {z : ℂ} (hz : ‖z - 1 / 2‖ ≤ min 1 t / 8) :
    FarD (rectTau ht) (3 * min 1 t / 8) z := by
  intro l hl
  obtain ⟨m, n, rfl⟩ := mem_lattice_pairOf.mp hl
  have h1 : (1 : ℝ) / 2 ≤ ‖(1 / 2 : ℂ) - (m + n * (rectTau ht : ℍ))‖ := by
    have h2 := Complex.abs_re_le_norm ((1 / 2 : ℂ) - (m + n * (rectTau ht : ℍ)))
    have hre : ((1 / 2 : ℂ) - (m + n * (rectTau ht : ℍ))).re = 1 / 2 - m := by simp
    rw [hre] at h2
    have h3 : (1 : ℝ) / 2 ≤ |(1 : ℝ) / 2 - m| := by
      have := half_le_abs_sub_int (x := 1 / 2) (K := 0) (by norm_num) m
      exact this
    linarith
  have h2 : ‖(1 / 2 : ℂ) - (m + n * (rectTau ht : ℍ))‖
      ≤ ‖z - (m + n * (rectTau ht : ℍ))‖ + ‖z - 1 / 2‖ := by
    have := norm_sub_le (z - (m + n * (rectTau ht : ℍ))) (z - 1 / 2)
    rwa [sub_sub_sub_cancel_left] at this
  have := min_le_left 1 t
  linarith

/-- **The Schwarz step.** -/
theorem schwarz_PhiS {a : ℂ} {C₁ : ℝ}
    (hC₁ : ∀ z, FarD (rectTau ht) (min 1 t / 8) z → ‖(rect ht).weierstrassP z‖ ≤ C₁) (q : ℕ)
    (cf : ℕ → ℕ → ℂ) {H : ℝ} (hH : ∀ i j, ‖cf i j‖ ≤ H) (J K N : ℕ)
    (hKJ : 2 * ((J : ℝ) + 1) ≤ min 1 t * (K - J))
    (hZ : ∀ k : ℤ, |k| ≤ J → ∀ ν < N, iteratedDeriv ν (PhiS (rect ht) a q cf) (1 / 2 + k) = 0)
    {z : ℂ} (hz : ‖z - 1 / 2‖ ≤ min 1 t / 8) :
    ‖PhiS (rect ht) a q cf z‖ ≤ (1 / 2) ^ (N * (2 * J + 1))
      * ((4 / min 1 t * (2 * (1 + t) * (K + 1))) ^ ((2 * K + 1) ^ 2 * (2 * q))
        * (q ^ 2 * (H * (max 1 (C₁ / ‖a‖ ^ 2)) ^ q * (Real.exp (2 * Real.pi * t * (K + 1))) ^ q)))
    := by
  set τ := rectTau ht with hτ
  set L := rect ht with hL
  set μ := min 1 t with hμ
  have hμ0 : 0 < μ := lt_min one_pos ht
  have hμ1 : μ ≤ 1 := min_le_left 1 t
  have hμt : μ ≤ t := min_le_right 1 t
  set S := latS τ K with hSdef
  have hS : ∀ s ∈ S, s ∈ L.lattice := fun s hs => latS_subset_lattice hs
  obtain ⟨Ψ, hΨd, hΨeq⟩ := exists_psiS L a S hS q cf
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH 0 0)
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hKJ' : (J : ℝ) + 2 ≤ K := by nlinarith
  set e := (2 * K + 1) ^ 2 * (2 * q) with he
  set Xb : ℝ := 2 * (1 + t) * (K + 1) with hXb
  set Y : ℝ := max 1 (C₁ / ‖a‖ ^ 2) with hY
  set W : ℝ := Real.exp (2 * Real.pi * t * (K + 1)) with hW
  have hXb1 : 1 ≤ Xb := by rw [hXb]; nlinarith
  have hW1 : 1 ≤ W := Real.one_le_exp (by positivity)
  have hcard : S.card ≤ (2 * K + 1) ^ 2 := card_latS_le τ K
  set M : ℝ := Xb ^ e * (q ^ 2 * (H * Y ^ q * W ^ q)) with hM
  -- the bound on the frontier
  have hMb : ∀ w ∈ frontier (Upar τ K), ‖Ψ w‖ ≤ M := by
    intro w hw
    have hfar : FarD τ (μ / 2) w := farD_of_frontier ht hw
    have hwU := (frontier_Upar hw).1
    have hwn : ‖w‖ ≤ (1 + t) * (K + 1 / 2) := norm_le_of_mem_Ucl_rect ht hwU
    rw [hΨeq w (hfar.notMem (by positivity)), norm_mul, norm_pow]
    have hE : ‖poleE S w‖ ≤ Xb ^ (2 * K + 1) ^ 2 := by
      refine (norm_poleE_le (X := Xb) fun l hl => ?_).trans (pow_le_pow_right₀ hXb1 hcard)
      have hlU : l ∈ Ucl τ K := by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hl
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hx
        have hA := coA_add_mul τ (x.1 : ℝ) (x.2 : ℝ)
        have hB := coB_add_mul τ (x.1 : ℝ) (x.2 : ℝ)
        push_cast at hA hB
        refine ⟨?_, ?_⟩
        · rw [hA, abs_le]
          constructor
          · have : (-(K : ℤ) : ℝ) ≤ x.1 := by exact_mod_cast hx.1.1
            push_cast at this; linarith
          · have : ((x.1 : ℤ) : ℝ) ≤ (K : ℤ) := by exact_mod_cast hx.1.2
            push_cast at this; linarith
        · rw [hB, abs_le]
          constructor
          · have : (-(K : ℤ) : ℝ) ≤ x.2 := by exact_mod_cast hx.2.1
            push_cast at this; linarith
          · have : ((x.2 : ℤ) : ℝ) ≤ (K : ℤ) := by exact_mod_cast hx.2.2
            push_cast at this; linarith
      have hln := norm_le_of_mem_Ucl_rect ht hlU
      have := norm_sub_le w l
      rw [hXb]
      nlinarith
    have hΦ : ‖PhiS L a q cf w‖ ≤ q ^ 2 * (H * Y ^ q * W ^ q) := by
      refine norm_PhiS_le L a q cf hH (le_max_left _ _) hW1 ?_ ?_
      · rw [norm_div, norm_pow]
        refine le_trans ?_ (le_max_right _ _)
        gcongr
        exact hC₁ w (hfar.mono (by linarith))
      · rw [Complex.norm_exp, hW]
        refine Real.exp_le_exp.mpr ?_
        have hre : (2 * (Real.pi : ℂ) * Complex.I * w).re = -(2 * Real.pi * w.im) := by
          simp [mul_re]
        rw [hre]
        have h2 := hwU.2
        rw [coB_rect, abs_div, abs_of_pos ht, div_le_iff₀ ht] at h2
        have h3 := neg_abs_le w.im
        have hπ := Real.pi_pos
        nlinarith
    calc ‖poleE S w‖ ^ (2 * q) * ‖PhiS L a q cf w‖
        ≤ (Xb ^ (2 * K + 1) ^ 2) ^ (2 * q) * (q ^ 2 * (H * Y ^ q * W ^ q)) := by
          gcongr
      _ = M := by rw [hM, ← pow_mul]
  -- the zeros
  set Z : Finset ℂ := (Finset.Icc (-(J : ℤ)) J).image fun k : ℤ => (1 / 2 : ℂ) + k with hZdef
  have hZcard : Z.card = 2 * J + 1 := by
    rw [hZdef, Finset.card_image_of_injective _ (fun x y hxy => by
      have : (x : ℂ) = y := add_left_cancel hxy
      exact_mod_cast this), Int.card_Icc]
    omega
  have hZmem : ∀ b ∈ Z, ∃ k : ℤ, |k| ≤ J ∧ b = (1 / 2 : ℂ) + k := by
    intro b hb
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hb
    rw [Finset.mem_Icc] at hk
    exact ⟨k, abs_le.mpr hk, rfl⟩
  have hd : (0 : ℝ) < 2 * ((J : ℝ) + 1) := by positivity
  have hdist : ∀ w ∈ frontier (Upar τ K), ∀ b ∈ Z, 2 * ((J : ℝ) + 1) ≤ ‖w - b‖ := by
    intro w hw b hb
    obtain ⟨k, hk, rfl⟩ := hZmem b hb
    have hkR : |(k : ℝ)| ≤ J := by exact_mod_cast hk
    have hx : |(1 / 2 + k : ℝ)| ≤ (J : ℝ) + 1 / 2 := by
      have := abs_add_le (1 / 2 : ℝ) k
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
      linarith
    have h := norm_sub_ge_of_frontier ht hw hx
    have e1 : (((1 / 2 + k : ℝ) : ℝ) : ℂ) = (1 / 2 : ℂ) + k := by push_cast; ring
    rw [e1] at h
    refine le_trans ?_ h
    refine le_min ?_ ?_
    · nlinarith
    · nlinarith
  have hzU : z ∈ closure (Upar τ K) := by
    refine subset_closure ⟨?_, ?_⟩
    · rw [coA_rect]
      have h1 := Complex.abs_re_le_norm (z - 1 / 2)
      have hre : (z - 1 / 2).re = z.re - 1 / 2 := by simp
      rw [hre] at h1
      have h2 := abs_le.mp (h1.trans hz)
      rw [abs_lt]
      constructor <;> linarith
    · rw [coB_rect, abs_div, abs_of_pos ht, div_lt_iff₀ ht]
      have h1 := Complex.abs_im_le_norm (z - 1 / 2)
      have him : (z - 1 / 2).im = z.im := by simp
      rw [him] at h1
      nlinarith
  have hsch := norm_le_of_zeros_finset (isBounded_Upar_rect ht K) L.isOpen_compl_lattice_sdiff
    (closure_Upar_subset_compl K) hΨd Z N
    (fun b hb h => by
      obtain ⟨k, -, rfl⟩ := hZmem b hb
      exact half_add_int_notMem ht k h.1)
    (fun b hb => by
      obtain ⟨k, hk, rfl⟩ := hZmem b hb
      exact order_psiS L hΨeq (half_add_int_notMem ht k) (hZ k hk)) hd hMb hdist hzU
  have hzfar : FarD τ (3 * μ / 8) z := farD_of_near_half ht hz
  have hprod : (∏ b ∈ Z, ‖z - b‖) ^ N ≤ ((J : ℝ) + 1) ^ (N * (2 * J + 1)) := by
    rw [mul_comm N, pow_mul]
    refine pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _) ?_ N
    calc ∏ b ∈ Z, ‖z - b‖ ≤ ∏ _b ∈ Z, ((J : ℝ) + 1) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun b hb => by
            obtain ⟨k, hk, rfl⟩ := hZmem b hb
            have hkR : |(k : ℝ)| ≤ J := by exact_mod_cast hk
            have h1 : ‖z - (1 / 2 + (k : ℂ))‖ ≤ ‖z - 1 / 2‖ + ‖(k : ℂ)‖ := by
              have := norm_sub_le (z - 1 / 2) (k : ℂ)
              rwa [sub_sub] at this
            rw [Complex.norm_intCast] at h1
            linarith
      _ = ((J : ℝ) + 1) ^ (2 * J + 1) := by rw [Finset.prod_const, hZcard]
  have hElow : (μ / 4) ^ e ≤ ‖poleE S z‖ ^ (2 * q) := by
    have h1 : (3 * μ / 8) ^ S.card ≤ ‖poleE S z‖ :=
      le_norm_poleE (by positivity) fun l hl => hzfar l (hS l hl)
    have h2 : (μ / 4) ^ (2 * K + 1) ^ 2 ≤ (3 * μ / 8) ^ S.card :=
      (pow_le_pow_of_le_one (by positivity) (by linarith) hcard).trans
        (pow_le_pow_left₀ (by positivity) (by linarith) _)
    calc (μ / 4) ^ e = ((μ / 4) ^ (2 * K + 1) ^ 2) ^ (2 * q) := by rw [← pow_mul]
      _ ≤ ‖poleE S z‖ ^ (2 * q) := pow_le_pow_left₀ (by positivity) (h2.trans h1) _
  rw [hΨeq z (hzfar.notMem (by positivity)), norm_mul, norm_pow, hZcard] at hsch
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hPhi0 := norm_nonneg (PhiS L a q cf z)
  -- combine
  have hpow : (2 * ((J : ℝ) + 1)) ^ (N * (2 * J + 1))
      = 2 ^ (N * (2 * J + 1)) * ((J : ℝ) + 1) ^ (N * (2 * J + 1)) := mul_pow _ _ _
  have hJpos : (0 : ℝ) < ((J : ℝ) + 1) ^ (N * (2 * J + 1)) := by positivity
  have key : (μ / 4) ^ e * ‖PhiS L a q cf z‖ * 2 ^ (N * (2 * J + 1)) ≤ M := by
    have h1 : (μ / 4) ^ e * ‖PhiS L a q cf z‖ * (2 * ((J : ℝ) + 1)) ^ (N * (2 * J + 1))
        ≤ ((J : ℝ) + 1) ^ (N * (2 * J + 1)) * M :=
      calc (μ / 4) ^ e * ‖PhiS L a q cf z‖ * (2 * ((J : ℝ) + 1)) ^ (N * (2 * J + 1))
          ≤ ‖poleE S z‖ ^ (2 * q) * ‖PhiS L a q cf z‖
              * (2 * ((J : ℝ) + 1)) ^ (N * (2 * J + 1)) := by gcongr
        _ ≤ (∏ b ∈ Z, ‖z - b‖) ^ N * M := hsch
        _ ≤ _ := mul_le_mul_of_nonneg_right hprod hM0
    rw [hpow] at h1
    have h2 : ((μ / 4) ^ e * ‖PhiS L a q cf z‖ * 2 ^ (N * (2 * J + 1)))
        * ((J : ℝ) + 1) ^ (N * (2 * J + 1)) ≤ M * ((J : ℝ) + 1) ^ (N * (2 * J + 1)) := by
      linarith
    exact le_of_mul_le_mul_right h2 hJpos
  have hμe : (0 : ℝ) < (μ / 4) ^ e := by positivity
  have h2pos : (0 : ℝ) < 2 ^ (N * (2 * J + 1)) := by positivity
  have hfin : ‖PhiS L a q cf z‖ ≤ (1 / 2) ^ (N * (2 * J + 1)) * ((4 / μ) ^ e * M) := by
    have e1 : (1 / 2 : ℝ) ^ (N * (2 * J + 1)) * ((4 / μ) ^ e * M)
        = M / ((μ / 4) ^ e * 2 ^ (N * (2 * J + 1))) := by
      rw [one_div, inv_pow, div_pow, div_pow]
      field_simp
    rw [e1, le_div_iff₀ (by positivity)]
    linarith
  clear_value M Xb
  have e2 : (4 / μ) ^ e * M = (4 / μ * Xb) ^ e * (q ^ 2 * (H * Y ^ q * W ^ q)) := by
    rw [hM]
    ring
  rw [e2] at hfin
  exact hfin

/-- **The Cauchy step**: the derivatives at `1/2`. -/
theorem cauchy_PhiS {a : ℂ} {C₁ : ℝ}
    (hC₁ : ∀ z, FarD (rectTau ht) (min 1 t / 8) z → ‖(rect ht).weierstrassP z‖ ≤ C₁) (q : ℕ)
    (cf : ℕ → ℕ → ℂ) {H : ℝ} (hH : ∀ i j, ‖cf i j‖ ≤ H) (J K N : ℕ)
    (hKJ : 2 * ((J : ℝ) + 1) ≤ min 1 t * (K - J))
    (hZ : ∀ k : ℤ, |k| ≤ J → ∀ ν < N, iteratedDeriv ν (PhiS (rect ht) a q cf) (1 / 2 + k) = 0)
    (n : ℕ) :
    ‖iteratedDeriv n (PhiS (rect ht) a q cf) (1 / 2)‖
      ≤ n.factorial * (8 / min 1 t) ^ n * ((1 / 2) ^ (N * (2 * J + 1))
      * ((4 / min 1 t * (2 * (1 + t) * (K + 1))) ^ ((2 * K + 1) ^ 2 * (2 * q))
        * (q ^ 2 * (H * (max 1 (C₁ / ‖a‖ ^ 2)) ^ q
          * (Real.exp (2 * Real.pi * t * (K + 1))) ^ q)))) := by
  set G : ℝ := (1 / 2) ^ (N * (2 * J + 1))
      * ((4 / min 1 t * (2 * (1 + t) * (K + 1))) ^ ((2 * K + 1) ^ 2 * (2 * q))
        * (q ^ 2 * (H * (max 1 (C₁ / ‖a‖ ^ 2)) ^ q
          * (Real.exp (2 * Real.pi * t * (K + 1))) ^ q))) with hG
  have hμ0 : 0 < min 1 t := lt_min one_pos ht
  have hsph : ∀ z ∈ sphere (1 / 2 : ℂ) (min 1 t / 8), ‖PhiS (rect ht) a q cf z‖ ≤ G := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    exact schwarz_PhiS ht hC₁ q cf hH J K N hKJ hZ hz.le
  have hsub : closedBall (1 / 2 : ℂ) (min 1 t / 8) ⊆ ((rect ht).lattice : Set ℂ)ᶜ :=
    fun z hz => (farD_of_near_half ht (mem_closedBall_iff_norm.mp hz)).notMem (by positivity)
  have hdc : DiffContOnCl ℂ (PhiS (rect ht) a q cf) (ball (1 / 2 : ℂ) (min 1 t / 8)) :=
    ⟨(differentiableOn_PhiS _ a q cf).mono (ball_subset_closedBall.trans hsub),
      (differentiableOn_PhiS _ a q cf).continuousOn.mono
        (closure_ball_subset_closedBall.trans hsub)⟩
  have hc := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by positivity) hdc hsph
  refine hc.trans (le_of_eq ?_)
  rw [div_pow, div_pow]
  field_simp

end Azurite.Schneider
