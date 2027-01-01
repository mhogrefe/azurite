/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schneider.Core
public import Azurite.Theory.Schneider.Modulus
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

/-!
# The arithmetic-geometric mean of distinct positive rationals is irrational

* `coeff_eq_zero_of_PhiS`: `℘(u)/a²` and `e^{2πiu}` are algebraically independent — if
  `Σ c i j (℘/a²)^i e^{2πiju}` vanishes off the lattice, the coefficients vanish (translate by
  the period `it`, which multiplies `e^{2πiu}` by `e^{−2πt}`; Vandermonde; `℘` is unbounded);
* `SData.false`: there is no `SData` (Siegel's lemma, the stage induction, the identity theorem
  and the independence);
* **`irrational_AGM_one`**: `AGM(1, b)` is irrational for a rational `0 < b < 1` (the lattice of
  the modulus `b`, `rect_invariants`, gives an `SData` from a rational value);
* **`irrational_AGM`**: `AGM(x, y)` is irrational for distinct positive rationals `x`, `y`.

This is the case of Schneider's theorem on the periods of elliptic curves (`ω/π` is
transcendental) where the curve and the ratio are rational.
-/

namespace Azurite.Schneider

open Complex Set Filter Topology UpperHalfPlane Azurite.Chudnovsky

variable {t : ℝ} (ht : 0 < t)

theorem nat_mul_tau_mem (k : ℕ) : (k : ℂ) * ((t : ℂ) * Complex.I) ∈ (rect ht).lattice := by
  have := nsmul_mem (tau_mem_rect ht) k
  simpa using this

/-- **`℘/a²` and `e^{2πiu}` are algebraically independent.** -/
theorem coeff_eq_zero_of_PhiS {a : ℂ} (ha : a ≠ 0) (q : ℕ) (c : ℕ → ℕ → ℂ)
    (h : ∀ u, u ∉ (rect ht).lattice → PhiS (rect ht) a q c u = 0) {i j : ℕ} (hi : i < q)
    (hj : j < q) : c i j = 0 := by
  set L := rect ht with hL
  set ρ : ℝ := Real.exp (-(2 * Real.pi * t)) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := by
    have hπ := Real.pi_pos
    calc ρ < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
      _ = 1 := Real.exp_zero
  have hρexp : Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) * Complex.I)) = (ρ : ℂ) := by
    rw [hρ, Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination (2 * (Real.pi : ℂ) * t) * Complex.I_sq
  -- step 1: each inner sum vanishes
  have hinner : ∀ u, u ∉ L.lattice → ∀ j < q,
      ∑ i ∈ Finset.range q, c i j * (L.weierstrassP u / a ^ 2) ^ i = 0 := by
    intro u hu j hj
    set w := Complex.exp (2 * Real.pi * Complex.I * u) with hw
    have hw0 : w ≠ 0 := Complex.exp_ne_zero _
    set v : Fin q → ℂ := fun j =>
      (∑ i ∈ Finset.range q, c i j * (L.weierstrassP u / a ^ 2) ^ i) * w ^ (j : ℕ) with hv
    have hinj : Function.Injective (fun j : Fin q => (ρ : ℂ) ^ (j : ℕ)) := by
      intro x y hxy
      have h0 : ((ρ ^ (x : ℕ) : ℝ) : ℂ) = ((ρ ^ (y : ℕ) : ℝ) : ℂ) := by
        push_cast
        exact hxy
      have h1 : ρ ^ (x : ℕ) = ρ ^ (y : ℕ) := Complex.ofReal_injective h0
      exact Fin.ext (pow_right_injective₀ hρ0 hρ1.ne h1)
    have hsys : ∀ k : Fin q, ∑ j : Fin q, v j * ((ρ : ℂ) ^ (j : ℕ)) ^ (k : ℕ) = 0 := by
      intro k
      have hmem := nat_mul_tau_mem ht (k : ℕ)
      have hu' : u + (k : ℕ) * ((t : ℂ) * Complex.I) ∉ L.lattice := fun hmem' => hu (by
        have := sub_mem hmem' hmem
        simpa using this)
      have hz := h _ hu'
      have hP : L.weierstrassP (u + (k : ℕ) * ((t : ℂ) * Complex.I)) = L.weierstrassP u :=
        L.weierstrassP_add_coe u ⟨_, hmem⟩
      have hE : Complex.exp (2 * Real.pi * Complex.I * (u + (k : ℕ) * ((t : ℂ) * Complex.I)))
          = w * (ρ : ℂ) ^ (k : ℕ) := by
        have e : 2 * (Real.pi : ℂ) * Complex.I * (u + (k : ℕ) * ((t : ℂ) * Complex.I))
            = 2 * Real.pi * Complex.I * u
              + ((k : ℕ) : ℂ) * (2 * Real.pi * Complex.I * ((t : ℂ) * Complex.I)) := by ring
        rw [e, Complex.exp_add, Complex.exp_natCast_mul, hρexp]
      rw [PhiS, hP, hE, Finset.sum_comm] at hz
      rw [← hz, ← Finset.sum_range (fun j => (∑ i ∈ Finset.range q,
        c i j * (L.weierstrassP u / a ^ 2) ^ i) * w ^ j * ((ρ : ℂ) ^ j) ^ (k : ℕ))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (k : ℕ) j]
      ring
    have hv0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj hsys
    have := congrFun hv0 ⟨j, hj⟩
    simp only [hv, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ hw0)
  -- step 2: the polynomial in `℘/a²` vanishes
  set p : Polynomial ℂ := ∑ i ∈ Finset.range q, Polynomial.C (c i j) * Polynomial.X ^ i with hp
  have heval : ∀ u, u ∉ L.lattice → p.eval (L.weierstrassP u / a ^ 2) = 0 := by
    intro u hu
    rw [hp, Polynomial.eval_finsetSum]
    simpa using hinner u hu j hj
  have hp0 : p = 0 := by
    by_contra hne
    set R : ℝ := ∑ z ∈ p.roots.toFinset, ‖z‖ with hR
    have hRb : ∀ z, p.IsRoot z → ‖z‖ ≤ R := by
      intro z hz
      have hmem : z ∈ p.roots.toFinset :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hz)
      exact Finset.single_le_sum (f := fun z => ‖z‖) (fun _ _ => norm_nonneg _) hmem
    obtain ⟨δ, hδ, hB⟩ := axF_pole (L := L) (v := 1) one_ne_zero (‖a‖ ^ 2 * (R + 1))
    set x := min δ 1 / 2 with hx
    have hm : 0 < min δ 1 := lt_min hδ one_pos
    have hx0 : 0 < x := by positivity
    have hx1 : x < 1 := by have := min_le_right δ 1; linarith
    have hxδ : x < δ := by have := min_le_left δ 1; linarith
    have hxL : (1 : ℂ) * x ∉ L.lattice := real_notMem ht ⟨hx0, hx1⟩
    have hval := axF_eq (rect_conj ht) hvc_one x
    rw [one_pow, one_mul] at hval
    have hroot := hRb _ (heval _ hxL)
    rw [hval, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs] at hroot
    have hBx := hB x ⟨hx0, hxδ⟩
    have ha2 : 0 < ‖a‖ ^ 2 := by positivity
    rw [div_le_iff₀ ha2] at hroot
    have := le_abs_self (axF L 1 x)
    nlinarith
  have hcoeff : p.coeff i = c i j := by
    rw [hp, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range, hi, ↓reduceIte]
  rw [← hcoeff, hp0, Polynomial.coeff_zero]

namespace SData

variable (D : SData)

/-- The auxiliary function vanishes if all the Gaussian integer values do. -/
theorem PhiS_eq_zero (q : ℕ) (cf : ℕ → ℕ → ℤ) (h : ∀ s, D.gval q cf s = 0) (u : ℂ)
    (hu : u ∉ (rect D.ht).lattice) :
    PhiS (rect D.ht) D.a q (fun i j => (cf i j : ℂ)) u = 0 := by
  set F := PhiS (rect D.ht) D.a q (fun i j => (cf i j : ℂ)) with hF
  have hopen := isOpen_compl_lattice (rect D.ht)
  have han : AnalyticOnNhd ℂ F ((rect D.ht).lattice : Set ℂ)ᶜ :=
    (differentiableOn_PhiS _ _ q _).analyticOnNhd hopen
  have hhalf : (1 / 2 : ℂ) ∈ ((rect D.ht).lattice : Set ℂ)ᶜ := half₁_notMem D.ht
  have hderiv : ∀ s, iteratedDeriv s F (1 / 2) = 0 := by
    intro s
    have := D.iteratedDeriv_PhiS q cf s 0
    rw [Int.cast_zero, add_zero] at this
    rw [hF, this, h s, map_zero, mul_zero]
  have htop : analyticOrderAt F (1 / 2) = ⊤ := by
    by_contra hne
    obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp hne
    have h1 := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (han _ hhalf)
      (n := N + 1)).mpr fun i _ => hderiv i
    rw [← hN] at h1
    exact absurd h1 (by exact_mod_cast Nat.not_succ_le_self N)
  have hev : F =ᶠ[𝓝 (1 / 2)] 0 := analyticOrderAt_eq_top.mp htop
  exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_compl_lattice (rect D.ht)) hhalf hev hu

/-- **There is no such data.** -/
theorem false (D : SData) : False := by
  obtain ⟨C₁, N₀, l, hC⟩ := D.exists_consts
  set g := 4 * l + 40 with hg
  obtain ⟨cf, ⟨i, hi, j, hj, hne⟩, hvan, hcf⟩ := D.exists_coeffs (κ := 2 ^ g) (Nat.two_pow_pos g)
  have hall := gval_eq_zero hC hg cf hcf hvan
  have hzero := D.PhiS_eq_zero (2 * 2 ^ g) cf hall
  have := coeff_eq_zero_of_PhiS D.ht D.ha' (2 * 2 ^ g) (fun i j => (cf i j : ℂ)) hzero hi hj
  exact hne (by exact_mod_cast this)

end SData

/-- **The arithmetic-geometric mean of `1` and a rational number in `(0, 1)` is irrational.** -/
theorem irrational_AGM_one {b : ℚ} (hb0 : 0 < b) (hb1 : b < 1) : Irrational (BZ.AGM 1 (b : ℝ)) := by
  rintro ⟨r, hr⟩
  have hb0' : (0 : ℝ) < b := by exact_mod_cast hb0
  have hb1' : (b : ℝ) < 1 := by exact_mod_cast hb1
  have hM := AGM_one_pos' hb0'
  have hr0' : (0 : ℝ) < r := by rw [hr]; exact hM
  have hr0 : 0 < r := by exact_mod_cast hr0'
  have ht := modT_pos hb0' hb1'
  obtain ⟨h1, h2, -⟩ := rect_invariants hb0' hb1' ht
  rw [← hr] at h1 h2
  have hπ := Real.pi_pos
  -- the integers
  have hbd : (0 : ℝ) < b.den := by exact_mod_cast b.den_pos
  have hrd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hrn : (0 : ℝ) < r.num := by exact_mod_cast Rat.num_pos.mpr hr0
  have hbc : (b : ℝ) = b.num / b.den := by exact_mod_cast (Rat.num_div_den b).symm
  have hrc : (r : ℝ) = r.num / r.den := by exact_mod_cast (Rat.num_div_den r).symm
  set a : ℝ := Real.pi / (r * (3 * b.den * r.den)) with ha
  have ha0 : 0 < a := by positivity
  set A : ℤ := 3 * r.den ^ 2 * (b.den ^ 2 + b.num ^ 2) with hA
  set E2 : ℤ := 3 * r.den ^ 2 * (b.den ^ 2 - 2 * b.num ^ 2) with hE2
  have he1 : e1 ht = a ^ 2 * A := by
    rw [h1, ha, hA, hbc, hrc]
    push_cast
    field_simp
  have he2 : e2 ht = a ^ 2 * E2 := by
    rw [h2, ha, hE2, hbc, hrc]
    push_cast
    field_simp
  refine SData.false
    { t := modT (b : ℝ), ht := ht, a := a, ha := ha0, A := A, B := 2 * (A ^ 2 + A * E2 + E2 ^ 2),
      c := 6 * r.num * b.den, hP := ?_, hg := ?_, hc := ?_ }
  · rw [weierstrassP_half₁, he1]
    push_cast
    ring
  · rw [g₂_rect, he1, he2]
    push_cast
    ring
  · have : 2 * Real.pi = a * ((6 * r.num * b.den : ℤ) : ℝ) := by
      rw [ha, hrc]
      push_cast
      field_simp
      norm_num
    exact_mod_cast this

/-- **The arithmetic-geometric mean of two distinct positive rationals is irrational.** -/
theorem irrational_AGM {x y : ℚ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    Irrational (BZ.AGM (x : ℝ) (y : ℝ)) := by
  have key : ∀ {x y : ℚ}, 0 < x → 0 < y → y < x → Irrational (BZ.AGM (x : ℝ) (y : ℝ)) := by
    intro x y hx hy hlt
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    have hq0 : 0 < y / x := div_pos hy hx
    have hq1 : y / x < 1 := (div_lt_one hx).mpr hlt
    have h := (irrational_AGM_one hq0 hq1).ratCast_mul hx.ne'
    have hq0' : (0 : ℝ) < ((y / x : ℚ) : ℝ) := by exact_mod_cast hq0
    rw [← BZ.AGM_smul hx' one_pos hq0', mul_one] at h
    have e : (x : ℝ) * ((y / x : ℚ) : ℝ) = y := by
      push_cast
      field_simp
    rwa [e] at h
  rcases lt_or_gt_of_ne hxy with h | h
  · rw [BZ.AGM_comm]
    exact key hy hx h
  · exact key hx hy h

end Azurite.Schneider
