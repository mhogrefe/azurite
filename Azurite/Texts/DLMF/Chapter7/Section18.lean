/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section17Asymp

@[expose] public section

/-!
# §7.18: repeated integrals of the complementary error function

`ierfc n z = iⁿerfc(z)` has an integer index; DLMF defines it for `n ≥ −1`.
* `ierfc (−1) z = (2/√π)e^{−z²}` (7.18.1).
* For `n ≥ 0`, `ierfc n z = (2/√π)∫₀^∞ sⁿ/n! e^{−(z+s)²} ds`: this is 7.18.2 along the horizontal
  ray `t = z + s`.
* For `n ≤ −2` the value is the junk value `(2/√π)e^{−z²}`.

**Method.** The recurrence 7.18.7, `n iⁿerfc z = −z iⁿ⁻¹erfc z + ½ iⁿ⁻²erfc z`, comes from one
integration by parts (`dlmf_7_18_7`). It gives:
* entireness (`differentiable_ierfc`);
* the derivative 7.18.3, by induction;
* the recursive form of 7.18.2 (FTC along the ray);
* 7.18.4, the differential equation 7.18.5, and the Hermite relation 7.18.8.

Taylor's theorem for entire functions, applied to `iⁿerfc` and `e^{z²} iⁿerfc`, gives:
* 7.18.6, using `iʲerfc(0) = 1/(2ʲ Γ(1 + j/2))` (`ierfc_zero_eq`) and `Hⱼ(0)` (`ierfcZero_neg`);
* 7.18.9, by matching the even and odd coefficients with Kummer's series.

`Hhₙ` (7.18.12) is defined by its integral `(1/n!) ∫₀^∞ tⁿ e^{−(z+t)²/2} dt`.

The asymptotic expansion 7.18.14 is the erfc expansion 7.12.1 carried through the recurrence: the
coefficients satisfy the same recurrence, so the error bound is exact in powers of `z`
(`ierfc_asymp_bound`). The continued fraction 7.18.13 is in `Section18CF`.

**Deferred.**
* 7.18.10 (Kummer `U`) and 7.18.11 (parabolic cylinder `U`): neither function is defined yet.
-/
open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-- `∫₀^∞ sᵏ/k! e^{−(z+s)²} ds`. -/
noncomputable def ierfcInt (k : ℕ) (z : ℂ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ k / k ! * cexp (-(z + s) ^ 2)

/-- **DLMF 7.18.1–7.18.2**: the repeated integrals `iⁿerfc(z)` (`n ≥ −1`; junk below). -/
noncomputable def ierfc (n : ℤ) (z : ℂ) : ℂ :=
  if n < 0 then 2 / ((√π : ℝ) : ℂ) * cexp (-z ^ 2) else 2 / ((√π : ℝ) : ℂ) * ierfcInt n.toNat z

/-- **DLMF 7.18.1**: `i⁻¹erfc(z) = (2/√π) e^{−z²}`. -/
theorem dlmf_7_18_1_neg (z : ℂ) : ierfc (-1) z = 2 / ((√π : ℝ) : ℂ) * cexp (-z ^ 2) := by
  simp [ierfc]

/-- **DLMF 7.18.1**: `i⁰erfc(z) = erfc z`. -/
theorem dlmf_7_18_1_zero (z : ℂ) : ierfc 0 z = erfc z := by
  simp [ierfc, ierfcInt, erfc]

theorem ierfc_nat (n : ℕ) (z : ℂ) : ierfc n z = 2 / ((√π : ℝ) : ℂ) * ierfcInt n z := by
  simp [ierfc]

/-- **DLMF 7.18.2** (closed form, along `t = z + s`):
`iⁿerfc(z) = (2/√π) ∫_z^∞ (t − z)ⁿ/n! e^{−t²} dt`. -/
theorem dlmf_7_18_2_closed (n : ℕ) (z : ℂ) :
    ierfc n z = 2 / ((√π : ℝ) : ℂ) * ∫ s in Ioi (0 : ℝ),
      ((z + s) - z) ^ n / n ! * cexp (-(z + s) ^ 2) := by
  rw [ierfc_nat, ierfcInt]
  simp only [add_sub_cancel_left]

/-- `|e^{−(z+t)²}| ≤ e^{|z|²} e^{−t²/2}` for real `t`. -/
theorem norm_cexp_neg_add_sq_le (z : ℂ) (t : ℝ) :
    ‖cexp (-(z + t) ^ 2)‖ ≤ Real.exp (‖z‖ ^ 2) * Real.exp (-(t ^ 2 / 2)) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : (-(z + t) ^ 2).re = -((z.re + t) ^ 2 - z.im ^ 2) := by simp [sq]
  rw [h1]
  have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [h2]
  nlinarith [sq_nonneg (2 * z.re + t)]

theorem integrableOn_pow_mul_cexp (k : ℕ) (z : ℂ) :
    IntegrableOn (fun s : ℝ => (s : ℂ) ^ k / k ! * cexp (-(z + s) ^ 2)) (Ioi 0) := by
  have h0 : Integrable fun s : ℝ => s ^ k * Real.exp (-(1 / 2) * s ^ 2) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
      (show (-1 : ℝ) < (k : ℝ) by have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; linarith)
    simp only [Real.rpow_natCast] at h
    exact h
  have hb := h0.const_mul (Real.exp (‖z‖ ^ 2) / k !)
  refine Integrable.mono' hb.integrableOn
    ((Continuous.continuousOn (by fun_prop)).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_)
  have hs : 0 ≤ s := le_of_lt hs
  rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs,
    Complex.norm_natCast]
  have := norm_cexp_neg_add_sq_le z s
  have hk : (0 : ℝ) < k ! := by positivity
  calc s ^ k / k ! * ‖cexp (-(z + s) ^ 2)‖ ≤ s ^ k / k ! *
      (Real.exp (‖z‖ ^ 2) * Real.exp (-(s ^ 2 / 2))) := by gcongr
    _ = Real.exp (‖z‖ ^ 2) / k ! * (s ^ k * Real.exp (-(1 / 2) * s ^ 2)) := by ring_nf

theorem tendsto_pow_mul_exp_neg_sq_half (m : ℕ) :
    Tendsto (fun s : ℝ => s ^ m * Real.exp (-(s ^ 2 / 2))) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).const_mul (Real.exp (1 / 2))
  rw [mul_zero] at h
  refine squeeze_zero' ((eventually_ge_atTop 0).mono fun s hs => by positivity) ?_ h
  filter_upwards [eventually_ge_atTop 0] with s hs
  rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
  gcongr
  nlinarith [sq_nonneg (s - 1)]

/-- The integration by parts behind 7.18.7. -/
theorem ierfcInt_rec (m : ℕ) (z : ℂ) :
    ((m : ℂ) + 1) * ierfcInt (m + 1) z =
      -z * ierfcInt m z + 1 / 2 * (if m = 0 then cexp (-z ^ 2) else ierfcInt (m - 1) z) := by
  set e : ℝ → ℂ := fun s => cexp (-(z + s) ^ 2) with he
  set Ψ : ℝ → ℂ := fun s => -(1 / 2) * ((s : ℂ) ^ m / m ! * e s) with hΨ
  set Ψ' : ℝ → ℂ := fun s => (s : ℂ) ^ m / m ! * (z + s) * e s -
    1 / 2 * (if m = 0 then 0 else (s : ℂ) ^ (m - 1) / (m - 1) ! * e s) with hΨ'
  have hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt Ψ (Ψ' s) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) ^ m) ((m : ℂ) * (s : ℂ) ^ (m - 1)) s := by
      simpa using (hasDerivAt_pow m (s : ℂ)).comp_ofReal
    have h2 : HasDerivAt e (e s * (-(2 * (z + s)))) s := by
      have : HasDerivAt (fun s : ℝ => -(z + (s : ℂ)) ^ 2) (-(2 * (z + s))) s := by
        have := ((hasDerivAt_id (s : ℂ)).const_add z).pow 2 |>.neg |>.comp_ofReal
        simpa using this
      exact this.cexp
    have := ((h1.div_const (m ! : ℂ)).mul h2).const_mul (-(1 / 2) : ℂ)
    refine this.congr_deriv ?_
    simp only [hΨ']
    rcases m with _ | m
    · simp; ring
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast
      have : (m ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
      field_simp
      ring
  have hi : ∀ k, IntegrableOn (fun s : ℝ => (s : ℂ) ^ k / k ! * e s) (Ioi 0) :=
    fun k => integrableOn_pow_mul_cexp k z
  have hint : IntegrableOn Ψ' (Ioi 0) := by
    have hA : IntegrableOn (fun s : ℝ => (s : ℂ) ^ m / m ! * (z + s) * e s) (Ioi 0) := by
      have : IntegrableOn _ (Ioi (0 : ℝ)) :=
        ((hi m).const_mul z).add ((hi (m + 1)).const_mul ((m : ℂ) + 1))
      refine this.congr_fun (fun s _ => ?_) measurableSet_Ioi
      simp only [Pi.add_apply, Nat.factorial_succ]; push_cast
      have : (m ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
      field_simp; ring
    refine hA.sub (Integrable.const_mul ?_ _)
    rcases m with _ | m
    · simp
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; exact hi m
  have hcont : Continuous Ψ := by simp only [hΨ, he]; fun_prop
  have h0 : Tendsto Ψ (𝓝[>] 0) (𝓝 (Ψ 0)) := (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hinf : Tendsto Ψ atTop (𝓝 0) := by
    have h := (tendsto_pow_mul_exp_neg_sq_half m).const_mul (1 / 2 * Real.exp (‖z‖ ^ 2) / m !)
    rw [mul_zero] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [eventually_ge_atTop 0] with s hs
    simp only [hΨ, he]
    rw [norm_mul, norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hs, Complex.norm_natCast]
    have := norm_cexp_neg_add_sq_le z s
    have hk : (0 : ℝ) < m ! := by positivity
    calc ‖(1 / 2 : ℂ)‖ * (s ^ m / m ! * ‖cexp (-(z + s) ^ 2)‖) ≤
        1 / 2 * (s ^ m / m ! * (Real.exp (‖z‖ ^ 2) * Real.exp (-(s ^ 2 / 2)))) := by
          rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; gcongr
      _ = 1 / 2 * Real.exp (‖z‖ ^ 2) / m ! * (s ^ m * Real.exp (-(s ^ 2 / 2))) := by ring
  have hftc := integral_Ioi_eq_sub_of_deriv hd hint h0 hinf
  -- evaluate both sides
  have hsplit : ∫ s in Ioi (0 : ℝ), Ψ' s = z * ierfcInt m z + ((m : ℂ) + 1) * ierfcInt (m + 1) z -
      1 / 2 * (if m = 0 then 0 else ierfcInt (m - 1) z) := by
    have hA : ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ m / m ! * (z + s) * e s =
        z * ierfcInt m z + ((m : ℂ) + 1) * ierfcInt (m + 1) z := by
      rw [ierfcInt, ierfcInt, ← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hi m).const_mul z) ((hi (m + 1)).const_mul _)]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      simp only [he, Nat.factorial_succ]; push_cast
      have : (m ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
      field_simp; ring
    have hB : IntegrableOn (fun s : ℝ => 1 / 2 * (if m = 0 then 0 else
        (s : ℂ) ^ (m - 1) / (m - 1) ! * e s)) (Ioi 0) := by
      refine Integrable.const_mul ?_ _
      rcases m with _ | m
      · simp
      · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; exact hi m
    rw [integral_sub ?_ hB, hA, integral_const_mul]
    · congr 2
      rcases m with _ | m
      · simp
      · simp [ierfcInt, he]
    · have : IntegrableOn _ (Ioi (0 : ℝ)) :=
        ((hi m).const_mul z).add ((hi (m + 1)).const_mul ((m : ℂ) + 1))
      refine this.congr_fun (fun s _ => ?_) measurableSet_Ioi
      simp only [Pi.add_apply, Nat.factorial_succ]; push_cast
      have : (m ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
      field_simp; ring
  rw [hsplit] at hftc
  have hΨ0 : Ψ 0 = -(1 / 2) * (if m = 0 then cexp (-z ^ 2) else 0) := by
    rcases m with _ | m <;> simp [hΨ, he]
  rw [hΨ0] at hftc
  rcases m with _ | m
  · simp at hftc ⊢; linear_combination hftc
  · simp only [Nat.add_one_ne_zero, ↓reduceIte] at hftc ⊢; linear_combination hftc

/-- **DLMF 7.18.7**: `iⁿerfc(z) = −(z/n) iⁿ⁻¹erfc(z) + (1/(2n)) iⁿ⁻²erfc(z)`, `n ≥ 1`. -/
theorem dlmf_7_18_7 {n : ℤ} (hn : 1 ≤ n) (z : ℂ) :
    ierfc n z = -(z / n) * ierfc (n - 1) z + 1 / (2 * n) * ierfc (n - 2) z := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
  have h := ierfcInt_rec m z
  have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [show (m : ℤ) + 1 - 1 = m by ring, show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
    ierfc_nat, ierfc_nat]
  rcases m with _ | m
  · rw [show ((0 + 1 : ℕ) : ℤ) - 2 = -1 by norm_num, dlmf_7_18_1_neg]
    simp only [↓reduceIte] at h
    push_cast at h hm ⊢
    have h' : ierfcInt (0 + 1) z = (-z * ierfcInt 0 z + 1 / 2 * cexp (-z ^ 2)) / ((0 : ℂ) + 1) :=
      eq_div_of_mul_eq hm (by rw [mul_comm]; exact h)
    rw [h']
    field_simp
    ring
  · rw [show ((m + 1 + 1 : ℕ) : ℤ) - 2 = ((m : ℕ) : ℤ) by push_cast; ring, ierfc_nat]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h
    push_cast at h hm ⊢
    have h' : ierfcInt (m + 1 + 1) z =
        (-z * ierfcInt (m + 1) z + 1 / 2 * ierfcInt m z) / ((m : ℂ) + 1 + 1) :=
      eq_div_of_mul_eq hm (by rw [mul_comm]; exact h)
    rw [h']
    field_simp

/-- The recurrence in the form `n iⁿerfc = −z iⁿ⁻¹erfc + ½ iⁿ⁻²erfc`. -/
theorem ierfc_rec {n : ℤ} (hn : 1 ≤ n) (z : ℂ) :
    (n : ℂ) * ierfc n z = -z * ierfc (n - 1) z + 1 / 2 * ierfc (n - 2) z := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [dlmf_7_18_7 hn]
  field_simp

/-- The recurrence solved for `iⁿ⁺¹erfc`. -/
theorem ierfc_succ_eq (n : ℕ) : ierfc ((n : ℤ) + 1) =
    fun z => (-z * ierfc n z + 1 / 2 * ierfc ((n : ℤ) - 1) z) / ((n : ℂ) + 1) := by
  funext z
  have h := ierfc_rec (n := (n : ℤ) + 1) (by omega) z
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [show (n : ℤ) + 1 - 1 = n by ring, show (n : ℤ) + 1 - 2 = (n : ℤ) - 1 by ring] at h
  push_cast at h
  exact eq_div_of_mul_eq hn (by rw [mul_comm]; exact h)

theorem hasDerivAt_ierfc_neg_one (z : ℂ) :
    HasDerivAt (ierfc (-1)) (-2 * z * ierfc (-1) z) z := by
  have he : ierfc (-1) = fun z => 2 / ((√π : ℝ) : ℂ) * cexp (-z ^ 2) := funext dlmf_7_18_1_neg
  rw [he]
  have h := ((hasDerivAt_pow 2 z).neg.cexp).const_mul (2 / ((√π : ℝ) : ℂ))
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply]
  push_cast; ring

/-- **DLMF 7.18.3**: `d/dz iⁿerfc(z) = −iⁿ⁻¹erfc(z)`, `n = 0, 1, 2, …`. -/
theorem dlmf_7_18_3 (n : ℕ) (z : ℂ) : HasDerivAt (ierfc n) (-ierfc ((n : ℤ) - 1) z) z := by
  suffices h : ∀ n : ℕ, (∀ z, HasDerivAt (ierfc n) (-ierfc ((n : ℤ) - 1) z) z) ∧
      ∀ z, HasDerivAt (ierfc ((n : ℤ) + 1)) (-ierfc n z) z by
    exact (h n).1 z
  intro n
  induction n with
  | zero =>
    have h0 : ∀ z, HasDerivAt (ierfc ((0 : ℕ) : ℤ)) (-ierfc (((0 : ℕ) : ℤ) - 1) z) z := by
      intro z
      have he : ierfc ((0 : ℕ) : ℤ) = erfc := funext dlmf_7_18_1_zero
      rw [he, show ((0 : ℕ) : ℤ) - 1 = -1 by norm_num, dlmf_7_18_1_neg]
      exact hasDerivAt_erfc_complex z
    refine ⟨h0, fun z => ?_⟩
    rw [ierfc_succ_eq 0]
    have h1 := (((hasDerivAt_id z).neg.mul (h0 z)).add
      ((hasDerivAt_ierfc_neg_one z).const_mul (1 / 2 : ℂ))).div_const ((0 : ℂ) + 1)
    simp only [Nat.cast_zero, zero_sub] at h1 ⊢
    refine h1.congr_deriv ?_
    simp only [Pi.neg_apply, id_eq]
    ring
  | succ n ih =>
    refine ⟨fun z => by simpa using ih.2 z, fun z => ?_⟩
    rw [show ((n + 1 : ℕ) : ℤ) + 1 = (((n + 1 : ℕ) : ℤ) + 1) by rfl, ierfc_succ_eq (n + 1)]
    have h1 := (((hasDerivAt_id z).neg.mul (ih.2 z)).add
      ((ih.1 z).const_mul (1 / 2 : ℂ))).div_const (((n + 1 : ℕ) : ℂ) + 1)
    have hr := ierfc_rec (n := (n : ℤ) + 1) (by omega) z
    rw [show (n : ℤ) + 1 - 1 = n by ring, show (n : ℤ) + 1 - 2 = (n : ℤ) - 1 by ring] at hr
    have hn : (((n + 1 : ℕ) : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = n by push_cast; ring]
    refine h1.congr_deriv ?_
    rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring]
    simp only [Pi.neg_apply, id_eq]
    field_simp
    push_cast at hr ⊢
    linear_combination (2 : ℂ) * hr

theorem differentiable_ierfc_nat (n : ℕ) : Differentiable ℂ (ierfc n) :=
  fun z => (dlmf_7_18_3 n z).differentiableAt

/-- `iⁿerfc` is entire for every `n ≥ −1`. -/
theorem differentiable_ierfc {n : ℤ} (hn : -1 ≤ n) : Differentiable ℂ (ierfc n) := by
  rcases (by omega : n = -1 ∨ 0 ≤ n) with rfl | h
  · exact fun z => (hasDerivAt_ierfc_neg_one z).differentiableAt
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact differentiable_ierfc_nat m

theorem deriv_ierfc (n : ℕ) : deriv (ierfc n) = fun z => -ierfc ((n : ℤ) - 1) z :=
  funext fun z => (dlmf_7_18_3 n z).deriv

/-- **DLMF 7.18.4**:
`dⁿ/dzⁿ (e^{z²} erfc z) = (−1)ⁿ 2ⁿ n! e^{z²} iⁿerfc(z)`, `n = 0, 1, 2, …`. -/
theorem dlmf_7_18_4 (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun z => cexp (z ^ 2) * erfc z) z =
      (-1) ^ n * 2 ^ n * n ! * cexp (z ^ 2) * ierfc n z := by
  suffices h : iteratedDeriv n (fun z => cexp (z ^ 2) * erfc z) =
      fun z => (-1) ^ n * 2 ^ n * n ! * cexp (z ^ 2) * ierfc n z from congrFun h z
  induction n with
  | zero =>
    funext z
    simp [dlmf_7_18_1_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    have hd := ((hasDerivAt_pow 2 z).cexp.mul (dlmf_7_18_3 n z)).const_mul
      ((-1 : ℂ) ^ n * 2 ^ n * n !)
    have hr := ierfc_rec (n := (n : ℤ) + 1) (by omega) z
    rw [show (n : ℤ) + 1 - 1 = n by ring, show (n : ℤ) + 1 - 2 = (n : ℤ) - 1 by ring] at hr
    have hd' : HasDerivAt (fun z => (-1) ^ n * 2 ^ n * (n ! : ℂ) * cexp (z ^ 2) * ierfc n z)
        ((-1) ^ n * 2 ^ n * n ! * (cexp (z ^ 2) * (↑2 * z ^ (2 - 1)) * ierfc n z +
          cexp (z ^ 2) * -ierfc ((n : ℤ) - 1) z)) z := by
      refine hd.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      simp only [Pi.mul_apply]; ring
    rw [hd'.deriv, show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring, Nat.factorial_succ]
    push_cast at hr ⊢
    linear_combination (-1) ^ n * 2 ^ n * (n ! : ℂ) * cexp (z ^ 2) * (2 * hr)

/-- **DLMF 7.18.5**: `W = A iⁿerfc(z) + B iⁿerfc(−z)` solves `W″ + 2zW′ − 2nW = 0`. -/
theorem dlmf_7_18_5 (n : ℕ) (A B z : ℂ) :
    let W : ℂ → ℂ := fun z => A * ierfc n z + B * ierfc n (-z)
    deriv (deriv W) z + 2 * z * deriv W z - 2 * n * W z = 0 := by
  intro W
  have hW : deriv W = fun z => -A * ierfc ((n : ℤ) - 1) z + B * ierfc ((n : ℤ) - 1) (-z) := by
    funext z
    have h : HasDerivAt W (A * -ierfc ((n : ℤ) - 1) z + B * (-ierfc ((n : ℤ) - 1) (-z) * -1))
        z := ((dlmf_7_18_3 n z).const_mul A).add
      (((dlmf_7_18_3 n (-z)).comp z (hasDerivAt_neg z)).const_mul B)
    rw [h.deriv]; ring
  rw [hW]
  rcases n with _ | m
  · -- `n = 0`: the index `−1` term
    have h : HasDerivAt (fun z => -A * ierfc (-1) z + B * ierfc (-1) (-z))
        (-A * (-2 * z * ierfc (-1) z) + B * (-2 * -z * ierfc (-1) (-z) * -1)) z :=
      (((hasDerivAt_ierfc_neg_one z).const_mul (-A)).add
      (((hasDerivAt_ierfc_neg_one (-z)).comp z (hasDerivAt_neg z)).const_mul B))
    simp only [Nat.cast_zero, zero_sub]
    rw [h.deriv]
    simp only [dlmf_7_18_1_neg, W]
    ring
  · have h : HasDerivAt (fun z => -A * ierfc m z + B * ierfc m (-z))
        (-A * -ierfc ((m : ℤ) - 1) z + B * (-ierfc ((m : ℤ) - 1) (-z) * -1)) z :=
      (((dlmf_7_18_3 m z).const_mul (-A)).add
      (((dlmf_7_18_3 m (-z)).comp z (hasDerivAt_neg z)).const_mul B))
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring]
    rw [h.deriv]
    have h1 := ierfc_rec (n := (m : ℤ) + 1) (by omega) z
    have h2 := ierfc_rec (n := (m : ℤ) + 1) (by omega) (-z)
    rw [show (m : ℤ) + 1 - 1 = m by ring, show (m : ℤ) + 1 - 2 = (m : ℤ) - 1 by ring] at h1 h2
    simp only [W, show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring]
    push_cast at h1 h2 ⊢
    linear_combination (-2 * A) * h1 + (-2 * B) * h2

/-! ### 7.18.2: the repeated integral -/

/-- The constant of `ierfc_shift_le`. -/
noncomputable def ierfcShiftC (z : ℂ) : ℝ :=
  Real.exp (z.im ^ 2 + 2 * z.re ^ 2 + (2 * |z.re| + 1) ^ 2 / 4)

theorem norm_cexp_shift_le (z : ℂ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ‖cexp (-((z + s) + t) ^ 2)‖ ≤
      ierfcShiftC z * Real.exp (-s) * Real.exp (-(1 / 2) * t ^ 2) := by
  rw [Complex.norm_exp, ierfcShiftC, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : (-((z + s) + t) ^ 2).re = -((z.re + s + t) ^ 2 - z.im ^ 2) := by simp [sq]
  rw [h1]
  have ha := abs_nonneg z.re
  have hq := quad_le_lin (c := 2 * |z.re|) (t := s) (d := 1) one_pos
  have hx : -(z.re * (s + t)) ≤ |z.re| * (s + t) := by
    have := neg_abs_le z.re; nlinarith
  have hsq : z.re ^ 2 = |z.re| ^ 2 := (sq_abs _).symm
  nlinarith [sq_nonneg (t - 2 * |z.re|), mul_nonneg hs ht]

theorem norm_ierfc_shift_le (k : ℕ) (z : ℂ) : ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s →
    ‖ierfc k (z + s)‖ ≤ C * Real.exp (-1 * s) ∧
      ‖ierfc ((k : ℤ) - 1) (z + s)‖ ≤ C * Real.exp (-1 * s) := by
  have h0 : ∀ j : ℕ, Integrable fun t : ℝ => t ^ j / j ! * Real.exp (-(1 / 2) * t ^ 2) := by
    intro j
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
      (show (-1 : ℝ) < (j : ℝ) by have : (0 : ℝ) ≤ j := Nat.cast_nonneg _; linarith)
    simp only [Real.rpow_natCast] at h
    exact (h.div_const (j ! : ℝ)).congr (Eventually.of_forall fun t => by ring)
  have hI : ∀ j : ℕ, ∀ s : ℝ, 0 ≤ s → ‖ierfc j (z + s)‖ ≤
      ‖2 / ((√π : ℝ) : ℂ)‖ * (ierfcShiftC z *
        ∫ t in Ioi (0 : ℝ), t ^ j / j ! * Real.exp (-(1 / 2) * t ^ 2)) * Real.exp (-1 * s) := by
    intro j s hs
    rw [ierfc_nat, norm_mul, mul_assoc]
    gcongr
    rw [ierfcInt]
    calc ‖∫ t in Ioi (0 : ℝ), (t : ℂ) ^ j / j ! * cexp (-((z + s) + t) ^ 2)‖ ≤
        ∫ t in Ioi (0 : ℝ), ierfcShiftC z * Real.exp (-s) *
          (t ^ j / j ! * Real.exp (-(1 / 2) * t ^ 2)) := by
          refine norm_integral_le_of_norm_le ((h0 j).const_mul _).integrableOn
            (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
          have ht : 0 ≤ t := le_of_lt ht
          rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht,
            Complex.norm_natCast]
          have := norm_cexp_shift_le z hs ht
          calc t ^ j / j ! * ‖cexp (-((z + s) + t) ^ 2)‖ ≤ t ^ j / j ! *
              (ierfcShiftC z * Real.exp (-s) * Real.exp (-(1 / 2) * t ^ 2)) := by gcongr
            _ = _ := by ring
      _ = _ := by rw [integral_const_mul, neg_one_mul]; ring
  rcases k with _ | k
  · refine ⟨max (‖2 / ((√π : ℝ) : ℂ)‖ * (ierfcShiftC z *
      ∫ t in Ioi (0 : ℝ), t ^ 0 / (0 : ℕ) ! * Real.exp (-(1 / 2) * t ^ 2)))
      (‖2 / ((√π : ℝ) : ℂ)‖ * ierfcShiftC z), fun s hs => ⟨?_, ?_⟩⟩
    · exact (hI 0 s hs).trans (by gcongr; exact le_max_left _ _)
    · rw [show ((0 : ℕ) : ℤ) - 1 = -1 by norm_num, dlmf_7_18_1_neg, norm_mul]
      have := norm_cexp_shift_le z hs le_rfl
      simp only [Complex.ofReal_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero,
        Real.exp_zero, mul_one] at this
      calc ‖2 / ((√π : ℝ) : ℂ)‖ * ‖cexp (-(z + s) ^ 2)‖ ≤
          ‖2 / ((√π : ℝ) : ℂ)‖ * (ierfcShiftC z * Real.exp (-s)) := by gcongr
        _ ≤ _ := by rw [← mul_assoc, neg_one_mul]; gcongr; exact le_max_right _ _
  · refine ⟨max (‖2 / ((√π : ℝ) : ℂ)‖ * (ierfcShiftC z *
      ∫ t in Ioi (0 : ℝ), t ^ (k + 1) / (k + 1 : ℕ) ! * Real.exp (-(1 / 2) * t ^ 2)))
      (‖2 / ((√π : ℝ) : ℂ)‖ * (ierfcShiftC z *
      ∫ t in Ioi (0 : ℝ), t ^ k / k ! * Real.exp (-(1 / 2) * t ^ 2))), fun s hs => ⟨?_, ?_⟩⟩
    · exact (hI (k + 1) s hs).trans (by gcongr; exact le_max_left _ _)
    · rw [show ((k + 1 : ℕ) : ℤ) - 1 = k by push_cast; ring]
      exact (hI k s hs).trans (by gcongr; exact le_max_right _ _)

/-- **DLMF 7.18.2**: `iⁿerfc(z) = ∫_z^∞ iⁿ⁻¹erfc(t) dt`, `n = 0, 1, 2, …`, along the horizontal
ray `t = z + s`. -/
theorem dlmf_7_18_2 (n : ℕ) (z : ℂ) :
    ierfc n z = ∫ s in Ioi (0 : ℝ), ierfc ((n : ℤ) - 1) (z + s) := by
  obtain ⟨C, hC⟩ := norm_ierfc_shift_le n z
  have hdiff : Differentiable ℂ (ierfc ((n : ℤ) - 1)) := differentiable_ierfc (by omega)
  have hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (fun s : ℝ => -ierfc n (z + s))
      (ierfc ((n : ℤ) - 1) (z + s)) s := by
    intro s _
    have h := ((dlmf_7_18_3 n (z + s)).comp (s : ℂ) ((hasDerivAt_id' (s : ℂ)).const_add z)).neg
    have h' := h.comp_ofReal (z := s)
    simpa using h'
  have hint : IntegrableOn (fun s : ℝ => ierfc ((n : ℤ) - 1) (z + s)) (Ioi 0) :=
    integrableOn_Ioi_of_le_exp one_pos
      ((hdiff.continuous.comp (continuous_const.add continuous_ofReal)).continuousOn)
      fun s hs => (hC s (le_of_lt hs)).2
  have hcont : Continuous fun s : ℝ => -ierfc n (z + s) :=
    ((differentiable_ierfc_nat n).continuous.comp (continuous_const.add continuous_ofReal)).neg
  have h0 : Tendsto (fun s : ℝ => -ierfc n (z + s)) (𝓝[>] 0) (𝓝 (-ierfc n z)) := by
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have hinf : Tendsto (fun s : ℝ => -ierfc n (z + s)) atTop (𝓝 0) := by
    have h := (tendsto_exp_neg_mul_atTop one_pos).const_mul C
    rw [mul_zero] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [eventually_ge_atTop 0] with s hs
    rw [norm_neg]
    simpa using (hC s hs).1
  rw [integral_Ioi_eq_sub_of_deriv hd hint h0 hinf]
  ring

/-! ### 7.18.8: Hermite polynomials -/

/-- `Hₙ₊₂(w) = 2w Hₙ₊₁(w) − 2(n + 1) Hₙ(w)` over `ℂ`. -/
theorem aeval_physHermite_succ_succ (n : ℕ) (w : ℂ) :
    Polynomial.aeval w (physHermite (n + 2)) =
      2 * w * Polynomial.aeval w (physHermite (n + 1)) -
        2 * ((n : ℂ) + 1) * Polynomial.aeval w (physHermite n) := by
  rw [physHermite_succ (n + 1), derivative_physHermite_succ n]
  simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Complex.coe_algebraMap]
  push_cast; ring

/-- The right side of 7.18.8, written with `(−i)ⁿ` and `2ⁿ`. -/
noncomputable def ierfcHermiteRhs (n : ℕ) (z : ℂ) : ℂ :=
  (-I) ^ n * 2 / (2 ^ n * n !) * Polynomial.aeval (I * z) (physHermite n)

theorem ierfcHermiteRhs_rec (n : ℕ) (z : ℂ) :
    ((n : ℂ) + 2) * ierfcHermiteRhs (n + 2) z =
      z * ierfcHermiteRhs (n + 1) z + 1 / 2 * ierfcHermiteRhs n z := by
  have hI2 : (-I) ^ (n + 2) = -(-I) ^ n := by rw [pow_add, neg_sq, I_sq]; ring
  have hfac : ((n + 2 : ℕ) ! : ℂ) = ((n : ℂ) + 2) * ((n : ℂ) + 1) * n ! := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hfac1 : ((n + 1 : ℕ) ! : ℂ) = ((n : ℂ) + 1) * n ! := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have h1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h2 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  simp only [ierfcHermiteRhs]
  rw [aeval_physHermite_succ_succ, hI2, pow_succ (-I) n, hfac, hfac1]
  field_simp
  ring

/-- **DLMF 7.18.8** (with `i⁻ⁿ = (−i)ⁿ`):
`(−1)ⁿ iⁿerfc(z) + iⁿerfc(−z) = i⁻ⁿ/(2ⁿ⁻¹ n!) Hₙ(iz)`. -/
theorem ierfc_hermite (n : ℕ) (z : ℂ) :
    (-1) ^ n * ierfc n z + ierfc n (-z) = ierfcHermiteRhs n z := by
  suffices h : ∀ n : ℕ, ((-1) ^ n * ierfc n z + ierfc n (-z) = ierfcHermiteRhs n z) ∧
      ((-1) ^ (n + 1) * ierfc ((n + 1 : ℕ) : ℤ) z + ierfc ((n + 1 : ℕ) : ℤ) (-z) =
        ierfcHermiteRhs (n + 1) z) from (h n).1
  intro n
  induction n with
  | zero =>
    have h1 := ierfc_rec (n := 1) le_rfl z
    have h2 := ierfc_rec (n := 1) le_rfl (-z)
    norm_num at h1 h2
    have hm : ierfc (-1) (-z) = ierfc (-1) z := by simp [dlmf_7_18_1_neg]
    refine ⟨?_, ?_⟩
    · simp only [pow_zero, one_mul, Nat.cast_zero, dlmf_7_18_1_zero, erfc_neg, ierfcHermiteRhs,
        Nat.factorial_zero, physHermite_zero, map_one]
      norm_num
    · simp only [zero_add, Nat.cast_one, pow_one, ierfcHermiteRhs, Nat.factorial_one,
        physHermite_succ 0, physHermite_zero]
      rw [h1, h2, hm, dlmf_7_18_1_zero, dlmf_7_18_1_zero, erfc_neg]
      simp only [mul_one, Polynomial.derivative_one, sub_zero, map_mul, Polynomial.aeval_C,
        Polynomial.aeval_X, Complex.coe_algebraMap]
      push_cast
      linear_combination (2 * z) * I_sq
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have hr1 := ierfc_rec (n := (n : ℤ) + 2) (by omega) z
    have hr2 := ierfc_rec (n := (n : ℤ) + 2) (by omega) (-z)
    rw [show (n : ℤ) + 2 - 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      show (n : ℤ) + 2 - 2 = n by ring] at hr1 hr2
    have hR := ierfcHermiteRhs_rec n z
    have h2 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    rw [show ((n + 1 + 1 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring]
    rw [← ih.1, ← ih.2] at hR
    push_cast at hr1 hr2 hR
    apply mul_left_cancel₀ h2
    linear_combination (-1) ^ n * hr1 + hr2 - hR

/-- **DLMF 7.18.8**: `(−1)ⁿ iⁿerfc(z) + iⁿerfc(−z) = i⁻ⁿ/(2ⁿ⁻¹ n!) Hₙ(iz)`. -/
theorem dlmf_7_18_8 (n : ℕ) (z : ℂ) :
    (-1) ^ n * ierfc n z + ierfc n (-z) =
      I ^ (-(n : ℤ)) / (2 ^ ((n : ℤ) - 1) * n !) * Polynomial.aeval (I * z) (physHermite n) := by
  rw [ierfc_hermite, ierfcHermiteRhs]
  have hI : I ^ (-(n : ℤ)) = (-I) ^ n := by
    rw [zpow_neg, zpow_natCast]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← mul_pow]; simp
  have h2 : (2 : ℂ) ^ ((n : ℤ) - 1) = 2 ^ n / 2 := by
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_one]
  rw [hI, h2]
  have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  field_simp

/-! ### 7.18.12: the functions `Hhₙ` -/

/-- The functions `Hhₙ(z)`, `n ≥ −1`: `Hh₋₁(z) = e^{−z²/2}` and
`Hhₙ(z) = (1/n!) ∫₀^∞ tⁿ e^{−(z+t)²/2} dt` (`= ∫_z^∞ Hhₙ₋₁(t) dt`, §12.7(ii)); junk below `−1`.
DLMF introduces them through 7.18.12. -/
noncomputable def hhFn (n : ℤ) (z : ℂ) : ℂ :=
  if n < 0 then cexp (-z ^ 2 / 2)
  else 1 / n.toNat ! * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n.toNat * cexp (-(z + t) ^ 2 / 2)

theorem hhFn_sqrt_two_mul (n : ℕ) (z : ℂ) :
    hhFn n (((√2 : ℝ) : ℂ) * z) = ((√2 : ℝ) : ℂ) ^ (n + 1) * ierfcInt n z := by
  have hs : (0 : ℝ) < √2 := by positivity
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; simp
  simp only [hhFn, Int.toNat_natCast, show ¬ ((n : ℤ) < 0) by omega, ↓reduceIte]
  have h := integral_comp_mul_left_Ioi'
    (fun t : ℝ => (t : ℂ) ^ n * cexp (-(((√2 : ℝ) : ℂ) * z + t) ^ 2 / 2)) 0 hs
  rw [mul_zero] at h
  rw [← h, ierfcInt, Complex.real_smul, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have he : -(((√2 : ℝ) : ℂ) * z + ((√2 * t : ℝ) : ℂ)) ^ 2 / 2 = -(z + t) ^ 2 := by
    push_cast
    rw [show (((√2 : ℝ) : ℂ) * z + (√2 : ℝ) * t) = ((√2 : ℝ) : ℂ) * (z + t) by ring, mul_pow, h2]
    ring
  rw [he]
  have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  push_cast
  field_simp
  ring

/-- **DLMF 7.18.12**: `iⁿerfc(z) = Hhₙ(√2 z)/√(2ⁿ⁻¹π)`, `n = −1, 0, 1, …`. -/
theorem dlmf_7_18_12 {n : ℤ} (hn : -1 ≤ n) (z : ℂ) :
    ierfc n z = hhFn n (((√2 : ℝ) : ℂ) * z) / ((√(2 ^ (n - 1) * π) : ℝ) : ℂ) := by
  have hpi : (0 : ℝ) < √π := Real.sqrt_pos.2 Real.pi_pos
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; simp
  rcases (by omega : n = -1 ∨ 0 ≤ n) with rfl | h
  · have hS : √((2 : ℝ) ^ ((-1 : ℤ) - 1) * π) = √π / 2 := by
      rw [show (2 : ℝ) ^ ((-1 : ℤ) - 1) * π = (√π / 2) ^ 2 by
        rw [div_pow, Real.sq_sqrt Real.pi_pos.le]; norm_num; ring]
      exact Real.sqrt_sq (by positivity)
    rw [hS, dlmf_7_18_1_neg, hhFn]
    simp only [show (-1 : ℤ) < 0 by norm_num, ↓reduceIte]
    rw [mul_pow, h2]
    have : ((√π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    push_cast
    field_simp
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have hS : √((2 : ℝ) ^ ((m : ℤ) - 1) * π) = √2 ^ (m + 1) * √π / 2 := by
      rw [show (2 : ℝ) ^ ((m : ℤ) - 1) * π = (√2 ^ (m + 1) * √π / 2) ^ 2 by
        rw [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, ← pow_mul,
          show (m + 1) * 2 = 2 * (m + 1) by ring, pow_mul, Real.sq_sqrt (by norm_num),
          zpow_sub₀ two_ne_zero, zpow_natCast, zpow_one, pow_succ]
        ring]
      exact Real.sqrt_sq (by positivity)
    rw [hS, ierfc_nat, hhFn_sqrt_two_mul]
    have : ((√π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    have h2' : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < √2).ne'
    push_cast
    field_simp

/-! ### 7.18.6: the power series -/

/-- `1/(2ʲ Γ(1 + j/2))`; for `j ≥ −1` this is `iʲerfc(0)` (`ierfc_zero_eq`). -/
noncomputable def ierfcZero (j : ℤ) : ℝ := 1 / ((2 : ℝ) ^ j * Real.Gamma (1 + (j : ℝ) / 2))

/-- `ierfcZero (j + 2) = ierfcZero j / (2(j + 2))`, from `Γ(x + 1) = xΓ(x)`. -/
theorem ierfcZero_add_two (j : ℤ) (hj : (1 + (j : ℝ) / 2) ≠ 0) :
    ierfcZero (j + 2) = ierfcZero j * (1 + (j : ℝ) / 2)⁻¹ / 4 := by
  have hG := Real.Gamma_add_one hj
  rw [ierfcZero, ierfcZero, zpow_add₀ two_ne_zero]
  rw [show 1 + ((j + 2 : ℤ) : ℝ) / 2 = 1 + (j : ℝ) / 2 + 1 by push_cast; ring, hG]
  norm_num
  ring

theorem ierfc_zero_eq (N : ℕ) : ierfc ((N : ℤ) - 1) 0 = (ierfcZero ((N : ℤ) - 1) : ℂ) := by
  suffices h : ∀ N : ℕ, ierfc ((N : ℤ) - 1) 0 = (ierfcZero ((N : ℤ) - 1) : ℂ) ∧
      ierfc ((N : ℤ)) 0 = (ierfcZero N : ℂ) by
    exact (h N).1
  intro N
  induction N with
  | zero =>
    have hpi := Real.sqrt_pos.2 Real.pi_pos
    refine ⟨?_, ?_⟩
    · rw [show ((0 : ℕ) : ℤ) - 1 = -1 by norm_num, dlmf_7_18_1_neg, ierfcZero]
      norm_num [Real.Gamma_one_half_eq]
      ring
    · rw [show ((0 : ℕ) : ℤ) = 0 by rfl, dlmf_7_18_1_zero, erfc_zero', ierfcZero]
      norm_num
  | succ N ih =>
    refine ⟨by simpa using ih.2, ?_⟩
    have hr := ierfc_rec (n := (N : ℤ) + 1) (by omega) 0
    rw [show (N : ℤ) + 1 - 1 = N by ring, show (N : ℤ) + 1 - 2 = (N : ℤ) - 1 by ring,
      ih.1] at hr
    have hx : (1 + (((N : ℤ) - 1 : ℤ) : ℝ) / 2) ≠ 0 := by
      push_cast; have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; intro h; linarith
    have hz := ierfcZero_add_two ((N : ℤ) - 1) hx
    rw [show (N : ℤ) - 1 + 2 = ((N + 1 : ℕ) : ℤ) by push_cast; ring] at hz
    have hN : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    rw [hz]
    push_cast at hr ⊢
    apply mul_left_cancel₀ hN
    rw [hr]
    rw [show (1 : ℂ) + ((N : ℂ) - 1) / 2 = ((N : ℂ) + 1) / 2 by ring]
    field_simp
    ring

/-- `Hₙ(0)` vanishes for odd `n`, and `ierfcZero (−1 − j) = (2/√π) Hⱼ(0)`. -/
theorem ierfcZero_neg (j : ℕ) :
    ((ierfcZero (-1 - j) : ℝ) : ℂ) =
      2 / ((√π : ℝ) : ℂ) * Polynomial.aeval (0 : ℂ) (physHermite j) := by
  suffices h : ∀ j : ℕ, (((ierfcZero (-1 - j) : ℝ) : ℂ) =
      2 / ((√π : ℝ) : ℂ) * Polynomial.aeval (0 : ℂ) (physHermite j)) ∧
      (((ierfcZero (-1 - (j + 1 : ℕ)) : ℝ) : ℂ) =
      2 / ((√π : ℝ) : ℂ) * Polynomial.aeval (0 : ℂ) (physHermite (j + 1))) from (h j).1
  intro j
  induction j with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [ierfcZero, physHermite_zero]
      rw [show (1 + -1 / 2 : ℝ) = 1 / 2 by norm_num, Real.Gamma_one_half_eq]
      ring
    · simp [ierfcZero, physHermite_succ, physHermite_zero]
  | succ j ih =>
    refine ⟨ih.2, ?_⟩
    have hx : (1 + ((-1 - (j : ℤ) - 2 : ℤ) : ℝ) / 2) ≠ 0 := by
      push_cast; have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; intro h; linarith
    have hz := ierfcZero_add_two (-1 - (j : ℤ) - 2) hx
    rw [show -1 - (j : ℤ) - 2 + 2 = -1 - j by ring] at hz
    rw [show (-1 - ((j + 1 + 1 : ℕ) : ℤ)) = -1 - (j : ℤ) - 2 by push_cast; ring,
      aeval_physHermite_succ_succ]
    have hx' : (1 + ((-1 - (j : ℂ) - 2)) / 2) ≠ 0 := by exact_mod_cast hx
    have e1 : ((ierfcZero (-1 - (j : ℤ) - 2) : ℝ) : ℂ) =
        (ierfcZero (-1 - j) : ℂ) * (4 * (1 + ((-1 - (j : ℂ) - 2)) / 2)) := by
      have : (2 + (-1 - (j : ℂ) - 2)) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this
        linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      rw [hz]; push_cast; field_simp
    rw [e1, ih.1]
    ring

/-- The `j`th derivative of `i⁻¹erfc` at `0`. -/
theorem iteratedDeriv_ierfc_neg_one (j : ℕ) :
    iteratedDeriv j (ierfc (-1)) 0 =
      (-1) ^ j * (2 / ((√π : ℝ) : ℂ)) * Polynomial.aeval (0 : ℂ) (physHermite j) := by
  have he : ierfc (-1) = deriv erf := funext fun z => by
    rw [(hasDerivAt_erf z).deriv, dlmf_7_18_1_neg]
  rw [he, ← iteratedDeriv_succ', dlmf_7_10_1]
  simp

theorem iterate_deriv_const_mul (c : ℂ) (g : ℂ → ℂ) (j : ℕ) :
    deriv^[j] (fun x => c * g x) = fun x => c * deriv^[j] g x := by
  induction j generalizing g with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, deriv_const_mul_field', Function.iterate_succ_apply]
    exact ih (deriv g)

/-- `dᵏ/dzᵏ iᵐerfc = (−1)ᵏ iᵐ⁻ᵏerfc` for `k ≤ m + 1`. -/
theorem iteratedDeriv_ierfc_le (k : ℕ) : ∀ m : ℕ, k ≤ m + 1 →
    iteratedDeriv k (ierfc m) = fun z => (-1) ^ k * ierfc ((m : ℤ) - k) z := by
  induction k with
  | zero => intro m _; funext z; simp
  | succ k ih =>
    intro m hk
    rw [iteratedDeriv_succ', deriv_ierfc]
    rcases m with _ | m
    · obtain rfl : k = 0 := by omega
      funext z; simp
    · rw [show (fun z => -ierfc (((m + 1 : ℕ) : ℤ) - 1) z) = fun z => (-1) * ierfc m z by
        funext z; push_cast; ring_nf]
      rw [iteratedDeriv_eq_iterate, iterate_deriv_const_mul, ← iteratedDeriv_eq_iterate,
        ih m (by omega)]
      funext z; push_cast; ring_nf

theorem iteratedDeriv_ierfc_gt (m j : ℕ) :
    iteratedDeriv (m + 1 + j) (ierfc m) =
      fun z => (-1) ^ (m + 1) * iteratedDeriv j (ierfc (-1)) z := by
  rw [iteratedDeriv_eq_iterate, add_comm (m + 1) j, Function.iterate_add,
    Function.comp_def]
  simp only
  rw [← iteratedDeriv_eq_iterate (n := m + 1), iteratedDeriv_ierfc_le (m + 1) m le_rfl,
    show ((m : ℤ) - ((m + 1 : ℕ) : ℤ)) = -1 by push_cast; ring, iterate_deriv_const_mul,
    ← iteratedDeriv_eq_iterate]

/-- The Taylor coefficients of `iⁿerfc` at `0`. -/
theorem iteratedDeriv_ierfc_zero {n : ℤ} (hn : -1 ≤ n) (k : ℕ) :
    iteratedDeriv k (ierfc n) 0 = (-1) ^ k * (ierfcZero (n - k) : ℂ) := by
  rcases (by omega : n = -1 ∨ 0 ≤ n) with rfl | h
  · rw [iteratedDeriv_ierfc_neg_one, ierfcZero_neg]; ring
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rcases le_or_gt k m with hk | hk
    · rw [iteratedDeriv_ierfc_le k m (by omega)]
      simp only
      obtain ⟨N, hN⟩ : ∃ N : ℕ, (m : ℤ) - k = (N : ℤ) - 1 := ⟨m - k + 1, by omega⟩
      rw [hN, ierfc_zero_eq]
    · obtain ⟨j, rfl⟩ : ∃ j, k = m + 1 + j := ⟨k - (m + 1), by omega⟩
      rw [iteratedDeriv_ierfc_gt]
      simp only
      rw [iteratedDeriv_ierfc_neg_one,
        show ((m : ℤ) - ((m + 1 + j : ℕ) : ℤ)) = -1 - j by push_cast; ring, ierfcZero_neg]
      rw [pow_add (-1 : ℂ) (m + 1) j]
      ring

/-- The coefficients of 7.18.6: `(−1)ᵏ/(2ⁿ⁻ᵏ k! Γ(1 + ½n − ½k))`. -/
noncomputable def ierfcCoeff (n : ℤ) (k : ℕ) : ℝ :=
  (-1) ^ k / ((2 : ℝ) ^ (n - k) * k ! * Real.Gamma (1 + (n : ℝ) / 2 - (k : ℝ) / 2))

/-- **DLMF 7.18.6**: `iⁿerfc(z) = ∑ₖ (−1)ᵏ zᵏ/(2ⁿ⁻ᵏ k! Γ(1 + ½n − ½k))`, `n ≥ −1`. -/
theorem dlmf_7_18_6 {n : ℤ} (hn : -1 ≤ n) (z : ℂ) :
    HasSum (fun k : ℕ => (ierfcCoeff n k : ℂ) * z ^ k) (ierfc n z) := by
  have h := hasSum_taylorSeries_of_entire (differentiable_ierfc hn) 0 z
  refine h.congr_fun fun k => ?_
  rw [iteratedDeriv_ierfc_zero hn, ierfcCoeff, ierfcZero, sub_zero, smul_eq_mul, smul_eq_mul]
  have hf : (k ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  rw [show 1 + (n : ℝ) / 2 - (k : ℝ) / 2 = 1 + (((n - k : ℤ)) : ℝ) / 2 by push_cast; ring]
  push_cast
  field_simp

/-! ### 7.18.9: Kummer functions -/

/-- `e^{z²} iⁿerfc(z)`. -/
noncomputable def ierfcExp (n : ℕ) (z : ℂ) : ℂ := cexp (z ^ 2) * ierfc n z

theorem hasDerivAt_ierfcExp (n : ℕ) (z : ℂ) :
    HasDerivAt (ierfcExp n) (-2 * ((n : ℂ) + 1) * ierfcExp (n + 1) z) z := by
  have hd := (hasDerivAt_pow 2 z).cexp.mul (dlmf_7_18_3 n z)
  have hr := ierfc_rec (n := (n : ℤ) + 1) (by omega) z
  rw [show (n : ℤ) + 1 - 1 = n by ring, show (n : ℤ) + 1 - 2 = (n : ℤ) - 1 by ring] at hr
  refine hd.congr_deriv ?_
  simp only [ierfcExp]
  push_cast at hr ⊢
  linear_combination 2 * cexp (z ^ 2) * hr

theorem iteratedDeriv_ierfcExp (k : ℕ) : ∀ n : ℕ, iteratedDeriv k (ierfcExp n) =
    fun z => (-2) ^ k * (((n + k) ! : ℂ) / n !) * ierfcExp (n + k) z := by
  induction k with
  | zero =>
    intro n; funext z
    have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    simp [hf]
  | succ k ih =>
    intro n
    have hd : deriv (ierfcExp n) = fun z => (-2 * ((n : ℂ) + 1)) * ierfcExp (n + 1) z :=
      funext fun z => (hasDerivAt_ierfcExp n z).deriv
    rw [iteratedDeriv_succ', hd, iteratedDeriv_eq_iterate, iterate_deriv_const_mul,
      ← iteratedDeriv_eq_iterate, ih (n + 1)]
    funext z
    rw [show n + 1 + k = n + (k + 1) by ring, Nat.factorial_succ n]
    have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    have h1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    push_cast
    field_simp
    ring

theorem ierfcExp_zero (m : ℕ) : ierfcExp m 0 = (ierfcZero m : ℂ) := by
  have h := ierfc_zero_eq (m + 1)
  rw [show ((m + 1 : ℕ) : ℤ) - 1 = m by push_cast; ring] at h
  simp [ierfcExp, h]

theorem differentiable_ierfcExp (n : ℕ) : Differentiable ℂ (ierfcExp n) :=
  fun z => (hasDerivAt_ierfcExp n z).differentiableAt

/-- `(n + 2m)! = n! 4ᵐ (n/2 + 1/2)ₘ (n/2 + 1)ₘ`. -/
theorem factorial_add_two_mul (n m : ℕ) :
    (((n + 2 * m) ! : ℕ) : ℂ) = n ! * 4 ^ m * (ascPochhammer ℂ m).eval ((n : ℂ) / 2 + 1 / 2) *
      (ascPochhammer ℂ m).eval ((n : ℂ) / 2 + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show n + 2 * (m + 1) = n + 2 * m + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    push_cast at ih ⊢
    rw [ih]
    ring

/-- `Γ(a + m) = Γ(a) (a)ₘ` for `ℜa > 0`. -/
theorem Gamma_add_nat_eq {a : ℂ} (ha : 0 < a.re) (m : ℕ) :
    Complex.Gamma (a + m) = Complex.Gamma a * (ascPochhammer ℂ m).eval a := by
  have hz : ∀ k : ℕ, a ≠ -k := fun k h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h := Complex.Gamma_add_nat_div_Gamma_eq (n := m) a hz
  rw [div_eq_iff (Complex.Gamma_ne_zero_of_re_pos ha)] at h
  rw [h]; ring

theorem ierfcZero_ofReal (j : ℕ) :
    ((ierfcZero j : ℝ) : ℂ) = 1 / (2 ^ j * Complex.Gamma (1 + (j : ℂ) / 2)) := by
  rw [ierfcZero]
  push_cast
  rw [← Complex.Gamma_ofReal]
  push_cast
  rfl

/-- The even Taylor coefficients of `e^{z²} iⁿerfc(z)`. -/
theorem ierfcExp_coeff_even (n m : ℕ) (z : ℂ) :
    ((2 * m) ! : ℂ)⁻¹ * z ^ (2 * m) * ((-2) ^ (2 * m) * (((n + 2 * m) ! : ℂ) / n !) *
      (ierfcZero (n + 2 * m : ℕ) : ℂ)) =
      1 / (2 ^ n * Complex.Gamma ((n : ℂ) / 2 + 1)) *
        ((ascPochhammer ℂ m).eval ((n : ℂ) / 2 + 1 / 2) / (ascPochhammer ℂ m).eval (1 / 2) *
          (z ^ 2) ^ m / m !) := by
  have hx : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
  have hre1 : 0 < ((n : ℂ) / 2 + 1).re := by simp; linarith
  have hre2 : 0 < ((n : ℂ) / 2 + 1 / 2).re := by simp; linarith
  have hG := Gamma_add_nat_eq hre1 m
  have hPa := ascPochhammer_eval_ne_zero_of_re_pos (n := m) hre2
  have hPb := ascPochhammer_eval_ne_zero_of_re_pos (n := m) hre1
  have hPh := ascPochhammer_eval_ne_zero_of_re_pos (a := 1 / 2) (n := m) (by norm_num)
  have hG0 := Complex.Gamma_ne_zero_of_re_pos hre1
  have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hm : (m ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have h2m := ascPochhammer_half_mul_factorial m
  rw [ierfcZero_ofReal, factorial_add_two_mul,
    show 1 + (((n + 2 * m : ℕ) : ℂ)) / 2 = (n : ℂ) / 2 + 1 + m by push_cast; ring, hG]
  have e2 : (((2 * m) ! : ℕ) : ℂ) = (ascPochhammer ℂ m).eval (1 / 2) * m ! * 4 ^ m := by
    rw [h2m]; field_simp
  have p1 : z ^ (2 * m) = (z ^ 2) ^ m := by ring
  have p2 : (-2 : ℂ) ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
  have p3 : (2 : ℂ) ^ (n + 2 * m) = 2 ^ n * 4 ^ m := by rw [pow_add, pow_mul]; norm_num
  rw [e2, p1, p2, p3]
  generalize (ascPochhammer ℂ m).eval ((n : ℂ) / 2 + 1 / 2) = Pa at hPa ⊢
  generalize (ascPochhammer ℂ m).eval ((n : ℂ) / 2 + 1) = Pb at hPb ⊢
  generalize (ascPochhammer ℂ m).eval (1 / 2) = Ph at hPh ⊢
  generalize Complex.Gamma ((n : ℂ) / 2 + 1) = G at hG0 ⊢
  field_simp

/-- The odd Taylor coefficients of `e^{z²} iⁿerfc(z)`. -/
theorem ierfcExp_coeff_odd (n m : ℕ) (z : ℂ) :
    ((2 * m + 1) ! : ℂ)⁻¹ * z ^ (2 * m + 1) * ((-2) ^ (2 * m + 1) *
      (((n + (2 * m + 1)) ! : ℂ) / n !) * (ierfcZero (n + (2 * m + 1) : ℕ) : ℂ)) =
      -(z / (2 ^ ((n : ℤ) - 1) * Complex.Gamma ((n : ℂ) / 2 + 1 / 2))) *
        ((ascPochhammer ℂ m).eval ((n : ℂ) / 2 + 1) / (ascPochhammer ℂ m).eval (3 / 2) *
          (z ^ 2) ^ m / m !) := by
  have hx : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
  have hre1 : 0 < ((n : ℂ) / 2 + 1).re := by simp; linarith
  have hre2 : 0 < ((n : ℂ) / 2 + 1 / 2).re := by simp; linarith
  have hG := Gamma_add_nat_eq hre2 (m + 1)
  have hPa := ascPochhammer_eval_ne_zero_of_re_pos (n := m) hre2
  have hPb := ascPochhammer_eval_ne_zero_of_re_pos (n := m) hre1
  have hP3 := ascPochhammer_eval_ne_zero_of_re_pos (a := 3 / 2) (n := m) (by norm_num)
  have hG0 := Complex.Gamma_ne_zero_of_re_pos hre2
  have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hm : (m ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have hs : ((n : ℂ) / 2 + 1 / 2 + m) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have h2m := ascPochhammer_three_halves_mul_factorial m
  have hfac : (((n + (2 * m + 1)) ! : ℕ) : ℂ) = ((n : ℂ) + 2 * m + 1) * ((n + 2 * m) ! : ℕ) := by
    rw [show n + (2 * m + 1) = n + 2 * m + 1 by ring, Nat.factorial_succ]; push_cast; ring
  rw [ierfcZero_ofReal, hfac, factorial_add_two_mul,
    show 1 + (((n + (2 * m + 1) : ℕ) : ℂ)) / 2 = (n : ℂ) / 2 + 1 / 2 + ((m + 1 : ℕ) : ℂ) by
      push_cast; ring, hG, ascPochhammer_succ_eval]
  have e2 : (((2 * m + 1) ! : ℕ) : ℂ) = (ascPochhammer ℂ m).eval (3 / 2) * m ! * 4 ^ m := by
    rw [h2m]; field_simp
  rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_one]
  have p1 : z ^ (2 * m + 1) = (z ^ 2) ^ m * z := by ring
  have p2 : (-2 : ℂ) ^ (2 * m + 1) = 4 ^ m * (-2) := by rw [pow_succ, pow_mul]; norm_num
  have p3 : (2 : ℂ) ^ (n + (2 * m + 1)) = 2 ^ n * 4 ^ m * 2 := by
    rw [pow_add, pow_succ, pow_mul]; norm_num; ring
  rw [e2, p1, p2, p3, show (n : ℂ) + 2 * m + 1 = 2 * ((n : ℂ) / 2 + 1 / 2 + m) by ring]
  generalize (ascPochhammer ℂ m).eval ((n : ℂ) / 2 + 1 / 2) = Pa at hPa ⊢
  generalize (ascPochhammer ℂ m).eval ((n : ℂ) / 2 + 1) = Pb at hPb ⊢
  generalize (ascPochhammer ℂ m).eval (3 / 2) = P3 at hP3 ⊢
  generalize Complex.Gamma ((n : ℂ) / 2 + 1 / 2) = G at hG0 ⊢
  generalize (n : ℂ) / 2 + 1 / 2 + m = c at hs ⊢
  field_simp

/-- **DLMF 7.18.9**:
`iⁿerfc(z) = e^{−z²} (M(½n + ½, ½, z²)/(2ⁿ Γ(½n + 1)) − z M(½n + 1, 3/2, z²)/(2ⁿ⁻¹ Γ(½n + ½)))`,
`n = 0, 1, 2, …`. -/
theorem dlmf_7_18_9 (n : ℕ) (z : ℂ) :
    ierfc n z = cexp (-z ^ 2) *
      (1 / (2 ^ n * Complex.Gamma ((n : ℂ) / 2 + 1)) *
          kummerM ((n : ℂ) / 2 + 1 / 2) (1 / 2) (z ^ 2) -
        z / (2 ^ ((n : ℤ) - 1) * Complex.Gamma ((n : ℂ) / 2 + 1 / 2)) *
          kummerM ((n : ℂ) / 2 + 1) (3 / 2) (z ^ 2)) := by
  set T : ℕ → ℂ := fun k => (k ! : ℂ)⁻¹ • (z - 0) ^ k • iteratedDeriv k (ierfcExp n) 0 with hT
  have h := hasSum_taylorSeries_of_entire (differentiable_ierfcExp n) 0 z
  have hTk : ∀ k, T k = (k ! : ℂ)⁻¹ * z ^ k * ((-2) ^ k * (((n + k) ! : ℂ) / n !) *
      (ierfcZero (n + k : ℕ) : ℂ)) := by
    intro k
    simp only [hT, iteratedDeriv_ierfcExp, ierfcExp_zero, sub_zero, smul_eq_mul]
    ring
  have hs := h.summable
  have he : Summable fun k => T (2 * k) :=
    hs.comp_injective (mul_right_injective₀ (two_ne_zero : (2 : ℕ) ≠ 0))
  have ho : Summable fun k => T (2 * k + 1) :=
    hs.comp_injective fun a b hab => by
      have : 2 * a + 1 = 2 * b + 1 := hab
      omega
  have hsum := tsum_even_add_odd he ho
  rw [h.tsum_eq] at hsum
  have h1 : ∑' k, T (2 * k) = 1 / (2 ^ n * Complex.Gamma ((n : ℂ) / 2 + 1)) *
      kummerM ((n : ℂ) / 2 + 1 / 2) (1 / 2) (z ^ 2) := by
    rw [kummerM, ← tsum_mul_left]
    exact tsum_congr fun m => by rw [hTk, ierfcExp_coeff_even]
  have h2 : ∑' k, T (2 * k + 1) =
      -(z / (2 ^ ((n : ℤ) - 1) * Complex.Gamma ((n : ℂ) / 2 + 1 / 2))) *
        kummerM ((n : ℂ) / 2 + 1) (3 / 2) (z ^ 2) := by
    rw [kummerM, ← tsum_mul_left]
    exact tsum_congr fun m => by rw [hTk, ierfcExp_coeff_odd]
  rw [h1, h2] at hsum
  have hE : ierfc n z = cexp (-z ^ 2) * ierfcExp n z := by
    rw [ierfcExp, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  rw [hE, ← hsum]
  ring

/-- **DLMF 7.18.9** at `n = −1` (with `1/Γ(0) = 0`). -/
theorem dlmf_7_18_9_neg_one (z : ℂ) :
    ierfc (-1) z = cexp (-z ^ 2) *
      (1 / (2 ^ (-1 : ℤ) * Complex.Gamma ((-1 : ℂ) / 2 + 1)) *
          kummerM ((-1 : ℂ) / 2 + 1 / 2) (1 / 2) (z ^ 2) -
        z / (2 ^ ((-1 : ℤ) - 1) * Complex.Gamma ((-1 : ℂ) / 2 + 1 / 2)) *
          kummerM ((-1 : ℂ) / 2 + 1) (3 / 2) (z ^ 2)) := by
  have hM : kummerM 0 (1 / 2) (z ^ 2) = 1 := by
    rw [kummerM, tsum_eq_single 0 fun s hs => by simp [hs]]
    simp
  have hG : Complex.Gamma (1 / 2) = √π := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
      Real.Gamma_one_half_eq]
  rw [show (-1 : ℂ) / 2 + 1 / 2 = 0 by ring, show (-1 : ℂ) / 2 + 1 = 1 / 2 by ring, hM,
    Complex.Gamma_zero, hG, dlmf_7_18_1_neg]
  simp only [mul_zero, div_zero, zero_mul, sub_zero, zpow_neg, zpow_one]
  ring

/-! ### 7.18.14: the asymptotic expansion -/

/-- `(−1)ᵐ (2m + k)!/(k! m! 2^{k+1+2m})`: the coefficients of 7.18.14 without `2/√π`. -/
noncomputable def ierfcAC (k m : ℕ) : ℝ :=
  (-1) ^ m * (2 * m + k) ! / (k ! * m ! * 2 ^ (k + 1 + 2 * m))

theorem ierfcAC_zero_succ (k : ℕ) : ierfcAC (k + 1) 0 = ierfcAC k 0 / 2 := by
  simp only [ierfcAC, pow_zero, one_mul, mul_zero, zero_add, add_zero, Nat.factorial_zero,
    Nat.cast_one, mul_one]
  rw [pow_succ]
  have : ((k + 1) ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have : (k ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp

theorem ierfcAC_rec (k j : ℕ) :
    ((k : ℝ) + 2) * ierfcAC (k + 2) j = ierfcAC k (j + 1) / 2 - ierfcAC (k + 1) (j + 1) := by
  simp only [ierfcAC]
  rw [show 2 * (j + 1) + k = 2 * j + (k + 2) by ring,
    show 2 * (j + 1) + (k + 1) = 2 * j + (k + 2) + 1 by ring, Nat.factorial_succ (2 * j + (k + 2)),
    show k + 2 = k + 1 + 1 by ring, Nat.factorial_succ (k + 1), Nat.factorial_succ k,
    Nat.factorial_succ j, show k + 1 + 1 + 1 + 2 * j = k + 1 + 2 * (j + 1) by ring,
    show k + 1 + 1 + 2 * (j + 1) = k + 1 + 2 * (j + 1) + 1 by ring,
    pow_succ (2 : ℝ) (k + 1 + 2 * (j + 1)),
    pow_succ (-1 : ℝ) j]
  push_cast
  field_simp
  ring

theorem ierfcAC_one (j : ℕ) : ierfcAC 1 j = -ierfcAC 0 (j + 1) := by
  simp only [ierfcAC]
  rw [show 2 * (j + 1) + 0 = 2 * j + 1 + 1 by ring, show 2 * j + 1 = 2 * j + 1 by rfl,
    Nat.factorial_succ (2 * j + 1), Nat.factorial_succ j,
    show 0 + 1 + 2 * (j + 1) = 1 + 1 + 2 * j + 1 by ring, pow_succ (2 : ℝ) (1 + 1 + 2 * j),
    pow_succ (-1 : ℝ) j]
  push_cast
  field_simp
  ring

/-- `∑_{m<N} ierfcAC k m / z^{k+1+2m}`. -/
noncomputable def ierfcAS (k N : ℕ) (z : ℂ) : ℂ :=
  ∑ m ∈ Finset.range N, (ierfcAC k m : ℂ) / z ^ (k + 1 + 2 * m)

theorem ierfcAS_one (N : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ierfcAS 1 N z = -z * ierfcAS 0 (N + 1) z + 1 / 2 := by
  rw [ierfcAS, ierfcAS, Finset.sum_range_succ', mul_add, Finset.mul_sum]
  have h0 : -z * ((ierfcAC 0 0 : ℂ) / z ^ (0 + 1 + 2 * 0)) = -1 / 2 := by
    simp [ierfcAC]; field_simp
  rw [h0, add_assoc, show (-1 / 2 + 1 / 2 : ℂ) = 0 by norm_num, add_zero]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ierfcAC_one]
  push_cast
  rw [show 0 + 1 + 2 * (m + 1) = (1 + 1 + 2 * m) + 1 by ring, pow_succ]
  field_simp

theorem ierfcAS_rec (k N : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ((k : ℂ) + 2) * ierfcAS (k + 2) N z =
      -z * ierfcAS (k + 1) (N + 1) z + 1 / 2 * ierfcAS k (N + 1) z := by
  rw [ierfcAS, ierfcAS, ierfcAS, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.mul_sum, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  have h0 : -z * ((ierfcAC (k + 1) 0 : ℂ) / z ^ (k + 1 + 1 + 2 * 0)) +
      1 / 2 * ((ierfcAC k 0 : ℂ) / z ^ (k + 1 + 2 * 0)) = 0 := by
    rw [ierfcAC_zero_succ, show k + 1 + 1 + 2 * 0 = (k + 1 + 2 * 0) + 1 by ring, pow_succ]
    push_cast
    field_simp
    ring
  rw [show ∀ a b c d : ℂ, a + b + (c + d) = (a + c) + (b + d) by intro a b c d; ring, h0,
    add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hr := ierfcAC_rec k m
  have hr' : ((k : ℂ) + 2) * (ierfcAC (k + 2) m : ℂ) =
      (ierfcAC k (m + 1) : ℂ) / 2 - (ierfcAC (k + 1) (m + 1) : ℂ) := by exact_mod_cast hr
  rw [show k + 1 + 1 + 2 * (m + 1) = (k + 2 + 1 + 2 * m) + 1 by ring,
    show k + 1 + 2 * (m + 1) = k + 2 + 1 + 2 * m by ring, pow_succ]
  have e1 : -z * ((ierfcAC (k + 1) (m + 1) : ℂ) / (z ^ (k + 2 + 1 + 2 * m) * z)) =
      -(ierfcAC (k + 1) (m + 1) : ℂ) / z ^ (k + 2 + 1 + 2 * m) := by field_simp
  rw [e1]
  linear_combination (z ^ (k + 2 + 1 + 2 * m))⁻¹ * hr'

/-- The asymptotic sum in the form `(2/√π) e^{−z²} ∑ ierfcAC n m / z^{n+1+2m}`. -/
noncomputable def ierfcAA (n N : ℕ) (z : ℂ) : ℂ :=
  2 / ((√π : ℝ) : ℂ) * cexp (-z ^ 2) * ierfcAS n N z

theorem erfcAsymp_eq_ierfcAA (N : ℕ) (z : ℂ) : erfcAsymp N z = ierfcAA 0 N z := by
  rw [erfcAsymp, ierfcAA, ierfcAS, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h := ascPochhammer_half_mul_factorial m
  have hm : (m ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have hP : (ascPochhammer ℂ m).eval (1 / 2) = ((2 * m) ! : ℕ) / (4 ^ m * m !) := by
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ (by norm_num)) hm), mul_comm (4 ^ m : ℂ),
      ← mul_assoc, h]; field_simp
  rw [hP, ierfcAC]
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  push_cast
  rw [show 0 + 1 + 2 * m = 2 * m + 1 by ring, show (2 : ℂ) ^ (2 * m + 1) = 4 ^ m * 2 by
    rw [pow_succ, pow_mul]; norm_num]
  simp only [add_zero, Nat.factorial_zero, Nat.cast_one]
  field_simp

/-- The general form of 7.18.14 with an explicit constant. -/
theorem ierfc_asymp_bound (n N : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) :
    ∃ C : ℝ, ∀ z : ℂ, z ≠ 0 → |arg z| ≤ 3 * π / 4 - δ →
      ‖ierfc n z - ierfcAA n N z‖ ≤ C * (‖cexp (-z ^ 2)‖ / ‖z‖ ^ (n + 1 + 2 * N)) := by
  suffices h : ∀ n : ℕ, (∀ N : ℕ, ∃ C : ℝ, ∀ z : ℂ, z ≠ 0 → |arg z| ≤ 3 * π / 4 - δ →
      ‖ierfc n z - ierfcAA n N z‖ ≤ C * (‖cexp (-z ^ 2)‖ / ‖z‖ ^ (n + 1 + 2 * N))) ∧
      (∀ N : ℕ, ∃ C : ℝ, ∀ z : ℂ, z ≠ 0 → |arg z| ≤ 3 * π / 4 - δ →
      ‖ierfc ((n + 1 : ℕ) : ℤ) z - ierfcAA (n + 1) N z‖ ≤
        C * (‖cexp (-z ^ 2)‖ / ‖z‖ ^ (n + 1 + 1 + 2 * N))) from (h n).1 N
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  intro n
  induction n with
  | zero =>
    have h0 : ∀ N : ℕ, ∃ C : ℝ, ∀ z : ℂ, z ≠ 0 → |arg z| ≤ 3 * π / 4 - δ →
        ‖ierfc ((0 : ℕ) : ℤ) z - ierfcAA 0 N z‖ ≤
          C * (‖cexp (-z ^ 2)‖ / ‖z‖ ^ (0 + 1 + 2 * N)) := by
      intro N
      obtain ⟨C, hC⟩ := dlmf_7_12_1 N hδ hδ'
      refine ⟨C, fun z hz harg => ?_⟩
      rw [show ((0 : ℕ) : ℤ) = 0 by rfl, dlmf_7_18_1_zero, ← erfcAsymp_eq_ierfcAA,
        show 0 + 1 + 2 * N = 2 * N + 1 by ring]
      exact (hC z hz harg).1
    refine ⟨h0, fun N => ?_⟩
    obtain ⟨C, hC⟩ := h0 (N + 1)
    refine ⟨C, fun z hz harg => ?_⟩
    have hr := ierfc_rec (n := 1) le_rfl z
    norm_num at hr
    have hA : ierfcAA 1 N z = -z * ierfcAA 0 (N + 1) z + 1 / 2 * ierfc (-1) z := by
      rw [ierfcAA, ierfcAA, ierfcAS_one N hz, dlmf_7_18_1_neg]; ring
    have he : ierfc ((0 + 1 : ℕ) : ℤ) z - ierfcAA (0 + 1) N z =
        -z * (ierfc ((0 : ℕ) : ℤ) z - ierfcAA 0 (N + 1) z) := by
      rw [show ((0 + 1 : ℕ) : ℤ) = 1 by rfl, show 0 + 1 = 1 by rfl, hr, hA]
      simp only [Nat.cast_zero]; ring
    rw [he, norm_mul, norm_neg]
    have hb := hC z hz harg
    have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz
    calc ‖z‖ * ‖ierfc ((0 : ℕ) : ℤ) z - ierfcAA 0 (N + 1) z‖ ≤
        ‖z‖ * (C * (‖cexp (-z ^ 2)‖ / ‖z‖ ^ (0 + 1 + 2 * (N + 1)))) := by gcongr
      _ = C * (‖cexp (-z ^ 2)‖ / ‖z‖ ^ (0 + 1 + 1 + 2 * N)) := by
        rw [show 0 + 1 + 2 * (N + 1) = (0 + 1 + 1 + 2 * N) + 1 by ring, pow_succ]
        field_simp
        ring
  | succ n ih =>
    refine ⟨ih.2, fun N => ?_⟩
    obtain ⟨C1, hC1⟩ := ih.2 (N + 1)
    obtain ⟨C0, hC0⟩ := ih.1 (N + 1)
    refine ⟨(C1 + C0 / 2) / ((n : ℝ) + 2), fun z hz harg => ?_⟩
    have hr := ierfc_rec (n := (n : ℤ) + 2) (by omega) z
    rw [show (n : ℤ) + 2 - 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      show (n : ℤ) + 2 - 2 = n by ring] at hr
    have hA := ierfcAS_rec n (N + 1 - 1 + 0) hz
    simp only [Nat.add_sub_cancel, add_zero] at hA
    have hn2 : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    have he : ierfc ((n + 1 + 1 : ℕ) : ℤ) z - ierfcAA (n + 1 + 1) N z =
        (-z * (ierfc ((n + 1 : ℕ) : ℤ) z - ierfcAA (n + 1) (N + 1) z) +
          1 / 2 * (ierfc (n : ℕ) z - ierfcAA n (N + 1) z)) / ((n : ℂ) + 2) := by
      rw [eq_div_iff hn2, show ((n + 1 + 1 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring]
      simp only [ierfcAA]
      rw [show ((((n : ℤ) + 2 : ℤ)) : ℂ) = (n : ℂ) + 2 by push_cast; ring] at hr
      linear_combination hr - 2 / ((√π : ℝ) : ℂ) * cexp (-z ^ 2) * hA
    have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hn2' : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hnorm : ‖((n : ℂ) + 2)‖ = (n : ℝ) + 2 := by
      rw [show ((n : ℂ) + 2) = (((n : ℝ) + 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hn2']
    rw [he, norm_div, hnorm, div_le_iff₀ hn2']
    have hb1 := hC1 z hz harg
    have hb0 := hC0 z hz harg
    set E := ‖cexp (-z ^ 2)‖
    calc ‖-z * (ierfc ((n + 1 : ℕ) : ℤ) z - ierfcAA (n + 1) (N + 1) z) +
          1 / 2 * (ierfc (n : ℕ) z - ierfcAA n (N + 1) z)‖ ≤
        ‖z‖ * (C1 * (E / ‖z‖ ^ (n + 1 + 1 + 2 * (N + 1)))) +
          1 / 2 * (C0 * (E / ‖z‖ ^ (n + 1 + 2 * (N + 1)))) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_neg, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
          gcongr
      _ = (C1 + C0 / 2) / ((n : ℝ) + 2) * (E / ‖z‖ ^ (n + 1 + 1 + 1 + 2 * N)) *
          ((n : ℝ) + 2) := by
          rw [show n + 1 + 1 + 2 * (N + 1) = (n + 1 + 1 + 1 + 2 * N) + 1 by ring,
            show n + 1 + 2 * (N + 1) = n + 1 + 1 + 1 + 2 * N by ring, pow_succ]
          field_simp

/-- The sum of 7.18.14:
`(2/√π) (e^{−z²}/(2z)^{n+1}) ∑_{m<N} (−1)ᵐ (2m + n)!/(n! m! (2z)^{2m})`. -/
noncomputable def ierfcAsymp (n N : ℕ) (z : ℂ) : ℂ :=
  2 / ((√π : ℝ) : ℂ) * (cexp (-z ^ 2) / (2 * z) ^ (n + 1)) *
    ∑ m ∈ Finset.range N, (-1 : ℂ) ^ m * ((2 * m + n) ! : ℂ) / (n ! * m ! * (2 * z) ^ (2 * m))

theorem ierfcAsymp_eq (n N : ℕ) (z : ℂ) : ierfcAsymp n N z = ierfcAA n N z := by
  rw [ierfcAsymp, ierfcAA, ierfcAS, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ierfcAC]
  have hn : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hm : (m ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  push_cast
  rw [mul_pow, mul_pow, show n + 1 + 2 * m = (n + 1) + 2 * m by rfl, pow_add, pow_add]
  rcases eq_or_ne z 0 with rfl | hz
  · rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp
    · simp [zero_pow (by omega : 2 * m ≠ 0)]
  · field_simp
    ring

/-- **DLMF 7.18.14**: as `z → ∞` in `|ph z| ≤ 3π/4 − δ`,
`iⁿerfc(z) ∼ (2/√π) (e^{−z²}/(2z)^{n+1}) ∑_{m=0}^∞ (−1)ᵐ (2m + n)!/(n! m! (2z)^{2m})`: the error
after `N` terms is `O(e^{−z²} z^{−n−1−2N})` (bound valid for all `z ≠ 0` in the sector). -/
theorem dlmf_7_18_14 (n N : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) :
    ∃ C : ℝ, ∀ z : ℂ, z ≠ 0 → |arg z| ≤ 3 * π / 4 - δ →
      ‖ierfc n z - ierfcAsymp n N z‖ ≤ C * (‖cexp (-z ^ 2)‖ / ‖z‖ ^ (n + 1 + 2 * N)) := by
  obtain ⟨C, hC⟩ := ierfc_asymp_bound n N hδ hδ'
  exact ⟨C, fun z hz harg => by rw [ierfcAsymp_eq]; exact hC z hz harg⟩

end Azurite.DLMF
