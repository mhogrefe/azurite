/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section6Principal
public import Azurite.Texts.DLMF.Chapter10.Section31

@[expose] public section

/-!
# DLMF §9.13(i): the generalized Airy functions `A_n`, `B_n` (9.13.1–9.13.8)

`p = 1/(n + 2)` (`genAiryP n`). With `Φ_a(u) = ∑ uᵏ/(k!Γ(a + k + 1))` (`genAiryPhi`), `Φ_a′ = Φ_{a+1}` and
`uΦ_{a+2} + (a + 1)Φ_{a+1} = Φ_a`, the entire functions `F(z) = Φ_{−p}(p²z^{n+2})`, `G(z) = zΦ_p(p²z^{n+2})` solve
`w″ = zⁿw` (9.13.1). Swanson and Headley's functions, defined by DLMF for `z > 0` through `K_p`, `I_{±p}` (9.13.4) and
continued, are
`A_n = p(p^{−p}F − p^pG)`, `B_n = p^{1/2}(p^{−p}F + p^pG)` (`genAiryA`, `genAiryB`). Identities with Bessel
functions are stated on the logarithmic surface (`z = eʷ`, `ln ζ = genAiryLogZeta n w`, theorems `…_L`: all phases) and with
principal values for `−2pπ < ph z ≤ 2pπ`. `n = 1` gives `Ai`, `Bi` (`genAiry_one`). Everything here also holds for
`n = 0`.
-/

open Complex Filter Topology
open scoped Real Nat

namespace Azurite.DLMF

/-! ### `Φ_a` -/

/-- `Φ_a(u) = ∑ uᵏ/(k!Γ(a + k + 1))`. -/
noncomputable def genAiryPhi (a u : ℂ) : ℂ := pseries (besselIC a) u

theorem pshift_besselIC (a : ℂ) : pshift (besselIC a) = besselIC (a + 1) := by
  funext k
  have hk : ((k ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos k).ne'
  have hk1 : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
  rw [pshift, besselIC_eq, besselIC_eq, Nat.factorial_succ,
    show a + ((k + 1 : ℕ) : ℂ) + 1 = a + 1 + k + 1 by push_cast; ring]
  push_cast
  rw [mul_one_div, mul_assoc, div_mul_eq_div_div, div_self hk1]

theorem hasDerivAt_genAiryPhi (a u : ℂ) : HasDerivAt (genAiryPhi a) (genAiryPhi (a + 1) u) u := by
  have h := (besselIC_entire a).hasDerivAt u
  rwa [pshift_besselIC] at h

/-- `uΦ_{a+2}(u) + (a + 1)Φ_{a+1}(u) = Φ_a(u)`. -/
theorem genAiryPhi_rec (a u : ℂ) : u * genAiryPhi (a + 2) u + (a + 1) * genAiryPhi (a + 1) u = genAiryPhi a u := by
  have h1 := hasSum_mul_pseries_pshift (besselIC_entire (a + 1)) u
  have h2 := ((besselIC_entire (a + 1)).summable u).hasSum.mul_left (a + 1)
  have h3 := (h1.add h2).tsum_eq
  rw [pshift_besselIC, show a + 1 + 1 = a + 2 by ring] at h3
  refine h3.symm.trans (tsum_congr fun k => ?_)
  have hG := inv_Gamma_eq_mul_inv_Gamma_add_one (a + k + 1)
  rw [besselIC_eq, besselIC_eq, show a + 1 + k + 1 = a + k + 1 + 1 by ring, one_div, one_div, mul_inv, mul_inv, hG]
  ring

theorem genAiryPhi_zero (a : ℂ) : genAiryPhi a 0 = 1 / Gamma (a + 1) := by
  rw [genAiryPhi, pseries_zero, besselIC_eq]; simp

theorem besselIL_eq_genAiryPhi (a w : ℂ) :
    besselIL a w = cexp (a * (w - Real.log 2)) * genAiryPhi a (cexp w ^ 2 / 4) := by
  rw [besselIL, genAiryPhi, pseries_besselIC]
  change _ * pseries (besselC a) _ = _
  congr 2; rw [mul_pow, I_sq]; ring

theorem besselJL_eq_genAiryPhi (a w : ℂ) :
    besselJL a w = cexp (a * (w - Real.log 2)) * genAiryPhi a (-(cexp w ^ 2 / 4)) := by
  rw [besselJL, genAiryPhi, pseries_besselIC]
  change _ * pseries (besselC a) _ = _
  congr 2; ring

/-! ### `p`, `ζ` -/

/-- **DLMF 9.13.3**: `p = 1/(n + 2)`. -/
noncomputable def genAiryP (n : ℕ) : ℝ := 1 / (n + 2)

theorem genAiryP_pos (n : ℕ) : 0 < genAiryP n := by unfold genAiryP; positivity

theorem genAiryP_le (n : ℕ) : genAiryP n ≤ 1 / 2 := by
  unfold genAiryP
  exact one_div_le_one_div_of_le two_pos (by linarith [n.cast_nonneg (α := ℝ)])

theorem genAiryP_ne (n : ℕ) : (genAiryP n : ℂ) ≠ 0 := ofReal_ne_zero.2 (genAiryP_pos n).ne'

theorem genAiryP_mul (n : ℕ) : (genAiryP n : ℂ) * (n + 2) = 1 := by
  have h : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast (by positivity : (n + 2 : ℕ) ≠ 0)
  rw [genAiryP]; push_cast; field_simp

theorem genAiryP_ne_int (n : ℕ) (k : ℤ) : (genAiryP n : ℂ) ≠ k := fun h => by
  have h1 : genAiryP n = k := by exact_mod_cast h
  have h2 := genAiryP_pos n
  have h3 := genAiryP_le n
  rw [h1] at h2 h3
  have h4 : (0 : ℤ) < k := by exact_mod_cast h2
  have h5 : (1 : ℝ) ≤ k := by exact_mod_cast h4
  linarith

theorem sin_genAiryP_pos (n : ℕ) : 0 < Real.sin (genAiryP n * π) := by
  have h1 := genAiryP_pos n
  have h2 := genAiryP_le n
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

theorem sin_genAiryP_ne (n : ℕ) : sin (genAiryP n * π : ℂ) ≠ 0 := by
  rw [← ofReal_mul, ← ofReal_sin]; exact ofReal_ne_zero.2 (sin_genAiryP_pos n).ne'

/-- `ln ζ = ln z/(2p) + ln 2p` for `ζ = 2pz^{1/(2p)}` (9.13.3), continued: `w = ln z`. -/
noncomputable def genAiryLogZeta (n : ℕ) (w : ℂ) : ℂ := (n + 2) / 2 * w + Real.log (2 * genAiryP n)

theorem cexp_genAiryLogZeta (n : ℕ) (w : ℂ) : cexp (genAiryLogZeta n w) = 2 * genAiryP n * cexp ((n + 2) / 2 * w) := by
  have := genAiryP_pos n
  rw [genAiryLogZeta, Complex.exp_add, ← ofReal_exp, Real.exp_log (by positivity)]; push_cast; ring

theorem genAiryLogZeta_sq (n : ℕ) (w : ℂ) : cexp (genAiryLogZeta n w) ^ 2 / 4 = genAiryP n ^ 2 * cexp w ^ (n + 2) := by
  rw [cexp_genAiryLogZeta, mul_pow, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul,
    show ((2 : ℕ) : ℂ) * ((n + 2) / 2 * w) = ((n + 2 : ℕ) : ℂ) * w by push_cast; ring]
  ring

theorem cexp_genAiryP_mul (n : ℕ) (w : ℂ) :
    cexp (genAiryP n * (genAiryLogZeta n w - Real.log 2)) = cexp (w / 2) * (genAiryP n : ℂ) ^ (genAiryP n : ℂ) ∧
    cexp (-(genAiryP n : ℂ) * (genAiryLogZeta n w - Real.log 2)) = cexp (-(w / 2)) * (genAiryP n : ℂ) ^ (-(genAiryP n : ℂ)) := by
  have hp := genAiryP_pos n
  have h := genAiryP_mul n
  have e : genAiryLogZeta n w - Real.log 2 = (n + 2) / 2 * w + Real.log (genAiryP n) := by
    rw [genAiryLogZeta, Real.log_mul two_ne_zero hp.ne']; push_cast; ring
  rw [e, cpow_def_of_ne_zero (genAiryP_ne n), cpow_def_of_ne_zero (genAiryP_ne n), ← ofReal_log hp.le,
    ← Complex.exp_add, ← Complex.exp_add]
  constructor <;> congr 1
  · linear_combination (w / 2) * h
  · linear_combination (-(w / 2)) * h

/-! ### The fundamental solutions -/

noncomputable def genAiryF (n : ℕ) (z : ℂ) : ℂ := genAiryPhi (-genAiryP n) (genAiryP n ^ 2 * z ^ (n + 2))
noncomputable def genAiryG (n : ℕ) (z : ℂ) : ℂ := z * genAiryPhi (genAiryP n) (genAiryP n ^ 2 * z ^ (n + 2))
noncomputable def genAiryFD (n : ℕ) (z : ℂ) : ℂ :=
  genAiryP n * z ^ (n + 1) * genAiryPhi (-genAiryP n + 1) (genAiryP n ^ 2 * z ^ (n + 2))
noncomputable def genAiryGD (n : ℕ) (z : ℂ) : ℂ :=
  genAiryPhi (genAiryP n) (genAiryP n ^ 2 * z ^ (n + 2)) +
    genAiryP n * z ^ (n + 2) * genAiryPhi (genAiryP n + 1) (genAiryP n ^ 2 * z ^ (n + 2))

theorem hasDerivAt_genArg (n : ℕ) (z : ℂ) :
    HasDerivAt (fun z : ℂ => (genAiryP n : ℂ) ^ 2 * z ^ (n + 2)) (genAiryP n * z ^ (n + 1)) z := by
  refine ((hasDerivAt_pow (n + 2) z).const_mul ((genAiryP n : ℂ) ^ 2)).congr_deriv ?_
  rw [show n + 2 - 1 = n + 1 by omega]; push_cast
  linear_combination (genAiryP n * z ^ (n + 1)) * genAiryP_mul n

theorem hasDerivAt_genAiryPhi_arg (n : ℕ) (a z : ℂ) :
    HasDerivAt (fun z : ℂ => genAiryPhi a ((genAiryP n : ℂ) ^ 2 * z ^ (n + 2)))
      (genAiryPhi (a + 1) ((genAiryP n : ℂ) ^ 2 * z ^ (n + 2)) * (genAiryP n * z ^ (n + 1))) z :=
  (hasDerivAt_genAiryPhi a _).comp z (hasDerivAt_genArg n z)

theorem hasDerivAt_genAiryF (n : ℕ) (z : ℂ) : HasDerivAt (genAiryF n) (genAiryFD n z) z :=
  (hasDerivAt_genAiryPhi_arg n (-genAiryP n) z).congr_deriv (by rw [genAiryFD]; ring)

theorem hasDerivAt_genAiryG (n : ℕ) (z : ℂ) : HasDerivAt (genAiryG n) (genAiryGD n z) z :=
  ((hasDerivAt_id' z).mul (hasDerivAt_genAiryPhi_arg n (genAiryP n) z)).congr_deriv (by rw [genAiryGD]; ring)

theorem hasDerivAt_genAiryFD (n : ℕ) (z : ℂ) : HasDerivAt (genAiryFD n) (z ^ n * genAiryF n z) z := by
  have h1 : HasDerivAt (fun z : ℂ => (genAiryP n : ℂ) * z ^ (n + 1)) (genAiryP n * ((n + 1 : ℕ) * z ^ n)) z := by
    simpa using (hasDerivAt_pow (n + 1) z).const_mul (genAiryP n : ℂ)
  refine (h1.mul (hasDerivAt_genAiryPhi_arg n (-genAiryP n + 1) z)).congr_deriv ?_
  have hr := genAiryPhi_rec (-(genAiryP n : ℂ)) (genAiryP n ^ 2 * z ^ (n + 2))
  have hp := genAiryP_mul n
  rw [genAiryF, ← hr, show -(genAiryP n : ℂ) + 1 + 1 = -genAiryP n + 2 by ring]
  push_cast
  linear_combination (z ^ n * genAiryPhi (-genAiryP n + 1) (genAiryP n ^ 2 * z ^ (n + 2))) * hp

theorem hasDerivAt_genAiryGD (n : ℕ) (z : ℂ) : HasDerivAt (genAiryGD n) (z ^ n * genAiryG n z) z := by
  have h1 : HasDerivAt (fun z : ℂ => (genAiryP n : ℂ) * z ^ (n + 2)) (genAiryP n * ((n + 2 : ℕ) * z ^ (n + 1))) z := by
    simpa using (hasDerivAt_pow (n + 2) z).const_mul (genAiryP n : ℂ)
  refine ((hasDerivAt_genAiryPhi_arg n (genAiryP n) z).add
    (h1.mul (hasDerivAt_genAiryPhi_arg n (genAiryP n + 1) z))).congr_deriv ?_
  have hr := genAiryPhi_rec (genAiryP n : ℂ) (genAiryP n ^ 2 * z ^ (n + 2))
  have hp := genAiryP_mul n
  rw [genAiryG, ← hr, show (genAiryP n : ℂ) + 1 + 1 = genAiryP n + 2 by ring]
  push_cast
  linear_combination (z ^ (n + 1) * genAiryPhi (genAiryP n + 1) (genAiryP n ^ 2 * z ^ (n + 2))) * hp

theorem genAiry_at_zero (n : ℕ) : genAiryF n 0 = 1 / Gamma (1 - genAiryP n) ∧ genAiryFD n 0 = 0 ∧
    genAiryG n 0 = 0 ∧ genAiryGD n 0 = 1 / Gamma (1 + genAiryP n) := by
  refine ⟨?_, by simp [genAiryFD], by simp [genAiryG], ?_⟩
  · rw [genAiryF, zero_pow (by omega), mul_zero, genAiryPhi_zero]; ring_nf
  · rw [genAiryGD, zero_pow (by omega), mul_zero, genAiryPhi_zero, mul_zero, zero_mul, add_zero, add_comm]

/-! ### `A_n`, `B_n` -/

/-- Swanson and Headley's `A_n(z)`; 9.13.4 is `dlmf_9_13_4`. -/
noncomputable def genAiryA (n : ℕ) (z : ℂ) : ℂ :=
  genAiryP n * ((genAiryP n : ℂ) ^ (-(genAiryP n : ℂ)) * genAiryF n z - (genAiryP n : ℂ) ^ (genAiryP n : ℂ) * genAiryG n z)

/-- Swanson and Headley's `B_n(z)`. -/
noncomputable def genAiryB (n : ℕ) (z : ℂ) : ℂ := (genAiryP n : ℂ) ^ (1 / 2 : ℂ) *
  ((genAiryP n : ℂ) ^ (-(genAiryP n : ℂ)) * genAiryF n z + (genAiryP n : ℂ) ^ (genAiryP n : ℂ) * genAiryG n z)

noncomputable def genAiryAD (n : ℕ) (z : ℂ) : ℂ :=
  genAiryP n * ((genAiryP n : ℂ) ^ (-(genAiryP n : ℂ)) * genAiryFD n z - (genAiryP n : ℂ) ^ (genAiryP n : ℂ) * genAiryGD n z)

noncomputable def genAiryBD (n : ℕ) (z : ℂ) : ℂ := (genAiryP n : ℂ) ^ (1 / 2 : ℂ) *
  ((genAiryP n : ℂ) ^ (-(genAiryP n : ℂ)) * genAiryFD n z + (genAiryP n : ℂ) ^ (genAiryP n : ℂ) * genAiryGD n z)

theorem hasDerivAt_genAiryA (n : ℕ) (z : ℂ) :
    HasDerivAt (genAiryA n) (genAiryAD n z) z ∧ HasDerivAt (genAiryAD n) (z ^ n * genAiryA n z) z := by
  refine ⟨(((hasDerivAt_genAiryF n z).const_mul _).sub ((hasDerivAt_genAiryG n z).const_mul _)).const_mul _,
    ((((hasDerivAt_genAiryFD n z).const_mul _).sub ((hasDerivAt_genAiryGD n z).const_mul _)).const_mul _).congr_deriv
      ?_⟩
  rw [genAiryA]; ring

theorem hasDerivAt_genAiryB (n : ℕ) (z : ℂ) :
    HasDerivAt (genAiryB n) (genAiryBD n z) z ∧ HasDerivAt (genAiryBD n) (z ^ n * genAiryB n z) z := by
  refine ⟨(((hasDerivAt_genAiryF n z).const_mul _).add ((hasDerivAt_genAiryG n z).const_mul _)).const_mul _,
    ((((hasDerivAt_genAiryFD n z).const_mul _).add ((hasDerivAt_genAiryGD n z).const_mul _)).const_mul _).congr_deriv
      ?_⟩
  rw [genAiryB]; ring

theorem genAiryP_half_sq (n : ℕ) : (genAiryP n : ℂ) ^ (1 / 2 : ℂ) * (genAiryP n : ℂ) ^ (1 / 2 : ℂ) = genAiryP n := by
  rw [← cpow_add _ _ (genAiryP_ne n)]; norm_num

/-- **DLMF 9.13.1**: `A_n`, `B_n` are entire solutions of `w″ = zⁿw`. -/
theorem dlmf_9_13_1 (n : ℕ) : Differentiable ℂ (genAiryA n) ∧ Differentiable ℂ (genAiryB n) ∧
    ∀ z, deriv (deriv (genAiryA n)) z = z ^ n * genAiryA n z ∧
      deriv (deriv (genAiryB n)) z = z ^ n * genAiryB n z := by
  have eA : deriv (genAiryA n) = genAiryAD n := funext fun z => (hasDerivAt_genAiryA n z).1.deriv
  have eB : deriv (genAiryB n) = genAiryBD n := funext fun z => (hasDerivAt_genAiryB n z).1.deriv
  refine ⟨fun z => (hasDerivAt_genAiryA n z).1.differentiableAt,
    fun z => (hasDerivAt_genAiryB n z).1.differentiableAt, fun z => ⟨?_, ?_⟩⟩
  · rw [eA, (hasDerivAt_genAiryA n z).2.deriv]
  · rw [eB, (hasDerivAt_genAiryB n z).2.deriv]

/-- **DLMF 9.13.5**. -/
theorem dlmf_9_13_5 (n : ℕ) :
    (genAiryA n 0 = (genAiryP n : ℂ) ^ (1 - genAiryP n : ℂ) / Gamma (1 - genAiryP n) ∧
      (genAiryP n : ℂ) ^ (1 / 2 : ℂ) * genAiryB n 0 = (genAiryP n : ℂ) ^ (1 - genAiryP n : ℂ) / Gamma (1 - genAiryP n)) ∧
    (-deriv (genAiryA n) 0 = (genAiryP n : ℂ) ^ (genAiryP n : ℂ) / Gamma (genAiryP n) ∧
      (genAiryP n : ℂ) ^ (1 / 2 : ℂ) * deriv (genAiryB n) 0 = (genAiryP n : ℂ) ^ (genAiryP n : ℂ) / Gamma (genAiryP n)) := by
  obtain ⟨f0, f1, g0, g1⟩ := genAiry_at_zero n
  have hp := genAiryP_ne n
  have hh := genAiryP_half_sq n
  have e1 : (genAiryP n : ℂ) ^ (1 - genAiryP n : ℂ) = genAiryP n * (genAiryP n : ℂ) ^ (-(genAiryP n : ℂ)) := by
    rw [sub_eq_add_neg, cpow_add _ _ hp, cpow_one]
  have e2 : 1 / Gamma (1 + genAiryP n) = 1 / (genAiryP n * Gamma (genAiryP n)) := by
    rw [add_comm, Complex.Gamma_add_one _ hp]
  rw [(hasDerivAt_genAiryA n 0).1.deriv, (hasDerivAt_genAiryB n 0).1.deriv, genAiryA, genAiryB, genAiryAD,
    genAiryBD, f0, f1, g0, g1, e1, e2]
  refine ⟨⟨by ring, ?_⟩, ?_, ?_⟩
  · linear_combination ((genAiryP n : ℂ) ^ (-(genAiryP n : ℂ)) * (1 / Gamma (1 - genAiryP n))) * hh
  · field_simp; ring
  · rw [mul_zero, zero_add, ← mul_assoc, hh]; field_simp

/-- **DLMF 9.13.8**: `𝒲{A_n, B_n} = (2/π)p^{1/2} sin pπ`. -/
theorem dlmf_9_13_8 (n : ℕ) (z : ℂ) : wronskian (genAiryA n) (genAiryB n) z =
    2 / π * (genAiryP n : ℂ) ^ (1 / 2 : ℂ) * sin (genAiryP n * π) := by
  set W : ℂ → ℂ := fun z => genAiryA n z * genAiryBD n z - genAiryB n z * genAiryAD n z with hW
  have hd : ∀ z, HasDerivAt W 0 z := fun z => by
    obtain ⟨a1, a2⟩ := hasDerivAt_genAiryA n z
    obtain ⟨b1, b2⟩ := hasDerivAt_genAiryB n z
    exact ((a1.mul b2).sub (b1.mul a2)).congr_deriv (by ring)
  have hc : W z = W 0 := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) z 0
  obtain ⟨f0, f1, g0, g1⟩ := genAiry_at_zero n
  have hp := genAiryP_ne n
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hs := sin_genAiryP_ne n
  have hG := Complex.Gamma_mul_Gamma_one_sub (genAiryP n)
  have hpp : (genAiryP n : ℂ) ^ (-(genAiryP n : ℂ)) * (genAiryP n : ℂ) ^ (genAiryP n : ℂ) = 1 := by
    rw [← cpow_add _ _ hp, neg_add_cancel, cpow_zero]
  have e2 : 1 / Gamma (1 + genAiryP n) = 1 / (genAiryP n * Gamma (genAiryP n)) := by
    rw [add_comm, Complex.Gamma_add_one _ hp]
  have hgg : 1 / Gamma (1 - genAiryP n) * (1 / (genAiryP n * Gamma (genAiryP n))) = sin (genAiryP n * π) / (π * genAiryP n) := by
    rw [mul_comm (π : ℂ)] at hG
    rw [div_mul_div_comm, one_mul, show Gamma (1 - genAiryP n) * (genAiryP n * Gamma (genAiryP n)) =
      genAiryP n * (Gamma (genAiryP n) * Gamma (1 - genAiryP n)) by ring, hG]
    field_simp
  rw [wronskian, (hasDerivAt_genAiryA n z).1.deriv, (hasDerivAt_genAiryB n z).1.deriv]
  change W z = _
  rw [hc, hW]
  simp only [genAiryA, genAiryB, genAiryAD, genAiryBD, f0, f1, g0, g1, e2, mul_zero, zero_add, zero_sub, sub_zero,
    add_zero]
  calc _ = 2 * genAiryP n * (genAiryP n : ℂ) ^ (1 / 2 : ℂ) *
        ((genAiryP n : ℂ) ^ (-(genAiryP n : ℂ)) * (genAiryP n : ℂ) ^ (genAiryP n : ℂ)) *
          (1 / Gamma (1 - genAiryP n) * (1 / (genAiryP n * Gamma (genAiryP n)))) := by ring
    _ = _ := by rw [hpp, hgg]; field_simp

/-! ### Bessel functions -/

/-- `p^{−p}F(eʷ) = e^{w/2}I_{−p}(ζ)`, `p^pG(eʷ) = e^{w/2}I_p(ζ)`. -/
theorem genAiry_pieces_I (n : ℕ) (w : ℂ) :
    (genAiryP n : ℂ) ^ (-(genAiryP n : ℂ)) * genAiryF n (cexp w) = cexp (w / 2) * besselIL (-genAiryP n) (genAiryLogZeta n w) ∧
    (genAiryP n : ℂ) ^ (genAiryP n : ℂ) * genAiryG n (cexp w) = cexp (w / 2) * besselIL (genAiryP n) (genAiryLogZeta n w) := by
  obtain ⟨h1, h2⟩ := cexp_genAiryP_mul n w
  have q1 : cexp (w / 2) * cexp (-(w / 2)) = 1 := by rw [← Complex.exp_add]; simp
  have q2 : cexp (w / 2) * cexp (w / 2) = cexp w := by rw [← Complex.exp_add]; ring_nf
  rw [besselIL_eq_genAiryPhi, besselIL_eq_genAiryPhi, h1, h2, genAiryLogZeta_sq, genAiryF, genAiryG]
  constructor
  · linear_combination (-((genAiryP n : ℂ) ^ (-(genAiryP n : ℂ)) *
      genAiryPhi (-genAiryP n) (genAiryP n ^ 2 * cexp w ^ (n + 2)))) * q1
  · linear_combination (-((genAiryP n : ℂ) ^ (genAiryP n : ℂ) *
      genAiryPhi (genAiryP n) (genAiryP n ^ 2 * cexp w ^ (n + 2)))) * q2

/-- The same at `−z`, `n` odd, through `J_{∓p}(ζ)`. -/
theorem genAiry_pieces_J {n : ℕ} (hn : Odd n) (w : ℂ) :
    (genAiryP n : ℂ) ^ (-(genAiryP n : ℂ)) * genAiryF n (-cexp w) = cexp (w / 2) * besselJL (-genAiryP n) (genAiryLogZeta n w) ∧
    (genAiryP n : ℂ) ^ (genAiryP n : ℂ) * genAiryG n (-cexp w) = -(cexp (w / 2) * besselJL (genAiryP n) (genAiryLogZeta n w)) := by
  obtain ⟨h1, h2⟩ := cexp_genAiryP_mul n w
  have q1 : cexp (w / 2) * cexp (-(w / 2)) = 1 := by rw [← Complex.exp_add]; simp
  have q2 : cexp (w / 2) * cexp (w / 2) = cexp w := by rw [← Complex.exp_add]; ring_nf
  have ho : (-cexp w) ^ (n + 2) = -cexp w ^ (n + 2) := (hn.add_even even_two).neg_pow _
  rw [besselJL_eq_genAiryPhi, besselJL_eq_genAiryPhi, h1, h2, genAiryLogZeta_sq, genAiryF, genAiryG, ho, mul_neg]
  constructor
  · linear_combination (-((genAiryP n : ℂ) ^ (-(genAiryP n : ℂ)) *
      genAiryPhi (-genAiryP n) (-(genAiryP n ^ 2 * cexp w ^ (n + 2))))) * q1
  · linear_combination ((genAiryP n : ℂ) ^ (genAiryP n : ℂ) *
      genAiryPhi (genAiryP n) (-(genAiryP n ^ 2 * cexp w ^ (n + 2)))) * q2

/-- **DLMF 9.13.4** for all phases: `z = eʷ`, `ln ζ = genAiryLogZeta n w`. -/
theorem dlmf_9_13_4_L (n : ℕ) (w : ℂ) :
    genAiryA n (cexp w) =
      2 * genAiryP n / π * sin (genAiryP n * π) * cexp (w / 2) * besselKL (genAiryP n) (genAiryLogZeta n w) ∧
    genAiryB n (cexp w) = (genAiryP n : ℂ) ^ (1 / 2 : ℂ) * cexp (w / 2) *
      (besselIL (-genAiryP n) (genAiryLogZeta n w) + besselIL (genAiryP n) (genAiryLogZeta n w)) := by
  obtain ⟨h1, h2⟩ := genAiry_pieces_I n w
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hs := sin_genAiryP_ne n
  rw [genAiryA, genAiryB, h1, h2, besselKL_of_not_int (genAiryP_ne_int n)]
  constructor
  · generalize besselIL _ _ = a
    generalize besselIL _ _ = b
    field_simp
  · ring

/-- **DLMF 9.13.6** for all phases. -/
theorem dlmf_9_13_6_L (n : ℕ) :
    (Odd n → ∀ w : ℂ, genAiryA n (-cexp w) = genAiryP n * cexp (w / 2) *
      (besselJL (-genAiryP n) (genAiryLogZeta n w) + besselJL (genAiryP n) (genAiryLogZeta n w))) ∧
    (Even n → ∀ z : ℂ, genAiryA n (-z) = (genAiryP n : ℂ) ^ (1 / 2 : ℂ) * genAiryB n z) := by
  refine ⟨fun hn w => ?_, fun hn z => ?_⟩
  · obtain ⟨h1, h2⟩ := genAiry_pieces_J hn w
    rw [genAiryA, h1, h2]; ring
  · have he : (-z) ^ (n + 2) = z ^ (n + 2) := (hn.add even_two).neg_pow _
    rw [genAiryA, genAiryB, genAiryF, genAiryF, genAiryG, genAiryG, he]
    linear_combination (-((genAiryP n : ℂ) ^ (-(genAiryP n : ℂ)) * genAiryPhi (-genAiryP n) (genAiryP n ^ 2 * z ^ (n + 2)) +
      (genAiryP n : ℂ) ^ (genAiryP n : ℂ) * (z * genAiryPhi (genAiryP n) (genAiryP n ^ 2 * z ^ (n + 2))))) * genAiryP_half_sq n

/-- **DLMF 9.13.7** for all phases. -/
theorem dlmf_9_13_7_L (n : ℕ) :
    (Odd n → ∀ w : ℂ, genAiryB n (-cexp w) = (genAiryP n : ℂ) ^ (1 / 2 : ℂ) * cexp (w / 2) *
      (besselJL (-genAiryP n) (genAiryLogZeta n w) - besselJL (genAiryP n) (genAiryLogZeta n w))) ∧
    (Even n → ∀ z : ℂ, genAiryB n (-z) = (genAiryP n : ℂ) ^ (-(1 / 2) : ℂ) * genAiryA n z) := by
  refine ⟨fun hn w => ?_, fun hn z => ?_⟩
  · obtain ⟨h1, h2⟩ := genAiry_pieces_J hn w
    rw [genAiryB, h1, h2]; ring
  · have h := (dlmf_9_13_6_L n).2 hn (-z)
    rw [neg_neg] at h
    rw [h, ← mul_assoc, ← cpow_add _ _ (genAiryP_ne n), neg_add_cancel, cpow_zero, one_mul]

/-! ### The general solution -/

theorem isFundamentalPair_genAiry (n : ℕ) {D : Set ℂ} (hDo : IsOpen D) (hDc : IsPreconnected D) :
    IsFundamentalPair D (fun _ => 0) (fun z => -z ^ n) (genAiryA n) (genAiryB n) := by
  have hA : IsODESolution D (fun _ => 0) (fun z => -z ^ n) (genAiryA n) :=
    isODESolution_of_hasDerivAt hDo (w' := genAiryAD n) fun z _ =>
      ⟨(hasDerivAt_genAiryA n z).1, (hasDerivAt_genAiryA n z).2.congr_deriv (by ring)⟩
  have hB : IsODESolution D (fun _ => 0) (fun z => -z ^ n) (genAiryB n) :=
    isODESolution_of_hasDerivAt hDo (w' := genAiryBD n) fun z _ =>
      ⟨(hasDerivAt_genAiryB n z).1, (hasDerivAt_genAiryB n z).2.congr_deriv (by ring)⟩
  have hW : (2 / π * (genAiryP n : ℂ) ^ (1 / 2 : ℂ) * sin (genAiryP n * π) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero))
      (by simp [cpow_eq_zero_iff, genAiryP_ne n])) (sin_genAiryP_ne n)
  refine ⟨hA, hB, fun f hf => ?_⟩
  -- the Wronskians of `f` with `B_n`, `A_n` are constant on the connected set `D`
  obtain ⟨c, hc⟩ := dlmf_1_13_i_wronskian_const hDo hDc (fun _ _ => rfl) hf hB
  obtain ⟨d, hd⟩ := dlmf_1_13_i_wronskian_const hDo hDc (fun _ _ => rfl) hf hA
  refine ⟨c / (2 / π * (genAiryP n : ℂ) ^ (1 / 2 : ℂ) * sin (genAiryP n * π)),
    -d / (2 / π * (genAiryP n : ℂ) ^ (1 / 2 : ℂ) * sin (genAiryP n * π)), fun z hz => ?_⟩
  rw [← hc z hz, ← hd z hz, ← dlmf_9_13_8 n z] at *
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hW]
  simp only [wronskian]; ring

/-- **DLMF 9.13.2**, "all solutions are entire", and the general solution `w = z^{1/2}𝒵_p(ζ)`,
`𝒵_p = c₁I_p + c₂e^{pπi}K_p`: a solution of `w″ = zⁿw` on a connected open set `D` is the restriction
of `aA_n + bB_n`, and is `e^{w/2}(c₁I_p + c₂e^{pπi}K_p)(ζ)` at `z = eʷ`; conversely each such expression is an
entire solution. -/
theorem dlmf_9_13_2 (n : ℕ) :
    (∀ (D : Set ℂ), IsOpen D → IsPreconnected D → ∀ f : ℂ → ℂ,
      IsODESolution D (fun _ => 0) (fun z => -z ^ n) f →
      (∃ a b : ℂ, ∀ z ∈ D, f z = a * genAiryA n z + b * genAiryB n z) ∧
      ∃ c₁ c₂ : ℂ, ∀ w, cexp w ∈ D → f (cexp w) = cexp (w / 2) * (c₁ * besselIL (genAiryP n) (genAiryLogZeta n w) +
        c₂ * (cexp (genAiryP n * π * I) * besselKL (genAiryP n) (genAiryLogZeta n w)))) ∧
    ∀ c₁ c₂ : ℂ, ∃ f : ℂ → ℂ, IsODESolution Set.univ (fun _ => 0) (fun z => -z ^ n) f ∧
      ∀ w, f (cexp w) = cexp (w / 2) * (c₁ * besselIL (genAiryP n) (genAiryLogZeta n w) +
        c₂ * (cexp (genAiryP n * π * I) * besselKL (genAiryP n) (genAiryLogZeta n w))) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hs := sin_genAiryP_ne n
  have hp := genAiryP_ne n
  have hE := Complex.exp_ne_zero (genAiryP n * π * I)
  have hh : (genAiryP n : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff, genAiryP_ne n]
  -- `B_n = p^{1/2}e^{w/2}(2I_p + (2/π) sin(pπ)K_p)`
  have hB : ∀ w, genAiryB n (cexp w) = (genAiryP n : ℂ) ^ (1 / 2 : ℂ) * cexp (w / 2) *
      (2 * besselIL (genAiryP n) (genAiryLogZeta n w) +
        2 / π * sin (genAiryP n * π) * besselKL (genAiryP n) (genAiryLogZeta n w)) := fun w => by
    rw [(dlmf_9_13_4_L n w).2, dlmf_10_27_2_L]; ring
  constructor
  · intro D hDo hDc f hf
    obtain ⟨a, b, hab⟩ := dlmf_1_13_2 (isFundamentalPair_genAiry n hDo hDc) hf
    refine ⟨⟨a, b, hab⟩, 2 * b * (genAiryP n : ℂ) ^ (1 / 2 : ℂ), 2 / π * sin (genAiryP n * π) *
      (a * genAiryP n + b * (genAiryP n : ℂ) ^ (1 / 2 : ℂ)) / cexp (genAiryP n * π * I), fun w hw => ?_⟩
    rw [hab _ hw, (dlmf_9_13_4_L n w).1, hB]
    field_simp
    ring
  · intro c₁ c₂
    set b := c₁ / (2 * (genAiryP n : ℂ) ^ (1 / 2 : ℂ)) with hb
    set a := (c₂ * cexp (genAiryP n * π * I) * π / (2 * sin (genAiryP n * π)) - c₁ / 2) / genAiryP n with ha
    refine ⟨fun z => a * genAiryA n z + b * genAiryB n z, ?_, fun w => ?_⟩
    · refine isODESolution_of_hasDerivAt isOpen_univ (w' := fun z => a * genAiryAD n z + b * genAiryBD n z)
        fun z _ => ⟨((hasDerivAt_genAiryA n z).1.const_mul a).add ((hasDerivAt_genAiryB n z).1.const_mul b),
          (((hasDerivAt_genAiryA n z).2.const_mul a).add ((hasDerivAt_genAiryB n z).2.const_mul b)).congr_deriv ?_⟩
      ring
    · simp only
      rw [(dlmf_9_13_4_L n w).1, hB, ha, hb]
      field_simp
      ring

/-! ### Principal values -/

/-- **DLMF 9.13.3**: `ζ = 2pz^{1/(2p)} = (2/(n + 2))z^{(n+2)/2}`. -/
noncomputable def genAiryZeta (n : ℕ) (z : ℂ) : ℂ := 2 / (n + 2) * z ^ (((n : ℂ) + 2) / 2)

theorem genAiryZeta_eq_cexp (n : ℕ) {z : ℂ} (hz : z ≠ 0) : genAiryZeta n z = cexp (genAiryLogZeta n (log z)) := by
  rw [cexp_genAiryLogZeta, genAiryZeta, cpow_def_of_ne_zero hz, mul_comm (log z), genAiryP]; push_cast; ring

/-- **DLMF 9.13.3**, second form. -/
theorem dlmf_9_13_3 (n : ℕ) (z : ℂ) : genAiryZeta n z = 2 * genAiryP n * z ^ (1 / (2 * genAiryP n) : ℂ) := by
  have h : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast (by positivity : (n + 2 : ℕ) ≠ 0)
  rw [genAiryZeta, show (1 / (2 * genAiryP n) : ℂ) = ((n : ℂ) + 2) / 2 by rw [genAiryP]; push_cast; field_simp, genAiryP]
  push_cast; ring

theorem genAiryZeta_ne_zero (n : ℕ) {z : ℂ} (hz : z ≠ 0) : genAiryZeta n z ≠ 0 := by
  rw [genAiryZeta_eq_cexp n hz]; exact Complex.exp_ne_zero _

theorem genAiryLogZeta_im (n : ℕ) (w : ℂ) : (genAiryLogZeta n w).im = (n + 2) / 2 * w.im := by
  rw [genAiryLogZeta, add_im, ofReal_im, add_zero, show (((n : ℂ) + 2) / 2) = (((n + 2) / 2 : ℝ) : ℂ) by push_cast; ring,
    im_ofReal_mul]

theorem genAiryLogZeta_log (n : ℕ) {z : ℂ} (hz : z ≠ 0) (h1 : -(2 * genAiryP n * π) < arg z) (h2 : arg z ≤ 2 * genAiryP n * π) :
    genAiryLogZeta n (log z) = log (genAiryZeta n z) := by
  have hn : (0 : ℝ) < n + 2 := by positivity
  have e : 2 * genAiryP n * π * ((n + 2) / 2) = π := by rw [genAiryP]; field_simp
  have k1 := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < (n + 2) / 2)
  have k2 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (n + 2) / 2)
  rw [genAiryZeta_eq_cexp n hz, Complex.log_exp] <;> rw [genAiryLogZeta_im, log_im] <;> linarith

section principal

variable {n : ℕ} {z : ℂ} (hz : z ≠ 0) (h1 : -(2 * genAiryP n * π) < arg z) (h2 : arg z ≤ 2 * genAiryP n * π)

include hz h1 h2

/-- **DLMF 9.13.4**: principal values, `−2pπ < ph z ≤ 2pπ` (DLMF: `z > 0`). -/
theorem dlmf_9_13_4 :
    genAiryA n z = 2 * genAiryP n / π * sin (genAiryP n * π) * z ^ (1 / 2 : ℂ) * besselK (genAiryP n) (genAiryZeta n z) ∧
    genAiryB n z = (genAiryP n : ℂ) ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ) *
      (besselI (-genAiryP n) (genAiryZeta n z) + besselI (genAiryP n) (genAiryZeta n z)) := by
  have hζ := genAiryZeta_ne_zero n hz
  have h := dlmf_9_13_4_L n (log z)
  simp only [genAiryLogZeta_log n hz h1 h2, besselKL_log _ hζ, besselIL_log _ hζ, cexp_half_log hz,
    Complex.exp_log hz] at h
  exact h

/-- **DLMF 9.13.6** and **9.13.7**, `n` odd: principal values, `−2pπ < ph z ≤ 2pπ`. -/
theorem dlmf_9_13_6_7_odd (hn : Odd n) :
    genAiryA n (-z) = genAiryP n * z ^ (1 / 2 : ℂ) *
      (besselJ (-genAiryP n) (genAiryZeta n z) + besselJ (genAiryP n) (genAiryZeta n z)) ∧
    genAiryB n (-z) = (genAiryP n : ℂ) ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ) *
      (besselJ (-genAiryP n) (genAiryZeta n z) - besselJ (genAiryP n) (genAiryZeta n z)) := by
  have hζ := genAiryZeta_ne_zero n hz
  have h := (dlmf_9_13_6_L n).1 hn (log z)
  have h' := (dlmf_9_13_7_L n).1 hn (log z)
  simp only [genAiryLogZeta_log n hz h1 h2, besselJL_log _ hζ, cexp_half_log hz, Complex.exp_log hz] at h h'
  exact ⟨h, h'⟩

end principal

/-! ### `n = 1` -/

theorem genAiryLogZeta_one (w : ℂ) : genAiryLogZeta 1 w = airyLogZeta w := by
  rw [genAiryLogZeta, airyLogZeta, genAiryP]; norm_num

/-- `A_1 = Ai`, `B_1 = Bi`. -/
theorem genAiry_one : genAiryA 1 = airyAi ∧ genAiryB 1 = airyBi := by
  have hp : (genAiryP 1 : ℂ) = 1 / 3 := by rw [genAiryP]; push_cast; norm_num
  have s3 : ((1 : ℂ) / 3) ^ (1 / 2 : ℂ) = 1 / ((√3 : ℝ) : ℂ) := by
    have h := half_cpow_div_three (z := 1) one_ne_zero
    rw [one_cpow] at h; exact h.symm
  have key : ∀ z : ℂ, z ≠ 0 → genAiryA 1 z = airyAi z ∧ genAiryB 1 z = airyBi z := fun z hz => by
    obtain ⟨h1, h2⟩ := genAiry_pieces_I 1 (log z)
    have a := (dlmf_9_6_2_L (log z)).2.2.1
    have b := (dlmf_9_6_4_L (log z)).1
    rw [genAiryLogZeta_one] at h1 h2
    rw [Complex.exp_log hz] at h1 h2 a b
    rw [genAiryA, genAiryB, h1, h2, a, b, hp, s3]
    constructor <;> ring
  have hext : ∀ {f g : ℂ → ℂ}, Continuous f → Continuous g → (∀ z, z ≠ 0 → f z = g z) → f = g := fun hf hg h =>
    Continuous.ext_on (dense_compl_singleton (0 : ℂ)) hf hg fun z hz => h z hz
  obtain ⟨dA, dB, -⟩ := dlmf_9_13_1 1
  exact ⟨hext dA.continuous differentiable_airyAi.continuous fun z hz => (key z hz).1,
    hext dB.continuous (continuous_iff_continuousAt.2 fun z => (hasDerivAt_airyBi z).continuousAt) fun z hz => (key z hz).2⟩

end Azurite.DLMF
