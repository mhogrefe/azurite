/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section19
public import Azurite.Texts.DLMF.Chapter2.Section11ExpintAsymp

@[expose] public section

/-!
# DLMF §8.20(i): asymptotic expansions of `E_p(z)` for large `z`

* **8.20.1** (`dlmf_8_20_1`): the exact expansion with remainder, by induction with 8.19.12
  (principal values; on the Riemann surface it is `genExpInt_expansion` of §2.11(ii)).
* **8.20.2** (`dlmf_8_20_2`): `|ph z| ≤ 3π/2 − δ`, on the Riemann surface `z = e^w`
  (`genExpInt`); this is 2.11.6. `dlmf_8_20_2_principal`: for the principal value.
* **8.20.3** (`dlmf_8_20_3_upper`, `dlmf_8_20_3_lower`): `π/2 + δ ≤ ±ph z ≤ 7π/2 − δ`; the upper
  sign is 2.11.7, the lower sign follows in the same way from 8.19.18.
-/

open Complex Filter Topology Set Finset
open scoped Real Nat

namespace Azurite.DLMF

theorem genExpIntE_expansion (p : ℂ) (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    genExpIntE p z = cexp (-z) / z * ∑ k ∈ range n,
        (-1) ^ k * (ascPochhammer ℂ k).eval p / z ^ k +
      (-1) ^ n * (ascPochhammer ℂ n).eval p / z ^ n * genExpIntE (p + n) z := by
  have hz0 := slitPlane_ne_zero hz
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec := dlmf_8_19_12 (p + n) hz
    have hE : genExpIntE (p + n) z = (cexp (-z) - (p + n) * genExpIntE (p + n + 1) z) / z := by
      rw [eq_div_iff hz0]; linear_combination hrec
    rw [ih, hE, Finset.sum_range_succ, ascPochhammer_succ_eval,
      show p + ((n + 1 : ℕ) : ℂ) = p + n + 1 by push_cast; ring]
    field_simp
    ring

/-- **DLMF 8.20.1**: `E_p(z) = (e^{−z}/z)(∑_{k=0}^{n−1} (−1)ᵏ (p)ₖ/zᵏ +
(−1)ⁿ (p)ₙ e^z/z^{n−1} E_{n+p}(z))`, `n = 1, 2, 3, …`. -/
theorem dlmf_8_20_1 {n : ℕ} (hn : 1 ≤ n) (p : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    genExpIntE p z = cexp (-z) / z * (∑ k ∈ range n,
        (-1) ^ k * (ascPochhammer ℂ k).eval p / z ^ k +
      (-1) ^ n * (ascPochhammer ℂ n).eval p * cexp z / z ^ (n - 1) * genExpIntE (n + p) z) := by
  have hz0 := slitPlane_ne_zero hz
  have he : cexp (-z) * cexp z = 1 := by rw [← Complex.exp_add]; simp
  have hzn : z ^ n = z ^ (n - 1) * z := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [genExpIntE_expansion p n hz, hzn, add_comm p (n : ℂ)]
  field_simp
  linear_combination (-((-1) ^ n * (ascPochhammer ℂ n).eval p * genExpIntE (n + p) z)) * he

/-- **DLMF 8.20.2**: `E_p(z) ∼ (e^{−z}/z) ∑_{k=0}^∞ (−1)ᵏ (p)ₖ/zᵏ` as `z → ∞` in
`|ph z| ≤ 3π/2 − δ`, on the Riemann surface (`z = e^w`, `ph z = ℑw`): after `n` terms the
remainder is at most `C |e^{−z}|/|z|^{n+1}` for `|z| ≥ 1`. (This is 2.11.6.) -/
theorem dlmf_8_20_2 (p : ℂ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π) :
    ∃ C : ℝ, ∀ w : ℂ, |w.im| ≤ 3 * π / 2 - δ → 0 ≤ w.re →
      ‖genExpInt p w - cexp (-cexp w) / cexp w * ∑ s ∈ range n,
          (-1) ^ s * (ascPochhammer ℂ s).eval p / cexp w ^ s‖ ≤
        C * (‖cexp (-cexp w)‖ / ‖cexp w‖ ^ (n + 1)) :=
  dlmf_2_11_6 p n hδ hδ'

/-- **DLMF 8.20.2** for the principal value: for `|ph z| < π`, `|z| ≥ 1`. -/
theorem dlmf_8_20_2_principal (p : ℂ) (n : ℕ) :
    ∃ C : ℝ, ∀ z ∈ slitPlane, 1 ≤ ‖z‖ →
      ‖genExpIntE p z - cexp (-z) / z * ∑ s ∈ range n,
          (-1) ^ s * (ascPochhammer ℂ s).eval p / z ^ s‖ ≤
        C * (‖cexp (-z)‖ / ‖z‖ ^ (n + 1)) := by
  obtain ⟨C, hC⟩ := dlmf_2_11_6 p n (δ := π / 2) (by positivity) (by linarith [Real.pi_pos])
  refine ⟨C, fun z hz hz1 => ?_⟩
  have hz0 := slitPlane_ne_zero hz
  have h := hC (log z) (by
      rw [Complex.log_im]
      have := Complex.abs_arg_le_pi z
      linarith [Real.pi_pos])
    (by rw [Complex.log_re]; exact Real.log_nonneg hz1)
  rwa [genExpInt_log' p hz, Complex.exp_log hz0] at h

/-- **DLMF 8.20.3**, upper sign: `E_p(z) ∼ (2πi/Γ(p)) e^{−pπi} z^{p−1} +
(e^{−z}/z) ∑ (−1)ᵏ (p)ₖ/zᵏ` for `π/2 + δ ≤ ph z ≤ 7π/2 − δ` (2.11.7). -/
theorem dlmf_8_20_3_upper (p : ℂ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π) :
    ∃ C : ℝ, ∀ w : ℂ, π / 2 + δ ≤ w.im → w.im ≤ 7 * π / 2 - δ → 0 ≤ w.re →
      ‖genExpInt p w - 2 * π * I * cexp (-(p * π * I)) / Gamma p * cexp ((p - 1) * w) -
          cexp (-cexp w) / cexp w * ∑ s ∈ range n,
            (-1) ^ s * (ascPochhammer ℂ s).eval p / cexp w ^ s‖ ≤
        C * (‖cexp (-cexp w)‖ / ‖cexp w‖ ^ (n + 1)) :=
  dlmf_2_11_7 p n hδ hδ'

/-- **DLMF 8.20.3**, lower sign: `E_p(z) ∼ −(2πi/Γ(p)) e^{pπi} z^{p−1} +
(e^{−z}/z) ∑ (−1)ᵏ (p)ₖ/zᵏ` for `π/2 + δ ≤ −ph z ≤ 7π/2 − δ`. -/
theorem dlmf_8_20_3_lower (p : ℂ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π) :
    ∃ C : ℝ, ∀ w : ℂ, π / 2 + δ ≤ -w.im → -w.im ≤ 7 * π / 2 - δ → 0 ≤ w.re →
      ‖genExpInt p w - -(2 * π * I * cexp (p * π * I) / Gamma p) * cexp ((p - 1) * w) -
          cexp (-cexp w) / cexp w * ∑ s ∈ range n,
            (-1) ^ s * (ascPochhammer ℂ s).eval p / cexp w ^ s‖ ≤
        C * (‖cexp (-cexp w)‖ / ‖cexp w‖ ^ (n + 1)) := by
  obtain ⟨C, hC⟩ := dlmf_2_11_6 p n hδ hδ'
  refine ⟨C, fun w h1 h2 hre => ?_⟩
  set w' := w + 2 * π * I with hw'def
  have hw' : |w'.im| ≤ 3 * π / 2 - δ := by
    simp only [w', Complex.add_im, Complex.mul_im]
    simp
    rw [abs_le]; constructor <;> linarith
  have hz : cexp w' = cexp w := by
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hconn := dlmf_8_19_18 p w
  have e : genExpInt p w - -(2 * π * I * cexp (p * π * I) / Gamma p) * cexp ((p - 1) * w) =
      genExpInt p w' := by
    rw [hw'def, hconn]; ring
  rw [e]
  have := hC w' hw' (by simpa [w'] using hre)
  rwa [hz] at this

end Azurite.DLMF
