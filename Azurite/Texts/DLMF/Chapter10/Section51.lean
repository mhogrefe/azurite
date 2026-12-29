/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section50

@[expose] public section

/-!
# DLMF §10.51: Recurrence relations and derivatives of the spherical Bessel functions

Everything is stated for all `z ≠ 0`, on the cut too. `f` is any of the families `𝗃`, `𝗒`, `𝗁⁽¹⁾`, `𝗁⁽²⁾`, and `g` any of `𝗂⁽¹⁾`, `𝗂⁽²⁾`,
`(−1)ⁿ𝗄_n`.

* `IsSphRec ε f` collects `f_{n+1}(2n + 3)/z = f_n − εf_{n+2}` and `f_n′ = (n/z)f_n + εf_{n+1}`; it holds with `ε = −1` for the `f`
  (`isSphRec_unmodified`) and with `ε = 1` for the `g` (`isSphRec_modified`), and all formulas follow from it.
* (i) **10.51.1**, **10.51.2**, **10.51.3** (`dlmf_10_51_1`, `dlmf_10_51_2`, `dlmf_10_51_3`).
* (ii) **10.51.4**, **10.51.5**, **10.51.6** (`dlmf_10_51_4`, `dlmf_10_51_5`, `dlmf_10_51_6`).

`zdOp` is the operator `(1/z)d/dz` (§10.6).
-/

open Complex
open scoped Real

namespace Azurite.DLMF

/-! ### The common form -/

/-- The recurrence relation and the derivative formula, with `ε = −1` for the unmodified functions and `ε = 1` for the modified ones. -/
structure IsSphRec (ε : ℂ) (f : ℕ → ℂ → ℂ) : Prop where
  recur : ∀ (n : ℕ) {z : ℂ}, z ≠ 0 → (2 * n + 3) * f (n + 1) z = z * (f n z - ε * f (n + 2) z)
  hasDerivAt : ∀ (n : ℕ) {z : ℂ}, z ≠ 0 → HasDerivAt (f n) (n / z * f n z + ε * f (n + 1) z) z

namespace IsSphRec

variable {ε : ℂ} {f g : ℕ → ℂ → ℂ}

/-- Linear combinations with coefficients that do not depend on `n`. -/
theorem of_eq_add (hf : IsSphRec ε f) (hg : IsSphRec ε g) (A B : ℂ) {h : ℕ → ℂ → ℂ}
    (e : ∀ n, ∀ z ≠ 0, h n z = A * f n z + B * g n z) : IsSphRec ε h where
  recur n z hz := by
    rw [e _ z hz, e _ z hz, e _ z hz]
    linear_combination A * hf.recur n hz + B * hg.recur n hz
  hasDerivAt n z hz := by
    have h1 := ((hf.hasDerivAt n hz).const_mul A).fun_add ((hg.hasDerivAt n hz).const_mul B)
    refine (h1.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) (e n))).congr_deriv ?_
    rw [e _ z hz, e _ z hz]; ring

/-- `f_{n−1} − εf_{n+1} = ((2n + 1)/z)f_n`. -/
theorem sub_eq (hf : IsSphRec ε f) {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ≠ 0) :
    f (n - 1) z - ε * f (n + 1) z = (2 * n + 1) / z * f n z := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := hf.recur p hz
  rw [Nat.add_sub_cancel, div_mul_eq_mul_div, eq_div_iff hz]
  push_cast
  linear_combination -h

/-- `f_n′ = f_{n−1} − ((n + 1)/z)f_n`. -/
theorem deriv_eq_sub (hf : IsSphRec ε f) {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ≠ 0) :
    deriv (f n) z = f (n - 1) z - (n + 1) / z * f n z := by
  rw [(hf.hasDerivAt n hz).deriv]
  linear_combination -hf.sub_eq hn hz

/-- `nf_{n−1} + ε(n + 1)f_{n+1} = (2n + 1)f_n′`. -/
theorem mul_deriv_eq (hf : IsSphRec ε f) {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ≠ 0) :
    n * f (n - 1) z + ε * (n + 1) * f (n + 1) z = (2 * n + 1) * deriv (f n) z := by
  rw [(hf.hasDerivAt n hz).deriv]
  linear_combination n * hf.sub_eq hn hz

theorem _root_.Azurite.DLMF.iterate_zdOp_succ {F H H' : ℂ → ℂ} {m : ℕ} (h : ∀ w ≠ 0, zdOp^[m] F w = H w)
    {z : ℂ} (hz : z ≠ 0) (hd : HasDerivAt H (z * H' z) z) : zdOp^[m + 1] F z = H' z := by
  rw [Function.iterate_succ_apply', zdOp,
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) h), hd.deriv]
  field_simp

/-- `((1/z)d/dz)^m(z^{n+1}f_n) = z^{n−m+1}f_{n−m}`, `m ≤ n`. -/
theorem iterate_pos (hf : IsSphRec ε f) (n : ℕ) {m : ℕ} (hm : m ≤ n) {z : ℂ} (hz : z ≠ 0) :
    zdOp^[m] (fun w => w ^ (n + 1) * f n w) z = z ^ (n - m + 1) * f (n - m) z := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    obtain ⟨p, hp⟩ : ∃ p, n - m = p + 1 := ⟨n - m - 1, by omega⟩
    refine iterate_zdOp_succ (H' := fun z => z ^ (n - (m + 1) + 1) * f (n - (m + 1)) z)
      (fun w hw => ih (by omega) hw) hz ?_
    rw [hp, show n - (m + 1) = p by omega]
    refine ((hasDerivAt_pow (p + 1 + 1) z).mul (hf.hasDerivAt (p + 1) hz)).congr_deriv ?_
    have h := hf.recur p hz
    rw [Nat.add_sub_cancel]
    push_cast
    field_simp
    linear_combination z ^ (p + 2) * h

/-- `((1/z)d/dz)^m(z^{−n}f_n) = ε^mz^{−n−m}f_{n+m}`. -/
theorem iterate_neg (hf : IsSphRec ε f) (n m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    zdOp^[m] (fun w => w ^ (-(n : ℤ)) * f n w) z = ε ^ m * z ^ (-(n : ℤ) - m) * f (n + m) z := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    refine iterate_zdOp_succ (H' := fun z => ε ^ (m + 1) * z ^ (-(n : ℤ) - (m + 1 : ℕ)) * f (n + (m + 1)) z)
      (fun w hw => ih hw) hz ?_
    refine (((hasDerivAt_zpow (-(n : ℤ) - m) z (Or.inl hz)).const_mul (ε ^ m)).mul
      (hf.hasDerivAt (n + m) hz)).congr_deriv ?_
    rw [show -(n : ℤ) - (m + 1 : ℕ) = -(n : ℤ) - m - 1 by push_cast; ring, zpow_sub_one₀ hz, ← add_assoc]
    push_cast
    field_simp
    ring

end IsSphRec

/-! ### (i) Unmodified functions -/

/-- The families `𝗃`, `𝗒`, `𝗁⁽¹⁾`, `𝗁⁽²⁾`. -/
theorem isSphRec_unmodified {f : ℕ → ℂ → ℂ} (hf : f ∈ [sphJ, sphY, sphH1, sphH2]) : IsSphRec (-1) f := by
  have hj : IsSphRec (-1) sphJ :=
    ⟨fun n z _ => by linear_combination sphJ_rec n z, fun n _ hz => hasDerivAt_sphJ_rayleigh n hz⟩
  have hy : IsSphRec (-1) sphY :=
    ⟨fun n z hz => by linear_combination sphY_rec n hz, fun n _ hz => hasDerivAt_sphY_rayleigh n hz⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact hj
  · exact hy
  · exact hj.of_eq_add hy 1 I fun n z hz => by rw [(dlmf_10_47_10 n hz).1, one_mul]
  · exact hj.of_eq_add hy 1 (-I) fun n z hz => by rw [(dlmf_10_47_10 n hz).2]; ring

/-- **DLMF 10.51.1**, `n = 1, 2, …`. -/
theorem dlmf_10_51_1 {f : ℕ → ℂ → ℂ} (hf : f ∈ [sphJ, sphY, sphH1, sphH2]) {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ≠ 0) :
    f (n - 1) z + f (n + 1) z = (2 * n + 1) / z * f n z ∧
    n * f (n - 1) z - (n + 1) * f (n + 1) z = (2 * n + 1) * deriv (f n) z :=
  ⟨by linear_combination (isSphRec_unmodified hf).sub_eq hn hz,
    by linear_combination (isSphRec_unmodified hf).mul_deriv_eq hn hz⟩

/-- **DLMF 10.51.2**: the first for `n = 1, 2, …`, the second for `n = 0, 1, …`. -/
theorem dlmf_10_51_2 {f : ℕ → ℂ → ℂ} (hf : f ∈ [sphJ, sphY, sphH1, sphH2]) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (1 ≤ n → deriv (f n) z = f (n - 1) z - (n + 1) / z * f n z) ∧
    deriv (f n) z = -f (n + 1) z + n / z * f n z :=
  ⟨fun hn => (isSphRec_unmodified hf).deriv_eq_sub hn hz,
    by rw [((isSphRec_unmodified hf).hasDerivAt n hz).deriv]; ring⟩

/-- **DLMF 10.51.3**: the first for `m = 0, 1, …, n`, the second for `m = 0, 1, …`. -/
theorem dlmf_10_51_3 {f : ℕ → ℂ → ℂ} (hf : f ∈ [sphJ, sphY, sphH1, sphH2]) (n m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (m ≤ n → zdOp^[m] (fun w => w ^ (n + 1) * f n w) z = z ^ (n - m + 1) * f (n - m) z) ∧
    zdOp^[m] (fun w => w ^ (-(n : ℤ)) * f n w) z = (-1) ^ m * z ^ (-(n : ℤ) - m) * f (n + m) z :=
  ⟨fun hm => (isSphRec_unmodified hf).iterate_pos n hm hz, (isSphRec_unmodified hf).iterate_neg n m hz⟩

/-! ### (ii) Modified functions -/

/-- The families `𝗂⁽¹⁾`, `𝗂⁽²⁾`, `(−1)ⁿ𝗄_n`. -/
theorem isSphRec_modified {g : ℕ → ℂ → ℂ} (hg : g ∈ [sphI1, sphI2, fun n z => (-1) ^ n * sphK n z]) :
    IsSphRec 1 g := by
  have h1 : IsSphRec 1 sphI1 :=
    ⟨fun n z _ => by linear_combination sphI1_rec n z, fun n _ hz => hasDerivAt_sphI1_rayleigh n hz⟩
  have h2 : IsSphRec 1 sphI2 := by
    refine ⟨fun n z hz => ?_, fun n _ hz => hasDerivAt_sphI2_rayleigh n hz⟩
    have h := sphY_rec n (mul_ne_zero I_ne_zero hz)
    have e : ∀ m : ℕ, sphI2 m z = (I ^ m)⁻¹ * -I * sphY m (I * z) := fun m => by
      rw [(dlmf_10_47_12 m z).2, zpow_sub₀ I_ne_zero, zpow_neg, zpow_natCast, zpow_one, div_eq_mul_inv, inv_I]
    have hI2 : ((I : ℂ) ^ 2)⁻¹ = -1 := by rw [I_sq]; norm_num
    simp only [e, pow_add, pow_one, mul_inv, inv_I, hI2]
    linear_combination (-(I ^ n)⁻¹) * h + (I ^ n)⁻¹ * (2 * n + 3) * sphY (n + 1) (I * z) * I_sq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact h1
  · exact h2
  · refine h1.of_eq_add h2 (-(1 / 2) * π) (1 / 2 * π) fun n z hz => ?_
    rw [dlmf_10_47_11 n hz, pow_succ]
    linear_combination (-(1 / 2) * π * (sphI1 n z - sphI2 n z)) * neg_one_pow_sq n

/-- **DLMF 10.51.4**, `n = 1, 2, …`. -/
theorem dlmf_10_51_4 {g : ℕ → ℂ → ℂ} (hg : g ∈ [sphI1, sphI2, fun n z => (-1) ^ n * sphK n z]) {n : ℕ} (hn : 1 ≤ n)
    {z : ℂ} (hz : z ≠ 0) :
    g (n - 1) z - g (n + 1) z = (2 * n + 1) / z * g n z ∧
    n * g (n - 1) z + (n + 1) * g (n + 1) z = (2 * n + 1) * deriv (g n) z :=
  ⟨by linear_combination (isSphRec_modified hg).sub_eq hn hz,
    by linear_combination (isSphRec_modified hg).mul_deriv_eq hn hz⟩

/-- **DLMF 10.51.5**: the first for `n = 1, 2, …`, the second for `n = 0, 1, …`. -/
theorem dlmf_10_51_5 {g : ℕ → ℂ → ℂ} (hg : g ∈ [sphI1, sphI2, fun n z => (-1) ^ n * sphK n z]) (n : ℕ) {z : ℂ}
    (hz : z ≠ 0) :
    (1 ≤ n → deriv (g n) z = g (n - 1) z - (n + 1) / z * g n z) ∧
    deriv (g n) z = g (n + 1) z + n / z * g n z :=
  ⟨fun hn => (isSphRec_modified hg).deriv_eq_sub hn hz,
    by rw [((isSphRec_modified hg).hasDerivAt n hz).deriv]; ring⟩

/-- **DLMF 10.51.6**: the first for `m = 0, 1, …, n`, the second for `m = 0, 1, …`. -/
theorem dlmf_10_51_6 {g : ℕ → ℂ → ℂ} (hg : g ∈ [sphI1, sphI2, fun n z => (-1) ^ n * sphK n z]) (n m : ℕ) {z : ℂ}
    (hz : z ≠ 0) :
    (m ≤ n → zdOp^[m] (fun w => w ^ (n + 1) * g n w) z = z ^ (n - m + 1) * g (n - m) z) ∧
    zdOp^[m] (fun w => w ^ (-(n : ℤ)) * g n w) z = z ^ (-(n : ℤ) - m) * g (n + m) z :=
  ⟨fun hm => (isSphRec_modified hg).iterate_pos n hm hz,
    by rw [(isSphRec_modified hg).iterate_neg n m hz, one_pow, one_mul]⟩

end Azurite.DLMF
