/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19DebyeY

@[expose] public section

/-!
# Debye's expansion 10.19.4 for `J_ν′(ν sech α)`, `Y_ν′(ν sech α)`

Differentiating the representation `√q·w = c e^{νξ}(T + η)` in `ξ` and using
`x J_ν′(x) = r G − (r⁴ − 1)/(2r⁴) w` (`r = q^{1/2}`, `G` the `ξ`-derivative of `√q w`), the
coefficients regroup into DLMF's `V_k` (10.41.9, second line):
`T + T′/ν − ½p(1 − p²)T/ν = ∑_{k<n} V_k/νᵏ + O(ν^{−n})` (`debyeVT_identity`).
For `Y`, the two-term representation `√q·w = a e^{−νξ}(T⁻ + η₂) + b e^{νξ}(T + η₁)` is
differentiated the same way; after dividing by `ν` the dominant part keeps the size it had in
10.19.3, so the same exponential-smallness argument applies (`dlmf_10_19_4_Y`).
-/

open Real Filter Topology Set

namespace Azurite.DLMF

/-- `∑_{k<n} V_k(p)/uᵏ`. -/
noncomputable def debyeVT (n : ℕ) (u p : ℝ) : ℝ := ∑ k ∈ Finset.range n, debyeV k p / u ^ k

/-- `∑_{k<n} (−1)ᵏ V_k(p)/uᵏ`. -/
noncomputable def debyeVTm (n : ℕ) (u p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1) ^ k * debyeV k p / u ^ k

/-- `∑_{k<n} U_k′(p) h(p)/uᵏ`, `h = −p²(1 − p²)`. -/
noncomputable def debyeTD (n : ℕ) (u p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, deriv (debyeU k) p * debyeH p / u ^ k

noncomputable def debyeTDm (n : ℕ) (u p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1) ^ k * (deriv (debyeU k) p * debyeH p) / u ^ k

/-- The remainder `E_k = ½p(1 − p²)U_k + p²(1 − p²)U_k′`. -/
noncomputable def debyeE (k : ℕ) (p : ℝ) : ℝ :=
  1 / 2 * p * (1 - p ^ 2) * debyeU k p + p ^ 2 * (1 - p ^ 2) * deriv (debyeU k) p

theorem debyeV_succ (k : ℕ) (p : ℝ) : debyeV (k + 1) p = debyeU (k + 1) p - debyeE k p := by
  simp only [debyeV, debyeE]; ring

/-- **The regrouping into `V_k`.** -/
theorem debyeVT_identity {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : u ≠ 0) (p : ℝ) :
    debyeT n u p + debyeTD n u p / u - p * (1 - p ^ 2) / (2 * u) * debyeT n u p - debyeVT n u p =
      -(debyeE (n - 1) p / u ^ n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [debyeT, debyeTD, debyeVT, Finset.sum_range_one, pow_zero, div_one, debyeU_zero,
      deriv_const, zero_mul, debyeE, Nat.sub_self, pow_one]
    simp only [debyeV]
    field_simp
    ring
  | succ m hm ih =>
    simp only [debyeT, debyeTD, debyeVT, Finset.sum_range_succ] at ih ⊢
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [show k + 1 + 1 - 1 = k + 1 by omega] at *
    rw [show k + 1 - 1 = k by omega] at ih
    rw [debyeV_succ]
    have hE : debyeE (k + 1) p = 1 / 2 * p * (1 - p ^ 2) * debyeU (k + 1) p -
        deriv (debyeU (k + 1)) p * debyeH p := by simp only [debyeE, debyeH]; ring
    rw [hE]
    linear_combination ih

theorem div_neg_pow' (a u : ℝ) (k : ℕ) : a / (-u) ^ k = (-1) ^ k * a / u ^ k := by
  rw [neg_pow]
  rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> ring

/-- The alternating version. -/
theorem debyeVTm_identity {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : u ≠ 0) (p : ℝ) :
    debyeTm n u p - debyeTDm n u p / u + p * (1 - p ^ 2) / (2 * u) * debyeTm n u p -
      debyeVTm n u p = -((-1) ^ n * debyeE (n - 1) p / u ^ n) := by
  have h := debyeVT_identity hn (u := -u) (neg_ne_zero.2 hu) p
  have e1 : debyeT n (-u) p = debyeTm n u p := by
    simp only [debyeT, debyeTm, div_neg_pow']
  have e2 : debyeTD n (-u) p = debyeTDm n u p := by
    simp only [debyeTD, debyeTDm, div_neg_pow']
  have e3 : debyeVT n (-u) p = debyeVTm n u p := by
    simp only [debyeVT, debyeVTm, div_neg_pow']
  rw [e1, e2, e3, div_neg_pow'] at h
  linear_combination h

/-! ### Differentiating the representation -/

/-- If `√q · w(S(ξ)) = c e^{νξ}(T + η)` near `ξ`, then the `ξ`-derivative `G` of the left side is
`c e^{νξ}(ν(T + η) + T′ + η′)`. -/
theorem debyeG_eq_of_repr {Q S w w₁ T η : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) {ξ : ℝ}
    (hξ : ξ ∈ I) {ν c T' η' : ℝ} (hS : HasDerivAt S (Q (S ξ))⁻¹ ξ)
    (hQ : HasDerivAt Q ((Q (S ξ) ^ 2 - 1) / Q (S ξ)) (S ξ)) (hq : 0 < Q (S ξ))
    (hw : HasDerivAt w (w₁ (S ξ)) (S ξ)) (hT : HasDerivAt T T' ξ) (hη : HasDerivAt η η' ξ)
    (hrep : ∀ x ∈ I, √(Q (S x)) * w (S x) = c * (Real.exp (ν * x) * (T x + η x))) :
    debyeG Q w w₁ (S ξ) = c * (Real.exp (ν * ξ) * (ν * (T ξ + η ξ) + T' + η')) := by
  have h1 : HasDerivAt (fun x => √(Q (S x)) * w (S x)) (debyeG Q w w₁ (S ξ)) ξ := by
    have := (hasDerivAt_debyeW hQ hq hw).comp ξ hS
    convert this using 1
    · rfl
    · field_simp
  have hexp : HasDerivAt (fun x => Real.exp (ν * x)) (Real.exp (ν * ξ) * ν) ξ := by
    simpa using ((hasDerivAt_id ξ).const_mul ν).exp
  have h2 : HasDerivAt (fun x => c * (Real.exp (ν * x) * (T x + η x)))
      (c * (Real.exp (ν * ξ) * (ν * (T ξ + η ξ) + T' + η'))) ξ := by
    have := (hexp.mul (hT.add hη)).const_mul c
    convert this using 1
    simp only [Pi.add_apply]; ring
  have h3 := h2.congr_of_eventuallyEq (Filter.eventually_of_mem (hI.mem_nhds hξ) hrep)
  exact h1.unique h3

/-- `x J′(x) = w₁ = r G − (r⁴ − 1)/(2r⁵) · (r w)` with `r = q^{1/2}`. -/
theorem debyeW₁_eq {Q w w₁ : ℝ → ℝ} {s : ℝ} (hq : 0 < Q s) :
    w₁ s = √(Q s) * debyeG Q w w₁ s - (√(Q s) ^ 4 - 1) / (2 * √(Q s) ^ 5) * (√(Q s) * w s) := by
  have hr := Real.sqrt_pos.2 hq
  simp only [debyeG]
  field_simp
  ring

/-- The final rearrangement for `J′`. -/
theorem debye_D_algebra {r c E ν x J T η TD η' VT En L ch p : ℝ} {n : ℕ} (hp : p = (r ^ 2)⁻¹)
    (hr : 0 < r) (hν : 0 < ν)
    (hch : 0 < ch) (hE : 0 < E) (hL : 0 < L) (hx : x = ν / ch)
    (hw1 : x * J = r * (c * (E * (ν * (T + η) + TD + η'))) -
      (r ^ 4 - 1) / (2 * r ^ 5) * (c * (E * (T + η))))
    (hid : T + TD / ν - p * (1 - p ^ 2) / (2 * ν) * T - VT = -(En / ν ^ n)) :
    J * (1 / (L * r * ch)) * E⁻¹ = c / L * (VT + (-(En / ν ^ n) + η + η' / ν -
      p * (1 - p ^ 2) / (2 * ν) * η)) := by
  subst hp
  have hVT : VT = T + TD / ν - (r ^ 2)⁻¹ * (1 - ((r ^ 2)⁻¹) ^ 2) / (2 * ν) * T + En / ν ^ n := by
    linarith
  rw [hx] at hw1
  have hJ : J = ch / ν * (r * (c * (E * (ν * (T + η) + TD + η'))) -
      (r ^ 4 - 1) / (2 * r ^ 5) * (c * (E * (T + η)))) := by
    rw [← hw1]; field_simp
  rw [hJ, hVT]
  field_simp
  ring

theorem abs_debyeVT_le {n : ℕ} {u : ℝ} (hu : 1 ≤ u) (p : ℝ) :
    |debyeVT n u p| ≤ ∑ k ∈ Finset.range n, |debyeV k p| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hu0 : (0 : ℝ) < u := by linarith
  rw [abs_div, abs_of_pos (show (0 : ℝ) < u ^ k by positivity)]
  exact div_le_self (abs_nonneg _) (one_le_pow₀ hu)

/-- **DLMF 10.19.4** (first line): for fixed `α > 0`, as `ν → ∞` through positive reals,
`J_ν′(ν sech α) = (sinh(2α)/(4πν))^{1/2} e^{ν(tanh α − α)} (∑_{k<n} V_k(coth α)/νᵏ + O(ν^{−n}))`. -/
theorem dlmf_10_19_4_J {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    ∃ K : ℝ, ∀ᶠ ν : ℝ in atTop,
      |(deriv (besselJ ν) ((ν / Real.cosh α : ℝ) : ℂ)).re * √(4 * π * ν / Real.sinh (2 * α)) *
          Real.exp (-(ν * (Real.tanh α - α))) - debyeVT n ν (Real.tanh α)⁻¹| ≤ K / ν ^ n := by
  set s := -Real.log (Real.cosh α)
  have hcosh : 1 < Real.cosh α := Real.one_lt_cosh.2 hα.ne'
  have hs : s < 0 := by simp only [s]; linarith [Real.log_pos hcosh]
  have hs₂ : s / 2 < 0 := by linarith
  have hch := Real.cosh_pos α
  have hth : 0 < Real.tanh α := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.2 hα) hch
  obtain ⟨CI, νI, hCI, hνI, hI⟩ := debye_I_relations hn
  obtain ⟨CJ, νJ, hCJ, hνJ, hJ⟩ := debye_J_repr hs₂ hn
  set C := max CI CJ
  set p := (Real.tanh α)⁻¹
  set MV := ∑ k ∈ Finset.range n, |debyeV k p|
  set KR := |debyeE (n - 1) p| + CJ * (2 + |p * (1 - p ^ 2)| / 2)
  have hMV : 0 ≤ MV := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hKR : 0 ≤ KR := by positivity
  refine ⟨8 * C * (MV + KR) + KR, ?_⟩
  have hΓ : ∀ᶠ ν : ℝ in atTop, gammaStarR ν ≤ 2 :=
    tendsto_gammaStarR.eventually (ge_mem_nhds (by norm_num))
  have hε : ∀ᶠ ν : ℝ in atTop, C / ν ^ n ≤ 1 / 16 :=
    ((tendsto_const_nhds (x := C)).div_atTop (tendsto_pow_atTop (by omega))).eventually
      (ge_mem_nhds (by norm_num))
  filter_upwards [hΓ, hε, eventually_ge_atTop (max νI νJ)] with ν hΓν hεν hν
  have hν1 : 1 ≤ ν := le_trans hνI (le_trans (le_max_left _ _) hν)
  have hν0 : 0 < ν := by linarith
  obtain ⟨cI, hI1, hI2⟩ := hI ν (le_trans (le_max_left _ _) hν)
  obtain ⟨cJ, η, hrep, hder, hJ1⟩ := hJ ν (le_trans (le_max_right _ _) hν)
  have hεI : ∀ x, |x| * (CI / ν ^ n) ≤ |x| * (C / ν ^ n) := fun x => by
    gcongr; exact le_max_left _ _
  have hεJ : ∀ x, |x| * (CJ / ν ^ n) ≤ |x| * (C / ν ^ n) := fun x => by
    gcongr; exact le_max_right _ _
  have hL0 : 0 < debyeL0 ν := by
    unfold debyeL0
    have := Real.Gamma_pos_of_pos (show 0 < ν + 1 by linarith)
    have := Real.rpow_pos_of_pos hν0 ν
    positivity
  have hLinf : 0 < debyeLinf ν := by unfold debyeLinf; have := Real.pi_pos; positivity
  have hconst := debye_const_algebra hL0 hLinf (by rw [debyeLinf_div_L0 hν0]; exact hΓν)
    (by positivity) hεν ((hI1).trans (hεI _)) ((hI2).trans (hεI _)) ((hJ1).trans (hεJ _))
  -- the point `ξ₀ = tanh α − α`
  set ξ₀ := debyeXi (-1) s
  have hξ : ξ₀ < debyeXi (-1) (s / 2) := strictMonoOn_debyeXi_neg hs hs₂ (by linarith)
  have hSξ : debyeSJ hs₂ ξ₀ = s := debyeSJ_debyeXi hs₂ (by linarith)
  have hqs : debyeQ (-1) s = Real.tanh α := debyeQ_neg_sech hα
  have hxs : ξ₀ = Real.tanh α - α := debyeXi_neg_sech hα
  have hes : Real.exp s = (Real.cosh α)⁻¹ := by
    simp only [s]; rw [Real.exp_neg, Real.exp_log hch]
  -- the representation near `ξ₀`, and its derivative
  set D := debyeCaseIData_J hs₂ n
  have hneg : ∀ ξ ∈ Iio (debyeXi (-1) (s / 2)), debyeSJ hs₂ ξ < 0 := fun ξ hξ =>
    lt_of_le_of_lt (debyeSJ_le hs₂ (le_of_lt hξ)) hs₂
  have hslit : ν * (Real.exp (debyeSJ hs₂ ξ₀) : ℂ) ∈ Complex.slitPlane := by
    rw [show (ν : ℂ) * ((Real.exp (debyeSJ hs₂ ξ₀) : ℝ) : ℂ) =
      ((ν * Real.exp (debyeSJ hs₂ ξ₀) : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_mem_slitPlane_pos (mul_pos hν0 (Real.exp_pos _))
  have hΦrep : ∀ x ∈ Iio (debyeXi (-1) (s / 2)),
      √(debyeQ (-1) (debyeSJ hs₂ x)) * (debyeBesselW ν ν 1 (debyeSJ hs₂ x)).re =
        cJ * (Real.exp (ν * x) * (debyeT n ν (debyeQ (-1) (debyeSJ hs₂ x))⁻¹ + η x)) := by
    intro x hx
    obtain ⟨e, -⟩ := hrep x hx
    rw [debyePhi, debyeXi_debyeSJ hs₂ (le_of_lt hx)] at e
    have := Real.exp_pos (ν * x)
    rw [mul_left_comm, ← e, Real.exp_neg]
    field_simp
  have hG := debyeG_eq_of_repr (Q := debyeQ (-1)) (S := debyeSJ hs₂)
    (w := fun s => (debyeBesselW ν ν 1 s).re) (w₁ := fun s => (debyeBesselW₁ ν ν 1 s).re)
    (T := fun x => debyeT n ν (debyeQ (-1) (debyeSJ hs₂ x))⁻¹) (η := η) (c := cJ) (ν := ν)
    isOpen_Iio hξ (hasDerivAt_debyeSJ hs₂ (le_of_lt hξ))
    (hasDerivAt_debyeQ (debye_one_sub_exp_pos (hneg _ hξ)))
    (debyeQ_pos (debye_one_sub_exp_pos (hneg _ hξ)))
    (HasDerivAt.re_of_real (hasDerivAt_debyeBesselW ν ν 1 hslit).1)
    (hasDerivAt_debyeT_comp D ν hξ).1 (hder ξ₀ hξ).1 hΦrep
  obtain ⟨e, hη, hlo, hhi⟩ := hrep _ hξ
  have hw1 := debyeW₁_eq (Q := debyeQ (-1)) (w := fun s => (debyeBesselW ν ν 1 s).re)
    (w₁ := fun s => (debyeBesselW₁ ν ν 1 s).re) (s := debyeSJ hs₂ ξ₀)
    (debyeQ_pos (debye_one_sub_exp_pos (hneg _ hξ)))
  rw [hG] at hw1
  -- `√q · w = c e^{νξ₀}(T + η)`
  have hΨ : √(debyeQ (-1) (debyeSJ hs₂ ξ₀)) * (debyeBesselW ν ν 1 (debyeSJ hs₂ ξ₀)).re =
      cJ * (Real.exp (ν * ξ₀) * (debyeT n ν (debyeQ (-1) (debyeSJ hs₂ ξ₀))⁻¹ + η ξ₀)) :=
    hΦrep ξ₀ hξ
  rw [hΨ] at hw1
  simp only [hSξ, hqs] at hw1 hη hlo hhi
  -- `w₁ = x J′(x)`
  have hw1x : (debyeBesselW₁ ν ν 1 s).re = (ν / Real.cosh α) *
      (deriv (besselJ ν) ((ν / Real.cosh α : ℝ) : ℂ)).re := by
    simp only [debyeBesselW₁, one_mul, hes]
    rw [show (ν : ℂ) * (((Real.cosh α)⁻¹ : ℝ) : ℂ) = ((ν / Real.cosh α : ℝ) : ℂ) by
      push_cast; ring, Complex.re_ofReal_mul]
  rw [hw1x] at hw1
  have hT' : debyeT' (debyeQ (-1)) (debyeSJ hs₂) n ν ξ₀ = debyeTD n ν p := by
    simp only [debyeT', debyeTD, debyeA', hSξ, hqs, p]
  rw [hT'] at hw1
  -- the regrouping
  have hr : 0 < √(Real.tanh α) := Real.sqrt_pos.2 hth
  have hr2 : √(Real.tanh α) ^ 2 = Real.tanh α := Real.sq_sqrt hth.le
  have hid := debyeVT_identity hn hν0.ne' p
  have hX := debye_D_algebra (p := p) (by rw [hr2]) (r := √(Real.tanh α)) (c := cJ) (E := Real.exp (ν * ξ₀))
    (x := ν / Real.cosh α) (J := (deriv (besselJ ν) ((ν / Real.cosh α : ℝ) : ℂ)).re)
    (L := debyeLinf ν) (ch := Real.cosh α) (η := η ξ₀) (η' := deriv η ξ₀) hr hν0 hch
    (Real.exp_pos _) hLinf rfl hw1 hid
  -- the prefactor
  have hpre : √(4 * π * ν / Real.sinh (2 * α)) * Real.exp (-(ν * (Real.tanh α - α))) =
      1 / (debyeLinf ν * √(Real.tanh α) * Real.cosh α) * (Real.exp (ν * ξ₀))⁻¹ := by
    rw [hxs, Real.exp_neg, Real.sinh_two_mul]
    have hsh : Real.sinh α = Real.tanh α * Real.cosh α := by
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp
    rw [hsh, debyeLinf]
    have h4 : √(4 * π * ν / (2 * (Real.tanh α * Real.cosh α) * Real.cosh α)) =
        √(2 * π * ν) / (√(Real.tanh α) * Real.cosh α) := by
      rw [show 4 * π * ν / (2 * (Real.tanh α * Real.cosh α) * Real.cosh α) =
          2 * π * ν / (√(Real.tanh α) * Real.cosh α) ^ 2 by
        rw [mul_pow, hr2]; field_simp; ring,
        Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
    rw [h4]
    have h0 : 0 < √(2 * π * ν) := Real.sqrt_pos.2 (by positivity)
    field_simp
  rw [mul_assoc, hpre, ← mul_assoc, hX]
  -- the bound
  set VT := debyeVT n ν p
  set R := -(debyeE (n - 1) p / ν ^ n) + η ξ₀ + deriv η ξ₀ / ν -
    p * (1 - p ^ 2) / (2 * ν) * η ξ₀
  have hRb : |R| ≤ KR / ν ^ n := by
    simp only [R]
    have hd := (hder ξ₀ hξ).2
    have hpow : ν ^ n = ν * ν ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
    have h1 : |deriv η ξ₀ / ν| ≤ CJ / ν ^ n := by
      rw [abs_div, abs_of_pos hν0, div_le_iff₀ hν0, hpow]
      calc |deriv η ξ₀| ≤ CJ / ν ^ (n - 1) := hd
        _ = CJ / (ν * ν ^ (n - 1)) * ν := by field_simp
    have h2 : |p * (1 - p ^ 2) / (2 * ν) * η ξ₀| ≤ |p * (1 - p ^ 2)| / 2 * (CJ / ν ^ n) := by
      rw [abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < 2 * ν by linarith)]
      calc |p * (1 - p ^ 2)| / (2 * ν) * |η ξ₀| ≤ |p * (1 - p ^ 2)| / 2 * |η ξ₀| := by
            gcongr; linarith
        _ ≤ _ := by gcongr
    have h3 : |debyeE (n - 1) p / ν ^ n| = |debyeE (n - 1) p| / ν ^ n := by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < ν ^ n by positivity)]
    calc |-(debyeE (n - 1) p / ν ^ n) + η ξ₀ + deriv η ξ₀ / ν - p * (1 - p ^ 2) / (2 * ν) * η ξ₀|
        ≤ |debyeE (n - 1) p / ν ^ n| + |η ξ₀| + |deriv η ξ₀ / ν| +
          |p * (1 - p ^ 2) / (2 * ν) * η ξ₀| := by
          refine (abs_sub _ _).trans ?_
          gcongr
          refine (abs_add_le _ _).trans ?_
          gcongr
          refine (abs_add_le _ _).trans ?_
          rw [abs_neg]
      _ ≤ |debyeE (n - 1) p| / ν ^ n + CJ / ν ^ n + CJ / ν ^ n + |p * (1 - p ^ 2)| / 2 * (CJ / ν ^ n) := by
          rw [h3]; gcongr
      _ = KR / ν ^ n := by simp only [KR]; ring
  have hVT : |VT| ≤ MV := abs_debyeVT_le hν1 p
  have hKRn : KR / ν ^ n ≤ KR := div_le_self hKR (one_le_pow₀ hν1)
  calc |cJ / debyeLinf ν * (VT + R) - VT| = |(cJ / debyeLinf ν - 1) * (VT + R) + R| := by
        congr 1; ring
    _ ≤ |cJ / debyeLinf ν - 1| * (|VT| + |R|) + |R| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]; gcongr; exact abs_add_le _ _
    _ ≤ 8 * (C / ν ^ n) * (MV + KR) + KR / ν ^ n := by
        gcongr
        linarith
    _ = (8 * C * (MV + KR) + KR) / ν ^ n := by ring

/-! ### `Y_ν′` -/

/-- The two-term version of `debyeG_eq_of_repr`. -/
theorem debyeG_eq_of_repr₂ {Q S w w₁ T η T₂ η₂ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) {ξ : ℝ}
    (hξ : ξ ∈ I) {ν a b T' η' T₂' η₂' : ℝ} (hS : HasDerivAt S (Q (S ξ))⁻¹ ξ)
    (hQ : HasDerivAt Q ((Q (S ξ) ^ 2 - 1) / Q (S ξ)) (S ξ)) (hq : 0 < Q (S ξ))
    (hw : HasDerivAt w (w₁ (S ξ)) (S ξ)) (hT : HasDerivAt T T' ξ) (hη : HasDerivAt η η' ξ)
    (hT₂ : HasDerivAt T₂ T₂' ξ) (hη₂ : HasDerivAt η₂ η₂' ξ)
    (hrep : ∀ x ∈ I, √(Q (S x)) * w (S x) = a * (Real.exp (-(ν * x)) * (T₂ x + η₂ x)) +
      b * (Real.exp (ν * x) * (T x + η x))) :
    debyeG Q w w₁ (S ξ) = a * (Real.exp (-(ν * ξ)) * (-ν * (T₂ ξ + η₂ ξ) + T₂' + η₂')) +
      b * (Real.exp (ν * ξ) * (ν * (T ξ + η ξ) + T' + η')) := by
  have h1 : HasDerivAt (fun x => √(Q (S x)) * w (S x)) (debyeG Q w w₁ (S ξ)) ξ := by
    have := (hasDerivAt_debyeW hQ hq hw).comp ξ hS
    convert this using 1
    · rfl
    · field_simp
  have hexp : HasDerivAt (fun x => Real.exp (ν * x)) (Real.exp (ν * ξ) * ν) ξ := by
    simpa using ((hasDerivAt_id ξ).const_mul ν).exp
  have hexp₂ : HasDerivAt (fun x => Real.exp (-(ν * x))) (Real.exp (-(ν * ξ)) * (-ν)) ξ := by
    simpa using ((hasDerivAt_id ξ).const_mul ν).neg.exp
  have h2 := ((hexp₂.mul (hT₂.add hη₂)).const_mul a).add ((hexp.mul (hT.add hη)).const_mul b)
  have h3 := h2.congr_of_eventuallyEq (Filter.eventually_of_mem (hI.mem_nhds hξ) hrep)
  rw [h1.unique h3]
  simp only [Pi.add_apply]; ring

/-- The final rearrangement for `Y′`. -/
theorem debye_DY_algebra {r a b E ν x Y T₂ η₂ TD₂ η₂' T η TD η' VT En L ch p t : ℝ} {n : ℕ}
    (hp : p = (r ^ 2)⁻¹) (hr : 0 < r) (hν : 0 < ν) (hch : 0 < ch) (hE : 0 < E) (hL : 0 < L)
    (hx : x = ν / ch) (hat : a = -(2 * L) * t)
    (hw1 : x * Y = r * (a * (E⁻¹ * (-ν * (T₂ + η₂) + TD₂ + η₂')) +
        b * (E * (ν * (T + η) + TD + η'))) -
      (r ^ 4 - 1) / (2 * r ^ 5) * (a * (E⁻¹ * (T₂ + η₂)) + b * (E * (T + η))))
    (hid : T₂ - TD₂ / ν + p * (1 - p ^ 2) / (2 * ν) * T₂ - VT = -(En / ν ^ n)) :
    Y * (1 / (2 * L * r * ch)) * E = t * (VT + (-(En / ν ^ n) + η₂ - η₂' / ν +
      p * (1 - p ^ 2) / (2 * ν) * η₂)) +
      b * E ^ 2 * ((T + η) + (TD + η') / ν - p * (1 - p ^ 2) / (2 * ν) * (T + η)) / (2 * L) := by
  subst hp hat
  have hVT : VT = T₂ - TD₂ / ν + (r ^ 2)⁻¹ * (1 - ((r ^ 2)⁻¹) ^ 2) / (2 * ν) * T₂ + En / ν ^ n := by
    linarith
  rw [hx] at hw1
  have hY : Y = ch / ν * (r * (-(2 * L) * t * (E⁻¹ * (-ν * (T₂ + η₂) + TD₂ + η₂')) +
        b * (E * (ν * (T + η) + TD + η'))) -
      (r ^ 4 - 1) / (2 * r ^ 5) * (-(2 * L) * t * (E⁻¹ * (T₂ + η₂)) + b * (E * (T + η)))) := by
    rw [← hw1]; field_simp
  rw [hY, hVT]
  field_simp
  ring

theorem abs_debyeVTm_le {n : ℕ} {u : ℝ} (hu : 1 ≤ u) (p : ℝ) :
    |debyeVTm n u p| ≤ ∑ k ∈ Finset.range n, |debyeV k p| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hu0 : (0 : ℝ) < u := by linarith
  rw [abs_div, abs_of_pos (show (0 : ℝ) < u ^ k by positivity), abs_mul, abs_pow, abs_neg,
    abs_one, one_pow, one_mul]
  exact div_le_self (abs_nonneg _) (one_le_pow₀ hu)

theorem abs_debyeTD_le {n : ℕ} {u : ℝ} (hu : 1 ≤ u) (p : ℝ) :
    |debyeTD n u p| ≤ ∑ k ∈ Finset.range n, |deriv (debyeU k) p * debyeH p| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hu0 : (0 : ℝ) < u := by linarith
  rw [abs_div, abs_of_pos (show (0 : ℝ) < u ^ k by positivity)]
  exact div_le_self (abs_nonneg _) (one_le_pow₀ hu)

/-- The remainder of the recessive part of `Y′`. -/
theorem debye_R2_bound {En η η' c ν C : ℝ} {n : ℕ} (hn : 1 ≤ n) (hν : 1 ≤ ν)
    (hη : |η| ≤ C / ν ^ n) (hη' : |η'| ≤ C / ν ^ (n - 1)) :
    |-(En / ν ^ n) + η - η' / ν + c / (2 * ν) * η| ≤ (|En| + C * (2 + |c| / 2)) / ν ^ n := by
  have hν0 : 0 < ν := by linarith
  have hpow : ν ^ n = ν * ν ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have h1 : |η' / ν| ≤ C / ν ^ n := by
    rw [abs_div, abs_of_pos hν0, div_le_iff₀ hν0, hpow]
    calc |η'| ≤ C / ν ^ (n - 1) := hη'
      _ = C / (ν * ν ^ (n - 1)) * ν := by field_simp
  have h2 : |c / (2 * ν) * η| ≤ |c| / 2 * (C / ν ^ n) := by
    rw [abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < 2 * ν by linarith)]
    calc |c| / (2 * ν) * |η| ≤ |c| / 2 * |η| := by gcongr; linarith
      _ ≤ _ := by gcongr
  have h3 : |En / ν ^ n| = |En| / ν ^ n := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < ν ^ n by positivity)]
  calc |-(En / ν ^ n) + η - η' / ν + c / (2 * ν) * η|
      ≤ |En / ν ^ n| + |η| + |η' / ν| + |c / (2 * ν) * η| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_sub _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg]
    _ ≤ |En| / ν ^ n + C / ν ^ n + C / ν ^ n + |c| / 2 * (C / ν ^ n) := by rw [h3]; gcongr
    _ = (|En| + C * (2 + |c| / 2)) / ν ^ n := by ring

/-- The bracket multiplying the dominant part of `Y′`. -/
theorem debye_Bk_bound {T η TD η' c ν MD C : ℝ} {n : ℕ} (hν : 1 ≤ ν) (h1 : 1 / 2 ≤ T + η)
    (h2 : T + η ≤ 3 / 2) (hTD : |TD| ≤ MD) (hη' : |η'| ≤ C / ν ^ (n - 1)) (hC : 0 ≤ C) :
    |(T + η) + (TD + η') / ν - c / (2 * ν) * (T + η)| ≤ 3 / 2 + MD + C + |c| / 2 * (3 / 2) := by
  have hν0 : 0 < ν := by linarith
  have hη'' : |η'| ≤ C := hη'.trans (div_le_self hC (one_le_pow₀ hν))
  have hA : |T + η| ≤ 3 / 2 := by rw [abs_le]; constructor <;> linarith
  have hB : |(TD + η') / ν| ≤ MD + C := by
    rw [abs_div, abs_of_pos hν0]
    calc |TD + η'| / ν ≤ |TD + η'| := div_le_self (abs_nonneg _) hν
      _ ≤ |TD| + |η'| := abs_add_le _ _
      _ ≤ MD + C := add_le_add hTD hη''
  have hC' : |c / (2 * ν) * (T + η)| ≤ |c| / 2 * (3 / 2) := by
    rw [abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < 2 * ν by linarith)]
    calc |c| / (2 * ν) * |T + η| ≤ |c| / 2 * |T + η| := by gcongr; linarith
      _ ≤ _ := by gcongr
  calc _ ≤ |T + η| + |(TD + η') / ν| + |c / (2 * ν) * (T + η)| := by
        refine (abs_sub _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ 3 / 2 + (MD + C) + |c| / 2 * (3 / 2) := by gcongr
    _ = _ := by ring

/-- The exponentially small dominant part of `Y′`. -/
theorem debye_Bt_bound {b E2 Bk L Bb KB X Y Sq ν : ℝ} {n : ℕ} (hL : 0 < L) (hE2 : E2 = X * Y)
    (hX : 0 < X) (hY : 0 < Y) (hb : |b| * X ≤ Bb) (hBk : |Bk| ≤ KB) (hsL : 1 / (2 * L) = Sq)
    (hexp : Y * Sq ≤ 1 / ν ^ n) (hKB : 0 ≤ KB) (hBb : 0 ≤ Bb) :
    |b * E2 * Bk / (2 * L)| ≤ Bb * KB / ν ^ n := by
  have hSq : 0 < Sq := by rw [← hsL]; positivity
  rw [show b * E2 * Bk / (2 * L) = b * X * Bk * (Y * Sq) by rw [hE2, ← hsL]; field_simp,
    abs_mul, abs_mul, abs_mul, abs_of_pos hX, abs_of_pos (mul_pos hY hSq)]
  calc |b| * X * |Bk| * (Y * Sq) ≤ Bb * KB * (1 / ν ^ n) := by gcongr
    _ = Bb * KB / ν ^ n := by ring

/-- The final estimate for `Y′`. -/
theorem debye_DY_final {t VT R Bt C MV KR BK ν : ℝ} {n : ℕ} (hν : 1 ≤ ν)
    (ht : |t - 1| ≤ 120 * (C / ν ^ n)) (hVT : |VT| ≤ MV) (hR : |R| ≤ KR / ν ^ n)
    (hBt : |Bt| ≤ BK / ν ^ n) (hC : 0 ≤ C) (hKR : 0 ≤ KR) :
    |t * (VT + R) + Bt - VT| ≤ (120 * C * (MV + KR) + KR + BK) / ν ^ n := by
  have hKRn : KR / ν ^ n ≤ KR := div_le_self hKR (one_le_pow₀ hν)
  calc |t * (VT + R) + Bt - VT| = |(t - 1) * (VT + R) + R + Bt| := by congr 1; ring
    _ ≤ |t - 1| * (|VT| + |R|) + |R| + |Bt| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]; gcongr; exact abs_add_le _ _
    _ ≤ 120 * (C / ν ^ n) * (MV + KR) + KR / ν ^ n + BK / ν ^ n := by
        gcongr
        linarith
    _ = (120 * C * (MV + KR) + KR + BK) / ν ^ n := by ring

theorem debye_repr2_aux {P a b E E2 Z₂ Z : ℝ} (hE : 0 < E) (h : P * E = a * Z₂ + b * (E2 * Z))
    (hE2 : E2 = E * E) : P = a * (E⁻¹ * Z₂) + b * (E * Z) := by
  have : P = (P * E) * E⁻¹ := by field_simp
  rw [this, h, hE2]; field_simp

/-- **DLMF 10.19.4** (second line): for fixed `α > 0`, as `ν → ∞` through positive reals,
`Y_ν′(ν sech α) = (sinh(2α)/(πν))^{1/2} e^{ν(α − tanh α)} (∑_{k<n} (−1)ᵏV_k(coth α)/νᵏ +
O(ν^{−n}))`. -/
theorem dlmf_10_19_4_Y {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    ∃ K : ℝ, ∀ᶠ ν : ℝ in atTop,
      |(deriv (besselY ν) ((ν / Real.cosh α : ℝ) : ℂ)).re * √(π * ν / Real.sinh (2 * α)) *
          Real.exp (-(ν * (α - Real.tanh α))) - debyeVTm n ν (Real.tanh α)⁻¹| ≤ K / ν ^ n := by
  -- the points
  set s := -Real.log (Real.cosh α)
  set s' := -Real.log (Real.cosh (α / 2))
  have hcosh : Real.cosh (α / 2) < Real.cosh α := by
    rw [Real.cosh_lt_cosh, abs_of_pos (by linarith), abs_of_pos hα]; linarith
  have hc1 : 1 < Real.cosh (α / 2) := Real.one_lt_cosh.2 (by linarith)
  have hss' : s < s' := by
    simp only [s, s']
    linarith [Real.log_lt_log (by linarith) hcosh]
  have hs'0 : s' < 0 := by simp only [s']; linarith [Real.log_pos hc1]
  set s₂ := s' / 2
  have hs₂ : s₂ < 0 := by simp only [s₂]; linarith
  have hs's₂ : s' < s₂ := by simp only [s₂]; linarith
  -- the data on `(−∞, ξ(s₂))`
  have hq2 : 0 < debyeQ (-1) s₂ := debyeQ_pos (debye_one_sub_exp_pos hs₂)
  have hle : ∀ ξ ∈ Iio (debyeXi (-1) s₂), debyeSJ hs₂ ξ ≤ s₂ := fun ξ hξ =>
    debyeSJ_le hs₂ (le_of_lt hξ)
  have hneg : ∀ ξ ∈ Iio (debyeXi (-1) s₂), debyeSJ hs₂ ξ < 0 := fun ξ hξ =>
    lt_of_le_of_lt (hle ξ hξ) hs₂
  obtain ⟨C2, ν2, hC2, hν2, hside⟩ := debye_side2 hn (debyeCaseIData_J hs₂ n)
    (M := (debyeQ (-1) s₂)⁻¹)
    (fun ξ hξ => ⟨(inv_pos.2 (debyeQ_pos (debye_one_sub_exp_pos (hneg ξ hξ)))).le,
      inv_anti₀ hq2 (debyeQ_neg_anti (hle ξ hξ))⟩)
    (fun b => ⟨min b (debyeXi (-1) s₂) - 1, by
      simp only [mem_Iio]; linarith [min_le_right b (debyeXi (-1) s₂)], by
      linarith [min_le_left b (debyeXi (-1) s₂)]⟩)
  obtain ⟨CI, νI, hCI, hνI, hI⟩ := debye_I_relations hn
  obtain ⟨KA, νA, hKA, hνA, hA⟩ := debye_alt_product hn
  obtain ⟨KY, hKY⟩ := abs_besselY_sech_le (half_pos hα)
  set C := max CI (max C2 KA)
  set q' := Real.tanh (α / 2)
  set Bb := 2 * (√q' * |KY| + 9)
  set δ := debyeXi (-1) s' - debyeXi (-1) s
  have hδ : 0 < δ := by
    simp only [δ]
    linarith [strictMonoOn_debyeXi_neg (show s ∈ Iio (0 : ℝ) by simp only [mem_Iio]; linarith)
      (show s' ∈ Iio (0 : ℝ) from hs'0) hss']
  set p := (Real.tanh α)⁻¹
  set MV := ∑ k ∈ Finset.range n, |debyeV k p|
  set MD := ∑ k ∈ Finset.range n, |deriv (debyeU k) p * debyeH p|
  set KR := |debyeE (n - 1) p| + C2 * (2 + |p * (1 - p ^ 2)| / 2)
  set KB := 3 / 2 + MD + C2 + |p * (1 - p ^ 2)| / 2 * (3 / 2)
  have hMV : 0 ≤ MV := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hMD : 0 ≤ MD := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hKR : 0 ≤ KR := by positivity
  have hKB : 0 ≤ KB := by positivity
  have hBb : 0 ≤ Bb := by simp only [Bb]; positivity
  refine ⟨120 * C * (MV + KR) + KR + Bb * KB, ?_⟩
  have hΓ1 : ∀ᶠ ν : ℝ in atTop, gammaStarR ν ≤ 2 :=
    tendsto_gammaStarR.eventually (ge_mem_nhds (by norm_num))
  have hΓ2 : ∀ᶠ ν : ℝ in atTop, 1 / 2 ≤ gammaStarR ν :=
    tendsto_gammaStarR.eventually (le_mem_nhds (by norm_num))
  have hε : ∀ᶠ ν : ℝ in atTop, C / ν ^ n ≤ 1 / 64 :=
    ((tendsto_const_nhds (x := C)).div_atTop (tendsto_pow_atTop (by omega))).eventually
      (ge_mem_nhds (by norm_num))
  filter_upwards [hΓ1, hΓ2, hε, eventually_exp_small hδ n,
    eventually_ge_atTop (max (max νI ν2) (max νA 2))] with ν hΓν1 hΓν2 hεν hexp hν
  have hν1 : 1 ≤ ν := le_trans hνI (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hν))
  have hν0 : 0 < ν := by linarith
  have hνI' : νI ≤ ν := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hν)
  have hν2' : ν2 ≤ ν := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hν)
  have hνA' : νA ≤ ν := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hν)
  set ε := C / ν ^ n
  have hε0 : 0 ≤ ε := by positivity
  have hCI' : CI / ν ^ n ≤ ε := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  have hC2' : C2 / ν ^ n ≤ ε :=
    div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
  have hKA' : KA / ν ^ n ≤ ε :=
    div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
  obtain ⟨cI, hI1, hI2⟩ := hI ν hνI'
  -- the Bessel side
  set Φ := fun ξ => debyePhiY ν (debyeSJ hs₂ ξ)
  have hLG : IsLGSolution (Iio (debyeXi (-1) s₂)) (fun _ => ν ^ 2)
      (fun ξ => debyePsi (debyeQ (-1) (debyeSJ hs₂ ξ))) (fun ξ => Real.exp (-(ν * ξ)) * Φ ξ) := by
    have h := isLGSolution_debyeODE (σ := -1) (ν := ν) (F := besselY ν)
      (isODESolution_besselY (ν : ℂ)) (a := (ν : ℂ)) (c := 1) (by push_cast; ring) isOpen_Iio
      (fun ξ hξ => hasDerivAt_debyeSJ hs₂ (le_of_lt hξ))
      (fun ξ hξ => debye_one_sub_exp_pos (hneg ξ hξ))
      (fun ξ _ => by
        rw [show (ν : ℂ) * ((Real.exp (debyeSJ hs₂ ξ) : ℝ) : ℂ) =
          ((ν * Real.exp (debyeSJ hs₂ ξ) : ℝ) : ℂ) by push_cast; ring]
        exact ofReal_mem_slitPlane_pos (mul_pos hν0 (Real.exp_pos _)))
    refine h.congr_eqOn isOpen_Iio fun ξ hξ => ?_
    simp only [Φ, debyePhiY, debyeODEW, one_mul, debyeXi_debyeSJ hs₂ (le_of_lt hξ)]
    rw [show (ν : ℂ) * ((Real.exp (debyeSJ hs₂ ξ) : ℝ) : ℂ) =
      ((ν * Real.exp (debyeSJ hs₂ ξ) : ℝ) : ℂ) by push_cast; ring]
    have := Real.exp_pos (ν * ξ)
    rw [mul_comm (Real.exp (-(ν * ξ))), mul_assoc, mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, mul_one]
  obtain ⟨a, b, η1, η2, hrep, hder⟩ := hside ν hν2' Φ hLG
  -- the limit at `−∞`
  have hrel : |debyeL0Y ν - a * debyeTm n ν 1| ≤ |a| * ε := by
    have hΦ : Tendsto Φ atBot (𝓝 (debyeL0Y ν)) :=
      (tendsto_debyePhiY_atBot hν0).comp (tendsto_debyeSJ_atBot hs₂)
    set bt := fun ξ => b * (Real.exp (2 * ν * ξ) * (debyeT n ν (debyeQ (-1) (debyeSJ hs₂ ξ))⁻¹ + η1 ξ))
    have hbt : Tendsto bt atBot (𝓝 0) := by
      have he : Tendsto (fun ξ => |b| * (3 / 2) * Real.exp (2 * ν * ξ)) atBot (𝓝 0) := by
        have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot
          (by positivity : 0 < 2 * ν))).const_mul (|b| * (3 / 2))
        simpa [Function.comp_def] using this
      refine squeeze_zero_norm' ?_ he
      filter_upwards [eventually_lt_atBot (debyeXi (-1) s₂)] with ξ hξ
      obtain ⟨-, -, -, h1, h2, -, -⟩ := hrep ξ hξ
      rw [Real.norm_eq_abs]
      exact debye_abs_mul_exp_le (Real.exp_pos _) h1 h2
    have hT := ((continuous_debyeTm n ν).tendsto 1).comp (tendsto_debyeP_J_atBot hs₂)
    have hΦbt : Tendsto (fun ξ => Φ ξ - bt ξ) atBot (𝓝 (debyeL0Y ν)) := by
      simpa using hΦ.sub hbt
    refine abs_sub_le_of_tendsto hΦbt hT ?_
    filter_upwards [eventually_lt_atBot (debyeXi (-1) s₂)] with ξ hξ
    obtain ⟨e, -, h2, -⟩ := hrep ξ hξ
    simp only [Function.comp_apply]
    rw [e, show a * (debyeTm n ν (debyeQ (-1) (debyeSJ hs₂ ξ))⁻¹ + η2 ξ) + bt ξ - bt ξ -
      a * debyeTm n ν (debyeQ (-1) (debyeSJ hs₂ ξ))⁻¹ = a * η2 ξ by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (h2.trans hC2') (abs_nonneg _)
  -- the constant `a`
  have hL0 : 0 < debyeL0 ν := by
    unfold debyeL0
    have := Real.Gamma_pos_of_pos (show 0 < ν + 1 by linarith)
    have := Real.rpow_pos_of_pos hν0 ν
    positivity
  have hLinf : 0 < debyeLinf ν := by unfold debyeLinf; have := Real.pi_pos; positivity
  have hr := debyeLinf_div_L0 hν0
  have ht := debye_Y_const_algebra hL0 hLinf (by rw [hr]; exact hΓν2) (by rw [hr]; exact hΓν1)
    hε0 hεν (debyeL0Y_eq hν0) (hI1.trans (by gcongr)) (hI2.trans (by gcongr))
    ((hA ν hνA').trans hKA') hrel
  set t := a / (-(2 * debyeLinf ν))
  have hLinf1 : debyeLinf ν ≤ 1 := by
    unfold debyeLinf
    rw [div_le_one (Real.sqrt_pos.2 (by positivity))]
    exact Real.one_le_sqrt.2 (by nlinarith [Real.pi_gt_three])
  have hat : a = -(2 * debyeLinf ν) * t := by simp only [t]; field_simp
  have ht3 : |t| ≤ 3 := by
    have h := ht.trans (show 120 * ε ≤ 120 * (1 / 64) by linarith)
    rw [abs_le] at h ⊢; constructor <;> linarith
  have ha6 : |a| ≤ 6 := by
    rw [hat, abs_mul, abs_neg, abs_of_pos (show (0 : ℝ) < 2 * debyeLinf ν by positivity)]
    nlinarith [abs_nonneg t]
  -- the bound on `b` at `ξ' = ξ(s')`
  have hξ'I : debyeXi (-1) s' ∈ Iio (debyeXi (-1) s₂) :=
    strictMonoOn_debyeXi_neg (show s' ∈ Iio (0 : ℝ) from hs'0)
      (show s₂ ∈ Iio (0 : ℝ) from hs₂) hs's₂
  have hS' : debyeSJ hs₂ (debyeXi (-1) s') = s' := debyeSJ_debyeXi hs₂ (by simp only [s₂]; linarith)
  have hΦ' : |Φ (debyeXi (-1) s')| ≤ √q' * |KY| := by
    simp only [Φ, hS', debyePhiY]
    rw [debyeQ_neg_sech (half_pos hα), debyeXi_neg_sech (half_pos hα)]
    have hY := hKY ν hν1
    rw [show Real.exp s' = (Real.cosh (α / 2))⁻¹ by
      simp only [s']; rw [Real.exp_neg, Real.exp_log (Real.cosh_pos _)]]
    rw [show ν * (Real.cosh (α / 2))⁻¹ = ν / Real.cosh (α / 2) by ring]
    have h1 : |(besselY ν ((ν / Real.cosh (α / 2) : ℝ) : ℂ)).re| ≤
        |KY| * Real.exp (ν * (α / 2 - Real.tanh (α / 2))) :=
      (Complex.abs_re_le_norm _).trans (hY.trans (by gcongr; exact le_abs_self _))
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (Real.exp_pos (ν * (Real.tanh (α / 2) - α / 2)))]
    calc √q' * |(besselY ν ((ν / Real.cosh (α / 2) : ℝ) : ℂ)).re| *
          Real.exp (ν * (Real.tanh (α / 2) - α / 2))
        ≤ √q' * (|KY| * Real.exp (ν * (α / 2 - Real.tanh (α / 2)))) *
          Real.exp (ν * (Real.tanh (α / 2) - α / 2)) := by gcongr
      _ = √q' * |KY| := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add]; ring_nf; simp
  obtain ⟨e', -, -, h1', h2', h3', h4'⟩ := hrep _ hξ'I
  have hb : |b| * Real.exp (2 * ν * debyeXi (-1) s') ≤ Bb :=
    debye_b_bound (Real.exp_pos _) h3' h4' h1' h2' ha6 hΦ' e'
  -- the point `ξ₀ = tanh α − α`
  have hξI : debyeXi (-1) s ∈ Iio (debyeXi (-1) s₂) :=
    strictMonoOn_debyeXi_neg (show s ∈ Iio (0 : ℝ) by simp only [mem_Iio]; linarith)
      (show s₂ ∈ Iio (0 : ℝ) from hs₂) (by linarith)
  have hS : debyeSJ hs₂ (debyeXi (-1) s) = s := debyeSJ_debyeXi hs₂ (by simp only [s₂]; linarith)
  have hqs : debyeQ (-1) s = Real.tanh α := debyeQ_neg_sech hα
  have hxs : debyeXi (-1) s = Real.tanh α - α := debyeXi_neg_sech hα
  have hch := Real.cosh_pos α
  have hth : 0 < Real.tanh α := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.2 hα) hch
  have hes : Real.exp s = (Real.cosh α)⁻¹ := by
    simp only [s]; rw [Real.exp_neg, Real.exp_log hch]
  -- the two-term representation near `ξ₀`
  have hΦrep : ∀ x ∈ Iio (debyeXi (-1) s₂),
      √(debyeQ (-1) (debyeSJ hs₂ x)) * (debyeODEW (besselY ν) ν 1 (debyeSJ hs₂ x)).re =
        a * (Real.exp (-(ν * x)) * (debyeTm n ν (debyeQ (-1) (debyeSJ hs₂ x))⁻¹ + η2 x)) +
        b * (Real.exp (ν * x) * (debyeT n ν (debyeQ (-1) (debyeSJ hs₂ x))⁻¹ + η1 x)) := by
    intro x hx
    obtain ⟨e, -⟩ := hrep x hx
    simp only [Φ, debyePhiY, debyeXi_debyeSJ hs₂ (le_of_lt hx)] at e
    simp only [debyeODEW, one_mul]
    rw [show (ν : ℂ) * ((Real.exp (debyeSJ hs₂ x) : ℝ) : ℂ) =
      ((ν * Real.exp (debyeSJ hs₂ x) : ℝ) : ℂ) by push_cast; ring, Real.exp_neg]
    exact debye_repr2_aux (Real.exp_pos _) e (by rw [← Real.exp_add]; ring_nf)
  set D := debyeCaseIData_J hs₂ n
  have hq0 : 0 < debyeQ (-1) (debyeSJ hs₂ (debyeXi (-1) s)) :=
    debyeQ_pos (debye_one_sub_exp_pos (hneg _ hξI))
  have hslit : (ν : ℂ) * (Real.exp (debyeSJ hs₂ (debyeXi (-1) s)) : ℂ) ∈ Complex.slitPlane := by
    rw [show (ν : ℂ) * ((Real.exp (debyeSJ hs₂ (debyeXi (-1) s)) : ℝ) : ℂ) =
      ((ν * Real.exp (debyeSJ hs₂ (debyeXi (-1) s)) : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_mem_slitPlane_pos (mul_pos hν0 (Real.exp_pos _))
  obtain ⟨hd1, hd1b, hd2, hd2b⟩ := hder _ hξI
  have hG := debyeG_eq_of_repr₂ (Q := debyeQ (-1)) (S := debyeSJ hs₂)
    (w := fun s => (debyeODEW (besselY ν) ν 1 s).re)
    (w₁ := fun s => (debyeODEW₁ (besselY ν) ν 1 s).re)
    (T := fun x => debyeT n ν (debyeQ (-1) (debyeSJ hs₂ x))⁻¹) (η := η1)
    (T₂ := fun x => debyeTm n ν (debyeQ (-1) (debyeSJ hs₂ x))⁻¹) (η₂ := η2)
    isOpen_Iio hξI (hasDerivAt_debyeSJ hs₂ (le_of_lt hξI))
    (hasDerivAt_debyeQ (debye_one_sub_exp_pos (hneg _ hξI))) hq0
    (HasDerivAt.re_of_real (hasDerivAt_debyeODEW (isODESolution_besselY (ν : ℂ)) _ _ hslit).1)
    (hasDerivAt_debyeT_comp D ν hξI).1 hd1 (hasDerivAt_debyeT_comp D ν hξI).2 hd2 hΦrep
  have hw1 := debyeW₁_eq (Q := debyeQ (-1)) (w := fun s => (debyeODEW (besselY ν) ν 1 s).re)
    (w₁ := fun s => (debyeODEW₁ (besselY ν) ν 1 s).re) (s := debyeSJ hs₂ (debyeXi (-1) s)) hq0
  rw [hG, hΦrep _ hξI] at hw1
  have hT' : debyeT' (debyeQ (-1)) (debyeSJ hs₂) n ν (debyeXi (-1) s) = debyeTD n ν p := by
    simp only [debyeT', debyeTD, debyeA', hS, hqs, p]
  have hTm' : debyeTm' (debyeQ (-1)) (debyeSJ hs₂) n ν (debyeXi (-1) s) = debyeTDm n ν p := by
    simp only [debyeTm', debyeTDm, debyeA', hS, hqs, p]
  rw [hT', hTm', Real.exp_neg] at hw1
  obtain ⟨-, -, hη2, h1, h2, -, -⟩ := hrep _ hξI
  simp only [hS, hqs] at hw1 h1 h2
  have hw1x : (debyeODEW₁ (besselY ν) ν 1 s).re = (ν / Real.cosh α) *
      (deriv (besselY ν) ((ν / Real.cosh α : ℝ) : ℂ)).re := by
    simp only [debyeODEW₁, one_mul, hes]
    rw [show (ν : ℂ) * (((Real.cosh α)⁻¹ : ℝ) : ℂ) = ((ν / Real.cosh α : ℝ) : ℂ) by
      push_cast; ring, Complex.re_ofReal_mul]
  rw [hw1x] at hw1
  have hr : 0 < √(Real.tanh α) := Real.sqrt_pos.2 hth
  have hr2 : √(Real.tanh α) ^ 2 = Real.tanh α := Real.sq_sqrt hth.le
  have hX := debye_DY_algebra (p := p) (by rw [hr2]) hr hν0 hch (Real.exp_pos _) hLinf rfl hat
    hw1 (debyeVTm_identity hn hν0.ne' p)
  -- the prefactor
  have hL : √(π * ν / 2) * (2 * debyeLinf ν) = 1 := by
    have h2' : √(2 * π * ν) = 2 * √(π * ν / 2) := by
      rw [show 2 * π * ν = 2 ^ 2 * (π * ν / 2) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    have h0 : 0 < √(π * ν / 2) := Real.sqrt_pos.2 (by positivity)
    rw [debyeLinf, h2']
    field_simp
  have hsL : 1 / (2 * debyeLinf ν) = √(π * ν / 2) := by
    rw [div_eq_iff (by positivity)]; linarith [hL]
  have hpre : √(π * ν / Real.sinh (2 * α)) * Real.exp (-(ν * (α - Real.tanh α))) =
      1 / (2 * debyeLinf ν * √(Real.tanh α) * Real.cosh α) * Real.exp (ν * debyeXi (-1) s) := by
    rw [hxs, show -(ν * (α - Real.tanh α)) = ν * (Real.tanh α - α) by ring, Real.sinh_two_mul]
    have hsh : Real.sinh α = Real.tanh α * Real.cosh α := by
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp
    rw [hsh]
    have h4 : √(π * ν / (2 * (Real.tanh α * Real.cosh α) * Real.cosh α)) =
        √(π * ν / 2) / (√(Real.tanh α) * Real.cosh α) := by
      rw [show π * ν / (2 * (Real.tanh α * Real.cosh α) * Real.cosh α) =
          π * ν / 2 / (√(Real.tanh α) * Real.cosh α) ^ 2 by
        rw [mul_pow, hr2]; field_simp,
        Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
    rw [h4, ← hsL]
    field_simp
  rw [mul_assoc, hpre, ← mul_assoc, hX]
  -- the bounds
  have hE2 : Real.exp (ν * debyeXi (-1) s) ^ 2 =
      Real.exp (2 * ν * debyeXi (-1) s') * Real.exp (-(2 * δ * ν)) := by
    rw [← Real.exp_add, sq, ← Real.exp_add]; congr 1; simp only [δ]; ring
  refine debye_DY_final hν1 ht (abs_debyeVTm_le hν1 p) ?_ ?_
    (le_max_of_le_right (le_max_of_le_left hC2)) hKR
  · refine (debye_R2_bound (En := (-1) ^ n * debyeE (n - 1) p) (c := p * (1 - p ^ 2)) hn hν1
      hη2 hd2b).trans (le_of_eq ?_)
    simp only [KR, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  · exact debye_Bt_bound hLinf hE2 (Real.exp_pos _) (Real.exp_pos _) hb
      (debye_Bk_bound hν1 h1 h2 (abs_debyeTD_le hν1 p) hd1b hC2) hsL hexp hKB hBb

end Azurite.DLMF
