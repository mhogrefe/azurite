/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section23GegPoly
public import Azurite.Texts.DLMF.Chapter10.Section23Graf

@[expose] public section

/-!
# DLMF §10.23(ii): the summation core of Gegenbauer's addition theorem

`gegS ν v q x = ∑_k (ν+k)q_kE_{ν+k}(v)C^{(ν)}_k(x)`, `J_μ(v) = (½v)^μE_μ(v)`. For `q` of growth `k!θ^k`
it converges where `θ|e^{±iα}| < 1`, `x = cos α`, and `Γ(ν)·gegS` has derivative
`2Γ(ν+1)·gegS_{ν+1}` with shifted `q`. At `x = 0` it is evaluated by an absolutely convergent double
series (`geg_zero_core`) and the finite identity `geg_finite`. `geg_master` then identifies
`Γ(ν)·gegS` with any function having the same ladder of derivatives and the same values at `x = 0`.
-/

open Complex Filter Topology Set Metric
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Gamma factors, `ν ∉ −ℕ` -/

def NonPole (ν : ℂ) : Prop := ∀ n : ℕ, ν ≠ -n

theorem NonPole.add {ν : ℂ} (h : NonPole ν) (j : ℕ) : NonPole (ν + j) := fun n e =>
  h (n + j) (by push_cast; linear_combination e)

theorem NonPole.add_ne {ν : ℂ} (h : NonPole ν) (j : ℕ) : ν + j ≠ 0 := fun e =>
  h j (by linear_combination e)

theorem NonPole.succ {ν : ℂ} (h : NonPole ν) : NonPole (ν + 1) := by simpa using h.add 1

theorem NonPole.Gamma_ne {ν : ℂ} (h : NonPole ν) : Gamma ν ≠ 0 := Complex.Gamma_ne_zero h

theorem NonPole.Gamma_add_ne {ν : ℂ} (h : NonPole ν) (j : ℕ) : Gamma (ν + j) ≠ 0 := (h.add j).Gamma_ne

theorem NonPole.Gamma_succ {ν : ℂ} (h : NonPole ν) (j : ℕ) :
    Gamma (ν + j + 1) = (ν + j) * Gamma (ν + j) := Complex.Gamma_add_one _ (h.add_ne j)

theorem NonPole.Gamma_rise {ν : ℂ} (h : NonPole ν) (m : ℕ) : Gamma ν * riseProd ν m = Gamma (ν + m) := by
  induction m with
  | zero => simp [riseProd]
  | succ m ih =>
    rw [riseProd_succ, ← mul_assoc, ih, Nat.cast_succ, ← add_assoc, h.Gamma_succ]; ring

theorem exists_inv_Gamma_bound {ν : ℂ} (h : NonPole ν) {κ : ℝ} (hκ : 1 < κ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ j : ℕ, ‖(Gamma (ν + j + 1))⁻¹‖ ≤ C * κ ^ j / (j ! : ℝ) := by
  have h1 := h.succ
  have ht : Tendsto (fun n : ℕ => (‖(ν + 1) + n‖ / ((n : ℝ) + 1))⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_norm_add_div (ν + 1)).inv₀ one_ne_zero
  obtain ⟨C, hC0, hC⟩ := exists_geom_slack
    (f := fun j : ℕ => (j ! : ℝ) * ‖(Gamma (ν + 1 + j))⁻¹‖) (fun _ => by positivity) ht
    (fun n => by
      have hne : 0 < ‖(ν + 1) + n‖ := norm_pos_iff.2 (h1.add_ne n)
      have e : Gamma (ν + 1 + ((n + 1 : ℕ) : ℂ)) = (ν + 1 + n) * Gamma (ν + 1 + n) := by
        rw [Nat.cast_succ, ← add_assoc, h1.Gamma_succ]
      rw [e, Nat.factorial_succ, mul_inv, norm_mul, norm_inv (ν + 1 + n)]
      push_cast
      apply le_of_eq; field_simp) hκ
  refine ⟨C, hC0, fun j => ?_⟩
  rw [le_div_iff₀ (by positivity), show ν + j + 1 = ν + 1 + j by ring, mul_comm]
  exact hC j

theorem exists_Gamma_bound {ν : ℂ} (h : NonPole ν) {κ : ℝ} (hκ : 1 < κ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ m : ℕ, ‖Gamma (ν + m)‖ / (m ! : ℝ) ≤ C * κ ^ m := by
  refine exists_geom_slack (fun _ => by positivity) (tendsto_norm_add_div ν) (fun n => ?_) hκ
  rw [Nat.cast_succ, ← add_assoc, h.Gamma_succ, Nat.factorial_succ, norm_mul]
  push_cast
  apply le_of_eq; field_simp

/-- `‖E_{ν+k}(v)‖ ≤ Cκ^k/k!`. -/
theorem exists_besselE_order_bound {ν : ℂ} (h : NonPole ν) (v : ℂ) {κ : ℝ} (hκ : 1 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖besselE (ν + k) v‖ ≤ C * κ ^ k / (k ! : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := exists_inv_Gamma_bound h hκ
  have hκ0 : 0 < κ := by linarith
  set Y := ‖1 / 4 * v ^ 2‖ with hY
  refine ⟨C * Real.exp (κ * Y), by positivity, fun k => ?_⟩
  have hb : ∀ l : ℕ, ‖besselC (ν + k) l * (1 / 4 * v ^ 2) ^ l‖ ≤
      C * κ ^ k / (k ! : ℝ) * ((κ * Y) ^ l / (l ! : ℝ)) := fun l => by
    have h1 := hC (k + l)
    have hf : (0 : ℝ) < k ! := by positivity
    have h2 : C * κ ^ (k + l) / ((k + l)! : ℝ) ≤ C * κ ^ (k + l) / (k ! : ℝ) := by
      gcongr; exact Nat.le_add_right k l
    rw [besselC, div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, norm_inv, Complex.norm_natCast, norm_pow, ← hY,
      show ν + k + l + 1 = ν + ((k + l : ℕ) : ℂ) + 1 by push_cast; ring]
    calc _ ≤ (l ! : ℝ)⁻¹ * (C * κ ^ (k + l) / (k ! : ℝ)) * Y ^ l := by gcongr; exact h1.trans h2
      _ = _ := by rw [pow_add, mul_pow]; ring
  have hs := (Real.summable_pow_div_factorial (κ * Y)).mul_left (C * κ ^ k / (k ! : ℝ))
  have h3 := tsum_of_norm_bounded hs.hasSum hb
  have hexp : Real.exp (κ * Y) = ∑' l : ℕ, (κ * Y) ^ l / (l ! : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [tsum_mul_left, ← hexp] at h3
  rw [besselE]
  refine h3.trans (le_of_eq (by ring))

/-! ### Growth of coefficients -/

/-- `‖q_k‖ ≤ Mk!κ^k` for every `κ > θ`. -/
def GegGrow (q : ℕ → ℂ) (θ : ℝ) : Prop :=
  ∀ κ : ℝ, θ < κ → ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ‖q k‖ ≤ M * (k ! : ℝ) * κ ^ k

theorem GegGrow.shift {q : ℕ → ℂ} {θ : ℝ} (h0 : 0 ≤ θ) (h : GegGrow q θ) :
    GegGrow (fun k => q (k + 1)) θ := fun κ hκ => by
  obtain ⟨κ1, h1, h2⟩ := exists_between hκ
  have hκ1 : 0 < κ1 := h0.trans_lt h1
  obtain ⟨M, hM0, hM⟩ := h κ1 h1
  obtain ⟨C, hC0, hC⟩ := exists_succ_le_geom ((one_lt_div hκ1).2 h2)
  refine ⟨M * κ1 * C, by positivity, fun k => (hM (k + 1)).trans ?_⟩
  have h3 := hC k
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)] at h3
  rw [Nat.factorial_succ, pow_succ]; push_cast
  calc _ = M * κ1 * (k ! : ℝ) * (((k : ℝ) + 1) * κ1 ^ k) := by ring
    _ ≤ M * κ1 * (k ! : ℝ) * (C * κ ^ k) := by gcongr
    _ = _ := by ring

theorem GegGrow.shifts {q : ℕ → ℂ} {θ : ℝ} (h0 : 0 ≤ θ) (h : GegGrow q θ) (j : ℕ) :
    GegGrow (fun k => q (k + j)) θ := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have := ih.shift h0
    refine fun κ hκ => ?_
    obtain ⟨M, h1, h2⟩ := this κ hκ
    exact ⟨M, h1, fun k => by simpa only [add_assoc, add_comm 1 j] using h2 k⟩

/-- A sequence with `‖q_k‖ ≤ BX^k` has growth exponent `0`. -/
theorem gegGrow_of_geom {q : ℕ → ℂ} {B X : ℝ} (hB : 0 ≤ B) (hX : 0 ≤ X) (h : ∀ k, ‖q k‖ ≤ B * X ^ k) :
    GegGrow q 0 := fun κ hκ => by
  refine ⟨B * Real.exp (X / κ), by positivity, fun k => (h k).trans ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (X / κ) (by positivity) k
  rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at h1
  calc _ ≤ B * (Real.exp (X / κ) * (k ! : ℝ) * κ ^ k) := by gcongr
    _ = _ := by ring

theorem exists_slack (n : ℕ) {c : ℝ} (hc : c < 1) : ∃ κ : ℝ, 1 < κ ∧ κ ^ n * c < 1 := by
  have h1 : ContinuousAt (fun κ : ℝ => κ ^ n * c) 1 := by fun_prop
  have h2 : ∀ᶠ κ in 𝓝 (1 : ℝ), κ ^ n * c < 1 := h1.eventually_lt_const (by simpa using hc)
  obtain ⟨κ, hκ1, hκ2⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (1 : ℝ) ∈ 𝓝[>] 1)).exists
  exact ⟨κ, hκ2, hκ1⟩

/-! ### The series -/

noncomputable def gegT (ν v : ℂ) (q : ℕ → ℂ) (x : ℂ) (k : ℕ) : ℂ :=
  (ν + k) * q k * besselE (ν + k) v * gegC ν k x

noncomputable def gegS (ν v : ℂ) (q : ℕ → ℂ) (x : ℂ) : ℂ := ∑' k, gegT ν v q x k

theorem exists_gegT_bound {ν : ℂ} (hν : NonPole ν) (v : ℂ) {q : ℕ → ℂ} {θ R : ℝ} (h0 : 0 ≤ θ)
    (hq : GegGrow q θ) (hR : 0 < R) (hθR : θ * R < 1) : ∃ u : ℕ → ℝ, Summable u ∧ (∀ k, 0 ≤ u k) ∧
      ∀ α : ℂ, ‖cexp (I * α)‖ ≤ R → ‖cexp (-(I * α))‖ ≤ R → ∀ k, ‖gegT ν v q (cos α) k‖ ≤ u k := by
  obtain ⟨θ', h1, h2⟩ := exists_between ((lt_div_iff₀ hR).2 hθR)
  rw [lt_div_iff₀ hR] at h2
  have hθ' : 0 < θ' := h0.trans_lt h1
  obtain ⟨κ, hκ, hκ2⟩ := exists_slack 3 h2
  have hκ0 : 0 < κ := by linarith
  obtain ⟨M, hM0, hM⟩ := hq θ' h1
  obtain ⟨E, hE0, hE⟩ := exists_besselE_order_bound hν v hκ
  obtain ⟨G, hG0, hG⟩ := exists_gegC_bound ν hκ
  obtain ⟨N, hN0, hN⟩ := exists_succ_le_geom hκ
  set B := (‖ν‖ + 1) * N * M * E * G with hB
  refine ⟨fun k => B * (κ ^ 3 * (θ' * R)) ^ k, (summable_geometric_of_lt_one (by positivity)
    hκ2).mul_left B, fun k => by positivity, fun α ha hb k => ?_⟩
  have hf : (0 : ℝ) < k ! := by positivity
  have n1 : ‖ν + k‖ ≤ (‖ν‖ + 1) * (N * κ ^ k) := by
    have h3 := norm_add_le ν (k : ℂ)
    rw [Complex.norm_natCast] at h3
    have h4 := hN k
    nlinarith [norm_nonneg ν, mul_nonneg (norm_nonneg ν) (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [gegT, norm_mul, norm_mul, norm_mul]
  calc _ ≤ (‖ν‖ + 1) * (N * κ ^ k) * (M * (k ! : ℝ) * θ' ^ k) * (E * κ ^ k / (k ! : ℝ)) *
        (G * (κ * R) ^ k) := by
        gcongr
        · exact hM k
        · exact hE k
        · exact hG k α R ha hb
    _ = B * (κ ^ k * κ ^ k * κ ^ k * (θ' ^ k * R ^ k)) := by rw [mul_pow κ R]; field_simp; ring
    _ = _ := by
        beta_reduce
        rw [mul_pow (κ ^ 3), mul_pow θ', ← pow_mul, ← pow_add, ← pow_add]
        congr 3; ring

/-- Points of the disk `|x| < r` are `cos α` with `|e^{±iα}| ≤ 1 + 2r`. -/
theorem exists_cos_eq {x : ℂ} {r : ℝ} (hx : ‖x‖ ≤ r) : ∃ α : ℂ, cos α = x ∧
    ‖cexp (I * α)‖ ≤ 1 + 2 * r ∧ ‖cexp (-(I * α))‖ ≤ 1 + 2 * r := by
  obtain ⟨α, hα⟩ := Complex.cos_surjective x
  have hr : 0 ≤ r := (norm_nonneg _).trans hx
  have hs : cexp (I * α) + cexp (-(I * α)) = 2 * x := by
    rw [← hα, Complex.cos, neg_mul, mul_comm α I]; ring
  have hp : ‖cexp (I * α)‖ * ‖cexp (-(I * α))‖ = 1 := by
    rw [← norm_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, norm_one]
  have key : ∀ a b : ℂ, a + b = 2 * x → ‖a‖ * ‖b‖ = 1 → ‖a‖ ≤ 1 + 2 * r := fun a b h1 h2 => by
    by_contra hc
    push Not at hc
    have h3 : ‖a‖ ≤ ‖2 * x‖ + ‖b‖ := by
      rw [show a = 2 * x - b by rw [← h1]; ring]; exact norm_sub_le _ _
    rw [norm_mul, Complex.norm_two] at h3
    have h4 : ‖b‖ ≤ 1 := by nlinarith [norm_nonneg b]
    linarith
  exact ⟨α, hα, key _ _ hs hp, key _ _ (by rw [add_comm]; exact hs) (by rw [mul_comm]; exact hp)⟩

theorem hasDerivAt_gegS {ν : ℂ} (hν : NonPole ν) (v : ℂ) {q : ℕ → ℂ} {θ r : ℝ} (h0 : 0 ≤ θ)
    (hq : GegGrow q θ) (hr : 0 < r) (hθ : θ * (1 + 2 * r) < 1) {x : ℂ} (hx : x ∈ ball (0 : ℂ) r) :
    HasDerivAt (fun x => Gamma ν * gegS ν v q x)
      (2 * (Gamma (ν + 1) * gegS (ν + 1) v (fun k => q (k + 1)) x)) x := by
  obtain ⟨u, hu, hu0, hub⟩ := exists_gegT_bound hν v h0 hq (by positivity) hθ
  obtain ⟨u', hu', hu0', hub'⟩ := exists_gegT_bound hν.succ v h0 (hq.shift h0) (by positivity) hθ
  set g' : ℕ → ℂ → ℂ := fun n x => Nat.casesOn n 0 fun k =>
    2 * ν * gegT (ν + 1) v (fun k => q (k + 1)) x k with hg'
  have hd : ∀ n y, y ∈ ball (0 : ℂ) r → HasDerivAt (fun x => gegT ν v q x n) (g' n y) y :=
    fun n y _ => by
      cases n with
      | zero =>
        simp only [hg', gegT, gegC_zero]
        exact hasDerivAt_const y _
      | succ k =>
        simp only [hg', gegT]
        refine ((hasDerivAt_gegC ν k y).const_mul _).congr_deriv ?_
        rw [show ν + ((k + 1 : ℕ) : ℂ) = ν + 1 + k by push_cast; ring]; ring
  set w : ℕ → ℝ := fun n => Nat.casesOn n 0 fun k => ‖2 * ν‖ * u' k with hw
  have hws : Summable w := (summable_nat_add_iff 1).1 (hu'.mul_left ‖2 * ν‖)
  have hdb : ∀ n y, y ∈ ball (0 : ℂ) r → ‖g' n y‖ ≤ w n := fun n y hy => by
    cases n with
    | zero => simp [hg', hw]
    | succ k =>
      obtain ⟨α, rfl, a1, a2⟩ := exists_cos_eq (mem_ball_zero_iff.1 hy).le
      simp only [hg', hw]
      rw [norm_mul]; gcongr; exact hub' α a1 a2 k
  have hs0 : Summable fun n => gegT ν v q x n := by
    obtain ⟨α, rfl, a1, a2⟩ := exists_cos_eq (mem_ball_zero_iff.1 hx).le
    exact Summable.of_norm_bounded hu (hub α a1 a2)
  have h := (hasDerivAt_tsum_of_isPreconnected hws isOpen_ball (convex_ball _ _).isPreconnected hd hdb
    hx hs0 hx).const_mul (Gamma ν)
  refine h.congr_deriv ?_
  have hsg : Summable fun n => g' n x := Summable.of_norm_bounded hws fun n => hdb n x hx
  rw [hsg.tsum_eq_zero_add, show g' 0 x = 0 from rfl, zero_add,
    show (∑' n, g' (n + 1) x) = ∑' n, 2 * ν * gegT (ν + 1) v (fun k => q (k + 1)) x n from rfl,
    tsum_mul_left, gegS, show Gamma (ν + 1) = ν * Gamma ν by simpa using hν.Gamma_succ 0]
  ring

/-! ### The finite identity -/

/-- `C(n,m)(ν+2m)Γ(ν+m)/Γ(ν+n+m+1)`. -/
noncomputable def gegFin (ν : ℂ) (n m : ℕ) : ℂ :=
  (n.choose m : ℂ) * (ν + 2 * m) * Gamma (ν + m) / Gamma (ν + (n + m : ℕ) + 1)

theorem geg_telescope {ν : ℂ} (hν : NonPole ν) (n : ℕ) (t : ℕ → ℂ) :
    ∑ m ∈ Finset.range (n + 2), gegFin ν (n + 1) m * t m =
      ∑ m ∈ Finset.range (n + 1), (n.choose m : ℂ) * Gamma (ν + 1 + m) /
        Gamma (ν + 1 + (n + m : ℕ) + 1) * (t m + t (m + 1)) := by
  set d : ℕ → ℂ := fun m => (n.choose m : ℂ) * Gamma (ν + 1 + m) / Gamma (ν + 1 + (n + m : ℕ) + 1)
    with hd
  have h1 := hν.succ
  have hG : ∀ m : ℕ, Gamma (ν + 1 + (n + m : ℕ) + 1) ≠ 0 := fun m => by
    have := h1.Gamma_add_ne (n + m + 1); rwa [Nat.cast_succ, ← add_assoc] at this
  have c0 : gegFin ν (n + 1) 0 = d 0 := by
    simp only [hd, gegFin, Nat.choose_zero_right, add_zero, Nat.cast_zero, mul_zero, Nat.cast_one]
    have := hν.Gamma_succ 0
    simp only [Nat.cast_zero, add_zero] at this
    rw [this, show ν + ((n + 1 : ℕ) : ℂ) + 1 = ν + 1 + (n : ℂ) + 1 by push_cast; ring]; ring
  have cs : ∀ m, gegFin ν (n + 1) (m + 1) = d (m + 1) + d m := fun m => by
    simp only [hd, gegFin]
    have g1 : Gamma (ν + 1 + ((m + 1 : ℕ) : ℂ)) = (ν + 1 + m) * Gamma (ν + 1 + m) := by
      rw [Nat.cast_succ, ← add_assoc, h1.Gamma_succ]
    have g2 : Gamma (ν + 1 + ((n + (m + 1) : ℕ) : ℂ) + 1) =
        (ν + 1 + (n + m : ℕ) + 1) * Gamma (ν + 1 + (n + m : ℕ) + 1) := by
      have := h1.Gamma_succ (n + m + 1)
      rw [show ν + 1 + ((n + (m + 1) : ℕ) : ℂ) + 1 = ν + 1 + ((n + m + 1 : ℕ) : ℂ) + 1 by
        push_cast; ring, this]
      push_cast; ring_nf
    have g3 : ν + 1 + (n + m : ℕ) + 1 ≠ 0 := by
      have := h1.add_ne (n + m + 1); rwa [Nat.cast_succ, ← add_assoc] at this
    have hch : ((n.choose (m + 1) : ℕ) : ℂ) * (m + 1) = (n.choose m : ℂ) * (n - m) := by
      rcases le_or_gt m n with h | h
      · have := Nat.choose_succ_right_eq n m
        have h2 : ((n.choose (m + 1) * (m + 1) : ℕ) : ℂ) = ((n.choose m * (n - m) : ℕ) : ℂ) := by
          rw [this]
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h] at h2
        push_cast at h2; exact h2
      · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp
    have e1 : ν + ((m + 1 : ℕ) : ℂ) = ν + 1 + m := by push_cast; ring
    have e2 : ν + ((n + 1 + (m + 1) : ℕ) : ℂ) + 1 = ν + 1 + ((n + (m + 1) : ℕ) : ℂ) + 1 := by
      push_cast; ring
    rw [e1, e2, g1, g2, Nat.choose_succ_succ]
    have hGm := hG m
    field_simp
    push_cast
    linear_combination Gamma (ν + 1 + m) * hch
  rw [Finset.sum_range_succ', c0]
  simp only [cs, add_mul, mul_add, Finset.sum_add_distrib]
  have e3 : ∑ m ∈ Finset.range (n + 1), d (m + 1) * t (m + 1) + d 0 * t 0 =
      ∑ m ∈ Finset.range (n + 1), d m * t m := by
    rw [← Finset.sum_range_succ' (fun m => d m * t m), Finset.sum_range_succ]
    have : d (n + 1) = 0 := by simp [hd]
    rw [this, zero_mul, add_zero]
  linear_combination e3

/-- If `e_n + s·e_{n+2} = (ν+n+1)e_{n+1}`, then `e_n = ∑_m gegFin ν n m·s^m·e_{2m}`. -/
theorem geg_finite (s : ℂ) (n : ℕ) : ∀ {ν : ℂ}, NonPole ν → ∀ {e : ℕ → ℂ},
    (∀ n : ℕ, e n + s * e (n + 2) = (ν + n + 1) * e (n + 1)) →
      ∑ m ∈ Finset.range (n + 1), gegFin ν n m * (s ^ m * e (2 * m)) = e n := by
  induction n with
  | zero =>
    intro ν hν e _
    have h1 := hν.Gamma_succ 0
    simp only [Nat.cast_zero, add_zero] at h1
    have h2 := hν.Gamma_ne
    have h3 := hν.add_ne 0
    simp only [Nat.cast_zero, add_zero] at h3
    simp [gegFin, h1]; field_simp
  | succ n ih =>
    intro ν hν e he
    rw [geg_telescope hν n (fun m => s ^ m * e (2 * m))]
    have h1 := ih hν.succ (e := fun n => e (n + 1)) fun n => by
      have := he (n + 1)
      push_cast at this
      linear_combination this
    rw [← h1]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h2 := he (2 * m)
    push_cast at h2
    rw [gegFin, show 2 * (m + 1) = 2 * m + 2 by ring, pow_succ]
    simp only [div_eq_mul_inv]
    linear_combination ((n.choose m : ℂ) * Gamma (ν + 1 + m) *
      (Gamma (ν + 1 + ((n + m : ℕ) : ℂ) + 1))⁻¹ * s ^ m) * h2

theorem geg_finite_alt {ν : ℂ} (hν : NonPole ν) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), gegFin ν n m * (-1) ^ m = if n = 0 then 1 else 0 := by
  cases n with
  | zero =>
    have h1 := hν.Gamma_succ 0
    simp only [Nat.cast_zero, add_zero] at h1
    have h2 := hν.Gamma_ne
    have h3 := hν.add_ne 0
    simp only [Nat.cast_zero, add_zero] at h3
    simp [gegFin, h1, h2, h3]
  | succ n =>
    rw [geg_telescope hν n fun m => (-1) ^ m]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [pow_succ]; ring

/-! ### The value at `x = 0` -/

theorem geg_zero_core {ν : ℂ} (hν : NonPole ν) (v : ℂ) {r : ℕ → ℂ} {M θ : ℝ} (_hM : 0 ≤ M) (h0 : 0 ≤ θ)
    (h1 : θ < 1) (hr : ∀ m, ‖(1 / 4 * v ^ 2) ^ m * r m‖ ≤ M * ((2 * m)! : ℝ) * θ ^ (2 * m)) :
    ∃ T : ℂ, HasSum (fun m : ℕ => (ν + 2 * m) * Gamma (ν + m) / (m ! : ℂ) *
        ((-(1 / 4 * v ^ 2)) ^ m * r m) * besselE (ν + 2 * m) v) T ∧
      HasSum (fun N : ℕ => (-(1 / 4 * v ^ 2)) ^ N / (N ! : ℂ) *
        ∑ m ∈ Finset.range (N + 1), gegFin ν N m * r m) T := by
  set y := 1 / 4 * v ^ 2 with hy
  set gg : ℕ × ℕ → ℂ := fun p => (-y) ^ (p.1 + p.2) / ((p.1 ! : ℂ) * (p.2 ! : ℂ)) *
    ((ν + 2 * p.1) * Gamma (ν + p.1) / Gamma (ν + (2 * p.1 + p.2 : ℕ) + 1)) * r p.1 with hgg
  obtain ⟨κ, hκ, hκ2⟩ := exists_slack 4 (c := θ ^ 2) (pow_lt_one₀ h0 h1 two_ne_zero)
  have hκ0 : 0 < κ := by linarith
  obtain ⟨C, hC0, hC⟩ := exists_inv_Gamma_bound hν hκ
  obtain ⟨G, hG0, hG⟩ := exists_Gamma_bound hν hκ
  obtain ⟨N, hN0, hN⟩ := exists_succ_le_geom hκ
  have hs : Summable gg := by
    have s1 := summable_geometric_of_lt_one (r := κ ^ 4 * θ ^ 2) (by positivity) hκ2
    have s2 := Real.summable_pow_div_factorial (κ * ‖y‖)
    refine Summable.of_norm_bounded ((s1.mul_of_nonneg s2 (fun _ => by positivity)
      (fun _ => by positivity)).mul_left ((‖ν‖ + 2) * N * G * M * C)) fun p => ?_
    obtain ⟨m, l⟩ := p
    have n1 : ‖ν + 2 * m‖ ≤ (‖ν‖ + 2) * (N * κ ^ m) := by
      have h3 := norm_add_le ν (2 * (m : ℂ))
      rw [norm_mul, Complex.norm_two, Complex.norm_natCast] at h3
      have h4 := hN m
      nlinarith [norm_nonneg ν, mul_nonneg (norm_nonneg ν) (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have n2 := hC (2 * m + l)
    have n3 : C * κ ^ (2 * m + l) / ((2 * m + l)! : ℝ) ≤ C * κ ^ (2 * m + l) / ((2 * m)! : ℝ) := by
      gcongr; exact Nat.le_add_right _ _
    have e : gg (m, l) = (ν + 2 * m) * (Gamma (ν + m) / (m ! : ℂ)) *
        (Gamma (ν + (2 * m + l : ℕ) + 1))⁻¹ * ((-y) ^ l / (l ! : ℂ)) * ((-1) ^ m * (y ^ m * r m)) := by
      simp only [hgg]; rw [pow_add, neg_pow y m]; simp only [div_eq_mul_inv, mul_inv]; ring
    have hf : (0 : ℝ) < (2 * m)! := by positivity
    rw [e, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul ((-1 : ℂ) ^ m), norm_pow (-1 : ℂ), norm_neg,
      norm_one, one_pow, one_mul, norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast,
      norm_pow, norm_neg]
    calc _ ≤ (‖ν‖ + 2) * (N * κ ^ m) * (G * κ ^ m) * (C * κ ^ (2 * m + l) / ((2 * m)! : ℝ)) *
          (‖y‖ ^ l / (l ! : ℝ)) * (M * ((2 * m)! : ℝ) * θ ^ (2 * m)) := by
          gcongr
          · exact hG m
          · exact n2.trans n3
          · exact hr m
      _ = _ := by
          have e2 : (κ ^ 4 * θ ^ 2) ^ m = κ ^ m * κ ^ m * κ ^ (2 * m) * θ ^ (2 * m) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 2; ring
          rw [e2, mul_pow κ, pow_add κ]; field_simp
  refine ⟨∑' p, gg p, ?_, ?_⟩
  · refine hs.hasSum.prod_fiberwise fun m => ?_
    have h2 := ((besselC_entire (ν + 2 * m)).summable y).hasSum.mul_left
      ((ν + 2 * m) * Gamma (ν + m) / (m ! : ℂ) * ((-y) ^ m * r m))
    refine h2.congr_fun fun l => ?_
    simp only [hgg]
    rw [besselC, show ν + ((2 * m + l : ℕ) : ℂ) + 1 = ν + 2 * m + l + 1 by push_cast; ring, pow_add,
      neg_pow y l]
    simp only [div_eq_mul_inv, mul_inv]; ring
  · have h := hs.hasSum
    rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff] at h
    have h2 := h.sigma fun n => hasSum_fintype _
    refine h2.congr_fun fun n => ?_
    simp only [Function.comp_apply, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
    rw [Finset.sum_coe_sort (Finset.antidiagonal n) gg,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    simp only [hgg]
    have hn : (n ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    rw [Nat.add_sub_cancel' hmn, show 2 * m + (n - m) = n + m by omega, gegFin, Nat.cast_choose ℂ hmn]
    simp only [div_eq_mul_inv, mul_inv]
    linear_combination (((-y) ^ n * (m ! : ℂ)⁻¹ * ((n - m)! : ℂ)⁻¹ * (ν + 2 * m) * Gamma (ν + m) *
      (Gamma (ν + ((n + m : ℕ) : ℂ) + 1))⁻¹ * r m)) * mul_inv_cancel₀ hn

/-- `Γ(ν)·gegS` at `x = 0` as a sum over even indices. -/
theorem gegS_zero {ν : ℂ} (hν : NonPole ν) (v : ℂ) {q : ℕ → ℂ} {r : ℕ → ℂ} {T : ℂ}
    (hqr : ∀ m, q (2 * m) = (1 / 4 * v ^ 2) ^ m * r m)
    (h : HasSum (fun m : ℕ => (ν + 2 * m) * Gamma (ν + m) / (m ! : ℂ) *
        ((-(1 / 4 * v ^ 2)) ^ m * r m) * besselE (ν + 2 * m) v) T) : Gamma ν * gegS ν v q 0 = T := by
  have hinj : Function.Injective fun m : ℕ => 2 * m := fun a b h => by simpa using h
  have h2 : HasSum (fun k => Gamma ν * gegT ν v q 0 k) T := by
    rw [← hinj.hasSum_iff fun n hn => by
      obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
      · exact absurd ⟨m, rfl⟩ hn
      · rw [gegT, (gegC_at_zero ν m).2]; ring]
    refine h.congr_fun fun m => ?_
    simp only [Function.comp_apply]
    rw [gegT, (gegC_at_zero ν m).1, hqr, gegA, ← hν.Gamma_rise m, neg_pow (1 / 4 * v ^ 2)]
    push_cast; ring
  rw [gegS, ← tsum_mul_left]; exact h2.tsum_eq

/-! ### The master theorem -/

theorem geg_master {ν : ℂ} (hν : NonPole ν) (v : ℂ) {q : ℕ → ℂ} {θ r H : ℝ} (h0 : 0 ≤ θ)
    (hq : GegGrow q θ) (hr : 0 < r) (hθr : θ * (1 + 2 * r) < 1) (hθH : θ * Real.exp H < 1)
    {L : ℕ → ℂ → ℂ} (hL : ∀ j, ∀ x ∈ ball (0 : ℂ) r, HasDerivAt (L j) (2 * L (j + 1) x) x)
    (hL0 : ∀ j : ℕ, L j 0 = Gamma (ν + j) * gegS (ν + j) v (fun k => q (k + j)) 0) {Lam : ℂ → ℂ}
    (hLd : DifferentiableOn ℂ Lam {α : ℂ | |α.im| < H})
    (hLL : ∀ α : ℂ, |α.im| < H → cos α ∈ ball (0 : ℂ) r → Lam α = L 0 (cos α)) {α : ℂ}
    (hα : |α.im| < H) :
    HasSum (fun k => Gamma ν * gegT ν v q (cos α) k) (Lam α) := by
  have hH : 0 < H := (abs_nonneg _).trans_lt hα
  -- near `x = 0`
  have hnear : ∀ x ∈ ball (0 : ℂ) r, L 0 x = Gamma ν * gegS ν v q x := fun x hx => by
    set F : ℕ → ℂ → ℂ := fun j x => L j x -
      Gamma (ν + j) * gegS (ν + j) v (fun k => q (k + j)) x with hF
    have hd : ∀ j, ∀ x ∈ ball (0 : ℂ) r, HasDerivAt (F j) (2 * F (j + 1) x) x := fun j x hx => by
      refine ((hL j x hx).sub (hasDerivAt_gegS (hν.add j) v h0 (hq.shifts h0 j) hr hθr hx)).congr_deriv
        ?_
      simp only [hF]
      rw [show ν + ((j + 1 : ℕ) : ℂ) = ν + j + 1 by push_cast; ring,
        show (fun k => q (k + (j + 1))) = fun k => q (k + 1 + j) from
          funext fun k => by rw [add_right_comm, add_assoc]]
      ring
    have hs := (ladder_taylor hd).1 x hx
    have hz : ∀ j, F j 0 = 0 := fun j => by simp only [hF]; rw [hL0, sub_self]
    simp only [hz, mul_zero] at hs
    have h1 := hs.unique hasSum_zero
    simp only [hF, Nat.cast_zero, add_zero] at h1
    exact sub_eq_zero.1 h1
  -- analyticity of the series on the strip
  have hexp : ∀ {β : ℂ} {h : ℝ}, |β.im| ≤ h → ‖cexp (I * β)‖ ≤ Real.exp h ∧
      ‖cexp (-(I * β))‖ ≤ Real.exp h := fun {β h} hβ => by
    have h2 := abs_le.1 hβ
    have e : (I * β).re = -β.im := by simp
    constructor
    · rw [norm_exp, e]; exact Real.exp_le_exp.2 (by linarith)
    · rw [norm_exp, neg_re, e, neg_neg]; exact Real.exp_le_exp.2 h2.2
  obtain ⟨u, hu, -, hub⟩ := exists_gegT_bound hν v h0 hq (Real.exp_pos H) hθH
  set U : Set ℂ := {α : ℂ | |α.im| < H} with hU
  have hUo : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hUc : IsPreconnected U := by
    have : U = {z : ℂ | -H < z.im} ∩ {z : ℂ | z.im < H} := by
      ext z; simp only [hU, mem_ofPred_eq, mem_inter_iff, abs_lt]
    rw [this]
    exact ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)).isPreconnected
  have hgd : ∀ k, Differentiable ℂ fun α => gegT ν v q (cos α) k := fun k => by
    have h2 : Differentiable ℂ (gegC ν k) := by
      cases k with
      | zero => rw [show gegC ν 0 = fun _ => 1 from funext (gegC_zero ν)]; exact differentiable_const _
      | succ k => exact fun x => (hasDerivAt_gegC ν k x).differentiableAt
    exact (h2.comp Complex.differentiable_cos).const_mul _
  have hSd : DifferentiableOn ℂ (fun α => Gamma ν * gegS ν v q (cos α)) U :=
    (differentiableOn_tsum_of_summable_norm hu (fun k => (hgd k).differentiableOn) hUo
      fun k β hβ => hub β (hexp (le_of_lt hβ)).1 (hexp (le_of_lt hβ)).2 k).const_mul _
  have hpi : ((π / 2 : ℝ) : ℂ) ∈ U := by simpa [hU] using hH
  have hev : Lam =ᶠ[𝓝 ((π / 2 : ℝ) : ℂ)] fun α => Gamma ν * gegS ν v q (cos α) := by
    have hc : Tendsto cos (𝓝 ((π / 2 : ℝ) : ℂ)) (𝓝 0) := by
      have := Complex.continuous_cos.tendsto ((π / 2 : ℝ) : ℂ)
      rwa [show cos ((π / 2 : ℝ) : ℂ) = 0 by push_cast; exact Complex.cos_pi_div_two] at this
    filter_upwards [hUo.mem_nhds hpi, hc (ball_mem_nhds 0 hr)] with β hβ hβ2
    rw [hLL β hβ hβ2, hnear _ hβ2]
  have heq := (hLd.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq (hSd.analyticOnNhd hUo) hUc
    hpi hev hα
  rw [heq]
  have hs : Summable fun k => gegT ν v q (cos α) k :=
    Summable.of_norm_bounded hu (hub α (hexp hα.le).1 (hexp hα.le).2)
  exact hs.hasSum.mul_left _

end Azurite.DLMF
